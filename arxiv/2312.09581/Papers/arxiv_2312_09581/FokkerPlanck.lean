module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Gourab Kumar Sar, Dibakar Ghosh,
   Arnab Pal, "Directional synchrony among self-propelled particles under spatial influence",
   arXiv:2312.09581 (v1), https://arxiv.org/abs/2312.09581. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMises.Basic
public import Papers.arxiv_2312_09581.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stationary Fokker–Planck Equation and von Mises Distribution (`arXiv:2312.09581v1`)

This module formalizes Appendix A (Eqs. 1a–10a) and the Section III.A stationary Fokker–Planck
distribution (Eqs. 8–17) from Pal, Sar, Ghosh, and Pal, *Directional synchrony among
self-propelled particles under spatial influence* (`arXiv:2312.09581v1`), using standard Lean
axioms.
-/

namespace Papers.arxiv_2312_09581

open Real MeasureTheory intervalIntegral

public section

noncomputable section

/-! ### Appendix A (Eqs. 1a–3a): Stationary Fokker–Planck Operator and Probability Current -/

/-- Steady-state probability current (flux)
$J(\theta) = A(\theta)\rho_{\mathrm{st}}(\theta) -
\frac{1}{2}\frac{d}{d\theta}[B(\theta)\rho_{\mathrm{st}}(\theta)]$
from Eq. (3a) of `arXiv:2312.09581v1`. -/
def steadyFlux (A B ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  A θ * ρ θ - (1 / 2) * deriv (fun φ ↦ B φ * ρ φ) θ

theorem steadyFlux_def (A B ρ : ℝ → ℝ) (θ : ℝ) :
    steadyFlux A B ρ θ = A θ * ρ θ - (1 / 2) * deriv (fun φ ↦ B φ * ρ φ) θ := by
  unfold steadyFlux; rfl

/-- Stationary 1D Fokker–Planck residual
$-\frac{d}{d\theta}[A(\theta)\rho_{\mathrm{st}}(\theta)] +
\frac{1}{2}\frac{d^2}{d\theta^2}[B(\theta)\rho_{\mathrm{st}}(\theta)]$
from Eq. (2a) of `arXiv:2312.09581v1`. -/
def steadyFokkerPlanckRes (A B ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -deriv (fun φ ↦ A φ * ρ φ) θ + (1 / 2) * deriv (deriv (fun φ ↦ B φ * ρ φ)) θ

theorem steadyFokkerPlanckRes_def (A B ρ : ℝ → ℝ) (θ : ℝ) :
    steadyFokkerPlanckRes A B ρ θ =
      -deriv (fun φ ↦ A φ * ρ φ) θ + (1 / 2) * deriv (deriv (fun φ ↦ B φ * ρ φ)) θ := by
  unfold steadyFokkerPlanckRes; rfl

/-- Continuity relation $-\frac{d}{d\theta} J(\theta)$ equals the stationary Fokker–Planck
residual in Eq. (2a). -/
theorem steadyFokkerPlanckRes_eq_neg_deriv_steadyFlux {A B ρ : ℝ → ℝ} {θ : ℝ}
    (hAρ : DifferentiableAt ℝ (fun φ ↦ A φ * ρ φ) θ)
    (hdBρ : DifferentiableAt ℝ (deriv (fun φ ↦ B φ * ρ φ)) θ) :
    steadyFokkerPlanckRes A B ρ θ = -deriv (steadyFlux A B ρ) θ := by
  have hflux_fn : steadyFlux A B ρ =
      fun φ ↦ A φ * ρ φ - (1 / 2) * deriv (fun ψ ↦ B ψ * ρ ψ) φ := by
    ext φ
    exact steadyFlux_def A B ρ φ
  have hsub : HasDerivAt (fun φ ↦ A φ * ρ φ - (1 / 2) * deriv (fun ψ ↦ B ψ * ρ ψ) φ)
      (deriv (fun φ ↦ A φ * ρ φ) θ - (1 / 2) * deriv (deriv (fun ψ ↦ B ψ * ρ ψ)) θ) θ :=
    hAρ.hasDerivAt.sub (hdBρ.hasDerivAt.const_mul (1 / 2))
  rw [steadyFokkerPlanckRes_def, hflux_fn, hsub.deriv]
  ring

/-- In the steady state (`steadyFokkerPlanckRes A B ρ θ = 0` for all `θ`), the probability current
$J(\theta)$ is spatially constant across $\mathbb{R}$ (Appendix A, line 365). -/
theorem steadyFlux_const_of_steadyFokkerPlanckRes_eq_zero {A B ρ : ℝ → ℝ}
    (hfp : ∀ θ, steadyFokkerPlanckRes A B ρ θ = 0)
    (hAρ : ∀ θ, DifferentiableAt ℝ (fun φ ↦ A φ * ρ φ) θ)
    (hdBρ : ∀ θ, DifferentiableAt ℝ (deriv (fun φ ↦ B φ * ρ φ)) θ)
    (hflux_diff : Differentiable ℝ (steadyFlux A B ρ)) (θ₁ θ₂ : ℝ) :
    steadyFlux A B ρ θ₁ = steadyFlux A B ρ θ₂ := by
  refine is_const_of_deriv_eq_zero hflux_diff (fun θ ↦ ?_) θ₁ θ₂
  have h1 := steadyFokkerPlanckRes_eq_neg_deriv_steadyFlux (hAρ θ) (hdBρ θ)
  have h2 := hfp θ
  linarith

/-- Existential form of constant steady-state current $J(\theta) = J$ when Eq. (2a) holds. -/
theorem exists_const_steadyFlux {A B ρ : ℝ → ℝ}
    (hfp : ∀ θ, steadyFokkerPlanckRes A B ρ θ = 0)
    (hAρ : ∀ θ, DifferentiableAt ℝ (fun φ ↦ A φ * ρ φ) θ)
    (hdBρ : ∀ θ, DifferentiableAt ℝ (deriv (fun φ ↦ B φ * ρ φ)) θ)
    (hflux_diff : Differentiable ℝ (steadyFlux A B ρ)) :
    ∃ J : ℝ, ∀ θ, steadyFlux A B ρ θ = J :=
  ⟨steadyFlux A B ρ 0, fun θ ↦
    steadyFlux_const_of_steadyFokkerPlanckRes_eq_zero hfp hAρ hdBρ hflux_diff θ 0⟩

/-! ### Appendix A (Eqs. 4a–10a): Integrating Factor and General Periodic Steady State -/

/-- Integrating factor
$f(\theta) = \exp\!\left(2 \int_0^\theta \frac{A(\phi)}{B(\phi)}\,d\phi\right)$
from Eq. (4a) of `arXiv:2312.09581v1`. -/
def fpIntegratingFactor (A B : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.exp (2 * ∫ φ in (0 : ℝ)..θ, A φ / B φ)

theorem fpIntegratingFactor_def (A B : ℝ → ℝ) (θ : ℝ) :
    fpIntegratingFactor A B θ = Real.exp (2 * ∫ φ in (0 : ℝ)..θ, A φ / B φ) := by
  unfold fpIntegratingFactor; rfl

/-- Boundary normalization $f(0) = 1$ of the integrating factor in Eq. (4a). -/
@[simp]
theorem fpIntegratingFactor_zero (A B : ℝ → ℝ) : fpIntegratingFactor A B 0 = 1 := by
  rw [fpIntegratingFactor_def, integral_same, mul_zero, Real.exp_zero]

/-- Positivity $f(\theta) > 0$ of the integrating factor. -/
theorem fpIntegratingFactor_pos (A B : ℝ → ℝ) (θ : ℝ) : 0 < fpIntegratingFactor A B θ := by
  rw [fpIntegratingFactor_def]
  exact Real.exp_pos _

/-- Nonvanishing $f(\theta) \ne 0$ of the integrating factor. -/
theorem fpIntegratingFactor_ne_zero (A B : ℝ → ℝ) (θ : ℝ) : fpIntegratingFactor A B θ ≠ 0 :=
  (fpIntegratingFactor_pos A B θ).ne'

/-- Derivative identity $f'(\theta) = 2 \frac{A(\theta)}{B(\theta)} f(\theta)$ from Eq. (5a)
of `arXiv:2312.09581v1`. -/
theorem hasDerivAt_fpIntegratingFactor {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hB0 : ∀ φ, B φ ≠ 0) (θ : ℝ) :
    HasDerivAt (fpIntegratingFactor A B)
      (2 * (A θ / B θ) * fpIntegratingFactor A B θ) θ := by
  have hcont : Continuous (fun φ ↦ A φ / B φ) := hA.div hB hB0
  have hint : HasDerivAt (fun u ↦ ∫ φ in (0 : ℝ)..u, A φ / B φ) (A θ / B θ) θ :=
    integral_hasDerivAt_right (hcont.intervalIntegrable 0 θ)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hmul : HasDerivAt (fun u ↦ 2 * ∫ φ in (0 : ℝ)..u, A φ / B φ) (2 * (A θ / B θ)) θ :=
    hint.const_mul 2
  have hcomp : HasDerivAt (fpIntegratingFactor A B)
      (Real.exp (2 * ∫ φ in (0 : ℝ)..θ, A φ / B φ) * (2 * (A θ / B θ))) θ := by
    have hfn : fpIntegratingFactor A B =
        fun u ↦ Real.exp (2 * ∫ φ in (0 : ℝ)..u, A φ / B φ) := by
      ext u
      exact fpIntegratingFactor_def A B u
    rw [hfn]
    exact hmul.exp
  convert hcomp using 1
  rw [fpIntegratingFactor_def]
  ring

/-- Integrating-factor differential identity
$\frac{d}{d\theta}\!\left[\frac{B(\theta)\rho_{\mathrm{st}}(\theta)}{f(\theta)}\right] =
-\frac{2J(\theta)}{f(\theta)}$
from Eq. (6a) of `arXiv:2312.09581v1`. -/
theorem hasDerivAt_div_fpIntegratingFactor {A B ρ : ℝ → ℝ} {J θ : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hB0 : ∀ φ, B φ ≠ 0)
    (hflux : steadyFlux A B ρ θ = J)
    (hBρ : DifferentiableAt ℝ (fun φ ↦ B φ * ρ φ) θ) :
    HasDerivAt (fun φ ↦ B φ * ρ φ / fpIntegratingFactor A B φ)
      (-2 * J / fpIntegratingFactor A B θ) θ := by
  have hf := hasDerivAt_fpIntegratingFactor hA hB hB0 θ
  have hf0 := fpIntegratingFactor_ne_zero A B θ
  have hdiv := hBρ.hasDerivAt.div hf hf0
  convert hdiv using 1
  have hJ : A θ * ρ θ - (1 / 2) * deriv (fun φ ↦ B φ * ρ φ) θ = J := by
    rw [← steadyFlux_def]
    exact hflux
  have hBθ := hB0 θ
  field_simp [hf0, hBθ]
  linarith

/-- General steady-state solution formula in terms of the constant flux $J$ and
$\rho_{\mathrm{st}}(0)$ from Eq. (7a) of `arXiv:2312.09581v1`. -/
theorem steadyState_eq_of_const_flux {A B ρ : ℝ → ℝ} {J : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hB0 : ∀ φ, B φ ≠ 0)
    (hflux : ∀ φ, steadyFlux A B ρ φ = J)
    (hBρ : Differentiable ℝ (fun φ ↦ B φ * ρ φ)) (θ : ℝ) :
    ρ θ = (B 0 / B θ) * (fpIntegratingFactor A B θ / fpIntegratingFactor A B 0) * ρ 0 -
      2 * J * (fpIntegratingFactor A B θ / B θ) *
        ∫ φ in (0 : ℝ)..θ, (fpIntegratingFactor A B φ)⁻¹ := by
  have hf_cont : Continuous (fpIntegratingFactor A B) :=
    Differentiable.continuous fun φ ↦ (hasDerivAt_fpIntegratingFactor hA hB hB0 φ).differentiableAt
  have hrhs_cont : Continuous (fun φ ↦ -2 * J / fpIntegratingFactor A B φ) :=
    continuous_const.div hf_cont (fpIntegratingFactor_ne_zero A B)
  have hftc := integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ hasDerivAt_div_fpIntegratingFactor hA hB hB0 (hflux φ) (hBρ φ))
    (hrhs_cont.intervalIntegrable 0 θ)
  have hmul_int : ∫ φ in (0 : ℝ)..θ, (-2 * J / fpIntegratingFactor A B φ) =
      (-2 * J) * ∫ φ in (0 : ℝ)..θ, (fpIntegratingFactor A B φ)⁻¹ := by
    simp only [div_eq_mul_inv]
    exact intervalIntegral.integral_const_mul (-2 * J) (fun φ ↦ (fpIntegratingFactor A B φ)⁻¹)
  rw [hmul_int] at hftc
  have hfθ := fpIntegratingFactor_ne_zero A B θ
  have hf0 := fpIntegratingFactor_ne_zero A B 0
  have hBθ := hB0 θ
  have hstep :
      (B θ * ρ θ / fpIntegratingFactor A B θ) * (fpIntegratingFactor A B θ / B θ) =
        (B 0 * ρ 0 / fpIntegratingFactor A B 0 +
          (-2 * J) * ∫ φ in (0 : ℝ)..θ, (fpIntegratingFactor A B φ)⁻¹) *
          (fpIntegratingFactor A B θ / B θ) := by
    congr 1
    linarith
  calc
    ρ θ = (B θ * ρ θ / fpIntegratingFactor A B θ) * (fpIntegratingFactor A B θ / B θ) := by
          field_simp [hfθ, hBθ]
    _ = (B 0 * ρ 0 / fpIntegratingFactor A B 0 +
          (-2 * J) * ∫ φ in (0 : ℝ)..θ, (fpIntegratingFactor A B φ)⁻¹) *
          (fpIntegratingFactor A B θ / B θ) := hstep
    _ = (B 0 / B θ) * (fpIntegratingFactor A B θ / fpIntegratingFactor A B 0) * ρ 0 -
          2 * J * (fpIntegratingFactor A B θ / B θ) *
            ∫ φ in (0 : ℝ)..θ, (fpIntegratingFactor A B φ)⁻¹ := by
          field_simp [hf0, hBθ]
          ring

/-- Evaluation of Eq. (7a) at $\theta = 2\pi$ under periodic boundary condition
$\rho_{\mathrm{st}}(2\pi) = \rho_{\mathrm{st}}(0)$, yielding the steady-state probability current
$J$ in Eq. (9a) of `arXiv:2312.09581v1`. -/
theorem steadyFlux_eq_of_periodic {A B ρ : ℝ → ℝ} {J : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hB0 : ∀ φ, B φ ≠ 0)
    (hflux : ∀ φ, steadyFlux A B ρ φ = J)
    (hBρ : Differentiable ℝ (fun φ ↦ B φ * ρ φ))
    (hper : ρ (2 * Real.pi) = ρ 0)
    (hint : ∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹ ≠ 0) :
    J = ((B 0 / fpIntegratingFactor A B 0 -
          B (2 * Real.pi) / fpIntegratingFactor A B (2 * Real.pi)) * ρ 0) /
        (2 * ∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹) := by
  have h8a := steadyState_eq_of_const_flux hA hB hB0 hflux hBρ (2 * Real.pi)
  rw [hper] at h8a
  have hf0 := fpIntegratingFactor_ne_zero A B 0
  have hf2 := fpIntegratingFactor_ne_zero A B (2 * Real.pi)
  have hB2 := hB0 (2 * Real.pi)
  have hmul :
      ρ 0 * (B (2 * Real.pi) / fpIntegratingFactor A B (2 * Real.pi)) =
        ((B 0 / B (2 * Real.pi)) *
            (fpIntegratingFactor A B (2 * Real.pi) / fpIntegratingFactor A B 0) * ρ 0 -
          2 * J * (fpIntegratingFactor A B (2 * Real.pi) / B (2 * Real.pi)) *
            ∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹) *
        (B (2 * Real.pi) / fpIntegratingFactor A B (2 * Real.pi)) :=
    congrArg (fun x ↦ x * (B (2 * Real.pi) / fpIntegratingFactor A B (2 * Real.pi))) h8a
  have hlin :
      2 * J * (∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹) =
        (B 0 / fpIntegratingFactor A B 0 -
          B (2 * Real.pi) / fpIntegratingFactor A B (2 * Real.pi)) * ρ 0 := by
    have hsimp :
        ((B 0 / B (2 * Real.pi)) *
            (fpIntegratingFactor A B (2 * Real.pi) / fpIntegratingFactor A B 0) * ρ 0 -
          2 * J * (fpIntegratingFactor A B (2 * Real.pi) / B (2 * Real.pi)) *
            ∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹) *
        (B (2 * Real.pi) / fpIntegratingFactor A B (2 * Real.pi)) =
        (B 0 / fpIntegratingFactor A B 0) * ρ 0 -
          2 * J * ∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹ := by
      field_simp [hf0, hf2, hB2]
    rw [hsimp] at hmul
    linarith
  rw [eq_div_iff (mul_ne_zero two_ne_zero hint)]
  linarith

/-- General periodic steady-state solution formula in Eq. (10a) of `arXiv:2312.09581v1`. -/
theorem steadyState_periodic_formula {A B ρ : ℝ → ℝ} {J : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hB0 : ∀ φ, B φ ≠ 0)
    (hflux : ∀ φ, steadyFlux A B ρ φ = J)
    (hBρ : Differentiable ℝ (fun φ ↦ B φ * ρ φ))
    (hper : ρ (2 * Real.pi) = ρ 0)
    (hint : ∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹ ≠ 0) (θ : ℝ) :
    ρ θ =
      ((B 0 / fpIntegratingFactor A B 0) *
          (∫ φ in θ..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹) +
        (B (2 * Real.pi) / fpIntegratingFactor A B (2 * Real.pi)) *
          (∫ φ in (0 : ℝ)..θ, (fpIntegratingFactor A B φ)⁻¹)) /
      ((B θ / fpIntegratingFactor A B θ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹)) * ρ 0 := by
  have h7a := steadyState_eq_of_const_flux hA hB hB0 hflux hBρ θ
  have h9a := steadyFlux_eq_of_periodic hA hB hB0 hflux hBρ hper hint
  have hf_cont : Continuous (fpIntegratingFactor A B) :=
    Differentiable.continuous fun φ ↦ (hasDerivAt_fpIntegratingFactor hA hB hB0 φ).differentiableAt
  have hinv_cont : Continuous (fun φ ↦ (fpIntegratingFactor A B φ)⁻¹) :=
    hf_cont.inv₀ (fpIntegratingFactor_ne_zero A B)
  have hsplit :
      (∫ φ in (0 : ℝ)..θ, (fpIntegratingFactor A B φ)⁻¹) +
        (∫ φ in θ..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (fpIntegratingFactor A B φ)⁻¹ :=
    integral_add_adjacent_intervals
      (hinv_cont.intervalIntegrable 0 θ) (hinv_cont.intervalIntegrable θ (2 * Real.pi))
  have hf0 := fpIntegratingFactor_ne_zero A B 0
  have hfθ := fpIntegratingFactor_ne_zero A B θ
  have hf2 := fpIntegratingFactor_ne_zero A B (2 * Real.pi)
  have hBθ := hB0 θ
  rw [h7a, h9a, ← hsplit]
  rw [← hsplit] at hint
  field_simp [hf0, hfθ, hf2, hBθ, hint]
  ring

/-! ### Section III.A (Eqs. 10, 12, 15, 17): Kuramoto Angular Langevin Steady State -/

/-- Matching the stationary Fokker–Planck equation Eq. (10)
$\frac{d}{d\theta}[(Kr\sin\theta)\rho_{\mathrm{st}}(\theta)] +
D\frac{d^2}{d\theta^2}\rho_{\mathrm{st}}(\theta) = 0$
with Eq. (2a) under $A(\theta) = -Kr\sin\theta$ and $B(\theta) = 2D$. -/
theorem kuramoto_steadyFokkerPlanckRes_eq (K r D : ℝ) {ρ : ℝ → ℝ}
    (hρ : Differentiable ℝ ρ) (θ : ℝ) :
    steadyFokkerPlanckRes (fun φ ↦ -(K * r * Real.sin φ)) (fun _ ↦ 2 * D) ρ θ =
      deriv (fun φ ↦ K * r * Real.sin φ * ρ φ) θ + D * deriv (deriv ρ) θ := by
  have h1 : (fun φ ↦ -(K * r * Real.sin φ) * ρ φ) =
      fun φ ↦ -(K * r * Real.sin φ * ρ φ) := by
    ext φ
    ring
  have hdiff_prod : DifferentiableAt ℝ (fun φ ↦ K * r * Real.sin φ * ρ φ) θ :=
    (Real.differentiableAt_sin.const_mul (K * r)).mul (hρ θ)
  have hd_neg : deriv (fun φ ↦ -(K * r * Real.sin φ * ρ φ)) θ =
      -deriv (fun φ ↦ K * r * Real.sin φ * ρ φ) θ :=
    hdiff_prod.hasDerivAt.neg.deriv
  have h2 : deriv (fun φ ↦ (2 * D) * ρ φ) = fun φ ↦ (2 * D) * deriv ρ φ := by
    ext φ
    exact deriv_const_mul (2 * D) (hρ φ)
  rw [steadyFokkerPlanckRes_def, h1, hd_neg, neg_neg, h2, deriv_const_mul_field]
  ring

/-- Relation between the general steady flux Eq. (3a) under $A(\theta) = -Kr\sin\theta$,
$B(\theta) = 2D$ and the probability current Eq. (12). -/
theorem kuramoto_steadyFlux_eq (K r D : ℝ) {ρ : ℝ → ℝ} {θ : ℝ}
    (hρ : DifferentiableAt ℝ ρ θ) :
    steadyFlux (fun φ ↦ -(K * r * Real.sin φ)) (fun _ ↦ 2 * D) ρ θ =
      -(K * r * Real.sin θ * ρ θ + D * deriv ρ θ) := by
  rw [steadyFlux_def, deriv_const_mul (2 * D) hρ]
  ring

/-- Algebraic note on Appendix A line 394: substituting $A(\theta) = Kr\sin\theta$ and
$B(\theta) = -D/2$ into $2 A(\theta)/B(\theta)$ yields $-4Kr\sin\theta / D$, whereas Eq. (15) uses
$-Kr\sin\theta / D$ (corresponding to $A(\theta) = -Kr\sin\theta$ and $B(\theta) = 2D$). -/
theorem appendixA_drift_diffusion_ratio_note (K r D θ : ℝ) (hD : D ≠ 0) :
    2 * ((K * r * Real.sin θ) / (-(D / 2))) = -4 * K * r * Real.sin θ / D ∧
      2 * ((-(K * r * Real.sin θ)) / (2 * D)) = -(K * r * Real.sin θ / D) := by
  constructor
  · field_simp [hD]
    ring
  · field_simp [hD]

/-- Exact evaluation of the integrating factor Eq. (4a) for $A(\theta) = -Kr\sin\theta$ and
$B(\theta) = 2D$ ($D \ne 0$), matching Eq. (15) up to the constant factor $\exp(-Kr/D)$. -/
theorem kuramoto_fpIntegratingFactor_eq (K r D θ : ℝ) (hD : D ≠ 0) :
    fpIntegratingFactor (fun φ ↦ -(K * r * Real.sin φ)) (fun _ ↦ 2 * D) θ =
      Real.exp ((K * r / D) * (Real.cos θ - 1)) := by
  rw [fpIntegratingFactor_def]
  congr 1
  have hratio : (fun φ ↦ -(K * r * Real.sin φ) / (2 * D)) =
      fun φ ↦ (-(K * r / (2 * D))) * Real.sin φ := by
    ext φ
    field_simp [hD]
  have hcos_deriv : ∀ φ, HasDerivAt (fun ψ ↦ -Real.cos ψ) (Real.sin φ) φ := fun φ ↦ by
    convert (Real.hasDerivAt_cos φ).neg using 1
    ring
  have hsin_int : ∫ φ in (0 : ℝ)..θ, Real.sin φ = 1 - Real.cos θ := by
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun φ _ ↦ hcos_deriv φ) (Real.continuous_sin.intervalIntegrable 0 θ)
    simp [Real.cos_zero] at hftc ⊢
  rw [hratio, intervalIntegral.integral_const_mul, hsin_int]
  field_simp [hD]
  ring

/-- Periodicity boundary value $f(2\pi) = 1$ for the Kuramoto integrating factor ($D \ne 0$). -/
theorem kuramoto_fpIntegratingFactor_two_pi (K r D : ℝ) (hD : D ≠ 0) :
    fpIntegratingFactor (fun φ ↦ -(K * r * Real.sin φ)) (fun _ ↦ 2 * D) (2 * Real.pi) = 1 := by
  rw [kuramoto_fpIntegratingFactor_eq K r D (2 * Real.pi) hD, Real.cos_two_pi, sub_self, mul_zero,
    Real.exp_zero]

/-- Vanishing steady-state current $J = 0$ in Eq. (9a) for the periodic Kuramoto Fokker–Planck
equation ($D \ne 0$). -/
theorem kuramoto_steadyFlux_eq_zero {K r D : ℝ} {ρ : ℝ → ℝ} {J : ℝ} (hD : D ≠ 0)
    (hflux : ∀ φ, steadyFlux (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) ρ φ = J)
    (hBρ : Differentiable ℝ (fun φ ↦ (2 * D) * ρ φ))
    (hper : ρ (2 * Real.pi) = ρ 0)
    (hint : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (fpIntegratingFactor (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) φ)⁻¹ ≠ 0) :
    J = 0 := by
  have hA : Continuous (fun φ ↦ -(K * r * Real.sin φ)) :=
    (continuous_const.mul Real.continuous_sin).neg
  have hB : Continuous (fun _ : ℝ ↦ 2 * D) := continuous_const
  have hB0 : ∀ _ : ℝ, 2 * D ≠ 0 := fun _ ↦ mul_ne_zero two_ne_zero hD
  have h9a := steadyFlux_eq_of_periodic hA hB hB0 hflux hBρ hper hint
  rw [fpIntegratingFactor_zero, kuramoto_fpIntegratingFactor_two_pi K r D hD] at h9a
  simp [h9a]

/-- Simplification of Eq. (10a) for the periodic Kuramoto stationary distribution ($D \ne 0$):
$\rho_{\mathrm{st}}(\theta) = \exp\!\left(\frac{Kr}{D}(\cos\theta - 1)\right)\rho_{\mathrm{st}}(0)$.
-/
theorem kuramoto_steadyState_eq {K r D : ℝ} {ρ : ℝ → ℝ} {J : ℝ} (hD : D ≠ 0)
    (hflux : ∀ φ, steadyFlux (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) ρ φ = J)
    (hBρ : Differentiable ℝ (fun φ ↦ (2 * D) * ρ φ))
    (hper : ρ (2 * Real.pi) = ρ 0)
    (hint : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (fpIntegratingFactor (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) φ)⁻¹ ≠ 0) (θ : ℝ) :
    ρ θ = Real.exp ((K * r / D) * (Real.cos θ - 1)) * ρ 0 := by
  have hA : Continuous (fun φ ↦ -(K * r * Real.sin φ)) :=
    (continuous_const.mul Real.continuous_sin).neg
  have hB : Continuous (fun _ : ℝ ↦ 2 * D) := continuous_const
  have hB0 : ∀ _ : ℝ, 2 * D ≠ 0 := fun _ ↦ mul_ne_zero two_ne_zero hD
  have h10a := steadyState_periodic_formula hA hB hB0 hflux hBρ hper hint θ
  have hf2 := kuramoto_fpIntegratingFactor_two_pi K r D hD
  have hfθ := kuramoto_fpIntegratingFactor_eq K r D θ hD
  have hfθ_ne :
      fpIntegratingFactor (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) θ ≠ 0 :=
    fpIntegratingFactor_ne_zero _ _ θ
  have hf_cont : Continuous
      (fpIntegratingFactor (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D)) :=
    Differentiable.continuous fun φ ↦ (hasDerivAt_fpIntegratingFactor hA hB hB0 φ).differentiableAt
  have hinv_cont : Continuous (fun φ ↦
      (fpIntegratingFactor (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) φ)⁻¹) :=
    hf_cont.inv₀ (fpIntegratingFactor_ne_zero _ _)
  have hsplit :
      (∫ φ in (0 : ℝ)..θ,
        (fpIntegratingFactor (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) φ)⁻¹) +
      (∫ φ in θ..(2 * Real.pi),
        (fpIntegratingFactor (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) φ)⁻¹) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (fpIntegratingFactor (fun ψ ↦ -(K * r * Real.sin ψ)) (fun _ ↦ 2 * D) φ)⁻¹ :=
    integral_add_adjacent_intervals
      (hinv_cont.intervalIntegrable 0 θ) (hinv_cont.intervalIntegrable θ (2 * Real.pi))
  rw [fpIntegratingFactor_zero, hf2] at h10a
  rw [h10a, ← hfθ]
  rw [← hsplit] at hint
  rw [← hsplit]
  field_simp [hD, hfθ_ne, hint]
  ring

/-- Normalized von Mises stationary angular probability density
$\rho_{\mathrm{st}}(\theta) = \frac{\exp(\kappa \cos\theta)}{2\pi I_0(\kappa)}$
with $\kappa = Kr / D$ from Eq. (17) of `arXiv:2312.09581v1`. -/
def stationaryDensity (κ θ : ℝ) : ℝ :=
  Real.exp (κ * Real.cos θ) / (2 * Real.pi * Real.besselI 0 κ)

theorem stationaryDensity_def (κ θ : ℝ) :
    stationaryDensity κ θ = Real.exp (κ * Real.cos θ) / (2 * Real.pi * Real.besselI 0 κ) := by
  unfold stationaryDensity; rfl

/-- Identification of `stationaryDensity κ θ` with the real-angle lift of
`TauCeti.Probability.vonMisesPDFReal 0 κ` from `TauCeti.Probability.Distributions.VonMises.Basic`.
-/
theorem stationaryDensity_eq_vonMisesPDFReal (κ θ : ℝ) :
    stationaryDensity κ θ =
      (2 * Real.pi)⁻¹ * TauCeti.Probability.vonMisesPDFReal 0 κ (θ : AddCircle (2 * Real.pi)) := by
  have h0 : ((0 : ℝ) : AddCircle (2 * Real.pi)) = (0 : AddCircle (2 * Real.pi)) := rfl
  rw [stationaryDensity_def, ← h0, TauCeti.Probability.vonMisesPDFReal_coe_coe, sub_zero]
  ring

/-- $2\pi$-periodicity $\rho_{\mathrm{st}}(\theta + 2\pi) = \rho_{\mathrm{st}}(\theta)$ of the
stationary density in Eq. (17). -/
@[simp]
theorem stationaryDensity_periodic (κ θ : ℝ) :
    stationaryDensity κ (θ + 2 * Real.pi) = stationaryDensity κ θ := by
  rw [stationaryDensity_def, stationaryDensity_def, Real.cos_add_two_pi]

/-- Strict positivity $\rho_{\mathrm{st}}(\theta) > 0$ of the stationary density. -/
theorem stationaryDensity_pos (κ θ : ℝ) : 0 < stationaryDensity κ θ := by
  rw [stationaryDensity_def]
  exact div_pos (Real.exp_pos _) (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ))

/-- Verification that the von Mises density `stationaryDensity (K * r / D)` solves the stationary
Fokker–Planck equation Eq. (2a) / Eq. (10) for $D \ne 0$. -/
theorem stationaryDensity_solves_fp {K r D : ℝ} (hD : D ≠ 0) (θ : ℝ) :
    steadyFokkerPlanckRes (fun φ ↦ -(K * r * Real.sin φ)) (fun _ ↦ 2 * D)
      (stationaryDensity (K * r / D)) θ = 0 := by
  set κ : ℝ := K * r / D
  set C : ℝ := 2 * Real.pi * Real.besselI 0 κ
  have hC : C ≠ 0 := (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ)).ne'
  have hrho_fn : stationaryDensity κ = fun φ ↦ Real.exp (κ * Real.cos φ) * C⁻¹ := by
    ext φ
    rw [stationaryDensity_def, div_eq_mul_inv]
  have hderiv_rho : ∀ φ, HasDerivAt (stationaryDensity κ)
      (-κ * Real.sin φ * stationaryDensity κ φ) φ := by
    intro φ
    have h1 : HasDerivAt (fun ψ ↦ κ * Real.cos ψ) (κ * (-Real.sin φ)) φ :=
      (Real.hasDerivAt_cos φ).const_mul κ
    have h2 : HasDerivAt (fun ψ ↦ Real.exp (κ * Real.cos ψ))
        (Real.exp (κ * Real.cos φ) * (κ * (-Real.sin φ))) φ :=
      h1.exp
    have h3 : HasDerivAt (fun ψ ↦ Real.exp (κ * Real.cos ψ) * C⁻¹)
        ((Real.exp (κ * Real.cos φ) * (κ * (-Real.sin φ))) * C⁻¹) φ :=
      h2.mul_const C⁻¹
    rw [hrho_fn]
    convert h3 using 1
    ring
  have hdiff_rho : Differentiable ℝ (stationaryDensity κ) :=
    fun φ ↦ (hderiv_rho φ).differentiableAt
  let h : ℝ → ℝ := fun φ ↦ Real.sin φ * stationaryDensity κ φ
  have hh_diff : DifferentiableAt ℝ h θ :=
    Real.differentiableAt_sin.mul (hdiff_rho θ)
  have hA_fn : (fun φ ↦ -(K * r * Real.sin φ) * stationaryDensity κ φ) =
      fun φ ↦ (-(K * r)) * h φ := by
    ext φ
    dsimp [h]
    ring
  have hB_deriv : deriv (fun φ ↦ (2 * D) * stationaryDensity κ φ) =
      fun φ ↦ (-2 * (K * r)) * h φ := by
    ext φ
    rw [deriv_const_mul (2 * D) (hdiff_rho φ), (hderiv_rho φ).deriv]
    dsimp [h, κ]
    field_simp [hD]
  rw [steadyFokkerPlanckRes_def, hA_fn, hB_deriv,
    deriv_const_mul (-(K * r)) hh_diff, deriv_const_mul (-2 * (K * r)) hh_diff]
  ring

/-- Specialization of `stationaryDensity_solves_fp` to the uniform-noise diffusion coefficient
$D = \eta^2 / 24$ (`noiseDiffusionCoeff η`, Section II line 125) for $\eta \ne 0$. -/
theorem stationaryDensity_solves_fp_uniformNoise {K r η : ℝ} (hη : η ≠ 0) (θ : ℝ) :
    steadyFokkerPlanckRes (fun φ ↦ -(K * r * Real.sin φ))
      (fun _ ↦ 2 * noiseDiffusionCoeff η)
      (stationaryDensity (K * r / noiseDiffusionCoeff η)) θ = 0 :=
  stationaryDensity_solves_fp (noiseDiffusionCoeff_pos hη).ne' θ

/-- Normalization $\int_0^{2\pi} \rho_{\mathrm{st}}(\theta)\,d\theta = 1$ of the von Mises
stationary distribution in Eq. (17) via `Real.integral_exp_mul_cos_mul_cos`. -/
theorem stationaryDensity_integral_eq_one (κ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), stationaryDensity κ θ = 1 := by
  have hper : Function.Periodic (stationaryDensity κ) (2 * Real.pi) :=
    stationaryDensity_periodic κ
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hneg_pi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hneg_pi, zero_add] at hshift
  rw [← hshift]
  have hfn : stationaryDensity κ =
      fun θ ↦ (Real.exp (κ * Real.cos θ) * Real.cos ((0 : ℕ) * θ)) /
        (2 * Real.pi * Real.besselI 0 κ) := by
    ext θ
    rw [stationaryDensity_def]
    simp
  rw [hfn, intervalIntegral.integral_div, Real.integral_exp_mul_cos_mul_cos κ 0]
  have hden : 2 * Real.pi * Real.besselI 0 κ ≠ 0 :=
    (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ)).ne'
  simpa using div_self hden

end

end

end Papers.arxiv_2312_09581
