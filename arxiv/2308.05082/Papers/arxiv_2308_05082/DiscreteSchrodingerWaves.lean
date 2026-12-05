module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2308_05082.ContinuousTravellingWaves

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Discrete Schrödinger Travelling Waves, Spurious Modes, and Continuum Limits

This module formalizes `rem:DiscreteWaveTWSE` (`SymmetricCriticality.tex` lines 95–119) for the
9-point discrete Schrödinger equation with linear potential $V(u) = \beta u$: exact physical
wave speed branches $c_s(\Delta t, \Delta x)$, spurious algebraic branches
$c_{\tilde m}^{\mathrm{spurious}}(\Delta t)$, joint continuum convergence
$c_0(\Delta t, \Delta x) \to c_{\mathrm{cont}}$ as $(\Delta t, \Delta x) \to (0, 0)$, and
divergence $|c_{\tilde m}^{\mathrm{spurious}}(\Delta t)| \to +\infty$ as $\Delta t \to 0^+$.

## Main declarations

* `Papers.arxiv_2308_05082.discreteSETimeDeriv`,
  `Papers.arxiv_2308_05082.discreteSESpaceLaplacian`,
  `Papers.arxiv_2308_05082.discreteSEMidpointAvg`: 9-point discrete Schrödinger stencil
  operators (`eq:SEDEL`).
* `Papers.arxiv_2308_05082.discreteSEWaveSpeed`,
  `Papers.arxiv_2308_05082.spuriousSEWaveSpeed`: physical and spurious discrete wave speeds.
* `Papers.arxiv_2308_05082.discreteSETravellingWave_physical`,
  `Papers.arxiv_2308_05082.discreteSETravellingWave_spurious`: exact plane-wave solutions on
  physical and spurious branches (`rem:DiscreteWaveTWSE`).
* `Papers.arxiv_2308_05082.tendsto_discreteSEWaveSpeed`,
  `Papers.arxiv_2308_05082.tendsto_abs_spuriousSEWaveSpeed_atTop`: joint continuum limit of the
  physical branch and divergence of spurious branches.

## Source correspondence

* `SymmetricCriticality.tex`: `rem:DiscreteWaveTWSE` (lines 95–119).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2308_05082

/-! ### Discrete Schrödinger Equation Travelling Waves (`rem:DiscreteWaveTWSE`) -/

section DiscreteSchrodingerEquation

/-- The 9-point discrete time derivative $D_t \Psi(t, x)$ from `ex:DiscreteSE` (`eq:SEDEL`). -/
noncomputable def discreteSETimeDeriv (dt dx : ℝ) (Ψ : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  ((Ψ (t + dt) (x - dx) - Ψ (t - dt) (x - dx)) +
      2 * (Ψ (t + dt) x - Ψ (t - dt) x) +
      (Ψ (t + dt) (x + dx) - Ψ (t - dt) (x + dx))) / (8 * (dt : ℂ))

theorem discreteSETimeDeriv_def (dt dx : ℝ) (Ψ : ℝ → ℝ → ℂ) (t x : ℝ) :
    discreteSETimeDeriv dt dx Ψ t x =
      ((Ψ (t + dt) (x - dx) - Ψ (t - dt) (x - dx)) +
          2 * (Ψ (t + dt) x - Ψ (t - dt) x) +
          (Ψ (t + dt) (x + dx) - Ψ (t - dt) (x + dx))) / (8 * (dt : ℂ)) := rfl

/-- The 9-point discrete spatial Laplacian $D_x^2 \Psi(t, x)$ from `ex:DiscreteSE` (`eq:SEDEL`). -/
noncomputable def discreteSESpaceLaplacian (dt dx : ℝ) (Ψ : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  ((Ψ (t - dt) (x - dx) - 2 * Ψ (t - dt) x + Ψ (t - dt) (x + dx)) +
      2 * (Ψ t (x - dx) - 2 * Ψ t x + Ψ t (x + dx)) +
      (Ψ (t + dt) (x - dx) - 2 * Ψ (t + dt) x + Ψ (t + dt) (x + dx))) / (4 * (dx : ℂ) ^ 2)

theorem discreteSESpaceLaplacian_def (dt dx : ℝ) (Ψ : ℝ → ℝ → ℂ) (t x : ℝ) :
    discreteSESpaceLaplacian dt dx Ψ t x =
      ((Ψ (t - dt) (x - dx) - 2 * Ψ (t - dt) x + Ψ (t - dt) (x + dx)) +
          2 * (Ψ t (x - dx) - 2 * Ψ t x + Ψ t (x + dx)) +
          (Ψ (t + dt) (x - dx) - 2 * Ψ (t + dt) x + Ψ (t + dt) (x + dx))) /
        (4 * (dx : ℂ) ^ 2) := rfl

/-- The 9-point midpoint average $M_{\mathrm{avg}} \Psi(t, x) =
\frac{1}{4}(m^{i,j} + m^{i+1,j} + m^{i,j+1} + m^{i+1,j+1})$ appearing in `eq:SEDEL` for a
linear potential $V(u) = \beta u$. -/
noncomputable def discreteSEMidpointAvg (dt dx : ℝ) (Ψ : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  ((Ψ (t - dt) (x - dx) + 2 * Ψ (t - dt) x + Ψ (t - dt) (x + dx)) +
      2 * (Ψ t (x - dx) + 2 * Ψ t x + Ψ t (x + dx)) +
      (Ψ (t + dt) (x - dx) + 2 * Ψ (t + dt) x + Ψ (t + dt) (x + dx))) / 16

theorem discreteSEMidpointAvg_def (dt dx : ℝ) (Ψ : ℝ → ℝ → ℂ) (t x : ℝ) :
    discreteSEMidpointAvg dt dx Ψ t x =
      ((Ψ (t - dt) (x - dx) + 2 * Ψ (t - dt) x + Ψ (t - dt) (x + dx)) +
          2 * (Ψ t (x - dx) + 2 * Ψ t x + Ψ t (x + dx)) +
          (Ψ (t + dt) (x - dx) + 2 * Ψ (t + dt) x + Ψ (t + dt) (x + dx))) / 16 := rfl

/-- The midpoint average `discreteSEMidpointAvg` equals the average of the four surrounding
cell midpoints $m^{i,j}, m^{i+1,j}, m^{i,j+1}, m^{i+1,j+1}$. -/
theorem discreteSEMidpointAvg_eq_four_midpoints (dt dx : ℝ) (Ψ : ℝ → ℝ → ℂ) (t x : ℝ) :
    let cellMid (t₀ x₀ : ℝ) : ℂ :=
      (Ψ t₀ x₀ + Ψ t₀ (x₀ + dx) + Ψ (t₀ + dt) (x₀ + dx) + Ψ (t₀ + dt) x₀) / 4
    discreteSEMidpointAvg dt dx Ψ t x =
      (cellMid (t - dt) (x - dx) + cellMid t (x - dx) +
        cellMid (t - dt) x + cellMid t x) / 4 := by
  rw [discreteSEMidpointAvg_def]
  have ht : t - dt + dt = t := by ring
  have hx : x - dx + dx = x := by ring
  dsimp only
  rw [ht, hx]
  ring

private theorem cexp_plane_shift (κ α c t x δt δx : ℝ) :
    schrodingerFourierProfile κ α ((x + δx) - c * (t + δt)) =
      Complex.exp (Complex.I * (κ : ℂ) * ((δx - c * δt : ℝ) : ℂ)) *
        schrodingerFourierProfile κ α (x - c * t) := by
  rw [schrodingerFourierProfile_def, schrodingerFourierProfile_def]
  have harg : Complex.I * (κ : ℂ) * (((x + δx) - c * (t + δt) : ℝ) : ℂ) =
      Complex.I * (κ : ℂ) * ((δx - c * δt : ℝ) : ℂ) +
        Complex.I * (κ : ℂ) * ((x - c * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.exp_add]
  ring

private theorem cexp_add_inv_eq_two_cos (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * (Real.cos θ : ℂ) := by
  have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  have h2 : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

private theorem cexp_sub_inv_eq_two_I_sin (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  have h2 : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring

private theorem discreteSE_planeWave_symbol (dt dx hbar β κ c α t x : ℝ)
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) :
    let Ψ : ℝ → ℝ → ℂ := fun τ y ↦ schrodingerFourierProfile κ α (y - c * τ)
    (Complex.I * (hbar : ℂ) * discreteSETimeDeriv dt dx Ψ t x +
        discreteSESpaceLaplacian dt dx Ψ t x -
        (β : ℂ) * discreteSEMidpointAvg dt dx Ψ t x) =
      (((hbar / (2 * dt) * Real.sin (κ * c * dt) * (1 + Real.cos (κ * dx)) -
          (1 + Real.cos (κ * c * dt)) * (1 - Real.cos (κ * dx)) / dx ^ 2 -
          β / 4 * (1 + Real.cos (κ * c * dt)) * (1 + Real.cos (κ * dx)) : ℝ) : ℂ)) *
        Ψ t x := by
  set Ψ : ℝ → ℝ → ℂ := fun τ y ↦ schrodingerFourierProfile κ α (y - c * τ)
  set ex : ℂ := Complex.exp (Complex.I * ((κ * dx : ℝ) : ℂ))
  set ex' : ℂ := Complex.exp (-(Complex.I * ((κ * dx : ℝ) : ℂ)))
  set et : ℂ := Complex.exp (Complex.I * ((κ * c * dt : ℝ) : ℂ))
  set et' : ℂ := Complex.exp (-(Complex.I * ((κ * c * dt : ℝ) : ℂ)))
  have hex_sum : ex + ex' = 2 * (Real.cos (κ * dx) : ℂ) := cexp_add_inv_eq_two_cos (κ * dx)
  have het_sum : et + et' = 2 * (Real.cos (κ * c * dt) : ℂ) := cexp_add_inv_eq_two_cos (κ * c * dt)
  have het_diff : et - et' = 2 * Complex.I * (Real.sin (κ * c * dt) : ℂ) :=
    cexp_sub_inv_eq_two_I_sin (κ * c * dt)
  have hshift (δt δx : ℝ) :
      Ψ (t + δt) (x + δx) =
        Complex.exp (Complex.I * (κ : ℂ) * ((δx : ℂ))) *
          Complex.exp (-(Complex.I * (κ : ℂ) * (c : ℂ) * (δt : ℂ))) * Ψ t x := by
    dsimp [Ψ]
    rw [cexp_plane_shift, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hpp : Ψ (t + dt) (x + dx) = ex * et' * Ψ t x := by
    dsimp only [ex, et']
    rw [hshift dt dx]
    congr 2 <;> push_cast <;> ring_nf
  have hpm : Ψ (t + dt) (x - dx) = ex' * et' * Ψ t x := by
    dsimp only [ex', et']
    rw [sub_eq_add_neg, hshift dt (-dx)]
    congr 2 <;> push_cast <;> ring_nf
  have hmp : Ψ (t - dt) (x + dx) = ex * et * Ψ t x := by
    dsimp only [ex, et]
    rw [sub_eq_add_neg, hshift (-dt) dx]
    congr 2 <;> push_cast <;> ring_nf
  have hmm : Ψ (t - dt) (x - dx) = ex' * et * Ψ t x := by
    dsimp only [ex', et]
    rw [sub_eq_add_neg, sub_eq_add_neg, hshift (-dt) (-dx)]
    congr 2 <;> push_cast <;> ring_nf
  have hp0 : Ψ (t + dt) x = et' * Ψ t x := by
    dsimp only [et']
    have h := hshift dt 0
    simp only [add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
    rw [h]
    congr 2
    push_cast
    ring
  have hm0 : Ψ (t - dt) x = et * Ψ t x := by
    dsimp only [et]
    have h := hshift (-dt) 0
    rw [sub_eq_add_neg]
    simp only [add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
    rw [h]
    congr 2
    push_cast
    ring
  have h0p : Ψ t (x + dx) = ex * Ψ t x := by
    dsimp only [ex]
    have h := hshift 0 dx
    simp only [add_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h
    rw [h]
    congr 2
    push_cast
    ring
  have h0m : Ψ t (x - dx) = ex' * Ψ t x := by
    dsimp only [ex']
    have h := hshift 0 (-dx)
    rw [sub_eq_add_neg]
    simp only [add_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h
    rw [h]
    congr 2
    push_cast
    ring
  have hDt : discreteSETimeDeriv dt dx Ψ t x =
      (-(Complex.I * (Real.sin (κ * c * dt) : ℂ) * (1 + (Real.cos (κ * dx) : ℂ))) /
        (2 * (dt : ℂ))) * Ψ t x := by
    rw [discreteSETimeDeriv_def, hpm, hmm, hp0, hm0, hpp, hmp]
    have hnum : (ex' * et' * Ψ t x - ex' * et * Ψ t x) +
          2 * (et' * Ψ t x - et * Ψ t x) + (ex * et' * Ψ t x - ex * et * Ψ t x) =
        (-(et - et') * (ex + ex' + 2)) * Ψ t x := by ring
    rw [hnum, het_diff, hex_sum]
    have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
    field_simp [hdtC]
    ring
  have hDx2 : discreteSESpaceLaplacian dt dx Ψ t x =
      (-((1 + (Real.cos (κ * c * dt) : ℂ)) * (1 - (Real.cos (κ * dx) : ℂ))) /
        (dx : ℂ) ^ 2) * Ψ t x := by
    rw [discreteSESpaceLaplacian_def, hmm, hm0, hmp, h0m, h0p, hpm, hp0, hpp]
    have hnum : (ex' * et * Ψ t x - 2 * (et * Ψ t x) + ex * et * Ψ t x) +
          2 * (ex' * Ψ t x - 2 * Ψ t x + ex * Ψ t x) +
          (ex' * et' * Ψ t x - 2 * (et' * Ψ t x) + ex * et' * Ψ t x) =
        ((et + et' + 2) * (ex + ex' - 2)) * Ψ t x := by ring
    rw [hnum, het_sum, hex_sum]
    have hdxC : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
    field_simp [hdxC]
    ring
  have hM : discreteSEMidpointAvg dt dx Ψ t x =
      (((1 + (Real.cos (κ * c * dt) : ℂ)) * (1 + (Real.cos (κ * dx) : ℂ))) / 4) * Ψ t x := by
    rw [discreteSEMidpointAvg_def, hmm, hm0, hmp, h0m, h0p, hpm, hp0, hpp]
    have hnum : (ex' * et * Ψ t x + 2 * (et * Ψ t x) + ex * et * Ψ t x) +
          2 * (ex' * Ψ t x + 2 * Ψ t x + ex * Ψ t x) +
          (ex' * et' * Ψ t x + 2 * (et' * Ψ t x) + ex * et' * Ψ t x) =
        ((et + et' + 2) * (ex + ex' + 2)) * Ψ t x := by ring
    rw [hnum, het_sum, hex_sum]
    ring
  dsimp only
  rw [hDt, hDx2, hM]
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hdxC : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hdtC, hdxC]
  rw [Complex.I_sq]
  ring

/-- Physical discrete Schrödinger wave speed from `rem:DiscreteWaveTWSE`:
$c_s(\Delta t, \Delta x) = \frac{2}{\kappa \Delta t}\left(
\arctan\left(\frac{2}{\hbar} \frac{\Delta t}{\Delta x^2} \tan^2(\frac{1}{2}\kappa \Delta x)
+ \frac{\beta}{2\hbar}\Delta t\right) + s \pi\right)$. -/
noncomputable def discreteSEWaveSpeed (hbar β b dt dx : ℝ) (m s : ℤ) : ℝ :=
  let κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  2 / (κ * dt) *
    (Real.arctan (2 / hbar * (dt / dx ^ 2) * Real.tan (κ * dx / 2) ^ 2 + β / (2 * hbar) * dt) +
      (s : ℝ) * Real.pi)

theorem discreteSEWaveSpeed_def (hbar β b dt dx : ℝ) (m s : ℤ) :
    discreteSEWaveSpeed hbar β b dt dx m s =
      let κ : ℝ := 2 * Real.pi * (m : ℝ) / b
      2 / (κ * dt) *
        (Real.arctan
          (2 / hbar * (dt / dx ^ 2) * Real.tan (κ * dx / 2) ^ 2 + β / (2 * hbar) * dt) +
          (s : ℝ) * Real.pi) :=
  rfl

/-- Spurious discrete Schrödinger wave speed from `rem:DiscreteWaveTWSE`:
$c_{\tilde m}^{\mathrm{spurious}}(\Delta t) = \frac{b (2 \tilde m + 1)}{2 m \Delta t}$. -/
noncomputable def spuriousSEWaveSpeed (b dt : ℝ) (m mTilde : ℤ) : ℝ :=
  b * (2 * (mTilde : ℝ) + 1) / (2 * (m : ℝ) * dt)

theorem spuriousSEWaveSpeed_def (b dt : ℝ) (m mTilde : ℤ) :
    spuriousSEWaveSpeed b dt m mTilde =
      b * (2 * (mTilde : ℝ) + 1) / (2 * (m : ℝ) * dt) :=
  rfl

/-- Physical branch of `rem:DiscreteWaveTWSE`: for linear potential $V(u) = \beta u$,
$b > 0$, $m \in \mathbb{Z} \setminus \{0\}$, $\hbar \neq 0$, $\Delta t, \Delta x > 0$
with $\cos(\frac{1}{2} \kappa \Delta x) \neq 0$, and any $s \in \mathbb{Z}$, the plane wave
$\Psi(t, x) = \alpha e^{i \kappa (x - c t)}$ with $c = c_s(\Delta t, \Delta x)$ satisfies
the 9-point discrete Schrödinger equation
$i \hbar D_t \Psi(t, x) = - D_x^2 \Psi(t, x) + \beta M_{\mathrm{avg}} \Psi(t, x)$
for all $t, x \in \mathbb{R}$. -/
theorem discreteSETravellingWave_physical {hbar β b dt dx α : ℝ} (hhbar : hbar ≠ 0)
    (hb : 0 < b) (hdt : 0 < dt) (hdx : 0 < dx) {m : ℤ} (hm : m ≠ 0)
    (hcosx : Real.cos ((2 * Real.pi * (m : ℝ) / b) * dx / 2) ≠ 0) (s : ℤ) (t x : ℝ) :
    let κ : ℝ := 2 * Real.pi * (m : ℝ) / b
    let c : ℝ := discreteSEWaveSpeed hbar β b dt dx m s
    let Ψ : ℝ → ℝ → ℂ := fun τ y ↦ schrodingerFourierProfile κ α (y - c * τ)
    Complex.I * (hbar : ℂ) * discreteSETimeDeriv dt dx Ψ t x =
      -discreteSESpaceLaplacian dt dx Ψ t x + (β : ℂ) * discreteSEMidpointAvg dt dx Ψ t x := by
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  set c : ℝ := discreteSEWaveSpeed hbar β b dt dx m s
  set Ψ : ℝ → ℝ → ℂ := fun τ y ↦ schrodingerFourierProfile κ α (y - c * τ)
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hκ : κ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR) hb.ne'
  set A : ℝ := 2 / hbar * (dt / dx ^ 2) * Real.tan (κ * dx / 2) ^ 2 + β / (2 * hbar) * dt
  set θ : ℝ := Real.arctan A + (s : ℝ) * Real.pi
  have hκcdt : κ * c * dt = 2 * θ := by
    have hc_eq : c = 2 / (κ * dt) * θ := by rw [← discreteSEWaveSpeed_def]
    rw [hc_eq]
    field_simp [hκ, hdt.ne']
  have htanθ : Real.tan θ = A := by
    dsimp [θ]
    rw [Real.tan_add_int_mul_pi, Real.tan_arctan]
  have hcosθ : Real.cos θ ≠ 0 := by
    dsimp [θ]
    rw [Real.cos_add_int_mul_pi]
    have hcos_pos : 0 < Real.cos (Real.arctan A) := Real.cos_arctan_pos A
    have hsign : (-1 : ℝ) ^ s ≠ 0 := zpow_ne_zero s (by norm_num)
    exact mul_ne_zero hsign hcos_pos.ne'
  have hsin_2θ : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hcos_2θ : 1 + Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  have hcos_x_add : 1 + Real.cos (κ * dx) = 2 * Real.cos (κ * dx / 2) ^ 2 := by
    have h := Real.cos_two_mul (κ * dx / 2)
    have h2 : 2 * (κ * dx / 2) = κ * dx := by ring
    rw [h2] at h
    linarith
  have hcos_x_sub : 1 - Real.cos (κ * dx) = 2 * Real.sin (κ * dx / 2) ^ 2 := by
    have h := Real.cos_two_mul' (κ * dx / 2)
    have h2 : 2 * (κ * dx / 2) = κ * dx := by ring
    rw [h2] at h
    have hsq := Real.sin_sq_add_cos_sq (κ * dx / 2)
    linarith
  have hsym_zero :
      hbar / (2 * dt) * Real.sin (κ * c * dt) * (1 + Real.cos (κ * dx)) -
        (1 + Real.cos (κ * c * dt)) * (1 - Real.cos (κ * dx)) / dx ^ 2 -
        β / 4 * (1 + Real.cos (κ * c * dt)) * (1 + Real.cos (κ * dx)) = 0 := by
    rw [hκcdt, hsin_2θ, hcos_2θ, hcos_x_add, hcos_x_sub]
    have hsinθ : Real.sin θ = A * Real.cos θ := by
      have hdef : A = Real.sin θ / Real.cos θ := by
        rw [← htanθ, Real.tan_eq_sin_div_cos]
      exact ((eq_div_iff hcosθ).mp hdef).symm
    have hsinx : Real.sin (κ * dx / 2) = Real.tan (κ * dx / 2) * Real.cos (κ * dx / 2) := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcosx]
    rw [hsinθ, hsinx]
    dsimp [A]
    field_simp [hhbar, hdt.ne', hdx.ne']
    ring
  have hcomb := discreteSE_planeWave_symbol dt dx hbar β κ c α t x hdt.ne' hdx.ne'
  dsimp only at hcomb ⊢
  rw [hsym_zero, Complex.ofReal_zero, zero_mul] at hcomb
  exact eq_of_sub_eq_zero (by linear_combination hcomb)

/-- Spurious branch of `rem:DiscreteWaveTWSE`: for every $\tilde m \in \mathbb{Z}$ and
$c = \frac{b (2 \tilde m + 1)}{2 m \Delta t}$, the plane wave
$\Psi(t, x) = \alpha e^{i \kappa (x - c t)}$ satisfies the 9-point discrete Schrödinger equation
$i \hbar D_t \Psi(t, x) = - D_x^2 \Psi(t, x) + \beta M_{\mathrm{avg}} \Psi(t, x)$
for all $t, x \in \mathbb{R}$, because both $\sin(\kappa c \Delta t) = 0$ and
$1 + \cos(\kappa c \Delta t) = 0$. -/
theorem discreteSETravellingWave_spurious {hbar β b dt dx α : ℝ} (hb : 0 < b)
    (hdt : 0 < dt) (hdx : 0 < dx) {m : ℤ} (hm : m ≠ 0) (mTilde : ℤ) (t x : ℝ) :
    let κ : ℝ := 2 * Real.pi * (m : ℝ) / b
    let c : ℝ := spuriousSEWaveSpeed b dt m mTilde
    let Ψ : ℝ → ℝ → ℂ := fun τ y ↦ schrodingerFourierProfile κ α (y - c * τ)
    Complex.I * (hbar : ℂ) * discreteSETimeDeriv dt dx Ψ t x =
      -discreteSESpaceLaplacian dt dx Ψ t x + (β : ℂ) * discreteSEMidpointAvg dt dx Ψ t x := by
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  set c : ℝ := spuriousSEWaveSpeed b dt m mTilde
  set Ψ : ℝ → ℝ → ℂ := fun τ y ↦ schrodingerFourierProfile κ α (y - c * τ)
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have harg : κ * c * dt = Real.pi + (mTilde : ℝ) * (2 * Real.pi) := by
    dsimp [κ, c]
    rw [spuriousSEWaveSpeed_def]
    field_simp [hb.ne', hmR, hdt.ne']
    ring
  have hsin : Real.sin (κ * c * dt) = 0 := by
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi]
  have hcos : Real.cos (κ * c * dt) = -1 := by
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hcomb := discreteSE_planeWave_symbol dt dx hbar β κ c α t x hdt.ne' hdx.ne'
  dsimp only at hcomb ⊢
  rw [hsin, hcos] at hcomb
  have hzero : hbar / (2 * dt) * 0 * (1 + Real.cos (κ * dx)) -
      (1 + -1) * (1 - Real.cos (κ * dx)) / dx ^ 2 -
      β / 4 * (1 + -1) * (1 + Real.cos (κ * dx)) = 0 := by ring
  rw [hzero, Complex.ofReal_zero, zero_mul] at hcomb
  exact eq_of_sub_eq_zero (by linear_combination hcomb)

/-- Auxiliary slope limit: $\lim_{y \to 0} \frac{\tan(a y)}{y} = a$. -/
private theorem tendsto_tan_mul_div_zero (a : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.tan (a * y) / y) (𝓝[≠] 0) (𝓝 a) := by
  have hderiv : HasDerivAt (fun y : ℝ ↦ Real.tan (a * y)) a 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ a * y) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have htan : HasDerivAt Real.tan (1 / Real.cos (a * 0) ^ 2) (a * 0) :=
      Real.hasDerivAt_tan (by simp)
    have hc : HasDerivAt (fun y : ℝ ↦ Real.tan (a * y))
        ((1 / Real.cos (a * 0) ^ 2) * a) 0 := htan.comp 0 h1
    refine hc.congr_deriv ?_
    simp
  have hslope := hderiv.tendsto_slope_zero
  simpa [smul_eq_mul, div_eq_inv_mul] using hslope

/-- Auxiliary arctangent slope limit: if $A(p) \to L$ and $t(p) \to 0$ with $t(p) \neq 0$
eventually, then $\frac{\arctan(t(p) A(p))}{t(p)} \to L$. -/
private theorem tendsto_arctan_mul_div {α : Type*} {l : Filter α} {t A : α → ℝ} {L : ℝ}
    (ht0 : Tendsto t l (𝓝 0)) (htne : ∀ᶠ p in l, t p ≠ 0) (hA : Tendsto A l (𝓝 L)) :
    Tendsto (fun p ↦ Real.arctan (t p * A p) / t p) l (𝓝 L) := by
  have hderiv : HasDerivAt Real.arctan 1 0 := by
    simpa using Real.hasDerivAt_arctan 0
  have hslope : Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_inv_mul, Real.arctan_zero] using hderiv.tendsto_slope_zero
  let g : ℝ → ℝ := fun u ↦ if u = 0 then 1 else Real.arctan u / u
  have hg : Tendsto g (𝓝 0) (𝓝 1) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    obtain ⟨δ, hδ, hbound⟩ := hslope ε hε
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0
      simpa [g] using hε
    · simpa [g, hu0] using hbound hu0 hu
  have htA0 : Tendsto (fun p ↦ t p * A p) l (𝓝 0) := by
    simpa using ht0.mul hA
  have hprod : Tendsto (fun p ↦ g (t p * A p) * A p) l (𝓝 (1 * L)) :=
    (hg.comp htA0).mul hA
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [htne] with p htp
  by_cases hAp : A p = 0
  · simp [g, hAp]
  · have hmul_ne : t p * A p ≠ 0 := mul_ne_zero htp hAp
    simp only [g, hmul_ne, ↓reduceIte]
    field_simp [htp, hAp]

/-- Joint asymptotic convergence of the physical ($s = 0$) discrete Schrödinger wave speed
(`rem:DiscreteWaveTWSE`): as $(\Delta t, \Delta x) \to (0, 0)$ in
$\mathbb{R}_{>0} \times \mathbb{R}_{>0}$ (with no coupling between $\Delta t$ and $\Delta x$),
$c_0(\Delta t, \Delta x) \to \frac{2\pi m}{\hbar b} + \frac{b \beta}{2\pi m \hbar}$,
the exact continuous NLS wave speed for $V(u) = \beta u$. -/
theorem tendsto_discreteSEWaveSpeed {hbar β b : ℝ} (hhbar : hbar ≠ 0) (hb : 0 < b)
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ discreteSEWaveSpeed hbar β b p.1 p.2 m 0)
      (𝓝[Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)] (0, 0))
      (𝓝 (continuousSEWaveSpeed hbar b m β)) := by
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hκ : κ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR) hb.ne'
  set l : Filter (ℝ × ℝ) := 𝓝[Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)] (0, 0)
  have hfst_pos : ∀ᶠ p : ℝ × ℝ in l, 0 < p.1 :=
    eventually_nhdsWithin_of_forall fun _ hp ↦ hp.1
  have hsnd_pos : ∀ᶠ p : ℝ × ℝ in l, 0 < p.2 :=
    eventually_nhdsWithin_of_forall fun _ hp ↦ hp.2
  have hfst0 : Tendsto (fun p : ℝ × ℝ ↦ p.1) l (𝓝 0) :=
    (continuous_fst.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
  have hsnd0 : Tendsto (fun p : ℝ × ℝ ↦ p.2) l (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(continuous_snd.tendsto (0, 0)).mono_left nhdsWithin_le_nhds,
      hsnd_pos.mono fun _ h ↦ h.ne'⟩
  have htan : Tendsto (fun p : ℝ × ℝ ↦ Real.tan (κ / 2 * p.2) / p.2) l (𝓝 (κ / 2)) :=
    (tendsto_tan_mul_div_zero (κ / 2)).comp hsnd0
  let A : ℝ × ℝ → ℝ := fun p ↦
    2 / hbar * (Real.tan (κ / 2 * p.2) / p.2) ^ 2 + β / (2 * hbar)
  have hA : Tendsto A l (𝓝 (2 / hbar * (κ / 2) ^ 2 + β / (2 * hbar))) :=
    ((htan.pow 2).const_mul (2 / hbar)).add tendsto_const_nhds
  have hquot := tendsto_arctan_mul_div hfst0 (hfst_pos.mono fun _ h ↦ h.ne') hA
  have hscaled := hquot.const_mul (2 / κ)
  have htarget : 2 / κ * (2 / hbar * (κ / 2) ^ 2 + β / (2 * hbar)) =
      continuousSEWaveSpeed hbar b m β := by
    rw [continuousSEWaveSpeed_def]
    dsimp [κ]
    field_simp [hhbar, hb.ne', hmR, Real.pi_ne_zero]
  rw [htarget] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [hfst_pos, hsnd_pos] with p hp1 hp2
  have hspeed : discreteSEWaveSpeed hbar β b p.1 p.2 m 0 =
      2 / (κ * p.1) *
        Real.arctan (2 / hbar * (p.1 / p.2 ^ 2) * Real.tan (κ * p.2 / 2) ^ 2 +
          β / (2 * hbar) * p.1) := by
    simp [discreteSEWaveSpeed_def, κ]
  rw [hspeed]
  dsimp only [A]
  have harg : p.1 * (2 / hbar * (Real.tan (κ / 2 * p.2) / p.2) ^ 2 + β / (2 * hbar)) =
      2 / hbar * (p.1 / p.2 ^ 2) * Real.tan (κ * p.2 / 2) ^ 2 + β / (2 * hbar) * p.1 := by
    have hhalf : κ / 2 * p.2 = κ * p.2 / 2 := by ring
    rw [hhalf]
    field_simp [hp2.ne', hhbar]
  rw [harg]
  field_simp [hκ, hp1.ne']

/-- Divergence of spurious discrete Schrödinger wave speeds (`rem:DiscreteWaveTWSE`):
for $b > 0$, $m \in \mathbb{Z} \setminus \{0\}$, and any $\tilde m \in \mathbb{Z}$,
$|c_{\tilde m}^{\mathrm{spurious}}(\Delta t)| \to +\infty$ as $\Delta t \to 0^+$. -/
theorem tendsto_abs_spuriousSEWaveSpeed_atTop {b : ℝ} (hb : 0 < b) {m : ℤ} (hm : m ≠ 0)
    (mTilde : ℤ) :
    Tendsto (fun dt : ℝ ↦ |spuriousSEWaveSpeed b dt m mTilde|) (𝓝[>] 0) atTop := by
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hodd : (2 * (mTilde : ℝ) + 1) ≠ 0 := by
    intro h
    have h2 : (2 * mTilde + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  set C : ℝ := |b * (2 * (mTilde : ℝ) + 1) / (2 * (m : ℝ))|
  have hC : 0 < C := abs_pos.mpr (div_ne_zero (mul_ne_zero hb.ne' hodd)
    (mul_ne_zero two_ne_zero hmR))
  have hinv : Tendsto (fun dt : ℝ ↦ dt⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun dt : ℝ ↦ C * dt⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hC hinv
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  dsimp only [C]
  rw [spuriousSEWaveSpeed_def]
  have hrew : b * (2 * (mTilde : ℝ) + 1) / (2 * (m : ℝ) * dt) =
      (b * (2 * (mTilde : ℝ) + 1) / (2 * (m : ℝ))) * dt⁻¹ := by
    field_simp [hmR, hdt.ne']
  rw [hrew, abs_mul, abs_inv, abs_of_pos hdt]

end DiscreteSchrodingerEquation

end Papers.arxiv_2308_05082
