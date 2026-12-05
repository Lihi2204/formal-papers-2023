module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Travelling Waves and Lattice Periodicity

This module formalizes the travelling-wave symmetry characterization, discrete lattice
periodicity condition, and continuous dispersion relations for the linear wave equation and
nonlinear Schrödinger equation (`SymmetricCriticality.tex` Section 5).

## Main declarations

* `Papers.arxiv_2308_05082.isTravellingWave_iff`: shift invariance vs profile form
  `u(t, x) = f(x - c t)`.
* `Papers.arxiv_2308_05082.discreteLattice_periodic_of_ratio`,
  `Papers.arxiv_2308_05082.discreteLattice_ratio_of_injective_periodic`,
  `Papers.arxiv_2308_05082.discreteLattice_inverted_ratio_counterexample`: discrete lattice
  periodicity along `(k₀, k₁)` under `c Δt / Δx = k₁ / k₀`.
* `Papers.arxiv_2308_05082.waveFourierProfile`,
  `Papers.arxiv_2308_05082.waveFourierProfile_ode_iff`,
  `Papers.arxiv_2308_05082.waveFourierTravellingWave_solves_pde`: continuous linear wave
  dispersion relation (`ex:PSCWave`).
* `Papers.arxiv_2308_05082.schrodingerFourierProfile`,
  `Papers.arxiv_2308_05082.continuousSEWaveSpeed`,
  `Papers.arxiv_2308_05082.schrodingerTravellingWave_solves_nls_iff`,
  `Papers.arxiv_2308_05082.schrodingerWaveSpeed_printed_counterexample`: continuous NLS plane
  waves and erratum counterexample (`eq:WaveSpeedSE`).

## Source correspondence

* `SymmetricCriticality.tex`: lines 9–14, `ex:PSCWave` (lines 46–61), and Example "PSC in
  Schrödinger equation" (lines 64–73, `eq:WaveSpeedSE`).

## Formalization Notes

* `SymmetricCriticality.tex` line 13 prints `c Δt / Δx = k₀ / k₁` instead of `k₁ / k₀`.
* `SymmetricCriticality.tex` line 57 prints `l²` for spatial period `b²`.
* `SymmetricCriticality.tex` line 71 (`eq:WaveSpeedSE`) omits the `+` sign and factor `m` in the
  second denominator of the continuous NLS wave speed.
-/


@[expose] public section

open Filter Topology

namespace Papers.arxiv_2308_05082

/-! ### 1. Continuous Travelling Waves and Discrete Lattice Periodicity -/

section TravellingWaveCharacterization

/-- A field $u : \mathbb{R} \times \mathbb{R} \to E$ is invariant under the travelling-wave
translation $(t, x) \mapsto (t + s, x + c s)$ if and only if $u(t, x) = f(x - c t)$ for some
profile $f : \mathbb{R} \to E$. -/
theorem isTravellingWave_iff {E : Type*} (u : ℝ → ℝ → E) (c : ℝ) :
    (∀ t x s : ℝ, u (t + s) (x + c * s) = u t x) ↔
      ∃ f : ℝ → E, ∀ t x : ℝ, u t x = f (x - c * t) := by
  constructor
  · intro h
    refine ⟨fun ξ ↦ u 0 ξ, fun t x ↦ ?_⟩
    have h0 := h t x (-t)
    have ht : t + -t = 0 := by ring
    have hx : x + c * (-t) = x - c * t := by ring
    rw [ht, hx] at h0
    exact h0.symm
  · rintro ⟨f, hf⟩ t x s
    rw [hf, hf]
    congr 1
    ring

/-- A travelling wave $u(t, x) = f(x - c t)$ is $b$-periodic in the spatial variable $x$
if and only if its profile $f$ is $b$-periodic. -/
theorem travellingWave_spatial_periodic_iff {E : Type*} (f : ℝ → E) (c b : ℝ) :
    (∀ t x : ℝ, f ((x + b) - c * t) = f (x - c * t)) ↔
      ∀ ξ : ℝ, f (ξ + b) = f ξ := by
  constructor
  · intro h ξ
    simpa using h 0 ξ
  · intro h t x
    have hring : x + b - c * t = (x - c * t) + b := by ring
    rw [hring, h]

/-- Discrete lattice periodicity: if $\Delta t, \Delta x > 0$, $k_0 \in \mathbb{Z} \setminus \{0\}$,
and $k_1 \in \mathbb{Z}$ satisfy $\frac{c \Delta t}{\Delta x} = \frac{k_1}{k_0}$, then for every
profile $f : \mathbb{R} \to E$ the sampled field $u(i, j) = f(j \Delta x - c i \Delta t)$ is
periodic along $(k_0, k_1)$:
$u(i + z k_0, j + z k_1) = u(i, j)$ for all $i, j, z \in \mathbb{Z}$. -/
theorem discreteLattice_periodic_of_ratio {E : Type*} (f : ℝ → E) {c dt dx : ℝ}
    (hdx : dx ≠ 0) {k₀ k₁ : ℤ} (hk₀ : k₀ ≠ 0)
    (hratio : c * dt / dx = (k₁ : ℝ) / (k₀ : ℝ)) (i j z : ℤ) :
    f (((j + z * k₁ : ℤ) : ℝ) * dx - c * ((i + z * k₀ : ℤ) : ℝ) * dt) =
      f ((j : ℝ) * dx - c * (i : ℝ) * dt) := by
  have hk₀R : (k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₀
  have hmul : c * dt * (k₀ : ℝ) = (k₁ : ℝ) * dx := by
    have h := (div_eq_div_iff hdx hk₀R).mp hratio
    linarith
  congr 1
  push_cast
  linear_combination (z : ℝ) * (-hmul)

/-- Converse for injective profiles: if $f : \mathbb{R} \to E$ is injective and the sampled
lattice field satisfies $u(i + k_0, j + k_1) = u(i, j)$ with $\Delta x \neq 0$ and
$k_0 \neq 0$, then $\frac{c \Delta t}{\Delta x} = \frac{k_1}{k_0}$. -/
theorem discreteLattice_ratio_of_injective_periodic {E : Type*} {f : ℝ → E}
    (hf : Function.Injective f) {c dt dx : ℝ} (hdx : dx ≠ 0) {k₀ k₁ : ℤ} (hk₀ : k₀ ≠ 0)
    (hper : ∀ i j : ℤ,
      f (((j + k₁ : ℤ) : ℝ) * dx - c * ((i + k₀ : ℤ) : ℝ) * dt) =
        f ((j : ℝ) * dx - c * (i : ℝ) * dt)) :
    c * dt / dx = (k₁ : ℝ) / (k₀ : ℝ) := by
  have hk₀R : (k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₀
  have h0 := hf (hper 0 0)
  simp only [zero_add, Int.cast_zero, zero_mul, mul_zero, sub_self] at h0
  rw [div_eq_div_iff hdx hk₀R]
  linarith

/-- Counterexample (source erratum, `SymmetricCriticality.tex` line 13): with $c = 2$,
$\Delta t = 1$, $\Delta x = 1$, $k_0 = 2$, $k_1 = 1$, period $b = 10$, and
$f(\xi) = \sin(2\pi \xi / 10)$, the printed inverted ratio $\frac{c \Delta t}{\Delta x} =
\frac{k_0}{k_1} = 2$ holds, yet $u(0 + 1 \cdot k_0, 0 + 1 \cdot k_1) = f(-3) \neq f(0) =
u(0, 0)$. -/
theorem discreteLattice_inverted_ratio_counterexample :
    let c : ℝ := 2
    let dt : ℝ := 1
    let dx : ℝ := 1
    let k₀ : ℤ := 2
    let k₁ : ℤ := 1
    let f : ℝ → ℝ := fun ξ ↦ Real.sin (2 * Real.pi * ξ / 10)
    c * dt / dx = (k₀ : ℝ) / (k₁ : ℝ) ∧
      (∀ ξ : ℝ, f (ξ + 10) = f ξ) ∧
      f (((0 + 1 * k₁ : ℤ) : ℝ) * dx - c * ((0 + 1 * k₀ : ℤ) : ℝ) * dt) ≠
        f ((0 : ℝ) * dx - c * (0 : ℝ) * dt) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro ξ
    dsimp only
    have harg : 2 * Real.pi * (ξ + 10) / 10 = 2 * Real.pi * ξ / 10 + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
  · simp only [Int.cast_one, Int.cast_ofNat, zero_add, one_mul, mul_one, mul_zero, sub_self]
    have harg1 : 2 * Real.pi * (1 - 2 * 2) / 10 = -(3 * Real.pi / 5) := by ring
    rw [harg1, zero_div, Real.sin_neg, Real.sin_zero]
    have hpos : 0 < Real.sin (3 * Real.pi / 5) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · nlinarith [Real.pi_pos]
    linarith

end TravellingWaveCharacterization

/-! ### 2. Continuous Wave Equation Travelling Waves (`ex:PSCWave`) -/

section ContinuousWaveEquation

/-- Fourier profile $f(\xi) = \alpha_1 \sin(\kappa \xi) + \alpha_2 \cos(\kappa \xi)$ for the
linear wave equation with wavenumber $\kappa = 2\pi m / b$. -/
noncomputable def waveFourierProfile (κ α₁ α₂ ξ : ℝ) : ℝ :=
  α₁ * Real.sin (κ * ξ) + α₂ * Real.cos (κ * ξ)

theorem waveFourierProfile_def (κ α₁ α₂ ξ : ℝ) :
    waveFourierProfile κ α₁ α₂ ξ = α₁ * Real.sin (κ * ξ) + α₂ * Real.cos (κ * ξ) :=
  rfl

/-- For $\kappa = 2\pi m / b$ ($b \neq 0$, $m \in \mathbb{Z}$), the wave Fourier profile is
$b$-periodic. -/
theorem waveFourierProfile_periodic {b : ℝ} (hb : b ≠ 0) (m : ℤ) (α₁ α₂ ξ : ℝ) :
    waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂ (ξ + b) =
      waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂ ξ := by
  rw [waveFourierProfile_def, waveFourierProfile_def]
  have harg : 2 * Real.pi * (m : ℝ) / b * (ξ + b) =
      2 * Real.pi * (m : ℝ) / b * ξ + (m : ℝ) * (2 * Real.pi) := by
    field_simp [hb]
  rw [harg, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

private theorem hasDerivAt_waveFourierProfile (κ α₁ α₂ ξ : ℝ) :
    HasDerivAt (waveFourierProfile κ α₁ α₂)
      (κ * (α₁ * Real.cos (κ * ξ) - α₂ * Real.sin (κ * ξ))) ξ := by
  have hmul : HasDerivAt (fun x : ℝ ↦ κ * x) κ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul κ
  have hsin : HasDerivAt (fun x : ℝ ↦ α₁ * Real.sin (κ * x))
      (α₁ * (Real.cos (κ * ξ) * κ)) ξ :=
    (Real.hasDerivAt_sin (κ * ξ) |>.comp ξ hmul).const_mul α₁
  have hcos : HasDerivAt (fun x : ℝ ↦ α₂ * Real.cos (κ * x))
      (α₂ * (-(Real.sin (κ * ξ)) * κ)) ξ :=
    (Real.hasDerivAt_cos (κ * ξ) |>.comp ξ hmul).const_mul α₂
  have hsum := hsin.fun_add hcos
  have hfn : waveFourierProfile κ α₁ α₂ =
      fun x ↦ α₁ * Real.sin (κ * x) + α₂ * Real.cos (κ * x) := rfl
  rw [hfn]
  exact hsum.congr_deriv (by ring)

private theorem deriv_waveFourierProfile (κ α₁ α₂ ξ : ℝ) :
    deriv (waveFourierProfile κ α₁ α₂) ξ =
      κ * (α₁ * Real.cos (κ * ξ) - α₂ * Real.sin (κ * ξ)) :=
  (hasDerivAt_waveFourierProfile κ α₁ α₂ ξ).deriv

private theorem hasDerivAt_deriv_waveFourierProfile (κ α₁ α₂ ξ : ℝ) :
    HasDerivAt (deriv (waveFourierProfile κ α₁ α₂))
      (-(κ ^ 2) * waveFourierProfile κ α₁ α₂ ξ) ξ := by
  have heq : deriv (waveFourierProfile κ α₁ α₂) =
      fun x ↦ κ * α₁ * Real.cos (κ * x) + (-(κ * α₂)) * Real.sin (κ * x) := by
    ext x
    rw [deriv_waveFourierProfile]
    ring
  rw [heq]
  have hmul : HasDerivAt (fun x : ℝ ↦ κ * x) κ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul κ
  have h1 : HasDerivAt (fun x : ℝ ↦ κ * α₁ * Real.cos (κ * x))
      (κ * α₁ * (-(Real.sin (κ * ξ)) * κ)) ξ :=
    (Real.hasDerivAt_cos (κ * ξ) |>.comp ξ hmul).const_mul (κ * α₁)
  have h2 : HasDerivAt (fun x : ℝ ↦ (-(κ * α₂)) * Real.sin (κ * x))
      ((-(κ * α₂)) * (Real.cos (κ * ξ) * κ)) ξ :=
    (Real.hasDerivAt_sin (κ * ξ) |>.comp ξ hmul).const_mul (-(κ * α₂))
  refine (h1.fun_add h2).congr_deriv ?_
  rw [waveFourierProfile_def]
  ring

/-- Second derivative of the wave Fourier profile: $f''(\xi) = -\kappa^2 f(\xi)$. -/
theorem deriv_deriv_waveFourierProfile (κ α₁ α₂ ξ : ℝ) :
    deriv (deriv (waveFourierProfile κ α₁ α₂)) ξ =
      -(κ ^ 2) * waveFourierProfile κ α₁ α₂ ξ :=
  (hasDerivAt_deriv_waveFourierProfile κ α₁ α₂ ξ).deriv

/-- Reduced 1D Euler--Lagrange equation for `ex:PSCWave` with $V(f) = \frac{1}{2} f^2$:
whenever $c^2 = 1 + \frac{b^2}{4\pi^2 m^2}$ ($b > 0$, $m \in \mathbb{Z} \setminus \{0\}$),
the Fourier profile satisfies $(1 - c^2) f''(\xi) = f(\xi)$ for all $\xi \in \mathbb{R}$. -/
theorem waveFourierProfile_solves_reduced_el {b c : ℝ} (hb : 0 < b) {m : ℤ} (hm : m ≠ 0)
    (hc : c ^ 2 = 1 + b ^ 2 / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2)) (α₁ α₂ ξ : ℝ) :
    (1 - c ^ 2) * deriv (deriv (waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂)) ξ =
      waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂ ξ := by
  rw [deriv_deriv_waveFourierProfile]
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcoeff : (1 - c ^ 2) * -((2 * Real.pi * (m : ℝ) / b) ^ 2) = 1 := by
    rw [hc]
    field_simp [hb.ne', hmR, hpi]
    ring
  rw [← mul_assoc, hcoeff, one_mul]

/-- Necessary and sufficient dispersion condition for `ex:PSCWave`: for a nontrivial Fourier
profile $(\alpha_1, \alpha_2) \neq (0, 0)$, $b > 0$, $m \in \mathbb{Z} \setminus \{0\}$,
$(1 - c^2) f''(\xi) = f(\xi)$ holds for all $\xi \in \mathbb{R}$ if and only if
$c^2 = 1 + \frac{b^2}{4\pi^2 m^2}$. -/
theorem waveFourierProfile_ode_iff {b c : ℝ} (hb : 0 < b) {m : ℤ} (hm : m ≠ 0)
    {α₁ α₂ : ℝ} (hα : α₁ ≠ 0 ∨ α₂ ≠ 0) :
    (∀ ξ : ℝ, (1 - c ^ 2) *
        deriv (deriv (waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂)) ξ =
        waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂ ξ) ↔
      c ^ 2 = 1 + b ^ 2 / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) := by
  refine ⟨fun h ↦ ?_, fun hc ξ ↦ waveFourierProfile_solves_reduced_el hb hm hc α₁ α₂ ξ⟩
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hκ : κ ≠ 0 := by
    dsimp [κ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR) hb.ne'
  have hcoeff : (1 - c ^ 2) * -(κ ^ 2) = 1 := by
    rcases hα with h1 | h2
    · have hval := h (Real.pi / (2 * κ))
      rw [deriv_deriv_waveFourierProfile, waveFourierProfile_def] at hval
      have harg : κ * (Real.pi / (2 * κ)) = Real.pi / 2 := by
        field_simp [hκ]
      rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, add_zero] at hval
      rw [← mul_assoc] at hval
      exact mul_right_cancel₀ h1 (by simpa using hval)
    · have hval := h 0
      rw [deriv_deriv_waveFourierProfile, waveFourierProfile_def] at hval
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add] at hval
      rw [← mul_assoc] at hval
      exact mul_right_cancel₀ h2 (by simpa using hval)
  have hκsq : κ ^ 2 = 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / b ^ 2 := by
    dsimp [κ]
    field_simp [hb.ne']
    ring
  rw [hκsq] at hcoeff
  have hdenom : 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) (pow_ne_zero 2 hmR)
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  field_simp [hdenom, hb2] at hcoeff ⊢
  linarith

/-- The continuous travelling wave $u(t, x) = f(x - c t)$ of `ex:PSCWave` solves the continuous
linear wave PDE $u_{tt}(t, x) - u_{xx}(t, x) + u(t, x) = 0$ whenever
$c^2 = 1 + \frac{b^2}{4\pi^2 m^2}$. -/
theorem waveFourierTravellingWave_solves_pde {b c : ℝ} (hb : 0 < b) {m : ℤ} (hm : m ≠ 0)
    (hc : c ^ 2 = 1 + b ^ 2 / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2)) (α₁ α₂ t x : ℝ) :
    let f := waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂
    let u : ℝ → ℝ → ℝ := fun τ y ↦ f (y - c * τ)
    deriv (fun τ ↦ deriv (fun s ↦ u s x) τ) t -
      deriv (fun y ↦ deriv (fun z ↦ u t z) y) x + u t x = 0 := by
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  set f := waveFourierProfile κ α₁ α₂
  have hut1 : ∀ τ : ℝ, deriv (fun s ↦ f (x - c * s)) τ = -c * deriv f (x - c * τ) := by
    intro τ
    have hinner : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c τ := by
        simpa using (hasDerivAt_id τ).const_mul c
      simpa using (hasDerivAt_const τ x).fun_sub h1
    have hcomp : HasDerivAt (fun s ↦ f (x - c * s))
        (deriv f (x - c * τ) * -c) τ := by
      have hc0 := (hasDerivAt_waveFourierProfile κ α₁ α₂ (x - c * τ)).comp τ hinner
      simpa only [Function.comp_def, ← deriv_waveFourierProfile] using hc0
    rw [hcomp.deriv]
    ring
  have hut2 : deriv (fun τ ↦ deriv (fun s ↦ f (x - c * s)) τ) t =
      c ^ 2 * deriv (deriv f) (x - c * t) := by
    have hfun : (fun τ ↦ deriv (fun s ↦ f (x - c * s)) τ) =
        fun τ ↦ -c * deriv f (x - c * τ) := funext hut1
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa using (hasDerivAt_const t x).fun_sub h1
    have hcomp :=
      ((hasDerivAt_deriv_waveFourierProfile κ α₁ α₂ (x - c * t)).comp t hinner).const_mul (-c)
    have hcomp' : HasDerivAt (fun τ ↦ -c * deriv f (x - c * τ))
        (-c * (-(κ ^ 2) * waveFourierProfile κ α₁ α₂ (x - c * t) * -c)) t := hcomp
    rw [hcomp'.deriv, deriv_deriv_waveFourierProfile]
    ring
  have hux1 : ∀ y : ℝ, deriv (fun z ↦ f (z - c * t)) y = deriv f (y - c * t) := by
    intro y
    have hinner : HasDerivAt (fun z : ℝ ↦ z - c * t) 1 y := by
      simpa using (hasDerivAt_id y).fun_sub (hasDerivAt_const y (c * t))
    have hcomp : HasDerivAt (fun z ↦ f (z - c * t))
        (deriv f (y - c * t) * 1) y := by
      have hc0 := (hasDerivAt_waveFourierProfile κ α₁ α₂ (y - c * t)).comp y hinner
      simpa only [Function.comp_def, ← deriv_waveFourierProfile] using hc0
    rw [hcomp.deriv, mul_one]
  have hux2 : deriv (fun y ↦ deriv (fun z ↦ f (z - c * t)) y) x =
      deriv (deriv f) (x - c * t) := by
    have hfun : (fun y ↦ deriv (fun z ↦ f (z - c * t)) y) = fun y ↦ deriv f (y - c * t) :=
      funext hux1
    rw [hfun]
    have hinner : HasDerivAt (fun z : ℝ ↦ z - c * t) 1 x := by
      simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x (c * t))
    have hcomp := (hasDerivAt_deriv_waveFourierProfile κ α₁ α₂ (x - c * t)).comp x hinner
    have hcomp' : HasDerivAt (fun y ↦ deriv f (y - c * t))
        (-(κ ^ 2) * waveFourierProfile κ α₁ α₂ (x - c * t) * 1) x := hcomp
    rw [hcomp'.deriv, mul_one, deriv_deriv_waveFourierProfile]
  dsimp only
  rw [hut2, hux2]
  have hode := waveFourierProfile_solves_reduced_el hb hm hc α₁ α₂ (x - c * t)
  change (1 - c ^ 2) * deriv (deriv f) (x - c * t) = f (x - c * t) at hode
  linarith

end ContinuousWaveEquation

/-! ### 3. Continuous Nonlinear Schrödinger Travelling Waves -/

section ContinuousSchrodingerEquation

/-- Complex plane-wave profile $f(\xi) = \alpha e^{i \kappa \xi}$ for the nonlinear
Schrödinger equation (`SymmetricCriticality.tex` lines 64–73). -/
noncomputable def schrodingerFourierProfile (κ α ξ : ℝ) : ℂ :=
  (α : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (ξ : ℂ))

theorem schrodingerFourierProfile_def (κ α ξ : ℝ) :
    schrodingerFourierProfile κ α ξ = (α : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (ξ : ℂ)) :=
  rfl

/-- For $\kappa = 2\pi m / b$ ($b \neq 0$, $m \in \mathbb{Z}$), the Schrödinger plane-wave
profile is $b$-periodic. -/
theorem schrodingerFourierProfile_periodic {b : ℝ} (hb : b ≠ 0) (m : ℤ) (α ξ : ℝ) :
    schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (ξ + b) =
      schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α ξ := by
  rw [schrodingerFourierProfile_def, schrodingerFourierProfile_def]
  congr 1
  have hexp : Complex.I * ((2 * Real.pi * (m : ℝ) / b : ℝ) : ℂ) * ((ξ + b : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (m : ℝ) / b : ℝ) : ℂ) * (ξ : ℂ) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    push_cast
    field_simp [hbC]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Squared modulus of the Schrödinger plane-wave profile: $|f(\xi)|^2 = \alpha^2$. -/
theorem norm_sq_schrodingerFourierProfile (κ α ξ : ℝ) :
    ‖schrodingerFourierProfile κ α ξ‖ ^ 2 = α ^ 2 := by
  rw [schrodingerFourierProfile_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : Complex.I * (κ : ℂ) * (ξ : ℂ) = ((κ * ξ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

private theorem hasDerivAt_schrodinger_time (κ α c t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerFourierProfile κ α (x - c * s))
      (-(Complex.I * (κ : ℂ) * (c : ℂ)) * schrodingerFourierProfile κ α (x - c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (κ : ℂ) * ((x - c * s : ℝ) : ℂ))
      (-(Complex.I * (κ : ℂ) * (c : ℂ))) t := by
    have hr : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa using (hasDerivAt_const t x).fun_sub h1
    have h2 := hr.ofReal_comp.const_mul (Complex.I * (κ : ℂ))
    refine h2.congr_deriv ?_
    push_cast
    ring
  have hexp := (Complex.hasDerivAt_exp _).scomp t hlin
  have hmul : HasDerivAt
      (fun s : ℝ ↦ (α : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * ((x - c * s : ℝ) : ℂ)))
      ((α : ℂ) * (-(Complex.I * (κ : ℂ) * (c : ℂ)) •
        Complex.exp (Complex.I * (κ : ℂ) * ((x - c * t : ℝ) : ℂ)))) t :=
    hexp.const_mul (α : ℂ)
  simp only [← schrodingerFourierProfile_def] at hmul
  refine hmul.congr_deriv ?_
  rw [schrodingerFourierProfile_def, smul_eq_mul]
  ring

private theorem hasDerivAt_schrodinger_space (κ α c t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ schrodingerFourierProfile κ α (y - c * t))
      (Complex.I * (κ : ℂ) * schrodingerFourierProfile κ α (x - c * t)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (κ : ℂ) * ((y - c * t : ℝ) : ℂ))
      (Complex.I * (κ : ℂ)) x := by
    have hr : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := by
      simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x (c * t))
    simpa using hr.ofReal_comp.const_mul (Complex.I * (κ : ℂ))
  have hexp := (Complex.hasDerivAt_exp _).scomp x hlin
  have hmul : HasDerivAt
      (fun y : ℝ ↦ (α : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * ((y - c * t : ℝ) : ℂ)))
      ((α : ℂ) * ((Complex.I * (κ : ℂ)) •
        Complex.exp (Complex.I * (κ : ℂ) * ((x - c * t : ℝ) : ℂ)))) x :=
    hexp.const_mul (α : ℂ)
  simp only [← schrodingerFourierProfile_def] at hmul
  refine hmul.congr_deriv ?_
  rw [schrodingerFourierProfile_def, smul_eq_mul]
  ring

private theorem deriv_schrodinger_time (κ α c t x : ℝ) :
    deriv (fun s : ℝ ↦ schrodingerFourierProfile κ α (x - c * s)) t =
      -(Complex.I * (κ : ℂ) * (c : ℂ)) * schrodingerFourierProfile κ α (x - c * t) :=
  (hasDerivAt_schrodinger_time κ α c t x).deriv

private theorem deriv_schrodinger_space (κ α c t x : ℝ) :
    deriv (fun y : ℝ ↦ schrodingerFourierProfile κ α (y - c * t)) x =
      Complex.I * (κ : ℂ) * schrodingerFourierProfile κ α (x - c * t) :=
  (hasDerivAt_schrodinger_space κ α c t x).deriv

private theorem deriv2_schrodinger_space (κ α c t x : ℝ) :
    deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ schrodingerFourierProfile κ α (z - c * t)) y) x =
      -(((κ : ℂ) ^ 2)) * schrodingerFourierProfile κ α (x - c * t) := by
  have hfun : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ schrodingerFourierProfile κ α (z - c * t)) y) =
      fun y : ℝ ↦ Complex.I * (κ : ℂ) * schrodingerFourierProfile κ α (y - c * t) :=
    funext fun y ↦ deriv_schrodinger_space κ α c t y
  rw [hfun]
  have h2 := (hasDerivAt_schrodinger_space κ α c t x).const_mul (Complex.I * (κ : ℂ))
  rw [h2.deriv]
  calc
    Complex.I * (κ : ℂ) * (Complex.I * (κ : ℂ) * schrodingerFourierProfile κ α (x - c * t))
        = (Complex.I * Complex.I) * (κ : ℂ) ^ 2 * schrodingerFourierProfile κ α (x - c * t) := by
          ring
    _ = -((κ : ℂ) ^ 2) * schrodingerFourierProfile κ α (x - c * t) := by
          rw [Complex.I_mul_I]
          ring

/-- Exact continuous NLS travelling-wave speed (`SymmetricCriticality.tex`, repaired
`eq:WaveSpeedSE`): $c = \frac{2\pi m}{\hbar b} + \frac{b}{2\pi m \hbar} V'(\alpha^2)$. -/
noncomputable def continuousSEWaveSpeed (hbar b : ℝ) (m : ℤ) (vPrime : ℝ) : ℝ :=
  2 * Real.pi * (m : ℝ) / (hbar * b) + b / (2 * Real.pi * (m : ℝ) * hbar) * vPrime

theorem continuousSEWaveSpeed_def (hbar b : ℝ) (m : ℤ) (vPrime : ℝ) :
    continuousSEWaveSpeed hbar b m vPrime =
      2 * Real.pi * (m : ℝ) / (hbar * b) + b / (2 * Real.pi * (m : ℝ) * hbar) * vPrime := rfl

/-- Exact characterization of plane-wave travelling waves for the continuous nonlinear
Schrödinger equation `eq:SE`, $\hbar i \Psi_t = (-\Psi_{xx} + V'(|\Psi|^2))\Psi$:
for $b > 0$, $m \in \mathbb{Z} \setminus \{0\}$, $\hbar \neq 0$, $\alpha \in \mathbb{R}$,
$\Psi(t, x) = \alpha e^{i (2\pi m / b) (x - c t)}$ solves `eq:SE` whenever
$c = \frac{2\pi m}{\hbar b} + \frac{b}{2\pi m \hbar} V'(\alpha^2)$ (and conversely whenever
$\alpha \neq 0$). -/
theorem schrodingerTravellingWave_solves_nls {hbar b c α : ℝ} (hhbar : hbar ≠ 0) (hb : 0 < b)
    {m : ℤ} (hm : m ≠ 0) (V' : ℝ → ℝ)
    (hc : c = continuousSEWaveSpeed hbar b m (V' (α ^ 2))) (t x : ℝ) :
    let Ψ : ℝ → ℝ → ℂ := fun τ y ↦
      schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (y - c * τ)
    (hbar : ℂ) * Complex.I * deriv (fun s ↦ Ψ s x) t =
      -deriv (fun y ↦ deriv (fun z ↦ Ψ t z) y) x + ((V' (‖Ψ t x‖ ^ 2) : ℝ) : ℂ) * Ψ t x := by
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  dsimp only
  rw [deriv_schrodinger_time, deriv2_schrodinger_space, norm_sq_schrodingerFourierProfile]
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hscalar : hbar * κ * c = κ ^ 2 + V' (α ^ 2) := by
    rw [hc, continuousSEWaveSpeed]
    dsimp [κ]
    field_simp [hhbar, hb.ne', hmR, Real.pi_ne_zero]
  have hscalarC : (hbar : ℂ) * (κ : ℂ) * (c : ℂ) = (κ : ℂ) ^ 2 + (V' (α ^ 2) : ℂ) := by
    exact_mod_cast hscalar
  calc
    (hbar : ℂ) * Complex.I *
        (-(Complex.I * (κ : ℂ) * (c : ℂ)) * schrodingerFourierProfile κ α (x - c * t))
        = -((Complex.I * Complex.I) * ((hbar : ℂ) * (κ : ℂ) * (c : ℂ))) *
            schrodingerFourierProfile κ α (x - c * t) := by ring
    _ = ((hbar : ℂ) * (κ : ℂ) * (c : ℂ)) * schrodingerFourierProfile κ α (x - c * t) := by
          rw [Complex.I_mul_I]
          ring
    _ = ((κ : ℂ) ^ 2 + (V' (α ^ 2) : ℂ)) * schrodingerFourierProfile κ α (x - c * t) := by
          rw [hscalarC]
    _ = -(-((κ : ℂ) ^ 2) * schrodingerFourierProfile κ α (x - c * t)) +
          (V' (α ^ 2) : ℂ) * schrodingerFourierProfile κ α (x - c * t) := by ring

/-- Necessary and sufficient wave speed condition for nontrivial ($\alpha \neq 0$) continuous
NLS plane-wave travelling waves. -/
theorem schrodingerTravellingWave_solves_nls_iff {hbar b c α : ℝ} (hhbar : hbar ≠ 0) (hb : 0 < b)
    {m : ℤ} (hm : m ≠ 0) (hα : α ≠ 0) (V' : ℝ → ℝ) :
    (∀ t x : ℝ,
      let Ψ : ℝ → ℝ → ℂ := fun τ y ↦
        schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (y - c * τ)
      (hbar : ℂ) * Complex.I * deriv (fun s ↦ Ψ s x) t =
        -deriv (fun y ↦ deriv (fun z ↦ Ψ t z) y) x + ((V' (‖Ψ t x‖ ^ 2) : ℝ) : ℂ) * Ψ t x) ↔
      c = continuousSEWaveSpeed hbar b m (V' (α ^ 2)) := by
  refine ⟨fun h ↦ ?_, fun hc t x ↦ schrodingerTravellingWave_solves_nls hhbar hb hm V' hc t x⟩
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  have h0 := h 0 0
  dsimp only at h0
  rw [deriv_schrodinger_time, deriv2_schrodinger_space, norm_sq_schrodingerFourierProfile] at h0
  have hne : schrodingerFourierProfile κ α (0 - c * 0) ≠ 0 := by
    rw [schrodingerFourierProfile_def]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) (Complex.exp_ne_zero _)
  have hcoeffC : ((hbar : ℂ) * (κ : ℂ) * (c : ℂ)) * schrodingerFourierProfile κ α (0 - c * 0) =
      ((κ : ℂ) ^ 2 + (V' (α ^ 2) : ℂ)) * schrodingerFourierProfile κ α (0 - c * 0) := by
    have hL : (hbar : ℂ) * Complex.I *
        (-(Complex.I * (κ : ℂ) * (c : ℂ)) * schrodingerFourierProfile κ α (0 - c * 0)) =
        ((hbar : ℂ) * (κ : ℂ) * (c : ℂ)) * schrodingerFourierProfile κ α (0 - c * 0) := by
      have : (Complex.I * Complex.I) = -1 := Complex.I_mul_I
      linear_combination -(hbar : ℂ) * (κ : ℂ) * (c : ℂ) *
        schrodingerFourierProfile κ α (0 - c * 0) * this
    rw [← hL, h0]
    ring
  have hC : (hbar : ℂ) * (κ : ℂ) * (c : ℂ) = (κ : ℂ) ^ 2 + (V' (α ^ 2) : ℂ) :=
    mul_right_cancel₀ hne hcoeffC
  have hR : hbar * κ * c = κ ^ 2 + V' (α ^ 2) := by exact_mod_cast hC
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [continuousSEWaveSpeed]
  dsimp [κ] at hR
  field_simp [hhbar, hb.ne', hmR, Real.pi_ne_zero] at hR ⊢
  linarith

/-- Counterexample (source erratum, `SymmetricCriticality.tex` line 71, `eq:WaveSpeedSE`):
for $\hbar = 1$, $b = 1$, $m = 1$, $\alpha = 1$, and linear potential $V(r) = r$ ($V'(r) = 1$),
the printed wave speed $c_{\mathrm{printed}} = \frac{2\pi m}{\hbar b} - \frac{b}{2\pi \hbar}
V'(\alpha^2) = 2\pi - \frac{1}{2\pi}$ fails to satisfy the continuous NLS equation `eq:SE`
at $(t, x) = (0, 0)$. -/
theorem schrodingerWaveSpeed_printed_counterexample :
    let hbar : ℝ := 1
    let b : ℝ := 1
    let m : ℤ := 1
    let α : ℝ := 1
    let V' : ℝ → ℝ := fun _ ↦ 1
    let cPrinted : ℝ := 2 * Real.pi * (m : ℝ) / (hbar * b) - b / (2 * Real.pi * hbar) * V' (α ^ 2)
    let Ψ : ℝ → ℝ → ℂ := fun τ y ↦
      schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (y - cPrinted * τ)
    (hbar : ℂ) * Complex.I * deriv (fun s ↦ Ψ s 0) 0 ≠
      -deriv (fun y ↦ deriv (fun z ↦ Ψ 0 z) y) 0 + ((V' (‖Ψ 0 0‖ ^ 2) : ℝ) : ℂ) * Ψ 0 0 := by
  intro hbar b m α V' cPrinted Ψ hEq
  have hiff := (schrodingerTravellingWave_solves_nls_iff (hbar := hbar) (b := b) (c := cPrinted)
    (α := α) one_ne_zero one_pos one_ne_zero one_ne_zero V').mp
  have hall : ∀ t x : ℝ,
      (hbar : ℂ) * Complex.I * deriv (fun s ↦ Ψ s x) t =
        -deriv (fun y ↦ deriv (fun z ↦ Ψ t z) y) x + ((V' (‖Ψ t x‖ ^ 2) : ℝ) : ℂ) * Ψ t x := by
    intro t x
    have h0 := hEq
    dsimp only [Ψ] at h0 ⊢
    rw [deriv_schrodinger_time, deriv2_schrodinger_space, norm_sq_schrodingerFourierProfile] at h0 ⊢
    have hne : schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (0 - cPrinted * 0) ≠ 0 := by
      rw [schrodingerFourierProfile_def]
      exact mul_ne_zero (by simp [α]) (Complex.exp_ne_zero _)
    have hfac :
        ((hbar : ℂ) * Complex.I * -(Complex.I * ((2 * Real.pi * (m : ℝ) / b : ℝ) : ℂ) *
            (cPrinted : ℂ))) *
          schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (0 - cPrinted * 0) =
        (((2 * Real.pi * (m : ℝ) / b : ℝ) : ℂ) ^ 2 + ((V' (α ^ 2) : ℝ) : ℂ)) *
          schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (0 - cPrinted * 0) := by
      calc
        _ = (hbar : ℂ) * Complex.I *
            (-(Complex.I * ((2 * Real.pi * (m : ℝ) / b : ℝ) : ℂ) * (cPrinted : ℂ)) *
              schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (0 - cPrinted * 0)) := by
              ring
        _ = _ := by rw [h0]; ring
    have hsc := mul_right_cancel₀ hne hfac
    calc
      (hbar : ℂ) * Complex.I *
          (-(Complex.I * ((2 * Real.pi * (m : ℝ) / b : ℝ) : ℂ) * (cPrinted : ℂ)) *
            schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (x - cPrinted * t))
          = ((hbar : ℂ) * Complex.I * -(Complex.I * ((2 * Real.pi * (m : ℝ) / b : ℝ) : ℂ) *
              (cPrinted : ℂ))) *
            schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (x - cPrinted * t) := by ring
      _ = (((2 * Real.pi * (m : ℝ) / b : ℝ) : ℂ) ^ 2 + ((V' (α ^ 2) : ℝ) : ℂ)) *
            schrodingerFourierProfile (2 * Real.pi * (m : ℝ) / b) α (x - cPrinted * t) := by
            rw [hsc]
      _ = _ := by ring
  have hspeed := hiff hall
  dsimp only [cPrinted, continuousSEWaveSpeed, hbar, b, m, α, V'] at hspeed
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 1 / (2 * Real.pi) > 0 := by positivity
  simp only [Int.cast_one, mul_one, div_one] at hspeed
  linarith

end ContinuousSchrodingerEquation

end Papers.arxiv_2308_05082
