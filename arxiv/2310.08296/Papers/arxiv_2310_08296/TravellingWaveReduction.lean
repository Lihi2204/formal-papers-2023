module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v1),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Travelling Wave Reduction of Reaction-Diffusion-Advection PDEs and Kaliappan's Model

This module formalizes Section 1 (Introduction, lines 86–103) of Johannes G. Borgqvist,
Fredrik Ohlsson, Xingjian Zhou, and Ruth E. Baker, *Construction of integrable generalised
travelling wave models and analytical solutions using Lie symmetries* (`arXiv:2310.08296v1`):

1. **General reaction-diffusion-advection PDE and travelling-wave reduction**:
   The autonomous reaction-diffusion-advection partial differential equation
   $$\frac{\partial u}{\partial t} =
     \frac{\partial}{\partial x}\left(D(u)\frac{\partial u}{\partial x}\right)
     + \mu(u)\frac{\partial u}{\partial x} + g(u)$$
   and its reduction under the travelling-wave coordinate $z = x - c t$ with wave speed $c$ to the
   autonomous second-order ordinary differential equation
   $$0 = \frac{\mathrm{d}}{\mathrm{d}z}\left(D(u) u_z\right) + (\mu(u) + c) u_z + g(u).$$
2. **Kaliappan's generalised Fisher–KPP analytical travelling-wave solution**:
   For $D(u) = 1$, $\mu(u) = 0$, and $g(u) = u - u^k$ with $k > 1$, wave speed
   $c = (k + 3)/\sqrt{2(k + 1)}$, and exponential rate $m = (k - 1)/\sqrt{2(k + 1)}$, the sigmoid
   family $u(z) = (1 - \Upsilon \exp(m z))^{-2/(k - 1)}$ satisfies the travelling-wave ODE whenever
   $1 - \Upsilon \exp(m z) > 0$. For $\Upsilon < 0$, $u(z) \in (0, 1)$ globally and satisfies
   $\lim_{z \to \infty} u(z) = 0$ and $\lim_{z \to -\infty} u(z) = 1$; for $\Upsilon \ge 0$, we
   prove counterexamples showing constant unit profile ($\Upsilon = 0$) or finite-point blowup
   ($\Upsilon > 0$). (Aronson–Newman and Liénard models live in `ClassicTravellingWaveModels`.)

## Main declarations

- `Papers.«arxiv-2310.08296».travellingWaveVariable`: the travelling-wave coordinate $z = x - c t$.
- `Papers.«arxiv-2310.08296».reactionDiffusionAdvectionPDE`: the reaction-diffusion-advection PDE.
- `Papers.«arxiv-2310.08296».travellingWaveODE`: the reduced autonomous second-order ODE.
- `Papers.«arxiv-2310.08296».reactionDiffusionAdvectionPDE_travellingWave_iff`: equivalence
  between `reactionDiffusionAdvectionPDE` for $u(x, t) = U(x - c t)$ and `travellingWaveODE`.
- `Papers.«arxiv-2310.08296».kaliappanProliferation`, `Papers.«arxiv-2310.08296».kaliappanSpeed`,
  `Papers.«arxiv-2310.08296».kaliappanRate`, `Papers.«arxiv-2310.08296».kaliappanSolution`:
  Kaliappan's generalised Fisher–KPP model parameters and exact sigmoid solution family.
- `Papers.«arxiv-2310.08296».kaliappanSolution_solves_ode`,
  `Papers.«arxiv-2310.08296».travellingWaveODE_kaliappanSolution`,
  `Papers.«arxiv-2310.08296».reactionDiffusionAdvectionPDE_kaliappanSolution`: verification that
  Kaliappan's sigmoid family satisfies the generalised Fisher–KPP travelling-wave ODE and PDE.
- `Papers.«arxiv-2310.08296».kaliappanSolution_pos`,
  `Papers.«arxiv-2310.08296».kaliappanSolution_lt_one`,
  `Papers.«arxiv-2310.08296».tendsto_kaliappanSolution_atTop`,
  `Papers.«arxiv-2310.08296».tendsto_kaliappanSolution_atBot`: boundedness $0 < u(z) < 1$ and
  asymptotic boundary conditions for $k > 1$ and $\Upsilon < 0$.
- `Papers.«arxiv-2310.08296».not_tendsto_kaliappanSolution_zero_upsilon_atTop`,
  `Papers.«arxiv-2310.08296».exists_kaliappan_singularity_of_upsilon_pos`,
  `Papers.«arxiv-2310.08296».tendsto_kaliappanSolution_atTop_nhdsWithin_of_upsilon_pos`:
  $\Upsilon \ge 0$ counterexamples to global boundedness and right-hand decay to $0$.

## Source correspondence

- Equation (`\label{eq:PDE_general}`, Section 1, lines 88–91):
  `Papers.«arxiv-2310.08296».reactionDiffusionAdvectionPDE`.
- Travelling-wave variable $z = x - c t$ and Equation (`\label{eq:ODE_general}`, Section 1,
  lines 92–96): `Papers.«arxiv-2310.08296».travellingWaveVariable`,
  `Papers.«arxiv-2310.08296».travellingWaveODE`,
  `Papers.«arxiv-2310.08296».reactionDiffusionAdvectionPDE_travellingWave_iff`.
- Equation (`\label{eq:kalliappan_solution}`, Section 1, lines 97–102):
  `Papers.«arxiv-2310.08296».kaliappanProliferation`, `Papers.«arxiv-2310.08296».kaliappanSpeed`,
  `Papers.«arxiv-2310.08296».kaliappanRate`, `Papers.«arxiv-2310.08296».kaliappanSolution`,
  `Papers.«arxiv-2310.08296».kaliappanSolution_solves_ode`,
  `Papers.«arxiv-2310.08296».travellingWaveODE_kaliappanSolution`,
  `Papers.«arxiv-2310.08296».reactionDiffusionAdvectionPDE_kaliappanSolution`,
  `Papers.«arxiv-2310.08296».kaliappanSolution_pos`,
  `Papers.«arxiv-2310.08296».kaliappanSolution_lt_one`,
  `Papers.«arxiv-2310.08296».tendsto_kaliappanSolution_atTop`,
  `Papers.«arxiv-2310.08296».tendsto_kaliappanSolution_atBot`, and the $\Upsilon \ge 0$
  counterexamples.

## Formalization notes

- **Section 1, lines 99–102 (sign of $\Upsilon$ in Kaliappan's solution)**: Line 102 describes the
  integration constant $\Upsilon$ in Eq. (`eq:kalliappan_solution`) as arbitrary while asserting
  global boundedness and $\lim_{z \to \infty} u(z) = 0$ for $k > 1$. Because of the minus sign in
  $1 - \Upsilon\exp(mz)$, these global travelling-wave properties require $\Upsilon < 0$: at
  $\Upsilon = 0$ one has $u \equiv 1$, while for $\Upsilon > 0$ the denominator vanishes at
  $z_0 = \frac{1}{m}\ln(1/\Upsilon)$, with $u(z) > 1$ on $(-\infty, z_0)$ and blowup
  $u(z) \to +\infty$ as $z \to z_0^-$.
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. General Reaction-Diffusion-Advection PDE and Travelling-Wave Reduction -/

/-- The travelling-wave coordinate $z = x - c t$ moving with constant wave speed $c \in \mathbb{R}$
at spatial position $x \in \mathbb{R}$ and time $t \in \mathbb{R}$. -/
def travellingWaveVariable (c x t : ℝ) : ℝ :=
  x - c * t

theorem travellingWaveVariable_def (c x t : ℝ) :
    travellingWaveVariable c x t = x - c * t := by
  rfl

@[simp, grind =]
theorem travellingWaveVariable_apply (c x t : ℝ) :
    travellingWaveVariable c x t = x - c * t := by
  rfl

/-- The partial derivative of the travelling-wave coordinate $z = x - c t$ with respect to the
spatial variable $x$ is $1$. -/
theorem hasDerivAt_travellingWaveVariable_left (c x t : ℝ) :
    HasDerivAt (fun y ↦ travellingWaveVariable c y t) 1 x := by
  simpa using (hasDerivAt_id x).sub_const (c * t)

/-- The partial derivative of the travelling-wave coordinate $z = x - c t$ with respect to the
time variable $t$ is $-c$. -/
theorem hasDerivAt_travellingWaveVariable_right (c x t : ℝ) :
    HasDerivAt (fun s ↦ travellingWaveVariable c x s) (-c) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  simpa using h1.const_sub x

/-- The spatial derivative of the travelling-wave coordinate $z = x - c t$ with respect to $x$ is
$1$. -/
theorem deriv_travellingWaveVariable_left (c x t : ℝ) :
    deriv (fun y ↦ travellingWaveVariable c y t) x = 1 :=
  (hasDerivAt_travellingWaveVariable_left c x t).deriv

/-- The temporal derivative of the travelling-wave coordinate $z = x - c t$ with respect to $t$ is
$-c$. -/
theorem deriv_travellingWaveVariable_right (c x t : ℝ) :
    deriv (fun s ↦ travellingWaveVariable c x s) t = -c :=
  (hasDerivAt_travellingWaveVariable_right c x t).deriv

/-- The one-dimensional autonomous reaction-diffusion-advection partial differential equation
$$\frac{\partial u}{\partial t}(x, t) =
  \frac{\partial}{\partial x}\left(D(u(x, t))\frac{\partial u}{\partial x}(x, t)\right)
  + \mu(u(x, t))\frac{\partial u}{\partial x}(x, t) + g(u(x, t))$$
at $(x, t) \in \mathbb{R}^2$, where $D : \mathbb{R} \to \mathbb{R}$ is the diffusion coefficient,
$\mu : \mathbb{R} \to \mathbb{R}$ is the advection coefficient, and $g : \mathbb{R} \to \mathbb{R}$
is the net-proliferation source term. -/
def reactionDiffusionAdvectionPDE (D μ g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun s ↦ u x s) t =
    deriv (fun y ↦ D (u y t) * deriv (fun s ↦ u s t) y) x +
      μ (u x t) * deriv (fun s ↦ u s t) x + g (u x t)

theorem reactionDiffusionAdvectionPDE_def (D μ g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    reactionDiffusionAdvectionPDE D μ g u x t =
      (deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ D (u y t) * deriv (fun s ↦ u s t) y) x +
          μ (u x t) * deriv (fun s ↦ u s t) x + g (u x t)) := by
  rfl

@[simp, grind =]
theorem reactionDiffusionAdvectionPDE_iff (D μ g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    reactionDiffusionAdvectionPDE D μ g u x t ↔
      deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ D (u y t) * deriv (fun s ↦ u s t) y) x +
          μ (u x t) * deriv (fun s ↦ u s t) x + g (u x t) := by
  rfl

/-- The autonomous second-order travelling-wave ordinary differential equation
$$0 = \frac{\mathrm{d}}{\mathrm{d}z}\left(D(U(z)) U'(z)\right) + (\mu(U(z)) + c) U'(z) + g(U(z))$$
at travelling-wave coordinate $z \in \mathbb{R}$ for wave profile $U : \mathbb{R} \to \mathbb{R}$
moving with constant wave speed $c \in \mathbb{R}$. -/
def travellingWaveODE (D μ g : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) (z : ℝ) : Prop :=
  0 = deriv (fun w ↦ D (U w) * deriv U w) z + (μ (U z) + c) * deriv U z + g (U z)

theorem travellingWaveODE_def (D μ g : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    travellingWaveODE D μ g c U z =
      (0 = deriv (fun w ↦ D (U w) * deriv U w) z + (μ (U z) + c) * deriv U z + g (U z)) := by
  rfl

@[simp, grind =]
theorem travellingWaveODE_iff (D μ g : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    travellingWaveODE D μ g c U z ↔
      0 = deriv (fun w ↦ D (U w) * deriv U w) z + (μ (U z) + c) * deriv U z + g (U z) := by
  rfl

/-- For a travelling-wave profile $u(x, t) = U(x - c t)$, the spatial partial derivative
$\partial_x u(x, t)$ equals $U'(x - c t)$. -/
theorem deriv_travellingWave_space (U : ℝ → ℝ) (c x t : ℝ) :
    deriv (fun y ↦ U (y - c * t)) x = deriv U (x - c * t) :=
  deriv_comp_sub_const U (c * t) x

/-- For a travelling-wave profile $u(x, t) = U(x - c t)$ differentiable at $z = x - c t$, the time
derivative $\partial_t u(x, t)$ equals $-c \, U'(x - c t)$. -/
theorem deriv_travellingWave_time {U : ℝ → ℝ} {c x t : ℝ}
    (hU : DifferentiableAt ℝ U (x - c * t)) :
    deriv (fun s ↦ U (x - c * s)) t = -c * deriv U (x - c * t) := by
  have hinner : HasDerivAt (fun s ↦ x - c * s) (-c) t :=
    hasDerivAt_travellingWaveVariable_right c x t
  have hcomp : HasDerivAt (fun s ↦ U (x - c * s)) (deriv U (x - c * t) * (-c)) t :=
    hU.hasDerivAt.comp t hinner
  rw [hcomp.deriv]
  ring

/-- For a travelling-wave profile $u(x, t) = U(x - c t)$, the spatial diffusion flux derivative
$\partial_x (D(u(x, t)) \partial_x u(x, t))$ equals $\frac{\mathrm{d}}{\mathrm{d}z}(D(U(z)) U'(z))$
evaluated at $z = x - c t$. -/
theorem deriv_travellingWave_diffusionFlux (D U : ℝ → ℝ) (c x t : ℝ) :
    deriv (fun y ↦ D (U (y - c * t)) * deriv (fun s ↦ U (s - c * t)) y) x =
      deriv (fun w ↦ D (U w) * deriv U w) (x - c * t) := by
  have hfun :
      (fun y ↦ D (U (y - c * t)) * deriv (fun s ↦ U (s - c * t)) y) =
        fun y ↦ (fun w ↦ D (U w) * deriv U w) (y - c * t) := by
    ext y
    rw [deriv_travellingWave_space]
  rw [hfun]
  exact deriv_comp_sub_const (fun w ↦ D (U w) * deriv U w) (c * t) x

/-- **Travelling-wave reduction of the reaction-diffusion-advection PDE**: a travelling-wave
ansatz $u(x, t) = U(x - c t)$ whose profile $U$ is differentiable at $z = x - c t$ satisfies the
reaction-diffusion-advection PDE at $(x, t)$ if and only if $U$ satisfies the reduced autonomous
second-order travelling-wave ODE at $z = x - c t$. -/
theorem reactionDiffusionAdvectionPDE_travellingWave_iff (D μ g : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ)
    (x t : ℝ) (hU : DifferentiableAt ℝ U (x - c * t)) :
    reactionDiffusionAdvectionPDE D μ g (fun x t ↦ U (x - c * t)) x t ↔
      travellingWaveODE D μ g c U (x - c * t) := by
  rw [reactionDiffusionAdvectionPDE_iff, travellingWaveODE_iff,
    deriv_travellingWave_time hU, deriv_travellingWave_diffusionFlux,
    deriv_travellingWave_space]
  constructor <;> intro h <;> linarith

/-! ### 2. Kaliappan's Generalised Fisher–KPP Travelling Wave Solution -/

/-- The generalised Fisher–KPP net-proliferation term $g(u) = u - u^k$ studied by Kaliappan. -/
noncomputable def kaliappanProliferation (k u : ℝ) : ℝ :=
  u - u ^ k

theorem kaliappanProliferation_def (k u : ℝ) :
    kaliappanProliferation k u = u - u ^ k := by
  rfl

@[simp, grind =]
theorem kaliappanProliferation_apply (k u : ℝ) :
    kaliappanProliferation k u = u - u ^ k := by
  rfl

/-- Kaliappan's travelling-wave speed $c(k) = \frac{k + 3}{\sqrt{2(k + 1)}}$ for the generalised
Fisher–KPP equation. -/
noncomputable def kaliappanSpeed (k : ℝ) : ℝ :=
  (k + 3) / Real.sqrt (2 * (k + 1))

theorem kaliappanSpeed_def (k : ℝ) :
    kaliappanSpeed k = (k + 3) / Real.sqrt (2 * (k + 1)) := by
  rfl

@[simp, grind =]
theorem kaliappanSpeed_apply (k : ℝ) :
    kaliappanSpeed k = (k + 3) / Real.sqrt (2 * (k + 1)) := by
  rfl

/-- Kaliappan's exponential spatial decay rate $m(k) = \frac{k - 1}{\sqrt{2(k + 1)}}$ for the
generalised Fisher–KPP travelling wave. -/
noncomputable def kaliappanRate (k : ℝ) : ℝ :=
  (k - 1) / Real.sqrt (2 * (k + 1))

theorem kaliappanRate_def (k : ℝ) :
    kaliappanRate k = (k - 1) / Real.sqrt (2 * (k + 1)) := by
  rfl

@[simp, grind =]
theorem kaliappanRate_apply (k : ℝ) :
    kaliappanRate k = (k - 1) / Real.sqrt (2 * (k + 1)) := by
  rfl

/-- Kaliappan's analytical travelling-wave solution
$$u(z) = \left(\frac{1}{1 - \Upsilon \exp(m z)}\right)^{2 / (k - 1)}$$
where $m = \frac{k - 1}{\sqrt{2(k + 1)}}$ and $\Upsilon \in \mathbb{R}$ is an integration
constant. -/
noncomputable def kaliappanSolution (k Upsilon z : ℝ) : ℝ :=
  (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) ^ (2 / (k - 1))

theorem kaliappanSolution_def (k Upsilon z : ℝ) :
    kaliappanSolution k Upsilon z =
      (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) ^ (2 / (k - 1)) := by
  rfl

@[simp, grind =]
theorem kaliappanSolution_apply (k Upsilon z : ℝ) :
    kaliappanSolution k Upsilon z =
      (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) ^ (2 / (k - 1)) := by
  rfl

/-- For $k > 1$, the exponential rate $m(k) = (k - 1)/\sqrt{2(k + 1)}$ is strictly positive. -/
theorem kaliappanRate_pos {k : ℝ} (hk : 1 < k) : 0 < kaliappanRate k := by
  rw [kaliappanRate_def]
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hk2 : 0 < 2 * (k + 1) := by linarith
  exact div_pos hk1 (Real.sqrt_pos.mpr hk2)

/-- For $k > 1$, the wave speed $c(k) = (k + 3)/\sqrt{2(k + 1)}$ is strictly positive. -/
theorem kaliappanSpeed_pos {k : ℝ} (hk : 1 < k) : 0 < kaliappanSpeed k := by
  rw [kaliappanSpeed_def]
  have hk3 : 0 < k + 3 := by linarith
  have hk2 : 0 < 2 * (k + 1) := by linarith
  exact div_pos hk3 (Real.sqrt_pos.mpr hk2)

/-- Algebraic parameter relation $\alpha(\alpha + 1) m^2 = 1$ between the exponent
$\alpha = 2 / (k - 1)$ and the exponential rate $m = (k - 1) / \sqrt{2(k + 1)}$ for $k > 1$. -/
theorem kaliappanRate_sq_mul_exponent {k : ℝ} (hk : 1 < k) :
    (2 / (k - 1)) * (2 / (k - 1) + 1) * kaliappanRate k ^ 2 = 1 := by
  rw [kaliappanRate_def, div_pow]
  have hk1 : k - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hk)
  have hk2 : 0 ≤ 2 * (k + 1) := by linarith
  have hk2_ne : 2 * (k + 1) ≠ 0 := by linarith
  rw [Real.sq_sqrt hk2]
  field_simp
  ring

/-- Algebraic parameter relation $(2\alpha + 1) m = c$ linking the exponent $\alpha = 2 / (k - 1)$,
the exponential rate $m = (k - 1) / \sqrt{2(k + 1)}$, and the wave speed
$c = (k + 3) / \sqrt{2(k + 1)}$ for $k > 1$. -/
theorem kaliappanSpeed_eq_mul_kaliappanRate {k : ℝ} (hk : 1 < k) :
    (2 * (2 / (k - 1)) + 1) * kaliappanRate k = kaliappanSpeed k := by
  rw [kaliappanRate_def, kaliappanSpeed_def]
  have hk1 : k - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hk)
  have hsqrt : Real.sqrt (2 * (k + 1)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  field_simp
  ring

/-- Helper derivative for the inner base $p(z) = 1 / (1 - \Upsilon \exp(m z))$ in Kaliappan's
solution: when $1 - \Upsilon \exp(m z) \neq 0$, its derivative is $m p(z) (p(z) - 1)$. -/
private lemma hasDerivAt_kaliappanBase {k Upsilon z : ℝ}
    (hdenom : 1 - Upsilon * Real.exp (kaliappanRate k * z) ≠ 0) :
    HasDerivAt (fun w ↦ 1 / (1 - Upsilon * Real.exp (kaliappanRate k * w)))
      (kaliappanRate k *
        (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) *
        (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1)) z := by
  have hlin : HasDerivAt (fun w ↦ kaliappanRate k * w) (kaliappanRate k) z := by
    simpa using (hasDerivAt_id z).const_mul (kaliappanRate k)
  have hexp :
      HasDerivAt (fun w ↦ Real.exp (kaliappanRate k * w))
        (Real.exp (kaliappanRate k * z) * kaliappanRate k) z :=
    hlin.exp
  have hq :
      HasDerivAt (fun w ↦ 1 - Upsilon * Real.exp (kaliappanRate k * w))
        (-(Upsilon * (Real.exp (kaliappanRate k * z) * kaliappanRate k))) z := by
    simpa using (hexp.const_mul Upsilon).const_sub 1
  have hinv :
      HasDerivAt (fun w ↦ (1 - Upsilon * Real.exp (kaliappanRate k * w))⁻¹)
        (-(-(Upsilon * (Real.exp (kaliappanRate k * z) * kaliappanRate k))) /
          (1 - Upsilon * Real.exp (kaliappanRate k * z)) ^ 2) z :=
    hq.inv hdenom
  simp only [one_div]
  convert hinv using 1
  field_simp
  ring

/-- First derivative of Kaliappan's travelling-wave solution at any point $z$ where
$1 - \Upsilon \exp(m z) > 0$. -/
theorem hasDerivAt_kaliappanSolution {k Upsilon z : ℝ}
    (hpos : 0 < 1 - Upsilon * Real.exp (kaliappanRate k * z)) :
    HasDerivAt (kaliappanSolution k Upsilon)
      ((2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon z *
        (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1)) z := by
  have hdenom : 1 - Upsilon * Real.exp (kaliappanRate k * z) ≠ 0 := ne_of_gt hpos
  have hbase_pos : 0 < 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) :=
    one_div_pos.mpr hpos
  have hbase_ne : 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) ≠ 0 :=
    ne_of_gt hbase_pos
  have hbase := hasDerivAt_kaliappanBase hdenom
  have hrpow :
      HasDerivAt (kaliappanSolution k Upsilon)
        (kaliappanRate k * (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) *
            (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1) *
          (2 / (k - 1)) *
          (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) ^ (2 / (k - 1) - 1)) z :=
    hbase.rpow_const (p := 2 / (k - 1)) (Or.inl hbase_ne)
  convert hrpow using 1
  rw [kaliappanSolution_def]
  have hpow :
      (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) ^ (2 / (k - 1)) =
        (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) ^ (2 / (k - 1) - 1) *
          (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) := by
    conv_lhs => rw [← sub_add_cancel (2 / (k - 1)) 1]
    rw [Real.rpow_add hbase_pos, Real.rpow_one]
  rw [hpow]
  ring

/-- Explicit formula for the first derivative of Kaliappan's solution when
$1 - \Upsilon \exp(m z) > 0$. -/
theorem deriv_kaliappanSolution {k Upsilon z : ℝ}
    (hpos : 0 < 1 - Upsilon * Real.exp (kaliappanRate k * z)) :
    deriv (kaliappanSolution k Upsilon) z =
      (2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon z *
        (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1) :=
  (hasDerivAt_kaliappanSolution hpos).deriv

/-- Explicit formula for the second derivative of Kaliappan's solution when
$1 - \Upsilon \exp(m z) > 0$. -/
theorem deriv2_kaliappanSolution {k Upsilon z : ℝ}
    (hpos : 0 < 1 - Upsilon * Real.exp (kaliappanRate k * z)) :
    deriv (deriv (kaliappanSolution k Upsilon)) z =
      (2 / (k - 1)) * kaliappanRate k ^ 2 * kaliappanSolution k Upsilon z *
        (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1) *
        ((2 / (k - 1) + 1) * (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) -
          2 / (k - 1)) := by
  have hcont : Continuous (fun w ↦ 1 - Upsilon * Real.exp (kaliappanRate k * w)) := by
    fun_prop
  have hev : ∀ᶠ w in nhds z, 0 < 1 - Upsilon * Real.exp (kaliappanRate k * w) :=
    (hcont.tendsto z).eventually (lt_mem_nhds hpos)
  have heq :
      deriv (kaliappanSolution k Upsilon) =ᶠ[nhds z]
        fun w ↦
          (2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon w *
            (1 / (1 - Upsilon * Real.exp (kaliappanRate k * w)) - 1) :=
    hev.mono fun w hw ↦ deriv_kaliappanSolution hw
  have h1 :
      HasDerivAt (fun w ↦ (2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon w)
        ((2 / (k - 1)) * kaliappanRate k *
          ((2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon z *
            (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1))) z :=
    (hasDerivAt_kaliappanSolution hpos).const_mul ((2 / (k - 1)) * kaliappanRate k)
  have h2 :
      HasDerivAt (fun w ↦ 1 / (1 - Upsilon * Real.exp (kaliappanRate k * w)) - 1)
        (kaliappanRate k *
          (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) *
          (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1)) z := by
    simpa using (hasDerivAt_kaliappanBase (ne_of_gt hpos)).sub_const 1
  have hprod :
      HasDerivAt
        (fun w ↦ (2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon w *
          (1 / (1 - Upsilon * Real.exp (kaliappanRate k * w)) - 1))
        ((2 / (k - 1)) * kaliappanRate k *
            ((2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon z *
              (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1)) *
          (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1) +
        (2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon z *
          (kaliappanRate k * (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) *
            (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1))) z :=
    h1.mul h2
  rw [heq.deriv_eq, hprod.deriv]
  ring

/-- Power identity relating $(u(z))^k$ and the squared base $p(z)^2$ for Kaliappan's solution when
$k > 1$ and $1 - \Upsilon \exp(m z) > 0$. -/
theorem kaliappanSolution_rpow_k {k Upsilon z : ℝ} (hk : 1 < k)
    (hpos : 0 < 1 - Upsilon * Real.exp (kaliappanRate k * z)) :
    kaliappanSolution k Upsilon z ^ k =
      kaliappanSolution k Upsilon z *
        (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) ^ 2 := by
  rw [kaliappanSolution_def]
  have hbase_pos : 0 < 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) :=
    one_div_pos.mpr hpos
  have hk1 : k - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hk)
  rw [← Real.rpow_mul (le_of_lt hbase_pos)]
  have hexp : 2 / (k - 1) * k = 2 / (k - 1) + 2 := by
    field_simp
    ring
  rw [hexp, Real.rpow_add hbase_pos, Real.rpow_two]

/-- **Kaliappan's analytical travelling-wave ODE theorem**: for $k > 1$ and any point $z$ where
$1 - \Upsilon \exp(m z) > 0$, the sigmoid profile $u = \mathrm{kaliappanSolution}(k, \Upsilon)$
satisfies
$$u''(z) + c(k) u'(z) + (u(z) - u(z)^k) = 0.$$ -/
theorem kaliappanSolution_solves_ode {k Upsilon z : ℝ} (hk : 1 < k)
    (hpos : 0 < 1 - Upsilon * Real.exp (kaliappanRate k * z)) :
    deriv (deriv (kaliappanSolution k Upsilon)) z +
      kaliappanSpeed k * deriv (kaliappanSolution k Upsilon) z +
      (kaliappanSolution k Upsilon z - kaliappanSolution k Upsilon z ^ k) = 0 := by
  rw [deriv2_kaliappanSolution hpos, deriv_kaliappanSolution hpos,
    kaliappanSolution_rpow_k hk hpos, ← kaliappanSpeed_eq_mul_kaliappanRate hk]
  set p := 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))
  set u := kaliappanSolution k Upsilon z
  have hrel := kaliappanRate_sq_mul_exponent hk
  calc
    2 / (k - 1) * kaliappanRate k ^ 2 * u * (p - 1) * ((2 / (k - 1) + 1) * p - 2 / (k - 1)) +
        (2 * (2 / (k - 1)) + 1) * kaliappanRate k *
          (2 / (k - 1) * kaliappanRate k * u * (p - 1)) +
        (u - u * p ^ 2)
      = ((2 / (k - 1)) * (2 / (k - 1) + 1) * kaliappanRate k ^ 2 - 1) * u * (p ^ 2 - 1) := by
        ring
    _ = (1 - 1) * u * (p ^ 2 - 1) := by rw [hrel]
    _ = 0 := by ring

/-- **Kaliappan's solution satisfies the reduced travelling-wave ODE**: for $D(u) = 1$,
$\mu(u) = 0$, $g(u) = u - u^k$, wave speed $c = \mathrm{kaliappanSpeed}(k)$, $k > 1$, and
$1 - \Upsilon \exp(m z) > 0$, `kaliappanSolution k Upsilon` satisfies `travellingWaveODE`. -/
theorem travellingWaveODE_kaliappanSolution {k Upsilon z : ℝ} (hk : 1 < k)
    (hpos : 0 < 1 - Upsilon * Real.exp (kaliappanRate k * z)) :
    travellingWaveODE (fun _ ↦ 1) (fun _ ↦ 0) (kaliappanProliferation k)
      (kaliappanSpeed k) (kaliappanSolution k Upsilon) z := by
  rw [travellingWaveODE_iff, kaliappanProliferation_apply]
  simp only [one_mul, zero_add]
  linarith [kaliappanSolution_solves_ode hk hpos]

/-- When $\Upsilon < 0$, the denominator $1 - \Upsilon \exp(m z)$ is strictly greater than $1$ for
all $z \in \mathbb{R}$. -/
theorem one_lt_kaliappanDenom {k Upsilon : ℝ} (hUps : Upsilon < 0) (z : ℝ) :
    1 < 1 - Upsilon * Real.exp (kaliappanRate k * z) := by
  have hexp : 0 < Real.exp (kaliappanRate k * z) := Real.exp_pos _
  have hmul : Upsilon * Real.exp (kaliappanRate k * z) < 0 :=
    mul_neg_of_neg_of_pos hUps hexp
  linarith

/-- When $\Upsilon < 0$, the denominator $1 - \Upsilon \exp(m z)$ is strictly positive for all
$z \in \mathbb{R}$. -/
theorem kaliappanDenom_pos {k Upsilon : ℝ} (hUps : Upsilon < 0) (z : ℝ) :
    0 < 1 - Upsilon * Real.exp (kaliappanRate k * z) :=
  lt_trans zero_lt_one (one_lt_kaliappanDenom hUps z)

/-- When $\Upsilon < 0$, Kaliappan's solution is strictly positive for all $z \in \mathbb{R}$. -/
theorem kaliappanSolution_pos {k Upsilon : ℝ} (hUps : Upsilon < 0) (z : ℝ) :
    0 < kaliappanSolution k Upsilon z := by
  rw [kaliappanSolution_def]
  exact Real.rpow_pos_of_pos (one_div_pos.mpr (kaliappanDenom_pos hUps z)) _

/-- When $k > 1$ and $\Upsilon < 0$, Kaliappan's solution is strictly bounded above by $1$ for all
$z \in \mathbb{R}$. -/
theorem kaliappanSolution_lt_one {k Upsilon : ℝ} (hk : 1 < k) (hUps : Upsilon < 0) (z : ℝ) :
    kaliappanSolution k Upsilon z < 1 := by
  rw [kaliappanSolution_def]
  have hdenom : 1 < 1 - Upsilon * Real.exp (kaliappanRate k * z) :=
    one_lt_kaliappanDenom hUps z
  have hbase_pos : 0 ≤ 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) :=
    le_of_lt (one_div_pos.mpr (lt_trans zero_lt_one hdenom))
  have hbase_lt : 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) < 1 :=
    div_lt_one (lt_trans zero_lt_one hdenom) |>.mpr hdenom
  have hexp_pos : 0 < 2 / (k - 1) := div_pos zero_lt_two (sub_pos.mpr hk)
  exact Real.rpow_lt_one hbase_pos hbase_lt hexp_pos

/-- **Right asymptotic boundary condition for Kaliappan's travelling wave**: for $k > 1$ and
$\Upsilon < 0$, $\lim_{z \to \infty} u(z) = 0$. -/
theorem tendsto_kaliappanSolution_atTop {k Upsilon : ℝ} (hk : 1 < k) (hUps : Upsilon < 0) :
    Filter.Tendsto (kaliappanSolution k Upsilon) Filter.atTop (nhds 0) := by
  have hm : 0 < kaliappanRate k := kaliappanRate_pos hk
  have hexp_pos : 0 < 2 / (k - 1) := div_pos zero_lt_two (sub_pos.mpr hk)
  have h1 : Filter.Tendsto (fun z : ℝ ↦ kaliappanRate k * z) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hm Filter.tendsto_id
  have h2 :
      Filter.Tendsto (fun z : ℝ ↦ Real.exp (kaliappanRate k * z)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp h1
  have h3 :
      Filter.Tendsto (fun z : ℝ ↦ -Upsilon * Real.exp (kaliappanRate k * z))
        Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.mpr hUps) h2
  have h4 :
      Filter.Tendsto (fun z : ℝ ↦ 1 - Upsilon * Real.exp (kaliappanRate k * z))
        Filter.atTop Filter.atTop := by
    have h4' :
        Filter.Tendsto (fun z : ℝ ↦ 1 + -Upsilon * Real.exp (kaliappanRate k * z))
          Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 h3
    simpa [sub_eq_add_neg] using h4'
  have h5 :
      Filter.Tendsto (fun z : ℝ ↦ 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)))
        Filter.atTop (nhds 0) := by
    have h5' :
        Filter.Tendsto (fun z : ℝ ↦ (1 - Upsilon * Real.exp (kaliappanRate k * z))⁻¹)
          Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h4
    simpa only [one_div] using h5'
  have h6 :
      Filter.Tendsto (kaliappanSolution k Upsilon)
        Filter.atTop (nhds (0 ^ (2 / (k - 1)))) :=
    ((Real.continuous_rpow_const (le_of_lt hexp_pos)).tendsto 0).comp h5
  rw [Real.zero_rpow (ne_of_gt hexp_pos)] at h6
  exact h6

/-- **Left asymptotic boundary condition for Kaliappan's travelling wave**: for $k > 1$,
$\lim_{z \to -\infty} u(z) = 1$. -/
theorem tendsto_kaliappanSolution_atBot {k Upsilon : ℝ} (hk : 1 < k) :
    Filter.Tendsto (kaliappanSolution k Upsilon) Filter.atBot (nhds 1) := by
  have hm : 0 < kaliappanRate k := kaliappanRate_pos hk
  have h1 : Filter.Tendsto (fun z : ℝ ↦ kaliappanRate k * z) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot hm Filter.tendsto_id
  have h2 :
      Filter.Tendsto (fun z : ℝ ↦ Real.exp (kaliappanRate k * z)) Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h3 :
      Filter.Tendsto (fun z : ℝ ↦ 1 - Upsilon * Real.exp (kaliappanRate k * z))
        Filter.atBot (nhds 1) := by
    have h3' := (tendsto_const_nhds (x := (1 : ℝ))).sub (h2.const_mul Upsilon)
    rwa [mul_zero, sub_zero] at h3'
  have h4 :
      Filter.Tendsto (fun z : ℝ ↦ 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)))
        Filter.atBot (nhds 1) := by
    have h4' := (tendsto_const_nhds (x := (1 : ℝ))).div h3 one_ne_zero
    rwa [div_one] at h4'
  have h5 :
      Filter.Tendsto (kaliappanSolution k Upsilon)
        Filter.atBot (nhds (1 ^ (2 / (k - 1)))) :=
    ((Real.continuousAt_rpow_const 1 (2 / (k - 1)) (Or.inl one_ne_zero)).tendsto).comp h4
  rwa [Real.one_rpow] at h5

/-- **PDE verification for Kaliappan's travelling wave**: for $k > 1$, the spatio-temporal
profile $u(x, t) = \mathrm{kaliappanSolution}(k, \Upsilon, x - c(k)t)$ satisfies the
reaction-diffusion-advection PDE with $D(u) = 1$, $\mu(u) = 0$, and $g(u) = u - u^k$ at every
$(x, t)$ where $1 - \Upsilon \exp(m(k)(x - c(k)t)) > 0$. -/
theorem reactionDiffusionAdvectionPDE_kaliappanSolution {k Upsilon x t : ℝ} (hk : 1 < k)
    (hpos : 0 < 1 - Upsilon * Real.exp (kaliappanRate k * (x - kaliappanSpeed k * t))) :
    reactionDiffusionAdvectionPDE (fun _ ↦ 1) (fun _ ↦ 0) (kaliappanProliferation k)
      (fun x' t' ↦ kaliappanSolution k Upsilon (x' - kaliappanSpeed k * t')) x t := by
  have hU : DifferentiableAt ℝ (kaliappanSolution k Upsilon) (x - kaliappanSpeed k * t) :=
    (hasDerivAt_kaliappanSolution hpos).differentiableAt
  exact (reactionDiffusionAdvectionPDE_travellingWave_iff _ _ _ _ _ x t hU).mpr
    (travellingWaveODE_kaliappanSolution hk hpos)

/-- When $\Upsilon = 0$, Kaliappan's formula degenerates to the constant unit profile $u \equiv 1$
and therefore fails $\lim_{z \to \infty} u(z) = 0$. -/
theorem kaliappanSolution_zero_upsilon_eq_one (k z : ℝ) :
    kaliappanSolution k 0 z = 1 := by
  simp

theorem not_tendsto_kaliappanSolution_zero_upsilon_atTop (k : ℝ) :
    ¬ Filter.Tendsto (kaliappanSolution k 0) Filter.atTop (nhds 0) := by
  intro h0
  have hconst : Filter.Tendsto (kaliappanSolution k 0) Filter.atTop (nhds 1) := by
    have hfun : kaliappanSolution k 0 = fun _ : ℝ ↦ (1 : ℝ) := by
      ext z; exact kaliappanSolution_zero_upsilon_eq_one k z
    rw [hfun]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hconst h0)

/-- When $k > 1$ and $\Upsilon > 0$, the denominator $1 - \Upsilon\exp(m z)$ vanishes at
$z_0 = \frac{1}{m}\ln(1/\Upsilon)$. -/
theorem exists_kaliappan_singularity_of_upsilon_pos {k Upsilon : ℝ} (hk : 1 < k)
    (hUps : 0 < Upsilon) :
    ∃ z₀ : ℝ, 1 - Upsilon * Real.exp (kaliappanRate k * z₀) = 0 := by
  refine ⟨(1 / kaliappanRate k) * Real.log (1 / Upsilon), ?_⟩
  have hm_ne : kaliappanRate k ≠ 0 := (kaliappanRate_pos hk).ne'
  have hUps_ne : Upsilon ≠ 0 := hUps.ne'
  have harg_pos : 0 < 1 / Upsilon := one_div_pos.mpr hUps
  have hmz :
      kaliappanRate k * ((1 / kaliappanRate k) * Real.log (1 / Upsilon)) =
        Real.log (1 / Upsilon) := by
    field_simp
  rw [hmz, Real.exp_log harg_pos]
  field_simp
  ring

/-- When $k > 1$ and $\Upsilon > 0$, Kaliappan's profile strictly exceeds $1$ on $(-\infty, z_0)$
where $z_0 = \frac{1}{m}\ln(1/\Upsilon)$. -/
theorem one_lt_kaliappanSolution_of_upsilon_pos {k Upsilon z : ℝ} (hk : 1 < k)
    (hUps : 0 < Upsilon) (hz : z < (1 / kaliappanRate k) * Real.log (1 / Upsilon)) :
    1 < kaliappanSolution k Upsilon z := by
  have hm : 0 < kaliappanRate k := kaliappanRate_pos hk
  have hm_ne : kaliappanRate k ≠ 0 := hm.ne'
  have hUps_ne : Upsilon ≠ 0 := hUps.ne'
  have harg_pos : 0 < 1 / Upsilon := one_div_pos.mpr hUps
  have hmz_lt : kaliappanRate k * z < Real.log (1 / Upsilon) := by
    have hm' := mul_lt_mul_of_pos_left hz hm
    have hmc :
        kaliappanRate k * ((1 / kaliappanRate k) * Real.log (1 / Upsilon)) =
          Real.log (1 / Upsilon) := by
      field_simp
    rwa [hmc] at hm'
  have hexp_lt : Real.exp (kaliappanRate k * z) < 1 / Upsilon := by
    calc
      Real.exp (kaliappanRate k * z) < Real.exp (Real.log (1 / Upsilon)) :=
        Real.exp_lt_exp.mpr hmz_lt
      _ = 1 / Upsilon := Real.exp_log harg_pos
  have hmul_lt : Upsilon * Real.exp (kaliappanRate k * z) < 1 := by
    have hm' := mul_lt_mul_of_pos_left hexp_lt hUps
    have h1 : Upsilon * (1 / Upsilon) = 1 := by field_simp
    rwa [h1] at hm'
  have hmul_pos : 0 < Upsilon * Real.exp (kaliappanRate k * z) :=
    mul_pos hUps (Real.exp_pos _)
  have hbase_gt : 1 < 1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) :=
    one_lt_one_div (by linarith) (by linarith)
  have hexp_pos : 0 < 2 / (k - 1) := div_pos zero_lt_two (sub_pos.mpr hk)
  rw [kaliappanSolution_def]
  exact Real.one_lt_rpow hbase_gt hexp_pos

/-- When $k > 1$ and $\Upsilon > 0$, Kaliappan's profile blows up to $+\infty$ as
$z \to z_0^-$ where $z_0 = \frac{1}{m}\ln(1/\Upsilon)$. -/
theorem tendsto_kaliappanSolution_atTop_nhdsWithin_of_upsilon_pos {k Upsilon : ℝ} (hk : 1 < k)
    (hUps : 0 < Upsilon) :
    Filter.Tendsto (kaliappanSolution k Upsilon)
      (nhdsWithin ((1 / kaliappanRate k) * Real.log (1 / Upsilon))
        (Set.Iio ((1 / kaliappanRate k) * Real.log (1 / Upsilon))))
      Filter.atTop := by
  set z₀ : ℝ := (1 / kaliappanRate k) * Real.log (1 / Upsilon)
  have hm : 0 < kaliappanRate k := kaliappanRate_pos hk
  have hm_ne : kaliappanRate k ≠ 0 := hm.ne'
  have hUps_ne : Upsilon ≠ 0 := hUps.ne'
  have harg_pos : 0 < 1 / Upsilon := one_div_pos.mpr hUps
  have hden0 : 1 - Upsilon * Real.exp (kaliappanRate k * z₀) = 0 := by
    have hmz : kaliappanRate k * z₀ = Real.log (1 / Upsilon) := by
      dsimp [z₀]; field_simp
    rw [hmz, Real.exp_log harg_pos]
    field_simp
    ring
  have hden_pos : ∀ z ∈ Set.Iio z₀, 0 < 1 - Upsilon * Real.exp (kaliappanRate k * z) := by
    intro z hz
    have hexp : Real.exp (kaliappanRate k * z) < Real.exp (kaliappanRate k * z₀) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hm)
    have hmul :
        Upsilon * Real.exp (kaliappanRate k * z) < Upsilon * Real.exp (kaliappanRate k * z₀) :=
      mul_lt_mul_of_pos_left hexp hUps
    linarith
  let g : ℝ → ℝ := fun z ↦ 1 - Upsilon * Real.exp (kaliappanRate k * z)
  have hg_cont : Continuous g := by fun_prop
  have hg_nhds : Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhds 0) := by
    have h0 : Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhds (g z₀)) :=
      (hg_cont.continuousAt (x := z₀)).tendsto.mono_left nhdsWithin_le_nhds
    change Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀))
      (nhds (1 - Upsilon * Real.exp (kaliappanRate k * z₀))) at h0
    rwa [hden0] at h0
  have hg_within : Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg_nhds
      (eventually_mem_nhdsWithin.mono fun z hz ↦ hden_pos z hz)
  have hinv_top :
      Filter.Tendsto (fun z ↦ 1 / g z) (nhdsWithin z₀ (Set.Iio z₀)) Filter.atTop := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hg_within
  have hexp_pos : 0 < 2 / (k - 1) := div_pos zero_lt_two (sub_pos.mpr hk)
  have hrpow_top : Filter.Tendsto (fun x : ℝ ↦ x ^ (2 / (k - 1))) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hexp_pos
  exact hrpow_top.comp hinv_top

end Papers.arxiv_2310_08296
