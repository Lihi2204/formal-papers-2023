module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# 1D Self-Gravitating Fluid Equations, Riemann Invariants, and Linear Jeans Dispersion

Formalization of Section 1 of G. N. Koutsokostas, S. Sypsas, O. Evnin, T. P. Horikis, and
D. J. Frantzeskakis, *Nonlinear instability and solitons in a self-gravitating fluid*,
`arXiv:2312.16577v1` (compiled source `fluid14.tex`, lines 108–255), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2312_16577.partialX`, `Papers.arxiv_2312_16577.partialT`,
  `Papers.arxiv_2312_16577.ContinuityEq1D`, `Papers.arxiv_2312_16577.EulerEq1D`,
  `Papers.arxiv_2312_16577.MomentumConservEq1D`,
  `Papers.arxiv_2312_16577.euler1D_iff_conservationForm`: 1D isentropic continuity and Euler
  equations and equivalence with conservation form.
- `Papers.arxiv_2312_16577.riemannInvariant1`, `Papers.arxiv_2312_16577.riemannInvariant2`,
  `Papers.arxiv_2312_16577.charVelocity1`, `Papers.arxiv_2312_16577.charVelocity2`,
  `Papers.arxiv_2312_16577.riemannInvariant_recover_velocity`,
  `Papers.arxiv_2312_16577.riemannInvariant_recover_g`,
  `Papers.arxiv_2312_16577.riemannInvariant_recover_density`,
  `Papers.arxiv_2312_16577.riemannInvariant1_advection`,
  `Papers.arxiv_2312_16577.riemannInvariant2_advection`: Riemann invariants, characteristic
  velocities, diagonalization, and algebraic inversion.
- `Papers.arxiv_2312_16577.polytropicSoundSpeed`,
  `Papers.arxiv_2312_16577.polytropicRiemannIntegral`,
  `Papers.arxiv_2312_16577.polytropicDensityOfIntegral`,
  `Papers.arxiv_2312_16577.hasDerivAt_polytropicPressure`,
  `Papers.arxiv_2312_16577.hasDerivAt_polytropicRiemannIntegral`,
  `Papers.arxiv_2312_16577.strictMonoOn_polytropicSoundSpeed`,
  `Papers.arxiv_2312_16577.strictMonoOn_polytropicRiemannIntegral`,
  `Papers.arxiv_2312_16577.polytropic_riemann_recovery`: polytropic equation of state,
  sound speed, Riemann integral monotonicity, and density inversion.
- `Papers.arxiv_2312_16577.EulerPoisson1D`,
  `Papers.arxiv_2312_16577.uniformEquilibrium_solves_eulerPoisson1D`,
  `Papers.arxiv_2312_16577.LinearizedEulerPoisson1D`,
  `Papers.arxiv_2312_16577.perturbationAnsatz1D_linearizes`,
  `Papers.arxiv_2312_16577.linearizedEulerPoisson1D_wave_eq`,
  `Papers.arxiv_2312_16577.jeansWavenumber1D`, `Papers.arxiv_2312_16577.planeWave1D`,
  `Papers.arxiv_2312_16577.jeansDispersion1D_iff`: 1D self-gravitating Euler–Poisson system,
  equilibrium, linearization, forced wave PDE, and 1D Jeans dispersion relation.

## Source correspondence

Formalizes `fluid14.tex` (Section 1, lines 116–255):
equations `\label{ce}`,
`\label{r12}`–`\label{RIe}`, footnote 1 and density recovery (lines 182–191), and
`\label{Eeon}`–`\label{JIdr}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16577

/-! ### Section 1: 1D Isentropic Euler–Continuity System & Riemann Invariants -/

/-- Spatial partial derivative $\partial_x f(x, t)$ of $f : \mathbb{R}^2 \to \mathbb{R}$. -/
@[expose]
noncomputable def partialX (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' t) x

@[simp]
theorem partialX_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX f x t = deriv (fun x' ↦ f x' t) x := rfl

/-- Temporal partial derivative $\partial_t f(x, t)$ of $f : \mathbb{R}^2 \to \mathbb{R}$. -/
@[expose]
noncomputable def partialT (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (f x) t

@[simp]
theorem partialT_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT f x t = deriv (f x) t := rfl

/-- The 1D continuity equation $\partial_t \rho + \partial_x(\rho u) = 0$. -/
@[expose]
def ContinuityEq1D (ρ u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, partialT ρ x t + partialX (fun x' t' ↦ ρ x' t' * u x' t') x t = 0

@[simp]
theorem continuityEq1D_iff (ρ u : ℝ → ℝ → ℝ) :
    ContinuityEq1D ρ u ↔
      ∀ x t, partialT ρ x t + partialX (fun x' t' ↦ ρ x' t' * u x' t') x t = 0 :=
  Iff.rfl

/-- The 1D isentropic Euler momentum equation
$\partial_t u + u \partial_x u = -\frac{1}{\rho}\partial_x p(\rho)$. -/
@[expose]
def EulerEq1D (p : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t,
    partialT u x t + u x t * partialX u x t =
      -(1 / ρ x t) * partialX (fun x' t' ↦ p (ρ x' t')) x t

@[simp]
theorem eulerEq1D_iff (p : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) :
    EulerEq1D p ρ u ↔
      ∀ x t, partialT u x t + u x t * partialX u x t =
        -(1 / ρ x t) * partialX (fun x' t' ↦ p (ρ x' t')) x t :=
  Iff.rfl

/-- The 1D momentum conservation equation
$\partial_t(\rho u) + \partial_x(\rho u^2 + p(\rho)) = 0$. -/
@[expose]
def MomentumConservEq1D (p : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t,
    partialT (fun x' t' ↦ ρ x' t' * u x' t') x t +
      partialX (fun x' t' ↦ ρ x' t' * u x' t' ^ 2 + p (ρ x' t')) x t = 0

@[simp]
theorem momentumConservEq1D_iff (p : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) :
    MomentumConservEq1D p ρ u ↔
      ∀ x t, partialT (fun x' t' ↦ ρ x' t' * u x' t') x t +
        partialX (fun x' t' ↦ ρ x' t' * u x' t' ^ 2 + p (ρ x' t')) x t = 0 :=
  Iff.rfl

private lemma conserv_product_identities {p : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρx : DifferentiableAt ℝ (fun x' ↦ ρ x' t) x)
    (hρt : DifferentiableAt ℝ (ρ x) t)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x)
    (hut : DifferentiableAt ℝ (u x) t)
    (hp : DifferentiableAt ℝ p (ρ x t)) :
    partialT (fun x' t' ↦ ρ x' t' * u x' t') x t +
        partialX (fun x' t' ↦ ρ x' t' * u x' t' ^ 2 + p (ρ x' t')) x t =
      (partialT ρ x t + partialX (fun x' t' ↦ ρ x' t' * u x' t') x t) * u x t +
        (ρ x t * (partialT u x t + u x t * partialX u x t) +
          partialX (fun x' t' ↦ p (ρ x' t')) x t) := by
  have hdt :
      partialT (fun x' t' ↦ ρ x' t' * u x' t') x t =
        partialT ρ x t * u x t + ρ x t * partialT u x t := by
    simp only [partialT_apply]
    exact deriv_fun_mul hρt hut
  have hdx_ru :
      partialX (fun x' t' ↦ ρ x' t' * u x' t') x t =
        partialX ρ x t * u x t + ρ x t * partialX u x t := by
    simp only [partialX_apply]
    exact deriv_fun_mul hρx hux
  have hdx_ru2p :
      partialX (fun x' t' ↦ ρ x' t' * u x' t' ^ 2 + p (ρ x' t')) x t =
        partialX ρ x t * u x t ^ 2 + ρ x t * (2 * u x t * partialX u x t) +
          partialX (fun x' t' ↦ p (ρ x' t')) x t := by
    simp only [partialX_apply]
    have h1 : DifferentiableAt ℝ (fun x' ↦ ρ x' t * u x' t ^ 2) x := hρx.mul (hux.pow 2)
    have h2 : DifferentiableAt ℝ (fun x' ↦ p (ρ x' t)) x := hp.comp x hρx
    have hp2 : deriv (fun x' ↦ u x' t ^ 2) x = 2 * u x t * deriv (fun x' ↦ u x' t) x := by
      have hsq := ((hux.hasDerivAt).pow 2).deriv
      change deriv (fun x' ↦ u x' t ^ 2) x = 2 * u x t ^ (2 - 1) * deriv (fun x' ↦ u x' t) x at hsq
      simpa [mul_assoc] using hsq
    have hmul2 :
        deriv (fun x' ↦ ρ x' t * u x' t ^ 2) x =
          deriv (fun x' ↦ ρ x' t) x * u x t ^ 2 + ρ x t * deriv (fun x' ↦ u x' t ^ 2) x :=
      deriv_fun_mul hρx (hux.pow 2)
    rw [deriv_fun_add h1 h2, hmul2, hp2]
  rw [hdt, hdx_ru, hdx_ru2p]
  ring

/-- For differentiable fields $(\rho, u)$ with $\rho(x, t) > 0$ and differentiable pressure
$p(\rho)$, the 1D Euler–continuity system is equivalent to its conservation form. -/
theorem euler1D_iff_conservationForm {p : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ}
    (hρ_pos : ∀ x t, 0 < ρ x t)
    (hρx : ∀ x t, DifferentiableAt ℝ (fun x' ↦ ρ x' t) x)
    (hρt : ∀ x t, DifferentiableAt ℝ (ρ x) t)
    (hux : ∀ x t, DifferentiableAt ℝ (fun x' ↦ u x' t) x)
    (hut : ∀ x t, DifferentiableAt ℝ (u x) t)
    (hp : ∀ x t, DifferentiableAt ℝ p (ρ x t)) :
    (ContinuityEq1D ρ u ∧ EulerEq1D p ρ u) ↔
      (ContinuityEq1D ρ u ∧ MomentumConservEq1D p ρ u) := by
  refine and_congr_right fun hcont ↦ ?_
  constructor
  · intro heul x t
    have hne : ρ x t ≠ 0 := (hρ_pos x t).ne'
    rw [conserv_product_identities (hρx x t) (hρt x t) (hux x t) (hut x t) (hp x t),
      hcont x t, heul x t]
    field_simp [hne]
    ring
  · intro hcons x t
    have hne : ρ x t ≠ 0 := (hρ_pos x t).ne'
    have hid := conserv_product_identities (hρx x t) (hρt x t) (hux x t) (hut x t) (hp x t)
    rw [hcons x t, hcont x t] at hid
    have hkey :
        ρ x t * (partialT u x t + u x t * partialX u x t) +
          partialX (fun x' t' ↦ p (ρ x' t')) x t = 0 := by
      linarith
    calc
      partialT u x t + u x t * partialX u x t
        = (ρ x t * (partialT u x t + u x t * partialX u x t)) / ρ x t := by field_simp [hne]
      _ = (-partialX (fun x' t' ↦ p (ρ x' t')) x t) / ρ x t := by congr 1; linarith
      _ = -(1 / ρ x t) * partialX (fun x' t' ↦ p (ρ x' t')) x t := by ring

/-- First Riemann invariant $r_1(x, t) = u(x, t) - g(\rho(x, t))$. -/
@[expose]
def riemannInvariant1 (g : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - g (ρ x t)

@[simp]
theorem riemannInvariant1_apply (g : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) :
    riemannInvariant1 g ρ u x t = u x t - g (ρ x t) := rfl

/-- Second Riemann invariant $r_2(x, t) = u(x, t) + g(\rho(x, t))$. -/
@[expose]
def riemannInvariant2 (g : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t + g (ρ x t)

@[simp]
theorem riemannInvariant2_apply (g : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) :
    riemannInvariant2 g ρ u x t = u x t + g (ρ x t) := rfl

/-- First characteristic velocity $v_1(x, t) = u(x, t) - c_s(\rho(x, t))$. -/
@[expose]
def charVelocity1 (cs : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - cs (ρ x t)

@[simp]
theorem charVelocity1_apply (cs : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) :
    charVelocity1 cs ρ u x t = u x t - cs (ρ x t) := rfl

/-- Second characteristic velocity $v_2(x, t) = u(x, t) + c_s(\rho(x, t))$. -/
@[expose]
def charVelocity2 (cs : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t + cs (ρ x t)

@[simp]
theorem charVelocity2_apply (cs : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) :
    charVelocity2 cs ρ u x t = u x t + cs (ρ x t) := rfl

/-- Recovery of the velocity $u = \frac{1}{2}(r_1 + r_2)$ from the Riemann invariants. -/
theorem riemannInvariant_recover_velocity (g : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (1 / 2 : ℝ) * (riemannInvariant1 g ρ u x t + riemannInvariant2 g ρ u x t) = u x t := by
  simp only [riemannInvariant1_apply, riemannInvariant2_apply]
  ring

/-- Recovery of $g(\rho) = \frac{1}{2}(r_2 - r_1)$ from the Riemann invariants. -/
theorem riemannInvariant_recover_g (g : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (1 / 2 : ℝ) * (riemannInvariant2 g ρ u x t - riemannInvariant1 g ρ u x t) = g (ρ x t) := by
  simp only [riemannInvariant1_apply, riemannInvariant2_apply]
  ring

/-- Recovery of the density $\rho = g^{-1}(\frac{1}{2}(r_2 - r_1))$ when $g$ is left-invertible
on positive densities. -/
theorem riemannInvariant_recover_density {g gInv : ℝ → ℝ} (hinv : ∀ r > 0, gInv (g r) = r)
    {ρ u : ℝ → ℝ → ℝ} {x t : ℝ} (hρ : 0 < ρ x t) :
    gInv ((1 / 2 : ℝ) * (riemannInvariant2 g ρ u x t - riemannInvariant1 g ρ u x t)) = ρ x t := by
  rw [riemannInvariant_recover_g]
  exact hinv (ρ x t) hρ

private lemma riemann_signed_advection (s : ℝ) {p cs g : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρ_pos : 0 < ρ x t)
    (hρx : DifferentiableAt ℝ (fun x' ↦ ρ x' t) x)
    (hρt : DifferentiableAt ℝ (ρ x) t)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x)
    (hut : DifferentiableAt ℝ (u x) t)
    (hp : HasDerivAt p (cs (ρ x t) ^ 2) (ρ x t))
    (hg : HasDerivAt g (cs (ρ x t) / ρ x t) (ρ x t))
    (hcont : partialT ρ x t + partialX (fun x' t' ↦ ρ x' t' * u x' t') x t = 0)
    (heul : partialT u x t + u x t * partialX u x t =
      -(1 / ρ x t) * partialX (fun x' t' ↦ p (ρ x' t')) x t) :
    partialT (fun x' t' ↦ u x' t' + s * g (ρ x' t')) x t +
      (u x t + s * cs (ρ x t)) *
        partialX (fun x' t' ↦ u x' t' + s * g (ρ x' t')) x t =
      (s ^ 2 - 1) * (cs (ρ x t) * (cs (ρ x t) / ρ x t) * partialX ρ x t) := by
  have hne : ρ x t ≠ 0 := hρ_pos.ne'
  have hgx : partialX (fun x' t' ↦ g (ρ x' t')) x t = (cs (ρ x t) / ρ x t) * partialX ρ x t := by
    simp only [partialX_apply]
    exact (hg.comp x hρx.hasDerivAt).deriv
  have hgt : partialT (fun x' t' ↦ g (ρ x' t')) x t = (cs (ρ x t) / ρ x t) * partialT ρ x t := by
    simp only [partialT_apply]
    exact (hg.comp t hρt.hasDerivAt).deriv
  have hpx : partialX (fun x' t' ↦ p (ρ x' t')) x t = cs (ρ x t) ^ 2 * partialX ρ x t := by
    simp only [partialX_apply]
    exact (hp.comp x hρx.hasDerivAt).deriv
  have hdx_ru :
      partialX (fun x' t' ↦ ρ x' t' * u x' t') x t =
        partialX ρ x t * u x t + ρ x t * partialX u x t := by
    simp only [partialX_apply]
    exact deriv_fun_mul hρx hux
  have hrt :
      partialT (fun x' t' ↦ u x' t' + s * g (ρ x' t')) x t =
        partialT u x t + s * partialT (fun x' t' ↦ g (ρ x' t')) x t := by
    simp only [partialT_apply]
    have hg' : HasDerivAt (fun t' ↦ s * g (ρ x t')) (s * deriv (fun t' ↦ g (ρ x t')) t) t := by
      have hc := (hg.comp t hρt.hasDerivAt).const_mul s
      rwa [← (hg.comp t hρt.hasDerivAt).deriv] at hc
    exact (hut.hasDerivAt.add hg').deriv
  have hrx :
      partialX (fun x' t' ↦ u x' t' + s * g (ρ x' t')) x t =
        partialX u x t + s * partialX (fun x' t' ↦ g (ρ x' t')) x t := by
    simp only [partialX_apply]
    have hg' :
        HasDerivAt (fun x' ↦ s * g (ρ x' t)) (s * deriv (fun x' ↦ g (ρ x' t)) x) x := by
      have hc := (hg.comp x hρx.hasDerivAt).const_mul s
      rwa [← (hg.comp x hρx.hasDerivAt).deriv] at hc
    exact (hux.hasDerivAt.add hg').deriv
  rw [hrt, hrx, hgt, hgx]
  rw [hdx_ru] at hcont
  rw [hpx] at heul
  have h1 :
      partialT u x t + u x t * partialX u x t +
        (1 / ρ x t) * (cs (ρ x t) ^ 2 * partialX ρ x t) = 0 := by
    linarith
  have h2 :
      (s * (cs (ρ x t) / ρ x t)) *
        (partialT ρ x t + partialX ρ x t * u x t + ρ x t * partialX u x t) = 0 := by
    rw [add_assoc, hcont, mul_zero]
  have h3 :
      (s * (cs (ρ x t) / ρ x t)) * (ρ x t * partialX u x t) = s * cs (ρ x t) * partialX u x t := by
    field_simp [hne]
  have h4 :
      (1 / ρ x t) * (cs (ρ x t) ^ 2 * partialX ρ x t) =
        cs (ρ x t) * (cs (ρ x t) / ρ x t) * partialX ρ x t := by
    field_simp [hne]
  linear_combination h1 + h2 - h3 - h4

/-- Diagonalized advection equation $\partial_t r_1 + v_1 \partial_x r_1 = 0$ for the first
Riemann invariant. -/
theorem riemannInvariant1_advection {p cs g : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρ_pos : 0 < ρ x t)
    (hρx : DifferentiableAt ℝ (fun x' ↦ ρ x' t) x)
    (hρt : DifferentiableAt ℝ (ρ x) t)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x)
    (hut : DifferentiableAt ℝ (u x) t)
    (hp : HasDerivAt p (cs (ρ x t) ^ 2) (ρ x t))
    (hg : HasDerivAt g (cs (ρ x t) / ρ x t) (ρ x t))
    (hcont : partialT ρ x t + partialX (fun x' t' ↦ ρ x' t' * u x' t') x t = 0)
    (heul : partialT u x t + u x t * partialX u x t =
      -(1 / ρ x t) * partialX (fun x' t' ↦ p (ρ x' t')) x t) :
    partialT (riemannInvariant1 g ρ u) x t +
      charVelocity1 cs ρ u x t * partialX (riemannInvariant1 g ρ u) x t = 0 := by
  have h := riemann_signed_advection (-1) hρ_pos hρx hρt hux hut hp hg hcont heul
  have hr1 : riemannInvariant1 g ρ u = fun x' t' ↦ u x' t' + (-1) * g (ρ x' t') := by
    ext x' t'; simp [sub_eq_add_neg]
  have hv1 : charVelocity1 cs ρ u x t = u x t + (-1) * cs (ρ x t) := by
    simp [sub_eq_add_neg]
  rw [hr1, hv1]
  linarith

/-- Diagonalized advection equation $\partial_t r_2 + v_2 \partial_x r_2 = 0$ for the second
Riemann invariant. -/
theorem riemannInvariant2_advection {p cs g : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρ_pos : 0 < ρ x t)
    (hρx : DifferentiableAt ℝ (fun x' ↦ ρ x' t) x)
    (hρt : DifferentiableAt ℝ (ρ x) t)
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' t) x)
    (hut : DifferentiableAt ℝ (u x) t)
    (hp : HasDerivAt p (cs (ρ x t) ^ 2) (ρ x t))
    (hg : HasDerivAt g (cs (ρ x t) / ρ x t) (ρ x t))
    (hcont : partialT ρ x t + partialX (fun x' t' ↦ ρ x' t' * u x' t') x t = 0)
    (heul : partialT u x t + u x t * partialX u x t =
      -(1 / ρ x t) * partialX (fun x' t' ↦ p (ρ x' t')) x t) :
    partialT (riemannInvariant2 g ρ u) x t +
      charVelocity2 cs ρ u x t * partialX (riemannInvariant2 g ρ u) x t = 0 := by
  have h := riemann_signed_advection 1 hρ_pos hρx hρt hux hut hp hg hcont heul
  have hr2 : riemannInvariant2 g ρ u = fun x' t' ↦ u x' t' + 1 * g (ρ x' t') := by
    ext x' t'; simp
  have hv2 : charVelocity2 cs ρ u x t = u x t + 1 * cs (ρ x t) := by simp
  rw [hr2, hv2]
  linarith

/-- Sound speed $c_s(\rho) = \sqrt{A\gamma}\,\rho^{(\gamma - 1)/2}$ for a polytropic gas
$p(\rho) = A\rho^\gamma$. -/
@[expose]
noncomputable def polytropicSoundSpeed (A γ ρ : ℝ) : ℝ :=
  Real.sqrt (A * γ) * ρ ^ ((γ - 1) / 2)

@[simp]
theorem polytropicSoundSpeed_apply (A γ ρ : ℝ) :
    polytropicSoundSpeed A γ ρ = Real.sqrt (A * γ) * ρ ^ ((γ - 1) / 2) := rfl

/-- Riemann integral $g(\rho) = \frac{2}{\gamma - 1} c_s(\rho)$ for a polytropic gas. -/
@[expose]
noncomputable def polytropicRiemannIntegral (A γ ρ : ℝ) : ℝ :=
  (2 / (γ - 1)) * polytropicSoundSpeed A γ ρ

@[simp]
theorem polytropicRiemannIntegral_apply (A γ ρ : ℝ) :
    polytropicRiemannIntegral A γ ρ = (2 / (γ - 1)) * polytropicSoundSpeed A γ ρ := rfl

/-- Inverse of the polytropic Riemann integral on $(0, \infty)$:
$g^{-1}(s) = \left(\frac{s(\gamma - 1)}{2\sqrt{A\gamma}}\right)^{2/(\gamma - 1)}$. -/
@[expose]
noncomputable def polytropicDensityOfIntegral (A γ s : ℝ) : ℝ :=
  (s * (γ - 1) / (2 * Real.sqrt (A * γ))) ^ (2 / (γ - 1))

@[simp]
theorem polytropicDensityOfIntegral_apply (A γ s : ℝ) :
    polytropicDensityOfIntegral A γ s =
      (s * (γ - 1) / (2 * Real.sqrt (A * γ))) ^ (2 / (γ - 1)) := rfl

/-- For a polytropic gas $p(\rho) = A\rho^\gamma$ ($A > 0$, $\gamma > 1$), the derivative of the
pressure at $\rho > 0$ equals $c_s(\rho)^2$. -/
theorem hasDerivAt_polytropicPressure {A γ ρ : ℝ} (hA : 0 < A) (hγ : 1 < γ) (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ A * r ^ γ) (polytropicSoundSpeed A γ ρ ^ 2) ρ := by
  have hd : HasDerivAt (fun r ↦ A * r ^ γ) (A * (γ * ρ ^ (γ - 1))) ρ :=
    (Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).const_mul A
  have hsq : polytropicSoundSpeed A γ ρ ^ 2 = A * (γ * ρ ^ (γ - 1)) := by
    rw [polytropicSoundSpeed_apply, mul_pow, Real.sq_sqrt (by positivity)]
    rw [← Real.rpow_natCast (ρ ^ ((γ - 1) / 2)) 2, ← Real.rpow_mul hρ.le]
    have hexp : (γ - 1) / 2 * (2 : ℕ) = γ - 1 := by simp only [Nat.cast_ofNat]; ring
    rw [hexp]
    ring
  rwa [hsq]

/-- For a polytropic gas ($A > 0$, $\gamma > 1$), $g(\rho) = \frac{2}{\gamma - 1}c_s(\rho)$
satisfies $g'(\rho) = c_s(\rho) / \rho$ for all $\rho > 0$. -/
theorem hasDerivAt_polytropicRiemannIntegral {A γ ρ : ℝ} (hA : 0 < A) (hγ : 1 < γ) (hρ : 0 < ρ) :
    HasDerivAt (polytropicRiemannIntegral A γ) (polytropicSoundSpeed A γ ρ / ρ) ρ := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hd1 :
      HasDerivAt (fun r : ℝ ↦ r ^ ((γ - 1) / 2))
        (((γ - 1) / 2) * ρ ^ ((γ - 1) / 2 - 1)) ρ :=
    Real.hasDerivAt_rpow_const (Or.inl hρ.ne')
  have hd2 :
      HasDerivAt (polytropicRiemannIntegral A γ)
        (((2 / (γ - 1)) * Real.sqrt (A * γ)) * (((γ - 1) / 2) * ρ ^ ((γ - 1) / 2 - 1))) ρ := by
    have hfun :
        polytropicRiemannIntegral A γ =
          fun r ↦ ((2 / (γ - 1)) * Real.sqrt (A * γ)) * r ^ ((γ - 1) / 2) := by
      ext r
      simp only [polytropicRiemannIntegral_apply, polytropicSoundSpeed_apply]
      ring
    rw [hfun]
    exact hd1.const_mul _
  have hval :
      ((2 / (γ - 1)) * Real.sqrt (A * γ)) * (((γ - 1) / 2) * ρ ^ ((γ - 1) / 2 - 1)) =
        polytropicSoundSpeed A γ ρ / ρ := by
    rw [polytropicSoundSpeed_apply, Real.rpow_sub hρ, Real.rpow_one]
    field_simp [hγ1, hρ.ne']
  exact hd2.congr_deriv hval

/-- The polytropic sound speed $c_s(\rho)$ is strictly monotone on $(0, \infty)$ when $A > 0$
and $\gamma > 1$. -/
theorem strictMonoOn_polytropicSoundSpeed {A γ : ℝ} (hA : 0 < A) (hγ : 1 < γ) :
    StrictMonoOn (polytropicSoundSpeed A γ) (Set.Ioi 0) := by
  have hpos1 : 0 < Real.sqrt (A * γ) := Real.sqrt_pos.mpr (mul_pos hA (by linarith))
  have hpos2 : 0 < (γ - 1) / 2 := by linarith
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [polytropicSoundSpeed_apply]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁.le hlt hpos2) hpos1

/-- The polytropic Riemann integral $g(\rho) = \frac{2}{\gamma - 1} c_s(\rho)$ is strictly
monotone on $(0, \infty)$ when $A > 0$ and $\gamma > 1$. -/
theorem strictMonoOn_polytropicRiemannIntegral {A γ : ℝ} (hA : 0 < A) (hγ : 1 < γ) :
    StrictMonoOn (polytropicRiemannIntegral A γ) (Set.Ioi 0) := by
  have hpos : 0 < 2 / (γ - 1) := div_pos zero_lt_two (sub_pos.mpr hγ)
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [polytropicRiemannIntegral_apply]
  exact mul_lt_mul_of_pos_left (strictMonoOn_polytropicSoundSpeed hA hγ hr₁ hr₂ hlt) hpos

/-- Explicit left inversion of the polytropic Riemann integral on $(0, \infty)$ and recovery of
$\rho$ from the Riemann invariants $r_1, r_2$. -/
theorem polytropic_riemann_recovery {A γ : ℝ} (hA : 0 < A) (hγ : 1 < γ)
    (ρ u : ℝ → ℝ → ℝ) {x t : ℝ} (hρ : 0 < ρ x t) :
    polytropicDensityOfIntegral A γ ((1 / 2 : ℝ) *
      (riemannInvariant2 (polytropicRiemannIntegral A γ) ρ u x t -
        riemannInvariant1 (polytropicRiemannIntegral A γ) ρ u x t)) = ρ x t := by
  refine riemannInvariant_recover_density ?_ hρ
  intro r hr
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hs_ne : Real.sqrt (A * γ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hA (by linarith))).ne'
  simp only [polytropicDensityOfIntegral_apply, polytropicRiemannIntegral_apply,
    polytropicSoundSpeed_apply]
  have hbase :
      (2 / (γ - 1)) * (Real.sqrt (A * γ) * r ^ ((γ - 1) / 2)) * (γ - 1) /
        (2 * Real.sqrt (A * γ)) = r ^ ((γ - 1) / 2) := by
    field_simp [hγ1, hs_ne]
  rw [hbase, ← Real.rpow_mul hr.le]
  have hexp : (γ - 1) / 2 * (2 / (γ - 1)) = 1 := by field_simp [hγ1]
  rw [hexp, Real.rpow_one]

/-- The 1D self-gravitating Euler–Poisson system (`ce`, `Eeon`, `1dP`) with positive density. -/
@[expose]
def EulerPoisson1D (G ρ₀ : ℝ) (p : ℝ → ℝ) (ρ u Φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, 0 < ρ x t) ∧
    ContinuityEq1D ρ u ∧
    (∀ x t,
      partialT u x t + u x t * partialX u x t =
        -(1 / ρ x t) * partialX (fun x' t' ↦ p (ρ x' t')) x t - partialX Φ x t) ∧
    (∀ x t, partialX (partialX Φ) x t = 4 * Real.pi * G * (ρ x t - ρ₀))

/-- The uniform background $(\rho, u, \Phi) = (\rho_0, 0, 0)$ is a stationary solution of the
1D self-gravitating Euler–Poisson system for $\rho_0 > 0$. -/
theorem uniformEquilibrium_solves_eulerPoisson1D (G : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (p : ℝ → ℝ) :
    EulerPoisson1D G ρ₀ p (fun _ _ ↦ ρ₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ hρ₀, ?_, ?_, ?_⟩
  · intro x t; simp [partialT_apply, partialX_apply]
  · intro x t; simp [partialT_apply, partialX_apply]
  · intro x t; simp [partialX_apply]

/-- Linearized 1D self-gravitating Euler–Poisson system around background density $\rho_0$ with
sound speed $c_{s,0} = c_s(\rho_0)$. -/
@[expose]
def LinearizedEulerPoisson1D (G ρ₀ cs₀ : ℝ) (ρ₁ u₁ Φ₁ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, partialT ρ₁ x t + partialX u₁ x t = 0) ∧
    (∀ x t, partialT u₁ x t = -(cs₀ ^ 2) * partialX ρ₁ x t - partialX Φ₁ x t) ∧
    (∀ x t, partialX (partialX Φ₁) x t = 4 * Real.pi * G * ρ₀ * ρ₁ x t)

/-- Exact $O(\epsilon)$ linearization expansion of the 1D self-gravitating Euler–Poisson
equations around $\rho_0$ under the overdensity ansatz $\rho = \rho_0(1 + \epsilon\rho_1)$,
$u = \epsilon u_1$, $\Phi = \epsilon\Phi_1$. -/
theorem perturbationAnsatz1D_linearizes {G ρ₀ cs₀ ε : ℝ} {p : ℝ → ℝ} {ρ₁ u₁ Φ₁ : ℝ → ℝ → ℝ}
    {x t : ℝ}
    (hρx : DifferentiableAt ℝ (fun x' ↦ ρ₁ x' t) x)
    (hρt : DifferentiableAt ℝ (ρ₁ x) t)
    (hux : DifferentiableAt ℝ (fun x' ↦ u₁ x' t) x)
    (hp : DifferentiableAt ℝ p (ρ₀ * (1 + ε * ρ₁ x t))) :
    let ρ := fun x' t' ↦ ρ₀ * (1 + ε * ρ₁ x' t')
    let u := fun x' t' ↦ ε * u₁ x' t'
    let Φ := fun x' t' ↦ ε * Φ₁ x' t'
    (partialT ρ x t + partialX (fun x' t' ↦ ρ x' t' * u x' t') x t =
      (ε * ρ₀) * (partialT ρ₁ x t + partialX u₁ x t) +
        ε ^ 2 * ρ₀ * partialX (fun x' t' ↦ ρ₁ x' t' * u₁ x' t') x t) ∧
    (ρ x t * (partialT u x t + u x t * partialX u x t) +
        partialX (fun x' t' ↦ p (ρ x' t')) x t + ρ x t * partialX Φ x t =
      (ε * ρ₀) * (partialT u₁ x t + cs₀ ^ 2 * partialX ρ₁ x t + partialX Φ₁ x t) +
        (ε * ρ₀) * (deriv p (ρ x t) - cs₀ ^ 2) * partialX ρ₁ x t +
        ε ^ 2 * ρ₀ *
          (ρ₁ x t * partialT u₁ x t + (1 + ε * ρ₁ x t) * u₁ x t * partialX u₁ x t +
            ρ₁ x t * partialX Φ₁ x t)) ∧
    (partialX (partialX Φ) x t - 4 * Real.pi * G * (ρ x t - ρ₀) =
      ε * (partialX (partialX Φ₁) x t - 4 * Real.pi * G * ρ₀ * ρ₁ x t)) := by
  dsimp only
  have hdt_ρ : partialT (fun x' t' ↦ ρ₀ * (1 + ε * ρ₁ x' t')) x t =
      ε * ρ₀ * partialT ρ₁ x t := by
    simp only [partialT_apply]
    have h1 : (fun t' ↦ ρ₀ * (1 + ε * ρ₁ x t')) = fun t' ↦ ρ₀ + (ε * ρ₀) * ρ₁ x t' := by
      ext t'; ring
    rw [h1, deriv_const_add, deriv_const_mul _ hρt]
  have hdx_ρ : partialX (fun x' t' ↦ ρ₀ * (1 + ε * ρ₁ x' t')) x t =
      ε * ρ₀ * partialX ρ₁ x t := by
    simp only [partialX_apply]
    have h1 : (fun x' ↦ ρ₀ * (1 + ε * ρ₁ x' t)) = fun x' ↦ ρ₀ + (ε * ρ₀) * ρ₁ x' t := by
      ext x'; ring
    rw [h1, deriv_const_add, deriv_const_mul _ hρx]
  have hdx_ru : partialX (fun x' t' ↦ ρ₀ * (1 + ε * ρ₁ x' t') * (ε * u₁ x' t')) x t =
      ε * ρ₀ * partialX u₁ x t + ε ^ 2 * ρ₀ * partialX (fun x' t' ↦ ρ₁ x' t' * u₁ x' t') x t := by
    simp only [partialX_apply]
    have h1 : (fun x' ↦ ρ₀ * (1 + ε * ρ₁ x' t) * (ε * u₁ x' t)) =
        fun x' ↦ (ε * ρ₀) * u₁ x' t + (ε ^ 2 * ρ₀) * (ρ₁ x' t * u₁ x' t) := by
      ext x'; ring
    rw [h1]
    have ha : DifferentiableAt ℝ (fun x' ↦ (ε * ρ₀) * u₁ x' t) x := hux.const_mul _
    have hb : DifferentiableAt ℝ (fun x' ↦ (ε ^ 2 * ρ₀) * (ρ₁ x' t * u₁ x' t)) x :=
      (hρx.mul hux).const_mul _
    rw [deriv_fun_add ha hb, deriv_const_mul_field, deriv_const_mul_field]
  have hdt_u : partialT (fun x' t' ↦ ε * u₁ x' t') x t = ε * partialT u₁ x t := by
    simp only [partialT_apply, deriv_const_mul_field]
  have hdx_u : partialX (fun x' t' ↦ ε * u₁ x' t') x t = ε * partialX u₁ x t := by
    simp only [partialX_apply, deriv_const_mul_field]
  have hdx_p : partialX (fun x' t' ↦ p (ρ₀ * (1 + ε * ρ₁ x' t'))) x t =
      deriv p (ρ₀ * (1 + ε * ρ₁ x t)) * (ε * ρ₀ * partialX ρ₁ x t) := by
    simp only [partialX_apply]
    have hdiff : DifferentiableAt ℝ (fun x' ↦ ρ₀ * (1 + ε * ρ₁ x' t)) x :=
      ((hρx.const_mul ε).const_add 1).const_mul ρ₀
    have hc := (hp.hasDerivAt.comp x hdiff.hasDerivAt).deriv
    change deriv (fun x' ↦ p (ρ₀ * (1 + ε * ρ₁ x' t))) x = _ at hc
    rw [hc]
    simp only [partialX_apply] at hdx_ρ
    rw [hdx_ρ]
  have hdx_Φ : partialX (fun x' t' ↦ ε * Φ₁ x' t') x t = ε * partialX Φ₁ x t := by
    simp only [partialX_apply, deriv_const_mul_field]
  have hdx2_Φ : partialX (partialX (fun x' t' ↦ ε * Φ₁ x' t')) x t =
      ε * partialX (partialX Φ₁) x t := by
    have hfn : partialX (fun x' t' ↦ ε * Φ₁ x' t') = fun x' t' ↦ ε * partialX Φ₁ x' t' := by
      ext x' t'; simp only [partialX_apply, deriv_const_mul_field]
    rw [hfn]
    simp only [partialX_apply, deriv_const_mul_field]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdt_ρ, hdx_ru]; ring
  · rw [hdt_u, hdx_u, hdx_p, hdx_Φ]; ring
  · rw [hdx2_Φ]; ring

/-- The 1D Jeans wavenumber $k_J = \sqrt{4\pi G \rho_0} / c_{s,0}$. -/
@[expose]
noncomputable def jeansWavenumber1D (G ρ₀ cs₀ : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * G * ρ₀) / cs₀

@[simp]
theorem jeansWavenumber1D_apply (G ρ₀ cs₀ : ℝ) :
    jeansWavenumber1D G ρ₀ cs₀ = Real.sqrt (4 * Real.pi * G * ρ₀) / cs₀ := rfl

/-- Real-valued 1D plane wave $\rho_1(x, t) = \mathrm{Re}(A \exp(i(kx - \omega t)))$. -/
@[expose]
noncomputable def planeWave1D (A : ℂ) (k ω x t : ℝ) : ℝ :=
  (A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))).re

@[simp]
theorem planeWave1D_apply (A : ℂ) (k ω x t : ℝ) :
    planeWave1D A k ω x t =
      (A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))).re :=
  rfl

private lemma partialX_planeWave1D (A : ℂ) (k ω x t : ℝ) :
    partialX (planeWave1D A k ω) x t =
      (A * (Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))).re := by
  simp only [partialX_apply, planeWave1D_apply]
  have h1 : HasDerivAt (fun x' : ℝ ↦ (k * x' - ω * t : ℝ)) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).sub_const (ω * t)
  have h3 :
      HasDerivAt (fun x' : ℝ ↦ Complex.I * ((k * x' - ω * t : ℝ) : ℂ))
        (Complex.I * (k : ℂ)) x :=
    h1.ofReal_comp.const_mul Complex.I
  have h4 :
      HasDerivAt (fun x' : ℝ ↦ A * Complex.exp (Complex.I * ((k * x' - ω * t : ℝ) : ℂ)))
        (A * (Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) * (Complex.I * (k : ℂ)))) x :=
    h3.cexp.const_mul A
  have h5 :
      HasDerivAt (fun x' ↦ (A * Complex.exp (Complex.I * ((k * x' - ω * t : ℝ) : ℂ))).re)
        (A * (Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) * (Complex.I * (k : ℂ)))).re
        x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h4
  rw [h5.deriv]
  congr 1
  ring

/-- Second spatial derivative of a 1D plane wave: $\partial_x^2 \rho_1 = -k^2 \rho_1$. -/
theorem partialX_partialX_planeWave1D (A : ℂ) (k ω x t : ℝ) :
    partialX (partialX (planeWave1D A k ω)) x t = -(k ^ 2) * planeWave1D A k ω x t := by
  have hfun : partialX (planeWave1D A k ω) = planeWave1D (A * (Complex.I * (k : ℂ))) k ω := by
    ext x' t'; exact partialX_planeWave1D A k ω x' t'
  rw [hfun, partialX_planeWave1D, planeWave1D_apply]
  have hre : ((k : ℂ) ^ 2).re = k ^ 2 := by norm_cast
  have him : ((k : ℂ) ^ 2).im = 0 := by norm_cast
  have halg :
      A * (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ)) = (-((k : ℂ) ^ 2)) * A := by
    calc
      A * (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ))
        = A * (Complex.I * Complex.I) * ((k : ℂ) ^ 2) := by ring
      _ = A * (-1) * ((k : ℂ) ^ 2) := by rw [Complex.I_mul_I]
      _ = (-((k : ℂ) ^ 2)) * A := by ring
  calc
    (A * (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))).re
      = ((-((k : ℂ) ^ 2)) * (A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)))).re := by
          rw [halg]; ring_nf
    _ = -(k ^ 2) * (A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))).re := by
          simp [Complex.mul_re, hre, him]

private lemma partialT_planeWave1D (A : ℂ) (k ω x t : ℝ) :
    partialT (planeWave1D A k ω) x t =
      (A * (-Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))).re := by
  simp only [partialT_apply]
  have h1 : HasDerivAt (fun t' : ℝ ↦ (k * x - ω * t' : ℝ)) (-ω) t := by
    simpa using ((hasDerivAt_id t).const_mul ω).const_sub (k * x)
  have h3 :
      HasDerivAt (fun t' : ℝ ↦ Complex.I * ((k * x - ω * t' : ℝ) : ℂ))
        (Complex.I * ((-ω : ℝ) : ℂ)) t :=
    h1.ofReal_comp.const_mul Complex.I
  have h4 :
      HasDerivAt (fun t' : ℝ ↦ A * Complex.exp (Complex.I * ((k * x - ω * t' : ℝ) : ℂ)))
        (A * (Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) *
          (Complex.I * ((-ω : ℝ) : ℂ)))) t :=
    h3.cexp.const_mul A
  have h5 :
      HasDerivAt (fun t' ↦ (A * Complex.exp (Complex.I * ((k * x - ω * t' : ℝ) : ℂ))).re)
        (A * (Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) *
          (Complex.I * ((-ω : ℝ) : ℂ)))).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h4
  have h5' :
      HasDerivAt (planeWave1D A k ω x)
        (A * (Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) *
          (Complex.I * ((-ω : ℝ) : ℂ)))).re t := h5
  rw [h5'.deriv]
  congr 1
  push_cast
  ring

/-- Second temporal derivative of a 1D plane wave: $\partial_t^2 \rho_1 = -\omega^2 \rho_1$. -/
theorem partialT_partialT_planeWave1D (A : ℂ) (k ω x t : ℝ) :
    partialT (partialT (planeWave1D A k ω)) x t = -(ω ^ 2) * planeWave1D A k ω x t := by
  have hfun : partialT (planeWave1D A k ω) = planeWave1D (A * (-Complex.I * (ω : ℂ))) k ω := by
    ext x' t'; exact partialT_planeWave1D A k ω x' t'
  rw [hfun, partialT_planeWave1D, planeWave1D_apply]
  have hre : ((ω : ℂ) ^ 2).re = ω ^ 2 := by norm_cast
  have him : ((ω : ℂ) ^ 2).im = 0 := by norm_cast
  have halg :
      A * (-Complex.I * (ω : ℂ)) * (-Complex.I * (ω : ℂ)) = (-((ω : ℂ) ^ 2)) * A := by
    calc
      A * (-Complex.I * (ω : ℂ)) * (-Complex.I * (ω : ℂ))
        = A * (Complex.I * Complex.I) * ((ω : ℂ) ^ 2) := by ring
      _ = A * (-1) * ((ω : ℂ) ^ 2) := by rw [Complex.I_mul_I]
      _ = (-((ω : ℂ) ^ 2)) * A := by ring
  calc
    (A * (-Complex.I * (ω : ℂ)) * (-Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))).re
      = ((-((ω : ℂ) ^ 2)) * (A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)))).re := by
          rw [halg]; ring_nf
    _ = -(ω ^ 2) * (A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))).re := by
          simp [Complex.mul_re, hre, him]

/-- Any $C^2$ solution of the linearized 1D self-gravitating system satisfies the 1D
Klein–Gordon/Jeans wave equation
$\partial_t^2 \rho_1 - c_{s,0}^2 \partial_x^2 \rho_1 - 4\pi G \rho_0 \rho_1 = 0$. -/
theorem linearizedEulerPoisson1D_wave_eq {G ρ₀ cs₀ : ℝ} {ρ₁ u₁ Φ₁ : ℝ → ℝ → ℝ}
    (hlin : LinearizedEulerPoisson1D G ρ₀ cs₀ ρ₁ u₁ Φ₁)
    (hcomm : ∀ x t, partialT (partialX u₁) x t = partialX (partialT u₁) x t)
    (hux : ∀ x t, DifferentiableAt ℝ (fun x' ↦ partialX ρ₁ x' t) x)
    (hΦx : ∀ x t, DifferentiableAt ℝ (fun x' ↦ partialX Φ₁ x' t) x) :
    ∀ x t,
      partialT (partialT ρ₁) x t - cs₀ ^ 2 * partialX (partialX ρ₁) x t -
        4 * Real.pi * G * ρ₀ * ρ₁ x t = 0 := by
  obtain ⟨hcont, heul, hpois⟩ := hlin
  intro x t
  have h1 : partialT ρ₁ x = fun t' ↦ -partialX u₁ x t' := by
    ext t'; linarith [hcont x t']
  have h2 : partialT (partialT ρ₁) x t = -partialT (partialX u₁) x t := by
    simp only [partialT_apply, h1]; exact deriv.neg
  have h3 : partialT u₁ = fun x' t' ↦ -(cs₀ ^ 2) * partialX ρ₁ x' t' - partialX Φ₁ x' t' := by
    ext x' t'; exact heul x' t'
  have h4 :
      partialX (partialT u₁) x t =
        -(cs₀ ^ 2) * partialX (partialX ρ₁) x t - partialX (partialX Φ₁) x t := by
    simp only [partialX_apply, h3]
    change deriv (fun y ↦ -(cs₀ ^ 2) * partialX ρ₁ y t - partialX Φ₁ y t) x =
      -(cs₀ ^ 2) * deriv (fun x' ↦ partialX ρ₁ x' t) x - deriv (fun x' ↦ partialX Φ₁ x' t) x
    rw [deriv_fun_sub ((hux x t).const_mul _) (hΦx x t), deriv_const_mul _ (hux x t)]
  rw [h2, hcomm x t, h4, hpois x t]
  ring

/-- A nontrivial 1D plane wave solves the linearized self-gravitating wave PDE if and only if
$\omega^2 = c_{s,0}^2 (k^2 - k_J^2)$ with $k_J = \sqrt{4\pi G \rho_0} / c_{s,0}$. -/
theorem jeansDispersion1D_iff {G ρ₀ cs₀ k ω : ℝ} {A : ℂ}
    (hG : 0 ≤ G) (hρ₀ : 0 ≤ ρ₀) (hcs₀ : cs₀ ≠ 0)
    (hnontriv : ∃ x₀ t₀, planeWave1D A k ω x₀ t₀ ≠ 0) :
    (∀ x t,
      partialT (partialT (planeWave1D A k ω)) x t -
        cs₀ ^ 2 * partialX (partialX (planeWave1D A k ω)) x t -
        4 * Real.pi * G * ρ₀ * planeWave1D A k ω x t = 0) ↔
      ω ^ 2 = cs₀ ^ 2 * (k ^ 2 - jeansWavenumber1D G ρ₀ cs₀ ^ 2) := by
  have hkJ : cs₀ ^ 2 * jeansWavenumber1D G ρ₀ cs₀ ^ 2 = 4 * Real.pi * G * ρ₀ := by
    rw [jeansWavenumber1D_apply, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hcs₀]
  have hwave :
      ∀ x t,
        partialT (partialT (planeWave1D A k ω)) x t -
          cs₀ ^ 2 * partialX (partialX (planeWave1D A k ω)) x t -
          4 * Real.pi * G * ρ₀ * planeWave1D A k ω x t =
        (cs₀ ^ 2 * (k ^ 2 - jeansWavenumber1D G ρ₀ cs₀ ^ 2) - ω ^ 2) *
          planeWave1D A k ω x t := by
    intro x t
    rw [partialT_partialT_planeWave1D, partialX_partialX_planeWave1D]
    linear_combination planeWave1D A k ω x t * hkJ
  constructor
  · intro hpde
    obtain ⟨x₀, t₀, hne⟩ := hnontriv
    have h0 := hpde x₀ t₀
    rw [hwave x₀ t₀, mul_eq_zero] at h0
    rcases h0 with hdisp | hzero
    · linarith
    · exact False.elim (hne hzero)
  · intro hdisp x t
    rw [hwave x t, hdisp, sub_self, zero_mul]

end Papers.arxiv_2312_16577
