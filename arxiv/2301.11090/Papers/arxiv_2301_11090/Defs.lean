module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodoros Katsaounis, Ioanna Mousikou,
   Athanasios E. Tzavaras, "Self-similar axisymmetric flows with swirl", arXiv:2301.11090,
   https://arxiv.org/abs/2301.11090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.AxisymmetricEuler

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cylindrical Axisymmetric Navier–Stokes Equations and Self-Similar Formulation

Formalizes Section 2 ("Cylindrical Axisymmetric Navier-Stokes Equations") and the inviscid
stationary self-similar Euler ODE system `\eqref{theta-eq}`–`\eqref{p-eq}` of
Katsaounis–Mousikou–Tzavaras (`arXiv:2301.11090v1`).

## Main declarations

* `partialTime`, `axisymmetricViscousRadial`, `axisymmetricViscousAxial`,
  `IsAxisymmetricNavierStokesAt`, `isAxisymmetricNavierStokesAt_zero_stationary_iff`: the
  cylindrical axisymmetric Navier–Stokes system `\eqref{tNS1}`–`\eqref{tNS4}` and its equivalence
  with `TauCeti.PDE.IsAxisymmetricEulerMomentumAt` and
  `TauCeti.PDE.IsAxisymmetricDivergenceFreeAt` in the stationary inviscid limit $\nu = 0$.
* `scaledVelocity`, `scaledPressure`, `scaledVelocity_selfSimilarVel`,
  `scaledPressure_selfSimilarPressure`: parabolic scaling transformation
  $\vec{u}_\lambda(t,r,z) = \lambda \vec{u}(\lambda^2 t, \lambda r, \lambda z)$,
  $p_\lambda(t,r,z) = \lambda^2 p(\lambda^2 t, \lambda r, \lambda z)$.
* `similarityXi`, `selfSimilarVel`, `selfSimilarPressure`, `selfSimilarStream`,
  `radialProfileOfStream`, `axialProfileOfStream`: the stationary self-similar ansatz
  `\eqref{ansatz}` in $\xi = z/r$ and the stream-function relation
  $\theta(\xi) = W(\xi) - \xi U(\xi)$ with $U = -\theta'$ and $W = \theta - \xi \theta'$.
* `selfSimilarEnergyBracket`, `selfSimilarMomentumFlux`, `viscousRadialFlux`, `viscousAxialFlux`,
  `IsSelfSimilarNavierStokesODEAt`, `swirlIntegralKernel`, `IsReformulatedSelfSimilarNSAt`,
  `serrinCoord`, `serrinStream`: the coupled self-similar ODE system `\eqref{ssform}`, the
  boundary-value reformulation `\eqref{Th-V-eq}`, and the Goldshtik–Shtern / Serrin coordinate
  transformation.
* `IsSelfSimilarEulerODEAt`, `isSelfSimilarNavierStokesODEAt_zero_iff`: the inviscid
  stationary self-similar Euler ODE system `\eqref{theta-eq}`–`\eqref{p-eq}`.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 2
  (`\eqref{NS}`, `\eqref{tNS1}`–`\eqref{tNS4}`, `\eqref{ansatz}`, `\eqref{ssform}`,
  `\eqref{Th-V-eq}`, lines 56–121) and Section 3.1 (`\eqref{theta-eq}`–`\eqref{p-eq}`,
  lines 122–135).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. Cylindrical axisymmetric Navier–Stokes system (`\eqref{tNS1}`–`\eqref{tNS4}`) -/

/-- Time partial derivative $\partial_t f(t, r, z)$ of an axisymmetric time-dependent scalar field
$f : \mathbb{R} \to \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
def partialTime (f : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ f s q) t

theorem partialTime_def (f : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    partialTime f t q = deriv (fun s ↦ f s q) t := by rfl

@[simp]
theorem partialTime_stationary (g : ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    partialTime (fun _ ↦ g) t q = 0 := by
  simp [partialTime_def]

/-- Radial/azimuthal viscous diffusion operator
$\frac{1}{r} \partial_r (r \partial_r u) + \partial_z^2 u - \frac{u}{r^2}$ appearing in
`\eqref{tNS1}` and `\eqref{tNS2}` at $q = (r, z)$. -/
def axisymmetricViscousRadial (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialRho (fun p ↦ p.1 * partialRho u p) q / q.1 +
    partialZ (partialZ u) q - u q / q.1 ^ 2

theorem axisymmetricViscousRadial_def (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    axisymmetricViscousRadial u q =
      partialRho (fun p ↦ p.1 * partialRho u p) q / q.1 +
        partialZ (partialZ u) q - u q / q.1 ^ 2 := by rfl

/-- Axial viscous diffusion operator
$\frac{1}{r} \partial_r (r \partial_r w) + \partial_z^2 w$ appearing in `\eqref{tNS3}` at
$q = (r, z)$. -/
def axisymmetricViscousAxial (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialRho (fun p ↦ p.1 * partialRho w p) q / q.1 + partialZ (partialZ w) q

theorem axisymmetricViscousAxial_def (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    axisymmetricViscousAxial w q =
      partialRho (fun p ↦ p.1 * partialRho w p) q / q.1 + partialZ (partialZ w) q := by rfl

/-- The cylindrical axisymmetric Navier–Stokes system `\eqref{tNS1}`–`\eqref{tNS4}` with kinematic
viscosity $\nu$ for velocity components $(u, v, w)$ and pressure $p$ at time $t$ and meridional
point $q = (r, z)$:
$$\begin{aligned}
\partial_t u + u \partial_r u + w \partial_z u - \frac{v^2}{r}
  &= \nu \left[\frac{1}{r}\partial_r(r \partial_r u) + \partial_z^2 u - \frac{u}{r^2}\right]
     - \partial_r p, \\
\partial_t v + u \partial_r v + w \partial_z v + \frac{u v}{r}
  &= \nu \left[\frac{1}{r}\partial_r(r \partial_r v) + \partial_z^2 v - \frac{v}{r^2}\right], \\
\partial_t w + u \partial_r w + w \partial_z w
  &= \nu \left[\frac{1}{r}\partial_r(r \partial_r w) + \partial_z^2 w\right] - \partial_z p, \\
\frac{1}{r}\partial_r(r u) + \partial_z w &= 0.
\end{aligned}$$ -/
def IsAxisymmetricNavierStokesAt
    (ν : ℝ) (u v w p : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : Prop :=
  partialTime u t q + u t q * partialRho (u t) q + w t q * partialZ (u t) q -
      (v t q) ^ 2 / q.1 =
    ν * axisymmetricViscousRadial (u t) q - partialRho (p t) q ∧
  partialTime v t q + u t q * partialRho (v t) q + w t q * partialZ (v t) q +
      u t q * v t q / q.1 =
    ν * axisymmetricViscousRadial (v t) q ∧
  partialTime w t q + u t q * partialRho (w t) q + w t q * partialZ (w t) q =
    ν * axisymmetricViscousAxial (w t) q - partialZ (p t) q ∧
  partialRho (fun p' ↦ p'.1 * u t p') q / q.1 + partialZ (w t) q = 0

@[simp, grind =]
theorem isAxisymmetricNavierStokesAt_iff
    (ν : ℝ) (u v w p : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    IsAxisymmetricNavierStokesAt ν u v w p t q ↔
      partialTime u t q + u t q * partialRho (u t) q + w t q * partialZ (u t) q -
          (v t q) ^ 2 / q.1 =
        ν * axisymmetricViscousRadial (u t) q - partialRho (p t) q ∧
      partialTime v t q + u t q * partialRho (v t) q + w t q * partialZ (v t) q +
          u t q * v t q / q.1 =
        ν * axisymmetricViscousRadial (v t) q ∧
      partialTime w t q + u t q * partialRho (w t) q + w t q * partialZ (w t) q =
        ν * axisymmetricViscousAxial (w t) q - partialZ (p t) q ∧
      partialRho (fun p' ↦ p'.1 * u t p') q / q.1 + partialZ (w t) q = 0 := by rfl

/-- Product rule expansion $\frac{1}{r} \partial_r (r u) = \partial_r u + \frac{u}{r}$ for
$r \neq 0$ when $r \mapsto u(r, z)$ is differentiable at $r$. -/
theorem partialRho_mul_fst_div {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hr : q.1 ≠ 0)
    (hu : DifferentiableAt ℝ (fun r ↦ u (r, q.2)) q.1) :
    partialRho (fun p ↦ p.1 * u p) q / q.1 = partialRho u q + u q / q.1 := by
  rw [partialRho_def, partialRho_def]
  have hd : HasDerivAt (fun r ↦ r * u (r, q.2))
      (1 * u (q.1, q.2) + q.1 * deriv (fun r ↦ u (r, q.2)) q.1) q.1 :=
    (hasDerivAt_id q.1).mul hu.hasDerivAt
  rw [hd.deriv]
  have hq : (q.1, q.2) = q := Prod.mk.eta
  rw [hq]
  field_simp [hr]
  ring

/-- In the stationary inviscid case ($\nu = 0$), the cylindrical axisymmetric Navier–Stokes system
`\eqref{tNS1}`–`\eqref{tNS4}` at $q = (r, z)$ with $r \neq 0$ is equivalent to the canonical
axisymmetric Euler momentum and divergence-free predicates
`TauCeti.PDE.IsAxisymmetricEulerMomentumAt` and `TauCeti.PDE.IsAxisymmetricDivergenceFreeAt`. -/
theorem isAxisymmetricNavierStokesAt_zero_stationary_iff
    {u v w p : ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} (hr : q.1 ≠ 0)
    (hu : DifferentiableAt ℝ (fun r ↦ u (r, q.2)) q.1) :
    IsAxisymmetricNavierStokesAt 0 (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ w) (fun _ ↦ p) t q ↔
      IsAxisymmetricEulerMomentumAt u v w p q ∧ IsAxisymmetricDivergenceFreeAt u w q := by
  rw [isAxisymmetricNavierStokesAt_iff, isAxisymmetricEulerMomentumAt_iff,
    isAxisymmetricDivergenceFreeAt_iff]
  simp only [partialTime_stationary, zero_add, zero_mul, zero_sub,
    partialRho_mul_fst_div hr hu]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, h2, by linarith⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨by linarith, h2, by linarith, h4⟩

/-! ### 2. Parabolic scaling and the stationary self-similar ansatz (`\eqref{ansatz}`) -/

/-- Parabolically scaled axisymmetric velocity component
$u_\lambda(t, r, z) = \lambda u(\lambda^2 t, \lambda r, \lambda z)$ (Section 2.2, line 87). -/
def scaledVelocity (lam : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  lam * u (lam ^ 2 * t) (lam * q.1, lam * q.2)

theorem scaledVelocity_def (lam : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    scaledVelocity lam u t q = lam * u (lam ^ 2 * t) (lam * q.1, lam * q.2) := by rfl

@[simp, grind =]
theorem scaledVelocity_one (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    scaledVelocity 1 u t q = u t q := by
  simp [scaledVelocity_def]

/-- Parabolically scaled axisymmetric pressure field
$p_\lambda(t, r, z) = \lambda^2 p(\lambda^2 t, \lambda r, \lambda z)$ (Section 2.2, line 87). -/
def scaledPressure (lam : ℝ) (p : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  lam ^ 2 * p (lam ^ 2 * t) (lam * q.1, lam * q.2)

theorem scaledPressure_def (lam : ℝ) (p : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    scaledPressure lam p t q = lam ^ 2 * p (lam ^ 2 * t) (lam * q.1, lam * q.2) := by rfl

@[simp, grind =]
theorem scaledPressure_one (p : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    scaledPressure 1 p t q = p t q := by
  simp [scaledPressure_def]

/-- Self-similar coordinate $\xi = z / r$ for meridional coordinates $q = (r, z)$ (Section 2.2,
line 88). -/
def similarityXi (q : ℝ × ℝ) : ℝ := q.2 / q.1

@[simp, grind =]
theorem similarityXi_apply (q : ℝ × ℝ) : similarityXi q = q.2 / q.1 := by rfl

/-- Self-similar coordinate $\xi = z / r$ is invariant under spatial rescaling
$(r, z) \mapsto (\lambda r, \lambda z)$ for $\lambda \neq 0$. -/
theorem similarityXi_scale {lam : ℝ} (hlam : lam ≠ 0) (q : ℝ × ℝ) :
    similarityXi (lam * q.1, lam * q.2) = similarityXi q := by
  simp [similarityXi_apply, mul_div_mul_left _ _ hlam]

/-- Stationary self-similar velocity component ansatz $u(r, z) = \frac{1}{r} U(z/r)$
(`\eqref{ansatz}`, line 92). -/
def selfSimilarVel (U : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  U (similarityXi q) / q.1

@[simp, grind =]
theorem selfSimilarVel_apply (U : ℝ → ℝ) (q : ℝ × ℝ) :
    selfSimilarVel U q = U (q.2 / q.1) / q.1 := by rfl

/-- Stationary self-similar pressure ansatz $p(r, z) = \frac{1}{r^2} P(z/r)$
(`\eqref{ansatz}`, line 92). -/
def selfSimilarPressure (P : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  P (similarityXi q) / q.1 ^ 2

@[simp, grind =]
theorem selfSimilarPressure_apply (P : ℝ → ℝ) (q : ℝ × ℝ) :
    selfSimilarPressure P q = P (q.2 / q.1) / q.1 ^ 2 := by rfl

/-- The stationary self-similar velocity ansatz `\eqref{ansatz}` is fixed by the Navier–Stokes
scaling transformation $u_\lambda(t, r, z) = \lambda u(\lambda^2 t, \lambda r, \lambda z)$ for
$\lambda \neq 0$. -/
theorem scaledVelocity_selfSimilarVel {lam : ℝ} (hlam : lam ≠ 0) (U : ℝ → ℝ) (t : ℝ)
    (q : ℝ × ℝ) :
    scaledVelocity lam (fun _ ↦ selfSimilarVel U) t q = selfSimilarVel U q := by
  simp only [scaledVelocity_def, selfSimilarVel_apply]
  rw [mul_div_mul_left _ _ hlam, ← mul_div_assoc, mul_div_mul_left _ _ hlam]

/-- The stationary self-similar pressure ansatz `\eqref{ansatz}` is fixed by the Navier–Stokes
scaling transformation $p_\lambda(t, r, z) = \lambda^2 p(\lambda^2 t, \lambda r, \lambda z)$ for
$\lambda \neq 0$. -/
theorem scaledPressure_selfSimilarPressure {lam : ℝ} (hlam : lam ≠ 0) (P : ℝ → ℝ) (t : ℝ)
    (q : ℝ × ℝ) :
    scaledPressure lam (fun _ ↦ selfSimilarPressure P) t q = selfSimilarPressure P q := by
  simp only [scaledPressure_def, selfSimilarPressure_apply]
  rw [mul_div_mul_left _ _ hlam, mul_pow, ← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 2 hlam)]

/-- Self-similar stream function variable $\theta(\xi) = W(\xi) - \xi U(\xi)$ (Section 2.2,
line 95). -/
def selfSimilarStream (U W : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  W ξ - ξ * U ξ

@[simp, grind =]
theorem selfSimilarStream_apply (U W : ℝ → ℝ) (ξ : ℝ) :
    selfSimilarStream U W ξ = W ξ - ξ * U ξ := by rfl

/-- Radial self-similar velocity profile $U(\xi) = -\theta'(\xi)$ recovered from the stream
function $\theta$ (`\eqref{ssform}`d, lines 103, 106). -/
def radialProfileOfStream (θ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -deriv θ ξ

@[simp, grind =]
theorem radialProfileOfStream_apply (θ : ℝ → ℝ) (ξ : ℝ) :
    radialProfileOfStream θ ξ = -deriv θ ξ := by rfl

/-- Axial self-similar velocity profile $W(\xi) = \theta(\xi) - \xi \theta'(\xi)$ recovered from
the stream function $\theta$ (Section 2.2, line 106). -/
def axialProfileOfStream (θ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  θ ξ - ξ * deriv θ ξ

@[simp, grind =]
theorem axialProfileOfStream_apply (θ : ℝ → ℝ) (ξ : ℝ) :
    axialProfileOfStream θ ξ = θ ξ - ξ * deriv θ ξ := by rfl

/-- Compatibility identity $W(\xi) - \xi U(\xi) = \theta(\xi)$ for $U = -\theta'$ and
$W = \theta - \xi \theta'$. -/
theorem selfSimilarStream_radial_axial (θ : ℝ → ℝ) (ξ : ℝ) :
    selfSimilarStream (radialProfileOfStream θ) (axialProfileOfStream θ) ξ = θ ξ := by
  simp only [selfSimilarStream_apply, radialProfileOfStream_apply, axialProfileOfStream_apply]
  ring

/-- Derivative of $\theta(\xi) = W(\xi) - \xi U(\xi)$ yields $\theta'(\xi) = -U(\xi)$ whenever the
self-similar incompressibility relation $W'(\xi) - \xi U'(\xi) = 0$ holds. -/
theorem deriv_selfSimilarStream_eq_neg {U W : ℝ → ℝ} {ξ : ℝ}
    (hU : DifferentiableAt ℝ U ξ) (hW : DifferentiableAt ℝ W ξ)
    (hdiv : deriv W ξ - ξ * deriv U ξ = 0) :
    deriv (selfSimilarStream U W) ξ = -U ξ := by
  have hd : HasDerivAt (selfSimilarStream U W)
      (deriv W ξ - (1 * U ξ + ξ * deriv U ξ)) ξ :=
    hW.hasDerivAt.sub ((hasDerivAt_id ξ).mul hU.hasDerivAt)
  rw [hd.deriv]
  linarith

/-! ### 3. Self-similar Navier–Stokes ODE system (`\eqref{ssform}`, `\eqref{Th-V-eq}`) -/

/-- Self-similar energy/pressure combination
$\frac{\theta^2(\xi)}{2} + (1+\xi^2) P(\xi)$ inside the derivative of `\eqref{ssform}`a and
`\eqref{theta-eq}`. -/
def selfSimilarEnergyBracket (θ P : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (θ ξ) ^ 2 / 2 + (1 + ξ ^ 2) * P ξ

@[simp, grind =]
theorem selfSimilarEnergyBracket_apply (θ P : ℝ → ℝ) (ξ : ℝ) :
    selfSimilarEnergyBracket θ P ξ = (θ ξ) ^ 2 / 2 + (1 + ξ ^ 2) * P ξ := by rfl

/-- Self-similar axial momentum flux
$\theta^2(\xi) - \xi \left(\frac{\theta^2}{2}\right)'(\xi) + P(\xi)$ inside the derivative of
`\eqref{ssform}`c and `\eqref{p-eq}`. -/
def selfSimilarMomentumFlux (θ P : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (θ ξ) ^ 2 - ξ * deriv (fun s ↦ (θ s) ^ 2 / 2) ξ + P ξ

@[simp, grind =]
theorem selfSimilarMomentumFlux_apply (θ P : ℝ → ℝ) (ξ : ℝ) :
    selfSimilarMomentumFlux θ P ξ =
      (θ ξ) ^ 2 - ξ * deriv (fun s ↦ (θ s) ^ 2 / 2) ξ + P ξ := by rfl

/-- Pointwise evaluation of $\left(\frac{\theta^2}{2}\right)'(\xi) = \theta(\xi)\theta'(\xi)$ when
$\theta$ is differentiable at $\xi$. -/
theorem deriv_half_sq {θ : ℝ → ℝ} {ξ : ℝ} (hθ : DifferentiableAt ℝ θ ξ) :
    deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = θ ξ * deriv θ ξ := by
  have hpow : HasDerivAt (fun s ↦ (θ s) ^ 2) (2 * (θ ξ) ^ (2 - 1) * deriv θ ξ) ξ :=
    hθ.hasDerivAt.pow 2
  have hd : HasDerivAt (fun s ↦ (θ s) ^ 2 / 2) ((2 * (θ ξ) ^ (2 - 1) * deriv θ ξ) / 2) ξ :=
    hpow.div_const 2
  rw [hd.deriv]
  ring

/-- When $\theta$ is differentiable at $\xi$,
$\theta^2(\xi) - \xi \left(\frac{\theta^2}{2}\right)'(\xi) + P(\xi)
  = \theta^2(\xi) - \xi \theta(\xi) \theta'(\xi) + P(\xi)$. -/
theorem selfSimilarMomentumFlux_eq_of_differentiableAt {θ P : ℝ → ℝ} {ξ : ℝ}
    (hθ : DifferentiableAt ℝ θ ξ) :
    selfSimilarMomentumFlux θ P ξ = (θ ξ) ^ 2 - ξ * θ ξ * deriv θ ξ + P ξ := by
  rw [selfSimilarMomentumFlux_apply, deriv_half_sq hθ]
  ring

/-- Viscous flux $\xi \theta(\xi) - (1+\xi^2) \theta'(\xi)$ in `\eqref{ssform}`a. -/
def viscousRadialFlux (θ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ξ * θ ξ - (1 + ξ ^ 2) * deriv θ ξ

@[simp, grind =]
theorem viscousRadialFlux_apply (θ : ℝ → ℝ) (ξ : ℝ) :
    viscousRadialFlux θ ξ = ξ * θ ξ - (1 + ξ ^ 2) * deriv θ ξ := by rfl

/-- Viscous axial flux $\xi \theta(\xi) - \xi^2 \theta'(\xi) - \xi(1+\xi^2)\theta''(\xi)$ in
`\eqref{ssform}`c. -/
def viscousAxialFlux (θ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ξ * θ ξ - ξ ^ 2 * deriv θ ξ - ξ * (1 + ξ ^ 2) * deriv (deriv θ) ξ

@[simp, grind =]
theorem viscousAxialFlux_apply (θ : ℝ → ℝ) (ξ : ℝ) :
    viscousAxialFlux θ ξ =
      ξ * θ ξ - ξ ^ 2 * deriv θ ξ - ξ * (1 + ξ ^ 2) * deriv (deriv θ) ξ := by rfl

/-- The coupled self-similar Navier–Stokes ODE system `\eqref{ssform}` (Section 2.2,
lines 100–104):
$$\begin{aligned}
\left[\frac{\theta^2}{2} + (1+\xi^2)P\right]'
  &= \nu \left[\xi \theta - (1+\xi^2)\theta'\right]' - \xi V^2, \\
V' \theta &= \nu \left[3 \xi V' + (1+\xi^2) V''\right], \\
\left[\theta^2 - \xi \left(\frac{\theta^2}{2}\right)' + P\right]'
  &= \nu \left[\xi \theta - \xi^2 \theta' - \xi(1+\xi^2)\theta''\right]', \\
\theta' &= -U.
\end{aligned}$$ -/
def IsSelfSimilarNavierStokesODEAt (ν : ℝ) (θ V P U : ℝ → ℝ) (ξ : ℝ) : Prop :=
  deriv (selfSimilarEnergyBracket θ P) ξ =
    ν * deriv (viscousRadialFlux θ) ξ - ξ * (V ξ) ^ 2 ∧
  deriv V ξ * θ ξ =
    ν * (3 * ξ * deriv V ξ + (1 + ξ ^ 2) * deriv (deriv V) ξ) ∧
  deriv (selfSimilarMomentumFlux θ P) ξ =
    ν * deriv (viscousAxialFlux θ) ξ ∧
  deriv θ ξ = -U ξ

@[simp, grind =]
theorem isSelfSimilarNavierStokesODEAt_iff (ν : ℝ) (θ V P U : ℝ → ℝ) (ξ : ℝ) :
    IsSelfSimilarNavierStokesODEAt ν θ V P U ξ ↔
      deriv (selfSimilarEnergyBracket θ P) ξ =
        ν * deriv (viscousRadialFlux θ) ξ - ξ * (V ξ) ^ 2 ∧
      deriv V ξ * θ ξ =
        ν * (3 * ξ * deriv V ξ + (1 + ξ ^ 2) * deriv (deriv V) ξ) ∧
      deriv (selfSimilarMomentumFlux θ P) ξ =
        ν * deriv (viscousAxialFlux θ) ξ ∧
      deriv θ ξ = -U ξ := by rfl

/-- Nonlocal swirl integral term
$$G(\xi) = \xi \sqrt{1+\xi^2} \int_\xi^\infty
  \left[\frac{1}{\zeta^2 (1+\zeta^2)^{3/2}} \int_0^\zeta s V^2(s)\,ds\right] d\zeta$$
appearing in `\eqref{Th-V-eq}` (Section 2.2, line 118). -/
def swirlIntegralKernel (V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ξ * Real.sqrt (1 + ξ ^ 2) *
    ∫ ζ in Ioi ξ,
      (1 / (ζ ^ 2 * (Real.sqrt (1 + ζ ^ 2)) ^ 3)) * ∫ s in (0 : ℝ)..ζ, s * (V s) ^ 2

theorem swirlIntegralKernel_def (V : ℝ → ℝ) (ξ : ℝ) :
    swirlIntegralKernel V ξ =
      ξ * Real.sqrt (1 + ξ ^ 2) *
        ∫ ζ in Ioi ξ,
          (1 / (ζ ^ 2 * (Real.sqrt (1 + ζ ^ 2)) ^ 3)) * ∫ s in (0 : ℝ)..ζ, s * (V s) ^ 2 := by rfl

@[simp, grind =]
theorem swirlIntegralKernel_zero_swirl (ξ : ℝ) :
    swirlIntegralKernel (fun _ ↦ 0) ξ = 0 := by
  simp [swirlIntegralKernel_def]

/-- The reformulated boundary-value system `\eqref{Th-V-eq}` (Section 2.2, lines 111–113):
$$\begin{aligned}
\frac{\theta^2}{2} - \nu \left[(1+\xi^2)\theta' + \xi \theta\right]
  &= G(\xi) + E_0 (\xi \sqrt{1+\xi^2} - \xi^2), \\
\nu V'' + \frac{3\nu \xi - \theta}{1+\xi^2} V' &= 0.
\end{aligned}$$ -/
def IsReformulatedSelfSimilarNSAt (ν E₀ : ℝ) (θ V : ℝ → ℝ) (ξ : ℝ) : Prop :=
  (θ ξ) ^ 2 / 2 - ν * ((1 + ξ ^ 2) * deriv θ ξ + ξ * θ ξ) =
    swirlIntegralKernel V ξ + E₀ * (ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2) ∧
  ν * deriv (deriv V) ξ + ((3 * ν * ξ - θ ξ) / (1 + ξ ^ 2)) * deriv V ξ = 0

@[simp, grind =]
theorem isReformulatedSelfSimilarNSAt_iff (ν E₀ : ℝ) (θ V : ℝ → ℝ) (ξ : ℝ) :
    IsReformulatedSelfSimilarNSAt ν E₀ θ V ξ ↔
      (θ ξ) ^ 2 / 2 - ν * ((1 + ξ ^ 2) * deriv θ ξ + ξ * θ ξ) =
        swirlIntegralKernel V ξ + E₀ * (ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2) ∧
      ν * deriv (deriv V) ξ + ((3 * ν * ξ - θ ξ) / (1 + ξ ^ 2)) * deriv V ξ = 0 := by rfl

/-- Equivalence between the swirl equation `\eqref{Th-V-eq}`b and the swirl ODE `\eqref{ssform}`b
for every $\xi \in \mathbb{R}$. -/
theorem reformulated_swirl_eq_iff_ssform_swirl (ν : ℝ) (θ V : ℝ → ℝ) (ξ : ℝ) :
    ν * deriv (deriv V) ξ + ((3 * ν * ξ - θ ξ) / (1 + ξ ^ 2)) * deriv V ξ = 0 ↔
      deriv V ξ * θ ξ = ν * (3 * ξ * deriv V ξ + (1 + ξ ^ 2) * deriv (deriv V) ξ) := by
  have hpos : (1 + ξ ^ 2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hmul := congrArg (fun y ↦ (1 + ξ ^ 2) * y) h
    simp only [mul_zero] at hmul
    have hsimp : (1 + ξ ^ 2) * (ν * deriv (deriv V) ξ +
        ((3 * ν * ξ - θ ξ) / (1 + ξ ^ 2)) * deriv V ξ) =
        ν * (3 * ξ * deriv V ξ + (1 + ξ ^ 2) * deriv (deriv V) ξ) - deriv V ξ * θ ξ := by
      field_simp [hpos]
      ring
    linarith
  · intro h
    have hsimp : ν * deriv (deriv V) ξ + ((3 * ν * ξ - θ ξ) / (1 + ξ ^ 2)) * deriv V ξ =
        (ν * (3 * ξ * deriv V ξ + (1 + ξ ^ 2) * deriv (deriv V) ξ) - deriv V ξ * θ ξ) /
          (1 + ξ ^ 2) := by
      field_simp [hpos]
      ring
    rw [hsimp, h, sub_self, zero_div]

/-- Goldshtik–Shtern / Serrin bounded similarity coordinate
$x(\xi) = \frac{\xi}{\sqrt{1+\xi^2}} \in (-1, 1)$ (Section 2.2, line 120). -/
def serrinCoord (ξ : ℝ) : ℝ :=
  ξ / Real.sqrt (1 + ξ ^ 2)

@[simp, grind =]
theorem serrinCoord_apply (ξ : ℝ) : serrinCoord ξ = ξ / Real.sqrt (1 + ξ ^ 2) := by rfl

/-- Rescaled stream function $\bar{\Theta}(x(\xi)) = -\sqrt{1+\xi^2}\,\theta(\xi)$ under the
Goldshtik–Shtern / Serrin change of variables (Section 2.2, line 120). -/
def serrinStream (θ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -Real.sqrt (1 + ξ ^ 2) * θ ξ

@[simp, grind =]
theorem serrinStream_apply (θ : ℝ → ℝ) (ξ : ℝ) :
    serrinStream θ ξ = -Real.sqrt (1 + ξ ^ 2) * θ ξ := by rfl

/-- The Goldshtik–Shtern / Serrin coordinate $x(\xi) = \frac{\xi}{\sqrt{1+\xi^2}}$ satisfies
$1 - x(\xi)^2 = \frac{1}{1+\xi^2} > 0$, mapping $\mathbb{R}$ into $(-1, 1)$. -/
theorem one_sub_serrinCoord_sq (ξ : ℝ) :
    1 - (serrinCoord ξ) ^ 2 = 1 / (1 + ξ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  rw [serrinCoord_apply, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-! ### 4. Inviscid stationary self-similar Euler ODE system (`\eqref{theta-eq}`–`\eqref{p-eq}`) -/

/-- The inviscid ($\nu = 0$) stationary self-similar Euler ODE system
`\eqref{theta-eq}`–`\eqref{p-eq}` (Section 3.1, lines 128–134):
$$\begin{aligned}
\left[\frac{\theta^2}{2} + (1+\xi^2)P\right]' &= -\xi V^2, \\
V' \theta &= 0, \\
\left[\theta^2 - \xi \left(\frac{\theta^2}{2}\right)' + P\right]' &= 0.
\end{aligned}$$ -/
def IsSelfSimilarEulerODEAt (θ V P : ℝ → ℝ) (ξ : ℝ) : Prop :=
  deriv (selfSimilarEnergyBracket θ P) ξ = -ξ * (V ξ) ^ 2 ∧
  deriv V ξ * θ ξ = 0 ∧
  deriv (selfSimilarMomentumFlux θ P) ξ = 0

@[simp, grind =]
theorem isSelfSimilarEulerODEAt_iff (θ V P : ℝ → ℝ) (ξ : ℝ) :
    IsSelfSimilarEulerODEAt θ V P ξ ↔
      deriv (selfSimilarEnergyBracket θ P) ξ = -ξ * (V ξ) ^ 2 ∧
      deriv V ξ * θ ξ = 0 ∧
      deriv (selfSimilarMomentumFlux θ P) ξ = 0 := by rfl

/-- Setting $\nu = 0$ and $U = -\theta'$ in the self-similar Navier–Stokes ODE system
`\eqref{ssform}` yields the self-similar Euler ODE system `\eqref{theta-eq}`–`\eqref{p-eq}`
(Section 3.1, line 125). -/
theorem isSelfSimilarNavierStokesODEAt_zero_iff (θ V P : ℝ → ℝ) (ξ : ℝ) :
    IsSelfSimilarNavierStokesODEAt 0 θ V P (radialProfileOfStream θ) ξ ↔
      IsSelfSimilarEulerODEAt θ V P ξ := by
  simp [isSelfSimilarNavierStokesODEAt_iff, isSelfSimilarEulerODEAt_iff]

end Papers.arxiv_2301_11090
end
