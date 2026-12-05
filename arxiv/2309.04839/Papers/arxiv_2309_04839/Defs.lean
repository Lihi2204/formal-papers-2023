module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Safe Control of
   Euler-Lagrange Systems with Limited Model Information", arXiv:2309.04839 (v1),
   https://arxiv.org/abs/2309.04839. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ControlBarrier
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euler-Lagrange Systems, Limited-Information Bounds, and Proxy-Tracking Decompositions

Core definitions, standing model assumptions, structural matrix bounds, and subsystem decomposition
equivalences for Euler-Lagrange (EL) systems with external disturbances and velocity measurement
uncertainties (`arXiv:2309.04839v1`, Sections II-B, II-C, III-A, and IV):

1. **Euler-Lagrange dynamics (`EulerLagrangeDynamics`, `elAcceleration`,
   `IsEulerLagrangeTrajectory`)**: second-order mechanical systems
   $\dot{q} = \omega$, $\dot{\omega} = M(q)^{-1}(\tau - C(q, \omega)\omega - G(q) + \tau_d)$ on
   `EuclideanSpace ℝ (Fin n)` with matrix fields valued in `Matrix (Fin n) (Fin n) ℝ` acting via
   `Matrix.toEuclideanCLM`.
2. **Disturbance, measurement-noise, inertia, and Coriolis/gravity bounds (`velocityUncertainty`,
   `IsBoundedDisturbance`, `IsBoundedVelocityNoise`, `IsUniformlyPosDefInertia`,
   `IsBoundedCoriolisGravity`)**: uniform norm bounds on $\tau_d$, $\xi = \omega - \hat{\omega}$,
   and $\dot{\xi}$, uniform Rayleigh-quotient bounds on $M(q)$ with induced $2$-norm and quadratic
   lower bounds on $M(q)^{-1}$, and linear/constant bounds on $C(q, \omega)$ and $G(q)$.
3. **Joint-space and task-space proxy/virtual-tracking decompositions (`virtualTrackingError`,
   `IsJointProxyTrajectory`, `IsVirtualTrackingTrajectory`, `IsTaskProxyTrajectory`,
   `IsSafeTrajectory`, `IsUniformlyUltimatelyBounded`)**: equivalence between the full EL equations
   augmented by the virtual velocity integrator and the coupled proxy and virtual tracking
   subsystems in both joint space and task space.

## Main declarations

* `Papers.arxiv_2309_04839.EulerLagrangeDynamics`
* `Papers.arxiv_2309_04839.velocityUncertainty`
* `Papers.arxiv_2309_04839.IsBoundedDisturbance`
* `Papers.arxiv_2309_04839.IsBoundedVelocityNoise`
* `Papers.arxiv_2309_04839.IsUniformlyPosDefInertia`
* `Papers.arxiv_2309_04839.IsBoundedCoriolisGravity`
* `Papers.arxiv_2309_04839.elAcceleration`
* `Papers.arxiv_2309_04839.IsEulerLagrangeTrajectory`
* `Papers.arxiv_2309_04839.virtualTrackingError`
* `Papers.arxiv_2309_04839.IsJointProxyTrajectory`
* `Papers.arxiv_2309_04839.IsVirtualTrackingTrajectory`
* `Papers.arxiv_2309_04839.IsTaskProxyTrajectory`
* `Papers.arxiv_2309_04839.IsSafeTrajectory`
* `Papers.arxiv_2309_04839.IsUniformlyUltimatelyBounded`

## Source correspondence

* `main.tex` (`arXiv:2309.04839v1`):
  - Equations (1a)–(1b) (lines 233–244):
    `EulerLagrangeDynamics`, `velocityUncertainty`, `elAcceleration`, `IsEulerLagrangeTrajectory`.
  - Assumption 1 (lines 246–248): `IsBoundedDisturbance`.
  - Assumption 2 (lines 251–253): `IsBoundedVelocityNoise`.
  - Property 1, eq. (2) (lines 258–264, 432, 436):
    `IsUniformlyPosDefInertia` and inverse Rayleigh/operator-norm lemmas.
  - Property 2, eq. (3) (lines 268–275, 430):
    `IsBoundedCoriolisGravity` and quadratic Coriolis bounds.
  - Problems 1–2, eqs. (4)–(6) (lines 287–308): `IsSafeTrajectory`, `IsUniformlyUltimatelyBounded`.
  - Equations (7a)–(7b) and (9) (lines 328–345): `virtualTrackingError`,
    `IsJointProxyTrajectory`, `IsVirtualTrackingTrajectory`,
    `isEulerLagrangeTrajectory_iff_jointProxy_and_virtualTracking`.
  - Equations (20), (21a)–(21b), (22a)–(22b), and (23) (lines 583–605): `IsTaskProxyTrajectory`,
    `isTaskProxyTrajectory_and_virtualTracking_of_eulerLagrange`.

## Formalization notes

In Property 1 (eq. (2), line 261), the variable $q$ is written as
both the configuration argument of $M(q)$ and the quadratic-form test vector
($\lambda_1 \lVert q \rVert^2 \le q^\top M(q) q \le \lambda_2 \lVert q \rVert^2$). Following
standard Euler-Lagrange inertia conventions (Dixon, 2007) and the proof steps on
lines 432 and 436, `IsUniformlyPosDefInertia` quantifies the Rayleigh bounds over an independent
vector $v \in \mathbb{R}^n$ for each configuration $q \in \mathbb{R}^n$. See
`README.md#formalization-notes` and
`ErrataCounterexamples.lean` for a counterexample showing that the diagonal-$q$ bound alone does
not imply the inverse bounds on lines 432 and 436 when $n \ge 2$.
-/

public section

open Filter Matrix Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2309_04839

/-! ### Euler-Lagrange Dynamical Matrices and Velocity Measurement Uncertainty -/

/-- Mechanical model matrices `(M, C, G)` of an `n`-degree-of-freedom Euler-Lagrange system on
`EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure EulerLagrangeDynamics (n : ℕ) where
  /-- Symmetric positive-definite inertia matrix `M(q)`. -/
  inertia : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ
  /-- Coriolis and centripetal matrix `C(q, ω)`. -/
  coriolis : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ
  /-- Gravitational torque vector `G(q)`. -/
  gravity : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)

/-- Velocity measurement uncertainty `ξ = ω - ω̂` between true generalized velocity `ω` and
measured generalized velocity `ω̂`. -/
def velocityUncertainty {n : ℕ} (ω ωHat : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ω - ωHat

theorem velocityUncertainty_def {n : ℕ} (ω ωHat : EuclideanSpace ℝ (Fin n)) :
    velocityUncertainty ω ωHat = ω - ωHat := by rfl

@[simp, grind =]
theorem velocityUncertainty_apply {n : ℕ} (ω ωHat : EuclideanSpace ℝ (Fin n)) :
    velocityUncertainty ω ωHat = ω - ωHat := by rfl

/-- Reconstruction identity `ω = ω̂ + ξ` from measured velocity and measurement uncertainty. -/
theorem add_velocityUncertainty {n : ℕ} (ω ωHat : EuclideanSpace ℝ (Fin n)) :
    ωHat + velocityUncertainty ω ωHat = ω :=
  add_sub_cancel ωHat ω

/-! ### Standing Disturbance, Measurement-Noise, Inertia, and Coriolis/Gravity Bounds -/

/-- Bounded external torque disturbance condition `0 < D₀` and `‖τd t‖ ≤ D₀` for all `t ≥ 0`. -/
def IsBoundedDisturbance {n : ℕ} (τd : ℝ → EuclideanSpace ℝ (Fin n)) (D₀ : ℝ) : Prop :=
  0 < D₀ ∧ ∀ t, 0 ≤ t → ‖τd t‖ ≤ D₀

theorem isBoundedDisturbance_def {n : ℕ} (τd : ℝ → EuclideanSpace ℝ (Fin n)) (D₀ : ℝ) :
    IsBoundedDisturbance τd D₀ = (0 < D₀ ∧ ∀ t, 0 ≤ t → ‖τd t‖ ≤ D₀) := by rfl

@[simp, grind =]
theorem isBoundedDisturbance_iff {n : ℕ} {τd : ℝ → EuclideanSpace ℝ (Fin n)} {D₀ : ℝ} :
    IsBoundedDisturbance τd D₀ ↔ 0 < D₀ ∧ ∀ t, 0 ≤ t → ‖τd t‖ ≤ D₀ := by rfl

/-- Bounded velocity measurement uncertainty `ξ` with right-derivative `ξDot` on `[0, ∞)` satisfying
`‖ξ t‖ ≤ D₁` and `‖ξDot t‖ ≤ D₂` for positive constants `D₁, D₂ > 0`. -/
def IsBoundedVelocityNoise {n : ℕ} (ξ ξDot : ℝ → EuclideanSpace ℝ (Fin n)) (D₁ D₂ : ℝ) : Prop :=
  0 < D₁ ∧ 0 < D₂ ∧ ∀ t, 0 ≤ t →
    HasDerivWithinAt ξ (ξDot t) (Ici 0) t ∧ ‖ξ t‖ ≤ D₁ ∧ ‖ξDot t‖ ≤ D₂

theorem isBoundedVelocityNoise_def {n : ℕ} (ξ ξDot : ℝ → EuclideanSpace ℝ (Fin n)) (D₁ D₂ : ℝ) :
    IsBoundedVelocityNoise ξ ξDot D₁ D₂ = (0 < D₁ ∧ 0 < D₂ ∧ ∀ t, 0 ≤ t →
      HasDerivWithinAt ξ (ξDot t) (Ici 0) t ∧ ‖ξ t‖ ≤ D₁ ∧ ‖ξDot t‖ ≤ D₂) := by rfl

@[simp, grind =]
theorem isBoundedVelocityNoise_iff {n : ℕ} {ξ ξDot : ℝ → EuclideanSpace ℝ (Fin n)} {D₁ D₂ : ℝ} :
    IsBoundedVelocityNoise ξ ξDot D₁ D₂ ↔ 0 < D₁ ∧ 0 < D₂ ∧ ∀ t, 0 ≤ t →
      HasDerivWithinAt ξ (ξDot t) (Ici 0) t ∧ ‖ξ t‖ ≤ D₁ ∧ ‖ξDot t‖ ≤ D₂ := by rfl

/-- Uniform positive-definiteness and Rayleigh-quotient bounds on the inertia matrix `M(q)`:
`M(q)` is symmetric and positive definite and satisfies
`lam₁ ‖v‖² ≤ ⟪v, M(q) v⟫ ≤ lam₂ ‖v‖²` for all `q, v ∈ ℝⁿ` with `0 < lam₁, lam₂`. -/
def IsUniformlyPosDefInertia {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam₁ lam₂ : ℝ) : Prop :=
  0 < lam₁ ∧ 0 < lam₂ ∧ ∀ q, (M q).IsSymm ∧ (M q).PosDef ∧
    ∀ v : EuclideanSpace ℝ (Fin n),
      lam₁ * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanCLM (𝕜 := ℝ) (M q) v⟫ ∧
        ⟪v, toEuclideanCLM (𝕜 := ℝ) (M q) v⟫ ≤ lam₂ * ‖v‖ ^ 2

theorem isUniformlyPosDefInertia_def {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam₁ lam₂ : ℝ) :
    IsUniformlyPosDefInertia M lam₁ lam₂ =
      (0 < lam₁ ∧ 0 < lam₂ ∧ ∀ q, (M q).IsSymm ∧ (M q).PosDef ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          lam₁ * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanCLM (𝕜 := ℝ) (M q) v⟫ ∧
            ⟪v, toEuclideanCLM (𝕜 := ℝ) (M q) v⟫ ≤ lam₂ * ‖v‖ ^ 2) := by rfl

@[simp, grind =]
theorem isUniformlyPosDefInertia_iff {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam₁ lam₂ : ℝ} :
    IsUniformlyPosDefInertia M lam₁ lam₂ ↔
      0 < lam₁ ∧ 0 < lam₂ ∧ ∀ q, (M q).IsSymm ∧ (M q).PosDef ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          lam₁ * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanCLM (𝕜 := ℝ) (M q) v⟫ ∧
            ⟪v, toEuclideanCLM (𝕜 := ℝ) (M q) v⟫ ≤ lam₂ * ‖v‖ ^ 2 := by rfl

/-- Uniform induced-`2`-norm linear growth bound on the Coriolis matrix `‖C(q, ω)‖ ≤ ζc ‖ω‖` and
uniform norm bound on gravity `‖G(q)‖ ≤ ζg` with `0 < ζc, ζg`. -/
def IsBoundedCoriolisGravity {n : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζc ζg : ℝ) : Prop :=
  0 < ζc ∧ 0 < ζg ∧
    (∀ q ω, ‖toEuclideanCLM (𝕜 := ℝ) (C q ω)‖ ≤ ζc * ‖ω‖) ∧
    (∀ q, ‖G q‖ ≤ ζg)

theorem isBoundedCoriolisGravity_def {n : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ζc ζg : ℝ) :
    IsBoundedCoriolisGravity C G ζc ζg =
      (0 < ζc ∧ 0 < ζg ∧
        (∀ q ω, ‖toEuclideanCLM (𝕜 := ℝ) (C q ω)‖ ≤ ζc * ‖ω‖) ∧
        (∀ q, ‖G q‖ ≤ ζg)) := by rfl

@[simp, grind =]
theorem isBoundedCoriolisGravity_iff {n : ℕ}
    {C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ζc ζg : ℝ} :
    IsBoundedCoriolisGravity C G ζc ζg ↔
      0 < ζc ∧ 0 < ζg ∧
        (∀ q ω, ‖toEuclideanCLM (𝕜 := ℝ) (C q ω)‖ ≤ ζc * ‖ω‖) ∧
        (∀ q, ‖G q‖ ≤ ζg) := by rfl

/-! ### Inverse Inertia Operator Bounds and Coriolis Quadratic Estimates -/

private lemma norm_le_of_symm_quadratic_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c)
    (hsym : ∀ u v : E, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hquad : ∀ z : E, |⟪z, T z⟫| ≤ c * ‖z‖ ^ 2) (x : E) :
    ‖T x‖ ≤ c * ‖x‖ := by
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    positivity
  · have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    have hx_ne : x ≠ 0 := fun hx0 ↦ hTx (by simp [hx0])
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let u : E := (‖x‖ / ‖T x‖) • T x
    have hu_norm : ‖u‖ = ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx_pos.le hTx_pos.le),
        div_mul_cancel₀ _ hTx_pos.ne']
    have hpol : 4 * ⟪u, T x⟫ = ⟪u + x, T (u + x)⟫ - ⟪u - x, T (u - x)⟫ := by
      have h1 : ⟪u + x, T (u + x)⟫ = ⟪u, T u⟫ + ⟪u, T x⟫ + ⟪x, T u⟫ + ⟪x, T x⟫ := by
        simp only [map_add, inner_add_left, inner_add_right]
        ring
      have h2 : ⟪u - x, T (u - x)⟫ = ⟪u, T u⟫ - ⟪u, T x⟫ - ⟪x, T u⟫ + ⟪x, T x⟫ := by
        simp only [map_sub, inner_sub_left, inner_sub_right]
        ring
      have hux : ⟪x, T u⟫ = ⟪u, T x⟫ := by rw [hsym x u, real_inner_comm]
      linarith
    have hsum_sq : ‖u + x‖ ^ 2 + ‖u - x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ u x
      rw [hu_norm] at hp
      linarith
    have hbound4 : 4 * ⟪u, T x⟫ ≤ 4 * c * ‖x‖ ^ 2 := by
      have hplus := (le_abs_self _).trans (hquad (u + x))
      have hminus := (neg_le_abs _).trans (hquad (u - x))
      nlinarith
    have hinner_u : ⟪u, T x⟫ = ‖x‖ * ‖T x‖ := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    nlinarith

namespace IsUniformlyPosDefInertia

variable {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam₁ lam₂ : ℝ}

/-- Lower Rayleigh constant `lam₁` is strictly positive. -/
theorem lam₁_pos (hM : IsUniformlyPosDefInertia M lam₁ lam₂) : 0 < lam₁ := hM.1

/-- Upper Rayleigh constant `lam₂` is strictly positive. -/
theorem lam₂_pos (hM : IsUniformlyPosDefInertia M lam₁ lam₂) : 0 < lam₂ := hM.2.1

/-- Symmetry of `M(q)` at every configuration `q`. -/
theorem isSymm (hM : IsUniformlyPosDefInertia M lam₁ lam₂) (q : EuclideanSpace ℝ (Fin n)) :
    (M q).IsSymm := (hM.2.2 q).1

/-- Positive-definiteness of `M(q)` at every configuration `q`. -/
theorem posDef (hM : IsUniformlyPosDefInertia M lam₁ lam₂) (q : EuclideanSpace ℝ (Fin n)) :
    (M q).PosDef := (hM.2.2 q).2.1

/-- Determinant of `M(q)` is strictly positive at every configuration `q`. -/
theorem det_pos (hM : IsUniformlyPosDefInertia M lam₁ lam₂) (q : EuclideanSpace ℝ (Fin n)) :
    0 < (M q).det := (hM.posDef q).det_pos

/-- Determinant of `M(q)` is nonzero at every configuration `q`. -/
theorem det_ne_zero (hM : IsUniformlyPosDefInertia M lam₁ lam₂) (q : EuclideanSpace ℝ (Fin n)) :
    (M q).det ≠ 0 := (hM.det_pos q).ne'

/-- In positive dimension `n > 0`, `lam₁ ≤ lam₂`. -/
theorem lam₁_le_lam₂ [NeZero n] (hM : IsUniformlyPosDefInertia M lam₁ lam₂) : lam₁ ≤ lam₂ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hq := (hM.2.2 0).2.2 e₀
  rw [he₀, one_pow, mul_one, mul_one] at hq
  exact hq.1.trans hq.2

/-- Left inverse action of `(M q)⁻¹` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanCLM_inv_apply (hM : IsUniformlyPosDefInertia M lam₁ lam₂)
    (q v : EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ (toEuclideanCLM (𝕜 := ℝ) (M q) v) = v := by
  have hunit : IsUnit (M q).det := isUnit_iff_ne_zero.mpr (hM.det_ne_zero q)
  have hmul : (M q)⁻¹ * M q = 1 := Matrix.nonsing_inv_mul (M q) hunit
  calc toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ (toEuclideanCLM (𝕜 := ℝ) (M q) v)
      = toEuclideanCLM (𝕜 := ℝ) ((M q)⁻¹ * M q) v := by simp [map_mul]
    _ = v := by simp [hmul]

/-- Right inverse action of `(M q)⁻¹` on `EuclideanSpace ℝ (Fin n)`. -/
theorem apply_toEuclideanCLM_inv (hM : IsUniformlyPosDefInertia M lam₁ lam₂)
    (q v : EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLM (𝕜 := ℝ) (M q) (toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ v) = v :=
  toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (hM.det_ne_zero q) v

/-- Self-adjointness of `toEuclideanCLM (M q)` with respect to the Euclidean inner product. -/
theorem inner_symm (hM : IsUniformlyPosDefInertia M lam₁ lam₂)
    (q u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, toEuclideanCLM (𝕜 := ℝ) (M q) v⟫ = ⟪toEuclideanCLM (𝕜 := ℝ) (M q) u, v⟫ := by
  have hadj := Matrix.adjoint_toEuclideanCLM (𝕜 := ℝ) (M q)
  have hH : (M q)ᴴ = M q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hM.isSymm q).eq
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, hH]

/-- Self-adjointness of `toEuclideanCLM (M q)⁻¹` with respect to the Euclidean inner product. -/
theorem inner_inv_symm (hM : IsUniformlyPosDefInertia M lam₁ lam₂)
    (q u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ v⟫ = ⟪toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ u, v⟫ := by
  set x := toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ u
  set y := toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ v
  calc ⟪u, y⟫ = ⟪toEuclideanCLM (𝕜 := ℝ) (M q) x, y⟫ := by rw [hM.apply_toEuclideanCLM_inv]
    _ = ⟪x, toEuclideanCLM (𝕜 := ℝ) (M q) y⟫ := (hM.inner_symm q x y).symm
    _ = ⟪x, v⟫ := by rw [hM.apply_toEuclideanCLM_inv]

/-- Pointwise norm bound `‖M(q)⁻¹ v‖ ≤ lam₁⁻¹ ‖v‖`. -/
theorem norm_inv_apply_le (hM : IsUniformlyPosDefInertia M lam₁ lam₂)
    (q v : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ v‖ ≤ lam₁⁻¹ * ‖v‖ := by
  set w := toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ v
  have h1 : lam₁ * ‖w‖ ^ 2 ≤ ⟪w, v⟫ := by
    have hray := ((hM.2.2 q).2.2 w).1
    rwa [hM.apply_toEuclideanCLM_inv] at hray
  have hcs : ⟪w, v⟫ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
  have h2 : lam₁ * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := h1.trans hcs
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    positivity [hM.lam₁_pos]
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have h3 : lam₁ * ‖w‖ ≤ ‖v‖ := by nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ hM.lam₁_pos, mul_comm]
    exact h3

/-- Induced `2`-norm upper bound `‖M(q)⁻¹‖ ≤ lam₁⁻¹` at every configuration `q`. -/
theorem opNorm_inv_le (hM : IsUniformlyPosDefInertia M lam₁ lam₂)
    (q : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹‖ ≤ lam₁⁻¹ :=
  (toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹).opNorm_le_bound (inv_nonneg.mpr hM.lam₁_pos.le)
    (hM.norm_inv_apply_le q)

/-- Quadratic lower bound `lam₂⁻¹ ‖v‖² ≤ ⟪v, M(q)⁻¹ v⟫` at every configuration `q` and vector
`v`. -/
theorem inner_inv_ge (hM : IsUniformlyPosDefInertia M lam₁ lam₂)
    (q v : EuclideanSpace ℝ (Fin n)) :
    lam₂⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ v⟫ := by
  let Mclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    toEuclideanCLM (𝕜 := ℝ) (M q)
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Mclm - (lam₂ / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hTsym : ∀ x y, ⟪x, T y⟫ = ⟪T x, y⟫ := fun x y ↦ by
    simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_sub_left, real_inner_smul_right, real_inner_smul_left]
    rw [hM.inner_symm q x y]
  have hTquad : ∀ z, |⟪z, T z⟫| ≤ (lam₂ / 2) * ‖z‖ ^ 2 := fun z ↦ by
    have hray := (hM.2.2 q).2.2 z
    have h0 : 0 ≤ lam₁ * ‖z‖ ^ 2 := mul_nonneg hM.lam₁_pos.le (sq_nonneg _)
    have hinner : ⟪z, T z⟫ = ⟪z, Mclm z⟫ - (lam₂ / 2) * ‖z‖ ^ 2 := by
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hinner, abs_le]
    constructor <;> linarith
  set x := toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ v
  have hTx : ‖T x‖ ≤ (lam₂ / 2) * ‖x‖ :=
    norm_le_of_symm_quadratic_bound (by positivity [hM.lam₂_pos]) hTsym hTquad x
  have hMx : Mclm x = v := hM.apply_toEuclideanCLM_inv q v
  have hsq : ‖v - (lam₂ / 2) • x‖ ^ 2 ≤ ((lam₂ / 2) * ‖x‖) ^ 2 := by
    have hsub : T x = v - (lam₂ / 2) • x := by simp [T, hMx]
    rw [← hsub]
    exact sq_le_sq₀ (norm_nonneg _) (by positivity [hM.lam₂_pos]) |>.mpr hTx
  have hexp : ‖v - (lam₂ / 2) • x‖ ^ 2 =
      ‖v‖ ^ 2 - lam₂ * ⟪v, x⟫ + (lam₂ / 2) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity [hM.lam₂_pos])]
    ring
  have hv_le : ‖v‖ ^ 2 ≤ lam₂ * ⟪v, x⟫ := by linarith
  rw [inv_mul_eq_div, div_le_iff₀ hM.lam₂_pos]
  linarith

/-- Induced `2`-norm lower bound `lam₂⁻¹ ≤ ‖M(q)⁻¹‖` in positive dimension `n > 0`. -/
theorem le_opNorm_inv [NeZero n] (hM : IsUniformlyPosDefInertia M lam₁ lam₂)
    (q : EuclideanSpace ℝ (Fin n)) :
    lam₂⁻¹ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹‖ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h1 := hM.inner_inv_ge q e₀
  have h2 : ⟪e₀, toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ e₀⟫ ≤
      ‖e₀‖ * ‖toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ e₀‖ := real_inner_le_norm _ _
  have h3 : ‖toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹ e₀‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹‖ * ‖e₀‖ :=
    (toEuclideanCLM (𝕜 := ℝ) (M q)⁻¹).le_opNorm e₀
  rw [he₀] at h1 h2 h3
  nlinarith

end IsUniformlyPosDefInertia

namespace IsBoundedCoriolisGravity

variable {n : ℕ}
  {C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ζc ζg : ℝ}

/-- Coriolis growth constant `ζc` is strictly positive. -/
theorem ζc_pos (hCG : IsBoundedCoriolisGravity C G ζc ζg) : 0 < ζc := hCG.1

/-- Gravity bound `ζg` is strictly positive. -/
theorem ζg_pos (hCG : IsBoundedCoriolisGravity C G ζc ζg) : 0 < ζg := hCG.2.1

/-- Quadratic norm bound `‖C(q, ω) ω‖ ≤ ζc ‖ω‖²`. -/
theorem norm_coriolis_apply_le (hCG : IsBoundedCoriolisGravity C G ζc ζg)
    (q ω : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanCLM (𝕜 := ℝ) (C q ω) ω‖ ≤ ζc * ‖ω‖ ^ 2 := by
  calc ‖toEuclideanCLM (𝕜 := ℝ) (C q ω) ω‖
      ≤ ‖toEuclideanCLM (𝕜 := ℝ) (C q ω)‖ * ‖ω‖ := (toEuclideanCLM (𝕜 := ℝ) (C q ω)).le_opNorm ω
    _ ≤ (ζc * ‖ω‖) * ‖ω‖ := mul_le_mul_of_nonneg_right (hCG.2.2.1 q ω) (norm_nonneg ω)
    _ = ζc * ‖ω‖ ^ 2 := by ring

/-- Measured-velocity quadratic Coriolis bound `‖C(q, ω) ω‖ ≤ ζc (‖ω̂‖ + D₁)²` whenever
`‖ω - ω̂‖ ≤ D₁` and `0 ≤ D₁`. -/
theorem norm_coriolis_measured_le (hCG : IsBoundedCoriolisGravity C G ζc ζg)
    {q ω ωHat : EuclideanSpace ℝ (Fin n)} {D₁ : ℝ} (hD₁ : 0 ≤ D₁) (hξ : ‖ω - ωHat‖ ≤ D₁) :
    ‖toEuclideanCLM (𝕜 := ℝ) (C q ω) ω‖ ≤ ζc * (‖ωHat‖ + D₁) ^ 2 := by
  have hω : ‖ω‖ ≤ ‖ωHat‖ + D₁ := by
    calc ‖ω‖ = ‖ωHat + (ω - ωHat)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ωHat‖ + ‖ω - ωHat‖ := norm_add_le _ _
      _ ≤ ‖ωHat‖ + D₁ := add_le_add_right hξ _
  calc ‖toEuclideanCLM (𝕜 := ℝ) (C q ω) ω‖
      ≤ ζc * ‖ω‖ ^ 2 := hCG.norm_coriolis_apply_le q ω
    _ ≤ ζc * (‖ωHat‖ + D₁) ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg ω) (by positivity) |>.mpr hω)
          hCG.ζc_pos.le

end IsBoundedCoriolisGravity

/-! ### Euler-Lagrange Trajectories, Subsystems, Safety, and Ultimate Boundedness -/

/-- Generalized acceleration `M(q)⁻¹ (τ - C(q, ω) ω - G(q) + τd)` of an Euler-Lagrange system. -/
noncomputable def elAcceleration {n : ℕ} (sys : EulerLagrangeDynamics n)
    (q ω τ τd : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  toEuclideanCLM (𝕜 := ℝ) (sys.inertia q)⁻¹
    (τ - toEuclideanCLM (𝕜 := ℝ) (sys.coriolis q ω) ω - sys.gravity q + τd)

theorem elAcceleration_def {n : ℕ} (sys : EulerLagrangeDynamics n)
    (q ω τ τd : EuclideanSpace ℝ (Fin n)) :
    elAcceleration sys q ω τ τd =
      toEuclideanCLM (𝕜 := ℝ) (sys.inertia q)⁻¹
        (τ - toEuclideanCLM (𝕜 := ℝ) (sys.coriolis q ω) ω - sys.gravity q + τd) := by rfl

@[simp, grind =]
theorem elAcceleration_apply {n : ℕ} (sys : EulerLagrangeDynamics n)
    (q ω τ τd : EuclideanSpace ℝ (Fin n)) :
    elAcceleration sys q ω τ τd =
      toEuclideanCLM (𝕜 := ℝ) (sys.inertia q)⁻¹
        (τ - toEuclideanCLM (𝕜 := ℝ) (sys.coriolis q ω) ω - sys.gravity q + τd) := by rfl

/-- Forward trajectory `(q, ω)` of the Euler-Lagrange equations `q̇ = ω` and
`ω̇ = M(q)⁻¹ (τ - C(q, ω) ω - G(q) + τd)` on `[0, ∞)`. -/
def IsEulerLagrangeTrajectory {n : ℕ} (sys : EulerLagrangeDynamics n)
    (q ω τ τd : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt q (ω t) (Ici 0) t ∧
      HasDerivWithinAt ω (elAcceleration sys (q t) (ω t) (τ t) (τd t)) (Ici 0) t

theorem isEulerLagrangeTrajectory_def {n : ℕ} (sys : EulerLagrangeDynamics n)
    (q ω τ τd : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsEulerLagrangeTrajectory sys q ω τ τd =
      (∀ t, 0 ≤ t →
        HasDerivWithinAt q (ω t) (Ici 0) t ∧
          HasDerivWithinAt ω (elAcceleration sys (q t) (ω t) (τ t) (τd t)) (Ici 0) t) := by rfl

@[simp, grind =]
theorem isEulerLagrangeTrajectory_iff {n : ℕ} {sys : EulerLagrangeDynamics n}
    {q ω τ τd : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsEulerLagrangeTrajectory sys q ω τ τd ↔
      ∀ t, 0 ≤ t →
        HasDerivWithinAt q (ω t) (Ici 0) t ∧
          HasDerivWithinAt ω (elAcceleration sys (q t) (ω t) (τ t) (τd t)) (Ici 0) t := by rfl

/-- Virtual velocity tracking error `e = ω̂ - μ` (used as `e_q = ω̂ - μ` in joint space and
`e_p = ω̂ - η` in task space). -/
def virtualTrackingError {n : ℕ} (ωHat μ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ωHat - μ

theorem virtualTrackingError_def {n : ℕ} (ωHat μ : EuclideanSpace ℝ (Fin n)) :
    virtualTrackingError ωHat μ = ωHat - μ := by rfl

@[simp, grind =]
theorem virtualTrackingError_apply {n : ℕ} (ωHat μ : EuclideanSpace ℝ (Fin n)) :
    virtualTrackingError ωHat μ = ωHat - μ := by rfl

/-- When `μ(0) = ω̂(0)`, the initial virtual tracking error vanishes (`e(0) = 0`). -/
theorem virtualTrackingError_self {n : ℕ} (ωHat : EuclideanSpace ℝ (Fin n)) :
    virtualTrackingError ωHat ωHat = 0 :=
  sub_self ωHat

/-- Joint-space proxy subsystem trajectory `q̇ = μ + e_q + ξ`, `μ̇ = ν` on `[0, ∞)`. -/
def IsJointProxyTrajectory {n : ℕ} (q μ eq ξ ν : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt q (μ t + eq t + ξ t) (Ici 0) t ∧
      HasDerivWithinAt μ (ν t) (Ici 0) t

theorem isJointProxyTrajectory_def {n : ℕ} (q μ eq ξ ν : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsJointProxyTrajectory q μ eq ξ ν =
      (∀ t, 0 ≤ t →
        HasDerivWithinAt q (μ t + eq t + ξ t) (Ici 0) t ∧
          HasDerivWithinAt μ (ν t) (Ici 0) t) := by rfl

@[simp, grind =]
theorem isJointProxyTrajectory_iff {n : ℕ} {q μ eq ξ ν : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsJointProxyTrajectory q μ eq ξ ν ↔
      ∀ t, 0 ≤ t →
        HasDerivWithinAt q (μ t + eq t + ξ t) (Ici 0) t ∧
          HasDerivWithinAt μ (ν t) (Ici 0) t := by rfl

/-- Virtual tracking subsystem trajectory `ė = M(q)⁻¹ (τ - C(q, ω) ω - G(q) + τd) - ξ̇ - ν` on
`[0, ∞)`. -/
def IsVirtualTrackingTrajectory {n : ℕ} (sys : EulerLagrangeDynamics n)
    (q ω eq τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt eq (elAcceleration sys (q t) (ω t) (τ t) (τd t) - ξDot t - ν t) (Ici 0) t

theorem isVirtualTrackingTrajectory_def {n : ℕ} (sys : EulerLagrangeDynamics n)
    (q ω eq τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsVirtualTrackingTrajectory sys q ω eq τ τd ξDot ν =
      (∀ t, 0 ≤ t →
        HasDerivWithinAt eq (elAcceleration sys (q t) (ω t) (τ t) (τd t) - ξDot t - ν t)
          (Ici 0) t) := by rfl

@[simp, grind =]
theorem isVirtualTrackingTrajectory_iff {n : ℕ} {sys : EulerLagrangeDynamics n}
    {q ω eq τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsVirtualTrackingTrajectory sys q ω eq τ τd ξDot ν ↔
      ∀ t, 0 ≤ t →
        HasDerivWithinAt eq (elAcceleration sys (q t) (ω t) (τ t) (τd t) - ξDot t - ν t)
          (Ici 0) t := by rfl

/-- Exact equivalence between the Euler-Lagrange dynamics augmented by `μ̇ = ν` and the coupled
joint-space proxy subsystem and virtual tracking subsystem when `ξ = ω - ω̂` and `e_q = ω̂ - μ`. -/
theorem isEulerLagrangeTrajectory_iff_jointProxy_and_virtualTracking {n : ℕ}
    (sys : EulerLagrangeDynamics n)
    {q ω ωHat μ τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s ↦ velocityUncertainty (ω s) (ωHat s)) (ξDot t)
      (Ici 0) t) :
    (IsEulerLagrangeTrajectory sys q ω τ τd ∧ ∀ t, 0 ≤ t → HasDerivWithinAt μ (ν t) (Ici 0) t) ↔
      (IsJointProxyTrajectory q μ (fun s ↦ virtualTrackingError (ωHat s) (μ s))
          (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ν ∧
        IsVirtualTrackingTrajectory sys q ω (fun s ↦ virtualTrackingError (ωHat s) (μ s))
          τ τd ξDot ν) := by
  have hvel : ∀ s, μ s + virtualTrackingError (ωHat s) (μ s) +
      velocityUncertainty (ω s) (ωHat s) = ω s := fun s ↦ by
    simp only [virtualTrackingError_apply, velocityUncertainty_apply]
    abel
  have herr_eq : (fun s ↦ virtualTrackingError (ωHat s) (μ s)) =
      fun s ↦ ω s - velocityUncertainty (ω s) (ωHat s) - μ s := by
    ext s i
    simp only [virtualTrackingError_apply, velocityUncertainty_apply, PiLp.sub_apply]
    ring
  constructor
  · rintro ⟨hel, hμ⟩
    refine ⟨fun t ht ↦ ⟨?_, hμ t ht⟩, fun t ht ↦ ?_⟩
    · rw [hvel t]
      exact (hel t ht).1
    · rw [herr_eq]
      exact HasDerivWithinAt.sub (HasDerivWithinAt.sub (hel t ht).2 (hξ t ht)) (hμ t ht)
  · rintro ⟨hproxy, hvts⟩
    refine ⟨fun t ht ↦ ⟨?_, ?_⟩, fun t ht ↦ (hproxy t ht).2⟩
    · have hq := (hproxy t ht).1
      rwa [hvel t] at hq
    · have hω_eq : ω = fun s ↦ virtualTrackingError (ωHat s) (μ s) +
          velocityUncertainty (ω s) (ωHat s) + μ s := by
        ext s i
        simp only [virtualTrackingError_apply, velocityUncertainty_apply, PiLp.add_apply,
          PiLp.sub_apply]
        ring
      have hsum : HasDerivWithinAt
          (fun s ↦ virtualTrackingError (ωHat s) (μ s) + velocityUncertainty (ω s) (ωHat s) + μ s)
          (elAcceleration sys (q t) (ω t) (τ t) (τd t) - ξDot t - ν t + ξDot t + ν t) (Ici 0) t :=
        HasDerivWithinAt.add (HasDerivWithinAt.add (hvts t ht) (hξ t ht)) (hproxy t ht).2
      rw [← hω_eq] at hsum
      convert hsum using 1
      abel

/-- Task-space proxy subsystem trajectory `p(t) = f(q(t))`, `q̇ = η + e_p + ξ`,
`ṗ = J(q) η + J(q) (e_p + ξ)`, and `η̇ = υ` on `[0, ∞)`, where `J(q) = fderiv ℝ f q`. -/
def IsTaskProxyTrajectory {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (p : ℝ → EuclideanSpace ℝ (Fin k))
    (q η ep ξ υ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, 0 ≤ t →
    p t = f (q t) ∧
      HasDerivWithinAt q (η t + ep t + ξ t) (Ici 0) t ∧
      HasDerivWithinAt p ((fderiv ℝ f (q t)) (η t) + (fderiv ℝ f (q t)) (ep t + ξ t)) (Ici 0) t ∧
      HasDerivWithinAt η (υ t) (Ici 0) t

theorem isTaskProxyTrajectory_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (p : ℝ → EuclideanSpace ℝ (Fin k))
    (q η ep ξ υ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsTaskProxyTrajectory f p q η ep ξ υ =
      (∀ t, 0 ≤ t →
        p t = f (q t) ∧
          HasDerivWithinAt q (η t + ep t + ξ t) (Ici 0) t ∧
          HasDerivWithinAt p ((fderiv ℝ f (q t)) (η t) + (fderiv ℝ f (q t)) (ep t + ξ t))
            (Ici 0) t ∧
          HasDerivWithinAt η (υ t) (Ici 0) t) := by rfl

@[simp, grind =]
theorem isTaskProxyTrajectory_iff {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {p : ℝ → EuclideanSpace ℝ (Fin k)}
    {q η ep ξ υ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsTaskProxyTrajectory f p q η ep ξ υ ↔
      ∀ t, 0 ≤ t →
        p t = f (q t) ∧
          HasDerivWithinAt q (η t + ep t + ξ t) (Ici 0) t ∧
          HasDerivWithinAt p ((fderiv ℝ f (q t)) (η t) + (fderiv ℝ f (q t)) (ep t + ξ t))
            (Ici 0) t ∧
          HasDerivWithinAt η (υ t) (Ici 0) t := by rfl

/-- Decomposition of an Euler-Lagrange trajectory with differentiable forward kinematics
`p(t) = f(q(t))` and virtual integrator `η̇ = υ` into the task-space proxy subsystem and virtual
tracking subsystem (`e_p = ω̂ - η`, `ξ = ω - ω̂`). -/
theorem isTaskProxyTrajectory_and_virtualTracking_of_eulerLagrange {n k : ℕ}
    (sys : EulerLagrangeDynamics n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    {q ω ωHat η τ τd ξDot υ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hel : IsEulerLagrangeTrajectory sys q ω τ τd)
    (hf : ∀ t, 0 ≤ t → DifferentiableAt ℝ f (q t))
    (hξ : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s ↦ velocityUncertainty (ω s) (ωHat s)) (ξDot t)
      (Ici 0) t)
    (hη : ∀ t, 0 ≤ t → HasDerivWithinAt η (υ t) (Ici 0) t) :
    IsTaskProxyTrajectory f (fun s ↦ f (q s)) q η
        (fun s ↦ virtualTrackingError (ωHat s) (η s))
        (fun s ↦ velocityUncertainty (ω s) (ωHat s)) υ ∧
      IsVirtualTrackingTrajectory sys q ω (fun s ↦ virtualTrackingError (ωHat s) (η s))
        τ τd ξDot υ := by
  obtain ⟨hjp, hvts⟩ := (isEulerLagrangeTrajectory_iff_jointProxy_and_virtualTracking sys hξ).mp
    ⟨hel, hη⟩
  refine ⟨fun t ht ↦ ⟨rfl, (hjp t ht).1, ?_, (hjp t ht).2⟩, hvts⟩
  have hchain := (hf t ht).hasFDerivAt.comp_hasDerivWithinAt t (hjp t ht).1
  simpa only [Function.comp_def, add_assoc, map_add] using hchain

/-- Trajectory safety predicate `h(x(t)) ≥ 0` for all `t ≥ 0` (`x t ∈ Dynamics.safeSet h`). -/
def IsSafeTrajectory {E : Type*} (h : E → ℝ) (x : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → x t ∈ Dynamics.safeSet h

theorem isSafeTrajectory_def {E : Type*} (h : E → ℝ) (x : ℝ → E) :
    IsSafeTrajectory h x = (∀ t, 0 ≤ t → x t ∈ Dynamics.safeSet h) := by rfl

@[simp, grind =]
theorem isSafeTrajectory_iff {E : Type*} {h : E → ℝ} {x : ℝ → E} :
    IsSafeTrajectory h x ↔ ∀ t, 0 ≤ t → 0 ≤ h (x t) := by rfl

/-- Ultimate boundedness of an error signal `e : ℝ → E`: there exist `B > 0` and `T ≥ 0` such that
`‖e t‖ ≤ B` for all `t ≥ T`. -/
def IsUniformlyUltimatelyBounded {E : Type*} [SeminormedAddCommGroup E] (e : ℝ → E) : Prop :=
  ∃ B > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ t, T ≤ t → ‖e t‖ ≤ B

theorem isUniformlyUltimatelyBounded_def {E : Type*} [SeminormedAddCommGroup E] (e : ℝ → E) :
    IsUniformlyUltimatelyBounded e =
      (∃ B > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ t, T ≤ t → ‖e t‖ ≤ B) := by rfl

@[simp, grind =]
theorem isUniformlyUltimatelyBounded_iff {E : Type*} [SeminormedAddCommGroup E] {e : ℝ → E} :
    IsUniformlyUltimatelyBounded e ↔
      ∃ B > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ t, T ≤ t → ‖e t‖ ≤ B := by rfl

end Papers.arxiv_2309_04839
