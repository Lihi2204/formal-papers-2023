module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, Jan Nordström, "The
   crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
   scheme for IVPs", arXiv:2312.09772, https://arxiv.org/abs/2312.09772v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf and Jan Nordström,
"The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
scheme for IVPs", arXiv:2312.09772 (v1), https://arxiv.org/abs/2312.09772v1.
Original paper copyright (c) 2023 Alexander Rothkopf and Jan Nordström, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2312_09772/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.Support

/-!
# Continuum World-Line Formalism and Doubled-DOF Variational IVPs

This module formalizes Section 1 of Alexander Rothkopf and Jan Nordström,
*"The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
scheme for IVPs"* (`arXiv:2312.09772v1`):

1. **Continuum $(1+1)$d world-line boundary value action and Noether charge**
   (, lines 194–200): the world-line Lagrangian
   $E_{\mathrm{BVP}} = \frac{1}{2}(g_{00}\dot t^2 + g_{11}\dot x^2)$ with effective temporal
   metric $g_{00}(x) = c^2 + 2V(x)/m$ and $g_{11} = -1$, space-time translation symmetries, the
   temporal Noether charge $Q_t = g_{00}(x)\dot t$, the continuum Euler–Lagrange residuals, and
   exact conservation of $Q_t$ along classical solutions.
2. **Implicit doubled-degree-of-freedom initial value action** (, lines
   202–208): the forward-backward action $\mathcal{E}_{\mathrm{IVP}} = \int_{\gamma_i}^{\gamma_f}
   (E_{\mathrm{BVP}}^{(1)} - E_{\mathrm{BVP}}^{(2)})\,d\gamma$, integration-by-parts
   first-variation formulas, cancellation of endpoint boundary terms under initial and connecting
   conditions, and the equivalence between physical-limit stationarity ($t_1 = t_2 = t$,
   $x_1 = x_2 = x$) and the continuum geodesic equations on $[\gamma_i, \gamma_f]$.
3. **Non-vacuity and sharpness witnesses**: an explicit affine free-particle geodesic realizing
   arbitrary initial data and a quadratic non-geodesic trajectory failing physical stationarity.

## Main declarations

* `Papers.arxiv_2312_09772.bvpMetricLagrangian`,
  `Papers.arxiv_2312_09772.effectiveMetricG00`,
  `Papers.arxiv_2312_09772.bvpLagrangian`,
  `Papers.arxiv_2312_09772.bvpAction`,
  `Papers.arxiv_2312_09772.bvpAction_add_const_time`,
  `Papers.arxiv_2312_09772.bvpAction_zero_potential_add_const`.
* `Papers.arxiv_2312_09772.continuumNoetherCharge`,
  `Papers.arxiv_2312_09772.hasDerivAt_bvpLagrangian_tDot`,
  `Papers.arxiv_2312_09772.temporalELResidual`,
  `Papers.arxiv_2312_09772.spatialELResidual`,
  `Papers.arxiv_2312_09772.continuumNoetherCharge_eq_of_temporalELResidual_eq_zero`.
* `Papers.arxiv_2312_09772.ivpLagrangian`,
  `Papers.arxiv_2312_09772.ivpAction`,
  `Papers.arxiv_2312_09772.ivpAction_eq_sub_bvpAction`,
  `Papers.arxiv_2312_09772.ivpAction_add_const_time`,
  `Papers.arxiv_2312_09772.hasDerivAt_bvpAction_variation`,
  `Papers.arxiv_2312_09772.hasDerivAt_ivpAction_of_connecting`,
  `Papers.arxiv_2312_09772.ivpAction_physical_stationary_iff_geodesic`.
* `Papers.arxiv_2312_09772.free_particle_geodesic_witness`,
  `Papers.arxiv_2312_09772.quadratic_trajectory_not_stationary_witness`.

## Source correspondence

* `main.tex` (`arXiv:2312.09772v1`):
  - Section 1,  (lines 194–200): `bvpMetricLagrangian`, `effectiveMetricG00`,
    `bvpLagrangian`, `bvpLagrangian_eq_bvpMetricLagrangian`, `bvpAction`,
    `bvpAction_add_const_time`, `bvpAction_zero_potential_add_const`, `continuumNoetherCharge`,
    `hasDerivAt_bvpLagrangian_tDot`, `temporalELResidual`, `spatialELResidual`,
    `continuumNoetherCharge_eq_of_temporalELResidual_eq_zero`.
  - Section 1,  (lines 202–208): `ivpLagrangian`, `ivpAction`,
    `ivpAction_eq_sub_bvpAction`, `ivpAction_add_const_time`, `hasDerivAt_bvpAction_variation`,
    `hasDerivAt_ivpAction_of_connecting`, `ivpAction_physical_stationary_iff_geodesic`.

## Formalization Notes

None in Section 1; see `Papers.arxiv_2312_09772.DistributionalNoether` and
`Papers.arxiv_2312_09772.DiscreteVariational` for formalization notes on Sections 2 and 3.
-/

@[expose] public section

namespace Papers.arxiv_2312_09772

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

/-! ### Section 1: Continuum world-line BVP action, symmetries, and Noether charge -/

section ContinuumBVP

/-- The continuum $(1+1)$d world-line Lagrangian density
$\frac{1}{2}(g_{00}\dot t^2 + g_{11}\dot x^2)$ for a diagonal metric
$\mathrm{diag}[g_{00}, g_{11}]$. -/
def bvpMetricLagrangian (g00 g11 tDot xDot : ℝ) : ℝ :=
  2⁻¹ * (g00 * tDot ^ 2 + g11 * xDot ^ 2)

/-- Definitional formula for `bvpMetricLagrangian`. -/
theorem bvpMetricLagrangian_def (g00 g11 tDot xDot : ℝ) :
    bvpMetricLagrangian g00 g11 tDot xDot = 2⁻¹ * (g00 * tDot ^ 2 + g11 * xDot ^ 2) := rfl

@[simp, grind =]
theorem bvpMetricLagrangian_zero_velocities (g00 g11 : ℝ) :
    bvpMetricLagrangian g00 g11 0 0 = 0 := by simp [bvpMetricLagrangian_def]

@[simp, grind =]
theorem bvpMetricLagrangian_neg (g00 g11 tDot xDot : ℝ) :
    bvpMetricLagrangian g00 g11 (-tDot) (-xDot) = bvpMetricLagrangian g00 g11 tDot xDot := by
  rw [bvpMetricLagrangian_def, bvpMetricLagrangian_def]; ring

/-- The effective temporal metric component $g_{00}(x) = c^2 + 2V(x)/m$ absorbing a
non-relativistic scalar potential $V : \mathbb{R} \to \mathbb{R}$ for a particle of mass $m$. -/
def effectiveMetricG00 (c m : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  c ^ 2 + 2 * V x / m

/-- Definitional formula for `effectiveMetricG00`. -/
theorem effectiveMetricG00_def (c m : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    effectiveMetricG00 c m V x = c ^ 2 + 2 * V x / m := rfl

/-- For the zero potential $V = 0$, the effective metric component $g_{00}(x)$ reduces to $c^2$. -/
@[simp, grind =]
theorem effectiveMetricG00_zero (c m x : ℝ) :
    effectiveMetricG00 c m 0 x = c ^ 2 := by simp [effectiveMetricG00_def]

/-- Whenever $V(x) = 0$ at $x$, `effectiveMetricG00 c m V x` equals $c^2$. -/
theorem effectiveMetricG00_of_apply_eq_zero (c m : ℝ) {V : ℝ → ℝ} {x : ℝ} (hVx : V x = 0) :
    effectiveMetricG00 c m V x = c ^ 2 := by simp [effectiveMetricG00_def, hVx]

/-- The continuum $(1+1)$d world-line boundary value Lagrangian density
$E_{\mathrm{BVP}}(\dot t, x, \dot x) = \frac{1}{2}((c^2 + 2V(x)/m)\dot t^2 - \dot x^2)$. -/
def bvpLagrangian (c m : ℝ) (V : ℝ → ℝ) (tDot x xDot : ℝ) : ℝ :=
  2⁻¹ * (effectiveMetricG00 c m V x * tDot ^ 2 - xDot ^ 2)

/-- Definitional formula for `bvpLagrangian`. -/
theorem bvpLagrangian_def (c m : ℝ) (V : ℝ → ℝ) (tDot x xDot : ℝ) :
    bvpLagrangian c m V tDot x xDot =
      2⁻¹ * (effectiveMetricG00 c m V x * tDot ^ 2 - xDot ^ 2) := rfl

/-- `bvpLagrangian` is the specialization of `bvpMetricLagrangian` to the effective diagonal metric
$\mathrm{diag}[g_{00}(x), -1]$. -/
theorem bvpLagrangian_eq_bvpMetricLagrangian (c m : ℝ) (V : ℝ → ℝ) (tDot x xDot : ℝ) :
    bvpLagrangian c m V tDot x xDot =
      bvpMetricLagrangian (effectiveMetricG00 c m V x) (-1) tDot xDot := by
  rw [bvpLagrangian_def, bvpMetricLagrangian_def]; ring

@[simp, grind =]
theorem bvpLagrangian_zero_potential (c m tDot x xDot : ℝ) :
    bvpLagrangian c m 0 tDot x xDot = 2⁻¹ * (c ^ 2 * tDot ^ 2 - xDot ^ 2) := by
  simp [bvpLagrangian_def]

@[simp, grind =]
theorem bvpLagrangian_zero_velocities (c m : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    bvpLagrangian c m V 0 x 0 = 0 := by simp [bvpLagrangian_def]

/-- The continuum world-line boundary value action functional
$\mathcal{E}_{\mathrm{BVP}} = \int_{\gamma_i}^{\gamma_f} E_{\mathrm{BVP}}(\dot t(\gamma),
x(\gamma), \dot x(\gamma))\,d\gamma$. -/
def bvpAction (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ) (t x : ℝ → ℝ) : ℝ :=
  ∫ γ in γi..γf, bvpLagrangian c m V (deriv t γ) (x γ) (deriv x γ)

/-- Definitional formula for `bvpAction`. -/
theorem bvpAction_def (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ) (t x : ℝ → ℝ) :
    bvpAction c m V γi γf t x =
      ∫ γ in γi..γf, bvpLagrangian c m V (deriv t γ) (x γ) (deriv x γ) := rfl

@[simp, grind =]
theorem bvpAction_same (c m : ℝ) (V : ℝ → ℝ) (γ₀ : ℝ) (t x : ℝ → ℝ) :
    bvpAction c m V γ₀ γ₀ t x = 0 := by simp [bvpAction_def]

/-- Manifest time-translation invariance of `bvpAction` for an arbitrary potential $V$:
shifting $t(\gamma) \mapsto t(\gamma) + c_t$ leaves $\mathcal{E}_{\mathrm{BVP}}$ unchanged. -/
@[simp]
theorem bvpAction_add_const_time (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ) (t x : ℝ → ℝ) (ct : ℝ) :
    bvpAction c m V γi γf (fun γ ↦ t γ + ct) x = bvpAction c m V γi γf t x := by
  simp [bvpAction_def, deriv_add_const]

/-- Free-particle ($V = 0$) spatial translation invariance of `bvpAction`: shifting
$x(\gamma) \mapsto x(\gamma) + c_x$ leaves $\mathcal{E}_{\mathrm{BVP}}$ unchanged. -/
@[simp]
theorem bvpAction_zero_potential_add_const_space (c m γi γf : ℝ) (t x : ℝ → ℝ) (cx : ℝ) :
    bvpAction c m 0 γi γf t (fun γ ↦ x γ + cx) = bvpAction c m 0 γi γf t x := by
  simp [bvpAction_def, deriv_add_const]

/-- Free-particle ($V = 0$) space-time translation invariance of `bvpAction`: shifting both
$t(\gamma) \mapsto t(\gamma) + c_t$ and $x(\gamma) \mapsto x(\gamma) + c_x$ leaves
$\mathcal{E}_{\mathrm{BVP}}$ unchanged. -/
theorem bvpAction_zero_potential_add_const (c m γi γf : ℝ) (t x : ℝ → ℝ) (ct cx : ℝ) :
    bvpAction c m 0 γi γf (fun γ ↦ t γ + ct) (fun γ ↦ x γ + cx) =
      bvpAction c m 0 γi γf t x := by
  simp

/-- The continuum Noether charge $Q_t = \frac{\partial E_{\mathrm{BVP}}}{\partial \dot t} =
(c^2 + 2V(x)/m)\dot t$ associated with time-translation symmetry. -/
def continuumNoetherCharge (c m : ℝ) (V : ℝ → ℝ) (tDot x : ℝ) : ℝ :=
  effectiveMetricG00 c m V x * tDot

/-- Definitional formula for `continuumNoetherCharge`. -/
theorem continuumNoetherCharge_def (c m : ℝ) (V : ℝ → ℝ) (tDot x : ℝ) :
    continuumNoetherCharge c m V tDot x = effectiveMetricG00 c m V x * tDot := rfl

@[simp, grind =]
theorem continuumNoetherCharge_zero_tDot (c m : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    continuumNoetherCharge c m V 0 x = 0 := by simp [continuumNoetherCharge_def]

@[simp, grind =]
theorem continuumNoetherCharge_zero_potential (c m tDot x : ℝ) :
    continuumNoetherCharge c m 0 tDot x = c ^ 2 * tDot := by simp [continuumNoetherCharge_def]

/-- Differentiating `bvpLagrangian` with respect to $\dot t$ yields `continuumNoetherCharge`:
$\frac{\partial E_{\mathrm{BVP}}}{\partial \dot t} = g_{00}(x)\dot t$. -/
theorem hasDerivAt_bvpLagrangian_tDot (c m : ℝ) (V : ℝ → ℝ) (tDot x xDot : ℝ) :
    HasDerivAt (fun u ↦ bvpLagrangian c m V u x xDot)
      (continuumNoetherCharge c m V tDot x) tDot := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * tDot) tDot := by simpa using hasDerivAt_pow 2 tDot
  have h1 := ((hsq.const_mul (effectiveMetricG00 c m V x)).sub_const (xDot ^ 2)).const_mul (2⁻¹)
  refine h1.congr_deriv ?_
  rw [continuumNoetherCharge_def]; ring

@[simp]
theorem deriv_bvpLagrangian_tDot (c m : ℝ) (V : ℝ → ℝ) (tDot x xDot : ℝ) :
    deriv (fun u ↦ bvpLagrangian c m V u x xDot) tDot =
      continuumNoetherCharge c m V tDot x :=
  (hasDerivAt_bvpLagrangian_tDot c m V tDot x xDot).deriv

/-- Differentiating `bvpLagrangian` with respect to the spatial coordinate $x$ (for $m \neq 0$)
yields $\frac{\partial E_{\mathrm{BVP}}}{\partial x} = \frac{V'(x)}{m}\dot t^2$. -/
theorem hasDerivAt_bvpLagrangian_x (c : ℝ) {m : ℝ} (hm : m ≠ 0) {V : ℝ → ℝ} {x : ℝ}
    (hV : DifferentiableAt ℝ V x) (tDot xDot : ℝ) :
    HasDerivAt (fun y ↦ bvpLagrangian c m V tDot y xDot) (deriv V x / m * tDot ^ 2) x := by
  have hg : HasDerivAt (effectiveMetricG00 c m V) ((2 * deriv V x) / m) x := by
    have heq : effectiveMetricG00 c m V = fun y ↦ c ^ 2 + (2 * V y) / m := rfl
    rw [heq]
    exact (((hV.hasDerivAt.const_mul 2).div_const m).const_add (c ^ 2))
  have h1 := ((hg.mul_const (tDot ^ 2)).sub_const (xDot ^ 2)).const_mul (2⁻¹)
  refine h1.congr_deriv ?_
  field_simp [hm]

/-- Differentiating `bvpLagrangian` with respect to the spatial velocity $\dot x$ yields
$\frac{\partial E_{\mathrm{BVP}}}{\partial \dot x} = -\dot x$. -/
theorem hasDerivAt_bvpLagrangian_xDot (c m : ℝ) (V : ℝ → ℝ) (tDot x xDot : ℝ) :
    HasDerivAt (fun v ↦ bvpLagrangian c m V tDot x v) (-xDot) xDot := by
  have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * xDot) xDot := by simpa using hasDerivAt_pow 2 xDot
  have h1 := (hsq.const_sub (effectiveMetricG00 c m V x * tDot ^ 2)).const_mul (2⁻¹)
  exact h1.congr_deriv (by ring)

end ContinuumBVP

/-! ### Continuum Euler–Lagrange residuals and exact Noether charge conservation -/

section ContinuumEulerLagrange

/-- The continuum temporal Euler–Lagrange residual
$\frac{\partial E_{\mathrm{BVP}}}{\partial t} - \frac{d}{d\gamma}\frac{\partial E_{\mathrm{BVP}}}
{\partial \dot t} = -\frac{d}{d\gamma}\big((c^2 + 2V(x(\gamma))/m)\dot t(\gamma)\big)$. -/
def temporalELResidual (c m : ℝ) (V : ℝ → ℝ) (t x : ℝ → ℝ) (γ : ℝ) : ℝ :=
  -deriv (fun s ↦ continuumNoetherCharge c m V (deriv t s) (x s)) γ

/-- Definitional formula for `temporalELResidual`. -/
theorem temporalELResidual_def (c m : ℝ) (V : ℝ → ℝ) (t x : ℝ → ℝ) (γ : ℝ) :
    temporalELResidual c m V t x γ =
      -deriv (fun s ↦ continuumNoetherCharge c m V (deriv t s) (x s)) γ := rfl

/-- The continuum spatial Euler–Lagrange residual
$\frac{\partial E_{\mathrm{BVP}}}{\partial x} - \frac{d}{d\gamma}\frac{\partial E_{\mathrm{BVP}}}
{\partial \dot x} = \ddot x(\gamma) + \frac{V'(x(\gamma))}{m}\dot t(\gamma)^2$. -/
def spatialELResidual (m : ℝ) (V : ℝ → ℝ) (t x : ℝ → ℝ) (γ : ℝ) : ℝ :=
  deriv (deriv x) γ + deriv V (x γ) / m * deriv t γ ^ 2

/-- Definitional formula for `spatialELResidual`. -/
theorem spatialELResidual_def (m : ℝ) (V : ℝ → ℝ) (t x : ℝ → ℝ) (γ : ℝ) :
    spatialELResidual m V t x γ = deriv (deriv x) γ + deriv V (x γ) / m * deriv t γ ^ 2 := rfl

@[simp, grind =]
theorem spatialELResidual_zero_potential (m : ℝ) (t x : ℝ → ℝ) (γ : ℝ) :
    spatialELResidual m 0 t x γ = deriv (deriv x) γ := by simp [spatialELResidual_def]

private lemma contDiff_noetherTrajectory (c m : ℝ) {V t x : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (ht : ContDiff ℝ 2 t) (hx : ContDiff ℝ 1 x) :
    ContDiff ℝ 1 (fun s ↦ continuumNoetherCharge c m V (deriv t s) (x s)) := by
  have hg : ContDiff ℝ 1 (fun s ↦ effectiveMetricG00 c m V (x s)) := by
    change ContDiff ℝ 1 (fun s ↦ c ^ 2 + 2 * V (x s) / m)
    exact contDiff_const.add ((contDiff_const.mul (hV.comp hx)).div_const m)
  exact hg.mul ht.deriv'

/-- **Exact continuum conservation of the Noether charge.** Along any $C^2$ world-line trajectory
$(t, x)$ in a $C^1$ potential $V$ whose temporal Euler–Lagrange residual vanishes on
$[\gamma_i, \gamma_f]$, `continuumNoetherCharge` is identically equal to its initial value at
$\gamma_i$ at every $\gamma \in [\gamma_i, \gamma_f]$. -/
theorem continuumNoetherCharge_eq_of_temporalELResidual_eq_zero
    (c m : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) {γi γf : ℝ}
    {t x : ℝ → ℝ} (ht : ContDiff ℝ 2 t) (hx : ContDiff ℝ 2 x)
    (hEL : ∀ γ ∈ Icc γi γf, temporalELResidual c m V t x γ = 0)
    {γ : ℝ} (hγ_mem : γ ∈ Icc γi γf) :
    continuumNoetherCharge c m V (deriv t γ) (x γ) =
      continuumNoetherCharge c m V (deriv t γi) (x γi) := by
  set Q : ℝ → ℝ := fun s ↦ continuumNoetherCharge c m V (deriv t s) (x s)
  have hQ : ContDiff ℝ 1 Q := contDiff_noetherTrajectory c m hV ht (hx.of_le (by norm_num))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hQ.differentiable one_ne_zero s).hasDerivAt)
    ((hQ.continuous_deriv le_rfl).intervalIntegrable γi γ)
  have hzero : ∫ s in γi..γ, deriv Q s = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hγ_mem.1] at hs
    have hres := hEL s ⟨hs.1, hs.2.trans hγ_mem.2⟩
    rw [temporalELResidual_def] at hres
    exact neg_eq_zero.mp hres
  linarith [hftc, hzero]

end ContinuumEulerLagrange

/-! ### Doubled-DOF IVP action, boundary cancellation, and geodesic equivalence -/

section DoubledDOFIVP

/-- The doubled-degree-of-freedom initial value Lagrangian density
$E_{\mathrm{IVP}} = E_{\mathrm{BVP}}(\dot t_1, x_1, \dot x_1) -
E_{\mathrm{BVP}}(\dot t_2, x_2, \dot x_2)$. -/
def ivpLagrangian (c m : ℝ) (V : ℝ → ℝ) (t1Dot x1 x1Dot t2Dot x2 x2Dot : ℝ) : ℝ :=
  bvpLagrangian c m V t1Dot x1 x1Dot - bvpLagrangian c m V t2Dot x2 x2Dot

/-- Definitional formula for `ivpLagrangian`. -/
theorem ivpLagrangian_def (c m : ℝ) (V : ℝ → ℝ) (t1Dot x1 x1Dot t2Dot x2 x2Dot : ℝ) :
    ivpLagrangian c m V t1Dot x1 x1Dot t2Dot x2 x2Dot =
      bvpLagrangian c m V t1Dot x1 x1Dot - bvpLagrangian c m V t2Dot x2 x2Dot := rfl

@[simp, grind =]
theorem ivpLagrangian_same (c m : ℝ) (V : ℝ → ℝ) (tDot x xDot : ℝ) :
    ivpLagrangian c m V tDot x xDot tDot x xDot = 0 := by simp [ivpLagrangian_def]

/-- The continuum doubled-degree-of-freedom initial value action functional
$\mathcal{E}_{\mathrm{IVP}} = \int_{\gamma_i}^{\gamma_f}
\big(E_{\mathrm{BVP}}[t_1, x_1] - E_{\mathrm{BVP}}[t_2, x_2]\big)\,d\gamma$. -/
def ivpAction (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) : ℝ :=
  ∫ γ in γi..γf,
    ivpLagrangian c m V (deriv t1 γ) (x1 γ) (deriv x1 γ) (deriv t2 γ) (x2 γ) (deriv x2 γ)

/-- Definitional formula for `ivpAction`. -/
theorem ivpAction_def (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) :
    ivpAction c m V γi γf t1 x1 t2 x2 =
      ∫ γ in γi..γf,
        ivpLagrangian c m V (deriv t1 γ) (x1 γ) (deriv x1 γ) (deriv t2 γ) (x2 γ) (deriv x2 γ) := rfl

@[simp, grind =]
theorem ivpAction_same_branch (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ) (t x : ℝ → ℝ) :
    ivpAction c m V γi γf t x t x = 0 := by simp [ivpAction_def]

@[simp, grind =]
theorem ivpAction_same_endpoints (c m : ℝ) (V : ℝ → ℝ) (γ₀ : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) :
    ivpAction c m V γ₀ γ₀ t1 x1 t2 x2 = 0 := by simp [ivpAction_def]

private lemma continuous_bvpLagrangian_along (c m : ℝ) {V t x : ℝ → ℝ}
    (hV : Continuous V) (ht : ContDiff ℝ 1 t) (hx : ContDiff ℝ 1 x) :
    Continuous (fun γ ↦ bvpLagrangian c m V (deriv t γ) (x γ) (deriv x γ)) := by
  have hg : Continuous (fun γ ↦ effectiveMetricG00 c m V (x γ)) := by
    change Continuous (fun γ ↦ c ^ 2 + 2 * V (x γ) / m)
    exact continuous_const.add ((continuous_const.mul (hV.comp hx.continuous)).div_const m)
  exact continuous_const.mul
    ((hg.mul ((ht.continuous_deriv le_rfl).pow 2)).sub ((hx.continuous_deriv le_rfl).pow 2))

/-- For $C^1$ forward and backward trajectories and continuous potential $V$, `ivpAction` splits as
the difference `bvpAction ... t1 x1 - bvpAction ... t2 x2`. -/
theorem ivpAction_eq_sub_bvpAction (c m : ℝ) {V : ℝ → ℝ} (hV : Continuous V) (γi γf : ℝ)
    {t1 x1 t2 x2 : ℝ → ℝ} (ht1 : ContDiff ℝ 1 t1) (hx1 : ContDiff ℝ 1 x1)
    (ht2 : ContDiff ℝ 1 t2) (hx2 : ContDiff ℝ 1 x2) :
    ivpAction c m V γi γf t1 x1 t2 x2 =
      bvpAction c m V γi γf t1 x1 - bvpAction c m V γi γf t2 x2 := by
  rw [ivpAction_def, bvpAction_def, bvpAction_def]
  simp only [ivpLagrangian_def]
  exact intervalIntegral.integral_sub
    ((continuous_bvpLagrangian_along c m hV ht1 hx1).intervalIntegrable γi γf)
    ((continuous_bvpLagrangian_along c m hV ht2 hx2).intervalIntegrable γi γf)

@[simp]
theorem ivpAction_add_const_time_left (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 t2 x2 : ℝ → ℝ) (ct : ℝ) :
    ivpAction c m V γi γf (fun γ ↦ t1 γ + ct) x1 t2 x2 = ivpAction c m V γi γf t1 x1 t2 x2 := by
  simp [ivpAction_def, deriv_add_const]

@[simp]
theorem ivpAction_add_const_time_right (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 t2 x2 : ℝ → ℝ) (ct : ℝ) :
    ivpAction c m V γi γf t1 x1 (fun γ ↦ t2 γ + ct) x2 = ivpAction c m V γi γf t1 x1 t2 x2 := by
  simp [ivpAction_def, deriv_add_const]

/-- Manifest time-translation invariance of the doubled-DOF action `ivpAction` under simultaneous
constant shifts $t_1 \mapsto t_1 + c_t$, $t_2 \mapsto t_2 + c_t$. -/
theorem ivpAction_add_const_time (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 t2 x2 : ℝ → ℝ) (ct : ℝ) :
    ivpAction c m V γi γf (fun γ ↦ t1 γ + ct) x1 (fun γ ↦ t2 γ + ct) x2 =
      ivpAction c m V γi γf t1 x1 t2 x2 := by simp

private lemma hasDerivAt_bvpIntegrand_variation (c : ℝ) {m : ℝ} (hm : m ≠ 0) {V : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (tDot x₀ xDot δtDot δx₀ δxDot : ℝ) :
    HasDerivAt
      (fun ε ↦ bvpLagrangian c m V (tDot + ε * δtDot) (x₀ + ε * δx₀) (xDot + ε * δxDot))
      (continuumNoetherCharge c m V tDot x₀ * δtDot +
        deriv V x₀ / m * tDot ^ 2 * δx₀ - xDot * δxDot) 0 := by
  have hlin_x : HasDerivAt (fun ε : ℝ ↦ x₀ + ε * δx₀) δx₀ 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const δx₀).const_add x₀).congr_deriv (by ring)
  have hV_at : HasDerivAt V (deriv V (x₀ + (0 : ℝ) * δx₀)) (x₀ + (0 : ℝ) * δx₀) :=
    (hV.differentiable one_ne_zero _).hasDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ V (x₀ + ε * δx₀)) (deriv V x₀ * δx₀) 0 := by
    have hc : HasDerivAt (V ∘ fun ε : ℝ ↦ x₀ + ε * δx₀)
        (deriv V (x₀ + (0 : ℝ) * δx₀) * δx₀) 0 := hV_at.comp (0 : ℝ) hlin_x
    exact hc.congr_deriv (by simp)
  have hg : HasDerivAt (fun ε : ℝ ↦ effectiveMetricG00 c m V (x₀ + ε * δx₀))
      ((2 * (deriv V x₀ * δx₀)) / m) 0 :=
    (((hcomp.const_mul 2).div_const m).const_add (c ^ 2))
  have htd : HasDerivAt (fun ε : ℝ ↦ (tDot + ε * δtDot) ^ 2) (2 * tDot * δtDot) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ tDot + ε * δtDot) δtDot 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const δtDot).const_add tDot).congr_deriv (by ring)
    exact (hlin.pow 2).congr_deriv (by push_cast; ring)
  have hxd : HasDerivAt (fun ε : ℝ ↦ (xDot + ε * δxDot) ^ 2) (2 * xDot * δxDot) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ xDot + ε * δxDot) δxDot 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const δxDot).const_add xDot).congr_deriv (by ring)
    exact (hlin.pow 2).congr_deriv (by push_cast; ring)
  refine (((hg.mul htd).sub hxd).const_mul (2⁻¹)).congr_deriv ?_
  simp only [zero_mul, add_zero, continuumNoetherCharge_def]
  field_simp [hm]
  ring

/-- **Integration-by-parts first-variation formula for `bvpAction`.** For $m \neq 0$, a $C^1$
potential $V$, $C^2$ trajectory $(t, x)$, and $C^2$ variations $(\delta t, \delta x)$, the first
variation of $\mathcal{E}_{\mathrm{BVP}}(t + \varepsilon\,\delta t, x + \varepsilon\,\delta x)$ at
$\varepsilon = 0$ decomposes into endpoint boundary terms plus the interval integral of the
temporal and spatial Euler–Lagrange residuals paired with $(\delta t, \delta x)$. -/
theorem hasDerivAt_bvpAction_variation (c : ℝ) {m : ℝ} (hm : m ≠ 0) {V : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (γi γf : ℝ) {t x δt δx : ℝ → ℝ}
    (ht : ContDiff ℝ 2 t) (hx : ContDiff ℝ 2 x)
    (hδt : ContDiff ℝ 2 δt) (hδx : ContDiff ℝ 2 δx) :
    HasDerivAt
      (fun ε ↦ bvpAction c m V γi γf (fun γ ↦ t γ + ε * δt γ) (fun γ ↦ x γ + ε * δx γ))
      ((continuumNoetherCharge c m V (deriv t γf) (x γf) * δt γf -
          continuumNoetherCharge c m V (deriv t γi) (x γi) * δt γi) -
        (deriv x γf * δx γf - deriv x γi * δx γi) +
        ∫ γ in γi..γf,
          (temporalELResidual c m V t x γ * δt γ + spatialELResidual m V t x γ * δx γ)) 0 := by
  let F : ℝ → ℝ → ℝ := fun ε γ ↦ bvpLagrangian c m V
    (deriv t γ + ε * deriv δt γ) (x γ + ε * δx γ) (deriv x γ + ε * deriv δx γ)
  have hact_eq : (fun ε ↦ bvpAction c m V γi γf
      (fun γ ↦ t γ + ε * δt γ) (fun γ ↦ x γ + ε * δx γ)) = fun ε ↦ ∫ γ in γi..γf, F ε γ := by
    ext ε; rw [bvpAction_def]
    refine intervalIntegral.integral_congr fun γ _ ↦ ?_
    have hdt : deriv (fun s ↦ t s + ε * δt s) γ = deriv t γ + ε * deriv δt γ :=
      (((ht.differentiable (by simp) γ).hasDerivAt).add
        (((hδt.differentiable (by simp) γ).hasDerivAt).const_mul ε)).deriv
    have hdx : deriv (fun s ↦ x s + ε * δx s) γ = deriv x γ + ε * deriv δx γ :=
      (((hx.differentiable (by simp) γ).hasDerivAt).add
        (((hδx.differentiable (by simp) γ).hasDerivAt).const_mul ε)).deriv
    simp [F, hdt, hdx]
  rw [hact_eq]
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    have htd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv t p.2 + p.1 * deriv δt p.2) :=
      (ht.deriv'.comp contDiff_snd).add (contDiff_fst.mul (hδt.deriv'.comp contDiff_snd))
    have hxd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv x p.2 + p.1 * deriv δx p.2) :=
      (hx.deriv'.comp contDiff_snd).add (contDiff_fst.mul (hδx.deriv'.comp contDiff_snd))
    have hxp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ x p.2 + p.1 * δx p.2) :=
      ((hx.of_le (by norm_num)).comp contDiff_snd).add
        (contDiff_fst.mul ((hδx.of_le (by norm_num)).comp contDiff_snd))
    have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ effectiveMetricG00 c m V (x p.2 + p.1 * δx p.2)) :=
      contDiff_const.add ((contDiff_const.mul (hV.comp hxp)).div_const m)
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      2⁻¹ * (effectiveMetricG00 c m V (x p.2 + p.1 * δx p.2) *
        (deriv t p.2 + p.1 * deriv δt p.2) ^ 2 - (deriv x p.2 + p.1 * deriv δx p.2) ^ 2))
    exact contDiff_const.mul ((hg.mul (htd.pow 2)).sub (hxd.pow 2))
  have hpt : ∀ γ, fderiv ℝ (fun ε ↦ F ε γ) 0 1 =
      continuumNoetherCharge c m V (deriv t γ) (x γ) * deriv δt γ +
        deriv V (x γ) / m * deriv t γ ^ 2 * δx γ - deriv x γ * deriv δx γ := fun γ ↦ by
    rw [fderiv_apply_one_eq_deriv]
    exact (hasDerivAt_bvpIntegrand_variation c hm hV
      (deriv t γ) (x γ) (deriv x γ) (deriv δt γ) (δx γ) (deriv δx γ)).deriv
  set Q : ℝ → ℝ := fun s ↦ continuumNoetherCharge c m V (deriv t s) (x s)
  have hQ_cd : ContDiff ℝ 1 Q := contDiff_noetherTrajectory c m hV ht (hx.of_le (by norm_num))
  have hδt_cd : ContDiff ℝ 1 δt := hδt.of_le (by norm_num)
  have hxd_cd : ContDiff ℝ 1 (deriv x) := hx.deriv'
  have hδx_cd : ContDiff ℝ 1 δx := hδx.of_le (by norm_num)
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := γi) (b := γf) (x₀ := (0 : ℝ)) univ_mem hF_cd.contDiffOn
  have hderiv_raw : HasDerivAt (fun ε ↦ ∫ γ in γi..γf, F ε γ)
      (∫ γ in γi..γf, fderiv ℝ (fun ε ↦ F ε γ) 0 1) 0 := by
    have hd := hfderiv.hasDerivAt
    have heval : (∫ γ in γi..γf, fderiv ℝ (fun ε ↦ F ε γ) 0) 1 =
        ∫ γ in γi..γf, fderiv ℝ (fun ε ↦ F ε γ) 0 1 := by
      have hcont : Continuous (fun γ ↦ fderiv ℝ (fun ε ↦ F ε γ) 0) := by
        have hclm : (fun γ ↦ fderiv ℝ (fun ε ↦ F ε γ) 0) =
            fun γ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (fderiv ℝ (fun ε ↦ F ε γ) 0 1) := by
          funext γ; ext; simp
        rw [hclm]
        have hc1 : Continuous (fun γ ↦ fderiv ℝ (fun ε ↦ F ε γ) 0 1) := by
          simp_rw [hpt]
          exact ((hQ_cd.continuous.mul (hδt_cd.continuous_deriv le_rfl)).add
            (((((hV.continuous_deriv le_rfl).comp hx.continuous).div_const m).mul
              ((ht.continuous_deriv (by norm_num)).pow 2)).mul hδx.continuous)).sub
            (hxd_cd.continuous.mul (hδx_cd.continuous_deriv le_rfl))
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hc1
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
        (hcont.intervalIntegrable γi γf) |>.symm
    rwa [heval] at hd
  refine hderiv_raw.congr_deriv ?_
  simp_rw [hpt]
  have hibp_t := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := γi) (b := γf)
    (fun s _ ↦ (hQ_cd.differentiable one_ne_zero s).hasDerivAt)
    (fun s _ ↦ (hδt_cd.differentiable one_ne_zero s).hasDerivAt)
    ((hQ_cd.continuous_deriv le_rfl).intervalIntegrable γi γf)
    ((hδt_cd.continuous_deriv le_rfl).intervalIntegrable γi γf)
  have hibp_x := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := γi) (b := γf)
    (fun s _ ↦ (hxd_cd.differentiable one_ne_zero s).hasDerivAt)
    (fun s _ ↦ (hδx_cd.differentiable one_ne_zero s).hasDerivAt)
    ((hxd_cd.continuous_deriv le_rfl).intervalIntegrable γi γf)
    ((hδx_cd.continuous_deriv le_rfl).intervalIntegrable γi γf)
  have hint_Qdt : IntervalIntegrable (fun s ↦ Q s * deriv δt s) volume γi γf :=
    (hQ_cd.continuous.mul (hδt_cd.continuous_deriv le_rfl)).intervalIntegrable γi γf
  have hint_Vx : IntervalIntegrable
      (fun s ↦ deriv V (x s) / m * deriv t s ^ 2 * δx s) volume γi γf :=
    (((((hV.continuous_deriv le_rfl).comp hx.continuous).div_const m).mul
      ((ht.continuous_deriv (by norm_num)).pow 2)).mul hδx.continuous).intervalIntegrable γi γf
  have hint_xdx : IntervalIntegrable (fun s ↦ deriv x s * deriv δx s) volume γi γf :=
    (hxd_cd.continuous.mul (hδx_cd.continuous_deriv le_rfl)).intervalIntegrable γi γf
  have hint_dQt : IntervalIntegrable (fun s ↦ deriv Q s * δt s) volume γi γf :=
    ((hQ_cd.continuous_deriv le_rfl).mul hδt.continuous).intervalIntegrable γi γf
  have hint_ddx : IntervalIntegrable (fun s ↦ deriv (deriv x) s * δx s) volume γi γf :=
    ((hxd_cd.continuous_deriv le_rfl).mul hδx.continuous).intervalIntegrable γi γf
  rw [intervalIntegral.integral_sub (hint_Qdt.add hint_Vx) hint_xdx,
    intervalIntegral.integral_add hint_Qdt hint_Vx, hibp_t, hibp_x]
  have hint_tel : IntervalIntegrable
      (fun s ↦ temporalELResidual c m V t x s * δt s) volume γi γf := by
    have heq : (fun s ↦ temporalELResidual c m V t x s * δt s) =
        -(fun s ↦ deriv Q s * δt s) := by
      ext s; rw [temporalELResidual_def]; change -deriv Q s * δt s = -(deriv Q s * δt s); ring
    exact heq ▸ hint_dQt.neg
  have hint_sel : IntervalIntegrable
      (fun s ↦ spatialELResidual m V t x s * δx s) volume γi γf := by
    have heq : (fun s ↦ spatialELResidual m V t x s * δx s) =
        fun s ↦ deriv (deriv x) s * δx s + deriv V (x s) / m * deriv t s ^ 2 * δx s := by
      ext s; rw [spatialELResidual_def]; ring
    exact heq ▸ hint_ddx.add hint_Vx
  rw [intervalIntegral.integral_add hint_tel hint_sel]
  have htel_eq : (∫ γ in γi..γf, temporalELResidual c m V t x γ * δt γ) =
      -∫ γ in γi..γf, deriv Q γ * δt γ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun γ _ ↦ by rw [temporalELResidual_def]; ring
  have hsel_eq : (∫ γ in γi..γf, spatialELResidual m V t x γ * δx γ) =
      (∫ γ in γi..γf, deriv (deriv x) γ * δx γ) +
        ∫ γ in γi..γf, deriv V (x γ) / m * deriv t γ ^ 2 * δx γ := by
    rw [← intervalIntegral.integral_add hint_ddx hint_Vx]
    exact intervalIntegral.integral_congr fun γ _ ↦ by rw [spatialELResidual_def]; ring
  rw [htel_eq, hsel_eq]; ring

private lemma intervalIntegrable_elPairing (c m : ℝ) {V t x δt δx : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (ht : ContDiff ℝ 2 t) (hx : ContDiff ℝ 2 x)
    (hδt : ContDiff ℝ 2 δt) (hδx : ContDiff ℝ 2 δx) (γi γf : ℝ) :
    IntervalIntegrable
      (fun γ ↦ temporalELResidual c m V t x γ * δt γ + spatialELResidual m V t x γ * δx γ)
      volume γi γf := by
  have hc1 : Continuous (temporalELResidual c m V t x) := by
    rw [funext (temporalELResidual_def c m V t x)]
    exact ((contDiff_noetherTrajectory c m hV ht
      (hx.of_le (by norm_num))).continuous_deriv le_rfl).neg
  have hc2 : Continuous (spatialELResidual m V t x) := by
    rw [funext (spatialELResidual_def m V t x)]
    exact (hx.deriv'.continuous_deriv le_rfl).add
      ((((hV.continuous_deriv le_rfl).comp hx.continuous).div_const m).mul
        ((ht.continuous_deriv (by norm_num)).pow 2))
  exact ((hc1.mul hδt.continuous).add (hc2.mul hδx.continuous)).intervalIntegrable γi γf

/-- **Doubled-DOF endpoint boundary-cancellation formula.** When the forward and backward
trajectories satisfy $x_2(\gamma_f) = x_1(\gamma_f)$, $\dot t_2(\gamma_f) = \dot t_1(\gamma_f)$,
$\dot x_2(\gamma_f) = \dot x_1(\gamma_f)$ at $\gamma_f$, and the $C^2$ variations vanish at
$\gamma_i$ and match at $\gamma_f$, all boundary terms in the first variation of `ivpAction`
cancel identically. -/
theorem hasDerivAt_ivpAction_of_connecting (c : ℝ) {m : ℝ} (hm : m ≠ 0) {V : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (γi γf : ℝ)
    {t1 x1 t2 x2 δt1 δx1 δt2 δx2 : ℝ → ℝ}
    (ht1 : ContDiff ℝ 2 t1) (hx1 : ContDiff ℝ 2 x1)
    (ht2 : ContDiff ℝ 2 t2) (hx2 : ContDiff ℝ 2 x2)
    (hδt1 : ContDiff ℝ 2 δt1) (hδx1 : ContDiff ℝ 2 δx1)
    (hδt2 : ContDiff ℝ 2 δt2) (hδx2 : ContDiff ℝ 2 δx2)
    (hx_conn : x2 γf = x1 γf) (htDot_conn : deriv t2 γf = deriv t1 γf)
    (hxDot_conn : deriv x2 γf = deriv x1 γf)
    (hδt1_init : δt1 γi = 0) (hδt2_init : δt2 γi = 0)
    (hδx1_init : δx1 γi = 0) (hδx2_init : δx2 γi = 0)
    (hδt_conn : δt1 γf = δt2 γf) (hδx_conn : δx1 γf = δx2 γf) :
    HasDerivAt
      (fun ε ↦ ivpAction c m V γi γf
        (fun γ ↦ t1 γ + ε * δt1 γ) (fun γ ↦ x1 γ + ε * δx1 γ)
        (fun γ ↦ t2 γ + ε * δt2 γ) (fun γ ↦ x2 γ + ε * δx2 γ))
      (∫ γ in γi..γf,
        ((temporalELResidual c m V t1 x1 γ * δt1 γ + spatialELResidual m V t1 x1 γ * δx1 γ) -
          (temporalELResidual c m V t2 x2 γ * δt2 γ + spatialELResidual m V t2 x2 γ * δx2 γ)))
      0 := by
  have hsplit : (fun ε ↦ ivpAction c m V γi γf
      (fun γ ↦ t1 γ + ε * δt1 γ) (fun γ ↦ x1 γ + ε * δx1 γ)
      (fun γ ↦ t2 γ + ε * δt2 γ) (fun γ ↦ x2 γ + ε * δx2 γ)) =
      fun ε ↦ bvpAction c m V γi γf (fun γ ↦ t1 γ + ε * δt1 γ) (fun γ ↦ x1 γ + ε * δx1 γ) -
        bvpAction c m V γi γf (fun γ ↦ t2 γ + ε * δt2 γ) (fun γ ↦ x2 γ + ε * δx2 γ) := by
    ext ε
    exact ivpAction_eq_sub_bvpAction c m hV.continuous γi γf
      ((ht1.of_le (by norm_num)).add (contDiff_const.mul (hδt1.of_le (by norm_num))))
      ((hx1.of_le (by norm_num)).add (contDiff_const.mul (hδx1.of_le (by norm_num))))
      ((ht2.of_le (by norm_num)).add (contDiff_const.mul (hδt2.of_le (by norm_num))))
      ((hx2.of_le (by norm_num)).add (contDiff_const.mul (hδx2.of_le (by norm_num))))
  rw [hsplit]
  have hd1 := hasDerivAt_bvpAction_variation c hm hV γi γf ht1 hx1 hδt1 hδx1
  have hd2 := hasDerivAt_bvpAction_variation c hm hV γi γf ht2 hx2 hδt2 hδx2
  refine (hd1.sub hd2).congr_deriv ?_
  rw [intervalIntegral.integral_sub
      (intervalIntegrable_elPairing c m hV ht1 hx1 hδt1 hδx1 γi γf)
      (intervalIntegrable_elPairing c m hV ht2 hx2 hδt2 hδx2 γi γf),
    hx_conn, htDot_conn, hxDot_conn,
    hδt1_init, hδt2_init, hδx1_init, hδx2_init, hδt_conn, hδx_conn]
  ring

private lemma eqOn_zero_Icc_of_integral_mul_eq_zero {γi γf : ℝ} (hγ : γi < γf) {g : ℝ → ℝ}
    (hg : Continuous g)
    (hvan : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η γi = 0 → η γf = 0 →
      ∫ γ in γi..γf, g γ * η γ = 0) :
    ∀ γ ∈ Icc γi γf, g γ = 0 := by
  have hae : ∀ᵐ γ ∂volume, γ ∈ Ioo γi γf → g γ = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun φ hφ _ hφ_supp ↦ ?_
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hφi : φ γi = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφ_supp hmem).1.ne rfl
    have hφf : φ γf = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφ_supp hmem).2.ne' rfl
    have hint_eq : (∫ γ, φ γ • g γ) = ∫ γ in γi..γf, g γ * φ γ := by
      rw [intervalIntegral.integral_of_le hγ.le,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun γ hγ_out ↦ ?_]
      · exact setIntegral_congr_fun measurableSet_Ioc fun γ _ ↦ by rw [smul_eq_mul, mul_comm]
      · have hnot : γ ∉ tsupport φ := fun hmem ↦ hγ_out ⟨(hφ_supp hmem).1, (hφ_supp hmem).2.le⟩
        simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hint_eq]
    exact hvan φ hφ2 hφi hφf
  have heq_open : EqOn g 0 (Ioo γi γf) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr hae)
      isOpen_Ioo hg.continuousOn continuousOn_const
  have heq_closed : EqOn g 0 (Icc γi γf) :=
    heq_open.of_subset_closure hg.continuousOn continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hγ.ne ▸ Subset.rfl)
  exact fun γ hγ_mem ↦ heq_closed hγ_mem

/-- **Equivalence between physical-limit stationarity of `ivpAction` and the continuum geodesic
equations.** For $\gamma_i < \gamma_f$, $m \neq 0$, a $C^1$ potential $V$, and a $C^2$ trajectory
$(t, x)$, the first variation of `ivpAction` in the physical limit $t_1 = t_2 = t$, $x_1 = x_2 = x$
vanishes for all $C^2$ variations $(\delta t_1, \delta x_1, \delta t_2, \delta x_2)$ vanishing at
$\gamma_i$ and matching at $\gamma_f$ if and only if both `temporalELResidual` and
`spatialELResidual` vanish identically on $[\gamma_i, \gamma_f]$. -/
theorem ivpAction_physical_stationary_iff_geodesic (c : ℝ) {m : ℝ} (hm : m ≠ 0) {V : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) {γi γf : ℝ} (hγ : γi < γf) {t x : ℝ → ℝ}
    (ht : ContDiff ℝ 2 t) (hx : ContDiff ℝ 2 x) :
    (∀ δt1 δx1 δt2 δx2 : ℝ → ℝ,
        ContDiff ℝ 2 δt1 → ContDiff ℝ 2 δx1 → ContDiff ℝ 2 δt2 → ContDiff ℝ 2 δx2 →
        δt1 γi = 0 → δt2 γi = 0 → δx1 γi = 0 → δx2 γi = 0 →
        δt1 γf = δt2 γf → δx1 γf = δx2 γf →
        HasDerivAt
          (fun ε ↦ ivpAction c m V γi γf
            (fun γ ↦ t γ + ε * δt1 γ) (fun γ ↦ x γ + ε * δx1 γ)
            (fun γ ↦ t γ + ε * δt2 γ) (fun γ ↦ x γ + ε * δx2 γ)) 0 0) ↔
      (∀ γ ∈ Icc γi γf,
        temporalELResidual c m V t x γ = 0 ∧ spatialELResidual m V t x γ = 0) := by
  constructor
  · intro hstat
    have htel_cont : Continuous (temporalELResidual c m V t x) := by
      rw [funext (temporalELResidual_def c m V t x)]
      exact ((contDiff_noetherTrajectory c m hV ht
        (hx.of_le (by norm_num))).continuous_deriv le_rfl).neg
    have hsel_cont : Continuous (spatialELResidual m V t x) := by
      rw [funext (spatialELResidual_def m V t x)]
      exact (hx.deriv'.continuous_deriv le_rfl).add
        ((((hV.continuous_deriv le_rfl).comp hx.continuous).div_const m).mul
          ((ht.continuous_deriv (by norm_num)).pow 2))
    have htel_zero : ∀ γ ∈ Icc γi γf, temporalELResidual c m V t x γ = 0 := by
      refine eqOn_zero_Icc_of_integral_mul_eq_zero hγ htel_cont fun η hη hηi hηf ↦ ?_
      have h0 :=
        hstat η 0 0 0 hη contDiff_const contDiff_const contDiff_const hηi rfl rfl rfl hηf rfl
      have hd := hasDerivAt_ivpAction_of_connecting c hm hV γi γf ht hx ht hx
        hη contDiff_const contDiff_const contDiff_const rfl rfl rfl hηi rfl rfl rfl hηf rfl
      simpa using hd.unique h0
    have hsel_zero : ∀ γ ∈ Icc γi γf, spatialELResidual m V t x γ = 0 := by
      refine eqOn_zero_Icc_of_integral_mul_eq_zero hγ hsel_cont fun η hη hηi hηf ↦ ?_
      have h0 :=
        hstat 0 η 0 0 contDiff_const hη contDiff_const contDiff_const rfl rfl hηi rfl rfl hηf
      have hd := hasDerivAt_ivpAction_of_connecting c hm hV γi γf ht hx ht hx
        contDiff_const hη contDiff_const contDiff_const rfl rfl rfl rfl rfl hηi rfl rfl hηf
      simpa using hd.unique h0
    exact fun γ hγ_mem ↦ ⟨htel_zero γ hγ_mem, hsel_zero γ hγ_mem⟩
  · intro hEL δt1 δx1 δt2 δx2 hδt1 hδx1 hδt2 hδx2 hti1 hti2 hxi1 hxi2 htf hxf
    have hd := hasDerivAt_ivpAction_of_connecting c hm hV γi γf ht hx ht hx
      hδt1 hδx1 hδt2 hδx2 rfl rfl rfl hti1 hti2 hxi1 hxi2 htf hxf
    refine hd.congr_deriv ?_
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun γ hγ_mem ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hγ.le] at hγ_mem
    obtain ⟨htel, hsel⟩ := hEL γ hγ_mem
    simp [htel, hsel]

end DoubledDOFIVP

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Free-particle affine geodesic witness.** For $c = 1$, $m = 1$, $V = 0$, $\gamma_i = 0$,
$\gamma_f = 1$, and any initial data $(t_i, \dot t_i, x_i, \dot x_i)$, the affine world-line
$t(\gamma) = t_i + \dot t_i (\gamma - 0)$, $x(\gamma) = x_i + \dot x_i (\gamma - 0)$ is $C^2$,
realizes the prescribed initial data, satisfies both continuum Euler–Lagrange equations on $[0, 1]$,
is stationary for `ivpAction` in the physical limit under all admissible $C^2$ variations, and has
conserved Noether charge $\dot t_i$ throughout $[0, 1]$. -/
theorem free_particle_geodesic_witness (ti tDoti xi xDoti : ℝ) :
    let t : ℝ → ℝ := fun γ ↦ ti + tDoti * (γ - 0)
    let x : ℝ → ℝ := fun γ ↦ xi + xDoti * (γ - 0)
    ContDiff ℝ 2 t ∧ ContDiff ℝ 2 x ∧
      t 0 = ti ∧ deriv t 0 = tDoti ∧ x 0 = xi ∧ deriv x 0 = xDoti ∧
      (∀ γ ∈ Icc (0 : ℝ) 1,
        temporalELResidual 1 1 0 t x γ = 0 ∧ spatialELResidual 1 0 t x γ = 0) ∧
      (∀ δt1 δx1 δt2 δx2 : ℝ → ℝ,
        ContDiff ℝ 2 δt1 → ContDiff ℝ 2 δx1 → ContDiff ℝ 2 δt2 → ContDiff ℝ 2 δx2 →
        δt1 0 = 0 → δt2 0 = 0 → δx1 0 = 0 → δx2 0 = 0 →
        δt1 1 = δt2 1 → δx1 1 = δx2 1 →
        HasDerivAt
          (fun ε ↦ ivpAction 1 1 0 0 1
            (fun γ ↦ t γ + ε * δt1 γ) (fun γ ↦ x γ + ε * δx1 γ)
            (fun γ ↦ t γ + ε * δt2 γ) (fun γ ↦ x γ + ε * δx2 γ)) 0 0) ∧
      (∀ γ ∈ Icc (0 : ℝ) 1, continuumNoetherCharge 1 1 0 (deriv t γ) (x γ) = tDoti) := by
  intro t x
  have ht_cd : ContDiff ℝ 2 t :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hx_cd : ContDiff ℝ 2 x :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hdt : deriv t = fun _ ↦ tDoti := by
    ext γ
    exact ((((hasDerivAt_id γ).sub_const (0 : ℝ)).const_mul tDoti).const_add ti
      |>.congr_deriv (by ring)).deriv
  have hdx : deriv x = fun _ ↦ xDoti := by
    ext γ
    exact ((((hasDerivAt_id γ).sub_const (0 : ℝ)).const_mul xDoti).const_add xi
      |>.congr_deriv (by ring)).deriv
  have hEL : ∀ γ ∈ Icc (0 : ℝ) 1,
      temporalELResidual 1 1 0 t x γ = 0 ∧ spatialELResidual 1 0 t x γ = 0 := by
    intro γ _
    exact ⟨by rw [temporalELResidual_def]; simp [hdt],
      by rw [spatialELResidual_zero_potential, hdx]; simp⟩
  refine ⟨ht_cd, hx_cd, by simp [t], by simp [hdt], by simp [x], by simp [hdx], hEL, ?_, ?_⟩
  · exact (ivpAction_physical_stationary_iff_geodesic 1 one_ne_zero contDiff_const zero_lt_one
      ht_cd hx_cd).mpr hEL
  · intro γ _; simp [hdt]

/-- **Non-geodesic sharpness witness.** For a free particle ($V = 0$, $c = m = 1$,
$[\gamma_i, \gamma_f] = [0, 1]$), the accelerated trajectory $t(\gamma) = \gamma$,
$x(\gamma) = \frac{1}{2}\gamma^2$ has constant non-zero spatial Euler–Lagrange residual $1$, hence
is not stationary for `ivpAction` in the physical limit. -/
theorem quadratic_trajectory_not_stationary_witness :
    let t : ℝ → ℝ := fun γ ↦ γ
    let x : ℝ → ℝ := fun γ ↦ 2⁻¹ * γ ^ 2
    ¬ (∀ δt1 δx1 δt2 δx2 : ℝ → ℝ,
        ContDiff ℝ 2 δt1 → ContDiff ℝ 2 δx1 → ContDiff ℝ 2 δt2 → ContDiff ℝ 2 δx2 →
        δt1 0 = 0 → δt2 0 = 0 → δx1 0 = 0 → δx2 0 = 0 →
        δt1 1 = δt2 1 → δx1 1 = δx2 1 →
        HasDerivAt
          (fun ε ↦ ivpAction 1 1 0 0 1
            (fun γ ↦ t γ + ε * δt1 γ) (fun γ ↦ x γ + ε * δx1 γ)
            (fun γ ↦ t γ + ε * δt2 γ) (fun γ ↦ x γ + ε * δx2 γ)) 0 0) := by
  intro t x hstat
  have ht_cd : ContDiff ℝ 2 t := contDiff_id
  have hx_cd : ContDiff ℝ 2 x := contDiff_const.mul (contDiff_id.pow 2)
  have hEL := ((ivpAction_physical_stationary_iff_geodesic 1 one_ne_zero
    (V := (0 : ℝ → ℝ)) contDiff_const zero_lt_one ht_cd hx_cd).mp hstat (1 / 2)
    ⟨by norm_num, by norm_num⟩).2
  have hdx : deriv x = fun γ ↦ γ := by
    ext γ
    exact (((hasDerivAt_pow 2 γ).const_mul (2⁻¹)).congr_deriv (by ring)).deriv
  rw [spatialELResidual_zero_potential, hdx, deriv_id''] at hEL
  exact one_ne_zero hEL

end Witnesses

end

end Papers.arxiv_2312_09772
