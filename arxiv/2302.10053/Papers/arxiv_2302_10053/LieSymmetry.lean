module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes G. Borgqvist, Fredrik Ohlsson, Ruth E. Baker, "Energy translation symmetries and
dynamics of separable autonomous two-dimensional ODEs", arXiv:2302.10053 (v2),
https://arxiv.org/abs/2302.10053. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2302_10053.PlanarODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lie Point Symmetries, Canonical Coordinates, and Lifting in Two Dimensions

This module formalizes the time-domain and phase-plane prolonged Lie symmetry generators,
linearised symmetry conditions, canonical coordinates, the Ohlsson--Borgqvist--Baker lifting
condition (`eq:lifting_condition`), the universal time-translation symmetry $X = \partial_t$, and
first-integral chain-rule reductions from Sections 2.1, 2.2, and 4 of Borgqvist, Ohlsson, and
Baker (`arXiv:2302.10053v2`).

## Main declarations

* `Papers.«arxiv-2302.10053».timeTotalDeriv`,
  `Papers.«arxiv-2302.10053».timeProlongedInfinitesimal`,
  `Papers.«arxiv-2302.10053».timeProlongedInfinitesimalV`,
  `Papers.«arxiv-2302.10053».timeSymmetryResidual`,
  `Papers.«arxiv-2302.10053».timeSymmetryResidualV`,
  `Papers.«arxiv-2302.10053».IsTimeSymmetryJet`,
  `Papers.«arxiv-2302.10053».IsTimeDomainSymmetryAt`,
  `Papers.«arxiv-2302.10053».timeDirDeriv`: first prolongation and linearised symmetry
  conditions in the $(t, u, v)$ time domain.
* `Papers.«arxiv-2302.10053».isTimeSymmetryJet_timeTranslation`,
  `Papers.«arxiv-2302.10053».isTimeDomainSymmetryAt_timeTranslation`,
  `Papers.«arxiv-2302.10053».timeDirDeriv_timeTranslation_timeIndependent`,
  `Papers.«arxiv-2302.10053».isAutTwoStateSolAt_comp_add_right`: time-translation symmetry
  $X = \partial_t$ of autonomous planar systems.
* `Papers.«arxiv-2302.10053».phaseTotalDeriv`,
  `Papers.«arxiv-2302.10053».phaseProlongedInfinitesimal`,
  `Papers.«arxiv-2302.10053».phaseSymmetryResidual`,
  `Papers.«arxiv-2302.10053».IsPhaseSymmetryJet`,
  `Papers.«arxiv-2302.10053».IsPhasePlaneSymmetryAt`,
  `Papers.«arxiv-2302.10053».isPhasePlaneSymmetryAt_iff_phaseSymmetryResidual_eq_zero`:
  phase-plane first prolongation and linearised symmetry condition.
* `Papers.«arxiv-2302.10053».planarDirDeriv`,
  `Papers.«arxiv-2302.10053».IsCanonicalCoordPair`,
  `Papers.«arxiv-2302.10053».IsCanonicalCoordAt`,
  `Papers.«arxiv-2302.10053».canonicalShift`: planar directional derivative, canonical
  coordinates $(s, r)$, and canonical flow $\Gamma_{2, \varepsilon}(s, r) = (s + \varepsilon, r)$.
* `Papers.«arxiv-2302.10053».liftingRHS`,
  `Papers.«arxiv-2302.10053».IsLiftingJet`,
  `Papers.«arxiv-2302.10053».IsLiftingSolutionAt`,
  `Papers.«arxiv-2302.10053».lifted_generator_isTimeSymmetryJet_iff`,
  `Papers.«arxiv-2302.10053».isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt`:
  lifting PDE and full equivalence with the time-domain linearised symmetry conditions.
* `Papers.«arxiv-2302.10053».hasDerivAt_comp_firstIntegral_u`,
  `Papers.«arxiv-2302.10053».hasDerivAt_comp_firstIntegral_v`,
  `Papers.«arxiv-2302.10053».hasDerivAt_comp_firstIntegral`: chain-rule reductions of the lifting
  operator along first-integral coordinates.

## Source correspondence

* `eqn:sym_con_ODE`, `eqn:prolonged_vector_J5`, `eqn:prolonged_infinitessimals` ->
  `timeTotalDeriv`, `timeProlongedInfinitesimal`, `timeProlongedInfinitesimalV`,
  `timeSymmetryResidual`, `timeSymmetryResidualV`, `IsTimeSymmetryJet`,
  `IsTimeDomainSymmetryAt`
* `eq:sym_con_phase`, `eq:prolonged_vector_J3`, `eqn:sym_con_phase_comp` -> `phaseTotalDeriv`,
  `phaseProlongedInfinitesimal`, `phaseSymmetryResidual`, `IsPhaseSymmetryJet`,
  `IsPhasePlaneSymmetryAt`, `isPhasePlaneSymmetryAt_iff_phaseSymmetryResidual_eq_zero`
* `eq:symmetry_canonical` -> `planarDirDeriv`, `IsCanonicalCoordPair`, `IsCanonicalCoordAt`,
  `canonicalShift`, `canonicalShift_add`, `canonicalShift_zero`, `canonicalShift_neg_cancel`
* `eq:lifting_condition` -> `liftingRHS`, `IsLiftingJet`, `IsLiftingSolutionAt`,
  `timeSymmetryResidual_lifted_eq_zero_iff_isLiftingJet`,
  `lifted_generator_isTimeSymmetryJet_iff`,
  `isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt`
* Section 4 discussion claims -> `isTimeSymmetryJet_timeTranslation`,
  `isTimeDomainSymmetryAt_timeTranslation`, `isAutTwoStateSolAt_comp_add_right`

## Formalization notes

None for the general planar Lie symmetry and lifting theory in this module.
-/

public section

namespace Papers.arxiv_2302_10053

/-! ### 1. Time-Domain Prolongation and Symmetries -/

/-- Total time derivative $D_t f = \partial_t f + \dot{u} \partial_u f + \dot{v} \partial_v f$
evaluated at partial derivatives `(dt, du, dv)` and velocities `(u_dot, v_dot)`. -/
def timeTotalDeriv (dt du dv u_dot v_dot : ℝ) : ℝ :=
  dt + u_dot * du + v_dot * dv

theorem timeTotalDeriv_def (dt du dv u_dot v_dot : ℝ) :
    timeTotalDeriv dt du dv u_dot v_dot = dt + u_dot * du + v_dot * dv := by rfl

@[simp, grind =]
theorem timeTotalDeriv_apply (dt du dv u_dot v_dot : ℝ) :
    timeTotalDeriv dt du dv u_dot v_dot = dt + u_dot * du + v_dot * dv := by rfl

/-- First prolonged infinitesimal $\eta_u^{(1)} = D_t \eta_u - \dot{u} D_t \xi$ in the time
domain. -/
def timeProlongedInfinitesimal (dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot : ℝ) : ℝ :=
  timeTotalDeriv dt_η du_η dv_η u_dot v_dot - u_dot * timeTotalDeriv dt_ξ du_ξ dv_ξ u_dot v_dot

theorem timeProlongedInfinitesimal_def (dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot : ℝ) :
    timeProlongedInfinitesimal dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot =
      timeTotalDeriv dt_η du_η dv_η u_dot v_dot -
        u_dot * timeTotalDeriv dt_ξ du_ξ dv_ξ u_dot v_dot := by rfl

@[simp, grind =]
theorem timeProlongedInfinitesimal_apply (dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot : ℝ) :
    timeProlongedInfinitesimal dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot =
      timeTotalDeriv dt_η du_η dv_η u_dot v_dot -
        u_dot * timeTotalDeriv dt_ξ du_ξ dv_ξ u_dot v_dot := by rfl

/-- First prolonged infinitesimal $\eta_v^{(1)} = D_t \eta_v - \dot{v} D_t \xi$ for the $v$-state
component in the time domain. -/
def timeProlongedInfinitesimalV (dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot : ℝ) : ℝ :=
  timeTotalDeriv dt_η du_η dv_η u_dot v_dot - v_dot * timeTotalDeriv dt_ξ du_ξ dv_ξ u_dot v_dot

theorem timeProlongedInfinitesimalV_def (dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot : ℝ) :
    timeProlongedInfinitesimalV dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot =
      timeTotalDeriv dt_η du_η dv_η u_dot v_dot -
        v_dot * timeTotalDeriv dt_ξ du_ξ dv_ξ u_dot v_dot := by rfl

@[simp, grind =]
theorem timeProlongedInfinitesimalV_apply (dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot : ℝ) :
    timeProlongedInfinitesimalV dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot =
      timeTotalDeriv dt_η du_η dv_η u_dot v_dot -
        v_dot * timeTotalDeriv dt_ξ du_ξ dv_ξ u_dot v_dot := by rfl

/-- Coordinate-swap symmetry relating `timeProlongedInfinitesimalV` to
`timeProlongedInfinitesimal`. -/
theorem timeProlongedInfinitesimalV_eq_swap (dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot : ℝ) :
    timeProlongedInfinitesimalV dt_η du_η dv_η dt_ξ du_ξ dv_ξ u_dot v_dot =
      timeProlongedInfinitesimal dt_η dv_η du_η dt_ξ dv_ξ du_ξ v_dot u_dot := by
  simp only [timeProlongedInfinitesimalV_apply, timeProlongedInfinitesimal_apply,
    timeTotalDeriv_apply]
  ring

/-- Linearised time-domain symmetry residual
$X^{(1)}(\dot{u} - \omega_u)|_{\dot{u} = \omega_u, \dot{v} = \omega_v} =
\eta_u^{(1)} - (\eta_u \partial_u \omega_u + \eta_v \partial_v \omega_u)$. -/
def timeSymmetryResidual (ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω : ℝ) : ℝ :=
  timeProlongedInfinitesimal dt_η du_η dv_η dt_ξ du_ξ dv_ξ ω_u ω_v - (η_u * du_ω + η_v * dv_ω)

theorem timeSymmetryResidual_def
    (ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω : ℝ) :
    timeSymmetryResidual ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω =
      timeProlongedInfinitesimal dt_η du_η dv_η dt_ξ du_ξ dv_ξ ω_u ω_v -
        (η_u * du_ω + η_v * dv_ω) := by rfl

@[simp, grind =]
theorem timeSymmetryResidual_apply
    (ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω : ℝ) :
    timeSymmetryResidual ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω =
      timeProlongedInfinitesimal dt_η du_η dv_η dt_ξ du_ξ dv_ξ ω_u ω_v -
        (η_u * du_ω + η_v * dv_ω) := by rfl

/-- Linearised time-domain symmetry residual for the $v$-component
$X^{(1)}(\dot{v} - \omega_v)|_{\dot{u} = \omega_u, \dot{v} = \omega_v} =
\eta_v^{(1)} - (\eta_u \partial_u \omega_v + \eta_v \partial_v \omega_v)$. -/
def timeSymmetryResidualV (ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω : ℝ) : ℝ :=
  timeProlongedInfinitesimalV dt_η du_η dv_η dt_ξ du_ξ dv_ξ ω_u ω_v - (η_u * du_ω + η_v * dv_ω)

theorem timeSymmetryResidualV_def
    (ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω : ℝ) :
    timeSymmetryResidualV ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω =
      timeProlongedInfinitesimalV dt_η du_η dv_η dt_ξ du_ξ dv_ξ ω_u ω_v -
        (η_u * du_ω + η_v * dv_ω) := by rfl

@[simp, grind =]
theorem timeSymmetryResidualV_apply
    (ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω : ℝ) :
    timeSymmetryResidualV ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω =
      timeProlongedInfinitesimalV dt_η du_η dv_η dt_ξ du_ξ dv_ξ ω_u ω_v -
        (η_u * du_ω + η_v * dv_ω) := by rfl

/-- Coordinate-swap symmetry relating `timeSymmetryResidualV` to `timeSymmetryResidual`. -/
theorem timeSymmetryResidualV_eq_swap
    (ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω : ℝ) :
    timeSymmetryResidualV ω_u ω_v dt_η du_η dv_η dt_ξ du_ξ dv_ξ η_u η_v du_ω dv_ω =
      timeSymmetryResidual ω_v ω_u dt_η dv_η du_η dt_ξ dv_ξ du_ξ η_v η_u dv_ω du_ω := by
  simp only [timeSymmetryResidualV_apply, timeSymmetryResidual_apply,
    timeProlongedInfinitesimalV_apply, timeProlongedInfinitesimal_apply, timeTotalDeriv_apply]
  ring

/-- Jet-level pair of linearised time-domain symmetry conditions
$X^{(1)}(\dot{u} - \omega_u)|_{\dot{u}=\omega_u, \dot{v}=\omega_v} = 0$ and
$X^{(1)}(\dot{v} - \omega_v)|_{\dot{u}=\omega_u, \dot{v}=\omega_v} = 0$. -/
def IsTimeSymmetryJet
    (ω_u ω_v dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
      η_u η_v du_ωu dv_ωu du_ωv dv_ωv : ℝ) : Prop :=
  timeSymmetryResidual ω_u ω_v dt_ηu du_ηu dv_ηu dt_ξ du_ξ dv_ξ η_u η_v du_ωu dv_ωu = 0 ∧
    timeSymmetryResidualV ω_u ω_v dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ η_u η_v du_ωv dv_ωv = 0

theorem isTimeSymmetryJet_def
    (ω_u ω_v dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
      η_u η_v du_ωu dv_ωu du_ωv dv_ωv : ℝ) :
    IsTimeSymmetryJet ω_u ω_v dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
        η_u η_v du_ωu dv_ωu du_ωv dv_ωv =
      (timeSymmetryResidual ω_u ω_v dt_ηu du_ηu dv_ηu dt_ξ du_ξ dv_ξ η_u η_v du_ωu dv_ωu = 0 ∧
        timeSymmetryResidualV ω_u ω_v dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
          η_u η_v du_ωv dv_ωv = 0) := by rfl

@[simp, grind =]
theorem isTimeSymmetryJet_iff
    (ω_u ω_v dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
      η_u η_v du_ωu dv_ωu du_ωv dv_ωv : ℝ) :
    IsTimeSymmetryJet ω_u ω_v dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
        η_u η_v du_ωu dv_ωu du_ωv dv_ωv ↔
      timeSymmetryResidual ω_u ω_v dt_ηu du_ηu dv_ηu dt_ξ du_ξ dv_ξ η_u η_v du_ωu dv_ωu = 0 ∧
        timeSymmetryResidualV ω_u ω_v dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
          η_u η_v du_ωv dv_ωv = 0 := Iff.rfl

/-- Pointwise time-domain Lie point symmetry predicate for a generator
$X = \xi(t, u, v)\partial_t + \eta_u(t, u, v)\partial_u + \eta_v(t, u, v)\partial_v$ of the
autonomous system $(\omega_u, \omega_v)$ at $(t, u, v) \in M_3$. -/
def IsTimeDomainSymmetryAt (ω_u ω_v : ℝ → ℝ → ℝ) (ξ η_u η_v : ℝ → ℝ → ℝ → ℝ)
    (t u v : ℝ) : Prop :=
  ∃ dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ du_ωu dv_ωu du_ωv dv_ωv : ℝ,
    HasDerivAt (fun τ ↦ η_u τ u v) dt_ηu t ∧
    HasDerivAt (fun x ↦ η_u t x v) du_ηu u ∧
    HasDerivAt (fun y ↦ η_u t u y) dv_ηu v ∧
    HasDerivAt (fun τ ↦ η_v τ u v) dt_ηv t ∧
    HasDerivAt (fun x ↦ η_v t x v) du_ηv u ∧
    HasDerivAt (fun y ↦ η_v t u y) dv_ηv v ∧
    HasDerivAt (fun τ ↦ ξ τ u v) dt_ξ t ∧
    HasDerivAt (fun x ↦ ξ t x v) du_ξ u ∧
    HasDerivAt (fun y ↦ ξ t u y) dv_ξ v ∧
    HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
    HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
    HasDerivAt (fun x ↦ ω_v x v) du_ωv u ∧
    HasDerivAt (fun y ↦ ω_v u y) dv_ωv v ∧
    IsTimeSymmetryJet (ω_u u v) (ω_v u v)
      dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
      (η_u t u v) (η_v t u v) du_ωu dv_ωu du_ωv dv_ωv

theorem isTimeDomainSymmetryAt_def (ω_u ω_v : ℝ → ℝ → ℝ) (ξ η_u η_v : ℝ → ℝ → ℝ → ℝ)
    (t u v : ℝ) :
    IsTimeDomainSymmetryAt ω_u ω_v ξ η_u η_v t u v =
      ∃ dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ du_ωu dv_ωu du_ωv dv_ωv : ℝ,
        HasDerivAt (fun τ ↦ η_u τ u v) dt_ηu t ∧
        HasDerivAt (fun x ↦ η_u t x v) du_ηu u ∧
        HasDerivAt (fun y ↦ η_u t u y) dv_ηu v ∧
        HasDerivAt (fun τ ↦ η_v τ u v) dt_ηv t ∧
        HasDerivAt (fun x ↦ η_v t x v) du_ηv u ∧
        HasDerivAt (fun y ↦ η_v t u y) dv_ηv v ∧
        HasDerivAt (fun τ ↦ ξ τ u v) dt_ξ t ∧
        HasDerivAt (fun x ↦ ξ t x v) du_ξ u ∧
        HasDerivAt (fun y ↦ ξ t u y) dv_ξ v ∧
        HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
        HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
        HasDerivAt (fun x ↦ ω_v x v) du_ωv u ∧
        HasDerivAt (fun y ↦ ω_v u y) dv_ωv v ∧
        IsTimeSymmetryJet (ω_u u v) (ω_v u v)
          dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
          (η_u t u v) (η_v t u v) du_ωu dv_ωu du_ωv dv_ωv := by rfl

@[simp, grind =]
theorem isTimeDomainSymmetryAt_iff (ω_u ω_v : ℝ → ℝ → ℝ) (ξ η_u η_v : ℝ → ℝ → ℝ → ℝ)
    (t u v : ℝ) :
    IsTimeDomainSymmetryAt ω_u ω_v ξ η_u η_v t u v ↔
      ∃ dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ du_ωu dv_ωu du_ωv dv_ωv : ℝ,
        HasDerivAt (fun τ ↦ η_u τ u v) dt_ηu t ∧
        HasDerivAt (fun x ↦ η_u t x v) du_ηu u ∧
        HasDerivAt (fun y ↦ η_u t u y) dv_ηu v ∧
        HasDerivAt (fun τ ↦ η_v τ u v) dt_ηv t ∧
        HasDerivAt (fun x ↦ η_v t x v) du_ηv u ∧
        HasDerivAt (fun y ↦ η_v t u y) dv_ηv v ∧
        HasDerivAt (fun τ ↦ ξ τ u v) dt_ξ t ∧
        HasDerivAt (fun x ↦ ξ t x v) du_ξ u ∧
        HasDerivAt (fun y ↦ ξ t u y) dv_ξ v ∧
        HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
        HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
        HasDerivAt (fun x ↦ ω_v x v) du_ωv u ∧
        HasDerivAt (fun y ↦ ω_v u y) dv_ωv v ∧
        IsTimeSymmetryJet (ω_u u v) (ω_v u v)
          dt_ηu du_ηu dv_ηu dt_ηv du_ηv dv_ηv dt_ξ du_ξ dv_ξ
          (η_u t u v) (η_v t u v) du_ωu dv_ωu du_ωv dv_ωv := Iff.rfl

/-- The pure time-translation generator $X = \partial_t$ ($\xi = 1$, $\eta_u = 0$, $\eta_v = 0$)
satisfies the linearised time-domain symmetry conditions for every autonomous two-state ODE
system. -/
theorem isTimeSymmetryJet_timeTranslation (ω_u ω_v du_ωu dv_ωu du_ωv dv_ωv : ℝ) :
    IsTimeSymmetryJet ω_u ω_v 0 0 0 0 0 0 0 0 0 0 0 du_ωu dv_ωu du_ωv dv_ωv := by
  simp [IsTimeSymmetryJet]

/-- For any differentiable autonomous reaction fields $\omega_u, \omega_v$, the time-translation
vector field $X = \partial_t$ ($\xi = 1$, $\eta_u = 0$, $\eta_v = 0$) is a time-domain Lie point
symmetry at $(t, u, v)$. -/
theorem isTimeDomainSymmetryAt_timeTranslation {ω_u ω_v : ℝ → ℝ → ℝ}
    {t u v du_ωu dv_ωu du_ωv dv_ωv : ℝ}
    (hdu_ωu : HasDerivAt (fun x ↦ ω_u x v) du_ωu u)
    (hdv_ωu : HasDerivAt (fun y ↦ ω_u u y) dv_ωu v)
    (hdu_ωv : HasDerivAt (fun x ↦ ω_v x v) du_ωv u)
    (hdv_ωv : HasDerivAt (fun y ↦ ω_v u y) dv_ωv v) :
    IsTimeDomainSymmetryAt ω_u ω_v
      (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) t u v := by
  refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, du_ωu, dv_ωu, du_ωv, dv_ωv,
    hasDerivAt_const t (0 : ℝ), hasDerivAt_const u (0 : ℝ), hasDerivAt_const v (0 : ℝ),
    hasDerivAt_const t (0 : ℝ), hasDerivAt_const u (0 : ℝ), hasDerivAt_const v (0 : ℝ),
    hasDerivAt_const t (1 : ℝ), hasDerivAt_const u (1 : ℝ), hasDerivAt_const v (1 : ℝ),
    hdu_ωu, hdv_ωu, hdu_ωv, hdv_ωv, ?_⟩
  exact isTimeSymmetryJet_timeTranslation (ω_u u v) (ω_v u v) du_ωu dv_ωu du_ωv dv_ωv

/-- Directional derivative $X(f) = \xi \partial_t f + \eta_u \partial_u f + \eta_v \partial_v f$
of a function on the time domain $M_3$. -/
def timeDirDeriv (ξ η_u η_v dt_f du_f dv_f : ℝ) : ℝ :=
  ξ * dt_f + η_u * du_f + η_v * dv_f

theorem timeDirDeriv_def (ξ η_u η_v dt_f du_f dv_f : ℝ) :
    timeDirDeriv ξ η_u η_v dt_f du_f dv_f = ξ * dt_f + η_u * du_f + η_v * dv_f := by rfl

@[simp, grind =]
theorem timeDirDeriv_apply (ξ η_u η_v dt_f du_f dv_f : ℝ) :
    timeDirDeriv ξ η_u η_v dt_f du_f dv_f = ξ * dt_f + η_u * du_f + η_v * dv_f := by rfl

/-- The time-translation generator $X = \partial_t$ ($\xi = 1$, $\eta_u = 0$, $\eta_v = 0$)
annihilates any time-independent phase-plane function $H(u, v)$ ($\partial_t H = 0$). -/
theorem timeDirDeriv_timeTranslation_timeIndependent (du_H dv_H : ℝ) :
    timeDirDeriv 1 0 0 0 du_H dv_H = 0 := by
  simp

/-- Reparameterising an autonomous trajectory $(u(t), v(t))$ by a time translation
$t \mapsto t + \varepsilon$ yields another solution trajectory of the same autonomous ODE
system. -/
theorem isAutTwoStateSolAt_comp_add_right {ω_u ω_v : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {t ε : ℝ}
    (hsol : IsAutTwoStateSolAt ω_u ω_v u v (t + ε)) :
    IsAutTwoStateSolAt ω_u ω_v (fun τ ↦ u (τ + ε)) (fun τ ↦ v (τ + ε)) t := by
  rw [isAutTwoStateSolAt_iff] at hsol ⊢
  rcases hsol with ⟨hu, hv⟩
  have hshift : HasDerivAt (fun τ ↦ τ + ε) 1 t := (hasDerivAt_id t).add_const ε
  have hu' : HasDerivAt (fun τ ↦ u (τ + ε)) (ω_u (u (t + ε)) (v (t + ε)) * 1) t :=
    hu.comp t hshift
  have hv' : HasDerivAt (fun τ ↦ v (τ + ε)) (ω_v (u (t + ε)) (v (t + ε)) * 1) t :=
    hv.comp t hshift
  rw [mul_one] at hu' hv'
  exact ⟨hu', hv'⟩

/-! ### 2. Phase-Plane Symmetries, Canonical Coordinates, and Lifting -/

/-- Total phase-plane derivative $D_u f = \partial_u f + v' \partial_v f$. -/
def phaseTotalDeriv (du dv v_prime : ℝ) : ℝ :=
  du + v_prime * dv

theorem phaseTotalDeriv_def (du dv v_prime : ℝ) :
    phaseTotalDeriv du dv v_prime = du + v_prime * dv := by rfl

@[simp, grind =]
theorem phaseTotalDeriv_apply (du dv v_prime : ℝ) :
    phaseTotalDeriv du dv v_prime = du + v_prime * dv := by rfl

/-- First prolonged phase-plane infinitesimal $\zeta_v^{(1)} = D_u \zeta_v - v' D_u \zeta_u$. -/
def phaseProlongedInfinitesimal (du_ζv dv_ζv du_ζu dv_ζu v_prime : ℝ) : ℝ :=
  phaseTotalDeriv du_ζv dv_ζv v_prime - v_prime * phaseTotalDeriv du_ζu dv_ζu v_prime

theorem phaseProlongedInfinitesimal_def (du_ζv dv_ζv du_ζu dv_ζu v_prime : ℝ) :
    phaseProlongedInfinitesimal du_ζv dv_ζv du_ζu dv_ζu v_prime =
      phaseTotalDeriv du_ζv dv_ζv v_prime -
        v_prime * phaseTotalDeriv du_ζu dv_ζu v_prime := by rfl

@[simp, grind =]
theorem phaseProlongedInfinitesimal_apply (du_ζv dv_ζv du_ζu dv_ζu v_prime : ℝ) :
    phaseProlongedInfinitesimal du_ζv dv_ζv du_ζu dv_ζu v_prime =
      phaseTotalDeriv du_ζv dv_ζv v_prime -
        v_prime * phaseTotalDeriv du_ζu dv_ζu v_prime := by rfl

/-- Linearised phase-plane symmetry residual
$Y^{(1)}(v' - \Omega)|_{v' = \Omega} =
\zeta_v^{(1)}|_{v' = \Omega} - (\zeta_u \partial_u \Omega + \zeta_v \partial_v \Omega)$. -/
def phaseSymmetryResidual (Ω du_ζv dv_ζv du_ζu dv_ζu ζ_u ζ_v du_Ω dv_Ω : ℝ) : ℝ :=
  phaseProlongedInfinitesimal du_ζv dv_ζv du_ζu dv_ζu Ω - (ζ_u * du_Ω + ζ_v * dv_Ω)

theorem phaseSymmetryResidual_def (Ω du_ζv dv_ζv du_ζu dv_ζu ζ_u ζ_v du_Ω dv_Ω : ℝ) :
    phaseSymmetryResidual Ω du_ζv dv_ζv du_ζu dv_ζu ζ_u ζ_v du_Ω dv_Ω =
      phaseProlongedInfinitesimal du_ζv dv_ζv du_ζu dv_ζu Ω -
        (ζ_u * du_Ω + ζ_v * dv_Ω) := by rfl

@[simp, grind =]
theorem phaseSymmetryResidual_apply (Ω du_ζv dv_ζv du_ζu dv_ζu ζ_u ζ_v du_Ω dv_Ω : ℝ) :
    phaseSymmetryResidual Ω du_ζv dv_ζv du_ζu dv_ζu ζ_u ζ_v du_Ω dv_Ω =
      phaseProlongedInfinitesimal du_ζv dv_ζv du_ζu dv_ζu Ω -
        (ζ_u * du_Ω + ζ_v * dv_Ω) := by rfl

/-- Cleared-denominator component form of the linearised phase-plane symmetry condition:
$$\omega_u \bigl((\omega_u \partial_u + \omega_v \partial_v)\zeta_v -
  (\zeta_u \partial_u + \zeta_v \partial_v)\omega_v\bigr) =
  \omega_v \bigl((\omega_u \partial_u + \omega_v \partial_v)\zeta_u -
  (\zeta_u \partial_u + \zeta_v \partial_v)\omega_u\bigr).$$ -/
def IsPhaseSymmetryJet
    (ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ) : Prop :=
  ω_u * ((ω_u * du_ζv + ω_v * dv_ζv) - (ζ_u * du_ωv + ζ_v * dv_ωv)) =
    ω_v * ((ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu))

theorem isPhaseSymmetryJet_def
    (ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ) :
    IsPhaseSymmetryJet ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv
        du_ωu dv_ωu du_ωv dv_ωv =
      (ω_u * ((ω_u * du_ζv + ω_v * dv_ζv) - (ζ_u * du_ωv + ζ_v * dv_ωv)) =
        ω_v * ((ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu))) := by rfl

@[simp, grind =]
theorem isPhaseSymmetryJet_iff
    (ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ) :
    IsPhaseSymmetryJet ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv
        du_ωu dv_ωu du_ωv dv_ωv ↔
      ω_u * ((ω_u * du_ζv + ω_v * dv_ζv) - (ζ_u * du_ωv + ζ_v * dv_ωv)) =
        ω_v * ((ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu)) := Iff.rfl

/-- Algebraic clearing of denominators relating `phaseSymmetryResidual` for
$\Omega = \omega_v / \omega_u$ to `IsPhaseSymmetryJet`. -/
theorem mul_sq_phaseSymmetryResidual_eq
    {ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ}
    (hωu : ω_u ≠ 0) :
    ω_u ^ 2 *
      phaseSymmetryResidual (ω_v / ω_u) du_ζv dv_ζv du_ζu dv_ζu ζ_u ζ_v
        ((du_ωv * ω_u - ω_v * du_ωu) / ω_u ^ 2)
        ((dv_ωv * ω_u - ω_v * dv_ωu) / ω_u ^ 2) =
      ω_u * ((ω_u * du_ζv + ω_v * dv_ζv) - (ζ_u * du_ωv + ζ_v * dv_ωv)) -
        ω_v * ((ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu)) := by
  simp only [phaseSymmetryResidual_apply, phaseProlongedInfinitesimal_apply, phaseTotalDeriv_apply]
  field_simp [hωu]
  ring

/-- Equivalence between `phaseSymmetryResidual = 0` and `IsPhaseSymmetryJet` when
$\omega_u \neq 0$ and $\Omega = \omega_v / \omega_u$. -/
theorem phaseSymmetryResidual_eq_zero_iff_isPhaseSymmetryJet
    {ω_u ω_v Ω ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv du_Ω dv_Ω : ℝ}
    (hωu : ω_u ≠ 0) (hΩ : Ω = ω_v / ω_u)
    (hdu_Ω : du_Ω = (du_ωv * ω_u - ω_v * du_ωu) / ω_u ^ 2)
    (hdv_Ω : dv_Ω = (dv_ωv * ω_u - ω_v * dv_ωu) / ω_u ^ 2) :
    phaseSymmetryResidual Ω du_ζv dv_ζv du_ζu dv_ζu ζ_u ζ_v du_Ω dv_Ω = 0 ↔
      IsPhaseSymmetryJet ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv
        du_ωu dv_ωu du_ωv dv_ωv := by
  subst hΩ hdu_Ω hdv_Ω
  have hsq : ω_u ^ 2 ≠ 0 := pow_ne_zero 2 hωu
  rw [← mul_eq_zero_iff_left hsq, mul_sq_phaseSymmetryResidual_eq hωu, sub_eq_zero,
    isPhaseSymmetryJet_iff]

/-- Pointwise phase-plane Lie point symmetry predicate for a planar generator
$Y = \zeta_u(u, v)\partial_u + \zeta_v(u, v)\partial_v$ of the autonomous system
$(\omega_u, \omega_v)$ at $(u, v) \in M_2$. -/
def IsPhasePlaneSymmetryAt (ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ,
    HasDerivAt (fun x ↦ ζ_u x v) du_ζu u ∧
    HasDerivAt (fun y ↦ ζ_u u y) dv_ζu v ∧
    HasDerivAt (fun x ↦ ζ_v x v) du_ζv u ∧
    HasDerivAt (fun y ↦ ζ_v u y) dv_ζv v ∧
    HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
    HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
    HasDerivAt (fun x ↦ ω_v x v) du_ωv u ∧
    HasDerivAt (fun y ↦ ω_v u y) dv_ωv v ∧
    IsPhaseSymmetryJet (ω_u u v) (ω_v u v) (ζ_u u v) (ζ_v u v)
      du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv

theorem isPhasePlaneSymmetryAt_def (ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ) (u v : ℝ) :
    IsPhasePlaneSymmetryAt ω_u ω_v ζ_u ζ_v u v =
      ∃ du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ,
        HasDerivAt (fun x ↦ ζ_u x v) du_ζu u ∧
        HasDerivAt (fun y ↦ ζ_u u y) dv_ζu v ∧
        HasDerivAt (fun x ↦ ζ_v x v) du_ζv u ∧
        HasDerivAt (fun y ↦ ζ_v u y) dv_ζv v ∧
        HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
        HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
        HasDerivAt (fun x ↦ ω_v x v) du_ωv u ∧
        HasDerivAt (fun y ↦ ω_v u y) dv_ωv v ∧
        IsPhaseSymmetryJet (ω_u u v) (ω_v u v) (ζ_u u v) (ζ_v u v)
          du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv := by rfl

@[simp, grind =]
theorem isPhasePlaneSymmetryAt_iff (ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ) (u v : ℝ) :
    IsPhasePlaneSymmetryAt ω_u ω_v ζ_u ζ_v u v ↔
      ∃ du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ,
        HasDerivAt (fun x ↦ ζ_u x v) du_ζu u ∧
        HasDerivAt (fun y ↦ ζ_u u y) dv_ζu v ∧
        HasDerivAt (fun x ↦ ζ_v x v) du_ζv u ∧
        HasDerivAt (fun y ↦ ζ_v u y) dv_ζv v ∧
        HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
        HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
        HasDerivAt (fun x ↦ ω_v x v) du_ωv u ∧
        HasDerivAt (fun y ↦ ω_v u y) dv_ωv v ∧
        IsPhaseSymmetryJet (ω_u u v) (ω_v u v) (ζ_u u v) (ζ_v u v)
          du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv := Iff.rfl

/-- Function-level equivalence between `IsPhasePlaneSymmetryAt` and vanishing of
$Y^{(1)}(v' - \Omega)|_{v' = \Omega}$ when $\omega_u(u, v) \neq 0$ and partial derivatives of
$\zeta_u, \zeta_v, \omega_u, \omega_v$ exist. -/
theorem isPhasePlaneSymmetryAt_iff_phaseSymmetryResidual_eq_zero
    {ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ} {u v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ}
    (hωu : ω_u u v ≠ 0)
    (hdu_ζu : HasDerivAt (fun x ↦ ζ_u x v) du_ζu u)
    (hdv_ζu : HasDerivAt (fun y ↦ ζ_u u y) dv_ζu v)
    (hdu_ζv : HasDerivAt (fun x ↦ ζ_v x v) du_ζv u)
    (hdv_ζv : HasDerivAt (fun y ↦ ζ_v u y) dv_ζv v)
    (hdu_ωu : HasDerivAt (fun x ↦ ω_u x v) du_ωu u)
    (hdv_ωu : HasDerivAt (fun y ↦ ω_u u y) dv_ωu v)
    (hdu_ωv : HasDerivAt (fun x ↦ ω_v x v) du_ωv u)
    (hdv_ωv : HasDerivAt (fun y ↦ ω_v u y) dv_ωv v) :
    IsPhasePlaneSymmetryAt ω_u ω_v ζ_u ζ_v u v ↔
      phaseSymmetryResidual (phasePlaneSlope ω_u ω_v u v)
        du_ζv dv_ζv du_ζu dv_ζu (ζ_u u v) (ζ_v u v)
        (deriv (fun x ↦ phasePlaneSlope ω_u ω_v x v) u)
        (deriv (fun y ↦ phasePlaneSlope ω_u ω_v u y) v) = 0 := by
  have hdu_Ω : HasDerivAt (fun x ↦ phasePlaneSlope ω_u ω_v x v)
      ((du_ωv * ω_u u v - ω_v u v * du_ωu) / (ω_u u v) ^ 2) u := by
    simpa only [phasePlaneSlope_apply] using hdu_ωv.fun_div hdu_ωu hωu
  have hdv_Ω : HasDerivAt (fun y ↦ phasePlaneSlope ω_u ω_v u y)
      ((dv_ωv * ω_u u v - ω_v u v * dv_ωu) / (ω_u u v) ^ 2) v := by
    simpa only [phasePlaneSlope_apply] using hdv_ωv.fun_div hdv_ωu hωu
  rw [phaseSymmetryResidual_eq_zero_iff_isPhaseSymmetryJet
    hωu (phasePlaneSlope_apply _ _ u v) hdu_Ω.deriv hdv_Ω.deriv]
  constructor
  · rintro ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄, hsat⟩
    rw [ha₁.unique hdu_ζu, ha₂.unique hdv_ζu, ha₃.unique hdu_ζv, ha₄.unique hdv_ζv,
      hb₁.unique hdu_ωu, hb₂.unique hdv_ωu, hb₃.unique hdu_ωv, hb₄.unique hdv_ωv] at hsat
    exact hsat
  · intro hsat
    exact ⟨du_ζu, dv_ζu, du_ζv, dv_ζv, du_ωu, dv_ωu, du_ωv, dv_ωv,
      hdu_ζu, hdv_ζu, hdu_ζv, hdv_ζv, hdu_ωu, hdv_ωu, hdu_ωv, hdv_ωv, hsat⟩

/-- Swapping the roles of the dependent and independent phase-plane coordinates
$(u, v) \leftrightarrow (v, u)$ preserves the cleared-denominator linearised symmetry condition
`IsPhaseSymmetryJet`. -/
theorem isPhaseSymmetryJet_swap
    {ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ} :
    IsPhaseSymmetryJet ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv ↔
      IsPhaseSymmetryJet ω_v ω_u ζ_v ζ_u dv_ζv du_ζv dv_ζu du_ζu
        dv_ωv du_ωv dv_ωu du_ωu := by
  simp only [isPhaseSymmetryJet_iff]
  constructor <;> intro h <;> linarith

/-- Coordinate-reparameterisation invariance of phase-plane Lie symmetries: $Y = \zeta_u\partial_u +
\zeta_v\partial_v$ is a symmetry of $(\omega_u, \omega_v)$ at $(u, v)$ iff its $(v, u)$-swap is a
symmetry at $(v, u)$. -/
theorem isPhasePlaneSymmetryAt_swap {ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ} {u v : ℝ} :
    IsPhasePlaneSymmetryAt ω_u ω_v ζ_u ζ_v u v ↔
      IsPhasePlaneSymmetryAt (fun y x ↦ ω_v x y) (fun y x ↦ ω_u x y)
        (fun y x ↦ ζ_v x y) (fun y x ↦ ζ_u x y) v u := by
  simp only [isPhasePlaneSymmetryAt_iff]
  constructor
  · rintro ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄, hsat⟩
    exact ⟨a₄, a₃, a₂, a₁, b₄, b₃, b₂, b₁,
      ha₄, ha₃, ha₂, ha₁, hb₄, hb₃, hb₂, hb₁, isPhaseSymmetryJet_swap.mp hsat⟩
  · rintro ⟨a₄, a₃, a₂, a₁, b₄, b₃, b₂, b₁, ha₄, ha₃, ha₂, ha₁, hb₄, hb₃, hb₂, hb₁, hsat⟩
    exact ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄,
      ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄, isPhaseSymmetryJet_swap.mpr hsat⟩

/-- Planar directional derivative $Y(f) = \zeta_u \partial_u f + \zeta_v \partial_v f$ of a
phase-plane function $f(u, v)$ along $Y = \zeta_u \partial_u + \zeta_v \partial_v$. -/
def planarDirDeriv (ζ_u ζ_v du_f dv_f : ℝ) : ℝ :=
  ζ_u * du_f + ζ_v * dv_f

theorem planarDirDeriv_def (ζ_u ζ_v du_f dv_f : ℝ) :
    planarDirDeriv ζ_u ζ_v du_f dv_f = ζ_u * du_f + ζ_v * dv_f := by rfl

@[simp, grind =]
theorem planarDirDeriv_apply (ζ_u ζ_v du_f dv_f : ℝ) :
    planarDirDeriv ζ_u ζ_v du_f dv_f = ζ_u * du_f + ζ_v * dv_f := by rfl

/-- Canonical coordinate condition $Y(s) = 1$ and $Y(r) = 0$ at partial derivatives. -/
def IsCanonicalCoordPair (ζ_u ζ_v du_s dv_s du_r dv_r : ℝ) : Prop :=
  planarDirDeriv ζ_u ζ_v du_s dv_s = 1 ∧ planarDirDeriv ζ_u ζ_v du_r dv_r = 0

theorem isCanonicalCoordPair_def (ζ_u ζ_v du_s dv_s du_r dv_r : ℝ) :
    IsCanonicalCoordPair ζ_u ζ_v du_s dv_s du_r dv_r =
      (planarDirDeriv ζ_u ζ_v du_s dv_s = 1 ∧ planarDirDeriv ζ_u ζ_v du_r dv_r = 0) := by rfl

@[simp, grind =]
theorem isCanonicalCoordPair_iff (ζ_u ζ_v du_s dv_s du_r dv_r : ℝ) :
    IsCanonicalCoordPair ζ_u ζ_v du_s dv_s du_r dv_r ↔
      planarDirDeriv ζ_u ζ_v du_s dv_s = 1 ∧ planarDirDeriv ζ_u ζ_v du_r dv_r = 0 := Iff.rfl

/-- Function-level canonical coordinate condition $Y(s) = 1$, $Y(r) = 0$ at $(u, v) \in M_2$
for coordinate functions $s, r : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def IsCanonicalCoordAt (ζ_u ζ_v s r : ℝ → ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ du_s dv_s du_r dv_r : ℝ,
    HasDerivAt (fun x ↦ s x v) du_s u ∧
    HasDerivAt (fun y ↦ s u y) dv_s v ∧
    HasDerivAt (fun x ↦ r x v) du_r u ∧
    HasDerivAt (fun y ↦ r u y) dv_r v ∧
    IsCanonicalCoordPair (ζ_u u v) (ζ_v u v) du_s dv_s du_r dv_r

theorem isCanonicalCoordAt_def (ζ_u ζ_v s r : ℝ → ℝ → ℝ) (u v : ℝ) :
    IsCanonicalCoordAt ζ_u ζ_v s r u v =
      ∃ du_s dv_s du_r dv_r : ℝ,
        HasDerivAt (fun x ↦ s x v) du_s u ∧
        HasDerivAt (fun y ↦ s u y) dv_s v ∧
        HasDerivAt (fun x ↦ r x v) du_r u ∧
        HasDerivAt (fun y ↦ r u y) dv_r v ∧
        IsCanonicalCoordPair (ζ_u u v) (ζ_v u v) du_s dv_s du_r dv_r := by rfl

@[simp, grind =]
theorem isCanonicalCoordAt_iff (ζ_u ζ_v s r : ℝ → ℝ → ℝ) (u v : ℝ) :
    IsCanonicalCoordAt ζ_u ζ_v s r u v ↔
      ∃ du_s dv_s du_r dv_r : ℝ,
        HasDerivAt (fun x ↦ s x v) du_s u ∧
        HasDerivAt (fun y ↦ s u y) dv_s v ∧
        HasDerivAt (fun x ↦ r x v) du_r u ∧
        HasDerivAt (fun y ↦ r u y) dv_r v ∧
        IsCanonicalCoordPair (ζ_u u v) (ζ_v u v) du_s dv_s du_r dv_r := Iff.rfl

/-- The one-parameter canonical coordinate transformation
$\Gamma_{2, \varepsilon}(s, r) = (s + \varepsilon, r)$. -/
def canonicalShift (ε : ℝ) (sr : ℝ × ℝ) : ℝ × ℝ :=
  (sr.1 + ε, sr.2)

theorem canonicalShift_def (ε : ℝ) (sr : ℝ × ℝ) :
    canonicalShift ε sr = (sr.1 + ε, sr.2) := by rfl

@[simp, grind =]
theorem canonicalShift_apply (ε : ℝ) (sr : ℝ × ℝ) :
    canonicalShift ε sr = (sr.1 + ε, sr.2) := by rfl

@[grind =]
theorem canonicalShift_fst (ε : ℝ) (sr : ℝ × ℝ) :
    (canonicalShift ε sr).1 = sr.1 + ε := by rfl

@[grind =]
theorem canonicalShift_snd (ε : ℝ) (sr : ℝ × ℝ) :
    (canonicalShift ε sr).2 = sr.2 := by rfl

/-- One-parameter additive group law
$\Gamma_{2, \varepsilon_1 + \varepsilon_2} =
\Gamma_{2, \varepsilon_1} \circ \Gamma_{2, \varepsilon_2}$. -/
theorem canonicalShift_add (ε₁ ε₂ : ℝ) (sr : ℝ × ℝ) :
    canonicalShift (ε₁ + ε₂) sr = canonicalShift ε₁ (canonicalShift ε₂ sr) := by
  ext
  · simp [add_comm, add_left_comm]
  · rfl

/-- Identity action $\Gamma_{2, 0}(s, r) = (s, r)$ at $\varepsilon = 0$. -/
theorem canonicalShift_zero (sr : ℝ × ℝ) :
    canonicalShift 0 sr = sr := by
  ext <;> simp

/-- Inverse action $\Gamma_{2, -\varepsilon}(\Gamma_{2, \varepsilon}(s, r)) = (s, r)$. -/
theorem canonicalShift_neg_cancel (ε : ℝ) (sr : ℝ × ℝ) :
    canonicalShift (-ε) (canonicalShift ε sr) = sr := by
  rw [← canonicalShift_add, neg_add_cancel, canonicalShift_zero]

/-- Right-hand side of the Ohlsson et al. lifting condition:
$$\frac{1}{\omega_u}\bigl((\omega_u \partial_u + \omega_v \partial_v)\zeta_u -
  (\zeta_u \partial_u + \zeta_v \partial_v)\omega_u\bigr).$$ -/
noncomputable def liftingRHS (ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu : ℝ) : ℝ :=
  (1 / ω_u) * ((ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu))

theorem liftingRHS_def (ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu : ℝ) :
    liftingRHS ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu =
      (1 / ω_u) * ((ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu)) := by rfl

@[simp, grind =]
theorem liftingRHS_apply (ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu : ℝ) :
    liftingRHS ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu =
      (1 / ω_u) * ((ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu)) := by rfl

/-- The Ohlsson et al. lifting condition
$$\partial_t \xi + \omega_u \partial_u \xi + \omega_v \partial_v \xi =
  \frac{1}{\omega_u}\bigl((\omega_u \partial_u + \omega_v \partial_v)\zeta_u -
  (\zeta_u \partial_u + \zeta_v \partial_v)\omega_u\bigr)$$
at scalar partial derivatives. -/
def IsLiftingJet
    (ω_u ω_v dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu : ℝ) : Prop :=
  dt_ξ + ω_u * du_ξ + ω_v * dv_ξ = liftingRHS ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu

theorem isLiftingJet_def
    (ω_u ω_v dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu : ℝ) :
    IsLiftingJet ω_u ω_v dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu =
      (dt_ξ + ω_u * du_ξ + ω_v * dv_ξ =
        liftingRHS ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu) := by rfl

@[simp, grind =]
theorem isLiftingJet_iff
    (ω_u ω_v dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu : ℝ) :
    IsLiftingJet ω_u ω_v dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu ↔
      dt_ξ + ω_u * du_ξ + ω_v * dv_ξ =
        liftingRHS ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu := Iff.rfl

/-- Function-level predicate stating that $\omega_u(u, v) \neq 0$ and $\xi(t, u, v)$ solves the
lifting PDE at $(t, u, v)$ for lifting a phase-plane vector field
$Y = \zeta_u \partial_u + \zeta_v \partial_v$. -/
def IsLiftingSolutionAt (ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ → ℝ → ℝ)
    (t u v : ℝ) : Prop :=
  ω_u u v ≠ 0 ∧
    ∃ dt_ξ du_ξ dv_ξ du_ζu dv_ζu du_ωu dv_ωu : ℝ,
      HasDerivAt (fun τ ↦ ξ τ u v) dt_ξ t ∧
      HasDerivAt (fun x ↦ ξ t x v) du_ξ u ∧
      HasDerivAt (fun y ↦ ξ t u y) dv_ξ v ∧
      HasDerivAt (fun x ↦ ζ_u x v) du_ζu u ∧
      HasDerivAt (fun y ↦ ζ_u u y) dv_ζu v ∧
      HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
      HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
      IsLiftingJet (ω_u u v) (ω_v u v) dt_ξ du_ξ dv_ξ
        (ζ_u u v) (ζ_v u v) du_ζu dv_ζu du_ωu dv_ωu

theorem isLiftingSolutionAt_def (ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ → ℝ → ℝ)
    (t u v : ℝ) :
    IsLiftingSolutionAt ω_u ω_v ζ_u ζ_v ξ t u v =
      (ω_u u v ≠ 0 ∧
        ∃ dt_ξ du_ξ dv_ξ du_ζu dv_ζu du_ωu dv_ωu : ℝ,
          HasDerivAt (fun τ ↦ ξ τ u v) dt_ξ t ∧
          HasDerivAt (fun x ↦ ξ t x v) du_ξ u ∧
          HasDerivAt (fun y ↦ ξ t u y) dv_ξ v ∧
          HasDerivAt (fun x ↦ ζ_u x v) du_ζu u ∧
          HasDerivAt (fun y ↦ ζ_u u y) dv_ζu v ∧
          HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
          HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
          IsLiftingJet (ω_u u v) (ω_v u v) dt_ξ du_ξ dv_ξ
            (ζ_u u v) (ζ_v u v) du_ζu dv_ζu du_ωu dv_ωu) := by rfl

@[simp, grind =]
theorem isLiftingSolutionAt_iff (ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ → ℝ → ℝ)
    (t u v : ℝ) :
    IsLiftingSolutionAt ω_u ω_v ζ_u ζ_v ξ t u v ↔
      ω_u u v ≠ 0 ∧
        ∃ dt_ξ du_ξ dv_ξ du_ζu dv_ζu du_ωu dv_ωu : ℝ,
          HasDerivAt (fun τ ↦ ξ τ u v) dt_ξ t ∧
          HasDerivAt (fun x ↦ ξ t x v) du_ξ u ∧
          HasDerivAt (fun y ↦ ξ t u y) dv_ξ v ∧
          HasDerivAt (fun x ↦ ζ_u x v) du_ζu u ∧
          HasDerivAt (fun y ↦ ζ_u u y) dv_ζu v ∧
          HasDerivAt (fun x ↦ ω_u x v) du_ωu u ∧
          HasDerivAt (fun y ↦ ω_u u y) dv_ωu v ∧
          IsLiftingJet (ω_u u v) (ω_v u v) dt_ξ du_ξ dv_ξ
            (ζ_u u v) (ζ_v u v) du_ζu dv_ζu du_ωu dv_ωu := Iff.rfl

/-- For a time-independent spatial generator ($\partial_t \eta_u = 0$) with $\omega_u \neq 0$,
vanishing of the $u$-component linearised time-domain symmetry residual is equivalent to the
lifting condition. -/
theorem timeSymmetryResidual_lifted_eq_zero_iff_isLiftingJet
    {ω_u ω_v du_ζu dv_ζu dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ωu dv_ωu : ℝ} (hωu : ω_u ≠ 0) :
    timeSymmetryResidual ω_u ω_v 0 du_ζu dv_ζu dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ωu dv_ωu = 0 ↔
      IsLiftingJet ω_u ω_v dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu := by
  simp only [timeSymmetryResidual_apply, timeProlongedInfinitesimal_apply, timeTotalDeriv_apply,
    isLiftingJet_iff, liftingRHS_apply]
  constructor
  · intro h
    have hmul :
        ω_u * (dt_ξ + ω_u * du_ξ + ω_v * dv_ξ) =
          (ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu) := by
      linarith
    rw [← hmul, one_div, inv_mul_cancel_left₀ hωu]
  · intro h
    have hmul :
        ω_u * (dt_ξ + ω_u * du_ξ + ω_v * dv_ξ) =
          (ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu) := by
      rw [h, one_div, mul_inv_cancel_left₀ hωu]
    linarith

/-- Jet-level lifting equivalence: if $Y = \zeta_u\partial_u + \zeta_v\partial_v$ satisfies
`IsPhaseSymmetryJet` and $\omega_u \neq 0$, then $X = \xi\partial_t + Y$ satisfies both linearised
time-domain symmetry equations iff $\xi$ satisfies `IsLiftingJet`. -/
theorem lifted_generator_isTimeSymmetryJet_iff
    {ω_u ω_v dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv du_ωu dv_ωu du_ωv dv_ωv : ℝ}
    (hωu : ω_u ≠ 0)
    (hphase : IsPhaseSymmetryJet ω_u ω_v ζ_u ζ_v du_ζu dv_ζu du_ζv dv_ζv
      du_ωu dv_ωu du_ωv dv_ωv) :
    IsTimeSymmetryJet ω_u ω_v 0 du_ζu dv_ζu 0 du_ζv dv_ζv dt_ξ du_ξ dv_ξ
        ζ_u ζ_v du_ωu dv_ωu du_ωv dv_ωv ↔
      IsLiftingJet ω_u ω_v dt_ξ du_ξ dv_ξ ζ_u ζ_v du_ζu dv_ζu du_ωu dv_ωu := by
  rw [isTimeSymmetryJet_iff,
    timeSymmetryResidual_lifted_eq_zero_iff_isLiftingJet hωu]
  refine ⟨And.left, fun hlift ↦ ⟨hlift, ?_⟩⟩
  rw [isLiftingJet_iff, liftingRHS_apply] at hlift
  rw [isPhaseSymmetryJet_iff] at hphase
  have hmul :
      ω_u * (dt_ξ + ω_u * du_ξ + ω_v * dv_ξ) =
        (ω_u * du_ζu + ω_v * dv_ζu) - (ζ_u * du_ωu + ζ_v * dv_ωu) := by
    rw [hlift, one_div, mul_inv_cancel_left₀ hωu]
  have hv_mul :
      ω_u * timeSymmetryResidualV ω_u ω_v 0 du_ζv dv_ζv dt_ξ du_ξ dv_ξ
        ζ_u ζ_v du_ωv dv_ωv = 0 := by
    calc
      ω_u * timeSymmetryResidualV ω_u ω_v 0 du_ζv dv_ζv dt_ξ du_ξ dv_ξ
          ζ_u ζ_v du_ωv dv_ωv
        = ω_u * ((ω_u * du_ζv + ω_v * dv_ζv) - (ζ_u * du_ωv + ζ_v * dv_ωv)) -
            ω_v * (ω_u * (dt_ξ + ω_u * du_ξ + ω_v * dv_ξ)) := by
          simp only [timeSymmetryResidualV_apply, timeProlongedInfinitesimalV_apply,
            timeTotalDeriv_apply]
          ring
      _ = 0 := by rw [hphase, hmul, sub_self]
  exact (mul_eq_zero.mp hv_mul).resolve_left hωu

/-- Function-level lifting equivalence: if $Y = \zeta_u(u, v)\partial_u +
\zeta_v(u, v)\partial_v$ is a phase-plane symmetry at $(u, v)$ (`IsPhasePlaneSymmetryAt`) and
$\omega_u(u, v) \neq 0$, then $X = \xi(t, u, v)\partial_t + Y$ is a time-domain Lie symmetry
(`IsTimeDomainSymmetryAt`) iff $\xi$ solves the lifting PDE (`IsLiftingSolutionAt`). -/
theorem isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt
    {ω_u ω_v ζ_u ζ_v : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ → ℝ → ℝ} {t u v : ℝ}
    (hωu : ω_u u v ≠ 0) (hphase : IsPhasePlaneSymmetryAt ω_u ω_v ζ_u ζ_v u v) :
    IsTimeDomainSymmetryAt ω_u ω_v ξ (fun _ x y ↦ ζ_u x y) (fun _ x y ↦ ζ_v x y) t u v ↔
      IsLiftingSolutionAt ω_u ω_v ζ_u ζ_v ξ t u v := by
  rcases hphase with ⟨du_ζu, dv_ζu, du_ζv, dv_ζv, du_ωu, dv_ωu, du_ωv, dv_ωv,
    hdu_ζu, hdv_ζu, hdu_ζv, hdv_ζv, hdu_ωu, hdv_ωu, hdu_ωv, hdv_ωv, hsat⟩
  constructor
  · rintro ⟨dt_ηu, du_ηu, dv_ηu, dt_ηv, du_ηv, dv_ηv, dt_ξ, du_ξ, dv_ξ,
      du_ωu', dv_ωu', du_ωv', dv_ωv',
      hdt_ηu, hdu_ηu, hdv_ηu, hdt_ηv, hdu_ηv, hdv_ηv, hdt_ξ, hdu_ξ, hdv_ξ,
      hdu_ωu', hdv_ωu', hdu_ωv', hdv_ωv', htime⟩
    rw [hdt_ηu.unique (hasDerivAt_const t (ζ_u u v)), hdu_ηu.unique hdu_ζu,
      hdv_ηu.unique hdv_ζu, hdt_ηv.unique (hasDerivAt_const t (ζ_v u v)),
      hdu_ηv.unique hdu_ζv, hdv_ηv.unique hdv_ζv, hdu_ωu'.unique hdu_ωu,
      hdv_ωu'.unique hdv_ωu, hdu_ωv'.unique hdu_ωv, hdv_ωv'.unique hdv_ωv] at htime
    refine ⟨hωu, dt_ξ, du_ξ, dv_ξ, du_ζu, dv_ζu, du_ωu, dv_ωu,
      hdt_ξ, hdu_ξ, hdv_ξ, hdu_ζu, hdv_ζu, hdu_ωu, hdv_ωu, ?_⟩
    exact (lifted_generator_isTimeSymmetryJet_iff hωu hsat).mp htime
  · rintro ⟨_, dt_ξ, du_ξ, dv_ξ, du_ζu', dv_ζu', du_ωu', dv_ωu',
      hdt_ξ, hdu_ξ, hdv_ξ, hdu_ζu', hdv_ζu', hdu_ωu', hdv_ωu', hlift⟩
    rw [hdu_ζu'.unique hdu_ζu, hdv_ζu'.unique hdv_ζu,
      hdu_ωu'.unique hdu_ωu, hdv_ωu'.unique hdv_ωu] at hlift
    refine ⟨0, du_ζu, dv_ζu, 0, du_ζv, dv_ζv, dt_ξ, du_ξ, dv_ξ,
      du_ωu, dv_ωu, du_ωv, dv_ωv,
      hasDerivAt_const t (ζ_u u v), hdu_ζu, hdv_ζu,
      hasDerivAt_const t (ζ_v u v), hdu_ζv, hdv_ζv,
      hdt_ξ, hdu_ξ, hdv_ξ, hdu_ωu, hdv_ωu, hdu_ωv, hdv_ωv, ?_⟩
    exact (lifted_generator_isTimeSymmetryJet_iff hωu hsat).mpr hlift

/-! ### 3. First-Integral Chain-Rule Reductions -/

/-- Algebraic first-integral reduction of the lifting operator along $(u, H(u, v))$. -/
theorem timeTotalDeriv_comp_firstIntegral_u {ω_u ω_v du_H dv_H d1_Φ d2_Φ : ℝ}
    (hH : ω_u * du_H + ω_v * dv_H = 0) :
    timeTotalDeriv 0 (d1_Φ + d2_Φ * du_H) (d2_Φ * dv_H) ω_u ω_v = ω_u * d1_Φ := by
  calc
    timeTotalDeriv 0 (d1_Φ + d2_Φ * du_H) (d2_Φ * dv_H) ω_u ω_v
      = ω_u * d1_Φ + d2_Φ * (ω_u * du_H + ω_v * dv_H) := by
        simp only [timeTotalDeriv_apply]
        ring
    _ = ω_u * d1_Φ := by rw [hH, mul_zero, add_zero]

/-- Algebraic first-integral reduction of the lifting operator along $(v, H(u, v))$. -/
theorem timeTotalDeriv_comp_firstIntegral_v {ω_u ω_v du_H dv_H d1_Ψ d2_Ψ : ℝ}
    (hH : ω_u * du_H + ω_v * dv_H = 0) :
    timeTotalDeriv 0 (d2_Ψ * du_H) (d1_Ψ + d2_Ψ * dv_H) ω_u ω_v = ω_v * d1_Ψ := by
  calc
    timeTotalDeriv 0 (d2_Ψ * du_H) (d1_Ψ + d2_Ψ * dv_H) ω_u ω_v
      = ω_v * d1_Ψ + d2_Ψ * (ω_u * du_H + ω_v * dv_H) := by
        simp only [timeTotalDeriv_apply]
        ring
    _ = ω_v * d1_Ψ := by rw [hH, mul_zero, add_zero]

/-- Algebraic kernel identity: any function of a first integral has zero lifting derivative. -/
theorem timeTotalDeriv_comp_firstIntegral {ω_u ω_v du_H dv_H dF : ℝ}
    (hH : ω_u * du_H + ω_v * dv_H = 0) :
    timeTotalDeriv 0 (dF * du_H) (dF * dv_H) ω_u ω_v = 0 := by
  simpa using timeTotalDeriv_comp_firstIntegral_u (d1_Φ := 0) (d2_Φ := dF) hH

/-- Chain-rule first-integral reduction for $\xi(t, u, v) = \Phi(u, H(u, v))$. -/
theorem hasDerivAt_comp_firstIntegral_u {ω_u ω_v : ℝ → ℝ → ℝ} {Φ H : ℝ → ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {u v du_H dv_H : ℝ}
    (hΦ : HasFDerivAt (fun p : ℝ × ℝ ↦ Φ p.1 p.2) L (u, H u v))
    (hdu_H : HasDerivAt (fun x ↦ H x v) du_H u)
    (hdv_H : HasDerivAt (fun y ↦ H u y) dv_H v)
    (hH : ω_u u v * du_H + ω_v u v * dv_H = 0) :
    HasDerivAt (fun x ↦ Φ x (H x v)) (L (1, 0) + L (0, 1) * du_H) u ∧
      HasDerivAt (fun y ↦ Φ u (H u y)) (L (0, 1) * dv_H) v ∧
      timeTotalDeriv 0 (L (1, 0) + L (0, 1) * du_H) (L (0, 1) * dv_H) (ω_u u v) (ω_v u v) =
        ω_u u v * L (1, 0) := by
  have hx : HasDerivAt (fun x ↦ (x, H x v)) (1, du_H) u := (hasDerivAt_id u).prodMk hdu_H
  have hy : HasDerivAt (fun y ↦ (u, H u y)) (0, dv_H) v := (hasDerivAt_const v u).prodMk hdv_H
  have hL1 : L (1, du_H) = L (1, 0) + L (0, 1) * du_H := by
    have hvec : ((1 : ℝ), du_H) = (1, 0) + du_H • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul, mul_comm]
  have hL2 : L (0, dv_H) = L (0, 1) * dv_H := by
    have hvec : ((0 : ℝ), dv_H) = dv_H • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_smul, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, timeTotalDeriv_comp_firstIntegral_u hH⟩
  · simpa [Function.comp_def, hL1] using hΦ.comp_hasDerivAt u hx
  · simpa [Function.comp_def, hL2] using hΦ.comp_hasDerivAt v hy

/-- Chain-rule first-integral reduction for $\xi(t, u, v) = \Psi(v, H(u, v))$. -/
theorem hasDerivAt_comp_firstIntegral_v {ω_u ω_v : ℝ → ℝ → ℝ} {Ψ H : ℝ → ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {u v du_H dv_H : ℝ}
    (hΨ : HasFDerivAt (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) L (v, H u v))
    (hdu_H : HasDerivAt (fun x ↦ H x v) du_H u)
    (hdv_H : HasDerivAt (fun y ↦ H u y) dv_H v)
    (hH : ω_u u v * du_H + ω_v u v * dv_H = 0) :
    HasDerivAt (fun x ↦ Ψ v (H x v)) (L (0, 1) * du_H) u ∧
      HasDerivAt (fun y ↦ Ψ y (H u y)) (L (1, 0) + L (0, 1) * dv_H) v ∧
      timeTotalDeriv 0 (L (0, 1) * du_H) (L (1, 0) + L (0, 1) * dv_H) (ω_u u v) (ω_v u v) =
        ω_v u v * L (1, 0) := by
  have hx : HasDerivAt (fun x ↦ (v, H x v)) (0, du_H) u := (hasDerivAt_const u v).prodMk hdu_H
  have hy : HasDerivAt (fun y ↦ (y, H u y)) (1, dv_H) v := (hasDerivAt_id v).prodMk hdv_H
  have hL1 : L (0, du_H) = L (0, 1) * du_H := by
    have hvec : ((0 : ℝ), du_H) = du_H • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_smul, smul_eq_mul, mul_comm]
  have hL2 : L (1, dv_H) = L (1, 0) + L (0, 1) * dv_H := by
    have hvec : ((1 : ℝ), dv_H) = (1, 0) + dv_H • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, timeTotalDeriv_comp_firstIntegral_v hH⟩
  · simpa [Function.comp_def, hL1] using hΨ.comp_hasDerivAt u hx
  · simpa [Function.comp_def, hL2] using hΨ.comp_hasDerivAt v hy

/-- Chain-rule kernel property: for any differentiable $F : \mathbb{R} \to \mathbb{R}$ and first
integral $H(u, v)$, $\xi(t, u, v) = F(H(u, v))$ satisfies
$\partial_t \xi + \omega_u \partial_u \xi + \omega_v \partial_v \xi = 0$. -/
theorem hasDerivAt_comp_firstIntegral {ω_u ω_v : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {u v dF du_H dv_H : ℝ} (hF : HasDerivAt F dF (H u v))
    (hdu_H : HasDerivAt (fun x ↦ H x v) du_H u)
    (hdv_H : HasDerivAt (fun y ↦ H u y) dv_H v)
    (hH : ω_u u v * du_H + ω_v u v * dv_H = 0) :
    HasDerivAt (fun x ↦ F (H x v)) (dF * du_H) u ∧
      HasDerivAt (fun y ↦ F (H u y)) (dF * dv_H) v ∧
      timeTotalDeriv 0 (dF * du_H) (dF * dv_H) (ω_u u v) (ω_v u v) = 0 :=
  ⟨hF.comp u hdu_H, hF.comp v hdv_H, timeTotalDeriv_comp_firstIntegral hH⟩

end Papers.arxiv_2302_10053
