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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Papers.arxiv_2302_10053.PlanarODE
public import Papers.arxiv_2302_10053.LieSymmetry
public import Papers.arxiv_2302_10053.SeparableSymmetries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Symmetries and Dynamics of the Canonical Biological Oscillator

This module formalizes Section 3.1 and Figure 1 of Borgqvist, Ohlsson, and Baker
(`arXiv:2302.10053v2`): the canonical planar biological oscillator in Cartesian and polar
coordinates (`polarCoord`), its separable polar structure, conserved internal energy
$H_{\mathrm{Osc}}$, closed-form trajectories and unit-circle limit cycle, orthogonal phase-plane
symmetry generators $Y_\theta^{\mathrm{Osc}}$ and $Y_\sigma$, finite point transformations
$\Gamma_{2, \varepsilon}^{\mathrm{Osc}, \theta}$ and
$\Gamma_{2, \varepsilon}^{\mathrm{Osc}, \sigma}$, time-domain lifts $X_\theta^{\mathrm{Osc}}$ and
$X_\sigma^{\mathrm{Osc}}$, and concrete witnesses for Figure 1.

## Main declarations

* `Papers.«arxiv-2302.10053».oscCartOmegaU`, `Papers.«arxiv-2302.10053».oscCartOmegaV`,
  `Papers.«arxiv-2302.10053».oscOmegaTheta`, `Papers.«arxiv-2302.10053».oscOmegaSigma`:
  Cartesian and separable polar reaction fields and `polarCoord` ODE equivalences.
* `Papers.«arxiv-2302.10053».oscSTheta`, `Papers.«arxiv-2302.10053».oscSSigma`,
  `Papers.«arxiv-2302.10053».oscEnergy`, `Papers.«arxiv-2302.10053».oscThetaSol`,
  `Papers.«arxiv-2302.10053».oscSigmaSol`: canonical coordinates, internal energy, and explicit
  polar/Cartesian general solutions.
* `Papers.«arxiv-2302.10053».oscGeneratorTheta`, `Papers.«arxiv-2302.10053».oscGeneratorSigma`,
  `Papers.«arxiv-2302.10053».oscFlowTheta`, `Papers.«arxiv-2302.10053».oscFlowSigma`:
  orthogonal phase-plane symmetry generators and one-parameter point transformation groups.
* `Papers.«arxiv-2302.10053».oscLiftTheta`, `Papers.«arxiv-2302.10053».oscLiftSigma`,
  `Papers.«arxiv-2302.10053».fig1_theta_witness`, `Papers.«arxiv-2302.10053».fig1_sigma_witness`:
  time-domain lifts and Figure 1 benchmark witnesses.

## Source correspondence

* `eq:biological_oscillator` -> `oscCartOmegaU`, `oscCartOmegaV`
* `eq:polar_coordinates` -> `isAutTwoStateSolAt_oscCart_of_polar`,
  `isAutTwoStateSolAt_polarCoord_symm_iff`, `isAutTwoStateSolAt_polarCoord_of_oscCart`
* `eq:oscillator`, `eq:oscillator_phase` -> `oscOmegaTheta`, `oscOmegaSigma`,
  `phasePlaneSlope_osc`, `oscSTheta`, `oscSSigma`, `oscEnergy`, `oscThetaSol`, `oscSigmaSol`,
  `isAutTwoStateSolAt_oscSol`, `oscEnergy_oscSol`
* `eq:oscillator_symmetries` -> `oscGeneratorTheta`, `oscGeneratorSigma`,
  `isPhasePlaneSymmetryAt_oscGeneratorTheta`, `isPhasePlaneSymmetryAt_oscGeneratorSigma`,
  `oscGeneratorTheta_inner_oscGeneratorSigma_eq_zero`, `isCanonicalCoordAt_oscGeneratorTheta`,
  `isCanonicalCoordAt_oscGeneratorSigma`, `oscFlowTheta`, `oscFlowSigma`
* `eq:osc_lift_angle`, `eq:osc_lift_radius` -> `oscLiftTheta`, `oscLiftSigma`,
  `isLiftingSolutionAt_oscLiftTheta`, `isTimeDomainSymmetryAt_oscLiftTheta`,
  `isLiftingSolutionAt_oscLiftSigma`, `isTimeDomainSymmetryAt_oscLiftSigma`
* `fig:oscillator` -> `fig1_polarCoord_initial`, `fig1_theta_witness`, `fig1_sigma_witness`,
  `fig1_cart_trajectory_solOn`

## Formalization notes

None for the canonical biological oscillator analysis in Section 3.1.
-/

public section

namespace Papers.arxiv_2302_10053

open Filter Set
open scoped Topology

/-! ### 1. Cartesian Canonical Oscillator and Polar Coordinate Equivalence -/

/-- Cartesian $u$-reaction field $\omega_u(u, v) = u(1 - \sqrt{u^2 + v^2}) - \lambda v$. -/
noncomputable def oscCartOmegaU (lam u v : ℝ) : ℝ := u * (1 - Real.sqrt (u ^ 2 + v ^ 2)) - lam * v
theorem oscCartOmegaU_def (lam : ℝ) :
    oscCartOmegaU lam = fun u v ↦ u * (1 - Real.sqrt (u ^ 2 + v ^ 2)) - lam * v := by rfl
@[simp, grind =] theorem oscCartOmegaU_apply (lam u v : ℝ) :
    oscCartOmegaU lam u v = u * (1 - Real.sqrt (u ^ 2 + v ^ 2)) - lam * v := by rfl

/-- Cartesian $v$-reaction field $\omega_v(u, v) = v(1 - \sqrt{u^2 + v^2}) + \lambda u$. -/
noncomputable def oscCartOmegaV (lam u v : ℝ) : ℝ := v * (1 - Real.sqrt (u ^ 2 + v ^ 2)) + lam * u
theorem oscCartOmegaV_def (lam : ℝ) :
    oscCartOmegaV lam = fun u v ↦ v * (1 - Real.sqrt (u ^ 2 + v ^ 2)) + lam * u := by rfl
@[simp, grind =] theorem oscCartOmegaV_apply (lam u v : ℝ) :
    oscCartOmegaV lam u v = v * (1 - Real.sqrt (u ^ 2 + v ^ 2)) + lam * u := by rfl

/-- Separable factor $f_\theta(\theta) = \lambda$ of the polar oscillator. -/
def oscFu (lam : ℝ) : ℝ → ℝ := fun _ ↦ lam
theorem oscFu_def (lam : ℝ) : oscFu lam = fun _ ↦ lam := by rfl
@[simp, grind =] theorem oscFu_apply (lam θ : ℝ) : oscFu lam θ = lam := by rfl

/-- Separable factor $f_\sigma(\theta) = 1$ of the polar oscillator. -/
def oscFv : ℝ → ℝ := fun _ ↦ 1
theorem oscFv_def : oscFv = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem oscFv_apply (θ : ℝ) : oscFv θ = 1 := by rfl

/-- Separable factor $g_\theta(\sigma) = 1$ of the polar oscillator. -/
def oscGu : ℝ → ℝ := fun _ ↦ 1
theorem oscGu_def : oscGu = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem oscGu_apply (σ : ℝ) : oscGu σ = 1 := by rfl

/-- Logistic radial factor $g_\sigma(\sigma) = \sigma(1 - \sigma)$ of the polar oscillator. -/
def oscGv : ℝ → ℝ := fun σ ↦ σ * (1 - σ)
theorem oscGv_def : oscGv = fun σ ↦ σ * (1 - σ) := by rfl
@[simp, grind =] theorem oscGv_apply (σ : ℝ) : oscGv σ = σ * (1 - σ) := by rfl

/-- Angular velocity field $\omega_\theta(\theta, \sigma) = \lambda$ via `sepOmegaU`. -/
def oscOmegaTheta (lam : ℝ) : ℝ → ℝ → ℝ := sepOmegaU (oscFu lam) oscGu (fun _ _ ↦ 1)
theorem oscOmegaTheta_def (lam : ℝ) :
    oscOmegaTheta lam = sepOmegaU (oscFu lam) oscGu (fun _ _ ↦ 1) := by rfl
@[simp, grind =] theorem oscOmegaTheta_apply (lam θ σ : ℝ) : oscOmegaTheta lam θ σ = lam := by
  simp [oscOmegaTheta]

/-- Radial velocity field $\omega_\sigma(\theta, \sigma) = \sigma(1 - \sigma)$ via `sepOmegaV`. -/
def oscOmegaSigma : ℝ → ℝ → ℝ := sepOmegaV oscFv oscGv (fun _ _ ↦ 1)
theorem oscOmegaSigma_def : oscOmegaSigma = sepOmegaV oscFv oscGv (fun _ _ ↦ 1) := by rfl
@[simp, grind =] theorem oscOmegaSigma_apply (θ σ : ℝ) : oscOmegaSigma θ σ = σ * (1 - σ) := by
  simp [oscOmegaSigma]

/-- Polar phase-plane non-vanishing velocity and slope
$\Omega(\theta, \sigma) = \sigma(1 - \sigma) / \lambda$ for $\lambda \neq 0$. -/
theorem phasePlaneSlope_osc {lam : ℝ} (hlam : lam ≠ 0) (θ σ : ℝ) :
    oscOmegaTheta lam θ σ ≠ 0 ∧
      phasePlaneSlope (oscOmegaTheta lam) oscOmegaSigma θ σ = σ * (1 - σ) / lam :=
  ⟨by simpa using hlam, by simp⟩

private lemma sqrt_polarCoord_symm_sq {σ : ℝ} (hσ : 0 ≤ σ) (θ : ℝ) :
    Real.sqrt ((polarCoord.symm (σ, θ)).1 ^ 2 + (polarCoord.symm (σ, θ)).2 ^ 2) = σ := by
  have hsq : (polarCoord.symm (σ, θ)).1 ^ 2 + (polarCoord.symm (σ, θ)).2 ^ 2 = σ ^ 2 := by
    simp only [polarCoord_symm_apply]; linear_combination σ ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_sq hσ]

private lemma oscCartOmegaU_polarCoord_symm (lam : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (θ : ℝ) :
    oscCartOmegaU lam (polarCoord.symm (σ, θ)).1 (polarCoord.symm (σ, θ)).2 =
      σ * (1 - σ) * Real.cos θ - lam * σ * Real.sin θ := by
  rw [oscCartOmegaU_apply, sqrt_polarCoord_symm_sq hσ θ]; simp only [polarCoord_symm_apply]; ring

private lemma oscCartOmegaV_polarCoord_symm (lam : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (θ : ℝ) :
    oscCartOmegaV lam (polarCoord.symm (σ, θ)).1 (polarCoord.symm (σ, θ)).2 =
      σ * (1 - σ) * Real.sin θ + lam * σ * Real.cos θ := by
  rw [oscCartOmegaV_apply, sqrt_polarCoord_symm_sq hσ θ]; simp only [polarCoord_symm_apply]; ring

/-- Any polar solution $(\theta, \sigma)$ with $\sigma(t) \ge 0$ maps under `polarCoord.symm` to a
solution of the Cartesian canonical oscillator ODE at $t$. -/
theorem isAutTwoStateSolAt_oscCart_of_polar {lam : ℝ} {θ σ : ℝ → ℝ} {t : ℝ} (hσ : 0 ≤ σ t)
    (hsol : IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma θ σ t) :
    IsAutTwoStateSolAt (oscCartOmegaU lam) (oscCartOmegaV lam)
      (fun τ ↦ (polarCoord.symm (σ τ, θ τ)).1) (fun τ ↦ (polarCoord.symm (σ τ, θ τ)).2) t := by
  rw [isAutTwoStateSolAt_iff] at hsol ⊢; rcases hsol with ⟨hθ, hσ'⟩
  rw [oscOmegaTheta_apply] at hθ; rw [oscOmegaSigma_apply] at hσ'
  have hcos : HasDerivAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * lam) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsin : HasDerivAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * lam) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  refine ⟨?_, ?_⟩
  · rw [oscCartOmegaU_polarCoord_symm lam hσ (θ t)]
    simpa only [polarCoord_symm_apply] using (hσ'.fun_mul hcos).congr_deriv (by ring)
  · rw [oscCartOmegaV_polarCoord_symm lam hσ (θ t)]
    simpa only [polarCoord_symm_apply] using (hσ'.fun_mul hsin).congr_deriv (by ring)

/-- Equivalence between the Cartesian canonical oscillator ODE and the separable polar ODE along
any differentiable polar curve $(\theta, \sigma)$ with $\sigma(t) > 0$. -/
theorem isAutTwoStateSolAt_polarCoord_symm_iff {lam : ℝ} {θ σ : ℝ → ℝ} {t : ℝ}
    (hσ_pos : 0 < σ t) (hθ_diff : DifferentiableAt ℝ θ t) (hσ_diff : DifferentiableAt ℝ σ t) :
    IsAutTwoStateSolAt (oscCartOmegaU lam) (oscCartOmegaV lam)
        (fun τ ↦ (polarCoord.symm (σ τ, θ τ)).1) (fun τ ↦ (polarCoord.symm (σ τ, θ τ)).2) t ↔
      IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma θ σ t := by
  refine ⟨fun hcart ↦ ?_, isAutTwoStateSolAt_oscCart_of_polar hσ_pos.le⟩
  rw [isAutTwoStateSolAt_iff] at hcart ⊢; rcases hcart with ⟨hu, hv⟩
  have hθ := hθ_diff.hasDerivAt; have hσ := hσ_diff.hasDerivAt
  have hu' : HasDerivAt (fun τ ↦ (polarCoord.symm (σ τ, θ τ)).1)
      (deriv σ t * Real.cos (θ t) + σ t * (-Real.sin (θ t) * deriv θ t)) t := by
    simpa only [polarCoord_symm_apply, Function.comp_def] using
      hσ.fun_mul ((Real.hasDerivAt_cos (θ t)).comp t hθ)
  have hv' : HasDerivAt (fun τ ↦ (polarCoord.symm (σ τ, θ τ)).2)
      (deriv σ t * Real.sin (θ t) + σ t * (Real.cos (θ t) * deriv θ t)) t := by
    simpa only [polarCoord_symm_apply, Function.comp_def] using
      hσ.fun_mul ((Real.hasDerivAt_sin (θ t)).comp t hθ)
  have eq_u := hu'.unique hu; have eq_v := hv'.unique hv
  rw [oscCartOmegaU_polarCoord_symm lam hσ_pos.le (θ t)] at eq_u
  rw [oscCartOmegaV_polarCoord_symm lam hσ_pos.le (θ t)] at eq_v
  have htrig := Real.cos_sq_add_sin_sq (θ t)
  have hσ_eq : deriv σ t = σ t * (1 - σ t) := by
    linear_combination Real.cos (θ t) * eq_u + Real.sin (θ t) * eq_v +
      (σ t * (1 - σ t) - deriv σ t) * htrig
  have hθ_mul : σ t * deriv θ t = σ t * lam := by
    linear_combination -Real.sin (θ t) * eq_u + Real.cos (θ t) * eq_v +
      σ t * (lam - deriv θ t) * htrig
  rw [oscOmegaTheta_apply, oscOmegaSigma_apply, ← mul_left_cancel₀ hσ_pos.ne' hθ_mul, ← hσ_eq]
  exact ⟨hθ, hσ⟩

/-- Converse polar reduction on `polarCoord.source`: any Cartesian canonical oscillator trajectory
$(u, v)$ with `(u t, v t) ∈ polarCoord.source` maps under `polarCoord` to a polar ODE solution. -/
theorem isAutTwoStateSolAt_polarCoord_of_oscCart {lam : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hsrc : (u t, v t) ∈ polarCoord.source)
    (hsol : IsAutTwoStateSolAt (oscCartOmegaU lam) (oscCartOmegaV lam) u v t) :
    IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma
      (fun τ ↦ (polarCoord (u τ, v τ)).2) (fun τ ↦ (polarCoord (u τ, v τ)).1) t := by
  rw [isAutTwoStateSolAt_iff] at hsol; rcases hsol with ⟨hu_sol, hv_sol⟩
  have hσ_pos : 0 < (polarCoord (u t, v t)).1 := (polarCoord.map_source hsrc).1
  have hu_diff := hu_sol.differentiableAt; have hv_diff := hv_sol.differentiableAt
  have hsq_diff : DifferentiableAt ℝ (fun τ ↦ u τ ^ 2 + v τ ^ 2) t :=
    (hu_diff.pow 2).fun_add (hv_diff.pow 2)
  have hσ_diff : DifferentiableAt ℝ (fun τ ↦ (polarCoord (u τ, v τ)).1) t := by
    simpa only [polarCoord_apply] using hsq_diff.sqrt (Real.sqrt_pos.mp hσ_pos).ne'
  have hslit : Complex.equivRealProd.symm (u t, v t) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; simpa [polarCoord_source] using hsrc
  have harg_diff : DifferentiableAt ℝ Complex.arg (Complex.equivRealProd.symm (u t, v t)) :=
    (Complex.contDiffAt_arg hslit (n := ⊤)).differentiableAt (by simp)
  have hθ_diff : DifferentiableAt ℝ (fun τ ↦ (polarCoord (u τ, v τ)).2) t := by
    change DifferentiableAt ℝ (Complex.arg ∘ Complex.equivRealProdCLM.symm ∘ fun τ ↦ (u τ, v τ)) t
    exact harg_diff.comp t
      (Complex.equivRealProdCLM.symm.differentiableAt.comp t (hu_diff.prodMk hv_diff))
  have hev_src : ∀ᶠ τ in 𝓝 t, (u τ, v τ) ∈ polarCoord.source :=
    (hu_diff.continuousAt.prodMk hv_diff.continuousAt).eventually
      (polarCoord.open_source.mem_nhds hsrc)
  have hev_u := hev_src.mono fun _ hτ ↦ congrArg Prod.fst (polarCoord.left_inv hτ)
  have hev_v := hev_src.mono fun _ hτ ↦ congrArg Prod.snd (polarCoord.left_inv hτ)
  have hpt := polarCoord.left_inv hsrc
  apply (isAutTwoStateSolAt_polarCoord_symm_iff (θ := fun τ ↦ (polarCoord (u τ, v τ)).2)
    (σ := fun τ ↦ (polarCoord (u τ, v τ)).1) hσ_pos hθ_diff hσ_diff).mp
  rw [isAutTwoStateSolAt_iff, congrArg Prod.fst hpt, congrArg Prod.snd hpt]
  exact ⟨hu_sol.congr_of_eventuallyEq hev_u, hv_sol.congr_of_eventuallyEq hev_v⟩

/-! ### 2. Canonical Coordinates, Internal Energy, and Closed-Form Solutions -/

/-- Canonical angular coordinate $s_\theta(\theta) = \theta / \lambda$ of the polar oscillator. -/
noncomputable def oscSTheta (lam θ : ℝ) : ℝ := θ / lam
theorem oscSTheta_def (lam : ℝ) : oscSTheta lam = fun θ ↦ θ / lam := by rfl
@[simp, grind =] theorem oscSTheta_apply (lam θ : ℝ) : oscSTheta lam θ = θ / lam := by rfl

/-- Canonical radial coordinate $s_\sigma(\sigma) = \ln \sigma - \ln |1 - \sigma|$. -/
noncomputable def oscSSigma (σ : ℝ) : ℝ := Real.log σ - Real.log |1 - σ|
theorem oscSSigma_def : oscSSigma = fun σ ↦ Real.log σ - Real.log |1 - σ| := by rfl
@[grind =] theorem oscSSigma_apply (σ : ℝ) :
    oscSSigma σ = Real.log σ - Real.log |1 - σ| := by rfl

private lemma oscSSigma_eq_log_sub (σ : ℝ) :
    oscSSigma σ = Real.log σ - Real.log (1 - σ) := by simp [oscSSigma]

/-- Internal energy $H_{\mathrm{Osc}}(\theta, \sigma) = \ln \sigma - \ln |1 - \sigma| -
\theta / \lambda$ via `sepInternalEnergy`. -/
noncomputable def oscEnergy (lam : ℝ) : ℝ → ℝ → ℝ := sepInternalEnergy (oscSTheta lam) oscSSigma
theorem oscEnergy_def (lam : ℝ) :
    oscEnergy lam = sepInternalEnergy (oscSTheta lam) oscSSigma := by rfl
@[grind =] theorem oscEnergy_apply (lam θ σ : ℝ) :
    oscEnergy lam θ σ = Real.log σ - Real.log |1 - σ| - θ / lam := by
  rw [oscEnergy_def, sepInternalEnergy_apply, oscSSigma_apply, oscSTheta_apply]

/-- Derivative $s_\theta'(\theta) = 1 / \lambda = f_\sigma(\theta) / f_\theta(\theta)$. -/
theorem hasDerivAt_oscSTheta (lam θ : ℝ) :
    HasDerivAt (oscSTheta lam) (oscFv θ / oscFu lam θ) θ := by
  rw [oscSTheta_def, oscFv_apply, oscFu_apply]; exact (hasDerivAt_id' θ).div_const lam

/-- Derivative $s_\sigma'(\sigma) = 1 / (\sigma(1 - \sigma)) = g_\theta(\sigma) / g_\sigma(\sigma)$
for $\sigma > 0$ and $\sigma \neq 1$. -/
theorem hasDerivAt_oscSSigma {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) :
    HasDerivAt oscSSigma (oscGu σ / oscGv σ) σ := by
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
  have hlog2 : HasDerivAt (fun x ↦ Real.log (1 - x)) ((0 - 1) / (1 - σ)) σ :=
    ((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ)).log h1σ
  rw [(funext oscSSigma_eq_log_sub : oscSSigma = fun x ↦ Real.log x - Real.log (1 - x)),
    oscGu_apply, oscGv_apply]
  refine ((Real.hasDerivAt_log hσ0.ne').fun_sub hlog2).congr_deriv ?_
  field_simp [hσ0.ne', h1σ]; ring

/-- Conservation of `oscEnergy` along time-domain solutions of the polar oscillator. -/
theorem hasDerivAt_oscEnergy_autSol_eq_zero {lam : ℝ} {θ σ : ℝ → ℝ} {t : ℝ}
    (hsol : IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma θ σ t)
    (hlam : lam ≠ 0) (hσ0 : 0 < σ t) (hσ1 : σ t ≠ 1) :
    HasDerivAt (fun τ ↦ oscEnergy lam (θ τ) (σ τ)) 0 t := by
  rw [oscEnergy_def]; rw [oscOmegaTheta_def, oscOmegaSigma_def] at hsol
  exact hasDerivAt_sepInternalEnergy_autSol_eq_zero hsol hlam
    (mul_ne_zero hσ0.ne' (sub_ne_zero.mpr hσ1.symm))
    (hasDerivAt_oscSTheta lam (θ t)) (hasDerivAt_oscSSigma hσ0 hσ1)

/-- Conservation of `oscEnergy` along polar phase-plane solution curves. -/
theorem hasDerivAt_oscEnergy_phaseSol_eq_zero {lam : ℝ} {V : ℝ → ℝ} {θ : ℝ}
    (hsol : IsPhasePlaneSolAt (oscOmegaTheta lam) oscOmegaSigma V θ)
    (hσ0 : 0 < V θ) (hσ1 : V θ ≠ 1) :
    HasDerivAt (fun x ↦ oscEnergy lam x (V x)) 0 θ := by
  rw [oscEnergy_def]; rw [oscOmegaTheta_def, oscOmegaSigma_def] at hsol
  exact hasDerivAt_sepInternalEnergy_phaseSol_eq_zero hsol
    (mul_ne_zero hσ0.ne' (sub_ne_zero.mpr hσ1.symm))
    (hasDerivAt_oscSTheta lam θ) (hasDerivAt_oscSSigma hσ0 hσ1)

/-- Closed-form angular trajectory $\theta(t) = \theta_0 + \lambda t$. -/
def oscThetaSol (lam θ₀ t : ℝ) : ℝ := θ₀ + lam * t
theorem oscThetaSol_def (lam θ₀ : ℝ) : oscThetaSol lam θ₀ = fun t ↦ θ₀ + lam * t := by rfl
@[simp, grind =] theorem oscThetaSol_apply (lam θ₀ t : ℝ) :
    oscThetaSol lam θ₀ t = θ₀ + lam * t := by rfl

/-- Closed-form logistic radial trajectory $\sigma(t) = \frac{1}{1 + (1 / \sigma_0 - 1) e^{-t}}$. -/
noncomputable def oscSigmaSol (σ₀ t : ℝ) : ℝ := 1 / (1 + (1 / σ₀ - 1) * Real.exp (-t))
theorem oscSigmaSol_def (σ₀ : ℝ) :
    oscSigmaSol σ₀ = fun t ↦ 1 / (1 + (1 / σ₀ - 1) * Real.exp (-t)) := by rfl
@[simp, grind =] theorem oscSigmaSol_apply (σ₀ t : ℝ) :
    oscSigmaSol σ₀ t = 1 / (1 + (1 / σ₀ - 1) * Real.exp (-t)) := by rfl

/-- Initial values $\theta(0) = \theta_0$ and $\sigma(0) = \sigma_0$ for $\sigma_0 \neq 0$. -/
theorem oscSol_zero (lam θ₀ : ℝ) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    oscThetaSol lam θ₀ 0 = θ₀ ∧ oscSigmaSol σ₀ 0 = σ₀ := by
  refine ⟨by simp, ?_⟩; rw [oscSigmaSol_apply, neg_zero, Real.exp_zero]; field_simp [hσ₀]; ring

/-- Positivity $\sigma(t) > 0$ on $1 + (1 / \sigma_0 - 1) e^{-t} > 0$. -/
theorem oscSigmaSol_pos {σ₀ t : ℝ} (hden : 0 < 1 + (1 / σ₀ - 1) * Real.exp (-t)) :
    0 < oscSigmaSol σ₀ t := one_div_pos.mpr hden

/-- For $\sigma_0 > 0$ and $t \ge 0$, the logistic denominator and `oscSigmaSol σ₀ t` are
positive. -/
theorem oscSigmaDenom_pos_of_nonneg {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (ht : 0 ≤ t) :
    0 < 1 + (1 / σ₀ - 1) * Real.exp (-t) ∧ 0 < oscSigmaSol σ₀ t := by
  have hden : 0 < 1 + (1 / σ₀ - 1) * Real.exp (-t) := by
    rcases le_or_gt σ₀ 1 with hle | hgt
    · linarith [mul_nonneg (sub_nonneg.mpr ((one_le_div hσ₀).mpr hle)) (Real.exp_pos (-t)).le]
    · have hneg : 1 / σ₀ - 1 < 0 := sub_neg.mpr ((div_lt_one hσ₀).mpr hgt)
      have hmul : (1 / σ₀ - 1) * 1 ≤ (1 / σ₀ - 1) * Real.exp (-t) :=
        mul_le_mul_of_nonpos_left (Real.exp_le_one_iff.mpr (by linarith)) hneg.le
      linarith [hmul, one_div_pos.mpr hσ₀]
  exact ⟨hden, oscSigmaSol_pos hden⟩

/-- For $0 < \sigma_0 \le 1$, the logistic denominator and `oscSigmaSol σ₀ t` are positive for all
$t \in \mathbb{R}$. -/
theorem oscSigmaDenom_pos_of_le_one {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ ≤ 1) (t : ℝ) :
    0 < 1 + (1 / σ₀ - 1) * Real.exp (-t) ∧ 0 < oscSigmaSol σ₀ t := by
  have hden : 0 < 1 + (1 / σ₀ - 1) * Real.exp (-t) := by
    linarith [mul_nonneg (sub_nonneg.mpr ((one_le_div hσ₀).mpr hσ₀1)) (Real.exp_pos (-t)).le]
  exact ⟨hden, oscSigmaSol_pos hden⟩

private lemma one_sub_oscSigmaSol_eq {σ₀ t : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hden : 1 + (1 / σ₀ - 1) * Real.exp (-t) ≠ 0) :
    1 - oscSigmaSol σ₀ t =
      (1 - σ₀) * Real.exp (-t) / (σ₀ * (1 + (1 / σ₀ - 1) * Real.exp (-t))) := by
  set D := 1 + (1 / σ₀ - 1) * Real.exp (-t)
  have hD1 : 1 - 1 / D = (D - 1) / D := by field_simp [hden]
  have hnum : D - 1 = (1 - σ₀) / σ₀ * Real.exp (-t) := by dsimp [D]; field_simp [hσ₀]; ring
  rw [oscSigmaSol_apply, hD1, hnum]; field_simp [hσ₀, hden]

/-- Preservation of qualitative radial regions ($\sigma < 1$, $\sigma = 1$, $\sigma > 1$). -/
theorem oscSigmaSol_region_iffs {σ₀ t : ℝ} (hσ₀ : 0 < σ₀)
    (hden : 0 < 1 + (1 / σ₀ - 1) * Real.exp (-t)) :
    (oscSigmaSol σ₀ t < 1 ↔ σ₀ < 1) ∧ (oscSigmaSol σ₀ t = 1 ↔ σ₀ = 1) ∧
      (1 < oscSigmaSol σ₀ t ↔ 1 < σ₀) := by
  have hfac_pos : 0 < Real.exp (-t) / (σ₀ * (1 + (1 / σ₀ - 1) * Real.exp (-t))) :=
    div_pos (Real.exp_pos (-t)) (mul_pos hσ₀ hden)
  have hid' : 1 - oscSigmaSol σ₀ t =
      (1 - σ₀) * (Real.exp (-t) / (σ₀ * (1 + (1 / σ₀ - 1) * Real.exp (-t)))) := by
    rw [one_sub_oscSigmaSol_eq hσ₀.ne' hden.ne', mul_div_assoc]
  have hneg_id : oscSigmaSol σ₀ t - 1 =
      (σ₀ - 1) * (Real.exp (-t) / (σ₀ * (1 + (1 / σ₀ - 1) * Real.exp (-t)))) := by linarith [hid']
  exact ⟨by rw [← sub_pos, hid', mul_pos_iff_of_pos_right hfac_pos, sub_pos],
    by rw [← sub_eq_zero, hneg_id, mul_eq_zero, or_iff_left hfac_pos.ne', sub_eq_zero],
    by rw [← sub_pos, hneg_id, mul_pos_iff_of_pos_right hfac_pos, sub_pos]⟩

/-- Unit-circle stationary radius `oscSigmaSol 1 t = 1`. -/
theorem oscSigmaSol_one (t : ℝ) : oscSigmaSol 1 t = 1 := by norm_num [oscSigmaSol_apply]

private lemma oscSigmaSolDenom_comp {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (t₁ t₂ : ℝ) :
    1 + (1 / oscSigmaSol σ₀ t₂ - 1) * Real.exp (-t₁) =
      1 + (1 / σ₀ - 1) * Real.exp (-(t₁ + t₂)) := by
  have hrec : 1 / oscSigmaSol σ₀ t₂ - 1 = (1 / σ₀ - 1) * Real.exp (-t₂) := by
    rw [oscSigmaSol_apply]; field_simp [hσ₀]; ring
  have hexp_eq : -t₂ + -t₁ = -(t₁ + t₂) := by ring
  rw [hrec, mul_assoc, ← Real.exp_add, hexp_eq]

/-- Flow composition identity for `oscSigmaSol` and its logistic denominator for
$\sigma_0 \neq 0$. -/
theorem oscSigmaSol_comp {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (t₁ t₂ : ℝ) :
    1 + (1 / oscSigmaSol σ₀ t₂ - 1) * Real.exp (-t₁) = 1 + (1 / σ₀ - 1) * Real.exp (-(t₁ + t₂)) ∧
      oscSigmaSol (oscSigmaSol σ₀ t₂) t₁ = oscSigmaSol σ₀ (t₁ + t₂) := by
  have hden_eq := oscSigmaSolDenom_comp hσ₀ t₁ t₂
  exact ⟨hden_eq, by rw [oscSigmaSol_apply, hden_eq, oscSigmaSol_apply]⟩

/-- Logistic derivative $\dot{\sigma}(t) = \sigma(t)(1 - \sigma(t))$ of `oscSigmaSol` wherever
$1 + (1 / \sigma_0 - 1) e^{-t} \neq 0$. -/
theorem hasDerivAt_oscSigmaSol {σ₀ t : ℝ} (hden : 1 + (1 / σ₀ - 1) * Real.exp (-t) ≠ 0) :
    HasDerivAt (oscSigmaSol σ₀) (oscSigmaSol σ₀ t * (1 - oscSigmaSol σ₀ t)) t := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
  rw [oscSigmaSol_def]
  refine (hasDerivAt_one_div ((hexp.const_mul (1 / σ₀ - 1)).const_add 1) hden).congr_deriv ?_
  set D := 1 + (1 / σ₀ - 1) * Real.exp (-t)
  have hnum : (1 / σ₀ - 1) * Real.exp (-t) = D - 1 := by dsimp [D]; ring
  rw [mul_neg, neg_neg, hnum]
  change (D - 1) / D ^ 2 = (1 / D) * (1 - 1 / D)
  field_simp [hden]

/-- Closed-form polar curve $(\theta_0 + \lambda t, \mathrm{oscSigmaSol}(\sigma_0, t))$ solves the
separable polar ODE wherever $1 + (1 / \sigma_0 - 1) e^{-t} \neq 0$. -/
theorem isAutTwoStateSolAt_oscSol (lam θ₀ : ℝ) {σ₀ t : ℝ}
    (hden : 1 + (1 / σ₀ - 1) * Real.exp (-t) ≠ 0) :
    IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma
      (oscThetaSol lam θ₀) (oscSigmaSol σ₀) t := by
  rw [isAutTwoStateSolAt_iff, oscOmegaTheta_apply, oscOmegaSigma_apply]
  have hθ : HasDerivAt (oscThetaSol lam θ₀) lam t := by
    rw [oscThetaSol_def]; simpa only [mul_one] using ((hasDerivAt_id' t).const_mul lam).const_add θ₀
  exact ⟨hθ, hasDerivAt_oscSigmaSol hden⟩

/-- Closed-form Cartesian trajectory solving `oscCartOmegaU` / `oscCartOmegaV` whenever
$1 + (1 / \sigma_0 - 1) e^{-t} > 0$. -/
theorem isAutTwoStateSolAt_oscCartSol (lam θ₀ : ℝ) {σ₀ t : ℝ}
    (hden : 0 < 1 + (1 / σ₀ - 1) * Real.exp (-t)) :
    IsAutTwoStateSolAt (oscCartOmegaU lam) (oscCartOmegaV lam)
      (fun τ ↦ (polarCoord.symm (oscSigmaSol σ₀ τ, oscThetaSol lam θ₀ τ)).1)
      (fun τ ↦ (polarCoord.symm (oscSigmaSol σ₀ τ, oscThetaSol lam θ₀ τ)).2) t :=
  isAutTwoStateSolAt_oscCart_of_polar (oscSigmaSol_pos hden).le
    (isAutTwoStateSolAt_oscSol lam θ₀ hden.ne')

/-- The unit-circle limit cycle $(\cos(\theta_0 + \lambda t), \sin(\theta_0 + \lambda t))$ solves
the Cartesian oscillator globally on $\mathbb{R}$ with $u(t)^2 + v(t)^2 = 1$. -/
theorem isAutTwoStateSolOn_oscLimitCycle (lam θ₀ : ℝ) :
    IsAutTwoStateSolOn (oscCartOmegaU lam) (oscCartOmegaV lam)
      (fun τ ↦ Real.cos (oscThetaSol lam θ₀ τ)) (fun τ ↦ Real.sin (oscThetaSol lam θ₀ τ)) Set.univ ∧
      ∀ τ : ℝ, Real.cos (oscThetaSol lam θ₀ τ) ^ 2 + Real.sin (oscThetaSol lam θ₀ τ) ^ 2 = 1 := by
  rw [isAutTwoStateSolOn_iff]
  refine ⟨fun t _ ↦ ?_, fun τ ↦ Real.cos_sq_add_sin_sq (oscThetaSol lam θ₀ τ)⟩
  have hden : 0 < 1 + (1 / (1 : ℝ) - 1) * Real.exp (-t) := by norm_num
  simpa [oscSigmaSol_one] using isAutTwoStateSolAt_oscCartSol lam θ₀ hden

/-- Linear evolution $s_\sigma(\mathrm{oscSigmaSol}(\sigma_0, t)) = s_\sigma(\sigma_0) + t$. -/
theorem oscSSigma_oscSigmaSol {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ ≠ 1)
    (hden : 0 < 1 + (1 / σ₀ - 1) * Real.exp (-t)) :
    oscSSigma (oscSigmaSol σ₀ t) = oscSSigma σ₀ + t := by
  have h1σ₀ : 1 - σ₀ ≠ 0 := sub_ne_zero.mpr hσ₀1.symm
  have hexp : Real.exp (-t) ≠ 0 := Real.exp_ne_zero (-t)
  rw [oscSSigma_eq_log_sub, one_sub_oscSigmaSol_eq hσ₀.ne' hden.ne', oscSigmaSol_apply, one_div,
    Real.log_inv, Real.log_div (mul_ne_zero h1σ₀ hexp) (mul_ne_zero hσ₀.ne' hden.ne'),
    Real.log_mul h1σ₀ hexp, Real.log_mul hσ₀.ne' hden.ne', Real.log_exp, oscSSigma_eq_log_sub]; ring

/-- Constancy of `oscEnergy` along closed-form polar trajectories. -/
theorem oscEnergy_oscSol {lam : ℝ} (hlam : lam ≠ 0) (θ₀ : ℝ) {σ₀ t : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ ≠ 1) (hden : 0 < 1 + (1 / σ₀ - 1) * Real.exp (-t)) :
    oscEnergy lam (oscThetaSol lam θ₀ t) (oscSigmaSol σ₀ t) = oscEnergy lam θ₀ σ₀ := by
  rw [oscEnergy_def, sepInternalEnergy_apply, oscSSigma_oscSigmaSol hσ₀ hσ₀1 hden,
    oscSTheta_apply, oscThetaSol_apply, sepInternalEnergy_apply, oscSTheta_apply]
  field_simp [hlam]; ring

/-! ### 3. Orthogonal Phase-Plane Symmetry Generators -/

/-- Angular phase-plane symmetry generator $Y_\theta^{\mathrm{Osc}} = (\lambda, 0)$. -/
def oscGeneratorTheta (lam : ℝ) : ℝ × ℝ := (lam, 0)
theorem oscGeneratorTheta_def (lam : ℝ) : oscGeneratorTheta lam = (lam, 0) := by rfl
@[simp, grind =] theorem oscGeneratorTheta_apply (lam : ℝ) :
    oscGeneratorTheta lam = (lam, 0) := by rfl

/-- Identification of `oscGeneratorTheta` with `sepGeneratorU (oscFu lam) oscFv`. -/
theorem oscGeneratorTheta_eq_sepGeneratorU (lam θ : ℝ) :
    oscGeneratorTheta lam = sepGeneratorU (oscFu lam) oscFv θ := by simp

/-- Radial phase-plane symmetry generator $Y_\sigma = (0, \sigma(1 - \sigma))$. -/
def oscGeneratorSigma (σ : ℝ) : ℝ × ℝ := (0, σ * (1 - σ))
theorem oscGeneratorSigma_def (σ : ℝ) : oscGeneratorSigma σ = (0, σ * (1 - σ)) := by rfl
@[simp, grind =] theorem oscGeneratorSigma_apply (σ : ℝ) :
    oscGeneratorSigma σ = (0, σ * (1 - σ)) := by rfl

/-- Identification of `oscGeneratorSigma` with `sepGeneratorV oscGu oscGv`. -/
theorem oscGeneratorSigma_eq_sepGeneratorV (σ : ℝ) :
    oscGeneratorSigma σ = sepGeneratorV oscGu oscGv σ := by simp

private lemma hasDerivAt_oscGv (σ : ℝ) : HasDerivAt oscGv (1 - 2 * σ) σ := by
  rw [oscGv_def]
  exact ((hasDerivAt_id' σ).fun_mul
    ((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ))).congr_deriv (by ring)

/-- $Y_\theta^{\mathrm{Osc}} = \lambda \partial_\theta$ satisfies `IsPhasePlaneSymmetryAt`. -/
theorem isPhasePlaneSymmetryAt_oscGeneratorTheta (lam θ σ : ℝ) :
    IsPhasePlaneSymmetryAt (oscOmegaTheta lam) oscOmegaSigma
      (fun _ _ ↦ (oscGeneratorTheta lam).1) (fun _ _ ↦ (oscGeneratorTheta lam).2) θ σ := by
  rw [oscOmegaTheta_def, oscOmegaSigma_def]
  simpa only [sepZetaU_apply, oscFu_apply, oscFv_apply, div_one, oscGeneratorTheta_apply] using
    isPhasePlaneSymmetryAt_sepGeneratorU (f_u := oscFu lam) (f_v := oscFv) (g_u := oscGu)
      (g_v := oscGv) (h := fun _ _ ↦ (1 : ℝ)) (hasDerivAt_const θ lam)
      (hasDerivAt_const θ (1 : ℝ)) (hasDerivAt_const σ (1 : ℝ)) (hasDerivAt_oscGv σ)
      (hasDerivAt_const θ (1 : ℝ)) (hasDerivAt_const σ (1 : ℝ)) (by simp)

/-- $Y_\sigma = \sigma(1 - \sigma) \partial_\sigma$ satisfies `IsPhasePlaneSymmetryAt`. -/
theorem isPhasePlaneSymmetryAt_oscGeneratorSigma (lam θ σ : ℝ) :
    IsPhasePlaneSymmetryAt (oscOmegaTheta lam) oscOmegaSigma
      (fun _ y ↦ (oscGeneratorSigma y).1) (fun _ y ↦ (oscGeneratorSigma y).2) θ σ := by
  rw [oscOmegaTheta_def, oscOmegaSigma_def]
  simpa only [sepZetaV_apply, oscGu_apply, oscGv_apply, div_one, oscGeneratorSigma_apply] using
    isPhasePlaneSymmetryAt_sepGeneratorV (f_u := oscFu lam) (f_v := oscFv) (g_u := oscGu)
      (g_v := oscGv) (h := fun _ _ ↦ (1 : ℝ)) (hasDerivAt_const θ lam)
      (hasDerivAt_const θ (1 : ℝ)) (hasDerivAt_const σ (1 : ℝ)) (hasDerivAt_oscGv σ)
      (hasDerivAt_const θ (1 : ℝ)) (hasDerivAt_const σ (1 : ℝ)) (by simp)

/-- Euclidean orthogonality $Y_\theta^{\mathrm{Osc}} \cdot Y_\sigma = 0$. -/
theorem oscGeneratorTheta_inner_oscGeneratorSigma_eq_zero (lam σ : ℝ) :
    (oscGeneratorTheta lam).1 * (oscGeneratorSigma σ).1 +
      (oscGeneratorTheta lam).2 * (oscGeneratorSigma σ).2 = 0 := by simp

/-- Canonical coordinates $(s_\theta, r_\theta) = (\theta / \lambda, \sigma)$ for
$Y_\theta^{\mathrm{Osc}}$ when $\lambda \neq 0$. -/
theorem isCanonicalCoordAt_oscGeneratorTheta {lam : ℝ} (hlam : lam ≠ 0) (θ σ : ℝ) :
    IsCanonicalCoordAt (fun _ _ ↦ (oscGeneratorTheta lam).1) (fun _ _ ↦ (oscGeneratorTheta lam).2)
      (fun x _ ↦ oscSTheta lam x) (fun _ y ↦ y) θ σ := by
  simpa only [sepZetaU_apply, oscFu_apply, oscFv_apply, div_one, oscGeneratorTheta_apply] using
    isCanonicalCoordAt_sepGeneratorU (f_u := oscFu lam) (f_v := oscFv) (s_u := oscSTheta lam)
      (u := θ) (v := σ) hlam (by simp) (hasDerivAt_oscSTheta lam θ)

/-- Canonical coordinates $(s_\sigma, r_\sigma) = (\ln \sigma - \ln |1 - \sigma|, \theta)$ for
$Y_\sigma$ when $\sigma > 0$ and $\sigma \neq 1$. -/
theorem isCanonicalCoordAt_oscGeneratorSigma (θ : ℝ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) :
    IsCanonicalCoordAt (fun _ y ↦ (oscGeneratorSigma y).1) (fun _ y ↦ (oscGeneratorSigma y).2)
      (fun _ y ↦ oscSSigma y) (fun x _ ↦ x) θ σ := by
  simpa only [sepZetaV_apply, oscGu_apply, oscGv_apply, div_one, oscGeneratorSigma_apply] using
    isCanonicalCoordAt_sepGeneratorV (g_u := oscGu) (g_v := oscGv) (s_v := oscSSigma) (u := θ)
      (v := σ) (by simp) (mul_ne_zero hσ0.ne' (sub_ne_zero.mpr hσ1.symm))
      (hasDerivAt_oscSSigma hσ0 hσ1)

/-! ### 4. Finite Point Transformations $\Gamma_{2, \varepsilon}^{\mathrm{Osc}, \theta}$ and
$\Gamma_{2, \varepsilon}^{\mathrm{Osc}, \sigma}$ -/

/-- Finite angular transformation $\Gamma_{2, \varepsilon}^{\mathrm{Osc}, \theta}(\theta, \sigma) =
(\theta + \lambda \varepsilon, \sigma)$. -/
def oscFlowTheta (lam ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + lam * ε, p.2)
theorem oscFlowTheta_def (lam ε : ℝ) (p : ℝ × ℝ) :
    oscFlowTheta lam ε p = (p.1 + lam * ε, p.2) := by rfl
@[simp, grind =] theorem oscFlowTheta_apply (lam ε : ℝ) (p : ℝ × ℝ) :
    oscFlowTheta lam ε p = (p.1 + lam * ε, p.2) := by rfl

/-- Finite radial transformation $\Gamma_{2, \varepsilon}^{\mathrm{Osc}, \sigma}(\theta, \sigma) =
\bigl(\theta, \frac{1}{1 + (1 / \sigma - 1) e^{-\varepsilon}}\bigr)$. -/
noncomputable def oscFlowSigma (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, 1 / (1 + (1 / p.2 - 1) * Real.exp (-ε)))
theorem oscFlowSigma_def (ε : ℝ) (p : ℝ × ℝ) :
    oscFlowSigma ε p = (p.1, 1 / (1 + (1 / p.2 - 1) * Real.exp (-ε))) := by rfl
@[simp, grind =] theorem oscFlowSigma_apply (ε : ℝ) (p : ℝ × ℝ) :
    oscFlowSigma ε p = (p.1, 1 / (1 + (1 / p.2 - 1) * Real.exp (-ε))) := by rfl

/-- The radial component of `oscFlowSigma ε p` equals `oscSigmaSol p.2 ε`. -/
theorem oscFlowSigma_snd_eq_oscSigmaSol (ε : ℝ) (p : ℝ × ℝ) :
    (oscFlowSigma ε p).2 = oscSigmaSol p.2 ε := by rfl

/-- One-parameter additive group law (identity, composition, inverse) for `oscFlowTheta`. -/
theorem oscFlowTheta_group (lam ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    oscFlowTheta lam 0 p = p ∧
      oscFlowTheta lam (ε₁ + ε₂) p = oscFlowTheta lam ε₁ (oscFlowTheta lam ε₂ p) ∧
      oscFlowTheta lam (-ε₁) (oscFlowTheta lam ε₁ p) = p :=
  ⟨by ext <;> simp, Prod.ext (by simp; ring) (by simp), by ext <;> simp⟩

/-- Identity action `oscFlowSigma 0 p = p` for $p_2 \neq 0$. -/
theorem oscFlowSigma_zero {p : ℝ × ℝ} (hp : p.2 ≠ 0) : oscFlowSigma 0 p = p :=
  Prod.ext rfl (oscSol_zero 0 p.1 hp).2

/-- Sharp radial positivity of `oscFlowSigma` on $1 + (1 / p_2 - 1) e^{-\varepsilon} > 0$. -/
theorem oscFlowSigma_snd_pos {ε : ℝ} {p : ℝ × ℝ}
    (hden : 0 < 1 + (1 / p.2 - 1) * Real.exp (-ε)) : 0 < (oscFlowSigma ε p).2 :=
  oscSigmaSol_pos hden

/-- One-parameter composition law and sharp positivity preservation for `oscFlowSigma`. -/
theorem oscFlowSigma_add (ε₁ : ℝ) {ε₂ : ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0)
    (hden₂ : 0 < 1 + (1 / p.2 - 1) * Real.exp (-ε₂)) :
    0 < (oscFlowSigma ε₂ p).2 ∧
      (0 < 1 + (1 / (oscFlowSigma ε₂ p).2 - 1) * Real.exp (-ε₁) ↔
        0 < 1 + (1 / p.2 - 1) * Real.exp (-(ε₁ + ε₂))) ∧
      (1 + (1 / p.2 - 1) * Real.exp (-(ε₁ + ε₂)) ≠ 0 →
        oscFlowSigma (ε₁ + ε₂) p = oscFlowSigma ε₁ (oscFlowSigma ε₂ p)) := by
  have hden_eq := oscSigmaSolDenom_comp hp ε₁ ε₂
  refine ⟨oscFlowSigma_snd_pos hden₂, ?_, fun _ ↦ ?_⟩
  · rw [oscFlowSigma_snd_eq_oscSigmaSol, hden_eq]
  · exact Prod.ext rfl (oscSigmaSol_comp hp ε₁ ε₂).2.symm

/-- Inverse cancellation $\Gamma_{2, -\varepsilon}^{\mathrm{Osc}, \sigma}
(\Gamma_{2, \varepsilon}^{\mathrm{Osc}, \sigma}(p)) = p$ on $p_2 > 0$ and
$1 + (1 / p_2 - 1) e^{-\varepsilon} > 0$. -/
theorem oscFlowSigma_neg_cancel {ε : ℝ} {p : ℝ × ℝ} (hp : 0 < p.2)
    (hden : 0 < 1 + (1 / p.2 - 1) * Real.exp (-ε)) :
    0 < 1 + (1 / (oscFlowSigma ε p).2 - 1) * Real.exp (-(-ε)) ∧
      oscFlowSigma (-ε) (oscFlowSigma ε p) = p := by
  have hadd := oscFlowSigma_add (-ε) hp.ne' hden
  have hpos_inv : 0 < 1 + (1 / p.2 - 1) * Real.exp (-(-ε + ε)) := by
    simpa [neg_add_cancel] using one_div_pos.mpr hp
  exact ⟨hadd.2.1.mpr hpos_inv,
    by rw [← hadd.2.2 hpos_inv.ne', neg_add_cancel, oscFlowSigma_zero hp.ne']⟩

/-- Infinitesimal generator of `oscFlowTheta`: derivative with respect to $\varepsilon$ equals
`oscGeneratorTheta lam`. -/
theorem hasDerivAt_oscFlowTheta (lam ε : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun e ↦ oscFlowTheta lam e p) (oscGeneratorTheta lam) ε := by
  have h1 : HasDerivAt (fun e ↦ p.1 + lam * e) lam ε := by
    simpa only [mul_one] using ((hasDerivAt_id' ε).const_mul lam).const_add p.1
  simpa only [oscFlowTheta_apply, oscGeneratorTheta_apply] using h1.prodMk (hasDerivAt_const ε p.2)

/-- Infinitesimal generator of `oscFlowSigma`: derivative with respect to $\varepsilon$ equals
`oscGeneratorSigma` along the flow. -/
theorem hasDerivAt_oscFlowSigma {ε : ℝ} {p : ℝ × ℝ}
    (hden : 1 + (1 / p.2 - 1) * Real.exp (-ε) ≠ 0) :
    HasDerivAt (fun e ↦ oscFlowSigma e p) (oscGeneratorSigma (oscFlowSigma ε p).2) ε := by
  have hsnd : HasDerivAt (fun e ↦ 1 / (1 + (1 / p.2 - 1) * Real.exp (-e)))
      ((oscFlowSigma ε p).2 * (1 - (oscFlowSigma ε p).2)) ε := by
    simpa only [oscSigmaSol_def, oscFlowSigma_snd_eq_oscSigmaSol] using
      hasDerivAt_oscSigmaSol hden
  simpa only [oscFlowSigma_apply, oscGeneratorSigma_apply] using
    (hasDerivAt_const ε p.1).prodMk hsnd

/-- At $\varepsilon = 0$, the velocity of `oscFlowSigma` equals `oscGeneratorSigma p.2`. -/
theorem hasDerivAt_oscFlowSigma_at_zero {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    HasDerivAt (fun e ↦ oscFlowSigma e p) (oscGeneratorSigma p.2) 0 := by
  have hden : 1 + (1 / p.2 - 1) * Real.exp (-0) ≠ 0 := by simpa using one_div_ne_zero hp
  simpa only [oscFlowSigma_zero hp] using hasDerivAt_oscFlowSigma hden

/-- Canonical coordinate shift $s_\theta \mapsto s_\theta + \varepsilon$ and energy shift
$H_{\mathrm{Osc}} \mapsto H_{\mathrm{Osc}} - \varepsilon$ under `oscFlowTheta`. -/
theorem oscFlowTheta_canonical_and_energy {lam : ℝ} (hlam : lam ≠ 0) (ε : ℝ) (p : ℝ × ℝ) :
    oscSTheta lam (oscFlowTheta lam ε p).1 = oscSTheta lam p.1 + ε ∧
      oscEnergy lam (oscFlowTheta lam ε p).1 (oscFlowTheta lam ε p).2 =
        oscEnergy lam p.1 p.2 - ε := by
  have hs : oscSTheta lam (oscFlowTheta lam ε p).1 = oscSTheta lam p.1 + ε := by
    simp only [oscSTheta_apply, oscFlowTheta_apply]; field_simp [hlam]
  exact ⟨hs, sepInternalEnergy_of_canonicalShift_u hs rfl⟩

/-- Canonical coordinate shift $s_\sigma \mapsto s_\sigma + \varepsilon$ and energy shift
$H_{\mathrm{Osc}} \mapsto H_{\mathrm{Osc}} + \varepsilon$ under `oscFlowSigma`. -/
theorem oscFlowSigma_canonical_and_energy (lam : ℝ) {ε : ℝ} {p : ℝ × ℝ}
    (hσ : 0 < p.2) (hσ1 : p.2 ≠ 1) (hden : 0 < 1 + (1 / p.2 - 1) * Real.exp (-ε)) :
    oscSSigma (oscFlowSigma ε p).2 = oscSSigma p.2 + ε ∧
      oscEnergy lam (oscFlowSigma ε p).1 (oscFlowSigma ε p).2 = oscEnergy lam p.1 p.2 + ε := by
  have hs : oscSSigma (oscFlowSigma ε p).2 = oscSSigma p.2 + ε := oscSSigma_oscSigmaSol hσ hσ1 hden
  exact ⟨hs, sepInternalEnergy_of_canonicalShift_v rfl hs⟩

/-- Preservation of qualitative radial regions ($\sigma < 1$, $\sigma = 1$, $\sigma > 1$) under
`oscFlowSigma`. -/
theorem oscFlowSigma_region_iffs {ε : ℝ} {p : ℝ × ℝ} (hσ : 0 < p.2)
    (hden : 0 < 1 + (1 / p.2 - 1) * Real.exp (-ε)) :
    ((oscFlowSigma ε p).2 < 1 ↔ p.2 < 1) ∧ ((oscFlowSigma ε p).2 = 1 ↔ p.2 = 1) ∧
      (1 < (oscFlowSigma ε p).2 ↔ 1 < p.2) :=
  oscSigmaSol_region_iffs hσ hden

/-- Equivalence of `oscFlowTheta` and `oscFlowSigma` on explicit trajectories to angular rotations
and time translations $t \mapsto t + \varepsilon$ for $\sigma_0 \neq 0$. -/
theorem oscFlow_trajectory_reparam (lam ε θ₀ : ℝ) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (t : ℝ) :
    oscFlowTheta lam ε (oscThetaSol lam θ₀ t, oscSigmaSol σ₀ t) =
        (oscThetaSol lam (θ₀ + lam * ε) t, oscSigmaSol σ₀ t) ∧
      oscFlowSigma ε (oscThetaSol lam θ₀ t, oscSigmaSol σ₀ t) =
        oscFlowTheta lam (-ε) (oscThetaSol lam θ₀ (t + ε), oscSigmaSol σ₀ (t + ε)) ∧
      oscFlowSigma ε (oscThetaSol lam θ₀ t, oscSigmaSol σ₀ t) =
        (oscThetaSol lam (θ₀ - lam * ε) (t + ε), oscSigmaSol σ₀ (t + ε)) := by
  have hcomp : (oscFlowSigma ε (oscThetaSol lam θ₀ t, oscSigmaSol σ₀ t)).2 =
      oscSigmaSol σ₀ (t + ε) := by
    rw [oscFlowSigma_snd_eq_oscSigmaSol, (oscSigmaSol_comp hσ₀ ε t).2, add_comm]
  exact ⟨Prod.ext (by simp; ring) rfl,
    Prod.ext (by simp; ring) (by simpa only [oscFlowTheta_apply] using hcomp),
    Prod.ext (by simp; ring) hcomp⟩

/-- Time-domain transformation invariance under $\Gamma_{3, \varepsilon}^{\mathrm{Osc}, \theta}$
with constant time shift $t \mapsto t + \varepsilon c$: transforming any polar solution
$(\theta, \sigma)$ at $t - \varepsilon c$ by `oscFlowTheta lam ε` yields a polar solution
at $t$. -/
theorem isAutTwoStateSolAt_oscTimeFlowTheta {lam ε c : ℝ} {θ σ : ℝ → ℝ} {t : ℝ}
    (hsol : IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma θ σ (t - ε * c)) :
    IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma
      (fun τ ↦ (oscFlowTheta lam ε (θ (τ - ε * c), σ (τ - ε * c))).1)
      (fun τ ↦ (oscFlowTheta lam ε (θ (τ - ε * c), σ (τ - ε * c))).2) t := by
  have hshift := isAutTwoStateSolAt_comp_add_right
    (ω_u := oscOmegaTheta lam) (ω_v := oscOmegaSigma) (t := t) (ε := -(ε * c))
    (by rw [← sub_eq_add_neg]; exact hsol)
  rw [isAutTwoStateSolAt_iff, oscOmegaTheta_apply, oscOmegaSigma_apply] at hshift ⊢
  refine ⟨?_, by simpa [oscFlowTheta_apply, sub_eq_add_neg] using hshift.2⟩
  simpa [oscFlowTheta_apply, sub_eq_add_neg] using hshift.1.add_const (lam * ε)

/-- Time-domain transformation invariance under $\Gamma_{3, \varepsilon}^{\mathrm{Osc}, \sigma}$
with constant time shift $t \mapsto t + \varepsilon c$: transforming any polar solution
$(\theta, \sigma)$ at $t - \varepsilon c$ with $\sigma(t - \varepsilon c) \neq 0$ and positive
logistic denominator by `oscFlowSigma ε` yields a polar solution at $t$. -/
theorem isAutTwoStateSolAt_oscTimeFlowSigma {lam ε c : ℝ} {θ σ : ℝ → ℝ} {t : ℝ}
    (hsol : IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma θ σ (t - ε * c))
    (hσ0 : σ (t - ε * c) ≠ 0)
    (hden : 1 + (1 / σ (t - ε * c) - 1) * Real.exp (-ε) ≠ 0) :
    IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma
      (fun τ ↦ (oscFlowSigma ε (θ (τ - ε * c), σ (τ - ε * c))).1)
      (fun τ ↦ (oscFlowSigma ε (θ (τ - ε * c), σ (τ - ε * c))).2) t := by
  have hshift := isAutTwoStateSolAt_comp_add_right
    (ω_u := oscOmegaTheta lam) (ω_v := oscOmegaSigma) (t := t) (ε := -(ε * c))
    (by rw [← sub_eq_add_neg]; exact hsol)
  rw [isAutTwoStateSolAt_iff, oscOmegaTheta_apply, oscOmegaSigma_apply] at hshift ⊢
  refine ⟨by simpa [oscFlowSigma_apply, sub_eq_add_neg] using hshift.1, ?_⟩
  have hts : t - ε * c = t + -(ε * c) := sub_eq_add_neg t (ε * c)
  rw [hts] at hσ0 hden
  set s₀ := σ (t + -(ε * c))
  have hd_den : HasDerivAt (fun y : ℝ ↦ 1 + (1 / y - 1) * Real.exp (-ε))
      ((-1 / s₀ ^ 2) * Real.exp (-ε)) s₀ :=
    (((hasDerivAt_one_div (hasDerivAt_id' s₀) hσ0).sub_const 1).mul_const
      (Real.exp (-ε))).const_add 1
  have hcomp := (hasDerivAt_one_div hd_den hden).comp t hshift.2
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
  · set D := 1 + (1 / s₀ - 1) * Real.exp (-ε)
    have h1D : 1 - 1 / D = (1 - s₀) * Real.exp (-ε) / (s₀ * D) := by
      simpa only [oscSigmaSol_apply] using one_sub_oscSigmaSol_eq hσ0 hden
    have hgoal : -(-1 / s₀ ^ 2 * Real.exp (-ε)) / D ^ 2 * (s₀ * (1 - s₀)) =
        (1 / D) * (1 - 1 / D) := by
      rw [h1D]
      field_simp [hσ0, hden]
    simpa only [oscFlowSigma_apply, hts] using hgoal
  · simp [oscFlowSigma_apply, sub_eq_add_neg]

/-- Euclidean 2D rotation induced by `oscFlowTheta` in Cartesian coordinates $(u, v)$. -/
theorem polarCoord_symm_oscFlowTheta (lam ε θ σ : ℝ) :
    polarCoord.symm ((oscFlowTheta lam ε (θ, σ)).2, (oscFlowTheta lam ε (θ, σ)).1) =
      ((polarCoord.symm (σ, θ)).1 * Real.cos (lam * ε) -
        (polarCoord.symm (σ, θ)).2 * Real.sin (lam * ε),
       (polarCoord.symm (σ, θ)).1 * Real.sin (lam * ε) +
        (polarCoord.symm (σ, θ)).2 * Real.cos (lam * ε)) := by
  ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Invariance of polar phase-plane solution curves under `oscFlowTheta`. -/
theorem isPhasePlaneSolAt_oscFlowTheta {lam ε θ : ℝ} {V : ℝ → ℝ}
    (hsol : IsPhasePlaneSolAt (oscOmegaTheta lam) oscOmegaSigma V (θ - lam * ε)) :
    IsPhasePlaneSolAt (oscOmegaTheta lam) oscOmegaSigma (fun x ↦ V (x - lam * ε)) θ := by
  have hlam : lam ≠ 0 := by rw [isPhasePlaneSolAt_iff, oscOmegaTheta_apply] at hsol; exact hsol.1
  rw [oscOmegaTheta_def, oscOmegaSigma_def] at hsol ⊢
  have hψ : HasDerivAt (fun x ↦ x - lam * ε)
      ((oscFu lam (θ - lam * ε) / oscFv (θ - lam * ε)) * (oscFv θ / oscFu lam θ)) θ := by
    have h1 : (oscFu lam (θ - lam * ε) / oscFv (θ - lam * ε)) * (oscFv θ / oscFu lam θ) = 1 := by
      simp [hlam]
    rw [h1]; exact (hasDerivAt_id' θ).sub_const (lam * ε)
  exact isPhasePlaneSolAt_of_canonicalShift_u hsol hψ hlam (by simp) (by simp)

/-- Invariance of polar phase-plane solution curves under `oscFlowSigma`. -/
theorem isPhasePlaneSolAt_oscFlowSigma {lam ε θ : ℝ} {V : ℝ → ℝ}
    (hsol : IsPhasePlaneSolAt (oscOmegaTheta lam) oscOmegaSigma V θ)
    (hV0 : V θ ≠ 0) (hden : 1 + (1 / V θ - 1) * Real.exp (-ε) ≠ 0) :
    IsPhasePlaneSolAt (oscOmegaTheta lam) oscOmegaSigma
      (fun x ↦ (oscFlowSigma ε (x, V x)).2) θ := by
  rw [isPhasePlaneSolAt_iff] at hsol ⊢; rcases hsol with ⟨hlam, hV⟩
  rw [oscOmegaTheta_apply] at hlam ⊢; refine ⟨hlam, ?_⟩
  have hd_den : HasDerivAt (fun y : ℝ ↦ 1 + (1 / y - 1) * Real.exp (-ε))
      ((-1 / (V θ) ^ 2) * Real.exp (-ε)) (V θ) :=
    (((hasDerivAt_one_div (hasDerivAt_id' (V θ)) hV0).sub_const 1).mul_const
      (Real.exp (-ε))).const_add 1
  have hcomp : HasDerivAt (fun x ↦ 1 / (1 + (1 / V x - 1) * Real.exp (-ε)))
      (-((-1 / (V θ) ^ 2) * Real.exp (-ε)) / (1 + (1 / V θ - 1) * Real.exp (-ε)) ^ 2 *
        phasePlaneSlope (oscOmegaTheta lam) oscOmegaSigma θ (V θ)) θ := by
    simpa only [Function.comp_def] using (hasDerivAt_one_div hd_den hden).comp θ hV
  simpa only [oscFlowSigma_apply] using hcomp.congr_deriv (by
    simp only [phasePlaneSlope_apply, oscOmegaTheta_apply, oscOmegaSigma_apply]
    set D := 1 + (1 / V θ - 1) * Real.exp (-ε)
    have hD_sub : D - 1 = (1 / V θ - 1) * Real.exp (-ε) := by dsimp [D]; ring
    have h1D : 1 - 1 / D = (D - 1) / D := by field_simp [hden]
    rw [h1D, hD_sub]; field_simp [hlam, hV0, hden])

/-! ### 5. Time-Domain Lifts $X_\theta^{\mathrm{Osc}}$ and $X_\sigma^{\mathrm{Osc}}$ -/

/-- Time infinitesimal $\xi_\theta(t, \theta, \sigma) = F_\theta(H_{\mathrm{Osc}}(\theta, \sigma))$
lifting $Y_\theta^{\mathrm{Osc}}$ to $X_\theta^{\mathrm{Osc}}$. -/
noncomputable def oscLiftTheta (lam : ℝ) (F_θ : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun _ θ σ ↦ F_θ (oscEnergy lam θ σ)
theorem oscLiftTheta_def (lam : ℝ) (F_θ : ℝ → ℝ) :
    oscLiftTheta lam F_θ = fun _ θ σ ↦ F_θ (oscEnergy lam θ σ) := by rfl
@[simp, grind =] theorem oscLiftTheta_apply (lam : ℝ) (F_θ : ℝ → ℝ) (t θ σ : ℝ) :
    oscLiftTheta lam F_θ t θ σ = F_θ (oscEnergy lam θ σ) := by rfl

/-- Time infinitesimal $\xi_\sigma(t, \theta, \sigma) = F_\sigma(H_{\mathrm{Osc}}(\theta, \sigma))$
lifting $Y_\sigma$ to $X_\sigma^{\mathrm{Osc}}$. -/
noncomputable def oscLiftSigma (lam : ℝ) (F_σ : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun _ θ σ ↦ F_σ (oscEnergy lam θ σ)
theorem oscLiftSigma_def (lam : ℝ) (F_σ : ℝ → ℝ) :
    oscLiftSigma lam F_σ = fun _ θ σ ↦ F_σ (oscEnergy lam θ σ) := by rfl
@[simp, grind =] theorem oscLiftSigma_apply (lam : ℝ) (F_σ : ℝ → ℝ) (t θ σ : ℝ) :
    oscLiftSigma lam F_σ t θ σ = F_σ (oscEnergy lam θ σ) := by rfl

/-- For any $F_\theta$ differentiable at $H_{\mathrm{Osc}}(\theta, \sigma)$, `oscLiftTheta lam F_θ`
solves the lifting PDE `IsLiftingSolutionAt` for `oscGeneratorTheta lam`. -/
theorem isLiftingSolutionAt_oscLiftTheta {lam : ℝ} {F_θ : ℝ → ℝ} (t θ : ℝ) {σ : ℝ}
    (hlam : lam ≠ 0) (hσ0 : 0 < σ) (hσ1 : σ ≠ 1)
    (hF : DifferentiableAt ℝ F_θ (oscEnergy lam θ σ)) :
    IsLiftingSolutionAt (oscOmegaTheta lam) oscOmegaSigma
      (fun _ _ ↦ (oscGeneratorTheta lam).1) (fun _ _ ↦ (oscGeneratorTheta lam).2)
      (oscLiftTheta lam F_θ) t θ σ := by
  rw [oscOmegaTheta_def, oscOmegaSigma_def, oscLiftTheta_def]
  have hΦ : HasFDerivAt (fun p : ℝ × ℝ ↦ F_θ p.2)
      (deriv F_θ (oscEnergy lam θ σ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (θ, sepInternalEnergy (oscSTheta lam) oscSSigma θ σ) := by
    rw [← oscEnergy_def]
    simpa only [Function.comp_def] using hF.hasDerivAt.comp_hasFDerivAt
      (θ, oscEnergy lam θ σ) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  simpa only [← oscEnergy_def, sepZetaU_apply, oscFu_apply, oscFv_apply, div_one,
    oscGeneratorTheta_apply] using isLiftingSolutionAt_sepGeneratorU_unit_h_of_comp
      (f_u := oscFu lam) (f_v := oscFv) (g_u := oscGu) (g_v := oscGv) (s_u := oscSTheta lam)
      (s_v := oscSSigma) (Φ := fun _ c ↦ F_θ c) (t := t) (hasDerivAt_const θ lam)
      (hasDerivAt_const θ (1 : ℝ)) (hasDerivAt_const σ (1 : ℝ)) hlam (by simp) (by simp)
      (mul_ne_zero hσ0.ne' (sub_ne_zero.mpr hσ1.symm)) (hasDerivAt_oscSTheta lam θ)
      (hasDerivAt_oscSSigma hσ0 hσ1) hΦ (by simp)

/-- For any $F_\theta$ differentiable at $H_{\mathrm{Osc}}(\theta, \sigma)$, the lifted vector
field $X_\theta^{\mathrm{Osc}} = F_\theta(H_{\mathrm{Osc}}) \partial_t + \lambda \partial_\theta$
satisfies `IsTimeDomainSymmetryAt`. -/
theorem isTimeDomainSymmetryAt_oscLiftTheta {lam : ℝ} {F_θ : ℝ → ℝ} (t θ : ℝ) {σ : ℝ}
    (hlam : lam ≠ 0) (hσ0 : 0 < σ) (hσ1 : σ ≠ 1)
    (hF : DifferentiableAt ℝ F_θ (oscEnergy lam θ σ)) :
    IsTimeDomainSymmetryAt (oscOmegaTheta lam) oscOmegaSigma (oscLiftTheta lam F_θ)
      (fun _ _ _ ↦ (oscGeneratorTheta lam).1) (fun _ _ _ ↦ (oscGeneratorTheta lam).2) t θ σ :=
  (isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt (by simpa using hlam)
    (isPhasePlaneSymmetryAt_oscGeneratorTheta lam θ σ)).mpr
    (isLiftingSolutionAt_oscLiftTheta t θ hlam hσ0 hσ1 hF)

/-- For any $F_\sigma$ differentiable at $H_{\mathrm{Osc}}(\theta, \sigma)$, `oscLiftSigma lam F_σ`
solves the lifting PDE `IsLiftingSolutionAt` for `oscGeneratorSigma`. -/
theorem isLiftingSolutionAt_oscLiftSigma {lam : ℝ} {F_σ : ℝ → ℝ} (t θ : ℝ) {σ : ℝ}
    (hlam : lam ≠ 0) (hσ0 : 0 < σ) (hσ1 : σ ≠ 1)
    (hF : DifferentiableAt ℝ F_σ (oscEnergy lam θ σ)) :
    IsLiftingSolutionAt (oscOmegaTheta lam) oscOmegaSigma
      (fun _ y ↦ (oscGeneratorSigma y).1) (fun _ y ↦ (oscGeneratorSigma y).2)
      (oscLiftSigma lam F_σ) t θ σ := by
  rw [oscOmegaTheta_def, oscOmegaSigma_def, oscLiftSigma_def]
  have hΨ : HasFDerivAt (fun p : ℝ × ℝ ↦ F_σ p.2)
      (deriv F_σ (oscEnergy lam θ σ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (σ, sepInternalEnergy (oscSTheta lam) oscSSigma θ σ) := by
    rw [← oscEnergy_def]
    simpa only [Function.comp_def] using hF.hasDerivAt.comp_hasFDerivAt
      (σ, oscEnergy lam θ σ) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  simpa only [← oscEnergy_def, sepZetaV_apply, oscGu_apply, oscGv_apply, div_one,
    oscGeneratorSigma_apply] using isLiftingSolutionAt_sepGeneratorV_unit_h_of_comp
      (f_u := oscFu lam) (f_v := oscFv) (g_u := oscGu) (g_v := oscGv) (s_u := oscSTheta lam)
      (s_v := oscSSigma) (Ψ := fun _ c ↦ F_σ c) (t := t) (hasDerivAt_const θ lam)
      (hasDerivAt_const σ (1 : ℝ)) hlam (by simp) (mul_ne_zero hσ0.ne' (sub_ne_zero.mpr hσ1.symm))
      (hasDerivAt_oscSTheta lam θ) (hasDerivAt_oscSSigma hσ0 hσ1) hΨ (by simp)

/-- For any $F_\sigma$ differentiable at $H_{\mathrm{Osc}}(\theta, \sigma)$, the lifted vector
field $X_\sigma^{\mathrm{Osc}} = F_\sigma(H_{\mathrm{Osc}}) \partial_t + \sigma(1 - \sigma)
\partial_\sigma$ satisfies `IsTimeDomainSymmetryAt`. -/
theorem isTimeDomainSymmetryAt_oscLiftSigma {lam : ℝ} {F_σ : ℝ → ℝ} (t θ : ℝ) {σ : ℝ}
    (hlam : lam ≠ 0) (hσ0 : 0 < σ) (hσ1 : σ ≠ 1)
    (hF : DifferentiableAt ℝ F_σ (oscEnergy lam θ σ)) :
    IsTimeDomainSymmetryAt (oscOmegaTheta lam) oscOmegaSigma (oscLiftSigma lam F_σ)
      (fun _ _ y ↦ (oscGeneratorSigma y).1) (fun _ _ y ↦ (oscGeneratorSigma y).2) t θ σ :=
  (isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt (by simpa using hlam)
    (isPhasePlaneSymmetryAt_oscGeneratorSigma lam θ σ)).mpr
    (isLiftingSolutionAt_oscLiftSigma t θ hlam hσ0 hσ1 hF)

/-- Constancy of `oscLiftTheta` and `oscLiftSigma` along explicit trajectories. -/
theorem oscLift_const_along_sol {lam : ℝ} (hlam : lam ≠ 0) (F : ℝ → ℝ) (θ₀ : ℝ) {σ₀ t : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ ≠ 1) (hden : 0 < 1 + (1 / σ₀ - 1) * Real.exp (-t)) :
    oscLiftTheta lam F t (oscThetaSol lam θ₀ t) (oscSigmaSol σ₀ t) = F (oscEnergy lam θ₀ σ₀) ∧
      oscLiftSigma lam F t (oscThetaSol lam θ₀ t) (oscSigmaSol σ₀ t) = F (oscEnergy lam θ₀ σ₀) := by
  simp only [oscLiftTheta_apply, oscLiftSigma_apply, oscEnergy_oscSol hlam θ₀ hσ₀ hσ₀1 hden,
    and_self]

/-- Zero time derivative of `oscLiftTheta` and `oscLiftSigma` along any polar solution. -/
theorem hasDerivAt_oscLift_autSol_eq_zero {lam : ℝ} {F : ℝ → ℝ} {θ σ : ℝ → ℝ} {t : ℝ}
    (hsol : IsAutTwoStateSolAt (oscOmegaTheta lam) oscOmegaSigma θ σ t)
    (hlam : lam ≠ 0) (hσ0 : 0 < σ t) (hσ1 : σ t ≠ 1)
    (hF : DifferentiableAt ℝ F (oscEnergy lam (θ t) (σ t))) :
    HasDerivAt (fun τ ↦ oscLiftTheta lam F τ (θ τ) (σ τ)) 0 t ∧
      HasDerivAt (fun τ ↦ oscLiftSigma lam F τ (θ τ) (σ τ)) 0 t := by
  have hcomp : HasDerivAt (fun τ ↦ F (oscEnergy lam (θ τ) (σ τ))) 0 t := by
    simpa only [Function.comp_def, mul_zero] using
      hF.hasDerivAt.comp t (hasDerivAt_oscEnergy_autSol_eq_zero hsol hlam hσ0 hσ1)
  exact ⟨by simpa only [oscLiftTheta_apply] using hcomp,
    by simpa only [oscLiftSigma_apply] using hcomp⟩

/-! ### 6. Concrete Non-Vacuity and Benchmark Witnesses -/

/-- Polar decomposition of $(u_0, v_0) = (2, 2)$ into $(\sigma_0, \theta_0) = (2 \sqrt{2},
\pi / 4)$ with $\sigma_0 > 1$ outside the unit limit cycle. -/
theorem fig1_polarCoord_initial :
    polarCoord.symm (2 * Real.sqrt 2, Real.pi / 4) = (2, 2) ∧
      polarCoord (2, 2) = (2 * Real.sqrt 2, Real.pi / 4) ∧ 1 < 2 * Real.sqrt 2 := by
  have hsymm : polarCoord.symm (2 * Real.sqrt 2, Real.pi / 4) = (2, 2) := by
    ext <;> simp only [polarCoord_symm_apply, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
      calc
        2 * Real.sqrt 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 * Real.sqrt 2 := by ring
        _ = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  have htgt : (2 * Real.sqrt 2, Real.pi / 4) ∈ polarCoord.target := by
    rw [polarCoord_target]; exact ⟨hpos, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hgt : 1 < 2 * Real.sqrt 2 := by
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hsymm, by rw [← hsymm, polarCoord.right_inv htgt], hgt⟩

/-- Concrete angular-symmetry witness at $\lambda = 1$, $(\theta_0, \sigma_0) = (\pi / 4,
2 \sqrt{2})$, $\varepsilon = \pi / 6$, and $F_\theta = 1$. -/
theorem fig1_theta_witness (t : ℝ) :
    IsPhasePlaneSymmetryAt (oscOmegaTheta 1) oscOmegaSigma
      (fun _ _ ↦ (oscGeneratorTheta 1).1) (fun _ _ ↦ (oscGeneratorTheta 1).2)
      (Real.pi / 4) (2 * Real.sqrt 2) ∧
    IsLiftingSolutionAt (oscOmegaTheta 1) oscOmegaSigma
      (fun _ _ ↦ (oscGeneratorTheta 1).1) (fun _ _ ↦ (oscGeneratorTheta 1).2)
      (oscLiftTheta 1 (fun _ ↦ 1)) t (Real.pi / 4) (2 * Real.sqrt 2) ∧
    IsTimeDomainSymmetryAt (oscOmegaTheta 1) oscOmegaSigma (oscLiftTheta 1 (fun _ ↦ 1))
      (fun _ _ _ ↦ (oscGeneratorTheta 1).1) (fun _ _ _ ↦ (oscGeneratorTheta 1).2)
      t (Real.pi / 4) (2 * Real.sqrt 2) ∧
    oscEnergy 1 (oscFlowTheta 1 (Real.pi / 6) (Real.pi / 4, 2 * Real.sqrt 2)).1
        (oscFlowTheta 1 (Real.pi / 6) (Real.pi / 4, 2 * Real.sqrt 2)).2 =
      oscEnergy 1 (Real.pi / 4) (2 * Real.sqrt 2) - Real.pi / 6 ∧
    1 < (oscFlowTheta 1 (Real.pi / 6) (Real.pi / 4, 2 * Real.sqrt 2)).2 := by
  have hgt : 1 < 2 * Real.sqrt 2 := fig1_polarCoord_initial.2.2
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  exact ⟨isPhasePlaneSymmetryAt_oscGeneratorTheta 1 (Real.pi / 4) (2 * Real.sqrt 2),
    isLiftingSolutionAt_oscLiftTheta t (Real.pi / 4) one_ne_zero hpos hgt.ne'
      (differentiableAt_const 1),
    isTimeDomainSymmetryAt_oscLiftTheta t (Real.pi / 4) one_ne_zero hpos hgt.ne'
      (differentiableAt_const 1),
    (oscFlowTheta_canonical_and_energy one_ne_zero (Real.pi / 6)
      (Real.pi / 4, 2 * Real.sqrt 2)).2, hgt⟩

/-- Concrete radial-symmetry witness at $\lambda = 1$, $(\theta_0, \sigma_0) = (\pi / 4,
2 \sqrt{2})$, $\varepsilon = 3 / 4$, and $F_\sigma = 1$. -/
theorem fig1_sigma_witness (t : ℝ) :
    IsPhasePlaneSymmetryAt (oscOmegaTheta 1) oscOmegaSigma
      (fun _ y ↦ (oscGeneratorSigma y).1) (fun _ y ↦ (oscGeneratorSigma y).2)
      (Real.pi / 4) (2 * Real.sqrt 2) ∧
    IsLiftingSolutionAt (oscOmegaTheta 1) oscOmegaSigma
      (fun _ y ↦ (oscGeneratorSigma y).1) (fun _ y ↦ (oscGeneratorSigma y).2)
      (oscLiftSigma 1 (fun _ ↦ 1)) t (Real.pi / 4) (2 * Real.sqrt 2) ∧
    IsTimeDomainSymmetryAt (oscOmegaTheta 1) oscOmegaSigma (oscLiftSigma 1 (fun _ ↦ 1))
      (fun _ _ y ↦ (oscGeneratorSigma y).1) (fun _ _ y ↦ (oscGeneratorSigma y).2)
      t (Real.pi / 4) (2 * Real.sqrt 2) ∧
    oscEnergy 1 (oscFlowSigma (3 / 4) (Real.pi / 4, 2 * Real.sqrt 2)).1
        (oscFlowSigma (3 / 4) (Real.pi / 4, 2 * Real.sqrt 2)).2 =
      oscEnergy 1 (Real.pi / 4) (2 * Real.sqrt 2) + 3 / 4 ∧
    1 < (oscFlowSigma (3 / 4) (Real.pi / 4, 2 * Real.sqrt 2)).2 := by
  have hgt : 1 < 2 * Real.sqrt 2 := fig1_polarCoord_initial.2.2
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  have hden := (oscSigmaDenom_pos_of_nonneg hpos (by norm_num : (0 : ℝ) ≤ 3 / 4)).1
  exact ⟨isPhasePlaneSymmetryAt_oscGeneratorSigma 1 (Real.pi / 4) (2 * Real.sqrt 2),
    isLiftingSolutionAt_oscLiftSigma t (Real.pi / 4) one_ne_zero hpos hgt.ne'
      (differentiableAt_const 1),
    isTimeDomainSymmetryAt_oscLiftSigma t (Real.pi / 4) one_ne_zero hpos hgt.ne'
      (differentiableAt_const 1),
    (oscFlowSigma_canonical_and_energy 1 hpos hgt.ne' hden).2,
    (oscFlowSigma_region_iffs hpos hden).2.2.mpr hgt⟩

/-- Forward-time Cartesian trajectory from $(2, 2)$ at $\lambda = 1$ solves the Cartesian
oscillator ODE for all $t \ge 0$ with constant internal energy. -/
theorem fig1_cart_trajectory_solOn :
    IsAutTwoStateSolOn (oscCartOmegaU 1) (oscCartOmegaV 1)
      (fun τ ↦ (polarCoord.symm
        (oscSigmaSol (2 * Real.sqrt 2) τ, oscThetaSol 1 (Real.pi / 4) τ)).1)
      (fun τ ↦ (polarCoord.symm
        (oscSigmaSol (2 * Real.sqrt 2) τ, oscThetaSol 1 (Real.pi / 4) τ)).2) (Set.Ici 0) ∧
    polarCoord.symm (oscSigmaSol (2 * Real.sqrt 2) 0, oscThetaSol 1 (Real.pi / 4) 0) = (2, 2) ∧
    ∀ t ≥ 0, oscEnergy 1 (oscThetaSol 1 (Real.pi / 4) t) (oscSigmaSol (2 * Real.sqrt 2) t) =
      oscEnergy 1 (Real.pi / 4) (2 * Real.sqrt 2) := by
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  have hne1 : (2 * Real.sqrt 2 : ℝ) ≠ 1 := fig1_polarCoord_initial.2.2.ne'
  rw [isAutTwoStateSolOn_iff]
  refine ⟨fun t ht ↦ isAutTwoStateSolAt_oscCartSol 1 (Real.pi / 4)
    (oscSigmaDenom_pos_of_nonneg hpos ht).1, ?_, fun t ht ↦
    oscEnergy_oscSol one_ne_zero (Real.pi / 4) hpos hne1 (oscSigmaDenom_pos_of_nonneg hpos ht).1⟩
  have h0 := oscSol_zero 1 (Real.pi / 4) hpos.ne'
  rw [h0.1, h0.2, fig1_polarCoord_initial.1]

end Papers.arxiv_2302_10053
