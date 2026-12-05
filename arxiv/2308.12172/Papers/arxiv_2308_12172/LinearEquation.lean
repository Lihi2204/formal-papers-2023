module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Kozyreff, "Multiple-scale analysis of the simplest large-delay differential equation",
arXiv:2308.12172 (2023), https://arxiv.org/abs/2308.12172v1. Original paper copyright (c) 2023
Gregory Kozyreff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.RetardedEquation
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Delay-Differential Equation, Fundamental Diffusion Solution, and Linear Spectrum

This module formalizes Section 1 (setup and fundamental diffusion / envelope formulas) and the
exact linear spectral theory of Section 2 of Gregory Kozyreff,
*Multiple-scale analysis of the simplest large-delay differential equation* (`arXiv:2308.12172`,
`KozySIREV2023pourArxiv.tex`).

## Main declarations

* `Papers.arxiv_2308_12172.simpleDDEField`,
  `Papers.arxiv_2308_12172.isRetardedLipschitz_simpleDDEField`,
  `Papers.arxiv_2308_12172.exists_isGlobalRetardedSol_simpleDDE`,
  `Papers.arxiv_2308_12172.dimensional_rescaling_simpleDDE_iff`: the linear retarded DDE
  `y'(t) + y(t) = r * y(t - T)` modeled directly on `ODE.IsGlobalRetardedSol`, with history
  Lipschitz bound `1 + |r|`, global existence/uniqueness from any continuous initial history on
  `[-T, 0]`, and dimensional time rescaling `T = T̄ / t̄ᵢ`.
* `Papers.arxiv_2308_12172.diffusionGreen`,
  `Papers.arxiv_2308_12172.hasDerivAt_diffusionGreen_z`,
  `Papers.arxiv_2308_12172.hasDerivAt_diffusionGreen_s`,
  `Papers.arxiv_2308_12172.hasDerivAt_diffusionGreen_s_deriv`,
  `Papers.arxiv_2308_12172.diffusionGreen_satisfies_pde`,
  `Papers.arxiv_2308_12172.diffusionGreen_eq_tauCeti_heatKernel`: the Gaussian fundamental
  solution `Y(s, z) = exp(-(s + s₀)² / (2(z - z₀))) / √(2π(z - z₀))` solving
  `∂_z Y = (1/2) ∂_s² Y` and its exact identification with
  `TauCeti.heatKernel ((z - z₀) / 2) (s + s₀)`.
* `Papers.arxiv_2308_12172.multiscaleFactor`,
  `Papers.arxiv_2308_12172.multiscaleFactor_eval_eq`,
  `Papers.arxiv_2308_12172.diffusionGreen_peak_scaling`,
  `Papers.arxiv_2308_12172.multiscaleFactor_mul_peak`: the multiple-scale prefactor
  `r ^ s * exp(-(log r)² * z / 2)`, peak-amplitude envelope scaling, and the sign/factor-of-2
  discrepancy in eq. `\label{maxpeakr}` of the preprint (see `README.md#formalization-notes`).
* `Papers.arxiv_2308_12172.expSol_satisfies_simpleDDE_iff`,
  `Papers.arxiv_2308_12172.charEq_iff_lambertForm`,
  `Papers.arxiv_2308_12172.real_charEq_iff_lambertW`,
  `Papers.arxiv_2308_12172.charEq_iff_realIm`,
  `Papers.arxiv_2308_12172.diffusionMode_satisfies_pde_iff`,
  `Papers.arxiv_2308_12172.diffusionMode_periodic_iff`: exact exponential spectrum, Lambert-`W`
  reduction `u * exp u = r * T * exp T`, real/imaginary decomposition
  `σ/T + 1 = r * exp(-σ) * cos ω`, `ω/T + r * exp(-σ) * sin ω = 0`, and periodic diffusion
  dispersion relation `κ = -Λ² / 2` with `Λ = 2π n`.

## Source correspondence

* `KozySIREV2023pourArxiv.tex`:
  - eq. `\label{simple}` (lines 110–114): `simpleDDEField`, `isRetardedLipschitz_simpleDDEField`,
    `exists_isGlobalRetardedSol_simpleDDE`, `eqOn_of_isGlobalRetardedSol_simpleDDE`,
    `dimensional_rescaling_simpleDDE_iff`.
  - eqs. `\label{sol}`, `\label{intro:diffusion}` (lines 131–140): `multiscaleFactor`,
    `diffusionMode_satisfies_pde_iff`, `diffusionMode_periodic_iff`.
  - eqs. `\label{gaussian}`, `\label{maxpeakr}` (lines 159–181):
    `diffusionGreen`, `diffusionGreen_satisfies_pde`, `diffusionGreen_eq_tauCeti_heatKernel`,
    `gaussianInitial_coord_transform`, `diffusionGreen_peak_scaling`, `multiscaleFactor_eval_eq`,
    `multiscaleFactor_mul_peak`, `peakEnvelope_discrepancy_witness`.
  - eqs. `\label{eq:char}`, `\label{eq:realim}` (lines 218–245):
    `expSol_satisfies_simpleDDE_iff`, `charEq_iff_lambertForm`, `real_charEq_iff_lambertW`,
    `principalRoot_r_one`, `charEq_iff_realIm`.

## Formalization Notes

In eq. `\label{maxpeakr}` (line 179), substituting `s = t / (T + 1)` and `z = t / T³` into
`r ^ s * exp(-ln(r)² * z / 2)` from eq. `\label{sol}` (line 132) yields
`r ^ (t * (1 / (T + 1) - ln(r) / (2 * T³)))` rather than
`r ^ (t * (1 / (T + 1) + ln(r) / T³))` (both the sign and the factor `1/2` differ). Both the
exact substitution identity (`multiscaleFactor_eval_eq`) and a concrete witness of the
discrepancy (`peakEnvelope_discrepancy_witness`) are proved here; see
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory ODE Real Set
open scoped Real

namespace Papers.arxiv_2308_12172

/-! ### 1. The linear delay differential equation `y'(t) + y(t) = r * y(t - T)` -/

section SimpleDDE

/-- The history vector field `f(φ) = -φ(0) + r * φ(-T)` corresponding to the linear
delay-differential equation `y'(t) + y(t) = r * y(t - T)`. -/
def simpleDDEField (r T : ℝ) (φ : ℝ → ℝ) : ℝ :=
  -φ 0 + r * φ (-T)

/-- Definitional unfolding of `simpleDDEField`. -/
lemma simpleDDEField_def (r T : ℝ) (φ : ℝ → ℝ) :
    simpleDDEField r T φ = -φ 0 + r * φ (-T) := rfl

/-- Evaluation of `simpleDDEField` on a history segment `x_t`. -/
@[simp, grind =]
lemma simpleDDEField_historySegment (r T : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    simpleDDEField r T (historySegment x t) = -x t + r * x (t - T) := by
  simp [simpleDDEField, historySegment_apply, sub_eq_add_neg]

/-- `simpleDDEField r T` is history-Lipschitz with delay `T` and constant `1 + |r|` whenever
`T ≥ 0`. -/
theorem isRetardedLipschitz_simpleDDEField (r : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsRetardedLipschitz (simpleDDEField r T) T (1 + |r|) := by
  refine ⟨by positivity, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have hcont : ContinuousOn (φ₁ - φ₂) (Icc (-T) 0) := hφ₁.sub hφ₂
  have h0 : ‖(φ₁ - φ₂) 0‖ ≤ historySupNorm T (φ₁ - φ₂) :=
    norm_apply_le_historySupNorm hcont ⟨neg_nonpos.mpr hT, le_rfl⟩
  have hnegT : ‖(φ₁ - φ₂) (-T)‖ ≤ historySupNorm T (φ₁ - φ₂) :=
    norm_apply_le_historySupNorm hcont ⟨le_rfl, neg_nonpos.mpr hT⟩
  have hdiff : simpleDDEField r T φ₁ - simpleDDEField r T φ₂ =
      -(φ₁ - φ₂) 0 + r * (φ₁ - φ₂) (-T) := by
    simp only [simpleDDEField, Pi.sub_apply]
    ring
  rw [hdiff]
  calc ‖-(φ₁ - φ₂) 0 + r * (φ₁ - φ₂) (-T)‖
      ≤ ‖-(φ₁ - φ₂) 0‖ + ‖r * (φ₁ - φ₂) (-T)‖ := norm_add_le _ _
    _ = ‖(φ₁ - φ₂) 0‖ + |r| * ‖(φ₁ - φ₂) (-T)‖ := by
        rw [norm_neg, norm_mul, Real.norm_eq_abs r]
    _ ≤ historySupNorm T (φ₁ - φ₂) + |r| * historySupNorm T (φ₁ - φ₂) :=
        add_le_add h0 (mul_le_mul_of_nonneg_left hnegT (abs_nonneg r))
    _ = (1 + |r|) * historySupNorm T (φ₁ - φ₂) := by ring

/-- Global existence of a solution to `y'(t) + y(t) = r * y(t - T)` for any delay `T ≥ 0` and any
initial history `ψ` continuous on `[-T, 0]`. -/
theorem exists_isGlobalRetardedSol_simpleDDE (r : ℝ) {T : ℝ} (hT : 0 ≤ T) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc (-T) 0)) :
    ∃ y : ℝ → ℝ, IsGlobalRetardedSol T (simpleDDEField r T) ψ y :=
  exists_isGlobalRetardedSol_of_isRetardedLipschitz hT (isRetardedLipschitz_simpleDDEField r hT) hψ

/-- Global uniqueness of solutions to `y'(t) + y(t) = r * y(t - T)` on `[-T, ∞)`. -/
theorem eqOn_of_isGlobalRetardedSol_simpleDDE (r : ℝ) {T : ℝ} (hT : 0 ≤ T) {ψ y₁ y₂ : ℝ → ℝ}
    (h₁ : IsGlobalRetardedSol T (simpleDDEField r T) ψ y₁)
    (h₂ : IsGlobalRetardedSol T (simpleDDEField r T) ψ y₂) :
    EqOn y₁ y₂ (Ici (-T)) :=
  eqOn_of_isGlobalRetardedSol hT (isRetardedLipschitz_simpleDDEField r hT) h₁ h₂ (eqOn_refl _ _)

/-- A global solution of `simpleDDEField r T` satisfies `y'(t) + y(t) = r * y(t - T)` at every
strictly positive time `t > 0`. -/
theorem hasDerivAt_add_self_eq_of_isGlobalRetardedSol {r T : ℝ} {ψ y : ℝ → ℝ}
    (hy : IsGlobalRetardedSol T (simpleDDEField r T) ψ y) {t : ℝ} (ht : 0 < t) :
    deriv y t + y t = r * y (t - T) := by
  have hd : deriv y t = -y t + r * y (t - T) := by
    simpa [simpleDDEField_historySegment] using (hy.hasDerivAt ht).deriv
  linarith

/-- Dimensional rescaling (Section 2, line 271 & Section 4, line 524): rescaling physical time
`t̃ = t̄ᵢ * t` with intrinsic relaxation scale `t̄ᵢ > 0`, delay `T̄`, and normalized delay
`T = T̄ / t̄ᵢ` transforms `t̄ᵢ * u'(t̃) + u(t̃) = r * u(t̃ - T̄)` into `y'(t) + y(t) = r * y(t - T)`
for `y(t) = u(t̄ᵢ * t)`. -/
theorem dimensional_rescaling_simpleDDE_iff {t_i T_bar r : ℝ} (hti : t_i ≠ 0) (u : ℝ → ℝ)
    (hu : Differentiable ℝ u) (t : ℝ) :
    t_i * deriv u (t_i * t) + u (t_i * t) = r * u (t_i * t - T_bar) ↔
      deriv (fun s : ℝ ↦ u (t_i * s)) t + u (t_i * t) = r * u (t_i * (t - T_bar / t_i)) := by
  have hd : deriv (fun s : ℝ ↦ u (t_i * s)) t = t_i * deriv u (t_i * t) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ t_i * s) t_i t := by
      simpa using (hasDerivAt_id t).const_mul t_i
    have h2 := (hu.differentiableAt.hasDerivAt (x := t_i * t)).comp t h1
    simpa [Function.comp_def, mul_comm] using h2.deriv
  have hdel : t_i * (t - T_bar / t_i) = t_i * t - T_bar := by
    field_simp [hti]
  rw [hd, hdel]

end SimpleDDE

/-! ### 2. Fundamental solution of the diffusion equation `∂_z Y = (1/2) ∂_s² Y` and envelopes -/

section DiffusionGreen

/-- The Gaussian fundamental solution
`Y(s, z) = exp(-(s + s₀)² / (2(z - z₀))) / √(2π(z - z₀))` of the 1D diffusion equation
`∂_z Y = (1/2) ∂_s² Y` centered at `(-s₀, z₀)`. -/
def diffusionGreen (s₀ z₀ s z : ℝ) : ℝ :=
  Real.exp (-((s + s₀) ^ 2) / (2 * (z - z₀))) / √(2 * π * (z - z₀))

/-- Definitional unfolding of `diffusionGreen`. -/
lemma diffusionGreen_def (s₀ z₀ s z : ℝ) :
    diffusionGreen s₀ z₀ s z =
      Real.exp (-((s + s₀) ^ 2) / (2 * (z - z₀))) / √(2 * π * (z - z₀)) := rfl

/-- Exact identification of `diffusionGreen s₀ z₀ s z` with `TauCeti.heatKernel` evaluated at
diffusive time `(z - z₀) / 2` and displacement `s + s₀` on `ℝ`. -/
theorem diffusionGreen_eq_tauCeti_heatKernel (s₀ z₀ s : ℝ) {z : ℝ} (hz : z₀ < z) :
    diffusionGreen s₀ z₀ s z = TauCeti.heatKernel ((z - z₀) / 2) (s + s₀) := by
  have hdz : 0 < z - z₀ := sub_pos.mpr hz
  have h2pi : 0 < 2 * π * (z - z₀) := by positivity
  rw [diffusionGreen_def, TauCeti.heatKernel_apply]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  rw [hfin, Real.norm_eq_abs, sq_abs]
  have h4 : 4 * π * ((z - z₀) / 2) = 2 * π * (z - z₀) := by ring
  have h4' : 4 * ((z - z₀) / 2) = 2 * (z - z₀) := by ring
  rw [h4, h4']
  have hrpow : (2 * π * (z - z₀)) ^ (-(1 : ℝ) / 2) = (√(2 * π * (z - z₀)))⁻¹ := by
    rw [neg_div, Real.rpow_neg h2pi.le, ← Real.sqrt_eq_rpow]
  rw [hrpow, div_eq_inv_mul]

/-- The fundamental solution `diffusionGreen` is strictly positive for `z > z₀`. -/
theorem diffusionGreen_pos (s₀ z₀ s : ℝ) {z : ℝ} (hz : z₀ < z) :
    0 < diffusionGreen s₀ z₀ s z := by
  rw [diffusionGreen_def]
  have hdz : 0 < z - z₀ := sub_pos.mpr hz
  positivity

/-- At the peak `s = -s₀`, `diffusionGreen` decays as `1 / √(2π(z - z₀))`. -/
theorem diffusionGreen_at_peak (s₀ z₀ z : ℝ) :
    diffusionGreen s₀ z₀ (-s₀) z = 1 / √(2 * π * (z - z₀)) := by
  simp [diffusionGreen_def]

/-- First spatial derivative `∂_s Y(s, z) = -((s + s₀) / (z - z₀)) * Y(s, z)` for `z > z₀`. -/
theorem hasDerivAt_diffusionGreen_s (s₀ z₀ s : ℝ) {z : ℝ} (hz : z₀ < z) :
    HasDerivAt (fun u ↦ diffusionGreen s₀ z₀ u z)
      (-((s + s₀) / (z - z₀)) * diffusionGreen s₀ z₀ s z) s := by
  have hdz : z - z₀ ≠ 0 := (sub_pos.mpr hz).ne'
  have hsq : HasDerivAt (fun u : ℝ ↦ (u + s₀) ^ 2) (2 * (s + s₀)) s := by
    have h := ((hasDerivAt_id s).add_const s₀).pow 2
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)).congr_deriv
      (by norm_num)
  have h1 : HasDerivAt (fun u : ℝ ↦ -((u + s₀) ^ 2) / (2 * (z - z₀)))
      (-((s + s₀) / (z - z₀))) s := by
    have h := hsq.neg.div_const (2 * (z - z₀))
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)).congr_deriv
      (by field_simp)
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-((u + s₀) ^ 2) / (2 * (z - z₀))))
      (Real.exp (-((s + s₀) ^ 2) / (2 * (z - z₀))) * -((s + s₀) / (z - z₀))) s :=
    h1.exp
  have h3 := h2.div_const (√(2 * π * (z - z₀)))
  simpa only [diffusionGreen_def] using h3.congr_deriv (by ring)

/-- Second spatial derivative
`∂_s² Y(s, z) = ((s + s₀)² / (z - z₀)² - 1 / (z - z₀)) * Y(s, z)` for `z > z₀`. -/
theorem hasDerivAt_diffusionGreen_s_deriv (s₀ z₀ s : ℝ) {z : ℝ} (hz : z₀ < z) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ diffusionGreen s₀ z₀ v z) u)
      (((s + s₀) ^ 2 / (z - z₀) ^ 2 - 1 / (z - z₀)) * diffusionGreen s₀ z₀ s z) s := by
  have hdz : z - z₀ ≠ 0 := (sub_pos.mpr hz).ne'
  have heq : (fun u ↦ deriv (fun v ↦ diffusionGreen s₀ z₀ v z) u) =
      fun u ↦ -((u + s₀) / (z - z₀)) * diffusionGreen s₀ z₀ u z := by
    ext u
    exact (hasDerivAt_diffusionGreen_s s₀ z₀ u hz).deriv
  rw [heq]
  have hlin : HasDerivAt (fun u : ℝ ↦ -((u + s₀) / (z - z₀))) (-(1 / (z - z₀))) s := by
    have h := (((hasDerivAt_id s).add_const s₀).div_const (z - z₀)).neg
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)).congr_deriv
      (by simp [one_div])
  have hprod := hlin.mul (hasDerivAt_diffusionGreen_s s₀ z₀ s hz)
  refine hprod.congr_deriv ?_
  field_simp
  ring

/-- Time derivative
`∂_z Y(s, z) = (1 / 2) * ((s + s₀)² / (z - z₀)² - 1 / (z - z₀)) * Y(s, z)` for `z > z₀`. -/
theorem hasDerivAt_diffusionGreen_z (s₀ z₀ s : ℝ) {z : ℝ} (hz : z₀ < z) :
    HasDerivAt (fun w ↦ diffusionGreen s₀ z₀ s w)
      ((1 / 2) * ((s + s₀) ^ 2 / (z - z₀) ^ 2 - 1 / (z - z₀)) * diffusionGreen s₀ z₀ s z) z := by
  have hdz : 0 < z - z₀ := sub_pos.mpr hz
  have h2pi : 0 < 2 * π * (z - z₀) := by positivity
  have hsub : HasDerivAt (fun w : ℝ ↦ w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
  have hexpArg : HasDerivAt (fun w : ℝ ↦ -((s + s₀) ^ 2) / (2 * (w - z₀)))
      ((s + s₀) ^ 2 / (2 * (z - z₀) ^ 2)) z := by
    have hden : HasDerivAt (fun w : ℝ ↦ 2 * (w - z₀)) 2 z := by
      simpa using hsub.const_mul 2
    have h := (hasDerivAt_const z (-((s + s₀) ^ 2))).div hden (by positivity)
    refine h.congr_deriv ?_
    field_simp
    ring
  have hnum : HasDerivAt (fun w : ℝ ↦ Real.exp (-((s + s₀) ^ 2) / (2 * (w - z₀))))
      (Real.exp (-((s + s₀) ^ 2) / (2 * (z - z₀))) * ((s + s₀) ^ 2 / (2 * (z - z₀) ^ 2))) z :=
    hexpArg.exp
  have hrad : HasDerivAt (fun w : ℝ ↦ 2 * π * (w - z₀)) (2 * π) z := by
    simpa using hsub.const_mul (2 * π)
  have hden : HasDerivAt (fun w : ℝ ↦ √(2 * π * (w - z₀)))
      (2 * π / (2 * √(2 * π * (z - z₀)))) z :=
    hrad.sqrt h2pi.ne'
  have hquot : HasDerivAt (fun w : ℝ ↦ diffusionGreen s₀ z₀ s w) _ z :=
    hnum.div hden (Real.sqrt_ne_zero'.mpr h2pi)
  refine hquot.congr_deriv ?_
  rw [diffusionGreen_def]
  have hsqrt_ne : √(2 * π * (z - z₀)) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  field_simp [hdz.ne', hsqrt_ne, hpi_ne]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- The Gaussian fundamental solution `diffusionGreen` satisfies the 1D diffusion PDE
`∂_z Y = (1 / 2) * ∂_s² Y` for all `s ∈ ℝ` and `z > z₀`. -/
theorem diffusionGreen_satisfies_pde (s₀ z₀ s : ℝ) {z : ℝ} (hz : z₀ < z) :
    deriv (fun w ↦ diffusionGreen s₀ z₀ s w) z =
      (1 / 2) * deriv (fun u ↦ deriv (fun v ↦ diffusionGreen s₀ z₀ v z) u) s := by
  rw [(hasDerivAt_diffusionGreen_z s₀ z₀ s hz).deriv,
    (hasDerivAt_diffusionGreen_s_deriv s₀ z₀ s hz).deriv]
  ring

/-- Coordinate rescaling of a Gaussian initial pulse (Section 1.1, line 170): under
`s = t / (T + 1)` and `t₀ = (T + 1) * s₀` (with `T + 1 ≠ 0`),
`exp(-k * (t + t₀)²) = exp(-k * (T + 1)² * (s + s₀)²)`. -/
theorem gaussianInitial_coord_transform (k T s₀ t : ℝ) (hT : T + 1 ≠ 0) :
    Real.exp (-k * (t + (T + 1) * s₀) ^ 2) =
      Real.exp (-k * (T + 1) ^ 2 * (t / (T + 1) + s₀) ^ 2) := by
  congr 1
  field_simp [hT]

/-- The exponential multiple-scale prefactor `r ^ s * exp(-(log r)² * z / 2)` from eq. (4) of the
paper. -/
def multiscaleFactor (r s z : ℝ) : ℝ :=
  r ^ s * Real.exp (-(Real.log r) ^ 2 * z / 2)

/-- Definitional unfolding of `multiscaleFactor`. -/
lemma multiscaleFactor_def (r s z : ℝ) :
    multiscaleFactor r s z = r ^ s * Real.exp (-(Real.log r) ^ 2 * z / 2) := rfl

/-- When `r = 1`, the multiple-scale prefactor equals `1`. -/
@[simp, grind =]
lemma multiscaleFactor_one (s z : ℝ) : multiscaleFactor 1 s z = 1 := by
  simp [multiscaleFactor_def]

/-- Exact substitution of `s = t / (T + 1)` and `z = t / T³` into `multiscaleFactor r s z` for
`r > 0`:
`r ^ (t / (T + 1)) * exp(-(log r)² * (t / T³) / 2) = r ^ (t * (1 / (T + 1) - log r / (2 * T³)))`.
-/
theorem multiscaleFactor_eval_eq {r : ℝ} (hr : 0 < r) (t T : ℝ) :
    multiscaleFactor r (t / (T + 1)) (t / T ^ 3) =
      r ^ (t * (1 / (T + 1) - Real.log r / (2 * T ^ 3))) := by
  rw [multiscaleFactor_def, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, ← Real.exp_add]
  congr 1
  ring

/-- Peak envelope for `r = 1` evaluated at `s = -s₀`, `z = t / T³`, `z₀ = -t₀ / T³`:
`Y(-s₀, t / T³) = √(T³ / (2π)) / √(t + t₀)` for `T > 0` and `t + t₀ > 0`. -/
theorem diffusionGreen_peak_scaling {T t t₀ : ℝ} (hT : 0 < T) (ht : 0 < t + t₀) (s₀ : ℝ) :
    diffusionGreen s₀ (-t₀ / T ^ 3) (-s₀) (t / T ^ 3) =
      √(T ^ 3 / (2 * π)) * (1 / √(t + t₀)) := by
  rw [diffusionGreen_at_peak]
  have harg : 2 * π * (t / T ^ 3 - -t₀ / T ^ 3) = (2 * π / T ^ 3) * (t + t₀) := by
    field_simp [hT.ne']
    ring
  rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity)]
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hT3 : 0 < √(T ^ 3) := Real.sqrt_pos.mpr (by positivity)
  have htt0 : 0 < √(t + t₀) := Real.sqrt_pos.mpr ht
  field_simp [hpi.ne', hT3.ne', htt0.ne']

/-- Exact peak envelope obtained by multiplying the `r > 0` multiple-scale prefactor
`r ^ (t / (T + 1)) * exp(-(log r)² * t / (2 * T³))` with the `r = 1` peak decay `1 / √(t + t₀)`.
Note the exponent `1 / (T + 1) - log r / (2 * T³)` (cf. `peakEnvelope_discrepancy_witness`). -/
theorem multiscaleFactor_mul_peak {r T t t₀ : ℝ} (hr : 0 < r) (hT : 0 < T) (ht : 0 < t + t₀)
    (s₀ : ℝ) :
    multiscaleFactor r (t / (T + 1)) (t / T ^ 3) *
        diffusionGreen s₀ (-t₀ / T ^ 3) (-s₀) (t / T ^ 3) =
      √(T ^ 3 / (2 * π)) * (r ^ (t * (1 / (T + 1) - Real.log r / (2 * T ^ 3))) / √(t + t₀)) := by
  rw [multiscaleFactor_eval_eq hr, diffusionGreen_peak_scaling hT ht]
  ring

/-- Counterexample witness documenting the sign and factor-of-2 discrepancy in eq.
`\label{maxpeakr}` (line 179) of `arXiv:2308.12172`: for `r = e`, `T = 1`, `t = 2`, the true
prefactor from eq. `\label{sol}` is `e ^ (1 - 1) = 1`, whereas
`r ^ (t * (1 / (T + 1) + log r / T³))` equals `e ^ 3 ≠ 1`. -/
theorem peakEnvelope_discrepancy_witness :
    multiscaleFactor (Real.exp 1) (2 / ((1 : ℝ) + 1)) (2 / (1 : ℝ) ^ 3) ≠
      (Real.exp 1) ^ ((2 : ℝ) * (1 / ((1 : ℝ) + 1) + Real.log (Real.exp 1) / (1 : ℝ) ^ 3)) := by
  rw [multiscaleFactor_eval_eq (Real.exp_pos 1), Real.log_exp]
  norm_num
  have h1 : (1 : ℝ) < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

end DiffusionGreen

/-! ### 3. Linear spectrum, Lambert-`W` reduction, and diffusion dispersion relation -/

section LinearSpectrum

/-- A complex exponential `t ↦ exp (λ * t)` satisfies the linear DDE `y'(t) + y(t) = r * y(t - T)`
for all `t ∈ ℝ` if and only if `λ + 1 = r * exp (-λ * T)`. -/
theorem expSol_satisfies_simpleDDE_iff (r T : ℝ) (lam : ℂ) :
    (∀ t : ℝ, deriv (fun s : ℝ ↦ Complex.exp (lam * s)) t + Complex.exp (lam * t) =
      (r : ℂ) * Complex.exp (lam * (t - T : ℝ))) ↔
      lam + 1 = (r : ℂ) * Complex.exp (-lam * (T : ℂ)) := by
  have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ Complex.exp (lam * s)) t =
      lam * Complex.exp (lam * t) := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul lam
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)))
        (Complex.exp (lam * (t : ℂ)) * lam) t := h1.cexp
    simpa [mul_comm] using h2.deriv
  constructor
  · intro h
    have h0 := h 0
    rw [hd 0] at h0
    simpa [mul_comm, neg_mul] using h0
  · intro hchar t
    rw [hd t]
    have hsplit : Complex.exp (lam * ((t - T : ℝ) : ℂ)) =
        Complex.exp (-lam * (T : ℂ)) * Complex.exp (lam * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit]
    calc lam * Complex.exp (lam * (t : ℂ)) + Complex.exp (lam * (t : ℂ))
        = (lam + 1) * Complex.exp (lam * (t : ℂ)) := by ring
      _ = ((r : ℂ) * Complex.exp (-lam * (T : ℂ))) * Complex.exp (lam * (t : ℂ)) := by
          rw [hchar]
      _ = (r : ℂ) * (Complex.exp (-lam * (T : ℂ)) * Complex.exp (lam * (t : ℂ))) := by ring

/-- Exact equivalence between the characteristic equation `λ + 1 = r * exp (-λ * T)` and the
Lambert-`W` equation `u * exp u = r * T * exp T` under `u = T * (λ + 1)` (for `T ≠ 0`). -/
theorem charEq_iff_lambertForm (r : ℝ) {T : ℝ} (hT : T ≠ 0) (lam : ℂ) :
    lam + 1 = (r : ℂ) * Complex.exp (-lam * (T : ℂ)) ↔
      let u : ℂ := (T : ℂ) * (lam + 1)
      u * Complex.exp u = (r : ℂ) * (T : ℂ) * Complex.exp (T : ℂ) := by
  dsimp only
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hexp_eq : Complex.exp ((T : ℂ) * (lam + 1)) =
      Complex.exp (T : ℂ) * (Complex.exp (-lam * (T : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    ring
  rw [hexp_eq]
  have hne : Complex.exp (-lam * (T : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hneT : Complex.exp (T : ℂ) ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro h
    rw [h]
    field_simp [hne]
  · intro h
    have hmul : (T : ℂ) * (lam + 1) * Complex.exp (T : ℂ) =
        (r : ℂ) * (T : ℂ) * Complex.exp (T : ℂ) * Complex.exp (-lam * (T : ℂ)) := by
      have h' := congr_arg (· * Complex.exp (-lam * (T : ℂ))) h
      have hcancel : (T : ℂ) * (lam + 1) *
          (Complex.exp (T : ℂ) * (Complex.exp (-lam * (T : ℂ)))⁻¹) *
          Complex.exp (-lam * (T : ℂ)) = (T : ℂ) * (lam + 1) * Complex.exp (T : ℂ) := by
        field_simp [hne]
      rw [hcancel] at h'
      exact h'
    have hfac : (T : ℂ) * Complex.exp (T : ℂ) *
        (lam + 1 - (r : ℂ) * Complex.exp (-lam * (T : ℂ))) = 0 := by
      linear_combination hmul
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 (mul_ne_zero hTc hneT)
    · exact sub_eq_zero.mp h0

/-- For real `r ≥ 0` and `T > 0`, the unique real root of `λ + 1 = r * exp (-λ * T)` is given by
the principal real branch `Real.lambertW` as `λ = -1 + W₀(r * T * exp T) / T`. -/
theorem real_charEq_iff_lambertW {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T) (lam : ℝ) :
    lam + 1 = r * Real.exp (-lam * T) ↔ lam = -1 + Real.lambertW (r * T * Real.exp T) / T := by
  have harg : -Real.exp (-1) ≤ r * T * Real.exp T := by
    have h1 : 0 ≤ r * T * Real.exp T := by positivity
    have h2 : -Real.exp (-1) ≤ 0 := by linarith [Real.exp_pos (-1)]
    linarith
  have hWmul : Real.lambertW (r * T * Real.exp T) *
      Real.exp (Real.lambertW (r * T * Real.exp T)) = r * T * Real.exp T :=
    Real.lambertW_mul_exp harg
  constructor
  · intro h
    have hu_nonneg : 0 ≤ T * (lam + 1) := by
      rw [h]
      positivity
    have hu_ge : -1 ≤ T * (lam + 1) := by linarith
    have hu_eq : (T * (lam + 1)) * Real.exp (T * (lam + 1)) = r * T * Real.exp T := by
      have h1 : T * (lam + 1) = T * (r * Real.exp (-lam * T)) := congr_arg (T * ·) h
      have h2 : Real.exp (T * (lam + 1)) = Real.exp (T * lam + T) := by congr 1; ring
      rw [h2, h1]
      calc T * (r * Real.exp (-lam * T)) * Real.exp (T * lam + T)
          = r * T * (Real.exp (-lam * T) * Real.exp (T * lam + T)) := by ring
        _ = r * T * Real.exp (-lam * T + (T * lam + T)) := by rw [← Real.exp_add]
        _ = r * T * Real.exp T := by congr 2; ring
    have hW : Real.lambertW (r * T * Real.exp T) = T * (lam + 1) := by
      rw [← hu_eq]
      exact Real.lambertW_mul_exp_self hu_ge
    rw [hW]
    field_simp [hT.ne']
    ring
  · intro h
    rw [h]
    have h1 : -1 + Real.lambertW (r * T * Real.exp T) / T + 1 =
        Real.lambertW (r * T * Real.exp T) / T := by ring
    rw [h1]
    have hexp : Real.exp (-(-1 + Real.lambertW (r * T * Real.exp T) / T) * T) =
        Real.exp T * (Real.exp (Real.lambertW (r * T * Real.exp T)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      field_simp [hT.ne']
      ring
    rw [hexp]
    have hene : Real.exp (Real.lambertW (r * T * Real.exp T)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hT.ne', hene]
    linarith

/-- For `r = 1` and `T > 0`, the principal real root satisfies `λ₀ = -1 + W₀(T * e^T) / T = 0`. -/
theorem principalRoot_r_one {T : ℝ} (hT : 0 < T) :
    -1 + Real.lambertW (T * Real.exp T) / T = 0 := by
  have h : (0 : ℝ) + 1 = 1 * Real.exp (-(0 : ℝ) * T) := by simp
  have hiff := (real_charEq_iff_lambertW (r := 1) zero_le_one hT 0).mp h
  simpa using hiff.symm

/-- Real and imaginary decomposition of the characteristic equation `λ + 1 = r * exp (-λ * T)`
under `λ * T = σ + i * ω` (for `T ≠ 0`):
`σ / T + 1 - r * exp (-σ) * cos ω = 0` and `ω / T + r * exp (-σ) * sin ω = 0`. -/
theorem charEq_iff_realIm (r : ℝ) {T : ℝ} (hT : T ≠ 0) (σ ω : ℝ) :
    ((σ + ω * I) / (T : ℂ)) + 1 =
        (r : ℂ) * Complex.exp (-(((σ + ω * I) / (T : ℂ)) * (T : ℂ))) ↔
      σ / T + 1 - r * Real.exp (-σ) * Real.cos ω = 0 ∧
      ω / T + r * Real.exp (-σ) * Real.sin ω = 0 := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hdiv : ((σ + ω * I) / (T : ℂ)) * (T : ℂ) = (σ : ℂ) + (ω : ℂ) * I :=
    div_mul_cancel₀ _ hTc
  rw [hdiv]
  have hexp : Complex.exp (-((σ : ℂ) + (ω : ℂ) * I)) =
      ((Real.exp (-σ) * Real.cos ω : ℝ) : ℂ) +
        ((-Real.exp (-σ) * Real.sin ω : ℝ) : ℂ) * I := by
    have hneg : -((σ : ℂ) + (ω : ℂ) * I) = ((-σ : ℝ) : ℂ) + ((-ω : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hneg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hexp]
  have hlhs : ((σ + ω * I) / (T : ℂ)) + 1 =
      (((σ / T + 1 : ℝ) : ℂ) + ((ω / T : ℝ) : ℂ) * I) := by
    push_cast
    field_simp [hTc]
    ring
  rw [hlhs, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero]
  constructor
  · rintro ⟨hre, him⟩
    constructor <;> linarith
  · rintro ⟨hre, him⟩
    constructor <;> linarith

/-- Dispersion relation for the 1D diffusion equation `∂_z Y = (1/2) ∂_s² Y`:
a complex mode `Y(s, z) = exp (κ * z + i * Λ * s)` solves `∂_z Y = (1/2) ∂_s² Y` everywhere if
and only if `κ = -Λ² / 2`. -/
theorem diffusionMode_satisfies_pde_iff (κ Λ : ℂ) :
    (∀ s z : ℝ,
      deriv (fun w : ℝ ↦ Complex.exp (κ * w + I * Λ * s)) z =
        (1 / 2 : ℂ) *
          deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦ Complex.exp (κ * z + I * Λ * v)) u) s) ↔
      κ = -(Λ ^ 2) / 2 := by
  have hz : ∀ s z : ℝ,
      deriv (fun w : ℝ ↦ Complex.exp (κ * (w : ℂ) + I * Λ * (s : ℂ))) z =
        κ * Complex.exp (κ * (z : ℂ) + I * Λ * (s : ℂ)) := fun s z ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ κ * (w : ℂ) + I * Λ * (s : ℂ)) κ z := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := z)).const_mul κ).add_const
        (I * Λ * (s : ℂ))
    simpa [mul_comm] using h1.cexp.deriv
  have hs1 : ∀ z u : ℝ,
      deriv (fun v : ℝ ↦ Complex.exp (κ * (z : ℂ) + I * Λ * (v : ℂ))) u =
        (I * Λ) * Complex.exp (κ * (z : ℂ) + I * Λ * (u : ℂ)) := fun z u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ κ * (z : ℂ) + I * Λ * (v : ℂ)) (I * Λ) u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (I * Λ)).const_add
        (κ * (z : ℂ))
    simpa [mul_comm] using h1.cexp.deriv
  have hs2 : ∀ s z : ℝ,
      deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦ Complex.exp (κ * (z : ℂ) + I * Λ * (v : ℂ))) u) s =
        -(Λ ^ 2) * Complex.exp (κ * (z : ℂ) + I * Λ * (s : ℂ)) := fun s z ↦ by
    have heq : (fun u : ℝ ↦ deriv (fun v : ℝ ↦ Complex.exp (κ * (z : ℂ) + I * Λ * (v : ℂ))) u) =
        fun u : ℝ ↦ (I * Λ) * Complex.exp (κ * (z : ℂ) + I * Λ * (u : ℂ)) := by
      ext u; exact hs1 z u
    rw [heq]
    have h1 : HasDerivAt (fun u : ℝ ↦ κ * (z : ℂ) + I * Λ * (u : ℂ)) (I * Λ) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (I * Λ)).const_add
        (κ * (z : ℂ))
    have h2 := h1.cexp.const_mul (I * Λ)
    rw [h2.deriv]
    have hI2 : I * Λ * (Complex.exp (κ * (z : ℂ) + I * Λ * (s : ℂ)) * (I * Λ)) =
        (I ^ 2 * Λ ^ 2) * Complex.exp (κ * (z : ℂ) + I * Λ * (s : ℂ)) := by ring
    rw [hI2, Complex.I_sq]
    ring
  constructor
  · intro h
    have h0 := h 0 0
    rw [hz 0 0, hs2 0 0] at h0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one] at h0
    rw [h0]
    ring
  · intro hκ s z
    rw [hz s z, hs2 s z, hκ]
    ring

/-- Periodicity condition `Y(s - 1, z) = Y(s, z)` for a Fourier mode `exp (κ * z + i * Λ * s)`:
holds if and only if `Λ = 2π n` for some integer `n : ℤ`. -/
theorem diffusionMode_periodic_iff (κ Λ : ℂ) :
    (∀ s z : ℝ, Complex.exp (κ * z + I * Λ * ((s - 1 : ℝ) : ℂ)) =
      Complex.exp (κ * z + I * Λ * (s : ℂ))) ↔
      ∃ n : ℤ, Λ = 2 * (n : ℂ) * (π : ℂ) := by
  constructor
  · intro h
    have h0 := h 0 0
    simp only [Complex.ofReal_zero, mul_zero, zero_add, zero_sub, Complex.ofReal_neg,
      Complex.ofReal_one, mul_neg, mul_one, Complex.exp_zero] at h0
    have h1 : Complex.exp (-(I * Λ)) = 1 := h0
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    refine ⟨-m, ?_⟩
    have hI : I ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    push_cast
    linear_combination -hm
  · rintro ⟨n, rfl⟩ s z
    have harg : κ * (z : ℂ) + I * (2 * (n : ℂ) * (π : ℂ)) * ((s - 1 : ℝ) : ℂ) =
        (κ * (z : ℂ) + I * (2 * (n : ℂ) * (π : ℂ)) * (s : ℂ)) +
          ((-n : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Combining the dispersion relation `κ = -Λ² / 2` and 1-periodicity `Λ = 2π n` with the scaled
coordinates `s = t / (T + 1)` and `z = t / T³` reproduces the asymptotic eigenvalue exponent
`-2 n² π² / T³ + 2 i n π / (T + 1)`. -/
theorem diffusionMode_exponent_matches_spectrum (n : ℤ) (t T : ℝ) :
    (-(2 * (n : ℂ) * (π : ℂ)) ^ 2 / 2) * ((t / T ^ 3 : ℝ) : ℂ) +
      I * (2 * (n : ℂ) * (π : ℂ)) * ((t / (T + 1) : ℝ) : ℂ) =
      (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2) / (T : ℂ) ^ 3 +
        2 * I * (n : ℂ) * (π : ℂ) / ((T : ℂ) + 1)) * (t : ℂ) := by
  push_cast
  ring

end LinearSpectrum

end Papers.arxiv_2308_12172
