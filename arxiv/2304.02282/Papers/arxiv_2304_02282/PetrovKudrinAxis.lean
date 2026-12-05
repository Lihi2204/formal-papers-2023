module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Danil V. Davydov,
   Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, Mikhail E. Smorkalov, "About
   optimal loss function for training physics-informed neural networks under respecting
   causality", arXiv:2304.02282, https://arxiv.org/abs/2304.02282, DOI:
   https://doi.org/10.1134/S106456242460194X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02282.PetrovKudrin

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Petrov–Kudrin Symmetry-Axis ODE Approximation and Dirac Delta Decay Scale

Lean 4 formalization (under standard Lean axioms) of the symmetry-axis reduction of the
Petrov–Kudrin cylindrical wave system, its closed-form nonlinear ODE approximation, the
characteristic field-halving time, and the resulting Dirac delta amplitude scale in Vasiliy A.
Es'kin, Danil V. Davydov, Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, and
Mikhail E. Smorkalov, *About optimal loss function for training physics-informed neural networks
under respecting causality* (`arXiv:2304.02282v1`).

## Main declarations

* **Cylindrical symmetry-axis reduction to the axial ODE forcing**:
  `Papers.arxiv_2304_02282.axis_radial_laplacian_initE`,
  `Papers.arxiv_2304_02282.tendsto_cylindrical_div_zero`,
  `Papers.arxiv_2304_02282.axis_magnetic_deriv_of_petrovKudrin`,
  `Papers.arxiv_2304_02282.axis_flux_deriv_eq_two_iteratedDeriv`,
  `Papers.arxiv_2304_02282.axis_flux_deriv_init_eq`.
* **Approximate axial electric field, ODE uniqueness, halving time, and Dirac delta scale**:
  `Papers.arxiv_2304_02282.petrovKudrinApproxE`,
  `Papers.arxiv_2304_02282.petrovKudrinDecayTime`,
  `Papers.arxiv_2304_02282.petrovKudrinDeltaApprox`,
  `Papers.arxiv_2304_02282.petrovKudrinApproxE_zero`,
  `Papers.arxiv_2304_02282.hasDerivAt_petrovKudrinApproxE`,
  `Papers.arxiv_2304_02282.deriv_petrovKudrinApproxE_zero`,
  `Papers.arxiv_2304_02282.hasDerivAt_petrovKudrinApproxE_ode`,
  `Papers.arxiv_2304_02282.eqOn_petrovKudrinApproxE_of_ode`,
  `Papers.arxiv_2304_02282.petrovKudrinDecayTime_pos`,
  `Papers.arxiv_2304_02282.petrovKudrinDecayTime_lt_quarter_period`,
  `Papers.arxiv_2304_02282.petrovKudrinApproxE_decayTime`,
  `Papers.arxiv_2304_02282.petrovKudrinDecayTime_unique`,
  `Papers.arxiv_2304_02282.petrovKudrinDeltaApprox_pos`,
  `Papers.arxiv_2304_02282.petrovKudrin_axisBenchmark_alpha_one`.

## Source correspondence

* `Eskin_PINN_2023.tex`, Section 4.3.1 (lines 808–825):
  * `\label{eq75}`, `\label{eq76}` → `\label{eq78}`: `axis_radial_laplacian_initE`,
    `tendsto_cylindrical_div_zero`, `axis_magnetic_deriv_of_petrovKudrin`,
    `axis_flux_deriv_eq_two_iteratedDeriv`, `axis_flux_deriv_init_eq`.
  * `\label{eq78}`, `\label{eq79}`: `petrovKudrinApproxE`, `petrovKudrinApproxE_zero`,
    `hasDerivAt_petrovKudrinApproxE`, `deriv_petrovKudrinApproxE_zero`,
    `hasDerivAt_petrovKudrinApproxE_ode`, `eqOn_petrovKudrinApproxE_of_ode`.
  * `\label{eq80}`, `\label{eq81}`: `petrovKudrinDecayTime`, `petrovKudrinDecayTime_pos`,
    `petrovKudrinDecayTime_lt_quarter_period`, `petrovKudrinApproxE_decayTime`,
    `petrovKudrinDecayTime_unique`, `petrovKudrinDeltaApprox`, `petrovKudrinDeltaApprox_pos`,
    `petrovKudrin_axisBenchmark_alpha_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02282

open Filter Set
open scoped Topology

/-! ### 1. Cylindrical Symmetry-Axis Reduction to the Axial ODE Forcing -/

section AxisReduction

/-- Cylindrical radial Laplacian value `2 E_{ρρ}(0, 0) = -6 exp α` of `petrovKudrinInitE α` on the
symmetry axis `ρ = 0` for `α ≥ 0`. -/
theorem axis_radial_laplacian_initE {α : ℝ} (hα : 0 ≤ α) :
    2 * iteratedDeriv 2 (petrovKudrinInitE α) 0 = -6 * Real.exp α := by
  rw [iteratedDeriv_two_petrovKudrinInitE_zero hα]; ring

/-- Cylindrical radial divergence limit `(h' ρ + ρ⁻¹ h ρ) → 2 h'(0)` as `ρ → 0` (`ρ ≠ 0`)
whenever `h 0 = 0`, `h` is differentiable at `0`, and `deriv h` is continuous at `0`. -/
theorem tendsto_cylindrical_div_zero {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (hdiff : DifferentiableAt ℝ h 0) (hd : ContinuousAt (deriv h) 0) :
    Tendsto (fun ρ ↦ deriv h ρ + ρ⁻¹ * h ρ) (𝓝[≠] 0) (𝓝 (2 * deriv h 0)) := by
  have hslope : Tendsto (fun ρ : ℝ ↦ ρ⁻¹ * h ρ) (𝓝[≠] 0) (𝓝 (deriv h 0)) := by
    simpa [hh0, smul_eq_mul] using hdiff.hasDerivAt.tendsto_slope_zero
  simpa [two_mul] using (hd.tendsto.mono_left nhdsWithin_le_nhds).add hslope

/-- Symmetry-axis limit of the second Petrov–Kudrin equation: if `(E, H)` satisfies the
Petrov–Kudrin PDE system on a punctured neighborhood of `ρ = 0` at time `τ` with `H τ 0 = 0`, then
`2 H_ρ(τ, 0) = √ε₁ exp(α E(τ, 0)) E_τ(τ, 0)`. -/
theorem axis_magnetic_deriv_of_petrovKudrin {α ε₁ τ : ℝ} {E H : ℝ → ℝ → ℝ}
    (hH0 : H τ 0 = 0) (hH_diff : DifferentiableAt ℝ (H τ) 0)
    (hH'_cont : ContinuousAt (deriv (H τ)) 0) (hE_cont : ContinuousAt (E τ) 0)
    (hEτ_cont : ContinuousAt (fun ρ ↦ deriv (fun s ↦ E s ρ) τ) 0)
    (hpde : ∀ᶠ ρ in 𝓝[≠] 0, SatisfiesPetrovKudrin α ε₁ E H τ ρ) :
    2 * deriv (H τ) 0 = Real.sqrt ε₁ * Real.exp (α * E τ 0) * deriv (fun s ↦ E s 0) τ := by
  have hlhs := tendsto_cylindrical_div_zero hH0 hH_diff hH'_cont
  have hrhs : Tendsto (fun ρ ↦ Real.sqrt ε₁ * Real.exp (α * E τ ρ) * deriv (fun s ↦ E s ρ) τ)
      (𝓝[≠] 0) (𝓝 (Real.sqrt ε₁ * Real.exp (α * E τ 0) * deriv (fun s ↦ E s 0) τ)) :=
    ((continuousAt_const.mul ((continuousAt_const.mul hE_cont).rexp)).mul
      hEτ_cont).tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun ρ ↦ deriv (H τ) ρ + ρ⁻¹ * H τ ρ) =ᶠ[𝓝[≠] 0]
      fun ρ ↦ Real.sqrt ε₁ * Real.exp (α * E τ ρ) * deriv (fun s ↦ E s ρ) τ :=
    hpde.mono fun ρ hρ ↦ by
      have h2 := ((satisfiesPetrovKudrin_iff α ε₁ E H τ ρ).mp hρ).2
      rwa [petrovKudrinResidual₂_def, sub_eq_zero] at h2
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

/-- Symmetry-axis PDE identity: combining `2 H_ρ(t, 0) = √ε₁ exp(α E(t, 0)) E_τ(t, 0)` near
`t = τ` with `petrovKudrinResidual₁ = 0` near `ρ = 0` and commuting mixed derivatives at `(τ, 0)`
yields `∂_τ (exp(α E(τ, 0)) E_τ(τ, 0)) = 2 E_{ρρ}(τ, 0)`. -/
theorem axis_flux_deriv_eq_two_iteratedDeriv {α ε₁ τ : ℝ} {E H : ℝ → ℝ → ℝ} (hε₁ : 0 < ε₁)
    (haxis : ∀ᶠ t in 𝓝 τ,
      2 * deriv (H t) 0 = Real.sqrt ε₁ * Real.exp (α * E t 0) * deriv (fun s ↦ E s 0) t)
    (hres₁ : ∀ᶠ ρ in 𝓝 0, petrovKudrinResidual₁ ε₁ E H τ ρ = 0)
    (hmix : deriv (fun t ↦ deriv (H t) 0) τ = deriv (fun ρ ↦ deriv (fun t ↦ H t ρ) τ) 0) :
    deriv (fun t ↦ Real.exp (α * E t 0) * deriv (fun s ↦ E s 0) t) τ =
      2 * iteratedDeriv 2 (E τ) 0 := by
  have hsε_ne : Real.sqrt ε₁ ≠ 0 := (Real.sqrt_pos.mpr hε₁).ne'
  have hflux_ev : (fun t ↦ Real.exp (α * E t 0) * deriv (fun s ↦ E s 0) t) =ᶠ[𝓝 τ]
      fun t ↦ (2 * (Real.sqrt ε₁)⁻¹) * deriv (H t) 0 :=
    haxis.mono fun t ht ↦ by
      calc Real.exp (α * E t 0) * deriv (fun s ↦ E s 0) t
          = (Real.sqrt ε₁)⁻¹ * (Real.sqrt ε₁ * Real.exp (α * E t 0) * deriv (fun s ↦ E s 0) t) := by
            field_simp [hsε_ne]
        _ = (2 * (Real.sqrt ε₁)⁻¹) * deriv (H t) 0 := by rw [← ht]; ring
  have hEρ_ev : deriv (E τ) =ᶠ[𝓝 0] fun ρ ↦ (Real.sqrt ε₁)⁻¹ * deriv (fun t ↦ H t ρ) τ :=
    hres₁.mono fun ρ hρ ↦ sub_eq_zero.mp (by rw [← petrovKudrinResidual₁_def]; exact hρ)
  rw [hflux_ev.deriv_eq, deriv_const_mul_field, hmix, iteratedDeriv_succ, iteratedDeriv_one,
    hEρ_ev.deriv_eq, deriv_const_mul_field]; ring

/-- Evaluation of the symmetry-axis PDE forcing at `τ = 0` when `E 0 = petrovKudrinInitE α` for
`α ≥ 0`: `∂_τ (exp(α E(τ, 0)) E_τ(τ, 0))|_{τ=0} = -6 exp α`. -/
theorem axis_flux_deriv_init_eq {α ε₁ : ℝ} {E H : ℝ → ℝ → ℝ}
    (hα : 0 ≤ α) (hε₁ : 0 < ε₁) (hE0 : E 0 = petrovKudrinInitE α)
    (haxis : ∀ᶠ t in 𝓝 0,
      2 * deriv (H t) 0 = Real.sqrt ε₁ * Real.exp (α * E t 0) * deriv (fun s ↦ E s 0) t)
    (hres₁ : ∀ᶠ ρ in 𝓝 0, petrovKudrinResidual₁ ε₁ E H 0 ρ = 0)
    (hmix : deriv (fun t ↦ deriv (H t) 0) 0 = deriv (fun ρ ↦ deriv (fun t ↦ H t ρ) 0) 0) :
    deriv (fun t ↦ Real.exp (α * E t 0) * deriv (fun s ↦ E s 0) t) 0 = -6 * Real.exp α := by
  rw [axis_flux_deriv_eq_two_iteratedDeriv hε₁ haxis hres₁ hmix, hE0,
    axis_radial_laplacian_initE hα]

end AxisReduction

/-! ### 2. Axis ODE Approximation, Halving Time, and Dirac Delta Scale -/

section AxisApproximation

/-- Approximate axial electric field `Ẽ(τ) := (1 / α) log(e^α cos(τ √(6 α)))` solving the
reduced nonlinear symmetry-axis ODE. -/
noncomputable def petrovKudrinApproxE (α τ : ℝ) : ℝ :=
  (1 / α) * Real.log (Real.exp α * Real.cos (τ * Real.sqrt (6 * α)))

/-- Definitional expansion of `petrovKudrinApproxE`. -/
theorem petrovKudrinApproxE_def (α τ : ℝ) :
    petrovKudrinApproxE α τ = (1 / α) * Real.log (Real.exp α * Real.cos (τ * Real.sqrt (6 * α))) :=
  by rfl

/-- Characteristic field-halving time `τ̃ := arccos(e^(-α/2)) / √(6 α)`. -/
noncomputable def petrovKudrinDecayTime (α : ℝ) : ℝ :=
  Real.arccos (Real.exp (-α / 2)) / Real.sqrt (6 * α)

/-- Definitional expansion of `petrovKudrinDecayTime`. -/
theorem petrovKudrinDecayTime_def (α : ℝ) :
    petrovKudrinDecayTime α = Real.arccos (Real.exp (-α / 2)) / Real.sqrt (6 * α) := by rfl

/-- Dirac delta amplitude scale `(2 τ̃)⁻¹` associated with the doubled field-halving time. -/
noncomputable def petrovKudrinDeltaApprox (α : ℝ) : ℝ := (2 * petrovKudrinDecayTime α)⁻¹

/-- Definitional expansion of `petrovKudrinDeltaApprox`. -/
theorem petrovKudrinDeltaApprox_def (α : ℝ) :
    petrovKudrinDeltaApprox α = (2 * petrovKudrinDecayTime α)⁻¹ := by rfl

/-- Initial value `petrovKudrinApproxE α 0 = 1` for `α ≠ 0`. -/
@[simp, grind =]
theorem petrovKudrinApproxE_zero {α : ℝ} (hα : α ≠ 0) : petrovKudrinApproxE α 0 = 1 := by
  rw [petrovKudrinApproxE_def]; simp [hα]

private lemma exp_mul_petrovKudrinApproxE {α τ : ℝ} (hα : α ≠ 0)
    (hcos : 0 < Real.cos (τ * Real.sqrt (6 * α))) :
    Real.exp (α * petrovKudrinApproxE α τ) = Real.exp α * Real.cos (τ * Real.sqrt (6 * α)) := by
  rw [petrovKudrinApproxE_def, ← mul_assoc, mul_one_div_cancel hα, one_mul]
  exact Real.exp_log (mul_pos (Real.exp_pos α) hcos)

/-- First derivative of `petrovKudrinApproxE α` in the positive-cosine regime `cos(τ √(6 α)) > 0`
for `α ≠ 0`. -/
theorem hasDerivAt_petrovKudrinApproxE {α τ : ℝ} (hα : α ≠ 0)
    (hcos : 0 < Real.cos (τ * Real.sqrt (6 * α))) :
    HasDerivAt (petrovKudrinApproxE α)
      (-(Real.sqrt (6 * α) / α) * Real.tan (τ * Real.sqrt (6 * α))) τ := by
  let sig := Real.sqrt (6 * α)
  have hsig_def : Real.sqrt (6 * α) = sig := rfl
  have hlin : HasDerivAt (fun t : ℝ ↦ t * sig) sig τ :=
    ((hasDerivAt_id' τ).mul_const sig).congr_deriv (one_mul sig)
  have hlog := (hlin.cos.const_mul (Real.exp α)).log (mul_pos (Real.exp_pos α) hcos).ne'
  refine (hlog.const_mul (1 / α)).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, hsig_def]
  have hexp_ne : Real.exp α ≠ 0 := (Real.exp_pos α).ne'
  have hcos_ne : Real.cos (τ * sig) ≠ 0 := hcos.ne'
  field_simp [hα, hexp_ne, hcos_ne]

/-- Initial velocity `deriv (petrovKudrinApproxE α) 0 = 0` for every `α : ℝ`. -/
@[simp, grind =]
theorem deriv_petrovKudrinApproxE_zero (α : ℝ) : deriv (petrovKudrinApproxE α) 0 = 0 := by
  by_cases hα : α = 0
  · subst hα; rw [show petrovKudrinApproxE 0 = fun _ ↦ 0 by ext t; simp [petrovKudrinApproxE_def],
      deriv_const]
  · rw [(hasDerivAt_petrovKudrinApproxE hα (τ := 0) (by simp)).deriv]; simp

/-- Verification that `petrovKudrinApproxE α` solves the reduced nonlinear axial ODE
`∂_τ (e^{α Ẽ} ∂_τ Ẽ) = -6 e^{α Ẽ}` throughout the positive-cosine regime for `α > 0`. -/
theorem hasDerivAt_petrovKudrinApproxE_ode {α τ : ℝ} (hα : 0 < α)
    (hcos : 0 < Real.cos (τ * Real.sqrt (6 * α))) :
    HasDerivAt
      (fun t ↦ Real.exp (α * petrovKudrinApproxE α t) * deriv (petrovKudrinApproxE α) t)
      (-6 * Real.exp (α * petrovKudrinApproxE α τ)) τ := by
  let sig := Real.sqrt (6 * α)
  have hsig_def : Real.sqrt (6 * α) = sig := rfl
  have hsig_sq : sig ^ 2 = 6 * α := Real.sq_sqrt (by positivity)
  have hα_ne : α ≠ 0 := hα.ne'
  have hopen : IsOpen {t : ℝ | 0 < Real.cos (t * sig)} :=
    isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hev : (fun t ↦ Real.exp (α * petrovKudrinApproxE α t) * deriv (petrovKudrinApproxE α) t)
      =ᶠ[𝓝 τ] fun t ↦ -(Real.exp α * (sig / α)) * Real.sin (t * sig) := by
    filter_upwards [hopen.mem_nhds hcos] with t ht
    rw [exp_mul_petrovKudrinApproxE hα_ne ht, (hasDerivAt_petrovKudrinApproxE hα_ne ht).deriv,
      Real.tan_eq_sin_div_cos, hsig_def]
    have hct : Real.cos (t * sig) ≠ 0 := ht.ne'
    field_simp [hα_ne, hct]
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t * sig)) (Real.cos (τ * sig) * sig) τ :=
    (((hasDerivAt_id' τ).mul_const sig).congr_deriv (one_mul sig)).sin
  refine ((hsin.const_mul (-(Real.exp α * (sig / α)))).congr_deriv ?_).congr_of_eventuallyEq hev
  rw [exp_mul_petrovKudrinApproxE hα_ne hcos, hsig_def]
  calc -(Real.exp α * (sig / α)) * (Real.cos (τ * sig) * sig)
      = -(Real.exp α * Real.cos (τ * sig) * (sig ^ 2 / α)) := by ring
    _ = -6 * (Real.exp α * Real.cos (τ * sig)) := by
          rw [hsig_sq, mul_div_cancel_right₀ 6 hα_ne]; ring

/-- Uniqueness of the solution to the reduced axial initial-value problem with `E(0) = 1` and
`E'(0) = 0` on any open preconnected interval `I` containing `0`. -/
theorem eqOn_petrovKudrinApproxE_of_ode {α : ℝ} (hα : 0 < α) {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (h0 : (0 : ℝ) ∈ I)
    {E : ℝ → ℝ} (hE_diff : ∀ t ∈ I, DifferentiableAt ℝ E t)
    (hflux_diff : ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ Real.exp (α * E s) * deriv E s) t)
    (hode : ∀ t ∈ I,
      deriv (fun s ↦ Real.exp (α * E s) * deriv E s) t = -6 * Real.exp (α * E t))
    (hE0 : E 0 = 1) (hdE0 : deriv E 0 = 0) :
    Set.EqOn E (petrovKudrinApproxE α) I := by
  let sig := Real.sqrt (6 * α)
  have hsig_sq : sig ^ 2 = 6 * α := Real.sq_sqrt (by positivity)
  let y : ℝ → ℝ := fun t ↦ Real.exp (α * E t)
  let y₀ : ℝ → ℝ := fun t ↦ Real.exp α * Real.cos (t * sig)
  let z : ℝ → ℝ := fun t ↦ α * (Real.exp (α * E t) * deriv E t)
  let z₀ : ℝ → ℝ := fun t ↦ -Real.exp α * sig * Real.sin (t * sig)
  let V : ℝ → ℝ := fun t ↦ (z t - z₀ t) ^ 2 + 6 * α * (y t - y₀ t) ^ 2
  have hV_hasDeriv : ∀ t ∈ I, HasDerivAt V 0 t := fun t ht ↦ by
    have hy : HasDerivAt y (z t) t :=
      (((hE_diff t ht).hasDerivAt.const_mul α).exp).congr_deriv (by dsimp [z]; ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * sig) sig t :=
      ((hasDerivAt_id' t).mul_const sig).congr_deriv (one_mul sig)
    have hy₀ : HasDerivAt y₀ (z₀ t) t :=
      (hlin.cos.const_mul (Real.exp α)).congr_deriv (by dsimp [z₀]; ring)
    have hz : HasDerivAt z (-6 * α * y t) t :=
      ((hflux_diff t ht).hasDerivAt.const_mul α).congr_deriv (by rw [hode t ht]; dsimp [y]; ring)
    have hz₀ : HasDerivAt z₀ (-6 * α * y₀ t) t :=
      (hlin.sin.const_mul (-Real.exp α * sig)).congr_deriv (by
        dsimp [y₀]
        calc (-Real.exp α * sig) * (Real.cos (t * sig) * sig)
            = -(sig ^ 2) * (Real.exp α * Real.cos (t * sig)) := by ring
          _ = -6 * α * (Real.exp α * Real.cos (t * sig)) := by rw [hsig_sq]; ring)
    exact (((hz.fun_sub hz₀).fun_pow 2).fun_add
      (((hy.fun_sub hy₀).fun_pow 2).const_mul (6 * α))).congr_deriv (by push_cast; ring)
  have hV_diff : DifferentiableOn ℝ V I :=
    fun t ht ↦ (hV_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hV_deriv0 : I.EqOn (deriv V) 0 := fun t ht ↦ (hV_hasDeriv t ht).deriv
  have hV0 : V 0 = 0 := by dsimp [V, z, z₀, y, y₀]; rw [hE0, hdE0]; simp
  intro t ht
  have hVt : V t = 0 := by
    rw [hI_open.is_const_of_deriv_eq_zero hI_conn hV_diff hV_deriv0 ht h0, hV0]
  have hy_eq : y t = y₀ t := by
    have hsq2_zero : (y t - y₀ t) ^ 2 = 0 := by
      have h6α : 0 < 6 * α := by positivity
      dsimp [V] at hVt; nlinarith [sq_nonneg (z t - z₀ t), sq_nonneg (y t - y₀ t)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2_zero)
  have hlog := congrArg Real.log hy_eq
  dsimp [y, y₀] at hlog
  rw [Real.log_exp] at hlog; rw [petrovKudrinApproxE_def, ← hlog]; field_simp [hα.ne']

/-- Strict positivity `0 < petrovKudrinDecayTime α` for `α > 0`. -/
theorem petrovKudrinDecayTime_pos {α : ℝ} (hα : 0 < α) : 0 < petrovKudrinDecayTime α := by
  rw [petrovKudrinDecayTime_def]
  exact div_pos (Real.arccos_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    (Real.sqrt_pos.mpr (by positivity))

/-- Quarter-period bound `petrovKudrinDecayTime α * √(6 α) < π / 2` ensuring that `Ẽ` stays
strictly inside the positive-cosine branch up to and beyond `τ̃` for `α > 0`. -/
theorem petrovKudrinDecayTime_lt_quarter_period {α : ℝ} (hα : 0 < α) :
    petrovKudrinDecayTime α * Real.sqrt (6 * α) < Real.pi / 2 := by
  have hsqrt_ne : Real.sqrt (6 * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [petrovKudrinDecayTime_def, div_mul_cancel₀ _ hsqrt_ne, Real.arccos_lt_pi_div_two]
  exact Real.exp_pos _

/-- Exact field-halving identity `petrovKudrinApproxE α (petrovKudrinDecayTime α) = 1 / 2` for
`α > 0`. -/
@[simp, grind =]
theorem petrovKudrinApproxE_decayTime {α : ℝ} (hα : 0 < α) :
    petrovKudrinApproxE α (petrovKudrinDecayTime α) = 1 / 2 := by
  have hsqrt_ne : Real.sqrt (6 * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [petrovKudrinApproxE_def, petrovKudrinDecayTime_def, div_mul_cancel₀ _ hsqrt_ne,
    Real.cos_arccos (by linarith [Real.exp_pos (-α / 2)])
      (Real.exp_le_one_iff.mpr (by linarith)), ← Real.exp_add, Real.log_exp]
  field_simp [hα.ne']; ring

/-- Uniqueness of the halving time `petrovKudrinDecayTime α` inside the principal positive-cosine
interval `[0, π / (2 √(6 α)))` for `α > 0`. -/
theorem petrovKudrinDecayTime_unique {α τ : ℝ} (hα : 0 < α) :
    (τ ∈ Set.Ico 0 (Real.pi / (2 * Real.sqrt (6 * α))) ∧ petrovKudrinApproxE α τ = 1 / 2) ↔
      τ = petrovKudrinDecayTime α := by
  have hsqrt_pos : 0 < Real.sqrt (6 * α) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · rintro ⟨⟨hτ0, hτ_lt⟩, hval⟩
    have hangle_lt : τ * Real.sqrt (6 * α) < Real.pi / 2 := by
      linarith [(lt_div_iff₀ (mul_pos two_pos hsqrt_pos)).mp hτ_lt]
    have hcos_pos : 0 < Real.cos (τ * Real.sqrt (6 * α)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hτ0 hsqrt_pos.le, Real.pi_pos], hangle_lt⟩
    have hexp := exp_mul_petrovKudrinApproxE hα.ne' hcos_pos
    rw [hval] at hexp
    have hcos_eq : Real.cos (τ * Real.sqrt (6 * α)) = Real.exp (-α / 2) := by
      have hmul : Real.exp (-α) * (Real.exp α * Real.cos (τ * Real.sqrt (6 * α))) =
          Real.exp (-α) * Real.exp (α * (1 / 2)) := by rw [hexp]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
        ← Real.exp_add] at hmul
      convert hmul using 2; ring
    have harccos : Real.arccos (Real.exp (-α / 2)) = τ * Real.sqrt (6 * α) := by
      rw [← hcos_eq]
      exact Real.arccos_cos (mul_nonneg hτ0 hsqrt_pos.le) (by linarith [Real.pi_pos])
    rw [petrovKudrinDecayTime_def, harccos, mul_div_cancel_right₀ _ hsqrt_pos.ne']
  · rintro rfl
    refine ⟨⟨(petrovKudrinDecayTime_pos hα).le, ?_⟩, petrovKudrinApproxE_decayTime hα⟩
    rw [lt_div_iff₀ (mul_pos two_pos hsqrt_pos)]
    linarith [petrovKudrinDecayTime_lt_quarter_period hα]

/-- Strict positivity `0 < petrovKudrinDeltaApprox α` for `α > 0`. -/
theorem petrovKudrinDeltaApprox_pos {α : ℝ} (hα : 0 < α) : 0 < petrovKudrinDeltaApprox α :=
  inv_pos.mpr (mul_pos two_pos (petrovKudrinDecayTime_pos hα))

/-- Nonlinear parameter `α = 1` witness: initial value `Ẽ(0) = 1`, exact halving
`Ẽ(τ̃) = 1 / 2`, positive Dirac delta scale `1 / (2 τ̃) > 0`, and axial initial Laplacian
`2 E_{ρρ}(0, 0) = -6 e`. -/
theorem petrovKudrin_axisBenchmark_alpha_one :
    petrovKudrinApproxE 1 0 = 1 ∧
      petrovKudrinApproxE 1 (petrovKudrinDecayTime 1) = 1 / 2 ∧
      0 < petrovKudrinDeltaApprox 1 ∧
      2 * iteratedDeriv 2 (petrovKudrinInitE 1) 0 = -6 * Real.exp 1 :=
  ⟨petrovKudrinApproxE_zero one_ne_zero, petrovKudrinApproxE_decayTime zero_lt_one,
    petrovKudrinDeltaApprox_pos zero_lt_one, by simpa using axis_radial_laplacian_initE zero_le_one⟩

end AxisApproximation

end Papers.arxiv_2304_02282

end
