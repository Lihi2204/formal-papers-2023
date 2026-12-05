module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/


public import Papers.arxiv_2310_08356.NavierStokes
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Solutions for One-Dimensional Linear Acoustics (`arXiv:2310.08356v1`)

Formalization of primitive/conservative thermodynamic state conversions and Section 6.2 of
Wissocq and Abgrall (`arXiv:2310.08356v1`), establishing the linearized one-dimensional
compressible Navier–Stokes equations, complex plane-wave dispersion eigenproblem, spectral
temporal damping via thermodynamic entropy symmetrization, and real amplitude-phase exact
acoustic wave solutions, under standard Lean axioms.

## Main declarations
- `nsPrimitiveToConservative`, `nsSpecificEntropy`.
- `nsAcousticMatrix`, `nsComplexPlaneWave`, `nsAcousticExact`, `nsAcousticBaseState`.
- `ns_perturbation_linearization`, `nsComplexPlaneWave_solves_linearizedNS_iff`,
  `nsAcousticExact_zero`, `nsAcousticExact_eq_add_re`,
  `nsAcousticExact_perturbation_solves_linearizedNS`, `nsAcousticEigenvalue_im_nonpos`,
  `nsAcousticMatrix_inviscid_spectrum`, `nsAcousticEigenvector_normalize`,
  `nsAcousticBaseState_properties`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, Section 6.2
  `Linear acoustics`, lines 1542–1676): perturbation linearization around a constant physical base
  flow, monochromatic dispersion problem, temporal damping, exact real acoustic solution,
  supersonic `Ma = 2` configuration, and acoustic Knudsen scaling.
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Matrix MatrixOrder Topology
/-! ### Private Calculus and Linear-Algebra Helpers -/

section Helpers

private lemma fin3_eq_iff {α : Type*} (f g : Fin 3 → α) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 :=
  ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma range_vec3 {α : Type*} (a b c : α) : Set.range ![a, b, c] = {a, b, c} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · fin_cases i <;>
      [exact Or.inl hi.symm; exact Or.inr (Or.inl hi.symm); exact Or.inr (Or.inr hi.symm)]
  · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

private lemma hasDerivAt_smul_zero_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : ℝ → E} (hH : ContinuousAt H 0) :
    HasDerivAt (fun ε : ℝ ↦ ε • H ε) (H 0) 0 := by
  rw [hasDerivAt_iff_tendsto]
  have h0 : Filter.Tendsto (fun ε : ℝ ↦ ‖H ε - H 0‖) (𝓝 0) (𝓝 0) := by
    simpa [sub_self] using (hH.tendsto.sub_const (H 0)).norm
  refine h0.congr fun ε ↦ ?_
  by_cases hε : ε = 0
  · simp [hε]
  · have hε' : ‖ε‖ ≠ 0 := norm_ne_zero_iff.mpr hε
    rw [sub_zero, zero_smul, sub_zero, ← smul_sub, norm_smul]; field_simp

private lemma hasDerivAt_fderiv_mulVec3 (g : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ → Fin 3 → ℝ) (du : Fin 3 → ℝ) (x : ℝ)
    (hg : HasFDerivAt g J.mulVecLin.toContinuousLinearMap (u x)) (hu : HasDerivAt u du x) :
    HasDerivAt (fun y ↦ g (u y)) (J *ᵥ du) x := by
  rw [hasDerivAt_pi]; intro i
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp
    (u x) hg
  simpa [Function.comp_def, Matrix.mulVecLin_apply] using hproj.comp_hasDerivAt x hu

private lemma hasDerivAt_ofReal_complex (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ (f y).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma complex_quadForm_ofReal_symm {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm)
    (z : Fin 3 → ℂ) :
    let zr : Fin 3 → ℝ := fun i ↦ (z i).re
    let zi : Fin 3 → ℝ := fun i ↦ (z i).im
    star z ⬝ᵥ (S.map Complex.ofReal *ᵥ z) =
      ((zr ⬝ᵥ (S *ᵥ zr) + zi ⬝ᵥ (S *ᵥ zi) : ℝ) : ℂ) := by
  intro zr zi
  have h01 : S 1 0 = S 0 1 := by simpa [Matrix.transpose_apply] using congr_fun₂ hS.eq 0 1
  have h02 : S 2 0 = S 0 2 := by simpa [Matrix.transpose_apply] using congr_fun₂ hS.eq 0 2
  have h12 : S 2 1 = S 1 2 := by simpa [Matrix.transpose_apply] using congr_fun₂ hS.eq 1 2
  apply Complex.ext <;>
    simp [zr, zi, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, h02, h12] <;> ring

private noncomputable def nsViscMatrixDeriv (γ μ Pr : ℝ) (w dw : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => -(4 / 3 : ℝ) * μ * (dw 1 * w 0 - 2 * w 1 * dw 0) / (w 0) ^ 3
    | 1, 1 => -(4 / 3 : ℝ) * μ * dw 0 / (w 0) ^ 2
    | 2, 0 => ((-(4 / 3 : ℝ) + γ / Pr) * μ) *
        (2 * w 1 * dw 1 * w 0 - 3 * (w 1) ^ 2 * dw 0) / (w 0) ^ 4 -
        (γ * μ / Pr) * (dw 2 * w 0 - 2 * w 2 * dw 0) / (w 0) ^ 3
    | 2, 1 => ((4 / 3 : ℝ) - γ / Pr) * μ * (dw 1 * w 0 - 2 * w 1 * dw 0) / (w 0) ^ 3
    | 2, 2 => -(γ * μ / Pr) * dw 0 / (w 0) ^ 2
    | _, _ => 0

private lemma hasDerivAt_nsViscMatrix_entry (γ μ Pr : ℝ) {w : ℝ → Fin 3 → ℝ} {dw : Fin 3 → ℝ}
    {x : ℝ} (hw : HasDerivAt w dw x) (hρ : w x 0 ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun y ↦ nsDiffMatrix γ (μ / w y 0) Pr (w y) i j)
      (nsViscMatrixDeriv γ μ Pr (w x) dw i j) x := by
  have hw0 := (hasDerivAt_pi.mp hw) 0; have hw1 := (hasDerivAt_pi.mp hw) 1
  have hw2 := (hasDerivAt_pi.mp hw) 2
  have hsq0 := (hw0.fun_pow 2).congr_deriv (by ring : 2 * w x 0 ^ (2 - 1) * dw 0 = 2 * w x 0 * dw 0)
  have hcu0 := (hw0.fun_pow 3).congr_deriv
    (by ring : 3 * w x 0 ^ (3 - 1) * dw 0 = 3 * (w x 0) ^ 2 * dw 0)
  have hsq1 := (hw1.fun_pow 2).congr_deriv (by ring : 2 * w x 1 ^ (2 - 1) * dw 1 = 2 * w x 1 * dw 1)
  have hρ2 : (w x 0) ^ 2 ≠ 0 := pow_ne_zero 2 hρ; have hρ3 : (w x 0) ^ 3 ≠ 0 := pow_ne_zero 3 hρ
  have hne : ∀ᶠ y in 𝓝 x, w y 0 ≠ 0 := hw0.continuousAt.eventually_ne hρ
  fin_cases i <;> fin_cases j
  · simp [nsDiffMatrix_apply, nsViscMatrixDeriv, hasDerivAt_const]
  · simp [nsDiffMatrix_apply, nsViscMatrixDeriv, hasDerivAt_const]
  · simp [nsDiffMatrix_apply, nsViscMatrixDeriv, hasDerivAt_const]
  · refine ((hw1.fun_div hsq0 hρ2).const_mul (-(4 / 3 : ℝ) * μ)).congr_of_eventuallyEq
      (hne.mono fun y hy ↦ by simp only [nsDiffMatrix_apply]; field_simp) |>.congr_deriv ?_
    simp only [nsViscMatrixDeriv, Matrix.of_apply]; field_simp
  · refine ((hasDerivAt_const x ((4 / 3 : ℝ) * μ)).fun_div hw0 hρ).congr_of_eventuallyEq
      (hne.mono fun y hy ↦ by simp only [nsDiffMatrix_apply]; field_simp) |>.congr_deriv ?_
    simp only [nsViscMatrixDeriv, Matrix.of_apply]; field_simp; ring
  · simp [nsDiffMatrix_apply, nsViscMatrixDeriv, hasDerivAt_const]
  · have ha := (hsq1.fun_div hcu0 hρ3).const_mul ((-(4 / 3 : ℝ) + γ / Pr) * μ)
    have hb := (hw2.fun_div hsq0 hρ2).const_mul (γ * μ / Pr)
    refine ((ha.fun_sub hb).congr_of_eventuallyEq
      (hne.mono fun y hy ↦ by simp only [nsDiffMatrix_apply]; field_simp; ring)).congr_deriv ?_
    simp only [nsViscMatrixDeriv, Matrix.of_apply]; field_simp
  · refine ((hw1.fun_div hsq0 hρ2).const_mul (((4 / 3 : ℝ) - γ / Pr) * μ)).congr_of_eventuallyEq
      (hne.mono fun y hy ↦ by simp only [nsDiffMatrix_apply]; field_simp) |>.congr_deriv ?_
    simp only [nsViscMatrixDeriv, Matrix.of_apply]; field_simp
  · refine ((hasDerivAt_const x (γ * μ / Pr)).fun_div hw0 hρ).congr_of_eventuallyEq
      (hne.mono fun y hy ↦ by simp only [nsDiffMatrix_apply]; field_simp) |>.congr_deriv ?_
    simp only [nsViscMatrixDeriv, Matrix.of_apply]; field_simp; ring

end Helpers

/-! ### Primitive-to-Conservative State Conversion and Specific Entropy -/

section PrimitiveAndEntropy

/-- Mapping from primitive fluid variables `(ρ, u, P)` (density, velocity, pressure) to the
one-dimensional ideal-gas conservative state `![ρ, ρ * u, P / (γ - 1) + ρ * u ^ 2 / 2]`. -/
noncomputable def nsPrimitiveToConservative (γ ρ u P : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * u, P / (γ - 1) + ρ * u ^ 2 / 2]

lemma nsPrimitiveToConservative_def (γ ρ u P : ℝ) :
    nsPrimitiveToConservative γ ρ u P = ![ρ, ρ * u, P / (γ - 1) + ρ * u ^ 2 / 2] := by rfl

@[simp, grind =]
lemma nsPrimitiveToConservative_zero (γ ρ u P : ℝ) :
    nsPrimitiveToConservative γ ρ u P 0 = ρ := by rfl

@[simp, grind =]
lemma nsPrimitiveToConservative_one (γ ρ u P : ℝ) :
    nsPrimitiveToConservative γ ρ u P 1 = ρ * u := by rfl

@[simp, grind =]
lemma nsPrimitiveToConservative_two (γ ρ u P : ℝ) :
    nsPrimitiveToConservative γ ρ u P 2 = P / (γ - 1) + ρ * u ^ 2 / 2 := by rfl

/-- Ideal-gas pressure recovered from `nsPrimitiveToConservative γ ρ u P` when `γ ≠ 1` and
`ρ ≠ 0`. -/
theorem eulerPressure_nsPrimitiveToConservative {γ ρ u P : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerPressure γ (nsPrimitiveToConservative γ ρ u P) = P := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
  rw [eulerPressure_def, nsPrimitiveToConservative_zero, nsPrimitiveToConservative_one,
    nsPrimitiveToConservative_two]
  field_simp
  ring

/-- Physical admissibility of `nsPrimitiveToConservative γ ρ u P` for `1 < γ` is equivalent to
positivity of density and pressure (`0 < ρ ∧ 0 < P`). -/
theorem isPhysicalNSState_nsPrimitiveToConservative_iff {γ ρ u P : ℝ} (hγ : 1 < γ) :
    IsPhysicalNSState γ (nsPrimitiveToConservative γ ρ u P) ↔ 0 < ρ ∧ 0 < P := by
  rw [isPhysicalNSState_iff, nsPrimitiveToConservative_zero]
  refine ⟨fun ⟨_, hρ, hP⟩ ↦ ⟨hρ, ?_⟩, fun ⟨hρ, hP⟩ ↦ ⟨hγ, hρ, ?_⟩⟩
  · rwa [eulerPressure_nsPrimitiveToConservative hγ.ne' hρ.ne'] at hP
  · rwa [eulerPressure_nsPrimitiveToConservative hγ.ne' hρ.ne']

/-- Adiabatic sound speed of `nsPrimitiveToConservative γ ρ u P` when `γ ≠ 1` and `ρ ≠ 0`. -/
theorem nsSoundSpeed_nsPrimitiveToConservative {γ ρ u P : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    nsSoundSpeed γ (nsPrimitiveToConservative γ ρ u P) = Real.sqrt (γ * P / ρ) := by
  rw [nsSoundSpeed_def, eulerPressure_nsPrimitiveToConservative hγ hρ,
    nsPrimitiveToConservative_zero]

/-- One-dimensional compressible Euler convective flux evaluated on
`nsPrimitiveToConservative γ ρ u P`. -/
theorem eulerFlux_nsPrimitiveToConservative {γ ρ u P : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerFlux γ (nsPrimitiveToConservative γ ρ u P) =
      ![ρ * u, ρ * u ^ 2 + P, (γ / (γ - 1) * P + ρ * u ^ 2 / 2) * u] := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hP := eulerPressure_nsPrimitiveToConservative (u := u) (P := P) hγ hρ
  refine (fin3_eq_iff _ _).mpr ⟨rfl, ?_, ?_⟩
  · simp only [eulerFlux_one, hP, nsPrimitiveToConservative_zero, nsPrimitiveToConservative_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  · simp only [eulerFlux_two, hP, nsPrimitiveToConservative_zero, nsPrimitiveToConservative_one,
      nsPrimitiveToConservative_two, Matrix.cons_val]
    field_simp
    ring

/-- Dimensionless specific thermodynamic entropy `s = (1 / (γ - 1)) * log (p / ρ ^ γ)` of an ideal
gas with density `ρ` and pressure `p`. -/
noncomputable def nsSpecificEntropy (γ ρ p : ℝ) : ℝ :=
  (1 / (γ - 1)) * Real.log (p / ρ ^ γ)

lemma nsSpecificEntropy_def :
    nsSpecificEntropy = fun γ ρ p ↦ (1 / (γ - 1)) * Real.log (p / ρ ^ γ) := by rfl

@[simp, grind =]
lemma nsSpecificEntropy_apply (γ ρ p : ℝ) :
    nsSpecificEntropy γ ρ p = (1 / (γ - 1)) * Real.log (p / ρ ^ γ) := by rfl

/-- Exact algebraic relation between the mathematical convex entropy density `nsConvexEntropy γ u`
and the physical specific entropy `nsSpecificEntropy γ (u 0) (eulerPressure γ u)`. -/
theorem nsConvexEntropy_eq_neg_mul_nsSpecificEntropy {γ : ℝ} (hγ : γ ≠ 1) (u : Fin 3 → ℝ) :
    nsConvexEntropy γ u = -u 0 * (γ - 1) * nsSpecificEntropy γ (u 0) (eulerPressure γ u) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [nsConvexEntropy_def, nsSpecificEntropy_apply]
  field_simp

end PrimitiveAndEntropy

/-! ### Section 6.2: Linear Acoustics and Dispersion Analysis -/

section Section6_2

/-- Exact first-variation linearization of the nonlinear one-dimensional compressible
Navier–Stokes operators around a constant physically admissible base state `u_bar`: along
`u_ε(x, t) = u_bar + ε • u_tilde(x, t)`, differentiating the temporal, convective-flux, and
viscous-diffusion terms with respect to `ε` at `ε = 0` yields `∂_t u_tilde`,
`eulerFluxJacobian γ u_bar *ᵥ ∂_x u_tilde`, and
`nsDiffMatrix γ (μ / u_bar 0) Pr u_bar *ᵥ ∂_xx u_tilde`. -/
theorem ns_perturbation_linearization {γ : ℝ} (μ Pr : ℝ) {u_bar : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u_bar) {u_tilde : ℝ → ℝ → Fin 3 → ℝ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u_tilde x s) t)
    (hx1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u_tilde z t) y)
    (hx2 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u_tilde z t) y) x) :
    let u_eps := fun (ε y s : ℝ) ↦ u_bar + ε • u_tilde y s
    let dt := deriv (fun s ↦ u_tilde x s) t
    let dx := deriv (fun y ↦ u_tilde y t) x
    let dxx := deriv (fun y ↦ deriv (fun z ↦ u_tilde z t) y) x
    let ν_bar := μ / u_bar 0
    HasDerivAt (fun ε : ℝ ↦ deriv (fun s ↦ u_eps ε x s) t) dt 0 ∧
      HasDerivAt (fun ε : ℝ ↦ deriv (fun y ↦ eulerFlux γ (u_eps ε y t)) x)
        (eulerFluxJacobian γ u_bar *ᵥ dx) 0 ∧
      HasDerivAt (fun ε : ℝ ↦ deriv (fun y ↦
          nsDiffMatrix γ (μ / u_eps ε y t 0) Pr (u_eps ε y t) *ᵥ
            deriv (fun z ↦ u_eps ε z t) y) x)
        (nsDiffMatrix γ ν_bar Pr u_bar *ᵥ dxx) 0 ∧
      HasDerivAt (fun ε : ℝ ↦
          deriv (fun s ↦ u_eps ε x s) t + deriv (fun y ↦ eulerFlux γ (u_eps ε y t)) x -
            deriv (fun y ↦ nsDiffMatrix γ (μ / u_eps ε y t 0) Pr (u_eps ε y t) *ᵥ
              deriv (fun z ↦ u_eps ε z t) y) x)
        (dt + eulerFluxJacobian γ u_bar *ᵥ dx - nsDiffMatrix γ ν_bar Pr u_bar *ᵥ dxx) 0 := by
  intro u_eps dt dx dxx ν_bar
  have hρ_bar : (0 : ℝ) < u_bar 0 := (isPhysicalNSState_iff γ u_bar |>.mp hu).2.1
  have hx0 : DifferentiableAt ℝ (fun z ↦ u_tilde z t) x := hx1.self_of_nhds
  have h0_ne : u_bar 0 + (0 : ℝ) * u_tilde x t 0 ≠ 0 := by simpa using hρ_bar.ne'
  have hε_ne : ∀ᶠ ε : ℝ in 𝓝 0, u_eps ε x t 0 ≠ 0 := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ u_bar 0 + ε * u_tilde x t 0) 0 := by fun_prop
    simpa [u_eps] using hcont.eventually_ne h0_ne
  have h_time : HasDerivAt (fun ε : ℝ ↦ deriv (fun s ↦ u_eps ε x s) t) dt 0 := by
    have heq : (fun ε : ℝ ↦ deriv (fun s ↦ u_eps ε x s) t) = fun ε : ℝ ↦ ε • dt := by
      funext ε
      have hd : HasDerivAt (fun s ↦ u_eps ε x s) (ε • dt) t :=
        ((hasDerivAt_const t u_bar).fun_add (ht.hasDerivAt.const_smul ε)).congr_deriv (zero_add _)
      exact hd.deriv
    rw [heq]
    exact hasDerivAt_smul_zero_of_continuousAt continuousAt_const
  have h_conv : HasDerivAt (fun ε : ℝ ↦ deriv (fun y ↦ eulerFlux γ (u_eps ε y t)) x)
      (eulerFluxJacobian γ u_bar *ᵥ dx) 0 := by
    let Hc : ℝ → Fin 3 → ℝ := fun ε ↦ eulerFluxJacobian γ (u_eps ε x t) *ᵥ dx
    have hHc_cont : ContinuousAt Hc 0 := by
      refine continuousAt_pi.mpr fun i ↦ ?_
      fin_cases i <;>
        simp only [Hc, u_eps, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          eulerFluxJacobian_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] <;>
        fun_prop (disch := exact h0_ne)
    have hHc0 : Hc 0 = eulerFluxJacobian γ u_bar *ᵥ dx := by simp [Hc, u_eps]
    rw [← hHc0]
    refine (hasDerivAt_smul_zero_of_continuousAt hHc_cont).congr_of_eventuallyEq ?_
    filter_upwards [hε_ne] with ε hε0
    have hu_deriv : HasDerivAt (fun y ↦ u_eps ε y t) (ε • dx) x :=
      ((hasDerivAt_const x u_bar).fun_add (hx0.hasDerivAt.const_smul ε)).congr_deriv (zero_add _)
    have hf := hasDerivAt_fderiv_mulVec3 (eulerFlux γ) (eulerFluxJacobian γ (u_eps ε x t))
      (fun y ↦ u_eps ε y t) (ε • dx) x (hasFDerivAt_eulerFlux γ hε0) hu_deriv
    rw [hf.deriv, Matrix.mulVec_smul]
  have h_visc : HasDerivAt (fun ε : ℝ ↦ deriv (fun y ↦
        nsDiffMatrix γ (μ / u_eps ε y t 0) Pr (u_eps ε y t) *ᵥ
          deriv (fun z ↦ u_eps ε z t) y) x)
      (nsDiffMatrix γ ν_bar Pr u_bar *ᵥ dxx) 0 := by
    let ux : ℝ → Fin 3 → ℝ := fun y ↦ deriv (fun z ↦ u_tilde z t) y
    let Hv : ℝ → Fin 3 → ℝ := fun ε ↦
      nsViscMatrixDeriv γ μ Pr (u_eps ε x t) (ε • dx) *ᵥ dx +
        nsDiffMatrix γ (μ / u_eps ε x t 0) Pr (u_eps ε x t) *ᵥ dxx
    have hHv_cont : ContinuousAt Hv 0 := by
      refine continuousAt_pi.mpr fun i ↦ ?_
      fin_cases i <;>
        simp only [Hv, u_eps, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          nsViscMatrixDeriv, nsDiffMatrix_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, Pi.smul_apply, smul_eq_mul] <;>
        fun_prop (disch := first | exact h0_ne | exact pow_ne_zero _ h0_ne)
    have hHv0 : Hv 0 = nsDiffMatrix γ ν_bar Pr u_bar *ᵥ dxx := by
      ext i
      fin_cases i <;>
        simp [Hv, u_eps, ν_bar, nsViscMatrixDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [← hHv0]
    refine (hasDerivAt_smul_zero_of_continuousAt hHv_cont).congr_of_eventuallyEq ?_
    filter_upwards [hε_ne] with ε hε0
    have hderiv_eq : ∀ᶠ y in 𝓝 x, deriv (fun z ↦ u_eps ε z t) y = ε • ux y := by
      filter_upwards [hx1] with y hy
      have hd : HasDerivAt (fun z ↦ u_eps ε z t) (ε • ux y) y :=
        ((hasDerivAt_const y u_bar).fun_add (hy.hasDerivAt.const_smul ε)).congr_deriv (zero_add _)
      exact hd.deriv
    have hcongr : deriv (fun y ↦ nsDiffMatrix γ (μ / u_eps ε y t 0) Pr (u_eps ε y t) *ᵥ
          deriv (fun z ↦ u_eps ε z t) y) x =
        deriv (fun y ↦ ε • (nsDiffMatrix γ (μ / u_eps ε y t 0) Pr (u_eps ε y t) *ᵥ ux y)) x := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hderiv_eq] with y hy
      rw [hy, Matrix.mulVec_smul]
    rw [hcongr]
    have hu_deriv : HasDerivAt (fun y ↦ u_eps ε y t) (ε • dx) x :=
      ((hasDerivAt_const x u_bar).fun_add (hx0.hasDerivAt.const_smul ε)).congr_deriv (zero_add _)
    have hG : HasDerivAt (fun y ↦ nsDiffMatrix γ (μ / u_eps ε y t 0) Pr (u_eps ε y t) *ᵥ ux y)
        (Hv ε) x := by
      rw [hasDerivAt_pi]; intro i
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦
        (hasDerivAt_nsViscMatrix_entry γ μ Pr hu_deriv hε0 i j).fun_mul
          ((hasDerivAt_pi.mp hx2.hasDerivAt) j)
      simpa [Hv, ux, dx, dxx, Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum
    exact (hG.const_smul ε).deriv
  exact ⟨h_time, h_conv, h_visc, (h_time.fun_add h_conv).fun_sub h_visc⟩

/-- Complex monochromatic acoustic dispersion matrix
`k • J_ℂ - (I * k^2) • D_ℂ` for the linearized one-dimensional compressible Navier–Stokes
system at wavenumber `k` around base state `u_bar`. -/
noncomputable def nsAcousticMatrix (γ ν Pr : ℝ) (u_bar : Fin 3 → ℝ) (k : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (k : ℂ) • (eulerFluxJacobian γ u_bar).map Complex.ofReal -
    (Complex.I * (k : ℂ) ^ 2) • (nsDiffMatrix γ ν Pr u_bar).map Complex.ofReal

lemma nsAcousticMatrix_def (γ ν Pr : ℝ) (u_bar : Fin 3 → ℝ) (k : ℝ) :
    nsAcousticMatrix γ ν Pr u_bar k =
      (k : ℂ) • (eulerFluxJacobian γ u_bar).map Complex.ofReal -
        (Complex.I * (k : ℂ) ^ 2) • (nsDiffMatrix γ ν Pr u_bar).map Complex.ofReal := by rfl

@[simp, grind =]
lemma nsAcousticMatrix_apply (γ ν Pr : ℝ) (u_bar : Fin 3 → ℝ) (k : ℝ) (i j : Fin 3) :
    nsAcousticMatrix γ ν Pr u_bar k i j =
      (k : ℂ) * (eulerFluxJacobian γ u_bar i j : ℂ) -
        Complex.I * (k : ℂ) ^ 2 * (nsDiffMatrix γ ν Pr u_bar i j : ℂ) := by
  simp [nsAcousticMatrix_def, smul_eq_mul, mul_assoc]

/-- Complex monochromatic plane-wave perturbation
`u_tilde(x, t) = exp(I * (k * x - ω * t)) • u_hat` with complex amplitude `u_hat`, wavenumber `k`,
and complex pulsation `ω`. -/
noncomputable def nsComplexPlaneWave (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) :
    Fin 3 → ℂ :=
  fun i ↦ Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - ω * (t : ℂ))) * u_hat i

lemma nsComplexPlaneWave_def (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) :
    nsComplexPlaneWave u_hat k ω x t =
      fun i ↦ Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - ω * (t : ℂ))) * u_hat i := by rfl

@[simp, grind =]
lemma nsComplexPlaneWave_apply (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) (i : Fin 3) :
    nsComplexPlaneWave u_hat k ω x t i =
      Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - ω * (t : ℂ))) * u_hat i := by rfl

private lemma hasDerivAt_nsComplexPlaneWave_t (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ nsComplexPlaneWave u_hat k ω x s)
      ((-Complex.I * ω) • nsComplexPlaneWave u_hat k ω x t) t := by
  rw [hasDerivAt_pi]; intro i
  have hphase : HasDerivAt (fun s : ℝ ↦ Complex.I * ((k : ℂ) * (x : ℂ) - ω * (s : ℂ)))
      (-Complex.I * ω) t := by
    have h1 := ((hasDerivAt_const t ((k : ℂ) * (x : ℂ))).fun_sub
      ((hasDerivAt_ofReal_complex t).const_mul ω)).const_mul Complex.I
    refine h1.congr_deriv ?_
    ring
  have hexp := (Complex.hasDerivAt_exp _).comp t hphase
  refine (hexp.mul_const (u_hat i)).congr_deriv ?_
  simp only [nsComplexPlaneWave_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_nsComplexPlaneWave_x (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ nsComplexPlaneWave u_hat k ω y t)
      ((Complex.I * (k : ℂ)) • nsComplexPlaneWave u_hat k ω x t) x := by
  rw [hasDerivAt_pi]; intro i
  have hphase : HasDerivAt (fun y : ℝ ↦ Complex.I * ((k : ℂ) * (y : ℂ) - ω * (t : ℂ)))
      (Complex.I * (k : ℂ)) x := by
    have h1 := (((hasDerivAt_ofReal_complex x).const_mul (k : ℂ)).sub_const
      (ω * (t : ℂ))).const_mul Complex.I
    refine h1.congr_deriv ?_
    ring
  have hexp := (Complex.hasDerivAt_exp _).comp x hphase
  refine (hexp.mul_const (u_hat i)).congr_deriv ?_
  simp only [nsComplexPlaneWave_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_nsComplexPlaneWave_xx (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nsComplexPlaneWave u_hat k ω z t) y)
      ((-(k : ℂ) ^ 2) • nsComplexPlaneWave u_hat k ω x t) x := by
  have heq : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nsComplexPlaneWave u_hat k ω z t) y) =
      fun y : ℝ ↦ (Complex.I * (k : ℂ)) • nsComplexPlaneWave u_hat k ω y t := by
    ext y i
    rw [(hasDerivAt_nsComplexPlaneWave_x u_hat k ω y t).deriv]
  rw [heq]
  refine ((hasDerivAt_nsComplexPlaneWave_x u_hat k ω x t).const_smul
    (Complex.I * (k : ℂ))).congr_deriv ?_
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  calc Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * nsComplexPlaneWave u_hat k ω x t i)
      = (Complex.I * Complex.I) * (k : ℂ) ^ 2 * nsComplexPlaneWave u_hat k ω x t i := by ring
    _ = -((k : ℂ) ^ 2) * nsComplexPlaneWave u_hat k ω x t i := by rw [Complex.I_mul_I]; ring

/-- Exact dispersion equivalence: the complex monochromatic plane wave
`nsComplexPlaneWave u_hat k ω` solves the complexified linearized 1D Navier–Stokes PDE (at any
point `(x, t)` or globally on `ℝ × ℝ`) if and only if `(ω, u_hat)` satisfies the eigenvalue
equation `nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat = ω • u_hat`. -/
theorem nsComplexPlaneWave_solves_linearizedNS_iff (γ ν Pr : ℝ) (u_bar : Fin 3 → ℝ)
    (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) :
    let u_tilde := nsComplexPlaneWave u_hat k ω
    let Jℂ := (eulerFluxJacobian γ u_bar).map Complex.ofReal
    let Dℂ := (nsDiffMatrix γ ν Pr u_bar).map Complex.ofReal
    (deriv (fun s : ℝ ↦ u_tilde x s) t + Jℂ *ᵥ deriv (fun y : ℝ ↦ u_tilde y t) x =
        Dℂ *ᵥ deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u_tilde z t) y) x ↔
      nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat = ω • u_hat) ∧
    ((∀ x' t' : ℝ,
        deriv (fun s : ℝ ↦ u_tilde x' s) t' + Jℂ *ᵥ deriv (fun y : ℝ ↦ u_tilde y t') x' =
          Dℂ *ᵥ deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u_tilde z t') y) x') ↔
      nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat = ω • u_hat) := by
  intro u_tilde Jℂ Dℂ
  have hp : ∀ x' t' : ℝ,
      (deriv (fun s : ℝ ↦ u_tilde x' s) t' + Jℂ *ᵥ deriv (fun y : ℝ ↦ u_tilde y t') x' =
          Dℂ *ᵥ deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u_tilde z t') y) x') ↔
        nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat = ω • u_hat := fun x' t' ↦ by
    rw [(hasDerivAt_nsComplexPlaneWave_t u_hat k ω x' t').deriv,
      (hasDerivAt_nsComplexPlaneWave_x u_hat k ω x' t').deriv,
      (hasDerivAt_nsComplexPlaneWave_xx u_hat k ω x' t').deriv]
    set E := Complex.exp (Complex.I * ((k : ℂ) * (x' : ℂ) - ω * (t' : ℂ)))
    have hE : E ≠ 0 := Complex.exp_ne_zero _
    have hwave : nsComplexPlaneWave u_hat k ω x' t' = E • u_hat := by ext i; rfl
    rw [hwave, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsAcousticMatrix_def,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply] at hi ⊢
      have hmul : Complex.I * E⁻¹ *
          (-Complex.I * ω * (E * u_hat i) + Complex.I * (k : ℂ) * (E * (Jℂ *ᵥ u_hat) i)) =
          Complex.I * E⁻¹ * (-(k : ℂ) ^ 2 * (E * (Dℂ *ᵥ u_hat) i)) := by rw [hi]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hEE : E⁻¹ * E = 1 := inv_mul_cancel₀ hE
      have hlhs : Complex.I * E⁻¹ *
          (-Complex.I * ω * (E * u_hat i) + Complex.I * (k : ℂ) * (E * (Jℂ *ᵥ u_hat) i)) =
          ω * u_hat i - (k : ℂ) * (Jℂ *ᵥ u_hat) i := by
        calc Complex.I * E⁻¹ *
              (-Complex.I * ω * (E * u_hat i) + Complex.I * (k : ℂ) * (E * (Jℂ *ᵥ u_hat) i))
            = -(Complex.I * Complex.I) * (E⁻¹ * E) * (ω * u_hat i) +
                (Complex.I * Complex.I) * (E⁻¹ * E) * ((k : ℂ) * (Jℂ *ᵥ u_hat) i) := by ring
          _ = ω * u_hat i - (k : ℂ) * (Jℂ *ᵥ u_hat) i := by rw [hI, hEE]; ring
      have hrhs : Complex.I * E⁻¹ * (-(k : ℂ) ^ 2 * (E * (Dℂ *ᵥ u_hat) i)) =
          -(Complex.I * (k : ℂ) ^ 2 * (Dℂ *ᵥ u_hat) i) := by
        calc Complex.I * E⁻¹ * (-(k : ℂ) ^ 2 * (E * (Dℂ *ᵥ u_hat) i))
            = -(Complex.I * (k : ℂ) ^ 2 * (E⁻¹ * E) * (Dℂ *ᵥ u_hat) i) := by ring
          _ = -(Complex.I * (k : ℂ) ^ 2 * (Dℂ *ᵥ u_hat) i) := by rw [hEE]; ring
      rw [hlhs, hrhs] at hmul
      linear_combination -hmul
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsAcousticMatrix_def,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply] at hi ⊢
      have hω : ω * u_hat i = (k : ℂ) * (Jℂ *ᵥ u_hat) i -
          Complex.I * (k : ℂ) ^ 2 * (Dℂ *ᵥ u_hat) i := hi.symm
      calc -Complex.I * ω * (E * u_hat i) + Complex.I * (k : ℂ) * (E * (Jℂ *ᵥ u_hat) i)
          = -Complex.I * E * (ω * u_hat i) + Complex.I * (k : ℂ) * E * (Jℂ *ᵥ u_hat) i := by ring
        _ = -Complex.I * E * ((k : ℂ) * (Jℂ *ᵥ u_hat) i -
              Complex.I * (k : ℂ) ^ 2 * (Dℂ *ᵥ u_hat) i) +
              Complex.I * (k : ℂ) * E * (Jℂ *ᵥ u_hat) i := by rw [hω]
        _ = (Complex.I * Complex.I) * (k : ℂ) ^ 2 * E * (Dℂ *ᵥ u_hat) i := by ring
        _ = -(k : ℂ) ^ 2 * (E * (Dℂ *ᵥ u_hat) i) := by rw [Complex.I_mul_I]; ring
  exact ⟨hp x t, ⟨fun hall ↦ (hp x t).mp (hall x t), fun heig x' t' ↦ (hp x' t').mpr heig⟩⟩

/-- Real amplitude-phase exact solution of the linearized 1D Navier–Stokes acoustic problem:
`u_exact(x, t)_i = u_bar_i + ‖u_hat_i‖ * cos(k * x - Re(ω) * t + arg(u_hat_i)) * exp(Im(ω) * t)`. -/
noncomputable def nsAcousticExact (u_bar : Fin 3 → ℝ) (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ)
    (x t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ u_bar i + ‖u_hat i‖ * Real.cos (k * x - ω.re * t + Complex.arg (u_hat i)) *
    Real.exp (ω.im * t)

lemma nsAcousticExact_def (u_bar : Fin 3 → ℝ) (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) :
    nsAcousticExact u_bar u_hat k ω x t = fun i ↦ u_bar i +
      ‖u_hat i‖ * Real.cos (k * x - ω.re * t + Complex.arg (u_hat i)) *
        Real.exp (ω.im * t) := by rfl

@[simp, grind =]
lemma nsAcousticExact_apply (u_bar : Fin 3 → ℝ) (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ)
    (x t : ℝ) (i : Fin 3) :
    nsAcousticExact u_bar u_hat k ω x t i =
      u_bar i + ‖u_hat i‖ * Real.cos (k * x - ω.re * t + Complex.arg (u_hat i)) *
        Real.exp (ω.im * t) := by rfl

/-- Initial condition of `nsAcousticExact` at `t = 0`. -/
theorem nsAcousticExact_zero (u_bar : Fin 3 → ℝ) (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ)
    (x : ℝ) (i : Fin 3) :
    nsAcousticExact u_bar u_hat k ω x 0 i =
      u_bar i + ‖u_hat i‖ * Real.cos (k * x + Complex.arg (u_hat i)) := by
  simp [nsAcousticExact_apply]

/-- Exact real-part identity `u_exact(x, t) = u_bar + Re(nsComplexPlaneWave u_hat k ω x t)` for
all complex amplitude vectors `u_hat` (including components where `u_hat i = 0`). -/
theorem nsAcousticExact_eq_add_re (u_bar : Fin 3 → ℝ) (u_hat : Fin 3 → ℂ) (k : ℝ) (ω : ℂ)
    (x t : ℝ) (i : Fin 3) :
    nsAcousticExact u_bar u_hat k ω x t i =
      u_bar i + (nsComplexPlaneWave u_hat k ω x t i).re := by
  rw [nsAcousticExact_apply, nsComplexPlaneWave_apply]
  by_cases hz : u_hat i = 0
  · simp [hz]
  · conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (u_hat i)]
    have hexp : Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - ω * (t : ℂ))) *
        ((‖u_hat i‖ : ℂ) * Complex.exp ((Complex.arg (u_hat i) : ℂ) * Complex.I)) =
        (‖u_hat i‖ : ℂ) * Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - ω * (t : ℂ)) +
          (Complex.arg (u_hat i) : ℂ) * Complex.I) := by
      rw [Complex.exp_add]; ring
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_re]
    have hre : (Complex.I * ((k : ℂ) * (x : ℂ) - ω * (t : ℂ)) +
        (Complex.arg (u_hat i) : ℂ) * Complex.I).re = ω.im * t := by
      simp
    have him : (Complex.I * ((k : ℂ) * (x : ℂ) - ω * (t : ℂ)) +
        (Complex.arg (u_hat i) : ℂ) * Complex.I).im =
        k * x - ω.re * t + Complex.arg (u_hat i) := by
      simp
    rw [hre, him]
    ring

/-- Whenever `(ω, u_hat)` solves the acoustic dispersion problem
`nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat = ω • u_hat`, the real perturbation
`u_tilde(x, t) = nsAcousticExact u_bar u_hat k ω x t - u_bar` is an exact classical solution of
the real linearized 1D Navier–Stokes PDE across all `(x, t) : ℝ × ℝ`. -/
theorem nsAcousticExact_perturbation_solves_linearizedNS {γ ν Pr : ℝ} {u_bar : Fin 3 → ℝ}
    {u_hat : Fin 3 → ℂ} {k : ℝ} {ω : ℂ}
    (heig : nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat = ω • u_hat) (x t : ℝ) :
    let u_tilde := fun y s : ℝ ↦ nsAcousticExact u_bar u_hat k ω y s - u_bar
    deriv (fun s : ℝ ↦ u_tilde x s) t +
        eulerFluxJacobian γ u_bar *ᵥ deriv (fun y : ℝ ↦ u_tilde y t) x =
      nsDiffMatrix γ ν Pr u_bar *ᵥ
        deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u_tilde z t) y) x := by
  intro u_tilde
  let w := nsComplexPlaneWave u_hat k ω
  have hu_re : ∀ y s : ℝ, u_tilde y s = fun i ↦ (w y s i).re := fun y s ↦ by
    ext i
    change nsAcousticExact u_bar u_hat k ω y s i - u_bar i = (nsComplexPlaneWave u_hat k ω y s i).re
    rw [nsAcousticExact_eq_add_re]
    ring
  have hdt : HasDerivAt (fun s : ℝ ↦ u_tilde x s)
      (fun i ↦ (((-Complex.I * ω) • w x t) i).re) t := by
    simp only [hu_re]
    rw [hasDerivAt_pi]; intro i
    exact hasDerivAt_re ((hasDerivAt_pi.mp (hasDerivAt_nsComplexPlaneWave_t u_hat k ω x t)) i)
  have hdx_all : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ u_tilde z t)
      (fun i ↦ (((Complex.I * (k : ℂ)) • w y t) i).re) y := fun y ↦ by
    simp only [hu_re]
    rw [hasDerivAt_pi]; intro i
    exact hasDerivAt_re ((hasDerivAt_pi.mp (hasDerivAt_nsComplexPlaneWave_x u_hat k ω y t)) i)
  have hdxx : HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u_tilde z t) y)
      (fun i ↦ (((-(k : ℂ) ^ 2) • w x t) i).re) x := by
    have heq : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u_tilde z t) y) =
        fun y i ↦ (deriv (fun z : ℝ ↦ w z t) y i).re := by
      ext y i
      rw [(hdx_all y).deriv, (hasDerivAt_nsComplexPlaneWave_x u_hat k ω y t).deriv]
    rw [heq, hasDerivAt_pi]; intro i
    exact hasDerivAt_re ((hasDerivAt_pi.mp (hasDerivAt_nsComplexPlaneWave_xx u_hat k ω x t)) i)
  have hcplx := ((nsComplexPlaneWave_solves_linearizedNS_iff γ ν Pr u_bar u_hat k ω x t).1).mpr heig
  rw [(hasDerivAt_nsComplexPlaneWave_t u_hat k ω x t).deriv,
    (hasDerivAt_nsComplexPlaneWave_x u_hat k ω x t).deriv,
    (hasDerivAt_nsComplexPlaneWave_xx u_hat k ω x t).deriv] at hcplx
  rw [hdt.deriv, (hdx_all x).deriv, hdxx.deriv]
  ext i
  have hre := congr_arg Complex.re (congr_fun hcplx i)
  simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.map_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    nsComplexPlaneWave_apply] at hre ⊢
  linarith

/-- Spectral temporal damping of linearized 1D Navier–Stokes acoustic modes via thermodynamic
entropy symmetrization: on any physically admissible base state `u_bar` with `0 ≤ ν` and
`0 < Pr`, every dispersion eigenvalue `ω` (`u_hat ≠ 0`) satisfies `ω.im ≤ 0` and
`exp(ω.im * t) ≤ 1` for all `0 ≤ t`. -/
theorem nsAcousticEigenvalue_im_nonpos {γ ν Pr : ℝ} {u_bar : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u_bar) (hν : 0 ≤ ν) (hPr : 0 < Pr) {k : ℝ} {ω : ℂ}
    {u_hat : Fin 3 → ℂ} (hu_hat : u_hat ≠ 0)
    (heig : nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat = ω • u_hat) :
    ω.im ≤ 0 ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t → Real.exp (ω.im * t) ≤ 1 := by
  set A₀ := nsEntropyHessian γ u_bar
  set J := eulerFluxJacobian γ u_bar
  set D := nsDiffMatrix γ ν Pr u_bar
  have hA₀_pd : A₀.PosDef := nsEntropyHessian_posDef hu
  have hA₀_symm : A₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₀_pd.isHermitian
  have hAJ_symm : (A₀ * J).IsSymm := nsEntropyHessian_mul_eulerFluxJacobian_isSymm hu
  have hAD_psd : (A₀ * D).PosSemidef :=
    (posDef_left_mul_posSemidef_iff hA₀_pd).mpr
      (nsDiffMatrix_mul_nsEntropyHessian_inv_posSemidef hu hν hPr)
  have hAD_symm : (A₀ * D).IsSymm := Matrix.isHermitian_iff_isSymm.mp hAD_psd.isHermitian
  set zr : Fin 3 → ℝ := fun i ↦ (u_hat i).re
  set zi : Fin 3 → ℝ := fun i ↦ (u_hat i).im
  have hz_ne : zr ≠ 0 ∨ zi ≠ 0 := by
    by_contra h
    push Not at h
    apply hu_hat
    ext i
    exact Complex.ext (congr_fun h.1 i) (congr_fun h.2 i)
  have hα_pos : 0 < zr ⬝ᵥ (A₀ *ᵥ zr) + zi ⬝ᵥ (A₀ *ᵥ zi) := by
    have hnn_r : 0 ≤ zr ⬝ᵥ (A₀ *ᵥ zr) := by
      simpa using hA₀_pd.posSemidef.dotProduct_mulVec_nonneg zr
    have hnn_i : 0 ≤ zi ⬝ᵥ (A₀ *ᵥ zi) := by
      simpa using hA₀_pd.posSemidef.dotProduct_mulVec_nonneg zi
    rcases hz_ne with hzr | hzi
    · have hpos_r : 0 < zr ⬝ᵥ (A₀ *ᵥ zr) := by simpa using hA₀_pd.dotProduct_mulVec_pos hzr
      linarith
    · have hpos_i : 0 < zi ⬝ᵥ (A₀ *ᵥ zi) := by simpa using hA₀_pd.dotProduct_mulVec_pos hzi
      linarith
  have hδ_nonneg : 0 ≤ zr ⬝ᵥ ((A₀ * D) *ᵥ zr) + zi ⬝ᵥ ((A₀ * D) *ᵥ zi) := by
    have h1 : 0 ≤ zr ⬝ᵥ ((A₀ * D) *ᵥ zr) := by simpa using hAD_psd.dotProduct_mulVec_nonneg zr
    have h2 : 0 ≤ zi ⬝ᵥ ((A₀ * D) *ᵥ zi) := by simpa using hAD_psd.dotProduct_mulVec_nonneg zi
    linarith
  let φ : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hmul : A₀.map Complex.ofReal *ᵥ (nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat) =
      ω • (A₀.map Complex.ofReal *ᵥ u_hat) := by
    rw [heig, Matrix.mulVec_smul]
  have hlhs : A₀.map Complex.ofReal *ᵥ (nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat) =
      (k : ℂ) • ((A₀ * J).map Complex.ofReal *ᵥ u_hat) -
        (Complex.I * (k : ℂ) ^ 2) • ((A₀ * D).map Complex.ofReal *ᵥ u_hat) := by
    have hAJ_map : A₀.map Complex.ofReal * J.map Complex.ofReal = (A₀ * J).map Complex.ofReal :=
      (map_mul φ A₀ J).symm
    have hAD_map : A₀.map Complex.ofReal * D.map Complex.ofReal = (A₀ * D).map Complex.ofReal :=
      (map_mul φ A₀ D).symm
    rw [nsAcousticMatrix_def, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hAJ_map, hAD_map]
  have hdot := congr_arg (fun v ↦ star u_hat ⬝ᵥ v) (hlhs.symm.trans hmul)
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul,
    complex_quadForm_ofReal_symm hA₀_symm u_hat,
    complex_quadForm_ofReal_symm hAJ_symm u_hat,
    complex_quadForm_ofReal_symm hAD_symm u_hat] at hdot
  have him := congr_arg Complex.im hdot
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, add_zero, zero_mul] at him
  have him_eq : ω.im * (zr ⬝ᵥ (A₀ *ᵥ zr) + zi ⬝ᵥ (A₀ *ᵥ zi)) =
      -(k ^ 2 * (zr ⬝ᵥ ((A₀ * D) *ᵥ zr) + zi ⬝ᵥ ((A₀ * D) *ᵥ zi))) := by
    have hksq_re : ((k : ℂ) ^ 2).re = k ^ 2 := by simp [sq]
    rw [hksq_re] at him
    linarith
  have hω_im : ω.im ≤ 0 := by
    have hprod_nonpos : ω.im * (zr ⬝ᵥ (A₀ *ᵥ zr) + zi ⬝ᵥ (A₀ *ᵥ zi)) ≤ 0 := by
      rw [him_eq]
      exact neg_nonpos.mpr (mul_nonneg (sq_nonneg k) hδ_nonneg)
    exact nonpos_of_mul_nonpos_left hprod_nonpos hα_pos
  refine ⟨hω_im, fun t ht ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hω_im ht)⟩

/-- Inviscid (`ν = 0`) Euler limit of `nsAcousticMatrix`: its complex spectrum equals
`{((v - c) * k : ℂ), (v * k : ℂ), ((v + c) * k : ℂ)}`, and the downstream acoustic mode
`ω = ((v + c) * k : ℂ)` admits an eigenvector `u_hat` with unit density component
`u_hat 0 = 1`. -/
theorem nsAcousticMatrix_inviscid_spectrum {γ : ℝ} (Pr : ℝ) {u_bar : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u_bar) (k : ℝ) :
    let v := u_bar 1 / u_bar 0
    let c := nsSoundSpeed γ u_bar
    spectrum ℂ (nsAcousticMatrix γ 0 Pr u_bar k) =
        {(((v - c) * k : ℝ) : ℂ), ((v * k : ℝ) : ℂ), (((v + c) * k : ℝ) : ℂ)} ∧
      ∃ u_hat : Fin 3 → ℂ,
        u_hat 0 = 1 ∧
          nsAcousticMatrix γ 0 Pr u_bar k *ᵥ u_hat = (((v + c) * k : ℝ) : ℂ) • u_hat := by
  intro v c
  have hD0 : nsDiffMatrix γ 0 Pr u_bar = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nsDiffMatrix_apply]
  have hmat : nsAcousticMatrix γ 0 Pr u_bar k =
      (k : ℂ) • (eulerFluxJacobian γ u_bar).map Complex.ofReal := by
    simp [nsAcousticMatrix_def, hD0]
  obtain ⟨Q, hQ_det, hJ_diag⟩ := eulerFluxJacobian_diagonalization hu
  have hQu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ_det
  let φ : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let uℂ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := Units.map (φ : Matrix (Fin 3) (Fin 3) ℝ →* _) hQu.unit
  have hu_inv : Units.val hQu.unit⁻¹ = Q⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    change Units.val hQu.unit * Units.val hQu.unit⁻¹ = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have huℂ_val : Units.val uℂ = Q.map Complex.ofReal := rfl
  have huℂ_inv : Units.val uℂ⁻¹ = (Q⁻¹).map Complex.ofReal := by
    change φ (Units.val hQu.unit⁻¹) = φ Q⁻¹
    rw [hu_inv]
  set d : Fin 3 → ℂ :=
    ![(((v - c) * k : ℝ) : ℂ), ((v * k : ℝ) : ℂ), (((v + c) * k : ℝ) : ℂ)]
  have hconj : nsAcousticMatrix γ 0 Pr u_bar k =
      Units.val uℂ * Matrix.diagonal d * Units.val uℂ⁻¹ := by
    rw [hmat, hJ_diag]
    have hmap : ((Q * Matrix.diagonal ![v - c, v, v + c] * Q⁻¹).map Complex.ofReal) =
        Q.map Complex.ofReal * (Matrix.diagonal ![v - c, v, v + c]).map Complex.ofReal *
          (Q⁻¹).map Complex.ofReal := by
      change φ (Q * Matrix.diagonal ![v - c, v, v + c] * Q⁻¹) =
        φ Q * φ (Matrix.diagonal ![v - c, v, v + c]) * φ Q⁻¹
      rw [map_mul, map_mul]
    rw [hmap, ← huℂ_val, ← huℂ_inv]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, d]
    ring
  have hspec : spectrum ℂ (nsAcousticMatrix γ 0 Pr u_bar k) =
      {(((v - c) * k : ℝ) : ℂ), ((v * k : ℝ) : ℂ), (((v + c) * k : ℝ) : ℂ)} := by
    rw [hconj, spectrum.units_conjugate, spectrum_diagonal, range_vec3]
  refine ⟨hspec, ?_⟩
  have hcsq : c ^ 2 = γ * (γ - 1) * (u_bar 2 / u_bar 0 - v ^ 2 / 2) := by
    simpa [c, v, eulerInternalEnergy_def] using hu.soundSpeed_sq
  let w_real : Fin 3 → ℝ :=
    nsStateFrame u_bar *ᵥ ![1, c, (γ - 1) * eulerInternalEnergy u_bar]
  let u_hat : Fin 3 → ℂ := fun i ↦ (w_real i : ℂ)
  refine ⟨u_hat, ?_, ?_⟩
  · simp [u_hat, w_real, Matrix.mulVec, dotProduct, Fin.sum_univ_three, nsStateFrame_apply]
  · have hJ_eig : eulerFluxJacobian γ u_bar *ᵥ w_real = (v + c) • w_real := by
      refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩
      · simp only [w_real, v, c, eulerFluxJacobian_apply, nsStateFrame_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one,
          Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      · simp only [w_real, v, c, eulerFluxJacobian_apply, nsStateFrame_apply,
          eulerInternalEnergy_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
          smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -hcsq
      · simp only [w_real, v, c, eulerFluxJacobian_apply, nsStateFrame_apply,
          eulerInternalEnergy_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
          smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -v * hcsq
    rw [hmat, Matrix.smul_mulVec]
    ext i
    have hi := congr_arg Complex.ofReal (congr_fun hJ_eig i)
    simp only [u_hat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul] at hi ⊢
    rw [hi]
    ring

/-- Eigenvector phase and amplitude normalization: any acoustic eigenvector `u_hat` with nonzero
density component `u_hat 0 ≠ 0` can be rescaled to `u_hat' = ((A : ℂ) / u_hat 0) • u_hat` (`0 < A`)
so that `u_hat'` remains an eigenvector for `ω` with density amplitude `‖u_hat' 0‖ = A` and zero
density phase `Complex.arg (u_hat' 0) = 0`. -/
theorem nsAcousticEigenvector_normalize {γ ν Pr : ℝ} {u_bar : Fin 3 → ℝ} {k : ℝ} {ω : ℂ}
    {u_hat : Fin 3 → ℂ} (h0 : u_hat 0 ≠ 0) {A : ℝ} (hA : 0 < A)
    (heig : nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat = ω • u_hat) :
    let u_hat' : Fin 3 → ℂ := ((A : ℂ) / u_hat 0) • u_hat
    nsAcousticMatrix γ ν Pr u_bar k *ᵥ u_hat' = ω • u_hat' ∧
      u_hat' 0 = (A : ℂ) ∧
      ‖u_hat' 0‖ = A ∧
      Complex.arg (u_hat' 0) = 0 := by
  intro u_hat'
  have h0' : u_hat' 0 = (A : ℂ) := by
    simp only [u_hat', Pi.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ (A : ℂ) h0
  refine ⟨?_, h0', ?_, ?_⟩
  · change nsAcousticMatrix γ ν Pr u_bar k *ᵥ (((A : ℂ) / u_hat 0) • u_hat) =
      ω • (((A : ℂ) / u_hat 0) • u_hat)
    rw [Matrix.mulVec_smul, heig, smul_comm]
  · rw [h0', Complex.norm_real, Real.norm_of_nonneg hA.le]
  · rw [h0', Complex.arg_ofReal_of_nonneg hA.le]

/-- Supersonic base flow state `u_bar` (`γ = 7 / 5`, `ρ = 1`, `u = 2 * √(7 / 5)`, `P = 1`) for
the linear acoustics benchmark. -/
noncomputable def nsAcousticBaseState : Fin 3 → ℝ :=
  nsPrimitiveToConservative (7 / 5) 1 (2 * Real.sqrt (7 / 5)) 1

lemma nsAcousticBaseState_def :
    nsAcousticBaseState = nsPrimitiveToConservative (7 / 5) 1 (2 * Real.sqrt (7 / 5)) 1 := by rfl

@[simp, grind =]
lemma nsAcousticBaseState_apply (i : Fin 3) :
    nsAcousticBaseState i =
      nsPrimitiveToConservative (7 / 5) 1 (2 * Real.sqrt (7 / 5)) 1 i := by rfl

/-- Verification of the supersonic base state (`γ = 7 / 5`, Mach number `2 > 1`), unit-domain
spatial periodicity at wavenumber `k = 2 * π`, and acoustic Knudsen number scaling
`nsKnudsen μ a (1 / k) 1 = μ * k / a`. -/
theorem nsAcousticBaseState_properties :
    IsPhysicalNSState (7 / 5) nsAcousticBaseState ∧
      eulerPressure (7 / 5) nsAcousticBaseState = 1 ∧
      nsSoundSpeed (7 / 5) nsAcousticBaseState = Real.sqrt (7 / 5) ∧
      (nsAcousticBaseState 1 / nsAcousticBaseState 0) /
        nsSoundSpeed (7 / 5) nsAcousticBaseState = 2 ∧
      (∀ (u_hat : Fin 3 → ℂ) (ω : ℂ) (x t : ℝ),
        nsAcousticExact nsAcousticBaseState u_hat (2 * Real.pi) ω (x + 1) t =
          nsAcousticExact nsAcousticBaseState u_hat (2 * Real.pi) ω x t) ∧
      (∀ (μ a k : ℝ), k ≠ 0 → nsKnudsen μ a (1 / k) 1 = μ * k / a) := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hP : eulerPressure (7 / 5) nsAcousticBaseState = 1 :=
    eulerPressure_nsPrimitiveToConservative hγ.ne' one_ne_zero
  have hc : nsSoundSpeed (7 / 5) nsAcousticBaseState = Real.sqrt (7 / 5) := by
    rw [nsAcousticBaseState_def, nsSoundSpeed_nsPrimitiveToConservative hγ.ne' one_ne_zero]
    norm_num
  have hc_ne : Real.sqrt (7 / 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨?_, hP, hc, ?_, ?_, ?_⟩
  · rw [nsAcousticBaseState_def, isPhysicalNSState_nsPrimitiveToConservative_iff hγ]
    exact ⟨one_pos, one_pos⟩
  · rw [hc, nsAcousticBaseState_apply, nsAcousticBaseState_apply,
      nsPrimitiveToConservative_zero, nsPrimitiveToConservative_one]
    field_simp
  · intro u_hat ω x t
    ext i
    simp only [nsAcousticExact_apply]
    have hcos : Real.cos (2 * Real.pi * (x + 1) - ω.re * t + Complex.arg (u_hat i)) =
        Real.cos (2 * Real.pi * x - ω.re * t + Complex.arg (u_hat i)) := by
      have harg : 2 * Real.pi * (x + 1) - ω.re * t + Complex.arg (u_hat i) =
          (2 * Real.pi * x - ω.re * t + Complex.arg (u_hat i)) + 2 * Real.pi := by ring
      rw [harg, Real.cos_add_two_pi]
    rw [hcos]
  · intro μ a k hk
    rw [nsKnudsen_apply]
    field_simp

end Section6_2

end Papers.arxiv_2310_08356
