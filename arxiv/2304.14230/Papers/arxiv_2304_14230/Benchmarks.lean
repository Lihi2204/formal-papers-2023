module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14230.StokesOperators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytical Verification of 2D and 3D Stokes Benchmarks

This module formalizes the exact analytical solutions and flux/mean-value identities for the
four numerical benchmark problems in Section 7 (`NumericalExample.tex`) of Frachon, Nilsson, and
Zahedi (`arXiv:2304.14230v1`), proved entirely under standard Lean axioms:

1. **Swirling vortex benchmark (`Section 7.1`, `NumericalExample.tex:37-44`)**:
   `ex1Velocity`, `ex1Pressure`, `ex1Force`, homogeneous boundary vanishing `ex1_bdry_eq_zero`,
   pointwise incompressibility `ex1_div_eq_zero`, strong velocity-pressure Stokes verification
   `ex1_strongStokes`, and strong vorticity-velocity-pressure Stokes verification
   `ex1_strongVorticityStokes`.
2. **L-shaped channel benchmark (`Section 7.2`, `NumericalExample.tex:401-404`)**:
   parabolic inlet/outlet velocity profiles `ex2InletProfile`, `ex2OutletProfile` and exact
   inlet/outlet normal flux conservation `ex2_inlet_outlet_flux_balance`.
3. **No-flow hydrostatic benchmark (`Section 7.3`, `NumericalExample.tex:485-490`)**:
   `ex3Pressure`, `ex3Force`, strong velocity-pressure Stokes verification `ex3_strongStokes`,
   strong vorticity-velocity-pressure Stokes verification `ex3_strongVorticityStokes`, and
   zero-mean pressure identities `ex3_pressure_zero_mean`, `ex3_pressure_slice_zero_mean`.
4. **3D shear benchmark (`Section 7.4`, `NumericalExample.tex:664`)**:
   `ex3DVelocity`, `ex3DVorticity`, and simultaneous verification of both the 3D velocity-pressure
   and 3D vorticity-velocity-pressure strong Stokes systems (`ex3D_strongStokes`).

## Main declarations

* `ex1Velocity`, `ex1Pressure`, `ex1Force`, `ex1_bdry_eq_zero`, `ex1_div_eq_zero`,
  `ex1_strongStokes`, `ex1_strongVorticityStokes`.
* `ex2InletProfile`, `ex2OutletProfile`, `ex2_inlet_outlet_flux_balance`.
* `ex3Pressure`, `ex3Force`, `ex3_strongStokes`, `ex3_strongVorticityStokes`,
  `ex3_pressure_zero_mean`, `ex3_pressure_slice_zero_mean`.
* `ex3DVelocity`, `ex3DVorticity`, `ex3D_strongStokes`.

## Source correspondence

* `NumericalExample.tex` (`Section 7.1`, lines `37-44`):
  `ex1Velocity`, `ex1Pressure`, `ex1Force`, `ex1_bdry_eq_zero`, `ex1_div_eq_zero`,
  `ex1_strongStokes`, `ex1_strongVorticityStokes`.
* `NumericalExample.tex` (`Section 7.2`, lines `401-404`):
  `ex2InletProfile`, `ex2OutletProfile`, `ex2_inlet_outlet_flux_balance`.
* `NumericalExample.tex` (`Section 7.3`, lines `485-490`):
  `ex3Pressure`, `ex3Force`, `ex3_strongStokes`, `ex3_strongVorticityStokes`,
  `ex3_pressure_zero_mean`, `ex3_pressure_slice_zero_mean`.
* `NumericalExample.tex` (`Section 7.4`, line `664`):
  `ex3DVelocity`, `ex3DVorticity`, `ex3D_strongStokes`.
-/

public section

namespace Papers.arxiv_2304_14230

/-! ### 1. Homogeneous Swirling Vortex Benchmark -/

private noncomputable def ex1R2 (p : Vec2) : ℝ :=
  (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 - 1 / 4

/-- Exact velocity field of the swirling vortex benchmark on the disk of radius `1/2` centered at
`(1/2, 1/2)`:
`\mathbf{u}(x,y) = (2((x-1/2)^2 + (y-1/2)^2 - 1/4)(2y-1),`
` -2((x-1/2)^2 + (y-1/2)^2 - 1/4)(2x-1))^T`. -/
noncomputable def ex1Velocity (p : Vec2) : Vec2 :=
  let r2 := (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 - 1 / 4
  vec2 (2 * r2 * (2 * p 1 - 1)) (-2 * r2 * (2 * p 0 - 1))

/-- Exact pressure field `p(x,y) = 10(x^2 - y^2)^2` of the swirling vortex benchmark. -/
def ex1Pressure (p : Vec2) : ℝ :=
  10 * (p 0 ^ 2 - p 1 ^ 2) ^ 2

/-- Manufactured body force `\mathbf{f} = -\mu\Delta\mathbf{u} + \nabla p` for the swirling
vortex benchmark. -/
def ex1Force (mu : ℝ) (p : Vec2) : Vec2 :=
  vec2
    (-16 * mu * (2 * p 1 - 1) + 40 * p 0 * (p 0 ^ 2 - p 1 ^ 2))
    (16 * mu * (2 * p 0 - 1) - 40 * p 1 * (p 0 ^ 2 - p 1 ^ 2))

theorem ex1Velocity_def :
    ex1Velocity = fun p : Vec2 ↦
      let r2 := (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 - 1 / 4
      vec2 (2 * r2 * (2 * p 1 - 1)) (-2 * r2 * (2 * p 0 - 1)) := by
  ext p i; rw [ex1Velocity]

@[simp] theorem ex1Velocity_zero (p : Vec2) :
    ex1Velocity p 0 =
      2 * ((p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 - 1 / 4) * (2 * p 1 - 1) := by
  rw [ex1Velocity_def]; simp

@[simp] theorem ex1Velocity_one (p : Vec2) :
    ex1Velocity p 1 =
      -2 * ((p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 - 1 / 4) * (2 * p 0 - 1) := by
  rw [ex1Velocity_def]; simp

theorem ex1Pressure_def :
    ex1Pressure = fun p : Vec2 ↦ 10 * (p 0 ^ 2 - p 1 ^ 2) ^ 2 := by
  ext p; rw [ex1Pressure]

@[simp] theorem ex1Pressure_apply (p : Vec2) :
    ex1Pressure p = 10 * (p 0 ^ 2 - p 1 ^ 2) ^ 2 := by
  rw [ex1Pressure_def]

theorem ex1Force_def (mu : ℝ) :
    ex1Force mu = fun p : Vec2 ↦
      vec2
        (-16 * mu * (2 * p 1 - 1) + 40 * p 0 * (p 0 ^ 2 - p 1 ^ 2))
        (16 * mu * (2 * p 0 - 1) - 40 * p 1 * (p 0 ^ 2 - p 1 ^ 2)) := by
  ext p i; rw [ex1Force]

@[simp] theorem ex1Force_zero (mu : ℝ) (p : Vec2) :
    ex1Force mu p 0 = -16 * mu * (2 * p 1 - 1) + 40 * p 0 * (p 0 ^ 2 - p 1 ^ 2) := by
  rw [ex1Force_def]; simp

@[simp] theorem ex1Force_one (mu : ℝ) (p : Vec2) :
    ex1Force mu p 1 = 16 * mu * (2 * p 0 - 1) - 40 * p 1 * (p 0 ^ 2 - p 1 ^ 2) := by
  rw [ex1Force_def]; simp

private lemma ex1Velocity_contDiff : ContDiff ℝ 2 ex1Velocity := by
  have hc0 : ContDiff ℝ 2 (fun y : Vec2 ↦ y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff
  have hc1 : ContDiff ℝ 2 (fun y : Vec2 ↦ y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff
  have hr2 : ContDiff ℝ 2 ex1R2 := by
    change ContDiff ℝ 2 fun y : Vec2 ↦ (y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2 - 1 / 4
    exact (((hc0.sub contDiff_const).pow 2).add ((hc1.sub contDiff_const).pow 2)).sub
      contDiff_const
  have heq : ex1Velocity =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
        fun y : Vec2 ↦ ![2 * ex1R2 y * (2 * y 1 - 1), -2 * ex1R2 y * (2 * y 0 - 1)] := by
    ext y i
    fin_cases i <;> simp [ex1R2]
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_const.mul hr2).mul ((contDiff_const.mul hc1).sub contDiff_const)
  · exact (contDiff_const.mul hr2).mul ((contDiff_const.mul hc0).sub contDiff_const)

private lemma partialDeriv2_ex1Velocity_zero (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ ex1Velocity y 0) x =
      if i = 0 then 2 * (2 * x 0 - 1) * (2 * x 1 - 1)
      else 2 * (2 * x 1 - 1) ^ 2 + 4 * ex1R2 x := by
  have hp0 : HasFDerivAt (fun y : Vec2 ↦ y 0) (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Vec2 ↦ y 1) (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).hasFDerivAt
  have hr2 := (((hp0.sub_const (1 / 2)).pow 2).add ((hp1.sub_const (1 / 2)).pow 2)).sub_const
    (1 / 4)
  have hy1 := (hp1.const_mul 2).sub_const 1
  have hd : HasFDerivAt (fun y ↦ ex1Velocity y 0) _ x :=
    ((hr2.const_mul 2).mul hy1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y ↦ by
        simp only [ex1Velocity_zero, Pi.mul_apply, Pi.add_apply]))
  rw [partialDeriv2_def, hd.fderiv]
  fin_cases i <;> simp [ex1R2] <;> ring

private lemma partialDeriv2_ex1Velocity_one (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (fun y ↦ ex1Velocity y 1) x =
      if i = 0 then -2 * (2 * x 0 - 1) ^ 2 - 4 * ex1R2 x
      else -2 * (2 * x 1 - 1) * (2 * x 0 - 1) := by
  have hp0 : HasFDerivAt (fun y : Vec2 ↦ y 0) (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Vec2 ↦ y 1) (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).hasFDerivAt
  have hr2 := (((hp0.sub_const (1 / 2)).pow 2).add ((hp1.sub_const (1 / 2)).pow 2)).sub_const
    (1 / 4)
  have hy0 := (hp0.const_mul 2).sub_const 1
  have hd : HasFDerivAt (fun y ↦ ex1Velocity y 1) _ x :=
    ((hr2.const_mul (-2)).mul hy0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y ↦ by
        simp only [ex1Velocity_one, Pi.mul_apply, Pi.add_apply]))
  rw [partialDeriv2_def, hd.fderiv]
  fin_cases i <;> simp [ex1R2] <;> ring

private lemma curlVec2D_ex1Velocity (x : Vec2) :
    curlVec2D ex1Velocity x = 16 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) - 2 := by
  rw [curlVec2D_def, partialDeriv2_ex1Velocity_zero, partialDeriv2_ex1Velocity_one]
  simp only [ex1R2]
  norm_num
  ring

private lemma partialDeriv2_ex1Pressure (i : Fin 2) (x : Vec2) :
    partialDeriv2 i ex1Pressure x =
      if i = 0 then 40 * x 0 * (x 0 ^ 2 - x 1 ^ 2)
      else -40 * x 1 * (x 0 ^ 2 - x 1 ^ 2) := by
  have h0 := ((EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have h1 := ((EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have hd : HasFDerivAt ex1Pressure _ x := ((h0.sub h1).pow 2).const_mul 10
  rw [partialDeriv2_def, hd.fderiv]
  fin_cases i <;> simp <;> ring

/-- The swirling-vortex velocity field vanishes identically on the circle
`\{(x,y) : (x - 1/2)^2 + (y - 1/2)^2 = 1/4\}`. -/
theorem ex1_bdry_eq_zero {p : Vec2}
    (hp : (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 = 1 / 4) :
    ex1Velocity p = 0 := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  have hr : (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 - 1 / 4 = 0 := by linarith
  constructor
  · rw [ex1Velocity_zero, PiLp.zero_apply, hr]; ring
  · rw [ex1Velocity_one, PiLp.zero_apply, hr]; ring

/-- The swirling-vortex velocity field is pointwise divergence-free everywhere on
`\mathbb{R}^2`. -/
theorem ex1_div_eq_zero (p : Vec2) :
    div2D ex1Velocity p = 0 := by
  rw [div2D_def, partialDeriv2_ex1Velocity_zero, partialDeriv2_ex1Velocity_one]
  simp; ring

/-- The pair `(ex1Velocity, ex1Pressure)` solves the strong velocity-pressure Stokes system
`IsStrongStokesSolution2D` on the disk `B_{1/2}(1/2, 1/2)` with homogeneous Dirichlet data `0`
and body force `ex1Force mu`. -/
theorem ex1_strongStokes (mu : ℝ) :
    IsStrongStokesSolution2D
      {p : Vec2 | (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 < 1 / 4}
      {p : Vec2 | (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 = 1 / 4}
      mu (ex1Force mu) 0 ex1Velocity ex1Pressure := by
  rw [isStrongStokesSolution2D_iff]
  refine ⟨fun p _ ↦ ?_, fun p _ ↦ ex1_div_eq_zero p, fun p hp ↦ ex1_bdry_eq_zero hp⟩
  have hdiv_zero : (fun y ↦ mu * div2D ex1Velocity y) = (0 : Vec2 → ℝ) := by
    ext y; simp [ex1_div_eq_zero]
  have hcurl_eq : (fun y ↦ mu * curlVec2D ex1Velocity y) =
      fun y ↦ mu * (16 * ex1R2 y + 2) := by
    ext y
    rw [curlVec2D_ex1Velocity]
    congr 1
    simp only [ex1R2]
    ring
  have hcurl_deriv : ∀ i : Fin 2,
      partialDeriv2 i (fun y ↦ mu * (16 * ex1R2 y + 2)) p = mu * 16 * (2 * p i - 1) := by
    intro i
    have h0 := ((EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).hasFDerivAt (x := p)).sub_const (1 / 2)
    have h1 := ((EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).hasFDerivAt (x := p)).sub_const (1 / 2)
    have hr2 := ((h0.pow 2).add (h1.pow 2)).sub_const (1 / 4)
    have hd : HasFDerivAt (fun y ↦ mu * (16 * ex1R2 y + 2)) _ p :=
      ((hr2.const_mul 16).add_const 2).const_mul mu
    rw [partialDeriv2_def, hd.fderiv]
    fin_cases i <;> simp <;> ring
  rw [neg_mu_laplacian_eq_curl_curl_sub_grad_div ex1Velocity_contDiff mu p, hdiv_zero,
    grad2D_zero, sub_zero, hcurl_eq, PiLp.ext_iff, Fin.forall_fin_two]
  constructor
  · rw [PiLp.add_apply, curlScalar2D_zero, hcurl_deriv 1, grad2D_apply, partialDeriv2_ex1Pressure,
      ex1Force_zero]
    split_ifs <;> first | contradiction | ring
  · rw [PiLp.add_apply, curlScalar2D_one, hcurl_deriv 0, grad2D_apply, partialDeriv2_ex1Pressure,
      ex1Force_one]
    split_ifs with h
    · exact absurd h (by decide)
    · ring

/-- For any `\mu \ne 0`, `(ex1Velocity, ex1Pressure)` with vorticity
`\omega = \mu\,\mathrm{curl}\,\mathbf{u}` solves the strong vorticity-velocity-pressure Stokes
system `IsStrongVorticityStokesSolution2D` on the disk `B_{1/2}(1/2, 1/2)`. -/
theorem ex1_strongVorticityStokes {mu : ℝ} (hmu : mu ≠ 0) :
    IsStrongVorticityStokesSolution2D
      {p : Vec2 | (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 < 1 / 4}
      {p : Vec2 | (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 = 1 / 4}
      mu (ex1Force mu) 0 (fun x ↦ mu * curlVec2D ex1Velocity x) ex1Velocity ex1Pressure := by
  have hopen : IsOpen {p : Vec2 | (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 < 1 / 4} := by
    have hc0 : Continuous (fun p : Vec2 ↦ p 0) :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous
    have hc1 : Continuous (fun p : Vec2 ↦ p 1) :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous
    exact isOpen_Iio.preimage (((hc0.sub continuous_const).pow 2).add
      ((hc1.sub continuous_const).pow 2))
  exact (strongStokes_iff_strongVorticityStokes hopen hmu ex1Velocity_contDiff).mp
    (ex1_strongStokes mu)

/-! ### 2. L-Shaped Channel Inlet/Outlet Flux Conservation -/

/-- Parabolic inlet normal velocity profile `u_{\mathrm{in},1}(y) = y(2 - y)/2` on `[0, 2]`. -/
noncomputable def ex2InletProfile (y : ℝ) : ℝ :=
  y * (2 - y) / 2

/-- Parabolic outlet normal velocity profile `u_{\mathrm{out},1}(y) = 4(2 - y)(y - 1)` on
`[1, 2]`. -/
def ex2OutletProfile (y : ℝ) : ℝ :=
  4 * (2 - y) * (y - 1)

theorem ex2InletProfile_def : ex2InletProfile = fun y : ℝ ↦ y * (2 - y) / 2 := by
  ext y; rw [ex2InletProfile]

@[simp] theorem ex2InletProfile_apply (y : ℝ) : ex2InletProfile y = y * (2 - y) / 2 := by
  rw [ex2InletProfile_def]

theorem ex2OutletProfile_def : ex2OutletProfile = fun y : ℝ ↦ 4 * (2 - y) * (y - 1) := by
  ext y; rw [ex2OutletProfile]

@[simp] theorem ex2OutletProfile_apply (y : ℝ) : ex2OutletProfile y = 4 * (2 - y) * (y - 1) := by
  rw [ex2OutletProfile_def]

/-- Exact inlet/outlet normal flux compatibility on the L-shaped channel
`[0,2]^2 \cup [2,4] \times [1,2]`:
`\int_0^2 u_{\mathrm{in},1}(y)\,\mathrm{d}y = \frac{2}{3} =
  \int_1^2 u_{\mathrm{out},1}(y)\,\mathrm{d}y`. -/
theorem ex2_inlet_outlet_flux_balance :
    (∫ y in (0 : ℝ)..2, ex2InletProfile y) = 2 / 3 ∧
      (∫ y in (1 : ℝ)..2, ex2OutletProfile y) = 2 / 3 := by
  constructor
  · have hanti : ∀ y ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 / 2) - t ^ 3 * (1 / 6)) (ex2InletProfile y) y := by
      intro y _
      have hd := ((hasDerivAt_pow 2 y).mul_const (1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 3 y).mul_const (1 / 6 : ℝ))
      convert hd using 1
      simp; ring
    have hcont : Continuous ex2InletProfile := by
      rw [ex2InletProfile_def]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont.intervalIntegrable 0 2)]
    norm_num
  · have hanti : ∀ y ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ t ^ 3 * (-4 / 3) + t ^ 2 * 6 - t * 8)
          (ex2OutletProfile y) y := by
      intro y _
      have hd := (((hasDerivAt_pow 3 y).mul_const (-4 / 3 : ℝ)).add
        ((hasDerivAt_pow 2 y).mul_const (6 : ℝ))).sub ((hasDerivAt_id y).mul_const (8 : ℝ))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t ↦ by
        simp))).congr_deriv (by simp only [ex2OutletProfile_apply]; ring)
    have hcont : Continuous ex2OutletProfile := by
      rw [ex2OutletProfile_def]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont.intervalIntegrable 1 2)]
    norm_num

/-! ### 3. No-Flow Hydrostatic Pressure-Robustness Benchmark -/

/-- Exact hydrostatic pressure `p(x,y) = \mathrm{Ra}(y^3 - y^2/2 + y - 7/12)` of the no-flow
benchmark on `(0, 1)^2`. -/
noncomputable def ex3Pressure (ra : ℝ) (p : Vec2) : ℝ :=
  ra * (p 1 ^ 3 - p 1 ^ 2 / 2 + p 1 - 7 / 12)

/-- Hydrostatic body force `\mathbf{f}(x,y) = (0, \mathrm{Ra}(1 - y + 3y^2))^T` of the no-flow
benchmark on `(0, 1)^2`. -/
def ex3Force (ra : ℝ) (p : Vec2) : Vec2 :=
  vec2 0 (ra * (1 - p 1 + 3 * p 1 ^ 2))

theorem ex3Pressure_def (ra : ℝ) :
    ex3Pressure ra = fun p : Vec2 ↦ ra * (p 1 ^ 3 - p 1 ^ 2 / 2 + p 1 - 7 / 12) := by
  ext p; rw [ex3Pressure]

@[simp] theorem ex3Pressure_apply (ra : ℝ) (p : Vec2) :
    ex3Pressure ra p = ra * (p 1 ^ 3 - p 1 ^ 2 / 2 + p 1 - 7 / 12) := by
  rw [ex3Pressure_def]

theorem ex3Force_def (ra : ℝ) :
    ex3Force ra = fun p : Vec2 ↦ vec2 0 (ra * (1 - p 1 + 3 * p 1 ^ 2)) := by
  ext p i; rw [ex3Force]

@[simp] theorem ex3Force_zero (ra : ℝ) (p : Vec2) : ex3Force ra p 0 = 0 := by
  rw [ex3Force_def]; simp

@[simp] theorem ex3Force_one (ra : ℝ) (p : Vec2) :
    ex3Force ra p 1 = ra * (1 - p 1 + 3 * p 1 ^ 2) := by
  rw [ex3Force_def]; simp

private lemma partialDeriv2_ex3Pressure (ra : ℝ) (i : Fin 2) (x : Vec2) :
    partialDeriv2 i (ex3Pressure ra) x =
      if i = 0 then 0 else ra * (1 - x 1 + 3 * x 1 ^ 2) := by
  have hp1 : HasFDerivAt (fun y : Vec2 ↦ y 1) (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (ex3Pressure ra) _ x :=
    ((((((hp1.pow 3).sub ((hp1.pow 2).const_mul (1 / 2))).add hp1).sub_const
      (7 / 12))).const_mul ra).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y ↦ by
        simp only [ex3Pressure_apply, Pi.add_apply, Pi.sub_apply]; ring))
  rw [partialDeriv2_def, hd.fderiv]
  fin_cases i
  · simp
  · dsimp
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
    congr 1
    simp
    ring

/-- The no-flow hydrostatic pair `(\mathbf{0}, ex3Pressure ra)` solves `IsStrongStokesSolution2D`
on `(0,1)^2` for all `\mu, \mathrm{Ra} \in \mathbb{R}`. -/
theorem ex3_strongStokes (mu ra : ℝ) :
    IsStrongStokesSolution2D
      {p : Vec2 | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}
      (frontier {p : Vec2 | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1})
      mu (ex3Force ra) 0 0 (ex3Pressure ra) := by
  rw [isStrongStokesSolution2D_iff]
  refine ⟨fun p _ ↦ ?_, fun p _ ↦ div2D_zero p, fun _ _ ↦ rfl⟩
  have h0_cd : ContDiff ℝ 2 (0 : Vec2 → Vec2) := contDiff_const
  have hc : (fun y : Vec2 ↦ mu * curlVec2D (0 : Vec2 → Vec2) y) = 0 := by
    ext y; simp [curlVec2D_zero]
  have hd : (fun y : Vec2 ↦ mu * div2D (0 : Vec2 → Vec2) y) = 0 := by
    ext y; simp [div2D_zero]
  rw [neg_mu_laplacian_eq_curl_curl_sub_grad_div h0_cd mu p, hc, hd, curlScalar2D_zero_fun,
    grad2D_zero, sub_self, zero_add, PiLp.ext_iff, Fin.forall_fin_two]
  constructor
  · rw [grad2D_apply, partialDeriv2_ex3Pressure, ex3Force_zero]; simp
  · rw [grad2D_apply, partialDeriv2_ex3Pressure, ex3Force_one]; simp

/-- For any `\mu \ne 0` and `\mathrm{Ra} \in \mathbb{R}`, the no-flow pair `(\mathbf{0},
\mathbf{0}, ex3Pressure ra)` solves `IsStrongVorticityStokesSolution2D` on `(0,1)^2`. -/
theorem ex3_strongVorticityStokes {mu : ℝ} (hmu : mu ≠ 0) (ra : ℝ) :
    IsStrongVorticityStokesSolution2D
      {p : Vec2 | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}
      (frontier {p : Vec2 | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1})
      mu (ex3Force ra) 0 0 0 (ex3Pressure ra) := by
  have hopen : IsOpen {p : Vec2 | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1} := by
    have heq : {p : Vec2 | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1} =
        ((EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ) ⁻¹' Set.Ioo 0 1) ∩
        ((EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ) ⁻¹' Set.Ioo 0 1) := by
      ext p; simp [and_assoc]
    rw [heq]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous)
  have h0_cd : ContDiff ℝ 2 (0 : Vec2 → Vec2) := contDiff_const
  have hst := (strongStokes_iff_strongVorticityStokes hopen hmu h0_cd).mp
    (ex3_strongStokes mu ra)
  have hzero : (fun x : Vec2 ↦ mu * curlVec2D (0 : Vec2 → Vec2) x) = 0 := by
    ext x; simp [curlVec2D_zero]
  rwa [hzero] at hst

/-- The hydrostatic pressure polynomial `p(x,y) = \mathrm{Ra}(y^3 - y^2/2 + y - 7/12)` has zero
integral mean over `[0,1]` in `y`, hence over `[0,1]^2`. -/
theorem ex3_pressure_zero_mean (ra : ℝ) :
    ∫ y in (0 : ℝ)..1, ra * (y ^ 3 - y ^ 2 / 2 + y - 7 / 12) = 0 := by
  have hanti : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ra * (t ^ 4 / 4 - t ^ 3 / 6 + t ^ 2 / 2 - 7 * t / 12))
        (ra * (y ^ 3 - y ^ 2 / 2 + y - 7 / 12)) y := by
    intro y _
    have hd := (((((hasDerivAt_pow 4 y).div_const 4).sub
      ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 2 y).div_const 2)).sub
      ((hasDerivAt_id y).const_mul (7 / 12 : ℝ))).const_mul ra
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, id_eq]; ring))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- Vertical slice integral mean of `ex3Pressure` over `[0, 1]` vanishes for every `x`. -/
theorem ex3_pressure_slice_zero_mean (ra x : ℝ) :
    (∫ y in (0 : ℝ)..1, ex3Pressure ra (vec2 x y)) = 0 := by
  simp only [ex3Pressure_apply, vec2_one]
  exact ex3_pressure_zero_mean ra

/-! ### 4. Three-Dimensional Shear Benchmark -/

/-- Exact 3D shear velocity `\mathbf{u}(x,y,z) = (z/2, 0, 0)^T` on the ball
`B_{2/3}(\mathbf{0})`. -/
noncomputable def ex3DVelocity (p : Vec3) : Vec3 :=
  vec3 (p 2 / 2) 0 0

/-- Exact constant vorticity `\boldsymbol{\omega} = \nabla \times \mathbf{u} = (0, 1/2, 0)^T`
for the 3D shear benchmark with `\mu = 1`. -/
noncomputable def ex3DVorticity (_p : Vec3) : Vec3 :=
  vec3 0 (1 / 2) 0

theorem ex3DVelocity_def : ex3DVelocity = fun p : Vec3 ↦ vec3 (p 2 / 2) 0 0 := by
  ext p i; rw [ex3DVelocity]

@[simp] theorem ex3DVelocity_zero (p : Vec3) : ex3DVelocity p 0 = p 2 / 2 := by
  rw [ex3DVelocity_def]; simp

@[simp] theorem ex3DVelocity_one (p : Vec3) : ex3DVelocity p 1 = 0 := by
  rw [ex3DVelocity_def]; simp

@[simp] theorem ex3DVelocity_two (p : Vec3) : ex3DVelocity p 2 = 0 := by
  rw [ex3DVelocity_def]; simp

theorem ex3DVorticity_def : ex3DVorticity = fun _ : Vec3 ↦ vec3 0 (1 / 2) 0 := by
  ext p i; rw [ex3DVorticity]

@[simp] theorem ex3DVorticity_zero (p : Vec3) : ex3DVorticity p 0 = 0 := by
  rw [ex3DVorticity_def]; simp

@[simp] theorem ex3DVorticity_one (p : Vec3) : ex3DVorticity p 1 = 1 / 2 := by
  rw [ex3DVorticity_def]; simp

@[simp] theorem ex3DVorticity_two (p : Vec3) : ex3DVorticity p 2 = 0 := by
  rw [ex3DVorticity_def]; simp

/-- The 3D shear velocity `ex3DVelocity` with zero pressure solves both the 3D velocity-pressure
Stokes system `IsStrongStokesSolution3D` and the 3D vorticity-velocity-pressure Stokes system
`IsStrongVorticityStokesSolution3D` on `B_{2/3}(\mathbf{0})` with `\mu = 1`, body force
`\mathbf{f} = 0`, and boundary datum `\mathbf{g} = ex3DVelocity`. -/
theorem ex3D_strongStokes :
    IsStrongStokesSolution3D
      (Metric.ball (0 : Vec3) (2 / 3))
      (Metric.sphere (0 : Vec3) (2 / 3))
      1 0 ex3DVelocity ex3DVelocity 0 ∧
    IsStrongVorticityStokesSolution3D
      (Metric.ball (0 : Vec3) (2 / 3))
      (Metric.sphere (0 : Vec3) (2 / 3))
      1 0 ex3DVelocity ex3DVorticity ex3DVelocity 0 := by
  have hu_comp0 : (fun y : Vec3 ↦ ex3DVelocity y 0) =
      fun y : Vec3 ↦ (1 / 2 : ℝ) * (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) y := by
    ext y; simp [div_eq_inv_mul]
  have hp0 : ∀ i : Fin 3, partialDeriv3 i (fun y : Vec3 ↦ ex3DVelocity y 0) =
      fun _ ↦ if i = 2 then (1 / 2 : ℝ) else 0 := by
    intro i; ext y
    have hd : HasFDerivAt (fun z : Vec3 ↦ (1 / 2 : ℝ) * (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) z)
        ((1 / 2 : ℝ) • (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) y :=
      (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_smul (1 / 2 : ℝ)
    rw [partialDeriv3_def, hu_comp0, hd.fderiv]
    simp [eq_comm]
  have hp1 : ∀ i : Fin 3, partialDeriv3 i (fun y : Vec3 ↦ ex3DVelocity y 1) = 0 := by
    intro i; ext y; simp [partialDeriv3_def]
  have hp2 : ∀ i : Fin 3, partialDeriv3 i (fun y : Vec3 ↦ ex3DVelocity y 2) = 0 := by
    intro i; ext y; simp [partialDeriv3_def]
  have hu_smooth : ContDiff ℝ 2 ex3DVelocity := by
    have heq : ex3DVelocity =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘
          fun y : Vec3 ↦ ![(1 / 2 : ℝ) * y 2, 0, 0] := by
      ext y i; fin_cases i <;> simp [div_eq_inv_mul]
    rw [heq]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact contDiff_const.mul (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff
    · exact contDiff_const
    · exact contDiff_const
  have hstrong : IsStrongStokesSolution3D
      (Metric.ball (0 : Vec3) (2 / 3))
      (Metric.sphere (0 : Vec3) (2 / 3))
      1 0 ex3DVelocity ex3DVelocity 0 := by
    rw [isStrongStokesSolution3D_iff]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, fun _ _ ↦ rfl⟩
    · have hdiv_zero : (fun y : Vec3 ↦ (1 : ℝ) * div3D ex3DVelocity y) = 0 := by
        ext y
        rw [div3D_def, hp0, hp1, hp2]
        simp
      have hcurl_const : (fun y : Vec3 ↦ (1 : ℝ) • curl3D ex3DVelocity y) =
          fun _ ↦ vec3 0 (1 / 2) 0 := by
        ext y i
        rw [one_smul, curl3D_def, hp0 1, hp0 2, hp1 0, hp1 2, hp2 0, hp2 1]
        fin_cases i <;> simp
      rw [neg_mu_laplacian_eq_curl_curl_sub_grad_div_3D hu_smooth 1 x, hdiv_zero, grad3D_zero,
        sub_zero, hcurl_const, add_zero]
      ext i
      rw [curl3D_def]
      fin_cases i <;> simp [partialDeriv3_const]
    · rw [div3D_def, hp0, hp1, hp2]
      simp
  refine ⟨hstrong, ?_⟩
  have hcurl_eq : (fun x : Vec3 ↦ (1 : ℝ) • curl3D ex3DVelocity x) = ex3DVorticity := by
    ext x i
    rw [one_smul, curl3D_def, hp0 1, hp0 2, hp1 0, hp1 2, hp2 0, hp2 1]
    fin_cases i <;> simp
  rw [← hcurl_eq]
  exact (strongStokes3D_iff_strongVorticityStokes3D Metric.isOpen_ball one_ne_zero hu_smooth).mp
    hstrong

end Papers.arxiv_2304_14230
