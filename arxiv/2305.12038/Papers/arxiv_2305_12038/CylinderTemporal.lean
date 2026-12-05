/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v1), https://arxiv.org/abs/2305.12038v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.MultiDim
public import Papers.arxiv_2305_12038.MultiDimStabilized
public import Papers.arxiv_2305_12038.OneDimExact

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# ASU Angle Bounds, 3D Cylindrical Reduction, and Temporal SUPG Equivalence

This module formalizes the multidimensional analytical properties from Sections 3.1, 3.3, and 3.5
of Esmaily and Jia (`arXiv:2305.12038v1`):

1. **Section 3.1**: sign properties of
   $\mathrm{Im}(\hat{\omega})$ and $\mathrm{Re}(\kappa_{\mathrm{ASU}})$, the frequency lower bound
   implied by $\kappa + \mathrm{Re}(\kappa_{\mathrm{ASU}}) < 0$, and the uniform bound
   $|\mathrm{Im}(\hat{\omega}_{\rm lim})| \le (\pi \tau_{\rm diff})^{-1}$ from $\tau_{\max}$.
2. **Section 3.3**: exact reduction of the 3D cylindrical convection-diffusion
   boundary value problem with axial velocity and lateral homogeneous Neumann condition to
   `exactSol1D`.
3. **Section 3.5**: equivalence of
   the temporal SUPG residual and bilinear form evaluated on time-harmonic fields with `supgFormMD`.

## Main declarations

* Section 3.1 ASU angle and limiter bounds: `asuLimiter_omegaHat_im_pos`,
  `asuLimiter_kappaASUMD_re_neg`, `asuLimiter_omegaHat_im_neg`,
  `asuLimiter_instability_freq_bound`, `asuLimiter_omegaHatLim_im_abs_le`.
* Section 3.3 3D cylinder reduction: `cylinder3DSol`, `cylinder3DSol_def`,
  `cylinder3DSol_re_grad`, `cylinder3DSol_im_grad`, `cylinder3DSol_complexStrongResidualMD`,
  `cylinder3DSol_inlet`, `cylinder3DSol_outlet`, `cylinder3DSol_lateral_neumann`,
  `cylinder3DSol_solves_bvp3D`.
* Section 3.5 temporal SUPG equivalence: `temporalSUPGResidual`, `temporalSUPGResidual_def`,
  `temporalSUPGResidual_zero`, `temporalSUPGResidualLin`, `temporalSUPGResidualLin_def`,
  `temporalSUPGResidualLin_zero`, `temporalSUPGForm`, `temporalSUPGForm_def`,
  `temporalSUPGFormLin`, `temporalSUPGFormLin_def`, `temporalSUPGResidual_timeHarmonic`,
  `temporalSUPGResidualLin_timeHarmonic`, `temporalSUPGFormLin_timeHarmonic`,
  `temporalSUPGFormLin_zero_sub_quarterPeriod_eq_supgFormMD`,
  `temporalSUPGFormLin_eq_zero_iff_supgFormMD`.
* Concrete non-vacuity witness: `cylinder3D_and_temporalSUPG_witness`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`):
  * Section 3.1 (, , lines 693–716):
    `asuLimiter_omegaHat_im_pos`, `asuLimiter_kappaASUMD_re_neg`, `asuLimiter_omegaHat_im_neg`,
    `asuLimiter_instability_freq_bound`, `asuLimiter_omegaHatLim_im_abs_le`.
  * Section 3.3 (, lines 835–842): `cylinder3DSol`,
    `cylinder3DSol_complexStrongResidualMD`, `cylinder3DSol_inlet`, `cylinder3DSol_outlet`,
    `cylinder3DSol_lateral_neumann`, `cylinder3DSol_solves_bvp3D`.
  * Section 3.5:
    `temporalSUPGResidual`, `temporalSUPGResidualLin`, `temporalSUPGForm`, `temporalSUPGFormLin`,
    `temporalSUPGResidual_timeHarmonic`, `temporalSUPGResidualLin_timeHarmonic`,
    `temporalSUPGFormLin_timeHarmonic`, `temporalSUPGFormLin_zero_sub_quarterPeriod_eq_supgFormMD`,
    `temporalSUPGFormLin_eq_zero_iff_supgFormMD`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1. Section 3.1: ASU Sign Properties and Limiter Angle Bounds -/

section Section31Bounds

/-- For `0 < ω` and `0 < ω τ < π`, `Im(ω̂) > 0`. -/
theorem asuLimiter_omegaHat_im_pos {ω τ : ℝ} (hω : 0 < ω) (hpos : 0 < ω * τ)
    (hlt : ω * τ < Real.pi) : 0 < (omegaHat ω τ).im := by
  rw [omegaHat_im]; exact mul_pos hω (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

/-- For `0 < ω`, `0 < ω τ < π`, and `0 < G : G`, `Re(κ_ASU) < 0`. -/
theorem asuLimiter_kappaASUMD_re_neg {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} {ω τ : ℝ}
    (hω : 0 < ω) (hpos : 0 < ω * τ) (hlt : ω * τ < Real.pi) (hGG : 0 < frobeniusInner G G) :
    (kappaASUMD G (omegaHat ω τ)).re < 0 := by
  rw [kappaASUMD_re]
  have him : 0 < (omegaHat ω τ).im := asuLimiter_omegaHat_im_pos hω hpos hlt
  have hsq : 0 < (Real.sqrt (frobeniusInner G G))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hGG)
  nlinarith

/-- For `0 < ω` and `π < ω τ < 2π`, `Im(ω̂) < 0`. -/
theorem asuLimiter_omegaHat_im_neg {ω τ : ℝ} (hω : 0 < ω) (hgt : Real.pi < ω * τ)
    (hlt : ω * τ < 2 * Real.pi) : (omegaHat ω τ).im < 0 := by
  rw [omegaHat_im]
  have hsin : Real.sin (ω * τ) < 0 := by
    have hpos : 0 < Real.sin (ω * τ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hpos; linarith
  exact mul_neg_of_pos_of_neg hω hsin

/-- Potential sign flip `κ + Re(κ_ASU) < 0` implies `(3 / 2) κ √(G : G) < τ ω²`. -/
theorem asuLimiter_instability_freq_bound {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} {κ ω τ : ℝ}
    (hω : 0 < ω) (hτ : 0 < τ) (hGG : 0 < frobeniusInner G G)
    (hneg : κ + (kappaASUMD G (omegaHat ω τ)).re < 0) :
    (3 / 2 : ℝ) * κ * Real.sqrt (frobeniusInner G G) < τ * ω ^ 2 := by
  rw [kappaASUMD_re, omegaHat_im] at hneg
  have hsq_pos : 0 < Real.sqrt (frobeniusInner G G) := Real.sqrt_pos.mpr hGG
  have hsin_le : Real.sin (ω * τ) ≤ ω * τ :=
    (le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq (abs_of_pos (mul_pos hω hτ)))
  have hbound : κ < (2 / 3 : ℝ) * (Real.sqrt (frobeniusInner G G))⁻¹ * (τ * ω ^ 2) := by
    have hlt : κ < (2 / 3 : ℝ) * (Real.sqrt (frobeniusInner G G))⁻¹ * ω * Real.sin (ω * τ) := by
      linarith
    have hmul : (2 / 3 : ℝ) * (Real.sqrt (frobeniusInner G G))⁻¹ * ω * Real.sin (ω * τ) ≤
        (2 / 3 : ℝ) * (Real.sqrt (frobeniusInner G G))⁻¹ * (τ * ω ^ 2) := by
      nlinarith [mul_nonneg (show 0 ≤ (2 / 3 : ℝ) * (Real.sqrt (frobeniusInner G G))⁻¹ * ω by
        positivity) (sub_nonneg.mpr hsin_le)]
    exact hlt.trans_le hmul
  have hmul := mul_lt_mul_of_pos_left hbound
    (show (0 : ℝ) < (3 / 2 : ℝ) * Real.sqrt (frobeniusInner G G) by positivity)
  calc (3 / 2 : ℝ) * κ * Real.sqrt (frobeniusInner G G)
      = ((3 / 2 : ℝ) * Real.sqrt (frobeniusInner G G)) * κ := by ring
    _ < ((3 / 2 : ℝ) * Real.sqrt (frobeniusInner G G)) *
          ((2 / 3 : ℝ) * (Real.sqrt (frobeniusInner G G))⁻¹ * (τ * ω ^ 2)) := hmul
    _ = τ * ω ^ 2 := by field_simp [hsq_pos.ne']

/-- Diffusive time-scale limiter: for `0 < ω`, `0 ≤ τ`, and `0 < τ_diff`,
`|Im(ω̂_lim)| ≤ (π τ_diff)⁻¹`. -/
theorem asuLimiter_omegaHatLim_im_abs_le {ω τ τ_diff : ℝ}
    (hω : 0 < ω) (hτ : 0 ≤ τ) (hτdiff : 0 < τ_diff) :
    |(omegaHatLim ω τ (tauMax ω τ_diff)).im| ≤ (Real.pi * τ_diff)⁻¹ := by
  rw [omegaHatLim_im, abs_mul, abs_of_pos hω]
  have hτmax_pos : 0 < tauMax ω τ_diff := tauMax_pos hω.ne' hτdiff
  calc ω * |Real.sin (ω * min τ (tauMax ω τ_diff))|
      ≤ ω * |ω * min τ (tauMax ω τ_diff)| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hω.le
    _ = ω ^ 2 * min τ (tauMax ω τ_diff) := by
        rw [abs_of_nonneg (mul_nonneg hω.le (le_min hτ hτmax_pos.le))]; ring
    _ ≤ ω ^ 2 * tauMax ω τ_diff := by gcongr; exact min_le_right _ _
    _ = (Real.pi * τ_diff)⁻¹ := by
        rw [tauMax_def]; field_simp [hω.ne', Real.pi_ne_zero, hτdiff.ne']

end Section31Bounds

/-! ### 2. Section 3.3: 3D Cylindrical Domain Exact Solution Reduction -/

section Cylinder3D

/-- 3D cylindrical exact frequency-domain solution obtained by lifting `exactSol1D` along the
axial coordinate `x₂`. -/
def cylinder3DSol (a ω L κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  exactSol1D a ω L κ (x.ofLp 2)

/-- Definitional unfolding of `cylinder3DSol`. -/
theorem cylinder3DSol_def (a ω L κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylinder3DSol a ω L κ x = exactSol1D a ω L κ (x.ofLp 2) := rfl

private def coord2Proj3D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

private lemma euclidGrad_coord2_eq {g : ℝ → ℝ} {g' : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : HasDerivAt g g' (x.ofLp 2)) :
    euclidGrad (fun y ↦ g (y.ofLp 2)) x = EuclideanSpace.single 2 g' := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (y.ofLp 2))
      (g' • coord2Proj3D) x := hg.comp_hasFDerivAt x coord2Proj3D.hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_euclidGrad_left, hfd.fderiv]
  simp [coord2Proj3D, PiLp.inner_apply, mul_comm]

private lemma euclidDiv_coord2_eq {g g' : ℝ → ℝ} {g'' κ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (hg' : HasDerivAt g' g'' (x.ofLp 2)) :
    euclidDiv (fun z ↦ κ • euclidGrad (fun y ↦ g (y.ofLp 2)) z) x = κ * g'' := by
  have hF_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ κ • euclidGrad (fun y ↦ g (y.ofLp 2)) z) =
      fun z ↦ (κ * g' (z.ofLp 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext z i; rw [euclidGrad_coord2_eq (hg (z.ofLp 2))]
    simp [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  have hfd_s : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ κ * g' (z.ofLp 2))
      ((κ * g'') • coord2Proj3D) x := by
    rw [← smul_smul]; exact (hg'.comp_hasFDerivAt x coord2Proj3D.hasFDerivAt).const_mul κ
  have hfd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ κ • euclidGrad (fun y ↦ g (y.ofLp 2)) z)
      (((κ * g'') • coord2Proj3D).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x := by
    rw [hF_eq]; exact hfd_s.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  rw [euclidDiv_def, hfd.fderiv]
  simp [coord2Proj3D, Fin.sum_univ_three]

/-- Real-part Euclidean gradient of `cylinder3DSol`. -/
theorem cylinder3DSol_re_grad (a ω L κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    euclidGrad (fun y ↦ (cylinder3DSol a ω L κ y).re) x =
      EuclideanSpace.single 2 (deriv (exactSol1D a ω L κ) (x.ofLp 2)).re := by
  simpa [cylinder3DSol_def] using euclidGrad_coord2_eq
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x.ofLp 2)
      (hasDerivAt_exactSol1D a ω L κ (x.ofLp 2)).differentiableAt.hasDerivAt)

/-- Imaginary-part Euclidean gradient of `cylinder3DSol`. -/
theorem cylinder3DSol_im_grad (a ω L κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    euclidGrad (fun y ↦ (cylinder3DSol a ω L κ y).im) x =
      EuclideanSpace.single 2 (deriv (exactSol1D a ω L κ) (x.ofLp 2)).im := by
  simpa [cylinder3DSol_def] using euclidGrad_coord2_eq
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (x.ofLp 2)
      (hasDerivAt_exactSol1D a ω L κ (x.ofLp 2)).differentiableAt.hasDerivAt)

/-- `cylinder3DSol` satisfies the 3D strong-form convection-diffusion PDE with uniform axial
velocity `(0, 0, a)` and zero source everywhere on `ℝ³` whenever `0 < L` and `0 < κ`. -/
theorem cylinder3DSol_complexStrongResidualMD {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexStrongResidualMD (fun _ ↦ EuclideanSpace.single 2 a) ω (fun _ ↦ κ) 0
      (cylinder3DSol a ω L κ) x = 0 := by
  have hd1 : ∀ s : ℝ, HasDerivAt (exactSol1D a ω L κ) (deriv (exactSol1D a ω L κ) s) s :=
    fun s ↦ (hasDerivAt_exactSol1D a ω L κ s).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (deriv (exactSol1D a ω L κ))
      (deriv (deriv (exactSol1D a ω L κ)) (x.ofLp 2)) (x.ofLp 2) :=
    (hasDerivAt_deriv_exactSol1D a ω L κ (x.ofLp 2)).differentiableAt.hasDerivAt
  have hdiv_re : euclidDiv (fun z ↦ κ • euclidGrad (fun y ↦ (cylinder3DSol a ω L κ y).re) z) x =
      κ * (deriv (deriv (exactSol1D a ω L κ)) (x.ofLp 2)).re :=
    euclidDiv_coord2_eq (fun s ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hd1 s))
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x.ofLp 2) hd2)
  have hdiv_im : euclidDiv (fun z ↦ κ • euclidGrad (fun y ↦ (cylinder3DSol a ω L κ y).im) z) x =
      κ * (deriv (deriv (exactSol1D a ω L κ)) (x.ofLp 2)).im :=
    euclidDiv_coord2_eq (fun s ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hd1 s))
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (x.ofLp 2) hd2)
  rw [complexStrongResidualMD_def, cylinder3DSol_re_grad, cylinder3DSol_im_grad, hdiv_re, hdiv_im]
  simp only [PiLp.inner_apply, PiLp.single_apply, Fin.sum_univ_three, Pi.zero_apply, sub_zero,
    cylinder3DSol_def]
  have h1 : (a : ℂ) * deriv (exactSol1D a ω L κ) (x.ofLp 2) =
      (((deriv (exactSol1D a ω L κ) (x.ofLp 2)).re * a : ℝ) : ℂ) +
        Complex.I * (((deriv (exactSol1D a ω L κ) (x.ofLp 2)).im * a : ℝ) : ℂ) := by
    have hre := Complex.re_add_im (deriv (exactSol1D a ω L κ) (x.ofLp 2))
    push_cast; linear_combination (a : ℂ) * hre.symm
  have h2 : (κ : ℂ) * deriv (deriv (exactSol1D a ω L κ)) (x.ofLp 2) =
      ((κ * (deriv (deriv (exactSol1D a ω L κ)) (x.ofLp 2)).re : ℝ) : ℂ) +
        Complex.I * ((κ * (deriv (deriv (exactSol1D a ω L κ)) (x.ofLp 2)).im : ℝ) : ℂ) := by
    have hre := Complex.re_add_im (deriv (deriv (exactSol1D a ω L κ)) (x.ofLp 2))
    push_cast; linear_combination (κ : ℂ) * hre.symm
  have hode := exactSol1D_ode (a := a) (ω := ω) hL hκ (x.ofLp 2)
  have hri : ∀ u v : ℝ, inner ℝ u v = v * u := fun _ _ ↦ rfl
  simp only [hri, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add]
  linear_combination hode - h1 + h2

/-- Inlet Dirichlet boundary condition `cylinder3DSol = 0` when `x₂ = 0`. -/
theorem cylinder3DSol_inlet {a ω L κ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x.ofLp 2 = 0) :
    cylinder3DSol a ω L κ x = 0 := by
  rw [cylinder3DSol_def, hx, exactSol1D_zero]

/-- Outlet Dirichlet boundary condition `cylinder3DSol = 1` when `x₂ = L`, `0 < L`, `0 < κ`, and
`a ≠ 0 ∨ ω ≠ 0`. -/
theorem cylinder3DSol_outlet {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (h : a ≠ 0 ∨ ω ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x.ofLp 2 = L) :
    cylinder3DSol a ω L κ x = 1 := by
  rw [cylinder3DSol_def, hx, exactSol1D_L hL hκ h]

/-- Lateral cylindrical shell homogeneous Neumann condition: any vector `n` perpendicular to the
axial direction (`n₂ = 0`) yields zero normal diffusive flux. -/
theorem cylinder3DSol_lateral_neumann (a ω L κ : ℝ) (x n : EuclideanSpace ℝ (Fin 3))
    (hn : n.ofLp 2 = 0) :
    (κ : ℂ) * ((inner ℝ n (euclidGrad (fun y ↦ (cylinder3DSol a ω L κ y).re) x) : ℂ) +
      Complex.I * (inner ℝ n (euclidGrad (fun y ↦ (cylinder3DSol a ω L κ y).im) x) : ℂ)) = 0 := by
  rw [cylinder3DSol_re_grad, cylinder3DSol_im_grad]
  simp [PiLp.inner_apply, hn]

/-- Full 3D cylindrical BVP reduction: on the open cylinder
`Ω = {x | x₂ ∈ (0, L) ∧ x₀² + x₁² < R²}` with end-cap Dirichlet boundary `Γ_g` (`x₂ ∈ {0, L}`)
and lateral cylindrical shell `Γ_h` (`x₀² + x₁² = R²`) with radial normal
`n(x) = (x₀/R, x₁/R, 0)`, `cylinder3DSol` solves both the complex strong BVP and its real-imaginary
system via `complexStrongPDE_iff_real_imag`. -/
theorem cylinder3DSol_solves_bvp3D {a ω L κ : ℝ} (R : ℝ) (hL : 0 < L) (hκ : 0 < κ)
    (h : a ≠ 0 ∨ ω ≠ 0) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | x.ofLp 2 ∈ Set.Ioo 0 L ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 < R ^ 2}
    let Γ_g : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | (x.ofLp 2 = 0 ∨ x.ofLp 2 = L) ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ R ^ 2}
    let Γ_h : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | x.ofLp 2 ∈ Set.Icc 0 L ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = R ^ 2}
    let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ if x.ofLp 2 = 0 then 0 else 1
    let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ EuclideanSpace.single 0 (x.ofLp 0 / R) + EuclideanSpace.single 1 (x.ofLp 1 / R)
    let aVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ EuclideanSpace.single 2 a
    let φ := cylinder3DSol a ω L κ
    ((∀ x ∈ Ω, complexStrongResidualMD aVec ω (fun _ ↦ κ) 0 φ x = 0) ∧
      (∀ x ∈ Γ_g, φ x = g x) ∧
      (∀ x ∈ Γ_h, (κ : ℂ) * ((inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).re) x) : ℂ) +
        Complex.I * (inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).im) x) : ℂ)) = 0)) ∧
    ((∀ x ∈ Ω,
        resReal aVec ω (fun _ ↦ κ) (fun y ↦ ((0 : EuclideanSpace ℝ (Fin 3) → ℂ) y).re)
          (fun y ↦ (φ y).re) (fun y ↦ (φ y).im) x = 0 ∧
        resImag aVec ω (fun _ ↦ κ) (fun y ↦ ((0 : EuclideanSpace ℝ (Fin 3) → ℂ) y).im)
          (fun y ↦ (φ y).re) (fun y ↦ (φ y).im) x = 0) ∧
      (∀ x ∈ Γ_g, (φ x).re = (g x).re ∧ (φ x).im = (g x).im) ∧
      (∀ x ∈ Γ_h,
        κ * inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).re) x) = 0 ∧
        κ * inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).im) x) = 0)) := by
  intro Ω Γ_g Γ_h g n aVec φ
  have hcomplex :
      (∀ x ∈ Ω, complexStrongResidualMD aVec ω (fun _ ↦ κ) 0 φ x = 0) ∧
      (∀ x ∈ Γ_g, φ x = g x) ∧
      (∀ x ∈ Γ_h, (κ : ℂ) * ((inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).re) x) : ℂ) +
        Complex.I * (inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).im) x) : ℂ)) = 0) := by
    refine ⟨fun x _ ↦ cylinder3DSol_complexStrongResidualMD hL hκ x, ?_,
      fun x _ ↦ cylinder3DSol_lateral_neumann a ω L κ x (n x) (by simp [n])⟩
    intro x hx
    rcases hx.1 with hx0 | hxL
    · simp only [g, hx0, ↓reduceIte]; exact cylinder3DSol_inlet hx0
    · have hne : x.ofLp 2 ≠ 0 := by rw [hxL]; exact hL.ne'
      simp only [g, hne, ↓reduceIte]
      exact cylinder3DSol_outlet hL hκ h hxL
  exact ⟨hcomplex, by simpa using
    (complexStrongPDE_iff_real_imag Ω Γ_g Γ_h aVec n ω (fun _ ↦ κ) 0 g 0 φ).mp hcomplex⟩

end Cylinder3D

/-! ### 3. Section 3.5: Temporal SUPG Time-Harmonic Equivalence -/

section TemporalSUPG

/-- Strong residual of the temporal convection-diffusion equation:
`r̂(φ̂)(x, t) = ∂_t φ̂(x, t) + a(x) · ∇_x φ̂(x, t) - ∇_x · (κ ∇_x φ̂)(x, t)`. -/
def temporalSUPGResidual {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ φHat x s) t +
    inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x) -
    euclidDiv (fun z ↦ κ z • euclidGrad (fun y ↦ φHat y t) z) x

/-- Definitional unfolding of `temporalSUPGResidual`. -/
theorem temporalSUPGResidual_def {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    temporalSUPGResidual a κ φHat x t =
      deriv (fun s ↦ φHat x s) t +
        inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x) -
        euclidDiv (fun z ↦ κ z • euclidGrad (fun y ↦ φHat y t) z) x := rfl

/-- `temporalSUPGResidual` vanishes on the zero field. -/
@[simp]
theorem temporalSUPGResidual_zero {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    temporalSUPGResidual a κ 0 x t = 0 := by
  rw [temporalSUPGResidual_def]
  have hdt : deriv (fun s : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) x s) t = 0 := by simp
  have hgrad0 : euclidGrad (fun y : EuclideanSpace ℝ (Fin d) ↦
      (0 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) y t) = 0 := by
    change euclidGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0; ext z; simp
  have hdiv0 : euclidDiv (fun z : EuclideanSpace ℝ (Fin d) ↦
      κ z • euclidGrad (fun y : EuclideanSpace ℝ (Fin d) ↦
        (0 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) y t) z) = 0 := by
    rw [hgrad0]
    have h0 : (fun z : EuclideanSpace ℝ (Fin d) ↦
        κ z • (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) z) = 0 := by ext z; simp
    rw [h0]; ext z; simp
  rw [hdt, hdiv0, hgrad0]; simp

/-- Linear-element temporal SUPG residual `r̂_lin(φ̂)(x, t) = ∂_t φ̂(x, t) + a(x) · ∇_x φ̂(x, t)`
(dropping second-order spatial derivatives inside linear elements). -/
def temporalSUPGResidualLin {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ φHat x s) t + inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x)

/-- Definitional unfolding of `temporalSUPGResidualLin`. -/
theorem temporalSUPGResidualLin_def {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    temporalSUPGResidualLin a φHat x t =
      deriv (fun s ↦ φHat x s) t + inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x) := rfl

/-- `temporalSUPGResidualLin` vanishes on the zero field. -/
@[simp]
theorem temporalSUPGResidualLin_zero {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    temporalSUPGResidualLin a 0 x t = 0 := by
  simp [temporalSUPGResidualLin_def]

/-- Element-wise temporal SUPG semi-discrete form. -/
def temporalSUPGForm {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (elems : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (φHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) : ℝ :=
  l2Inner Ω w (fun x ↦ deriv (fun s ↦ φHat x s) t) +
    l2Inner Ω w (fun x ↦ inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x)) +
    l2VecInner Ω (euclidGrad w) (fun x ↦ κ x • euclidGrad (fun y ↦ φHat y t) x) +
    ∑ e : Fin K, l2Inner (elems e) (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w x))
      (fun x ↦ temporalSUPGResidual a κ φHat x t)

/-- Definitional unfolding of `temporalSUPGForm`. -/
theorem temporalSUPGForm_def {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (elems : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (φHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) :
    temporalSUPGForm Ω elems a κ τ w φHat t =
      l2Inner Ω w (fun x ↦ deriv (fun s ↦ φHat x s) t) +
        l2Inner Ω w (fun x ↦ inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x)) +
        l2VecInner Ω (euclidGrad w) (fun x ↦ κ x • euclidGrad (fun y ↦ φHat y t) x) +
        ∑ e : Fin K, l2Inner (elems e) (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w x))
          (fun x ↦ temporalSUPGResidual a κ φHat x t) := rfl

/-- Linear-element global temporal SUPG form over `Ω`. -/
def temporalSUPGFormLin {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (φHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) : ℝ :=
  l2Inner Ω w (fun x ↦ deriv (fun s ↦ φHat x s) t) +
    l2Inner Ω w (fun x ↦ inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x)) +
    l2VecInner Ω (euclidGrad w) (fun x ↦ κ x • euclidGrad (fun y ↦ φHat y t) x) +
    l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w x))
      (fun x ↦ temporalSUPGResidualLin a φHat x t)

/-- Definitional unfolding of `temporalSUPGFormLin`. -/
theorem temporalSUPGFormLin_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (φHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) :
    temporalSUPGFormLin Ω a κ τ w φHat t =
      l2Inner Ω w (fun x ↦ deriv (fun s ↦ φHat x s) t) +
        l2Inner Ω w (fun x ↦ inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x)) +
        l2VecInner Ω (euclidGrad w) (fun x ↦ κ x • euclidGrad (fun y ↦ φHat y t) x) +
        l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w x))
          (fun x ↦ temporalSUPGResidualLin a φHat x t) := rfl

private lemma deriv_timeHarmonic_time (c_r c_i ω t : ℝ) :
    deriv (fun s : ℝ ↦ c_r * Real.cos (ω * s) - c_i * Real.sin (ω * s)) t =
      (-ω * c_i) * Real.cos (ω * t) - (ω * c_r) * Real.sin (ω * t) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ω
  have hc : HasDerivAt (fun s : ℝ ↦ c_r * Real.cos (ω * s)) (-Real.sin (ω * t) * ω * c_r) t := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_cos (ω * t)).comp t h1).const_mul c_r
  have hs : HasDerivAt (fun s : ℝ ↦ c_i * Real.sin (ω * s)) (Real.cos (ω * t) * ω * c_i) t := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_sin (ω * t)).comp t h1).const_mul c_i
  exact (hc.sub hs).deriv.trans (by ring)

private lemma euclidGrad_timeHarmonic_space {d : ℕ}
    {φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ} (ω t : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hφ_r : DifferentiableAt ℝ φ_r x) (hφ_i : DifferentiableAt ℝ φ_i x) :
    euclidGrad (fun y ↦ φ_r y * Real.cos (ω * t) - φ_i y * Real.sin (ω * t)) x =
      Real.cos (ω * t) • euclidGrad φ_r x - Real.sin (ω * t) • euclidGrad φ_i x := by
  have h1 : (fun y ↦ φ_r y * Real.cos (ω * t) - φ_i y * Real.sin (ω * t)) =
      fun y ↦ Real.cos (ω * t) * φ_r y - Real.sin (ω * t) * φ_i y := by ext y; ring
  rw [h1, euclidGrad_sub (hφ_r.const_mul _) (hφ_i.const_mul _),
    euclidGrad_smul _ hφ_r, euclidGrad_smul _ hφ_i]

/-- Time-harmonic splitting of `temporalSUPGResidual`:
`r̂(φ_r cos(ωt) - φ_i sin(ωt)) = r_r cos(ωt) - r_i sin(ωt)`. -/
theorem temporalSUPGResidual_timeHarmonic {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : ℝ) (κ φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (t : ℝ)
    (hφ_r : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ φ_r z)
    (hφ_i : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ φ_i z)
    (hκ_r : DifferentiableAt ℝ (fun z ↦ κ z • euclidGrad φ_r z) x)
    (hκ_i : DifferentiableAt ℝ (fun z ↦ κ z • euclidGrad φ_i z) x) :
    temporalSUPGResidual a κ (fun y s ↦ φ_r y * Real.cos (ω * s) - φ_i y * Real.sin (ω * s)) x t =
      resReal a ω κ 0 φ_r φ_i x * Real.cos (ω * t) -
        resImag a ω κ 0 φ_r φ_i x * Real.sin (ω * t) := by
  have hgrad_x := euclidGrad_timeHarmonic_space ω t hφ_r.self_of_nhds hφ_i.self_of_nhds
  have hF_ev : (fun z ↦ κ z • euclidGrad
      (fun y ↦ φ_r y * Real.cos (ω * t) - φ_i y * Real.sin (ω * t)) z) =ᶠ[𝓝 x]
      fun z ↦ Real.cos (ω * t) • (κ z • euclidGrad φ_r z) +
        (-Real.sin (ω * t)) • (κ z • euclidGrad φ_i z) := by
    filter_upwards [hφ_r, hφ_i] with z hzr hzi
    rw [euclidGrad_timeHarmonic_space ω t hzr hzi, smul_sub, smul_comm (κ z), smul_comm (κ z),
      sub_eq_add_neg, ← neg_smul]
  have hdiv_x : euclidDiv (fun z ↦ κ z • euclidGrad
      (fun y ↦ φ_r y * Real.cos (ω * t) - φ_i y * Real.sin (ω * t)) z) x =
      Real.cos (ω * t) * euclidDiv (fun z ↦ κ z • euclidGrad φ_r z) x -
        Real.sin (ω * t) * euclidDiv (fun z ↦ κ z • euclidGrad φ_i z) x := by
    rw [euclidDiv_def, hF_ev.fderiv_eq, ← euclidDiv_def]
    have hadd : euclidDiv (fun z ↦ Real.cos (ω * t) • (κ z • euclidGrad φ_r z) +
        (-Real.sin (ω * t)) • (κ z • euclidGrad φ_i z)) x =
        euclidDiv (fun z ↦ Real.cos (ω * t) • (κ z • euclidGrad φ_r z)) x +
          euclidDiv (fun z ↦ (-Real.sin (ω * t)) • (κ z • euclidGrad φ_i z)) x :=
      euclidDiv_add (hκ_r.const_smul (Real.cos (ω * t))) (hκ_i.const_smul (-Real.sin (ω * t)))
    rw [hadd, euclidDiv_smul (Real.cos (ω * t)) hκ_r, euclidDiv_smul (-Real.sin (ω * t)) hκ_i]; ring
  rw [temporalSUPGResidual_def, deriv_timeHarmonic_time, hgrad_x, hdiv_x, resReal_def, resImag_def]
  simp only [Pi.zero_apply, sub_zero, inner_sub_right, real_inner_smul_right]; ring

/-- Time-harmonic splitting of `temporalSUPGResidualLin`:
`r̂_lin(φ_r cos(ωt) - φ_i sin(ωt)) = r_{r,lin} cos(ωt) - r_{i,lin} sin(ωt)`. -/
theorem temporalSUPGResidualLin_timeHarmonic {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : ℝ) (φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (t : ℝ)
    (hφ_r : DifferentiableAt ℝ φ_r x) (hφ_i : DifferentiableAt ℝ φ_i x) :
    temporalSUPGResidualLin a
      (fun y s ↦ φ_r y * Real.cos (ω * s) - φ_i y * Real.sin (ω * s)) x t =
      resRealLin a ω φ_r φ_i x * Real.cos (ω * t) -
        resImagLin a ω φ_r φ_i x * Real.sin (ω * t) := by
  rw [temporalSUPGResidualLin_def, deriv_timeHarmonic_time,
    euclidGrad_timeHarmonic_space ω t hφ_r hφ_i, resRealLin_def, resImagLin_def]
  simp only [inner_sub_right, real_inner_smul_right]; ring

private lemma supgFormMD_add_zero_split {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) :
    supgFormMD Ω a ω κ τ w_r w_i φ_r φ_i =
      supgFormMD Ω a ω κ τ w_r 0 φ_r φ_i + supgFormMD Ω a ω κ τ 0 w_i φ_r φ_i := by
  have hgrad0 : euclidGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext x; simp
  rw [supgFormMD_def, supgFormMD_def, supgFormMD_def,
    galerkinFormMD_def, galerkinFormMD_def, galerkinFormMD_def, hgrad0]
  simp only [Pi.zero_apply, inner_zero_right, mul_zero, l2Inner_zero_left, l2VecInner_zero_left,
    neg_zero, add_zero, zero_add]
  have h0 : (fun (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ)) = 0 := rfl
  simp only [h0, l2Inner_zero_left]; ring

private lemma integral_timeHarmonic_sub {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : MeasurableSet Ω) (ω t : ℝ) (fr fi g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hfr : IntegrableOn fr Ω) (hfi : IntegrableOn fi Ω)
    (hg : ∀ x ∈ Ω, g x = Real.cos (ω * t) * fr x - Real.sin (ω * t) * fi x) :
    ∫ x in Ω, g x = (∫ x in Ω, fr x) * Real.cos (ω * t) - (∫ x in Ω, fi x) * Real.sin (ω * t) := by
  rw [setIntegral_congr_fun hΩ hg, integral_sub (hfr.const_mul _) (hfi.const_mul _),
    integral_const_mul, integral_const_mul]; ring

/-- Time-harmonic decomposition of `temporalSUPGFormLin` into `supgFormMD` modes. -/
theorem temporalSUPGFormLin_timeHarmonic {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : MeasurableSet Ω) (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : ℝ) (κ τ w φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (hφ_r : ∀ x ∈ Ω, DifferentiableAt ℝ φ_r x)
    (hφ_i : ∀ x ∈ Ω, DifferentiableAt ℝ φ_i x)
    (h1r : IntegrableOn (fun x ↦ w x * (ω * φ_i x)) Ω)
    (h1i : IntegrableOn (fun x ↦ w x * (ω * φ_r x)) Ω)
    (h2r : IntegrableOn (fun x ↦ w x * inner ℝ (a x) (euclidGrad φ_r x)) Ω)
    (h2i : IntegrableOn (fun x ↦ w x * inner ℝ (a x) (euclidGrad φ_i x)) Ω)
    (h3r : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w x) (κ x • euclidGrad φ_r x)) Ω)
    (h3i : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w x) (κ x • euclidGrad φ_i x)) Ω)
    (h4r : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w x)) * resRealLin a ω φ_r φ_i x) Ω)
    (h4i : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w x)) * resImagLin a ω φ_r φ_i x) Ω) :
    temporalSUPGFormLin Ω a κ τ w
      (fun y s ↦ φ_r y * Real.cos (ω * s) - φ_i y * Real.sin (ω * s)) t =
      supgFormMD Ω a ω κ τ w 0 φ_r φ_i * Real.cos (ω * t) -
        supgFormMD Ω a ω κ τ 0 w φ_r φ_i * Real.sin (ω * t) := by
  let φHat := fun y s ↦ φ_r y * Real.cos (ω * s) - φ_i y * Real.sin (ω * s)
  have ht1 : l2Inner Ω w (fun x ↦ deriv (fun s ↦ φHat x s) t) =
      (-l2Inner Ω w (fun x ↦ ω * φ_i x)) * Real.cos (ω * t) -
        l2Inner Ω w (fun x ↦ ω * φ_r x) * Real.sin (ω * t) := by
    simp only [l2Inner_def]
    have h := integral_timeHarmonic_sub Ω hΩ ω t (fun x ↦ -(w x * (ω * φ_i x)))
      (fun x ↦ w x * (ω * φ_r x)) (fun x ↦ w x * deriv (fun s ↦ φHat x s) t) h1r.neg h1i
      fun x _ ↦ by dsimp [φHat]; rw [deriv_timeHarmonic_time]; ring
    rw [integral_neg] at h
    simpa using h
  have ht2 : l2Inner Ω w (fun x ↦ inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x)) =
      l2Inner Ω w (fun x ↦ inner ℝ (a x) (euclidGrad φ_r x)) * Real.cos (ω * t) -
        l2Inner Ω w (fun x ↦ inner ℝ (a x) (euclidGrad φ_i x)) * Real.sin (ω * t) := by
    simp only [l2Inner_def]
    exact integral_timeHarmonic_sub Ω hΩ ω t _ _ _ h2r h2i fun x hx ↦ by
      dsimp [φHat]; rw [euclidGrad_timeHarmonic_space ω t (hφ_r x hx) (hφ_i x hx), inner_sub_right,
        real_inner_smul_right, real_inner_smul_right]; ring
  have ht3 : l2VecInner Ω (euclidGrad w) (fun x ↦ κ x • euclidGrad (fun y ↦ φHat y t) x) =
      l2VecInner Ω (euclidGrad w) (fun x ↦ κ x • euclidGrad φ_r x) * Real.cos (ω * t) -
        l2VecInner Ω (euclidGrad w) (fun x ↦ κ x • euclidGrad φ_i x) * Real.sin (ω * t) := by
    simp only [l2VecInner_def]
    exact integral_timeHarmonic_sub Ω hΩ ω t _ _ _ h3r h3i fun x hx ↦ by
      dsimp [φHat]; rw [euclidGrad_timeHarmonic_space ω t (hφ_r x hx) (hφ_i x hx), smul_sub,
        smul_comm (κ x), smul_comm (κ x)]; simp only [inner_sub_right, real_inner_smul_right]
  have ht4 : l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w x))
      (fun x ↦ temporalSUPGResidualLin a φHat x t) =
      l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w x)) (resRealLin a ω φ_r φ_i) *
          Real.cos (ω * t) -
        l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w x)) (resImagLin a ω φ_r φ_i) *
          Real.sin (ω * t) := by
    simp only [l2Inner_def]
    exact integral_timeHarmonic_sub Ω hΩ ω t _ _ _ h4r h4i fun x hx ↦ by
      dsimp [φHat]; rw [temporalSUPGResidualLin_timeHarmonic a ω φ_r φ_i t (hφ_r x hx) (hφ_i x hx)]
      ring
  have hgrad0 : euclidGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext x; simp
  rw [temporalSUPGFormLin_def]
  change l2Inner Ω w (fun x ↦ deriv (fun s ↦ φHat x s) t) +
      l2Inner Ω w (fun x ↦ inner ℝ (a x) (euclidGrad (fun y ↦ φHat y t) x)) +
      l2VecInner Ω (euclidGrad w) (fun x ↦ κ x • euclidGrad (fun y ↦ φHat y t) x) +
      l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w x))
        (fun x ↦ temporalSUPGResidualLin a φHat x t) = _
  rw [ht1, ht2, ht3, ht4, supgFormMD_def, supgFormMD_def, galerkinFormMD_def, galerkinFormMD_def,
    hgrad0]
  simp only [Pi.zero_apply, inner_zero_right, mul_zero, l2Inner_zero_left, l2VecInner_zero_left,
    neg_zero, add_zero, zero_add]
  have h0 : (fun (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ)) = 0 := rfl
  simp only [h0, l2Inner_zero_left]; ring

/-- Evaluating `temporalSUPGFormLin` at `t = 0` with test function `w_r` and subtracting the
quarter-period evaluation at `t = π / (2 ω)` with test function `w_i` recovers `supgFormMD`. -/
theorem temporalSUPGFormLin_zero_sub_quarterPeriod_eq_supgFormMD {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ω : ℝ} (hω : ω ≠ 0) (κ τ w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_r : ∀ x ∈ Ω, DifferentiableAt ℝ φ_r x)
    (hφ_i : ∀ x ∈ Ω, DifferentiableAt ℝ φ_i x)
    (hr1r : IntegrableOn (fun x ↦ w_r x * (ω * φ_i x)) Ω)
    (hr1i : IntegrableOn (fun x ↦ w_r x * (ω * φ_r x)) Ω)
    (hr2r : IntegrableOn (fun x ↦ w_r x * inner ℝ (a x) (euclidGrad φ_r x)) Ω)
    (hr2i : IntegrableOn (fun x ↦ w_r x * inner ℝ (a x) (euclidGrad φ_i x)) Ω)
    (hr3r : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_r x) (κ x • euclidGrad φ_r x)) Ω)
    (hr3i : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_r x) (κ x • euclidGrad φ_i x)) Ω)
    (hr4r : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω φ_r φ_i x) Ω)
    (hr4i : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resImagLin a ω φ_r φ_i x) Ω)
    (hi1r : IntegrableOn (fun x ↦ w_i x * (ω * φ_i x)) Ω)
    (hi1i : IntegrableOn (fun x ↦ w_i x * (ω * φ_r x)) Ω)
    (hi2r : IntegrableOn (fun x ↦ w_i x * inner ℝ (a x) (euclidGrad φ_r x)) Ω)
    (hi2i : IntegrableOn (fun x ↦ w_i x * inner ℝ (a x) (euclidGrad φ_i x)) Ω)
    (hi3r : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_i x) (κ x • euclidGrad φ_r x)) Ω)
    (hi3i : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_i x) (κ x • euclidGrad φ_i x)) Ω)
    (hi4r : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resRealLin a ω φ_r φ_i x) Ω)
    (hi4i : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω φ_r φ_i x) Ω) :
    temporalSUPGFormLin Ω a κ τ w_r
        (fun y s ↦ φ_r y * Real.cos (ω * s) - φ_i y * Real.sin (ω * s)) 0 -
      temporalSUPGFormLin Ω a κ τ w_i
        (fun y s ↦ φ_r y * Real.cos (ω * s) - φ_i y * Real.sin (ω * s)) (Real.pi / (2 * ω)) =
      supgFormMD Ω a ω κ τ w_r w_i φ_r φ_i := by
  have h0 := temporalSUPGFormLin_timeHarmonic Ω hΩ a ω κ τ w_r φ_r φ_i 0 hφ_r hφ_i
    hr1r hr1i hr2r hr2i hr3r hr3i hr4r hr4i
  have hq := temporalSUPGFormLin_timeHarmonic Ω hΩ a ω κ τ w_i φ_r φ_i (Real.pi / (2 * ω))
    hφ_r hφ_i hi1r hi1i hi2r hi2i hi3r hi3i hi4r hi4i
  have hω_ang : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero] at h0
  rw [hω_ang, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_sub] at hq
  rw [h0, hq, sub_neg_eq_add, ← supgFormMD_add_zero_split]

/-- Equivalence between vanishing of the temporal SUPG form for all times `t : ℝ` and test
functions `w ∈ V` and vanishing of the time-spectral `supgFormMD` for all `(w_r, w_i) ∈ V × V`
when `ω ≠ 0`. -/
theorem temporalSUPGFormLin_eq_zero_iff_supgFormMD {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ω : ℝ} (hω : ω ≠ 0) (κ τ φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (hφ_r : ∀ x ∈ Ω, DifferentiableAt ℝ φ_r x)
    (hφ_i : ∀ x ∈ Ω, DifferentiableAt ℝ φ_i x)
    (h_int : ∀ w ∈ V,
      IntegrableOn (fun x ↦ w x * (ω * φ_i x)) Ω ∧
      IntegrableOn (fun x ↦ w x * (ω * φ_r x)) Ω ∧
      IntegrableOn (fun x ↦ w x * inner ℝ (a x) (euclidGrad φ_r x)) Ω ∧
      IntegrableOn (fun x ↦ w x * inner ℝ (a x) (euclidGrad φ_i x)) Ω ∧
      IntegrableOn (fun x ↦ inner ℝ (euclidGrad w x) (κ x • euclidGrad φ_r x)) Ω ∧
      IntegrableOn (fun x ↦ inner ℝ (euclidGrad w x) (κ x • euclidGrad φ_i x)) Ω ∧
      IntegrableOn
        (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w x)) * resRealLin a ω φ_r φ_i x) Ω ∧
      IntegrableOn
        (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w x)) * resImagLin a ω φ_r φ_i x) Ω) :
    (∀ w ∈ V, ∀ t : ℝ, temporalSUPGFormLin Ω a κ τ w
      (fun y s ↦ φ_r y * Real.cos (ω * s) - φ_i y * Real.sin (ω * s)) t = 0) ↔
    (∀ w_r ∈ V, ∀ w_i ∈ V, supgFormMD Ω a ω κ τ w_r w_i φ_r φ_i = 0) := by
  constructor
  · intro htemp w_r hwr w_i hwi
    obtain ⟨hr1r, hr1i, hr2r, hr2i, hr3r, hr3i, hr4r, hr4i⟩ := h_int w_r hwr
    obtain ⟨hi1r, hi1i, hi2r, hi2i, hi3r, hi3i, hi4r, hi4i⟩ := h_int w_i hwi
    rw [← temporalSUPGFormLin_zero_sub_quarterPeriod_eq_supgFormMD Ω hΩ a hω κ τ w_r w_i φ_r φ_i
      hφ_r hφ_i hr1r hr1i hr2r hr2i hr3r hr3i hr4r hr4i hi1r hi1i hi2r hi2i hi3r hi3i hi4r hi4i,
      htemp w_r hwr 0, htemp w_i hwi (Real.pi / (2 * ω)), sub_zero]
  · intro hsupg w hw t
    obtain ⟨h1r, h1i, h2r, h2i, h3r, h3i, h4r, h4i⟩ := h_int w hw
    rw [temporalSUPGFormLin_timeHarmonic Ω hΩ a ω κ τ w φ_r φ_i t hφ_r hφ_i
      h1r h1i h2r h2i h3r h3i h4r h4i, hsupg w hw 0 V.zero_mem, hsupg 0 V.zero_mem w hw]
    ring

end TemporalSUPG

/-! ### 4. Concrete Non-Vacuity Witness -/

section ConcreteWitness

/-- Non-vacuity witness exercising the 3D cylinder BVP reduction (`cylinder3DSol`), ASU sign and
`τ_max` limiter bounds (`omegaHat`, `kappaASUMD`, `omegaHatLim`), and temporal SUPG harmonic
splitting (`temporalSUPGResidualLin`). -/
theorem cylinder3D_and_temporalSUPG_witness :
    let xMid : EuclideanSpace ℝ (Fin 3) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 2 (1 / 2)
    let xIn : EuclideanSpace ℝ (Fin 3) := 0
    let xOut : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let nLat : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let J := Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℝ))
    let G := metricTensor J
    let τ := tauMD (EuclideanSpace.single 0 2) 1 G
    let τ_diff := (Real.sqrt (tauDiffInvSqMD 1 G))⁻¹
    complexStrongResidualMD (fun _ ↦ EuclideanSpace.single 2 1) 1 (fun _ ↦ 1) 0
        (cylinder3DSol 1 1 1 1) xMid = 0 ∧
      cylinder3DSol 1 1 1 1 xIn = 0 ∧
      cylinder3DSol 1 1 1 1 xOut = 1 ∧
      cylinder3DSol 1 1 1 1 xOut ≠ cylinder3DSol 1 1 1 1 xIn ∧
      (1 : ℂ) * ((inner ℝ nLat (euclidGrad (fun y ↦ (cylinder3DSol 1 1 1 1 y).re) xMid) : ℂ) +
        Complex.I *
          (inner ℝ nLat (euclidGrad (fun y ↦ (cylinder3DSol 1 1 1 1 y).im) xMid) : ℂ)) = 0 ∧
      0 < (omegaHat 1 τ).im ∧
      (kappaASUMD G (omegaHat 1 τ)).re < 0 ∧
      |(omegaHatLim 1 τ (tauMax 1 τ_diff)).im| ≤ (Real.pi * τ_diff)⁻¹ ∧
      temporalSUPGResidualLin (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (fun y s ↦ y.ofLp 0 * Real.cos (1 * s) - 0 * Real.sin (1 * s)) 0 0 = 1 := by
  intro xMid xIn xOut nLat J G τ τ_diff
  have hin : cylinder3DSol 1 1 1 1 xIn = 0 := cylinder3DSol_inlet (by simp [xIn])
  have hout : cylinder3DSol 1 1 1 1 xOut = 1 :=
    cylinder3DSol_outlet zero_lt_one zero_lt_one (Or.inl one_ne_zero) (by simp [xOut])
  have hJ1 : J = Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℝ) / 1) := by ext i j; simp [J]
  have hτ_val : τ = (Real.sqrt 160)⁻¹ := by
    dsimp [τ, G]; rw [hJ1, tauMD_oneD]; simp only [PiLp.single_apply, Fin.isValue]; norm_num
  have hτ_pos : 0 < τ := by rw [hτ_val]; positivity
  have hτ_lt : 1 * τ < Real.pi := by
    rw [one_mul, hτ_val]
    have h160 : (1 : ℝ) ≤ Real.sqrt 160 :=
      (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 160))
    linarith [inv_le_one_of_one_le₀ h160, Real.pi_gt_three]
  have hGG_pos : 0 < frobeniusInner G G :=
    frobeniusInner_metricTensor_pos one_pos (by simp [J])
  have h_supg : temporalSUPGResidualLin (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (fun y s ↦ y.ofLp 0 * Real.cos (1 * s) - 0 * Real.sin (1 * s)) 0 0 = 1 := by
    let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
    have hgrad0 : euclidGrad L0 (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_euclidGrad_left, L0.hasFDerivAt.fderiv]; simp [L0, PiLp.inner_apply]
    simpa [L0, resRealLin_def, hgrad0] using temporalSUPGResidualLin_timeHarmonic
      (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1 L0 0 0
      (L0.differentiable 0) (differentiableAt_const (0 : ℝ))
  exact ⟨cylinder3DSol_complexStrongResidualMD zero_lt_one zero_lt_one xMid, hin, hout,
    by rw [hout, hin]; exact one_ne_zero,
    cylinder3DSol_lateral_neumann 1 1 1 1 xMid nLat (by simp [nLat]),
    asuLimiter_omegaHat_im_pos zero_lt_one (by simpa using hτ_pos) hτ_lt,
    asuLimiter_kappaASUMD_re_neg zero_lt_one (by simpa using hτ_pos) hτ_lt hGG_pos,
    asuLimiter_omegaHatLim_im_abs_le zero_lt_one hτ_pos.le
      (inv_pos.mpr (Real.sqrt_pos.mpr (tauDiffInvSqMD_pos one_ne_zero hGG_pos))),
    h_supg⟩

end ConcreteWitness

end Papers.arxiv_2305_12038

end
