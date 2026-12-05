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

public import Papers.arxiv_2305_12038.Consistency1DTruncation
public import Papers.arxiv_2305_12038.MultiDimStabilized

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Second-Order Consistency and Mesh Convergence for 1D Time-Spectral Methods

This module formalizes the second-order consistency analysis in Appendix E and the 1D
mesh-convergence bridge in Section 3.4
of Esmaily and Jia (`arXiv:2305.12038v1`), building on
`Papers.arxiv_2305_12038.Consistency1DTruncation`:

1. 1D stabilization time scale `consistencyTau1D` (–) and
   its diffusive-limit asymptotic `τ / τ_diff → 1` as `h → 0+`;
2. Second-order consistency of Galerkin, SUPG, VMS/GLS, and ASU
   (both unlimited `omegaHat` and angle-limited `omegaHatLim`, proving `tauMax → +∞` as `h → 0+`);
3. Quadratic $L^2$ interpolation convergence (`O(h^4)` squared $L^2$ error, i.e., `O(h^2)` in $L^2$
   norm) of `p1Eval` on `exactSol1D` via `BrambleHilbert`, plus a non-vacuity
   witness (`consistency_witness_unit`).

## Main declarations

* Stabilization parameter `τ` & `O(h^2)` consistency (`E4`, `E5`): `consistencyTau1D`,
  `consistencyTau1D_def`, `consistencyTau1D_eq_tauMD_oneD`, `consistencyTau1D_pos`,
  `consistencyTau1D_le`, `consistencyTau1D_isBigO`, `tendsto_consistencyTau1D_div_tauDiff`,
  `consistency_galerkin_second_order`, `consistency_supg_e4`, `consistency_supg_second_order`,
  `consistency_vms_second_order`, `omegaHat_consistencyTau1D_sub_isBigO`,
  `consistency_asu_second_order`, `tendsto_tauMax_atTop`,
  `eventually_min_consistencyTau1D_tauMax`, `consistency_asu_lim_second_order`.
* Mesh convergence & witness: `consistency_p1Eval_l2_sq_le`,
  `consistency_exactSol1D_p1_l2_sq_le`, `consistency_exactSol1D_p1_l2_convergence`,
  `consistency_witness_unit`.

## Source correspondence (`main.tex`, `arXiv:2305.12038v1`)

* Appendix E –: `consistencyTau1D`,
  `tendsto_consistencyTau1D_div_tauDiff`, `consistency_galerkin_second_order`,
  `consistency_supg_e4`, `consistency_supg_second_order`, `consistency_vms_second_order`,
  `consistency_asu_second_order`, `tendsto_tauMax_atTop`,
  `eventually_min_consistencyTau1D_tauMax`, `consistency_asu_lim_second_order`.
* Section 3.4 : `consistency_p1Eval_l2_sq_le`,
  `consistency_exactSol1D_p1_l2_sq_le`, `consistency_exactSol1D_p1_l2_convergence`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1. Stabilization Time Scale `τ` and Second-Order Consistency (`E4`, `E5`) -/

section SecondOrderConsistency

/-- 1D SUPG/VMS/ASU stabilization parameter
`τ(a, κ, h) = ((2 a / h)^2 + (12 κ / h^2)^2)^(-1/2)` (Eqs. `tau_supg`–`tau_diff`). -/
def consistencyTau1D (a κ h : ℝ) : ℝ :=
  (Real.sqrt ((2 * a / h) ^ 2 + (12 * κ / h ^ 2) ^ 2))⁻¹

/-- Definitional unfolding of `consistencyTau1D`. -/
theorem consistencyTau1D_def (a κ h : ℝ) :
    consistencyTau1D a κ h = (Real.sqrt ((2 * a / h) ^ 2 + (12 * κ / h ^ 2) ^ 2))⁻¹ := by rfl

/-- Reduction of `tauMD` on a 1D uniform element of length `h` (`tauMD_oneD`) to
`consistencyTau1D`. -/
theorem consistencyTau1D_eq_tauMD_oneD (a : EuclideanSpace ℝ (Fin 1)) (κ h : ℝ) :
    consistencyTau1D (a.ofLp 0) κ h =
      tauMD a κ (metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h))) := by
  rw [consistencyTau1D_def, tauMD_oneD]

/-- Positivity of `consistencyTau1D a κ h` when `0 < κ` and `0 < h`. -/
theorem consistencyTau1D_pos (a : ℝ) {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) :
    0 < consistencyTau1D a κ h := by
  rw [consistencyTau1D_def, inv_pos, Real.sqrt_pos]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (by positivity))

/-- Upper bound `consistencyTau1D a κ h ≤ h^2 / (12 κ)` (`τ ≤ τ_diff`) when `0 < κ` and
`0 < h`. -/
theorem consistencyTau1D_le (a : ℝ) {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) :
    consistencyTau1D a κ h ≤ h ^ 2 / (12 * κ) := by
  have hdiff_pos : 0 < 12 * κ / h ^ 2 := by positivity
  have hsqrt : 12 * κ / h ^ 2 ≤ Real.sqrt ((2 * a / h) ^ 2 + (12 * κ / h ^ 2) ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hdiff_pos.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [consistencyTau1D_def, show h ^ 2 / (12 * κ) = (12 * κ / h ^ 2)⁻¹ by field_simp]
  exact inv_anti₀ hdiff_pos hsqrt

/-- Quadratic decay `consistencyTau1D a κ h = O(h^2)` as `h → 0+` when `0 < κ`. -/
theorem consistencyTau1D_isBigO (a : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (fun h : ℝ ↦ consistencyTau1D a κ h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / (12 * κ), ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
  have hpos := consistencyTau1D_pos a hκ hh
  have hle := consistencyTau1D_le a hκ hh
  rw [Real.norm_eq_abs, abs_of_pos hpos, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  linarith [show h ^ 2 / (12 * κ) = 1 / (12 * κ) * h ^ 2 by ring]

/-- Diffusive-limit asymptotic `consistencyTau1D a κ h / (h^2 / (12 κ)) → 1` as `h → 0+` when
`0 < κ` (Appendix E, line 1376). -/
theorem tendsto_consistencyTau1D_div_tauDiff (a : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun h : ℝ ↦ consistencyTau1D a κ h / (h ^ 2 / (12 * κ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have heq : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      consistencyTau1D a κ h / (h ^ 2 / (12 * κ)) =
        (Real.sqrt ((a * h / (6 * κ)) ^ 2 + 1))⁻¹ := by
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
    have hdiff_pos : 0 < 12 * κ / h ^ 2 := by positivity
    have hrad : (2 * a / h) ^ 2 + (12 * κ / h ^ 2) ^ 2 =
        (12 * κ / h ^ 2) ^ 2 * ((a * h / (6 * κ)) ^ 2 + 1) := by
      field_simp [hh.ne', hκ.ne']; ring
    rw [consistencyTau1D_def, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdiff_pos.le,
      show h ^ 2 / (12 * κ) = (12 * κ / h ^ 2)⁻¹ by field_simp]
    field_simp [hdiff_pos.ne']
  have htend : Tendsto (fun h : ℝ ↦ (Real.sqrt ((a * h / (6 * κ)) ^ 2 + 1))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous (fun h : ℝ ↦ (Real.sqrt ((a * h / (6 * κ)) ^ 2 + 1))⁻¹) := by
      fun_prop (disch := intro x; positivity)
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa using hlim
  exact htend.congr' (heq.mono fun _ h ↦ h.symm)

private lemma isBigO_of_sub_isBigO_pow_two {f : ℝ → ℂ} {c : ℂ}
    (hf : (fun h : ℝ ↦ f h - c) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) :
    f =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h0 : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h0 := (continuous_pow 2 : Continuous (fun h : ℝ ↦ h ^ 2)).tendsto 0
    simpa using h0
  have h21 : (fun h : ℝ ↦ h ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isBigO_const_of_tendsto h0 one_ne_zero).mono nhdsWithin_le_nhds
  have hc : (fun _ : ℝ ↦ c) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_const_one (F := ℝ) c _
  simpa using (hf.trans h21).add hc

private lemma consistency_galerkinStencilOp_modified_second_order
    {aHat ωHat κHat : ℝ → ℂ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ 4 φ) (x : ℝ)
    (hω : ωHat =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (ha : aHat =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hκ : κHat =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun h : ℝ ↦ galerkinStencilOp (aHat h) (ωHat h) (κHat h) φ x h -
      (Complex.I * ωHat h * φ x + aHat h * iteratedDeriv 1 φ x -
        κHat h * iteratedDeriv 2 φ x)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨hmass, hconv, hdiff⟩ := stencil_pieces_second_order hφ x
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  have t1 := (hω.const_mul_left Complex.I).mul (hmass.mono hle)
  have t2 := ha.mul (hconv.mono hle)
  have t3 := hκ.mul (hdiff.mono hle)
  have htot := (t1.add t2).sub t3
  refine htot.congr' ?_ (Filter.Eventually.of_forall fun h ↦ by simp)
  filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
  rw [galerkinStencilOp_eq_lincomb (aHat h) (ωHat h) (κHat h) φ x hh.ne']
  ring

private lemma consistency_galerkinStencilOp_of_perturbation
    {aHat ωHat κHat : ℝ → ℂ} (a ω κ : ℂ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 4 φ) (x : ℝ)
    (hω : (fun h : ℝ ↦ ωHat h - ω) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2))
    (ha : (fun h : ℝ ↦ aHat h - a) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2))
    (hκ : (fun h : ℝ ↦ κHat h - κ) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦ galerkinStencilOp (aHat h) (ωHat h) (κHat h) φ x h -
      (Complex.I * ω * φ x + a * iteratedDeriv 1 φ x - κ * iteratedDeriv 2 φ x))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hmod := consistency_galerkinStencilOp_modified_second_order hφ x
    (isBigO_of_sub_isBigO_pow_two hω) (isBigO_of_sub_isBigO_pow_two ha)
    (isBigO_of_sub_isBigO_pow_two hκ)
  have p1 : (fun h : ℝ ↦ (ωHat h - ω) * (Complex.I * φ x))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    simpa only [mul_comm (Complex.I * φ x)] using hω.const_mul_left (Complex.I * φ x)
  have p2 : (fun h : ℝ ↦ (aHat h - a) * iteratedDeriv 1 φ x)
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    simpa only [mul_comm (iteratedDeriv 1 φ x)] using ha.const_mul_left (iteratedDeriv 1 φ x)
  have p3 : (fun h : ℝ ↦ (κHat h - κ) * iteratedDeriv 2 φ x)
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    simpa only [mul_comm (iteratedDeriv 2 φ x)] using hκ.const_mul_left (iteratedDeriv 2 φ x)
  refine ((hmod.add (p1.add p2)).sub p3).congr_left fun h ↦ ?_
  ring

private lemma isBigO_zero_of_sub_self (c : ℂ) (l : Filter ℝ) :
    (fun _ : ℝ ↦ c - c) =O[l] (fun h : ℝ ↦ h ^ 2) := by
  simp only [sub_self]
  exact Asymptotics.isBigO_zero _ _

/-- Second-order consistency of the baseline Galerkin method (`E3`, `E5`). -/
theorem consistency_galerkin_second_order (a ω κ : ℂ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 4 φ)
    (x : ℝ) :
    (fun h : ℝ ↦ galerkinStencilOp a ω κ φ x h -
      (Complex.I * ω * φ x + a * iteratedDeriv 1 φ x - κ * iteratedDeriv 2 φ x))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
  consistency_galerkinStencilOp_of_perturbation a ω κ hφ x
    (isBigO_zero_of_sub_self ω _) (isBigO_zero_of_sub_self a _) (isBigO_zero_of_sub_self κ _)

/-- SUPG modified-equation consistency (`E4`): `galerkinStencilOp` with SUPG effective velocity
`(1 - i ω τ) a` and diffusivity `κ + a^2 τ` matches `i ω φ + (1 - i ω τ) a φ' - (κ + a^2 τ) φ''`
up to `O(h^2)` as `h → 0+`. -/
theorem consistency_supg_e4 (a ω : ℝ) {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 4 φ)
    (x : ℝ) :
    (fun h : ℝ ↦
      let τ : ℝ := consistencyTau1D a κ h
      let aHat : ℂ := (1 - Complex.I * (ω : ℂ) * (τ : ℂ)) * (a : ℂ)
      let κHat : ℂ := (κ : ℂ) + (a : ℂ) ^ 2 * (τ : ℂ)
      galerkinStencilOp aHat (ω : ℂ) κHat φ x h -
        (Complex.I * (ω : ℂ) * φ x + aHat * iteratedDeriv 1 φ x -
          κHat * iteratedDeriv 2 φ x))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hτ : (fun h : ℝ ↦ ((consistencyTau1D a κ h : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    simpa [Complex.norm_real] using consistencyTau1D_isBigO a hκ
  have hω : (fun _ : ℝ ↦ (ω : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_const_one (F := ℝ) (ω : ℂ) _
  have ha : (fun h : ℝ ↦ (1 - Complex.I * (ω : ℂ) * (consistencyTau1D a κ h : ℂ)) * (a : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine isBigO_of_sub_isBigO_pow_two (c := (a : ℂ)) ?_
    refine (hτ.const_mul_left (-Complex.I * (ω : ℂ) * (a : ℂ))).congr_left fun h ↦ ?_
    ring
  have hκ_b : (fun h : ℝ ↦ (κ : ℂ) + (a : ℂ) ^ 2 * (consistencyTau1D a κ h : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine isBigO_of_sub_isBigO_pow_two (c := (κ : ℂ)) ?_
    refine (hτ.const_mul_left ((a : ℂ) ^ 2)).congr_left fun h ↦ ?_
    ring
  exact consistency_galerkinStencilOp_modified_second_order hφ x hω ha hκ_b

/-- Second-order consistency of the SUPG method (`E5`). -/
theorem consistency_supg_second_order (a ω : ℝ) {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 4 φ) (x : ℝ) :
    (fun h : ℝ ↦
      let τ : ℝ := consistencyTau1D a κ h
      galerkinStencilOp ((1 - Complex.I * (ω : ℂ) * (τ : ℂ)) * (a : ℂ)) (ω : ℂ)
        ((κ : ℂ) + (a : ℂ) ^ 2 * (τ : ℂ)) φ x h -
        (Complex.I * (ω : ℂ) * φ x + (a : ℂ) * iteratedDeriv 1 φ x -
          (κ : ℂ) * iteratedDeriv 2 φ x))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hτ : (fun h : ℝ ↦ ((consistencyTau1D a κ h : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    simpa [Complex.norm_real] using consistencyTau1D_isBigO a hκ
  refine consistency_galerkinStencilOp_of_perturbation (a : ℂ) (ω : ℂ) (κ : ℂ) hφ x
    (isBigO_zero_of_sub_self (ω : ℂ) _)
    ((hτ.const_mul_left (-Complex.I * (ω : ℂ) * (a : ℂ))).congr_left fun h ↦ by ring)
    ((hτ.const_mul_left ((a : ℂ) ^ 2)).congr_left fun h ↦ by ring)

/-- Second-order consistency of the VMS/GLS method (`E5`). -/
theorem consistency_vms_second_order (a ω : ℝ) {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 4 φ) (x : ℝ) :
    (fun h : ℝ ↦
      let τ : ℝ := consistencyTau1D a κ h
      galerkinStencilOp ((1 - 2 * Complex.I * (ω : ℂ) * (τ : ℂ)) * (a : ℂ))
        ((1 - Complex.I * (ω : ℂ) * (τ : ℂ)) * (ω : ℂ))
        ((κ : ℂ) + (a : ℂ) ^ 2 * (τ : ℂ)) φ x h -
        (Complex.I * (ω : ℂ) * φ x + (a : ℂ) * iteratedDeriv 1 φ x -
          (κ : ℂ) * iteratedDeriv 2 φ x))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hτ : (fun h : ℝ ↦ ((consistencyTau1D a κ h : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    simpa [Complex.norm_real] using consistencyTau1D_isBigO a hκ
  refine consistency_galerkinStencilOp_of_perturbation (a : ℂ) (ω : ℂ) (κ : ℂ) hφ x
    ((hτ.const_mul_left (-Complex.I * (ω : ℂ) ^ 2)).congr_left fun h ↦ by ring)
    ((hτ.const_mul_left (-2 * Complex.I * (ω : ℂ) * (a : ℂ))).congr_left fun h ↦ by ring)
    ((hτ.const_mul_left ((a : ℂ) ^ 2)).congr_left fun h ↦ by ring)

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
    have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
      rw [Complex.sub_re, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
      rw [Complex.sub_im, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im, Complex.one_im,
        sub_zero]
    have hnormSq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
        (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
    have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (θ / 2)
        have hcs2 : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq (θ / 2)]
        rw [show 2 * (θ / 2) = θ by ring, hcs2] at h2
        linarith
      linarith [show (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 - 2 * Real.cos θ by linarith]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := by
      simpa using Real.abs_sin_sub_sin_le (θ / 2) 0
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le hsin) (le_of_abs_le hsin)
    rw [hnormSq, htrig]
    linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg θ), sq_abs]
  exact hsq

/-- Quadratic error `omegaHat ω (consistencyTau1D a κ h) - ω = O(h^2)` as `h → 0+`. -/
theorem omegaHat_consistencyTau1D_sub_isBigO (a ω : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (fun h : ℝ ↦ omegaHat ω (consistencyTau1D a κ h) - (ω : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hτ := consistencyTau1D_isBigO a hκ
  rw [Asymptotics.isBigO_iff] at hτ ⊢
  obtain ⟨C, hC⟩ := hτ
  refine ⟨ω ^ 2 * C, ?_⟩
  filter_upwards [hC] with h hh
  have hbound : ‖omegaHat ω (consistencyTau1D a κ h) - (ω : ℂ)‖ ≤
      ω ^ 2 * ‖consistencyTau1D a κ h‖ := by
    rw [omegaHat_def, show (ω : ℂ) *
          Complex.exp (Complex.I * ((ω * consistencyTau1D a κ h : ℝ) : ℂ)) - (ω : ℂ) =
        (ω : ℂ) * (Complex.exp (Complex.I * ((ω * consistencyTau1D a κ h : ℝ) : ℂ)) - 1)
      by ring, norm_mul, Complex.norm_real]
    calc
      ‖ω‖ * ‖Complex.exp (Complex.I * ((ω * consistencyTau1D a κ h : ℝ) : ℂ)) - 1‖
        ≤ ‖ω‖ * |ω * consistencyTau1D a κ h| :=
          mul_le_mul_of_nonneg_left (norm_cexp_I_mul_sub_one_le _) (norm_nonneg _)
      _ = ω ^ 2 * ‖consistencyTau1D a κ h‖ := by
          rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc, ← sq, sq_abs]
  exact hbound.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg ω))

/-- Second-order consistency of the unlimited ASU method (`E5`, `omegah`, `kasu`). -/
theorem consistency_asu_second_order (a ω : ℝ) {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 4 φ) (x : ℝ) :
    (fun h : ℝ ↦
      let τ : ℝ := consistencyTau1D a κ h
      let ωHat : ℂ := omegaHat ω τ
      galerkinStencilOp (a : ℂ) ωHat
        ((κ : ℂ) + (a : ℂ) ^ 2 * (τ : ℂ) +
          2 * Complex.I * ωHat * ((h ^ 2 / (12 * κ) : ℝ) : ℂ) * (κ : ℂ))
        φ x h -
        (Complex.I * (ω : ℂ) * φ x + (a : ℂ) * iteratedDeriv 1 φ x -
          (κ : ℂ) * iteratedDeriv 2 φ x))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hτ : (fun h : ℝ ↦ ((consistencyTau1D a κ h : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    simpa [Complex.norm_real] using consistencyTau1D_isBigO a hκ
  have hω_sub := omegaHat_consistencyTau1D_sub_isBigO a ω hκ
  have hω_bdd := isBigO_of_sub_isBigO_pow_two hω_sub
  have hh2 : (fun h : ℝ ↦ ((h ^ 2 / (12 * κ) : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|1 / (12 * κ)|, Filter.Eventually.of_forall fun h ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, show h ^ 2 / (12 * κ) =
      (1 / (12 * κ)) * h ^ 2 by ring, abs_mul]
  have hκ_asu : (fun h : ℝ ↦
      2 * Complex.I * omegaHat ω (consistencyTau1D a κ h) *
        ((h ^ 2 / (12 * κ) : ℝ) : ℂ) * (κ : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    have hmul := ((hω_bdd.const_mul_left (2 * Complex.I)).mul hh2).const_mul_left (κ : ℂ)
    refine hmul.congr' (Filter.Eventually.of_forall fun h ↦ by ring)
      (Filter.Eventually.of_forall fun h ↦ by simp)
  have hκ_sub : (fun h : ℝ ↦
      ((κ : ℂ) + (a : ℂ) ^ 2 * (consistencyTau1D a κ h : ℂ) +
        2 * Complex.I * omegaHat ω (consistencyTau1D a κ h) *
          ((h ^ 2 / (12 * κ) : ℝ) : ℂ) * (κ : ℂ)) - (κ : ℂ))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    refine ((hτ.const_mul_left ((a : ℂ) ^ 2)).add hκ_asu).congr_left fun h ↦ ?_
    ring
  exact consistency_galerkinStencilOp_of_perturbation (a : ℂ) (ω : ℂ) (κ : ℂ) hφ x hω_sub
    (isBigO_zero_of_sub_self (a : ℂ) _) hκ_sub

/-- When `ω ≠ 0` and `0 < κ`, the angle-limiter ceiling `tauMax ω (h^2 / (12 κ))` tends to `+∞`
as `h → 0+`. -/
theorem tendsto_tauMax_atTop {ω κ : ℝ} (hω : ω ≠ 0) (hκ : 0 < κ) :
    Tendsto (fun h : ℝ ↦ tauMax ω (h ^ 2 / (12 * κ))) (𝓝[>] (0 : ℝ)) atTop := by
  have hden0 : Tendsto (fun h : ℝ ↦ Real.pi * ω ^ 2 * (h ^ 2 / (12 * κ)))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun h : ℝ ↦ Real.pi * ω ^ 2 * (h ^ 2 / (12 * κ))) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
      exact mul_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hω)) (by positivity)
  simp_rw [tauMax_def]
  exact tendsto_inv_nhdsGT_zero.comp hden0

/-- When `ω ≠ 0` and `0 < κ`, the angle limiter is eventually inactive as `h → 0+`:
`min (consistencyTau1D a κ h) (tauMax ω (h^2 / (12 κ))) = consistencyTau1D a κ h`. -/
theorem eventually_min_consistencyTau1D_tauMax (a : ℝ) {ω κ : ℝ} (hω : ω ≠ 0) (hκ : 0 < κ) :
    ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      min (consistencyTau1D a κ h) (tauMax ω (h ^ 2 / (12 * κ))) = consistencyTau1D a κ h := by
  have htau_tend : Tendsto (fun h : ℝ ↦ consistencyTau1D a κ h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (consistencyTau1D_isBigO a hκ).trans_tendsto (by
      have hcont : Continuous (fun h : ℝ ↦ h ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hlt1 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), consistencyTau1D a κ h ≤ 1 :=
    htau_tend (Iic_mem_nhds zero_lt_one)
  have hgt1 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ tauMax ω (h ^ 2 / (12 * κ)) :=
    (tendsto_tauMax_atTop hω hκ) (Filter.mem_atTop 1)
  filter_upwards [hlt1, hgt1] with h h1 h2
  exact min_eq_left (h1.trans h2)

/-- Second-order consistency of the angle-limited ASU method (`E5`, `omegah-lim`, `tau_max`). -/
theorem consistency_asu_lim_second_order (a ω : ℝ) {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 4 φ) (x : ℝ) :
    (fun h : ℝ ↦
      let τ : ℝ := consistencyTau1D a κ h
      let τMax : ℝ := tauMax ω (h ^ 2 / (12 * κ))
      let ωHat : ℂ := omegaHatLim ω τ τMax
      galerkinStencilOp (a : ℂ) ωHat
        ((κ : ℂ) + (a : ℂ) ^ 2 * (τ : ℂ) +
          2 * Complex.I * ωHat * ((h ^ 2 / (12 * κ) : ℝ) : ℂ) * (κ : ℂ))
        φ x h -
        (Complex.I * (ω : ℂ) * φ x + (a : ℂ) * iteratedDeriv 1 φ x -
          (κ : ℂ) * iteratedDeriv 2 φ x))
      =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  by_cases hω : ω = 0
  · subst hω
    have hzero : ∀ h : ℝ, omegaHatLim 0 (consistencyTau1D a κ h)
        (tauMax 0 (h ^ 2 / (12 * κ))) = 0 := fun h ↦ by
      rw [omegaHatLim_def]
      simp
    simpa only [hzero, Complex.ofReal_zero] using
      (by
        have hτ : (fun h : ℝ ↦ ((consistencyTau1D a κ h : ℝ) : ℂ))
            =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
          simpa [Complex.norm_real] using consistencyTau1D_isBigO a hκ
        exact consistency_galerkinStencilOp_of_perturbation (a : ℂ) 0 (κ : ℂ) hφ x
          (isBigO_zero_of_sub_self 0 _) (isBigO_zero_of_sub_self (a : ℂ) _)
          ((hτ.const_mul_left ((a : ℂ) ^ 2)).congr_left fun h ↦ by ring))
  · have hev := eventually_min_consistencyTau1D_tauMax a hω hκ
    refine (consistency_asu_second_order a ω hκ hφ x).congr' ?_
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hev] with h hh
    dsimp only
    rw [omegaHatLim_eq_omegaHat, hh]

end SecondOrderConsistency

/-! ### 2. Mesh Convergence and Quadratic `P_1` `L^2` Bound (`sec:msh`) -/

section MeshConvergence

private lemma deriv_deriv_clm_comp (Λ : ℂ →L[ℝ] ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    deriv (deriv (fun y ↦ Λ (φ y))) x = Λ (deriv (deriv φ) x) := by
  have hd1 : deriv (fun y ↦ Λ (φ y)) = fun y ↦ Λ (deriv φ y) := funext fun y ↦
    (Λ.hasFDerivAt.comp_hasDerivAt y
      ((hφ.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt).deriv
  rw [hd1]
  exact (Λ.hasFDerivAt.comp_hasDerivAt x (hφ.deriv'.differentiable one_ne_zero x).hasDerivAt).deriv

private lemma clm_p1Eval_nodal_eq_endpointLinearInterp (Λ : ℂ →L[ℝ] ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (φ : ℝ → ℂ) {k : ℕ} (hk : k < N) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    Λ (p1Eval L N (fun i ↦ φ (Real.uniformMeshNode 0 L N i.1)) x) =
      Real.endpointLinearInterp (Real.uniformMeshNode 0 L N k)
        (Real.uniformMeshNode 0 L N (k + 1)) (fun y ↦ Λ (φ y)) x := by
  rw [p1Eval_eq_on_cell hL hN _ hk hx, Real.endpointLinearInterp_def]
  have hstep : Real.uniformMeshNode 0 L N (k + 1) - Real.uniformMeshNode 0 L N k = L / N := by
    rw [Real.uniformMeshNode_succ_sub, uniformMeshStep_zero_left]
  have hh_ne : L / (N : ℝ) ≠ 0 := (div_pos hL (Nat.cast_pos.mpr (by omega))).ne'
  rw [map_add, mul_comm _ ((_ : ℝ) : ℂ), mul_comm _ ((_ : ℝ) : ℂ),
    ← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hstep,
    show Real.uniformMeshNode 0 L N (k + 1) = Real.uniformMeshNode 0 L N k + L / N by linarith]
  field_simp [hh_ne]
  ring

/-- Quadratic `L^2` `P_1` nodal interpolation error bound for any `C^2` complex-valued function `φ`:
`∫₀^L ‖p1Eval L N U_φ x - φ x‖^2 dx ≤ (L / N)^4 * ∫₀^L ‖φ''(x)‖^2 dx`, derived from
`Real.intervalIntegral_sub_endpointLinearInterp_sq_le` in
`PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert`. -/
theorem consistency_p1Eval_l2_sq_le {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..L,
        ‖p1Eval L N (fun i ↦ φ (Real.uniformMeshNode 0 L N i.1)) x - φ x‖ ^ 2 ≤
      (L / N) ^ 4 * ∫ x in (0 : ℝ)..L, ‖deriv (deriv φ) x‖ ^ 2 := by
  let U : Fin (N + 1) → ℂ := fun i ↦ φ (Real.uniformMeshNode 0 L N i.1)
  let φ_r : ℝ → ℝ := fun x ↦ (φ x).re
  let φ_i : ℝ → ℝ := fun x ↦ (φ x).im
  have hφ_r : ContDiff ℝ 2 φ_r := Complex.reCLM.contDiff.comp hφ
  have hφ_i : ContDiff ℝ 2 φ_i := Complex.imCLM.contDiff.comp hφ
  have herr_cont : Continuous (fun x ↦ ‖p1Eval L N U x - φ x‖ ^ 2) :=
    ((continuous_p1Eval L N U).sub hφ.continuous).norm.pow 2
  have hd2_cont : Continuous (fun x ↦ ‖deriv (deriv φ) x‖ ^ 2) :=
    hφ.deriv'.continuous_deriv_one.norm.pow 2
  rw [sum_intervalIntegral_uniformMesh_cells hN
      (fun k _ ↦ herr_cont.intervalIntegrable _ _),
    sum_intervalIntegral_uniformMesh_cells hN
      (fun k _ ↦ hd2_cont.intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  set a_k := Real.uniformMeshNode 0 L N k
  set b_k := Real.uniformMeshNode 0 L N (k + 1)
  have hlt : a_k < b_k := Real.uniformMeshNode_strictMono hL hN (Nat.lt_succ_self k)
  have hstep : b_k - a_k = L / N := by
    rw [Real.uniformMeshNode_succ_sub, uniformMeshStep_zero_left]
  have hcongr : ∫ x in a_k..b_k, ‖p1Eval L N U x - φ x‖ ^ 2 =
      ∫ x in a_k..b_k,
        ((φ_r x - Real.endpointLinearInterp a_k b_k φ_r x) ^ 2 +
          (φ_i x - Real.endpointLinearInterp a_k b_k φ_i x) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hlt.le] at hx
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      ← Complex.reCLM_apply, ← Complex.imCLM_apply,
      clm_p1Eval_nodal_eq_endpointLinearInterp Complex.reCLM hL hN φ hk hx,
      clm_p1Eval_nodal_eq_endpointLinearInterp Complex.imCLM hL hN φ hk hx]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, sq]
    ring
  have hr_int : IntervalIntegrable
      (fun x ↦ (φ_r x - Real.endpointLinearInterp a_k b_k φ_r x) ^ 2) volume a_k b_k :=
    ((hφ_r.continuous.sub
      (Real.continuous_endpointLinearInterp a_k b_k φ_r)).pow 2).intervalIntegrable _ _
  have hi_int : IntervalIntegrable
      (fun x ↦ (φ_i x - Real.endpointLinearInterp a_k b_k φ_i x) ^ 2) volume a_k b_k :=
    ((hφ_i.continuous.sub
      (Real.continuous_endpointLinearInterp a_k b_k φ_i)).pow 2).intervalIntegrable _ _
  have hr_le := Real.intervalIntegral_sub_endpointLinearInterp_sq_le hlt hφ_r
  have hi_le := Real.intervalIntegral_sub_endpointLinearInterp_sq_le hlt hφ_i
  have hdr_int : IntervalIntegrable (fun x ↦ (deriv (deriv φ_r) x) ^ 2) volume a_k b_k :=
    (hφ_r.deriv'.continuous_deriv_one.pow 2).intervalIntegrable _ _
  have hdi_int : IntervalIntegrable (fun x ↦ (deriv (deriv φ_i) x) ^ 2) volume a_k b_k :=
    (hφ_i.deriv'.continuous_deriv_one.pow 2).intervalIntegrable _ _
  have hd2_eq : (∫ x in a_k..b_k, (deriv (deriv φ_r) x) ^ 2) +
      (∫ x in a_k..b_k, (deriv (deriv φ_i) x) ^ 2) =
      ∫ x in a_k..b_k, ‖deriv (deriv φ) x‖ ^ 2 := by
    rw [← intervalIntegral.integral_add hdr_int hdi_int]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hr_d := deriv_deriv_clm_comp Complex.reCLM hφ x
    have hi_d := deriv_deriv_clm_comp Complex.imCLM hφ x
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr_d hi_d
    rw [show deriv (deriv φ_r) x = (deriv (deriv φ) x).re from hr_d,
      show deriv (deriv φ_i) x = (deriv (deriv φ) x).im from hi_d,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hcongr, intervalIntegral.integral_add hr_int hi_int]
  calc
    (∫ x in a_k..b_k, (φ_r x - Real.endpointLinearInterp a_k b_k φ_r x) ^ 2) +
        (∫ x in a_k..b_k, (φ_i x - Real.endpointLinearInterp a_k b_k φ_i x) ^ 2)
      ≤ (b_k - a_k) ^ 4 * (∫ x in a_k..b_k, (deriv (deriv φ_r) x) ^ 2) +
          (b_k - a_k) ^ 4 * (∫ x in a_k..b_k, (deriv (deriv φ_i) x) ^ 2) := add_le_add hr_le hi_le
    _ = (L / N) ^ 4 * ((∫ x in a_k..b_k, (deriv (deriv φ_r) x) ^ 2) +
          (∫ x in a_k..b_k, (deriv (deriv φ_i) x) ^ 2)) := by rw [hstep]; ring
    _ = (L / N) ^ 4 * ∫ x in a_k..b_k, ‖deriv (deriv φ) x‖ ^ 2 := by rw [hd2_eq]

/-- Quantitative `O(h^4)` squared `L^2` nodal interpolation error bound for `exactSol1D` in terms
of the PDE right-hand side `(i ω φ + a φ') / κ`. -/
theorem consistency_exactSol1D_p1_l2_sq_le (a ω : ℝ) {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..L,
        ‖p1Eval L N (fun i ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N i.1)) x -
          exactSol1D a ω L κ x‖ ^ 2 ≤
      (L / N) ^ 4 * ∫ x in (0 : ℝ)..L,
        ‖(Complex.I * (ω : ℂ) * exactSol1D a ω L κ x +
            (a : ℂ) * deriv (exactSol1D a ω L κ) x) / (κ : ℂ)‖ ^ 2 := by
  have hle := consistency_p1Eval_l2_sq_le (contDiff_exactSol1D a ω L κ (n := 2)) hL hN
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have heq : ∫ x in (0 : ℝ)..L, ‖deriv (deriv (exactSol1D a ω L κ)) x‖ ^ 2 =
      ∫ x in (0 : ℝ)..L,
        ‖(Complex.I * (ω : ℂ) * exactSol1D a ω L κ x +
            (a : ℂ) * deriv (exactSol1D a ω L κ) x) / (κ : ℂ)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hode := exactSol1D_ode (a := a) (ω := ω) hL hκ x
    rw [show deriv (deriv (exactSol1D a ω L κ)) x =
        (Complex.I * (ω : ℂ) * exactSol1D a ω L κ x +
          (a : ℂ) * deriv (exactSol1D a ω L κ) x) / (κ : ℂ) from
      (eq_div_iff hκc).mpr (by linear_combination -hode)]
  rwa [heq] at hle

/-- Mesh-independent constant form of quadratic `L^2` convergence (`O(h^2)` in `L^2` norm,
): there exists `C ≥ 0` independent of `N` such that for all `N ≥ 1`,
`∫₀^L ‖p1Eval L N U_exact x - exactSol1D a ω L κ x‖^2 dx ≤ C * (L / N)^4`. -/
theorem consistency_exactSol1D_p1_l2_convergence (a ω : ℝ) {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 1 ≤ N →
      ∫ x in (0 : ℝ)..L,
          ‖p1Eval L N (fun i ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N i.1)) x -
            exactSol1D a ω L κ x‖ ^ 2 ≤
        C * (L / N) ^ 4 := by
  refine ⟨∫ x in (0 : ℝ)..L,
      ‖(Complex.I * (ω : ℂ) * exactSol1D a ω L κ x +
          (a : ℂ) * deriv (exactSol1D a ω L κ) x) / (κ : ℂ)‖ ^ 2, ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  · intro N hN
    rw [mul_comm]
    exact consistency_exactSol1D_p1_l2_sq_le a ω hL hκ hN

end MeshConvergence

/-! ### 3. Joint Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness at `a = 1`, `ω = 1`, `L = 1`, `κ = 1`: all four methods
(Galerkin, SUPG, VMS/GLS, and ASU with/without angle limiter) satisfy `O(h^2)` stencil consistency
on `exactSol1D 1 1 1 1`, `consistencyTau1D 1 1 h / (h^2 / 12) → 1`, the angle limiter becomes
inactive as `h → 0+`, and the `P_1` nodal interpolant achieves `O(h^4)` squared `L^2` error. -/
theorem consistency_witness_unit :
    let φ : ℝ → ℂ := exactSol1D 1 1 1 1
    Tendsto (fun h : ℝ ↦ consistencyTau1D 1 1 h / (h ^ 2 / (12 * 1))) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
        min (consistencyTau1D 1 1 h) (tauMax 1 (h ^ 2 / (12 * 1))) = consistencyTau1D 1 1 h) ∧
      (∀ x : ℝ,
        ((fun h : ℝ ↦ galerkinStencilOp 1 1 1 φ x h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) ∧
        ((fun h : ℝ ↦
            let τ : ℝ := consistencyTau1D 1 1 h
            galerkinStencilOp (1 - Complex.I * (τ : ℂ)) 1 (1 + (τ : ℂ)) φ x h)
          =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) ∧
        ((fun h : ℝ ↦
            let τ : ℝ := consistencyTau1D 1 1 h
            galerkinStencilOp (1 - 2 * Complex.I * (τ : ℂ)) (1 - Complex.I * (τ : ℂ))
              (1 + (τ : ℂ)) φ x h)
          =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) ∧
        ((fun h : ℝ ↦
            let τ : ℝ := consistencyTau1D 1 1 h
            let ωHat : ℂ := omegaHatLim 1 τ (tauMax 1 (h ^ 2 / (12 * 1)))
            galerkinStencilOp 1 ωHat
              (1 + (τ : ℂ) + 2 * Complex.I * ωHat * ((h ^ 2 / 12 : ℝ) : ℂ)) φ x h)
          =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2))) ∧
      (∃ C ≥ 0, ∀ {N : ℕ}, 1 ≤ N →
        ∫ x in (0 : ℝ)..1,
            ‖p1Eval 1 N (fun i ↦ φ (Real.uniformMeshNode 0 1 N i.1)) x - φ x‖ ^ 2 ≤
          C * (1 / (N : ℝ)) ^ 4) := by
  let φ : ℝ → ℂ := exactSol1D 1 1 1 1
  have hτ_lim := tendsto_consistencyTau1D_div_tauDiff (1 : ℝ) one_pos
  have hev := eventually_min_consistencyTau1D_tauMax (1 : ℝ) one_ne_zero one_pos
  have hL2 := consistency_exactSol1D_p1_l2_convergence (1 : ℝ) 1 one_pos one_pos
  refine ⟨hτ_lim, hev, fun x ↦ ?_, hL2⟩
  have hode : Complex.I * φ x + deriv φ x - deriv (deriv φ) x = 0 := by
    have h := exactSol1D_ode (a := 1) (ω := 1) one_pos one_pos x
    simp only [Complex.ofReal_one, one_mul, mul_one] at h
    exact sub_eq_zero.mpr h
  have hG := consistency_galerkin_second_order (1 : ℂ) 1 1
    (contDiff_exactSol1D 1 1 1 1 (n := 4)) x
  have hS := consistency_supg_second_order (1 : ℝ) 1 one_pos
    (contDiff_exactSol1D 1 1 1 1 (n := 4)) x
  have hV := consistency_vms_second_order (1 : ℝ) 1 one_pos
    (contDiff_exactSol1D 1 1 1 1 (n := 4)) x
  have hA := consistency_asu_lim_second_order (1 : ℝ) 1 one_pos
    (contDiff_exactSol1D 1 1 1 1 (n := 4)) x
  have hd2 : iteratedDeriv 2 (exactSol1D 1 1 1 1) x = deriv (deriv (exactSol1D 1 1 1 1)) x := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
  simp only [Complex.ofReal_one, mul_one, one_mul, one_pow, iteratedDeriv_one] at hG hS hV hA
  rw [hd2, show Complex.I * exactSol1D 1 1 1 1 x + deriv (exactSol1D 1 1 1 1) x -
      deriv (deriv (exactSol1D 1 1 1 1)) x = 0 from hode] at hG hS hV hA
  simp only [sub_zero] at hG hS hV hA
  exact ⟨hG, hS, hV, by simpa only [mul_one] using hA⟩

end Witness

end Papers.arxiv_2305_12038

end
