module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Dami Lee, Wonjoo Lee,
   Seong-Deog Yang, "Spinor representation in isotropic 3-space via Laguerre geometry",
   arXiv:2303.13677, https://arxiv.org/abs/2303.13677, DOI:
   https://doi.org/10.1007/s00025-023-02031-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.SurfaceTheory
public import Papers.arxiv_2303_13677.WirtingerCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Gauss–Weingarten, Gauss–Codazzi Equations, and Vertical Laplacian

This module formalizes the structure equations of conformal spacelike surfaces in isotropic
3-space (`spinorI3.tex`, Section 3.1):

- `gaussWeingarten`: `x_{zz} = 2 σ_z x_z + Q p`, `x_{z z̄} = (1/2 e^{2σ} H) p`, and
  `g_z = -H x_z - 2 e^{-2σ} Q x_{z̄}`.
- `gauss_and_codazzi`: `σ_{z z̄} = 0` and `H_z = 2 e^{-2σ} Q_{z̄}` for `C^3` immersions.
- `vertical_laplacian_eq_meanCurv`: `l_{z z̄} = (1/2) e^{2σ} H` for `l = x₀`.
- `exists_orientedConformalImmersion_witness`: non-vacuity witness on the flat horizontal plane.
-/

namespace Papers.arxiv_2303_13677

public section

open Complex PseudoEuclidean TauCeti

/-! ### 1. Gauss–Weingarten Equations (`eqn:GW`) -/

section StructureEquations

private lemma gaussWeingarten_orth_basis {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U)
    (u : Fin 4 → ℂ) (hu03 : u 0 = u 3)
    (huxz : complexMinkowskiInner u (xZ x z) = 0)
    (huxzb : complexMinkowskiInner u (xZBar x z) = 0) :
    u 1 = 0 ∧ u 2 = 0 := by
  obtain ⟨hU, hx2, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hx_diff := (hx2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hd := (isSpacelikeImmersionI_iff_det_ne_zero.mp
    (isSpacelikeImmersionI_of_isConformal hx)).2.2.2 z hz
  have h1 : complexMinkowskiInner u (fun i ↦ (fderiv ℝ x z 1 i : ℂ)) = 0 := by
    have hid : (fun i ↦ (fderiv ℝ x z 1 i : ℂ)) = xZ x z + xZBar x z := by
      ext i; exact fderiv_one_eq_xZ_add_xZBar x hx_diff i
    rw [hid, complexMinkowskiInner_add_right, huxz, huxzb, add_zero]
  have hI : complexMinkowskiInner u (fun i ↦ (fderiv ℝ x z Complex.I i : ℂ)) = 0 := by
    have hid : (fun i ↦ (fderiv ℝ x z Complex.I i : ℂ)) = I • (xZ x z - xZBar x z) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact fderiv_I_eq_I_mul_xZ_sub_xZBar x hx_diff i
    rw [hid, complexMinkowskiInner_smul_right,
      show xZ x z - xZBar x z = xZ x z + (-1 : ℂ) • xZBar x z from by ext i; simp; ring,
      complexMinkowskiInner_add_right, complexMinkowskiInner_smul_right, huxz, huxzb,
      mul_zero, add_zero, mul_zero]
  have h10 := (mem_isotropicSpaceSubmodule_iff_coord _).mp
    (fderiv_mem_isotropicSpace_of_isConformal hx hz 1)
  have hI0 := (mem_isotropicSpaceSubmodule_iff_coord _).mp
    (fderiv_mem_isotropicSpace_of_isConformal hx hz Complex.I)
  rw [complexMinkowskiInner_def] at h1 hI
  have ha : (fderiv ℝ x z 1 1 : ℂ) * u 1 + (fderiv ℝ x z 1 2 : ℂ) * u 2 = 0 := by
    have h10C : (fderiv ℝ x z 1 0 : ℂ) = fderiv ℝ x z 1 3 := by exact_mod_cast h10
    linear_combination h1 + u 0 * h10C + (fderiv ℝ x z 1 3 : ℂ) * hu03
  have hb : (fderiv ℝ x z Complex.I 1 : ℂ) * u 1 +
      (fderiv ℝ x z Complex.I 2 : ℂ) * u 2 = 0 := by
    have hI0C : (fderiv ℝ x z Complex.I 0 : ℂ) = fderiv ℝ x z Complex.I 3 := by exact_mod_cast hI0
    linear_combination hI + u 0 * hI0C + (fderiv ℝ x z Complex.I 3 : ℂ) * hu03
  have hdetC : (fderiv ℝ x z 1 1 : ℂ) * fderiv ℝ x z Complex.I 2 -
      (fderiv ℝ x z Complex.I 1 : ℂ) * fderiv ℝ x z 1 2 ≠ 0 := by exact_mod_cast hd
  have hu1 : ((fderiv ℝ x z 1 1 : ℂ) * fderiv ℝ x z Complex.I 2 -
      (fderiv ℝ x z Complex.I 1 : ℂ) * fderiv ℝ x z 1 2) * u 1 = 0 := by
    linear_combination (fderiv ℝ x z Complex.I 2 : ℂ) * ha - (fderiv ℝ x z 1 2 : ℂ) * hb
  have hu2 : ((fderiv ℝ x z 1 1 : ℂ) * fderiv ℝ x z Complex.I 2 -
      (fderiv ℝ x z Complex.I 1 : ℂ) * fderiv ℝ x z 1 2) * u 2 = 0 := by
    linear_combination -(fderiv ℝ x z Complex.I 1 : ℂ) * ha + (fderiv ℝ x z 1 1 : ℂ) * hb
  exact ⟨(mul_eq_zero.mp hu1).resolve_left hdetC, (mul_eq_zero.mp hu2).resolve_left hdetC⟩

private lemma gauss_zero_of_isotropic_orth {x : ℂ → Fin 4 → ℝ} (z : ℂ)
    (u : Fin 4 → ℂ) (hu03 : u 0 = u 3) (h12 : u 1 = 0 ∧ u 2 = 0) :
    complexMinkowskiInner u (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) = u 0 := by
  have hg3 : (lightlikeGaussOfImmersion x z 3 : ℂ) - lightlikeGaussOfImmersion x z 0 = 1 := by
    have := ((isNormalizedIsoPlaneDir_def _).mp
      (isNormalizedIsoPlaneDir_lightlikeGaussOfImmersion x z)).2
    rw [minkowskiInner_pointSphereComplexI_right] at this
    exact_mod_cast this
  rw [complexMinkowskiInner_def, h12.1, h12.2]
  linear_combination u 0 * hg3 + (lightlikeGaussOfImmersion x z 3 : ℂ) * hu03.symm

/-- **Gauss–Weingarten equations**:
`x_{zz} = 2 σ_z x_z + Q p`, `x_{z z̄} = (1/2 e^{2σ} H) p`, and
`g_z = -H x_z - 2 e^{-2σ} Q x_{z̄}`. -/
theorem gaussWeingarten {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    xZZ x z = (2 * wDzR σ z) • xZ x z + hopfCoeff x z • (fun i ↦ (pointSphereComplexI i : ℂ)) ∧
      xZZBar x z =
        ((2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ)) •
          (fun i ↦ (pointSphereComplexI i : ℂ)) ∧
      gZ x z = (-(meanCurv x σ z : ℂ)) • xZ x z +
        (-2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) • xZBar x z := by
  obtain ⟨hU, hx_cd, hσ_cd, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hx2 := hx_cd.contDiffAt (hU.mem_nhds hz)
  have hg1 : ContDiffOn ℝ 1 (lightlikeGaussOfImmersion x) U :=
    contDiffOn_lightlikeGaussOfImmersion hx hx_cd (by norm_num)
  have hxz_cd : ContDiffOn ℝ 1 (xZ x) U := contDiffOn_xZ hU hx_cd (by norm_num)
  have hxzbar_cd : ContDiffOn ℝ 1 (xZBar x) U := contDiffOn_xZBar hU hx_cd (by norm_num)
  have hxz_diff : DifferentiableAt ℝ (xZ x) z :=
    (hxz_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hxzbar_diff : DifferentiableAt ℝ (xZBar x) z :=
    (hxzbar_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hgC_diff : DifferentiableAt ℝ (fun w i ↦ (lightlikeGaussOfImmersion x w i : ℂ)) z :=
    (contDiffOn_xC hg1 |>.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hzz_03 : xZZ x z 0 = xZZ x z 3 := by
    have hev : (fun w ↦ xZ x w 0 - xZ x w 3) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
        sub_eq_zero.mpr (xZ_coord_zero_eq_three hx hw)
    have heq := Filter.EventuallyEq.wirtingerDeriv_eq hev
    have hdsub : wDz (fun w ↦ xZ x w 0 - xZ x w 3) z = xZZ x z 0 - xZZ x z 3 := by
      have h0 : wDz (-(fun w ↦ xZ x w 3)) z = -wDz (fun w ↦ xZ x w 3) z :=
        wDz_neg (fun w ↦ xZ x w 3) z
      rw [show (fun w ↦ xZ x w 0 - xZ x w 3) =
          (fun w ↦ xZ x w 0) + -(fun w ↦ xZ x w 3) from rfl,
        wDz_add (differentiableAt_pi.mp hxz_diff 0) (differentiableAt_pi.mp hxz_diff 3).neg, h0,
        xZZ_def, wDz_pi_apply (xZ x) hxz_diff 0, wDz_pi_apply (xZ x) hxz_diff 3]
      ring
    have hzero : wDz (fun w ↦ xZ x w 0 - xZ x w 3) z = 0 := by
      simpa [wDz_def, wDz_const (0 : ℂ) z] using congrArg (fun φ : ℂ →L[ℂ] ℂ ↦ φ 1) heq
    rw [hdsub] at hzero
    exact sub_eq_zero.mp hzero
  have hzzb_03 : xZZBar x z 0 = xZZBar x z 3 := by
    have hcoord_fderiv : ∀ (v : ℂ),
        fderiv ℝ (fun w ↦ fderiv ℝ x w v) z v 0 = fderiv ℝ (fun w ↦ fderiv ℝ x w v) z v 3 :=
      fun v ↦ by
        have hev : (fun w ↦ fderiv ℝ x w v 0 - fderiv ℝ x w v 3) =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) :=
          Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
            sub_eq_zero.mpr ((mem_isotropicSpaceSubmodule_iff_coord _).mp
              (fderiv_mem_isotropicSpace_of_isConformal hx hw v))
        have hdv := (hx2.hasFDerivAt_fderiv_apply (by norm_num) v).differentiableAt
        have hd := ((hasFDerivAt_pi'.mp hdv.hasFDerivAt 0).sub
          (hasFDerivAt_pi'.mp hdv.hasFDerivAt 3)).unique
          ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hev)
        have h1 := congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ v) hd
        simp only [sub_apply, zero_apply] at h1
        exact sub_eq_zero.mp h1
    rw [xZZBar_eq_real x hx2 0, xZZBar_eq_real x hx2 3]
    change (((xUU x z 0 + xVV x z 0 : ℝ) : ℂ) / 4) = ((xUU x z 3 + xVV x z 3 : ℝ) : ℂ) / 4
    rw [xUU_def, xVV_def, hcoord_fderiv 1, hcoord_fderiv Complex.I]
  have hzzb_xz : complexMinkowskiInner (xZZBar x z) (xZ x z) = 0 := by
    have h0 : (fun w ↦ complexMinkowskiInner (xZ x w) (xZ x w)) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ complexMinkowskiInner_xZ_self hx hw
    have hd := wDzBar_complexMinkowskiInner hxz_diff hxz_diff
    have heq : wDzBar (fun w ↦ complexMinkowskiInner (xZ x w) (xZ x w)) z = 0 := by
      have hconj := congrArg (fun φ : ℂ →L⋆[ℂ] ℂ ↦ φ 1)
        (Filter.EventuallyEq.conjWirtingerDeriv_eq h0)
      rw [wDzBar_def, hconj, ← wDzBar_def, wDzBar_const]
    rw [heq, complexMinkowskiInner_comm (xZ x z)] at hd
    rw [← xZZBar_def] at hd
    linear_combination -hd / 2
  have hzzb_xzb : complexMinkowskiInner (xZZBar x z) (xZBar x z) = 0 := by
    have heq1 : complexMinkowskiInner (xZZBar x z) (xZBar x z) =
        star (complexMinkowskiInner (xZZBar x z) (xZ x z)) := by
      rw [← complexMinkowskiInner_conj]
      congr 1
      · ext i
        rw [xZZBar_eq_real x hx2 i, Complex.star_def, map_div₀, map_ofNat, Complex.conj_ofReal]
      · ext i; exact xZBar_eq_star_xZ x z i
    rw [heq1, hzzb_xz, star_zero]
  have hmetric := two_mul_complexMinkowskiInner_xZ_xZBar hx hz
  have hreal_exp : (Real.exp (2 * σ z) : ℂ) = Complex.exp (2 * (σ z : ℂ)) := by
    rw [show (2 * (σ z : ℂ)) = ((2 * σ z : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  have heq_zzb :
      xZZBar x z =
        ((2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ)) •
          (fun i ↦ (pointSphereComplexI i : ℂ)) := by
    have h12 := gaussWeingarten_orth_basis hx hz (xZZBar x z) hzzb_03 hzzb_xz hzzb_xzb
    have hinner := ofReal_meanCurv_eq_complexMinkowskiInner hx hz
    have h0 : xZZBar x z 0 = (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ) := by
      rw [gauss_zero_of_isotropic_orth z (xZZBar x z) hzzb_03 h12] at hinner
      have hmul := congrArg ((2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * ·) hinner
      have hexp_inv : Complex.exp (2 * (σ z : ℂ)) * Complex.exp (-2 * (σ z : ℂ)) = 1 := by
        rw [← Complex.exp_add, show (2 : ℂ) * σ z + -2 * σ z = 0 by ring, Complex.exp_zero]
      rw [show (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) *
          (2 * Complex.exp (-2 * (σ z : ℂ)) * xZZBar x z 0) =
          (Complex.exp (2 * (σ z : ℂ)) * Complex.exp (-2 * (σ z : ℂ))) * xZZBar x z 0 by ring,
        hexp_inv, one_mul] at hmul
      exact hmul.symm
    ext i; fin_cases i
    · simpa using h0
    · simpa using h12.1
    · simpa using h12.2
    · simpa [← hzzb_03] using h0
  have heq_zz :
      xZZ x z = (2 * wDzR σ z) • xZ x z +
        hopfCoeff x z • (fun i ↦ (pointSphereComplexI i : ℂ)) := by
    let u := xZZ x z - (2 * wDzR σ z) • xZ x z
    have hu03 : u 0 = u 3 := by
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hzz_03, xZ_coord_zero_eq_three hx hz]
    have huxz : complexMinkowskiInner u (xZ x z) = 0 := by
      have h0 : (fun w ↦ complexMinkowskiInner (xZ x w) (xZ x w)) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ complexMinkowskiInner_xZ_self hx hw
      have hd := wDz_complexMinkowskiInner hxz_diff hxz_diff
      have heq : wDz (fun w ↦ complexMinkowskiInner (xZ x w) (xZ x w)) z = 0 := by
        have hconj := congrArg (fun φ : ℂ →L[ℂ] ℂ ↦ φ 1)
          (Filter.EventuallyEq.wirtingerDeriv_eq h0)
        rw [wDz_def, hconj, ← wDz_def, wDz_const]
      rw [heq, complexMinkowskiInner_comm (xZ x z), ← xZZ_def] at hd
      have hzz_xz : complexMinkowskiInner (xZZ x z) (xZ x z) = 0 := by
        linear_combination -hd / 2
      rw [show u = xZZ x z + (-(2 * wDzR σ z)) • xZ x z from by ext i; simp [u]; ring,
        complexMinkowskiInner_add_left, complexMinkowskiInner_smul_left, hzz_xz,
        complexMinkowskiInner_xZ_self hx hz, mul_zero, add_zero]
    have huxzb : complexMinkowskiInner u (xZBar x z) = 0 := by
      have hev : (fun w ↦ complexMinkowskiInner (xZ x w) (xZBar x w)) =ᶠ[nhds z]
          (fun w ↦ (2 : ℂ)⁻¹ * (Real.exp (2 * σ w) : ℂ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
          have := two_mul_complexMinkowskiInner_xZ_xZBar hx hw
          linear_combination this / 2
      have hdz := wDz_complexMinkowskiInner hxz_diff hxzbar_diff
      have hσ_diff : DifferentiableAt ℝ σ z :=
        (hσ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
      have hexp_dz : wDz (fun w ↦ (2 : ℂ)⁻¹ * (Real.exp (2 * σ w) : ℂ)) z =
          wDzR σ z * (Real.exp (2 * σ z) : ℂ) := by
        have hrexp : DifferentiableAt ℝ (fun w ↦ (Real.exp (2 * σ w) : ℂ)) z := by
          have h2 : DifferentiableAt ℝ (fun w ↦ Real.exp (2 * σ w)) z :=
            (hσ_diff.const_mul 2).exp
          exact Complex.ofRealCLM.differentiableAt.comp z h2
        rw [show (fun w ↦ (2 : ℂ)⁻¹ * (Real.exp (2 * σ w) : ℂ)) =
            fun w ↦ (2 : ℂ)⁻¹ • (Real.exp (2 * σ w) : ℂ) from rfl,
          wDz_const_smul (2 : ℂ)⁻¹ _ hrexp,
          wDz_ofReal_exp (fun w ↦ 2 * σ w) (hσ_diff.const_mul 2)]
        have hw2 : wDzR (fun w ↦ 2 * σ w) z = 2 * wDzR σ z := by
          simpa [wDzR_def, Complex.real_smul] using
            wDz_const_smul (2 : ℂ) (fun w ↦ (σ w : ℂ))
              (Complex.ofRealCLM.differentiableAt.comp z hσ_diff)
        rw [hw2]; simp only [smul_eq_mul]; ring
      have heq_deriv : wDz (fun w ↦ complexMinkowskiInner (xZ x w) (xZBar x w)) z =
          wDzR σ z * (Real.exp (2 * σ z) : ℂ) := by
        have hw := congrArg (fun φ : ℂ →L[ℂ] ℂ ↦ φ 1) (Filter.EventuallyEq.wirtingerDeriv_eq hev)
        rw [wDz_def, hw, ← wDz_def]; exact hexp_dz
      rw [heq_deriv] at hdz
      have hxzbz_eq : wDz (xZBar x) z = xZZBar x z := by
        have hxC : ContDiffAt ℝ 2 (fun w i ↦ (x w i : ℂ)) z :=
          contDiffAt_pi.mpr fun i ↦
            Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_pi.mp hx2 i)
        have hf1 : xZBar x = wDzBar (fun w i ↦ (x w i : ℂ)) := funext (xZBar_def x)
        have hf2 : xZZBar x z = wDzBar (wDz (fun w i ↦ (x w i : ℂ))) z := by
          rw [xZZBar_def]; congr 1; exact funext (xZ_def x)
        rw [hf1, hf2]
        exact (wDzBar_wDz_eq_wDz_wDzBar hxC).symm
      rw [← xZZ_def, hxzbz_eq, heq_zzb, complexMinkowskiInner_smul_right,
        show complexMinkowskiInner (xZ x z) (fun i ↦ (pointSphereComplexI i : ℂ)) = 0 from by
          rw [complexMinkowskiInner_def, xZ_coord_zero_eq_three hx hz]; simp,
        mul_zero, add_zero] at hdz
      rw [show u = xZZ x z + (-(2 * wDzR σ z)) • xZ x z from by ext i; simp [u]; ring,
        complexMinkowskiInner_add_left, complexMinkowskiInner_smul_left]
      linear_combination -hdz - wDzR σ z * hmetric
    have h12 := gaussWeingarten_orth_basis hx hz u hu03 huxz huxzb
    have hinnerQ : complexMinkowskiInner u (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) =
        hopfCoeff x z := by
      rw [show u = xZZ x z + (-(2 * wDzR σ z)) • xZ x z from by ext i; simp [u]; ring,
        complexMinkowskiInner_add_left, complexMinkowskiInner_smul_left,
        xZ_complexMinkowskiInner_lightlikeGauss hx hz, mul_zero, add_zero,
        ← hopfCoeff_eq_complexMinkowskiInner hx hz]
    have hu0 : u 0 = hopfCoeff x z := by
      rw [gauss_zero_of_isotropic_orth z u hu03 h12] at hinnerQ; exact hinnerQ
    have hu_eq : u = hopfCoeff x z • (fun i ↦ (pointSphereComplexI i : ℂ)) := by
      ext i; fin_cases i
      · simpa using hu0
      · simpa using h12.1
      · simpa using h12.2
      · simpa [← hu03] using hu0
    ext i
    have hi := congrFun hu_eq i
    dsimp [u] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢
    linear_combination hi
  have heq_gz :
      gZ x z = (-(meanCurv x σ z : ℂ)) • xZ x z +
        (-2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) • xZBar x z := by
    have hgp : complexMinkowskiInner (gZ x z) (fun i ↦ (pointSphereComplexI i : ℂ)) = 0 := by
      have h0 : (fun w ↦ complexMinkowskiInner (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))
          (fun i ↦ (pointSphereComplexI i : ℂ))) =ᶠ[nhds z] (fun _ ↦ (1 : ℂ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w _ ↦ by
          dsimp only
          rw [complexMinkowskiInner_ofReal,
            ((isNormalizedIsoPlaneDir_def _).mp
              (isNormalizedIsoPlaneDir_lightlikeGaussOfImmersion x w)).2]
          simp
      have hd := wDz_complexMinkowskiInner hgC_diff
        (differentiableAt_const (fun i ↦ (pointSphereComplexI i : ℂ)))
      rw [wDz_const, complexMinkowskiInner_zero_right, add_zero] at hd
      have heq := congrArg (fun φ : ℂ →L[ℂ] ℂ ↦ φ 1) (Filter.EventuallyEq.wirtingerDeriv_eq h0)
      rw [wDz_def, heq, ← wDz_def, wDz_const] at hd
      rw [gZ_def, xZ_def]
      exact hd.symm
    have hgg : complexMinkowskiInner (gZ x z)
        (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) = 0 := by
      have h0 : (fun w ↦ complexMinkowskiInner (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))
          (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w _ ↦ by
          dsimp only
          rw [complexMinkowskiInner_ofReal,
            ((isNormalizedIsoPlaneDir_def _).mp
              (isNormalizedIsoPlaneDir_lightlikeGaussOfImmersion x w)).1]
          simp
      have hd := wDz_complexMinkowskiInner hgC_diff hgC_diff
      have heq := congrArg (fun φ : ℂ →L[ℂ] ℂ ↦ φ 1) (Filter.EventuallyEq.wirtingerDeriv_eq h0)
      rw [wDz_def, heq, ← wDz_def, wDz_const, ← xZ_def, ← gZ_def,
        complexMinkowskiInner_comm _ (gZ x z)] at hd
      linear_combination -hd / 2
    have hgz_xz : complexMinkowskiInner (gZ x z) (xZ x z) = -hopfCoeff x z := by
      have h0 : (fun w ↦ complexMinkowskiInner (xZ x w)
          (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
          xZ_complexMinkowskiInner_lightlikeGauss hx hw
      have hd := wDz_complexMinkowskiInner hxz_diff hgC_diff
      have heq := congrArg (fun φ : ℂ →L[ℂ] ℂ ↦ φ 1) (Filter.EventuallyEq.wirtingerDeriv_eq h0)
      rw [wDz_def, heq, ← wDz_def, wDz_const, ← xZZ_def, ← xZ_def, ← gZ_def,
        complexMinkowskiInner_comm (xZ x z)] at hd
      rw [← hopfCoeff_eq_complexMinkowskiInner hx hz] at hd
      linear_combination -hd
    have hgz_xzb : complexMinkowskiInner (gZ x z) (xZBar x z) =
        -((2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ)) := by
      have h0 : (fun w ↦ complexMinkowskiInner (xZBar x w)
          (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
          xZBar_complexMinkowskiInner_lightlikeGauss hx hw
      have hd := wDz_complexMinkowskiInner hxzbar_diff hgC_diff
      have heq := congrArg (fun φ : ℂ →L[ℂ] ℂ ↦ φ 1) (Filter.EventuallyEq.wirtingerDeriv_eq h0)
      rw [wDz_def, heq, ← wDz_def, wDz_const, ← xZ_def, ← gZ_def,
        complexMinkowskiInner_comm (xZBar x z)] at hd
      have hxzbz_eq : wDz (xZBar x) z = xZZBar x z := by
        have hxC : ContDiffAt ℝ 2 (fun w i ↦ (x w i : ℂ)) z :=
          contDiffAt_pi.mpr fun i ↦
            Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_pi.mp hx2 i)
        have hf1 : xZBar x = wDzBar (fun w i ↦ (x w i : ℂ)) := funext (xZBar_def x)
        have hf2 : xZZBar x z = wDzBar (wDz (fun w i ↦ (x w i : ℂ))) z := by
          rw [xZZBar_def]; congr 1; exact funext (xZ_def x)
        rw [hf1, hf2]
        exact (wDzBar_wDz_eq_wDz_wDzBar hxC).symm
      rw [hxzbz_eq] at hd
      have hinner := ofReal_meanCurv_eq_complexMinkowskiInner hx hz
      have hmul := congrArg ((2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * ·) hinner
      have hexp_inv : Complex.exp (2 * (σ z : ℂ)) * Complex.exp (-2 * (σ z : ℂ)) = 1 := by
        rw [← Complex.exp_add, show (2 : ℂ) * σ z + -2 * σ z = 0 by ring, Complex.exp_zero]
      rw [show (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) *
          (2 * Complex.exp (-2 * (σ z : ℂ)) *
            complexMinkowskiInner (xZZBar x z)
              (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ))) =
          (Complex.exp (2 * (σ z : ℂ)) * Complex.exp (-2 * (σ z : ℂ))) *
            complexMinkowskiInner (xZZBar x z)
              (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) by ring,
        hexp_inv, one_mul] at hmul
      linear_combination -hd + hmul
    let w := gZ x z - ((-(meanCurv x σ z : ℂ)) • xZ x z +
      (-2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) • xZBar x z)
    have hw03 : w 0 = w 3 := by
      have hg03 : gZ x z 0 = gZ x z 3 := by
        rw [complexMinkowskiInner_def] at hgp
        simp only [pointSphereComplexI_zero, pointSphereComplexI_one,
          pointSphereComplexI_two, pointSphereComplexI_three, Complex.ofReal_one,
          Complex.ofReal_zero, mul_one, mul_zero, add_zero] at hgp
        exact sub_eq_zero.mp (by linear_combination -hgp)
      simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg03,
        xZ_coord_zero_eq_three hx hz, xZBar_coord_zero_eq_three hx hz]
    have hwxz : complexMinkowskiInner w (xZ x z) = 0 := by
      rw [show w = gZ x z + (meanCurv x σ z : ℂ) • xZ x z +
          (2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) • xZBar x z from by
        ext i; simp [w]; ring]
      rw [complexMinkowskiInner_add_left, complexMinkowskiInner_add_left,
        complexMinkowskiInner_smul_left, complexMinkowskiInner_smul_left, hgz_xz,
        complexMinkowskiInner_xZ_self hx hz, complexMinkowskiInner_comm (xZBar x z),
        mul_zero, add_zero]
      have hexp_inv : Complex.exp (-2 * (σ z : ℂ)) * Complex.exp (2 * (σ z : ℂ)) = 1 := by
        rw [← Complex.exp_add, show -2 * (σ z : ℂ) + 2 * σ z = 0 by ring, Complex.exp_zero]
      rw [hreal_exp] at hmetric
      linear_combination hopfCoeff x z * Complex.exp (-2 * (σ z : ℂ)) * hmetric +
        hopfCoeff x z * hexp_inv
    have hwxzb : complexMinkowskiInner w (xZBar x z) = 0 := by
      rw [show w = gZ x z + (meanCurv x σ z : ℂ) • xZ x z +
          (2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) • xZBar x z from by
        ext i; simp [w]; ring]
      rw [complexMinkowskiInner_add_left, complexMinkowskiInner_add_left,
        complexMinkowskiInner_smul_left, complexMinkowskiInner_smul_left, hgz_xzb,
        complexMinkowskiInner_xZBar_self hx hz, mul_zero, add_zero]
      rw [hreal_exp] at hmetric
      linear_combination (meanCurv x σ z : ℂ) * 2⁻¹ * hmetric
    have hw12 := gaussWeingarten_orth_basis hx hz w hw03 hwxz hwxzb
    have hwg : complexMinkowskiInner w (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) = 0 := by
      rw [show w = gZ x z + (meanCurv x σ z : ℂ) • xZ x z +
          (2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) • xZBar x z from by
        ext i; simp [w]; ring]
      rw [complexMinkowskiInner_add_left, complexMinkowskiInner_add_left,
        complexMinkowskiInner_smul_left, complexMinkowskiInner_smul_left, hgg,
        xZ_complexMinkowskiInner_lightlikeGauss hx hz,
        xZBar_complexMinkowskiInner_lightlikeGauss hx hz, mul_zero, mul_zero, add_zero, add_zero]
    have hw0 : w 0 = 0 := by
      rw [gauss_zero_of_isotropic_orth z w hw03 hw12] at hwg; exact hwg
    have hw_zero : w = 0 := by
      ext i; fin_cases i <;> dsimp
      · exact hw0
      · exact hw12.1
      · exact hw12.2
      · rw [← hw03, hw0]
    ext i; exact sub_eq_zero.mp (congrFun hw_zero i)
  exact ⟨heq_zz, heq_zzb, heq_gz⟩

/-! ### 2. Gauss and Codazzi Equations & Vertical Laplacian -/

/-- **Gauss equation**: `σ_{z z̄} = 0`, and **Codazzi equation**: `H_z = 2 e^{-2σ} Q_{z̄}`
for a `C^3` conformal spacelike immersion with `C^2` conformal factor `σ`. -/
theorem gauss_and_codazzi {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U)
    (hx3 : ContDiffOn ℝ 3 x U) (hσ2 : ContDiffOn ℝ 2 σ U) {z : ℂ} (hz : z ∈ U) :
    wDzBar (fun w ↦ wDzR σ w) z = 0 ∧
      wDzR (meanCurv x σ) z =
        2 * Complex.exp (-2 * (σ z : ℂ)) * wDzBar (hopfCoeff x) z := by
  obtain ⟨hU, _, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hx_z_cd : ContDiffOn ℝ 2 (xZ x) U := contDiffOn_xZ hU hx3 (by norm_num)
  have hσz_cd : ContDiffOn ℝ 1 (wDzR σ) U := contDiffOn_wDzR hU hσ2 (by norm_num)
  have hg2 : ContDiffOn ℝ 2 (lightlikeGaussOfImmersion x) U :=
    contDiffOn_lightlikeGaussOfImmersion hx hx3 (by norm_num)
  have hzz_cd : ContDiffOn ℝ 1 (xZZ x) U := by
    rw [show xZZ x = wDz (xZ x) from funext (xZZ_def x)]
    exact contDiffOn_wDz hU hx_z_cd (by norm_num)
  have hzzb_cd : ContDiffOn ℝ 1 (xZZBar x) U := by
    rw [show xZZBar x = wDzBar (xZ x) from funext (xZZBar_def x)]
    exact contDiffOn_wDzBar hU hx_z_cd (by norm_num)
  have hQ_cd : ContDiffOn ℝ 1 (hopfCoeff x) U := by
    have hfn : ∀ w ∈ U, hopfCoeff x w = complexMinkowskiInner (xZZ x w)
        (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ)) := fun w hw ↦
      hopfCoeff_eq_complexMinkowskiInner hx hw
    have hgC := contDiffOn_xC hg2
    have hpoly : ContDiffOn ℝ 1 (fun w ↦ complexMinkowskiInner (xZZ x w)
        (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))) U := by
      have hz_i : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w ↦ xZZ x w i) U := fun i ↦
        contDiffOn_pi.mp hzz_cd i
      have hg_i : ∀ i : Fin 4,
          ContDiffOn ℝ 1 (fun w ↦ (lightlikeGaussOfImmersion x w i : ℂ)) U := fun i ↦
        contDiffOn_pi.mp (hgC.of_le (by norm_num)) i
      have hsum : (fun w ↦ complexMinkowskiInner (xZZ x w)
          (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))) =
          fun w ↦ ((-(xZZ x w 0) * (lightlikeGaussOfImmersion x w 0 : ℂ) +
            xZZ x w 1 * (lightlikeGaussOfImmersion x w 1 : ℂ)) +
            (xZZ x w 2 * (lightlikeGaussOfImmersion x w 2 : ℂ) +
            xZZ x w 3 * (lightlikeGaussOfImmersion x w 3 : ℂ))) := by
        ext w; rw [complexMinkowskiInner_def]; ring
      rw [hsum]
      exact (((hz_i 0).neg.mul (hg_i 0)).add ((hz_i 1).mul (hg_i 1))).add
        (((hz_i 2).mul (hg_i 2)).add ((hz_i 3).mul (hg_i 3)))
    exact hpoly.congr hfn
  have hH_cd : ContDiffOn ℝ 1 (fun w ↦ (meanCurv x σ w : ℂ)) U := by
    have hfn : ∀ w ∈ U, (meanCurv x σ w : ℂ) = 2 * Complex.exp (-2 * (σ w : ℂ)) *
        complexMinkowskiInner (xZZBar x w) (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ)) :=
      fun w hw ↦ ofReal_meanCurv_eq_complexMinkowskiInner hx hw
    have hgC := contDiffOn_xC hg2
    have hexp_cd : ContDiffOn ℝ 1 (fun w ↦ (2 : ℂ) * Complex.exp (-2 * (σ w : ℂ))) U := by
      have hre : (fun w ↦ (2 : ℂ) * Complex.exp (-2 * (σ w : ℂ))) =
          fun w ↦ (2 : ℂ) * ((Real.exp (-2 * σ w) : ℝ) : ℂ) := by
        ext w
        rw [show (-2 * (σ w : ℂ)) = ((-2 * σ w : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp]
      rw [hre]
      exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiff_exp.comp_contDiffOn ((contDiffOn_const.mul (hσ2.of_le (by norm_num))))))
    have hz_i : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w ↦ xZZBar x w i) U := fun i ↦
      contDiffOn_pi.mp hzzb_cd i
    have hg_i : ∀ i : Fin 4,
        ContDiffOn ℝ 1 (fun w ↦ (lightlikeGaussOfImmersion x w i : ℂ)) U := fun i ↦
      contDiffOn_pi.mp (hgC.of_le (by norm_num)) i
    have hsum : (fun w ↦ complexMinkowskiInner (xZZBar x w)
        (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))) =
        fun w ↦ ((-(xZZBar x w 0) * (lightlikeGaussOfImmersion x w 0 : ℂ) +
          xZZBar x w 1 * (lightlikeGaussOfImmersion x w 1 : ℂ)) +
          (xZZBar x w 2 * (lightlikeGaussOfImmersion x w 2 : ℂ) +
          xZZBar x w 3 * (lightlikeGaussOfImmersion x w 3 : ℂ))) := by
      ext w; rw [complexMinkowskiInner_def]; ring
    have hinner_cd : ContDiffOn ℝ 1 (fun w ↦ complexMinkowskiInner (xZZBar x w)
        (fun i ↦ (lightlikeGaussOfImmersion x w i : ℂ))) U := by
      rw [hsum]
      exact (((hz_i 0).neg.mul (hg_i 0)).add ((hz_i 1).mul (hg_i 1))).add
        (((hz_i 2).mul (hg_i 2)).add ((hz_i 3).mul (hg_i 3)))
    have hpoly := hexp_cd.mul hinner_cd
    exact hpoly.congr hfn
  have hsymm : wDzBar (xZZ x) z = wDz (xZZBar x) z := by
    have hf1 : xZZ x = wDz (xZ x) := funext (xZZ_def x)
    have hf2 : xZZBar x = wDzBar (xZ x) := funext (xZZBar_def x)
    rw [hf1, hf2]
    exact wDzBar_wDz_eq_wDz_wDzBar (hx_z_cd.contDiffAt (hU.mem_nhds hz))
  have hxz_d := (hx_z_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hσ_d := (hσ2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hσz_d := (hσz_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hQ_d := (hQ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hH_d := (hH_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hev1 : xZZ x =ᶠ[nhds z]
      fun w ↦ (2 * wDzR σ w) • xZ x w + hopfCoeff x w • (fun i ↦ (pointSphereComplexI i : ℂ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ (gaussWeingarten hx hw).1
  have hev2 : xZZBar x =ᶠ[nhds z]
      fun w ↦ ((2 : ℂ)⁻¹ * Complex.exp (2 * (σ w : ℂ)) * (meanCurv x σ w : ℂ)) •
        (fun i ↦ (pointSphereComplexI i : ℂ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ (gaussWeingarten hx hw).2.1
  have hlhs : wDzBar (xZZ x) z =
      (2 * wDzBar (wDzR σ) z) • xZ x z + (2 * wDzR σ z) • xZZBar x z +
        wDzBar (hopfCoeff x) z • (fun i ↦ (pointSphereComplexI i : ℂ)) := by
    have heq := Filter.EventuallyEq.conjWirtingerDeriv_eq hev1
    have hterm1 : DifferentiableAt ℝ (fun w ↦ (2 * wDzR σ w) • xZ x w) z :=
      (hσz_d.const_mul 2).smul hxz_d
    have hterm2 : DifferentiableAt ℝ
        (fun w ↦ hopfCoeff x w • (fun i ↦ (pointSphereComplexI i : ℂ))) z :=
      hQ_d.smul (differentiableAt_const _)
    have hadd := wDzBar_add hterm1 hterm2
    rw [wDzBar_def, heq, ← wDzBar_def]
    change wDzBar ((fun w ↦ (2 * wDzR σ w) • xZ x w) +
        (fun w ↦ hopfCoeff x w • (fun i ↦ (pointSphereComplexI i : ℂ)))) z = _
    rw [hadd, wDzBar_smul (hσz_d.const_mul 2) hxz_d,
      wDzBar_smul hQ_d (differentiableAt_const _), wDzBar_const, smul_zero, zero_add]
    have hw2 : wDzBar (fun w ↦ 2 * wDzR σ w) z = 2 * wDzBar (wDzR σ) z := by
      simpa [smul_eq_mul] using wDzBar_const_smul (2 : ℂ) (wDzR σ) z
    rw [hw2, ← xZZBar_def]; abel
  have hexp_d : DifferentiableAt ℝ (fun w ↦ (Real.exp (2 * σ w) : ℂ)) z := by
    have h2 : DifferentiableAt ℝ (fun w ↦ Real.exp (2 * σ w)) z :=
      (hσ_d.const_mul 2).exp
    exact Complex.ofRealCLM.differentiableAt.comp z h2
  have hexp_eq : ∀ w, Complex.exp (2 * (σ w : ℂ)) = (Real.exp (2 * σ w) : ℂ) := fun w ↦ by
    rw [show (2 * (σ w : ℂ)) = ((2 * σ w : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  have hrhs : wDz (xZZBar x) z =
      (wDzR σ z * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ) +
        (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * wDzR (meanCurv x σ) z) •
        (fun i ↦ (pointSphereComplexI i : ℂ)) := by
    have heq := Filter.EventuallyEq.wirtingerDeriv_eq hev2
    rw [wDz_def, heq, ← wDz_def]
    have hcoeff_d : DifferentiableAt ℝ
        (fun w ↦ (2 : ℂ)⁻¹ * Complex.exp (2 * (σ w : ℂ)) * (meanCurv x σ w : ℂ)) z := by
      simp_rw [hexp_eq]; exact (hexp_d.const_mul (2 : ℂ)⁻¹).mul hH_d
    rw [wDz_smul hcoeff_d (differentiableAt_const _), wDz_const, smul_zero, zero_add]
    have hcoeff_dz : wDz (fun w ↦ (2 : ℂ)⁻¹ * Complex.exp (2 * (σ w : ℂ)) *
        (meanCurv x σ w : ℂ)) z =
        wDzR σ z * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ) +
          (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * wDzR (meanCurv x σ) z := by
      simp_rw [hexp_eq]
      rw [wDz_mul (hexp_d.const_mul (2 : ℂ)⁻¹) hH_d,
        show wDz (fun w ↦ (2 : ℂ)⁻¹ * (Real.exp (2 * σ w) : ℂ)) z =
          (2 : ℂ)⁻¹ * wDz (fun w ↦ (Real.exp (2 * σ w) : ℂ)) z from by
          simpa [smul_eq_mul] using wDz_const_smul (2 : ℂ)⁻¹ _ hexp_d,
        wDz_ofReal_exp (fun w ↦ 2 * σ w) (hσ_d.const_mul 2)]
      have hw2 : wDzR (fun w ↦ 2 * σ w) z = 2 * wDzR σ z := by
        simpa [wDzR_def, Complex.real_smul] using
          wDz_const_smul (2 : ℂ) (fun w ↦ (σ w : ℂ))
            (Complex.ofRealCLM.differentiableAt.comp z hσ_d)
      rw [hw2, show (Real.exp (2 * σ z) : ℂ) = Complex.exp (2 * (σ z : ℂ)) by
        rw [show (2 * (σ z : ℂ)) = ((2 * σ z : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp],
        ← wDzR_def]
      ring
    rw [hcoeff_dz]
  have heq_comb :
      (2 * wDzBar (wDzR σ) z) • xZ x z + (2 * wDzR σ z) • xZZBar x z +
          wDzBar (hopfCoeff x) z • (fun i ↦ (pointSphereComplexI i : ℂ)) =
        (wDzR σ z * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ) +
          (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * wDzR (meanCurv x σ) z) •
          (fun i ↦ (pointSphereComplexI i : ℂ)) := by
    rw [← hlhs, ← hrhs, hsymm]
  have hgauss : wDzBar (wDzR σ) z = 0 := by
    have hin := congrArg (fun v ↦ complexMinkowskiInner v (xZBar x z)) heq_comb
    have hp_orth : complexMinkowskiInner (fun i ↦ (pointSphereComplexI i : ℂ)) (xZBar x z) = 0 := by
      rw [complexMinkowskiInner_def]; simp [xZBar_coord_zero_eq_three hx hz]
    have hzzb_orth : complexMinkowskiInner (xZZBar x z) (xZBar x z) = 0 := by
      rw [(gaussWeingarten hx hz).2.1, complexMinkowskiInner_smul_left, hp_orth, mul_zero]
    rw [complexMinkowskiInner_add_left, complexMinkowskiInner_add_left,
      complexMinkowskiInner_smul_left, complexMinkowskiInner_smul_left,
      complexMinkowskiInner_smul_left, complexMinkowskiInner_smul_left, hzzb_orth, hp_orth,
      mul_zero, mul_zero, add_zero, add_zero] at hin
    have hm := two_mul_complexMinkowskiInner_xZ_xZBar hx hz
    have hne : (Real.exp (2 * σ z) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have hprod : wDzBar (wDzR σ) z * (Real.exp (2 * σ z) : ℂ) = 0 := by
      linear_combination hin - 2 * wDzBar (wDzR σ) z * hm / 2
    exact (mul_eq_zero.mp hprod).resolve_right hne
  have hcodazzi : wDzR (meanCurv x σ) z =
      2 * Complex.exp (-2 * (σ z : ℂ)) * wDzBar (hopfCoeff x) z := by
    have hin := congrArg
      (fun v ↦ complexMinkowskiInner v (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ))) heq_comb
    have hpg : complexMinkowskiInner (fun i ↦ (pointSphereComplexI i : ℂ))
        (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) = 1 := by
      rw [complexMinkowskiInner_ofReal, minkowskiInner_comm,
        ((isNormalizedIsoPlaneDir_def _).mp
          (isNormalizedIsoPlaneDir_lightlikeGaussOfImmersion x z)).2]
      simp
    have hzzbg : complexMinkowskiInner (xZZBar x z)
        (fun i ↦ (lightlikeGaussOfImmersion x z i : ℂ)) =
        (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ) := by
      rw [(gaussWeingarten hx hz).2.1, complexMinkowskiInner_smul_left, hpg, mul_one]
    rw [complexMinkowskiInner_add_left, complexMinkowskiInner_add_left,
      complexMinkowskiInner_smul_left, complexMinkowskiInner_smul_left,
      complexMinkowskiInner_smul_left, complexMinkowskiInner_smul_left,
      xZ_complexMinkowskiInner_lightlikeGauss hx hz, hpg, hzzbg,
      mul_zero, zero_add, mul_one, mul_one] at hin
    have hmul : (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * wDzR (meanCurv x σ) z =
        wDzBar (hopfCoeff x) z := by linear_combination -hin
    have hinv := congrArg (2 * Complex.exp (-2 * (σ z : ℂ)) * ·) hmul
    have hexp_inv : Complex.exp (-2 * (σ z : ℂ)) * Complex.exp (2 * (σ z : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -2 * (σ z : ℂ) + 2 * σ z = 0 by ring, Complex.exp_zero]
    linear_combination hinv - wDzR (meanCurv x σ) z * hexp_inv
  exact ⟨hgauss, hcodazzi⟩

/-- **Vertical coordinate Laplacian**: for `l(z) = x(z) 0 = ⟨x(z), p̃⟩`,
`l_{z z̄} = (1/2) e^{2σ} H`. -/
theorem vertical_laplacian_eq_meanCurv {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    wDzBar (wDzR (fun w ↦ x w 0)) z =
      (2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ) := by
  obtain ⟨hU, hx2, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hxz_cd : ContDiffOn ℝ 1 (xZ x) U := contDiffOn_xZ hU hx2 (by norm_num)
  have hxz_d : DifferentiableAt ℝ (xZ x) z :=
    (hxz_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hev : wDzR (fun w ↦ x w 0) =ᶠ[nhds z] fun w ↦ xZ x w 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
      have hxw := (hx2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
      have hxwC : DifferentiableAt ℝ (fun q j ↦ (x q j : ℂ)) w :=
        differentiableAt_pi.mpr fun j ↦
          Complex.ofRealCLM.differentiableAt.comp w (differentiableAt_pi.mp hxw j)
      dsimp only
      rw [wDzR_def, xZ_def, wDz_pi_apply (fun q i ↦ (x q i : ℂ)) hxwC 0]
  have heq : wDzBar (wDzR (fun w ↦ x w 0)) z = xZZBar x z 0 := by
    have hc := Filter.EventuallyEq.conjWirtingerDeriv_eq hev
    rw [wDzBar_def, hc, ← wDzBar_def, xZZBar_def, wDzBar_pi_apply (xZ x) hxz_d 0]
  rw [heq, (gaussWeingarten hx hz).2.1]
  simp

end StructureEquations

/-! ### 3. Non-Vacuity Witness: Isotropic Horizontal Plane -/

section Witnesses

/-- Concrete witness: the flat horizontal plane `z ↦ ![0, z.re, z.im, 0]` is an oriented
conformal immersion with `σ = 0`, `H = 0`, `Q = 0`, and `K = 0`. -/
theorem exists_orientedConformalImmersion_witness :
    ∃ (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ),
      IsOrientedConformalImmersionOn x σ Set.univ ∧
        (∀ z, meanCurv x σ z = 0 ∧ hopfCoeff x z = 0 ∧ gaussCurv x σ z = 0) := by
  let L : ℂ →L[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun z ↦ ![0, z.re, z.im, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp
      cont := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact continuous_const
        · exact Complex.continuous_re
        · exact Complex.continuous_im
        · exact continuous_const }
  refine ⟨L, fun _ ↦ 0,
    (isOrientedConformalImmersionOn_def (⇑L) (fun _ ↦ 0) Set.univ).mpr
      ⟨(isConformalSpacelikeImmersionOn_def (⇑L) (fun _ ↦ 0) Set.univ).mpr
        ⟨isOpen_univ, L.contDiff.contDiffOn, contDiffOn_const,
          fun z _ ↦ (mem_isotropicSpaceSubmodule_iff_coord _).mpr rfl, fun z _ ↦ ?_⟩,
        fun z _ ↦ ?_⟩,
    fun z ↦ ?_⟩
  · have hfd : fderiv ℝ (⇑L) z = L := L.hasFDerivAt.fderiv
    rw [hfd, minkowskiInner_apply, minkowskiInner_apply, minkowskiInner_apply]
    simp [L]
  · have hfd : fderiv ℝ (⇑L) z = L := L.hasFDerivAt.fderiv
    rw [hfd]; simp [L]
  · have hfd : ∀ w, fderiv ℝ (⇑L) w = L := fun w ↦ L.hasFDerivAt.fderiv
    have h0 : ∀ v₁ v₂ : ℂ, fderiv ℝ (fun w ↦ fderiv ℝ (⇑L) w v₁) z v₂ = 0 := fun v₁ v₂ ↦ by
      simp [hfd]
    have hL : coeffL (⇑L) z = 0 := by simp [coeffL_def, xUU_def]
    have hM : coeffM (⇑L) z = 0 := by simp [coeffM_def, xUV_def]
    have hN : coeffN (⇑L) z = 0 := by simp [coeffN_def, xVV_def]
    simp [meanCurv_eq_add_div, hopfCoeff_def, gaussCurv_eq, hL, hM, hN]

end Witnesses

end

end Papers.arxiv_2303_13677
