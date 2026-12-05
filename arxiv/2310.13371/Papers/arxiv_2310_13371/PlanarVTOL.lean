/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Control Systems by Quasi-Static Feedback of Classical States", arXiv:2310.13371,
   https://arxiv.org/abs/2310.13371, DOI: https://doi.org/10.1016/j.ifacol.2024.08.290. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2310_13371.MechanicalControl

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar VTOL Aircraft Example and Closed-Loop Linearizing Quasi-Static Feedback

This module formalizes Section 5 (`\label{sec_6}`, Planar VTOL Aircraft Example) of
`main.tex` (`arXiv:2310.13371v1`, Hartl–Gstöttner–Kolar–Schöberl).

## Main declarations

* `Papers.arxiv_2310_13371.vtolInputMatrix`, `Papers.arxiv_2310_13371.vtolAccel`,
  `Papers.arxiv_2310_13371.vtolAccel_eq_mechanicalAccel`,
  `Papers.arxiv_2310_13371.vtolInputMatrix_mulVec_injective`,
  `Papers.arxiv_2310_13371.contDiff_vtolAccel`: planar VTOL input matrix, smoothness, full column
  rank, and identification with `mechanicalAccel` (`M = 1`, `V(x, z, θ) = z`).
* `Papers.arxiv_2310_13371.vtolFlatOutput`, `Papers.arxiv_2310_13371.vtolAdaptedConfig`,
  `Papers.arxiv_2310_13371.vtolAdaptedConfigInv`,
  `Papers.arxiv_2310_13371.det_coordJacobian_vtolAdaptedConfig`,
  `Papers.arxiv_2310_13371.tangentStateMap_vtolAdaptedConfig`: configuration flat output
  `y = (x - ε sin θ, z + ε cos θ)`, global adapted configuration diffeomorphism, and tangent map.
* `Papers.arxiv_2310_13371.vtolParamTheta`, `Papers.arxiv_2310_13371.vtolParamQ`,
  `Papers.arxiv_2310_13371.vtolParamV`, `Papers.arxiv_2310_13371.vtolParamU`,
  `Papers.arxiv_2310_13371.vtolParam_satisfies_dynamics`,
  `Papers.arxiv_2310_13371.jetTotalDeriv_vtolParamV_eq_vtolAccel`: explicit `R = (4, 4)` flat
  parameterization, parity/equilibrium evaluations, smoothness, and dynamics compatibility.
* `Papers.arxiv_2310_13371.vtolAdaptedParamState`,
  `Papers.arxiv_2310_13371.coordJacobian_vtolAdaptedParamState_equilibrium`,
  `Papers.arxiv_2310_13371.isUnit_vtolKappa1Submatrix`,
  `Papers.arxiv_2310_13371.not_isUnit_vtolKappa2Submatrix`: exact `6 × 8` equilibrium Jacobian
  and regularity of `κ₁ = (4, 2)` versus singularity of `κ₂ = (2, 4)`.
* `Papers.arxiv_2310_13371.vtolLinearizingFeedback`,
  `Papers.arxiv_2310_13371.vtol_closedLoop_linearization`,
  `Papers.arxiv_2310_13371.vtol_equilibrium_closedLoop_witness`: closed-form quasi-static
  linearizing feedback law and decoupled integrator-chain linearization of orders `κ₁ = (4, 2)`.

## Source correspondence

Corresponds to Section 5 of `main.tex`
(`arXiv:2310.13371v1`):
* VTOL dynamics: `vtolInputMatrix`, `vtolAccel`, `vtolAccel_eq_mechanicalAccel`,
  `vtolInputMatrix_mulVec_injective`, `contDiff_vtolAccel`.
* `\label{flat_out_1}`, `\label{transf_coord}`: `vtolFlatOutput`, `vtolAdaptedConfig`,
  `vtolAdaptedConfigInv`, `det_coordJacobian_vtolAdaptedConfig`,
  `isUnit_coordJacobian_vtolAdaptedConfig`, `tangentStateMap_vtolAdaptedConfig`.
* `\label{para_vtol}`: `vtolParamTheta`, `vtolParamQ`, `vtolParamV`, `vtolParamU`,
  `vtolFlatOutput_vtolParamQ`, `vtolParam_satisfies_dynamics`,
  `jetTotalDeriv_vtolParamV_eq_vtolAccel`.
* `\label{jacobian_vtol}`: `vtolAdaptedParamState`,
  `coordJacobian_vtolAdaptedParamState_equilibrium`, `vtolKappa1`, `vtolKappa2`,
  `det_vtolKappa1Submatrix`, `isUnit_vtolKappa1Submatrix`, `det_vtolKappa2Submatrix`,
  `not_isUnit_vtolKappa2Submatrix`.
* `\label{eq_fb_vtol_1}` and feedback law: `vtolFeedbackU1`, `vtolFeedbackU2`,
  `vtolLinearizingFeedback`, `vtol_closedLoop_linearization`,
  `vtol_equilibrium_closedLoop_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13371

open Dynamics Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Planar VTOL State-Space Dynamics and Lagrangian Structure -/

section VTOLDynamics

/-- Input coupling matrix `G(q) ∈ ℝ^{3 × 2}` of the planar VTOL aircraft with coupling parameter
`ε : ℝ` at configuration `q = (x, z, θ)`. -/
noncomputable def vtolInputMatrix (ε : ℝ) (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![-Real.sin (q 2), ε * Real.cos (q 2);
     Real.cos (q 2), ε * Real.sin (q 2);
     0, 1]

lemma vtolInputMatrix_def (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolInputMatrix ε q =
      !![-Real.sin (q 2), ε * Real.cos (q 2);
         Real.cos (q 2), ε * Real.sin (q 2);
         0, 1] := rfl

@[simp, grind =] theorem vtolInputMatrix_apply (ε : ℝ) (q : Fin 3 → ℝ) (i : Fin 3) (j : Fin 2) :
    vtolInputMatrix ε q i j =
      match i, j with
      | 0, 0 => -Real.sin (q 2)
      | 0, 1 => ε * Real.cos (q 2)
      | 1, 0 => Real.cos (q 2)
      | 1, 1 => ε * Real.sin (q 2)
      | 2, 0 => 0
      | 2, 1 => 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Classical acceleration vector field of the planar VTOL aircraft with configuration
`q = (x, z, θ)`, velocity `v = (v_x, v_z, ω)`, and control input `u = (u¹, u²)`. -/
noncomputable def vtolAccel (ε : ℝ) (q _v : Fin 3 → ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![ε * Real.cos (q 2) * u 1 - Real.sin (q 2) * u 0,
    Real.cos (q 2) * u 0 + ε * Real.sin (q 2) * u 1 - 1,
    u 1]

lemma vtolAccel_def (ε : ℝ) (q v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    vtolAccel ε q v u =
      ![ε * Real.cos (q 2) * u 1 - Real.sin (q 2) * u 0,
        Real.cos (q 2) * u 0 + ε * Real.sin (q 2) * u 1 - 1,
        u 1] := rfl

@[simp, grind =] theorem vtolAccel_zero (ε : ℝ) (q v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    vtolAccel ε q v u 0 = ε * Real.cos (q 2) * u 1 - Real.sin (q 2) * u 0 := rfl

@[simp, grind =] theorem vtolAccel_one (ε : ℝ) (q v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    vtolAccel ε q v u 1 = Real.cos (q 2) * u 0 + ε * Real.sin (q 2) * u 1 - 1 := rfl

@[simp, grind =] theorem vtolAccel_two (ε : ℝ) (q v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    vtolAccel ε q v u 2 = u 1 := rfl

@[simp] theorem vtolAccel_neg_vel (ε : ℝ) (q v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    vtolAccel ε q (-v) u = vtolAccel ε q v u := rfl

/-- Identification of the planar VTOL equations of motion with `mechanicalAccel` for unit mass
matrix `M(q) = 1`, gravitational potential `V(x, z, θ) = z`, and `G(q) = vtolInputMatrix ε q`. -/
theorem vtolAccel_eq_mechanicalAccel (ε : ℝ) (q v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    vtolAccel ε q v u =
      mechanicalAccel (fun _ ↦ 1) (fun x ↦ x 1) (vtolInputMatrix ε) q v u := by
  have hgrad : AdjointSensitivity.coordGrad (fun x : Fin 3 → ℝ ↦ x 1) q = Pi.single 1 1 := by
    ext i
    rw [AdjointSensitivity.coordGrad_apply]
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) q
      (Pi.single i 1) = Pi.single (M := fun _ : Fin 3 ↦ ℝ) 1 (1 : ℝ) i
    rw [ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, eq_comm]
  ext i
  rw [mechanicalAccel_def, coriolisVec_const, inv_one, Matrix.one_mulVec, hgrad]
  fin_cases i
  · change vtolAccel ε q v u 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · change vtolAccel ε q v u 1 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change vtolAccel ε q v u 2 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The planar VTOL input matrix `G(q) ∈ ℝ^{3 × 2}` has full column rank everywhere. -/
theorem vtolInputMatrix_mulVec_injective (ε : ℝ) (q : Fin 3 → ℝ) :
    Function.Injective (vtolInputMatrix ε q).mulVec := by
  intro u u' h
  have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vtolInputMatrix_apply] at h0 h1 h2
  have hu1 : u 1 = u' 1 := by linarith
  rw [hu1] at h0 h1
  have hsin : Real.sin (q 2) * (u 0 - u' 0) = 0 := by linarith
  have hcos : Real.cos (q 2) * (u 0 - u' 0) = 0 := by linarith
  have hu0 : u 0 = u' 0 := by
    have hmul : (Real.sin (q 2) ^ 2 + Real.cos (q 2) ^ 2) * (u 0 - u' 0) = 0 := by
      linear_combination Real.sin (q 2) * hsin + Real.cos (q 2) * hcos
    rw [Real.sin_sq_add_cos_sq, one_mul] at hmul; linarith
  ext j; fin_cases j <;> assumption

/-- Smoothness (`C^∞`) of each entry of `vtolInputMatrix ε`. -/
theorem contDiff_vtolInputMatrix (ε : ℝ) (i : Fin 3) (j : Fin 2) :
    ContDiff ℝ ∞ (fun q ↦ vtolInputMatrix ε q i j) := by
  let pr2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  fin_cases i <;> fin_cases j <;> simp only [vtolInputMatrix_apply] <;> try exact contDiff_const
  · exact pr2.contDiff.sin.neg
  · exact contDiff_const.mul pr2.contDiff.cos
  · exact pr2.contDiff.cos
  · exact contDiff_const.mul pr2.contDiff.sin

/-- Smoothness (`C^∞`) of the planar VTOL acceleration `(q, v, u) ↦ vtolAccel ε q v u`. -/
theorem contDiff_vtolAccel (ε : ℝ) :
    ContDiff ℝ ∞
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ vtolAccel ε p.1 p.2.1 p.2.2) := by
  rw [contDiff_pi]; intro i
  let hθ : ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ p.1 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.comp contDiff_fst
  let hu (j : Fin 2) : ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2 j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  fin_cases i
  · exact ((contDiff_const.mul hθ.cos).mul (hu 1)).sub (hθ.sin.mul (hu 0))
  · exact ((hθ.cos.mul (hu 0)).add ((contDiff_const.mul hθ.sin).mul (hu 1))).sub contDiff_const
  · exact hu 1

end VTOLDynamics

/-! ### 2. Configuration Flat Output and Adapted Tangent-Bundle Coordinates -/

section VTOLAdaptedCoords

/-- Configuration flat output `φ(x, z, θ) = (x - ε sin θ, z + ε cos θ)` of the planar VTOL
aircraft. -/
noncomputable def vtolFlatOutput (ε : ℝ) (q : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then q 0 - ε * Real.sin (q 2) else q 1 + ε * Real.cos (q 2)

lemma vtolFlatOutput_def (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolFlatOutput ε q =
      fun j ↦ if j = 0 then q 0 - ε * Real.sin (q 2) else q 1 + ε * Real.cos (q 2) := rfl

@[simp, grind =] theorem vtolFlatOutput_zero (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolFlatOutput ε q 0 = q 0 - ε * Real.sin (q 2) := rfl

@[simp, grind =] theorem vtolFlatOutput_one (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolFlatOutput ε q 1 = q 1 + ε * Real.cos (q 2) := rfl

/-- Adapted configuration transformation `(q̄¹, q̄², q̄³) = (x - ε sin θ, z + ε cos θ, θ)` placing
the flat output in the first two coordinates. -/
noncomputable def vtolAdaptedConfig (ε : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  adaptedConfigMap (vtolFlatOutput ε) (fun x ↦ x 2) q

lemma vtolAdaptedConfig_def (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolAdaptedConfig ε q = adaptedConfigMap (vtolFlatOutput ε) (fun x ↦ x 2) q := rfl

@[simp, grind =] theorem vtolAdaptedConfig_zero (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolAdaptedConfig ε q 0 = q 0 - ε * Real.sin (q 2) := rfl

@[simp, grind =] theorem vtolAdaptedConfig_one (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolAdaptedConfig ε q 1 = q 1 + ε * Real.cos (q 2) := rfl

@[simp, grind =] theorem vtolAdaptedConfig_two (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolAdaptedConfig ε q 2 = q 2 := rfl

/-- Explicit global inverse `(y¹, y², θ) ↦ (y¹ + ε sin θ, y² - ε cos θ, θ)` of
`vtolAdaptedConfig ε`. -/
noncomputable def vtolAdaptedConfigInv (ε : ℝ) (qBar : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![qBar 0 + ε * Real.sin (qBar 2), qBar 1 - ε * Real.cos (qBar 2), qBar 2]

lemma vtolAdaptedConfigInv_def (ε : ℝ) (qBar : Fin 3 → ℝ) :
    vtolAdaptedConfigInv ε qBar =
      ![qBar 0 + ε * Real.sin (qBar 2), qBar 1 - ε * Real.cos (qBar 2), qBar 2] := rfl

@[simp, grind =] theorem vtolAdaptedConfigInv_zero (ε : ℝ) (qBar : Fin 3 → ℝ) :
    vtolAdaptedConfigInv ε qBar 0 = qBar 0 + ε * Real.sin (qBar 2) := rfl

@[simp, grind =] theorem vtolAdaptedConfigInv_one (ε : ℝ) (qBar : Fin 3 → ℝ) :
    vtolAdaptedConfigInv ε qBar 1 = qBar 1 - ε * Real.cos (qBar 2) := rfl

@[simp, grind =] theorem vtolAdaptedConfigInv_two (ε : ℝ) (qBar : Fin 3 → ℝ) :
    vtolAdaptedConfigInv ε qBar 2 = qBar 2 := rfl

@[simp] theorem vtolAdaptedConfigInv_left (ε : ℝ) (q : Fin 3 → ℝ) :
    vtolAdaptedConfigInv ε (vtolAdaptedConfig ε q) = q := by
  ext i; fin_cases i <;> simp

@[simp] theorem vtolAdaptedConfigInv_right (ε : ℝ) (qBar : Fin 3 → ℝ) :
    vtolAdaptedConfig ε (vtolAdaptedConfigInv ε qBar) = qBar := by
  ext i; fin_cases i <;> simp

/-- Smoothness (`C^∞`) of the configuration flat output `vtolFlatOutput ε`. -/
theorem contDiff_vtolFlatOutput (ε : ℝ) : ContDiff ℝ ∞ (vtolFlatOutput ε) := by
  rw [contDiff_pi]; intro j
  let pr (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  fin_cases j
  · exact (pr 0).contDiff.sub (contDiff_const.mul (pr 2).contDiff.sin)
  · exact (pr 1).contDiff.add (contDiff_const.mul (pr 2).contDiff.cos)

/-- Smoothness (`C^∞`) of the adapted configuration transformation `vtolAdaptedConfig ε`. -/
theorem contDiff_vtolAdaptedConfig (ε : ℝ) : ContDiff ℝ ∞ (vtolAdaptedConfig ε) := by
  rw [contDiff_pi]; intro i
  let pr (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  fin_cases i
  · exact (pr 0).contDiff.sub (contDiff_const.mul (pr 2).contDiff.sin)
  · exact (pr 1).contDiff.add (contDiff_const.mul (pr 2).contDiff.cos)
  · exact (pr 2).contDiff

/-- Smoothness (`C^∞`) of the inverse adapted configuration map `vtolAdaptedConfigInv ε`. -/
theorem contDiff_vtolAdaptedConfigInv (ε : ℝ) : ContDiff ℝ ∞ (vtolAdaptedConfigInv ε) := by
  rw [contDiff_pi]; intro i
  let pr (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  fin_cases i
  · exact (pr 0).contDiff.add (contDiff_const.mul (pr 2).contDiff.sin)
  · exact (pr 1).contDiff.sub (contDiff_const.mul (pr 2).contDiff.cos)
  · exact (pr 2).contDiff

/-- Exact `3 × 3` coordinate Jacobian matrix of `vtolAdaptedConfig ε` at `q`. -/
theorem coordJacobian_vtolAdaptedConfig (ε : ℝ) (q : Fin 3 → ℝ) :
    AdjointSensitivity.coordJacobian (vtolAdaptedConfig ε) q =
      !![1, 0, -ε * Real.cos (q 2);
         0, 1, -ε * Real.sin (q 2);
         0, 0, 1] := by
  let pr (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  have hd0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ vtolAdaptedConfig ε x 0)
      (pr 0 - (ε * Real.cos (q 2)) • pr 2) q := by
    refine ((pr 0).hasFDerivAt.sub (((pr 2).hasFDerivAt.sin).const_mul ε)).congr_fderiv ?_
    ext v; simp [pr, mul_assoc]
  have hd1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ vtolAdaptedConfig ε x 1)
      (pr 1 - (ε * Real.sin (q 2)) • pr 2) q := by
    refine ((pr 1).hasFDerivAt.add (((pr 2).hasFDerivAt.cos).const_mul ε)).congr_fderiv ?_
    ext v; simp [pr]; ring
  have hd2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ vtolAdaptedConfig ε x 2) (pr 2) q :=
    (pr 2).hasFDerivAt
  ext i j
  rw [AdjointSensitivity.coordJacobian_apply]
  fin_cases i
  · change fderiv ℝ (fun x ↦ vtolAdaptedConfig ε x 0) q (Pi.single j 1) = _
    rw [hd0.fderiv]; fin_cases j <;> simp [pr]
  · change fderiv ℝ (fun x ↦ vtolAdaptedConfig ε x 1) q (Pi.single j 1) = _
    rw [hd1.fderiv]; fin_cases j <;> simp [pr]
  · change fderiv ℝ (fun x ↦ vtolAdaptedConfig ε x 2) q (Pi.single j 1) = _
    rw [hd2.fderiv]; fin_cases j <;> simp [pr]

/-- The configuration Jacobian `coordJacobian (vtolAdaptedConfig ε) q` has determinant `1`
everywhere. -/
@[simp] theorem det_coordJacobian_vtolAdaptedConfig (ε : ℝ) (q : Fin 3 → ℝ) :
    (AdjointSensitivity.coordJacobian (vtolAdaptedConfig ε) q).det = 1 := by
  rw [coordJacobian_vtolAdaptedConfig, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_three, Matrix.det_fin_two]

/-- The configuration Jacobian `coordJacobian (vtolAdaptedConfig ε) q` is invertible everywhere. -/
theorem isUnit_coordJacobian_vtolAdaptedConfig (ε : ℝ) (q : Fin 3 → ℝ) :
    IsUnit (AdjointSensitivity.coordJacobian (vtolAdaptedConfig ε) q) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_coordJacobian_vtolAdaptedConfig]
  exact isUnit_one

/-- Explicit form of the induced tangent-bundle state transformation:
`(q, v) ↦ ((x - ε sin θ, z + ε cos θ, θ), (v_x - ε ω cos θ, v_z - ε ω sin θ, ω))`. -/
theorem tangentStateMap_vtolAdaptedConfig (ε : ℝ) (q v : Fin 3 → ℝ) :
    tangentStateMap (vtolAdaptedConfig ε) (q, v) =
      (![q 0 - ε * Real.sin (q 2), q 1 + ε * Real.cos (q 2), q 2],
       ![v 0 - ε * v 2 * Real.cos (q 2), v 1 - ε * v 2 * Real.sin (q 2), v 2]) := by
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i <;> rfl
  · ext i
    rw [tangentStateMap_snd, coordJacobian_vtolAdaptedConfig]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end VTOLAdaptedCoords

/-! ### 3. Explicit Flat Parameterization (`R = (4, 4)`) -/

section VTOLFlatParam

/-- Pitch-angle parameterization `θ(Y) = -arctan(y¹_{[2]} / (y²_{[2]} + 1))` on
`JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))`. -/
noncomputable def vtolParamTheta (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) : ℝ :=
  -Real.arctan
    (Y ⟨0, 2, Nat.zero_le _, le_rfl⟩ / (Y ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1))

lemma vtolParamTheta_def (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolParamTheta Y =
      -Real.arctan
        (Y ⟨0, 2, Nat.zero_le _, le_rfl⟩ / (Y ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1)) := rfl

/-- Explicit flat parameterization `F_q(y¹, y¹_{[2]}, y², y²_{[2]})` of the planar VTOL
configuration `q = (x, z, θ)`. -/
noncomputable def vtolParamQ (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) : Fin 3 → ℝ :=
  ![Y ⟨0, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩ +
      ε * Real.sin (vtolParamTheta Y),
    Y ⟨1, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩ -
      ε * Real.cos (vtolParamTheta Y),
    vtolParamTheta Y]

lemma vtolParamQ_def (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolParamQ ε Y =
      ![Y ⟨0, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩ +
          ε * Real.sin (vtolParamTheta Y),
        Y ⟨1, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩ -
          ε * Real.cos (vtolParamTheta Y),
        vtolParamTheta Y] := rfl

@[simp, grind =] theorem vtolParamQ_zero (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolParamQ ε Y 0 =
      Y ⟨0, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩ +
        ε * Real.sin (vtolParamTheta Y) := rfl

@[simp, grind =] theorem vtolParamQ_one (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolParamQ ε Y 1 =
      Y ⟨1, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩ -
        ε * Real.cos (vtolParamTheta Y) := rfl

@[simp, grind =] theorem vtolParamQ_two (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolParamQ ε Y 2 = vtolParamTheta Y := rfl

/-- Flat velocity parameterization `F_v = D_t F_q` on `JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ))`. -/
noncomputable def vtolParamV (ε : ℝ) : JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ)) → (Fin 3 → ℝ) :=
  jetTotalDeriv (vtolParamQ ε)

lemma vtolParamV_def (ε : ℝ) : vtolParamV ε = jetTotalDeriv (vtolParamQ ε) := rfl

/-- Flat control-input parameterization `F_u` on `JetSpace 0 (fun _ : Fin 2 ↦ (4 : ℤ))` with
multi-index `R = (4, 4)`. -/
noncomputable def vtolParamU (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (4 : ℤ))) : Fin 2 → ℝ :=
  let Y₂ : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ)) :=
    jetRestrict le_rfl (fun _ ↦ (by decide : (2 : ℤ) ≤ 4)) Y
  let Y₃ : JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ)) :=
    jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (3 : ℤ))) Y
  ![(Y ⟨1, 2, Nat.zero_le _, (by decide : ((2 : ℕ) : ℤ) ≤ 4)⟩ + 1) /
      Real.cos (vtolParamTheta Y₂) +
      ε * (vtolParamV ε Y₃ 2) ^ 2,
    jetTotalDeriv (vtolParamV ε) Y 2]

lemma vtolParamU_def (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (4 : ℤ))) :
    vtolParamU ε Y =
      let Y₂ : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ)) :=
        jetRestrict le_rfl (fun _ ↦ (by decide : (2 : ℤ) ≤ 4)) Y
      let Y₃ : JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ)) :=
        jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (3 : ℤ))) Y
      ![(Y ⟨1, 2, Nat.zero_le _, (by decide : ((2 : ℕ) : ℤ) ≤ 4)⟩ + 1) /
          Real.cos (vtolParamTheta Y₂) +
          ε * (vtolParamV ε Y₃ 2) ^ 2,
        jetTotalDeriv (vtolParamV ε) Y 2] := rfl

@[simp, grind =] theorem vtolParamU_zero (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (4 : ℤ))) :
    vtolParamU ε Y 0 =
      (Y ⟨1, 2, Nat.zero_le _, (by decide : ((2 : ℕ) : ℤ) ≤ 4)⟩ + 1) /
        Real.cos (vtolParamTheta (jetRestrict le_rfl (fun _ ↦ (by decide : (2 : ℤ) ≤ 4)) Y)) +
      ε * (vtolParamV ε
        (jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (3 : ℤ))) Y) 2) ^ 2 := rfl

@[simp, grind =] theorem vtolParamU_one (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (4 : ℤ))) :
    vtolParamU ε Y 1 = jetTotalDeriv (vtolParamV ε) Y 2 := rfl

/-- Evaluating the flat output `vtolFlatOutput ε` on `vtolParamQ ε Y` recovers `(y¹, y²)`
unconditionally. -/
@[simp] theorem vtolFlatOutput_vtolParamQ (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolFlatOutput ε (vtolParamQ ε Y) =
      fun j ↦ Y ⟨j, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩ := by
  ext j; fin_cases j <;> simp

/-- Evaluating the adapted configuration coordinates `vtolAdaptedConfig ε` on `vtolParamQ ε Y`
yields `(y¹, y², θ(Y))` independently of `ε`. -/
@[simp] theorem vtolAdaptedConfig_vtolParamQ (ε : ℝ)
    (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolAdaptedConfig ε (vtolParamQ ε Y) =
      ![Y ⟨0, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩,
        Y ⟨1, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩,
        vtolParamTheta Y] := by
  ext i; fin_cases i <;> simp

@[simp] theorem vtolParamTheta_parityFlipJet (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolParamTheta (parityFlipJet Y) = vtolParamTheta Y := by
  simp [vtolParamTheta_def]

@[simp] theorem vtolParamQ_parityFlipJet (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))) :
    vtolParamQ ε (parityFlipJet Y) = vtolParamQ ε Y := by
  ext i; fin_cases i <;> simp

@[simp] theorem vtolParamTheta_equilibrium (y_s : Fin 2 → ℝ) :
    vtolParamTheta (equilibriumJet (B := fun _ : Fin 2 ↦ (2 : ℤ)) y_s) = 0 := by
  simp [vtolParamTheta_def]

@[simp] theorem vtolParamQ_equilibrium (ε : ℝ) (y_s : Fin 2 → ℝ) :
    vtolParamQ ε (equilibriumJet (B := fun _ : Fin 2 ↦ (2 : ℤ)) y_s) = ![y_s 0, y_s 1 - ε, 0] := by
  ext i; fin_cases i <;> simp

@[simp] theorem vtolParamV_equilibrium (ε : ℝ) (y_s : Fin 2 → ℝ) :
    vtolParamV ε (equilibriumJet (B := fun _ : Fin 2 ↦ (3 : ℤ)) y_s) = 0 := by
  ext i; rw [vtolParamV_def, jetTotalDeriv_apply, jetShiftCLM_equilibriumJet, map_zero]; rfl

@[simp] theorem vtolParamU_equilibrium (ε : ℝ) (y_s : Fin 2 → ℝ) :
    vtolParamU ε (equilibriumJet (B := fun _ : Fin 2 ↦ (4 : ℤ)) y_s) = ![1, 0] := by
  ext j; fin_cases j
  · change vtolParamU ε (equilibriumJet y_s) 0 = 1
    rw [vtolParamU_zero, jetRestrict_equilibriumJet, jetRestrict_equilibriumJet,
      vtolParamTheta_equilibrium, vtolParamV_equilibrium]; simp
  · change vtolParamU ε (equilibriumJet y_s) 1 = 0
    rw [vtolParamU_one, jetTotalDeriv_apply, jetShiftCLM_equilibriumJet, map_zero]

/-- Smoothness (`C^∞`) of `vtolParamTheta` at every jet point `Y` with `Y(1, 2) + 1 ≠ 0`. -/
theorem contDiffAt_vtolParamTheta {Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))}
    (hY : Y ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1 ≠ 0) :
    ContDiffAt ℝ ∞ vtolParamTheta Y := by
  let B₂ : Fin 2 → ℤ := fun _ ↦ 2
  let pr (p : JetIdx 0 B₂) : JetSpace 0 B₂ →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p
  exact (((pr ⟨0, 2, Nat.zero_le _, le_rfl⟩).contDiff (n := ∞)).contDiffAt.div
    ((((pr ⟨1, 2, Nat.zero_le _, le_rfl⟩).contDiff (n := ∞)).add
      (contDiff_const (n := ∞))).contDiffAt) hY).arctan.neg

/-- Smoothness (`C^∞`) of `vtolParamQ ε` at every jet point `Y` with `Y(1, 2) + 1 ≠ 0`. -/
theorem contDiffAt_vtolParamQ (ε : ℝ) {Y : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))}
    (hY : Y ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1 ≠ 0) :
    ContDiffAt ℝ ∞ (vtolParamQ ε) Y := by
  let B₂ : Fin 2 → ℤ := fun _ ↦ 2
  let pr (p : JetIdx 0 B₂) : JetSpace 0 B₂ →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p
  have hθ := contDiffAt_vtolParamTheta hY
  rw [contDiffAt_pi]; intro i
  fin_cases i
  · exact ((pr ⟨0, 0, Nat.zero_le _, by decide⟩).contDiff (n := ∞)).contDiffAt.add
      ((contDiff_const (n := ∞)).contDiffAt.mul hθ.sin)
  · exact ((pr ⟨1, 0, Nat.zero_le _, by decide⟩).contDiff (n := ∞)).contDiffAt.sub
      ((contDiff_const (n := ∞)).contDiffAt.mul hθ.cos)
  · exact hθ

/-- Smoothness (`C^∞`) of `vtolParamV ε` at every jet point `Y` with `Y(1, 2) + 1 ≠ 0`. -/
theorem contDiffAt_vtolParamV (ε : ℝ) {Y : JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ))}
    (hY : Y ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 ≠ 0) :
    ContDiffAt ℝ ∞ (vtolParamV ε) Y := by
  have hq : ContDiffAt ℝ ∞ (vtolParamQ ε)
      (jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (2 : ℤ))) Y) :=
    contDiffAt_vtolParamQ ε hY
  exact contDiffAt_jetTotalDeriv (B := fun _ : Fin 2 ↦ (2 : ℤ)) (by simpa using hq)

/-- Smoothness (`C^∞`) of `vtolParamU ε` at every jet point `Y` with `Y(1, 2) + 1 ≠ 0`. -/
theorem contDiffAt_vtolParamU (ε : ℝ) {Y : JetSpace 0 (fun _ : Fin 2 ↦ (4 : ℤ))}
    (hY : Y ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 ≠ 0) :
    ContDiffAt ℝ ∞ (vtolParamU ε) Y := by
  let B₄ : Fin 2 → ℤ := fun _ ↦ 4
  let R₂ : JetSpace 0 B₄ →L[ℝ] JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ)) :=
    jetRestrict le_rfl (fun _ ↦ (by decide : (2 : ℤ) ≤ 4))
  let R₃ : JetSpace 0 B₄ →L[ℝ] JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ)) :=
    jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (3 : ℤ)))
  have hθ : ContDiffAt ℝ ∞ (fun Z : JetSpace 0 B₄ ↦ vtolParamTheta (R₂ Z)) Y :=
    (contDiffAt_vtolParamTheta hY).comp Y R₂.contDiff.contDiffAt
  have hv : ContDiffAt ℝ ∞ (vtolParamV ε) (R₃ Y) := contDiffAt_vtolParamV ε hY
  have hv_comp : ContDiffAt ℝ ∞ (fun Z : JetSpace 0 B₄ ↦ vtolParamV ε (R₃ Z) 2) Y :=
    ((contDiffAt_pi.mp hv) 2).comp Y R₃.contDiff.contDiffAt
  have hcos_ne : Real.cos (vtolParamTheta (R₂ Y)) ≠ 0 := by
    rw [vtolParamTheta_def, Real.cos_neg]; exact (Real.cos_arctan_pos _).ne'
  rw [contDiffAt_pi]; intro j
  fin_cases j
  · exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 B₄ ↦ ℝ)
      ⟨1, 2, Nat.zero_le _, by decide⟩).contDiff (n := ∞)).contDiffAt.add
        (contDiff_const (n := ∞)).contDiffAt).div hθ.cos hcos_ne).add
      ((contDiff_const (n := ∞)).contDiffAt.mul (hv_comp.pow 2))
  · exact (contDiffAt_pi.mp (contDiffAt_jetTotalDeriv (B := fun _ : Fin 2 ↦ (3 : ℤ))
      (by simpa using hv))) 2

/-- **Flat Parameterization Trajectory Theorem**: along any smooth output curve
`y : ℝ → Fin 2 → ℝ` satisfying `iteratedDeriv 2 (fun s ↦ y s 1) t + 1 > 0`, the parameterized
curves `q(s) = vtolParamQ ε (jetProlong 0 2 y s)`, `v(s) = vtolParamV ε (jetProlong 0 3 y s)`,
and `u(s) = vtolParamU ε (jetProlong 0 4 y s)` satisfy the planar VTOL state-space equations
`HasDerivAt q (v t) t` and `HasDerivAt v (vtolAccel ε (q t) (v t) (u t)) t`. -/
theorem vtolParam_satisfies_dynamics (ε : ℝ) {y : ℝ → Fin 2 → ℝ} (hy : ContDiff ℝ ∞ y) {t : ℝ}
    (ht : iteratedDeriv 2 (fun s ↦ y s 1) t + 1 > 0) :
    HasDerivAt (fun s ↦ vtolParamQ ε (jetProlong 0 (fun _ : Fin 2 ↦ (2 : ℤ)) y s))
        (vtolParamV ε (jetProlong 0 (fun _ : Fin 2 ↦ (3 : ℤ)) y t)) t ∧
      HasDerivAt (fun s ↦ vtolParamV ε (jetProlong 0 (fun _ : Fin 2 ↦ (3 : ℤ)) y s))
        (vtolAccel ε
          (vtolParamQ ε (jetProlong 0 (fun _ : Fin 2 ↦ (2 : ℤ)) y t))
          (vtolParamV ε (jetProlong 0 (fun _ : Fin 2 ↦ (3 : ℤ)) y t))
          (vtolParamU ε (jetProlong 0 (fun _ : Fin 2 ↦ (4 : ℤ)) y t))) t := by
  let B₂ : Fin 2 → ℤ := fun _ ↦ 2
  let B₃ : Fin 2 → ℤ := fun _ ↦ 3
  let B₄ : Fin 2 → ℤ := fun _ ↦ 4
  let q : ℝ → Fin 3 → ℝ := fun s ↦ vtolParamQ ε (jetProlong 0 B₂ y s)
  let v : ℝ → Fin 3 → ℝ := fun s ↦ vtolParamV ε (jetProlong 0 B₃ y s)
  let u : Fin 2 → ℝ := vtolParamU ε (jetProlong 0 B₄ y t)
  have hq_hd : HasDerivAt q (v t) t :=
    hasDerivAt_comp_jetProlong (B := B₂) hy
      ((contDiffAt_vtolParamQ ε (by simpa [B₂] using ht.ne')).differentiableAt (by simp))
  have hv_hd : HasDerivAt v (jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t)) t :=
    hasDerivAt_comp_jetProlong (B := B₃) hy
      ((contDiffAt_vtolParamV ε (by simpa [B₃] using ht.ne')).differentiableAt (by simp))
  refine ⟨hq_hd, ?_⟩
  have hy_d2 : ∀ j : Fin 2, HasDerivAt (deriv (fun r ↦ y r j))
      (iteratedDeriv 2 (fun r ↦ y r j) t) t := fun j ↦ by
    have hdiff : DifferentiableAt ℝ (deriv (fun r ↦ y r j)) t := by
      rw [← iteratedDeriv_one]
      exact ((((contDiff_pi.mp hy) j).of_le (by simp)).differentiable_iteratedDeriv' 1) t
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hdiff.hasDerivAt
  have hnhds : ∀ᶠ s in 𝓝 t, iteratedDeriv 2 (fun r ↦ y r 1) s + 1 > 0 := by
    have hc : Continuous (fun s ↦ iteratedDeriv 2 (fun r ↦ y r 1) s + 1) :=
      (((contDiff_pi.mp hy) 1).continuous_iteratedDeriv 2 (by simp)).add continuous_const
    exact (isOpen_lt continuous_const hc).mem_nhds ht
  have hq_nhds : ∀ᶠ s in 𝓝 t, HasDerivAt q (v s) s :=
    Filter.Eventually.mono hnhds fun s hs ↦
      hasDerivAt_comp_jetProlong (B := B₂) hy
        ((contDiffAt_vtolParamQ ε (by simpa [B₂] using hs.ne')).differentiableAt (by simp))
  have hflat0 : ∀ s, q s 0 - ε * Real.sin (q s 2) = y s 0 := fun s ↦
    congr_fun (vtolFlatOutput_vtolParamQ ε (jetProlong 0 B₂ y s)) 0
  have hflat1 : ∀ s, q s 1 + ε * Real.cos (q s 2) = y s 1 := fun s ↦
    congr_fun (vtolFlatOutput_vtolParamQ ε (jetProlong 0 B₂ y s)) 1
  have hv_pi : ∀ i : Fin 3, HasDerivAt (fun s ↦ v s i)
      (jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t) i) t := hasDerivAt_pi.mp hv_hd
  have hq_pi_nhds : ∀ᶠ s in 𝓝 t, ∀ i : Fin 3, HasDerivAt (fun r ↦ q r i) (v s i) s :=
    Filter.Eventually.mono hq_nhds fun s hs ↦ hasDerivAt_pi.mp hs
  have hev_d0 : (fun s ↦ v s 0 - ε * Real.cos (q s 2) * v s 2) =ᶠ[𝓝 t] deriv (fun r ↦ y r 0) :=
    Filter.Eventually.mono hq_pi_nhds fun s hqs ↦ by
      have hd := ((hqs 0).sub (((hqs 2).sin).const_mul ε)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (hflat0 r).symm)
      rw [hd.deriv]; ring
  have hev_d1 : (fun s ↦ v s 1 - ε * Real.sin (q s 2) * v s 2) =ᶠ[𝓝 t] deriv (fun r ↦ y r 1) :=
    Filter.Eventually.mono hq_pi_nhds fun s hqs ↦ by
      have hd := ((hqs 1).add (((hqs 2).cos).const_mul ε)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (hflat1 r).symm)
      rw [hd.deriv]; ring
  have hqt_pi : ∀ i : Fin 3, HasDerivAt (fun r ↦ q r i) (v t i) t := hasDerivAt_pi.mp hq_hd
  have hd2_0 : jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t) 0 -
      (ε * (-Real.sin (q t 2) * v t 2) * v t 2 +
        ε * Real.cos (q t 2) * jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t) 2) =
      iteratedDeriv 2 (fun r ↦ y r 0) t := by
    have hd := (hv_pi 0).sub ((((hqt_pi 2).cos).const_mul ε).mul (hv_pi 2))
    exact hd.unique ((hy_d2 0).congr_of_eventuallyEq hev_d0)
  have hd2_1 : jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t) 1 -
      (ε * (Real.cos (q t 2) * v t 2) * v t 2 +
        ε * Real.sin (q t 2) * jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t) 2) =
      iteratedDeriv 2 (fun r ↦ y r 1) t := by
    have hd := (hv_pi 1).sub ((((hqt_pi 2).sin).const_mul ε).mul (hv_pi 2))
    exact hd.unique ((hy_d2 1).congr_of_eventuallyEq hev_d1)
  have hθ_eq : q t 2 =
      -Real.arctan (iteratedDeriv 2 (fun r ↦ y r 0) t /
        (iteratedDeriv 2 (fun r ↦ y r 1) t + 1)) := rfl
  have hcos_pos : 0 < Real.cos (q t 2) := by
    rw [hθ_eq, Real.cos_neg]; exact Real.cos_arctan_pos _
  have hsin_eq : Real.sin (q t 2) =
      -(iteratedDeriv 2 (fun r ↦ y r 0) t / (iteratedDeriv 2 (fun r ↦ y r 1) t + 1)) *
        Real.cos (q t 2) := by
    have htan : Real.tan (q t 2) =
        -(iteratedDeriv 2 (fun r ↦ y r 0) t / (iteratedDeriv 2 (fun r ↦ y r 1) t + 1)) := by
      rw [hθ_eq, Real.tan_neg, Real.tan_arctan]
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have hu0 : u 0 =
      (iteratedDeriv 2 (fun r ↦ y r 1) t + 1) / Real.cos (q t 2) + ε * (v t 2) ^ 2 := rfl
  have hu1 : u 1 = jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t) 2 := rfl
  refine hv_hd.congr_deriv ?_
  ext i; fin_cases i
  · change jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t) 0 = vtolAccel ε (q t) (v t) u 0
    rw [vtolAccel_zero, hu0, hu1, hsin_eq]
    rw [hsin_eq] at hd2_0
    have h1 : iteratedDeriv 2 (fun r ↦ y r 1) t + 1 ≠ 0 := ht.ne'
    have h2 : Real.cos (q t 2) ≠ 0 := hcos_pos.ne'
    field_simp [h1, h2] at hd2_0 ⊢; linarith
  · change jetTotalDeriv (vtolParamV ε) (jetProlong 0 B₄ y t) 1 = vtolAccel ε (q t) (v t) u 1
    rw [vtolAccel_one, hu0, hu1]
    have h2 : Real.cos (q t 2) ≠ 0 := hcos_pos.ne'
    field_simp [h2]; linarith [hd2_1]
  · rfl

/-- Pointwise jet-space dynamics compatibility: at every jet `Y` with `Y(1, 2) + 1 > 0`, the total
time derivative `jetTotalDeriv (vtolParamV ε) Y` equals `vtolAccel ε (F_q Y) (F_v Y) (F_u Y)`. -/
theorem jetTotalDeriv_vtolParamV_eq_vtolAccel (ε : ℝ)
    {Y : JetSpace 0 (fun _ : Fin 2 ↦ (4 : ℤ))}
    (hY : Y ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0) :
    jetTotalDeriv (vtolParamV ε) Y =
      vtolAccel ε
        (vtolParamQ ε (jetRestrict le_rfl (fun _ ↦ (by decide : (2 : ℤ) ≤ 4)) Y))
        (vtolParamV ε (jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (3 : ℤ))) Y))
        (vtolParamU ε Y) := by
  let y := jetPolyCurve (fun _ : Fin 2 ↦ 4) Y
  have hy : ContDiff ℝ ∞ y := contDiff_jetPolyCurve _ Y
  have hP4 : jetProlong 0 (fun _ : Fin 2 ↦ (4 : ℤ)) y 0 = Y :=
    jetProlong_jetPolyCurve_zero (fun _ : Fin 2 ↦ 4) Y
  have hP2 : jetProlong 0 (fun _ : Fin 2 ↦ (2 : ℤ)) y 0 =
      jetRestrict le_rfl (fun _ ↦ (by decide : (2 : ℤ) ≤ 4)) Y := by
    ext p; rw [← hP4]; rfl
  have hP3 : jetProlong 0 (fun _ : Fin 2 ↦ (3 : ℤ)) y 0 =
      jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (3 : ℤ))) Y := by
    ext p; rw [← hP4]; rfl
  have ht : iteratedDeriv 2 (fun s ↦ y s 1) 0 + 1 > 0 := by
    simpa [y, jetProlong_apply] using
      show jetProlong 0 (fun _ : Fin 2 ↦ (4 : ℤ)) y 0 ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0 by
        rwa [hP4]
  have h1 := (vtolParam_satisfies_dynamics ε hy ht).2
  have h2 := hasDerivAt_comp_jetProlong (B := fun _ : Fin 2 ↦ (3 : ℤ)) hy
    ((contDiffAt_vtolParamV ε (by rw [hP3]; exact hY.ne')).differentiableAt (by simp))
  have heq := h2.unique h1
  change jetTotalDeriv (vtolParamV ε) (jetProlong 0 (fun _ : Fin 2 ↦ (4 : ℤ)) y 0) = _ at heq
  rwa [hP4, hP2, hP3] at heq

end VTOLFlatParam

/-! ### 4. Equilibrium `6 × 8` Jacobian and Multi-Index Selection `κ₁ = (4, 2)` -/

section VTOLEquilibriumJacobian

/-- Transformed state-space parameterization `(F_{q̄}, F_{v̄}) : JetSpace 0 3 → (Fin 6 → ℝ)`
obtained by composing `(vtolParamQ ε, vtolParamV ε)` with `packedTangentStateMap
(vtolAdaptedConfig ε)`. -/
noncomputable def vtolAdaptedParamState (ε : ℝ)
    (Y : JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ))) : Fin 6 → ℝ :=
  packedTangentStateMap (vtolAdaptedConfig ε)
    (packStateEquiv 3
      (vtolParamQ ε (jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (2 : ℤ))) Y),
       vtolParamV ε Y))

lemma vtolAdaptedParamState_def (ε : ℝ) (Y : JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ))) :
    vtolAdaptedParamState ε Y =
      packedTangentStateMap (vtolAdaptedConfig ε)
        (packStateEquiv 3
          (vtolParamQ ε (jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (2 : ℤ))) Y),
           vtolParamV ε Y)) := rfl

/-- Exact entries of the `6 × 8` equilibrium Jacobian matrix of
`(F_{q̄}, F_{v̄})` at `(y_s, 0, …, 0)`. -/
def vtolEquilibriumJacobianEntry (r : Fin 6)
    (p : JetIdx 0 (fun _ : Fin 2 ↦ (3 : ℤ))) : ℝ :=
  match r.1, p.comp.1, p.order with
  | 0, 0, 0 => 1
  | 1, 1, 0 => 1
  | 2, 0, 2 => -1
  | 3, 0, 1 => 1
  | 4, 1, 1 => 1
  | 5, 0, 3 => -1
  | _, _, _ => 0

lemma vtolEquilibriumJacobianEntry_def (r : Fin 6)
    (p : JetIdx 0 (fun _ : Fin 2 ↦ (3 : ℤ))) :
    vtolEquilibriumJacobianEntry r p =
      match r.1, p.comp.1, p.order with
      | 0, 0, 0 => 1
      | 1, 1, 0 => 1
      | 2, 0, 2 => -1
      | 3, 0, 1 => 1
      | 4, 1, 1 => 1
      | 5, 0, 3 => -1
      | _, _, _ => 0 := rfl

private lemma vtolAdaptedParamState_eq_pair (ε : ℝ)
    {Y : JetSpace 0 (fun _ : Fin 2 ↦ (3 : ℤ))}
    (hY : (jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (2 : ℤ))) Y)
      ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1 ≠ 0) :
    vtolAdaptedParamState ε Y =
      packStateEquiv 3
        ((vtolAdaptedConfig ε ∘ vtolParamQ ε)
          (jetRestrict le_rfl (le_add_one_jetBound (fun _ : Fin 2 ↦ (2 : ℤ))) Y),
         jetTotalDeriv (vtolAdaptedConfig ε ∘ vtolParamQ ε) Y) := by
  let B₂ : Fin 2 → ℤ := fun _ ↦ 2
  let Y₂ : JetSpace 0 B₂ := jetRestrict le_rfl (le_add_one_jetBound B₂) Y
  have hF : DifferentiableAt ℝ (vtolParamQ ε) Y₂ :=
    (contDiffAt_vtolParamQ ε hY).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (vtolAdaptedConfig ε) (vtolParamQ ε Y₂) :=
    ((contDiff_vtolAdaptedConfig ε).differentiable (by simp)) (vtolParamQ ε Y₂)
  rw [vtolAdaptedParamState_def, packedTangentStateMap_def,
    (packStateEquiv 3).symm_apply_apply _, vtolParamV_def,
    ← tangentStateMap_jetTotalDeriv (B := B₂) hF hg]

/-- **Equilibrium `6 × 8` Jacobian Theorem**: at any equilibrium jet
`equilibriumJet y_s`, every entry of the `6 × 8` coordinate Jacobian of `(F_{q̄}, F_{v̄})` agrees
with `vtolEquilibriumJacobianEntry`. -/
theorem coordJacobian_vtolAdaptedParamState_equilibrium (ε : ℝ) (y_s : Fin 2 → ℝ)
    (r : Fin 6) (p : JetIdx 0 (fun _ : Fin 2 ↦ (3 : ℤ))) :
    AdjointSensitivity.coordJacobian (vtolAdaptedParamState ε)
        (equilibriumJet (B := fun _ : Fin 2 ↦ (3 : ℤ)) y_s) r p =
      vtolEquilibriumJacobianEntry r p := by
  let B₂ : Fin 2 → ℤ := fun _ ↦ 2
  let B₃ : Fin 2 → ℤ := fun _ ↦ 3
  let R : JetSpace 0 B₃ →L[ℝ] JetSpace 0 B₂ := jetRestrict le_rfl (le_add_one_jetBound B₂)
  let Y_eq : JetSpace 0 B₃ := equilibriumJet y_s
  let Z_eq : JetSpace 0 B₂ := equilibriumJet y_s
  let FqBar : JetSpace 0 B₂ → (Fin 3 → ℝ) := vtolAdaptedConfig ε ∘ vtolParamQ ε
  have hFqBar_eq : ∀ Z : JetSpace 0 B₂,
      FqBar Z = ![Z ⟨0, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩,
        Z ⟨1, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩, vtolParamTheta Z] := fun Z ↦
    vtolAdaptedConfig_vtolParamQ ε Z
  have hZ_eq : R Y_eq = Z_eq := jetRestrict_equilibriumJet _ y_s
  let U_open : Set (JetSpace 0 B₂) := {Z | Z ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1 ≠ 0}
  have hopen : IsOpen U_open :=
    isOpen_ne.preimage
      ((continuous_apply (⟨1, 2, Nat.zero_le _, le_rfl⟩ : JetIdx 0 B₂)).add continuous_const)
  have hZ_mem : Z_eq ∈ U_open := by simp [U_open, Z_eq]
  have hev : vtolAdaptedParamState ε =ᶠ[𝓝 Y_eq]
      fun Y ↦ packStateEquiv 3 (FqBar (R Y), jetTotalDeriv FqBar Y) := by
    refine Filter.Eventually.mono ((hopen.preimage R.continuous).mem_nhds ?_) fun Y hY ↦
      vtolAdaptedParamState_eq_pair ε hY
    change R Y_eq ∈ U_open; rwa [hZ_eq]
  rw [AdjointSensitivity.coordJacobian_congr hev, AdjointSensitivity.coordJacobian_apply]
  let pr2 (q : JetIdx 0 B₂) : JetSpace 0 B₂ →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q
  let pr3 (q : JetIdx 0 B₃) : JetSpace 0 B₃ →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q
  have hθ_cd : ContDiffAt ℝ 2 vtolParamTheta Z_eq :=
    (contDiffAt_vtolParamTheta hZ_mem).of_le (by simp)
  have hθ_fd : HasFDerivAt vtolParamTheta (-pr2 ⟨0, 2, Nat.zero_le _, le_rfl⟩) Z_eq := by
    have hnum : HasFDerivAt (fun Z : JetSpace 0 B₂ ↦ Z ⟨0, 2, Nat.zero_le _, le_rfl⟩)
        (pr2 ⟨0, 2, Nat.zero_le _, le_rfl⟩) Z_eq := (pr2 _).hasFDerivAt
    have hden : HasFDerivAt (fun Z : JetSpace 0 B₂ ↦ Z ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1)
        (pr2 ⟨1, 2, Nat.zero_le _, le_rfl⟩) Z_eq :=
      ((pr2 ⟨1, 2, Nat.zero_le _, le_rfl⟩).hasFDerivAt).add_const 1
    have hinv := (hasDerivAt_inv (x := Z_eq ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1)
      hZ_mem).comp_hasFDerivAt Z_eq hden
    have hmul := (hnum.mul hinv).arctan.neg
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ by
      simp [vtolParamTheta_def, div_eq_mul_inv])).congr_fderiv ?_
    ext v; simp [Z_eq, pr2]
  have hFqBar2_cd : ContDiffAt ℝ 2 (fun Z ↦ FqBar Z 2) (R Y_eq) := by
    rw [hZ_eq]
    exact hθ_cd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ by
      change (vtolAdaptedConfig ε (vtolParamQ ε Z)) 2 = vtolParamTheta Z; rfl)
  rcases p with ⟨jp, αp, h0p, h3p⟩
  have hαp : αp ≤ 3 := by omega
  fin_cases r <;> dsimp only
  · have hrow : (fun Y : JetSpace 0 B₃ ↦
        packStateEquiv 3 (FqBar (R Y), jetTotalDeriv FqBar Y) ⟨0, by decide⟩) =
        fun Y ↦ pr3 ⟨0, 0, Nat.zero_le _, by decide⟩ Y := funext fun Y ↦ by
      rw [packStateEquiv_apply_of_lt _ (by decide), hFqBar_eq]; rfl
    rw [hrow, ContinuousLinearMap.fderiv]
    fin_cases jp <;> interval_cases αp <;>
      simp [pr3, vtolEquilibriumJacobianEntry_def, JetIdx.ext_iff]
  · have hrow : (fun Y : JetSpace 0 B₃ ↦
        packStateEquiv 3 (FqBar (R Y), jetTotalDeriv FqBar Y) ⟨1, by decide⟩) =
        fun Y ↦ pr3 ⟨1, 0, Nat.zero_le _, by decide⟩ Y := funext fun Y ↦ by
      rw [packStateEquiv_apply_of_lt _ (by decide), hFqBar_eq]; rfl
    rw [hrow, ContinuousLinearMap.fderiv]
    fin_cases jp <;> interval_cases αp <;>
      simp [pr3, vtolEquilibriumJacobianEntry_def, JetIdx.ext_iff]
  · have hrow : (fun Y : JetSpace 0 B₃ ↦
        packStateEquiv 3 (FqBar (R Y), jetTotalDeriv FqBar Y) ⟨2, by decide⟩) =
        fun Y ↦ vtolParamTheta (R Y) := funext fun Y ↦ by
      rw [packStateEquiv_apply_of_lt _ (by decide), hFqBar_eq]; rfl
    have hc : HasFDerivAt (fun Y : JetSpace 0 B₃ ↦ vtolParamTheta (R Y))
        ((-pr2 ⟨0, 2, Nat.zero_le _, le_rfl⟩).comp R) Y_eq := by
      rw [← hZ_eq] at hθ_fd
      exact hθ_fd.comp Y_eq R.hasFDerivAt
    rw [hrow, hc.fderiv]
    fin_cases jp <;> interval_cases αp <;>
      simp [R, pr2, vtolEquilibriumJacobianEntry_def, JetIdx.ext_iff]
  · have hrow : (fun Y : JetSpace 0 B₃ ↦
        packStateEquiv 3 (FqBar (R Y), jetTotalDeriv FqBar Y) ⟨3, by decide⟩) =
        fun Y ↦ pr3 ⟨0, 1, Nat.zero_le _, by decide⟩ Y := funext fun Y ↦ by
      rw [packStateEquiv_apply_of_ge _ (by decide)]
      change jetTotalDeriv FqBar Y 0 = pr3 ⟨0, 1, Nat.zero_le _, by decide⟩ Y
      rw [jetTotalDeriv_apply]
      have h0 : (fun Z : JetSpace 0 B₂ ↦ FqBar Z 0) =
          fun Z ↦ pr2 ⟨0, 0, Nat.zero_le _, by decide⟩ Z := funext fun Z ↦ by
        rw [hFqBar_eq]; rfl
      rw [h0, ContinuousLinearMap.fderiv]; rfl
    rw [hrow, ContinuousLinearMap.fderiv]
    fin_cases jp <;> interval_cases αp <;>
      simp [pr3, vtolEquilibriumJacobianEntry_def, JetIdx.ext_iff]
  · have hrow : (fun Y : JetSpace 0 B₃ ↦
        packStateEquiv 3 (FqBar (R Y), jetTotalDeriv FqBar Y) ⟨4, by decide⟩) =
        fun Y ↦ pr3 ⟨1, 1, Nat.zero_le _, by decide⟩ Y := funext fun Y ↦ by
      rw [packStateEquiv_apply_of_ge _ (by decide)]
      change jetTotalDeriv FqBar Y 1 = pr3 ⟨1, 1, Nat.zero_le _, by decide⟩ Y
      rw [jetTotalDeriv_apply]
      have h1 : (fun Z : JetSpace 0 B₂ ↦ FqBar Z 1) =
          fun Z ↦ pr2 ⟨1, 0, Nat.zero_le _, by decide⟩ Z := funext fun Z ↦ by
        rw [hFqBar_eq]; rfl
      rw [h1, ContinuousLinearMap.fderiv]; rfl
    rw [hrow, ContinuousLinearMap.fderiv]
    fin_cases jp <;> interval_cases αp <;>
      simp [pr3, vtolEquilibriumJacobianEntry_def, JetIdx.ext_iff]
  · have hrow : (fun Y : JetSpace 0 B₃ ↦
        packStateEquiv 3 (FqBar (R Y), jetTotalDeriv FqBar Y) ⟨5, by decide⟩) =
        fun Y ↦ jetTotalDeriv FqBar Y 2 := funext fun Y ↦
      packStateEquiv_apply_of_ge _ (by decide)
    rw [hrow, ← AdjointSensitivity.coordJacobian_apply,
      coordJacobian_jetTotalDeriv_apply (B := B₂) hFqBar2_cd,
      jetShiftCLM_equilibriumJet, map_zero, zero_add, hZ_eq]
    have hf2 : fderiv ℝ (fun Z ↦ FqBar Z 2) Z_eq = -pr2 ⟨0, 2, Nat.zero_le _, le_rfl⟩ := by
      rw [show (fun Z ↦ FqBar Z 2) = vtolParamTheta from funext fun Z ↦ by
        change (vtolAdaptedConfig ε (vtolParamQ ε Z)) 2 = vtolParamTheta Z; rfl]
      exact hθ_fd.fderiv
    rw [hf2]
    fin_cases jp <;> interval_cases αp <;>
      simp [pr2, jetShiftCLM_apply, vtolEquilibriumJacobianEntry_def, JetIdx.ext_iff]

/-- First candidate multi-index `κ₁ = (4, 2)` for the planar VTOL aircraft. -/
def vtolKappa1 : Fin 2 → ℕ := Function.update (fun _ ↦ 2) 0 4

/-- Second candidate multi-index `κ₂ = (2, 4)` for the planar VTOL aircraft. -/
def vtolKappa2 : Fin 2 → ℕ := Function.update (fun _ ↦ 2) 1 4

/-- `6 × #κ` Jacobian submatrix `∂_{y_{[0, κ - 1]}} (F_{q̄}, F_{v̄})` at `equilibriumJet y_s`
for a multi-index `κ : Fin 2 → ℕ` with `κ - 1 ≤ 3`. -/
noncomputable def vtolKappaSubmatrix (ε : ℝ) (y_s : Fin 2 → ℝ) (κ : Fin 2 → ℕ)
    (hκ : ∀ j, (κ j : ℤ) - 1 ≤ 3) :
    Matrix (Fin 6) (JetIdx 0 (fun j ↦ (κ j : ℤ) - 1)) ℝ :=
  (AdjointSensitivity.coordJacobian (vtolAdaptedParamState ε)
      (equilibriumJet (B := fun _ : Fin 2 ↦ (3 : ℤ)) y_s)).submatrix
    id fun p ↦ ⟨p.comp, p.order, Nat.zero_le _, le_trans p.order_le (hκ p.comp)⟩

/-- Order-graded enumeration `Fin 6 ≃ JetIdx 0 (κ₁ - 1)` of `(y¹, y², y¹_{[1]}, y²_{[1]}, y¹_{[2]},
y¹_{[3]})` for `κ₁ = (4, 2)`. -/
def vtolKappa1Idx : Fin 6 ≃ JetIdx 0 (fun j ↦ (vtolKappa1 j : ℤ) - 1) where
  toFun
    | 0 => ⟨0, 0, Nat.zero_le _, by decide⟩
    | 1 => ⟨1, 0, Nat.zero_le _, by decide⟩
    | 2 => ⟨0, 1, Nat.zero_le _, by decide⟩
    | 3 => ⟨1, 1, Nat.zero_le _, by decide⟩
    | 4 => ⟨0, 2, Nat.zero_le _, by decide⟩
    | 5 => ⟨0, 3, Nat.zero_le _, by decide⟩
  invFun p :=
    match p.comp.1, p.order with
    | 0, 0 => 0
    | 1, 0 => 1
    | 0, 1 => 2
    | 1, 1 => 3
    | 0, 2 => 4
    | _, _ => 5
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨j, α, h0, hB⟩; fin_cases j
    · have hα : α ≤ 3 := by
        have hB' : (α : ℤ) ≤ (vtolKappa1 0 : ℤ) - 1 := hB; simp [vtolKappa1] at hB'; omega
      interval_cases α <;> rfl
    · have hα : α ≤ 1 := by
        have hB' : (α : ℤ) ≤ (vtolKappa1 1 : ℤ) - 1 := hB; simp [vtolKappa1] at hB'; omega
      interval_cases α <;> rfl

/-- Order-graded enumeration `Fin 6 ≃ JetIdx 0 (κ₂ - 1)` of `(y¹, y², y¹_{[1]}, y²_{[1]}, y²_{[2]},
y²_{[3]})` for `κ₂ = (2, 4)`. -/
def vtolKappa2Idx : Fin 6 ≃ JetIdx 0 (fun j ↦ (vtolKappa2 j : ℤ) - 1) where
  toFun
    | 0 => ⟨0, 0, Nat.zero_le _, by decide⟩
    | 1 => ⟨1, 0, Nat.zero_le _, by decide⟩
    | 2 => ⟨0, 1, Nat.zero_le _, by decide⟩
    | 3 => ⟨1, 1, Nat.zero_le _, by decide⟩
    | 4 => ⟨1, 2, Nat.zero_le _, by decide⟩
    | 5 => ⟨1, 3, Nat.zero_le _, by decide⟩
  invFun p :=
    match p.comp.1, p.order with
    | 0, 0 => 0
    | 1, 0 => 1
    | 0, 1 => 2
    | 1, 1 => 3
    | 1, 2 => 4
    | _, _ => 5
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨j, α, h0, hB⟩; fin_cases j
    · have hα : α ≤ 1 := by
        have hB' : (α : ℤ) ≤ (vtolKappa2 0 : ℤ) - 1 := hB; simp [vtolKappa2] at hB'; omega
      interval_cases α <;> rfl
    · have hα : α ≤ 3 := by
        have hB' : (α : ℤ) ≤ (vtolKappa2 1 : ℤ) - 1 := hB; simp [vtolKappa2] at hB'; omega
      interval_cases α <;> rfl

/-- Square `6 × 6` equilibrium Jacobian submatrix for `κ₁ = (4, 2)` with columns ordered by
`(y¹, y², y¹_{[1]}, y²_{[1]}, y¹_{[2]}, y¹_{[3]})`. -/
noncomputable def vtolKappa1Submatrix (ε : ℝ) (y_s : Fin 2 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (vtolKappaSubmatrix ε y_s vtolKappa1 (fun j ↦ by fin_cases j <;> decide)).submatrix
    id vtolKappa1Idx

/-- Square `6 × 6` equilibrium Jacobian submatrix for `κ₂ = (2, 4)` with columns ordered by
`(y¹, y², y¹_{[1]}, y²_{[1]}, y²_{[2]}, y²_{[3]})`. -/
noncomputable def vtolKappa2Submatrix (ε : ℝ) (y_s : Fin 2 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (vtolKappaSubmatrix ε y_s vtolKappa2 (fun j ↦ by fin_cases j <;> decide)).submatrix
    id vtolKappa2Idx

/-- For `κ₁ = (4, 2)`, the `6 × 6` equilibrium Jacobian submatrix has determinant `1`. -/
theorem det_vtolKappa1Submatrix (ε : ℝ) (y_s : Fin 2 → ℝ) :
    (vtolKappa1Submatrix ε y_s).det = 1 := by
  have hM : vtolKappa1Submatrix ε y_s =
      !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0;
         0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, -1] := by
    ext r c
    simp only [vtolKappa1Submatrix, Matrix.submatrix_apply, vtolKappaSubmatrix, id_eq,
      coordJacobian_vtolAdaptedParamState_equilibrium, vtolEquilibriumJacobianEntry_def]
    fin_cases r <;> fin_cases c <;> rfl
  have hM2 : ((vtolKappa1Submatrix ε y_s).submatrix (Equiv.swap (2 : Fin 6) 3) id).submatrix
      (Equiv.swap (3 : Fin 6) 4) id = Matrix.diagonal ![1, 1, 1, 1, -1, -1] := by
    ext r c
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, id_eq, hM]
    fin_cases r <;> fin_cases c <;> simp [Equiv.swap_apply_def]
  have hdet2 :
      (((vtolKappa1Submatrix ε y_s).submatrix (Equiv.swap (2 : Fin 6) 3) id).submatrix
        (Equiv.swap (3 : Fin 6) 4) id).det = 1 := by
    rw [hM2, Matrix.det_diagonal, Fin.prod_univ_six]; norm_num
  rw [Matrix.det_permute, Matrix.det_permute,
    Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3)] at hdet2
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hdet2; linarith

/-- For `κ₁ = (4, 2)`, the `6 × 6` equilibrium Jacobian submatrix is invertible (`IsUnit`). -/
theorem isUnit_vtolKappa1Submatrix (ε : ℝ) (y_s : Fin 2 → ℝ) :
    IsUnit (vtolKappa1Submatrix ε y_s) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_vtolKappa1Submatrix]
  exact isUnit_one

/-- For `κ₂ = (2, 4)`, the `6 × 6` equilibrium Jacobian submatrix has determinant `0`. -/
theorem det_vtolKappa2Submatrix (ε : ℝ) (y_s : Fin 2 → ℝ) :
    (vtolKappa2Submatrix ε y_s).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero 2
  intro c
  simp only [vtolKappa2Submatrix, Matrix.submatrix_apply, vtolKappaSubmatrix, id_eq,
    coordJacobian_vtolAdaptedParamState_equilibrium, vtolEquilibriumJacobianEntry_def]
  fin_cases c <;> rfl

/-- For `κ₂ = (2, 4)`, the `6 × 6` equilibrium Jacobian submatrix is singular (`¬ IsUnit`). -/
theorem not_isUnit_vtolKappa2Submatrix (ε : ℝ) (y_s : Fin 2 → ℝ) :
    ¬ IsUnit (vtolKappa2Submatrix ε y_s) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_vtolKappa2Submatrix]
  exact not_isUnit_zero

end VTOLEquilibriumJacobian

/-! ### 5. Closed-Form Linearizing Quasi-Static Feedback and Exact Linearization -/

section VTOLLinearizingFeedback

/-- First component `u¹ = α¹(θ, dθ, w²) = (w² + 1) / cos θ + ε dθ²` of the linearizing
quasi-static feedback law for the planar VTOL aircraft. -/
noncomputable def vtolFeedbackU1 (ε θ dθ w₂ : ℝ) : ℝ :=
  (w₂ + 1) / Real.cos θ + ε * dθ ^ 2

lemma vtolFeedbackU1_def (ε θ dθ w₂ : ℝ) :
    vtolFeedbackU1 ε θ dθ w₂ = (w₂ + 1) / Real.cos θ + ε * dθ ^ 2 := rfl

/-- Second component `u² = α²(θ, dθ, w¹, w², w²_{[1]}, w²_{[2]})` of the linearizing
quasi-static feedback law for the planar VTOL aircraft. -/
noncomputable def vtolFeedbackU2 (θ dθ w₁ w₂ w₂_1 w₂_2 : ℝ) : ℝ :=
  -(w₁ * (Real.cos θ) ^ 2 + w₂_2 * Real.sin θ * Real.cos θ +
      2 * w₂_1 * dθ + 2 * (w₂ + 1) * Real.tan θ * dθ ^ 2) / (w₂ + 1)

lemma vtolFeedbackU2_def (θ dθ w₁ w₂ w₂_1 w₂_2 : ℝ) :
    vtolFeedbackU2 θ dθ w₁ w₂ w₂_1 w₂_2 =
      -(w₁ * (Real.cos θ) ^ 2 + w₂_2 * Real.sin θ * Real.cos θ +
          2 * w₂_1 * dθ + 2 * (w₂ + 1) * Real.tan θ * dθ ^ 2) / (w₂ + 1) := rfl

/-- Closed-form linearizing quasi-static feedback law `u = α(q, v, w¹, w², w²_{[1]}, w²_{[2]})`
for the planar VTOL aircraft. -/
noncomputable def vtolLinearizingFeedback (ε : ℝ) (q v : Fin 3 → ℝ) (w : Fin 2 → ℝ)
    (w₂_1 w₂_2 : ℝ) : Fin 2 → ℝ :=
  ![vtolFeedbackU1 ε (q 2) (v 2) (w 1),
    vtolFeedbackU2 (q 2) (v 2) (w 0) (w 1) w₂_1 w₂_2]

lemma vtolLinearizingFeedback_def (ε : ℝ) (q v : Fin 3 → ℝ) (w : Fin 2 → ℝ)
    (w₂_1 w₂_2 : ℝ) :
    vtolLinearizingFeedback ε q v w w₂_1 w₂_2 =
      ![vtolFeedbackU1 ε (q 2) (v 2) (w 1),
        vtolFeedbackU2 (q 2) (v 2) (w 0) (w 1) w₂_1 w₂_2] := rfl

@[simp, grind =] theorem vtolLinearizingFeedback_zero (ε : ℝ) (q v : Fin 3 → ℝ)
    (w : Fin 2 → ℝ) (w₂_1 w₂_2 : ℝ) :
    vtolLinearizingFeedback ε q v w w₂_1 w₂_2 0 = vtolFeedbackU1 ε (q 2) (v 2) (w 1) := rfl

@[simp, grind =] theorem vtolLinearizingFeedback_one (ε : ℝ) (q v : Fin 3 → ℝ)
    (w : Fin 2 → ℝ) (w₂_1 w₂_2 : ℝ) :
    vtolLinearizingFeedback ε q v w w₂_1 w₂_2 1 =
      vtolFeedbackU2 (q 2) (v 2) (w 0) (w 1) w₂_1 w₂_2 := rfl

/-- **Exact Closed-Loop Input-Output Linearization Theorem**: along any closed-loop planar VTOL
state trajectory `(q, v)` driven by `vtolLinearizingFeedback` with smooth exogenous input
`w = (w¹, w²)` on an open interval `I` where `cos(θ) ≠ 0` and `w² + 1 ≠ 0`, the configuration
flat output `y = vtolFlatOutput ε ∘ q` satisfies the decoupled linear integrator chains of
lengths `κ₁ = (4, 2)`: `y¹_{[4]}(t) = w¹(t)` and `y²_{[2]}(t) = w²(t)`. -/
theorem vtol_closedLoop_linearization (ε : ℝ) {I : Set ℝ} {t : ℝ}
    {q v : ℝ → Fin 3 → ℝ} {w : ℝ → Fin 2 → ℝ}
    (hI : IsOpen I) (ht : t ∈ I) (hw : ContDiff ℝ ∞ w)
    (hcos : ∀ s ∈ I, Real.cos (q s 2) ≠ 0)
    (hw2 : ∀ s ∈ I, w s 1 + 1 ≠ 0)
    (hq : ∀ s ∈ I, HasDerivAt q (v s) s)
    (hv : ∀ s ∈ I, HasDerivAt v (vtolAccel ε (q s) (v s)
      (vtolLinearizingFeedback ε (q s) (v s) (w s)
        (deriv (fun r ↦ w r 1) s) (iteratedDeriv 2 (fun r ↦ w r 1) s))) s) :
    iteratedDeriv 4 (fun s ↦ vtolFlatOutput ε (q s) 0) t = w t 0 ∧
      iteratedDeriv 2 (fun s ↦ vtolFlatOutput ε (q s) 1) t = w t 1 := by
  let u : ℝ → Fin 2 → ℝ := fun s ↦
    vtolLinearizingFeedback ε (q s) (v s) (w s)
      (deriv (fun r ↦ w r 1) s) (iteratedDeriv 2 (fun r ↦ w r 1) s)
  let w₂ : ℝ → ℝ := fun r ↦ w r 1
  let w₂₁ : ℝ → ℝ := deriv w₂
  let w₂₂ : ℝ → ℝ := iteratedDeriv 2 w₂
  have hw₂_cd : ContDiff ℝ ∞ w₂ := (contDiff_pi.mp hw) 1
  have hw₂_hd : ∀ s, HasDerivAt w₂ (w₂₁ s) s := fun s ↦
    ((hw₂_cd.of_le (by simp)).differentiable one_ne_zero s).hasDerivAt
  have hw₂₁_hd : ∀ s, HasDerivAt w₂₁ (w₂₂ s) s := fun s ↦ by
    have hdiff1 : DifferentiableAt ℝ (deriv w₂) s := by
      rw [← iteratedDeriv_one]
      exact ((hw₂_cd.of_le (by simp)).differentiable_iteratedDeriv' 1) s
    change HasDerivAt (deriv w₂) (iteratedDeriv 2 w₂ s) s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hdiff1.hasDerivAt
  have hq_pi : ∀ s ∈ I, ∀ i : Fin 3, HasDerivAt (fun r ↦ q r i) (v s i) s := by
    intro s hs; have h := hq s hs; rw [hasDerivAt_pi] at h; exact h
  have hv_pi : ∀ s ∈ I, ∀ i : Fin 3,
      HasDerivAt (fun r ↦ v r i) (vtolAccel ε (q s) (v s) (u s) i) s := by
    intro s hs; have h := hv s hs; rw [hasDerivAt_pi] at h; exact h
  have hev_d1_0 : ∀ s ∈ I, deriv (fun r ↦ vtolFlatOutput ε (q r) 0) =ᶠ[𝓝 s]
      fun r ↦ v r 0 - ε * Real.cos (q r 2) * v r 2 := fun s hs ↦
    Filter.Eventually.mono (hI.mem_nhds hs) fun r hr ↦ by
      have hd : HasDerivAt (fun r ↦ vtolFlatOutput ε (q r) 0)
          (v r 0 - ε * (Real.cos (q r 2) * v r 2)) r :=
        (hq_pi r hr 0).sub (((hq_pi r hr 2).sin).const_mul ε)
      rw [hd.deriv]; ring
  have hev_d1_1 : ∀ s ∈ I, deriv (fun r ↦ vtolFlatOutput ε (q r) 1) =ᶠ[𝓝 s]
      fun r ↦ v r 1 - ε * Real.sin (q r 2) * v r 2 := fun s hs ↦
    Filter.Eventually.mono (hI.mem_nhds hs) fun r hr ↦ by
      have hd : HasDerivAt (fun r ↦ vtolFlatOutput ε (q r) 1)
          (v r 1 + ε * (-Real.sin (q r 2) * v r 2)) r :=
        (hq_pi r hr 1).add (((hq_pi r hr 2).cos).const_mul ε)
      rw [hd.deriv]; ring
  have hd2_0_on : ∀ s ∈ I,
      HasDerivAt (fun r ↦ v r 0 - ε * Real.cos (q r 2) * v r 2)
        (-(w₂ s + 1) * Real.tan (q s 2)) s := fun s hs ↦ by
    have hd := (hv_pi s hs 0).sub ((((hq_pi s hs 2).cos).const_mul ε).mul (hv_pi s hs 2))
    refine hd.congr_deriv ?_
    dsimp only [vtolAccel_zero, vtolAccel_two, u, vtolLinearizingFeedback_zero,
      vtolFeedbackU1_def, w₂]
    have hc : Real.cos (q s 2) ≠ 0 := hcos s hs
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc]; ring
  have hd2_1_t : HasDerivAt (fun r ↦ v r 1 - ε * Real.sin (q r 2) * v r 2) (w t 1) t := by
    have hd := (hv_pi t ht 1).sub ((((hq_pi t ht 2).sin).const_mul ε).mul (hv_pi t ht 2))
    refine hd.congr_deriv ?_
    dsimp only [vtolAccel_one, vtolAccel_two, u, vtolLinearizingFeedback_zero,
      vtolFeedbackU1_def]
    have hc : Real.cos (q t 2) ≠ 0 := hcos t ht
    field_simp [hc]; ring
  have hev_d2_0 : ∀ s ∈ I, iteratedDeriv 2 (fun r ↦ vtolFlatOutput ε (q r) 0) =ᶠ[𝓝 s]
      fun r ↦ -(w₂ r + 1) * Real.tan (q r 2) := fun s hs ↦
    Filter.Eventually.mono (hI.mem_nhds hs) fun r hr ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hd2_0_on r hr).congr_of_eventuallyEq (hev_d1_0 r hr)).deriv
  have hd3_0_on : ∀ s ∈ I,
      HasDerivAt (fun r ↦ -(w₂ r + 1) * Real.tan (q r 2))
        (-w₂₁ s * Real.tan (q s 2) - (w₂ s + 1) * (v s 2 / Real.cos (q s 2) ^ 2)) s :=
    fun s hs ↦ by
      have htan : HasDerivAt (Real.tan ∘ fun r ↦ q r 2)
          ((1 / Real.cos (q s 2) ^ 2) * v s 2) s :=
        (Real.hasDerivAt_tan (hcos s hs)).comp s (hq_pi s hs 2)
      refine ((((hw₂_hd s).add_const 1).neg).mul htan).congr_deriv ?_
      dsimp only [Pi.neg_apply, Function.comp_apply]
      ring
  have hev_d3_0 : iteratedDeriv 3 (fun r ↦ vtolFlatOutput ε (q r) 0) =ᶠ[𝓝 t]
      fun r ↦ -w₂₁ r * Real.tan (q r 2) - (w₂ r + 1) * (v r 2 / Real.cos (q r 2) ^ 2) :=
    Filter.Eventually.mono (hI.mem_nhds ht) fun s hs ↦ by
      rw [iteratedDeriv_succ]
      exact ((hd3_0_on s hs).congr_of_eventuallyEq (hev_d2_0 s hs)).deriv
  have hd4_0_t :
      HasDerivAt
        (fun r ↦ -w₂₁ r * Real.tan (q r 2) - (w₂ r + 1) * (v r 2 / Real.cos (q r 2) ^ 2))
        (w t 0) t := by
    have hc : Real.cos (q t 2) ≠ 0 := hcos t ht
    have hc2 : Real.cos (q t 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have htan : HasDerivAt (Real.tan ∘ fun r ↦ q r 2)
        ((1 / Real.cos (q t 2) ^ 2) * v t 2) t :=
      (Real.hasDerivAt_tan hc).comp t (hq_pi t ht 2)
    have hcos_sq : HasDerivAt (fun r ↦ Real.cos (q r 2) ^ 2)
        (2 * Real.cos (q t 2) ^ (2 - 1) * (-Real.sin (q t 2) * v t 2)) t :=
      ((hq_pi t ht 2).cos).pow 2
    have hterm1 : HasDerivAt (fun r ↦ -w₂₁ r * Real.tan (q r 2))
        (-w₂₂ t * Real.tan (q t 2) + -w₂₁ t * ((1 / Real.cos (q t 2) ^ 2) * v t 2)) t :=
      (hw₂₁_hd t).neg.mul htan
    have hterm2 : HasDerivAt (fun r ↦ (w₂ r + 1) * (v r 2 / Real.cos (q r 2) ^ 2))
        (w₂₁ t * (v t 2 / Real.cos (q t 2) ^ 2) +
          (w₂ t + 1) *
            ((u t 1 * Real.cos (q t 2) ^ 2 -
              v t 2 * (2 * Real.cos (q t 2) ^ (2 - 1) * (-Real.sin (q t 2) * v t 2))) /
              (Real.cos (q t 2) ^ 2) ^ 2)) t :=
      ((hw₂_hd t).add_const 1).mul ((hv_pi t ht 2).div hcos_sq hc2)
    refine (hterm1.sub hterm2).congr_deriv ?_
    dsimp only [u, vtolLinearizingFeedback_one, vtolFeedbackU2_def, w₂, w₂₁, w₂₂]
    have hw2_t : w t 1 + 1 ≠ 0 := hw2 t ht
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc, hw2_t]; ring
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_succ]
    exact (hd4_0_t.congr_of_eventuallyEq hev_d3_0).deriv
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd2_1_t.congr_of_eventuallyEq (hev_d1_1 t ht)).deriv

/-- **Closed-Loop Equilibrium Non-Vacuity Witness**: for any hover position `(x_s, z_s)` and
coupling parameter `ε : ℝ`, the constant equilibrium trajectory `q(s) = (x_s, z_s, 0)`,
`v(s) = 0` under zero exogenous input `w(s) = 0` satisfies all hypotheses of
`vtol_closedLoop_linearization` globally on `Set.univ` with steady hover thrust `u(s) = (1, 0)`. -/
theorem vtol_equilibrium_closedLoop_witness (ε x_s z_s : ℝ) :
    let q : ℝ → Fin 3 → ℝ := fun _ ↦ ![x_s, z_s, 0]
    let v : ℝ → Fin 3 → ℝ := fun _ ↦ 0
    let w : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    IsOpen (univ : Set ℝ) ∧ (0 : ℝ) ∈ (univ : Set ℝ) ∧ ContDiff ℝ ∞ w ∧
      (∀ s ∈ (univ : Set ℝ), Real.cos (q s 2) ≠ 0) ∧
      (∀ s ∈ (univ : Set ℝ), w s 1 + 1 ≠ 0) ∧
      (∀ s ∈ (univ : Set ℝ), HasDerivAt q (v s) s) ∧
      (∀ s ∈ (univ : Set ℝ), HasDerivAt v (vtolAccel ε (q s) (v s)
        (vtolLinearizingFeedback ε (q s) (v s) (w s)
          (deriv (fun r ↦ w r 1) s) (iteratedDeriv 2 (fun r ↦ w r 1) s))) s) ∧
      (∀ s, vtolLinearizingFeedback ε (q s) (v s) (w s)
        (deriv (fun r ↦ w r 1) s) (iteratedDeriv 2 (fun r ↦ w r 1) s) = ![1, 0]) ∧
      (∀ s, vtolFlatOutput ε (q s) = ![x_s, z_s + ε]) := by
  dsimp only
  have hfb : ∀ s : ℝ,
      vtolLinearizingFeedback ε (![x_s, z_s, 0]) 0 0
        (deriv (fun _ : ℝ ↦ (0 : Fin 2 → ℝ) 1) s)
        (iteratedDeriv 2 (fun _ : ℝ ↦ (0 : Fin 2 → ℝ) 1) s) = ![1, 0] := by
    intro s
    ext j; fin_cases j <;> simp [vtolFeedbackU1_def, vtolFeedbackU2_def]
  refine ⟨isOpen_univ, mem_univ 0, contDiff_const,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun s _ ↦ hasDerivAt_const s _,
    fun s _ ↦ ?_, hfb, fun _ ↦ ?_⟩
  · rw [hfb s]
    convert hasDerivAt_const s (0 : Fin 3 → ℝ) using 2
    ext i; fin_cases i <;> simp
  · ext j; fin_cases j <;> simp

end VTOLLinearizingFeedback

end Papers.arxiv_2310_13371
