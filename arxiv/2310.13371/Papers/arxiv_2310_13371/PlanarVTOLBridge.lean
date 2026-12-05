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

public import Papers.arxiv_2310_13371.CanonicalIntegratorChains
public import Papers.arxiv_2310_13371.PlanarVTOL

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Instantiation of Flatness and Quasi-Static Linearization Theorems on the Planar VTOL Aircraft

This module connects the general theory of Sections 3–4 (`IsFlatParameterizationOn`,
`IsMinimalFlatOrder`, `IsLagrangianFlatParamOn`, Theorems 3, 4, and 5, Remark 1, and Appendix A)
to the nonlinear planar VTOL aircraft example of Section 5 of
`main.tex` (`arXiv:2310.13371v1`, Hartl–Gstöttner–Kolar–Schöberl).

## Main declarations

* `Papers.arxiv_2310_13371.vtolOrder`, `Papers.arxiv_2310_13371.vtolConfigDomain`,
  `Papers.arxiv_2310_13371.vtolQDomain`, `Papers.arxiv_2310_13371.vtolVDomain`,
  `Papers.arxiv_2310_13371.vtolJetDomain`: multi-index `R = (4, 4)`, upright-flight open
  configuration domain `U_q = {q | q 2 ∈ (-π / 2, π / 2)}`, and open jet domains
  `{Y | Y(1, 2) + 1 > 0}` containing `equilibriumJet y_s`.
* `Papers.arxiv_2310_13371.vtol_isLagrangianFlatParamOn`: instantiates
  `IsLagrangianFlatParamOn` on the planar VTOL aircraft (`vtolAccel`, `vtolFlatOutput`,
  `vtolParamQ`, `vtolParamV`, `vtolParamU`).
* `Papers.arxiv_2310_13371.vtol_isFlatParameterizationOn` and
  `Papers.arxiv_2310_13371.vtol_coordJacobian_paramU_y0_4_equilibrium`: instantiates Definition 1
  (`IsFlatParameterizationOn`) and nonvanishing 4th-order input sensitivity at `equilibriumJet y_s`.
* `Papers.arxiv_2310_13371.vtol_instantiates_main_theorems`: joint intended-domain instantiation
  of Theorems 3, 4, and 5, Remark 1, and Appendix A on the planar VTOL aircraft around any hover
  equilibrium `equilibriumJet y_s`, witnessing both equilibrium regularity of
  `κ₁ = canonicalKappa 2 0 = (4, 2)` and equilibrium singularity of
  `κ₂ = canonicalKappa 2 1 = (2, 4)`.

## Source correspondence

Corresponds to Section 5 applied to Sections 3–4 (`\label{def_1}`, Remark 1)
of `main.tex` (`arXiv:2310.13371v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13371

open Dynamics Filter Set Topology
open scoped ContDiff Matrix

section VTOLBridge

/-- Flat parameterization order multi-index `R = (4, 4)` of the planar VTOL aircraft. -/
abbrev vtolOrder : Fin 2 → ℕ := fun _ ↦ 4

theorem vtolOrder_apply (j : Fin 2) : vtolOrder j = 4 := rfl

/-- Open configuration domain `U_q = {q : Fin 3 → ℝ | -(π / 2) < q 2 ∧ q 2 < π / 2}` of upright
flight (`cos θ > 0`) containing every hover equilibrium `(x_s, z_s, 0)`. -/
noncomputable def vtolConfigDomain : Set (Fin 3 → ℝ) :=
  {q | q 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}

/-- Open jet domain `{Z | Z(1, 2) + 1 > 0}` on `JetSpace 0 (subTwoIntMultiIndex vtolOrder)`. -/
def vtolQDomain : Set (JetSpace 0 (subTwoIntMultiIndex vtolOrder)) :=
  {Z | Z ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0}

/-- Open jet domain `{Z | Z(1, 2) + 1 > 0}` on `JetSpace 0 (subOneIntMultiIndex vtolOrder)`. -/
def vtolVDomain : Set (JetSpace 0 (subOneIntMultiIndex vtolOrder)) :=
  {Z | Z ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0}

/-- Open jet domain `{Y | Y(1, 2) + 1 > 0}` on `JetSpace 0 (natToIntMultiIndex vtolOrder)`. -/
def vtolJetDomain : Set (JetSpace 0 (natToIntMultiIndex vtolOrder)) :=
  {Y | Y ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0}

/-- First-order classical state-space vector field `dx/dt = f_x(x, u)` on `ℝ^(2 * 3)` associated
with `vtolAccel ε`. -/
noncomputable def vtolStateField (ε : ℝ) (x : Fin (2 * 3) → ℝ) (u : Fin 2 → ℝ) :
    Fin (2 * 3) → ℝ :=
  let qv := (packStateEquiv 3).symm x
  packStateEquiv 3 (qv.2, vtolAccel ε qv.1 qv.2 u)

/-- Classical `(x, u)`-flat output `(x, U) ↦ vtolFlatOutput ε q` on `ℝ^(2 * 3) × JetSpace 0 0`. -/
noncomputable def vtolStateFlatOut (ε : ℝ) (x : Fin (2 * 3) → ℝ)
    (_U : JetSpace 0 (fun _ : Fin 2 ↦ (0 : ℤ))) : Fin 2 → ℝ :=
  vtolFlatOutput ε ((packStateEquiv 3).symm x).1

private lemma isOpen_vtolConfigDomain : IsOpen vtolConfigDomain :=
  isOpen_Ioo.preimage (continuous_apply 2)

private lemma isOpen_vtolQDomain : IsOpen vtolQDomain :=
  isOpen_lt continuous_const
    ((continuous_apply (⟨1, 2, Nat.zero_le _, by decide⟩ :
      JetIdx 0 (subTwoIntMultiIndex vtolOrder))).add continuous_const)

private lemma isOpen_vtolVDomain : IsOpen vtolVDomain :=
  isOpen_lt continuous_const
    ((continuous_apply (⟨1, 2, Nat.zero_le _, by decide⟩ :
      JetIdx 0 (subOneIntMultiIndex vtolOrder))).add continuous_const)

private lemma isOpen_vtolJetDomain : IsOpen vtolJetDomain :=
  isOpen_lt continuous_const
    ((continuous_apply (⟨1, 2, Nat.zero_le _, by decide⟩ :
      JetIdx 0 (natToIntMultiIndex vtolOrder))).add continuous_const)

/-- Every hover equilibrium jet `equilibriumJet y_s` belongs to `vtolJetDomain`. -/
theorem equilibriumJet_mem_vtolJetDomain (y_s : Fin 2 → ℝ) :
    equilibriumJet (B := natToIntMultiIndex vtolOrder) y_s ∈ vtolJetDomain := by
  change equilibriumJet (B := natToIntMultiIndex vtolOrder) y_s
    ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0
  simp

private lemma vtolParamTheta_hasFDerivAt {Z : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ))}
    (hZ : Z ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1 ≠ 0) :
    let B₂ : Fin 2 → ℤ := fun _ ↦ 2
    let pr (q : JetIdx 0 B₂) : JetSpace 0 B₂ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q
    let a := Z ⟨0, 2, Nat.zero_le _, le_rfl⟩
    let b := Z ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1
    HasFDerivAt vtolParamTheta
      (-(1 / (1 + (a / b) ^ 2)) •
        ((1 / b) • pr ⟨0, 2, Nat.zero_le _, le_rfl⟩ -
          (a / b ^ 2) • pr ⟨1, 2, Nat.zero_le _, le_rfl⟩)) Z := by
  intro B₂ pr a b
  have hnum : HasFDerivAt (fun W : JetSpace 0 B₂ ↦ W ⟨0, 2, Nat.zero_le _, le_rfl⟩)
      (pr ⟨0, 2, Nat.zero_le _, le_rfl⟩) Z := (pr _).hasFDerivAt
  have hden : HasFDerivAt (fun W : JetSpace 0 B₂ ↦ W ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1)
      (pr ⟨1, 2, Nat.zero_le _, le_rfl⟩) Z :=
    ((pr ⟨1, 2, Nat.zero_le _, le_rfl⟩).hasFDerivAt).add_const 1
  have hden_inv : HasFDerivAt (fun W : JetSpace 0 B₂ ↦ (W ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1)⁻¹)
      ((-(b ^ 2)⁻¹) • pr ⟨1, 2, Nat.zero_le _, le_rfl⟩) Z :=
    (hasDerivAt_inv hZ).comp_hasFDerivAt Z hden
  have hdiv : HasFDerivAt (fun W : JetSpace 0 B₂ ↦
        W ⟨0, 2, Nat.zero_le _, le_rfl⟩ / (W ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1))
      (a • ((-(b ^ 2)⁻¹) • pr ⟨1, 2, Nat.zero_le _, le_rfl⟩) +
        (b⁻¹) • pr ⟨0, 2, Nat.zero_le _, le_rfl⟩) Z :=
    (hnum.mul hden_inv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
  have harc := hdiv.arctan.neg
  refine (harc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v
  simp only [neg_apply, add_apply, smul_apply, sub_apply, smul_eq_mul, pr,
    ContinuousLinearMap.proj_apply, a, b]
  field_simp [hZ]
  ring

private lemma vtol_fullRowRank_stateParam (ε : ℝ)
    {Z : JetSpace 0 (subOneIntMultiIndex vtolOrder)} (hZ : Z ∈ vtolVDomain) :
    LinearIndependent ℝ
      (fun r : Fin 6 ↦
        AdjointSensitivity.coordJacobian
          (fun Z' ↦ packStateEquiv 3
            (vtolParamQ ε (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne vtolOrder) Z'),
             vtolParamV ε Z')) Z r) := by
  let B₂ : Fin 2 → ℤ := fun _ ↦ 2
  let B₃ : Fin 2 → ℤ := fun _ ↦ 3
  let Z₃ : JetSpace 0 B₃ := Z
  have hZ_b : Z₃ ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0 := hZ
  let F_qv : JetSpace 0 B₃ → (Fin 6 → ℝ) := fun Z' ↦
    packStateEquiv 3
      (vtolParamQ ε (jetRestrict le_rfl (le_add_one_jetBound B₂) Z'), vtolParamV ε Z')
  let F_qvBar : JetSpace 0 B₃ → (Fin 6 → ℝ) := fun Z' ↦
    packStateEquiv 3
      ((vtolAdaptedConfig ε ∘ vtolParamQ ε)
        (jetRestrict le_rfl (le_add_one_jetBound B₂) Z'),
       jetTotalDeriv (vtolAdaptedConfig ε ∘ vtolParamQ ε) Z')
  change LinearIndependent ℝ (fun r : Fin 6 ↦ AdjointSensitivity.coordJacobian F_qv Z₃ r)
  let Z₂ : JetSpace 0 B₂ := jetRestrict le_rfl (le_add_one_jetBound B₂) Z₃
  have hZ₂_ne : Z₂ ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1 ≠ 0 := hZ_b.ne'
  have hU_open : IsOpen {W : JetSpace 0 B₃ | W ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0} :=
    isOpen_lt continuous_const
      ((continuous_apply (⟨1, 2, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃)).add continuous_const)
  have hev_bar : F_qvBar =ᶠ[𝓝 Z₃] packedTangentStateMap (vtolAdaptedConfig ε) ∘ F_qv :=
    Filter.Eventually.mono (hU_open.mem_nhds hZ_b) fun W hW ↦ by
      have htd := tangentStateMap_jetTotalDeriv (B := B₂)
        (g := vtolAdaptedConfig ε) (F_q := vtolParamQ ε) (Y := W)
        ((contDiffAt_vtolParamQ ε (gt_iff_lt.mp hW).ne').differentiableAt (by simp))
        ((contDiff_vtolAdaptedConfig ε).differentiable (by simp) _)
      dsimp only [F_qvBar, F_qv, Function.comp_apply, packedTangentStateMap_def, vtolParamV_def]
      rw [(packStateEquiv 3).symm_apply_apply]
      exact congr_arg (packStateEquiv 3) htd
  have hFq_d : DifferentiableAt ℝ (vtolParamQ ε) Z₂ :=
    (contDiffAt_vtolParamQ ε hZ₂_ne).differentiableAt (by simp)
  have hFv_d : DifferentiableAt ℝ (vtolParamV ε) Z₃ :=
    (contDiffAt_vtolParamV ε hZ_b.ne').differentiableAt (by simp)
  have hFq_comp : DifferentiableAt ℝ
      (fun Z' : JetSpace 0 B₃ ↦ vtolParamQ ε (jetRestrict le_rfl (le_add_one_jetBound B₂) Z')) Z₃ :=
    DifferentiableAt.comp (g := vtolParamQ ε) Z₃ hFq_d
      (jetRestrict le_rfl (le_add_one_jetBound B₂)).differentiableAt
  have hFqv_d : DifferentiableAt ℝ F_qv Z₃ :=
    (packStateEquiv 3).differentiableAt.comp Z₃ (hFq_comp.prodMk hFv_d)
  have hg_c2 : ContDiffAt ℝ 2 (vtolAdaptedConfig ε) (vtolParamQ ε Z₂) :=
    ((contDiff_vtolAdaptedConfig ε).contDiffAt).of_le (by simp)
  have hg_diff_pt : DifferentiableAt ℝ (packedTangentStateMap (vtolAdaptedConfig ε)) (F_qv Z₃) := by
    let prQ : (Fin 6 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) ⟨i.1, by omega⟩
    refine (packStateEquiv 3).differentiableAt.comp (F_qv Z₃) (DifferentiableAt.prodMk ?_ ?_)
    · exact (((contDiff_vtolAdaptedConfig ε).differentiable (by simp)) _).comp _
        prQ.differentiableAt
    · rw [differentiableAt_pi]; intro i
      change DifferentiableAt ℝ (fun x : Fin 6 → ℝ ↦
        ∑ k : Fin 3, AdjointSensitivity.coordJacobian (vtolAdaptedConfig ε) (prQ x) i k *
          x ⟨3 + k.1, by omega⟩) (F_qv Z₃)
      refine DifferentiableAt.fun_sum fun k _ ↦ ?_
      have hfg : DifferentiableAt ℝ (fderiv ℝ (fun q' ↦ vtolAdaptedConfig ε q' i))
          (prQ (F_qv Z₃)) :=
        (((contDiffAt_pi.mp ((contDiff_vtolAdaptedConfig ε).contDiffAt.of_le (m := 2) (by simp))) i
          ).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).differentiableAt.comp _
        (hfg.comp (F_qv Z₃) prQ.differentiableAt)).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ)
          ⟨3 + k.1, by omega⟩).differentiableAt
  have hcomp_J : AdjointSensitivity.coordJacobian F_qvBar Z₃ =
      AdjointSensitivity.coordJacobian (packedTangentStateMap (vtolAdaptedConfig ε)) (F_qv Z₃) *
        AdjointSensitivity.coordJacobian F_qv Z₃ := by
    rw [AdjointSensitivity.coordJacobian_congr hev_bar]
    exact AdjointSensitivity.coordJacobian_comp hFqv_d hg_diff_pt
  suffices hbar_li : LinearIndependent ℝ
      (fun r : Fin 6 ↦ AdjointSensitivity.coordJacobian F_qvBar Z₃ r) by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hT_unit : IsUnit (AdjointSensitivity.coordJacobian
        (packedTangentStateMap (vtolAdaptedConfig ε)) (F_qv Z₃)) := by
      change IsUnit (AdjointSensitivity.coordJacobian
        (packedTangentStateMap (vtolAdaptedConfig ε))
        (packStateEquiv 3 (vtolParamQ ε Z₂, vtolParamV ε Z₃)))
      rw [isUnit_coordJacobian_packedTangentStateMap_iff (vtolParamV ε Z₃) hg_c2]
      exact isUnit_coordJacobian_vtolAdaptedConfig ε _
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hT_unit
    let d := Matrix.vecMul c
      (AdjointSensitivity.coordJacobian (packedTangentStateMap (vtolAdaptedConfig ε))
        (F_qv Z₃))⁻¹
    have hd_mul : Matrix.vecMul d
        (AdjointSensitivity.coordJacobian (packedTangentStateMap (vtolAdaptedConfig ε))
          (F_qv Z₃)) = c := by
      dsimp only [d]; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
    have hbar0 : ∑ r : Fin 6, d r • AdjointSensitivity.coordJacobian F_qvBar Z₃ r = 0 := by
      ext p; rw [Finset.sum_apply]
      have hp : (Matrix.vecMul d (AdjointSensitivity.coordJacobian F_qvBar Z₃)) p = 0 := by
        rw [hcomp_J, ← Matrix.vecMul_vecMul, hd_mul]
        simpa [Matrix.vecMul, dotProduct] using congr_fun hc p
      simpa [Matrix.vecMul, dotProduct] using hp
    have hd0 : d = 0 := funext (Fintype.linearIndependent_iff.mp hbar_li d hbar0)
    rw [← hd_mul, hd0, Matrix.zero_vecMul]
    exact fun _ ↦ rfl
  let R_res : JetSpace 0 B₃ →L[ℝ] JetSpace 0 B₂ := jetRestrict le_rfl (le_add_one_jetBound B₂)
  let FqBar : JetSpace 0 B₂ → (Fin 3 → ℝ) := vtolAdaptedConfig ε ∘ vtolParamQ ε
  have hFqBar_eq : ∀ W : JetSpace 0 B₂,
      FqBar W = ![W ⟨0, 0, Nat.zero_le _, by decide⟩,
        W ⟨1, 0, Nat.zero_le _, by decide⟩, vtolParamTheta W] := vtolAdaptedConfig_vtolParamQ ε
  let a := Z₂ ⟨0, 2, Nat.zero_le _, le_rfl⟩
  let b := Z₂ ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1
  let d₀ := -(1 / (1 + (a / b) ^ 2)) * (1 / b)
  have hd₀_ne : d₀ ≠ 0 := by
    dsimp only [d₀]
    have hpos1 : 0 < 1 + (a / b) ^ 2 := by positivity
    have hpos2 : 0 < b := hZ_b
    exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hpos1.ne')) (one_div_ne_zero hpos2.ne')
  have hθ_fd := vtolParamTheta_hasFDerivAt hZ₂_ne
  have hFqBar2_c2 : ContDiffAt ℝ 2 (fun W ↦ FqBar W 2) (R_res Z₃) := by
    change ContDiffAt ℝ 2 vtolParamTheta Z₂
    exact (contDiffAt_vtolParamTheta hZ₂_ne).of_le (by simp)
  let cols : Fin 6 → JetIdx 0 B₃ :=
    ![⟨0, 0, Nat.zero_le _, by decide⟩,
      ⟨1, 0, Nat.zero_le _, by decide⟩,
      ⟨0, 2, Nat.zero_le _, by decide⟩,
      ⟨0, 1, Nat.zero_le _, by decide⟩,
      ⟨1, 1, Nat.zero_le _, by decide⟩,
      ⟨0, 3, Nat.zero_le _, by decide⟩]
  let J := AdjointSensitivity.coordJacobian F_qvBar Z₃
  let M : Matrix (Fin 6) (Fin 6) ℝ := J.submatrix id cols
  have hM_tri : M.IsLowerTriangular := by
    intro r c hrc
    dsimp only [M, Matrix.submatrix_apply, id_eq, J]
    rw [AdjointSensitivity.coordJacobian_apply]
    fin_cases r <;> fin_cases c <;> try contradiction
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 0 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 0) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 0 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 0) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 0 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 0) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 0 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 0) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 0 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 0) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 1) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 1 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 1) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 1) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 1 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 1) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 1) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 1 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 1) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 1) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 1 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 1) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 2) = vtolParamTheta ∘ R_res :=
        funext fun W ↦ by
          dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
          change FqBar (R_res W) 2 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 2) Z₃ _ = 0
      rw [hrow, (hθ_fd.comp Z₃ R_res.hasFDerivAt).fderiv]; simp [cols, R_res]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 2) = vtolParamTheta ∘ R_res :=
        funext fun W ↦ by
          dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
          change FqBar (R_res W) 2 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 2) Z₃ _ = 0
      rw [hrow, (hθ_fd.comp Z₃ R_res.hasFDerivAt).fderiv]; simp [cols, R_res, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 2) = vtolParamTheta ∘ R_res :=
        funext fun W ↦ by
          dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
          change FqBar (R_res W) 2 = _; rw [hFqBar_eq]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 2) Z₃ _ = 0
      rw [hrow, (hθ_fd.comp Z₃ R_res.hasFDerivAt).fderiv]
      have hcol5 : cols ((fun i ↦ i) ⟨5, by decide⟩) = ⟨0, 3, Nat.zero_le _, by decide⟩ := rfl
      rw [ContinuousLinearMap.comp_apply, hcol5,
        jetRestrict_single_of_gt (le_add_one_jetBound B₂) 0 3 (by decide) (by decide), map_zero]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 3) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 1, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_ge _ (by decide)]
        change jetTotalDeriv FqBar W 0 = _
        rw [jetTotalDeriv_apply, show (fun X : JetSpace 0 B₂ ↦ FqBar X 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₂) from funext fun X ↦ by
          rw [hFqBar_eq]; rfl, ContinuousLinearMap.fderiv]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 3) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 3) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 1, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_ge _ (by decide)]
        change jetTotalDeriv FqBar W 0 = _
        rw [jetTotalDeriv_apply, show (fun X : JetSpace 0 B₂ ↦ FqBar X 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₂) from funext fun X ↦ by
          rw [hFqBar_eq]; rfl, ContinuousLinearMap.fderiv]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 3) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
    · have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 4) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 1, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_ge _ (by decide)]
        change jetTotalDeriv FqBar W 1 = _
        rw [jetTotalDeriv_apply, show (fun X : JetSpace 0 B₂ ↦ FqBar X 1) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₂) from funext fun X ↦ by
          rw [hFqBar_eq]; rfl, ContinuousLinearMap.fderiv]; rfl
      change fderiv ℝ (fun W ↦ F_qvBar W 4) Z₃ _ = 0
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols, JetIdx.ext_iff]
  have hM_diag : M 0 0 = 1 ∧ M 1 1 = 1 ∧ M 2 2 = d₀ ∧ M 3 3 = 1 ∧ M 4 4 = 1 ∧ M 5 5 = d₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [M, Matrix.submatrix_apply, id_eq, J]; rw [AdjointSensitivity.coordJacobian_apply]
      have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 0 = _; rw [hFqBar_eq]; rfl
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols]
    · dsimp only [M, Matrix.submatrix_apply, id_eq, J]; rw [AdjointSensitivity.coordJacobian_apply]
      have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 1) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
        change FqBar (R_res W) 1 = _; rw [hFqBar_eq]; rfl
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols]
    · dsimp only [M, Matrix.submatrix_apply, id_eq, J]; rw [AdjointSensitivity.coordJacobian_apply]
      have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 2) = vtolParamTheta ∘ R_res :=
        funext fun W ↦ by
          dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_lt _ (by decide)]
          change FqBar (R_res W) 2 = _; rw [hFqBar_eq]; rfl
      rw [hrow, (hθ_fd.comp Z₃ R_res.hasFDerivAt).fderiv]; simp [cols, R_res, d₀]
      dsimp only [a, b]
    · dsimp only [M, Matrix.submatrix_apply, id_eq, J]; rw [AdjointSensitivity.coordJacobian_apply]
      have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 3) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 1, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_ge _ (by decide)]
        change jetTotalDeriv FqBar W 0 = _
        rw [jetTotalDeriv_apply, show (fun X : JetSpace 0 B₂ ↦ FqBar X 0) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨0, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₂) from funext fun X ↦ by
          rw [hFqBar_eq]; rfl, ContinuousLinearMap.fderiv]; rfl
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols]
    · dsimp only [M, Matrix.submatrix_apply, id_eq, J]; rw [AdjointSensitivity.coordJacobian_apply]
      have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 4) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 1, Nat.zero_le _, by decide⟩ : JetIdx 0 B₃) := funext fun W ↦ by
        dsimp only [F_qvBar]; rw [packStateEquiv_apply_of_ge _ (by decide)]
        change jetTotalDeriv FqBar W 1 = _
        rw [jetTotalDeriv_apply, show (fun X : JetSpace 0 B₂ ↦ FqBar X 1) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨1, 0, Nat.zero_le _, by decide⟩ : JetIdx 0 B₂) from funext fun X ↦ by
          rw [hFqBar_eq]; rfl, ContinuousLinearMap.fderiv]; rfl
      rw [hrow, ContinuousLinearMap.fderiv]; simp [cols]
    · dsimp only [M, Matrix.submatrix_apply, id_eq, J]
      have hrow : (fun W : JetSpace 0 B₃ ↦ F_qvBar W 5) = fun W ↦ jetTotalDeriv FqBar W 2 :=
        funext fun W ↦ by dsimp only [F_qvBar]; exact packStateEquiv_apply_of_ge _ (by decide)
      rw [AdjointSensitivity.coordJacobian_apply,
        show fderiv ℝ (fun W ↦ F_qvBar W 5) Z₃ = fderiv ℝ (fun W ↦ jetTotalDeriv FqBar W 2) Z₃ by
          rw [hrow],
        ← AdjointSensitivity.coordJacobian_apply]
      have htop := coordJacobian_jetTotalDeriv_top (B := B₂) hFqBar2_c2 0 2 (by decide)
      change AdjointSensitivity.coordJacobian (jetTotalDeriv FqBar) Z₃ 2
        ⟨0, 2 + 1, Nat.zero_le _, succ_jet_bound ⟨0, 2, Nat.zero_le _, le_rfl⟩⟩ = d₀
      rw [htop, AdjointSensitivity.coordJacobian_apply,
        show (fun X : JetSpace 0 B₂ ↦ FqBar X 2) = vtolParamTheta from funext fun X ↦ by
          rw [hFqBar_eq]; rfl,
        hθ_fd.fderiv]
      simp [d₀, a, b]
  have hdet_M : M.det = d₀ ^ 2 := by
    rw [Matrix.det_of_isLowerTriangular M hM_tri, Fin.prod_univ_six,
      hM_diag.1, hM_diag.2.1, hM_diag.2.2.1, hM_diag.2.2.2.1, hM_diag.2.2.2.2.1,
      hM_diag.2.2.2.2.2]
    ring
  have hdet_ne : M.det ≠ 0 := by rw [hdet_M]; exact pow_ne_zero 2 hd₀_ne
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hM0 : Matrix.vecMul c M = 0 := funext fun k ↦ by
    have hk := congr_fun hc (cols k)
    rw [Finset.sum_apply] at hk
    change ∑ r : Fin 6, c r * J r (cols k) = 0 at hk
    simpa [M, Matrix.vecMul, dotProduct] using hk
  have hc0 : Matrix.vecMul (Matrix.vecMul c M) M⁻¹ = 0 := by
    rw [hM0]; exact Matrix.zero_vecMul _
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
    Matrix.vecMul_one] at hc0
  exact fun r ↦ congr_fun hc0 r

/-- **Instantiation of `IsLagrangianFlatParamOn` on the Planar VTOL Aircraft**:
for every coupling parameter `ε : ℝ`, `(vtolAccel ε, vtolFlatOutput ε, vtolOrder, vtolParamQ ε,
vtolParamV ε, vtolParamU ε)` satisfies `IsLagrangianFlatParamOn` on `vtolQDomain`, `vtolVDomain`,
`vtolJetDomain`, and `vtolConfigDomain`. -/
theorem vtol_isLagrangianFlatParamOn (ε : ℝ) :
    IsLagrangianFlatParamOn (vtolAccel ε) (vtolFlatOutput ε) vtolOrder
      (vtolParamQ ε) (vtolParamV ε) (vtolParamU ε)
      vtolQDomain vtolVDomain vtolJetDomain vtolConfigDomain := by
  refine
    { isOpen_qDomain := isOpen_vtolQDomain
      isOpen_vDomain := isOpen_vtolVDomain
      isOpen_jetDomain := isOpen_vtolJetDomain
      isOpen_configDomain := isOpen_vtolConfigDomain
      mapsTo_qDomain := fun _ hZ ↦ hZ
      mapsTo_vDomain := fun _ hY ↦ hY
      mapsTo_configDomain := fun Z_q _ ↦ ?_
      contDiffOn_qParam := fun Z_q hZ_q ↦
        (contDiffAt_vtolParamQ ε (gt_iff_lt.mp hZ_q).ne').contDiffWithinAt
      velParam_eq_totalDeriv := fun _ _ ↦ rfl
      contDiffOn_uParam := fun Y hY ↦
        (contDiffAt_vtolParamU ε (gt_iff_lt.mp hY).ne').contDiffWithinAt
      contDiffOn_configFlatOut := (contDiff_vtolFlatOutput ε).contDiffOn
      contDiff_accel := contDiff_vtolAccel ε
      dynamics_compat := fun Y hY ↦ jetTotalDeriv_vtolParamV_eq_vtolAccel ε hY
      leftInverse_configFlatOut_q := fun Z_q _ j _ ↦ congr_fun (vtolFlatOutput_vtolParamQ ε Z_q) j
      leftInverse_configFlatOut := fun Y _ ↦ vtolFlatOutput_vtolParamQ ε _
      param_of_trajectory := fun q v u hq _ _ hdyn hY0 ↦ ?_
      fullRowRank_stateParam := fun Z hZ ↦ vtol_fullRowRank_stateParam ε hZ }
  · let Z₂ : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ)) := Z_q
    change vtolParamTheta Z₂ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
    rw [vtolParamTheta_def]
    exact ⟨neg_lt_neg (Real.arctan_lt_pi_div_two _),
      neg_lt.mpr (Real.neg_pi_div_two_lt_arctan _)⟩
  · let y : ℝ → Fin 2 → ℝ := fun t ↦ vtolFlatOutput ε (q t)
    have hq_pi : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun r ↦ q r i) (v t i) t :=
      fun t i ↦ (hasDerivAt_pi.mp (hdyn t).2.1) i
    have hv_pi : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun r ↦ v r i)
        (vtolAccel ε (q t) (v t) (u t) i) t :=
      fun t i ↦ (hasDerivAt_pi.mp (hdyn t).2.2) i
    have hy0_d1 : ∀ t : ℝ, deriv (fun r ↦ y r 0) t = v t 0 - ε * Real.cos (q t 2) * v t 2 :=
      fun t ↦ by
        have hd : HasDerivAt (fun r ↦ q r 0 - ε * Real.sin (q r 2))
            (v t 0 - ε * (Real.cos (q t 2) * v t 2)) t :=
          (hq_pi t 0).sub (((hq_pi t 2).sin).const_mul ε)
        dsimp only [y, vtolFlatOutput_zero]
        rw [hd.deriv]; ring
    have hy1_d1 : ∀ t : ℝ, deriv (fun r ↦ y r 1) t = v t 1 - ε * Real.sin (q t 2) * v t 2 :=
      fun t ↦ by
        have hd : HasDerivAt (fun r ↦ q r 1 + ε * Real.cos (q r 2))
            (v t 1 + ε * (-Real.sin (q t 2) * v t 2)) t :=
          (hq_pi t 1).add (((hq_pi t 2).cos).const_mul ε)
        dsimp only [y, vtolFlatOutput_one]
        rw [hd.deriv]; ring
    have hy0_d2 : iteratedDeriv 2 (fun r ↦ y r 0) 0 =
        -Real.sin (q 0 2) * (u 0 0 - ε * (v 0 2) ^ 2) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hy0_d1]
      have hd : HasDerivAt (fun r ↦ v r 0 - ε * Real.cos (q r 2) * v r 2)
          (vtolAccel ε (q 0) (v 0) (u 0) 0 -
            (ε * (-Real.sin (q 0 2) * v 0 2) * v 0 2 +
              ε * Real.cos (q 0 2) * vtolAccel ε (q 0) (v 0) (u 0) 2)) 0 :=
        (hv_pi 0 0).sub ((((hq_pi 0 2).cos).const_mul ε).mul (hv_pi 0 2))
      rw [hd.deriv, vtolAccel_zero, vtolAccel_two]; ring
    have hy1_d2 : iteratedDeriv 2 (fun r ↦ y r 1) 0 =
        Real.cos (q 0 2) * (u 0 0 - ε * (v 0 2) ^ 2) - 1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hy1_d1]
      have hd : HasDerivAt (fun r ↦ v r 1 - ε * Real.sin (q r 2) * v r 2)
          (vtolAccel ε (q 0) (v 0) (u 0) 1 -
            (ε * (Real.cos (q 0 2) * v 0 2) * v 0 2 +
              ε * Real.sin (q 0 2) * vtolAccel ε (q 0) (v 0) (u 0) 2)) 0 :=
        (hv_pi 0 1).sub ((((hq_pi 0 2).sin).const_mul ε).mul (hv_pi 0 2))
      rw [hd.deriv, vtolAccel_one, vtolAccel_two]; ring
    have hq0_Ioo : q 0 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := (hdyn 0).1
    have hcos_pos : 0 < Real.cos (q 0 2) :=
      Real.cos_pos_of_mem_Ioo hq0_Ioo
    have hy1_pos : iteratedDeriv 2 (fun r ↦ y r 1) 0 + 1 > 0 := hY0
    have hthrust_pos : 0 < u 0 0 - ε * (v 0 2) ^ 2 := by
      have hmul : 0 < Real.cos (q 0 2) * (u 0 0 - ε * (v 0 2) ^ 2) := by
        linarith [hy1_d2, hy1_pos]
      exact (mul_pos_iff_of_pos_left hcos_pos).mp hmul
    have hθ_rec : vtolParamTheta
        (jetProlong 0 (subTwoIntMultiIndex vtolOrder) y 0) = q 0 2 := by
      change -Real.arctan (iteratedDeriv 2 (fun r ↦ y r 0) 0 /
        (iteratedDeriv 2 (fun r ↦ y r 1) 0 + 1)) = q 0 2
      rw [hy0_d2, hy1_d2]
      have hdiv : -Real.sin (q 0 2) * (u 0 0 - ε * (v 0 2) ^ 2) /
          (Real.cos (q 0 2) * (u 0 0 - ε * (v 0 2) ^ 2) - 1 + 1) =
          -Real.tan (q 0 2) := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos_pos.ne', hthrust_pos.ne']
        ring
      rw [hdiv, Real.arctan_neg, neg_neg, Real.arctan_tan hq0_Ioo.1 hq0_Ioo.2]
    ext i; fin_cases i
    · change q 0 0 = y 0 0 + ε * Real.sin (vtolParamTheta _)
      rw [hθ_rec]; dsimp only [y, vtolFlatOutput_zero]; ring
    · change q 0 1 = y 0 1 - ε * Real.cos (vtolParamTheta _)
      rw [hθ_rec]; dsimp only [y, vtolFlatOutput_one]; ring
    · exact hθ_rec.symm

/-- **Instantiation of Definition 1 (`IsFlatParameterizationOn`) on the Planar VTOL Aircraft**:
the packed `6`-dimensional classical state parameterization `packedLagrangianStateParam
(vtolParamQ ε)` and input parameterization `vtolParamU ε` satisfy `IsFlatParameterizationOn` with
`l_u = 0` and `R = vtolOrder = (4, 4)`. -/
theorem vtol_isFlatParameterizationOn (ε : ℝ) :
    IsFlatParameterizationOn (vtolStateField ε) 0 (vtolStateFlatOut ε) vtolOrder
      (packedLagrangianStateParam (vtolParamQ ε)) (vtolParamU ε)
      vtolVDomain vtolJetDomain univ := by
  have hlag := vtol_isLagrangianFlatParamOn ε
  have hFp_cd : ContDiffOn ℝ ∞ (packedLagrangianStateParam (vtolParamQ ε)) vtolVDomain := by
    let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne vtolOrder)
    exact (packStateEquiv 3).contDiff.comp_contDiffOn
      ((hlag.contDiffOn_qParam.comp res_vq.contDiff.contDiffOn hlag.mapsTo_qDomain).prodMk
        hlag.contDiffOn_vParam)
  refine
    { isOpen_stateDomain := isOpen_vtolVDomain
      isOpen_jetDomain := isOpen_vtolJetDomain
      isOpen_flatOutDomain := isOpen_univ
      mapsTo_stateDomain := hlag.mapsTo_vDomain
      contDiffOn_stateParam := hFp_cd
      contDiffOn_inputParam := hlag.contDiffOn_uParam
      contDiffOn_flatOut := ((contDiff_vtolFlatOutput ε).comp
        (contDiff_fst.comp ((packStateEquiv 3).symm.contDiff.comp contDiff_fst))).contDiffOn
      dynamics_compat := fun Z hZ ↦ ?_
      leftInverse_along_curves := fun y t _ _ ↦
        ⟨mem_univ _, Filter.Eventually.of_forall fun s ↦ ?_⟩ }
  · let y := jetPolyCurve vtolOrder Z
    have hy : ContDiff ℝ ∞ y := contDiff_jetPolyCurve vtolOrder Z
    have hy0 : jetProlong 0 (natToIntMultiIndex vtolOrder) y 0 = Z :=
      jetProlong_jetPolyCurve_zero vtolOrder Z
    have ht : iteratedDeriv 2 (fun s ↦ y s 1) 0 + 1 > 0 := by
      change jetProlong 0 (natToIntMultiIndex vtolOrder) y 0
        ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0
      rwa [hy0]
    obtain ⟨hq_hd, hv_hd⟩ := vtolParam_satisfies_dynamics ε hy ht
    have hpack_hd : HasDerivAt (fun s ↦ packedLagrangianStateParam (vtolParamQ ε)
        (jetProlong 0 (subOneIntMultiIndex vtolOrder) y s))
        (packStateEquiv 3
          (vtolParamV ε (jetProlong 0 (subOneIntMultiIndex vtolOrder) y 0),
           vtolAccel ε (vtolParamQ ε (jetProlong 0 (subTwoIntMultiIndex vtolOrder) y 0))
             (vtolParamV ε (jetProlong 0 (subOneIntMultiIndex vtolOrder) y 0))
             (vtolParamU ε (jetProlong 0 (natToIntMultiIndex vtolOrder) y 0)))) 0 :=
      (packStateEquiv 3).hasFDerivAt.comp_hasDerivAt 0 (hq_hd.prodMk hv_hd)
    have hZ_v : jetProlong 0 (subOneIntMultiIndex vtolOrder) y 0 ∈ vtolVDomain := by
      rw [← jetRestrict_jetProlong (A₁ := 0) (A₂ := 0) le_rfl
        (subOneIntMultiIndex_le_nat vtolOrder), hy0]
      exact hlag.mapsTo_vDomain hZ
    have hFp_d0 : DifferentiableAt ℝ (packedLagrangianStateParam (vtolParamQ ε))
        (jetProlong 0 (subOneIntMultiIndex vtolOrder) y 0) :=
      (hFp_cd.contDiffAt (isOpen_vtolVDomain.mem_nhds hZ_v)).differentiableAt (by simp)
    have htd_hd := hasDerivAt_comp_jetProlong hy hFp_d0
    have heq := htd_hd.unique hpack_hd
    have hres_add : jetProlong 0 (subOneIntMultiIndex vtolOrder + 1) y 0 =
        jetRestrict le_rfl (subOneIntMultiIndex_add_one_le vtolOrder) Z := by
      rw [← hy0]; exact (jetRestrict_jetProlong _ _ _ _).symm
    have hres_v : jetProlong 0 (subOneIntMultiIndex vtolOrder) y 0 =
        jetRestrict le_rfl (subOneIntMultiIndex_le_nat vtolOrder) Z := by
      rw [← hy0]; exact (jetRestrict_jetProlong _ _ _ _).symm
    have hres_q : jetProlong 0 (subTwoIntMultiIndex vtolOrder) y 0 =
        jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne vtolOrder)
          (jetRestrict le_rfl (subOneIntMultiIndex_le_nat vtolOrder) Z) := by
      rw [← hres_v]; exact (jetRestrict_jetProlong _ _ _ _).symm
    rw [hres_add] at heq
    rw [heq, hy0, hres_v, hres_q]
    dsimp only [vtolStateField]
    have hpack_eq : packedLagrangianStateParam (R := vtolOrder) (vtolParamQ ε)
        (jetRestrict le_rfl (subOneIntMultiIndex_le_nat vtolOrder) Z) =
        packStateEquiv 3
          (vtolParamQ ε (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne vtolOrder)
            (jetRestrict le_rfl (subOneIntMultiIndex_le_nat vtolOrder) Z)),
           vtolParamV ε (jetRestrict le_rfl (subOneIntMultiIndex_le_nat vtolOrder) Z)) := rfl
    rw [hpack_eq, (packStateEquiv 3).symm_apply_apply]
  · dsimp only [vtolStateFlatOut]
    have hpack_eq : packedLagrangianStateParam (R := vtolOrder) (vtolParamQ ε)
        (jetProlong 0 (subOneIntMultiIndex vtolOrder) y s) =
        packStateEquiv 3
          (vtolParamQ ε (jetProlong 0 (subTwoIntMultiIndex vtolOrder) y s),
           vtolParamV ε (jetProlong 0 (subOneIntMultiIndex vtolOrder) y s)) := rfl
    rw [hpack_eq, (packStateEquiv 3).symm_apply_apply]
    ext j
    exact congr_fun (vtolFlatOutput_vtolParamQ ε
      (jetProlong 0 (subTwoIntMultiIndex vtolOrder) y s)) j

/-- General fourth-order input sensitivity `∂u² / ∂y¹_{[4]}` on `vtolJetDomain`. -/
theorem vtol_coordJacobian_paramU_y0_4 (ε : ℝ)
    {Y : JetSpace 0 (natToIntMultiIndex vtolOrder)} (hY : Y ∈ vtolJetDomain) :
    AdjointSensitivity.coordJacobian (vtolParamU ε) Y 1
      ⟨0, 4, Nat.zero_le _, by decide⟩ =
      -(1 / (1 + (Y ⟨0, 2, Nat.zero_le _, by decide⟩ /
        (Y ⟨1, 2, Nat.zero_le _, by decide⟩ + 1)) ^ 2)) *
        (1 / (Y ⟨1, 2, Nat.zero_le _, by decide⟩ + 1)) := by
  let B₂ : Fin 2 → ℤ := fun _ ↦ 2
  let B₃ : Fin 2 → ℤ := fun _ ↦ 3
  let B₄ : Fin 2 → ℤ := fun _ ↦ 4
  let Y₄ : JetSpace 0 B₄ := Y
  let Z₃ : JetSpace 0 B₃ := jetRestrict le_rfl (le_add_one_jetBound B₃) Y₄
  let Z₂ : JetSpace 0 B₂ := jetRestrict le_rfl (le_add_one_jetBound B₂) Z₃
  have hZ₃_ne : Z₃ ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 ≠ 0 := hY.ne'
  have hZ₂_ne : Z₂ ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1 ≠ 0 := hY.ne'
  have hFv2_c2 : ContDiffAt ℝ 2 (fun W : JetSpace 0 B₃ ↦ vtolParamV ε W 2) Z₃ :=
    (((contDiffAt_pi.mp (contDiffAt_vtolParamV ε hZ₃_ne)) 2)).of_le (by simp)
  have htop_u := coordJacobian_jetTotalDeriv_top (B := B₃) hFv2_c2 0 3 (by decide)
  have hθ_c2 : ContDiffAt ℝ 2 (fun X : JetSpace 0 B₂ ↦ vtolParamQ ε X 2) Z₂ :=
    (((contDiffAt_pi.mp (contDiffAt_vtolParamQ ε hZ₂_ne)) 2)).of_le (by simp)
  have htop_v := coordJacobian_jetTotalDeriv_top (B := B₂) hθ_c2 0 2 (by decide)
  change AdjointSensitivity.coordJacobian (jetTotalDeriv (vtolParamV ε)) Y₄ 2
    ⟨0, 3 + 1, Nat.zero_le _, succ_jet_bound ⟨0, 3, Nat.zero_le _, le_rfl⟩⟩ = _
  rw [htop_u]
  change AdjointSensitivity.coordJacobian (jetTotalDeriv (vtolParamQ ε)) Z₃ 2
    ⟨0, 2 + 1, Nat.zero_le _, succ_jet_bound ⟨0, 2, Nat.zero_le _, le_rfl⟩⟩ = _
  rw [htop_v, AdjointSensitivity.coordJacobian_apply]
  have hfd := vtolParamTheta_hasFDerivAt (Z := Z₂) hZ₂_ne
  change fderiv ℝ vtolParamTheta Z₂ (Pi.single ⟨0, 2, Nat.zero_le _, le_rfl⟩ 1) = _
  rw [hfd.fderiv]
  simp only [Z₂, Z₃, Y₄, smul_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne
      (by decide : (⟨1, 2, Nat.zero_le _, le_rfl⟩ : JetIdx 0 B₂) ≠ ⟨0, 2, Nat.zero_le _, le_rfl⟩),
    mul_one, mul_zero, sub_zero]
  rfl

/-- General fourth-order input sensitivity `∂u² / ∂y²_{[4]}` on `vtolJetDomain`. -/
theorem vtol_coordJacobian_paramU_y1_4 (ε : ℝ)
    {Y : JetSpace 0 (natToIntMultiIndex vtolOrder)} (hY : Y ∈ vtolJetDomain) :
    AdjointSensitivity.coordJacobian (vtolParamU ε) Y 1
      ⟨1, 4, Nat.zero_le _, by decide⟩ =
      -(1 / (1 + (Y ⟨0, 2, Nat.zero_le _, by decide⟩ /
        (Y ⟨1, 2, Nat.zero_le _, by decide⟩ + 1)) ^ 2)) *
        (-(Y ⟨0, 2, Nat.zero_le _, by decide⟩ /
          (Y ⟨1, 2, Nat.zero_le _, by decide⟩ + 1) ^ 2)) := by
  let B₂ : Fin 2 → ℤ := fun _ ↦ 2
  let B₃ : Fin 2 → ℤ := fun _ ↦ 3
  let B₄ : Fin 2 → ℤ := fun _ ↦ 4
  let Y₄ : JetSpace 0 B₄ := Y
  let Z₃ : JetSpace 0 B₃ := jetRestrict le_rfl (le_add_one_jetBound B₃) Y₄
  let Z₂ : JetSpace 0 B₂ := jetRestrict le_rfl (le_add_one_jetBound B₂) Z₃
  have hZ₃_ne : Z₃ ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 ≠ 0 := hY.ne'
  have hZ₂_ne : Z₂ ⟨1, 2, Nat.zero_le _, le_rfl⟩ + 1 ≠ 0 := hY.ne'
  have hFv2_c2 : ContDiffAt ℝ 2 (fun W : JetSpace 0 B₃ ↦ vtolParamV ε W 2) Z₃ :=
    (((contDiffAt_pi.mp (contDiffAt_vtolParamV ε hZ₃_ne)) 2)).of_le (by simp)
  have htop_u := coordJacobian_jetTotalDeriv_top (B := B₃) hFv2_c2 1 3 (by decide)
  have hθ_c2 : ContDiffAt ℝ 2 (fun X : JetSpace 0 B₂ ↦ vtolParamQ ε X 2) Z₂ :=
    (((contDiffAt_pi.mp (contDiffAt_vtolParamQ ε hZ₂_ne)) 2)).of_le (by simp)
  have htop_v := coordJacobian_jetTotalDeriv_top (B := B₂) hθ_c2 1 2 (by decide)
  change AdjointSensitivity.coordJacobian (jetTotalDeriv (vtolParamV ε)) Y₄ 2
    ⟨1, 3 + 1, Nat.zero_le _, succ_jet_bound ⟨1, 3, Nat.zero_le _, le_rfl⟩⟩ = _
  rw [htop_u]
  change AdjointSensitivity.coordJacobian (jetTotalDeriv (vtolParamQ ε)) Z₃ 2
    ⟨1, 2 + 1, Nat.zero_le _, succ_jet_bound ⟨1, 2, Nat.zero_le _, le_rfl⟩⟩ = _
  rw [htop_v, AdjointSensitivity.coordJacobian_apply]
  have hfd := vtolParamTheta_hasFDerivAt (Z := Z₂) hZ₂_ne
  change fderiv ℝ vtolParamTheta Z₂ (Pi.single ⟨1, 2, Nat.zero_le _, le_rfl⟩ 1) = _
  rw [hfd.fderiv]
  simp only [Z₂, Z₃, Y₄, smul_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne
      (by decide : (⟨0, 2, Nat.zero_le _, le_rfl⟩ : JetIdx 0 B₂) ≠ ⟨1, 2, Nat.zero_le _, le_rfl⟩),
    mul_one, mul_zero, zero_sub]
  rfl

/-- **Fourth-Order Input Sensitivity at Hover Equilibria**:
at every hover equilibrium `equilibriumJet y_s`, `vtolParamU ε` depends non-trivially on
`y¹_{[4]}` (`∂u² / ∂y¹_{[4]} = -1`). -/
theorem vtol_coordJacobian_paramU_y0_4_equilibrium (ε : ℝ) (y_s : Fin 2 → ℝ) :
    AdjointSensitivity.coordJacobian (vtolParamU ε)
      (equilibriumJet (B := natToIntMultiIndex vtolOrder) y_s) 1
      ⟨0, 4, Nat.zero_le _, by decide⟩ = -1 := by
  rw [vtol_coordJacobian_paramU_y0_4 ε (equilibriumJet_mem_vtolJetDomain y_s)]
  simp

/-- Non-hover regular jet `Y_reg` (`y¹_{[2]} = 1`, all other coordinates `0`), where both
`∂u² / ∂y¹_{[4]} = -1/2` and `∂u² / ∂y²_{[4]} = 1/2` are non-zero, witnessing minimality of
`vtolOrder = (4, 4)`. -/
def vtolRegularJet : JetSpace 0 (natToIntMultiIndex vtolOrder) :=
  Pi.single (⟨0, 2, Nat.zero_le _, by decide⟩ : JetIdx 0 (natToIntMultiIndex vtolOrder)) 1

theorem vtolRegularJet_mem_vtolJetDomain : vtolRegularJet ∈ vtolJetDomain := by
  change vtolRegularJet ⟨1, 2, Nat.zero_le _, by decide⟩ + 1 > 0
  simp [vtolRegularJet]

/-- Minimality of `vtolOrder = (4, 4)` at `vtolRegularJet` for all `ε : ℝ`. -/
theorem vtol_isMinimalFlatOrder_regularJet (ε : ℝ) :
    IsMinimalFlatOrder vtolOrder (packedLagrangianStateParam (vtolParamQ ε))
      (vtolParamU ε) vtolRegularJet := by
  intro j; right; refine ⟨1, ?_⟩
  fin_cases j
  · have h0 := vtol_coordJacobian_paramU_y0_4 ε vtolRegularJet_mem_vtolJetDomain
    exact h0.trans_ne (by simp [vtolRegularJet])
  · have h1 := vtol_coordJacobian_paramU_y1_4 ε vtolRegularJet_mem_vtolJetDomain
    exact h1.trans_ne (by simp [vtolRegularJet])

private lemma coordJacobian_vtolAccel_u (ε : ℝ) (q v : Fin 3 → ℝ) (u₀ : Fin 2 → ℝ) :
    AdjointSensitivity.coordJacobian (fun u ↦ vtolAccel ε q v u) u₀ = vtolInputMatrix ε q := by
  let pr (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
  ext i j
  rw [AdjointSensitivity.coordJacobian_apply]
  fin_cases i
  · have hd : HasFDerivAt (fun u : Fin 2 → ℝ ↦ vtolAccel ε q v u 0)
        ((ε * Real.cos (q 2)) • pr 1 - (Real.sin (q 2)) • pr 0) u₀ := by
      refine ((hasFDerivAt_const (ε * Real.cos (q 2)) u₀).mul (pr 1).hasFDerivAt |>.sub
        ((hasFDerivAt_const (Real.sin (q 2)) u₀).mul (pr 0).hasFDerivAt)).congr_fderiv ?_
      ext w; simp [pr]
    change fderiv ℝ (fun u : Fin 2 → ℝ ↦ vtolAccel ε q v u 0) u₀ (Pi.single j 1) =
      vtolInputMatrix ε q 0 j
    rw [hd.fderiv]; fin_cases j <;> simp [pr]
  · have hd : HasFDerivAt (fun u : Fin 2 → ℝ ↦ vtolAccel ε q v u 1)
        ((Real.cos (q 2)) • pr 0 + (ε * Real.sin (q 2)) • pr 1) u₀ := by
      refine (((hasFDerivAt_const (Real.cos (q 2)) u₀).mul (pr 0).hasFDerivAt |>.add
        ((hasFDerivAt_const (ε * Real.sin (q 2)) u₀).mul (pr 1).hasFDerivAt)).sub_const
          (1 : ℝ)).congr_fderiv ?_
      ext w; simp [pr]
    change fderiv ℝ (fun u : Fin 2 → ℝ ↦ vtolAccel ε q v u 1) u₀ (Pi.single j 1) =
      vtolInputMatrix ε q 1 j
    rw [hd.fderiv]; fin_cases j <;> simp [pr]
  · have hd : HasFDerivAt (fun u : Fin 2 → ℝ ↦ vtolAccel ε q v u 2) (pr 1) u₀ :=
      (pr 1).hasFDerivAt
    change fderiv ℝ (fun u : Fin 2 → ℝ ↦ vtolAccel ε q v u 2) u₀ (Pi.single j 1) =
      vtolInputMatrix ε q 2 j
    rw [hd.fderiv]; fin_cases j <;> simp [pr]

/-- **Joint Intended-Domain Instantiation of Theorems 3, 4, and 5, Remark 1, and Appendix A on the
Planar VTOL Aircraft**:
for every coupling parameter `ε : ℝ` and hover position `y_s : Fin 2 → ℝ`:
1. `vtol_isLagrangianFlatParamOn ε` and `vtol_isFlatParameterizationOn ε` hold on open domains
   containing both `vtolRegularJet` and `equilibriumJet y_s`.
2. Unconditional Theorem 3 (`lagrangianFlatOrder_bounds_and_explicit_derivs`) applies at
   `vtolRegularJet` without any external order upper-bound assumption, deriving
   `∀ j, 2 ≤ vtolOrder j ∧ vtolOrder j ≤ 4` and explicit appearance of `y¹_{[2]}` in `vtolParamQ`,
   `y¹_{[3]}` in `vtolParamV`, and `y¹_{[4]}` in `vtolParamU`.
3. Unconditional Theorem 5 (`canonicalKappa_intrinsic_and_equilibrium_parity_classification` and
   `det_adaptedLagrangianFeedbackJacobian_canonicalKappa`) applies at `equilibriumJet y_s`:
   * for `κ₁ = canonicalKappa 2 0 = (4, 2)` (`vtolKappa1`), `squareLagrangianFeedbackJacobian` is
     invertible (`IsUnit`) at `equilibriumJet y_s`, so Theorem 4 synthesizes a local quasi-static
     feedback law around hover;
   * for `κ₂ = canonicalKappa 2 1 = (2, 4)` (`vtolKappa2`), `squareLagrangianFeedbackJacobian` has
     determinant `0` (`¬ IsUnit`) at `equilibriumJet y_s`, witnessing Remark 1 cleanly on a
     canonical multi-index;
   * every non-canonical multi-index `κ ≤ (4, 4)` with `#κ = 6` has singular
     `squareLagrangianFeedbackJacobian` (`det = 0` and `¬ IsUnit`) at `equilibriumJet y_s`. -/
theorem vtol_instantiates_main_theorems (ε : ℝ) (y_s : Fin 2 → ℝ) :
    let Y_eq := equilibriumJet (B := natToIntMultiIndex vtolOrder) y_s
    let Z_eq := equilibriumJet (B := subOneIntMultiIndex vtolOrder) y_s
    let κ₁ := canonicalKappa 2 0
    let κ₂ := canonicalKappa 2 1
    have hκ₁ : κ₁ ≤ vtolOrder := fun j ↦ by fin_cases j <;> decide
    have hw₁ : multiIndexWeight κ₁ = 6 := by decide
    have hκ₂ : κ₂ ≤ vtolOrder := fun j ↦ by fin_cases j <;> decide
    have hw₂ : multiIndexWeight κ₂ = 6 := by decide
    Y_eq ∈ vtolJetDomain ∧
    (∀ j : Fin 2, 2 ≤ vtolOrder j ∧ vtolOrder j ≤ 4) ∧
    IsUnit (squareLagrangianFeedbackJacobian hκ₁ hw₁ (vtolParamQ ε) Z_eq) ∧
    (squareLagrangianFeedbackJacobian hκ₂ hw₂ (vtolParamQ ε) Z_eq).det = 0 ∧
    ¬ IsUnit (squareLagrangianFeedbackJacobian hκ₂ hw₂ (vtolParamQ ε) Z_eq) ∧
    (∀ {κ : Fin 2 → ℕ} (hκ : κ ≤ vtolOrder) (hw : multiIndexWeight κ = 6),
      ¬ IsCanonicalKappa vtolOrder κ →
        (squareLagrangianFeedbackJacobian hκ hw (vtolParamQ ε) Z_eq).det = 0 ∧
        ¬ IsUnit (squareLagrangianFeedbackJacobian hκ hw (vtolParamQ ε) Z_eq)) := by
  let hlag := vtol_isLagrangianFlatParamOn ε
  let Y_eq := equilibriumJet (B := natToIntMultiIndex vtolOrder) y_s
  let Z_eq := equilibriumJet (B := subOneIntMultiIndex vtolOrder) y_s
  let Z_qeq := equilibriumJet (B := subTwoIntMultiIndex vtolOrder) y_s
  let Z₂_eq : JetSpace 0 (fun _ : Fin 2 ↦ (2 : ℤ)) := equilibriumJet y_s
  have hY_mem : Y_eq ∈ vtolJetDomain := equilibriumJet_mem_vtolJetDomain y_s
  have hZ_mem : Z_eq ∈ vtolVDomain := by
    have hr : jetRestrict le_rfl (subOneIntMultiIndex_le_nat vtolOrder) Y_eq = Z_eq :=
      jetRestrict_equilibriumJet _ y_s
    exact hr ▸ hlag.mapsTo_vDomain hY_mem
  have hinj_reg : Function.Injective (fun w : Fin 2 → ℝ ↦
      AdjointSensitivity.coordJacobian
        (fun u ↦ vtolAccel ε
          (vtolParamQ ε (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat vtolOrder) vtolRegularJet))
          (vtolParamV ε (jetRestrict le_rfl (subOneIntMultiIndex_le_nat vtolOrder) vtolRegularJet))
          u)
        (vtolParamU ε vtolRegularJet) *ᵥ w) := by
    rw [coordJacobian_vtolAccel_u]
    exact vtolInputMatrix_mulVec_injective ε _
  have hthm3 := lagrangianFlatOrder_bounds_and_explicit_derivs (by decide : 2 ≤ 3)
    hlag vtolRegularJet_mem_vtolJetDomain (vtol_isMinimalFlatOrder_regularJet ε) hinj_reg
  have hg_cd : ContDiffOn ℝ ∞ (adaptedConfigMap (vtolFlatOutput ε) (fun x ↦ x 2))
      vtolConfigDomain := (contDiff_vtolAdaptedConfig ε).contDiffOn
  have hg_reg : ∀ q ∈ vtolConfigDomain,
      IsUnit (AdjointSensitivity.coordJacobian
        (adaptedConfigMap (vtolFlatOutput ε) (fun x ↦ x 2)) q) :=
    fun q _ ↦ isUnit_coordJacobian_vtolAdaptedConfig ε q
  have hdet1 := det_adaptedLagrangianFeedbackJacobian_canonicalKappa (by decide : 2 ≤ 3)
    hlag hthm3.1 hg_cd hg_reg (j₀ := 0) rfl hZ_mem
  have hdet2 := det_adaptedLagrangianFeedbackJacobian_canonicalKappa (by decide : 2 ≤ 3)
    hlag hthm3.1 hg_cd hg_reg (j₀ := 1) rfl hZ_mem
  have hres_zq : jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne vtolOrder) Z_eq = Z_qeq :=
    jetRestrict_equilibriumJet _ y_s
  have hd0_1 : AdjointSensitivity.coordJacobian
      (adaptedConfigMap (vtolFlatOutput ε) (fun x ↦ x 2) ∘ vtolParamQ ε) Z_qeq 2
      ⟨0, 2, Nat.zero_le _, by decide⟩ ≠ 0 := by
    change fderiv ℝ vtolParamTheta Z₂_eq (Pi.single ⟨0, 2, Nat.zero_le _, le_rfl⟩ 1) ≠ 0
    rw [(vtolParamTheta_hasFDerivAt (Z := Z₂_eq) (by simp [Z₂_eq])).fderiv]
    simp [Z₂_eq]
  have hd0_2 : AdjointSensitivity.coordJacobian
      (adaptedConfigMap (vtolFlatOutput ε) (fun x ↦ x 2) ∘ vtolParamQ ε) Z_qeq 2
      ⟨1, 2, Nat.zero_le _, by decide⟩ = 0 := by
    change fderiv ℝ vtolParamTheta Z₂_eq (Pi.single ⟨1, 2, Nat.zero_le _, le_rfl⟩ 1) = 0
    rw [(vtolParamTheta_hasFDerivAt (Z := Z₂_eq) (by simp [Z₂_eq])).fderiv]
    simp [Z₂_eq]
  have hunit1 : IsUnit (squareLagrangianFeedbackJacobian
      (fun j ↦ by fin_cases j <;> decide : canonicalKappa 2 0 ≤ vtolOrder)
      (by decide : multiIndexWeight (canonicalKappa 2 0) = 6) (vtolParamQ ε) Z_eq) := by
    refine hdet1.2.mpr ?_
    rwa [hres_zq]
  have hnot_unit2 : ¬ IsUnit (squareLagrangianFeedbackJacobian
      (fun j ↦ by fin_cases j <;> decide : canonicalKappa 2 1 ≤ vtolOrder)
      (by decide : multiIndexWeight (canonicalKappa 2 1) = 6) (vtolParamQ ε) Z_eq) := by
    intro hU
    have hne := hdet2.2.mp hU
    rw [hres_zq] at hne
    exact hne hd0_2
  have hdet2_zero : (squareLagrangianFeedbackJacobian
      (fun j ↦ by fin_cases j <;> decide : canonicalKappa 2 1 ≤ vtolOrder)
      (by decide : multiIndexWeight (canonicalKappa 2 1) = 6) (vtolParamQ ε) Z_eq).det = 0 := by
    by_contra hne
    exact hnot_unit2 ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hpar_cls := canonicalKappa_intrinsic_and_equilibrium_parity_classification
    (by decide : 2 ≤ 3) hlag (fun Z_q _ ↦ vtolParamQ_parityFlipJet ε Z_q)
    vtolRegularJet_mem_vtolJetDomain (vtol_isMinimalFlatOrder_regularJet ε) hinj_reg
  exact ⟨hY_mem, hthm3.1, hunit1, hdet2_zero, hnot_unit2, fun hκ hw hnot ↦
    hpar_cls.2 hY_mem hκ hw hnot⟩

end VTOLBridge

end Papers.arxiv_2310_13371
