/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Papers.arxiv_2305_18344.Metric
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Maurer--Cartan Structure Equations, Connection 1-Forms, and Levi-Civita Connection

This module formalizes the Cartan connection equations and the Riemannian connection inputs to
the Dirac operator of Zhuohua Cai and Xiao Zhang, *The Dirac equation on metrics of Eguchi-Hanson
type* (`arXiv:2305.18344v1`).

## Main declarations

* `maurerCartanRoughForm`, `maurerCartanSmoothForm`, `maurerCartanDomainForm`, `ehMaurerCartanForm`:
  the Maurer--Cartan 1-forms `σ₁, σ₂, σ₃` and exterior derivatives `dσ₁ = 2 σ₂ ∧ σ₃` (cyclic).
* `coframeRoughForm`, `ehCoframeForm`: the orthonormal coframe 1-forms `e⁰, e¹, e², e³` and their
  exterior derivatives.
* `ehRadialMap`, `ehConnectionForm`: radial coefficient functions and skew-symmetric connection
  1-forms `ωⁱⱼ` (`ωⁱⱼ = -ωʲᵢ`) satisfying `deⁱ = -∑ⱼ ωⁱⱼ ∧ eʲ`.
* `mlieBracket_ehFrame_eq_sum` and explicit bracket lemmas: manifold Lie brackets `[E_a, E_b]` of
  `ehFrame`.
* `connectionForm_isLocalFrameOn_ehFrame_two`, `inner_leviCivitaConnection_ehFrame`, and
  `leviCivitaConnection_ehFrame_eq_sum`: identification of the Levi-Civita connection with
  `ehConnectionForm`.

## Source correspondence

* `main.tex` (`arXiv:2305.18344v1`):
  * Section 2, Maurer--Cartan forms (lines 163–168), coframe and `\label{connection}` (lines
    170–188); Section 3, Levi-Civita connection in `\label{spin d}` (lines 230–240).
-/

@[expose] public section

namespace Papers.arxiv_2305_18344

open Bundle
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Maurer--Cartan 1-Forms and Exterior Derivatives -/

section MaurerCartan

/-- The Maurer--Cartan 1-forms `σ₁, σ₂, σ₃` (`0, 1, 2`) on `Fin 4 → ℝ` as `TauCeti.RoughForm`s. -/
def maurerCartanRoughForm (i : Fin 3) :
    TauCeti.RoughForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1 :=
  fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) ℝ 0
    ((maurerCartanForm i p).comp (NormedSpace.fromTangentSpace p).toContinuousLinearMap)

/-- Definitional unfolding of `maurerCartanRoughForm`. -/
theorem maurerCartanRoughForm_def (i : Fin 3) :
    maurerCartanRoughForm i = fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) ℝ 0
      ((maurerCartanForm i p).comp (NormedSpace.fromTangentSpace p).toContinuousLinearMap) := rfl

/-- Evaluation of `maurerCartanRoughForm` on a 1-tuple of tangent vectors. -/
@[simp, grind =]
theorem maurerCartanRoughForm_apply (i : Fin 3) (p : Fin 4 → ℝ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    maurerCartanRoughForm i p v = maurerCartanForm i p (v 0) := rfl

private def maurerCartanFlat (i : Fin 3) (p : Fin 4 → ℝ) :
    (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 4 → ℝ) ℝ 0 (maurerCartanForm i p)

private theorem maurerCartanRoughForm_eq_flat (i : Fin 3) :
    (fun p ↦ (maurerCartanRoughForm i p : (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) =
      maurerCartanFlat i := by funext p; ext v; rfl

private theorem differentiableAt_maurerCartanFlat (i : Fin 3) (p : Fin 4 → ℝ) :
    DifferentiableAt ℝ (maurerCartanFlat i) p := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  change DifferentiableAt ℝ (L ∘ maurerCartanForm i) p
  exact L.differentiableAt.comp p
    ((contDiff_maurerCartanForm i).contDiffAt.differentiableAt (by simp))

/-- Each `maurerCartanRoughForm i` is globally `C^∞` on `Fin 4 → ℝ`. -/
theorem isSmoothForm_maurerCartanRoughForm (i : Fin 3) :
    TauCeti.IsSmoothForm 𝓘(ℝ, Fin 4 → ℝ) ∞ (maurerCartanRoughForm i) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  have h : (fun y : Fin 4 → ℝ ↦ maurerCartanRoughForm i y
      ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symmL ℝ y ∘ v)) =
      fun y ↦ maurerCartanForm i y (v 0) := by
    funext y
    simp only [maurerCartanRoughForm_apply, Function.comp_apply, TangentBundle.symmL_model_space]
    rfl
  rw [h]; exact ((contDiff_maurerCartanForm i).clm_apply contDiff_const).contMDiff.contMDiffAt

/-- The Maurer--Cartan 1-forms `σ₁, σ₂, σ₃` (`0, 1, 2`) on `Fin 4 → ℝ` as bundled
`TauCeti.SmoothForm`s. -/
def maurerCartanSmoothForm (i : Fin 3) :
    TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1 :=
  ⟨maurerCartanRoughForm i, (isSmoothForm_maurerCartanRoughForm i).mem_smoothBundleForms⟩

/-- Definitional unfolding of `maurerCartanSmoothForm`. -/
theorem maurerCartanSmoothForm_def (i : Fin 3) :
    maurerCartanSmoothForm i =
      ⟨maurerCartanRoughForm i, (isSmoothForm_maurerCartanRoughForm i).mem_smoothBundleForms⟩ := rfl

/-- The underlying rough form of `maurerCartanSmoothForm` is `maurerCartanRoughForm`. -/
@[simp, grind =]
theorem maurerCartanSmoothForm_coe (i : Fin 3) :
    (maurerCartanSmoothForm i : TauCeti.RoughForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1) =
      maurerCartanRoughForm i := rfl

/-- Evaluation of `maurerCartanSmoothForm` on a 1-tuple of tangent vectors. -/
@[simp, grind =]
theorem maurerCartanSmoothForm_apply (i : Fin 3) (p : Fin 4 → ℝ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    (maurerCartanSmoothForm i).1 p v = maurerCartanForm i p (v 0) := rfl

private theorem fderiv_maurerCartanFlat_zero (p u v : Fin 4 → ℝ) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ maurerCartanFlat 0 y (fun _ ↦ u)) p v =
      (1 / 2 : ℝ) * (Real.cos (p 3) * v 3 * u 1 -
        (Real.cos (p 1) * v 1 * Real.cos (p 3) -
          Real.sin (p 1) * Real.sin (p 3) * v 3) * u 2) := by
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt (x := p)
  have hp3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt (x := p)
  have h : HasFDerivAt (fun y : Fin 4 → ℝ ↦ maurerCartanFlat 0 y (fun _ ↦ u)) _ p :=
    (((hp3.sin.mul_const (u 1)).sub ((hp1.sin.mul hp3.cos).mul_const (u 2))).const_mul
        (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        change maurerCartanForm 0 y u = _; rw [maurerCartanForm_zero_apply]
        simp only [Pi.sub_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply]; ring)
  rw [h.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sub, add_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private theorem fderiv_maurerCartanFlat_one (p u v : Fin 4 → ℝ) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ maurerCartanFlat 1 y (fun _ ↦ u)) p v =
      (1 / 2 : ℝ) * (Real.sin (p 3) * v 3 * u 1 -
        (Real.cos (p 1) * v 1 * Real.sin (p 3) +
          Real.sin (p 1) * Real.cos (p 3) * v 3) * u 2) := by
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt (x := p)
  have hp3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt (x := p)
  have h : HasFDerivAt (fun y : Fin 4 → ℝ ↦ maurerCartanFlat 1 y (fun _ ↦ u)) _ p :=
    (((hp3.cos.mul_const (u 1)).neg.sub ((hp1.sin.mul hp3.sin).mul_const (u 2))).const_mul
        (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        change maurerCartanForm 1 y u = _; rw [maurerCartanForm_one_apply]
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply]; ring)
  rw [h.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sub, add_apply, neg_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private theorem fderiv_maurerCartanFlat_two (p u v : Fin 4 → ℝ) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ maurerCartanFlat 2 y (fun _ ↦ u)) p v =
      (1 / 2 : ℝ) * (-(Real.sin (p 1) * v 1) * u 2) := by
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt (x := p)
  have h : HasFDerivAt (fun y : Fin 4 → ℝ ↦ maurerCartanFlat 2 y (fun _ ↦ u)) _ p :=
    (((hasFDerivAt_const (u 3) p).add (hp1.cos.mul_const (u 2))).const_mul
        (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        change maurerCartanForm 2 y u = _; rw [maurerCartanForm_two_apply]
        simp only [Pi.add_apply, ContinuousLinearMap.proj_apply]; ring)
  rw [h.fderiv]
  simp only [FunLike.coe_smul, add_apply, zero_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul]; ring

private theorem mextDeriv_maurerCartanRoughForm_helper (i j k : Fin 3)
    (halg : ∀ p u₀ u₁ : Fin 4 → ℝ,
      fderiv ℝ (fun y : Fin 4 → ℝ ↦ maurerCartanFlat i y (fun _ ↦ u₁)) p u₀ -
        fderiv ℝ (fun y : Fin 4 → ℝ ↦ maurerCartanFlat i y (fun _ ↦ u₀)) p u₁ =
      2 * (maurerCartanForm j p u₀ * maurerCartanForm k p u₁ -
        maurerCartanForm j p u₁ * maurerCartanForm k p u₀)) :
    TauCeti.mextDeriv (maurerCartanRoughForm i) =
      (2 : ℝ) • (maurerCartanRoughForm j).wedge (maurerCartanRoughForm k) := by
  funext p; ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.mextDeriv_eq_extDeriv]
  let u₀ : Fin 4 → ℝ := v 0; let u₁ : Fin 4 → ℝ := v 1
  change extDeriv (maurerCartanFlat i) p ![u₀, u₁] =
    (2 : ℝ) * ((maurerCartanRoughForm j).wedge (maurerCartanRoughForm k) p ![v 0, v 1])
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt (differentiableAt_maurerCartanFlat i p),
    TauCeti.RoughForm.wedge_apply_one_one]
  simpa only [maurerCartanRoughForm_apply, Matrix.cons_val_fin_one] using halg p u₀ u₁

/-- First Maurer--Cartan structure equation: `dσ₁ = 2 σ₂ ∧ σ₃` on `Fin 4 → ℝ`. -/
theorem mextDeriv_maurerCartanRoughForm_zero :
    TauCeti.mextDeriv (maurerCartanRoughForm 0) =
      (2 : ℝ) • (maurerCartanRoughForm 1).wedge (maurerCartanRoughForm 2) := by
  refine mextDeriv_maurerCartanRoughForm_helper 0 1 2 fun p u₀ u₁ ↦ ?_
  rw [fderiv_maurerCartanFlat_zero, fderiv_maurerCartanFlat_zero, maurerCartanForm_one_apply,
    maurerCartanForm_one_apply, maurerCartanForm_two_apply, maurerCartanForm_two_apply]; ring

/-- Second Maurer--Cartan structure equation: `dσ₂ = 2 σ₃ ∧ σ₁` on `Fin 4 → ℝ`. -/
theorem mextDeriv_maurerCartanRoughForm_one :
    TauCeti.mextDeriv (maurerCartanRoughForm 1) =
      (2 : ℝ) • (maurerCartanRoughForm 2).wedge (maurerCartanRoughForm 0) := by
  refine mextDeriv_maurerCartanRoughForm_helper 1 2 0 fun p u₀ u₁ ↦ ?_
  rw [fderiv_maurerCartanFlat_one, fderiv_maurerCartanFlat_one, maurerCartanForm_two_apply,
    maurerCartanForm_two_apply, maurerCartanForm_zero_apply, maurerCartanForm_zero_apply]; ring

/-- Third Maurer--Cartan structure equation: `dσ₃ = 2 σ₁ ∧ σ₂` on `Fin 4 → ℝ`. -/
theorem mextDeriv_maurerCartanRoughForm_two :
    TauCeti.mextDeriv (maurerCartanRoughForm 2) =
      (2 : ℝ) • (maurerCartanRoughForm 0).wedge (maurerCartanRoughForm 1) := by
  refine mextDeriv_maurerCartanRoughForm_helper 2 0 1 fun p u₀ u₁ ↦ ?_
  rw [fderiv_maurerCartanFlat_two, fderiv_maurerCartanFlat_two, maurerCartanForm_zero_apply,
    maurerCartanForm_zero_apply, maurerCartanForm_one_apply, maurerCartanForm_one_apply]
  have hsc : Real.sin (p 3) ^ 2 + Real.cos (p 3) ^ 2 = 1 := Real.sin_sq_add_cos_sq (p 3)
  linear_combination (1 / 2 * Real.sin (p 1) * (u₀ 1 * u₁ 2 - u₁ 1 * u₀ 2)) * hsc

private theorem mextDerivₗ_maurerCartanSmoothForm_helper (i j k : Fin 3)
    (h : TauCeti.mextDeriv (maurerCartanRoughForm i) =
      (2 : ℝ) • (maurerCartanRoughForm j).wedge (maurerCartanRoughForm k)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanSmoothForm i) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (maurerCartanSmoothForm j)
        (maurerCartanSmoothForm k) := by
  apply TauCeti.SmoothBundleForm.ext; intro p v
  simpa only [TauCeti.mextDerivₗ_apply, Submodule.coe_smul, TauCeti.SmoothForm.coe_wedge,
    maurerCartanSmoothForm_coe] using DFunLike.congr_fun (congrFun h p) v

/-- Bundled smooth first Maurer--Cartan equation `dσ₁ = 2 σ₂ ∧ σ₃` on `Fin 4 → ℝ`. -/
theorem mextDerivₗ_maurerCartanSmoothForm_zero :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanSmoothForm 0) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (maurerCartanSmoothForm 1)
        (maurerCartanSmoothForm 2) :=
  mextDerivₗ_maurerCartanSmoothForm_helper 0 1 2 mextDeriv_maurerCartanRoughForm_zero

/-- Bundled smooth second Maurer--Cartan equation `dσ₂ = 2 σ₃ ∧ σ₁` on `Fin 4 → ℝ`. -/
theorem mextDerivₗ_maurerCartanSmoothForm_one :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanSmoothForm 1) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (maurerCartanSmoothForm 2) (maurerCartanSmoothForm 0) :=
  mextDerivₗ_maurerCartanSmoothForm_helper 1 2 0 mextDeriv_maurerCartanRoughForm_one

/-- Bundled smooth third Maurer--Cartan equation `dσ₃ = 2 σ₁ ∧ σ₂` on `Fin 4 → ℝ`. -/
theorem mextDerivₗ_maurerCartanSmoothForm_two :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanSmoothForm 2) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (maurerCartanSmoothForm 0) (maurerCartanSmoothForm 1) :=
  mextDerivₗ_maurerCartanSmoothForm_helper 2 0 1 mextDeriv_maurerCartanRoughForm_two

/-- The Maurer--Cartan 1-forms restricted to the regular open coordinate domain `coordDomain r₀`. -/
def maurerCartanDomainForm (r₀ : ℝ) (i : Fin 3) :
    TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (coordDomain r₀) ℝ 1 :=
  TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val (maurerCartanSmoothForm i)

/-- Definitional unfolding of `maurerCartanDomainForm`. -/
theorem maurerCartanDomainForm_def (r₀ : ℝ) (i : Fin 3) :
    maurerCartanDomainForm r₀ i = TauCeti.SmoothForm.mpullback Subtype.val
      contMDiff_subtype_val (maurerCartanSmoothForm i) := rfl

/-- Evaluation of `maurerCartanDomainForm` on a 1-tuple of tangent vectors. -/
@[simp, grind =]
theorem maurerCartanDomainForm_apply (r₀ : ℝ) (i : Fin 3) (x : coordDomain r₀)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (maurerCartanDomainForm r₀ i).1 x v =
      maurerCartanForm i (x : Fin 4 → ℝ) (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x (v 0)) := by
  rw [maurerCartanDomainForm_def, TauCeti.SmoothForm.mpullback_apply,
    TauCeti.Manifold.mfderiv_subtype_val]
  simp only [ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl

private theorem mextDerivₗ_maurerCartanDomainForm_helper (r₀ : ℝ) (i j k : Fin 3)
    (h : TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanSmoothForm i) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (maurerCartanSmoothForm j) (maurerCartanSmoothForm k)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanDomainForm r₀ i) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge
        (maurerCartanDomainForm r₀ j) (maurerCartanDomainForm r₀ k) := by
  simp only [maurerCartanDomainForm_def]
  rw [TauCeti.SmoothForm.mextDerivₗ_mpullback (Subtype.val : coordDomain r₀ → Fin 4 → ℝ)
      contMDiff_subtype_val 1 (maurerCartanSmoothForm i), h, map_smul,
    TauCeti.SmoothForm.mpullback_wedge]

/-- First Maurer--Cartan structure equation on `coordDomain r₀`. -/
theorem mextDerivₗ_maurerCartanDomainForm_zero (r₀ : ℝ) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanDomainForm r₀ 0) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge
        (maurerCartanDomainForm r₀ 1) (maurerCartanDomainForm r₀ 2) :=
  mextDerivₗ_maurerCartanDomainForm_helper r₀ 0 1 2 mextDerivₗ_maurerCartanSmoothForm_zero

/-- Second Maurer--Cartan structure equation on `coordDomain r₀`. -/
theorem mextDerivₗ_maurerCartanDomainForm_one (r₀ : ℝ) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanDomainForm r₀ 1) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge
        (maurerCartanDomainForm r₀ 2) (maurerCartanDomainForm r₀ 0) :=
  mextDerivₗ_maurerCartanDomainForm_helper r₀ 1 2 0 mextDerivₗ_maurerCartanSmoothForm_one

/-- Third Maurer--Cartan structure equation on `coordDomain r₀`. -/
theorem mextDerivₗ_maurerCartanDomainForm_two (r₀ : ℝ) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanDomainForm r₀ 2) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge
        (maurerCartanDomainForm r₀ 0) (maurerCartanDomainForm r₀ 1) :=
  mextDerivₗ_maurerCartanDomainForm_helper r₀ 2 0 1 mextDerivₗ_maurerCartanSmoothForm_two

section WithMetricMC

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- The Maurer--Cartan 1-forms pulled back to `TauCeti.WithMetric (ehMetric ...)` along
`ehCoord`. -/
def ehMaurerCartanForm (i : Fin 3) :
    TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℝ)
      (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) ℝ 1 :=
  TauCeti.SmoothForm.mpullback (ehCoord hr₀ hf_smooth hf_pos)
    (contMDiff_ehCoord hr₀ hf_smooth hf_pos) (maurerCartanSmoothForm i)

/-- Definitional unfolding of `ehMaurerCartanForm`. -/
theorem ehMaurerCartanForm_def (i : Fin 3) :
    ehMaurerCartanForm hr₀ hf_smooth hf_pos i =
      TauCeti.SmoothForm.mpullback (ehCoord hr₀ hf_smooth hf_pos)
        (contMDiff_ehCoord hr₀ hf_smooth hf_pos) (maurerCartanSmoothForm i) := rfl

/-- Evaluation of `ehMaurerCartanForm` on a 1-tuple of tangent vectors. -/
@[simp, grind =]
theorem ehMaurerCartanForm_apply (i : Fin 3)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (ehMaurerCartanForm hr₀ hf_smooth hf_pos i).1 x v =
      maurerCartanForm i (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x (v 0)) := by
  rw [ehMaurerCartanForm_def, TauCeti.SmoothForm.mpullback_apply]
  simp only [mfderiv_ehCoord_apply]; rfl

private theorem mextDerivₗ_ehMaurerCartanForm_helper (i j k : Fin 3)
    (h : TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (maurerCartanSmoothForm i) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (maurerCartanSmoothForm j)
        (maurerCartanSmoothForm k)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehMaurerCartanForm hr₀ hf_smooth hf_pos i) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (ehMaurerCartanForm hr₀ hf_smooth hf_pos j)
        (ehMaurerCartanForm hr₀ hf_smooth hf_pos k) :=
  (TauCeti.SmoothForm.mextDerivₗ_mpullback (ehCoord hr₀ hf_smooth hf_pos)
    (contMDiff_ehCoord hr₀ hf_smooth hf_pos) 1 (maurerCartanSmoothForm i)).trans <|
    (congrArg (TauCeti.SmoothForm.mpullback (ehCoord hr₀ hf_smooth hf_pos)
      (contMDiff_ehCoord hr₀ hf_smooth hf_pos)) h).trans <|
    (map_smul (TauCeti.SmoothForm.mpullback (ehCoord hr₀ hf_smooth hf_pos)
      (contMDiff_ehCoord hr₀ hf_smooth hf_pos)) (2 : ℝ) _).trans <|
    congrArg ((2 : ℝ) • ·) (TauCeti.SmoothForm.mpullback_wedge (ehCoord hr₀ hf_smooth hf_pos)
      (contMDiff_ehCoord hr₀ hf_smooth hf_pos) (maurerCartanSmoothForm j)
      (maurerCartanSmoothForm k))

/-- First Maurer--Cartan structure equation on `TauCeti.WithMetric (ehMetric ...)`. -/
theorem mextDerivₗ_ehMaurerCartanForm_zero :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehMaurerCartanForm hr₀ hf_smooth hf_pos 0) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (ehMaurerCartanForm hr₀ hf_smooth hf_pos 1)
        (ehMaurerCartanForm hr₀ hf_smooth hf_pos 2) :=
  mextDerivₗ_ehMaurerCartanForm_helper hr₀ hf_smooth hf_pos 0 1 2
    mextDerivₗ_maurerCartanSmoothForm_zero

/-- Second Maurer--Cartan structure equation on `TauCeti.WithMetric (ehMetric ...)`. -/
theorem mextDerivₗ_ehMaurerCartanForm_one :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehMaurerCartanForm hr₀ hf_smooth hf_pos 1) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (ehMaurerCartanForm hr₀ hf_smooth hf_pos 2)
        (ehMaurerCartanForm hr₀ hf_smooth hf_pos 0) :=
  mextDerivₗ_ehMaurerCartanForm_helper hr₀ hf_smooth hf_pos 1 2 0
    mextDerivₗ_maurerCartanSmoothForm_one

/-- Third Maurer--Cartan structure equation on `TauCeti.WithMetric (ehMetric ...)`. -/
theorem mextDerivₗ_ehMaurerCartanForm_two :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehMaurerCartanForm hr₀ hf_smooth hf_pos 2) =
      (2 : ℝ) • TauCeti.SmoothForm.wedge (ehMaurerCartanForm hr₀ hf_smooth hf_pos 0)
        (ehMaurerCartanForm hr₀ hf_smooth hf_pos 1) :=
  mextDerivₗ_ehMaurerCartanForm_helper hr₀ hf_smooth hf_pos 2 0 1
    mextDerivₗ_maurerCartanSmoothForm_two

end WithMetricMC

end MaurerCartan

/-! ### 2. Coframe 1-Forms and Exterior Derivatives -/

section CoframeForms

/-- The orthonormal coframe 1-forms `e⁰, e¹, e², e³` on `Fin 4 → ℝ` as `TauCeti.RoughForm`s. -/
def coframeRoughForm (f : ℝ → ℝ) (a : Fin 4) :
    TauCeti.RoughForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1 :=
  fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
    (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) ℝ 0
    ((coframeForm f a p).comp (NormedSpace.fromTangentSpace p).toContinuousLinearMap)

/-- Definitional unfolding of `coframeRoughForm`. -/
theorem coframeRoughForm_def (f : ℝ → ℝ) (a : Fin 4) :
    coframeRoughForm f a = fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) ℝ 0
      ((coframeForm f a p).comp (NormedSpace.fromTangentSpace p).toContinuousLinearMap) :=
  rfl

/-- Evaluation of `coframeRoughForm` on a 1-tuple of tangent vectors. -/
@[simp, grind =]
theorem coframeRoughForm_apply (f : ℝ → ℝ) (a : Fin 4) (p : Fin 4 → ℝ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p) :
    coframeRoughForm f a p v = coframeForm f a p (v 0) :=
  rfl

private def coframeFlat (f : ℝ → ℝ) (a : Fin 4) (p : Fin 4 → ℝ) :
    (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 4 → ℝ) ℝ 0 (coframeForm f a p)

private theorem coframeRoughForm_eq_flat (f : ℝ → ℝ) (a : Fin 4) :
    (fun p ↦ (coframeRoughForm f a p : (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) =
      coframeFlat f a := by
  funext p; ext v; rfl

private theorem contDiffOn_coframeFlat {r₀ : ℝ} {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r) (a : Fin 4) :
    ContDiffOn ℝ ∞ (coframeFlat f a) (coordDomain r₀ : Set (Fin 4 → ℝ)) := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  change ContDiffOn ℝ ∞ (L ∘ coframeForm f a) (coordDomain r₀ : Set (Fin 4 → ℝ))
  exact L.contDiff.comp_contDiffOn (contDiffOn_coframeForm hf_smooth hf_pos a)

/-- Each `coframeRoughForm f a` is `C^∞` as a bundle section at every point of `coordDomain r₀`. -/
theorem contMDiffAt_coframeRoughForm {r₀ : ℝ} {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (a : Fin 4) {p : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) :
    ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) y (coframeRoughForm f a y)) p := by
  refine TauCeti.contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  have hin : (coframeRoughForm f a).inChartAt p = coframeFlat f a := by
    funext z; ext v; rw [TauCeti.RoughForm.inChartAt_apply]; simp [coframeFlat]; rfl
  rw [hin]
  exact ((contDiffOn_coframeFlat hf_smooth hf_pos a p hp).contDiffAt
    ((coordDomain r₀).isOpen.mem_nhds hp)).contDiffWithinAt

private theorem hasDerivAt_profile_of_mem {r₀ : ℝ} {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) {p : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) :
    HasDerivAt f (deriv f (p 0)) (p 0) := by
  have hr : p 0 ∈ Set.Ioi r₀ := ((mem_coordDomain_iff r₀ p).1 hp).1
  exact ((hf_smooth _ hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt
    (by simp) |>.hasDerivAt

private theorem hasFDerivAt_coordZero {g : ℝ → ℝ} {g' : ℝ} {p : Fin 4 → ℝ}
    (hg : HasDerivAt g g' (p 0)) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ g (y 0))
      (g' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) p := by
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt (x := p)
  refine (hg.hasFDerivAt.comp p hproj).congr_fderiv ?_
  ext v; simp [mul_comm]

/-- Exterior derivative of `e⁰ = f(r)⁻¹ dr` on `coordDomain r₀`: `de⁰ = 0`. -/
theorem mextDeriv_coframeRoughForm_zero {r₀ : ℝ} {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    {p : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) :
    TauCeti.mextDeriv (coframeRoughForm f 0) p = 0 := by
  ext v; have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.mextDeriv_eq_extDeriv]
  let u₀ : Fin 4 → ℝ := v 0; let u₁ : Fin 4 → ℝ := v 1
  change extDeriv (fun q ↦ (coframeRoughForm f 0 q : (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) p
    ![u₀, u₁] = 0
  rw [coframeRoughForm_eq_flat]
  let drFlat : (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 4 → ℝ) ℝ 0
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)
  have hdr : coframeFlat f 0 = fun y : Fin 4 → ℝ ↦ (f (y 0))⁻¹ • drFlat := by
    funext y; ext w; exact coframeForm_zero_apply f y (w 0)
  have hinv_has : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (f (y 0))⁻¹)
      ((-(deriv f (p 0) / f (p 0) ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) p := by
    refine (hasFDerivAt_coordZero ((hasDerivAt_profile_of_mem hf_smooth hp).inv
      (hf_pos _ ((mem_coordDomain_iff r₀ p).1 hp).1).ne')).congr_fderiv ?_
    ext w; simp [neg_div]
  rw [hdr]
  change extDeriv ((fun y : Fin 4 → ℝ ↦ (f (y 0))⁻¹) • fun _ ↦ drFlat) p ![u₀, u₁] = 0
  rw [TauCeti.extDeriv_function_smul hinv_has.differentiableAt (differentiableAt_const drFlat),
    ContinuousAlternatingMap.extDeriv_const]
  simp only [Pi.zero_apply, ContinuousAlternatingMap.smul_apply, smul_zero, zero_add, smul_eq_mul,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair, ContinuousLinearMap.smulRight_apply,
    hinv_has.fderiv, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, drFlat,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]; ring

private theorem mextDeriv_radial_smul_maurerCartanFlat {f : ℝ → ℝ} {p : Fin 4 → ℝ}
    (a : Fin 4) (i j k : Fin 3) (g : ℝ → ℝ) (g' c₁ c₂ : ℝ) (b₁ b₂ c₁' c₂' : Fin 4)
    (hsplit : coframeFlat f a = (fun y : Fin 4 → ℝ ↦ g (y 0)) • maurerCartanFlat i)
    (hg : HasDerivAt g g' (p 0))
    (hmc : TauCeti.mextDeriv (maurerCartanRoughForm i) =
      (2 : ℝ) • (maurerCartanRoughForm j).wedge (maurerCartanRoughForm k))
    (halg : ∀ v₀ v₁ : Fin 4 → ℝ,
      g (p 0) * (2 * (maurerCartanForm j p v₀ * maurerCartanForm k p v₁ -
        maurerCartanForm j p v₁ * maurerCartanForm k p v₀)) +
      (g' * v₀ 0 * maurerCartanForm i p v₁ - g' * v₁ 0 * maurerCartanForm i p v₀) =
      c₁ * (coframeForm f b₁ p v₀ * coframeForm f b₂ p v₁ -
        coframeForm f b₁ p v₁ * coframeForm f b₂ p v₀) +
      c₂ * (coframeForm f c₁' p v₀ * coframeForm f c₂' p v₁ -
        coframeForm f c₁' p v₁ * coframeForm f c₂' p v₀)) :
    TauCeti.mextDeriv (coframeRoughForm f a) p =
      c₁ • (coframeRoughForm f b₁).wedge (coframeRoughForm f b₂) p +
        c₂ • (coframeRoughForm f c₁').wedge (coframeRoughForm f c₂') p := by
  have hg_fderiv := hasFDerivAt_coordZero hg
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.mextDeriv_eq_extDeriv]
  let u₀ : Fin 4 → ℝ := v 0; let u₁ : Fin 4 → ℝ := v 1
  change extDeriv (coframeFlat f a) p ![u₀, u₁] =
    c₁ * ((coframeRoughForm f b₁).wedge (coframeRoughForm f b₂) p ![v 0, v 1]) +
      c₂ * ((coframeRoughForm f c₁').wedge (coframeRoughForm f c₂') p ![v 0, v 1])
  rw [hsplit, TauCeti.extDeriv_function_smul hg_fderiv.differentiableAt
      (differentiableAt_maurerCartanFlat i p)]
  have hmc_flat : extDeriv (maurerCartanFlat i) p =
      (2 : ℝ) • (maurerCartanRoughForm j).wedge (maurerCartanRoughForm k) p := by
    rw [← maurerCartanRoughForm_eq_flat i, ← TauCeti.mextDeriv_eq_extDeriv, hmc]; rfl
  rw [hmc_flat, hg_fderiv.fderiv]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply]
  change g (p 0) * (2 * ((maurerCartanRoughForm j).wedge (maurerCartanRoughForm k) p
      ![v 0, v 1])) +
      (g' * u₀ 0 * maurerCartanForm i p u₁ - g' * u₁ 0 * maurerCartanForm i p u₀) = _
  rw [TauCeti.RoughForm.wedge_apply_one_one, TauCeti.RoughForm.wedge_apply_one_one,
    TauCeti.RoughForm.wedge_apply_one_one]
  exact halg u₀ u₁

/-- Exterior derivative of `e¹ = r σ₁` on `coordDomain r₀`:
`de¹ = (f / r) e⁰ ∧ e¹ + (2 / (r f)) e² ∧ e³`. -/
theorem mextDeriv_coframeRoughForm_one {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_pos : ∀ r, r₀ < r → 0 < f r) {p : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) :
    TauCeti.mextDeriv (coframeRoughForm f 1) p =
      (f (p 0) / p 0) • (coframeRoughForm f 0).wedge (coframeRoughForm f 1) p +
        (2 / (p 0 * f (p 0))) • (coframeRoughForm f 2).wedge (coframeRoughForm f 3) p := by
  refine mextDeriv_radial_smul_maurerCartanFlat 1 0 1 2 id 1
    (f (p 0) / p 0) (2 / (p 0 * f (p 0))) 0 1 2 3
    (by funext y; ext w; exact coframeForm_one_apply f y (w 0))
    (hasDerivAt_id (p 0)) mextDeriv_maurerCartanRoughForm_zero fun v₀ v₁ ↦ ?_
  simp only [id, coframeForm_zero_apply, coframeForm_one_apply, coframeForm_two_apply,
    coframeForm_three_apply]
  field_simp [(coordDomain_r_pos hr₀ hp).ne', (hf_pos _ ((mem_coordDomain_iff r₀ p).1 hp).1).ne']
  ring

/-- Exterior derivative of `e² = r σ₂` on `coordDomain r₀`:
`de² = (f / r) e⁰ ∧ e² + (2 / (r f)) e³ ∧ e¹`. -/
theorem mextDeriv_coframeRoughForm_two {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_pos : ∀ r, r₀ < r → 0 < f r) {p : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) :
    TauCeti.mextDeriv (coframeRoughForm f 2) p =
      (f (p 0) / p 0) • (coframeRoughForm f 0).wedge (coframeRoughForm f 2) p +
        (2 / (p 0 * f (p 0))) • (coframeRoughForm f 3).wedge (coframeRoughForm f 1) p := by
  refine mextDeriv_radial_smul_maurerCartanFlat 2 1 2 0 id 1
    (f (p 0) / p 0) (2 / (p 0 * f (p 0))) 0 2 3 1
    (by funext y; ext w; exact coframeForm_two_apply f y (w 0))
    (hasDerivAt_id (p 0)) mextDeriv_maurerCartanRoughForm_one fun v₀ v₁ ↦ ?_
  simp only [id, coframeForm_zero_apply, coframeForm_one_apply, coframeForm_two_apply,
    coframeForm_three_apply]
  field_simp [(coordDomain_r_pos hr₀ hp).ne', (hf_pos _ ((mem_coordDomain_iff r₀ p).1 hp).1).ne']
  ring

/-- Exterior derivative of `e³ = r f σ₃` on `coordDomain r₀`:
`de³ = (f / r + f') e⁰ ∧ e³ + (2 f / r) e¹ ∧ e²`. -/
theorem mextDeriv_coframeRoughForm_three {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    {p : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀) :
    TauCeti.mextDeriv (coframeRoughForm f 3) p =
      (f (p 0) / p 0 + deriv f (p 0)) • (coframeRoughForm f 0).wedge (coframeRoughForm f 3) p +
        (2 * f (p 0) / p 0) • (coframeRoughForm f 1).wedge (coframeRoughForm f 2) p := by
  refine mextDeriv_radial_smul_maurerCartanFlat 3 2 0 1 (fun r ↦ r * f r)
    (1 * f (p 0) + p 0 * deriv f (p 0))
    (f (p 0) / p 0 + deriv f (p 0)) (2 * f (p 0) / p 0) 0 3 1 2
    (by funext y; ext w; exact coframeForm_three_apply f y (w 0))
    ((hasDerivAt_id (p 0)).mul (hasDerivAt_profile_of_mem hf_smooth hp))
    mextDeriv_maurerCartanRoughForm_two fun v₀ v₁ ↦ ?_
  simp only [coframeForm_zero_apply, coframeForm_one_apply, coframeForm_two_apply,
    coframeForm_three_apply]
  field_simp [(coordDomain_r_pos hr₀ hp).ne', (hf_pos _ ((mem_coordDomain_iff r₀ p).1 hp).1).ne']
  ring

section WithMetricCoframe

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- The orthonormal coframe 1-forms `e⁰, e¹, e², e³` on `TauCeti.WithMetric (ehMetric ...)`. -/
def ehCoframeForm (a : Fin 4) :
    TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℝ)
      (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) ℝ 1 :=
  ⟨TauCeti.mpullback 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (ehCoord hr₀ hf_smooth hf_pos) (coframeRoughForm f a),
    TauCeti.IsSmoothForm.mem_smoothBundleForms <| (TauCeti.isSmoothForm_def _ _).2 fun x ↦
      (contMDiffAt_coframeRoughForm hf_smooth hf_pos a
        (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x)).mpullback_form
        ((contMDiff_ehCoord hr₀ hf_smooth hf_pos) x) le_rfl⟩

/-- Definitional unfolding of `ehCoframeForm`. -/
theorem ehCoframeForm_def (a : Fin 4) :
    (ehCoframeForm hr₀ hf_smooth hf_pos a).1 =
      TauCeti.mpullback 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
        (ehCoord hr₀ hf_smooth hf_pos) (coframeRoughForm f a) := rfl

/-- Evaluation of `ehCoframeForm` on a 1-tuple of tangent vectors. -/
@[simp, grind =]
theorem ehCoframeForm_apply (a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x v =
      coframeForm f a (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x (v 0)) := by
  rw [ehCoframeForm_def, TauCeti.mpullback_apply]; simp only [mfderiv_ehCoord_apply]; rfl

/-- Duality between `ehCoframeForm` and `ehFrame`: `eᵃ(E_b) = δ_{ab}`. -/
@[grind =]
theorem ehCoframeForm_ehFrame (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![ehFrame hr₀ hf_smooth hf_pos b x] =
      if a = b then 1 else 0 := by
  rw [ehCoframeForm_apply]; exact ehFrame_coframeForm hr₀ hf_smooth hf_pos a b x

/-- `ehCoframeForm` equals the frame coefficient functional of `isLocalFrameOn_ehFrame`. -/
theorem ehCoframeForm_eq_coeff (a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v] =
      (isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).coeff a x v := by
  rw [ehCoframeForm_apply, coeff_isLocalFrameOn_ehFrame]; rfl

/-- Every tangent vector expands in `ehFrame` with coefficients given by `ehCoframeForm`. -/
theorem eq_sum_ehCoframeForm_smul_ehFrame
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v = ∑ a : Fin 4,
      (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v] • ehFrame hr₀ hf_smooth hf_pos a x := by
  simpa only [ehCoframeForm_apply, Matrix.cons_val_fin_one] using
    eq_sum_coframeForm_smul_ehFrame hr₀ hf_smooth hf_pos x v

private theorem mextDeriv_ehCoframeForm_eq_comp (a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (η : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos x) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : TauCeti.mextDeriv (coframeRoughForm f a) (ehCoord hr₀ hf_smooth hf_pos x) = η) :
    TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x =
      η.compContinuousLinearMap
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x) := by
  rw [ehCoframeForm_def,
    ← TauCeti.mpullback_mextDeriv_at ((contMDiff_ehCoord hr₀ hf_smooth hf_pos x).of_le (by simp))
      ((contMDiffAt_coframeRoughForm hf_smooth hf_pos a
        (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x)).of_le (by simp))]
  ext v
  simp only [TauCeti.mpullback_apply, hη, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

private theorem ehCoframeForm_wedge_eval (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (((ehCoframeForm hr₀ hf_smooth hf_pos a).wedge
        (ehCoframeForm hr₀ hf_smooth hf_pos b)).1 x ![v₀, v₁] : ℝ) =
      (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v₀] *
          (ehCoframeForm hr₀ hf_smooth hf_pos b).1 x ![v₁] -
        (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v₁] *
          (ehCoframeForm hr₀ hf_smooth hf_pos b).1 x ![v₀] :=
  TauCeti.SmoothForm.wedge_apply_one_one
    (ehCoframeForm hr₀ hf_smooth hf_pos a) (ehCoframeForm hr₀ hf_smooth hf_pos b) x v₀ v₁

private theorem pullback_wedge_coframeRoughForm_apply (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (((coframeRoughForm f a).wedge (coframeRoughForm f b)
        (ehCoord hr₀ hf_smooth hf_pos x))
        (⇑(mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x) ∘ v) : ℝ) =
      ((ehCoframeForm hr₀ hf_smooth hf_pos a).wedge
        (ehCoframeForm hr₀ hf_smooth hf_pos b)).1 x v := by
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  have hfn : (⇑(mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x) ∘
      ![v 0, v 1]) =
      ![mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x (v 0),
        mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x (v 1)] := by
    funext i; fin_cases i <;> rfl
  have hL := (congrArg (fun u ↦ (((coframeRoughForm f a).wedge (coframeRoughForm f b)
      (ehCoord hr₀ hf_smooth hf_pos x)) u : ℝ)) hfn).trans
    (TauCeti.RoughForm.wedge_apply_one_one (coframeRoughForm f a) (coframeRoughForm f b)
      (ehCoord hr₀ hf_smooth hf_pos x)
      (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x (v 0))
      (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x (v 1)))
  simp only [coframeRoughForm_apply, Matrix.cons_val_fin_one, mfderiv_ehCoord_apply] at hL
  have hR := (ehCoframeForm_wedge_eval hr₀ hf_smooth hf_pos a b x (v 0) (v 1)).trans <|
    congrArg₂ (· - ·)
      (congrArg₂ (· * ·) (ehCoframeForm_apply hr₀ hf_smooth hf_pos a x ![v 0])
        (ehCoframeForm_apply hr₀ hf_smooth hf_pos b x ![v 1]))
      (congrArg₂ (· * ·) (ehCoframeForm_apply hr₀ hf_smooth hf_pos a x ![v 1])
        (ehCoframeForm_apply hr₀ hf_smooth hf_pos b x ![v 0]))
  exact hL.trans hR.symm

private theorem mextDeriv_ehCoframeForm_linear_comb (a b₁ b₂ c₁ c₂ : Fin 4) (s₁ s₂ : ℝ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (hm : TauCeti.mextDeriv (coframeRoughForm f a) (ehCoord hr₀ hf_smooth hf_pos x) =
      s₁ • (coframeRoughForm f b₁).wedge (coframeRoughForm f b₂)
          (ehCoord hr₀ hf_smooth hf_pos x) +
        s₂ • (coframeRoughForm f c₁).wedge (coframeRoughForm f c₂)
          (ehCoord hr₀ hf_smooth hf_pos x)) :
    TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x =
      s₁ • ((ehCoframeForm hr₀ hf_smooth hf_pos b₁).wedge
          (ehCoframeForm hr₀ hf_smooth hf_pos b₂)).1 x +
        s₂ • ((ehCoframeForm hr₀ hf_smooth hf_pos c₁).wedge
          (ehCoframeForm hr₀ hf_smooth hf_pos c₂)).1 x := by
  ext v
  refine (congrArg (fun η ↦ (η v : ℝ))
    (mextDeriv_ehCoframeForm_eq_comp hr₀ hf_smooth hf_pos a x _ hm)).trans ?_
  change s₁ * ((coframeRoughForm f b₁).wedge (coframeRoughForm f b₂)
      (ehCoord hr₀ hf_smooth hf_pos x)
      (⇑(mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x) ∘ v) : ℝ) +
    s₂ * ((coframeRoughForm f c₁).wedge (coframeRoughForm f c₂)
      (ehCoord hr₀ hf_smooth hf_pos x)
      (⇑(mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x) ∘ v) : ℝ) = _
  exact congrArg₂ (· + ·)
    (congrArg (s₁ * ·) (pullback_wedge_coframeRoughForm_apply hr₀ hf_smooth hf_pos b₁ b₂ x v))
    (congrArg (s₂ * ·) (pullback_wedge_coframeRoughForm_apply hr₀ hf_smooth hf_pos c₁ c₂ x v))

/-- Exterior derivative of `ehCoframeForm ... 0`: `de⁰ = 0`. -/
theorem mextDerivₗ_ehCoframeForm_zero :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehCoframeForm hr₀ hf_smooth hf_pos 0) = 0 := by
  apply TauCeti.SmoothBundleForm.ext; intro x v
  rw [TauCeti.mextDerivₗ_apply,
    mextDeriv_ehCoframeForm_eq_comp hr₀ hf_smooth hf_pos 0 x 0
      (mextDeriv_coframeRoughForm_zero hf_smooth hf_pos
        (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x))]
  simp

/-- Exterior derivative of `ehCoframeForm ... 1`:
`de¹ = (f / r) e⁰ ∧ e¹ + (2 / (r f)) e² ∧ e³`. -/
theorem mextDeriv_ehCoframeForm_one
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos 1).1 x =
      (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 1)).1 x +
        (2 / (ehCoord hr₀ hf_smooth hf_pos x 0 * f (ehCoord hr₀ hf_smooth hf_pos x 0))) •
          ((ehCoframeForm hr₀ hf_smooth hf_pos 2).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 3)).1 x :=
  mextDeriv_ehCoframeForm_linear_comb hr₀ hf_smooth hf_pos 1 0 1 2 3 _ _ x
    (mextDeriv_coframeRoughForm_one hr₀ hf_pos (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x))

/-- Exterior derivative of `ehCoframeForm ... 2`:
`de² = (f / r) e⁰ ∧ e² + (2 / (r f)) e³ ∧ e¹`. -/
theorem mextDeriv_ehCoframeForm_two
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos 2).1 x =
      (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 2)).1 x +
        (2 / (ehCoord hr₀ hf_smooth hf_pos x 0 * f (ehCoord hr₀ hf_smooth hf_pos x 0))) •
          ((ehCoframeForm hr₀ hf_smooth hf_pos 3).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 1)).1 x :=
  mextDeriv_ehCoframeForm_linear_comb hr₀ hf_smooth hf_pos 2 0 2 3 1 _ _ x
    (mextDeriv_coframeRoughForm_two hr₀ hf_pos (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x))

/-- Exterior derivative of `ehCoframeForm ... 3`:
`de³ = (f / r + f') e⁰ ∧ e³ + (2 f / r) e¹ ∧ e²`. -/
theorem mextDeriv_ehCoframeForm_three
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x =
      (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 +
          deriv f (ehCoord hr₀ hf_smooth hf_pos x 0)) •
          ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 3)).1 x +
        (2 * f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ((ehCoframeForm hr₀ hf_smooth hf_pos 1).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos 2)).1 x :=
  mextDeriv_ehCoframeForm_linear_comb hr₀ hf_smooth hf_pos 3 0 3 1 2 _ _ x
    (mextDeriv_coframeRoughForm_three hr₀ hf_smooth hf_pos
      (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x))

private theorem mvfderiv_radial_comp_ehCoord_apply {g : ℝ → ℝ}
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (hg : DifferentiableAt ℝ g (ehCoord hr₀ hf_smooth hf_pos x 0))
    (w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ g (ehCoord hr₀ hf_smooth hf_pos y 0)) x w =
      (deriv g (ehCoord hr₀ hf_smooth hf_pos x 0) * f (ehCoord hr₀ hf_smooth hf_pos x 0)) *
        ((ehCoframeForm hr₀ hf_smooth hf_pos 0).1 x ![w] : ℝ) := by
  have hcomp : (fun y : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) ↦
        g (ehCoord hr₀ hf_smooth hf_pos y 0)) =
      (fun p : Fin 4 → ℝ ↦ g (p 0)) ∘ ehCoord hr₀ hf_smooth hf_pos := rfl
  have hdiff : DifferentiableAt ℝ (fun p : Fin 4 → ℝ ↦ g (p 0))
      (ehCoord hr₀ hf_smooth hf_pos x) :=
    (hasFDerivAt_coordZero hg.hasDerivAt).differentiableAt
  rw [hcomp, mvfderiv_comp_ehCoord hr₀ hf_smooth hf_pos hdiff,
    (hasFDerivAt_coordZero hg.hasDerivAt).fderiv]
  simp only [ehCoframeForm_apply, Matrix.cons_val_zero, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [coframeForm_zero_apply]
  have hf0 : f (ehCoord hr₀ hf_smooth hf_pos x 0) ≠ 0 :=
    (hf_pos _ ((mem_coordDomain_iff r₀ _).1 (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x)).1).ne'
  field_simp [hf0]

/-- Exterior derivative of a radial function `g(r)` along `ehCoord`:
`d(g ∘ r) = (g'(r) f(r)) e⁰`. -/
theorem mextDeriv_ofFunction_radial_comp_ehCoord {g : ℝ → ℝ}
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (hg : DifferentiableAt ℝ g (ehCoord hr₀ hf_smooth hf_pos x 0)) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin 4 → ℝ)
        (fun y ↦ g (ehCoord hr₀ hf_smooth hf_pos y 0))) x =
      (deriv g (ehCoord hr₀ hf_smooth hf_pos x 0) * f (ehCoord hr₀ hf_smooth hf_pos x 0)) •
        (ehCoframeForm hr₀ hf_smooth hf_pos 0).1 x := by
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, TauCeti.mextDeriv_ofFunction_apply]
  have h := mvfderiv_radial_comp_ehCoord_apply hr₀ hf_smooth hf_pos x hg (v 0)
  rw [mvfderiv_apply_eq_mfderiv_apply] at h
  exact h

private theorem smul_wedge_alg (c m0 m1 e00 e01 ea0 ea1 g0 d : ℝ)
    (h0 : m0 = c * e00) (h1 : m1 = c * e01) :
    (m0 * ea1 - m1 * ea0) + g0 * d = c * (e00 * ea1 - e01 * ea0) + g0 * d := by
  rw [h0, h1]; ring

/-- Exterior derivative of a radial scalar multiple `g(r) • eᵃ` on
`TauCeti.WithMetric (ehMetric ...)`: `d(g(r) eᵃ) = (g'(r) f(r)) e⁰ ∧ eᵃ + g(r) deᵃ`. -/
theorem mextDeriv_radial_smul_ehCoframeForm {g : ℝ → ℝ} (a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (hg : DifferentiableAt ℝ g (ehCoord hr₀ hf_smooth hf_pos x 0)) :
    TauCeti.mextDeriv (fun y ↦ g (ehCoord hr₀ hf_smooth hf_pos y 0) •
        (ehCoframeForm hr₀ hf_smooth hf_pos a).1 y) x =
      (deriv g (ehCoord hr₀ hf_smooth hf_pos x 0) * f (ehCoord hr₀ hf_smooth hf_pos x 0)) •
          ((ehCoframeForm hr₀ hf_smooth hf_pos 0).wedge
            (ehCoframeForm hr₀ hf_smooth hf_pos a)).1 x +
        g (ehCoord hr₀ hf_smooth hf_pos x 0) •
          TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x := by
  have hgM : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ)
      (fun y ↦ g (ehCoord hr₀ hf_smooth hf_pos y 0)) x :=
    hg.mdifferentiableAt.comp x
      ((contMDiff_ehCoord_component hr₀ hf_smooth hf_pos 0 x).mdifferentiableAt (by simp))
  have haM : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ)
      (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' ((Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) y
        ((ehCoframeForm hr₀ hf_smooth hf_pos a).1 y)) x :=
    (ehCoframeForm hr₀ hf_smooth hf_pos a).contMDiff.mdifferentiableAt (by simp)
  ext v; have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm; rw [hv]
  have hsmul : (TauCeti.mextDeriv (fun y ↦ g (ehCoord hr₀ hf_smooth hf_pos y 0) •
        (ehCoframeForm hr₀ hf_smooth hf_pos a).1 y) x ![v 0, v 1] : ℝ) =
      (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ g (ehCoord hr₀ hf_smooth hf_pos y 0)) x (v 0) *
          ((ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v 1] : ℝ) -
        mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ g (ehCoord hr₀ hf_smooth hf_pos y 0)) x (v 1) *
          ((ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v 0] : ℝ)) +
      g (ehCoord hr₀ hf_smooth hf_pos x 0) *
        (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v 0, v 1] : ℝ) :=
    TauCeti.mextDeriv_fun_smul_apply
      (α := (ehCoframeForm hr₀ hf_smooth hf_pos a).1) hgM haM (v 0) (v 1)
  exact hsmul.trans ((smul_wedge_alg _ _ _ _ _ _ _ _ _
      (mvfderiv_radial_comp_ehCoord_apply hr₀ hf_smooth hf_pos x hg (v 0))
      (mvfderiv_radial_comp_ehCoord_apply hr₀ hf_smooth hf_pos x hg (v 1))).trans
    (congrArg (· + _) (congrArg (_ * ·)
      (ehCoframeForm_wedge_eval hr₀ hf_smooth hf_pos 0 a x (v 0) (v 1)).symm)))

end WithMetricCoframe

end CoframeForms

/-! ### 3. Connection 1-Forms and Cartan's First Structure Equations -/

section ConnectionForms

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- Smooth radial scalar field `x ↦ g(r(x))` on `TauCeti.WithMetric (ehMetric ...)` induced by
a `C^∞` function `g` on `(r₀, ∞)`. -/
def ehRadialMap (g : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioi r₀)) :
    C^∞⟮𝓘(ℝ, Fin 4 → ℝ), TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos); 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x ↦ g (ehCoord hr₀ hf_smooth hf_pos x 0), fun x ↦ by
    have hr : ehCoord hr₀ hf_smooth hf_pos x 0 ∈ Set.Ioi r₀ :=
      ((mem_coordDomain_iff r₀ _).1 (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x)).1
    exact ((hg _ hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).contMDiffAt.comp x
      (contMDiff_ehCoord_component hr₀ hf_smooth hf_pos 0 x)⟩

/-- Definitional unfolding of `ehRadialMap`. -/
theorem ehRadialMap_def (g : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioi r₀)) :
    (ehRadialMap hr₀ hf_smooth hf_pos g hg :
        TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → ℝ) =
      fun x ↦ g (ehCoord hr₀ hf_smooth hf_pos x 0) := rfl

/-- Pointwise evaluation of `ehRadialMap`. -/
@[simp, grind =]
theorem ehRadialMap_apply (g : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioi r₀))
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    ehRadialMap hr₀ hf_smooth hf_pos g hg x = g (ehCoord hr₀ hf_smooth hf_pos x 0) := rfl

/-- Smoothness of the radial ratio `r ↦ f(r) / r` on `(r₀, ∞)`. -/
theorem contDiffOn_fDivR (hr₀ : 0 ≤ r₀) (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ f r / r) (Set.Ioi r₀) :=
  hf_smooth.div contDiffOn_id fun _ hr ↦ (hr₀.trans_lt hr).ne'

/-- Smoothness of `r ↦ f(r) / r + f'(r)` on `(r₀, ∞)`. -/
theorem contDiffOn_fDivRAddDeriv (hr₀ : 0 ≤ r₀) (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ f r / r + deriv f r) (Set.Ioi r₀) :=
  (contDiffOn_fDivR hr₀ hf_smooth).add (hf_smooth.deriv_of_isOpen isOpen_Ioi (by simp))

/-- Smoothness of `r ↦ 2 / (r f(r)) - f(r) / r` on `(r₀, ∞)`. -/
theorem contDiffOn_twoDivRFSubFDivR (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ 2 / (r * f r) - f r / r) (Set.Ioi r₀) :=
  (contDiffOn_const.div (contDiffOn_id.mul hf_smooth) fun r hr ↦
      mul_ne_zero (hr₀.trans_lt hr).ne' (hf_pos r hr).ne').sub (contDiffOn_fDivR hr₀ hf_smooth)

/-- The skew-symmetric Cartan connection 1-forms `ωⁱⱼ` (`ehConnectionForm ... i j`, with upper
index `i` and lower index `j`) satisfying `deⁱ = -∑ⱼ ωⁱⱼ ∧ eʲ` and `ωⁱⱼ = -ωʲᵢ`. -/
def ehConnectionForm (i j : Fin 4) :
    TauCeti.SmoothForm 𝓘(ℝ, Fin 4 → ℝ)
      (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) ℝ 1 :=
  let s1 := TauCeti.SmoothForm.funSMulₗ
    (ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fDivR hr₀ hf_smooth))
    (ehCoframeForm hr₀ hf_smooth hf_pos 1)
  let s2 := TauCeti.SmoothForm.funSMulₗ
    (ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fDivR hr₀ hf_smooth))
    (ehCoframeForm hr₀ hf_smooth hf_pos 2)
  let s3 := TauCeti.SmoothForm.funSMulₗ
    (ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fDivRAddDeriv hr₀ hf_smooth))
    (ehCoframeForm hr₀ hf_smooth hf_pos 3)
  let s4 := TauCeti.SmoothForm.funSMulₗ
    (ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_twoDivRFSubFDivR hr₀ hf_smooth hf_pos))
    (ehCoframeForm hr₀ hf_smooth hf_pos 3)
  match i, j with
  | 1, 0 | 2, 3 => s1 | 0, 1 | 3, 2 => -s1 | 2, 0 | 3, 1 => s2 | 0, 2 | 1, 3 => -s2
  | 3, 0 => s3 | 0, 3 => -s3 | 1, 2 => s4 | 2, 1 => -s4 | _, _ => 0

/-- Definitional unfolding of `ehConnectionForm`. -/
theorem ehConnectionForm_def (i j : Fin 4) :
    ehConnectionForm hr₀ hf_smooth hf_pos i j =
      let s1 := TauCeti.SmoothForm.funSMulₗ
        (ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fDivR hr₀ hf_smooth))
        (ehCoframeForm hr₀ hf_smooth hf_pos 1)
      let s2 := TauCeti.SmoothForm.funSMulₗ
        (ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fDivR hr₀ hf_smooth))
        (ehCoframeForm hr₀ hf_smooth hf_pos 2)
      let s3 := TauCeti.SmoothForm.funSMulₗ
        (ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_fDivRAddDeriv hr₀ hf_smooth))
        (ehCoframeForm hr₀ hf_smooth hf_pos 3)
      let s4 := TauCeti.SmoothForm.funSMulₗ
        (ehRadialMap hr₀ hf_smooth hf_pos _ (contDiffOn_twoDivRFSubFDivR hr₀ hf_smooth hf_pos))
        (ehCoframeForm hr₀ hf_smooth hf_pos 3)
      match i, j with
      | 1, 0 | 2, 3 => s1 | 0, 1 | 3, 2 => -s1 | 2, 0 | 3, 1 => s2 | 0, 2 | 1, 3 => -s2
      | 3, 0 => s3 | 0, 3 => -s3 | 1, 2 => s4 | 2, 1 => -s4 | _, _ => 0 :=
  rfl

/-- Skew-symmetry of the connection 1-forms: `ωⁱⱼ = -ωʲᵢ`. -/
theorem ehConnectionForm_skew (i j : Fin 4) :
    ehConnectionForm hr₀ hf_smooth hf_pos i j = -ehConnectionForm hr₀ hf_smooth hf_pos j i := by
  fin_cases i <;> fin_cases j <;> simp [ehConnectionForm]

/-- Diagonal connection 1-forms vanish: `ωⁱᵢ = 0`. -/
@[simp, grind =]
theorem ehConnectionForm_self (i : Fin 4) :
    ehConnectionForm hr₀ hf_smooth hf_pos i i = 0 := by
  fin_cases i <;> rfl

/-- Pointwise evaluation of all 16 Cartan connection 1-forms `ωⁱⱼ` of Eguchi--Hanson type. -/
@[simp, grind =]
theorem ehConnectionForm_apply (i j : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (ehConnectionForm hr₀ hf_smooth hf_pos i j).1 x v =
      let r := ehCoord hr₀ hf_smooth hf_pos x 0
      match i, j with
      | 1, 0 | 2, 3 => (f r / r) * (ehCoframeForm hr₀ hf_smooth hf_pos 1).1 x v
      | 0, 1 | 3, 2 => -((f r / r) * (ehCoframeForm hr₀ hf_smooth hf_pos 1).1 x v)
      | 2, 0 | 3, 1 => (f r / r) * (ehCoframeForm hr₀ hf_smooth hf_pos 2).1 x v
      | 0, 2 | 1, 3 => -((f r / r) * (ehCoframeForm hr₀ hf_smooth hf_pos 2).1 x v)
      | 3, 0 => (f r / r + deriv f r) * (ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x v
      | 0, 3 => -((f r / r + deriv f r) * (ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x v)
      | 1, 2 => (2 / (r * f r) - f r / r) * (ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x v
      | 2, 1 => -((2 / (r * f r) - f r / r) * (ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x v)
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [ehConnectionForm, TauCeti.SmoothForm.coe_funSMulₗ]

private theorem neg_sum_ehConnectionForm_sum (i : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    ((-∑ j : Fin 4, TauCeti.SmoothForm.wedge
        (ehConnectionForm hr₀ hf_smooth hf_pos i j)
        (ehCoframeForm hr₀ hf_smooth hf_pos j)).1 x ![v₀, v₁] : ℝ) =
      -((((((ehConnectionForm hr₀ hf_smooth hf_pos i 0).1 x ![v₀] : ℝ) *
            ((ehCoframeForm hr₀ hf_smooth hf_pos 0).1 x ![v₁] : ℝ) -
          ((ehConnectionForm hr₀ hf_smooth hf_pos i 0).1 x ![v₁] : ℝ) *
            ((ehCoframeForm hr₀ hf_smooth hf_pos 0).1 x ![v₀] : ℝ)) +
        (((ehConnectionForm hr₀ hf_smooth hf_pos i 1).1 x ![v₀] : ℝ) *
            ((ehCoframeForm hr₀ hf_smooth hf_pos 1).1 x ![v₁] : ℝ) -
          ((ehConnectionForm hr₀ hf_smooth hf_pos i 1).1 x ![v₁] : ℝ) *
            ((ehCoframeForm hr₀ hf_smooth hf_pos 1).1 x ![v₀] : ℝ))) +
        (((ehConnectionForm hr₀ hf_smooth hf_pos i 2).1 x ![v₀] : ℝ) *
            ((ehCoframeForm hr₀ hf_smooth hf_pos 2).1 x ![v₁] : ℝ) -
          ((ehConnectionForm hr₀ hf_smooth hf_pos i 2).1 x ![v₁] : ℝ) *
            ((ehCoframeForm hr₀ hf_smooth hf_pos 2).1 x ![v₀] : ℝ))) +
        (((ehConnectionForm hr₀ hf_smooth hf_pos i 3).1 x ![v₀] : ℝ) *
            ((ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x ![v₁] : ℝ) -
          ((ehConnectionForm hr₀ hf_smooth hf_pos i 3).1 x ![v₁] : ℝ) *
            ((ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x ![v₀] : ℝ))) := by
  simp only [Submodule.coe_neg, Submodule.coe_sum, Pi.neg_apply, Finset.sum_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply]
  refine congrArg (-·) ((Finset.sum_congr rfl fun j _ ↦
    TauCeti.SmoothForm.wedge_apply_one_one
      (ehConnectionForm hr₀ hf_smooth hf_pos i j) (ehCoframeForm hr₀ hf_smooth hf_pos j)
      x v₀ v₁).trans (Fin.sum_univ_four _))

private theorem linear_comb_ehCoframeForm_wedge_apply (a b₁ b₂ c₁ c₂ : Fin 4) (s₁ s₂ : ℝ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
    (hm : TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x =
      s₁ • ((ehCoframeForm hr₀ hf_smooth hf_pos b₁).wedge
          (ehCoframeForm hr₀ hf_smooth hf_pos b₂)).1 x +
        s₂ • ((ehCoframeForm hr₀ hf_smooth hf_pos c₁).wedge
          (ehCoframeForm hr₀ hf_smooth hf_pos c₂)).1 x) :
    (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v₀, v₁] : ℝ) =
      s₁ * (((ehCoframeForm hr₀ hf_smooth hf_pos b₁).1 x ![v₀] : ℝ) *
          ((ehCoframeForm hr₀ hf_smooth hf_pos b₂).1 x ![v₁] : ℝ) -
        ((ehCoframeForm hr₀ hf_smooth hf_pos b₁).1 x ![v₁] : ℝ) *
          ((ehCoframeForm hr₀ hf_smooth hf_pos b₂).1 x ![v₀] : ℝ)) +
      s₂ * (((ehCoframeForm hr₀ hf_smooth hf_pos c₁).1 x ![v₀] : ℝ) *
          ((ehCoframeForm hr₀ hf_smooth hf_pos c₂).1 x ![v₁] : ℝ) -
        ((ehCoframeForm hr₀ hf_smooth hf_pos c₁).1 x ![v₁] : ℝ) *
          ((ehCoframeForm hr₀ hf_smooth hf_pos c₂).1 x ![v₀] : ℝ)) :=
  (congrArg (fun η ↦ (η ![v₀, v₁] : ℝ)) hm).trans (congrArg₂ (· + ·)
    (congrArg (s₁ * ·) (ehCoframeForm_wedge_eval hr₀ hf_smooth hf_pos b₁ b₂ x v₀ v₁))
    (congrArg (s₂ * ·) (ehCoframeForm_wedge_eval hr₀ hf_smooth hf_pos c₁ c₂ x v₀ v₁)))

private theorem mextDeriv_ehCoframeForm_neg_sum_zero
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos 0).1 x ![v₀, v₁] : ℝ) =
      ((-∑ j : Fin 4, TauCeti.SmoothForm.wedge (ehConnectionForm hr₀ hf_smooth hf_pos 0 j)
          (ehCoframeForm hr₀ hf_smooth hf_pos j)).1 x ![v₀, v₁] : ℝ) := by
  have h0 : (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos 0).1 x ![v₀, v₁] : ℝ) = 0 :=
    congrArg (fun η ↦ (η ![v₀, v₁] : ℝ)) <| congrFun
      ((TauCeti.mextDerivₗ_apply 𝓘(ℝ, Fin 4 → ℝ) 1
          (ehCoframeForm hr₀ hf_smooth hf_pos 0)).symm.trans
        (congrArg Subtype.val (mextDerivₗ_ehCoframeForm_zero hr₀ hf_smooth hf_pos))) x
  refine h0.trans ((neg_sum_ehConnectionForm_sum hr₀ hf_smooth hf_pos 0 x v₀ v₁).trans ?_).symm
  simp only [ehConnectionForm_apply]; ring

private theorem mextDeriv_ehCoframeForm_neg_sum_one
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos 1).1 x ![v₀, v₁] : ℝ) =
      ((-∑ j : Fin 4, TauCeti.SmoothForm.wedge (ehConnectionForm hr₀ hf_smooth hf_pos 1 j)
          (ehCoframeForm hr₀ hf_smooth hf_pos j)).1 x ![v₀, v₁] : ℝ) := by
  refine (linear_comb_ehCoframeForm_wedge_apply hr₀ hf_smooth hf_pos 1 0 1 2 3 _ _ x v₀ v₁
    (mextDeriv_ehCoframeForm_one hr₀ hf_smooth hf_pos x)).trans ?_
  refine Eq.trans ?_ (neg_sum_ehConnectionForm_sum hr₀ hf_smooth hf_pos 1 x v₀ v₁).symm
  simp only [ehConnectionForm_apply]; ring

private theorem mextDeriv_ehCoframeForm_neg_sum_two
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos 2).1 x ![v₀, v₁] : ℝ) =
      ((-∑ j : Fin 4, TauCeti.SmoothForm.wedge (ehConnectionForm hr₀ hf_smooth hf_pos 2 j)
          (ehCoframeForm hr₀ hf_smooth hf_pos j)).1 x ![v₀, v₁] : ℝ) := by
  refine (linear_comb_ehCoframeForm_wedge_apply hr₀ hf_smooth hf_pos 2 0 2 3 1 _ _ x v₀ v₁
    (mextDeriv_ehCoframeForm_two hr₀ hf_smooth hf_pos x)).trans ?_
  refine Eq.trans ?_ (neg_sum_ehConnectionForm_sum hr₀ hf_smooth hf_pos 2 x v₀ v₁).symm
  simp only [ehConnectionForm_apply]; ring

private theorem mextDeriv_ehCoframeForm_neg_sum_three
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos 3).1 x ![v₀, v₁] : ℝ) =
      ((-∑ j : Fin 4, TauCeti.SmoothForm.wedge (ehConnectionForm hr₀ hf_smooth hf_pos 3 j)
          (ehCoframeForm hr₀ hf_smooth hf_pos j)).1 x ![v₀, v₁] : ℝ) := by
  refine (linear_comb_ehCoframeForm_wedge_apply hr₀ hf_smooth hf_pos 3 0 3 1 2 _ _ x v₀ v₁
    (mextDeriv_ehCoframeForm_three hr₀ hf_smooth hf_pos x)).trans ?_
  refine Eq.trans ?_ (neg_sum_ehConnectionForm_sum hr₀ hf_smooth hf_pos 3 x v₀ v₁).symm
  simp only [ehConnectionForm_apply]; ring

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i <;> assumption

private theorem mextDerivₗ_eq_neg_sum_of_eval (i : Fin 4)
    (h : ∀ (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
        (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
      (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos i).1 x ![v₀, v₁] : ℝ) =
        ((-∑ j : Fin 4, TauCeti.SmoothForm.wedge (ehConnectionForm hr₀ hf_smooth hf_pos i j)
            (ehCoframeForm hr₀ hf_smooth hf_pos j)).1 x ![v₀, v₁] : ℝ)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehCoframeForm hr₀ hf_smooth hf_pos i) =
      -∑ j : Fin 4, TauCeti.SmoothForm.wedge
        (ehConnectionForm hr₀ hf_smooth hf_pos i j) (ehCoframeForm hr₀ hf_smooth hf_pos j) := by
  apply TauCeti.SmoothBundleForm.ext; intro x v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  exact (congrArg (fun (η : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) ↦
      (η ![v 0, v 1] : ℝ))
    (congrFun (TauCeti.mextDerivₗ_apply 𝓘(ℝ, Fin 4 → ℝ) 1
      (ehCoframeForm hr₀ hf_smooth hf_pos i)) x)).trans (h x (v 0) (v 1))

/-- Cartan's first structure equations: `deⁱ = -∑ⱼ ωⁱⱼ ∧ eʲ`. -/
theorem mextDerivₗ_ehCoframeForm_eq_neg_sum (i : Fin 4) :
    TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehCoframeForm hr₀ hf_smooth hf_pos i) =
      -∑ j : Fin 4, TauCeti.SmoothForm.wedge
        (ehConnectionForm hr₀ hf_smooth hf_pos i j) (ehCoframeForm hr₀ hf_smooth hf_pos j) :=
  fin4_cases (P := fun k ↦
      TauCeti.mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (ehCoframeForm hr₀ hf_smooth hf_pos k) =
        -∑ j : Fin 4, TauCeti.SmoothForm.wedge
          (ehConnectionForm hr₀ hf_smooth hf_pos k j) (ehCoframeForm hr₀ hf_smooth hf_pos j))
    (mextDerivₗ_eq_neg_sum_of_eval hr₀ hf_smooth hf_pos 0
      (mextDeriv_ehCoframeForm_neg_sum_zero hr₀ hf_smooth hf_pos))
    (mextDerivₗ_eq_neg_sum_of_eval hr₀ hf_smooth hf_pos 1
      (mextDeriv_ehCoframeForm_neg_sum_one hr₀ hf_smooth hf_pos))
    (mextDerivₗ_eq_neg_sum_of_eval hr₀ hf_smooth hf_pos 2
      (mextDeriv_ehCoframeForm_neg_sum_two hr₀ hf_smooth hf_pos))
    (mextDerivₗ_eq_neg_sum_of_eval hr₀ hf_smooth hf_pos 3
      (mextDeriv_ehCoframeForm_neg_sum_three hr₀ hf_smooth hf_pos)) i

/-- Pointwise Cartan's first structure equations at the `RoughForm` level. -/
theorem mextDeriv_ehCoframeForm_eq_neg_sum (i : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos i).1 x =
      -∑ j : Fin 4, ((ehConnectionForm hr₀ hf_smooth hf_pos i j).wedge
        (ehCoframeForm hr₀ hf_smooth hf_pos j)).1 x := by
  have h := congrFun
    (congrArg Subtype.val (mextDerivₗ_ehCoframeForm_eq_neg_sum hr₀ hf_smooth hf_pos i)) x
  simpa only [TauCeti.mextDerivₗ_apply, Submodule.coe_neg, Submodule.coe_sum, Pi.neg_apply,
    Finset.sum_apply] using h

end ConnectionForms

/-! ### 4. Lie Brackets and Identification of the Levi-Civita Connection -/

section LeviCivita

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- `ehFrame` forms a `C^n` global local frame on `TauCeti.WithMetric (ehMetric ...)` for any
smoothness order `n ≤ ∞`. -/
theorem isLocalFrameOn_ehFrame_of_le {n : ℕ∞ω} (hn : n ≤ ∞) :
    IsLocalFrameOn 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) n (ehFrame hr₀ hf_smooth hf_pos) Set.univ where
  linearIndependent := (isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).linearIndependent
  generating := (isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).generating
  contMDiffOn a := (contMDiff_ehFrame hr₀ hf_smooth hf_pos a).contMDiffOn.of_le hn

/-- `ehFrame` forms a `C²` global local frame on `TauCeti.WithMetric (ehMetric ...)` for use
with `IsLocalFrameOn.connectionForm`. -/
theorem isLocalFrameOn_ehFrame_two :
    IsLocalFrameOn 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 2 (ehFrame hr₀ hf_smooth hf_pos) Set.univ :=
  isLocalFrameOn_ehFrame_of_le hr₀ hf_smooth hf_pos (by simp)

/-- The frame coefficients of `isLocalFrameOn_ehFrame_two` coincide with `ehCoframeForm`. -/
@[simp]
theorem coeff_isLocalFrameOn_ehFrame_two (a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (isLocalFrameOn_ehFrame_two hr₀ hf_smooth hf_pos).coeff a x v =
      (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v] := by
  rw [(isLocalFrameOn_ehFrame_two hr₀ hf_smooth hf_pos).coeff_eq_inner (Set.mem_univ x)
    (orthonormal_ehFrame hr₀ hf_smooth hf_pos x), inner_ehFrame_left, ehCoframeForm_apply,
    Matrix.cons_val_zero]

/-- The Levi-Civita connection of `ehMetric` is `C¹` globally on
`TauCeti.WithMetric (ehMetric ...)`. -/
theorem contMDiffCovariantDerivativeOn_ehLeviCivita :
    ContMDiffCovariantDerivativeOn (Fin 4 → ℝ) 1
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))).toFun Set.univ :=
  CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
    (m := ∞) (k := ∞) isOpen_univ (by simp) (by simp)

/-- Coframe pairing with the Lie bracket of two frame fields:
`eᶜ([E_a, E_b]) = ωᶜ_b(E_a) - ωᶜ_a(E_b)`. -/
theorem ehCoframeForm_mlieBracket_ehFrame (a b c : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (ehCoframeForm hr₀ hf_smooth hf_pos c).1 x
        ![VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
          (ehFrame hr₀ hf_smooth hf_pos a) (ehFrame hr₀ hf_smooth hf_pos b) x] =
      (ehConnectionForm hr₀ hf_smooth hf_pos c b).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] -
        (ehConnectionForm hr₀ hf_smooth hf_pos c a).1 x ![ehFrame hr₀ hf_smooth hf_pos b x] := by
  have hm (k : Fin 4) : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent
      (T% (ehFrame hr₀ hf_smooth hf_pos k)) x :=
    (contMDiff_ehFrame hr₀ hf_smooth hf_pos k x).mdifferentiableAt (by simp)
  have h1 := TauCeti.SmoothForm.mextDeriv_apply_one
    (φ := ehCoframeForm hr₀ hf_smooth hf_pos c) (x := x) (hm a) (hm b)
  have hconst (i j : Fin 4) :
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ ((ehCoframeForm hr₀ hf_smooth hf_pos c).1 y
          ![ehFrame hr₀ hf_smooth hf_pos i y] : ℝ)) x (ehFrame hr₀ hf_smooth hf_pos j x) = 0 := by
    have heq : (fun y ↦ ((ehCoframeForm hr₀ hf_smooth hf_pos c).1 y
        ![ehFrame hr₀ hf_smooth hf_pos i y] : ℝ)) = fun _ ↦ if c = i then 1 else 0 := by
      funext y; exact ehCoframeForm_ehFrame hr₀ hf_smooth hf_pos c i y
    exact congrArg (fun L ↦ L (ehFrame hr₀ hf_smooth hf_pos j x))
      ((congrArg (fun g ↦ mvfderiv 𝓘(ℝ, Fin 4 → ℝ) g x) heq).trans
        (mvfderiv_const (if c = i then (1 : ℝ) else 0) (x := x)))
  have h1' : (TauCeti.mextDeriv (ehCoframeForm hr₀ hf_smooth hf_pos c).1 x
      ![ehFrame hr₀ hf_smooth hf_pos a x, ehFrame hr₀ hf_smooth hf_pos b x] : ℝ) =
      -((ehCoframeForm hr₀ hf_smooth hf_pos c).1 x
        ![VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
          (ehFrame hr₀ hf_smooth hf_pos a) (ehFrame hr₀ hf_smooth hf_pos b) x]) := by
    refine h1.trans ?_; rw [hconst a b, hconst b a]; ring
  have h2 := congrArg (fun η ↦ (η ![ehFrame hr₀ hf_smooth hf_pos a x,
      ehFrame hr₀ hf_smooth hf_pos b x] : ℝ))
    (mextDeriv_ehCoframeForm_eq_neg_sum hr₀ hf_smooth hf_pos c x)
  have hsum : (∑ j : Fin 4,
      ((ehConnectionForm hr₀ hf_smooth hf_pos c j).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] *
          (if j = b then (1 : ℝ) else 0) -
        (ehConnectionForm hr₀ hf_smooth hf_pos c j).1 x ![ehFrame hr₀ hf_smooth hf_pos b x] *
          (if j = a then (1 : ℝ) else 0))) =
      (ehConnectionForm hr₀ hf_smooth hf_pos c b).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] -
        (ehConnectionForm hr₀ hf_smooth hf_pos c a).1 x ![ehFrame hr₀ hf_smooth hf_pos b x] := by
    simp [Finset.sum_sub_distrib]
  have h2' : ((-∑ j : Fin 4, ((ehConnectionForm hr₀ hf_smooth hf_pos c j).wedge
        (ehCoframeForm hr₀ hf_smooth hf_pos j)).1 x)
      ![ehFrame hr₀ hf_smooth hf_pos a x, ehFrame hr₀ hf_smooth hf_pos b x] : ℝ) =
      -((ehConnectionForm hr₀ hf_smooth hf_pos c b).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] -
        (ehConnectionForm hr₀ hf_smooth hf_pos c a).1 x ![ehFrame hr₀ hf_smooth hf_pos b x]) := by
    simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply]
    refine congrArg (-·) ((Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum)
    exact (TauCeti.SmoothForm.wedge_apply_one_one (ehConnectionForm hr₀ hf_smooth hf_pos c j)
      (ehCoframeForm hr₀ hf_smooth hf_pos j) x (ehFrame hr₀ hf_smooth hf_pos a x)
      (ehFrame hr₀ hf_smooth hf_pos b x)).trans (congrArg₂ (· - ·)
        (congrArg (_ * ·) (ehCoframeForm_ehFrame hr₀ hf_smooth hf_pos j b x))
        (congrArg (_ * ·) (ehCoframeForm_ehFrame hr₀ hf_smooth hf_pos j a x)))
  linarith [h1', h2.trans h2']

/-- Lie bracket of two frame fields expanded in the orthonormal frame:
`[E_a, E_b] = ∑ c, (ωᶜ_b(E_a) - ωᶜ_a(E_b)) • E_c`. -/
theorem mlieBracket_ehFrame_eq_sum (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
        (ehFrame hr₀ hf_smooth hf_pos a) (ehFrame hr₀ hf_smooth hf_pos b) x =
      ∑ c : Fin 4,
        ((ehConnectionForm hr₀ hf_smooth hf_pos c b).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] -
          (ehConnectionForm hr₀ hf_smooth hf_pos c a).1 x ![ehFrame hr₀ hf_smooth hf_pos b x]) •
          ehFrame hr₀ hf_smooth hf_pos c x := by
  conv_lhs =>
    rw [eq_sum_ehCoframeForm_smul_ehFrame hr₀ hf_smooth hf_pos x
      (VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
        (ehFrame hr₀ hf_smooth hf_pos a) (ehFrame hr₀ hf_smooth hf_pos b) x)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [ehCoframeForm_mlieBracket_ehFrame]

/-- Koszul evaluation of the Levi-Civita connection in the orthonormal frame:
`⟪∇_{E_a} E_b, E_c⟫ = ωᶜ_b(E_a)`. -/
theorem inner_leviCivitaConnection_ehFrame (a b c : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    inner ℝ
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
          (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
          (ehFrame hr₀ hf_smooth hf_pos b) x (ehFrame hr₀ hf_smooth hf_pos a x))
        (ehFrame hr₀ hf_smooth hf_pos c x) =
      (ehConnectionForm hr₀ hf_smooth hf_pos c b).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] := by
  have hm (k : Fin 4) : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent
      (T% (ehFrame hr₀ hf_smooth hf_pos k)) x :=
    (contMDiff_ehFrame hr₀ hf_smooth hf_pos k x).mdifferentiableAt (by simp)
  have hk := (CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
    (hm a) (hm b) (hm c)).trans (TauCeti.Manifold.koszul_apply _ _ _ _)
  have hd (i j k : Fin 4) :
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ inner ℝ (ehFrame hr₀ hf_smooth hf_pos i y)
          (ehFrame hr₀ hf_smooth hf_pos j y)) x (ehFrame hr₀ hf_smooth hf_pos k x) = 0 := by
    have hconst : (fun y ↦ inner ℝ (ehFrame hr₀ hf_smooth hf_pos i y)
        (ehFrame hr₀ hf_smooth hf_pos j y)) = fun _ ↦ if i = j then 1 else 0 := by
      funext y; exact inner_ehFrame hr₀ hf_smooth hf_pos i j y
    exact congrArg (fun L ↦ L (ehFrame hr₀ hf_smooth hf_pos k x))
      ((congrArg (fun g ↦ mvfderiv 𝓘(ℝ, Fin 4 → ℝ) g x) hconst).trans
        (mvfderiv_const (if i = j then (1 : ℝ) else 0) (x := x)))
  have hbr (u v w : Fin 4) :
      inner ℝ (VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
          (ehFrame hr₀ hf_smooth hf_pos u) (ehFrame hr₀ hf_smooth hf_pos v) x)
          (ehFrame hr₀ hf_smooth hf_pos w x) =
        ((ehConnectionForm hr₀ hf_smooth hf_pos w v).1 x ![ehFrame hr₀ hf_smooth hf_pos u x] :
            ℝ) -
          ((ehConnectionForm hr₀ hf_smooth hf_pos w u).1 x ![ehFrame hr₀ hf_smooth hf_pos v x] :
            ℝ) :=
    (inner_ehFrame_right hr₀ hf_smooth hf_pos w x _).trans
      ((ehCoframeForm_apply hr₀ hf_smooth hf_pos w x _).symm.trans
        (ehCoframeForm_mlieBracket_ehFrame hr₀ hf_smooth hf_pos u v w x))
  have hskew (u v w : Fin 4) :
      ((ehConnectionForm hr₀ hf_smooth hf_pos u v).1 x ![ehFrame hr₀ hf_smooth hf_pos w x] : ℝ) =
        -((ehConnectionForm hr₀ hf_smooth hf_pos v u).1 x ![ehFrame hr₀ hf_smooth hf_pos w x] :
            ℝ) :=
    congrArg (fun η ↦ (η ![ehFrame hr₀ hf_smooth hf_pos w x] : ℝ))
      (congrFun (congrArg Subtype.val (ehConnectionForm_skew hr₀ hf_smooth hf_pos u v)) x)
  linarith [hk, hd b c a, hd c a b, hd a b c, hbr a b c, hbr a c b, hbr b c a,
    hskew b c a, hskew a c b, hskew a b c]

private theorem roughOneForm_apply_eq_sum (α : TauCeti.RoughForm 𝓘(ℝ, Fin 4 → ℝ)
    (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) ℝ 1)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    α x ![v] = ∑ a : Fin 4,
      (ehCoframeForm hr₀ hf_smooth hf_pos a).1 x ![v] *
        α x ![ehFrame hr₀ hf_smooth hf_pos a x] := by
  conv_lhs =>
    rw [eq_sum_ehCoframeForm_smul_ehFrame hr₀ hf_smooth hf_pos x v, ← TauCeti.RoughForm.eval_apply,
      map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [map_smul, TauCeti.RoughForm.eval_apply, smul_eq_mul]

/-- The `IsLocalFrameOn.connectionForm` of Mathlib's Levi-Civita connection in `ehFrame` equals
`ehConnectionForm`: `connectionForm cov j l = ωˡⱼ`. -/
@[simp]
theorem connectionForm_isLocalFrameOn_ehFrame_two (j l : Fin 4) :
    (isLocalFrameOn_ehFrame_two hr₀ hf_smooth hf_pos).connectionForm
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
          (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))) j l =
      (ehConnectionForm hr₀ hf_smooth hf_pos l j :
        TauCeti.RoughForm 𝓘(ℝ, Fin 4 → ℝ)
          (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) ℝ 1) := by
  funext x; ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, roughOneForm_apply_eq_sum hr₀ hf_smooth hf_pos _ x (v 0),
    roughOneForm_apply_eq_sum hr₀ hf_smooth hf_pos _ x (v 0)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
  rw [IsLocalFrameOn.connectionForm_apply, coeff_isLocalFrameOn_ehFrame_two, ehCoframeForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_zero, ← inner_ehFrame_right,
    inner_leviCivitaConnection_ehFrame hr₀ hf_smooth hf_pos a j l x]

/-- Levi-Civita covariant derivative of `ehFrame ... b` along `ehFrame ... a` expanded in `ehFrame`:
`∇_{E_a} E_b = ∑ c, ωᶜ_b(E_a) • E_c`. -/
theorem leviCivitaConnection_ehFrame_eq_sum (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
        (ehFrame hr₀ hf_smooth hf_pos b) x (ehFrame hr₀ hf_smooth hf_pos a x) =
      ∑ c : Fin 4,
        (ehConnectionForm hr₀ hf_smooth hf_pos c b).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] •
          ehFrame hr₀ hf_smooth hf_pos c x := by
  conv_lhs =>
    rw [eq_sum_ehCoframeForm_smul_ehFrame hr₀ hf_smooth hf_pos x
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
        (ehFrame hr₀ hf_smooth hf_pos b) x (ehFrame hr₀ hf_smooth hf_pos a x))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ehCoframeForm_apply, Matrix.cons_val_zero, ← inner_ehFrame_right,
    inner_leviCivitaConnection_ehFrame hr₀ hf_smooth hf_pos a b c x]

private theorem ehConnectionForm_ehFrame_val (c b a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (ehConnectionForm hr₀ hf_smooth hf_pos c b).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] =
      match a, b, c with
      | 1, 0, 1 | 1, 3, 2 | 2, 0, 2 | 2, 1, 3 =>
          f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0
      | 1, 1, 0 | 1, 2, 3 | 2, 2, 0 | 2, 3, 1 =>
          -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0)
      | 3, 0, 3 => f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 +
          deriv f (ehCoord hr₀ hf_smooth hf_pos x 0)
      | 3, 3, 0 => -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 +
          deriv f (ehCoord hr₀ hf_smooth hf_pos x 0))
      | 3, 2, 1 => 2 / (ehCoord hr₀ hf_smooth hf_pos x 0 *
          f (ehCoord hr₀ hf_smooth hf_pos x 0)) -
          f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0
      | 3, 1, 2 => f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 -
          2 / (ehCoord hr₀ hf_smooth hf_pos x 0 * f (ehCoord hr₀ hf_smooth hf_pos x 0))
      | _, _, _ => 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [ehConnectionForm_apply, ehCoframeForm_ehFrame] <;> norm_num

/-- Closed-form Levi-Civita covariant derivative `∇_{E_a} E_b` for every pair of orthonormal frame
indices `a, b : Fin 4`. -/
@[simp]
theorem leviCivitaConnection_ehFrame_apply (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
        (ehFrame hr₀ hf_smooth hf_pos b) x (ehFrame hr₀ hf_smooth hf_pos a x) =
      match a, b with
      | 1, 0 => (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 1 x
      | 1, 1 => -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 0 x
      | 1, 2 => -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 3 x
      | 1, 3 => (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 2 x
      | 2, 0 => (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 2 x
      | 2, 1 => (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 3 x
      | 2, 2 => -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 0 x
      | 2, 3 => -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 1 x
      | 3, 0 => (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 +
          deriv f (ehCoord hr₀ hf_smooth hf_pos x 0)) • ehFrame hr₀ hf_smooth hf_pos 3 x
      | 3, 1 => (f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 -
          2 / (ehCoord hr₀ hf_smooth hf_pos x 0 * f (ehCoord hr₀ hf_smooth hf_pos x 0))) •
          ehFrame hr₀ hf_smooth hf_pos 2 x
      | 3, 2 => (2 / (ehCoord hr₀ hf_smooth hf_pos x 0 * f (ehCoord hr₀ hf_smooth hf_pos x 0)) -
          f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
          ehFrame hr₀ hf_smooth hf_pos 1 x
      | 3, 3 => -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 +
          deriv f (ehCoord hr₀ hf_smooth hf_pos x 0)) • ehFrame hr₀ hf_smooth hf_pos 0 x
      | _, _ => 0 := by
  rw [leviCivitaConnection_ehFrame_eq_sum]; fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, ehConnectionForm_ehFrame_val, zero_smul, add_zero, zero_add] <;>
    rfl

/-- Directional Levi-Civita covariant derivative along `E₀`: `∇_{E₀} E_b = 0`. -/
theorem leviCivitaConnection_ehFrame_zero (b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
        (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
        (ehFrame hr₀ hf_smooth hf_pos b) x (ehFrame hr₀ hf_smooth hf_pos 0 x) = 0 := by
  rw [leviCivitaConnection_ehFrame_apply]; fin_cases b <;> rfl

/-- Compatibility of the Levi-Civita connection with the dual coframe `ehFrame_coframeForm`. -/
theorem coframeForm_leviCivitaConnection_ehFrame (a b c : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    coframeForm f c (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin 4 → ℝ)
            (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
            (ehFrame hr₀ hf_smooth hf_pos b) x (ehFrame hr₀ hf_smooth hf_pos a x))) =
      (ehConnectionForm hr₀ hf_smooth hf_pos c b).1 x ![ehFrame hr₀ hf_smooth hf_pos a x] := by
  rw [← inner_ehFrame_right, inner_leviCivitaConnection_ehFrame]

/-- Explicit Lie bracket `[E₀, E₁] = -(f / r) E₁`. -/
theorem mlieBracket_ehFrame_zero_one (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
        (ehFrame hr₀ hf_smooth hf_pos 0) (ehFrame hr₀ hf_smooth hf_pos 1) x =
      -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
        ehFrame hr₀ hf_smooth hf_pos 1 x := by
  rw [mlieBracket_ehFrame_eq_sum]
  simp only [Fin.sum_univ_four, ehConnectionForm_ehFrame_val, zero_sub, neg_zero, zero_smul,
    add_zero, zero_add]

/-- Explicit Lie bracket `[E₀, E₂] = -(f / r) E₂`. -/
theorem mlieBracket_ehFrame_zero_two (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
        (ehFrame hr₀ hf_smooth hf_pos 0) (ehFrame hr₀ hf_smooth hf_pos 2) x =
      -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
        ehFrame hr₀ hf_smooth hf_pos 2 x := by
  rw [mlieBracket_ehFrame_eq_sum]
  simp only [Fin.sum_univ_four, ehConnectionForm_ehFrame_val, zero_sub, neg_zero, zero_smul,
    add_zero, zero_add]

/-- Explicit Lie bracket `[E₀, E₃] = -(f / r + f') E₃`. -/
theorem mlieBracket_ehFrame_zero_three (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
        (ehFrame hr₀ hf_smooth hf_pos 0) (ehFrame hr₀ hf_smooth hf_pos 3) x =
      -(f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0 +
          deriv f (ehCoord hr₀ hf_smooth hf_pos x 0)) •
        ehFrame hr₀ hf_smooth hf_pos 3 x := by
  rw [mlieBracket_ehFrame_eq_sum]
  simp only [Fin.sum_univ_four, ehConnectionForm_ehFrame_val, zero_sub, neg_zero, zero_smul,
    zero_add]

/-- Explicit Lie bracket `[E₁, E₂] = -(2 f / r) E₃`. -/
theorem mlieBracket_ehFrame_one_two (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
        (ehFrame hr₀ hf_smooth hf_pos 1) (ehFrame hr₀ hf_smooth hf_pos 2) x =
      -(2 * f (ehCoord hr₀ hf_smooth hf_pos x 0) / ehCoord hr₀ hf_smooth hf_pos x 0) •
        ehFrame hr₀ hf_smooth hf_pos 3 x := by
  rw [mlieBracket_ehFrame_eq_sum]
  simp only [Fin.sum_univ_four, ehConnectionForm_ehFrame_val, sub_self, zero_smul, add_zero,
    zero_add]; congr 1; ring

/-- Explicit Lie bracket `[E₂, E₃] = -(2 / (r f)) E₁`. -/
theorem mlieBracket_ehFrame_two_three (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
        (ehFrame hr₀ hf_smooth hf_pos 2) (ehFrame hr₀ hf_smooth hf_pos 3) x =
      -(2 / (ehCoord hr₀ hf_smooth hf_pos x 0 * f (ehCoord hr₀ hf_smooth hf_pos x 0))) •
        ehFrame hr₀ hf_smooth hf_pos 1 x := by
  rw [mlieBracket_ehFrame_eq_sum]
  simp only [Fin.sum_univ_four, ehConnectionForm_ehFrame_val, sub_self, zero_smul, add_zero,
    zero_add]; congr 1; ring

/-- Explicit Lie bracket `[E₃, E₁] = -(2 / (r f)) E₂`. -/
theorem mlieBracket_ehFrame_three_one (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 4 → ℝ)
        (ehFrame hr₀ hf_smooth hf_pos 3) (ehFrame hr₀ hf_smooth hf_pos 1) x =
      -(2 / (ehCoord hr₀ hf_smooth hf_pos x 0 * f (ehCoord hr₀ hf_smooth hf_pos x 0))) •
        ehFrame hr₀ hf_smooth hf_pos 2 x := by
  rw [mlieBracket_ehFrame_eq_sum]
  simp only [Fin.sum_univ_four, ehConnectionForm_ehFrame_val, sub_self, zero_smul, add_zero,
    zero_add]; congr 1; ring

end LeviCivita

end

end Papers.arxiv_2305_18344
