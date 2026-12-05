module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import Papers.arxiv_2305_07509.RelativeFactors

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Shifted Airy Basis and $\mathcal{C}^{\infty}$-Structure for Example 5.2

This module formalizes the first part of Example 5.2 (`\label{ex_airy}`, lines 1434--1475) of
Pan-Collantes, Muriel, Ruiz, and Romero (`arXiv:2305.07509v1`, *Phys. Scr.* **98** (2023)
085222) for the third-order ordinary differential equation
$$u_3 = \frac{u_1(x u_1 - x - 1) - u_2(u_1 + x) - x^2}{u_1}$$
on $J^2(\mathbb{R}, \mathbb{R}) \cong \mathbb{R}^4$ with coordinates $(x, u, u_1, u_2)$ on
$U_{\mathrm{airy}} = \{u_1 \neq 0\}$: shifted Airy fundamental solutions
$\phi_1(x) = \mathrm{Ai}(x + 1/4)$, $\phi_2(x) = \mathrm{Bi}(x + 1/4)$
(`label{lineal}`--`label{airy}`), constant Wronskian $-\pi^{-1}$, directional derivative lemmas
(`hasDerivAt_line`, `hasDerivAt_coord_line`), and the $\mathcal{C}^{\infty}$-structure
$\langle X_1, X_2, X_3 \rangle$ for $\mathcal{Z} = \mathcal{S}(\{A\})$
(`\label{eq_airy}`--`\label{vectors}`).

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 5, Example 5.2 (`\label{ex_airy}`, `\label{lineal}`--`\label{vectors}`,
    lines 1434--1475).

## Formalization Notes

None in this section.
-/

@[expose] public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

/-! ### 1. Shifted Airy Basis Functions (`\label{lineal}`–`\label{airy}`) -/

/-- First fundamental solution $\phi_1(x) := \mathrm{Ai}(x + 1/4)$. -/
def phi1 (x : ℝ) : ℝ := Real.airyAi (x + 1 / 4)

/-- Pointwise evaluation of `phi1`. -/
theorem phi1_apply (x : ℝ) : phi1 x = Real.airyAi (x + 1 / 4) := rfl

/-- Second fundamental solution $\phi_2(x) := \mathrm{Bi}(x + 1/4)$. -/
def phi2 (x : ℝ) : ℝ := Real.airyBi (x + 1 / 4)

/-- Pointwise evaluation of `phi2`. -/
theorem phi2_apply (x : ℝ) : phi2 x = Real.airyBi (x + 1 / 4) := rfl

/-- Smoothness of `phi1` on `ℝ`. -/
theorem contDiff_phi1 : ContDiff ℝ ∞ phi1 :=
  Real.contDiff_airyAi.comp (contDiff_id.add contDiff_const)

/-- Smoothness of `phi2` on `ℝ`. -/
theorem contDiff_phi2 : ContDiff ℝ ∞ phi2 :=
  Real.contDiff_airyBi.comp (contDiff_id.add contDiff_const)

/-- Differentiability of `phi1` on `ℝ`. -/
theorem differentiable_phi1 : Differentiable ℝ phi1 := contDiff_phi1.differentiable (by simp)

/-- Differentiability of `phi2` on `ℝ`. -/
theorem differentiable_phi2 : Differentiable ℝ phi2 := contDiff_phi2.differentiable (by simp)

private theorem hasDerivAt_add_quarter (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t + 1 / 4) 1 x := by
  simpa using (hasDerivAt_id x).add_const (1 / 4 : ℝ)

/-- First derivative of `phi1`: $\phi_1'(x) = \mathrm{Ai}'(x + 1/4)$. -/
theorem deriv_phi1 (x : ℝ) : deriv phi1 x = deriv Real.airyAi (x + 1 / 4) := by
  change deriv (Real.airyAi ∘ fun t : ℝ ↦ t + 1 / 4) x = _
  simpa using ((Real.differentiable_airyAi (x + 1 / 4)).hasDerivAt.comp x
    (hasDerivAt_add_quarter x)).deriv

/-- First derivative of `phi2`: $\phi_2'(x) = \mathrm{Bi}'(x + 1/4)$. -/
theorem deriv_phi2 (x : ℝ) : deriv phi2 x = deriv Real.airyBi (x + 1 / 4) := by
  change deriv (Real.airyBi ∘ fun t : ℝ ↦ t + 1 / 4) x = _
  simpa using ((Real.differentiable_airyBi (x + 1 / 4)).hasDerivAt.comp x
    (hasDerivAt_add_quarter x)).deriv

/-- Smoothness of `deriv phi1` on `ℝ`. -/
theorem contDiff_deriv_phi1 : ContDiff ℝ ∞ (deriv phi1) :=
  (contDiff_infty_iff_deriv.mp contDiff_phi1).2

/-- Smoothness of `deriv phi2` on `ℝ`. -/
theorem contDiff_deriv_phi2 : ContDiff ℝ ∞ (deriv phi2) :=
  (contDiff_infty_iff_deriv.mp contDiff_phi2).2

/-- Differentiability of `deriv phi1` on `ℝ`. -/
theorem differentiable_deriv_phi1 : Differentiable ℝ (deriv phi1) :=
  contDiff_deriv_phi1.differentiable (by simp)

/-- Differentiability of `deriv phi2` on `ℝ`. -/
theorem differentiable_deriv_phi2 : Differentiable ℝ (deriv phi2) :=
  contDiff_deriv_phi2.differentiable (by simp)

/-- Shifted Airy ODE: $\phi_1''(x) = (x + 1/4)\phi_1(x)$. -/
theorem deriv_deriv_phi1 (x : ℝ) : deriv (deriv phi1) x = (x + 1 / 4) * phi1 x := by
  have heq : deriv phi1 = deriv Real.airyAi ∘ fun t : ℝ ↦ t + 1 / 4 := funext deriv_phi1
  have hd : Differentiable ℝ (deriv Real.airyAi) :=
    (contDiff_infty_iff_deriv.mp Real.contDiff_airyAi).2.differentiable (by simp)
  rw [heq, ((hd (x + 1 / 4)).hasDerivAt.comp x (hasDerivAt_add_quarter x)).deriv, mul_one,
    Real.deriv_deriv_airyAi]; rfl

/-- Shifted Airy ODE: $\phi_2''(x) = (x + 1/4)\phi_2(x)$. -/
theorem deriv_deriv_phi2 (x : ℝ) : deriv (deriv phi2) x = (x + 1 / 4) * phi2 x := by
  have heq : deriv phi2 = deriv Real.airyBi ∘ fun t : ℝ ↦ t + 1 / 4 := funext deriv_phi2
  have hd : Differentiable ℝ (deriv Real.airyBi) :=
    (contDiff_infty_iff_deriv.mp Real.contDiff_airyBi).2.differentiable (by simp)
  rw [heq, ((hd (x + 1 / 4)).hasDerivAt.comp x (hasDerivAt_add_quarter x)).deriv, mul_one,
    Real.deriv_deriv_airyBi]; rfl

/-- Constant Wronskian $\phi_1'(x)\phi_2(x) - \phi_1(x)\phi_2'(x) = -\pi^{-1}$. -/
theorem wronskian_phi1_phi2 (x : ℝ) :
    deriv phi1 x * phi2 x - phi1 x * deriv phi2 x = -(Real.pi)⁻¹ := by
  rw [deriv_phi1, deriv_phi2]; have hW := Real.wronskian_airyAi_airyBi (x + 1 / 4)
  dsimp [phi1, phi2]; linarith

/-- Non-vanishing of the Wronskian $\phi_1'(x)\phi_2(x) - \phi_1(x)\phi_2'(x) \neq 0$. -/
theorem wronskian_phi1_phi2_ne_zero (x : ℝ) :
    deriv phi1 x * phi2 x - phi1 x * deriv phi2 x ≠ 0 := by
  rw [wronskian_phi1_phi2]; exact neg_ne_zero.mpr (inv_ne_zero Real.pi_ne_zero)

/-- `phi1` and `phi2` have no common zero on `ℝ`. -/
theorem phi1_ne_zero_or_phi2_ne_zero (x : ℝ) : phi1 x ≠ 0 ∨ phi2 x ≠ 0 :=
  Real.airyAi_ne_zero_or_airyBi_ne_zero (x + 1 / 4)

/-! ### Coordinate Calculus Helpers on Open Subsets of `Fin n → ℝ` -/

section OpensCoordHelpers

/-- Smooth scalar function on an open subset `U : TopologicalSpace.Opens (Fin n → ℝ)`. -/
def opensScalar {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) : C^∞⟮𝓘(ℝ, Fin n → ℝ), U; ℝ⟯ :=
  ⟨fun x ↦ f x.1, (contMDiffOn_iff_contDiffOn.mpr hf).comp_contMDiff
    (contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)) (fun x ↦ x.2)⟩

/-- Pointwise evaluation of `opensScalar U f hf`. -/
theorem opensScalar_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) (x : U) :
    opensScalar U f hf x = f x.1 := rfl

/-- Smooth vector field on an open subset `U : TopologicalSpace.Opens (Fin n → ℝ)`. -/
def opensVF {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : ContDiffOn ℝ ∞ F U) :
    SmoothVF 𝓘(ℝ, Fin n → ℝ) U where
  toFun x := F x.1
  contMDiff_toFun x₀ := by
    rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
    have hcoord :
        (fun x : U ↦ (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀
          (TotalSpace.mk' (Fin n → ℝ) x (F x.1))).2) =ᶠ[𝓝 x₀] fun x : U ↦ F x.1 := by
      filter_upwards [
        (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀),
        Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, Fin n → ℝ)) x₀] with y hy htriv
      rw [TangentBundle.trivializationAt_apply]
      have hy' : y ∈ (chartAt (Fin n → ℝ) x₀).source := by simpa using hy
      have h1 := htriv (F y.1)
      rw [TangentBundle.symmL_trivializationAt_eq_core hy',
        TangentBundle.symmL_trivializationAt_eq_core (by simp),
        Manifold.tangentSpaceOpenEquiv_apply, TangentBundle.coordChange_model_space] at h1
      exact h1
    exact (((contMDiffOn_iff_contDiffOn.mpr hF).comp_contMDiff
      (contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞))
      (fun x ↦ x.2)) x₀).congr_of_eventuallyEq hcoord

/-- Coordinate 1-form $dx_i$ on an open subset `U : TopologicalSpace.Opens (Fin n → ℝ)`. -/
def opensCoordForm {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ)) (i : Fin n) :
    SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1 :=
  SmoothForm.mpullback (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ, Fin n → ℝ))
    (Subtype.val : U → Fin n → ℝ) (contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞))
    (SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1)
      ((Pi.basisFun ℝ (Fin n)).coord i).toContinuousLinearMap))

/-- Composition of a function with a 1-element vector `![v]`. -/
theorem vecCons_one_comp {α β : Type*} (f : α → β) (v : α) :
    (fun i : Fin 1 ↦ f ((![v] : Fin 1 → α) i)) = ![f v] := by ext i; fin_cases i; rfl

/-- Pointwise evaluation of the coordinate 1-form `opensCoordForm U i` on `![v]`. -/
theorem opensCoordForm_apply_vec {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (i : Fin n) (x : U) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    (opensCoordForm U i).1 x ![v] = v i := by
  rw [opensCoordForm, SmoothForm.mpullback_apply, vecCons_one_comp, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply, SmoothForm.const_apply]
  rfl

/-- Directional derivative along the line $t \mapsto x + t v$ at $t = 0$. -/
theorem hasDerivAt_line {n : ℕ} (x v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

/-- Evaluating `fderiv ℝ F x v` via componentwise directional derivatives. -/
theorem airy_fderiv_vec_apply_of_hasDerivAt {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F x)
    (v w : Fin n → ℝ) (hw : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ F (x + t • v) i) (w i) 0) :
    fderiv ℝ F x v = w := by
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hF.hasFDerivAt
  exact (hF0.comp_hasDerivAt 0 (hasDerivAt_line x v)).unique
    (hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_pi.mpr fun i ↦ (hw i).hasFDerivAt))

/-- Evaluating `fderiv ℝ g x v` for a scalar function `g` via a directional derivative. -/
theorem airy_fderiv_scalar_apply_of_hasDerivAt {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hg : DifferentiableAt ℝ g x)
    (v : Fin n → ℝ) (c : ℝ) (hc : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) c 0) :
    fderiv ℝ g x v = c := by
  have hg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt 0 (hasDerivAt_line x v)).unique hc

/-- Directional derivative of the $i$-th coordinate along $t \mapsto x + t v$ at $t = 0$. -/
theorem hasDerivAt_coord_line {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (x + t • v) i) (v i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)

/-- Manifold derivative of `g ∘ Subtype.val` on an open subset of `Fin n → ℝ`. -/
theorem airy_mvfderiv_comp_subtype_val_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : TopologicalSpace.Opens (Fin n → ℝ))
    {g : (Fin n → ℝ) → F} {x : U} (hg : DifferentiableAt ℝ g x.1)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin n → ℝ) (g ∘ (Subtype.val : U → Fin n → ℝ)) x v = fderiv ℝ g x.1 v := by
  have hsub := ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)) x).mdifferentiableAt
    (by simp)
  rw [mvfderiv_comp_apply x hg.mdifferentiableAt hsub, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv_apply, Manifold.tangentSpaceOpenEquiv_apply]

/-- Exterior derivative of a smooth scalar function `opensScalar U f hf`. -/
theorem mextDeriv_opensScalar_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    (mextDerivₗ 𝓘(ℝ, Fin n → ℝ) 0 (SmoothForm.ofFunction (opensScalar U f hf))).1 x ![v] =
      fderiv ℝ f x.1 v := by
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
  exact airy_mvfderiv_comp_subtype_val_apply U
    ((hf.differentiableOn (by simp) x.1 x.2).differentiableAt (U.isOpen.mem_nhds x.2)) v

/-- Lie bracket of two smooth vector fields on `U` expressed via `fderiv`. -/
theorem mlieBracket_opensVF_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    {F₁ F₂ : (Fin n → ℝ) → (Fin n → ℝ)} (hF₁ : ContDiffOn ℝ ∞ F₁ U) (hF₂ : ContDiffOn ℝ ∞ F₂ U)
    (x : U) :
    mlieBracket 𝓘(ℝ, Fin n → ℝ) (opensVF U F₁ hF₁) (opensVF U F₂ hF₂) x =
      fderiv ℝ F₂ x.1 (F₁ x.1) - fderiv ℝ F₁ x.1 (F₂ x.1) := by
  let V := opensVF U F₁ hF₁; let W := opensVF U F₂ hF₂
  have hsub : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (Subtype.val : U → Fin n → ℝ) :=
    contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)
  have h := mvfderiv_mlieBracket (I := 𝓘(ℝ, Fin n → ℝ)) (f := (Subtype.val : U → Fin n → ℝ))
    (V := fun y : U ↦ V y) (W := fun y : U ↦ W y) (hsub x) (by simp)
    (V.contMDiff.mdifferentiableAt (by simp)) (W.contMDiff.mdifferentiableAt (by simp))
  have hW_eq : (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℝ) (Subtype.val : U → Fin n → ℝ) y (W y)) =
      F₂ ∘ (Subtype.val : U → Fin n → ℝ) :=
    funext fun y ↦ by rw [Manifold.mvfderiv_subtype_val_apply]; rfl
  have hV_eq : (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℝ) (Subtype.val : U → Fin n → ℝ) y (V y)) =
      F₁ ∘ (Subtype.val : U → Fin n → ℝ) :=
    funext fun y ↦ by rw [Manifold.mvfderiv_subtype_val_apply]; rfl
  rw [Manifold.mvfderiv_subtype_val_apply, hW_eq, hV_eq,
    airy_mvfderiv_comp_subtype_val_apply U
      ((hF₂.differentiableOn (by simp) x.1 x.2).differentiableAt (U.isOpen.mem_nhds x.2)),
    airy_mvfderiv_comp_subtype_val_apply U
      ((hF₁.differentiableOn (by simp) x.1 x.2).differentiableAt (U.isOpen.mem_nhds x.2))] at h
  exact h

/-- Exterior derivative of a smooth 1-form on `U` evaluated on constant coordinate directions. -/
theorem mextDeriv_oneForm_opens_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (alpha : SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1) (x : U)
    (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    mextDeriv alpha.1 x ![v, w] =
      mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y : U ↦ alpha.1 y ![w]) x v -
        mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y : U ↦ alpha.1 y ![v]) x w := by
  let v₀ : Fin n → ℝ := v; let w₀ : Fin n → ℝ := w
  let V := opensVF U (fun _ ↦ v₀) contDiffOn_const
  let W := opensVF U (fun _ ↦ w₀) contDiffOn_const
  have h := mextDeriv_oneForm_apply_pair alpha V W x
  have hbr : mlieBracket 𝓘(ℝ, Fin n → ℝ) V W x = 0 := by
    rw [mlieBracket_opensVF_apply, fderiv_const_apply, fderiv_const_apply,
      zero_apply, zero_apply, sub_self]; rfl
  rw [hbr, oneForm_apply_zero, sub_zero] at h; exact h

/-- Evaluating `mvfderiv` of `y ↦ g y.1` on `U` via a directional derivative. -/
theorem airy_mvfderiv_opens_apply_of_hasDerivAt {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) {g : (Fin n → ℝ) → ℝ} {x : U}
    (hg : DifferentiableAt ℝ g x.1) (v : Fin n → ℝ) (c : ℝ)
    (hc : HasDerivAt (fun t : ℝ ↦ g (x.1 + t • v)) c 0) :
    mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y : U ↦ g y.1) x (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) = c := by
  let vₜ : TangentSpace 𝓘(ℝ, Fin n → ℝ) x := v
  change mvfderiv 𝓘(ℝ, Fin n → ℝ) (g ∘ (Subtype.val : U → Fin n → ℝ)) x vₜ = c
  rw [airy_mvfderiv_comp_subtype_val_apply U hg]
  exact airy_fderiv_scalar_apply_of_hasDerivAt hg v c hc

/-- Pointwise evaluation of `f • α + β` on a tangent vector `v`. -/
theorem form_add_smul_apply {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (f : C^∞⟮𝓘(ℝ, Fin n → ℝ), U; ℝ⟯) (α β : SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1)
    (p : U) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) p) :
    (f • α + β).1 p ![v] = f p * α.1 p ![v] + β.1 p ![v] := by
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.smul_contMDiffMap_apply, smul_eq_mul]

/-- Pointwise evaluation of `f • α - β` on a tangent vector `v`. -/
theorem form_sub_smul_apply {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (f : C^∞⟮𝓘(ℝ, Fin n → ℝ), U; ℝ⟯) (α β : SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1)
    (p : U) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) p) :
    (f • α - β).1 p ![v] = f p * α.1 p ![v] - β.1 p ![v] := by
  rw [sub_eq_add_neg, form_add_smul_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, sub_eq_add_neg]

/-- Definitional unfolding of `tailForms`. -/
theorem airy_tailForms_apply_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {m : ℕ} (eta : Fin m → SmoothForm I M ℝ 1) (k : Fin (m + 1))
    (j : Fin (m - k.1)) : tailForms eta k j = eta ⟨k.1 + j.1, by omega⟩ := rfl

/-- Definitional unfolding of `partialFrame`. -/
theorem airy_partialFrame_apply_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (k : Fin (m + 1)) (i : Fin (r + k.1)) :
    partialFrame Z X k i =
      Fin.append Z (fun j : Fin k.1 ↦ X ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩) i := rfl

/-- Coordinate projection $p \mapsto p_i$ is smooth on $\mathbb{R}^n$. -/
theorem contDiff_coord {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun p : Fin n → ℝ ↦ p i) :=
  contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i

/-- Coordinate projection $p \mapsto p_i$ is smooth on any open $U \subseteq \mathbb{R}^n$. -/
theorem contDiffOn_coord {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ)) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun p : Fin n → ℝ ↦ p i) U := (contDiff_coord i).contDiffOn

/-- Composition $p \mapsto g(p_0)$ of a smooth scalar function with the zeroth coordinate is
smooth on any set `s`. -/
theorem contDiffOn_comp_coord0 {n : ℕ} [NeZero n] {s : Set (Fin n → ℝ)} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (fun p : Fin n → ℝ ↦ g (p 0)) s :=
  hg.contDiffOn.comp (contDiff_coord (n := n) 0).contDiffOn fun _ _ ↦ Set.mem_univ _

end OpensCoordHelpers

/-! ### 2. Vector Fields & $\mathcal{C}^{\infty}$-Structure (`\label{eq_airy}`–`\label{vectors}`) -/

/-- Open locus $U_{\mathrm{airy}} = \{(x, u, u_1, u_2) \in \mathbb{R}^4 : u_1 \neq 0\}$. -/
def U_airy : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {p : Fin 4 → ℝ | p 2 ≠ 0}
  is_open' := isOpen_ne.preimage (continuous_apply 2)

/-- Raw coordinate vector field for `A_airy`. -/
def A_airy_raw (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, p 2, p 3, (p 2 * (p 0 * p 2 - p 0 - 1) - p 3 * (p 2 + p 0) - (p 0) ^ 2) / p 2]

/-- Raw coordinate vector field for `X1_airy`. -/
def X1_airy_raw (_p : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 1, 0, 0]

/-- Raw coordinate vector field for `X2_airy`. -/
def X2_airy_raw (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 1, (p 3 + p 0) / p 2]

/-- Raw coordinate vector field for `X3_airy`. -/
def X3_airy_raw (_p : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- Smoothness of `A_airy_raw` on `U_airy`. -/
theorem contDiffOn_A_airy_raw : ContDiffOn ℝ ∞ A_airy_raw U_airy := by
  have hc0 := contDiffOn_coord U_airy 0; have hc2 := contDiffOn_coord U_airy 2
  have hc3 := contDiffOn_coord U_airy 3
  rw [contDiffOn_pi]; intro i; fin_cases i
  exacts [contDiffOn_const, hc2, hc3, (((hc2.mul (((hc0.mul hc2).sub hc0).sub contDiffOn_const)).sub
    (hc3.mul (hc2.add hc0))).sub (hc0.pow 2)).div hc2 fun _ hp ↦ hp]

/-- Smoothness of `X1_airy_raw` on `U_airy`. -/
theorem contDiffOn_X1_airy_raw : ContDiffOn ℝ ∞ X1_airy_raw U_airy := contDiffOn_const

/-- Smoothness of `X2_airy_raw` on `U_airy`. -/
theorem contDiffOn_X2_airy_raw : ContDiffOn ℝ ∞ X2_airy_raw U_airy := by
  rw [contDiffOn_pi]; intro i; fin_cases i
  exacts [contDiffOn_const, contDiffOn_const, contDiffOn_const,
    ((contDiffOn_coord U_airy 3).add (contDiffOn_coord U_airy 0)).div
      (contDiffOn_coord U_airy 2) fun _ hp ↦ hp]

/-- Smoothness of `X3_airy_raw` on `U_airy`. -/
theorem contDiffOn_X3_airy_raw : ContDiffOn ℝ ∞ X3_airy_raw U_airy := contDiffOn_const

/-- Vector field $A = \partial_x + u_1\partial_u + u_2\partial_{u_1} +
\frac{u_1(xu_1 - x - 1) - u_2(u_1 + x) - x^2}{u_1}\partial_{u_2}$. -/
def A_airy : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_airy := opensVF U_airy A_airy_raw contDiffOn_A_airy_raw

/-- Vector field $X_1 = \partial_u$. -/
def X1_airy : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_airy := opensVF U_airy X1_airy_raw contDiffOn_X1_airy_raw

/-- Vector field $X_2 = \partial_{u_1} + \frac{u_2 + x}{u_1}\partial_{u_2}$. -/
def X2_airy : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_airy := opensVF U_airy X2_airy_raw contDiffOn_X2_airy_raw

/-- Vector field $X_3 = \partial_{u_2}$. -/
def X3_airy : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U_airy := opensVF U_airy X3_airy_raw contDiffOn_X3_airy_raw

/-- Coordinate formula for `A_airy`. -/
@[simp] theorem A_airy_apply (p : U_airy) :
    (A_airy p : Fin 4 → ℝ) = ![1, p.1 2, p.1 3,
      (p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) - p.1 3 * (p.1 2 + p.1 0) - (p.1 0) ^ 2) / p.1 2] :=
  rfl

/-- Coordinate formula for `X1_airy`. -/
@[simp] theorem X1_airy_apply (p : U_airy) : (X1_airy p : Fin 4 → ℝ) = ![0, 1, 0, 0] := rfl

/-- Coordinate formula for `X2_airy`. -/
@[simp] theorem X2_airy_apply (p : U_airy) :
    (X2_airy p : Fin 4 → ℝ) = ![0, 0, 1, (p.1 3 + p.1 0) / p.1 2] := rfl

/-- Coordinate formula for `X3_airy`. -/
@[simp] theorem X3_airy_apply (p : U_airy) : (X3_airy p : Fin 4 → ℝ) = ![0, 0, 0, 1] := rfl

private theorem fderiv_X1_airy_raw_apply (x v : Fin 4 → ℝ) :
    fderiv ℝ X1_airy_raw x v = 0 := by
  have h : X1_airy_raw = fun _ : Fin 4 → ℝ ↦ (![0, 1, 0, 0] : Fin 4 → ℝ) := rfl
  rw [h, fderiv_const_apply]; rfl

private theorem fderiv_X2_airy_raw_apply {x : Fin 4 → ℝ} (hx2 : x 2 ≠ 0) (v : Fin 4 → ℝ) :
    fderiv ℝ X2_airy_raw x v =
      ![0, 0, 0, ((v 3 + v 0) * x 2 - (x 3 + x 0) * v 2) / (x 2) ^ 2] := by
  have hd : DifferentiableAt ℝ X2_airy_raw x :=
    (contDiffOn_X2_airy_raw.differentiableOn (by simp) x hx2).differentiableAt
      (U_airy.isOpen.mem_nhds hx2)
  refine airy_fderiv_vec_apply_of_hasDerivAt hd v _ fun i ↦ ?_; fin_cases i
  · simpa [X2_airy_raw] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [X2_airy_raw] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [X2_airy_raw] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · dsimp [X2_airy_raw]
    refine (((hasDerivAt_coord_line x v 3).fun_add (hasDerivAt_coord_line x v 0)).div
      (hasDerivAt_coord_line x v 2) (by simpa using hx2)).congr_deriv ?_
    simp only [zero_smul, add_zero]

/-- Fréchet derivative of `A_airy_raw` along `v`. -/
theorem fderiv_A_airy_raw_apply {x : Fin 4 → ℝ} (hx2 : x 2 ≠ 0) (v : Fin 4 → ℝ) :
    fderiv ℝ A_airy_raw x v =
      ![0, v 2, v 3,
        (((v 2 * (x 0 * x 2 - x 0 - 1) + x 2 * ((v 0 * x 2 + x 0 * v 2) - v 0)) -
            (v 3 * (x 2 + x 0) + x 3 * (v 2 + v 0)) - 2 * x 0 * v 0) * x 2 -
          (x 2 * (x 0 * x 2 - x 0 - 1) - x 3 * (x 2 + x 0) - (x 0) ^ 2) * v 2) / (x 2) ^ 2] := by
  have hd : DifferentiableAt ℝ A_airy_raw x :=
    (contDiffOn_A_airy_raw.differentiableOn (by simp) x hx2).differentiableAt
      (U_airy.isOpen.mem_nhds hx2)
  refine airy_fderiv_vec_apply_of_hasDerivAt hd v _ fun i ↦ ?_; fin_cases i
  · simpa [A_airy_raw] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · simpa [A_airy_raw] using hasDerivAt_coord_line x v 2
  · simpa [A_airy_raw] using hasDerivAt_coord_line x v 3
  · dsimp [A_airy_raw]
    have hc0 := hasDerivAt_coord_line x v 0; have hc2 := hasDerivAt_coord_line x v 2
    have hc3 := hasDerivAt_coord_line x v 3
    have h4 : HasDerivAt (fun t : ℝ ↦ ((x + t • v) 0) ^ 2) (2 * x 0 * v 0) 0 := by
      convert hc0.fun_pow 2 using 1; simp [mul_comm]
    have hnum := (((hc2.fun_mul (((hc0.fun_mul hc2).fun_sub hc0).sub_const 1)).fun_sub
      (hc3.fun_mul (hc2.fun_add hc0))).fun_sub h4)
    refine (hnum.div hc2 (by simpa using hx2)).congr_deriv ?_
    simp only [zero_smul, add_zero]

/-- Commutation relation $[X_1, A] = 0$ on $U_{\mathrm{airy}}$ (Section 5, Example 5.2). -/
theorem mlieBracket_X1_A_airy (p : U_airy) : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X1_airy A_airy p = 0 := by
  have h : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (opensVF U_airy X1_airy_raw contDiffOn_X1_airy_raw)
      (opensVF U_airy A_airy_raw contDiffOn_A_airy_raw) p = 0 := by
    rw [mlieBracket_opensVF_apply, fderiv_A_airy_raw_apply p.2, fderiv_X1_airy_raw_apply, sub_zero]
    funext i; fin_cases i
    · change (0 : ℝ) = 0; rfl
    · change (0 : ℝ) = 0; rfl
    · change (0 : ℝ) = 0; rfl
    · have hx10 : X1_airy_raw p.1 0 = 0 := rfl
      have hx12 : X1_airy_raw p.1 2 = 0 := rfl
      have hx13 : X1_airy_raw p.1 3 = 0 := rfl
      change (((X1_airy_raw p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) +
          p.1 2 * ((X1_airy_raw p.1 0 * p.1 2 + p.1 0 * X1_airy_raw p.1 2) -
            X1_airy_raw p.1 0)) -
          (X1_airy_raw p.1 3 * (p.1 2 + p.1 0) +
            p.1 3 * (X1_airy_raw p.1 2 + X1_airy_raw p.1 0)) -
          2 * p.1 0 * X1_airy_raw p.1 0) * p.1 2 -
          (p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) -
            p.1 3 * (p.1 2 + p.1 0) - (p.1 0) ^ 2) * X1_airy_raw p.1 2) / (p.1 2) ^ 2 = (0 : ℝ)
      rw [hx10, hx12, hx13]; ring
  exact h

/-- Commutation relation $[X_2, A] = X_1 + \frac{u_2 + x}{u_1} X_2$ on $U_{\mathrm{airy}}$. -/
theorem mlieBracket_X2_A_airy (p : U_airy) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X2_airy A_airy p =
      X1_airy p + ((p.1 3 + p.1 0) / p.1 2) • X2_airy p := by
  have hp2 : p.1 2 ≠ 0 := p.2
  have h : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (opensVF U_airy X2_airy_raw contDiffOn_X2_airy_raw)
      (opensVF U_airy A_airy_raw contDiffOn_A_airy_raw) p =
      X1_airy p + ((p.1 3 + p.1 0) / p.1 2) • X2_airy p := by
    rw [mlieBracket_opensVF_apply, fderiv_A_airy_raw_apply p.2, fderiv_X2_airy_raw_apply p.2]
    funext i; fin_cases i
    · change (0 - 0 : ℝ) = 0 + ((p.1 3 + p.1 0) / p.1 2) * 0; ring
    · change (1 - 0 : ℝ) = 1 + ((p.1 3 + p.1 0) / p.1 2) * 0; ring
    · change ((p.1 3 + p.1 0) / p.1 2 - 0 : ℝ) = 0 + ((p.1 3 + p.1 0) / p.1 2) * 1; ring
    · have h0 : X2_airy_raw p.1 0 = 0 := rfl
      have h2 : X2_airy_raw p.1 2 = 1 := rfl
      have h3 : X2_airy_raw p.1 3 = (p.1 3 + p.1 0) / p.1 2 := rfl
      have ha0 : A_airy_raw p.1 0 = 1 := rfl
      have ha2 : A_airy_raw p.1 2 = p.1 3 := rfl
      have ha3 : A_airy_raw p.1 3 =
          (p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) - p.1 3 * (p.1 2 + p.1 0) - (p.1 0) ^ 2) /
            p.1 2 := rfl
      change (((X2_airy_raw p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) +
          p.1 2 * ((X2_airy_raw p.1 0 * p.1 2 + p.1 0 * X2_airy_raw p.1 2) -
            X2_airy_raw p.1 0)) -
          (X2_airy_raw p.1 3 * (p.1 2 + p.1 0) +
            p.1 3 * (X2_airy_raw p.1 2 + X2_airy_raw p.1 0)) -
          2 * p.1 0 * X2_airy_raw p.1 0) * p.1 2 -
          (p.1 2 * (p.1 0 * p.1 2 - p.1 0 - 1) - p.1 3 * (p.1 2 + p.1 0) - (p.1 0) ^ 2) *
            X2_airy_raw p.1 2) / (p.1 2) ^ 2 -
          ((A_airy_raw p.1 3 + A_airy_raw p.1 0) * p.1 2 -
            (p.1 3 + p.1 0) * A_airy_raw p.1 2) / (p.1 2) ^ 2 =
        0 + ((p.1 3 + p.1 0) / p.1 2) * ((p.1 3 + p.1 0) / p.1 2)
      rw [h0, h2, h3, ha0, ha2, ha3]
      field_simp [hp2]; ring
  exact h

/-- Commutation relation $[X_2, X_1] = 0$ on $U_{\mathrm{airy}}$ (Section 5, Example 5.2). -/
theorem mlieBracket_X2_X1_airy (p : U_airy) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X2_airy X1_airy p = 0 := by
  have h : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (opensVF U_airy X2_airy_raw contDiffOn_X2_airy_raw)
      (opensVF U_airy X1_airy_raw contDiffOn_X1_airy_raw) p = 0 := by
    rw [mlieBracket_opensVF_apply, fderiv_X1_airy_raw_apply, fderiv_X2_airy_raw_apply p.2]
    funext i; fin_cases i
    · change (0 - 0 : ℝ) = 0; ring
    · change (0 - 0 : ℝ) = 0; ring
    · change (0 - 0 : ℝ) = 0; ring
    · simp only [Fin.isValue, Pi.sub_apply]
      have hx10 : X1_airy_raw p.1 0 = 0 := rfl
      have hx12 : X1_airy_raw p.1 2 = 0 := rfl
      have hx13 : X1_airy_raw p.1 3 = 0 := rfl
      change 0 - ((X1_airy_raw p.1 3 + X1_airy_raw p.1 0) * p.1 2 -
          (p.1 3 + p.1 0) * X1_airy_raw p.1 2) / (p.1 2) ^ 2 = (0 : ℝ)
      rw [hx10, hx12, hx13]; ring
  exact h

/-- Frame matrix $(A, X_1, X_2, X_3)$ at $p \in U_{\mathrm{airy}}$. -/
def frameMatrix_airy (p : U_airy) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![A_airy p, X1_airy p, X2_airy p, X3_airy p]

/-- Determinant identity $\Delta = \det(A, X_1, X_2, X_3) = 1$ on $U_{\mathrm{airy}}$. -/
theorem det_frameMatrix_airy (p : U_airy) : (frameMatrix_airy p).det = 1 := by
  rw [Matrix.det_fin_four]
  have h00 : frameMatrix_airy p 0 0 = 1 := rfl
  have h10 : frameMatrix_airy p 1 0 = 0 := rfl
  have h11 : frameMatrix_airy p 1 1 = 1 := rfl
  have h12 : frameMatrix_airy p 1 2 = 0 := rfl
  have h13 : frameMatrix_airy p 1 3 = 0 := rfl
  have h20 : frameMatrix_airy p 2 0 = 0 := rfl
  have h21 : frameMatrix_airy p 2 1 = 0 := rfl
  have h22 : frameMatrix_airy p 2 2 = 1 := rfl
  have h30 : frameMatrix_airy p 3 0 = 0 := rfl
  have h31 : frameMatrix_airy p 3 1 = 0 := rfl
  have h32 : frameMatrix_airy p 3 2 = 0 := rfl
  have h33 : frameMatrix_airy p 3 3 = 1 := rfl
  rw [h00, h10, h11, h12, h13, h20, h21, h22, h30, h31, h32, h33]; ring

/-- Non-vanishing of the frame determinant $\Delta = 1 \neq 0$ on $U_{\mathrm{airy}}$. -/
theorem det_frameMatrix_airy_ne_zero (p : U_airy) : (frameMatrix_airy p).det ≠ 0 := by
  rw [det_frameMatrix_airy]; exact one_ne_zero

/-- Pointwise linear independence of $\{A, X_1, X_2, X_3\}$ on $U_{\mathrm{airy}}$. -/
theorem linearIndependent_frame_airy (p : U_airy) :
    LinearIndependent ℝ ![A_airy p, X1_airy p, X2_airy p, X3_airy p] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  have h2 := congrFun hc 2; have h3 := congrFun hc 3
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3
  have ha0 : (A_airy p : Fin 4 → ℝ) 0 = 1 := rfl
  have ha1 : (A_airy p : Fin 4 → ℝ) 1 = p.1 2 := rfl
  have ha2 : (A_airy p : Fin 4 → ℝ) 2 = p.1 3 := rfl
  have hx10 : (X1_airy p : Fin 4 → ℝ) 0 = 0 := rfl
  have hx11 : (X1_airy p : Fin 4 → ℝ) 1 = 1 := rfl
  have hx12 : (X1_airy p : Fin 4 → ℝ) 2 = 0 := rfl
  have hx13 : (X1_airy p : Fin 4 → ℝ) 3 = 0 := rfl
  have hx20 : (X2_airy p : Fin 4 → ℝ) 0 = 0 := rfl
  have hx21 : (X2_airy p : Fin 4 → ℝ) 1 = 0 := rfl
  have hx22 : (X2_airy p : Fin 4 → ℝ) 2 = 1 := rfl
  have hx30 : (X3_airy p : Fin 4 → ℝ) 0 = 0 := rfl
  have hx31 : (X3_airy p : Fin 4 → ℝ) 1 = 0 := rfl
  have hx32 : (X3_airy p : Fin 4 → ℝ) 2 = 0 := rfl
  have hx33 : (X3_airy p : Fin 4 → ℝ) 3 = 1 := rfl
  change c 0 * (A_airy p : Fin 4 → ℝ) 0 + c 1 * (X1_airy p : Fin 4 → ℝ) 0 +
      c 2 * (X2_airy p : Fin 4 → ℝ) 0 + c 3 * (X3_airy p : Fin 4 → ℝ) 0 = 0 at h0
  change c 0 * (A_airy p : Fin 4 → ℝ) 1 + c 1 * (X1_airy p : Fin 4 → ℝ) 1 +
      c 2 * (X2_airy p : Fin 4 → ℝ) 1 + c 3 * (X3_airy p : Fin 4 → ℝ) 1 = 0 at h1
  change c 0 * (A_airy p : Fin 4 → ℝ) 2 + c 1 * (X1_airy p : Fin 4 → ℝ) 2 +
      c 2 * (X2_airy p : Fin 4 → ℝ) 2 + c 3 * (X3_airy p : Fin 4 → ℝ) 2 = 0 at h2
  change c 0 * (A_airy p : Fin 4 → ℝ) 3 + c 1 * (X1_airy p : Fin 4 → ℝ) 3 +
      c 2 * (X2_airy p : Fin 4 → ℝ) 3 + c 3 * (X3_airy p : Fin 4 → ℝ) 3 = 0 at h3
  rw [ha0, hx10, hx20, hx30] at h0
  rw [ha1, hx11, hx21, hx31] at h1
  rw [ha2, hx12, hx22, hx32] at h2
  rw [hx13, hx33] at h3
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linear_combination h1 - p.1 2 * hc0
  have hc2 : c 2 = 0 := by linear_combination h2 - p.1 3 * hc0
  have hc3 : c 3 = 0 := by rw [hc0, hc2] at h3; linarith
  intro i; fin_cases i <;> assumption

/-- Any frame on `U : Opens (Fin 4 → ℝ)` satisfying the Airy bracket relations defines a
$\mathcal{C}^{\infty}$-structure for $\mathcal{S}(\{A\})$. -/
theorem isCInfStructure_of_airy_brackets
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)} {A X1 X2 X3 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) U}
    (hli : ∀ p : U, LinearIndependent ℝ ![A p, X1 p, X2 p, X3 p])
    (hbr1 : ∀ p : U, mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X1 A p = 0)
    (hbr2A : ∀ p : U, mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X2 A p =
      X1 p + ((p.1 3 + p.1 0) / p.1 2) • X2 p)
    (hbr21 : ∀ p : U, mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X2 X1 p = 0) (hU2 : ∀ p : U, p.1 2 ≠ 0) :
    IsCInfStructure (fun _ : Fin 1 ↦ A) ![X1, X2, X3] := by
  intro k; fin_cases k <;> dsimp only at *
  · refine ⟨fun p ↦ ?_, fun i ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc
      have h0_eq : Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
          (fun i : Fin 1 ↦ partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3]
            (0 : Fin 3).castSucc i p) (X1 p) 0 = A p := rfl
      have h1_eq : Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
          (fun i : Fin 1 ↦ partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3]
            (0 : Fin 3).castSucc i p) (X1 p) 1 = X1 p := rfl
      let c' : Fin 2 → ℝ := c
      have hc0 : ∑ i : Fin 2, c' i •
          Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
            (fun i : Fin 1 ↦ partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3]
              (0 : Fin 3).castSucc i p) (X1 p) i = 0 := hc
      have hc' : c' 0 • A p + c' 1 • X1 p = 0 := by
        rw [Fin.sum_univ_two, h0_eq, h1_eq] at hc0; exact hc0
      have hc4 : ∑ i : Fin 4, ![c' 0, c' 1, 0, 0] i • ![A p, X1 p, X2 p, X3 p] i = 0 := by
        rw [Fin.sum_univ_four]
        change c' 0 • A p + c' 1 • X1 p + (0 : ℝ) • X2 p + (0 : ℝ) • X3 p = 0
        rw [zero_smul, zero_smul, add_zero, add_zero]; exact hc'
      have h0 := Fintype.linearIndependent_iff.mp (hli p) ![c' 0, c' 1, 0, 0] hc4
      intro j; fin_cases j <;> [exact h0 0; exact h0 1]
    · fin_cases i; refine ⟨0, fun _ ↦ 0, fun p ↦ ?_⟩
      change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X1 A p = (0 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U; ℝ⟯) p • X1 p +
        ∑ j : Fin 1, (0 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U; ℝ⟯) p • A p
      rw [Fin.sum_univ_one, hbr1]; simp
  · refine ⟨fun p ↦ ?_, fun i ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc
      have h0_eq : Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
          (fun i : Fin 2 ↦ partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3]
            (1 : Fin 3).castSucc i p) (X2 p) 0 = A p := rfl
      have h1_eq : Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
          (fun i : Fin 2 ↦ partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3]
            (1 : Fin 3).castSucc i p) (X2 p) 1 = X1 p := rfl
      have h2_eq : Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
          (fun i : Fin 2 ↦ partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3]
            (1 : Fin 3).castSucc i p) (X2 p) 2 = X2 p := rfl
      let c' : Fin 3 → ℝ := c
      have hc0 : ∑ i : Fin 3, c' i •
          Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
            (fun i : Fin 2 ↦ partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3]
              (1 : Fin 3).castSucc i p) (X2 p) i = 0 := hc
      have hc' : c' 0 • A p + c' 1 • X1 p + c' 2 • X2 p = 0 := by
        rw [Fin.sum_univ_three, h0_eq, h1_eq, h2_eq] at hc0; exact hc0
      have hc4 : ∑ i : Fin 4, ![c' 0, c' 1, c' 2, 0] i • ![A p, X1 p, X2 p, X3 p] i = 0 := by
        rw [Fin.sum_univ_four]
        change c' 0 • A p + c' 1 • X1 p + c' 2 • X2 p + (0 : ℝ) • X3 p = 0
        rw [zero_smul, add_zero]; exact hc'
      have h0 := Fintype.linearIndependent_iff.mp (hli p) ![c' 0, c' 1, c' 2, 0] hc4
      intro j; fin_cases j <;> [exact h0 0; exact h0 1; exact h0 2]
    · let g_fn : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U; ℝ⟯ :=
        opensScalar U (fun q : Fin 4 → ℝ ↦ (q 3 + q 0) / q 2)
          (((contDiffOn_coord U 3).add (contDiffOn_coord U 0)).div
            (contDiffOn_coord U 2) fun _ hp ↦ hU2 ⟨_, hp⟩)
      fin_cases i
      · refine ⟨g_fn, ![0, 1], fun p ↦ ?_⟩
        change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X2 A p = g_fn p • X2 p +
          ∑ j : Fin 2, (![0, 1] j : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U; ℝ⟯) p • (![A, X1] j) p
        rw [Fin.sum_univ_two, hbr2A]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContMDiffMap.coe_zero,
          Pi.zero_apply, zero_smul, zero_add, ContMDiffMap.coe_one, Pi.one_apply, one_smul]
        rw [add_comm]; rfl
      · refine ⟨0, ![0, 0], fun p ↦ ?_⟩
        change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X2 X1 p = (0 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U; ℝ⟯) p • X2 p +
          ∑ j : Fin 2, (![0, 0] j : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), U; ℝ⟯) p • (![A, X1] j) p
        rw [Fin.sum_univ_two, hbr21]; simp
  · apply isCInfSymmetry_corank_one (by simp)
    intro p
    have heq : (Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
        (fun a : Fin (1 + 2) ↦
          partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3] (2 : Fin 3).castSucc a p)
        (X3 p)) = ![A p, X1 p, X2 p, X3 p] := by
      funext j; fin_cases j <;> rfl
    change LinearIndependent ℝ
      (Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p)
        (fun a : Fin (1 + 2) ↦
          partialFrame (fun _ : Fin 1 ↦ A) ![X1, X2, X3] (2 : Fin 3).castSucc a p)
        (X3 p))
    rw [heq]; exact hli p

/-- $\langle X_1, X_2, X_3 \rangle$ is a $\mathcal{C}^{\infty}$-structure for
$\mathcal{Z} = \mathcal{S}(\{A\})$ on $U_{\mathrm{airy}}$. -/
theorem isCInfStructure_airy :
    IsCInfStructure (fun _ : Fin 1 ↦ A_airy) ![X1_airy, X2_airy, X3_airy] :=
  isCInfStructure_of_airy_brackets linearIndependent_frame_airy mlieBracket_X1_A_airy
    mlieBracket_X2_A_airy mlieBracket_X2_X1_airy (fun p ↦ p.2)

end Papers.arxiv_2305_07509
