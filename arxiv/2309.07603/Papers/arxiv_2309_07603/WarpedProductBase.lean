/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mehraj Ahmad Lone and Prince Majeed, "Warped product Quasi Bi-slant Submanifolds of Kaehler
Manifolds", arXiv:2309.07603 (staged 2023-09-14), https://arxiv.org/abs/2309.07603. Original
paper copyright (c) 2023 Mehraj Ahmad Lone and Prince Majeed, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (including statement corrections and explicit
counterexamples documented in README.md#formalization-notes); no endorsement by the original authors
is implied. See
Papers/arxiv_2309_07603/README.md. -/

public import Papers.arxiv_2309_07603.QuasiBiSlant
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd

import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Warped Product Quasi Bi-Slant Submanifolds: Geometry, Eq. (5.1) & Lemma 5.1

Base warped-product quasi bi-slant setup and first half of Section 5 of *Warped product Quasi
Bi-slant Submanifolds of Kaehler Manifolds* (`arXiv:2309.07603`, staged 2023-09-14):

1. Horizontal and vertical tangent distributions `horizSubmodule` and `vertSubmodule` on
   `M₁ × M₂`, with orthogonality under `IsWarpedProduct I₁ I₂ M₂ f`.
2. Bishop–O'Neill Levi-Civita connection formulas (Equation (5.1)):
   `∇_X Z = ∇_Z X = (X ln f) Z` (`leviCivita_prodVectorField_horiz_vert`,
   `leviCivita_prodVectorField_vert_horiz`) and total geodesicity of `M₁`
   (`leviCivita_prodVectorField_horiz_horiz_mem`).
3. Warped product quasi bi-slant submanifold predicate `IsWarpedProductQuasiBiSlant`.
4. **Lemma 5.1** (`inner_secondFundamentalForm_horiz_norAlmostComplex_vert` and
   `inner_secondFundamentalForm_horiz_norAlmostComplex_vert_stmt`) and **Step A**
   (`mvfderiv_inner_tan_vert_horiz`).

## Main declarations

* `Papers.arxiv_2309_07603.horizSubmodule`, `Papers.arxiv_2309_07603.vertSubmodule`: horizontal
  and vertical tangent distributions on `M₁ × M₂`.
* `Papers.arxiv_2309_07603.IsWarpedProductQuasiBiSlant`: warped product quasi bi-slant
  submanifold structure `M = M₁ ×_f M₂`.
* `Papers.arxiv_2309_07603.leviCivita_prodVectorField_horiz_vert`: Bishop–O'Neill connection
  identity `∇_X Z = (X ln f) Z` (Equation (5.1)).
* `IsWarpedProductQuasiBiSlant.inner_secondFundamentalForm_horiz_norAlmostComplex_vert`: Lemma 5.1.

## Source correspondence

* `quasi_bislant.tex`, Section 5 (`\label{5.1}`, Lemma 5.1).

## Formalization Notes

None for the statements of Section 5 (Lemma 5.1 swaps the variable names `Y` and `Z` between its
quantifier line and its proof; both forms are proved in `WarpedProductBase.lean`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti VectorField
open PaperLib.Geometry.Riemannian TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2309_07603

section HorizVert

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

variable (I₁ I₂) in
/-- The horizontal tangent distribution `TM₁` on `M₁ × M₂`, consisting of tangent vectors whose
second component vanishes under `tangentSpaceProdEquiv`. -/
def horizSubmodule (p : M₁ × M₂) : Submodule ℝ (TangentSpace (I₁.prod I₂) p) where
  carrier := {v | (tangentSpaceProdEquiv p v).2 = 0}
  zero_mem' := by
    change (tangentSpaceProdEquiv p 0).2 = 0
    rw [map_zero]; rfl
  add_mem' ha hb := by
    change (tangentSpaceProdEquiv p (_ + _)).2 = 0
    rw [map_add, Prod.snd_add, ha, hb, add_zero]
  smul_mem' c _ ha := by
    change (tangentSpaceProdEquiv p (c • _)).2 = 0
    rw [map_smul]
    change c • (tangentSpaceProdEquiv p _).2 = 0
    rw [ha, smul_zero]

variable (I₁ I₂) in
/-- The vertical tangent distribution `TM₂` on `M₁ × M₂`, consisting of tangent vectors whose first
component vanishes under `tangentSpaceProdEquiv`. -/
def vertSubmodule (p : M₁ × M₂) : Submodule ℝ (TangentSpace (I₁.prod I₂) p) where
  carrier := {v | (tangentSpaceProdEquiv p v).1 = 0}
  zero_mem' := by
    change (tangentSpaceProdEquiv p 0).1 = 0
    rw [map_zero]; rfl
  add_mem' ha hb := by
    change (tangentSpaceProdEquiv p (_ + _)).1 = 0
    rw [map_add, Prod.fst_add, ha, hb, add_zero]
  smul_mem' c _ ha := by
    change (tangentSpaceProdEquiv p (c • _)).1 = 0
    rw [map_smul]
    change c • (tangentSpaceProdEquiv p _).1 = 0
    rw [ha, smul_zero]

@[simp, grind =]
theorem mem_horizSubmodule {p : M₁ × M₂} {v : TangentSpace (I₁.prod I₂) p} :
    v ∈ horizSubmodule I₁ I₂ p ↔ (tangentSpaceProdEquiv p v).2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_vertSubmodule {p : M₁ × M₂} {v : TangentSpace (I₁.prod I₂) p} :
    v ∈ vertSubmodule I₁ I₂ p ↔ (tangentSpaceProdEquiv p v).1 = 0 := Iff.rfl

/-- Horizontal lift `prodVectorField X₁ 0` of a vector field `X₁` on `M₁` lies in
`horizSubmodule`. -/
theorem prodVectorField_zero_right_mem_horizSubmodule
    (X₁ : Π x : M₁, TangentSpace I₁ x) (p : M₁ × M₂) :
    prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y) p ∈
      horizSubmodule I₁ I₂ p := by
  simp

/-- Vertical lift `prodVectorField 0 Z₂` of a vector field `Z₂` on `M₂` lies in
`vertSubmodule`. -/
theorem prodVectorField_zero_left_mem_vertSubmodule
    (Z₂ : Π y : M₂, TangentSpace I₂ y) (p : M₁ × M₂) :
    prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂ p ∈
      vertSubmodule I₁ I₂ p := by
  simp

/-- In a warped product `M₁ ×_f M₂`, `horizSubmodule` and `vertSubmodule` are orthogonal
complementary distributions. -/
theorem isOrthogonalCompl_horiz_vert
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [RiemannianBundle (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)]
    {f : M₁ → ℝ} (hw : IsWarpedProduct I₁ I₂ M₂ f) :
    IsOrthogonalCompl (I₁.prod I₂) (horizSubmodule (M₁ := M₁) (M₂ := M₂) I₁ I₂)
      (vertSubmodule (M₁ := M₁) (M₂ := M₂) I₁ I₂) := by
  rw [isOrthogonalCompl_iff]
  intro p
  refine ⟨eq_top_iff.mpr fun v _ ↦ ?_, fun u hu w hw_mem ↦ ?_⟩
  · let e := tangentSpaceProdEquiv (I := I₁) (J := I₂) p
    have hsum : e.symm ((e v).1, 0) + e.symm (0, (e v).2) = v := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, e.symm_apply_apply]
    refine hsum ▸ Submodule.add_mem_sup ?_ ?_
    · rw [mem_horizSubmodule]
      change (e (e.symm ((e v).1, 0))).2 = 0
      rw [e.apply_symm_apply]
    · rw [mem_vertSubmodule]
      change (e (e.symm (0, (e v).2))).1 = 0
      rw [e.apply_symm_apply]
  · rw [hw.inner_eq, mem_horizSubmodule.mp hu, mem_vertSubmodule.mp hw_mem]
    simp

end HorizVert

section WarpedProductSubmanifolds

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [I₁.Boundaryless] [T2Space M₁]
  [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [I₂.Boundaryless] [T2Space M₂]
  [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  [RiemannianBundle (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)]
  [IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
    (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)]

omit [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)] in
/-- Derivative of `log ∘ f` along a tangent vector `v` at `x`: `(v ln f) = (v f) / f(x)`. -/
theorem mvfderiv_log_comp_eq_div {f : M₁ → ℝ}
    (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf_pos : ∀ x : M₁, 0 < f x)
    (x : M₁) (v : TangentSpace I₁ x) :
    mvfderiv I₁ (Real.log ∘ f) x v = mvfderiv I₁ f x v / f x := by
  have hlog_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) Real.log (f x) :=
    ((Real.contDiffAt_log.mpr (hf_pos x).ne').contMDiffAt (n := (1 : ℕ∞ω))).mdifferentiableAt
      (by simp)
  have hf_md : MDiffAt f x := (hf x).mdifferentiableAt (by simp)
  rw [mvfderiv_comp x hlog_md hf_md, ContinuousLinearMap.comp_apply]
  have hd : mvfderiv 𝓘(ℝ) Real.log (f x)
      ((NormedSpace.fromTangentSpace (f x)).symm (mvfderiv I₁ f x v)) =
      deriv Real.log (f x) * mvfderiv I₁ f x v := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ Real.log (f x)
        (NormedSpace.fromTangentSpace (f x)
          ((NormedSpace.fromTangentSpace (f x)).symm (mvfderiv I₁ f x v))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [show mvfderiv 𝓘(ℝ) Real.log (f x) (mfderiv I₁ 𝓘(ℝ) f x v) =
      mvfderiv 𝓘(ℝ) Real.log (f x)
        ((NormedSpace.fromTangentSpace (f x)).symm (mvfderiv I₁ f x v)) from rfl,
    hd, Real.deriv_log (f x), div_eq_inv_mul]

omit [I₁.Boundaryless] [T2Space M₁] [I₂.Boundaryless] [T2Space M₂] in
/-- **Bishop–O'Neill connection identity (Equation (5.1))**: on a warped product `M₁ ×_f M₂` with
positive smooth warping function `f : M₁ → ℝ`, `∇_{X₁} Z₂ = (X₁ ln f) Z₂` for horizontal `X₁` and
vertical `Z₂`. -/
theorem leviCivita_prodVectorField_horiz_vert
    {f : M₁ → ℝ} (hw : IsWarpedProduct I₁ I₂ M₂ f)
    (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf_pos : ∀ x : M₁, 0 < f x)
    {X₁ : Π x : M₁, TangentSpace I₁ x} {Z₂ : Π y : M₂, TangentSpace I₂ y}
    (p : M₁ × M₂) (hZ₂ : MDiffAt (T% Z₂) p.2) :
    leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
        (prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂) p
        (prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y) p) =
      mvfderiv I₁ (Real.log ∘ f) p.1 (X₁ p.1) •
        prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂ p := by
  have : IsManifold I₁ 2 M₁ := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I₂ 2 M₂ := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (I₁.prod I₂) 1 (E₁ × E₂)
      (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h0_md : MDiffAt (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₁)).mdifferentiableAt (by simp)
  have hf_md : MDiffAt f p.1 := (hf p.1).mdifferentiableAt (by simp)
  let e := tangentSpaceProdEquiv (I := I₁) (J := I₂) p
  apply e.injective
  rw [hw.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hf_md h0_md hZ₂]
  simp only [e, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
    (leviCivitaConnection I₁ M₁).isCovariantDerivativeOnUniv.zero, inner_zero_left, mul_zero,
    zero_smul, sub_zero, map_zero, zero_apply, zero_div, zero_add, add_zero,
    map_smul, Prod.smul_mk, smul_zero, mvfderiv_log_comp_eq_div hf hf_pos]

omit [I₁.Boundaryless] [T2Space M₁] [I₂.Boundaryless] [T2Space M₂] in
/-- Symmetric Bishop–O'Neill connection identity (Equation (5.1)):
`∇_{Z₂} X₁ = (X₁ ln f) Z₂` for horizontal `X₁` and vertical `Z₂`. -/
theorem leviCivita_prodVectorField_vert_horiz
    {f : M₁ → ℝ} (hw : IsWarpedProduct I₁ I₂ M₂ f)
    (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf_pos : ∀ x : M₁, 0 < f x)
    {X₁ : Π x : M₁, TangentSpace I₁ x} {Z₂ : Π y : M₂, TangentSpace I₂ y}
    (p : M₁ × M₂) (hX₁ : MDiffAt (T% X₁) p.1) :
    leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
        (prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)) p
        (prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂ p) =
      mvfderiv I₁ (Real.log ∘ f) p.1 (X₁ p.1) •
        prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂ p := by
  have : IsManifold I₁ 2 M₁ := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (I₁.prod I₂) 1 (E₁ × E₂)
      (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let e := tangentSpaceProdEquiv (I := I₁) (J := I₂) p
  apply e.injective
  rw [hw.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
    ((hf p.1).mdifferentiableAt (by simp)) hX₁]
  simp only [e, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, map_smul,
    Prod.smul_mk, smul_zero, mvfderiv_log_comp_eq_div hf hf_pos]

omit [I₁.Boundaryless] [T2Space M₁] [I₂.Boundaryless] [T2Space M₂] in
/-- Total geodesicity of the base factor `M₁` in `M₁ ×_f M₂`: for horizontal fields `X₁, Y₁`,
`∇_{X₁} Y₁` lies in `horizSubmodule`. -/
theorem leviCivita_prodVectorField_horiz_horiz_mem
    {f : M₁ → ℝ} (hw : IsWarpedProduct I₁ I₂ M₂ f)
    (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f)
    {X₁ Y₁ : Π x : M₁, TangentSpace I₁ x} (p : M₁ × M₂) (hY₁ : MDiffAt (T% Y₁) p.1) :
    leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
        (prodVectorField Y₁ (0 : Π y : M₂, TangentSpace I₂ y)) p
        (prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y) p) ∈
      horizSubmodule I₁ I₂ p := by
  have : IsManifold I₁ 2 M₁ := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (I₁.prod I₂) 1 (E₁ × E₂)
      (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [mem_horizSubmodule,
    hw.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
      ((hf p.1).mdifferentiableAt (by simp)) hY₁]
  simp

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ F (fun y : N ↦ TangentSpace I' y)]

variable (I₁ I₂ I') in
/-- **Warped product quasi bi-slant submanifold** `M = M₁ ×_f M₂` of a Kähler manifold `(N, J, g)`:
`M₁ × M₂` carries the warped product metric with smooth positive warping function `f : M₁ → ℝ`, and
`φ : M₁ × M₂ → N` is a `C^∞` isometric immersion with quasi bi-slant decomposition
`T(M₁ × M₂) = D ⊕ D₁ ⊕ D₂` aligned with `D = TM₁` and `D₁ ⊕ D₂ = TM₂` (with `D₂` invariant along
`M₁`, matching `M₂ = M_{θ₁} × M_{θ₂}`). -/
structure IsWarpedProductQuasiBiSlant (f : M₁ → ℝ) (φ : C^∞⟮I₁.prod I₂, M₁ × M₂; I', N⟯)
    (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (D D₁ D₂ : ∀ p : M₁ × M₂, Submodule ℝ (TangentSpace (I₁.prod I₂) p))
    (θ₁ θ₂ : ℝ) : Prop where
  /-- Warped product metric `g = g₁ + f² g₂` on `M₁ × M₂`. -/
  warped : IsWarpedProduct I₁ I₂ M₂ f
  /-- Smoothness of the warping function `f`. -/
  contMDiff_f : ContMDiff I₁ 𝓘(ℝ) ∞ f
  /-- Strict positivity of the warping function `f`. -/
  f_pos : ∀ x : M₁, 0 < f x
  /-- Isometric immersion `φ : M₁ ×_f M₂ → N`. -/
  isometric : IsIsometricImmersion (I₁.prod I₂) I' ∞ φ
  /-- Kähler structure on the ambient manifold `N`. -/
  kahler : J.IsKahlerStructure
  /-- Quasi bi-slant decomposition `(D, D₁, D₂, θ₁, θ₂)`. -/
  quasiBiSlant : IsQuasiBiSlant (I₁.prod I₂) I' φ J D D₁ D₂ θ₁ θ₂
  /-- The invariant distribution `D` is the horizontal tangent bundle `TM₁`. -/
  D_eq_horiz : ∀ p : M₁ × M₂, D p = horizSubmodule I₁ I₂ p
  /-- The sum of the two slant distributions `D₁ ⊕ D₂` is the vertical tangent bundle `TM₂`. -/
  D₁_sup_D₂_eq_vert : ∀ p : M₁ × M₂, D₁ p ⊔ D₂ p = vertSubmodule I₁ I₂ p
  /-- Vertical lift invariance of `D₂` along `M₁` (`M₂ = M_{θ₁} × M_{θ₂}`). -/
  D₂_vert_invariant :
    ∀ (x₁ x₂ : M₁) (y : M₂) (v₂ : TangentSpace I₂ y),
      (tangentSpaceProdEquiv (x₁, y)).symm (0, v₂) ∈ D₂ (x₁, y) →
        (tangentSpaceProdEquiv (x₂, y)).symm (0, v₂) ∈ D₂ (x₂, y)

namespace IsWarpedProductQuasiBiSlant

variable {f : M₁ → ℝ} {φ : C^∞⟮I₁.prod I₂, M₁ × M₂; I', N⟯}
  {J : TauCeti.SmoothAlmostComplexStructure I' N}
  {D D₁ D₂ : ∀ p : M₁ × M₂, Submodule ℝ (TangentSpace (I₁.prod I₂) p)}
  {θ₁ θ₂ : ℝ}
  (hwq : IsWarpedProductQuasiBiSlant I₁ I₂ I' f φ J D D₁ D₂ θ₁ θ₂)
include hwq

omit [I₁.Boundaryless] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [I₂.Boundaryless] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
    (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)] in
/-- Orthogonality between `horizSubmodule` and `vertSubmodule` on `M₁ ×_f M₂`. -/
theorem inner_horiz_vert {p : M₁ × M₂} {u w : TangentSpace (I₁.prod I₂) p}
    (hu : u ∈ horizSubmodule I₁ I₂ p) (hw : w ∈ vertSubmodule I₁ I₂ p) :
    inner ℝ u w = 0 :=
  ((isOrthogonalCompl_iff.mp (isOrthogonalCompl_horiz_vert hwq.warped)) p).2 u hu w hw

omit [I₁.Boundaryless] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [I₂.Boundaryless] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
    (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)] in
/-- Tangential part `φ_p` preserves `horizSubmodule`. -/
theorem tanAlmostComplex_horiz_mem {p : M₁ × M₂}
    {v : TangentSpace (I₁.prod I₂) p} (hv : v ∈ horizSubmodule I₁ I₂ p) :
    tanAlmostComplex (I₁.prod I₂) I' φ J p v ∈ horizSubmodule I₁ I₂ p := by
  rw [← hwq.D_eq_horiz] at hv ⊢
  exact (hwq.quasiBiSlant.tan_mem_D_and_nor_eq_zero hwq.isometric hv).1

omit [I₁.Boundaryless] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [I₂.Boundaryless] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
    (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)] in
/-- Tangential part `φ_p` preserves `vertSubmodule`. -/
theorem tanAlmostComplex_vert_mem {p : M₁ × M₂}
    {v : TangentSpace (I₁.prod I₂) p} (hv : v ∈ vertSubmodule I₁ I₂ p) :
    tanAlmostComplex (I₁.prod I₂) I' φ J p v ∈ vertSubmodule I₁ I₂ p := by
  have hJ := hwq.kahler.isRiemannianHermitian
  rw [← hwq.D₁_sup_D₂_eq_vert] at hv ⊢
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Submodule.mem_sup.mp hv
  rw [← hv12, map_add]
  exact Submodule.add_mem_sup (hwq.quasiBiSlant.tanAlmostComplex_mem_D₁ hwq.isometric hJ hv₁)
    (hwq.quasiBiSlant.tanAlmostComplex_mem_D₂ hwq.isometric hJ hv₂)

/-- **Lemma 5.1 (proof form)**: for horizontal vector fields `X, Y ∈ Γ(M₁)` and a vertical vector
field `Z ∈ Γ(M₂)`,
`g(σ(X, Y), ω Z) = g(σ(X, Z), ω QY) + g(σ(X, Z), ω RY)` (note both sides vanish since `Y ∈ D`). -/
theorem inner_secondFundamentalForm_horiz_norAlmostComplex_vert
    (X₁ Y₁ : Π x : M₁, TangentSpace I₁ x) (Z₂ : Π y : M₂, TangentSpace I₂ y)
    (p : M₁ × M₂) :
    let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
    let Y := prodVectorField Y₁ (0 : Π y : M₂, TangentSpace I₂ y)
    let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
    inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Y p))
        (norAlmostComplex (I₁.prod I₂) I' φ J p (Z p)) =
      inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p ((D₁ p).starProjection (Y p))) +
        inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p ((D₂ p).starProjection (Y p))) := by
  dsimp only
  let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
  let Y := prodVectorField Y₁ (0 : Π y : M₂, TangentSpace I₂ y)
  let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
  have hY_mem : Y p ∈ D p := by
    rw [hwq.D_eq_horiz]
    exact prodVectorField_zero_right_mem_horizSubmodule Y₁ p
  have hQY0 : (D₁ p).starProjection (Y p) = 0 :=
    hwq.quasiBiSlant.decomp.starProjection_D₁_of_mem_D hY_mem
  have hRY0 : (D₂ p).starProjection (Y p) = 0 :=
    hwq.quasiBiSlant.decomp.starProjection_D₂_of_mem_D hY_mem
  have hJ := hwq.kahler.isRiemannianHermitian
  have hφ2 : IsIsometricImmersion (I₁.prod I₂) I' 2 φ := hwq.isometric.of_le (by simp)
  let Y₁' : Π x : M₁, TangentSpace I₁ x := FiberBundle.extend E₁ (Y₁ p.1)
  let Z₂' : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ (Z₂ p.2)
  let Y' := prodVectorField Y₁' (0 : Π y : M₂, TangentSpace I₂ y)
  let Z' := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂'
  have hY₁'_cmd : CMDiffAt (1 : ℕ∞ω) (T% Y₁') p.1 := FiberBundle.contMDiffAt_extend I₁ E₁ _
  have hZ₂'_cmd : CMDiffAt (1 : ℕ∞ω) (T% Z₂') p.2 := FiberBundle.contMDiffAt_extend I₂ E₂ _
  have hY₁'_md : MDiffAt (T% Y₁') p.1 := hY₁'_cmd.mdifferentiableAt one_ne_zero
  have hZ₂'_md : MDiffAt (T% Z₂') p.2 := hZ₂'_cmd.mdifferentiableAt one_ne_zero
  have h0₁_cmd : CMDiffAt (1 : ℕ∞ω) (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₁)).contMDiffAt
  have h0₂_cmd : CMDiffAt (1 : ℕ∞ω) (T% (0 : Π y : M₂, TangentSpace I₂ y)) p.2 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₂)).contMDiffAt
  have hY'_cmd : CMDiffAt (1 : ℕ∞ω) (T% Y') p := contMDiffAt_prodVectorField hY₁'_cmd h0₂_cmd
  have hZ'_cmd : CMDiffAt (1 : ℕ∞ω) (T% Z') p := contMDiffAt_prodVectorField h0₁_cmd hZ₂'_cmd
  have hY'_md : MDiffAt (T% Y') p := hY'_cmd.mdifferentiableAt one_ne_zero
  have hZ'_md : MDiffAt (T% Z') p := hZ'_cmd.mdifferentiableAt one_ne_zero
  have hYp : Y' p = Y p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (FiberBundle.extend_apply_self E₁ _) rfl
  have hZp : Z' p = Z p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext rfl (FiberBundle.extend_apply_self E₂ _)
  let dφY' : Π q : M₁ × M₂, TangentSpace I' (φ q) :=
    fun q ↦ mfderiv (I₁.prod I₂) I' φ q (Y' q)
  have hdφY' := mdifferentiableAt_mfderiv_apply (φ := φ) hY'_md
  let φY' : Π q : M₁ × M₂, TangentSpace (I₁.prod I₂) q :=
    fun q ↦ tanAlmostComplex (I₁.prod I₂) I' φ J q (Y' q)
  have hφY'_cmd : CMDiffAt ((1 : ℕ∞) : ℕ∞ω) (T% φY') p :=
    contMDiffAt_tanAlmostComplex_apply J (n := 1) hY'_cmd
  have hφY'_md : MDiffAt (T% φY') p := hφY'_cmd.mdifferentiableAt one_ne_zero
  have hφZ_vert : tanAlmostComplex (I₁.prod I₂) I' φ J p (Z' p) ∈ vertSubmodule I₁ I₂ p :=
    hwq.tanAlmostComplex_vert_mem (prodVectorField_zero_left_mem_vertSubmodule Z₂' p)
  have hJY'_eq : (fun q : M₁ × M₂ ↦ J (φ q) (dφY' q)) =
      fun q ↦ mfderiv (I₁.prod I₂) I' φ q (φY' q) := by
    ext q
    have hYq : Y' q ∈ D q := by
      rw [hwq.D_eq_horiz]
      exact prodVectorField_zero_right_mem_horizSubmodule Y₁' q
    have hnor0 := (hwq.quasiBiSlant.tan_mem_D_and_nor_eq_zero hwq.isometric hYq).2
    have hdec := (mfderiv_tanAlmostComplex_add_norAlmostComplex hwq.isometric J q (Y' q)).symm
    rw [hnor0, add_zero] at hdec
    exact hdec
  have hinner_zero : (fun q : M₁ × M₂ ↦ inner ℝ (φY' q) (Z' q)) = 0 := by
    ext q
    exact hwq.inner_horiz_vert
      (hwq.tanAlmostComplex_horiz_mem (prodVectorField_zero_right_mem_horizSubmodule Y₁' q))
      (prodVectorField_zero_left_mem_vertSubmodule Z₂' q)
  have hderiv0 : mvfderiv (I₁.prod I₂) (fun q ↦ inner ℝ (φY' q) (Z' q)) p (X p) = 0 := by
    rw [hinner_zero]
    change mvfderiv (I₁.prod I₂) (fun _ : M₁ × M₂ ↦ (0 : ℝ)) p (X p) = 0
    rw [mvfderiv_const, zero_apply]
  have hmetric := (isMetricCompatible_leviCivitaConnection (I₁.prod I₂)).mvfderiv_inner_eq
    X hφY'_md hZ'_md
  change mvfderiv (I₁.prod I₂) (fun q ↦ inner ℝ (φY' q) (Z' q)) p (X p) =
      inner ℝ (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) φY' p (X p)) (Z' p) +
        inner ℝ (φY' p) (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Z' p (X p)) at hmetric
  have hZ'_cov : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Z' p (X p) =
      mvfderiv I₁ (Real.log ∘ f) p.1 (X₁ p.1) • Z' p :=
    leviCivita_prodVectorField_horiz_vert hwq.warped hwq.contMDiff_f hwq.f_pos p hZ₂'_md
  have hφY'_Z'0 : inner ℝ (φY' p) (Z' p) = 0 := congrFun hinner_zero p
  have h1 : inner ℝ (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) φY' p (X p)) (Z' p) = 0 := by
    rw [hderiv0, hZ'_cov, real_inner_smul_right, hφY'_Z'0, mul_zero, add_zero] at hmetric
    exact hmetric.symm
  have h2 : inner ℝ (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Y' p (X p))
      (tanAlmostComplex (I₁.prod I₂) I' φ J p (Z' p)) = 0 :=
    hwq.inner_horiz_vert
      (leviCivita_prodVectorField_horiz_horiz_mem hwq.warped hwq.contMDiff_f p hY₁'_md)
      hφZ_vert
  have hLHS : inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Y p))
      (norAlmostComplex (I₁.prod I₂) I' φ J p (Z p)) = 0 := by
    rw [← hYp, ← hZp, ← inner_pullbackCovDeriv_mfderiv_normal_eq_sff hφ2 hY'_md (X p)
      (norAlmostComplex_mem_orthogonal φ J p (Z' p))]
    have hJZ := mfderiv_tanAlmostComplex_add_norAlmostComplex hwq.isometric J p (Z' p)
    have hωZ : norAlmostComplex (I₁.prod I₂) I' φ J p (Z' p) =
        J (φ p) (mfderiv (I₁.prod I₂) I' φ p (Z' p)) -
          mfderiv (I₁.prod I₂) I' φ p (tanAlmostComplex (I₁.prod I₂) I' φ J p (Z' p)) :=
      eq_sub_of_add_eq' hJZ
    rw [hωZ, inner_sub_right, hJ.inner_apply_right,
      ← pullbackCovDeriv_apply_J hwq.kahler hdφY' (X p),
      hJY'_eq, inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita hφ2 hφY'_md (X p) (Z' p),
      inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita hφ2 hY'_md (X p)
        (tanAlmostComplex (I₁.prod I₂) I' φ J p (Z' p)),
      h1, h2, neg_zero, sub_self]
  rw [hLHS, hQY0, hRY0, map_zero, inner_zero_right, add_zero]

/-- **Lemma 5.1 (literal statement quantifier)**: for `X, Z ∈ Γ(M₁)` and `Y ∈ Γ(M₂)`,
`g(σ(X, Y), ω Z) = g(σ(X, Z), ω QY) + g(σ(X, Z), ω RY)`. -/
theorem inner_secondFundamentalForm_horiz_norAlmostComplex_vert_stmt
    (X₁ Z₁ : Π x : M₁, TangentSpace I₁ x) (Y₂ : Π y : M₂, TangentSpace I₂ y)
    (p : M₁ × M₂) :
    let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
    let Z := prodVectorField Z₁ (0 : Π y : M₂, TangentSpace I₂ y)
    let Y := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Y₂
    inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Y p))
        (norAlmostComplex (I₁.prod I₂) I' φ J p (Z p)) =
      inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p ((D₁ p).starProjection (Y p))) +
        inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p ((D₂ p).starProjection (Y p))) := by
  dsimp only
  let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
  let Z := prodVectorField Z₁ (0 : Π y : M₂, TangentSpace I₂ y)
  let Y := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Y₂
  have hZ_mem : Z p ∈ D p := by
    rw [hwq.D_eq_horiz]
    exact prodVectorField_zero_right_mem_horizSubmodule Z₁ p
  have hωZ0 : norAlmostComplex (I₁.prod I₂) I' φ J p (Z p) = 0 :=
    (hwq.quasiBiSlant.tan_mem_D_and_nor_eq_zero hwq.isometric hZ_mem).2
  have hY_mem : Y p ∈ D₁ p ⊔ D₂ p := by
    rw [hwq.D₁_sup_D₂_eq_vert]
    exact prodVectorField_zero_left_mem_vertSubmodule Y₂ p
  have hQY_plus_RY : (D₁ p).starProjection (Y p) + (D₂ p).starProjection (Y p) = Y p := by
    have hdec :=
      hwq.quasiBiSlant.decomp.starProjection_add_starProjection_add_starProjection p (Y p)
    have hP0 : (D p).starProjection (Y p) = 0 :=
      hwq.quasiBiSlant.decomp.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right hY_mem
    rw [hP0, zero_add] at hdec
    exact hdec
  have hRHS_eq :
      inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p ((D₁ p).starProjection (Y p))) +
        inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p ((D₂ p).starProjection (Y p))) =
      inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
        (norAlmostComplex (I₁.prod I₂) I' φ J p (Y p)) := by
    rw [← inner_add_right, ← map_add, hQY_plus_RY]
  rw [hωZ0, inner_zero_right, hRHS_eq]
  have h51 := hwq.inner_secondFundamentalForm_horiz_norAlmostComplex_vert X₁ Z₁ Y₂ p
  dsimp only at h51
  have hQZ0 : (D₁ p).starProjection (Z p) = 0 :=
    hwq.quasiBiSlant.decomp.starProjection_D₁_of_mem_D hZ_mem
  have hRZ0 : (D₂ p).starProjection (Z p) = 0 :=
    hwq.quasiBiSlant.decomp.starProjection_D₂_of_mem_D hZ_mem
  rw [hQZ0, hRZ0, map_zero, inner_zero_right, add_zero] at h51
  exact h51.symm

omit [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
/-- **Step A (closedness of the Kähler form along `(TM₁, TM₂, TM₂)`)**:
for differentiable horizontal `X₁` and vertical `Z₂, W₂`,
`X(⟪φ Z, W⟫) = 0`, equivalently `d(f² g₂(φ₂ Z₂, W₂))(X₁) = 0`. -/
theorem mvfderiv_inner_tan_vert_horiz (p : M₁ × M₂)
    {X₁ : Π x : M₁, TangentSpace I₁ x} (hX₁ : MDiffAt (T% X₁) p.1)
    {Z₂ : Π y : M₂, TangentSpace I₂ y} (hZ₂ : MDiffAt (T% Z₂) p.2)
    {W₂ : Π y : M₂, TangentSpace I₂ y} (hW₂ : MDiffAt (T% W₂) p.2) :
    let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
    let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
    let W := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂
    mvfderiv (I₁.prod I₂)
      (fun q ↦ inner ℝ (tanAlmostComplex (I₁.prod I₂) I' φ J q (Z q)) (W q)) p (X p) = 0 := by
  have hJ := hwq.kahler.isRiemannianHermitian
  have hφ2 : IsIsometricImmersion (I₁.prod I₂) I' 2 φ := hwq.isometric.of_le (by simp)
  have hφC2 : ContMDiffAt (I₁.prod I₂) I' 2 φ p :=
    (hwq.isometric.contMDiff.of_le (by simp)).contMDiffAt
  have h0₁_md : MDiffAt (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₁)).mdifferentiableAt
      (by simp)
  have h0₂_md : MDiffAt (T% (0 : Π y : M₂, TangentSpace I₂ y)) p.2 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₂)).mdifferentiableAt
      (by simp)
  let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
  let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
  let W := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂
  have hX_md : MDiffAt (T% X) p := mdifferentiableAt_prodVectorField hX₁ h0₂_md
  have hZ_md : MDiffAt (T% Z) p := mdifferentiableAt_prodVectorField h0₁_md hZ₂
  have hW_md : MDiffAt (T% W) p := mdifferentiableAt_prodVectorField h0₁_md hW₂
  let dφX : Π q : M₁ × M₂, TangentSpace I' (φ q) := fun q ↦ mfderiv (I₁.prod I₂) I' φ q (X q)
  let dφZ : Π q : M₁ × M₂, TangentSpace I' (φ q) := fun q ↦ mfderiv (I₁.prod I₂) I' φ q (Z q)
  let dφW : Π q : M₁ × M₂, TangentSpace I' (φ q) := fun q ↦ mfderiv (I₁.prod I₂) I' φ q (W q)
  have hdφX := mdifferentiableAt_mfderiv_apply (φ := φ) hX_md
  have hdφZ := mdifferentiableAt_mfderiv_apply (φ := φ) hZ_md
  have hdφW := mdifferentiableAt_mfderiv_apply (φ := φ) hW_md
  have hJ_pb {V : Π q : M₁ × M₂, TangentSpace I' (φ q)}
      (hV : MDifferentiableAt (I₁.prod I₂) ((I₁.prod I₂).prod 𝓘(ℝ, F))
        (fun q ↦ TotalSpace.mk' F (E := (φ : M₁ × M₂ → N) *ᵖ (TangentSpace I' : N → Type _))
          q (V q)) p) :
      MDifferentiableAt (I₁.prod I₂) ((I₁.prod I₂).prod 𝓘(ℝ, F))
        (fun q ↦ TotalSpace.mk' F (E := (φ : M₁ × M₂ → N) *ᵖ (TangentSpace I' : N → Type _))
          q (J (φ q) (V q))) p := by
    have hV_tot : MDifferentiableAt (I₁.prod I₂) (I'.prod 𝓘(ℝ, F))
        (fun q ↦ TotalSpace.mk' F (φ q) (V q)) p := by
      have hsec := (mdifferentiableAt_section (IB := I₁.prod I₂) (F := F)
        (E := (φ : M₁ × M₂ → N) *ᵖ (TangentSpace I' : N → Type _)) (s := V)).mp hV
      exact (mdifferentiableAt_totalSpace I' _).mpr
        ⟨(φ.contMDiff p).mdifferentiableAt (by simp), hsec⟩
    have hJm : MDifferentiableAt (I₁.prod I₂) (I'.prod 𝓘(ℝ, F →L[ℝ] F))
        (fun q ↦ TotalSpace.mk' (F →L[ℝ] F)
          (E := fun z : N ↦ TangentSpace I' z →L[ℝ] TangentSpace I' z)
          (φ q) (J.toEndomorphism (φ q))) p :=
      ((J.toEndomorphism.contMDiff.comp φ.contMDiff) p).mdifferentiableAt (by simp)
    have hJ_tot := hJm.clm_bundle_apply hV_tot
    rw [mdifferentiableAt_section (IB := I₁.prod I₂) (F := F)
      (E := (φ : M₁ × M₂ → N) *ᵖ (TangentSpace I' : N → Type _))
      (s := fun q ↦ J (φ q) (V q))]
    exact ((mdifferentiableAt_totalSpace I' _).mp hJ_tot).2
  have hXZ : (fun q ↦ inner ℝ (J (φ q) (dφX q)) (dφZ q)) = 0 := by
    ext q
    rw [← inner_tanAlmostComplex_eq_inner_J]
    exact hwq.inner_horiz_vert
      (hwq.tanAlmostComplex_horiz_mem (prodVectorField_zero_right_mem_horizSubmodule X₁ q))
      (prodVectorField_zero_left_mem_vertSubmodule Z₂ q)
  have hXW : (fun q ↦ inner ℝ (J (φ q) (dφX q)) (dφW q)) = 0 := by
    ext q
    rw [← inner_tanAlmostComplex_eq_inner_J]
    exact hwq.inner_horiz_vert
      (hwq.tanAlmostComplex_horiz_mem (prodVectorField_zero_right_mem_horizSubmodule X₁ q))
      (prodVectorField_zero_left_mem_vertSubmodule W₂ q)
  have hd_ZW : mvfderiv (I₁.prod I₂)
      (fun q ↦ inner ℝ (tanAlmostComplex (I₁.prod I₂) I' φ J q (Z q)) (W q)) p (X p) =
      inner ℝ (pullbackCovDeriv (I₁.prod I₂) I' φ (fun q ↦ J (φ q) (dφZ q)) p (X p)) (dφW p) +
        inner ℝ (J (φ p) (dφZ p)) (pullbackCovDeriv (I₁.prod I₂) I' φ dφW p (X p)) := by
    have heq : (fun q ↦ inner ℝ (tanAlmostComplex (I₁.prod I₂) I' φ J q (Z q)) (W q)) =
        fun q ↦ inner ℝ (J (φ q) (dφZ q)) (dφW q) :=
      funext fun q ↦ inner_tanAlmostComplex_eq_inner_J φ J q (Z q) (W q)
    rw [heq]
    exact mvfderiv_inner_pullback_eq (hJ_pb hdφZ) hdφW (X p)
  have hd_XW : (0 : ℝ) =
      inner ℝ (pullbackCovDeriv (I₁.prod I₂) I' φ (fun q ↦ J (φ q) (dφX q)) p (Z p)) (dφW p) +
        inner ℝ (J (φ p) (dφX p)) (pullbackCovDeriv (I₁.prod I₂) I' φ dφW p (Z p)) := by
    have h0 : mvfderiv (I₁.prod I₂) (fun q ↦ inner ℝ (J (φ q) (dφX q)) (dφW q)) p (Z p) = 0 := by
      rw [hXW]
      change mvfderiv (I₁.prod I₂) (fun _ : M₁ × M₂ ↦ (0 : ℝ)) p (Z p) = 0
      rw [mvfderiv_const, zero_apply]
    rw [← h0]
    exact mvfderiv_inner_pullback_eq (hJ_pb hdφX) hdφW (Z p)
  have hd_XZ : (0 : ℝ) =
      inner ℝ (pullbackCovDeriv (I₁.prod I₂) I' φ (fun q ↦ J (φ q) (dφX q)) p (W p)) (dφZ p) +
        inner ℝ (J (φ p) (dφX p)) (pullbackCovDeriv (I₁.prod I₂) I' φ dφZ p (W p)) := by
    have h0 : mvfderiv (I₁.prod I₂) (fun q ↦ inner ℝ (J (φ q) (dφX q)) (dφZ q)) p (W p) = 0 := by
      rw [hXZ]
      change mvfderiv (I₁.prod I₂) (fun _ : M₁ × M₂ ↦ (0 : ℝ)) p (W p) = 0
      rw [mvfderiv_const, zero_apply]
    rw [← h0]
    exact mvfderiv_inner_pullback_eq (hJ_pb hdφX) hdφZ (W p)
  rw [pullbackCovDeriv_apply_J hwq.kahler hdφZ (X p)] at hd_ZW
  rw [pullbackCovDeriv_apply_J hwq.kahler hdφX (Z p)] at hd_XW
  rw [pullbackCovDeriv_apply_J hwq.kahler hdφX (W p)] at hd_XZ
  have hrot : ∀ U : Π q : M₁ × M₂, TangentSpace (I₁.prod I₂) q,
      MDiffAt (T% U) p → ∀ v w : TangentSpace (I₁.prod I₂) p,
      inner ℝ (J (φ p) (pullbackCovDeriv (I₁.prod I₂) I' φ
        (fun q ↦ mfderiv (I₁.prod I₂) I' φ q (U q)) p v))
        (mfderiv (I₁.prod I₂) I' φ p w) =
      inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
        U p v))) (mfderiv (I₁.prod I₂) I' φ p w) +
      inner ℝ (J (φ p) (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p v (U p)))
        (mfderiv (I₁.prod I₂) I' φ p w) := by
    intro U hU v w
    rw [pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm hφ2 hU v]
    change inner ℝ ((J.toEndomorphism (φ p)) (_ + _)) _ = _
    rw [map_add, inner_add_left]
  have hrotR : ∀ U : Π q : M₁ × M₂, TangentSpace (I₁.prod I₂) q,
      MDiffAt (T% U) p → ∀ u v : TangentSpace (I₁.prod I₂) p,
      inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p u))
        (pullbackCovDeriv (I₁.prod I₂) I' φ (fun q ↦ mfderiv (I₁.prod I₂) I' φ q (U q)) p v) =
      inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p u))
        (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) U p v)) +
      inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p u))
        (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p v (U p)) := by
    intro U hU u v
    rw [pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm hφ2 hU v,
      inner_add_right]
  rw [hrot Z hZ_md (X p) (W p), hrotR W hW_md (Z p) (X p)] at hd_ZW
  rw [hrot X hX_md (Z p) (W p), hrotR W hW_md (X p) (Z p)] at hd_XW
  rw [hrot X hX_md (W p) (Z p), hrotR Z hZ_md (X p) (W p)] at hd_XZ
  have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by simp)
  have hbrXZ : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Z p (X p) -
      leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X p (Z p) = 0 := by
    rw [((CovariantDerivative.torsion_eq_zero_iff
        (cov := leviCivitaConnection (I₁.prod I₂) (M₁ × M₂))).mp
        (isLeviCivitaConnection_leviCivitaConnection (I₁.prod I₂) (M := M₁ × M₂)).torsion)
      hX_md hZ_md]
    exact mlieBracket_prodVectorField_horizontal_vertical hX₁ hZ₂
  have hbrXW : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W p (X p) -
      leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X p (W p) = 0 := by
    rw [((CovariantDerivative.torsion_eq_zero_iff
        (cov := leviCivitaConnection (I₁.prod I₂) (M₁ × M₂))).mp
        (isLeviCivitaConnection_leviCivitaConnection (I₁.prod I₂) (M := M₁ × M₂)).torsion)
      hX_md hW_md]
    exact mlieBracket_prodVectorField_horizontal_vertical hX₁ hW₂
  have hbrWZ : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Z p (W p) -
      leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W p (Z p) =
      mlieBracket (I₁.prod I₂) W Z p :=
    ((CovariantDerivative.torsion_eq_zero_iff
      (cov := leviCivitaConnection (I₁.prod I₂) (M₁ × M₂))).mp
      (isLeviCivitaConnection_leviCivitaConnection (I₁.prod I₂) (M := M₁ × M₂)).torsion)
      hW_md hZ_md
  have hZX : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Z p (X p) =
      leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X p (Z p) := sub_eq_zero.mp hbrXZ
  have hWX : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W p (X p) =
      leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X p (W p) := sub_eq_zero.mp hbrXW
  have hWZ : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Z p (W p) =
      leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W p (Z p) + mlieBracket (I₁.prod I₂) W Z p :=
    eq_add_of_sub_eq' hbrWZ
  have hbr_vert : mlieBracket (I₁.prod I₂) W Z p ∈ vertSubmodule I₁ I₂ p := by
    rw [mlieBracket_prodVectorField h0₁_md h0₁_md hW₂ hZ₂, mlieBracket_self]
    exact prodVectorField_zero_left_mem_vertSubmodule _ p
  have hbr_orth : inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (X p)))
      (mfderiv (I₁.prod I₂) I' φ p (mlieBracket (I₁.prod I₂) W Z p)) = 0 := by
    rw [← inner_tanAlmostComplex_eq_inner_J]
    exact hwq.inner_horiz_vert
      (hwq.tanAlmostComplex_horiz_mem (prodVectorField_zero_right_mem_horizSubmodule X₁ p))
      hbr_vert
  have hsff1 : manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p) =
      manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (Z p) (X p) :=
    manifoldSecondFundamentalForm_symm hφC2 _ _
  have hsff2 : manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (W p) =
      manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (W p) (X p) :=
    manifoldSecondFundamentalForm_symm hφC2 _ _
  have hsff3 : manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (Z p) (W p) =
      manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (W p) (Z p) :=
    manifoldSecondFundamentalForm_symm hφC2 _ _
  have hskew : ∀ u v : TangentSpace I' (φ p),
      inner ℝ (J (φ p) u) v = -inner ℝ (J (φ p) v) u := fun u v ↦ by
    rw [hJ.inner_apply_left, real_inner_comm]
  have hJZX := hskew (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
    Z p (X p))) (mfderiv (I₁.prod I₂) I' φ p (W p))
  have hJWX := hskew (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
    W p (X p))) (mfderiv (I₁.prod I₂) I' φ p (Z p))
  have hJZW := hskew (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
    W p (Z p))) (mfderiv (I₁.prod I₂) I' φ p (X p))
  have hSZX := hskew (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
    (mfderiv (I₁.prod I₂) I' φ p (W p))
  have hSWX := hskew (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (W p))
    (mfderiv (I₁.prod I₂) I' φ p (Z p))
  have hSZW := hskew (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (W p) (Z p))
    (mfderiv (I₁.prod I₂) I' φ p (X p))
  have hJXW_sym : inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (X p)))
      (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (W p) (Z p)) =
      inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (X p)))
        (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (Z p) (W p)) := by
    rw [hsff3]
  have hS1 : inner ℝ (J (φ p) (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (Z p) (X p)))
      (mfderiv (I₁.prod I₂) I' φ p (W p)) =
      -inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (W p)))
        (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p)) := by
    rw [← hsff1, hSZX]
  have hS2 : inner ℝ (J (φ p) (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (W p) (X p)))
      (mfderiv (I₁.prod I₂) I' φ p (Z p)) =
      -inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (Z p)))
        (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (W p)) := by
    rw [← hsff2, hSWX]
  have hL1 : inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p
      (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X p (Z p))))
        (mfderiv (I₁.prod I₂) I' φ p (W p)) =
      -inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (W p)))
        (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Z p (X p))) := by
    rw [← hZX, hJZX]
  have hL2 : inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p
      (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X p (W p))))
        (mfderiv (I₁.prod I₂) I' φ p (Z p)) =
      -inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (Z p)))
        (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W p (X p))) := by
    rw [← hWX, hJWX]
  have hL3 : inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (X p)))
      (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W p (Z p))) =
      -inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p
          (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W p (Z p))))
        (mfderiv (I₁.prod I₂) I' φ p (X p)) := by
    rw [hJZW, neg_neg]
  rw [hZX, hSZX] at hd_ZW
  rw [hL1, hS1] at hd_XW
  rw [hWZ, map_add, inner_add_right, hbr_orth, add_zero] at hd_XZ
  rw [hL2, hS2, hL3, hJXW_sym] at hd_XZ
  rw [hZX] at hd_XW
  have hWZ3 : inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p
      (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X p (Z p))))
        (mfderiv (I₁.prod I₂) I' φ p (W p)) =
      -inner ℝ (J (φ p) (mfderiv (I₁.prod I₂) I' φ p (W p)))
        (mfderiv (I₁.prod I₂) I' φ p (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X p (Z p))) := by
    rw [hZX] at hL1; exact hL1
  linarith [hd_ZW, hd_XW, hd_XZ, hWZ3, hL3]

end IsWarpedProductQuasiBiSlant

end WarpedProductSubmanifolds

end Papers.arxiv_2309_07603

end
