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

public import Papers.arxiv_2309_07603.WarpedProductBase

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Warped Product Quasi Bi-Slant Submanifolds: Lemma 5.2 and Theorem 6.1

Continuation of Sections 5 and 6 of *Warped product Quasi Bi-slant Submanifolds of Kaehler
Manifolds* (`arXiv:2309.07603`, staged 2023-09-14) building on
`Papers.arxiv_2309_07603.WarpedProductBase`:

1. **Lemma 5.2** (`inner_secondFundamentalForm_norAlmostComplex_symm`):
   `g(\sigma(X, Z), \omega W) = g(\sigma(X, W), \omega QZ) + g(\sigma(X, W), \omega RZ)` for
   `X \in \Gamma(M₁)` and `Z, W \in \Gamma(M₂)`, derived via the slice operator `A_x` on `T_y M₂`.
2. **Theorem 6.1 (Main Result)** (`warpedProduct_quasiBiSlant_dichotomy` and
   `warpedProduct_quasiBiSlant_const_or_antiInvariant`): every warped product quasi bi-slant
   submanifold `M = M₁ ×_f M₂` of a Kähler manifold satisfies
   `(\cos^2 \theta_2)(X \ln f) g(Z, W) = 0`; consequently, whenever `D₂` has a nonzero fiber and
   `M₁` is connected, either `f` is constant (`M` is a Riemannian product) or `\theta_2 = \pi/2`
   (`D₂` is anti-invariant and `M` is a warped product quasi hemi-slant submanifold).

## Main declarations

* `IsWarpedProductQuasiBiSlant.inner_secondFundamentalForm_norAlmostComplex_symm`: Lemma 5.2.
* `IsWarpedProductQuasiBiSlant.warpedProduct_quasiBiSlant_dichotomy`,
  `IsWarpedProductQuasiBiSlant.warpedProduct_quasiBiSlant_const_or_antiInvariant`: Theorem 6.1.

## Source correspondence

* `quasi_bislant.tex`, Section 5 (Lemma 5.2) and Section 6
  (Theorem 6.1, `\label{6.1}`–`\label{6.4}`).

## Formalization Notes

None for the theorem statements of Sections 5 and 6 (Theorem 6.1 makes explicit the standard
standing assumptions that `M₁` is connected and `D₂` is non-trivial; all results are proved
unconditionally without extra endomorphism-splitting assumptions).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
open PaperLib.Geometry.Riemannian TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2309_07603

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ F (fun y : N ↦ TangentSpace I' y)]

namespace IsWarpedProductQuasiBiSlant

variable {f : M₁ → ℝ} {φ : C^∞⟮I₁.prod I₂, M₁ × M₂; I', N⟯}
  {J : TauCeti.SmoothAlmostComplexStructure I' N}
  {D D₁ D₂ : ∀ p : M₁ × M₂, Submodule ℝ (TangentSpace (I₁.prod I₂) p)}
  {θ₁ θ₂ : ℝ}
  (hwq : IsWarpedProductQuasiBiSlant I₁ I₂ I' f φ J D D₁ D₂ θ₁ θ₂)
include hwq

section VertSlice
variable (I₁ I₂ I' φ J) in
/-- Pointwise vertical slice endomorphism `A_x : T_y M_2 \to T_y M_2` induced by `\phi_{(x, y)}`. -/
private def vertSliceOp (y : M₂) (x : M₁) : TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y :=
  let p : M₁ × M₂ := (x, y)
  (ContinuousLinearMap.snd ℝ (TangentSpace I₁ x) (TangentSpace I₂ y)).comp
    ((tangentSpaceProdEquiv p).toContinuousLinearMap.comp
      ((tanAlmostComplex (I₁.prod I₂) I' φ J p).comp
        ((tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (TangentSpace I₁ x) (TangentSpace I₂ y)))))
end VertSlice

omit [I₁.Boundaryless] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [I₂.Boundaryless] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
    (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)] in
private lemma prodVectorField_vertSliceOp_eq (x : M₁) (y : M₂) (v₂ : TangentSpace I₂ y) :
    (tangentSpaceProdEquiv (x, y)).symm (0, vertSliceOp I₁ I₂ I' φ J y x v₂) =
      tanAlmostComplex (I₁.prod I₂) I' φ J (x, y)
        ((tangentSpaceProdEquiv (x, y)).symm (0, v₂)) := by
  have hv_vert : (tangentSpaceProdEquiv (x, y)).symm (0, v₂) ∈ vertSubmodule I₁ I₂ (x, y) := by
    rw [mem_vertSubmodule, ContinuousLinearEquiv.apply_symm_apply]
  have hmem := hwq.tanAlmostComplex_vert_mem hv_vert
  rw [mem_vertSubmodule] at hmem
  apply (tangentSpaceProdEquiv (x, y)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext hmem.symm ?_
  rfl

omit [I₁.Boundaryless] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [I₂.Boundaryless] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
    (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)] in
private lemma tanAlmostComplex_prod_zero_fst {p : M₁ × M₂}
    (Z₂ : Π y : M₂, TangentSpace I₂ y) :
    (tangentSpaceProdEquiv p (tanAlmostComplex (I₁.prod I₂) I' φ J p
      (prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂ p))).1 = 0 :=
  mem_vertSubmodule.mp
    (hwq.tanAlmostComplex_vert_mem (prodVectorField_zero_left_mem_vertSubmodule Z₂ p))

omit [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
private lemma mvfderiv_vertSliceOp_inner_eq_zero (y₀ : M₂) (u₂ v₂ : TangentSpace I₂ y₀)
    (x : M₁) :
    mvfderiv I₁ (fun z : M₁ ↦ f z ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ z u₂) v₂) x =
      0 := by
  ext ξ
  simp only [zero_apply]
  let X₁ : Π z : M₁, TangentSpace I₁ z := FiberBundle.extend E₁ ξ
  let Z₂ : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ u₂
  let W₂ : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ v₂
  have hX₁ : MDiffAt (T% X₁) x := FiberBundle.mdifferentiableAt_extend I₁ E₁ ξ
  have hZ₂ : MDiffAt (T% Z₂) y₀ := FiberBundle.mdifferentiableAt_extend I₂ E₂ u₂
  have hW₂ : MDiffAt (T% W₂) y₀ := FiberBundle.mdifferentiableAt_extend I₂ E₂ v₂
  have hd_prod := hwq.mvfderiv_inner_tan_vert_horiz (x, y₀) hX₁ hZ₂ hW₂
  dsimp only at hd_prod
  let g : M₁ × M₂ → ℝ := fun q ↦
    inner ℝ (tanAlmostComplex (I₁.prod I₂) I' φ J q
      (prodVectorField (0 : Π z : M₁, TangentSpace I₁ z) Z₂ q))
      (prodVectorField (0 : Π z : M₁, TangentSpace I₁ z) W₂ q)
  have hslice_eq : (fun z : M₁ ↦ g (z, y₀)) =
      fun z : M₁ ↦ f z ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ z u₂) v₂ := by
    ext z
    dsimp only [g]
    rw [hwq.warped.inner_eq, tangentSpaceProdEquiv_prodVectorField,
      hwq.tanAlmostComplex_prod_zero_fst, inner_zero_left, zero_add]
    have hZ_eq : prodVectorField (0 : Π _ : M₁, TangentSpace I₁ _) Z₂ (z, y₀) =
        (tangentSpaceProdEquiv (z, y₀)).symm (0, u₂) := by
      apply (tangentSpaceProdEquiv (z, y₀)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
      exact Prod.ext rfl (FiberBundle.extend_apply_self E₂ u₂)
    have hW2_eq : W₂ y₀ = v₂ := FiberBundle.extend_apply_self E₂ v₂
    rw [hZ_eq, hW2_eq]
    rfl
  have hg_md : MDiffAt g (x, y₀) := by
    have h0₁ : CMDiffAt (1 : ℕ∞ω) (T% (0 : Π z : M₁, TangentSpace I₁ z)) x :=
      (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₁)).contMDiffAt
    have hZ'_cmd : CMDiffAt (1 : ℕ∞ω)
        (T% (prodVectorField (0 : Π z : M₁, TangentSpace I₁ z) Z₂)) (x, y₀) :=
      contMDiffAt_prodVectorField h0₁ (FiberBundle.contMDiffAt_extend I₂ E₂ u₂)
    have hW'_cmd : CMDiffAt (1 : ℕ∞ω)
        (T% (prodVectorField (0 : Π z : M₁, TangentSpace I₁ z) W₂)) (x, y₀) :=
      contMDiffAt_prodVectorField h0₁ (FiberBundle.contMDiffAt_extend I₂ E₂ v₂)
    have hφZ_cmd := contMDiffAt_tanAlmostComplex_apply (φ := φ) J (n := 1) hZ'_cmd
    exact (hφZ_cmd.mdifferentiableAt one_ne_zero).inner_bundle
      (hW'_cmd.mdifferentiableAt one_ne_zero)
  have hmk_md : MDiffAt (fun z : M₁ ↦ (z, y₀)) x :=
    mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c := y₀))
  have hcomp_eq : mvfderiv I₁ (fun z : M₁ ↦ g (z, y₀)) x ξ =
      mvfderiv (I₁.prod I₂) g (x, y₀)
        (prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y) (x, y₀)) := by
    rw [show (fun z : M₁ ↦ g (z, y₀)) = g ∘ (fun z : M₁ ↦ (z, y₀)) from rfl,
      mvfderiv_comp_apply x hg_md hmk_md ξ]
    congr 1
    rw [show (fun z : M₁ ↦ (z, y₀)) = fun z : M₁ ↦ (id z, (fun _ : M₁ ↦ y₀) z) from rfl,
      mfderiv_prodMk mdifferentiableAt_id (mdifferentiableAt_const (c := y₀)),
      mfderiv_id, mfderiv_const]
    apply (tangentSpaceProdEquiv (x, y₀)).injective
    rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (FiberBundle.extend_apply_self E₁ ξ).symm rfl
  rw [← hslice_eq, hcomp_eq]
  exact hd_prod

omit [I₁.Boundaryless] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [I₂.Boundaryless] [T2Space M₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle (I₁.prod I₂) ∞ (E₁ × E₂)
    (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)] in
private lemma vertSliceOp_zero_mul_inner (p : M₁ × M₂)
    (Z₂ W₂ : Π y : M₂, TangentSpace I₂ y)
    (hA0 : vertSliceOp I₁ I₂ I' φ J p.2 p.1 = 0)
    (a : ℝ) :
    let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
    let W := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂
    a * inner ℝ (Z p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (W p)) = 0 := by
  dsimp only
  have hWp : prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂ p =
      (tangentSpaceProdEquiv (p.1, p.2)).symm (0, W₂ p.2) := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField]
    exact (ContinuousLinearEquiv.apply_symm_apply _ _).symm
  have hφW : tanAlmostComplex (I₁.prod I₂) I' φ J p
      (prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂ p) = 0 := by
    rw [hWp, ← hwq.prodVectorField_vertSliceOp_eq p.1 p.2 (W₂ p.2), hA0, zero_apply,
      Prod.mk_zero_zero, map_zero]
  rw [hφW, inner_zero_right, mul_zero]

omit [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
/-- **Step C (rigidity of `X(ln f) * ⟪Z, φ W⟫ = 0`)**:
at any `p = (x₀, y₀)`, `X₁(ln f) * ⟪Z_p, φ_p(W_p)⟫ = 0`. -/
private lemma mvfderiv_log_mul_inner_tan_vert_eq_zero
    (X₁ : Π x : M₁, TangentSpace I₁ x) (Z₂ W₂ : Π y : M₂, TangentSpace I₂ y) (p : M₁ × M₂) :
    let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
    let W := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂
    mvfderiv I₁ (Real.log ∘ f) p.1 (X₁ p.1) *
      inner ℝ (Z p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (W p)) = 0 := by
  dsimp only
  let x₀ : M₁ := p.1
  let y₀ : M₂ := p.2
  have hJ := hwq.kahler.isRiemannianHermitian
  by_cases hA0 : vertSliceOp I₁ I₂ I' φ J y₀ x₀ = 0
  · exact hwq.vertSliceOp_zero_mul_inner p Z₂ W₂ hA0 _
  · have hA_ex : ∃ v₂ : TangentSpace I₂ y₀, vertSliceOp I₁ I₂ I' φ J y₀ x₀ v₂ ≠ 0 := by
      by_contra h
      push Not at h
      exact hA0 (ContinuousLinearMap.ext h)
    obtain ⟨v₂, hv₂⟩ := hA_ex
    let v : TangentSpace (I₁.prod I₂) (x₀, y₀) := (tangentSpaceProdEquiv (x₀, y₀)).symm (0, v₂)
    have hv_vert : v ∈ vertSubmodule I₁ I₂ (x₀, y₀) := by
      rw [mem_vertSubmodule, ContinuousLinearEquiv.apply_symm_apply]
    have hv_D₁₂ : v ∈ D₁ (x₀, y₀) ⊔ D₂ (x₀, y₀) := by
      rwa [hwq.D₁_sup_D₂_eq_vert]
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Submodule.mem_sup.mp hv_D₁₂
    have hφu_ne :
        tanAlmostComplex (I₁.prod I₂) I' φ J (x₀, y₀) u₁ ≠ 0 ∨
          tanAlmostComplex (I₁.prod I₂) I' φ J (x₀, y₀) u₂ ≠ 0 := by
      by_contra h
      push Not at h
      apply hv₂
      have hφv0 : tanAlmostComplex (I₁.prod I₂) I' φ J (x₀, y₀) v = 0 := by
        rw [← hu12, map_add, h.1, h.2, add_zero]
      have h1 :
          (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y₀)).symm
            (0, vertSliceOp I₁ I₂ I' φ J y₀ x₀ v₂) = 0 := by
        rw [hwq.prodVectorField_vertSliceOp_eq x₀ y₀ v₂]
        exact hφv0
      exact (Prod.ext_iff.mp ((tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y₀)).symm.injective
        (h1.trans (map_zero _).symm))).2
    have heig : ∃ e₀ : TangentSpace I₂ y₀, e₀ ≠ 0 ∧
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ (lam₀ = Real.cos θ₁ ^ 2 ∨ lam₀ = Real.cos θ₂ ^ 2) ∧
          vertSliceOp I₁ I₂ I' φ J y₀ x₀ (vertSliceOp I₁ I₂ I' φ J y₀ x₀ e₀) =
            -lam₀ • e₀ := by
      rcases hφu_ne with h1 | h2
      · have hsq := hwq.quasiBiSlant.tanAlmostComplex_sq_of_mem_D₁ hwq.isometric hJ hu₁
        have hcos0 : Real.cos θ₁ ^ 2 ≠ 0 := by
          intro h0
          rw [h0, neg_zero, zero_smul] at hsq
          have hnorm : inner ℝ (tanAlmostComplex (I₁.prod I₂) I' φ J (x₀, y₀) u₁)
              (tanAlmostComplex (I₁.prod I₂) I' φ J (x₀, y₀) u₁) = 0 := by
            rw [inner_tanAlmostComplex_left _ hJ, hsq, inner_zero_right, neg_zero]
          exact h1 (inner_self_eq_zero.mp hnorm)
        have hmem_vert : u₁ ∈ vertSubmodule I₁ I₂ (x₀, y₀) := by
          rw [← hwq.D₁_sup_D₂_eq_vert]
          exact Submodule.mem_sup_left hu₁
        let e₀ : TangentSpace I₂ y₀ := (tangentSpaceProdEquiv (x₀, y₀) u₁).2
        have hu₁_eq : (tangentSpaceProdEquiv (x₀, y₀)).symm (0, e₀) = u₁ := by
          apply (tangentSpaceProdEquiv (x₀, y₀)).injective
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact Prod.ext (mem_vertSubmodule.mp hmem_vert).symm rfl
        have he₀_ne : e₀ ≠ 0 := by
          intro h0
          apply h1
          have h0' : u₁ = 0 := by rw [← hu₁_eq, h0, Prod.mk_zero_zero, map_zero]
          rw [h0', map_zero]
        have hAA : (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y₀)).symm
            (0, vertSliceOp I₁ I₂ I' φ J y₀ x₀ (vertSliceOp I₁ I₂ I' φ J y₀ x₀ e₀)) =
            (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y₀)).symm
              (0, -(Real.cos θ₁ ^ 2) • e₀) := by
          rw [hwq.prodVectorField_vertSliceOp_eq x₀ y₀ _,
            hwq.prodVectorField_vertSliceOp_eq x₀ y₀ e₀, hu₁_eq, hsq, ← hu₁_eq, ← map_smul,
            Prod.smul_mk, smul_zero]
        have hAA' : vertSliceOp I₁ I₂ I' φ J y₀ x₀ (vertSliceOp I₁ I₂ I' φ J y₀ x₀ e₀) =
            -(Real.cos θ₁ ^ 2) • e₀ :=
          (Prod.ext_iff.mp ((tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y₀)).symm.injective
            hAA)).2
        refine ⟨e₀, he₀_ne, Real.cos θ₁ ^ 2, lt_of_le_of_ne (sq_nonneg _) hcos0.symm,
          Or.inl rfl, ?_⟩
        simpa [neg_smul] using hAA'
      · have hsq := hwq.quasiBiSlant.tanAlmostComplex_sq_of_mem_D₂ hwq.isometric hJ hu₂
        have hcos0 : Real.cos θ₂ ^ 2 ≠ 0 := by
          intro h0
          rw [h0, neg_zero, zero_smul] at hsq
          have hnorm : inner ℝ (tanAlmostComplex (I₁.prod I₂) I' φ J (x₀, y₀) u₂)
              (tanAlmostComplex (I₁.prod I₂) I' φ J (x₀, y₀) u₂) = 0 := by
            rw [inner_tanAlmostComplex_left _ hJ, hsq, inner_zero_right, neg_zero]
          exact h2 (inner_self_eq_zero.mp hnorm)
        have hmem_vert : u₂ ∈ vertSubmodule I₁ I₂ (x₀, y₀) := by
          rw [← hwq.D₁_sup_D₂_eq_vert]
          exact Submodule.mem_sup_right hu₂
        let e₀ : TangentSpace I₂ y₀ := (tangentSpaceProdEquiv (x₀, y₀) u₂).2
        have hu₂_eq : (tangentSpaceProdEquiv (x₀, y₀)).symm (0, e₀) = u₂ := by
          apply (tangentSpaceProdEquiv (x₀, y₀)).injective
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact Prod.ext (mem_vertSubmodule.mp hmem_vert).symm rfl
        have he₀_ne : e₀ ≠ 0 := by
          intro h0
          apply h2
          have h0' : u₂ = 0 := by rw [← hu₂_eq, h0, Prod.mk_zero_zero, map_zero]
          rw [h0', map_zero]
        have hAA : (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y₀)).symm
            (0, vertSliceOp I₁ I₂ I' φ J y₀ x₀ (vertSliceOp I₁ I₂ I' φ J y₀ x₀ e₀)) =
            (tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y₀)).symm
              (0, -(Real.cos θ₂ ^ 2) • e₀) := by
          rw [hwq.prodVectorField_vertSliceOp_eq x₀ y₀ _,
            hwq.prodVectorField_vertSliceOp_eq x₀ y₀ e₀, hu₂_eq, hsq, ← hu₂_eq, ← map_smul,
            Prod.smul_mk, smul_zero]
        have hAA' : vertSliceOp I₁ I₂ I' φ J y₀ x₀ (vertSliceOp I₁ I₂ I' φ J y₀ x₀ e₀) =
            -(Real.cos θ₂ ^ 2) • e₀ :=
          (Prod.ext_iff.mp ((tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₀, y₀)).symm.injective
            hAA)).2
        refine ⟨e₀, he₀_ne, Real.cos θ₂ ^ 2, lt_of_le_of_ne (sq_nonneg _) hcos0.symm,
          Or.inr rfl, ?_⟩
        simpa [neg_smul] using hAA'
    obtain ⟨e₀, he₀_ne, lam₀, hlam₀_pos, _, hAAe₀⟩ := heig
    let b := Module.finBasis ℝ (TangentSpace I₂ y₀)
    have hcoeff_ev : ∀ i j : Fin (Module.finrank ℝ (TangentSpace I₂ y₀)),
        ∀ᶠ x in 𝓝 x₀,
          f x ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ x (b i)) (b j) =
            f x₀ ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ x₀ (b i)) (b j) := by
      intro i j
      have hmd : MDiff (fun x : M₁ ↦
          f x ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ x (b i)) (b j)) := by
        intro x
        let Z₂' : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ (b i)
        let W₂' : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ (b j)
        have h0₁ : CMDiffAt (1 : ℕ∞ω) (T% (0 : Π z : M₁, TangentSpace I₁ z)) x :=
          (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₁)).contMDiffAt
        have hZ_cmd := contMDiffAt_prodVectorField (p := (x, y₀)) h0₁
          (FiberBundle.contMDiffAt_extend I₂ E₂ (b i))
        have hW_cmd := contMDiffAt_prodVectorField (p := (x, y₀)) h0₁
          (FiberBundle.contMDiffAt_extend I₂ E₂ (b j))
        have hφZ_cmd := contMDiffAt_tanAlmostComplex_apply (φ := φ) J (n := 1) hZ_cmd
        have hinner_md := (hφZ_cmd.mdifferentiableAt one_ne_zero).inner_bundle
          (hW_cmd.mdifferentiableAt one_ne_zero)
        have hmk_md : MDiffAt (fun z : M₁ ↦ (z, y₀)) x :=
          mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c := y₀))
        have hcomp := hinner_md.comp x hmk_md
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [hwq.warped.inner_eq, tangentSpaceProdEquiv_prodVectorField,
          hwq.tanAlmostComplex_prod_zero_fst, inner_zero_left, zero_add]
        have hZ_eq : prodVectorField (0 : Π _ : M₁, TangentSpace I₁ _) Z₂' (z, y₀) =
            (tangentSpaceProdEquiv (z, y₀)).symm (0, b i) := by
          apply (tangentSpaceProdEquiv (z, y₀)).injective
          rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
          exact Prod.ext rfl (FiberBundle.extend_apply_self E₂ (b i))
        have hW2_eq : W₂' y₀ = b j := FiberBundle.extend_apply_self E₂ (b j)
        rw [hZ_eq]
        change f z ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ z (b i)) (b j) =
          f z ^ 2 * inner ℝ _ (W₂' y₀)
        rw [hW2_eq]
        rfl
      have hzero : ∀ x : M₁,
          mfderiv I₁ 𝓘(ℝ)
            (fun z : M₁ ↦ f z ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ z (b i)) (b j)) x =
            0 :=
        fun x ↦ (TauCeti.mvfderiv_eq_zero_iff).mp
          (hwq.mvfderiv_vertSliceOp_inner_eq_zero y₀ (b i) (b j) x)
      exact (hmd.mdifferentiableOn).eventuallyEq_const_of_mfderiv_eq_zero isOpen_univ
        (fun y _ ↦ hzero y) (Set.mem_univ x₀)
    have hcoeff_all : ∀ᶠ x in 𝓝 x₀,
        ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace I₂ y₀)))),
        ∀ j ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace I₂ y₀)))),
          f x ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ x (b i)) (b j) =
            f x₀ ^ 2 * inner ℝ (vertSliceOp I₁ I₂ I' φ J y₀ x₀ (b i)) (b j) := by
      rw [Filter.eventually_all_finset]
      intro i _
      rw [Filter.eventually_all_finset]
      intro j _
      exact hcoeff_ev i j
    have hA_ev : ∀ᶠ x in 𝓝 x₀,
        (f x ^ 2) • vertSliceOp I₁ I₂ I' φ J y₀ x =
          (f x₀ ^ 2) • vertSliceOp I₁ I₂ I' φ J y₀ x₀ := by
      filter_upwards [hcoeff_all] with x hx
      refine ContinuousLinearMap.ext fun u ↦ ?_
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [← b.sum_repr u, ← b.sum_repr w]
      simp only [smul_apply, map_sum, map_smul, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji := hx j (Finset.mem_univ j) i (Finset.mem_univ i)
      linear_combination (b.repr w i * b.repr u j) * hji
    let N : Set M₁ :=
      {x : M₁ | (f x ^ 2) • vertSliceOp I₁ I₂ I' φ J y₀ x =
        (f x₀ ^ 2) • vertSliceOp I₁ I₂ I' φ J y₀ x₀}
    have hN_nhds : N ∈ 𝓝 x₀ := hA_ev
    let c := extChartAt I₁ x₀
    have hc_tgt : c.target ∈ 𝓝 (c x₀) := extChartAt_target_mem_nhds x₀
    have hN_pre : c.symm ⁻¹' N ∈ 𝓝 (c x₀) := by
      have hN' : N ∈ 𝓝 (c.symm (c x₀)) := by
        rwa [c.left_inv (mem_extChartAt_source x₀)]
      exact (continuousAt_extChartAt_symm x₀).preimage_mem_nhds hN'
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hc_tgt hN_pre)
    let B : Set E₁ := Metric.ball (c x₀) r
    let U : Set M₁ := c.symm '' B
    have hU_pre : IsPreconnected U :=
      (convex_ball (c x₀) r).isPreconnected.image c.symm
        ((continuousOn_extChartAt_symm x₀).mono fun z hz ↦ (hr_sub hz).1)
    have hU_sub_N : U ⊆ N := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hr_sub hz).2
    have hU_nhds : U ∈ 𝓝 x₀ := by
      have hc_pre : c ⁻¹' B ∈ 𝓝 x₀ :=
        (continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds (c x₀) hr_pos)
      filter_upwards [extChartAt_source_mem_nhds (I := I₁) x₀, hc_pre] with x hx_src hxB
      refine ⟨c x, hxB, c.left_inv hx_src⟩
    have hx₀_U : x₀ ∈ U := mem_of_mem_nhds hU_nhds
    let T : Set ℝ := {Real.cos θ₁ ^ 2, Real.cos θ₂ ^ 2}
    have hT_disc : IsDiscrete T := (Set.Finite.insert _ (Set.finite_singleton _)).isDiscrete
    have hT_ne : T.Nonempty := ⟨Real.cos θ₁ ^ 2, Set.mem_insert _ _⟩
    let g : M₁ → ℝ := fun x ↦ (f x₀ / f x) ^ 4 * lam₀
    have hMaps : Set.MapsTo g U T := by
      intro x hxU
      have hxN : x ∈ N := hU_sub_N hxU
      change (f x ^ 2) • vertSliceOp I₁ I₂ I' φ J y₀ x =
        (f x₀ ^ 2) • vertSliceOp I₁ I₂ I' φ J y₀ x₀ at hxN
      have hAx_sq :
          vertSliceOp I₁ I₂ I' φ J y₀ x (vertSliceOp I₁ I₂ I' φ J y₀ x e₀) = -(g x) • e₀ := by
        have hfx_ne : f x ≠ 0 := (hwq.f_pos x).ne'
        have h1 : vertSliceOp I₁ I₂ I' φ J y₀ x =
            ((f x₀ ^ 2 / f x ^ 2) : ℝ) • vertSliceOp I₁ I₂ I' φ J y₀ x₀ := by
          have := congrArg (fun L : TangentSpace I₂ y₀ →L[ℝ] TangentSpace I₂ y₀ ↦
            (f x ^ 2)⁻¹ • L) hxN
          simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hfx_ne), one_smul] at this
          rw [this]
          simp [div_eq_inv_mul]
        rw [h1, smul_apply, smul_apply, map_smul, hAAe₀, smul_smul, smul_smul, mul_neg]
        congr 1
        dsimp only [g]
        ring
      let w : TangentSpace (I₁.prod I₂) (x, y₀) := (tangentSpaceProdEquiv (x, y₀)).symm (0, e₀)
      have hw_vert : w ∈ vertSubmodule I₁ I₂ (x, y₀) := by
        rw [mem_vertSubmodule, ContinuousLinearEquiv.apply_symm_apply]
      have hw_D₁₂ : w ∈ D₁ (x, y₀) ⊔ D₂ (x, y₀) := by
        rwa [hwq.D₁_sup_D₂_eq_vert]
      let w₁ : TangentSpace (I₁.prod I₂) (x, y₀) := (D₁ (x, y₀)).starProjection w
      let w₂ : TangentSpace (I₁.prod I₂) (x, y₀) := (D₂ (x, y₀)).starProjection w
      have hw1_mem : w₁ ∈ D₁ (x, y₀) := Submodule.starProjection_apply_mem _ _
      have hw2_mem : w₂ ∈ D₂ (x, y₀) := Submodule.starProjection_apply_mem _ _
      have hP0 : (D (x, y₀)).starProjection w = 0 :=
        hwq.quasiBiSlant.decomp.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right hw_D₁₂
      have hw_sum : w₁ + w₂ = w := by
        have hdec := hwq.quasiBiSlant.decomp.starProjection_add_starProjection_add_starProjection
          (x, y₀) w
        rw [hP0, zero_add] at hdec
        exact hdec
      have hw_ne0 : w ≠ 0 := by
        intro h0
        apply he₀_ne
        have h1 := congrArg (fun q ↦ (tangentSpaceProdEquiv (x, y₀) q).2) h0
        simp only [w, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.snd_zero] at h1
        exact h1
      have hw_sq :
          tanAlmostComplex (I₁.prod I₂) I' φ J (x, y₀)
              (tanAlmostComplex (I₁.prod I₂) I' φ J (x, y₀) w) =
            -(g x) • w := by
        rw [← hwq.prodVectorField_vertSliceOp_eq x y₀ e₀,
          ← hwq.prodVectorField_vertSliceOp_eq x y₀ (vertSliceOp I₁ I₂ I' φ J y₀ x e₀),
          hAx_sq]
        apply (tangentSpaceProdEquiv (x, y₀)).injective
        rw [ContinuousLinearEquiv.apply_symm_apply, map_smul,
          ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, smul_zero, neg_smul]
      have hw_sq' :
          (-(Real.cos θ₁ ^ 2) • w₁) + (-(Real.cos θ₂ ^ 2) • w₂) =
            (-(g x) • w₁) + (-(g x) • w₂) := by
        calc -(Real.cos θ₁ ^ 2) • w₁ + -(Real.cos θ₂ ^ 2) • w₂
            = tanAlmostComplex (I₁.prod I₂) I' φ J (x, y₀)
                  (tanAlmostComplex (I₁.prod I₂) I' φ J (x, y₀) w₁) +
                tanAlmostComplex (I₁.prod I₂) I' φ J (x, y₀)
                  (tanAlmostComplex (I₁.prod I₂) I' φ J (x, y₀) w₂) := by
              rw [hwq.quasiBiSlant.tanAlmostComplex_sq_of_mem_D₁ hwq.isometric hJ hw1_mem,
                hwq.quasiBiSlant.tanAlmostComplex_sq_of_mem_D₂ hwq.isometric hJ hw2_mem]
          _ = tanAlmostComplex (I₁.prod I₂) I' φ J (x, y₀)
                (tanAlmostComplex (I₁.prod I₂) I' φ J (x, y₀) (w₁ + w₂)) := by
              rw [map_add, map_add]
          _ = -(g x) • (w₁ + w₂) := by rw [hw_sum, hw_sq]
          _ = -(g x) • w₁ + -(g x) • w₂ := smul_add _ _ _
      have hw12_ne : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
        by_contra h
        push Not at h
        apply hw_ne0
        rw [← hw_sum, h.1, h.2, add_zero]
      rcases hw12_ne with hw1_ne | hw2_ne
      · have hproj1 : (D₁ (x, y₀)).starProjection
            (-(Real.cos θ₁ ^ 2) • w₁ + -(Real.cos θ₂ ^ 2) • w₂) =
            (D₁ (x, y₀)).starProjection (-(g x) • w₁ + -(g x) • w₂) :=
          congrArg (D₁ (x, y₀)).starProjection hw_sq'
        simp only [map_add, map_smul,
          Submodule.starProjection_eq_self_iff.mpr hw1_mem,
          hwq.quasiBiSlant.decomp.starProjection_D₁_of_mem_D₂ hw2_mem,
          smul_zero, add_zero] at hproj1
        have hsc : (-Real.cos θ₁ ^ 2 - -(g x)) • w₁ = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.mpr hproj1
        have hc0 : -Real.cos θ₁ ^ 2 - -(g x) = 0 := (smul_eq_zero.mp hsc).resolve_right hw1_ne
        exact Or.inl (by linarith)
      · have hproj2 : (D₂ (x, y₀)).starProjection
            (-(Real.cos θ₁ ^ 2) • w₁ + -(Real.cos θ₂ ^ 2) • w₂) =
            (D₂ (x, y₀)).starProjection (-(g x) • w₁ + -(g x) • w₂) :=
          congrArg (D₂ (x, y₀)).starProjection hw_sq'
        simp only [map_add, map_smul,
          Submodule.starProjection_eq_self_iff.mpr hw2_mem,
          hwq.quasiBiSlant.decomp.starProjection_D₂_of_mem_D₁ hw1_mem,
          smul_zero, zero_add] at hproj2
        have hsc : (-Real.cos θ₂ ^ 2 - -(g x)) • w₂ = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.mpr hproj2
        have hc0 : -Real.cos θ₂ ^ 2 - -(g x) = 0 := (smul_eq_zero.mp hsc).resolve_right hw2_ne
        exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))
    have hg_cont : ContinuousOn g U := by
      refine Continuous.continuousOn ?_
      refine ((continuous_const.div hwq.contMDiff_f.continuous fun x ↦
        (hwq.f_pos x).ne').pow 4).mul continuous_const
    obtain ⟨_, _, hy_eq⟩ := hU_pre.eqOn_const_of_mapsTo hT_disc hg_cont hMaps hT_ne
    have hg_const : ∀ x ∈ U, f x = f x₀ := by
      intro x hx
      have hgx : g x = g x₀ := (hy_eq hx).trans (hy_eq hx₀_U).symm
      have hx0 : g x₀ = lam₀ := by
        dsimp only [g]
        rw [div_self (hwq.f_pos x₀).ne', one_pow, one_mul]
      rw [hx0] at hgx
      dsimp only [g] at hgx
      have hpow : (f x₀ / f x) ^ 4 = 1 := by
        nlinarith [hlam₀_pos]
      have hdiv_pos : 0 < f x₀ / f x := div_pos (hwq.f_pos x₀) (hwq.f_pos x)
      have hdiv1 : f x₀ / f x = 1 := by
        nlinarith [sq_nonneg (f x₀ / f x), sq_nonneg ((f x₀ / f x) ^ 2 - 1), hdiv_pos]
      exact ((div_eq_one_iff_eq (hwq.f_pos x).ne').mp hdiv1).symm
    have hfev : f =ᶠ[𝓝 x₀] fun _ ↦ f x₀ := Filter.eventually_of_mem hU_nhds hg_const
    have hlog_ev : (Real.log ∘ f) =ᶠ[𝓝 x₀] fun _ ↦ Real.log (f x₀) :=
      hfev.mono fun x hx ↦ congrArg Real.log hx
    have hlog_deriv : mvfderiv I₁ (Real.log ∘ f) x₀ = 0 := by
      rw [hlog_ev.mvfderiv_eq, mvfderiv_const]
    rw [hlog_deriv, zero_apply, zero_mul]

/-- **Lemma 5.2**: for `X ∈ Γ(M₁)` and `Z, W ∈ Γ(M₂)`,
`g(σ(X, Z), ω W) = g(σ(X, W), ω QZ) + g(σ(X, W), ω RZ)` (equivalently `g(σ(X, Z), ω W) =
g(σ(X, W), ω Z)`). -/
theorem inner_secondFundamentalForm_norAlmostComplex_symm
    (X₁ : Π x : M₁, TangentSpace I₁ x) (Z₂ W₂ : Π y : M₂, TangentSpace I₂ y) (p : M₁ × M₂) :
    let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
    let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
    let W := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂
    inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
        (norAlmostComplex (I₁.prod I₂) I' φ J p (W p)) =
      inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (W p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p ((D₁ p).starProjection (Z p))) +
        inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (W p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p ((D₂ p).starProjection (Z p))) := by
  have hJ := hwq.kahler.isRiemannianHermitian
  have hφ2 : IsIsometricImmersion (I₁.prod I₂) I' 2 φ := hwq.isometric.of_le (by simp)
  have hφC2 : ContMDiffAt (I₁.prod I₂) I' 2 φ p :=
    (hwq.isometric.contMDiff.of_le (by simp)).contMDiffAt
  let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
  let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
  let W := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂
  let X₁' : Π x : M₁, TangentSpace I₁ x := FiberBundle.extend E₁ (X₁ p.1)
  let Z₂' : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ (Z₂ p.2)
  let W₂' : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ (W₂ p.2)
  let X' := prodVectorField X₁' (0 : Π y : M₂, TangentSpace I₂ y)
  let Z' := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂'
  let W' := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂'
  have hX₁'_md : MDiffAt (T% X₁') p.1 := FiberBundle.mdifferentiableAt_extend I₁ E₁ (X₁ p.1)
  have hZ₂'_md : MDiffAt (T% Z₂') p.2 := FiberBundle.mdifferentiableAt_extend I₂ E₂ (Z₂ p.2)
  have hW₂'_md : MDiffAt (T% W₂') p.2 := FiberBundle.mdifferentiableAt_extend I₂ E₂ (W₂ p.2)
  have h0₁_cmd : CMDiffAt (1 : ℕ∞ω) (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₁)).contMDiffAt
  have h0₁_md : MDiffAt (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    h0₁_cmd.mdifferentiableAt one_ne_zero
  have h0₂_cmd : CMDiffAt (1 : ℕ∞ω) (T% (0 : Π y : M₂, TangentSpace I₂ y)) p.2 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₂)).contMDiffAt
  have h0₂_md : MDiffAt (T% (0 : Π y : M₂, TangentSpace I₂ y)) p.2 :=
    h0₂_cmd.mdifferentiableAt one_ne_zero
  have hX'_md : MDiffAt (T% X') p := mdifferentiableAt_prodVectorField hX₁'_md h0₂_md
  have hZ'_cmd : CMDiffAt (1 : ℕ∞ω) (T% Z') p :=
    contMDiffAt_prodVectorField h0₁_cmd (FiberBundle.contMDiffAt_extend I₂ E₂ (Z₂ p.2))
  have hW'_cmd : CMDiffAt (1 : ℕ∞ω) (T% W') p :=
    contMDiffAt_prodVectorField h0₁_cmd (FiberBundle.contMDiffAt_extend I₂ E₂ (W₂ p.2))
  have hZ'_md : MDiffAt (T% Z') p := hZ'_cmd.mdifferentiableAt one_ne_zero
  have hW'_md : MDiffAt (T% W') p := hW'_cmd.mdifferentiableAt one_ne_zero
  have hXp : X' p = X p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (FiberBundle.extend_apply_self E₁ _) rfl
  have hZp : Z' p = Z p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext rfl (FiberBundle.extend_apply_self E₂ _)
  have hWp : W' p = W p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext rfl (FiberBundle.extend_apply_self E₂ _)
  let dφZ' : Π q : M₁ × M₂, TangentSpace I' (φ q) :=
    fun q ↦ mfderiv (I₁.prod I₂) I' φ q (Z' q)
  have hdφZ' := mdifferentiableAt_mfderiv_apply (φ := φ) hZ'_md
  let φZ' : Π q : M₁ × M₂, TangentSpace (I₁.prod I₂) q :=
    fun q ↦ tanAlmostComplex (I₁.prod I₂) I' φ J q (Z' q)
  have hφZ'_cmd : CMDiffAt ((1 : ℕ∞) : ℕ∞ω) (T% φZ') p :=
    contMDiffAt_tanAlmostComplex_apply J (n := 1) hZ'_cmd
  have hφZ'_md : MDiffAt (T% φZ') p := hφZ'_cmd.mdifferentiableAt one_ne_zero
  let ωZ' : Π q : M₁ × M₂, TangentSpace I' (φ q) :=
    fun q ↦ norAlmostComplex (I₁.prod I₂) I' φ J q (Z' q)
  have hωZ'_md : MDifferentiableAt (I₁.prod I₂) ((I₁.prod I₂).prod 𝓘(ℝ, F))
      (fun q ↦ TotalSpace.mk' F (E := (φ : M₁ × M₂ → N) *ᵖ (TangentSpace I' : N → Type _))
        q (ωZ' q)) p :=
    mdifferentiableAt_norAlmostComplex_apply hwq.isometric J hZ'_md hφZ'_md
  have hJ_dφZ' : (fun q : M₁ × M₂ ↦ J (φ q) (dφZ' q)) =
      (fun q ↦ mfderiv (I₁.prod I₂) I' φ q (φZ' q)) + ωZ' :=
    funext fun q ↦ (mfderiv_tanAlmostComplex_add_norAlmostComplex hwq.isometric J q (Z' q)).symm
  have hStepA := hwq.mvfderiv_inner_tan_vert_horiz p hX₁'_md hZ₂'_md hW₂'_md
  dsimp only at hStepA
  have hmetric := (isMetricCompatible_leviCivitaConnection (I₁.prod I₂)).mvfderiv_inner_eq
    X' hφZ'_md hW'_md
  change mvfderiv (I₁.prod I₂) (fun q ↦ inner ℝ (φZ' q) (W' q)) p (X' p) =
      inner ℝ (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) φZ' p (X' p)) (W' p) +
        inner ℝ (φZ' p) (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W' p (X' p)) at hmetric
  have hcov_W' : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) W' p (X' p) =
      mvfderiv I₁ (Real.log ∘ f) p.1 (X₁' p.1) • W' p :=
    leviCivita_prodVectorField_horiz_vert hwq.warped hwq.contMDiff_f hwq.f_pos p hW₂'_md
  have hcov_Z' : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) Z' p (X' p) =
      mvfderiv I₁ (Real.log ∘ f) p.1 (X₁' p.1) • Z' p :=
    leviCivita_prodVectorField_horiz_vert hwq.warped hwq.contMDiff_f hwq.f_pos p hZ₂'_md
  have hcov_φZ' :
      inner ℝ (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) φZ' p (X' p)) (W' p) =
        -mvfderiv I₁ (Real.log ∘ f) p.1 (X₁' p.1) * inner ℝ (φZ' p) (W' p) := by
    rw [hStepA, hcov_W', real_inner_smul_right] at hmetric
    linarith
  have hStepB :
      inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X' p) (Z' p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p (W' p)) -
        inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X' p) (W' p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p (Z' p)) =
      -2 * (mvfderiv I₁ (Real.log ∘ f) p.1 (X₁' p.1) *
        inner ℝ (Z' p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (W' p))) := by
    rw [← inner_pullbackCovDeriv_mfderiv_normal_eq_sff hφ2 hZ'_md (X' p)
      (norAlmostComplex_mem_orthogonal φ J p (W' p))]
    have hJW := mfderiv_tanAlmostComplex_add_norAlmostComplex hwq.isometric J p (W' p)
    have hωW : norAlmostComplex (I₁.prod I₂) I' φ J p (W' p) =
        J (φ p) (mfderiv (I₁.prod I₂) I' φ p (W' p)) -
          mfderiv (I₁.prod I₂) I' φ p (tanAlmostComplex (I₁.prod I₂) I' φ J p (W' p)) :=
      eq_sub_of_add_eq' hJW
    rw [hωW, inner_sub_right, hJ.inner_apply_right,
      ← pullbackCovDeriv_apply_J hwq.kahler hdφZ' (X' p),
      hJ_dφZ', pullbackCovDeriv_add_sec (mdifferentiableAt_mfderiv_apply hφZ'_md) hωZ'_md (X' p),
      inner_add_left,
      inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita hφ2 hφZ'_md (X' p) (W' p),
      inner_pullbackCovDeriv_mfderiv_normal_eq hwq.isometric hωZ'_md
        (Filter.Eventually.of_forall fun q ↦ norAlmostComplex_mem_orthogonal φ J q (Z' q))
        (X' p) (W' p),
      inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita hφ2 hZ'_md (X' p)
        (tanAlmostComplex (I₁.prod I₂) I' φ J p (W' p)),
      hcov_φZ', hcov_Z', real_inner_smul_left,
      inner_tanAlmostComplex_left φ hJ p (Z' p) (W' p),
      inner_immersionShapeOperator_apply hφC2]
    dsimp only [ωZ']
    ring
  have hStepC :
      mvfderiv I₁ (Real.log ∘ f) p.1 (X₁' p.1) *
        inner ℝ (Z' p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (W' p)) = 0 := by
    have hC := hwq.mvfderiv_log_mul_inner_tan_vert_eq_zero X₁' Z₂ W₂ p
    rw [hZp, hWp]
    exact hC
  have hLHS :
      inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (Z p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p (W p)) =
        inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (W p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p (Z p)) := by
    rw [← hXp, ← hZp, ← hWp]
    rw [hStepC, mul_zero] at hStepB
    exact sub_eq_zero.mp hStepB
  have hZ_mem : Z p ∈ D₁ p ⊔ D₂ p := by
    rw [hwq.D₁_sup_D₂_eq_vert]
    exact prodVectorField_zero_left_mem_vertSubmodule Z₂ p
  have hQZ_plus_RZ : (D₁ p).starProjection (Z p) + (D₂ p).starProjection (Z p) = Z p := by
    have hdec :=
      hwq.quasiBiSlant.decomp.starProjection_add_starProjection_add_starProjection p (Z p)
    have hP0 : (D p).starProjection (Z p) = 0 :=
      hwq.quasiBiSlant.decomp.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right hZ_mem
    rw [hP0, zero_add] at hdec
    exact hdec
  dsimp only
  rw [show prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y) = X from rfl,
    show prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂ = Z from rfl,
    show prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂ = W from rfl]
  rw [hLHS, ← inner_add_right, ← map_add, hQZ_plus_RZ]

/-- **Theorem 6.1 (key differential identity, Equation (6.4))**: on a warped product quasi bi-slant
submanifold `M = M₁ ×_f M₂` of a Kähler manifold,
`(cos² θ₂) (X ln f) g(Z, W) = 0` for all `X ∈ Γ(M₁)` and `Z, W ∈ Γ(D₂)`. -/
theorem warpedProduct_quasiBiSlant_dichotomy
    (p : M₁ × M₂) (X₁ : Π x : M₁, TangentSpace I₁ x) (Z₂ W₂ : Π y : M₂, TangentSpace I₂ y)
    (hZ_mem : prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂ p ∈ D₂ p)
    (hW_mem : prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂ p ∈ D₂ p) :
    let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
    let W := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂
    Real.cos θ₂ ^ 2 * mvfderiv I₁ (Real.log ∘ f) p.1 (X₁ p.1) * inner ℝ (Z p) (W p) = 0 := by
  have hJ := hwq.kahler.isRiemannianHermitian
  have hφ2 : IsIsometricImmersion (I₁.prod I₂) I' 2 φ := hwq.isometric.of_le (by simp)
  have hφC2 : ContMDiffAt (I₁.prod I₂) I' 2 φ p :=
    (hwq.isometric.contMDiff.of_le (by simp)).contMDiffAt
  have h0₁_cmd : CMDiffAt (1 : ℕ∞ω) (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₁)).contMDiffAt
  have h0₁_md : MDiffAt (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    h0₁_cmd.mdifferentiableAt one_ne_zero
  have h0₂_cmd : CMDiffAt (1 : ℕ∞ω) (T% (0 : Π y : M₂, TangentSpace I₂ y)) p.2 :=
    (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace I₂)).contMDiffAt
  have h0₂_md : MDiffAt (T% (0 : Π y : M₂, TangentSpace I₂ y)) p.2 :=
    h0₂_cmd.mdifferentiableAt one_ne_zero
  let X := prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y)
  let Z := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) Z₂
  let W := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) W₂
  let X₁' : Π x : M₁, TangentSpace I₁ x := FiberBundle.extend E₁ (X₁ p.1)
  let X' := prodVectorField X₁' (0 : Π y : M₂, TangentSpace I₂ y)
  have hX₁'_cmd : CMDiffAt (1 : ℕ∞ω) (T% X₁') p.1 := FiberBundle.contMDiffAt_extend I₁ E₁ (X₁ p.1)
  have hX₁'_md : MDiffAt (T% X₁') p.1 := hX₁'_cmd.mdifferentiableAt one_ne_zero
  have hX'_cmd : CMDiffAt (1 : ℕ∞ω) (T% X') p := contMDiffAt_prodVectorField hX₁'_cmd h0₂_cmd
  have hX'_md : MDiffAt (T% X') p := hX'_cmd.mdifferentiableAt one_ne_zero
  have hXp : X' p = X p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (FiberBundle.extend_apply_self E₁ _) rfl
  let dφX' : Π q : M₁ × M₂, TangentSpace I' (φ q) :=
    fun q ↦ mfderiv (I₁.prod I₂) I' φ q (X' q)
  have hdφX' := mdifferentiableAt_mfderiv_apply (φ := φ) hX'_md
  let φX' : Π q : M₁ × M₂, TangentSpace (I₁.prod I₂) q :=
    fun q ↦ tanAlmostComplex (I₁.prod I₂) I' φ J q (X' q)
  have hφX'_cmd : CMDiffAt ((1 : ℕ∞) : ℕ∞ω) (T% φX') p :=
    contMDiffAt_tanAlmostComplex_apply J (n := 1) hX'_cmd
  have hφX'_md : MDiffAt (T% φX') p := hφX'_cmd.mdifferentiableAt one_ne_zero
  have hJX'_eq : (fun q : M₁ × M₂ ↦ J (φ q) (dφX' q)) =
      fun q ↦ mfderiv (I₁.prod I₂) I' φ q (φX' q) := by
    ext q
    have hXq : X' q ∈ D q := by
      rw [hwq.D_eq_horiz]
      exact prodVectorField_zero_right_mem_horizSubmodule X₁' q
    have hnor0 := (hwq.quasiBiSlant.tan_mem_D_and_nor_eq_zero hwq.isometric hXq).2
    have hdec := (mfderiv_tanAlmostComplex_add_norAlmostComplex hwq.isometric J q (X' q)).symm
    rw [hnor0, add_zero] at hdec
    exact hdec
  have h62 : ∀ (U₂ V₂ : Π y : M₂, TangentSpace I₂ y),
      let U := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) U₂
      let V := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) V₂
      inner ℝ (manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (U p))
          (norAlmostComplex (I₁.prod I₂) I' φ J p (V p)) =
        -mvfderiv I₁ (Real.log ∘ f) p.1 (tangentSpaceProdEquiv p (φX' p)).1 *
            inner ℝ (U p) (V p) -
          mvfderiv I₁ (Real.log ∘ f) p.1 (X₁ p.1) *
            inner ℝ (U p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (V p)) := by
    intro U₂ V₂
    dsimp only
    let U := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) U₂
    let V := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) V₂
    let V₂' : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ (V₂ p.2)
    let V' := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) V₂'
    have hV₂'_md : MDiffAt (T% V₂') p.2 := FiberBundle.mdifferentiableAt_extend I₂ E₂ (V₂ p.2)
    have hV'_md : MDiffAt (T% V') p := mdifferentiableAt_prodVectorField h0₁_md hV₂'_md
    have hVp : V' p = V p := by
      apply (tangentSpaceProdEquiv p).injective
      rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
      exact Prod.ext rfl (FiberBundle.extend_apply_self E₂ _)
    have hinner_eq0 : (fun q : M₁ × M₂ ↦ inner ℝ (φX' q) (V' q)) = 0 := by
      ext q
      exact hwq.inner_horiz_vert
        (hwq.tanAlmostComplex_horiz_mem (prodVectorField_zero_right_mem_horizSubmodule X₁' q))
        (prodVectorField_zero_left_mem_vertSubmodule V₂' q)
    have hderiv0 : mvfderiv (I₁.prod I₂) (fun q ↦ inner ℝ (φX' q) (V' q)) p (U p) = 0 := by
      rw [hinner_eq0]
      change mvfderiv (I₁.prod I₂) (fun _ : M₁ × M₂ ↦ (0 : ℝ)) p (U p) = 0
      rw [mvfderiv_const, zero_apply]
    have hmetric := (isMetricCompatible_leviCivitaConnection (I₁.prod I₂)).mvfderiv_inner_eq
      U hφX'_md hV'_md
    change mvfderiv (I₁.prod I₂) (fun q ↦ inner ℝ (φX' q) (V' q)) p (U p) =
        inner ℝ (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) φX' p (U p)) (V' p) +
          inner ℝ (φX' p) (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) V' p (U p)) at hmetric
    have hV'_cov :
        inner ℝ (φX' p) (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) V' p (U p)) =
          -mvfderiv I₁ (Real.log ∘ f) p.1 (tangentSpaceProdEquiv p (φX' p)).1 *
            inner ℝ (U p) (V p) := by
      have : IsContMDiffRiemannianBundle (I₁.prod I₂) 1 (E₁ × E₂)
          (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      have hf_md : MDiffAt f p.1 := (hwq.contMDiff_f p.1).mdifferentiableAt (by simp)
      have hcov_eq := hwq.warped.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
        hf_md h0₁_md hV₂'_md (U p)
      have hφX'_vert : (tangentSpaceProdEquiv p (φX' p)).2 = 0 :=
        mem_horizSubmodule.mp
          (hwq.tanAlmostComplex_horiz_mem (prodVectorField_zero_right_mem_horizSubmodule X₁' p))
      rw [hwq.warped.inner_eq, hcov_eq, hφX'_vert]
      simp only [Pi.zero_apply, (leviCivitaConnection I₁ M₁).isCovariantDerivativeOnUniv.zero,
        zero_apply, zero_sub, inner_neg_right, inner_zero_left, add_zero, mul_zero]
      rw [real_inner_smul_right, inner_mgradient_right, mvfderiv_log_comp_eq_div hwq.contMDiff_f
        hwq.f_pos, hwq.warped.inner_eq, tangentSpaceProdEquiv_prodVectorField,
        tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, inner_zero_left, zero_add]
      have hV2_eq : V₂' p.2 = V₂ p.2 := FiberBundle.extend_apply_self E₂ (V₂ p.2)
      have hfx_ne : f p.1 ≠ 0 := (hwq.f_pos p.1).ne'
      rw [hV2_eq, real_inner_comm (V₂ p.2) (U₂ p.2)]
      field_simp [hfx_ne]
    have hcov1 : inner ℝ (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) φX' p (U p)) (V p) =
        mvfderiv I₁ (Real.log ∘ f) p.1 (tangentSpaceProdEquiv p (φX' p)).1 *
          inner ℝ (U p) (V p) := by
      rw [hVp] at hmetric
      rw [hderiv0, hV'_cov] at hmetric
      linarith
    have hcov2 : leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) X' p (U p) =
        mvfderiv I₁ (Real.log ∘ f) p.1 (X₁' p.1) • U p :=
      leviCivita_prodVectorField_vert_horiz hwq.warped hwq.contMDiff_f hwq.f_pos p hX₁'_md
    have hsymm : manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (X p) (U p) =
        manifoldSecondFundamentalForm (I₁.prod I₂) I' φ p (U p) (X p) :=
      manifoldSecondFundamentalForm_symm hφC2 _ _
    rw [hsymm, ← hXp, ← inner_pullbackCovDeriv_mfderiv_normal_eq_sff hφ2 hX'_md (U p)
      (norAlmostComplex_mem_orthogonal φ J p (V p))]
    have hJV := mfderiv_tanAlmostComplex_add_norAlmostComplex hwq.isometric J p (V p)
    have hωV : norAlmostComplex (I₁.prod I₂) I' φ J p (V p) =
        J (φ p) (mfderiv (I₁.prod I₂) I' φ p (V p)) -
          mfderiv (I₁.prod I₂) I' φ p (tanAlmostComplex (I₁.prod I₂) I' φ J p (V p)) :=
      eq_sub_of_add_eq' hJV
    rw [hωV, inner_sub_right, hJ.inner_apply_right,
      ← pullbackCovDeriv_apply_J hwq.kahler hdφX' (U p),
      hJX'_eq, inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita hφ2 hφX'_md (U p) (V p),
      inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita hφ2 hX'_md (U p)
        (tanAlmostComplex (I₁.prod I₂) I' φ J p (V p)),
      hcov1, hcov2, real_inner_smul_left, show X₁' p.1 = X₁ p.1 from
        FiberBundle.extend_apply_self E₁ (X₁ p.1)]
    ring
  have hZW := h62 Z₂ W₂
  have hWZ := h62 W₂ Z₂
  dsimp only at hZW hWZ
  have h52 := hwq.inner_secondFundamentalForm_norAlmostComplex_symm X₁ Z₂ W₂ p
  dsimp only at h52
  have hZ_D₁₂ : Z p ∈ D₁ p ⊔ D₂ p := Submodule.mem_sup_right hZ_mem
  have hQZ_plus_RZ : (D₁ p).starProjection (Z p) + (D₂ p).starProjection (Z p) = Z p := by
    have hdec :=
      hwq.quasiBiSlant.decomp.starProjection_add_starProjection_add_starProjection p (Z p)
    have hP0 : (D p).starProjection (Z p) = 0 :=
      hwq.quasiBiSlant.decomp.isOrthogonalCompl_D_sup.starProjection_eq_zero_of_mem_right hZ_D₁₂
    rw [hP0, zero_add] at hdec
    exact hdec
  rw [← inner_add_right, ← map_add, hQZ_plus_RZ] at h52
  -- Equation (6.4): (X ln f) g(Z, φ W) = 0
  have h64 : mvfderiv I₁ (Real.log ∘ f) p.1 (X₁ p.1) *
      inner ℝ (Z p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (W p)) = 0 := by
    have hskew : inner ℝ (W p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (Z p)) =
        -inner ℝ (Z p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (W p)) := by
      rw [inner_tanAlmostComplex_right φ hJ p (W p) (Z p), real_inner_comm]
    have hcomm : inner ℝ (W p) (Z p) = inner ℝ (Z p) (W p) := real_inner_comm _ _
    rw [hcomm, hskew, mul_neg] at hWZ
    linarith
  -- Evaluate Eq. (6.4) with `W` replaced by `φ_p(W_p)` extended smoothly via `FiberBundle.extend`.
  let wφ₂ : TangentSpace I₂ p.2 :=
    (tangentSpaceProdEquiv p (tanAlmostComplex (I₁.prod I₂) I' φ J p (W p))).2
  let ψW₂ : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ wφ₂
  let ψW := prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) ψW₂
  have hψW_eq : ψW p = tanAlmostComplex (I₁.prod I₂) I' φ J p (W p) := by
    have hW_vert : tanAlmostComplex (I₁.prod I₂) I' φ J p (W p) ∈ vertSubmodule I₁ I₂ p :=
      hwq.tanAlmostComplex_vert_mem (prodVectorField_zero_left_mem_vertSubmodule W₂ p)
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (mem_vertSubmodule.mp hW_vert).symm (FiberBundle.extend_apply_self E₂ wφ₂)
  have h64_ψW_A := h62 Z₂ ψW₂
  have h64_ψW_B := h62 ψW₂ Z₂
  dsimp only at h64_ψW_A h64_ψW_B
  have h52_ψW := hwq.inner_secondFundamentalForm_norAlmostComplex_symm X₁ Z₂ ψW₂ p
  dsimp only at h52_ψW
  rw [← inner_add_right, ← map_add, hQZ_plus_RZ] at h52_ψW
  have h64_step : mvfderiv I₁ (Real.log ∘ f) p.1 (X₁ p.1) *
      inner ℝ (Z p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (ψW p)) = 0 := by
    have hskew : inner ℝ (ψW p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (Z p)) =
        -inner ℝ (Z p) (tanAlmostComplex (I₁.prod I₂) I' φ J p (ψW p)) := by
      rw [inner_tanAlmostComplex_right φ hJ p (ψW p) (Z p), real_inner_comm]
    have hcomm : inner ℝ (ψW p) (Z p) = inner ℝ (Z p) (ψW p) := real_inner_comm _ _
    rw [hcomm, hskew, mul_neg] at h64_ψW_B
    linarith
  rw [hψW_eq,
    hwq.quasiBiSlant.tanAlmostComplex_sq_of_mem_D₂ hwq.isometric hJ hW_mem,
    real_inner_smul_right] at h64_step
  linarith

/-- **Theorem 6.1 (Main Classification)**: on a connected base `M₁` with nontrivial `D₂`-fiber at
some point `p₀`, either:
1. the warping function `f` is constant on `M₁` (so `M = M₁ ×_f M₂` is a Riemannian product), or
2. `θ₂ = π / 2` (so `D₂` is anti-invariant / totally real and `M` is a warped product quasi
   hemi-slant submanifold). -/
theorem warpedProduct_quasiBiSlant_const_or_antiInvariant
    [PreconnectedSpace M₁]
    (hD₂_nontriv : ∃ (p₀ : M₁ × M₂), ∃ w ∈ D₂ p₀, w ≠ 0) :
    (∀ x y : M₁, f x = f y) ∨
      (θ₂ = Real.pi / 2 ∧ IsAntiInvariantDistribution (I₁.prod I₂) I' φ J D₂) := by
  by_cases hcos : Real.cos θ₂ = 0
  · right
    have hIcc := (isSlantDistribution_iff.mp hwq.quasiBiSlant.slant_D₂).1
    have hθ₂ : θ₂ = Real.pi / 2 :=
      Real.injOn_cos
        ⟨hIcc.1, hIcc.2.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (hcos.trans Real.cos_pi_div_two.symm)
    refine ⟨hθ₂, (isAntiInvariantDistribution_iff_tan_eq_zero).mpr fun p v hv ↦ ?_⟩
    have hsl := (isSlantDistribution_iff.mp hwq.quasiBiSlant.slant_D₂).2 p v hv
    rw [hcos, zero_mul, norm_eq_zero] at hsl
    have hproj : (D₂ p).starProjection (tanAlmostComplex (I₁.prod I₂) I' φ J p v) =
        tanAlmostComplex (I₁.prod I₂) I' φ J p v :=
      Submodule.starProjection_eq_self_iff.mpr
        (hwq.quasiBiSlant.tanAlmostComplex_mem_D₂ hwq.isometric
          hwq.kahler.isRiemannianHermitian hv)
    rwa [hproj] at hsl
  · left
    obtain ⟨p₀, w, hw_mem, hw_ne⟩ := hD₂_nontriv
    have hw_vert : w ∈ vertSubmodule I₁ I₂ p₀ := by
      rw [← hwq.D₁_sup_D₂_eq_vert]
      exact Submodule.mem_sup_right hw_mem
    let w₂ : TangentSpace I₂ p₀.2 := (tangentSpaceProdEquiv p₀ w).2
    have hw₂_ne : w₂ ≠ 0 := by
      intro h0
      apply hw_ne
      apply (tangentSpaceProdEquiv p₀).injective
      apply Prod.ext
      · rw [map_zero]; exact mem_vertSubmodule.mp hw_vert
      · rw [map_zero]; exact h0
    let W₂' : Π y : M₂, TangentSpace I₂ y := FiberBundle.extend E₂ w₂
    have hw_symm : (tangentSpaceProdEquiv (p₀.1, p₀.2)).symm (0, w₂) ∈ D₂ (p₀.1, p₀.2) := by
      have heq : (tangentSpaceProdEquiv (p₀.1, p₀.2)).symm (0, w₂) = w := by
        apply (tangentSpaceProdEquiv p₀).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext (mem_vertSubmodule.mp hw_vert).symm rfl
      rwa [heq]
    have hlog_md : MDifferentiable I₁ 𝓘(ℝ) (Real.log ∘ f) := fun x ↦
      (((Real.contDiffAt_log.mpr (hwq.f_pos x).ne').contMDiffAt
        (n := (1 : ℕ∞ω))).mdifferentiableAt (by simp)).comp x
        ((hwq.contMDiff_f x).mdifferentiableAt (by simp))
    have hlog_const : ∀ x y : M₁, (Real.log ∘ f) x = (Real.log ∘ f) y := by
      refine hlog_md.apply_eq_of_mfderiv_eq_zero fun x ↦ ?_
      rw [← TauCeti.mvfderiv_eq_zero_iff]
      ext u
      simp only [zero_apply]
      let X₁ : Π z : M₁, TangentSpace I₁ z := FiberBundle.extend E₁ u
      have hWx_mem :
          prodVectorField (0 : Π z : M₁, TangentSpace I₁ z) W₂' (x, p₀.2) ∈
            D₂ (x, p₀.2) := by
        have h1 := hwq.D₂_vert_invariant p₀.1 x p₀.2 w₂ hw_symm
        have heq : prodVectorField (0 : Π z : M₁, TangentSpace I₁ z) W₂' (x, p₀.2) =
            (tangentSpaceProdEquiv (x, p₀.2)).symm (0, w₂) := by
          apply (tangentSpaceProdEquiv (x, p₀.2)).injective
          rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
          exact Prod.ext rfl (FiberBundle.extend_apply_self E₂ w₂)
        rwa [heq]
      have hdich := hwq.warpedProduct_quasiBiSlant_dichotomy (x, p₀.2) X₁ W₂' W₂'
        hWx_mem hWx_mem
      dsimp only at hdich
      have hX₁x : X₁ x = u := FiberBundle.extend_apply_self E₁ u
      rw [hX₁x] at hdich
      have hW_norm_pos : 0 <
          inner ℝ (prodVectorField (0 : Π z : M₁, TangentSpace I₁ z) W₂' (x, p₀.2))
            (prodVectorField (0 : Π z : M₁, TangentSpace I₁ z) W₂' (x, p₀.2)) := by
        rw [hwq.warped.inner_eq, tangentSpaceProdEquiv_prodVectorField]
        simp only [Pi.zero_apply, inner_zero_left, zero_add, W₂',
          FiberBundle.extend_apply_self]
        exact mul_pos (sq_pos_of_pos (hwq.f_pos x)) (real_inner_self_pos.mpr hw₂_ne)
      have hcos_sq_ne : Real.cos θ₂ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
      rcases mul_eq_zero.mp hdich with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact absurd h1 hcos_sq_ne
        · exact h2
      · exact absurd h3 hW_norm_pos.ne'
    intro x y
    have hxy := hlog_const x y
    simp only [Function.comp_apply] at hxy
    rw [← Real.exp_log (hwq.f_pos x), ← Real.exp_log (hwq.f_pos y), hxy]

end IsWarpedProductQuasiBiSlant

end WarpedProductSubmanifolds

end Papers.arxiv_2309_07603

end
