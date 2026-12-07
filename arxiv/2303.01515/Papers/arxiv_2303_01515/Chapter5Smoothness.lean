module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, "Optimization-Based Deep
   learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis",
   arXiv:2303.01515 (v1), https://arxiv.org/abs/2303.01515v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Papers.arxiv_2303_01515.ClarkeAndSmoothness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chapter 5: Multimodal Smooth-Part Gradients and Local Lipschitz Smoothness

Coordinate projections, feature concatenation gradients, explicit Lipschitz and gradient-norm bounds
on closed balls, and the repaired local Lipschitz smoothness lemma (`r_lips_chp5`) for the Chapter 5
joint multimodal MRI reconstruction and synthesis model from Wanyu Bian's dissertation
*Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and
Synthesis* (`arXiv:2303.01515v1`), proved under standard Lean axioms.

## Main declarations

- Coordinate projections, feature maps, and gradients: `multimodalCoordProj`, `multimodalFeatMap`,
  `multimodalSynthResidual`, `multimodalSmoothGrad`, `multimodalSmoothedGrad`,
  `multimodalRegFamily_regularity`, `hasFDerivAt_multimodalSmoothPart`,
  `hasFDerivAt_multimodalSmoothedObjective`.
- Explicit closed-ball constants and local Lipschitz repair (`r_lips_chp5`):
  `multimodalSmoothLipConst`, `multimodalSmoothedLipConst`, `multimodalGradBound`,
  `isLipschitzGradOn_multimodalSmoothPart_closedBall`,
  `isLipschitzGradOn_multimodalSmoothedObjective_closedBall`, `continuous_multimodalSmoothGrad`,
  `continuous_multimodalSmoothedGrad`, `norm_multimodalSmoothedGrad_le_closedBall`,
  `continuous_multimodalObjective`.

## Source correspondence

- `tex/chapter5.tex` (lines 27–68, 94–97): multimodal model `(our_model)` and CNN modules
  `(eq:h)`, `(eq:g_chp5)`.
- `tex/chapter5.tex` (lines 114–120): Lemma `r_lips_chp5`.

## Formalization Notes

See `README.md#formalization-notes`. In Lemma `r_lips_chp5`, the synthesis residual squared
term `(γ / 2) * ‖g_θ([h_{w₁}(x₁), h_{w₂}(x₂)]) - x₃‖²` has locally Lipschitz gradient on every
closed ball `Metric.closedBall 0 R`, not globally on the whole space.
-/

open Filter Set
open scoped InnerProductSpace Topology

public section

namespace Papers.arxiv_2303_01515

/-! ### Part 1: Projections, Smooth-Part Gradients, and Local Lipschitz Repair (`r_lips_chp5`) -/

section ProjectionsAndMaps

variable {E Y₁ Y₂ F : Type*} {m : ℕ}

/-- Coordinate projection `X ↦ X i` from `MultimodalState E` onto the `i`-th modality. -/
noncomputable def multimodalCoordProj [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) : MultimodalState E →L[ℝ] E :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ E) i

/-- Definitional unfolding of `multimodalCoordProj`. -/
theorem multimodalCoordProj_def [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 3) :
    multimodalCoordProj (E := E) i = PiLp.proj 2 (fun _ : Fin 3 ↦ E) i := by
  rfl

/-- Application of `multimodalCoordProj` evaluates the `i`-th modality component. -/
@[simp]
theorem multimodalCoordProj_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (X : MultimodalState E) :
    multimodalCoordProj i X = X i := by
  rfl

/-- Each coordinate projection `multimodalCoordProj i` has operator norm at most `1`. -/
theorem norm_multimodalCoordProj_le_one [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 3) :
    ‖multimodalCoordProj (E := E) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ by
    simpa [multimodalCoordProj_apply, one_mul] using PiLp.norm_apply_le X i

/-- Concatenated feature extraction map `X ↦ [h_{w₁}(x₁), h_{w₂}(x₂)]` feeding `gSyn`. -/
def multimodalFeatMap (h : Fin 3 → Fin m → E → F)
    (X : MultimodalState E) : WithLp 2 (FeatureTensor m F × FeatureTensor m F) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun j ↦ h 0 j (X 0)), WithLp.toLp 2 (fun j ↦ h 1 j (X 1)))

/-- Definitional unfolding of `multimodalFeatMap`. -/
theorem multimodalFeatMap_def (h : Fin 3 → Fin m → E → F) (X : MultimodalState E) :
    multimodalFeatMap h X = WithLp.toLp 2
      (WithLp.toLp 2 (fun j ↦ h 0 j (X 0)), WithLp.toLp 2 (fun j ↦ h 1 j (X 1))) := by
  rfl

/-- Rewrites `multimodalSynthMap` as the composition `gSyn ∘ multimodalFeatMap h`. -/
theorem multimodalSynthMap_eq_comp (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (X : MultimodalState E) :
    multimodalSynthMap h gSyn X = gSyn (multimodalFeatMap h X) := by
  rw [multimodalSynthMap_def, multimodalFeatMap_def]

/-- Synthesis residual `X ↦ g_θ([h_{w₁}(x₁), h_{w₂}(x₂)]) - x₃`. -/
def multimodalSynthResidual [Sub E] (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (X : MultimodalState E) : E :=
  multimodalSynthMap h gSyn X - X 2

/-- Definitional unfolding of `multimodalSynthResidual`. -/
theorem multimodalSynthResidual_def [Sub E] (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (X : MultimodalState E) :
    multimodalSynthResidual h gSyn X = multimodalSynthMap h gSyn X - X 2 := by
  rfl

section Gradients

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
variable (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
variable (h : Fin 3 → Fin m → E → F)
variable (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E) (γ : ℝ)

/-- Explicit Hilbert-space gradient of `multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ` at `X`. -/
noncomputable def multimodalSmoothGrad (X : MultimodalState E) : MultimodalState E :=
  (A₁.comp (multimodalCoordProj 0)).adjoint (A₁ (X 0) - f₁) +
    (A₂.comp (multimodalCoordProj 1)).adjoint (A₂ (X 1) - f₂) +
    γ • (fderiv ℝ (multimodalSynthResidual h gSyn) X).adjoint
      (multimodalSynthResidual h gSyn X)

/-- Definitional unfolding of `multimodalSmoothGrad`. -/
theorem multimodalSmoothGrad_def (X : MultimodalState E) :
    multimodalSmoothGrad A₁ A₂ f₁ f₂ h gSyn γ X =
      (A₁.comp (multimodalCoordProj 0)).adjoint (A₁ (X 0) - f₁) +
        (A₂.comp (multimodalCoordProj 1)).adjoint (A₂ (X 1) - f₂) +
        γ • (fderiv ℝ (multimodalSynthResidual h gSyn) X).adjoint
          (multimodalSynthResidual h gSyn X) := by
  rfl

/-- Explicit gradient of the smoothed multimodal objective `multimodalSmoothedObjective`. -/
noncomputable def multimodalSmoothedGrad [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (ε : ℝ) (X : MultimodalState E) : MultimodalState E :=
  loaSmoothedGrad (multimodalSmoothGrad A₁ A₂ f₁ f₂ h gSyn γ) (multimodalRegFamily h) 1 ε X

/-- Definitional unfolding of `multimodalSmoothedGrad`. -/
theorem multimodalSmoothedGrad_def [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (ε : ℝ) (X : MultimodalState E) :
    multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε X =
      loaSmoothedGrad (multimodalSmoothGrad A₁ A₂ f₁ f₂ h gSyn γ)
        (multimodalRegFamily h) 1 ε X := by
  rfl

end Gradients

end ProjectionsAndMaps

section CalculusHelpers

variable {E Y₁ Y₂ F : Type*} {m : ℕ}

private theorem innerSL_comp_eq_adjoint'
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (u : Y) :
    (innerSL ℝ u).comp A = innerSL ℝ (A.adjoint u) := by
  ext v; simp [ContinuousLinearMap.adjoint_inner_left]

private theorem hasFDerivAt_half_norm_sq_map
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {r : X → Y} {D : X →L[ℝ] Y} {x : X} (hr : HasFDerivAt r D x) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖r z‖ ^ 2) (innerSL ℝ (D.adjoint (r x))) x := by
  have hnorm : HasFDerivAt (fun y : Y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ (r x)) (r x) := by
    have hsq := (hasStrictFDerivAt_norm_sq (r x)).hasFDerivAt.const_mul (1 / 2 : ℝ)
    convert hsq using 1
    ext v; simp [nsmul_eq_mul]
  have hcomp := hnorm.comp x hr
  rwa [innerSL_comp_eq_adjoint'] at hcomp

private noncomputable def featMapDeriv
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Fin 3 → Fin m → E → F) (X : MultimodalState E) :
    MultimodalState E →L[ℝ] WithLp 2 (FeatureTensor m F × FeatureTensor m F) :=
  let eₘ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ F)
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ (FeatureTensor m F) (FeatureTensor m F)
  let blk (i : Fin 3) := eₘ.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ (fderiv ℝ (h i j) (X i)).comp (multimodalCoordProj i))
  e₂.symm.toContinuousLinearMap.comp ((blk 0).prod (blk 1))

private theorem hasFDerivAt_multimodalFeatMap
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : Fin 3 → Fin m → E → F} {X : MultimodalState E}
    (hh₀ : ∀ j : Fin m, DifferentiableAt ℝ (h 0 j) (X 0))
    (hh₁ : ∀ j : Fin m, DifferentiableAt ℝ (h 1 j) (X 1)) :
    HasFDerivAt (multimodalFeatMap h) (featMapDeriv h X) X := by
  let eₘ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ F)
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ (FeatureTensor m F) (FeatureTensor m F)
  have hpi₀ : HasFDerivAt (fun Z : MultimodalState E ↦ fun j : Fin m ↦ h 0 j (Z 0))
      (ContinuousLinearMap.pi fun j ↦ (fderiv ℝ (h 0 j) (X 0)).comp (multimodalCoordProj 0))
      X := hasFDerivAt_pi.mpr fun j ↦
        (hh₀ j).hasFDerivAt.comp X (multimodalCoordProj 0).hasFDerivAt
  have hpi₁ : HasFDerivAt (fun Z : MultimodalState E ↦ fun j : Fin m ↦ h 1 j (Z 1))
      (ContinuousLinearMap.pi fun j ↦ (fderiv ℝ (h 1 j) (X 1)).comp (multimodalCoordProj 1))
      X := hasFDerivAt_pi.mpr fun j ↦
        (hh₁ j).hasFDerivAt.comp X (multimodalCoordProj 1).hasFDerivAt
  have hfin := e₂.symm.toContinuousLinearMap.hasFDerivAt.comp X
    ((eₘ.symm.toContinuousLinearMap.hasFDerivAt.comp X hpi₀).prodMk
      (eₘ.symm.toContinuousLinearMap.hasFDerivAt.comp X hpi₁))
  have hfun : multimodalFeatMap h =
      ⇑e₂.symm.toContinuousLinearMap ∘ fun Z : MultimodalState E ↦
        ((eₘ.symm.toContinuousLinearMap (fun j ↦ h 0 j (Z 0))),
          (eₘ.symm.toContinuousLinearMap (fun j ↦ h 1 j (Z 1)))) :=
    funext fun Z ↦ by rw [multimodalFeatMap_def]; rfl
  rw [hfun]
  refine hfin.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  apply (WithLp.equiv 2 _).injective
  ext j <;> rfl

private theorem differentiableAt_multimodalSynthResidual
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : Fin 3 → Fin m → E → F}
    {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E} {X : MultimodalState E}
    (hh₀ : ∀ j : Fin m, DifferentiableAt ℝ (h 0 j) (X 0))
    (hh₁ : ∀ j : Fin m, DifferentiableAt ℝ (h 1 j) (X 1))
    (hgSyn : DifferentiableAt ℝ gSyn (multimodalFeatMap h X)) :
    DifferentiableAt ℝ (multimodalSynthResidual h gSyn) X := by
  have hsyn_eq : multimodalSynthMap h gSyn = gSyn ∘ multimodalFeatMap h :=
    funext (multimodalSynthMap_eq_comp h gSyn)
  have hres_eq : multimodalSynthResidual h gSyn =
      multimodalSynthMap h gSyn - multimodalCoordProj (E := E) 2 :=
    funext fun Z ↦ by simp [multimodalSynthResidual_def, multimodalCoordProj_apply]
  rw [hres_eq, hsyn_eq]
  exact (hgSyn.comp X (hasFDerivAt_multimodalFeatMap hh₀ hh₁).differentiableAt).sub
    (multimodalCoordProj (E := E) 2).differentiableAt

/-- Transfers differentiability, bounded Fréchet derivatives, and Lipschitz Fréchet derivatives
from modality-wise extractors `h i j` to the flattened family `multimodalRegFamily h`. -/
theorem multimodalRegFamily_regularity
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : Fin 3 → Fin m → E → F} {Mh Lh : ℝ} (hLh : 0 ≤ Lh)
    (hh_diff : ∀ i j, Differentiable ℝ (h i j))
    (hh_bd : ∀ i j x, ‖fderiv ℝ (h i j) x‖ ≤ Mh)
    (hh_lip : ∀ i j x y, ‖fderiv ℝ (h i j) x - fderiv ℝ (h i j) y‖ ≤ Lh * ‖x - y‖) :
    (∀ k : Fin 3 × Fin m, Differentiable ℝ (multimodalRegFamily h k)) ∧
      (∀ k : Fin 3 × Fin m, ∀ X, ‖fderiv ℝ (multimodalRegFamily h k) X‖ ≤ Mh) ∧
      (∀ k : Fin 3 × Fin m, ∀ X Y,
        ‖fderiv ℝ (multimodalRegFamily h k) X - fderiv ℝ (multimodalRegFamily h k) Y‖ ≤
          Lh * ‖X - Y‖) := by
  have heq (k : Fin 3 × Fin m) :
      multimodalRegFamily h k = h k.1 k.2 ∘ multimodalCoordProj (E := E) k.1 :=
    funext fun Z ↦ by simp [multimodalRegFamily_def, multimodalCoordProj_apply]
  refine ⟨fun k X ↦ ?_, fun k X ↦ ?_, fun k X Y ↦ ?_⟩
  · rw [heq k]; exact (hh_diff k.1 k.2 (X k.1)).comp X (multimodalCoordProj k.1).differentiableAt
  · rw [heq k, fderiv_comp X (hh_diff k.1 k.2 (X k.1)) (multimodalCoordProj k.1).differentiableAt,
      (multimodalCoordProj (E := E) k.1).hasFDerivAt.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (((mul_le_mul_of_nonneg_left (norm_multimodalCoordProj_le_one k.1)
        (norm_nonneg _)).trans_eq (mul_one _)).trans (hh_bd k.1 k.2 (X k.1)))
  · rw [heq k, fderiv_comp X (hh_diff k.1 k.2 (X k.1)) (multimodalCoordProj k.1).differentiableAt,
      fderiv_comp Y (hh_diff k.1 k.2 (Y k.1)) (multimodalCoordProj k.1).differentiableAt]
    simp_rw [(multimodalCoordProj (E := E) k.1).hasFDerivAt.fderiv]
    rw [← ContinuousLinearMap.sub_comp]
    calc _ ≤ ‖fderiv ℝ (h k.1 k.2) (X k.1) - fderiv ℝ (h k.1 k.2) (Y k.1)‖ *
            ‖multimodalCoordProj (E := E) k.1‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Lh * ‖X k.1 - Y k.1‖) * 1 := mul_le_mul (hh_lip k.1 k.2 (X k.1) (Y k.1))
          (norm_multimodalCoordProj_le_one k.1) (norm_nonneg _) (by positivity)
      _ = Lh * ‖X k.1 - Y k.1‖ := mul_one _
      _ ≤ Lh * ‖X - Y‖ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (X - Y) k.1) hLh

/-- Fréchet derivative of `multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ` at `X`. -/
theorem hasFDerivAt_multimodalSmoothPart
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A₁ : E →L[ℝ] Y₁} {A₂ : E →L[ℝ] Y₂} {f₁ : Y₁} {f₂ : Y₂}
    {h : Fin 3 → Fin m → E → F}
    {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E}
    {γ : ℝ} {X : MultimodalState E}
    (hh : ∀ (i : Fin 3) (j : Fin m), DifferentiableAt ℝ (h i j) (X i))
    (hgSyn : DifferentiableAt ℝ gSyn (multimodalFeatMap h X)) :
    HasFDerivAt (multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ)
      (innerSL ℝ (multimodalSmoothGrad A₁ A₂ f₁ f₂ h gSyn γ X)) X := by
  have h1 := hasFDerivAt_half_norm_sq_map
    (((A₁.comp (multimodalCoordProj 0)).hasFDerivAt (x := X)).sub_const f₁)
  have h2 := hasFDerivAt_half_norm_sq_map
    (((A₂.comp (multimodalCoordProj 1)).hasFDerivAt (x := X)).sub_const f₂)
  have hr_diff := differentiableAt_multimodalSynthResidual (hh 0) (hh 1) hgSyn
  have h3 : HasFDerivAt
      (fun Z ↦ (γ / 2) * ‖multimodalSynthResidual h gSyn Z‖ ^ 2)
      (innerSL ℝ (γ • (fderiv ℝ (multimodalSynthResidual h gSyn) X).adjoint
        (multimodalSynthResidual h gSyn X))) X := by
    have hsm := (hasFDerivAt_half_norm_sq_map hr_diff.hasFDerivAt).const_mul γ
    rw [← map_smul] at hsm
    exact hsm.congr_of_eventuallyEq (Eventually.of_forall fun Z ↦ by ring)
  have hfun : multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ =
      (fun Z ↦ (1 / 2 : ℝ) * ‖(A₁.comp (multimodalCoordProj 0)) Z - f₁‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(A₂.comp (multimodalCoordProj 1)) Z - f₂‖ ^ 2 +
        (γ / 2) * ‖multimodalSynthResidual h gSyn Z‖ ^ 2) :=
    funext fun Z ↦ by
      simp only [multimodalSmoothPart_def, multimodalSynthResidual_def,
        ContinuousLinearMap.comp_apply, multimodalCoordProj_apply]
  rw [hfun, multimodalSmoothGrad_def, map_add, map_add]
  simpa only [ContinuousLinearMap.comp_apply, multimodalCoordProj_apply] using
    (h1.fun_add h2).fun_add h3

/-- Fréchet derivative of `multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε` at `X`. -/
theorem hasFDerivAt_multimodalSmoothedObjective
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A₁ : E →L[ℝ] Y₁} {A₂ : E →L[ℝ] Y₂} {f₁ : Y₁} {f₂ : Y₂}
    {h : Fin 3 → Fin m → E → F}
    {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E}
    {γ ε : ℝ} (hε : 0 < ε) {X : MultimodalState E}
    (hh : ∀ (i : Fin 3) (j : Fin m), DifferentiableAt ℝ (h i j) (X i))
    (hgSyn : DifferentiableAt ℝ gSyn (multimodalFeatMap h X)) :
    HasFDerivAt (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε)
      (innerSL ℝ (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε X)) X := by
  have hs := hasFDerivAt_multimodalSmoothPart (A₁ := A₁) (A₂ := A₂) (f₁ := f₁) (f₂ := f₂)
    (γ := γ) hh hgSyn
  have hreg_diff : ∀ k : Fin 3 × Fin m, DifferentiableAt ℝ (multimodalRegFamily h k) X := fun k ↦ by
    have heq : multimodalRegFamily h k = h k.1 k.2 ∘ multimodalCoordProj (E := E) k.1 :=
      funext fun Z ↦ by simp [multimodalRegFamily_def, multimodalCoordProj_apply]
    rw [heq]; exact (hh k.1 k.2).comp X (multimodalCoordProj k.1).differentiableAt
  have hr := hasFDerivAt_smoothedGroupL21Reg (g := multimodalRegFamily h) hε hreg_diff
  have hfun : multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε =
      (fun Z ↦ multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ Z +
        smoothedGroupL21Reg (multimodalRegFamily h) ε Z) :=
    funext fun Z ↦ by
      rw [multimodalSmoothedObjective_def, multimodalSmoothedRegPart_eq_smoothedGroupL21Reg]
  rw [hfun, multimodalSmoothedGrad_def, loaSmoothedGrad_def, one_smul, map_add]
  exact hs.add hr

end CalculusHelpers

section LocalLipschitzRepair

variable {E Y₁ Y₂ F : Type*} {m : ℕ}

private theorem norm_featMapDeriv_block_le
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T₀ T₁ : Fin m → E →L[ℝ] F} {B : ℝ}
    (hT₀ : ∀ j, ‖T₀ j‖ ≤ B) (hT₁ : ∀ j, ‖T₁ j‖ ≤ B) (V : MultimodalState E) :
    ∑ j : Fin m, ‖T₀ j (V 0)‖ ^ 2 + ∑ j : Fin m, ‖T₁ j (V 1)‖ ^ 2 ≤
      (Real.sqrt m * B * ‖V‖) ^ 2 := by
  have hb (T : Fin m → E →L[ℝ] F) (hT : ∀ j, ‖T j‖ ≤ B) (v : E) :
      ∑ j : Fin m, ‖T j v‖ ^ 2 ≤ (m : ℝ) * B ^ 2 * ‖v‖ ^ 2 := by
    calc ∑ j : Fin m, ‖T j v‖ ^ 2
        ≤ ∑ _j : Fin m, (B * ‖v‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hT j) (norm_nonneg _))) 2
      _ = (m : ℝ) * B ^ 2 * ‖v‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hV : ‖V 0‖ ^ 2 + ‖V 1‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    linarith [sq_nonneg ‖V 2‖]
  calc ∑ j : Fin m, ‖T₀ j (V 0)‖ ^ 2 + ∑ j : Fin m, ‖T₁ j (V 1)‖ ^ 2
      ≤ (m : ℝ) * B ^ 2 * ‖V 0‖ ^ 2 + (m : ℝ) * B ^ 2 * ‖V 1‖ ^ 2 :=
        add_le_add (hb T₀ hT₀ (V 0)) (hb T₁ hT₁ (V 1))
    _ = (m : ℝ) * B ^ 2 * (‖V 0‖ ^ 2 + ‖V 1‖ ^ 2) := by ring
    _ ≤ (m : ℝ) * B ^ 2 * ‖V‖ ^ 2 := mul_le_mul_of_nonneg_left hV (by positivity)
    _ = (Real.sqrt m * B * ‖V‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

private theorem comp_bounded_lipschitz_fderiv'
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : Y → Z} {Mf Lf Mg Lg : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg)
    (hf_diff : Differentiable ℝ f) (hf_bd : ∀ x, ‖fderiv ℝ f x‖ ≤ Mf)
    (hf_lip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ Lf * ‖x - y‖)
    (hg_diff : Differentiable ℝ g) (hg_bd : ∀ y, ‖fderiv ℝ g y‖ ≤ Mg)
    (hg_lip : ∀ y₁ y₂, ‖fderiv ℝ g y₁ - fderiv ℝ g y₂‖ ≤ Lg * ‖y₁ - y₂‖) :
    Differentiable ℝ (g ∘ f) ∧
      (∀ x, ‖fderiv ℝ (g ∘ f) x‖ ≤ Mg * Mf) ∧
      (∀ x y, ‖fderiv ℝ (g ∘ f) x - fderiv ℝ (g ∘ f) y‖ ≤
        (Lg * Mf ^ 2 + Mg * Lf) * ‖x - y‖) := by
  refine ⟨hg_diff.comp hf_diff, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [fderiv_comp x (hg_diff (f x)) (hf_diff x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg_bd (f x)) (hf_bd x) (norm_nonneg _) hMg)
  · rw [fderiv_comp x (hg_diff (f x)) (hf_diff x), fderiv_comp y (hg_diff (f y)) (hf_diff y)]
    have hsplit : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) -
          (fderiv ℝ g (f y)).comp (fderiv ℝ f y) =
        (fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x) +
          (fderiv ℝ g (f y)).comp (fderiv ℝ f x - fderiv ℝ f y) := by
      ext v; simp [sub_eq_add_neg]
    have hf_mvt : ‖f x - f y‖ ≤ Mf * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf_diff z)
        (fun z _ ↦ hf_bd z) convex_univ (mem_univ y) (mem_univ x)
    have h1 : ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x)‖ ≤
        Lg * Mf ^ 2 * ‖x - y‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul ((hg_lip (f x) (f y)).trans (mul_le_mul_of_nonneg_left hf_mvt hLg))
          (hf_bd x) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : ‖(fderiv ℝ g (f y)).comp (fderiv ℝ f x - fderiv ℝ f y)‖ ≤ Mg * Lf * ‖x - y‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hg_bd (f y)) (hf_lip x y) (norm_nonneg _) hMg).trans_eq (by ring))
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)

private theorem multimodalSynthResidual_regularity
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : Fin 3 → Fin m → E → F}
    {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E}
    {Mh Lh Mg Lg : ℝ} (hMh : 0 ≤ Mh) (hLh : 0 ≤ Lh) (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg)
    (hh_diff : ∀ i j, Differentiable ℝ (h i j))
    (hh_bd : ∀ i j x, ‖fderiv ℝ (h i j) x‖ ≤ Mh)
    (hh_lip : ∀ i j x y, ‖fderiv ℝ (h i j) x - fderiv ℝ (h i j) y‖ ≤ Lh * ‖x - y‖)
    (hg_diff : Differentiable ℝ gSyn) (hg_bd : ∀ z, ‖fderiv ℝ gSyn z‖ ≤ Mg)
    (hg_lip : ∀ z₁ z₂, ‖fderiv ℝ gSyn z₁ - fderiv ℝ gSyn z₂‖ ≤ Lg * ‖z₁ - z₂‖) :
    Differentiable ℝ (multimodalSynthResidual h gSyn) ∧
      (∀ X, ‖fderiv ℝ (multimodalSynthResidual h gSyn) X‖ ≤ Mg * Real.sqrt m * Mh + 1) ∧
      (∀ X Y, ‖fderiv ℝ (multimodalSynthResidual h gSyn) X -
          fderiv ℝ (multimodalSynthResidual h gSyn) Y‖ ≤
        (Lg * ((m : ℝ) * Mh ^ 2) + Mg * Real.sqrt m * Lh) * ‖X - Y‖) := by
  have hfeat_diff : Differentiable ℝ (multimodalFeatMap h) := fun X ↦
    (hasFDerivAt_multimodalFeatMap (fun j ↦ hh_diff 0 j (X 0))
      (fun j ↦ hh_diff 1 j (X 1))).differentiableAt
  have hfeat_bd : ∀ X, ‖fderiv ℝ (multimodalFeatMap h) X‖ ≤ Real.sqrt m * Mh := fun X ↦ by
    rw [(hasFDerivAt_multimodalFeatMap (fun j ↦ hh_diff 0 j (X 0))
      (fun j ↦ hh_diff 1 j (X 1))).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V ↦
      le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact norm_featMapDeriv_block_le (fun j ↦ hh_bd 0 j (X 0)) (fun j ↦ hh_bd 1 j (X 1)) V
  have hfeat_lip : ∀ X Y, ‖fderiv ℝ (multimodalFeatMap h) X -
      fderiv ℝ (multimodalFeatMap h) Y‖ ≤ Real.sqrt m * Lh * ‖X - Y‖ := fun X Y ↦ by
    rw [(hasFDerivAt_multimodalFeatMap (fun j ↦ hh_diff 0 j (X 0))
      (fun j ↦ hh_diff 1 j (X 1))).fderiv,
      (hasFDerivAt_multimodalFeatMap (fun j ↦ hh_diff 0 j (Y 0))
      (fun j ↦ hh_diff 1 j (Y 1))).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V ↦
      le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hX0 := PiLp.norm_apply_le (X - Y) 0
    have hX1 := PiLp.norm_apply_le (X - Y) 1
    simpa [featMapDeriv, mul_assoc] using norm_featMapDeriv_block_le
      (fun j ↦ (hh_lip 0 j (X 0) (Y 0)).trans (mul_le_mul_of_nonneg_left hX0 hLh))
      (fun j ↦ (hh_lip 1 j (X 1) (Y 1)).trans (mul_le_mul_of_nonneg_left hX1 hLh)) V
  have hcomp := comp_bounded_lipschitz_fderiv' (by positivity) hMg hLg hfeat_diff hfeat_bd
    hfeat_lip hg_diff hg_bd hg_lip
  have hsyn_eq : multimodalSynthMap h gSyn = gSyn ∘ multimodalFeatMap h :=
    funext (multimodalSynthMap_eq_comp h gSyn)
  have hres_eq : multimodalSynthResidual h gSyn =
      multimodalSynthMap h gSyn - multimodalCoordProj (E := E) 2 :=
    funext fun X ↦ by simp [multimodalSynthResidual_def, multimodalCoordProj_apply]
  have hsyn_diff : Differentiable ℝ (multimodalSynthMap h gSyn) := by rw [hsyn_eq]; exact hcomp.1
  have hfd (Z : MultimodalState E) : fderiv ℝ (multimodalSynthResidual h gSyn) Z =
      fderiv ℝ (multimodalSynthMap h gSyn) Z - multimodalCoordProj (E := E) 2 := by
    rw [hres_eq, fderiv_sub (hsyn_diff Z) (multimodalCoordProj (E := E) 2).differentiableAt,
      ContinuousLinearMap.fderiv]
  refine ⟨by rw [hres_eq]; exact hsyn_diff.sub (multimodalCoordProj (E := E) 2).differentiable,
    fun X ↦ ?_, fun X Y ↦ ?_⟩
  · rw [hfd X]
    have hbd1 : ‖fderiv ℝ (multimodalSynthMap h gSyn) X‖ ≤ Mg * Real.sqrt m * Mh := by
      rw [hsyn_eq]; simpa [mul_assoc] using hcomp.2.1 X
    exact (norm_sub_le _ _).trans (add_le_add hbd1 (norm_multimodalCoordProj_le_one 2))
  · rw [hfd X, hfd Y, sub_sub_sub_cancel_right, hsyn_eq]
    have hsq : (Real.sqrt m * Mh) ^ 2 = (m : ℝ) * Mh ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    simpa [hsq, mul_assoc] using hcomp.2.2 X Y

section Constants

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
variable [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
variable (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
variable (h : Fin 3 → Fin m → E → F)
variable (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)

/-- Explicit local Lipschitz constant of `multimodalSmoothGrad` on `Metric.closedBall 0 R`. -/
noncomputable def multimodalSmoothLipConst (γ Mh Lh Mg Lg R : ℝ) : ℝ :=
  ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 +
    |γ| * ((Lg * ((m : ℝ) * Mh ^ 2) + Mg * Real.sqrt m * Lh) *
      (‖multimodalSynthResidual h gSyn 0‖ + (Mg * Real.sqrt m * Mh + 1) * R) +
      (Mg * Real.sqrt m * Mh + 1) ^ 2)

/-- Definitional unfolding of `multimodalSmoothLipConst`. -/
theorem multimodalSmoothLipConst_def (γ Mh Lh Mg Lg R : ℝ) :
    multimodalSmoothLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg R =
      ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 +
        |γ| * ((Lg * ((m : ℝ) * Mh ^ 2) + Mg * Real.sqrt m * Lh) *
          (‖multimodalSynthResidual h gSyn 0‖ + (Mg * Real.sqrt m * Mh + 1) * R) +
          (Mg * Real.sqrt m * Mh + 1) ^ 2) := by
  rfl

/-- `multimodalSmoothLipConst` is nonnegative for nonnegative bounds and radius `R ≥ 0`. -/
theorem multimodalSmoothLipConst_nonneg {γ Mh Lh Mg Lg R : ℝ}
    (hMh : 0 ≤ Mh) (hLh : 0 ≤ Lh) (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg) (hR : 0 ≤ R) :
    0 ≤ multimodalSmoothLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg R := by
  rw [multimodalSmoothLipConst_def]; positivity

/-- Explicit local Lipschitz constant of `multimodalSmoothedGrad` on `Metric.closedBall 0 R`. -/
noncomputable def multimodalSmoothedLipConst (γ Mh Lh Mg Lg ε R : ℝ) : ℝ :=
  multimodalSmoothLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg R + 3 * (m : ℝ) * (Lh + 2 * Mh ^ 2 / ε)

/-- Definitional unfolding of `multimodalSmoothedLipConst`. -/
theorem multimodalSmoothedLipConst_def (γ Mh Lh Mg Lg ε R : ℝ) :
    multimodalSmoothedLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg ε R =
      multimodalSmoothLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg R +
        3 * (m : ℝ) * (Lh + 2 * Mh ^ 2 / ε) := by
  rfl

/-- `multimodalSmoothedLipConst` is nonnegative for `0 < ε` and nonnegative parameters. -/
theorem multimodalSmoothedLipConst_nonneg {γ Mh Lh Mg Lg ε R : ℝ}
    (hMh : 0 ≤ Mh) (hLh : 0 ≤ Lh) (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg) (hε : 0 < ε) (hR : 0 ≤ R) :
    0 ≤ multimodalSmoothedLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg ε R := by
  have := multimodalSmoothLipConst_nonneg A₁ A₂ h gSyn (γ := γ) hMh hLh hMg hLg hR
  rw [multimodalSmoothedLipConst_def]; positivity

/-- Explicit uniform upper bound (independent of `ε > 0`) on `‖multimodalSmoothedGrad‖` over
`Metric.closedBall (0 : MultimodalState E) R`. -/
noncomputable def multimodalGradBound (γ Mh Mg R : ℝ) : ℝ :=
  ‖A₁‖ * (‖A₁‖ * R + ‖f₁‖) + ‖A₂‖ * (‖A₂‖ * R + ‖f₂‖) +
    |γ| * (Mg * Real.sqrt m * Mh + 1) *
      (‖multimodalSynthResidual h gSyn 0‖ + (Mg * Real.sqrt m * Mh + 1) * R) +
    3 * (m : ℝ) * Mh

/-- Definitional unfolding of `multimodalGradBound`. -/
theorem multimodalGradBound_def (γ Mh Mg R : ℝ) :
    multimodalGradBound A₁ A₂ f₁ f₂ h gSyn γ Mh Mg R =
      ‖A₁‖ * (‖A₁‖ * R + ‖f₁‖) + ‖A₂‖ * (‖A₂‖ * R + ‖f₂‖) +
        |γ| * (Mg * Real.sqrt m * Mh + 1) *
          (‖multimodalSynthResidual h gSyn 0‖ + (Mg * Real.sqrt m * Mh + 1) * R) +
        3 * (m : ℝ) * Mh := by
  rfl

/-- `multimodalGradBound` is nonnegative for nonnegative derivative bounds and radius `R ≥ 0`. -/
theorem multimodalGradBound_nonneg {γ Mh Mg R : ℝ}
    (hMh : 0 ≤ Mh) (hMg : 0 ≤ Mg) (hR : 0 ≤ R) :
    0 ≤ multimodalGradBound A₁ A₂ f₁ f₂ h gSyn γ Mh Mg R := by
  rw [multimodalGradBound_def]; positivity

end Constants

private theorem coord_adjoint_lip
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : E →L[ℝ] Y) (f : Y) (i : Fin 3) (X Y' : MultimodalState E) :
    ‖(A.comp (multimodalCoordProj i)).adjoint (A (X i) - f) -
        (A.comp (multimodalCoordProj i)).adjoint (A (Y' i) - f)‖ ≤
      ‖A‖ ^ 2 * ‖X - Y'‖ := by
  set L : MultimodalState E →L[ℝ] Y := A.comp (multimodalCoordProj i)
  have hL : ‖L‖ ≤ ‖A‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg A) (norm_multimodalCoordProj_le_one i))
  have hsub : L.adjoint (A (X i) - f) - L.adjoint (A (Y' i) - f) = L.adjoint (L (X - Y')) := by
    rw [← map_sub]
    congr 1
    simp only [L, ContinuousLinearMap.comp_apply, multimodalCoordProj_apply,
      map_sub, sub_sub_sub_cancel_right]
  rw [hsub]
  calc ‖L.adjoint (L (X - Y'))‖
      ≤ ‖L.adjoint‖ * ‖L (X - Y')‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖L‖ * ‖L (X - Y')‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖L‖ * (‖L‖ * ‖X - Y'‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖L‖ ^ 2 * ‖X - Y'‖ := by ring
    _ ≤ ‖A‖ ^ 2 * ‖X - Y'‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL 2) (norm_nonneg _)

private theorem coord_adjoint_bound
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : E →L[ℝ] Y) (f : Y) (i : Fin 3) {R : ℝ} {X : MultimodalState E} (hX : ‖X‖ ≤ R) :
    ‖(A.comp (multimodalCoordProj i)).adjoint (A (X i) - f)‖ ≤ ‖A‖ * (‖A‖ * R + ‖f‖) := by
  have hL : ‖A.comp (multimodalCoordProj (E := E) i)‖ ≤ ‖A‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg A) (norm_multimodalCoordProj_le_one i))
  have hXi : ‖X i‖ ≤ R := (PiLp.norm_apply_le X i).trans hX
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  refine mul_le_mul hL ?_ (norm_nonneg _) (norm_nonneg _)
  calc ‖A (X i) - f‖ ≤ ‖A (X i)‖ + ‖f‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖X i‖ + ‖f‖ := add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
    _ ≤ ‖A‖ * R + ‖f‖ := add_le_add (mul_le_mul_of_nonneg_left hXi (norm_nonneg _)) le_rfl

section SmoothPartLocalLip

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
variable {h : Fin 3 → Fin m → E → F}
variable {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E} (γ : ℝ)
variable {Mh Lh Mg Lg : ℝ}
variable (hMh : 0 ≤ Mh) (hLh : 0 ≤ Lh) (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg)
variable (hh_diff : ∀ i j, Differentiable ℝ (h i j))
variable (hh_bd : ∀ i j x, ‖fderiv ℝ (h i j) x‖ ≤ Mh)
variable (hh_lip : ∀ i j x y, ‖fderiv ℝ (h i j) x - fderiv ℝ (h i j) y‖ ≤ Lh * ‖x - y‖)
variable (hg_diff : Differentiable ℝ gSyn) (hg_bd : ∀ z, ‖fderiv ℝ gSyn z‖ ≤ Mg)
variable (hg_lip : ∀ z₁ z₂, ‖fderiv ℝ gSyn z₁ - fderiv ℝ gSyn z₂‖ ≤ Lg * ‖z₁ - z₂‖)
include hMh hLh hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip

/-- Local Lipschitz gradient smoothness of `multimodalSmoothPart` on every closed ball
`Metric.closedBall (0 : MultimodalState E) R` (`R ≥ 0`). -/
theorem isLipschitzGradOn_multimodalSmoothPart_closedBall {R : ℝ} (hR : 0 ≤ R) :
    PaperLib.Optimization.IsLipschitzGradOn
      (multimodalSmoothLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg R)
      (multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ)
      (multimodalSmoothGrad A₁ A₂ f₁ f₂ h gSyn γ)
      (Metric.closedBall (0 : MultimodalState E) R) := by
  have hres := multimodalSynthResidual_regularity hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip
  rw [PaperLib.Optimization.isLipschitzGradOn_iff]
  refine ⟨multimodalSmoothLipConst_nonneg A₁ A₂ h gSyn hMh hLh hMg hLg hR,
    fun X _ ↦ hasFDerivAt_multimodalSmoothPart (fun i j ↦ hh_diff i j (X i))
      (hg_diff (multimodalFeatMap h X)),
    fun X hX Y hY ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hX hY
  set r := multimodalSynthResidual h gSyn
  set Mr := Mg * Real.sqrt m * Mh + 1
  set Lr := Lg * ((m : ℝ) * Mh ^ 2) + Mg * Real.sqrt m * Lh
  have hr0_mvt : ‖r X - r 0‖ ≤ Mr * ‖X‖ := by
    simpa [sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le (fun Z _ ↦ hres.1 Z)
      (fun Z _ ↦ hres.2.1 Z) convex_univ (mem_univ 0) (mem_univ X)
  have hrX_bd : ‖r X‖ ≤ ‖r 0‖ + Mr * R := by
    have htri : ‖r X‖ ≤ ‖r 0‖ + ‖r X - r 0‖ := by
      simpa [add_sub_cancel] using norm_add_le (r 0) (r X - r 0)
    have hmul : Mr * ‖X‖ ≤ Mr * R := mul_le_mul_of_nonneg_left hX (by positivity)
    linarith
  have hr_mvt : ‖r X - r Y‖ ≤ Mr * ‖X - Y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun Z _ ↦ hres.1 Z)
      (fun Z _ ↦ hres.2.1 Z) convex_univ (mem_univ Y) (mem_univ X)
  have h3 : ‖γ • (fderiv ℝ r X).adjoint (r X) - γ • (fderiv ℝ r Y).adjoint (r Y)‖ ≤
      |γ| * (Lr * (‖r 0‖ + Mr * R) + Mr ^ 2) * ‖X - Y‖ := by
    have hsplit : γ • (fderiv ℝ r X).adjoint (r X) - γ • (fderiv ℝ r Y).adjoint (r Y) =
        γ • ((fderiv ℝ r X - fderiv ℝ r Y).adjoint (r X) +
          (fderiv ℝ r Y).adjoint (r X - r Y)) := by
      rw [map_sub, sub_apply, map_sub, ← smul_sub]
      congr 1
      exact (sub_add_sub_cancel _ _ _).symm
    have ha : ‖(fderiv ℝ r X - fderiv ℝ r Y).adjoint (r X)‖ ≤
        Lr * (‖r 0‖ + Mr * R) * ‖X - Y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact (mul_le_mul (hres.2.2 X Y) hrX_bd (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
    have hb : ‖(fderiv ℝ r Y).adjoint (r X - r Y)‖ ≤ Mr ^ 2 * ‖X - Y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact (mul_le_mul (hres.2.1 Y) hr_mvt (norm_nonneg _) (by positivity)).trans_eq (by ring))
    rw [hsplit, norm_smul, Real.norm_eq_abs]
    calc |γ| * ‖(fderiv ℝ r X - fderiv ℝ r Y).adjoint (r X) +
            (fderiv ℝ r Y).adjoint (r X - r Y)‖
        ≤ |γ| * (‖(fderiv ℝ r X - fderiv ℝ r Y).adjoint (r X)‖ +
            ‖(fderiv ℝ r Y).adjoint (r X - r Y)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg γ)
      _ ≤ |γ| * (Lr * (‖r 0‖ + Mr * R) * ‖X - Y‖ + Mr ^ 2 * ‖X - Y‖) :=
          mul_le_mul_of_nonneg_left (add_le_add ha hb) (abs_nonneg γ)
      _ = |γ| * (Lr * (‖r 0‖ + Mr * R) + Mr ^ 2) * ‖X - Y‖ := by ring
  rw [multimodalSmoothGrad_def, multimodalSmoothGrad_def]
  have hgrad_sub :
      ((A₁.comp (multimodalCoordProj 0)).adjoint (A₁ (X 0) - f₁) +
          (A₂.comp (multimodalCoordProj 1)).adjoint (A₂ (X 1) - f₂) +
          γ • (fderiv ℝ r X).adjoint (r X)) -
        ((A₁.comp (multimodalCoordProj 0)).adjoint (A₁ (Y 0) - f₁) +
          (A₂.comp (multimodalCoordProj 1)).adjoint (A₂ (Y 1) - f₂) +
          γ • (fderiv ℝ r Y).adjoint (r Y)) =
      ((A₁.comp (multimodalCoordProj 0)).adjoint (A₁ (X 0) - f₁) -
          (A₁.comp (multimodalCoordProj 0)).adjoint (A₁ (Y 0) - f₁)) +
        ((A₂.comp (multimodalCoordProj 1)).adjoint (A₂ (X 1) - f₂) -
          (A₂.comp (multimodalCoordProj 1)).adjoint (A₂ (Y 1) - f₂)) +
        (γ • (fderiv ℝ r X).adjoint (r X) - γ • (fderiv ℝ r Y).adjoint (r Y)) := by
    abel
  rw [hgrad_sub]
  have h1 := coord_adjoint_lip A₁ f₁ 0 X Y
  have h2 := coord_adjoint_lip A₂ f₂ 1 X Y
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖A₁‖ ^ 2 * ‖X - Y‖ + ‖A₂‖ ^ 2 * ‖X - Y‖ +
          |γ| * (Lr * (‖r 0‖ + Mr * R) + Mr ^ 2) * ‖X - Y‖ :=
        add_le_add (add_le_add h1 h2) h3
    _ = multimodalSmoothLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg R * ‖X - Y‖ := by
        rw [multimodalSmoothLipConst_def]; ring

/-- Continuity of `multimodalSmoothGrad` under bounded/Lipschitz Fréchet derivatives. -/
theorem continuous_multimodalSmoothGrad :
    Continuous (multimodalSmoothGrad A₁ A₂ f₁ f₂ h gSyn γ) := by
  rw [continuous_iff_continuousAt]
  intro X
  have hLip := isLipschitzGradOn_multimodalSmoothPart_closedBall A₁ A₂ f₁ f₂ γ
    hMh hLh hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip (by positivity : 0 ≤ ‖X‖ + 1)
  exact hLip.continuousOn_grad.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by rw [Metric.mem_ball, dist_zero_right]; linarith))

end SmoothPartLocalLip

section SmoothedObjLocalLip

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
variable {h : Fin 3 → Fin m → E → F}
variable {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E} (γ : ℝ)
variable {Mh Lh Mg Lg : ℝ}
variable (hMh : 0 ≤ Mh) (hLh : 0 ≤ Lh) (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg)
variable (hh_diff : ∀ i j, Differentiable ℝ (h i j))
variable (hh_bd : ∀ i j x, ‖fderiv ℝ (h i j) x‖ ≤ Mh)
variable (hh_lip : ∀ i j x y, ‖fderiv ℝ (h i j) x - fderiv ℝ (h i j) y‖ ≤ Lh * ‖x - y‖)
variable (hg_diff : Differentiable ℝ gSyn) (hg_bd : ∀ z, ‖fderiv ℝ gSyn z‖ ≤ Mg)
variable (hg_lip : ∀ z₁ z₂, ‖fderiv ℝ gSyn z₁ - fderiv ℝ gSyn z₂‖ ≤ Lg * ‖z₁ - z₂‖)
include hMh hLh hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip

/-- **Repaired Chapter 5, Lemma `r_lips_chp5` (`tex/chapter5.tex:114`)**: on every closed ball
`Metric.closedBall (0 : MultimodalState E) R` (`R ≥ 0`), the smoothed multimodal objective
`multimodalSmoothedObjective` (`ε > 0`) has locally Lipschitz gradient with explicit constant
`multimodalSmoothedLipConst`. -/
theorem isLipschitzGradOn_multimodalSmoothedObjective_closedBall
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    PaperLib.Optimization.IsLipschitzGradOn
      (multimodalSmoothedLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg ε R)
      (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε)
      (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε)
      (Metric.closedBall (0 : MultimodalState E) R) := by
  have hs := isLipschitzGradOn_multimodalSmoothPart_closedBall A₁ A₂ f₁ f₂ γ
    hMh hLh hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hR
  obtain ⟨hfam_diff, hfam_bd, hfam_lip⟩ :=
    multimodalRegFamily_regularity hLh hh_diff hh_bd hh_lip
  have hr_glob := hasLipschitzGrad_smoothedGroupL21Reg hε hLh hMh hfam_diff hfam_lip hfam_bd
  have hr_ball : PaperLib.Optimization.IsLipschitzGradOn (3 * (m : ℝ) * (Lh + 2 * Mh ^ 2 / ε))
      (smoothedGroupL21Reg (multimodalRegFamily h) ε)
      (smoothedRegGrad (multimodalRegFamily h) ε)
      (Metric.closedBall (0 : MultimodalState E) R) := by
    have hr_univ :=
      (PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.mpr hr_glob).subset
        (C' := Metric.closedBall 0 R) (Set.subset_univ _)
    simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc] using hr_univ
  have hfun : multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε =
      multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ +
        smoothedGroupL21Reg (multimodalRegFamily h) ε :=
    funext fun X ↦ by
      simp [multimodalSmoothedObjective_def, multimodalSmoothedRegPart_eq_smoothedGroupL21Reg]
  have hgrad : multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε =
      multimodalSmoothGrad A₁ A₂ f₁ f₂ h gSyn γ +
        smoothedRegGrad (multimodalRegFamily h) ε :=
    funext fun X ↦ by simp [multimodalSmoothedGrad_def, loaSmoothedGrad_def]
  have htot := hs.add hr_ball
  rw [← hfun, ← hgrad, ← multimodalSmoothedLipConst_def] at htot
  exact htot

/-- Continuity of `multimodalSmoothedGrad` for `ε > 0`. -/
theorem continuous_multimodalSmoothedGrad {ε : ℝ} (hε : 0 < ε) :
    Continuous (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε) := by
  rw [continuous_iff_continuousAt]
  intro X
  have hLip := isLipschitzGradOn_multimodalSmoothedObjective_closedBall A₁ A₂ f₁ f₂ γ
    hMh hLh hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hε (by positivity : 0 ≤ ‖X‖ + 1)
  exact hLip.continuousOn_grad.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by rw [Metric.mem_ball, dist_zero_right]; linarith))

/-- Uniform closed-ball gradient bound `‖∇Ψ^ε(X)‖ ≤ multimodalGradBound` for all `ε > 0` and
`X ∈ Metric.closedBall 0 R`. -/
theorem norm_multimodalSmoothedGrad_le_closedBall {ε R : ℝ} (hε : 0 < ε)
    {X : MultimodalState E} (hX : X ∈ Metric.closedBall (0 : MultimodalState E) R) :
    ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε X‖ ≤
      multimodalGradBound A₁ A₂ f₁ f₂ h gSyn γ Mh Mg R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hX
  have hres := multimodalSynthResidual_regularity hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip
  obtain ⟨_, hfam_bd, _⟩ := multimodalRegFamily_regularity hLh hh_diff hh_bd hh_lip
  set r := multimodalSynthResidual h gSyn
  set Mr := Mg * Real.sqrt m * Mh + 1
  have hrX_bd : ‖r X‖ ≤ ‖r 0‖ + Mr * R := by
    have hr0 : ‖r X - r 0‖ ≤ Mr * ‖X‖ := by
      simpa [sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le (fun Z _ ↦ hres.1 Z)
        (fun Z _ ↦ hres.2.1 Z) convex_univ (mem_univ 0) (mem_univ X)
    have htri : ‖r X‖ ≤ ‖r 0‖ + ‖r X - r 0‖ := by
      simpa [add_sub_cancel] using norm_add_le (r 0) (r X - r 0)
    have hmul : Mr * ‖X‖ ≤ Mr * R := mul_le_mul_of_nonneg_left hX (by positivity)
    linarith
  have h3 : ‖γ • (fderiv ℝ r X).adjoint (r X)‖ ≤ |γ| * Mr * (‖r 0‖ + Mr * R) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |γ| * ‖(fderiv ℝ r X).adjoint (r X)‖
        ≤ |γ| * (‖(fderiv ℝ r X).adjoint‖ * ‖r X‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
      _ = |γ| * (‖fderiv ℝ r X‖ * ‖r X‖) := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ |γ| * (Mr * (‖r 0‖ + Mr * R)) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hres.2.1 X) hrX_bd (norm_nonneg _) (by positivity)) (abs_nonneg _)
      _ = |γ| * Mr * (‖r 0‖ + Mr * R) := by ring
  have hreg : ‖smoothedRegGrad (multimodalRegFamily h) ε X‖ ≤ 3 * (m : ℝ) * Mh := by
    rw [smoothedRegGrad_def]
    calc ‖∑ k : Fin 3 × Fin m, (fderiv ℝ (multimodalRegFamily h k) X).adjoint
            (smoothedUnitVec ε (multimodalRegFamily h k X))‖
        ≤ ∑ k : Fin 3 × Fin m, ‖(fderiv ℝ (multimodalRegFamily h k) X).adjoint
            (smoothedUnitVec ε (multimodalRegFamily h k X))‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3 × Fin m, Mh := Finset.sum_le_sum fun k _ ↦
          (ContinuousLinearMap.le_opNorm _ _).trans (by
            rw [ContinuousLinearMap.adjoint.norm_map]
            exact (mul_le_mul (hfam_bd k X) (norm_smoothedUnitVec_le_one hε _)
              (norm_nonneg _) hMh).trans_eq (mul_one _))
      _ = 3 * (m : ℝ) * Mh := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [multimodalSmoothedGrad_def, loaSmoothedGrad_def, one_smul, multimodalSmoothGrad_def,
    multimodalGradBound_def]
  have h1 := coord_adjoint_bound A₁ f₁ 0 hX
  have h2 := coord_adjoint_bound A₂ f₂ 1 hX
  have h12 := (norm_add_le _ _).trans (add_le_add h1 h2)
  have h123 := (norm_add_le _ _).trans (add_le_add h12 h3)
  exact (norm_add_le _ _).trans (add_le_add h123 hreg)

end SmoothedObjLocalLip

private theorem continuous_finset_sum' {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the nonsmooth multimodal objective `multimodalObjective`. -/
theorem continuous_multimodalObjective
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    {h : Fin 3 → Fin m → E → F}
    {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E} (γ : ℝ)
    (hh_cont : ∀ i j, Continuous (h i j)) (hg_cont : Continuous gSyn) :
    Continuous (multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ) := by
  let eₘ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ F)
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ (FeatureTensor m F) (FeatureTensor m F)
  have hcoord (i : Fin 3) : Continuous (fun X : MultimodalState E ↦ X i) :=
    (multimodalCoordProj (E := E) i).continuous
  have hfeat : Continuous (multimodalFeatMap h) :=
    e₂.symm.continuous.comp
      ((eₘ.symm.continuous.comp (continuous_pi fun j ↦ (hh_cont 0 j).comp (hcoord 0))).prodMk
        (eₘ.symm.continuous.comp (continuous_pi fun j ↦ (hh_cont 1 j).comp (hcoord 1))))
  have hsyn : Continuous (multimodalSynthMap h gSyn) := by
    rw [show multimodalSynthMap h gSyn = gSyn ∘ multimodalFeatMap h from
      funext (multimodalSynthMap_eq_comp h gSyn)]
    exact hg_cont.comp hfeat
  have hsmooth : Continuous (multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ) := by
    rw [show multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ =
        fun X ↦ (1 / 2 : ℝ) * ‖A₁ (X 0) - f₁‖ ^ 2 + (1 / 2 : ℝ) * ‖A₂ (X 1) - f₂‖ ^ 2 +
          (γ / 2) * ‖multimodalSynthMap h gSyn X - X 2‖ ^ 2 from
      funext (multimodalSmoothPart_def A₁ A₂ f₁ f₂ h gSyn γ)]
    exact ((continuous_const.mul
        ((((A₁.continuous.comp (hcoord 0)).sub continuous_const).norm).pow 2)).add
      (continuous_const.mul
        ((((A₂.continuous.comp (hcoord 1)).sub continuous_const).norm).pow 2))).add
      (continuous_const.mul (((hsyn.sub (hcoord 2)).norm).pow 2))
  have hreg : Continuous (multimodalRegPart h) := by
    rw [show multimodalRegPart h = fun X ↦ ∑ i : Fin 3, ∑ j : Fin m, ‖h i j (X i)‖ from
      funext fun X ↦ by simp [multimodalRegPart_def, groupL21Reg_def]]
    exact continuous_finset_sum' Finset.univ fun i _ ↦
      continuous_finset_sum' Finset.univ fun j _ ↦ ((hh_cont i j).comp (hcoord i)).norm
  rw [show multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ =
      fun X ↦ multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ X + multimodalRegPart h X from
    funext (multimodalObjective_def A₁ A₂ f₁ f₂ h gSyn γ)]
  exact hsmooth.add hreg

end LocalLipschitzRepair

end Papers.arxiv_2303_01515
