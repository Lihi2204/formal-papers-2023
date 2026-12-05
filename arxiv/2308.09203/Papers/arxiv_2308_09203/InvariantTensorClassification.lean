module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirayr Avetisyan, Abigail Brauer,
   Oderico-Benjamin Buran, Jimmy Morentin, Tianyi Wang, "Invariant Geometric Structures on
   Almost Abelian Lie Groups", arXiv:2308.09203, https://arxiv.org/abs/2308.09203. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09203.InvariantTensors

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Global Frame Expansion and Invariance Classification of Mixed Tensor Fields

Formalization under standard Lean axioms of the smooth global frame expansion of arbitrary mixed
`(m, n; p, q)`-tensor fields (Corollary 3.5), the constant-coefficient
characterization of left- and right-invariant mixed tensor fields (Proposition 3.6),
and the exact `(0, 1; 0, 1)`-tensor equivalence with `SesquilinearFormSection`
recovering Corollary 3.7.

## Main declarations

* `Papers.«arxiv-2308.09203».leftTensorCoeff`,
  `Papers.«arxiv-2308.09203».rightTensorCoeff`,
  `Papers.«arxiv-2308.09203».eq_sum_leftFrameTensorBasis`,
  `Papers.«arxiv-2308.09203».existsUnique_leftFrameTensorBasis_expansion`,
  `Papers.«arxiv-2308.09203».eq_sum_rightFrameTensorBasis`,
  `Papers.«arxiv-2308.09203».existsUnique_rightFrameTensorBasis_expansion`.
* `Papers.«arxiv-2308.09203».isLeftInvariant_iff_const_leftTensorCoeff`,
  `Papers.«arxiv-2308.09203».isRightInvariant_iff_const_rightTensorCoeff`.
* `Papers.«arxiv-2308.09203».SesquilinearFormSection.toMixedTensorField`,
  `Papers.«arxiv-2308.09203».MixedTensorField.toSesquilinearFormSection`,
  `Papers.«arxiv-2308.09203».sesquilinearFormSectionEquivMixedTensorField`,
  `Papers.«arxiv-2308.09203».isLeftInvariant_hermitianMetric_iff_const_frameMatrix_of_prop36`,
  `Papers.«arxiv-2308.09203».isRightInvariant_hermitianMetric_iff_const_rightFrameMatrix_of_prop36`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 3 Part 3 (`project_B-AMS.tex`, lines 439–488):
* Corollary 3.5 (lines 441–448): global left- and right-invariant frame
  expansion of smooth `(m, n; p, q)`-tensor fields.
* Proposition 3.6 (lines 452–465): left- and
  right-invariant mixed tensor fields are precisely those with constant frame coefficients.
* `(0, 1; 0, 1)` specialization (`project_B-AMS.tex`, lines 469–488): deriving Corollary 3.7 from
  Proposition 3.6 via `SesquilinearFormSection E M ≃ MixedTensorField E M 0 1 0 1`.
-/

public section

open Bundle ContinuousLinearMap FiberBundle Function Manifold
open scoped ComplexConjugate ContDiff Manifold Matrix Topology TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2308_09203

private abbrev AAE (ℵ : MultFunc) := (Fin (multDim ℵ) → ℂ) × ℂ
private abbrev AATS (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :=
  TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p

private theorem ofComplexManifold_aa (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (v : AATS ℵ p) :
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (AAE ℵ)
      (SimpConnAlmostAbelian ℵ) p v = almostComplexStruct ℵ p v :=
  (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply p (tangentToModel v)).trans
    (almostComplexStruct_apply ℵ p (tangentToModel v)).symm

private theorem aa_symmL_eq_id (ℵ : MultFunc) (x₀ y : SimpConnAlmostAbelian ℵ) (v : AAE ℵ) :
    (trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ)) x₀).symmL ℝ y v =
      modelToTangent y v :=
  DFunLike.congr_fun (TangentBundle.symmL_model_space (𝕜 := ℝ) (F := AAE ℵ)
    (SimpConnAlmostAbelian.toProd ℵ x₀) (SimpConnAlmostAbelian.toProd ℵ y)) v

private theorem aa_clmAt_eq_id (ℵ : MultFunc) (x₀ y : SimpConnAlmostAbelian ℵ)
    (v : AATS ℵ y) :
    (trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ)) x₀).continuousLinearMapAt ℝ y v =
      tangentToModel v :=
  DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (F := AAE ℵ)
    (SimpConnAlmostAbelian.toProd ℵ x₀) (SimpConnAlmostAbelian.toProd ℵ y)) v

private theorem mfderivEquiv_apply {ℵ : MultFunc} {E' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N]
    {f : SimpConnAlmostAbelian ℵ → N} {hle}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, E') ∞ f)
    (y : SimpConnAlmostAbelian ℵ) (v : AATS ℵ y) :
    (hf.mfderivToContinuousLinearEquiv hle y) v = mfderiv 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, E') f y v :=
  DFunLike.congr_fun (hf.mfderivToContinuousLinearEquiv_coe hle y) v

/-! ### 1. Smooth frame coefficient extraction -/

section SmoothCoeff

universe u in
private abbrev ApplyDom {ι : Type} (G : ι → Type u)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)] (i : Option ι) : Type u :=
  Option.casesOn i (ContinuousMultilinearMap ℝ G ℂ) G

private instance instNormedAddCommGroupApplyDom {ι : Type} [Fintype ι]
    {G : ι → Type*} [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)] :
    ∀ i : Option ι, NormedAddCommGroup (ApplyDom G i)
  | none => inferInstanceAs (NormedAddCommGroup (ContinuousMultilinearMap ℝ G ℂ))
  | some s => inferInstanceAs (NormedAddCommGroup (G s))

private instance instNormedSpaceApplyDom {ι : Type} [Fintype ι]
    {G : ι → Type*} [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)] :
    ∀ i : Option ι, NormedSpace ℝ (ApplyDom G i)
  | none => inferInstanceAs (NormedSpace ℝ (ContinuousMultilinearMap ℝ G ℂ))
  | some s => inferInstanceAs (NormedSpace ℝ (G s))

private def cmmApplyMultilinear {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type*)
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] :
    ContinuousMultilinearMap ℝ (ApplyDom G) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ (v none : ContinuousMultilinearMap ℝ G ℂ) (fun s ↦ v (some s))
      map_update_add' := by
        intro _ v x hx hy
        rcases x with _ | s
        · have hsome (z : ApplyDom G none) (t : ι) :
              Function.update v none z (some t) = v (some t) :=
            Function.update_of_ne (by simp) z v
          have hnone (z : ApplyDom G none) :
              (Function.update v none z none : ContinuousMultilinearMap ℝ G ℂ) = z :=
            Function.update_self none z v
          change (Function.update v none (hx + hy) none : ContinuousMultilinearMap ℝ G ℂ)
              (fun t ↦ Function.update v none (hx + hy) (some t)) =
            (Function.update v none hx none : ContinuousMultilinearMap ℝ G ℂ)
              (fun t ↦ Function.update v none hx (some t)) +
            (Function.update v none hy none : ContinuousMultilinearMap ℝ G ℂ)
              (fun t ↦ Function.update v none hy (some t))
          simp_rw [hsome, hnone]
          rfl
        · have hupd (z : ApplyDom G (some s)) :
              (fun t ↦ Function.update v (some s) z (some t)) =
                Function.update (fun t ↦ v (some t)) s z := by
            funext t; by_cases ht : t = s
            · subst ht; simp
            · simp [ht]
          have hnone (z : ApplyDom G (some s)) :
              Function.update v (some s) z none = v none :=
            Function.update_of_ne (by simp) z v
          change (Function.update v (some s) (hx + hy) none)
              (fun t ↦ Function.update v (some s) (hx + hy) (some t)) =
            (Function.update v (some s) hx none)
              (fun t ↦ Function.update v (some s) hx (some t)) +
            (Function.update v (some s) hy none)
              (fun t ↦ Function.update v (some s) hy (some t))
          rw [hnone, hnone, hnone, hupd, hupd, hupd]
          exact (v none).map_update_add _ s hx hy
      map_update_smul' := by
        intro _ v x r hx
        rcases x with _ | s
        · have hsome (z : ApplyDom G none) (t : ι) :
              Function.update v none z (some t) = v (some t) :=
            Function.update_of_ne (by simp) z v
          have hnone (z : ApplyDom G none) :
              (Function.update v none z none : ContinuousMultilinearMap ℝ G ℂ) = z :=
            Function.update_self none z v
          change (Function.update v none (r • hx) none : ContinuousMultilinearMap ℝ G ℂ)
              (fun t ↦ Function.update v none (r • hx) (some t)) =
            r • ((Function.update v none hx none : ContinuousMultilinearMap ℝ G ℂ)
              (fun t ↦ Function.update v none hx (some t)))
          simp_rw [hsome, hnone]
          rfl
        · have hupd (z : ApplyDom G (some s)) :
              (fun t ↦ Function.update v (some s) z (some t)) =
                Function.update (fun t ↦ v (some t)) s z := by
            funext t; by_cases ht : t = s
            · subst ht; simp
            · simp [ht]
          have hnone (z : ApplyDom G (some s)) :
              Function.update v (some s) z none = v none :=
            Function.update_of_ne (by simp) z v
          change (Function.update v (some s) (r • hx) none)
              (fun t ↦ Function.update v (some s) (r • hx) (some t)) =
            r • ((Function.update v (some s) hx none)
              (fun t ↦ Function.update v (some s) hx (some t)))
          rw [hnone, hnone, hupd, hupd]
          exact (v none).map_update_smul _ s r hx }
    1 (fun v ↦ by
      rw [one_mul, Fintype.prod_option]
      exact (v none).le_opNorm (fun s ↦ v (some s)))

private theorem contMDiffAt_cmm_eval {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
    {ι : Type} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {F : M₀ → ContinuousMultilinearMap ℝ G ℂ} {w : ∀ i, M₀ → G i} {x₀ : M₀}
    (hF : ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, ContinuousMultilinearMap ℝ G ℂ) ∞ F x₀)
    (hw : ∀ i, ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, G i) ∞ (w i) x₀) :
    ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, ℂ) ∞ (fun y ↦ F y (fun i ↦ w i y)) x₀ := by
  classical
  let g : M₀ → ∀ i : Option ι, ApplyDom G i := fun y i ↦
    match i with
    | none => F y
    | some s => w s y
  have hpi : ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, ∀ i : Option ι, ApplyDom G i) ∞ g x₀ :=
    contMDiffAt_pi_module_iff.mpr fun i ↦
      match i with
      | none => hF
      | some s => hw s
  exact ((cmmApplyMultilinear G).contDiff (n := ∞)).comp_contMDiffAt hpi

private theorem contMDiffAt_inCoord_realPart {ℵ : MultFunc}
    (φ : SmoothComplexOneForm ℵ) (x₀ : SimpConnAlmostAbelian ℵ) :
    ContMDiffAt 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ →L[ℝ] ℝ) ∞
      (fun y ↦ (Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv φ y)).comp
        ((trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ)) x₀).symmL ℝ y)) x₀ := by
  have hdeg : ContMDiffAt 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ →L[ℝ] ℂ) ∞
      (fun y ↦ (TauCeti.SmoothForm.degreeOneEquiv φ y).comp
        ((trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ)) x₀).symmL ℝ y)) x₀ := by
    refine ((contMDiffAt_hom_bundle _).mp
      ((TauCeti.SmoothForm.degreeOneEquiv φ).contMDiff x₀)).2.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ContinuousLinearMap.ext fun v₀ ↦ ?_)
    simp [inCoordinates, ContinuousLinearMap.inCoordinates,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization]
  let post := ContinuousLinearMap.compL ℝ (AAE ℵ) ℂ ℝ Complex.reCLM
  exact ((post.contDiff (n := ∞)).comp_contMDiffAt hdeg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ContinuousLinearMap.ext fun v₀ ↦ rfl)

private theorem contMDiff_frameTensorCoeff {ℵ : MultFunc} {m n p q : ℕ}
    (T : MixedTensorField (AAE ℵ) (SimpConnAlmostAbelian ℵ) m n p q)
    (φ : FrameIdx ℵ → SmoothComplexOneForm ℵ)
    (V : FrameIdx ℵ → ∀ x : SimpConnAlmostAbelian ℵ, AATS ℵ x)
    (hV : ∀ j, ContMDiff 𝓘(ℂ, AAE ℵ) 𝓘(ℂ, AAE ℵ) ω (fun x ↦ tangentToModel (V j x)))
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ)
    (arg : ∀ x : SimpConnAlmostAbelian ℵ,
      ∀ s, TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s)
    (harg_inl : ∀ x i, arg x (Sum.inl i) =
      Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (φ (idxI i)) x))
    (harg_inr_inl : ∀ x k, arg x (Sum.inr (Sum.inl k)) =
      Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (φ (idxK k)) x))
    (harg_inr_inr_inl : ∀ x j, arg x (Sum.inr (Sum.inr (Sum.inl j))) = V (idxJ j) x)
    (harg_inr_inr_inr : ∀ x ℓ, arg x (Sum.inr (Sum.inr (Sum.inr ℓ))) = V (idxL ℓ) x) :
    ContMDiff 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, ℂ) ∞ (fun x ↦ T.eval x (arg x)) := by
  intro x₀
  let e := trivializationAt (AAE ℵ) (TangentSpace 𝓘(ℝ, AAE ℵ)) x₀
  let w : ∀ s : TensorSlotIdx m p n q,
      SimpConnAlmostAbelian ℵ → TensorModelSlotSpace (AAE ℵ) m p n q s := fun s y ↦
    match s with
    | Sum.inl i =>
      (Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (φ (idxI i)) y)).comp (e.symmL ℝ y)
    | Sum.inr (Sum.inl k) =>
      (Complex.reCLM.comp (TauCeti.SmoothForm.degreeOneEquiv (φ (idxK k)) y)).comp (e.symmL ℝ y)
    | Sum.inr (Sum.inr (Sum.inl j)) => tangentToModel (V (idxJ j) y)
    | Sum.inr (Sum.inr (Sum.inr ℓ)) => tangentToModel (V (idxL ℓ) y)
  have hw : ∀ s, ContMDiffAt 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, TensorModelSlotSpace (AAE ℵ) m p n q s) ∞
      (w s) x₀ := by
    rintro (i | k | j | ℓ)
    · exact contMDiffAt_inCoord_realPart (φ (idxI i)) x₀
    · exact contMDiffAt_inCoord_realPart (φ (idxK k)) x₀
    · exact (((contMDiff_iff_contDiff.mp (hV (idxJ j))).restrict_scalars ℝ).of_le
        le_top).contMDiff x₀
    · exact (((contMDiff_iff_contDiff.mp (hV (idxL ℓ))).restrict_scalars ℝ).of_le
        le_top).contMDiff x₀
  refine (contMDiffAt_cmm_eval (T.smooth' x₀) hw).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [MixedTensorField.eval_def]
  dsimp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg (T.toFun y) (funext fun s ↦ ?_)
  rcases s with i | k | j | ℓ
  · rw [harg_inl y i, slotTrivMap_inl]
    ext v
    dsimp only [w]
    simp only [ContinuousLinearMap.comp_apply]
    rw [aa_symmL_eq_id, aa_clmAt_eq_id, modelToTangent_tangentToModel]
  · rw [harg_inr_inl y k, slotTrivMap_inr_inl]
    ext v
    dsimp only [w]
    simp only [ContinuousLinearMap.comp_apply]
    rw [aa_symmL_eq_id, aa_clmAt_eq_id, modelToTangent_tangentToModel]
  · rw [harg_inr_inr_inl y j, slotTrivMap_inr_inr_inl]
    dsimp only [w]
    rw [aa_symmL_eq_id, modelToTangent_tangentToModel]
  · rw [harg_inr_inr_inr y ℓ, slotTrivMap_inr_inr_inr]
    dsimp only [w]
    rw [aa_symmL_eq_id, modelToTangent_tangentToModel]

/-- Smooth scalar coefficient function
$T^{i_1,\dots,i_m,k_1,\dots,k_p}_{j_1,\dots,j_n,\ell_1,\dots,\ell_q}$ of `T` in the left-invariant
frame (`project_B-AMS.tex`, Corollary 3.5). -/
def leftTensorCoeff (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) : SmoothComplexMap ℵ :=
  ⟨fun x ↦ T.eval x (leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x),
    contMDiff_frameTensorCoeff T (leftHoloCoframe ℵ) (leftHoloFrame ℵ)
      (contMDiff_leftHoloFrame_coord_complex ℵ) idxI idxK idxJ idxL
      (leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL)
      (fun x i ↦ by rw [leftFrameTensorArg_inl, realPartLeftHoloCoframe_def])
      (fun x k ↦ by rw [leftFrameTensorArg_inr_inl, realPartLeftHoloCoframe_def])
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)⟩

@[simp, grind =]
theorem leftTensorCoeff_apply (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) (x : SimpConnAlmostAbelian ℵ) :
    leftTensorCoeff ℵ m n p q T idxI idxK idxJ idxL x =
      T.eval x (leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x) := by rfl

/-- Smooth scalar coefficient function of `T` in the right-invariant frame. -/
def rightTensorCoeff (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) : SmoothComplexMap ℵ :=
  ⟨fun x ↦ T.eval x (rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x),
    contMDiff_frameTensorCoeff T (rightHoloCoframe ℵ) (rightHoloFrame ℵ)
      (contMDiff_rightHoloFrame_coord_complex ℵ) idxI idxK idxJ idxL
      (rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL)
      (fun x i ↦ by rw [rightFrameTensorArg_inl, realPartRightHoloCoframe_def])
      (fun x k ↦ by rw [rightFrameTensorArg_inr_inl, realPartRightHoloCoframe_def])
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)⟩

@[simp, grind =]
theorem rightTensorCoeff_apply (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q)
    (idxI : Fin m → FrameIdx ℵ) (idxK : Fin p → FrameIdx ℵ)
    (idxJ : Fin n → FrameIdx ℵ) (idxL : Fin q → FrameIdx ℵ) (x : SimpConnAlmostAbelian ℵ) :
    rightTensorCoeff ℵ m n p q T idxI idxK idxJ idxL x =
      T.eval x (rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL x) := by rfl

end SmoothCoeff

/-! ### 2. Corollary 3.5: Global left- and right-invariant frame expansion and uniqueness -/

section Cor35

private def tensorIdxEquiv (m p n q : ℕ) (α : Type*) :
    (TensorSlotIdx m p n q → α) ≃
      (Fin m → α) × (Fin p → α) × (Fin n → α) × (Fin q → α) where
  toFun f := (fun i ↦ f (Sum.inl i), fun k ↦ f (Sum.inr (Sum.inl k)),
    fun j ↦ f (Sum.inr (Sum.inr (Sum.inl j))), fun ℓ ↦ f (Sum.inr (Sum.inr (Sum.inr ℓ))))
  invFun t s := s.casesOn t.1 (fun s' ↦ s'.casesOn t.2.1 (fun s'' ↦ s''.casesOn t.2.2.1 t.2.2.2))
  left_inv f := funext fun s ↦ by rcases s with _ | _ | _ | _ <;> rfl
  right_inv _ := rfl

private def piProdBoolEquiv {ι α : Type*} :
    (ι → α × Bool) ≃ (ι → α) × (ι → Bool) where
  toFun f := (fun s ↦ (f s).1, fun s ↦ (f s).2)
  invFun t s := (t.1 s, t.2 s)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cmm_eval_if_smul {ι : Type*} [DecidableEq ι]
    {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, TopologicalSpace (F i)] (f : ContinuousMultilinearMap ℝ F ℂ)
    (c : ι → ℝ) (u : ∀ i, F i) (S : Finset ι) :
    f (fun i ↦ if i ∈ S then c i • u i else u i) = (∏ i ∈ S, (c i : ℂ)) * f u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hupd : (fun i ↦ if i ∈ insert a S then c i • u i else u i) =
        Function.update (fun i ↦ if i ∈ S then c i • u i else u i) a (c a • u a) := by
      funext i; by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    have hu : (fun i ↦ if i ∈ S then c i • u i else u i) a = u a := by simp [ha]
    have hupd' : Function.update (fun i ↦ if i ∈ S then c i • u i else u i) a (c a • u a) =
        Function.update (fun i ↦ if i ∈ S then c i • u i else u i) a
          (c a • (fun i ↦ if i ∈ S then c i • u i else u i) a) := by
      rw [hu]
    rw [hupd, hupd', f.map_update_smul, Function.update_eq_self, ih, Finset.prod_insert ha,
      Complex.real_smul]
    ring

private def slotJ {ℵ : MultFunc} {m p n q : ℕ} (x : SimpConnAlmostAbelian ℵ)
    (s : TensorSlotIdx m p n q)
    (u : TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s) :
    TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s :=
  match s, u with
  | Sum.inl _, α => dualAlmostComplex x α
  | Sum.inr (Sum.inl _), α => dualAlmostComplex x α
  | Sum.inr (Sum.inr (Sum.inl _)), v => almostComplexStruct ℵ x v
  | Sum.inr (Sum.inr (Sum.inr _)), v => almostComplexStruct ℵ x v

private def slotPhase (m p n q : ℕ) (s : TensorSlotIdx m p n q) : ℂ :=
  match s with
  | Sum.inl _ => Complex.I
  | Sum.inr (Sum.inl _) => -Complex.I
  | Sum.inr (Sum.inr (Sum.inl _)) => Complex.I
  | Sum.inr (Sum.inr (Sum.inr _)) => -Complex.I

private theorem eval_if_mem_slotJ {ℵ : MultFunc} {m n p q : ℕ}
    (T : MixedTensorField (AAE ℵ) (SimpConnAlmostAbelian ℵ) m n p q)
    (x : SimpConnAlmostAbelian ℵ)
    (u : ∀ s, TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s)
    (S : Finset (TensorSlotIdx m p n q)) :
    T.eval x (fun s ↦ if s ∈ S then slotJ x s (u s) else u s) =
      (∏ s ∈ S, slotPhase m p n q s) * T.eval x u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s₀ S hs₀ ih =>
    let v : ∀ s, TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s :=
      fun s ↦ if s ∈ S then slotJ x s (u s) else u s
    have hv₀ : v s₀ = u s₀ := by simp [v, hs₀]
    have hupd : (fun s ↦ if s ∈ insert s₀ S then slotJ x s (u s) else u s) =
        Function.update v s₀ (slotJ x s₀ (v s₀)) := by
      funext s; by_cases hs : s = s₀
      · subst hs; simp [hv₀]
      · simp [v, hs]
    rw [hupd]
    have hstep : T.eval x (Function.update v s₀ (slotJ x s₀ (v s₀))) =
        slotPhase m p n q s₀ * T.eval x v := by
      rcases s₀ with i | k | j | ℓ
      · exact T.eval_J_holoVec x i v
      · exact T.eval_J_antiVec x k v
      · change T.eval x (Function.update v (Sum.inr (Sum.inr (Sum.inl j)))
            (almostComplexStruct ℵ x (v (Sum.inr (Sum.inr (Sum.inl j)))))) =
          Complex.I * T.eval x v
        rw [← ofComplexManifold_aa]; exact T.eval_J_holoCovec x j v
      · change T.eval x (Function.update v (Sum.inr (Sum.inr (Sum.inr ℓ)))
            (almostComplexStruct ℵ x (v (Sum.inr (Sum.inr (Sum.inr ℓ)))))) =
          -Complex.I * T.eval x v
        rw [← ofComplexManifold_aa]; exact T.eval_J_antiCovec x ℓ v
    rw [hstep, ih, Finset.prod_insert hs₀]
    ring

private theorem eval_eq_sum_frame_aux {ℵ : MultFunc} {m n p q : ℕ}
    (T : MixedTensorField (AAE ℵ) (SimpConnAlmostAbelian ℵ) m n p q)
    (x : SimpConnAlmostAbelian ℵ)
    (arg : ∀ s, TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s)
    (cov : FrameIdx ℵ → AATS ℵ x →L[ℝ] ℝ)
    (vec : FrameIdx ℵ → AATS ℵ x)
    (φ ψ : FrameIdx ℵ → SmoothComplexOneForm ℵ)
    (hψ : ∀ r w, (ψ r).1 x ![w] = conj ((φ r).1 x ![w]))
    (hcov : ∀ α : AATS ℵ x →L[ℝ] ℝ, α = ∑ r : FrameIdx ℵ,
      ((holoVecPair x (vec r) α).re • cov r +
        (holoVecPair x (vec r) α).im • dualAlmostComplex x (cov r)))
    (hvec : ∀ v : AATS ℵ x, v = ∑ r : FrameIdx ℵ,
      (((φ r).1 x ![v]).re • vec r +
        ((φ r).1 x ![v]).im • almostComplexStruct ℵ x (vec r))) :
    T.eval x arg =
      ∑ idxI : Fin m → FrameIdx ℵ, ∑ idxK : Fin p → FrameIdx ℵ,
        ∑ idxJ : Fin n → FrameIdx ℵ, ∑ idxL : Fin q → FrameIdx ℵ,
          T.eval x (fun s ↦ s.casesOn
            (motive := fun s ↦ TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s)
            (fun r ↦ cov (idxI r)) (fun s' ↦ s'.casesOn (fun r ↦ cov (idxK r))
              (fun s'' ↦ s''.casesOn (fun r ↦ vec (idxJ r)) (fun r ↦ vec (idxL r))))) *
            ((∏ r : Fin m, holoVecPair x (vec (idxI r)) (arg (Sum.inl r))) *
             (∏ r : Fin p, antiHoloVecPair x (vec (idxK r)) (arg (Sum.inr (Sum.inl r)))) *
             (∏ r : Fin n, (φ (idxJ r)).1 x ![arg (Sum.inr (Sum.inr (Sum.inl r)))]) *
             (∏ r : Fin q, (ψ (idxL r)).1 x ![arg (Sum.inr (Sum.inr (Sum.inr r)))])) := by
  let slotBase (s : TensorSlotIdx m p n q) (r : FrameIdx ℵ) :
      TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s :=
    match s with
    | Sum.inl _ => cov r
    | Sum.inr (Sum.inl _) => cov r
    | Sum.inr (Sum.inr (Sum.inl _)) => vec r
    | Sum.inr (Sum.inr (Sum.inr _)) => vec r
  let slotCoeff (s : TensorSlotIdx m p n q) (r : FrameIdx ℵ) : ℂ :=
    match s with
    | Sum.inl i => holoVecPair x (vec r) (arg (Sum.inl i))
    | Sum.inr (Sum.inl k) => holoVecPair x (vec r) (arg (Sum.inr (Sum.inl k)))
    | Sum.inr (Sum.inr (Sum.inl j)) => (φ r).1 x ![arg (Sum.inr (Sum.inr (Sum.inl j)))]
    | Sum.inr (Sum.inr (Sum.inr ℓ)) => (φ r).1 x ![arg (Sum.inr (Sum.inr (Sum.inr ℓ)))]
  let term (s : TensorSlotIdx m p n q) (rb : FrameIdx ℵ × Bool) :
      TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s :=
    (if rb.2 then (slotCoeff s rb.1).im else (slotCoeff s rb.1).re) •
      (if rb.2 then slotJ x s (slotBase s rb.1) else slotBase s rb.1)
  have harg_eq : arg = fun s ↦ ∑ rb : FrameIdx ℵ × Bool, term s rb := by
    funext s
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, term, Bool.false_eq_true, ↓reduceIte]
    rcases s with i | k | j | ℓ
    · refine (hcov (arg (Sum.inl i))).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      dsimp only [slotCoeff, slotBase, slotJ]; rw [add_comm]
    · refine (hcov (arg (Sum.inr (Sum.inl k)))).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      dsimp only [slotCoeff, slotBase, slotJ]; rw [add_comm]
    · refine (hvec (arg (Sum.inr (Sum.inr (Sum.inl j))))).trans
        (Finset.sum_congr rfl fun r _ ↦ ?_)
      dsimp only [slotCoeff, slotBase, slotJ]; rw [add_comm]
    · refine (hvec (arg (Sum.inr (Sum.inr (Sum.inr ℓ))))).trans
        (Finset.sum_congr rfl fun r _ ↦ ?_)
      dsimp only [slotCoeff, slotBase, slotJ]; rw [add_comm]
  have hsum := congrArg (T.toFun x) harg_eq
  rw [ContinuousMultilinearMap.map_sum (T.toFun x) term, ← MixedTensorField.eval_def] at hsum
  change T.eval x arg = ∑ p_rb : TensorSlotIdx m p n q → FrameIdx ℵ × Bool,
    (T.toFun x) (fun s ↦ term s (p_rb s)) at hsum
  have hterm_eq : ∀ p_rb : TensorSlotIdx m p n q → FrameIdx ℵ × Bool,
      (T.toFun x) (fun s ↦ term s (p_rb s)) =
        (∏ s : TensorSlotIdx m p n q,
          (if (p_rb s).2 then ((slotCoeff s (p_rb s).1).im : ℂ) * slotPhase m p n q s
            else ((slotCoeff s (p_rb s).1).re : ℂ))) *
          T.eval x (fun s ↦ slotBase s (p_rb s).1) := by
    intro p_rb
    have h1 := cmm_eval_if_smul (T.toFun x)
      (fun s ↦ if (p_rb s).2 then (slotCoeff s (p_rb s).1).im else (slotCoeff s (p_rb s).1).re)
      (fun s ↦ if (p_rb s).2 then slotJ x s (slotBase s (p_rb s).1) else slotBase s (p_rb s).1)
      Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte] at h1
    let S : Finset (TensorSlotIdx m p n q) := Finset.univ.filter (fun s ↦ (p_rb s).2 = true)
    have h2 :
        (fun s ↦ if (p_rb s).2 then slotJ x s (slotBase s (p_rb s).1) else slotBase s (p_rb s).1) =
        fun s ↦ if s ∈ S then slotJ x s (slotBase s (p_rb s).1) else slotBase s (p_rb s).1 := by
      funext s; simp [S]
    have hJ := eval_if_mem_slotJ T x (fun s ↦ slotBase s (p_rb s).1) S
    rw [← h2] at hJ
    change (T.toFun x) (fun s ↦ term s (p_rb s)) = _
    dsimp only [term]
    rw [h1, MixedTensorField.toFun_apply, hJ]
    have hS : (∏ s ∈ S, slotPhase m p n q s) =
        ∏ s : TensorSlotIdx m p n q, if (p_rb s).2 then slotPhase m p n q s else 1 := by
      rw [← Finset.prod_filter (p := fun s ↦ (p_rb s).2 = true) (f := fun s ↦ slotPhase m p n q s)]
    rw [hS, ← mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (· * T.eval x (fun s ↦ slotBase s (p_rb s).1))
      (Finset.prod_congr rfl fun s _ ↦ ?_)
    cases (p_rb s).2 <;> simp
  simp_rw [hterm_eq] at hsum
  rw [hsum, Fintype.sum_equiv (piProdBoolEquiv (ι := TensorSlotIdx m p n q) (α := FrameIdx ℵ))
    (fun p_rb ↦
      (∏ s : TensorSlotIdx m p n q,
        (if (p_rb s).2 then ((slotCoeff s (p_rb s).1).im : ℂ) * slotPhase m p n q s
          else ((slotCoeff s (p_rb s).1).re : ℂ))) *
        T.eval x (fun s ↦ slotBase s (p_rb s).1))
    (fun q_pair ↦
      (∏ s : TensorSlotIdx m p n q,
        (if q_pair.2 s then ((slotCoeff s (q_pair.1 s)).im : ℂ) * slotPhase m p n q s
          else ((slotCoeff s (q_pair.1 s)).re : ℂ))) *
        T.eval x (fun s ↦ slotBase s (q_pair.1 s))) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hinner (idx : TensorSlotIdx m p n q → FrameIdx ℵ) :
      (∑ b : TensorSlotIdx m p n q → Bool,
        (∏ s : TensorSlotIdx m p n q,
          (if b s then ((slotCoeff s (idx s)).im : ℂ) * slotPhase m p n q s
            else ((slotCoeff s (idx s)).re : ℂ))) *
          T.eval x (fun s ↦ slotBase s (idx s))) =
      T.eval x (fun s ↦ slotBase s (idx s)) *
        (∏ s : TensorSlotIdx m p n q,
          (((slotCoeff s (idx s)).re : ℂ) +
            ((slotCoeff s (idx s)).im : ℂ) * slotPhase m p n q s)) := by
    rw [← Finset.sum_mul, mul_comm]
    refine congrArg (T.eval x (fun s ↦ slotBase s (idx s)) * ·) ?_
    have hp := Finset.prod_univ_sum (fun _ : TensorSlotIdx m p n q ↦ (Finset.univ : Finset Bool))
      (fun s bi ↦ if bi then ((slotCoeff s (idx s)).im : ℂ) * slotPhase m p n q s
        else ((slotCoeff s (idx s)).re : ℂ))
    rw [Fintype.piFinset_univ] at hp
    rw [← hp]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_comm _ _
  simp_rw [hinner]
  have hreidx :
      ∀ idx : TensorSlotIdx m p n q → FrameIdx ℵ,
        T.eval x (fun s ↦ slotBase s (idx s)) *
          (∏ s : TensorSlotIdx m p n q,
            (((slotCoeff s (idx s)).re : ℂ) +
              ((slotCoeff s (idx s)).im : ℂ) * slotPhase m p n q s)) =
        let t := tensorIdxEquiv m p n q (FrameIdx ℵ) idx
        T.eval x (fun s ↦ s.casesOn
          (motive := fun s ↦ TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s)
          (fun r ↦ cov (t.1 r)) (fun s' ↦ s'.casesOn (fun r ↦ cov (t.2.1 r))
            (fun s'' ↦ s''.casesOn (fun r ↦ vec (t.2.2.1 r)) (fun r ↦ vec (t.2.2.2 r))))) *
          ((∏ r : Fin m, holoVecPair x (vec (t.1 r)) (arg (Sum.inl r))) *
           (∏ r : Fin p, antiHoloVecPair x (vec (t.2.1 r)) (arg (Sum.inr (Sum.inl r)))) *
           (∏ r : Fin n, (φ (t.2.2.1 r)).1 x ![arg (Sum.inr (Sum.inr (Sum.inl r)))]) *
           (∏ r : Fin q, (ψ (t.2.2.2 r)).1 x ![arg (Sum.inr (Sum.inr (Sum.inr r)))])) := by
    intro idx
    have hbase : (fun s ↦ slotBase s (idx s)) =
        (fun s ↦ s.casesOn
          (motive := fun s ↦ TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s)
          (fun r ↦ cov (idx (Sum.inl r)))
          (fun s' ↦ s'.casesOn (fun r ↦ cov (idx (Sum.inr (Sum.inl r))))
            (fun s'' ↦ s''.casesOn (fun r ↦ vec (idx (Sum.inr (Sum.inr (Sum.inl r)))))
              (fun r ↦ vec (idx (Sum.inr (Sum.inr (Sum.inr r)))))))) :=
      funext fun s ↦ by rcases s with _ | _ | _ | _ <;> rfl
    have hprod :
        (∏ s : TensorSlotIdx m p n q,
          (((slotCoeff s (idx s)).re : ℂ) +
            ((slotCoeff s (idx s)).im : ℂ) * slotPhase m p n q s)) =
        (∏ r : Fin m, holoVecPair x (vec (idx (Sum.inl r))) (arg (Sum.inl r))) *
        (∏ r : Fin p, antiHoloVecPair x (vec (idx (Sum.inr (Sum.inl r))))
          (arg (Sum.inr (Sum.inl r)))) *
        (∏ r : Fin n, (φ (idx (Sum.inr (Sum.inr (Sum.inl r))))).1 x
          ![arg (Sum.inr (Sum.inr (Sum.inl r)))]) *
        (∏ r : Fin q, (ψ (idx (Sum.inr (Sum.inr (Sum.inr r))))).1 x
          ![arg (Sum.inr (Sum.inr (Sum.inr r)))]) := by
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
        ← mul_assoc, ← mul_assoc]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun r _ ↦ ?_) (Finset.prod_congr rfl fun r _ ↦ ?_))
        (Finset.prod_congr rfl fun r _ ↦ ?_)) (Finset.prod_congr rfl fun r _ ↦ ?_)
      · simpa [slotCoeff, slotPhase, mul_comm] using
          Complex.re_add_im (holoVecPair x (vec (idx (Sum.inl r))) (arg (Sum.inl r)))
      · rw [← conj_holoVecPair]
        apply Complex.ext <;> simp [slotCoeff, slotPhase, -conj_holoVecPair]
      · simpa [slotCoeff, slotPhase, mul_comm] using
          Complex.re_add_im ((φ (idx (Sum.inr (Sum.inr (Sum.inl r))))).1 x
            ![arg (Sum.inr (Sum.inr (Sum.inl r)))])
      · rw [hψ]
        apply Complex.ext <;> simp [slotCoeff, slotPhase]
    rw [hbase, hprod]
    rfl
  simp_rw [hreidx]
  rw [Fintype.sum_equiv (tensorIdxEquiv m p n q (FrameIdx ℵ)) _
    (fun t ↦
      T.eval x (fun s ↦ s.casesOn
        (motive := fun s ↦ TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q x s)
        (fun r ↦ cov (t.1 r)) (fun s' ↦ s'.casesOn (fun r ↦ cov (t.2.1 r))
          (fun s'' ↦ s''.casesOn (fun r ↦ vec (t.2.2.1 r)) (fun r ↦ vec (t.2.2.2 r))))) *
        ((∏ r : Fin m, holoVecPair x (vec (t.1 r)) (arg (Sum.inl r))) *
         (∏ r : Fin p, antiHoloVecPair x (vec (t.2.1 r)) (arg (Sum.inr (Sum.inl r)))) *
         (∏ r : Fin n, (φ (t.2.2.1 r)).1 x ![arg (Sum.inr (Sum.inr (Sum.inl r)))]) *
         (∏ r : Fin q, (ψ (t.2.2.2 r)).1 x ![arg (Sum.inr (Sum.inr (Sum.inr r)))])))
    (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]

/-- Corollary 3.5 (`project_B-AMS.tex`, lines 441–448), left-invariant frame
expansion: every smooth `(m, n; p, q)`-tensor field `T` expands globally in `leftFrameTensorBasis`
with smooth scalar coefficients `leftTensorCoeff ℵ m n p q T`. -/
theorem eq_sum_leftFrameTensorBasis (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q) :
    T = ∑ idxI : Fin m → FrameIdx ℵ, ∑ idxK : Fin p → FrameIdx ℵ,
      ∑ idxJ : Fin n → FrameIdx ℵ, ∑ idxL : Fin q → FrameIdx ℵ,
        smoothScalarSMul (leftTensorCoeff ℵ m n p q T idxI idxK idxJ idxL)
          (leftFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL) := by
  apply MixedTensorField.ext_eval
  intro x arg
  rw [eval_eq_sum_frame_aux T x arg (fun r ↦ realPartLeftHoloCoframe ℵ r x)
      (fun r ↦ leftHoloFrame ℵ r x) (leftHoloCoframe ℵ) (leftAntiHoloCoframe ℵ)
      (fun r w ↦ leftAntiHoloCoframe_apply ℵ r x ![w])
      (covec_eq_sum_realPartLeftHoloCoframe ℵ x) (vec_eq_sum_leftHoloFrame ℵ x)]
  simp only [MixedTensorField.sum_eval, smoothScalarSMul_eval, leftTensorCoeff_apply,
    leftFrameTensorBasis_eval]
  refine Finset.sum_congr rfl fun idxI _ ↦ Finset.sum_congr rfl fun idxK _ ↦
    Finset.sum_congr rfl fun idxJ _ ↦ Finset.sum_congr rfl fun idxL _ ↦ ?_
  congr 2
  funext s
  rcases s with i | k | j | ℓ <;> simp

/-- Uniqueness of the left-invariant tensor frame expansion in Corollary 3.5. -/
theorem existsUnique_leftFrameTensorBasis_expansion (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q) :
    ∃! c : (Fin m → FrameIdx ℵ) → (Fin p → FrameIdx ℵ) →
           (Fin n → FrameIdx ℵ) → (Fin q → FrameIdx ℵ) → SmoothComplexMap ℵ,
      T = ∑ idxI : Fin m → FrameIdx ℵ, ∑ idxK : Fin p → FrameIdx ℵ,
        ∑ idxJ : Fin n → FrameIdx ℵ, ∑ idxL : Fin q → FrameIdx ℵ,
          smoothScalarSMul (c idxI idxK idxJ idxL)
            (leftFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL) := by
  refine ⟨leftTensorCoeff ℵ m n p q T, eq_sum_leftFrameTensorBasis ℵ m n p q T, ?_⟩
  intro c hc
  funext idxI' idxK' idxJ' idxL'
  ext x
  have heval := congrArg (fun S : MixedTensorField _ _ m n p q ↦
    S.eval x (leftFrameTensorArg ℵ m n p q idxI' idxK' idxJ' idxL' x)) hc.symm
  simp only [MixedTensorField.sum_eval, smoothScalarSMul_eval,
    leftFrameTensorBasis_eval_dual] at heval
  rw [Finset.sum_eq_single idxI' (fun idxI _ hne ↦ Finset.sum_eq_zero fun idxK _ ↦
      Finset.sum_eq_zero fun idxJ _ ↦ Finset.sum_eq_zero fun idxL _ ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single idxK' (fun idxK _ hne ↦ Finset.sum_eq_zero fun idxJ _ ↦
      Finset.sum_eq_zero fun idxL _ ↦ by simp [hne]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single idxJ' (fun idxJ _ hne ↦ Finset.sum_eq_zero fun idxL _ ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single idxL' (fun idxL _ hne ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)] at heval
  simp only [and_self, ↓reduceIte, mul_one] at heval
  rw [leftTensorCoeff_apply]
  exact heval

/-- Corollary 3.5 (`project_B-AMS.tex`, lines 440–448), right-invariant frame
expansion: every smooth `(m, n; p, q)`-tensor field `T` expands globally in `rightFrameTensorBasis`
with smooth scalar coefficients `rightTensorCoeff ℵ m n p q T`. -/
theorem eq_sum_rightFrameTensorBasis (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q) :
    T = ∑ idxI : Fin m → FrameIdx ℵ, ∑ idxK : Fin p → FrameIdx ℵ,
      ∑ idxJ : Fin n → FrameIdx ℵ, ∑ idxL : Fin q → FrameIdx ℵ,
        smoothScalarSMul (rightTensorCoeff ℵ m n p q T idxI idxK idxJ idxL)
          (rightFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL) := by
  apply MixedTensorField.ext_eval
  intro x arg
  rw [eval_eq_sum_frame_aux T x arg (fun r ↦ realPartRightHoloCoframe ℵ r x)
      (fun r ↦ rightHoloFrame ℵ r x) (rightHoloCoframe ℵ) (rightAntiHoloCoframe ℵ)
      (fun r w ↦ rightAntiHoloCoframe_apply ℵ r x ![w])
      (covec_eq_sum_realPartRightHoloCoframe ℵ x) (vec_eq_sum_rightHoloFrame ℵ x)]
  simp only [MixedTensorField.sum_eval, smoothScalarSMul_eval, rightTensorCoeff_apply,
    rightFrameTensorBasis_eval]
  refine Finset.sum_congr rfl fun idxI _ ↦ Finset.sum_congr rfl fun idxK _ ↦
    Finset.sum_congr rfl fun idxJ _ ↦ Finset.sum_congr rfl fun idxL _ ↦ ?_
  congr 2
  funext s
  rcases s with i | k | j | ℓ <;> simp

/-- Uniqueness of the right-invariant tensor frame expansion in Corollary 3.5. -/
theorem existsUnique_rightFrameTensorBasis_expansion (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q) :
    ∃! c : (Fin m → FrameIdx ℵ) → (Fin p → FrameIdx ℵ) →
           (Fin n → FrameIdx ℵ) → (Fin q → FrameIdx ℵ) → SmoothComplexMap ℵ,
      T = ∑ idxI : Fin m → FrameIdx ℵ, ∑ idxK : Fin p → FrameIdx ℵ,
        ∑ idxJ : Fin n → FrameIdx ℵ, ∑ idxL : Fin q → FrameIdx ℵ,
          smoothScalarSMul (c idxI idxK idxJ idxL)
            (rightFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL) := by
  refine ⟨rightTensorCoeff ℵ m n p q T, eq_sum_rightFrameTensorBasis ℵ m n p q T, ?_⟩
  intro c hc
  funext idxI' idxK' idxJ' idxL'
  ext x
  have heval := congrArg (fun S : MixedTensorField _ _ m n p q ↦
    S.eval x (rightFrameTensorArg ℵ m n p q idxI' idxK' idxJ' idxL' x)) hc.symm
  simp only [MixedTensorField.sum_eval, smoothScalarSMul_eval,
    rightFrameTensorBasis_eval_dual] at heval
  rw [Finset.sum_eq_single idxI' (fun idxI _ hne ↦ Finset.sum_eq_zero fun idxK _ ↦
      Finset.sum_eq_zero fun idxJ _ ↦ Finset.sum_eq_zero fun idxL _ ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single idxK' (fun idxK _ hne ↦ Finset.sum_eq_zero fun idxJ _ ↦
      Finset.sum_eq_zero fun idxL _ ↦ by simp [hne]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single idxJ' (fun idxJ _ hne ↦ Finset.sum_eq_zero fun idxL _ ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single idxL' (fun idxL _ hne ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)] at heval
  simp only [and_self, ↓reduceIte, mul_one] at heval
  rw [rightTensorCoeff_apply]
  exact heval

end Cor35

/-! ### 3. Proposition 3.6: Constant-coefficient classification of invariant tensor fields -/

section Prop36

private theorem realPartLeftHoloCoframe_comp_symm_mulLeft (ℵ : MultFunc) (r : FrameIdx ℵ)
    (g : SimpConnAlmostAbelian ℵ) {hle} :
    (realPartLeftHoloCoframe ℵ r 1).comp
        ((isLocalDiffeomorph_mulLeft (E := AAE ℵ) g).restrictScalars ℝ
          |>.mfderivToContinuousLinearEquiv hle 1).symm.toContinuousLinearMap =
      realPartLeftHoloCoframe ℵ r (g * 1) := by
  let hfR := (isLocalDiffeomorph_mulLeft (E := AAE ℵ) g).restrictScalars ℝ
  let df := hfR.mfderivToContinuousLinearEquiv hle 1
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    realPartLeftHoloCoframe_apply]
  have hL := congrArg (fun φ : SmoothComplexOneForm ℵ ↦ φ.1 1 ![df.symm w])
    (isLeftInvariant_leftHoloCoframe ℵ r g)
  rw [TauCeti.SmoothForm.mpullback_apply] at hL
  have hvec : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ) (g * ·) 1 ((![df.symm w]) i)) = ![w] := by
    funext i; fin_cases i
    change mfderiv 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ) (g * ·) 1 (df.symm w) = w
    rw [← mfderivEquiv_apply (hle := hle) hfR 1 (df.symm w), df.apply_symm_apply]
  rw [hvec] at hL
  exact congrArg Complex.re hL.symm

private theorem realPartRightHoloCoframe_comp_symm_mulRight (ℵ : MultFunc) (r : FrameIdx ℵ)
    (g : SimpConnAlmostAbelian ℵ) {hle} :
    (realPartRightHoloCoframe ℵ r 1).comp
        ((isLocalDiffeomorph_mulRight (E := AAE ℵ) g).restrictScalars ℝ
          |>.mfderivToContinuousLinearEquiv hle 1).symm.toContinuousLinearMap =
      realPartRightHoloCoframe ℵ r (1 * g) := by
  let hfR := (isLocalDiffeomorph_mulRight (E := AAE ℵ) g).restrictScalars ℝ
  let df := hfR.mfderivToContinuousLinearEquiv hle 1
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    realPartRightHoloCoframe_apply]
  have hR := congrArg (fun φ : SmoothComplexOneForm ℵ ↦ φ.1 1 ![df.symm w])
    (mpullback_mul_right_rightHoloCoframe ℵ r g)
  rw [TauCeti.SmoothForm.mpullback_apply] at hR
  have hvec : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ) (· * g) 1 ((![df.symm w]) i)) = ![w] := by
    funext i; fin_cases i
    change mfderiv 𝓘(ℝ, AAE ℵ) 𝓘(ℝ, AAE ℵ) (· * g) 1 (df.symm w) = w
    rw [← mfderivEquiv_apply (hle := hle) hfR 1 (df.symm w), df.apply_symm_apply]
  rw [hvec] at hR
  exact congrArg Complex.re hR.symm

/-- Proposition 3.6 (`project_B-AMS.tex`, lines 452–465):
a smooth mixed `(m, n; p, q)`-tensor field `T` on `SimpConnAlmostAbelian ℵ` is left-invariant
if and only if its left-invariant frame coefficients `leftTensorCoeff ℵ m n p q T` are constant. -/
theorem isLeftInvariant_iff_const_leftTensorCoeff (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q) :
    T.IsLeftInvariant ↔
      ∃ C : (Fin m → FrameIdx ℵ) → (Fin p → FrameIdx ℵ) →
            (Fin n → FrameIdx ℵ) → (Fin q → FrameIdx ℵ) → ℂ,
        ∀ idxI idxK idxJ idxL x,
          leftTensorCoeff ℵ m n p q T idxI idxK idxJ idxL x = C idxI idxK idxJ idxL := by
  rw [MixedTensorField.isLeftInvariant_iff]
  constructor
  · intro hinv
    refine ⟨fun idxI idxK idxJ idxL ↦ leftTensorCoeff ℵ m n p q T idxI idxK idxJ idxL 1,
      fun idxI idxK idxJ idxL g ↦ ?_⟩
    have hp := congrArg (fun S : MixedTensorField _ _ m n p q ↦
      S.eval 1 (leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL 1)) (hinv g)
    rw [MixedTensorField.mpullback_eval] at hp
    have harg : (fun s : TensorSlotIdx m p n q ↦
        let df := ((isLocalDiffeomorph_mulLeft (E := AAE ℵ) g).restrictScalars ℝ
          |>.mfderivToContinuousLinearEquiv (by simp) 1)
        s.casesOn
          (motive := fun s ↦ TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q 1 s →
            TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q (g * 1) s)
          (fun _ α ↦ α.comp df.symm.toContinuousLinearMap)
          (fun s' ↦ s'.casesOn (fun _ α ↦ α.comp df.symm.toContinuousLinearMap)
            (fun s'' ↦ s''.casesOn (fun _ v ↦ df v) (fun _ v ↦ df v)))
          (leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL 1 s)) =
        leftFrameTensorArg ℵ m n p q idxI idxK idxJ idxL (g * 1) := by
      funext s
      rcases s with i | k | j | ℓ
      · simp only [leftFrameTensorArg_inl]
        exact realPartLeftHoloCoframe_comp_symm_mulLeft ℵ (idxI i) g
      · simp only [leftFrameTensorArg_inr_inl]
        exact realPartLeftHoloCoframe_comp_symm_mulLeft ℵ (idxK k) g
      · simp only [leftFrameTensorArg_inr_inr_inl]
        change ((isLocalDiffeomorph_mulLeft (E := AAE ℵ) g).restrictScalars ℝ
            |>.mfderivToContinuousLinearEquiv (by simp) 1) (leftHoloFrame ℵ (idxJ j) 1) =
          leftHoloFrame ℵ (idxJ j) (g * 1)
        rw [mfderivEquiv_apply, mfderiv_mul_left_real_leftHoloFrame]
      · simp only [leftFrameTensorArg_inr_inr_inr]
        change ((isLocalDiffeomorph_mulLeft (E := AAE ℵ) g).restrictScalars ℝ
            |>.mfderivToContinuousLinearEquiv (by simp) 1) (leftHoloFrame ℵ (idxL ℓ) 1) =
          leftHoloFrame ℵ (idxL ℓ) (g * 1)
        rw [mfderivEquiv_apply, mfderiv_mul_left_real_leftHoloFrame]
    rw [harg, mul_one] at hp
    dsimp only
    rw [leftTensorCoeff_apply, leftTensorCoeff_apply]
    exact hp
  · rintro ⟨C, hC⟩ g
    conv_lhs => rw [eq_sum_leftFrameTensorBasis ℵ m n p q T]
    conv_rhs => rw [eq_sum_leftFrameTensorBasis ℵ m n p q T]
    simp only [MixedTensorField.mpullback_sum, MixedTensorField.mpullback_smoothScalarSMul]
    refine Finset.sum_congr rfl fun idxI _ ↦ Finset.sum_congr rfl fun idxK _ ↦
      Finset.sum_congr rfl fun idxJ _ ↦ Finset.sum_congr rfl fun idxL _ ↦ ?_
    rw [MixedTensorField.isLeftInvariant_iff.mp
      (isLeftInvariant_leftFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL) g]
    have hcoeff : (leftTensorCoeff ℵ m n p q T idxI idxK idxJ idxL).comp
        ⟨(g * ·), ((isLocalDiffeomorph_mulLeft (E := AAE ℵ) g).restrictScalars ℝ).contMDiff⟩ =
        leftTensorCoeff ℵ m n p q T idxI idxK idxJ idxL := by
      ext x
      change (leftTensorCoeff ℵ m n p q T idxI idxK idxJ idxL) (g * x) =
        (leftTensorCoeff ℵ m n p q T idxI idxK idxJ idxL) x
      rw [hC, hC]
    rw [hcoeff]

/-- Right-invariant counterpart of Proposition 3.6:
a smooth mixed `(m, n; p, q)`-tensor field `T` on `SimpConnAlmostAbelian ℵ` is right-invariant
if and only if its right-invariant frame coefficients `rightTensorCoeff ℵ m n p q T` are
constant. -/
theorem isRightInvariant_iff_const_rightTensorCoeff (ℵ : MultFunc) (m n p q : ℕ)
    (T : MixedTensorField ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) m n p q) :
    T.IsRightInvariant ↔
      ∃ C : (Fin m → FrameIdx ℵ) → (Fin p → FrameIdx ℵ) →
            (Fin n → FrameIdx ℵ) → (Fin q → FrameIdx ℵ) → ℂ,
        ∀ idxI idxK idxJ idxL x,
          rightTensorCoeff ℵ m n p q T idxI idxK idxJ idxL x = C idxI idxK idxJ idxL := by
  rw [MixedTensorField.isRightInvariant_iff]
  constructor
  · intro hinv
    refine ⟨fun idxI idxK idxJ idxL ↦ rightTensorCoeff ℵ m n p q T idxI idxK idxJ idxL 1,
      fun idxI idxK idxJ idxL g ↦ ?_⟩
    have hp := congrArg (fun S : MixedTensorField _ _ m n p q ↦
      S.eval 1 (rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL 1)) (hinv g)
    rw [MixedTensorField.mpullback_eval] at hp
    have harg : (fun s : TensorSlotIdx m p n q ↦
        let df := ((isLocalDiffeomorph_mulRight (E := AAE ℵ) g).restrictScalars ℝ
          |>.mfderivToContinuousLinearEquiv (by simp) 1)
        s.casesOn
          (motive := fun s ↦ TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q 1 s →
            TensorSlotSpace (AAE ℵ) (SimpConnAlmostAbelian ℵ) m p n q (1 * g) s)
          (fun _ α ↦ α.comp df.symm.toContinuousLinearMap)
          (fun s' ↦ s'.casesOn (fun _ α ↦ α.comp df.symm.toContinuousLinearMap)
            (fun s'' ↦ s''.casesOn (fun _ v ↦ df v) (fun _ v ↦ df v)))
          (rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL 1 s)) =
        rightFrameTensorArg ℵ m n p q idxI idxK idxJ idxL (1 * g) := by
      funext s
      rcases s with i | k | j | ℓ
      · simp only [rightFrameTensorArg_inl]
        exact realPartRightHoloCoframe_comp_symm_mulRight ℵ (idxI i) g
      · simp only [rightFrameTensorArg_inr_inl]
        exact realPartRightHoloCoframe_comp_symm_mulRight ℵ (idxK k) g
      · simp only [rightFrameTensorArg_inr_inr_inl]
        change ((isLocalDiffeomorph_mulRight (E := AAE ℵ) g).restrictScalars ℝ
            |>.mfderivToContinuousLinearEquiv (by simp) 1) (rightHoloFrame ℵ (idxJ j) 1) =
          rightHoloFrame ℵ (idxJ j) (1 * g)
        rw [mfderivEquiv_apply, mfderiv_mul_right_real_rightHoloFrame]
      · simp only [rightFrameTensorArg_inr_inr_inr]
        change ((isLocalDiffeomorph_mulRight (E := AAE ℵ) g).restrictScalars ℝ
            |>.mfderivToContinuousLinearEquiv (by simp) 1) (rightHoloFrame ℵ (idxL ℓ) 1) =
          rightHoloFrame ℵ (idxL ℓ) (1 * g)
        rw [mfderivEquiv_apply, mfderiv_mul_right_real_rightHoloFrame]
    rw [harg, one_mul] at hp
    dsimp only
    rw [rightTensorCoeff_apply, rightTensorCoeff_apply]
    exact hp
  · rintro ⟨C, hC⟩ g
    conv_lhs => rw [eq_sum_rightFrameTensorBasis ℵ m n p q T]
    conv_rhs => rw [eq_sum_rightFrameTensorBasis ℵ m n p q T]
    simp only [MixedTensorField.mpullback_sum, MixedTensorField.mpullback_smoothScalarSMul]
    refine Finset.sum_congr rfl fun idxI _ ↦ Finset.sum_congr rfl fun idxK _ ↦
      Finset.sum_congr rfl fun idxJ _ ↦ Finset.sum_congr rfl fun idxL _ ↦ ?_
    rw [MixedTensorField.isRightInvariant_iff.mp
      (isRightInvariant_rightFrameTensorBasis ℵ m n p q idxI idxK idxJ idxL) g]
    have hcoeff : (rightTensorCoeff ℵ m n p q T idxI idxK idxJ idxL).comp
        ⟨(· * g), ((isLocalDiffeomorph_mulRight (E := AAE ℵ) g).restrictScalars ℝ).contMDiff⟩ =
        rightTensorCoeff ℵ m n p q T idxI idxK idxJ idxL := by
      ext x
      change (rightTensorCoeff ℵ m n p q T idxI idxK idxJ idxL) (x * g) =
        (rightTensorCoeff ℵ m n p q T idxI idxK idxJ idxL) x
      rw [hC, hC]
    rw [hcoeff]

end Prop36

/-! ### 4. `(0, 1; 0, 1)`-tensor bridge and Corollary 3.7 from Proposition 3.6 -/

section SesquilinearBridge

private theorem isNormableSpace_tangentSpace {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (x : M) : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x).isNormableSpace

attribute [local instance] isNormableSpace_tangentSpace

private abbrev slotIdxU : TensorSlotIdx 0 0 1 1 := Sum.inr (Sum.inr (Sum.inl 0))
private abbrev slotIdxW : TensorSlotIdx 0 0 1 1 := Sum.inr (Sum.inr (Sum.inr 0))

private theorem prod_slot0011_norm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ∀ s : TensorSlotIdx 0 0 1 1, TensorModelSlotSpace E 0 0 1 1 s) :
    (∏ s : TensorSlotIdx 0 0 1 1, ‖v s‖) = ‖(v slotIdxU : E)‖ * ‖(v slotIdxW : E)‖ := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, one_mul]

private def modelArgOfPair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (u w : E) :
    ∀ s : TensorSlotIdx 0 0 1 1, TensorModelSlotSpace E 0 0 1 1 s
  | Sum.inl i => Fin.elim0 i
  | Sum.inr (Sum.inl k) => Fin.elim0 k
  | Sum.inr (Sum.inr (Sum.inl _)) => u
  | Sum.inr (Sum.inr (Sum.inr _)) => w

private theorem modelArgOfPair_update_left (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u₁ u₂ w : E) :
    Function.update (modelArgOfPair E u₁ w) slotIdxU u₂ = modelArgOfPair E u₂ w := by
  funext s; rcases s with i | k | j | ℓ
  · exact Fin.elim0 i
  · exact Fin.elim0 k
  · fin_cases j; simp [modelArgOfPair]
  · fin_cases ℓ; simp [modelArgOfPair]

private theorem modelArgOfPair_update_right (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u w₁ w₂ : E) :
    Function.update (modelArgOfPair E u w₁) slotIdxW w₂ = modelArgOfPair E u w₂ := by
  funext s; rcases s with i | k | j | ℓ
  · exact Fin.elim0 i
  · exact Fin.elim0 k
  · fin_cases j; simp [modelArgOfPair]
  · fin_cases ℓ; simp [modelArgOfPair]

private theorem bilinToCMM_aux_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℝ] E →L[ℝ] ℂ)
    (v : ∀ s : TensorSlotIdx 0 0 1 1, TensorModelSlotSpace E 0 0 1 1 s) :
    ‖B (v slotIdxU) (v slotIdxW)‖ ≤ ‖B‖ * ∏ s : TensorSlotIdx 0 0 1 1, ‖v s‖ := by
  rw [prod_slot0011_norm]
  calc ‖B (v slotIdxU) (v slotIdxW)‖
      ≤ ‖B (v slotIdxU)‖ * ‖(v slotIdxW : E)‖ := (B (v slotIdxU)).le_opNorm _
    _ ≤ (‖B‖ * ‖(v slotIdxU : E)‖) * ‖(v slotIdxW : E)‖ := by
        gcongr; exact B.le_opNorm _
    _ = ‖B‖ * (‖(v slotIdxU : E)‖ * ‖(v slotIdxW : E)‖) := by ring

private def bilinToCMM_aux (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℝ] E →L[ℝ] ℂ) :
    ContinuousMultilinearMap ℝ (TensorModelSlotSpace E 0 0 1 1) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ B (v slotIdxU) (v slotIdxW)
      map_update_add' := by
        intro _ v s x y
        rcases s with i | k | j | ℓ
        · exact Fin.elim0 i
        · exact Fin.elim0 k
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have hU : ∀ z : E, (Function.update v slotIdxU z slotIdxU : E) = z :=
            fun z ↦ Function.update_self slotIdxU z v
          have hW : ∀ z : E, (Function.update v slotIdxU z slotIdxW : E) = v slotIdxW :=
            fun z ↦ Function.update_of_ne (by simp : slotIdxW ≠ slotIdxU) z v
          change B (Function.update v slotIdxU (x + y) slotIdxU)
              (Function.update v slotIdxU (x + y) slotIdxW) =
            B (Function.update v slotIdxU x slotIdxU) (Function.update v slotIdxU x slotIdxW) +
            B (Function.update v slotIdxU y slotIdxU) (Function.update v slotIdxU y slotIdxW)
          rw [hU, hU, hU, hW, hW, hW, map_add, add_apply]
        · have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
          subst hℓ
          have hW : ∀ z : E, (Function.update v slotIdxW z slotIdxW : E) = z :=
            fun z ↦ Function.update_self slotIdxW z v
          have hU : ∀ z : E, (Function.update v slotIdxW z slotIdxU : E) = v slotIdxU :=
            fun z ↦ Function.update_of_ne (by simp : slotIdxU ≠ slotIdxW) z v
          change B (Function.update v slotIdxW (x + y) slotIdxU)
              (Function.update v slotIdxW (x + y) slotIdxW) =
            B (Function.update v slotIdxW x slotIdxU) (Function.update v slotIdxW x slotIdxW) +
            B (Function.update v slotIdxW y slotIdxU) (Function.update v slotIdxW y slotIdxW)
          rw [hW, hW, hW, hU, hU, hU, map_add]
      map_update_smul' := by
        intro _ v s r x
        rcases s with i | k | j | ℓ
        · exact Fin.elim0 i
        · exact Fin.elim0 k
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have hU : ∀ z : E, (Function.update v slotIdxU z slotIdxU : E) = z :=
            fun z ↦ Function.update_self slotIdxU z v
          have hW : ∀ z : E, (Function.update v slotIdxU z slotIdxW : E) = v slotIdxW :=
            fun z ↦ Function.update_of_ne (by simp : slotIdxW ≠ slotIdxU) z v
          change B (Function.update v slotIdxU (r • x) slotIdxU)
              (Function.update v slotIdxU (r • x) slotIdxW) =
            r • B (Function.update v slotIdxU x slotIdxU)
              (Function.update v slotIdxU x slotIdxW)
          rw [hU, hU, hW, hW, map_smul, smul_apply]
        · have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
          subst hℓ
          have hW : ∀ z : E, (Function.update v slotIdxW z slotIdxW : E) = z :=
            fun z ↦ Function.update_self slotIdxW z v
          have hU : ∀ z : E, (Function.update v slotIdxW z slotIdxU : E) = v slotIdxU :=
            fun z ↦ Function.update_of_ne (by simp : slotIdxU ≠ slotIdxW) z v
          change B (Function.update v slotIdxW (r • x) slotIdxU)
              (Function.update v slotIdxW (r • x) slotIdxW) =
            r • B (Function.update v slotIdxW x slotIdxU)
              (Function.update v slotIdxW x slotIdxW)
          rw [hW, hW, hU, hU, map_smul] }
    ‖B‖ (bilinToCMM_aux_bound E B)

@[simp]
private theorem bilinToCMM_aux_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℝ] E →L[ℝ] ℂ)
    (v : ∀ s : TensorSlotIdx 0 0 1 1, TensorModelSlotSpace E 0 0 1 1 s) :
    bilinToCMM_aux E B v = B (v slotIdxU) (v slotIdxW) := rfl

private def bilinToCMM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℝ] E →L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (TensorModelSlotSpace E 0 0 1 1) ℂ :=
  LinearMap.mkContinuous
    { toFun := bilinToCMM_aux E
      map_add' := fun B₁ B₂ ↦ by ext v; simp
      map_smul' := fun r B ↦ by ext v; simp }
    1 (fun B ↦ by
      rw [one_mul]
      exact MultilinearMap.mkContinuous_norm_le _ (norm_nonneg B) (bilinToCMM_aux_bound E B))

@[simp]
private theorem bilinToCMM_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℝ] E →L[ℝ] ℂ)
    (v : ∀ s : TensorSlotIdx 0 0 1 1, TensorModelSlotSpace E 0 0 1 1 s) :
    bilinToCMM E B v = B (v slotIdxU) (v slotIdxW) := rfl

private theorem norm_cmm_modelArgOfPair_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T₀ : ContinuousMultilinearMap ℝ (TensorModelSlotSpace E 0 0 1 1) ℂ) (u w : E) :
    ‖T₀ (modelArgOfPair E u w)‖ ≤ ‖T₀‖ * ‖u‖ * ‖w‖ := by
  have h := T₀.le_opNorm (modelArgOfPair E u w)
  rw [prod_slot0011_norm] at h
  change ‖T₀ (modelArgOfPair E u w)‖ ≤ ‖T₀‖ * (‖u‖ * ‖w‖) at h
  exact h.trans_eq (by ring)

private def cmmToBilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ContinuousMultilinearMap ℝ (TensorModelSlotSpace E 0 0 1 1) ℂ →L[ℝ] (E →L[ℝ] E →L[ℝ] ℂ) :=
  let mkInner (T₀ : ContinuousMultilinearMap ℝ (TensorModelSlotSpace E 0 0 1 1) ℂ) (u : E) :
      E →ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ T₀ (modelArgOfPair E u w)
      map_add' := fun w₁ w₂ ↦ by
        have hupd := modelArgOfPair_update_right E u w₁ (w₁ + w₂)
        have h1 := modelArgOfPair_update_right E u w₁ w₁
        have h2 := modelArgOfPair_update_right E u w₁ w₂
        rw [← hupd, T₀.map_update_add, h1, h2]
      map_smul' := fun r w ↦ by
        have hupd := modelArgOfPair_update_right E u w (r • w)
        have h1 := modelArgOfPair_update_right E u w w
        rw [← hupd, T₀.map_update_smul, h1]; rfl }
  let mkOuter (T₀ : ContinuousMultilinearMap ℝ (TensorModelSlotSpace E 0 0 1 1) ℂ) :
      E →ₗ[ℝ] (E →L[ℝ] ℂ) :=
    { toFun := fun u ↦
        LinearMap.mkContinuous (mkInner T₀ u) (‖T₀‖ * ‖u‖)
          (fun w ↦ norm_cmm_modelArgOfPair_le E T₀ u w)
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun w ↦ by
        have hupd := modelArgOfPair_update_left E u₁ (u₁ + u₂) w
        have h1 := modelArgOfPair_update_left E u₁ u₁ w
        have h2 := modelArgOfPair_update_left E u₁ u₂ w
        change T₀ (modelArgOfPair E (u₁ + u₂) w) =
          T₀ (modelArgOfPair E u₁ w) + T₀ (modelArgOfPair E u₂ w)
        rw [← hupd, T₀.map_update_add, h1, h2]
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun w ↦ by
        have hupd := modelArgOfPair_update_left E u (r • u) w
        have h1 := modelArgOfPair_update_left E u u w
        change T₀ (modelArgOfPair E (r • u) w) = r • T₀ (modelArgOfPair E u w)
        rw [← hupd, T₀.map_update_smul, h1] }
  have houter (T₀ : ContinuousMultilinearMap ℝ (TensorModelSlotSpace E 0 0 1 1) ℂ) (u : E) :
      ‖mkOuter T₀ u‖ ≤ ‖T₀‖ * ‖u‖ :=
    LinearMap.mkContinuous_norm_le (mkInner T₀ u)
      (mul_nonneg (norm_nonneg T₀) (norm_nonneg u))
      (fun w ↦ norm_cmm_modelArgOfPair_le E T₀ u w)
  LinearMap.mkContinuous
    { toFun := fun T₀ ↦ LinearMap.mkContinuous (mkOuter T₀) ‖T₀‖ (houter T₀)
      map_add' := fun T₁ T₂ ↦ by ext u w; rfl
      map_smul' := fun r T₀ ↦ by ext u w; rfl }
    1 (fun T₀ ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le (mkOuter T₀) (norm_nonneg T₀) (houter T₀))

@[simp]
private theorem cmmToBilin_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T₀ : ContinuousMultilinearMap ℝ (TensorModelSlotSpace E 0 0 1 1) ℂ) (u w : E) :
    cmmToBilin E T₀ u w = T₀ (modelArgOfPair E u w) := rfl

/-- Canonical `(0, 1; 0, 1)`-tensor slot argument assembling tangent vectors `(u, w)` at `x`. -/
def sesquilinearSlotArg {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {x : M}
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    ∀ s : TensorSlotIdx 0 0 1 1, TensorSlotSpace E M 0 0 1 1 x s
  | Sum.inl i => Fin.elim0 i
  | Sum.inr (Sum.inl k) => Fin.elim0 k
  | Sum.inr (Sum.inr (Sum.inl _)) => u
  | Sum.inr (Sum.inr (Sum.inr _)) => w

@[simp]
theorem sesquilinearSlotArg_inr_inr_inl {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {x : M}
    (u w : TangentSpace 𝓘(ℝ, E) x) (j : Fin 1) :
    sesquilinearSlotArg u w (Sum.inr (Sum.inr (Sum.inl j))) = u := by rfl

@[simp]
theorem sesquilinearSlotArg_inr_inr_inr {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {x : M}
    (u w : TangentSpace 𝓘(ℝ, E) x) (ℓ : Fin 1) :
    sesquilinearSlotArg u w (Sum.inr (Sum.inr (Sum.inr ℓ))) = w := by rfl

private theorem sesquilinearSlotArg_update_left {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] {x : M}
    (u₁ u₂ w : TangentSpace 𝓘(ℝ, E) x) :
    Function.update (sesquilinearSlotArg u₁ w) slotIdxU u₂ = sesquilinearSlotArg u₂ w := by
  funext s; rcases s with i | k | j | ℓ
  · exact Fin.elim0 i
  · exact Fin.elim0 k
  · fin_cases j; simp
  · fin_cases ℓ; simp

private theorem sesquilinearSlotArg_update_right {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] {x : M}
    (u w₁ w₂ : TangentSpace 𝓘(ℝ, E) x) :
    Function.update (sesquilinearSlotArg u w₁) slotIdxW w₂ = sesquilinearSlotArg u w₂ := by
  funext s; rcases s with i | k | j | ℓ
  · exact Fin.elim0 i
  · exact Fin.elim0 k
  · fin_cases j; simp
  · fin_cases ℓ; simp

/-- Canonical embedding of a smooth sesquilinear form `h : SesquilinearFormSection E M` as a
smooth mixed `(0, 1; 0, 1)`-tensor field `MixedTensorField E M 0 1 0 1`. -/
def SesquilinearFormSection.toMixedTensorField {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (h : SesquilinearFormSection E M) : MixedTensorField E M 0 1 0 1 where
  toFun x :=
    let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x
    let B := (h.toSection x).bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
    let slotPull : ∀ s : TensorSlotIdx 0 0 1 1,
        TensorSlotSpace E M 0 0 1 1 x s →L[ℝ] TensorModelSlotSpace E 0 0 1 1 s := fun s ↦
      match s with
      | Sum.inl i => Fin.elim0 i
      | Sum.inr (Sum.inl k) => Fin.elim0 k
      | Sum.inr (Sum.inr (Sum.inl _)) => e.toContinuousLinearMap
      | Sum.inr (Sum.inr (Sum.inr _)) => e.toContinuousLinearMap
    (bilinToCMM E B).compContinuousLinearMap slotPull
  map_J_holoVec' _ i := Fin.elim0 i
  map_J_antiVec' _ k := Fin.elim0 k
  map_J_holoCovec' x j arg := by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    dsimp only
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, bilinToCMM_apply, bilinToCMM_apply]
    dsimp only [slotIdxU, slotIdxW]
    rw [Function.update_self, Function.update_of_ne (by simp : slotIdxW ≠ slotIdxU)]
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, SesquilinearFormSection.toSection_apply]
    exact h.eval_J_left x _ _
  map_J_antiCovec' x ℓ arg := by
    have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
    subst hℓ
    dsimp only
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, bilinToCMM_apply, bilinToCMM_apply]
    dsimp only [slotIdxU, slotIdxW]
    rw [Function.update_self, Function.update_of_ne (by simp : slotIdxU ≠ slotIdxW)]
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, SesquilinearFormSection.toSection_apply]
    exact h.eval_J_right x _ _
  smooth' x₀ := by
    have hb := ((contMDiffAt_hom_bundle _).mp (h.toSection.contMDiff x₀)).2
    refine ((bilinToCMM E).contDiff (n := ∞) |>.comp_contMDiffAt hb).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀)] with y hy
    ext v
    dsimp only [Function.comp_def]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, bilinToCMM_apply, bilinToCMM_apply]
    dsimp only [slotIdxU, slotIdxW]
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [slotTrivMap_inr_inr_inl, slotTrivMap_inr_inr_inr,
      inCoordinates_apply_eq₂ (F₃ := ℂ) (E₃ := Bundle.Trivial M ℂ) hy hy (Set.mem_univ _)]
    simp [Trivialization.symmL_apply (R := ℝ) _ hy,
      Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization]

@[simp, grind =]
theorem toMixedTensorField_eval {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (h : SesquilinearFormSection E M) (x : M)
    (arg : ∀ s, TensorSlotSpace E M 0 0 1 1 x s) :
    h.toMixedTensorField.eval x arg =
      h.eval x (arg (Sum.inr (Sum.inr (Sum.inl 0)))) (arg (Sum.inr (Sum.inr (Sum.inr 0)))) := by
  rw [MixedTensorField.eval_def]
  dsimp only [SesquilinearFormSection.toMixedTensorField]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, bilinToCMM_apply]
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, SesquilinearFormSection.toSection_apply]

private def toBilinearSectionOfTensor {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (T : MixedTensorField E M 0 1 0 1) :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) ℂ ∞ :=
  ⟨fun x ↦
    let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x
    let slotPush : ∀ s : TensorSlotIdx 0 0 1 1,
        TensorModelSlotSpace E 0 0 1 1 s →L[ℝ] TensorSlotSpace E M 0 0 1 1 x s := fun s ↦
      match s with
      | Sum.inl i => Fin.elim0 i
      | Sum.inr (Sum.inl k) => Fin.elim0 k
      | Sum.inr (Sum.inr (Sum.inl _)) => e.symm.toContinuousLinearMap
      | Sum.inr (Sum.inr (Sum.inr _)) => e.symm.toContinuousLinearMap
    (cmmToBilin E ((T.toFun x).compContinuousLinearMap slotPush)).bilinearComp
      e.toContinuousLinearMap e.toContinuousLinearMap, by
    intro x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    refine ((cmmToBilin E).contDiff (n := ∞) |>.comp_contMDiffAt
      (T.smooth' x₀)).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀)] with y hy
    ext u₀ w₀
    rw [inCoordinates_apply_eq₂ (F₃ := ℂ) (E₃ := Bundle.Trivial M ℂ) hy hy (Set.mem_univ _)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearEquiv.coe_coe, Function.comp_def, cmmToBilin_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine congrArg (T.toFun y) (funext fun s ↦ ?_)
    rcases s with i | k | j | ℓ
    · exact Fin.elim0 i
    · exact Fin.elim0 k
    · fin_cases j
      dsimp only [modelArgOfPair]
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        slotTrivMap_inr_inr_inl, Trivialization.symmL_apply (R := ℝ) _ hy]
    · fin_cases ℓ
      dsimp only [modelArgOfPair]
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        slotTrivMap_inr_inr_inr, Trivialization.symmL_apply (R := ℝ) _ hy]⟩

private theorem toBilinearSectionOfTensor_apply {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (T : MixedTensorField E M 0 1 0 1) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    toBilinearSectionOfTensor T x u w = T.eval x (sesquilinearSlotArg u w) := by
  rw [MixedTensorField.eval_def]
  let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x
  let slotPush : ∀ s : TensorSlotIdx 0 0 1 1,
      TensorModelSlotSpace E 0 0 1 1 s →L[ℝ] TensorSlotSpace E M 0 0 1 1 x s := fun s ↦
    match s with
    | Sum.inl i => Fin.elim0 i
    | Sum.inr (Sum.inl k) => Fin.elim0 k
    | Sum.inr (Sum.inr (Sum.inl _)) => e.symm.toContinuousLinearMap
    | Sum.inr (Sum.inr (Sum.inr _)) => e.symm.toContinuousLinearMap
  change ((cmmToBilin E ((T.toFun x).compContinuousLinearMap slotPush)).bilinearComp
      e.toContinuousLinearMap e.toContinuousLinearMap) u w = _
  rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
    cmmToBilin_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg (T.toFun x) (funext fun s ↦ ?_)
  rcases s with i | k | j | ℓ
  · exact Fin.elim0 i
  · exact Fin.elim0 k
  · fin_cases j
    simp [slotPush, modelArgOfPair, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  · fin_cases ℓ
    simp [slotPush, modelArgOfPair, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]

/-- Inverse identification mapping any smooth `(0, 1; 0, 1)`-tensor field
`MixedTensorField E M 0 1 0 1` to a `SesquilinearFormSection E M`. -/
def MixedTensorField.toSesquilinearFormSection {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (T : MixedTensorField E M 0 1 0 1) : SesquilinearFormSection E M where
  toSection := toBilinearSectionOfTensor T
  map_J_left' x u w := by
    rw [toBilinearSectionOfTensor_apply, toBilinearSectionOfTensor_apply]
    have hJ := T.eval_J_holoCovec x 0 (sesquilinearSlotArg u w)
    rw [sesquilinearSlotArg_inr_inr_inl, sesquilinearSlotArg_update_left] at hJ
    exact hJ
  map_J_right' x u w := by
    rw [toBilinearSectionOfTensor_apply, toBilinearSectionOfTensor_apply]
    have hJ := T.eval_J_antiCovec x 0 (sesquilinearSlotArg u w)
    rw [sesquilinearSlotArg_inr_inr_inr, sesquilinearSlotArg_update_right] at hJ
    exact hJ

@[simp, grind =]
theorem toSesquilinearFormSection_eval {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (T : MixedTensorField E M 0 1 0 1) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    T.toSesquilinearFormSection.eval x u w = T.eval x (sesquilinearSlotArg u w) := by
  rw [SesquilinearFormSection.eval_def]
  exact toBilinearSectionOfTensor_apply T x u w

/-- Exact equivalence between smooth `(1, 0) ⊗ (0, 1)` sesquilinear forms and smooth mixed
`(0, 1; 0, 1)`-tensor fields on any complex manifold `M`. -/
def sesquilinearFormSectionEquivMixedTensorField (E M : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    SesquilinearFormSection E M ≃ MixedTensorField E M 0 1 0 1 where
  toFun := SesquilinearFormSection.toMixedTensorField
  invFun := MixedTensorField.toSesquilinearFormSection
  left_inv h := by apply SesquilinearFormSection.ext_eval; intro x u w; simp
  right_inv T := by
    apply MixedTensorField.ext_eval; intro x arg
    simp only [toMixedTensorField_eval, toSesquilinearFormSection_eval]
    refine congrArg (T.eval x) (funext fun s ↦ ?_)
    rcases s with i | k | j | ℓ
    · exact Fin.elim0 i
    · exact Fin.elim0 k
    · fin_cases j; simp
    · fin_cases ℓ; simp

theorem toMixedTensorField_mpullback {E M E' N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N]
    [IsManifold 𝓘(ℂ, E') ∞ N] (h : SesquilinearFormSection E' N) (f : M → N)
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    (h.mpullback f hf.contMDiff).toMixedTensorField = h.toMixedTensorField.mpullback f hf := by
  apply MixedTensorField.ext_eval
  intro x arg
  rw [toMixedTensorField_eval, SesquilinearFormSection.mpullback_eval,
    MixedTensorField.mpullback_eval, toMixedTensorField_eval]
  have h1 := DFunLike.congr_fun
    ((hf.restrictScalars ℝ).mfderivToContinuousLinearEquiv_coe (by simp) x) (arg slotIdxU)
  have h2 := DFunLike.congr_fun
    ((hf.restrictScalars ℝ).mfderivToContinuousLinearEquiv_coe (by simp) x) (arg slotIdxW)
  change h.eval (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (arg slotIdxU))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (arg slotIdxW)) =
    h.eval (f x) _ _
  rw [← h1, ← h2]
  rfl

/-- A `HermitianMetric` on a complex Lie group `G` is left-invariant iff its associated
`(0, 1; 0, 1)`-tensor field is left-invariant. -/
theorem isLeftInvariant_hermitianMetric_iff_toMixedTensorField {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] (h : HermitianMetric E G) :
    h.IsLeftInvariant ↔ h.toSesquilinearFormSection.toMixedTensorField.IsLeftInvariant := by
  rw [HermitianMetric.isLeftInvariant_iff, MixedTensorField.isLeftInvariant_iff]
  refine forall_congr' fun g ↦ ?_
  have hinj : Function.Injective (SesquilinearFormSection.toMixedTensorField (E := E) (M := G)) :=
    (sesquilinearFormSectionEquivMixedTensorField E G).injective
  have hmp : (h.mpullback (g * ·) (isLocalDiffeomorph_mulLeft g)).toSesquilinearFormSection =
      h.toSesquilinearFormSection.mpullback (g * ·) (isLocalDiffeomorph_mulLeft g).contMDiff := by
    apply SesquilinearFormSection.ext_eval; intro x u w
    rw [HermitianMetric.toSesquilinear_eval, HermitianMetric.mpullback_eval,
      SesquilinearFormSection.mpullback_eval, HermitianMetric.toSesquilinear_eval]
  constructor
  · intro hg
    rw [← toMixedTensorField_mpullback, ← hmp, hg]
  · intro hg
    apply HermitianMetric.ext_eval; intro x u w
    have h0 := congrArg
      (fun S : MixedTensorField E G 0 1 0 1 ↦ S.eval x (sesquilinearSlotArg u w))
      ((toMixedTensorField_mpullback h.toSesquilinearFormSection (g * ·)
        (isLocalDiffeomorph_mulLeft g)).trans hg)
    simpa [HermitianMetric.mpullback_eval, SesquilinearFormSection.mpullback_eval] using h0

/-- A `HermitianMetric` on a complex Lie group `G` is right-invariant iff its associated
`(0, 1; 0, 1)`-tensor field is right-invariant. -/
theorem isRightInvariant_hermitianMetric_iff_toMixedTensorField {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] (h : HermitianMetric E G) :
    h.IsRightInvariant ↔ h.toSesquilinearFormSection.toMixedTensorField.IsRightInvariant := by
  rw [HermitianMetric.isRightInvariant_iff, MixedTensorField.isRightInvariant_iff]
  refine forall_congr' fun g ↦ ?_
  constructor
  · intro hg
    rw [← toMixedTensorField_mpullback]
    have hmp :
        (h.mpullback (· * g) (isLocalDiffeomorph_mulRight g)).toSesquilinearFormSection =
          h.toSesquilinearFormSection.mpullback (· * g)
            (isLocalDiffeomorph_mulRight g).contMDiff := by
      apply SesquilinearFormSection.ext_eval; intro x u w
      rw [HermitianMetric.toSesquilinear_eval, HermitianMetric.mpullback_eval,
        SesquilinearFormSection.mpullback_eval, HermitianMetric.toSesquilinear_eval]
    rw [← hmp, hg]
  · intro hg
    apply HermitianMetric.ext_eval; intro x u w
    have h0 := congrArg
      (fun S : MixedTensorField E G 0 1 0 1 ↦ S.eval x (sesquilinearSlotArg u w))
      ((toMixedTensorField_mpullback h.toSesquilinearFormSection (· * g)
        (isLocalDiffeomorph_mulRight g)).trans hg)
    simpa [HermitianMetric.mpullback_eval, SesquilinearFormSection.mpullback_eval] using h0

@[grind =]
theorem leftTensorCoeff_toMixedTensorField (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (j k : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    leftTensorCoeff ℵ 0 1 0 1 h.toSesquilinearFormSection.toMixedTensorField
        Fin.elim0 Fin.elim0 ![j] ![k] p =
      hermitianFrameMatrix ℵ h p j k := by
  rw [leftTensorCoeff_apply, toMixedTensorField_eval, leftFrameTensorArg_inr_inr_inl,
    leftFrameTensorArg_inr_inr_inr, hermitianFrameMatrix_apply,
    HermitianMetric.toSesquilinear_eval]
  rfl

@[grind =]
theorem rightTensorCoeff_toMixedTensorField (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (j k : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    rightTensorCoeff ℵ 0 1 0 1 h.toSesquilinearFormSection.toMixedTensorField
        Fin.elim0 Fin.elim0 ![j] ![k] p =
      hermitianRightFrameMatrix ℵ h p j k := by
  rw [rightTensorCoeff_apply, toMixedTensorField_eval, rightFrameTensorArg_inr_inr_inl,
    rightFrameTensorArg_inr_inr_inr, hermitianRightFrameMatrix_apply,
    HermitianMetric.toSesquilinear_eval]
  rfl

/-- Corollary 3.7 deduced directly from Proposition 3.6 via the `(0, 1; 0, 1)`-tensor
correspondence. -/
theorem isLeftInvariant_hermitianMetric_iff_const_frameMatrix_of_prop36 (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    h.IsLeftInvariant ↔ ∃ H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ,
      ∀ p : SimpConnAlmostAbelian ℵ, hermitianFrameMatrix ℵ h p = H := by
  rw [isLeftInvariant_hermitianMetric_iff_toMixedTensorField,
    isLeftInvariant_iff_const_leftTensorCoeff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨fun j k ↦ C Fin.elim0 Fin.elim0 ![j] ![k], fun p ↦ ?_⟩
    ext j k
    rw [← leftTensorCoeff_toMixedTensorField ℵ h j k p, hC Fin.elim0 Fin.elim0 ![j] ![k] p]
  · rintro ⟨H, hH⟩
    refine ⟨fun _ _ idxJ idxL ↦ H (idxJ 0) (idxL 0), fun idxI idxK idxJ idxL p ↦ ?_⟩
    have hI : idxI = Fin.elim0 := Subsingleton.elim _ _
    have hK : idxK = Fin.elim0 := Subsingleton.elim _ _
    have hJ : idxJ = ![idxJ 0] := funext fun r ↦ by fin_cases r; rfl
    have hL : idxL = ![idxL 0] := funext fun r ↦ by fin_cases r; rfl
    subst hI hK
    rw [hJ, hL, leftTensorCoeff_toMixedTensorField, hH p]
    simp

/-- Right-invariant Corollary 3.7 deduced directly from Proposition 3.6 via the `(0, 1; 0, 1)`
tensor correspondence. -/
theorem isRightInvariant_hermitianMetric_iff_const_rightFrameMatrix_of_prop36 (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    h.IsRightInvariant ↔ ∃ H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ,
      ∀ p : SimpConnAlmostAbelian ℵ, hermitianRightFrameMatrix ℵ h p = H := by
  rw [isRightInvariant_hermitianMetric_iff_toMixedTensorField,
    isRightInvariant_iff_const_rightTensorCoeff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨fun j k ↦ C Fin.elim0 Fin.elim0 ![j] ![k], fun p ↦ ?_⟩
    ext j k
    rw [← rightTensorCoeff_toMixedTensorField ℵ h j k p, hC Fin.elim0 Fin.elim0 ![j] ![k] p]
  · rintro ⟨H, hH⟩
    refine ⟨fun _ _ idxJ idxL ↦ H (idxJ 0) (idxL 0), fun idxI idxK idxJ idxL p ↦ ?_⟩
    have hI : idxI = Fin.elim0 := Subsingleton.elim _ _
    have hK : idxK = Fin.elim0 := Subsingleton.elim _ _
    have hJ : idxJ = ![idxJ 0] := funext fun r ↦ by fin_cases r; rfl
    have hL : idxL = ![idxL 0] := funext fun r ↦ by fin_cases r; rfl
    subst hI hK
    rw [hJ, hL, rightTensorCoeff_toMixedTensorField, hH p]
    simp

end SesquilinearBridge

end Papers.arxiv_2308_09203

end
