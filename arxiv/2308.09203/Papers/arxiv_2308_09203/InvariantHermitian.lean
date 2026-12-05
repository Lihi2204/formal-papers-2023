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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2308_09203.HaarAndFrames
public import Papers.arxiv_2308_09203.HermitianStructures
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Invariant Hermitian Metrics and Coframe Formulas on Simply Connected Almost Abelian Lie Groups

Formalization under standard Lean axioms of coordinate and frame coefficient matrices of Hermitian
metrics on `SimpConnAlmostAbelian ℵ`, the coordinate and left-invariant coframe wedge formulas for
the fundamental `(1, 1)`-form, and the constant positive-definite Hermitian matrix classification of
left-invariant (and right-invariant) Hermitian metrics.

## Main declarations

* `Papers.«arxiv-2308.09203».hermitianCoordMatrix`,
  `Papers.«arxiv-2308.09203».hermitianFrameMatrix`,
  `Papers.«arxiv-2308.09203».hermitianRightFrameMatrix`,
  `Papers.«arxiv-2308.09203».isHermitian_hermitianFrameMatrix`,
  `Papers.«arxiv-2308.09203».posDef_hermitianFrameMatrix`.
* `Papers.«arxiv-2308.09203».mapCoeff_ofReal_fundamentalForm_eq_sum_coord_wedge`,
  `Papers.«arxiv-2308.09203».mapCoeff_ofReal_fundamentalForm_eq_sum_leftCoframe_wedge`.
* `Papers.«arxiv-2308.09203».isLeftInvariant_hermitianMetric_iff_const_frameMatrix`,
  `Papers.«arxiv-2308.09203».hermitianMetricOfConstPosDef`,
  `Papers.«arxiv-2308.09203».leftInvariantHermitianMetricEquivPosDef`,
  `Papers.«arxiv-2308.09203».isRightInvariant_hermitianMetric_iff_const_rightFrameMatrix`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 3 Part 3 (lines 469–488) and Section 4 Part 1
(lines 515–552):
* Corollary 3.7 (lines 474–487): a
  Hermitian metric $h = \widehat{h}_{jk} X^j \overline{X}^k$ on $G$ is left-invariant iff
  $\widehat{h}_{jk}$ is a constant positive-definite Hermitian matrix.
* Definition 4.1 (lines 515–520): coordinate wedge formula
  $\omega = \frac{i}{2} h_{ab} dz^a \wedge d\overline{z}^b$.
* Lemma 4.1 (lines 524–552): left-invariant coframe formula
  $\omega = \frac{i}{2} \widehat{h}_{ab} X^a \wedge \overline{X}^b$.
-/

public section

open Bundle ContinuousLinearMap FiberBundle Function Manifold
open scoped ComplexConjugate ComplexOrder ContDiff Manifold Matrix Topology TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2308_09203

private theorem isNormableSpace_tangentSpace_aa {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ) :
    IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :=
  (VectorBundle.continuousLinearEquivAt ℝ ((Fin (multDim ℵ) → ℂ) × ℂ)
    (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) p).isNormableSpace

attribute [local instance] isNormableSpace_tangentSpace_aa

/-! ### 1. Complex scalar linearity on `SimpConnAlmostAbelian ℵ` -/

/-- Complex scalar linearity in the first argument of a `SesquilinearFormSection` on
`SimpConnAlmostAbelian ℵ`. -/
theorem SesquilinearFormSection.eval_complex_smul_left {ℵ : MultFunc}
    (h : SesquilinearFormSection ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) (c : ℂ) (u : (Fin (multDim ℵ) → ℂ) × ℂ)
    (w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    h.eval p (modelToTangent p (c • u)) w = c * h.eval p (modelToTangent p u) w := by
  have hc : c • u = c.re • u + c.im • (Complex.I • u) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hJ : modelToTangent p (Complex.I • u) =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) p (modelToTangent p u) :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply p u).symm
  have hadd : modelToTangent p (c.re • u + c.im • (Complex.I • u)) =
      c.re • modelToTangent p u + c.im • modelToTangent p (Complex.I • u) := rfl
  rw [hc, hadd, h.eval_add_left, h.eval_real_smul_left, h.eval_real_smul_left, hJ, h.eval_J_left]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

/-- Complex conjugate-linearity in the second argument of a `SesquilinearFormSection` on
`SimpConnAlmostAbelian ℵ`. -/
theorem SesquilinearFormSection.eval_complex_smul_right {ℵ : MultFunc}
    (h : SesquilinearFormSection ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) (u : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p)
    (c : ℂ) (w : (Fin (multDim ℵ) → ℂ) × ℂ) :
    h.eval p u (modelToTangent p (c • w)) = conj c * h.eval p u (modelToTangent p w) := by
  have hc : c • w = c.re • w + c.im • (Complex.I • w) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hJ : modelToTangent p (Complex.I • w) =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) p (modelToTangent p w) :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply p w).symm
  have hadd : modelToTangent p (c.re • w + c.im • (Complex.I • w)) =
      c.re • modelToTangent p w + c.im • modelToTangent p (Complex.I • w) := rfl
  rw [hc, hadd, h.eval_add_right, h.eval_real_smul_right, h.eval_real_smul_right, hJ,
    h.eval_J_right]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
  ring

/-! ### 2. Coordinate and invariant frame matrices -/

/-- Global coordinate matrix $h_{ab}(p) = h_p(\partial_{z^a}, \partial_{z^b})$ of a
`HermitianMetric` on `SimpConnAlmostAbelian ℵ`. -/
def hermitianCoordMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  fun a b ↦ h.eval p (modelToTangent p (stdTangentBasis ℵ a))
    (modelToTangent p (stdTangentBasis ℵ b))

@[simp, grind =]
theorem hermitianCoordMatrix_apply (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) (a b : FrameIdx ℵ) :
    hermitianCoordMatrix ℵ h p a b =
      h.eval p (modelToTangent p (stdTangentBasis ℵ a))
        (modelToTangent p (stdTangentBasis ℵ b)) := by rfl

/-- Left-invariant frame matrix $\widehat{h}_{jk}(p) = h_p(X_j(p), X_k(p))$ of a
`HermitianMetric` on `SimpConnAlmostAbelian ℵ`. -/
def hermitianFrameMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  fun j k ↦ h.eval p (leftHoloFrame ℵ j p) (leftHoloFrame ℵ k p)

/-- Right-invariant frame matrix $\widehat{h}^R_{jk}(p) = h_p(X^R_j(p), X^R_k(p))$ of a
`HermitianMetric` on `SimpConnAlmostAbelian ℵ`. -/
def hermitianRightFrameMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  fun j k ↦ h.eval p (rightHoloFrame ℵ j p) (rightHoloFrame ℵ k p)

@[simp, grind =]
theorem hermitianFrameMatrix_apply (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) (j k : FrameIdx ℵ) :
    hermitianFrameMatrix ℵ h p j k = h.eval p (leftHoloFrame ℵ j p) (leftHoloFrame ℵ k p) := by rfl

@[simp, grind =]
theorem hermitianRightFrameMatrix_apply (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) (j k : FrameIdx ℵ) :
    hermitianRightFrameMatrix ℵ h p j k =
      h.eval p (rightHoloFrame ℵ j p) (rightHoloFrame ℵ k p) := by rfl

/-- Coordinate expansion $h_p(u, w) = \sum_{a, b} h_{ab}(p)\, dz^a(u)\, d\overline{z}^b(w)$
(`project_B-AMS.tex`, line 470). -/
theorem eval_eq_sum_hermitianCoordMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ)
    (u w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    h.eval p u w = ∑ a : FrameIdx ℵ, ∑ b : FrameIdx ℵ,
      hermitianCoordMatrix ℵ h p a b * (coordHoloOneForm ℵ a).1 p ![u] *
        (coordAntiHoloOneForm ℵ b).1 p ![w] := by
  have hvec (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
      v = ∑ a : FrameIdx ℵ, modelToTangent p
        ((modelToFrameVec ℵ (tangentToModel v) a) • stdTangentBasis ℵ a) := by
    apply (modelToFrameVec ℵ).injective
    ext i
    change modelToFrameVec ℵ (tangentToModel v) i =
      modelToFrameVec ℵ (∑ a : FrameIdx ℵ,
        (modelToFrameVec ℵ (tangentToModel v) a) • stdTangentBasis ℵ a) i
    rw [map_sum, Finset.sum_apply]
    simp_rw [map_smul, modelToFrameVec_stdTangentBasis, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hvec u, hvec w]
  rw [h.eval_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h.eval_sum_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← h.toSesquilinear_eval, h.toSesquilinearFormSection.eval_complex_smul_left,
    h.toSesquilinearFormSection.eval_complex_smul_right, coordHoloOneForm_apply,
    coordAntiHoloOneForm_apply, Matrix.cons_val_zero, Matrix.cons_val_zero, hermitianCoordMatrix,
    h.toSesquilinear_eval]
  ring

/-- Left-invariant coframe expansion $h_p(u, w) = \sum_{j, k} \widehat{h}_{jk}(p)\, X^j_p(u)\,
\overline{X}^k_p(w)$ (`project_B-AMS.tex`, line 472). -/
theorem eval_eq_sum_hermitianFrameMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ)
    (u w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    h.eval p u w = ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
      hermitianFrameMatrix ℵ h p j k * (leftHoloCoframe ℵ j).1 p ![u] *
        (leftAntiHoloCoframe ℵ k).1 p ![w] := by
  have hvec (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
      v = ∑ j : FrameIdx ℵ, modelToTangent p
        (((leftHoloCoframe ℵ j).1 p ![v] : ℂ) • tangentToModel (leftHoloFrame ℵ j p)) := by
    change v = modelToTangent p (∑ j : FrameIdx ℵ,
      ((leftHoloCoframe ℵ j).1 p ![v] : ℂ) • tangentToModel (leftHoloFrame ℵ j p))
    rw [sum_leftHoloCoframe_smul_leftHoloFrame, modelToTangent_tangentToModel]
  conv_lhs => rw [hvec u, hvec w]
  rw [h.eval_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h.eval_sum_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← h.toSesquilinear_eval, h.toSesquilinearFormSection.eval_complex_smul_left,
    h.toSesquilinearFormSection.eval_complex_smul_right, modelToTangent_tangentToModel,
    modelToTangent_tangentToModel, leftAntiHoloCoframe_apply, hermitianFrameMatrix_apply,
    HermitianMetric.toSesquilinear_eval]
  ring

/-- At every point `p`, `hermitianFrameMatrix ℵ h p` is Hermitian. -/
theorem isHermitian_hermitianFrameMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) :
    (hermitianFrameMatrix ℵ h p).IsHermitian := by
  ext j k
  simpa [Matrix.conjTranspose_apply, hermitianFrameMatrix_apply] using
    h.symm p (leftHoloFrame ℵ j p) (leftHoloFrame ℵ k p)

/-- At every point `p`, `hermitianFrameMatrix ℵ h p` is positive definite (`Matrix.PosDef`). -/
theorem posDef_hermitianFrameMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) :
    (hermitianFrameMatrix ℵ h p).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_hermitianFrameMatrix ℵ h p, fun c hc ↦ ?_⟩
  let v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p :=
    modelToTangent p (∑ j : FrameIdx ℵ, conj (c j) • tangentToModel (leftHoloFrame ℵ j p))
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hc
    ext j
    have hcj : (leftHoloCoframe ℵ j).1 p ![v] = conj (c j) := by
      have hlin : (leftHoloCoframe ℵ j).1 p ![v] =
          ∑ k : FrameIdx ℵ, conj (c k) *
            (leftHoloCoframe ℵ j).1 p ![leftHoloFrame ℵ k p] := by
        rw [leftHoloCoframe_apply, Matrix.cons_val_zero]
        change (∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert j b *
          modelToFrameVec ℵ (∑ k : FrameIdx ℵ, conj (c k) •
            tangentToModel (leftHoloFrame ℵ k p)) b) = _
        simp_rw [map_sum, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [leftHoloCoframe_apply, Matrix.cons_val_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hlin]
      simp [leftHoloCoframe_apply_leftHoloFrame]
    have hz : (leftHoloCoframe ℵ j).1 p ![0] = 0 := by
      rw [leftHoloCoframe_apply, Matrix.cons_val_zero]
      change ∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert j b * modelToFrameVec ℵ 0 b = 0
      simp
    rw [hv0, hz] at hcj
    exact (starRingEnd ℂ).injective (hcj.symm.trans (map_zero _).symm)
  have hval : star c ⬝ᵥ (hermitianFrameMatrix ℵ h p *ᵥ c) = h.eval p v v := by
    rw [eval_eq_sum_hermitianFrameMatrix ℵ h p v v]
    have hco : ∀ j : FrameIdx ℵ, (leftHoloCoframe ℵ j).1 p ![v] = conj (c j) := by
      intro j
      rw [leftHoloCoframe_apply, Matrix.cons_val_zero]
      change (∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert j b *
        modelToFrameVec ℵ (∑ k : FrameIdx ℵ, conj (c k) •
          tangentToModel (leftHoloFrame ℵ k p)) b) = _
      simp_rw [map_sum, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : FrameIdx ℵ,
          (∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert j b *
            (conj (c k) * modelToFrameVec ℵ (tangentToModel (leftHoloFrame ℵ k p)) b)) =
            conj (c k) * (leftHoloCoframe ℵ j).1 p ![leftHoloFrame ℵ k p] := fun k ↦ by
        rw [leftHoloCoframe_apply, Matrix.cons_val_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, hterm]
      simp [leftHoloCoframe_apply_leftHoloFrame]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, leftAntiHoloCoframe_apply,
      hco, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hval, Complex.pos_iff]
  exact ⟨h.pos p hv_ne, (h.im_eval_self p v).symm⟩

/-- Smooth scalar coefficient function $p \mapsto h_{ab}(p)$ in global coordinates. -/
def hermitianCoordCoeffSmooth (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (a b : FrameIdx ℵ) : SmoothComplexMap ℵ :=
  ⟨fun p ↦ hermitianCoordMatrix ℵ h p a b, by
    intro p₀
    have hb := (contMDiffAt_hom_bundle _).mp (h.toSection.contMDiff p₀)
    let ev : (((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℝ] ((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.apply ℝ ℂ (stdTangentBasis ℵ b)).comp
        (ContinuousLinearMap.apply ℝ (((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℝ] ℂ)
          (stdTangentBasis ℵ a))
    refine ((ev.contDiff (n := ∞)).comp_contMDiffAt hb.2).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt ((Fin (multDim ℵ) → ℂ) × ℂ)
      (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) p₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ((Fin (multDim ℵ) → ℂ) × ℂ)
        (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) p₀)] with p hp
    rw [hermitianCoordMatrix_apply, h.eval_def]
    change _ = inCoordinates ((Fin (multDim ℵ) → ℂ) × ℂ)
      (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ))
      (((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℝ] ℂ)
      (fun z ↦ TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) z →L[ℝ] ℂ)
      p₀ p p₀ p (h.toSection p) (stdTangentBasis ℵ a) (stdTangentBasis ℵ b)
    rw [inCoordinates_apply_eq₂ (F₃ := ℂ)
      (E₃ := Bundle.Trivial (SimpConnAlmostAbelian ℵ) ℂ) hp hp (Set.mem_univ _)]
    have hsym (v : (Fin (multDim ℵ) → ℂ) × ℂ) :
        (trivializationAt ((Fin (multDim ℵ) → ℂ) × ℂ)
          (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) p₀).symm p v = modelToTangent p v := by
      rw [← Trivialization.symmL_apply (R := ℝ) _ hp]
      exact DFunLike.congr_fun
        (TangentBundle.symmL_model_space (𝕜 := ℝ) (F := (Fin (multDim ℵ) → ℂ) × ℂ) p₀ p) v
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq, hsym]⟩

@[simp, grind =]
theorem hermitianCoordCoeffSmooth_apply (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (a b : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    hermitianCoordCoeffSmooth ℵ h a b p = hermitianCoordMatrix ℵ h p a b := by
  rfl

private theorem contDiff_modelToFrameVec_leftHoloFrame (ℵ : MultFunc) (a j : FrameIdx ℵ) :
    ContDiff ℝ ∞ (fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦
      modelToFrameVec ℵ (tangentToModel (leftHoloFrame ℵ j p)) a) := by
  have hc : ContDiff ℝ ∞ (fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦
      tangentToModel (leftHoloFrame ℵ j p)) :=
    ((contMDiff_iff_contDiff.mp (contMDiff_leftHoloFrame_coord_complex ℵ j)).restrict_scalars ℝ
      |>.of_le le_top)
  cases a with
  | inl i₁ =>
    simp_rw [modelToFrameVec_apply_inl]
    exact ((ContinuousLinearMap.proj (R := ℝ) i₁).comp
      (ContinuousLinearMap.fst ℝ (Fin (multDim ℵ) → ℂ) ℂ)).contDiff.comp hc
  | inr u =>
    cases u
    simp_rw [modelToFrameVec_apply_inr]
    exact (ContinuousLinearMap.snd ℝ (Fin (multDim ℵ) → ℂ) ℂ).contDiff.comp hc

/-- Smooth scalar coefficient function $p \mapsto \widehat{h}_{jk}(p)$ in the left-invariant
frame. -/
def hermitianFrameCoeffSmooth (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (j k : FrameIdx ℵ) : SmoothComplexMap ℵ :=
  ⟨fun p ↦ hermitianFrameMatrix ℵ h p j k, by
    have heq : (fun p : SimpConnAlmostAbelian ℵ ↦ hermitianFrameMatrix ℵ h p j k) =
        fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦ ∑ a : FrameIdx ℵ, ∑ b : FrameIdx ℵ,
          hermitianCoordCoeffSmooth ℵ h a b p *
            modelToFrameVec ℵ (tangentToModel (leftHoloFrame ℵ j p)) a *
              conj (modelToFrameVec ℵ (tangentToModel (leftHoloFrame ℵ k p)) b) := by
      funext p
      rw [hermitianFrameMatrix_apply, eval_eq_sum_hermitianCoordMatrix]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [coordHoloOneForm_apply, coordAntiHoloOneForm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_zero]
      rfl
    rw [heq]
    refine (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_).contMDiff
    have hab : ContDiff ℝ ∞ (fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦
        hermitianCoordCoeffSmooth ℵ h a b p) :=
      contMDiff_iff_contDiff.mp (hermitianCoordCoeffSmooth ℵ h a b).contMDiff
    have ha := contDiff_modelToFrameVec_leftHoloFrame ℵ a j
    have hb := (Complex.conjCLE.contDiff (n := ∞)).comp
      (contDiff_modelToFrameVec_leftHoloFrame ℵ b k)
    exact (hab.mul ha).mul hb⟩

@[simp, grind =]
theorem hermitianFrameCoeffSmooth_apply (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (j k : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    hermitianFrameCoeffSmooth ℵ h j k p = hermitianFrameMatrix ℵ h p j k := by
  rfl

/-- Pointwise multiplication of `f : SmoothComplexMap ℵ` by a constant `c : ℂ`. -/
def smulSmoothComplexMap {ℵ : MultFunc} (c : ℂ) (f : SmoothComplexMap ℵ) : SmoothComplexMap ℵ :=
  ⟨fun p ↦ c * f p,
    (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff (n := ∞)).comp_contMDiff
      f.contMDiff⟩

@[simp, grind =]
theorem smulSmoothComplexMap_apply {ℵ : MultFunc} (c : ℂ) (f : SmoothComplexMap ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    smulSmoothComplexMap c f p = c * f p := by rfl

/-! ### 3. Coordinate and coframe wedge formulas and Corollary 3.7 -/

/-- Definition 4.1 coordinate wedge formula (`project_B-AMS.tex`, line 518):
$\omega_{\mathbb{C}} = \frac{i}{2} \sum_{a, b} h_{ab}\, dz^a \wedge d\overline{z}^b$. -/
theorem mapCoeff_ofReal_fundamentalForm_eq_sum_coord_wedge (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM h.fundamentalForm =
      ∑ a : FrameIdx ℵ, ∑ b : FrameIdx ℵ,
        smoothComplexSMul (smulSmoothComplexMap (Complex.I / 2) (hermitianCoordCoeffSmooth ℵ h a b))
          (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            (coordHoloOneForm ℵ a) (coordAntiHoloOneForm ℵ b)) := by
  ext p v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, h.mapCoeff_ofReal_fundamentalForm_apply, eval_eq_sum_hermitianCoordMatrix,
    eval_eq_sum_hermitianCoordMatrix]
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
    smoothComplexSMul_apply, smulSmoothComplexMap_apply,
    TauCeti.SmoothForm.wedgeWith_apply_one_one, ContinuousLinearMap.mul_apply', mul_sub,
    Finset.mul_sum, Finset.sum_sub_distrib]
  refine congrArg₂ (fun x y : ℂ ↦ x - y)
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_) <;>
    (change _ = (Complex.I / 2 * hermitianCoordMatrix ℵ h p a b) * _ ; ring)

/-- Lemma 4.1 (`project_B-AMS.tex`, lines 524–552): the complexified
fundamental form of any Hermitian metric $h = \widehat{h}_{ab} X^a \overline{X}^b$ on
`SimpConnAlmostAbelian ℵ` is $\omega_{\mathbb{C}} = \frac{i}{2} \sum_{a, b} \widehat{h}_{ab}\,
X^a \wedge \overline{X}^b$. -/
theorem mapCoeff_ofReal_fundamentalForm_eq_sum_leftCoframe_wedge (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM h.fundamentalForm =
      ∑ a : FrameIdx ℵ, ∑ b : FrameIdx ℵ,
        smoothComplexSMul (smulSmoothComplexMap (Complex.I / 2) (hermitianFrameCoeffSmooth ℵ h a b))
          (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            (leftHoloCoframe ℵ a) (leftAntiHoloCoframe ℵ b)) := by
  ext p v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, h.mapCoeff_ofReal_fundamentalForm_apply, eval_eq_sum_hermitianFrameMatrix,
    eval_eq_sum_hermitianFrameMatrix]
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
    smoothComplexSMul_apply, smulSmoothComplexMap_apply,
    TauCeti.SmoothForm.wedgeWith_apply_one_one, ContinuousLinearMap.mul_apply', mul_sub,
    Finset.mul_sum, Finset.sum_sub_distrib]
  refine congrArg₂ (fun x y : ℂ ↦ x - y)
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_) <;>
    (change _ = (Complex.I / 2 * hermitianFrameMatrix ℵ h p a b) * _ ; ring)

/-- Corollary 3.7 (`project_B-AMS.tex`, lines 474–487): a Hermitian metric
$h = \widehat{h}_{jk} X^j \overline{X}^k$ on `SimpConnAlmostAbelian ℵ` is left-invariant if and
only if its frame matrix $\widehat{h}_{jk}(p) = \mathrm{hermitianFrameMatrix}\ \aleph\ h\ p$ is
constant. -/
theorem isLeftInvariant_hermitianMetric_iff_const_frameMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    h.IsLeftInvariant ↔ ∃ H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ,
      ∀ p : SimpConnAlmostAbelian ℵ, hermitianFrameMatrix ℵ h p = H := by
  rw [HermitianMetric.isLeftInvariant_iff]
  constructor
  · intro hinv
    refine ⟨hermitianFrameMatrix ℵ h 1, fun p ↦ ?_⟩
    ext j k
    have hp := congrArg (fun m : HermitianMetric _ _ ↦
      m.eval 1 (leftHoloFrame ℵ j 1) (leftHoloFrame ℵ k 1)) (hinv p)
    simp only [HermitianMetric.mpullback_eval, mfderiv_mul_left_real_leftHoloFrame] at hp
    rw [mul_one] at hp
    exact hp
  · rintro ⟨H, hH⟩ g
    apply HermitianMetric.ext_eval
    intro p u w
    rw [HermitianMetric.mpullback_eval, eval_eq_sum_hermitianFrameMatrix,
      eval_eq_sum_hermitianFrameMatrix, hH (g * p), hH p]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : (leftHoloCoframe ℵ j).1 (g * p)
        ![mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (g * ·) p u] =
        (leftHoloCoframe ℵ j).1 p ![u] := by
      have hL := congrArg (fun φ : SmoothComplexOneForm ℵ ↦ φ.1 p ![u])
        (isLeftInvariant_leftHoloCoframe ℵ j g)
      rw [TauCeti.SmoothForm.mpullback_apply] at hL
      convert hL using 2
      funext idx
      fin_cases idx
      rfl
    have hk : (leftAntiHoloCoframe ℵ k).1 (g * p)
        ![mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (g * ·) p w] =
        (leftAntiHoloCoframe ℵ k).1 p ![w] := by
      have hL := congrArg (fun φ : SmoothComplexOneForm ℵ ↦ φ.1 p ![w])
        (isLeftInvariant_leftAntiHoloCoframe ℵ k g)
      rw [TauCeti.SmoothForm.mpullback_apply] at hL
      convert hL using 2
      funext idx
      fin_cases idx
      rfl
    rw [hj, hk]

private def rankOneSesquilinearInner (c : ℂ) (E₀ : Type*) [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (α β : E₀ →L[ℝ] ℂ) : E₀ →L[ℝ] E₀ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        LinearMap.mkContinuous
          { toFun := fun w ↦ c * α u * β w
            map_add' := fun w₁ w₂ ↦ by rw [map_add]; ring
            map_smul' := fun r w ↦ by simp [Complex.real_smul]; ring }
          (‖c‖ * ‖α u‖ * ‖β‖) fun w ↦ by
            change ‖c * α u * β w‖ ≤ ‖c‖ * ‖α u‖ * ‖β‖ * ‖w‖
            calc
              ‖c * α u * β w‖ = ‖c‖ * ‖α u‖ * ‖β w‖ := by rw [norm_mul, norm_mul]
              _ ≤ ‖c‖ * ‖α u‖ * (‖β‖ * ‖w‖) :=
                mul_le_mul_of_nonneg_left (β.le_opNorm w)
                  (mul_nonneg (norm_nonneg c) (norm_nonneg (α u)))
              _ = ‖c‖ * ‖α u‖ * ‖β‖ * ‖w‖ := by ring
      map_add' := fun u₁ u₂ ↦ by
        ext w; change c * α (u₁ + u₂) * β w = c * α u₁ * β w + c * α u₂ * β w
        rw [map_add]; ring
      map_smul' := fun r u ↦ by
        ext w; change c * α (r • u) * β w = r • (c * α u * β w)
        simp [Complex.real_smul]; ring }
    (‖c‖ * ‖α‖ * ‖β‖) fun u ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg α)) (norm_nonneg β))
          (norm_nonneg u)) fun w ↦ ?_
      change ‖c * α u * β w‖ ≤ ‖c‖ * ‖α‖ * ‖β‖ * ‖u‖ * ‖w‖
      calc
        ‖c * α u * β w‖ = ‖c‖ * ‖α u‖ * ‖β w‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖c‖ * (‖α‖ * ‖u‖) * (‖β‖ * ‖w‖) := by
          gcongr
          · exact α.le_opNorm u
          · exact β.le_opNorm w
        _ = ‖c‖ * ‖α‖ * ‖β‖ * ‖u‖ * ‖w‖ := by ring

private def rankOneBilinTVS (c : ℂ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsNormableSpace ℝ V]
    (α β : V →L[ℝ] ℂ) : V →L[ℝ] V →L[ℝ] ℂ :=
  (((ContinuousLinearMap.mul ℝ ℂ).comp
    (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp α)).flip.comp β).flip

@[simp]
private theorem rankOneBilinTVS_apply (c : ℂ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsNormableSpace ℝ V]
    (α β : V →L[ℝ] ℂ) (u w : V) :
    rankOneBilinTVS c α β u w = c * α u * β w := by
  simp [rankOneBilinTVS]

@[simp]
private theorem rankOneSesquilinearInner_apply (c : ℂ) (E₀ : Type*) [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (α β : E₀ →L[ℝ] ℂ) (u w : E₀) :
    rankOneSesquilinearInner c E₀ α β u w = c * α u * β w := rfl

private theorem isBoundedBilinearMap_rankOneSesquilinearInner (c : ℂ) (E₀ : Type*)
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] :
    IsBoundedBilinearMap ℝ
      (fun q : (E₀ →L[ℝ] ℂ) × (E₀ →L[ℝ] ℂ) ↦ rankOneSesquilinearInner c E₀ q.1 q.2) where
  add_left α₁ α₂ β := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    change c * (α₁ u + α₂ u) * β w = c * α₁ u * β w + c * α₂ u * β w
    ring
  smul_left r α β := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    change c * (r • α u) * β w = r • (c * α u * β w)
    simp [Complex.real_smul]; ring
  add_right α β₁ β₂ := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    change c * α u * (β₁ w + β₂ w) = c * α u * β₁ w + c * α u * β₂ w
    ring
  smul_right r α β := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    change c * α u * (r • β w) = r • (c * α u * β w)
    simp [Complex.real_smul]; ring
  bound := ⟨‖c‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg c) zero_lt_one, fun α β ↦ by
    have hc1 : 0 ≤ ‖c‖ + 1 := add_nonneg (norm_nonneg c) zero_le_one
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hc1 (norm_nonneg α)) (norm_nonneg β)) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (mul_nonneg hc1 (norm_nonneg α)) (norm_nonneg β))
        (norm_nonneg u)) fun w ↦ ?_
    change ‖c * α u * β w‖ ≤ (‖c‖ + 1) * ‖α‖ * ‖β‖ * ‖u‖ * ‖w‖
    calc
      ‖c * α u * β w‖ = ‖c‖ * ‖α u‖ * ‖β w‖ := by rw [norm_mul, norm_mul]
      _ ≤ (‖c‖ + 1) * (‖α‖ * ‖u‖) * (‖β‖ * ‖w‖) := by
        gcongr
        · linarith
        · exact α.le_opNorm u
        · exact β.le_opNorm w
      _ = (‖c‖ + 1) * ‖α‖ * ‖β‖ * ‖u‖ * ‖w‖ := by ring⟩

private theorem eval_single_sum_clm {ι V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace V] [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (s : Finset ι) (f : ι → V →L[ℝ] W) (u : V) :
    (∑ j ∈ s, f j) u = ∑ j ∈ s, f j u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem eval_double_sum_bilin {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V]
    (f : ι → ι → V →L[ℝ] V →L[ℝ] ℂ) (u w : V) :
    (∑ j : ι, ∑ k : ι, f j k) u w = ∑ j : ι, ∑ k : ι, f j k u w := by
  rw [eval_single_sum_clm (Finset.univ : Finset ι) (fun j ↦ ∑ k : ι, f j k) u,
    eval_single_sum_clm (Finset.univ : Finset ι) (fun j ↦ (∑ k : ι, f j k) u) w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_single_sum_clm (Finset.univ : Finset ι) (f j) u,
    eval_single_sum_clm (Finset.univ : Finset ι) (fun k ↦ f j k u) w]

private def constPosDefSection (ℵ : MultFunc) (H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ) :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      ((Fin (multDim ℵ) → ℂ) × ℂ)
      (fun p : SimpConnAlmostAbelian ℵ ↦ TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) ℂ ∞ :=
  ⟨fun p ↦ ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
      rankOneBilinTVS (H j k)
        (TauCeti.SmoothForm.degreeOneEquiv (leftHoloCoframe ℵ j) p)
        (TauCeti.SmoothForm.degreeOneEquiv (leftAntiHoloCoframe ℵ k) p), fun p₀ ↦ by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hsum_smooth : ContMDiffAt 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
        𝓘(ℝ, ((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℝ] ((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℝ] ℂ) ∞
        (fun p : SimpConnAlmostAbelian ℵ ↦
          ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
            rankOneSesquilinearInner (H j k) ((Fin (multDim ℵ) → ℂ) × ℂ)
              (inCoordinates ((Fin (multDim ℵ) → ℂ) × ℂ)
                (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) ℂ
                (Bundle.Trivial (SimpConnAlmostAbelian ℵ) ℂ) p₀ p p₀ p
                (TauCeti.SmoothForm.degreeOneEquiv (leftHoloCoframe ℵ j) p))
              (inCoordinates ((Fin (multDim ℵ) → ℂ) × ℂ)
                (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) ℂ
                (Bundle.Trivial (SimpConnAlmostAbelian ℵ) ℂ) p₀ p p₀ p
                (TauCeti.SmoothForm.degreeOneEquiv (leftAntiHoloCoframe ℵ k) p)))
        p₀ := by
      refine ContMDiffAt.sum fun j _ ↦ ContMDiffAt.sum fun k _ ↦ ?_
      have hco := ((contMDiffAt_hom_bundle _).mp
        ((TauCeti.SmoothForm.degreeOneEquiv (leftHoloCoframe ℵ j)).contMDiff p₀)).2
      have hanti := ((contMDiffAt_hom_bundle _).mp
        ((TauCeti.SmoothForm.degreeOneEquiv (leftAntiHoloCoframe ℵ k)).contMDiff p₀)).2
      have hbd := isBoundedBilinearMap_rankOneSesquilinearInner (H j k)
        ((Fin (multDim ℵ) → ℂ) × ℂ)
      exact (hbd.contDiff (n := ∞)).comp_contMDiffAt (hco.prodMk_space hanti)
    refine hsum_smooth.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt ((Fin (multDim ℵ) → ℂ) × ℂ)
      (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) p₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ((Fin (multDim ℵ) → ℂ) × ℂ)
        (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) p₀)] with p hp
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    rw [inCoordinates_apply_eq₂ (F₃ := ℂ)
      (E₃ := Bundle.Trivial (SimpConnAlmostAbelian ℵ) ℂ) hp hp (Set.mem_univ _),
      eval_double_sum_bilin, eval_double_sum_bilin]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq, rankOneBilinTVS_apply, rankOneSesquilinearInner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Trivialization.symmL_apply (R := ℝ) _ hp]⟩

private theorem constPosDefSection_apply (ℵ : MultFunc) (H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ)
    (p : SimpConnAlmostAbelian ℵ)
    (u w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    constPosDefSection ℵ H p u w =
      ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
        H j k * (leftHoloCoframe ℵ j).1 p ![u] * (leftAntiHoloCoframe ℵ k).1 p ![w] := by
  change (∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
      rankOneBilinTVS (H j k)
        (TauCeti.SmoothForm.degreeOneEquiv (leftHoloCoframe ℵ j) p)
        (TauCeti.SmoothForm.degreeOneEquiv (leftAntiHoloCoframe ℵ k) p)) u w = _
  rw [eval_double_sum_bilin]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [rankOneBilinTVS_apply, ← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

private theorem ofComplexManifold_eq_almostComplexStruct (ℵ : MultFunc)
    (p : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
      ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) p v = almostComplexStruct ℵ p v :=
  (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply p (tangentToModel v)).trans
    (almostComplexStruct_apply ℵ p (tangentToModel v)).symm

private def constPosDefSesquilinear (ℵ : MultFunc) (H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ) :
    SesquilinearFormSection ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) where
  toSection := constPosDefSection ℵ H
  map_J_left' p u w := by
    rw [ofComplexManifold_eq_almostComplexStruct, constPosDefSection_apply,
      constPosDefSection_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hj := (TauCeti.SmoothForm.isOfType_one_zero_iff.mp
      (isOfType_leftHoloCoframe ℵ j)) p u
    rw [hj, smul_eq_mul]
    ring
  map_J_right' p u w := by
    rw [ofComplexManifold_eq_almostComplexStruct, constPosDefSection_apply,
      constPosDefSection_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := (TauCeti.SmoothForm.isOfType_zero_one_iff.mp
      (isOfType_leftAntiHoloCoframe ℵ k)) p w
    rw [hk, neg_smul, smul_eq_mul]
    ring

private theorem constPosDefSesquilinear_apply (ℵ : MultFunc)
    (H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ) (p : SimpConnAlmostAbelian ℵ)
    (u w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (constPosDefSesquilinear ℵ H).toSection p u w =
      ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
        H j k * (leftHoloCoframe ℵ j).1 p ![u] * (leftAntiHoloCoframe ℵ k).1 p ![w] :=
  constPosDefSection_apply ℵ H p u w

/-- Build the left-invariant `HermitianMetric` $h = \sum_{j, k} H_{jk} X^j \overline{X}^k$ on
`SimpConnAlmostAbelian ℵ` associated to any constant positive-definite Hermitian matrix `H`. -/
def hermitianMetricOfConstPosDef (ℵ : MultFunc)
    {H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ} (hH : H.PosDef) :
    HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) where
  toSesquilinearFormSection := constPosDefSesquilinear ℵ H
  symm' p u w := by
    rw [constPosDefSesquilinear_apply, constPosDefSesquilinear_apply, map_sum]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hHjk : conj (H k j) = H j k := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.isHermitian j) k
    rw [leftAntiHoloCoframe_apply, leftAntiHoloCoframe_apply, map_mul, map_mul, hHjk,
      starRingEnd_self_apply]
    ring
  pos' p u hu := by
    let c : FrameIdx ℵ → ℂ := fun j ↦ conj ((leftHoloCoframe ℵ j).1 p ![u])
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hu
      have hexp := sum_leftHoloCoframe_smul_leftHoloFrame ℵ p u
      have hzero : ∀ k : FrameIdx ℵ, (leftHoloCoframe ℵ k).1 p ![u] = 0 := fun k ↦
        (starRingEnd ℂ).injective ((congrFun hc0 k).trans (map_zero _).symm)
      simp only [hzero, zero_smul, Finset.sum_const_zero] at hexp
      exact (modelToTangent_tangentToModel u).symm.trans (congrArg (modelToTangent p) hexp.symm)
    have hpos := (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hc_ne)).1
    refine hpos.trans_eq (congrArg Complex.re ?_)
    rw [constPosDefSesquilinear_apply]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, c,
      starRingEnd_self_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [leftAntiHoloCoframe_apply]
    ring

@[simp, grind =]
theorem hermitianMetricOfConstPosDef_eval (ℵ : MultFunc)
    {H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ} (hH : H.PosDef) (p : SimpConnAlmostAbelian ℵ)
    (u w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (hermitianMetricOfConstPosDef ℵ hH).eval p u w =
      ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
        H j k * (leftHoloCoframe ℵ j).1 p ![u] * (leftAntiHoloCoframe ℵ k).1 p ![w] := by
  rw [HermitianMetric.eval_def]
  exact constPosDefSesquilinear_apply ℵ H p u w

@[simp, grind =]
theorem hermitianFrameMatrix_hermitianMetricOfConstPosDef (ℵ : MultFunc)
    {H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ} (hH : H.PosDef) (p : SimpConnAlmostAbelian ℵ) :
    hermitianFrameMatrix ℵ (hermitianMetricOfConstPosDef ℵ hH) p = H := by
  ext j₀ k₀
  rw [hermitianFrameMatrix_apply, hermitianMetricOfConstPosDef_eval]
  simp [leftHoloCoframe_apply_leftHoloFrame, leftAntiHoloCoframe_apply_leftHoloFrame]

/-- Every `hermitianMetricOfConstPosDef ℵ hH` is left-invariant. -/
theorem isLeftInvariant_hermitianMetricOfConstPosDef (ℵ : MultFunc)
    {H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ} (hH : H.PosDef) :
    (hermitianMetricOfConstPosDef ℵ hH).IsLeftInvariant :=
  (isLeftInvariant_hermitianMetric_iff_const_frameMatrix ℵ _).mpr
    ⟨H, hermitianFrameMatrix_hermitianMetricOfConstPosDef ℵ hH⟩

/-- Canonical bijection between left-invariant Hermitian metrics on `SimpConnAlmostAbelian ℵ` and
positive-definite Hermitian matrices `H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ`
(Corollary 3.7). -/
def leftInvariantHermitianMetricEquivPosDef (ℵ : MultFunc) :
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) //
      h.IsLeftInvariant} ≃
      {H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ // H.PosDef} where
  toFun h := ⟨hermitianFrameMatrix ℵ h.1 1, posDef_hermitianFrameMatrix ℵ h.1 1⟩
  invFun H := ⟨hermitianMetricOfConstPosDef ℵ H.2,
    isLeftInvariant_hermitianMetricOfConstPosDef ℵ H.2⟩
  left_inv h := by
    apply Subtype.ext
    apply HermitianMetric.ext_eval
    intro p u w
    obtain ⟨H₀, hH₀⟩ := (isLeftInvariant_hermitianMetric_iff_const_frameMatrix ℵ h.1).mp h.2
    have h1 : H₀ = hermitianFrameMatrix ℵ h.1 1 := (hH₀ 1).symm
    rw [hermitianMetricOfConstPosDef_eval, eval_eq_sum_hermitianFrameMatrix ℵ h.1 p u w,
      hH₀ p, h1]
  right_inv H :=
    Subtype.ext (hermitianFrameMatrix_hermitianMetricOfConstPosDef ℵ H.2 1)

/-- Right-invariant counterpart of Corollary 3.7: a `HermitianMetric` `h` on
`SimpConnAlmostAbelian ℵ` is right-invariant if and only if its right-invariant frame matrix
`hermitianRightFrameMatrix ℵ h p` is constant. -/
theorem isRightInvariant_hermitianMetric_iff_const_rightFrameMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    h.IsRightInvariant ↔ ∃ H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ,
      ∀ p : SimpConnAlmostAbelian ℵ, hermitianRightFrameMatrix ℵ h p = H := by
  have hsum_right : ∀ (m : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
      (p : SimpConnAlmostAbelian ℵ)
      (u w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p),
      m.eval p u w = ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
        hermitianRightFrameMatrix ℵ m p j k * (rightHoloCoframe ℵ j).1 p ![u] *
          (rightAntiHoloCoframe ℵ k).1 p ![w] := by
    intro m p u w
    have hvec (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
        v = ∑ j : FrameIdx ℵ, modelToTangent p
          (((rightHoloCoframe ℵ j).1 p ![v] : ℂ) • tangentToModel (rightHoloFrame ℵ j p)) := by
      apply (modelToFrameVec ℵ).injective
      ext i
      change modelToFrameVec ℵ (tangentToModel v) i =
        modelToFrameVec ℵ (∑ j : FrameIdx ℵ,
          ((rightHoloCoframe ℵ j).1 p ![v] : ℂ) • tangentToModel (rightHoloFrame ℵ j p)) i
      simp only [map_sum, Finset.sum_apply, map_smul, modelToFrameVec_rightHoloFrame,
        Pi.smul_apply, smul_eq_mul, rightHoloCoframe_apply, Matrix.cons_val_zero]
      calc
        modelToFrameVec ℵ (tangentToModel v) i
          = ∑ b : FrameIdx ℵ, (rightInvVFMatrix ℵ p.horiz * rightInvFormMatrix ℵ p.horiz) i b *
              modelToFrameVec ℵ (tangentToModel v) b := by
            rw [rightInvVFMatrix_mul_rightInvFormMatrix]; simp [Matrix.one_apply]
        _ = ∑ b : FrameIdx ℵ, (∑ j : FrameIdx ℵ, rightInvVFMatrix ℵ p.horiz i j *
              rightInvFormMatrix ℵ p.horiz j b) * modelToFrameVec ℵ (tangentToModel v) b := rfl
        _ = ∑ j : FrameIdx ℵ, (∑ b : FrameIdx ℵ, rightInvFormMatrix ℵ p.horiz j b *
              modelToFrameVec ℵ (tangentToModel v) b) * rightInvVFMatrix ℵ p.horiz i j := by
            have h1 : ∀ b : FrameIdx ℵ,
                (∑ j : FrameIdx ℵ, rightInvVFMatrix ℵ p.horiz i j *
                  rightInvFormMatrix ℵ p.horiz j b) * modelToFrameVec ℵ (tangentToModel v) b =
                ∑ j : FrameIdx ℵ, rightInvVFMatrix ℵ p.horiz i j *
                  rightInvFormMatrix ℵ p.horiz j b * modelToFrameVec ℵ (tangentToModel v) b :=
              fun _ ↦ Finset.sum_mul _ _ _
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
    conv_lhs => rw [hvec u, hvec w]
    rw [m.eval_sum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [m.eval_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← m.toSesquilinear_eval, m.toSesquilinearFormSection.eval_complex_smul_left,
      m.toSesquilinearFormSection.eval_complex_smul_right, modelToTangent_tangentToModel,
      modelToTangent_tangentToModel, rightAntiHoloCoframe_apply, hermitianRightFrameMatrix_apply,
      HermitianMetric.toSesquilinear_eval]
    ring
  rw [HermitianMetric.isRightInvariant_iff]
  constructor
  · intro hinv
    refine ⟨hermitianRightFrameMatrix ℵ h 1, fun p ↦ ?_⟩
    ext j k
    have hp := congrArg (fun m : HermitianMetric _ _ ↦
      m.eval 1 (rightHoloFrame ℵ j 1) (rightHoloFrame ℵ k 1)) (hinv p)
    simp only [HermitianMetric.mpullback_eval, mfderiv_mul_right_real_rightHoloFrame] at hp
    rw [one_mul] at hp
    exact hp
  · rintro ⟨H, hH⟩ g
    apply HermitianMetric.ext_eval
    intro p u w
    rw [HermitianMetric.mpullback_eval, hsum_right h (p * g), hsum_right h p, hH (p * g), hH p]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : (rightHoloCoframe ℵ j).1 (p * g)
        ![mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (· * g) p u] =
        (rightHoloCoframe ℵ j).1 p ![u] := by
      have hR := congrArg (fun φ : SmoothComplexOneForm ℵ ↦ φ.1 p ![u])
        (mpullback_mul_right_rightHoloCoframe ℵ j g)
      rw [TauCeti.SmoothForm.mpullback_apply] at hR
      convert hR using 2
      funext idx
      fin_cases idx
      rfl
    have hk : (rightAntiHoloCoframe ℵ k).1 (p * g)
        ![mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (· * g) p w] =
        (rightAntiHoloCoframe ℵ k).1 p ![w] := by
      have hR := congrArg (fun φ : SmoothComplexOneForm ℵ ↦ φ.1 p ![w])
        (mpullback_mul_right_rightAntiHoloCoframe ℵ k g)
      rw [TauCeti.SmoothForm.mpullback_apply] at hR
      convert hR using 2
      funext idx
      fin_cases idx
      rfl
    rw [hj, hk]

end Papers.arxiv_2308_09203

end
