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

public import PaperLib.Geometry.Lie.LeftInvariantForm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2308_09203.Preliminaries
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Algebra.Module.Alternating.BaseChange.AlmostComplexType

/-!
# Haar Measures, Generator Vector Fields, and Invariant Frames

Formalization in Lean with standard axioms of left and right Haar measures, the modular function,
left and right generator vector fields, and global left- and right-invariant holomorphic and
antiholomorphic frames and coframes on simply connected complex almost Abelian Lie groups
$G = \mathbb{C}^d \rtimes_{e^{\cdot J(\aleph)}} \mathbb{C}$.

## Main declarations

* **Haar measures and modular function**: `rightHaarMeasure`, `modularFunc`, `leftHaarMeasure`,
  `abs_det_restrictScalars_mulVecLin_expJ`, `isMulRightInvariant_rightHaarMeasure`,
  `isMulLeftInvariant_leftHaarMeasure`, `instIsHaarMeasureLeftHaarMeasure`, `inv_leftHaarMeasure`,
  `rnDeriv_leftHaarMeasure_rightHaarMeasure`, `map_mul_right_inv_leftHaarMeasure`,
  `modularCharacter_inv_eq_modularFunc`, `modularCharacter_eq_modularFunc_inv`.
* **Left and right generator vector fields**: `FrameIdx`, `frameIdxEquivFin`, `modelToFrameVec`,
  `leftGenMatrix`, `rightGenMatrix`, `leftGenVecField`, `rightGenVecField`,
  `hasDerivAt_curve_mul_right_eq_leftGenVecField`, `hasDerivAt_curve_mul_left_eq_rightGenVecField`,
  `modelToFrameVec_leftGenVecField`, `modelToFrameVec_rightGenVecField`.
* **Global invariant holomorphic and antiholomorphic frames and coframes**: `leftInvVFMatrix`,
  `rightInvVFMatrix`, `leftInvFormMatrix`, `rightInvFormMatrix`, `leftHoloFrame`, `rightHoloFrame`,
  `coordHoloOneForm`, `coordAntiHoloOneForm`, `leftHoloCoframe`, `rightHoloCoframe`,
  `leftAntiHoloCoframe`, `rightAntiHoloCoframe`, `isLeftInvariant_leftHoloCoframe`,
  `isLeftInvariant_leftAntiHoloCoframe`, `mpullback_mul_right_rightHoloCoframe`,
  `isOfType_leftHoloCoframe`, `isOfType_rightHoloCoframe`, `isOfType_leftAntiHoloCoframe`,
  `isOfType_rightAntiHoloCoframe`, `leftHoloCoframe_apply_leftHoloFrame`,
  `rightHoloCoframe_apply_rightHoloFrame`, `existsUnique_leftAntiHoloCoframe_expansion`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 3 Parts 1–2 (lines 259–437):
* Proposition 3.1 (lines 261–325): left and right Haar measures,
  real Jacobian determinant, and modular function $\Delta(v, t) = e^{-2 \mathrm{tr}[\Re(t J)]}$.
* Proposition 3.2 (lines 341–381): 1-parameter curve derivatives and
  $(d+1) \times (d+1)$ row-matrix formulas for $\mathcal{L}_X$ and $\mathcal{R}_X$.
* Corollary 3.3 (lines 385–418): global frames of left- and
  right-invariant holomorphic vector fields and 1-forms from $(d+1) \times (d+1)$ block matrices.
* Remark 3.4 (lines 422–436): left-invariant antiholomorphic `(0, 1)`
  coframe $\{\overline{X}^j\}_{j=1}^{d+1}$ and unique expansion of smooth `(0, 1)`-forms.
-/

public section

open Bundle Function Manifold MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2308_09203
/-- Coordinate representation of a real-manifold tangent vector on `SimpConnAlmostAbelian ℵ`. -/
@[expose] def tangentToModel {ℵ : MultFunc} {p : SimpConnAlmostAbelian ℵ}
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) : (Fin (multDim ℵ) → ℂ) × ℂ := v
/-- Coordinate representation of a complex-manifold tangent vector on `SimpConnAlmostAbelian ℵ`. -/
@[expose] def tangentToModelC {ℵ : MultFunc} {p : SimpConnAlmostAbelian ℵ}
    (v : TangentSpace 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) p) : (Fin (multDim ℵ) → ℂ) × ℂ := v
/-- View a model vector in `(Fin (multDim ℵ) → ℂ) × ℂ` as a real-manifold tangent vector at `p`. -/
@[expose] def modelToTangent {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (w : (Fin (multDim ℵ) → ℂ) × ℂ) : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p := w
/-- View a model vector in `(Fin (multDim ℵ) → ℂ) × ℂ` as a complex-manifold tangent vector at `p`.
-/
@[expose] def modelToTangentC {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (w : (Fin (multDim ℵ) → ℂ) × ℂ) : TangentSpace 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) p := w
@[simp] theorem tangentToModel_modelToTangent {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (w : (Fin (multDim ℵ) → ℂ) × ℂ) : tangentToModel (modelToTangent p w) = w := by rfl
@[simp] theorem tangentToModelC_modelToTangentC {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ)
    (w : (Fin (multDim ℵ) → ℂ) × ℂ) : tangentToModelC (modelToTangentC p w) = w := by rfl
@[simp] theorem modelToTangent_tangentToModel {ℵ : MultFunc} {p : SimpConnAlmostAbelian ℵ}
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    modelToTangent p (tangentToModel v) = v := by rfl

/-! ### 1. Left and right Haar measures and the modular function -/
private def toProdHomeomorph (ℵ : MultFunc) :
    SimpConnAlmostAbelian ℵ ≃ₜ ((Fin (multDim ℵ) → ℂ) × ℂ) :=
  { SimpConnAlmostAbelian.toProd ℵ with
    continuous_toFun := continuous_id, continuous_invFun := continuous_id }
private def toProdMeasurableEquiv (ℵ : MultFunc) :
    SimpConnAlmostAbelian ℵ ≃ᵐ ((Fin (multDim ℵ) → ℂ) × ℂ) :=
  { SimpConnAlmostAbelian.toProd ℵ with
    measurable_toFun := measurable_id, measurable_invFun := measurable_id }
/-- Right Haar measure $d\mu_R(v, t) = dv\,dt$ on `SimpConnAlmostAbelian ℵ`, transporting Lebesgue
volume along `(SimpConnAlmostAbelian.toProd ℵ).symm`. -/
def rightHaarMeasure (ℵ : MultFunc) : Measure (SimpConnAlmostAbelian ℵ) :=
  Measure.map (SimpConnAlmostAbelian.toProd ℵ).symm MeasureTheory.volume
/-- Definitional unfolding of `rightHaarMeasure`. -/
theorem rightHaarMeasure_def (ℵ : MultFunc) : rightHaarMeasure ℵ =
      Measure.map (SimpConnAlmostAbelian.toProd ℵ).symm MeasureTheory.volume := by rfl
private theorem rightHaarMeasure_eq_map_symm (ℵ : MultFunc) :
    rightHaarMeasure ℵ = Measure.map (toProdMeasurableEquiv ℵ).symm MeasureTheory.volume := by rfl
/-- Evaluation of `rightHaarMeasure ℵ` on any set via `SimpConnAlmostAbelian.toProd ℵ`. -/
@[simp, grind =] theorem rightHaarMeasure_apply (ℵ : MultFunc) (S : Set (SimpConnAlmostAbelian ℵ)) :
    rightHaarMeasure ℵ S = MeasureTheory.volume (SimpConnAlmostAbelian.toProd ℵ '' S) := by
  rw [rightHaarMeasure_eq_map_symm, MeasurableEquiv.map_apply]
  congr 1; ext x; simp only [Set.mem_preimage, Equiv.image_eq_preimage_symm]; exact Iff.rfl
/-- `rightHaarMeasure ℵ` is σ-finite. -/
instance instSigmaFiniteRightHaarMeasure (ℵ : MultFunc) : SigmaFinite (rightHaarMeasure ℵ) := by
  rw [rightHaarMeasure_eq_map_symm]; exact (toProdMeasurableEquiv ℵ).symm.sigmaFinite_map
/-- `rightHaarMeasure ℵ` assigns positive measure to nonempty open sets. -/
instance instIsOpenPosMeasureRightHaarMeasure (ℵ : MultFunc) :
    (rightHaarMeasure ℵ).IsOpenPosMeasure := by
  rw [rightHaarMeasure_def]
  exact (toProdHomeomorph ℵ).symm.continuous.isOpenPosMeasure_map
    (toProdHomeomorph ℵ).symm.surjective
/-- `rightHaarMeasure ℵ` assigns finite measure to compact sets. -/
instance instIsFiniteMeasureOnCompactsRightHaarMeasure (ℵ : MultFunc) :
    IsFiniteMeasureOnCompacts (rightHaarMeasure ℵ) where
  lt_top_of_isCompact _ hK := by
    rw [rightHaarMeasure_apply]; exact (hK.image (toProdHomeomorph ℵ).continuous).measure_lt_top
/-- `rightHaarMeasure ℵ` is regular. -/
instance instRegularRightHaarMeasure (ℵ : MultFunc) : (rightHaarMeasure ℵ).Regular := by
  rw [rightHaarMeasure_def]; exact Measure.Regular.map (toProdHomeomorph ℵ).symm
/-- `rightHaarMeasure ℵ` is right-invariant under group multiplication. -/
instance isMulRightInvariant_rightHaarMeasure (ℵ : MultFunc) :
    (rightHaarMeasure ℵ).IsMulRightInvariant := by
  rw [← forall_measure_preimage_mul_right_iff]
  intro h S hS
  let B : Set ((Fin (multDim ℵ) → ℂ) × ℂ) := SimpConnAlmostAbelian.toProd ℵ '' S
  have hBm : MeasurableSet B := (toProdMeasurableEquiv ℵ).measurableSet_image.mpr hS
  let F : ((Fin (multDim ℵ) → ℂ) × ℂ) → ((Fin (multDim ℵ) → ℂ) × ℂ) :=
    fun p ↦ (p.1 + expJ ℵ p.2 *ᵥ h.horiz, p.2 + h.vert)
  have hpre : SimpConnAlmostAbelian.toProd ℵ '' ((· * h) ⁻¹' S) = F ⁻¹' B := by
    ext p; simp only [B, F, Equiv.image_eq_preimage_symm, Set.mem_preimage]; exact Iff.rfl
  have hFm : Measurable F :=
    (measurable_mul_const h : Measurable fun q : SimpConnAlmostAbelian ℵ ↦ q * h)
  rw [rightHaarMeasure_apply, rightHaarMeasure_apply, hpre, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hFm hBm), Measure.prod_apply_symm hBm]
  refine (lintegral_congr fun t ↦ ?_).trans
    (lintegral_add_right_eq_self
      (fun t : ℂ ↦ MeasureTheory.volume ((fun v : Fin (multDim ℵ) → ℂ ↦ (v, t)) ⁻¹' B)) h.vert)
  change MeasureTheory.volume
      ((· + expJ ℵ t *ᵥ h.horiz) ⁻¹'
        ((fun v : Fin (multDim ℵ) → ℂ ↦ (v, t + h.vert)) ⁻¹' B)) = _
  exact measure_preimage_add_right MeasureTheory.volume (expJ ℵ t *ᵥ h.horiz) _
/-- Modular function $\Delta([v, t]) = e^{-2 \mathrm{tr}[\Re(t J(\aleph))]}$ on
`SimpConnAlmostAbelian ℵ`. -/
def modularFunc (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) : ℝ :=
  Real.exp (-2 * ((g.vert • jordanMatrix ℵ).map Complex.re).trace)
/-- Definitional unfolding of `modularFunc`. -/
theorem modularFunc_def (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    modularFunc ℵ g = Real.exp (-2 * ((g.vert • jordanMatrix ℵ).map Complex.re).trace) := by rfl
/-- Expression of `modularFunc ℵ g` via the real part of `g.vert * (jordanMatrix ℵ).trace`. -/
@[grind =] theorem modularFunc_eq_exp_re_trace (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    modularFunc ℵ g = Real.exp (-2 * (g.vert * (jordanMatrix ℵ).trace).re) := by
  rw [modularFunc_def, trace_map_re_smul_jordanMatrix]
/-- `modularFunc ℵ g` is strictly positive everywhere. -/
theorem modularFunc_pos (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) : 0 < modularFunc ℵ g :=
  Real.exp_pos _
/-- `modularFunc ℵ g` is nonnegative everywhere. -/
theorem modularFunc_nonneg (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) : 0 ≤ modularFunc ℵ g :=
  (modularFunc_pos ℵ g).le
/-- `modularFunc ℵ g` is nonzero everywhere. -/
theorem modularFunc_ne_zero (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) : modularFunc ℵ g ≠ 0 :=
  (modularFunc_pos ℵ g).ne'
/-- At the group identity `1`, `modularFunc ℵ 1 = 1`. -/
@[simp, grind =] theorem modularFunc_one (ℵ : MultFunc) : modularFunc ℵ 1 = 1 := by
  simp [modularFunc_eq_exp_re_trace]
/-- Multiplicativity `modularFunc ℵ (g * h) = modularFunc ℵ g * modularFunc ℵ h`. -/
@[simp, grind =] theorem modularFunc_mul (ℵ : MultFunc) (g h : SimpConnAlmostAbelian ℵ) :
    modularFunc ℵ (g * h) = modularFunc ℵ g * modularFunc ℵ h := by
  simp only [modularFunc_eq_exp_re_trace, SimpConnAlmostAbelian.vert_mul, add_mul, Complex.add_re]
  rw [← Real.exp_add]; congr 1; ring
/-- On group inverses, `modularFunc ℵ g⁻¹ = (modularFunc ℵ g)⁻¹`. -/
@[simp, grind =] theorem modularFunc_inv (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    modularFunc ℵ g⁻¹ = (modularFunc ℵ g)⁻¹ := by
  simp only [modularFunc_eq_exp_re_trace, SimpConnAlmostAbelian.vert_inv, neg_mul, Complex.neg_re,
    mul_neg, neg_neg, Real.exp_neg, inv_inv]
/-- `modularFunc ℵ` is continuous on `SimpConnAlmostAbelian ℵ`. -/
@[fun_prop] theorem continuous_modularFunc (ℵ : MultFunc) : Continuous (modularFunc ℵ) := by
  have hv : Continuous (fun g : SimpConnAlmostAbelian ℵ ↦ g.vert) := continuous_snd
  have hexp : Continuous (fun g : SimpConnAlmostAbelian ℵ ↦
      -2 * (g.vert * (jordanMatrix ℵ).trace).re) :=
    continuous_const.mul (Complex.continuous_re.comp (hv.mul continuous_const))
  exact (Real.continuous_exp.comp hexp).congr fun g ↦ (modularFunc_eq_exp_re_trace ℵ g).symm
/-- `modularFunc ℵ` is Borel measurable. -/
@[fun_prop] theorem measurable_modularFunc (ℵ : MultFunc) : Measurable (modularFunc ℵ) :=
  (continuous_modularFunc ℵ).measurable
/-- Real determinant $\det_{\mathbb{R}}(e^{s J(\aleph)}) = e^{2 \mathrm{tr}[\Re(s J(\aleph))]}$. -/
theorem det_restrictScalars_mulVecLin_expJ (ℵ : MultFunc) (s : ℂ) :
    LinearMap.det ((Matrix.mulVecLin (expJ ℵ s)).restrictScalars ℝ) =
      Real.exp (2 * ((s • jordanMatrix ℵ).map Complex.re).trace) := by
  rw [LinearMap.det_restrictScalars_eq_normSq,
    show Matrix.mulVecLin (expJ ℵ s) = Matrix.toLin' (expJ ℵ s) from rfl,
    LinearMap.det_toLin', det_expJ, Complex.normSq_eq_norm_sq, Complex.norm_exp, sq,
    ← Real.exp_add, trace_map_re_smul_jordanMatrix]
  congr 1; ring
/-- Absolute real Jacobian determinant of complex-linear multiplication by `expJ ℵ s`. -/
theorem abs_det_restrictScalars_mulVecLin_expJ (ℵ : MultFunc) (s : ℂ) :
    |LinearMap.det ((Matrix.mulVecLin (expJ ℵ s)).restrictScalars ℝ)| =
      Real.exp (2 * ((s • jordanMatrix ℵ).map Complex.re).trace) := by
  rw [det_restrictScalars_mulVecLin_expJ, abs_of_pos (Real.exp_pos _)]
private def mulVecExpJCLE (ℵ : MultFunc) (s : ℂ) :
    (Fin (multDim ℵ) → ℂ) ≃L[ℝ] (Fin (multDim ℵ) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (Matrix.mulVecLin (expJ ℵ s)).restrictScalars ℝ
      invFun := fun v ↦ expJ ℵ (-s) *ᵥ v
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec] }
/-- Pushing `rightHaarMeasure ℵ` forward by `(g * ·)` rescales it by `modularFunc ℵ g`. -/
theorem map_mul_left_rightHaarMeasure (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    Measure.map (g * ·) (rightHaarMeasure ℵ) =
      ENNReal.ofReal (modularFunc ℵ g) • rightHaarMeasure ℵ := by
  have h1 : Measure.map (fun v : Fin (multDim ℵ) → ℂ ↦ g.horiz + mulVecExpJCLE ℵ g.vert v)
      (MeasureTheory.volume : Measure (Fin (multDim ℵ) → ℂ)) =
        ENNReal.ofReal (modularFunc ℵ g) • MeasureTheory.volume := by
    rw [Measure.map_affine_addHaar_eq_smul MeasureTheory.volume (mulVecExpJCLE ℵ g.vert) g.horiz]
    have hdet : LinearMap.det ((mulVecExpJCLE ℵ g.vert : (Fin (multDim ℵ) → ℂ) →ₗ[ℝ]
        (Fin (multDim ℵ) → ℂ))) =
        Real.exp (2 * ((g.vert • jordanMatrix ℵ).map Complex.re).trace) :=
      det_restrictScalars_mulVecLin_expJ ℵ g.vert
    rw [hdet, abs_inv, abs_of_pos (Real.exp_pos _), ← Real.exp_neg, modularFunc_def]
    congr 3; ring
  have h2 := map_add_left_eq_self (MeasureTheory.volume : Measure ℂ) g.vert
  let f : ((Fin (multDim ℵ) → ℂ) × ℂ) → ((Fin (multDim ℵ) → ℂ) × ℂ) :=
    Prod.map (fun v ↦ g.horiz + mulVecExpJCLE ℵ g.vert v) (fun t ↦ g.vert + t)
  have hf : Measurable f := Measurable.prodMap (by fun_prop) (measurable_const_add g.vert)
  have hsymm : Measurable (SimpConnAlmostAbelian.toProd ℵ).symm := measurable_id
  rw [rightHaarMeasure_def, Measure.map_map (measurable_const_mul g) hsymm,
    show (g * ·) ∘ (SimpConnAlmostAbelian.toProd ℵ).symm =
      (SimpConnAlmostAbelian.toProd ℵ).symm ∘ f from rfl,
    ← Measure.map_map hsymm hf, ← Measure.map_smul _ hsymm.aemeasurable]
  congr 1
  rw [Measure.volume_eq_prod,
    ← Measure.map_prod_map _ _ (by fun_prop) (measurable_const_add g.vert), h1, h2,
    Measure.prod_smul_left]
/-- Left Haar measure $d\mu_L(v, t) = e^{-2 \mathrm{tr}[\Re(t J(\aleph))]} dv\,dt$ on
`SimpConnAlmostAbelian ℵ`, with density `modularFunc ℵ` relative to `rightHaarMeasure ℵ`. -/
def leftHaarMeasure (ℵ : MultFunc) : Measure (SimpConnAlmostAbelian ℵ) :=
  (rightHaarMeasure ℵ).withDensity (fun g ↦ ENNReal.ofReal (modularFunc ℵ g))
/-- Definitional unfolding of `leftHaarMeasure`. -/
theorem leftHaarMeasure_def (ℵ : MultFunc) : leftHaarMeasure ℵ =
      (rightHaarMeasure ℵ).withDensity (fun g ↦ ENNReal.ofReal (modularFunc ℵ g)) := by rfl
private def modularFuncNNReal (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) : ℝ≥0 :=
  ⟨modularFunc ℵ g, modularFunc_nonneg ℵ g⟩
private theorem continuous_modularFuncNNReal (ℵ : MultFunc) : Continuous (modularFuncNNReal ℵ) :=
  (continuous_modularFunc ℵ).subtype_mk _
private theorem ofReal_modularFunc_eq_coe (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    ENNReal.ofReal (modularFunc ℵ g) = (modularFuncNNReal ℵ g : ℝ≥0∞) :=
  ENNReal.ofReal_eq_coe_nnreal (modularFunc_nonneg ℵ g)
/-- `leftHaarMeasure ℵ` is left-invariant under group multiplication. -/
instance isMulLeftInvariant_leftHaarMeasure (ℵ : MultFunc) :
    (leftHaarMeasure ℵ).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.mulLeft g) (rightHaarMeasure ℵ)
      (fun x ↦ ENNReal.ofReal (modularFunc ℵ x))
    simp only [MeasurableEquiv.coe_mulLeft, MeasurableEquiv.symm_mulLeft] at h
    rw [leftHaarMeasure_def, h, map_mul_left_rightHaarMeasure ℵ g, withDensity_smul_measure]
    have hm : Measurable (fun y : SimpConnAlmostAbelian ℵ ↦
        ENNReal.ofReal (modularFunc ℵ (g⁻¹ * y))) :=
      ENNReal.measurable_ofReal.comp ((measurable_modularFunc ℵ).comp (measurable_const_mul g⁻¹))
    rw [← withDensity_smul _ hm]
    congr 1; ext y
    simp only [Pi.smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_mul (modularFunc_nonneg ℵ g), ← modularFunc_mul, mul_inv_cancel_left]
/-- `leftHaarMeasure ℵ` assigns finite measure to compact sets. -/
instance instIsFiniteMeasureOnCompactsLeftHaarMeasure (ℵ : MultFunc) :
    IsFiniteMeasureOnCompacts (leftHaarMeasure ℵ) := by
  have heq : leftHaarMeasure ℵ =
      (rightHaarMeasure ℵ).withDensity (fun g ↦ (modularFuncNNReal ℵ g : ℝ≥0∞)) := by
    simp_rw [leftHaarMeasure_def, ofReal_modularFunc_eq_coe]
  rw [heq]
  have : IsLocallyFiniteMeasure
      ((rightHaarMeasure ℵ).withDensity (fun g ↦ (modularFuncNNReal ℵ g : ℝ≥0∞))) :=
    IsLocallyFiniteMeasure.withDensity_coe (continuous_modularFuncNNReal ℵ)
  infer_instance
/-- `leftHaarMeasure ℵ` assigns positive measure to nonempty open sets. -/
instance instIsOpenPosMeasureLeftHaarMeasure (ℵ : MultFunc) :
    (leftHaarMeasure ℵ).IsOpenPosMeasure where
  open_pos U hU hne hzero := by
    have hac : rightHaarMeasure ℵ ≪ leftHaarMeasure ℵ := by
      rw [leftHaarMeasure_def]
      exact withDensity_absolutelyContinuous'
        (ENNReal.measurable_ofReal.comp (measurable_modularFunc ℵ)).aemeasurable
        (Filter.Eventually.of_forall fun g ↦ (ENNReal.ofReal_pos.mpr (modularFunc_pos ℵ g)).ne')
    exact hU.measure_ne_zero (rightHaarMeasure ℵ) hne (hac hzero)
/-- `leftHaarMeasure ℵ` is a genuine left Haar measure on `SimpConnAlmostAbelian ℵ`. -/
instance instIsHaarMeasureLeftHaarMeasure (ℵ : MultFunc) : (leftHaarMeasure ℵ).IsHaarMeasure where
/-- Pushing `leftHaarMeasure ℵ` forward by `(· * g)` rescales it by `modularFunc ℵ g⁻¹`. -/
theorem map_mul_right_leftHaarMeasure (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    Measure.map (· * g) (leftHaarMeasure ℵ) =
      ENNReal.ofReal (modularFunc ℵ g⁻¹) • leftHaarMeasure ℵ := by
  have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.mulRight g) (rightHaarMeasure ℵ)
    (fun x ↦ ENNReal.ofReal (modularFunc ℵ x))
  simp only [MeasurableEquiv.coe_mulRight, MeasurableEquiv.symm_mulRight] at h
  rw [leftHaarMeasure_def, h, map_mul_right_eq_self (rightHaarMeasure ℵ) g]
  have hm : Measurable (fun x : SimpConnAlmostAbelian ℵ ↦ ENNReal.ofReal (modularFunc ℵ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_modularFunc ℵ)
  rw [← withDensity_smul _ hm]
  congr 1; ext y; simp only [Pi.smul_apply, smul_eq_mul]
  rw [modularFunc_mul, mul_comm, ENNReal.ofReal_mul (modularFunc_nonneg ℵ g⁻¹)]
/-- Pushing `leftHaarMeasure ℵ` forward by `(· * g⁻¹)` rescales it by `modularFunc ℵ g`. -/
theorem map_mul_right_inv_leftHaarMeasure (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    Measure.map (· * g⁻¹) (leftHaarMeasure ℵ) =
      ENNReal.ofReal (modularFunc ℵ g) • leftHaarMeasure ℵ := by
  simpa using map_mul_right_leftHaarMeasure ℵ g⁻¹
/-- Radon–Nikodym derivative $\frac{d\mu_L}{d\mu_R}(g) = \Delta(g)$ almost everywhere. -/
theorem rnDeriv_leftHaarMeasure_rightHaarMeasure (ℵ : MultFunc) :
    (leftHaarMeasure ℵ).rnDeriv (rightHaarMeasure ℵ) =ᵐ[rightHaarMeasure ℵ]
      fun g ↦ ENNReal.ofReal (modularFunc ℵ g) :=
  Measure.rnDeriv_withDensity (rightHaarMeasure ℵ)
    (ENNReal.measurable_ofReal.comp (measurable_modularFunc ℵ))
/-- Mathlib's modular character evaluated at `g` equals `modularFunc ℵ g⁻¹`. -/
@[simp, grind =]
theorem modularCharacter_eq_modularFunc_inv (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    (Measure.modularCharacter g : ℝ) = modularFunc ℵ g⁻¹ := by
  let μ := leftHaarMeasure ℵ
  have h1 : Measure.map (· * g) μ = Measure.modularCharacter g • μ :=
    Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g
  have h2 : Measure.map (· * g) μ = modularFuncNNReal ℵ g⁻¹ • μ := by
    rw [map_mul_right_leftHaarMeasure ℵ g, ofReal_modularFunc_eq_coe, ENNReal.smul_def]
  have heq : Measure.modularCharacter g • μ = modularFuncNNReal ℵ g⁻¹ • μ := h1.symm.trans h2
  let K : TopologicalSpace.PositiveCompacts (SimpConnAlmostAbelian ℵ) := Classical.arbitrary _
  have hpos := isOpen_interior.measure_pos μ K.interior_nonempty
  have hK0 : μ K ≠ 0 := (hpos.trans_le (measure_mono interior_subset)).ne'
  have hKtop : μ K ≠ (⊤ : ℝ≥0∞) := K.isCompact.measure_lt_top.ne
  have hval := congrArg (fun ν : Measure _ ↦ ν K) heq
  simp only [_root_.smul_apply, Measure.nnreal_smul_coe_apply] at hval
  exact congrArg NNReal.toReal (ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hK0 hKtop).mp hval))
/-- Mathlib's modular character evaluated at `g⁻¹` recovers `modularFunc ℵ g`. -/
@[grind =]
theorem modularCharacter_inv_eq_modularFunc (ℵ : MultFunc) (g : SimpConnAlmostAbelian ℵ) :
    (Measure.modularCharacter g⁻¹ : ℝ) = modularFunc ℵ g := by
  rw [modularCharacter_eq_modularFunc_inv, inv_inv]
/-- Group inversion exchanges `leftHaarMeasure ℵ` with `rightHaarMeasure ℵ`. -/
@[simp] theorem inv_leftHaarMeasure (ℵ : MultFunc) :
    (leftHaarMeasure ℵ).inv = rightHaarMeasure ℵ := by
  rw [Measure.inv_eq_withDensity_modularCharacter_of_regular (leftHaarMeasure ℵ),
    leftHaarMeasure_def]
  have hm : Measurable (fun x : SimpConnAlmostAbelian ℵ ↦ (Measure.modularCharacter x : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp TauCeti.continuous_modularCharacter.measurable
  have hm0 : Measurable (fun x : SimpConnAlmostAbelian ℵ ↦ ENNReal.ofReal (modularFunc ℵ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_modularFunc ℵ)
  rw [← withDensity_mul _ hm0 hm]
  trans (rightHaarMeasure ℵ).withDensity 1
  · congr 1; ext x
    have hx : (Measure.modularCharacter x : ℝ≥0∞) = ENNReal.ofReal (modularFunc ℵ x⁻¹) := by
      rw [← ENNReal.ofReal_coe_nnreal, modularCharacter_eq_modularFunc_inv]
    rw [Pi.mul_apply, hx, ← ENNReal.ofReal_mul (modularFunc_nonneg ℵ x),
      ← modularFunc_mul, mul_inv_cancel, modularFunc_one, ENNReal.ofReal_one, Pi.one_apply]
  · exact withDensity_one
/-- Group inversion maps `rightHaarMeasure ℵ` to `leftHaarMeasure ℵ`. -/
@[simp]
theorem inv_rightHaarMeasure (ℵ : MultFunc) : (rightHaarMeasure ℵ).inv = leftHaarMeasure ℵ := by
  rw [← inv_leftHaarMeasure ℵ, Measure.inv_inv]

/-! ### 2. Left and right generator vector fields -/
/-- Index type `Fin (multDim ℵ) ⊕ Unit` for horizontal and vertical coordinates. -/
abbrev FrameIdx (ℵ : MultFunc) : Type := Fin (multDim ℵ) ⊕ Unit
/-- Canonical bijection between `FrameIdx ℵ` and `Fin (multDim ℵ + 1)`. -/
def frameIdxEquivFin (ℵ : MultFunc) : FrameIdx ℵ ≃ Fin (multDim ℵ + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin (multDim ℵ))) finOneEquiv.symm).trans finSumFinEquiv
@[simp] theorem frameIdxEquivFin_inl (ℵ : MultFunc) (i : Fin (multDim ℵ)) :
    frameIdxEquivFin ℵ (Sum.inl i) = Fin.castAdd 1 i := by simp [frameIdxEquivFin]
@[simp] theorem frameIdxEquivFin_inr (ℵ : MultFunc) (u : Unit) :
    frameIdxEquivFin ℵ (Sum.inr u) = Fin.natAdd (multDim ℵ) 0 := by
  simp only [frameIdxEquivFin, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]
  congr 1
/-- Complex linear isomorphism identifying `(Fin (multDim ℵ) → ℂ) × ℂ` with `FrameIdx ℵ → ℂ`. -/
def modelToFrameVec (ℵ : MultFunc) : ((Fin (multDim ℵ) → ℂ) × ℂ) ≃ₗ[ℂ] (FrameIdx ℵ → ℂ) where
  toFun p := Sum.elim p.1 (fun _ ↦ p.2)
  map_add' _ _ := by ext (_ | _) <;> rfl
  map_smul' _ _ := by ext (_ | _) <;> rfl
  invFun f := (fun i ↦ f (Sum.inl i), f (Sum.inr ()))
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext (_ | ⟨⟩) <;> rfl
@[simp, grind =] theorem modelToFrameVec_apply_inl (ℵ : MultFunc) (p : (Fin (multDim ℵ) → ℂ) × ℂ)
    (i : Fin (multDim ℵ)) : modelToFrameVec ℵ p (Sum.inl i) = p.1 i := by rfl

@[simp, grind =]
theorem modelToFrameVec_apply_inr (ℵ : MultFunc) (p : (Fin (multDim ℵ) → ℂ) × ℂ) (u : Unit) :
    modelToFrameVec ℵ p (Sum.inr u) = p.2 := by rfl
@[simp, grind =] theorem modelToFrameVec_symm_apply (ℵ : MultFunc) (f : FrameIdx ℵ → ℂ) :
    (modelToFrameVec ℵ).symm f = (fun i ↦ f (Sum.inl i), f (Sum.inr ())) := by rfl
/-- $(d+1) \times (d+1)$ block matrix $\begin{pmatrix} I & 0 \\ v^\top J(\aleph)^\top & 1
\end{pmatrix}$ representing $\mathcal{L}_X$ in row coordinates. -/
def leftGenMatrix (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun _ j ↦ (jordanMatrix ℵ *ᵥ v) j) 1
/-- Definitional unfolding of `leftGenMatrix`. -/
theorem leftGenMatrix_def (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) : leftGenMatrix ℵ v =
      Matrix.fromBlocks 1 0 (Matrix.of fun _ j ↦ (jordanMatrix ℵ *ᵥ v) j) 1 := by rfl
/-- The lower-left row block of `leftGenMatrix ℵ v` equals $v^\top J(\aleph)^\top$. -/
theorem leftGenMatrix_inr_inl (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) (u : Unit)
    (j : Fin (multDim ℵ)) :
    leftGenMatrix ℵ v (Sum.inr u) (Sum.inl j) = (Matrix.vecMul v (jordanMatrix ℵ).transpose) j := by
  simp [leftGenMatrix, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
/-- $(d+1) \times (d+1)$ block matrix $\begin{pmatrix} e^{t J(\aleph)^\top} & 0 \\ 0 & 1
\end{pmatrix}$ representing $\mathcal{R}_X$ in row coordinates. -/
def rightGenMatrix (ℵ : MultFunc) (t : ℂ) : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  Matrix.fromBlocks (expJ ℵ t).transpose 0 0 1
/-- Definitional unfolding of `rightGenMatrix`. -/
theorem rightGenMatrix_def (ℵ : MultFunc) (t : ℂ) :
    rightGenMatrix ℵ t = Matrix.fromBlocks (expJ ℵ t).transpose 0 0 1 := by rfl
/-- Left generator vector field $\mathcal{L}_X(p) = d(R_p)_1(X)$ (right-invariant). -/
def leftGenVecField (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) : TangentSpace 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) p :=
  mulRightInvariantVectorField (I := 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)) X p
/-- Real-manifold counterpart of `leftGenVecField`. -/
def leftGenVecFieldReal (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p :=
  mulRightInvariantVectorField (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) X p
/-- Right generator vector field $\mathcal{R}_X(p) = d(L_p)_1(X)$ (left-invariant). -/
def rightGenVecField (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) : TangentSpace 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) p :=
  mulInvariantVectorField (I := 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)) X p
/-- Real-manifold counterpart of `rightGenVecField`. -/
def rightGenVecFieldReal (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p :=
  mulInvariantVectorField (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) X p
/-- Coordinate formula $\mathcal{L}_{(u, s)}([v, t]) = (u + s J(\aleph) v, s)$. -/
@[simp, grind =] theorem leftGenVecField_coe (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) :
    tangentToModelC (leftGenVecField ℵ X p) =
      ((tangentToModelC X).1 + (tangentToModelC X).2 • (jordanMatrix ℵ *ᵥ p.horiz),
        (tangentToModelC X).2) := by
  rw [tangentToModelC, leftGenVecField, mulRightInvariantVectorField_apply,
    SimpConnAlmostAbelian.mfderiv_mul_right_complex_apply]
  apply Prod.ext <;> simp [tangentToModelC]
/-- Coordinate formula for `leftGenVecFieldReal ℵ X p`. -/
@[simp, grind =] theorem leftGenVecFieldReal_coe (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) :
    tangentToModel (leftGenVecFieldReal ℵ X p) =
      ((tangentToModel X).1 + (tangentToModel X).2 • (jordanMatrix ℵ *ᵥ p.horiz),
        (tangentToModel X).2) := by
  rw [tangentToModel, leftGenVecFieldReal, mulRightInvariantVectorField_apply,
    SimpConnAlmostAbelian.mfderiv_mul_right_real_apply]
  apply Prod.ext <;> simp [tangentToModel]
/-- Coordinate formula $\mathcal{R}_{(u, s)}([v, t]) = (e^{t J(\aleph)} u, s)$. -/
@[simp, grind =] theorem rightGenVecField_coe (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) :
    tangentToModelC (rightGenVecField ℵ X p) =
      (expJ ℵ p.vert *ᵥ (tangentToModelC X).1, (tangentToModelC X).2) := by
  rw [tangentToModelC, rightGenVecField, GroupLieAlgebra.mulInvariantVectorField_apply,
    SimpConnAlmostAbelian.mfderiv_mul_left_complex_apply]
  rfl
/-- Coordinate formula for `rightGenVecFieldReal ℵ X p`. -/
@[simp, grind =] theorem rightGenVecFieldReal_coe (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) :
    tangentToModel (rightGenVecFieldReal ℵ X p) =
      (expJ ℵ p.vert *ᵥ (tangentToModel X).1, (tangentToModel X).2) := by
  rw [tangentToModel, rightGenVecFieldReal, GroupLieAlgebra.mulInvariantVectorField_apply,
    SimpConnAlmostAbelian.mfderiv_mul_left_real_apply]
  rfl
private theorem tangentSpace_cast_coe {ℵ : MultFunc} {q : SimpConnAlmostAbelian ℵ}
    (hq : q = 1) (w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) q) :
    tangentToModel (Eq.mp (congrArg (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) hq) w) =
      tangentToModel w := by cases hq; rfl
private theorem hasMFDerivAt_toProd_real {ℵ : MultFunc} (q : SimpConnAlmostAbelian ℵ) :
    HasMFDerivAt 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (SimpConnAlmostAbelian.toProd ℵ) q (ContinuousLinearMap.id ℝ ((Fin (multDim ℵ) → ℂ) × ℂ)) :=
  ((ContinuousLinearMap.id ℝ ((Fin (multDim ℵ) → ℂ) × ℂ)).hasFDerivAt
    (x := SimpConnAlmostAbelian.toProd ℵ q)).hasMFDerivAt
private theorem hasDerivAt_toProd_of_hasMFDerivAt {ℵ : MultFunc}
    {γ : ℝ → SimpConnAlmostAbelian ℵ}
    {L : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (γ 0)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) γ 0 L) :
    HasDerivAt (fun τ : ℝ ↦ SimpConnAlmostAbelian.toProd ℵ (γ τ))
      (tangentToModel (L (1 : ℝ))) 0 := by
  let g := fun τ : ℝ ↦ SimpConnAlmostAbelian.toProd ℵ (γ τ)
  let idT : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (γ 0) →L[ℝ]
      TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (g 0) :=
    ContinuousLinearMap.id ℝ ((Fin (multDim ℵ) → ℂ) × ℂ)
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) g 0 (idT.comp L) :=
    (hasMFDerivAt_toProd_real (γ 0)).comp 0 hγ
  have hd : DifferentiableAt ℝ g 0 := hcomp.mdifferentiableAt.differentiableAt
  refine hd.hasFDerivAt.hasDerivAt.congr_deriv ?_
  have hv := DFunLike.congr_fun (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := g) (x := (0 : ℝ)))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, hcomp.mfderiv] at hv
  exact hv.symm.trans rfl
/-- Coordinate-velocity version of the 1-parameter curve formula for $\mathcal{L}_X$. -/
theorem hasDerivAt_curve_mul_right_of_hasDerivAt {ℵ : MultFunc}
    {γ : ℝ → SimpConnAlmostAbelian ℵ} (hγ0 : γ 0 = 1) {X : (Fin (multDim ℵ) → ℂ) × ℂ}
    (hγ : HasDerivAt (fun τ : ℝ ↦ SimpConnAlmostAbelian.toProd ℵ (γ τ)) X 0)
    (p : SimpConnAlmostAbelian ℵ) :
    HasDerivAt (fun τ : ℝ ↦ SimpConnAlmostAbelian.toProd ℵ (γ τ * p))
      (tangentToModelC (leftGenVecField ℵ (modelToTangentC 1 X) p)) 0 := by
  have hs0 : (SimpConnAlmostAbelian.toProd ℵ (γ 0)).2 = 0 := by rw [hγ0]; rfl
  have h1 : HasDerivAt (fun τ : ℝ ↦ (SimpConnAlmostAbelian.toProd ℵ (γ τ)).1) X.1 0 :=
    (ContinuousLinearMap.fst ℝ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun τ : ℝ ↦ (SimpConnAlmostAbelian.toProd ℵ (γ τ)).2) X.2 0 :=
    (ContinuousLinearMap.snd ℝ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hexp := ((hasDerivAt_expJ_mulVec ℵ p.horiz
    (SimpConnAlmostAbelian.toProd ℵ (γ 0)).2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 h2
  refine ((h1.add hexp).prodMk (h2.add_const p.vert)).congr_deriv ?_
  rw [hs0, expJ_zero, one_mul, leftGenVecField_coe, tangentToModelC_modelToTangentC]
  simp
/-- 1-parameter curve derivative formula $\left.\frac{d}{d\tau}\right|_{\tau=0} (\gamma(\tau) p) =
\mathcal{L}_X(p)$ for $\gamma(0) = 1$. -/
theorem hasDerivAt_curve_mul_right_eq_leftGenVecField {ℵ : MultFunc}
    {γ : ℝ → SimpConnAlmostAbelian ℵ} (hγ0 : γ 0 = 1)
    {L : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ]
      TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (γ 0)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) γ 0 L)
    (p : SimpConnAlmostAbelian ℵ) :
    HasDerivAt (fun τ : ℝ ↦ SimpConnAlmostAbelian.toProd ℵ (γ τ * p))
      (tangentToModel (leftGenVecFieldReal ℵ
        (Eq.mp (congrArg (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) hγ0)
          (L (1 : ℝ))) p)) 0 := by
  refine (hasDerivAt_curve_mul_right_of_hasDerivAt hγ0
    (hasDerivAt_toProd_of_hasMFDerivAt hγ) p).congr_deriv ?_
  rw [leftGenVecField_coe, leftGenVecFieldReal_coe, tangentToModelC_modelToTangentC,
    tangentSpace_cast_coe hγ0]
/-- Coordinate-velocity version of the 1-parameter curve formula for $\mathcal{R}_X$. -/
theorem hasDerivAt_curve_mul_left_of_hasDerivAt {ℵ : MultFunc}
    {γ : ℝ → SimpConnAlmostAbelian ℵ} {X : (Fin (multDim ℵ) → ℂ) × ℂ}
    (hγ : HasDerivAt (fun τ : ℝ ↦ SimpConnAlmostAbelian.toProd ℵ (γ τ)) X 0)
    (p : SimpConnAlmostAbelian ℵ) :
    HasDerivAt (fun τ : ℝ ↦ SimpConnAlmostAbelian.toProd ℵ (p * γ τ))
      (tangentToModelC (rightGenVecField ℵ (modelToTangentC 1 X) p)) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (SimpConnAlmostAbelian.toProd ℵ (γ τ)).1) X.1 0 :=
    (ContinuousLinearMap.fst ℝ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun τ : ℝ ↦ (SimpConnAlmostAbelian.toProd ℵ (γ τ)).2) X.2 0 :=
    (ContinuousLinearMap.snd ℝ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt 0 hγ
  let linCLM := (Matrix.mulVecLin (expJ ℵ p.vert)).toContinuousLinearMap.restrictScalars ℝ
  have hlin : HasDerivAt (fun τ : ℝ ↦
      expJ ℵ p.vert *ᵥ (SimpConnAlmostAbelian.toProd ℵ (γ τ)).1) (expJ ℵ p.vert *ᵥ X.1) 0 :=
    linCLM.hasFDerivAt.comp_hasDerivAt 0 h1
  refine ((hlin.const_add p.horiz).prodMk (h2.const_add p.vert)).congr_deriv ?_
  rw [rightGenVecField_coe, tangentToModelC_modelToTangentC]
/-- 1-parameter curve derivative formula $\left.\frac{d}{d\tau}\right|_{\tau=0} (p \gamma(\tau)) =
\mathcal{R}_X(p)$ for $\gamma(0) = 1$. -/
theorem hasDerivAt_curve_mul_left_eq_rightGenVecField {ℵ : MultFunc}
    {γ : ℝ → SimpConnAlmostAbelian ℵ} (hγ0 : γ 0 = 1)
    {L : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ]
      TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (γ 0)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) γ 0 L)
    (p : SimpConnAlmostAbelian ℵ) :
    HasDerivAt (fun τ : ℝ ↦ SimpConnAlmostAbelian.toProd ℵ (p * γ τ))
      (tangentToModel (rightGenVecFieldReal ℵ
        (Eq.mp (congrArg (TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) hγ0)
          (L (1 : ℝ))) p)) 0 := by
  refine (hasDerivAt_curve_mul_left_of_hasDerivAt
    (hasDerivAt_toProd_of_hasMFDerivAt hγ) p).congr_deriv ?_
  rw [rightGenVecField_coe, rightGenVecFieldReal_coe, tangentToModelC_modelToTangentC,
    tangentSpace_cast_coe hγ0]

/-- Row-vector matrix formula $\mathcal{L}_X([v, t]) = X \cdot \mathrm{leftGenMatrix}\ \aleph\ v$.
-/
theorem modelToFrameVec_leftGenVecField (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) :
    modelToFrameVec ℵ (tangentToModelC (leftGenVecField ℵ X p)) =
      Matrix.vecMul (modelToFrameVec ℵ (tangentToModelC X)) (leftGenMatrix ℵ p.horiz) := by
  ext (j | ⟨⟩) <;>
    simp [leftGenVecField_coe, leftGenMatrix, Matrix.vecMul, dotProduct, Matrix.one_apply]

/-- Row-vector matrix formula $\mathcal{R}_X([v, t]) = X \cdot \mathrm{rightGenMatrix}\ \aleph\ t$.
-/
theorem modelToFrameVec_rightGenVecField (ℵ : MultFunc)
    (X : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (p : SimpConnAlmostAbelian ℵ) :
    modelToFrameVec ℵ (tangentToModelC (rightGenVecField ℵ X p)) =
      Matrix.vecMul (modelToFrameVec ℵ (tangentToModelC X)) (rightGenMatrix ℵ p.vert) := by
  ext (j | ⟨⟩)
  · simp [rightGenVecField_coe, rightGenMatrix, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  · simp [rightGenVecField_coe, rightGenMatrix, Matrix.vecMul, dotProduct]

/-! ### 3. Global invariant holomorphic and antiholomorphic frames and coframes -/

/-- $(d+1) \times (d+1)$ block matrix $\begin{pmatrix} e^{t J(\aleph)} & 0 \\ 0 & 1 \end{pmatrix}$
whose columns form the left-invariant holomorphic vector field frame. -/
def leftInvVFMatrix (ℵ : MultFunc) (t : ℂ) : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  Matrix.fromBlocks (expJ ℵ t) 0 0 1
/-- `leftInvVFMatrix ℵ t` is the transpose of `rightGenMatrix ℵ t`. -/
theorem leftInvVFMatrix_eq_transpose_rightGenMatrix (ℵ : MultFunc) (t : ℂ) :
    leftInvVFMatrix ℵ t = (rightGenMatrix ℵ t).transpose := by
  simp [leftInvVFMatrix, rightGenMatrix, Matrix.fromBlocks_transpose]

/-- $(d+1) \times (d+1)$ block matrix $\begin{pmatrix} I & J(\aleph) v \\ 0 & 1 \end{pmatrix}$
whose columns form the right-invariant holomorphic vector field frame. -/
def rightInvVFMatrix (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) :
    Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  Matrix.fromBlocks 1 (Matrix.of fun i _ ↦ (jordanMatrix ℵ *ᵥ v) i) 0 1
/-- `rightInvVFMatrix ℵ v` is the transpose of `leftGenMatrix ℵ v`. -/
theorem rightInvVFMatrix_eq_transpose_leftGenMatrix (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) :
    rightInvVFMatrix ℵ v = (leftGenMatrix ℵ v).transpose := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [rightInvVFMatrix, leftGenMatrix, Matrix.one_apply, eq_comm]

/-- $(d+1) \times (d+1)$ block matrix $\begin{pmatrix} e^{-t J(\aleph)} & 0 \\ 0 & 1 \end{pmatrix}$
whose rows form the left-invariant holomorphic `1`-form coframe. -/
def leftInvFormMatrix (ℵ : MultFunc) (t : ℂ) : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  Matrix.fromBlocks (expJ ℵ (-t)) 0 0 1

/-- $(d+1) \times (d+1)$ block matrix $\begin{pmatrix} I & -J(\aleph) v \\ 0 & 1 \end{pmatrix}$
whose rows form the right-invariant holomorphic `1`-form coframe. -/
def rightInvFormMatrix (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) :
    Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  Matrix.fromBlocks 1 (Matrix.of fun i _ ↦ -((jordanMatrix ℵ *ᵥ v) i)) 0 1
/-- Left inverse identity `leftInvFormMatrix ℵ t * leftInvVFMatrix ℵ t = 1`. -/
@[simp, grind =] theorem leftInvFormMatrix_mul_leftInvVFMatrix (ℵ : MultFunc) (t : ℂ) :
    leftInvFormMatrix ℵ t * leftInvVFMatrix ℵ t = 1 := by
  simp [leftInvFormMatrix, leftInvVFMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
/-- Right inverse identity `leftInvVFMatrix ℵ t * leftInvFormMatrix ℵ t = 1`. -/
@[simp, grind =] theorem leftInvVFMatrix_mul_leftInvFormMatrix (ℵ : MultFunc) (t : ℂ) :
    leftInvVFMatrix ℵ t * leftInvFormMatrix ℵ t = 1 := by
  simp [leftInvVFMatrix, leftInvFormMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
/-- Left inverse identity `rightInvFormMatrix ℵ v * rightInvVFMatrix ℵ v = 1`. -/
@[simp, grind =]
theorem rightInvFormMatrix_mul_rightInvVFMatrix (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) :
    rightInvFormMatrix ℵ v * rightInvVFMatrix ℵ v = 1 := by
  rw [rightInvFormMatrix, rightInvVFMatrix, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> ext i j <;> simp
/-- Right inverse identity `rightInvVFMatrix ℵ v * rightInvFormMatrix ℵ v = 1`. -/
@[simp, grind =]
theorem rightInvVFMatrix_mul_rightInvFormMatrix (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) :
    rightInvVFMatrix ℵ v * rightInvFormMatrix ℵ v = 1 := by
  rw [rightInvVFMatrix, rightInvFormMatrix, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> ext i j <;> simp

/-- Standard complex basis vector at the identity indexed by `i : FrameIdx ℵ`. -/
def stdTangentBasis (ℵ : MultFunc) (i : FrameIdx ℵ) : (Fin (multDim ℵ) → ℂ) × ℂ :=
  (modelToFrameVec ℵ).symm (Pi.single i 1)
@[simp] theorem modelToFrameVec_stdTangentBasis (ℵ : MultFunc) (i : FrameIdx ℵ) :
    modelToFrameVec ℵ (stdTangentBasis ℵ i) = Pi.single i 1 :=
  (modelToFrameVec ℵ).apply_symm_apply _

/-- Global frame `leftHoloFrame ℵ j` ($X_j$) of left-invariant holomorphic vector fields. -/
def leftHoloFrame (ℵ : MultFunc) (j : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p :=
  mulInvariantVectorField (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ))
    (modelToTangent 1 (stdTangentBasis ℵ j)) p

/-- Global frame `rightHoloFrame ℵ j` of right-invariant holomorphic vector fields. -/
def rightHoloFrame (ℵ : MultFunc) (j : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p :=
  mulRightInvariantVectorField (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ))
    (modelToTangent 1 (stdTangentBasis ℵ j)) p
/-- `leftHoloFrame ℵ j` agrees in model coordinates with $\mathcal{R}_{e_j}$. -/
theorem leftHoloFrame_eq_rightGenVecField (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    tangentToModel (leftHoloFrame ℵ j p) =
      tangentToModelC (rightGenVecField ℵ (modelToTangentC 1 (stdTangentBasis ℵ j)) p) := by
  change tangentToModel (rightGenVecFieldReal ℵ (modelToTangent 1 (stdTangentBasis ℵ j)) p) = _
  rw [rightGenVecFieldReal_coe, rightGenVecField_coe]; simp
/-- `rightHoloFrame ℵ j` agrees in model coordinates with $\mathcal{L}_{e_j}$. -/
theorem rightHoloFrame_eq_leftGenVecField (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    tangentToModel (rightHoloFrame ℵ j p) =
      tangentToModelC (leftGenVecField ℵ (modelToTangentC 1 (stdTangentBasis ℵ j)) p) := by
  change tangentToModel (leftGenVecFieldReal ℵ (modelToTangent 1 (stdTangentBasis ℵ j)) p) = _
  rw [leftGenVecFieldReal_coe, leftGenVecField_coe]; simp

/-- Columns of `leftInvVFMatrix ℵ p.vert` give the coordinates of `leftHoloFrame ℵ j p`. -/
@[simp, grind =] theorem modelToFrameVec_leftHoloFrame (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    modelToFrameVec ℵ (tangentToModel (leftHoloFrame ℵ j p)) =
      fun i ↦ leftInvVFMatrix ℵ p.vert i j := by
  rw [leftHoloFrame_eq_rightGenVecField, modelToFrameVec_rightGenVecField,
    tangentToModelC_modelToTangentC, modelToFrameVec_stdTangentBasis,
    leftInvVFMatrix_eq_transpose_rightGenMatrix]
  ext i; simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Columns of `rightInvVFMatrix ℵ p.horiz` give the coordinates of `rightHoloFrame ℵ j p`. -/
@[simp, grind =] theorem modelToFrameVec_rightHoloFrame (ℵ : MultFunc) (j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    modelToFrameVec ℵ (tangentToModel (rightHoloFrame ℵ j p)) =
      fun i ↦ rightInvVFMatrix ℵ p.horiz i j := by
  rw [rightHoloFrame_eq_leftGenVecField, modelToFrameVec_leftGenVecField,
    tangentToModelC_modelToTangentC, modelToFrameVec_stdTangentBasis,
    rightInvVFMatrix_eq_transpose_leftGenMatrix]
  ext i; simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Left-invariance of `leftHoloFrame ℵ j` under the real differential of left translation. -/
@[simp] theorem mfderiv_mul_left_real_leftHoloFrame (ℵ : MultFunc) (j : FrameIdx ℵ)
    (g p : SimpConnAlmostAbelian ℵ) :
    mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (g * ·) p
        (leftHoloFrame ℵ j p) = leftHoloFrame ℵ j (g * p) := by
  let X₀ := modelToTangent 1 (stdTangentBasis ℵ j)
  change (mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (g * ·) p
      (leftHoloFrame ℵ j p) : (Fin (multDim ℵ) → ℂ) × ℂ) =
    tangentToModel (rightGenVecFieldReal ℵ X₀ (g * p))
  rw [SimpConnAlmostAbelian.mfderiv_mul_left_real_apply]
  change (expJ ℵ g.vert *ᵥ (tangentToModel (rightGenVecFieldReal ℵ X₀ p)).1,
      (tangentToModel (rightGenVecFieldReal ℵ X₀ p)).2) = _
  rw [rightGenVecFieldReal_coe, rightGenVecFieldReal_coe]
  ext; · simp [Matrix.mulVec_mulVec, expJ_add]
  · rfl

/-- Left-invariance of `leftHoloFrame ℵ j` under the complex differential of left translation. -/
@[simp] theorem mfderiv_mul_left_complex_leftHoloFrame (ℵ : MultFunc) (j : FrameIdx ℵ)
    (g p : SimpConnAlmostAbelian ℵ) :
    tangentToModelC (mfderiv 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)
        (g * ·) p (modelToTangentC p (tangentToModel (leftHoloFrame ℵ j p)))) =
      tangentToModel (leftHoloFrame ℵ j (g * p)) := by
  change (mfderiv 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (g * ·) p
      (modelToTangentC p (tangentToModel (leftHoloFrame ℵ j p))) :
      (Fin (multDim ℵ) → ℂ) × ℂ) = _
  rw [SimpConnAlmostAbelian.mfderiv_mul_left_complex_apply]
  have h := congrArg tangentToModel (mfderiv_mul_left_real_leftHoloFrame ℵ j g p)
  exact (SimpConnAlmostAbelian.mfderiv_mul_left_real_apply g p (leftHoloFrame ℵ j p)).symm.trans h

/-- Right-invariance of `rightHoloFrame ℵ j` under the real differential of right translation. -/
@[simp] theorem mfderiv_mul_right_real_rightHoloFrame (ℵ : MultFunc) (j : FrameIdx ℵ)
    (g p : SimpConnAlmostAbelian ℵ) :
    mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (· * g) p
        (rightHoloFrame ℵ j p) = rightHoloFrame ℵ j (p * g) := by
  let X₀ := modelToTangent 1 (stdTangentBasis ℵ j)
  change (mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (· * g) p
      (rightHoloFrame ℵ j p) : (Fin (multDim ℵ) → ℂ) × ℂ) =
    tangentToModel (leftGenVecFieldReal ℵ X₀ (p * g))
  rw [SimpConnAlmostAbelian.mfderiv_mul_right_real_apply]
  change ((tangentToModel (leftGenVecFieldReal ℵ X₀ p)).1 +
      (tangentToModel (leftGenVecFieldReal ℵ X₀ p)).2 •
        ((expJ ℵ p.vert * jordanMatrix ℵ) *ᵥ g.horiz),
      (tangentToModel (leftGenVecFieldReal ℵ X₀ p)).2) = _
  rw [leftGenVecFieldReal_coe, leftGenVecFieldReal_coe]
  ext a
  · simp only [SimpConnAlmostAbelian.horiz_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      (commute_expJ_jordanMatrix ℵ p.vert).eq, smul_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rfl

/-- Right-invariance of `rightHoloFrame ℵ j` under the complex differential of right translation. -/
@[simp] theorem mfderiv_mul_right_complex_rightHoloFrame (ℵ : MultFunc) (j : FrameIdx ℵ)
    (g p : SimpConnAlmostAbelian ℵ) :
    tangentToModelC (mfderiv 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)
        (· * g) p (modelToTangentC p (tangentToModel (rightHoloFrame ℵ j p)))) =
      tangentToModel (rightHoloFrame ℵ j (p * g)) := by
  change (mfderiv 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (· * g) p
      (modelToTangentC p (tangentToModel (rightHoloFrame ℵ j p))) :
      (Fin (multDim ℵ) → ℂ) × ℂ) = _
  rw [SimpConnAlmostAbelian.mfderiv_mul_right_complex_apply]
  have h := congrArg tangentToModel (mfderiv_mul_right_real_rightHoloFrame ℵ j g p)
  exact (SimpConnAlmostAbelian.mfderiv_mul_right_real_apply g p (rightHoloFrame ℵ j p)).symm.trans h
/-- `leftHoloFrame ℵ j` is holomorphic as a section of the complex tangent bundle. -/
theorem contMDiff_leftHoloFrame_complex (ℵ : MultFunc) (j : FrameIdx ℵ) :
    ContMDiff 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ).tangent ω
      (fun p : SimpConnAlmostAbelian ℵ ↦
        (mulInvariantVectorField (I := 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ))
          (modelToTangentC 1 (stdTangentBasis ℵ j)) p :
          TangentBundle 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))) := by
  have h := contMDiff_mulInvariantVectorField_modelSpace
    (I := 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)) (G := SimpConnAlmostAbelian ℵ) (m := ω) (n := ω)
    (by simp)
  exact h.comp (contMDiff_const.prodMk contMDiff_id)
/-- Coordinate map of `leftHoloFrame ℵ j` is holomorphic (`ContMDiff 𝓘(ℂ, _) 𝓘(ℂ, _) ω`). -/
theorem contMDiff_leftHoloFrame_coord_complex (ℵ : MultFunc) (j : FrameIdx ℵ) :
    ContMDiff 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) ω
      (fun p : SimpConnAlmostAbelian ℵ ↦ tangentToModel (leftHoloFrame ℵ j p)) := by
  have heq : (fun p : SimpConnAlmostAbelian ℵ ↦ tangentToModel (leftHoloFrame ℵ j p)) =
      fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦
        (expJ ℵ p.2 *ᵥ (stdTangentBasis ℵ j).1, (stdTangentBasis ℵ j).2) :=
    funext fun p ↦ rightGenVecFieldReal_coe ℵ (modelToTangent 1 (stdTangentBasis ℵ j)) p
  rw [heq]
  have h1 : ContDiff ℂ ω (fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦
      expJ ℵ p.2 *ᵥ (stdTangentBasis ℵ j).1) := by
    rw [contDiff_pi]; intro a; simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun b _ ↦
      ((contDiff_expJ_apply_complex ℵ a b).comp contDiff_snd).mul contDiff_const
  exact (h1.prodMk contDiff_const).contMDiff
/-- `rightHoloFrame ℵ j` is holomorphic as a section of the complex tangent bundle. -/
theorem contMDiff_rightHoloFrame_complex (ℵ : MultFunc) (j : FrameIdx ℵ) :
    ContMDiff 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ).tangent ω
      (fun p : SimpConnAlmostAbelian ℵ ↦
        (mulRightInvariantVectorField (I := 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ))
          (modelToTangentC 1 (stdTangentBasis ℵ j)) p :
          TangentBundle 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))) := by
  have h := contMDiff_mulRightInvariantVectorField_modelSpace
    (I := 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)) (G := SimpConnAlmostAbelian ℵ) (m := ω) (n := ω)
    (by simp)
  exact h.comp (contMDiff_const.prodMk contMDiff_id)
/-- Coordinate map of `rightHoloFrame ℵ j` is holomorphic (`ContMDiff 𝓘(ℂ, _) 𝓘(ℂ, _) ω`). -/
theorem contMDiff_rightHoloFrame_coord_complex (ℵ : MultFunc) (j : FrameIdx ℵ) :
    ContMDiff 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) ω
      (fun p : SimpConnAlmostAbelian ℵ ↦ tangentToModel (rightHoloFrame ℵ j p)) := by
  have heq : (fun p : SimpConnAlmostAbelian ℵ ↦ tangentToModel (rightHoloFrame ℵ j p)) =
      fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦
        ((stdTangentBasis ℵ j).1 + (stdTangentBasis ℵ j).2 • (jordanMatrix ℵ *ᵥ p.1),
          (stdTangentBasis ℵ j).2) :=
    funext fun p ↦ leftGenVecFieldReal_coe ℵ (modelToTangent 1 (stdTangentBasis ℵ j)) p
  rw [heq]
  have hlin : ContDiff ℂ ω (fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦ jordanMatrix ℵ *ᵥ p.1) :=
    ((Matrix.mulVecLin (jordanMatrix ℵ)).toContinuousLinearMap.contDiff).comp
      (contDiff_fst (E := Fin (multDim ℵ) → ℂ) (F := ℂ))
  exact ((contDiff_const.add ((contDiff_const (c := (stdTangentBasis ℵ j).2)).smul hlin)).prodMk
    contDiff_const).contMDiff

/-- Pointwise complex basis of `(Fin (multDim ℵ) → ℂ) × ℂ` formed by `{leftHoloFrame ℵ i p}`. -/
def leftHoloFrameBasis (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    Module.Basis (FrameIdx ℵ) ℂ ((Fin (multDim ℵ) → ℂ) × ℂ) :=
  let e : ((Fin (multDim ℵ) → ℂ) × ℂ) ≃ₗ[ℂ] ((Fin (multDim ℵ) → ℂ) × ℂ) :=
    { toLinearMap := (SimpConnAlmostAbelian.mulLeftLinearPartC ℵ p.vert).toLinearMap
      invFun := SimpConnAlmostAbelian.mulLeftLinearPartC ℵ (-p.vert)
      left_inv := fun x ↦ by ext <;> simp [Matrix.mulVec_mulVec]
      right_inv := fun x ↦ by ext <;> simp [Matrix.mulVec_mulVec] }
  (Pi.basisFun ℂ (FrameIdx ℵ)).map ((modelToFrameVec ℵ).symm.trans e)

@[simp]
theorem leftHoloFrameBasis_apply (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) (j : FrameIdx ℵ) :
    leftHoloFrameBasis ℵ p j = tangentToModel (leftHoloFrame ℵ j p) := by
  have h := rightGenVecFieldReal_coe ℵ (modelToTangent 1 (stdTangentBasis ℵ j)) p
  simpa [leftHoloFrameBasis, stdTangentBasis, leftHoloFrame, rightGenVecFieldReal] using h.symm

/-- Pointwise complex linear independence of `{leftHoloFrame ℵ j p}`. -/
theorem linearIndependent_leftHoloFrame (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    LinearIndependent ℂ (fun j : FrameIdx ℵ ↦ tangentToModel (leftHoloFrame ℵ j p)) := by
  simpa only [← leftHoloFrameBasis_apply] using (leftHoloFrameBasis ℵ p).linearIndependent

/-- Pointwise complex basis of `(Fin (multDim ℵ) → ℂ) × ℂ` formed by `{rightHoloFrame ℵ i p}`. -/
def rightHoloFrameBasis (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    Module.Basis (FrameIdx ℵ) ℂ ((Fin (multDim ℵ) → ℂ) × ℂ) :=
  let e : ((Fin (multDim ℵ) → ℂ) × ℂ) ≃ₗ[ℂ] ((Fin (multDim ℵ) → ℂ) × ℂ) :=
    { toLinearMap := (SimpConnAlmostAbelian.mulRightLinearPartC ℵ 0 p.horiz).toLinearMap
      invFun := SimpConnAlmostAbelian.mulRightLinearPartC ℵ 0 (-p.horiz)
      left_inv := fun x ↦ by ext a <;> simp [Matrix.mulVec_neg, smul_neg]
      right_inv := fun x ↦ by ext a <;> simp [Matrix.mulVec_neg, smul_neg] }
  (Pi.basisFun ℂ (FrameIdx ℵ)).map ((modelToFrameVec ℵ).symm.trans e)

@[simp]
theorem rightHoloFrameBasis_apply (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) (j : FrameIdx ℵ) :
    rightHoloFrameBasis ℵ p j = tangentToModel (rightHoloFrame ℵ j p) := by
  have h := leftGenVecFieldReal_coe ℵ (modelToTangent 1 (stdTangentBasis ℵ j)) p
  simpa [rightHoloFrameBasis, stdTangentBasis, rightHoloFrame, leftGenVecFieldReal] using h.symm

/-- Pointwise complex linear independence of `{rightHoloFrame ℵ j p}`. -/
theorem linearIndependent_rightHoloFrame (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    LinearIndependent ℂ (fun j : FrameIdx ℵ ↦ tangentToModel (rightHoloFrame ℵ j p)) := by
  simpa only [← rightHoloFrameBasis_apply] using (rightHoloFrameBasis ℵ p).linearIndependent

/-- Canonical smooth almost complex structure $J$ on `SimpConnAlmostAbelian ℵ`. -/
def almostComplexStruct (ℵ : MultFunc) :
    TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (SimpConnAlmostAbelian ℵ) :=
  TauCeti.SmoothAlmostComplexStructure.ofComplexManifold ((Fin (multDim ℵ) → ℂ) × ℂ)
    (SimpConnAlmostAbelian ℵ)
@[simp] theorem almostComplexStruct_apply (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (v : (Fin (multDim ℵ) → ℂ) × ℂ) : almostComplexStruct ℵ p v = Complex.I • v :=
  TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply p v
@[simp] theorem tangentToModel_almostComplexStruct (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    tangentToModel (almostComplexStruct ℵ p v) = Complex.I • tangentToModel v :=
  almostComplexStruct_apply ℵ p (tangentToModel v)

/-- Smooth complex-valued scalar maps $C^\infty(G, \mathbb{C})$ on `SimpConnAlmostAbelian ℵ`. -/
abbrev SmoothComplexMap (ℵ : MultFunc) : Type :=
  ContMDiffMap 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, ℂ) (SimpConnAlmostAbelian ℵ) ℂ ∞

/-- Smooth complex-valued `1`-forms on `SimpConnAlmostAbelian ℵ`. -/
abbrev SmoothComplexOneForm (ℵ : MultFunc) : Type :=
  TauCeti.SmoothForm 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) ℂ 1
private def coordCLM (ℵ : MultFunc) (a : FrameIdx ℵ) : ((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj a).comp (modelToFrameVec ℵ).toLinearMap)

@[simp] private theorem coordCLM_apply (ℵ : MultFunc) (a : FrameIdx ℵ)
    (w : (Fin (multDim ℵ) → ℂ) × ℂ) : coordCLM ℵ a w = modelToFrameVec ℵ w a := by rfl
private def coordAltAtOne (ℵ : MultFunc) (a : FrameIdx ℵ) :
    ((Fin (multDim ℵ) → ℂ) × ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin (multDim ℵ) → ℂ) × ℂ) ℂ (0 : Fin 1)
    ((coordCLM ℵ a).restrictScalars ℝ)
private theorem contMDiff_toProd_real (ℵ : MultFunc) :
    ContMDiff 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) ∞
      (SimpConnAlmostAbelian.toProd ℵ) :=
  (contDiff_id (𝕜 := ℝ) (E := (Fin (multDim ℵ) → ℂ) × ℂ) (n := ∞)).contMDiff

/-- Standard complex coordinate `1`-form $dz^a$ (`a : FrameIdx ℵ`) on `SimpConnAlmostAbelian ℵ`. -/
def coordHoloOneForm (ℵ : MultFunc) (a : FrameIdx ℵ) : SmoothComplexOneForm ℵ :=
  TauCeti.SmoothForm.mpullback (SimpConnAlmostAbelian.toProd ℵ) (contMDiff_toProd_real ℵ)
    (TauCeti.SmoothForm.const (coordAltAtOne ℵ a))

@[simp, grind =]
theorem coordHoloOneForm_apply (ℵ : MultFunc) (a : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (coordHoloOneForm ℵ a).1 p v = modelToFrameVec ℵ (tangentToModel (v 0)) a := by
  rw [coordHoloOneForm, TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.const_apply,
    (hasMFDerivAt_toProd_real p).mfderiv]
  rfl

/-- Conjugate coordinate `1`-form $d\overline{z}^a$ on `SimpConnAlmostAbelian ℵ`. -/
def coordAntiHoloOneForm (ℵ : MultFunc) (a : FrameIdx ℵ) : SmoothComplexOneForm ℵ :=
  TauCeti.SmoothForm.mapCoeff Complex.conjCLE.toContinuousLinearMap (coordHoloOneForm ℵ a)

@[simp, grind =]
theorem coordAntiHoloOneForm_apply (ℵ : MultFunc) (a : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (coordAntiHoloOneForm ℵ a).1 p v = conj (modelToFrameVec ℵ (tangentToModel (v 0)) a) := by
  simp [coordAntiHoloOneForm]

/-- Pointwise multiplication of a complex-valued smooth `k`-form by $f \in C^\infty(G, \mathbb{C})$.
-/
def smoothComplexSMul {ℵ : MultFunc} {k : ℕ} (f : SmoothComplexMap ℵ)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) ℂ k) :
    TauCeti.SmoothForm 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) ℂ k :=
  let fre : C^∞⟮𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ), SimpConnAlmostAbelian ℵ; ℝ⟯ :=
    ⟨fun p ↦ (f p).re, Complex.reCLM.contDiff.comp_contMDiff f.contMDiff⟩
  let fim : C^∞⟮𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ), SimpConnAlmostAbelian ℵ; ℝ⟯ :=
    ⟨fun p ↦ (f p).im, Complex.imCLM.contDiff.comp_contMDiff f.contMDiff⟩
  TauCeti.SmoothForm.funSMulₗ fre φ + Complex.I • TauCeti.SmoothForm.funSMulₗ fim φ
@[simp, grind =] theorem smoothComplexSMul_apply {ℵ : MultFunc} {k : ℕ} (f : SmoothComplexMap ℵ)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) ℂ k)
    (p : SimpConnAlmostAbelian ℵ) (v : Fin k → TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (smoothComplexSMul f φ).1 p v = f p * φ.1 p v := by
  let fre : C^∞⟮𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ), SimpConnAlmostAbelian ℵ; ℝ⟯ :=
    ⟨fun q ↦ (f q).re, Complex.reCLM.contDiff.comp_contMDiff f.contMDiff⟩
  let fim : C^∞⟮𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ), SimpConnAlmostAbelian ℵ; ℝ⟯ :=
    ⟨fun q ↦ (f q).im, Complex.imCLM.contDiff.comp_contMDiff f.contMDiff⟩
  have hre : (TauCeti.SmoothForm.funSMulₗ fre φ).1 p v = ((f p).re : ℂ) * φ.1 p v :=
    (DFunLike.congr_fun (congrFun (TauCeti.SmoothForm.coe_funSMulₗ fre φ) p) v).trans
      Complex.real_smul
  have him : (TauCeti.SmoothForm.funSMulₗ fim φ).1 p v = ((f p).im : ℂ) * φ.1 p v :=
    (DFunLike.congr_fun (congrFun (TauCeti.SmoothForm.coe_funSMulₗ fim φ) p) v).trans
      Complex.real_smul
  change (TauCeti.SmoothForm.funSMulₗ fre φ).1 p v +
      Complex.I * (TauCeti.SmoothForm.funSMulₗ fim φ).1 p v = f p * φ.1 p v
  rw [hre, him]; (conv_rhs => rw [← Complex.re_add_im (f p)]); ring
/-- Coordinate function $X^j_a([v, t]) = (\mathrm{leftInvFormMatrix}\ \aleph\ t)_{j, a}$. -/
def leftHoloCoframeCoordCoeff (ℵ : MultFunc) (j a : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) : ℂ :=
  leftInvFormMatrix ℵ p.vert j a
/-- Coordinate function $(X_R^j)_a([v, t]) = (\mathrm{rightInvFormMatrix}\ \aleph\ v)_{j, a}$. -/
def rightHoloCoframeCoordCoeff (ℵ : MultFunc) (j a : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) : ℂ := rightInvFormMatrix ℵ p.horiz j a

/-- Every coordinate function $X^j_a$ of `leftHoloCoframe` is holomorphic. -/
theorem contMDiff_leftHoloCoframeCoordCoeff_complex (ℵ : MultFunc) (j a : FrameIdx ℵ) :
    ContMDiff 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, ℂ) ω (leftHoloCoframeCoordCoeff ℵ j a) := by
  cases j with
  | inl i₁ =>
    cases a with
    | inl i₂ =>
      change ContMDiff 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, ℂ) ω
        (fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦ expJ ℵ (-p.2) i₁ i₂)
      exact ((contDiff_expJ_apply_complex ℵ i₁ i₂).comp contDiff_snd.neg).contMDiff
    | inr _ => exact contMDiff_const
  | inr _ => cases a <;> exact contMDiff_const

/-- Every coordinate function $(X_R^j)_a$ of `rightHoloCoframe` is holomorphic. -/
theorem contMDiff_rightHoloCoframeCoordCoeff_complex (ℵ : MultFunc) (j a : FrameIdx ℵ) :
    ContMDiff 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, ℂ) ω (rightHoloCoframeCoordCoeff ℵ j a) := by
  cases j with
  | inl i₁ =>
    cases a with
    | inl _ => exact contMDiff_const
    | inr _ =>
      change ContMDiff 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, ℂ) ω
        (fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦ -((jordanMatrix ℵ *ᵥ p.1) i₁))
      have hlin : ContDiff ℂ ω (fun p : (Fin (multDim ℵ) → ℂ) × ℂ ↦
          (jordanMatrix ℵ *ᵥ p.1) i₁) :=
        ((ContinuousLinearMap.proj i₁).comp
          (Matrix.mulVecLin (jordanMatrix ℵ)).toContinuousLinearMap).contDiff.comp contDiff_fst
      exact hlin.neg.contMDiff
  | inr _ => cases a <;> exact contMDiff_const

/-- Bundled smooth scalar function for `leftHoloCoframeCoordCoeff ℵ j a`. -/
def leftHoloCoframeCoordSmooth (ℵ : MultFunc) (j a : FrameIdx ℵ) : SmoothComplexMap ℵ :=
  ⟨leftHoloCoframeCoordCoeff ℵ j a, by
    let g : ((Fin (multDim ℵ) → ℂ) × ℂ) → ℂ := leftHoloCoframeCoordCoeff ℵ j a
    have hg : ContDiff ℂ ω g :=
      contMDiff_iff_contDiff.mp (contMDiff_leftHoloCoframeCoordCoeff_complex ℵ j a)
    exact ((hg.restrict_scalars ℝ).of_le le_top).contMDiff⟩

/-- Bundled smooth scalar function for `rightHoloCoframeCoordCoeff ℵ j a`. -/
def rightHoloCoframeCoordSmooth (ℵ : MultFunc) (j a : FrameIdx ℵ) : SmoothComplexMap ℵ :=
  ⟨rightHoloCoframeCoordCoeff ℵ j a, by
    let g : ((Fin (multDim ℵ) → ℂ) × ℂ) → ℂ := rightHoloCoframeCoordCoeff ℵ j a
    have hg : ContDiff ℂ ω g :=
      contMDiff_iff_contDiff.mp (contMDiff_rightHoloCoframeCoordCoeff_complex ℵ j a)
    exact ((hg.restrict_scalars ℝ).of_le le_top).contMDiff⟩

/-- Global left-invariant holomorphic `1`-form coframe `leftHoloCoframe ℵ i` ($X^i$). -/
def leftHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) : SmoothComplexOneForm ℵ :=
  TauCeti.leftInvariantForm (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) (G := SimpConnAlmostAbelian ℵ)
    (show GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) [⋀^Fin 1]→L[ℝ] ℂ
      from coordAltAtOne ℵ i)

/-- Global right-invariant holomorphic `1`-form coframe `rightHoloCoframe ℵ j`. -/
def rightHoloCoframe (ℵ : MultFunc) (j : FrameIdx ℵ) : SmoothComplexOneForm ℵ :=
  ∑ a : FrameIdx ℵ, smoothComplexSMul (rightHoloCoframeCoordSmooth ℵ j a) (coordHoloOneForm ℵ a)

/-- Global left-invariant antiholomorphic `(0, 1)`-coframe `leftAntiHoloCoframe ℵ i`
($\overline{X}^i$). -/
def leftAntiHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) : SmoothComplexOneForm ℵ :=
  TauCeti.SmoothForm.mapCoeff Complex.conjCLE.toContinuousLinearMap (leftHoloCoframe ℵ i)

/-- Global right-invariant antiholomorphic `(0, 1)`-coframe `rightAntiHoloCoframe ℵ i`. -/
def rightAntiHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) : SmoothComplexOneForm ℵ :=
  TauCeti.SmoothForm.mapCoeff Complex.conjCLE.toContinuousLinearMap (rightHoloCoframe ℵ i)

/-- Row-matrix evaluation formula for `leftHoloCoframe ℵ i` at `p`. -/
@[grind =]
theorem leftHoloCoframe_apply (ℵ : MultFunc) (i : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (leftHoloCoframe ℵ i).1 p v =
      ∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert i b *
        modelToFrameVec ℵ (tangentToModel (v 0)) b := by
  have hm : (mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (p⁻¹ * ·) p (v 0) : (Fin (multDim ℵ) → ℂ) × ℂ) =
      (expJ ℵ (-p.vert) *ᵥ (tangentToModel (v 0)).1, (tangentToModel (v 0)).2) :=
    SimpConnAlmostAbelian.mfderiv_mul_left_real_apply p⁻¹ p (v 0)
  change coordCLM ℵ i (mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
    𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (p⁻¹ * ·) p (v 0)) = _
  rw [hm]
  cases i with
  | inl a => simp [leftInvFormMatrix, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  | inr u => cases u; simp [leftInvFormMatrix, Fintype.sum_sum_type]

/-- Row-matrix evaluation formula for `rightHoloCoframe ℵ i` at `p`. -/
@[grind =]
theorem rightHoloCoframe_apply (ℵ : MultFunc) (i : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (rightHoloCoframe ℵ i).1 p v =
      ∑ b : FrameIdx ℵ, rightInvFormMatrix ℵ p.horiz i b *
        modelToFrameVec ℵ (tangentToModel (v 0)) b := by
  simp only [rightHoloCoframe, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply, smoothComplexSMul_apply, coordHoloOneForm_apply]
  rfl

@[grind =]
theorem leftAntiHoloCoframe_apply (ℵ : MultFunc) (i : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (leftAntiHoloCoframe ℵ i).1 p v = conj ((leftHoloCoframe ℵ i).1 p v) := by
  simp [leftAntiHoloCoframe]

@[simp, grind =]
theorem rightAntiHoloCoframe_apply (ℵ : MultFunc) (i : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (rightAntiHoloCoframe ℵ i).1 p v = conj ((rightHoloCoframe ℵ i).1 p v) := by
  simp [rightAntiHoloCoframe]

/-- Expansion $X^j = \sum_a X^j_a dz^a$ of `leftHoloCoframe ℵ j` in `coordHoloOneForm ℵ a`. -/
theorem leftHoloCoframe_eq_sum_coordHoloOneForm (ℵ : MultFunc) (j : FrameIdx ℵ) :
    leftHoloCoframe ℵ j =
      ∑ a : FrameIdx ℵ,
        smoothComplexSMul (leftHoloCoframeCoordSmooth ℵ j a) (coordHoloOneForm ℵ a) := by
  ext p v
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
    smoothComplexSMul_apply, coordHoloOneForm_apply, leftHoloCoframe_apply]
  rfl

/-- Expansion $X_R^j = \sum_a (X_R^j)_a dz^a$ of `rightHoloCoframe ℵ j` in `coordHoloOneForm ℵ a`.
-/
theorem rightHoloCoframe_eq_sum_coordHoloOneForm (ℵ : MultFunc) (j : FrameIdx ℵ) :
    rightHoloCoframe ℵ j =
      ∑ a : FrameIdx ℵ,
        smoothComplexSMul (rightHoloCoframeCoordSmooth ℵ j a) (coordHoloOneForm ℵ a) := by rfl

/-- Bundled smooth conjugate scalar function $\overline{X^j_a}$. -/
def leftAntiHoloCoframeCoordSmooth (ℵ : MultFunc) (j a : FrameIdx ℵ) : SmoothComplexMap ℵ :=
  ⟨fun p ↦ conj (leftHoloCoframeCoordSmooth ℵ j a p),
    (Complex.conjCLE.contDiff (n := ∞)).comp_contMDiff (leftHoloCoframeCoordSmooth ℵ j a).contMDiff⟩
/-- Expansion $\overline{X}^j = \sum_a \overline{X^j_a}\, d\overline{z}^a$ of
`leftAntiHoloCoframe ℵ j` in `coordAntiHoloOneForm ℵ a`. -/
theorem leftAntiHoloCoframe_eq_sum_coordAntiHoloOneForm (ℵ : MultFunc) (j : FrameIdx ℵ) :
    leftAntiHoloCoframe ℵ j =
      ∑ a : FrameIdx ℵ,
        smoothComplexSMul (leftAntiHoloCoframeCoordSmooth ℵ j a) (coordAntiHoloOneForm ℵ a) := by
  ext p v
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
    smoothComplexSMul_apply, coordAntiHoloOneForm_apply, leftAntiHoloCoframe_apply,
    leftHoloCoframe_apply, map_sum, map_mul]
  rfl
/-- Every `leftHoloCoframe ℵ i` is left-invariant (`TauCeti.SmoothForm.IsLeftInvariant`). -/
theorem isLeftInvariant_leftHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) :
    (leftHoloCoframe ℵ i).IsLeftInvariant := TauCeti.isLeftInvariant_leftInvariantForm _
/-- Every `leftAntiHoloCoframe ℵ i` is left-invariant (`TauCeti.SmoothForm.IsLeftInvariant`). -/
theorem isLeftInvariant_leftAntiHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) :
    (leftAntiHoloCoframe ℵ i).IsLeftInvariant := fun g ↦ by
  rw [leftAntiHoloCoframe, TauCeti.SmoothForm.mpullback_mapCoeff,
    isLeftInvariant_leftHoloCoframe ℵ i g]
/-- Every `rightHoloCoframe ℵ i` is right-invariant under `SmoothForm.mpullback (· * g)`. -/
@[simp] theorem mpullback_mul_right_rightHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ)
    (g : SimpConnAlmostAbelian ℵ) :
    TauCeti.SmoothForm.mpullback (· * g) contMDiff_mul_right (rightHoloCoframe ℵ i) =
      rightHoloCoframe ℵ i := by
  ext p v
  rw [TauCeti.SmoothForm.mpullback_apply, rightHoloCoframe_apply, rightHoloCoframe_apply]
  have hmfd : tangentToModel (mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (· * g) p (v 0)) =
      ((tangentToModel (v 0)).1 +
        (tangentToModel (v 0)).2 • ((expJ ℵ p.vert * jordanMatrix ℵ) *ᵥ g.horiz),
        (tangentToModel (v 0)).2) :=
    SimpConnAlmostAbelian.mfderiv_mul_right_real_apply g p (v 0)
  change (∑ b : FrameIdx ℵ, rightInvFormMatrix ℵ (p * g).horiz i b *
      modelToFrameVec ℵ (tangentToModel (mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
        𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (· * g) p (v 0))) b) = _
  rw [hmfd]
  cases i with
  | inl a =>
    simp only [Fintype.sum_sum_type, rightInvFormMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      modelToFrameVec_apply_inl, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Fintype.univ_punit,
      Finset.sum_singleton, modelToFrameVec_apply_inr, SimpConnAlmostAbelian.horiz_mul,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, (commute_expJ_jordanMatrix ℵ p.vert).eq,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | inr u => cases u; simp [Fintype.sum_sum_type, rightInvFormMatrix]
/-- Every `rightAntiHoloCoframe ℵ i` is right-invariant under `SmoothForm.mpullback (· * g)`. -/
@[simp] theorem mpullback_mul_right_rightAntiHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ)
    (g : SimpConnAlmostAbelian ℵ) :
    TauCeti.SmoothForm.mpullback (· * g) contMDiff_mul_right (rightAntiHoloCoframe ℵ i) =
      rightAntiHoloCoframe ℵ i := by
  rw [rightAntiHoloCoframe, TauCeti.SmoothForm.mpullback_mapCoeff,
    mpullback_mul_right_rightHoloCoframe]
/-- Every `coordHoloOneForm ℵ a` has bidegree `(1, 0)`. -/
theorem isOfType_coordHoloOneForm (ℵ : MultFunc) (a : FrameIdx ℵ) :
    (coordHoloOneForm ℵ a).IsOfType (almostComplexStruct ℵ) 1 0 := by
  rw [TauCeti.SmoothForm.isOfType_one_zero_iff]; intro p v
  rw [coordHoloOneForm_apply, coordHoloOneForm_apply, Matrix.cons_val_zero, Matrix.cons_val_zero,
    tangentToModel_almostComplexStruct, map_smul]; rfl
/-- Every `coordAntiHoloOneForm ℵ a` has bidegree `(0, 1)`. -/
theorem isOfType_coordAntiHoloOneForm (ℵ : MultFunc) (a : FrameIdx ℵ) :
    (coordAntiHoloOneForm ℵ a).IsOfType (almostComplexStruct ℵ) 0 1 :=
  (isOfType_coordHoloOneForm ℵ a).mapCoeff_of_map_smul_conj fun _ _ ↦ by simp
/-- Every `leftHoloCoframe ℵ i` has bidegree `(1, 0)` for `almostComplexStruct ℵ`. -/
theorem isOfType_leftHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) :
    (leftHoloCoframe ℵ i).IsOfType (almostComplexStruct ℵ) 1 0 := by
  rw [TauCeti.SmoothForm.isOfType_one_zero_iff]; intro p v
  rw [leftHoloCoframe_apply, leftHoloCoframe_apply, Matrix.cons_val_zero, Matrix.cons_val_zero,
    tangentToModel_almostComplexStruct, map_smul]
  change (∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert i b *
      (Complex.I • modelToFrameVec ℵ (tangentToModel v)) b) =
    Complex.I * ∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert i b *
      modelToFrameVec ℵ (tangentToModel v) b
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Every `rightHoloCoframe ℵ i` has bidegree `(1, 0)` for `almostComplexStruct ℵ`. -/
theorem isOfType_rightHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) :
    (rightHoloCoframe ℵ i).IsOfType (almostComplexStruct ℵ) 1 0 := by
  rw [TauCeti.SmoothForm.isOfType_one_zero_iff]; intro p v
  rw [rightHoloCoframe_apply, rightHoloCoframe_apply, Matrix.cons_val_zero, Matrix.cons_val_zero,
    tangentToModel_almostComplexStruct, map_smul]
  change (∑ b : FrameIdx ℵ, rightInvFormMatrix ℵ p.horiz i b *
      (Complex.I • modelToFrameVec ℵ (tangentToModel v)) b) =
    Complex.I * ∑ b : FrameIdx ℵ, rightInvFormMatrix ℵ p.horiz i b *
      modelToFrameVec ℵ (tangentToModel v) b
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Every `leftAntiHoloCoframe ℵ i` has bidegree `(0, 1)` for `almostComplexStruct ℵ`. -/
theorem isOfType_leftAntiHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) :
    (leftAntiHoloCoframe ℵ i).IsOfType (almostComplexStruct ℵ) 0 1 :=
  (isOfType_leftHoloCoframe ℵ i).mapCoeff_of_map_smul_conj fun _ _ ↦ by simp
/-- Every `rightAntiHoloCoframe ℵ i` has bidegree `(0, 1)` for `almostComplexStruct ℵ`. -/
theorem isOfType_rightAntiHoloCoframe (ℵ : MultFunc) (i : FrameIdx ℵ) :
    (rightAntiHoloCoframe ℵ i).IsOfType (almostComplexStruct ℵ) 0 1 :=
  (isOfType_rightHoloCoframe ℵ i).mapCoeff_of_map_smul_conj fun _ _ ↦ by simp

/-- Kronecker duality between `leftHoloCoframe ℵ i` and `leftHoloFrame ℵ j` at every `p`. -/
@[simp, grind =] theorem leftHoloCoframe_apply_leftHoloFrame (ℵ : MultFunc) (i j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    (leftHoloCoframe ℵ i).1 p ![leftHoloFrame ℵ j p] = if i = j then 1 else 0 := by
  rw [leftHoloCoframe_apply, Matrix.cons_val_zero, modelToFrameVec_leftHoloFrame]
  change (leftInvFormMatrix ℵ p.vert * leftInvVFMatrix ℵ p.vert) i j = _
  rw [leftInvFormMatrix_mul_leftInvVFMatrix, Matrix.one_apply]

/-- Kronecker duality between `rightHoloCoframe ℵ i` and `rightHoloFrame ℵ j` at every `p`. -/
@[simp, grind =] theorem rightHoloCoframe_apply_rightHoloFrame (ℵ : MultFunc) (i j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    (rightHoloCoframe ℵ i).1 p ![rightHoloFrame ℵ j p] = if i = j then 1 else 0 := by
  rw [rightHoloCoframe_apply, Matrix.cons_val_zero, modelToFrameVec_rightHoloFrame]
  change (rightInvFormMatrix ℵ p.horiz * rightInvVFMatrix ℵ p.horiz) i j = _
  rw [rightInvFormMatrix_mul_rightInvVFMatrix, Matrix.one_apply]

/-- Kronecker evaluation of `leftAntiHoloCoframe ℵ i` on `leftHoloFrame ℵ j`. -/
@[simp, grind =] theorem leftAntiHoloCoframe_apply_leftHoloFrame (ℵ : MultFunc) (i j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    (leftAntiHoloCoframe ℵ i).1 p ![leftHoloFrame ℵ j p] = if i = j then 1 else 0 := by
  rw [leftAntiHoloCoframe_apply, leftHoloCoframe_apply_leftHoloFrame]; split_ifs <;> simp

/-- Every tangent vector `v` at `p` expands in `leftHoloFrame` via `leftHoloCoframe`. -/
theorem sum_leftHoloCoframe_smul_leftHoloFrame (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    ∑ k : FrameIdx ℵ, ((leftHoloCoframe ℵ k).1 p ![v] : ℂ) •
      tangentToModel (leftHoloFrame ℵ k p) = tangentToModel v := by
  apply (modelToFrameVec ℵ).injective; ext i
  have hterm : ∀ k : FrameIdx ℵ,
      modelToFrameVec ℵ (((leftHoloCoframe ℵ k).1 p ![v] : ℂ) •
        tangentToModel (leftHoloFrame ℵ k p)) i =
      (∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert k b *
        modelToFrameVec ℵ (tangentToModel v) b) * leftInvVFMatrix ℵ p.vert i k := fun k ↦ by
    let c : ℂ := (leftHoloCoframe ℵ k).1 p ![v]
    change modelToFrameVec ℵ (c • tangentToModel (leftHoloFrame ℵ k p)) i = _
    rw [map_smul, modelToFrameVec_leftHoloFrame, Pi.smul_apply, smul_eq_mul]
    simp [c, leftHoloCoframe_apply]
  simp only [map_sum, Finset.sum_apply, hterm]
  calc
    ∑ k : FrameIdx ℵ, (∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert k b *
        modelToFrameVec ℵ (tangentToModel v) b) * leftInvVFMatrix ℵ p.vert i k
      = ∑ k : FrameIdx ℵ, ∑ b : FrameIdx ℵ, leftInvFormMatrix ℵ p.vert k b *
          modelToFrameVec ℵ (tangentToModel v) b * leftInvVFMatrix ℵ p.vert i k := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    _ = ∑ b : FrameIdx ℵ, ∑ k : FrameIdx ℵ, leftInvVFMatrix ℵ p.vert i k *
          leftInvFormMatrix ℵ p.vert k b * modelToFrameVec ℵ (tangentToModel v) b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ b : FrameIdx ℵ, (∑ k : FrameIdx ℵ, leftInvVFMatrix ℵ p.vert i k *
          leftInvFormMatrix ℵ p.vert k b) * modelToFrameVec ℵ (tangentToModel v) b := by
        refine Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ b : FrameIdx ℵ, (leftInvVFMatrix ℵ p.vert * leftInvFormMatrix ℵ p.vert) i b *
          modelToFrameVec ℵ (tangentToModel v) b := rfl
    _ = modelToFrameVec ℵ (tangentToModel v) i := by
        rw [leftInvVFMatrix_mul_leftInvFormMatrix]; simp [Matrix.one_apply]

/-! ### 4. Complexified `(1, 0)` and `(0, 1)` pairings and `(0, 1)`-form frame expansion -/

/-- Evaluating the complexified extension of any `(1, 0)`-form `α` on the `(1, 0)`-part of `v`
equals `α.1 p ![v]`. -/
theorem liftBaseChangeFinOne_holomorphicPart_of_isOfType_one_zero {ℵ : MultFunc}
    {α : SmoothComplexOneForm ℵ} (hα : α.IsOfType (almostComplexStruct ℵ) 1 0)
    (p : SimpConnAlmostAbelian ℵ) (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (α.1 p).liftBaseChangeFinOne ℂ
        (((almostComplexStruct ℵ).almostComplexStructureAt p).holomorphicPart v) =
      α.1 p ![v] := by
  symm
  nth_rw 1 [← hα.typeProjection_self]
  rw [TauCeti.SmoothAlmostComplexStructure.coe_typeProjection]
  exact ContinuousLinearMap.typeProjection_one_zero_apply_eq_liftBaseChangeFinOne
    (fun x ↦ ((almostComplexStruct ℵ).almostComplexStructureAt_apply p x).symm) (α.1 p) v

/-- Evaluating the complexified extension of any `(1, 0)`-form `α` on the `(0, 1)`-part of `v`
vanishes. -/
theorem liftBaseChangeFinOne_antiholomorphicPart_of_isOfType_one_zero {ℵ : MultFunc}
    {α : SmoothComplexOneForm ℵ} (hα : α.IsOfType (almostComplexStruct ℵ) 1 0)
    (p : SimpConnAlmostAbelian ℵ) (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (α.1 p).liftBaseChangeFinOne ℂ
        (((almostComplexStruct ℵ).almostComplexStructureAt p).antiholomorphicPart v) = 0 := by
  have h0 : (((almostComplexStruct ℵ).typeProjection 0 1 α).1 p) ![v] = 0 := by
    rw [hα.typeProjection_of_ne (by decide)]; rfl
  rw [← h0, TauCeti.SmoothAlmostComplexStructure.coe_typeProjection]
  exact (ContinuousLinearMap.typeProjection_zero_one_apply_eq_liftBaseChangeFinOne
    (fun x ↦ ((almostComplexStruct ℵ).almostComplexStructureAt_apply p x).symm) (α.1 p) v).symm

/-- Evaluating the complexified extension of any `(0, 1)`-form `η` on the `(1, 0)`-part of `v`
vanishes. -/
theorem liftBaseChangeFinOne_holomorphicPart_of_isOfType_zero_one {ℵ : MultFunc}
    {η : SmoothComplexOneForm ℵ} (hη : η.IsOfType (almostComplexStruct ℵ) 0 1)
    (p : SimpConnAlmostAbelian ℵ) (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (η.1 p).liftBaseChangeFinOne ℂ
        (((almostComplexStruct ℵ).almostComplexStructureAt p).holomorphicPart v) = 0 := by
  have h0 : (((almostComplexStruct ℵ).typeProjection 1 0 η).1 p) ![v] = 0 := by
    rw [hη.typeProjection_of_ne (by decide)]; rfl
  rw [← h0, TauCeti.SmoothAlmostComplexStructure.coe_typeProjection]
  exact (ContinuousLinearMap.typeProjection_one_zero_apply_eq_liftBaseChangeFinOne
    (fun x ↦ ((almostComplexStruct ℵ).almostComplexStructureAt_apply p x).symm) (η.1 p) v).symm

/-- Evaluating the complexified extension of any `(0, 1)`-form `η` on the `(0, 1)`-part of `v`
equals `η.1 p ![v]`. -/
theorem liftBaseChangeFinOne_antiholomorphicPart_of_isOfType_zero_one {ℵ : MultFunc}
    {η : SmoothComplexOneForm ℵ} (hη : η.IsOfType (almostComplexStruct ℵ) 0 1)
    (p : SimpConnAlmostAbelian ℵ) (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p) :
    (η.1 p).liftBaseChangeFinOne ℂ
        (((almostComplexStruct ℵ).almostComplexStructureAt p).antiholomorphicPart v) =
      η.1 p ![v] := by
  symm
  nth_rw 1 [← hη.typeProjection_self]
  rw [TauCeti.SmoothAlmostComplexStructure.coe_typeProjection]
  exact ContinuousLinearMap.typeProjection_zero_one_apply_eq_liftBaseChangeFinOne
    (fun x ↦ ((almostComplexStruct ℵ).almostComplexStructureAt_apply p x).symm) (η.1 p) v

/-- Complexified Kronecker duality of `leftHoloCoframe ℵ i` on the `(1, 0)`-part of
`leftHoloFrame ℵ j`. -/
@[grind =]
theorem leftHoloCoframe_liftBaseChangeFinOne_holomorphicPart (ℵ : MultFunc) (i j : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    ((leftHoloCoframe ℵ i).1 p).liftBaseChangeFinOne ℂ
        (((almostComplexStruct ℵ).almostComplexStructureAt p).holomorphicPart
          (leftHoloFrame ℵ j p)) = if i = j then 1 else 0 := by
  rw [liftBaseChangeFinOne_holomorphicPart_of_isOfType_one_zero (isOfType_leftHoloCoframe ℵ i),
    leftHoloCoframe_apply_leftHoloFrame]

/-- Complexified Kronecker duality of `leftAntiHoloCoframe ℵ i` on the `(0, 1)`-part of
`leftHoloFrame ℵ j`. -/
@[grind =] theorem leftAntiHoloCoframe_liftBaseChangeFinOne_antiholomorphicPart (ℵ : MultFunc)
    (i j : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    ((leftAntiHoloCoframe ℵ i).1 p).liftBaseChangeFinOne ℂ
        (((almostComplexStruct ℵ).almostComplexStructureAt p).antiholomorphicPart
          (leftHoloFrame ℵ j p)) = if i = j then 1 else 0 := by
  rw [liftBaseChangeFinOne_antiholomorphicPart_of_isOfType_zero_one
      (isOfType_leftAntiHoloCoframe ℵ i), leftAntiHoloCoframe_apply_leftHoloFrame]
private theorem contMDiff_apply_leftHoloFrame (ℵ : MultFunc) (φ : SmoothComplexOneForm ℵ)
    (k : FrameIdx ℵ) :
    ContMDiff 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, ℂ) ∞
      (fun p : SimpConnAlmostAbelian ℵ ↦ (φ.1 p ![leftHoloFrame ℵ k p] : ℂ)) := by
  have hv : ContMDiff 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ).tangent ∞
      (fun p : SimpConnAlmostAbelian ℵ ↦
        (leftHoloFrame ℵ k p :
          TangentBundle 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))) :=
    contMDiff_mulInvariantVectorField_infty (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ))
      (modelToTangent 1 (stdTangentBasis ℵ k))
  have happly := φ.contMDiff.continuousAlternatingMap_bundle_apply
    (b := id) (v := fun (_ : Fin 1) p ↦ leftHoloFrame ℵ k p) (fun _ ↦ hv)
  intro p₀
  have hp := (Bundle.contMDiffAt_totalSpace_iff (IM := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ))
    (IB := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) (n := ∞)).mp (happly p₀)
  simpa [Bundle.Trivial.eq_trivialization, Matrix.vec_single_eq_const] using hp.2

/-- Smooth coefficient function $c_k(p) = \eta_p(\overline{X_k}_p)$ of a smooth `1`-form `η` along
the complexified `(0, 1)` frame. -/
def antiHoloFrameCoeff (ℵ : MultFunc) (η : SmoothComplexOneForm ℵ) (k : FrameIdx ℵ) :
    SmoothComplexMap ℵ :=
  ⟨fun p ↦ ((almostComplexStruct ℵ).typeProjection 0 1 η).1 p ![leftHoloFrame ℵ k p],
    contMDiff_apply_leftHoloFrame ℵ ((almostComplexStruct ℵ).typeProjection 0 1 η) k⟩
/-- `antiHoloFrameCoeff ℵ η k p` equals the complexified evaluation of `η.1 p` on
`((almostComplexStruct ℵ).almostComplexStructureAt p).antiholomorphicPart (leftHoloFrame ℵ k p)`. -/
@[simp, grind =]
theorem antiHoloFrameCoeff_apply (ℵ : MultFunc) (η : SmoothComplexOneForm ℵ) (k : FrameIdx ℵ)
    (p : SimpConnAlmostAbelian ℵ) :
    antiHoloFrameCoeff ℵ η k p =
      (η.1 p).liftBaseChangeFinOne ℂ
        (((almostComplexStruct ℵ).almostComplexStructureAt p).antiholomorphicPart
          (leftHoloFrame ℵ k p)) := by
  change ((almostComplexStruct ℵ).typeProjection 0 1 η).1 p ![leftHoloFrame ℵ k p] = _
  rw [TauCeti.SmoothAlmostComplexStructure.coe_typeProjection]
  exact ContinuousLinearMap.typeProjection_zero_one_apply_eq_liftBaseChangeFinOne
    (fun x ↦ ((almostComplexStruct ℵ).almostComplexStructureAt_apply p x).symm)
    (η.1 p) (leftHoloFrame ℵ k p)
private theorem map_complex_smul_of_isOfType_zero_one {ℵ : MultFunc}
    {η : SmoothComplexOneForm ℵ} (hη : η.IsOfType (almostComplexStruct ℵ) 0 1)
    (p : SimpConnAlmostAbelian ℵ) (z : ℂ) (u : (Fin (multDim ℵ) → ℂ) × ℂ) :
    (TauCeti.SmoothForm.degreeOneEquiv η p) (modelToTangent p (z • u)) =
      conj z * (TauCeti.SmoothForm.degreeOneEquiv η p) (modelToTangent p u) := by
  have hz : z • u = z.re • u + z.im • (Complex.I • u) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let l := TauCeti.SmoothForm.degreeOneEquiv η p
  have hJ : l (modelToTangent p (Complex.I • u)) = -Complex.I * l (modelToTangent p u) := by
    have h := (TauCeti.SmoothForm.isOfType_zero_one_iff.mp hη) p (modelToTangent p u)
    rw [← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
      ← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec] at h
    have hJu : almostComplexStruct ℵ p (modelToTangent p u) = modelToTangent p (Complex.I • u) :=
      almostComplexStruct_apply ℵ p u
    rw [hJu] at h
    simpa [l, neg_smul, smul_eq_mul] using h
  have hlin : l (modelToTangent p (z.re • u + z.im • (Complex.I • u))) =
      (z.re : ℂ) * l (modelToTangent p u) + (z.im : ℂ) * l (modelToTangent p (Complex.I • u)) := by
    change l (z.re • modelToTangent p u + z.im • modelToTangent p (Complex.I • u)) = _
    rw [map_add, map_smul, map_smul]; simp [Complex.real_smul]
  change l (modelToTangent p (z • u)) = conj z * l (modelToTangent p u)
  rw [hz, hlin, hJ]
  conv_rhs => rw [← Complex.re_add_im z]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Every smooth `(0, 1)`-form `η` on `SimpConnAlmostAbelian ℵ` expands as
$\eta = \sum_j c_j \overline{X}^j$ with $c_k = \mathrm{antiHoloFrameCoeff}\ \aleph\ \eta\ k$. -/
theorem eq_sum_leftAntiHoloCoframe_of_isOfType_zero_one {ℵ : MultFunc}
    {η : SmoothComplexOneForm ℵ} (hη : η.IsOfType (almostComplexStruct ℵ) 0 1) :
    η = ∑ j : FrameIdx ℵ, smoothComplexSMul (antiHoloFrameCoeff ℵ η j)
      (leftAntiHoloCoframe ℵ j) := by
  ext p v
  have hv0 : v = ![v 0] := funext fun idx ↦ by fin_cases idx; rfl
  rw [hv0]
  let l := TauCeti.SmoothForm.degreeOneEquiv η p
  have hl : ∀ w : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) p, η.1 p ![w] = l w :=
    fun w ↦ (TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec η p w).symm
  have hexp : v 0 = modelToTangent p
      (∑ k : FrameIdx ℵ, ((leftHoloCoframe ℵ k).1 p ![v 0] : ℂ) •
        tangentToModel (leftHoloFrame ℵ k p)) := by
    rw [sum_leftHoloCoframe_smul_leftHoloFrame, modelToTangent_tangentToModel]
  have hsum_tang : modelToTangent p
      (∑ k : FrameIdx ℵ, ((leftHoloCoframe ℵ k).1 p ![v 0] : ℂ) •
        tangentToModel (leftHoloFrame ℵ k p)) =
      ∑ k : FrameIdx ℵ, modelToTangent p
        (((leftHoloCoframe ℵ k).1 p ![v 0] : ℂ) • tangentToModel (leftHoloFrame ℵ k p)) := rfl
  conv_lhs => rw [hl (v 0), hexp, hsum_tang, map_sum]
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
    smoothComplexSMul_apply, antiHoloFrameCoeff_apply,
    liftBaseChangeFinOne_antiholomorphicPart_of_isOfType_zero_one hη, leftAntiHoloCoframe_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let cj : ℂ := (leftHoloCoframe ℵ j).1 p ![v 0]
  have hsmul := map_complex_smul_of_isOfType_zero_one hη p cj (tangentToModel (leftHoloFrame ℵ j p))
  change l (modelToTangent p (cj • tangentToModel (leftHoloFrame ℵ j p))) =
    η.1 p ![leftHoloFrame ℵ j p] * conj cj
  rw [hsmul, modelToTangent_tangentToModel, hl (leftHoloFrame ℵ j p), mul_comm]

/-- Unique global `(0, 1)`-coframe expansion: every smooth `(0, 1)`-form `η` admits a unique family
of smooth complex coefficient functions `c` with $\eta = \sum_j c_j \overline{X}^j$, given by
evaluation along the complexified `(0, 1)` frame. -/
theorem existsUnique_leftAntiHoloCoframe_expansion {ℵ : MultFunc}
    {η : SmoothComplexOneForm ℵ} (hη : η.IsOfType (almostComplexStruct ℵ) 0 1) :
    ∃! c : FrameIdx ℵ → SmoothComplexMap ℵ,
      η = ∑ j : FrameIdx ℵ, smoothComplexSMul (c j) (leftAntiHoloCoframe ℵ j) ∧
        ∀ k p, c k p =
          (η.1 p).liftBaseChangeFinOne ℂ
            (((almostComplexStruct ℵ).almostComplexStructureAt p).antiholomorphicPart
              (leftHoloFrame ℵ k p)) := by
  refine ⟨antiHoloFrameCoeff ℵ η,
    ⟨eq_sum_leftAntiHoloCoframe_of_isOfType_zero_one hη, antiHoloFrameCoeff_apply ℵ η⟩, ?_⟩
  intro c ⟨hsum, _⟩; funext k; ext p
  have heval : η.1 p ![leftHoloFrame ℵ k p] =
      (∑ j : FrameIdx ℵ, smoothComplexSMul (c j) (leftAntiHoloCoframe ℵ j)).1 p
        ![leftHoloFrame ℵ k p] := by rw [← hsum]
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
    smoothComplexSMul_apply, leftAntiHoloCoframe_apply_leftHoloFrame, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
  rw [antiHoloFrameCoeff_apply,
    liftBaseChangeFinOne_antiholomorphicPart_of_isOfType_zero_one hη, heval]

/-- Pointwise uniqueness of coefficients in `leftAntiHoloCoframe`: if
$\eta = \sum_j c_j \overline{X}^j$, then `c k = antiHoloFrameCoeff ℵ η k`. -/
theorem eq_antiHoloFrameCoeff_of_eq_sum {ℵ : MultFunc}
    {η : SmoothComplexOneForm ℵ} {c : FrameIdx ℵ → SmoothComplexMap ℵ}
    (hsum : η = ∑ j : FrameIdx ℵ, smoothComplexSMul (c j) (leftAntiHoloCoframe ℵ j))
    (k : FrameIdx ℵ) (p : SimpConnAlmostAbelian ℵ) :
    c k p =
      (η.1 p).liftBaseChangeFinOne ℂ
        (((almostComplexStruct ℵ).almostComplexStructureAt p).antiholomorphicPart
          (leftHoloFrame ℵ k p)) := by
  have hη : η.IsOfType (almostComplexStruct ℵ) 0 1 := by
    rw [hsum]
    have hterm : ∀ j ∈ (Finset.univ : Finset (FrameIdx ℵ)),
        (smoothComplexSMul (c j) (leftAntiHoloCoframe ℵ j)).IsOfType
          (almostComplexStruct ℵ) 0 1 := by
      intro j _
      rw [TauCeti.SmoothForm.isOfType_zero_one_iff]; intro q v
      have hj : ((leftAntiHoloCoframe ℵ j).1 q ![almostComplexStruct ℵ q v] : ℂ) =
          -Complex.I * ((leftAntiHoloCoframe ℵ j).1 q ![v] : ℂ) := by
        simpa [neg_smul, smul_eq_mul] using
          (TauCeti.SmoothForm.isOfType_zero_one_iff.mp (isOfType_leftAntiHoloCoframe ℵ j)) q v
      rw [smoothComplexSMul_apply, smoothComplexSMul_apply]
      let z1 : ℂ := (leftAntiHoloCoframe ℵ j).1 q ![almostComplexStruct ℵ q v]
      let z2 : ℂ := (leftAntiHoloCoframe ℵ j).1 q ![v]
      change c j q * z1 = -Complex.I * (c j q * z2)
      change z1 = -Complex.I * z2 at hj
      rw [hj]; ring
    exact Finset.sum_induction _
      (fun φ : SmoothComplexOneForm ℵ ↦ φ.IsOfType (almostComplexStruct ℵ) 0 1)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) (by simp) hterm
  have heval : η.1 p ![leftHoloFrame ℵ k p] =
      (∑ j : FrameIdx ℵ, smoothComplexSMul (c j) (leftAntiHoloCoframe ℵ j)).1 p
        ![leftHoloFrame ℵ k p] := by rw [← hsum]
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
    smoothComplexSMul_apply, leftAntiHoloCoframe_apply_leftHoloFrame, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
  rw [liftBaseChangeFinOne_antiholomorphicPart_of_isOfType_zero_one hη, heval]

end Papers.arxiv_2308_09203

end
