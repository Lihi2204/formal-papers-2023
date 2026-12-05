module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HausdorffYoungLp
public import Papers.arxiv_2311_05095.RieszPotential
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Bochner–Fourier Transforms on $L^p$ and Schwartz Riesz Potential Properties

This module builds on `Papers.«arxiv-2311.05095».RieszPotential` to formalize the unitary
angular-frequency Bochner–Fourier transforms on Schwartz space and $L^p(\mathbb{R}^n)$
($1 \le p \le 2$), together with Theorem 3.1 `(iii)` (eq. `(3.4)`) on smoothness,
Fourier representation, and exact cocompact decay of Riesz potentials of Schwartz and compactly
supported smooth functions from Christoph Fischbacher, Fritz Gesztesy, and Roger Nichols,
*"A Bessel Analog of the Riesz Composition Formula"* (`arXiv:2311.05095v1`,
`main.tex`), under standard Lean axioms. Theorem 3.1 `(iv)` and
equations `(3.9)`–`(3.10)` continue in `Papers.«arxiv-2311.05095».RieszPotentialL2`.

## Main declarations

* **Schwartz and $L^p$ Bochner–Fourier transforms**: `bochnerFourierSchwartzCLM`,
  `bochnerFourierInvSchwartzCLM`, `bochnerFourierSchwartzCLE`, `bochnerFourierLp`,
  `bochnerFourierLp_two_eq`, `bochnerFourierLp_eq_bochnerPlancherelEquiv_of_memLp_two`.
* **Schwartz decay & Theorem 3.1 `(iii)` (`(3.4)`)**:
  `integrable_rieszPotentialKernel_mul_schwartz`, `contDiff_rieszPotentialIntegral_schwartz`,
  `contDiff_rieszPotentialIntegral_testFunction`,
  `tendsto_rpow_mul_rieszPotentialIntegral_cocompact`, `isBigO_rieszPotentialIntegral_cocompact`,
  `integrable_laplacianNegPowSymbol_mul_bochnerFourier_schwartz`,
  `bochnerFourierInv_laplacianNegPowSymbol_mul_schwartz`, and
  `rieszPotentialIntegral_eq_bochnerFourierInv_testFunction`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Appendix A, eq. `(A.1)` (lines 1278–1284): `bochnerFourierSchwartzCLM`,
  `bochnerFourierInvSchwartzCLM`, `bochnerFourierLp`.
* Section 3, Theorem 3.1 `(iii)` (eq. `(3.4)`, lines 896–901):
  `contDiff_rieszPotentialIntegral_schwartz`, `contDiff_rieszPotentialIntegral_testFunction`,
  `tendsto_rpow_mul_rieszPotentialIntegral_cocompact`, `isBigO_rieszPotentialIntegral_cocompact`,
  `bochnerFourierInv_laplacianNegPowSymbol_mul_schwartz`,
  `rieszPotentialIntegral_eq_bochnerFourierInv_testFunction`.

## Formalization notes

None (the Theorem 3.1 `(i)`–`(ii)` discrepancies are documented in `RieszPotential.lean`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ContDiff Distributions ENNReal FourierTransform LinearPMap
open scoped NNReal Real SchwartzMap

namespace Papers.arxiv_2311_05095

/-! ### 1. Bochner–Fourier Transforms on Schwartz Space and $L^p$ (`1 ≤ p ≤ 2`) -/

section BochnerFourierSchwartzLp

/-- Unitary angular-frequency Bochner–Fourier transform on `𝓢(ℝⁿ, ℂ)`. -/
def bochnerFourierSchwartzCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  let twoPiInv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))
  (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ twoPiInv).comp
      (SchwartzMap.fourierTransformCLM ℂ))

/-- Definitional unfolding of `bochnerFourierSchwartzCLM`. -/
theorem bochnerFourierSchwartzCLM_def (n : ℕ) :
    bochnerFourierSchwartzCLM n =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft
            (Units.mk0 (2 * Real.pi)⁻¹ (by positivity)))).comp
          (SchwartzMap.fourierTransformCLM ℂ)) :=
  rfl

/-- Pointwise agreement of `bochnerFourierSchwartzCLM` with `MeasureTheory.bochnerFourier`. -/
@[simp, grind =]
theorem bochnerFourierSchwartzCLM_apply (n : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    bochnerFourierSchwartzCLM n f ξ = MeasureTheory.bochnerFourier (f : _ → ℂ) ξ := by
  rw [bochnerFourierSchwartzCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.fourierTransformCLM_apply, MeasureTheory.bochnerFourier_eq_smul_fourier,
    finrank_euclideanSpace_fin, Complex.real_smul, SchwartzMap.fourier_coe]
  rfl

/-- Unitary angular-frequency inverse Bochner–Fourier transform on `𝓢(ℝⁿ, ℂ)`. -/
def bochnerFourierInvSchwartzCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  let negMap : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negMap).comp (bochnerFourierSchwartzCLM n)

/-- Definitional unfolding of `bochnerFourierInvSchwartzCLM`. -/
theorem bochnerFourierInvSchwartzCLM_def (n : ℕ) :
    bochnerFourierInvSchwartzCLM n =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ
          (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv).comp
        (bochnerFourierSchwartzCLM n) :=
  rfl

/-- Pointwise agreement of `bochnerFourierInvSchwartzCLM` with `MeasureTheory.bochnerFourierInv`. -/
@[simp, grind =]
theorem bochnerFourierInvSchwartzCLM_apply (n : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    bochnerFourierInvSchwartzCLM n f x = MeasureTheory.bochnerFourierInv (f : _ → ℂ) x := by
  rw [bochnerFourierInvSchwartzCLM_def, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  dsimp only [Function.comp_apply]
  rw [bochnerFourierSchwartzCLM_apply, MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg]
  rfl

/-- `bochnerFourierInvSchwartzCLM` is left inverse to `bochnerFourierSchwartzCLM` on `𝓢(ℝⁿ, ℂ)`. -/
@[simp]
theorem bochnerFourierInvSchwartzCLM_bochnerFourierSchwartzCLM (n : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierInvSchwartzCLM n (bochnerFourierSchwartzCLM n f) = f := by
  ext x
  rw [bochnerFourierInvSchwartzCLM_apply, MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg]
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (bochnerFourierSchwartzCLM n f) ξ) =
      fun ξ ↦ MeasureTheory.bochnerFourier (f : _ → ℂ) ξ :=
    funext (bochnerFourierSchwartzCLM_apply n f)
  have hflip : MeasureTheory.bochnerFourier (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (bochnerFourierSchwartzCLM n f) ξ) (-x) =
      MeasureTheory.bochnerFourier (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.bochnerFourier (f : _ → ℂ) (-ξ)) x := by
    rw [hfun, MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def]
    congr 1
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [inner_neg_left, inner_neg_right]
  rw [hflip, MeasureTheory.Lp.bochnerFourier_bochnerFourier_neg_schwartz]

/-- `bochnerFourierSchwartzCLM` is left inverse to `bochnerFourierInvSchwartzCLM` on `𝓢(ℝⁿ, ℂ)`. -/
@[simp]
theorem bochnerFourierSchwartzCLM_bochnerFourierInvSchwartzCLM (n : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierSchwartzCLM n (bochnerFourierInvSchwartzCLM n f) = f := by
  let negMap : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
  let Rf := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negMap f
  have h1 : bochnerFourierInvSchwartzCLM n f = bochnerFourierSchwartzCLM n Rf := by
    ext ξ
    rw [bochnerFourierInvSchwartzCLM_apply, bochnerFourierSchwartzCLM_apply,
      MeasureTheory.bochnerFourierInv_def, MeasureTheory.bochnerFourier_def]
    congr 1
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Rf, negMap, inner_neg_left]
  rw [h1]
  have hinv := bochnerFourierInvSchwartzCLM_bochnerFourierSchwartzCLM n Rf
  have h2 : ∀ y, bochnerFourierInvSchwartzCLM n (bochnerFourierSchwartzCLM n Rf) y =
      (bochnerFourierSchwartzCLM n (bochnerFourierSchwartzCLM n Rf)) (-y) := fun y ↦ rfl
  ext x
  have hpt := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ g (-x)) hinv
  rw [h2 (-x), neg_neg] at hpt
  simpa [Rf, negMap] using hpt

/-- `bochnerFourierSchwartzCLM n` as a continuous linear equivalence on `𝓢(ℝⁿ, ℂ)`. -/
def bochnerFourierSchwartzCLE (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun := bochnerFourierSchwartzCLM n
  invFun := bochnerFourierInvSchwartzCLM n
  map_add' := (bochnerFourierSchwartzCLM n).map_add
  map_smul' := (bochnerFourierSchwartzCLM n).map_smul
  left_inv := bochnerFourierInvSchwartzCLM_bochnerFourierSchwartzCLM n
  right_inv := bochnerFourierSchwartzCLM_bochnerFourierInvSchwartzCLM n
  continuous_toFun := (bochnerFourierSchwartzCLM n).continuous
  continuous_invFun := (bochnerFourierInvSchwartzCLM n).continuous

@[simp, grind =]
theorem bochnerFourierSchwartzCLE_apply (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierSchwartzCLE n f = bochnerFourierSchwartzCLM n f := rfl

@[simp, grind =]
theorem bochnerFourierSchwartzCLE_symm_apply (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (bochnerFourierSchwartzCLE n).symm f = bochnerFourierInvSchwartzCLM n f := rfl

/-- Bounded angular-frequency Bochner–Fourier operator `L^p(ℝⁿ) →L L^{p'}(ℝⁿ)` for `1 ≤ p ≤ 2`. -/
def bochnerFourierLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ p.conjExponent (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
    ((Lp.compOfMapLeSmul ℂ (measurable_const_smul (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume
        (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le).comp
      (MeasureTheory.fourierTransformLp (EuclideanSpace ℝ (Fin n)) p hp₂))

/-- Definitional unfolding of `bochnerFourierLp`. -/
theorem bochnerFourierLp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    bochnerFourierLp n p hp₂ =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
        ((Lp.compOfMapLeSmul ℂ (measurable_const_smul (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top
          (Measure.map_addHaar_smul volume
            (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le).comp
          (MeasureTheory.fourierTransformLp (EuclideanSpace ℝ (Fin n)) p hp₂)) :=
  rfl

/-- On Schwartz functions, `bochnerFourierLp` equals `(bochnerFourierSchwartzCLM n φ).toLp`. -/
@[simp]
theorem bochnerFourierLp_toLp_schwartz (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierLp n p hp₂ (φ.toLp p volume) =
      (bochnerFourierSchwartzCLM n φ).toLp p.conjExponent volume := by
  rw [bochnerFourierLp_def, smul_apply, ContinuousLinearMap.comp_apply,
    MeasureTheory.fourierTransformLp_toLp_schwartz]
  apply Lp.ext
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • ξ)
      volume volume := Measure.quasiMeasurePreserving_smul volume hc
  have h1 := Lp.coeFn_smul (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
    (Lp.compOfMapLeSmul ℂ (measurable_const_smul (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume
        (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le
      ((𝓕 φ).toLp p.conjExponent volume))
  have h2 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul (2 * Real.pi)⁻¹)
    ENNReal.ofReal_ne_top
    (Measure.map_addHaar_smul volume
      (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le
    ((𝓕 φ).toLp p.conjExponent volume)
  have h3 := hqmp.ae_eq_comp ((𝓕 φ).coeFn_toLp p.conjExponent volume)
  have h4 := (bochnerFourierSchwartzCLM n φ).coeFn_toLp p.conjExponent volume
  filter_upwards [h1, h2, h3, h4] with ξ hx1 hx2 hx3 hx4
  dsimp only [Function.comp_apply] at hx2 hx3
  rw [hx1, Pi.smul_apply, hx2, hx3, hx4, bochnerFourierSchwartzCLM_apply,
    MeasureTheory.bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin,
    SchwartzMap.fourier_coe, Complex.real_smul, smul_eq_mul]

/-- At `p = 2`, `bochnerFourierLp` coincides with `MeasureTheory.Lp.bochnerPlancherelEquiv`. -/
theorem bochnerFourierLp_two_eq (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (bochnerFourierLp n 2 le_rfl f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f :
        EuclideanSpace ℝ (Fin n) → ℂ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ff := MeasureTheory.fourierTransformLp E 2 le_rfl f
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * Real.pi)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hF_ae : (Ff : E → ℂ) =ᵐ[volume] (𝓕 f : Lp ℂ 2 volume) :=
    MeasureTheory.fourierTransformLp_two_eq f
  have hsm := Lp.coeFn_smul (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
    (Lp.compOfMapLeSmul ℂ (measurable_const_smul (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume
        (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le Ff)
  have hc' := Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul (2 * Real.pi)⁻¹)
    ENNReal.ofReal_ne_top
    (Measure.map_addHaar_smul volume
      (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le Ff
  have hcomp := hqmp.ae_eq_comp hF_ae
  have hdil := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ)
    (2 * Real.pi)⁻¹ hc (𝓕 f)
  filter_upwards [hsm, hc', hcomp, hdil] with ξ h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h2 h3
  rw [bochnerFourierLp_def, smul_apply, ContinuousLinearMap.comp_apply]
  rw [h1, Pi.smul_apply, h2, h3]
  rw [MeasureTheory.Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  change _ = (⇑(MeasureTheory.Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (𝓕 f))) ξ
  rw [h4, finrank_euclideanSpace_fin]
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le,
    Complex.real_smul, smul_eq_mul, neg_div]

/-- If `f` lies in both `L^p(ℝⁿ)` (`1 ≤ p ≤ 2`) and `L²(ℝⁿ)`, then `bochnerFourierLp` agrees
almost everywhere with `bochnerPlancherelEquiv`. -/
theorem bochnerFourierLp_eq_bochnerPlancherelEquiv_of_memLp_two (n : ℕ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp₂ : p ≤ 2) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hfp : MemLp f p volume) (hf₂ : MemLp f 2 volume) :
    (bochnerFourierLp n p hp₂ (hfp.toLp f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ (hf₂.toLp f) :
        EuclideanSpace ℝ (Fin n) → ℂ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Fp := MeasureTheory.fourierTransformLp E p hp₂ (hfp.toLp f)
  let F2 := MeasureTheory.fourierTransformLp E 2 le_rfl (hf₂.toLp f)
  have h_same_distr : (hfp.toLp f : 𝓢'(E, ℂ)) = (hf₂.toLp f : 𝓢'(E, ℂ)) := by
    ext χ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hfp.coeFn_toLp, hf₂.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hF_ae : (Fp : E → ℂ) =ᵐ[volume] (F2 : E → ℂ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq Fp
      ((Lp.memLp F2).locallyIntegrable Fact.out) fun ψ ↦ ?_
    have h1 : (Fp : 𝓢'(E, ℂ)) = (F2 : 𝓢'(E, ℂ)) := by
      dsimp only [Fp, F2]
      rw [MeasureTheory.fourierTransformLp_toTemperedDistribution_eq,
        MeasureTheory.fourierTransformLp_toTemperedDistribution_eq, h_same_distr]
    rw [h1, Lp.toTemperedDistribution_apply]
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * Real.pi)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hB_ae : (bochnerFourierLp n p hp₂ (hfp.toLp f) : E → ℂ) =ᵐ[volume]
      (bochnerFourierLp n 2 le_rfl (hf₂.toLp f) : E → ℂ) := by
    have hsm1 := Lp.coeFn_smul (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
      (Lp.compOfMapLeSmul ℂ (measurable_const_smul (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top
        (Measure.map_addHaar_smul volume
          (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le Fp)
    have hsm2 := Lp.coeFn_smul (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
      (Lp.compOfMapLeSmul ℂ (measurable_const_smul (2 * Real.pi)⁻¹) ENNReal.ofReal_ne_top
        (Measure.map_addHaar_smul volume
          (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le F2)
    have hc1 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul (2 * Real.pi)⁻¹)
      ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume
        (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le Fp
    have hc2 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul (2 * Real.pi)⁻¹)
      ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume
        (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))).le F2
    have hcomp := hqmp.ae_eq_comp hF_ae
    filter_upwards [hsm1, hsm2, hc1, hc2, hcomp] with ξ ha hb hc' hd' he'
    dsimp only [Function.comp_apply] at hc' hd' he'
    rw [bochnerFourierLp_def, smul_apply, ContinuousLinearMap.comp_apply]
    rw [ha, Pi.smul_apply, hc']
    conv_rhs =>
      rw [bochnerFourierLp_def, smul_apply, ContinuousLinearMap.comp_apply]
    rw [hb, Pi.smul_apply, hd', he']
  exact hB_ae.trans (bochnerFourierLp_two_eq n (hf₂.toLp f))

end BochnerFourierSchwartzLp

/-! ### 2. Theorem 3.1 `(iii)`–`(iv)` and Equations `(3.4)`–`(3.10)` -/

section RieszTheorem31Parts3And4

private lemma integrable_rieszPotentialKernel_mul_inv_add_norm_pow {n : ℕ} (hn : 0 < n)
    {α : ℂ} (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) volume := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact inferInstance
  set C₀ : ℝ := ‖rieszGamma α n‖⁻¹
  have hC₀ : 0 ≤ C₀ := inv_nonneg.mpr (norm_nonneg _)
  have hm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) volume :=
    ((measurable_rieszPotentialKernel n α).norm.mul
      ((continuous_const.add continuous_norm).rpow_const
        (fun y ↦ Or.inl (by dsimp; linarith [norm_nonneg y]))).measurable).aestronglyMeasurable
  have hball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ)))
      (Metric.ball 0 1) volume := by
    have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 * α.re - n := by
      rw [finrank_euclideanSpace_fin]; linarith
    refine ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs).const_mul C₀).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
    by_cases hy : y = 0
    · subst hy
      simp [rieszPotentialKernel_apply, Complex.zero_cpow (show 2 * α - (n : ℂ) ≠ 0 by
        intro h; have := congrArg Complex.re h; simp at this; linarith)]
      positivity
    · rw [norm_rieszPotentialKernel n α hy]
      have h1 : (1 + ‖y‖) ^ (-(n + 1 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
      exact mul_le_of_le_one_right (mul_nonneg hC₀ (Real.rpow_nonneg (norm_nonneg _) _)) h1
  have hcompl : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))ᶜ volume := by
    have hpow : 2 * α.re - 2 * (n : ℝ) - 1 <
        -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith
    have hint := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := EuclideanSpace ℝ (Fin n)) (mu := volume) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hpow
    refine (hint.const_mul C₀).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hy12 : 1 / 2 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy_pos : 0 < ‖y‖ := by linarith
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)),
      norm_rieszPotentialKernel n α hy_ne]
    have hinv : (1 + ‖y‖) ^ (-(n + 1 : ℝ)) ≤ ‖y‖ ^ (-(n + 1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by linarith)
    calc C₀ * ‖y‖ ^ (2 * α.re - (n : ℝ)) * (1 + ‖y‖) ^ (-(n + 1 : ℝ))
        ≤ C₀ * ‖y‖ ^ (2 * α.re - (n : ℝ)) * ‖y‖ ^ (-(n + 1 : ℝ)) := by
          gcongr
      _ = C₀ * (‖y‖ ^ (2 * α.re - (n : ℝ)) * ‖y‖ ^ (-(n + 1 : ℝ))) := by ring
      _ = C₀ * ‖y‖ ^ (2 * α.re - 2 * (n : ℝ) - 1) := by
          rw [← Real.rpow_add hy_pos]; ring_nf
  have huniv : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∪
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))ᶜ) = Set.univ := by
    ext y
    simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, not_le, Set.mem_univ, iff_true]
    exact (lt_or_ge ‖y‖ 1).elim Or.inl (fun h ↦ Or.inr (by linarith))
  rw [← integrableOn_univ, ← huniv]
  exact hball.union hcompl

/-- Pointwise `(1 + ‖z‖)^(-k)` seminorm bound on iterated derivatives of a Schwartz map. -/
theorem schwartz_norm_iteratedFDeriv_le_inv_add_pow {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (i k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ i (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ ≤
      2 ^ k * (SchwartzMap.seminorm ℝ 0 i f + SchwartzMap.seminorm ℝ k i f) *
        (1 + ‖z‖) ^ (-(k : ℝ)) := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have h1z : 0 < 1 + ‖z‖ := by linarith
  rw [Real.rpow_neg h1z.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1z k)]
  have hpow : (1 + ‖z‖) ^ k ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
    have hle : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
      linarith [le_max_left 1 ‖z‖, le_max_right 1 ‖z‖]
    calc (1 + ‖z‖) ^ k ≤ (2 * max 1 ‖z‖) ^ k := pow_le_pow_left₀ h1z.le hle k
      _ = 2 ^ k * (max 1 ‖z‖) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
          gcongr
          rcases le_total 1 ‖z‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hz k]
  calc ‖iteratedFDeriv ℝ i (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ * (1 + ‖z‖) ^ k
      ≤ ‖iteratedFDeriv ℝ i (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ * (2 ^ k * (1 + ‖z‖ ^ k)) := by
        gcongr
    _ = 2 ^ k * (‖iteratedFDeriv ℝ i (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ +
          ‖z‖ ^ k * ‖iteratedFDeriv ℝ i (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖) := by ring
    _ ≤ 2 ^ k * (SchwartzMap.seminorm ℝ 0 i f + SchwartzMap.seminorm ℝ k i f) := by
        gcongr
        · simpa using SchwartzMap.le_seminorm ℝ 0 i f z
        · exact SchwartzMap.le_seminorm ℝ k i f z

/-- For `0 < α.re < n / 2` and `f ∈ 𝓢(ℝⁿ, ℂ)`, `y ↦ rieszPotentialKernel n α (x - y) * f y` is
integrable at every `x ∈ ℝⁿ`. -/
theorem integrable_rieszPotentialKernel_mul_schwartz {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      rieszPotentialKernel n α (x - y) * f y) volume := by
  let C : ℝ := 2 ^ (n + 1) * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ (n + 1) 0 f) *
    (2 + ‖x‖) ^ (n + 1)
  have hint :=
    ((integrable_rieszPotentialKernel_mul_inv_add_norm_pow hn hα0 hαn).const_mul C).comp_sub_left x
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      rieszPotentialKernel n α (x - y) * f y) volume :=
    (((measurable_rieszPotentialKernel n α).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
      f.continuous.aestronglyMeasurable
  refine hint.mono' hmeas (.of_forall fun y ↦ ?_)
  rw [norm_mul]
  have h1 : 1 + ‖x - y‖ ≤ (2 + ‖x‖) * (1 + ‖y‖) := by
    calc 1 + ‖x - y‖ ≤ 1 + (‖x‖ + ‖y‖) := by linarith [norm_sub_le x y]
      _ ≤ (2 + ‖x‖) * (1 + ‖y‖) := by
          have := norm_nonneg x; have := norm_nonneg y; nlinarith
  have hinv : (1 + ‖y‖) ^ (-(n + 1 : ℝ)) ≤
      (2 + ‖x‖) ^ (n + 1 : ℝ) * (1 + ‖x - y‖) ^ (-(n + 1 : ℝ)) := by
    have h2x : (0 : ℝ) < 2 + ‖x‖ := by linarith [norm_nonneg x]
    have h1y : (0 : ℝ) < 1 + ‖y‖ := by linarith [norm_nonneg y]
    have h1xy : (0 : ℝ) < 1 + ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    have hpow_le : (1 + ‖x - y‖) ^ (n + 1) ≤ (2 + ‖x‖) ^ (n + 1) * (1 + ‖y‖) ^ (n + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h1xy.le h1 _
    rw [show (-(n + 1 : ℝ)) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
      show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg h1y.le, Real.rpow_neg h1xy.le, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_natCast, ← one_div, ← one_div, mul_one_div,
      div_le_div_iff₀ (pow_pos h1y _) (pow_pos h1xy _)]
    simpa [one_mul] using hpow_le
  have hf := schwartz_norm_iteratedFDeriv_le_inv_add_pow f 0 (n + 1) y
  rw [norm_iteratedFDeriv_zero] at hf
  calc ‖rieszPotentialKernel n α (x - y)‖ * ‖f y‖
      ≤ ‖rieszPotentialKernel n α (x - y)‖ *
          (2 ^ (n + 1) * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ (n + 1) 0 f) *
            (1 + ‖y‖) ^ (-(n + 1 : ℝ))) := by
        gcongr; simpa [Nat.cast_add, Nat.cast_one] using hf
    _ ≤ ‖rieszPotentialKernel n α (x - y)‖ *
          (2 ^ (n + 1) * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ (n + 1) 0 f) *
            ((2 + ‖x‖) ^ (n + 1 : ℝ) * (1 + ‖x - y‖) ^ (-(n + 1 : ℝ)))) := by
        gcongr
    _ = C * (‖rieszPotentialKernel n α (x - y)‖ * (1 + ‖x - y‖) ^ (-(n + 1 : ℝ))) := by
        dsimp only [C]
        rw [show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        ring

/-- **Theorem 3.1 `(iii)` (smoothness on `𝓢`)**: for `0 < α.re < n / 2` and `f ∈ 𝓢(ℝⁿ, ℂ)`,
`rieszPotentialIntegral n α f` is `C^∞`. -/
theorem contDiff_rieszPotentialIntegral_schwartz {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ContDiff ℝ ∞ (rieszPotentialIntegral n α f) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [contDiff_iff_contDiffAt]
  intro x₀
  let s : Set E := Metric.ball x₀ 1
  let F : E → E → ℂ := fun x y ↦ rieszPotentialKernel n α y * f (x - y)
  let p : E → E → FormalMultilinearSeries ℝ E ℂ := fun x y i ↦
    rieszPotentialKernel n α y • iteratedFDeriv ℝ i (f : E → ℂ) (x - y)
  let bound : ℕ → E → ℝ := fun i y ↦
    (2 ^ (n + 1) * (SchwartzMap.seminorm ℝ 0 i f + SchwartzMap.seminorm ℝ (n + 1) i f) *
      (2 + ‖x₀‖) ^ (n + 1)) *
      (‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ)))
  have h_eq : ∀ x : E, rieszPotentialIntegral n α f x = ∫ y : E, F x y := fun x ↦ by
    rw [rieszPotentialIntegral_def, ← integral_sub_left_eq_self
      (fun u : E ↦ rieszPotentialKernel n α u * f (x - u)) volume x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [sub_sub_cancel]
  have hF_meas : ∀ x ∈ s, ∀ (i : ℕ), (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) →
      AEStronglyMeasurable (p x · i) volume := fun x _ i _ ↦
    (measurable_rieszPotentialKernel n α).aestronglyMeasurable.smul
      (((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ x ∈ s, ∀ (i : ℕ), (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) →
      ‖p x y i‖ ≤ bound i y := by
    refine .of_forall fun y x hx i _ ↦ ?_
    have hxx₀ : ‖x - x₀‖ < 1 := Metric.mem_ball.mp hx
    have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
      simpa [sub_neg_eq_add] using (norm_add_le (x - x₀) x₀).trans (by linarith)
    have h1 : 1 + ‖y‖ ≤ (2 + ‖x₀‖) * (1 + ‖x - y‖) := by
      have hyx : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        simpa [sub_sub_cancel] using norm_sub_le x (x - y)
      have := norm_nonneg x₀
      have := norm_nonneg (x - y)
      nlinarith
    have hinv : (1 + ‖x - y‖) ^ (-(n + 1 : ℝ)) ≤
        (2 + ‖x₀‖) ^ (n + 1 : ℝ) * (1 + ‖y‖) ^ (-(n + 1 : ℝ)) := by
      have h2x : (0 : ℝ) < 2 + ‖x₀‖ := by linarith [norm_nonneg x₀]
      have h1y : (0 : ℝ) < 1 + ‖y‖ := by linarith [norm_nonneg y]
      have h1xy : (0 : ℝ) < 1 + ‖x - y‖ := by linarith [norm_nonneg (x - y)]
      have hpow_le : (1 + ‖y‖) ^ (n + 1) ≤ (2 + ‖x₀‖) ^ (n + 1) * (1 + ‖x - y‖) ^ (n + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ h1y.le h1 _
      rw [show (-(n + 1 : ℝ)) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg h1xy.le, Real.rpow_neg h1y.le, Real.rpow_natCast, Real.rpow_natCast,
        Real.rpow_natCast, ← one_div, ← one_div, mul_one_div,
        div_le_div_iff₀ (pow_pos h1xy _) (pow_pos h1y _)]
      simpa [one_mul] using hpow_le
    have hsch := schwartz_norm_iteratedFDeriv_le_inv_add_pow f i (n + 1) (x - y)
    dsimp only [p, bound]
    rw [norm_smul]
    calc ‖rieszPotentialKernel n α y‖ * ‖iteratedFDeriv ℝ i (f : E → ℂ) (x - y)‖
        ≤ ‖rieszPotentialKernel n α y‖ *
            (2 ^ (n + 1) * (SchwartzMap.seminorm ℝ 0 i f + SchwartzMap.seminorm ℝ (n + 1) i f) *
              (1 + ‖x - y‖) ^ (-(n + 1 : ℝ))) := by
          gcongr; simpa [Nat.cast_add, Nat.cast_one] using hsch
      _ ≤ ‖rieszPotentialKernel n α y‖ *
            (2 ^ (n + 1) * (SchwartzMap.seminorm ℝ 0 i f + SchwartzMap.seminorm ℝ (n + 1) i f) *
              ((2 + ‖x₀‖) ^ (n + 1 : ℝ) * (1 + ‖y‖) ^ (-(n + 1 : ℝ)))) := by
          gcongr
      _ = (2 ^ (n + 1) * (SchwartzMap.seminorm ℝ 0 i f + SchwartzMap.seminorm ℝ (n + 1) i f) *
            (2 + ‖x₀‖) ^ (n + 1)) *
            (‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) := by
          rw [show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          ring
  have h_bound_int : ∀ (i : ℕ), (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) → Integrable (bound i) volume :=
    fun i _ ↦ (integrable_rieszPotentialKernel_mul_inv_add_norm_pow hn hα0 hαn).const_mul _
  have h_diff : ∀ᵐ y ∂volume, HasFTaylorSeriesUpToOn ∞ (F · y) (p · y) s := by
    refine .of_forall fun y ↦ ?_
    let aff : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E y
    have hcontLin : aff.contLinear = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext fun v ↦ by
        change (ContinuousAffineMap.id ℝ E).contLinear v -
          (ContinuousAffineMap.const ℝ E y).contLinear v = v
        change v - 0 = v
        rw [sub_zero]
    have ht1 : HasFTaylorSeriesUpToOn ∞ (fun x : E ↦ f (x - y))
        (fun x i ↦ (ftaylorSeries ℝ (f : E → ℂ) (x - y) i).compContinuousLinearMap
          fun _ ↦ ContinuousLinearMap.id ℝ E) s := by
      have ht := ((f.smooth ⊤).ftaylorSeries.hasFTaylorSeriesUpToOn
        (Set.univ : Set E)).comp_continuousAffineMap aff
      refine (ht.mono (Set.subset_univ s)).congr_series fun k _ x _ ↦ ?_
      ext v
      simp [aff, hcontLin]
    have ht2 := ht1.continuousLinearMap_comp (ContinuousLinearMap.lsmul ℝ ℂ
      (rieszPotentialKernel n α y))
    refine ht2.congr_series fun i _ x _ ↦ ?_
    ext v
    simp [p, ftaylorSeries, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h_ft := hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_ball hF_meas h_bound
    h_bound_int h_diff
  have hcontOn : ContDiffOn ℝ ∞ (rieszPotentialIntegral n α f) s := by
    rw [funext h_eq]
    exact h_ft.contDiffOn
  exact hcontOn.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-- **Theorem 3.1 `(iii)` (smoothness on `C₀^∞(ℝⁿ)`)**: for `0 < α.re < n / 2` and
`φ ∈ 𝓓(⊤, ℂ)`, `rieszPotentialIntegral n α φ` is `C^∞`. -/
theorem contDiff_rieszPotentialIntegral_testFunction {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    ContDiff ℝ ∞ (rieszPotentialIntegral n α φ) := by
  let f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hf : (f : EuclideanSpace ℝ (Fin n) → ℂ) = φ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  simpa [rieszPotentialIntegral_def, hf] using
    contDiff_rieszPotentialIntegral_schwartz hn hα0 hαn f

/-- **Theorem 3.1 `(iii)` (exact asymptotic decay at infinity)**: for `0 < α.re < n / 2` and
`φ ∈ 𝓓(⊤, ℂ)`, `‖x‖ ^ (n - 2α) * (R_{α,n} φ)(x) → γ_{α,n}⁻¹ ∫ φ` as `‖x‖ → ∞`. -/
theorem tendsto_rpow_mul_rieszPotentialIntegral_cocompact {n : ℕ} {α : ℂ}
    (_hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * rieszPotentialIntegral n α φ x)
      (cocompact (EuclideanSpace ℝ (Fin n)))
      (𝓝 ((rieszGamma α n)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin n), φ y)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hsupp : ∀ y : E, R₀ < ‖y‖ → φ y = 0 := fun y hy ↦ by
    by_contra hne
    have hyK : y ∈ tsupport (φ : E → ℂ) := subset_tsupport _ hne
    have hyB := hR hyK
    rw [Metric.mem_closedBall, dist_zero_right] at hyB
    linarith [le_max_left R 0]
  have hf_int : Integrable (φ : E → ℂ) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  let Kset : Set E := Metric.closedBall 0 R₀
  have h_rw : ∀ᶠ x : E in cocompact E,
      (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * rieszPotentialIntegral n α φ x =
        (rieszGamma α n)⁻¹ * ∫ y : E,
          Kset.indicator (fun y ↦ (((‖x - y‖ / ‖x‖ : ℝ) : ℂ) ^ (2 * α - (n : ℂ))) * φ y) y := by
    filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : E) (2 * R₀ + 2),
      isCompact_closedBall _ _, fun x hx ↦ hx⟩] with x hx
    have hx_gt : 2 * R₀ + 2 < ‖x‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    rw [rieszPotentialIntegral_def, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Kset
    · rw [Set.indicator_of_mem hy]
      have hy_le : ‖y‖ ≤ R₀ := by simpa [Kset, Metric.mem_closedBall, dist_zero_right] using hy
      have hxy_pos : 0 < ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      have h1 : (((‖x - y‖ / ‖x‖ : ℝ) : ℂ)) ^ (2 * α - (n : ℂ)) =
          (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * (‖x - y‖ : ℂ) ^ (2 * α - (n : ℂ)) := by
        have hxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
        have hxyC : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy_pos.ne'
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hxy_pos hx_pos).ne'),
          Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hxyC,
          ← Complex.ofReal_log (div_pos hxy_pos hx_pos).le, ← Complex.ofReal_log hx_pos.le,
          ← Complex.ofReal_log hxy_pos.le, Real.log_div hxy_pos.ne' hx_pos.ne',
          Complex.ofReal_sub, ← Complex.exp_add]
        congr 1
        ring
      rw [rieszPotentialKernel_apply, h1]
      ring
    · have hy_gt : R₀ < ‖y‖ := by
        simpa [Kset, Metric.mem_closedBall, dist_zero_right, not_le] using hy
      simp [Set.indicator_of_notMem hy, hsupp y hy_gt]
  let l : Filter E := Filter.comap (norm : E → ℝ) atTop
  have hl_le : cocompact E ≤ l := Filter.tendsto_iff_comap.mp tendsto_norm_cocompact_atTop
  let F : E → E → ℂ := fun x y ↦
    Kset.indicator (fun y ↦ (((‖x - y‖ / ‖x‖ : ℝ) : ℂ) ^ (2 * α - (n : ℂ))) * φ y) y
  let bound : E → ℝ := fun y ↦ (1 / 2 : ℝ) ^ (2 * α.re - (n : ℝ)) * ‖φ y‖
  have hcpow_meas : Measurable (fun z : ℂ ↦ z ^ (2 * α - (n : ℂ))) := by
    simp_rw [Complex.cpow_def]
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      ((measurable_id.clog.mul_const _).cexp)
  have hF_meas : ∀ᶠ x in l, AEStronglyMeasurable (F x) volume := by
    refine .of_forall fun x ↦ ?_
    refine AEStronglyMeasurable.indicator ?_ isClosed_closedBall.measurableSet
    exact ((hcpow_meas.comp (Complex.continuous_ofReal.measurable.comp
      (((continuous_const.sub continuous_id).norm.div_const _).measurable))).mul
      φ.continuous.measurable).aestronglyMeasurable
  have hl_ball : ∀ᶠ x in l, 2 * R₀ + 2 < ‖x‖ :=
    Filter.eventually_comap.mpr ((Filter.eventually_gt_atTop (2 * R₀ + 2)).mono
      fun _ hr x hx ↦ hx ▸ hr)
  have hF_bound : ∀ᶠ x in l, ∀ᵐ y ∂volume, ‖F x y‖ ≤ bound y := by
    filter_upwards [hl_ball] with x hx_gt
    refine .of_forall fun y ↦ ?_
    dsimp only [F, bound]
    by_cases hy : y ∈ Kset
    · rw [Set.indicator_of_mem hy, norm_mul]
      have hy_le : ‖y‖ ≤ R₀ := by simpa [Kset, Metric.mem_closedBall, dist_zero_right] using hy
      have hx_pos : 0 < ‖x‖ := by linarith
      have hxy_low : 1 / 2 * ‖x‖ ≤ ‖x - y‖ := by
        have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
        linarith
      have hdiv_low : (1 / 2 : ℝ) ≤ ‖x - y‖ / ‖x‖ := (le_div_iff₀ hx_pos).mpr hxy_low
      have hdiv_pos : 0 < ‖x - y‖ / ‖x‖ := lt_of_lt_of_le (by norm_num) hdiv_low
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hdiv_pos]
      have hre : (2 * α - (n : ℂ)).re = 2 * α.re - (n : ℝ) := by simp
      rw [hre]
      have hle : (‖x - y‖ / ‖x‖) ^ (2 * α.re - (n : ℝ)) ≤
          (1 / 2 : ℝ) ^ (2 * α.re - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hdiv_low (by linarith)
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)
  have hb_int : Integrable bound volume := hf_int.norm.const_mul _
  have hF_lim : ∀ᵐ y ∂volume, Tendsto (fun x ↦ F x y) l (𝓝 (Kset.indicator (fun y ↦ φ y) y)) := by
    refine .of_forall fun y ↦ ?_
    by_cases hy : y ∈ Kset
    · simp only [F, Set.indicator_of_mem hy]
      have hdiv_lim : Tendsto (fun x : E ↦ ‖x - y‖ / ‖x‖) l (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hbd : ∀ᶠ x in l, ‖‖x - y‖ / ‖x‖ - 1‖ ≤ ‖y‖ * ‖x‖⁻¹ := by
          filter_upwards [hl_ball] with x hx_gt
          have hx_pos : 0 < ‖x‖ := by linarith
          rw [Real.norm_eq_abs, show ‖x - y‖ / ‖x‖ - 1 = (‖x - y‖ - ‖x‖) / ‖x‖ by
              field_simp [hx_pos.ne'], abs_div, abs_of_pos hx_pos, div_eq_mul_inv]
          gcongr
          rw [abs_sub_le_iff]
          constructor
          · linarith [norm_sub_le x y]
          · linarith [norm_sub_norm_le x y]
        refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbd ?_
        have hinv_lim : Tendsto (fun x : E ↦ ‖x‖⁻¹) l (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_comap
        simpa using hinv_lim.const_mul ‖y‖
      have hcpow_lim : Tendsto (fun x : E ↦ (((‖x - y‖ / ‖x‖ : ℝ) : ℂ) ^ (2 * α - (n : ℂ))))
          l (𝓝 1) := by
        have hcont : ContinuousAt (fun r : ℝ ↦ (r : ℂ) ^ (2 * α - (n : ℂ))) 1 :=
          Complex.continuousAt_ofReal_cpow_const 1 _ (Or.inr one_ne_zero)
        have h1 : ((1 : ℝ) : ℂ) ^ (2 * α - (n : ℂ)) = 1 := by simp
        have ht := hcont.tendsto.comp hdiv_lim
        rw [h1] at ht
        exact ht.congr fun x ↦ by simp [Complex.ofReal_div]
      simpa using hcpow_lim.mul_const (φ y)
    · simp only [F, Set.indicator_of_notMem hy]
      exact tendsto_const_nhds
  have hdct : Tendsto (fun x ↦ ∫ y : E, F x y) l
      (𝓝 (∫ y : E, Kset.indicator (fun y ↦ φ y) y)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hb_int hF_lim
  have hint_K : ∫ y : E, Kset.indicator (fun y ↦ φ y) y = ∫ y : E, φ y := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Kset
    · rw [Set.indicator_of_mem hy]
    · have hy_gt : R₀ < ‖y‖ := by
        simpa [Kset, Metric.mem_closedBall, dist_zero_right, not_le] using hy
      rw [Set.indicator_of_notMem hy, hsupp y hy_gt]
  rw [hint_K] at hdct
  exact (hdct.const_mul (rieszGamma α n)⁻¹).mono_left hl_le |>.congr' (h_rw.mono fun _ hx ↦ hx.symm)

/-- **Theorem 3.1 `(iii)` (big-O decay at infinity)**: for `0 < α.re < n / 2` and `φ ∈ 𝓓(⊤, ℂ)`,
`(R_{α,n} φ)(x) = O(‖x‖ ^ (2α - n))` as `‖x‖ → ∞`. -/
theorem isBigO_rieszPotentialIntegral_cocompact {n : ℕ} {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    rieszPotentialIntegral n α φ =O[cocompact (EuclideanSpace ℝ (Fin n))]
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ : ℂ) ^ (2 * α - (n : ℂ))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hlim := tendsto_rpow_mul_rieszPotentialIntegral_cocompact hα0 hαn φ
  have hbd : (fun x : E ↦ (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * rieszPotentialIntegral n α φ x)
      =O[cocompact E] (fun _ ↦ (1 : ℂ)) := hlim.isBigO_one ℂ
  have h1 : (fun x : E ↦ (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) *
        ((‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * rieszPotentialIntegral n α φ x)) =ᶠ[cocompact E]
      rieszPotentialIntegral n α φ := by
    filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : E) 1,
      isCompact_closedBall _ _, fun x hx ↦ hx⟩] with x hx
    have hx_pos : 0 < ‖x‖ := by
      have : 1 < ‖x‖ := by simpa [Set.mem_compl_iff, Metric.mem_closedBall, not_le] using hx
      linarith
    have hxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    rw [← mul_assoc, ← Complex.cpow_add _ _ hxC,
      show 2 * α - (n : ℂ) + ((n : ℂ) - 2 * α) = 0 by ring, Complex.cpow_zero, one_mul]
  simpa only [mul_one] using
    ((Asymptotics.isBigO_refl (fun x : E ↦ (‖x‖ : ℂ) ^ (2 * α - (n : ℂ))) _).mul hbd).congr'
      h1 .rfl

private lemma cpow_neg_eq_inv_Gamma_mul_integral {α : ℂ} (hα : 0 < α.re) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ (-α) =
      (Complex.Gamma α)⁻¹ *
        ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) * Complex.exp (-((r : ℂ) * (s : ℂ))) := by
  have hGa : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  have hgam : ∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (α - 1) = Complex.Gamma α := by
    simpa [Complex.GammaIntegral] using (Complex.Gamma_eq_integral hα).symm
  have himg : (fun s : ℝ ↦ r * s) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ mul_pos hr hs, fun hu ↦ ⟨r⁻¹ * u, mul_pos (inv_pos.mpr hr) hu,
      by field_simp [hr.ne']⟩⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ r * t) r (Ioi 0) s :=
    fun s _ ↦ by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul r).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ r * t) (Ioi (0 : ℝ)) :=
    fun t₁ _ t₂ _ h ↦ mul_left_cancel₀ hr.ne' h
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ ↦ Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (α - 1))
  rw [himg, hgam] at hcv
  have h_eq : Complex.Gamma α = (r : ℂ) ^ α *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) * Complex.exp (-((r : ℂ) * (s : ℂ))) := by
    rw [hcv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [Complex.real_smul, abs_of_pos hr]
    have hrs : ((r * s : ℝ) : ℂ) ^ (α - 1) = (r : ℂ) ^ (α - 1) * (s : ℂ) ^ (α - 1) := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hrsC : ((r * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hr hs).ne'
      rw [Complex.cpow_def_of_ne_zero hrsC, Complex.cpow_def_of_ne_zero hrC,
        Complex.cpow_def_of_ne_zero hsC, ← Complex.ofReal_log (mul_pos hr hs).le,
        ← Complex.ofReal_log hr.le, ← Complex.ofReal_log hs.le, Real.log_mul hr.ne' hs.ne',
        Complex.ofReal_add, add_mul, Complex.exp_add]
    have hr_pow : (r : ℂ) * (r : ℂ) ^ (α - 1) = (r : ℂ) ^ α := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      conv_rhs => rw [show α = 1 + (α - 1) by ring, Complex.cpow_add _ _ hrC, Complex.cpow_one]
    rw [hrs, Complex.ofReal_mul]
    calc (r : ℂ) * (Complex.exp (-((r : ℂ) * (s : ℂ))) * ((r : ℂ) ^ (α - 1) * (s : ℂ) ^ (α - 1)))
        = ((r : ℂ) * (r : ℂ) ^ (α - 1)) *
            ((s : ℂ) ^ (α - 1) * Complex.exp (-((r : ℂ) * (s : ℂ)))) := by ring
      _ = _ := by rw [hr_pow]
  have hne : (r : ℂ) ^ α ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
  rw [Complex.cpow_neg]
  apply mul_left_cancel₀ (mul_ne_zero hGa hne)
  calc (Complex.Gamma α * (r : ℂ) ^ α) * ((r : ℂ) ^ α)⁻¹
      = Complex.Gamma α := by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = (r : ℂ) ^ α *
          ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) * Complex.exp (-((r : ℂ) * (s : ℂ))) := h_eq
    _ = (Complex.Gamma α * (Complex.Gamma α)⁻¹) * ((r : ℂ) ^ α *
          ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) * Complex.exp (-((r : ℂ) * (s : ℂ)))) := by
        rw [mul_inv_cancel₀ hGa, one_mul]
    _ = (Complex.Gamma α * (r : ℂ) ^ α) * ((Complex.Gamma α)⁻¹ *
          ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) * Complex.exp (-((r : ℂ) * (s : ℂ)))) := by ring

/-- For `0 < α.re < n / 2` and `f ∈ 𝓢(ℝⁿ, ℂ)`, `ξ ↦ |ξ|^{-2α} f^∧(ξ)` is integrable on `ℝⁿ`. -/
theorem integrable_laplacianNegPowSymbol_mul_bochnerFourier_schwartz {n : ℕ} (_hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      laplacianNegPowSymbol n α ξ * MeasureTheory.bochnerFourier (f : _ → ℂ) ξ) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := bochnerFourierSchwartzCLM n f
  have hF_eq :
      (fun ξ : E ↦ laplacianNegPowSymbol n α ξ * MeasureTheory.bochnerFourier (f : _ → ℂ) ξ) =
      fun ξ : E ↦ laplacianNegPowSymbol n α ξ * F ξ := by
    ext ξ; simp [F]
  rw [hF_eq]
  have hsym_meas : Measurable (laplacianNegPowSymbol n α) := by
    have hcpow : Measurable (fun z : ℂ ↦ z ^ (-α)) := by
      simp_rw [Complex.cpow_def]
      exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
        ((measurable_id.clog.mul_const _).cexp)
    exact hcpow.comp (Complex.continuous_ofReal.measurable.comp
      ((continuous_norm.pow 2).measurable))
  have hm : AEStronglyMeasurable (fun ξ : E ↦ laplacianNegPowSymbol n α ξ * F ξ) volume :=
    (hsym_meas.mul F.continuous.measurable).aestronglyMeasurable
  set M : ℝ := SchwartzMap.seminorm ℝ 0 0 F
  have hball : IntegrableOn (fun ξ : E ↦ laplacianNegPowSymbol n α ξ * F ξ)
      (Metric.ball 0 1) volume := by
    have hs : -(Module.finrank ℝ E : ℝ) < -2 * α.re := by
      rw [finrank_euclideanSpace_fin]; linarith
    refine ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs).const_mul M).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ _
    rw [norm_mul]
    by_cases hξ : ξ = 0
    · subst hξ
      have hne : -α ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [laplacianNegPowSymbol_apply, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num,
        Complex.ofReal_zero, Complex.zero_cpow hne, norm_zero, zero_mul]
      positivity
    · have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hnsym : ‖laplacianNegPowSymbol n α ξ‖ = ‖ξ‖ ^ (-2 * α.re) := by
        rw [laplacianNegPowSymbol_apply, Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hξ0 2),
          Complex.neg_re, ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]
        congr 1; push_cast; ring
      rw [hnsym, mul_comm M]
      exact mul_le_mul_of_nonneg_left (F.norm_le_seminorm ℝ ξ) (Real.rpow_nonneg hξ0.le _)
  have hcompl : IntegrableOn (fun ξ : E ↦ laplacianNegPowSymbol n α ξ * F ξ)
      (Metric.closedBall (0 : E) (1 / 2))ᶜ volume := by
    refine ((F.integrable.norm.integrableOn).const_mul ((1 / 2 : ℝ) ^ (-2 * α.re))).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξ
    have hξ12 : 1 / 2 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    have hξ0 : 0 < ‖ξ‖ := by linarith
    have hnsym : ‖laplacianNegPowSymbol n α ξ‖ = ‖ξ‖ ^ (-2 * α.re) := by
      rw [laplacianNegPowSymbol_apply, Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hξ0 2),
        Complex.neg_re, ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]
      congr 1; push_cast; ring
    rw [norm_mul, hnsym]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hξ12.le (by linarith)) (norm_nonneg _)
  have huniv : (Metric.ball (0 : E) 1 ∪ (Metric.closedBall (0 : E) (1 / 2))ᶜ) = Set.univ := by
    ext ξ
    simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, not_le, Set.mem_univ, iff_true]
    exact (lt_or_ge ‖ξ‖ 1).elim Or.inl (fun h ↦ Or.inr (by linarith))
  rw [← integrableOn_univ, ← huniv]
  exact hball.union hcompl

private lemma bochnerFourierInv_exp_neg_mul_norm_sq {n : ℕ} {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin n)) :
    ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) *
        MeasureTheory.bochnerFourierInv
          (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ)) u =
      (TauCeti.heatKernel s u : ℂ) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [MeasureTheory.bochnerFourierInv_eq_smul_fourierInv, finrank_euclideanSpace_fin,
    Real.fourierInv_eq_fourier_neg, Complex.real_smul]
  have hf_eq : (fun ξ : E ↦ (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ)) =
      fun ξ : E ↦ Complex.exp (-(s : ℂ) * ‖ξ‖ ^ 2) := by
    ext ξ; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hf_eq, fourier_gaussian_innerProductSpace (by simp [hs])]
  have hnorm : ‖-((2 * Real.pi)⁻¹ • u)‖ ^ 2 = ‖u‖ ^ 2 / (4 * Real.pi ^ 2) := by
    rw [norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
    ring
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Complex.ofReal_mul, Complex.ofReal_exp]
  have hpow : ((Real.pi : ℂ) / (s : ℂ)) ^ ((n : ℂ) / 2) =
      (((Real.pi / s) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have hpi_pow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      (Real.pi / s) ^ ((n : ℝ) / 2) = (4 * Real.pi * s) ^ (-(n : ℝ) / 2) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h4pis : (0 : ℝ) < 4 * Real.pi * s := by positivity
    calc (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (Real.pi / s) ^ ((n : ℝ) / 2)
        = (2 * Real.pi) ^ (-(n : ℝ)) * (Real.pi / s) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_add h2pi]; ring_nf
      _ = ((2 * Real.pi) ^ (-2 : ℝ)) ^ ((n : ℝ) / 2) * (Real.pi / s) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_mul h2pi.le]; congr 2; ring
      _ = ((2 * Real.pi) ^ (-2 : ℝ) * (Real.pi / s)) ^ ((n : ℝ) / 2) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = ((4 * Real.pi * s)⁻¹) ^ ((n : ℝ) / 2) := by
          congr 1
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          field_simp; ring
      _ = (4 * Real.pi * s) ^ (-(n : ℝ) / 2) := by
          rw [Real.inv_rpow h4pis.le, ← Real.rpow_neg h4pis.le]; congr 1; ring
  have hexp_eq : -((Real.pi : ℂ) ^ 2) * (‖-((2 * Real.pi)⁻¹ • u)‖ : ℂ) ^ 2 / (s : ℂ) =
      ((-‖u‖ ^ 2 / (4 * s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow Real.pi 2, ← Complex.ofReal_pow ‖-((2 * Real.pi)⁻¹ • u)‖ 2, hnorm]
    push_cast
    field_simp [Real.pi_ne_zero, hs.ne']
  rw [hpow]
  calc (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ((((Real.pi / s) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi : ℂ) ^ 2) * (‖-((2 * Real.pi)⁻¹ • u)‖ : ℂ) ^ 2 / (s : ℂ))))
      = ((((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            (Real.pi / s) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) *
          Complex.exp (((-‖u‖ ^ 2 / (4 * s) : ℝ) : ℂ)) := by
        rw [← hexp_eq]; push_cast; ring
    _ = (((4 * Real.pi * s) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (((-‖u‖ ^ 2 / (4 * s) : ℝ) : ℂ)) := by rw [hpi_pow]

/-- **Theorem 3.1 `(iii)` (Fourier representation on `𝓢(ℝⁿ, ℂ)`)**: for `0 < α.re < n / 2` and
`f ∈ 𝓢(ℝⁿ, ℂ)`, `[|·|^{-2α} f^∧]^∨(x) = (R_{α,n} f)(x)` for every `x ∈ ℝⁿ`. -/
theorem bochnerFourierInv_laplacianNegPowSymbol_mul_schwartz {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.bochnerFourierInv
        (fun ξ ↦ laplacianNegPowSymbol n α ξ * MeasureTheory.bochnerFourier (f : _ → ℂ) ξ) x =
      rieszPotentialIntegral n α f x := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := bochnerFourierSchwartzCLM n f
  have hF_eq : ∀ ξ : E, MeasureTheory.bochnerFourier (f : _ → ℂ) ξ = F ξ := fun ξ ↦
    (bochnerFourierSchwartzCLM_apply n f ξ).symm
  simp_rw [hF_eq]
  have hGa : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα0
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h2pi_pos_ne : (((2 * Real.pi : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  let G : ℝ → E → ℂ := fun s ξ ↦
    (s : ℂ) ^ (α - 1) * Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
      (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * F ξ)
  have hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hcpow : Measurable (fun z : ℂ ↦ z ^ (α - 1)) := by
      simp_rw [Complex.cpow_def]
      exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
        ((measurable_id.clog.mul_const _).cexp)
    have h1 : Measurable (fun p : ℝ × E ↦ (p.1 : ℂ) ^ (α - 1)) :=
      hcpow.comp (Complex.continuous_ofReal.measurable.comp measurable_fst)
    have hFcont : Continuous (F : E → ℂ) := F.continuous
    have h2 : Continuous (fun p : ℝ × E ↦
        Complex.exp (-((p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ)) *
          (Complex.exp ((⟪p.2, x⟫_ℝ : ℂ) * Complex.I) * F p.2)) := by
      fun_prop
    exact (h1.mul h2.measurable).aestronglyMeasurable.congr
      (.of_forall fun p ↦ (mul_assoc _ _ _).symm)
  have hG_slice_norm : ∀ {s : ℝ}, 0 < s → ∀ ξ : E,
      ‖G s ξ‖ = s ^ (α.re - 1) * Real.exp (-s * ‖ξ‖ ^ 2) * ‖F ξ‖ := fun {s} hs ξ ↦ by
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs,
      Complex.norm_exp, Complex.norm_exp, Complex.sub_re, Complex.one_re,
      Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp
  have hG_slice_int : ∀ {s : ℝ}, 0 < s → Integrable (G s) volume := fun {s} hs ↦ by
    have hFcont : Continuous (F : E → ℂ) := F.continuous
    have hcont : Continuous (G s) := by dsimp only [G]; fun_prop
    refine (F.integrable.norm.const_mul (s ^ (α.re - 1))).mono' hcont.aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [hG_slice_norm hs ξ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.le _)
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sq_nonneg _)))
  have h_rexp_int : ∀ {s : ℝ}, 0 < s →
      Integrable (fun ξ : E ↦ Real.exp (-s * ‖ξ‖ ^ 2)) volume := fun {s} hs ↦ by
    have hk := (TauCeti.integrable_heatKernel (E := E) (t := (4 * s)⁻¹) (by positivity)).const_mul
      ((4 * Real.pi * (4 * s)⁻¹) ^ ((n : ℝ) / 2))
    refine hk.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, ← mul_assoc,
      ← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
    congr 1; field_simp [hs.ne']
  have hG_int : Integrable (Function.uncurry G) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hG_slice_int hs
    · have hm_int : AEStronglyMeasurable (fun s : ℝ ↦ ∫ ξ : E, ‖G s ξ‖)
          (volume.restrict (Ioi 0)) := hG_meas.norm.integral_prod_right'
      have h1 : IntegrableOn (fun s : ℝ ↦ ∫ ξ : E, ‖G s ξ‖) (Ioo 0 1) volume := by
        have hint_rpow : IntegrableOn (fun s : ℝ ↦ s ^ (α.re - 1)) (Ioo 0 1) volume := by
          have h := (intervalIntegral.intervalIntegrable_rpow'
            (a := (0 : ℝ)) (b := 1) (by linarith : (-1 : ℝ) < α.re - 1))
          rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
        refine (hint_rpow.const_mul (∫ ξ : E, ‖F ξ‖)).mono'
          (hm_int.mono_measure (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ ξ : E, ‖G s ξ‖
            ≤ ∫ ξ : E, s ^ (α.re - 1) * ‖F ξ‖ := by
              refine integral_mono ((hG_slice_int hs.1).norm) (F.integrable.norm.const_mul _)
                fun ξ ↦ ?_
              rw [hG_slice_norm hs.1 ξ, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) (sq_nonneg _))))
                (Real.rpow_nonneg hs.1.le _)
          _ = (∫ ξ : E, ‖F ξ‖) * s ^ (α.re - 1) := by
              rw [integral_const_mul, mul_comm]
      have h2 : IntegrableOn (fun s : ℝ ↦ ∫ ξ : E, ‖G s ξ‖) (Ici 1) volume := by
        set M : ℝ := SchwartzMap.seminorm ℝ 0 0 F
        have hM : 0 ≤ M := apply_nonneg _ _
        have hint_rpow : IntegrableOn (fun s : ℝ ↦ s ^ (α.re - (n : ℝ) / 2 - 1))
            (Ici 1) volume :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae Ioi_ae_eq_Ici.symm
        refine (hint_rpow.const_mul (M * Real.pi ^ ((n : ℝ) / 2))).mono'
          (hm_int.mono_measure (Measure.restrict_mono (Set.Ici_subset_Ioi.mpr zero_lt_one) le_rfl))
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs1 : 1 ≤ s)
        have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs1
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hexp_int : Integrable (fun ξ : E ↦ Real.exp (-s * ‖ξ‖ ^ 2)) volume := h_rexp_int hs
        calc ∫ ξ : E, ‖G s ξ‖
            ≤ ∫ ξ : E, (s ^ (α.re - 1) * M) * Real.exp (-s * ‖ξ‖ ^ 2) := by
              refine integral_mono (hG_slice_int hs).norm (hexp_int.const_mul _) fun ξ ↦ ?_
              rw [hG_slice_norm hs ξ]
              have hle : ‖F ξ‖ ≤ M := F.norm_le_seminorm ℝ ξ
              have hnn : 0 ≤ s ^ (α.re - 1) * Real.exp (-s * ‖ξ‖ ^ 2) :=
                mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
              calc s ^ (α.re - 1) * Real.exp (-s * ‖ξ‖ ^ 2) * ‖F ξ‖
                  ≤ s ^ (α.re - 1) * Real.exp (-s * ‖ξ‖ ^ 2) * M :=
                    mul_le_mul_of_nonneg_left hle hnn
                _ = s ^ (α.re - 1) * M * Real.exp (-s * ‖ξ‖ ^ 2) := by ring
          _ = s ^ (α.re - 1) * M * (Real.pi / s) ^ ((n : ℝ) / 2) := by
              rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hs,
                finrank_euclideanSpace_fin]
          _ = M * Real.pi ^ ((n : ℝ) / 2) * s ^ (α.re - (n : ℝ) / 2 - 1) := by
              rw [Real.div_rpow Real.pi_pos.le hs.le,
                show Real.pi ^ ((n : ℝ) / 2) / s ^ ((n : ℝ) / 2) =
                  Real.pi ^ ((n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) by
                    rw [div_eq_mul_inv, ← Real.rpow_neg hs.le]; ring_nf,
                show s ^ (α.re - 1) * M * (Real.pi ^ ((n : ℝ) / 2) * s ^ (-(n : ℝ) / 2)) =
                  M * Real.pi ^ ((n : ℝ) / 2) * (s ^ (α.re - 1) * s ^ (-(n : ℝ) / 2)) by ring,
                ← Real.rpow_add hs]
              ring_nf
      have hIoi : (Ioi (0 : ℝ)) = Ioo 0 1 ∪ Ici 1 := by
        ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        exact ⟨fun hs ↦ (lt_or_ge s 1).imp (fun h ↦ ⟨hs, h⟩) id,
          fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_of_lt_of_le zero_lt_one h)⟩
      change IntegrableOn (fun s : ℝ ↦ ∫ ξ : E, ‖G s ξ‖) (Ioi 0) volume
      rw [hIoi]
      exact h1.union h2
  have hLHS : (∫ ξ : E, ∫ s : ℝ in Ioi 0, G s ξ) =
      Complex.Gamma α * (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        MeasureTheory.bochnerFourierInv (fun ξ ↦ laplacianNegPowSymbol n α ξ * F ξ) x := by
    have hae : (fun ξ : E ↦ ∫ s : ℝ in Ioi 0, G s ξ) =ᵐ[volume]
        fun ξ : E ↦ Complex.Gamma α *
          (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * (laplacianNegPowSymbol n α ξ * F ξ)) := by
      have hne0 : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
        have : Nontrivial E := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact inferInstance
        exact measure_singleton (0 : E)
      filter_upwards [hne0] with ξ hξ
      have hr : 0 < ‖ξ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hξ) 2
      have hGξ : (fun s : ℝ ↦ G s ξ) = fun s : ℝ ↦
          ((s : ℂ) ^ (α - 1) * Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) * (s : ℂ))) *
            (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * F ξ) := by
        ext s; dsimp only [G]; push_cast; ring_nf
      rw [hGξ, integral_mul_const]
      have hcp := cpow_neg_eq_inv_Gamma_mul_integral hα0 hr
      have hmul : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) *
            Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) * (s : ℂ)) =
          Complex.Gamma α * laplacianNegPowSymbol n α ξ := by
        rw [laplacianNegPowSymbol_apply, hcp]
        have h_eq : (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) *
            Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) * (s : ℂ))) =
            ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) *
              Complex.exp (-(((‖ξ‖ ^ 2 : ℝ) : ℂ) * (s : ℂ))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_; ring_nf
        rw [h_eq]; field_simp [hGa]
      rw [hmul]; ring
    rw [integral_congr_ae hae, MeasureTheory.bochnerFourierInv_def, finrank_euclideanSpace_fin,
      Complex.real_smul, integral_const_mul]
    have hc : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos,
        show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    have hnorm_smul : ∀ ξ : E,
        Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) • (laplacianNegPowSymbol n α ξ * F ξ) =
          Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * (laplacianNegPowSymbol n α ξ * F ξ) :=
      fun _ ↦ smul_eq_mul _ _
    simp_rw [hnorm_smul]
    calc Complex.Gamma α * ∫ ξ : E, Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) *
          (laplacianNegPowSymbol n α ξ * F ξ)
        = Complex.Gamma α * ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) *
            ∫ ξ : E, Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) *
              (laplacianNegPowSymbol n α ξ * F ξ) := by rw [hc, mul_one]
      _ = _ := by ring
  have hRHS_s : ∀ {s : ℝ}, 0 < s →
      (∫ ξ : E, G s ξ) = (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ((s : ℂ) ^ (α - 1) * ∫ y : E, (TauCeti.heatKernel s (x - y) : ℂ) * f y) := by
    intro s hs
    have hexp_int : Integrable (fun ξ : E ↦ Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ))) volume := by
      have hcont : Continuous (fun ξ : E ↦ Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ))) := by fun_prop
      refine (h_rexp_int hs).mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, neg_mul]
    have hFcont : Continuous (F : E → ℂ) := F.continuous
    have hprod_cont : Continuous (fun p : E × E ↦
        Complex.exp (-((s * ‖p.1‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (((⟪p.1, x⟫_ℝ - ⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I) * f p.2) := by
      have hfc : Continuous (f : E → ℂ) := f.continuous
      fun_prop
    have hprod : Integrable (fun p : E × E ↦
        Complex.exp (-((s * ‖p.1‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (((⟪p.1, x⟫_ℝ - ⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I) * f p.2)
        (volume.prod volume) := by
      refine (hexp_int.norm.mul_prod f.integrable.norm).mono' hprod_cont.aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      simp
    have h_inner_ξ : (∫ ξ : E, Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * F ξ)) =
        (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ∫ y : E, (TauCeti.heatKernel s (x - y) : ℂ) * f y := by
      have hF_int : ∀ ξ : E, F ξ = (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ∫ y : E, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) * f y := fun ξ ↦ by
        rw [bochnerFourierSchwartzCLM_apply, MeasureTheory.bochnerFourier_def,
          finrank_euclideanSpace_fin, Complex.real_smul]
        rfl
      have h1 : (∫ ξ : E, Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * F ξ)) =
          (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ξ : E, ∫ y : E, Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (((⟪ξ, x⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f y := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        change Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * F ξ) =
          (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            ∫ y : E, Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (((⟪ξ, x⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f y
        have hexp_mul : ∀ y : E,
            Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) *
              Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) =
            Complex.exp (((⟪ξ, x⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := fun y ↦ by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h_in : (Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I)) *
              ∫ y : E, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) * f y =
            ∫ y : E, Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (((⟪ξ, x⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f y := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          calc Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) *
                (Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) * f y)
              = Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                  (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) *
                    Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * f y := by ring
            _ = Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                  Complex.exp (((⟪ξ, x⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f y := by
                rw [← Complex.exp_add]; congr 3; push_cast; ring
        calc Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * F ξ)
            = (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                ((Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                    Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I)) *
                  ∫ y : E, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) * f y) := by
              rw [hF_int ξ]; ring
          _ = _ := by rw [h_in]
      rw [h1, integral_integral_swap hprod]
      have hc : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos,
          show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
      have h2 : ∀ y : E, (∫ ξ : E, Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (((⟪ξ, x⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f y) =
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
              (TauCeti.heatKernel s (x - y) : ℂ) * f y := by
        intro y
        rw [integral_mul_const]
        have h_ker := bochnerFourierInv_exp_neg_mul_norm_sq hs (x - y)
        rw [MeasureTheory.bochnerFourierInv_def, finrank_euclideanSpace_fin, Complex.real_smul]
          at h_ker
        have h_eq_int : ∫ ξ : E, Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (((⟪ξ, x⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) =
            ∫ ξ : E, Complex.exp ((⟪ξ, x - y⟫_ℝ : ℂ) * Complex.I) *
              (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [inner_sub_right, real_inner_comm y ξ, Complex.ofReal_exp]
          push_cast; ring_nf
        have hker2 : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
              ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                ∫ ξ : E, Complex.exp ((⟪ξ, x - y⟫_ℝ : ℂ) * Complex.I) *
                  (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ)) = (TauCeti.heatKernel s (x - y) : ℂ) := by
          simpa [smul_eq_mul] using h_ker
        rw [h_eq_int]
        set Iξ := ∫ ξ : E, Complex.exp ((⟪ξ, x - y⟫_ℝ : ℂ) * Complex.I) *
          (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ)
        calc Iξ * f y
            = ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
                (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) *
                (((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                  ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * Iξ))) * f y := by
              calc Iξ * f y = 1 * (1 * Iξ) * f y := by ring
                _ = ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) *
                      (((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                        (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) * Iξ) * f y := by
                    rw [hc]
                _ = _ := by ring
          _ = _ := by rw [hker2]
      have h2' : ∀ y : E, (∫ ξ : E, Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (((⟪ξ, x⟫_ℝ - ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f y) =
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
              ((TauCeti.heatKernel s (x - y) : ℂ) * f y)) := fun y ↦ by
        rw [h2 y]; ring
      simp_rw [h2']
      rw [integral_const_mul, integral_const_mul, ← mul_assoc, ← mul_assoc, hc, one_mul]
    have hG_s : (fun ξ : E ↦ G s ξ) = fun ξ : E ↦
        (s : ℂ) ^ (α - 1) * (Complex.exp (-((s * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          (Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * F ξ)) := by
      ext ξ; dsimp only [G]; ring
    rw [hG_s, integral_const_mul, h_inner_ξ]
    ring
  have h_prod_sy : Integrable (fun p : ℝ × E ↦
      (p.1 : ℂ) ^ (α - 1) * (TauCeti.heatKernel p.1 (x - p.2) : ℂ) * f p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hm_sy : AEStronglyMeasurable (fun p : ℝ × E ↦
        (p.1 : ℂ) ^ (α - 1) * (TauCeti.heatKernel p.1 (x - p.2) : ℂ) * f p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hcpow : Measurable (fun z : ℂ ↦ z ^ (α - 1)) := by
        simp_rw [Complex.cpow_def]
        exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
          ((measurable_id.clog.mul_const _).cexp)
      have h1 : Measurable (fun p : ℝ × E ↦ (p.1 : ℂ) ^ (α - 1)) :=
        hcpow.comp (Complex.continuous_ofReal.measurable.comp measurable_fst)
      have h2 : Measurable (fun p : ℝ × E ↦
          (TauCeti.heatKernel p.1 (x - p.2) : ℂ) * f p.2) := by
        simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
        exact (Complex.continuous_ofReal.measurable.comp (by fun_prop)).mul
          (f.continuous.measurable.comp measurable_snd)
      exact (h1.mul h2).aestronglyMeasurable.congr (.of_forall fun p ↦ (mul_assoc _ _ _).symm)
    rw [integrable_prod_iff' hm_sy]
    have hne_x : ∀ᵐ y : E ∂volume, x - y ≠ 0 := by
      have : Nontrivial E := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact inferInstance
      rw [ae_iff]
      have hset : {y : E | ¬ x - y ≠ 0} = ({x} : Set E) := by
        ext y; simp [sub_eq_zero, eq_comm]
      rw [hset]
      exact measure_singleton x
    have h_norm_int : ∀ {y : E}, x - y ≠ 0 →
        IntegrableOn (fun s : ℝ ↦ s ^ (α.re - 1) * TauCeti.heatKernel s (x - y))
          (Ioi 0) volume := fun {y} hy0 ↦ by
      by_contra hnot
      have h0 := integral_undef hnot
      have hker := rieszPotentialKernel_eq_integral_heatKernel (n := n)
        (α := (α.re : ℂ)) hα0 hαn hy0
      have hnz : rieszPotentialKernel n (α.re : ℂ) (x - y) ≠ 0 := by
        rw [rieszPotentialKernel_apply]
        exact mul_ne_zero (inv_ne_zero (rieszGamma_ne_zero hα0 hαn))
          (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr
            (norm_pos_iff.mpr hy0).ne')))
      apply hnz
      rw [hker]
      have h_eq : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((α.re : ℂ) - 1) *
            (TauCeti.heatKernel t (x - y) : ℂ)) =
          ((∫ t in Ioi (0 : ℝ), t ^ (α.re - 1) * TauCeti.heatKernel t (x - y) : ℝ) : ℂ) := by
        have hfn : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((α.re : ℂ) - 1) *
              (TauCeti.heatKernel t (x - y) : ℂ))
            (fun t : ℝ ↦ ((t ^ (α.re - 1) * TauCeti.heatKernel t (x - y) : ℝ) : ℂ)) (Ioi 0) :=
          fun t (ht : 0 < t) ↦ by
            dsimp only
            rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.le]; push_cast; rfl
        rw [setIntegral_congr_fun measurableSet_Ioi hfn, integral_complex_ofReal]
      rw [h_eq, h0, Complex.ofReal_zero, mul_zero]
    have h_slice_y : ∀ {y : E}, x - y ≠ 0 →
        (∫ s in Ioi (0 : ℝ), ‖(s : ℂ) ^ (α - 1) *
          (TauCeti.heatKernel s (x - y) : ℂ) * f y‖) =
          Real.Gamma α.re * ‖rieszPotentialKernel n (α.re : ℂ) (x - y) * f y‖ := fun {y} hy0 ↦ by
      have h1 : Set.EqOn (fun s : ℝ ↦ ‖(s : ℂ) ^ (α - 1) *
          (TauCeti.heatKernel s (x - y) : ℂ) * f y‖)
          (fun s : ℝ ↦ (s ^ (α.re - 1) * TauCeti.heatKernel s (x - y)) * ‖f y‖) (Ioi 0) :=
        fun s (hs : 0 < s) ↦ by
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.norm_real,
            Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le]
          simp only [Complex.sub_re, Complex.one_re]
      rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_mul_const]
      have hker := rieszPotentialKernel_eq_integral_heatKernel (n := n)
        (α := (α.re : ℂ)) hα0 hαn hy0
      have hker_re : (rieszPotentialKernel n (α.re : ℂ) (x - y)).re =
          (Real.Gamma α.re)⁻¹ *
            ∫ t in Ioi (0 : ℝ), t ^ (α.re - 1) * TauCeti.heatKernel t (x - y) := by
        have hfn : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((α.re : ℂ) - 1) *
              (TauCeti.heatKernel t (x - y) : ℂ))
            (fun t : ℝ ↦ ((t ^ (α.re - 1) * TauCeti.heatKernel t (x - y) : ℝ) : ℂ)) (Ioi 0) :=
          fun t (ht : 0 < t) ↦ by
            dsimp only
            rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.le]; push_cast; rfl
        rw [hker, setIntegral_congr_fun measurableSet_Ioi hfn, integral_complex_ofReal,
          Complex.Gamma_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hker_norm : ‖rieszPotentialKernel n (α.re : ℂ) (x - y)‖ =
          (rieszPotentialKernel n (α.re : ℂ) (x - y)).re := by
        rw [rieszPotentialKernel_apply, rieszGamma_ofReal]
        have hpos_g : 0 < rieszGammaReal α.re n := rieszGammaReal_pos hα0 hαn
        have hpos_x : 0 < ‖x - y‖ := norm_pos_iff.mpr hy0
        rw [show 2 * (α.re : ℂ) - (n : ℂ) = ((2 * α.re - (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hpos_x.le, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          Complex.norm_real, Complex.ofReal_re,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos_g.le)
            (Real.rpow_nonneg hpos_x.le _))]
      have hint_val : ∫ t in Ioi (0 : ℝ), t ^ (α.re - 1) * TauCeti.heatKernel t (x - y) =
          Real.Gamma α.re * ‖rieszPotentialKernel n (α.re : ℂ) (x - y)‖ := by
        rw [hker_norm, hker_re]
        have hG : Real.Gamma α.re ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
        field_simp [hG]
      rw [hint_val, norm_mul]
      ring
    refine ⟨?_, ?_⟩
    · filter_upwards [hne_x] with y hy
      have hm_s : AEStronglyMeasurable (fun s : ℝ ↦
          (s : ℂ) ^ (α - 1) * (TauCeti.heatKernel s (x - y) : ℂ) * f y)
          (volume.restrict (Ioi 0)) := by
        have hcpow : Measurable (fun z : ℂ ↦ z ^ (α - 1)) := by
          simp_rw [Complex.cpow_def]
          exact Measurable.ite
            (measurableSet_eq_fun measurable_id measurable_const) measurable_const
            ((measurable_id.clog.mul_const _).cexp)
        simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
        exact (((hcpow.comp Complex.continuous_ofReal.measurable).mul
          (Complex.continuous_ofReal.measurable.comp (by fun_prop))).mul
            measurable_const).aestronglyMeasurable
      refine ((h_norm_int hy).const_mul ‖f y‖).mono' hm_s ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.norm_real,
        Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le]
      simp only [Complex.sub_re, Complex.one_re]; ring_nf; exact le_rfl
    · have hint_y : Integrable (fun y : E ↦
          Real.Gamma α.re * ‖rieszPotentialKernel n (α.re : ℂ) (x - y) * f y‖) volume :=
        (integrable_rieszPotentialKernel_mul_schwartz hn (α := (α.re : ℂ))
          hα0 hαn f x).norm.const_mul _
      refine hint_y.congr ?_
      filter_upwards [hne_x] with y hy
      exact (h_slice_y hy).symm
  have hRHS : (∫ s : ℝ in Ioi 0, ∫ ξ : E, G s ξ) =
      Complex.Gamma α * (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        rieszPotentialIntegral n α f x := by
    have h_s_eq : Set.EqOn (fun s : ℝ ↦ ∫ ξ : E, G s ξ)
        (fun s : ℝ ↦ (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ∫ y : E, (s : ℂ) ^ (α - 1) * (TauCeti.heatKernel s (x - y) : ℂ) * f y) (Ioi 0) := by
      intro s (hs : 0 < s)
      change ∫ ξ : E, G s ξ = (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ y : E, (s : ℂ) ^ (α - 1) * (TauCeti.heatKernel s (x - y) : ℂ) * f y
      rw [hRHS_s hs, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_s_eq, integral_const_mul,
      integral_integral_swap h_prod_sy]
    have hne_x : ∀ᵐ y : E ∂volume, x - y ≠ 0 := by
      have : Nontrivial E := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact inferInstance
      rw [ae_iff]
      have hset : {y : E | ¬ x - y ≠ 0} = ({x} : Set E) := by
        ext y; simp [sub_eq_zero, eq_comm]
      rw [hset]
      exact measure_singleton x
    have h_y_eq : (fun y : E ↦
          ∫ s in Ioi (0 : ℝ),
            (s : ℂ) ^ (α - 1) * (TauCeti.heatKernel s (x - y) : ℂ) * f y) =ᵐ[volume]
        fun y : E ↦ Complex.Gamma α * (rieszPotentialKernel n α (x - y) * f y) := by
      filter_upwards [hne_x] with y hy
      rw [integral_mul_const, rieszPotentialKernel_eq_integral_heatKernel (n := n) hα0 hαn hy]
      field_simp [hGa]
    rw [integral_congr_ae h_y_eq, integral_const_mul, rieszPotentialIntegral_def]
    ring
  have hswap := integral_integral_swap hG_int
  have hprod_eq : Complex.Gamma α * (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      MeasureTheory.bochnerFourierInv (fun ξ ↦ laplacianNegPowSymbol n α ξ * F ξ) x =
      Complex.Gamma α * (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        rieszPotentialIntegral n α f x := by
    rw [← hLHS, ← hRHS, hswap]
  exact mul_left_cancel₀ (mul_ne_zero hGa h2pi_pos_ne) hprod_eq

/-- **Theorem 3.1 `(iii)` (Fourier representation, smoothness, and decay on `C₀^∞(ℝⁿ)`)**:
for `0 < n`, `α ∈ (0, n/2)`, and `f ∈ 𝓓(⊤, ℂ)`:
1. `[|·|^{-2α} f^∧]^∨(x) = (R_{α,n} f)(x)` at every `x ∈ ℝⁿ`;
2. `R_{α,n} f ∈ C^∞(ℝⁿ)`;
3. `(R_{α,n} f)(x) = O(|x|^{2α - n})` as `|x| → ∞`. -/
theorem rieszPotentialIntegral_eq_bochnerFourierInv_testFunction {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ) / 2)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    (∀ x : EuclideanSpace ℝ (Fin n),
      MeasureTheory.bochnerFourierInv
        (fun ξ ↦ laplacianNegPowSymbol n (α : ℂ) ξ *
          MeasureTheory.bochnerFourier (φ : _ → ℂ) ξ) x =
        rieszPotentialIntegral n (α : ℂ) φ x) ∧
      ContDiff ℝ ∞ (rieszPotentialIntegral n (α : ℂ) φ) ∧
      rieszPotentialIntegral n (α : ℂ) φ =O[cocompact (EuclideanSpace ℝ (Fin n))]
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ : ℂ) ^ (2 * (α : ℂ) - (n : ℂ))) := by
  have hα0' : (0 : ℝ) < (α : ℂ).re := by simpa using hα0
  have hαn' : (α : ℂ).re < (n : ℝ) / 2 := by simpa using hαn
  let f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hf : (f : EuclideanSpace ℝ (Fin n) → ℂ) = φ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  refine ⟨fun x ↦ ?_, contDiff_rieszPotentialIntegral_testFunction hn hα0' hαn' φ,
    isBigO_rieszPotentialIntegral_cocompact hα0' hαn' φ⟩
  simpa [hf, rieszPotentialIntegral_def] using
    bochnerFourierInv_laplacianNegPowSymbol_mul_schwartz hn hα0' hαn' f x


end RieszTheorem31Parts3And4

end Papers.arxiv_2311_05095

end
