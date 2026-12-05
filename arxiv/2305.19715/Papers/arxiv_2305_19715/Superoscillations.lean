module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Infinite order
   differential operators associated with superoscillations in the half-plane barrier",
   arXiv:2305.19715 (v1), https://arxiv.org/abs/2305.19715v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19715.Defs

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Superoscillations, Exponential Type Membership, and Standard Example

This module formalizes the automatic $\mathcal{A}_1(\mathbb{C}^2)$ membership and exponential
bound for complex-measure plane-wave superpositions (`main.tex:144-150`), the specialization
relating superoscillations to supershift for $X = \mathbb{C}^2$ (`main.tex:464-466`), and the
standard two-dimensional superoscillating example (`Eq_Fn_example`, `main.tex:113-127`).

## Main declarations

* `Papers.arxiv_2305_19715.norm_complexMeasure_exp_integral_le`: exponential growth bound on
  complex-measure plane-wave integrals over closed balls.
* `Papers.arxiv_2305_19715.isExpTypeA1_complexMeasure_exp_integral` and
  `Papers.arxiv_2305_19715.IsSuperoscillating.isExpTypeA1`: automatic membership in
  $\mathcal{A}_1(\mathbb{C}^2)$.
* `Papers.arxiv_2305_19715.IsSuperoscillating.admitsSupershift_exp`: every superoscillating
  sequence admits a supershift with respect to
  $\varphi_{\mathbf{k}}(\mathbf{z}) = e^{i\mathbf{kz}}$.
* `Papers.arxiv_2305_19715.stdSuperoscCoeff`, `Papers.arxiv_2305_19715.stdSuperoscFreq`,
  `Papers.arxiv_2305_19715.stdSuperosc`, `Papers.arxiv_2305_19715.a1Tendsto_stdSuperosc`,
  `Papers.arxiv_2305_19715.isSuperoscillating_stdSuperosc`, and
  `Papers.arxiv_2305_19715.tendsto_stdSuperosc_ofRealVec`: the standard superoscillating
  sequence and its convergence in $\mathcal{A}_1(\mathbb{C}^2)$ and on $\mathbb{R}^2$.

## Source correspondence

* `main.tex` (`arXiv:2305.19715v1`, Section 1, L113–127,
  L144–150; Section 4, L464–466).

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2305_19715

/-! ### Exponential Bound and $\mathcal{A}_1(\mathbb{C}^2)$ Membership -/

private lemma norm_exp_cBilin_ofRealVec_le {k₀ : ℝ} {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀)
    (z : EuclideanSpace ℂ (Fin 2)) :
    ‖Complex.exp (Complex.I * cBilin (ofRealVec k) z)‖ ≤ Real.exp (k₀ * ‖z‖) := by
  have hk_norm : ‖k‖ ≤ k₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc (Complex.I * cBilin (ofRealVec k) z).re
      ≤ ‖Complex.I * cBilin (ofRealVec k) z‖ := Complex.re_le_norm _
    _ = ‖cBilin (ofRealVec k) z‖ := by simp
    _ ≤ ‖ofRealVec k‖ * ‖z‖ := norm_cBilin_le _ _
    _ = ‖k‖ * ‖z‖ := by rw [norm_ofRealVec]
    _ ≤ k₀ * ‖z‖ := mul_le_mul_of_nonneg_right hk_norm (norm_nonneg z)

/-- Exponential growth bound for a complex-measure superposition of plane waves supported on
`Metric.closedBall 0 k₀`. -/
theorem norm_complexMeasure_exp_integral_le {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (μ : ComplexMeasure (EuclideanSpace ℝ (Fin 2))) (z : EuclideanSpace ℂ (Fin 2)) :
    ‖∫ᵛ k in Metric.closedBall 0 k₀,
        Complex.exp (Complex.I * cBilin (ofRealVec k) z)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤
      (μ.variation (Metric.closedBall 0 k₀)).toReal * Real.exp (k₀ * ‖z‖) := by
  rcases eq_or_lt_of_le hk₀ with rfl | hk₀_pos
  · rw [Metric.closedBall_zero, VectorMeasure.integral_singleton]
    simp only [ofRealVec.map_zero, cBilin_zero_left, mul_zero, Complex.exp_zero,
      ContinuousLinearMap.mul_apply', one_mul, zero_mul, Real.exp_zero, mul_one, ← toReal_eNorm]
    exact ENNReal.toReal_mono (measure_ne_top μ.variation {0})
      (VectorMeasure.eNorm_measure_le_variation μ {0})
  · have hle := VectorMeasure.norm_setIntegral_le_of_norm_le_const
      (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ) (s := Metric.closedBall 0 k₀)
      (C := Real.exp (k₀ * ‖z‖)) (fun k hk ↦ norm_exp_cBilin_ofRealVec_le hk z)
    rw [ContinuousLinearMap.opNorm_mul, mul_one, Measure.real_def] at hle
    linarith [hk₀_pos]

private lemma jordan_parts_le_variation {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) :
    σ.toJordanDecomposition.posPart ≤ σ.variation ∧
      σ.toJordanDecomposition.negPart ≤ σ.variation := by
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := σ.toJordanDecomposition_spec
  refine ⟨Measure.le_iff.mpr fun r hr ↦ ?_, Measure.le_iff.mpr fun r hr ↦ ?_⟩
  · rw [hpos, σ.toMeasureOfZeroLE_apply hi₂ hi₁ hr, ← ENNReal.ofReal_eq_coe_nnreal,
      ← Real.eNorm_of_nonneg (σ.nonneg_of_zero_le_restrict
        (σ.zero_le_restrict_subset hi₁ Set.inter_subset_left hi₂))]
    exact (σ.eNorm_measure_le_variation (i ∩ r)).trans (measure_mono Set.inter_subset_right)
  · rw [hneg, σ.toMeasureOfLEZero_apply hi₃ hi₁.compl hr, ← ENNReal.ofReal_eq_coe_nnreal,
      ← Real.eNorm_of_nonneg (neg_nonneg.mpr (σ.nonpos_of_restrict_le_zero
        (σ.restrict_le_zero_subset hi₁.compl Set.inter_subset_left hi₃))), eNorm_neg]
    exact (σ.eNorm_measure_le_variation (iᶜ ∩ r)).trans (measure_mono Set.inter_subset_right)

private lemma complexMeasure_integral_ofReal_signed {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) {f : X → ℂ} (hf : σ.Integrable f) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
        (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X)] =
      ∫ x, f x ∂σ.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
  have hre : σ.Integrable (fun x ↦ (f x).re) := hf.re
  have him : σ.Integrable (fun x ↦ (f x).im) := hf.im
  have hreℂ : (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X).Integrable
      (fun x ↦ ((f x).re : ℂ)) := (VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr hre).ofReal
  have himℂ : (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X).Integrable
      (fun x ↦ Complex.I * ((f x).im : ℂ)) :=
    ((VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr him).ofReal).const_mul _
  have hreim (x : X) : f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hofReal (g : X → ℝ) : ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X)] =
      ((∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] : ℝ) : ℂ) := by
    simpa [Complex.coe_algebraMap] using
      VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ) (σ := σ) (f := g)
  have hL : ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
        (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure X)] =
      (((∫ x, (f x).re ∂σ.toJordanDecomposition.posPart -
          ∫ x, (f x).re ∂σ.toJordanDecomposition.negPart : ℝ) : ℂ) +
        Complex.I * ((∫ x, (f x).im ∂σ.toJordanDecomposition.posPart -
          ∫ x, (f x).im ∂σ.toJordanDecomposition.negPart : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [show f = (fun x ↦ ((f x).re : ℂ)) + (fun x ↦ Complex.I * ((f x).im : ℂ)) from
        funext hreim]
    rw [VectorMeasure.integral_add hreℂ himℂ, VectorMeasure.integral_const_mul, hofReal, hofReal,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hre,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ him]
  have hparts := jordan_parts_le_variation σ
  have hsplit_pos (m : Measure X) (hm : Integrable f m) :
      ∫ x, f x ∂m = ((∫ x, (f x).re ∂m : ℝ) : ℂ) + Complex.I * ((∫ x, (f x).im ∂m : ℝ) : ℂ) := by
    have hre_m : Integrable (fun x ↦ (f x).re) m := by simpa [RCLike.re_to_complex] using hm.re
    have him_m : Integrable (fun x ↦ (f x).im) m := by simpa [RCLike.im_to_complex] using hm.im
    rw [show (∫ x, f x ∂m) = ∫ x, ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) ∂m from
        integral_congr_ae (Eventually.of_forall hreim),
      integral_add (by simpa using hre_m.ofReal (𝕜 := ℂ))
        (by simpa using (him_m.ofReal (𝕜 := ℂ)).const_mul Complex.I),
      integral_complex_ofReal, integral_const_mul, integral_complex_ofReal]
  rw [hL, hsplit_pos _ (hf.mono_measure hparts.1), hsplit_pos _ (hf.mono_measure hparts.2)]
  push_cast; ring

private lemma complexMeasure_integral_eq_jordan {X : Type*} [MeasurableSpace X]
    (ν : ComplexMeasure X) {f : X → ℂ} (hf : ν.Integrable f) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
      (∫ x, f x ∂(VectorMeasure.scalarMeasureRealPart ν).toJordanDecomposition.posPart -
        ∫ x, f x ∂(VectorMeasure.scalarMeasureRealPart ν).toJordanDecomposition.negPart) +
      Complex.I *
      (∫ x, f x ∂(VectorMeasure.scalarMeasureImagPart ν).toJordanDecomposition.posPart -
        ∫ x, f x ∂(VectorMeasure.scalarMeasureImagPart ν).toJordanDecomposition.negPart) := by
  have hre := hf.scalarMeasureRealPart; have him := hf.scalarMeasureImagPart
  have hre' : (VectorMeasure.scalarMeasureOfReal
      (VectorMeasure.scalarMeasureRealPart ν) : ComplexMeasure X).Integrable f :=
    VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr hre
  have him'' : (VectorMeasure.scalarMeasureOfReal
      (VectorMeasure.scalarMeasureImagPart ν) : ComplexMeasure X).Integrable f :=
    VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr him
  have him' : (Complex.I • (VectorMeasure.scalarMeasureOfReal
      (VectorMeasure.scalarMeasureImagPart ν) : ComplexMeasure X)).Integrable f := by
    refine Integrable.mono_measure him'' ?_
    rw [VectorMeasure.variation_smul, @VectorMeasure.variation_scalarMeasureOfReal X ℂ _ _
      (VectorMeasure.scalarMeasureImagPart ν)]
    simp [Complex.nnNorm_I]
  conv_lhs =>
    rw [← VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart ν, RCLike.I_to_complex]
  rw [VectorMeasure.integral_add_vectorMeasure hre' him',
    VectorMeasure.integral_smul_vectorMeasure_mul,
    complexMeasure_integral_ofReal_signed _ hre, complexMeasure_integral_ofReal_signed _ him]

private lemma ae_mem_of_signedPart {X : Type*} [MeasurableSpace X]
    {μ : ComplexMeasure X} {s : Set X} (hs : MeasurableSet s)
    (σ : SignedMeasure X) (hσ : σ.variation ≤ (μ.restrict s).variation) :
    (∀ᵐ x ∂σ.toJordanDecomposition.posPart, x ∈ s) ∧
      (∀ᵐ x ∂σ.toJordanDecomposition.negPart, x ∈ s) := by
  have hcompl : σ.variation sᶜ = 0 := by
    have h1 := hσ sᶜ
    rw [VectorMeasure.variation_restrict hs, Measure.restrict_apply hs.compl,
      compl_inter_self, measure_empty, nonpos_iff_eq_zero] at h1
    exact h1
  have hparts := jordan_parts_le_variation σ
  exact ⟨ae_iff.mpr (nonpos_iff_eq_zero.mp (hcompl ▸ hparts.1 sᶜ)),
    ae_iff.mpr (nonpos_iff_eq_zero.mp (hcompl ▸ hparts.2 sᶜ))⟩

private lemma differentiable_integral_jordan {k₀ : ℝ} (hk₀ : 0 < k₀)
    (m : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure m]
    (hm : ∀ᵐ k ∂m, k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦
      ∫ k, Complex.exp (Complex.I * cBilin (ofRealVec k) z) ∂m) := by
  let clamp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ (k₀ / max k₀ ‖k‖) • k
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun k ↦ ofRealVec (clamp k)
  have hclamp_cont : Continuous clamp :=
    (continuous_const.div (continuous_const.max continuous_norm)
      fun k ↦ (lt_of_lt_of_le hk₀ (le_max_left _ _)).ne').smul continuous_id
  have hφK : ∀ k, φ k ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) k₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_ofRealVec]
    have hmax : 0 < max k₀ ‖k‖ := lt_of_lt_of_le hk₀ (le_max_left _ _)
    calc ‖(k₀ / max k₀ ‖k‖) • k‖ = k₀ * (‖k‖ / max k₀ ‖k‖) := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hk₀.le hmax.le)]; ring
      _ ≤ k₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hmax).mpr (le_max_right _ _)) hk₀.le
      _ = k₀ := mul_one k₀
  have hφ_eq : ∀ k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀, φ k = ofRealVec k :=
    fun k hk ↦ by
      have hk' : ‖k‖ ≤ k₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
      simp [φ, clamp, max_eq_left hk', div_self hk₀.ne']
  let f : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) → ℂ :=
    fun p ↦ Complex.exp (Complex.I * cBilin p.2 p.1)
  have hf_diff : Differentiable ℂ f := by
    let p0 := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
    let p1 := EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)
    let fstL := ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
    let sndL := ContinuousLinearMap.snd ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
    have hfun : (fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) ↦ cBilin p.2 p.1) =
        ⇑(p0.comp sndL) * ⇑(p0.comp fstL) + ⇑(p1.comp sndL) * ⇑(p1.comp fstL) := by
      ext p; rw [cBilin_def]; rfl
    have hbilin : Differentiable ℂ
        (fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) ↦ cBilin p.2 p.1) := by
      rw [hfun]
      exact ((p0.comp sndL).differentiable.mul (p0.comp fstL).differentiable).add
        ((p1.comp sndL).differentiable.mul (p1.comp fstL).differentiable)
    exact (hbilin.const_mul Complex.I).cexp
  have heq : (fun z : EuclideanSpace ℂ (Fin 2) ↦
      ∫ k, Complex.exp (Complex.I * cBilin (ofRealVec k) z) ∂m) =
      fun z ↦ ∫ k, (1 : ℂ) • f (z, φ k) ∂m := by
    ext z; refine integral_congr_ae ?_; filter_upwards [hm] with k hk; simp [f, hφ_eq k hk]
  rw [heq]; intro z
  exact (TauCeti.analyticAt_integral_smul (p := z) (isCompact_closedBall 0 k₀)
    (continuous_ofRealVec.comp hclamp_cont) hφK
    (fun y _ ↦ hf_diff.differentiableOn.analyticAt_of_finiteDimensional
      (isOpen_univ.mem_nhds (mem_univ (z, y)))) (integrable_const (1 : ℂ))).differentiableAt

/-- Any function $F(\mathbf{z}) = \int_{|\mathbf{k}| \le k_0} e^{i\mathbf{k}\mathbf{z}}
\, d\mu(\mathbf{k})$ automatically belongs to $\mathcal{A}_1(\mathbb{C}^2)$ (`main.tex:144-150`). -/
theorem isExpTypeA1_complexMeasure_exp_integral {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (μ : ComplexMeasure (EuclideanSpace ℝ (Fin 2))) :
    IsExpTypeA1 (fun z ↦ ∫ᵛ k in Metric.closedBall 0 k₀,
      Complex.exp (Complex.I * cBilin (ofRealVec k) z)
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
  rw [isExpTypeA1_def]
  refine ⟨?_, (μ.variation (Metric.closedBall 0 k₀)).toReal, ENNReal.toReal_nonneg, k₀, hk₀,
    fun z ↦ norm_complexMeasure_exp_integral_le hk₀ μ z⟩
  rcases eq_or_lt_of_le hk₀ with rfl | hk₀_pos
  · rw [show (fun z : EuclideanSpace ℂ (Fin 2) ↦ ∫ᵛ k in Metric.closedBall 0 0,
        Complex.exp (Complex.I * cBilin (ofRealVec k) z)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = fun _ ↦ μ {0} from funext fun z ↦ by
      rw [Metric.closedBall_zero, VectorMeasure.integral_singleton]; simp]
    exact differentiable_const _
  · let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 k₀
    have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
    let ν : ComplexMeasure (EuclideanSpace ℝ (Fin 2)) := μ.restrict s
    let g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun z k ↦ Complex.exp (Complex.I * cBilin (ofRealVec k) z)
    have hint (z : EuclideanSpace ℂ (Fin 2)) : ν.Integrable (g z) := by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_restrict hs]
      refine Integrable.of_bound ((continuous_const.mul
        ((differentiable_cBilin_left z).continuous.comp
          continuous_ofRealVec)).cexp).aestronglyMeasurable (Real.exp (k₀ * ‖z‖)) ?_
      filter_upwards [ae_restrict_mem hs] with k hk; exact norm_exp_cBilin_ofRealVec_le hk z
    rw [show (fun z ↦ ∫ᵛ k in s, g z k ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = fun z ↦
        (∫ k, g z k ∂(VectorMeasure.scalarMeasureRealPart ν).toJordanDecomposition.posPart -
          ∫ k, g z k ∂(VectorMeasure.scalarMeasureRealPart ν).toJordanDecomposition.negPart) +
        Complex.I * (∫ k, g z k
            ∂(VectorMeasure.scalarMeasureImagPart ν).toJordanDecomposition.posPart -
          ∫ k, g z k ∂(VectorMeasure.scalarMeasureImagPart ν).toJordanDecomposition.negPart) from
      funext fun z ↦ complexMeasure_integral_eq_jordan ν (hint z)]
    have hre := ae_mem_of_signedPart hs (VectorMeasure.scalarMeasureRealPart ν)
      (VectorMeasure.variation_scalarMeasureRealPart_le ν)
    have him := ae_mem_of_signedPart hs (VectorMeasure.scalarMeasureImagPart ν)
      (VectorMeasure.variation_scalarMeasureImagPart_le ν)
    exact ((differentiable_integral_jordan hk₀_pos _ hre.1).sub
      (differentiable_integral_jordan hk₀_pos _ hre.2)).add
      (((differentiable_integral_jordan hk₀_pos _ him.1).sub
        (differentiable_integral_jordan hk₀_pos _ him.2)).const_mul Complex.I)

/-- Every term of a superoscillating sequence belongs to $\mathcal{A}_1(\mathbb{C}^2)$
(`main.tex:144-150`). -/
theorem IsSuperoscillating.isExpTypeA1 {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : IsSuperoscillating F) (n : ℕ) : IsExpTypeA1 (F n) := by
  rw [isSuperoscillating_def] at hF; obtain ⟨k₀, hk₀, μ, _, _, hrep, _⟩ := hF
  rw [funext (hrep n)]; exact isExpTypeA1_complexMeasure_exp_integral hk₀.le (μ n)

/-! ### Superoscillations Specialize Supershift (`main.tex:464-466`) -/

/-- Any superoscillating sequence admits a supershift with respect to the plane-wave family
$\varphi_{\mathbf{k}}(\mathbf{z}) = e^{i\mathbf{k}\mathbf{z}}$ on $X = \mathbb{C}^2$
(`main.tex:464-466`). -/
theorem IsSuperoscillating.admitsSupershift_exp {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : IsSuperoscillating F) :
    AdmitsSupershift
      (fun k z : EuclideanSpace ℂ (Fin 2) ↦ Complex.exp (Complex.I * cBilin k z)) F := by
  rw [isSuperoscillating_def] at hF; obtain ⟨k₀, hk₀, μ, a, ha, hrep, htend⟩ := hF
  rw [admitsSupershift_def]
  refine ⟨fun z ↦ ((differentiable_cBilin_left z).continuous.const_mul Complex.I).cexp,
    k₀, hk₀, fun n ↦ (μ n).map ofRealVec, ofRealVec a, by simpa [norm_ofRealVec] using ha,
    ?_, fun K hK ↦ htend.tendstoUniformlyOn_compact hK⟩
  intro n z
  have hpre : ofRealVec ⁻¹' Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) k₀ =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀ := by
    ext k; simp [Metric.mem_closedBall, dist_zero_right]
  rw [isClosedEmbedding_ofRealVec.setIntegral_map_vectorMeasure
    Metric.isClosed_closedBall.measurableSet, hpre]
  exact hrep n z

/-- Convergence in $\mathcal{A}_1(\mathbb{C}^2)$ implies pointwise convergence at every
$\mathbf{z} \in \mathbb{C}^2$. -/
theorem A1Tendsto.tendsto_at {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ}
    {F₀ : EuclideanSpace ℂ (Fin 2) → ℂ} (h : A1Tendsto F F₀) (z : EuclideanSpace ℂ (Fin 2)) :
    Tendsto (fun n ↦ F n z) atTop (𝓝 (F₀ z)) :=
  (h.tendstoUniformlyOn_compact isCompact_singleton).tendsto_at (mem_singleton z)

/-! ### Standard Superoscillating Example (`Eq_Fn_example`, `main.tex:113-127`) -/

/-- Binomial coefficient weight $C_j(n) = \binom{n}{j} \left(\frac{1+a}{2}\right)^{n-j}
\left(\frac{1-a}{2}\right)^j$ in `Eq_Fn_example`. -/
noncomputable def stdSuperoscCoeff (a : ℝ) (n j : ℕ) : ℂ :=
  (((Nat.choose n j : ℝ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j : ℝ) : ℂ)

/-- Definitional unfolding of `stdSuperoscCoeff`. -/
theorem stdSuperoscCoeff_def (a : ℝ) (n : ℕ) : stdSuperoscCoeff a n = fun j ↦
    (((Nat.choose n j : ℝ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j : ℝ) : ℂ) := by
  funext j; rw [stdSuperoscCoeff]

@[simp]
theorem stdSuperoscCoeff_apply (a : ℝ) (n j : ℕ) : stdSuperoscCoeff a n j =
    (((Nat.choose n j : ℝ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j : ℝ) : ℂ) := by
  rw [stdSuperoscCoeff_def]

/-- Discrete frequency $k_j(n) = 1 - \frac{2j}{n}$ in `Eq_Fn_example`. -/
noncomputable def stdSuperoscFreq (n j : ℕ) : ℝ := 1 - 2 * (j : ℝ) / (n : ℝ)

/-- Definitional unfolding of `stdSuperoscFreq`. -/
theorem stdSuperoscFreq_def (n : ℕ) :
    stdSuperoscFreq n = fun j : ℕ ↦ 1 - 2 * (j : ℝ) / (n : ℝ) := by funext j; rw [stdSuperoscFreq]

@[simp]
theorem stdSuperoscFreq_apply (n j : ℕ) :
    stdSuperoscFreq n j = 1 - 2 * (j : ℝ) / (n : ℝ) := by rw [stdSuperoscFreq_def]

/-- The standard two-dimensional superoscillating sequence
$F_n(\mathbf{z}) = \sum_{j=0}^n C_j(n) e^{i k_j(n)^{p_1} z_1 + i k_j(n)^{p_2} z_2}$
(`Eq_Fn_example`, `main.tex:113-114`). -/
noncomputable def stdSuperosc (a : ℝ) (p₁ p₂ : ℕ) (n : ℕ)
    (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), stdSuperoscCoeff a n j * Complex.exp (Complex.I *
    (((stdSuperoscFreq n j ^ p₁ : ℝ) : ℂ) * z 0 + ((stdSuperoscFreq n j ^ p₂ : ℝ) : ℂ) * z 1))

/-- Definitional unfolding of `stdSuperosc`. -/
theorem stdSuperosc_def (a : ℝ) (p₁ p₂ n : ℕ) : stdSuperosc a p₁ p₂ n = fun z ↦
    ∑ j ∈ Finset.range (n + 1), stdSuperoscCoeff a n j * Complex.exp (Complex.I *
      (((stdSuperoscFreq n j ^ p₁ : ℝ) : ℂ) * z 0 +
       ((stdSuperoscFreq n j ^ p₂ : ℝ) : ℂ) * z 1)) := by funext z; rw [stdSuperosc]

theorem stdSuperosc_apply (a : ℝ) (p₁ p₂ n : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    stdSuperosc a p₁ p₂ n z = ∑ j ∈ Finset.range (n + 1), stdSuperoscCoeff a n j *
      Complex.exp (Complex.I * (((stdSuperoscFreq n j ^ p₁ : ℝ) : ℂ) * z 0 +
        ((stdSuperoscFreq n j ^ p₂ : ℝ) : ℂ) * z 1)) := by rw [stdSuperosc_def]

private noncomputable def stdKVec (p₁ p₂ n j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![stdSuperoscFreq n j ^ p₁, stdSuperoscFreq n j ^ p₂]

private lemma abs_stdSuperoscFreq_le_one {n j : ℕ} (hj : j ≤ n) : |stdSuperoscFreq n j| ≤ 1 := by
  rw [stdSuperoscFreq_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl := Nat.le_zero.mp hj; norm_num
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv : 2 * (j : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]; linarith [show (j : ℝ) ≤ n from Nat.cast_le.mpr hj]
    exact abs_le.mpr ⟨by linarith,
      by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * j) hn_pos.le]⟩

private lemma norm_stdKVec_le_sqrt_two (p₁ p₂ : ℕ) {n j : ℕ} (hj : j ≤ n) :
    ‖stdKVec p₁ p₂ n j‖ ≤ Real.sqrt 2 := by
  have hf := abs_stdSuperoscFreq_le_one hj
  have hsq (p : ℕ) : (stdSuperoscFreq n j ^ p) ^ 2 ≤ 1 := by
    have h1 : |stdSuperoscFreq n j ^ p| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hf
    rw [← sq_abs]; nlinarith [abs_nonneg (stdSuperoscFreq n j ^ p)]
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_sqrt
  have h0 : stdKVec p₁ p₂ n j 0 = stdSuperoscFreq n j ^ p₁ := rfl
  have h1 : stdKVec p₁ p₂ n j 1 = stdSuperoscFreq n j ^ p₂ := rfl
  simp only [h0, h1, Real.norm_eq_abs, sq_abs]; linarith [hsq p₁, hsq p₂]

private lemma stdSuperosc_eq_vectorMeasure_integral (a : ℝ) (p₁ p₂ n : ℕ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    stdSuperosc a p₁ p₂ n z =
      ∫ᵛ k in Metric.closedBall 0 (Real.sqrt 2),
        Complex.exp (Complex.I * cBilin (ofRealVec k) z)
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          ∑ j ∈ Finset.range (n + 1),
            stdSuperoscCoeff a n j • VectorMeasure.dirac (stdKVec p₁ p₂ n j) 1] := by
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (Real.sqrt 2)
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ Complex.exp (Complex.I * cBilin (ofRealVec k) z)
  rw [← VectorMeasure.integral_indicator Metric.isClosed_closedBall.measurableSet]
  have hint : ∀ j ∈ Finset.range (n + 1),
      (stdSuperoscCoeff a n j • VectorMeasure.dirac (stdKVec p₁ p₂ n j) (1 : ℂ)).Integrable
        (s.indicator f) := fun j _ ↦ by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_smul, VectorMeasure.variation_dirac]
    simp only [eNorm_one, one_smul]
    rw [show (‖stdSuperoscCoeff a n j‖₊ • Measure.dirac (stdKVec p₁ p₂ n j)) =
      (‖stdSuperoscCoeff a n j‖₊ : ℝ≥0∞) • Measure.dirac (stdKVec p₁ p₂ n j) from rfl]
    exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [VectorMeasure.integral_finsetSum_vectorMeasure hint, stdSuperosc_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmem : stdKVec p₁ p₂ n j ∈ s := by
    simpa [s, Metric.mem_closedBall, dist_zero_right] using
      norm_stdKVec_le_sqrt_two p₁ p₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [VectorMeasure.integral_smul_vectorMeasure_mul, VectorMeasure.integral_dirac,
    ContinuousLinearMap.mul_apply', mul_one, Set.indicator_of_mem hmem,
    show f (stdKVec p₁ p₂ n j) = Complex.exp (Complex.I * (((stdSuperoscFreq n j ^ p₁ : ℝ) : ℂ) *
      z 0 + ((stdSuperoscFreq n j ^ p₂ : ℝ) : ℂ) * z 1)) by
      dsimp only [f]; rw [cBilin_def, ofRealVec_apply, ofRealVec_apply]; rfl]

private noncomputable def cMoment (a : ℝ) (n M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * ((1 + a) / 2) ^ (n - j) *
    ((1 - a) / 2) ^ j * (1 - 2 * (j : ℝ) / (n : ℝ)) ^ M

private lemma powerSeries_rescale_exp_pow (r : ℝ) (k : ℕ) :
    (PowerSeries.rescale r (PowerSeries.exp ℝ)) ^ k =
      PowerSeries.rescale ((k : ℝ) * r) (PowerSeries.exp ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add]; push_cast; ring_nf

private lemma coeff_powerSeries_P_pow (a : ℝ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    PowerSeries.coeff M
      ((PowerSeries.C ((1 + a) / 2) * PowerSeries.rescale (1 / (n : ℝ)) (PowerSeries.exp ℝ) +
        PowerSeries.C ((1 - a) / 2) *
          PowerSeries.rescale (-1 / (n : ℝ)) (PowerSeries.exp ℝ)) ^ n) =
      cMoment a n M / (M.factorial : ℝ) := by
  have hbinom :
      (PowerSeries.C ((1 + a) / 2) * PowerSeries.rescale (1 / (n : ℝ)) (PowerSeries.exp ℝ) +
        PowerSeries.C ((1 - a) / 2) *
          PowerSeries.rescale (-1 / (n : ℝ)) (PowerSeries.exp ℝ)) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.C ((Nat.choose n j : ℝ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j) *
          PowerSeries.rescale (1 - 2 * (j : ℝ) / (n : ℝ)) (PowerSeries.exp ℝ) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfreq : ((j : ℝ) * (-1 / (n : ℝ)) + ((n - j : ℕ) : ℝ) * (1 / (n : ℝ))) =
        1 - 2 * (j : ℝ) / (n : ℝ) := by rw [Nat.cast_sub hj_le]; field_simp [hn_ne]; ring
    rw [mul_pow, mul_pow, ← map_pow PowerSeries.C, ← map_pow PowerSeries.C,
      powerSeries_rescale_exp_pow, powerSeries_rescale_exp_pow]
    rw [show (PowerSeries.C (((1 - a) / 2) ^ j) *
          PowerSeries.rescale ((j : ℝ) * (-1 / (n : ℝ))) (PowerSeries.exp ℝ)) *
        (PowerSeries.C (((1 + a) / 2) ^ (n - j)) *
          PowerSeries.rescale (((n - j : ℕ) : ℝ) * (1 / (n : ℝ))) (PowerSeries.exp ℝ)) *
        (Nat.choose n j : PowerSeries ℝ) =
      PowerSeries.C ((Nat.choose n j : ℝ) * ((1 + a) / 2) ^ (n - j) * ((1 - a) / 2) ^ j) *
        (PowerSeries.rescale ((j : ℝ) * (-1 / (n : ℝ))) (PowerSeries.exp ℝ) *
          PowerSeries.rescale (((n - j : ℕ) : ℝ) * (1 / (n : ℝ))) (PowerSeries.exp ℝ)) by
      simp only [map_natCast, map_mul]; ring, PowerSeries.exp_mul_exp_eq_exp_add, hfreq]
  rw [hbinom, map_sum, cMoment, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring

private lemma coeff_mul_le_of_nonneg {F₁ F₂ G₁ G₂ : PowerSeries ℝ}
    (hF1 : ∀ k, 0 ≤ PowerSeries.coeff k F₁)
    (hF : ∀ k, PowerSeries.coeff k F₁ ≤ PowerSeries.coeff k F₂)
    (hG1 : ∀ k, 0 ≤ PowerSeries.coeff k G₁)
    (hG : ∀ k, PowerSeries.coeff k G₁ ≤ PowerSeries.coeff k G₂) (k : ℕ) :
    PowerSeries.coeff k (F₁ * G₁) ≤ PowerSeries.coeff k (F₂ * G₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun p _ ↦
    mul_le_mul (hF p.1) (hG p.2) (hG1 p.2) ((hF1 p.1).trans (hF p.1))

private lemma coeff_pow_nonneg_and_le {F G : PowerSeries ℝ}
    (hF : ∀ k, 0 ≤ PowerSeries.coeff k F)
    (hFG : ∀ k, PowerSeries.coeff k F ≤ PowerSeries.coeff k G) (m : ℕ) :
    (∀ k, 0 ≤ PowerSeries.coeff k (F ^ m)) ∧
      (∀ k, PowerSeries.coeff k (F ^ m) ≤ PowerSeries.coeff k (G ^ m)) := by
  induction m with
  | zero =>
    refine ⟨fun k ↦ ?_, fun k ↦ by simp⟩
    simp only [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine ⟨fun k ↦ ?_, coeff_mul_le_of_nonneg ih.1 ih.2 hF hFG⟩
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (ih.1 p.1) (hF p.2)

private lemma cMoment_bound {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    0 ≤ a ^ M - cMoment a n M ∧
      a ^ M - cMoment a n M ≤ ((M * (M - 1) : ℕ) : ℝ) / (2 * (n : ℝ)) * a ^ M := by
  let P : PowerSeries ℝ :=
    PowerSeries.C ((1 + a) / 2) * PowerSeries.rescale (1 / (n : ℝ)) (PowerSeries.exp ℝ) +
      PowerSeries.C ((1 - a) / 2) * PowerSeries.rescale (-1 / (n : ℝ)) (PowerSeries.exp ℝ)
  let Q : PowerSeries ℝ := PowerSeries.rescale (a / (n : ℝ)) (PowerSeries.exp ℝ)
  let c : ℕ → ℝ := fun k ↦ ((1 + a) + (1 - a) * (-1 : ℝ) ^ k) / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hP_coeff (k : ℕ) :
      PowerSeries.coeff k P = c k * (1 / (n : ℝ)) ^ k / (k.factorial : ℝ) := by
    simp only [P, c, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring
  have hQ_coeff (k : ℕ) :
      PowerSeries.coeff k Q = a ^ k * (1 / (n : ℝ)) ^ k / (k.factorial : ℝ) := by
    simp only [Q, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast]; ring
  have hck (k : ℕ) : 0 ≤ c k ∧ c k ≤ a ^ k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show c (m + m) = 1 by dsimp [c]; rw [← two_mul, pow_mul]; norm_num]
      exact ⟨zero_le_one, one_le_pow₀ ha.le⟩
    · rw [show c (2 * m + 1) = a by dsimp [c]; rw [pow_add, pow_mul]; norm_num; ring]
      exact ⟨by linarith, le_self_pow₀ ha.le (by omega)⟩
  have hP_nn : ∀ k, 0 ≤ PowerSeries.coeff k P := fun k ↦ by
    rw [hP_coeff]; exact div_nonneg (mul_nonneg (hck k).1 (by positivity)) (Nat.cast_nonneg _)
  have hPQ : ∀ k, PowerSeries.coeff k P ≤ PowerSeries.coeff k Q := fun k ↦ by
    rw [hP_coeff, hQ_coeff]; gcongr; exact (hck k).2
  let R : PowerSeries ℝ := PowerSeries.C (a ^ 2 / (2 * (n : ℝ) ^ 2)) * (PowerSeries.X ^ 2 * Q)
  have hQP_le : ∀ k, PowerSeries.coeff k (Q - P) ≤ PowerSeries.coeff k R := fun k ↦ by
    rw [map_sub]
    rcases k with _ | _ | m
    · rw [hQ_coeff 0, hP_coeff 0]; simp [R, c]
    · rw [hQ_coeff 1, hP_coeff 1]
      simp only [R, c, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      norm_num; ring_nf; exact le_rfl
    · rw [show PowerSeries.coeff (m + 2) R =
          (a ^ 2 / (2 * (n : ℝ) ^ 2)) * PowerSeries.coeff m Q by simp [R, PowerSeries.coeff_C_mul],
        hQ_coeff (m + 2), hP_coeff (m + 2), hQ_coeff m, ← sub_div, ← sub_mul]
      have hfac_ge : 2 * (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast (show 2 * m.factorial ≤ (m + 2).factorial by
          rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by nlinarith))
      have hle_diff : a ^ (m + 2) - c (m + 2) ≤ a ^ 2 * a ^ m := by
        linarith [(hck (m + 2)).1, show a ^ (m + 2) = a ^ 2 * a ^ m by rw [pow_add]; ring]
      have hnum : (a ^ (m + 2) - c (m + 2)) * (1 / (n : ℝ)) ^ (m + 2) ≤
          (a ^ 2 * a ^ m) * ((1 / (n : ℝ)) ^ 2 * (1 / (n : ℝ)) ^ m) := by
        rw [pow_add (1 / (n : ℝ)) m 2, mul_comm ((1 / (n : ℝ)) ^ m)]
        exact mul_le_mul_of_nonneg_right hle_diff (by positivity)
      calc (a ^ (m + 2) - c (m + 2)) * (1 / (n : ℝ)) ^ (m + 2) / ((m + 2).factorial : ℝ)
          ≤ (a ^ 2 * a ^ m) * ((1 / (n : ℝ)) ^ 2 * (1 / (n : ℝ)) ^ m) / (2 * (m.factorial : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hfac_ge
        _ = (a ^ 2 / (2 * (n : ℝ) ^ 2)) * (a ^ m * (1 / (n : ℝ)) ^ m / (m.factorial : ℝ)) := by
            field_simp [hn_pos.ne']
  have hQ_pow_n : Q ^ n = PowerSeries.rescale a (PowerSeries.exp ℝ) := by
    dsimp [Q]; rw [powerSeries_rescale_exp_pow,
      show (n : ℝ) * (a / (n : ℝ)) = a by field_simp [hn_pos.ne']]
  have hPQ_pow := coeff_pow_nonneg_and_le hP_nn hPQ
  let S : PowerSeries ℝ := ∑ r ∈ Finset.range n, Q ^ r * P ^ (n - 1 - r)
  have hS_nn (k : ℕ) : 0 ≤ PowerSeries.coeff k S := by
    rw [map_sum]; exact Finset.sum_nonneg fun r _ ↦ by
      rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg
        ((hPQ_pow r).1 p.1 |>.trans ((hPQ_pow r).2 p.1)) ((hPQ_pow (n - 1 - r)).1 p.2)
  have hS_le (k : ℕ) :
      PowerSeries.coeff k S ≤ PowerSeries.coeff k (PowerSeries.C (n : ℝ) * Q ^ (n - 1)) := by
    rw [map_sum, PowerSeries.coeff_C_mul]
    calc ∑ r ∈ Finset.range n, PowerSeries.coeff k (Q ^ r * P ^ (n - 1 - r))
        ≤ ∑ _ ∈ Finset.range n, PowerSeries.coeff k (Q ^ (n - 1)) :=
          Finset.sum_le_sum fun r hr ↦ by
            have hr_lt : r < n := Finset.mem_range.mp hr
            have hmul := coeff_mul_le_of_nonneg
              (fun j ↦ (hPQ_pow r).1 j |>.trans ((hPQ_pow r).2 j)) (fun _ ↦ le_rfl)
              (hPQ_pow (n - 1 - r)).1 (hPQ_pow (n - 1 - r)).2 k
            rwa [← pow_add, show r + (n - 1 - r) = n - 1 by omega] at hmul
      _ = (n : ℝ) * PowerSeries.coeff k (Q ^ (n - 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have htele : Q ^ n - P ^ n = (Q - P) * S := by
    simpa [S] using ((Commute.all Q P).mul_geom_sum₂ n).symm
  have hQP_nn (k : ℕ) : 0 ≤ PowerSeries.coeff k (Q - P) := by rw [map_sub, sub_nonneg]; exact hPQ k
  have hdiff_nn : 0 ≤ PowerSeries.coeff M (Q ^ n - P ^ n) := by
    rw [htele, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hQP_nn p.1) (hS_nn p.2)
  have hdiff_le : PowerSeries.coeff M (Q ^ n - P ^ n) ≤
      PowerSeries.coeff M (R * (PowerSeries.C (n : ℝ) * Q ^ (n - 1))) := by
    rw [htele]; exact coeff_mul_le_of_nonneg hQP_nn hQP_le hS_nn hS_le M
  have hR_prod : R * (PowerSeries.C (n : ℝ) * Q ^ (n - 1)) =
      PowerSeries.C (a ^ 2 / (2 * (n : ℝ))) * (PowerSeries.X ^ 2 * Q ^ n) := by
    have h1 : Q * Q ^ (n - 1) = Q ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    calc R * (PowerSeries.C (n : ℝ) * Q ^ (n - 1))
        = (PowerSeries.C (a ^ 2 / (2 * (n : ℝ) ^ 2)) * PowerSeries.C (n : ℝ)) *
            (PowerSeries.X ^ 2 * (Q * Q ^ (n - 1))) := by dsimp [R]; ring
      _ = PowerSeries.C (a ^ 2 / (2 * (n : ℝ))) * (PowerSeries.X ^ 2 * Q ^ n) := by
            rw [← map_mul, h1]; congr 2; field_simp [hn_pos.ne']
  have hLHS : PowerSeries.coeff M (Q ^ n - P ^ n) =
      (a ^ M - cMoment a n M) / (M.factorial : ℝ) := by
    rw [map_sub, hQ_pow_n, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      coeff_powerSeries_P_pow a hn M]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; ring
  have hRHS : PowerSeries.coeff M (R * (PowerSeries.C (n : ℝ) * Q ^ (n - 1))) =
      ((M * (M - 1) : ℕ) : ℝ) / (2 * (n : ℝ)) * a ^ M / (M.factorial : ℝ) := by
    rw [hR_prod, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rcases M with _ | _ | m
    · simp
    · simp
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ m + 2) h),
        show m + 2 - 2 = m from rfl, hQ_pow_n, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℝ) * (m + 1 : ℝ)) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hfac, show ((m + 2) * (m + 2 - 1) : ℕ) = (m + 2) * (m + 1) from rfl]
      push_cast; field_simp [hn_pos.ne', (Nat.factorial_pos m).ne']
      rw [show a ^ 2 * a ^ m = a ^ (m + 2) by rw [pow_add]; ring]
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  rw [hLHS] at hdiff_nn hdiff_le; rw [hRHS] at hdiff_le
  exact ⟨(div_nonneg_iff.mp hdiff_nn).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le_of_gt hfac_pos)),
    (div_le_div_iff_of_pos_right hfac_pos).mp hdiff_le⟩

private lemma isExpTypeA1_stdSuperosc (a : ℝ) (p₁ p₂ n : ℕ) :
    IsExpTypeA1 (stdSuperosc a p₁ p₂ n) := by
  rw [stdSuperosc_def]
  have hsum (s : Finset ℕ) : IsExpTypeA1 (fun z ↦ ∑ j ∈ s, stdSuperoscCoeff a n j *
      Complex.exp (Complex.I * (((stdSuperoscFreq n j ^ p₁ : ℝ) : ℂ) * z 0 +
        ((stdSuperoscFreq n j ^ p₂ : ℝ) : ℂ) * z 1))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa [show (fun _ : EuclideanSpace ℂ (Fin 2) ↦ (0 : ℂ)) = 0 from rfl] using
        isExpTypeA1_zero
    | @insert j s hj ih =>
      have hterm : IsExpTypeA1 (stdSuperoscCoeff a n j •
          fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec (stdKVec p₁ p₂ n j)) z)) :=
        isExpTypeA1_smul _ (isExpTypeA1_exp_cBilin _)
      convert isExpTypeA1_add hterm ih using 1
      ext z; rw [Finset.sum_insert hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cBilin_def, ofRealVec_apply, ofRealVec_apply]; rfl
  exact hsum (Finset.range (n + 1))

private lemma nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k _ =>
    rcases k with _ | k; · norm_num
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; rw [pow_succ']; omega

/-- Convergence in $\mathcal{A}_1(\mathbb{C}^2)$ of the standard superoscillating sequence to the
high-frequency plane wave $e^{i (a^{p_1} z_1 + a^{p_2} z_2)}$ (`main.tex:124-127`). -/
theorem a1Tendsto_stdSuperosc {a : ℝ} (ha : 1 < a) (p₁ p₂ : ℕ) :
    A1Tendsto (stdSuperosc a p₁ p₂)
      (fun z ↦ Complex.exp (Complex.I *
        cBilin (ofRealVec ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a ^ p₁, a ^ p₂])) z)) := by
  let aVec : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a ^ p₁, a ^ p₂]
  let F₀ : EuclideanSpace ℂ (Fin 2) → ℂ :=
    fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec aVec) z)
  change A1Tendsto (stdSuperosc a p₁ p₂) F₀
  rw [a1Tendsto_iff_exists_seq_bound]
  let P : ℕ := max p₁ p₂; let B : ℝ := 4 * a ^ p₁ + 4 * a ^ p₂
  have ha_pos : 0 < a := zero_lt_one.trans ha
  let A : ℕ → ℝ := fun n ↦ (P : ℝ) ^ 2 / (2 * (n : ℝ))
  have hAtend : Tendsto A atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := (P : ℝ) ^ 2 / 2)).mul tendsto_inv_atTop_nhds_zero_nat
    rw [mul_zero] at hmul; exact hmul.congr fun n ↦ by simp [A, div_eq_mul_inv]; ring
  refine ⟨fun n ↦ isExpTypeA1_stdSuperosc a p₁ p₂ n, isExpTypeA1_exp_cBilin _, B, by positivity,
    A, fun n ↦ by positivity, hAtend, eventually_atTop.mpr ⟨1, fun n hn z ↦ ?_⟩⟩
  let u : ℂ := Complex.I * z 0; let v : ℂ := Complex.I * z 1
  let W : ℕ × ℕ → ℂ := fun p ↦ u ^ p.1 / (p.1.factorial : ℂ) * (v ^ p.2 / (p.2.factorial : ℂ))
  let T : ℝ → ℝ → ℕ × ℕ → ℂ := fun c₁ c₂ p ↦ ((c₁ ^ p.1 * c₂ ^ p.2 : ℝ) : ℂ) * W p
  have hT_norm (c₁ c₂ : ℝ) : Summable (fun p : ℕ × ℕ ↦ ‖T c₁ c₂ p‖) := by
    refine ((NormedSpace.norm_expSeries_div_summable ((c₁ : ℂ) * u)).mul_of_nonneg
      (NormedSpace.norm_expSeries_div_summable ((c₂ : ℂ) * v))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
    simp only [T, W, norm_mul, norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, abs_pow, mul_pow]; ring
  have hT_eq (c₁ c₂ : ℝ) :
      Complex.exp (Complex.I * ((c₁ : ℂ) * z 0 + (c₂ : ℂ) * z 1)) = ∑' p : ℕ × ℕ, T c₁ c₂ p := by
    rw [show Complex.I * ((c₁ : ℂ) * z 0 + (c₂ : ℂ) * z 1) = (c₁ : ℂ) * u + (c₂ : ℂ) * v by
      dsimp [u, v]; ring, Complex.exp_add, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div,
      tsum_mul_tsum_of_summable_norm (NormedSpace.norm_expSeries_div_summable ((c₁ : ℂ) * u))
        (NormedSpace.norm_expSeries_div_summable ((c₂ : ℂ) * v))]
    exact tsum_congr fun p ↦ by simp only [T, W]; push_cast; rw [mul_pow, mul_pow]; ring
  let G : ℕ → ℕ × ℕ → ℂ := fun j p ↦
    stdSuperoscCoeff a n j * T (stdSuperoscFreq n j ^ p₁) (stdSuperoscFreq n j ^ p₂) p
  have hG_sum : ∀ j ∈ Finset.range (n + 1), Summable (G j) := fun j _ ↦
    ((hT_norm _ _).of_norm).mul_left _
  have hsum_term (p : ℕ × ℕ) : ∑ j ∈ Finset.range (n + 1), G j p =
      ((cMoment a n (p₁ * p.1 + p₂ * p.2) : ℝ) : ℂ) * W p := by
    dsimp [G, T]; rw [cMoment]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stdSuperoscCoeff_apply, stdSuperoscFreq_apply, pow_add, pow_mul, pow_mul]; push_cast; ring
  have hF_series : stdSuperosc a p₁ p₂ n z = ∑' p : ℕ × ℕ,
      ((cMoment a n (p₁ * p.1 + p₂ * p.2) : ℝ) : ℂ) * W p := by
    have hterm (j : ℕ) : stdSuperoscCoeff a n j * Complex.exp (Complex.I *
        (((stdSuperoscFreq n j ^ p₁ : ℝ) : ℂ) * z 0 +
          ((stdSuperoscFreq n j ^ p₂ : ℝ) : ℂ) * z 1)) = ∑' p : ℕ × ℕ, G j p := by
      dsimp only [G]; rw [hT_eq, ((hT_norm _ _).of_norm).tsum_mul_left]
    rw [stdSuperosc_apply, Finset.sum_congr rfl fun j _ ↦ hterm j,
      ← Summable.tsum_finsetSum hG_sum]
    exact tsum_congr hsum_term
  have hF₀_series : F₀ z = ∑' p : ℕ × ℕ, ((a ^ (p₁ * p.1 + p₂ * p.2) : ℝ) : ℂ) * W p := by
    have ha0 : aVec 0 = a ^ p₁ := rfl; have ha1 : aVec 1 = a ^ p₂ := rfl
    dsimp only [F₀]; rw [cBilin_def, ofRealVec_apply, ofRealVec_apply, ha0, ha1, hT_eq]
    exact tsum_congr fun p ↦ by dsimp [T]; rw [pow_add, pow_mul, pow_mul]
  let diffC : ℕ × ℕ → ℂ := fun p ↦
    ((cMoment a n (p₁ * p.1 + p₂ * p.2) - a ^ (p₁ * p.1 + p₂ * p.2) : ℝ) : ℂ) * W p
  have hdiff : stdSuperosc a p₁ p₂ n z - F₀ z = ∑' p : ℕ × ℕ, diffC p := by
    rw [hF_series, hF₀_series, ← ((summable_sum hG_sum).congr hsum_term).tsum_sub
      ((hT_norm (a ^ p₁) (a ^ p₂)).of_norm.congr fun p ↦ by
        dsimp [T]; rw [pow_add, pow_mul, pow_mul])]
    exact tsum_congr fun p ↦ by dsimp [diffC]; push_cast; ring
  have hre_exp (r : ℝ) (hr : 0 ≤ r) : Summable (fun m : ℕ ↦ r ^ m / (m.factorial : ℝ)) ∧
      ∑' m : ℕ, r ^ m / (m.factorial : ℝ) = Real.exp r :=
    ⟨(NormedSpace.norm_expSeries_div_summable r).congr fun m ↦
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hr m) (Nat.cast_nonneg _)),
      by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]⟩
  have h1 := hre_exp (4 * a ^ p₁ * ‖z‖) (by positivity)
  have h2 := hre_exp (4 * a ^ p₂ * ‖z‖) (by positivity)
  let maj : ℕ × ℕ → ℝ := fun p ↦ A n * (((4 * a ^ p₁ * ‖z‖) ^ p.1 / (p.1.factorial : ℝ)) *
    ((4 * a ^ p₂ * ‖z‖) ^ p.2 / (p.2.factorial : ℝ)))
  have h12 := h1.1.mul_of_nonneg h2.1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hmaj_sum : Summable maj := h12.mul_left (A n)
  have hterm_le (p : ℕ × ℕ) : ‖diffC p‖ ≤ maj p := by
    let M : ℕ := p₁ * p.1 + p₂ * p.2
    have hcm := cMoment_bound ha hn M
    have hM_sq : ((M * (M - 1) : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 * (4 : ℝ) ^ p.1 * (4 : ℝ) ^ p.2 := by
      have hM2 : M ≤ P * 2 ^ (p.1 + p.2) :=
        ((Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.mul_le_mul_right _ (le_max_right _ _))).trans_eq (by ring)).trans
          (Nat.mul_le_mul_left P (nat_le_two_pow _))
      have h3 : ((M * (M - 1) : ℕ) : ℝ) ≤ ((P * 2 ^ (p.1 + p.2)) : ℝ) ^ 2 := by
        exact_mod_cast (Nat.mul_le_mul_left M (Nat.sub_le M 1)).trans
          (by simpa [sq] using Nat.mul_le_mul hM2 hM2)
      calc ((M * (M - 1) : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 * ((2 : ℝ) ^ (p.1 + p.2)) ^ 2 := by
            simpa [mul_pow] using h3
        _ = (P : ℝ) ^ 2 * (4 : ℝ) ^ p.1 * (4 : ℝ) ^ p.2 := by
            rw [← pow_mul, mul_comm (p.1 + p.2) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
              pow_add]; ring
    have hW_le : ‖W p‖ ≤ (‖z‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖z‖ ^ p.2 / (p.2.factorial : ℝ)) := by
      simp only [W, norm_mul, norm_div, Complex.norm_pow, Complex.norm_natCast]
      exact mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [u] using PiLp.norm_apply_le z 0) _) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [v] using PiLp.norm_apply_le z 1) _) (Nat.cast_nonneg _))
        (by positivity) (by positivity)
    have hcm_bound : a ^ M - cMoment a n M ≤
        A n * ((4 : ℝ) ^ p.1 * (4 : ℝ) ^ p.2) * ((a ^ p₁) ^ p.1 * (a ^ p₂) ^ p.2) := by
      calc a ^ M - cMoment a n M ≤ ((M * (M - 1) : ℕ) : ℝ) / (2 * (n : ℝ)) * a ^ M := hcm.2
        _ ≤ ((P : ℝ) ^ 2 * (4 : ℝ) ^ p.1 * (4 : ℝ) ^ p.2) / (2 * (n : ℝ)) * a ^ M := by gcongr
        _ = A n * ((4 : ℝ) ^ p.1 * (4 : ℝ) ^ p.2) * ((a ^ p₁) ^ p.1 * (a ^ p₂) ^ p.2) := by
            dsimp [A, M]; rw [pow_add, pow_mul, pow_mul]; ring
    dsimp only [diffC]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hcm.1]
    calc (a ^ M - cMoment a n M) * ‖W p‖
        ≤ (A n * ((4 : ℝ) ^ p.1 * (4 : ℝ) ^ p.2) * ((a ^ p₁) ^ p.1 * (a ^ p₂) ^ p.2)) *
            ((‖z‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖z‖ ^ p.2 / (p.2.factorial : ℝ))) :=
          mul_le_mul hcm_bound hW_le (norm_nonneg _) (by positivity)
      _ = maj p := by dsimp [maj]; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
  have hdiff_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖diffC p‖) :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hmaj_eval : ∑' p : ℕ × ℕ, maj p = A n * Real.exp (B * ‖z‖) := by
    dsimp only [maj]
    rw [h12.tsum_mul_left (A n), ← tsum_mul_tsum_of_summable_norm
        (NormedSpace.norm_expSeries_div_summable (4 * a ^ p₁ * ‖z‖))
        (NormedSpace.norm_expSeries_div_summable (4 * a ^ p₂ * ‖z‖)),
      h1.2, h2.2, ← Real.exp_add]
    congr 2; dsimp [B]; ring
  rw [hdiff]
  exact (norm_tsum_le_tsum_norm hdiff_norm_sum).trans
    ((hdiff_norm_sum.tsum_le_tsum hterm_le hmaj_sum).trans_eq hmaj_eval)

/-- The standard example `stdSuperosc a p₁ p₂` is superoscillating whenever `1 < a` and
`p₁ ≠ 0 ∨ p₂ ≠ 0` (`main.tex:113-127`). -/
theorem isSuperoscillating_stdSuperosc {a : ℝ} (ha : 1 < a) {p₁ p₂ : ℕ}
    (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) : IsSuperoscillating (stdSuperosc a p₁ p₂) := by
  let aVec : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a ^ p₁, a ^ p₂]
  let μ : ℕ → ComplexMeasure (EuclideanSpace ℝ (Fin 2)) := fun n ↦
    ∑ j ∈ Finset.range (n + 1), stdSuperoscCoeff a n j • VectorMeasure.dirac (stdKVec p₁ p₂ n j) 1
  rw [isSuperoscillating_def]
  refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two, μ, aVec, ?_,
    fun n z ↦ stdSuperosc_eq_vectorMeasure_integral a p₁ p₂ n z, a1Tendsto_stdSuperosc ha p₁ p₂⟩
  rw [← Real.sqrt_sq (norm_nonneg aVec), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  apply Real.sqrt_lt_sqrt (by norm_num)
  have h0 : aVec 0 = a ^ p₁ := rfl; have h1 : aVec 1 = a ^ p₂ := rfl
  simp only [h0, h1, Real.norm_of_nonneg (pow_nonneg (zero_lt_one.trans ha).le _)]
  have ha1 : 1 ≤ a ^ p₁ := one_le_pow₀ ha.le; have ha2 : 1 ≤ a ^ p₂ := one_le_pow₀ ha.le
  rcases hp with hp1 | hp2 <;>
    [have := one_lt_pow₀ ha hp1; have := one_lt_pow₀ ha hp2] <;> nlinarith

/-- Pointwise convergence of the standard superoscillating sequence on $\mathbb{R}^2$
(`main.tex:125-127`). -/
theorem tendsto_stdSuperosc_ofRealVec {a : ℝ} (ha : 1 < a) (p₁ p₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n ↦ stdSuperosc a p₁ p₂ n (ofRealVec x)) atTop
      (𝓝 (Complex.exp (Complex.I *
        ((a ^ p₁ : ℂ) * (x 0 : ℂ) + (a ^ p₂ : ℂ) * (x 1 : ℂ))))) := by
  let aVec : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a ^ p₁, a ^ p₂]
  have h0 : aVec 0 = a ^ p₁ := rfl; have h1 : aVec 1 = a ^ p₂ := rfl
  have ht := (a1Tendsto_stdSuperosc ha p₁ p₂).tendsto_at (ofRealVec x)
  rwa [show cBilin (ofRealVec aVec) (ofRealVec x) =
      (a ^ p₁ : ℂ) * (x 0 : ℂ) + (a ^ p₂ : ℂ) * (x 1 : ℂ) by
    rw [cBilin_def, ofRealVec_apply, ofRealVec_apply, ofRealVec_apply, ofRealVec_apply, h0, h1]
    push_cast; rfl] at ht

end Papers.arxiv_2305_19715
