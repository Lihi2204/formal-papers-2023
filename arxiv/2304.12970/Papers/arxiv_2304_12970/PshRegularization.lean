module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "On plurisubharmonic Gaussian
   correlation of Barthe and Cordero-Erausquin", arXiv:2304.12970,
   https://arxiv.org/abs/2304.12970v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12970.Growth
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Smooth Radial Mollification and Regularization Bridge for Plurisubharmonic Functions

This module builds the smooth radial Euclidean bump regularization `pshMollify` for globally
plurisubharmonic functions bounded below (`pshCutoff u M`) and proves the smooth approximation
reduction `correlation_of_smooth_psh` to smooth potentials with sub-Gaussian derivatives of all
orders, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_12970.radialRawEuc`, `Papers.arxiv_2304_12970.pshKernelEuc`,
  `Papers.arxiv_2304_12970.pshKernel`: smooth compactly supported radial probability kernels on
  `Fin n → ℂ`.
* `Papers.arxiv_2304_12970.pshMollify`: smooth radial bump convolution on `Fin n → ℂ`.
* `Papers.arxiv_2304_12970.contDiff_pshMollify`: `C^∞` regularity of `pshMollify ε w`.
* `Papers.arxiv_2304_12970.pshMollify_circular`: circular-symmetry preservation.
* `Papers.arxiv_2304_12970.isPlurisubharmonicOn_pshMollify`: plurisubharmonicity preservation.
* `Papers.arxiv_2304_12970.le_pshMollify` and
  `Papers.arxiv_2304_12970.tendsto_pshMollify_nhdsGT_zero`: submean majorant property and
  pointwise convergence `pshMollify ε w z → w z` as `ε → 0⁺`.
* `Papers.arxiv_2304_12970.hasSubgaussianBound_iteratedFDeriv_pshMollify`: sub-Gaussian bounds
  for all iterated real Fréchet derivatives `iteratedFDeriv ℝ k (pshMollify ε w)`.
* `Papers.arxiv_2304_12970.correlation_of_smooth_psh`: reduction of the complex Gaussian
  correlation inequality for general `EReal`-valued plurisubharmonic functions with controlled
  growth to smooth real-valued plurisubharmonic functions with sub-Gaussian derivatives of all
  orders.

## Source correspondence

* `Hua-ComplexGaussCorr.ltx`:
  - `\label{thm:BCE}` (smooth regularization bridge): `pshMollify`, `contDiff_pshMollify`,
    `pshMollify_circular`, `isPlurisubharmonicOn_pshMollify`, `tendsto_pshMollify_nhdsGT_zero`,
    `hasSubgaussianBound_iteratedFDeriv_pshMollify`, `correlation_of_smooth_psh`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff Convolution ComplexOrder Matrix

namespace Papers.arxiv_2304_12970

/-! ### Smooth radial bump mollification `pshMollify` on `Fin n → ℂ` -/

/-- Unnormalized smooth radial bump profile `x ↦ smoothTransition (2 - ε⁻¹ * ‖x‖)` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def radialRawEuc (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  Real.smoothTransition (2 - ε⁻¹ * ‖x‖)

private lemma contDiff_radialRawEuc (n : ℕ) {ε : ℝ} (_hε : 0 < ε) :
    ContDiff ℝ ∞ (radialRawEuc n ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hA : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ 2 - ε⁻¹ * ‖y‖) 0 := by
      fun_prop
    have hB : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)), 1 ≤ 2 - ε⁻¹ * ‖y‖ :=
      hA.eventually <| le_mem_nhds <| by simp
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq <|
      hB.mono fun y hy ↦ (Real.smoothTransition.one_of_one_le hy).symm ▸ rfl
  · exact Real.smoothTransition.contDiffAt.comp x
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)))

private lemma radialRawEuc_nonneg (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    0 ≤ radialRawEuc n ε x :=
  Real.smoothTransition.nonneg _

private lemma support_radialRawEuc (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Function.support (radialRawEuc n ε) = ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (2 * ε) := by
  ext x
  rw [Function.mem_support, radialRawEuc, Ne, Real.smoothTransition.zero_iff_nonpos, not_le,
    mem_ball_zero_iff, sub_pos, inv_mul_lt_iff₀' hε, mul_comm]

private lemma hasCompactSupport_radialRawEuc (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialRawEuc n ε) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (2 * ε)) fun x hx ↦ ?_
  rw [← Function.notMem_support, support_radialRawEuc n hε]
  exact fun hball ↦ hx (ball_subset_closedBall hball)

private lemma integral_radialRawEuc_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ x : EuclideanSpace ℝ (Fin n ⊕ Fin n), radialRawEuc n ε x := by
  have hint : Integrable (radialRawEuc n ε) volume :=
    (contDiff_radialRawEuc n hε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialRawEuc n hε)
  rw [integral_pos_iff_support_of_nonneg (radialRawEuc_nonneg n ε) hint,
    support_radialRawEuc n hε]
  exact measure_ball_pos volume 0 (by positivity)

/-- Normalized smooth radial bump probability kernel on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def pshKernelEuc (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  radialRawEuc n (ε / 2) x /
    ∫ y : EuclideanSpace ℝ (Fin n ⊕ Fin n), radialRawEuc n (ε / 2) y

private lemma contDiff_pshKernelEuc (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (pshKernelEuc n ε) :=
  (contDiff_radialRawEuc n (half_pos hε)).div_const _

private lemma pshKernelEuc_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    0 ≤ pshKernelEuc n ε x :=
  div_nonneg (radialRawEuc_nonneg n (ε / 2) x) (integral_radialRawEuc_pos n (half_pos hε)).le

private lemma support_pshKernelEuc (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Function.support (pshKernelEuc n ε) = ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) ε := by
  unfold pshKernelEuc
  rw [Function.support_div, support_radialRawEuc n (half_pos hε),
    Function.support_const (integral_radialRawEuc_pos n (half_pos hε)).ne', inter_univ]
  ring_nf

private lemma hasCompactSupport_pshKernelEuc (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (pshKernelEuc n ε) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) ε) fun x hx ↦ ?_
  rw [← Function.notMem_support, support_pshKernelEuc n hε]
  exact fun hball ↦ hx (ball_subset_closedBall hball)

private lemma integral_pshKernelEuc (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin n ⊕ Fin n), pshKernelEuc n ε x = 1 := by
  unfold pshKernelEuc
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  exact mul_inv_cancel₀ (integral_radialRawEuc_pos n (half_pos hε)).ne'

private lemma pshKernelEuc_eq_of_norm_eq (n : ℕ) (ε : ℝ)
    {x y : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hxy : ‖x‖ = ‖y‖) :
    pshKernelEuc n ε x = pshKernelEuc n ε y := by
  simp only [pshKernelEuc, radialRawEuc, hxy]

/-- Smooth radial probability kernel on `Fin n → ℂ` at scale `ε`, obtained by pulling back
`pshKernelEuc n ε` along `TauCeti.complexToRealEuclidean (Fin n)`. -/
def pshKernel (n : ℕ) (ε : ℝ) (y : Fin n → ℂ) : ℝ :=
  pshKernelEuc n ε (TauCeti.complexToRealEuclidean (Fin n) y)

private lemma contDiff_pshKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (pshKernel n ε) :=
  (contDiff_pshKernelEuc n hε).comp (TauCeti.complexToRealEuclidean (Fin n)).contDiff

private lemma pshKernel_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y : Fin n → ℂ) :
    0 ≤ pshKernel n ε y :=
  pshKernelEuc_nonneg n hε _

private lemma hasCompactSupport_pshKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (pshKernel n ε) :=
  (hasCompactSupport_pshKernelEuc n hε).comp_homeomorph
    (TauCeti.complexToRealEuclidean (Fin n)).toHomeomorph

private lemma support_pshKernel_subset_eucBall (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {y : Fin n → ℂ} (hy : y ∈ Function.support (pshKernel n ε)) :
    ‖TauCeti.complexToRealEuclidean (Fin n) y‖ < ε := by
  have hy' : TauCeti.complexToRealEuclidean (Fin n) y ∈ Function.support (pshKernelEuc n ε) := by
    rw [Function.mem_support] at hy ⊢
    exact hy
  rw [support_pshKernelEuc n hε, mem_ball_zero_iff] at hy'
  exact hy'

private lemma tsupport_pshKernel_norm_le (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {y : Fin n → ℂ} (hy : y ∈ tsupport (pshKernel n ε)) :
    ‖TauCeti.complexToRealEuclidean (Fin n) y‖ ≤ ε := by
  have hclosed : IsClosed {w : Fin n → ℂ | ‖TauCeti.complexToRealEuclidean (Fin n) w‖ ≤ ε} :=
    isClosed_le (by fun_prop) continuous_const
  exact closure_minimal
    (fun w hw ↦ (support_pshKernel_subset_eucBall n hε hw).le) hclosed hy

private lemma integral_pshKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : Fin n → ℂ, pshKernel n ε y = 1 := by
  let e := TauCeti.complexToRealEuclidean (Fin n)
  have hmp : MeasurePreserving e volume volume := TauCeti.volume_preserving_complexToRealEuclidean
  rw [show pshKernel n ε = fun y ↦ pshKernelEuc n ε (e y) from rfl,
    hmp.integral_comp e.toHomeomorph.isClosedEmbedding.measurableEmbedding]
  exact integral_pshKernelEuc n hε

private lemma integrable_pshKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (pshKernel n ε) volume :=
  (contDiff_pshKernel n hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_pshKernel n hε)

private lemma norm_complexToRealEuclidean_sq {n : ℕ} (z : Fin n → ℂ) :
    ‖TauCeti.complexToRealEuclidean (Fin n) z‖ ^ 2 = ∑ j : Fin n, ‖z j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]

private lemma norm_complexToRealEuclidean_unit_smul {n : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (y : Fin n → ℂ) :
    ‖TauCeti.complexToRealEuclidean (Fin n) (ζ • y)‖ =
      ‖TauCeti.complexToRealEuclidean (Fin n) y‖ := by
  have hsq : ‖TauCeti.complexToRealEuclidean (Fin n) (ζ • y)‖ ^ 2 =
      ‖TauCeti.complexToRealEuclidean (Fin n) y‖ ^ 2 := by
    rw [norm_complexToRealEuclidean_sq, norm_complexToRealEuclidean_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Pi.smul_apply, hζ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma pshKernel_unit_smul (n : ℕ) (ε : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : Fin n → ℂ) :
    pshKernel n ε (ζ • y) = pshKernel n ε y :=
  pshKernelEuc_eq_of_norm_eq n ε (norm_complexToRealEuclidean_unit_smul hζ y)

private def unitSmulEquiv (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ) :=
  have hζ_ne : ζ ≠ 0 := by intro h0; simp [h0] at hζ
  { toFun := fun y ↦ ζ • y
    map_add' := fun a b ↦ smul_add ζ a b
    map_smul' := fun r a ↦ smul_comm ζ r a
    invFun := fun y ↦ ζ⁻¹ • y
    left_inv := fun y ↦ by simp [smul_smul, inv_mul_cancel₀ hζ_ne]
    right_inv := fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hζ_ne] }

private lemma measurableEmbedding_unit_smul (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    MeasurableEmbedding (fun y : Fin n → ℂ ↦ ζ • y) :=
  (unitSmulEquiv n hζ).toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.measurableEmbedding

private lemma measurePreserving_unit_smul {n : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    MeasurePreserving (fun y : Fin n → ℂ ↦ ζ • y) volume volume := by
  let e := TauCeti.complexToRealEuclidean (Fin n)
  have hmp : MeasurePreserving e volume volume := TauCeti.volume_preserving_complexToRealEuclidean
  let U : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    { toLinearEquiv := e.toLinearEquiv.symm.trans ((unitSmulEquiv n hζ).trans e.toLinearEquiv)
      norm_map' := fun x ↦ by
        change ‖e (ζ • e.symm x)‖ = ‖x‖
        rw [norm_complexToRealEuclidean_unit_smul hζ, e.apply_symm_apply] }
  have hU_mp : MeasurePreserving U volume volume := U.measurePreserving
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (show MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume from hmp).symm
  have hcomp : (fun y : Fin n → ℂ ↦ ζ • y) = e.symm ∘ U ∘ e := by
    funext y
    change ζ • y = e.symm (e (ζ • e.symm (e y)))
    simp
  rw [hcomp]
  exact hmp_symm.comp (hU_mp.comp hmp)

/-- Smooth radial mollification `pshMollify ε w z = ∫ y, pshKernel n ε y * w (z - y)` of a
real-valued function `w : (Fin n → ℂ) → ℝ` on `Fin n → ℂ`. -/
def pshMollify {n : ℕ} (ε : ℝ) (w : (Fin n → ℂ) → ℝ) : (Fin n → ℂ) → ℝ :=
  fun z ↦ ∫ y : Fin n → ℂ, pshKernel n ε y * w (z - y)

/-- Explicit unfolding of `pshMollify`. -/
theorem pshMollify_def {n : ℕ} (ε : ℝ) (w : (Fin n → ℂ) → ℝ) :
    pshMollify ε w = fun z ↦ ∫ y : Fin n → ℂ, pshKernel n ε y * w (z - y) :=
  rfl

/-- Integral evaluation of `pshMollify`. -/
@[simp, grind =]
theorem pshMollify_apply {n : ℕ} (ε : ℝ) (w : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) :
    pshMollify ε w z = ∫ y : Fin n → ℂ, pshKernel n ε y * w (z - y) :=
  rfl

private lemma pshMollify_eq_convolution {n : ℕ} (ε : ℝ) (w : (Fin n → ℂ) → ℝ) :
    pshMollify ε w = pshKernel n ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w :=
  rfl

private lemma upperSemicontinuous_of_psh_coe {n : ℕ} {w : (Fin n → ℂ) → ℝ}
    (hw_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Set.univ) :
    UpperSemicontinuous w := by
  intro z r hr
  have hrE : (w z : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.2 hr
  filter_upwards [(upperSemicontinuousOn_univ_iff.1 hw_psh.upperSemicontinuousOn) z (r : EReal) hrE]
    with x hx using EReal.coe_lt_coe_iff.1 hx

private lemma exists_bound_on_compact_of_usc_bddBelow {n : ℕ} {w : (Fin n → ℂ) → ℝ}
    (hw_usc : UpperSemicontinuous w) {M : ℝ} (hM : ∀ z, -M ≤ w z)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |w x| ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨x₀, _, hmax⟩ := (hw_usc.upperSemicontinuousOn K).exists_isMaxOn hne hK
    refine ⟨max M |w x₀|, le_trans (abs_nonneg _) (le_max_right _ _), fun x hx ↦ ?_⟩
    rw [abs_le]
    refine ⟨?_, (isMaxOn_iff.1 hmax x hx).trans ((le_abs_self _).trans (le_max_right M |w x₀|))⟩
    have : -max M |w x₀| ≤ -M := neg_le_neg (le_max_left M |w x₀|)
    linarith [hM x]

/-- Every upper semicontinuous function `w : (Fin n → ℂ) → ℝ` bounded below by a constant `-M` is
locally integrable with respect to Lebesgue measure on `Fin n → ℂ`. -/
theorem locallyIntegrable_of_psh_bddBelow {n : ℕ} {w : (Fin n → ℂ) → ℝ}
    (hw_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Set.univ)
    {M : ℝ} (hM : ∀ z, -M ≤ w z) :
    LocallyIntegrable w volume := by
  have hw_usc := upperSemicontinuous_of_psh_coe hw_psh
  have hw_meas : AEStronglyMeasurable w volume := hw_usc.measurable.aestronglyMeasurable
  intro z₀
  obtain ⟨B, _, hB⟩ :=
    exists_bound_on_compact_of_usc_bddBelow hw_usc hM (isCompact_closedBall z₀ 1)
  refine ⟨closedBall z₀ 1, closedBall_mem_nhds z₀ zero_lt_one, ?_⟩
  exact (integrableOn_const (C := B) (hs := (isCompact_closedBall z₀ 1).measure_lt_top.ne)).mono'
    hw_meas.restrict (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz ↦ by
      simpa [Real.norm_eq_abs] using hB z hz)

/-- **Smoothness of `pshMollify`.** For `0 < ε` and any locally integrable `w : (Fin n → ℂ) → ℝ`,
`pshMollify ε w` is `C^∞` on `Fin n → ℂ`. -/
theorem contDiff_pshMollify {n : ℕ} {ε : ℝ} (hε : 0 < ε) {w : (Fin n → ℂ) → ℝ}
    (hw : LocallyIntegrable w volume) :
    ContDiff ℝ ∞ (pshMollify ε w) := by
  rw [pshMollify_eq_convolution]
  exact (hasCompactSupport_pshKernel n hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_pshKernel n hε) hw

/-- **Circular symmetry preservation.** If `w : (Fin n → ℂ) → ℝ` is circular-symmetric, then so is
`pshMollify ε w`. -/
theorem pshMollify_circular {n : ℕ} (ε : ℝ) {w : (Fin n → ℂ) → ℝ}
    (hcirc : ∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ z : Fin n → ℂ,
      w (Complex.exp (θ * Complex.I) • z) = w z) :
    ∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ z : Fin n → ℂ,
      pshMollify ε w (Complex.exp (θ * Complex.I) • z) = pshMollify ε w z := by
  intro θ hθ z
  let ζ : ℂ := Complex.exp (θ * Complex.I)
  have hζ : ‖ζ‖ = 1 := by simp [ζ, mul_comm]
  have hmp := measurePreserving_unit_smul (n := n) hζ
  rw [pshMollify_apply, pshMollify_apply,
    ← hmp.integral_comp (measurableEmbedding_unit_smul n hζ)
      (fun y ↦ pshKernel n ε y * w (ζ • z - y))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hsub : ζ • z - ζ • y = ζ • (z - y) := (smul_sub ζ z y).symm
  rw [pshKernel_unit_smul n ε hζ y, hsub, hcirc θ hθ (z - y)]

private lemma volume_Ioc_two_pi_ne_top :
    (volume : Measure ℝ) (Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private lemma circle_integral_ge_of_psh_bddBelow {n : ℕ} {w : (Fin n → ℂ) → ℝ}
    (hw_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Set.univ)
    {M : ℝ} (hM : ∀ z, -M ≤ w z) (z v : Fin n → ℂ) :
    w z ≤ (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), w (z + circleMap 0 1 θ • v) := by
  have hw_usc := upperSemicontinuous_of_psh_coe hw_psh
  let γ : ℝ → Fin n → ℂ := fun θ ↦ z + circleMap 0 1 θ • v
  have hγ_cont : Continuous γ := by fun_prop
  have hK : IsCompact (γ '' Icc 0 (2 * Real.pi)) := isCompact_Icc.image hγ_cont
  obtain ⟨B₀, _, hB₀⟩ := exists_bound_on_compact_of_usc_bddBelow hw_usc hM hK
  let B : ℝ := max (w z) B₀
  have hB_z : w z ≤ B := le_max_left _ _
  have hB_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), w (γ θ) ≤ B := fun θ hθ ↦
    ((le_abs_self _).trans (hB₀ (γ θ) (mem_image_of_mem γ (Ioc_subset_Icc_self hθ)))).trans
      (le_max_right _ _)
  have hdef := hw_psh.deficit_lintegral_le (mem_univ z) (subset_univ _)
    (M := B) fun θ hθ ↦ EReal.coe_le_coe_iff.2 (hB_θ θ hθ)
  have hw_meas : Measurable fun θ : ℝ ↦ w (γ θ) := hw_usc.measurable.comp hγ_cont.measurable
  have hw_int : IntegrableOn (fun θ : ℝ ↦ w (γ θ)) (Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    refine (integrableOn_const (C := max B₀ M) (hs := volume_Ioc_two_pi_ne_top)).mono'
      hw_meas.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_)
    have hmem := mem_image_of_mem γ (Ioc_subset_Icc_self hθ)
    simpa [Real.norm_eq_abs] using (hB₀ (γ θ) hmem).trans (le_max_left B₀ M)
  have hsub_int : IntegrableOn (fun θ : ℝ ↦ B - w (γ θ)) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (integrableOn_const (C := B) (hs := volume_Ioc_two_pi_ne_top)).sub hw_int
  have hsub_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
      fun θ : ℝ ↦ B - w (γ θ) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ sub_nonneg.2 (hB_θ θ hθ)
  have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((B : EReal) - (w (γ θ) : EReal)).toENNReal) =
      ENNReal.ofReal (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (B - w (γ θ))) := by
    simp_rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact (ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn).symm
  rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
    ← EReal.coe_sub, EReal.real_coe_toENNReal] at hdef
  have hineq := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hB_z)).1 hdef
  rw [integral_sub (integrableOn_const (C := B) (hs := volume_Ioc_two_pi_ne_top)) hw_int,
    setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal Real.two_pi_pos.le,
    smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at hineq
  linarith

/-- **Plurisubharmonicity preservation.** If `w : (Fin n → ℂ) → ℝ` is globally plurisubharmonic
and bounded below, then for every `0 < ε`, `pshMollify ε w` is globally plurisubharmonic. -/
theorem isPlurisubharmonicOn_pshMollify {n : ℕ} {ε : ℝ} (hε : 0 < ε) {w : (Fin n → ℂ) → ℝ}
    (hw_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Set.univ)
    {M : ℝ} (hM : ∀ z, -M ≤ w z) :
    Complex.IsPlurisubharmonicOn (fun z ↦ (pshMollify ε w z : EReal)) Set.univ := by
  have hw_loc := locallyIntegrable_of_psh_bddBelow hw_psh hM
  have hcont : Continuous (pshMollify ε w) := (contDiff_pshMollify hε hw_loc).continuous
  refine (Complex.isPlurisubharmonicOn_coe_iff hcont.continuousOn).2 fun z _ v _ ↦ ?_
  have hw_usc := upperSemicontinuous_of_psh_coe hw_psh
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let μy : Measure (Fin n → ℂ) := volume
  let F : ℝ → (Fin n → ℂ) → ℝ := fun θ y ↦ pshKernel n ε y * w (z + circleMap 0 1 θ • v - y)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μθ.prod μy) := by
    have hm1 : Measurable fun p : ℝ × (Fin n → ℂ) ↦ pshKernel n ε p.2 :=
      (contDiff_pshKernel n hε).continuous.measurable.comp measurable_snd
    have hm2 : Measurable fun p : ℝ × (Fin n → ℂ) ↦ w (z + circleMap 0 1 p.1 • v - p.2) :=
      hw_usc.measurable.comp (by fun_prop)
    exact (hm1.mul hm2).aestronglyMeasurable
  let Ksupp : Set (Fin n → ℂ) := tsupport (pshKernel n ε)
  have hKsupp : IsCompact Ksupp := hasCompactSupport_pshKernel n hε
  let Kimg : Set (Fin n → ℂ) :=
    (fun p : ℝ × (Fin n → ℂ) ↦ z + circleMap 0 1 p.1 • v - p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Ksupp)
  have hKimg : IsCompact Kimg := (isCompact_Icc.prod hKsupp).image (by fun_prop)
  obtain ⟨B, _, hB⟩ := exists_bound_on_compact_of_usc_bddBelow hw_usc hM hKimg
  have hF_int : Integrable (Function.uncurry F) (μθ.prod μy) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μθ :=
      integrableOn_const (C := 1) (hs := volume_Ioc_two_pi_ne_top)
    have hdom : Integrable (fun p : ℝ × (Fin n → ℂ) ↦ (1 : ℝ) * (B * pshKernel n ε p.2))
        (μθ.prod μy) :=
      h1.mul_prod ((integrable_pshKernel n hε).const_mul B)
    refine hdom.mono' hF_meas ?_
    have haeθ : ∀ᵐ p : ℝ × (Fin n → ℂ) ∂(μθ.prod μy), p.1 ∈ Ioc (0 : ℝ) (2 * Real.pi) :=
      (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := μθ) (ν := μy)).ae
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [haeθ] with p hpθ
    change ‖pshKernel n ε p.2 * w (z + circleMap 0 1 p.1 • v - p.2)‖ ≤
      1 * (B * pshKernel n ε p.2)
    rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pshKernel_nonneg n hε p.2)]
    by_cases hp2 : p.2 ∈ Ksupp
    · have himg : z + circleMap 0 1 p.1 • v - p.2 ∈ Kimg :=
        ⟨p, ⟨Ioc_subset_Icc_self hpθ, hp2⟩, rfl⟩
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _ himg) (pshKernel_nonneg n hε p.2)
    · have h0 : pshKernel n ε p.2 = 0 := image_eq_zero_of_notMem_tsupport hp2
      simp [h0]
  have hswap := integral_integral_swap hF_int
  have havg_eq : Real.circleAverage (fun ζ ↦ pshMollify ε w (z + ζ • v)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ, (∫ y, F θ y ∂μy) ∂μθ := by
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
    rfl
  rw [havg_eq, hswap, ← integral_const_mul, pshMollify_apply]
  have hm_int : Integrable (fun y ↦ pshKernel n ε y * w (z - y)) μy :=
    (hasCompactSupport_pshKernel n hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_pshKernel n hε).continuous hw_loc z
  have hF_snd : Integrable (fun y ↦ (2 * Real.pi)⁻¹ * ∫ θ, F θ y ∂μθ) μy :=
    (hF_int.integral_prod_right).const_mul (2 * Real.pi)⁻¹
  refine integral_mono hm_int hF_snd fun y ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (pshKernel n ε y), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pshKernel_nonneg n hε y)
  have hshift : ∀ θ : ℝ, z + circleMap 0 1 θ • v - y = (z - y) + circleMap 0 1 θ • v :=
    fun θ ↦ add_sub_right_comm z (circleMap 0 1 θ • v) y
  simp_rw [hshift]
  exact circle_integral_ge_of_psh_bddBelow hw_psh hM (z - y) v

/-- **Submean majorant property of radial mollification.** For any globally plurisubharmonic
function `w : (Fin n → ℂ) → ℝ` bounded below by `-M` and any `0 < ε`, `w z ≤ pshMollify ε w z` for
every `z : Fin n → ℂ`. -/
theorem le_pshMollify {n : ℕ} {ε : ℝ} (hε : 0 < ε) {w : (Fin n → ℂ) → ℝ}
    (hw_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Set.univ)
    {M : ℝ} (hM : ∀ z, -M ≤ w z) (z : Fin n → ℂ) :
    w z ≤ pshMollify ε w z := by
  have hw_loc := locallyIntegrable_of_psh_bddBelow hw_psh hM
  have hw_usc := upperSemicontinuous_of_psh_coe hw_psh
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let μy : Measure (Fin n → ℂ) := volume
  let G : (Fin n → ℂ) → ℝ → ℝ := fun y θ ↦ pshKernel n ε y * w (z + circleMap 0 1 θ • (-y))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μy.prod μθ) := by
    have hm1 : Measurable fun p : (Fin n → ℂ) × ℝ ↦ pshKernel n ε p.1 :=
      (contDiff_pshKernel n hε).continuous.measurable.comp measurable_fst
    have hm2 : Measurable fun p : (Fin n → ℂ) × ℝ ↦ w (z + circleMap 0 1 p.2 • (-p.1)) :=
      hw_usc.measurable.comp (by fun_prop)
    exact (hm1.mul hm2).aestronglyMeasurable
  let Ksupp : Set (Fin n → ℂ) := tsupport (pshKernel n ε)
  have hKsupp : IsCompact Ksupp := hasCompactSupport_pshKernel n hε
  let Kimg : Set (Fin n → ℂ) :=
    (fun p : (Fin n → ℂ) × ℝ ↦ z + circleMap 0 1 p.2 • (-p.1)) ''
      (Ksupp ×ˢ Icc 0 (2 * Real.pi))
  have hKimg : IsCompact Kimg := (hKsupp.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨B, _, hB⟩ := exists_bound_on_compact_of_usc_bddBelow hw_usc hM hKimg
  have hG_int : Integrable (Function.uncurry G) (μy.prod μθ) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μθ :=
      integrableOn_const (C := 1) (hs := volume_Ioc_two_pi_ne_top)
    have hdom : Integrable (fun p : (Fin n → ℂ) × ℝ ↦ (B * pshKernel n ε p.1) * (1 : ℝ))
        (μy.prod μθ) :=
      ((integrable_pshKernel n hε).const_mul B).mul_prod h1
    refine hdom.mono' hG_meas ?_
    have haeθ : ∀ᵐ p : (Fin n → ℂ) × ℝ ∂(μy.prod μθ), p.2 ∈ Ioc (0 : ℝ) (2 * Real.pi) :=
      (MeasureTheory.Measure.quasiMeasurePreserving_snd (μ := μy) (ν := μθ)).ae
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [haeθ] with p hpθ
    change ‖pshKernel n ε p.1 * w (z + circleMap 0 1 p.2 • (-p.1))‖ ≤
      (B * pshKernel n ε p.1) * 1
    rw [mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pshKernel_nonneg n hε p.1)]
    by_cases hp1 : p.1 ∈ Ksupp
    · have himg : z + circleMap 0 1 p.2 • (-p.1) ∈ Kimg :=
        ⟨p, ⟨hp1, Ioc_subset_Icc_self hpθ⟩, rfl⟩
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _ himg) (pshKernel_nonneg n hε p.1)
    · have h0 : pshKernel n ε p.1 = 0 := image_eq_zero_of_notMem_tsupport hp1
      simp [h0]
  have hrot_eq : ∀ θ : ℝ, ∫ y, G y θ ∂μy = pshMollify ε w z := fun θ ↦ by
    let ζ : ℂ := circleMap 0 1 θ
    have hζ : ‖ζ‖ = 1 := by simp [ζ, circleMap, mul_comm]
    have hmp := measurePreserving_unit_smul (n := n) hζ
    rw [pshMollify_apply, ← hmp.integral_comp (measurableEmbedding_unit_smul n hζ)
      (fun y ↦ pshKernel n ε y * w (z - y))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [G, Function.comp_apply]
    rw [pshKernel_unit_smul n ε hζ y, smul_neg, ← sub_eq_add_neg]
  calc
    w z = ∫ y, pshKernel n ε y * w z ∂μy := by
      rw [integral_mul_const, integral_pshKernel n hε, one_mul]
    _ ≤ ∫ y, (2 * Real.pi)⁻¹ * ∫ θ, G y θ ∂μθ ∂μy := by
      refine integral_mono ((integrable_pshKernel n hε).mul_const (w z))
        (hG_int.integral_prod_left.const_mul _) fun y ↦ ?_
      dsimp only [G]
      rw [integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (circle_integral_ge_of_psh_bddBelow hw_psh hM z (-y)) (pshKernel_nonneg n hε y)
    _ = (2 * Real.pi)⁻¹ * ∫ θ, ∫ y, G y θ ∂μy ∂μθ := by
      rw [integral_const_mul, integral_integral_swap hG_int]
    _ = pshMollify ε w z := by
      simp_rw [hrot_eq]
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Local upper bound transfer for `pshMollify ε w`. -/
theorem pshMollify_le_of_forall_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) {w : (Fin n → ℂ) → ℝ}
    (hw_loc : LocallyIntegrable w volume) {z : Fin n → ℂ} {B : ℝ}
    (hB : ∀ y : Fin n → ℂ, ‖TauCeti.complexToRealEuclidean (Fin n) y‖ ≤ ε → w (z - y) ≤ B) :
    pshMollify ε w z ≤ B := by
  have hm_int : Integrable (fun y ↦ pshKernel n ε y * w (z - y)) volume :=
    (hasCompactSupport_pshKernel n hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_pshKernel n hε).continuous hw_loc z
  calc
    pshMollify ε w z = ∫ y, pshKernel n ε y * w (z - y) := rfl
    _ ≤ ∫ y, pshKernel n ε y * B := by
      refine integral_mono hm_int ((integrable_pshKernel n hε).mul_const B) fun y ↦ ?_
      by_cases hy : y ∈ tsupport (pshKernel n ε)
      · exact mul_le_mul_of_nonneg_left (hB y (tsupport_pshKernel_norm_le n hε hy))
          (pshKernel_nonneg n hε y)
      · have h0 : pshKernel n ε y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [h0]
    _ = B := by rw [integral_mul_const, integral_pshKernel n hε, one_mul]

/-- **Pointwise convergence of radial mollification `pshMollify ε w z → w z` as `ε → 0⁺`** for
every globally plurisubharmonic function `w : (Fin n → ℂ) → ℝ` bounded below by `-M`. -/
theorem tendsto_pshMollify_nhdsGT_zero {n : ℕ} {w : (Fin n → ℂ) → ℝ}
    (hw_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Set.univ)
    {M : ℝ} (hM : ∀ z, -M ≤ w z) (z : Fin n → ℂ) :
    Tendsto (fun ε : ℝ ↦ pshMollify ε w z) (𝓝[>] 0) (𝓝 (w z)) := by
  have hw_loc := locallyIntegrable_of_psh_bddBelow hw_psh hM
  have hw_usc := upperSemicontinuous_of_psh_coe hw_psh
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hlt : w z < w z + δ / 2 := by linarith
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (hw_usc z (w z + δ / 2) hlt)
  let e := TauCeti.complexToRealEuclidean (Fin n)
  have he_lip : ∃ L : ℝ, 0 < L ∧ ∀ y : Fin n → ℂ, ‖y‖ ≤ L * ‖e y‖ := by
    refine ⟨max ‖e.symm.toContinuousLinearMap‖ 1, by positivity, fun y ↦ ?_⟩
    calc
      ‖y‖ = ‖e.symm (e y)‖ := by simp
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e y‖ := e.symm.toContinuousLinearMap.le_opNorm (e y)
      _ ≤ max ‖e.symm.toContinuousLinearMap‖ 1 * ‖e y‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  obtain ⟨L, hL_pos, hL⟩ := he_lip
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < r / (2 * L) :=
    eventually_nhdsWithin_iff.2
      ((gt_mem_nhds (div_pos hr_pos (by positivity))).mono fun ε hε1 hε0 ↦ ⟨hε0, hε1⟩)
  refine hev.mono fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_
  have hlow : w z ≤ pshMollify ε w z := le_pshMollify hε_pos hw_psh hM z
  have hhigh : pshMollify ε w z ≤ w z + δ / 2 := by
    refine pshMollify_le_of_forall_le hε_pos hw_loc fun y hy ↦ ?_
    have hynorm : dist (z - y) z < r := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      calc
        ‖y‖ ≤ L * ‖e y‖ := hL y
        _ ≤ L * ε := mul_le_mul_of_nonneg_left hy hL_pos.le
        _ < L * (r / (2 * L)) := mul_lt_mul_of_pos_left hε_lt hL_pos
        _ = r / 2 := by field_simp [hL_pos.ne']
        _ < r := half_lt_self hr_pos
    exact (hr_ball (mem_ball.2 hynorm)).le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlow)]
  linarith

/-! ### Sub-Gaussian derivative bounds for `pshMollify ε w` -/

private lemma sum_norm_sub_sq_le {n : ℕ} {ε : ℝ} (_hε : 0 ≤ ε) (z y : Fin n → ℂ)
    (hy : ‖TauCeti.complexToRealEuclidean (Fin n) y‖ ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ j : Fin n, ‖z j - y j‖ ^ 2 ≤
      (1 + δ) * (∑ j : Fin n, ‖z j‖ ^ 2) + (1 + δ⁻¹) * ε ^ 2 := by
  have hy_sq : ∑ j : Fin n, ‖y j‖ ^ 2 ≤ ε ^ 2 := by
    rw [← norm_complexToRealEuclidean_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hterm : ∀ j : Fin n,
      ‖z j - y j‖ ^ 2 ≤ (1 + δ) * ‖z j‖ ^ 2 + (1 + δ⁻¹) * ‖y j‖ ^ 2 := fun j ↦ by
    have htri : ‖z j - y j‖ ≤ ‖z j‖ + ‖y j‖ := norm_sub_le (z j) (y j)
    have hsq1 : ‖z j - y j‖ ^ 2 ≤ (‖z j‖ + ‖y j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hyoung : 2 * ‖z j‖ * ‖y j‖ ≤ δ * ‖z j‖ ^ 2 + δ⁻¹ * ‖y j‖ ^ 2 := by
      have hpos : 0 ≤ (Real.sqrt δ * ‖z j‖ - (Real.sqrt δ)⁻¹ * ‖y j‖) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.2 hδ).ne'
      have hsqd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have hsqdi : ((Real.sqrt δ)⁻¹) ^ 2 = δ⁻¹ := by rw [inv_pow, hsqd]
      nlinarith
    nlinarith
  calc
    ∑ j : Fin n, ‖z j - y j‖ ^ 2
      ≤ ∑ j : Fin n, ((1 + δ) * ‖z j‖ ^ 2 + (1 + δ⁻¹) * ‖y j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (1 + δ) * (∑ j : Fin n, ‖z j‖ ^ 2) + (1 + δ⁻¹) * (∑ j : Fin n, ‖y j‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 + δ) * (∑ j : Fin n, ‖z j‖ ^ 2) + (1 + δ⁻¹) * ε ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hy_sq (by positivity))

private lemma hasSubgaussianBound_convolution_compact {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : F →L[ℝ] ℝ →L[ℝ] F} {g : (Fin n → ℂ) → F} {w : (Fin n → ℂ) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hg_cont : Continuous g)
    (hg_supp : ∀ y, ‖TauCeti.complexToRealEuclidean (Fin n) y‖ > ε → g y = 0)
    (hw_loc : LocallyIntegrable w volume) (hw_bound : HasSubgaussianBound w) :
    HasSubgaussianBound (g ⋆[L, volume] w) := by
  obtain ⟨Cw, cw, hCw, hcw0, hcw, hbw⟩ := hw_bound
  let K : Set (Fin n → ℂ) :=
    (TauCeti.complexToRealEuclidean (Fin n)) ⁻¹'
      closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) ε
  have hK : IsCompact K :=
    (TauCeti.complexToRealEuclidean (Fin n)).toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall 0 ε)
  have hg_cs : HasCompactSupport g := by
    refine HasCompactSupport.intro hK fun y hy ↦ ?_
    apply hg_supp y
    simpa [K, mem_closedBall_zero_iff] using hy
  have hg_int : Integrable (fun y ↦ ‖g y‖) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_cs).norm
  rcases eq_or_lt_of_le hcw0 with rfl | hcw_pos
  · refine ⟨‖L‖ * (∫ y, ‖g y‖) * Cw, 0, by positivity, le_rfl, by norm_num, fun z ↦ ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one]
    have hconv_int : Integrable (fun y ↦ L (g y) (w (z - y))) volume :=
      hg_cs.convolutionExists_left L hg_cont hw_loc z
    calc
      ‖(g ⋆[L, volume] w) z‖ = ‖∫ y, L (g y) (w (z - y))‖ := rfl
      _ ≤ ∫ y, ‖L (g y) (w (z - y))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖L‖ * ‖g y‖ * Cw := by
          refine integral_mono hconv_int.norm ((hg_int.const_mul ‖L‖).mul_const Cw) fun y ↦ ?_
          have h1 : ‖L (g y) (w (z - y))‖ ≤ ‖L‖ * ‖g y‖ * ‖w (z - y)‖ :=
            L.le_opNorm₂ (g y) (w (z - y))
          have h2 : ‖w (z - y)‖ ≤ Cw := by simpa using hbw (z - y)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ‖L‖ * (∫ y, ‖g y‖) * Cw := by
          rw [integral_mul_const, integral_const_mul]
  · let δ : ℝ := (1 / 2 - cw) / (2 * cw)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    let c' : ℝ := (1 + δ) * cw
    have hc'0 : 0 ≤ c' := by positivity
    have hc'_lt : c' < 1 / 2 := by
      have : c' = cw + (1 / 2 - cw) / 2 := by
        dsimp [c', δ]
        field_simp [hcw_pos.ne']
      linarith
    let C' : ℝ := ‖L‖ * (∫ y, ‖g y‖) * Cw * Real.exp (cw * (1 + δ⁻¹) * ε ^ 2)
    refine ⟨C', c', by positivity, hc'0, hc'_lt, fun z ↦ ?_⟩
    have hconv_int : Integrable (fun y ↦ L (g y) (w (z - y))) volume :=
      hg_cs.convolutionExists_left L hg_cont hw_loc z
    let Z : ℝ := Real.exp (cw * (1 + δ⁻¹) * ε ^ 2) * Real.exp (c' * ∑ j : Fin n, ‖z j‖ ^ 2)
    have hZ_nn : 0 ≤ Z := by positivity
    calc
      ‖(g ⋆[L, volume] w) z‖ = ‖∫ y, L (g y) (w (z - y))‖ := rfl
      _ ≤ ∫ y, ‖L (g y) (w (z - y))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (‖L‖ * ‖g y‖ * Cw) * Z := by
          refine integral_mono hconv_int.norm
            (((hg_int.const_mul ‖L‖).mul_const Cw).mul_const Z) fun y ↦ ?_
          by_cases hy : ‖TauCeti.complexToRealEuclidean (Fin n) y‖ ≤ ε
          · have h1 : ‖L (g y) (w (z - y))‖ ≤ ‖L‖ * ‖g y‖ * ‖w (z - y)‖ :=
              L.le_opNorm₂ (g y) (w (z - y))
            have hsum := sum_norm_sub_sq_le hε.le z y hy hδ
            have hexp : Real.exp (cw * ∑ j : Fin n, ‖z j - y j‖ ^ 2) ≤ Z := by
              dsimp only [Z, c']
              rw [← Real.exp_add]
              refine Real.exp_le_exp.2 ?_
              have hmul := mul_le_mul_of_nonneg_left hsum hcw0
              linarith
            have h2 : ‖w (z - y)‖ ≤ Cw * Z :=
              (hbw (z - y)).trans (mul_le_mul_of_nonneg_left hexp hCw)
            calc
              ‖L (g y) (w (z - y))‖ ≤ (‖L‖ * ‖g y‖) * (Cw * Z) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              _ = (‖L‖ * ‖g y‖ * Cw) * Z := by ring
          · have hgy : g y = 0 := hg_supp y (not_le.1 hy)
            simp [hgy]
      _ = C' * Real.exp (c' * ∑ j : Fin n, ‖z j‖ ^ 2) := by
          rw [integral_mul_const, integral_mul_const, integral_const_mul]
          dsimp [C', Z]
          ring

private lemma iteratedFDeriv_convolution_subgaussian_aux (n k : ℕ)
    {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : F →L[ℝ] ℝ →L[ℝ] F) {g : (Fin n → ℂ) → F} {w : (Fin n → ℂ) → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hg : ContDiff ℝ ∞ g)
    (hg_supp : ∀ y, ‖TauCeti.complexToRealEuclidean (Fin n) y‖ > ε → g y = 0)
    (hw_loc : LocallyIntegrable w volume) (hw_bound : HasSubgaussianBound w) :
    HasSubgaussianBound (fun z ↦ iteratedFDeriv ℝ k (g ⋆[L, volume] w) z) := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C, c, hC, hc0, hc, hb⟩ :=
      hasSubgaussianBound_convolution_compact (L := L) hε hg.continuous hg_supp hw_loc hw_bound
    refine ⟨C, c, hC, hc0, hc, fun z ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hb z
  | succ k ih =>
    let K : Set (Fin n → ℂ) :=
      (TauCeti.complexToRealEuclidean (Fin n)) ⁻¹'
        closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) ε
    have hK : IsCompact K :=
      (TauCeti.complexToRealEuclidean (Fin n)).toHomeomorph.isClosedEmbedding.isCompact_preimage
        (isCompact_closedBall 0 ε)
    have hg_cs : HasCompactSupport g := by
      refine HasCompactSupport.intro hK fun y hy ↦ ?_
      apply hg_supp y
      simpa [K, mem_closedBall_zero_iff] using hy
    have hfderiv_eq : fderiv ℝ (g ⋆[L, volume] w) =
        fderiv ℝ g ⋆[L.precompL (Fin n → ℂ), volume] w := by
      ext z v
      exact congrFun (congrArg DFunLike.coe
        (hg_cs.hasFDerivAt_convolution_left L (hg.of_le (by simp)) hw_loc z).fderiv) v
    have hg'_smooth : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hg'_supp : ∀ y, ‖TauCeti.complexToRealEuclidean (Fin n) y‖ > ε → fderiv ℝ g y = 0 := by
      intro y hy
      refine (hasFDerivAt_zero_of_eventually_const (0 : F) ?_).fderiv
      have hopen : IsOpen {x : Fin n → ℂ | ‖TauCeti.complexToRealEuclidean (Fin n) x‖ > ε} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hy] with x hx
      exact hg_supp x hx
    obtain ⟨C, c, hC, hc0, hc, hb⟩ := ih (L.precompL (Fin n → ℂ)) hg'_smooth hg'_supp
    refine ⟨C, c, hC, hc0, hc, fun z ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfderiv_eq]
    exact hb z

/-- **Sub-Gaussian bounds for all iterated Fréchet derivatives of `pshMollify ε w`.** Whenever
`0 < ε` and `w : (Fin n → ℂ) → ℝ` is locally integrable and satisfies `HasSubgaussianBound`,
every `k`-th iterated real Fréchet derivative `iteratedFDeriv ℝ k (pshMollify ε w)` satisfies
`HasSubgaussianBound`. -/
theorem hasSubgaussianBound_iteratedFDeriv_pshMollify {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : (Fin n → ℂ) → ℝ} (hw_loc : LocallyIntegrable w volume)
    (hw_bound : HasSubgaussianBound w) (k : ℕ) :
    HasSubgaussianBound (fun z ↦ iteratedFDeriv ℝ k (pshMollify ε w) z) := by
  rw [pshMollify_eq_convolution]
  refine iteratedFDeriv_convolution_subgaussian_aux n k (ContinuousLinearMap.lsmul ℝ ℝ)
    hε (contDiff_pshKernel n hε) (fun y hy ↦ ?_) hw_loc hw_bound
  by_contra hne
  exact hy.not_ge (tsupport_pshKernel_norm_le n hε (subset_tsupport _ hne))

/-! ### Smooth approximation reduction for complex Gaussian correlation -/

private lemma pshMollify_dom_bound {n : ℕ} {u : (Fin n → ℂ) → EReal}
    (hu_psh : Complex.IsPlurisubharmonicOn u Set.univ)
    {C c : ℝ} (hC : 0 ≤ C) (hc0 : 0 ≤ c) (hc : c < 1 / 2)
    (hub : ∀ z : Fin n → ℂ, u z ≤ ((C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2) : ℝ) : EReal))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C₁ c₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ c₁ ∧ c₁ < 1 / 2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∀ z : Fin n → ℂ, u z ≠ ⊥ →
          |pshMollify ε (pshCutoff u M) z| ≤
            |(u z).toReal| + C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
  have hw_loc := locallyIntegrable_of_psh_bddBelow (isPlurisubharmonicOn_pshCutoff hu_psh M)
    fun z ↦ neg_le_pshCutoff M (hu_psh.lt_top (mem_univ z))
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · refine ⟨C, 0, hC, le_rfl, by norm_num, fun {ε} hε0 _ z hbot ↦ ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one]
    have hup : pshMollify ε (pshCutoff u M) z ≤ C := by
      refine pshMollify_le_of_forall_le hε0 hw_loc fun y _ ↦ ?_
      refine pshCutoff_le_of_le ?_ (by linarith)
      simpa using hub (z - y)
    have hlow : pshCutoff u M z ≤ pshMollify ε (pshCutoff u M) z :=
      le_pshMollify hε0 (isPlurisubharmonicOn_pshCutoff hu_psh M)
        (fun x ↦ neg_le_pshCutoff M (hu_psh.lt_top (mem_univ x))) z
    have hcut_abs : |pshCutoff u M z| ≤ |(u z).toReal| :=
      abs_pshCutoff_le_abs_toReal hM hbot (hu_psh.lt_top (mem_univ z))
    rw [abs_le] at hcut_abs ⊢
    exact ⟨by linarith [hcut_abs.1], by linarith [abs_nonneg (u z).toReal]⟩
  · let δ : ℝ := (1 / 2 - c) / (2 * c)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    let c₁ : ℝ := (1 + δ) * c
    have hc₁0 : 0 ≤ c₁ := by positivity
    have hc₁_lt : c₁ < 1 / 2 := by
      have : c₁ = c + (1 / 2 - c) / 2 := by
        dsimp [c₁, δ]
        field_simp [hc_pos.ne']
      linarith
    let C₁ : ℝ := C * Real.exp (c * (1 + δ⁻¹))
    have hC₁ : 0 ≤ C₁ := by positivity
    refine ⟨C₁, c₁, hC₁, hc₁0, hc₁_lt, fun {ε} hε0 hε1 z hbot ↦ ?_⟩
    have hup : pshMollify ε (pshCutoff u M) z ≤ C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
      refine pshMollify_le_of_forall_le hε0 hw_loc fun y hy ↦ ?_
      have hy1 : ‖TauCeti.complexToRealEuclidean (Fin n) y‖ ≤ 1 := hy.trans hε1
      have hsum := sum_norm_sub_sq_le zero_le_one z y hy1 hδ
      have hexp : C * Real.exp (c * ∑ j : Fin n, ‖z j - y j‖ ^ 2) ≤
          C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by
        dsimp only [C₁, c₁]
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
        have hmul := mul_le_mul_of_nonneg_left hsum hc0
        linarith
      refine pshCutoff_le_of_le ((hub (z - y)).trans (EReal.coe_le_coe_iff.2 hexp)) ?_
      have : 0 ≤ C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by positivity
      linarith
    have hlow : pshCutoff u M z ≤ pshMollify ε (pshCutoff u M) z :=
      le_pshMollify hε0 (isPlurisubharmonicOn_pshCutoff hu_psh M)
        (fun x ↦ neg_le_pshCutoff M (hu_psh.lt_top (mem_univ x))) z
    have hcut_abs : |pshCutoff u M z| ≤ |(u z).toReal| :=
      abs_pshCutoff_le_abs_toReal hM hbot (hu_psh.lt_top (mem_univ z))
    rw [abs_le] at hcut_abs ⊢
    refine ⟨?_, ?_⟩
    · have : 0 ≤ C₁ * Real.exp (c₁ * ∑ j : Fin n, ‖z j‖ ^ 2) := by positivity
      linarith [hcut_abs.1]
    · linarith [abs_nonneg (u z).toReal]

/-- **Smooth Regularization Bridge for Plurisubharmonic Gaussian Correlation.**
Suppose the complex Gaussian correlation inequality
`(∫ z, f z ∂γ) * (∫ z, g z ∂γ) ≤ ∫ z, f z * g z ∂γ`
holds for all smooth real-valued plurisubharmonic functions `f, g : (Fin n → ℂ) → ℝ` whose
iterated real Fréchet derivatives of all orders satisfy `HasSubgaussianBound`, with `f` circular
symmetric. Then the correlation inequality holds for all extended-real plurisubharmonic functions
`u, v : (Fin n → ℂ) → EReal` satisfying `HasControlledGrowth`, with `u` circular symmetric. -/
theorem correlation_of_smooth_psh {n : ℕ}
    (hsmooth : ∀ (f g : (Fin n → ℂ) → ℝ),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Complex.IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Set.univ →
      Complex.IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) Set.univ →
      (∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ z : Fin n → ℂ,
        f (Complex.exp (θ * Complex.I) • z) = f z) →
      (∀ k : ℕ, HasSubgaussianBound (fun z ↦ iteratedFDeriv ℝ k f z)) →
      (∀ k : ℕ, HasSubgaussianBound (fun z ↦ iteratedFDeriv ℝ k g z)) →
      (∫ z, f z
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (∫ z, g z
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) ≤
        ∫ z, f z * g z
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ))
    {u v : (Fin n → ℂ) → EReal}
    (hu_psh : Complex.IsPlurisubharmonicOn u Set.univ)
    (hv_psh : Complex.IsPlurisubharmonicOn v Set.univ)
    (hu_circ : ∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ z : Fin n → ℂ,
      u (Complex.exp (θ * Complex.I) • z) = u z)
    (hu_growth : HasControlledGrowth u) (hv_growth : HasControlledGrowth v) :
    (∫ z, (u z).toReal
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (∫ z, (v z).toReal
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)) ≤
      ∫ z, (u z).toReal * (v z).toReal
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let γ := TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)
  have hu_bot := hu_growth.ae_ne_bot hu_psh
  have hv_bot := hv_growth.ae_ne_bot hv_psh
  have hu_lp2 := hu_growth.memLp_two_toReal hu_psh
  have hv_lp2 := hv_growth.memLp_two_toReal hv_psh
  -- Step 1: Pass from smooth `pshMollify ((m + 1 : ℝ)⁻¹)` to `pshCutoff u k` and `pshCutoff v k`
  have hcutoff : ∀ k : ℕ,
      (∫ z, pshCutoff u (k : ℝ) z ∂γ) * (∫ z, pshCutoff v (k : ℝ) z ∂γ) ≤
        ∫ z, pshCutoff u (k : ℝ) z * pshCutoff v (k : ℝ) z ∂γ := fun k ↦ by
    let uk := pshCutoff u (k : ℝ)
    let vk := pshCutoff v (k : ℝ)
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have huk_psh := isPlurisubharmonicOn_pshCutoff hu_psh (k : ℝ)
    have hvk_psh := isPlurisubharmonicOn_pshCutoff hv_psh (k : ℝ)
    have huk_loc := locallyIntegrable_of_psh_bddBelow huk_psh
      fun z ↦ neg_le_pshCutoff (k : ℝ) (hu_psh.lt_top (mem_univ z))
    have hvk_loc := locallyIntegrable_of_psh_bddBelow hvk_psh
      fun z ↦ neg_le_pshCutoff (k : ℝ) (hv_psh.lt_top (mem_univ z))
    have huk_subg := hasSubgaussianBound_pshCutoff hu_psh hu_growth hk_nn
    have hvk_subg := hasSubgaussianBound_pshCutoff hv_psh hv_growth hk_nn
    let εseq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
    have hε_pos : ∀ m : ℕ, 0 < εseq m := fun m ↦ inv_pos.2 (by positivity)
    have hε_le_one : ∀ m : ℕ, εseq m ≤ 1 := fun m ↦
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hε_tendsto : Tendsto εseq atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hε_pos⟩
      have ht : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [εseq, one_div] using ht
    let fm : ℕ → (Fin n → ℂ) → ℝ := fun m ↦ pshMollify (εseq m) uk
    let gm : ℕ → (Fin n → ℂ) → ℝ := fun m ↦ pshMollify (εseq m) vk
    have hcorr_m : ∀ m : ℕ,
        (∫ z, fm m z ∂γ) * (∫ z, gm m z ∂γ) ≤ ∫ z, fm m z * gm m z ∂γ := fun m ↦
      hsmooth (fm m) (gm m)
        (contDiff_pshMollify (hε_pos m) huk_loc)
        (contDiff_pshMollify (hε_pos m) hvk_loc)
        (isPlurisubharmonicOn_pshMollify (hε_pos m) huk_psh
          fun z ↦ neg_le_pshCutoff (k : ℝ) (hu_psh.lt_top (mem_univ z)))
        (isPlurisubharmonicOn_pshMollify (hε_pos m) hvk_psh
          fun z ↦ neg_le_pshCutoff (k : ℝ) (hv_psh.lt_top (mem_univ z)))
        (pshMollify_circular (εseq m) (pshCutoff_circular (k : ℝ) hu_circ))
        (hasSubgaussianBound_iteratedFDeriv_pshMollify (hε_pos m) huk_loc huk_subg)
        (hasSubgaussianBound_iteratedFDeriv_pshMollify (hε_pos m) hvk_loc hvk_subg)
    obtain ⟨Cu, cu, hCu, hcu0, hcu, hub_u⟩ := hu_growth.1
    obtain ⟨Cv, cv, hCv, hcv0, hcv, hub_v⟩ := hv_growth.1
    obtain ⟨Cu₁, cu₁, hCu₁, hcu₁0, hcu₁, hdom_u⟩ :=
      pshMollify_dom_bound hu_psh hCu hcu0 hcu hub_u hk_nn
    obtain ⟨Cv₁, cv₁, hCv₁, hcv₁0, hcv₁, hdom_v⟩ :=
      pshMollify_dom_bound hv_psh hCv hcv0 hcv hub_v hk_nn
    let Du : (Fin n → ℂ) → ℝ :=
      fun z ↦ |(u z).toReal| + Cu₁ * Real.exp (cu₁ * ∑ j : Fin n, ‖z j‖ ^ 2)
    let Dv : (Fin n → ℂ) → ℝ :=
      fun z ↦ |(v z).toReal| + Cv₁ * Real.exp (cv₁ * ∑ j : Fin n, ‖z j‖ ^ 2)
    have hDu_lp2 : MemLp Du 2 γ := by
      have hexp_subg : HasSubgaussianBound
          (fun z : Fin n → ℂ ↦ Cu₁ * Real.exp (cu₁ * ∑ j : Fin n, ‖z j‖ ^ 2)) :=
        ⟨Cu₁, cu₁, hCu₁, hcu₁0, hcu₁, fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hCu₁ (Real.exp_nonneg _))]⟩
      exact hu_lp2.abs.add (hexp_subg.memLp_two (by fun_prop : Continuous _).aestronglyMeasurable)
    have hDv_lp2 : MemLp Dv 2 γ := by
      have hexp_subg : HasSubgaussianBound
          (fun z : Fin n → ℂ ↦ Cv₁ * Real.exp (cv₁ * ∑ j : Fin n, ‖z j‖ ^ 2)) :=
        ⟨Cv₁, cv₁, hCv₁, hcv₁0, hcv₁, fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hCv₁ (Real.exp_nonneg _))]⟩
      exact hv_lp2.abs.add (hexp_subg.memLp_two (by fun_prop : Continuous _).aestronglyMeasurable)
    have hDu_int : Integrable Du γ := hDu_lp2.integrable one_le_two
    have hDv_int : Integrable Dv γ := hDv_lp2.integrable one_le_two
    have hDuv_int : Integrable (fun z ↦ Du z * Dv z) γ := hDu_lp2.integrable_mul hDv_lp2
    have hfm_meas : ∀ m : ℕ, AEStronglyMeasurable (fm m) γ := fun m ↦
      (contDiff_pshMollify (hε_pos m) huk_loc).continuous.aestronglyMeasurable
    have hgm_meas : ∀ m : ℕ, AEStronglyMeasurable (gm m) γ := fun m ↦
      (contDiff_pshMollify (hε_pos m) hvk_loc).continuous.aestronglyMeasurable
    have hfm_bound : ∀ m : ℕ, ∀ᵐ z ∂γ, ‖fm m z‖ ≤ Du z := fun m ↦ by
      filter_upwards [hu_bot] with z hz
      rw [Real.norm_eq_abs]
      exact hdom_u (hε_pos m) (hε_le_one m) z hz
    have hgm_bound : ∀ m : ℕ, ∀ᵐ z ∂γ, ‖gm m z‖ ≤ Dv z := fun m ↦ by
      filter_upwards [hv_bot] with z hz
      rw [Real.norm_eq_abs]
      exact hdom_v (hε_pos m) (hε_le_one m) z hz
    have hfgm_bound : ∀ m : ℕ, ∀ᵐ z ∂γ, ‖fm m z * gm m z‖ ≤ Du z * Dv z := fun m ↦ by
      filter_upwards [hfm_bound m, hgm_bound m] with z hfz hgz
      rw [norm_mul]
      exact mul_le_mul hfz hgz (norm_nonneg _) ((norm_nonneg _).trans hfz)
    have hfm_lim : ∀ᵐ z ∂γ, Tendsto (fun m ↦ fm m z) atTop (𝓝 (uk z)) :=
      ae_of_all _ fun z ↦ (tendsto_pshMollify_nhdsGT_zero huk_psh
        (fun x ↦ neg_le_pshCutoff (k : ℝ) (hu_psh.lt_top (mem_univ x))) z).comp hε_tendsto
    have hgm_lim : ∀ᵐ z ∂γ, Tendsto (fun m ↦ gm m z) atTop (𝓝 (vk z)) :=
      ae_of_all _ fun z ↦ (tendsto_pshMollify_nhdsGT_zero hvk_psh
        (fun x ↦ neg_le_pshCutoff (k : ℝ) (hv_psh.lt_top (mem_univ x))) z).comp hε_tendsto
    have hfgm_lim : ∀ᵐ z ∂γ, Tendsto (fun m ↦ fm m z * gm m z) atTop (𝓝 (uk z * vk z)) := by
      filter_upwards [hfm_lim, hgm_lim] with z hfl hgl using hfl.mul hgl
    have hlim_f := tendsto_integral_of_dominated_convergence Du hfm_meas hDu_int hfm_bound hfm_lim
    have hlim_g := tendsto_integral_of_dominated_convergence Dv hgm_meas hDv_int hgm_bound hgm_lim
    have hlim_fg := tendsto_integral_of_dominated_convergence (fun z ↦ Du z * Dv z)
      (fun m ↦ (hfm_meas m).mul (hgm_meas m)) hDuv_int hfgm_bound hfgm_lim
    exact le_of_tendsto_of_tendsto (hlim_f.mul hlim_g) hlim_fg (Eventually.of_forall hcorr_m)
  -- Step 2: Pass from `pshCutoff u k` and `pshCutoff v k` to `(u z).toReal` and `(v z).toReal`
  let Eu : (Fin n → ℂ) → ℝ := fun z ↦ |(u z).toReal|
  let Ev : (Fin n → ℂ) → ℝ := fun z ↦ |(v z).toReal|
  have hEu_int : Integrable Eu γ := (hu_growth.integrable_toReal hu_psh).abs
  have hEv_int : Integrable Ev γ := (hv_growth.integrable_toReal hv_psh).abs
  have hEuv_int : Integrable (fun z ↦ Eu z * Ev z) γ := hu_lp2.abs.integrable_mul hv_lp2.abs
  have huk_meas : ∀ k : ℕ, AEStronglyMeasurable (pshCutoff u (k : ℝ)) γ := fun k ↦
    (upperSemicontinuous_of_psh_coe (isPlurisubharmonicOn_pshCutoff hu_psh (k : ℝ))).measurable
      |>.aestronglyMeasurable
  have hvk_meas : ∀ k : ℕ, AEStronglyMeasurable (pshCutoff v (k : ℝ)) γ := fun k ↦
    (upperSemicontinuous_of_psh_coe (isPlurisubharmonicOn_pshCutoff hv_psh (k : ℝ))).measurable
      |>.aestronglyMeasurable
  have huk_bound : ∀ k : ℕ, ∀ᵐ z ∂γ, ‖pshCutoff u (k : ℝ) z‖ ≤ Eu z := fun k ↦ by
    filter_upwards [hu_bot] with z hz
    rw [Real.norm_eq_abs]
    exact abs_pshCutoff_le_abs_toReal (Nat.cast_nonneg k) hz (hu_psh.lt_top (mem_univ z))
  have hvk_bound : ∀ k : ℕ, ∀ᵐ z ∂γ, ‖pshCutoff v (k : ℝ) z‖ ≤ Ev z := fun k ↦ by
    filter_upwards [hv_bot] with z hz
    rw [Real.norm_eq_abs]
    exact abs_pshCutoff_le_abs_toReal (Nat.cast_nonneg k) hz (hv_psh.lt_top (mem_univ z))
  have huvk_bound : ∀ k : ℕ, ∀ᵐ z ∂γ,
      ‖pshCutoff u (k : ℝ) z * pshCutoff v (k : ℝ) z‖ ≤ Eu z * Ev z := fun k ↦ by
    filter_upwards [huk_bound k, hvk_bound k] with z huz hvz
    rw [norm_mul]
    exact mul_le_mul huz hvz (norm_nonneg _) (abs_nonneg _)
  have huk_lim : ∀ᵐ z ∂γ, Tendsto (fun k : ℕ ↦ pshCutoff u (k : ℝ) z) atTop (𝓝 (u z).toReal) := by
    filter_upwards [hu_bot] with z hz
    exact tendsto_pshCutoff_atTop hz (hu_psh.lt_top (mem_univ z))
  have hvk_lim : ∀ᵐ z ∂γ, Tendsto (fun k : ℕ ↦ pshCutoff v (k : ℝ) z) atTop (𝓝 (v z).toReal) := by
    filter_upwards [hv_bot] with z hz
    exact tendsto_pshCutoff_atTop hz (hv_psh.lt_top (mem_univ z))
  have huvk_lim : ∀ᵐ z ∂γ,
      Tendsto (fun k : ℕ ↦ pshCutoff u (k : ℝ) z * pshCutoff v (k : ℝ) z) atTop
        (𝓝 ((u z).toReal * (v z).toReal)) := by
    filter_upwards [huk_lim, hvk_lim] with z hul hvl using hul.mul hvl
  have hlim_u := tendsto_integral_of_dominated_convergence Eu huk_meas hEu_int huk_bound huk_lim
  have hlim_v := tendsto_integral_of_dominated_convergence Ev hvk_meas hEv_int hvk_bound hvk_lim
  have hlim_uv := tendsto_integral_of_dominated_convergence (fun z ↦ Eu z * Ev z)
    (fun k ↦ (huk_meas k).mul (hvk_meas k)) hEuv_int huvk_bound huvk_lim
  exact le_of_tendsto_of_tendsto (hlim_u.mul hlim_v) hlim_uv (Eventually.of_forall hcutoff)

end Papers.arxiv_2304_12970

end
