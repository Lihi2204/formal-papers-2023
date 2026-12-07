module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v3), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Papers.arxiv_2306_08353.DifferentialEntropy
public import Papers.arxiv_2306_08353.MomentsStability

import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
import PaperLib.InformationTheory.Renyi.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# VDFAP Additive Channel Kernel and Mutual Information (`arXiv:2306.08353v3`, Section V)

This module formalizes the channel model, second-moment input constraint, output convolution
density, second-moment additivity, and mutual-information differential-entropy identities of
Section V (`section5.tex`) of Lee, Lo, Wu, and Hsieh (`arXiv:2306.08353v3`) under standard Lean
axioms:

- Additive VDFAP Markov kernel `vdfapChannelKernel` on `EuclideanSpace ℝ (Fin d)` and convolution
  representation `(vdfapChannelKernel d u lam) ∘ₘ μ = μ.conv (vdfapMeasure d u lam)`,
- `L²`-guarded input constraint set `vdfapInputConstraintSet`, mutual-information channel capacity
  `vdfapCapacity`, and smoothed output density `vdfapOutputPDF`,
- Output second-moment additivity `𝔼[‖X + N‖²] = 𝔼[‖X‖²] + λ d / |u|` for independent `L²` input
  `X` and VDFAP noise `N`, together with density second-moment bounds and `f_Y log f_Y`
  integrability,
- Exact finiteness and differential-entropy representations
  `(channelMutualInfo μ (vdfapChannelKernel d u lam)).toReal = h(Y) - h(N)` and
  `vdfapCapacity_eq_sSup_diffEntropy`.

## Main declarations

- `Papers.arxiv_2306_08353.vdfapChannelKernel`,
  `Papers.arxiv_2306_08353.isMarkovKernel_vdfapChannelKernel`,
  `Papers.arxiv_2306_08353.vdfapChannelKernel_comp_eq_conv`
- `Papers.arxiv_2306_08353.vdfapInputConstraintSet`,
  `Papers.arxiv_2306_08353.vdfapCapacity`,
  `Papers.arxiv_2306_08353.vdfapOutputPDF`
- `Papers.arxiv_2306_08353.isProbabilityDensity_vdfapOutputPDF`,
  `Papers.arxiv_2306_08353.integral_norm_sq_add_vdfapMeasure`,
  `Papers.arxiv_2306_08353.densitySecondMoment_vdfapOutputPDF`,
  `Papers.arxiv_2306_08353.densitySecondMoment_vdfapOutputPDF_le`
- `Papers.arxiv_2306_08353.integrable_mul_log_of_hasFiniteSecondMoment_of_le`,
  `Papers.arxiv_2306_08353.integrable_mul_log_vdfapOutputPDF`
- `Papers.arxiv_2306_08353.channelMutualInfo_vdfapChannelKernel_ne_top`,
  `Papers.arxiv_2306_08353.toReal_channelMutualInfo_vdfapChannelKernel`,
  `Papers.arxiv_2306_08353.toReal_mutualInfoRV_add_vdfapMeasure`,
  `Papers.arxiv_2306_08353.vdfapCapacity_eq_sSup_diffEntropy`

## Source correspondence

- `section5.tex`, lines 18–55 and 720–735 (VDFAP capacity definition and differential-entropy
  formulation): `vdfapChannelKernel`, `vdfapInputConstraintSet`, `vdfapCapacity`,
  `vdfapOutputPDF`, `channelMutualInfo_vdfapChannelKernel_ne_top`,
  `toReal_channelMutualInfo_vdfapChannelKernel`, `toReal_mutualInfoRV_add_vdfapMeasure`,
  `vdfapCapacity_eq_sSup_diffEntropy`.
- `section5.tex`, lines 855–880 (output second-moment constraint and relaxation):
  `integral_norm_sq_add_vdfapMeasure`, `hasFiniteSecondMoment_vdfapOutputPDF`,
  `densitySecondMoment_vdfapOutputPDF`, `densitySecondMoment_vdfapOutputPDF_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Filter InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section V Preliminaries: Additive Channel Kernel, Constraint Set, and Mutual Information -/

section ChannelAndMutualInfo

/-- Additive VDFAP channel kernel `x ↦ (vdfapMeasure d u lam).map (x + ·)` on
`EuclideanSpace ℝ (Fin d)`. -/
def vdfapChannelKernel (d : ℕ) (u lam : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  have _ : SFinite (vdfapMeasure d u lam) := by rw [vdfapMeasure_def]; infer_instance
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (vdfapMeasure d u lam)).map
    (fun p ↦ p.1 + p.2)

/-- Definitional unfolding of `vdfapChannelKernel`. -/
theorem vdfapChannelKernel_def (d : ℕ) (u lam : ℝ) :
    vdfapChannelKernel d u lam =
      (have _ : SFinite (vdfapMeasure d u lam) := by rw [vdfapMeasure_def]; infer_instance
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (vdfapMeasure d u lam)).map
        (fun p ↦ p.1 + p.2)) := by rfl

private instance instIsSFiniteKernel_vdfapChannelKernel (d : ℕ) (u lam : ℝ) :
    IsSFiniteKernel (vdfapChannelKernel d u lam) := by
  have _ : SFinite (vdfapMeasure d u lam) := by rw [vdfapMeasure_def]; infer_instance
  rw [vdfapChannelKernel_def]; infer_instance

@[simp, grind =]
theorem vdfapChannelKernel_apply (d : ℕ) (u lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vdfapChannelKernel d u lam x = (vdfapMeasure d u lam).map (fun n ↦ x + n) := by
  have _ : SFinite (vdfapMeasure d u lam) := by rw [vdfapMeasure_def]; infer_instance
  rw [vdfapChannelKernel_def, Kernel.map_apply _ measurable_add, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply]
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ (p.1 + p.2)) := hφ.comp measurable_add
  rw [lintegral_map hφ measurable_add, MeasureTheory.lintegral_prod _ h1.aemeasurable,
    lintegral_dirac' x (f := fun a ↦ ∫⁻ b, φ (a + b) ∂vdfapMeasure d u lam)
      h1.lintegral_prod_right', lintegral_map hφ (measurable_const_add x)]

/-- `vdfapChannelKernel d u lam` is a Markov kernel whenever `u ≠ 0` and `lam > 0`. -/
theorem isMarkovKernel_vdfapChannelKernel (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IsMarkovKernel (vdfapChannelKernel d u lam) := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  rw [vdfapChannelKernel_def]; exact Kernel.IsMarkovKernel.map _ measurable_add

/-- `vdfapChannelKernel d u lam x` has Lebesgue density `y ↦ vdfapPDF d u lam (y - x)` for
`u ≠ 0` and `lam > 0`. -/
theorem vdfapChannelKernel_apply_eq_withDensity (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) : vdfapChannelKernel d u lam x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (vdfapPDF d u lam (y - x))) := by
  have hf : Measurable (fun n ↦ ENNReal.ofReal (vdfapPDF d u lam n)) :=
    (continuous_vdfapPDF d hu hlam).measurable.ennreal_ofReal
  have hsh : Measurable (fun y ↦ ENNReal.ofReal (vdfapPDF d u lam (y - x))) :=
    hf.comp (measurable_id.sub_const x)
  rw [vdfapChannelKernel_apply, vdfapMeasure_def]; refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [lintegral_map hφ (measurable_const_add x), lintegral_withDensity_eq_lintegral_mul₀
      (g := fun a ↦ φ (x + a)) hf.aemeasurable (hφ.comp (measurable_const_add x)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ (g := φ) hsh.aemeasurable hφ.aemeasurable]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_left_eq_self (fun y ↦ ENNReal.ofReal (vdfapPDF d u lam (y - x)) * φ y) x]
  congr 1; ext n; simp

/-- Output law across `vdfapChannelKernel d u lam` from an input measure `μ` equals the measure
convolution `μ.conv (vdfapMeasure d u lam)`. -/
theorem vdfapChannelKernel_comp_eq_conv (d : ℕ) (u lam : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (vdfapChannelKernel d u lam) ∘ₘ μ = μ.conv (vdfapMeasure d u lam) := by
  have _ : SFinite (vdfapMeasure d u lam) := by rw [vdfapMeasure_def]; infer_instance
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable hφ.aemeasurable,
    Measure.lintegral_conv hφ]
  congr 1; ext x; rw [vdfapChannelKernel_apply, lintegral_map hφ (measurable_const_add x)]

/-- Set of input probability measures `μ` on `EuclideanSpace ℝ (Fin d)` in `L²(μ)` satisfying the
second-moment power constraint `∫ x, ‖x‖ ^ 2 ∂μ ≤ P`. -/
def vdfapInputConstraintSet (d : ℕ) (P : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, ‖x‖ ^ 2 ∂μ ≤ P}

/-- Definitional unfolding of `vdfapInputConstraintSet`. -/
theorem vdfapInputConstraintSet_def (d : ℕ) (P : ℝ) :
    vdfapInputConstraintSet d P =
      {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, ‖x‖ ^ 2 ∂μ ≤ P} := by rfl

@[simp, grind =]
theorem mem_vdfapInputConstraintSet_iff {d : ℕ} {P : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    μ ∈ vdfapInputConstraintSet d P ↔
      IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, ‖x‖ ^ 2 ∂μ ≤ P := Iff.rfl

/-- Equivalence of membership in `vdfapInputConstraintSet d P` with the `ℝ≥0∞` lower Lebesgue
integral bound `∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ ≤ ENNReal.ofReal P` for `0 ≤ P`. -/
theorem mem_vdfapInputConstraintSet_iff_lintegral {d : ℕ} {P : ℝ} (hP : 0 ≤ P)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} : μ ∈ vdfapInputConstraintSet d P ↔
      IsProbabilityMeasure μ ∧ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ ≤ ENNReal.ofReal P := by
  refine ⟨fun ⟨hp, h2, hle⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hl⟩ ↦ ⟨hp, ?_⟩⟩
  · have hsq := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp h2
    exact (ofReal_integral_eq_lintegral_ofReal hsq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)) ▸ ENNReal.ofReal_le_ofReal hle
  · have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ :=
      ⟨(continuous_norm.pow 2).aestronglyMeasurable,
        (le_of_eq (lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (sq_nonneg ‖x‖))).trans_lt
          (hl.trans_lt ENNReal.ofReal_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hl
    exact ⟨(memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hsq,
      (ENNReal.ofReal_le_ofReal_iff hP).mp hl⟩

/-- Deterministic zero input `Measure.dirac 0` lies in `vdfapInputConstraintSet d P` for `0 ≤ P`. -/
theorem dirac_zero_mem_vdfapInputConstraintSet (d : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    Measure.dirac 0 ∈ vdfapInputConstraintSet d P := by
  rw [mem_vdfapInputConstraintSet_iff_lintegral hP]; refine ⟨inferInstance, ?_⟩
  rw [lintegral_dirac' 0 (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖x‖ ^ 2))
    (by fun_prop)]; simp

/-- Mutual-information channel capacity `C^{(d)}(u, λ, P)` (in nats per channel use) of the
`d`-dimensional additive VDFAP channel under second-moment input power budget `P`. -/
def vdfapCapacity (d : ℕ) (u lam P : ℝ) : ℝ :=
  sSup ((fun μ ↦ (InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam)).toReal) ''
    vdfapInputConstraintSet d P)

/-- Definitional unfolding of `vdfapCapacity`. -/
theorem vdfapCapacity_def (d : ℕ) (u lam P : ℝ) :
    vdfapCapacity d u lam P =
      sSup ((fun μ ↦ (InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam)).toReal) ''
        vdfapInputConstraintSet d P) := by rfl

/-- Smoothed output probability density `(f_N * μ)(y) = ∫ x, vdfapPDF d u lam (y - x) ∂μ` induced
by passing input measure `μ` through the additive VDFAP channel. -/
def vdfapOutputPDF (d : ℕ) (u lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ x, vdfapPDF d u lam (y - x) ∂μ

/-- Function-level unfolding of `vdfapOutputPDF`. -/
theorem vdfapOutputPDF_def (d : ℕ) (u lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    vdfapOutputPDF d u lam μ = fun y ↦ ∫ x, vdfapPDF d u lam (y - x) ∂μ := by rfl

@[simp, grind =]
theorem vdfapOutputPDF_apply (d : ℕ) (u lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    vdfapOutputPDF d u lam μ y = ∫ x, vdfapPDF d u lam (y - x) ∂μ := by rfl

private lemma integrable_shifted_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ vdfapPDF d u lam (y - x)) μ :=
  (integrable_const (vdfapPDF d u lam 0)).mono'
    ((continuous_vdfapPDF d hu hlam).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (vdfapPDF_nonneg d hu hlam (y - x))).trans_le
      (vdfapPDF_le_zero d hu hlam (y - x)))

/-- Strict positivity of `vdfapOutputPDF d u lam μ` everywhere on `ℝ^d` for `u ≠ 0`, `lam > 0`, and
any probability measure `μ`. -/
theorem vdfapOutputPDF_pos (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (y : EuclideanSpace ℝ (Fin d)) : 0 < vdfapOutputPDF d u lam μ y := by
  rw [vdfapOutputPDF_apply, integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ vdfapPDF_nonneg d hu hlam (y - x))
    (integrable_shifted_vdfapPDF d hu hlam μ y),
    show Function.support (fun x ↦ vdfapPDF d u lam (y - x)) = univ from
      eq_univ_iff_forall.mpr fun x ↦ (vdfapPDF_pos d hu hlam (y - x)).ne', measure_univ]
  exact zero_lt_one

/-- Uniform peak bound `vdfapOutputPDF d u lam μ y ≤ vdfapPDF d u lam 0` for `u ≠ 0`, `lam > 0`,
and any probability measure `μ`. -/
theorem vdfapOutputPDF_le_vdfapPDF_zero (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (y : EuclideanSpace ℝ (Fin d)) : vdfapOutputPDF d u lam μ y ≤ vdfapPDF d u lam 0 :=
  (integral_mono (integrable_shifted_vdfapPDF d hu hlam μ y) (integrable_const _)
    fun x ↦ vdfapPDF_le_zero d hu hlam (y - x)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Continuity of the smoothed output density `vdfapOutputPDF d u lam μ` on `ℝ^d` for `u ≠ 0`,
`lam > 0`, and any finite measure `μ`. -/
theorem continuous_vdfapOutputPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Continuous (vdfapOutputPDF d u lam μ) :=
  continuous_of_dominated
    (fun _ ↦ ((continuous_vdfapPDF d hu hlam).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun y ↦ Eventually.of_forall fun x ↦
      (Real.norm_of_nonneg (vdfapPDF_nonneg d hu hlam (y - x))).trans_le
        (vdfapPDF_le_zero d hu hlam (y - x))) (integrable_const (vdfapPDF d u lam 0))
    (Eventually.of_forall fun _ ↦
      (continuous_vdfapPDF d hu hlam).comp (continuous_id.sub continuous_const))

/-- `(vdfapChannelKernel d u lam) ∘ₘ μ` is absolutely continuous with respect to Lebesgue measure
with density `vdfapOutputPDF d u lam μ` whenever `u ≠ 0`, `lam > 0`, and `μ` is finite. -/
theorem vdfapChannelKernel_comp_eq_withDensity_outputPDF (d : ℕ) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    (vdfapChannelKernel d u lam) ∘ₘ μ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (vdfapOutputPDF d u lam μ y)) := by
  have _ : SFinite (vdfapMeasure d u lam) := by rw [vdfapMeasure_def]; infer_instance
  rw [vdfapChannelKernel_comp_eq_conv, Measure.conv_comm, vdfapMeasure_def,
    InformationTheory.conv_withDensity_left
      (continuous_vdfapPDF d hu hlam).measurable.ennreal_ofReal μ]
  congr 1; ext y
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_shifted_vdfapPDF d hu hlam μ y)
    (Eventually.of_forall fun x ↦ vdfapPDF_nonneg d hu hlam (y - x))).symm

/-- `vdfapOutputPDF d u lam μ` is a valid probability density on `ℝ^d` whenever `u ≠ 0`, `lam > 0`,
and `μ` is a probability measure. -/
theorem isProbabilityDensity_vdfapOutputPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityDensity (vdfapOutputPDF d u lam μ) := by
  have _ : IsMarkovKernel (vdfapChannelKernel d u lam) :=
    isMarkovKernel_vdfapChannelKernel d hu hlam
  have huniv :=
    (inferInstance : IsProbabilityMeasure ((vdfapChannelKernel d u lam) ∘ₘ μ)).measure_univ
  rw [vdfapChannelKernel_comp_eq_withDensity_outputPDF d hu hlam μ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hnn : ∀ y, 0 ≤ vdfapOutputPDF d u lam μ y := fun y ↦ (vdfapOutputPDF_pos d hu hlam μ y).le
  have hint : Integrable (vdfapOutputPDF d u lam μ) volume :=
    ⟨(continuous_vdfapOutputPDF d hu hlam μ).aestronglyMeasurable,
      (le_of_eq (lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hnn y))).trans_lt
        (huniv ▸ ENNReal.one_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    ← ENNReal.ofReal_one] at huniv
  exact isProbabilityDensity_iff.mpr
    ⟨hnn, hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp huniv⟩

/-- Second-moment additivity `𝔼[‖X + N‖²] = 𝔼[‖X‖²] + λ d / |u|` for an `L²` random vector `X`
independent of `N ~ vdfapMeasure d u lam` (`u ≠ 0`, `lam > 0`). -/
theorem integral_norm_sq_add_vdfapMeasure {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {X N : Ω → EuclideanSpace ℝ (Fin d)} (hX2 : MemLp X 2 P₀) (hN : AEMeasurable N P₀)
    (hindep : X ⟂ᵢ[P₀] N) (hlawN : Measure.map N P₀ = vdfapMeasure d u lam) :
    (∫ ω, ‖X ω + N ω‖ ^ 2 ∂P₀) = (∫ ω, ‖X ω‖ ^ 2 ∂P₀) + lam * (d : ℝ) / |u| := by
  have hmN : MemLp id 2 (P₀.map N) := by
    rw [hlawN]; exact memLp_id_vdfapMeasure d hu hlam (p := 2) (by simp)
  have hN2 : MemLp N 2 P₀ := (memLp_map_measure_iff aestronglyMeasurable_id hN).mp hmN
  have hN1 : Integrable N P₀ := (hN2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hN_mean : ∫ ω, N ω ∂P₀ = 0 := by
    simpa [hlawN, integral_id_vdfapMeasure d hu hlam] using
      (integral_map hN (aestronglyMeasurable_id (μ := P₀.map N))).symm
  have hN_sq : (∫ ω, ‖N ω‖ ^ 2 ∂P₀) = lam * (d : ℝ) / |u| := by
    simpa [hlawN, integral_norm_sq_vdfapMeasure d hu hlam] using
      (integral_map hN ((continuous_norm.pow 2).aestronglyMeasurable (μ := P₀.map N))).symm
  have hX_sq := (memLp_two_iff_integrable_sq_norm hX2.aestronglyMeasurable).mp hX2
  have hN_sq_int := (memLp_two_iff_integrable_sq_norm hN2.aestronglyMeasurable).mp hN2
  have h2i : Integrable (fun ω ↦ 2 * ⟪X ω, N ω⟫_ℝ) P₀ :=
    ((hX2.norm.integrable_mul hN2.norm).mono'
      (hX2.aestronglyMeasurable.inner hN2.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (X ω) (N ω))).const_mul 2
  have hinner0 : (∫ ω, 2 * ⟪X ω, N ω⟫_ℝ ∂P₀) = 0 := by
    have hcoord (i : Fin d) : Integrable (fun ω ↦ X ω i * N ω i) P₀ :=
      (hX2.norm.mono' ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        hX2.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
          simpa using PiLp.norm_apply_le (X ω) i)).integrable_mul
      (hN2.norm.mono' ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        hN2.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
          simpa using PiLp.norm_apply_le (N ω) i))
    rw [integral_const_mul, show (fun ω ↦ ⟪X ω, N ω⟫_ℝ) = fun ω ↦ ∑ i : Fin d, X ω i * N ω i from
      funext fun _ ↦ by simp [PiLp.inner_apply, mul_comm],
      integral_finsetSum Finset.univ fun i _ ↦ hcoord i, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
    let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : (∫ ω, X ω i * N ω i ∂P₀) = (∫ ω, X ω i ∂P₀) * ∫ ω, N ω i ∂P₀ :=
      (hindep.comp p.measurable p.measurable).integral_fun_mul_eq_mul_integral
        (p.continuous.comp_aestronglyMeasurable hX2.aestronglyMeasurable)
        (p.continuous.comp_aestronglyMeasurable hN2.aestronglyMeasurable)
    have hNi0 : (∫ ω, N ω i ∂P₀) = 0 := by
      simpa [hN_mean] using (EuclideanSpace.proj i).integral_comp_comm hN1
    rw [hi, hNi0, mul_zero]
  rw [show (fun ω ↦ ‖X ω + N ω‖ ^ 2) = fun ω ↦ (‖X ω‖ ^ 2 + 2 * ⟪X ω, N ω⟫_ℝ) + ‖N ω‖ ^ 2 from
      funext fun ω ↦ norm_add_sq_real (X ω) (N ω),
    integral_add (f := fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, N ω⟫_ℝ) (hX_sq.add h2i) hN_sq_int,
    integral_add hX_sq h2i, hinner0, add_zero, hN_sq]

private lemma outputPDF_secondMoment_aux (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    HasFiniteSecondMoment (vdfapOutputPDF d u lam μ) ∧
      densitySecondMoment (vdfapOutputPDF d u lam μ) =
        (∫ x, ‖x‖ ^ 2 ∂μ) + lam * (d : ℝ) / |u| := by
  let E := EuclideanSpace ℝ (Fin d)
  set ν := vdfapMeasure d u lam
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_vdfapMeasure d hu hlam
  set P₀ : Measure (E × E) := μ.prod ν
  have hfst_map : P₀.map Prod.fst = μ := by simp [P₀]
  have hsnd_map : P₀.map Prod.snd = ν := by simp [P₀]
  have hmX : MemLp id 2 (P₀.map Prod.fst) := by rw [hfst_map]; exact hμ2
  have hmN : MemLp id 2 (P₀.map Prod.snd) := by
    rw [hsnd_map]; exact memLp_id_vdfapMeasure d hu hlam (p := 2) (by simp)
  have hX2 : MemLp Prod.fst 2 P₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp hmX
  have hN2 : MemLp Prod.snd 2 P₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp hmN
  have hmap_sum : P₀.map (fun p ↦ p.1 + p.2) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (vdfapOutputPDF d u lam μ y)) := by
    rw [← vdfapChannelKernel_comp_eq_withDensity_outputPDF d hu hlam μ,
      vdfapChannelKernel_comp_eq_conv]; rfl
  have hsq_wd : Integrable (fun y : E ↦ ‖y‖ ^ 2)
      (volume.withDensity (fun y ↦ ENNReal.ofReal (vdfapOutputPDF d u lam μ y))) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp (hmap_sum ▸
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable).mpr
        (hX2.add hN2))
  have hfY_nn : ∀ y, 0 ≤ vdfapOutputPDF d u lam μ y := fun y ↦ (vdfapOutputPDF_pos d hu hlam μ y).le
  rw [integrable_withDensity_ofReal_iff
    (continuous_vdfapOutputPDF d hu hlam μ).measurable.aemeasurable
    (Eventually.of_forall hfY_nn)] at hsq_wd
  refine ⟨hasFiniteSecondMoment_iff.mpr ⟨isProbabilityDensity_vdfapOutputPDF d hu hlam μ,
    by simpa [smul_eq_mul, mul_comm] using hsq_wd⟩, ?_⟩
  have hindep : (Prod.fst : E × E → E) ⟂ᵢ[P₀] Prod.snd :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [hfst_map, hsnd_map, P₀])
  have hrhs := integral_norm_sq_add_vdfapMeasure d hu hlam hX2 measurable_snd.aemeasurable
    hindep hsnd_map
  have hfst_sq : (∫ p, ‖p.1‖ ^ 2 ∂P₀) = ∫ x, ‖x‖ ^ 2 ∂μ := by
    simpa [hfst_map] using (integral_map measurable_fst.aemeasurable
      ((continuous_norm.pow 2).aestronglyMeasurable (μ := P₀.map Prod.fst))).symm
  have hlhs : (∫ p, ‖p.1 + p.2‖ ^ 2 ∂P₀) = densitySecondMoment (vdfapOutputPDF d u lam μ) := by
    have hm := (integral_map measurable_add.aemeasurable
      ((continuous_norm.pow 2).aestronglyMeasurable (μ := P₀.map (fun p ↦ p.1 + p.2)))).symm
    rw [hmap_sum, integral_withDensity_ofReal
      (continuous_vdfapOutputPDF d hu hlam μ).measurable.aemeasurable
      (Eventually.of_forall hfY_nn)] at hm
    simpa [densitySecondMoment_def, smul_eq_mul, mul_comm] using hm
  rw [← hlhs, hrhs, hfst_sq]

/-- `vdfapOutputPDF d u lam μ` has finite second moment whenever `u ≠ 0`, `lam > 0`, and `μ` is an
`L²` input probability measure. -/
theorem hasFiniteSecondMoment_vdfapOutputPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    HasFiniteSecondMoment (vdfapOutputPDF d u lam μ) := (outputPDF_secondMoment_aux d hu hlam hμ2).1

/-- Exact output second moment
`densitySecondMoment (vdfapOutputPDF d u lam μ) = ∫ ‖x‖² ∂μ + λ d / |u|` for `u ≠ 0`, `lam > 0`,
and any `L²` input probability measure `μ`. -/
theorem densitySecondMoment_vdfapOutputPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    densitySecondMoment (vdfapOutputPDF d u lam μ) =
      (∫ x, ‖x‖ ^ 2 ∂μ) + lam * (d : ℝ) / |u| := (outputPDF_secondMoment_aux d hu hlam hμ2).2

/-- Output second-moment upper bound
`densitySecondMoment (vdfapOutputPDF d u lam μ) ≤ P + λ d / |u|` for every admissible input law
`μ ∈ vdfapInputConstraintSet d P`. -/
theorem densitySecondMoment_vdfapOutputPDF_le (d : ℕ) {u lam P : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ∈ vdfapInputConstraintSet d P) :
    densitySecondMoment (vdfapOutputPDF d u lam μ) ≤ P + lam * (d : ℝ) / |u| := by
  obtain ⟨_, hμ2, hP_le⟩ := mem_vdfapInputConstraintSet_iff.mp hμ
  rw [densitySecondMoment_vdfapOutputPDF d hu hlam hμ2]; linarith

/-- Any strictly positive, continuous, uniformly bounded probability density on `ℝ^d` with finite
second moment has integrable `y ↦ f y * log (f y)` with respect to Lebesgue measure. -/
theorem integrable_mul_log_of_hasFiniteSecondMoment_of_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ y, 0 < f y)
    (M : ℝ) (hf_le : ∀ y, f y ≤ M) (hf2 : HasFiniteSecondMoment f) :
    Integrable (fun y ↦ f y * Real.log (f y)) volume := by
  obtain ⟨hf_prob, hf_sq⟩ := hasFiniteSecondMoment_iff.mp hf2
  obtain ⟨_, hf_int, _⟩ := isProbabilityDensity_iff.mp hf_prob
  set c₀ : ℝ := Real.log ((2 * π * 1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2))
  set K : ℝ := |Real.log M| + |c₀ + 1|
  refine (((hf_int.const_mul K).add (hf_sq.const_mul (1 / 2))).add
    (integrable_isotropicGaussianPDF 1)).mono'
    (hf_cont.mul (hf_cont.log fun y ↦ (hf_pos y).ne')).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (abs_le.mpr ?_))
  dsimp only [Pi.add_apply]
  have hfy := hf_pos y
  have hgy : 0 < isotropicGaussianPDF 1 y := isotropicGaussianPDF_pos one_pos y
  have hlog_g : Real.log (isotropicGaussianPDF 1 y) = c₀ - ‖y‖ ^ 2 / 2 := by
    dsimp [c₀]; rw [isotropicGaussianPDF_apply one_pos y,
      Real.log_mul (rpow_pos_of_pos (by positivity) _).ne' (exp_pos _).ne', Real.log_exp]; ring
  refine ⟨?_, ?_⟩
  · have hkl := Real.sub_le_mul_log_sub_mul_log hfy.le hgy.le fun h ↦ absurd h hgy.ne'
    rw [hlog_g] at hkl
    have hc : (-c₀ - 1) * f y ≤ K * f y :=
      mul_le_mul_of_nonneg_right ((show -c₀ - 1 = -(c₀ + 1) by ring) ▸ (le_abs_self _).trans
        (by rw [abs_neg]; dsimp [K]; linarith [abs_nonneg (Real.log M)])) hfy.le
    linarith
  · have h1 : f y * Real.log (f y) ≤ K * f y := by
      rw [mul_comm (f y)]
      exact mul_le_mul_of_nonneg_right ((Real.log_le_log hfy (hf_le y)).trans
        ((le_abs_self _).trans (by dsimp [K]; linarith [abs_nonneg (c₀ + 1)]))) hfy.le
    linarith [show 0 ≤ (1 / 2 : ℝ) * (‖y‖ ^ 2 * f y) by positivity, hgy.le]

/-- Differential-entropy integrability `y ↦ f_Y(y) log f_Y(y) ∈ L¹(volume)` for the VDFAP output
density induced by any `L²` input probability measure `μ`. -/
theorem integrable_mul_log_vdfapOutputPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    Integrable (fun y ↦ vdfapOutputPDF d u lam μ y * Real.log (vdfapOutputPDF d u lam μ y))
      volume :=
  integrable_mul_log_of_hasFiniteSecondMoment_of_le (continuous_vdfapOutputPDF d hu hlam μ)
    (vdfapOutputPDF_pos d hu hlam μ) (vdfapPDF d u lam 0)
    (vdfapOutputPDF_le_vdfapPDF_zero d hu hlam μ)
    (hasFiniteSecondMoment_vdfapOutputPDF d hu hlam hμ2)

private lemma channelMutualInfo_vdfap_aux (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam) ≠ ⊤ ∧
      (InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam)).toReal =
        shannonDiffEntropy (vdfapOutputPDF d u lam μ) - shannonDiffEntropy (vdfapPDF d u lam) := by
  let E := EuclideanSpace ℝ (Fin d)
  set fN := vdfapPDF d u lam; set fY := vdfapOutputPDF d u lam μ
  have hfN := continuous_vdfapPDF d hu hlam; have hfY := continuous_vdfapOutputPDF d hu hlam μ
  have _ : IsMarkovKernel (vdfapChannelKernel d u lam) :=
    isMarkovKernel_vdfapChannelKernel d hu hlam
  have hf_m : Measurable (fun p : E × E ↦ fN (p.2 - p.1)) :=
    (hfN.comp (continuous_snd.sub continuous_fst)).measurable
  have hg_m : Measurable (fun p : E × E ↦ fY p.2) := (hfY.comp continuous_snd).measurable
  have hcp : μ ⊗ₘ vdfapChannelKernel d u lam =
      (μ.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fN (p.2 - p.1))) := by
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have hp1 : Measurable (fun p : E × E ↦ ENNReal.ofReal (fN (p.2 - p.1)) * φ p) :=
      hf_m.ennreal_ofReal.mul hφ
    rw [Measure.lintegral_compProd hφ,
      lintegral_withDensity_eq_lintegral_mul₀ (g := φ) hf_m.ennreal_ofReal.aemeasurable
        hφ.aemeasurable]
    simp only [Pi.mul_apply]; rw [MeasureTheory.lintegral_prod _ hp1.aemeasurable]
    congr 1; ext x
    have hfx : Measurable (fun y : E ↦ ENNReal.ofReal (fN (y - x))) :=
      (hfN.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
    rw [vdfapChannelKernel_apply_eq_withDensity d hu hlam x,
      lintegral_withDensity_eq_lintegral_mul₀ (g := fun y ↦ φ (x, y)) hfx.aemeasurable
        (hφ.comp (measurable_const.prodMk measurable_id)).aemeasurable]; rfl
  have hpr : μ.prod ((vdfapChannelKernel d u lam) ∘ₘ μ) =
      (μ.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fY p.2)) := by
    rw [vdfapChannelKernel_comp_eq_withDensity_outputPDF d hu hlam μ]
    exact prod_withDensity_right hfY.measurable.ennreal_ofReal
  have hm1 : Continuous (fun p : E × E ↦ fN (p.2 - p.1) * Real.log (fN (p.2 - p.1))) :=
    (hfN.comp (continuous_snd.sub continuous_fst)).mul ((hfN.comp
      (continuous_snd.sub continuous_fst)).log fun p ↦ (vdfapPDF_pos d hu hlam (p.2 - p.1)).ne')
  have ht1 : Integrable (fun p : E × E ↦ fN (p.2 - p.1) * Real.log (fN (p.2 - p.1)))
      (μ.prod volume) := by
    rw [integrable_prod_iff hm1.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ (integrable_mul_log_vdfapPDF d hu hlam).comp_sub_right x,
      ?_⟩
    rw [show (fun x : E ↦ ∫ y, ‖fN (y - x) * Real.log (fN (y - x))‖) =
      fun _ ↦ ∫ z, ‖fN z * Real.log (fN z)‖ from
      funext fun x ↦ integral_sub_right_eq_self (fun z ↦ ‖fN z * Real.log (fN z)‖) x]
    exact integrable_const _
  have hm2 : Continuous (fun p : E × E ↦ fN (p.2 - p.1) * Real.log (fY p.2)) :=
    (hfN.comp (continuous_snd.sub continuous_fst)).mul
      ((hfY.comp continuous_snd).log fun p ↦ (vdfapOutputPDF_pos d hu hlam μ p.2).ne')
  have ht2 : Integrable (fun p : E × E ↦ fN (p.2 - p.1) * Real.log (fY p.2)) (μ.prod volume) := by
    rw [integrable_prod_iff' hm2.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y ↦
      (integrable_shifted_vdfapPDF d hu hlam μ y).mul_const (Real.log (fY y)), ?_⟩
    have hnorm : (fun y : E ↦ ∫ x, ‖fN (y - x) * Real.log (fY y)‖ ∂μ) =
        fun y ↦ ‖fY y * Real.log (fY y)‖ := funext fun y ↦ by
      rw [show (fun x ↦ ‖fN (y - x) * Real.log (fY y)‖) = fun x ↦ fN (y - x) * |Real.log (fY y)|
        from funext fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (vdfapPDF_nonneg d hu hlam (y - x))],
        integral_mul_const, show (∫ x, fN (y - x) ∂μ) = fY y from
          (vdfapOutputPDF_apply d u lam μ y).symm,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (vdfapOutputPDF_pos d hu hlam μ y).le]
    exact hnorm ▸ (integrable_mul_log_vdfapOutputPDF d hu hlam hμ2).norm
  have hdiff : (fun p : E × E ↦ fN (p.2 - p.1) * Real.log (fN (p.2 - p.1) / fY p.2)) =
      fun p ↦ fN (p.2 - p.1) * Real.log (fN (p.2 - p.1)) - fN (p.2 - p.1) * Real.log (fY p.2) :=
    funext fun p ↦ by rw [Real.log_div (vdfapPDF_pos d hu hlam (p.2 - p.1)).ne'
      (vdfapOutputPDF_pos d hu hlam μ p.2).ne', mul_sub]
  have hint_kl : Integrable
      (fun p : E × E ↦ fN (p.2 - p.1) * Real.log (fN (p.2 - p.1) / fY p.2))
      (μ.prod volume) := hdiff ▸ ht1.sub ht2
  have _ : IsProbabilityMeasure
      ((μ.prod volume).withDensity (fun p : E × E ↦ ENNReal.ofReal (fN (p.2 - p.1)))) :=
    hcp ▸ inferInstance
  have _ : IsProbabilityMeasure
      ((μ.prod volume).withDensity (fun p : E × E ↦ ENNReal.ofReal (fY p.2))) := hpr ▸ inferInstance
  rw [channelMutualInfo_eq_klDiv_compProd_prod, hcp, hpr]
  refine ⟨InformationTheory.klDiv_withDensity_ne_top hf_m hg_m
    (fun p ↦ vdfapPDF_nonneg d hu hlam (p.2 - p.1))
    (fun p ↦ vdfapOutputPDF_pos d hu hlam μ p.2) hint_kl, ?_⟩
  rw [InformationTheory.toReal_klDiv_withDensity_eq_densityKLDiv hf_m hg_m
      (fun p ↦ vdfapPDF_nonneg d hu hlam (p.2 - p.1))
      (fun p ↦ vdfapOutputPDF_pos d hu hlam μ p.2) hint_kl,
    densityKLDiv_def, hdiff, integral_sub ht1 ht2, integral_prod _ ht1, integral_prod_symm _ ht2]
  have hi1 : (∫ x, (∫ y, fN (y - x) * Real.log (fN (y - x))) ∂μ) = -shannonDiffEntropy fN := by
    have hsh : ∀ x : E, (∫ y, fN (y - x) * Real.log (fN (y - x))) = -shannonDiffEntropy fN :=
      fun x ↦ by rw [integral_sub_right_eq_self (fun z ↦ fN z * Real.log (fN z)) x,
        shannonDiffEntropy_def, neg_neg]
    simp_rw [hsh]; rw [integral_const, probReal_univ, one_smul]
  have hi2 : (∫ y, (∫ x, fN (y - x) * Real.log (fY y) ∂μ)) = -shannonDiffEntropy fY := by
    rw [show (fun y ↦ ∫ x, fN (y - x) * Real.log (fY y) ∂μ) = fun y ↦ fY y * Real.log (fY y) from
      funext fun y ↦ by
        rw [integral_mul_const (Real.log (fY y)) (fun x ↦ fN (y - x)),
          ← vdfapOutputPDF_apply d u lam μ y],
      shannonDiffEntropy_def, neg_neg]
  rw [hi1, hi2]; ring

/-- Finiteness `channelMutualInfo μ (vdfapChannelKernel d u lam) ≠ ⊤` for any `L²` input
probability measure `μ` (`u ≠ 0`, `lam > 0`). -/
theorem channelMutualInfo_vdfapChannelKernel_ne_top (d : ℕ) {u lam : ℝ} (hu : u ≠ 0)
    (hlam : 0 < lam) {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) :
    InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam) ≠ ⊤ :=
  (channelMutualInfo_vdfap_aux d hu hlam hμ2).1

/-- Differential-entropy identity `(channelMutualInfo μ (vdfapChannelKernel d u lam)).toReal =`
`h(Y) - h(N)` for any `L²` input probability measure `μ` (`u ≠ 0`, `lam > 0`). -/
theorem toReal_channelMutualInfo_vdfapChannelKernel (d : ℕ) {u lam : ℝ} (hu : u ≠ 0)
    (hlam : 0 < lam) {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) :
    (InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam)).toReal =
      shannonDiffEntropy (vdfapOutputPDF d u lam μ) - shannonDiffEntropy (vdfapPDF d u lam) :=
  (channelMutualInfo_vdfap_aux d hu hlam hμ2).2

/-- Random-variable mutual-information bridge `I(X; X + N) = h(Y) - h(N)` for an `L²` input random
vector `X` independent of VDFAP noise `N ~ vdfapMeasure d u lam`. -/
theorem toReal_mutualInfoRV_add_vdfapMeasure {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {X N : Ω → EuclideanSpace ℝ (Fin d)} (hX2 : MemLp X 2 P₀) (hN : AEMeasurable N P₀)
    (hindep : X ⟂ᵢ[P₀] N) (hlawN : Measure.map N P₀ = vdfapMeasure d u lam) :
    InformationTheory.mutualInfoRV X (fun ω ↦ X ω + N ω) P₀ =
        InformationTheory.channelMutualInfo (Measure.map X P₀) (vdfapChannelKernel d u lam) ∧
      InformationTheory.mutualInfoRV X (fun ω ↦ X ω + N ω) P₀ ≠ ⊤ ∧
      (InformationTheory.mutualInfoRV X (fun ω ↦ X ω + N ω) P₀).toReal =
        shannonDiffEntropy (vdfapOutputPDF d u lam (Measure.map X P₀)) -
          shannonDiffEntropy (vdfapPDF d u lam) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hX : AEMeasurable X P₀ := hX2.aestronglyMeasurable.aemeasurable
  have _ : IsProbabilityMeasure (P₀.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  have _ : IsMarkovKernel (vdfapChannelKernel d u lam) :=
    isMarkovKernel_vdfapChannelKernel d hu hlam
  have hbridge : InformationTheory.mutualInfoRV X (fun ω ↦ X ω + N ω) P₀ =
      InformationTheory.channelMutualInfo (Measure.map X P₀) (vdfapChannelKernel d u lam) := by
    rw [mutualInfoRV_def, channelMutualInfo_def]; congr 1
    have hjoint : P₀.map (fun ω ↦ (X ω, X ω + N ω)) =
        ((P₀.map X).prod (vdfapMeasure d u lam)).map (fun p ↦ (p.1, p.1 + p.2)) := by
      rw [show (fun ω ↦ (X ω, X ω + N ω)) =
          (fun p : E × E ↦ (p.1, p.1 + p.2)) ∘ (fun ω ↦ (X ω, N ω)) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable
          (measurable_fst.prodMk measurable_add).aemeasurable (hX.prodMk hN),
        (indepFun_iff_map_prod_eq_prod_map_map hX hN).mp hindep, hlawN]
    rw [hjoint]; refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have hφ_c : Measurable (fun p : E × E ↦ φ (p.1, p.1 + p.2)) :=
      hφ.comp (measurable_fst.prodMk measurable_add)
    rw [lintegral_map hφ (measurable_fst.prodMk measurable_add),
      MeasureTheory.lintegral_prod _ hφ_c.aemeasurable, Measure.lintegral_compProd hφ]
    congr 1; ext x; rw [vdfapChannelKernel_apply, lintegral_map (f := fun b ↦ φ (x, b))
      (hφ.comp (measurable_const.prodMk measurable_id)) (measurable_const_add x)]
  refine ⟨hbridge, ?_⟩; rw [hbridge]
  exact channelMutualInfo_vdfap_aux d hu hlam
    ((memLp_map_measure_iff aestronglyMeasurable_id hX).mpr hX2)

/-- Differential-entropy supremum representation of `vdfapCapacity d u lam P` over
`vdfapInputConstraintSet d P` for `u ≠ 0` and `lam > 0`. -/
theorem vdfapCapacity_eq_sSup_diffEntropy (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (P : ℝ) : vdfapCapacity d u lam P =
      sSup ((fun μ ↦ shannonDiffEntropy (vdfapOutputPDF d u lam μ) -
        shannonDiffEntropy (vdfapPDF d u lam)) '' vdfapInputConstraintSet d P) := by
  rw [vdfapCapacity_def]
  refine congrArg sSup (Set.image_congr fun μ hμ ↦ ?_)
  obtain ⟨_, hμ2, _⟩ := mem_vdfapInputConstraintSet_iff.mp hμ
  exact toReal_channelMutualInfo_vdfapChannelKernel d hu hlam hμ2

end ChannelAndMutualInfo

end Papers.arxiv_2306_08353
end
