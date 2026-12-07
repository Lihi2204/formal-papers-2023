module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v2),
   https://arxiv.org/abs/2309.02672v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02672.BasisExtraction
public import Papers.arxiv_2309_02672.CoordinateMech
public import Papers.arxiv_2309_02672.TwiceSampling

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

/-!
# Measure-Theoretic Twice Sampling and Hybrid Clipping Mechanisms

Measure-theoretic mechanisms, Rényi DP amplification bounds, and Gaussian noise variance
identities for Sections 5.2 and 5.4 and Appendices I and J (`arXiv:2309.02672v2`) under standard
Lean axioms: Algorithm 2 / Theorem 5.4 (`inputSubsampleMech`, `twiceSamplingMech`,
`twiceSamplingClippedMech`, `isRenyiDP_inputSubsampleMech`, `isRenyiDP_twiceSamplingMech`) and
Theorem 5.6 / Algorithms 3–4 (`anisoCoordSamplingMech`, `hybridClip`, `hybridTwiceSamplingMech`,
`isRenyiDP_hybridTwiceSamplingMech`, `integral_norm_sq_hybridNoise_eq_hybridTotalVariance`,
`isRenyiDP_hybridTwiceSamplingClippedMech_of_generatingBasis`, `hybridTwiceSamplingFeasible`,
`exists_isMinOn_hybridTwiceSampling`, `exists_optimal_hybridTwiceSamplingClippedMech`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2309_02672

/-! ### Part 1: Input-Wise Poisson Subsampling and Twice Sampling -/

/-- Input-wise `q₁`-Poisson subsampling wrapper applied to a base dataset mechanism `M₀`. -/
def inputSubsampleMech {X Ω : Type*} [MeasurableSpace Ω] (M₀ : Finset X → Measure Ω)
    (q₁ : ℝ) (D : Finset X) : Measure Ω :=
  ∑ I ∈ D.powerset, ENNReal.ofReal (poissonSubsetWeight q₁ D I) • M₀ I
/-- Definitional unfolding of `inputSubsampleMech`. -/
theorem inputSubsampleMech_def {X Ω : Type*} [MeasurableSpace Ω] (M₀ : Finset X → Measure Ω)
    (q₁ : ℝ) (D : Finset X) : inputSubsampleMech M₀ q₁ D =
      ∑ I ∈ D.powerset, ENNReal.ofReal (poissonSubsetWeight q₁ D I) • M₀ I := by rfl

/-- Evaluation of `inputSubsampleMech M₀ q₁ D` on a set `s : Set Ω`. -/
@[simp] theorem inputSubsampleMech_apply {X Ω : Type*} [MeasurableSpace Ω]
    (M₀ : Finset X → Measure Ω) (q₁ : ℝ) (D : Finset X) (s : Set Ω) :
    inputSubsampleMech M₀ q₁ D s =
      ∑ I ∈ D.powerset, ENNReal.ofReal (poissonSubsetWeight q₁ D I) * M₀ I s := by
  simp [inputSubsampleMech, sum_apply]

/-- For `q₁ ∈ [0, 1]`, `inputSubsampleMech M₀ q₁ D` is a probability measure. -/
theorem isProbabilityMeasure_inputSubsampleMech {X Ω : Type*} [MeasurableSpace Ω]
    (M₀ : Finset X → Measure Ω) [∀ D, IsProbabilityMeasure (M₀ D)] {q₁ : ℝ}
    (hq0 : 0 ≤ q₁) (hq1 : q₁ ≤ 1) (D : Finset X) :
    IsProbabilityMeasure (inputSubsampleMech M₀ q₁ D) :=
  isProbabilityMeasure_finset_sum D.powerset (poissonSubsetWeight q₁ D)
    (fun I _ ↦ poissonSubsetWeight_nonneg hq0 hq1 D I) (sum_poissonSubsetWeight_powerset q₁ D) M₀

/-- On the empty dataset `∅`, `inputSubsampleMech M₀ q₁ ∅` reduces to `M₀ ∅`. -/
@[simp] theorem inputSubsampleMech_empty {X Ω : Type*} [MeasurableSpace Ω]
    (M₀ : Finset X → Measure Ω) (q₁ : ℝ) : inputSubsampleMech M₀ q₁ ∅ = M₀ ∅ := by
  simp [inputSubsampleMech, poissonSubsetWeight_def]

/-- Inserting `x ∉ D₀` splits `inputSubsampleMech M₀ q₁ (insert x D₀)` as
`(1 - q₁) • μ₀ + q₁ • μ₁`. -/
theorem inputSubsampleMech_insert_eq {X Ω : Type*} [DecidableEq X] [MeasurableSpace Ω]
    (M₀ : Finset X → Measure Ω) {q₁ : ℝ} (hq0 : 0 ≤ q₁) (hq1 : q₁ ≤ 1)
    {D₀ : Finset X} {x : X} (hx : x ∉ D₀) :
    inputSubsampleMech M₀ q₁ (insert x D₀) =
      ENNReal.ofReal (1 - q₁) • inputSubsampleMech M₀ q₁ D₀ + ENNReal.ofReal q₁ •
        (∑ Y ∈ D₀.powerset, ENNReal.ofReal (poissonSubsetWeight q₁ D₀ Y) • M₀ (insert x Y)) := by
  have h1q : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq1
  rw [inputSubsampleMech_def, inputSubsampleMech_def, sum_powerset_insert hx]
  have hcongr : ∑ Y ∈ D₀.powerset,
      (ENNReal.ofReal (poissonSubsetWeight q₁ (insert x D₀) Y) • M₀ Y +
        ENNReal.ofReal (poissonSubsetWeight q₁ (insert x D₀) (insert x Y)) • M₀ (insert x Y)) =
      ∑ Y ∈ D₀.powerset, (ENNReal.ofReal (1 - q₁) • (ENNReal.ofReal
          (poissonSubsetWeight q₁ D₀ Y) • M₀ Y) + ENNReal.ofReal q₁ •
            (ENNReal.ofReal (poissonSubsetWeight q₁ D₀ Y) • M₀ (insert x Y))) := by
    refine Finset.sum_congr rfl fun Y hY ↦ ?_; rw [Finset.mem_powerset] at hY
    rw [poissonSubsetWeight_insert_of_subset q₁ hx hY,
      poissonSubsetWeight_insert_insert_of_subset q₁ hx hY,
      ENNReal.ofReal_mul h1q, ENNReal.ofReal_mul hq0, smul_smul, smul_smul]
  rw [hcongr, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

/-- The `(q₁, q₂)`-twice Poisson sampling Gaussian mechanism. -/
def twiceSamplingMech {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (q₁ q₂ : ℝ) (v : ℝ≥0)
    (D : Finset X) : Measure (Fin d → ℝ) := inputSubsampleMech (coordSamplingMech g q₂ v) q₁ D
/-- Definitional unfolding of `twiceSamplingMech`. -/
theorem twiceSamplingMech_def {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (q₁ q₂ : ℝ) (v : ℝ≥0)
    (D : Finset X) : twiceSamplingMech g q₁ q₂ v D =
      inputSubsampleMech (coordSamplingMech g q₂ v) q₁ D := by rfl

/-- For `q₁, q₂ ∈ [0, 1]`, `twiceSamplingMech g q₁ q₂ v D` is a probability measure. -/
theorem isProbabilityMeasure_twiceSamplingMech {X : Type*} {d : ℕ} (g : X → Fin d → ℝ)
    {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (v : ℝ≥0) (D : Finset X) : IsProbabilityMeasure (twiceSamplingMech g q₁ q₂ v D) := by
  let _ (I : Finset X) := isProbabilityMeasure_coordSamplingMech g hq₂0 hq₂1 v I
  exact isProbabilityMeasure_inputSubsampleMech (coordSamplingMech g q₂ v) hq₁0 hq₁1 D

/-- The `(q₁, q₂)`-twice Poisson sampling mechanism with per-sample `ℓ_∞ ∘ ℓ_2` clipping. -/
def twiceSamplingClippedMech {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (c₂ c_inf q₁ q₂ : ℝ)
    (v : ℝ≥0) (D : Finset X) : Measure (Fin d → ℝ) := twiceSamplingMech
  (fun x ↦ linfClip c_inf (WithLp.ofLp (l2Clip c₂ (WithLp.toLp 2 (g x))))) q₁ q₂ v D
/-- Definitional unfolding of `twiceSamplingClippedMech`. -/
theorem twiceSamplingClippedMech_def {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (c₂ c_inf q₁ q₂ : ℝ)
    (v : ℝ≥0) (D : Finset X) : twiceSamplingClippedMech g c₂ c_inf q₁ q₂ v D =
      twiceSamplingMech (fun x ↦ linfClip c_inf (WithLp.ofLp (l2Clip c₂ (WithLp.toLp 2 (g x)))))
        q₁ q₂ v D := by rfl

/-- For `q₁, q₂ ∈ [0, 1]`, `twiceSamplingClippedMech` is a probability measure. -/
theorem isProbabilityMeasure_twiceSamplingClippedMech {X : Type*} {d : ℕ} (g : X → Fin d → ℝ)
    (c₂ c_inf : ℝ) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (v : ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (twiceSamplingClippedMech g c₂ c_inf q₁ q₂ v D) :=
  isProbabilityMeasure_twiceSamplingMech _ hq₁0 hq₁1 hq₂0 hq₂1 v D

/-! ### Part 2: Measure-Level Privacy Amplification from Twice Sampling -/

private theorem hellingerIntegral_subsampled_forward_le {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ μ₁ : Measure Ω) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) {ε₀ : ℕ → ℝ}
    (h_fwd : ∀ v ∈ Finset.Icc 2 α, InformationTheory.hellingerIntegral (v : ℝ) μ₁ μ₀ ≤
      ENNReal.ofReal (Real.exp (((v : ℝ) - 1) * ε₀ v))) :
    InformationTheory.hellingerIntegral (α : ℝ)
        (ENNReal.ofReal (1 - q₁) • μ₀ + ENNReal.ofReal q₁ • μ₁) μ₀ ≤
      ENNReal.ofReal (twiceSamplingMoment α q₁ ε₀) := by
  have h1q : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq₁1
  have h_ac : μ₁ ≪ μ₀ := by
    by_contra hnot
    have hle := h_fwd 2 (Finset.mem_Icc.mpr ⟨le_rfl, hα⟩)
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_not_ac
      (by norm_num : (1 : ℝ) < ((2 : ℕ) : ℝ)) hnot (μ := μ₁) (ν := μ₀), top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  let r : Ω → ℝ := fun ω ↦ (μ₁.rnDeriv μ₀ ω).toReal
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv μ₁ μ₀).ennreal_toReal
  have hr_nn : ∀ ω, 0 ≤ r ω := fun _ ↦ ENNReal.toReal_nonneg
  have hr_ae : (fun ω ↦ ENNReal.ofReal (r ω)) =ᵐ[μ₀] μ₁.rnDeriv μ₀ := by
    filter_upwards [Measure.rnDeriv_ne_top μ₁ μ₀] with ω htop; exact ENNReal.ofReal_toReal htop
  have hμ₁_eq : μ₁ = μ₀.withDensity (fun ω ↦ ENNReal.ofReal (r ω)) := by
    rw [← Measure.withDensity_rnDeriv_eq μ₁ μ₀ h_ac]; exact withDensity_congr_ae hr_ae.symm
  have hr_lint : ∫⁻ ω, ENNReal.ofReal (r ω) ∂μ₀ = 1 := by
    rw [lintegral_congr_ae hr_ae, Measure.lintegral_rnDeriv h_ac, measure_univ]
  have hr_int1 : Integrable r μ₀ := ⟨hr_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hr_nn), hr_lint]
    exact ENNReal.one_lt_top⟩
  have hr1 : ∫ ω, r ω ∂μ₀ = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hr_int1 (Filter.Eventually.of_forall hr_nn)
    rw [hr_lint] at h; simpa [ENNReal.toReal_ofReal (integral_nonneg hr_nn)] using
      congrArg ENNReal.toReal h
  have hr_v_lint : ∀ v ∈ Finset.Icc 2 α, ∫⁻ ω, ENNReal.ofReal ((r ω) ^ v) ∂μ₀ ≤
      ENNReal.ofReal (Real.exp (((v : ℝ) - 1) * ε₀ v)) := fun v hv ↦ by
    have hv_gt1 : (1 : ℝ) < (v : ℝ) := by
      have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1; exact_mod_cast (by omega : 1 < v)
    have h_ae : (fun ω ↦ ENNReal.ofReal ((r ω) ^ v)) =ᵐ[μ₀]
        fun ω ↦ μ₁.rnDeriv μ₀ ω ^ (v : ℝ) := by
      filter_upwards [hr_ae] with ω hω
      rw [← hω, ENNReal.ofReal_rpow_of_nonneg (hr_nn ω) (zero_lt_one.trans hv_gt1).le,
        Real.rpow_natCast]
    rw [lintegral_congr_ae h_ae,
      ← InformationTheory.hellingerIntegral_of_one_lt_of_ac hv_gt1 h_ac]
    exact h_fwd v hv
  have hr_int : ∀ v ∈ Finset.Icc 2 α, Integrable (fun ω ↦ (r ω) ^ v) μ₀ := fun v hv ↦
    ⟨(hr_meas.pow_const v).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (hr_nn ω) v)]
      exact (hr_v_lint v hv).trans_lt ENNReal.ofReal_lt_top⟩
  have hr_le : ∀ v ∈ Finset.Icc 2 α, ∫ ω, (r ω) ^ v ∂μ₀ ≤ Real.exp (((v : ℝ) - 1) * ε₀ v) :=
    fun v hv ↦ (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
      ((ofReal_integral_eq_lintegral_ofReal (hr_int v hv)
        (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (hr_nn ω) v)) ▸ hr_v_lint v hv)
  have hmix_nn : ∀ ω, 0 ≤ (1 - q₁) + q₁ * r ω :=
    fun ω ↦ add_nonneg h1q (mul_nonneg hq₁0 (hr_nn ω))
  have hmix_eq : ENNReal.ofReal (1 - q₁) • μ₀ + ENNReal.ofReal q₁ • μ₁ =
      μ₀.withDensity (fun ω ↦ ENNReal.ofReal ((1 - q₁) + q₁ * r ω)) := by
    rw [(withDensity_const _).symm, show ENNReal.ofReal q₁ • μ₁ =
        μ₀.withDensity (fun ω ↦ ENNReal.ofReal q₁ * ENNReal.ofReal (r ω)) from
        by rw [hμ₁_eq, ← withDensity_smul _ hr_meas.ennreal_ofReal]; rfl,
      ← withDensity_add_left measurable_const]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Pi.add_apply, ← ENNReal.ofReal_mul hq₁0,
      ← ENNReal.ofReal_add h1q (mul_nonneg hq₁0 (hr_nn ω))]
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have h_pow_int : Integrable (fun ω ↦ ((1 - q₁) + q₁ * r ω) ^ α) μ₀ := by
    refine ((integrable_const (1 : ℝ)).add (hr_int α (Finset.mem_Icc.mpr ⟨hα, le_rfl⟩))).mono'
      (((hr_meas.const_mul q₁).const_add (1 - q₁)).pow_const α).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmax_ge : (1 - q₁) + q₁ * r ω ≤ max 1 (r ω) := by
      linarith [le_mul_of_one_le_right h1q (le_max_left 1 (r ω)),
        mul_le_mul_of_nonneg_left (le_max_right 1 (r ω)) hq₁0]
    rw [Pi.add_apply, Real.norm_of_nonneg (pow_nonneg (hmix_nn ω) α)]
    exact (pow_le_pow_left₀ (hmix_nn ω) hmax_ge α).trans (by
      rcases le_total 1 (r ω) with h | h <;>
        [rw [max_eq_right h]; rw [max_eq_left h, one_pow]] <;> linarith [pow_nonneg (hr_nn ω) α])
  rw [hmix_eq, InformationTheory.hellingerIntegral_withDensity
      (((hr_meas.const_mul q₁).const_add (1 - q₁)).ennreal_ofReal).aemeasurable hα_pos,
    show (fun ω ↦ ENNReal.ofReal ((1 - q₁) + q₁ * r ω) ^ (α : ℝ)) =
      fun ω ↦ ENNReal.ofReal (((1 - q₁) + q₁ * r ω) ^ α) from funext fun ω ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (hmix_nn ω) hα_pos.le, Real.rpow_natCast],
    ← ofReal_integral_eq_lintegral_ofReal h_pow_int
      (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (hmix_nn ω) α)]
  exact ENNReal.ofReal_le_ofReal (twiceSampling_forward_moment_le_twiceSamplingMoment μ₀ hα
    hq₁0 hq₁1 hr_int1 hr1 hr_int hr_le)

/-- Symmetric forward and reverse Hellinger moment bounds for `((1 - q₁) μ₀ + q₁ μ₁, μ₀)`. -/
theorem hellingerIntegral_subsampled_le {Ω : Type*} [MeasurableSpace Ω] (μ₀ μ₁ : Measure Ω)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) {ε₀ : ℕ → ℝ}
    (h_fwd : ∀ v ∈ Finset.Icc 2 α, InformationTheory.hellingerIntegral (v : ℝ) μ₁ μ₀ ≤
      ENNReal.ofReal (Real.exp (((v : ℝ) - 1) * ε₀ v)))
    (h_rev : ∀ v ∈ Finset.Icc 2 α, InformationTheory.hellingerIntegral (v : ℝ) μ₀ μ₁ ≤
      ENNReal.ofReal (Real.exp (((v : ℝ) - 1) * ε₀ v))) :
    InformationTheory.hellingerIntegral (α : ℝ)
        (ENNReal.ofReal (1 - q₁) • μ₀ + ENNReal.ofReal q₁ • μ₁) μ₀ ≤
      ENNReal.ofReal (twiceSamplingMoment α q₁ ε₀) ∧
    InformationTheory.hellingerIntegral (α : ℝ) μ₀
        (ENNReal.ofReal (1 - q₁) • μ₀ + ENNReal.ofReal q₁ • μ₁) ≤
      ENNReal.ofReal (twiceSamplingMoment α q₁ ε₀) := by
  have h₁ := hellingerIntegral_subsampled_forward_le μ₀ μ₁ hα hq₁0 hq₁1 h_fwd
  have h₂ := hellingerIntegral_subsampled_forward_le μ₁ μ₀ hα hq₁0 hq₁1 h_rev
  exact ⟨h₁, hellingerIntegral_reverse_subsampled_le_max μ₀ μ₁ hα hq₁0 hq₁1 h₁ h₂⟩

private theorem renyiDiv_le_twiceSamplingBound_of_hellinger {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℕ} (hα : 2 ≤ α)
    {q₁ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) {ε₀ : ℕ → ℝ}
    (hε₀ : ∀ v ∈ Finset.Icc 2 α, 0 ≤ ε₀ v)
    (hh : InformationTheory.hellingerIntegral (α : ℝ) μ ν ≤
      ENNReal.ofReal (twiceSamplingMoment α q₁ ε₀)) :
    InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ)) μ ν ≤
      ENNReal.ofReal (twiceSamplingBound α q₁ ε₀) := by
  have hα_gt1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  rw [renyiDiv_ofReal_le_ofReal_iff_hellingerIntegral_le hα_gt1
      (twiceSamplingBound_nonneg hα hq₁0 hq₁1 hε₀), twiceSamplingBound_def,
    mul_inv_cancel_left₀ (sub_pos.mpr hα_gt1).ne',
    Real.exp_log (twiceSamplingMoment_pos_of_one_le (by omega) hq₁0 hq₁1 ε₀)]
  exact hh

/-- **Privacy amplification under input-wise Poisson subsampling**: if `M₀` is `(v, ε₀ v)`-RDP
for all `v ∈ [2, α]`, then `inputSubsampleMech M₀ q₁` is `(α, twiceSamplingBound ...)`-RDP. -/
theorem isRenyiDP_inputSubsampleMech {X Ω : Type*} [MeasurableSpace Ω]
    (M₀ : Finset X → Measure Ω) [∀ D, IsProbabilityMeasure (M₀ D)] {α : ℕ} (hα : 2 ≤ α)
    {q₁ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) {ε₀ : ℕ → ℝ}
    (hε₀ : ∀ v ∈ Finset.Icc 2 α, 0 ≤ ε₀ v)
    (hM₀ : ∀ v ∈ Finset.Icc 2 α, IsRenyiDP M₀ (v : ℝ) (ε₀ v)) :
    IsRenyiDP (inputSubsampleMech M₀ q₁) (α : ℝ) (twiceSamplingBound α q₁ ε₀) := by
  classical
  have haux (D₀ : Finset X) (x : X) (hx : x ∉ D₀) :
      InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ))
          (inputSubsampleMech M₀ q₁ (insert x D₀)) (inputSubsampleMech M₀ q₁ D₀) ≤
        ENNReal.ofReal (twiceSamplingBound α q₁ ε₀) ∧
      InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ))
          (inputSubsampleMech M₀ q₁ D₀) (inputSubsampleMech M₀ q₁ (insert x D₀)) ≤
        ENNReal.ofReal (twiceSamplingBound α q₁ ε₀) := by
    let μ₀ : Measure Ω := inputSubsampleMech M₀ q₁ D₀
    let μ₁ : Measure Ω :=
      ∑ Y ∈ D₀.powerset, ENNReal.ofReal (poissonSubsetWeight q₁ D₀ Y) • M₀ (insert x Y)
    have hμ₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_inputSubsampleMech M₀ hq₁0 hq₁1 D₀
    have hμ₁ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_finset_sum D₀.powerset
      (poissonSubsetWeight q₁ D₀) (fun Y _ ↦ poissonSubsetWeight_nonneg hq₁0 hq₁1 D₀ Y)
      (sum_poissonSubsetWeight_powerset q₁ D₀) (fun Y ↦ M₀ (insert x Y))
    have hw_nn : ∀ Y ∈ D₀.powerset, 0 ≤ poissonSubsetWeight q₁ D₀ Y :=
      fun Y _ ↦ poissonSubsetWeight_nonneg hq₁0 hq₁1 D₀ Y
    have h_dir (fA fB : Finset X → Finset X)
        (hadj : ∀ Y ∈ D₀.powerset, IsAdjacentDataset (fA Y) (fB Y))
        (v : ℕ) (hv : v ∈ Finset.Icc 2 α) : InformationTheory.hellingerIntegral (v : ℝ)
          (∑ Y ∈ D₀.powerset, ENNReal.ofReal (poissonSubsetWeight q₁ D₀ Y) • M₀ (fA Y))
          (∑ Y ∈ D₀.powerset, ENNReal.ofReal (poissonSubsetWeight q₁ D₀ Y) • M₀ (fB Y)) ≤
        ENNReal.ofReal (Real.exp (((v : ℝ) - 1) * ε₀ v)) := by
      have hv_gt1 : (1 : ℝ) < (v : ℝ) := by
        have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1; exact_mod_cast (by omega : 1 < v)
      refine (hellingerIntegral_finset_sum_le hv_gt1 D₀.powerset
        ⟨∅, Finset.empty_mem_powerset D₀⟩ (poissonSubsetWeight q₁ D₀) hw_nn
        (sum_poissonSubsetWeight_powerset q₁ D₀) (fun Y ↦ M₀ (fA Y))
        (fun Y ↦ M₀ (fB Y))).trans ?_
      refine (Finset.sum_le_sum fun Y hY ↦ mul_le_mul_of_nonneg_left
        ((renyiDiv_ofReal_le_ofReal_iff_hellingerIntegral_le hv_gt1 (hε₀ v hv)).mp
          ((hM₀ v hv).renyiDiv_le (hadj Y hY))) zero_le).trans_eq ?_
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hw_nn,
        sum_poissonSubsetWeight_powerset, ENNReal.ofReal_one, one_mul]
    have hadj_ins : ∀ Y ∈ D₀.powerset, IsAdjacentDataset (insert x Y) Y := fun Y hY ↦
      isAdjacentDataset_insert_of_notMem fun h ↦ hx (Finset.mem_powerset.mp hY h)
    have h_pair := hellingerIntegral_subsampled_le μ₀ μ₁ hα hq₁0 hq₁1
      (fun v hv ↦ by simpa [μ₀, inputSubsampleMech_def] using h_dir (insert x) id hadj_ins v hv)
      (fun v hv ↦ by
        simpa [μ₀, inputSubsampleMech_def] using
          h_dir id (insert x) (fun Y hY ↦ (hadj_ins Y hY).symm) v hv)
    have _ : IsProbabilityMeasure (ENNReal.ofReal (1 - q₁) • μ₀ + ENNReal.ofReal q₁ • μ₁) := by
      rw [← inputSubsampleMech_insert_eq M₀ hq₁0 hq₁1 hx]
      exact isProbabilityMeasure_inputSubsampleMech M₀ hq₁0 hq₁1 (insert x D₀)
    rw [inputSubsampleMech_insert_eq M₀ hq₁0 hq₁1 hx]
    exact ⟨renyiDiv_le_twiceSamplingBound_of_hellinger hα hq₁0 hq₁1 hε₀ h_pair.1,
      renyiDiv_le_twiceSamplingBound_of_hellinger hα hq₁0 hq₁1 hε₀ h_pair.2⟩
  rw [isRenyiDP_iff]; refine ⟨by exact_mod_cast (by omega : 1 < α), fun D D' hD ↦ ?_⟩
  rcases isAdjacentDataset_iff.mp hD with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [(haux D' x hx).1, (haux D x hx).2]

private theorem coordSamplingBound_nonneg_of_nonneg {v : ℕ} (hv : 2 ≤ v) {d₀ q₂ : ℝ}
    (hd₀ : 0 ≤ d₀) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (σ c_inf : ℝ) :
    0 ≤ coordSamplingBound v d₀ q₂ σ c_inf := by
  rw [coordSamplingBound_eq_mul_rdp]
  exact mul_nonneg hd₀ (subsampledGaussianRDP_nonneg hv hq₂0 hq₂1 σ c_inf)

/-- Privacy amplification of `twiceSamplingMech` under mixed `ℓ_∞ ∩ ℓ_p` sensitivity. -/
theorem isRenyiDP_twiceSamplingMech {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α) {q₁ q₂ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {v : ℝ≥0} (hv : v ≠ 0)
    {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) {p c_p c_inf : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hc_inf : 0 < c_inf) (hc_p : 0 < c_p) (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p)
    (g : X → Fin d → ℝ) (hg : ∀ x, g x ∈ lpLinfSensitivitySet p c_p c_inf) :
    IsRenyiDP (twiceSamplingMech g q₁ q₂ v) (α : ℝ)
      (twiceSamplingCoordBound α (d₀ : ℝ) q₁ q₂ σ c_inf) := by
  let _ (D : Finset X) := isProbabilityMeasure_coordSamplingMech g hq₂0 hq₂1 v D
  rw [twiceSamplingCoordBound_def]
  exact isRenyiDP_inputSubsampleMech (coordSamplingMech g q₂ v) hα hq₁0 hq₁1
    (fun w hw ↦ coordSamplingBound_nonneg_of_nonneg (Finset.mem_Icc.mp hw).1
      (Nat.cast_nonneg d₀) hq₂0 hq₂1 σ c_inf)
    (fun w hw ↦ isRenyiDP_coordSamplingMech (Finset.mem_Icc.mp hw).1 hq₂0 hq₂1 hv hσ hp0 hp2
      hc_inf hc_p hrel g hg)

/-- General `(q₁, q₂)`-twice sampling RDP bound without integrality on `(c_p / c_∞)^p`. -/
theorem isRenyiDP_twiceSamplingMech_general {X : Type*} {d α : ℕ} (hα : 2 ≤ α) {q₁ q₂ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {v : ℝ≥0} (hv : v ≠ 0)
    {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) {p c_p c_inf : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hc_inf : 0 < c_inf) (hc_p : 0 ≤ c_p) (g : X → Fin d → ℝ)
    (hg : ∀ x, g x ∈ lpLinfSensitivitySet p c_p c_inf) : IsRenyiDP (twiceSamplingMech g q₁ q₂ v)
      (α : ℝ) (twiceSamplingBound α q₁
        (fun w ↦ coordSamplingBound w ((c_p / c_inf) ^ p) q₂ σ c_inf)) := by
  let _ (D : Finset X) := isProbabilityMeasure_coordSamplingMech g hq₂0 hq₂1 v D
  exact isRenyiDP_inputSubsampleMech (coordSamplingMech g q₂ v) hα hq₁0 hq₁1
    (fun w hw ↦ coordSamplingBound_nonneg_of_nonneg (Finset.mem_Icc.mp hw).1
      (Real.rpow_nonneg (div_nonneg hc_p hc_inf.le) p) hq₂0 hq₂1 σ c_inf)
    (fun w hw ↦ isRenyiDP_coordSamplingMech_general (Finset.mem_Icc.mp hw).1 hq₂0 hq₂1 hv hσ
      hp0 hp2 hc_inf hc_p g hg)

/-- Privacy amplification for `twiceSamplingClippedMech` when `d₀ · c_∞² = c₂²`. -/
theorem isRenyiDP_twiceSamplingMech_of_linfClip_l2Clip {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α)
    {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {v : ℝ≥0}
    (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) {c₂ c_inf : ℝ} (hc_inf : 0 < c_inf)
    (hc₂ : 0 < c₂) (hrel : (d₀ : ℝ) * c_inf ^ 2 = c₂ ^ 2) (g : X → Fin d → ℝ) :
    IsRenyiDP (twiceSamplingClippedMech g c₂ c_inf q₁ q₂ v) (α : ℝ)
      (twiceSamplingCoordBound α (d₀ : ℝ) q₁ q₂ σ c_inf) :=
  isRenyiDP_twiceSamplingMech hα hq₁0 hq₁1 hq₂0 hq₂1 hv hσ zero_lt_two le_rfl hc_inf hc₂
    (by simpa [Real.rpow_two] using hrel) _
    fun x ↦ linfClip_l2Clip_mem_lpLinfSensitivitySet hc₂.le hc_inf.le (g x)

/-- Monotonic upper-bound form of twice-sampling RDP for `ε ≥ twiceSamplingCoordBound ...`. -/
theorem isRenyiDP_twiceSamplingMech_of_le {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α) {q₁ q₂ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {v : ℝ≥0} (hv : v ≠ 0)
    {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) {p c_p c_inf : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hc_inf : 0 < c_inf) (hc_p : 0 < c_p) (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p)
    (g : X → Fin d → ℝ) (hg : ∀ x, g x ∈ lpLinfSensitivitySet p c_p c_inf) {ε : ℝ}
    (hε : twiceSamplingCoordBound α (d₀ : ℝ) q₁ q₂ σ c_inf ≤ ε) :
    IsRenyiDP (twiceSamplingMech g q₁ q₂ v) (α : ℝ) ε :=
  (isRenyiDP_twiceSamplingMech hα hq₁0 hq₁1 hq₂0 hq₂1
    hv hσ hp0 hp2 hc_inf hc_p hrel g hg).mono hε

/-- When `1 ≤ d₀`, `(q₁ * q₂)`-coordinate sampling satisfies `(q₁, q₂)`-twice sampling RDP. -/
theorem isRenyiDP_coordSamplingMech_mul_le_twiceSampling {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α)
    (hd₀ : 1 ≤ d₀) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) {p c_p c_inf : ℝ} (hp0 : 0 < p)
    (hp2 : p ≤ 2) (hc_inf : 0 < c_inf) (hc_p : 0 < c_p) (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p)
    (g : X → Fin d → ℝ) (hg : ∀ x, g x ∈ lpLinfSensitivitySet p c_p c_inf) :
    IsRenyiDP (coordSamplingMech g (q₁ * q₂) v) (α : ℝ)
      (twiceSamplingCoordBound α (d₀ : ℝ) q₁ q₂ σ c_inf) :=
  (isRenyiDP_coordSamplingMech hα (mul_nonneg hq₁0 hq₂0) (by nlinarith) hv hσ hp0 hp2
    hc_inf hc_p hrel g hg).mono (coordSamplingBound_mul_le_twiceSamplingCoordBound hα
      (by exact_mod_cast hd₀ : (1 : ℝ) ≤ (d₀ : ℝ)) hq₁0 hq₁1 hq₂0 hq₂1 σ c_inf)

/-- Conversion of the `(α, twiceSamplingCoordBound ...)`-RDP guarantee to `(ε', δ)`-DP. -/
theorem isApproxDP_twiceSamplingMech {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α) {q₁ q₂ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {v : ℝ≥0} (hv : v ≠ 0)
    {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) {p c_p c_inf : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hc_inf : 0 < c_inf) (hc_p : 0 < c_p) (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p)
    (g : X → Fin d → ℝ) (hg : ∀ x, g x ∈ lpLinfSensitivitySet p c_p c_inf) {δ : ℝ} (hδ : 0 < δ) :
    IsApproxDP (twiceSamplingMech g q₁ q₂ v)
      (twiceSamplingCoordBound α (d₀ : ℝ) q₁ q₂ σ c_inf - Real.log δ / ((α : ℝ) - 1)) δ := by
  let _ (D : Finset X) := isProbabilityMeasure_twiceSamplingMech g hq₁0 hq₁1 hq₂0 hq₂1 v D
  have hε_nn : 0 ≤ twiceSamplingCoordBound α (d₀ : ℝ) q₁ q₂ σ c_inf := by
    rw [twiceSamplingCoordBound_def]
    exact twiceSamplingBound_nonneg hα hq₁0 hq₁1 fun w hw ↦
      coordSamplingBound_nonneg_of_nonneg (Finset.mem_Icc.mp hw).1 (Nat.cast_nonneg d₀)
        hq₂0 hq₂1 σ c_inf
  exact (isRenyiDP_twiceSamplingMech hα hq₁0 hq₁1 hq₂0 hq₂1 hv hσ hp0 hp2 hc_inf hc_p
    hrel g hg).isApproxDP hε_nn hδ

/-! ### Part 3: Anisotropic Coordinate Sampling, Hybrid Clipping, and Basis Completion -/

/-- Anisotropic coordinate-wise `q`-Poisson Gaussian mechanism, variances `v : Fin d → ℝ≥0`. -/
def anisoCoordSamplingMech {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (q : ℝ) (v : Fin d → ℝ≥0)
    (D : Finset X) : Measure (Fin d → ℝ) :=
  Measure.pi (fun l ↦ coordMarginalMech (fun x ↦ g x l) q (v l) D)
/-- Definitional unfolding of `anisoCoordSamplingMech`. -/
theorem anisoCoordSamplingMech_def {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (q : ℝ)
    (v : Fin d → ℝ≥0) (D : Finset X) : anisoCoordSamplingMech g q v D =
      Measure.pi (fun l ↦ coordMarginalMech (fun x ↦ g x l) q (v l) D) := by rfl

/-- On constant variance `fun _ ↦ v₀`, `anisoCoordSamplingMech` equals `coordSamplingMech`. -/
theorem anisoCoordSamplingMech_const {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (q : ℝ)
    (v₀ : ℝ≥0) (D : Finset X) :
    anisoCoordSamplingMech g q (fun _ ↦ v₀) D = coordSamplingMech g q v₀ D := by
  rw [anisoCoordSamplingMech_def, coordSamplingMech_def]

/-- For `q ∈ [0, 1]`, `anisoCoordSamplingMech g q v D` is a probability measure. -/
theorem isProbabilityMeasure_anisoCoordSamplingMech {X : Type*} {d : ℕ} (g : X → Fin d → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : Fin d → ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (anisoCoordSamplingMech g q v D) := by
  let _ (l : Fin d) := isProbabilityMeasure_coordMarginalMech (fun x ↦ g x l) hq0 hq1 (v l) D
  rw [anisoCoordSamplingMech_def]; infer_instance

/-- On `∅`, `anisoCoordSamplingMech g q v ∅` is `Measure.pi (fun l ↦ gaussianReal 0 (v l))`. -/
@[simp] theorem anisoCoordSamplingMech_empty {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (q : ℝ)
    (v : Fin d → ℝ≥0) :
    anisoCoordSamplingMech g q v ∅ = Measure.pi (fun l ↦ gaussianReal 0 (v l)) := by
  rw [anisoCoordSamplingMech_def]; congr 1; funext l; rw [coordMarginalMech_def]
  simp [poissonSubsetWeight_def]

/-- Pairwise Rényi divergence bound for `anisoCoordSamplingMech g q v` on adjacent datasets. -/
theorem renyiDiv_anisoCoordSamplingMech_le_sum {X : Type*} {d α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : Fin d → ℝ≥0} (hv : ∀ l : Fin d, v l ≠ 0)
    {σ : Fin d → ℝ} (hσ : ∀ l : Fin d, (v l : ℝ) = (σ l) ^ 2) (g : X → Fin d → ℝ)
    {D D' : Finset X} (hD : IsAdjacentDataset D D') :
    ∃ x : X, ((x ∈ D ∧ x ∉ D') ∨ (x ∈ D' ∧ x ∉ D)) ∧
      InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ))
          (anisoCoordSamplingMech g q v D) (anisoCoordSamplingMech g q v D') ≤
        ENNReal.ofReal (∑ l : Fin d, subsampledGaussianRDP α q (σ l) (g x l)) := by
  classical
  have hα_ne : ENNReal.ofReal (α : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by exact_mod_cast (by omega : 0 < α))).ne'
  let _ (l : Fin d) := isProbabilityMeasure_coordMarginalMech (fun y ↦ g y l) hq0 hq1 (v l) D
  let _ (l : Fin d) := isProbabilityMeasure_coordMarginalMech (fun y ↦ g y l) hq0 hq1 (v l) D'
  rcases isAdjacentDataset_iff.mp hD with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    [refine ⟨x, Or.inl ⟨Finset.mem_insert_self x D', hx⟩, ?_⟩;
     refine ⟨x, Or.inr ⟨Finset.mem_insert_self x D, hx⟩, ?_⟩] <;>
    · rw [anisoCoordSamplingMech_def, anisoCoordSamplingMech_def,
        InformationTheory.renyiDiv_pi _ _ hα_ne, ENNReal.ofReal_sum_of_nonneg fun l _ ↦
          subsampledGaussianRDP_nonneg hα hq0 hq1 (σ l) (g x l)]
      refine Finset.sum_le_sum fun l _ ↦ by
        first
        | exact (renyiDiv_coordMarginalMech_le (fun y ↦ g y l) hα hq0 hq1 (hv l) (hσ l) hx).1
        | exact (renyiDiv_coordMarginalMech_le (fun y ↦ g y l) hα hq0 hq1 (hv l) (hσ l) hx).2

/-- RDP of `anisoCoordSamplingMech g q v` from a uniform bound `ε` on per-sample loss. -/
theorem isRenyiDP_anisoCoordSamplingMech_of_loss_le {X : Type*} {d α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : Fin d → ℝ≥0} (hv : ∀ l : Fin d, v l ≠ 0)
    {σ : Fin d → ℝ} (hσ : ∀ l : Fin d, (v l : ℝ) = (σ l) ^ 2) (g : X → Fin d → ℝ)
    {ε : ℝ} (hε : ∀ x, ∑ l : Fin d, subsampledGaussianRDP α q (σ l) (g x l) ≤ ε) :
    IsRenyiDP (anisoCoordSamplingMech g q v) (α : ℝ) ε := by
  rw [isRenyiDP_iff]; refine ⟨by exact_mod_cast (by omega : 1 < α), fun D D' hD ↦ ?_⟩
  obtain ⟨x, _, hdiv⟩ := renyiDiv_anisoCoordSamplingMech_le_sum hα hq0 hq1 hv hσ g hD
  exact hdiv.trans (ENNReal.ofReal_le_ofReal (hε x))

/-- Orthogonal projection of `v` onto the `j`-th subspace `{U l | l ∈ blockIndices}`. -/
def blockProj {d m : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (j : Fin m) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ∑ l ∈ blockIndices blockOf j, ⟪v, U l⟫ • U l
/-- Definitional unfolding of `blockProj`. -/
theorem blockProj_def {d m : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (j : Fin m) (v : EuclideanSpace ℝ (Fin d)) :
    blockProj U blockOf j v = ∑ l ∈ blockIndices blockOf j, ⟪v, U l⟫ • U l := by rfl

/-- Inner product of `blockProj U blockOf j v` against a basis vector `U l`. -/
@[simp] theorem inner_blockProj_basis {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (j : Fin m) (v : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    ⟪blockProj U blockOf j v, U l⟫ = if blockOf l = j then ⟪v, U l⟫ else 0 := by
  rw [blockProj_def, sum_inner]
  simp_rw [show ∀ k : Fin d, ⟪⟪v, U k⟫ • U k, U l⟫ = if k = l then ⟪v, U l⟫ else 0 from
    fun k ↦ by by_cases hkl : k = l <;>
      simp [real_inner_smul_left, orthonormal_iff_ite.mp U.orthonormal, hkl],
    Finset.sum_ite_eq', mem_blockIndices_iff]

/-- Squared Euclidean norm of `blockProj U blockOf j v`. -/
theorem norm_sq_blockProj {d m : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (j : Fin m) (v : EuclideanSpace ℝ (Fin d)) :
    ‖blockProj U blockOf j v‖ ^ 2 = ∑ l ∈ blockIndices blockOf j, ⟪v, U l⟫ ^ 2 := by
  have hp : ‖blockProj U blockOf j v‖ ^ 2 = ∑ l : Fin d, ⟪blockProj U blockOf j v, U l⟫ ^ 2 := by
    simpa only [sq, real_inner_comm (blockProj U blockOf j v), real_inner_self_eq_norm_sq] using
      (U.sum_inner_mul_inner (blockProj U blockOf j v) (blockProj U blockOf j v)).symm
  rw [hp]
  simp_rw [show ∀ l : Fin d, ⟪blockProj U blockOf j v, U l⟫ ^ 2 =
      if l ∈ blockIndices blockOf j then ⟪v, U l⟫ ^ 2 else 0 from fun l ↦ by
    simp only [inner_blockProj_basis, mem_blockIndices_iff]; split_ifs <;> simp,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Reconstruction of a vector in `EuclideanSpace ℝ (Fin d)` from `U`-coordinates `c`. -/
def reconstructBasis {d : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := ∑ l : Fin d, c l • U l
/-- Definitional unfolding of `reconstructBasis`. -/
theorem reconstructBasis_def {d : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : Fin d → ℝ) : reconstructBasis U c = ∑ l : Fin d, c l • U l := by rfl
/-- Continuity of `reconstructBasis U`. -/
theorem continuous_reconstructBasis {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Continuous (reconstructBasis U) := by
  rw [funext (reconstructBasis_def U)]; fun_prop
/-- Measurability of `reconstructBasis U`. -/
theorem measurable_reconstructBasis {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Measurable (reconstructBasis U) := (continuous_reconstructBasis U).measurable

/-- Coordinate extraction along `U l` recovers `c l` from `reconstructBasis U c`. -/
@[simp] theorem inner_reconstructBasis_basis {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : Fin d → ℝ) (l : Fin d) :
    ⟪reconstructBasis U c, U l⟫ = c l := by
  rw [reconstructBasis_def, sum_inner]
  simp [show ∀ k : Fin d, ⟪c k • U k, U l⟫ = if k = l then c l else 0 from fun k ↦ by
    by_cases hkl : k = l <;>
      simp [real_inner_smul_left, orthonormal_iff_ite.mp U.orthonormal, hkl]]

/-- Parseval identity for `reconstructBasis U c`. -/
theorem norm_sq_reconstructBasis {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : Fin d → ℝ) :
    ‖reconstructBasis U c‖ ^ 2 = ∑ l : Fin d, (c l) ^ 2 := by
  have hp : ‖reconstructBasis U c‖ ^ 2 = ∑ l : Fin d, ⟪reconstructBasis U c, U l⟫ ^ 2 := by
    simpa [sq, real_inner_comm (reconstructBasis U c), real_inner_self_eq_norm_sq] using
      (U.sum_inner_mul_inner (reconstructBasis U c) (reconstructBasis U c)).symm
  simp_rw [hp, inner_reconstructBasis_basis]

/-- Expanding any vector `v` along `U` and reconstructing recovers `v`. -/
@[simp] theorem reconstructBasis_inner {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    reconstructBasis U (fun l ↦ ⟪v, U l⟫) = v := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [reconstructBasis_def, sum_inner]; simp_rw [real_inner_smul_left]
  exact U.sum_inner_mul_inner v y

/-- Per-sample hybrid clipping operator: block-wise `ℓ_2`-clipping (`c₂ j`) then coordinate-wise
`ℓ_∞`-clipping (`c_inf j`) in basis `U`. -/
def hybridClip {d m : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ c_inf : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  reconstructBasis U fun l ↦ linfClip (c_inf (blockOf l))
    (fun k ↦ ⟪l2Clip (c₂ (blockOf k)) (blockProj U blockOf (blockOf k) v), U k⟫) l
/-- Definitional unfolding of `hybridClip`. -/
theorem hybridClip_def {d m : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ c_inf : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    hybridClip U blockOf c₂ c_inf v = reconstructBasis U fun l ↦ linfClip (c_inf (blockOf l))
      (fun k ↦ ⟪l2Clip (c₂ (blockOf k)) (blockProj U blockOf (blockOf k) v), U k⟫) l := by rfl

/-- Basis coordinate `U l` of `hybridClip U blockOf c₂ c_inf v`. -/
@[simp] theorem inner_hybridClip_basis {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (c₂ c_inf : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    ⟪hybridClip U blockOf c₂ c_inf v, U l⟫ = linfClip (c_inf (blockOf l))
      (fun k ↦ ⟪l2Clip (c₂ (blockOf k)) (blockProj U blockOf (blockOf k) v), U k⟫) l := by
  rw [hybridClip_def, inner_reconstructBasis_basis]

/-- For `c₂ ≥ 0` and `c_inf ≥ 0`, `hybridClip U blockOf c₂ c_inf v` lies in
`hybridL2LinfSensitivitySet U blockOf c₂ c_inf`. -/
theorem hybridClip_mem_hybridL2LinfSensitivitySet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    {c₂ c_inf : Fin m → ℝ} (hc₂ : ∀ j : Fin m, 0 ≤ c₂ j) (hc_inf : ∀ j : Fin m, 0 ≤ c_inf j)
    (v : EuclideanSpace ℝ (Fin d)) :
    hybridClip U blockOf c₂ c_inf v ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf := by
  rw [mem_hybridL2LinfSensitivitySet_iff]; intro j; refine ⟨?_, fun l hl ↦ ?_⟩
  · let u : EuclideanSpace ℝ (Fin d) := l2Clip (c₂ j) (blockProj U blockOf j v)
    calc ∑ l ∈ blockIndices blockOf j, ⟪hybridClip U blockOf c₂ c_inf v, U l⟫ ^ 2
        ≤ ∑ l ∈ blockIndices blockOf j, ⟪u, U l⟫ ^ 2 := Finset.sum_le_sum fun l hl ↦ by
          rw [inner_hybridClip_basis, mem_blockIndices_iff.mp hl]
          exact sq_le_sq.mpr ((abs_linfClip_apply_le_abs (hc_inf j) _ l).trans_eq
            (by dsimp only [u]; rw [mem_blockIndices_iff.mp hl]))
      _ ≤ ∑ l : Fin d, ⟪u, U l⟫ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ‖u‖ ^ 2 := by
          simpa [sq, real_inner_comm u, real_inner_self_eq_norm_sq] using
            U.sum_inner_mul_inner u u
      _ ≤ (c₂ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) (norm_l2Clip_le (hc₂ j) _) 2
  · rw [inner_hybridClip_basis, mem_blockIndices_iff.mp hl]
    exact abs_linfClip_apply_le (hc_inf j) _ l

/-- Idempotence of `hybridClip` on `hybridL2LinfSensitivitySet U blockOf c₂ c_inf`. -/
theorem hybridClip_eq_self_of_mem {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    {c₂ c_inf : Fin m → ℝ} (hc₂ : ∀ j : Fin m, 0 ≤ c₂ j)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf) :
    hybridClip U blockOf c₂ c_inf v = v := by
  rw [mem_hybridL2LinfSensitivitySet_iff] at hv; rw [hybridClip_def]
  have hcoord : (fun l : Fin d ↦ linfClip (c_inf (blockOf l))
      (fun k ↦ ⟪l2Clip (c₂ (blockOf k)) (blockProj U blockOf (blockOf k) v), U k⟫) l) =
      fun l ↦ ⟪v, U l⟫ := by
    ext l
    have hnorm : ‖blockProj U blockOf (blockOf l) v‖ ≤ c₂ (blockOf l) := by
      have h := Real.sqrt_le_sqrt ((norm_sq_blockProj U blockOf (blockOf l) v).trans_le
        (hv (blockOf l)).1)
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (hc₂ (blockOf l))] at h
    rw [linfClip_apply, show ⟪l2Clip (c₂ (blockOf l)) (blockProj U blockOf (blockOf l) v),
        U l⟫ = ⟪v, U l⟫ from by simp [l2Clip_of_norm_le hnorm], ← linfClip_apply,
      linfClip_apply_of_abs_le ((hv (blockOf l)).2 l (mem_blockIndices_iff.mpr rfl))]
  rw [hcoord, reconstructBasis_inner]

/-- Coordinate-space `(q₁, q₂)`-hybrid twice-sampling mechanism in orthonormal basis `U`. -/
def hybridTwiceSamplingCoordMech {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (q₁ q₂ : ℝ) (v_blk : Fin m → ℝ≥0) (D : Finset X) :
    Measure (Fin d → ℝ) := inputSubsampleMech
  (anisoCoordSamplingMech (fun x l ↦ ⟪g x, U l⟫) q₂ (fun l ↦ v_blk (blockOf l))) q₁ D
/-- Definitional unfolding of `hybridTwiceSamplingCoordMech`. -/
theorem hybridTwiceSamplingCoordMech_def {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (q₁ q₂ : ℝ) (v_blk : Fin m → ℝ≥0) (D : Finset X) :
    hybridTwiceSamplingCoordMech U blockOf g q₁ q₂ v_blk D = inputSubsampleMech
      (anisoCoordSamplingMech (fun x l ↦ ⟪g x, U l⟫) q₂ (fun l ↦ v_blk (blockOf l))) q₁ D := by
  rfl

/-- For `q₁, q₂ ∈ [0, 1]`, `hybridTwiceSamplingCoordMech` is a probability measure. -/
theorem isProbabilityMeasure_hybridTwiceSamplingCoordMech {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (v_blk : Fin m → ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (hybridTwiceSamplingCoordMech U blockOf g q₁ q₂ v_blk D) := by
  let _ (I : Finset X) := isProbabilityMeasure_anisoCoordSamplingMech
    (fun x l ↦ ⟪g x, U l⟫) hq₂0 hq₂1 (fun l ↦ v_blk (blockOf l)) I
  exact isProbabilityMeasure_inputSubsampleMech _ hq₁0 hq₁1 D

/-- Ambient-space `(q₁, q₂)`-hybrid twice-sampling mechanism along `reconstructBasis U`. -/
def hybridTwiceSamplingMech {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (q₁ q₂ : ℝ) (v_blk : Fin m → ℝ≥0) (D : Finset X) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (hybridTwiceSamplingCoordMech U blockOf g q₁ q₂ v_blk D).map (reconstructBasis U)
/-- Definitional unfolding of `hybridTwiceSamplingMech`. -/
theorem hybridTwiceSamplingMech_def {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (q₁ q₂ : ℝ) (v_blk : Fin m → ℝ≥0) (D : Finset X) :
    hybridTwiceSamplingMech U blockOf g q₁ q₂ v_blk D =
      (hybridTwiceSamplingCoordMech U blockOf g q₁ q₂ v_blk D).map (reconstructBasis U) := by rfl

/-- For `q₁, q₂ ∈ [0, 1]`, `hybridTwiceSamplingMech` is a probability measure. -/
theorem isProbabilityMeasure_hybridTwiceSamplingMech {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (v_blk : Fin m → ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (hybridTwiceSamplingMech U blockOf g q₁ q₂ v_blk D) := by
  let _ := isProbabilityMeasure_hybridTwiceSamplingCoordMech
    U blockOf g hq₁0 hq₁1 hq₂0 hq₂1 v_blk D
  rw [hybridTwiceSamplingMech_def]; infer_instance

/-- Hybrid clipping combined with `(q₁, q₂)`-twice Poisson sampling. -/
def hybridTwiceSamplingClippedMech {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (c₂ c_inf : Fin m → ℝ) (q₁ q₂ : ℝ)
    (v_blk : Fin m → ℝ≥0) (D : Finset X) : Measure (EuclideanSpace ℝ (Fin d)) :=
  hybridTwiceSamplingMech U blockOf (fun x ↦ hybridClip U blockOf c₂ c_inf (g x)) q₁ q₂ v_blk D
/-- Definitional unfolding of `hybridTwiceSamplingClippedMech`. -/
theorem hybridTwiceSamplingClippedMech_def {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (c₂ c_inf : Fin m → ℝ) (q₁ q₂ : ℝ)
    (v_blk : Fin m → ℝ≥0) (D : Finset X) :
    hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂ v_blk D = hybridTwiceSamplingMech U
      blockOf (fun x ↦ hybridClip U blockOf c₂ c_inf (g x)) q₁ q₂ v_blk D := by rfl

/-- For `q₁, q₂ ∈ [0, 1]`, `hybridTwiceSamplingClippedMech` is a probability measure. -/
theorem isProbabilityMeasure_hybridTwiceSamplingClippedMech {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (c₂ c_inf : Fin m → ℝ) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁)
    (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (v_blk : Fin m → ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂ v_blk D) :=
  isProbabilityMeasure_hybridTwiceSamplingMech U blockOf _ hq₁0 hq₁1 hq₂0 hq₂1 v_blk D

/-- Anisotropic coordinate-wise `q₂`-Poisson sampling RDP over `hybridL2LinfSensitivitySet`. -/
theorem isRenyiDP_anisoCoordSamplingMech_hybrid {X : Type*} {d m v : ℕ} (hv : 2 ≤ v)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) {q₂ : ℝ} (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    {v_blk : Fin m → ℝ≥0} (hv_blk : ∀ j : Fin m, v_blk j ≠ 0) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, (v_blk j : ℝ) = (σ j) ^ 2) {d₀ c₂ c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j)
    (hg : ∀ x, g x ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf) : IsRenyiDP
      (anisoCoordSamplingMech (fun x l ↦ ⟪g x, U l⟫) q₂ (fun l ↦ v_blk (blockOf l)))
      (v : ℝ) (hybridCoordSamplingBound v q₂ d₀ c_inf σ) := by
  refine isRenyiDP_anisoCoordSamplingMech_of_loss_le hv hq₂0 hq₂1 (fun l ↦ hv_blk (blockOf l))
    (fun l ↦ hσ (blockOf l)) (fun x l ↦ ⟪g x, U l⟫) fun x ↦ ?_
  rw [← hybridCoordSamplingLoss_eq_sum_fin U blockOf v q₂ σ (g x)]
  exact hybridCoordSamplingLoss_le_hybridCoordSamplingBound hv U blockOf hq₂0 hq₂1 σ
    hc_inf hd₀ hc_rel (hg x)

/-- Coordinate-space RDP of `hybridTwiceSamplingCoordMech` over `hybridL2LinfSensitivitySet`. -/
theorem isRenyiDP_hybridTwiceSamplingCoordMech {X : Type*} {d m α : ℕ} (hα : 2 ≤ α)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {v_blk : Fin m → ℝ≥0} (hv_blk : ∀ j : Fin m, v_blk j ≠ 0)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, (v_blk j : ℝ) = (σ j) ^ 2) {d₀ c₂ c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j)
    (hg : ∀ x, g x ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf) : IsRenyiDP
      (hybridTwiceSamplingCoordMech U blockOf g q₁ q₂ v_blk) (α : ℝ)
      (hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ) := by
  let _ (D : Finset X) := isProbabilityMeasure_anisoCoordSamplingMech
    (fun x l ↦ ⟪g x, U l⟫) hq₂0 hq₂1 (fun l ↦ v_blk (blockOf l)) D
  rw [hybridTwiceSamplingBound_def]
  exact isRenyiDP_inputSubsampleMech _ hα hq₁0 hq₁1
    (fun w hw ↦ hybridCoordSamplingBound_nonneg (Finset.mem_Icc.mp hw).1 hq₂0 hq₂1 hd₀ c_inf σ)
    (fun w hw ↦ isRenyiDP_anisoCoordSamplingMech_hybrid (Finset.mem_Icc.mp hw).1
      U blockOf g hq₂0 hq₂1 hv_blk hσ hc_inf hd₀ hc_rel hg)

/-- Measure-level RDP for `hybridTwiceSamplingMech` over `hybridL2LinfSensitivitySet`. -/
theorem isRenyiDP_hybridTwiceSamplingMech {X : Type*} {d m α : ℕ} (hα : 2 ≤ α)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {v_blk : Fin m → ℝ≥0} (hv_blk : ∀ j : Fin m, v_blk j ≠ 0)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, (v_blk j : ℝ) = (σ j) ^ 2) {d₀ c₂ c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j)
    (hg : ∀ x, g x ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf) : IsRenyiDP
      (hybridTwiceSamplingMech U blockOf g q₁ q₂ v_blk) (α : ℝ)
      (hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ) := by
  let _ (D : Finset X) := isProbabilityMeasure_hybridTwiceSamplingCoordMech
    U blockOf g hq₁0 hq₁1 hq₂0 hq₂1 v_blk D
  exact (isRenyiDP_hybridTwiceSamplingCoordMech hα U blockOf g hq₁0 hq₁1 hq₂0 hq₂1
    hv_blk hσ hc_inf hd₀ hc_rel hg).map (measurable_reconstructBasis U)

/-- Unconditional RDP of `hybridTwiceSamplingClippedMech` for any `g`. -/
theorem isRenyiDP_hybridTwiceSamplingClippedMech {X : Type*} {d m α : ℕ} (hα : 2 ≤ α)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {v_blk : Fin m → ℝ≥0} (hv_blk : ∀ j : Fin m, v_blk j ≠ 0)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, (v_blk j : ℝ) = (σ j) ^ 2) {d₀ c₂ c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j) : IsRenyiDP
      (hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂ v_blk) (α : ℝ)
      (hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ) :=
  isRenyiDP_hybridTwiceSamplingMech hα U blockOf _ hq₁0 hq₁1 hq₂0 hq₂1 hv_blk hσ hc_inf hd₀
    hc_rel fun x ↦ hybridClip_mem_hybridL2LinfSensitivitySet U blockOf
      (fun j ↦ hc_rel j ▸ mul_nonneg (Real.sqrt_nonneg _) (hc_inf j).le)
      (fun j ↦ (hc_inf j).le) (g x)

/-- On `∅`, `hybridTwiceSamplingMech` equals centered anisotropic basis Gaussian noise. -/
@[simp] theorem hybridTwiceSamplingMech_empty {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (q₁ q₂ : ℝ) (v_blk : Fin m → ℝ≥0) :
    hybridTwiceSamplingMech U blockOf g q₁ q₂ v_blk ∅ = (Measure.pi fun l : Fin d ↦
      gaussianReal 0 (v_blk (blockOf l))).map (reconstructBasis U) := by
  simp [hybridTwiceSamplingMech, hybridTwiceSamplingCoordMech]

/-- Expected squared norm of centered anisotropic basis noise equals `hybridTotalVariance`. -/
theorem integral_norm_sq_hybridNoise_eq_hybridTotalVariance {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    {v_blk : Fin m → ℝ≥0} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, (v_blk j : ℝ) = (σ j) ^ 2) :
    ∫ z, ‖z‖ ^ 2 ∂((Measure.pi fun l : Fin d ↦
      gaussianReal 0 (v_blk (blockOf l))).map (reconstructBasis U)) =
      hybridTotalVariance blockOf σ := by
  let μ : Fin d → Measure ℝ := fun l ↦ gaussianReal 0 (v_blk (blockOf l))
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 := by fun_prop
  rw [integral_map (measurable_reconstructBasis U).aemeasurable hcont.aestronglyMeasurable]
  simp_rw [norm_sq_reconstructBasis]
  rw [integral_finsetSum _ fun l _ ↦ integrable_comp_eval (μ := μ) (i := l)
    (f := fun y : ℝ ↦ y ^ 2) ((memLp_id_gaussianReal 2).integrable_sq)]
  have hcoord (l : Fin d) : ∫ c : Fin d → ℝ, (c l) ^ 2 ∂(Measure.pi μ) =
      (σ (blockOf l)) ^ 2 := by
    rw [integral_comp_eval (μ := μ) (i := l) (f := fun y : ℝ ↦ y ^ 2)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    dsimp only [μ]
    rw [← hσ (blockOf l), ← variance_fun_id_gaussianReal (μ := 0) (v := v_blk (blockOf l)),
      variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]; simp
  simp_rw [hcoord]; exact sum_sigma_blockOf_sq_eq_hybridTotalVariance blockOf σ

/-- Expected squared norm of `hybridTwiceSamplingMech ... ∅` is `hybridTotalVariance`. -/
theorem integral_norm_sq_hybridTwiceSamplingMech_empty {X : Type*} {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (g : X → EuclideanSpace ℝ (Fin d)) (q₁ q₂ : ℝ) {v_blk : Fin m → ℝ≥0} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, (v_blk j : ℝ) = (σ j) ^ 2) :
    ∫ z, ‖z‖ ^ 2 ∂(hybridTwiceSamplingMech U blockOf g q₁ q₂ v_blk ∅) =
      hybridTotalVariance blockOf σ :=
  (hybridTwiceSamplingMech_empty U blockOf g q₁ q₂ v_blk).symm ▸
    integral_norm_sq_hybridNoise_eq_hybridTotalVariance U blockOf hσ

/-- Basis-completion bridge: orthonormal `U_sub : Matrix (Fin d) (Fin k) ℝ` (`k ≤ d`)
extends to `U` with `(α, hybridTwiceSamplingBound ...)`-RDP and `hybridTotalVariance`. -/
theorem isRenyiDP_hybridTwiceSamplingClippedMech_of_subspaceBasis {X : Type*} {d k m α : ℕ}
    (hkd : k ≤ d) {U_sub : Matrix (Fin d) (Fin k) ℝ} (hU_sub : U_subᵀ * U_sub = 1)
    (blockOf : Fin d → Fin m) (g : X → EuclideanSpace ℝ (Fin d)) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁)
    (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (hα : 2 ≤ α) {v_blk : Fin m → ℝ≥0}
    (hv_blk : ∀ j : Fin m, v_blk j ≠ 0) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, (v_blk j : ℝ) = (σ j) ^ 2) {d₀ c₂ c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j) :
    ∃ U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin k, U ⟨j.1, lt_of_lt_of_le j.2 hkd⟩ = matrixCol U_sub j) ∧
      IsRenyiDP (hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂ v_blk)
        (α : ℝ) (hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ) ∧
      (∫ z, ‖z‖ ^ 2 ∂(hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂ v_blk ∅) =
        hybridTotalVariance blockOf σ) := by
  obtain ⟨U, hU⟩ := exists_orthonormalBasis_completion hkd hU_sub
  exact ⟨U, hU, isRenyiDP_hybridTwiceSamplingClippedMech hα U blockOf g hq₁0 hq₁1 hq₂0 hq₂1
      hv_blk hσ hc_inf hd₀ hc_rel,
    integral_norm_sq_hybridTwiceSamplingMech_empty U blockOf _ q₁ q₂ hσ⟩

/-- End-to-end basis-extraction bridge: the orthonormal subspace blocks produced by
`generatingBasisMatrix` extend to a full orthonormal basis `U` on which
`hybridTwiceSamplingClippedMech` achieves `(α, hybridTwiceSamplingBound ...)`-RDP and empty-dataset
expected squared norm `hybridTotalVariance`. -/
theorem isRenyiDP_hybridTwiceSamplingClippedMech_of_generatingBasis {X : Type*} {d k n m α : ℕ}
    (Y : Matrix (Fin d) (Fin k) ℝ) (r : Fin n → ℕ) (hrd : ∑ i, r i ≤ d) {t : ℕ} (ht : 1 ≤ t)
    (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (hinit : ∀ i : Fin n, LinearIndependent ℝ
      (matrixCol ((generatingBasisResidual Y r t U₀ i.castSucc)ᵀ * U₀ i)))
    (blockOf : Fin d → Fin m) (g : X → EuclideanSpace ℝ (Fin d)) {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁)
    (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (hα : 2 ≤ α) {v_blk : Fin m → ℝ≥0}
    (hv_blk : ∀ j : Fin m, v_blk j ≠ 0) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, (v_blk j : ℝ) = (σ j) ^ 2) {d₀ c₂ c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j) :
    ∃ U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin (∑ i, r i),
        U ⟨j.1, lt_of_lt_of_le j.2 hrd⟩ = matrixCol (generatingBasisMatrix Y r t U₀) j) ∧
      IsRenyiDP (hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂ v_blk)
        (α : ℝ) (hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ) ∧
      (∫ z, ‖z‖ ^ 2 ∂(hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂ v_blk ∅) =
        hybridTotalVariance blockOf σ) :=
  isRenyiDP_hybridTwiceSamplingClippedMech_of_subspaceBasis hrd
    (generatingBasisMatrix_transpose_mul_self Y r ht U₀ hinit)
    blockOf g hq₁0 hq₁1 hq₂0 hq₂1 hα hv_blk hσ hc_inf hd₀ hc_rel

/-! ### Part 4: Constrained Noise-Variance Optimization for Hybrid Twice Sampling -/

/-- Feasible set of strictly positive per-subspace noise scales `σ : Fin m → ℝ` satisfying the
hybrid twice-sampling Rényi DP budget `ε`. -/
def hybridTwiceSamplingFeasible {m : ℕ} (α : ℕ) (q₁ q₂ : ℝ) (d₀ c_inf : Fin m → ℝ)
    (ε : ℝ) : Set (Fin m → ℝ) :=
  { σ | (∀ j : Fin m, 0 < σ j) ∧ hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ ≤ ε }

/-- Definitional unfolding of `hybridTwiceSamplingFeasible`. -/
theorem hybridTwiceSamplingFeasible_def {m : ℕ} (α : ℕ) (q₁ q₂ : ℝ) (d₀ c_inf : Fin m → ℝ)
    (ε : ℝ) :
    hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε =
      { σ | (∀ j : Fin m, 0 < σ j) ∧ hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ ≤ ε } := by
  rfl

/-- Membership characterization for `hybridTwiceSamplingFeasible`. -/
@[simp, grind =]
theorem mem_hybridTwiceSamplingFeasible_iff {m : ℕ} {α : ℕ} {q₁ q₂ : ℝ}
    {d₀ c_inf : Fin m → ℝ} {ε : ℝ} {σ : Fin m → ℝ} :
    σ ∈ hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε ↔
      (∀ j : Fin m, 0 < σ j) ∧ hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ ≤ ε := by
  rfl

private theorem tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_subsampledGaussianMoment_atTop {v : ℕ} (hv : 2 ≤ v) (q₂ c : ℝ) :
    Tendsto (fun s : ℝ ↦ subsampledGaussianMoment v q₂ s c) atTop (nhds 1) := by
  have hfun : (fun s : ℝ ↦ subsampledGaussianMoment v q₂ s c) = fun s : ℝ ↦
      1 + ∑ l ∈ Finset.Icc 2 v, (Nat.choose v l : ℝ) * (1 - q₂) ^ (v - l) * q₂ ^ l *
        (Real.exp ((l : ℝ) * ((l : ℝ) - 1) * c ^ 2 / (2 * s ^ 2)) - 1) :=
    funext fun s ↦ subsampledGaussianMoment_eq_one_add hv q₂ s c
  rw [hfun]
  have hsum : Tendsto (fun s : ℝ ↦ ∑ l ∈ Finset.Icc 2 v,
      (Nat.choose v l : ℝ) * (1 - q₂) ^ (v - l) * q₂ ^ l *
        (Real.exp ((l : ℝ) * ((l : ℝ) - 1) * c ^ 2 / (2 * s ^ 2)) - 1)) atTop (nhds 0) := by
    simpa using tendsto_sum_finset (g := fun _ ↦ (0 : ℝ)) (Finset.Icc 2 v) fun l _ ↦ by
      have hden : Tendsto (fun s : ℝ ↦ 2 * s ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      have hdiv : Tendsto (fun s : ℝ ↦ (l : ℝ) * ((l : ℝ) - 1) * c ^ 2 / (2 * s ^ 2))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hden
      have hexp : Tendsto (fun s : ℝ ↦
          Real.exp ((l : ℝ) * ((l : ℝ) - 1) * c ^ 2 / (2 * s ^ 2)) - 1) atTop (nhds 0) := by
        simpa [Function.comp_def] using
          (Real.continuous_exp.continuousAt.tendsto.comp hdiv).sub
            (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using hexp.const_mul ((Nat.choose v l : ℝ) * (1 - q₂) ^ (v - l) * q₂ ^ l)
  simpa using tendsto_const_nhds.add hsum

private theorem tendsto_subsampledGaussianRDP_atTop {v : ℕ} (hv : 2 ≤ v) (q₂ c : ℝ) :
    Tendsto (fun s : ℝ ↦ subsampledGaussianRDP v q₂ s c) atTop (nhds 0) := by
  have hfun : (fun s : ℝ ↦ subsampledGaussianRDP v q₂ s c) =
      fun s : ℝ ↦ ((v : ℝ) - 1)⁻¹ * Real.log (subsampledGaussianMoment v q₂ s c) :=
    funext fun s ↦ subsampledGaussianRDP_def v q₂ s c
  rw [hfun]
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (subsampledGaussianMoment v q₂ s c))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      (tendsto_subsampledGaussianMoment_atTop hv q₂ c)
  simpa using hlog.const_mul ((v : ℝ) - 1)⁻¹

private theorem tendsto_hybridCoordSamplingBound_const_atTop {m v : ℕ} (hv : 2 ≤ v) (q₂ : ℝ)
    (d₀ c_inf : Fin m → ℝ) :
    Tendsto (fun s : ℝ ↦ hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s)) atTop (nhds 0) := by
  have hfun : (fun s : ℝ ↦ hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s)) =
      fun s : ℝ ↦ ∑ j : Fin m, d₀ j * subsampledGaussianRDP v q₂ s (c_inf j) :=
    funext fun s ↦ by
      rw [hybridCoordSamplingBound_def]
      exact Finset.sum_congr rfl fun j _ ↦ coordSamplingBound_eq_mul_rdp v (d₀ j) q₂ s (c_inf j)
  rw [hfun]
  simpa using tendsto_sum_finset (g := fun _ ↦ (0 : ℝ)) (Finset.univ : Finset (Fin m)) fun j _ ↦ by
    simpa using (tendsto_subsampledGaussianRDP_atTop hv q₂ (c_inf j)).const_mul (d₀ j)

private theorem tendsto_hybridTwiceSamplingBound_const_atTop {m α : ℕ} (hα : 2 ≤ α) (q₁ q₂ : ℝ)
    (d₀ c_inf : Fin m → ℝ) :
    Tendsto (fun s : ℝ ↦ hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf (fun _ ↦ s))
      atTop (nhds 0) := by
  have hmom : Tendsto (fun s : ℝ ↦ twiceSamplingMoment α q₁
      (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s))) atTop (nhds 1) := by
    have hfun : (fun s : ℝ ↦ twiceSamplingMoment α q₁
        (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s))) = fun s : ℝ ↦
        1 + ∑ v ∈ Finset.Icc 2 α, (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          (Real.exp (((v : ℝ) - 1) * hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s)) - 1) :=
      funext fun s ↦ twiceSamplingMoment_eq_one_add hα q₁ _
    rw [hfun]
    have hsum : Tendsto (fun s : ℝ ↦ ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          (Real.exp (((v : ℝ) - 1) * hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s)) - 1))
        atTop (nhds 0) := by
      simpa using tendsto_sum_finset (g := fun _ ↦ (0 : ℝ)) (Finset.Icc 2 α) fun v hv ↦ by
        have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1
        have harg : Tendsto (fun s : ℝ ↦ ((v : ℝ) - 1) *
            hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s)) atTop (nhds 0) := by
          simpa using (tendsto_hybridCoordSamplingBound_const_atTop hv2 q₂ d₀ c_inf).const_mul
            ((v : ℝ) - 1)
        have hexp : Tendsto (fun s : ℝ ↦ Real.exp (((v : ℝ) - 1) *
            hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s)) - 1) atTop (nhds 0) := by
          simpa [Function.comp_def] using
            (Real.continuous_exp.continuousAt.tendsto.comp harg).sub
              (tendsto_const_nhds (x := (1 : ℝ)))
        simpa using hexp.const_mul ((Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v)
    simpa using tendsto_const_nhds.add hsum
  have hfun : (fun s : ℝ ↦ hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf (fun _ ↦ s)) =
      fun s : ℝ ↦ ((α : ℝ) - 1)⁻¹ * Real.log (twiceSamplingMoment α q₁
        (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s))) :=
    funext fun s ↦ by rw [hybridTwiceSamplingBound_def, twiceSamplingBound_def]
  rw [hfun]
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (twiceSamplingMoment α q₁
      (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf (fun _ ↦ s)))) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hmom
  simpa using hlog.const_mul ((α : ℝ) - 1)⁻¹

private theorem continuousAt_subsampledGaussianMoment (v : ℕ) (q₂ c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ subsampledGaussianMoment v q₂ t c) s := by
  have hfun : (fun t : ℝ ↦ subsampledGaussianMoment v q₂ t c) = fun t : ℝ ↦
      (1 - q₂) ^ v + ∑ l ∈ Finset.Icc 1 v, (Nat.choose v l : ℝ) * (1 - q₂) ^ (v - l) * q₂ ^ l *
        Real.exp ((l : ℝ) * ((l : ℝ) - 1) * c ^ 2 / (2 * t ^ 2)) :=
    funext fun t ↦ subsampledGaussianMoment_def v q₂ t c
  rw [hfun]
  refine continuousAt_const.add (continuousAt_sum_finset _ fun l _ ↦ ?_)
  have hden : 2 * s ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hs)
  have harg : ContinuousAt (fun t : ℝ ↦ (l : ℝ) * ((l : ℝ) - 1) * c ^ 2 / (2 * t ^ 2)) s :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hden
  exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp harg)

private theorem continuousAt_subsampledGaussianRDP {v : ℕ} (hv : 2 ≤ v) {q₂ : ℝ} (hq₂0 : 0 ≤ q₂)
    (hq₂1 : q₂ ≤ 1) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ subsampledGaussianRDP v q₂ t c) s := by
  have hfun : (fun t : ℝ ↦ subsampledGaussianRDP v q₂ t c) =
      fun t : ℝ ↦ ((v : ℝ) - 1)⁻¹ * Real.log (subsampledGaussianMoment v q₂ t c) :=
    funext fun t ↦ subsampledGaussianRDP_def v q₂ t c
  rw [hfun]
  have hpos : subsampledGaussianMoment v q₂ s c ≠ 0 :=
    (subsampledGaussianMoment_pos hv hq₂0 hq₂1 s c).ne'
  exact continuousAt_const.mul ((Real.continuousAt_log hpos).comp
    (f := fun t : ℝ ↦ subsampledGaussianMoment v q₂ t c)
    (continuousAt_subsampledGaussianMoment v q₂ c hs))

private theorem continuousAt_hybridCoordSamplingBound {m v : ℕ} (hv : 2 ≤ v) {q₂ : ℝ}
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (d₀ c_inf : Fin m → ℝ) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, σ j ≠ 0) :
    ContinuousAt (fun τ : Fin m → ℝ ↦ hybridCoordSamplingBound v q₂ d₀ c_inf τ) σ := by
  have hfun : (fun τ : Fin m → ℝ ↦ hybridCoordSamplingBound v q₂ d₀ c_inf τ) =
      fun τ : Fin m → ℝ ↦ ∑ j : Fin m, d₀ j * subsampledGaussianRDP v q₂ (τ j) (c_inf j) :=
    funext fun τ ↦ by
      rw [hybridCoordSamplingBound_def]
      exact Finset.sum_congr rfl fun j _ ↦
        coordSamplingBound_eq_mul_rdp v (d₀ j) q₂ (τ j) (c_inf j)
  rw [hfun]
  refine continuousAt_sum_finset _ fun j _ ↦ continuousAt_const.mul ?_
  exact (continuousAt_subsampledGaussianRDP hv hq₂0 hq₂1 (c_inf j) (hσ j)).comp
    (f := fun τ : Fin m → ℝ ↦ τ j) (continuous_apply j).continuousAt

private theorem continuousAt_hybridTwiceSamplingBound {m α : ℕ} (hα : 2 ≤ α) {q₁ q₂ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (d₀ c_inf : Fin m → ℝ)
    {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, σ j ≠ 0) :
    ContinuousAt (fun τ : Fin m → ℝ ↦ hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf τ) σ := by
  have hmom : ContinuousAt (fun τ : Fin m → ℝ ↦ twiceSamplingMoment α q₁
      (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf τ)) σ := by
    have hfun : (fun τ : Fin m → ℝ ↦ twiceSamplingMoment α q₁
        (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf τ)) = fun τ : Fin m → ℝ ↦
        (1 - q₁) ^ α + (α : ℝ) * (1 - q₁) ^ (α - 1) * q₁ +
          ∑ v ∈ Finset.Icc 2 α, (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
            Real.exp (((v : ℝ) - 1) * hybridCoordSamplingBound v q₂ d₀ c_inf τ) :=
      funext fun τ ↦ twiceSamplingMoment_eq_regrouped hα q₁ _
    rw [hfun]
    refine continuousAt_const.add (continuousAt_sum_finset _ fun v hv ↦ ?_)
    have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1
    exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul
        (continuousAt_hybridCoordSamplingBound hv2 hq₂0 hq₂1 d₀ c_inf hσ)))
  have hfun : (fun τ : Fin m → ℝ ↦ hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf τ) =
      fun τ : Fin m → ℝ ↦ ((α : ℝ) - 1)⁻¹ * Real.log (twiceSamplingMoment α q₁
        (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf τ)) :=
    funext fun τ ↦ by rw [hybridTwiceSamplingBound_def, twiceSamplingBound_def]
  rw [hfun]
  have hpos : twiceSamplingMoment α q₁ (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf σ) ≠ 0 :=
    (twiceSamplingMoment_pos_of_one_le (by omega) hq₁0 hq₁1 _).ne'
  exact continuousAt_const.mul ((Real.continuousAt_log hpos).comp
    (f := fun τ : Fin m → ℝ ↦ twiceSamplingMoment α q₁
      (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf τ)) hmom)

private theorem hybridTwiceSamplingFeasible_coord_lower_bound {m α : ℕ} (hα : 2 ≤ α) {q₁ q₂ : ℝ}
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ ≤ 1) {d₀ c_inf : Fin m → ℝ}
    (hd₀ : ∀ j : Fin m, 0 < d₀ j) (hc_inf : ∀ j : Fin m, 0 < c_inf j) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_min : Fin m → ℝ, (∀ j : Fin m, 0 < δ_min j) ∧
      ∀ σ ∈ hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε, ∀ j : Fin m, δ_min j ≤ σ j := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have hα_sub_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
    linarith
  have h1q₁ : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq₁1
  have h1q₂ : 0 ≤ 1 - q₂ := sub_nonneg.mpr hq₂1
  have hlogq₁ : Real.log q₁ ≤ 0 := Real.log_nonpos hq₁0.le hq₁1
  have hlogq₂ : Real.log q₂ ≤ 0 := Real.log_nonpos hq₂0.le hq₂1
  let B₁ : ℝ := ((α : ℝ) - 1) * ε - (α : ℝ) * Real.log q₁
  have hB₁_pos : 0 < B₁ := by
    have h1 : 0 < ((α : ℝ) - 1) * ε := mul_pos hα_sub_pos hε
    have h2 : (α : ℝ) * Real.log q₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hlogq₁
    dsimp only [B₁]; linarith
  let M : Fin m → ℝ := fun j ↦ B₁ / d₀ j - (α : ℝ) * Real.log q₂
  have hM_pos : ∀ j : Fin m, 0 < M j := fun j ↦ by
    have h1 : 0 < B₁ / d₀ j := div_pos hB₁_pos (hd₀ j)
    have h2 : (α : ℝ) * Real.log q₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hlogq₂
    dsimp only [M]; linarith
  let δ_min : Fin m → ℝ := fun j ↦
    Real.sqrt ((α : ℝ) * ((α : ℝ) - 1) * (c_inf j) ^ 2 / (2 * M j))
  refine ⟨δ_min, fun j ↦ Real.sqrt_pos.mpr ?_, fun σ hσ j ↦ ?_⟩
  · exact div_pos (mul_pos (mul_pos hα_pos hα_sub_pos) (sq_pos_of_pos (hc_inf j)))
      (mul_pos two_pos (hM_pos j))
  · rcases mem_hybridTwiceSamplingFeasible_iff.mp hσ with ⟨hσ_pos, hbound⟩
    set ε₀ : ℕ → ℝ := fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf σ
    have hlog_le : Real.log (twiceSamplingMoment α q₁ ε₀) ≤ ((α : ℝ) - 1) * ε := by
      rw [hybridTwiceSamplingBound_def, twiceSamplingBound_def] at hbound
      have hmul := mul_le_mul_of_nonneg_left hbound hα_sub_pos.le
      rwa [mul_inv_cancel_left₀ hα_sub_pos.ne'] at hmul
    have hmom_le : twiceSamplingMoment α q₁ ε₀ ≤ Real.exp (((α : ℝ) - 1) * ε) :=
      (Real.log_le_iff_le_exp
        (twiceSamplingMoment_pos_of_one_le (by omega) hq₁0.le hq₁1 ε₀)).mp hlog_le
    have hα_mem : α ∈ Finset.Icc 1 α := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hterm_le : q₁ ^ α * Real.exp (((α : ℝ) - 1) * ε₀ α) ≤
        twiceSamplingMoment α q₁ ε₀ := by
      rw [twiceSamplingMoment_def]
      have hsingle := Finset.single_le_sum
        (f := fun v ↦ (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          Real.exp (((v : ℝ) - 1) * ε₀ v))
        (fun v _ ↦ by positivity) hα_mem
      have h0 : 0 ≤ (1 - q₁) ^ α := pow_nonneg h1q₁ α
      simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul] at hsingle
      linarith
    have hε₀_le : ((α : ℝ) - 1) * ε₀ α ≤ B₁ := by
      have hexp_eq : q₁ ^ α * Real.exp (((α : ℝ) - 1) * ε₀ α) =
          Real.exp ((α : ℝ) * Real.log q₁ + ((α : ℝ) - 1) * ε₀ α) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq₁0]
      have hle := Real.exp_le_exp.mp (hexp_eq ▸ (hterm_le.trans hmom_le))
      dsimp only [B₁]; linarith
    have hj_le : d₀ j * subsampledGaussianRDP α q₂ (σ j) (c_inf j) ≤ ε₀ α := by
      dsimp only [ε₀]; rw [hybridCoordSamplingBound_def]
      have hsingle := Finset.single_le_sum
        (f := fun k : Fin m ↦ coordSamplingBound α (d₀ k) q₂ (σ k) (c_inf k))
        (fun k _ ↦ by
          rw [coordSamplingBound_eq_mul_rdp]
          exact mul_nonneg (hd₀ k).le (subsampledGaussianRDP_nonneg hα hq₂0.le hq₂1 _ _))
        (Finset.mem_univ j)
      rwa [coordSamplingBound_eq_mul_rdp] at hsingle
    have hlogj_le : Real.log (subsampledGaussianMoment α q₂ (σ j) (c_inf j)) ≤ B₁ / d₀ j := by
      rw [le_div_iff₀ (hd₀ j), mul_comm]
      have hmul := mul_le_mul_of_nonneg_left hj_le hα_sub_pos.le
      have hrhs : ((α : ℝ) - 1) * (d₀ j * subsampledGaussianRDP α q₂ (σ j) (c_inf j)) =
          d₀ j * Real.log (subsampledGaussianMoment α q₂ (σ j) (c_inf j)) := by
        rw [subsampledGaussianRDP_def]; field_simp [hα_sub_pos.ne']
      linarith
    have hmomj_le : subsampledGaussianMoment α q₂ (σ j) (c_inf j) ≤ Real.exp (B₁ / d₀ j) :=
      (Real.log_le_iff_le_exp (subsampledGaussianMoment_pos hα hq₂0.le hq₂1 (σ j) (c_inf j))).mp
        hlogj_le
    have htermj_le : q₂ ^ α *
        Real.exp ((α : ℝ) * ((α : ℝ) - 1) * (c_inf j) ^ 2 / (2 * (σ j) ^ 2)) ≤
        subsampledGaussianMoment α q₂ (σ j) (c_inf j) := by
      rw [subsampledGaussianMoment_def]
      have hsingle := Finset.single_le_sum
        (f := fun l ↦ (Nat.choose α l : ℝ) * (1 - q₂) ^ (α - l) * q₂ ^ l *
          Real.exp ((l : ℝ) * ((l : ℝ) - 1) * (c_inf j) ^ 2 / (2 * (σ j) ^ 2)))
        (fun l _ ↦ by positivity) hα_mem
      have h0 : 0 ≤ (1 - q₂) ^ α := pow_nonneg h1q₂ α
      simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul] at hsingle
      linarith
    have hfrac_le : (α : ℝ) * ((α : ℝ) - 1) * (c_inf j) ^ 2 / (2 * (σ j) ^ 2) ≤ M j := by
      have hexp_eq : q₂ ^ α *
          Real.exp ((α : ℝ) * ((α : ℝ) - 1) * (c_inf j) ^ 2 / (2 * (σ j) ^ 2)) =
          Real.exp ((α : ℝ) * Real.log q₂ +
            (α : ℝ) * ((α : ℝ) - 1) * (c_inf j) ^ 2 / (2 * (σ j) ^ 2)) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq₂0]
      have hle := Real.exp_le_exp.mp (hexp_eq ▸ (htermj_le.trans hmomj_le))
      dsimp only [M]; linarith
    have hsq_le : (α : ℝ) * ((α : ℝ) - 1) * (c_inf j) ^ 2 / (2 * M j) ≤ (σ j) ^ 2 := by
      have h2σ : 0 < 2 * (σ j) ^ 2 := mul_pos two_pos (sq_pos_of_pos (hσ_pos j))
      have h2M : 0 < 2 * M j := mul_pos two_pos (hM_pos j)
      have hmul := (div_le_iff₀ h2σ).mp hfrac_le
      rw [div_le_iff₀ h2M]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (hσ_pos j).le] at hsqrt

/-- Existence of a global variance minimizer over the hybrid twice-sampling RDP feasible region:
for any integer order `α ≥ 2`, positive subspace ranks `r_j > 0`, sampling rates `q₁, q₂ ∈ (0, 1]`,
positive sensitivity parameters `d₀, c_inf`, and target privacy budget `ε > 0`, the total noise
variance `hybridTotalVariance blockOf` attains its global minimum on
`hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε`. -/
theorem exists_isMinOn_hybridTwiceSampling {d m α : ℕ} (hα : 2 ≤ α)
    (blockOf : Fin d → Fin m) (hr : ∀ j : Fin m, 0 < blockRank blockOf j)
    {q₁ q₂ : ℝ} (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ ≤ 1)
    {d₀ c_inf : Fin m → ℝ} (hd₀ : ∀ j : Fin m, 0 < d₀ j)
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ_opt ∈ hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε,
      IsMinOn (hybridTotalVariance blockOf)
        (hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε) σ_opt := by
  have hev_lt : ∀ᶠ s : ℝ in atTop,
      hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf (fun _ ↦ s) < ε :=
    (tendsto_hybridTwiceSamplingBound_const_atTop hα q₁ q₂ d₀ c_inf).eventually (Iio_mem_nhds hε)
  obtain ⟨s₀, hs₀_ge, hs₀_lt⟩ := ((eventually_ge_atTop (1 : ℝ)).and hev_lt).exists
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one hs₀_ge
  let σ₁ : Fin m → ℝ := fun _ ↦ s₀
  have hσ₁_feas : σ₁ ∈ hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε :=
    ⟨fun _ ↦ hs₀_pos, hs₀_lt.le⟩
  obtain ⟨δ_min, hδ_pos, hδ_le⟩ :=
    hybridTwiceSamplingFeasible_coord_lower_bound hα hq₁0 hq₁1 hq₂0 hq₂1 hd₀ hc_inf hε
  let V₀ : ℝ := hybridTotalVariance blockOf σ₁
  let R : ℝ := max (Real.sqrt V₀) s₀
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (δ_min j) R
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_bound : ContinuousOn (hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf) K := fun σ hσ ↦
    (continuousAt_hybridTwiceSamplingBound hα hq₁0.le hq₁1 hq₂0.le hq₂1 d₀ c_inf fun j ↦
      (lt_of_lt_of_le (hδ_pos j) (hσ j (Set.mem_univ j)).1).ne').continuousWithinAt
  let K_feas : Set (Fin m → ℝ) := K ∩ (hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf) ⁻¹' Set.Iic ε
  have hK_feas_closed : IsClosed K_feas :=
    hcont_bound.preimage_isClosed_of_isClosed hK_compact.isClosed isClosed_Iic
  have hK_feas_compact : IsCompact K_feas :=
    hK_compact.of_isClosed_subset hK_feas_closed Set.inter_subset_left
  have hσ₁_mem : σ₁ ∈ K_feas :=
    ⟨fun j _ ↦ ⟨hδ_le σ₁ hσ₁_feas j, le_max_right _ _⟩, hs₀_lt.le⟩
  have hK_feas_sub : K_feas ⊆ hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε := fun σ hσ ↦
    ⟨fun j ↦ lt_of_lt_of_le (hδ_pos j) (hσ.1 j (Set.mem_univ j)).1, hσ.2⟩
  have hcont_var : Continuous (hybridTotalVariance blockOf) := by
    have hfun : hybridTotalVariance blockOf =
        fun σ : Fin m → ℝ ↦ ∑ j : Fin m, (blockRank blockOf j : ℝ) * (σ j) ^ 2 :=
      funext fun σ ↦ hybridTotalVariance_def blockOf σ
    rw [hfun, continuous_iff_continuousAt]
    intro σ
    exact continuousAt_sum_finset _ fun j _ ↦
      continuousAt_const.mul ((continuous_apply j).continuousAt.pow 2)
  obtain ⟨σ_opt, hσ_opt_mem, hσ_opt_min⟩ :=
    hK_feas_compact.exists_isMinOn ⟨σ₁, hσ₁_mem⟩ hcont_var.continuousOn
  refine ⟨σ_opt, hK_feas_sub hσ_opt_mem, fun σ hσ ↦ ?_⟩
  rcases le_or_gt (hybridTotalVariance blockOf σ) V₀ with hle | hgt
  · have hσ_mem : σ ∈ K_feas := by
      refine ⟨fun j _ ↦ ⟨hδ_le σ hσ j, ?_⟩, (mem_hybridTwiceSamplingFeasible_iff.mp hσ).2⟩
      have hσ_pos_j : 0 < σ j := (mem_hybridTwiceSamplingFeasible_iff.mp hσ).1 j
      have hr1 : (1 : ℝ) ≤ (blockRank blockOf j : ℝ) := by exact_mod_cast hr j
      have hsq : (σ j) ^ 2 ≤ V₀ := by
        have h1 : (σ j) ^ 2 ≤ (blockRank blockOf j : ℝ) * (σ j) ^ 2 := by
          nlinarith [sq_nonneg (σ j)]
        have h2 : (blockRank blockOf j : ℝ) * (σ j) ^ 2 ≤ hybridTotalVariance blockOf σ := by
          rw [hybridTotalVariance_def]
          exact Finset.single_le_sum
            (f := fun k : Fin m ↦ (blockRank blockOf k : ℝ) * (σ k) ^ 2)
            (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
        exact (h1.trans h2).trans hle
      have hsqrt : σ j ≤ Real.sqrt V₀ := by
        simpa [Real.sqrt_sq hσ_pos_j.le] using Real.sqrt_le_sqrt hsq
      exact hsqrt.trans (le_max_left _ _)
    exact hσ_opt_min hσ_mem
  · exact (hσ_opt_min hσ₁_mem).trans hgt.le

/-- Optimal noise allocation for hybrid clipping with `(q₁, q₂)`-twice sampling: there exists a
feasible noise-scale vector `σ_opt` minimizing `hybridTotalVariance blockOf` over
`hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε` such that the corresponding
`hybridTwiceSamplingClippedMech` is `(α, ε)`-RDP and has empty-dataset expected squared norm equal
to `hybridTotalVariance blockOf σ_opt`. -/
theorem exists_optimal_hybridTwiceSamplingClippedMech {X : Type*} {d m α : ℕ} (hα : 2 ≤ α)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (hr : ∀ j : Fin m, 0 < blockRank blockOf j)
    (g : X → EuclideanSpace ℝ (Fin d)) {q₁ q₂ : ℝ} (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 < q₂) (hq₂1 : q₂ ≤ 1) {d₀ c₂ c_inf : Fin m → ℝ}
    (hd₀ : ∀ j : Fin m, 0 < d₀ j) (hc_inf : ∀ j : Fin m, 0 < c_inf j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ_opt ∈ hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε,
      IsMinOn (hybridTotalVariance blockOf)
        (hybridTwiceSamplingFeasible α q₁ q₂ d₀ c_inf ε) σ_opt ∧
      IsRenyiDP (hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂
          (fun j ↦ ⟨(σ_opt j) ^ 2, sq_nonneg _⟩)) (α : ℝ) ε ∧
      (∫ z, ‖z‖ ^ 2 ∂(hybridTwiceSamplingClippedMech U blockOf g c₂ c_inf q₁ q₂
          (fun j ↦ ⟨(σ_opt j) ^ 2, sq_nonneg _⟩) ∅) = hybridTotalVariance blockOf σ_opt) := by
  obtain ⟨σ_opt, hσ_feas, hσ_min⟩ :=
    exists_isMinOn_hybridTwiceSampling hα blockOf hr hq₁0 hq₁1 hq₂0 hq₂1 hd₀ hc_inf hε
  rcases mem_hybridTwiceSamplingFeasible_iff.mp hσ_feas with ⟨hσ_pos, hσ_bound⟩
  let v_blk : Fin m → ℝ≥0 := fun j ↦ ⟨(σ_opt j) ^ 2, sq_nonneg _⟩
  have hv_blk : ∀ j : Fin m, v_blk j ≠ 0 := fun j h ↦
    (sq_pos_of_pos (hσ_pos j)).ne' (congrArg NNReal.toReal h)
  have hσ_eq : ∀ j : Fin m, (v_blk j : ℝ) = (σ_opt j) ^ 2 := fun _ ↦ rfl
  refine ⟨σ_opt, hσ_feas, hσ_min, ?_, ?_⟩
  · exact (isRenyiDP_hybridTwiceSamplingClippedMech hα U blockOf g hq₁0.le hq₁1 hq₂0.le hq₂1
      hv_blk hσ_eq hc_inf (fun j ↦ (hd₀ j).le) hc_rel).mono hσ_bound
  · exact integral_norm_sq_hybridTwiceSamplingMech_empty U blockOf _ q₁ q₂ hσ_eq

end Papers.arxiv_2309_02672
