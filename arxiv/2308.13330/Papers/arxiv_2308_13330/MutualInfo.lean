module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qu Luo, Zilong Liu, Gaojie Chen, Pei Xiao,
   "Enhancing Signal Space Diversity for SCMA Over Rayleigh Fading Channels", arXiv:2308.13330
   (v1), https://arxiv.org/abs/2308.13330v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13330.SystemModel
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Analysis.Convex.Integral
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Average Mutual Information (AMI) Definitions and Upper Bound for SSD-SCMA

This module formalizes the AMI definitions, exact expectation formula, and Lemma 1 upper bound
for SSD-SCMA over downlink Rayleigh fading channels (`arXiv:2308.13330v1`, Section III-A).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2308_13330

/-! ### 1. Pairwise Noise Metrics and Average Mutual Information -/

section AmiDefinitions

variable {K J N M : ℕ}

/-- Pairwise log-likelihood metric `d_{m,p}(s, n)` in Eq. (8) of the paper. -/
def pairwiseNoiseMetric (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (s n : Fin K × Bool → ℝ) (m p : Fin J → Fin M) : ℝ :=
  ((∑ q : Fin K × Bool, (Real.sqrt (s q) * (S.iqVec p q - S.iqVec m q) + n q) ^ 2) -
    ∑ q : Fin K × Bool, n q ^ 2) / N0

/-- Definitional unfolding of `pairwiseNoiseMetric`. -/
theorem pairwiseNoiseMetric_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (s n : Fin K × Bool → ℝ) (m p : Fin J → Fin M) :
    pairwiseNoiseMetric S N0 s n m p =
      ((∑ q : Fin K × Bool, (Real.sqrt (s q) * (S.iqVec p q - S.iqVec m q) + n q) ^ 2) -
        ∑ q : Fin K × Bool, n q ^ 2) / N0 := by rfl

/-- Self-pair metric `d_{m,m}(s, n)` vanishes identically. -/
@[simp]
theorem pairwiseNoiseMetric_self (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (s n : Fin K × Bool → ℝ) (m : Fin J → Fin M) :
    pairwiseNoiseMetric S N0 s n m m = 0 := by simp [pairwiseNoiseMetric_def]

/-- Shifted pairwise exponent `e_{m,p}(s, n)` in the lower-bound derivation (`main.tex:502`). -/
def pairwiseShiftedMetric (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (s n : Fin K × Bool → ℝ) (m p : Fin J → Fin M) : ℝ :=
  -((∑ q : Fin K × Bool, (Real.sqrt (s q) * (S.iqVec p q - S.iqVec m q) + n q) ^ 2) / N0)

/-- Definitional unfolding of `pairwiseShiftedMetric`. -/
theorem pairwiseShiftedMetric_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (s n : Fin K × Bool → ℝ) (m p : Fin J → Fin M) :
    pairwiseShiftedMetric S N0 s n m p =
      -((∑ q : Fin K × Bool, (Real.sqrt (s q) * (S.iqVec p q - S.iqVec m q) + n q) ^ 2) / N0) := by
  rfl

/-- Decomposition `-d_{m,p} = e_{m,p} + ‖n‖^2 / N_0`. -/
theorem neg_pairwiseNoiseMetric_eq (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (s n : Fin K × Bool → ℝ) (m p : Fin J → Fin M) :
    -pairwiseNoiseMetric S N0 s n m p =
      pairwiseShiftedMetric S N0 s n m p + (∑ q : Fin K × Bool, n q ^ 2) / N0 := by
  rw [pairwiseNoiseMetric_def, pairwiseShiftedMetric_def]; ring

/-- Negating the noise vector reverses `S.iqVec p - S.iqVec m` inside `pairwiseNoiseMetric`. -/
theorem pairwiseNoiseMetric_neg_noise (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (s n : Fin K × Bool → ℝ) (m p : Fin J → Fin M) :
    pairwiseNoiseMetric S N0 s (-n) m p =
      ((∑ q : Fin K × Bool, (Real.sqrt (s q) * (S.iqVec m q - S.iqVec p q) + n q) ^ 2) -
        ∑ q : Fin K × Bool, n q ^ 2) / N0 := by
  rw [pairwiseNoiseMetric_def]; congr 1; congr 1
  · refine Finset.sum_congr rfl fun q _ ↦ ?_; simp only [Pi.neg_apply]; ring
  · refine Finset.sum_congr rfl fun q _ ↦ ?_; simp

/-- Conditional AMI in bits per channel use given squared fading gains `s`. -/
def condAmi (S : ScmaCodebookSystem K J N M) (N0 : ℝ) (s : Fin K × Bool → ℝ) : ℝ :=
  (Real.log 2)⁻¹ *
    (InformationTheory.channelMutualInfo (uniformMsgMeasure J M) (ssdChannelKernel S N0 s)).toReal

/-- Definitional unfolding of `condAmi`. -/
theorem condAmi_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) (s : Fin K × Bool → ℝ) :
    condAmi S N0 s = (Real.log 2)⁻¹ * (InformationTheory.channelMutualInfo (uniformMsgMeasure J M)
      (ssdChannelKernel S N0 s)).toReal := by rfl

/-- Average mutual information (AMI) in bits per channel use over Rayleigh fading. -/
def ami (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  ∫ s, condAmi S N0 s ∂rayleighGainMeasure K

/-- Definitional unfolding of `ami`. -/
theorem ami_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    ami S N0 = ∫ s, condAmi S N0 s ∂rayleighGainMeasure K := by rfl

/-- Conditional AMI for conventional SCMA (C-SCMA) given shared per-resource gains `s`. -/
def cscmaCondAmi (S : ScmaCodebookSystem K J N M) (N0 : ℝ) (s : Fin K → ℝ) : ℝ :=
  (Real.log 2)⁻¹ *
    (InformationTheory.channelMutualInfo (uniformMsgMeasure J M) (cscmaChannelKernel S N0 s)).toReal

/-- Definitional unfolding of `cscmaCondAmi`. -/
theorem cscmaCondAmi_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) (s : Fin K → ℝ) :
    cscmaCondAmi S N0 s = (Real.log 2)⁻¹ * (InformationTheory.channelMutualInfo
      (uniformMsgMeasure J M) (cscmaChannelKernel S N0 s)).toReal := by rfl

/-- C-SCMA conditional AMI agrees with SSD-SCMA conditional AMI on shared gains `p ↦ s p.1`. -/
theorem cscmaCondAmi_eq_condAmi (S : ScmaCodebookSystem K J N M) (N0 : ℝ) (s : Fin K → ℝ) :
    cscmaCondAmi S N0 s = condAmi S N0 (fun p ↦ s p.1) := by
  rw [cscmaCondAmi_def, condAmi_def, cscmaChannelKernel_eq_ssdChannelKernel]

/-- Average mutual information (AMI) for conventional SCMA over Rayleigh fading. -/
def cscmaAmi (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  ∫ s, cscmaCondAmi S N0 s ∂cscmaRayleighGainMeasure K

/-- Definitional unfolding of `cscmaAmi`. -/
theorem cscmaAmi_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    cscmaAmi S N0 = ∫ s, cscmaCondAmi S N0 s ∂cscmaRayleighGainMeasure K := by rfl

/-- Conditional AMI is nonnegative. -/
theorem condAmi_nonneg (S : ScmaCodebookSystem K J N M) (N0 : ℝ) (s : Fin K × Bool → ℝ) :
    0 ≤ condAmi S N0 s :=
  mul_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le) ENNReal.toReal_nonneg

private lemma ssdConditionalMeasure_eq_withDensity (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) (s : Fin K × Bool → ℝ) (m : Fin J → Fin M) :
    ssdConditionalMeasure N0 s (S.iqVec m) =
      (volume : Measure (Fin K × Bool → ℝ)).withDensity (fun y ↦ ENNReal.ofReal (∏ p,
        ProbabilityTheory.gaussianPDFReal (Real.sqrt (s p) * S.iqVec m p)
          (N0 / 2).toNNReal (y p))) := by
  have hv : (N0 / 2).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  let f : (Fin K × Bool) → ℝ → ℝ≥0∞ := fun p x ↦ ENNReal.ofReal
    (ProbabilityTheory.gaussianPDFReal (Real.sqrt (s p) * S.iqVec m p) (N0 / 2).toNNReal x)
  have hcoord : ∀ p, ProbabilityTheory.gaussianReal (Real.sqrt (s p) * S.iqVec m p)
      (N0 / 2).toNNReal = (volume : Measure ℝ).withDensity (f p) := fun p ↦ by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv, ProbabilityTheory.gaussianPDF_def]
  have hfin : ∀ p, IsFiniteMeasure ((volume : Measure ℝ).withDensity (f p)) := fun p ↦ by
    rw [← hcoord p]; infer_instance
  have hpi : Measure.pi (fun p ↦ (volume : Measure ℝ).withDensity (f p)) =
      (Measure.pi fun _ : Fin K × Bool ↦ (volume : Measure ℝ)).withDensity
        (fun y ↦ ∏ p, f p (y p)) := by
    refine Measure.pi_eq fun t ht ↦ ?_; rw [withDensity_apply _ (MeasurableSet.univ_pi ht)]
    have hset : (fun y : Fin K × Bool → ℝ ↦
        (Set.univ.pi t).indicator (fun y ↦ ∏ p, f p (y p)) y) =
        fun y ↦ ∏ p, (t p).indicator (f p) (y p) := by
      ext y; by_cases hy : y ∈ Set.univ.pi t
      · simp [fun p ↦ hy p (Set.mem_univ p)]
      · rw [Set.indicator_of_notMem hy]
        have hnot : ∃ p₀, y p₀ ∉ t p₀ := not_forall.mp fun hall ↦ hy fun p _ ↦ hall p
        rcases hnot with ⟨p₀, hp₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ p₀) (Set.indicator_of_notMem hp₀ _)).symm
    rw [← lintegral_indicator (MeasurableSet.univ_pi ht), hset,
      TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ (volume : Measure ℝ))
        (f := fun p x ↦ (t p).indicator (f p) x)
        (hf := fun p ↦ (ENNReal.measurable_ofReal.comp
          (ProbabilityTheory.measurable_gaussianPDFReal _ _)).indicator (ht p))]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [lintegral_indicator (ht p),
      ← withDensity_apply _ (ht p)]
  rw [ssdConditionalMeasure_def]; simp_rw [hcoord]
  rw [hpi, MeasureTheory.volume_pi]; congr 1; ext y
  exact (ENNReal.ofReal_prod_of_nonneg fun p _ ↦
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ _).symm

/-- The squared Euclidean norm of the AWGN vector is integrable under `awgnRealMeasure K N0`. -/
theorem integrable_sum_sq_awgn (K : ℕ) (N0 : ℝ) :
    Integrable (fun n : Fin K × Bool → ℝ ↦ ∑ q, n q ^ 2) (awgnRealMeasure K N0) := by
  refine integrable_finsetSum Finset.univ fun q _ ↦ ?_; rw [awgnRealMeasure_def]
  refine MeasureTheory.integrable_comp_eval
    (μ := fun _ : Fin K × Bool ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal)
    (i := q) (f := fun x : ℝ ↦ x ^ 2) ?_
  have hid := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := (N0 / 2).toNNReal) 2
  simpa [sq] using (memLp_two_iff_integrable_sq hid.aestronglyMeasurable).mp hid

private lemma integrable_coord_awgn (K : ℕ) (N0 : ℝ) (q : Fin K × Bool) :
    Integrable (fun n : Fin K × Bool → ℝ ↦ n q) (awgnRealMeasure K N0) := by
  rw [awgnRealMeasure_def]; exact MeasureTheory.integrable_comp_eval
    (μ := fun _ : Fin K × Bool ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal)
    (i := q) (f := fun x : ℝ ↦ x) ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl)

private lemma integral_coord_awgn (K : ℕ) (N0 : ℝ) (q : Fin K × Bool) :
    ∫ n : Fin K × Bool → ℝ, n q ∂awgnRealMeasure K N0 = 0 := by
  rw [awgnRealMeasure_def, MeasureTheory.integral_comp_eval
    (μ := fun _ : Fin K × Bool ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal)
    (i := q) (f := fun x : ℝ ↦ x) (by fun_prop)]
  exact ProbabilityTheory.integral_id_gaussianReal

private lemma integrable_coord_rayleigh (K : ℕ) (q : Fin K × Bool) :
    Integrable (fun s : Fin K × Bool → ℝ ↦ s q) (rayleighGainMeasure K) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [rayleighGainMeasure_def]; exact MeasureTheory.integrable_comp_eval
    (μ := fun _ : Fin K × Bool ↦ ProbabilityTheory.expMeasure 1) (i := q)
    ((TauCeti.Probability.memLp_id_expMeasure (r := 1) zero_lt_one).integrable (by norm_num))

private lemma integral_coord_rayleigh (K : ℕ) (q : Fin K × Bool) :
    ∫ s : Fin K × Bool → ℝ, s q ∂rayleighGainMeasure K = 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [rayleighGainMeasure_def, MeasureTheory.integral_comp_eval
    (μ := fun _ : Fin K × Bool ↦ ProbabilityTheory.expMeasure 1)
    (i := q) (f := fun x : ℝ ↦ x) (by fun_prop)]
  simp [TauCeti.Probability.integral_id_expMeasure (r := (1 : ℝ)) zero_lt_one]

/-- Continuity in the noise vector of `log ∑ p, exp (-d_{m,p}(s, n))`. -/
theorem continuous_log_sum_exp_noise (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) (m : Fin J → Fin M) :
    Continuous fun n ↦ Real.log (∑ p : Fin J → Fin M,
      Real.exp (-pairwiseNoiseMetric S N0 s n m p)) := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩; simp_rw [pairwiseNoiseMetric_def]
  exact Continuous.log (continuous_finsetSum Finset.univ fun p _ ↦ Continuous.rexp
    (Continuous.neg ((Continuous.sub (continuous_finsetSum Finset.univ fun q _ ↦
      (continuous_const.add (continuous_apply q)).pow 2)
      (continuous_finsetSum Finset.univ fun q _ ↦ (continuous_apply q).pow 2)).div_const N0)))
    fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Pointwise nonnegativity and quadratic upper bound on `log ∑ p, exp (-d_{m,p}(s, n))`. -/
theorem log_sum_exp_neg_pairwiseNoiseMetric_bounds (S : ScmaCodebookSystem K J N M)
    (hM : 1 ≤ M) {N0 : ℝ} (hN0 : 0 < N0) (s n : Fin K × Bool → ℝ) (m : Fin J → Fin M) :
    0 ≤ Real.log (∑ p : Fin J → Fin M, Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∧
      Real.log (∑ p : Fin J → Fin M, Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ≤
        Real.log ((M ^ J : ℕ) : ℝ) + (∑ q : Fin K × Bool, n q ^ 2) / N0 := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hge1 : (1 : ℝ) ≤ ∑ p : Fin J → Fin M, Real.exp (-pairwiseNoiseMetric S N0 s n m p) := by
    have h1 := Finset.single_le_sum (f := fun p ↦ Real.exp (-pairwiseNoiseMetric S N0 s n m p))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ m)
    simpa using h1
  have hsum_le : ∑ p : Fin J → Fin M, Real.exp (-pairwiseNoiseMetric S N0 s n m p) ≤
      ((M ^ J : ℕ) : ℝ) * Real.exp ((∑ q : Fin K × Bool, n q ^ 2) / N0) := by
    have hle : ∀ p, Real.exp (-pairwiseNoiseMetric S N0 s n m p) ≤
        Real.exp ((∑ q, n q ^ 2) / N0) := fun p ↦ Real.exp_le_exp.mpr <| by
      rw [neg_pairwiseNoiseMetric_eq, pairwiseShiftedMetric_def]
      linarith [div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun q _ ↦
        sq_nonneg (√(s q) * (S.iqVec p q - S.iqVec m q) + n q)) hN0.le]
    simpa [Fintype.card_fin] using Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ hle p
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  refine ⟨Real.log_nonneg hge1, (Real.log_le_log (by linarith) hsum_le).trans ?_⟩
  rw [Real.log_mul hMJ.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Integrability in the AWGN vector of `log ∑ p, exp (-d_{m,p}(s, n))`. -/
theorem integrable_log_sum_exp_neg_pairwiseNoiseMetric (S : ScmaCodebookSystem K J N M)
    (hM : 1 ≤ M) {N0 : ℝ} (hN0 : 0 < N0) (s : Fin K × Bool → ℝ) (m : Fin J → Fin M) :
    Integrable (fun n ↦ Real.log (∑ p : Fin J → Fin M,
      Real.exp (-pairwiseNoiseMetric S N0 s n m p))) (awgnRealMeasure K N0) := by
  refine ((integrable_const (Real.log ((M ^ J : ℕ) : ℝ))).add
    ((integrable_sum_sq_awgn K N0).div_const N0)).mono'
    (continuous_log_sum_exp_noise S hM N0 s m).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hb := log_sum_exp_neg_pairwiseNoiseMetric_bounds S hM hN0 s n m
  rw [Real.norm_of_nonneg hb.1]; exact hb.2

/-- Conditional AMI expressed via the log-sum-exp of pairwise noise metrics `d_{m,p}` (Eq. (7)). -/
theorem condAmi_eq_logSumExp (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) (s : Fin K × Bool → ℝ) :
    condAmi S N0 s = J * Real.log M / Real.log 2 - ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M,
      (∫ n, Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0) / Real.log 2 := by
  have : NeZero M := ⟨by omega⟩; let μ := uniformMsgMeasure J M; let κ := ssdChannelKernel S N0 s
  let ν₀ : Measure (Fin K × Bool → ℝ) := volume
  let g : (Fin J → Fin M) → (Fin K × Bool → ℝ) → ℝ := fun m y ↦ ∏ p,
    ProbabilityTheory.gaussianPDFReal (Real.sqrt (s p) * S.iqVec m p) (N0 / 2).toNNReal (y p)
  let gBar : (Fin K × Bool → ℝ) → ℝ := fun y ↦ ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m, g m y
  have hv : (N0 / 2).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hg_pos : ∀ m y, 0 < g m y := fun m y ↦
    Finset.prod_pos fun p _ ↦ ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦ Finset.univ.measurable_prod fun p _ ↦
    (ProbabilityTheory.measurable_gaussianPDFReal _ _).comp (measurable_pi_apply p)
  have hMJ_pos : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  have hgBar_pos : ∀ y, 0 < gBar y := fun y ↦
    mul_pos (inv_pos.mpr hMJ_pos) (Finset.sum_pos (fun m _ ↦ hg_pos m y) Finset.univ_nonempty)
  have hgBar_meas : Measurable gBar :=
    measurable_const.mul (Finset.univ.measurable_sum fun m _ ↦ hg_meas m)
  have hkm : ∀ m, κ m = ν₀.withDensity (fun y ↦ ENNReal.ofReal (g m y)) := fun m ↦ by
    rw [ssdChannelKernel_apply]; exact ssdConditionalMeasure_eq_withDensity S hN0 s m
  have hcomp : κ ∘ₘ μ = ν₀.withDensity (fun y ↦ ENNReal.ofReal (gBar y)) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.bind_apply hA κ.measurable.aemeasurable, lintegral_fintype, withDensity_apply _ hA]
    simp_rw [μ, uniformMsgMeasure_singleton, hkm, withDensity_apply _ hA]
    have hconst : ((M ^ J : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((M ^ J : ℕ) : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hMJ_pos, ENNReal.ofReal_natCast]
    calc ∑ m, (∫⁻ y in A, ENNReal.ofReal (g m y) ∂ν₀) * ((M ^ J : ℕ) : ℝ≥0∞)⁻¹
        = ((M ^ J : ℕ) : ℝ≥0∞)⁻¹ * ∑ m, ∫⁻ y in A, ENNReal.ofReal (g m y) ∂ν₀ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ((M ^ J : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ y in A, ∑ m, ENNReal.ofReal (g m y) ∂ν₀ := by
          rw [(lintegral_finsetSum Finset.univ (f := fun m y ↦ ENNReal.ofReal (g m y))
            fun m _ ↦ ENNReal.measurable_ofReal.comp (hg_meas m)).symm]
      _ = ∫⁻ y in A, ((M ^ J : ℕ) : ℝ≥0∞)⁻¹ * ∑ m, ENNReal.ofReal (g m y) ∂ν₀ :=
          (lintegral_const_mul _ (Finset.univ.measurable_sum fun m _ ↦
            ENNReal.measurable_ofReal.comp (hg_meas m))).symm
      _ = ∫⁻ y in A, ENNReal.ofReal (gBar y) ∂ν₀ := lintegral_congr fun y ↦ by
          rw [hconst, ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ (hg_pos m y).le),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hMJ_pos.le)]
  have hm_gBar : Measurable (fun y ↦ ENNReal.ofReal (gBar y)) :=
    ENNReal.measurable_ofReal.comp hgBar_meas
  have hac : ∀ m, κ m ≪ κ ∘ₘ μ := fun m ↦ by
    have hac1 : κ m ≪ ν₀ := by rw [hkm m]; exact withDensity_absolutelyContinuous _ _
    refine hac1.trans (by
      rw [hcomp]; refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
      rw [withDensity_apply _ hs, ← lintegral_indicator hs,
        lintegral_eq_zero_iff (hm_gBar.indicator hs)] at h0
      exact measure_mono_null (fun x hx ↦ by simp [hx, hgBar_pos x]) (ae_iff.mp h0))
  have h_rn : ∀ m, (κ m).rnDeriv (κ ∘ₘ μ) =ᵐ[κ m] fun y ↦ ENNReal.ofReal (g m y / gBar y) :=
    fun m ↦ by
      have : IsFiniteMeasure (ν₀.withDensity (fun y ↦ ENNReal.ofReal (g m y))) := by
        rw [← hkm m]; infer_instance
      let q : (Fin K × Bool → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g m y) / ENNReal.ofReal (gBar y)
      have hq : Measurable q := (ENNReal.measurable_ofReal.comp (hg_meas m)).div hm_gBar
      have hwd : (ν₀.withDensity (fun y ↦ ENNReal.ofReal (gBar y))).withDensity q =
          ν₀.withDensity (fun y ↦ ENNReal.ofReal (g m y)) := by
        rw [← withDensity_mul ν₀ hm_gBar hq]; congr 1; ext y
        simp only [Pi.mul_apply, q, div_eq_mul_inv]
        rw [mul_left_comm, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (hgBar_pos y)).ne'
          ENNReal.ofReal_ne_top, mul_one]
      have hrn := ((withDensity_eq_iff hq.aemeasurable (Measure.measurable_rnDeriv _ _).aemeasurable
        (by rw [← setLIntegral_univ, ← withDensity_apply q .univ, hwd]
            exact measure_ne_top _ _)).1 (Measure.eq_withDensity_rnDeriv hq
          Measure.MutuallySingular.zero_left (by rw [zero_add, hwd]))).symm
      rw [← hkm m, ← hcomp] at hrn
      filter_upwards [(hac m).ae_le hrn] with y hy
      rw [hy, ENNReal.ofReal_div_of_pos (hgBar_pos y)]
  have h_gr : ∀ m p y, g p y / g m y = Real.exp (-((∑ q, (y q - √(s q) * S.iqVec p q) ^ 2) -
      ∑ q, (y q - √(s q) * S.iqVec m q) ^ 2) / N0) := fun m p y ↦ by
    have hgp : g p y =
      ((π * N0) ^ K)⁻¹ * Real.exp (-(∑ q, (y q - √(s q) * S.iqVec p q) ^ 2) / N0) := by
      rw [← S.prod_mpaLikelihood_eq_exp hN0 s y p, S.prod_mpaLikelihood_eq]
    have hgm : g m y =
      ((π * N0) ^ K)⁻¹ * Real.exp (-(∑ q, (y q - √(s q) * S.iqVec m q) ^ 2) / N0) := by
      rw [← S.prod_mpaLikelihood_eq_exp hN0 s y m, S.prod_mpaLikelihood_eq]
    rw [hgp, hgm, mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ (mul_pos Real.pi_pos hN0).ne')),
      ← Real.exp_sub]; congr 1; ring
  have h_llr : ∀ m, llr (κ m) (κ ∘ₘ μ) =ᵐ[κ m] fun y ↦ J * Real.log M -
      Real.log (∑ p : Fin J → Fin M, Real.exp (-((∑ q, (y q - √(s q) * S.iqVec p q) ^ 2) -
        ∑ q, (y q - √(s q) * S.iqVec m q) ^ 2) / N0)) := fun m ↦ by
    filter_upwards [h_rn m] with y hy
    change Real.log (((κ m).rnDeriv (κ ∘ₘ μ) y).toReal) = _
    rw [hy, ENNReal.toReal_ofReal (div_nonneg (hg_pos m y).le (hgBar_pos y).le)]
    have hquot : g m y / gBar y = ((M ^ J : ℕ) : ℝ) / (∑ p, g p y / g m y) := by
      simp only [gBar]; rw [← Finset.sum_div]; field_simp [hMJ_pos.ne', (hg_pos m y).ne']
    rw [hquot, Real.log_div hMJ_pos.ne'
      (Finset.sum_pos (fun p _ ↦ div_pos (hg_pos p y) (hg_pos m y)) Finset.univ_nonempty).ne',
      Nat.cast_pow, Real.log_pow]; simp_rw [h_gr m]
  have h_kl : ∀ m, (klDiv (κ m) (κ ∘ₘ μ)).toReal = J * Real.log M - ∫ n, Real.log (∑ p,
      Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0 ∧
      klDiv (κ m) (κ ∘ₘ μ) ≠ ⊤ := fun m ↦ by
    let φ : (Fin K × Bool → ℝ) → (Fin K × Bool → ℝ) := fun n q ↦ √(s q) * S.iqVec m q + n q
    have hφ_meas : Measurable φ :=
      measurable_pi_iff.mpr fun q ↦ measurable_const.add (measurable_pi_apply q)
    have hkm_map : κ m = (awgnRealMeasure K N0).map φ := by
      rw [ssdChannelKernel_apply, ssdConditionalMeasure_eq_map_add]
    let rhs : (Fin K × Bool → ℝ) → ℝ := fun y ↦ J * Real.log M - Real.log (∑ p, Real.exp
      (-((∑ q, (y q - √(s q) * S.iqVec p q) ^ 2) - ∑ q, (y q - √(s q) * S.iqVec m q) ^ 2) / N0))
    have hrhs_comp : (fun n ↦ rhs (φ n)) = fun n ↦ J * Real.log M -
        Real.log (∑ p, Real.exp (-pairwiseNoiseMetric S N0 s (-n) m p)) := by
      ext n; simp only [rhs, φ, pairwiseNoiseMetric_neg_noise]; congr 2
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [neg_div]; congr 1
      have hsub : (∑ q, (√(s q) * S.iqVec m q + n q - √(s q) * S.iqVec p q) ^ 2) -
          ∑ q, (√(s q) * S.iqVec m q + n q - √(s q) * S.iqVec m q) ^ 2 =
          (∑ q, (√(s q) * (S.iqVec m q - S.iqVec p q) + n q) ^ 2) - ∑ q, n q ^ 2 := by
        congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ ?_ <;> ring
      rw [hsub, ← neg_div]
    have hint_log := integrable_log_sum_exp_neg_pairwiseNoiseMetric S hM hN0 s m
    have hint_neg : Integrable (fun n ↦ Real.log (∑ p,
        Real.exp (-pairwiseNoiseMetric S N0 s (-n) m p))) (awgnRealMeasure K N0) := by
      have h' := hint_log; rw [← awgnRealMeasure_map_neg K N0] at h'
      exact h'.comp_aemeasurable measurable_neg.aemeasurable
    have hrhs_cont : Continuous rhs := continuous_const.sub (Continuous.log
      (continuous_finsetSum Finset.univ fun p _ ↦ Continuous.rexp (Continuous.div_const
        (Continuous.neg (Continuous.sub (continuous_finsetSum Finset.univ fun q _ ↦
          ((continuous_apply q).sub continuous_const).pow 2) (continuous_finsetSum Finset.univ
          fun q _ ↦ ((continuous_apply q).sub continuous_const).pow 2))) N0))
      fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    have hrhs_int : Integrable rhs ((awgnRealMeasure K N0).map φ) := by
      rw [integrable_map_measure hrhs_cont.aestronglyMeasurable hφ_meas.aemeasurable]
      change Integrable (fun n ↦ rhs (φ n)) (awgnRealMeasure K N0)
      rw [hrhs_comp]; exact (integrable_const _).sub hint_neg
    refine ⟨?_, klDiv_ne_top (hac m) (Integrable.congr (hkm_map ▸ hrhs_int) (h_llr m).symm)⟩
    rw [toReal_klDiv_of_measure_eq (hac m) (by simp), integral_congr_ae (h_llr m), hkm_map,
      integral_map hφ_meas.aemeasurable hrhs_int.aestronglyMeasurable]
    change (∫ n, rhs (φ n) ∂awgnRealMeasure K N0) = _
    rw [hrhs_comp, integral_sub (integrable_const _) hint_neg, integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_smul]; congr 1
    have hneg_m : AEStronglyMeasurable (fun n ↦ Real.log (∑ p,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p))) ((awgnRealMeasure K N0).map Neg.neg) := by
      rw [awgnRealMeasure_map_neg]; exact hint_log.aestronglyMeasurable
    nth_rw 2 [← awgnRealMeasure_map_neg K N0]
    exact (integral_map measurable_neg.aemeasurable hneg_m).symm
  rw [condAmi_def, channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype]
  simp_rw [uniformMsgMeasure_singleton]
  have hconst : ((M ^ J : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((M ^ J : ℕ) : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hMJ_pos, ENNReal.ofReal_natCast]
  have hterm : ∀ m, klDiv (κ m) (κ ∘ₘ μ) * ((M ^ J : ℕ) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (((M ^ J : ℕ) : ℝ)⁻¹ * (klDiv (κ m) (κ ∘ₘ μ)).toReal) := fun m ↦ by
    rw [mul_comm, hconst]
    nth_rw 1 [← ENNReal.ofReal_toReal (h_kl m).2]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hMJ_pos.le)]
  have hsum_eq : ∑ m, klDiv (κ m) (κ ∘ₘ μ) * ((M ^ J : ℕ) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m, (klDiv (κ m) (κ ∘ₘ μ)).toReal) := by
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      mul_nonneg (inv_nonneg.mpr hMJ_pos.le) ENNReal.toReal_nonneg, Finset.mul_sum]
  rw [hsum_eq, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hMJ_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))]
  simp_rw [fun m ↦ (h_kl m).1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun]
  simp_rw [Fintype.card_fin]
  rw [nsmul_eq_mul, mul_sub]
  have hcancel : ((M ^ J : ℕ) : ℝ)⁻¹ * (((M ^ J : ℕ) : ℝ) * (J * Real.log M)) = J * Real.log M := by
    field_simp [hMJ_pos.ne']
  rw [hcancel, mul_div_assoc, ← Finset.sum_div]; ring

/-- Conditional AMI is bounded above by `J * log₂ M` bits. -/
theorem condAmi_le (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) (s : Fin K × Bool → ℝ) :
    condAmi S N0 s ≤ J * Real.log M / Real.log 2 := by
  rw [condAmi_eq_logSumExp S hM hN0 s]
  have hsub : 0 ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M,
      (∫ n, Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0) / Real.log 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ div_nonneg (integral_nonneg fun n ↦
      (log_sum_exp_neg_pairwiseNoiseMetric_bounds S hM hN0 s n m).1)
        (Real.log_pos (by norm_num)).le)
  linarith

/-- Integrability in the fading gains `s` of the AWGN-averaged log-sum-exp term. -/
theorem integrable_integral_log_sum_exp (S : ScmaCodebookSystem K J N M)
    (hM : 1 ≤ M) {N0 : ℝ} (hN0 : 0 < N0) (m : Fin J → Fin M) :
    Integrable (fun s : Fin K × Bool → ℝ ↦
      ∫ n, Real.log (∑ p : Fin J → Fin M, Real.exp (-pairwiseNoiseMetric S N0 s n m p))
        ∂awgnRealMeasure K N0) (rayleighGainMeasure K) := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hF_meas : StronglyMeasurable (fun x : (Fin K × Bool → ℝ) × (Fin K × Bool → ℝ) ↦
      Real.log (∑ p : Fin J → Fin M, Real.exp (-pairwiseNoiseMetric S N0 x.1 x.2 m p))) := by
    refine Continuous.stronglyMeasurable ?_; simp_rw [pairwiseNoiseMetric_def]
    exact Continuous.log (continuous_finsetSum Finset.univ fun p _ ↦ Continuous.rexp
      (Continuous.neg ((Continuous.sub (continuous_finsetSum Finset.univ fun q _ ↦
        ((((continuous_apply q).comp continuous_fst).sqrt.mul continuous_const).add
          ((continuous_apply q).comp continuous_snd)).pow 2)
        (continuous_finsetSum Finset.univ fun q _ ↦
          ((continuous_apply q).comp continuous_snd).pow 2)).div_const N0)))
      fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  refine (integrable_const (Real.log ((M ^ J : ℕ) : ℝ) + (K : ℝ))).mono'
    hF_meas.integral_prod_right.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
  have hnn : 0 ≤ ∫ n, Real.log (∑ p : Fin J → Fin M,
      Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0 :=
    integral_nonneg fun n ↦ (log_sum_exp_neg_pairwiseNoiseMetric_bounds S hM hN0 s n m).1
  rw [Real.norm_of_nonneg hnn]
  calc ∫ n, Real.log (∑ p, Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0
      ≤ ∫ n, (Real.log ((M ^ J : ℕ) : ℝ) + (∑ q : Fin K × Bool, n q ^ 2) / N0)
          ∂awgnRealMeasure K N0 :=
        integral_mono (integrable_log_sum_exp_neg_pairwiseNoiseMetric S hM hN0 s m)
          ((integrable_const _).add ((integrable_sum_sq_awgn K N0).div_const N0))
          (fun n ↦ (log_sum_exp_neg_pairwiseNoiseMetric_bounds S hM hN0 s n m).2)
    _ = Real.log ((M ^ J : ℕ) : ℝ) + (K : ℝ) := by
        rw [integral_add (integrable_const _) ((integrable_sum_sq_awgn K N0).div_const N0),
          integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
          integral_div, integral_sum_sq_awgnRealMeasure K hN0.le, mul_div_cancel_right₀ _ hN0.ne']

/-- Conditional AMI is strongly measurable as a function of the fading gains `s`. -/
theorem stronglyMeasurable_condAmi (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) : StronglyMeasurable (condAmi S N0) := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have heq : condAmi S N0 = fun s ↦ J * Real.log M / Real.log 2 - ((M ^ J : ℕ) : ℝ)⁻¹ *
      ∑ m : Fin J → Fin M, (∫ n, Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0) / Real.log 2 := by
    ext s; exact condAmi_eq_logSumExp S hM hN0 s
  rw [heq]; simp_rw [div_eq_mul_inv]
  refine stronglyMeasurable_const.sub
    ((Finset.stronglyMeasurable_fun_sum Finset.univ fun m _ ↦ ?_).const_mul _)
  have hF_meas : StronglyMeasurable (Function.uncurry fun s n : Fin K × Bool → ℝ ↦
      Real.log (∑ p : Fin J → Fin M, Real.exp (-pairwiseNoiseMetric S N0 s n m p))) := by
    refine Continuous.stronglyMeasurable ?_; simp_rw [Function.uncurry_def, pairwiseNoiseMetric_def]
    exact Continuous.log (continuous_finsetSum Finset.univ fun p _ ↦ Continuous.rexp
      (Continuous.neg ((Continuous.sub (continuous_finsetSum Finset.univ fun q _ ↦
        ((((continuous_apply q).comp continuous_fst).sqrt.mul continuous_const).add
          ((continuous_apply q).comp continuous_snd)).pow 2)
        (continuous_finsetSum Finset.univ fun q _ ↦
          ((continuous_apply q).comp continuous_snd).pow 2)).div_const N0)))
      fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  exact (hF_meas.integral_prod_right (ν := awgnRealMeasure K N0)).mul_const (Real.log 2)⁻¹

/-- Average mutual information expressed as the exact expectation formula in Eq. (7). -/
theorem ami_eq_expectation (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) :
    ami S N0 = J * Real.log M / Real.log 2 - ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M,
      (∫ s, ∫ n, Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0
        ∂rayleighGainMeasure K) / Real.log 2 := by
  rw [ami_def]; simp_rw [condAmi_eq_logSumExp S hM hN0]
  have hint_m : ∀ m, Integrable (fun s ↦ (∫ n, Real.log (∑ p : Fin J → Fin M,
      Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0) / Real.log 2)
      (rayleighGainMeasure K) := fun m ↦
    (integrable_integral_log_sum_exp S hM hN0 m).div_const (Real.log 2)
  have hint_sum := (integrable_finsetSum Finset.univ fun m _ ↦ hint_m m).const_mul
    ((M ^ J : ℕ) : ℝ)⁻¹
  rw [integral_sub (integrable_const _) hint_sum, integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
    integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
  simp_rw [integral_div]

/-- AMI is nonnegative. -/
theorem ami_nonneg (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : 0 ≤ ami S N0 := by
  rw [ami_def]; exact integral_nonneg fun s ↦ condAmi_nonneg S N0 s

/-- AMI is bounded above by `J * log₂ M` bits. -/
theorem ami_le (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M) {N0 : ℝ} (hN0 : 0 < N0) :
    ami S N0 ≤ J * Real.log M / Real.log 2 := by
  rw [ami_eq_expectation S hM hN0]
  have hsub : 0 ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M,
      (∫ s, ∫ n, Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0
        ∂rayleighGainMeasure K) / Real.log 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ div_nonneg (integral_nonneg fun s ↦
      integral_nonneg fun n ↦ (log_sum_exp_neg_pairwiseNoiseMetric_bounds S hM hN0 s n m).1)
      (Real.log_pos (by norm_num)).le)
  linarith

/-- Canonical `1`-resource, `1`-user, `M = 2` antipodal codebook `{-1, +1}`. -/
def antipodalSystem1x1 : ScmaCodebookSystem 1 1 1 2 where
  graph := { supp := fun _ ↦ Function.Embedding.refl (Fin 1) }
  userCode _ m _ := if m = 0 then -1 else 1

/-- Definitional unfolding of `antipodalSystem1x1`. -/
theorem antipodalSystem1x1_def :
    antipodalSystem1x1 =
      { graph := { supp := fun _ ↦ Function.Embedding.refl (Fin 1) }
        userCode := fun _ m _ ↦ if m = 0 then -1 else 1 } := by rfl

private lemma antipodalSystem1x1_iqVec_apply (m : Fin 1 → Fin 2) (q : Fin 1 × Bool) :
    antipodalSystem1x1.iqVec m q = if q.2 then 0 else if m 0 = 0 then -1 else 1 := by
  rcases q with ⟨k, l⟩; have hk : k = 0 := Subsingleton.elim _ _; subst hk
  cases l <;> simp [antipodalSystem1x1, ScmaCodebookSystem.iqVec_apply,
    ScmaCodebookSystem.superimposedComplex_apply, ScmaCodebookSystem.sparseCodeword_apply] <;>
    split_ifs <;> simp

/-- The I/Q vector map of `antipodalSystem1x1` is injective. -/
theorem antipodalSystem1x1_iqVec_injective : Function.Injective antipodalSystem1x1.iqVec := by
  intro m₁ m₂ h; ext j; rw [Subsingleton.elim j 0]
  have h0 := congr_fun h (0, false)
  rw [antipodalSystem1x1_iqVec_apply, antipodalSystem1x1_iqVec_apply] at h0
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  rcases (by omega : m₁ 0 = 0 ∨ m₁ 0 = 1) with h1 | h1 <;>
    rcases (by omega : m₂ 0 = 0 ∨ m₂ 0 = 1) with h2 | h2 <;> simp_all <;> norm_num at h0

private lemma antipodalSystem1x1_other_sq (m : Fin 1 → Fin 2) :
    let m' : Fin 1 → Fin 2 := fun _ ↦ if m 0 = 0 then 1 else 0
    m' ≠ m ∧ (Finset.univ.erase m : Finset (Fin 1 → Fin 2)) = {m'} ∧
      ∑ q : Fin 1 × Bool, (antipodalSystem1x1.iqVec m' q - antipodalSystem1x1.iqVec m q) ^ 2 =
        4 := by
  intro m'
  have hm' : m' ≠ m := fun heq ↦ by
    have h0 := congr_fun heq 0; simp only [m'] at h0; split_ifs at h0 <;> omega
  refine ⟨hm', ?_, ?_⟩
  · ext p; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ hm'⟩
    ext j; rw [Subsingleton.elim j 0]
    rcases (by omega : p 0 = 0 ∨ p 0 = 1) with h1 | h1 <;>
      rcases (by omega : m 0 = 0 ∨ m 0 = 1) with h2 | h2
    · exfalso; apply hp; ext k; rw [Subsingleton.elim k 0, h1, h2]
    · simp [m', h1, h2]
    · simp [m', h1, h2]
    · exfalso; apply hp; ext k; rw [Subsingleton.elim k 0, h1, h2]
  · rw [Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fintype.sum_bool, antipodalSystem1x1_iqVec_apply, antipodalSystem1x1_iqVec_apply,
      antipodalSystem1x1_iqVec_apply, antipodalSystem1x1_iqVec_apply]
    rcases (by omega : m 0 = 0 ∨ m 0 = 1) with hm0 | hm0 <;> simp [m', hm0] <;> norm_num

private lemma integral_neg_pairwiseNoiseMetric_awgn (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (_hN0 : 0 < N0) (s : Fin K × Bool → ℝ) (hs : ∀ q, 0 ≤ s q) (m p : Fin J → Fin M) :
    ∫ n, (-pairwiseNoiseMetric S N0 s n m p) ∂awgnRealMeasure K N0 =
      -(∑ q : Fin K × Bool, s q * (S.iqVec p q - S.iqVec m q) ^ 2) / N0 := by
  have hrew : (fun n : Fin K × Bool → ℝ ↦ -pairwiseNoiseMetric S N0 s n m p) = fun n ↦
      -(∑ q : Fin K × Bool, (s q * (S.iqVec p q - S.iqVec m q) ^ 2 +
        2 * Real.sqrt (s q) * (S.iqVec p q - S.iqVec m q) * n q)) / N0 := by
    ext n; rw [pairwiseNoiseMetric_def, neg_div, ← Finset.sum_sub_distrib]
    congr 1; congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [add_sq, mul_pow, Real.sq_sqrt (hs q)]; ring
  have hint_q : ∀ q, Integrable (fun n : Fin K × Bool → ℝ ↦ s q * (S.iqVec p q - S.iqVec m q) ^ 2 +
      2 * Real.sqrt (s q) * (S.iqVec p q - S.iqVec m q) * n q) (awgnRealMeasure K N0) := fun q ↦
    (integrable_const _).add ((integrable_coord_awgn K N0 q).const_mul _)
  have hq : ∀ q, ∫ n : Fin K × Bool → ℝ, (s q * (S.iqVec p q - S.iqVec m q) ^ 2 +
      2 * Real.sqrt (s q) * (S.iqVec p q - S.iqVec m q) * n q) ∂awgnRealMeasure K N0 =
      s q * (S.iqVec p q - S.iqVec m q) ^ 2 := fun q ↦ by
    rw [integral_add (integrable_const _) ((integrable_coord_awgn K N0 q).const_mul _),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul, integral_coord_awgn, mul_zero, add_zero]
  rw [hrew, integral_div, integral_neg, integral_finsetSum Finset.univ fun q _ ↦ hint_q q]
  simp_rw [hq]

/-- Source-note discrepancy check for literal Eq. (7) (`main.tex:416`) excluding `p = m`. -/
theorem not_ami_eq_literal_line416 :
    ami antipodalSystem1x1 1 ≠ (1 : ℕ) * Real.log (2 : ℕ) / Real.log 2 - ((2 ^ 1 : ℕ) : ℝ)⁻¹ *
      ∑ m : Fin 1 → Fin 2, (∫ s, ∫ n, Real.log (∑ p ∈ Finset.univ.erase m,
        Real.exp (-pairwiseNoiseMetric antipodalSystem1x1 1 s n m p))
        ∂awgnRealMeasure 1 1 ∂rayleighGainMeasure 1) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hami_le : ami antipodalSystem1x1 1 ≤ 1 := by
    simpa [div_self hlog2.ne'] using ami_le antipodalSystem1x1 (by norm_num) zero_lt_one
  have h_off : ∀ m : Fin 1 → Fin 2, ∫ s, ∫ n, Real.log (∑ p ∈ Finset.univ.erase m,
      Real.exp (-pairwiseNoiseMetric antipodalSystem1x1 1 s n m p))
      ∂awgnRealMeasure 1 1 ∂rayleighGainMeasure 1 = -4 := fun m ↦ by
    let m' : Fin 1 → Fin 2 := fun _ ↦ if m 0 = 0 then 1 else 0
    rcases antipodalSystem1x1_other_sq m with ⟨_, herase, hsq⟩
    simp_rw [herase, Finset.sum_singleton, Real.log_exp]
    have hae : (fun s : Fin 1 × Bool → ℝ ↦ ∫ n, (-pairwiseNoiseMetric antipodalSystem1x1 1 s n m m')
        ∂awgnRealMeasure 1 1) =ᵐ[rayleighGainMeasure 1] fun s ↦ -4 * s (0, false) := by
      filter_upwards [ae_nonneg_rayleighGainMeasure 1] with s hs
      rw [integral_neg_pairwiseNoiseMetric_awgn antipodalSystem1x1 zero_lt_one s hs]
      rw [Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fintype.sum_bool] at hsq ⊢
      have htrue : (antipodalSystem1x1.iqVec m' (0, true) -
          antipodalSystem1x1.iqVec m (0, true)) ^ 2 = 0 := by
        rw [antipodalSystem1x1_iqVec_apply, antipodalSystem1x1_iqVec_apply]; simp
      have hfalse : (antipodalSystem1x1.iqVec m' (0, false) -
          antipodalSystem1x1.iqVec m (0, false)) ^ 2 = 4 := by
        linarith
      rw [htrue, hfalse]; ring
    rw [integral_congr_ae hae, integral_const_mul, integral_coord_rayleigh, mul_one]
  simp_rw [h_off]; intro heq
  have hrhs : (1 : ℕ) * Real.log (2 : ℕ) / Real.log 2 -
      ((2 ^ 1 : ℕ) : ℝ)⁻¹ * ∑ _m : Fin 1 → Fin 2, (-4 : ℝ) / Real.log 2 =
      1 + 4 / Real.log 2 := by simp [Fintype.card_fin]; field_simp [hlog2.ne']; ring
  rw [hrhs] at heq; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hlog2]

end AmiDefinitions

/-! ### 2. AMI Upper Bound (Lemma 1) -/

section AmiUpperBound

variable {K J N M : ℕ}

/-- Literal Eq. (9) upper bound from `main.tex:437`, which omits the `(M^J)⁻¹` averaging factor. -/
def paperAmiUpperBound (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  J * Real.log M / Real.log 2 - ∑ m : Fin J → Fin M, Real.log (∑ p : Fin J → Fin M,
    Real.exp (-(∑ q : Fin K × Bool, (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) / Real.log 2

/-- Definitional unfolding of `paperAmiUpperBound`. -/
theorem paperAmiUpperBound_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    paperAmiUpperBound S N0 = J * Real.log M / Real.log 2 - ∑ m : Fin J → Fin M,
      Real.log (∑ p : Fin J → Fin M, Real.exp (-(∑ q : Fin K × Bool,
        (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) / Real.log 2 := by rfl

/-- Repaired Lemma 1 AMI upper bound with the `(M^J)⁻¹` message-averaging factor. -/
def amiUpperBound (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  J * Real.log M / Real.log 2 - ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M,
    Real.log (∑ p : Fin J → Fin M, Real.exp (-(∑ q : Fin K × Bool,
      (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) / Real.log 2

/-- Definitional unfolding of `amiUpperBound`. -/
theorem amiUpperBound_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    amiUpperBound S N0 = J * Real.log M / Real.log 2 - ((M ^ J : ℕ) : ℝ)⁻¹ *
      ∑ m : Fin J → Fin M, Real.log (∑ p : Fin J → Fin M, Real.exp (-(∑ q : Fin K × Bool,
        (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) / Real.log 2 := by rfl

/-- Source-note discrepancy check for literal Eq. (9) (`main.tex:437`): on `antipodalSystem1x1` at
`N_0 = 8`, `paperAmiUpperBound` is strictly negative whereas `0 ≤ ami`. -/
theorem not_ami_le_paperAmiUpperBound :
    ¬ ami antipodalSystem1x1 8 ≤ paperAmiUpperBound antipodalSystem1x1 8 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hami_nn : 0 ≤ ami antipodalSystem1x1 8 := ami_nonneg antipodalSystem1x1 8
  have hterm : ∀ m : Fin 1 → Fin 2, Real.log 2 < 2 * Real.log (∑ p : Fin 1 → Fin 2,
      Real.exp (-(∑ q : Fin 1 × Bool,
        (antipodalSystem1x1.iqVec p q - antipodalSystem1x1.iqVec m q) ^ 2) / 8)) := fun m ↦ by
    rcases antipodalSystem1x1_other_sq m with ⟨hm', _, hsq_m'⟩
    have hpair := Finset.add_le_sum (f := fun p ↦ Real.exp (-(∑ q : Fin 1 × Bool,
      (antipodalSystem1x1.iqVec p q - antipodalSystem1x1.iqVec m q) ^ 2) / 8))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ m)
      (Finset.mem_univ (fun _ ↦ if m 0 = 0 then 1 else 0)) hm'.symm
    have hself : Real.exp (-(∑ q : Fin 1 × Bool,
        (antipodalSystem1x1.iqVec m q - antipodalSystem1x1.iqVec m q) ^ 2) / 8) = 1 := by simp
    rw [hself, hsq_m', show -(4 : ℝ) / 8 = -1 / 2 by norm_num] at hpair
    have hexp_gt : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)]
    have hsq_gt : (2 : ℝ) < (∑ p : Fin 1 → Fin 2, Real.exp (-(∑ q : Fin 1 × Bool,
        (antipodalSystem1x1.iqVec p q - antipodalSystem1x1.iqVec m q) ^ 2) / 8)) ^ 2 := by nlinarith
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num) hsq_gt
  have hpaper_neg : paperAmiUpperBound antipodalSystem1x1 8 < 0 := by
    rw [paperAmiUpperBound_def]
    have hsum_gt : 2 * Real.log 2 < 2 * ∑ m : Fin 1 → Fin 2, Real.log (∑ p : Fin 1 → Fin 2,
        Real.exp (-(∑ q : Fin 1 × Bool,
          (antipodalSystem1x1.iqVec p q - antipodalSystem1x1.iqVec m q) ^ 2) / 8)) := by
      have h0 : ∑ _m : Fin 1 → Fin 2, Real.log 2 = 2 * Real.log 2 := by simp [Fintype.card_fin]
      rw [← h0, Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ hterm m
    have hdiv : 1 < (∑ m : Fin 1 → Fin 2, Real.log (∑ p : Fin 1 → Fin 2,
        Real.exp (-(∑ q : Fin 1 × Bool,
          (antipodalSystem1x1.iqVec p q -
            antipodalSystem1x1.iqVec m q) ^ 2) / 8))) / Real.log 2 := by
      rw [one_lt_div hlog2]; linarith
    have hJ : ((1 : ℕ) : ℝ) * Real.log (2 : ℕ) / Real.log 2 = 1 := by simp [div_self hlog2.ne']
    rw [hJ, ← Finset.sum_div]; linarith
  linarith

/-- The repaired Lemma 1 upper bound is nonnegative whenever `1 ≤ M` and `0 ≤ N_0`. -/
theorem amiUpperBound_nonneg (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) : 0 ≤ amiUpperBound S N0 := by
  rw [amiUpperBound_def]; have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  have hterm : ∀ m : Fin J → Fin M, Real.log (∑ p : Fin J → Fin M,
      Real.exp (-(∑ q : Fin K × Bool, (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) ≤
      J * Real.log M := fun m ↦ by
    have hpos : 0 < ∑ p : Fin J → Fin M, Real.exp (-(∑ q, (S.iqVec p q - S.iqVec m q) ^ 2) / N0) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hle : ∑ p : Fin J → Fin M, Real.exp (-(∑ q, (S.iqVec p q - S.iqVec m q) ^ 2) / N0) ≤
        ((M ^ J : ℕ) : ℝ) := by
      calc ∑ p : Fin J → Fin M, Real.exp (-(∑ q, (S.iqVec p q - S.iqVec m q) ^ 2) / N0)
          ≤ ∑ _p : Fin J → Fin M, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
              (Finset.sum_nonneg (s := Finset.univ) fun _ _ ↦ sq_nonneg _)) hN0)
        _ = ((M ^ J : ℕ) : ℝ) := by simp [Fintype.card_fin]
    exact (Real.log_le_log hpos hle).trans (by rw [Nat.cast_pow, Real.log_pow])
  have hsum : ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M, Real.log (∑ p : Fin J → Fin M,
      Real.exp (-(∑ q : Fin K × Bool, (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) / Real.log 2 ≤
      J * Real.log M / Real.log 2 := by
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hlog2]
    calc ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M, Real.log (∑ p : Fin J → Fin M,
            Real.exp (-(∑ q : Fin K × Bool, (S.iqVec p q - S.iqVec m q) ^ 2) / N0))
        ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ _m : Fin J → Fin M, (J * Real.log M) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m) (by positivity)
      _ = J * Real.log M := by
          simp only [Nat.cast_pow, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
            Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
          field_simp [hMJ.ne']
  linarith

/-- The repaired Lemma 1 upper bound does not exceed `J * log₂ M` bits. -/
theorem amiUpperBound_le (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M) (N0 : ℝ) :
    amiUpperBound S N0 ≤ J * Real.log M / Real.log 2 := by
  rw [amiUpperBound_def]
  have hsub : 0 ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M, Real.log (∑ p : Fin J → Fin M,
      Real.exp (-(∑ q : Fin K × Bool, (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) / Real.log 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦
      div_nonneg (Real.log_nonneg ?_) (Real.log_pos (by norm_num)).le)
    have h1 := Finset.single_le_sum (f := fun p ↦ Real.exp (-(∑ q : Fin K × Bool,
      (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ m)
    simpa using h1
  linarith

/-- Lemma 1: AMI is bounded above by the repaired `amiUpperBound` (`0 < N_0`, `1 ≤ M`). -/
theorem ami_le_amiUpperBound (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) : ami S N0 ≤ amiUpperBound S N0 := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  rw [ami_eq_expectation S hM hN0, amiUpperBound_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
    div_le_div_of_nonneg_right ?_ hlog2.le) (by positivity)) _
  have hconv : ConvexOn ℝ Set.univ (Finset.univ : Finset (Fin J → Fin M)).logSumExp :=
    Finset.convexOn_univ_logSumExp Finset.univ_nonempty
  have hcont : Continuous (Finset.univ : Finset (Fin J → Fin M)).logSumExp := by
    have : (Finset.univ : Finset (Fin J → Fin M)).logSumExp =
        fun x ↦ Real.log (∑ p : Fin J → Fin M, Real.exp (x p)) := by
          ext x; exact Finset.logSumExp_def _ x
    rw [this]; exact Continuous.log (continuous_finsetSum Finset.univ fun p _ ↦
      Continuous.rexp (continuous_apply p)) fun _ ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hs_step : ∀ s : Fin K × Bool → ℝ, (∀ q, 0 ≤ s q) →
      (Finset.univ : Finset (Fin J → Fin M)).logSumExp
          (fun p ↦ -(∑ q : Fin K × Bool, s q * (S.iqVec p q - S.iqVec m q) ^ 2) / N0) ≤
        ∫ n, Real.log (∑ p : Fin J → Fin M,
          Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0 := fun s hs ↦ by
    let fn : (Fin K × Bool → ℝ) → (Fin J → Fin M) → ℝ := fun n p ↦
      -pairwiseNoiseMetric S N0 s n m p
    have hfn_int_p : ∀ p, Integrable (fun n ↦ fn n p) (awgnRealMeasure K N0) := fun p ↦ by
      have hrew : (fun n ↦ fn n p) = fun n ↦ -(∑ q : Fin K × Bool, (s q *
          (S.iqVec p q - S.iqVec m q) ^ 2 + 2 * Real.sqrt (s q) *
            (S.iqVec p q - S.iqVec m q) * n q)) / N0 := by
        ext n; dsimp only [fn]; rw [pairwiseNoiseMetric_def, neg_div, ← Finset.sum_sub_distrib]
        congr 1; congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [add_sq, mul_pow, Real.sq_sqrt (hs q)]; ring
      rw [hrew]; exact ((integrable_finsetSum Finset.univ fun q _ ↦
        (integrable_const _).add ((integrable_coord_awgn K N0 q).const_mul _)).neg).div_const N0
    have hcomp_int : Integrable ((Finset.univ : Finset (Fin J → Fin M)).logSumExp ∘ fn)
        (awgnRealMeasure K N0) := by
      simpa only [Function.comp_def, Finset.logSumExp_def] using
        integrable_log_sum_exp_neg_pairwiseNoiseMetric S hM hN0 s m
    have hj1 := hconv.map_integral_le hcont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (integrable_pi_iff.mpr hfn_int_p)
      hcomp_int
    have heval : ∫ n, fn n ∂awgnRealMeasure K N0 =
        fun p ↦ -(∑ q : Fin K × Bool, s q * (S.iqVec p q - S.iqVec m q) ^ 2) / N0 := by
      ext p; rw [eval_integral hfn_int_p p]
      exact integral_neg_pairwiseNoiseMetric_awgn S hN0 s hs m p
    rw [heval] at hj1; simpa only [Function.comp_def, Finset.logSumExp_def] using hj1
  let gs : (Fin K × Bool → ℝ) → (Fin J → Fin M) → ℝ := fun s p ↦
    -(∑ q : Fin K × Bool, s q * (S.iqVec p q - S.iqVec m q) ^ 2) / N0
  have hgs_int_p : ∀ p, Integrable (fun s ↦ gs s p) (rayleighGainMeasure K) := fun p ↦
    ((integrable_finsetSum Finset.univ fun q _ ↦
      (integrable_coord_rayleigh K q).mul_const _).neg).div_const N0
  have hcomp_s_int : Integrable ((Finset.univ : Finset (Fin J → Fin M)).logSumExp ∘ gs)
      (rayleighGainMeasure K) := by
    have hcont_s : Continuous ((Finset.univ : Finset (Fin J → Fin M)).logSumExp ∘ gs) :=
      hcont.comp (continuous_pi fun p ↦ (Continuous.neg (continuous_finsetSum Finset.univ fun q _ ↦
        (continuous_apply q).mul continuous_const)).div_const N0)
    refine ((integrable_const (Real.log ((M ^ J : ℕ) : ℝ))).add (integrable_finsetSum Finset.univ
      fun p _ ↦ (hgs_int_p p).norm)).mono' hcont_s.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hge0 : 0 ≤ (Finset.univ : Finset (Fin J → Fin M)).logSumExp (gs s) := by
      rw [Finset.logSumExp_def]; refine Real.log_nonneg ?_
      have h1 := Finset.single_le_sum (f := fun p ↦ Real.exp (gs s p))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ m)
      simpa [gs] using h1
    have hsup := Finset.logSumExp_le_sup'_add_log_card
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin J → Fin M)).Nonempty) (gs s)
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty (gs s) ≤ ∑ p : Fin J → Fin M, |gs s p| :=
      Finset.sup'_le _ _ fun p _ ↦ (le_abs_self (gs s p)).trans (Finset.single_le_sum
        (f := fun p ↦ |gs s p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))
    rw [Function.comp_apply, Real.norm_of_nonneg hge0]
    simpa [Fintype.card_fin] using
      (hsup.trans (add_le_add_left hsup_le _)).trans_eq (add_comm _ _)
  have hj2 := hconv.map_integral_le hcont.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (integrable_pi_iff.mpr hgs_int_p)
    hcomp_s_int
  have heval_s : ∫ s, gs s ∂rayleighGainMeasure K =
      fun p ↦ -(∑ q : Fin K × Bool, (S.iqVec p q - S.iqVec m q) ^ 2) / N0 := by
    ext p; rw [eval_integral hgs_int_p p]; simp only [gs, integral_div, integral_neg]
    rw [integral_finsetSum Finset.univ fun q _ ↦ (integrable_coord_rayleigh K q).mul_const _]
    simp_rw [integral_mul_const, integral_coord_rayleigh, one_mul]
  rw [heval_s, Finset.logSumExp_def] at hj2
  exact hj2.trans (integral_mono_ae (by simpa only [Function.comp_def] using hcomp_s_int)
    (integrable_integral_log_sum_exp S hM hN0 m) (by
      filter_upwards [ae_nonneg_rayleighGainMeasure K] with s hs
      simpa only [Function.comp_def, gs] using hs_step s hs))

/-- As `N_0 → ∞`, the AMI converges to `0`. -/
theorem tendsto_ami_atTop (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M) :
    Tendsto (ami S) atTop (𝓝 0) := by
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  have h_ub : Tendsto (amiUpperBound S) atTop (𝓝 0) := by
    have hterm : ∀ m p : Fin J → Fin M, Tendsto (fun N0 : ℝ ↦ Real.exp (-(∑ q : Fin K × Bool,
        (S.iqVec p q - S.iqVec m q) ^ 2) / N0)) atTop (𝓝 1) := fun m p ↦ by
      have h0 : Tendsto (fun N0 : ℝ ↦ -(∑ q : Fin K × Bool,
          (S.iqVec p q - S.iqVec m q) ^ 2) / N0) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_id
      simpa using h0.rexp
    have hsum : ∀ m : Fin J → Fin M, Tendsto (fun N0 : ℝ ↦ Real.log (∑ p : Fin J → Fin M,
        Real.exp (-(∑ q : Fin K × Bool, (S.iqVec p q - S.iqVec m q) ^ 2) / N0)))
        atTop (𝓝 (J * Real.log M)) := fun m ↦ by
      have ht := tendsto_finsetSum Finset.univ fun p _ ↦ hterm m p
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at ht
      simpa [Nat.cast_pow, Real.log_pow] using ht.log (by positivity)
    have htot := (tendsto_const_nhds (x := (J : ℝ) * Real.log M / Real.log 2)).sub
      ((tendsto_const_nhds (x := ((M ^ J : ℕ) : ℝ)⁻¹)).mul
        (tendsto_finsetSum Finset.univ fun m _ ↦ (hsum m).div_const (Real.log 2)))
    have heq : (J : ℝ) * Real.log M / Real.log 2 - ((M ^ J : ℕ) : ℝ)⁻¹ *
        ∑ _m : Fin J → Fin M, (J * Real.log M) / Real.log 2 = 0 := by
      simp [Fintype.card_fin]; field_simp [hMJ.ne']; ring
    rw [heq] at htot
    exact htot.congr fun N0 ↦ (amiUpperBound_def S N0).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
    (Eventually.of_forall fun N0 ↦ ami_nonneg S N0)
    (eventually_atTop.mpr ⟨1, fun N0 hN0 ↦ ami_le_amiUpperBound S hM (by linarith)⟩)

end AmiUpperBound

end Papers.arxiv_2308_13330

end
