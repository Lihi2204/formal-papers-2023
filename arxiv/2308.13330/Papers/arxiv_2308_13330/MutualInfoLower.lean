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

public import Papers.arxiv_2308_13330.MutualInfo

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# AMI Lower Bounds, Asymptotic Limits, and Design Metrics for SSD-SCMA

This module formalizes the AMI lower bounds for SSD-SCMA (Lemma 2) and conventional SCMA
(Remark 1), high/low-SNR asymptotic limits and swapped-limit counterexamples (Remark 2), and
mother-constellation / bit-labeling design metrics (`arXiv:2308.13330v1`, Sections III-A and IV-A).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2308_13330

/-! ### 3. AMI Lower Bound (Lemma 2) and C-SCMA Lower Bound (Remark 1) -/

section AmiLowerBound

variable {K J N M : ℕ}

/-- Pairwise factor `γ_{k,m,p}` in Eq. (12) of the paper (with `4 N_0`). -/
def amiLowerBoundGamma (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) (k : Fin K) : ℝ :=
  ∏ l : Bool, (1 + (S.iqVec m (k, l) - S.iqVec p (k, l)) ^ 2 / (4 * N0))⁻¹

/-- Definitional unfolding of `amiLowerBoundGamma`. -/
theorem amiLowerBoundGamma_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) (k : Fin K) :
    amiLowerBoundGamma S N0 m p k =
      ∏ l : Bool, (1 + (S.iqVec m (k, l) - S.iqVec p (k, l)) ^ 2 / (4 * N0))⁻¹ := by rfl

/-- Colliding-user form of `γ_{k,m,p}` matching Eq. (12) (`main.tex:481`). -/
theorem amiLowerBoundGamma_eq_sum_resourceUsers (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) (k : Fin K) :
    amiLowerBoundGamma S N0 m p k =
      (1 + |∑ j ∈ S.graph.resourceUsers k,
          ((S.sparseCodeword j (m j) k).re - (S.sparseCodeword j (p j) k).re)| ^ 2 /
        (4 * N0))⁻¹ *
      (1 + |∑ j ∈ S.graph.resourceUsers k,
          ((S.sparseCodeword j (m j) k).im - (S.sparseCodeword j (p j) k).im)| ^ 2 /
        (4 * N0))⁻¹ := by
  rw [amiLowerBoundGamma_def, Fintype.prod_bool, S.iqVec_false, S.iqVec_false,
    S.iqVec_true, S.iqVec_true, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    sq_abs, sq_abs, mul_comm]

/-- Tight pairwise factor `γ_{k,m,p}` with `2 N_0` before relaxing to `4 N_0`. -/
def amiLowerBoundTightGamma (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) (k : Fin K) : ℝ :=
  ∏ l : Bool, (1 + (S.iqVec m (k, l) - S.iqVec p (k, l)) ^ 2 / (2 * N0))⁻¹

/-- Definitional unfolding of `amiLowerBoundTightGamma`. -/
theorem amiLowerBoundTightGamma_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) (k : Fin K) :
    amiLowerBoundTightGamma S N0 m p k =
      ∏ l : Bool, (1 + (S.iqVec m (k, l) - S.iqVec p (k, l)) ^ 2 / (2 * N0))⁻¹ := by rfl

/-- Lemma 2 AMI lower bound `I_{LB}` in Eq. (11) (`main.tex:475`). -/
def amiLowerBound (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  2 * J * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
    Real.log (∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
      ∏ k : Fin K, amiLowerBoundGamma S N0 m p k) / Real.log 2

/-- Definitional unfolding of `amiLowerBound`. -/
theorem amiLowerBound_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    amiLowerBound S N0 = 2 * J * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
      Real.log (∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, amiLowerBoundGamma S N0 m p k) / Real.log 2 := by rfl

/-- Tighter Lemma 2 AMI lower bound using `2 N_0` instead of `4 N_0`. -/
def amiLowerBoundTight (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  2 * J * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
    Real.log (∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
      ∏ k : Fin K, amiLowerBoundTightGamma S N0 m p k) / Real.log 2

/-- Definitional unfolding of `amiLowerBoundTight`. -/
theorem amiLowerBoundTight_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    amiLowerBoundTight S N0 = 2 * J * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
      Real.log (∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, amiLowerBoundTightGamma S N0 m p k) / Real.log 2 := by rfl

/-- Conventional SCMA (C-SCMA) pairwise factor `γ_{k,m,p}` in Eq. (18) (`main.tex:561`). -/
def cscmaAmiLowerBoundGamma (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) (k : Fin K) : ℝ :=
  (1 + ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (4 * N0))⁻¹

/-- Definitional unfolding of `cscmaAmiLowerBoundGamma`. -/
theorem cscmaAmiLowerBoundGamma_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) (k : Fin K) :
    cscmaAmiLowerBoundGamma S N0 m p k =
      (1 + ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (4 * N0))⁻¹ := by rfl

/-- Remark 1 AMI lower bound for conventional SCMA (`main.tex:557-562`). -/
def cscmaAmiLowerBound (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  2 * J * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
    Real.log (∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
      ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k) / Real.log 2

/-- Definitional unfolding of `cscmaAmiLowerBound`. -/
theorem cscmaAmiLowerBound_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    cscmaAmiLowerBound S N0 = 2 * J * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
      Real.log (∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k) / Real.log 2 := by rfl

private lemma jensen_log_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f μ)
    (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) (hc : 0 < ∫ x, f x ∂μ) :
    ∫ x, Real.log (f x) ∂μ ≤ Real.log (∫ x, f x ∂μ) := by
  set c := ∫ x, f x ∂μ
  have hpt : ∀ x, Real.log (f x) ≤ f x / c + (Real.log c - 1) := fun x ↦ by
    have := Real.log_le_sub_one_of_pos (div_pos (hf_pos x) hc)
    rw [Real.log_div (hf_pos x).ne' hc.ne'] at this; linarith
  calc ∫ x, Real.log (f x) ∂μ
      ≤ ∫ x, (f x / c + (Real.log c - 1)) ∂μ :=
        integral_mono hlog_int ((hf_int.div_const c).add (integrable_const _)) hpt
    _ = Real.log c := by
        rw [integral_add (hf_int.div_const c) (integrable_const _), integral_div,
          div_self hc.ne', integral_const, Measure.real_def, measure_univ,
          ENNReal.toReal_one, one_smul]; ring

private lemma finset_avg_log_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) :
    ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, Real.log (f i) ≤
      Real.log (((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, f i) := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℕ) := by positivity
  set c := ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, f i
  have hc : 0 < c := mul_pos (inv_pos.mpr hN) (Finset.sum_pos (fun i _ ↦ hf i) Finset.univ_nonempty)
  have hpt : ∀ i, Real.log (f i) ≤ f i / c + (Real.log c - 1) := fun i ↦ by
    have := Real.log_le_sub_one_of_pos (div_pos (hf i) hc)
    rw [Real.log_div (hf i).ne' hc.ne'] at this; linarith
  calc ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, Real.log (f i)
      ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, (f i / c + (Real.log c - 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
    _ = Real.log c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_add]
        have h1 : ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ((∑ i, f i) / c) = 1 := by
          simp only [c]; field_simp [hN.ne', (Finset.sum_pos (fun i _ ↦ hf i)
            Finset.univ_nonempty).ne']
        have h2 : ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
            ((Fintype.card ι : ℕ) * (Real.log c - 1)) = Real.log c - 1 := by field_simp [hN.ne']
        rw [h1, h2]; ring

private lemma gaussian_exp_shift_integral (a : ℝ) {N0 : ℝ} (hN0 : 0 < N0) :
    ∫ x : ℝ, Real.exp (-(a + x) ^ 2 / N0) ∂ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal =
      (√2)⁻¹ * Real.exp (-a ^ 2 / (2 * N0)) := by
  have hv : (N0 / 2).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv_coe : ((N0 / 2).toNNReal : ℝ) = N0 / 2 := Real.coe_toNNReal _ (by linarith)
  have hpi : 0 < π * N0 := mul_pos Real.pi_pos hN0
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  have hint_rew : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 (N0 / 2).toNNReal x •
      Real.exp (-(a + x) ^ 2 / N0)) = fun x ↦ ((√(π * N0))⁻¹ * Real.exp (-a ^ 2 / (2 * N0))) *
        Real.exp (-(2 / N0) * (x + a / 2) ^ 2) := by
    ext x; rw [ProbabilityTheory.gaussianPDFReal_def, hv_coe, smul_eq_mul]; simp only [sub_zero]
    rw [show 2 * π * (N0 / 2) = π * N0 by ring, show 2 * (N0 / 2) = N0 by ring]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2; field_simp [hN0.ne']; ring
  rw [hint_rew, integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-(2 / N0) * x ^ 2)) (a / 2),
    integral_gaussian (2 / N0)]
  have hsqrt : √(π / (2 / N0)) = √(π * N0) / √2 := by
    rw [← Real.sqrt_div hpi.le]; congr 1; field_simp
  rw [hsqrt]
  field_simp [hN0.ne', hpi.ne', (Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma integral_exp_pairwiseShiftedMetric_awgn (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) {s : Fin K × Bool → ℝ} (hs : ∀ q, 0 ≤ s q) (m p : Fin J → Fin M) :
    ∫ n, Real.exp (pairwiseShiftedMetric S N0 s n m p) ∂awgnRealMeasure K N0 =
      (2⁻¹ : ℝ) ^ K * ∏ q : Fin K × Bool,
        Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0)) := by
  have hrew : (fun n : Fin K × Bool → ℝ ↦ Real.exp (pairwiseShiftedMetric S N0 s n m p)) =
      fun n ↦ ∏ q : Fin K × Bool, Real.exp (-(√(s q) * (S.iqVec p q - S.iqVec m q) +
        n q) ^ 2 / N0) := by
    ext n; rw [pairwiseShiftedMetric_def, ← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div,
      Real.exp_sum]
  rw [hrew, awgnRealMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun q x ↦ Real.exp (-(√(s q) * (S.iqVec p q - S.iqVec m q) + x) ^ 2 / N0))]
  simp_rw [gaussian_exp_shift_integral _ hN0, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  congr 1
  · rw [mul_comm K 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]
  · refine Finset.prod_congr rfl fun q _ ↦ ?_; rw [mul_pow, Real.sq_sqrt (hs q)]

/-- Relaxing `2 N_0` to `4 N_0` gives `amiLowerBound ≤ amiLowerBoundTight`. -/
theorem amiLowerBound_le_amiLowerBoundTight (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) : amiLowerBound S N0 ≤ amiLowerBoundTight S N0 := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  rw [amiLowerBound_def, amiLowerBoundTight_def]
  simp_rw [amiLowerBoundGamma_def, amiLowerBoundTightGamma_def]
  refine sub_le_sub_left (div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_)
    (Real.log_pos (by norm_num)).le) _
  · exact Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦
      Finset.prod_pos fun _ _ ↦ inv_pos.mpr (by positivity)) Finset.univ_nonempty)
      Finset.univ_nonempty
  · refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun p _ ↦
      Finset.prod_le_prod₀ (fun k _ ↦ Finset.prod_nonneg (s := Finset.univ) fun l _ ↦
        inv_nonneg.mpr (by positivity)) fun k _ ↦
      Finset.prod_le_prod₀ (s := Finset.univ) (fun l _ ↦ inv_nonneg.mpr (by positivity)) fun l _ ↦
        inv_anti₀ (by positivity) (add_le_add_right
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)) 1)

private lemma condAmi_ge_shift_log (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) {s : Fin K × Bool → ℝ} (hs : ∀ q, 0 ≤ s q) :
    J * Real.log M / Real.log 2 - ((K : ℝ) + Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K *
      ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ q : Fin K × Bool, Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0)))) /
      Real.log 2 ≤ condAmi S N0 s := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  rw [condAmi_eq_logSumExp S hM hN0 s, ← Finset.sum_div, ← mul_div_assoc]
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ hlog2.le) _
  have hm_step : ∀ m : Fin J → Fin M, ∫ n, Real.log (∑ p : Fin J → Fin M,
      Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0 ≤
      (K : ℝ) + Real.log (∑ p : Fin J → Fin M, (2⁻¹ : ℝ) ^ K * ∏ q : Fin K × Bool,
        Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0))) := fun m ↦ by
    let φ : (Fin K × Bool → ℝ) → ℝ := fun n ↦
      ∑ p : Fin J → Fin M, Real.exp (pairwiseShiftedMetric S N0 s n m p)
    have hsplit : (fun n : Fin K × Bool → ℝ ↦ Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p))) =
        fun n ↦ (∑ q : Fin K × Bool, n q ^ 2) / N0 + Real.log (φ n) := by
      ext n
      have hsum_eq : ∑ p : Fin J → Fin M, Real.exp (-pairwiseNoiseMetric S N0 s n m p) =
          Real.exp ((∑ q : Fin K × Bool, n q ^ 2) / N0) * φ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [neg_pairwiseNoiseMetric_eq, add_comm, Real.exp_add]
      have hφ_pos : 0 < φ n := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
      rw [hsum_eq, Real.log_mul (Real.exp_pos _).ne' hφ_pos.ne', Real.log_exp]
    have hφ_pos : ∀ n, 0 < φ n :=
      fun n ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hφ_le : ∀ n, φ n ≤ ((M ^ J : ℕ) : ℝ) := fun n ↦ by
      calc φ n ≤ ∑ _p : Fin J → Fin M, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ Real.exp_le_one_iff.mpr <| by
              rw [pairwiseShiftedMetric_def]
              exact neg_nonpos.mpr
                (div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun _ _ ↦ sq_nonneg _) hN0.le)
        _ = ((M ^ J : ℕ) : ℝ) := by simp [Fintype.card_fin]
    have hφ_cont : Continuous φ := by
      dsimp only [φ]; simp_rw [pairwiseShiftedMetric_def]
      exact continuous_finsetSum Finset.univ fun p _ ↦ Continuous.rexp
        (Continuous.neg ((continuous_finsetSum Finset.univ fun q _ ↦
          (continuous_const.add (continuous_apply q)).pow 2).div_const N0))
    have hφ_int : Integrable φ (awgnRealMeasure K N0) :=
      (integrable_const ((M ^ J : ℕ) : ℝ)).mono' hφ_cont.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun n ↦ by
          rw [Real.norm_of_nonneg (hφ_pos n).le]; exact hφ_le n)
    have hlogφ_int : Integrable (fun n ↦ Real.log (φ n)) (awgnRealMeasure K N0) := by
      have hrew : (fun n ↦ Real.log (φ n)) = fun n ↦ Real.log (∑ p,
          Real.exp (-pairwiseNoiseMetric S N0 s n m p)) - (∑ q, n q ^ 2) / N0 := by
        ext n; have hn := congr_fun hsplit n; rw [hn]; ring
      rw [hrew]; exact (integrable_log_sum_exp_neg_pairwiseNoiseMetric S hM hN0 s m).sub
        ((integrable_sum_sq_awgn K N0).div_const N0)
    have h_int_p : ∀ p : Fin J → Fin M,
        Integrable (fun n ↦ Real.exp (pairwiseShiftedMetric S N0 s n m p))
          (awgnRealMeasure K N0) := fun p ↦ by
      refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun n ↦ ?_)
      · simp_rw [pairwiseShiftedMetric_def]
        exact (Continuous.rexp (Continuous.neg ((continuous_finsetSum Finset.univ fun q _ ↦
          (continuous_const.add (continuous_apply q)).pow 2).div_const
            N0))).measurable.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le, pairwiseShiftedMetric_def]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg
          (Finset.sum_nonneg (s := Finset.univ) fun _ _ ↦ sq_nonneg _) hN0.le))
    have hφ_eval : ∫ n, φ n ∂awgnRealMeasure K N0 = ∑ p : Fin J → Fin M, (2⁻¹ : ℝ) ^ K *
        ∏ q : Fin K × Bool, Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0)) := by
      rw [integral_finsetSum Finset.univ fun p _ ↦ h_int_p p]
      exact Finset.sum_congr rfl fun p _ ↦ integral_exp_pairwiseShiftedMetric_awgn S hN0 hs m p
    have hK_int : ∫ n, (∑ q : Fin K × Bool, n q ^ 2) / N0 ∂awgnRealMeasure K N0 = K := by
      rw [integral_div, integral_sum_sq_awgnRealMeasure K hN0.le, mul_div_cancel_right₀ _ hN0.ne']
    rw [hsplit, integral_add ((integrable_sum_sq_awgn K N0).div_const N0) hlogφ_int, hK_int]
    have hj := jensen_log_le hφ_pos hφ_int hlogφ_int (by
      rw [hφ_eval]; exact Finset.sum_pos (fun _ _ ↦
        mul_pos (pow_pos (by norm_num) _) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _))
        Finset.univ_nonempty)
    rw [hφ_eval] at hj; linarith
  have havg : ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M, ∫ n, Real.log (∑ p : Fin J → Fin M,
      Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0 ≤
      (K : ℝ) + Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        (2⁻¹ : ℝ) ^ K * ∏ q : Fin K × Bool,
          Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0))) := by
    calc ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m, ∫ n, Real.log (∑ p,
            Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0
        ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m, ((K : ℝ) + Real.log (∑ p, (2⁻¹ : ℝ) ^ K *
            ∏ q, Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hm_step m) (by positivity)
      _ = (K : ℝ) + ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m, Real.log (∑ p, (2⁻¹ : ℝ) ^ K *
            ∏ q, Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun]
          simp_rw [Fintype.card_fin]
          rw [nsmul_eq_mul, mul_add]; congr 1; field_simp [hMJ.ne']
      _ ≤ (K : ℝ) + Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m, ∑ p, (2⁻¹ : ℝ) ^ K *
            ∏ q, Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0))) := by
          refine add_le_add_right ?_ (K : ℝ)
          simpa [Fintype.card_fin] using finset_avg_log_le
            (fun m ↦ ∑ p, (2⁻¹ : ℝ) ^ K * ∏ q, Real.exp (-(s q * (S.iqVec p q -
              S.iqVec m q) ^ 2) / (2 * N0)))
            (fun m ↦ Finset.sum_pos (fun _ _ ↦
              mul_pos (pow_pos (by norm_num) _) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _))
              Finset.univ_nonempty)
  have hfac : ((M ^ J : ℕ) : ℝ)⁻¹ * ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
      (2⁻¹ : ℝ) ^ K * ∏ q : Fin K × Bool, Real.exp (-(s q * (S.iqVec p q -
        S.iqVec m q) ^ 2) / (2 * N0)) =
      ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ q : Fin K × Bool, Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0)) := by
    simp_rw [← Finset.mul_sum]; ring
  rw [← hfac]; exact havg

private lemma integrable_condAmi (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) : Integrable (condAmi S N0) (rayleighGainMeasure K) := by
  have heq : condAmi S N0 = fun s ↦ J * Real.log M / Real.log 2 - ((M ^ J : ℕ) : ℝ)⁻¹ *
      ∑ m : Fin J → Fin M, (∫ n, Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0) / Real.log 2 := by
    ext s; exact condAmi_eq_logSumExp S hM hN0 s
  rw [heq]
  exact (integrable_const _).sub ((integrable_finsetSum Finset.univ fun m _ ↦
    (integrable_integral_log_sum_exp S hM hN0 m).div_const (Real.log 2)).const_mul _)

private lemma integrable_prod_exp_neg_max {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    [IsFiniteMeasure μ] (c : ι → ℝ) (hc : ∀ q, 0 ≤ c q) :
    Integrable (fun s : ι → ℝ ↦ ∏ q : ι, Real.exp (-(c q * max (s q) 0))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_finsetProd Finset.univ fun q _ ↦
    Continuous.rexp (Continuous.neg (continuous_const.mul
      ((continuous_apply q).max continuous_const)))).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg (s := Finset.univ) fun _ _ ↦ (Real.exp_pos _).le)]
  exact Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun q _ ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hc q) (le_max_right _ _)))

/-- Tighter Lemma 2 lower bound holds: `amiLowerBoundTight S N0 ≤ ami S N0`. -/
theorem amiLowerBoundTight_le_ami (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) : amiLowerBoundTight S N0 ≤ ami S N0 := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  let c : (Fin J → Fin M) → (Fin J → Fin M) → Fin K × Bool → ℝ := fun m p q ↦
    (S.iqVec p q - S.iqVec m q) ^ 2 / (2 * N0)
  let ψ : (Fin K × Bool → ℝ) → ℝ := fun s ↦ ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K *
    ∑ m : Fin J → Fin M, ∑ p : Fin J →
      Fin M, ∏ q : Fin K × Bool, Real.exp (-(c m p q * max (s q) 0))
  have hψ_pos : ∀ s, 0 < ψ s :=
    fun s ↦ mul_pos (mul_pos (inv_pos.mpr hMJ) (pow_pos (by norm_num) _))
    (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
      Finset.univ_nonempty) Finset.univ_nonempty)
  have hψ_le : ∀ s, ψ s ≤ ((M ^ J : ℕ) : ℝ) := fun s ↦ by
    have hsum_le : ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ q : Fin K × Bool, Real.exp (-(c m p q * max (s q) 0)) ≤ ((M ^ J : ℕ) : ℝ) ^ 2 := by
      have h1 : ∀ m p, ∏ q : Fin K × Bool, Real.exp (-(c m p q * max (s q) 0)) ≤ 1 := fun m p ↦
        Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun q _ ↦ Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr
            (mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (le_max_right _ _)))
      calc ∑ m, ∑ p, ∏ q, Real.exp (-(c m p q * max (s q) 0))
          ≤ ∑ _m : Fin J → Fin M, ∑ _p : Fin J → Fin M, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun p _ ↦ h1 m p
        _ = ((M ^ J : ℕ) : ℝ) ^ 2 := by simp [Fintype.card_fin, sq]
    calc ψ s ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ((M ^ J : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * 1 * ((M ^ J : ℕ) : ℝ) ^ 2 := by
          gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = ((M ^ J : ℕ) : ℝ) := by field_simp [hMJ.ne']
  have hψ_ge_min : ∀ s, ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ((M ^ J : ℕ) : ℝ) ≤ ψ s := fun s ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((M ^ J : ℕ) : ℝ) = ∑ _m : Fin J → Fin M, (1 : ℝ) := by simp [Fintype.card_fin]
      _ ≤ ∑ m, ∑ p, ∏ q, Real.exp (-(c m p q * max (s q) 0)) := Finset.sum_le_sum fun m _ ↦ by
          have hmm : ∏ q : Fin K × Bool, Real.exp (-(c m m q * max (s q) 0)) = 1 := by simp [c]
          rw [← hmm]
          exact Finset.single_le_sum (f := fun p ↦ ∏ q : Fin K × Bool,
            Real.exp (-(c m p q * max (s q) 0)))
            (fun p _ ↦ Finset.prod_nonneg (s := Finset.univ) fun _ _ ↦ (Real.exp_pos _).le)
            (Finset.mem_univ m)
  have hψ_cont : Continuous ψ := continuous_const.mul (continuous_finsetSum Finset.univ fun m _ ↦
    continuous_finsetSum Finset.univ fun p _ ↦ continuous_finsetProd Finset.univ fun q _ ↦
      Continuous.rexp (Continuous.neg
        (continuous_const.mul ((continuous_apply q).max continuous_const))))
  have hψ_int : Integrable ψ (rayleighGainMeasure K) :=
    (integrable_const ((M ^ J : ℕ) : ℝ)).mono' hψ_cont.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (hψ_pos s).le]; exact hψ_le s)
  have hlogψ_int : Integrable (fun s ↦ Real.log (ψ s)) (rayleighGainMeasure K) :=
    (integrable_const (max |Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ((M ^ J : ℕ) : ℝ))|
      |Real.log ((M ^ J : ℕ) : ℝ)|)).mono'
      (hψ_cont.log fun s ↦ (hψ_pos s).ne').measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _)
          (Real.log_le_log (by positivity) (hψ_ge_min s))),
          (Real.log_le_log (hψ_pos s) (hψ_le s)).trans ((le_abs_self _).trans (le_max_right _ _))⟩)
  have hψ_eval : ∫ s, ψ s ∂rayleighGainMeasure K = ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K *
      ∑ m : Fin J → Fin M, ∑ p : Fin J →
        Fin M, ∏ k : Fin K, amiLowerBoundTightGamma S N0 m p k := by
    have hprod : ∀ m p, ∫ s : Fin K × Bool → ℝ, ∏ q : Fin K × Bool,
        Real.exp (-(c m p q * max (s q) 0)) ∂rayleighGainMeasure K =
        ∏ k : Fin K, amiLowerBoundTightGamma S N0 m p k := fun m p ↦ by
      have hae : (fun s : Fin K × Bool →
        ℝ ↦ ∏ q, Real.exp (-(c m p q * max (s q) 0))) =ᵐ[rayleighGainMeasure K]
          fun s ↦ ∏ q, Real.exp (-(c m p q * s q)) := by
        filter_upwards [ae_nonneg_rayleighGainMeasure K] with s hs
        exact Finset.prod_congr rfl fun q _ ↦ by rw [max_eq_left (hs q)]
      rw [integral_congr_ae hae, integral_prod_exp_neg_mul_rayleighGainMeasure (c m p)
        fun q ↦ div_nonneg (sq_nonneg _) (by positivity), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [amiLowerBoundTightGamma_def]; refine Finset.prod_congr rfl fun l _ ↦ ?_
      dsimp only [c]; congr 2; ring
    simp only [ψ, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun p _ ↦
      integrable_prod_exp_neg_max (rayleighGainMeasure K) (c m p)
        fun q ↦ div_nonneg (sq_nonneg _) (by positivity)]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun p _ ↦ integrable_prod_exp_neg_max
      (rayleighGainMeasure K) (c m p) fun q ↦ div_nonneg (sq_nonneg _) (by positivity)]
    exact Finset.sum_congr rfl fun p _ ↦ hprod m p
  have h_ae_le : (fun s ↦ J * Real.log M / Real.log 2 - ((K : ℝ) +
    Real.log (ψ s)) / Real.log 2) ≤ᵐ[rayleighGainMeasure K]
      condAmi S N0 := by
    filter_upwards [ae_nonneg_rayleighGainMeasure K] with s hs
    have hψ_s : ψ s = ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ∑ m : Fin J → Fin M,
        ∑ p : Fin J → Fin M, ∏ q : Fin K × Bool,
          Real.exp (-(s q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0)) := by
      simp only [ψ]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦
        Finset.prod_congr rfl fun q _ ↦ by rw [max_eq_left (hs q)]; dsimp only [c]; congr 1; ring
    rw [hψ_s]; exact condAmi_ge_shift_log S hM hN0 hs
  have h_add_int : Integrable (fun s ↦ (K : ℝ) + Real.log (ψ s)) (rayleighGainMeasure K) := by
    exact (integrable_const (K : ℝ)).add hlogψ_int
  have h_int_lb := integral_mono_ae ((integrable_const (J * Real.log M / Real.log 2)).sub
    (h_add_int.div_const (Real.log 2))) (integrable_condAmi S hM hN0) h_ae_le
  simp only [Pi.sub_apply] at h_int_lb
  have h_isub := integral_sub (integrable_const (J * Real.log M / Real.log 2))
    (h_add_int.div_const (Real.log 2))
  have h_iadd := integral_add (integrable_const (K : ℝ)) hlogψ_int
  rw [h_isub] at h_int_lb
  simp_rw [integral_div] at h_int_lb
  rw [h_iadd, integral_const, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, one_smul] at h_int_lb
  have hj := jensen_log_le hψ_pos hψ_int hlogψ_int (by
    rw [hψ_eval]
    exact mul_pos (mul_pos (inv_pos.mpr hMJ) (pow_pos (by norm_num) _))
      (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        Finset.prod_pos fun _ _ ↦ inv_pos.mpr (by positivity)) Finset.univ_nonempty)
        Finset.univ_nonempty))
  rw [hψ_eval] at hj
  have hlog_prod : Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K *
      ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M, ∏ k : Fin K, amiLowerBoundTightGamma S N0 m p k) =
      -(J * Real.log M) - K * Real.log 2 + Real.log (∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, amiLowerBoundTightGamma S N0 m p k) := by
    have hsum_pos : 0 < ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, amiLowerBoundTightGamma S N0 m p k :=
      Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        Finset.prod_pos fun _ _ ↦ inv_pos.mpr (by positivity)) Finset.univ_nonempty)
        Finset.univ_nonempty
    rw [Real.log_mul (mul_pos (inv_pos.mpr hMJ) (pow_pos (by norm_num) _)).ne' hsum_pos.ne',
      Real.log_mul (inv_pos.mpr hMJ).ne' (pow_pos (by norm_num) _).ne',
      Real.log_inv, Nat.cast_pow, Real.log_pow, Real.log_pow, Real.log_inv]; ring
  rw [← ami_def] at h_int_lb
  have h1 : J * Real.log M / Real.log 2 - ((K : ℝ) + Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K *
      ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, amiLowerBoundTightGamma S N0 m p k)) / Real.log 2 =
      amiLowerBoundTight S N0 := by
    rw [amiLowerBoundTight_def, hlog_prod]; field_simp [hlog2.ne']; ring
  linarith [div_le_div_of_nonneg_right (add_le_add_right hj (K : ℝ)) hlog2.le]

/-- Lemma 2: AMI is lower bounded by `amiLowerBound` (`0 < N_0`, `1 ≤ M`). -/
theorem amiLowerBound_le_ami (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) : amiLowerBound S N0 ≤ ami S N0 :=
  (amiLowerBound_le_amiLowerBoundTight S hM hN0).trans (amiLowerBoundTight_le_ami S hM hN0)

/-- Remark 1: C-SCMA AMI is lower bounded by `cscmaAmiLowerBound` (`0 < N_0`, `1 ≤ M`). -/
theorem cscmaAmiLowerBound_le_cscmaAmi (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    {N0 : ℝ} (hN0 : 0 < N0) : cscmaAmiLowerBound S N0 ≤ cscmaAmi S N0 := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  let c : (Fin J → Fin M) → (Fin J → Fin M) → Fin K → ℝ := fun m p k ↦
    ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (2 * N0)
  let ψ : (Fin K → ℝ) → ℝ := fun s ↦ ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K *
    ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M, ∏ k : Fin K, Real.exp (-(c m p k * max (s k) 0))
  have hψ_pos : ∀ s, 0 < ψ s :=
    fun s ↦ mul_pos (mul_pos (inv_pos.mpr hMJ) (pow_pos (by norm_num) _))
    (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
      Finset.univ_nonempty) Finset.univ_nonempty)
  have hψ_le : ∀ s, ψ s ≤ ((M ^ J : ℕ) : ℝ) := fun s ↦ by
    have hsum_le : ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, Real.exp (-(c m p k * max (s k) 0)) ≤ ((M ^ J : ℕ) : ℝ) ^ 2 := by
      have h1 : ∀ m p, ∏ k : Fin K, Real.exp (-(c m p k * max (s k) 0)) ≤ 1 := fun m p ↦
        Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦ Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr
            (mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (le_max_right _ _)))
      calc ∑ m, ∑ p, ∏ k, Real.exp (-(c m p k * max (s k) 0))
          ≤ ∑ _m : Fin J → Fin M, ∑ _p : Fin J → Fin M, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun p _ ↦ h1 m p
        _ = ((M ^ J : ℕ) : ℝ) ^ 2 := by simp [Fintype.card_fin, sq]
    calc ψ s ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ((M ^ J : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ ((M ^ J : ℕ) : ℝ)⁻¹ * 1 * ((M ^ J : ℕ) : ℝ) ^ 2 := by
          gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = ((M ^ J : ℕ) : ℝ) := by field_simp [hMJ.ne']
  have hψ_ge_min : ∀ s, ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ((M ^ J : ℕ) : ℝ) ≤ ψ s := fun s ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((M ^ J : ℕ) : ℝ) = ∑ _m : Fin J → Fin M, (1 : ℝ) := by simp [Fintype.card_fin]
      _ ≤ ∑ m, ∑ p, ∏ k, Real.exp (-(c m p k * max (s k) 0)) := Finset.sum_le_sum fun m _ ↦ by
          have hmm : ∏ k : Fin K, Real.exp (-(c m m k * max (s k) 0)) = 1 := by simp [c]
          rw [← hmm]
          exact Finset.single_le_sum (f := fun p ↦ ∏ k : Fin K,
            Real.exp (-(c m p k * max (s k) 0)))
            (fun p _ ↦ Finset.prod_nonneg (s := Finset.univ) fun _ _ ↦ (Real.exp_pos _).le)
            (Finset.mem_univ m)
  have hψ_cont : Continuous ψ := continuous_const.mul (continuous_finsetSum Finset.univ fun m _ ↦
    continuous_finsetSum Finset.univ fun p _ ↦ continuous_finsetProd Finset.univ fun k _ ↦
      Continuous.rexp (Continuous.neg
        (continuous_const.mul ((continuous_apply k).max continuous_const))))
  have hψ_int : Integrable ψ (cscmaRayleighGainMeasure K) :=
    (integrable_const ((M ^ J : ℕ) : ℝ)).mono' hψ_cont.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (hψ_pos s).le]; exact hψ_le s)
  have hlogψ_int : Integrable (fun s ↦ Real.log (ψ s)) (cscmaRayleighGainMeasure K) :=
    (integrable_const (max |Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ((M ^ J : ℕ) : ℝ))|
      |Real.log ((M ^ J : ℕ) : ℝ)|)).mono'
      (hψ_cont.log fun s ↦ (hψ_pos s).ne').measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _)
          (Real.log_le_log (by positivity) (hψ_ge_min s))),
          (Real.log_le_log (hψ_pos s) (hψ_le s)).trans ((le_abs_self _).trans (le_max_right _ _))⟩)
  have hψ_eval : ∫ s, ψ s ∂cscmaRayleighGainMeasure K = ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K *
      ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, (1 +
          ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (2 * N0))⁻¹ := by
    have hae_nn : ∀ᵐ s ∂cscmaRayleighGainMeasure K, ∀ k, 0 ≤ s k :=
      (ae_pos_cscmaRayleighGainMeasure K).mono fun _ hs k ↦ (hs k).le
    have hprod : ∀ m p, ∫ s : Fin K → ℝ, ∏ k : Fin K, Real.exp (-(c m p k * max (s k) 0))
        ∂cscmaRayleighGainMeasure K =
        ∏ k : Fin K, (1 +
          ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (2 * N0))⁻¹ :=
      fun m p ↦ by
        have hae : (fun s : Fin K →
          ℝ ↦ ∏ k, Real.exp (-(c m p k * max (s k) 0))) =ᵐ[cscmaRayleighGainMeasure K]
            fun s ↦ ∏ k, Real.exp (-(c m p k * s k)) := by
          filter_upwards [hae_nn] with s hs
          exact Finset.prod_congr rfl fun k _ ↦ by rw [max_eq_left (hs k)]
        rw [integral_congr_ae hae, integral_prod_exp_neg_mul_cscmaRayleighGainMeasure (c m p)
          fun k ↦ div_nonneg (sq_nonneg _) (by positivity)]
    simp only [ψ, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun p _ ↦
      integrable_prod_exp_neg_max (cscmaRayleighGainMeasure K) (c m p)
        fun k ↦ div_nonneg (sq_nonneg _) (by positivity)]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun p _ ↦ integrable_prod_exp_neg_max
      (cscmaRayleighGainMeasure K) (c m p) fun k ↦ div_nonneg (sq_nonneg _) (by positivity)]
    exact Finset.sum_congr rfl fun p _ ↦ hprod m p
  have hcond_int : Integrable (cscmaCondAmi S N0) (cscmaRayleighGainMeasure K) := by
    have hmeas : StronglyMeasurable (cscmaCondAmi S N0) := by
      have h_eq : cscmaCondAmi S N0 = (condAmi S N0) ∘ (fun s : Fin K →
        ℝ ↦ fun p : Fin K × Bool ↦ s p.1) := by
        ext s; exact cscmaCondAmi_eq_condAmi S N0 s
      rw [h_eq]
      exact (stronglyMeasurable_condAmi S hM hN0).comp_measurable
        (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.1)
    refine (integrable_const (J * Real.log M / Real.log 2)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [cscmaCondAmi_eq_condAmi, Real.norm_of_nonneg (condAmi_nonneg _ _ _)]
    exact condAmi_le S hM hN0 _
  have h_ae_le : (fun s ↦ J * Real.log M / Real.log 2 - ((K : ℝ) +
    Real.log (ψ s)) / Real.log 2) ≤ᵐ[cscmaRayleighGainMeasure K]
      cscmaCondAmi S N0 := by
    filter_upwards [(ae_pos_cscmaRayleighGainMeasure K).mono fun _ hs k ↦ (hs k).le] with s hs
    rw [cscmaCondAmi_eq_condAmi]
    have hψ_s : ψ s = ((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ∑ m : Fin J → Fin M,
        ∑ p : Fin J → Fin M, ∏ q : Fin K × Bool,
          Real.exp (-((fun p ↦ s p.1) q * (S.iqVec p q - S.iqVec m q) ^ 2) / (2 * N0)) := by
      simp only [ψ]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [max_eq_left (hs k), Fintype.prod_bool, ← Real.exp_add]
      congr 1
      have hnorm : (S.iqVec p (k, false) - S.iqVec m (k, false)) ^ 2 +
          (S.iqVec p (k, true) - S.iqVec m (k, true)) ^ 2 =
          ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 := by
        rw [S.iqVec_def, S.iqVec_def, iqEmbed_false, iqEmbed_false, iqEmbed_true, iqEmbed_true,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      simp only [c]; linear_combination ((s k) / (2 * N0)) * hnorm
    rw [hψ_s]; exact condAmi_ge_shift_log S hM hN0 fun q ↦ hs q.1
  have h_add_int : Integrable (fun s ↦ (K : ℝ) + Real.log (ψ s)) (cscmaRayleighGainMeasure K) := by
    exact (integrable_const (K : ℝ)).add hlogψ_int
  have h_int_lb := integral_mono_ae ((integrable_const (J * Real.log M / Real.log 2)).sub
    (h_add_int.div_const (Real.log 2))) hcond_int h_ae_le
  simp only [Pi.sub_apply] at h_int_lb
  have h_isub := integral_sub (integrable_const (J * Real.log M / Real.log 2))
    (h_add_int.div_const (Real.log 2))
  have h_iadd := integral_add (integrable_const (K : ℝ)) hlogψ_int
  rw [h_isub] at h_int_lb
  simp_rw [integral_div] at h_int_lb
  rw [h_iadd, integral_const, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, one_smul] at h_int_lb
  have hj := jensen_log_le hψ_pos hψ_int hlogψ_int (by
    rw [hψ_eval]; exact mul_pos (mul_pos (inv_pos.mpr hMJ) (pow_pos (by norm_num) _))
      (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        inv_pos.mpr (by positivity)) Finset.univ_nonempty) Finset.univ_nonempty))
  rw [hψ_eval] at hj
  have hrelax : ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
      ∏ k : Fin K, (1 + ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (2 * N0))⁻¹ ≤
      ∑ m : Fin J → Fin M, ∑ p : Fin J →
        Fin M, ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k := by
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun p _ ↦
      Finset.prod_le_prod₀ (fun k _ ↦ inv_nonneg.mpr (by positivity)) fun k _ ↦ ?_
    rw [cscmaAmiLowerBoundGamma_def]
    exact inv_anti₀ (by positivity) (add_le_add_right
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)) 1)
  have hlog_mono := Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦
    Finset.prod_pos fun _ _ ↦ inv_pos.mpr (by positivity)) Finset.univ_nonempty)
    Finset.univ_nonempty) hrelax
  have hlog_prod : Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ∑ m : Fin J → Fin M,
      ∑ p : Fin J → Fin M, ∏ k : Fin K,
        (1 + ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (2 * N0))⁻¹) =
      -(J * Real.log M) - K * Real.log 2 + Real.log (∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, (1 +
          ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (2 * N0))⁻¹) := by
    have hsum_pos : 0 < ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, (1 +
          ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (2 * N0))⁻¹ :=
      Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦
        inv_pos.mpr (by positivity)) Finset.univ_nonempty) Finset.univ_nonempty
    rw [Real.log_mul (mul_pos (inv_pos.mpr hMJ) (pow_pos (by norm_num) _)).ne' hsum_pos.ne',
      Real.log_mul (inv_pos.mpr hMJ).ne' (pow_pos (by norm_num) _).ne',
      Real.log_inv, Nat.cast_pow, Real.log_pow, Real.log_pow, Real.log_inv]; ring
  rw [← cscmaAmi_def] at h_int_lb
  have hbound_le : cscmaAmiLowerBound S N0 ≤ J * Real.log M / Real.log 2 - ((K : ℝ) +
      Real.log (((M ^ J : ℕ) : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ K * ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, (1 +
          ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (2 * N0))⁻¹)) /
      Real.log 2 := by
    rw [cscmaAmiLowerBound_def, hlog_prod]
    have hdiv := div_le_div_of_nonneg_right hlog_mono hlog2.le
    field_simp [hlog2.ne'] at hdiv ⊢; linarith
  linarith [div_le_div_of_nonneg_right (add_le_add_right hj (K : ℝ)) hlog2.le]

end AmiLowerBound

/-! ### 4. Asymptotic SNR Behavior and Swapped-Limit Notes (Remark 2) -/

section AsymptoticLimits

variable {K J N M : ℕ}

/-- Low-SNR limit (`N_0 → ∞`): `amiLowerBound S N0 → -K * ((log 2)⁻¹ - 1)`. -/
theorem tendsto_amiLowerBound_atTop (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M) :
    Tendsto (amiLowerBound S) atTop (𝓝 (-K * ((Real.log 2)⁻¹ - 1))) := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgam : ∀ m p k, Tendsto (fun N0 : ℝ ↦ amiLowerBoundGamma S N0 m p k) atTop (𝓝 1) :=
    fun m p k ↦ by
      simp only [amiLowerBoundGamma_def]
      have ht := tendsto_finsetProd Finset.univ fun (l : Bool) _ ↦
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (S.iqVec m (k, l) - S.iqVec p (k, l)) ^ 2)).div_atTop
            (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)))).inv₀ (by norm_num)
      simpa only [id_eq, add_zero, inv_one, Finset.prod_const_one] using ht
  have hsum : Tendsto (fun N0 : ℝ ↦ ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
      ∏ k : Fin K, amiLowerBoundGamma S N0 m p k) atTop (𝓝 (((M ^ J : ℕ) : ℝ) ^ 2)) := by
    have ht := tendsto_finsetSum Finset.univ fun m _ ↦ tendsto_finsetSum Finset.univ fun p _ ↦
      tendsto_finsetProd Finset.univ fun k _ ↦ hgam m p k
    simpa [Fintype.card_fin, sq] using ht
  have hlog := (hsum.log (by positivity)).div_const (Real.log 2)
  have htot := (tendsto_const_nhds (x := 2 * (J : ℝ) * (Real.log M / Real.log 2) -
    K * ((Real.log 2)⁻¹ - 1))).sub hlog
  have heq : 2 * (J : ℝ) * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
      Real.log (((M ^ J : ℕ) : ℝ) ^ 2) / Real.log 2 = -K * ((Real.log 2)⁻¹ - 1) := by
    rw [Real.log_pow, Nat.cast_pow, Real.log_pow]; ring
  rw [heq] at htot
  exact htot.congr fun N0 ↦ (amiLowerBound_def S N0).symm

/-- Off-diagonal sum in `amiLowerBound`. -/
def amiLBOffDiagSum (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  ∑ m : Fin J → Fin M, ∑ p ∈ Finset.univ.erase m, ∏ k : Fin K, amiLowerBoundGamma S N0 m p k

/-- Definitional unfolding of `amiLBOffDiagSum`. -/
theorem amiLBOffDiagSum_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    amiLBOffDiagSum S N0 = ∑ m : Fin J → Fin M, ∑ p ∈ Finset.univ.erase m,
      ∏ k : Fin K, amiLowerBoundGamma S N0 m p k := by rfl

/-- Separation of the diagonal `M^J` term and off-diagonal terms in `amiLowerBound`. -/
theorem amiLowerBound_eq_const_sub_log_offDiag (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    amiLowerBound S N0 = 2 * J * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
      Real.log ((M ^ J : ℕ) + amiLBOffDiagSum S N0) / Real.log 2 := by
  rw [amiLowerBound_def, amiLBOffDiagSum_def]
  have hsplit : ∑ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
      ∏ k : Fin K, amiLowerBoundGamma S N0 m p k =
      ((M ^ J : ℕ) : ℝ) + ∑ m : Fin J → Fin M, ∑ p ∈ Finset.univ.erase m,
        ∏ k : Fin K, amiLowerBoundGamma S N0 m p k := by
    have hterm : ∀ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
        ∏ k : Fin K, amiLowerBoundGamma S N0 m p k =
        1 + ∑ p ∈ Finset.univ.erase m, ∏ k : Fin K, amiLowerBoundGamma S N0 m p k := fun m ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]; simp [amiLowerBoundGamma_def]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsplit]

/-- High-SNR limit (`N_0 → 0⁺`): for injective codebooks,
`amiLowerBound S N0 → J log₂ M - K((log 2)⁻¹ - 1)`. -/
theorem tendsto_amiLowerBound_nhdsGT_zero (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    (hInj : Function.Injective S.iqVec) :
    Tendsto (amiLowerBound S) (𝓝[>] 0)
      (𝓝 (J * Real.log M / Real.log 2 - K * ((Real.log 2)⁻¹ - 1))) := by
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  have hoff : Tendsto (fun N0 ↦ amiLBOffDiagSum S N0) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [amiLBOffDiagSum_def]
    have hterm : ∀ m p, p ≠ m → Tendsto (fun N0 : ℝ ↦ ∏ k : Fin K, amiLowerBoundGamma S N0 m p k)
        (𝓝[>] 0) (𝓝 0) := fun m p hne ↦ by
      have hne_vec : S.iqVec m ≠ S.iqVec p := fun h ↦ hne (hInj h).symm
      rcases Function.ne_iff.mp hne_vec with ⟨⟨k₀, l₀⟩, hkl⟩
      have h0_tend : Tendsto (fun N0 : ℝ ↦ amiLowerBoundGamma S N0 m p k₀) (𝓝[>] 0) (𝓝 0) := by
        have hpos_d : 0 < (S.iqVec m (k₀, l₀) - S.iqVec p (k₀, l₀)) ^ 2 :=
          sq_pos_of_ne_zero (sub_ne_zero.mpr hkl)
        have h4 : Tendsto (fun N0 : ℝ ↦ (4 * N0)⁻¹) (𝓝[>] 0) atTop := by
          refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
          · simpa using
              ((tendsto_id.const_mul (4 : ℝ) :
                Tendsto (fun x : ℝ ↦ 4 * x) (𝓝 0) (𝓝 (4 * 0))).mono_left nhdsWithin_le_nhds)
          · exact eventually_nhdsWithin_of_forall fun x hx ↦ mul_pos (by norm_num) hx
        have h_atTop : Tendsto (fun N0 : ℝ ↦ 1 + (S.iqVec m (k₀, l₀) - S.iqVec p (k₀, l₀)) ^ 2 /
            (4 * N0)) (𝓝[>] 0) atTop := by
          refine tendsto_atTop_add_const_left _ 1 ?_
          simpa [div_eq_mul_inv] using h4.const_mul_atTop hpos_d
        have hl0 := h_atTop.inv_tendsto_atTop
        have hle1 : ∀ᶠ N0 in 𝓝[>] (0 : ℝ), 0 ≤ amiLowerBoundGamma S N0 m p k₀ ∧
            amiLowerBoundGamma S N0 m p k₀ ≤ (1 + (S.iqVec m (k₀, l₀) - S.iqVec p (k₀, l₀)) ^ 2 /
              (4 * N0))⁻¹ :=
          eventually_nhdsWithin_of_forall fun N0 (hN0 : 0 < N0) ↦ by
            refine ⟨Finset.prod_nonneg (s :=
              Finset.univ) fun _ _ ↦ inv_nonneg.mpr (by positivity), ?_⟩
            rw [amiLowerBoundGamma_def, Fintype.prod_bool]
            have h_inv_nn : ∀ l : Bool,
                0 ≤ (1 + (S.iqVec m (k₀, l) - S.iqVec p (k₀, l)) ^ 2 / (4 * N0))⁻¹ :=
              fun l ↦ inv_nonneg.mpr (by positivity)
            have h_inv_le : ∀ l : Bool,
                (1 + (S.iqVec m (k₀, l) - S.iqVec p (k₀, l)) ^ 2 / (4 * N0))⁻¹ ≤ 1 :=
              fun l ↦ inv_le_one_of_one_le₀
                (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity)))
            cases l₀
            · exact mul_le_of_le_one_left (h_inv_nn false) (h_inv_le true)
            · exact mul_le_of_le_one_right (h_inv_nn true) (h_inv_le false)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl0
          (hle1.mono fun _ h ↦ h.1) (hle1.mono fun _ h ↦ h.2)
      have hprod_le : ∀ᶠ N0 in 𝓝[>] (0 : ℝ), 0 ≤ ∏ k : Fin K, amiLowerBoundGamma S N0 m p k ∧
          ∏ k : Fin K, amiLowerBoundGamma S N0 m p k ≤ amiLowerBoundGamma S N0 m p k₀ :=
        eventually_nhdsWithin_of_forall fun N0 (hN0 : 0 < N0) ↦ by
          have h01 : ∀ k, 0 ≤ amiLowerBoundGamma S N0 m p k ∧
              amiLowerBoundGamma S N0 m p k ≤ 1 := fun k ↦
            ⟨Finset.prod_nonneg (s := Finset.univ) fun _ _ ↦ inv_nonneg.mpr (by positivity),
              Finset.prod_le_one₀ (fun _ _ ↦ inv_nonneg.mpr (by positivity)) fun _ _ ↦
                inv_le_one_of_one_le₀
                  (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity)))⟩
          refine ⟨Finset.prod_nonneg (s := Finset.univ) fun k _ ↦ (h01 k).1, ?_⟩
          calc ∏ k : Fin K, amiLowerBoundGamma S N0 m p k
              = amiLowerBoundGamma S N0 m p k₀ *
                  ∏ k ∈ Finset.univ.erase k₀, amiLowerBoundGamma S N0 m p k :=
                (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)).symm
            _ ≤ amiLowerBoundGamma S N0 m p k₀ * 1 :=
                mul_le_mul_of_nonneg_left (Finset.prod_le_one₀
                  (fun k _ ↦ (h01 k).1) fun k _ ↦ (h01 k).2) (h01 k₀).1
            _ = amiLowerBoundGamma S N0 m p k₀ := mul_one _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0_tend
        (hprod_le.mono fun _ h ↦ h.1) (hprod_le.mono fun _ h ↦ h.2)
    simpa using tendsto_finsetSum Finset.univ fun m _ ↦ tendsto_finsetSum (Finset.univ.erase m)
      fun p hp ↦ hterm m p (Finset.mem_erase.mp hp).1
  have hlog := ((tendsto_const_nhds (x := ((M ^ J : ℕ) : ℝ))).add hoff).log (by positivity)
  have htot := (tendsto_const_nhds (x := 2 * (J : ℝ) * (Real.log M / Real.log 2) -
    K * ((Real.log 2)⁻¹ - 1))).sub (hlog.div_const (Real.log 2))
  have heq : 2 * (J : ℝ) * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
      Real.log ((M ^ J : ℕ) + 0) / Real.log 2 =
      J * Real.log M / Real.log 2 - K * ((Real.log 2)⁻¹ - 1) := by
    rw [add_zero, Nat.cast_pow, Real.log_pow]; ring
  rw [heq] at htot
  exact htot.congr fun N0 ↦ (amiLowerBound_eq_const_sub_log_offDiag S N0).symm

private lemma awgnRealMeasure_eq_map_sqrt_mul (K : ℕ) {N0 : ℝ} (hN0 : 0 ≤ N0) :
    awgnRealMeasure K N0 = (awgnRealMeasure K 1).map (fun z q ↦ √N0 * z q) := by
  rw [awgnRealMeasure_def, awgnRealMeasure_def]
  have h1 : ∀ q : Fin K × Bool, (ProbabilityTheory.gaussianReal 0 (1 / 2 : ℝ).toNNReal).map
      (fun x : ℝ ↦ √N0 * x) = ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal := fun _ ↦ by
    rw [ProbabilityTheory.gaussianReal_map_const_mul √N0, mul_zero]; congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hN0,
      Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ N0 / 2)]
    ring
  rw [Measure.pi_map_pi (f := fun (_ : Fin K × Bool) (x : ℝ) ↦ √N0 * x)
    (fun _ ↦ (measurable_const.mul measurable_id : Measurable (fun x : ℝ ↦ √N0 * x)).aemeasurable)]
  have h2 : (fun _ : Fin K × Bool ↦ ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal) =
      fun q ↦ (ProbabilityTheory.gaussianReal 0 (1 / 2 : ℝ).toNNReal).map
        (fun x : ℝ ↦ √N0 * x) := funext fun q ↦ (h1 q).symm
  exact congrArg Measure.pi h2

/-- High-SNR limit (`N_0 → 0⁺`): for injective codebooks, `ami S N0 → J * log₂ M`. -/
theorem tendsto_ami_nhdsGT_zero (S : ScmaCodebookSystem K J N M) (hM : 1 ≤ M)
    (hInj : Function.Injective S.iqVec) :
    Tendsto (ami S) (𝓝[>] 0) (𝓝 (J * Real.log M / Real.log 2)) := by
  have : Nonempty (Fin J → Fin M) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  let μProd := (rayleighGainMeasure K).prod (awgnRealMeasure K 1)
  have hm_tend : ∀ m : Fin J → Fin M, Tendsto (fun N0 : ℝ ↦ ∫ s, ∫ n, Real.log (∑ p : Fin J → Fin M,
      Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0 ∂rayleighGainMeasure K)
      (𝓝[>] 0) (𝓝 0) := fun m ↦ by
    let F : ℝ → (Fin K × Bool → ℝ) × (Fin K × Bool → ℝ) → ℝ := fun N0 ⟨s, z⟩ ↦
      Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s (fun q ↦ √N0 * z q) m p))
    have hF_meas_all : ∀ N0 : ℝ, StronglyMeasurable (F N0) :=
      fun N0 ↦ Continuous.stronglyMeasurable (by
      simp_rw [F, pairwiseNoiseMetric_def]
      exact Continuous.log (continuous_finsetSum Finset.univ fun p _ ↦ Continuous.rexp
        (Continuous.neg ((Continuous.sub (continuous_finsetSum Finset.univ fun q _ ↦
          ((((continuous_apply q).comp continuous_fst).sqrt.mul continuous_const).add
            (continuous_const.mul ((continuous_apply q).comp continuous_snd))).pow 2)
          (continuous_finsetSum Finset.univ fun q _ ↦
            (continuous_const.mul
              ((continuous_apply q).comp continuous_snd)).pow 2)).div_const N0)))
        fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    have hbound : Integrable (fun x : (Fin K × Bool → ℝ) × (Fin K × Bool → ℝ) ↦
        Real.log ((M ^ J : ℕ) : ℝ) + ∑ q : Fin K × Bool, x.2 q ^ 2) μProd :=
      (integrable_const _).add ((integrable_sum_sq_awgn K 1).comp_snd (μ := rayleighGainMeasure K))
    have h_dom : ∀ᶠ N0 in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μProd,
        ‖F N0 x‖ ≤ Real.log ((M ^ J : ℕ) : ℝ) + ∑ q : Fin K × Bool, x.2 q ^ 2 :=
      eventually_nhdsWithin_of_forall fun N0 (hN0 : 0 < N0) ↦
        Filter.Eventually.of_forall fun ⟨s, z⟩ ↦ by
          have hb := log_sum_exp_neg_pairwiseNoiseMetric_bounds S hM hN0 s (fun q ↦ √N0 * z q) m
          rw [Real.norm_of_nonneg hb.1]
          have hsq_eq : (∑ q : Fin K × Bool, (√N0 * z q) ^ 2) / N0 =
            ∑ q : Fin K × Bool, z q ^ 2 := by
            simp_rw [mul_pow, Real.sq_sqrt hN0.le, ← Finset.mul_sum]; field_simp [hN0.ne']
          simpa only [F, hsq_eq] using hb.2
    have hrewrite : ∀ᶠ N0 in 𝓝[>] (0 : ℝ), ∫ s, ∫ n, Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p)) ∂awgnRealMeasure K N0 ∂rayleighGainMeasure K =
        ∫ x, F N0 x ∂μProd := eventually_nhdsWithin_of_forall fun N0 (hN0 : 0 < N0) ↦ by
      have hin : ∀ s, ∫ n, Real.log (∑ p, Real.exp (-pairwiseNoiseMetric S N0 s n m p))
          ∂awgnRealMeasure K N0 = ∫ z, F N0 (s, z) ∂awgnRealMeasure K 1 := fun s ↦ by
        rw [awgnRealMeasure_eq_map_sqrt_mul K hN0.le]
        exact integral_map (measurable_pi_iff.mpr fun q ↦
          measurable_const.mul (measurable_pi_apply q)).aemeasurable
          (continuous_log_sum_exp_noise S hM N0 s m).aestronglyMeasurable
      simp_rw [hin]
      have hF_int : Integrable (F N0) μProd := hbound.mono' (hF_meas_all N0).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨s, z⟩ ↦ by
          have hb := log_sum_exp_neg_pairwiseNoiseMetric_bounds S hM hN0 s (fun q ↦ √N0 * z q) m
          rw [Real.norm_of_nonneg hb.1]
          have hsq_eq : (∑ q : Fin K × Bool, (√N0 * z q) ^ 2) / N0 =
            ∑ q : Fin K × Bool, z q ^ 2 := by
            simp_rw [mul_pow, Real.sq_sqrt hN0.le, ← Finset.mul_sum]; field_simp [hN0.ne']
          simpa only [F, hsq_eq] using hb.2)
      exact (integral_prod (F N0) hF_int).symm
    have h_lim : ∀ᵐ x ∂μProd, Tendsto (fun N0 ↦ F N0 x) (𝓝[>] 0) (𝓝 0) := by
      have hae_pos : ∀ᵐ x : (Fin K × Bool → ℝ) × (Fin K × Bool → ℝ) ∂μProd,
          ∀ q : Fin K × Bool, 0 < x.1 q :=
        Measure.quasiMeasurePreserving_fst.ae (ae_pos_rayleighGainMeasure K)
      filter_upwards [hae_pos] with ⟨s, z⟩ hs
      have hp_lim : ∀ p : Fin J → Fin M, Tendsto (fun N0 ↦
          Real.exp (-pairwiseNoiseMetric S N0 s (fun q ↦ √N0 * z q) m p)) (𝓝[>] 0)
          (𝓝 (if p = m then 1 else 0)) := fun p ↦ by
        by_cases hpm : p = m
        · subst hpm; simp
        · simp only [hpm, ↓reduceIte]
          have hne_vec : S.iqVec p ≠ S.iqVec m := fun h ↦ hpm (hInj h)
          rcases Function.ne_iff.mp hne_vec with ⟨q₀, hq₀⟩
          let A := ∑ q : Fin K × Bool, s q * (S.iqVec p q - S.iqVec m q) ^ 2
          let B := 2 * ∑ q : Fin K × Bool, √(s q) * (S.iqVec p q - S.iqVec m q) * z q
          have hA_pos : 0 < A := lt_of_lt_of_le
            (mul_pos (hs q₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq₀)))
            (Finset.single_le_sum (f := fun q ↦ s q * (S.iqVec p q - S.iqVec m q) ^ 2)
              (fun q _ ↦ mul_nonneg (hs q).le (sq_nonneg _)) (Finset.mem_univ q₀))
          have hev_eq : (fun N0 : ℝ ↦ Real.exp (-pairwiseNoiseMetric S N0 s
              (fun q ↦ √N0 * z q) m p)) =ᶠ[𝓝[>] 0]
              fun N0 ↦ Real.exp (-((√N0)⁻¹ * (A * (√N0)⁻¹ + B))) :=
            eventually_nhdsWithin_of_forall fun N0 (hN0 : 0 < N0) ↦ by
              dsimp only; congr 1; rw [pairwiseNoiseMetric_def, ← Finset.sum_sub_distrib]
              have hexp : ∀ q, (√(s q) * (S.iqVec p q - S.iqVec m q) + √N0 * z q) ^ 2 -
                  (√N0 * z q) ^ 2 = s q * (S.iqVec p q - S.iqVec m q) ^ 2 +
                  √N0 * (2 * (√(s q) * (S.iqVec p q - S.iqVec m q) * z q)) := fun q ↦ by
                have hsq : √(s q) ^ 2 = s q := Real.sq_sqrt (hs q).le; nlinarith
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hA_eq : ∑ q : Fin K × Bool, s q * (S.iqVec p q - S.iqVec m q) ^ 2 = A := rfl
              have hB_eq : 2 * ∑ q : Fin K × Bool,
                  √(s q) * (S.iqVec p q - S.iqVec m q) * z q = B := rfl
              have hrt : √N0 ^ 2 = N0 := Real.sq_sqrt hN0.le
              rw [hA_eq, hB_eq]
              field_simp [hN0.ne', (Real.sqrt_pos.mpr hN0).ne']
              rw [hrt]; ring
          have h_sqrt : Tendsto (fun N0 : ℝ ↦ (√N0)⁻¹) (𝓝[>] 0) atTop := by
            refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
            · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
                nhdsWithin_le_nhds
            · exact eventually_nhdsWithin_of_forall fun _ hx ↦ Real.sqrt_pos.mpr hx
          have h_lin : Tendsto (fun N0 : ℝ ↦ A * (√N0)⁻¹ + B) (𝓝[>] 0) atTop :=
            tendsto_atTop_add_const_right _ B (h_sqrt.const_mul_atTop hA_pos)
          have h_inner : Tendsto (fun N0 : ℝ ↦ (√N0)⁻¹ * (A * (√N0)⁻¹ + B)) (𝓝[>] 0) atTop := by
            refine tendsto_atTop_mono' _ ?_ h_lin
            filter_upwards [h_sqrt.eventually_ge_atTop 1, h_lin.eventually_ge_atTop 0] with N0 h1 h2
            simpa using mul_le_mul_of_nonneg_right h1 h2
          exact (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h_inner)).congr'
            hev_eq.symm
      have hsum := tendsto_finsetSum Finset.univ fun p _ ↦ hp_lim p
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
      simpa [F] using hsum.log one_ne_zero
    have h_zero : Tendsto (fun N0 ↦ ∫ x, F N0 x ∂μProd) (𝓝[>] 0) (𝓝 0) := by
      simpa using MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
        (eventually_nhdsWithin_of_forall fun N0 _ ↦ (hF_meas_all N0).aestronglyMeasurable)
        h_dom hbound h_lim
    exact h_zero.congr' (hrewrite.mono fun _ h ↦ h.symm)
  have h_ami_eq : (fun N0 ↦ J * Real.log M / Real.log 2 - ((M ^ J : ℕ) : ℝ)⁻¹ *
      ∑ m : Fin J → Fin M, (∫ s, ∫ n, Real.log (∑ p : Fin J → Fin M,
        Real.exp (-pairwiseNoiseMetric S N0 s n m p))
          ∂awgnRealMeasure K N0 ∂rayleighGainMeasure K) /
        Real.log 2) =ᶠ[𝓝[>] 0] ami S :=
    eventually_nhdsWithin_of_forall fun N0 (hN0 : 0 < N0) ↦ (ami_eq_expectation S hM hN0).symm
  have hlim := (tendsto_const_nhds (x := (J : ℝ) * Real.log M / Real.log 2)).sub
    ((tendsto_const_nhds (x := ((M ^ J : ℕ) : ℝ)⁻¹)).mul
      (tendsto_finsetSum Finset.univ fun m _ ↦ (hm_tend m).div_const (Real.log 2)))
  simp only [Finset.sum_const_zero, zero_div, mul_zero, sub_zero] at hlim
  exact hlim.congr' h_ami_eq

/-- Source-note discrepancy check for Remark 2 (`main.tex:564`): `amiLowerBound` does not converge
to `J log₂ M - K((log 2)⁻¹ - 1)` as `N_0 → ∞`. -/
theorem not_tendsto_amiLowerBound_swapped_atTop :
    ¬ Tendsto (amiLowerBound antipodalSystem1x1) atTop
      (𝓝 ((1 : ℕ) * Real.log (2 : ℕ) / Real.log 2 - 1 * ((Real.log 2)⁻¹ - 1))) := by
  intro h
  have heq := tendsto_nhds_unique (tendsto_amiLowerBound_atTop antipodalSystem1x1 (by norm_num)) h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [div_self hlog2.ne'] at heq; linarith

/-- Source-note discrepancy check for Remark 2 (`main.tex:564`): `amiLowerBound` does not converge
to `-K((log 2)⁻¹ - 1)` as `N_0 → 0⁺`. -/
theorem not_tendsto_amiLowerBound_swapped_nhdsGT_zero :
    ¬ Tendsto (amiLowerBound antipodalSystem1x1) (𝓝[>] 0)
      (𝓝 (-1 * ((Real.log 2)⁻¹ - 1))) := by
  intro h
  have heq := tendsto_nhds_unique
    (tendsto_amiLowerBound_nhdsGT_zero antipodalSystem1x1 (by norm_num)
      antipodalSystem1x1_iqVec_injective) h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [div_self hlog2.ne'] at heq

end AsymptoticLimits

/-! ### 5. Mother Constellation and Bit-Labeling Design Metrics (Section IV-A) -/

section DesignMetrics

variable {K J N M b : ℕ}

/-- Mother-constellation cost function `G_j` in Eq. (22) (`main.tex:765`). -/
def mcAmiCost (N0 : ℝ) (C : Fin M → Fin N → ℂ) : ℝ :=
  ∑ m : Fin M, ∑ p : Fin M, ∏ n : Fin N, (1 + ‖C m n - C p n‖ ^ 2 / (4 * N0))⁻¹

/-- Definitional unfolding of `mcAmiCost`. -/
theorem mcAmiCost_def (N0 : ℝ) (C : Fin M → Fin N → ℂ) :
    mcAmiCost N0 C =
      ∑ m : Fin M, ∑ p : Fin M, ∏ n : Fin N, (1 + ‖C m n - C p n‖ ^ 2 / (4 * N0))⁻¹ := by rfl

/-- Mother-constellation AMI lower bound `I_{LB}^{C_{MC}}` in Eq. (21) (`main.tex:738-740`). -/
def mcAmiLowerBound (N0 : ℝ) (C : Fin M → Fin N → ℂ) : ℝ :=
  Real.log M / Real.log 2 - (N : ℝ) / Real.log 2 -
    (M : ℝ)⁻¹ * Real.log (mcAmiCost N0 C) / Real.log 2

/-- Definitional unfolding of `mcAmiLowerBound`. -/
theorem mcAmiLowerBound_def (N0 : ℝ) (C : Fin M → Fin N → ℂ) :
    mcAmiLowerBound N0 C = Real.log M / Real.log 2 - (N : ℝ) / Real.log 2 -
      (M : ℝ)⁻¹ * Real.log (mcAmiCost N0 C) / Real.log 2 := by rfl

/-- Minimizing `mcAmiCost` maximizes `mcAmiLowerBound` whenever `1 ≤ M` and `0 < N_0`. -/
theorem mcAmiLowerBound_mono {N0 : ℝ} (hM : 1 ≤ M) (hN0 : 0 < N0)
    {C₁ C₂ : Fin M → Fin N → ℂ} (hcost : mcAmiCost N0 C₂ ≤ mcAmiCost N0 C₁) :
    mcAmiLowerBound N0 C₁ ≤ mcAmiLowerBound N0 C₂ := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hpos₂ : 0 < mcAmiCost N0 C₂ := Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦
    Finset.prod_pos fun _ _ ↦ inv_pos.mpr (by positivity)) Finset.univ_nonempty)
    Finset.univ_nonempty
  rw [mcAmiLowerBound_def, mcAmiLowerBound_def]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.log_le_log hpos₂ hcost) (by positivity)) (Real.log_pos (by norm_num)).le) _

/-- Bit-labeling cost function `Υ_{Ray}` in Eq. (23) (`main.tex:778-780`). -/
def labelingCostAmi (N0 : ℝ) (B : BitCodebookSystem K J N M b) (j : Fin J) : ℝ :=
  ((b * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin b, ∑ bit : Bool,
    ∑ m₁ ∈ Finset.univ.filter (fun m : Fin M ↦ B.label j m i = bit),
    ∑ m₂ ∈ Finset.univ.filter (fun m : Fin M ↦ B.label j m i = !bit),
      ∏ k : Fin K,
        ((1 + |(B.sparseCodeword j m₁ k - B.sparseCodeword j m₂ k).re| ^ 2 / (4 * N0))⁻¹ *
         (1 + |(B.sparseCodeword j m₁ k - B.sparseCodeword j m₂ k).im| ^ 2 / (4 * N0))⁻¹)

/-- Definitional unfolding of `labelingCostAmi`. -/
theorem labelingCostAmi_def (N0 : ℝ) (B : BitCodebookSystem K J N M b) (j : Fin J) :
    labelingCostAmi N0 B j = ((b * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin b, ∑ bit : Bool,
      ∑ m₁ ∈ Finset.univ.filter (fun m : Fin M ↦ B.label j m i = bit),
      ∑ m₂ ∈ Finset.univ.filter (fun m : Fin M ↦ B.label j m i = !bit),
        ∏ k : Fin K,
          ((1 + |(B.sparseCodeword j m₁ k - B.sparseCodeword j m₂ k).re| ^ 2 / (4 * N0))⁻¹ *
           (1 + |(B.sparseCodeword j m₁ k - B.sparseCodeword j m₂ k).im| ^ 2 / (4 * N0))⁻¹) := by
  rfl

/-- `labelingCostAmi` is nonnegative whenever `0 ≤ N_0`. -/
theorem labelingCostAmi_nonneg {N0 : ℝ} (hN0 : 0 ≤ N0)
    (B : BitCodebookSystem K J N M b) (j : Fin J) : 0 ≤ labelingCostAmi N0 B j := by
  rw [labelingCostAmi_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (inv_nonneg.mpr (by positivity)) (inv_nonneg.mpr (by positivity)))

end DesignMetrics

end Papers.arxiv_2308_13330

end
