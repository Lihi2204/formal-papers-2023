module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, Halim
   Yanikomeroglu, Chan-Tong Lam, Ben K. Ng, "Bit-Interleaved Multiple Access: Improved Fairness,
   Reliability, and Latency for Massive IoT Networks", arXiv:2304.05599 (v1),
   https://arxiv.org/abs/2304.05599v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05599/README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2304_05599.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2304_05599.CapacityOutage
import Papers.arxiv_2304_05599.PowerAllocation
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# High-SNR Asymptotics, Diversity Orders, Fairness Limits, and Remark Counterexamples

High-SNR asymptotic analysis and counterexamples for Bit-Interleaved Multiple Access (BIMA)
and Conventional NOMA under Instantaneous Channel Ordering (ICO) and Statistical Channel Ordering
(SCO):

- High-SNR divergence of BIMA ergodic capacity versus the non-first-user SINR interference
  ceiling in conventional NOMA, and a two-user SCO counterexample to the universal sum-rate
  dominance claim in Section V-B Remark 1.
- Diversity orders of BIMA outage probability and average BER under ICO ($L - i$) and SCO ($1$),
  contrasted with zero diversity order on outage-ceiling branches in conventional NOMA.
- Finite-SNR ICO ergodic-capacity and SCO outage-reliability counterexamples to the universal
  fairness claims of Section V-C Remark 4.
- High-SNR limits of Jain's fairness index and the proportional fairness index across ergodic
  capacity, outage probability, and BER for BIMA versus the asymptotic unfairness of conventional
  NOMA with perfect SIC.

## Source correspondence

- `main.tex` (`arXiv:2304.05599v1`), Section V-B Remarks 1 and 3
  (`main.tex:1058-1060`, `1129-1131`) and Section V-C Remarks 4 and 5 (`main.tex:1169-1171`,
  `1222-1224`).

## Formalization notes

- Section V-B Remark 1 (`main.tex:1058-1060`) claims $C_{\mathrm{sum}}^{(\mathrm{BIMA})} \ge
  C_{\mathrm{sum}}^{(\mathrm{conv})}$ unconditionally; disproved in
  `remark1_conv_sum_rate_gt_bima_counterexample`.
- Section V-C Remark 4 (`main.tex:1169-1171`) claims $\mathsf{JFI}_v^{\mathrm{BIMA}} >
  \mathsf{JFI}_v^{(\mathrm{conv})}$ and $\mathsf{PFI}_v^{\mathrm{BIMA}} >
  \mathsf{PFI}_v^{(\mathrm{conv})}$ regardless of scenario; disproved in
  `errata_remark4_ico_ec_fairness_counterexample` and
  `errata_remark4_sco_op_pfi_counterexample`.
-/

public section

namespace Papers.arxiv_2304_05599

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Channel Measure, Integrability, and Elementary Analytic Helpers -/

private lemma ae_nonneg_of_Iio_zero {μγ : Measure ℝ} (hsupp : μγ (Set.Iio 0) = 0) :
    ∀ᵐ γ ∂μγ, 0 ≤ γ := by
  rwa [ae_iff, show {γ : ℝ | ¬ 0 ≤ γ} = Set.Iio (0 : ℝ) by ext γ; simp]

private lemma ae_pos_of_Iio_zero_singleton {μγ : Measure ℝ} (hsupp : μγ (Set.Iio 0) = 0)
    (hzero : μγ {0} = 0) : ∀ᵐ γ ∂μγ, 0 < γ := by
  rw [ae_iff, show {γ : ℝ | ¬ 0 < γ} = Set.Iio (0 : ℝ) ∪ {0} by ext γ; simp [le_iff_lt_or_eq]]
  exact measure_union_null hsupp hzero

private lemma logb_one_add_le_div {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (1 + x) ≤ x / Real.log 2 := by
  have h := Real.log_le_log (by linarith) (Real.add_one_le_exp x)
  rw [Real.log_exp, add_comm] at h
  exact div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

private lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

private lemma integrable_id_expMeasure {r : ℝ} (hr : 0 < r) : Integrable id (expMeasure r) := by
  change Integrable (fun x : ℝ ↦ x) (expMeasure r)
  simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1

private lemma icoGainMeasure_isProbability (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    IsProbabilityMeasure (icoGainMeasure L σSq i) := by
  have _ := isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  exact (Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance

private lemma icoGainMeasure_nullSingleton (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    NullSingletonClass (icoGainMeasure L σSq i) := by
  rw [icoGainMeasure_eq_withDensity L hσ i]; infer_instance

private lemma icoGainMeasure_zero (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    icoGainMeasure L σSq i {0} = 0 :=
  have _ := icoGainMeasure_nullSingleton L hσ i; measure_singleton 0

private lemma icoGainMeasure_Iio_zero (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    icoGainMeasure L σSq i (Set.Iio 0) = 0 := by
  rw [icoGainMeasure_eq_withDensity L hσ i, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun γ hγ ↦ by simp [icoGainPDF_of_neg L σSq i hγ]

private lemma scoGainMeasure_isProbability {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L)
    (hσ : 0 < σSq i) : IsProbabilityMeasure (scoGainMeasure σSq i) := by
  change IsProbabilityMeasure (expMeasure (1 / σSq i))
  exact isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)

private lemma scoGainMeasure_nullSingleton {L : ℕ} (σSq : Fin L → ℝ) (i : Fin L) :
    NullSingletonClass (scoGainMeasure σSq i) := by
  change NullSingletonClass (expMeasure (1 / σSq i)); infer_instance

private lemma scoGainMeasure_zero {L : ℕ} (σSq : Fin L → ℝ) (i : Fin L) :
    scoGainMeasure σSq i {0} = 0 :=
  have _ := scoGainMeasure_nullSingleton σSq i; measure_singleton 0

private lemma scoGainMeasure_Iio_zero {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L) :
    scoGainMeasure σSq i (Set.Iio 0) = 0 := by
  change expMeasure (1 / σSq i) (Set.Iio 0) = 0
  exact expMeasure_Iio_zero _

private lemma scoGainMeasure_eq_icoGainMeasure_one {L : ℕ} (σSq : Fin L → ℝ) (i : Fin L)
    (hσ : 0 < σSq i) :
    scoGainMeasure σSq i = icoGainMeasure 1 (σSq i) ⟨0, Nat.zero_lt_one⟩ := by
  have _ := isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  have _ := scoGainMeasure_isProbability i hσ
  have _ := icoGainMeasure_isProbability 1 hσ ⟨0, Nat.zero_lt_one⟩
  apply Measure.eq_of_cdf
  ext t
  have hico : icoGainMeasure 1 (σSq i) ⟨0, Nat.zero_lt_one⟩ =
      (Measure.pi fun _ : Fin 1 ↦ expMeasure (1 / σSq i)).map
        (TauCeti.orderStatistic ⟨0, Nat.zero_lt_one⟩) := rfl
  rw [hico, TauCeti.Probability.cdf_map_orderStatistic_pi]
  simp [scoGainMeasure]

private lemma icoGainMeasure_Ici_one_pos (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    0 < (icoGainMeasure L σSq i).real (Set.Ici 1) := by
  have hr := one_div_pos.mpr hσ; have _ := isProbabilityMeasure_expMeasure hr
  have _ := icoGainMeasure_isProbability L hσ i
  let F := 1 - Real.exp (-(1 / σSq))
  have h1mF : 0 < 1 - F := by dsimp [F]; rw [sub_sub_cancel]; exact Real.exp_pos _
  have hF : 0 ≤ F := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le))
  let t : ℕ → ℝ := fun j ↦ (L.choose j : ℝ) * F ^ j * (1 - F) ^ (L - j)
  have hbin : ∑ j ∈ Finset.range (L + 1), t j = 1 := by
    simpa [t, mul_assoc, mul_comm, mul_left_comm] using (add_pow F (1 - F) L).symm
  have hcdf : cdf (icoGainMeasure L σSq i) 1 = ∑ j ∈ Finset.Icc (L - i.1) L, t j := by
    have hico : icoGainMeasure L σSq i =
        (Measure.pi fun _ : Fin L ↦ expMeasure (1 / σSq)).map
          (TauCeti.orderStatistic ⟨L - 1 - i.1, by omega⟩) := rfl
    rw [hico, TauCeti.Probability.cdf_map_orderStatistic_pi,
      show (⟨L - 1 - i.1, by omega⟩ : Fin L).1 + 1 = L - i.1 by simp; omega, cdf_expMeasure_eq hr]
    simp [F, t]
  have hsub : t 0 + cdf (icoGainMeasure L σSq i) 1 ≤ 1 := by
    rw [hcdf, ← Finset.sum_insert (fun h ↦ by simp only [Finset.mem_Icc] at h; omega), ← hbin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.mpr (by
      rcases Finset.mem_insert.mp hj with rfl | hj <;>
        [exact Nat.zero_lt_succ L; exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2]))
      fun _ _ _ ↦ by dsimp [t]; positivity
  have hcompl : (icoGainMeasure L σSq i).real (Set.Ioi 1) = 1 - cdf (icoGainMeasure L σSq i) 1 :=
    by rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  have ht0 : 0 < t 0 := by dsimp [t]; simpa using pow_pos h1mF L
  linarith [measureReal_mono (μ := icoGainMeasure L σSq i) (Set.Ioi_subset_Ici_self (a := 1))]

private lemma scoGainMeasure_Ici_one_pos {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) :
    0 < (scoGainMeasure σSq i).real (Set.Ici 1) := by
  rw [scoGainMeasure_eq_icoGainMeasure_one σSq i hσ]
  exact icoGainMeasure_Ici_one_pos 1 hσ ⟨0, Nat.zero_lt_one⟩

private lemma one_third_lt_exp_neg_one : (1 / 3 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
  linarith [Real.exp_one_lt_d9]

private lemma exponentialPDFReal_eq_ite {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    exponentialPDFReal r γ = if 0 ≤ γ then r * Real.exp (-(r * γ)) else 0 :=
  (ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg hr γ)
    (by split_ifs <;> positivity)).mp (exponentialPDF_eq r γ)

private lemma measurable_icoGainPDF (L : ℕ) (σSq : ℝ) (i : Fin L) :
    Measurable (icoGainPDF L σSq i) := by
  rw [funext (icoGainPDF_def L σSq i)]
  exact Measurable.ite (measurableSet_Ici (a := (0 : ℝ))) (by fun_prop) measurable_const

private lemma integrable_id_icoGainMeasure (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    Integrable id (icoGainMeasure L σSq i) := by
  have hr := one_div_pos.mpr hσ
  have hm := (measurable_icoGainPDF L σSq i).aemeasurable (μ := volume)
  have hpow1 := (TauCeti.Probability.integrable_expMeasure_iff (g := id) hr).mp
    (integrable_id_expMeasure hr)
  rw [icoGainMeasure_eq_withDensity L hσ i, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hm (Eventually.of_forall (icoGainPDF_nonneg L hσ i))]
  refine (hpow1.const_mul ((L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ))).mono'
    (hm.smul aemeasurable_id).aestronglyMeasurable (Eventually.of_forall fun γ ↦ ?_)
  by_cases hγ : 0 ≤ γ
  · simp only [smul_eq_mul, id_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (icoGainPDF_nonneg L hσ i γ) hγ),
      icoGainPDF_of_nonneg L σSq i hγ, exponentialPDFReal_eq_ite hr]
    simp only [hγ, ↓reduceIte]
    have h1me_nn : 0 ≤ 1 - Real.exp (-(γ / σSq)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hγ hσ.le)))
    have hpow := pow_le_one₀ h1me_nn (by linarith [Real.exp_pos (-(γ / σSq))]) (n := L - 1 - i.1)
    have hexp : Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) ≤ Real.exp (-(1 / σSq * γ)) := by
      rw [Real.exp_le_exp,
        show ((i.1 + 1 : ℕ) : ℝ) * γ / σSq = ((i.1 + 1 : ℕ) : ℝ) * (1 / σSq * γ) by ring]
      have h1 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1 + 1)
      nlinarith [mul_nonneg hr.le hγ]
    calc _ ≤ (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * (1 / σSq) *
          Real.exp (-(1 / σSq * γ)) * 1 * γ := by gcongr
      _ = _ := by ring
  · rw [icoGainPDF_of_neg L σSq i (not_le.mp hγ), exponentialPDFReal_eq_ite hr,
      ite_eq_right_iff.mpr fun h ↦ absurd h hγ]; simp

private lemma integrable_id_scoGainMeasure {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L)
    (hσ : 0 < σSq i) : Integrable id (scoGainMeasure σSq i) := by
  change Integrable id (expMeasure (1 / σSq i))
  exact integrable_id_expMeasure (one_div_pos.mpr hσ)

private lemma integrable_logb_one_add_mul_of_integrable_id {μγ : Measure ℝ}
    (hsupp : μγ (Set.Iio 0) = 0) (hint : Integrable id μγ)
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun γ : ℝ ↦ Real.logb 2 (1 + r * γ)) μγ := by
  have hmeas : Measurable (fun γ : ℝ ↦ Real.logb 2 (1 + r * γ)) := by
    change Measurable fun γ : ℝ ↦ Real.log (1 + r * γ) / Real.log 2; fun_prop
  refine (hint.const_mul (r / Real.log 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iio_zero hsupp] with γ hγ
  rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hr hγ]))]
  exact (logb_one_add_le_div (mul_nonneg hr hγ)).trans_eq (by simp [id_eq]; ring)

private noncomputable def bimaBitShare {L : ℕ} (M : Fin L → ℕ) (i : Fin L) : ℝ :=
  Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)

private lemma logb_bimaModOrder_pos {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    (i : Fin L) : 0 < Real.logb 2 (bimaModulationOrder M : ℝ) := by
  have hMbw : 2 ≤ bimaModulationOrder M := by
    rw [bimaModulationOrder_apply, ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i)]
    exact (hM i).trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ ↦ by
      have := hM j; omega))
  exact Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < bimaModulationOrder M))

private lemma bimaBitShare_pos {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j) (i : Fin L) :
    0 < bimaBitShare M i :=
  div_pos (Real.logb_pos one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 < M i)))
    (logb_bimaModOrder_pos hM i)

private lemma bimaErgodicCapacity_eq_share_mul {L : ℕ} (M : Fin L → ℕ) (ρ : ℝ)
    (μγ : Measure ℝ) (i : Fin L) :
    bimaErgodicCapacity M ρ μγ i = bimaBitShare M i * ∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) ∂μγ := by
  change ∫ γ : ℝ, bimaBitShare M i * Real.logb 2 (1 + ρ * γ) ∂μγ = _
  exact integral_const_mul _ _

private lemma tendsto_integral_logb_one_add_mul_atTop {μγ : Measure ℝ} [IsProbabilityMeasure μγ]
    (hsupp : μγ (Set.Iio 0) = 0) (hIci : 0 < μγ.real (Set.Ici 1))
    (hint : ∀ r : ℝ, 0 < r → Integrable (fun γ : ℝ ↦ Real.logb 2 (1 + r * γ)) μγ) :
    Tendsto (fun r : ℝ ↦ ∫ γ : ℝ, Real.logb 2 (1 + r * γ) ∂μγ) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (((Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop 1 tendsto_id)).atTop_div_const
      (Real.log_pos one_lt_two)).atTop_mul_const hIci)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hnn : 0 ≤ᵐ[μγ] fun γ : ℝ ↦ Real.logb 2 (1 + r * γ) := (ae_nonneg_of_Iio_zero hsupp).mono
    fun γ hγ ↦ Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hr.le hγ])
  calc Real.logb 2 (1 + r) * μγ.real (Set.Ici 1)
      = ∫ _ in Set.Ici (1 : ℝ), Real.logb 2 (1 + r) ∂μγ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ γ in Set.Ici (1 : ℝ), Real.logb 2 (1 + r * γ) ∂μγ := setIntegral_mono_on
        (integrableOn_const (measure_lt_top _ _).ne) (hint r hr).integrableOn measurableSet_Ici
        fun γ hγ ↦
          Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith [Set.mem_Ici.mp hγ])
    _ ≤ _ := setIntegral_le_integral (hint r hr) hnn

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma one_sub_exp_neg_ge_half_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have h3 : (1 + x)⁻¹ ≤ 1 - x / 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  linarith

private lemma integrable_icoGainPDF_mul {L : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L)
    {f : ℝ → ℝ} (hf : Integrable f (icoGainMeasure L σSq i)) :
    Integrable (fun γ ↦ icoGainPDF L σSq i γ * f γ) volume := by
  have hm := (measurable_icoGainPDF L σSq i).aemeasurable (μ := volume)
  rw [icoGainMeasure_eq_withDensity L hσ i, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hm (Eventually.of_forall (icoGainPDF_nonneg L hσ i))] at hf
  simpa [smul_eq_mul] using hf

private lemma integral_icoGainMeasure_eq {L : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L)
    (f : ℝ → ℝ) :
    ∫ γ : ℝ, f γ ∂icoGainMeasure L σSq i = ∫ γ : ℝ, icoGainPDF L σSq i γ * f γ := by
  have hm := (measurable_icoGainPDF L σSq i).aemeasurable (μ := volume)
  rw [icoGainMeasure_eq_withDensity L hσ i, TauCeti.Probability.integral_withDensity_ofReal hm
    (Eventually.of_forall (icoGainPDF_nonneg L hσ i))]
  simp_rw [smul_eq_mul]

private lemma convSINR_nonneg {L : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {α δ : Fin L → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hδ : ∀ j, 0 ≤ δ j) {γ : ℝ} (hγ : 0 ≤ γ) (i : Fin L) :
    0 ≤ convSINR ρ α γ δ i := by
  have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ioi i) ↦ mul_nonneg (hα j) (hδ j)
  have h2 := Finset.sum_nonneg fun p (_ : p ∈ Finset.Iio i) ↦ hα p
  change 0 ≤ ρ * α i * γ /
    (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j + ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1)
  exact div_nonneg (mul_nonneg (mul_nonneg hρ (hα i)) hγ) (by positivity)

private lemma convAchievableRate_nonneg {L : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {α δ : Fin L → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hδ : ∀ j, 0 ≤ δ j) {γ : ℝ} (hγ : 0 ≤ γ) (i : Fin L) :
    0 ≤ convAchievableRate ρ α γ δ i := by
  change 0 ≤ Real.logb 2 (1 + convSINR ρ α γ δ i)
  exact Real.logb_nonneg one_lt_two (by linarith [convSINR_nonneg hρ hα hδ hγ i])

/-! ### High-SNR Ergodic Capacity Divergence vs. Conventional NOMA Ceiling (Remark 1) -/

/-- For any probability gain law on $[0, \infty)$ with positive tail mass on $[1, \infty)$ and
finite first moment, the BIMA ergodic capacity of device `i` diverges to $+\infty$ as
$\rho \to \infty$. -/
theorem tendsto_bimaErgodicCapacity_atTop {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    (μγ : Measure ℝ) [IsProbabilityMeasure μγ] (hsupp : μγ (Set.Iio 0) = 0)
    (hIci : 0 < μγ.real (Set.Ici 1)) (hint : Integrable id μγ) (i : Fin L) :
    Tendsto (fun ρ : ℝ ↦ bimaErgodicCapacity M ρ μγ i) atTop atTop := by
  simp_rw [bimaErgodicCapacity_eq_share_mul]
  exact (tendsto_integral_logb_one_add_mul_atTop hsupp hIci
    fun r hr ↦ integrable_logb_one_add_mul_of_integrable_id hsupp hint hr.le).const_mul_atTop
    (bimaBitShare_pos hM i)

/-- Under ICO with $M_j \ge 2$ and $\sigma^2 > 0$, every BIMA ergodic capacity diverges. -/
theorem tendsto_bimaErgodicCapacity_ico_atTop {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    Tendsto (fun ρ : ℝ ↦ bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i) atTop atTop :=
  have _ := icoGainMeasure_isProbability L hσ i
  tendsto_bimaErgodicCapacity_atTop hM _ (icoGainMeasure_Iio_zero L hσ i)
    (icoGainMeasure_Ici_one_pos L hσ i) (integrable_id_icoGainMeasure L hσ i) i

/-- Under SCO with $M_j \ge 2$ and $\sigma_i^2 > 0$, every BIMA ergodic capacity diverges. -/
theorem tendsto_bimaErgodicCapacity_sco_atTop {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) :
    Tendsto (fun ρ : ℝ ↦ bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i) atTop atTop :=
  have _ := scoGainMeasure_isProbability i hσ
  tendsto_bimaErgodicCapacity_atTop hM _ (scoGainMeasure_Iio_zero i)
    (scoGainMeasure_Ici_one_pos i hσ) (integrable_id_scoGainMeasure i hσ) i

private lemma bimaErgodicCapacity_nonneg {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μγ : Measure ℝ) (hsupp : μγ (Set.Iio 0) = 0) (i : Fin L) :
    0 ≤ bimaErgodicCapacity M ρ μγ i := by
  rw [bimaErgodicCapacity_eq_share_mul]
  exact mul_nonneg (bimaBitShare_pos hM i).le (integral_nonneg_of_ae
    ((ae_nonneg_of_Iio_zero hsupp).mono fun γ hγ ↦ Real.logb_nonneg one_lt_two (by nlinarith)))

private lemma tendsto_sum_bimaErgodicCapacity_atTop {L : ℕ} (hL : 1 ≤ L) {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) (μγ : Fin L → Measure ℝ)
    (hsupp : ∀ i, μγ i (Set.Iio 0) = 0)
    (hdiv : Tendsto (fun ρ : ℝ ↦ bimaErgodicCapacity M ρ (μγ ⟨0, hL⟩) ⟨0, hL⟩) atTop atTop) :
    Tendsto (fun ρ : ℝ ↦ ∑ i : Fin L, bimaErgodicCapacity M ρ (μγ i) i) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
  exact Finset.single_le_sum (f := fun i : Fin L ↦ bimaErgodicCapacity M ρ (μγ i) i)
    (fun i _ ↦ bimaErgodicCapacity_nonneg hM hρ _ (hsupp i) i) (Finset.mem_univ _)

/-- Under ICO with $L \ge 1$, $M_j \ge 2$, and $\sigma^2 > 0$, the BIMA sum capacity diverges.
-/
theorem tendsto_sum_bimaErgodicCapacity_ico_atTop {L : ℕ} (hL : 1 ≤ L) {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {σSq : ℝ} (hσ : 0 < σSq) :
    Tendsto (fun ρ : ℝ ↦ ∑ i : Fin L, bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i)
      atTop atTop :=
  tendsto_sum_bimaErgodicCapacity_atTop hL hM _ (fun i ↦ icoGainMeasure_Iio_zero L hσ i)
    (tendsto_bimaErgodicCapacity_ico_atTop hM hσ ⟨0, hL⟩)

/-- Under SCO with $L \ge 1$, $M_j \ge 2$, and $\sigma_i^2 > 0$, the BIMA sum capacity diverges.
-/
theorem tendsto_sum_bimaErgodicCapacity_sco_atTop {L : ℕ} (hL : 1 ≤ L) {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {σSq : Fin L → ℝ} (hσ : ∀ i : Fin L, 0 < σSq i) :
    Tendsto (fun ρ : ℝ ↦ ∑ i : Fin L, bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i)
      atTop atTop :=
  tendsto_sum_bimaErgodicCapacity_atTop hL hM _ (fun i ↦ scoGainMeasure_Iio_zero i)
    (tendsto_bimaErgodicCapacity_sco_atTop hM ⟨0, hL⟩ (hσ _))

private lemma measurable_convAchievableRate {L : ℕ} (ρ : ℝ) (α δ : Fin L → ℝ) (i : Fin L) :
    Measurable (fun γ : ℝ ↦ convAchievableRate ρ α γ δ i) := by
  change Measurable fun γ : ℝ ↦ Real.log (1 + ρ * α i * γ /
    (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j + ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1)) / Real.log 2
  fun_prop

private lemma non_first_interference_pos {L : ℕ} {α δ : Fin L → ℝ} (hα : ∀ j : Fin L, 0 ≤ α j)
    (hδ : ∀ j : Fin L, 0 ≤ δ j) {i : Fin L} (hi : 1 ≤ i.1) (hα0 : 0 < α ⟨0, by omega⟩) :
    0 < ∑ j ∈ Finset.Ioi i, α j * δ j + ∑ p ∈ Finset.Iio i, α p := by
  have h1 : α ⟨0, by omega⟩ ≤ ∑ p ∈ Finset.Iio i, α p := Finset.single_le_sum (fun p _ ↦ hα p)
    (Finset.mem_Iio.mpr (by simpa [Fin.lt_def] using Nat.succ_le_iff.mp hi))
  have h2 : 0 ≤ ∑ j ∈ Finset.Ioi i, α j * δ j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (hδ j)
  linarith

private lemma convAchievableRate_nonneg_and_le {L : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {α δ : Fin L → ℝ}
    (hα : ∀ j : Fin L, 0 ≤ α j) {i : Fin L} {γ : ℝ} (hγ : 0 ≤ γ)
    {Ii : ℝ} (hIi_eq : Ii = ∑ j ∈ Finset.Ioi i, α j * δ j + ∑ p ∈ Finset.Iio i, α p)
    (hIi_pos : 0 < Ii) :
    0 ≤ convAchievableRate ρ α γ δ i ∧
      convAchievableRate ρ α γ δ i ≤ Real.logb 2 (1 + α i / Ii) := by
  have hden_eq : ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
      ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1 = ρ * γ * Ii + 1 := by rw [hIi_eq]; ring
  have hden : 0 < ρ * γ * Ii + 1 := by positivity
  have hsinr_eq : convSINR ρ α γ δ i = ρ * α i * γ / (ρ * γ * Ii + 1) := by
    change ρ * α i * γ / (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
      ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1) = _
    rw [hden_eq]
  have hsinr_nn : 0 ≤ convSINR ρ α γ δ i := by
    rw [hsinr_eq]; exact div_nonneg (mul_nonneg (mul_nonneg hρ (hα i)) hγ) hden.le
  have hsinr_le : convSINR ρ α γ δ i ≤ α i / Ii := by
    rw [hsinr_eq, div_le_div_iff₀ hden hIi_pos]; nlinarith [hα i]
  change 0 ≤ Real.logb 2 (1 + convSINR ρ α γ δ i) ∧
    Real.logb 2 (1 + convSINR ρ α γ δ i) ≤ Real.logb 2 (1 + α i / Ii)
  exact ⟨Real.logb_nonneg one_lt_two (by linarith),
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)⟩

/-- Every non-first user ($i \ge 1$) in conventional NOMA with $\alpha_0 > 0$, $\alpha_j \ge 0$,
and $\delta_j \ge 0$ satisfies the uniform capacity ceiling
$C_i^{(\mathrm{conv})} \le \log_2(1 + \alpha_i / I_i)$ for all $\rho \ge 0$, where
$I_i = \sum_{j > i} \alpha_j \delta_j + \sum_{p < i} \alpha_p \ge \alpha_0 > 0$. -/
theorem convErgodicCapacity_le_of_non_first {L : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {α δ : Fin L → ℝ}
    (hα : ∀ j : Fin L, 0 ≤ α j) (hδ : ∀ j : Fin L, 0 ≤ δ j) (μγ : Measure ℝ)
    [IsProbabilityMeasure μγ] (hsupp : μγ (Set.Iio 0) = 0) {i : Fin L} (hi : 1 ≤ i.1)
    (hα0 : 0 < α ⟨0, by omega⟩) :
    let Ii : ℝ := ∑ j ∈ Finset.Ioi i, α j * δ j + ∑ p ∈ Finset.Iio i, α p
    convErgodicCapacity ρ α δ μγ i ≤ Real.logb 2 (1 + α i / Ii) := by
  intro Ii; have hIi := non_first_interference_pos hα hδ hi hα0
  have h0 := ae_nonneg_of_Iio_zero hsupp
  change ∫ γ : ℝ, convAchievableRate ρ α γ δ i ∂μγ ≤ Real.logb 2 (1 + α i / Ii)
  rw [← show ∫ _ : ℝ, Real.logb 2 (1 + α i / Ii) ∂μγ =
      Real.logb 2 (1 + α i / Ii) by rw [integral_const, probReal_univ, one_smul]]
  refine integral_mono_ae ((integrable_const (Real.logb 2 (1 + α i / Ii))).mono'
    (measurable_convAchievableRate ρ α δ i).aestronglyMeasurable (h0.mono fun γ hγ ↦ ?_))
    (integrable_const _) (h0.mono fun γ hγ ↦ (convAchievableRate_nonneg_and_le hρ hα hγ rfl hIi).2)
  have hle := convAchievableRate_nonneg_and_le hρ hα hγ rfl hIi
  rw [Real.norm_of_nonneg hle.1]; exact hle.2

/-- Whenever $\mu_\gamma(\{0\}) = 0$ and $\mu_\gamma((-\infty, 0)) = 0$, every non-first user's
conventional NOMA ergodic capacity converges to the finite interference-limited ceiling
$\log_2(1 + \alpha_i / I_i)$ as $\rho \to \infty$. -/
theorem tendsto_convErgodicCapacity_of_non_first {L : ℕ} {α δ : Fin L → ℝ}
    (hα : ∀ j : Fin L, 0 ≤ α j) (hδ : ∀ j : Fin L, 0 ≤ δ j) (μγ : Measure ℝ)
    [IsProbabilityMeasure μγ] (hsupp : μγ (Set.Iio 0) = 0) (hzero : μγ {0} = 0)
    {i : Fin L} (hi : 1 ≤ i.1) (hα0 : 0 < α ⟨0, by omega⟩) :
    let Ii : ℝ := ∑ j ∈ Finset.Ioi i, α j * δ j + ∑ p ∈ Finset.Iio i, α p
    Tendsto (fun ρ : ℝ ↦ convErgodicCapacity ρ α δ μγ i) atTop
      (𝓝 (Real.logb 2 (1 + α i / Ii))) := by
  intro Ii; have hIi := non_first_interference_pos hα hδ hi hα0
  have hpos_ae := ae_pos_of_Iio_zero_singleton hsupp hzero
  change Tendsto (fun ρ : ℝ ↦ ∫ γ : ℝ, convAchievableRate ρ α γ δ i ∂μγ) atTop _
  rw [← show ∫ _ : ℝ, Real.logb 2 (1 + α i / Ii) ∂μγ = Real.logb 2 (1 + α i / Ii) by
    rw [integral_const, probReal_univ, one_smul]]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.logb 2 (1 + α i / Ii))
    (Eventually.of_forall fun ρ ↦ (measurable_convAchievableRate ρ α δ i).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    filter_upwards [hpos_ae] with γ hγ
    have hle := convAchievableRate_nonneg_and_le hρ hα hγ.le rfl hIi
    rw [Real.norm_of_nonneg hle.1]; exact hle.2
  · filter_upwards [hpos_ae] with γ hγ
    have hev : (fun ρ : ℝ ↦ (α i * γ) / (γ * Ii + ρ⁻¹)) =ᶠ[atTop]
        (fun ρ : ℝ ↦ convSINR ρ α γ δ i) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      have hsinr : convSINR ρ α γ δ i = ρ * α i * γ / (ρ * γ * Ii + 1) := by
        change ρ * α i * γ / (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
          ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1) = _
        rw [show ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
          ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1 = ρ * γ * Ii + 1 by dsimp [Ii]; ring]
      rw [hsinr]; field_simp [hρ.ne']
    have hdiv : Tendsto (fun ρ : ℝ ↦ (α i * γ) / (γ * Ii + ρ⁻¹)) atTop (𝓝 (α i / Ii)) := by
      rw [show α i / Ii = (α i * γ) / (γ * Ii) by field_simp [hγ.ne', hIi.ne']]
      exact tendsto_const_nhds.div
        (by simpa using (tendsto_const_nhds (x := γ * Ii)).add tendsto_inv_atTop_zero)
        (mul_pos hγ hIi).ne'
    have hcr (ρ : ℝ) : convAchievableRate ρ α γ δ i = Real.logb 2 (1 + convSINR ρ α γ δ i) := rfl
    simp_rw [hcr, Real.logb]
    exact ((tendsto_const_nhds.add (hdiv.congr' hev)).log
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hα i) hIi.le)).ne').div_const _

private lemma convErgodicCapacity_first_perfectSIC_eq {L : ℕ} (hL : 0 < L) {ρ : ℝ}
    {α δ : Fin L → ℝ} (hδ0 : ∑ j ∈ Finset.Ioi (⟨0, hL⟩ : Fin L), α j * δ j = 0)
    (μγ : Measure ℝ) :
    convErgodicCapacity ρ α δ μγ ⟨0, hL⟩ =
      ∫ γ : ℝ, Real.logb 2 (1 + (ρ * α ⟨0, hL⟩) * γ) ∂μγ := by
  change ∫ γ : ℝ, Real.logb 2 (1 + convSINR ρ α γ δ ⟨0, hL⟩) ∂μγ = _
  congr 1; ext γ
  have hsinr : convSINR ρ α γ δ ⟨0, hL⟩ = ρ * α ⟨0, hL⟩ * γ /
      (ρ * γ * ∑ j ∈ Finset.Ioi (⟨0, hL⟩ : Fin L), α j * δ j +
        ρ * γ * ∑ p ∈ Finset.Iio (⟨0, hL⟩ : Fin L), α p + 1) := rfl
  rw [hsinr, hδ0,
    show Finset.Iio (⟨0, hL⟩ : Fin L) = ∅ by ext j; simp [Fin.lt_def], Finset.sum_empty,
    mul_zero, add_zero, zero_add, div_one, mul_assoc, mul_comm (α ⟨0, hL⟩) γ, ← mul_assoc]

/-- Under perfect SIC on the first user ($\sum_{j > 0} \alpha_j \delta_j = 0$) with
$\alpha_0 > 0$, the first user's conventional NOMA ergodic capacity diverges to $+\infty$ as
$\rho \to \infty$ for any gain law with positive mass on $[1, \infty)$ and finite first moment. -/
theorem tendsto_convErgodicCapacity_first_perfectSIC {L : ℕ} (hL : 0 < L) {α δ : Fin L → ℝ}
    (hα0 : 0 < α ⟨0, hL⟩) (hδ0 : ∑ j ∈ Finset.Ioi (⟨0, hL⟩ : Fin L), α j * δ j = 0)
    (μγ : Measure ℝ) [IsProbabilityMeasure μγ] (hsupp : μγ (Set.Iio 0) = 0)
    (hIci : 0 < μγ.real (Set.Ici 1)) (hint : Integrable id μγ) :
    Tendsto (fun ρ : ℝ ↦ convErgodicCapacity ρ α δ μγ ⟨0, hL⟩) atTop atTop := by
  simp_rw [convErgodicCapacity_first_perfectSIC_eq hL hδ0]
  exact (tendsto_integral_logb_one_add_mul_atTop hsupp hIci
    fun r hr ↦ integrable_logb_one_add_mul_of_integrable_id hsupp hint hr.le).comp
    (tendsto_id.atTop_mul_const hα0)

/-- First-user conventional NOMA ergodic capacity divergence under ICO with perfect SIC. -/
theorem tendsto_convErgodicCapacity_first_perfectSIC_ico {L : ℕ} (hL : 0 < L) {α δ : Fin L → ℝ}
    (hα0 : 0 < α ⟨0, hL⟩) (hδ0 : ∑ j ∈ Finset.Ioi (⟨0, hL⟩ : Fin L), α j * δ j = 0)
    {σSq : ℝ} (hσ : 0 < σSq) :
    Tendsto (fun ρ : ℝ ↦ convErgodicCapacity ρ α δ (icoGainMeasure L σSq ⟨0, hL⟩) ⟨0, hL⟩)
      atTop atTop :=
  have _ := icoGainMeasure_isProbability L hσ ⟨0, hL⟩
  tendsto_convErgodicCapacity_first_perfectSIC hL hα0 hδ0 _ (icoGainMeasure_Iio_zero L hσ ⟨0, hL⟩)
    (icoGainMeasure_Ici_one_pos L hσ ⟨0, hL⟩) (integrable_id_icoGainMeasure L hσ ⟨0, hL⟩)

/-- First-user conventional NOMA ergodic capacity divergence under SCO with perfect SIC. -/
theorem tendsto_convErgodicCapacity_first_perfectSIC_sco {L : ℕ} (hL : 0 < L) {α δ : Fin L → ℝ}
    (hα0 : 0 < α ⟨0, hL⟩) (hδ0 : ∑ j ∈ Finset.Ioi (⟨0, hL⟩ : Fin L), α j * δ j = 0)
    {σSq : Fin L → ℝ} (hσ : 0 < σSq ⟨0, hL⟩) :
    Tendsto (fun ρ : ℝ ↦ convErgodicCapacity ρ α δ (scoGainMeasure σSq ⟨0, hL⟩) ⟨0, hL⟩)
      atTop atTop :=
  have _ := scoGainMeasure_isProbability ⟨0, hL⟩ hσ
  tendsto_convErgodicCapacity_first_perfectSIC hL hα0 hδ0 _ (scoGainMeasure_Iio_zero ⟨0, hL⟩)
    (scoGainMeasure_Ici_one_pos ⟨0, hL⟩ hσ) (integrable_id_scoGainMeasure ⟨0, hL⟩ hσ)

private lemma validPowerAllocation_two_qpsk_one_fifth :
    ValidPowerAllocation ![4, 4] ![1 / 5, 4 / 5] := by
  refine ⟨fun i ↦ ?_, fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  fin_cases i
  · change ((4 : ℕ) - 1 : ℝ) * (∑ j ∈ Finset.Iio (0 : Fin 2), _) ^ 2 < 1 / 5
    rw [show Finset.Iio (0 : Fin 2) = ∅ by decide, Finset.sum_empty]; norm_num
  · change ((4 : ℕ) - 1 : ℝ) * (∑ j ∈ Finset.Iio (1 : Fin 2),
      Real.sqrt ((![1 / 5, 4 / 5] : Fin 2 → ℝ) j / (((![4, 4] : Fin 2 → ℕ) j : ℝ) - 1)) *
        (Real.sqrt ((![4, 4] : Fin 2 → ℕ) j : ℝ) - 1)) ^ 2 < 4 / 5
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show Finset.Iio (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
    simp only [Matrix.cons_val_zero, Nat.cast_ofNat, hs4, show (2 : ℝ) - 1 = 1 by norm_num,
      mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 5 / (4 - 1))]; norm_num

private lemma bimaBitShare_two_qpsk (i : Fin 2) : bimaBitShare ![4, 4] i = 1 / 2 := by
  have hMbw : bimaModulationOrder ![4, 4] = 16 := by
    rw [bimaModulationOrder_apply, Fin.prod_univ_two]; norm_num
  have hMi : (![4, 4] : Fin 2 → ℕ) i = 4 := by fin_cases i <;> rfl
  rw [bimaBitShare, hMbw, hMi, Nat.cast_ofNat, Nat.cast_ofNat,
    show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
  push_cast; field_simp [(Real.logb_pos one_lt_two (by norm_num : (1 : ℝ) < 4)).ne']

/-- Disproof of the unconditional sum-rate inequality in Section V-B Remark 1: even under valid
finite-alphabet power allocation ($L = 2$, $M = (4, 4)$, $\alpha = (1/5, 4/5)$), Rayleigh SCO
channel ordering $\sigma_0^2 = 10000 > \sigma_1^2 = 1$, and perfect SIC ($\delta = 0$) at
$\rho = 1$, conventional NOMA achieves strictly higher ergodic sum rate than BIMA. -/
theorem remark1_conv_sum_rate_gt_bima_counterexample :
    let M : Fin 2 → ℕ := ![4, 4]
    let α : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let δ : Fin 2 → ℝ := 0
    let σSq : Fin 2 → ℝ := ![10000, 1]
    ValidPowerAllocation M α ∧ σSq 1 < σSq 0 ∧ 0 < σSq 1 ∧
      ∑ i : Fin 2, bimaErgodicCapacity M 1 (scoGainMeasure σSq i) i <
        ∑ i : Fin 2, convErgodicCapacity 1 α δ (scoGainMeasure σSq i) i := by
  intro M α δ σSq
  refine ⟨validPowerAllocation_two_qpsk_one_fifth, by norm_num [σSq], by norm_num [σSq], ?_⟩
  have hσ0 : 0 < σSq 0 := by norm_num [σSq];
  have hσ1 : 0 < σSq 1 := by norm_num [σSq]
  have := scoGainMeasure_isProbability 0 hσ0; have := scoGainMeasure_isProbability 1 hσ1
  have hsupp0 := scoGainMeasure_Iio_zero (σSq := σSq) 0
  have hsupp1 := scoGainMeasure_Iio_zero (σSq := σSq) 1
  have hbima_sum : ∑ i : Fin 2, bimaErgodicCapacity M 1 (scoGainMeasure σSq i) i =
      (1 / 2) * (∫ γ : ℝ, Real.logb 2 (1 + γ) ∂scoGainMeasure σSq 0) +
        (1 / 2) * (∫ γ : ℝ, Real.logb 2 (1 + γ) ∂scoGainMeasure σSq 1) := by
    rw [Fin.sum_univ_two, bimaErgodicCapacity_eq_share_mul, bimaErgodicCapacity_eq_share_mul,
      bimaBitShare_two_qpsk 0, bimaBitShare_two_qpsk 1]; simp_rw [one_mul]
  have hconv0_eq : convErgodicCapacity 1 α δ (scoGainMeasure σSq 0) 0 =
      ∫ γ : ℝ, Real.logb 2 (1 + γ / 5) ∂scoGainMeasure σSq 0 := by
    rw [show (0 : Fin 2) = ⟨0, zero_lt_two⟩ from rfl,
      convErgodicCapacity_first_perfectSIC_eq zero_lt_two (by simp [δ])]
    simp_rw [one_mul, show α ⟨0, zero_lt_two⟩ = 1 / 5 from rfl, one_div_mul_eq_div]
  have hconv1_nn : 0 ≤ convErgodicCapacity 1 α δ (scoGainMeasure σSq 1) 1 := by
    change 0 ≤ ∫ γ : ℝ, convAchievableRate 1 α γ δ 1 ∂scoGainMeasure σSq 1
    exact integral_nonneg_of_ae ((ae_nonneg_of_Iio_zero hsupp1).mono fun γ hγ ↦
      convAchievableRate_nonneg zero_le_one (fun j ↦ by fin_cases j <;> norm_num [α])
        (fun _ ↦ le_rfl) hγ 1)
  have hint_b0 : Integrable (fun γ : ℝ ↦ (1 / 2) * Real.logb 2 (1 + γ)) (scoGainMeasure σSq 0) :=
    by simpa using (integrable_logb_one_add_mul_of_integrable_id hsupp0
      (integrable_id_scoGainMeasure 0 hσ0) zero_le_one).const_mul (1 / 2)
  have hint_c0 : Integrable (fun γ : ℝ ↦ Real.logb 2 (1 + γ / 5)) (scoGainMeasure σSq 0) := by
    simpa [div_eq_mul_inv, mul_comm] using integrable_logb_one_add_mul_of_integrable_id hsupp0
      (integrable_id_scoGainMeasure 0 hσ0) (by norm_num : (0 : ℝ) ≤ 1 / 5)
  let g₁ := (Set.Ico (0 : ℝ) 15).indicator (fun _ ↦ (-2 : ℝ))
  let g₂ := (Set.Ici (10000 : ℝ)).indicator (fun _ ↦ (4 : ℝ))
  have hg₁ : Integrable g₁ (scoGainMeasure σSq 0) :=
    (integrableOn_const (measure_lt_top _ _).ne).integrable_indicator measurableSet_Ico
  have hg₂ : Integrable g₂ (scoGainMeasure σSq 0) :=
    (integrableOn_const (measure_lt_top _ _).ne).integrable_indicator measurableSet_Ici
  have hg_mono : -2 * (scoGainMeasure σSq 0).real (Set.Ico (0 : ℝ) 15) +
      4 * (scoGainMeasure σSq 0).real (Set.Ici (10000 : ℝ)) ≤
      (∫ γ : ℝ, Real.logb 2 (1 + γ / 5) ∂scoGainMeasure σSq 0) -
        (1 / 2) * (∫ γ : ℝ, Real.logb 2 (1 + γ) ∂scoGainMeasure σSq 0) := by
    rw [← integral_const_mul, ← integral_sub hint_c0 hint_b0,
      ← show ∫ γ, g₁ γ ∂scoGainMeasure σSq 0 = -2 * (scoGainMeasure σSq 0).real (Set.Ico 0 15)
        by rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_comm],
      ← show ∫ γ, g₂ γ ∂scoGainMeasure σSq 0 = 4 * (scoGainMeasure σSq 0).real (Set.Ici 10000)
        by rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm],
      ← integral_add hg₁ hg₂]
    refine integral_mono_ae (hg₁.add hg₂) (hint_c0.sub hint_b0)
      ((ae_nonneg_of_Iio_zero hsupp0).mono fun γ hγ ↦ ?_)
    have htwo : 2 * Real.logb 2 (1 + γ / 5) = Real.logb 2 ((1 + γ / 5) ^ 2) := by
      rw [Real.logb_pow]; push_cast; ring
    dsimp [g₁, g₂]; by_cases h10k : 10000 ≤ γ
    · have h8 : Real.logb 2 (256 * (1 + γ)) = 8 + Real.logb 2 (1 + γ) := by
        rw [Real.logb_mul (by norm_num) (by linarith), show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by
          norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; push_cast; ring
      have hlog := Real.logb_le_logb_of_le one_lt_two (by linarith)
        (by nlinarith : 256 * (1 + γ) ≤ (1 + γ / 5) ^ 2)
      rw [Set.indicator_of_notMem (fun h ↦ by linarith [h.2]),
        Set.indicator_of_mem (Set.mem_Ici.mpr h10k)]; linarith
    · rw [Set.indicator_of_notMem (fun h ↦ h10k (Set.mem_Ici.mp h))]
      by_cases h15 : 15 ≤ γ
      · rw [Set.indicator_of_notMem (fun h ↦ by linarith [h.2])]
        linarith [Real.logb_le_logb_of_le one_lt_two (by linarith)
          (by nlinarith : 1 + γ ≤ (1 + γ / 5) ^ 2)]
      · rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hγ, not_le.mp h15⟩)]
        have := Real.logb_nonneg one_lt_two (by linarith : 1 ≤ 1 + γ / 5)
        have hb0 := (Real.logb_le_logb_of_le one_lt_two (by linarith)
          (by linarith : 1 + γ ≤ (2 : ℝ) ^ (4 : ℕ))).trans_eq
            (by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one])
        linarith
  have hsco (i : Fin 2) : scoGainMeasure σSq i = expMeasure (1 / σSq i) := rfl
  have hIci_10000 : (1 / 3 : ℝ) < (scoGainMeasure σSq 0).real (Set.Ici (10000 : ℝ)) := by
    have hIoi : (scoGainMeasure σSq 0).real (Set.Ioi (10000 : ℝ)) = Real.exp (-1) := by
      rw [hsco 0, TauCeti.Probability.measureReal_Ioi_expMeasure (one_div_pos.mpr hσ0)]
      simp [show (0 : ℝ) ≤ 10000 by norm_num]; norm_num [σSq]
    linarith [one_third_lt_exp_neg_one, measureReal_mono (μ := scoGainMeasure σSq 0)
      (Set.Ioi_subset_Ici_self (a := (10000 : ℝ)))]
  have hIco_15 : (scoGainMeasure σSq 0).real (Set.Ico (0 : ℝ) 15) ≤ 15 / 10000 := by
    have hcdf : (scoGainMeasure σSq 0).real (Set.Iic 15) = 1 - Real.exp (-(15 / 10000)) := by
      rw [← cdf_eq_real, hsco 0, cdf_expMeasure_eq (one_div_pos.mpr hσ0)]
      simp [show (0 : ℝ) ≤ 15 by norm_num]; norm_num [σSq]
    linarith [measureReal_mono (μ := scoGainMeasure σSq 0) (Set.Ico_subset_Icc_self.trans
      Set.Icc_subset_Iic_self : Set.Ico (0 : ℝ) 15 ⊆ Set.Iic 15),
      one_sub_exp_neg_le (15 / 10000)]
  have hbima1_ub : (1 / 2) * (∫ γ : ℝ, Real.logb 2 (1 + γ) ∂scoGainMeasure σSq 1) < 3 / 4 := by
    have hlog1 : Integrable (fun γ : ℝ ↦ Real.logb 2 (1 + γ)) (scoGainMeasure σSq 1) := by
      simpa using integrable_logb_one_add_mul_of_integrable_id hsupp1
        (integrable_id_scoGainMeasure 1 hσ1) zero_le_one
    have hmono := integral_mono_ae hlog1 ((integrable_id_scoGainMeasure 1 hσ1).div_const _)
      ((ae_nonneg_of_Iio_zero hsupp1).mono fun γ hγ ↦ logb_one_add_le_div hγ)
    simp_rw [id_eq] at hmono
    rw [integral_div, hsco 1, TauCeti.Probability.integral_id_expMeasure
      (one_div_pos.mpr hσ1), show σSq 1 = 1 from rfl, one_div_one, inv_one] at hmono
    have hlog2_lb : (1 / 2 : ℝ) * (1 / Real.log 2) < 3 / 4 := by
      rw [show (1 / 2 : ℝ) * (1 / Real.log 2) = 1 / (2 * Real.log 2) by ring,
        div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.log_two_gt_d9]
    rw [hsco 1, show σSq 1 = 1 from rfl, one_div_one]; linarith
  rw [hbima_sum, Fin.sum_univ_two, hconv0_eq]; linarith

/-! ### Diversity Orders for Outage Probability and Bit Error Rate (Remark 3) -/

/-- General pinch lemma for communication diversity order: if $0 < C_1 \le C_2$ and
$C_1 \rho^{-d} \le P(\rho) \le C_2 \rho^{-d}$ eventually as $\rho \to \infty$, then
$-\frac{\log P(\rho)}{\log \rho} \to d$. -/
theorem tendsto_neg_log_div_log_of_pinch {P : ℝ → ℝ} {C₁ C₂ d : ℝ} (hC₁ : 0 < C₁)
    (hpinch : ∀ᶠ ρ : ℝ in atTop, C₁ * ρ ^ (-d) ≤ P ρ ∧ P ρ ≤ C₂ * ρ ^ (-d)) :
    Tendsto (fun ρ : ℝ ↦ -(Real.log (P ρ) / Real.log ρ)) atTop (𝓝 d) := by
  have hlim (C : ℝ) : Tendsto (fun ρ : ℝ ↦ d - Real.log C / Real.log ρ) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x := d)).sub
      ((tendsto_const_nhds (x := Real.log C)).div_atTop Real.tendsto_log_atTop)
  have hlog : ∀ᶠ ρ : ℝ in atTop, d - Real.log C₂ / Real.log ρ ≤ -(Real.log (P ρ) / Real.log ρ) ∧
      -(Real.log (P ρ) / Real.log ρ) ≤ d - Real.log C₁ / Real.log ρ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hpinch] with ρ hρ1 ⟨h1, h2⟩
    have hρ : 0 < ρ := by linarith
    have hlogρ := Real.log_pos hρ1; have hr := Real.rpow_pos_of_pos hρ (-d)
    have hP : 0 < P ρ := lt_of_lt_of_le (mul_pos hC₁ hr) h1
    have hC₂ : 0 < C₂ := pos_of_mul_pos_left (hP.trans_le h2) hr.le
    have hmul (C : ℝ) (hC : 0 < C) :
        Real.log (C * ρ ^ (-d)) / Real.log ρ = Real.log C / Real.log ρ - d := by
      rw [Real.log_mul hC.ne' hr.ne', Real.log_rpow hρ, neg_mul, ← sub_eq_add_neg, sub_div,
        mul_div_cancel_right₀ _ hlogρ.ne']
    have hle := (div_le_div_of_nonneg_right (Real.log_le_log hP h2) hlogρ.le).trans_eq
      (hmul C₂ hC₂)
    have hge := (hmul C₁ hC₁).symm.trans_le
      (div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hC₁ hr) h1) hlogρ.le)
    exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim C₂) (hlim C₁)
    (hlog.mono fun _ h ↦ h.1) (hlog.mono fun _ h ↦ h.2)

private lemma bimaOutageThreshold_coeff_pos {L : ℕ} {M : Fin L → ℕ}
    (hM : ∀ j : Fin L, 2 ≤ M j) {Rtarget : Fin L → ℝ} {i : Fin L} (hR : 0 < Rtarget i) :
    0 < (2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
      Real.logb 2 (M i : ℝ)) - 1 := by
  have hexp : 0 < Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i / Real.logb 2 (M i : ℝ) :=
    by simpa [bimaBitShare, div_div_eq_mul_div, mul_comm (Rtarget i)] using
      div_pos hR (bimaBitShare_pos hM i)
  linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hexp]

/-- Under ICO with $M_j \ge 2$, $\sigma^2 > 0$, and $R_{\mathrm{target},i} > 0$, the BIMA outage
probability diversity order of device `i` equals $(L - i.1 : \mathbb{N})$. -/
theorem bimaOutageProb_diversityOrder_ico {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    {σSq : ℝ} (hσ : 0 < σSq) {Rtarget : Fin L → ℝ} (i : Fin L) (hR : 0 < Rtarget i) :
    Tendsto (fun ρ : ℝ ↦
      -(Real.log (bimaOutageProb M ρ Rtarget (icoGainMeasure L σSq i) i) / Real.log ρ))
      atTop (𝓝 ((L - i.1 : ℕ) : ℝ)) := by
  let c : ℝ := (2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
    Real.logb 2 (M i : ℝ)) - 1
  have hc := bimaOutageThreshold_coeff_pos hM hR; let d : ℕ := L - i.1
  let C₁ : ℝ := (L.choose d : ℝ) * (c / (2 * σSq)) ^ d * (1 / 3 : ℝ) ^ (L - d)
  let C₂ : ℝ := (2 : ℝ) ^ L * (c / σSq) ^ d
  refine tendsto_neg_log_div_log_of_pinch (C₁ := C₁) (C₂ := C₂)
    (by have := Nat.choose_pos (Nat.sub_le L i.1); positivity) ?_
  filter_upwards [eventually_ge_atTop (max 1 (c / σSq))] with ρ hρ
  have hρc : c / σSq ≤ ρ := (le_max_right _ _).trans hρ
  have hρ_pos : 0 < ρ := by linarith [(le_max_left (1 : ℝ) (c / σSq)).trans hρ]
  have hx_le1 : c / ρ / σSq ≤ 1 := by
    rw [div_div, div_le_one (mul_pos hρ_pos hσ)]; linarith [(div_le_iff₀ hσ).mp hρc]
  let F : ℝ := 1 - Real.exp (-(c / ρ / σSq))
  have hF_nn : 0 ≤ F := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h1mF_nn : 0 ≤ 1 - F := by dsimp [F]; rw [sub_sub_cancel]; exact Real.exp_nonneg _
  have hF_le1 : F ≤ 1 := by dsimp [F]; linarith [Real.exp_pos (-(c / ρ / σSq))]
  have hF_lb : (c / (2 * σSq)) * ρ⁻¹ ≤ F := by
    simpa [F, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      one_sub_exp_neg_ge_half_of_le_one (by positivity) hx_le1
  have hF_ub : F ≤ (c / σSq) * ρ⁻¹ := by
    simpa [F, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      one_sub_exp_neg_le (c / ρ / σSq)
  have h1mF_lb : (1 / 3 : ℝ) ≤ 1 - F := by
    dsimp [F]; rw [sub_sub_cancel]
    linarith [one_third_lt_exp_neg_one, Real.exp_le_exp.mpr (by linarith : -1 ≤ -(c / ρ / σSq))]
  have hout_eq : bimaOutageProb M ρ Rtarget (icoGainMeasure L σSq i) i =
      ∑ j ∈ Finset.Icc d L, (L.choose j : ℝ) * F ^ j * (1 - F) ^ (L - j) := by
    have hr := one_div_pos.mpr hσ; have _ := isProbabilityMeasure_expMeasure hr
    have _ := icoGainMeasure_isProbability L hσ i; have _ := icoGainMeasure_nullSingleton L hσ i
    have hico : icoGainMeasure L σSq i =
        (Measure.pi fun _ : Fin L ↦ expMeasure (1 / σSq)).map
          (TauCeti.orderStatistic ⟨L - 1 - i.1, by omega⟩) := rfl
    have hthr : bimaOutageThreshold M ρ Rtarget i = c / ρ := by
      change (1 / ρ) * c = c / ρ; ring
    rw [bimaOutageProb_eq_cdf hM hρ_pos Rtarget _ (icoGainMeasure_Iio_zero L hσ i) i,
      hico, TauCeti.Probability.cdf_map_orderStatistic_pi,
      show (⟨L - 1 - i.1, by omega⟩ : Fin L).1 + 1 = d by simp [d]; omega, cdf_expMeasure_eq hr,
      hthr]
    simp only [show 0 ≤ c / ρ by positivity, ↓reduceIte]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [F, div_eq_mul_inv, mul_comm]
  rw [hout_eq, show ρ ^ (-(d : ℝ)) = (ρ⁻¹) ^ d by
    rw [Real.rpow_neg hρ_pos.le, Real.rpow_natCast, inv_pow]]
  refine ⟨le_trans ?_ (Finset.single_le_sum (f := fun j ↦ (L.choose j : ℝ) * F ^ j *
    (1 - F) ^ (L - j)) (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le L i.1⟩)),
    ?_⟩
  · calc C₁ * (ρ⁻¹) ^ d
        = (L.choose d : ℝ) * ((c / (2 * σSq)) * ρ⁻¹) ^ d * (1 / 3 : ℝ) ^ (L - d) := by
          dsimp [C₁]; rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  · have hch : ∑ j ∈ Finset.Icc d L, (L.choose j : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (Finset.sum_le_sum_of_subset (fun j hj ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) :
          ∑ j ∈ Finset.Icc d L, L.choose j ≤ ∑ j ∈ Finset.range (L + 1), L.choose j).trans_eq
        (Nat.sum_range_choose L)
    calc ∑ j ∈ Finset.Icc d L, (L.choose j : ℝ) * F ^ j * (1 - F) ^ (L - j)
        ≤ (∑ j ∈ Finset.Icc d L, (L.choose j : ℝ)) * F ^ d := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
          simpa using mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hF_nn hF_le1
            (Finset.mem_Icc.mp hj).1) (Nat.cast_nonneg _)) (pow_le_one₀ h1mF_nn (by linarith))
            (pow_nonneg h1mF_nn _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hF_nn _))
      _ ≤ (2 : ℝ) ^ L * ((c / σSq) * ρ⁻¹) ^ d := by gcongr
      _ = C₂ * (ρ⁻¹) ^ d := by dsimp [C₂]; rw [mul_pow]; ring

/-- Under SCO with $M_j \ge 2$, $\sigma_i^2 > 0$, and $R_{\mathrm{target},i} > 0$, the BIMA outage
probability diversity order of every device equals $1$. -/
theorem bimaOutageProb_diversityOrder_sco {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    {σSq : Fin L → ℝ} {Rtarget : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) (hR : 0 < Rtarget i) :
    Tendsto (fun ρ : ℝ ↦
      -(Real.log (bimaOutageProb M ρ Rtarget (scoGainMeasure σSq i) i) / Real.log ρ))
      atTop (𝓝 (1 : ℝ)) := by
  let c : ℝ := (2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
    Real.logb 2 (M i : ℝ)) - 1
  have hc := bimaOutageThreshold_coeff_pos hM hR
  refine tendsto_neg_log_div_log_of_pinch (C₁ := c / (2 * σSq i)) (C₂ := c / σSq i)
    (by positivity) ?_
  filter_upwards [eventually_ge_atTop (max 1 (c / σSq i))] with ρ hρ
  have hρc : c / σSq i ≤ ρ := (le_max_right _ _).trans hρ
  have hρ_pos : 0 < ρ := by linarith [(le_max_left (1 : ℝ) (c / σSq i)).trans hρ]
  have hthr : bimaOutageThreshold M ρ Rtarget i = (1 / ρ) * c := rfl
  rw [bimaOutageProb_sco_eq hM hρ_pos i hσ hR.le, hthr, Real.rpow_neg_one]
  have hx_le1 : ((1 / ρ) * c) / σSq i ≤ 1 := by
    rw [div_le_one hσ, one_div_mul_eq_div, div_le_iff₀ hρ_pos]; linarith [(div_le_iff₀ hσ).mp hρc]
  have h1 := one_sub_exp_neg_ge_half_of_le_one (by positivity) hx_le1
  have h2 := one_sub_exp_neg_le (((1 / ρ) * c) / σSq i)
  change c / (2 * σSq i) * ρ⁻¹ ≤ 1 - Real.exp (-((1 / ρ) * c / σSq i)) ∧
    1 - Real.exp (-((1 / ρ) * c / σSq i)) ≤ c / σSq i * ρ⁻¹
  constructor <;> linarith [show ((1 / ρ) * c) / σSq i / 2 = c / (2 * σSq i) * ρ⁻¹ by ring,
    show ((1 / ρ) * c) / σSq i = c / σSq i * ρ⁻¹ by ring]

private lemma qamBERPrefactor_pos {Mbw : ℕ} (hMbw : 2 ≤ Mbw) : 0 < qamBERPrefactor Mbw := by
  have hlog : 0 < Real.logb 2 (Mbw : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < Mbw))
  by_cases hp4 : IsPowerOfFour Mbw
  · rw [qamBERPrefactor_of_isPowerOfFour hp4]
    have h4le : (4 : ℝ) ≤ (Mbw : ℝ) := by
      rcases isPowerOfFour_iff.mp hp4 with ⟨_ | m, hm⟩
      · simp at hm; omega
      · exact_mod_cast (by rw [← hm]; exact Nat.le_self_pow m.succ_ne_zero 4 : 4 ≤ Mbw)
    have hsub : 0 < Real.sqrt (Mbw : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ Real.sqrt (Mbw : ℝ) by
        simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq] using Real.sqrt_le_sqrt h4le]
    positivity
  · rw [qamBERPrefactor_of_not_isPowerOfFour hp4]; positivity

private lemma integrable_bimaCondBER {Mbw : ℕ} (hMbw : 2 ≤ Mbw) (ρ : ℝ) (μγ : Measure ℝ)
    [IsProbabilityMeasure μγ] : Integrable (fun γ : ℝ ↦ bimaCondBER Mbw ρ γ) μγ := by
  have hΞ := qamBERPrefactor_pos hMbw
  have hber (γ : ℝ) : bimaCondBER Mbw ρ γ =
      qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1))) := rfl
  have hmeas : Measurable (fun γ : ℝ ↦ bimaCondBER Mbw ρ γ) := by
    simp_rw [hber]
    exact (continuous_gaussianQ.comp (by fun_prop)).measurable.const_mul _
  refine (integrable_const (qamBERPrefactor Mbw)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun γ ↦ ?_)
  rw [hber, Real.norm_of_nonneg (mul_nonneg hΞ.le (gaussianQ_nonneg _))]
  exact mul_le_of_le_one_right hΞ.le (gaussianQ_lt_one _).le

private lemma bimaCondBER_ge_of_mul_le_one {Mbw : ℕ} (hMbw : 2 ≤ Mbw) {ρ γ : ℝ}
    (hργ : ρ * γ ≤ 1) :
    qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 / ((Mbw : ℝ) - 1))) ≤ bimaCondBER Mbw ρ γ := by
  have hM1 : 0 < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  change qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 / ((Mbw : ℝ) - 1))) ≤
    qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1)))
  exact mul_le_mul_of_nonneg_left (antitone_gaussianQ (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (by nlinarith) hM1.le))) (qamBERPrefactor_pos hMbw).le

private lemma bimaCondBER_le_half_mul_exp {Mbw : ℕ} (hMbw : 2 ≤ Mbw) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : 0 ≤ γ) :
    bimaCondBER Mbw ρ γ ≤
      (qamBERPrefactor Mbw / 2) * Real.exp (-(3 / (2 * ((Mbw : ℝ) - 1)) * ρ * γ)) := by
  have hM1 : 0 < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  change qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1))) ≤ _
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two
    (Real.sqrt_nonneg (3 * ρ * γ / ((Mbw : ℝ) - 1)))
  rw [Real.sq_sqrt (by positivity), show -(3 * ρ * γ / ((Mbw : ℝ) - 1)) / 2 =
    -(3 / (2 * ((Mbw : ℝ) - 1)) * ρ * γ) by field_simp [hM1.ne']] at hq
  exact (mul_le_mul_of_nonneg_left hq (qamBERPrefactor_pos hMbw).le).trans_eq (by ring)

/-- Under ICO with aggregate modulation order $M_{bw} \ge 2$ and $\sigma^2 > 0$, the BIMA average
BER diversity order of device `i` equals $(L - i.1 : \mathbb{N})$. -/
theorem bimaAvgBER_diversityOrder_ico {L Mbw : ℕ} (hMbw : 2 ≤ Mbw) {σSq : ℝ} (hσ : 0 < σSq)
    (i : Fin L) :
    Tendsto (fun ρ : ℝ ↦ -(Real.log (bimaAvgBER Mbw ρ (icoGainMeasure L σSq i)) / Real.log ρ))
      atTop (𝓝 ((L - i.1 : ℕ) : ℝ)) := by
  let Ξ := qamBERPrefactor Mbw; have hΞ := qamBERPrefactor_pos hMbw
  have hMbw1 : 0 < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  let a : ℝ := 3 / (2 * ((Mbw : ℝ) - 1)); have ha : 0 < a := by positivity
  let m : ℕ := L - 1 - i.1; let d : ℕ := L - i.1; have hd_eq : d = m + 1 := by dsimp [d, m]; omega
  let K : ℝ := (L : ℝ) * (Nat.choose (L - 1) m : ℝ) * (1 / σSq)
  have hK_pos : 0 < K := by
    have := i.pos; have := Nat.choose_pos (Nat.sub_le (L - 1) i.1); positivity
  let C₁ : ℝ := K * (Ξ * gaussianQ (Real.sqrt (2 * a))) * Real.exp (-(L : ℝ)) *
    (1 / (4 * σSq)) ^ m * (1 / 2)
  let C₂ : ℝ := K * (Ξ / 2) * (1 / σSq) ^ m * (Nat.factorial m : ℝ) / a ^ (m + 1)
  refine tendsto_neg_log_div_log_of_pinch (C₁ := C₁) (C₂ := C₂)
    (by have := gaussianQ_pos (Real.sqrt (2 * a)); positivity) ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 / σSq))] with ρ hρ
  have hρσ : 1 / σSq ≤ ρ := (le_max_right _ _).trans hρ
  have hρ_pos : 0 < ρ := by linarith [(le_max_left (1 : ℝ) (1 / σSq)).trans hρ]
  have hber_eq : bimaAvgBER Mbw ρ (icoGainMeasure L σSq i) =
      ∫ γ in Set.Ioi (0 : ℝ), icoGainPDF L σSq i γ * bimaCondBER Mbw ρ γ := by
    change ∫ γ : ℝ, bimaCondBER Mbw ρ γ ∂icoGainMeasure L σSq i = _
    rw [integral_icoGainMeasure_eq hσ i, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with γ hγ0
    rcases lt_or_gt_of_ne hγ0 with hlt | hgt
    · simp [not_lt.mpr hlt.le, icoGainPDF_of_neg L σSq i hlt]
    · simp [Set.mem_Ioi.mpr hgt]
  have hpdf_int : IntegrableOn (fun γ ↦ icoGainPDF L σSq i γ * bimaCondBER Mbw ρ γ) (Set.Ioi 0) :=
    have _ := icoGainMeasure_isProbability L hσ i
    (integrable_icoGainPDF_mul hσ i (integrable_bimaCondBER hMbw ρ _)).integrableOn
  rw [hber_eq, show ρ ^ (-(d : ℝ)) = (ρ⁻¹) ^ (m + 1) by
    rw [hd_eq, Real.rpow_neg hρ_pos.le, Real.rpow_natCast, inv_pow]]
  constructor
  · let S : Set ℝ := Set.Ioc (1 / (2 * ρ)) (1 / ρ)
    have hS_sub : S ⊆ Set.Ioi 0 := fun _ hγ ↦ lt_trans (by positivity) hγ.1
    have hS_int := setIntegral_mono_set hpdf_int (ae_restrict_of_forall_mem measurableSet_Ioi
      fun γ _ ↦ mul_nonneg (icoGainPDF_nonneg L hσ i γ)
        (show 0 ≤ qamBERPrefactor Mbw * gaussianQ _ from
          mul_nonneg hΞ.le (gaussianQ_nonneg _))) hS_sub.eventuallySubset
    have hlb_on : ∀ γ ∈ S, K * (Ξ * gaussianQ (Real.sqrt (2 * a))) * Real.exp (-(L : ℝ)) *
          ((1 / (4 * σSq)) * ρ⁻¹) ^ m ≤ icoGainPDF L σSq i γ * bimaCondBER Mbw ρ γ := by
      intro γ hγ; have hγ_nn : 0 ≤ γ := (lt_trans (by positivity) hγ.1).le
      have hber_lb : Ξ * gaussianQ (Real.sqrt (2 * a)) ≤ bimaCondBER Mbw ρ γ := by
        simpa [show (3 : ℝ) / ((Mbw : ℝ) - 1) = 2 * a by dsimp [a]; field_simp [hMbw1.ne']] using
          bimaCondBER_ge_of_mul_le_one hMbw
            ((mul_le_mul_of_nonneg_left hγ.2 hρ_pos.le).trans_eq (mul_one_div_cancel hρ_pos.ne'))
      have hγσ_le1 : γ / σSq ≤ 1 := by
        rw [div_le_one hσ]
        exact (hγ.2.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hρσ)).trans_eq
          (one_div_one_div σSq)
      have h1me_lb : (1 / (4 * σSq)) * ρ⁻¹ ≤ 1 - Real.exp (-(γ / σSq)) :=
        (show (1 / (4 * σSq)) * ρ⁻¹ ≤ γ / σSq / 2 by
          rw [← show (1 / (2 * ρ)) / σSq / 2 = (1 / (4 * σSq)) * ρ⁻¹ by ring]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hγ.1.le hσ.le)
            (by norm_num)).trans (one_sub_exp_neg_ge_half_of_le_one (by positivity) hγσ_le1)
      have hexp_lb : Real.exp (-(L : ℝ)) ≤ Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        have hi1 : ((i.1 + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ L)
        simpa [mul_div_assoc] using mul_le_mul hi1 hγσ_le1 (by positivity) (Nat.cast_nonneg L)
      have hpdf_lb : K * Real.exp (-(L : ℝ)) * ((1 / (4 * σSq)) * ρ⁻¹) ^ m ≤
          icoGainPDF L σSq i γ := by
        rw [icoGainPDF_of_nonneg L σSq i hγ_nn]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_lb hK_pos.le)
          (pow_le_pow_left₀ (by positivity) h1me_lb m) (pow_nonneg (by positivity) m)
          (by positivity)
      calc _ = (K * Real.exp (-(L : ℝ)) * ((1 / (4 * σSq)) * ρ⁻¹) ^ m) *
              (Ξ * gaussianQ (Real.sqrt (2 * a))) := by ring
        _ ≤ _ := mul_le_mul hpdf_lb hber_lb (mul_nonneg hΞ.le (gaussianQ_nonneg _))
            (icoGainPDF_nonneg L hσ i γ)
    have hS_const := setIntegral_mono_on (integrableOn_const (by dsimp [S]; exact
      measure_Ioc_lt_top.ne)) (hpdf_int.mono_set hS_sub) measurableSet_Ioc hlb_on
    rw [setIntegral_const, smul_eq_mul, mul_comm, show volume.real S = (1 / 2) * ρ⁻¹ by
      have hle : 1 / (2 * ρ) ≤ 1 / ρ := div_le_div_of_nonneg_left zero_le_one hρ_pos (by linarith)
      dsimp [S]; rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hle)]; ring] at hS_const
    have hC₁_eq : C₁ * (ρ⁻¹) ^ (m + 1) = (K * (Ξ * gaussianQ (Real.sqrt (2 * a))) *
        Real.exp (-(L : ℝ)) * ((1 / (4 * σSq)) * ρ⁻¹) ^ m) * ((1 / 2) * ρ⁻¹) := by
      dsimp [C₁]; rw [mul_pow, pow_succ]; ring
    linarith
  · have haρ : 0 < a * ρ := mul_pos ha hρ_pos
    have hint_pow : IntegrableOn (fun γ ↦ (a * ρ * Real.exp (-(a * ρ * γ))) * γ ^ m)
        (Set.Ioi 0) :=
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi haρ
        (fun γ : ℝ ↦ γ ^ m)).mp (TauCeti.Probability.integrable_pow_expMeasure haρ m)
    have hub_on : ∀ γ ∈ Set.Ioi (0 : ℝ), icoGainPDF L σSq i γ * bimaCondBER Mbw ρ γ ≤
        (K * (Ξ / 2) * (1 / σSq) ^ m / (a * ρ)) *
          ((a * ρ * Real.exp (-(a * ρ * γ))) * γ ^ m) := fun γ hγ ↦ by
      have hγ_pos : 0 < γ := Set.mem_Ioi.mp hγ
      have hber_ub : bimaCondBER Mbw ρ γ ≤ (Ξ / 2) * Real.exp (-(a * ρ * γ)) := by
        simpa [a, mul_assoc] using bimaCondBER_le_half_mul_exp hMbw hρ_pos.le hγ_pos.le
      have h1me_nn : 0 ≤ 1 - Real.exp (-(γ / σSq)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      have h1me_ub := pow_le_pow_left₀ h1me_nn (one_sub_exp_neg_le (γ / σSq)) m
      have hexp_le1 : Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hber_nn : 0 ≤ bimaCondBER Mbw ρ γ :=
        show 0 ≤ qamBERPrefactor Mbw * gaussianQ _ from mul_nonneg hΞ.le (gaussianQ_nonneg _)
      rw [icoGainPDF_of_nonneg L σSq i hγ_pos.le]
      calc _ ≤ (K * 1 * (γ / σSq) ^ m) * ((Ξ / 2) * Real.exp (-(a * ρ * γ))) := by gcongr
        _ = _ := by rw [div_eq_mul_inv, mul_pow]; field_simp [haρ.ne']
    have hint_le := setIntegral_mono_on hpdf_int (hint_pow.const_mul _) measurableSet_Ioi hub_on
    rw [integral_const_mul] at hint_le
    have heval : ∫ γ in Set.Ioi (0 : ℝ), (a * ρ * Real.exp (-(a * ρ * γ))) * γ ^ m =
        (Nat.factorial m : ℝ) / (a * ρ) ^ m := by
      have h1 := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi haρ (fun γ : ℝ ↦ γ ^ m)
      rw [TauCeti.Probability.integral_pow_expMeasure haρ m] at h1
      simpa [smul_eq_mul] using h1.symm
    have hC₂_eq : (K * (Ξ / 2) * (1 / σSq) ^ m / (a * ρ)) *
        ((Nat.factorial m : ℝ) / (a * ρ) ^ m) = C₂ * (ρ⁻¹) ^ (m + 1) := by
      dsimp [C₂]; rw [mul_pow, inv_pow, pow_succ' a m, pow_succ' ρ m]
      field_simp [ha.ne', hρ_pos.ne']
    rw [heval] at hint_le; linarith

/-- Under SCO with aggregate modulation order $M_{bw} \ge 2$ and $\sigma_i^2 > 0$, the BIMA
average BER diversity order of every device equals $1$. -/
theorem bimaAvgBER_diversityOrder_sco {L Mbw : ℕ} (hMbw : 2 ≤ Mbw) {σSq : Fin L → ℝ} (i : Fin L)
    (hσ : 0 < σSq i) :
    Tendsto (fun ρ : ℝ ↦ -(Real.log (bimaAvgBER Mbw ρ (scoGainMeasure σSq i)) / Real.log ρ))
      atTop (𝓝 (1 : ℝ)) := by
  rw [scoGainMeasure_eq_icoGainMeasure_one σSq i hσ]
  simpa using bimaAvgBER_diversityOrder_ico (L := 1) hMbw hσ ⟨0, Nat.zero_lt_one⟩

/-- On any ceiling-violating branch $\alpha_i \le (2^{R_{\mathrm{target},i}} - 1) I_i$,
conventional NOMA suffers unit outage probability `convOutageProb = 1` for all $\rho > 0$. -/
theorem convOutageProb_eq_one_of_ceiling {L : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {α δ : Fin L → ℝ}
    (hα : ∀ j : Fin L, 0 ≤ α j) (hδ : ∀ j : Fin L, 0 ≤ δ j) {Rtarget : Fin L → ℝ}
    (μγ : Measure ℝ) [IsProbabilityMeasure μγ] [NullSingletonClass μγ]
    (hsupp : μγ (Set.Iio 0) = 0) (i : Fin L) (hR : 0 < Rtarget i)
    (hceil : α i ≤ ((2 : ℝ) ^ Rtarget i - 1) *
      ((∑ j ∈ Finset.Ioi i, α j * δ j) + ∑ p ∈ Finset.Iio i, α p)) :
    convOutageProb ρ α δ Rtarget μγ i = 1 := by
  have h := convOutageProb_eq hρ hα hδ μγ hsupp i hR
  dsimp only at h; rw [h, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hceil)]

/-- Whenever $\alpha_i \le (2^{R_{\mathrm{target},i}} - 1) I_i$, the conventional NOMA outage
diversity order collapses to $0$. -/
theorem convOutageProb_diversityOrder_zero {L : ℕ} {α δ : Fin L → ℝ}
    (hα : ∀ j : Fin L, 0 ≤ α j) (hδ : ∀ j : Fin L, 0 ≤ δ j) {Rtarget : Fin L → ℝ}
    (μγ : Measure ℝ) [IsProbabilityMeasure μγ] [NullSingletonClass μγ]
    (hsupp : μγ (Set.Iio 0) = 0) (i : Fin L) (hR : 0 < Rtarget i)
    (hceil : α i ≤ ((2 : ℝ) ^ Rtarget i - 1) *
      ((∑ j ∈ Finset.Ioi i, α j * δ j) + ∑ p ∈ Finset.Iio i, α p)) :
    Tendsto (fun ρ : ℝ ↦ -(Real.log (convOutageProb ρ α δ Rtarget μγ i) / Real.log ρ))
      atTop (𝓝 (0 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [convOutageProb_eq_one_of_ceiling hρ hα hδ μγ hsupp i hR hceil]; simp

/-! ### Finite-SNR Fairness Counterexamples (Remark 4) -/

private lemma jainFairness_two_eq_one_of_eq {x : Fin 2 → ℝ} (hpos : 0 < x 0) (heq : x 0 = x 1) :
    jainFairness x = 1 := by
  change (∑ i : Fin 2, x i) ^ 2 / ((2 : ℝ) * ∑ i : Fin 2, x i ^ 2) = 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ← heq]; field_simp [hpos.ne']; ring

private lemma jainFairness_two_lt_one_of_ne {x : Fin 2 → ℝ} (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1)
    (hne : x 0 ≠ x 1) : jainFairness x < 1 := by
  have hsq : 0 < (x 0 - x 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  change (∑ i : Fin 2, x i) ^ 2 / ((2 : ℝ) * ∑ i : Fin 2, x i ^ 2) < 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two, div_lt_one (by nlinarith)]; nlinarith

private lemma propFairness_two_eq_one_of_eq {x : Fin 2 → ℝ} (heq : x 0 = x 1) :
    propFairness x = 1 := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = x 0 := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> [exact le_rfl; exact heq.ge])
    (Finset.le_sup' x (Finset.mem_univ 0))
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x 0 := le_antisymm
    (Finset.inf'_le x (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> [exact le_rfl; exact heq.le])
  change 1 - (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x) /
    (Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x) = 1
  rw [hsup, hinf, sub_self, zero_div, sub_zero]

private lemma propFairness_two_lt_one_of_gt {x : Fin 2 → ℝ} (h1 : 0 ≤ x 1) (hlt : x 1 < x 0) :
    propFairness x < 1 := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = x 0 := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> [exact le_rfl; exact hlt.le])
    (Finset.le_sup' x (Finset.mem_univ 0))
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x 1 := le_antisymm
    (Finset.inf'_le x (Finset.mem_univ 1))
    (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> [exact hlt.le; exact le_rfl])
  change 1 - (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x) /
    (Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x) < 1
  rw [hsup, hinf]
  linarith [div_pos (by linarith : 0 < x 0 - x 1) (by linarith : 0 < x 0 + x 1)]

private lemma integral_icoGainMeasure_two_max {f : ℝ → ℝ} (h1 : Integrable f (expMeasure 1))
    (h2 : Integrable f (expMeasure 2)) :
    ∫ γ : ℝ, f γ ∂icoGainMeasure 2 1 0 =
      2 * ∫ γ : ℝ, f γ ∂expMeasure 1 - ∫ γ : ℝ, f γ ∂expMeasure 2 := by
  have hpdf (γ : ℝ) : icoGainPDF 2 1 0 γ * f γ =
      2 * (exponentialPDFReal 1 γ * f γ) - exponentialPDFReal 2 γ * f γ := by
    by_cases hγ : 0 ≤ γ
    · rw [icoGainPDF_of_nonneg 2 1 0 hγ, exponentialPDFReal_eq_ite zero_lt_one,
        exponentialPDFReal_eq_ite (by norm_num)]
      simp [hγ, show Real.exp (-(2 * γ)) = Real.exp (-γ) * Real.exp (-γ) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    · simp [icoGainPDF_of_neg 2 1 0 (not_le.mp hγ), exponentialPDFReal_eq_ite zero_lt_one,
        exponentialPDFReal_eq_ite (by norm_num : (0 : ℝ) < 2), hγ]
  have hint1 := (TauCeti.Probability.integrable_expMeasure_iff zero_lt_one).mp h1
  have hint2 := (TauCeti.Probability.integrable_expMeasure_iff (by norm_num : (0 : ℝ) < 2)).mp h2
  simp_rw [smul_eq_mul] at hint1 hint2
  rw [integral_icoGainMeasure_eq zero_lt_one 0]; simp_rw [hpdf]
  rw [integral_sub (hint1.const_mul 2) hint2, integral_const_mul,
    ← show ∫ γ, f γ ∂expMeasure 1 = ∫ γ, exponentialPDFReal 1 γ * f γ by
      simpa [smul_eq_mul] using TauCeti.Probability.integral_expMeasure_eq zero_lt_one f,
    ← show ∫ γ, f γ ∂expMeasure 2 = ∫ γ, exponentialPDFReal 2 γ * f γ by
      simpa [smul_eq_mul] using
        TauCeti.Probability.integral_expMeasure_eq (by norm_num : (0 : ℝ) < 2) f]

/-- Erratum refuting Section V-C Remark 4 for ICO ergodic capacity: for $L = 2$, $M = (4, 4)$,
$\alpha = (1/5, 4/5)$, $\delta = 0$, and $\sigma^2 = 1$, there exists $\rho > 0$ at which
conventional NOMA achieves equal per-user capacities ($\mathsf{JFI} = \mathsf{PFI} = 1$), strictly
exceeding both Jain's and the proportional fairness index of BIMA. -/
theorem errata_remark4_ico_ec_fairness_counterexample :
    let M : Fin 2 → ℕ := ![4, 4]
    let α : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let δ : Fin 2 → ℝ := 0
    ValidPowerAllocation M α ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        jainFairness (fun i ↦ bimaErgodicCapacity M ρ (icoGainMeasure 2 1 i) i) <
          jainFairness (fun i ↦ convErgodicCapacity ρ α δ (icoGainMeasure 2 1 i) i) ∧
        propFairness (fun i ↦ bimaErgodicCapacity M ρ (icoGainMeasure 2 1 i) i) <
          propFairness (fun i ↦ convErgodicCapacity ρ α δ (icoGainMeasure 2 1 i) i) := by
  intro M α δ
  refine ⟨validPowerAllocation_two_qpsk_one_fifth, ?_⟩
  have hμ_prob := fun i : Fin 2 ↦ icoGainMeasure_isProbability 2 zero_lt_one i
  have hsupp := fun i : Fin 2 ↦ icoGainMeasure_Iio_zero 2 zero_lt_one i
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
  have hα_nn : ∀ j : Fin 2, 0 ≤ α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have hδ_nn : ∀ j : Fin 2, 0 ≤ δ j := fun _ ↦ le_rfl
  have hμ1 : icoGainMeasure 2 1 1 = expMeasure 2 := by
    rw [icoGainMeasure_eq_withDensity 2 zero_lt_one 1,
      TauCeti.Probability.expMeasure_eq_withDensity 2]
    congr 1; ext γ; rw [exponentialPDF_eq 2 γ]
    by_cases hγ : 0 ≤ γ
    · rw [icoGainPDF_of_nonneg 2 1 1 hγ]; simp [hγ]
    · rw [icoGainPDF_of_neg 2 1 1 (not_le.mp hγ)]; simp [hγ]
  have hid0_eq : ∫ γ : ℝ, γ ∂icoGainMeasure 2 1 0 = 3 / 2 := by
    rw [integral_icoGainMeasure_two_max (f := fun γ : ℝ ↦ γ)
        (integrable_id_expMeasure zero_lt_one) (integrable_id_expMeasure (by norm_num)),
      TauCeti.Probability.integral_id_expMeasure zero_lt_one,
      TauCeti.Probability.integral_id_expMeasure (by norm_num)]; norm_num
  have hconv0_small : convErgodicCapacity (1 / 10) α δ (icoGainMeasure 2 1 0) 0 ≤
      (3 / 100) / Real.log 2 := by
    have h0eq : convErgodicCapacity (1 / 10) α δ (icoGainMeasure 2 1 0) 0 =
        ∫ γ : ℝ, Real.logb 2 (1 + γ / 50) ∂icoGainMeasure 2 1 0 := by
      rw [show (0 : Fin 2) = ⟨0, zero_lt_two⟩ from rfl,
        convErgodicCapacity_first_perfectSIC_eq zero_lt_two (by simp [δ])]
      simp_rw [show α ⟨0, zero_lt_two⟩ = 1 / 5 from rfl]; congr 1; ext γ; ring_nf
    have hint_id := integrable_id_icoGainMeasure 2 zero_lt_one 0
    have hint_l : Integrable (fun γ ↦ Real.logb 2 (1 + γ / 50)) (icoGainMeasure 2 1 0) := by
      simpa [div_eq_mul_inv, mul_comm] using integrable_logb_one_add_mul_of_integrable_id
        (hsupp 0) hint_id (by norm_num : (0 : ℝ) ≤ 1 / 50)
    have hle := integral_mono_ae hint_l (hint_id.const_mul (1 / (50 * Real.log 2)))
      ((ae_nonneg_of_Iio_zero (hsupp 0)).mono fun γ hγ ↦
        (logb_one_add_le_div (by positivity)).trans_eq (by simp [id_eq]; ring))
    rw [integral_const_mul, show ∫ γ : ℝ, id γ ∂icoGainMeasure 2 1 0 = 3 / 2 from hid0_eq] at hle
    rw [h0eq]; exact hle.trans_eq (by ring)
  have hsinr1 {r γ : ℝ} (hr : 0 ≤ r) (hγ : 0 ≤ γ) :
      convSINR r α γ δ 1 = 4 * r * γ / (r * γ + 5) := by
    change r * α 1 * γ / (r * γ * ∑ j ∈ Finset.Ioi (1 : Fin 2), α j * δ j +
      r * γ * ∑ p ∈ Finset.Iio (1 : Fin 2), α p + 1) = _
    rw [show Finset.Ioi (1 : Fin 2) = ∅ by decide,
      show Finset.Iio (1 : Fin 2) = {0} by decide, Finset.sum_empty, Finset.sum_singleton,
      show α 0 = 1 / 5 from rfl, show α 1 = 4 / 5 from rfl]
    field_simp [show r * γ * (1 / 5) + 1 ≠ 0 by nlinarith]; ring
  have hconv_int (r : ℝ) (hr : 0 ≤ r) :
      Integrable (fun γ ↦ convAchievableRate r α γ δ 1) (expMeasure 2) := by
    refine (integrable_const (Real.logb 2 5)).mono'
      (measurable_convAchievableRate _ _ _ _).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_of_Iio_zero (expMeasure_Iio_zero 2)] with γ hγ
    have hs : 0 ≤ convSINR r α γ δ 1 ∧ convSINR r α γ δ 1 ≤ 4 := by
      rw [hsinr1 hr hγ]
      exact ⟨div_nonneg (by positivity) (by nlinarith),
        (div_le_iff₀ (by nlinarith)).mpr (by linarith)⟩
    change ‖Real.logb 2 (1 + convSINR r α γ δ 1)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two (by linarith))]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hconv1_small : (9 / 250) / Real.log 2 ≤
      convErgodicCapacity (1 / 10) α δ (icoGainMeasure 2 1 1) 1 := by
    have hint1 : Integrable (fun γ : ℝ ↦ γ) (expMeasure 2) := integrable_id_expMeasure (by norm_num)
    have hint2 := TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 2) 2
    let lb : ℝ → ℝ := fun γ ↦ ((4 / 50 : ℝ) * γ - (4 / 500 : ℝ) * γ ^ 2) / Real.log 2
    have hlb_int : Integrable lb (expMeasure 2) :=
      ((hint1.const_mul (4 / 50 : ℝ)).sub (hint2.const_mul (4 / 500 : ℝ))).div_const _
    have hmono := integral_mono_ae hlb_int (hconv_int (1 / 10) (by norm_num))
      ((ae_nonneg_of_Iio_zero (expMeasure_Iio_zero 2)).mono fun γ hγ ↦ by
        have hs : convSINR (1 / 10) α γ δ 1 = 4 * γ / (50 + γ) := by
          rw [hsinr1 (by norm_num) hγ]; field_simp [show (50 : ℝ) + γ ≠ 0 by linarith]; ring
        dsimp only [lb]
        change (4 / 50 * γ - 4 / 500 * γ ^ 2) / Real.log 2 ≤
          Real.logb 2 (1 + convSINR (1 / 10) α γ δ 1)
        rw [hs, Real.logb]
        refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
        have h1g : 1 + 4 * γ / (50 + γ) = (50 + 5 * γ) / (50 + γ) := by
          field_simp [show (50 : ℝ) + γ ≠ 0 by linarith]; ring
        have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 4 * γ / (50 + γ) by positivity)
        rw [h1g, inv_div, ← h1g] at hlog
        exact (show (4 / 50 : ℝ) * γ - (4 / 500 : ℝ) * γ ^ 2 ≤ 1 - (50 + γ) / (50 + 5 * γ) by
          rw [show (1 : ℝ) - (50 + γ) / (50 + 5 * γ) = 4 * γ / (50 + 5 * γ) by
            field_simp [show (50 : ℝ) + 5 * γ ≠ 0 by linarith]; ring, le_div_iff₀ (by linarith)]
          nlinarith [pow_nonneg hγ 3]).trans hlog)
    have hlb_eval : ∫ γ, lb γ ∂expMeasure 2 = ((4 / 50 : ℝ) * (1 / 2) - (4 / 500 : ℝ) * (2 / 4)) /
        Real.log 2 := by
      dsimp only [lb]; rw [integral_div, integral_sub (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul, TauCeti.Probability.integral_id_expMeasure
        (by norm_num), TauCeti.Probability.integral_sq_expMeasure (by norm_num)]; norm_num
    rw [hlb_eval] at hmono
    change _ ≤ ∫ γ : ℝ, convAchievableRate (1 / 10) α γ δ 1 ∂icoGainMeasure 2 1 1
    rw [hμ1]; linarith
  obtain ⟨ρ₁, hρ₁_gt⟩ := eventually_atTop.mp ((tendsto_convErgodicCapacity_first_perfectSIC_ico
    (L := 2) zero_lt_two (α := α) (δ := δ) (by norm_num [α]) (by simp [δ])
    zero_lt_one).eventually (eventually_gt_atTop (Real.logb 2 5)))
  let R := max 1 ρ₁
  have hR_gt : Real.logb 2 5 < convErgodicCapacity R α δ (icoGainMeasure 2 1 0) 0 :=
    hρ₁_gt R (le_max_right 1 ρ₁)
  have h1_le : convErgodicCapacity R α δ (icoGainMeasure 2 1 1) 1 ≤ Real.logb 2 5 := by
    have h := convErgodicCapacity_le_of_non_first (L := 2) (by positivity : (0 : ℝ) ≤ R) hα_nn
      hδ_nn (icoGainMeasure 2 1 1) (hsupp 1) (i := 1) le_rfl (by norm_num [α])
    dsimp only at h
    rwa [show Finset.Ioi (1 : Fin 2) = ∅ by decide, show Finset.Iio (1 : Fin 2) = {0} by decide,
      Finset.sum_empty, Finset.sum_singleton, zero_add, show α 0 = 1 / 5 from rfl,
      show α 1 = 4 / 5 from rfl, show (1 : ℝ) + (4 / 5) / (1 / 5) = 5 by norm_num] at h
  have hcont (i : Fin 2) : ContinuousOn
      (fun ρ ↦ convErgodicCapacity ρ α δ (icoGainMeasure 2 1 i) i) (Set.Icc (1 / 10) R) := by
    change ContinuousOn (fun ρ ↦ ∫ γ : ℝ, convAchievableRate ρ α γ δ i ∂icoGainMeasure 2 1 i)
      (Set.Icc (1 / 10) R)
    refine continuousOn_of_dominated
      (fun ρ _ ↦ (measurable_convAchievableRate ρ α δ i).aestronglyMeasurable) (fun ρ hρ ↦ ?_)
      ((integrable_id_icoGainMeasure 2 zero_lt_one i).const_mul (R / Real.log 2)) ?_
    · filter_upwards [ae_nonneg_of_Iio_zero (hsupp i)] with γ hγ
      have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
      have hnn := convSINR_nonneg hρ0 hα_nn hδ_nn hγ i
      have hden : 1 ≤ ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
          ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1 := by
        have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ioi i) ↦ mul_nonneg (hα_nn j) (hδ_nn j)
        have h2 := Finset.sum_nonneg fun p (_ : p ∈ Finset.Iio i) ↦ hα_nn p
        linarith [mul_nonneg (mul_nonneg hρ0 hγ) h1, mul_nonneg (mul_nonneg hρ0 hγ) h2]
      have hle : convSINR ρ α γ δ i ≤ R * γ := by
        change ρ * α i * γ / (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
          ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1) ≤ R * γ
        refine (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hρ0 (hα_nn i)) hγ)
          zero_lt_one hden).trans ?_
        rw [div_one]; have hα1 : α i ≤ 1 := by fin_cases i <;> norm_num [α]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul hρ.2 hα1 (hα_nn i)
          (by linarith [le_max_left (1 : ℝ) ρ₁])) hγ).trans_eq (by ring)
      change ‖Real.logb 2 (1 + convSINR ρ α γ δ i)‖ ≤ _
      rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two (by linarith))]
      exact ((Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)).trans
        (logb_one_add_le_div (mul_nonneg (by linarith [hρ.1, hρ.2]) hγ))).trans_eq
          (by simp [id_eq]; ring)
    · filter_upwards [ae_nonneg_of_Iio_zero (hsupp i)] with γ hγ
      have hcr : ∀ ρ : ℝ, convAchievableRate ρ α γ δ i =
          Real.log (1 + ρ * α i * γ / (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
            ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1)) / Real.log 2 := fun _ ↦ rfl
      simp_rw [hcr]
      have hden : ∀ ρ ∈ Set.Icc (1 / 10 : ℝ) R, 0 < ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
          ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1 := fun ρ hρ ↦ by
        have ha := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ioi i) ↦ mul_nonneg (hα_nn j) (hδ_nn j)
        have hb := Finset.sum_nonneg fun p (_ : p ∈ Finset.Iio i) ↦ hα_nn p
        have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
        linarith [mul_nonneg (mul_nonneg hρ0 hγ) ha, mul_nonneg (mul_nonneg hρ0 hγ) hb]
      exact ((continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun ρ hρ ↦ (hden ρ hρ).ne')).log fun ρ hρ ↦ ne_of_gt (add_pos_of_pos_of_nonneg
          zero_lt_one (div_nonneg (mul_nonneg (mul_nonneg (by linarith [hρ.1]) (hα_nn i)) hγ)
            (hden ρ hρ).le))).div_const _
  have h10_lt : convErgodicCapacity (1 / 10) α δ (icoGainMeasure 2 1 0) 0 <
      convErgodicCapacity (1 / 10) α δ (icoGainMeasure 2 1 1) 1 := by
    linarith [div_lt_div_of_pos_right (by norm_num : (3 / 100 : ℝ) < 9 / 250)
      (Real.log_pos one_lt_two)]
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc (by linarith [le_max_left (1 : ℝ) ρ₁])
    ((hcont 0).sub (hcont 1)) (⟨by dsimp; linarith, by dsimp; linarith⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  dsimp only [Pi.sub_apply] at hρ_eq; have hρ_pos : 0 < ρ := by linarith [hρ_mem.1]
  have hconv_eq := sub_eq_zero.mp hρ_eq
  have hconv_pos : 0 < convErgodicCapacity ρ α δ (icoGainMeasure 2 1 0) 0 := by
    have hmono : convErgodicCapacity (1 / 10) α δ (icoGainMeasure 2 1 1) 1 ≤
        convErgodicCapacity ρ α δ (icoGainMeasure 2 1 1) 1 := by
      change ∫ γ : ℝ, convAchievableRate (1 / 10) α γ δ 1 ∂icoGainMeasure 2 1 1 ≤
        ∫ γ : ℝ, convAchievableRate ρ α γ δ 1 ∂icoGainMeasure 2 1 1
      rw [hμ1]
      refine integral_mono_ae (hconv_int (1 / 10) (by norm_num)) (hconv_int ρ hρ_pos.le)
        ((ae_nonneg_of_Iio_zero (expMeasure_Iio_zero 2)).mono fun γ hγ ↦ ?_)
      change Real.logb 2 (1 + convSINR (1 / 10) α γ δ 1) ≤ Real.logb 2 (1 + convSINR ρ α γ δ 1)
      rw [hsinr1 (by norm_num : (0 : ℝ) ≤ 1 / 10) hγ, hsinr1 hρ_pos.le hγ]
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) (add_le_add le_rfl ?_)
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith [hρ_mem.1]
    linarith [div_pos (by norm_num : (0 : ℝ) < 9 / 250) (Real.log_pos one_lt_two)]
  have hbima_gt : bimaErgodicCapacity M ρ (icoGainMeasure 2 1 1) 1 <
      bimaErgodicCapacity M ρ (icoGainMeasure 2 1 0) 0 := by
    let g : ℝ → ℝ := fun γ ↦ Real.logb 2 (1 + ρ * γ)
    have hint_g (r : ℝ) (hr : 0 < r) : Integrable g (expMeasure r) :=
      have _ := isProbabilityMeasure_expMeasure hr
      integrable_logb_one_add_mul_of_integrable_id (expMeasure_Iio_zero r)
        (integrable_id_expMeasure hr) hρ_pos.le
    have hmap : (expMeasure 2).map (2 * ·) = expMeasure 1 := by
      rw [TauCeti.Probability.expMeasure_map_const_mul zero_lt_two]; norm_num
    have hg_meas : AEStronglyMeasurable g ((expMeasure 2).map (2 * ·)) := by
      rw [hmap]; exact (hint_g 1 zero_lt_one).aestronglyMeasurable
    have hint_g2 : Integrable (fun γ ↦ g (2 * γ)) (expMeasure 2) :=
      (integrable_map_measure hg_meas (by fun_prop)).mp (by rw [hmap]; exact hint_g 1 zero_lt_one)
    have hdiff_int := hint_g2.sub (hint_g 2 (by norm_num))
    have hc_pos : 0 < Real.logb 2 ((1 + 2 * ρ) / (1 + ρ)) :=
      Real.logb_pos one_lt_two ((one_lt_div (by linarith)).mpr (by linarith))
    have hset := setIntegral_mono_on (s := Set.Ioi (1 : ℝ))
      (f := fun _ ↦ Real.logb 2 ((1 + 2 * ρ) / (1 + ρ)))
      (integrableOn_const (measure_lt_top _ _).ne) hdiff_int.integrableOn measurableSet_Ioi
      fun γ hγ ↦ by
        have h1 : 0 < 1 + ρ * γ := by nlinarith [Set.mem_Ioi.mp hγ]
        have h2 : 0 < 1 + ρ * (2 * γ) := by nlinarith [Set.mem_Ioi.mp hγ]
        dsimp [g]; rw [← Real.logb_div h2.ne' h1.ne']
        refine Real.logb_le_logb_of_le one_lt_two (div_pos (by linarith) (by linarith)) ?_
        rw [div_le_div_iff₀ (by linarith) h1]; nlinarith [Set.mem_Ioi.mp hγ]
    rw [setIntegral_const, smul_eq_mul, mul_comm,
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 2)] at hset
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte] at hset
    have hI2_lt : ∫ γ, g γ ∂expMeasure 2 < ∫ γ, g γ ∂expMeasure 1 := by
      have hle : 0 < ∫ γ, (g (2 * γ) - g γ) ∂expMeasure 2 :=
        (mul_pos hc_pos (by positivity)).trans_le (hset.trans (setIntegral_le_integral hdiff_int
          ((TauCeti.Probability.ae_pos_expMeasure 2).mono fun γ hγ ↦
            sub_nonneg.mpr (Real.logb_le_logb_of_le one_lt_two (by positivity) (by nlinarith)))))
      rw [integral_sub hint_g2 (hint_g 2 (by norm_num)),
        ← (by rw [← hmap, integral_map (by fun_prop) hg_meas] :
          ∫ γ : ℝ, g γ ∂expMeasure 1 = ∫ γ : ℝ, g (2 * γ) ∂expMeasure 2)] at hle; linarith
    have h0_eq := integral_icoGainMeasure_two_max (hint_g 1 zero_lt_one) (hint_g 2 (by norm_num))
    rw [bimaErgodicCapacity_eq_share_mul, bimaErgodicCapacity_eq_share_mul,
      bimaBitShare_two_qpsk 0, bimaBitShare_two_qpsk 1]
    change (1 / 2) * (∫ γ, g γ ∂icoGainMeasure 2 1 1) < (1 / 2) * (∫ γ, g γ ∂icoGainMeasure 2 1 0)
    rw [hμ1, h0_eq]; linarith
  have hbima_nn : ∀ i : Fin 2, 0 ≤ bimaErgodicCapacity M ρ (icoGainMeasure 2 1 i) i := fun i ↦
    bimaErgodicCapacity_nonneg (fun j ↦ by fin_cases j <;> norm_num [M]) hρ_pos.le _ (hsupp i) i
  have hjconv : jainFairness (fun i ↦ convErgodicCapacity ρ α δ (icoGainMeasure 2 1 i) i) = 1 :=
    jainFairness_two_eq_one_of_eq hconv_pos hconv_eq
  have hpconv : propFairness (fun i ↦ convErgodicCapacity ρ α δ (icoGainMeasure 2 1 i) i) = 1 :=
    propFairness_two_eq_one_of_eq hconv_eq
  refine ⟨ρ, hρ_pos, ?_, ?_⟩
  · rw [hjconv]; exact jainFairness_two_lt_one_of_ne (hbima_nn 0) (hbima_nn 1) hbima_gt.ne'
  · rw [hpconv]; exact propFairness_two_lt_one_of_gt (hbima_nn 1) hbima_gt

/-- Erratum refuting Section V-C Remark 4 for SCO outage proportional fairness: for $L = 2$,
$M = (4, 4)$, $\alpha = (1/5, 4/5)$, $\delta = 0$, $\sigma^2 = (3, 1)$,
$R_{\mathrm{target}} = (1, 1)$, and $\rho = 1$, both conventional NOMA devices suffer equal outage
probability $1 - e^{-5/3}$, yielding
$\mathsf{PFI}_{\mathrm{OP}}^{(\mathrm{conv})} = 1 > \mathsf{PFI}_{\mathrm{OP}}^{\mathrm{BIMA}}$.
-/
theorem errata_remark4_sco_op_pfi_counterexample :
    let M : Fin 2 → ℕ := ![4, 4]
    let α : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let δ : Fin 2 → ℝ := 0
    let σSq : Fin 2 → ℝ := ![3, 1]
    let Rtarget : Fin 2 → ℝ := ![1, 1]
    ValidPowerAllocation M α ∧ σSq 1 < σSq 0 ∧ 0 < σSq 1 ∧
      propFairnessOP (fun i ↦ bimaOutageProb M 1 Rtarget (scoGainMeasure σSq i) i) <
        propFairnessOP (fun i ↦ convOutageProb 1 α δ Rtarget (scoGainMeasure σSq i) i) := by
  intro M α δ σSq Rtarget
  refine ⟨validPowerAllocation_two_qpsk_one_fifth, by norm_num [σSq], by norm_num [σSq], ?_⟩
  have hM : ∀ j : Fin 2, 2 ≤ M j := fun j ↦ by fin_cases j <;> norm_num [M]
  have hσ : ∀ i : Fin 2, 0 < σSq i := fun i ↦ by fin_cases i <;> norm_num [σSq]
  have hR : ∀ i : Fin 2, 0 < Rtarget i := fun i ↦ by fin_cases i <;> norm_num [Rtarget]
  have hconv (i : Fin 2) :
      convOutageProb 1 α δ Rtarget (scoGainMeasure σSq i) i = 1 - Real.exp (-5 / 3) := by
    have _ := scoGainMeasure_isProbability i (hσ i); have _ := scoGainMeasure_nullSingleton σSq i
    have h := convOutageProb_eq (ρ := 1) (α := α) (δ := δ) (Rtarget := Rtarget)
      zero_lt_one (fun j ↦ by fin_cases j <;> norm_num [α]) (fun _ ↦ le_rfl)
      (scoGainMeasure σSq i) (scoGainMeasure_Iio_zero i) i (hR i)
    dsimp only at h; rw [h]
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · rw [show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Iio (0 : Fin 2) = ∅ by decide,
        ite_eq_left_iff.mpr fun hc ↦ absurd (by norm_num [α, δ, Rtarget]) hc]
      have hsco0 : scoGainMeasure σSq 0 = expMeasure (1 / σSq 0) := rfl
      rw [hsco0, cdf_expMeasure_eq (one_div_pos.mpr (hσ 0))]
      simp [α, δ, Rtarget, σSq]; norm_num
    · rw [show Finset.Ioi (1 : Fin 2) = ∅ by decide, show Finset.Iio (1 : Fin 2) = {0} by decide,
        ite_eq_left_iff.mpr fun hc ↦ absurd (by norm_num [α, δ, Rtarget]) hc]
      have hsco1 : scoGainMeasure σSq 1 = expMeasure (1 / σSq 1) := rfl
      rw [hsco1, cdf_expMeasure_eq (one_div_pos.mpr (hσ 1))]
      simp [α, δ, Rtarget, σSq]; norm_num
  have hthr (i : Fin 2) : bimaOutageThreshold M 1 Rtarget i = 3 := by
    have hMi : (M i : ℝ) = 4 := by fin_cases i <;> norm_num [M]
    have hRi : Rtarget i = 1 := by fin_cases i <;> norm_num [Rtarget]
    have hMbw : (bimaModulationOrder M : ℝ) = 4 ^ (2 : ℕ) := by
      rw [bimaModulationOrder_apply, Fin.prod_univ_two]; norm_num [M]
    have hthr_eq : bimaOutageThreshold M 1 Rtarget i =
        (1 / 1) * ((2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
          Real.logb 2 (M i : ℝ)) - 1) := rfl
    rw [hthr_eq, hMi, hRi, hMbw, Real.logb_pow]; push_cast
    rw [mul_one, mul_div_cancel_right₀ _ (Real.logb_pos one_lt_two (by norm_num)).ne']; norm_num
  have hbima (i : Fin 2) :
      1 - bimaOutageProb M 1 Rtarget (scoGainMeasure σSq i) i = Real.exp (-(3 / σSq i)) := by
    rw [bimaOutageProb_sco_eq hM zero_lt_one i (hσ i) (hR i).le, hthr i]; ring_nf
  have hp_conv :
      propFairnessOP (fun i ↦ convOutageProb 1 α δ Rtarget (scoGainMeasure σSq i) i) = 1 := by
    change propFairness (fun i ↦ 1 - convOutageProb 1 α δ Rtarget (scoGainMeasure σSq i) i) = 1
    exact propFairness_two_eq_one_of_eq (by rw [hconv 0, hconv 1])
  rw [hp_conv]
  change propFairness (fun i ↦ 1 - bimaOutageProb M 1 Rtarget (scoGainMeasure σSq i) i) < 1
  exact propFairness_two_lt_one_of_gt (by rw [hbima 1]; positivity)
    (by rw [hbima 0, hbima 1]; exact Real.exp_lt_exp.mpr (by norm_num [σSq]))

end Papers.arxiv_2304_05599
