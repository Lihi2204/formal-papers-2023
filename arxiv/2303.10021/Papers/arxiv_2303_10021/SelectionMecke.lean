module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengying Lou, Baha Eddine Youcef Belmekki, and Mohamed-Slim Alouini, "Coverage Analysis of
Hybrid RF/THz Networks With Best Relay Selection", arXiv:2303.10021 (v1),
https://arxiv.org/abs/2303.10021. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10021.SelectionEvents

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Marked Point-Process Slivnyak--Mecke Evaluation of HRS Branch Events

This module applies the bivariate Slivnyak--Mecke formula (`lintegral_mecke_pair_indicator`) to
evaluate the exact marked Poisson point-process probabilities of the RF-selected and THz-selected
HRS coverage events (`hrsRFCoveredOn` and `hrsTHzCoveredOn`) on an arbitrary measurable deployment
region $S \subseteq \mathbb{R}^2$.

## Main declarations

- `Papers.«arxiv-2303.10021».hrsRFCoveredOn_ennreal_eq`: exact marked Poisson point-process
  probability of the RF-selected HRS coverage event on a measurable region
  $S \subseteq \mathbb{R}^2$.
- `Papers.«arxiv-2303.10021».hrsTHzCoveredOn_ennreal_eq`: exact marked Poisson point-process
  probability of the THz-selected HRS coverage event on a measurable region
  $S \subseteq \mathbb{R}^2$.

## Source correspondence

- `main.tex` (`arXiv:2303.10021v1`), Section III
  (`\label{theorem}`, Eqs. (21)--(22)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2303_10021

private lemma measurable_restrict_measure {α : Type*} [MeasurableSpace α]
    {S : Set α} (hS : MeasurableSet S) :
    Measurable fun m : Measure α ↦ m.restrict S :=
  Measure.measurable_of_measurable_coe _ fun t ht ↦ by
    simp_rw [Measure.restrict_apply ht]
    exact Measure.measurable_coe (ht.inter hS)

private lemma measurable_rR2T_on_Ioi (net : HybridRelayNetwork) (hpos : net.Positive) :
    Measurable fun r : ℝ ↦ if 0 < r then rR2T net r else 0 := by
  have hmono : Monotone fun r : ℝ ↦ if 0 < r then rR2T net r else 0 := by
    intro r₁ r₂ h12
    by_cases h1 : 0 < r₁
    · have h2 : 0 < r₂ := h1.trans_le h12
      simp only [h1, h2, ↓reduceIte]
      exact (rR2T_strictMonoOn net hpos).monotoneOn h1 h2 h12
    · by_cases h2 : 0 < r₂
      · simp only [h1, h2, ↓reduceIte]
        exact (rR2T_pos net hpos h2).le
      · simp [h1, h2]
  exact hmono.measurable

private lemma measurable_rT2R_on_Ioi (net : HybridRelayNetwork) (hpos : net.Positive) :
    Measurable fun r : ℝ ↦ if 0 < r then rT2R net r else 0 := by
  have hmono : Monotone fun r : ℝ ↦ if 0 < r then rT2R net r else 0 := by
    intro r₁ r₂ h12
    by_cases h1 : 0 < r₁
    · have h2 : 0 < r₂ := h1.trans_le h12
      simp only [h1, h2, ↓reduceIte]
      exact (rT2R_strictMonoOn net hpos).monotoneOn h1 h2 h12
    · by_cases h2 : 0 < r₂
      · simp only [h1, h2, ↓reduceIte]
        exact (rT2R_pos net hpos h2).le
      · simp [h1, h2]
  exact hmono.measurable

/-- Marked Poisson point-process probability of the RF-selected HRS coverage event on an
arbitrary measurable deployment region $S \subseteq \mathbb{R}^2$. -/
theorem hrsRFCoveredOn_ennreal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mRF mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net S))
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net S))
    (hind : IndepFun mRF mTHz P) :
    NullMeasurableSet {ω | hrsRFCoveredOn net Set.univ
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} P ∧
    P {ω | hrsRFCoveredOn net Set.univ
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} =
      ∫⁻ x in S,
        ENNReal.ofReal (rfThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) *
              ENNReal.expNeg (rfThinnedIntensityOn net S (Metric.closedBall 0 ‖x‖)) *
              P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
                nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))}) x := by
  classical
  let NRF := fun ω ↦ rfReliableMarked net (mRF ω)
  let NTHz := fun ω ↦ thzReliableMarked net (mTHz ω)
  let ΛRF := rfThinnedIntensityOn net S
  let ΛTHz := thzThinnedIntensityOn net S
  let νRF := rfFadingMeasure
  let νTHz := thzFadingMeasure net.thz.alpha net.thz.mu
  have hμ : 0 < net.thz.mu :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.2.1
  have _ : IsProbabilityMeasure νTHz := isProbabilityMeasure_thzFadingMeasure hμ
  have hNRF : IsPoissonRandomMeasure P NRF (ΛRF.prod νRF) :=
    isPoissonRandomMeasure_rfReliableMarked hpos hS hmRF
  have hNTHz : IsPoissonRandomMeasure P NTHz (ΛTHz.prod νTHz) :=
    isPoissonRandomMeasure_thzReliableMarked hpos hS hmTHz
  have hlocRF : IsPoissonRandomMeasure P (fun ω ↦ reliableLocations (NRF ω)) ΛRF :=
    isPoissonRandomMeasure_reliableLocations_rf hpos hS hmRF
  have hlocTHz : IsPoissonRandomMeasure P (fun ω ↦ reliableLocations (NTHz ω)) ΛTHz :=
    isPoissonRandomMeasure_reliableLocations_thz hpos hS hmTHz
  have _ : SigmaFinite ΛRF := sigmaFinite_rfThinnedIntensityOn net hpos S
  have _ : IsFiniteMeasureOnCompacts ΛRF :=
    isFiniteMeasureOnCompacts_rfThinnedIntensityOn net hpos S
  have _ : SigmaFinite ΛTHz := sigmaFinite_thzThinnedIntensityOn net hpos S
  have _ : IsFiniteMeasureOnCompacts ΛTHz :=
    isFiniteMeasureOnCompacts_thzThinnedIntensityOn net hpos S
  have hindN : IndepFun NRF NTHz P := by
    have hm1 : Measurable fun m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ↦
        rfReliableMarked net m := by
      rw [funext (rfReliableMarked_def net)]
      exact (Measure.measurable_map _
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).comp
        (measurable_restrict_measure (measurableSet_rfAcceptSet net))
    have hm2 : Measurable fun m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ↦
        thzReliableMarked net m := by
      rw [funext (thzReliableMarked_def net)]
      exact (Measure.measurable_map _
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).comp
        (measurable_restrict_measure (measurableSet_thzAcceptSet net))
    exact hind.comp hm1 hm2
  let rR2T_safe : ℝ → ℝ := fun r ↦ if 0 < r then rR2T net r else 0
  have hrR2T_safe_meas : Measurable rR2T_safe := measurable_rR2T_on_Ioi net hpos
  let E₀ : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
    {q | closedBallCountAt q.1 q.2 ≤ 1 ∧ 0 < ‖q.1.1‖ ∧
      rateThreshold net.rf.bw net.yTh < net.rf.snr ‖q.1.1‖ q.1.2}
  let E₁ : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
    {q | ballCountAtRadius (rR2T_safe ‖q.1.1‖) q.2 = 0}
  have hE₀_meas : MeasurableSet E₀ := by
    have h1 : MeasurableSet
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          closedBallCountAt q.1 q.2 ≤ 1} :=
      measurableSet_le measurable_closedBallCountAt measurable_const
    have h2 : MeasurableSet
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          0 < ‖q.1.1‖} :=
      measurableSet_lt measurable_const
        ((continuous_norm.comp continuous_fst).measurable.comp measurable_fst)
    have h3 : MeasurableSet
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          rateThreshold net.rf.bw net.yTh < net.rf.snr ‖q.1.1‖ q.1.2} := by
      simp_rw [RFParams.snr_def]
      have hn : Measurable fun q :
          (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ ‖q.1.1‖ :=
        (continuous_norm.comp continuous_fst).measurable.comp measurable_fst
      exact measurableSet_lt measurable_const (by fun_prop)
    have heq : E₀ =
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          closedBallCountAt q.1 q.2 ≤ 1} ∩
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          0 < ‖q.1.1‖} ∩
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          rateThreshold net.rf.bw net.yTh < net.rf.snr ‖q.1.1‖ q.1.2} := by
      ext q; simp [E₀, and_assoc]
    rw [heq]
    exact (h1.inter h2).inter h3
  have hE₁_meas : MeasurableSet E₁ := by
    have hn : Measurable fun q :
        (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ ‖q.1.1‖ :=
      (continuous_norm.comp continuous_fst).measurable.comp measurable_fst
    exact measurableSet_eq_fun
      (measurable_ballCountAtRadius.comp ((hrR2T_safe_meas.comp hn).prodMk measurable_snd))
      measurable_const
  have hcov_iff : ∀ μ ν, μ.IsIntegerValued → IsLocallyFiniteMeasure (reliableLocations μ) →
      (reliableLocations ν).IsIntegerValued → IsLocallyFiniteMeasure (reliableLocations ν) →
      ((∫⁻ p, E₀.indicator 1 (p, μ) * E₁.indicator 1 (p, ν) ∂μ) =
        if hrsRFCoveredOn net Set.univ μ ν then 1 else 0) := by
    intro μ ν hintμ hlfμ hintν hlfν
    have hf_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        0 < ‖p.1‖ ∧ ENNReal.ofReal (rR2T net ‖p.1‖) < nearestRelayDist (reliableLocations ν) ∧
          rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2} := by
      have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < ‖p.1‖} :=
        measurableSet_lt measurable_const (continuous_norm.comp continuous_fst).measurable
      have hr : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ENNReal.ofReal (rR2T_safe ‖p.1‖) :=
        ENNReal.measurable_ofReal.comp
          (hrR2T_safe_meas.comp (continuous_norm.comp continuous_fst).measurable)
      have h3 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          ENNReal.ofReal (rR2T_safe ‖p.1‖) < nearestRelayDist (reliableLocations ν)} :=
        measurableSet_lt hr measurable_const
      have h4 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2} := by
        simp_rw [RFParams.snr_def]
        have hn : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ :=
          (continuous_norm.comp continuous_fst).measurable
        exact measurableSet_lt measurable_const (by fun_prop)
      have heq_set : {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          0 < ‖p.1‖ ∧ ENNReal.ofReal (rR2T net ‖p.1‖) < nearestRelayDist (reliableLocations ν) ∧
            rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2} =
          {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < ‖p.1‖} ∩
            {p : EuclideanSpace ℝ (Fin 2) × ℝ |
              ENNReal.ofReal (rR2T_safe ‖p.1‖) < nearestRelayDist (reliableLocations ν)} ∩
            {p : EuclideanSpace ℝ (Fin 2) × ℝ |
              rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2} := by
        ext p
        by_cases hp : p.1 = 0 <;> simp [rR2T_safe, hp]
      rw [heq_set]
      exact (h2.inter h3).inter h4
    have hpt : ∀ p, E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) (p, μ) *
        E₁.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) (p, ν) =
        ({p : EuclideanSpace ℝ (Fin 2) × ℝ | closedBallCountAt p μ ≤ 1 ∧
          0 < ‖p.1‖ ∧ ENNReal.ofReal (rR2T net ‖p.1‖) < nearestRelayDist (reliableLocations ν) ∧
          rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2}).indicator
          (1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞) p := by
      intro p
      by_cases hp0 : 0 < ‖p.1‖
      · have hb_iff := ballCountAtRadius_eq_zero_iff_lt_nearestRelayDist hlfν hintν
          (rR2T_pos net hpos hp0).le
        have hsafe : rR2T_safe ‖p.1‖ = rR2T net ‖p.1‖ := by simp [rR2T_safe, hp0]
        simp only [E₀, E₁, mem_ofPred_eq, indicator_apply, hsafe, hb_iff, Pi.one_apply]
        by_cases h1 : closedBallCountAt p μ ≤ 1 <;>
          by_cases h2 : ENNReal.ofReal (rR2T net ‖p.1‖) < nearestRelayDist (reliableLocations ν) <;>
          by_cases h3 : rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2 <;>
          simp [hp0, h1, h2, h3]
      · simp only [E₀, mem_ofPred_eq, indicator_apply, hp0, false_and, and_false,
          ↓reduceIte, zero_mul]
    simp_rw [hpt]
    rw [indicator_hrsCovered_eq_lintegral hf_meas hintμ hlfμ, hrsRFCoveredOn_def]
    congr 1
    exact propext ⟨fun ⟨p, h1, h2, h3, h4⟩ ↦ ⟨p, h1, h2, mem_univ _, h3, h4⟩,
      fun ⟨p, h1, h2, _, h3, h4⟩ ↦ ⟨p, h1, h2, h3, h4⟩⟩
  obtain ⟨hnm, heq_mecke⟩ := lintegral_mecke_pair_indicator hNRF hNTHz hindN
    hlocRF.ae_isLocallyFiniteMeasure hlocTHz.ae_isLocallyFiniteMeasure
    hlocTHz.ae_isIntegerValued hE₀_meas hE₁_meas hcov_iff
  refine ⟨hnm, ?_⟩
  rw [heq_mecke]
  have hinner_p : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
      (∫⁻ ω, E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) (p, NRF ω + Measure.dirac p) ∂P) *
        (∫⁻ ω', E₁.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) (p, NTHz ω') ∂P) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
            nearestRelayDist (reliableLocations (NTHz ω))}) p.1 *
        ({z : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ z}).indicator 1 p.2 := by
    rintro ⟨x, z⟩
    by_cases hx : 0 < ‖x‖
    · rw [indicator_of_mem hx]
      have hpre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖x‖ ×ˢ (Set.univ : Set ℝ) =
          Prod.fst ⁻¹' Metric.closedBall 0 ‖x‖ := by ext y; simp
      have hae1 : (fun ω ↦ E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
            Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞)
            ((x, z), NRF ω + Measure.dirac (x, z))) =ᵐ[P]
          fun ω ↦ ({z | rateThreshold net.rf.bw net.yTh < net.rf.snr ‖x‖ z}).indicator
            (1 : ℝ → ℝ≥0∞) z *
            ({ω | reliableLocations (NRF ω) (Metric.closedBall 0 ‖x‖) = 0}).indicator
              (1 : Ω → ℝ≥0∞) ω := by
        filter_upwards [hlocRF.ae_isLocallyFiniteMeasure] with ω hlf
        have heq_e0 : E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
            Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞)
            ((x, z), NRF ω + Measure.dirac (x, z)) =
            if closedBallCountAt (x, z) (NRF ω + Measure.dirac (x, z)) ≤ 1 ∧ 0 < ‖x‖ ∧
              rateThreshold net.rf.bw net.yTh < net.rf.snr ‖x‖ z then 1 else 0 := by
          simp only [E₀, mem_ofPred_eq, indicator_apply, Pi.one_apply]
        rw [heq_e0, closedBallCountAt_add_dirac (x, z) hlf, hpre,
          ← Measure.map_apply measurable_fst measurableSet_closedBall, ← reliableLocations_def]
        have h1_iff : reliableLocations (NRF ω) (Metric.closedBall 0 ‖x‖) + 1 ≤ 1 ↔
            reliableLocations (NRF ω) (Metric.closedBall 0 ‖x‖) = 0 := by
          refine ⟨fun hle ↦ ?_, fun h0 ↦ by simp [h0]⟩
          by_contra hne
          have hpos' : (0 : ℝ≥0∞) < reliableLocations (NRF ω) (Metric.closedBall 0 ‖x‖) :=
            pos_iff_ne_zero.mpr hne
          have hgt : (1 : ℝ≥0∞) < reliableLocations (NRF ω) (Metric.closedBall 0 ‖x‖) + 1 := by
            simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hpos'
          exact not_lt_of_ge hle hgt
        by_cases hz : rateThreshold net.rf.bw net.yTh < net.rf.snr ‖x‖ z <;>
          by_cases hv : reliableLocations (NRF ω) (Metric.closedBall 0 ‖x‖) = 0 <;>
          simp [hx, hz, hv, h1_iff]
      have hsafe : rR2T_safe ‖x‖ = rR2T net ‖x‖ := by simp [rR2T_safe, hx]
      have hnear_meas : MeasurableSet
          {ω | reliableLocations (NTHz ω) (Metric.closedBall 0 (rR2T net ‖x‖)) = 0} :=
        measurableSet_eq_fun ((Measure.measurable_coe measurableSet_closedBall).comp
          hlocTHz.measurable) measurable_const
      have hae2 : (fun ω' ↦ E₁.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
            Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) ((x, z), NTHz ω')) =ᵐ[P]
          ({ω | reliableLocations (NTHz ω) (Metric.closedBall 0 (rR2T net ‖x‖)) = 0}).indicator
            (1 : Ω → ℝ≥0∞) := by
        filter_upwards [hlocTHz.ae_isLocallyFiniteMeasure, hlocTHz.ae_isIntegerValued] with
          ω' hlf hint
        have hb_iff := ballCountAtRadius_eq_zero_iff_lt_nearestRelayDist hlf hint
          (rR2T_pos net hpos hx).le
        have hlt_iff := @ofReal_lt_nearestRelayDist_iff (reliableLocations (NTHz ω')) hlf hint
          (rR2T net ‖x‖) (rR2T_pos net hpos hx).le
        simp only [E₁, mem_ofPred_eq, indicator_apply, hsafe, hb_iff, hlt_iff, Pi.one_apply]
      have hvoid_meas : MeasurableSet
          {ω | reliableLocations (NRF ω) (Metric.closedBall 0 ‖x‖) = 0} :=
        measurableSet_eq_fun ((Measure.measurable_coe measurableSet_closedBall).comp
          hlocRF.measurable) measurable_const
      have hnear_eq : P {ω | reliableLocations (NTHz ω) (Metric.closedBall 0 (rR2T net ‖x‖)) = 0} =
          P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
            nearestRelayDist (reliableLocations (NTHz ω))} := by
        refine measure_congr ?_
        filter_upwards [hlocTHz.ae_isLocallyFiniteMeasure, hlocTHz.ae_isIntegerValued] with
          ω' hlf hint
        exact (ofReal_lt_nearestRelayDist_iff hint
          (rR2T_pos net hpos hx).le).symm
      rw [lintegral_congr_ae hae1, lintegral_const_mul _ (measurable_one.indicator hvoid_meas),
        lintegral_indicator_one hvoid_meas,
        ← Measure.voidProb_def, hlocRF.voidProb_eq measurableSet_closedBall,
        lintegral_congr_ae hae2, lintegral_indicator_one hnear_meas, hnear_eq]
      ring
    · rw [indicator_of_notMem hx, zero_mul]
      have h0 : ∀ ω, E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
          Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞)
          ((x, z), NRF ω + Measure.dirac (x, z)) = 0 :=
        fun ω ↦ indicator_of_notMem (fun h : ((x, z), NRF ω + Measure.dirac (x, z)) ∈ E₀ ↦
          hx h.2.1) _
      simp [h0]
  simp_rw [hinner_p]
  have ha_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      (ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) : ℝ≥0∞) := by
    have hanti : Antitone fun r : ℝ ↦ ENNReal.expNeg (ΛRF (Metric.closedBall 0 r)) :=
      fun r₁ r₂ h12 ↦ ENNReal.antitone_expNeg
        (measure_mono (Metric.closedBall_subset_closedBall h12))
    exact ENNReal.continuous_coe.measurable.comp (hanti.measurable.comp continuous_norm.measurable)
  have hb_safe_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      P {ω | ENNReal.ofReal (rR2T_safe ‖x‖) <
        nearestRelayDist (reliableLocations (NTHz ω))} := by
    have hanti : Antitone fun r : ℝ ↦
        P {ω | ENNReal.ofReal r < nearestRelayDist (reliableLocations (NTHz ω))} :=
      fun r₁ r₂ h12 ↦ measure_mono fun ω hω ↦
        (ENNReal.ofReal_le_ofReal h12).trans_lt hω
    exact hanti.measurable.comp (hrR2T_safe_meas.comp continuous_norm.measurable)
  have h_ind_eq : ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
      (fun x ↦ ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
        P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
          nearestRelayDist (reliableLocations (NTHz ω))}) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rR2T_safe ‖x‖) <
            nearestRelayDist (reliableLocations (NTHz ω))}) :=
    indicator_congr fun x (hx : 0 < ‖x‖) ↦ by simp [rR2T_safe, hx]
  rw [h_ind_eq]
  have hprod_meas : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rR2T_safe ‖x‖) <
            nearestRelayDist (reliableLocations (NTHz ω))}) p.1 *
        ({z : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ z}).indicator 1 p.2 := by
    have hset_z : MeasurableSet
        {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2} := by
      simp_rw [RFParams.snr_def]
      have hn : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ :=
        (continuous_norm.comp continuous_fst).measurable
      exact measurableSet_lt measurable_const (by fun_prop)
    have hind_z : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ({z : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ z}).indicator
          (1 : ℝ → ℝ≥0∞) p.2 := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ({z : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ z}).indicator
            (1 : ℝ → ℝ≥0∞) p.2) =
          ({p : EuclideanSpace ℝ (Fin 2) × ℝ |
            rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2}).indicator
            (1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞) := by
        ext ⟨x, z⟩
        by_cases hz : rateThreshold net.rf.bw net.yTh < net.rf.snr ‖x‖ z <;> simp [hz]
      rw [heq]
      exact measurable_one.indicator hset_z
    exact (((ha_meas.mul hb_safe_meas).indicator
      (measurableSet_lt measurable_const continuous_norm.measurable)).comp measurable_fst).mul
      hind_z
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  have hinner_x : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ z, ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rR2T_safe ‖x‖) <
            nearestRelayDist (reliableLocations (NTHz ω))}) x *
        ({z : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr ‖x‖ z}).indicator 1 z ∂νRF) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) *
          ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
            nearestRelayDist (reliableLocations (NTHz ω))}) x := by
    intro x
    by_cases hx : 0 < ‖x‖
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have hz_meas : MeasurableSet
          {z : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr ‖x‖ z} := by
        simp_rw [RFParams.snr_def]
        exact measurableSet_lt measurable_const (by fun_prop)
      rw [lintegral_const_mul _ (measurable_one.indicator hz_meas),
        lintegral_indicator_one hz_meas]
      have hsucc : νRF {z : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr ‖x‖ z} =
          ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) := by
        have h1 := rfFadingMeasure_real_snr_gt_rateThreshold hpos hx
        rw [Measure.real_def] at h1
        rw [← h1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hsafe : rR2T_safe ‖x‖ = rR2T net ‖x‖ := by simp [rR2T_safe, hx]
      rw [hsucc, hsafe]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp
  simp_rw [hinner_x]
  have hc_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (rfLinkSuccessProb net ‖x‖)) =
        fun x ↦ ENNReal.ofReal (Real.exp (-rateThreshold net.rf.bw net.yTh * ‖x‖ ^ net.rf.beta *
          net.rf.noise / (net.rf.eps * net.rf.gain * net.rf.gamma))) := by
      ext x; rw [rfLinkSuccessProb_def]
    rw [heq]
    have hn : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ := continuous_norm.measurable
    fun_prop
  have h_final_eq : ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
      (fun x ↦ ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) *
        ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
        P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
          nearestRelayDist (reliableLocations (NTHz ω))}) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) *
          ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rR2T_safe ‖x‖) <
            nearestRelayDist (reliableLocations (NTHz ω))}) :=
    indicator_congr fun x (hx : 0 < ‖x‖) ↦ by simp [rR2T_safe, hx]
  have h_final_meas : Measurable (({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
      (fun x ↦ ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) *
        ENNReal.expNeg (ΛRF (Metric.closedBall 0 ‖x‖)) *
        P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
          nearestRelayDist (reliableLocations (NTHz ω))})) := by
    rw [h_final_eq]
    exact ((hc_meas.mul ha_meas).mul hb_safe_meas).indicator
      (measurableSet_lt measurable_const continuous_norm.measurable)
  have hdens_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (rfThinnedDensity net x) := by
    have hcont : Continuous (rfThinnedDensity net) := by
      have heq : rfThinnedDensity net = fun x ↦ net.rf.density *
          Real.exp (-rateThreshold net.rf.bw net.yTh * net.rf.noise *
            dist x (sourceLoc net.rSD) ^ net.rf.beta /
              (net.rf.eps * net.rf.gain * net.rf.gamma)) := by
        ext x; exact rfThinnedDensity_def _ _
      have hβ : 0 ≤ net.rf.beta := by
        rw [HybridRelayNetwork.positive_iff, RFParams.positive_iff] at hpos
        linarith
      rw [heq]; fun_prop
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  change ∫⁻ x, _ ∂rfThinnedIntensityOn net S = _
  rw [rfThinnedIntensityOn_def, ← lintegral_indicator hS,
    lintegral_withDensity_eq_lintegral_mul _ hdens_meas (h_final_meas.indicator hS),
    ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx, ΛRF, rfThinnedIntensityOn_def, NTHz]

/-- Marked Poisson point-process probability of the THz-selected HRS coverage event on an
arbitrary measurable deployment region $S \subseteq \mathbb{R}^2$. -/
theorem hrsTHzCoveredOn_ennreal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mRF mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net S))
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net S))
    (hind : IndepFun mRF mTHz P) :
    NullMeasurableSet {ω | hrsTHzCoveredOn net Set.univ
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} P ∧
    P {ω | hrsTHzCoveredOn net Set.univ
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} =
      ∫⁻ x in S,
        ENNReal.ofReal (thzThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) *
              ENNReal.expNeg (thzThinnedIntensityOn net S (Metric.closedBall 0 ‖x‖)) *
              P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
                nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))}) x := by
  classical
  let NRF := fun ω ↦ rfReliableMarked net (mRF ω)
  let NTHz := fun ω ↦ thzReliableMarked net (mTHz ω)
  let ΛRF := rfThinnedIntensityOn net S
  let ΛTHz := thzThinnedIntensityOn net S
  let νRF := rfFadingMeasure
  let νTHz := thzFadingMeasure net.thz.alpha net.thz.mu
  have hμ : 0 < net.thz.mu :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.2.1
  have _ : IsProbabilityMeasure νTHz := isProbabilityMeasure_thzFadingMeasure hμ
  have hNRF : IsPoissonRandomMeasure P NRF (ΛRF.prod νRF) :=
    isPoissonRandomMeasure_rfReliableMarked hpos hS hmRF
  have hNTHz : IsPoissonRandomMeasure P NTHz (ΛTHz.prod νTHz) :=
    isPoissonRandomMeasure_thzReliableMarked hpos hS hmTHz
  have hlocRF : IsPoissonRandomMeasure P (fun ω ↦ reliableLocations (NRF ω)) ΛRF :=
    isPoissonRandomMeasure_reliableLocations_rf hpos hS hmRF
  have hlocTHz : IsPoissonRandomMeasure P (fun ω ↦ reliableLocations (NTHz ω)) ΛTHz :=
    isPoissonRandomMeasure_reliableLocations_thz hpos hS hmTHz
  have _ : SigmaFinite ΛRF := sigmaFinite_rfThinnedIntensityOn net hpos S
  have _ : IsFiniteMeasureOnCompacts ΛRF :=
    isFiniteMeasureOnCompacts_rfThinnedIntensityOn net hpos S
  have _ : SigmaFinite ΛTHz := sigmaFinite_thzThinnedIntensityOn net hpos S
  have _ : IsFiniteMeasureOnCompacts ΛTHz :=
    isFiniteMeasureOnCompacts_thzThinnedIntensityOn net hpos S
  have hindN : IndepFun NTHz NRF P := by
    have hm1 : Measurable fun m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ↦
        rfReliableMarked net m := by
      rw [funext (rfReliableMarked_def net)]
      exact (Measure.measurable_map _
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).comp
        (measurable_restrict_measure (measurableSet_rfAcceptSet net))
    have hm2 : Measurable fun m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ↦
        thzReliableMarked net m := by
      rw [funext (thzReliableMarked_def net)]
      exact (Measure.measurable_map _
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).comp
        (measurable_restrict_measure (measurableSet_thzAcceptSet net))
    exact hind.symm.comp hm2 hm1
  let rT2R_safe : ℝ → ℝ := fun r ↦ if 0 < r then rT2R net r else 0
  have hrT2R_safe_meas : Measurable rT2R_safe := measurable_rT2R_on_Ioi net hpos
  let E₀ : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
    {q | closedBallCountAt q.1 q.2 ≤ 1 ∧ 0 < ‖q.1.1‖ ∧
      rateThreshold net.thz.bw net.yTh < net.thz.snr ‖q.1.1‖ q.1.2}
  let E₁ : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
    {q | ballCountAtRadius (rT2R_safe ‖q.1.1‖) q.2 = 0}
  have hE₀_meas : MeasurableSet E₀ := by
    have h1 : MeasurableSet
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          closedBallCountAt q.1 q.2 ≤ 1} :=
      measurableSet_le measurable_closedBallCountAt measurable_const
    have h2 : MeasurableSet
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          0 < ‖q.1.1‖} :=
      measurableSet_lt measurable_const
        ((continuous_norm.comp continuous_fst).measurable.comp measurable_fst)
    have h3 : MeasurableSet
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          rateThreshold net.thz.bw net.yTh < net.thz.snr ‖q.1.1‖ q.1.2} := by
      simp_rw [THzParams.snr_def]
      have hn : Measurable fun q :
          (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ ‖q.1.1‖ :=
        (continuous_norm.comp continuous_fst).measurable.comp measurable_fst
      exact measurableSet_lt measurable_const (by fun_prop)
    have heq : E₀ =
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          closedBallCountAt q.1 q.2 ≤ 1} ∩
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          0 < ‖q.1.1‖} ∩
        {q : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          rateThreshold net.thz.bw net.yTh < net.thz.snr ‖q.1.1‖ q.1.2} := by
      ext q; simp [E₀, and_assoc]
    rw [heq]
    exact (h1.inter h2).inter h3
  have hE₁_meas : MeasurableSet E₁ := by
    have hn : Measurable fun q :
        (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ ‖q.1.1‖ :=
      (continuous_norm.comp continuous_fst).measurable.comp measurable_fst
    exact measurableSet_eq_fun
      (measurable_ballCountAtRadius.comp ((hrT2R_safe_meas.comp hn).prodMk measurable_snd))
      measurable_const
  have hcov_iff : ∀ ν μ, ν.IsIntegerValued → IsLocallyFiniteMeasure (reliableLocations ν) →
      (reliableLocations μ).IsIntegerValued → IsLocallyFiniteMeasure (reliableLocations μ) →
      ((∫⁻ p, E₀.indicator 1 (p, ν) * E₁.indicator 1 (p, μ) ∂ν) =
        if hrsTHzCoveredOn net Set.univ μ ν then 1 else 0) := by
    intro ν μ hintν hlfν hintμ hlfμ
    have hf_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        0 < ‖p.1‖ ∧ ENNReal.ofReal (rT2R net ‖p.1‖) < nearestRelayDist (reliableLocations μ) ∧
          rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2} := by
      have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < ‖p.1‖} :=
        measurableSet_lt measurable_const (continuous_norm.comp continuous_fst).measurable
      have hr : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ENNReal.ofReal (rT2R_safe ‖p.1‖) :=
        ENNReal.measurable_ofReal.comp
          (hrT2R_safe_meas.comp (continuous_norm.comp continuous_fst).measurable)
      have h3 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          ENNReal.ofReal (rT2R_safe ‖p.1‖) < nearestRelayDist (reliableLocations μ)} :=
        measurableSet_lt hr measurable_const
      have h4 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2} := by
        simp_rw [THzParams.snr_def]
        have hn : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ :=
          (continuous_norm.comp continuous_fst).measurable
        exact measurableSet_lt measurable_const (by fun_prop)
      have heq_set : {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          0 < ‖p.1‖ ∧ ENNReal.ofReal (rT2R net ‖p.1‖) < nearestRelayDist (reliableLocations μ) ∧
            rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2} =
          {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < ‖p.1‖} ∩
            {p : EuclideanSpace ℝ (Fin 2) × ℝ |
              ENNReal.ofReal (rT2R_safe ‖p.1‖) < nearestRelayDist (reliableLocations μ)} ∩
            {p : EuclideanSpace ℝ (Fin 2) × ℝ |
              rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2} := by
        ext p
        by_cases hp : p.1 = 0 <;> simp [rT2R_safe, hp]
      rw [heq_set]
      exact (h2.inter h3).inter h4
    have hpt : ∀ p, E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) (p, ν) *
        E₁.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) (p, μ) =
        ({p : EuclideanSpace ℝ (Fin 2) × ℝ | closedBallCountAt p ν ≤ 1 ∧
          0 < ‖p.1‖ ∧ ENNReal.ofReal (rT2R net ‖p.1‖) < nearestRelayDist (reliableLocations μ) ∧
          rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2}).indicator
          (1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞) p := by
      intro p
      by_cases hp0 : 0 < ‖p.1‖
      · have hb_iff := ballCountAtRadius_eq_zero_iff_lt_nearestRelayDist hlfμ hintμ
          (rT2R_pos net hpos hp0).le
        have hsafe : rT2R_safe ‖p.1‖ = rT2R net ‖p.1‖ := by simp [rT2R_safe, hp0]
        simp only [E₀, E₁, mem_ofPred_eq, indicator_apply, hsafe, hb_iff, Pi.one_apply]
        by_cases h1 : closedBallCountAt p ν ≤ 1 <;>
          by_cases h2 : ENNReal.ofReal (rT2R net ‖p.1‖) < nearestRelayDist (reliableLocations μ) <;>
          by_cases h3 : rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2 <;>
          simp [hp0, h1, h2, h3]
      · simp only [E₀, mem_ofPred_eq, indicator_apply, hp0, false_and, and_false,
          ↓reduceIte, zero_mul]
    simp_rw [hpt]
    rw [indicator_hrsCovered_eq_lintegral hf_meas hintν hlfν, hrsTHzCoveredOn_def]
    congr 1
    exact propext ⟨fun ⟨p, h1, h2, h3, h4⟩ ↦ ⟨p, h1, h2, mem_univ _, h3, h4⟩,
      fun ⟨p, h1, h2, _, h3, h4⟩ ↦ ⟨p, h1, h2, h3, h4⟩⟩
  obtain ⟨hnm, heq_mecke⟩ := lintegral_mecke_pair_indicator hNTHz hNRF hindN
    hlocTHz.ae_isLocallyFiniteMeasure hlocRF.ae_isLocallyFiniteMeasure
    hlocRF.ae_isIntegerValued hE₀_meas hE₁_meas hcov_iff
  refine ⟨hnm, ?_⟩
  rw [heq_mecke]
  have hinner_p : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
      (∫⁻ ω, E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) (p, NTHz ω + Measure.dirac p) ∂P) *
        (∫⁻ ω', E₁.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) (p, NRF ω') ∂P) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
            nearestRelayDist (reliableLocations (NRF ω))}) p.1 *
        ({z : ℝ | rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ z}).indicator 1 p.2 := by
    rintro ⟨x, z⟩
    by_cases hx : 0 < ‖x‖
    · rw [indicator_of_mem hx]
      have hpre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖x‖ ×ˢ (Set.univ : Set ℝ) =
          Prod.fst ⁻¹' Metric.closedBall 0 ‖x‖ := by ext y; simp
      have hae1 : (fun ω ↦ E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
            Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞)
            ((x, z), NTHz ω + Measure.dirac (x, z))) =ᵐ[P]
          fun ω ↦ ({z | rateThreshold net.thz.bw net.yTh < net.thz.snr ‖x‖ z}).indicator
            (1 : ℝ → ℝ≥0∞) z *
            ({ω | reliableLocations (NTHz ω) (Metric.closedBall 0 ‖x‖) = 0}).indicator
              (1 : Ω → ℝ≥0∞) ω := by
        filter_upwards [hlocTHz.ae_isLocallyFiniteMeasure] with ω hlf
        have heq_e0 : E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
            Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞)
            ((x, z), NTHz ω + Measure.dirac (x, z)) =
            if closedBallCountAt (x, z) (NTHz ω + Measure.dirac (x, z)) ≤ 1 ∧ 0 < ‖x‖ ∧
              rateThreshold net.thz.bw net.yTh < net.thz.snr ‖x‖ z then 1 else 0 := by
          simp only [E₀, mem_ofPred_eq, indicator_apply, Pi.one_apply]
        rw [heq_e0, closedBallCountAt_add_dirac (x, z) hlf, hpre,
          ← Measure.map_apply measurable_fst measurableSet_closedBall, ← reliableLocations_def]
        have h1_iff : reliableLocations (NTHz ω) (Metric.closedBall 0 ‖x‖) + 1 ≤ 1 ↔
            reliableLocations (NTHz ω) (Metric.closedBall 0 ‖x‖) = 0 := by
          refine ⟨fun hle ↦ ?_, fun h0 ↦ by simp [h0]⟩
          by_contra hne
          have hpos' : (0 : ℝ≥0∞) < reliableLocations (NTHz ω) (Metric.closedBall 0 ‖x‖) :=
            pos_iff_ne_zero.mpr hne
          have hgt : (1 : ℝ≥0∞) < reliableLocations (NTHz ω) (Metric.closedBall 0 ‖x‖) + 1 := by
            simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hpos'
          exact not_lt_of_ge hle hgt
        by_cases hz : rateThreshold net.thz.bw net.yTh < net.thz.snr ‖x‖ z <;>
          by_cases hv : reliableLocations (NTHz ω) (Metric.closedBall 0 ‖x‖) = 0 <;>
          simp [hx, hz, hv, h1_iff]
      have hsafe : rT2R_safe ‖x‖ = rT2R net ‖x‖ := by simp [rT2R_safe, hx]
      have hnear_meas : MeasurableSet
          {ω | reliableLocations (NRF ω) (Metric.closedBall 0 (rT2R net ‖x‖)) = 0} :=
        measurableSet_eq_fun ((Measure.measurable_coe measurableSet_closedBall).comp
          hlocRF.measurable) measurable_const
      have hae2 : (fun ω' ↦ E₁.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
            Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞) ((x, z), NRF ω')) =ᵐ[P]
          ({ω | reliableLocations (NRF ω) (Metric.closedBall 0 (rT2R net ‖x‖)) = 0}).indicator
            (1 : Ω → ℝ≥0∞) := by
        filter_upwards [hlocRF.ae_isLocallyFiniteMeasure, hlocRF.ae_isIntegerValued] with
          ω' hlf hint
        have hb_iff := ballCountAtRadius_eq_zero_iff_lt_nearestRelayDist hlf hint
          (rT2R_pos net hpos hx).le
        have hlt_iff := @ofReal_lt_nearestRelayDist_iff (reliableLocations (NRF ω')) hlf hint
          (rT2R net ‖x‖) (rT2R_pos net hpos hx).le
        simp only [E₁, mem_ofPred_eq, indicator_apply, hsafe, hb_iff, hlt_iff, Pi.one_apply]
      have hvoid_meas : MeasurableSet
          {ω | reliableLocations (NTHz ω) (Metric.closedBall 0 ‖x‖) = 0} :=
        measurableSet_eq_fun ((Measure.measurable_coe measurableSet_closedBall).comp
          hlocTHz.measurable) measurable_const
      have hnear_eq : P {ω | reliableLocations (NRF ω) (Metric.closedBall 0 (rT2R net ‖x‖)) = 0} =
          P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
            nearestRelayDist (reliableLocations (NRF ω))} := by
        refine measure_congr ?_
        filter_upwards [hlocRF.ae_isLocallyFiniteMeasure, hlocRF.ae_isIntegerValued] with
          ω' hlf hint
        exact (ofReal_lt_nearestRelayDist_iff hint
          (rT2R_pos net hpos hx).le).symm
      rw [lintegral_congr_ae hae1, lintegral_const_mul _ (measurable_one.indicator hvoid_meas),
        lintegral_indicator_one hvoid_meas,
        ← Measure.voidProb_def, hlocTHz.voidProb_eq measurableSet_closedBall,
        lintegral_congr_ae hae2, lintegral_indicator_one hnear_meas, hnear_eq]
      ring
    · rw [indicator_of_notMem hx, zero_mul]
      have h0 : ∀ ω, E₀.indicator (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
          Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞)
          ((x, z), NTHz ω + Measure.dirac (x, z)) = 0 :=
        fun ω ↦ indicator_of_notMem (fun h : ((x, z), NTHz ω + Measure.dirac (x, z)) ∈ E₀ ↦
          hx h.2.1) _
      simp [h0]
  simp_rw [hinner_p]
  have ha_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      (ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) : ℝ≥0∞) := by
    have hanti : Antitone fun r : ℝ ↦ ENNReal.expNeg (ΛTHz (Metric.closedBall 0 r)) :=
      fun r₁ r₂ h12 ↦ ENNReal.antitone_expNeg
        (measure_mono (Metric.closedBall_subset_closedBall h12))
    exact ENNReal.continuous_coe.measurable.comp (hanti.measurable.comp continuous_norm.measurable)
  have hb_safe_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      P {ω | ENNReal.ofReal (rT2R_safe ‖x‖) <
        nearestRelayDist (reliableLocations (NRF ω))} := by
    have hanti : Antitone fun r : ℝ ↦
        P {ω | ENNReal.ofReal r < nearestRelayDist (reliableLocations (NRF ω))} :=
      fun r₁ r₂ h12 ↦ measure_mono fun ω hω ↦
        (ENNReal.ofReal_le_ofReal h12).trans_lt hω
    exact hanti.measurable.comp (hrT2R_safe_meas.comp continuous_norm.measurable)
  have h_ind_eq : ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
      (fun x ↦ ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
        P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
          nearestRelayDist (reliableLocations (NRF ω))}) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rT2R_safe ‖x‖) <
            nearestRelayDist (reliableLocations (NRF ω))}) :=
    indicator_congr fun x (hx : 0 < ‖x‖) ↦ by simp [rT2R_safe, hx]
  rw [h_ind_eq]
  have hprod_meas : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rT2R_safe ‖x‖) <
            nearestRelayDist (reliableLocations (NRF ω))}) p.1 *
        ({z : ℝ | rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ z}).indicator 1 p.2 := by
    have hset_z : MeasurableSet
        {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2} := by
      simp_rw [THzParams.snr_def]
      have hn : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ :=
        (continuous_norm.comp continuous_fst).measurable
      exact measurableSet_lt measurable_const (by fun_prop)
    have hind_z : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ({z : ℝ | rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ z}).indicator
          (1 : ℝ → ℝ≥0∞) p.2 := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ({z : ℝ | rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ z}).indicator
            (1 : ℝ → ℝ≥0∞) p.2) =
          ({p : EuclideanSpace ℝ (Fin 2) × ℝ |
            rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2}).indicator
            (1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞) := by
        ext ⟨x, z⟩
        by_cases hz : rateThreshold net.thz.bw net.yTh < net.thz.snr ‖x‖ z <;> simp [hz]
      rw [heq]
      exact measurable_one.indicator hset_z
    exact (((ha_meas.mul hb_safe_meas).indicator
      (measurableSet_lt measurable_const continuous_norm.measurable)).comp measurable_fst).mul
      hind_z
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  have hinner_x : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ z, ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rT2R_safe ‖x‖) <
            nearestRelayDist (reliableLocations (NRF ω))}) x *
        ({z : ℝ | rateThreshold net.thz.bw net.yTh < net.thz.snr ‖x‖ z}).indicator 1 z ∂νTHz) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) *
          ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
            nearestRelayDist (reliableLocations (NRF ω))}) x := by
    intro x
    by_cases hx : 0 < ‖x‖
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have hz_meas : MeasurableSet
          {z : ℝ | rateThreshold net.thz.bw net.yTh < net.thz.snr ‖x‖ z} := by
        simp_rw [THzParams.snr_def]
        exact measurableSet_lt measurable_const (by fun_prop)
      rw [lintegral_const_mul _ (measurable_one.indicator hz_meas),
        lintegral_indicator_one hz_meas]
      have hsucc : νTHz {z : ℝ | rateThreshold net.thz.bw net.yTh < net.thz.snr ‖x‖ z} =
          ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) := by
        have h1 := thzFadingMeasure_real_snr_gt_rateThreshold hpos hx
        rw [Measure.real_def] at h1
        rw [← h1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hsafe : rT2R_safe ‖x‖ = rT2R net ‖x‖ := by simp [rT2R_safe, hx]
      rw [hsucc, hsafe]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp
  simp_rw [hinner_x]
  have hc_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (thzLinkSuccessProb net ‖x‖)) =
        fun x ↦ ENNReal.ofReal (Real.regularizedUpperGamma net.thz.mu
          (net.thz.mu * (rateThreshold net.thz.bw net.yTh * ‖x‖ ^ 2 * net.thz.noise /
            (net.thz.eps * net.thz.gain * net.thz.gamma *
              Real.exp (-net.thz.beta * ‖x‖))) ^ (net.thz.alpha / 2))) := by
      ext x; rw [thzLinkSuccessProb_def]
    rw [heq]
    have hcont_g : Continuous (Real.regularizedUpperGamma net.thz.mu) :=
      Real.continuous_regularizedUpperGamma net.thz.mu
    have hn : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ := continuous_norm.measurable
    exact ENNReal.measurable_ofReal.comp (hcont_g.measurable.comp (by fun_prop))
  have h_final_eq : ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
      (fun x ↦ ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) *
        ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
        P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
          nearestRelayDist (reliableLocations (NRF ω))}) =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
        (fun x ↦ ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) *
          ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
          P {ω | ENNReal.ofReal (rT2R_safe ‖x‖) <
            nearestRelayDist (reliableLocations (NRF ω))}) :=
    indicator_congr fun x (hx : 0 < ‖x‖) ↦ by simp [rT2R_safe, hx]
  have h_final_meas : Measurable (({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
      (fun x ↦ ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) *
        ENNReal.expNeg (ΛTHz (Metric.closedBall 0 ‖x‖)) *
        P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
          nearestRelayDist (reliableLocations (NRF ω))})) := by
    rw [h_final_eq]
    exact ((hc_meas.mul ha_meas).mul hb_safe_meas).indicator
      (measurableSet_lt measurable_const continuous_norm.measurable)
  have hdens_meas : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (thzThinnedDensity net x) := by
    have hcont : Continuous (thzThinnedDensity net) := by
      have heq : thzThinnedDensity net = fun x ↦ net.thz.density *
          Real.regularizedUpperGamma net.thz.mu
            (net.thz.mu * (rateThreshold net.thz.bw net.yTh * dist x (sourceLoc net.rSD) ^ 2 *
              Real.exp (net.thz.beta * dist x (sourceLoc net.rSD)) * net.thz.noise /
              (net.thz.eps * net.thz.gain * net.thz.gamma)) ^ (net.thz.alpha / 2)) := by
        ext x; exact thzThinnedDensity_def _ _
      have hcont_g : Continuous (Real.regularizedUpperGamma net.thz.mu) :=
        Real.continuous_regularizedUpperGamma net.thz.mu
      have hα2 : 0 ≤ net.thz.alpha / 2 := by
        rw [HybridRelayNetwork.positive_iff, THzParams.positive_iff] at hpos
        linarith
      rw [heq]; fun_prop
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  change ∫⁻ x, _ ∂thzThinnedIntensityOn net S = _
  rw [thzThinnedIntensityOn_def, ← lintegral_indicator hS,
    lintegral_withDensity_eq_lintegral_mul _ hdens_meas (h_final_meas.indicator hS),
    ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx, ΛTHz, thzThinnedIntensityOn_def, NRF]

end Papers.arxiv_2303_10021
