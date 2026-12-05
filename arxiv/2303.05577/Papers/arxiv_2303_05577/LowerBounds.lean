module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Pourghorban, Dipankar Maity, "Target
   Defense against Periodically Arriving Intruders", arXiv:2303.05577v1,
   https://arxiv.org/abs/2303.05577v1. Original paper copyright (c) 2023 Arman Pourghorban and
   Dipankar Maity, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2303_05577.OrbitModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Capture Fraction Lower Bound (`lem:lowerBound`) and Non-Vacuity Witnesses

Formalization of Lemma `lem:lowerBound` (`eq:cn` and `centerlowbound`) from Section V
(`sec:Lowebound`) of Pourghorban and Maity (`arXiv:2303.05577`), together with joint non-vacuity
witnesses on the Section VI simulation parameters `stdSimParams`.

## Main declarations

* `firstEngagementTime`, `firstCaptureTimeFull`, `captureDurationExact_ge`,
  `captureDurationExact_le`: first-intruder engagement/capture times and full-information
  capture duration bounds (`main.tex`, lines 489, 815, 822).
* `arrivalCount`, `arrivalRemainder`, `asymptoticLowerBound`: arrival counter `⌊t / T⌋`,
  fractional remainder `ε ∈ [0, T)`, and asymptotic bound `c_∞ = T(1 - ν)/(ρ_A + (1 - ν)τ_avg)`
  (`centerlowbound`, `main.tex`, lines 767, 825, 835).
* `timeSeq_le_upper`, `captureFraction_eq_cn_lower`, `captureFraction_eventually_gt`,
  `asymptoticLowerBound_le_liminf`, `asymptoticLowerBound_le_liminf_of_captureDuration`: finite-`n`
  Jensen expectation lower bound (`eq:cn`) and asymptotic `liminf` lower bound (`lem:lowerBound`,
  `main.tex`, lines 764–858).
* `stdSimParams_quantities`, `largeRhoTParams_standing_and_ellSteps_zero`,
  `stdSimParams_joint_markov_and_lowerBound_witness`: concrete non-vacuity and boundary witnesses.

## Source correspondence

* `main.tex`, Section V (`sec:Lowebound`, Lemma `lem:lowerBound`,
  `centerlowbound`, `eq:cn`, lines 764–865) and Section VI (`stdSimParams`, line 960).

## Formalization notes

* Section V (`main.tex`, line 822) substitutes `T_1 = ρ_T / ν - ρ_A / (1 + ν)` (first engagement
  time) instead of first capture time `ρ_T / ν + 2γ ρ_A` (`main.tex`, line 489). Both
  `captureFraction_eq_cn_lower` and `asymptoticLowerBound_le_liminf` are proved parameterized over
  arbitrary `T_1 : ℝ`, covering both values. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_05577

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

public section

private lemma prob_univ_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  rw [measureReal_def, measure_univ, ENNReal.toReal_one]

/-- First-intruder engagement start time `ρ_T / ν - ρ_A / (1 + ν)` (`main.tex`, line 822). -/
noncomputable def firstEngagementTime (p : GameParams) : ℝ := p.rhoT / p.nu - p.rhoA / (1 + p.nu)

theorem firstEngagementTime_def (p : GameParams) :
    firstEngagementTime p = p.rhoT / p.nu - p.rhoA / (1 + p.nu) := by rfl

/-- First-intruder total capture time `ρ_T / ν + 2γ ρ_A` (`main.tex`, line 489). -/
noncomputable def firstCaptureTimeFull (p : GameParams) : ℝ := p.rhoT / p.nu + 2 * p.gamma * p.rhoA

theorem firstCaptureTimeFull_def (p : GameParams) :
    firstCaptureTimeFull p = p.rhoT / p.nu + 2 * p.gamma * p.rhoA := by rfl

theorem firstEngagementTime_add_maxCaptureDuration (p : GameParams) :
    firstEngagementTime p + p.rhoA / (1 - p.nu) = firstCaptureTimeFull p := by
  rw [firstEngagementTime_def, firstCaptureTimeFull_def, p.two_gamma_eq]
  have h0 : p.nu ≠ 0 := p.nu_pos.ne'
  have h1 : 1 + p.nu ≠ 0 := p.one_add_nu_pos.ne'
  have h2 : 1 - p.nu ≠ 0 := p.one_sub_nu_pos.ne'
  have h3 : 1 - p.nu ^ 2 ≠ 0 := p.one_sub_nu_sq_pos.ne'
  field_simp [h0, h1, h2, h3]; ring

theorem firstEngagementTime_pos {p : GameParams} (h : p.StandingAssumptions) :
    0 < firstEngagementTime p := by
  rw [firstEngagementTime_def]
  have h1 : (1 + 2 * p.gamma) * p.rhoA ≤ p.rhoT := h.one_add_two_gamma_mul_rhoA_le
  have hlt1 : p.rhoA / (1 + p.nu) < p.rhoA / p.nu :=
    div_lt_div_of_pos_left p.rhoA_pos p.nu_pos (by linarith [p.nu_pos])
  have hg : 0 < 2 * p.gamma * p.rhoA := mul_pos (mul_pos two_pos p.gamma_pos) p.rhoA_pos
  have hlt2 : p.rhoA / p.nu < p.rhoT / p.nu := div_lt_div_of_pos_right (by linarith) p.nu_pos
  linarith

theorem captureDurationExact_ge (p : GameParams) (θEng θC : ℝ) :
    p.rhoA / (1 + p.nu) ≤ p.captureDurationExact θEng θC := by
  rw [p.captureDurationExact_def]
  have hsqrt : 1 - p.nu ≤ Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC)) := by
    calc 1 - p.nu = Real.sqrt ((1 - p.nu) ^ 2) := (Real.sqrt_sq p.one_sub_nu_pos.le).symm
      _ ≤ Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC)) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one (θEng - θC), p.nu_pos])
  have hmul := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg p.alpha_pos.le p.rhoA_pos.le)
  have heq : p.alpha * p.rhoA * (1 - p.nu) = p.rhoA / (1 + p.nu) := by
    calc p.alpha * p.rhoA * (1 - p.nu) = (p.alpha * (1 - p.nu)) * p.rhoA := by ring
      _ = (1 + p.nu)⁻¹ * p.rhoA := by rw [p.alpha_mul_one_sub_nu]
      _ = p.rhoA / (1 + p.nu) := by ring
  linarith

theorem captureDurationExact_le (p : GameParams) (θEng θC : ℝ) :
    p.captureDurationExact θEng θC ≤ p.rhoA / (1 - p.nu) := by
  rw [p.captureDurationExact_def]
  have hsqrt : Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC)) ≤ 1 + p.nu := by
    calc Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC))
        ≤ Real.sqrt ((1 + p.nu) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_cos (θEng - θC), p.nu_pos])
      _ = 1 + p.nu := Real.sqrt_sq p.one_add_nu_pos.le
  have hmul := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg p.alpha_pos.le p.rhoA_pos.le)
  have heq : p.alpha * p.rhoA * (1 + p.nu) = p.rhoA / (1 - p.nu) := by
    calc p.alpha * p.rhoA * (1 + p.nu) = (p.alpha * (1 + p.nu)) * p.rhoA := by ring
      _ = (1 - p.nu)⁻¹ * p.rhoA := by rw [p.alpha_mul_one_add_nu]
      _ = p.rhoA / (1 - p.nu) := by ring
  linarith

/-- Number of arrived intruders `⌊t / T⌋` (as a real) by elapsed time `t` (`main.tex`, line 825). -/
noncomputable def arrivalCount (p : GameParams) (t : ℝ) : ℝ := (⌊t / p.T⌋ : ℝ)

theorem arrivalCount_def (p : GameParams) (t : ℝ) : arrivalCount p t = (⌊t / p.T⌋ : ℝ) := by rfl

/-- Fractional remainder `ε = t - T ⌊t / T⌋ ∈ [0, T)` (`main.tex`, line 835). -/
noncomputable def arrivalRemainder (p : GameParams) (t : ℝ) : ℝ := t - p.T * arrivalCount p t

theorem arrivalRemainder_def (p : GameParams) (t : ℝ) :
    arrivalRemainder p t = t - p.T * arrivalCount p t := by rfl

lemma arrivalRemainder_nonneg (p : GameParams) (t : ℝ) : 0 ≤ arrivalRemainder p t := by
  rw [arrivalRemainder_def, arrivalCount_def]
  have hmul : p.T * (⌊t / p.T⌋ : ℝ) ≤ t := by
    rw [mul_comm]; exact (le_div_iff₀ p.T_pos).mp (Int.floor_le (t / p.T))
  linarith

lemma arrivalRemainder_lt (p : GameParams) (t : ℝ) : arrivalRemainder p t < p.T := by
  rw [arrivalRemainder_def, arrivalCount_def]
  have hmul : t < ((⌊t / p.T⌋ : ℝ) + 1) * p.T :=
    (div_lt_iff₀ p.T_pos).mp (Int.lt_floor_add_one (t / p.T))
  linarith

lemma arrivalCount_eq_sub_div (p : GameParams) (t : ℝ) :
    arrivalCount p t = (t - arrivalRemainder p t) / p.T := by
  rw [arrivalRemainder_def]; field_simp [p.T_pos.ne']; ring

lemma one_le_arrivalCount_of_le {p : GameParams} {t : ℝ} (ht : p.T ≤ t) :
    1 ≤ arrivalCount p t := by
  rw [arrivalCount_def]
  exact_mod_cast
    (Int.le_floor.mpr (by simpa using (one_le_div p.T_pos).mpr ht) : (1 : ℤ) ≤ ⌊t / p.T⌋)

/-- Asymptotic capture-fraction lower bound `c_∞ = T (1 - ν) / (ρ_A + (1 - ν) τ_avg)`
(`centerlowbound`, `main.tex`, line 767). -/
noncomputable def asymptoticLowerBound (p : GameParams) (tauAvgVal : ℝ) : ℝ :=
  p.T * (1 - p.nu) / (p.rhoA + (1 - p.nu) * tauAvgVal)

theorem asymptoticLowerBound_def (p : GameParams) (tauAvgVal : ℝ) :
    asymptoticLowerBound p tauAvgVal =
      p.T * (1 - p.nu) / (p.rhoA + (1 - p.nu) * tauAvgVal) := by rfl

theorem asymptoticLowerBound_pos {p : GameParams} {tauAvgVal : ℝ} (htau : 0 ≤ tauAvgVal) :
    0 < asymptoticLowerBound p tauAvgVal := by
  rw [asymptoticLowerBound_def]
  have hden : 0 < p.rhoA + (1 - p.nu) * tauAvgVal := by
    have hmul : 0 ≤ (1 - p.nu) * tauAvgVal := mul_nonneg p.one_sub_nu_pos.le htau
    linarith [p.rhoA_pos]
  exact div_pos (mul_pos p.T_pos p.one_sub_nu_pos) hden

/-- Deterministic recursive upper bound on the `(n + 1)`-th capture time `T_{n+1}` (`main.tex`,
line 818). -/
theorem timeSeq_le_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : GameParams}
    {T1 : ℝ} {tauEng tauCap Tseq : ℕ → Ω → ℝ}
    (hT0 : ∀ᵐ ω ∂μ, Tseq 0 ω = T1)
    (hTstep : ∀ n, ∀ᵐ ω ∂μ, Tseq (n + 1) ω = Tseq n ω + tauEng (n + 1) ω + tauCap (n + 1) ω)
    (hcap_ub : ∀ k, ∀ᵐ ω ∂μ, tauCap k ω ≤ p.rhoA / (1 - p.nu)) (n : ℕ) :
    ∀ᵐ ω ∂μ, Tseq n ω ≤
      T1 + (n : ℝ) * (p.rhoA / (1 - p.nu)) + ∑ i ∈ Finset.Icc 1 n, tauEng i ω := by
  induction n with
  | zero => filter_upwards [hT0] with ω hω; simp [hω]
  | succ k ih =>
    filter_upwards [ih, hTstep k, hcap_ub (k + 1)] with ω hω_ih hω_step hω_cap
    rw [hω_step, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]; push_cast; linarith

private lemma integrable_timeSeq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T1 : ℝ} {tauEng tauCap Tseq : ℕ → Ω → ℝ}
    (hT0 : ∀ᵐ ω ∂μ, Tseq 0 ω = T1)
    (hTstep : ∀ n, ∀ᵐ ω ∂μ, Tseq (n + 1) ω = Tseq n ω + tauEng (n + 1) ω + tauCap (n + 1) ω)
    (heng_int : ∀ k, Integrable (tauEng k) μ)
    (hcap_int : ∀ k, Integrable (tauCap k) μ) (n : ℕ) : Integrable (Tseq n) μ := by
  induction n with
  | zero => exact (integrable_const T1).congr (hT0.mono fun _ h ↦ h.symm)
  | succ k ih =>
    exact ((ih.add (heng_int (k + 1))).add (hcap_int (k + 1))).congr
      ((hTstep k).mono fun _ h ↦ h.symm)

private lemma aemeasurable_arrivalCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : GameParams} {f : Ω → ℝ} (hf : AEMeasurable f μ) :
    AEMeasurable (fun ω ↦ arrivalCount p (f ω)) μ := by
  rw [show (fun ω ↦ arrivalCount p (f ω)) = fun ω ↦ ((⌊f ω / p.T⌋ : ℤ) : ℝ) from
    funext fun ω ↦ arrivalCount_def p (f ω)]
  exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp_aemeasurable
    (Int.measurable_floor.comp_aemeasurable (hf.div_const p.T))

private lemma integrable_arrivalRemainder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : GameParams} {f : Ω → ℝ} (hf_int : Integrable f μ) :
    Integrable (fun ω ↦ arrivalRemainder p (f ω)) μ := by
  have hmeas : AEMeasurable (fun ω ↦ arrivalRemainder p (f ω)) μ := by
    rw [show (fun ω ↦ arrivalRemainder p (f ω)) = fun ω ↦ f ω - p.T * arrivalCount p (f ω) from
      funext fun ω ↦ arrivalRemainder_def p (f ω)]
    exact hf_int.aemeasurable.sub ((aemeasurable_arrivalCount hf_int.aemeasurable).const_mul p.T)
  exact Integrable.of_mem_Icc 0 p.T hmeas
    (Eventually.of_forall fun ω ↦
      ⟨arrivalRemainder_nonneg p (f ω), (arrivalRemainder_lt p (f ω)).le⟩)

/-- **Lemma `lem:lowerBound` (finite-`n` expectation bound, `eq:cn`, `main.tex`, lines 838–839)**:
via Jensen's inequality for `x ↦ ((n : ℝ) + 1) * x⁻¹` on `[1, ∞)`. -/
theorem captureFraction_eq_cn_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : GameParams} {T1 tauAvgVal : ℝ}
    {tauEng tauCap Tseq : ℕ → Ω → ℝ} (n : ℕ)
    (hT0 : ∀ᵐ ω ∂μ, Tseq 0 ω = T1)
    (hTstep : ∀ k, ∀ᵐ ω ∂μ, Tseq (k + 1) ω = Tseq k ω + tauEng (k + 1) ω + tauCap (k + 1) ω)
    (hcap_ub : ∀ k, ∀ᵐ ω ∂μ, tauCap k ω ≤ p.rhoA / (1 - p.nu))
    (heng_int : ∀ k, Integrable (tauEng k) μ)
    (hcap_int : ∀ k, Integrable (tauCap k) μ)
    (heng_avg : ∀ k, 1 ≤ k → ∫ ω, tauEng k ω ∂μ ≤ tauAvgVal)
    (hT_ge : ∀ᵐ ω ∂μ, p.T ≤ Tseq n ω) :
    ((n : ℝ) + 1) /
        ((T1 + (n : ℝ) * (p.rhoA / (1 - p.nu)) +
            ∑ i ∈ Finset.Icc 1 n, ∫ ω, tauEng i ω ∂μ -
              ∫ ω, arrivalRemainder p (Tseq n ω) ∂μ) / p.T) ≤
      ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ ∧
    ((n : ℝ) + 1) /
        (T1 / p.T + ((n : ℝ) / p.T) * (p.rhoA / (1 - p.nu)) +
            ((n : ℝ) / p.T) * tauAvgVal -
              (∫ ω, arrivalRemainder p (Tseq n ω) ∂μ) / p.T) ≤
      ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ := by
  have hT_int := integrable_timeSeq hT0 hTstep heng_int hcap_int n
  have heps_int := integrable_arrivalRemainder (p := p) hT_int
  let U : Ω → ℝ := fun ω ↦
    T1 + (n : ℝ) * (p.rhoA / (1 - p.nu)) + ∑ i ∈ Finset.Icc 1 n, tauEng i ω
  let D : Ω → ℝ := fun ω ↦ (U ω - arrivalRemainder p (Tseq n ω)) / p.T
  have hU_int : Integrable U μ :=
    (integrable_const _).add (MeasureTheory.integrable_finsetSum _ fun i _ ↦ heng_int i)
  have hD_int : Integrable D μ := (hU_int.sub heps_int).div_const p.T
  have hN_ge : ∀ᵐ ω ∂μ, 1 ≤ arrivalCount p (Tseq n ω) :=
    hT_ge.mono fun _ hω ↦ one_le_arrivalCount_of_le hω
  have hN_le_D : ∀ᵐ ω ∂μ, arrivalCount p (Tseq n ω) ≤ D ω := by
    filter_upwards [timeSeq_le_upper hT0 hTstep hcap_ub n] with ω hω
    rw [arrivalCount_eq_sub_div]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hω _) p.T_pos.le
  have hD_ge_one : ∀ᵐ ω ∂μ, 1 ≤ D ω := hN_ge.mp (hN_le_D.mono fun _ h2 h1 ↦ h1.trans h2)
  have hfrac_int : Integrable (fun ω ↦ ((n : ℝ) + 1) / arrivalCount p (Tseq n ω)) μ := by
    refine Integrable.of_mem_Icc 0 ((n : ℝ) + 1)
      (aemeasurable_const.div (aemeasurable_arrivalCount hT_int.aemeasurable)) ?_
    filter_upwards [hN_ge] with ω hω
    have hpos : 0 < arrivalCount p (Tseq n ω) := lt_of_lt_of_le zero_lt_one hω
    exact ⟨div_nonneg (by positivity) hpos.le,
      (div_le_iff₀ hpos).mpr (le_mul_of_one_le_right (by positivity) hω)⟩
  have hgD_int : Integrable (fun ω ↦ ((n : ℝ) + 1) * (D ω)⁻¹) μ := by
    refine Integrable.of_mem_Icc 0 ((n : ℝ) + 1)
      (aemeasurable_const.mul hD_int.aemeasurable.inv) ?_
    filter_upwards [hD_ge_one] with ω hω
    have hpos : 0 < D ω := lt_of_lt_of_le zero_lt_one hω
    exact ⟨mul_nonneg (by positivity) (inv_nonneg.mpr hpos.le), by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hpos).mpr (le_mul_of_one_le_right (by positivity) hω)⟩
  have hD_int_ge_one : 1 ≤ ∫ ω, D ω ∂μ := by
    simpa [MeasureTheory.integral_const, prob_univ_real] using
      MeasureTheory.integral_mono_ae (integrable_const 1) hD_int hD_ge_one
  have hjensen : ((n : ℝ) + 1) * (∫ ω, D ω ∂μ)⁻¹ ≤ ∫ ω, ((n : ℝ) + 1) * (D ω)⁻¹ ∂μ := by
    set m := ∫ ω, D ω ∂μ with hm_def
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hD_int_ge_one
    let L : Ω → ℝ := fun ω ↦ (m⁻¹ - (D ω - m) / m ^ 2) * ((n : ℝ) + 1)
    have hDm_int : Integrable (fun ω ↦ D ω - m) μ := hD_int.sub (integrable_const m)
    have hL_int : Integrable L μ :=
      ((integrable_const m⁻¹).sub (hDm_int.div_const (m ^ 2))).mul_const ((n : ℝ) + 1)
    have hL_le : ∀ᵐ ω ∂μ, L ω ≤ ((n : ℝ) + 1) * (D ω)⁻¹ := by
      filter_upwards [hD_ge_one] with ω hω
      have hD_pos : 0 < D ω := lt_of_lt_of_le zero_lt_one hω
      dsimp only [L]
      rw [mul_comm _ ((n : ℝ) + 1)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sub_nonneg]
      have hsq : (D ω)⁻¹ - (m⁻¹ - (D ω - m) / m ^ 2) = (D ω - m) ^ 2 / (D ω * m ^ 2) := by
        field_simp [hD_pos.ne', hm_pos.ne']
        ring
      rw [hsq]
      positivity
    have hL_int_eq : ∫ ω, L ω ∂μ = ((n : ℝ) + 1) * m⁻¹ := by
      simp only [L]
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub (integrable_const m⁻¹) (hDm_int.div_const (m ^ 2)),
        MeasureTheory.integral_const, prob_univ_real, one_smul,
        MeasureTheory.integral_div,
        MeasureTheory.integral_sub hD_int (integrable_const m),
        MeasureTheory.integral_const, prob_univ_real, one_smul,
        ← hm_def, sub_self, zero_div, sub_zero, mul_comm]
    rw [← hL_int_eq]
    exact MeasureTheory.integral_mono_ae hL_int hgD_int hL_le
  have hmono_int :
      ∫ ω, ((n : ℝ) + 1) * (D ω)⁻¹ ∂μ ≤ ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ := by
    refine MeasureTheory.integral_mono_ae hgD_int hfrac_int ?_
    filter_upwards [hN_ge, hN_le_D] with ω hN1 hND
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (lt_of_lt_of_le zero_lt_one hN1) hND
  have hD_int_eq : ∫ ω, D ω ∂μ =
      (T1 + (n : ℝ) * (p.rhoA / (1 - p.nu)) + ∑ i ∈ Finset.Icc 1 n, ∫ ω, tauEng i ω ∂μ -
        ∫ ω, arrivalRemainder p (Tseq n ω) ∂μ) / p.T := by
    have hU_int_eq : ∫ ω, U ω ∂μ =
        T1 + (n : ℝ) * (p.rhoA / (1 - p.nu)) + ∑ i ∈ Finset.Icc 1 n, ∫ ω, tauEng i ω ∂μ := by
      simp only [U]
      rw [MeasureTheory.integral_add (integrable_const _)
          (MeasureTheory.integrable_finsetSum _ fun i _ ↦ heng_int i),
        MeasureTheory.integral_const, prob_univ_real, one_smul,
        MeasureTheory.integral_finsetSum _ fun i _ ↦ heng_int i]
    simp only [D]
    rw [MeasureTheory.integral_div, MeasureTheory.integral_sub hU_int heps_int, hU_int_eq]
  have hfirst : ((n : ℝ) + 1) /
      ((T1 + (n : ℝ) * (p.rhoA / (1 - p.nu)) + ∑ i ∈ Finset.Icc 1 n, ∫ ω, tauEng i ω ∂μ -
        ∫ ω, arrivalRemainder p (Tseq n ω) ∂μ) / p.T) ≤
      ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ := by
    rw [← hD_int_eq, div_eq_mul_inv]; exact hjensen.trans hmono_int
  have hsum_avg : ∑ i ∈ Finset.Icc 1 n, ∫ ω, tauEng i ω ∂μ ≤ (n : ℝ) * tauAvgVal := by
    calc ∑ i ∈ Finset.Icc 1 n, ∫ ω, tauEng i ω ∂μ
        ≤ ∑ _ ∈ Finset.Icc 1 n, tauAvgVal :=
          Finset.sum_le_sum fun i hi ↦ heng_avg i (Finset.mem_Icc.mp hi).1
      _ = (n : ℝ) * tauAvgVal := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hden_le : ∫ ω, D ω ∂μ ≤
      T1 / p.T + ((n : ℝ) / p.T) * (p.rhoA / (1 - p.nu)) + ((n : ℝ) / p.T) * tauAvgVal -
        (∫ ω, arrivalRemainder p (Tseq n ω) ∂μ) / p.T := by
    rw [hD_int_eq]
    have hnum_le : T1 + (n : ℝ) * (p.rhoA / (1 - p.nu)) +
          ∑ i ∈ Finset.Icc 1 n, ∫ ω, tauEng i ω ∂μ - ∫ ω, arrivalRemainder p (Tseq n ω) ∂μ ≤
        T1 + (n : ℝ) * (p.rhoA / (1 - p.nu)) + (n : ℝ) * tauAvgVal -
          ∫ ω, arrivalRemainder p (Tseq n ω) ∂μ := by linarith [hsum_avg]
    exact (div_le_div_of_nonneg_right hnum_le p.T_pos.le).trans_eq (by ring)
  refine ⟨hfirst, (div_le_div_of_nonneg_left (by positivity)
    (lt_of_lt_of_le zero_lt_one hD_int_ge_one) hden_le).trans ?_⟩
  rw [hD_int_eq]; exact hfirst

private lemma tendsto_lower_seq {p : GameParams} {T1 tauAvgVal : ℝ} (htau : 0 ≤ tauAvgVal)
    (epsMean : ℕ → ℝ) (heps : ∀ n, epsMean n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) /
        (T1 / p.T + ((n : ℝ) / p.T) * (p.rhoA / (1 - p.nu)) +
          ((n : ℝ) / p.T) * tauAvgVal - epsMean n))
      atTop (𝓝 (asymptoticLowerBound p tauAvgVal)) := by
  let c0 : ℝ := p.rhoA / (p.T * (1 - p.nu)) + tauAvgVal / p.T
  have hc0_pos : 0 < c0 := by
    have h1 : 0 < p.rhoA / (p.T * (1 - p.nu)) :=
      div_pos p.rhoA_pos (mul_pos p.T_pos p.one_sub_nu_pos)
    have h2 : 0 ≤ tauAvgVal / p.T := div_nonneg htau p.T_pos.le
    linarith
  have hc_eq : asymptoticLowerBound p tauAvgVal = c0⁻¹ := by
    rw [asymptoticLowerBound_def]
    have hden : p.rhoA + (1 - p.nu) * tauAvgVal ≠ 0 := by
      have hm : 0 ≤ (1 - p.nu) * tauAvgVal := mul_nonneg p.one_sub_nu_pos.le htau
      linarith [p.rhoA_pos]
    simp only [c0]; field_simp [p.T_pos.ne', p.one_sub_nu_pos.ne', hden]
  have hinv_n : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hrem_zero : Tendsto (fun n : ℕ ↦ (T1 / p.T - epsMean n) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    let M : ℝ := |T1 / p.T| + 1
    have hbound : ∀ n : ℕ, ‖(T1 / p.T - epsMean n) / ((n : ℝ) + 1)‖ ≤ M * ((n : ℝ) + 1)⁻¹ := by
      intro n; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos.le)
      have habs : |epsMean n| ≤ 1 := abs_le.mpr ⟨by linarith [(heps n).1], (heps n).2⟩
      exact (abs_sub _ _).trans (by linarith)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.mul hinv_n) (fun _ ↦ norm_nonneg _) hbound
  have hden_tend : Tendsto (fun n : ℕ ↦
      (T1 / p.T - epsMean n) / ((n : ℝ) + 1) + ((n : ℝ) / ((n : ℝ) + 1)) * c0)
      atTop (𝓝 c0) := by
    simpa using hrem_zero.add ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul tendsto_const_nhds)
  rw [hc_eq]
  refine (hden_tend.inv₀ hc0_pos.ne').congr' (Eventually.of_forall fun n ↦ ?_)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [c0]; field_simp [hn, p.T_pos.ne', p.one_sub_nu_pos.ne']; ring

private lemma arrivalRemainder_mean_div_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : GameParams} {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ ω, arrivalRemainder p (f ω) ∂μ) / p.T ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ∫ ω, arrivalRemainder p (f ω) ∂μ :=
    MeasureTheory.integral_nonneg fun ω ↦ arrivalRemainder_nonneg p (f ω)
  have hT : ∫ ω, arrivalRemainder p (f ω) ∂μ ≤ p.T := by
    calc ∫ ω, arrivalRemainder p (f ω) ∂μ
        ≤ ∫ _ : Ω, p.T ∂μ :=
          MeasureTheory.integral_mono (integrable_arrivalRemainder hf) (integrable_const p.T)
            fun ω ↦ (arrivalRemainder_lt p (f ω)).le
      _ = p.T := by simp [MeasureTheory.integral_const]
  exact ⟨div_nonneg h0 p.T_pos.le, (div_le_one p.T_pos).mpr hT⟩

/-- Unconditional asymptotic lower bound (`centerlowbound`): every value strictly below `c_∞` is
eventually exceeded by the expected capture fraction `c_{n+1}` whenever `p.T ≤ T_seq n` a.e. -/
theorem captureFraction_eventually_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : GameParams} {T1 tauAvgVal : ℝ}
    {tauEng tauCap Tseq : ℕ → Ω → ℝ} (htau : 0 ≤ tauAvgVal)
    (hT0 : ∀ᵐ ω ∂μ, Tseq 0 ω = T1)
    (hTstep : ∀ k, ∀ᵐ ω ∂μ, Tseq (k + 1) ω = Tseq k ω + tauEng (k + 1) ω + tauCap (k + 1) ω)
    (hcap_ub : ∀ k, ∀ᵐ ω ∂μ, tauCap k ω ≤ p.rhoA / (1 - p.nu))
    (heng_int : ∀ k, Integrable (tauEng k) μ) (hcap_int : ∀ k, Integrable (tauCap k) μ)
    (heng_avg : ∀ k, 1 ≤ k → ∫ ω, tauEng k ω ∂μ ≤ tauAvgVal)
    (hT_ge_ev : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂μ, p.T ≤ Tseq n ω)
    {δ : ℝ} (hδ : δ < asymptoticLowerBound p tauAvgVal) :
    ∀ᶠ n : ℕ in atTop, δ < ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ := by
  let epsMean : ℕ → ℝ := fun n ↦ (∫ ω, arrivalRemainder p (Tseq n ω) ∂μ) / p.T
  have heps_mem : ∀ n, epsMean n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    arrivalRemainder_mean_div_mem_Icc (integrable_timeSeq hT0 hTstep heng_int hcap_int n)
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) /
    (T1 / p.T + ((n : ℝ) / p.T) * (p.rhoA / (1 - p.nu)) + ((n : ℝ) / p.T) * tauAvgVal -
      epsMean n)
  have hb_gt : ∀ᶠ n in atTop, δ < b n :=
    (tendsto_lower_seq (p := p) (T1 := T1) htau epsMean heps_mem) (Ioi_mem_nhds hδ)
  filter_upwards [hb_gt, hT_ge_ev] with n hbn hTn
  exact hbn.trans_le
    (captureFraction_eq_cn_lower n hT0 hTstep hcap_ub heng_int hcap_int heng_avg hTn).2

/-- **Lemma `lem:lowerBound` (`centerlowbound`, `main.tex`, line 767)**: when `τ_cap` has a
uniform positive lower bound `c_cap > 0`, `c_∞ ≤ Filter.liminf c_{n+1} atTop`. -/
theorem asymptoticLowerBound_le_liminf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : GameParams} {T1 tauAvgVal cCap : ℝ}
    {tauEng tauCap Tseq : ℕ → Ω → ℝ} (htau : 0 ≤ tauAvgVal) (hcCap : 0 < cCap)
    (hT0 : ∀ᵐ ω ∂μ, Tseq 0 ω = T1)
    (hTstep : ∀ k, ∀ᵐ ω ∂μ, Tseq (k + 1) ω = Tseq k ω + tauEng (k + 1) ω + tauCap (k + 1) ω)
    (heng_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ tauEng k ω)
    (hcap_lb : ∀ k, ∀ᵐ ω ∂μ, cCap ≤ tauCap k ω)
    (hcap_ub : ∀ k, ∀ᵐ ω ∂μ, tauCap k ω ≤ p.rhoA / (1 - p.nu))
    (heng_int : ∀ k, Integrable (tauEng k) μ) (hcap_int : ∀ k, Integrable (tauCap k) μ)
    (heng_avg : ∀ k, 1 ≤ k → ∫ ω, tauEng k ω ∂μ ≤ tauAvgVal) :
    asymptoticLowerBound p tauAvgVal ≤
      Filter.liminf (fun n : ℕ ↦ ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ)
        Filter.atTop := by
  have hT_lb : ∀ n : ℕ, ∀ᵐ ω ∂μ, T1 + (n : ℝ) * cCap ≤ Tseq n ω := fun n ↦ by
    induction n with
    | zero => filter_upwards [hT0] with ω hω; simp [hω]
    | succ k ih =>
      filter_upwards [ih, hTstep k, heng_nn (k + 1), hcap_lb (k + 1)] with ω h1 h2 h3 h4
      rw [h2]; push_cast; linarith
  have hT_ge_ev : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂μ, p.T ≤ Tseq n ω := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((p.T - T1) / cCap)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ hT_lb n |>.mono fun _ hω ↦ ?_⟩
    have hmul := (div_lt_iff₀ hcCap).mp (hN.trans_le (Nat.cast_le.mpr hn)); linarith
  have hN_lb_ev : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ ω ∂μ, ((n : ℝ) * cCap / (2 * p.T)) ≤ arrivalCount p (Tseq n ω) ∧
        0 < ((n : ℝ) * cCap / (2 * p.T)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * p.T / cCap) (4 * (-T1) / cCap))
    refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hT_lb n |>.mono fun ω hω ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have h1m : 4 * p.T < (n : ℝ) * cCap :=
      (div_lt_iff₀ hcCap).mp ((le_max_left _ _).trans_lt (hN.trans_le hNn))
    have h2m : 4 * (-T1) < (n : ℝ) * cCap :=
      (div_lt_iff₀ hcCap).mp ((le_max_right _ _).trans_lt (hN.trans_le hNn))
    have hT_ge_half : (n : ℝ) * cCap / 2 + p.T ≤ T1 + (n : ℝ) * cCap := by linarith
    have hdiv : ((n : ℝ) * cCap / (2 * p.T)) ≤ Tseq n ω / p.T - 1 := by
      rw [le_sub_iff_add_le, show (n : ℝ) * cCap / (2 * p.T) + 1 =
          ((n : ℝ) * cCap / 2 + p.T) / p.T by field_simp [p.T_pos.ne']]
      exact div_le_div_of_nonneg_right (hT_ge_half.trans hω) p.T_pos.le
    exact ⟨by rw [arrivalCount_def]; exact (hdiv.trans_lt (Int.sub_one_lt_floor _)).le,
      div_pos (mul_pos hn_pos hcCap) (mul_pos two_pos p.T_pos)⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ) := by
    refine IsBoundedUnder.isCoboundedUnder_ge ⟨4 * p.T / cCap, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hN_lb_ev
    refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hω_lb := hN n ((le_max_left N 1).trans hn)
    have hT_int := integrable_timeSeq hT0 hTstep heng_int hcap_int n
    have hfrac_int : Integrable (fun ω ↦ ((n : ℝ) + 1) / arrivalCount p (Tseq n ω)) μ := by
      refine Integrable.of_mem_Icc 0 (((n : ℝ) + 1) / ((n : ℝ) * cCap / (2 * p.T)))
        (aemeasurable_const.div (aemeasurable_arrivalCount hT_int.aemeasurable)) ?_
      filter_upwards [hω_lb] with ω ⟨h1, h2⟩
      exact ⟨div_nonneg (by positivity) (h2.trans_le h1).le,
        div_le_div_of_nonneg_left (by positivity) h2 h1⟩
    have hmono : ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ ≤
        ((n : ℝ) + 1) / ((n : ℝ) * cCap / (2 * p.T)) := by
      simpa [MeasureTheory.integral_const] using
        MeasureTheory.integral_mono_ae hfrac_int (integrable_const _)
          (hω_lb.mono fun _ ⟨h1, h2⟩ ↦ div_le_div_of_nonneg_left (by positivity) h2 h1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (n : ℝ) * cCap / (2 * p.T) :=
      div_pos (mul_pos hn_pos hcCap) (mul_pos two_pos p.T_pos)
    have hn_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      linarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.mpr hn1]
    exact hmono.trans ((div_le_div_of_nonneg_right hn_le hden_pos.le).trans_eq
      (by field_simp [hn_pos.ne', hcCap.ne', p.T_pos.ne']; ring))
  refine le_of_forall_lt fun δ hδ ↦ ?_
  have hmid : (δ + asymptoticLowerBound p tauAvgVal) / 2 < asymptoticLowerBound p tauAvgVal := by
    linarith
  have h_ev := captureFraction_eventually_gt htau hT0 hTstep hcap_ub heng_int hcap_int heng_avg
    hT_ge_ev hmid
  exact (by linarith : δ < (δ + asymptoticLowerBound p tauAvgVal) / 2).trans_le
    (Filter.le_liminf_of_le hcobdd (h_ev.mono fun _ h ↦ h.le))

/-- Specialized `lem:lowerBound` (`centerlowbound`) using the exact geometric minimum capture
duration `ρ_A / (1 + ν)` from `captureDurationExact_ge`. -/
theorem asymptoticLowerBound_le_liminf_of_captureDuration {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : GameParams} {T1 tauAvgVal : ℝ}
    {tauEng tauCap Tseq : ℕ → Ω → ℝ} (htau : 0 ≤ tauAvgVal)
    (hT0 : ∀ᵐ ω ∂μ, Tseq 0 ω = T1)
    (hTstep : ∀ k, ∀ᵐ ω ∂μ, Tseq (k + 1) ω = Tseq k ω + tauEng (k + 1) ω + tauCap (k + 1) ω)
    (heng_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ tauEng k ω)
    (hcap_lb : ∀ k, ∀ᵐ ω ∂μ, p.rhoA / (1 + p.nu) ≤ tauCap k ω)
    (hcap_ub : ∀ k, ∀ᵐ ω ∂μ, tauCap k ω ≤ p.rhoA / (1 - p.nu))
    (heng_int : ∀ k, Integrable (tauEng k) μ) (hcap_int : ∀ k, Integrable (tauCap k) μ)
    (heng_avg : ∀ k, 1 ≤ k → ∫ ω, tauEng k ω ∂μ ≤ tauAvgVal) :
    asymptoticLowerBound p tauAvgVal ≤
      Filter.liminf (fun n : ℕ ↦ ∫ ω, ((n : ℝ) + 1) / arrivalCount p (Tseq n ω) ∂μ)
        Filter.atTop :=
  asymptoticLowerBound_le_liminf htau (div_pos p.rhoA_pos p.one_add_nu_pos)
    hT0 hTstep heng_nn hcap_lb hcap_ub heng_int hcap_int heng_avg

/-! ### Non-Vacuity and Boundary Witnesses -/

private lemma stdSimParams_rT : stdSimParams.rT = 4 := by rfl
private lemma stdSimParams_rhoA : stdSimParams.rhoA = 1 := by rfl
private lemma stdSimParams_rhoT : stdSimParams.rhoT = 5 := by rfl
private lemma stdSimParams_nu : stdSimParams.nu = 3 / 4 := by rfl
private lemma stdSimParams_T : stdSimParams.T = 2 := by rfl

/-- Exact parameter values for `stdSimParams` (`r_T = 4, ρ_A = 1, ρ_T = 5, ν = 3/4, T = 2`). -/
theorem stdSimParams_quantities :
    stdSimParams.StandingAssumptions ∧ numOrbits stdSimParams = 4 ∧
      ellSteps stdSimParams = 3 ∧ stdSimParams.captureRadius = 52 / 7 ∧
      firstEngagementTime stdSimParams = 128 / 21 ∧
      firstCaptureTimeFull stdSimParams = 212 / 21 := by
  have hgamma : stdSimParams.gamma = 12 / 7 := by
    rw [stdSimParams.gamma_def, stdSimParams.alpha_def, stdSimParams_nu]; norm_num
  refine ⟨stdSimParams_standingAssumptions, ?_, ?_, ?_, ?_, ?_⟩
  · rw [numOrbits_def, stdSimParams_rhoT, stdSimParams_T, stdSimParams_nu]
    exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · rw [ellSteps_def, hgamma, stdSimParams_rT, stdSimParams_rhoA, stdSimParams_rhoT,
      stdSimParams_nu, stdSimParams_T]
    exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · rw [stdSimParams.captureRadius_def, hgamma, stdSimParams_rT, stdSimParams_rhoA]; norm_num
  · rw [firstEngagementTime_def, stdSimParams_rhoT, stdSimParams_nu, stdSimParams_rhoA]; norm_num
  · rw [firstCaptureTimeFull_def, hgamma, stdSimParams_rhoT, stdSimParams_nu, stdSimParams_rhoA]
    norm_num

/-- Valid `GameParams` instance satisfying `StandingAssumptions` with `ellSteps = 0`. -/
noncomputable def largeRhoTParams : GameParams where
  rT := 1
  rhoA := 1
  rhoT := 10
  nu := 1 / 2
  T := 2
  rT_pos := by norm_num
  rhoA_pos := by norm_num
  rhoT_pos := by norm_num
  nu_pos := by norm_num
  nu_lt_one := by norm_num
  T_pos := by norm_num

theorem largeRhoTParams_standing_and_ellSteps_zero :
    largeRhoTParams.StandingAssumptions ∧ ellSteps largeRhoTParams = 0 := by
  refine ⟨by rw [GameParams.standingAssumptions_iff]; dsimp [largeRhoTParams]; norm_num, ?_⟩
  rw [ellSteps_eq_zero_iff, largeRhoTParams.gamma_def, largeRhoTParams.alpha_def]
  dsimp [largeRhoTParams]; norm_num

/-- Probability vector on `Fin 7` for the 4 orbits (`1/5, 1/4, 1/3, 1/2`) and 3 inward steps
(`1/3, 1/2, 1`). -/
noncomputable def simProb : Fin 7 → unitInterval
  | ⟨0, _⟩ => ⟨1 / 5, by norm_num, by norm_num⟩
  | ⟨1, _⟩ => ⟨1 / 4, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨1 / 3, by norm_num, by norm_num⟩
  | ⟨3, _⟩ => ⟨1 / 2, by norm_num, by norm_num⟩
  | ⟨4, _⟩ => ⟨1 / 3, by norm_num, by norm_num⟩
  | ⟨5, _⟩ => ⟨1 / 2, by norm_num, by norm_num⟩
  | ⟨6, _⟩ => ⟨1, by norm_num, by norm_num⟩

/-- Concrete product Bernoulli probability measure on `Fin 7 → Bool` modeling the
`numOrbits stdSimParams = 4` orbits and `ellSteps stdSimParams = 3` inward steps. -/
noncomputable def simTrialMeasure : Measure (Fin 7 → Bool) :=
  Measure.pi (fun i : Fin 7 ↦ ProbabilityTheory.bernoulliMeasure true false (simProb i))

theorem simTrialMeasure_def :
    simTrialMeasure =
      Measure.pi (fun i : Fin 7 ↦ ProbabilityTheory.bernoulliMeasure true false (simProb i)) := by
  rfl

instance instIsProbabilityMeasureSimTrialMeasure :
    IsProbabilityMeasure simTrialMeasure := by rw [simTrialMeasure_def]; infer_instance

/-- Orbit capture probabilities for the `stdSimParams` non-vacuity model. -/
noncomputable def simQ (i : ℕ) : ℝ :=
  if h : i < 4 then (simProb ⟨i, by omega⟩ : ℝ) else 0

/-- Step capture probabilities for the `stdSimParams` non-vacuity model. -/
noncomputable def simPStep (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ 3 then (simProb ⟨3 + j, by omega⟩ : ℝ) else 0

/-- Stopping stage `K : (Fin 7 → Bool) → ℕ` taking all 4 values `0, 1, 2, 3`. -/
def simK (ω : Fin 7 → Bool) : ℕ :=
  if ω 0 || ω 1 || ω 2 || ω 3 then 0 else if ω 4 then 1 else if ω 5 then 2 else 3

/-- Orbit capture events `{ω | ω i = true}` for `i < 4`. -/
def simOrbitCap (i : ℕ) : Set (Fin 7 → Bool) :=
  if h : i < 4 then {ω | ω ⟨i, by omega⟩ = true} else ∅

private def simStepCap (j : ℕ) : Set (Fin 7 → Bool) :=
  if h : 1 ≤ j ∧ j ≤ 3 then {ω | ω ⟨3 + j, by omega⟩ = true} else ∅

private lemma simTrialMeasure_pi_false (S : Finset (Fin 7)) :
    simTrialMeasure.real ((S : Set (Fin 7)).pi (fun _ ↦ {false})) =
      ∏ i ∈ S, (1 - (simProb i : ℝ)) := by
  rw [measureReal_def, simTrialMeasure_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
    (simProb i) (MeasurableSet.singleton false) (by decide) (by decide)]

private lemma simK_ge1_set : {ω | 1 ≤ simK ω} =
    (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)).pi (fun _ ↦ {false}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, simK]
  cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> simp; split_ifs <;> omega

private lemma simK_ge2_set : {ω | 2 ≤ simK ω} =
    (({0, 1, 2, 3, 4} : Finset (Fin 7)) : Set (Fin 7)).pi (fun _ ↦ {false}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, simK]
  cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> cases ω 4 <;> simp; split_ifs <;> omega

private lemma simK_ge3_set : {ω | 3 ≤ simK ω} =
    (({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)).pi (fun _ ↦ {false}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, simK]
  cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> cases ω 4 <;> cases ω 5 <;> simp

private lemma iIndepSet_simOrbitCap : iIndepSet simOrbitCap simTrialMeasure := by
  rw [iIndepSet_iff_meas_biInter (fun _ ↦ (Set.to_countable _).measurableSet)]
  intro s
  by_cases hs : ∀ i ∈ s, i < 4
  · let idx : Finset (Fin 7) := s.attach.image fun x ↦ ⟨x.1, by have := hs x.1 x.2; omega⟩
    have hinter : (⋂ i ∈ s, simOrbitCap i) = (idx : Set (Fin 7)).pi (fun _ ↦ {true}) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Set.mem_singleton_iff, idx]
      refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
      · rcases hj with ⟨i, hi, rfl⟩; simpa [simOrbitCap, hs i hi] using h i hi
      · simpa [simOrbitCap, hs i hi] using h ⟨i, by have := hs i hi; omega⟩ ⟨i, hi, rfl⟩
    rw [hinter, simTrialMeasure_def, Measure.pi_pi_finset, eq_comm]
    refine Finset.prod_bij (fun x hx ↦ ⟨x, by have := hs x hx; omega⟩)
      (fun x hx ↦ by simp only [idx, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                     exact ⟨x, hx, rfl⟩)
      (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h)
      (fun b hb ↦ by simp only [idx, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                     at hb; rcases hb with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
      fun i hi ↦ ?_
    have hsing : simOrbitCap i =
        (({⟨i, by have := hs i hi; omega⟩} : Finset (Fin 7)) : Set (Fin 7)).pi
          (fun _ ↦ {true}) := by ext ω; simp [simOrbitCap, hs i hi]
    rw [hsing, Measure.pi_pi_finset, Finset.prod_singleton]
  · push Not at hs
    rcases hs with ⟨i₀, hi₀, hi₀_ge⟩
    have hemp : (⋂ i ∈ s, simOrbitCap i) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hi₀, by simp [simOrbitCap, not_lt.mpr hi₀_ge]⟩
    have hzero : simTrialMeasure (simOrbitCap i₀) = 0 := by simp [simOrbitCap, not_lt.mpr hi₀_ge]
    rw [hemp, measure_empty, eq_comm, Finset.prod_eq_zero hi₀ hzero]

/-- **Joint non-vacuity theorem on `stdSimParams` and `(Fin 7 → Bool, simTrialMeasure)`**:
witnesses non-constant stopping stage `simK` (`0, 1, 2, 3`), `iIndepSet simOrbitCap`, and exact
satisfaction of all hypotheses of `integral_tauEng_le_tauAvg_of_markov` (`lem:tauAvg`),
`captureFraction_eq_cn_lower` (`eq:cn`), and `asymptoticLowerBound_le_liminf_of_captureDuration`. -/
theorem stdSimParams_joint_markov_and_lowerBound_witness :
    let tauStar : ℝ := 1
    let tauEng : ℕ → (Fin 7 → Bool) → ℝ := fun _ ω ↦ tauStar + (simK ω : ℝ) * stdSimParams.T
    let tauCap : ℕ → (Fin 7 → Bool) → ℝ := fun _ _ ↦ stdSimParams.rhoA / (1 - stdSimParams.nu)
    let T1 : ℝ := firstEngagementTime stdSimParams
    let Tseq : ℕ → (Fin 7 → Bool) → ℝ := fun n ω ↦
      Nat.rec (fun _ ↦ T1) (fun k prev ω' ↦ prev ω' + tauEng (k + 1) ω' + tauCap (k + 1) ω') n ω
    (simTrialMeasure.real {ω | simK ω = 0} = 4 / 5 ∧
      simTrialMeasure.real {ω | simK ω = 3} = 1 / 15) ∧
    (iIndepSet simOrbitCap simTrialMeasure) ∧
    (tauAvg stdSimParams (pOmega stdSimParams simQ) simPStep tauStar = 9 / 5) ∧
    (∀ k, ∫ ω, tauEng k ω ∂simTrialMeasure ≤
      tauAvg stdSimParams (pOmega stdSimParams simQ) simPStep tauStar) ∧
    (∀ n : ℕ, ((n : ℝ) + 1) /
        (T1 / stdSimParams.T + ((n : ℝ) / stdSimParams.T) *
            (stdSimParams.rhoA / (1 - stdSimParams.nu)) +
          ((n : ℝ) / stdSimParams.T) *
            tauAvg stdSimParams (pOmega stdSimParams simQ) simPStep tauStar -
          (∫ ω, arrivalRemainder stdSimParams (Tseq n ω) ∂simTrialMeasure) / stdSimParams.T) ≤
      ∫ ω, ((n : ℝ) + 1) / arrivalCount stdSimParams (Tseq n ω) ∂simTrialMeasure) ∧
    asymptoticLowerBound stdSimParams
        (tauAvg stdSimParams (pOmega stdSimParams simQ) simPStep tauStar) ≤
      Filter.liminf (fun n : ℕ ↦
        ∫ ω, ((n : ℝ) + 1) / arrivalCount stdSimParams (Tseq n ω) ∂simTrialMeasure)
        Filter.atTop := by
  intro tauStar tauEng tauCap T1 Tseq
  have hQ := stdSimParams_quantities
  have hk4 : numOrbits stdSimParams = 4 := hQ.2.1
  have hl3 : ellSteps stdSimParams = 3 := hQ.2.2.1
  have hK_meas : Measurable simK := measurable_of_countable simK
  have hK_le : ∀ᵐ ω ∂simTrialMeasure, simK ω ≤ ellSteps stdSimParams := by
    rw [hl3]; exact Eventually.of_forall fun ω ↦ by dsimp [simK]; split_ifs <;> omega
  have hge1_val : simTrialMeasure.real {ω | 1 ≤ simK ω} = 1 / 5 := by
    rw [simK_ge1_set, simTrialMeasure_pi_false]; simp [simProb]; norm_num
  have hge2_val : simTrialMeasure.real {ω | 2 ≤ simK ω} = 2 / 15 := by
    rw [simK_ge2_set, simTrialMeasure_pi_false]; simp [simProb]; norm_num
  have hge3_val : simTrialMeasure.real {ω | 3 ≤ simK ω} = 1 / 15 := by
    rw [simK_ge3_set, simTrialMeasure_pi_false]; simp [simProb]; norm_num
  have hK0_val : simTrialMeasure.real {ω | simK ω = 0} = 4 / 5 := by
    rw [show {ω | simK ω = 0} = ({ω | 1 ≤ simK ω})ᶜ by ext ω; simp,
      measureReal_compl (Set.to_countable _).measurableSet, prob_univ_real, hge1_val]; norm_num
  have hK3_val : simTrialMeasure.real {ω | simK ω = 3} = 1 / 15 := by
    rw [show {ω | simK ω = 3} = {ω | 3 ≤ simK ω} by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by omega, fun h ↦ by
        have hle : simK ω ≤ 3 := by dsimp [simK]; split_ifs <;> omega
        omega⟩, hge3_val]
  have hpO_val : pOmega stdSimParams simQ = 4 / 5 := by
    rw [pOmega_def, hk4, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    simp [simQ, simProb]; norm_num
  have htauAvg_val : tauAvg stdSimParams (pOmega stdSimParams simQ) simPStep tauStar = 9 / 5 := by
    rw [tauAvg_eq_tauStar_add_sum_survival (fun h ↦ by omega)
      (fun _ ↦ by rw [hl3]; simp [simPStep, simProb])]
    rw [hl3, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
      Finset.sum_empty, hpO_val, stdSimParams_T]
    simp only [show tauStar = 1 from rfl, Finset.Ico_self, Finset.prod_empty, mul_one,
      show Finset.Ico 1 2 = {1} from rfl, Finset.prod_singleton,
      show Finset.Ico 1 3 = {1, 2} from rfl, Finset.prod_pair (by norm_num : (1 : ℕ) ≠ 2)]
    simp [simPStep, simProb]; norm_num
  have htauEng_int : ∀ k, Integrable (tauEng k) simTrialMeasure := fun _ ↦
    Integrable.of_mem_Icc 1 7
      ((aemeasurable_const).add (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        hK_meas).aemeasurable.mul_const _))
      (Eventually.of_forall fun ω ↦ by
        have h3 : simK ω ≤ 3 := by dsimp [simK]; split_ifs <;> omega
        change tauStar + (simK ω : ℝ) * stdSimParams.T ∈ Set.Icc 1 7
        rw [show tauStar = 1 from rfl, stdSimParams_T]
        exact ⟨by linarith [show (0 : ℝ) ≤ (simK ω : ℝ) from Nat.cast_nonneg _],
          by linarith [show (simK ω : ℝ) ≤ 3 from Nat.cast_le.mpr h3]⟩)
  have htau_markov : ∀ k, ∫ ω, tauEng k ω ∂simTrialMeasure ≤
      tauAvg stdSimParams (pOmega stdSimParams simQ) simPStep tauStar := fun k ↦ by
    refine integral_tauEng_le_tauAvg_of_markov (p := stdSimParams) (q := simQ) (pStep := simPStep)
      (tauStar := tauStar) (orbitCap := simOrbitCap) (stepCap := simStepCap) hK_meas hK_le
      (htauEng_int k) (Eventually.of_forall fun _ ↦ le_rfl) iIndepSet_simOrbitCap
      (fun _ _ ↦ (Set.to_countable _).measurableSet) ?_ ?_ ?_ ?_ ?_ (fun h ↦ by omega)
      (fun _ ↦ by rw [hl3]; simp [simPStep, simProb])
    · intro i hi; rw [hk4, Finset.mem_range] at hi; simp only [simOrbitCap, hi, ↓reduceDIte, simQ]
      have hs : {ω : Fin 7 → Bool | ω ⟨i, by omega⟩ = true} =
          (({⟨i, by omega⟩} : Finset (Fin 7)) : Set (Fin 7)).pi (fun _ ↦ {true}) := by ext ω; simp
      rw [hs, measureReal_def, simTrialMeasure_def, Measure.pi_pi_finset, Finset.prod_singleton,
        ← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
          (simProb ⟨i, by omega⟩) (MeasurableSet.singleton true) (by decide) (by decide)]
    · intro ω hω; rw [hk4]
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, simOrbitCap]
      intro i hi; simp only [hi, ↓reduceDIte]
      have h1 : ω ∈ ({ω' | 1 ≤ simK ω'} : Set (Fin 7 → Bool)) := hω; rw [simK_ge1_set] at h1
      have hmem : (⟨i, by omega⟩ : Fin 7) ∈ (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp
      exact Bool.eq_false_iff.mp (h1 ⟨i, by omega⟩ hmem)
    · intro j hj ω hω; rw [hl3, Finset.mem_Ico] at hj
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · have h2 : ω ∈ ({ω' | 2 ≤ simK ω'} : Set _) := hω; rw [simK_ge2_set] at h2
        have h1 : 1 ≤ simK ω := le_trans (by decide) (hω : 2 ≤ simK ω)
        refine ⟨h1, ?_⟩; dsimp only [simStepCap]; rw [dite_eq_left (by omega)]
        simpa using h2 4 (by simp)
      · have h3 : ω ∈ ({ω' | 3 ≤ simK ω'} : Set _) := hω; rw [simK_ge3_set] at h3
        have h2 : 2 ≤ simK ω := le_trans (by decide) (hω : 3 ≤ simK ω)
        refine ⟨h2, ?_⟩; dsimp only [simStepCap]; rw [dite_eq_left (by omega)]
        simpa using h3 5 (by simp)
    · intro j hj; rw [hl3, Finset.mem_Ico] at hj
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · have hinter : {ω | 1 ≤ simK ω} ∩ (simStepCap 1)ᶜ = {ω | 2 ≤ simK ω} := by
          ext ω; rw [Set.mem_inter_iff, simK_ge1_set, simK_ge2_set]
          dsimp only [simStepCap]; rw [dite_eq_left (by omega)]
          simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, forall_eq_or_imp,
            forall_eq, Bool.not_eq_true]; tauto
        rw [hinter, hge2_val, hge1_val]; simp [simPStep, simProb]; norm_num
      · have hinter : {ω | 2 ≤ simK ω} ∩ (simStepCap 2)ᶜ = {ω | 3 ≤ simK ω} := by
          ext ω; rw [Set.mem_inter_iff, simK_ge2_set, simK_ge3_set]
          dsimp only [simStepCap]; rw [dite_eq_left (by omega)]
          simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, forall_eq_or_imp,
            forall_eq, Bool.not_eq_true]; tauto
        rw [hinter, hge3_val, hge2_val]; simp [simPStep, simProb]; norm_num
    · intro j hj; rw [hl3, Finset.mem_Ico] at hj
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> simp [simPStep, simProb] <;> norm_num
  have htauCap_int : ∀ k, Integrable (tauCap k) simTrialMeasure := fun _ ↦ integrable_const _
  have hT_step : ∀ n, ∀ᵐ ω ∂simTrialMeasure,
      Tseq (n + 1) ω = Tseq n ω + tauEng (n + 1) ω + tauCap (n + 1) ω :=
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hT_ge : ∀ n : ℕ, ∀ᵐ ω ∂simTrialMeasure, stdSimParams.T ≤ Tseq n ω := fun n ↦
    Eventually.of_forall fun ω ↦ by
      induction n with
      | zero => dsimp only [Tseq, T1]; rw [hQ.2.2.2.2.1, stdSimParams_T]; norm_num
      | succ k ih =>
        have heng_nn : 0 ≤ tauEng (k + 1) ω :=
          add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) stdSimParams.T_pos.le)
        have hcap_nn : 0 ≤ tauCap (k + 1) ω :=
          div_nonneg stdSimParams.rhoA_pos.le stdSimParams.one_sub_nu_pos.le
        change stdSimParams.T ≤ Tseq k ω + tauEng (k + 1) ω + tauCap (k + 1) ω; linarith
  have hcn_all : ∀ n : ℕ, ((n : ℝ) + 1) /
        (T1 / stdSimParams.T + ((n : ℝ) / stdSimParams.T) *
            (stdSimParams.rhoA / (1 - stdSimParams.nu)) +
          ((n : ℝ) / stdSimParams.T) *
            tauAvg stdSimParams (pOmega stdSimParams simQ) simPStep tauStar -
          (∫ ω, arrivalRemainder stdSimParams (Tseq n ω) ∂simTrialMeasure) / stdSimParams.T) ≤
      ∫ ω, ((n : ℝ) + 1) / arrivalCount stdSimParams (Tseq n ω) ∂simTrialMeasure := fun n ↦
    (captureFraction_eq_cn_lower n (Eventually.of_forall fun _ ↦ rfl) hT_step
      (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) htauEng_int htauCap_int
      (fun k _ ↦ htau_markov k) (hT_ge n)).2
  have hliminf := asymptoticLowerBound_le_liminf_of_captureDuration
    (Tseq := Tseq) (tauEng := tauEng) (tauCap := tauCap)
    (by rw [htauAvg_val]; norm_num) (Eventually.of_forall fun _ ↦ rfl) hT_step
    (fun _ ↦ Eventually.of_forall fun _ ↦
      add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) stdSimParams.T_pos.le))
    (fun _ ↦ Eventually.of_forall fun _ ↦
      div_le_div_of_nonneg_left stdSimParams.rhoA_pos.le stdSimParams.one_sub_nu_pos
        (by linarith [stdSimParams.nu_pos]))
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) htauEng_int htauCap_int (fun k _ ↦ htau_markov k)
  exact ⟨⟨hK0_val, hK3_val⟩, iIndepSet_simOrbitCap, htauAvg_val, htau_markov, hcn_all, hliminf⟩

end

end Papers.arxiv_2303_05577
