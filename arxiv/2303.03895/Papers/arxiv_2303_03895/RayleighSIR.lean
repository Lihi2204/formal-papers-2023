module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiling Yue, Howard H. Yang, Meng Zhang,
   Nikolaos Pappas, "Age of Information Under Frame Slotted ALOHA-Based Status Updating
   Protocol", arXiv:2303.03895 (v1), https://arxiv.org/abs/2303.03895. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Rayleigh Fading and Conditional Transmission Success Probability Under FSA

This module formalizes the interference-limited signal-to-interference ratio (SIR) models and
conditional transmission success probability formulas for Frame Slotted ALOHA (FSA) wireless
networks under unit-mean exponential (Rayleigh power) small-scale fading:

- Bernoulli FSA transmitter activity measure `fsaActiveMeasure` and Laplace-transform identities
  for `ProbabilityTheory.expMeasure 1`.
- General weighted Rayleigh-FSA exceedance probability (`rayleigh_sir_exceedance_prob`), proved
  by finite-truncation factorization and dominated convergence under standard Lean axioms.
- Specializations to the general path-loss SIR (`generalSIR`), Poisson bipolar networks
  (`bipolarSIR`, `bipolar_cond_success_prob`), Poisson cellular networks with fractional power
  control (`cellularSIR`, `cellular_cond_success_prob`), and truncated maximum-power control
  (`maxPowerTransmit`, `maxPowerCellularSIR`, `maxPower_cellular_cond_success_prob`).
- Counting-measure bridges (`bipolarMuOfMeasure_sum_dirac`, `cellularMuOfMeasure_sum_dirac`)
  expressing conditional transmission success probabilities as exponential integrals against
  atomic spatial measures.
- Explicit product-space non-vacuity construction (`exists_rayleigh_fsa_channel`).
-/

public section

namespace Papers.arxiv_2303_03895

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ## Section 1: Rayleigh Fading and FSA Activity Measure -/

/-- Active-state indicator law for an interfering transmitter under Frame Slotted ALOHA with
frame size `F` and frame update probability `η`: mass `η / F` at `1` (active) and `1 - η / F`
at `0` (inactive). -/
noncomputable def fsaActiveMeasure (F : ℕ) (η : ℝ) : Measure ℝ :=
  ENNReal.ofReal (η / F) • Measure.dirac 1 + ENNReal.ofReal (1 - η / F) • Measure.dirac 0

private lemma div_frame_bounds {F : ℕ} (hF : 1 ≤ F) {η : ℝ} (hη0 : 0 ≤ η) (hηF : η ≤ F) :
    0 ≤ η / F ∧ η / F ≤ 1 ∧ 0 ≤ 1 - η / F := by
  have hFpos : (0 : ℝ) < F := by positivity
  have h0 : 0 ≤ η / F := div_nonneg hη0 hFpos.le
  have h1 : η / F ≤ 1 := (div_le_one hFpos).2 hηF
  exact ⟨h0, h1, sub_nonneg.2 h1⟩

/-- `fsaActiveMeasure F η` is a probability measure whenever `1 ≤ F` and `0 ≤ η ≤ F`. -/
theorem isProbabilityMeasure_fsaActiveMeasure {F : ℕ} (hF : 1 ≤ F) {η : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) :
    IsProbabilityMeasure (fsaActiveMeasure F η) := by
  obtain ⟨h0, _, h1⟩ := div_frame_bounds hF hη0 hηF
  exact ⟨by simp [fsaActiveMeasure, ← ENNReal.ofReal_add h0 h1]⟩

private lemma ae_zero_or_one_fsaActiveMeasure (F : ℕ) (η : ℝ) :
    ∀ᵐ ν ∂fsaActiveMeasure F η, ν = 0 ∨ ν = 1 := by
  rw [ae_iff]
  simp [fsaActiveMeasure]

/-- Expectation with respect to `fsaActiveMeasure F η`. -/
theorem integral_fsaActiveMeasure {F : ℕ} (hF : 1 ≤ F) {η : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (f : ℝ → ℝ) :
    ∫ ν, f ν ∂fsaActiveMeasure F η = (η / F) * f 1 + (1 - η / F) * f 0 := by
  obtain ⟨h0, _, h1⟩ := div_frame_bounds hF hη0 hηF
  have hint1 : Integrable f (ENNReal.ofReal (η / F) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint0 : Integrable f (ENNReal.ofReal (1 - η / F) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [fsaActiveMeasure, integral_add_measure hint1 hint0, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal h1, smul_eq_mul, smul_eq_mul]

/-- Expectation of `(1 + c * ν)⁻¹` under `fsaActiveMeasure F η`. -/
theorem integral_inv_one_add_mul_fsaActiveMeasure {F : ℕ} (hF : 1 ≤ F) {η c : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hc : 0 ≤ c) :
    ∫ ν, (1 + c * ν)⁻¹ ∂fsaActiveMeasure F η = 1 - (η / F) * c / (1 + c) := by
  rw [integral_fsaActiveMeasure hF hη0 hηF]
  have hne : (1 + c) ≠ 0 := by linarith
  simp only [mul_one, mul_zero, add_zero, inv_one]
  field_simp [hne]
  ring

private lemma ae_nonneg_expMeasure_one :
    ∀ᵐ h ∂ProbabilityTheory.expMeasure 1, 0 ≤ h := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have h0 : (ProbabilityTheory.expMeasure 1).real (Set.Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one 0]
    simp
  have hmeas0 : ProbabilityTheory.expMeasure 1 (Set.Iic 0) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  exact measure_mono_null (fun _ hx ↦ le_of_lt (not_le.1 hx)) hmeas0

/-- Complementary CDF of the unit-mean exponential distribution on `[0, ∞)`. -/
theorem expMeasure_one_Ioi (a : ℝ) (ha : 0 ≤ a) :
    (ProbabilityTheory.expMeasure 1).real (Set.Ioi a) = Real.exp (-a) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one a, ite_eq_left ha]
  ring_nf

/-- Laplace transform of the unit-mean exponential distribution at `c ≥ 0`. -/
theorem integral_exp_neg_mul_expMeasure_one {c : ℝ} (hc : 0 ≤ c) :
    ∫ h, Real.exp (-(c * h)) ∂ProbabilityTheory.expMeasure 1 = 1 / (1 + c) := by
  have hpdf_eq : ProbabilityTheory.expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hmeas_pdf : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [hpdf_eq, integral_withDensity_eq_integral_toReal_smul hmeas_pdf
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (fun h : ℝ ↦ (exponentialPDF 1 h).toReal • Real.exp (-(c * h))) =
        (Set.Ici (0 : ℝ)).indicator (fun h ↦ Real.exp (-((1 + c) * h))) := by
    ext h
    by_cases hh : 0 ≤ h
    · rw [Set.indicator_of_mem hh, exponentialPDF_of_nonneg hh,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_mul, ← Real.exp_add]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hh, exponentialPDF_of_neg (not_le.1 hh)]
      simp
  rw [hcongr, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (show 0 < 1 + c by linarith)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at hgam
  exact hgam

private lemma lintegral_ofReal_expMeasure_one :
    ∫⁻ h, ENNReal.ofReal h ∂ProbabilityTheory.expMeasure 1 = 1 := by
  have hpdf_eq : ProbabilityTheory.expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hmeas_pdf : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [hpdf_eq, lintegral_withDensity_eq_lintegral_mul _ hmeas_pdf (by fun_prop)]
  have hcongr :
      (fun h : ℝ ↦ exponentialPDF 1 h * ENNReal.ofReal h) =
        (Set.Ici (0 : ℝ)).indicator (fun h ↦ ENNReal.ofReal (h * Real.exp (-h))) := by
    ext h
    by_cases hh : 0 ≤ h
    · rw [Set.indicator_of_mem hh, exponentialPDF_of_nonneg hh, one_mul, one_mul,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
    · rw [Set.indicator_of_notMem hh, exponentialPDF_of_neg (not_le.1 hh), zero_mul]
  simp only [Pi.mul_apply]
  rw [hcongr, lintegral_indicator measurableSet_Ici]
  have h_eq :
      ∫⁻ h in Set.Ici (0 : ℝ), ENNReal.ofReal (h * Real.exp (-h)) =
        ENNReal.ofReal (∫ h in Set.Ici (0 : ℝ), h * Real.exp (-h)) := by
    refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
    · change IntegrableOn (fun h : ℝ ↦ h * Real.exp (-h)) (Set.Ici 0) volume
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine (Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)).congr ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x _ ↦ ?_)
      dsimp only
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
    · exact (ae_restrict_iff' measurableSet_Ici).2
        (Filter.Eventually.of_forall fun x hx ↦ mul_nonneg hx (Real.exp_nonneg _))
  rw [h_eq, integral_Ici_eq_integral_Ioi]
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < 2 by norm_num) zero_lt_one
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul, div_one,
    Real.one_rpow, hG2] at hgam
  rw [hgam, ENNReal.ofReal_one]

private lemma ae_bounds_prod_rayleigh_active {F : ℕ} (hF : 1 ≤ F) {η : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) :
    ∀ᵐ p : ℝ × ℝ ∂(ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η),
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (fsaActiveMeasure F η) :=
    isProbabilityMeasure_fsaActiveMeasure hF hη0 hηF
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η), 0 ≤ p.1 :=
    (Measure.quasiMeasurePreserving_fst
      (μ := ProbabilityTheory.expMeasure 1) (ν := fsaActiveMeasure F η)).ae
      ae_nonneg_expMeasure_one
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η),
      p.2 = 0 ∨ p.2 = 1 :=
    (Measure.quasiMeasurePreserving_snd
      (μ := ProbabilityTheory.expMeasure 1) (ν := fsaActiveMeasure F η)).ae
      (ae_zero_or_one_fsaActiveMeasure F η)
  filter_upwards [h1, h2] with p hp1 hp2
  rcases hp2 with hp2 | hp2 <;> simp [hp1, hp2]

/-- Joint Rayleigh-fading and FSA-activity Laplace factor. -/
theorem integral_prod_exp_neg_rayleigh_active {F : ℕ} {η c : ℝ}
    (hF : 1 ≤ F) (hη0 : 0 ≤ η) (hηF : η ≤ F) (hc : 0 ≤ c) :
    ∫ p : ℝ × ℝ, Real.exp (-(c * p.1 * p.2))
        ∂(ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η) =
      1 - (η / F) * c / (1 + c) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (fsaActiveMeasure F η) :=
    isProbabilityMeasure_fsaActiveMeasure hF hη0 hηF
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(c * p.1 * p.2)))
      ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [ae_bounds_prod_rayleigh_active hF hη0 hηF] with p hp
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have hmul : 0 ≤ c * p.1 * p.2 := mul_nonneg (mul_nonneg hc hp.1) hp.2.1
    linarith
  rw [integral_prod_symm _ hint, integral_fsaActiveMeasure hF hη0 hηF]
  have h1 : ∫ h, Real.exp (-(c * h * 1)) ∂ProbabilityTheory.expMeasure 1 = 1 / (1 + c) := by
    simpa only [mul_one] using integral_exp_neg_mul_expMeasure_one hc
  have h0 : ∫ h, Real.exp (-(c * h * 0)) ∂ProbabilityTheory.expMeasure 1 = 1 := by simp
  rw [h1, h0]
  have hne : (1 + c) ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma one_sub_mul_div_one_add_eq {p c : ℝ} (hc : 0 < c) :
    1 - p * c / (1 + c) = 1 - p / (1 + c⁻¹) := by
  have hcne : c ≠ 0 := hc.ne'
  have h1c : (1 + c) ≠ 0 := by linarith
  have h1ci : (1 + c⁻¹) ≠ 0 := by positivity
  field_simp [hcne, h1c, h1ci]
  ring

/-- Equivalent inverse-weight form of `integral_prod_exp_neg_rayleigh_active` for `0 < c`. -/
theorem integral_prod_exp_neg_rayleigh_active_pos {F : ℕ} {η c : ℝ}
    (hF : 1 ≤ F) (hη0 : 0 ≤ η) (hηF : η ≤ F) (hc : 0 < c) :
    ∫ p : ℝ × ℝ, Real.exp (-(c * p.1 * p.2))
        ∂(ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η) =
      1 - (η / F) / (1 + c⁻¹) :=
  (integral_prod_exp_neg_rayleigh_active hF hη0 hηF hc.le).trans
    (one_sub_mul_div_one_add_eq hc)

/-! ## Section 2: General Weighted Rayleigh SIR Theorem -/

private lemma ae_bounds_hn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ} (hF : 1 ≤ F) {η : ℝ} (hη0 : 0 ≤ η) (hηF : η ≤ F)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ (hn i ω).1 ∧ 0 ≤ (hn i ω).2 ∧ (hn i ω).2 ≤ 1 := by
  refine ae_all_iff.2 fun i ↦ ?_
  have hs : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  exact ((hhn i).ae_iff (measurableSet_setOfPred.1 hs)).2
    (ae_bounds_prod_rayleigh_active hF hη0 hηF)

/-- Almost-sure summability of weighted Rayleigh-FSA interference under `Summable w`. -/
theorem ae_summable_rayleigh_interference {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : ℕ} (hF : 1 ≤ F) {η : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    {w : ℕ → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : Summable w) :
    ∀ᵐ ω ∂P, Summable (fun i ↦ (hn i ω).1 * (hn i ω).2 * w i) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (fsaActiveMeasure F η) :=
    isProbabilityMeasure_fsaActiveMeasure hF hη0 hηF
  have hae_all := ae_bounds_hn hF hη0 hηF hhn
  have hterm_aem : ∀ i, AEMeasurable (fun ω ↦ ENNReal.ofReal ((hn i ω).1 * (hn i ω).2 * w i)) P :=
    fun i ↦ (ENNReal.measurable_ofReal.comp
      ((measurable_fst.mul measurable_snd).mul measurable_const)).comp_aemeasurable
      (hhn i).aemeasurable
  have hlint_le : ∀ i,
      ∫⁻ ω, ENNReal.ofReal ((hn i ω).1 * (hn i ω).2 * w i) ∂P ≤ ENNReal.ofReal (w i) := by
    intro i
    rw [(hhn i).lintegral_comp (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * p.2 * w i))
      (by fun_prop)]
    have hmono :
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 * p.2 * w i)
            ∂(ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η) ≤
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (w i) * ENNReal.ofReal p.1
            ∂(ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_bounds_prod_rayleigh_active hF hη0 hηF] with p hp
      rw [← ENNReal.ofReal_mul (hw_nonneg i)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : p.1 * p.2 ≤ p.1 := mul_le_of_le_one_right hp.1 hp.2.2
      nlinarith [hw_nonneg i]
    refine hmono.trans ?_
    rw [lintegral_const_mul (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) _ (by fun_prop),
      lintegral_prod _ (by fun_prop : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) _)]
    simp [lintegral_ofReal_expMeasure_one]
  have hlint_tsum_lt :
      ∫⁻ ω, (∑' i, ENNReal.ofReal ((hn i ω).1 * (hn i ω).2 * w i)) ∂P ≠ ∞ := by
    rw [lintegral_tsum hterm_aem]
    refine ne_of_lt ((tsum_le_tsum hlint_le).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂P, ∑' i, ENNReal.ofReal ((hn i ω).1 * (hn i ω).2 * w i) < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hterm_aem) hlint_tsum_lt
  filter_upwards [hae_all, hae_fin] with ω hω hfin
  refine (ENNReal.summable_toReal hfin.ne).congr fun i ↦ ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hω i).1 (hω i).2.1) (hw_nonneg i))

private lemma prob_lt_expMeasure_one_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h₀ Y : Ω → ℝ}
    (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P)
    (hY : AEMeasurable Y P) (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hindep : IndepFun h₀ Y P) :
    P.real {ω | Y ω < h₀ ω} = ∫ ω, Real.exp (-Y ω) ∂P := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hprod : HasLaw (fun ω ↦ (h₀ ω, Y ω))
      ((ProbabilityTheory.expMeasure 1).prod (P.map Y)) P :=
    hindep.hasLaw_prod hh₀ (hasLaw_map hY)
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  rw [show {ω | Y ω < h₀ ω} = {ω | (fun p : ℝ × ℝ ↦ p.2 < p.1) (h₀ ω, Y ω)} from rfl,
    hprod.measureReal_eq hset, ← integral_indicator_one hset]
  have hint_ind : Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ℝ))
      ((ProbabilityTheory.expMeasure 1).prod (P.map Y)) :=
    (integrable_const (1 : ℝ)).indicator hset
  rw [integral_prod_symm (f := {p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ℝ)) hint_ind]
  have hinner_eq :
      (fun s : ℝ ↦ ∫ h, ({p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ℝ)) (h, s)
          ∂ProbabilityTheory.expMeasure 1) =
        fun s : ℝ ↦ (ProbabilityTheory.expMeasure 1).real (Set.Ioi s) := by
    ext s
    have hcur : (fun h : ℝ ↦ ({p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ℝ)) (h, s)) =
        (Set.Ioi s).indicator (1 : ℝ → ℝ) := by
      ext h
      by_cases hs : s < h <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs]
    rw [hcur, integral_indicator_one measurableSet_Ioi]
  rw [hinner_eq]
  have hae_map : ∀ᵐ s ∂(P.map Y), 0 ≤ s :=
    (ae_map_iff hY (measurableSet_le measurable_const measurable_id)).2 hY_nonneg
  have hcongr :
      ∫ s, (ProbabilityTheory.expMeasure 1).real (Set.Ioi s) ∂(P.map Y) =
        ∫ s, Real.exp (-s) ∂(P.map Y) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_map] with s hs using expMeasure_one_Ioi s hs
  rw [hcongr, integral_map hY (by fun_prop)]

/-- Exact finite-truncation Rayleigh-FSA exceedance probability. -/
theorem rayleigh_sir_finite_exceedance_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F)
    {h₀ : Ω → ℝ} (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    (hindep₀ : IndepFun h₀ (fun ω i ↦ hn i ω) P) (hindep : iIndepFun hn P)
    {w : ℕ → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (n : ℕ) :
    P.real {ω | ∑ i ∈ Finset.range n, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω} =
      ∏ i ∈ Finset.range n, (1 - (η / F) * w i / (1 + w i)) := by
  let g : (ℕ → ℝ × ℝ) → ℝ := fun z ↦ ∑ i ∈ Finset.range n, (z i).1 * (z i).2 * w i
  have hg : Measurable g := Finset.measurable_sum _ fun i _ ↦
    ((measurable_fst.comp (measurable_pi_apply i)).mul
      (measurable_snd.comp (measurable_pi_apply i))).mul measurable_const
  have hZ_aem : AEMeasurable (fun ω i ↦ hn i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hhn i).aemeasurable
  have hSn_nonneg : ∀ᵐ ω ∂P, 0 ≤ g (fun i ↦ hn i ω) := by
    filter_upwards [ae_bounds_hn hF hη0 hηF hhn] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hω i).1 (hω i).2.1) (hw_nonneg i)
  have hSn_aem : AEMeasurable (fun ω ↦ g (fun i ↦ hn i ω)) P := hg.comp_aemeasurable hZ_aem
  have hSn_indep : IndepFun h₀ (fun ω ↦ g (fun i ↦ hn i ω)) P :=
    hindep₀.comp measurable_id hg
  rw [show {ω | ∑ i ∈ Finset.range n, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω} =
      {ω | g (fun i ↦ hn i ω) < h₀ ω} from rfl,
    prob_lt_expMeasure_one_of_indepFun hh₀ hSn_aem hSn_nonneg hSn_indep]
  have hexp_eq :
      (fun ω ↦ Real.exp (-g (fun i ↦ hn i ω))) =
        fun ω ↦ ∏ i : Fin n, Real.exp (-(w i.1 * (hn i.1 ω).1 * (hn i.1 ω).2)) := by
    ext ω
    dsimp [g]
    rw [← Finset.sum_neg_distrib, Real.exp_sum,
      ← Fin.prod_univ_eq_prod_range (fun i ↦ Real.exp (-((hn i ω).1 * (hn i ω).2 * w i)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  rw [hexp_eq]
  have hprod_int := (hindep.precomp Fin.val_injective).integral_fun_prod_comp
    (f := fun (i : Fin n) (p : ℝ × ℝ) ↦ Real.exp (-(w i.1 * p.1 * p.2)))
    (fun i ↦ (hhn i.1).aemeasurable)
    (fun i ↦ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(w i.1 * p.1 * p.2)))
      |>.aestronglyMeasurable)
  rw [hprod_int,
    Fin.prod_univ_eq_prod_range
      (fun i ↦ ∫ ω, Real.exp (-(w i * (hn i ω).1 * (hn i ω).2)) ∂P)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-(w i * p.1 * p.2))) := by fun_prop
  exact ((hhn i).integral_comp (f := fun p : ℝ × ℝ ↦ Real.exp (-(w i * p.1 * p.2)))
    hcont.aestronglyMeasurable).trans
    (integral_prod_exp_neg_rayleigh_active hF hη0 hηF (hw_nonneg i))

/-- Unconditional infinite-product convergence for the general Rayleigh-FSA exceedance
probability. -/
theorem rayleigh_sir_exceedance_prob_hasProd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F)
    {h₀ : Ω → ℝ} (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    (hindep₀ : IndepFun h₀ (fun ω i ↦ hn i ω) P) (hindep : iIndepFun hn P)
    {w : ℕ → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : Summable w) :
    HasProd (fun i ↦ 1 - (η / F) * w i / (1 + w i))
      (P.real {ω | ∑' i, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω}) := by
  obtain ⟨hηF0, hηF1, _⟩ := div_frame_bounds hF hη0 hηF
  let gInf : (ℕ → ℝ × ℝ) → ℝ :=
    fun z ↦ (∑' i, ENNReal.ofReal ((z i).1 * (z i).2 * w i)).toReal
  have hgInf : Measurable gInf :=
    ENNReal.measurable_toReal.comp <| Measurable.tsum fun i ↦
      ENNReal.measurable_ofReal.comp <|
        ((measurable_fst.comp (measurable_pi_apply i)).mul
          (measurable_snd.comp (measurable_pi_apply i))).mul measurable_const
  have hZ_aem : AEMeasurable (fun ω i ↦ hn i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hhn i).aemeasurable
  have hae_all := ae_bounds_hn hF hη0 hηF hhn
  have hae_sum := ae_summable_rayleigh_interference hF hη0 hηF hhn hw_nonneg hw_sum
  have hgInf_ae : (fun ω ↦ gInf (fun i ↦ hn i ω)) =ᵐ[P]
      (fun ω ↦ ∑' i, (hn i ω).1 * (hn i ω).2 * w i) := by
    filter_upwards [hae_all, hae_sum] with ω hω hsum
    have hnn : ∀ i, 0 ≤ (hn i ω).1 * (hn i ω).2 * w i := fun i ↦
      mul_nonneg (mul_nonneg (hω i).1 (hω i).2.1) (hw_nonneg i)
    dsimp [gInf]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  have hprob_eq :
      P.real {ω | ∑' i, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω} =
        ∫ ω, Real.exp (-gInf (fun i ↦ hn i ω)) ∂P := by
    have hset_ae : {ω | ∑' i, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω} =ᵐ[P]
        {ω | gInf (fun i ↦ hn i ω) < h₀ ω} := by
      filter_upwards [hgInf_ae] with ω hω using by simp [hω]
    rw [measureReal_congr hset_ae]
    exact prob_lt_expMeasure_one_of_indepFun hh₀ (hgInf.comp_aemeasurable hZ_aem)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (hindep₀.comp measurable_id hgInf)
  have htend :
      Tendsto (fun n ↦ ∏ i ∈ Finset.range n, (1 - (η / F) * w i / (1 + w i)))
        atTop (𝓝 (P.real {ω | ∑' i, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω})) := by
    have hfin_int : ∀ n,
        ∏ i ∈ Finset.range n, (1 - (η / F) * w i / (1 + w i)) =
          ∫ ω, Real.exp (-(∑ i ∈ Finset.range n, (hn i ω).1 * (hn i ω).2 * w i)) ∂P := by
      intro n
      rw [← rayleigh_sir_finite_exceedance_prob hF hη0 hηF hh₀ hhn hindep₀ hindep hw_nonneg n]
      let g : (ℕ → ℝ × ℝ) → ℝ := fun z ↦ ∑ i ∈ Finset.range n, (z i).1 * (z i).2 * w i
      have hg : Measurable g := Finset.measurable_sum _ fun i _ ↦
        ((measurable_fst.comp (measurable_pi_apply i)).mul
          (measurable_snd.comp (measurable_pi_apply i))).mul measurable_const
      have hSn_nonneg : ∀ᵐ ω ∂P, 0 ≤ g (fun i ↦ hn i ω) := by
        filter_upwards [hae_all] with ω hω
        exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (hω i).1 (hω i).2.1) (hw_nonneg i)
      exact prob_lt_expMeasure_one_of_indepFun hh₀ (hg.comp_aemeasurable hZ_aem)
        hSn_nonneg (hindep₀.comp measurable_id hg)
    simp_rw [hfin_int, hprob_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      (integrable_const (1 : ℝ)) ?_ ?_
    · intro n
      have hSn_aem : AEMeasurable
          (fun ω ↦ ∑ i ∈ Finset.range n, (hn i ω).1 * (hn i ω).2 * w i) P :=
        Finset.aemeasurable_fun_sum _ fun i _ ↦
          ((measurable_fst.mul measurable_snd).mul measurable_const).comp_aemeasurable
            (hhn i).aemeasurable
      exact (Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable hSn_aem
        |>.aestronglyMeasurable
    · intro n
      filter_upwards [hae_all] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      have hnn : 0 ≤ ∑ i ∈ Finset.range n, (hn i ω).1 * (hn i ω).2 * w i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hω i).1 (hω i).2.1) (hw_nonneg i)
      linarith
    · filter_upwards [hae_sum, hgInf_ae] with ω hsum hge
      rw [hge]
      exact (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp
        hsum.hasSum.tendsto_sum_nat
  have hsum_b : Summable (fun i ↦ ‖(η / F) * w i / (1 + w i)‖) := by
    refine hw_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    have hwi : 0 ≤ w i := hw_nonneg i
    have hden : 1 ≤ 1 + w i := by linarith
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (η / F) * w i / (1 + w i))]
    calc (η / F) * w i / (1 + w i)
        ≤ (η / F) * w i / 1 := div_le_div_of_nonneg_left (mul_nonneg hηF0 hwi) zero_lt_one hden
      _ = (η / F) * w i := div_one _
      _ ≤ 1 * w i := mul_le_mul_of_nonneg_right hηF1 hwi
      _ = w i := one_mul _
  have hmult : Multipliable (fun i ↦ 1 - (η / F) * w i / (1 + w i)) :=
    multipliable_one_sub_of_summable hsum_b
  rw [tendsto_nhds_unique htend hmult.hasProd.tendsto_prod_nat]
  exact hmult.hasProd

/-- General weighted Rayleigh-FSA exceedance probability as an infinite product. -/
theorem rayleigh_sir_exceedance_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F)
    {h₀ : Ω → ℝ} (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    (hindep₀ : IndepFun h₀ (fun ω i ↦ hn i ω) P) (hindep : iIndepFun hn P)
    {w : ℕ → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : Summable w) :
    P.real {ω | ∑' i, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω} =
      ∏' i, (1 - (η / F) * w i / (1 + w i)) :=
  (rayleigh_sir_exceedance_prob_hasProd hF hη0 hηF hh₀ hhn hindep₀ hindep hw_nonneg hw_sum)
    |>.tprod_eq.symm

private lemma rayleigh_sir_scaled_exceedance_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η θ A : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hθ : 0 < θ) (hA : 0 < A)
    {c : ℕ → ℝ} (hc_pos : ∀ i, 0 < c i) (hc_sum : Summable c)
    {h₀ : Ω → ℝ} (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    (hindep₀ : IndepFun h₀ (fun ω i ↦ hn i ω) P) (hindep : iIndepFun hn P) :
    P.real {ω | θ * (∑' i, c i * (hn i ω).1 * (hn i ω).2) < A * h₀ ω} =
      ∏' i, (1 - (η / F) / (1 + A / (θ * c i))) := by
  let w : ℕ → ℝ := fun i ↦ (θ / A) * c i
  have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (div_pos hθ hA) (hc_pos i)
  have hset :
      {ω | θ * (∑' i, c i * (hn i ω).1 * (hn i ω).2) < A * h₀ ω} =
        {ω | ∑' i, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω} := by
    ext ω
    change θ * (∑' i, c i * (hn i ω).1 * (hn i ω).2) < A * h₀ ω ↔
      ∑' i, (hn i ω).1 * (hn i ω).2 * w i < h₀ ω
    rw [show θ * (∑' i, c i * (hn i ω).1 * (hn i ω).2) < A * h₀ ω ↔
        (θ / A) * (∑' i, c i * (hn i ω).1 * (hn i ω).2) < h₀ ω by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hA, mul_comm (h₀ ω) A], ← tsum_mul_left]
    have hterm : (fun i ↦ (θ / A) * (c i * (hn i ω).1 * (hn i ω).2)) =
        fun i ↦ (hn i ω).1 * (hn i ω).2 * w i := by
      ext i
      dsimp [w]
      ring
    rw [hterm]
  rw [hset, rayleigh_sir_exceedance_prob hF hη0 hηF hh₀ hhn hindep₀ hindep
    (fun i ↦ (hw_pos i).le) (hc_sum.mul_left (θ / A))]
  congr 1 with i
  rw [one_sub_mul_div_one_add_eq (hw_pos i)]
  have hci : c i ≠ 0 := (hc_pos i).ne'
  dsimp [w]
  congr 3
  field_simp [hθ.ne', hA.ne', hci]

/-! ## Section 3: Specializations to General, Bipolar, Cellular, and Max-Power SIR Models -/

/-- General interference-limited SIR at the typical link with transmit powers `P₀`, `P_i`
and path-loss function `L`. -/
noncomputable def generalSIR (P₀ : ℝ) (P_i : ℕ → ℝ) (L : ℝ → ℝ) (r : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (h₀ : ℝ) (hn : ℕ → ℝ × ℝ) : ℝ :=
  (P₀ * h₀ * (L r)⁻¹) / (∑' i, P_i i * (hn i).1 * (hn i).2 * (L ‖x i‖)⁻¹)

/-- On positive total interference, the division-free SIR exceedance inequality coincides with
`θ < generalSIR ...`. -/
theorem generalSIR_gt_iff {P₀ : ℝ} {P_i : ℕ → ℝ} {L : ℝ → ℝ} {r θ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {h₀ : ℝ} {hn : ℕ → ℝ × ℝ}
    (hI : 0 < ∑' i, P_i i * (hn i).1 * (hn i).2 * (L ‖x i‖)⁻¹) :
    θ < generalSIR P₀ P_i L r x h₀ hn ↔
      θ * (∑' i, P_i i * (hn i).1 * (hn i).2 * (L ‖x i‖)⁻¹) < P₀ * h₀ * (L r)⁻¹ :=
  lt_div_iff₀ hI

/-- Signal-to-interference ratio at the typical receiver of a Poisson bipolar network with
constant transmit power `P_tx`, link distance `r`, and path-loss exponent `α`. -/
noncomputable def bipolarSIR (P_tx r α : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2))
    (h₀ : ℝ) (hn : ℕ → ℝ × ℝ) : ℝ :=
  (P_tx * h₀ * r ^ (-α)) / (∑' i, P_tx * (hn i).1 * (hn i).2 * ‖x i‖ ^ (-α))

/-- On positive total interference, the division-free bipolar exceedance inequality coincides
with `θ < bipolarSIR ...`. -/
theorem bipolarSIR_gt_iff {P_tx r α θ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    {h₀ : ℝ} {hn : ℕ → ℝ × ℝ}
    (hI : 0 < ∑' i, P_tx * (hn i).1 * (hn i).2 * ‖x i‖ ^ (-α)) :
    θ < bipolarSIR P_tx r α x h₀ hn ↔
      θ * (∑' i, P_tx * (hn i).1 * (hn i).2 * ‖x i‖ ^ (-α)) < P_tx * h₀ * r ^ (-α) :=
  lt_div_iff₀ hI

/-- Conditional transmission success probability in a Poisson bipolar network given fixed
interferer positions `x`. -/
theorem bipolar_cond_success_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η P_tx r α θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hPtx : 0 < P_tx) (hr : 0 < r) (hθ : 0 < θ)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : ∀ i, x i ≠ 0)
    (hx_sum : Summable (fun i ↦ ‖x i‖ ^ (-α)))
    {h₀ : Ω → ℝ} (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    (hindep₀ : IndepFun h₀ (fun ω i ↦ hn i ω) P) (hindep : iIndepFun hn P) :
    P.real {ω | θ * (∑' i, P_tx * (hn i ω).1 * (hn i ω).2 * ‖x i‖ ^ (-α)) <
        P_tx * h₀ ω * r ^ (-α)} =
      ∏' i, (1 - (η / F) / (1 + ‖x i‖ ^ α / (θ * r ^ α))) := by
  have hrew :
      {ω | θ * (∑' i, P_tx * (hn i ω).1 * (hn i ω).2 * ‖x i‖ ^ (-α)) <
          P_tx * h₀ ω * r ^ (-α)} =
        {ω | θ * (∑' i, (P_tx * ‖x i‖ ^ (-α)) * (hn i ω).1 * (hn i ω).2) <
          (P_tx * r ^ (-α)) * h₀ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have h1 : (fun i ↦ P_tx * (hn i ω).1 * (hn i ω).2 * ‖x i‖ ^ (-α)) =
        fun i ↦ (P_tx * ‖x i‖ ^ (-α)) * (hn i ω).1 * (hn i ω).2 := by ext i; ring
    rw [h1, show P_tx * h₀ ω * r ^ (-α) = (P_tx * r ^ (-α)) * h₀ ω by ring]
  rw [hrew, rayleigh_sir_scaled_exceedance_prob hF hη0 hηF hθ
    (mul_pos hPtx (Real.rpow_pos_of_pos hr (-α)))
    (fun i ↦ mul_pos hPtx (Real.rpow_pos_of_pos (norm_pos_iff.2 (hx i)) (-α)))
    (hx_sum.mul_left P_tx) hh₀ hhn hindep₀ hindep]
  congr 1 with i
  congr 3
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hxα : ‖x i‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 (hx i)) α).ne'
  rw [Real.rpow_neg hr.le, Real.rpow_neg (norm_nonneg (x i))]
  field_simp [hPtx.ne', hθ.ne', hrα, hxα]

private lemma exp_integral_log_sum_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : X → ℝ} {a : ℕ → X} {d : ℕ → ℝ}
    (hf_eq : ∀ i, f (a i) = 1 - d i) (hf_pos : ∀ i, 0 < f (a i)) (hf_le : ∀ i, f (a i) ≤ 1)
    (hd_sum : Summable d) :
    Real.exp (∫ y, Real.log (f y) ∂Measure.sum (fun i ↦ Measure.dirac (a i))) =
      ∏' i, f (a i) := by
  have hsum_log : Summable (fun i ↦ Real.log (f (a i))) := by
    have h := Real.summable_log_one_add_of_summable hd_sum.neg
    refine h.congr fun i ↦ ?_
    rw [hf_eq i, sub_eq_add_neg]
  have hsum_norm : Summable (fun i ↦ ‖Real.log (f (a i))‖) := by
    refine hsum_log.neg.congr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hf_pos i).le (hf_le i))]
  have hint_eq :
      ∫ y, Real.log (f y) ∂Measure.sum (fun i ↦ Measure.dirac (a i)) =
        ∑' i, Real.log (f (a i)) := by
    have hdir := integral_sum_dirac_eq_tsum (x := a) (c := fun _ ↦ (1 : ℝ≥0∞))
      (f := fun y ↦ Real.log (f y)) (fun _ ↦ ENNReal.one_ne_top) (by simpa using hsum_norm)
    simpa only [one_smul, ENNReal.toReal_one] using hdir
  rw [hint_eq]
  exact Real.rexp_tsum_eq_tprod hf_pos hsum_log

/-- Per-interferer conditional success factor in a Poisson bipolar network. -/
noncomputable def bipolarFactor (F : ℕ) (η r α θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α))

/-- Definitional equation for `bipolarFactor`. -/
theorem bipolarFactor_def (F : ℕ) (η r α θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bipolarFactor F η r α θ x = 1 - (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α)) := by
  rfl

/-- Strict positivity of `bipolarFactor` for any nonzero interferer location. -/
theorem bipolarFactor_pos {F : ℕ} (hF : 1 ≤ F) {η r θ : ℝ} (α : ℝ)
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hr : 0 < r) (hθ : 0 < θ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < bipolarFactor F η r α θ x := by
  obtain ⟨_, hηF1, _⟩ := div_frame_bounds hF hη0 hηF
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hxα : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) α
  have hq : 0 < ‖x‖ ^ α / (θ * r ^ α) := by positivity
  have hlt : (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  dsimp [bipolarFactor]
  linarith

/-- Upper bound `bipolarFactor ≤ 1`. -/
theorem bipolarFactor_le_one {F : ℕ} (hF : 1 ≤ F) {η r θ : ℝ} (α : ℝ)
    (hη0 : 0 ≤ η) (hr : 0 < r) (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin 2)) :
    bipolarFactor F η r α θ x ≤ 1 := by
  have hFpos : (0 : ℝ) < F := by positivity
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hden : 0 < 1 + ‖x‖ ^ α / (θ * r ^ α) := by
    have : 0 ≤ ‖x‖ ^ α / (θ * r ^ α) := by positivity
    linarith
  have hsub : 0 ≤ (η / F) / (1 + ‖x‖ ^ α / (θ * r ^ α)) := by positivity
  dsimp [bipolarFactor]
  linarith

/-- Exponential-integral representation of the conditional transmission success probability
in a Poisson bipolar network as a functional of an atomic measure `Φ`. -/
noncomputable def bipolarMuOfMeasure (F : ℕ) (η r α θ : ℝ)
    (Φ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Real.exp (∫ x, Real.log (bipolarFactor F η r α θ x) ∂Φ)

/-- Definitional equation for `bipolarMuOfMeasure`. -/
theorem bipolarMuOfMeasure_def (F : ℕ) (η r α θ : ℝ)
    (Φ : Measure (EuclideanSpace ℝ (Fin 2))) :
    bipolarMuOfMeasure F η r α θ Φ =
      Real.exp (∫ x, Real.log (bipolarFactor F η r α θ x) ∂Φ) := by
  rfl

/-- Counting-measure bridge identifying `bipolarMuOfMeasure` on a countable sum of Dirac masses
with the infinite product of `bipolarFactor`. -/
theorem bipolarMuOfMeasure_sum_dirac {F : ℕ} (hF : 1 ≤ F) {η r α θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hr : 0 < r) (hθ : 0 < θ)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx : ∀ i, x i ≠ 0)
    (hx_sum : Summable (fun i ↦ ‖x i‖ ^ (-α))) :
    bipolarMuOfMeasure F η r α θ (Measure.sum (fun i ↦ Measure.dirac (x i))) =
      ∏' i, bipolarFactor F η r α θ (x i) := by
  obtain ⟨hηF0, hηF1, _⟩ := div_frame_bounds hF hη0 hηF
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  refine exp_integral_log_sum_dirac (d := fun i ↦ (η / F) / (1 + ‖x i‖ ^ α / (θ * r ^ α)))
    (fun _ ↦ rfl) (fun i ↦ bipolarFactor_pos hF α hη0 hηF hr hθ (hx i))
    (fun i ↦ bipolarFactor_le_one hF α hη0 hr hθ (x i)) ?_
  refine (hx_sum.mul_left (θ * r ^ α)).of_nonneg_of_le (fun i ↦ ?_) fun i ↦ ?_
  · have : 0 ≤ ‖x i‖ ^ α / (θ * r ^ α) := by positivity
    have : 0 < 1 + ‖x i‖ ^ α / (θ * r ^ α) := by linarith
    positivity
  · have hxα : 0 < ‖x i‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 (hx i)) α
    have hq : 0 < ‖x i‖ ^ α / (θ * r ^ α) := by positivity
    calc (η / F) / (1 + ‖x i‖ ^ α / (θ * r ^ α))
        ≤ 1 / (‖x i‖ ^ α / (θ * r ^ α)) := div_le_div₀ zero_le_one hηF1 hq (by linarith)
      _ = θ * r ^ α * ‖x i‖ ^ (-α) := by
          rw [Real.rpow_neg (norm_nonneg (x i))]
          field_simp [hθ.ne', hrα.ne', hxα.ne']

/-- Signal-to-interference ratio at the typical data-fusing center of an uplink Poisson
cellular network with fractional power-control exponent `ε` and serving distances `R`. -/
noncomputable def cellularSIR (P_tx r α ε : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2))
    (R : ℕ → ℝ) (h₀ : ℝ) (hn : ℕ → ℝ × ℝ) : ℝ :=
  (P_tx * h₀ * r ^ (α * (ε - 1))) /
    (∑' i, P_tx * (hn i).1 * (hn i).2 * R i ^ (α * ε) * ‖x i‖ ^ (-α))

/-- On positive total interference, the division-free cellular exceedance inequality coincides
with `θ < cellularSIR ...`. -/
theorem cellularSIR_gt_iff {P_tx r α ε θ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    {R : ℕ → ℝ} {h₀ : ℝ} {hn : ℕ → ℝ × ℝ}
    (hI : 0 < ∑' i, P_tx * (hn i).1 * (hn i).2 * R i ^ (α * ε) * ‖x i‖ ^ (-α)) :
    θ < cellularSIR P_tx r α ε x R h₀ hn ↔
      θ * (∑' i, P_tx * (hn i).1 * (hn i).2 * R i ^ (α * ε) * ‖x i‖ ^ (-α)) <
        P_tx * h₀ * r ^ (α * (ε - 1)) :=
  lt_div_iff₀ hI

/-- Conditional transmission success probability in an uplink Poisson cellular network with
fractional power control given fixed interferer locations `x` and serving distances `R`. -/
theorem cellular_cond_success_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η P_tx r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hPtx : 0 < P_tx) (hr : 0 < r) (hθ : 0 < θ)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {R : ℕ → ℝ}
    (hx : ∀ i, x i ≠ 0) (hR : ∀ i, 0 < R i)
    (hxR_sum : Summable (fun i ↦ R i ^ (α * ε) * ‖x i‖ ^ (-α)))
    {h₀ : Ω → ℝ} (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    (hindep₀ : IndepFun h₀ (fun ω i ↦ hn i ω) P) (hindep : iIndepFun hn P) :
    P.real {ω | θ * (∑' i, P_tx * (hn i ω).1 * (hn i ω).2 * R i ^ (α * ε) * ‖x i‖ ^ (-α)) <
        P_tx * h₀ ω * r ^ (α * (ε - 1))} =
      ∏' i, (1 - (η / F) / (1 + ‖x i‖ ^ α / (θ * R i ^ (α * ε) * r ^ (α * (1 - ε))))) := by
  have hrew :
      {ω | θ * (∑' i, P_tx * (hn i ω).1 * (hn i ω).2 * R i ^ (α * ε) * ‖x i‖ ^ (-α)) <
          P_tx * h₀ ω * r ^ (α * (ε - 1))} =
        {ω | θ * (∑' i, (P_tx * (R i ^ (α * ε) * ‖x i‖ ^ (-α))) * (hn i ω).1 * (hn i ω).2) <
          (P_tx * r ^ (α * (ε - 1))) * h₀ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have h1 : (fun i ↦ P_tx * (hn i ω).1 * (hn i ω).2 * R i ^ (α * ε) * ‖x i‖ ^ (-α)) =
        fun i ↦ (P_tx * (R i ^ (α * ε) * ‖x i‖ ^ (-α))) * (hn i ω).1 * (hn i ω).2 := by
      ext i; ring
    rw [h1, show P_tx * h₀ ω * r ^ (α * (ε - 1)) = (P_tx * r ^ (α * (ε - 1))) * h₀ ω by ring]
  rw [hrew, rayleigh_sir_scaled_exceedance_prob hF hη0 hηF hθ
    (mul_pos hPtx (Real.rpow_pos_of_pos hr _))
    (fun i ↦ mul_pos hPtx (mul_pos (Real.rpow_pos_of_pos (hR i) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.2 (hx i)) (-α))))
    (hxR_sum.mul_left P_tx) hh₀ hhn hindep₀ hindep]
  congr 1 with i
  congr 3
  have hr1 : r ^ (α * (1 - ε)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hRi : R i ^ (α * ε) ≠ 0 := (Real.rpow_pos_of_pos (hR i) _).ne'
  have hxα : ‖x i‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 (hx i)) α).ne'
  rw [show α * (ε - 1) = -(α * (1 - ε)) by ring, Real.rpow_neg hr.le,
    Real.rpow_neg (norm_nonneg (x i))]
  field_simp [hPtx.ne', hθ.ne', hr1, hRi, hxα]

/-- Per-interferer conditional success factor in an uplink Poisson cellular network with
fractional power control. -/
noncomputable def cellularFactor (F : ℕ) (η r α ε θ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  1 - (η / F) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))))

/-- Definitional equation for `cellularFactor`. -/
theorem cellularFactor_def (F : ℕ) (η r α ε θ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    cellularFactor F η r α ε θ p =
      1 - (η / F) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) := by
  rfl

/-- Strict positivity of `cellularFactor` for `p.1 ≠ 0` and `0 < p.2`. -/
theorem cellularFactor_pos {F : ℕ} (hF : 1 ≤ F) {η r θ : ℝ} (α ε : ℝ)
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hr : 0 < r) (hθ : 0 < θ)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp1 : p.1 ≠ 0) (hp2 : 0 < p.2) :
    0 < cellularFactor F η r α ε θ p := by
  obtain ⟨_, hηF1, _⟩ := div_frame_bounds hF hη0 hηF
  have hr1 : 0 < r ^ (α * (1 - ε)) := Real.rpow_pos_of_pos hr _
  have hR : 0 < p.2 ^ (α * ε) := Real.rpow_pos_of_pos hp2 _
  have hxα : 0 < ‖p.1‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 hp1) α
  have hq : 0 < ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) := by positivity
  have hlt : (η / F) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  dsimp [cellularFactor]
  linarith

/-- Upper bound `cellularFactor ≤ 1` for `0 < p.2`. -/
theorem cellularFactor_le_one {F : ℕ} (hF : 1 ≤ F) {η r θ : ℝ} (α ε : ℝ)
    (hη0 : 0 ≤ η) (hr : 0 < r) (hθ : 0 < θ)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp2 : 0 < p.2) :
    cellularFactor F η r α ε θ p ≤ 1 := by
  have hFpos : (0 : ℝ) < F := by positivity
  have hr1 : 0 < r ^ (α * (1 - ε)) := Real.rpow_pos_of_pos hr _
  have hR : 0 < p.2 ^ (α * ε) := Real.rpow_pos_of_pos hp2 _
  have hden : 0 < 1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) := by
    have : 0 ≤ ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) := by positivity
    linarith
  have hsub : 0 ≤ (η / F) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) := by
    positivity
  dsimp [cellularFactor]
  linarith

/-- Exponential-integral representation of the conditional transmission success probability
in a Poisson cellular network as a functional of an atomic marked measure `Φ`. -/
noncomputable def cellularMuOfMeasure (F : ℕ) (η r α ε θ : ℝ)
    (Φ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ :=
  Real.exp (∫ p, Real.log (cellularFactor F η r α ε θ p) ∂Φ)

/-- Definitional equation for `cellularMuOfMeasure`. -/
theorem cellularMuOfMeasure_def (F : ℕ) (η r α ε θ : ℝ)
    (Φ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    cellularMuOfMeasure F η r α ε θ Φ =
      Real.exp (∫ p, Real.log (cellularFactor F η r α ε θ p) ∂Φ) := by
  rfl

/-- Counting-measure bridge identifying `cellularMuOfMeasure` on a countable sum of marked
Dirac masses with the infinite product of `cellularFactor`. -/
theorem cellularMuOfMeasure_sum_dirac {F : ℕ} (hF : 1 ≤ F) {η r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hr : 0 < r) (hθ : 0 < θ)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {R : ℕ → ℝ}
    (hx : ∀ i, x i ≠ 0) (hR : ∀ i, 0 < R i)
    (hxR_sum : Summable (fun i ↦ R i ^ (α * ε) * ‖x i‖ ^ (-α))) :
    cellularMuOfMeasure F η r α ε θ (Measure.sum (fun i ↦ Measure.dirac (x i, R i))) =
      ∏' i, cellularFactor F η r α ε θ (x i, R i) := by
  obtain ⟨hηF0, hηF1, _⟩ := div_frame_bounds hF hη0 hηF
  have hr1 : 0 < r ^ (α * (1 - ε)) := Real.rpow_pos_of_pos hr _
  refine exp_integral_log_sum_dirac
    (d := fun i ↦ (η / F) / (1 + ‖x i‖ ^ α / (θ * R i ^ (α * ε) * r ^ (α * (1 - ε)))))
    (fun _ ↦ rfl)
    (fun i ↦ cellularFactor_pos hF α ε hη0 hηF hr hθ (p := (x i, R i)) (hx i) (hR i))
    (fun i ↦ cellularFactor_le_one hF α ε hη0 hr hθ (p := (x i, R i)) (hR i)) ?_
  refine (hxR_sum.mul_left (θ * r ^ (α * (1 - ε)))).of_nonneg_of_le (fun i ↦ ?_) fun i ↦ ?_
  · have hRi : 0 < R i ^ (α * ε) := Real.rpow_pos_of_pos (hR i) _
    have : 0 ≤ ‖x i‖ ^ α / (θ * R i ^ (α * ε) * r ^ (α * (1 - ε))) := by positivity
    have : 0 < 1 + ‖x i‖ ^ α / (θ * R i ^ (α * ε) * r ^ (α * (1 - ε))) := by linarith
    positivity
  · have hRi : 0 < R i ^ (α * ε) := Real.rpow_pos_of_pos (hR i) _
    have hxα : 0 < ‖x i‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 (hx i)) α
    have hq : 0 < ‖x i‖ ^ α / (θ * R i ^ (α * ε) * r ^ (α * (1 - ε))) := by positivity
    calc (η / F) / (1 + ‖x i‖ ^ α / (θ * R i ^ (α * ε) * r ^ (α * (1 - ε))))
        ≤ 1 / (‖x i‖ ^ α / (θ * R i ^ (α * ε) * r ^ (α * (1 - ε)))) :=
          div_le_div₀ zero_le_one hηF1 hq (by linarith)
      _ = θ * r ^ (α * (1 - ε)) * (R i ^ (α * ε) * ‖x i‖ ^ (-α)) := by
          rw [Real.rpow_neg (norm_nonneg (x i))]
          field_simp [hθ.ne', hr1.ne', hRi.ne', hxα.ne']

/-- Transmit power under fractional power control capped at maximum power `P_max`. -/
noncomputable def maxPowerTransmit (P_tx P_max α ε R : ℝ) : ℝ :=
  min (P_tx * R ^ (α * ε)) P_max

/-- Definitional equation for `maxPowerTransmit`. -/
theorem maxPowerTransmit_def (P_tx P_max α ε R : ℝ) :
    maxPowerTransmit P_tx P_max α ε R = min (P_tx * R ^ (α * ε)) P_max := by rfl

/-- Equivalence of `maxPowerTransmit` with the threshold piecewise definition at
`R = (P_max / P_tx) ^ (α * ε)⁻¹`. -/
theorem maxPowerTransmit_eq_ite {P_tx P_max α ε R : ℝ}
    (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hαε : 0 < α * ε) (hR : 0 ≤ R) :
    maxPowerTransmit P_tx P_max α ε R =
      if R < (P_max / P_tx) ^ (α * ε)⁻¹ then P_tx * R ^ (α * ε) else P_max := by
  have hp_pos : 0 < P_max / P_tx := div_pos hPmax hPtx
  have hiff : R < (P_max / P_tx) ^ (α * ε)⁻¹ ↔ P_tx * R ^ (α * ε) < P_max := by
    rw [← lt_div_iff₀' hPtx]
    constructor
    · intro hlt
      calc R ^ (α * ε) < ((P_max / P_tx) ^ (α * ε)⁻¹) ^ (α * ε) :=
            Real.rpow_lt_rpow hR hlt hαε
        _ = P_max / P_tx := by
            rw [← Real.rpow_mul hp_pos.le, inv_mul_cancel₀ hαε.ne', Real.rpow_one]
    · intro hlt
      calc R = (R ^ (α * ε)) ^ (α * ε)⁻¹ := by
            rw [← Real.rpow_mul hR, mul_inv_cancel₀ hαε.ne', Real.rpow_one]
        _ < (P_max / P_tx) ^ (α * ε)⁻¹ :=
            Real.rpow_lt_rpow (Real.rpow_nonneg hR _) hlt (inv_pos.2 hαε)
  dsimp [maxPowerTransmit]
  split_ifs with h
  · exact min_eq_left (hiff.1 h).le
  · exact min_eq_right (not_lt.1 (mt hiff.2 h))

/-- Signal-to-interference ratio in an uplink Poisson cellular network with truncated
maximum-power control. -/
noncomputable def maxPowerCellularSIR (P_tx P_max r α ε : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (R : ℕ → ℝ) (h₀ : ℝ) (hn : ℕ → ℝ × ℝ) : ℝ :=
  (maxPowerTransmit P_tx P_max α ε r * h₀ * r ^ (-α)) /
    (∑' i, maxPowerTransmit P_tx P_max α ε (R i) * (hn i).1 * (hn i).2 * ‖x i‖ ^ (-α))

/-- On positive total interference, the division-free max-power exceedance inequality coincides
with `θ < maxPowerCellularSIR ...`. -/
theorem maxPowerCellularSIR_gt_iff {P_tx P_max r α ε θ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {R : ℕ → ℝ} {h₀ : ℝ} {hn : ℕ → ℝ × ℝ}
    (hI : 0 < ∑' i, maxPowerTransmit P_tx P_max α ε (R i) * (hn i).1 * (hn i).2 * ‖x i‖ ^ (-α)) :
    θ < maxPowerCellularSIR P_tx P_max r α ε x R h₀ hn ↔
      θ * (∑' i, maxPowerTransmit P_tx P_max α ε (R i) * (hn i).1 * (hn i).2 * ‖x i‖ ^ (-α)) <
        maxPowerTransmit P_tx P_max α ε r * h₀ * r ^ (-α) :=
  lt_div_iff₀ hI

/-- Conditional transmission success probability in a Poisson cellular network with truncated
maximum-power control. -/
theorem maxPower_cellular_cond_success_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η P_tx P_max r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hr : 0 < r) (hθ : 0 < θ)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {R : ℕ → ℝ}
    (hx : ∀ i, x i ≠ 0) (hR : ∀ i, 0 < R i)
    (hx_sum : Summable (fun i ↦ ‖x i‖ ^ (-α)))
    {h₀ : Ω → ℝ} (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P)
    {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    (hindep₀ : IndepFun h₀ (fun ω i ↦ hn i ω) P) (hindep : iIndepFun hn P) :
    P.real {ω | θ * (∑' i, maxPowerTransmit P_tx P_max α ε (R i) * (hn i ω).1 *
          (hn i ω).2 * ‖x i‖ ^ (-α)) <
        maxPowerTransmit P_tx P_max α ε r * h₀ ω * r ^ (-α)} =
      ∏' i, (1 - (η / F) /
        (1 + ‖x i‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
          (θ * maxPowerTransmit P_tx P_max α ε (R i) * r ^ α))) := by
  let P₀ := maxPowerTransmit P_tx P_max α ε r
  let Pi : ℕ → ℝ := fun i ↦ maxPowerTransmit P_tx P_max α ε (R i)
  have hP₀ : 0 < P₀ := lt_min (mul_pos hPtx (Real.rpow_pos_of_pos hr _)) hPmax
  have hPi : ∀ i, 0 < Pi i := fun i ↦ lt_min (mul_pos hPtx (Real.rpow_pos_of_pos (hR i) _)) hPmax
  have hc_sum : Summable (fun i ↦ Pi i * ‖x i‖ ^ (-α)) := by
    refine (hx_sum.mul_left P_max).of_nonneg_of_le
      (fun i ↦ mul_nonneg (hPi i).le (Real.rpow_nonneg (norm_nonneg (x i)) (-α))) fun i ↦ ?_
    have hle : Pi i ≤ P_max := min_le_right _ _
    have hxnn : 0 ≤ ‖x i‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg (x i)) (-α)
    gcongr
  have hrew :
      {ω | θ * (∑' i, Pi i * (hn i ω).1 * (hn i ω).2 * ‖x i‖ ^ (-α)) < P₀ * h₀ ω * r ^ (-α)} =
        {ω | θ * (∑' i, (Pi i * ‖x i‖ ^ (-α)) * (hn i ω).1 * (hn i ω).2) <
          (P₀ * r ^ (-α)) * h₀ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have h1 : (fun i ↦ Pi i * (hn i ω).1 * (hn i ω).2 * ‖x i‖ ^ (-α)) =
        fun i ↦ (Pi i * ‖x i‖ ^ (-α)) * (hn i ω).1 * (hn i ω).2 := by ext i; ring
    rw [h1, show P₀ * h₀ ω * r ^ (-α) = (P₀ * r ^ (-α)) * h₀ ω by ring]
  rw [hrew, rayleigh_sir_scaled_exceedance_prob hF hη0 hηF hθ
    (mul_pos hP₀ (Real.rpow_pos_of_pos hr (-α)))
    (fun i ↦ mul_pos (hPi i) (Real.rpow_pos_of_pos (norm_pos_iff.2 (hx i)) (-α)))
    hc_sum hh₀ hhn hindep₀ hindep]
  congr 1 with i
  congr 3
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hxα : ‖x i‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 (hx i)) α).ne'
  change (P₀ * r ^ (-α)) / (θ * (Pi i * ‖x i‖ ^ (-α))) = ‖x i‖ ^ α * P₀ / (θ * Pi i * r ^ α)
  rw [Real.rpow_neg hr.le, Real.rpow_neg (norm_nonneg (x i))]
  field_simp [hP₀.ne', (hPi i).ne', hθ.ne', hrα, hxα]

/-! ## Section 4: Intended-Domain Non-Vacuity Witness -/

/-- Explicit product-space realization of the independent Rayleigh fading and FSA activity
channel inhabiting all hypotheses of `rayleigh_sir_exceedance_prob`,
`bipolar_cond_success_prob`, `cellular_cond_success_prob`, and
`maxPower_cellular_cond_success_prob`. -/
theorem exists_rayleigh_fsa_channel {F : ℕ} (hF : 1 ≤ F) {η : ℝ} (hη0 : 0 ≤ η) (hηF : η ≤ F) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h₀ : Ω → ℝ) (hn : ℕ → Ω → ℝ × ℝ),
      HasLaw h₀ (ProbabilityTheory.expMeasure 1) P ∧
      (∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P) ∧
      IndepFun h₀ (fun ω i ↦ hn i ω) P ∧
      iIndepFun hn P := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (fsaActiveMeasure F η) :=
    isProbabilityMeasure_fsaActiveMeasure hF hη0 hηF
  let μ₀ : Measure ℝ := ProbabilityTheory.expMeasure 1
  let μ₁ : Measure (ℝ × ℝ) := μ₀.prod (fsaActiveMeasure F η)
  let ν : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₁)
  let P : Measure (ℝ × (ℕ → ℝ × ℝ)) := μ₀.prod ν
  have hmap_fst : P.map Prod.fst = μ₀ := by simp [P]
  have hmap_snd : P.map Prod.snd = ν := by simp [P]
  have hh₀ : HasLaw (Prod.fst : ℝ × (ℕ → ℝ × ℝ) → ℝ) μ₀ P :=
    ⟨measurable_fst.aemeasurable, hmap_fst⟩
  have hhn : ∀ i, HasLaw (fun ω : ℝ × (ℕ → ℝ × ℝ) ↦ ω.2 i) μ₁ P := by
    intro i
    refine ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, ?_⟩
    rw [show (fun ω : ℝ × (ℕ → ℝ × ℝ) ↦ ω.2 i) = (fun z : ℕ → ℝ × ℝ ↦ z i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd, hmap_snd]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) i
  have hindep₀ : IndepFun (Prod.fst : ℝ × (ℕ → ℝ × ℝ) → ℝ) (fun ω i ↦ ω.2 i) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hmap_fst, hmap_snd]
    simp [P]
  have hindep : iIndepFun (fun (i : ℕ) (ω : ℝ × (ℕ → ℝ × ℝ)) ↦ ω.2 i) P := by
    have hm : ∀ i : ℕ, Measurable (fun ω : ℝ × (ℕ → ℝ × ℝ) ↦ ω.2 i) := fun i ↦ by fun_prop
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    have hmaps : (fun i ↦ P.map (fun ω : ℝ × (ℕ → ℝ × ℝ) ↦ ω.2 i)) = fun _ : ℕ ↦ μ₁ := by
      ext i : 1
      exact (hhn i).map_eq
    rw [hmaps]
    exact hmap_snd
  exact ⟨ℝ × (ℕ → ℝ × ℝ), inferInstance, P, inferInstance, Prod.fst,
    fun i ω ↦ ω.2 i, hh₀, hhn, hindep₀, hindep⟩

/-- Joint intended-domain non-vacuity witness: a non-degenerate planar transmitter sequence
with `‖x i‖ = i + 1` and `α = 3` satisfies the spatial and summability hypotheses of
`bipolar_cond_success_prob` and `bipolarMuOfMeasure_sum_dirac`. -/
theorem exists_bipolar_intended_domain_witness :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ i, x i ≠ 0) ∧
      Summable (fun i ↦ ‖x i‖ ^ (-(3 : ℝ))) := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ PiLp.single 2 (0 : Fin 2) ((i : ℝ) + 1)
  have hnorm : ∀ i, ‖x i‖ = (i : ℝ) + 1 := fun i ↦ by
    dsimp [x]
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  refine ⟨x, fun i ↦ norm_pos_iff.1 (by rw [hnorm i]; positivity), ?_⟩
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  have hshift : Summable (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) :=
    (summable_nat_add_iff 1).2 hp
  refine hshift.congr fun i ↦ ?_
  rw [hnorm i, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

end Papers.arxiv_2303_03895
