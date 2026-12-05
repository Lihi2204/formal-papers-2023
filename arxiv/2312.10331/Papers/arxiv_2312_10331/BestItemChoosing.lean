module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Notation
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.PointProcess.ArrivalTimeChange
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gumbel.Moments
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Choosing the Best Item under Gumbel-Poisson True Utilities

This module formalizes the Poisson point process model and interval-maximum survival/density
identities from Section 7.1 (`\label{sec:Gumbel}`) of David J. Aldous and F. Thomas Bruss,
*Gambling under unknown probabilities as a proxy for real world decisions under uncertainty*
(`arXiv:2312.10331`).

## Main declarations

* `Papers.«arxiv-2312.10331».gumbelIntensity`: intensity measure `λ(x) dx = e^{-x} dx`
  (Eq. `\label{def:lambda}`).
* `Papers.«arxiv-2312.10331».gumbelOrderStat`: `(k + 1)`-st largest true utility extracted from
  `μ.map toExpTime`.
* `Papers.«arxiv-2312.10331».hasLaw_gumbelOrderStat_zero`: standard Gumbel law of the largest true
  utility `X_{(1)}`.
* `Papers.«arxiv-2312.10331».integral_gumbelOrderStat_zero_sub_one_eq`: expected gap
  `E[X_{(1)} - X_{(2)}] = ∫ P(N(x) = 1) dx = 1` (Eq. `\label{Nx1}`).
* `Papers.«arxiv-2312.10331».shift_perceived_argmax_iff`,
  `Papers.«arxiv-2312.10331».shift_perceived_argmax_set_eq`,
  `Papers.«arxiv-2312.10331».shift_perceived_regret_eq`, and
  `Papers.«arxiv-2312.10331».shift_perceived_regret_image_eq`: shift invariance of the perceived
  maximizer and regret (line 708).
* `Papers.«arxiv-2312.10331».gumbelPerceivedIntensity` and marginals
  `map_fst_gumbelPerceivedIntensity`, `map_snd_gumbelPerceivedIntensity`,
  `hasLaw_perceivedMax_gumbelMeasure`, `integral_perceivedMax_sub_second_eq_one`, and
  `ae_gumbelOrderStat_top_iff`.
* `Papers.«arxiv-2312.10331».measureReal_void_prod_Ici` and
  `Papers.«arxiv-2312.10331».hasDerivAt_measureReal_void_Iic_prod_Ici`: survival and density
  derivative formulas for interval maxima `M_I` (lines 729–731).

## Source correspondence

* Section 7.1 (`\label{sec:Gumbel}`), Eq. `\label{def:lambda}`, Eq. `\label{Nx1}`, and lines
  681–732 of `paper_Nov.tex`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_10331

/-! ### Exponential intensity `e^{-x}` and top-two Gumbel gap -/

/-- Intensity measure `λ(x) dx = e^{-x} dx` on `ℝ` (Eq. `\label{def:lambda}`). -/
def gumbelIntensity : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x)))

/-- Defining equation for `gumbelIntensity`. -/
theorem gumbelIntensity_def :
    gumbelIntensity = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x))) :=
  rfl

/-- Pushing forward half-line Lebesgue measure `nnvolume` under `t ↦ -log t` yields
`gumbelIntensity`. -/
theorem map_neg_log_nnvolume_eq_gumbelIntensity :
    nnvolume.map (fun t : ℝ≥0 ↦ -Real.log (t : ℝ)) = gumbelIntensity := by
  have himg : (fun t : ℝ ↦ -Real.log t) '' Ioi (0 : ℝ) = univ := by
    ext x
    refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨Real.exp (-x), Real.exp_pos _, by simp⟩⟩
  have hinj : InjOn (fun t : ℝ ↦ -Real.log t) (Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    exact Real.log_injOn_pos ha hb (neg_inj.mp hab)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ -Real.log u) (-(t⁻¹))
      (Ioi 0) t := fun t ht ↦
    ((Real.hasDerivAt_log ht.ne').neg).hasDerivWithinAt
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (s := Ioi (0 : ℝ))
    (φ := fun t : ℝ ↦ -Real.log t) (φ' := fun t : ℝ ↦ -(t⁻¹))
    (f := fun x ↦ ENNReal.ofReal (Real.exp (-x))) measurableSet_Ioi hderiv hinj
  have hwt : (fun t : ℝ ↦ ENNReal.ofReal |-(t⁻¹)| * ENNReal.ofReal (Real.exp (-(-Real.log t)))) =ᵐ[
      volume.restrict (Ioi 0)] (1 : ℝ → ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [abs_neg, abs_of_pos (inv_pos.mpr ht), neg_neg, Real.exp_log ht,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
    rfl
  rw [withDensity_congr_ae hwt, withDensity_one, himg, Measure.restrict_univ] at hcov
  rw [show (fun t : ℝ≥0 ↦ -Real.log (t : ℝ)) = (fun u : ℝ ↦ -Real.log u) ∘ NNReal.toReal from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_coe_nnvolume,
    ← restrict_Ioi_eq_restrict_Ici]
  exact hcov

instance instNullSingletonClassGumbelIntensity : NullSingletonClass gumbelIntensity :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- Measure of an upper ray `(x, ∞)` under `gumbelIntensity`. -/
@[simp]
theorem gumbelIntensity_Ioi (x : ℝ) :
    gumbelIntensity (Set.Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [← map_neg_log_nnvolume_eq_gumbelIntensity,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (fun t : ℝ≥0 ↦ -Real.log (t : ℝ)) ⁻¹' Ioi x =ᵐ[nnvolume]
      Ioo (0 : ℝ≥0) (Real.toNNReal (Real.exp (-x))) := by
    have h0 : ∀ᵐ t : ℝ≥0 ∂nnvolume, (t : ℝ≥0) ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with t ht
    have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    rw [mem_preimage, mem_Ioi, mem_Ioo, lt_neg, ← Real.exp_lt_exp, Real.exp_log htpos]
    refine ⟨fun h ↦ ⟨pos_iff_ne_zero.mpr ht, ?_⟩, fun h ↦ ?_⟩
    · exact_mod_cast (Real.lt_toNNReal_iff_coe_lt).mpr h
    · exact Real.lt_toNNReal_iff_coe_lt.mp h.2
  rw [measure_congr hpre, nnvolume_Ioo]
  simp [ENNReal.ofReal]

/-- Measure of a closed upper ray `[x, ∞)` under `gumbelIntensity`. -/
@[simp]
theorem gumbelIntensity_Ici (x : ℝ) :
    gumbelIntensity (Set.Ici x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [measure_congr (Ioi_ae_eq_Ici (μ := gumbelIntensity) (a := x)).symm, gumbelIntensity_Ioi]

/-- Upper rays `(x, ∞)` have finite `gumbelIntensity`. -/
theorem gumbelIntensity_Ioi_lt_top (x : ℝ) : gumbelIntensity (Set.Ioi x) < ⊤ := by
  rw [gumbelIntensity_Ioi]
  exact ENNReal.ofReal_lt_top

instance instSigmaFiniteGumbelIntensity : SigmaFinite gumbelIntensity := by
  refine ⟨⟨⟨fun n : ℕ ↦ Ioi (-(n : ℝ)), fun _ ↦ mem_univ _,
    fun n ↦ gumbelIntensity_Ioi_lt_top _, ?_⟩⟩⟩
  ext x
  simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt (-x)
  exact ⟨n, by linarith⟩

/-- Exponential time coordinate `x ↦ e^{-x}` mapping utilities in `ℝ` to arrival times in
`ℝ≥0`. -/
def toExpTime (x : ℝ) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-x))

/-- Defining equation for `toExpTime`. -/
theorem toExpTime_def (x : ℝ) : toExpTime x = Real.toNNReal (Real.exp (-x)) :=
  rfl

@[fun_prop]
theorem measurable_toExpTime : Measurable toExpTime := by
  unfold toExpTime
  fun_prop

theorem toExpTime_pos (x : ℝ) : 0 < toExpTime x :=
  Real.toNNReal_pos.mpr (Real.exp_pos (-x))

theorem toExpTime_coe (x : ℝ) : (toExpTime x : ℝ) = Real.exp (-x) :=
  Real.coe_toNNReal _ (Real.exp_pos (-x)).le

theorem toExpTime_lt_iff {x y : ℝ} : toExpTime x < toExpTime y ↔ y < x := by
  rw [← NNReal.coe_lt_coe, toExpTime_coe, toExpTime_coe, Real.exp_lt_exp, neg_lt_neg_iff]

theorem toExpTime_le_iff {x y : ℝ} : toExpTime x ≤ toExpTime y ↔ y ≤ x := by
  rw [← NNReal.coe_le_coe, toExpTime_coe, toExpTime_coe, Real.exp_le_exp, neg_le_neg_iff]

/-- Pushing `gumbelIntensity` forward by `toExpTime` recovers `nnvolume`. -/
@[simp]
theorem map_toExpTime_gumbelIntensity : gumbelIntensity.map toExpTime = nnvolume := by
  rw [← map_neg_log_nnvolume_eq_gumbelIntensity,
    Measure.map_map measurable_toExpTime (by fun_prop)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  have h0 : ∀ᵐ t : ℝ≥0 ∂nnvolume, (t : ℝ≥0) ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with t ht
  have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  ext
  simp [Function.comp_apply, toExpTime_coe, Real.exp_log htpos]

/-- Pushing a scaled `gumbelIntensity` forward by `toExpTime` gives the scaled `nnvolume`. -/
theorem map_toExpTime_smul_gumbelIntensity (r : ℝ) :
    (ENNReal.ofReal r • gumbelIntensity).map toExpTime = ENNReal.ofReal r • nnvolume := by
  ext s hs
  rw [Measure.map_apply measurable_toExpTime hs, smul_apply, smul_apply,
    ← Measure.map_apply measurable_toExpTime hs, map_toExpTime_gumbelIntensity]

/-- The `(k + 1)`-st largest point of a point measure `μ` on `ℝ`, extracted via the `k`-th
occurrence time of `μ.map toExpTime`. -/
def gumbelOrderStat (μ : Measure ℝ) (k : ℕ) : ℝ :=
  -Real.log (((μ.map toExpTime).occurrenceTime k).toReal)

/-- Defining equation for `gumbelOrderStat`. -/
theorem gumbelOrderStat_def (μ : Measure ℝ) (k : ℕ) :
    gumbelOrderStat μ k = -Real.log (((μ.map toExpTime).occurrenceTime k).toReal) :=
  rfl

@[fun_prop]
theorem measurable_gumbelOrderStat (k : ℕ) : Measurable (fun μ : Measure ℝ ↦ gumbelOrderStat μ k) :=
  (((Measure.measurable_occurrenceTime k).comp (Measure.measurable_map toExpTime
    measurable_toExpTime)).ennreal_toReal.log).neg

private lemma toReal_coe_expNeg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞).toReal) = Real.exp (-r) := by
  have hcoe : ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞) := by simp [ENNReal.ofReal]
  rw [hcoe, ENNReal.expNeg_coe, ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal r hr]

private lemma measureReal_void_Ioi_smul_gumbelIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal r • gumbelIntensity)) (x : ℝ) :
    P.real {ω | N ω (Set.Ioi x) = 0} = Real.exp (-r * Real.exp (-x)) := by
  have hvoid := hN.voidProb_eq (A := Set.Ioi x) measurableSet_Ioi
  rw [Measure.voidProb_def, smul_apply, smul_eq_mul, gumbelIntensity_Ioi,
    ← ENNReal.ofReal_mul hr] at hvoid
  have hreal := congrArg ENNReal.toReal hvoid
  rw [← measureReal_def, toReal_coe_expNeg_ofReal (mul_nonneg hr (Real.exp_pos _).le)] at hreal
  simpa [neg_mul] using hreal

private lemma measureReal_count_one_Ioi_smul_gumbelIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {r : ℝ} (hr : 0 < r)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal r • gumbelIntensity)) (x : ℝ) :
    P.real {ω | N ω (Set.Ioi x) = 1} =
      r * Real.exp (-x) * Real.exp (-r * Real.exp (-x)) := by
  have hfin : (ENNReal.ofReal r • gumbelIntensity) (Set.Ioi x) < ⊤ := by
    rw [smul_apply, smul_eq_mul, gumbelIntensity_Ioi]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hlaw := hN.hasLaw measurableSet_Ioi hfin
  have hev := hlaw.measureReal_eq (p := fun y : ℝ≥0∞ ↦ y = 1) (measurableSet_singleton 1)
  have hset : ({y : ℝ≥0∞ | y = 1} : Set ℝ≥0∞) = {1} := rfl
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(1 : ℝ≥0∞)} = {(1 : ℕ)} := by
    ext k
    simp
  have hcoe : ENNReal.ofReal (r * Real.exp (-x)) =
      ((Real.toNNReal (r * Real.exp (-x)) : ℝ≥0) : ℝ≥0∞) := by
    simp [ENNReal.ofReal]
  rw [smul_apply, smul_eq_mul, gumbelIntensity_Ioi, ← ENNReal.ofReal_mul hr.le, hcoe] at hev
  rw [hev, measureReal_def, hset,
    Measure.map_apply (f := (Nat.cast : ℕ → ℝ≥0∞)) Measurable.of_discrete
      (measurableSet_singleton 1),
    hpre, poissonMeasure_singleton, ENNReal.toNNReal_coe, ENNReal.toReal_ofReal (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, neg_mul_eq_neg_mul]
  ring

private lemma gumbelPDFReal_log_eq {r x : ℝ} (hr : 0 < r) :
    gumbelPDFReal (Real.log r) 1 x = r * Real.exp (-x) * Real.exp (-r * Real.exp (-x)) := by
  rw [gumbelPDFReal_of_pos one_pos, div_one, div_one, neg_sub, sub_eq_add_neg, Real.exp_add,
    Real.exp_log hr]
  ring_nf

private lemma hasLaw_gumbelOrderStat_zero_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {r : ℝ} (hr : 0 < r)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal r • gumbelIntensity)) :
    HasLaw (fun ω ↦ gumbelOrderStat (N ω) 0) (gumbelMeasure (Real.log r) 1) P := by
  let N_exp : Ω → Measure ℝ≥0 := fun ω ↦ (N ω).map toExpTime
  have hN_exp : IsPoissonRandomMeasure P N_exp (ENNReal.ofReal r • nnvolume) := by
    simpa only [N_exp, map_toExpTime_smul_gumbelIntensity] using hN.map measurable_toExpTime
  have hcoe : ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞) := by simp [ENNReal.ofReal]
  have hr_nn : (0 : ℝ≥0) < Real.toNNReal r := Real.toNNReal_pos.mpr hr
  have hE : HasLaw (fun ω ↦ ((N_exp ω).occurrenceTime 0).toReal) (expMeasure r) P := by
    have h0 := (hcoe ▸ hN_exp).hasLaw_toReal_occurrenceTime_zero (r := Real.toNNReal r) hr_nn
    simpa [Real.coe_toNNReal r hr.le] using h0
  have hE1 : HasLaw (fun ω ↦ r * ((N_exp ω).occurrenceTime 0).toReal) (expMeasure 1) P := by
    have hmul := (hasLaw_map (P := expMeasure r) (X := fun t : ℝ ↦ r * t)
      (by fun_prop)).fun_comp hE
    simpa [expMeasure_map_const_mul hr, div_self hr.ne'] using hmul
  have hG := hasLaw_gumbelMeasure_of_hasLaw_expMeasure one_pos (Real.log r) hE1
  refine hG.congr ?_
  filter_upwards [ae_pos_of_hasLaw_expMeasure hE] with ω hω
  simp only [gumbelOrderStat_def, N_exp, one_mul, Real.log_mul hr.ne' hω.ne']
  ring

/-- Almost-sure characterization of the top two order statistics of a scaled Gumbel-Poisson random
measure `N` with intensity `r • gumbelIntensity` (`0 < r`): `X_{(2)} < X_{(1)}`,
`N [X_{(1)}, ∞) = 1`, `N (X_{(1)}, ∞) = 0`, `N (y, ∞) = 0 ↔ X_{(1)} ≤ y`, and
`N [x, ∞) = 1 ↔ X_{(2)} < x ≤ X_{(1)}`. -/
theorem ae_gumbelOrderStat_top_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {r : ℝ} (hr : 0 < r)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal r • gumbelIntensity)) :
    ∀ᵐ ω ∂P, gumbelOrderStat (N ω) 1 < gumbelOrderStat (N ω) 0 ∧
      N ω (Set.Ici (gumbelOrderStat (N ω) 0)) = 1 ∧
      N ω (Set.Ioi (gumbelOrderStat (N ω) 0)) = 0 ∧
      (∀ y : ℝ, N ω (Set.Ioi y) = 0 ↔ gumbelOrderStat (N ω) 0 ≤ y) ∧
      (∀ x : ℝ, N ω (Set.Ici x) = 1 ↔
        gumbelOrderStat (N ω) 1 < x ∧ x ≤ gumbelOrderStat (N ω) 0) := by
  let N_exp : Ω → Measure ℝ≥0 := fun ω ↦ (N ω).map toExpTime
  have hN_exp : IsPoissonRandomMeasure P N_exp (ENNReal.ofReal r • nnvolume) := by
    simpa only [N_exp, map_toExpTime_smul_gumbelIntensity] using hN.map measurable_toExpTime
  have hcoe : ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞) := by simp [ENNReal.ofReal]
  have hr_nn : (0 : ℝ≥0) < Real.toNNReal r := Real.toNNReal_pos.mpr hr
  have : IsLocallyFiniteMeasure (ENNReal.ofReal r • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  have : SigmaFinite (ENNReal.ofReal r • nnvolume) := inferInstance
  have hpos_lt := (hcoe ▸ hN_exp).ae_forall_occurrenceTime_pos_lt_top (r := Real.toNNReal r) hr_nn
  have hlf := hN_exp.ae_isLocallyFiniteMeasure
  have hint := hN_exp.ae_isIntegerValued
  have hgap := ae_pos_of_hasLaw_expMeasure (hN_exp.hasLaw_coe_interarrivalTime hr 1)
  filter_upwards [hpos_lt, hlf, hint, hgap] with ω hω_pos hω_lf hω_int hω_gap
  have : IsLocallyFiniteMeasure (N_exp ω) := hω_lf
  obtain ⟨hT0_pos, hT0_top⟩ := hω_pos 0
  obtain ⟨hT1_pos, hT1_top⟩ := hω_pos 1
  have hT0_lt_T1 : (N_exp ω).occurrenceTime 0 < (N_exp ω).occurrenceTime 1 := by
    rw [Measure.interarrivalTime_succ] at hω_gap
    have hnn : ((N_exp ω).occurrenceTime 0).toNNReal <
        ((N_exp ω).occurrenceTime 1).toNNReal := by
      exact_mod_cast (sub_pos.mp (by simpa using hω_gap) :
        (((N_exp ω).occurrenceTime 0).toNNReal : ℝ) < ((N_exp ω).occurrenceTime 1).toNNReal)
    rw [← ENNReal.coe_toNNReal hT0_top.ne, ← ENNReal.coe_toNNReal hT1_top.ne]
    exact_mod_cast hnn
  have hT0_real_pos : (0 : ℝ) < ((N_exp ω).occurrenceTime 0).toReal :=
    ENNReal.toReal_pos hT0_pos.ne' hT0_top.ne
  have hT1_real_pos : (0 : ℝ) < ((N_exp ω).occurrenceTime 1).toReal :=
    ENNReal.toReal_pos hT1_pos.ne' hT1_top.ne
  have hT_real_lt :
      ((N_exp ω).occurrenceTime 0).toReal < ((N_exp ω).occurrenceTime 1).toReal :=
    (ENNReal.toReal_lt_toReal hT0_top.ne hT1_top.ne).mpr hT0_lt_T1
  have hord : gumbelOrderStat (N ω) 1 < gumbelOrderStat (N ω) 0 := by
    simp only [gumbelOrderStat_def, neg_lt_neg_iff]
    exact Real.log_lt_log hT0_real_pos hT_real_lt
  have hmeas_eq : ∀ x : ℝ, N ω (Ici x) = N_exp ω (Iic (toExpTime x)) := fun x ↦ by
    have hpre : toExpTime ⁻¹' Iic (toExpTime x) = Ici x := by ext u; exact toExpTime_le_iff
    rw [← hpre, ← Measure.map_apply measurable_toExpTime measurableSet_Iic]
  have hc0 : ∀ x : ℝ, (N_exp ω).occurrenceTime 0 ≤ (toExpTime x : ℝ≥0∞) ↔
      x ≤ gumbelOrderStat (N ω) 0 := fun x ↦ by
    rw [← ENNReal.toReal_le_toReal hT0_top.ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      toExpTime_coe, ← Real.log_le_iff_le_exp hT0_real_pos]
    simp only [gumbelOrderStat_def, N_exp]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hchar : ∀ x : ℝ, N ω (Set.Ici x) = 1 ↔
      gumbelOrderStat (N ω) 1 < x ∧ x ≤ gumbelOrderStat (N ω) 0 := fun x ↦ by
    have hfin : N_exp ω (Iic (toExpTime x)) < ⊤ := measure_Iic_lt_top
    obtain ⟨k, hk⟩ := hω_int.exists_eq_natCast measurableSet_Iic hfin
    have hk_iff : N_exp ω (Iic (toExpTime x)) = 1 ↔
        (1 : ℝ≥0∞) ≤ N_exp ω (Iic (toExpTime x)) ∧
          ¬ (2 : ℝ≥0∞) ≤ N_exp ω (Iic (toExpTime x)) := by
      rw [hk]; norm_cast; omega
    have h0 := (N_exp ω).occurrenceTime_le_iff 0 (toExpTime x)
    have h1 := (N_exp ω).occurrenceTime_le_iff 1 (toExpTime x)
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two] at h0 h1
    rw [hmeas_eq x, hk_iff, ← h0, ← h1, not_le, hc0 x]
    have hc1 : (toExpTime x : ℝ≥0∞) < (N_exp ω).occurrenceTime 1 ↔
        gumbelOrderStat (N ω) 1 < x := by
      rw [← ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hT1_top.ne, ENNReal.coe_toReal,
        toExpTime_coe, ← Real.lt_log_iff_exp_lt hT1_real_pos]
      simp only [gumbelOrderStat_def, N_exp]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hc1, and_comm]
  have hIci_top : N ω (Set.Ici (gumbelOrderStat (N ω) 0)) = 1 :=
    (hchar (gumbelOrderStat (N ω) 0)).mpr ⟨hord, le_rfl⟩
  have hIci_zero : ∀ y : ℝ, gumbelOrderStat (N ω) 0 < y → N ω (Set.Ici y) = 0 := fun y hy ↦ by
    have hfin : N_exp ω (Iic (toExpTime y)) < ⊤ := measure_Iic_lt_top
    obtain ⟨k, hk⟩ := hω_int.exists_eq_natCast measurableSet_Iic hfin
    have h0 := (N_exp ω).occurrenceTime_le_iff 0 (toExpTime y)
    simp only [Nat.cast_zero, zero_add] at h0
    have hnot : ¬ (1 : ℝ≥0∞) ≤ N_exp ω (Iic (toExpTime y)) := by
      rw [← h0, hc0 y]
      exact not_le.mpr hy
    rw [hmeas_eq y, hk]
    rw [hk] at hnot
    have hk0 : k = 0 := by
      by_contra hne
      have : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      exact hnot this
    simp [hk0]
  have hIoi_top : N ω (Set.Ioi (gumbelOrderStat (N ω) 0)) = 0 := by
    have hcov : Set.Ioi (gumbelOrderStat (N ω) 0) =
        ⋃ n : ℕ, Set.Ici (gumbelOrderStat (N ω) 0 + 1 / ((n : ℝ) + 1)) := by
      ext z
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hcov]
    refine measure_iUnion_null fun n ↦ hIci_zero _ ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have htop_iff : ∀ y : ℝ, N ω (Set.Ioi y) = 0 ↔ gumbelOrderStat (N ω) 0 ≤ y := fun y ↦ by
    constructor
    · intro h0
      by_contra hlt
      push Not at hlt
      have hsub : Set.Ici (gumbelOrderStat (N ω) 0) ⊆ Set.Ioi y := fun z hz ↦ lt_of_lt_of_le hlt hz
      have hle : (1 : ℝ≥0∞) ≤ 0 := by
        calc (1 : ℝ≥0∞) = N ω (Set.Ici (gumbelOrderStat (N ω) 0)) := hIci_top.symm
          _ ≤ N ω (Set.Ioi y) := measure_mono hsub
          _ = 0 := h0
      exact not_le_of_gt zero_lt_one hle
    · intro hle
      exact measure_mono_null (fun z hz ↦ lt_of_le_of_lt hle hz) hIoi_top
  exact ⟨hord, hIci_top, hIoi_top, htop_iff, hchar⟩

private lemma ae_gumbelOrderStat_characterization {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {r : ℝ} (hr : 0 < r)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal r • gumbelIntensity)) :
    ∀ᵐ ω ∂P, gumbelOrderStat (N ω) 1 < gumbelOrderStat (N ω) 0 ∧
      ∀ x : ℝ, N ω (Set.Ici x) = 1 ↔
        gumbelOrderStat (N ω) 1 < x ∧ x ≤ gumbelOrderStat (N ω) 0 :=
  (ae_gumbelOrderStat_top_iff hr hN).mono fun _ h ↦ ⟨h.1, h.2.2.2.2⟩

private lemma integral_gumbelOrderStat_sub_eq_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} {r : ℝ} (hr : 0 < r)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal r • gumbelIntensity)) :
    Integrable (fun ω ↦ gumbelOrderStat (N ω) 0 - gumbelOrderStat (N ω) 1) P ∧
      P[fun ω ↦ gumbelOrderStat (N ω) 0 - gumbelOrderStat (N ω) 1] =
        ∫ x : ℝ, P.real {ω | N ω (Set.Ioi x) = 1} ∧
      ∫ x : ℝ, P.real {ω | N ω (Set.Ioi x) = 1} = 1 ∧
      P[fun ω ↦ gumbelOrderStat (N ω) 0 - gumbelOrderStat (N ω) 1] = 1 := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let X₁ : Ω → ℝ := fun ω ↦ gumbelOrderStat (N ω) 0
  let X₂ : Ω → ℝ := fun ω ↦ gumbelOrderStat (N ω) 1
  have hX₁ : Measurable X₁ := (measurable_gumbelOrderStat 0).comp hN.measurable
  have hX₂ : Measurable X₂ := (measurable_gumbelOrderStat 1).comp hN.measurable
  have hae_char := ae_gumbelOrderStat_characterization hr hN
  have hcount_eq (x : ℝ) : P.real {ω | N ω (Set.Ioi x) = 1} = gumbelPDFReal (Real.log r) 1 x := by
    rw [measureReal_count_one_Ioi_smul_gumbelIntensity hr hN x, gumbelPDFReal_log_eq hr]
  have hint_rhs : ∫ x : ℝ, P.real {ω | N ω (Set.Ioi x) = 1} = 1 := by
    simp_rw [hcount_eq]
    exact integral_gumbelPDFReal_eq_one one_pos (Real.log r)
  have hf_meas : Measurable fun p : Ω × ℝ ↦
      if X₂ p.1 < p.2 ∧ p.2 ≤ X₁ p.1 then (1 : ℝ≥0∞) else 0 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt (hX₂.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hX₁.comp measurable_fst))
  have hlhs_swap : (∫⁻ ω, ENNReal.ofReal (X₁ ω - X₂ ω) ∂P) =
      ∫⁻ ω, ∫⁻ x, (if X₂ ω < x ∧ x ≤ X₁ ω then (1 : ℝ≥0∞) else 0) ∂volume ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_char] with ω ⟨hord, _⟩
    have hset : (fun x : ℝ ↦ if X₂ ω < x ∧ x ≤ X₁ ω then (1 : ℝ≥0∞) else 0) =
        (Ioc (X₂ ω) (X₁ ω)).indicator 1 := by
      ext x
      by_cases hx : X₂ ω < x ∧ x ≤ X₁ ω <;> simp [hx]
    rw [hset, lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
  have hrhs_swap (x : ℝ) :
      (∫⁻ ω, (if X₂ ω < x ∧ x ≤ X₁ ω then (1 : ℝ≥0∞) else 0) ∂P) = P {ω | N ω (Set.Ioi x) = 1} := by
    have hvoid_pt : P {ω | N ω {x} = 0} = 1 := by
      have hv := hN.voidProb_eq (measurableSet_singleton x)
      have hsing : (ENNReal.ofReal r • gumbelIntensity) {x} = 0 := by
        rw [smul_apply]
        simp [measure_singleton]
      simpa [Measure.voidProb_def, hsing] using hv
    have hzero_pt : ∀ᵐ ω ∂P, N ω {x} = 0 := by
      rw [ae_iff]
      have hm : MeasurableSet {ω | N ω {x} = 0} :=
        measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_singleton x)).comp
          hN.measurable) measurable_const
      change P {ω | N ω {x} = 0}ᶜ = 0
      rwa [prob_compl_eq_zero_iff hm]
    have hev_eq : (fun ω ↦ if X₂ ω < x ∧ x ≤ X₁ ω then (1 : ℝ≥0∞) else 0) =ᵐ[P]
        ({ω | N ω (Set.Ioi x) = 1}).indicator 1 := by
      filter_upwards [hae_char, hzero_pt] with ω ⟨_, hchar⟩ hpt
      have hIci_set : Ici x = Ioi x ∪ {x} := by
        ext y
        simp [le_iff_eq_or_lt]
      have hdisj : Disjoint (Ioi x) {x} := Set.disjoint_singleton_right.mpr (by simp)
      have hIci_Ioi : N ω (Ici x) = N ω (Ioi x) := by
        rw [hIci_set, measure_union hdisj (measurableSet_singleton x), hpt, add_zero]
      have hiff : (X₂ ω < x ∧ x ≤ X₁ ω) ↔ N ω (Ioi x) = 1 := by
        rw [← hIci_Ioi]
        exact (hchar x).symm
      by_cases hx : X₂ ω < x ∧ x ≤ X₁ ω
      · simp [hx, hiff.mp hx]
      · simp [hx, (mt hiff.mpr hx)]
    rw [lintegral_congr_ae hev_eq]
    have hm1 : MeasurableSet {ω | N ω (Ioi x) = 1} :=
      measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp hN.measurable)
        measurable_const
    rw [lintegral_indicator_one hm1]
  have htonelli : ∫⁻ ω, ENNReal.ofReal (X₁ ω - X₂ ω) ∂P = 1 := by
    rw [hlhs_swap, lintegral_lintegral_swap hf_meas.aemeasurable]
    simp_rw [hrhs_swap]
    have hcongr_real : ∀ x : ℝ, P {ω | N ω (Set.Ioi x) = 1} =
        ENNReal.ofReal (gumbelPDFReal (Real.log r) 1 x) := fun x ↦ by
      rw [← hcount_eq x, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hcongr_real]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gumbelPDFReal (Real.log r) 1)
      (ae_of_all _ (gumbelPDFReal_nonneg _ _)), integral_gumbelPDFReal_eq_one one_pos (Real.log r),
      ENNReal.ofReal_one]
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ X₁ ω - X₂ ω :=
    hae_char.mono fun ω ⟨hord, _⟩ ↦ sub_nonneg.mpr hord.le
  have hint_diff : Integrable (fun ω ↦ X₁ ω - X₂ ω) P := by
    refine ⟨(hX₁.sub hX₂).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, htonelli]
    exact ENNReal.one_lt_top
  have hval : P[fun ω ↦ X₁ ω - X₂ ω] = 1 := by
    have h0 := ofReal_integral_eq_lintegral_ofReal hint_diff hnonneg
    rw [htonelli] at h0
    exact ENNReal.ofReal_eq_one.mp h0
  exact ⟨hint_diff, hval.trans hint_rhs.symm, hint_rhs, hval⟩

/-- Void probability `P(N(x, ∞) = 0) = exp(-e^{-x}) = cdf (gumbelMeasure 0 1) x`
(lines 689–692). -/
theorem measureReal_void_Ioi_gumbelIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ}
    (hN : IsPoissonRandomMeasure P N gumbelIntensity) (x : ℝ) :
    P.real {ω | N ω (Set.Ioi x) = 0} = Real.exp (-Real.exp (-x)) ∧
      P.real {ω | N ω (Set.Ioi x) = 0} = cdf (gumbelMeasure 0 1) x := by
  have hN' : IsPoissonRandomMeasure P N (ENNReal.ofReal 1 • gumbelIntensity) := by
    simpa only [ENNReal.ofReal_one, one_smul] using hN
  have hval := measureReal_void_Ioi_smul_gumbelIntensity zero_le_one hN' x
  simp only [neg_mul, one_mul] at hval
  refine ⟨hval, ?_⟩
  rw [hval, cdf_gumbelMeasure_eq one_pos 0 x]
  simp

/-- Singleton count probability `P(N(x, ∞) = 1) = e^{-x} exp(-e^{-x}) = gumbelPDFReal 0 1 x`
(Eq. `\label{Nx1}`). -/
theorem measureReal_count_one_Ioi_gumbelIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ}
    (hN : IsPoissonRandomMeasure P N gumbelIntensity) (x : ℝ) :
    P.real {ω | N ω (Set.Ioi x) = 1} = Real.exp (-x) * Real.exp (-Real.exp (-x)) ∧
      P.real {ω | N ω (Set.Ioi x) = 1} = gumbelPDFReal 0 1 x := by
  have hN' : IsPoissonRandomMeasure P N (ENNReal.ofReal 1 • gumbelIntensity) := by
    simpa only [ENNReal.ofReal_one, one_smul] using hN
  have hval := measureReal_count_one_Ioi_smul_gumbelIntensity one_pos hN' x
  simp only [one_mul, neg_mul] at hval
  refine ⟨hval, ?_⟩
  rw [hval, gumbelPDFReal_of_pos one_pos]
  simp

/-- The largest true utility `X_{(1)} = gumbelOrderStat (N ω) 0` of a `gumbelIntensity` Poisson
random measure follows the standard Gumbel distribution `gumbelMeasure 0 1`. -/
theorem hasLaw_gumbelOrderStat_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ}
    (hN : IsPoissonRandomMeasure P N gumbelIntensity) :
    HasLaw (fun ω ↦ gumbelOrderStat (N ω) 0) (gumbelMeasure 0 1) P := by
  have hN' : IsPoissonRandomMeasure P N (ENNReal.ofReal 1 • gumbelIntensity) := by
    simpa only [ENNReal.ofReal_one, one_smul] using hN
  simpa only [Real.log_one] using hasLaw_gumbelOrderStat_zero_smul one_pos hN'

/-- Expected gap between the largest two true utilities (`Eq. \label{Nx1}`, lines 703–706):
`E[X_{(1)} - X_{(2)}] = ∫ x, P(N(x) = 1) dx = 1`. -/
theorem integral_gumbelOrderStat_zero_sub_one_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ}
    (hN : IsPoissonRandomMeasure P N gumbelIntensity) :
    Integrable (fun ω ↦ gumbelOrderStat (N ω) 0 - gumbelOrderStat (N ω) 1) P ∧
      P[fun ω ↦ gumbelOrderStat (N ω) 0 - gumbelOrderStat (N ω) 1] =
        ∫ x : ℝ, P.real {ω | N ω (Set.Ioi x) = 1} ∧
      ∫ x : ℝ, P.real {ω | N ω (Set.Ioi x) = 1} = 1 ∧
      P[fun ω ↦ gumbelOrderStat (N ω) 0 - gumbelOrderStat (N ω) 1] = 1 := by
  have hN' : IsPoissonRandomMeasure P N (ENNReal.ofReal 1 • gumbelIntensity) := by
    simpa only [ENNReal.ofReal_one, one_smul] using hN
  exact integral_gumbelOrderStat_sub_eq_smul one_pos hN'

/-! ### Shift invariance of perceived utilities -/

/-- Shifting every perception error `ξ i` by a constant `c` preserves the set of perceived-utility
maximizers (line 708). -/
theorem shift_perceived_argmax_iff {ι : Type*} (x ξ : ι → ℝ) (c : ℝ) (iStar : ι) :
    (∀ i, x i + ξ i ≤ x iStar + ξ iStar) ↔
      (∀ i, x i + (ξ i - c) ≤ x iStar + (ξ iStar - c)) :=
  forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The set of perceived-utility maximizers is unchanged by subtracting a constant `c` from every
perception error `ξ i` (line 708). -/
theorem shift_perceived_argmax_set_eq {ι : Type*} (x ξ : ι → ℝ) (c : ℝ) :
    {i : ι | ∀ j, x j + ξ j ≤ x i + ξ i} =
      {i : ι | ∀ j, x j + (ξ j - c) ≤ x i + (ξ i - c)} := by
  ext i
  exact shift_perceived_argmax_iff x ξ c i

/-- If `i₁` is the unique perceived-utility maximizer under `x + ξ` and `i₂` maximizes the shifted
perceived utilities `x + (ξ - c)`, then `i₁ = i₂` and both choices incur identical regret
`top - x i₁ = top - x i₂` relative to any benchmark value `top` (line 708). -/
theorem shift_perceived_regret_eq {ι : Type*} (x ξ : ι → ℝ) (c : ℝ) (i₁ i₂ : ι) (top : ℝ)
    (huniq : ∀ j, j ≠ i₁ → x j + ξ j < x i₁ + ξ i₁)
    (hmax₂ : ∀ j, x j + (ξ j - c) ≤ x i₂ + (ξ i₂ - c)) :
    i₁ = i₂ ∧ top - x i₁ = top - x i₂ := by
  have hle : x i₁ + ξ i₁ ≤ x i₂ + ξ i₂ := by
    have h := hmax₂ i₁
    linarith
  have heq : i₁ = i₂ := by
    by_contra hne
    exact not_lt_of_ge hle (huniq i₂ (Ne.symm hne))
  exact ⟨heq, heq ▸ rfl⟩

/-- On any nonempty finite item set, the set of achievable regrets `max_j x_j - x_i` over
perceived-utility maximizers `i` is invariant under shifting all perception errors by `c`
(line 708). -/
theorem shift_perceived_regret_image_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (x ξ : ι → ℝ) (c : ℝ) :
    (fun i ↦ Finset.univ.sup' Finset.univ_nonempty x - x i) ''
        {i : ι | ∀ j, x j + ξ j ≤ x i + ξ i} =
      (fun i ↦ Finset.univ.sup' Finset.univ_nonempty x - x i) ''
        {i : ι | ∀ j, x j + (ξ j - c) ≤ x i + (ξ i - c)} := by
  rw [shift_perceived_argmax_set_eq x ξ c]

/-! ### Bivariate marked Poisson process `(x, y)` with Gaussian perception errors -/

/-- Intensity measure `λ₂(x, y) dx dy = e^{-x} φ_σ(y - x) dx dy` on `ℝ × ℝ` of the bivariate
marked Poisson process `(true utility, perceived utility)` (lines 714–719). -/
def gumbelPerceivedIntensity (σ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity fun p ↦
    ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (p.2 - p.1))

/-- Defining equation for `gumbelPerceivedIntensity`. -/
theorem gumbelPerceivedIntensity_def (σ : ℝ) :
    gumbelPerceivedIntensity σ = (volume.prod volume).withDensity fun p ↦
      ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (p.2 - p.1)) :=
  rfl

private lemma gaussianPDFReal_sub_eq (v : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal 0 v (y - x) = gaussianPDFReal x v y := by
  simp [gaussianPDFReal]

private lemma lintegral_ofReal_gaussianPDFReal_eq_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal m v x) = 1 := by
  have h : gaussianReal m v Set.univ = 1 := measure_univ
  rw [gaussianReal_of_var_ne_zero m hv, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  simpa only [gaussianPDF_def] using h

lemma nnreal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
  intro h
  exact pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)

private lemma nnreal_sq_zero :
    (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) := by
  ext
  norm_num

lemma gaussianPDFReal_sq_zero (m x : ℝ) :
    gaussianPDFReal m (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) x = 0 := by
  rw [nnreal_sq_zero, gaussianPDFReal_zero_var]
  rfl

lemma exp_neg_mul_gaussianPDFReal_eq {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    Real.exp (-x) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y - x) =
      Real.exp (-y + σ ^ 2 / 2) *
        gaussianPDFReal (y - σ ^ 2) ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_zero]
  rw [mul_left_comm (Real.exp (-x)) _ _, ← Real.exp_add,
    mul_left_comm (Real.exp (-y + σ ^ 2 / 2)) _ _, ← Real.exp_add]
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rw [hv_coe]
  congr 2
  field_simp
  ring

private lemma measurable_gumbelPerceivedDensity (σ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (p.2 - p.1)) :=
  ((Real.measurable_exp.comp measurable_fst.neg).mul
    ((measurable_gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).comp
      (measurable_snd.sub measurable_fst))).ennreal_ofReal

/-- The first marginal (`Prod.fst`) of `gumbelPerceivedIntensity σ` (`0 < σ`) is
`gumbelIntensity`. -/
theorem map_fst_gumbelPerceivedIntensity {σ : ℝ} (hσ : 0 < σ) :
    (gumbelPerceivedIntensity σ).map Prod.fst = gumbelIntensity := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  ext A hA
  rw [Measure.map_apply measurable_fst hA, gumbelPerceivedIntensity_def,
    withDensity_apply _ (measurable_fst hA), ← lintegral_indicator (measurable_fst hA),
    lintegral_prod _ ((measurable_gumbelPerceivedDensity σ).indicator
      (measurable_fst hA)).aemeasurable,
    gumbelIntensity_def, withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    have hsec : (fun y : ℝ ↦ (Prod.fst ⁻¹' A).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 v (p.2 - p.1)))
          (x, y)) =
        fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (gaussianPDFReal x v y) := by
      ext y
      have hp : (x, y) ∈ Prod.fst ⁻¹' A := hx
      rw [Set.indicator_of_mem hp, ENNReal.ofReal_mul (Real.exp_pos _).le, gaussianPDFReal_sub_eq]
    rw [hsec, lintegral_const_mul _ ((measurable_gaussianPDFReal x v).ennreal_ofReal),
      lintegral_ofReal_gaussianPDFReal_eq_one x (nnreal_sq_ne_zero hσ), mul_one]
  · simp only [Set.indicator_of_notMem hx]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
    have hp : (x, y) ∉ Prod.fst ⁻¹' A := hx
    exact Set.indicator_of_notMem hp _

/-- The second marginal (`Prod.snd`) of `gumbelPerceivedIntensity σ` (`0 < σ`) is
`e^{σ² / 2} • gumbelIntensity`. -/
theorem map_snd_gumbelPerceivedIntensity {σ : ℝ} (hσ : 0 < σ) :
    (gumbelPerceivedIntensity σ).map Prod.snd =
      ENNReal.ofReal (Real.exp (σ ^ 2 / 2)) • gumbelIntensity := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  ext B hB
  rw [Measure.map_apply measurable_snd hB, gumbelPerceivedIntensity_def,
    withDensity_apply _ (measurable_snd hB), ← lintegral_indicator (measurable_snd hB),
    lintegral_prod_symm _ ((measurable_gumbelPerceivedDensity σ).indicator
      (measurable_snd hB)).aemeasurable,
    smul_apply, smul_eq_mul, gumbelIntensity_def, withDensity_apply _ hB,
    ← lintegral_indicator hB]
  have hcol : ∀ y : ℝ, (∫⁻ x : ℝ, (Prod.snd ⁻¹' B).indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 v (p.2 - p.1)))
        (x, y)) =
      ENNReal.ofReal (Real.exp (σ ^ 2 / 2)) *
        B.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))) y := by
    intro y
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      have hsec : (fun x : ℝ ↦ (Prod.snd ⁻¹' B).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 v (p.2 - p.1)))
            (x, y)) =
          fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-y + σ ^ 2 / 2)) *
            ENNReal.ofReal (gaussianPDFReal (y - σ ^ 2) v x) := by
        ext x
        have hp : (x, y) ∈ Prod.snd ⁻¹' B := hy
        rw [Set.indicator_of_mem hp, exp_neg_mul_gaussianPDFReal_eq hσ,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hsec, lintegral_const_mul _ ((measurable_gaussianPDFReal _ v).ennreal_ofReal),
        lintegral_ofReal_gaussianPDFReal_eq_one _ (nnreal_sq_ne_zero hσ), mul_one,
        show -y + σ ^ 2 / 2 = σ ^ 2 / 2 + -y by ring, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp only [Set.indicator_of_notMem hy, mul_zero]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
      have hp : (x, y) ∉ Prod.snd ⁻¹' B := hy
      exact Set.indicator_of_notMem hp _
  have hcol_congr : (fun y : ℝ ↦ ∫⁻ x : ℝ, (Prod.snd ⁻¹' B).indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 v (p.2 - p.1)))
        (x, y)) =
      fun y : ℝ ↦ ENNReal.ofReal (Real.exp (σ ^ 2 / 2)) *
        B.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))) y :=
    funext hcol
  have hmB : Measurable (B.indicator fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-y))) :=
    (Real.measurable_exp.comp measurable_neg).ennreal_ofReal.indicator hB
  rw [hcol_congr, lintegral_const_mul _ hmB]

/-- Equivalent translation form of the perceived-utility marginal (`0 < σ`):
`(gumbelPerceivedIntensity σ).map Prod.snd = gumbelIntensity.map (· + σ² / 2)`. -/
theorem map_snd_gumbelPerceivedIntensity_eq_map_add {σ : ℝ} (hσ : 0 < σ) :
    (gumbelPerceivedIntensity σ).map Prod.snd = gumbelIntensity.map (· + σ ^ 2 / 2) := by
  rw [map_snd_gumbelPerceivedIntensity hσ, gumbelIntensity_def,
    Measure.map_add_right_withDensity volume (fun x ↦ ENNReal.ofReal (Real.exp (-x))) (σ ^ 2 / 2)]
  ext B hB
  have hmB : Measurable (B.indicator fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-y))) :=
    (Real.measurable_exp.comp measurable_neg).ennreal_ofReal.indicator hB
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hB, withDensity_apply _ hB,
    ← lintegral_indicator hB, ← lintegral_indicator hB, ← lintegral_const_mul _ hmB]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ B
  · simp only [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · simp [hy]

instance instNullSingletonClassGumbelPerceivedIntensity (σ : ℝ) :
    NullSingletonClass (gumbelPerceivedIntensity σ) :=
  ⟨fun p ↦ withDensity_absolutelyContinuous (volume.prod volume) _ (measure_singleton p)⟩

instance instSigmaFiniteGumbelPerceivedIntensity (σ : ℝ) :
    SigmaFinite (gumbelPerceivedIntensity σ) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hzero : gumbelPerceivedIntensity 0 = 0 := by
      have h0 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1) *
          gaussianPDFReal 0 ⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ (p.2 - p.1))) = 0 := by
        ext p
        change ENNReal.ofReal (Real.exp (-p.1) *
          gaussianPDFReal 0 (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) (p.2 - p.1)) = 0
        rw [gaussianPDFReal_sq_zero]
        simp
      rw [gumbelPerceivedIntensity_def, h0, withDensity_zero]
    rw [hzero]
    infer_instance
  · have hσ' : 0 < |σ| := abs_pos.mpr hσ
    have heq : gumbelPerceivedIntensity |σ| = gumbelPerceivedIntensity σ := by
      simp [gumbelPerceivedIntensity_def, sq_abs]
    have hmap : (gumbelPerceivedIntensity σ).map Prod.fst = gumbelIntensity := by
      rw [← heq]
      exact map_fst_gumbelPerceivedIntensity hσ'
    refine ⟨⟨⟨fun n : ℕ ↦ Prod.fst ⁻¹' Ioi (-(n : ℝ)), fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
    · rw [← Measure.map_apply measurable_fst measurableSet_Ioi, hmap]
      exact gumbelIntensity_Ioi_lt_top _
    · ext p
      simp only [mem_iUnion, mem_preimage, mem_Ioi, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-p.1)
      exact ⟨n, by linarith⟩

/-- Projecting a bivariate Poisson random measure with intensity `gumbelPerceivedIntensity σ`
(`0 < σ`) onto the first coordinate yields a Poisson random measure with intensity
`gumbelIntensity`. -/
theorem isPoissonRandomMeasure_fst_gumbelIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    IsPoissonRandomMeasure P (fun ω ↦ (N₂ ω).map Prod.fst) gumbelIntensity :=
  map_fst_gumbelPerceivedIntensity hσ ▸ hN₂.map measurable_fst

/-- Projecting a bivariate Poisson random measure with intensity `gumbelPerceivedIntensity σ`
(`0 < σ`) onto the second coordinate yields a Poisson random measure with shifted Gumbel
intensity `e^{σ² / 2} • gumbelIntensity`. -/
theorem isPoissonRandomMeasure_snd_gumbelIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    IsPoissonRandomMeasure P (fun ω ↦ (N₂ ω).map Prod.snd)
      (ENNReal.ofReal (Real.exp (σ ^ 2 / 2)) • gumbelIntensity) :=
  map_snd_gumbelPerceivedIntensity hσ ▸ hN₂.map measurable_snd

/-- The largest perceived utility `Y_{(1)}` has shifted Gumbel law `gumbelMeasure (σ² / 2) 1`,
with mean `σ² / 2 + γ`. -/
theorem hasLaw_perceivedMax_gumbelMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    HasLaw (fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.snd) 0)
      (gumbelMeasure (σ ^ 2 / 2) 1) P ∧
      P[fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.snd) 0] =
        σ ^ 2 / 2 + Real.eulerMascheroniConstant := by
  have hlaw := hasLaw_gumbelOrderStat_zero_smul (Real.exp_pos (σ ^ 2 / 2))
    (isPoissonRandomMeasure_snd_gumbelIntensity hσ hN₂)
  rw [Real.log_exp] at hlaw
  refine ⟨hlaw, ?_⟩
  rw [hlaw.integral_eq, integral_id_gumbelMeasure one_pos]
  simp

/-- The expected gap `E[Y_{(1)} - Y_{(2)}]` between the largest two perceived utilities equals `1`,
independently of `σ > 0`. -/
theorem integral_perceivedMax_sub_second_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) :
    Integrable (fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.snd) 0 -
        gumbelOrderStat ((N₂ ω).map Prod.snd) 1) P ∧
      P[fun ω ↦ gumbelOrderStat ((N₂ ω).map Prod.snd) 0 -
        gumbelOrderStat ((N₂ ω).map Prod.snd) 1] = 1 := by
  have h := integral_gumbelOrderStat_sub_eq_smul (Real.exp_pos (σ ^ 2 / 2))
    (isPoissonRandomMeasure_snd_gumbelIntensity hσ hN₂)
  exact ⟨h.1, h.2.2.2⟩

/-! ### Interval maximum survival and density formulas -/

private lemma measureReal_Ioi_gaussianReal_zero_eq_one_sub_cdf {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    (gaussianReal 0 v).real (Set.Ioi z) = 1 - cdf (gaussianReal 0 v) z := by
  rw [measureReal_Ioi_gaussianReal_eq_cdf 0 hv z, zero_sub, neg_div,
    cdf_gaussianReal_zero_one_neg]
  have hstd := cdf_gaussianReal_eq_cdf_zero_one 0 hv z
  rw [sub_zero] at hstd
  rw [hstd]

private lemma gaussianReal_Ioi_eq_ofReal_one_sub_cdf {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    gaussianReal 0 v (Set.Ioi z) = ENNReal.ofReal (1 - cdf (gaussianReal 0 v) z) := by
  rw [← measureReal_Ioi_gaussianReal_zero_eq_one_sub_cdf hv z, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma lintegral_Ioi_gaussianPDFReal_eq {v : ℝ≥0} (hv : v ≠ 0) (u y : ℝ) :
    ∫⁻ y' in Set.Ioi y, ENNReal.ofReal (gaussianPDFReal u v y') =
      ENNReal.ofReal (1 - cdf (gaussianReal 0 v) (y - u)) := by
  have hmap_sub : (∫⁻ y' in Set.Ioi y, ENNReal.ofReal (gaussianPDFReal u v y')) =
      ∫⁻ z in Set.Ioi (y - u), ENNReal.ofReal (gaussianPDFReal 0 v z) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    let g : ℝ → ℝ≥0∞ := (Set.Ioi (y - u)).indicator (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 v z))
    have hg : Measurable g := ((measurable_gaussianPDFReal 0 v).ennreal_ofReal).indicator
      measurableSet_Ioi
    have hcomp := (measurePreserving_sub_right volume u).lintegral_comp hg
    have hind : (fun z ↦ g (z - u)) =
        (Set.Ioi y).indicator (fun z ↦ ENNReal.ofReal (gaussianPDFReal u v z)) := by
      ext z
      by_cases hz : y < z
      · simp only [g, hz, mem_Ioi, lt_sub_iff_add_lt, sub_add_cancel, indicator_of_mem]
        rw [gaussianPDFReal_sub_eq]
      · simp only [g, hz, mem_Ioi, lt_sub_iff_add_lt, sub_add_cancel, not_false_eq_true,
          indicator_of_notMem]
    rw [← hcomp]
    simp only [hind]
  rw [hmap_sub, ← gaussianReal_Ioi_eq_ofReal_one_sub_cdf hv (y - u),
    gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Ioi]
  congr 1

private lemma gumbelPerceivedIntensity_strip_lintegral {σ : ℝ} (hσ : 0 < σ) {I : Set ℝ}
    (hI : MeasurableSet I) (y : ℝ) :
    gumbelPerceivedIntensity σ (I ×ˢ Set.Ici y) =
      ∫⁻ u in I, ENNReal.ofReal (Real.exp (-u) *
        (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  have hf : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 v (p.2 - p.1)) :=
    measurable_gumbelPerceivedDensity σ
  rw [gumbelPerceivedIntensity_def, withDensity_apply _ (hI.prod measurableSet_Ici),
    ← lintegral_indicator (hI.prod measurableSet_Ici),
    lintegral_prod _ (hf.indicator (hI.prod measurableSet_Ici)).aemeasurable,
    ← lintegral_indicator hI]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ I
  · simp only [Set.indicator_of_mem hu]
    have hset : (fun y' : ℝ ↦ (I ×ˢ Set.Ici y).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1) * gaussianPDFReal 0 v (p.2 - p.1)))
          (u, y')) =
        (Set.Ici y).indicator (fun y' : ℝ ↦
          ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (gaussianPDFReal u v y')) := by
      ext y'
      by_cases hy' : y' ∈ Set.Ici y
      · have hp : (u, y') ∈ I ×ˢ Set.Ici y := ⟨hu, hy'⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hy',
          ENNReal.ofReal_mul (Real.exp_pos _).le, gaussianPDFReal_sub_eq]
      · have hp : (u, y') ∉ I ×ˢ Set.Ici y := fun h ↦ hy' h.2
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hy']
    rw [hset, lintegral_indicator measurableSet_Ici,
      lintegral_const_mul _ ((measurable_gaussianPDFReal u v).ennreal_ofReal),
      setLIntegral_congr Ioi_ae_eq_Ici.symm, lintegral_Ioi_gaussianPDFReal_eq hv u y,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  · simp only [Set.indicator_of_notMem hu]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y' ↦ ?_)
    have hp : (u, y') ∉ I ×ˢ Set.Ici y := fun h ↦ hu h.1
    exact Set.indicator_of_notMem hp _

/-- Global Lebesgue integrability of `u ↦ e^{-u} (1 - Φ_σ(y - u))`. -/
theorem integrable_exp_neg_mul_one_sub_cdf_gaussianReal {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Integrable (fun u ↦ Real.exp (-u) *
      (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) volume := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hfin : gumbelPerceivedIntensity σ (Set.univ ×ˢ Set.Ici y) < ⊤ := by
    have hpre : (Set.univ : Set ℝ) ×ˢ Set.Ici y = Prod.snd ⁻¹' Set.Ici y := by ext; simp
    rw [hpre, ← Measure.map_apply measurable_snd measurableSet_Ici,
      map_snd_gumbelPerceivedIntensity hσ, smul_apply, smul_eq_mul, gumbelIntensity_Ici]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hlint : (∫⁻ u, ENNReal.ofReal (Real.exp (-u) *
      (1 - cdf (gaussianReal 0 v) (y - u)))) =
      gumbelPerceivedIntensity σ (Set.univ ×ˢ Set.Ici y) := by
    rw [gumbelPerceivedIntensity_strip_lintegral hσ MeasurableSet.univ y, Measure.restrict_univ]
  have hmeas : Measurable (fun u ↦ Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u))) :=
    (Real.measurable_exp.comp measurable_neg).mul
      (measurable_const.sub ((cdf (gaussianReal 0 v)).mono.measurable.comp
        (measurable_const.sub measurable_id)))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnonneg : ∀ u, 0 ≤ Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u)) := fun u ↦
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (cdf_le_one _ _))
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg), hlint]
  exact hfin

/-- Intensity of a strip `I ×ˢ Set.Ici y` under `gumbelPerceivedIntensity σ` (`0 < σ`). -/
theorem gumbelPerceivedIntensity_prod_Ici {σ : ℝ} (hσ : 0 < σ) {I : Set ℝ}
    (hI : MeasurableSet I) (y : ℝ) :
    gumbelPerceivedIntensity σ (I ×ˢ Set.Ici y) =
      ENNReal.ofReal (∫ u in I, Real.exp (-u) *
        (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hint := (integrable_exp_neg_mul_one_sub_cdf_gaussianReal hσ y).integrableOn (s := I)
  have hnonneg : ∀ᵐ u ∂volume.restrict I,
      0 ≤ Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u)) :=
    ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (cdf_le_one _ _))
  rw [gumbelPerceivedIntensity_strip_lintegral hσ hI y,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg]

/-- Maximum perceived utility survival probability over any measurable true-utility set `I`
(lines 729–730): `P(M_I < y) = exp (- ∫_{I} e^{-u} (1 - Φ_σ(y - u)) du)`. -/
theorem measureReal_void_prod_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ))
    {I : Set ℝ} (hI : MeasurableSet I) (y : ℝ) :
    P.real {ω | N₂ ω (I ×ˢ Set.Ici y) = 0} =
      Real.exp (- ∫ u in I, Real.exp (-u) *
        (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvoid := hN₂.voidProb_eq (A := I ×ˢ Set.Ici y) (hI.prod measurableSet_Ici)
  rw [Measure.voidProb_def, gumbelPerceivedIntensity_prod_Ici hσ hI y] at hvoid
  have hnonneg : 0 ≤ ∫ u in I, Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u)) :=
    setIntegral_nonneg hI fun u _ ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (cdf_le_one _ _))
  have hreal := congrArg ENNReal.toReal hvoid
  rw [← measureReal_def, toReal_coe_expNeg_ofReal hnonneg] at hreal
  exact hreal

private lemma exp_neg_two_mul_gaussianPDFReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    Real.exp (-2 * t) * gaussianPDFReal m v t =
      Real.exp (2 * (v : ℝ) - 2 * m) * gaussianPDFReal (m - 2 * (v : ℝ)) v t := by
  have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [gaussianPDFReal_def, gaussianPDFReal_def,
    mul_left_comm (Real.exp (-2 * t)) _ _, ← Real.exp_add,
    mul_left_comm (Real.exp (2 * (v : ℝ) - 2 * m)) _ _, ← Real.exp_add]
  congr 2
  field_simp
  ring

lemma cdf_gaussianReal_le_exp (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x ≤ Real.exp (2 * (v : ℝ) - 2 * m) * Real.exp (2 * x) := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral m hv,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hint_shift : Integrable
      (fun t ↦ Real.exp (2 * (v : ℝ) - 2 * m) * gaussianPDFReal (m - 2 * (v : ℝ)) v t) :=
    (integrable_gaussianPDFReal (m - 2 * (v : ℝ)) v).const_mul _
  have hle : ∫ t in Set.Iic x, gaussianPDFReal m v t ≤
      Real.exp (2 * x) * ∫ t in Set.Iic x,
        Real.exp (2 * (v : ℝ) - 2 * m) * gaussianPDFReal (m - 2 * (v : ℝ)) v t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_gaussianPDFReal m v).integrableOn
      (hint_shift.const_mul (Real.exp (2 * x))).integrableOn measurableSet_Iic fun t ht ↦ ?_
    rw [← exp_neg_two_mul_gaussianPDFReal_eq m hv t, ← mul_assoc, ← Real.exp_add]
    have hexp : 1 ≤ Real.exp (2 * x + -2 * t) :=
      Real.one_le_exp (by linarith [mem_Iic.mp ht])
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_right hexp (gaussianPDFReal_nonneg m v t)
  have huniv : ∫ t in Set.Iic x,
      Real.exp (2 * (v : ℝ) - 2 * m) * gaussianPDFReal (m - 2 * (v : ℝ)) v t ≤
      Real.exp (2 * (v : ℝ) - 2 * m) := by
    calc ∫ t in Set.Iic x,
          Real.exp (2 * (v : ℝ) - 2 * m) * gaussianPDFReal (m - 2 * (v : ℝ)) v t
        ≤ ∫ t, Real.exp (2 * (v : ℝ) - 2 * m) * gaussianPDFReal (m - 2 * (v : ℝ)) v t :=
          setIntegral_le_integral hint_shift
            (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
      _ = Real.exp (2 * (v : ℝ) - 2 * m) := by
          rw [integral_const_mul, integral_gaussianPDFReal_eq_one (m - 2 * (v : ℝ)) hv, mul_one]
  calc ∫ t in Set.Iic x, gaussianPDFReal m v t
      ≤ Real.exp (2 * x) * Real.exp (2 * (v : ℝ) - 2 * m) :=
        hle.trans (mul_le_mul_of_nonneg_left huniv (Real.exp_pos _).le)
    _ = Real.exp (2 * (v : ℝ) - 2 * m) * Real.exp (2 * x) := mul_comm _ _

private lemma one_sub_cdf_gaussianReal_le_exp {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    1 - cdf (gaussianReal 0 v) z ≤ Real.exp (2 * (v : ℝ)) * Real.exp (-2 * z) := by
  have hsym : 1 - cdf (gaussianReal 0 v) z = cdf (gaussianReal 0 v) (-z) := by
    rw [cdf_gaussianReal_eq_cdf_zero_one 0 hv z, cdf_gaussianReal_eq_cdf_zero_one 0 hv (-z),
      sub_zero, sub_zero, neg_div, cdf_gaussianReal_zero_one_neg]
  rw [hsym]
  simpa using cdf_gaussianReal_le_exp 0 hv (-z)

lemma tendsto_mul_exp_atBot (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ |x| ^ n * Real.exp (a * x)) atBot (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop ha |>.comp tendsto_neg_atBot_atTop)
  have h0 : Tendsto (fun x : ℝ ↦ (a ^ n)⁻¹ * ((a * -x) ^ n * Real.exp (-(a * -x))))
      atBot (𝓝 ((a ^ n)⁻¹ * 0)) := h.const_mul _
  rw [mul_zero] at h0
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h0.congr' ?_)
  filter_upwards [Iic_mem_atBot (0 : ℝ)] with x (hx : x ≤ 0)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonpos hx, mul_pow, show -(a * -x) = a * x by ring]
  field_simp [ha.ne']

/-- Closed-form left-tail integral of `e^{-u} φ_σ(y - u)` over `(-∞, x]` (`0 < σ`). -/
theorem integral_Iic_exp_neg_mul_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    ∫ u in Set.Iic x, Real.exp (-u) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y - u) =
      Real.exp (-y + σ ^ 2 / 2) *
        (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2)) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  have hcongr : ∀ u, Real.exp (-u) * gaussianPDFReal 0 v (y - u) =
      Real.exp (-y + σ ^ 2 / 2) * gaussianPDFReal (y - σ ^ 2) v u :=
    fun u ↦ exp_neg_mul_gaussianPDFReal_eq hσ u y
  simp_rw [hcongr]
  rw [integral_const_mul, integral_Iic_gaussianPDFReal (y - σ ^ 2) hv x,
    ← cdf_gaussianReal_eq (y - σ ^ 2) hv x, cdf_gaussianReal_eq_cdf_zero_one (y - σ ^ 2) hv x,
    show (x - (y - σ ^ 2)) / √(v : ℝ) = -((y - x - σ ^ 2) / √(v : ℝ)) by ring,
    cdf_gaussianReal_zero_one_neg]
  have hstd := cdf_gaussianReal_eq_cdf_zero_one 0 hv (y - x - σ ^ 2)
  rw [sub_zero] at hstd
  rw [hstd]

/-- Closed-form left-tail integral of `e^{-u} (1 - Φ_σ(y - u))` over `(-∞, x]` (`0 < σ`). -/
theorem integral_Iic_exp_neg_mul_one_sub_cdf {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    ∫ u in Set.Iic x, Real.exp (-u) *
      (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u)) =
      -Real.exp (-x) * (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x)) +
        Real.exp (-y + σ ^ 2 / 2) *
          (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2)) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u))
  let F' : ℝ → ℝ := fun u ↦
    Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u)) -
      Real.exp (-u) * gaussianPDFReal 0 v (y - u)
  have hderiv : ∀ u ∈ Set.Iic x, HasDerivAt F (F' u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-u)) u := by
      convert ((hasDerivAt_neg u).exp).neg using 1
      ring
    have h2 : HasDerivAt (fun t ↦ 1 - cdf (gaussianReal 0 v) (y - t))
        (gaussianPDFReal 0 v (y - u)) u := by
      have hc := (hasDerivAt_cdf_gaussianReal 0 hv (y - u)).comp u ((hasDerivAt_id u).const_sub y)
      convert hc.const_sub 1 using 1
      · ext t
        simp [sub_eq_add_neg]
      · simp
    convert h1.mul h2 using 1
    ring
  have hint_g1 : IntegrableOn (fun u ↦ Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u)))
      (Set.Iic x) :=
    (integrable_exp_neg_mul_one_sub_cdf_gaussianReal hσ y).integrableOn
  have hint_g2 : IntegrableOn (fun u ↦ Real.exp (-u) * gaussianPDFReal 0 v (y - u))
      (Set.Iic x) := by
    have hcongr : (fun u ↦ Real.exp (-u) * gaussianPDFReal 0 v (y - u)) =
        fun u ↦ Real.exp (-y + σ ^ 2 / 2) * gaussianPDFReal (y - σ ^ 2) v u :=
      funext fun u ↦ exp_neg_mul_gaussianPDFReal_eq hσ u y
    rw [hcongr]
    exact ((integrable_gaussianPDFReal (y - σ ^ 2) v).const_mul _).integrableOn
  have hbot : Tendsto F atBot (𝓝 0) := by
    have hbd := (tendsto_mul_exp_atBot 1 one_pos 0).const_mul (Real.exp (2 * (v : ℝ) - 2 * y))
    rw [mul_zero] at hbd
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun u ↦ ?_) hbd)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
    have hch := one_sub_cdf_gaussianReal_le_exp hv (y - u)
    calc Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u))
        ≤ Real.exp (-u) * (Real.exp (2 * (v : ℝ)) * Real.exp (-2 * (y - u))) :=
          mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
      _ = Real.exp (2 * (v : ℝ) - 2 * y) * (|u| ^ 0 * Real.exp (1 * u)) := by
          simp only [pow_zero, one_mul, ← Real.exp_add]
          congr 1
          ring
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv (hint_g1.sub hint_g2) hbot
  simp only [F, F', sub_zero] at hftc
  rw [integral_sub hint_g1 hint_g2] at hftc
  have h2 := integral_Iic_exp_neg_mul_gaussianPDFReal hσ x y
  linarith

lemma hasDerivAt_one_sub_cdf_sub {v : ℝ≥0} (hv : v ≠ 0) (c y : ℝ) :
    HasDerivAt (fun t ↦ 1 - cdf (gaussianReal 0 v) (t - c)) (-gaussianPDFReal 0 v (y - c)) y := by
  have hc := (hasDerivAt_cdf_gaussianReal 0 hv (y - c)).comp y ((hasDerivAt_id y).sub_const c)
  convert hc.const_sub 1 using 1
  · ext t; simp [sub_eq_add_neg]
  · simp

lemma hasDerivAt_exp_neg_add_const (c y : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-t + c)) (-Real.exp (-y + c)) y := by
  convert ((hasDerivAt_neg y).add_const c).exp using 1; ring

/-- Derivative of the interval-maximum CDF `y ↦ P(M_{(-∞, x]} < y)` (line 731):
`d/dy P(M_{(-∞, x]} < y) = P(M_{(-∞, x]} < y) * ∫_{(-∞, x]} e^{-u} φ_σ(y - u) du`. -/
theorem hasDerivAt_measureReal_void_Iic_prod_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₂ : Ω → Measure (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hN₂ : IsPoissonRandomMeasure P N₂ (gumbelPerceivedIntensity σ)) (x y : ℝ) :
    HasDerivAt (fun t ↦ P.real {ω | N₂ ω (Set.Iic x ×ˢ Set.Ici t) = 0})
      (P.real {ω | N₂ ω (Set.Iic x ×ˢ Set.Ici y) = 0} *
        ∫ u in Set.Iic x, Real.exp (-u) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y - u)) y := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  have heq : (fun t ↦ P.real {ω | N₂ ω (Set.Iic x ×ˢ Set.Ici t) = 0}) =
      fun t ↦ Real.exp (-(-Real.exp (-x) * (1 - cdf (gaussianReal 0 v) (t - x)) +
        Real.exp (-t + σ ^ 2 / 2) * (1 - cdf (gaussianReal 0 v) (t - x - σ ^ 2)))) := by
    ext t
    rw [measureReal_void_prod_Ici hσ hN₂ measurableSet_Iic t,
      integral_Iic_exp_neg_mul_one_sub_cdf hσ x t]
  have hval := congrFun heq y
  rw [heq, hval]
  have h1 : HasDerivAt (fun t ↦ -Real.exp (-x) * (1 - cdf (gaussianReal 0 v) (t - x)))
      (Real.exp (-x) * gaussianPDFReal 0 v (y - x)) y := by
    convert (hasDerivAt_one_sub_cdf_sub hv x y).const_mul (-Real.exp (-x)) using 1; ring
  have h2 : HasDerivAt
      (fun t ↦ Real.exp (-t + σ ^ 2 / 2) * (1 - cdf (gaussianReal 0 v) (t - x - σ ^ 2)))
      (-Real.exp (-y + σ ^ 2 / 2) * (1 - cdf (gaussianReal 0 v) (y - x - σ ^ 2)) -
        Real.exp (-y + σ ^ 2 / 2) * gaussianPDFReal 0 v (y - x - σ ^ 2)) y := by
    convert (hasDerivAt_exp_neg_add_const (σ ^ 2 / 2) y).mul
      (hasDerivAt_one_sub_cdf_sub hv (x + σ ^ 2) y) using 1
    · ext t; simp [sub_sub]
    · simp only [sub_sub]; ring
  have hcancel : Real.exp (-x) * gaussianPDFReal 0 v (y - x) =
      Real.exp (-y + σ ^ 2 / 2) * gaussianPDFReal 0 v (y - x - σ ^ 2) := by
    have hsq := exp_neg_mul_gaussianPDFReal_eq hσ x y
    change Real.exp (-x) * gaussianPDFReal 0 v (y - x) =
        Real.exp (-y + σ ^ 2 / 2) * gaussianPDFReal (y - σ ^ 2) v x at hsq
    rw [hsq]; congr 1
    rw [gaussianPDFReal_def, gaussianPDFReal_def]; simp only [sub_zero]; congr 2; ring
  have hG : HasDerivAt
      (fun t ↦ -(-Real.exp (-x) * (1 - cdf (gaussianReal 0 v) (t - x)) +
        Real.exp (-t + σ ^ 2 / 2) * (1 - cdf (gaussianReal 0 v) (t - x - σ ^ 2))))
      (Real.exp (-y + σ ^ 2 / 2) * (1 - cdf (gaussianReal 0 v) (y - x - σ ^ 2))) y := by
    convert (h1.add h2).neg using 1; linarith
  convert hG.exp using 1
  rw [integral_Iic_exp_neg_mul_gaussianPDFReal hσ x y]

end Papers.arxiv_2312_10331

