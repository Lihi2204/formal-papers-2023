module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Xingqi Zhang,
   "Revealing the Impact of Beamforming in ISAC", arXiv:2307.15023 (v1),
   https://arxiv.org/abs/2307.15023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15023/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_2307_15023.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.InformationTheory.Entropy.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Extreme ISAC Beamforming Designs: Communications-Centric and Sensing-Centric Analysis

Formalization of Sections III-A and III-B (and Appendices B and C) of Ouyang, Liu, and Zhang,
*Revealing the Impact of Beamforming in ISAC* (`arXiv:2307.15023v1`), covering the
communications-centric (C-C) and sensing-centric (S-C) extreme beamforming designs under standard
Lean axioms.

## Main declarations

- `ccBeamformer_norm_eq_one`, `commRate_ccBeamformer`, `commRate_le_ccInstCommRate`,
  `integrable_ccInstCommRate`: optimality and integrability of the C-C beamformer.
- `ccErgodicCommRate_eq_expIntegralE1`, `ccErgodicCommRate_eq`,
  `digamma_nat_eq_digamma_one_add_harmonic`, `tendsto_ccErgodicCommRate_sub_asymp`,
  `tendsto_ccErgodicCommRate_div_logb`, `tendsto_ccErgodicCommRate_sub_offset`: exact C-C ergodic
  communication rate, high-SNR asymptotic expansion, slope, and power offset.
- `ccOutageProb_eq_regularizedGamma`, `ccOutageProb_eq_lowerIncompleteGamma_div`,
  `tendsto_ccOutageProb_asymp`, `tendsto_ccOutageProb_diversityOrder`: exact C-C outage
  probability, high-SNR approximation, and diversity order `M`.
- `integrable_ccInstSensingRate`, `tendsto_ccAvgSensingRate_sub_asymp`,
  `tendsto_ccAvgSensingRate_div_logb`, `tendsto_ccAvgSensingRate_sub_offset`: high-SNR average
  sensing rate, slope `L⁻¹`, and power offset in the C-C design.
- `scBeamformer_norm_eq_one`, `sensingRate_scBeamformer`, `sensingRate_le_scSensingRate`,
  `scSensingRate_eq`, `tendsto_scSensingRate_sub_asymp`, `tendsto_scSensingRate_div_logb`,
  `tendsto_scSensingRate_sub_offset`: exact and high-SNR sensing rate in the S-C design.
- `ccSensingPowerOffset_sub_scSensingPowerOffset`, `strictMonoOn_harmonic_div_log_two`,
  `ccSensingPowerOffset_sub_scSensingPowerOffset_lt_of_lt`: comparison of C-C and S-C sensing
  power offsets.
- `integrable_scInstCommRate`, `scErgodicCommRate_eq_ccErgodicCommRate_one`,
  `scErgodicCommRate_eq`, `tendsto_scErgodicCommRate_sub_asymp`,
  `tendsto_scErgodicCommRate_div_logb`, `tendsto_scErgodicCommRate_sub_offset`: exact and
  high-SNR communication rate in the S-C design.
- `scOutageProb_eq_ccOutageProb_one`, `scOutageProb_eq`, `tendsto_scOutageProb_asymp`,
  `tendsto_scOutageProb_diversityOrder`: exact and high-SNR outage probability and unit diversity
  order in the S-C design.
- `scCommPowerOffset_sub_ccCommPowerOffset`, `scCommPowerOffset_sub_ccCommPowerOffset_eq_sum`,
  `strictMonoOn_scCommPowerOffset_sub_ccCommPowerOffset`: comparison of S-C and C-C communication
  power offsets.

## Source correspondence

- `Manuscript.tex`, Sections III-A–III-B (`C_C_Beamforming_Vector`,
  Theorems 1–6, Remarks 1–8) and Appendices B–C.
-/

namespace Papers.arxiv_2307_15023

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Topology

public section

/-! ### Private Analytic and Measure-Theoretic Helpers -/

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log 2 ≠ 0 :=
  log_two_pos.ne'

private lemma norm_inner_real_smul_left {M : ℕ} (r : ℝ) (u v : EuclideanSpace ℂ (Fin M)) :
    ‖inner ℂ (r • u) v‖ = |r| * ‖inner ℂ u v‖ := by
  rw [← algebraMap_smul ℂ r u, inner_smul_left]
  simp

private lemma norm_inner_normalize_self {M : ℕ} {v : EuclideanSpace ℂ (Fin M)} (hv : v ≠ 0) :
    ‖inner ℂ ((‖v‖⁻¹ : ℝ) • v) v‖ = ‖v‖ := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_inner_real_smul_left, abs_inv, abs_norm, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, sq, inv_mul_cancel_left₀ hpos.ne']

private lemma tendsto_sum_range {α : Type*} {l : Filter α} (n : ℕ) (f : ℕ → α → ℝ) (g : ℕ → ℝ)
    (hf : ∀ i < n, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ Finset.range n, f i x) l (𝓝 (∑ i ∈ Finset.range n, g i)) := by
  induction n with
  | zero => simpa using tendsto_const_nhds
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf n (Nat.lt_succ_self n))

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ i < n, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ Finset.range n, f i x) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).fun_add (hf n (Nat.lt_succ_self n))

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ i < n, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ Finset.range n, f i x ∂μ) = ∑ i ∈ Finset.range n, ∫ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [MeasureTheory.integral_add
      (integrable_sum_range n f fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
      (hf n (Nat.lt_succ_self n)),
      ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)]

private lemma intervalIntegral_sum_range (n : ℕ) (f : ℕ → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i < n, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ Finset.range n, f i x) = ∑ i ∈ Finset.range n, ∫ x in a..b, f i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ Finset.range n, f i x) volume a b := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact (ihm fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add
          (hf m (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))
    rw [intervalIntegral.integral_add hsum (hf n (Nat.lt_succ_self n)),
      ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)]

private lemma integrable_log_one_add_mul_gammaMeasure {a r c : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : 0 ≤ c) :
    Integrable (fun x : ℝ ↦ Real.log (1 + c * x)) (gammaMeasure a r) := by
  have hdom : Integrable (fun x : ℝ ↦ c * x) (gammaMeasure a r) := by
    have hpow := TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
    simpa [pow_one] using hpow.const_mul c
  refine hdom.mono' ?_ ?_
  · exact (Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))
      |>.aestronglyMeasurable
  · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
    have hcx : 0 ≤ c * x := mul_nonneg hc hx.le
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + c * x by linarith)]

private lemma hasDerivAt_neg_exp_mul_taylor (k : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ -Real.exp (-s) * ∑ j ∈ Finset.range (k + 1), s ^ j / (j.factorial : ℝ))
      (t ^ k / (k.factorial : ℝ) * Real.exp (-t)) t := by
  set S : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (k + 1), s ^ j / (j.factorial : ℝ)
  set S' : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range k, s ^ j / (j.factorial : ℝ)
  have hS : HasDerivAt S (S' t) t := by
    have hsum : HasDerivAt S
        (∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) / (j.factorial : ℝ)) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      exact (hasDerivAt_pow j t).div_const (j.factorial : ℝ)
    convert hsum using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, S']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hj]
  have hexp : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
    have h1 := ((hasDerivAt_id t).fun_neg.exp).fun_neg
    simpa using h1
  convert hexp.fun_mul hS using 1
  have hdiff : S t - S' t = t ^ k / (k.factorial : ℝ) := by
    simp only [S, S', Finset.sum_range_succ, add_sub_cancel_left]
  calc
    t ^ k / (k.factorial : ℝ) * Real.exp (-t)
        = (S t - S' t) * Real.exp (-t) := by rw [hdiff]
    _ = Real.exp (-t) * S t + -Real.exp (-t) * S' t := by ring

private lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-t)) (Ioi 0) := by
  have h := TauCeti.Probability.integrable_pow_gammaMeasure (a := 1) (r := 1)
    zero_lt_one zero_lt_one m
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi zero_lt_one zero_lt_one] at h
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul, smul_eq_mul]
  ring

private lemma integral_pow_mul_exp_neg_Ioi (m : ℕ) :
    (∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-t)) = (m.factorial : ℝ) := by
  have hG := Real.Gamma_eq_integral (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hG
  rw [hG]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private lemma integrableOn_pow_mul_exp_neg_div_add_Ioi (j : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ j * Real.exp (-t) / (t + a)) (Ioi 0) := by
  refine ((integrableOn_pow_mul_exp_neg_Ioi j).div_const a).mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ ↦ t ^ j * Real.exp (-t) / (t + a)) :=
      (((continuous_pow j).mul (Real.continuous_exp.comp continuous_neg)).measurable).div
        (measurable_id.add measurable_const)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hta : 0 < t + a := add_pos ht0 ha
    have hnn : 0 ≤ t ^ j * Real.exp (-t) := mul_nonneg (pow_nonneg ht0.le j) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (div_nonneg hnn hta.le)]
    exact div_le_div_of_nonneg_left hnn ha (by linarith)

private lemma integral_exp_neg_div_add_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) / (t + a)) = Real.exp a * Real.expIntegralE1 a := by
  rw [Real.expIntegralE1_apply]
  have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t + a)) / (t + a)) (Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a) * (t ^ 0 * Real.exp (-t) / (t + a)))
        (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_div_add_Ioi 0 ha).const_mul (Real.exp (-a))
    refine h0.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [pow_zero, one_mul, neg_add, Real.exp_add]
    ring
  have hL : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.exp (-(t + a)) / (t + a)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(t + a)) / (t + a))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_t tendsto_id
  have hR : Tendsto (fun R : ℝ ↦ ∫ u in a..(R + a), Real.exp (-u) / u) atTop
      (𝓝 (∫ u in Ioi a, Real.exp (-u) / u)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi a (Real.integrableOn_exp_neg_div_Ioi ha)
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hshift : (∫ u in Ioi a, Real.exp (-u) / u) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t + a)) / (t + a) := by
    refine tendsto_nhds_unique hR (hL.congr fun R ↦ ?_)
    simpa [zero_add] using
      intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ Real.exp (-u) / u) a (a := 0) (b := R)
  rw [hshift, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : Real.exp a * Real.exp (-(t + a)) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_div_assoc', hexp]

private lemma integral_pow_mul_exp_neg_div_add_Ioi (j : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), t ^ j * Real.exp (-t) / (t + a)) =
      (-a) ^ j * (Real.exp a * Real.expIntegralE1 a +
        ∑ i ∈ Finset.Icc 1 j, ((i - 1).factorial : ℝ) * (-a) ^ (-(i : ℤ))) := by
  have hne : -a ≠ 0 := neg_ne_zero.mpr ha.ne'
  have hdecomp : ∀ t ∈ Ioi (0 : ℝ),
      t ^ j * Real.exp (-t) / (t + a) =
        (-a) ^ j * (Real.exp (-t) / (t + a)) +
          ∑ m ∈ Finset.range j, (-a) ^ (j - 1 - m) * (t ^ m * Real.exp (-t)) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hta : t + a ≠ 0 := (add_pos ht0 ha).ne'
    have hgeom : (t - (-a)) * ∑ m ∈ Finset.range j, t ^ m * (-a) ^ (j - 1 - m) =
        t ^ j - (-a) ^ j := by
      have h := geom_sum₂_mul t (-a) j
      linarith
    have hpoly : t ^ j =
        (-a) ^ j + (t + a) * ∑ m ∈ Finset.range j, (-a) ^ (j - 1 - m) * t ^ m := by
      have hcomm : ∑ m ∈ Finset.range j, (-a) ^ (j - 1 - m) * t ^ m =
          ∑ m ∈ Finset.range j, t ^ m * (-a) ^ (j - 1 - m) :=
        Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      rw [hcomm]
      linarith [sub_neg_eq_add t a]
    calc
      t ^ j * Real.exp (-t) / (t + a)
          = ((-a) ^ j + (t + a) * ∑ m ∈ Finset.range j, (-a) ^ (j - 1 - m) * t ^ m) *
              Real.exp (-t) / (t + a) := by rw [← hpoly]
      _ = (-a) ^ j * (Real.exp (-t) / (t + a)) +
            (∑ m ∈ Finset.range j, (-a) ^ (j - 1 - m) * t ^ m) * Real.exp (-t) := by
            field_simp [hta]
      _ = (-a) ^ j * (Real.exp (-t) / (t + a)) +
            ∑ m ∈ Finset.range j, (-a) ^ (j - 1 - m) * (t ^ m * Real.exp (-t)) := by
            rw [Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hdecomp]
  have hint1 : Integrable (fun t : ℝ ↦ (-a) ^ j * (Real.exp (-t) / (t + a)))
      (volume.restrict (Ioi 0)) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / (t + a)) (Ioi 0) := by
      simpa [pow_zero, one_mul] using integrableOn_pow_mul_exp_neg_div_add_Ioi 0 ha
    exact h0.const_mul ((-a) ^ j)
  have hint2 : ∀ m < j, Integrable (fun t : ℝ ↦ (-a) ^ (j - 1 - m) * (t ^ m * Real.exp (-t)))
      (volume.restrict (Ioi 0)) :=
    fun m _ ↦ (integrableOn_pow_mul_exp_neg_Ioi m).const_mul _
  rw [MeasureTheory.integral_add hint1 (integrable_sum_range j _ hint2), integral_const_mul,
    integral_exp_neg_div_add_Ioi ha, integral_sum_range j _ hint2]
  have hsum :
      (∑ m ∈ Finset.range j, ∫ t in Ioi (0 : ℝ), (-a) ^ (j - 1 - m) * (t ^ m * Real.exp (-t))) =
        (-a) ^ j * ∑ i ∈ Finset.Icc 1 j, ((i - 1).factorial : ℝ) * (-a) ^ (-(i : ℤ)) := by
    calc
      (∑ m ∈ Finset.range j, ∫ t in Ioi (0 : ℝ), (-a) ^ (j - 1 - m) * (t ^ m * Real.exp (-t)))
          = ∑ m ∈ Finset.range j, (-a) ^ (j - 1 - m) * (m.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi]
      _ = ∑ m ∈ Finset.range j, (-a) ^ j * ((m.factorial : ℝ) * (-a) ^ (-((m + 1 : ℕ) : ℤ))) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.mem_range] at hm
            have hexp : (j : ℤ) + (-((m + 1 : ℕ) : ℤ)) = ((j - 1 - m : ℕ) : ℤ) := by omega
            have hpow : (-a) ^ j * (-a) ^ (-((m + 1 : ℕ) : ℤ)) = (-a) ^ (j - 1 - m) := by
              rw [← zpow_natCast (-a) j, ← zpow_add₀ hne, hexp, zpow_natCast]
            rw [← hpow]; ring
      _ = (-a) ^ j * ∑ m ∈ Finset.range j, (m.factorial : ℝ) * (-a) ^ (-((m + 1 : ℕ) : ℤ)) := by
            rw [← Finset.mul_sum]
      _ = (-a) ^ j * ∑ i ∈ Finset.Icc 1 j, ((i - 1).factorial : ℝ) * (-a) ^ (-(i : ℤ)) := by
            congr 1
            refine Finset.sum_nbij' (fun m ↦ m + 1) (fun i ↦ i - 1) ?_ ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr (by omega)
            · intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
            · intro m _; omega
            · intro i hi; rw [Finset.mem_Icc] at hi; omega
            · intro m _; simp
  rw [hsum]
  ring

private lemma integral_log_one_add_div_mul_pow_exp_neg_Ioi (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), Real.log (1 + t / a) * (t ^ k / (k.factorial : ℝ) * Real.exp (-t))) =
      ∑ j ∈ Finset.range (k + 1),
        (1 / (j.factorial : ℝ)) * ∫ t in Ioi (0 : ℝ), t ^ j * Real.exp (-t) / (t + a) := by
  let u : ℝ → ℝ := fun t ↦ Real.log (1 + t / a)
  let u' : ℝ → ℝ := fun t ↦ (t + a)⁻¹
  let v : ℝ → ℝ :=
    fun t ↦ -Real.exp (-t) * ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)
  let v' : ℝ → ℝ := fun t ↦ t ^ k / (k.factorial : ℝ) * Real.exp (-t)
  have hu_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt u (u' t) t := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have hpos : 0 < 1 + t / a := by positivity
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s / a) (1 / a) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).div_const a)
    convert hinner.log hpos.ne' using 1
    have hta : t + a ≠ 0 := (add_pos_of_nonneg_of_pos ht0 ha).ne'
    simp only [u']
    field_simp [ha.ne', hta]
    ring
  have hibp : ∀ R : ℝ, 0 ≤ R →
      (∫ t in (0 : ℝ)..R, u t * v' t) =
        u R * v R + ∑ j ∈ Finset.range (k + 1),
          (1 / (j.factorial : ℝ)) * ∫ t in (0 : ℝ)..R, t ^ j * Real.exp (-t) / (t + a) := by
    intro R hR
    have hu_cont : ContinuousOn u' (uIcc 0 R) := by
      rw [Set.uIcc_of_le hR]
      intro t ht
      exact (continuousAt_id.add continuousAt_const).inv₀
        (add_pos_of_nonneg_of_pos ht.1 ha).ne' |>.continuousWithinAt
    have hv_cont : ContinuousOn v' (uIcc 0 R) :=
      (((continuous_pow k).div_const _).mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := R) (u := u) (v := v) (u' := u') (v' := v')
      (fun t ht ↦ hu_deriv t (by rw [Set.uIcc_of_le hR] at ht; exact ht.1))
      (fun t _ ↦ hasDerivAt_neg_exp_mul_taylor k t)
      (hu_cont.intervalIntegrable) (hv_cont.intervalIntegrable)
    have hu0 : u 0 = 0 := by simp [u]
    rw [hu0, zero_mul, sub_zero] at hpart
    rw [hpart, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    have hneg : ∀ t : ℝ, -(u' t * v t) =
        ∑ j ∈ Finset.range (k + 1),
          (1 / (j.factorial : ℝ)) * (t ^ j * Real.exp (-t) / (t + a)) := by
      intro t
      simp only [u', v]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hneg]
    rw [intervalIntegral_sum_range]
    · refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
    · intro j _
      have hcont : ContinuousOn
          (fun t : ℝ ↦ (1 / (j.factorial : ℝ)) * (t ^ j * Real.exp (-t) / (t + a)))
          (uIcc 0 R) := by
        rw [Set.uIcc_of_le hR]
        intro t ht
        have hta : t + a ≠ 0 := (add_pos_of_nonneg_of_pos ht.1 ha).ne'
        exact (continuousAt_const.mul
          ((((continuous_pow j).continuousAt).mul
            (Real.continuous_exp.comp continuous_neg).continuousAt).div
            (continuousAt_id.add continuousAt_const) hta)).continuousWithinAt
      exact hcont.intervalIntegrable
  have hLHS_int : IntegrableOn (fun t : ℝ ↦ u t * v' t) (Ioi 0) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := integrable_log_one_add_mul_gammaMeasure hk_pos zero_lt_one (inv_nonneg.mpr ha.le)
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hk_pos zero_lt_one] at hlog
    refine hlog.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]
    simp only [u, v', one_rpow, one_mul, smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm a⁻¹ t]
    simp only [mul_comm, mul_assoc]
  have hLHS_lim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, u t * v' t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), u t * v' t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hLHS_int tendsto_id
  have hbdry : Tendsto (fun R : ℝ ↦ u R * v R) atTop (𝓝 0) := by
    have hdom_lim : Tendsto
        (fun R : ℝ ↦ a⁻¹ * ∑ j ∈ Finset.range (k + 1),
          (1 / (j.factorial : ℝ)) * (R ^ (j + 1) * Real.exp (-R))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          (1 / (j.factorial : ℝ)) * (R ^ (j + 1) * Real.exp (-R))) atTop (𝓝 0) := by
        simpa using tendsto_sum_range (k + 1)
          (fun j R ↦ (1 / (j.factorial : ℝ)) * (R ^ (j + 1) * Real.exp (-R)))
          (fun _ ↦ 0) fun j _ ↦ by
            simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j + 1)).const_mul
              (1 / (j.factorial : ℝ))
      simpa using h0.const_mul a⁻¹
    refine squeeze_zero_norm' ?_ hdom_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hlog_le : 0 ≤ u R ∧ u R ≤ R / a := by
      refine ⟨Real.log_nonneg (by linarith [div_nonneg hR ha.le]), ?_⟩
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + R / a by positivity)]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), R ^ j / (j.factorial : ℝ) :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hR j) (Nat.cast_nonneg _)
    have hv_abs : |v R| =
        Real.exp (-R) * ∑ j ∈ Finset.range (k + 1), R ^ j / (j.factorial : ℝ) := by
      simp only [v, neg_mul, abs_neg]
      exact abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hsum_nn)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_le.1, hv_abs]
    calc
      u R * (Real.exp (-R) * ∑ j ∈ Finset.range (k + 1), R ^ j / (j.factorial : ℝ))
          ≤ (R / a) * (Real.exp (-R) * ∑ j ∈ Finset.range (k + 1), R ^ j / (j.factorial : ℝ)) := by
            gcongr; exact hlog_le.2
      _ = a⁻¹ * ∑ j ∈ Finset.range (k + 1),
            (1 / (j.factorial : ℝ)) * (R ^ (j + 1) * Real.exp (-R)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  have hRHS_lim : Tendsto
      (fun R : ℝ ↦ u R * v R + ∑ j ∈ Finset.range (k + 1),
        (1 / (j.factorial : ℝ)) * ∫ t in (0 : ℝ)..R, t ^ j * Real.exp (-t) / (t + a))
      atTop
      (𝓝 (0 + ∑ j ∈ Finset.range (k + 1),
        (1 / (j.factorial : ℝ)) * ∫ t in Ioi (0 : ℝ), t ^ j * Real.exp (-t) / (t + a))) := by
    refine hbdry.add (tendsto_sum_range (k + 1) _ _ fun j _ ↦ ?_)
    exact (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_pow_mul_exp_neg_div_add_Ioi j ha) tendsto_id).const_mul _
  rw [zero_add] at hRHS_lim
  have heq : (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, u t * v' t) =ᶠ[atTop]
      fun R : ℝ ↦ u R * v R + ∑ j ∈ Finset.range (k + 1),
        (1 / (j.factorial : ℝ)) * ∫ t in (0 : ℝ)..R, t ^ j * Real.exp (-t) / (t + a) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact hibp R hR
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' heq.symm)

private lemma tendsto_integral_log_one_add_inv_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω) (hY_meas : AEStronglyMeasurable Y P)
    (hlog : Integrable (fun ω ↦ Real.log (Y ω)) P) :
    Tendsto (fun p : ℝ ↦ ∫ ω, Real.log (1 + (p * Y ω)⁻¹) ∂P) atTop (𝓝 0) := by
  have hbound_int : Integrable (fun ω ↦ Real.log 2 + |Real.log (Y ω)|) P :=
    (integrable_const (Real.log 2)).fun_add hlog.abs
  have hlim : Tendsto (fun p : ℝ ↦ ∫ ω, Real.log (1 + (p * Y ω)⁻¹) ∂P) atTop
      (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ Real.log 2 + |Real.log (Y ω)|) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun p ↦ ?_
      have hm : Measurable (fun y : ℝ ↦ Real.log (1 + (p * y)⁻¹)) :=
        Real.measurable_log.comp (measurable_const.add
          (measurable_inv.comp (measurable_const.mul measurable_id)))
      exact (hm.comp_aemeasurable hY_meas.aemeasurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
      filter_upwards [hY_pos] with ω hω
      have hpY : 0 < p * Y ω := mul_pos (by linarith) hω
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [inv_pos.mpr hpY]))]
      have h1 : Real.log (1 + (p * Y ω)⁻¹) ≤ Real.log (1 + (Y ω)⁻¹) := by
        refine Real.log_le_log (by positivity) ?_
        have hle : Y ω ≤ p * Y ω := le_mul_of_one_le_left hω.le hp
        linarith [inv_anti₀ hω hle]
      have h2 : Real.log (1 + (Y ω)⁻¹) ≤ Real.log 2 + |Real.log (Y ω)| := by
        by_cases hY1 : 1 ≤ Y ω
        · have hinv : (Y ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hY1
          have hle2 : Real.log (1 + (Y ω)⁻¹) ≤ Real.log 2 :=
            Real.log_le_log (by positivity) (by linarith)
          linarith [abs_nonneg (Real.log (Y ω))]
        · push Not at hY1
          have hle2 : 1 + (Y ω)⁻¹ ≤ 2 * (Y ω)⁻¹ := by
            have h1inv : 1 ≤ (Y ω)⁻¹ := (one_le_inv₀ hω).mpr hY1.le
            linarith
          calc
            Real.log (1 + (Y ω)⁻¹) ≤ Real.log (2 * (Y ω)⁻¹) :=
              Real.log_le_log (by positivity) hle2
            _ = Real.log 2 + Real.log (Y ω)⁻¹ :=
              Real.log_mul two_ne_zero (inv_ne_zero hω.ne')
            _ = Real.log 2 - Real.log (Y ω) := by rw [Real.log_inv]; ring
            _ ≤ Real.log 2 + |Real.log (Y ω)| := by linarith [neg_le_abs (Real.log (Y ω))]
      exact h1.trans h2
    · filter_upwards [hY_pos] with ω hω
      have hinv : Tendsto (fun p : ℝ ↦ (p * Y ω)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hω tendsto_id)
      have hadd : Tendsto (fun p : ℝ ↦ 1 + (p * Y ω)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
  simpa using hlim

private lemma tendsto_div_logb_of_sub_linear {f : ℝ → ℝ} {s c : ℝ}
    (h : Tendsto (fun p ↦ f p - (s * Real.logb 2 p + c)) atTop (𝓝 0)) :
    Tendsto (fun p ↦ f p / Real.logb 2 p) atTop (𝓝 s) := by
  have hlogb_top : Tendsto (fun p : ℝ ↦ Real.logb 2 p) atTop atTop := by
    simp only [Real.logb]
    exact Real.tendsto_log_atTop.atTop_div_const log_two_pos
  have hinv : Tendsto (fun p : ℝ ↦ (Real.logb 2 p)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlogb_top
  have h1 : Tendsto (fun p : ℝ ↦ (f p - (s * Real.logb 2 p + c)) / Real.logb 2 p) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h.mul hinv
  have h2 : Tendsto (fun p : ℝ ↦ c / Real.logb 2 p) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hsum : Tendsto
      (fun p : ℝ ↦ (f p - (s * Real.logb 2 p + c)) / Real.logb 2 p + s + c / Real.logb 2 p)
      atTop (𝓝 (0 + s + 0)) := (h1.add tendsto_const_nhds).add h2
  rw [zero_add, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
  have hl : Real.logb 2 p ≠ 0 := (Real.logb_pos one_lt_two hp).ne'
  field_simp [hl]
  ring

private lemma measureReal_lt_eq_le_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    (gammaMeasure a r).real (Iio x) = (gammaMeasure a r).real (Iic x) := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have hunion : Iio x ∪ {x} = Iic x := Set.Iio_union_right
  rw [← hunion, measureReal_union hdisj (measurableSet_singleton x)]
  simp [Measure.real, measure_singleton]

private lemma integrable_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : Measure ℝ} {f : ℝ → ℝ}
    (hX : HasLaw X μ P) (hf : Integrable f μ) :
    Integrable (fun ω ↦ f (X ω)) P := by
  have hf' : Integrable f (P.map X) := by rwa [hX.map_eq]
  exact (integrable_map_measure hf'.aestronglyMeasurable hX.aemeasurable).mp hf'

private lemma integral_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : Measure ℝ} {f : ℝ → ℝ}
    (hX : HasLaw X μ P) (hf : AEStronglyMeasurable f μ) :
    (∫ ω, f (X ω) ∂P) = ∫ x, f x ∂μ := by
  have hf' : AEStronglyMeasurable f (P.map X) := by rwa [hX.map_eq]
  rw [← hX.map_eq, integral_map hX.aemeasurable hf']

private lemma measureReal_preimage_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : Measure ℝ} {s : Set ℝ}
    (hX : HasLaw X μ P) (hs : MeasurableSet s) :
    P.real (X ⁻¹' s) = μ.real s := by
  rw [Measure.real, Measure.real, ← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hs]

private lemma nat_cast_sub_one {M : ℕ} (hM : 0 < M) :
    ((M : ℝ) - 1) = ((M - 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub hM, Nat.cast_one]

private lemma gamma_nat_eq_factorial_pred {M : ℕ} (hM : 0 < M) :
    Real.Gamma (M : ℝ) = ((M - 1).factorial : ℝ) := by
  have hM1 : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hM, Nat.cast_one]; ring
  rw [hM1, Real.Gamma_nat_eq_factorial]

/-! ### Section III-A: Communications-Centric (C-C) Design -/

/-- The C-C beamforming vector `w_c = ‖h_c‖⁻¹ • h_c` has unit norm for every nonzero channel
`h_c`. -/
theorem ccBeamformer_norm_eq_one {M : ℕ} {hc : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) :
    ‖ccBeamformer hc‖ = 1 := by
  rw [ccBeamformer_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hhc)]

/-- Evaluating the instantaneous communication rate at the C-C beamformer yields
`ccInstCommRate p hc`. -/
theorem commRate_ccBeamformer {M : ℕ} (p : ℝ) {hc : EuclideanSpace ℂ (Fin M)} (hhc : hc ≠ 0) :
    commRate p hc (ccBeamformer hc) = ccInstCommRate p hc := by
  rw [commRate_def, ccInstCommRate_def, ccBeamformer_def, norm_inner_normalize_self hhc]

/-- For every unit-norm beamforming vector `w` and nonnegative transmit power `p`, the
instantaneous communication rate is bounded above by the C-C communication rate. -/
theorem commRate_le_ccInstCommRate {M : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hc : EuclideanSpace ℂ (Fin M)) {w : EuclideanSpace ℂ (Fin M)} (hw : ‖w‖ = 1) :
    commRate p hc w ≤ ccInstCommRate p hc := by
  rw [commRate_def, ccInstCommRate_def]
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  have hcs : ‖inner ℂ w hc‖ ≤ ‖hc‖ := by simpa [hw] using norm_inner_le_norm w hc
  have hsq : ‖inner ℂ w hc‖ ^ 2 ≤ ‖hc‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  nlinarith

/-- Under Rayleigh fading `h_c ~ CN(0, α_c I_M)`, the instantaneous C-C communication rate is
integrable. -/
theorem integrable_ccInstCommRate {M : ℕ} (hM : 0 < M) {p αc : ℝ}
    (hα : 0 < αc) (hp : 0 ≤ p) :
    Integrable (ccInstCommRate p) (rayleighChannelMeasure M αc) := by
  have hint : Integrable (fun x : ℝ ↦ Real.logb 2 (1 + p * x)) (gammaMeasure (M : ℝ) αc⁻¹) := by
    simpa [Real.logb] using
      (integrable_log_one_add_mul_gammaMeasure (Nat.cast_pos.mpr hM) (inv_pos.mpr hα) hp).div_const
        (Real.log 2)
  have hfn : ccInstCommRate p =
      fun hc : EuclideanSpace ℂ (Fin M) ↦ Real.logb 2 (1 + p * ‖hc‖ ^ 2) := by
    ext hc; rw [ccInstCommRate_def]
  rw [hfn]
  exact integrable_comp_of_hasLaw (f := fun x : ℝ ↦ Real.logb 2 (1 + p * x))
    (hasLaw_norm_sq_rayleighChannel hM hα) hint

/-- Exact closed-form expression for the C-C ergodic communication rate in terms of the exponential
integral `Real.expIntegralE1`. -/
theorem ccErgodicCommRate_eq_expIntegralE1 {M : ℕ} (hM : 0 < M) {p αc : ℝ}
    (hp : 0 < p) (hα : 0 < αc) :
    ccErgodicCommRate M p αc =
      ∑ μ ∈ Finset.range M,
        ((-1 / (p * αc)) ^ (M - 1 - μ) / (((M - 1 - μ).factorial : ℝ) * Real.log 2)) *
          (Real.exp (1 / (p * αc)) * Real.expIntegralE1 (1 / (p * αc)) +
            ∑ i ∈ Finset.Icc 1 (M - 1 - μ),
              ((i - 1).factorial : ℝ) * (-1 / (p * αc)) ^ (-(i : ℤ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ha : 0 < (p * αc)⁻¹ := inv_pos.mpr (mul_pos hp hα)
  have hint_g : AEStronglyMeasurable (fun x : ℝ ↦ Real.logb 2 (1 + p * x))
      (gammaMeasure (M : ℝ) αc⁻¹) :=
    ((Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))
      |>.div_const (Real.log 2)).aestronglyMeasurable
  have hstep1 : ccErgodicCommRate M p αc =
      ∫ x, Real.logb 2 (1 + p * x) ∂(gammaMeasure (M : ℝ) αc⁻¹) := by
    rw [ccErgodicCommRate_def]
    simp_rw [ccInstCommRate_def]
    exact integral_comp_of_hasLaw (hasLaw_norm_sq_rayleighChannel hM hα) hint_g
  have hscale : (gammaMeasure (M : ℝ) 1).map (αc * ·) = gammaMeasure (M : ℝ) αc⁻¹ := by
    simpa [one_div] using TauCeti.Probability.gammaMeasure_map_const_mul (a := (M : ℝ)) (r := 1) hα
  have hstep2 : (∫ x, Real.logb 2 (1 + p * x) ∂(gammaMeasure (M : ℝ) αc⁻¹)) =
      (Real.log 2)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          Real.log (1 + t / (p * αc)⁻¹) *
            (t ^ (M - 1) / (((M - 1).factorial : ℝ)) * Real.exp (-t)) := by
    rw [← hscale, integral_map (measurable_const_mul αc).aemeasurable (by rwa [hscale]),
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hMpos zero_lt_one,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [gamma_nat_eq_factorial_pred hM, nat_cast_sub_one hM]
    simp only [Real.rpow_natCast, one_pow, Real.logb, one_mul, smul_eq_mul, div_inv_eq_mul]
    have hmul : p * (αc * t) = t * (p * αc) := by ring
    rw [hmul]
    ring
  rw [hstep1, hstep2, integral_log_one_add_div_mul_pow_exp_neg_Ioi (M - 1) ha]
  have hMsub1 : M - 1 + 1 = M := by omega
  rw [hMsub1, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [integral_pow_mul_exp_neg_div_add_Ioi (M - 1 - μ) ha]
  have hinv : (p * αc)⁻¹ = 1 / (p * αc) := (one_div _).symm
  rw [hinv, neg_div]
  ring

/-- Exact closed-form expression for the C-C ergodic communication rate in terms of the Cauchy
principal value exponential integral `Real.cauchyExpIntegral`. -/
theorem ccErgodicCommRate_eq {M : ℕ} (hM : 0 < M) {p αc : ℝ}
    (hp : 0 < p) (hα : 0 < αc) :
    ccErgodicCommRate M p αc =
      ∑ μ ∈ Finset.range M,
        ((-1 / (p * αc)) ^ (M - 1 - μ) / (((M - 1 - μ).factorial : ℝ) * Real.log 2)) *
          (-Real.exp (1 / (p * αc)) * Real.cauchyExpIntegral (-1 / (p * αc)) +
            ∑ i ∈ Finset.Icc 1 (M - 1 - μ),
              ((i - 1).factorial : ℝ) * (-1 / (p * αc)) ^ (-(i : ℤ))) := by
  rw [ccErgodicCommRate_eq_expIntegralE1 hM hp hα]
  have hpos : 0 < 1 / (p * αc) := div_pos one_pos (mul_pos hp hα)
  have hEi : Real.cauchyExpIntegral (-1 / (p * αc)) = -Real.expIntegralE1 (1 / (p * αc)) := by
    rw [neg_div, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hpos]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hEi]
  ring

/-- Harmonic-number recurrence for the digamma function at positive integers:
`ψ(M) = ψ(1) + ∑_{i=1}^{M-1} 1 / i`. -/
theorem digamma_nat_eq_digamma_one_add_harmonic {M : ℕ} (hM : 0 < M) :
    Real.digamma (M : ℝ) = Real.digamma 1 + ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / (i : ℝ) := by
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrec := Real.digamma_apply_add_nat h1 (M - 1)
  have hMcast : (1 : ℝ) + ((M - 1 : ℕ) : ℝ) = (M : ℝ) := by
    rw [Nat.cast_sub hM, Nat.cast_one]; ring
  rw [hMcast] at hrec
  rw [hrec]
  congr 1
  refine Finset.sum_nbij' (fun k ↦ k + 1) (fun i ↦ i - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr (by omega)
  · intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
  · intro k _; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; omega
  · intro k _; simp [one_div, add_comm]

/-- High-SNR asymptotic expansion of the C-C ergodic communication rate:
`R_c^c - (log_2 p + log_2 α_c + ψ(M) / ln 2) → 0` as `p → ∞`. -/
theorem tendsto_ccErgodicCommRate_sub_asymp {M : ℕ} (hM : 0 < M) {αc : ℝ} (hα : 0 < αc) :
    Tendsto
      (fun p ↦ ccErgodicCommRate M p αc -
        (Real.logb 2 p + Real.logb 2 αc + Real.digamma (M : ℝ) / Real.log 2))
      atTop (𝓝 0) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinv_pos : 0 < αc⁻¹ := inv_pos.mpr hα
  have _ : IsProbabilityMeasure (gammaMeasure (M : ℝ) αc⁻¹) :=
    isProbabilityMeasure_gammaMeasure hMpos hinv_pos
  have hlog_int : Integrable Real.log (gammaMeasure (M : ℝ) αc⁻¹) :=
    ProbabilityTheory.integrable_log_gammaMeasure hMpos hinv_pos
  have hlog_val : (∫ x, Real.log x ∂(gammaMeasure (M : ℝ) αc⁻¹)) =
      Real.digamma (M : ℝ) + Real.log αc := by
    rw [ProbabilityTheory.integral_log_gammaMeasure hMpos hinv_pos, Real.log_inv, sub_neg_eq_add]
  have hrem := tendsto_integral_log_one_add_inv_mul
    (P := gammaMeasure (M : ℝ) αc⁻¹) (Y := id)
    (TauCeti.Probability.ae_pos_gammaMeasure (M : ℝ) αc⁻¹)
    aestronglyMeasurable_id hlog_int
  have hscaled : Tendsto
      (fun p : ℝ ↦ (Real.log 2)⁻¹ * ∫ x, Real.log (1 + (p * x)⁻¹) ∂(gammaMeasure (M : ℝ) αc⁻¹))
      atTop (𝓝 0) := by
    simpa using hrem.const_mul (Real.log 2)⁻¹
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.logb 2 (1 + p * x))
      (gammaMeasure (M : ℝ) αc⁻¹) :=
    ((Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))
      |>.div_const (Real.log 2)).aestronglyMeasurable
  have hstep1 : ccErgodicCommRate M p αc =
      ∫ x, Real.logb 2 (1 + p * x) ∂(gammaMeasure (M : ℝ) αc⁻¹) := by
    rw [ccErgodicCommRate_def]
    simp_rw [ccInstCommRate_def]
    exact integral_comp_of_hasLaw (hasLaw_norm_sq_rayleighChannel hM hα) hmeas
  have hsplit : (fun x : ℝ ↦ Real.log (1 + p * x)) =ᵐ[gammaMeasure (M : ℝ) αc⁻¹]
      fun x : ℝ ↦ (Real.log p + Real.log x) + Real.log (1 + (p * x)⁻¹) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (M : ℝ) αc⁻¹] with x hx
    have hpx : 0 < p * x := mul_pos hp hx
    have hfac : 1 + p * x = (p * x) * (1 + (p * x)⁻¹) := by field_simp [hpx.ne']; ring
    rw [hfac, Real.log_mul hpx.ne' (by positivity), Real.log_mul hp.ne' hx.ne']
  have h2_int : Integrable (fun x : ℝ ↦ Real.log p + Real.log x) (gammaMeasure (M : ℝ) αc⁻¹) :=
    (integrable_const _).fun_add hlog_int
  have hrem_int : Integrable (fun x : ℝ ↦ Real.log (1 + (p * x)⁻¹))
      (gammaMeasure (M : ℝ) αc⁻¹) := by
    have h1 := integrable_log_one_add_mul_gammaMeasure hMpos hinv_pos hp.le
    refine (h1.sub h2_int).congr ?_
    filter_upwards [hsplit] with x hx
    simp only [Pi.sub_apply]; linarith
  have hint_log : (∫ x, Real.log (1 + p * x) ∂(gammaMeasure (M : ℝ) αc⁻¹)) =
      Real.log p + (Real.digamma (M : ℝ) + Real.log αc) +
        ∫ x, Real.log (1 + (p * x)⁻¹) ∂(gammaMeasure (M : ℝ) αc⁻¹) := by
    rw [integral_congr_ae hsplit,
      MeasureTheory.integral_add h2_int hrem_int,
      MeasureTheory.integral_add (integrable_const _) hlog_int, integral_const,
      probReal_univ, one_smul, hlog_val]
  have hdiv : ccErgodicCommRate M p αc =
      (∫ x, Real.log (1 + p * x) ∂(gammaMeasure (M : ℝ) αc⁻¹)) / Real.log 2 := by
    rw [hstep1]
    simp only [Real.logb]
    exact integral_div (Real.log 2) _
  rw [hdiv, hint_log]
  simp only [Real.logb]
  field_simp [log_two_ne_zero]
  ring

/-- High-SNR slope of the C-C ergodic communication rate equals `1`. -/
theorem tendsto_ccErgodicCommRate_div_logb {M : ℕ} (hM : 0 < M) {αc : ℝ} (hα : 0 < αc) :
    Tendsto (fun p ↦ ccErgodicCommRate M p αc / Real.logb 2 p) atTop (𝓝 1) := by
  refine tendsto_div_logb_of_sub_linear (s := 1)
    (c := Real.logb 2 αc + Real.digamma (M : ℝ) / Real.log 2) ?_
  simpa [one_mul, add_assoc] using tendsto_ccErgodicCommRate_sub_asymp hM hα

/-- High-SNR power-offset characterization of the C-C ergodic communication rate. -/
theorem tendsto_ccErgodicCommRate_sub_offset {M : ℕ} (hM : 0 < M) {αc : ℝ} (hα : 0 < αc) :
    Tendsto (fun p ↦ ccErgodicCommRate M p αc - (Real.logb 2 p - ccCommPowerOffset M αc))
      atTop (𝓝 0) := by
  convert tendsto_ccErgodicCommRate_sub_asymp hM hα using 2 with p
  rw [ccCommPowerOffset_def]
  ring

/-- Exact C-C outage probability in terms of the regularized lower incomplete gamma function. -/
theorem ccOutageProb_eq_regularizedGamma {M : ℕ} (hM : 0 < M) {p αc : ℝ}
    (hp : 0 < p) (hα : 0 < αc) (R0 : ℝ) :
    ccOutageProb M p αc R0 = TauCeti.regularizedGamma (M : ℝ) ((2 ^ R0 - 1) / (p * αc)) := by
  have hlaw := hasLaw_norm_sq_rayleighChannel hM hα
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinv_pos : 0 < αc⁻¹ := inv_pos.mpr hα
  have hset : {hc : EuclideanSpace ℂ (Fin M) | ccInstCommRate p hc < R0} =
      (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2) ⁻¹' Iio ((2 ^ R0 - 1) / p) := by
    ext hc
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, ccInstCommRate_def]
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by positivity), lt_div_iff₀' hp]
    constructor <;> intro h <;> linarith
  rw [ccOutageProb_def, hset, measureReal_preimage_of_hasLaw hlaw measurableSet_Iio,
    measureReal_lt_eq_le_gammaMeasure hMpos hinv_pos,
    TauCeti.Probability.measureReal_Iic_gammaMeasure hMpos hinv_pos]
  congr 1
  field_simp [hp.ne', hα.ne']

/-- Exact C-C outage probability as `γ(M, (2^{R_0} - 1) / (p α_c)) / Γ(M)`. -/
theorem ccOutageProb_eq_lowerIncompleteGamma_div {M : ℕ} (hM : 0 < M) {p αc : ℝ}
    (hp : 0 < p) (hα : 0 < αc) (R0 : ℝ) :
    ccOutageProb M p αc R0 =
      TauCeti.lowerIncompleteGamma (M : ℝ) ((2 ^ R0 - 1) / (p * αc)) / Real.Gamma (M : ℝ) := by
  rw [ccOutageProb_eq_regularizedGamma hM hp hα R0, TauCeti.regularizedGamma_eq_div]

/-- High-SNR asymptotic equivalence of the C-C outage probability:
`P_c^c / ((2^{R_0} - 1)^M / (p^M α_c^M M!)) → 1` as `p → ∞`. -/
theorem tendsto_ccOutageProb_asymp {M : ℕ} (hM : 0 < M) {αc R0 : ℝ}
    (hα : 0 < αc) (hR0 : 0 < R0) :
    Tendsto
      (fun p ↦ ccOutageProb M p αc R0 /
        ((2 ^ R0 - 1) ^ M / (p ^ M * αc ^ M * (M.factorial : ℝ))))
      atTop (𝓝 1) := by
  have h2R0 : (0 : ℝ) < (2 : ℝ) ^ R0 - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR0)
  have hGam : Real.Gamma (M : ℝ) = ((M - 1).factorial : ℝ) := gamma_nat_eq_factorial_pred hM
  have hMfac : (M : ℝ) * ((M - 1).factorial : ℝ) = (M.factorial : ℝ) := by
    have hM1 : M = (M - 1) + 1 := by omega
    conv_rhs => rw [hM1, Nat.factorial_succ, Nat.cast_mul, ← hM1]
  have hGam_pos : 0 < Real.Gamma (M : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hM)
  have hbound : ∀ x : ℝ, 0 < x →
      Real.exp (-x) ≤ TauCeti.regularizedGamma (M : ℝ) x / (x ^ M / (M.factorial : ℝ)) ∧
        TauCeti.regularizedGamma (M : ℝ) x / (x ^ M / (M.factorial : ℝ)) ≤ 1 := by
    intro x hx
    have hlow_eq : TauCeti.lowerIncompleteGamma (M : ℝ) x =
        ∫ t in (0 : ℝ)..x, t ^ (M - 1) * Real.exp (-t) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [nat_cast_sub_one hM, Real.rpow_natCast]
    have hpow_int : (∫ t in (0 : ℝ)..x, t ^ (M - 1)) = x ^ M / (M : ℝ) := by
      rw [integral_pow]
      have hM1 : M - 1 + 1 = M := by omega
      rw [hM1, zero_pow hM.ne', sub_zero, ← nat_cast_sub_one hM, sub_add_cancel]
    have hcont1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-x) * t ^ (M - 1)) volume 0 x :=
      (continuous_const.mul (continuous_pow (M - 1))).intervalIntegrable 0 x
    have hcont2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (M - 1) * Real.exp (-t)) volume 0 x :=
      ((continuous_pow (M - 1)).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
        0 x
    have hcont3 : IntervalIntegrable (fun t : ℝ ↦ t ^ (M - 1)) volume 0 x :=
      (continuous_pow (M - 1)).intervalIntegrable 0 x
    have hle_left : Real.exp (-x) * (x ^ M / (M : ℝ)) ≤ TauCeti.lowerIncompleteGamma (M : ℝ) x := by
      rw [hlow_eq, ← hpow_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx.le hcont1 hcont2 fun t ht ↦ ?_
      rw [mul_comm (Real.exp (-x))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2))
        (pow_nonneg ht.1 (M - 1))
    have hle_right : TauCeti.lowerIncompleteGamma (M : ℝ) x ≤ x ^ M / (M : ℝ) := by
      rw [hlow_eq, ← hpow_int]
      refine intervalIntegral.integral_mono_on hx.le hcont2 hcont3 fun t ht ↦ ?_
      calc
        t ^ (M - 1) * Real.exp (-t) ≤ t ^ (M - 1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
            (pow_nonneg ht.1 (M - 1))
        _ = t ^ (M - 1) := mul_one _
    have hdenom_pos : 0 < x ^ M / (M.factorial : ℝ) := by positivity
    have hdiv_eq : (x ^ M / (M : ℝ)) / Real.Gamma (M : ℝ) = x ^ M / (M.factorial : ℝ) := by
      rw [hGam, div_div, hMfac]
    rw [TauCeti.regularizedGamma_eq_div]
    constructor
    · rw [le_div_iff₀ hdenom_pos, ← hdiv_eq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hle_left hGam_pos.le
    · rw [div_le_one hdenom_pos, ← hdiv_eq]
      exact div_le_div_of_nonneg_right hle_right hGam_pos.le
  have hexp_lim : Tendsto (fun p : ℝ ↦ Real.exp (-((2 ^ R0 - 1) / (p * αc)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun p : ℝ ↦ -((2 ^ R0 - 1) / (p * αc))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun p : ℝ ↦ (2 ^ R0 - 1) / αc * p⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul ((2 ^ R0 - 1) / αc)
      refine (h1.neg.congr fun p ↦ ?_).trans (by simp)
      ring
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hx : 0 < (2 ^ R0 - 1) / (p * αc) := div_pos h2R0 (mul_pos hp hα)
    rw [ccOutageProb_eq_regularizedGamma hM hp hα]
    have hpow : ((2 ^ R0 - 1) / (p * αc)) ^ M / (M.factorial : ℝ) =
        (2 ^ R0 - 1) ^ M / (p ^ M * αc ^ M * (M.factorial : ℝ)) := by
      rw [div_pow, mul_pow, div_div]
    rw [← hpow]
    exact (hbound _ hx).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hx : 0 < (2 ^ R0 - 1) / (p * αc) := div_pos h2R0 (mul_pos hp hα)
    rw [ccOutageProb_eq_regularizedGamma hM hp hα]
    have hpow : ((2 ^ R0 - 1) / (p * αc)) ^ M / (M.factorial : ℝ) =
        (2 ^ R0 - 1) ^ M / (p ^ M * αc ^ M * (M.factorial : ℝ)) := by
      rw [div_pow, mul_pow, div_div]
    rw [← hpow]
    exact (hbound _ hx).2

/-- The diversity order of the C-C outage probability equals `M`. -/
theorem tendsto_ccOutageProb_diversityOrder {M : ℕ} (hM : 0 < M) {αc R0 : ℝ}
    (hα : 0 < αc) (hR0 : 0 < R0) :
    Tendsto (fun p ↦ -Real.log (ccOutageProb M p αc R0) / Real.log p) atTop (𝓝 (M : ℝ)) := by
  have h2R0 : (0 : ℝ) < (2 : ℝ) ^ R0 - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR0)
  set c : ℝ := (2 ^ R0 - 1) ^ M / (αc ^ M * (M.factorial : ℝ))
  have hc_pos : 0 < c := by positivity
  set r : ℝ → ℝ :=
    fun p ↦ ccOutageProb M p αc R0 / ((2 ^ R0 - 1) ^ M / (p ^ M * αc ^ M * (M.factorial : ℝ)))
  have hr_lim : Tendsto r atTop (𝓝 1) := tendsto_ccOutageProb_asymp hM hα hR0
  have hlogr : Tendsto (fun p ↦ Real.log (r p)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hr_lim
  have hinv_log : Tendsto (fun p : ℝ ↦ (Real.log p)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hcorr : Tendsto (fun p : ℝ ↦ (Real.log (r p) + Real.log c) / Real.log p) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hlogr.add tendsto_const_nhds).mul hinv_log
  have hlim : Tendsto (fun p : ℝ ↦ (M : ℝ) - (Real.log (r p) + Real.log c) / Real.log p)
      atTop (𝓝 (M : ℝ)) := by
    simpa using tendsto_const_nhds.sub hcorr
  refine hlim.congr' ?_
  have hr_pos : ∀ᶠ p in atTop, 0 < r p := hr_lim.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hr_pos] with p hp hgp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hlogp : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  have hfac : ccOutageProb M p αc R0 = r p * (c / p ^ M) := by
    simp only [r, c]
    field_simp [hp_pos.ne', hα.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)]
  rw [hfac, Real.log_mul hgp.ne' (div_pos hc_pos (pow_pos hp_pos M)).ne',
    Real.log_div hc_pos.ne' (pow_pos hp_pos M).ne', Real.log_pow]
  field_simp [hlogp]
  ring

/-! ### Section III-B (Part 1): S-C Beamforming Vector and Sensing Rate -/

/-- The S-C beamforming vector `w_s = ‖h_s‖⁻¹ • h_s` has unit norm for every nonzero sensing
channel `h_s`. -/
theorem scBeamformer_norm_eq_one {M : ℕ} {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    ‖scBeamformer hs‖ = 1 := by
  rw [scBeamformer_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hhs)]

/-- Evaluating the sensing rate at the S-C beamformer yields `scSensingRate`. -/
theorem sensingRate_scBeamformer {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    sensingRate N L p αs hs (scBeamformer hs) = scSensingRate N L p αs hs :=
  (scSensingRate_def N L p αs hs).symm

/-- Exact closed-form sensing rate in the S-C design. -/
theorem scSensingRate_eq {M : ℕ} (N L : ℕ) (p αs : ℝ)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    scSensingRate N L p αs hs =
      (L : ℝ)⁻¹ * Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2) := by
  rw [scSensingRate_def, sensingRate_def, scBeamformer_def, norm_inner_normalize_self hhs]

/-- For every unit-norm beamforming vector `w`, the sensing rate is bounded above by the S-C
sensing rate. -/
theorem sensingRate_le_scSensingRate {M : ℕ} (N L : ℕ) {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) {w : EuclideanSpace ℂ (Fin M)} (hw : ‖w‖ = 1) :
    sensingRate N L p αs hs w ≤ scSensingRate N L p αs hs := by
  rw [sensingRate_def, scSensingRate_eq N L p αs hhs]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg L))
  have hc_nn : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs := by positivity
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  have hcs : ‖inner ℂ w hs‖ ≤ ‖hs‖ := by simpa [hw] using norm_inner_le_norm w hs
  have hsq : ‖inner ℂ w hs‖ ^ 2 ≤ ‖hs‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  nlinarith

/-! ### Section III-A (Part 2): C-C Average Sensing Rate -/

/-- The instantaneous sensing rate under the C-C beamformer is integrable with respect to the
Rayleigh fading channel law. -/
theorem integrable_ccInstSensingRate {M : ℕ} (hM : 0 < M) (N L : ℕ) {p αc αs : ℝ}
    (hα : 0 < αc) (hp : 0 ≤ p) (hαs : 0 ≤ αs) (hs : EuclideanSpace ℂ (Fin M)) :
    Integrable (ccInstSensingRate N L p αs hs) (rayleighChannelMeasure M αc) := by
  set B : ℝ := (L : ℝ)⁻¹ * Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2)
  have hmeas_cc :
      Measurable (ccBeamformer : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M)) := by
    have hfn : (ccBeamformer : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M)) =
        fun hc ↦ (‖hc‖⁻¹ : ℝ) • hc := by
      ext hc; rw [ccBeamformer_def]
    rw [hfn]
    exact (continuous_norm.measurable.inv).smul measurable_id
  have hmeas_f : Measurable (ccInstSensingRate N L p αs hs) := by
    have h1 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
        ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2) :=
      ((continuous_inner.comp (continuous_fst.prodMk continuous_snd)).measurable.comp
        (hmeas_cc.prodMk measurable_const)).norm.pow_const 2
    have h2 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
        (L : ℝ)⁻¹ * (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs *
          ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2) / Real.log 2)) :=
      measurable_const.mul ((Real.measurable_log.comp
        (measurable_const.add (measurable_const.mul h1))).div_const (Real.log 2))
    have hfn : ccInstSensingRate N L p αs hs =
        fun hc : EuclideanSpace ℂ (Fin M) ↦
          (L : ℝ)⁻¹ * (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs *
            ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2) / Real.log 2) := by
      ext hc; rw [ccInstSensingRate_def, sensingRate_def, Real.logb]
    rw [hfn]
    exact h2
  refine (integrable_const B).mono' hmeas_f.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_rayleighChannel hM hα] with hc hhc
  have hnn : 0 ≤ ccInstSensingRate N L p αs hs hc := by
    rw [ccInstSensingRate_def, sensingRate_def]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) ?_
    have hterm : 0 ≤ p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2 := by
      positivity
    exact Real.logb_nonneg one_lt_two (by linarith)
  rw [Real.norm_of_nonneg hnn]
  by_cases hhs : hs = 0
  · subst hhs
    simp [B, ccInstSensingRate_def]
  · rw [ccInstSensingRate_def]
    simpa [B, scSensingRate_eq N L p αs hhs] using
      sensingRate_le_scSensingRate N L hp hαs hhs (ccBeamformer_norm_eq_one hhc)

/-- High-SNR asymptotic expansion of the C-C average sensing rate:
`R_s^c - L⁻¹ (log_2 p + log_2(L N α_s ‖h_s‖^2) - ∑_{i=1}^{M-1} 1 / (i ln 2)) → 0` as `p → ∞`. -/
theorem tendsto_ccAvgSensingRate_sub_asymp {M : ℕ} (hM : 0 < M) {N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) {αc αs : ℝ} (hαc : 0 < αc) (hαs : 0 < αs)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto
      (fun p ↦ ccAvgSensingRate N L p αc αs hs -
        ((L : ℝ)⁻¹ * (Real.logb 2 p + Real.logb 2 ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2) -
          ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2))))
      atTop (𝓝 0) := by
  set P := rayleighChannelMeasure M αc
  set c : ℝ := (N : ℝ) * (L : ℝ) * αs
  have hc_pos : 0 < c := by positivity
  have hhs_pos : 0 < ‖hs‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhs)
  have hlaw_norm := hasLaw_norm_sq_rayleighChannel hM hαc
  have hlaw_in := hasLaw_norm_inner_sq_rayleighChannel hαc hhs
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog_norm_g := ProbabilityTheory.integrable_log_gammaMeasure hMpos (inv_pos.mpr hαc)
  have hlog_in_g := ProbabilityTheory.integrable_log_gammaMeasure zero_lt_one
    (inv_pos.mpr (mul_pos hαc hhs_pos))
  have hlog_norm_int : Integrable (fun hc : EuclideanSpace ℂ (Fin M) ↦ Real.log (‖hc‖ ^ 2)) P :=
    integrable_comp_of_hasLaw hlaw_norm hlog_norm_g
  have hlog_in_int : Integrable
      (fun hc : EuclideanSpace ℂ (Fin M) ↦ Real.log (‖inner ℂ hs hc‖ ^ 2)) P :=
    integrable_comp_of_hasLaw hlaw_in hlog_in_g
  have hint_norm : (∫ hc, Real.log (‖hc‖ ^ 2) ∂P) = Real.digamma (M : ℝ) + Real.log αc := by
    rw [integral_comp_of_hasLaw hlaw_norm hlog_norm_g.aestronglyMeasurable,
      ProbabilityTheory.integral_log_gammaMeasure hMpos (inv_pos.mpr hαc), Real.log_inv,
      sub_neg_eq_add]
  have hint_in : (∫ hc, Real.log (‖inner ℂ hs hc‖ ^ 2) ∂P) =
      Real.digamma 1 + Real.log (αc * ‖hs‖ ^ 2) := by
    rw [integral_comp_of_hasLaw hlaw_in hlog_in_g.aestronglyMeasurable,
      ProbabilityTheory.integral_log_gammaMeasure zero_lt_one (inv_pos.mpr (mul_pos hαc hhs_pos)),
      Real.log_inv, sub_neg_eq_add]
  set Y : EuclideanSpace ℂ (Fin M) → ℝ := fun hc ↦ c * (‖inner ℂ hs hc‖ ^ 2 / ‖hc‖ ^ 2)
  have hY_pos : ∀ᵐ hc ∂P, 0 < Y hc := by
    filter_upwards [ae_ne_zero_rayleighChannel hM hαc,
      ae_inner_ne_zero_rayleighChannel hαc hhs] with hc hhc hin
    exact mul_pos hc_pos (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hin))
      (sq_pos_of_pos (norm_pos_iff.mpr hhc)))
  have hY_meas : AEStronglyMeasurable Y P := by
    have hm1 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ hs hc‖ ^ 2) :=
      ((continuous_const.inner continuous_id).norm.pow 2).measurable
    have hm2 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2) :=
      (continuous_norm.pow 2).measurable
    exact (measurable_const.mul (hm1.div hm2)).aestronglyMeasurable
  have hlogY_ae : (fun hc ↦ Real.log (Y hc)) =ᵐ[P]
      fun hc ↦ Real.log c + Real.log (‖inner ℂ hs hc‖ ^ 2) - Real.log (‖hc‖ ^ 2) := by
    filter_upwards [ae_ne_zero_rayleighChannel hM hαc,
      ae_inner_ne_zero_rayleighChannel hαc hhs] with hc hhc hin
    have h1 : ‖inner ℂ hs hc‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hin)).ne'
    have h2 : ‖hc‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hhc)).ne'
    simp only [Y]
    rw [Real.log_mul hc_pos.ne' (div_ne_zero h1 h2), Real.log_div h1 h2]
    ring
  have hlog_add_int : Integrable
      (fun hc : EuclideanSpace ℂ (Fin M) ↦ Real.log c + Real.log (‖inner ℂ hs hc‖ ^ 2)) P :=
    (integrable_const (Real.log c)).fun_add hlog_in_int
  have hlogY_int : Integrable (fun hc ↦ Real.log (Y hc)) P := by
    refine (hlog_add_int.sub hlog_norm_int).congr ?_
    filter_upwards [hlogY_ae] with hc h
    simpa [Pi.sub_apply] using h.symm
  have hrem := tendsto_integral_log_one_add_inv_mul hY_pos hY_meas hlogY_int
  have hscaled : Tendsto
      (fun p : ℝ ↦ (L : ℝ)⁻¹ * ((Real.log 2)⁻¹ * ∫ hc, Real.log (1 + (p * Y hc)⁻¹) ∂P))
      atTop (𝓝 0) := by
    simpa using (hrem.const_mul (Real.log 2)⁻¹).const_mul (L : ℝ)⁻¹
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have hcc_eq : (fun hc ↦ ccInstSensingRate N L p αs hs hc) =ᵐ[P]
      fun hc ↦ (L : ℝ)⁻¹ * (Real.log (1 + p * Y hc) / Real.log 2) := by
    filter_upwards [ae_ne_zero_rayleighChannel hM hαc] with hc _
    rw [ccInstSensingRate_def, sensingRate_def, ccBeamformer_def, Real.logb]
    have hnorm_in : ‖inner ℂ ((‖hc‖⁻¹ : ℝ) • hc) hs‖ ^ 2 = ‖inner ℂ hs hc‖ ^ 2 / ‖hc‖ ^ 2 := by
      rw [norm_inner_real_smul_left, abs_inv, abs_norm, norm_inner_symm, mul_pow, inv_pow,
        div_eq_inv_mul]
    rw [hnorm_in]
    simp only [Y, c]
    ring_nf
  have hsplit : (fun hc ↦ Real.log (1 + p * Y hc)) =ᵐ[P]
      fun hc ↦ (Real.log p + Real.log (Y hc)) + Real.log (1 + (p * Y hc)⁻¹) := by
    filter_upwards [hY_pos] with hc hYc
    have hpY : 0 < p * Y hc := mul_pos hp hYc
    have hfac : 1 + p * Y hc = (p * Y hc) * (1 + (p * Y hc)⁻¹) := by field_simp [hpY.ne']; ring
    rw [hfac, Real.log_mul hpY.ne' (by positivity), Real.log_mul hp.ne' hYc.ne']
  have hint_log1 : Integrable (fun hc ↦ Real.log (1 + p * Y hc)) P := by
    have hcc := (integrable_ccInstSensingRate hM N L hαc hp.le hαs.le hs).congr hcc_eq
    have hLne : (L : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hL.ne')
    refine ((hcc.const_mul (L : ℝ)).const_mul (Real.log 2)).congr (Eventually.of_forall fun hc ↦ ?_)
    field_simp [hLne, log_two_ne_zero]
  have hpY_add_int : Integrable (fun hc ↦ Real.log p + Real.log (Y hc)) P :=
    (integrable_const _).fun_add hlogY_int
  have hint_rem : Integrable (fun hc ↦ Real.log (1 + (p * Y hc)⁻¹)) P := by
    refine (hint_log1.sub hpY_add_int).congr ?_
    filter_upwards [hsplit] with hc h
    simp only [Pi.sub_apply]; linarith
  have hint_logY : (∫ hc, Real.log (Y hc) ∂P) =
      Real.log ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2) -
        ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / (i : ℝ) := by
    rw [integral_congr_ae hlogY_ae,
      MeasureTheory.integral_sub hlog_add_int hlog_norm_int,
      MeasureTheory.integral_add (integrable_const _) hlog_in_int, integral_const,
      probReal_univ, one_smul, hint_in, hint_norm, digamma_nat_eq_digamma_one_add_harmonic hM,
      Real.log_mul hαc.ne' hhs_pos.ne']
    have hlog_prod : Real.log c + Real.log (‖hs‖ ^ 2) =
        Real.log ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2) := by
      rw [← Real.log_mul hc_pos.ne' hhs_pos.ne']
      congr 1; simp only [c]; ring
    linarith
  have havg : ccAvgSensingRate N L p αc αs hs =
      (L : ℝ)⁻¹ * ((Real.log p + (Real.log ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2) -
        ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / (i : ℝ)) +
        ∫ hc, Real.log (1 + (p * Y hc)⁻¹) ∂P) / Real.log 2) := by
    rw [ccAvgSensingRate_def, integral_congr_ae hcc_eq, integral_const_mul, integral_div,
      integral_congr_ae hsplit, MeasureTheory.integral_add hpY_add_int hint_rem,
      MeasureTheory.integral_add (integrable_const _) hlogY_int, integral_const,
      probReal_univ, one_smul, hint_logY]
  rw [havg]
  have hsum_div : (∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / (i : ℝ)) / Real.log 2 =
      ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [div_div]
  simp only [Real.logb]
  rw [← hsum_div]
  field_simp [log_two_ne_zero]
  ring

/-- High-SNR slope of the C-C average sensing rate equals `L⁻¹`. -/
theorem tendsto_ccAvgSensingRate_div_logb {M : ℕ} (hM : 0 < M) {N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) {αc αs : ℝ} (hαc : 0 < αc) (hαs : 0 < αs)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto (fun p ↦ ccAvgSensingRate N L p αc αs hs / Real.logb 2 p) atTop (𝓝 (L : ℝ)⁻¹) := by
  refine tendsto_div_logb_of_sub_linear (s := (L : ℝ)⁻¹)
    (c := (L : ℝ)⁻¹ * (Real.logb 2 ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2) -
      ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2))) ?_
  convert tendsto_ccAvgSensingRate_sub_asymp hM hN hL hαc hαs hhs using 2 with p
  ring

/-- High-SNR power-offset characterization of the C-C average sensing rate. -/
theorem tendsto_ccAvgSensingRate_sub_offset {M : ℕ} (hM : 0 < M) {N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) {αc αs : ℝ} (hαc : 0 < αc) (hαs : 0 < αs)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto
      (fun p ↦ ccAvgSensingRate N L p αc αs hs -
        (L : ℝ)⁻¹ * (Real.logb 2 p - ccSensingPowerOffset N L αs hs))
      atTop (𝓝 0) := by
  convert tendsto_ccAvgSensingRate_sub_asymp hM hN hL hαc hαs hhs using 2 with p
  rw [ccSensingPowerOffset_def]
  ring

/-! ### Section III-B (Part 2): S-C High-SNR Sensing Rate and Offset Gap -/

/-- High-SNR asymptotic expansion of the S-C sensing rate:
`R_s^s - L⁻¹ (log_2 p + log_2(L N α_s ‖h_s‖^2)) → 0` as `p → ∞`. -/
theorem tendsto_scSensingRate_sub_asymp {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {αs : ℝ} (hαs : 0 < αs) {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto
      (fun p ↦ scSensingRate N L p αs hs -
        (L : ℝ)⁻¹ * (Real.logb 2 p + Real.logb 2 ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2)))
      atTop (𝓝 0) := by
  set c : ℝ := (L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2
  have hc_pos : 0 < c := by
    have : 0 < ‖hs‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhs)
    positivity
  have hinv : Tendsto (fun p : ℝ ↦ (p * c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hc_pos tendsto_id)
  have hadd : Tendsto (fun p : ℝ ↦ 1 + (p * c)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hlog : Tendsto (fun p : ℝ ↦ (L : ℝ)⁻¹ * (Real.log (1 + (p * c)⁻¹) / Real.log 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ ↦ Real.log (1 + (p * c)⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
    simpa using (h1.div_const (Real.log 2)).const_mul (L : ℝ)⁻¹
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [scSensingRate_eq N L p αs hhs]
  have hpc : 0 < p * c := mul_pos hp hc_pos
  have heq : 1 + p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2 = (p * c) * (1 + (p * c)⁻¹) := by
    simp only [c]; field_simp [hpc.ne']; ring
  rw [heq]
  simp only [Real.logb]
  rw [Real.log_mul hpc.ne' (by positivity), Real.log_mul hp.ne' hc_pos.ne']
  ring

/-- High-SNR slope of the S-C sensing rate equals `L⁻¹`. -/
theorem tendsto_scSensingRate_div_logb {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {αs : ℝ} (hαs : 0 < αs) {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto (fun p ↦ scSensingRate N L p αs hs / Real.logb 2 p) atTop (𝓝 (L : ℝ)⁻¹) := by
  refine tendsto_div_logb_of_sub_linear (s := (L : ℝ)⁻¹)
    (c := (L : ℝ)⁻¹ * Real.logb 2 ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2)) ?_
  convert tendsto_scSensingRate_sub_asymp hN hL hαs hhs using 2 with p
  ring

/-- High-SNR power-offset characterization of the S-C sensing rate. -/
theorem tendsto_scSensingRate_sub_offset {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {αs : ℝ} (hαs : 0 < αs) {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto
      (fun p ↦ scSensingRate N L p αs hs -
        (L : ℝ)⁻¹ * (Real.logb 2 p - scSensingPowerOffset N L αs hs))
      atTop (𝓝 0) := by
  convert tendsto_scSensingRate_sub_asymp hN hL hαs hhs using 2 with p
  rw [scSensingPowerOffset_def]
  ring

/-- Difference between the C-C and S-C sensing high-SNR power offsets equals
`∑_{i=1}^{M-1} 1 / (i ln 2)`. -/
theorem ccSensingPowerOffset_sub_scSensingPowerOffset {M : ℕ} (N L : ℕ) (αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    ccSensingPowerOffset N L αs hs - scSensingPowerOffset N L αs hs =
      ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2) := by
  rw [ccSensingPowerOffset_def, scSensingPowerOffset_def]
  ring

/-- The harmonic power-offset gap `∑_{i=1}^{M-1} 1 / (i ln 2)` is strictly increasing in the
number of transmit antennas `M ≥ 1`. -/
theorem strictMonoOn_harmonic_div_log_two :
    StrictMonoOn (fun M : ℕ ↦ ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2))
      (Ici 1) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  have h1 : 1 ≤ M₁ := Set.mem_Ici.mp hM₁
  have h2 : 1 ≤ M₂ := Set.mem_Ici.mp hM₂
  refine Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
    (i := M₂ - 1) ?_ ?_ ?_ ?_
  · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  · intro hmem
    rw [Finset.mem_Icc] at hmem
    omega
  · have hpos : (0 : ℝ) < ((M₂ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos one_pos (mul_pos hpos log_two_pos)
  · intro i _ _
    positivity

/-- The sensing high-SNR power-offset gap between the C-C and S-C designs strictly increases with
the number of transmit antennas `M ≥ 1`. -/
theorem ccSensingPowerOffset_sub_scSensingPowerOffset_lt_of_lt
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hlt : M₁ < M₂) (N L : ℕ) (αs : ℝ)
    (hs₁ : EuclideanSpace ℂ (Fin M₁)) (hs₂ : EuclideanSpace ℂ (Fin M₂)) :
    ccSensingPowerOffset N L αs hs₁ - scSensingPowerOffset N L αs hs₁ <
      ccSensingPowerOffset N L αs hs₂ - scSensingPowerOffset N L αs hs₂ := by
  rw [ccSensingPowerOffset_sub_scSensingPowerOffset,
    ccSensingPowerOffset_sub_scSensingPowerOffset]
  exact strictMonoOn_harmonic_div_log_two hM₁ (hM₁.trans hlt.le) hlt

/-! ### Section III-B (Part 3): S-C Ergodic Communication Rate, Outage, and Offset Gap -/

private lemma hasLaw_norm_inner_scBeamformer {M : ℕ} {αc : ℝ} (hα : 0 < αc)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    HasLaw (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ (scBeamformer hs) hc‖ ^ 2)
      (gammaMeasure 1 αc⁻¹) (rayleighChannelMeasure M αc) := by
  have hw_norm : ‖scBeamformer hs‖ = 1 := scBeamformer_norm_eq_one hhs
  have hw_ne : scBeamformer hs ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
  have h := hasLaw_norm_inner_sq_rayleighChannel hα hw_ne
  rwa [hw_norm, one_pow, mul_one] at h

/-- Under Rayleigh fading `h_c ~ CN(0, α_c I_M)`, the instantaneous S-C communication rate is
integrable. -/
theorem integrable_scInstCommRate {M : ℕ} {p αc : ℝ} (hα : 0 < αc) (hp : 0 ≤ p)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Integrable (scInstCommRate p hs) (rayleighChannelMeasure M αc) := by
  have hint : Integrable (fun x : ℝ ↦ Real.logb 2 (1 + p * x)) (gammaMeasure 1 αc⁻¹) := by
    simpa [Real.logb] using
      (integrable_log_one_add_mul_gammaMeasure zero_lt_one (inv_pos.mpr hα) hp).div_const
        (Real.log 2)
  have hfn : scInstCommRate p hs =
      fun hc : EuclideanSpace ℂ (Fin M) ↦
        Real.logb 2 (1 + p * ‖inner ℂ (scBeamformer hs) hc‖ ^ 2) := by
    ext hc; rw [scInstCommRate_def, commRate_def]
  rw [hfn]
  exact integrable_comp_of_hasLaw (f := fun x : ℝ ↦ Real.logb 2 (1 + p * x))
    (hasLaw_norm_inner_scBeamformer hα hhs) hint

/-- The S-C ergodic communication rate coincides with the single-antenna (`M = 1`) C-C ergodic
communication rate. -/
theorem scErgodicCommRate_eq_ccErgodicCommRate_one {M : ℕ} (p : ℝ) {αc : ℝ} (hα : 0 < αc)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    scErgodicCommRate p αc hs = ccErgodicCommRate 1 p αc := by
  have hlaw_cc : HasLaw (fun hc : EuclideanSpace ℂ (Fin 1) ↦ ‖hc‖ ^ 2)
      (gammaMeasure 1 αc⁻¹) (rayleighChannelMeasure 1 αc) := by
    simpa using hasLaw_norm_sq_rayleighChannel Nat.one_pos hα
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.logb 2 (1 + p * x))
      (gammaMeasure 1 αc⁻¹) :=
    ((Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))
      |>.div_const (Real.log 2)).aestronglyMeasurable
  rw [scErgodicCommRate_def, ccErgodicCommRate_def]
  have h1 : (∫ hc, scInstCommRate p hs hc ∂rayleighChannelMeasure M αc) =
      ∫ x, Real.logb 2 (1 + p * x) ∂gammaMeasure 1 αc⁻¹ := by
    simp_rw [scInstCommRate_def, commRate_def]
    exact integral_comp_of_hasLaw (hasLaw_norm_inner_scBeamformer hα hhs) hmeas
  have h2 : (∫ hc, ccInstCommRate p hc ∂rayleighChannelMeasure 1 αc) =
      ∫ x, Real.logb 2 (1 + p * x) ∂gammaMeasure 1 αc⁻¹ := by
    simp_rw [ccInstCommRate_def]
    exact integral_comp_of_hasLaw hlaw_cc hmeas
  rw [h1, h2]

/-- Exact closed-form expression for the S-C ergodic communication rate. -/
theorem scErgodicCommRate_eq {M : ℕ} {p αc : ℝ} (hp : 0 < p) (hα : 0 < αc)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    scErgodicCommRate p αc hs =
      -Real.exp (1 / (p * αc)) * Real.cauchyExpIntegral (-1 / (p * αc)) / Real.log 2 := by
  rw [scErgodicCommRate_eq_ccErgodicCommRate_one p hα hhs,
    ccErgodicCommRate_eq Nat.one_pos hp hα]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero]
  ring

/-- High-SNR asymptotic expansion of the S-C ergodic communication rate:
`R_c^s - (log_2 p + log_2 α_c + ψ(1) / ln 2) → 0` as `p → ∞`. -/
theorem tendsto_scErgodicCommRate_sub_asymp {M : ℕ} {αc : ℝ} (hα : 0 < αc)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto
      (fun p ↦ scErgodicCommRate p αc hs -
        (Real.logb 2 p + Real.logb 2 αc + Real.digamma 1 / Real.log 2))
      atTop (𝓝 0) := by
  simpa [scErgodicCommRate_eq_ccErgodicCommRate_one _ hα hhs] using
    tendsto_ccErgodicCommRate_sub_asymp Nat.one_pos hα

/-- High-SNR slope of the S-C ergodic communication rate equals `1`. -/
theorem tendsto_scErgodicCommRate_div_logb {M : ℕ} {αc : ℝ} (hα : 0 < αc)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto (fun p ↦ scErgodicCommRate p αc hs / Real.logb 2 p) atTop (𝓝 1) := by
  simpa [scErgodicCommRate_eq_ccErgodicCommRate_one _ hα hhs] using
    tendsto_ccErgodicCommRate_div_logb Nat.one_pos hα

/-- High-SNR power-offset characterization of the S-C ergodic communication rate. -/
theorem tendsto_scErgodicCommRate_sub_offset {M : ℕ} {αc : ℝ} (hα : 0 < αc)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto (fun p ↦ scErgodicCommRate p αc hs - (Real.logb 2 p - scCommPowerOffset αc))
      atTop (𝓝 0) := by
  convert tendsto_scErgodicCommRate_sub_asymp hα hhs using 2 with p
  rw [scCommPowerOffset_def]
  ring

/-- The S-C outage probability coincides with the single-antenna (`M = 1`) C-C outage
probability. -/
theorem scOutageProb_eq_ccOutageProb_one {M : ℕ} (p : ℝ) {αc : ℝ} (hα : 0 < αc) (R0 : ℝ)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    scOutageProb p αc R0 hs = ccOutageProb 1 p αc R0 := by
  have hlaw_cc : HasLaw (fun hc : EuclideanSpace ℂ (Fin 1) ↦ ‖hc‖ ^ 2)
      (gammaMeasure 1 αc⁻¹) (rayleighChannelMeasure 1 αc) := by
    simpa using hasLaw_norm_sq_rayleighChannel Nat.one_pos hα
  set S : Set ℝ := {x : ℝ | Real.logb 2 (1 + p * x) < R0}
  have hS : MeasurableSet S := by
    have hmeas : Measurable (fun x : ℝ ↦ Real.logb 2 (1 + p * x)) :=
      (Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))
        |>.div_const (Real.log 2)
    exact measurableSet_lt hmeas measurable_const
  rw [scOutageProb_def, ccOutageProb_def]
  have hset1 : {hc : EuclideanSpace ℂ (Fin M) | scInstCommRate p hs hc < R0} =
      (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ (scBeamformer hs) hc‖ ^ 2) ⁻¹' S := by
    ext hc; simp [S, scInstCommRate_def]
  have hset2 : {hc : EuclideanSpace ℂ (Fin 1) | ccInstCommRate p hc < R0} =
      (fun hc : EuclideanSpace ℂ (Fin 1) ↦ ‖hc‖ ^ 2) ⁻¹' S := by
    ext hc; simp [S]
  rw [hset1, hset2,
    measureReal_preimage_of_hasLaw (hasLaw_norm_inner_scBeamformer hα hhs) hS,
    measureReal_preimage_of_hasLaw hlaw_cc hS]

/-- Exact closed-form expression for the S-C outage probability. -/
theorem scOutageProb_eq {M : ℕ} {p αc R0 : ℝ} (hp : 0 < p) (hα : 0 < αc) (hR0 : 0 ≤ R0)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    scOutageProb p αc R0 hs = 1 - Real.exp (-(2 ^ R0 - 1) / (p * αc)) := by
  have hx : 0 ≤ (2 ^ R0 - 1) / (p * αc) :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR0)) (mul_pos hp hα).le
  rw [scOutageProb_eq_ccOutageProb_one p hα R0 hhs,
    ccOutageProb_eq_regularizedGamma Nat.one_pos hp hα, Nat.cast_one,
    TauCeti.regularizedGamma_one hx, neg_div]

/-- High-SNR asymptotic equivalence of the S-C outage probability:
`P_c^s / ((2^{R_0} - 1) / (p α_c)) → 1` as `p → ∞`. -/
theorem tendsto_scOutageProb_asymp {M : ℕ} {αc R0 : ℝ} (hα : 0 < αc) (hR0 : 0 < R0)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto (fun p ↦ scOutageProb p αc R0 hs / ((2 ^ R0 - 1) / (p * αc))) atTop (𝓝 1) := by
  simpa [scOutageProb_eq_ccOutageProb_one _ hα R0 hhs, pow_one, Nat.factorial_one, Nat.cast_one,
    mul_one] using tendsto_ccOutageProb_asymp Nat.one_pos hα hR0

/-- The diversity order of the S-C outage probability equals `1`. -/
theorem tendsto_scOutageProb_diversityOrder {M : ℕ} {αc R0 : ℝ} (hα : 0 < αc) (hR0 : 0 < R0)
    {hs : EuclideanSpace ℂ (Fin M)} (hhs : hs ≠ 0) :
    Tendsto (fun p ↦ -Real.log (scOutageProb p αc R0 hs) / Real.log p) atTop (𝓝 1) := by
  simpa [scOutageProb_eq_ccOutageProb_one _ hα R0 hhs] using
    tendsto_ccOutageProb_diversityOrder Nat.one_pos hα hR0

/-- Difference between the S-C and C-C communication high-SNR power offsets in terms of the
digamma function: `L_c^s - L_c^c = (ψ(M) - ψ(1)) / ln 2`. -/
theorem scCommPowerOffset_sub_ccCommPowerOffset (M : ℕ) (αc : ℝ) :
    scCommPowerOffset αc - ccCommPowerOffset M αc =
      (Real.digamma (M : ℝ) - Real.digamma 1) / Real.log 2 := by
  rw [scCommPowerOffset_def, ccCommPowerOffset_def]
  ring

/-- Difference between the S-C and C-C communication high-SNR power offsets as a harmonic sum:
`L_c^s - L_c^c = ∑_{i=1}^{M-1} 1 / (i ln 2)` for `M ≥ 1`. -/
theorem scCommPowerOffset_sub_ccCommPowerOffset_eq_sum {M : ℕ} (hM : 0 < M) (αc : ℝ) :
    scCommPowerOffset αc - ccCommPowerOffset M αc =
      ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2) := by
  rw [scCommPowerOffset_sub_ccCommPowerOffset, digamma_nat_eq_digamma_one_add_harmonic hM,
    add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [div_div]

/-- The communication high-SNR power-offset gap between the S-C and C-C designs strictly increases
with the number of transmit antennas `M ≥ 1`. -/
theorem strictMonoOn_scCommPowerOffset_sub_ccCommPowerOffset (αc : ℝ) :
    StrictMonoOn (fun M : ℕ ↦ scCommPowerOffset αc - ccCommPowerOffset M αc) (Ici 1) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  dsimp only
  have h1 : 0 < M₁ := Set.mem_Ici.mp hM₁
  have h2 : 0 < M₂ := h1.trans hlt
  rw [scCommPowerOffset_sub_ccCommPowerOffset_eq_sum h1,
    scCommPowerOffset_sub_ccCommPowerOffset_eq_sum h2]
  exact strictMonoOn_harmonic_div_log_two hM₁ hM₂ hlt

end

end Papers.arxiv_2307_15023
