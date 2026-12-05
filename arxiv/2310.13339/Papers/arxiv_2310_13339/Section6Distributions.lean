module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Sirio Legramanti,
   "Bootstrap-based tests for the total time on test and the excess wealth orders",
   arXiv:2310.13339, https://arxiv.org/abs/2310.13339, DOI:
   https://doi.org/10.1016/j.jspi.2025.106315. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13339.Defs
public import Papers.arxiv_2310_13339.TransformsAndOrders
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.Distributions.GeneralizedBetaPrime
public import PaperLib.Statistics.Survival.MonotoneHazard
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Statistics.Survival.ConvexTransformOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Quantile

/-!
# Section 6 Distributions (`W(a,b)` and `SM(a,b,c)`), Ageing Properties, and Line 383 Analysis

Formalizes the Section 6 parametric distributions (`manuscript-TTT_-_REV_-_bw.tex`, lines 373–400):
- closed-form TTT transform of the Weibull distribution `W(a, b)` via the upper incomplete Gamma
  function (`tttTransform_weibullMeasure`, `tttTransform_weibullMeasure_one`);
- analysis of Section 6.1 (line 383): disproof of `W(a, 1) ≥_{ttt} W(2, 1)` for `a ≥ 2` at
  `a = 41 / 20` (`erratum_L383_weibull_ttt_false`), verification of `W(2, 1) ≱_{ttt} W(a, 1)`
  for `a > 2` and `0 < a < 2` (with `W(2, 1) ≥_{ttt} W(2, 1)` at `a = 2 > 1` and crossing
  failures of `T_{W(a,1)} > T_{W(2,1)}` at `a = 41 / 20` and `0 < a < 2`);
- Weibull ageing properties (`isIFR_weibullMeasure`, `isNBUE_weibullMeasure` for `1 ≤ a`, and
  `isDFR_weibullMeasure`, `isNWUE_weibullMeasure` for `0 < a ≤ 1`, line 391);
- quantile and TTT transform properties of the canonical `ProbabilityTheory.singhMaddalaMeasure`
  (`quantile_singhMaddalaMeasure_eq`, Euler integral `tttTransform_singhMaddalaMeasure`, and
  endpoint `tttTransform_singhMaddalaMeasure_one`), and proof that `SM(a, b, c)` is neither NBUE
  nor NWUE when `a > 0, b > 1, c > 0, a * b > 1` (Section 6.2, line 400).
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

/-! ### Weibull TTT transform (Section 6, line 376) -/

/-- Continuity of the Weibull CDF on `ℝ` for `0 < a`, `0 < b`. -/
theorem continuous_cdf_weibullMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (cdf (weibullMeasure a b)) := by
  have heq : (cdf (weibullMeasure a b) : ℝ → ℝ) =
      fun x ↦ 1 - Real.exp (-((max 0 x) / b) ^ a) := by
    ext x
    rw [cdf_weibullMeasure_eq ha hb]
    by_cases hx : x ≤ 0
    · rw [ite_eq_left hx, max_eq_left hx, zero_div, Real.zero_rpow ha.ne', neg_zero, Real.exp_zero,
        sub_self]
    · rw [ite_eq_right hx, max_eq_right (not_le.mp hx).le]
  rw [heq]
  have hrpow : Continuous fun x : ℝ ↦ ((max 0 x) / b) ^ a :=
    ((continuous_const.max continuous_id).div_const b).rpow_const fun _ ↦ Or.inr ha.le
  exact continuous_const.sub (Real.continuous_exp.comp hrpow.neg)

/-- Strict monotonicity of the Weibull CDF on `{x | 0 < cdf (weibullMeasure a b) x < 1}`. -/
theorem strictMonoOn_cdf_weibullMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (cdf (weibullMeasure a b)) (cdf (weibullMeasure a b) ⁻¹' Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by
    by_contra hle
    have hcdf0 : cdf (weibullMeasure a b) x = 0 := by
      rw [cdf_weibullMeasure_eq ha hb, ite_eq_left_iff.mpr fun h ↦ absurd (not_lt.mp hle) h]
    exact hx.1.ne' hcdf0
  have hy0 : 0 < y := hx0.trans hxy
  rw [cdf_weibullMeasure_eq ha hb x, cdf_weibullMeasure_eq ha hb y,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx0.not_ge,
    ite_eq_right_iff.mpr fun h ↦ absurd h hy0.not_ge]
  have hpow : (x / b) ^ a < (y / b) ^ a :=
    Real.rpow_lt_rpow (div_pos hx0 hb).le (div_lt_div_of_pos_right hxy hb) ha
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hpow)]

/-- Closed-form quantile function of `weibullMeasure a b` for `p ∈ (0, 1)`. -/
theorem quantile_weibullMeasure {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (weibullMeasure a b).quantile p = b * (-Real.log (1 - p)) ^ (1 / a) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_pos : 0 < -Real.log (1 - p) :=
    neg_pos.mpr (Real.log_neg h1p (sub_lt_self 1 hp0))
  have hq_pos : 0 < b * (-Real.log (1 - p)) ^ (1 / a) :=
    mul_pos hb (Real.rpow_pos_of_pos hlog_pos _)
  refine Measure.quantile_eq_of_cdf_eq (weibullMeasure a b)
    (strictMonoOn_cdf_weibullMeasure ha hb) ?_ ⟨hp0, hp1⟩
  rw [cdf_weibullMeasure_eq ha hb, ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.not_ge]
  have hdiv : (b * (-Real.log (1 - p)) ^ (1 / a)) / b = (-Real.log (1 - p)) ^ (1 / a) :=
    mul_div_cancel_left₀ _ hb.ne'
  rw [hdiv, ← Real.rpow_mul hlog_pos.le, one_div_mul_cancel ha.ne', Real.rpow_one, neg_neg,
    Real.exp_log h1p]
  ring

/-- Closed-form TTT transform of `weibullMeasure a b` (`manuscript-TTT_-_REV_-_bw.tex`, line 376):
for `0 < a`, `0 < b`, and `p ∈ [0, 1)`,
`T_{W(a,b)}(p) = (b / a) * (Γ(1/a, 0) - Γ(1/a, -log(1 - p)))`. -/
theorem tttTransform_weibullMeasure {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    tttTransform (weibullMeasure a b) p =
      (b / a) * (Real.upperIncompleteGamma (1 / a) 0 -
        Real.upperIncompleteGamma (1 / a) (-Real.log (1 - p))) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp
  · have hp1 : p < 1 := hp.2
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hlog_pos : 0 < -Real.log (1 - p) :=
      neg_pos.mpr (Real.log_neg h1p (sub_lt_self 1 hp0))
    set q : ℝ := b * (-Real.log (1 - p)) ^ (1 / a)
    have hq_pos : 0 < q := mul_pos hb (Real.rpow_pos_of_pos hlog_pos _)
    rw [tttTransform_of_mem_Ioo _ hp0 hp1, quantile_weibullMeasure ha hb hp0 hp1, rmst_def]
    have hcongr : ∫ t in Set.Ioc 0 q, survivalFun (weibullMeasure a b) t =
        ∫ t in (0 : ℝ)..q, Real.exp (-((t / b) ^ a)) := by
      rw [intervalIntegral.integral_of_le hq_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [survivalFun_def, cdf_weibullMeasure_eq ha hb t,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.not_ge]
      ring
    rw [hcongr]
    let g : ℝ → ℝ := fun t ↦ -(b / a) * Real.upperIncompleteGamma (1 / a) ((t / b) ^ a)
    have hg_cont : ContinuousOn g (Set.Icc 0 q) := by
      have hu : ContinuousOn (fun t : ℝ ↦ (t / b) ^ a) (Set.Icc 0 q) :=
        ((continuous_id.div_const b).continuousOn).rpow_const fun _ _ ↦ Or.inr ha.le
      exact continuousOn_const.mul
        ((Real.continuous_upperIncompleteGamma (by positivity)).comp_continuousOn hu)
    have hg_deriv : ∀ t ∈ Set.Ioo 0 q, HasDerivAt g (Real.exp (-((t / b) ^ a))) t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have htb_pos : 0 < t / b := div_pos ht_pos hb
      have hu_pos : 0 < (t / b) ^ a := Real.rpow_pos_of_pos htb_pos a
      have hu_deriv : HasDerivAt (fun z : ℝ ↦ (z / b) ^ a) ((a / b) * (t / b) ^ (a - 1)) t := by
        have h := ((hasDerivAt_id t).div_const b).rpow_const (p := a) (Or.inl htb_pos.ne')
        refine h.congr_deriv ?_
        dsimp
        ring
      have hG_deriv := Real.hasDerivAt_upperIncompleteGamma (1 / a) hu_pos
      have hcomp := (hG_deriv.comp t hu_deriv).const_mul (-(b / a))
      refine hcomp.congr_deriv ?_
      have hrpow_mul : ((t / b) ^ a) ^ (1 / a - 1) * (t / b) ^ (a - 1) = 1 := by
        rw [← Real.rpow_mul htb_pos.le, ← Real.rpow_add htb_pos]
        have hexp : a * (1 / a - 1) + (a - 1) = 0 := by
          field_simp [ha.ne']
          ring
        rw [hexp, Real.rpow_zero]
      calc
        -(b / a) * (-(((t / b) ^ a) ^ (1 / a - 1) * Real.exp (-((t / b) ^ a))) *
            ((a / b) * (t / b) ^ (a - 1))) =
            ((b / a) * (a / b)) * (((t / b) ^ a) ^ (1 / a - 1) * (t / b) ^ (a - 1)) *
              Real.exp (-((t / b) ^ a)) := by ring
        _ = 1 * 1 * Real.exp (-((t / b) ^ a)) := by
            rw [hrpow_mul, show (b / a) * (a / b) = 1 by field_simp [ha.ne', hb.ne']]
        _ = Real.exp (-((t / b) ^ a)) := by ring
    have hint_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-((t / b) ^ a))) volume 0 q := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hq_pos.le]
      have hu : ContinuousOn (fun t : ℝ ↦ (t / b) ^ a) (Set.Icc 0 q) :=
        ((continuous_id.div_const b).continuousOn).rpow_const fun _ _ ↦ Or.inr ha.le
      exact Real.continuous_exp.comp_continuousOn hu.neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq_pos.le hg_cont hg_deriv
      hint_exp]
    have h0_pow : ((0 : ℝ) / b) ^ a = 0 := by
      rw [zero_div, Real.zero_rpow ha.ne']
    have hq_pow : (q / b) ^ a = -Real.log (1 - p) := by
      dsimp [q]
      rw [mul_div_cancel_left₀ _ hb.ne', ← Real.rpow_mul hlog_pos.le,
        one_div_mul_cancel ha.ne', Real.rpow_one]
    dsimp [g]
    rw [h0_pow, hq_pow]
    ring

/-- Mean of `weibullMeasure a b` as the endpoint value `T_{W(a,b)}(1)`. -/
theorem tttTransform_weibullMeasure_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tttTransform (weibullMeasure a b) 1 = b * Real.Gamma (1 + 1 / a) := by
  rw [tttTransform_one, integral_id_weibullMeasure ha hb]

/-! ### Weibull ageing properties (Section 6.2, line 391) -/

/-- A Weibull distribution `W(a, b)` with `a ≥ 1` has increasing failure rate (`IsIFR`). -/
theorem isIFR_weibullMeasure {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    IsIFR (weibullMeasure a b) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  let _ : IsProbabilityMeasure (weibullMeasure a b) :=
    isProbabilityMeasure_weibullMeasure ha_pos hb
  have hconv : ConvexTransformLe (weibullMeasure a b) (expMeasure 1) := by
    rw [← inv_one, ← weibullMeasure_one_eq_expMeasure 1]
    exact convexTransformLe_weibullMeasure one_pos ha hb one_pos
  have h0 : weibullMeasure a b (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (weibullMeasure_Iic_zero a b)
  exact (convexTransformLe_expMeasure_iff_isIFR (continuous_cdf_weibullMeasure ha_pos hb) h0).mp
    hconv

/-- A Weibull distribution `W(a, b)` with `a ≥ 1` is NBUE (Section 6.2, line 391). -/
theorem isNBUE_weibullMeasure {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    IsNBUE (weibullMeasure a b) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  let _ : IsProbabilityMeasure (weibullMeasure a b) :=
    isProbabilityMeasure_weibullMeasure ha_pos hb
  let _ : IsIFR (weibullMeasure a b) := isIFR_weibullMeasure ha hb
  have hS0 : survivalFun (weibullMeasure a b) 0 = 1 := by
    simp [survivalFun_def, cdf_weibullMeasure_eq ha_pos hb]
  let _ : IsNBU (weibullMeasure a b) := isNBU_of_isIFR hS0
  have hint : Integrable id (weibullMeasure a b) :=
    (integrable_pow_weibullMeasure a b 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have hm : 0 < ∫ x : ℝ, x ∂weibullMeasure a b := by
    rw [integral_id_weibullMeasure ha_pos hb]
    exact mul_pos hb (Real.Gamma_pos_of_pos (by positivity))
  exact isNBUE_of_isNBU
    (measure_mono_null Set.Iio_subset_Iic_self (weibullMeasure_Iic_zero a b)) hint hm

/-- A Weibull distribution `W(a, b)` with `0 < a ≤ 1` has decreasing failure rate (`IsDFR`). -/
theorem isDFR_weibullMeasure {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) :
    IsDFR (weibullMeasure a b) := by
  have hS_pos : ∀ t ≥ 0, 0 < survivalFun (weibullMeasure a b) t := fun t _ ↦ by
    rw [survivalFun_def, cdf_weibullMeasure_eq ha0 hb]
    split_ifs
    · norm_num
    · rw [sub_sub_cancel]; exact Real.exp_pos _
  have hS_cont : ContinuousOn (survivalFun (weibullMeasure a b)) (Set.Ici 0) :=
    ((continuous_const (y := (1 : ℝ))).sub
      (continuous_cdf_weibullMeasure ha0 hb)).continuousOn.congr fun t _ ↦ by
      rw [Pi.sub_apply, survivalFun_def]
  have hderiv : ∀ t > 0, HasDerivAt (cdf (weibullMeasure a b)) (weibullPDFReal a b t) t := by
    intro t ht
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x / b) ^ a) ((a / b) * (t / b) ^ (a - 1)) t := by
      have h := ((hasDerivAt_id t).div_const b).rpow_const (p := a) (Or.inl (div_pos ht hb).ne')
      exact h.congr_deriv (by simp only [id_eq]; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-((x / b) ^ a)))
        (weibullPDFReal a b t) t := by
      rw [weibullPDFReal_of_pos ha0 hb ht]
      exact (hd1.neg.exp.const_sub 1).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
    refine hd2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [cdf_weibullMeasure_eq ha0 hb, ite_eq_right (Set.mem_Ioi.mp hx).not_ge]
  refine (isDFR_iff_antitoneOn_hazard hS_pos hS_cont hderiv).mpr ?_
  intro s hs t ht hst
  have hs_pos : 0 < s := hs
  have ht_pos : 0 < t := ht
  have hform : ∀ u > 0, weibullPDFReal a b u / survivalFun (weibullMeasure a b) u =
      (a / b) * (u / b) ^ (a - 1) := fun u hu ↦ by
    rw [weibullPDFReal_of_pos ha0 hb hu, survivalFun_def, cdf_weibullMeasure_eq ha0 hb,
      ite_eq_right hu.not_ge, sub_sub_cancel, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  dsimp only
  rw [hform s hs_pos, hform t ht_pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos hs_pos hb)
    (div_le_div_of_nonneg_right hst hb.le) (sub_nonpos.mpr ha1)) (div_nonneg ha0.le hb.le)

/-- A Weibull distribution `W(a, b)` with `0 < a ≤ 1` is NWUE (Section 6.2, line 391). -/
theorem isNWUE_weibullMeasure {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) :
    IsNWUE (weibullMeasure a b) := by
  let _ : IsProbabilityMeasure (weibullMeasure a b) :=
    isProbabilityMeasure_weibullMeasure ha0 hb
  let _ : IsDFR (weibullMeasure a b) := isDFR_weibullMeasure ha0 ha1 hb
  let _ : IsNWU (weibullMeasure a b) := isNWU_of_isDFR
  have hint : Integrable id (weibullMeasure a b) :=
    (integrable_pow_weibullMeasure a b 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have hm : 0 < ∫ x : ℝ, x ∂weibullMeasure a b := by
    rw [integral_id_weibullMeasure ha0 hb]
    exact mul_pos hb (Real.Gamma_pos_of_pos (by positivity))
  exact isNWUE_of_isNWU
    (measure_mono_null Set.Iio_subset_Iic_self (weibullMeasure_Iic_zero a b)) hint hm

/-! ### Singh–Maddala distribution `SM(a, b, c)` (Section 6, lines 374–379, 400) -/

/-- Strict monotonicity of the Singh–Maddala CDF on
`{x | 0 < cdf (singhMaddalaMeasure a b c) x < 1}` for `ProbabilityTheory.singhMaddalaMeasure`. -/
theorem strictMonoOn_cdf_singhMaddalaMeasure {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictMonoOn (cdf (singhMaddalaMeasure a b c))
      (cdf (singhMaddalaMeasure a b c) ⁻¹' Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by
    by_contra hle
    exact hx.1.ne' (by
      rw [cdf_singhMaddalaMeasure_eq ha hb hc, ite_eq_left (not_lt.mp hle)])
  have hy0 : 0 < y := hx0.trans hxy
  rw [cdf_singhMaddalaMeasure_eq ha hb hc x, cdf_singhMaddalaMeasure_eq ha hb hc y,
    ite_eq_right hx0.not_ge, ite_eq_right hy0.not_ge]
  have hbase : 1 + (x / c) ^ b < 1 + (y / c) ^ b := by
    gcongr
  have hpow : (1 + (y / c) ^ b) ^ (-a) < (1 + (x / c) ^ b) ^ (-a) :=
    Real.rpow_lt_rpow_of_neg (by positivity) hbase (neg_lt_zero.mpr ha)
  linarith

/-- Closed-form quantile function of `ProbabilityTheory.singhMaddalaMeasure a b c` for
`p ∈ (0, 1)`. -/
theorem quantile_singhMaddalaMeasure_eq {a b c p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) :
    (singhMaddalaMeasure a b c).quantile p = c * ((1 - p) ^ (-1 / a) - 1) ^ (1 / b) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpow1 : 1 < (1 - p) ^ (-1 / a) := by
    rw [show (-1 / a : ℝ) = -(1 / a) by ring, Real.rpow_neg h1p.le]
    refine one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos h1p _, ?_⟩
    exact Real.rpow_lt_one h1p.le (sub_lt_self 1 hp0) (by positivity)
  have hz_pos : 0 < (1 - p) ^ (-1 / a) - 1 := sub_pos.mpr hpow1
  have hq_pos : 0 < c * ((1 - p) ^ (-1 / a) - 1) ^ (1 / b) :=
    mul_pos hc (Real.rpow_pos_of_pos hz_pos _)
  refine Measure.quantile_eq_of_cdf_eq (singhMaddalaMeasure a b c)
    (strictMonoOn_cdf_singhMaddalaMeasure ha hb hc) ?_ ⟨hp0, hp1⟩
  rw [cdf_singhMaddalaMeasure_eq ha hb hc, ite_eq_right hq_pos.not_ge,
    mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_mul hz_pos.le,
    one_div_mul_cancel hb.ne', Real.rpow_one, add_sub_cancel,
    ← Real.rpow_mul h1p.le, show (-1 / a) * (-a) = 1 by field_simp [ha.ne'],
    Real.rpow_one]
  ring

/-- Euler integral representation of the TTT transform of `singhMaddalaMeasure a b c`
(`manuscript-TTT_-_REV_-_bw.tex`, line 378): for `p ∈ (0, 1)`,
`T_{SM(a,b,c)}(p) = (c / b) z^{1/b} ∫_0^1 t^{1/b - 1} (1 + z t)^{-a} dt`, where
`z = (1 - p)^{-1/a} - 1`. -/
theorem tttTransform_singhMaddalaMeasure {a b c p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) :
    tttTransform (singhMaddalaMeasure a b c) p =
      (c / b) * ((1 - p) ^ (-1 / a) - 1) ^ (1 / b) *
        ∫ t in (0 : ℝ)..1, t ^ (1 / b - 1) * (1 + ((1 - p) ^ (-1 / a) - 1) * t) ^ (-a) := by
  let _ : IsProbabilityMeasure (singhMaddalaMeasure a b c) :=
    isProbabilityMeasure_singhMaddalaMeasure ha hb hc
  set z : ℝ := (1 - p) ^ (-1 / a) - 1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpow1 : 1 < (1 - p) ^ (-1 / a) := by
    rw [show (-1 / a : ℝ) = -(1 / a) by ring, Real.rpow_neg h1p.le]
    exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos h1p _,
      Real.rpow_lt_one h1p.le (sub_lt_self 1 hp0) (by positivity)⟩
  have hz_pos : 0 < z := sub_pos.mpr hpow1
  set q : ℝ := c * z ^ (1 / b)
  have hq_pos : 0 < q := mul_pos hc (Real.rpow_pos_of_pos hz_pos _)
  rw [tttTransform_of_mem_Ioo _ hp0 hp1, quantile_singhMaddalaMeasure_eq ha hb hc hp0 hp1,
    rmst_def]
  have hcongr_lhs : ∫ x in Set.Ioc 0 q, survivalFun (singhMaddalaMeasure a b c) x =
      ∫ x in Set.Ioo 0 q, (1 + (x / c) ^ b) ^ (-a) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [survivalFun_def, cdf_singhMaddalaMeasure_eq ha hb hc, ite_eq_right hx.1.not_ge]
    ring
  rw [hcongr_lhs]
  let φ : ℝ → ℝ := fun t ↦ c * (z * t) ^ (1 / b)
  let φ' : ℝ → ℝ := fun t ↦ (c / b) * z ^ (1 / b) * t ^ (1 / b - 1)
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Ioo 0 1) t := by
    intro t ht
    have hzt : 0 < z * t := mul_pos hz_pos ht.1
    have hd := (((hasDerivAt_id t).const_mul z).rpow_const (p := 1 / b)
      (Or.inl hzt.ne')).const_mul c
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp only [id_eq, φ']
    rw [Real.mul_rpow hz_pos.le ht.1.le]
    have hexp : z ^ (1 / b - 1) * z = z ^ (1 / b) := by
      rw [← Real.rpow_add_one hz_pos.ne', sub_add_cancel]
    calc c * (z * 1 * (1 / b) * (z ^ (1 / b - 1) * t ^ (1 / b - 1)))
        = (c / b) * (z ^ (1 / b - 1) * z) * t ^ (1 / b - 1) := by ring
      _ = (c / b) * z ^ (1 / b) * t ^ (1 / b - 1) := by rw [hexp]
  have hφ_inj : Set.InjOn φ (Set.Ioo 0 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : (z * t₁) ^ (1 / b) = (z * t₂) ^ (1 / b) := mul_left_cancel₀ hc.ne' heq
    have h2 : z * t₁ = z * t₂ := by
      have := congrArg (fun u : ℝ ↦ u ^ b) h1
      rwa [← Real.rpow_mul (mul_nonneg hz_pos.le ht₁.1.le),
        ← Real.rpow_mul (mul_nonneg hz_pos.le ht₂.1.le),
        one_div_mul_cancel hb.ne', Real.rpow_one, Real.rpow_one] at this
    exact mul_left_cancel₀ hz_pos.ne' h2
  have hφ_img : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 q := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mul_pos hc (Real.rpow_pos_of_pos (mul_pos hz_pos ht.1) _), ?_⟩
      dsimp only [φ, q]
      gcongr
      · exact mul_nonneg hz_pos.le ht.1.le
      · exact mul_lt_of_lt_one_right hz_pos ht.2
    · intro hx
      have hx_pos : 0 < x := hx.1
      have hxc_pos : 0 < x / c := div_pos hx_pos hc
      have hxc_lt : x / c < z ^ (1 / b) :=
        (div_lt_iff₀ hc).mpr (by simpa [q, mul_comm] using hx.2)
      let t : ℝ := (x / c) ^ b / z
      have ht_pos : 0 < t := div_pos (Real.rpow_pos_of_pos hxc_pos b) hz_pos
      have ht_lt : t < 1 := by
        rw [div_lt_one hz_pos]
        calc (x / c) ^ b < (z ^ (1 / b)) ^ b := Real.rpow_lt_rpow hxc_pos.le hxc_lt hb
          _ = z := by rw [← Real.rpow_mul hz_pos.le, one_div_mul_cancel hb.ne', Real.rpow_one]
      refine ⟨t, ⟨ht_pos, ht_lt⟩, ?_⟩
      dsimp only [φ, t]
      rw [mul_div_cancel₀ _ hz_pos.ne', ← Real.rpow_mul hxc_pos.le,
        mul_one_div_cancel hb.ne', Real.rpow_one, mul_div_cancel₀ _ hc.ne']
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
  have hcongr_rhs : ∫ t in Set.Ioo (0 : ℝ) 1,
      |φ' t| • (1 + (φ t / c) ^ b) ^ (-a) =
      ∫ t in (0 : ℝ)..1,
        ((c / b) * z ^ (1 / b)) * (t ^ (1 / b - 1) * (1 + z * t) ^ (-a)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hφ'_nn : 0 ≤ φ' t := by dsimp [φ']; positivity
    have hzt_nn : 0 ≤ z * t := mul_nonneg hz_pos.le ht0.le
    rw [smul_eq_mul, abs_of_nonneg hφ'_nn]
    dsimp only [φ, φ']
    rw [mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_mul hzt_nn, one_div_mul_cancel hb.ne',
      Real.rpow_one]
    ring
  rw [hcongr_rhs, intervalIntegral.integral_const_mul]

/-- Endpoint mean of `singhMaddalaMeasure a b c` (`T_{SM(a,b,c)}(1)` when `1 < a * b`). -/
theorem tttTransform_singhMaddalaMeasure_one {a b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hab : 1 < a * b) :
    tttTransform (singhMaddalaMeasure a b c) 1 =
      c * Real.Gamma (1 + b⁻¹) * Real.Gamma (a - b⁻¹) / Real.Gamma a := by
  rw [tttTransform_one, integral_id_singhMaddalaMeasure_eq_Gamma hb hc hab]

/-- `singhMaddalaMeasure a b c` is not NBUE whenever `a, b, c > 0` and `1 < a * b`
(Section 6.2, line 400). -/
theorem not_isNBUE_singhMaddalaMeasure {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : 1 < a * b) :
    ¬ IsNBUE (singhMaddalaMeasure a b c) := by
  set μ := singhMaddalaMeasure a b c
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_singhMaddalaMeasure ha hb hc
  have h0 : μ (Set.Iio 0) = 0 := by
    rw [show μ = generalizedBetaPrimeMeasure 1 a b c from singhMaddalaMeasure_def a b c]
    exact generalizedBetaPrimeMeasure_Iio_zero 1 a b c
  have hint : Integrable id μ := (integrable_id_singhMaddalaMeasure_iff ha hb hc).mpr hab
  have hm_eq : ∫ x : ℝ, x ∂μ = c * Real.Gamma (1 + b⁻¹) * Real.Gamma (a - b⁻¹) / Real.Gamma a :=
    integral_id_singhMaddalaMeasure_eq_Gamma hb hc hab
  have hm_pos : 0 < ∫ x : ℝ, x ∂μ := by
    rw [hm_eq]
    have hab' : b⁻¹ < a := (inv_lt_iff_one_lt_mul₀' hb).mpr (mul_comm a b ▸ hab)
    exact div_pos (mul_pos (mul_pos hc (Real.Gamma_pos_of_pos (by positivity)))
      (Real.Gamma_pos_of_pos (sub_pos.mpr hab'))) (Real.Gamma_pos_of_pos ha)
  have hrpow_int : ∫ v in Set.Ioi (1 : ℝ), v ^ (-a * b) = (a * b - 1)⁻¹ := by
    have hderiv : ∀ v ∈ Set.Ici (1 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -(a * b - 1)⁻¹ * s ^ (1 - a * b)) (v ^ (-a * b)) v := by
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
      have hd := (hasDerivAt_id v).rpow_const (p := 1 - a * b) (Or.inl hv_pos.ne')
      refine (hd.const_mul (-(a * b - 1)⁻¹)).congr_deriv ?_
      have hne : a * b - 1 ≠ 0 := (sub_pos.mpr hab).ne'
      dsimp only [id_eq]
      rw [show (1 - a * b - 1 : ℝ) = -a * b by ring]
      field_simp [hne]; ring
    have htend : Tendsto (fun v : ℝ ↦ -(a * b - 1)⁻¹ * v ^ (1 - a * b)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun v : ℝ ↦ v ^ (-(a * b - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (sub_pos.mpr hab)
      simpa [show -(a * b - 1) = 1 - a * b by ring] using hpow.const_mul (-(a * b - 1)⁻¹)
    have hion : IntegrableOn (fun v : ℝ ↦ v ^ (-a * b)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -a * b < -1) zero_lt_one
    have hev := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hion htend
    simpa [Real.one_rpow] using hev
  intro hnbue
  set t : ℝ := max 1 (((∫ x : ℝ, x ∂μ) + 1) * (a * b - 1))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSt_pos : 0 < survivalFun μ t := by
    rw [survivalFun_def, cdf_singhMaddalaMeasure_eq ha hb hc, ite_eq_right ht_pos.not_ge,
      sub_sub_cancel]
    positivity
  have hmrl_le := (isNBUE_iff_meanResidualLife h0 hint hm_pos).mp hnbue t ht_pos.le hSt_pos
  have hint_S : IntegrableOn (survivalFun μ) (Set.Ioi t) := integrableOn_survivalFun_Ioi hint t
  have hscale : ∫ u in Set.Ioi t, survivalFun μ u =
      ∫ v in Set.Ioi (1 : ℝ), t * (1 + (t * v / c) ^ b) ^ (-a) := by
    let φ : ℝ → ℝ := fun v ↦ t * v
    have hφ_deriv : ∀ v ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt φ t (Set.Ioi 1) v := fun v _ ↦
      ((hasDerivAt_id v).const_mul t).hasDerivWithinAt.congr_deriv (by simp)
    have hφ_inj : Set.InjOn φ (Set.Ioi 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ ht_pos.ne' h
    have hφ_img : φ '' Set.Ioi (1 : ℝ) = Set.Ioi t := by
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact lt_mul_of_one_lt_right ht_pos hv
      · intro hu
        refine ⟨u / t, (one_lt_div ht_pos).mpr hu, mul_div_cancel₀ u ht_pos.ne'⟩
    rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have htv : 0 < t * v := mul_pos ht_pos (lt_trans zero_lt_one hv)
    rw [smul_eq_mul, abs_of_pos ht_pos, survivalFun_def, cdf_singhMaddalaMeasure_eq ha hb hc,
      ite_eq_right htv.not_ge]
    ring
  have hint2 : IntegrableOn (fun v : ℝ ↦ t * (1 + (t * v / c) ^ b) ^ (-a)) (Set.Ioi 1) := by
    have hdom_top : IntegrableOn (fun v : ℝ ↦ t * (c / t) ^ (a * b) * v ^ (-a * b))
        (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -a * b < -1) zero_lt_one).const_mul _
    refine hdom_top.mono' ?_ ?_
    · have hm : Measurable fun v : ℝ ↦ t * (1 + (t * v / c) ^ b) ^ (-a) := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := zero_lt_one.trans hv
      have htv : 0 < t * v / c := by positivity
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      have h1 : ((t * v / c) ^ b) ^ (-a) = (c / t) ^ (a * b) * v ^ (-a * b) := by
        rw [← Real.rpow_mul htv.le, show b * (-a) = -(a * b) by ring,
          show t * v / c = (t / c) * v by ring, Real.mul_rpow (div_pos ht_pos hc).le hv_pos.le,
          Real.rpow_neg (div_pos ht_pos hc).le, ← Real.inv_rpow (div_pos ht_pos hc).le, inv_div,
          show -(a * b) = -a * b by ring]
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left zero_le_one)
        (neg_nonpos.mpr ha.le)).trans_eq h1
  have hint1 : IntegrableOn (fun v : ℝ ↦ t * (1 + (t / c) ^ b) ^ (-a) * v ^ (-a * b))
      (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -a * b < -1) zero_lt_one).const_mul _
  have hdom : ∫ v in Set.Ioi (1 : ℝ), t * (1 + (t / c) ^ b) ^ (-a) * v ^ (-a * b) ≤
      ∫ v in Set.Ioi (1 : ℝ), t * (1 + (t * v / c) ^ b) ^ (-a) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun v hv ↦ ?_
    have hv1 : 1 ≤ v := (Set.mem_Ioi.mp hv).le
    have hvb : 1 ≤ v ^ b := Real.one_le_rpow hv1 hb.le
    have hbase : 1 + (t * v / c) ^ b ≤ v ^ b * (1 + (t / c) ^ b) := by
      rw [show t * v / c = v * (t / c) by ring,
        Real.mul_rpow (zero_le_one.trans hv1) (div_pos ht_pos hc).le]
      nlinarith [Real.rpow_nonneg (div_pos ht_pos hc).le b]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr ha.le)
    have hrhs : (v ^ b * (1 + (t / c) ^ b)) ^ (-a) =
        (1 + (t / c) ^ b) ^ (-a) * v ^ (-a * b) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (zero_le_one.trans hv1), show b * (-a) = -a * b by ring, mul_comm]
    rw [hrhs] at hpow
    calc t * (1 + (t / c) ^ b) ^ (-a) * v ^ (-a * b)
        = t * ((1 + (t / c) ^ b) ^ (-a) * v ^ (-a * b)) := by ring
      _ ≤ t * (1 + (t * v / c) ^ b) ^ (-a) := mul_le_mul_of_nonneg_left hpow ht_pos.le
  have hSt_eq : survivalFun μ t = (1 + (t / c) ^ b) ^ (-a) := by
    rw [survivalFun_def, cdf_singhMaddalaMeasure_eq ha hb hc, ite_eq_right ht_pos.not_ge]
    ring
  have hIoi_ge : t * survivalFun μ t * (a * b - 1)⁻¹ ≤ ∫ u in Set.Ioi t, survivalFun μ u := by
    calc t * survivalFun μ t * (a * b - 1)⁻¹
        = (t * (1 + (t / c) ^ b) ^ (-a)) * ∫ v in Set.Ioi (1 : ℝ), v ^ (-a * b) := by
          rw [hSt_eq, hrpow_int]
      _ = ∫ v in Set.Ioi (1 : ℝ), t * (1 + (t / c) ^ b) ^ (-a) * v ^ (-a * b) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ v in Set.Ioi (1 : ℝ), t * (1 + (t * v / c) ^ b) ^ (-a) := hdom
      _ = ∫ u in Set.Ioi t, survivalFun μ u := hscale.symm
  have hmrl_ge : t / (a * b - 1) ≤ meanResidualLife μ t := by
    rw [meanResidualLife_def, le_div_iff₀ hSt_pos]
    calc (t / (a * b - 1)) * survivalFun μ t
        = t * survivalFun μ t * (a * b - 1)⁻¹ := by ring
      _ ≤ ∫ u in Set.Ioi t, survivalFun μ u := hIoi_ge
  have ht_ge : ((∫ x : ℝ, x ∂μ) + 1) * (a * b - 1) ≤ t := le_max_right _ _
  have hlt : (∫ x : ℝ, x ∂μ) + 1 ≤ t / (a * b - 1) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr ht_ge
  linarith

/-- `singhMaddalaMeasure a b c` is not NWUE whenever `a > 0`, `b > 1`, `c > 0`, and
`1 < a * b` (Section 6.2, line 400). -/
theorem not_isNWUE_singhMaddalaMeasure {a b c : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hc : 0 < c) (hab : 1 < a * b) :
    ¬ IsNWUE (singhMaddalaMeasure a b c) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  set μ := singhMaddalaMeasure a b c
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_singhMaddalaMeasure ha hb_pos hc
  have h0 : μ (Set.Iio 0) = 0 := by
    rw [show μ = generalizedBetaPrimeMeasure 1 a b c from singhMaddalaMeasure_def a b c]
    exact generalizedBetaPrimeMeasure_Iio_zero 1 a b c
  have hint : Integrable id μ := (integrable_id_singhMaddalaMeasure_iff ha hb_pos hc).mpr hab
  set m : ℝ := ∫ x : ℝ, x ∂μ
  have hm_eq : m = c * Real.Gamma (1 + b⁻¹) * Real.Gamma (a - b⁻¹) / Real.Gamma a :=
    integral_id_singhMaddalaMeasure_eq_Gamma hb_pos hc hab
  have hm_pos : 0 < m := by
    rw [hm_eq]
    have hab' : b⁻¹ < a := (inv_lt_iff_one_lt_mul₀' hb_pos).mpr (mul_comm a b ▸ hab)
    exact div_pos (mul_pos (mul_pos hc (Real.Gamma_pos_of_pos (by positivity)))
      (Real.Gamma_pos_of_pos (sub_pos.mpr hab'))) (Real.Gamma_pos_of_pos ha)
  have htend : Tendsto (fun δ : ℝ ↦ (1 + δ ^ b) ^ a * (a * δ ^ (b - 1) * m))
      (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun δ : ℝ ↦ δ ^ b) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun δ : ℝ ↦ δ ^ b) 0 :=
        continuousAt_id.rpow continuousAt_const (Or.inr hb_pos)
      simpa [Real.zero_rpow hb_pos.ne'] using hc0.continuousWithinAt.tendsto
    have ht2 : Tendsto (fun δ : ℝ ↦ δ ^ (b - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun δ : ℝ ↦ δ ^ (b - 1)) 0 :=
        continuousAt_id.rpow continuousAt_const (Or.inr (sub_pos.mpr hb))
      simpa [Real.zero_rpow (sub_pos.mpr hb).ne'] using hc0.continuousWithinAt.tendsto
    have ht_all : Tendsto (fun δ : ℝ ↦ (1 + δ ^ b) ^ a * (a * δ ^ (b - 1) * m))
        (𝓝[>] 0) (𝓝 ((1 + 0) ^ a * (a * 0 * m))) := by
      refine Tendsto.mul ?_ ((tendsto_const_nhds.mul ht2).mul tendsto_const_nhds)
      exact (tendsto_const_nhds.add ht1).rpow tendsto_const_nhds (Or.inl (by norm_num))
    simpa using ht_all
  obtain ⟨δ, hδ_lt, hδ_pos⟩ :=
    ((htend.eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin).exists
  have hδ_pos' : 0 < δ := Set.mem_Ioi.mp hδ_pos
  set p : ℝ := cdf μ (c * δ)
  have hcd_pos : 0 < c * δ := mul_pos hc hδ_pos'
  have hp_eq : p = 1 - (1 + δ ^ b) ^ (-a) := by
    dsimp [p]
    rw [cdf_singhMaddalaMeasure_eq ha hb_pos hc, ite_eq_right hcd_pos.not_ge,
      mul_div_cancel_left₀ _ hc.ne']
  have hbase_gt1 : 1 < 1 + δ ^ b := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hδ_pos' b)
  have htail_pos : 0 < (1 + δ ^ b) ^ (-a) := by positivity
  have htail_lt1 : (1 + δ ^ b) ^ (-a) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hbase_gt1 ha)
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hp_le : p ≤ a * δ ^ b := by
    have hmvt : -(1 + δ ^ b) ^ (-a) - -(1 + (0 : ℝ)) ^ (-a) ≤ a * (δ ^ b - 0) :=
      (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le (f := fun u : ℝ ↦ -(1 + u) ^ (-a))
        ?_ ?_ ?_ 0 (Set.mem_Ici.mpr le_rfl) (δ ^ b) (Set.mem_Ici.mpr (by positivity))
        (by positivity)
    · rw [add_zero, Real.one_rpow] at hmvt
      linarith [hp_eq]
    · refine ContinuousOn.neg (ContinuousOn.rpow_const
        (continuous_const.add continuous_id).continuousOn ?_)
      intro u hu; exact Or.inl (by linarith [Set.mem_Ici.mp hu] : 1 + u ≠ 0)
    · intro u hu
      rw [interior_Ici] at hu
      have hd := (((hasDerivAt_id u).const_add 1).rpow_const (p := -a)
        (Or.inl (by linarith [Set.mem_Ioi.mp hu] : 1 + u ≠ 0))).neg
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 < u := hu
      have hder : HasDerivAt (fun x : ℝ ↦ -(1 + x) ^ (-a)) (a * (1 + u) ^ (-a - 1)) u :=
        ((((hasDerivAt_id u).const_add 1).rpow_const (p := -a)
          (Or.inl (by linarith : 1 + u ≠ 0))).neg).congr_deriv (by dsimp only [id_eq]; ring)
      have hle1 : (1 + u) ^ (-a - 1) ≤ (1 : ℝ) :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      calc deriv (fun x : ℝ ↦ -(1 + x) ^ (-a)) u
          = a * (1 + u) ^ (-a - 1) := hder.deriv
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left hle1 ha.le
        _ = a := mul_one a
  have hq_eq : μ.quantile p = c * δ :=
    Measure.quantile_eq_of_cdf_eq μ (strictMonoOn_cdf_singhMaddalaMeasure ha hb_pos hc) rfl
      ⟨hp0, hp1⟩
  have hT_ge : c * δ * (1 + δ ^ b) ^ (-a) ≤ tttTransform μ p := by
    rw [tttTransform_of_mem_Ioo _ hp0 hp1, hq_eq, rmst_def]
    have hconst : c * δ * (1 + δ ^ b) ^ (-a) =
        ∫ _ in Set.Ioc 0 (c * δ), (1 + δ ^ b) ^ (-a) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hcd_pos.le, sub_zero]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_survivalFun_Ioc μ 0 (c * δ)) measurableSet_Ioc fun t ht ↦ ?_
    have hp_cdf : cdf μ (c * δ) = 1 - (1 + δ ^ b) ^ (-a) := hp_eq
    have hScd : survivalFun μ (c * δ) = (1 + δ ^ b) ^ (-a) := by
      rw [survivalFun_def, hp_cdf]; ring
    exact hScd ▸ antitone_survivalFun μ ht.2
  have hpm_lt : p * m < tttTransform μ p := by
    have hmul_b : δ ^ b = δ * δ ^ (b - 1) := by
      have h1 : (1 : ℝ) + (b - 1) = b := by ring
      rw [← Real.rpow_one_add' hδ_pos'.le (by linarith : (1 : ℝ) + (b - 1) ≠ 0), h1]
    have hbound1 : p * m ≤ δ * (a * δ ^ (b - 1) * m) := by
      calc p * m ≤ (a * δ ^ b) * m := mul_le_mul_of_nonneg_right hp_le hm_pos.le
        _ = δ * (a * δ ^ (b - 1) * m) := by rw [hmul_b]; ring
    have hlt_inner : a * δ ^ (b - 1) * m < c * (1 + δ ^ b) ^ (-a) := by
      have hpos_pow : 0 < (1 + δ ^ b) ^ a := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, lt_div_iff₀ hpos_pow, mul_comm]
      exact hδ_lt
    have hbound2 : δ * (a * δ ^ (b - 1) * m) < δ * (c * (1 + δ ^ b) ^ (-a)) :=
      mul_lt_mul_of_pos_left hlt_inner hδ_pos'
    have hbound3 : δ * (c * (1 + δ ^ b) ^ (-a)) = c * δ * (1 + δ ^ b) ^ (-a) := by ring
    linarith
  intro hnwue
  have hle := (isNWUE_iff_scaledTttTransform h0 hint hm_pos).mp hnwue p ⟨hp0.le, hp1.le⟩
  rw [scaledTttTransform_def, div_le_iff₀ hm_pos] at hle
  linarith

/-! ### Section 6.1 Line 383 Weibull Non-Dominance and Erratum Disproof -/

/-- `W(2, 1)` does not TTT-dominate `W(1, 1)` (the `a = 1` boundary case of the
`X ~ W(2, 1), Y ~ W(a, 1)` family in `manuscript-TTT_-_REV_-_bw.tex`, line 383), since
`T_{W(2,1)}(1) = √π / 2 < 1 = T_{W(1,1)}(1)`. -/
theorem not_tttOrderDom_weibull_two_one_one_one :
    ¬ TttOrderDom (weibullMeasure 2 1) (weibullMeasure 1 1) := by
  intro hdom
  have hle := (tttOrderDom_iff _ _).mp hdom 1 ⟨zero_le_one, le_rfl⟩
  rw [tttTransform_weibullMeasure_one (a := 2) (b := 1) (by norm_num) one_pos,
    tttTransform_weibullMeasure_one (a := 1) (b := 1) one_pos one_pos, one_mul, one_mul] at hle
  have h2 : Real.Gamma (1 + 1 / (1 : ℝ)) = 1 := by
    norm_num [Real.Gamma_two]
  have h32 : Real.Gamma (1 + 1 / (2 : ℝ)) = Real.sqrt Real.pi / 2 := by
    rw [show (1 + 1 / (2 : ℝ)) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hsqrt : Real.sqrt Real.pi < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
  rw [h2, h32] at hle
  linarith

private theorem digamma_three_halves_pos : (0.02094 : ℝ) < Real.digamma (3 / 2) := by
  have hdig_half : Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
    apply Complex.ofReal_injective
    rw [← Complex.digamma_ofReal]
    push_cast
    simpa [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] using Complex.digamma_one_half
  have hdig_three_halves :
      Real.digamma (3 / 2) = 2 - 2 * Real.log 2 - Real.eulerMascheroniConstant := by
    have hadd := Real.digamma_apply_add_one (x := (1 / 2 : ℝ)) fun m hm ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, hdig_half] at hadd
    linarith
  have hgamma_lt : Real.eulerMascheroniConstant < 40585 / 10000 - 5 * Real.log 2 := by
    have hseq := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 32
    rw [Real.eulerMascheroniSeq', ite_eq_right_iff.mpr (by norm_num)] at hseq
    have hharm_rat : harmonic 32 < (40585 / 10000 : ℚ) := by
      have h32 : harmonic 32 = 586061125622639 / 144403552893600 := by norm_num
      rw [h32]
      norm_num
    have hharm : (harmonic 32 : ℝ) < 40585 / 10000 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hharm_rat
    have hlog32 : 5 * Real.log 2 = Real.log ((32 : ℕ) : ℝ) := by
      rw [show ((32 : ℕ) : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog2 := Real.log_two_gt_d9
  linarith

private theorem tttTransform_weibull_one_sub_exp_neg_one {c : ℝ} (hc : 0 < c) :
    tttTransform (weibullMeasure c 1) (1 - Real.exp (-1)) =
      ∫ t in (0 : ℝ)..1, Real.exp (-(t ^ c)) := by
  have hp0 : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hp1 : 1 - Real.exp (-1) < 1 := by
    have : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  have hq : (weibullMeasure c 1).quantile (1 - Real.exp (-1)) = 1 := by
    rw [quantile_weibullMeasure hc one_pos hp0 hp1]
    simp
  rw [tttTransform_of_mem_Ioo _ hp0 hp1, hq, rmst_def, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [survivalFun_def, cdf_weibullMeasure_eq hc one_pos t,
    ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.not_ge]
  simp

private theorem tttTransform_weibull_one_sub_exp_neg_one_lt {c d : ℝ}
    (hc : 0 < c) (hcd : c < d) :
    tttTransform (weibullMeasure c 1) (1 - Real.exp (-1)) <
      tttTransform (weibullMeasure d 1) (1 - Real.exp (-1)) := by
  have hd : 0 < d := hc.trans hcd
  rw [tttTransform_weibull_one_sub_exp_neg_one hc, tttTransform_weibull_one_sub_exp_neg_one hd]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    ?_ ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hc.le).neg)
  · exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hd.le).neg)
  · intro t ht
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hcd.le))
  · refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
    exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hcd

/-- At `p = 1 - exp (-1)`, `T_{W(2,1)}(p) < T_{W(a,1)}(p)` for every `a > 2`. -/
theorem tttTransform_weibull_two_one_lt_of_two_lt {a : ℝ} (ha : 2 < a) :
    tttTransform (weibullMeasure 2 1) (1 - Real.exp (-1)) <
      tttTransform (weibullMeasure a 1) (1 - Real.exp (-1)) :=
  tttTransform_weibull_one_sub_exp_neg_one_lt (by norm_num) ha

/-- Verifies the `a > 2` regime (plotted in Figure 1 `power.pdf` for `a ∈ (2.0, 3.5]`) of the
Section 6.1 (`manuscript-TTT_-_REV_-_bw.tex`, line 383) claim `X ~ W(2, 1), Y ~ W(a, 1)` implies
`X ≱_{ttt} Y`. (Note that the paper's literal range `a > 1` fails at `a = 2` by reflexivity
`tttOrderDom_self`.) -/
theorem not_tttOrderDom_weibull_two_one_of_two_lt {a : ℝ} (ha : 2 < a) :
    ¬ TttOrderDom (weibullMeasure 2 1) (weibullMeasure a 1) := by
  intro hdom
  have hp0 : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hp1 : 1 - Real.exp (-1) ≤ 1 := by
    have : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    linarith
  have hle := (tttOrderDom_iff _ _).mp hdom (1 - Real.exp (-1)) ⟨hp0, hp1⟩
  exact (tttTransform_weibull_two_one_lt_of_two_lt ha).not_ge hle

/-- At `p = 1 - exp (-1)`, `T_{W(a,1)}(p) < T_{W(2,1)}(p)` for every `0 < a < 2`, showing that the
auxiliary Section 6.1 (`manuscript-TTT_-_REV_-_bw.tex`, line 383) claim that `T_{W(a,1)}` is
always above `T_{W(2,1)}` fails throughout `1 < a < 2`. -/
theorem tttTransform_weibull_lt_two_one_of_lt_two {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    tttTransform (weibullMeasure a 1) (1 - Real.exp (-1)) <
      tttTransform (weibullMeasure 2 1) (1 - Real.exp (-1)) :=
  tttTransform_weibull_one_sub_exp_neg_one_lt ha0 ha2

/-- For every `0 < a < 2` (in particular `1 < a < 2`), `W(2, 1)` does not TTT-dominate `W(a, 1)`
because `T_{W(2,1)}(1) = Γ(3/2) < Γ(1 + 1/a) = T_{W(a,1)}(1)`. -/
theorem not_tttOrderDom_weibull_two_one_of_lt_two {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    ¬ TttOrderDom (weibullMeasure 2 1) (weibullMeasure a 1) := by
  intro hdom
  have hle := (tttOrderDom_iff _ _).mp hdom 1 ⟨zero_le_one, le_rfl⟩
  rw [tttTransform_weibullMeasure_one (a := 2) (b := 1) (by norm_num) one_pos,
    tttTransform_weibullMeasure_one (a := a) (b := 1) ha0 one_pos, one_mul, one_mul] at hle
  have hlt_arg : (3 / 2 : ℝ) < 1 + 1 / a := by
    have hinv : (1 / 2 : ℝ) < 1 / a := one_div_lt_one_div_of_lt ha0 ha2
    linarith
  have hlog_lt : Real.log (Real.Gamma (3 / 2)) < Real.log (Real.Gamma (1 + 1 / a)) := by
    have hcont_lg : ContinuousOn (Real.log ∘ Real.Gamma) (Set.Icc (3 / 2 : ℝ) (1 + 1 / a)) :=
      fun x hx ↦ (Real.differentiableAt_log_Gamma fun m hm ↦ by
        have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (Real.log ∘ Real.Gamma) (Set.Icc (3 / 2 : ℝ) (1 + 1 / a)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont_lg fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1.le
      have hd := Real.hasDerivAt_log_Gamma (x := x) fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [hd.deriv]
      have hdig_pos : (0 : ℝ) < Real.digamma (3 / 2) := by linarith [digamma_three_halves_pos]
      exact hdig_pos.trans_le
        (Real.strictMonoOn_digamma_Ioi.monotoneOn (by norm_num) hx_pos hx.1.le)
    exact hmono (Set.left_mem_Icc.mpr hlt_arg.le) (Set.right_mem_Icc.mpr hlt_arg.le) hlt_arg
  have hval_lt : Real.Gamma (3 / 2) < Real.Gamma (1 + 1 / a) :=
    (Real.log_lt_log_iff (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by positivity))).mp hlog_lt
  rw [show (1 : ℝ) + 1 / (2 : ℝ) = 3 / 2 by norm_num] at hle
  exact hval_lt.not_ge hle

/-! #### Line 383 `W(a, 1) ≥_{ttt} W(2, 1)` (`a ≥ 2`) Disproof -/

/-- `Real.Gamma (61 / 41) < Real.Gamma (3 / 2)`, refuting monotonicity of the Weibull mean
`a ↦ Γ(1 + 1 / a)` near `a = 2`. -/
theorem gamma_sixty_one_div_forty_one_lt_gamma_three_halves :
    Real.Gamma (1 + 1 / (41 / 20 : ℝ)) < Real.Gamma (1 + 1 / (2 : ℝ)) := by
  have hdig_three_halves_gt : (0.02094 : ℝ) < Real.digamma (3 / 2) := digamma_three_halves_pos
  have htrigamma_le : ∀ t ∈ Set.Icc (61 / 41 : ℝ) (3 / 2),
      Real.polygamma 1 t ≤ Real.polygamma 1 1 := by
    intro t ht
    have ht_ge1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
    have ht_pos : (0 : ℝ) < t := by positivity
    have hs1 := Real.hasSum_polygamma_of_pos le_rfl one_pos
    have hst := Real.hasSum_polygamma_of_pos le_rfl ht_pos
    refine hasSum_le (fun k : ℕ ↦ ?_) hst hs1
    simp only [Nat.factorial_one, Nat.cast_one, mul_one]
    have h1k : (0 : ℝ) < (1 : ℝ) + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have htk : (1 : ℝ) + k ≤ t + k := add_le_add_left ht_ge1 _
    rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, show (1 + 1 : ℕ) = 2 by rfl]
    exact one_div_le_one_div_of_le (pow_pos h1k 2) (pow_le_pow_left₀ h1k.le htk 2)
  have htrigamma_bound : ∀ t ∈ Set.Icc (61 / 41 : ℝ) (3 / 2), Real.polygamma 1 t < 83 / 50 := by
    intro t ht
    have hpi : Real.pi ^ 2 / 6 < 83 / 50 := by
      have h4 : Real.pi < 3.15 := Real.pi_lt_d2
      have h0 : 0 < Real.pi := Real.pi_pos
      nlinarith
    exact (htrigamma_le t ht).trans_lt (by simpa [Real.polygamma_one_one] using hpi)
  have hpoly0 : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
  have hdig_diff_le : Real.digamma (3 / 2) - Real.digamma (61 / 41) ≤
      (83 / 50) * (3 / 2 - 61 / 41) := by
    have hdiff_on : DifferentiableOn ℝ Real.digamma (interior (Set.Icc (61 / 41) (3 / 2))) := by
      intro t ht
      rw [interior_Icc] at ht
      have hdiff : DifferentiableAt ℝ (Real.polygamma 0) t :=
        Real.differentiableAt_polygamma 0 fun k ↦ by
          have : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) ht.1.le
          linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hpoly0] at hdiff
      exact hdiff.differentiableWithinAt
    have hcont : ContinuousOn Real.digamma (Set.Icc (61 / 41) (3 / 2)) := by
      rw [← hpoly0]
      exact (Real.contDiffOn_polygamma_Ioi 0).continuousOn.mono fun t ht ↦
        lt_of_lt_of_le (by norm_num) ht.1
    refine (convex_Icc (61 / 41 : ℝ) (3 / 2)).image_sub_le_mul_sub_of_deriv_le hcont hdiff_on
      (fun t ht ↦ ?_) (61 / 41) (Set.left_mem_Icc.mpr (by norm_num))
      (3 / 2) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
    rw [← Real.polygamma_one]
    exact (htrigamma_bound t (interior_subset ht)).le
  have hdig_pos_left : (0 : ℝ) < Real.digamma (61 / 41) := by
    have hnum : (83 / 50 : ℝ) * (3 / 2 - 61 / 41) = 83 / 4100 := by norm_num
    linarith
  have hlog_lt : Real.log (Real.Gamma (61 / 41)) < Real.log (Real.Gamma (3 / 2)) := by
    have hcont_lg : ContinuousOn (Real.log ∘ Real.Gamma) (Set.Icc (61 / 41) (3 / 2)) :=
      fun x hx ↦ (Real.differentiableAt_log_Gamma fun m hm ↦ by
        have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (Real.log ∘ Real.Gamma) (Set.Icc (61 / 41) (3 / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont_lg fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pos : (0 : ℝ) < x := by linarith [hx.1]
      have hd := Real.hasDerivAt_log_Gamma (x := x) fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [hd.deriv]
      exact hdig_pos_left.trans_le
        (Real.strictMonoOn_digamma_Ioi.monotoneOn (by norm_num) hx_pos hx.1.le)
    exact hmono (by norm_num) (by norm_num) (by norm_num)
  have hval_lt : Real.Gamma (61 / 41) < Real.Gamma (3 / 2) :=
    (Real.log_lt_log_iff (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))).mp hlog_lt
  simpa only [show (1 : ℝ) + 1 / (41 / 20 : ℝ) = 61 / 41 by norm_num,
    show (1 : ℝ) + 1 / (2 : ℝ) = 3 / 2 by norm_num] using hval_lt

/-- **Disproof (`manuscript-TTT_-_REV_-_bw.tex`, Section 6.1, line 383)**: the paper asserts that
`W(a, 1) ≥_{ttt} W(2, 1)` for all `a ≥ 2`, which fails at `a = 41 / 20 ≥ 2` since
`T_{W(41/20, 1)}(1) = Γ(61/41) < Γ(3/2) = T_{W(2, 1)}(1)` (which also refutes the companion claim
at line 383 that `T_{W(a, 1)}` is always above `T_{W(2, 1)}`). -/
theorem erratum_L383_weibull_ttt_false :
    (2 : ℝ) ≤ 41 / 20 ∧ ¬ TttOrderDom (weibullMeasure (41 / 20) 1) (weibullMeasure 2 1) := by
  refine ⟨by norm_num, fun hdom ↦ ?_⟩
  have hle := (tttOrderDom_iff _ _).mp hdom 1 ⟨zero_le_one, le_rfl⟩
  rw [tttTransform_weibullMeasure_one (by norm_num) one_pos,
    tttTransform_weibullMeasure_one (by norm_num) one_pos, one_mul, one_mul] at hle
  exact gamma_sixty_one_div_forty_one_lt_gamma_three_halves.not_ge hle

end Papers.arxiv_2310_13339
