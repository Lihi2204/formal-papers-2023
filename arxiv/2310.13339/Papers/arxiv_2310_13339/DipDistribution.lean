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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Quantile

/-!
# Smooth Oscillating Dip Counterexample Distribution on `[0, ∞)`

Constructs the smooth, strictly positive density `dipDensity` on `[0, ∞)` with exponentially
decaying oscillations (`dipUnnormDensity x = exp (-x) * (sin (π * x)^2 + exp (-10 * x))`) and
associated probability measure `dipMeasure`.

Proves that `dipMeasure` satisfies `SatisfiesAss1HalfLine dipMeasure dipDensity`, has finite
moments of all polynomial orders, strict monotonicity of its CDF on `[0, ∞)`, and sharp bounds at
integer dip points `k : ℕ`:
`dipDensity k = exp (-11 * k) / dipNormConst`, `1 - cdf dipMeasure k ≥ c_tail * exp (-k)`, and
the divergence `(cdf dipMeasure k) * (1 - cdf dipMeasure k)^3 / (dipDensity k)^2 → ∞`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval ENNReal Topology

/-! ### Density, normalization constant, and measure definitions -/

/-- Unnormalized density `x ↦ exp (-x) * (sin (π * x) ^ 2 + exp (-10 * x))` of the smooth
oscillating dip distribution. -/
noncomputable def dipUnnormDensity (x : ℝ) : ℝ :=
  Real.exp (-x) * (Real.sin (Real.pi * x) ^ 2 + Real.exp (-10 * x))

theorem dipUnnormDensity_def (x : ℝ) :
    dipUnnormDensity x =
      Real.exp (-x) * (Real.sin (Real.pi * x) ^ 2 + Real.exp (-10 * x)) := by
  rfl

/-- Normalization constant `∫_{0}^{∞} dipUnnormDensity x dx`. -/
noncomputable def dipNormConst : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), dipUnnormDensity x

theorem dipNormConst_def :
    dipNormConst = ∫ x in Set.Ioi (0 : ℝ), dipUnnormDensity x := by
  rfl

/-- Normalized probability density `dipUnnormDensity x / dipNormConst` on `[0, ∞)`. -/
noncomputable def dipDensity (x : ℝ) : ℝ :=
  dipUnnormDensity x / dipNormConst

theorem dipDensity_def (x : ℝ) :
    dipDensity x = dipUnnormDensity x / dipNormConst := by
  rfl

/-- Probability measure on `[0, ∞)` with density `dipDensity`. -/
noncomputable def dipMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (if 0 ≤ x then dipDensity x else 0)

theorem dipMeasure_def :
    dipMeasure =
      volume.withDensity fun x ↦ ENNReal.ofReal (if 0 ≤ x then dipDensity x else 0) := by
  rfl

/-! ### Basic bounds, continuity, and integrability of `dipUnnormDensity` -/

theorem continuous_dipUnnormDensity : Continuous dipUnnormDensity := by
  rw [show dipUnnormDensity = fun x : ℝ ↦
      Real.exp (-x) * (Real.sin (Real.pi * x) ^ 2 + Real.exp (-10 * x)) from
    funext dipUnnormDensity_def]
  fun_prop

theorem exp_neg_eleven_mul_le_dipUnnormDensity (x : ℝ) :
    Real.exp (-11 * x) ≤ dipUnnormDensity x := by
  rw [dipUnnormDensity_def]
  have h1 : Real.exp (-11 * x) = Real.exp (-x) * Real.exp (-10 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith [sq_nonneg (Real.sin (Real.pi * x))]

theorem dipUnnormDensity_pos (x : ℝ) : 0 < dipUnnormDensity x :=
  (Real.exp_pos (-11 * x)).trans_le (exp_neg_eleven_mul_le_dipUnnormDensity x)

theorem dipUnnormDensity_nonneg (x : ℝ) : 0 ≤ dipUnnormDensity x :=
  (dipUnnormDensity_pos x).le

theorem dipUnnormDensity_le_two_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    dipUnnormDensity x ≤ 2 * Real.exp (-x) := by
  rw [dipUnnormDensity_def]
  have hsin : Real.sin (Real.pi * x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hexp : Real.exp (-10 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsum : Real.sin (Real.pi * x) ^ 2 + Real.exp (-10 * x) ≤ 2 := by linarith
  calc Real.exp (-x) * (Real.sin (Real.pi * x) ^ 2 + Real.exp (-10 * x))
      ≤ Real.exp (-x) * 2 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = 2 * Real.exp (-x) := by ring

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Set.Ioi (0 : ℝ)) := by
  let _ : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hint := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hc
    (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  have hint_div : IntegrableOn (fun x : ℝ ↦ (c * Real.exp (-(c * x))) / c)
      (Set.Ioi (0 : ℝ)) := by
    simpa only [IntegrableOn, smul_eq_mul, mul_one] using hint.div_const c
  refine hint_div.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  rw [neg_mul]
  dsimp only
  rw [mul_div_cancel_left₀ _ hc.ne']

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) = c⁻¹ := by
  let _ : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hc (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one] at h
  have hdiv : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) =
      (∫ x in Set.Ioi (0 : ℝ), c * Real.exp (-(c * x))) / c := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [neg_mul, mul_div_cancel_left₀ _ hc.ne']
  rw [hdiv, ← h, one_div]

theorem integrableOn_dipUnnormDensity_Ioi :
    IntegrableOn dipUnnormDensity (Set.Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
    simpa only [IntegrableOn, neg_one_mul] using (integrableOn_exp_neg_mul_Ioi one_pos).const_mul 2
  refine hdom.mono' continuous_dipUnnormDensity.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (dipUnnormDensity_nonneg x)]
  exact dipUnnormDensity_le_two_mul_exp (Set.mem_Ioi.mp hx).le

theorem dipNormConst_pos : 0 < dipNormConst := by
  rw [dipNormConst_def]
  have hint11 : IntegrableOn (fun x : ℝ ↦ Real.exp (-11 * x)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_mul_Ioi (by norm_num)
  have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-11 * x) = (11 : ℝ)⁻¹ :=
    integral_exp_neg_mul_Ioi (by norm_num)
  have hle : (11 : ℝ)⁻¹ ≤ ∫ x in Set.Ioi (0 : ℝ), dipUnnormDensity x := by
    rw [← hval]
    exact setIntegral_mono_on hint11 integrableOn_dipUnnormDensity_Ioi measurableSet_Ioi
      fun x _ ↦ exp_neg_eleven_mul_le_dipUnnormDensity x
  exact lt_of_lt_of_le (by norm_num) hle

theorem dipNormConst_le_two : dipNormConst ≤ 2 := by
  rw [dipNormConst_def]
  have hdom : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
    simpa only [IntegrableOn, neg_one_mul] using (integrableOn_exp_neg_mul_Ioi one_pos).const_mul 2
  have hval : ∫ x in Set.Ioi (0 : ℝ), 2 * Real.exp (-x) = 2 := by
    rw [integral_const_mul]
    have h1 := integral_exp_neg_mul_Ioi one_pos
    simp only [neg_one_mul, inv_one] at h1
    rw [h1, mul_one]
  rw [← hval]
  exact setIntegral_mono_on integrableOn_dipUnnormDensity_Ioi hdom measurableSet_Ioi
    fun x hx ↦ dipUnnormDensity_le_two_mul_exp (Set.mem_Ioi.mp hx).le

/-! ### Normalized density `dipDensity` and probability measure `dipMeasure` -/

theorem continuous_dipDensity : Continuous dipDensity := by
  rw [show dipDensity = fun x ↦ dipUnnormDensity x / dipNormConst from funext dipDensity_def]
  exact continuous_dipUnnormDensity.div_const _

theorem dipDensity_pos (x : ℝ) : 0 < dipDensity x := by
  rw [dipDensity_def]
  exact div_pos (dipUnnormDensity_pos x) dipNormConst_pos

theorem dipDensity_nonneg (x : ℝ) : 0 ≤ dipDensity x :=
  (dipDensity_pos x).le

theorem exp_neg_eleven_mul_div_le_dipDensity (x : ℝ) :
    Real.exp (-11 * x) / dipNormConst ≤ dipDensity x := by
  rw [dipDensity_def]
  exact div_le_div_of_nonneg_right (exp_neg_eleven_mul_le_dipUnnormDensity x) dipNormConst_pos.le

theorem dipDensity_le_two_div_dipNormConst_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    dipDensity x ≤ (2 / dipNormConst) * Real.exp (-x) := by
  rw [dipDensity_def, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (dipUnnormDensity_le_two_mul_exp hx) dipNormConst_pos.le

private noncomputable def dipPdfReal (x : ℝ) : ℝ :=
  if 0 ≤ x then dipDensity x else 0

private lemma measurable_dipPdfReal : Measurable dipPdfReal :=
  Measurable.ite measurableSet_Ici continuous_dipDensity.measurable measurable_const

private lemma dipPdfReal_nonneg (x : ℝ) : 0 ≤ dipPdfReal x := by
  by_cases hx : 0 ≤ x
  · simp [dipPdfReal, hx, dipDensity_nonneg]
  · simp [dipPdfReal, hx]

private lemma integrable_dipPdfReal : Integrable dipPdfReal := by
  have hint_Ioi : IntegrableOn dipDensity (Set.Ioi (0 : ℝ)) := by
    rw [show dipDensity = fun x ↦ dipUnnormDensity x / dipNormConst from funext dipDensity_def]
    exact integrableOn_dipUnnormDensity_Ioi.div_const dipNormConst
  have hint_Ici : IntegrableOn dipDensity (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
  have hind : dipPdfReal = (Set.Ici (0 : ℝ)).indicator dipDensity := by
    ext x
    by_cases hx : 0 ≤ x <;> simp [dipPdfReal, Set.indicator, hx]
  rw [hind]
  exact (integrable_indicator_iff measurableSet_Ici).mpr hint_Ici

private lemma integral_dipPdfReal : ∫ x : ℝ, dipPdfReal x = 1 := by
  have hind : dipPdfReal = (Set.Ici (0 : ℝ)).indicator dipDensity := by
    ext x
    by_cases hx : 0 ≤ x <;> simp [dipPdfReal, Set.indicator, hx]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), dipDensity x =
      (∫ x in Set.Ioi (0 : ℝ), dipUnnormDensity x) / dipNormConst := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ dipDensity_def x
  rw [hcongr, ← dipNormConst_def, div_self dipNormConst_pos.ne']

scoped instance instIsProbabilityMeasureDipMeasure : IsProbabilityMeasure dipMeasure where
  measure_univ := by
    rw [dipMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hl : ∫⁻ x : ℝ, ENNReal.ofReal (dipPdfReal x) =
        ENNReal.ofReal (∫ x : ℝ, dipPdfReal x) :=
      (ofReal_integral_eq_lintegral_ofReal integrable_dipPdfReal
        (ae_of_all _ dipPdfReal_nonneg)).symm
    change ∫⁻ x : ℝ, ENNReal.ofReal (dipPdfReal x) = 1
    rw [hl, integral_dipPdfReal, ENNReal.ofReal_one]

scoped instance instNullSingletonClassDipMeasure : NullSingletonClass dipMeasure where
  measure_singleton x := by
    rw [dipMeasure_def]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

theorem dipMeasure_Iio_zero : dipMeasure (Set.Iio 0) = 0 := by
  rw [dipMeasure_def, withDensity_apply _ measurableSet_Iio]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  simp [not_le.mpr (Set.mem_Iio.mp hx)]

theorem ae_nonneg_dipMeasure : ∀ᵐ x ∂dipMeasure, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  convert dipMeasure_Iio_zero using 2
  ext x
  simp

/-! ### CDF formulas, strict monotonicity, quantiles, and `SatisfiesAss1HalfLine` -/

theorem cdf_dipMeasure_of_nonpos {x : ℝ} (hx : x ≤ 0) : cdf dipMeasure x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact Measure.cdf_eq_zero_of_measure_Iio_eq_zero dipMeasure dipMeasure_Iio_zero
  · exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero dipMeasure dipMeasure_Iio_zero hlt

theorem cdf_dipMeasure_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    cdf dipMeasure x = ∫ t in (0 : ℝ)..x, dipDensity t := by
  rw [cdf_eq_real, dipMeasure_def]
  change (volume.withDensity fun t ↦ ENNReal.ofReal (dipPdfReal t)).real (Set.Iic x) =
    ∫ t in (0 : ℝ)..x, dipDensity t
  rw [TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ fun t ↦ dipPdfReal_nonneg t) measurableSet_Iic
    measurable_dipPdfReal.aemeasurable]
  have hset : ∫ t in Set.Iic x, dipPdfReal t = ∫ t in Set.Ioc 0 x, dipDensity t := by
    have hcongr_ae : Set.Iic x =ᵐ[volume] Set.Iio (0 : ℝ) ∪ Set.Ioc 0 x := by
      have hsub : Set.Iic x = {0} ∪ (Set.Iio (0 : ℝ) ∪ Set.Ioc 0 x) := by
        ext t
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ioc]
        constructor
        · intro ht
          rcases lt_trichotomy t 0 with h | rfl | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨h, ht⟩)
        · rintro (rfl | h | h)
          · exact hx
          · exact h.le.trans hx
          · exact h.2
      rw [hsub]
      exact union_ae_eq_right.mpr (measure_mono_null Set.sdiff_subset (measure_singleton 0))
    rw [setIntegral_congr_set hcongr_ae,
      setIntegral_union
        (Set.disjoint_left.mpr fun t ht1 ht2 ↦
          not_lt_of_ge (Set.mem_Ioc.mp ht2).1.le (Set.mem_Iio.mp ht1))
        measurableSet_Ioc integrable_dipPdfReal.integrableOn integrable_dipPdfReal.integrableOn]
    have hleft : ∫ t in Set.Iio (0 : ℝ), dipPdfReal t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [dipPdfReal, not_le.mpr ht]
    have hright : ∫ t in Set.Ioc 0 x, dipPdfReal t = ∫ t in Set.Ioc 0 x, dipDensity t :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [dipPdfReal, ht.1.le]
    rw [hleft, zero_add, hright]
  rw [hset, intervalIntegral.integral_of_le hx]

private lemma hasDerivAt_dipAntideriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, dipDensity u) (dipDensity x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_dipDensity.intervalIntegrable _ _)
    (continuous_dipDensity.stronglyMeasurableAtFilter _ _)
    continuous_dipDensity.continuousAt

theorem continuous_cdf_dipMeasure : Continuous (cdf dipMeasure) :=
  Measure.continuous_cdf_of_noAtoms dipMeasure

theorem strictMonoOn_cdf_dipMeasure : StrictMonoOn (cdf dipMeasure) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [cdf_dipMeasure_eq_integral ha, cdf_dipMeasure_eq_integral hb]
  have hint_ab : IntervalIntegrable dipDensity volume a b :=
    continuous_dipDensity.intervalIntegrable a b
  have hsplit : (∫ t in (0 : ℝ)..b, dipDensity t) =
      (∫ t in (0 : ℝ)..a, dipDensity t) + ∫ t in a..b, dipDensity t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_dipDensity.intervalIntegrable 0 a) hint_ab).symm
  rw [hsplit]
  have hpos : 0 < ∫ t in a..b, dipDensity t :=
    intervalIntegral.integral_pos hab continuous_dipDensity.continuousOn
      (fun t _ ↦ dipDensity_nonneg t) ⟨a, Set.left_mem_Icc.mpr hab.le, dipDensity_pos a⟩
  linarith

theorem strictMonoOn_cdf_dipMeasure_preimage :
    StrictMonoOn (cdf dipMeasure) (cdf dipMeasure ⁻¹' Set.Ioo 0 1) := by
  refine strictMonoOn_cdf_dipMeasure.mono fun x hx ↦ ?_
  by_contra hnot
  have hle : x ≤ 0 := le_of_not_ge hnot
  have h0 : cdf dipMeasure x = 0 := cdf_dipMeasure_of_nonpos hle
  exact hx.1.ne' h0

theorem cdf_dipMeasure_pos {x : ℝ} (hx : 0 < x) : 0 < cdf dipMeasure x := by
  rw [← cdf_dipMeasure_of_nonpos le_rfl]
  exact strictMonoOn_cdf_dipMeasure le_rfl hx.le hx

theorem cdf_dipMeasure_lt_one (x : ℝ) : cdf dipMeasure x < 1 :=
  Measure.cdf_lt_one_of_strictMonoOn_Ici dipMeasure strictMonoOn_cdf_dipMeasure x

theorem quantile_cdf_dipMeasure {x : ℝ} (hx : 0 < x) :
    dipMeasure.quantile (cdf dipMeasure x) = x :=
  Measure.quantile_cdf dipMeasure strictMonoOn_cdf_dipMeasure_preimage
    ⟨cdf_dipMeasure_pos hx, cdf_dipMeasure_lt_one x⟩

theorem integrable_dipMeasure_iff {g : ℝ → ℝ} :
    Integrable g dipMeasure ↔ IntegrableOn (fun x ↦ dipDensity x * g x) (Set.Ioi 0) := by
  rw [dipMeasure_def]
  change Integrable g (volume.withDensity fun x ↦ ENNReal.ofReal (dipPdfReal x)) ↔ _
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    measurable_dipPdfReal.aemeasurable (ae_of_all _ dipPdfReal_nonneg),
    ← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  have hIio : IntegrableOn (fun x ↦ dipPdfReal x • g x) (Set.Iio 0) := by
    have hzero : Set.EqOn (fun x ↦ dipPdfReal x • g x) 0 (Set.Iio 0) := fun x hx ↦ by
      simp [dipPdfReal, not_le.mpr (Set.mem_Iio.mp hx)]
    exact (integrableOn_zero.congr_fun hzero.symm measurableSet_Iio)
  simp only [hIio, true_and]
  refine ⟨fun h ↦ h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi,
    fun h ↦ h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi⟩
  · simp [dipPdfReal, (Set.mem_Ioi.mp hx).le, smul_eq_mul]
  · simp [dipPdfReal, (Set.mem_Ioi.mp hx).le, smul_eq_mul]

theorem integral_dipMeasure_eq {g : ℝ → ℝ} :
    ∫ x : ℝ, g x ∂dipMeasure = ∫ x in Set.Ioi (0 : ℝ), dipDensity x * g x := by
  rw [dipMeasure_def]
  change ∫ x : ℝ, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (dipPdfReal x)) = _
  rw [TauCeti.Probability.integral_withDensity_ofReal
    measurable_dipPdfReal.aemeasurable (ae_of_all _ dipPdfReal_nonneg)]
  by_cases hg : Integrable (fun x ↦ dipPdfReal x • g x)
  · rw [← setIntegral_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)),
      setIntegral_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx2 hx1)
        measurableSet_Ici hg.integrableOn hg.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [dipPdfReal, not_le.mpr (Set.mem_Iio.mp hx)],
      zero_add, integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simp [dipPdfReal, (Set.mem_Ioi.mp hx).le, smul_eq_mul]
  · have hg' : ¬ IntegrableOn (fun x ↦ dipDensity x * g x) (Set.Ioi 0) := by
      intro hIoi
      apply hg
      rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
      refine ⟨(integrableOn_zero.congr_fun (fun x hx ↦ by
          simp [dipPdfReal, not_le.mpr (Set.mem_Iio.mp hx)]) measurableSet_Iio), ?_⟩
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact hIoi.congr_fun (fun x hx ↦ by
        simp [dipPdfReal, (Set.mem_Ioi.mp hx).le, smul_eq_mul]) measurableSet_Ioi
    rw [integral_undef hg, integral_undef hg']

theorem integrable_pow_dipMeasure (m : ℕ) : Integrable (fun x : ℝ ↦ x ^ m) dipMeasure := by
  rw [integrable_dipMeasure_iff]
  have hexp : IntegrableOn (fun x : ℝ ↦ (2 / dipNormConst) * (Real.exp (-x) * x ^ m))
      (Set.Ioi 0) := by
    have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos
      (fun x : ℝ ↦ x ^ m)).mp (TauCeti.Probability.integrable_pow_expMeasure one_pos m)
    simpa only [IntegrableOn, one_mul, neg_one_mul, smul_eq_mul] using
      h1.const_mul (2 / dipNormConst)
  refine hexp.mono' (continuous_dipDensity.mul (continuous_pow m)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
  rw [Real.norm_of_nonneg (mul_nonneg (dipDensity_nonneg x) (pow_nonneg hx0 m))]
  calc dipDensity x * x ^ m
      ≤ ((2 / dipNormConst) * Real.exp (-x)) * x ^ m :=
        mul_le_mul_of_nonneg_right (dipDensity_le_two_div_dipNormConst_mul_exp hx0)
          (pow_nonneg hx0 m)
    _ = (2 / dipNormConst) * (Real.exp (-x) * x ^ m) := by ring

theorem integrable_id_dipMeasure : Integrable id dipMeasure :=
  (integrable_pow_dipMeasure 1).congr (ae_of_all _ fun _ ↦ pow_one _)

theorem memLp_id_two_dipMeasure : MemLp id 2 dipMeasure := by
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_
  simpa only [Pi.pow_apply, id_eq] using integrable_pow_dipMeasure 2

theorem integral_id_dipMeasure_pos : 0 < ∫ x : ℝ, x ∂dipMeasure := by
  rw [show (∫ x : ℝ, x ∂dipMeasure) = ∫ x in Set.Ioi (0 : ℝ), dipDensity x * x from
    integral_dipMeasure_eq]
  have hint : IntegrableOn (fun x : ℝ ↦ dipDensity x * x) (Set.Ioi (0 : ℝ)) :=
    integrable_dipMeasure_iff.mp integrable_id_dipMeasure
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
  have hpos_Ioc : 0 < ∫ x in Set.Ioc (0 : ℝ) 1, dipDensity x * x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_pos zero_lt_one
      (continuous_dipDensity.mul continuous_id).continuousOn
      (fun x hx ↦ mul_nonneg (dipDensity_nonneg x) hx.1.le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        mul_pos (dipDensity_pos (1 / 2)) (by norm_num)⟩
  have hmono : ∫ x in Set.Ioc (0 : ℝ) 1, dipDensity x * x ≤
      ∫ x in Set.Ioi (0 : ℝ), dipDensity x * x :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (dipDensity_nonneg x) (Set.mem_Ioi.mp hx).le)
      (Eventually.of_forall hsub)
  exact lt_of_lt_of_le hpos_Ioc hmono

/-- `dipMeasure` with density `dipDensity` satisfies Assumption 1 on `[0, ∞)`. -/
theorem satisfiesAss1HalfLine_dipMeasure : SatisfiesAss1HalfLine dipMeasure dipDensity where
  isProb := instIsProbabilityMeasureDipMeasure
  support_nonneg := dipMeasure_Iio_zero
  cdf_zero := cdf_dipMeasure_of_nonpos le_rfl
  eq_withDensity := dipMeasure_def
  contDiffOn_cdf := by
    let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, dipDensity u
    have hG_smooth : ContDiff ℝ 1 G := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_dipAntideriv x).differentiableAt, ?_⟩
      have hderiv : deriv G = dipDensity := funext fun x ↦ (hasDerivAt_dipAntideriv x).deriv
      rw [hderiv]
      exact continuous_dipDensity
    exact hG_smooth.contDiffOn.congr fun x hx ↦ cdf_dipMeasure_eq_integral (Set.mem_Ici.mp hx)
  hasDerivWithinAt_cdf := fun x hx ↦
    (hasDerivAt_dipAntideriv x).hasDerivWithinAt.congr
      (fun y hy ↦ cdf_dipMeasure_eq_integral (Set.mem_Ici.mp hy))
      (cdf_dipMeasure_eq_integral hx)
  continuousOn_density := continuous_dipDensity.continuousOn
  pos_density := fun x _ ↦ dipDensity_pos x
  finite_moment_two_add := by
    refine ⟨1, one_pos, (integrable_pow_dipMeasure 3).congr ?_⟩
    filter_upwards [ae_nonneg_dipMeasure] with x hx
    norm_num [abs_of_nonneg hx, Real.rpow_natCast]

/-! ### Tail bounds and sharp estimates at integer dips `k : ℕ` -/

theorem one_sub_cdf_dipMeasure_le {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf dipMeasure x ≤ (2 / dipNormConst) * Real.exp (-x) := by
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, dipMeasure_def]
  change (volume.withDensity fun t ↦ ENNReal.ofReal (dipPdfReal t)).real (Set.Ioi x) ≤ _
  rw [TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ fun t ↦ dipPdfReal_nonneg t) measurableSet_Ioi
    measurable_dipPdfReal.aemeasurable]
  have h1 : ∫ t in Set.Ioi x, dipPdfReal t = ∫ t in Set.Ioi x, dipDensity t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp [dipPdfReal, (hx.trans (Set.mem_Ioi.mp ht).le)]
  have hdom : IntegrableOn (fun t : ℝ ↦ (2 / dipNormConst) * Real.exp (-t)) (Set.Ioi x) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ (2 / dipNormConst) * Real.exp (-1 * t)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi one_pos).const_mul (2 / dipNormConst)
    simpa only [neg_one_mul] using h0.mono_set (Set.Ioi_subset_Ioi hx)
  have hint_dens : IntegrableOn dipDensity (Set.Ioi x) :=
    (integrable_dipMeasure_iff.mp (integrable_pow_dipMeasure 0)).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi |>.mono_set (Set.Ioi_subset_Ioi hx)
  have hmono : ∫ t in Set.Ioi x, dipDensity t ≤
      ∫ t in Set.Ioi x, (2 / dipNormConst) * Real.exp (-t) :=
    setIntegral_mono_on hint_dens hdom measurableSet_Ioi fun t ht ↦
      dipDensity_le_two_div_dipNormConst_mul_exp (hx.trans (Set.mem_Ioi.mp ht).le)
  have heval : ∫ t in Set.Ioi x, (2 / dipNormConst) * Real.exp (-t) =
      (2 / dipNormConst) * Real.exp (-x) := by
    rw [integral_const_mul]
    have hshift : ∫ t in Set.Ioi x, Real.exp (-t) = Real.exp (-x) := by
      have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t :=
        fun t _ ↦ ((hasDerivAt_neg t).exp.neg).congr_deriv (by ring)
      have hlim : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
        simpa only [neg_zero, Function.comp_def] using
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
      have hint_e : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi x) := by
        have hint_e0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t)) (Set.Ioi 0) :=
          integrableOn_exp_neg_mul_Ioi one_pos
        simpa only [neg_one_mul] using hint_e0.mono_set (Set.Ioi_subset_Ioi hx)
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_e hlim
    rw [hshift]
  rw [h1]
  exact hmono.trans_eq heval

theorem dipDensity_natCast (k : ℕ) :
    dipDensity (k : ℝ) = Real.exp (-11 * (k : ℝ)) / dipNormConst := by
  rw [dipDensity_def, dipUnnormDensity_def, mul_comm Real.pi (k : ℝ), Real.sin_nat_mul_pi]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

theorem cdf_dipMeasure_one_pos : 0 < cdf dipMeasure 1 :=
  cdf_dipMeasure_pos one_pos

theorem cdf_dipMeasure_one_le_natCast {k : ℕ} (hk : 1 ≤ k) :
    cdf dipMeasure 1 ≤ cdf dipMeasure (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact strictMonoOn_cdf_dipMeasure.monotoneOn
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) hk1

private lemma sin_sq_ge_half_of_Icc {s : ℝ} (hs1 : 1 / 4 ≤ s) (hs2 : s ≤ 3 / 4) :
    1 / 2 ≤ Real.sin (Real.pi * s) ^ 2 := by
  have hsq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_le : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * s) := by
    rcases le_or_gt s (1 / 2) with hhalf | hhalf
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    · rw [show Real.pi * s = Real.pi - Real.pi * (1 - s) by ring, Real.sin_pi_sub]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  rw [← hsq]
  have h0 : 0 ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  nlinarith

private lemma sin_add_nat_mul_pi_sq (k : ℕ) (s : ℝ) :
    Real.sin (Real.pi * ((k : ℝ) + s)) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
  have harg : Real.pi * ((k : ℝ) + s) = Real.pi * s + (k : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
    neg_one_sq, one_pow, one_mul]

theorem one_sub_cdf_dipMeasure_natCast_ge (k : ℕ) :
    Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ)) ≤ 1 - cdf dipMeasure (k : ℝ) := by
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, dipMeasure_def]
  change _ ≤ (volume.withDensity fun t ↦ ENNReal.ofReal (dipPdfReal t)).real (Set.Ioi (k : ℝ))
  rw [TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ fun t ↦ dipPdfReal_nonneg t) measurableSet_Ioi
    measurable_dipPdfReal.aemeasurable]
  let a : ℝ := (k : ℝ) + 1 / 4
  let b : ℝ := (k : ℝ) + 3 / 4
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : Set.Ioc a b ⊆ Set.Ioi (k : ℝ) := fun t ht ↦ by
    dsimp [a] at ht
    exact Set.mem_Ioi.mpr (by linarith [(Set.mem_Ioc.mp ht).1])
  have hint_Ioi : IntegrableOn dipPdfReal (Set.Ioi (k : ℝ)) :=
    integrable_dipPdfReal.integrableOn
  have hlb_on : ∀ t ∈ Set.Ioc a b,
      Real.exp (-3 / 4) / (2 * dipNormConst) * Real.exp (-(k : ℝ)) ≤ dipPdfReal t := by
    intro t ht
    have ht0 : 0 ≤ t := by
      dsimp [a] at ht
      linarith [Nat.cast_nonneg (α := ℝ) k, (Set.mem_Ioc.mp ht).1]
    simp only [dipPdfReal, ht0, ↓reduceIte, dipDensity_def, dipUnnormDensity_def]
    let s : ℝ := t - (k : ℝ)
    have hs1 : 1 / 4 ≤ s := by dsimp [s, a] at *; linarith [(Set.mem_Ioc.mp ht).1]
    have hs2 : s ≤ 3 / 4 := by dsimp [s, b] at *; linarith [(Set.mem_Ioc.mp ht).2]
    have hts : t = (k : ℝ) + s := by dsimp [s]; ring
    have hsin : 1 / 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
      rw [hts, sin_add_nat_mul_pi_sq]
      exact sin_sq_ge_half_of_Icc hs1 hs2
    have hexp_t : Real.exp (-3 / 4) * Real.exp (-(k : ℝ)) ≤ Real.exp (-t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp [b] at ht
      linarith [(Set.mem_Ioc.mp ht).2]
    have hdens_lb : Real.exp (-3 / 4) * Real.exp (-(k : ℝ)) * (1 / 2) ≤
        Real.exp (-t) * (Real.sin (Real.pi * t) ^ 2 + Real.exp (-10 * t)) := by
      have hsum : 1 / 2 ≤ Real.sin (Real.pi * t) ^ 2 + Real.exp (-10 * t) := by
        linarith [Real.exp_pos (-10 * t)]
      calc Real.exp (-3 / 4) * Real.exp (-(k : ℝ)) * (1 / 2)
          ≤ Real.exp (-t) * (1 / 2) := mul_le_mul_of_nonneg_right hexp_t (by norm_num)
        _ ≤ Real.exp (-t) * (Real.sin (Real.pi * t) ^ 2 + Real.exp (-10 * t)) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    calc Real.exp (-3 / 4) / (2 * dipNormConst) * Real.exp (-(k : ℝ))
        = (Real.exp (-3 / 4) * Real.exp (-(k : ℝ)) * (1 / 2)) / dipNormConst := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hdens_lb dipNormConst_pos.le
  calc Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ))
      = (b - a) * (Real.exp (-3 / 4) / (2 * dipNormConst) * Real.exp (-(k : ℝ))) := by
        dsimp [a, b]; ring
    _ = ∫ _ in Set.Ioc a b, Real.exp (-3 / 4) / (2 * dipNormConst) * Real.exp (-(k : ℝ)) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
    _ ≤ ∫ t in Set.Ioc a b, dipPdfReal t :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hint_Ioi.mono_set hsub) measurableSet_Ioc hlb_on
    _ ≤ ∫ t in Set.Ioi (k : ℝ), dipPdfReal t :=
        setIntegral_mono_set hint_Ioi (Eventually.of_forall dipPdfReal_nonneg)
          (Eventually.of_forall hsub)

theorem dipRatio_natCast_ge {k : ℕ} (hk : 1 ≤ k) :
    (cdf dipMeasure 1 * (Real.exp (-3 / 4) / 4) ^ 3 / dipNormConst) * Real.exp (19 * (k : ℝ)) ≤
      cdf dipMeasure (k : ℝ) * (1 - cdf dipMeasure (k : ℝ)) ^ 3 / dipDensity (k : ℝ) ^ 2 := by
  have hp1 : cdf dipMeasure 1 ≤ cdf dipMeasure (k : ℝ) := cdf_dipMeasure_one_le_natCast hk
  have htail : Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ)) ≤
      1 - cdf dipMeasure (k : ℝ) := one_sub_cdf_dipMeasure_natCast_ge k
  have htail_nn : 0 ≤ Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ)) := by
    have := dipNormConst_pos
    positivity
  have htail3 : (Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ))) ^ 3 ≤
      (1 - cdf dipMeasure (k : ℝ)) ^ 3 := pow_le_pow_left₀ htail_nn htail 3
  have hnum : cdf dipMeasure 1 *
      (Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ))) ^ 3 ≤
      cdf dipMeasure (k : ℝ) * (1 - cdf dipMeasure (k : ℝ)) ^ 3 :=
    mul_le_mul hp1 htail3 (pow_nonneg htail_nn 3) (cdf_nonneg dipMeasure (k : ℝ))
  have hdens : dipDensity (k : ℝ) = Real.exp (-11 * (k : ℝ)) / dipNormConst := dipDensity_natCast k
  have hdens_pos : 0 < dipDensity (k : ℝ) ^ 2 := sq_pos_of_pos (dipDensity_pos (k : ℝ))
  have hid : (cdf dipMeasure 1 *
        (Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ))) ^ 3) /
      (Real.exp (-11 * (k : ℝ)) / dipNormConst) ^ 2 =
      (cdf dipMeasure 1 * (Real.exp (-3 / 4) / 4) ^ 3 / dipNormConst) *
        Real.exp (19 * (k : ℝ)) := by
    have hZ : dipNormConst ≠ 0 := dipNormConst_pos.ne'
    have hexp_eq : Real.exp (-(k : ℝ)) ^ 3 / Real.exp (-11 * (k : ℝ)) ^ 2 =
        Real.exp (19 * (k : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    calc (cdf dipMeasure 1 *
          (Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ))) ^ 3) /
          (Real.exp (-11 * (k : ℝ)) / dipNormConst) ^ 2
        = (cdf dipMeasure 1 * (Real.exp (-3 / 4) / 4) ^ 3 / dipNormConst) *
            (Real.exp (-(k : ℝ)) ^ 3 / Real.exp (-11 * (k : ℝ)) ^ 2) := by
          field_simp [hZ]
      _ = _ := by rw [hexp_eq]
  calc (cdf dipMeasure 1 * (Real.exp (-3 / 4) / 4) ^ 3 / dipNormConst) * Real.exp (19 * (k : ℝ))
      = (cdf dipMeasure 1 *
          (Real.exp (-3 / 4) / (4 * dipNormConst) * Real.exp (-(k : ℝ))) ^ 3) /
          dipDensity (k : ℝ) ^ 2 := by rw [← hid, hdens]
    _ ≤ cdf dipMeasure (k : ℝ) * (1 - cdf dipMeasure (k : ℝ)) ^ 3 / dipDensity (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum hdens_pos.le

theorem tendsto_dipRatio_atTop :
    Tendsto
      (fun k : ℕ ↦
        cdf dipMeasure (k : ℝ) * (1 - cdf dipMeasure (k : ℝ)) ^ 3 / dipDensity (k : ℝ) ^ 2)
      atTop atTop := by
  let c : ℝ := cdf dipMeasure 1 * (Real.exp (-3 / 4) / 4) ^ 3 / dipNormConst
  have hc : 0 < c := by
    have h1 := cdf_dipMeasure_one_pos
    have h2 := dipNormConst_pos
    positivity
  have hexp_top : Tendsto (fun k : ℕ ↦ c * Real.exp (19 * (k : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop hc
      (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun k hk ↦ dipRatio_natCast_ge hk⟩)
    hexp_top

/-! ### Quantile density integrability and local CDF increment bound -/

/-- Composition of `dipDensity` with `dipMeasure.quantile`, i.e., `f (F⁻¹ y)`. -/
noncomputable def dipQuantileDensity (y : ℝ) : ℝ :=
  dipDensity (dipMeasure.quantile y)

theorem dipQuantileDensity_def (y : ℝ) :
    dipQuantileDensity y = dipDensity (dipMeasure.quantile y) := by rfl

theorem dipQuantileDensity_pos (y : ℝ) : 0 < dipQuantileDensity y :=
  dipDensity_pos _

theorem measurable_dipQuantileDensity : Measurable dipQuantileDensity :=
  continuous_dipDensity.measurable.comp (Measure.measurable_quantile dipMeasure)

theorem continuousOn_dipQuantileDensity_Ico {b : ℝ} (hb : b < 1) :
    ContinuousOn dipQuantileDensity (Set.Ico 0 b) := by
  refine continuous_dipDensity.continuousOn.comp ?_ fun _ _ ↦ Set.mem_univ _
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hq0 : Tendsto dipMeasure.quantile (𝓝[>] 0) (𝓝 0) :=
      EReal.tendsto_coe.mp (Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos dipMeasure
        ae_nonneg_dipMeasure fun _ hx ↦ cdf_dipMeasure_pos hx)
    have h0' : ContinuousWithinAt dipMeasure.quantile (Set.Ioi 0) 0 := by
      rwa [ContinuousWithinAt, Measure.quantile_of_nonpos dipMeasure le_rfl]
    exact (continuousWithinAt_Ioi_iff_Ici.mp h0').mono Set.Ico_subset_Ici_self
  · exact ((Measure.continuousOn_quantile dipMeasure
      strictMonoOn_cdf_dipMeasure_preimage).continuousAt
      (isOpen_Ioo.mem_nhds ⟨hy0, lt_trans hy.2 hb⟩)).continuousWithinAt

theorem lintegral_sqrt_one_sub_div_dipQuantileDensity :
    ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 - y) / dipQuantileDensity y) ≤
      ENNReal.ofReal (2 * Real.sqrt (2 / dipNormConst)) := by
  let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.sqrt (1 - cdf dipMeasure x) / dipDensity x)
  have hφ : Measurable φ :=
    (((continuous_const.sub continuous_cdf_dipMeasure).sqrt.div continuous_dipDensity
      fun x ↦ (dipDensity_pos x).ne').measurable).ennreal_ofReal
  have heq_Ioo :
      ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 - y) / dipQuantileDensity y) =
        ∫⁻ y in Set.Ioo (0 : ℝ) 1, φ (dipMeasure.quantile y) :=
    setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
      dsimp [φ, dipQuantileDensity]
      rw [Measure.cdf_quantile dipMeasure continuous_cdf_dipMeasure hy.1 hy.2]
  rw [heq_Ioo, ← lintegral_map hφ (Measure.measurable_quantile dipMeasure),
    Measure.map_quantile_volume_Ioo dipMeasure, dipMeasure_def]
  change (∫⁻ a : ℝ, φ a ∂(volume.withDensity fun t ↦ ENNReal.ofReal (dipPdfReal t))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul₀ measurable_dipPdfReal.ennreal_ofReal.aemeasurable
    hφ.aemeasurable]
  have hle_Ioi : (∫⁻ x : ℝ, ENNReal.ofReal (dipPdfReal x) * φ x) ≤
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.sqrt (2 / dipNormConst) * Real.exp (-x / 2)) := by
    rw [← setLIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2)]
    have h0 : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (dipPdfReal x) * φ x = 0 := by
      rw [setLIntegral_congr (Iio_ae_eq_Iic (μ := volume)).symm]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      simp [dipPdfReal, not_le.mpr (Set.mem_Iio.mp hx)]
    rw [h0, zero_add]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hdx_pos : 0 < dipDensity x := dipDensity_pos x
    dsimp [φ, dipPdfReal]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h, ← ENNReal.ofReal_mul hdx_pos.le,
      mul_div_cancel₀ _ hdx_pos.ne']
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sqrt (1 - cdf dipMeasure x)
        ≤ Real.sqrt ((2 / dipNormConst) * Real.exp (-x)) :=
          Real.sqrt_le_sqrt (one_sub_cdf_dipMeasure_le hx0)
      _ = Real.sqrt (2 / dipNormConst) * Real.exp (-x / 2) := by
          rw [Real.sqrt_mul (div_nonneg (by norm_num) dipNormConst_pos.le),
            ← Real.exp_half, neg_div]
  refine hle_Ioi.trans_eq ?_
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.sqrt (2 / dipNormConst) * Real.exp (-x / 2))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (Real.sqrt (2 / dipNormConst)))
      (fun x _ ↦ by congr 2; ring) measurableSet_Ioi
  have hint_val : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x / 2) = 2 := by
    calc ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x / 2)
        = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x) :=
          setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by congr 1; ring
      _ = (1 / 2 : ℝ)⁻¹ := integral_exp_neg_mul_Ioi (by norm_num)
      _ = 2 := by norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity),
    integral_const_mul, hint_val, mul_comm _ 2]

theorem eventually_dipMeasure_Ioc_le (k : ℕ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ),
      dipMeasure.real (Set.Ioc (k : ℝ) ((k : ℝ) + u)) ≤ 2 * dipDensity (k : ℝ) * u := by
  have hlt : dipDensity (k : ℝ) < 2 * dipDensity (k : ℝ) := by linarith [dipDensity_pos (k : ℝ)]
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.eventually_nhds_iff.mp
    (continuous_dipDensity.continuousAt.tendsto.eventually (gt_mem_nhds hlt))
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Measure.measureReal_Ioc_eq_cdf_sub dipMeasure (by linarith [hu.1]),
    cdf_dipMeasure_eq_integral (by linarith [hu.1]), cdf_dipMeasure_eq_integral hk0,
    intervalIntegral.integral_interval_sub_left (continuous_dipDensity.intervalIntegrable 0 _)
      (continuous_dipDensity.intervalIntegrable 0 _),
    intervalIntegral.integral_of_le (by linarith [hu.1])]
  refine (setIntegral_mono_on (continuous_dipDensity.continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self)
    (integrableOn_const (C := 2 * dipDensity (k : ℝ)) (hs := (measure_Ioc_lt_top (μ := volume)).ne))
    measurableSet_Ioc fun t ht ↦ ?_).trans_eq ?_
  · refine (hδ_le ?_).le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  · simp [hu.1.le, mul_comm u]

end Papers.arxiv_2310_13339
