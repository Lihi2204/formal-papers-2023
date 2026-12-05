module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v1), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2301_03229.Model
public import Papers.arxiv_2301_03229.SmoothApprox
public import Papers.arxiv_2301_03229.SmoothHessian
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density

/-!
# Asymptotic Normality of the Rescaled Smoothed LAD Score

Formalization in Lean 4 with standard axioms of the asymptotic expansion and joint central limit
theorem for the rescaled smoothed LAD score $(TS)\, D_{T,S}^{-1} \nabla Q^*_{T,S}(\theta_0)$ in
Roy, Mitra, and Archak (`arXiv:2301.03229v1`).

## Main declarations

* `rescaledSmoothScore`, `rescaledSmoothScore_apply`, `measurable_rescaledSmoothScore`
* `indicatorScore`, `indicatorScore_apply`, `measurable_indicatorScore`
* `tendsto_measureReal_rescaledSmoothScore_sub_indicatorScore`
* `tendsto_expectation_indicatorScore`
* `tendstoInDistribution_rescaledSmoothScore`

## Source correspondence

* `appendix.tex` (`\label{Appendix:2}`, L212–264, Eq. `(14)`–`(18)`):
  all declarations above.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

/-! ### 1. Rescaled smoothed score and indicator approximation -/

private def indDiff (β z : ℝ) : ℝ :=
  Set.indicator (Set.Ici β⁻¹) 1 z - Set.indicator (Set.Iic (-β⁻¹)) 1 z

private lemma indDiff_def (β z : ℝ) :
    indDiff β z = Set.indicator (Set.Ici β⁻¹) 1 z - Set.indicator (Set.Iic (-β⁻¹)) 1 z := rfl

private lemma observedSignal_eq {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) (t s : ℕ) (ω : Ω) :
    observedSignal θ₀ ε t s ω = sinusoidSignal θ₀ t s + ε (t, s) ω := rfl

private lemma wScale_eq (T S t s : ℕ) (j : Fin 4) :
    wScale T S t s j = (freqFactor T S j)⁻¹ * freqFactor t s j := rfl

private lemma unitPartial_eq {p : ℕ} (θ : Param p) (k : Fin p) (j : Fin 4) (t s : ℕ) :
    unitPartial θ k j t s =
      let φ := freqL θ k * t + freqM θ k * s
      match j with
      | 0 => Real.cos φ
      | 1 => Real.sin φ
      | 2 | 3 => -ampA θ k * Real.sin φ + ampB θ k * Real.cos φ := rfl

private lemma abs_indicator_one_le (s : Set ℝ) (x : ℝ) : |s.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

private lemma measurable_indDiff (β : ℝ) : Measurable (indDiff β) :=
  (measurable_const.indicator measurableSet_Ici).sub
    (measurable_const.indicator measurableSet_Iic)

private lemma abs_indDiff_le_one {β : ℝ} (hβ : 0 < β) (z : ℝ) : |indDiff β z| ≤ 1 := by
  have hpos : 0 < β⁻¹ := inv_pos.mpr hβ
  simp only [indDiff, Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Pi.one_apply]
  split_ifs with h1 h2
  · linarith
  · norm_num
  · norm_num
  · norm_num

private lemma abs_smoothAbsDeriv_sub_indDiff_le {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    |smoothAbsDeriv β z - indDiff β z| ≤ 2 * Set.indicator (Set.Icc (-β⁻¹) β⁻¹) 1 z := by
  have hpos : 0 < β⁻¹ := inv_pos.mpr hβ
  by_cases hmem : z ∈ Set.Icc (-β⁻¹) β⁻¹
  · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    exact (abs_sub _ _).trans (by
      linarith [abs_smoothAbsDeriv_le_one hβ z, abs_indDiff_le_one hβ z])
  · rw [Set.indicator_of_notMem hmem, mul_zero]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hlt | hgt
    · have hle : z ≤ -β⁻¹ := hlt.le
      have h1 : smoothAbsDeriv β z = -1 := by
        have hpos_neg : β⁻¹ ≤ -z := by linarith
        have hneg := smoothAbsDeriv_neg hβ (-z)
        rw [neg_neg] at hneg
        have hval : smoothAbsDeriv β (-z) = 1 := by
          rw [smoothAbsDeriv_def, abs_of_pos (hpos.trans_le hpos_neg)]
          simp only [hpos.trans_le hpos_neg, ↓reduceIte]
          split_ifs with hle'
          · have heq : -z = β⁻¹ := le_antisymm hle' hpos_neg
            rw [heq]; field_simp [hβ.ne']; ring
          · rfl
        linarith
      have h2 : indDiff β z = -1 := by
        have hnot : z ∉ Set.Ici β⁻¹ := Set.notMem_Ici.mpr (by linarith)
        have hmem' : z ∈ Set.Iic (-β⁻¹) := Set.mem_Iic.mpr hle
        simp [indDiff, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem']
      rw [h1, h2, sub_self, abs_zero]
    · have hge : β⁻¹ ≤ z := hgt.le
      have h1 : smoothAbsDeriv β z = 1 := by
        rw [smoothAbsDeriv_def, abs_of_pos (hpos.trans_le hge)]
        simp only [hpos.trans_le hge, ↓reduceIte]
        split_ifs with hle'
        · have heq : z = β⁻¹ := le_antisymm hle' hge
          rw [heq]; field_simp [hβ.ne']; ring
        · rfl
      have h2 : indDiff β z = 1 := by
        have hmem' : z ∈ Set.Ici β⁻¹ := Set.mem_Ici.mpr hge
        have hnot : z ∉ Set.Iic (-β⁻¹) := Set.notMem_Iic.mpr (by linarith)
        simp [indDiff, Set.indicator_of_mem hmem', Set.indicator_of_notMem hnot]
      rw [h1, h2, sub_self, abs_zero]

private lemma measurable_smoothAbsDeriv (β : ℝ) : Measurable (smoothAbsDeriv β) := by
  have h1 : MeasurableSet {x : ℝ | |x| ≤ β⁻¹} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have h2 : MeasurableSet {x : ℝ | (0 : ℝ) < x} :=
    (isOpen_lt continuous_const continuous_id).measurableSet
  have hf1 : Measurable (fun x : ℝ ↦ (-β ^ 2 * |x| + 2 * β) * x) := by fun_prop
  exact Measurable.ite h1 hf1 (Measurable.ite h2 measurable_const measurable_const)

private lemma measurable_toLp_param {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Fin p × Fin 4 → ℝ} (hf : ∀ x, Measurable fun ω ↦ f ω x) :
    Measurable (fun ω ↦ (WithLp.toLp 2 (f ω) : Param p)) :=
  (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
    |>.comp (measurable_pi_iff.mpr hf)

/-- Rescaled smoothed score vector $(TS)\, D_{T,S}^{-1} \nabla Q^*_{T,S}(\omega, \theta_0)$
(`appendix.tex` Eq. `(14)`–`(17)`). -/
@[expose] def rescaledSmoothScore {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ₀ : Param p) : Param p :=
  invRateScale T S (((T * S : ℝ)) • smoothLADGrad y T S ω θ₀)

/-- Coordinatewise formula for `rescaledSmoothScore`. -/
@[simp] theorem rescaledSmoothScore_apply {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ₀ : Param p) (x : Fin p × Fin 4) :
    rescaledSmoothScore y T S ω θ₀ x =
      invRateFactor T S x.2 * (((T * S : ℝ)) * smoothLADGrad y T S ω θ₀ x) := rfl

/-- Measurability of `ω ↦ rescaledSmoothScore y T S ω θ₀` whenever every observation `y t s` is
measurable. -/
theorem measurable_rescaledSmoothScore {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s)) (T S : ℕ) (θ₀ : Param p) :
    Measurable (fun ω ↦ rescaledSmoothScore y T S ω θ₀) := by
  refine measurable_toLp_param fun x ↦ ?_
  have hsum : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal θ₀ t s) *
        signalPartial θ₀ x t s) :=
    Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦
      ((measurable_smoothAbsDeriv _).comp ((hy t s).sub_const _)).mul_const _
  exact ((hsum.const_mul (-((T * S : ℝ)⁻¹))).const_mul ((T * S : ℝ))).const_mul
    (invRateFactor T S x.2)

/-- Indicator approximation $U_{T,S}(\theta_0)$ to the rescaled smoothed score
(`appendix.tex` Eq. `(14)`–`(17)`). -/
@[expose] def indicatorScore {p : ℕ} {Ω : Type*} (ε : ℕ × ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ₀ : Param p) : Param p :=
  WithLp.toLp 2 fun x : Fin p × Fin 4 ↦
    -(invRateFactor T S x.2) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      (Set.indicator (Set.Ici (smoothRate T S)⁻¹) 1 (ε (t, s) ω) -
        Set.indicator (Set.Iic (-(smoothRate T S)⁻¹)) 1 (ε (t, s) ω)) *
        signalPartial θ₀ x t s

/-- Coordinatewise formula for `indicatorScore`. -/
@[simp] theorem indicatorScore_apply {p : ℕ} {Ω : Type*} (ε : ℕ × ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ₀ : Param p) (x : Fin p × Fin 4) :
    indicatorScore ε T S ω θ₀ x =
      -(invRateFactor T S x.2) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        (Set.indicator (Set.Ici (smoothRate T S)⁻¹) 1 (ε (t, s) ω) -
          Set.indicator (Set.Iic (-(smoothRate T S)⁻¹)) 1 (ε (t, s) ω)) *
          signalPartial θ₀ x t s := rfl

/-- Measurability of `ω ↦ indicatorScore ε T S ω θ₀` whenever every noise variable `ε (t, s)` is
measurable. -/
theorem measurable_indicatorScore {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℕ × ℕ → Ω → ℝ} (hε : ∀ t s, Measurable (ε (t, s))) (T S : ℕ) (θ₀ : Param p) :
    Measurable (fun ω ↦ indicatorScore ε T S ω θ₀) := by
  refine measurable_toLp_param fun x ↦ ?_
  have hsum : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      indDiff (smoothRate T S) (ε (t, s) ω) * signalPartial θ₀ x t s) :=
    Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦
      ((measurable_indDiff _).comp (hε t s)).mul_const _
  simpa only [indicatorScore_apply, indDiff] using hsum.const_mul (-(invRateFactor T S x.2))

/-! ### 2. Indicator approximation in probability (`appendix.tex` Eq. `(14)`–`(17)`) -/

private lemma norm_param_le_sum_abs {p : ℕ} (v : Param p) :
    ‖v‖ ≤ ∑ x : Fin p × Fin 4, |v x| := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ x : Fin p × Fin 4, ‖v x‖ ^ 2 ≤ (∑ x : Fin p × Fin 4, |v x|) ^ 2 := by
    simpa [Real.norm_eq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun x ↦ |v x|)
        fun _ _ ↦ abs_nonneg _)
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

private lemma exists_amp_bound {p : ℕ} (θ₀ : Param p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Fin p, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M := by
  refine ⟨∑ k : Fin p, (|ampA θ₀ k| + |ampB θ₀ k|),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun k ↦ ?_⟩
  have hk : |ampA θ₀ k| + |ampB θ₀ k| ≤ ∑ j : Fin p, (|ampA θ₀ j| + |ampB θ₀ j|) :=
    Finset.single_le_sum (f := fun j : Fin p ↦ |ampA θ₀ j| + |ampB θ₀ j|)
      (fun j _ ↦ by positivity) (Finset.mem_univ k)
  exact ⟨by linarith [abs_nonneg (ampB θ₀ k)], by linarith [abs_nonneg (ampA θ₀ k)]⟩

private lemma invRateFactor_mul_signalPartial_eq {p : ℕ} (θ₀ : Param p) {T S : ℕ}
    (hT : 1 ≤ T) (hS : 1 ≤ S) (x : Fin p × Fin 4) (t s : ℕ) :
    invRateFactor T S x.2 * signalPartial θ₀ x t s =
      (Real.sqrt ((T : ℝ) * S))⁻¹ * wScale T S t s x.2 * unitPartial θ₀ x.1 x.2 t s := by
  have hrf : rateFactor T S x.2 = freqFactor T S x.2 * Real.sqrt ((T : ℝ) * S) := by
    have h := congr_arg (fun v : Param 1 ↦ v (0, x.2))
      (rateScale_eq_sqrt_smul_freqScale (p := 1) hT hS
        (WithLp.toLp 2 fun u : Fin 1 × Fin 4 ↦ if u.2 = x.2 then (1 : ℝ) else 0))
    simpa [mul_comm] using h
  have hsp : signalPartial θ₀ x t s = freqFactor t s x.2 * unitPartial θ₀ x.1 x.2 t s := rfl
  rw [invRateFactor_def, wScale_eq, hrf, mul_inv, hsp]
  ring

private lemma abs_invRateFactor_mul_signalPartial_le {p : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ₀ : Param p} (hθ₀ : ∀ k, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    {t s : ℕ} (ht : t ∈ Finset.Icc 1 T) (hs : s ∈ Finset.Icc 1 S) (x : Fin p × Fin 4) :
    |invRateFactor T S x.2 * signalPartial θ₀ x t s| ≤
      (Real.sqrt ((T : ℝ) * S))⁻¹ * (4 + 6 * M) := by
  rw [invRateFactor_mul_signalPartial_eq θ₀ hT hS, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (wScale_nonneg T S t s x.2)]
  have hu := (unitPartial_and_second_bounds hM hθ₀ hT hS zero_le_one
    (θ := θ₀) (by simp) ht hs).1 x.1 x.2
  calc (Real.sqrt ((T : ℝ) * S))⁻¹ * wScale T S t s x.2 * |unitPartial θ₀ x.1 x.2 t s|
      ≤ (Real.sqrt ((T : ℝ) * S))⁻¹ * 1 * (4 + 6 * M) := by
        gcongr
        · exact wScale_le_one hT hS ht hs x.2
        · exact hu.1
    _ = (Real.sqrt ((T : ℝ) * S))⁻¹ * (4 + 6 * M) := by ring

private lemma tendsto_mul_atTop_prod' :
    Tendsto (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * q.2) (atTop ×ˢ atTop) atTop :=
  Filter.Tendsto.atTop_mul_atTop₀
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_fst)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_snd)

private lemma rescaledSmoothScore_observed_apply {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (ω : Ω) (x : Fin p × Fin 4) :
    rescaledSmoothScore (observedSignal θ₀ ε) T S ω θ₀ x =
      -(invRateFactor T S x.2) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        smoothAbsDeriv (smoothRate T S) (ε (t, s) ω) * signalPartial θ₀ x t s := by
  have hTS : (T : ℝ) * S ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)).ne'
  simp only [rescaledSmoothScore_apply, smoothLADGrad_apply, observedSignal_eq,
    add_sub_cancel_left]
  calc invRateFactor T S x.2 *
        ((T * S : ℝ) * (-((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
          smoothAbsDeriv (smoothRate T S) (ε (t, s) ω) * signalPartial θ₀ x t s))
      = -(invRateFactor T S x.2) * (((T : ℝ) * S) * ((T : ℝ) * S)⁻¹) *
          ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
            smoothAbsDeriv (smoothRate T S) (ε (t, s) ω) * signalPartial θ₀ x t s := by ring
    _ = -(invRateFactor T S x.2) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
          smoothAbsDeriv (smoothRate T S) (ε (t, s) ω) * signalPartial θ₀ x t s := by
        rw [mul_inv_cancel₀ hTS, mul_one]

/-- Approximation in probability of the rescaled smoothed score by the indicator score
(`appendix.tex` Eq. `(14)`–`(17)`). -/
theorem tendsto_measureReal_rescaledSmoothScore_sub_indicatorScore
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ₀ : Param p} {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun q : ℕ × ℕ ↦
        P.real {ω | ε₀ ≤ ‖rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀ -
          indicatorScore ε q.1 q.2 ω θ₀‖})
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨M, hM, hθ₀⟩ := exists_amp_bound θ₀
  obtain ⟨M_g', hMg'⟩ := bddAbove_range_of_isLADNoise hnoise
  let M_g : ℝ := max M_g' 1
  have hMg : ∀ z, g z ≤ M_g := fun z ↦ (hMg' ⟨z, rfl⟩).trans (le_max_left _ _)
  let C : ℝ := (4 * p : ℝ) * (4 * (4 + 6 * M) * M_g) / ε₀
  have hdom : Tendsto (fun q : ℕ × ℕ ↦ C * ((q.1 : ℝ) * q.2) ^ (-(1 : ℝ) / 4))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [Function.comp_def, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp
        tendsto_mul_atTop_prod').const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ) |>.prod_mk (eventually_ge_atTop (1 : ℕ))]
    with q ⟨hT, hS⟩
  have hTS_pos : (0 : ℝ) < (q.1 : ℝ) * q.2 :=
    mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)
  let β : ℝ := smoothRate q.1 q.2
  have hβ : 0 < β := smoothRate_pos hT hS
  let D : Ω → Param p := fun ω ↦
    rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀ -
      indicatorScore ε q.1 q.2 ω θ₀
  have hD_meas : Measurable D :=
    (measurable_rescaledSmoothScore
      (fun t s ↦ measurable_const.add (hnoise.measurable t s)) q.1 q.2 θ₀).sub
      (measurable_indicatorScore hnoise.measurable q.1 q.2 θ₀)
  let I_box : Set ℝ := Set.Icc (-β⁻¹) β⁻¹
  have hbox_int : ∀ u : ℕ × ℕ,
      ∫ ω, Set.indicator I_box 1 (ε u ω) ∂P ≤ 2 * M_g * β⁻¹ := fun u ↦ by
    have hmap : P.map (ε u) = volume.withDensity (fun z ↦ ENNReal.ofReal (g z)) :=
      (hnoise.identDistrib u.1 u.2).map_eq.trans hnoise.map_eq
    have hind_meas : Measurable (Set.indicator I_box (1 : ℝ → ℝ)) :=
      measurable_const.indicator measurableSet_Icc
    rw [← MeasureTheory.integral_map (hnoise.measurable u.1 u.2).aemeasurable
        hind_meas.aestronglyMeasurable,
      hmap, TauCeti.Probability.integral_withDensity_ofReal hnoise.continuous.aemeasurable
        (ae_of_all _ hnoise.nonneg)]
    have hbound : ∫ z, g z • Set.indicator I_box (1 : ℝ → ℝ) z ≤
        ∫ z, M_g * Set.indicator I_box (1 : ℝ → ℝ) z := by
      refine integral_mono ?_ ?_ fun z ↦ ?_
      · exact ((integrable_of_isLADNoise hnoise).bdd_mul hind_meas.aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_indicator_one_le I_box z).trans (by norm_num : (1 : ℝ) ≤ 1))).congr
          (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])
      · exact ((integrableOn_const (s := I_box) (C := M_g)
          (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc).congr (ae_of_all _ fun z ↦ by
            by_cases hz : z ∈ I_box <;> simp [hz])
      · simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hMg z)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    refine hbound.trans_eq ?_
    rw [integral_const_mul, MeasureTheory.integral_indicator measurableSet_Icc]
    simp only [Pi.one_apply, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hβ])]
    ring
  have hcoord_bd : ∀ (x : Fin p × Fin 4) (ω : Ω),
      |D ω x| ≤ (Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M) *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (2 * Set.indicator I_box 1 (ε (t, s) ω)) := fun x ω ↦ by
    have hdiff_eq : D ω x =
        -(invRateFactor q.1 q.2 x.2) * ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (smoothAbsDeriv β (ε (t, s) ω) - indDiff β (ε (t, s) ω)) *
            signalPartial θ₀ x t s := by
      simp only [D, PiLp.sub_apply, rescaledSmoothScore_observed_apply θ₀ ε hT hS,
        indicatorScore_apply, indDiff, β]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hdiff_eq, abs_mul, abs_neg]
    calc |invRateFactor q.1 q.2 x.2| *
          |∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (smoothAbsDeriv β (ε (t, s) ω) - indDiff β (ε (t, s) ω)) *
              signalPartial θ₀ x t s|
        ≤ ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            |invRateFactor q.1 q.2 x.2| * |signalPartial θ₀ x t s| *
              |smoothAbsDeriv β (ε (t, s) ω) - indDiff β (ε (t, s) ω)| := by
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (abs_nonneg _)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (abs_nonneg _)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul, ← mul_assoc, mul_right_comm]
      _ ≤ ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            ((Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M)) *
              (2 * Set.indicator I_box 1 (ε (t, s) ω)) := by
          refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun s hs ↦ ?_
          rw [← abs_mul]
          exact mul_le_mul (abs_invRateFactor_mul_signalPartial_le hM hθ₀ hT hS ht hs x)
            (abs_smoothAbsDeriv_sub_indDiff_le hβ _) (abs_nonneg _) (by positivity)
      _ = (Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M) *
            ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
              (2 * Set.indicator I_box 1 (ε (t, s) ω)) := by
          simp_rw [← Finset.mul_sum]
  have hnorm_bd : ∀ ω, ‖D ω‖ ≤
      (4 * p : ℝ) * ((Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M) *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (2 * Set.indicator I_box 1 (ε (t, s) ω))) := fun ω ↦ by
    refine (norm_param_le_sum_abs (D ω)).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin p × Fin 4 ↦
        (Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M) *
          ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (2 * Set.indicator I_box 1 (ε (t, s) ω)))
      fun x _ ↦ hcoord_bd x ω).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul]
    ring
  let rhs : Ω → ℝ := fun ω ↦
    (4 * p : ℝ) * ((Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M) *
      ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        (2 * Set.indicator I_box 1 (ε (t, s) ω)))
  have hint_site : ∀ t s, Integrable (fun ω ↦ 2 * Set.indicator I_box (1 : ℝ → ℝ) (ε (t, s) ω)) P :=
    fun t s ↦ (Integrable.of_bound
      ((measurable_const.indicator measurableSet_Icc :
        Measurable (Set.indicator I_box (1 : ℝ → ℝ))).comp
        (hnoise.measurable t s)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_indicator_one_le _ _).trans (by norm_num))).const_mul 2
  have hrhs_int : Integrable rhs P := by
    have h1 : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        (2 * Set.indicator I_box (1 : ℝ → ℝ) (ε (t, s) ω))) P :=
      integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦ hint_site t s
    exact (h1.const_mul _).const_mul _
  have hD_int : Integrable (fun ω ↦ ‖D ω‖) P :=
    Integrable.mono' hrhs_int hD_meas.norm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_norm]; exact hnorm_bd ω)
  have hint_rhs : ∫ ω, rhs ω ∂P ≤
      (4 * p : ℝ) * (4 * (4 + 6 * M) * M_g) * ((q.1 : ℝ) * q.2) ^ (-(1 : ℝ) / 4) := by
    dsimp only [rhs]
    rw [integral_const_mul, integral_const_mul]
    have hsum_int : ∫ ω, ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (2 * Set.indicator I_box 1 (ε (t, s) ω)) ∂P ≤
        ((q.1 : ℝ) * q.2) * (4 * M_g * β⁻¹) := by
      rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦ hint_site t s]
      calc ∑ t ∈ Finset.Icc 1 q.1, ∫ ω, ∑ s ∈ Finset.Icc 1 q.2,
              (2 * Set.indicator I_box 1 (ε (t, s) ω)) ∂P
          ≤ ∑ _t ∈ Finset.Icc 1 q.1, (q.2 : ℝ) * (4 * M_g * β⁻¹) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [integral_finsetSum _ fun s _ ↦ hint_site t s]
            calc ∑ s ∈ Finset.Icc 1 q.2, ∫ ω, 2 * Set.indicator I_box 1 (ε (t, s) ω) ∂P
                ≤ ∑ _s ∈ Finset.Icc 1 q.2, (4 * M_g * β⁻¹) := by
                  refine Finset.sum_le_sum fun s _ ↦ ?_
                  rw [integral_const_mul]
                  linarith [hbox_int (t, s)]
              _ = (q.2 : ℝ) * (4 * M_g * β⁻¹) := by
                  simp [Finset.sum_const, Nat.card_Icc]
        _ = ((q.1 : ℝ) * q.2) * (4 * M_g * β⁻¹) := by
            simp [Finset.sum_const, Nat.card_Icc]; ring
    calc (4 * p : ℝ) * ((Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M) *
          ∫ ω, ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (2 * Set.indicator I_box 1 (ε (t, s) ω)) ∂P)
        ≤ (4 * p : ℝ) * ((Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M) *
            (((q.1 : ℝ) * q.2) * (4 * M_g * β⁻¹))) := by gcongr
      _ = (4 * p : ℝ) * (4 * (4 + 6 * M) * M_g) *
            (((Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * ((q.1 : ℝ) * q.2)) * β⁻¹) := by ring
      _ = (4 * p : ℝ) * (4 * (4 + 6 * M) * M_g) * ((q.1 : ℝ) * q.2) ^ (-(1 : ℝ) / 4) := by
          congr 1
          have hsq : (Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * ((q.1 : ℝ) * q.2) =
              ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hTS_pos.le,
              ← Real.rpow_add_one hTS_pos.ne']
            norm_num
          have hβinv : β⁻¹ = ((q.1 : ℝ) * q.2) ^ (-(3 : ℝ) / 4) := by
            dsimp only [β]; rw [smoothRate_def, ← Real.rpow_neg hTS_pos.le]; norm_num
          rw [hsq, hβinv, ← Real.rpow_add hTS_pos]; norm_num
  calc P.real {ω | ε₀ ≤ ‖D ω‖}
      ≤ ε₀⁻¹ * ∫ ω, ‖D ω‖ ∂P := by
        rw [inv_mul_eq_div, le_div_iff₀' hε₀]
        exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hD_int ε₀
    _ ≤ ε₀⁻¹ * ∫ ω, rhs ω ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono hD_int hrhs_int hnorm_bd) (inv_nonneg.mpr hε₀.le)
    _ ≤ C * ((q.1 : ℝ) * q.2) ^ (-(1 : ℝ) / 4) := by
        refine (mul_le_mul_of_nonneg_left hint_rhs (inv_nonneg.mpr hε₀.le)).trans_eq ?_
        dsimp only [C]; ring

/-! ### 3. Asymptotic negligibility of the indicator score mean (`appendix.tex` Eq. `(18)`) -/

private lemma integral_indDiff_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {β : ℝ} (u : ℕ × ℕ) :
    ∫ ω, indDiff β (ε u ω) ∂P =
      (1 - cdf (P.map (ε (1, 1))) β⁻¹) - cdf (P.map (ε (1, 1))) (-β⁻¹) := by
  let μ : Measure ℝ := P.map (ε (1, 1))
  have hmap : P.map (ε u) = μ := (hnoise.identDistrib u.1 u.2).map_eq
  have h_no_atom : ∀ a : ℝ, μ {a} = 0 := fun a ↦ by
    change P.map (ε (1, 1)) {a} = 0
    rw [hnoise.map_eq, withDensity_apply _ (MeasurableSet.singleton a)]
    exact setLIntegral_measure_zero _ _ (measure_singleton a)
  have h_Iic : ∀ a : ℝ, ∫ z, Set.indicator (Set.Iic a) (1 : ℝ → ℝ) z ∂μ = cdf μ a := fun a ↦ by
    rw [MeasureTheory.integral_indicator measurableSet_Iic, cdf_eq_real]
    simp [integral_const, Measure.real_def]
  have h_Ici : ∀ a : ℝ, ∫ z, Set.indicator (Set.Ici a) (1 : ℝ → ℝ) z ∂μ = 1 - cdf μ a := fun a ↦ by
    rw [MeasureTheory.integral_indicator measurableSet_Ici]
    simp only [Pi.one_apply, integral_const]
    have hprob : μ.real (Set.Ici a) = 1 - μ.real (Set.Iio a) := by
      have huniv : μ.real (Set.Iio a ∪ Set.Ici a) = 1 := by
        rw [Set.Iio_union_Ici, Measure.real_def]
        dsimp only [μ]
        rw [Measure.map_apply (hnoise.measurable 1 1) MeasurableSet.univ, Set.preimage_univ,
          measure_univ, ENNReal.toReal_one]
      rw [measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici] at huniv
      linarith
    have hIic_eq : μ.real (Set.Iic a) = μ.real (Set.Iio a) := by
      have hunion : Set.Iic a = Set.Iio a ∪ {a} := Set.Iio_union_right.symm
      have hatom : μ.real {a} = 0 := by rw [Measure.real_def, h_no_atom a, ENNReal.toReal_zero]
      rw [hunion, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl a))
        (MeasurableSet.singleton a), hatom, add_zero]
    rw [Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      ← Measure.real_def, hprob, ← hIic_eq, cdf_eq_real]
  rw [← MeasureTheory.integral_map (hnoise.measurable u.1 u.2).aemeasurable
      (measurable_indDiff β).aestronglyMeasurable, hmap]
  have hint1 : Integrable (Set.indicator (Set.Ici β⁻¹) (1 : ℝ → ℝ)) μ :=
    (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator measurableSet_Ici
  have hint2 : Integrable (Set.indicator (Set.Iic (-β⁻¹)) (1 : ℝ → ℝ)) μ :=
    (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator measurableSet_Iic
  change ∫ z, (Set.indicator (Set.Ici β⁻¹) (1 : ℝ → ℝ) z -
    Set.indicator (Set.Iic (-β⁻¹)) (1 : ℝ → ℝ) z) ∂μ = _
  rw [integral_sub hint1 hint2, h_Ici β⁻¹, h_Iic (-β⁻¹)]

private lemma abs_cdf_taylor_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {C_g' : ℝ} (hCg'_nonneg : 0 ≤ C_g') (hCg' : ∀ z, ‖deriv g z‖ ≤ C_g') (h : ℝ) :
    |cdf (P.map (ε (1, 1))) h - 1 / 2 - g 0 * h| ≤ C_g' * h ^ 2 := by
  let G : ℝ → ℝ := cdf (P.map (ε (1, 1)))
  let φ : ℝ → ℝ := fun z ↦ G z - G 0 - g 0 * z
  have hG_deriv : ∀ z, HasDerivAt G (g z) z := hasDerivAt_cdf_of_isLADNoise hnoise
  have hg_diff : Differentiable ℝ g := fun z ↦
    let ⟨g', hg', _⟩ := hnoise.exists_hasDerivAt; (hg' z).differentiableAt
  have hφ_deriv : ∀ z, HasDerivAt φ (g z - g 0) z := fun z ↦ by
    have h1 := ((hG_deriv z).sub_const (G 0)).sub ((hasDerivAt_id z).const_mul (g 0))
    convert h1 using 1
    · ext x; simp [φ]
    · ring
  have hseg : ∀ z ∈ segment ℝ (0 : ℝ) h, ‖g z - g 0‖ ≤ C_g' * |h| := fun z hz ↦ by
    have hz_abs : |z| ≤ |h| := by
      rcases le_total 0 h with hh | hh
      · rw [segment_eq_Icc hh] at hz
        rw [abs_of_nonneg hz.1, abs_of_nonneg hh]; exact hz.2
      · rw [segment_symm, segment_eq_Icc hh] at hz
        rw [abs_of_nonpos hz.2, abs_of_nonpos hh]; linarith [hz.1]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hg_diff w).hasDerivAt.hasDerivWithinAt) (fun w _ ↦ hCg' w)
      convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ z)
    rw [sub_zero, Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hz_abs hCg'_nonneg)
  have hmvφ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hφ_deriv z).hasDerivWithinAt) hseg (convex_segment (0 : ℝ) h)
    (left_mem_segment ℝ (0 : ℝ) h) (right_mem_segment ℝ (0 : ℝ) h)
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvφ
  dsimp only [φ, G] at hmvφ
  rw [hnoise.cdf_zero] at hmvφ
  refine hmvφ.trans_eq ?_
  calc (C_g' * |h|) * |h| = C_g' * |h| ^ 2 := by ring
    _ = C_g' * h ^ 2 := by rw [sq_abs]

private lemma abs_integral_indDiff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {C_g' : ℝ} (hCg'_nonneg : 0 ≤ C_g') (hCg' : ∀ z, ‖deriv g z‖ ≤ C_g')
    (β : ℝ) (u : ℕ × ℕ) :
    |∫ ω, indDiff β (ε u ω) ∂P| ≤ 2 * C_g' * (β⁻¹) ^ 2 := by
  rw [integral_indDiff_eq_cdf hnoise u]
  let G : ℝ → ℝ := cdf (P.map (ε (1, 1)))
  have hrew : (1 - G β⁻¹) - G (-β⁻¹) =
      -(G β⁻¹ - 1 / 2 - g 0 * β⁻¹) - (G (-β⁻¹) - 1 / 2 - g 0 * (-β⁻¹)) := by ring
  rw [hrew]
  calc |-(G β⁻¹ - 1 / 2 - g 0 * β⁻¹) - (G (-β⁻¹) - 1 / 2 - g 0 * (-β⁻¹))|
      ≤ |-(G β⁻¹ - 1 / 2 - g 0 * β⁻¹)| + |G (-β⁻¹) - 1 / 2 - g 0 * (-β⁻¹)| :=
        abs_sub (-(G β⁻¹ - 1 / 2 - g 0 * β⁻¹)) (G (-β⁻¹) - 1 / 2 - g 0 * (-β⁻¹))
    _ = |G β⁻¹ - 1 / 2 - g 0 * β⁻¹| + |G (-β⁻¹) - 1 / 2 - g 0 * (-β⁻¹)| := by
        rw [abs_neg]
    _ ≤ C_g' * (β⁻¹) ^ 2 + C_g' * (-β⁻¹) ^ 2 :=
        add_le_add (abs_cdf_taylor_le hnoise hCg'_nonneg hCg' β⁻¹)
          (abs_cdf_taylor_le hnoise hCg'_nonneg hCg' (-β⁻¹))
    _ = 2 * C_g' * (β⁻¹) ^ 2 := by ring

private lemma integral_indicatorScore_apply {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) (T S : ℕ) (θ₀ : Param p) (x : Fin p × Fin 4) :
    (∫ ω, indicatorScore ε T S ω θ₀ ∂P) x =
      -(invRateFactor T S x.2) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        (∫ ω, indDiff (smoothRate T S) (ε (t, s) ω) ∂P) * signalPartial θ₀ x t s := by
  have hint_ind : Integrable (fun ω ↦ indicatorScore ε T S ω θ₀) P := by
    refine Integrable.of_bound
      (measurable_indicatorScore hnoise.measurable T S θ₀).aestronglyMeasurable
      (∑ y : Fin p × Fin 4, |invRateFactor T S y.2| * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        |signalPartial θ₀ y t s|) (ae_of_all _ fun ω ↦ ?_)
    refine (norm_param_le_sum_abs _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    simp only [indicatorScore_apply, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [abs_mul, ← indDiff_def]
    have h1 : |indDiff (smoothRate T S) (ε (t, s) ω)| ≤ 1 := by
      by_cases hpos : 0 < smoothRate T S
      · exact abs_indDiff_le_one hpos _
      · simp only [indDiff, Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Pi.one_apply]
        split_ifs <;> norm_num
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  let proj : Param p →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj x).comp
      (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).toContinuousLinearMap
  have hproj : (∫ ω, indicatorScore ε T S ω θ₀ ∂P) x =
      ∫ ω, indicatorScore ε T S ω θ₀ x ∂P := by
    simpa [proj] using (proj.integral_comp_comm hint_ind).symm
  rw [hproj]
  simp only [indicatorScore_apply, ← indDiff_def]
  rw [integral_const_mul]
  congr 1
  have hint_term : ∀ t s, Integrable (fun ω ↦ indDiff (smoothRate T S) (ε (t, s) ω) *
      signalPartial θ₀ x t s) P := fun t s ↦
    (Integrable.of_bound
      ((measurable_indDiff _).comp (hnoise.measurable t s)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by
          linarith [abs_indicator_one_le (Set.Ici (smoothRate T S)⁻¹) (ε (t, s) ω),
            abs_indicator_one_le (Set.Iic (-(smoothRate T S)⁻¹)) (ε (t, s) ω)]))).mul_const _
  rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦ hint_term t s]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ hint_term t s]
  exact Finset.sum_congr rfl fun s _ ↦ integral_mul_const _ _

/-- Asymptotic negligibility of the mean of the indicator score ($\mathbb{E}[U_{T,S}(\theta_0)] =
o(1)$, `appendix.tex` Eq. `(18)`). -/
theorem tendsto_expectation_indicatorScore
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ₀ : Param p} {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g) :
    Tendsto (fun q : ℕ × ℕ ↦ ∫ ω, indicatorScore ε q.1 q.2 ω θ₀ ∂P)
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨M, hM, hθ₀⟩ := exists_amp_bound θ₀
  obtain ⟨g', hg', C_g'', hCg''⟩ := hnoise.exists_hasDerivAt
  let C_g' : ℝ := max C_g'' 0
  have hCg'_nonneg : 0 ≤ C_g' := le_max_right _ _
  have hCg' : ∀ z, ‖deriv g z‖ ≤ C_g' := fun z ↦ by
    rw [Real.norm_eq_abs, (hg' z).deriv]
    exact (hCg'' ⟨z, rfl⟩).trans (le_max_left _ _)
  let C : ℝ := (4 * p : ℝ) * (2 * C_g' * (4 + 6 * M))
  have hdom : Tendsto (fun q : ℕ × ℕ ↦ C * ((q.1 : ℝ) * q.2) ^ (-1 : ℝ))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_mul_atTop_prod').const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ) |>.prod_mk (eventually_ge_atTop (1 : ℕ))]
    with q ⟨hT, hS⟩
  have hTS_pos : (0 : ℝ) < (q.1 : ℝ) * q.2 :=
    mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)
  let β : ℝ := smoothRate q.1 q.2
  have hβ : 0 < β := smoothRate_pos hT hS
  have hcoord : ∀ x : Fin p × Fin 4,
      |(∫ ω, indicatorScore ε q.1 q.2 ω θ₀ ∂P) x| ≤
        2 * C_g' * (4 + 6 * M) * ((q.1 : ℝ) * q.2) ^ (-1 : ℝ) := fun x ↦ by
    rw [integral_indicatorScore_apply hnoise, abs_mul, abs_neg]
    calc |invRateFactor q.1 q.2 x.2| *
          |∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            (∫ ω, indDiff β (ε (t, s) ω) ∂P) * signalPartial θ₀ x t s|
        ≤ ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            |invRateFactor q.1 q.2 x.2| * |signalPartial θ₀ x t s| *
              |∫ ω, indDiff β (ε (t, s) ω) ∂P| := by
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (abs_nonneg _)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (abs_nonneg _)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul, ← mul_assoc, mul_right_comm]
      _ ≤ ∑ _t ∈ Finset.Icc 1 q.1, ∑ _s ∈ Finset.Icc 1 q.2,
            ((Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * (4 + 6 * M)) * (2 * C_g' * (β⁻¹) ^ 2) := by
          refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun s hs ↦ ?_
          rw [← abs_mul]
          exact mul_le_mul (abs_invRateFactor_mul_signalPartial_le hM hθ₀ hT hS ht hs x)
            (abs_integral_indDiff_le hnoise hCg'_nonneg hCg' β (t, s))
            (abs_nonneg _) (by positivity)
      _ = 2 * C_g' * (4 + 6 * M) *
            (((Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * ((q.1 : ℝ) * q.2)) * (β⁻¹) ^ 2) := by
          simp [Finset.sum_const, Nat.card_Icc]; ring
      _ = 2 * C_g' * (4 + 6 * M) * ((q.1 : ℝ) * q.2) ^ (-1 : ℝ) := by
          congr 1
          have hsq : (Real.sqrt ((q.1 : ℝ) * q.2))⁻¹ * ((q.1 : ℝ) * q.2) =
              ((q.1 : ℝ) * q.2) ^ ((1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hTS_pos.le,
              ← Real.rpow_add_one hTS_pos.ne']
            norm_num
          have hβ2 : (β⁻¹) ^ 2 = ((q.1 : ℝ) * q.2) ^ (-(3 : ℝ) / 2) := by
            dsimp only [β]; rw [smoothRate_def, ← Real.rpow_neg hTS_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul hTS_pos.le]
            norm_num
          rw [hsq, hβ2, ← Real.rpow_add hTS_pos]; norm_num
  refine (norm_param_le_sum_abs _).trans ?_
  refine (Finset.sum_le_sum fun x _ ↦ hcoord x).trans_eq ?_
  simp [Finset.sum_const, Fintype.card_prod, C]; ring

/-! ### 4. Joint central limit theorem via Lindeberg–Feller and Cramér–Wold -/

private lemma integral_indDiff_sq_sub_mean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {β : ℝ} (hβ : 0 < β) (u : ℕ × ℕ) :
    let m : ℝ := ∫ ω', indDiff β (ε u ω') ∂P
    ∫ ω, (indDiff β (ε u ω) - m) ^ 2 ∂P =
      (1 - cdf (P.map (ε (1, 1))) β⁻¹) + cdf (P.map (ε (1, 1))) (-β⁻¹) - m ^ 2 := by
  intro m
  have hpos : 0 < β⁻¹ := inv_pos.mpr hβ
  have hsq : ∀ z : ℝ, (indDiff β z) ^ 2 =
      Set.indicator (Set.Ici β⁻¹) 1 z + Set.indicator (Set.Iic (-β⁻¹)) 1 z := fun z ↦ by
    simp only [indDiff, Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Pi.one_apply]
    split_ifs with h1 h2
    · linarith
    · norm_num
    · norm_num
    · norm_num
  have h_no_atom : ∀ a : ℝ, (P.map (ε (1, 1))) {a} = 0 := fun a ↦ by
    rw [hnoise.map_eq, withDensity_apply _ (MeasurableSet.singleton a)]
    exact setLIntegral_measure_zero _ _ (measure_singleton a)
  have h_Iic : ∫ z, Set.indicator (Set.Iic (-β⁻¹)) (1 : ℝ → ℝ) z ∂(P.map (ε (1, 1))) =
      cdf (P.map (ε (1, 1))) (-β⁻¹) := by
    rw [MeasureTheory.integral_indicator measurableSet_Iic, cdf_eq_real]
    simp [integral_const, Measure.real_def]
  have h_Ici : ∫ z, Set.indicator (Set.Ici β⁻¹) (1 : ℝ → ℝ) z ∂(P.map (ε (1, 1))) =
      1 - cdf (P.map (ε (1, 1))) β⁻¹ := by
    rw [MeasureTheory.integral_indicator measurableSet_Ici]
    simp only [Pi.one_apply, integral_const]
    let μ : Measure ℝ := P.map (ε (1, 1))
    have hprob : μ.real (Set.Ici β⁻¹) = 1 - μ.real (Set.Iio β⁻¹) := by
      have huniv : μ.real (Set.Iio β⁻¹ ∪ Set.Ici β⁻¹) = 1 := by
        rw [Set.Iio_union_Ici, Measure.real_def]
        dsimp only [μ]
        rw [Measure.map_apply (hnoise.measurable 1 1) MeasurableSet.univ, Set.preimage_univ,
          measure_univ, ENNReal.toReal_one]
      rw [measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici] at huniv
      linarith
    have hIic_eq : μ.real (Set.Iic β⁻¹) = μ.real (Set.Iio β⁻¹) := by
      have hunion : Set.Iic β⁻¹ = Set.Iio β⁻¹ ∪ {β⁻¹} := Set.Iio_union_right.symm
      have hatom : μ.real {β⁻¹} = 0 := by
        rw [Measure.real_def, h_no_atom β⁻¹, ENNReal.toReal_zero]
      rw [hunion, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl β⁻¹))
        (MeasurableSet.singleton β⁻¹), hatom, add_zero]
    rw [Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      ← Measure.real_def, hprob, ← hIic_eq, cdf_eq_real]
  have hint1 : Integrable (fun ω ↦ indDiff β (ε u ω)) P :=
    Integrable.of_bound
      ((measurable_indDiff β).comp (hnoise.measurable u.1 u.2)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_indDiff_le_one hβ _)
  have hint2 : Integrable (fun ω ↦ (indDiff β (ε u ω)) ^ 2) P :=
    Integrable.of_bound
      (((measurable_indDiff β).comp (hnoise.measurable u.1 u.2)).pow_const 2).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_indDiff_le_one hβ _))
  have hexp : ∫ ω, (indDiff β (ε u ω) - m) ^ 2 ∂P =
      (∫ ω, (indDiff β (ε u ω)) ^ 2 ∂P) - m ^ 2 := by
    have hrew : (fun ω ↦ (indDiff β (ε u ω) - m) ^ 2) =
        fun ω ↦ (indDiff β (ε u ω)) ^ 2 - (2 * m * indDiff β (ε u ω) - m ^ 2) :=
      funext fun _ ↦ by ring
    have hint_lin : Integrable (fun ω ↦ 2 * m * indDiff β (ε u ω) - m ^ 2) P :=
      (hint1.const_mul (2 * m)).sub (integrable_const (m ^ 2))
    rw [hrew, integral_sub hint2 hint_lin,
      integral_sub (hint1.const_mul (2 * m)) (integrable_const (m ^ 2)), integral_const_mul]
    simp [integral_const, m]; ring
  have hmap : P.map (ε u) = P.map (ε (1, 1)) := (hnoise.identDistrib u.1 u.2).map_eq
  have hmeas_sum : Measurable (fun z : ℝ ↦
      Set.indicator (Set.Ici β⁻¹) (1 : ℝ → ℝ) z + Set.indicator (Set.Iic (-β⁻¹)) 1 z) :=
    (measurable_const.indicator measurableSet_Ici).add
      (measurable_const.indicator measurableSet_Iic)
  have hint_z1 : Integrable (Set.indicator (Set.Ici β⁻¹) (1 : ℝ → ℝ)) (P.map (ε (1, 1))) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Ici
  have hint_z2 : Integrable (Set.indicator (Set.Iic (-β⁻¹)) (1 : ℝ → ℝ)) (P.map (ε (1, 1))) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Iic
  have hsq_int : ∫ ω, (indDiff β (ε u ω)) ^ 2 ∂P =
      (1 - cdf (P.map (ε (1, 1))) β⁻¹) + cdf (P.map (ε (1, 1))) (-β⁻¹) := by
    simp_rw [hsq]
    rw [← MeasureTheory.integral_map (hnoise.measurable u.1 u.2).aemeasurable
        hmeas_sum.aestronglyMeasurable, hmap, integral_add hint_z1 hint_z2, h_Ici, h_Iic]
  rw [hexp, hsq_int]

private lemma tendsto_indDiff_var_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {β : ℕ → ℝ} (hβ_pos : ∀ᶠ n in atTop, 0 < β n) (hβ_top : Tendsto β atTop atTop) :
    Tendsto (fun n ↦ ∫ ω, (indDiff (β n) (ε (1, 1) ω) -
        ∫ ω', indDiff (β n) (ε (1, 1) ω') ∂P) ^ 2 ∂P)
      atTop (𝓝 1) := by
  let G : ℝ → ℝ := fun z ↦ cdf (P.map (ε (1, 1))) z
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_cdf_of_isLADNoise hnoise z).continuousAt
  have hinv : Tendsto (fun n ↦ (β n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hβ_top
  have hG_pos : Tendsto (fun n ↦ G (β n)⁻¹) atTop (𝓝 (1 / 2)) := by
    dsimp only [G]; rw [← hnoise.cdf_zero]; exact (hG_cont.tendsto 0).comp hinv
  have hG_neg : Tendsto (fun n ↦ G (-(β n)⁻¹)) atTop (𝓝 (1 / 2)) := by
    dsimp only [G]; rw [← hnoise.cdf_zero]
    exact (hG_cont.tendsto 0).comp (by simpa using hinv.neg)
  have hm : Tendsto (fun n ↦ ∫ ω', indDiff (β n) (ε (1, 1) ω') ∂P) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ (1 - G (β n)⁻¹) - G (-(β n)⁻¹)) atTop (𝓝 0) := by
      have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hG_pos).sub hG_neg
      convert hsub using 2; norm_num
    refine hlim.congr' ?_
    exact Eventually.of_forall fun n ↦ (integral_indDiff_eq_cdf hnoise (1, 1)).symm
  have hlim : Tendsto (fun n ↦ (1 - G (β n)⁻¹) + G (-(β n)⁻¹) -
      (∫ ω', indDiff (β n) (ε (1, 1) ω') ∂P) ^ 2) atTop (𝓝 1) := by
    have hsub := (((tendsto_const_nhds (x := (1 : ℝ))).sub hG_pos).add hG_neg).sub (hm.pow 2)
    convert hsub using 2; norm_num
  refine hlim.congr' ?_
  filter_upwards [hβ_pos] with n hn
  exact (integral_indDiff_sq_sub_mean_eq hnoise hn (1, 1)).symm

private def seqSite (q : ℕ → ℕ × ℕ) (n j : ℕ) : ℕ × ℕ :=
  let I : Finset (ℕ × ℕ) := Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2
  if hj : j < I.card then (I.equivFin.symm ⟨j, hj⟩).1 else (0, 0)

private lemma seqSite_mem {q : ℕ → ℕ × ℕ} {n j : ℕ}
    (hj : j < (Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2).card) :
    seqSite q n j ∈ Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2 := by
  simp only [seqSite, hj, ↓reduceDIte, Finset.coe_mem]

private lemma seqSite_injOn {q : ℕ → ℕ × ℕ} (n : ℕ) :
    Set.InjOn (seqSite q n)
      (Finset.range (Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2).card) := by
  intro j₁ hj₁ j₂ hj₂ h
  simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  simp only [seqSite, hj₁, hj₂, ↓reduceDIte, Subtype.coe_inj] at h
  have hfin : (⟨j₁, hj₁⟩ : Fin _) = ⟨j₂, hj₂⟩ :=
    (Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2).equivFin.symm.injective h
  exact Fin.mk.inj hfin

private def seqScoreTerm {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℕ × ℕ → Ω → ℝ) (θ₀ : Param p) (q : ℕ → ℕ × ℕ) (n j : ℕ) (ω : Ω) : Param p :=
  let T := (q n).1
  let S := (q n).2
  let u := seqSite q n j
  let β := smoothRate T S
  let ξ := indDiff β (ε u ω) - ∫ ω', indDiff β (ε u ω') ∂P
  WithLp.toLp 2 fun x : Fin p × Fin 4 ↦ -(invRateFactor T S x.2) * ξ * signalPartial θ₀ x u.1 u.2

private lemma sum_seqScoreTerm_eq {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    (θ₀ : Param p) (q : ℕ → ℕ × ℕ) (n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range (Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2).card,
        seqScoreTerm P ε θ₀ q n j ω =
      indicatorScore ε (q n).1 (q n).2 ω θ₀ -
        ∫ ω', indicatorScore ε (q n).1 (q n).2 ω' θ₀ ∂P := by
  let I : Finset (ℕ × ℕ) := Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2
  ext x
  simp only [PiLp.sub_apply, indicatorScore_apply, integral_indicatorScore_apply hnoise,
    ← indDiff_def]
  have hsum_I : ∑ j ∈ Finset.range I.card, seqScoreTerm P ε θ₀ q n j ω x =
      ∑ u ∈ I, -(invRateFactor (q n).1 (q n).2 x.2) *
        (indDiff (smoothRate (q n).1 (q n).2) (ε u ω) -
          ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε u ω') ∂P) *
        signalPartial θ₀ x u.1 u.2 := by
    refine Finset.sum_bij (fun j _ ↦ seqSite q n j)
      (fun j hj ↦ seqSite_mem (Finset.mem_range.mp hj))
      (fun j₁ hj₁ j₂ hj₂ h ↦ seqSite_injOn n hj₁ hj₂ h) ?_ (fun _ _ ↦ rfl)
    intro u hu
    refine ⟨(I.equivFin ⟨u, hu⟩).1, Finset.mem_range.mpr (I.equivFin ⟨u, hu⟩).2, ?_⟩
    dsimp only [seqSite]
    split_ifs with hlt
    · exact congrArg Subtype.val (I.equivFin.symm_apply_apply ⟨u, hu⟩)
    · exact absurd (I.equivFin ⟨u, hu⟩).2 hlt
  rw [WithLp.ofLp_sum, Finset.sum_apply, hsum_I, Finset.sum_product,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma tendstoInDistribution_seq_indicatorScore {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Set ℝ} {θ₀ : Param p}
    (hK : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → Param p} (hZ : HasLaw Z (multivariateGaussian 0 (infoMatrix θ₀)) P')
    {q : ℕ → ℕ × ℕ} (hq : Tendsto q atTop (atTop ×ˢ atTop)) :
    TendstoInDistribution
      (fun n ω ↦ indicatorScore ε (q n).1 (q n).2 ω θ₀ -
        ∫ ω', indicatorScore ε (q n).1 (q n).2 ω' θ₀ ∂P)
      atTop Z (fun _ ↦ P) P' := by
  obtain ⟨M, hM, hθ₀⟩ := exists_amp_bound θ₀
  let k : ℕ → ℕ := fun n ↦ (Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2).card
  let X : (n : ℕ) → ℕ → Ω → Param p := seqScoreTerm P ε θ₀ q
  have hX_meas : ∀ n j, Measurable (X n j) := fun n j ↦ by
    refine measurable_toLp_param fun x ↦ ?_
    exact (((measurable_indDiff _).comp (hnoise.measurable _ _)).sub_const _
      |>.const_mul _).mul_const _
  have hX_bd_general : ∀ n j ω,
      ‖X n j ω‖ ≤ (4 * p : ℝ) * (2 * |invRateFactor (q n).1 (q n).2 0| +
        2 * |invRateFactor (q n).1 (q n).2 2| + 2 * |invRateFactor (q n).1 (q n).2 3|) *
        ((4 + 6 * M) * (max 1 (max (seqSite q n j).1 (seqSite q n j).2) : ℝ)) := fun n j ω ↦ by
    refine (norm_param_le_sum_abs (X n j ω)).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin p × Fin 4 ↦
        (2 * |invRateFactor (q n).1 (q n).2 0| + 2 * |invRateFactor (q n).1 (q n).2 2| +
          2 * |invRateFactor (q n).1 (q n).2 3|) *
        ((4 + 6 * M) * (max 1 (max (seqSite q n j).1 (seqSite q n j).2) : ℝ)))
      fun x _ ↦ ?_).trans_eq ?_
    · simp only [X, seqScoreTerm, abs_mul, abs_neg]
      have hξ : |indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω) -
          ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P| ≤ 2 := by
        have h1 : ∀ z, |indDiff (smoothRate (q n).1 (q n).2) z| ≤ 1 := fun z ↦ by
          simp only [indDiff, Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Pi.one_apply]
          split_ifs <;> norm_num
        have hmean_bd :
            |∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P| ≤ 1 := by
          rw [← Real.norm_eq_abs]
          calc ‖∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P‖
              ≤ ∫ ω', ‖indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω')‖ ∂P :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
                refine integral_mono (Integrable.of_bound
                  ((measurable_indDiff _).comp (hnoise.measurable _ _)).norm.aestronglyMeasurable
                  1 (ae_of_all _ fun ω' ↦ by rw [norm_norm, Real.norm_eq_abs]; exact h1 _))
                  (integrable_const 1) fun ω' ↦ by rw [Real.norm_eq_abs]; exact h1 _
            _ = 1 := by simp [integral_const]
        exact (abs_sub _ _).trans (by linarith [h1 (ε (seqSite q n j) ω)])
      rcases x with ⟨k, c⟩
      dsimp only
      have hirf : |invRateFactor (q n).1 (q n).2 c| ≤
          |invRateFactor (q n).1 (q n).2 0| + |invRateFactor (q n).1 (q n).2 2| +
            |invRateFactor (q n).1 (q n).2 3| := by
        fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · linarith [abs_nonneg (invRateFactor (q n).1 (q n).2 2),
            abs_nonneg (invRateFactor (q n).1 (q n).2 3)]
        · have heq : invRateFactor (q n).1 (q n).2 1 = invRateFactor (q n).1 (q n).2 0 := by
            rw [invRateFactor_def, invRateFactor_def, rateFactor_def, rateFactor_def]
          rw [heq]
          linarith [abs_nonneg (invRateFactor (q n).1 (q n).2 2),
            abs_nonneg (invRateFactor (q n).1 (q n).2 3)]
        · linarith [abs_nonneg (invRateFactor (q n).1 (q n).2 0),
            abs_nonneg (invRateFactor (q n).1 (q n).2 3)]
        · linarith [abs_nonneg (invRateFactor (q n).1 (q n).2 0),
            abs_nonneg (invRateFactor (q n).1 (q n).2 2)]
      have hsp : |signalPartial θ₀ (k, c) (seqSite q n j).1 (seqSite q n j).2| ≤
          (4 + 6 * M) * (max 1 (max (seqSite q n j).1 (seqSite q n j).2) : ℝ) := by
        rw [signalPartial_def, abs_mul]
        have hff : |freqFactor (seqSite q n j).1 (seqSite q n j).2 c| ≤
            (max 1 (max (seqSite q n j).1 (seqSite q n j).2) : ℝ) := by
          fin_cases c <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
            rw [freqFactor_def]
          · simp only [abs_one]; exact_mod_cast le_max_left 1 _
          · simp only [abs_one]; exact_mod_cast le_max_left 1 _
          · simp only [Nat.abs_cast]; exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _)
          · simp only [Nat.abs_cast]; exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _)
        have hup : |unitPartial θ₀ k c (seqSite q n j).1 (seqSite q n j).2| ≤ 4 + 6 * M := by
          fin_cases c <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
            rw [unitPartial_eq]
          · exact (Real.abs_cos_le_one _).trans (by linarith)
          · exact (Real.abs_sin_le_one _).trans (by linarith)
          · calc |-ampA θ₀ k * Real.sin _ + ampB θ₀ k * Real.cos _|
                ≤ |ampA θ₀ k| * |Real.sin _| + |ampB θ₀ k| * |Real.cos _| := by
                  simpa [abs_mul] using
                    abs_add_le (-ampA θ₀ k * Real.sin _) (ampB θ₀ k * Real.cos _)
              _ ≤ M * 1 + M * 1 := add_le_add
                  (mul_le_mul (hθ₀ k).1 (Real.abs_sin_le_one _) (abs_nonneg _) hM)
                  (mul_le_mul (hθ₀ k).2 (Real.abs_cos_le_one _) (abs_nonneg _) hM)
              _ ≤ 4 + 6 * M := by linarith
          · calc |-ampA θ₀ k * Real.sin _ + ampB θ₀ k * Real.cos _|
                ≤ |ampA θ₀ k| * |Real.sin _| + |ampB θ₀ k| * |Real.cos _| := by
                  simpa [abs_mul] using
                    abs_add_le (-ampA θ₀ k * Real.sin _) (ampB θ₀ k * Real.cos _)
              _ ≤ M * 1 + M * 1 := add_le_add
                  (mul_le_mul (hθ₀ k).1 (Real.abs_sin_le_one _) (abs_nonneg _) hM)
                  (mul_le_mul (hθ₀ k).2 (Real.abs_cos_le_one _) (abs_nonneg _) hM)
              _ ≤ 4 + 6 * M := by linarith
        calc |freqFactor (seqSite q n j).1 (seqSite q n j).2 c| *
              |unitPartial θ₀ k c (seqSite q n j).1 (seqSite q n j).2|
            ≤ (max 1 (max (seqSite q n j).1 (seqSite q n j).2) : ℝ) * (4 + 6 * M) :=
              mul_le_mul hff hup (abs_nonneg _) (by positivity)
          _ = (4 + 6 * M) * (max 1 (max (seqSite q n j).1 (seqSite q n j).2) : ℝ) := by ring
      calc |invRateFactor (q n).1 (q n).2 c| *
            |indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω) -
              ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P| *
            |signalPartial θ₀ (k, c) (seqSite q n j).1 (seqSite q n j).2|
          ≤ (|invRateFactor (q n).1 (q n).2 0| + |invRateFactor (q n).1 (q n).2 2| +
              |invRateFactor (q n).1 (q n).2 3|) * 2 *
              ((4 + 6 * M) * (max 1 (max (seqSite q n j).1 (seqSite q n j).2) : ℝ)) := by
            gcongr
        _ = (2 * |invRateFactor (q n).1 (q n).2 0| +
              2 * |invRateFactor (q n).1 (q n).2 2| + 2 * |invRateFactor (q n).1 (q n).2 3|) *
              ((4 + 6 * M) * (max 1 (max (seqSite q n j).1 (seqSite q n j).2) : ℝ)) := by ring
    · simp [Finset.sum_const, Fintype.card_prod]; ring
  have hLp : ∀ n, ∀ j < k n, MemLp (X n j) 2 P := fun n j _ ↦
    MemLp.of_bound (hX_meas n j).aestronglyMeasurable _ (ae_of_all _ fun ω ↦ hX_bd_general n j ω)
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P := fun n ↦ by
    let sub : Finset.range (k n) → ℕ × ℕ := fun j ↦ seqSite q n j.1
    have hsub_inj : Function.Injective sub := fun j₁ j₂ h ↦
      Subtype.ext (seqSite_injOn n j₁.2 j₂.2 h)
    have hind_sub : iIndepFun (fun j : Finset.range (k n) ↦ ε (sub j)) P :=
      hnoise.iIndepFun.precomp hsub_inj
    refine hind_sub.comp (fun j z ↦
        WithLp.toLp 2 fun x : Fin p × Fin 4 ↦
          -(invRateFactor (q n).1 (q n).2 x.2) *
            (indDiff (smoothRate (q n).1 (q n).2) z -
              ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (sub j) ω') ∂P) *
            signalPartial θ₀ x (sub j).1 (sub j).2)
      fun j ↦ measurable_toLp_param fun x ↦
        (((measurable_indDiff _).sub_const _).const_mul _).mul_const _
  have hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P = 0 := fun n j hj ↦ by
    ext x
    let proj : Param p →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj x).comp
        (WithLp.linearEquiv 2 ℝ (Fin p × Fin 4 → ℝ)).toContinuousLinearMap
    have hproj : (∫ ω, X n j ω ∂P) x = ∫ ω, X n j ω x ∂P := by
      simpa [proj] using (proj.integral_comp_comm ((hLp n j hj).integrable one_le_two)).symm
    rw [hproj, PiLp.zero_apply]
    simp only [X, seqScoreTerm]
    rw [integral_mul_const, integral_const_mul]
    have hint : Integrable (fun ω ↦ indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω)) P :=
      Integrable.of_bound
        ((measurable_indDiff _).comp (hnoise.measurable _ _)).aestronglyMeasurable 2
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by
            linarith [abs_indicator_one_le (Set.Ici (smoothRate (q n).1 (q n).2)⁻¹)
                (ε (seqSite q n j) ω),
              abs_indicator_one_le (Set.Iic (-(smoothRate (q n).1 (q n).2)⁻¹))
                (ε (seqSite q n j) ω)]))
    rw [integral_sub hint (integrable_const _)]
    simp [integral_const]
  have hev_one : ∀ᶠ n in atTop, 1 ≤ (q n).1 ∧ 1 ≤ (q n).2 :=
    hq.eventually ((eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ)))
  have hTS_top : Tendsto (fun n ↦ ((q n).1 : ℝ) * (q n).2) atTop atTop :=
    tendsto_mul_atTop_prod'.comp hq
  have hlind : ∀ ε₀ : ℝ, 0 < ε₀ →
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
        ∫ ω in {ω | ε₀ < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂P) atTop (𝓝 0) := fun ε₀ hε₀ ↦ by
    let C_U : ℝ := (4 * p : ℝ) * (2 * (4 + 6 * M))
    have hbound_to_zero : Tendsto (fun n ↦ C_U * (Real.sqrt (((q n).1 : ℝ) * (q n).2))⁻¹)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hTS_top)).const_mul C_U
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_one, hbound_to_zero.eventually (eventually_le_nhds hε₀)] with n ⟨hT, hS⟩ hle
    have h_empty : ∀ j < k n, {ω | ε₀ < ‖X n j ω‖} = ∅ := fun j hj ↦ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hmem := seqSite_mem (n := n) (j := j) hj
      obtain ⟨ht, hs⟩ := Finset.mem_product.mp hmem
      have hβ : 0 < smoothRate (q n).1 (q n).2 := smoothRate_pos hT hS
      have hcoord : ∀ x : Fin p × Fin 4,
          |X n j ω x| ≤ 2 * (4 + 6 * M) * (Real.sqrt (((q n).1 : ℝ) * (q n).2))⁻¹ := fun x ↦ by
        simp only [X, seqScoreTerm, abs_mul, abs_neg]
        have hξ : |indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω) -
            ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P| ≤ 2 := by
          have hmean_bd :
              |∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P| ≤ 1 := by
            rw [← Real.norm_eq_abs]
            calc ‖∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P‖
                ≤ ∫ ω', ‖indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω')‖ ∂P :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
                  refine integral_mono (Integrable.of_bound
                    ((measurable_indDiff _).comp (hnoise.measurable _ _)).norm.aestronglyMeasurable
                    1 (ae_of_all _ fun ω' ↦ by
                      rw [norm_norm, Real.norm_eq_abs]; exact abs_indDiff_le_one hβ _))
                    (integrable_const 1) fun ω' ↦ by
                      rw [Real.norm_eq_abs]; exact abs_indDiff_le_one hβ _
              _ = 1 := by simp [integral_const]
          exact (abs_sub _ _).trans (by linarith [abs_indDiff_le_one hβ (ε (seqSite q n j) ω)])
        calc |invRateFactor (q n).1 (q n).2 x.2| *
              |indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω) -
                ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P| *
              |signalPartial θ₀ x (seqSite q n j).1 (seqSite q n j).2|
            = |invRateFactor (q n).1 (q n).2 x.2 *
                signalPartial θ₀ x (seqSite q n j).1 (seqSite q n j).2| *
              |indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω) -
                ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P| := by
              rw [abs_mul]; ring
          _ ≤ ((Real.sqrt (((q n).1 : ℝ) * (q n).2))⁻¹ * (4 + 6 * M)) * 2 :=
              mul_le_mul (abs_invRateFactor_mul_signalPartial_le hM hθ₀ hT hS ht hs x)
                hξ (abs_nonneg _) (by positivity)
          _ = 2 * (4 + 6 * M) * (Real.sqrt (((q n).1 : ℝ) * (q n).2))⁻¹ := by ring
      have hnorm : ‖X n j ω‖ ≤ C_U * (Real.sqrt (((q n).1 : ℝ) * (q n).2))⁻¹ := by
        refine (norm_param_le_sum_abs (X n j ω)).trans ?_
        refine (Finset.sum_le_sum (g := fun _ : Fin p × Fin 4 ↦
            2 * (4 + 6 * M) * (Real.sqrt (((q n).1 : ℝ) * (q n).2))⁻¹)
          fun x _ ↦ hcoord x).trans_eq ?_
        simp [Finset.sum_const, Fintype.card_prod, C_U]; ring
      exact hnorm.trans hle
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [h_empty j (Finset.mem_range.mp hj), setIntegral_empty]
  have hcov : ∀ a b : Fin p × Fin 4,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω a * X n j ω b ∂P)
        atTop (𝓝 (infoMatrix θ₀ a b)) := fun a b ↦ by
    have hvar : Tendsto (fun n ↦ ∫ ω, (indDiff (smoothRate (q n).1 (q n).2) (ε (1, 1) ω) -
        ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (1, 1) ω') ∂P) ^ 2 ∂P)
        atTop (𝓝 1) := by
      refine tendsto_indDiff_var_one hnoise ?_ ?_
      · filter_upwards [hev_one] with n ⟨hT, hS⟩; exact smoothRate_pos hT hS
      · exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)).comp
          tendsto_mul_atTop_prod').comp hq
    have havg : Tendsto (fun n ↦ (((q n).1 * (q n).2 : ℝ)⁻¹) *
        ∑ t ∈ Finset.Icc 1 (q n).1, ∑ s ∈ Finset.Icc 1 (q n).2,
          (wScale (q n).1 (q n).2 t s a.2 * wScale (q n).1 (q n).2 t s b.2) *
            (unitPartial θ₀ a.1 a.2 t s * unitPartial θ₀ b.1 b.2 t s))
        atTop (𝓝 (infoMatrix θ₀ a b)) :=
      (tendsto_avg_wScale_unitPartial hK hid a b).comp hq
    refine (by simpa using hvar.mul havg :
      Tendsto (fun n ↦
        (∫ ω, (indDiff (smoothRate (q n).1 (q n).2) (ε (1, 1) ω) -
          ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (1, 1) ω') ∂P) ^ 2 ∂P) *
        ((((q n).1 * (q n).2 : ℝ)⁻¹) *
          ∑ t ∈ Finset.Icc 1 (q n).1, ∑ s ∈ Finset.Icc 1 (q n).2,
            (wScale (q n).1 (q n).2 t s a.2 * wScale (q n).1 (q n).2 t s b.2) *
              (unitPartial θ₀ a.1 a.2 t s * unitPartial θ₀ b.1 b.2 t s)))
        atTop (𝓝 (infoMatrix θ₀ a b))).congr' ?_
    filter_upwards [hev_one] with n ⟨hT, hS⟩
    have hTS_nonneg : (0 : ℝ) ≤ ((q n).1 : ℝ) * (q n).2 := by positivity
    let I : Finset (ℕ × ℕ) := Finset.Icc 1 (q n).1 ×ˢ Finset.Icc 1 (q n).2
    have h_ident : ∀ u : ℕ × ℕ,
        ∫ ω, (indDiff (smoothRate (q n).1 (q n).2) (ε u ω) -
          ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε u ω') ∂P) ^ 2 ∂P =
        ∫ ω, (indDiff (smoothRate (q n).1 (q n).2) (ε (1, 1) ω) -
          ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (1, 1) ω') ∂P) ^ 2 ∂P := fun u ↦ by
      have hm_eq : ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε u ω') ∂P =
          ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (1, 1) ω') ∂P := by
        rw [← MeasureTheory.integral_map (hnoise.measurable u.1 u.2).aemeasurable
            (measurable_indDiff _).aestronglyMeasurable,
          ← MeasureTheory.integral_map (hnoise.measurable 1 1).aemeasurable
            (measurable_indDiff _).aestronglyMeasurable,
          (hnoise.identDistrib u.1 u.2).map_eq]
      rw [hm_eq]
      have hmeas_sq : Measurable (fun z : ℝ ↦ (indDiff (smoothRate (q n).1 (q n).2) z -
          ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (1, 1) ω') ∂P) ^ 2) :=
        ((measurable_indDiff _).sub_const _).pow_const 2
      rw [← MeasureTheory.integral_map (hnoise.measurable u.1 u.2).aemeasurable
          hmeas_sq.aestronglyMeasurable,
        ← MeasureTheory.integral_map (hnoise.measurable 1 1).aemeasurable
          hmeas_sq.aestronglyMeasurable,
        (hnoise.identDistrib u.1 u.2).map_eq]
    have hsum_I : ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω a * X n j ω b ∂P =
        ∑ u ∈ I,
          (invRateFactor (q n).1 (q n).2 a.2 * signalPartial θ₀ a u.1 u.2) *
          (invRateFactor (q n).1 (q n).2 b.2 * signalPartial θ₀ b u.1 u.2) *
          ∫ ω, (indDiff (smoothRate (q n).1 (q n).2) (ε u ω) -
            ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε u ω') ∂P) ^ 2 ∂P := by
      refine Finset.sum_bij (fun j _ ↦ seqSite q n j)
        (fun j hj ↦ seqSite_mem (Finset.mem_range.mp hj))
        (fun j₁ hj₁ j₂ hj₂ h ↦ seqSite_injOn n hj₁ hj₂ h) ?_ fun j _ ↦ ?_
      · intro u hu
        refine ⟨(I.equivFin ⟨u, hu⟩).1, Finset.mem_range.mpr (I.equivFin ⟨u, hu⟩).2, ?_⟩
        dsimp only [seqSite]
        split_ifs with hlt
        · exact congrArg Subtype.val (I.equivFin.symm_apply_apply ⟨u, hu⟩)
        · exact absurd (I.equivFin ⟨u, hu⟩).2 hlt
      · simp only [X, seqScoreTerm]
        have hrew : (fun ω ↦
            (-(invRateFactor (q n).1 (q n).2 a.2) *
              (indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω) -
                ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P) *
              signalPartial θ₀ a (seqSite q n j).1 (seqSite q n j).2) *
            (-(invRateFactor (q n).1 (q n).2 b.2) *
              (indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω) -
                ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P) *
              signalPartial θ₀ b (seqSite q n j).1 (seqSite q n j).2)) =
            fun ω ↦ ((invRateFactor (q n).1 (q n).2 a.2 *
                signalPartial θ₀ a (seqSite q n j).1 (seqSite q n j).2) *
              (invRateFactor (q n).1 (q n).2 b.2 *
                signalPartial θ₀ b (seqSite q n j).1 (seqSite q n j).2)) *
              (indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω) -
                ∫ ω', indDiff (smoothRate (q n).1 (q n).2) (ε (seqSite q n j) ω') ∂P) ^ 2 :=
          funext fun _ ↦ by ring
        rw [hrew, integral_const_mul]
    rw [hsum_I]
    simp_rw [h_ident, invRateFactor_mul_signalPartial_eq θ₀ hT hS]
    rw [Finset.sum_product]
    have hsq_sqrt : (Real.sqrt (((q n).1 : ℝ) * (q n).2))⁻¹ *
        (Real.sqrt (((q n).1 : ℝ) * (q n).2))⁻¹ = (((q n).1 * (q n).2 : ℝ)⁻¹) := by
      rw [← mul_inv, Real.mul_self_sqrt hTS_nonneg]
    simp_rw [Finset.mul_sum]
    congr 1; ext t; congr 1; ext s
    rw [← hsq_sqrt]
    ring
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (posSemidef_infoMatrix θ₀) hLp hindep hmean hlind hcov hZ
  have hcongr : (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) =
      fun n ω ↦ indicatorScore ε (q n).1 (q n).2 ω θ₀ -
        ∫ ω', indicatorScore ε (q n).1 (q n).2 ω' θ₀ ∂P := by
    ext n ω i
    exact congr_arg (fun v : Param p ↦ v i) (sum_seqScoreTerm_eq hnoise θ₀ q n ω)
  rwa [hcongr] at hclt

/-- Joint asymptotic normality of the rescaled smoothed score
$(TS)\, D_{T,S}^{-1} \nabla Q^*_{T,S}(\theta_0) \xrightarrow{d}
\mathcal{N}_{4p}(0, \Sigma(\theta_0))$
as $\min\{T, S\} \to \infty$ (`appendix.tex` L238–264, Theorems 2 and 4). -/
theorem tendstoInDistribution_rescaledSmoothScore
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set ℝ} {θ₀ : Param p} (hK : IsInteriorParam K θ₀)
    (hid : IsIdentifiableMultiParam θ₀)
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → Param p} (hZ : HasLaw Z (multivariateGaussian 0 (infoMatrix θ₀)) P') :
    TendstoInDistribution
      (fun q : ℕ × ℕ ↦ fun ω ↦ rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀)
      (atTop ×ˢ atTop) Z (fun _ ↦ P) P' := by
  have hY_meas : ∀ q : ℕ × ℕ,
      AEMeasurable (fun ω ↦ rescaledSmoothScore (observedSignal θ₀ ε) q.1 q.2 ω θ₀) P := fun q ↦
    (measurable_rescaledSmoothScore
      (fun t s ↦ measurable_const.add (hnoise.measurable t s)) q.1 q.2 θ₀).aemeasurable
  rw [MeasureTheory.tendstoInDistribution_iff_forall_seq_tendsto hY_meas hZ.aemeasurable]
  intro q hq
  let X : ℕ → Ω → Param p := fun n ω ↦
    indicatorScore ε (q n).1 (q n).2 ω θ₀ -
      ∫ ω', indicatorScore ε (q n).1 (q n).2 ω' θ₀ ∂P
  have hX_clt : TendstoInDistribution X atTop Z (fun _ ↦ P) P' :=
    tendstoInDistribution_seq_indicatorScore hK hid hnoise hZ hq
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt
    (fun n ↦ hY_meas (q n)) fun ε₀ hε₀ ↦ ?_
  have hmean_tend : Tendsto (fun n ↦ ‖∫ ω', indicatorScore ε (q n).1 (q n).2 ω' θ₀ ∂P‖)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((tendsto_expectation_indicatorScore hnoise).comp hq)
  have hdiff_tend : Tendsto (fun n ↦ P.real {ω | ε₀ / 2 ≤
      ‖rescaledSmoothScore (observedSignal θ₀ ε) (q n).1 (q n).2 ω θ₀ -
        indicatorScore ε (q n).1 (q n).2 ω θ₀‖}) atTop (𝓝 0) :=
    (tendsto_measureReal_rescaledSmoothScore_sub_indicatorScore hnoise (half_pos hε₀)).comp hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hmean_tend.eventually (eventually_le_nhds (half_pos hε₀))] with n hmean_le
  refine measureReal_mono (h₂ := measure_ne_top P _) fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, dist_eq_norm] at hω ⊢
  have htri : ‖rescaledSmoothScore (observedSignal θ₀ ε) (q n).1 (q n).2 ω θ₀ - X n ω‖ ≤
      ‖rescaledSmoothScore (observedSignal θ₀ ε) (q n).1 (q n).2 ω θ₀ -
        indicatorScore ε (q n).1 (q n).2 ω θ₀‖ +
      ‖∫ ω', indicatorScore ε (q n).1 (q n).2 ω' θ₀ ∂P‖ := by
    have hrew : rescaledSmoothScore (observedSignal θ₀ ε) (q n).1 (q n).2 ω θ₀ - X n ω =
        (rescaledSmoothScore (observedSignal θ₀ ε) (q n).1 (q n).2 ω θ₀ -
          indicatorScore ε (q n).1 (q n).2 ω θ₀) +
        ∫ ω', indicatorScore ε (q n).1 (q n).2 ω' θ₀ ∂P := by
      dsimp only [X]; abel
    rw [hrew]
    exact norm_add_le _ _
  linarith

end Papers.arxiv_2301_03229

end
