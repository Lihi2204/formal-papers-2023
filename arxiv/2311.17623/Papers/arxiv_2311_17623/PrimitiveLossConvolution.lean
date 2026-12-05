module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ConvergenceRates
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.ShiftCriterion
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.LeftRightLim
import Papers.arxiv_2311_17623.Examples
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Convolution Identities, Moment-Free Criteria, and Section 5.1 Integral Equations

This module complements Sections 1 and 5 of Ferger (`arXiv:2311.17623v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lebesgue-density convolution identities (`(54)`–`(55)`, `supremal.tex` lines 699–711)**:
   when `Q` has Lebesgue density `f ≥ 0` a.e., `D^+ M(m + x) = (φ ⋆ f)(m + x)` in
   `MeasureTheory.convolution`, and when `φ'` is bounded and `f` is Lebesgue-integrable,
   `d/dx D^+ M(m + x) = (φ' ⋆ f)(m + x)`.
2. **Sharp strict-convexity and uniqueness repair (`supremal.tex` lines 631 and 655)**:
   the source claim that `φ(u) < 0` for `u < 0` and `φ(u) > 0` for `u > 0` makes `v_φ` strictly
   convex and the minimizer `m` unique is false (counterexample in
   `ErrataCounterexamples.lean`); the sharp sufficient condition is strict monotonicity
   `StrictMono φ`, proved in `strictConvexOn_primitiveLoss_of_strictMono` and
   `unique_argmin_primitiveLoss_of_strictMono`.
3. **Remark `\label{sex}` (`supremal.tex` lines 165–185)**: relationship between `(3)`
   (`∀ t, Integrable (fun x ↦ h x t) Q`) and `(2)` (`HasIntegrableOneSidedDerivs Q h`),
   agreement of `argminSet (criterionFun Q h t₀)` with `argminSet (fun t ↦ ∫ x, h x t ∂Q)`,
   and the `h(x, t) = |t - x|^p` (`1 ≤ p`) example including the `p = 1` Cauchy distribution
   where `(3)` fails while `(2)` and `shiftCriterion` still exist with unique median `x₀`.
4. **Section 5.1 integral equations and boundedness (`supremal.tex` lines 625–645)**: under
   `Continuous φ` and `StrictMono φ`, unique population and empirical minimizers characterized by
   `∫ s, φ (t - s) ∂Q = 0` and `∫ s, φ (t - s) ∂(empiricalMeasure ...) = 0`, together with
   `HasBoundedRightDeriv` for bounded `φ` or `StrictMono φ` on bounded data/support `[A, B]`.

## Main declarations

* `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_withDensity_eq_convolution`
* `Papers.arxiv_2311_17623.hasDerivAt_rightDeriv_shiftCriterion_withDensity`
* `Papers.arxiv_2311_17623.strictConvexOn_primitiveLoss_of_strictMono`
* `Papers.arxiv_2311_17623.unique_argmin_primitiveLoss_of_strictMono`
* `Papers.arxiv_2311_17623.hasIntegrableOneSidedDerivs_of_integrable`
* `Papers.arxiv_2311_17623.criterionFun_eq_integral_sub`
* `Papers.arxiv_2311_17623.argminSet_criterionFun_eq_argminSet_integral`
* `Papers.arxiv_2311_17623.integrable_abs_sub_rpow_iff`
* `Papers.arxiv_2311_17623.hasIntegrableOneSidedDerivs_abs_sub_rpow`
* `Papers.arxiv_2311_17623.cauchyMeasure_abs_sub_remark_sex`
* `Papers.arxiv_2311_17623.mem_argminSet_shiftCriterion_primitiveLoss_iff`
* `Papers.arxiv_2311_17623.unique_minimizer_and_integral_eq_zero_of_mem_argminSet`
* `Papers.arxiv_2311_17623.unique_empirical_minimizer_and_integral_eq_zero`
* `Papers.arxiv_2311_17623.hasBoundedRightDeriv_primitiveLoss_of_bdd`
* `Papers.arxiv_2311_17623.hasBoundedRightDeriv_primitiveLoss_of_strictMono_of_ae_mem_Icc`

## Source correspondence

* `supremal.tex`, Section 1, lines 165–185 (`(2)`, `(3)`).
* `supremal.tex`, Section 5, lines 625–656 and 699–711 (`(54)`–`(55)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Lebesgue-density convolution formulas `(54)`–`(55)` -/

section DensityConvolution

/-- **Equation `(54)` via `MeasureTheory.convolution`** (`supremal.tex` lines 699–706): when `Q`
has Lebesgue density `f ≥ 0` a.e. and `φ` is monotone and right-continuous,
`D^+ M(m + x) = (φ ⋆ f)(m + x)`. -/
theorem rightDeriv_shiftCriterion_withDensity_eq_convolution
    {Q : Measure ℝ} {f : ℝ → ℝ}
    (hQ : Q = volume.withDensity (fun s ↦ ENNReal.ofReal (f s)))
    (hf_meas : AEMeasurable f volume) (hf_nonneg : 0 ≤ᵐ[volume] f)
    {φ : ℝ → ℝ} (hφ_mono : Monotone φ)
    (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    (m x : ℝ) :
    rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) =
      MeasureTheory.convolution φ f (ContinuousLinearMap.mul ℝ ℝ) volume (m + x) := by
  have hcomp : (fun s ↦ ENNReal.ofReal (f s)) = ENNReal.ofReal ∘ f := rfl
  rw [rightDeriv_shiftCriterion_primitiveLoss_eq_integral hφ_mono hφ_rc hint m x, hQ, hcomp,
    integral_withDensity_eq_integral_toReal_smul₀
      (ENNReal.measurable_ofReal.comp_aemeasurable hf_meas)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun s ↦ φ (m + x - s)),
    MeasureTheory.convolution_mul_swap]
  refine integral_congr_ae ?_
  filter_upwards [hf_nonneg] with s hs
  rw [Function.comp_apply, ENNReal.toReal_ofReal hs, smul_eq_mul, mul_comm]

/-- **Equation `(55)` via `MeasureTheory.convolution`** (`supremal.tex` lines 708–711): when `Q`
has integrable Lebesgue density `f ≥ 0` a.e. and `φ` is monotone and differentiable with bounded
derivative `|φ'(u)| ≤ C`, `x ↦ D^+ M(m + x)` has derivative `(φ' ⋆ f)(m + x₀)` at `x₀`. -/
theorem hasDerivAt_rightDeriv_shiftCriterion_withDensity
    {Q : Measure ℝ} {f : ℝ → ℝ}
    (hQ : Q = volume.withDensity (fun s ↦ ENNReal.ofReal (f s)))
    (hf_int : Integrable f volume) (hf_nonneg : 0 ≤ᵐ[volume] f)
    {φ : ℝ → ℝ} (hφ_mono : Monotone φ) (hφ_diff : Differentiable ℝ φ)
    {C : ℝ} (hC : ∀ u : ℝ, |deriv φ u| ≤ C)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    (m x₀ : ℝ) :
    HasDerivAt (fun x ↦ rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x))
      (MeasureTheory.convolution (deriv φ) f (ContinuousLinearMap.mul ℝ ℝ) volume (m + x₀))
      x₀ := by
  have hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u :=
    fun u ↦ hφ_diff.continuous.continuousAt.continuousWithinAt
  have heq_fn : (fun x ↦ rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x)) =
      fun x ↦ ∫ s, φ (m + x - s) * f s ∂volume :=
    funext fun x ↦ by
      rw [rightDeriv_shiftCriterion_withDensity_eq_convolution hQ hf_int.aemeasurable hf_nonneg
        hφ_mono hφ_rc hint m x, MeasureTheory.convolution_mul_swap]
  have hrhs_eq :
      MeasureTheory.convolution (deriv φ) f (ContinuousLinearMap.mul ℝ ℝ) volume (m + x₀) =
        ∫ s, deriv φ (m + x₀ - s) * f s ∂volume :=
    MeasureTheory.convolution_mul_swap
  rw [heq_fn, hrhs_eq]
  have hint_Q : Integrable (fun s ↦ φ (m + x₀ - s)) Q := by
    have hpt : (fun s ↦ rightDeriv (fun u ↦ primitiveLoss φ (u - s)) (m + x₀)) =
        fun s ↦ φ (m + x₀ - s) := funext fun s ↦
      rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt hφ_mono (hφ_rc (m + x₀ - s))
    exact hpt ▸ (hint (m + x₀)).1
  have hint_x₀ : Integrable (fun s ↦ φ (m + x₀ - s) * f s) volume := by
    have hcomp : (fun s ↦ ENNReal.ofReal (f s)) = ENNReal.ofReal ∘ f := rfl
    rw [hQ, hcomp, integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_Q
    refine hint_Q.congr ?_
    filter_upwards [hf_nonneg] with s hs
    rw [Function.comp_apply, ENNReal.toReal_ofReal hs, smul_eq_mul, mul_comm]
  have hmeas_F : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ φ (m + x - s) * f s) volume :=
    fun x ↦
      (hφ_diff.continuous.measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf_int.aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun s ↦ deriv φ (m + x₀ - s) * f s) volume :=
    ((measurable_deriv φ).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf_int.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s ↦ φ (m + x - s) * f s) (F' := fun x s ↦ deriv φ (m + x - s) * f s)
    (Metric.ball_mem_nhds x₀ zero_lt_one) (Eventually.of_forall hmeas_F) hint_x₀ hmeas_F'
    (Eventually.of_forall fun s x _ ↦ ?_) (hf_int.norm.const_mul (max C 0))
    (Eventually.of_forall fun s x _ ↦ ?_)).2
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC (m + x - s)).trans (le_max_left C 0)) (norm_nonneg _)
  · have hlin : HasDerivAt (fun y : ℝ ↦ m + y - s) 1 x := by
      simpa using ((hasDerivAt_id' x).const_add m).sub_const s
    have hcomp : HasDerivAt (fun y : ℝ ↦ φ (m + y - s)) (deriv φ (m + x - s)) x := by
      simpa only [Function.comp_def, mul_one] using
        (hφ_diff (m + x - s)).hasDerivAt.comp x hlin
    exact hcomp.mul_const (f s)

end DensityConvolution

/-! ### 2. Sharp strict-convexity and uniqueness repair (`supremal.tex` lines 631, 655) -/

section StrictMonotonicityRepair

/-- **Sharp strict-convexity repair** (`supremal.tex`, Section 5, lines 631 and 655): if `φ` is
strictly monotone on `ℝ`, then its primitive loss `v_φ(u) = ∫_0^u φ(s) ds` is strictly convex on
`ℝ`. -/
theorem strictConvexOn_primitiveLoss_of_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    StrictConvexOn ℝ univ (primitiveLoss φ) := by
  refine strictConvexOn_iff_slope_strict_mono_adjacent.mpr
    ⟨convex_univ, fun x y z _ _ hxy hyz ↦ ?_⟩
  have hmono : Monotone φ := hφ.monotone
  have hxy_sub : primitiveLoss φ y - primitiveLoss φ x = ∫ s in x..y, φ s := by
    simp only [primitiveLoss_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := x) (c := y) hmono.intervalIntegrable hmono.intervalIntegrable]
  have hyz_sub : primitiveLoss φ z - primitiveLoss φ y = ∫ s in y..z, φ s := by
    simp only [primitiveLoss_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := y) (c := z) hmono.intervalIntegrable hmono.intervalIntegrable]
  have hlt_left : (primitiveLoss φ y - primitiveLoss φ x) / (y - x) < φ y := by
    rw [hxy_sub, div_lt_iff₀ (sub_pos.mpr hxy)]
    set m₁ : ℝ := (x + y) / 2
    have hxm₁ : x ≤ m₁ := by dsimp [m₁]; linarith
    have hm₁y : m₁ < y := by dsimp [m₁]; linarith
    have hsplit : ∫ s in x..y, φ s = (∫ s in x..m₁, φ s) + ∫ s in m₁..y, φ s :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := x) (b := m₁) (c := y) hmono.intervalIntegrable hmono.intervalIntegrable).symm
    have h1 : ∫ s in x..m₁, φ s ≤ (m₁ - x) * φ m₁ := by
      have hi : ∫ s in x..m₁, φ s ≤ ∫ _ in x..m₁, φ m₁ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hxm₁ hmono.intervalIntegrable
          (intervalIntegrable_const (μ := volume) (c := φ m₁)) fun s hs ↦ hmono hs.2.le
      have hc : (∫ _ in x..m₁, φ m₁) = (m₁ - x) * φ m₁ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith
    have h2 : ∫ s in m₁..y, φ s ≤ (y - m₁) * φ y := by
      have hi : ∫ s in m₁..y, φ s ≤ ∫ _ in m₁..y, φ y :=
        intervalIntegral.integral_mono_on_of_le_Ioo hm₁y.le hmono.intervalIntegrable
          (intervalIntegrable_const (μ := volume) (c := φ y)) fun s hs ↦ hmono hs.2.le
      have hc : (∫ _ in m₁..y, φ y) = (y - m₁) * φ y := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith
    have hm₁_pos : 0 < m₁ - x := by dsimp [m₁]; linarith
    have hstrict1 : (m₁ - x) * φ m₁ < (m₁ - x) * φ y :=
      mul_lt_mul_of_pos_left (hφ hm₁y) hm₁_pos
    linarith
  have hlt_right : φ y < (primitiveLoss φ z - primitiveLoss φ y) / (z - y) := by
    rw [hyz_sub, lt_div_iff₀ (sub_pos.mpr hyz)]
    set m₂ : ℝ := (y + z) / 2
    have hym₂ : y < m₂ := by dsimp [m₂]; linarith
    have hm₂z : m₂ ≤ z := by dsimp [m₂]; linarith
    have hsplit : ∫ s in y..z, φ s = (∫ s in y..m₂, φ s) + ∫ s in m₂..z, φ s :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := y) (b := m₂) (c := z) hmono.intervalIntegrable hmono.intervalIntegrable).symm
    have h1 : (m₂ - y) * φ y ≤ ∫ s in y..m₂, φ s := by
      have hi : ∫ _ in y..m₂, φ y ≤ ∫ s in y..m₂, φ s :=
        intervalIntegral.integral_mono_on_of_le_Ioo hym₂.le
          (intervalIntegrable_const (μ := volume) (c := φ y))
          hmono.intervalIntegrable fun s hs ↦ hmono hs.1.le
      have hc : (∫ _ in y..m₂, φ y) = (m₂ - y) * φ y := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith
    have h2 : (z - m₂) * φ m₂ ≤ ∫ s in m₂..z, φ s := by
      have hi : ∫ _ in m₂..z, φ m₂ ≤ ∫ s in m₂..z, φ s :=
        intervalIntegral.integral_mono_on_of_le_Ioo hm₂z
          (intervalIntegrable_const (μ := volume) (c := φ m₂))
          hmono.intervalIntegrable fun s hs ↦ hmono hs.1.le
      have hc : (∫ _ in m₂..z, φ m₂) = (z - m₂) * φ m₂ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith
    have hm₂_pos : 0 < z - m₂ := by dsimp [m₂]; linarith
    have hstrict2 : (z - m₂) * φ y < (z - m₂) * φ m₂ :=
      mul_lt_mul_of_pos_left (hφ hym₂) hm₂_pos
    linarith
  exact hlt_left.trans hlt_right

/-- **Sharp uniqueness repair** (`supremal.tex`, Section 5, lines 631 and 655): when `φ` is
strictly monotone on `ℝ` and `argminSet (shiftCriterion Q (primitiveLoss φ))` is nonempty, the
population minimizer is unique. -/
theorem unique_argmin_primitiveLoss_of_strictMono
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    (hne : (argminSet (shiftCriterion Q (primitiveLoss φ))).Nonempty) :
    ∃! m : ℝ, m ∈ argminSet (shiftCriterion Q (primitiveLoss φ)) :=
  unique_argmin_of_strictConvex (strictConvexOn_primitiveLoss_of_strictMono hφ) hint hne

end StrictMonotonicityRepair

/-! ### 3. Remark `\label{sex}`: moments `(3)`, one-sided derivatives `(2)`, and `|t - x|^p` -/

section RemarkSex

/-- **Condition `(3)` implies `(2)`** (Ferger `arXiv:2311.17623v1`, Section 1, Remark `\label{sex}`
and Ferger (2021) Lemma 2.2): if `h(·, t)` is measurable and convex in `t` and `(3)` holds
(`∀ t, Integrable (fun x ↦ h x t) Q`), then `HasIntegrableOneSidedDerivs Q h` holds. -/
theorem hasIntegrableOneSidedDerivs_of_integrable
    {S : Type*} [MeasurableSpace S] {Q : Measure S} {h : S → ℝ → ℝ}
    (hmeas : ∀ t, Measurable (fun x ↦ h x t)) (hcvx : ∀ x, ConvexOn ℝ univ (h x))
    (hint : ∀ t : ℝ, Integrable (fun x ↦ h x t) Q) :
    HasIntegrableOneSidedDerivs Q h := by
  intro t
  have hrd_meas : AEStronglyMeasurable (fun x ↦ rightDeriv (h x) t) Q :=
    (measurable_rightDeriv hmeas hcvx t).aestronglyMeasurable
  have hld_meas : AEStronglyMeasurable (fun x ↦ leftDeriv (h x) t) Q :=
    (measurable_leftDeriv hmeas hcvx t).aestronglyMeasurable
  have hrd_bound : ∀ x : S,
      ‖rightDeriv (h x) t‖ ≤ |h x t - h x (t - 1)| + |h x (t + 1) - h x t| := by
    intro x
    have hlo : h x t - h x (t - 1) ≤ rightDeriv (h x) t := by
      have hs := slope_le_leftDeriv (hcvx x) (by linarith : t - 1 < t)
      rw [slope_def_field, show t - (t - 1) = 1 by ring, div_one] at hs
      exact hs.trans (leftDeriv_le_rightDeriv (hcvx x) t)
    have hhi : rightDeriv (h x) t ≤ h x (t + 1) - h x t := by
      have hs := rightDeriv_le_slope (hcvx x) (by linarith : t < t + 1)
      rwa [slope_def_field, show t + 1 - t = 1 by ring, div_one] at hs
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (h x t - h x (t - 1)), abs_nonneg (h x (t + 1) - h x t)]
    · linarith [le_abs_self (h x (t + 1) - h x t), abs_nonneg (h x t - h x (t - 1))]
  have hld_bound : ∀ x : S,
      ‖leftDeriv (h x) t‖ ≤ |h x t - h x (t - 1)| + |h x (t + 1) - h x t| := by
    intro x
    have hlo : h x t - h x (t - 1) ≤ leftDeriv (h x) t := by
      have hs := slope_le_leftDeriv (hcvx x) (by linarith : t - 1 < t)
      rwa [slope_def_field, show t - (t - 1) = 1 by ring, div_one] at hs
    have hhi : leftDeriv (h x) t ≤ h x (t + 1) - h x t := by
      have hs := rightDeriv_le_slope (hcvx x) (by linarith : t < t + 1)
      rw [slope_def_field, show t + 1 - t = 1 by ring, div_one] at hs
      exact (leftDeriv_le_rightDeriv (hcvx x) t).trans hs
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (h x t - h x (t - 1)), abs_nonneg (h x (t + 1) - h x t)]
    · linarith [le_abs_self (h x (t + 1) - h x t), abs_nonneg (h x t - h x (t - 1))]
  have hdom : Integrable (fun x ↦ |h x t - h x (t - 1)| + |h x (t + 1) - h x t|) Q :=
    (((hint t).sub (hint (t - 1))).abs).add (((hint (t + 1)).sub (hint t)).abs)
  exact ⟨hdom.mono' hrd_meas (Eventually.of_forall hrd_bound),
    hdom.mono' hld_meas (Eventually.of_forall hld_bound)⟩

/-- When `(3)` holds (`∀ t, Integrable (fun x ↦ h x t) Q`), `criterionFun Q h t₀ t` equals
`M₀ t - M₀ t₀` where `M₀ t = ∫ x, h x t ∂Q` (`supremal.tex` lines 173–176). -/
theorem criterionFun_eq_integral_sub
    {S : Type*} [MeasurableSpace S] {Q : Measure S} {h : S → ℝ → ℝ}
    (hint : ∀ t : ℝ, Integrable (fun x ↦ h x t) Q) (t₀ t : ℝ) :
    criterionFun Q h t₀ t = (∫ x, h x t ∂Q) - ∫ x, h x t₀ ∂Q := by
  rw [criterionFun_def, integral_sub (hint t) (hint t₀)]

/-- Under `(3)`, `criterionFun Q h t₀` and `M₀ t = ∫ x, h x t ∂Q` share the exact same minimizer
set (`supremal.tex` lines 173–176). -/
theorem argminSet_criterionFun_eq_argminSet_integral
    {S : Type*} [MeasurableSpace S] {Q : Measure S} {h : S → ℝ → ℝ}
    (hint : ∀ t : ℝ, Integrable (fun x ↦ h x t) Q) (t₀ : ℝ) :
    argminSet (criterionFun Q h t₀) = argminSet (fun t ↦ ∫ x, h x t ∂Q) := by
  ext m
  simp only [mem_argminSet_iff, criterionFun_eq_integral_sub hint t₀]
  exact ⟨fun hm t ↦ by linarith [hm t], fun hm t ↦ by linarith [hm t]⟩

private lemma convexOn_abs_sub_rpow (x : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun t : ℝ ↦ |t - x| ^ p) := by
  refine ⟨convex_univ, fun s _ u _ a b ha hb hab ↦ ?_⟩
  have h1 : |a * s + b * u - x| ≤ a * |s - x| + b * |u - x| := by
    have hsplit : a * s + b * u - x = a * (s - x) + b * (u - x) := by
      have hx : a * x + b * x = x := by linear_combination x * hab
      linarith
    rw [hsplit]
    calc |a * (s - x) + b * (u - x)|
        ≤ |a * (s - x)| + |b * (u - x)| := abs_add_le _ _
      _ = a * |s - x| + b * |u - x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmono : |a * s + b * u - x| ^ p ≤ (a * |s - x| + b * |u - x|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have hcvx := (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg (s - x)))
    (mem_Ici.mpr (abs_nonneg (u - x))) ha hb hab
  simp only [smul_eq_mul] at hcvx
  exact hmono.trans hcvx

private lemma integrable_abs_rpow_of_abs_sub_rpow {Q : Measure ℝ} [IsFiniteMeasure Q]
    {p : ℝ} (hp : 0 ≤ p) {t : ℝ} (ht : Integrable (fun x : ℝ ↦ |t - x| ^ p) Q) :
    Integrable (fun x : ℝ ↦ |x| ^ p) Q := by
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |x| ^ p ≤ C * (|t - x| ^ p + 1) := by
    refine ⟨2 ^ p * (1 + |t| ^ p), by positivity, fun x ↦ ?_⟩
    have hx_le : |x| ≤ |t - x| + |t| := by
      have h1 := abs_add_le (-(t - x)) t
      rw [show -(t - x) + t = x by ring, abs_neg] at h1
      exact h1
    have hmax : |t - x| + |t| ≤ 2 * max |t - x| |t| := by
      linarith [le_max_left |t - x| |t|, le_max_right |t - x| |t|]
    have hpow1 : |x| ^ p ≤ (2 * max |t - x| |t|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (hx_le.trans hmax) hp
    have hpow2 : (2 * max |t - x| |t|) ^ p = 2 ^ p * (max |t - x| |t|) ^ p :=
      Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
    have hmax_pow : (max |t - x| |t|) ^ p ≤ |t - x| ^ p + |t| ^ p := by
      rcases le_total |t - x| |t| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    have h1 : |t - x| ^ p + |t| ^ p ≤ (1 + |t| ^ p) * (|t - x| ^ p + 1) := by
      have ht_nn : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      have hx_nn : 0 ≤ |t - x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      nlinarith
    calc |x| ^ p
        ≤ 2 ^ p * (max |t - x| |t|) ^ p := hpow1.trans_eq hpow2
      _ ≤ 2 ^ p * (|t - x| ^ p + |t| ^ p) :=
          mul_le_mul_of_nonneg_left hmax_pow (by positivity)
      _ ≤ 2 ^ p * ((1 + |t| ^ p) * (|t - x| ^ p + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 ^ p * (1 + |t| ^ p)) * (|t - x| ^ p + 1) := by ring
  obtain ⟨C, _, hC_le⟩ := hC
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ p) Q :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp).measurable).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦ C * (|t - x| ^ p + 1)) Q :=
    (ht.add (integrable_const 1)).const_mul C
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact hC_le x

private lemma integrable_abs_sub_rpow_of_integrable_abs_rpow {Q : Measure ℝ} [IsFiniteMeasure Q]
    {p : ℝ} (hp : 0 ≤ p) (hint : Integrable (fun x : ℝ ↦ |x| ^ p) Q) (t : ℝ) :
    Integrable (fun x : ℝ ↦ |t - x| ^ p) Q := by
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |t - x| ^ p ≤ C * (|x| ^ p + 1) := by
    refine ⟨2 ^ p * (1 + |t| ^ p), by positivity, fun x ↦ ?_⟩
    have htx_le : |t - x| ≤ |x| + |t| := by
      have h1 := abs_add_le (-x) t
      rw [show -x + t = t - x by ring, abs_neg] at h1
      exact h1
    have hmax : |x| + |t| ≤ 2 * max |x| |t| := by
      linarith [le_max_left |x| |t|, le_max_right |x| |t|]
    have hpow1 : |t - x| ^ p ≤ (2 * max |x| |t|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (htx_le.trans hmax) hp
    have hpow2 : (2 * max |x| |t|) ^ p = 2 ^ p * (max |x| |t|) ^ p :=
      Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
    have hmax_pow : (max |x| |t|) ^ p ≤ |x| ^ p + |t| ^ p := by
      rcases le_total |x| |t| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    have h1 : |x| ^ p + |t| ^ p ≤ (1 + |t| ^ p) * (|x| ^ p + 1) := by
      have ht_nn : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      have hx_nn : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      nlinarith
    calc |t - x| ^ p
        ≤ 2 ^ p * (max |x| |t|) ^ p := hpow1.trans_eq hpow2
      _ ≤ 2 ^ p * (|x| ^ p + |t| ^ p) :=
          mul_le_mul_of_nonneg_left hmax_pow (by positivity)
      _ ≤ 2 ^ p * ((1 + |t| ^ p) * (|x| ^ p + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 ^ p * (1 + |t| ^ p)) * (|x| ^ p + 1) := by ring
  obtain ⟨C, _, hC_le⟩ := hC
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |t - x| ^ p) Q :=
    (((continuous_abs.comp (continuous_const.sub continuous_id)).rpow_const
      fun _ ↦ Or.inr hp).measurable).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦ C * (|x| ^ p + 1)) Q :=
    (hint.add (integrable_const 1)).const_mul C
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact hC_le x

/-- **Moment equivalence `(3)` for `h(x, t) = |t - x|^p`** (Ferger `arXiv:2311.17623v1`,
Section 1, Remark `\label{sex}`): for a probability measure `Q` on `ℝ` and `p ≥ 0`,
`∀ t, Integrable (fun x ↦ |t - x| ^ p) Q` holds if and only if `∫ |x|^p Q(dx) < ∞`. -/
theorem integrable_abs_sub_rpow_iff {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {p : ℝ} (hp : 0 ≤ p) :
    (∀ t : ℝ, Integrable (fun x : ℝ ↦ |t - x| ^ p) Q) ↔
      Integrable (fun x : ℝ ↦ |x| ^ p) Q :=
  ⟨fun h ↦ by simpa using h 0,
    fun h t ↦ integrable_abs_sub_rpow_of_integrable_abs_rpow hp h t⟩

private lemma rightDeriv_abs_sub_rpow (x t : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    rightDeriv (fun u : ℝ ↦ |u - x| ^ p) t =
      if t < x then -p * |t - x| ^ (p - 1)
      else if x < t then p * |t - x| ^ (p - 1)
      else if p = 1 then 1 else 0 := by
  have hdiff_ne : ∀ u : ℝ, u ≠ x →
      HasDerivAt (fun v : ℝ ↦ |v - x| ^ p)
        ((if u < x then -1 else 1) * p * |u - x| ^ (p - 1)) u := by
    intro u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hid : HasDerivAt (fun v : ℝ ↦ x - v) (-1) u := (hasDerivAt_id' u).const_sub x
      have hpow := (Real.hasDerivAt_rpow_const (x := x - u) (p := p)
        (Or.inl (sub_ne_zero.mpr hlt.ne'))).comp u hid
      have hcongr : (fun v : ℝ ↦ |v - x| ^ p) =ᶠ[𝓝 u] fun v ↦ (x - v) ^ p := by
        filter_upwards [eventually_lt_nhds hlt] with v hv
        rw [abs_of_neg (sub_neg.mpr hv), neg_sub]
      have hite : (if u < x then (-1 : ℝ) else 1) = -1 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      have hderiv_eq : p * (x - u) ^ (p - 1) * -1 =
          (if u < x then -1 else 1) * p * |u - x| ^ (p - 1) := by
        rw [hite, show x - u = |u - x| by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]]
        ring
      exact (hpow.congr_deriv hderiv_eq).congr_of_eventuallyEq hcongr
    · have hid : HasDerivAt (fun v : ℝ ↦ v - x) 1 u := (hasDerivAt_id' u).sub_const x
      have hpow := (Real.hasDerivAt_rpow_const (x := u - x) (p := p)
        (Or.inl (sub_ne_zero.mpr hgt.ne'))).comp u hid
      have hcongr : (fun v : ℝ ↦ |v - x| ^ p) =ᶠ[𝓝 u] fun v ↦ (v - x) ^ p := by
        filter_upwards [eventually_gt_nhds hgt] with v hv
        rw [abs_of_pos (sub_pos.mpr hv)]
      have hite : (if u < x then (-1 : ℝ) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt
      have hderiv_eq : p * (u - x) ^ (p - 1) * 1 =
          (if u < x then -1 else 1) * p * |u - x| ^ (p - 1) := by
        rw [hite, abs_of_pos (sub_pos.mpr hgt)]
        ring_nf
      exact (hpow.congr_deriv hderiv_eq).congr_of_eventuallyEq hcongr
  split_ifs with hlt hgt hp1
  · have hd := hdiff_ne t hlt.ne
    have hite : (if t < x then (-1 : ℝ) else 1) = -1 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    rw [rightDeriv_eq_deriv hd.differentiableAt, hd.deriv, hite]
    ring
  · have hd := hdiff_ne t hgt.ne'
    have hite : (if t < x then (-1 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt
    rw [rightDeriv_eq_deriv hd.differentiableAt, hd.deriv, hite]
    ring
  · subst hp1
    have hxt : t = x := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    subst hxt
    have hd : HasDerivWithinAt (fun u : ℝ ↦ |u - t| ^ (1 : ℝ)) 1 (Ioi t) t := by
      have hid : HasDerivWithinAt (fun u : ℝ ↦ u - t) 1 (Ioi t) t :=
        (hasDerivWithinAt_id t (Ioi t)).sub_const t
      refine hid.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun u hu ↦ ?_) ?_
      · rw [mem_Ioi] at hu
        dsimp only
        rw [Real.rpow_one, abs_of_pos (sub_pos.mpr hu)]
      · simp
    simpa [rightDeriv_def] using hd.derivWithin (uniqueDiffWithinAt_Ioi t)
  · have hxt : t = x := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    subst hxt
    have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hd : HasDerivAt (fun u : ℝ ↦ |u - t| ^ p) 0 t := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun z : ℝ ↦ |z| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun z : ℝ ↦ |z| ^ (p - 1)) 0 :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp)).continuousAt
        have hzero : |(0 : ℝ)| ^ (p - 1) = 0 := by
          rw [abs_zero, Real.zero_rpow (sub_ne_zero.mpr hp_gt.ne')]
        have htend : Tendsto (fun z : ℝ ↦ |z| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
          have h := hcont.tendsto
          rwa [hzero] at h
        exact htend.mono_left nhdsWithin_le_nhds
      have hbound : ∀ z : ℝ, z ≠ 0 → ‖z⁻¹ * (|t + z - t| ^ p - |t - t| ^ p)‖ ≤ |z| ^ (p - 1) := by
        intro z hz
        have hpos : 0 < |z| := abs_pos.mpr hz
        rw [add_sub_cancel_left, sub_self, abs_zero, Real.zero_rpow (by linarith), sub_zero,
          norm_mul, norm_inv, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), inv_mul_eq_div,
          show |z| ^ p / |z| = |z| ^ (p - 1) by
            calc |z| ^ p / |z| = |z| ^ p * |z| ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one, div_eq_mul_inv]
              _ = |z| ^ (p + (-1 : ℝ)) := (Real.rpow_add hpos _ _).symm
              _ = |z| ^ (p - 1) := by ring_nf]
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun z hz ↦ hbound z hz) h0
    rw [rightDeriv_eq_deriv hd.differentiableAt, hd.deriv]

private lemma leftDeriv_abs_sub_rpow (x t : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    leftDeriv (fun u : ℝ ↦ |u - x| ^ p) t =
      if t < x then -p * |t - x| ^ (p - 1)
      else if x < t then p * |t - x| ^ (p - 1)
      else if p = 1 then -1 else 0 := by
  have h2 := leftDeriv_neg_fun (convexOn_abs_sub_rpow (-x) hp) t
  have hfn : (fun u : ℝ ↦ |(-u) - (-x)| ^ p) = fun u : ℝ ↦ |u - x| ^ p := by
    ext u; rw [show (-u) - (-x) = -(u - x) by ring, abs_neg]
  rw [hfn] at h2
  rw [h2, rightDeriv_abs_sub_rpow (-x) (-t) hp]
  rcases lt_trichotomy t x with hlt | rfl | hgt
  · have hlt' : ¬(-t < -x) := by linarith
    have hgt' : -x < -t := by linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt',
      ite_eq_left_iff.mpr fun h ↦ absurd hgt' h,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    rw [show -t - -x = -(t - x) by ring, abs_neg]
    ring
  · simp only [lt_irrefl, ↓reduceIte]
    by_cases hp1 : p = 1
    · simp only [hp1, ↓reduceIte]
    · simp only [hp1, ↓reduceIte, neg_zero]
  · have hlt' : -t < -x := by linarith
    have hnot_lt : ¬(t < x) := hgt.not_gt
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt' h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt,
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    rw [show -t - -x = -(t - x) by ring, abs_neg]
    ring

/-- **Sufficient condition for `(2)` on `h(x, t) = |t - x|^p`** (Ferger `arXiv:2311.17623v1`,
Section 1, Remark `\label{sex}`): for `1 ≤ p` and a probability measure `Q` on `ℝ`, if
`∫ |x|^{p - 1} Q(dx) < ∞` (in particular with **no** moment condition when `p = 1`), then
`HasIntegrableOneSidedDerivs Q (fun x t ↦ |t - x| ^ p)` holds and `criterionFun` exists as a
real-valued convex function. -/
theorem hasIntegrableOneSidedDerivs_abs_sub_rpow {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {p : ℝ} (hp : 1 ≤ p) (hmom : Integrable (fun x : ℝ ↦ |x| ^ (p - 1)) Q) :
    HasIntegrableOneSidedDerivs Q (fun x t ↦ |t - x| ^ p) := by
  intro t
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hdom : Integrable (fun x : ℝ ↦ p * |t - x| ^ (p - 1) + 1) Q :=
    ((integrable_abs_sub_rpow_of_integrable_abs_rpow hp1 hmom t).const_mul p).add
      (integrable_const 1)
  have hmeas_h : ∀ s, Measurable (fun x : ℝ ↦ |s - x| ^ p) := fun s ↦
    ((continuous_abs.comp (continuous_const.sub continuous_id)).rpow_const
      fun _ ↦ Or.inr (by linarith)).measurable
  have hcvx_h : ∀ x : ℝ, ConvexOn ℝ univ (fun s : ℝ ↦ |s - x| ^ p) :=
    fun x ↦ convexOn_abs_sub_rpow x hp
  have hrd_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ rightDeriv (fun u : ℝ ↦ |u - x| ^ p) t) Q :=
    (measurable_rightDeriv hmeas_h hcvx_h t).aestronglyMeasurable
  have hld_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ leftDeriv (fun u : ℝ ↦ |u - x| ^ p) t) Q :=
    (measurable_leftDeriv hmeas_h hcvx_h t).aestronglyMeasurable
  have hrd_bound : ∀ x : ℝ, ‖rightDeriv (fun u : ℝ ↦ |u - x| ^ p) t‖ ≤
      p * |t - x| ^ (p - 1) + 1 := by
    intro x
    rw [rightDeriv_abs_sub_rpow x t hp, Real.norm_eq_abs]
    have hnn : 0 ≤ p * |t - x| ^ (p - 1) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
    split_ifs
    · rw [neg_mul, abs_neg, abs_of_nonneg hnn]; linarith
    · rw [abs_of_nonneg hnn]; linarith
    · rw [abs_one]; linarith
    · rw [abs_zero]; linarith
  have hld_bound : ∀ x : ℝ, ‖leftDeriv (fun u : ℝ ↦ |u - x| ^ p) t‖ ≤
      p * |t - x| ^ (p - 1) + 1 := by
    intro x
    rw [leftDeriv_abs_sub_rpow x t hp, Real.norm_eq_abs]
    have hnn : 0 ≤ p * |t - x| ^ (p - 1) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
    split_ifs
    · rw [neg_mul, abs_neg, abs_of_nonneg hnn]; linarith
    · rw [abs_of_nonneg hnn]; linarith
    · rw [abs_neg, abs_one]; linarith
    · rw [abs_zero]; linarith
  exact ⟨hdom.mono' hrd_meas (Eventually.of_forall hrd_bound),
    hdom.mono' hld_meas (Eventually.of_forall hld_bound)⟩

/-- **Remark `\label{sex}` Cauchy separation (`p = 1`)** (Ferger `arXiv:2311.17623v1`,
Section 1, lines 173–178): for `h(x, t) = |t - x|` and `Q = cauchyMeasure x₀ γ` (`γ ≠ 0`),
condition `(3)` fails for every `t : ℝ`, whereas `(2)` (`HasIntegrableOneSidedDerivs`) holds
unconditionally and `shiftCriterion Q (fun u ↦ |u|)` exists as a real-valued convex function
with unique minimizer `x₀`. -/
theorem cauchyMeasure_abs_sub_remark_sex (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (∀ t : ℝ, ¬ Integrable (fun x : ℝ ↦ |t - x|) (cauchyMeasure x₀ γ)) ∧
      HasIntegrableOneSidedDerivs (cauchyMeasure x₀ γ) (fun x (t : ℝ) ↦ |t - x|) ∧
      ConvexOn ℝ univ (shiftCriterion (cauchyMeasure x₀ γ) (fun u : ℝ ↦ |u|)) ∧
      argminSet (shiftCriterion (cauchyMeasure x₀ γ) (fun u : ℝ ↦ |u|)) = {x₀} := by
  have hnot3 : ∀ t : ℝ, ¬ Integrable (fun x : ℝ ↦ |t - x|) (cauchyMeasure x₀ γ) := by
    intro t hint
    have hint_rpow : Integrable (fun x : ℝ ↦ |t - x| ^ (1 : ℝ)) (cauchyMeasure x₀ γ) := by
      simpa only [Real.rpow_one] using hint
    have hint_abs : Integrable (fun x : ℝ ↦ |x|) (cauchyMeasure x₀ γ) := by
      simpa only [Real.rpow_one] using
        integrable_abs_rpow_of_abs_sub_rpow zero_le_one hint_rpow
    have hint_id : Integrable id (cauchyMeasure x₀ γ) :=
      hint_abs.mono' measurable_id.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, id_eq])
    exact TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hγ hint_id
  have hint2 : HasIntegrableOneSidedDerivs (cauchyMeasure x₀ γ) (fun x t ↦ |t - x|) := by
    have h0 : Integrable (fun x : ℝ ↦ |x| ^ ((1 : ℝ) - 1)) (cauchyMeasure x₀ γ) := by
      simp only [sub_self, Real.rpow_zero]
      exact integrable_const (1 : ℝ)
    simpa only [Real.rpow_one] using hasIntegrableOneSidedDerivs_abs_sub_rpow le_rfl h0
  have hcvx_abs : ConvexOn ℝ univ (fun u : ℝ ↦ |u|) := by
    simpa only [Real.rpow_one, sub_zero] using convexOn_abs_sub_rpow 0 le_rfl
  have hmeas_sub : ∀ t, Measurable (fun x : ℝ ↦ |t - x|) := fun t ↦
    (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hcvx_sub : ∀ x, ConvexOn ℝ univ (fun t : ℝ ↦ |t - x|) := fun x ↦ by
    simpa only [Real.rpow_one] using convexOn_abs_sub_rpow x le_rfl
  have hM_cvx : ConvexOn ℝ univ (shiftCriterion (cauchyMeasure x₀ γ) (fun u : ℝ ↦ |u|)) := by
    have heq : shiftCriterion (cauchyMeasure x₀ γ) (fun u : ℝ ↦ |u|) =
        criterionFun (cauchyMeasure x₀ γ) (fun x t ↦ |t - x|) 0 :=
      funext fun t ↦ by rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
    rw [heq]
    exact convexOn_criterionFun (cauchyMeasure x₀ γ) _ hmeas_sub hcvx_sub hint2 0
  have hrd_eq : ∀ t : ℝ,
      rightDeriv (shiftCriterion (cauchyMeasure x₀ γ) (fun u : ℝ ↦ |u|)) t =
        2 * cdf (cauchyMeasure x₀ γ) t - 1 := by
    intro t
    have hint_shift : HasIntegrableOneSidedDerivs (cauchyMeasure x₀ γ)
        (fun x u ↦ |(u : ℝ) - x|) := hint2
    rw [rightDeriv_shiftCriterion hcvx_abs hint_shift t]
    have hpt : (fun x : ℝ ↦ rightDeriv (fun u : ℝ ↦ |u|) (t - x)) =
        fun x : ℝ ↦ 2 * Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) x - 1 := by
      ext x
      have h2 := rightDeriv_abs_sub_rpow 0 (t - x) le_rfl
      simp only [Real.rpow_one, sub_zero, sub_self, Real.rpow_zero] at h2
      rw [h2]
      simp only [Set.indicator_apply, mem_Iic]
      split_ifs <;> norm_num <;> linarith
    rw [hpt, integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic |>.const_mul 2)
      (integrable_const 1), integral_const_mul, integral_indicator measurableSet_Iic,
      setIntegral_const, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul, cdf_eq_real]
  have huniq : argminSet (shiftCriterion (cauchyMeasure x₀ γ) (fun u : ℝ ↦ |u|)) = {x₀} := by
    ext t
    rw [mem_argminSet_iff_deriv hM_cvx t, mem_singleton_iff]
    have hnoatom : (cauchyMeasure x₀ γ) {t} = 0 := by
      rw [← Measure.continuousAt_cdf_iff]
      have hcdf_fun : (cdf (cauchyMeasure x₀ γ) : ℝ → ℝ) =
          fun z ↦ 1 / 2 + Real.arctan ((z - x₀) / (γ : ℝ)) / Real.pi := funext fun z ↦
        TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ z
      have hcont_fn : Continuous (cdf (cauchyMeasure x₀ γ) : ℝ → ℝ) := by
        rw [hcdf_fun]
        exact continuous_const.add
          ((Real.continuous_arctan.comp
            ((continuous_id.sub continuous_const).div_const _)).div_const _)
      exact hcont_fn.continuousAt
    have hld_eq : leftDeriv (shiftCriterion (cauchyMeasure x₀ γ) (fun u : ℝ ↦ |u|)) t =
        rightDeriv (shiftCriterion (cauchyMeasure x₀ γ) (fun u : ℝ ↦ |u|)) t := by
      rw [leftDeriv_shiftCriterion hcvx_abs hint2 t, rightDeriv_shiftCriterion hcvx_abs hint2 t]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hnoatom] with x hx
      have hx_ne : t ≠ x := Ne.symm hx
      have h1 := leftDeriv_abs_sub_rpow 0 (t - x) le_rfl
      have h2 := rightDeriv_abs_sub_rpow 0 (t - x) le_rfl
      simp only [Real.rpow_one, sub_zero, sub_self, Real.rpow_zero] at h1 h2
      rw [h1, h2]
      split_ifs <;> first | rfl | exact absurd (by linarith : t = x) hx_ne
    rw [hld_eq, hrd_eq t]
    have hcdf_val := TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ t
    constructor
    · rintro ⟨hle, hge⟩
      have hhalf : cdf (cauchyMeasure x₀ γ) t = 1 / 2 := by linarith
      rw [hcdf_val] at hhalf
      have harc0 : Real.arctan ((t - x₀) / (γ : ℝ)) = 0 := by
        have := div_eq_zero_iff.mp
          (show Real.arctan ((t - x₀) / (γ : ℝ)) / Real.pi = 0 by linarith)
        exact this.resolve_right Real.pi_pos.ne'
      have harg0 : (t - x₀) / (γ : ℝ) = 0 :=
        Real.arctan_strictMono.injective (harc0.trans Real.arctan_zero.symm)
      have hγ_pos : (γ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hγ
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp harg0).resolve_right hγ_pos)
    · rintro rfl
      rw [hcdf_val, sub_self, zero_div, Real.arctan_zero, zero_div, add_zero]
      norm_num
  exact ⟨hnot3, hint2, hM_cvx, huniq⟩

end RemarkSex

/-! ### 4. Section 5.1 integral equations and boundedness (`supremal.tex` lines 625–645) -/

section Section51IntegralEquations

/-- **Population first-order integral equation** (`supremal.tex` lines 631–632): when `φ` is
continuous and strictly monotone, `m ∈ argminSet (shiftCriterion Q (primitiveLoss φ))` if and
only if `∫ s, φ (m - s) ∂Q = 0`; and when such an `m` exists, it is the unique minimizer and
unique solution of `∫ s, φ (t - s) ∂Q = 0`. -/
theorem mem_argminSet_shiftCriterion_primitiveLoss_iff
    {Q : Measure ℝ} {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_strict : StrictMono φ)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x))) (m : ℝ) :
    m ∈ argminSet (shiftCriterion Q (primitiveLoss φ)) ↔ ∫ s, φ (m - s) ∂Q = 0 := by
  have hφ_mono : Monotone φ := hφ_strict.monotone
  have hv_cvx : ConvexOn ℝ univ (primitiveLoss φ) := convexOn_primitiveLoss hφ_mono
  have hv_diff : Differentiable ℝ (primitiveLoss φ) := fun u ↦
    (rightDeriv_primitiveLoss_eq_of_continuousAt hφ_mono hφ_cont.continuousAt).1.differentiableAt
  have hv_deriv : ∀ u : ℝ, deriv (primitiveLoss φ) u = φ u := fun u ↦
    (rightDeriv_primitiveLoss_eq_of_continuousAt hφ_mono hφ_cont.continuousAt).1.deriv
  rw [mem_argminSet_shiftCriterion_iff_integral_deriv_eq_zero hv_cvx hv_diff hint m]
  simp_rw [hv_deriv]

/-- **Population uniqueness and integral equation** (`supremal.tex` lines 631–632): if `φ` is
continuous and strictly monotone and `m` minimizes `shiftCriterion Q (primitiveLoss φ)`, then `m`
is the unique minimizer of `shiftCriterion Q (primitiveLoss φ)` and the unique solution of
`∫ s, φ (t - s) ∂Q = 0`. -/
theorem unique_minimizer_and_integral_eq_zero_of_mem_argminSet
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_strict : StrictMono φ)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    {m : ℝ} (hm : m ∈ argminSet (shiftCriterion Q (primitiveLoss φ))) :
    argminSet (shiftCriterion Q (primitiveLoss φ)) = {m} ∧
      (∀ t : ℝ, t ∈ argminSet (shiftCriterion Q (primitiveLoss φ)) ↔ t = m) ∧
      (∫ s, φ (m - s) ∂Q = 0) ∧
      ∀ t : ℝ, ∫ s, φ (t - s) ∂Q = 0 → t = m := by
  obtain ⟨m', hm', hm'_uniq⟩ :=
    unique_argmin_primitiveLoss_of_strictMono hφ_strict hint ⟨m, hm⟩
  have hmm' : m = m' := hm'_uniq m hm
  subst hmm'
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext t
    rw [mem_singleton_iff]
    exact ⟨fun ht ↦ hm'_uniq t ht, fun ht ↦ ht ▸ hm'⟩
  · intro t
    exact ⟨fun ht ↦ hm'_uniq t ht, fun ht ↦ ht ▸ hm'⟩
  · exact (mem_argminSet_shiftCriterion_primitiveLoss_iff hφ_cont hφ_strict hint m).mp hm'
  · intro t ht
    exact hm'_uniq t
      ((mem_argminSet_shiftCriterion_primitiveLoss_iff hφ_cont hφ_strict hint t).mpr ht)

private lemma hasIntegrableOneSidedDerivs_empiricalMeasure
    {Ω : Type*} (X : ℕ → Ω → ℝ) {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_mono : Monotone φ)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    HasIntegrableOneSidedDerivs
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
      (fun x u ↦ primitiveLoss φ (u - x)) := by
  intro t
  set Qk : Measure ℝ :=
    (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
  have hrd : (fun x ↦ rightDeriv (fun u ↦ primitiveLoss φ (u - x)) t) = fun x ↦ φ (t - x) :=
    funext fun x ↦ rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt hφ_mono
      (hφ_cont.continuousAt.continuousWithinAt)
  have hld : (fun x ↦ leftDeriv (fun u ↦ primitiveLoss φ (u - x)) t) = fun x ↦ φ (t - x) :=
    funext fun x ↦ by
      rw [leftDeriv_primitiveLoss_sub_eq hφ_mono,
        hφ_cont.continuousAt.continuousWithinAt.leftLim_eq]
  have hint_φ : Integrable (fun x : ℝ ↦ φ (t - x)) Qk := by
    let s : Finset ℝ := (Finset.range k).image (fun i ↦ X i ω)
    let M : ℝ := (Finset.range k).sup' ⟨0, Finset.mem_range.mpr hk⟩
      (fun i ↦ |φ (t - X i ω)|)
    have hae : ∀ᵐ y ∂Qk, ‖φ (t - y)‖ ≤ M := by
      have h0 : ∀ i ∈ Finset.range k, X i ω ∈ s := fun i hi ↦ Finset.mem_image_of_mem _ hi
      have hmeas_c : MeasurableSet (s : Set ℝ)ᶜ := s.finite_toSet.measurableSet.compl
      have hnull : Qk (s : Set ℝ)ᶜ = 0 := by
        dsimp only [Qk]
        rw [TauCeti.Probability.empiricalMeasure_apply hmeas_c]
        have hsum0 : ∑ i ∈ Finset.range (k - 1 + 1),
            (s : Set ℝ)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (X i ω) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hik : i < k := by
            rw [Finset.mem_range] at hi
            linarith [Nat.sub_add_cancel hk]
          exact Set.indicator_of_notMem (by
            rw [Set.mem_compl_iff, not_not, Finset.mem_coe]
            exact h0 i (Finset.mem_range.mpr hik)) _
        rw [hsum0, mul_zero]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
      have hy_s : y ∈ (s : Set ℝ) := by
        by_contra hnot
        exact hy hnot
      rw [Finset.mem_coe, Finset.mem_image] at hy_s
      obtain ⟨i, hi, rfl⟩ := hy_s
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun j ↦ |φ (t - X j ω)|) hi
    exact (integrable_const M).mono'
      ((hφ_cont.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable) hae
  rw [hrd, hld]
  exact ⟨hint_φ, hint_φ⟩

private lemma continuous_shiftCriterion_empirical
    {Ω : Type*} (X : ℕ → Ω → ℝ) {φ : ℝ → ℝ} (hφ_mono : Monotone φ)
    (k : ℕ) (ω : Ω) :
    empiricalCriterion (fun x t ↦ primitiveLoss φ (t - x)) 0 X k ω =
      if k = 0 then fun _ ↦ 0 else
        shiftCriterion
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
          (primitiveLoss φ) := by
  split_ifs with hk0
  · subst hk0
    ext t
    simp [empiricalCriterion_def]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hv_cont : Continuous (primitiveLoss φ) :=
      continuousOn_univ.mp ((convexOn_primitiveLoss hφ_mono).continuousOn isOpen_univ)
    ext t
    rw [empiricalCriterion_def, shiftCriterion_def]
    simp only [zero_sub]
    have hcont : Continuous fun y : ℝ ↦ primitiveLoss φ (t - y) - primitiveLoss φ (-y) :=
      (hv_cont.comp (continuous_const.sub continuous_id)).sub (hv_cont.comp continuous_neg)
    rw [TauCeti.Probability.integral_empiricalMeasure hcont.stronglyMeasurable,
      Nat.sub_add_cancel hk1, smul_eq_mul, one_div]

/-- **Empirical existence, uniqueness, and integral equation** (`supremal.tex` line 632):
for `k ≥ 1`, continuous strictly monotone `φ` with `φ(u₀) < 0 < φ(u₁)` (i.e. `φ <> 0`), and any
sample `X_0, …, X_{k-1}`, the empirical minimizer set
`argminSet (empiricalCriterion (fun x t ↦ primitiveLoss φ (t - x)) 0 X k ω)` is a singleton
`{m̂_k}` where `m̂_k = smallestConvexMEstimator ... k ω`, and `m̂_k` is the unique solution of
`∫ s, φ (t - s) ∂(empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ) = 0`. -/
theorem unique_empirical_minimizer_and_integral_eq_zero
    {Ω : Type*} (X : ℕ → Ω → ℝ) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_strict : StrictMono φ)
    (hφ_neg : ∃ u₀ : ℝ, φ u₀ < 0) (hφ_pos : ∃ u₁ : ℝ, 0 < φ u₁)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    let Qk : Measure ℝ :=
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
    let mHat := smallestConvexMEstimator (fun x t ↦ primitiveLoss φ (t - x)) 0 X k ω
    argminSet (empiricalCriterion (fun x t ↦ primitiveLoss φ (t - x)) 0 X k ω) = {mHat} ∧
      argminSet (shiftCriterion Qk (primitiveLoss φ)) = {mHat} ∧
      (∫ s, φ (mHat - s) ∂Qk = 0) ∧
      ∀ t : ℝ, ∫ s, φ (t - s) ∂Qk = 0 → t = mHat := by
  intro Qk mHat
  have hφ_mono : Monotone φ := hφ_strict.monotone
  have hemp_eq : empiricalCriterion (fun x t ↦ primitiveLoss φ (t - x)) 0 X k ω =
      shiftCriterion Qk (primitiveLoss φ) := by
    rw [continuous_shiftCriterion_empirical X hφ_mono k ω,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hk)]
  have hint_Qk : HasIntegrableOneSidedDerivs Qk (fun x u ↦ primitiveLoss φ (u - x)) :=
    hasIntegrableOneSidedDerivs_empiricalMeasure X hφ_cont hφ_mono hk ω
  let g : ℝ → ℝ := fun t ↦ ∫ s, φ (t - s) ∂Qk
  have hg_eq : ∀ t : ℝ, g t = ((k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, φ (t - X i ω) := by
    intro t
    dsimp [g, Qk]
    have hcont_t : Continuous (fun s : ℝ ↦ φ (t - s)) :=
      hφ_cont.comp (continuous_const.sub continuous_id)
    rw [TauCeti.Probability.integral_empiricalMeasure hcont_t.stronglyMeasurable,
      Nat.sub_add_cancel hk, smul_eq_mul]
  have hg_cont : Continuous g := by
    have heq : g = fun t : ℝ ↦ ((k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, φ (t - X i ω) :=
      funext hg_eq
    rw [heq]
    refine continuous_const.mul ?_
    induction Finset.range k using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hφ_cont.comp (continuous_id.sub continuous_const)).add ih
  obtain ⟨u₀, hu₀⟩ := hφ_neg
  obtain ⟨u₁, hu₁⟩ := hφ_pos
  let xmin : ℝ := (Finset.range k).inf' ⟨0, Finset.mem_range.mpr hk⟩ (fun i ↦ X i ω)
  let xmax : ℝ := (Finset.range k).sup' ⟨0, Finset.mem_range.mpr hk⟩ (fun i ↦ X i ω)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hga : g (u₀ + xmin) < 0 := by
    rw [hg_eq]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr hk_pos) (Finset.sum_neg ?_ ⟨0,
      Finset.mem_range.mpr hk⟩)
    intro i hi
    have hxi : xmin ≤ X i ω := Finset.inf'_le (fun j ↦ X j ω) hi
    exact (hφ_mono (by linarith)).trans_lt hu₀
  have hgb : 0 < g (u₁ + xmax) := by
    rw [hg_eq]
    refine mul_pos (inv_pos.mpr hk_pos) (Finset.sum_pos ?_ ⟨0, Finset.mem_range.mpr hk⟩)
    intro i hi
    have hxi : X i ω ≤ xmax := Finset.le_sup' (fun j ↦ X j ω) hi
    exact hu₁.trans_le (hφ_mono (by linarith))
  have hle_ab : u₀ + xmin ≤ u₁ + xmax := by
    by_contra hlt
    push Not at hlt
    have hmono_g : Monotone g := by
      intro s t hst
      rw [hg_eq s, hg_eq t]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hφ_mono (sub_le_sub_right hst _)) (inv_nonneg.mpr hk_pos.le)
    linarith [hmono_g hlt.le]
  obtain ⟨m₀, _, hm₀_eq⟩ := intermediate_value_Icc hle_ab hg_cont.continuousOn
    ⟨hga.le, hgb.le⟩
  have hm₀_mem : m₀ ∈ argminSet (shiftCriterion Qk (primitiveLoss φ)) :=
    (mem_argminSet_shiftCriterion_primitiveLoss_iff hφ_cont hφ_strict hint_Qk m₀).mpr hm₀_eq
  obtain ⟨huniq_set, _, hm₀_int, hm₀_uniq_int⟩ :=
    unique_minimizer_and_integral_eq_zero_of_mem_argminSet hφ_cont hφ_strict hint_Qk hm₀_mem
  have hmHat_eq : mHat = m₀ := by
    dsimp [mHat]
    rw [smallestConvexMEstimator_def, hemp_eq, smallestArgmin_def, huniq_set, csInf_singleton]
  subst hmHat_eq
  exact ⟨by rw [hemp_eq]; exact huniq_set, huniq_set, hm₀_int, hm₀_uniq_int⟩

private lemma hasBoundedRightDeriv_helper {Q : Measure ℝ}
    {φ a b : ℝ → ℝ} (hφ_mono : Monotone φ)
    (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u) (m : ℝ)
    (hab : ∀ x : ℝ, x ≠ 0 → a x < b x ∧ ∀ᵐ s ∂Q, φ (m + x - s) ∈ Set.Icc (a x) (b x)) :
    HasBoundedRightDeriv Q (fun s u ↦ primitiveLoss φ (u - s)) m a b := by
  intro x hx
  refine ⟨(hab x hx).1, ?_⟩
  filter_upwards [(hab x hx).2] with s hs
  rwa [rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt hφ_mono (hφ_rc (m + x - s))]

/-- **Boundedness condition `(5)` for bounded `φ`** (`supremal.tex` lines 633–634):
if `φ` is monotone, right-continuous, and non-constant (`L < U`) with global bounds `L ≤ φ u ≤ U`,
then `HasBoundedRightDeriv Q (fun s u ↦ primitiveLoss φ (u - s)) m` holds with constant functions
`a(x) = L` and `b(x) = U`. Note: `L < U` (e.g. from `φ` non-constant) ensures `a(x) < b(x)`. -/
theorem hasBoundedRightDeriv_primitiveLoss_of_bdd
    (Q : Measure ℝ) {φ : ℝ → ℝ} (hφ_mono : Monotone φ)
    (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u) (m : ℝ)
    {L U : ℝ} (hLU : L < U) (hφ_bdd : ∀ u : ℝ, φ u ∈ Set.Icc L U) :
    HasBoundedRightDeriv Q (fun s u ↦ primitiveLoss φ (u - s)) m
      (fun _ ↦ L) (fun _ ↦ U) :=
  hasBoundedRightDeriv_helper hφ_mono hφ_rc m fun _ _ ↦
    ⟨hLU, Eventually.of_forall fun _ ↦ hφ_bdd _⟩

/-- **Boundedness condition `(5)` when `Q` is supported in `[A, B]` (`A < B`) and `φ` is strictly
monotone** (`supremal.tex` lines 634–635): `HasBoundedRightDeriv` for
`fun s u ↦ primitiveLoss φ (u - s)` holds with `a(x) = φ(m + x - B)` and `b(x) = φ(m + x - A)`
(in particular when `A ≤ X_i ≤ B` a.s., since `X_0 ~ Q` gives `Q`-a.e. membership in `[A, B]`). -/
theorem hasBoundedRightDeriv_primitiveLoss_of_strictMono_of_ae_mem_Icc
    {Q : Measure ℝ} {φ : ℝ → ℝ} (hφ_strict : StrictMono φ)
    (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u) (m : ℝ)
    {A B : ℝ} (hAB : A < B) (hQ_Icc : ∀ᵐ s ∂Q, s ∈ Set.Icc A B) :
    HasBoundedRightDeriv Q (fun s u ↦ primitiveLoss φ (u - s)) m
      (fun x ↦ φ (m + x - B)) (fun x ↦ φ (m + x - A)) := by
  refine hasBoundedRightDeriv_helper hφ_strict.monotone hφ_rc m fun x _ ↦ ⟨?_, ?_⟩
  · exact hφ_strict (by linarith)
  · filter_upwards [hQ_Icc] with s hs
    exact ⟨hφ_strict.monotone (by linarith [hs.2]), hφ_strict.monotone (by linarith [hs.1])⟩

/-- **Boundedness condition `(5)` for `HasBoundedRightDeriv` on an `i.i.d.` sample
`X_i ∈ [A, B]` a.s.** (`supremal.tex` lines 634–635). -/
theorem hasBoundedRightDeriv_primitiveLoss_of_strictMono_of_hasLaw_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure ℝ}
    {X : Ω → ℝ} (hXQ : HasLaw X Q P)
    {φ : ℝ → ℝ} (hφ_strict : StrictMono φ)
    (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u) (m : ℝ)
    {A B : ℝ} (hAB : A < B) (hX_Icc : ∀ᵐ ω ∂P, X ω ∈ Set.Icc A B) :
    HasBoundedRightDeriv Q (fun s u ↦ primitiveLoss φ (u - s)) m
      (fun x ↦ φ (m + x - B)) (fun x ↦ φ (m + x - A)) := by
  have hQ_Icc : ∀ᵐ s ∂Q, s ∈ Set.Icc A B :=
    (hXQ.ae_iff measurableSet_Icc.mem).mp hX_Icc
  exact hasBoundedRightDeriv_primitiveLoss_of_strictMono_of_ae_mem_Icc
    hφ_strict hφ_rc m hAB hQ_Icc

end Section51IntegralEquations

end Papers.arxiv_2311_17623
