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

public import PaperLib.Statistics.Robust.QuantileHuber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ConvergenceRates
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.ShiftCriterion
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Examples, Symmetry Simplification, and Convolution Identities for Convex M-Estimators

This module formalizes Section 5 Examples 1–7, Remark 4, and the
convolution differentiation identities (`(54)`–`(55)`) of Ferger (`arXiv:2311.17623v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Example 1 (`\label{id}`, `(49)`)**: for `φ(u) = u`
   (`v_φ(u) = u^2 / 2`, `(48)`), the population minimizer is the mean `μ = E[X_1]`, the empirical
   minimizer is the sample mean `X̄_k`, and Theorem 1 (`(9)`) specializes to the supremal
   Hoeffding inequality `(49)` for `sup_{k ≥ n} |X̄_k - μ|`.
2. **Symmetric case (`Remark 4`, lines 655–668)**: when `Q` is symmetric around
   `m` and `φ` is odd on `ℝ`, `D^+ M(m - x) = -D^+ M(m + x)` (unnumbered display, lines
   657–660), the two-sided exponential bound `(9)` simplifies to
   `2 exp(-2 (b(x) - a(x))^{-2} n (D^+ M(m + x))^2)` (unnumbered display, lines 664–666), and
   for bounded `φ` simplifies further to `2 exp(-(1 / 2) ‖φ‖^{-2} n (D^+ M(m + x))^2)`
   (line 667).
3. **Convolution derivative formulas (`(54)`–`(55)`)**:
   `D^+ M(m + x) = ∫ φ(m + x - s) Q(ds)` and, when `φ'` is bounded,
   `d/dx D^+ M(m + x) = ∫ φ'(m + x - s) Q(ds)`.
4. **Examples 2–7**: closed-form expressions for `D^+ M` (and minimizer characterizations) in the
   normal (`Example 2`, lines 715–731), Cauchy (`Example 3`, lines 733–738,
   repairing the missing factor `1 / 2` in `arctan(x / 2)`), uniform (`Example 4`, lines 740–752),
   smoothed median (`Example 5`, `(56)` / `\label{int}`, lines 755–781, repairing the `c ↓ 0` limit
   on line 780 under `ContinuousAt (cdf Q) x`), Huber (`Example 6`, lines 786–797), and Charbonnier
   / pseudo-Huber (`Example 7`, lines 801–808) models.

## Main declarations

* `Papers.arxiv_2311_17623.smallestArgmin_shiftCriterion_sq_half`,
  `Papers.arxiv_2311_17623.sup_abs_sampleMean_sub_tail_bound_hoeffding`: Example 1 and
  supremal Hoeffding inequality `(49)`.
* `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_sub_eq_neg_add_of_symm`,
  `Papers.arxiv_2311_17623.sup_abs_tail_bound_symm`,
  `Papers.arxiv_2311_17623.sup_abs_tail_bound_symm_of_bdd`: Remark 4 (`\label{symcase}`, lines
  655–668) simplification of `(9)` and bounded-score constant `(1 / 2) ‖φ‖^{-2}`.
* `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_primitiveLoss_eq_integral`,
  `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_quantileScore_eq`,
  `Papers.arxiv_2311_17623.hasDerivAt_rightDeriv_shiftCriterion_primitiveLoss`: convolution
  identities `(54)`–`(55)` and discontinuous quantile-score instantiation (lines 702–703).
* `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_gaussian_normal`: Example 2
  (`\label{normal}`, lines 715–731).
* `Papers.arxiv_2311_17623.cdf_cauchyMeasure_zero_one`,
  `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_cauchy`,
  `Papers.arxiv_2311_17623.counterexample_cauchy_example3_formula`: Example 3 (lines 733–738)
  and counterexample to printed line 736.
* `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_uniform`: Example 4 (`\label{uniform}`,
  lines 740–752).
* `Papers.arxiv_2311_17623.smoothedMedianScore`,
  `Papers.arxiv_2311_17623.smoothedMedianScore_def`,
  `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_smoothedMedian`,
  `Papers.arxiv_2311_17623.integral_cdf_gaussianZeroOne_sub_add`,
  `Papers.arxiv_2311_17623.tendsto_smoothedMedian_rightDeriv_nhdsGT_zero`: Example 5 (`(56)` /
  `\label{int}`, lines 755–781).
* `Papers.arxiv_2311_17623.huberScore`,
  `Papers.arxiv_2311_17623.huberScore_eq_huberDeriv`,
  `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_huber`: Example 6 (lines 786–797).
* `Papers.arxiv_2311_17623.charbonnierScore`,
  `Papers.arxiv_2311_17623.charbonnierScore_def`,
  `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_charbonnier_uniform`: Example 7 (lines
  801–808).

## Source correspondence

* `supremal.tex`, Section 2 (`\label{i3}`, `(9)`, line 245) and Section 5 (`(48)` `\label{vphi}`,
  `(49)` `\label{supHoeffding}`, `Remark 4` `\label{symcase}`, `(54)` `\label{Qint}`,
  `(55)` `\label{diffeq}`, `Example 3` lines 733–738,
  `Example 5` `(56)` `\label{int}` & line 780, `Example 6` lines 786–797, `Example 7` lines
  801–808).

## Formalization notes

* `supremal.tex`, Section 5, Remark 4 (`\label{symcase}`, lines 655–661): lines 655–660 assume
  `φ(-u) = -φ(u)` only for `u ≠ 0` and introduce `φ(0) = 0` separately on line 661;
  `rightDeriv_shiftCriterion_sub_eq_neg_add_of_symm` assumes `φ(-u) = -φ(u)` for all `u ∈ ℝ`
  (matching line 661; see `counterexample_symm_rightDeriv_nonzero_at_zero` in
  `ErrataCounterexamples.lean`).
* `supremal.tex`, Section 5, Example 3 (line 736): for `Q = cauchyMeasure a 1` and
  `φ = F_0 - 1 / 2`, the convolution `cauchyMeasure a 1 ∗ cauchyMeasure 0 1` has scale parameter
  `1 + 1 = 2`, so `D^+ M(a + x) = (1 / π) arctan(x / 2)` rather than `(1 / π) arctan(x)`.
  Formalized in `rightDeriv_shiftCriterion_cauchy` and `counterexample_cauchy_example3_formula`.
* `supremal.tex`, Section 5, Example 5 (line 780):
  `(1 / (2 c)) ∫_{x - c}^{x + c} F(s) ds → F(x)` as `c ↓ 0` requires continuity of `F = cdf Q`
  at `x` (see `counterexample_smoothedMedian_limit_discontinuous` in `ErrataCounterexamples.lean`
  for `Q = rademacherMeasure` at `x = 1`); repaired under `ContinuousAt (cdf Q) x` in
  `tendsto_smoothedMedian_rightDeriv_nhdsGT_zero`.
* `supremal.tex`, Section 5, Example 6 (line 789): the first branch condition in the display for
  the Huber score is printed as `u < c` instead of `u < -c`; formalized with the intended
  threshold `u < -c` in `huberScore`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Convolution derivative formulas (`(54)`–`(55)`) -/

section ConvolutionFormulas

private lemma continuous_primitiveLoss {φ : ℝ → ℝ} (hφ_mono : Monotone φ) :
    Continuous (primitiveLoss φ) :=
  continuousOn_univ.mp ((convexOn_primitiveLoss hφ_mono).continuousOn isOpen_univ)

private lemma convexOn_primitiveLoss_sub {φ : ℝ → ℝ} (hφ_mono : Monotone φ) (s : ℝ) :
    ConvexOn ℝ univ (fun t ↦ primitiveLoss φ (t - s)) := by
  have h := (convexOn_primitiveLoss hφ_mono).comp_affineMap
    (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ s)
  simpa only [preimage_univ, Function.comp_def, FunLike.coe_sub, Pi.sub_apply,
    AffineMap.id_apply, AffineMap.const_apply] using h

private lemma convexOn_shiftCriterion_primitiveLoss (Q : Measure ℝ) {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x))) :
    ConvexOn ℝ univ (shiftCriterion Q (primitiveLoss φ)) := by
  have hcrit_eq : shiftCriterion Q (primitiveLoss φ) =
      criterionFun Q (fun s u ↦ primitiveLoss φ (u - s)) 0 :=
    funext fun t ↦ by rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
  rw [hcrit_eq]
  exact convexOn_criterionFun Q _
    (fun t ↦ (continuous_primitiveLoss hφ_mono).measurable.comp
      (measurable_const.sub measurable_id))
    (fun s ↦ convexOn_primitiveLoss_sub hφ_mono s) hint 0

private lemma integrable_cdf_sub (μ ν : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    Integrable (fun s ↦ cdf ν (a - s)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (((monotone_cdf ν).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
  exact cdf_le_one _ _

private lemma hasIntegrableOneSidedDerivs_of_rightContinuous_bdd
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u)
    {B : ℝ} (hB : ∀ u : ℝ, |φ u| ≤ B) :
    HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)) := by
  intro t
  have hrd : (fun x ↦ rightDeriv (fun u ↦ primitiveLoss φ (u - x)) t) = fun x ↦ φ (t - x) :=
    funext fun x ↦ rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt hφ_mono (hφ_rc (t - x))
  have hld : (fun x ↦ leftDeriv (fun u ↦ primitiveLoss φ (u - x)) t) =
      fun x ↦ Function.leftLim φ (t - x) :=
    funext fun x ↦ leftDeriv_primitiveLoss_sub_eq hφ_mono x t
  have hint_φ : Integrable (fun x ↦ φ (t - x)) Q := by
    refine (integrable_const (max B 0)).mono'
      (hφ_mono.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hB (t - x)).trans (le_max_left B 0)
  have hint_left : Integrable (fun x ↦ Function.leftLim φ (t - x)) Q := by
    refine (integrable_const (max B 0)).mono'
      (hφ_mono.leftLim.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hmem : Function.leftLim φ (t - x) ∈ Set.Icc (-B) B :=
      isClosed_Icc.mem_of_tendsto (hφ_mono.tendsto_leftLim (t - x))
        (Eventually.of_forall fun y ↦ abs_le.mp (hB y))
    exact ⟨(neg_le_neg (le_max_left B 0)).trans hmem.1, hmem.2.trans (le_max_left B 0)⟩
  rw [hrd, hld]
  exact ⟨hint_φ, hint_left⟩

/-- **Equation `(54)`** (Ferger `arXiv:2311.17623v1`, Section 5, line 699):
when `φ` is monotone and right-continuous, `D^+ M(m + x) = ∫ φ(m + x - s) Q(ds)` for
`v = v_φ` (`(48)`). -/
theorem rightDeriv_shiftCriterion_primitiveLoss_eq_integral
    {Q : Measure ℝ} {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    (m x : ℝ) :
    rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) =
      ∫ s, φ (m + x - s) ∂Q := by
  rw [rightDeriv_shiftCriterion (convexOn_primitiveLoss hφ_mono) hint (m + x)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  exact rightDeriv_primitiveLoss_eq_of_continuousWithinAt hφ_mono (hφ_rc (m + x - s))

/-- **Equation `(54)` instantiated on the discontinuous quantile score** (`supremal.tex` lines
702–703): for the step score `φ(u) = 1_{[0, ∞)}(u) - α`, `D^+ M(m + x) = F(m + x) - α`. -/
theorem rightDeriv_shiftCriterion_quantileScore_eq
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (α m x : ℝ) :
    let φ : ℝ → ℝ := fun u ↦ Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u - α
    rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) = cdf Q (m + x) - α := by
  intro φ
  have hφ_mono : Monotone φ := by
    intro u v huv
    refine sub_le_sub_right ?_ α
    simp only [Set.indicator_apply, mem_Ici]
    split_ifs with hu hv hv <;> norm_num at *
    linarith
  have hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u := by
    intro u
    by_cases hu : 0 ≤ u
    · refine continuousWithinAt_const.congr ?_ rfl
      intro v hv
      have hv0 : 0 ≤ v := hu.trans hv
      simp [φ, Set.indicator_of_mem (mem_Ici.mpr hu), Set.indicator_of_mem (mem_Ici.mpr hv0)]
    · push Not at hu
      have hev : ∀ᶠ v in 𝓝[Set.Ici u] u, φ v = φ u :=
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu)).mono fun v hv ↦ by
          simp only [φ, Set.indicator_apply, mem_Ici, not_le.mpr hu, not_le.mpr hv, ↓reduceIte]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have hφ_bdd : ∀ u : ℝ, |φ u| ≤ 1 + |α| := fun u ↦ by
    dsimp only [φ]
    simp only [Set.indicator_apply, mem_Ici]
    split_ifs
    · exact (abs_sub (1 : ℝ) α).trans (by simp)
    · rw [zero_sub, abs_neg]; exact le_add_of_nonneg_left zero_le_one
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd Q hφ_mono hφ_rc hφ_bdd
  rw [rightDeriv_shiftCriterion_primitiveLoss_eq_integral hφ_mono hφ_rc hint m x]
  have hind : (fun s ↦ Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (m + x - s)) =
      Set.indicator (Set.Iic (m + x)) (fun _ ↦ (1 : ℝ)) := by
    ext s
    simp only [Set.indicator_apply, mem_Ici, mem_Iic]
    split_ifs with h1 h2 h2 <;> first | rfl | linarith
  have heq : (fun s ↦ φ (m + x - s)) =
      fun s ↦ Set.indicator (Set.Iic (m + x)) (fun _ ↦ (1 : ℝ)) s - α := by
    ext s; dsimp [φ]; rw [← hind]
  rw [heq, integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    (integrable_const α), integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
    mul_one, integral_const, probReal_univ, one_smul, cdf_eq_real]

/-- **Equation `(55)`** (Ferger `arXiv:2311.17623v1`, Section 5, lines
708–711): if `φ` is monotone and differentiable with bounded derivative `|φ'(u)| ≤ C`, then
`x ↦ D^+ M(m + x)` is differentiable with derivative `∫ φ'(m + x - s) Q(ds)` (general-measure
Differentiation Lemma step underlying `φ' ⋆ f(m + x)`). -/
theorem hasDerivAt_rightDeriv_shiftCriterion_primitiveLoss
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ_diff : Differentiable ℝ φ)
    {C : ℝ} (hC : ∀ u : ℝ, |deriv φ u| ≤ C)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    (m x₀ : ℝ) :
    HasDerivAt (fun x ↦ rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x))
      (∫ s, deriv φ (m + x₀ - s) ∂Q) x₀ := by
  have hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u :=
    fun u ↦ hφ_diff.continuous.continuousAt.continuousWithinAt
  have heq_fn : (fun x ↦ rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x)) =
      fun x ↦ ∫ s, φ (m + x - s) ∂Q :=
    funext fun x ↦ rightDeriv_shiftCriterion_primitiveLoss_eq_integral hφ_mono hφ_rc hint m x
  rw [heq_fn]
  have hint_x₀ : Integrable (fun s ↦ φ (m + x₀ - s)) Q := by
    have hpt : (fun s ↦ rightDeriv (fun u ↦ primitiveLoss φ (u - s)) (m + x₀)) =
        fun s ↦ φ (m + x₀ - s) := funext fun s ↦
      rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt hφ_mono (hφ_rc (m + x₀ - s))
    exact hpt ▸ (hint (m + x₀)).1
  have hmeas_F : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ φ (m + x - s)) Q := fun x ↦
    (hφ_diff.continuous.measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun s ↦ deriv φ (m + x₀ - s)) Q :=
    ((measurable_deriv φ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s ↦ φ (m + x - s)) (F' := fun x s ↦ deriv φ (m + x - s))
    (Metric.ball_mem_nhds x₀ zero_lt_one) (Eventually.of_forall hmeas_F) hint_x₀ hmeas_F'
    (Eventually.of_forall fun s x _ ↦ ?_) (integrable_const (max C 0))
    (Eventually.of_forall fun s x _ ↦ ?_)).2
  · rw [Real.norm_eq_abs]
    exact (hC (m + x - s)).trans (le_max_left C 0)
  · have hlin : HasDerivAt (fun y : ℝ ↦ m + y - s) 1 x := by
      simpa using ((hasDerivAt_id' x).const_add m).sub_const s
    simpa only [Function.comp_def, mul_one] using
      (hφ_diff (m + x - s)).hasDerivAt.comp x hlin

end ConvolutionFormulas

/-! ### 2. Symmetric case simplification (`Remark 4`, lines 655–668) -/

section SymmetricCase

private lemma even_primitiveLoss_of_odd {φ : ℝ → ℝ}
    (hφ_odd : ∀ u : ℝ, φ (-u) = -φ u) (u : ℝ) :
    primitiveLoss φ (-u) = primitiveLoss φ u := by
  simp only [primitiveLoss_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u) φ
  simp only [neg_zero] at hcomp
  rw [intervalIntegral.integral_symm, ← hcomp]
  have hneg_fn : (fun s : ℝ ↦ φ (-s)) = fun s ↦ -φ s := funext hφ_odd
  rw [hneg_fn, intervalIntegral.integral_neg, neg_neg]

/-- **Remark 4** (Ferger `arXiv:2311.17623v1`, Section 5, lines 655–660):
if `Q` is symmetric at `m` and `φ` is odd on `ℝ` (`φ(0) = 0`, matching line 661), monotone, and
right-continuous, then `D^+ M(m - x) = -D^+ M(m + x)` for all `x : ℝ`. -/
theorem rightDeriv_shiftCriterion_sub_eq_neg_add_of_symm
    {Q : Measure ℝ} {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u)
    (hφ_odd : ∀ u : ℝ, φ (-u) = -φ u)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    {m : ℝ} (hsymm : (Q.map (fun x ↦ x - m)).IsNegInvariant) (x : ℝ) :
    rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m - x) =
      -rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) := by
  have hm_sub : m - x = m + (-x) := sub_eq_add_neg m x
  rw [hm_sub, rightDeriv_shiftCriterion_primitiveLoss_eq_integral hφ_mono hφ_rc hint m (-x),
    rightDeriv_shiftCriterion_primitiveLoss_eq_integral hφ_mono hφ_rc hint m x]
  have hint_pos : Integrable (fun s ↦ φ (m + x - s)) Q := by
    have hpt : (fun s ↦ rightDeriv (fun u ↦ primitiveLoss φ (u - s)) (m + x)) =
        fun s ↦ φ (m + x - s) := funext fun s ↦
      rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt hφ_mono (hφ_rc (m + x - s))
    exact hpt ▸ (hint (m + x)).1
  have hshift : (fun s ↦ φ (m + -x - s)) = fun s ↦ -φ (x + (s - m)) := funext fun s ↦ by
    have harg : m + -x - s = -(x + (s - m)) := by ring
    rw [harg, hφ_odd]
  rw [hshift, integral_neg]
  congr 1
  set Q' : Measure ℝ := Q.map (fun s ↦ s - m)
  have hmeas_shift : Measurable (fun s : ℝ ↦ s - m) := measurable_id.sub measurable_const
  have hint_Q' : Integrable (fun y : ℝ ↦ φ (x - y)) Q' := by
    refine (integrable_map_measure
      (hφ_mono.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      hmeas_shift.aemeasurable).mpr ?_
    dsimp only [Function.comp_def, Pi.sub_apply]
    have heq_f : (fun s : ℝ ↦ φ (x - (s - m))) = fun s ↦ φ (m + x - s) :=
      funext fun s ↦ by congr 1; ring
    exact heq_f ▸ hint_pos
  have h_eq1 : ∫ s, φ (m + x - s) ∂Q = ∫ y, φ (x - y) ∂Q' := by
    have heq_f : (fun s ↦ φ (m + x - s)) = fun s ↦ φ (x - (s - m)) :=
      funext fun s ↦ by congr 1; ring
    rw [heq_f]
    exact (integral_map hmeas_shift.aemeasurable
      (hφ_mono.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).symm
  have h_eq2 : ∫ s, φ (x + (s - m)) ∂Q = ∫ y, φ (x + y) ∂Q' :=
    (integral_map hmeas_shift.aemeasurable
      (hφ_mono.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable).symm
  rw [h_eq1, h_eq2]
  have hneg_meas : AEStronglyMeasurable (fun y : ℝ ↦ φ (x - y)) Q'.neg := by
    rw [hsymm.1]
    exact hint_Q'.aestronglyMeasurable
  have hneg_int := integral_map (μ := Q') measurable_neg.aemeasurable hneg_meas
  change ∫ y, φ (x - y) ∂Q'.neg = _ at hneg_int
  rw [hsymm.1] at hneg_int
  rw [hneg_int]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [sub_eq_add_neg]

/-- **Remark 4 (`\label{symcase}`, unnumbered display)** (Ferger `arXiv:2311.17623v1`,
Section 5, lines 661–666): under symmetry of `Q` around `m`, oddness of `φ` on `ℝ`,
right-continuity of `φ`, and symmetric derivative bounds `a(-x) = -b(x)` and `b(-x) = -a(x)`,
the two-sided exponential supremal bound `(9)` (`\label{i3}`, line 245) simplifies to
`2 exp(-2 (b(x) - a(x))^{-2} n (D^+ M(m + x))^2)`. -/
theorem sup_abs_tail_bound_symm
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u)
    (hφ_odd : ∀ u : ℝ, φ (-u) = -φ u)
    (hint : HasIntegrableOneSidedDerivs Q (fun s u ↦ primitiveLoss φ (u - s)))
    {m : ℝ} (hsymm : (Q.map (fun s ↦ s - m)).IsNegInvariant)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet
        (empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X k ω)).Nonempty ∧
        BddBelow (argminSet
          (empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X k ω)))
    {a b : ℝ → ℝ}
    (hbdd : HasBoundedRightDeriv Q (fun s u ↦ primitiveLoss φ (u - s)) m a b)
    (ha_symm : ∀ x : ℝ, 0 < x → a (-x) = -b x)
    (hb_symm : ∀ x : ℝ, 0 < x → b (-x) = -a x)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    max (b x - a x) (b (-x) - a (-x)) = b x - a x ∧
      min (rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x))
        (-rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m - x)) =
        rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) ∧
      P.real {ω | ∃ k ≥ n,
        x < |smallestConvexMEstimator
          (fun s u ↦ primitiveLoss φ (u - s)) 0 X k ω - m|} ≤
        2 * Real.exp (-2 * ((b x - a x) ^ (-2 : ℝ)) * (n : ℝ) *
          (rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x)) ^ 2) := by
  have hm : m ∈ argminSet (shiftCriterion Q (primitiveLoss φ)) :=
    mem_argminSet_of_symm (convexOn_primitiveLoss hφ_mono)
      (even_primitiveLoss_of_odd hφ_odd) hint hsymm
  have hcrit_eq : shiftCriterion Q (primitiveLoss φ) =
      criterionFun Q (fun s u ↦ primitiveLoss φ (u - s)) 0 :=
    funext fun t ↦ by rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
  have hmax : max (b x - a x) (b (-x) - a (-x)) = b x - a x := by
    rw [ha_symm x hx, hb_symm x hx, sub_neg_eq_add, neg_add_eq_sub, max_self]
  have hrd_symm := rightDeriv_shiftCriterion_sub_eq_neg_add_of_symm hφ_mono hφ_rc hφ_odd hint
    hsymm x
  have hmin : min (rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x))
      (-rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m - x)) =
      rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) := by
    rw [hrd_symm, neg_neg, min_self]
  refine ⟨hmax, hmin, ?_⟩
  have htail := sup_abs_smallestConvexMEstimator_sub_tail_bound
    (h := fun s u ↦ primitiveLoss φ (u - s))
    (fun t ↦ (continuous_primitiveLoss hφ_mono).measurable.comp
      (measurable_const.sub measurable_id))
    (fun s ↦ convexOn_primitiveLoss_sub hφ_mono s)
    hint (hcrit_eq ▸ hm) hX hindep hlaw hemp hbdd hn hx
  rw [← hcrit_eq, hmax, hmin] at htail
  exact htail

/-- **Remark 4 (`\label{symcase}`, bounded score)** (Ferger `arXiv:2311.17623v1`, Section 5,
line 667): when `φ` is additionally bounded with nonzero sup-norm
`normPhi = sSup (Set.range (fun u ↦ |φ u|))`, the constant `2 * (b x - a x)^(-2)` simplifies to
`(1 / 2) * normPhi^(-2)`. -/
theorem sup_abs_tail_bound_symm_of_bdd
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → ℝ}
    (hφ_mono : Monotone φ) (hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u)
    (hφ_odd : ∀ u : ℝ, φ (-u) = -φ u)
    (hφ_bdd : BddAbove (Set.range fun u : ℝ ↦ |φ u|)) (hφ_ne : ∃ u : ℝ, φ u ≠ 0)
    {m : ℝ} (hsymm : (Q.map (fun s ↦ s - m)).IsNegInvariant)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet
        (empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X k ω)).Nonempty ∧
        BddBelow (argminSet
          (empiricalCriterion (fun s u ↦ primitiveLoss φ (u - s)) 0 X k ω)))
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    let normPhi : ℝ := sSup (Set.range fun u : ℝ ↦ |φ u|)
    0 < normPhi ∧
      P.real {ω | ∃ k ≥ n,
        x < |smallestConvexMEstimator
          (fun s u ↦ primitiveLoss φ (u - s)) 0 X k ω - m|} ≤
        2 * Real.exp (-(1 / 2 : ℝ) * (normPhi ^ (-2 : ℝ)) * (n : ℝ) *
          (rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x)) ^ 2) := by
  let normPhi : ℝ := sSup (Set.range fun u : ℝ ↦ |φ u|)
  have hle_norm : ∀ u : ℝ, |φ u| ≤ normPhi := fun u ↦ le_csSup hφ_bdd ⟨u, rfl⟩
  have hnorm_pos : 0 < normPhi := by
    obtain ⟨u₀, hu₀⟩ := hφ_ne
    exact (abs_pos.mpr hu₀).trans_le (hle_norm u₀)
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd Q hφ_mono hφ_rc hle_norm
  have hbdd : HasBoundedRightDeriv Q (fun s u ↦ primitiveLoss φ (u - s)) m
      (fun _ ↦ -normPhi) (fun _ ↦ normPhi) := by
    intro z _
    refine ⟨by linarith, Eventually.of_forall fun s ↦ ?_⟩
    rw [rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt hφ_mono (hφ_rc (m + z - s)),
      mem_Icc, ← abs_le]
    exact hle_norm _
  have hsymm_bound := (sup_abs_tail_bound_symm hφ_mono hφ_rc hφ_odd hint hsymm hX hindep hlaw
    hemp hbdd (fun _ _ ↦ rfl) (fun _ _ ↦ by ring) hn hx).2.2
  refine ⟨hnorm_pos, hsymm_bound.trans_eq ?_⟩
  have hcoeff : -2 * ((normPhi - -normPhi) ^ (-2 : ℝ)) = -(1 / 2 : ℝ) * (normPhi ^ (-2 : ℝ)) := by
    have h2 : normPhi - -normPhi = 2 * normPhi := by ring
    rw [h2, Real.mul_rpow (by norm_num) hnorm_pos.le]
    norm_num
    ring
  rw [hcoeff]

end SymmetricCase

/-! ### 3. Example 1: Hoeffding supremal inequality (`Example 1`, `(49)`) -/

section Example1Hoeffding

private lemma primitiveLoss_id (u : ℝ) : primitiveLoss id u = u ^ 2 / 2 := by
  simp only [primitiveLoss_def, id_eq]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := fun s _ ↦ by
    simpa using ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 u)]
  ring

private lemma hasDerivAt_primitiveLoss_id_sub (s t : ℝ) :
    HasDerivAt (fun u ↦ primitiveLoss id (u - s)) (t - s) t := by
  have hfn : (fun u ↦ primitiveLoss id (u - s)) = fun u ↦ (u - s) ^ 2 / 2 :=
    funext fun u ↦ primitiveLoss_id (u - s)
  rw [hfn]
  simpa using (((hasDerivAt_id' t).sub_const s).pow 2).div_const (2 : ℝ)

private lemma hasIntegrableOneSidedDerivs_primitiveLoss_id
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hint_id : Integrable id Q) :
    HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss id (u - x)) := by
  intro t
  have hrd : (fun x ↦ rightDeriv (fun u ↦ primitiveLoss id (u - x)) t) = fun x ↦ t - x :=
    funext fun x ↦
      have hd := hasDerivAt_primitiveLoss_id_sub x t
      (rightDeriv_eq_deriv hd.differentiableAt).trans hd.deriv
  have hld : (fun x ↦ leftDeriv (fun u ↦ primitiveLoss id (u - x)) t) = fun x ↦ t - x :=
    funext fun x ↦
      have hd := hasDerivAt_primitiveLoss_id_sub x t
      (leftDeriv_eq_deriv hd.differentiableAt).trans hd.deriv
  have hint_sub : Integrable (fun x : ℝ ↦ t - x) Q := (integrable_const t).sub hint_id
  rw [hrd, hld]
  exact ⟨hint_sub, hint_sub⟩

private lemma argminSet_empirical_sq_half {Ω : Type*} (X : ℕ → Ω → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ω : Ω) :
    argminSet (empiricalCriterion (fun x t ↦ primitiveLoss id (t - x)) 0 X k ω) =
      {(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω} := by
  let f : ℝ → ℝ := empiricalCriterion (fun x t ↦ primitiveLoss id (t - x)) 0 X k ω
  have hf_cvx : ConvexOn ℝ univ f :=
    convexOn_empiricalCriterion (fun x t ↦ primitiveLoss id (t - x)) 0 X
      (fun x ↦ convexOn_primitiveLoss_sub monotone_id x) k ω
  have hderiv : ∀ t : ℝ, HasDerivAt f
      ((1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (t - X i ω)) t := by
    intro t
    have hsum : HasDerivAt (fun u ↦ ∑ i ∈ Finset.range k,
        (primitiveLoss id (u - X i ω) - primitiveLoss id (0 - X i ω)))
        (∑ i ∈ Finset.range k, (t - X i ω)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_primitiveLoss_id_sub (X i ω) t).sub_const _
    have hf_eq : f = fun u ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        (primitiveLoss id (u - X i ω) - primitiveLoss id (0 - X i ω)) :=
      funext fun u ↦ empiricalCriterion_def _ 0 X k ω u
    rw [hf_eq]
    exact hsum.const_mul (1 / (k : ℝ))
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  ext t
  rw [mem_argminSet_iff_deriv hf_cvx t,
    rightDeriv_eq_deriv (hderiv t).differentiableAt,
    leftDeriv_eq_deriv (hderiv t).differentiableAt,
    (hderiv t).deriv, mem_singleton_iff]
  constructor
  · rintro ⟨hle, hge⟩
    have h0 : (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (t - X i ω) = 0 := le_antisymm hle hge
    have hsum0 : ∑ i ∈ Finset.range k, (t - X i ω) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero hk_ne)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_eq_zero] at hsum0
    rw [one_div, inv_mul_eq_div, eq_div_iff hk_ne, mul_comm]
    exact hsum0
  · intro ht
    have h0 : (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (t - X i ω) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ht,
        one_div, mul_inv_cancel_left₀ hk_ne, sub_self, mul_zero]
    exact ⟨h0.le, h0.ge⟩

private lemma argminSet_shiftCriterion_sq_half
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hint_id : Integrable id Q) :
    argminSet (shiftCriterion Q (primitiveLoss id)) = {∫ x, x ∂Q} := by
  have hint := hasIntegrableOneSidedDerivs_primitiveLoss_id hint_id
  have hint_x : Integrable (fun s : ℝ ↦ s) Q := hint_id
  have hv_cvx : ConvexOn ℝ univ (primitiveLoss id) := convexOn_primitiveLoss monotone_id
  have hv_diff : Differentiable ℝ (primitiveLoss id) := fun u ↦ by
    have hfn : primitiveLoss id = fun t : ℝ ↦ t ^ 2 / 2 := funext primitiveLoss_id
    rw [hfn]; exact (differentiableAt_id.pow 2).div_const 2
  have hderiv_id : ∀ u : ℝ, deriv (primitiveLoss id) u = u := fun u ↦ by
    have hfn : primitiveLoss id = fun t : ℝ ↦ t ^ 2 / 2 := funext primitiveLoss_id
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
    exact hd.deriv
  ext m
  rw [mem_argminSet_shiftCriterion_iff_integral_deriv_eq_zero hv_cvx hv_diff hint m,
    mem_singleton_iff]
  simp_rw [hderiv_id]
  rw [integral_sub (integrable_const m) hint_x, integral_const, probReal_univ, one_smul,
    sub_eq_zero]

/-- **Example 1** (Ferger `arXiv:2311.17623v1`, Section 5, lines 638–640): for
`φ(u) = u` (`v_φ(u) = u^2 / 2`, `(48)`), the population minimizer is `m = ∫ x Q(dx)` and for
`k ≥ 1` the empirical minimizer `m̂_k` is the sample mean `(1 / k) ∑_{i=0}^{k-1} X_i`. -/
theorem smallestArgmin_shiftCriterion_sq_half
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hint_id : Integrable id Q) :
    smallestArgmin (shiftCriterion Q (primitiveLoss id)) = ∫ x, x ∂Q ∧
      ∀ {Ω : Type*} (X : ℕ → Ω → ℝ) {k : ℕ}, 1 ≤ k → ∀ (ω : Ω),
        smallestConvexMEstimator (fun x t ↦ primitiveLoss id (t - x)) 0 X k ω =
          (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω := by
  refine ⟨?_, ?_⟩
  · rw [smallestArgmin_def, argminSet_shiftCriterion_sq_half hint_id, csInf_singleton]
  · intro Ω X k hk ω
    rw [smallestConvexMEstimator_def, smallestArgmin_def, argminSet_empirical_sq_half X hk ω,
      csInf_singleton]

/-- **Equation `(49)`** (Ferger `arXiv:2311.17623v1`, Section 5, `Example 1`, line 642): supremal
Hoeffding inequality for i.i.d. bounded random variables `X_i ∈ [A, B]`, obtained as the
`φ(u) = u` specialization of Theorem 1 (`(9)`). -/
theorem sup_abs_sampleMean_sub_tail_bound_hoeffding
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hmeas : ∀ i, Measurable (X i))
    {A B : ℝ} (hAB : A < B) (hbdd : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc A B)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | ∃ k ≥ n,
      x < |(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω - ∫ ω', X 0 ω' ∂P|} ≤
      2 * Real.exp (-2 * ((B - A) ^ (-2 : ℝ)) * (n : ℝ) * x ^ 2) := by
  set Q : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (hmeas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlaw : ∀ i, HasLaw (X i) Q P := fun i ↦ ⟨(hmeas i).aemeasurable, (hident i).map_eq⟩
  have hQ_bdd : ∀ᵐ s ∂Q, s ∈ Set.Icc A B :=
    ((hlaw 0).ae_iff measurableSet_Icc.mem).mp (hbdd 0)
  have hint_id : Integrable id Q := by
    refine (integrable_const (max |A| |B|)).mono' aestronglyMeasurable_id ?_
    filter_upwards [hQ_bdd] with s hs
    rw [Real.norm_eq_abs, id_eq, abs_le]
    rw [mem_Icc] at hs
    exact ⟨by linarith [neg_abs_le A, le_max_left |A| |B|],
      by linarith [le_abs_self B, le_max_right |A| |B|]⟩
  have hint_x : Integrable (fun s : ℝ ↦ s) Q := hint_id
  set μ : ℝ := ∫ ω', X 0 ω' ∂P
  have hμ_eq : ∫ s, s ∂Q = μ :=
    integral_map (hmeas 0).aemeasurable measurable_id.aestronglyMeasurable
  let h : ℝ → ℝ → ℝ := fun s t ↦ primitiveLoss id (t - s)
  have hint := hasIntegrableOneSidedDerivs_primitiveLoss_id hint_id
  have hmeas_h : ∀ t, Measurable (fun s ↦ h s t) := fun t ↦
    (continuous_primitiveLoss monotone_id).measurable.comp
      (measurable_const.sub measurable_id)
  have hcvx_h : ∀ s, ConvexOn ℝ univ (h s) := fun s ↦ convexOn_primitiveLoss_sub monotone_id s
  have hcrit_eq : shiftCriterion Q (primitiveLoss id) = criterionFun Q h 0 :=
    funext fun t ↦ by rw [shiftCriterion_def, criterionFun_def]; simp only [h, zero_sub]
  have hm_mem : μ ∈ argminSet (criterionFun Q h 0) := by
    rw [← hcrit_eq, argminSet_shiftCriterion_sq_half hint_id, hμ_eq, mem_singleton_iff]
  have hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h 0 X k ω)) := fun k hk ↦
    Eventually.of_forall fun ω ↦ by
      rw [argminSet_empirical_sq_half X hk ω]
      exact ⟨singleton_nonempty _, bddBelow_singleton⟩
  let a : ℝ → ℝ := fun z ↦ μ + z - B
  let b : ℝ → ℝ := fun z ↦ μ + z - A
  have hbdd_rd : HasBoundedRightDeriv Q h μ a b := by
    intro z _
    refine ⟨by dsimp [a, b]; linarith, ?_⟩
    filter_upwards [hQ_bdd] with s hs
    have hrd : rightDeriv (h s) (μ + z) = μ + z - s :=
      have hd := hasDerivAt_primitiveLoss_id_sub s (μ + z)
      (rightDeriv_eq_deriv hd.differentiableAt).trans hd.deriv
    rw [hrd, mem_Icc]
    rw [mem_Icc] at hs
    dsimp [a, b]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htail := sup_abs_smallestConvexMEstimator_sub_tail_bound hmeas_h hcvx_h hint hm_mem
    hmeas hindep hlaw hemp hbdd_rd hn hx
  have hev_eq : {ω | ∃ k ≥ n,
      x < |(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, X i ω - μ|} =
      {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h 0 X k ω - μ|} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨k, hk, hlt⟩ <;> refine ⟨k, hk, ?_⟩
    · rwa [(smallestArgmin_shiftCriterion_sq_half hint_id).2 X (hn.trans hk) ω]
    · rwa [(smallestArgmin_shiftCriterion_sq_half hint_id).2 X (hn.trans hk) ω] at hlt
  have hmax_ba : max (b x - a x) (b (-x) - a (-x)) = B - A := by
    dsimp [a, b]
    have h1 : μ + x - A - (μ + x - B) = B - A := by ring
    have h2 : μ + -x - A - (μ + -x - B) = B - A := by ring
    rw [h1, h2, max_self]
  have hrd_val : ∀ z : ℝ, rightDeriv (criterionFun Q h 0) (μ + z) = z := fun z ↦ by
    rw [← hcrit_eq,
      rightDeriv_shiftCriterion_primitiveLoss_eq_integral monotone_id
        (fun u ↦ continuous_id.continuousAt.continuousWithinAt) hint μ z]
    simp only [id_eq]
    rw [integral_sub (integrable_const (μ + z)) hint_x, integral_const, probReal_univ, one_smul,
      hμ_eq]
    ring
  have hmin_d : min (rightDeriv (criterionFun Q h 0) (μ + x))
      (-rightDeriv (criterionFun Q h 0) (μ - x)) = x := by
    rw [sub_eq_add_neg, hrd_val x, hrd_val (-x), neg_neg, min_self]
  rw [hev_eq]
  refine htail.trans_eq ?_
  rw [hmax_ba, hmin_d]

end Example1Hoeffding

/-! ### 4. Example 2: Normal distribution (`Example 2`, lines 715–731) -/

section Example2Normal

private lemma gaussianReal_conv_gaussianReal (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    gaussianReal μ₁ v₁ ∗ gaussianReal μ₂ v₂ = gaussianReal (μ₁ + μ₂) (v₁ + v₂) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_conv, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma cdf_gaussianReal_add (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    cdf (gaussianReal μ v) (μ + x) = cdf (gaussianReal 0 1) (x / Real.sqrt (v : ℝ)) := by
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ σ * z + μ) = gaussianReal μ v := by
    have h1 : (gaussianReal 0 1).map (fun z : ℝ ↦ σ * z) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul σ]
      have hv_eq : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = v := by
        ext
        simp only [mul_one, σ]
        exact Real.sq_sqrt hv.le
      rw [mul_zero, hv_eq]
    have h1' : (gaussianReal 0 1).map (fun z : ℝ ↦ σ * id z) = gaussianReal 0 v := h1
    have h2' : (gaussianReal 0 v).map (fun y : ℝ ↦ id y + μ) = gaussianReal μ v := by
      simpa using gaussianReal_map_add_const (μ := 0) (v := v) μ
    have hcomp : (fun z : ℝ ↦ σ * z + μ) =
        (fun y : ℝ ↦ id y + μ) ∘ (fun z : ℝ ↦ σ * id z) := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.add_const μ) (measurable_id.const_mul σ), h1', h2']
  rw [← hmap, Measure.cdf_map (gaussianReal 0 1) (fun z : ℝ ↦ σ * z + μ)
    ((measurable_const.mul measurable_id).add measurable_const).aemeasurable (μ + x)]
  have hpre : (fun z : ℝ ↦ σ * z + μ) ⁻¹' Set.Iic (μ + x) = Set.Iic (x / σ) := by
    ext z
    simp only [mem_preimage, mem_Iic, le_div_iff₀ hσ_pos]
    constructor <;> intro h <;> linarith
  rw [hpre, ← cdf_eq_real]

private lemma hasDerivAt_cdf_gaussianZeroOne (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) t) (gaussianPDFReal 0 1 s) s := by
  have hcdf_eq : (fun t : ℝ ↦ cdf (gaussianReal 0 1) t) =
      fun t : ℝ ↦ (∫ u in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 u) +
        ∫ u in (0 : ℝ)..t, gaussianPDFReal 0 1 u := by
    ext t
    rw [cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic t),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun u _ ↦
        gaussianPDFReal_nonneg 0 1 u)]
    have hint_g : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
    rcases le_total 0 t with ht | ht
    · rw [intervalIntegral.integral_of_le ht,
        ← setIntegral_union (Iic_disjoint_Ioc (le_refl 0)) measurableSet_Ioc hint_g.integrableOn
          hint_g.integrableOn, Iic_union_Ioc_eq_Iic ht]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
        ← Iic_union_Ioc_eq_Iic ht,
        setIntegral_union (Iic_disjoint_Ioc (le_refl t)) measurableSet_Ioc hint_g.integrableOn
          hint_g.integrableOn]
      ring
  rw [hcdf_eq]
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hd_int := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := s)
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
    (stronglyMeasurable_gaussianPDFReal 0 1).stronglyMeasurableAtFilter
    (hcont.continuousAt (x := s))
  exact hd_int.const_add (∫ u in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 u)

private lemma gaussianScore_props :
    let φ : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) u - 1 / 2
    Monotone φ ∧ Continuous φ ∧ ∀ u : ℝ, |φ u| ≤ 1 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨fun _ _ hab ↦ sub_le_sub_right (monotone_cdf (gaussianReal 0 1) hab) _,
    (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).sub continuous_const, fun u ↦ ?_⟩
  rw [abs_le]
  exact ⟨by linarith [cdf_nonneg (gaussianReal 0 1) u],
    by linarith [cdf_le_one (gaussianReal 0 1) u]⟩

private lemma argminSet_eq_singleton_of_rightDeriv_sign {M : ℝ → ℝ} (hM : ConvexOn ℝ univ M)
    {m : ℝ} (hrd_zero : rightDeriv M m = 0)
    (hrd_neg : ∀ t < m, rightDeriv M t < 0) (hrd_pos : ∀ t, m < t → 0 < rightDeriv M t) :
    argminSet M = {m} := by
  have hm : m ∈ argminSet M :=
    (mem_argminSet_iff_deriv hM m).mpr
      ⟨(leftDeriv_le_rightDeriv hM m).trans hrd_zero.le, hrd_zero.ge⟩
  ext t
  rw [mem_singleton_iff]
  refine ⟨fun ht ↦ ?_, fun htm ↦ htm ▸ hm⟩
  by_contra hne
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · linarith [hrd_neg t hlt, ((mem_argminSet_iff_deriv hM t).mp ht).2]
  · exact hne rfl
  · set z : ℝ := (m + t) / 2
    have hlt1 : m < z := by dsimp [z]; linarith
    have hlt2 : z < t := by dsimp [z]; linarith
    have h1 := hrd_pos z hlt1
    have h2 := rightDeriv_le_leftDeriv_of_lt hM hlt2
    linarith [((mem_argminSet_iff_deriv hM t).mp ht).1]

/-- **Example 2** (Ferger `arXiv:2311.17623v1`, Section 5, lines 715–731):
for `Q = N(μ, v)` and `φ(u) = Φ(u) - 1 / 2`, `argminSet M = {μ}` and the unnumbered display on
lines 728–730 gives `D^+ M(μ + x) = Φ(x / √(1 + v)) - 1 / 2`. -/
theorem rightDeriv_shiftCriterion_gaussian_normal (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    argminSet (shiftCriterion (gaussianReal μ v)
      (primitiveLoss (fun u ↦ cdf (gaussianReal 0 1) u - 1 / 2))) = {μ} ∧
    rightDeriv (shiftCriterion (gaussianReal μ v)
      (primitiveLoss (fun u ↦ cdf (gaussianReal 0 1) u - 1 / 2))) (μ + x) =
      cdf (gaussianReal 0 1) (x / Real.sqrt (1 + (v : ℝ))) - 1 / 2 := by
  let φ : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) u - 1 / 2
  obtain ⟨hφ_mono, hφ_cont, hφ_bdd⟩ := gaussianScore_props
  have hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u :=
    fun u ↦ hφ_cont.continuousAt.continuousWithinAt
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd (gaussianReal μ v) hφ_mono hφ_rc
    hφ_bdd
  have hrd : ∀ z : ℝ, rightDeriv (shiftCriterion (gaussianReal μ v) (primitiveLoss φ)) (μ + z) =
      cdf (gaussianReal 0 1) (z / Real.sqrt (1 + (v : ℝ))) - 1 / 2 := by
    intro z
    rw [rightDeriv_shiftCriterion_primitiveLoss_eq_integral hφ_mono hφ_rc hint μ z,
      integral_sub (integrable_cdf_sub (gaussianReal μ v) (gaussianReal 0 1) (μ + z))
        (integrable_const (1 / 2 : ℝ)), integral_const, probReal_univ, one_smul,
      ← Measure.cdf_conv (gaussianReal μ v) (gaussianReal 0 1) (μ + z),
      gaussianReal_conv_gaussianReal, add_zero, add_comm v 1]
    have h1v : (0 : ℝ≥0) < 1 + v := add_pos_of_pos_of_nonneg zero_lt_one v.coe_nonneg
    have hval := cdf_gaussianReal_add μ h1v z
    push_cast at hval
    rw [hval]
  have hneg_inv : ∀ w : ℝ≥0, (gaussianReal 0 w).IsNegInvariant := fun w ↦ by
    refine ⟨?_⟩
    change (gaussianReal 0 w).map Neg.neg = gaussianReal 0 w
    have hneg_fn : (Neg.neg : ℝ → ℝ) = fun s ↦ (-1 : ℝ) * s := funext fun s ↦ by ring
    rw [hneg_fn, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    norm_num
  have hsymm : ((gaussianReal μ v).map (fun s ↦ s - μ)).IsNegInvariant := by
    have hsub_fn : (fun s : ℝ ↦ s - μ) = fun s ↦ s + (-μ) := funext fun s ↦ sub_eq_add_neg s μ
    rw [hsub_fn, gaussianReal_map_add_const, add_neg_cancel]
    exact hneg_inv v
  have hφ_odd : ∀ u : ℝ, φ (-u) = -φ u := by
    intro u
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hneg := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := gaussianReal 0 1) (x := u)
      (measure_singleton (-u))
    rw [(hneg_inv 1).neg_eq_self] at hneg
    dsimp [φ]
    linarith
  have hΦ0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have h0 := hφ_odd 0
    simp only [neg_zero, φ] at h0
    linarith
  have hΦ_strictMono : StrictMono (cdf (gaussianReal 0 1)) := by
    refine strictMono_of_deriv_pos fun s ↦ ?_
    rw [(hasDerivAt_cdf_gaussianZeroOne s).deriv]
    exact gaussianPDFReal_pos 0 1 s one_ne_zero
  have hM_cvx := convexOn_shiftCriterion_primitiveLoss (gaussianReal μ v) hφ_mono hint
  have hσ_pos : 0 < Real.sqrt (1 + (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have huniq : argminSet (shiftCriterion (gaussianReal μ v) (primitiveLoss φ)) = {μ} := by
    refine argminSet_eq_singleton_of_rightDeriv_sign hM_cvx ?_ ?_ ?_
    · have h0 := hrd 0
      rw [add_zero, zero_div, hΦ0, sub_self] at h0
      exact h0
    · intro t ht
      change rightDeriv (shiftCriterion (gaussianReal μ v) (primitiveLoss φ)) t < 0
      rw [show t = μ + (t - μ) by ring, hrd (t - μ)]
      have hdiv : (t - μ) / Real.sqrt (1 + (v : ℝ)) < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr ht) hσ_pos
      linarith [hΦ_strictMono hdiv, hΦ0]
    · intro t ht
      change 0 < rightDeriv (shiftCriterion (gaussianReal μ v) (primitiveLoss φ)) t
      rw [show t = μ + (t - μ) by ring, hrd (t - μ)]
      have hdiv : 0 < (t - μ) / Real.sqrt (1 + (v : ℝ)) :=
        div_pos (sub_pos.mpr ht) hσ_pos
      linarith [hΦ_strictMono hdiv, hΦ0]
  exact ⟨huniq, hrd x⟩

end Example2Normal

/-! ### 5. Example 3: Cauchy distribution & formalization note (`Example 3`, lines 733–738) -/

section Example3Cauchy

/-- The standard Cauchy cumulative distribution function `F_0(u) = 1 / 2 + π⁻¹ arctan(u)`. -/
theorem cdf_cauchyMeasure_zero_one (u : ℝ) :
    cdf (cauchyMeasure 0 1) u = 1 / 2 + Real.pi⁻¹ * Real.arctan u := by
  rw [TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero u]
  simp only [sub_zero, NNReal.coe_one, div_one]
  ring

/-- **Example 3 (repaired)** (Ferger `arXiv:2311.17623v1`, Section 5, lines 733–738,
unnumbered display on line 736): for `Q = cauchyMeasure a 1` and `φ = F_0 - 1 / 2`,
`argminSet M = {a}` and convolution gives `cauchyMeasure a 2`, so
`D^+ M(a + x) = (1 / π) arctan(x / 2)`. -/
theorem rightDeriv_shiftCriterion_cauchy (a x : ℝ) :
    argminSet (shiftCriterion (cauchyMeasure a 1)
      (primitiveLoss (fun u ↦ cdf (cauchyMeasure 0 1) u - 1 / 2))) = {a} ∧
    rightDeriv (shiftCriterion (cauchyMeasure a 1)
      (primitiveLoss (fun u ↦ cdf (cauchyMeasure 0 1) u - 1 / 2))) (a + x) =
      (1 / Real.pi) * Real.arctan (x / 2) := by
  let φ : ℝ → ℝ := fun u ↦ cdf (cauchyMeasure 0 1) u - 1 / 2
  have hφ_eq : φ = fun u ↦ Real.pi⁻¹ * Real.arctan u := funext fun u ↦ by
    dsimp [φ]; rw [cdf_cauchyMeasure_zero_one]; ring
  have hφ_mono : Monotone φ := fun a b hab ↦ by
    rw [hφ_eq]
    exact mul_le_mul_of_nonneg_left (Real.arctan_mono hab) (inv_nonneg.mpr Real.pi_pos.le)
  have hφ_cont : Continuous φ := by
    rw [hφ_eq]
    exact continuous_const.mul Real.continuous_arctan
  have hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u :=
    fun u ↦ hφ_cont.continuousAt.continuousWithinAt
  have hφ_bdd : ∀ u : ℝ, |φ u| ≤ 1 := fun u ↦ by
    rw [abs_le]
    have h0 := cdf_nonneg (cauchyMeasure 0 1) u
    have h1 := cdf_le_one (cauchyMeasure 0 1) u
    dsimp [φ]
    exact ⟨by linarith, by linarith⟩
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd (cauchyMeasure a 1) hφ_mono
    hφ_rc hφ_bdd
  have hrd : ∀ z : ℝ, rightDeriv (shiftCriterion (cauchyMeasure a 1) (primitiveLoss φ)) (a + z) =
      (1 / Real.pi) * Real.arctan (z / 2) := by
    intro z
    rw [rightDeriv_shiftCriterion_primitiveLoss_eq_integral hφ_mono hφ_rc hint a z,
      integral_sub (integrable_cdf_sub (cauchyMeasure a 1) (cauchyMeasure 0 1) (a + z))
        (integrable_const (1 / 2 : ℝ)), integral_const, probReal_univ, one_smul,
      ← Measure.cdf_conv (cauchyMeasure a 1) (cauchyMeasure 0 1) (a + z),
      TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure, add_zero,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero a
        (by norm_num : (1 + 1 : ℝ≥0) ≠ 0)]
    simp only [add_sub_cancel_left, NNReal.coe_add, NNReal.coe_one]
    norm_num
    ring
  have hM_cvx := convexOn_shiftCriterion_primitiveLoss (cauchyMeasure a 1) hφ_mono hint
  have huniq : argminSet (shiftCriterion (cauchyMeasure a 1) (primitiveLoss φ)) = {a} := by
    refine argminSet_eq_singleton_of_rightDeriv_sign hM_cvx ?_ ?_ ?_
    · have h0 := hrd 0
      rw [add_zero, zero_div, Real.arctan_zero, mul_zero] at h0
      exact h0
    · intro t ht
      rw [show t = a + (t - a) by ring, hrd (t - a)]
      have hlt : Real.arctan ((t - a) / 2) < 0 := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono (by linarith : (t - a) / 2 < 0)
      exact mul_neg_of_pos_of_neg (one_div_pos.mpr Real.pi_pos) hlt
    · intro t ht
      rw [show t = a + (t - a) by ring, hrd (t - a)]
      have hgt : 0 < Real.arctan ((t - a) / 2) := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono (by linarith : 0 < (t - a) / 2)
      exact mul_pos (one_div_pos.mpr Real.pi_pos) hgt
  exact ⟨huniq, hrd x⟩

/-- Counterexample refuting the unscaled formula `D^+ M(a + x) = (1 / π) arctan(x)` printed in
`supremal.tex` line 736: at `a = 0` and `x = 2`, the true value is `(1 / π) arctan(1) = 1 / 4`,
whereas `(1 / π) arctan(2) ≠ 1 / 4`. -/
theorem counterexample_cauchy_example3_formula :
    rightDeriv (shiftCriterion (cauchyMeasure 0 1)
      (primitiveLoss (fun u ↦ cdf (cauchyMeasure 0 1) u - 1 / 2))) (0 + 2) ≠
      (1 / Real.pi) * Real.arctan 2 := by
  rw [(rightDeriv_shiftCriterion_cauchy 0 2).2]
  intro heq
  have hpi : (1 / Real.pi) ≠ 0 := one_div_ne_zero Real.pi_pos.ne'
  have harc : Real.arctan (2 / 2) = Real.arctan 2 := mul_left_cancel₀ hpi heq
  have harc12 : Real.arctan 1 = Real.arctan 2 := by
    simpa [show (2 : ℝ) / 2 = 1 by norm_num] using harc
  exact (Real.arctan_strictMono (by norm_num : (1 : ℝ) < 2)).ne harc12

end Example3Cauchy

/-! ### 6. Example 4: Uniform distribution (`Example 4`, lines 740–752) -/

section Example4Uniform

private lemma hasDerivAt_gaussianPDFReal_zero_one (s : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-s * gaussianPDFReal 0 1 s) s := by
  have hfn : gaussianPDFReal 0 1 =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(t - 0) ^ 2 / (2 * 1)) :=
    funext fun t ↦ by simp [gaussianPDFReal_def]
  rw [hfn]
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ -(t - 0) ^ 2 / (2 * 1)) (-s) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t - 0) ^ 2 / (2 * 1))
        (-(2 * (s - 0) ^ 1 * 1) / (2 * 1)) s :=
      ((((hasDerivAt_id' s).sub_const 0).pow 2).neg).div_const (2 * 1)
    convert h1 using 1
    ring
  have hd := (hexp_arg.exp).const_mul ((Real.sqrt (2 * Real.pi * 1))⁻¹)
  convert hd using 1
  ring

private lemma hasDerivAt_gaussianPrimitive (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * cdf (gaussianReal 0 1) t + gaussianPDFReal 0 1 t)
      (cdf (gaussianReal 0 1) s) s := by
  have hprod : HasDerivAt (fun t : ℝ ↦ t * cdf (gaussianReal 0 1) t)
      (1 * cdf (gaussianReal 0 1) s + s * gaussianPDFReal 0 1 s) s :=
    (hasDerivAt_id' s).mul (hasDerivAt_cdf_gaussianZeroOne s)
  have hsum := hprod.add (hasDerivAt_gaussianPDFReal_zero_one s)
  convert hsum using 1
  ring

/-- **Example 4** (Ferger `arXiv:2311.17623v1`, Section 5, lines 740–752):
for `a < b`, `Q` the uniform law on `[a, b]`, `φ = Φ - 1 / 2`, `m = (a + b) / 2`, and
`H(s) = s Φ(s) + ϕ(s)`, we have `argminSet M = {(a + b) / 2}`, `H'(s) = Φ(s)`, and the
unnumbered display on lines 748–750 gives
`D^+ M(m + x) = (1 / (b - a)) (H(x + (b - a) / 2) - H(x - (b - a) / 2)) - 1 / 2`. -/
theorem rightDeriv_shiftCriterion_uniform {a b : ℝ} (hab : a < b) (x : ℝ) :
    let Q : Measure ℝ := TauCeti.Probability.uniformMeasure a b
    let φ : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) u - 1 / 2
    let H : ℝ → ℝ := fun s ↦ s * cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s
    argminSet (shiftCriterion Q (primitiveLoss φ)) = {(a + b) / 2} ∧
      (∀ s : ℝ, HasDerivAt H (cdf (gaussianReal 0 1) s) s) ∧
      rightDeriv (shiftCriterion Q (primitiveLoss φ)) ((a + b) / 2 + x) =
        (1 / (b - a)) * (H (x + (b - a) / 2) - H (x - (b - a) / 2)) - 1 / 2 := by
  intro Q φ H
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (cdf (gaussianReal 0 1) s) s :=
    hasDerivAt_gaussianPrimitive
  have : IsProbabilityMeasure Q :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  obtain ⟨hφ_mono, hφ_cont, hφ_bdd⟩ := gaussianScore_props
  have hφ_rc : ∀ u : ℝ, ContinuousWithinAt φ (Set.Ici u) u :=
    fun u ↦ hφ_cont.continuousAt.continuousWithinAt
  have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_cdf_gaussianZeroOne u).continuousAt
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd Q hφ_mono hφ_rc hφ_bdd
  have hrd : ∀ z : ℝ, rightDeriv (shiftCriterion Q (primitiveLoss φ)) ((a + b) / 2 + z) =
      (1 / (b - a)) * (H (z + (b - a) / 2) - H (z - (b - a) / 2)) - 1 / 2 := by
    intro z
    rw [rightDeriv_shiftCriterion_primitiveLoss_eq_integral hφ_mono hφ_rc hint ((a + b) / 2) z,
      integral_sub (integrable_cdf_sub Q (gaussianReal 0 1) ((a + b) / 2 + z))
        (integrable_const (1 / 2 : ℝ)), integral_const, probReal_univ, one_smul]
    dsimp only [Q]
    rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul,
      intervalIntegral.integral_comp_sub_left (fun u ↦ cdf (gaussianReal 0 1) u)
        ((a + b) / 2 + z)]
    have hlo : (a + b) / 2 + z - b = z - (b - a) / 2 := by ring
    have hhi : (a + b) / 2 + z - a = z + (b - a) / 2 := by ring
    rw [hlo, hhi,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH_deriv u)
        (hΦ_cont.intervalIntegrable _ _)]
    simp only [one_div]
  have hΦ_strictMono : StrictMono (cdf (gaussianReal 0 1)) := by
    refine strictMono_of_deriv_pos fun s ↦ ?_
    rw [(hasDerivAt_cdf_gaussianZeroOne s).deriv]
    exact gaussianPDFReal_pos 0 1 s one_ne_zero
  let f : ℝ → ℝ := fun z ↦
    (1 / (b - a)) * (H (z + (b - a) / 2) - H (z - (b - a) / 2)) - 1 / 2
  have hf_strictMono : StrictMono f := by
    refine strictMono_of_deriv_pos fun z ↦ ?_
    have h1 : HasDerivAt (fun u : ℝ ↦ H (u + (b - a) / 2))
        (cdf (gaussianReal 0 1) (z + (b - a) / 2)) z := by
      simpa only [Function.comp_def, mul_one] using
        (hH_deriv (z + (b - a) / 2)).comp z ((hasDerivAt_id' z).add_const _)
    have h2 : HasDerivAt (fun u : ℝ ↦ H (u - (b - a) / 2))
        (cdf (gaussianReal 0 1) (z - (b - a) / 2)) z := by
      simpa only [Function.comp_def, mul_one] using
        (hH_deriv (z - (b - a) / 2)).comp z ((hasDerivAt_id' z).sub_const _)
    have hf_d : HasDerivAt f ((1 / (b - a)) *
        (cdf (gaussianReal 0 1) (z + (b - a) / 2) - cdf (gaussianReal 0 1) (z - (b - a) / 2)))
        z :=
      (((h1.sub h2).const_mul (1 / (b - a))).sub_const (1 / 2 : ℝ))
    rw [hf_d.deriv]
    exact mul_pos (one_div_pos.mpr (sub_pos.mpr hab))
      (sub_pos.mpr (hΦ_strictMono (by linarith)))
  have hf0 : f 0 = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hneg_cdf : cdf (gaussianReal 0 1) (-((b - a) / 2)) =
        1 - cdf (gaussianReal 0 1) ((b - a) / 2) := by
      have hneg := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := gaussianReal 0 1)
        (x := (b - a) / 2) (measure_singleton (-((b - a) / 2)))
      have hinv : (gaussianReal 0 (1 : ℝ≥0)).neg = gaussianReal 0 1 := by
        change (gaussianReal 0 (1 : ℝ≥0)).map Neg.neg = gaussianReal 0 1
        have hfn : (Neg.neg : ℝ → ℝ) = fun s ↦ (-1 : ℝ) * s := funext fun s ↦ by ring
        rw [hfn, gaussianReal_map_const_mul, mul_zero]; congr 1; ext; norm_num
      rw [hinv] at hneg
      linarith
    have hneg_pdf : gaussianPDFReal 0 1 (-((b - a) / 2)) = gaussianPDFReal 0 1 ((b - a) / 2) := by
      simp [gaussianPDFReal_def]
    dsimp [f, H]
    rw [zero_add, zero_sub, hneg_cdf, hneg_pdf]
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
    ring
  have hM_cvx := convexOn_shiftCriterion_primitiveLoss Q hφ_mono hint
  have huniq : argminSet (shiftCriterion Q (primitiveLoss φ)) = {(a + b) / 2} := by
    refine argminSet_eq_singleton_of_rightDeriv_sign hM_cvx ?_ ?_ ?_
    · rw [← add_zero ((a + b) / 2), hrd 0]; exact hf0
    · intro t ht
      rw [show t = (a + b) / 2 + (t - (a + b) / 2) by ring, hrd]
      change f (t - (a + b) / 2) < 0
      rw [← hf0]
      exact hf_strictMono (by linarith)
    · intro t ht
      rw [show t = (a + b) / 2 + (t - (a + b) / 2) by ring, hrd]
      change 0 < f (t - (a + b) / 2)
      rw [← hf0]
      exact hf_strictMono (by linarith)
  exact ⟨huniq, hH_deriv, hrd x⟩

end Example4Uniform

/-! ### 7. Example 5: Smoothed median (`Example 5`, `(56)`, lines 755–781) -/

section Example5SmoothedMedian

/-- Continuous piecewise-linear smoothed median score `φ_c` (`Example 5`, lines 755–758,
`c > 0`). -/
def smoothedMedianScore (c u : ℝ) : ℝ :=
  if u < -c then -(1 / 2 : ℝ) else if u ≤ c then u / (2 * c) else (1 / 2 : ℝ)

/-- Definitional unfolding of `smoothedMedianScore`. -/
theorem smoothedMedianScore_def (c u : ℝ) :
    smoothedMedianScore c u =
      if u < -c then -(1 / 2 : ℝ) else if u ≤ c then u / (2 * c) else (1 / 2 : ℝ) := by
  simp [smoothedMedianScore]

private lemma smoothedMedianScore_eq_max_min {c : ℝ} (hc : 0 < c) (u : ℝ) :
    smoothedMedianScore c u = max (-(1 / 2 : ℝ)) (min (u / (2 * c)) (1 / 2)) := by
  have hc2 : 0 < 2 * c := by positivity
  dsimp only [smoothedMedianScore]
  split_ifs with h1 h2
  · have hlt : u / (2 * c) < -(1 / 2 : ℝ) := by rw [div_lt_iff₀ hc2]; linarith
    rw [min_eq_left (by linarith), max_eq_left hlt.le]
  · have hge : -(1 / 2 : ℝ) ≤ u / (2 * c) := by rw [le_div_iff₀ hc2]; linarith [not_lt.mp h1]
    have hle : u / (2 * c) ≤ 1 / 2 := by rw [div_le_iff₀ hc2]; linarith
    rw [min_eq_left hle, max_eq_right hge]
  · have hgt : (1 / 2 : ℝ) < u / (2 * c) := by rw [lt_div_iff₀ hc2]; linarith [not_le.mp h2]
    rw [min_eq_right hgt.le, max_eq_right (by linarith)]

private lemma monotone_smoothedMedianScore {c : ℝ} (hc : 0 < c) :
    Monotone (smoothedMedianScore c) := by
  rw [show smoothedMedianScore c = fun u ↦ max (-(1 / 2 : ℝ)) (min (u / (2 * c)) (1 / 2)) from
    funext (smoothedMedianScore_eq_max_min hc)]
  exact fun _ _ huv ↦ max_le_max_left _
    (min_le_min_right _ (div_le_div_of_nonneg_right huv (by positivity)))

private lemma continuous_smoothedMedianScore {c : ℝ} (hc : 0 < c) :
    Continuous (smoothedMedianScore c) := by
  rw [show smoothedMedianScore c = fun u ↦ max (-(1 / 2 : ℝ)) (min (u / (2 * c)) (1 / 2)) from
    funext (smoothedMedianScore_eq_max_min hc)]
  exact continuous_const.max ((continuous_id.div_const (2 * c)).min continuous_const)

private lemma abs_smoothedMedianScore_le_half {c : ℝ} (hc : 0 < c) (u : ℝ) :
    |smoothedMedianScore c u| ≤ 1 / 2 := by
  dsimp only [smoothedMedianScore]
  split_ifs with h1 h2
  · norm_num
  · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * c),
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c), abs_le]
    constructor <;> linarith [not_lt.mp h1]
  · norm_num

private lemma smoothedMedianScore_sub_eq_indicator_integral {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    smoothedMedianScore c (x - y) =
      (1 / (2 * c)) * (∫ s in Set.Ioc (x - c) (x + c),
        (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) y) - 1 / 2 := by
  have hind_eq : (fun s : ℝ ↦ (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) y) =
      (Set.Ici y).indicator (fun _ ↦ (1 : ℝ)) := by
    ext s
    simp only [Set.indicator, mem_Iic, mem_Ici]
  rw [hind_eq, integral_indicator measurableSet_Ici, setIntegral_const, Measure.real, smul_eq_mul,
    mul_one, Measure.restrict_apply measurableSet_Ici, Set.inter_comm]
  have hc_ne : 2 * c ≠ 0 := by positivity
  by_cases h1 : x - y < -c
  · have hval : smoothedMedianScore c (x - y) = -(1 / 2 : ℝ) := by
      simp only [smoothedMedianScore, h1, ↓reduceIte]
    have hinter : Set.Ioc (x - c) (x + c) ∩ Set.Ici y = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hs2⟩, hys⟩
      linarith
    rw [hval, hinter, measure_empty, ENNReal.toReal_zero]
    ring
  · by_cases h2 : x - y < c
    · have hval : smoothedMedianScore c (x - y) = (x - y) / (2 * c) := by
        dsimp only [smoothedMedianScore]
        simp only [h1, h2.le, ↓reduceIte]
      have hya : x - c < y := by linarith
      have hyb : y ≤ x + c := by linarith [not_lt.mp h1]
      have hinter : Set.Ioc (x - c) (x + c) ∩ Set.Ici y = Set.Icc y (x + c) := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, hs2⟩, hys⟩ ↦ ⟨hys, hs2⟩,
          fun ⟨hys, hs2⟩ ↦ ⟨⟨hya.trans_le hys, hs2⟩, hys⟩⟩
      rw [hval, hinter, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      field_simp; ring
    · have hval : smoothedMedianScore c (x - y) = (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le (not_lt.mp h2) with heq | hgt
        · have hval' : smoothedMedianScore c (x - y) = (x - y) / (2 * c) := by
            dsimp only [smoothedMedianScore]; simp only [h1, heq.symm.le, ↓reduceIte]
          rw [hval', ← heq]; field_simp
        · dsimp only [smoothedMedianScore]; simp only [h1, not_le.mpr hgt, ↓reduceIte]
      have hya : y ≤ x - c := by linarith [not_lt.mp h2]
      have hinter : Set.Ioc (x - c) (x + c) ∩ Set.Ici y = Set.Ioc (x - c) (x + c) := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hya.trans h.1.le⟩⟩
      rw [hval, hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      field_simp; ring

private lemma rightDeriv_shiftCriterion_smoothedMedian_eq
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 < c) (x : ℝ) :
    rightDeriv (shiftCriterion Q (primitiveLoss (smoothedMedianScore c))) x =
      (1 / (2 * c)) * (∫ s in (x - c)..(x + c), cdf Q s) - 1 / 2 := by
  have hmono := monotone_smoothedMedianScore hc
  have hrc : ∀ u : ℝ, ContinuousWithinAt (smoothedMedianScore c) (Set.Ici u) u :=
    fun u ↦ (continuous_smoothedMedianScore hc).continuousAt.continuousWithinAt
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd Q hmono hrc
    (abs_smoothedMedianScore_le_half hc)
  have hx0 : x = 0 + x := (zero_add x).symm
  rw [hx0, rightDeriv_shiftCriterion_primitiveLoss_eq_integral hmono hrc hint 0 x]
  simp only [zero_add]
  have hpt : (fun y ↦ smoothedMedianScore c (x - y)) =
      fun y ↦ (1 / (2 * c)) * (∫ s in Set.Ioc (x - c) (x + c),
        (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) y) - 1 / 2 :=
    funext fun y ↦ smoothedMedianScore_sub_eq_indicator_integral hc x y
  rw [hpt]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (x - c) (x + c))
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let f : ℝ → ℝ → ℝ := fun s y ↦ (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) y
  have hf_meas : Measurable (Function.uncurry f) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      (isClosed_le continuous_snd continuous_fst).measurableSet
    have heq : Function.uncurry f = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; simp [Function.uncurry, f, Set.indicator]
    rw [heq]
    exact measurable_const.indicator hset
  have hf_int : Integrable (Function.uncurry f) (μ.prod Q) := by
    refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, f, Set.indicator]
    split_ifs <;> norm_num
  have hint_inner : Integrable (fun y ↦ ∫ s, f s y ∂μ) Q :=
    hf_int.integral_prod_right
  rw [integral_sub (hint_inner.const_mul (1 / (2 * c))) (integrable_const (1 / 2 : ℝ)),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hswap : ∫ y, (∫ s, f s y ∂μ) ∂Q = ∫ s in (x - c)..(x + c), cdf Q s := by
    rw [← MeasureTheory.integral_integral_swap (μ := μ) (ν := Q) hf_int,
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [f]
    rw [cdf_eq_real, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]
  rw [hswap]

private lemma smoothedMedianScore_odd {c : ℝ} (hc : 0 < c) (u : ℝ) :
    smoothedMedianScore c (-u) = -smoothedMedianScore c u := by
  dsimp only [smoothedMedianScore]
  rcases lt_or_ge u (-c) with h1 | h1
  · have h2 : ¬ (-u < -c) := by linarith
    have h3 : ¬ (-u ≤ c) := by linarith
    simp [h1, h2, h3]
  · rcases le_or_gt u c with h2 | h2
    · have h3 : ¬ (u < -c) := not_lt.mpr h1
      have h4 : ¬ (-u < -c) := by linarith
      have h5 : -u ≤ c := by linarith
      simp only [h3, h2, h4, h5, ↓reduceIte]
      ring
    · have h3 : ¬ (u < -c) := not_lt.mpr h1
      have h4 : ¬ (u ≤ c) := not_le.mpr h2
      have h5 : -u < -c := by linarith
      simp [h3, h4, h5]

/-- **Equation `(56)`** (Ferger `arXiv:2311.17623v1`, Section 5, `Example 5`,
line 769): when `Q` is symmetric at `0`, `0 ∈ argminSet M` and
`D^+ M(x) = (1 / (2 c)) ∫_{x - c}^{x + c} F(s) ds - 1 / 2` for the smoothed median score `φ_c`. -/
theorem rightDeriv_shiftCriterion_smoothedMedian
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hsymm : Q.IsNegInvariant)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 ∈ argminSet (shiftCriterion Q (primitiveLoss (smoothedMedianScore c))) ∧
      rightDeriv (shiftCriterion Q (primitiveLoss (smoothedMedianScore c))) x =
        (1 / (2 * c)) * (∫ s in (x - c)..(x + c), cdf Q s) - 1 / 2 := by
  have hmono := monotone_smoothedMedianScore hc
  have hrc : ∀ u : ℝ, ContinuousWithinAt (smoothedMedianScore c) (Set.Ici u) u :=
    fun u ↦ (continuous_smoothedMedianScore hc).continuousAt.continuousWithinAt
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd Q hmono hrc
    (abs_smoothedMedianScore_le_half hc)
  have hsymm0 : (Q.map (fun s : ℝ ↦ s - 0)).IsNegInvariant := by
    simpa [sub_zero] using hsymm
  exact ⟨mem_argminSet_of_symm (convexOn_primitiveLoss hmono)
    (even_primitiveLoss_of_odd (smoothedMedianScore_odd hc)) hint hsymm0,
    rightDeriv_shiftCriterion_smoothedMedian_eq hc x⟩

/-- **Example 5 Gaussian integral check** (`supremal.tex`, Section 5, lines 773–778):
`∫ s in (x - c)..(x + c), Φ(s) = (x + c) Φ(x + c) - (x - c) Φ(x - c) + ϕ(x + c) - ϕ(x - c)`. -/
theorem integral_cdf_gaussianZeroOne_sub_add (x c : ℝ) :
    ∫ s in (x - c)..(x + c), cdf (gaussianReal 0 1) s =
      (x + c) * cdf (gaussianReal 0 1) (x + c) - (x - c) * cdf (gaussianReal 0 1) (x - c) +
        gaussianPDFReal 0 1 (x + c) - gaussianPDFReal 0 1 (x - c) := by
  have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_cdf_gaussianZeroOne u).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_gaussianPrimitive u) (hΦ_cont.intervalIntegrable _ _)]
  ring

/-- **Example 5 (`c ↓ 0` limit)** (Ferger `arXiv:2311.17623v1`, Section 5, line 780): at any
continuity point `x` of `F = cdf Q`,
`(1 / (2 c)) ∫_{x - c}^{x + c} F(s) ds - 1 / 2 → F(x) - 1 / 2` as `c ↓ 0`. Here
`(hcont : ContinuousAt (cdf Q) x)` supplies the continuity assumption at `x` needed for
convergence to `F(x) - 1 / 2` (failing at jump discontinuities of `F`; see
`counterexample_smoothedMedian_limit_discontinuous` in `ErrataCounterexamples.lean`). -/
theorem tendsto_smoothedMedian_rightDeriv_nhdsGT_zero
    {Q : Measure ℝ} {x : ℝ} (hcont : ContinuousAt (cdf Q) x) :
    Tendsto (fun c : ℝ ↦ (1 / (2 * c)) * (∫ s in (x - c)..(x + c), cdf Q s) - 1 / 2)
      (𝓝[>] 0) (𝓝 (cdf Q x - 1 / 2)) := by
  suffices hmain : Tendsto (fun c : ℝ ↦ (1 / (2 * c)) * (∫ s in (x - c)..(x + c), cdf Q s))
      (𝓝[>] 0) (𝓝 (cdf Q x)) from hmain.sub_const (1 / 2 : ℝ)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun c hc_gt hc_dist ↦ ?_⟩
  rw [mem_Ioi] at hc_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hc_gt] at hc_dist
  have hle_ab : x - c ≤ x + c := by linarith
  have hbound : ∀ s ∈ Set.Icc (x - c) (x + c),
      cdf Q x - ε / 2 ≤ cdf Q s ∧ cdf Q s ≤ cdf Q x + ε / 2 := fun s hs ↦ by
    rw [mem_Icc] at hs
    have hdiff := hball
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [Real.dist_eq, abs_lt] at hdiff
    exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
  have hlow : ∫ _ in (x - c)..(x + c), (cdf Q x - ε / 2) ≤
      ∫ s in (x - c)..(x + c), cdf Q s :=
    intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const
      (monotone_cdf Q).intervalIntegrable fun s hs ↦ (hbound s hs).1
  have hhigh : ∫ s in (x - c)..(x + c), cdf Q s ≤
      ∫ _ in (x - c)..(x + c), (cdf Q x + ε / 2) :=
    intervalIntegral.integral_mono_on hle_ab (monotone_cdf Q).intervalIntegrable
      intervalIntegrable_const fun s hs ↦ (hbound s hs).2
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show x + c - (x - c) = 2 * c by ring] at hlow hhigh
  have hc2_pos : 0 < 2 * c := by positivity
  have hc2_ne : (2 * c) ≠ 0 := hc2_pos.ne'
  have h1 : cdf Q x - ε / 2 ≤ (1 / (2 * c)) * ∫ s in (x - c)..(x + c), cdf Q s := by
    have := mul_le_mul_of_nonneg_left hlow (one_div_nonneg.mpr hc2_pos.le)
    rw [one_div] at this ⊢
    exact (inv_mul_cancel_left₀ hc2_ne _).symm.trans_le this
  have h2 : (1 / (2 * c)) * ∫ s in (x - c)..(x + c), cdf Q s ≤ cdf Q x + ε / 2 := by
    have := mul_le_mul_of_nonneg_left hhigh (one_div_nonneg.mpr hc2_pos.le)
    rw [one_div] at this ⊢
    exact this.trans_eq (inv_mul_cancel_left₀ hc2_ne _)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Example5SmoothedMedian

/-! ### 8. Example 6: Huber M-estimator (`Example 6`, lines 786–797) -/

section Example6Huber

/-- Huber score function `φ(u) = max(-c, min(u, c))` (`Example 6`, `c > 0`, correcting the
first-branch display typo `u < c` in `supremal.tex` line 789 to `u < -c`). -/
def huberScore (c u : ℝ) : ℝ :=
  if u < -c then -c else if u ≤ c then u else c

/-- Identification of `huberScore c` with `ProbabilityTheory.huberDeriv c` for `0 ≤ c`. -/
theorem huberScore_eq_huberDeriv {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    huberScore c u = ProbabilityTheory.huberDeriv c u := by
  rw [ProbabilityTheory.huberDeriv_def]
  dsimp only [huberScore]
  split_ifs with h1 h2
  · rw [max_eq_left h1.le, min_eq_right (by linarith)]
  · rw [max_eq_right (not_lt.mp h1), min_eq_right h2]
  · rw [max_eq_right (not_lt.mp h1), min_eq_left (not_le.mp h2).le]

private lemma huberScore_eq_mul_smoothedMedianScore {c : ℝ} (hc : 0 < c) (u : ℝ) :
    huberScore c u = 2 * c * smoothedMedianScore c u := by
  have hc_ne : 2 * c ≠ 0 := by positivity
  dsimp only [huberScore, smoothedMedianScore]
  split_ifs with h1 h2
  · ring
  · field_simp
  · ring

/-- **Example 6** (Ferger `arXiv:2311.17623v1`, Section 5, lines 786–797): when `Q` is symmetric
at `0`, `0 ∈ argminSet M` and the unnumbered display on lines 794–796 gives
`D^+ M(x) = ∫_{x - c}^{x + c} F(s) ds - c` for the Huber score (`c > 0`). -/
theorem rightDeriv_shiftCriterion_huber
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hsymm : Q.IsNegInvariant)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 ∈ argminSet (shiftCriterion Q (primitiveLoss (huberScore c))) ∧
      rightDeriv (shiftCriterion Q (primitiveLoss (huberScore c))) x =
        (∫ s in (x - c)..(x + c), cdf Q s) - c := by
  have hfun : huberScore c = fun u ↦ 2 * c * smoothedMedianScore c u :=
    funext (huberScore_eq_mul_smoothedMedianScore hc)
  have hmono : Monotone (huberScore c) := fun _ _ hab ↦ by
    rw [huberScore_eq_huberDeriv hc.le, huberScore_eq_huberDeriv hc.le]
    exact ProbabilityTheory.monotone_huberDeriv c hab
  have hcont : Continuous (huberScore c) := by
    rw [show huberScore c =
      ProbabilityTheory.huberDeriv c from funext (huberScore_eq_huberDeriv hc.le)]
    exact ProbabilityTheory.continuous_huberDeriv c
  have hrc : ∀ u : ℝ, ContinuousWithinAt (huberScore c) (Set.Ici u) u :=
    fun u ↦ hcont.continuousAt.continuousWithinAt
  have hbdd : ∀ u : ℝ, |huberScore c u| ≤ c := fun u ↦ by
    rw [huberScore_eq_huberDeriv hc.le]
    exact ProbabilityTheory.abs_huberDeriv_le hc.le u
  have hodd : ∀ u : ℝ, huberScore c (-u) = -huberScore c u := fun u ↦ by
    rw [huberScore_eq_huberDeriv hc.le, huberScore_eq_huberDeriv hc.le]
    exact ProbabilityTheory.huberDeriv_neg hc.le u
  have hsymm0 : (Q.map (fun s : ℝ ↦ s - 0)).IsNegInvariant := by
    simpa [sub_zero] using hsymm
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd Q hmono hrc hbdd
  refine ⟨mem_argminSet_of_symm (convexOn_primitiveLoss hmono) (even_primitiveLoss_of_odd hodd)
    hint hsymm0, ?_⟩
  have hsm_rc : ∀ u : ℝ, ContinuousWithinAt (smoothedMedianScore c) (Set.Ici u) u :=
    fun u ↦ (continuous_smoothedMedianScore hc).continuousAt.continuousWithinAt
  have hsm_int := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd Q
    (monotone_smoothedMedianScore hc) hsm_rc (abs_smoothedMedianScore_le_half hc)
  have hsm_eq := rightDeriv_shiftCriterion_smoothedMedian_eq (Q := Q) hc x
  have hx0 : x = 0 + x := (zero_add x).symm
  rw [hx0, rightDeriv_shiftCriterion_primitiveLoss_eq_integral (monotone_smoothedMedianScore hc)
    hsm_rc hsm_int 0 x] at hsm_eq
  rw [hx0, rightDeriv_shiftCriterion_primitiveLoss_eq_integral hmono hrc hint 0 x]
  simp only [zero_add, hfun] at hsm_eq ⊢
  rw [integral_const_mul, hsm_eq]
  have hc_ne : 2 * c ≠ 0 := by positivity
  field_simp

end Example6Huber

/-! ### 9. Example 7: Charbonnier / pseudo-Huber score (`Example 7`, lines 801–808) -/

section Example7Charbonnier

/-- Charbonnier / pseudo-Huber score function `φ(u) = u / √(1 + u^2)` (`Example 7`, line 802). -/
def charbonnierScore (u : ℝ) : ℝ :=
  u / Real.sqrt (1 + u ^ 2)

/-- Definitional unfolding of `charbonnierScore`. -/
theorem charbonnierScore_def (u : ℝ) :
    charbonnierScore u = u / Real.sqrt (1 + u ^ 2) := by
  simp [charbonnierScore]

private lemma hasDerivAt_charbonnierScore (u : ℝ) :
    HasDerivAt charbonnierScore (1 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
  have hdiv := (hasDerivAt_id' u).div (HasDerivAt.sqrt hsq hpos.ne') (Real.sqrt_pos.mpr hpos).ne'
  refine hdiv.congr_deriv ?_
  have hsqrt_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsqrt_ne, hpos.ne']; ring_nf; rw [Real.sq_sqrt hpos.le]; ring

private lemma monotone_charbonnierScore : Monotone charbonnierScore :=
  monotone_of_deriv_nonneg (fun u ↦ (hasDerivAt_charbonnierScore u).differentiableAt) fun u ↦ by
    rw [(hasDerivAt_charbonnierScore u).deriv]; positivity

private lemma abs_charbonnierScore_le_one (u : ℝ) : |charbonnierScore u| ≤ 1 := by
  dsimp only [charbonnierScore]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), div_le_one (Real.sqrt_pos.mpr hpos),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma hasDerivAt_sqrt_sq_add_one (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1)) (charbonnierScore u) u := by
  have hpos : 0 < u ^ 2 + 1 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (1 : ℝ)
  refine (HasDerivAt.sqrt hsq hpos.ne').congr_deriv ?_
  dsimp only [charbonnierScore]
  rw [add_comm (u ^ 2) 1]
  have hsqrt_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_ne]

/-- **Example 7** (Ferger `arXiv:2311.17623v1`, Section 5, lines 801–808): for
`φ(u) = u / √(1 + u^2)` and `Q` the uniform law on `[-1, 1]`, `argminSet M = {0}` and the
unnumbered display on line 807 gives `D^+ M(x) = (1 / 2) (√((x + 1)^2 + 1) - √((x - 1)^2 + 1))`.
-/
theorem rightDeriv_shiftCriterion_charbonnier_uniform (x : ℝ) :
    let Q : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    argminSet (shiftCriterion Q (primitiveLoss charbonnierScore)) = {0} ∧
      rightDeriv (shiftCriterion Q (primitiveLoss charbonnierScore)) x =
        (1 / 2 : ℝ) * (Real.sqrt ((x + 1) ^ 2 + 1) - Real.sqrt ((x - 1) ^ 2 + 1)) := by
  intro Q
  have : IsProbabilityMeasure Q :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hcont : Continuous charbonnierScore :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_charbonnierScore u).continuousAt
  have hrc : ∀ u : ℝ, ContinuousWithinAt charbonnierScore (Set.Ici u) u :=
    fun u ↦ hcont.continuousAt.continuousWithinAt
  have hint := hasIntegrableOneSidedDerivs_of_rightContinuous_bdd Q monotone_charbonnierScore hrc
    abs_charbonnierScore_le_one
  have hrd : ∀ z : ℝ, rightDeriv (shiftCriterion Q (primitiveLoss charbonnierScore)) z =
      (1 / 2 : ℝ) * (Real.sqrt ((z + 1) ^ 2 + 1) - Real.sqrt ((z - 1) ^ 2 + 1)) := by
    intro z
    rw [show z = 0 + z from (zero_add z).symm,
      rightDeriv_shiftCriterion_primitiveLoss_eq_integral monotone_charbonnierScore hrc hint 0 z,
      zero_add]
    dsimp only [Q]
    rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
      smul_eq_mul, intervalIntegral.integral_comp_sub_left charbonnierScore z]
    norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_sqrt_sq_add_one u)
      (hcont.intervalIntegrable (z - 1) (z + 1))]
  have hM_cvx := convexOn_shiftCriterion_primitiveLoss Q monotone_charbonnierScore hint
  have huniq : argminSet (shiftCriterion Q (primitiveLoss charbonnierScore)) = {0} := by
    refine argminSet_eq_singleton_of_rightDeriv_sign hM_cvx ?_ ?_ ?_
    · rw [hrd 0]; norm_num
    · intro t ht; rw [hrd t]; exact mul_neg_of_pos_of_neg (by norm_num)
        (sub_neg.mpr (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)))
    · intro t ht; rw [hrd t]; exact mul_pos (by norm_num)
        (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)))
  exact ⟨huniq, hrd x⟩

end Example7Charbonnier

end Papers.arxiv_2311_17623
