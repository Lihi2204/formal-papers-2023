module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carol Xuan Long, Hsiang Hsu, Wael Alghamdi,
   Flavio P. Calmon, "Arbitrariness Lies Beyond the Fairness-Accuracy Frontier",
   arXiv:2306.09425 (v1), https://arxiv.org/abs/2306.09425. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2306_09425.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Symmetric Two-Group Gaussian Mixture Threshold Classifiers (Example 2)

This module formalizes Example 2 (`\label{example 2}`, `Sections/Section3-Bounds.tex:39-44`,
`\label{fig::normal example}`) of Long, Hsu, Alghamdi, and Calmon, *Arbitrariness Lies Beyond
the Fairness-Accuracy Frontier* (`arXiv:2306.09425v1`).

## Main declarations

- `groupVar`, `gaussianThresholdError`, `gaussianThresholdMeanEO`: group variance, overall
  classification error probability, and Mean Equalized Odds (`\label{eq::EO}`) for threshold
  classifiers `Ŷ = 𝟙{X > t}` on a symmetric two-group Gaussian mixture.
- `gaussianThresholdError_even`, `gaussianThresholdMeanEO_even`: reflection symmetry around `t = 0`.
- `gaussianThresholdError_strictly_increasing_nonneg`, `gaussianThresholdError_unique_min_zero`:
  strict monotonicity on `[0, ∞)` and uniqueness of the unconstrained optimal threshold `t = 0`.
- `exists_two_distinct_fair_optimal_thresholds`, `example_two_fair_optimal_thresholds_concrete`:
  splitting of the unique unconstrained optimal threshold into two symmetric constrained-optimal
  thresholds `±t_star` (`t_star > 0`) under `Mean EO ≤ τ`, instantiated on `μ = (1 / 2, 1)`,
  `σ = (1, 1 / 2)`, and `τ = 1 / 10`.
- `gaussianMixtureJointMeasure`, `gaussianThresholdMeanEO_eq_meanEO`: exact identification of
  `gaussianThresholdMeanEO` with `meanEO` on the four-component product law.

## Source correspondence

- `Sections/Section3-Bounds.tex:39-44` (`\label{example 2}`, `\label{fig::normal example}`):
  all declarations in this module.
-/

public section

namespace Papers.arxiv_2306_09425

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

section ExampleTwo

/-- Variance `σ(s)²` as a nonnegative real for sensitive group `s : Bool`. -/
@[expose] def groupVar (σ : Bool → ℝ) (s : Bool) : ℝ≥0 :=
  ⟨(σ s) ^ 2, sq_nonneg (σ s)⟩

private theorem groupVar_ne_zero {σ : Bool → ℝ} {s : Bool} (hσ : 0 < σ s) :
    groupVar σ s ≠ 0 := by
  intro h
  exact ne_of_gt (sq_pos_of_pos hσ) (congrArg NNReal.toReal h)

/-- Overall probability of error at threshold `t : ℝ` (`Ŷ = 𝟙{X > t}`) for the symmetric
two-group Gaussian mixture `X | (Y = true, S = s) ~ 𝒩(μ s, σ s ^ 2)`,
`X | (Y = false, S = s) ~ 𝒩(-μ s, σ s ^ 2)` with equal group-label priors `1 / 4`
(Example 2, `\label{example 2}`, `\label{fig::normal example}`). -/
@[expose] noncomputable def gaussianThresholdError (μ σ : Bool → ℝ) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    (((gaussianReal (μ false) (groupVar σ false)).real (Set.Iic t) +
      (gaussianReal (-μ false) (groupVar σ false)).real (Set.Ioi t)) +
     ((gaussianReal (μ true) (groupVar σ true)).real (Set.Iic t) +
      (gaussianReal (-μ true) (groupVar σ true)).real (Set.Ioi t)))

theorem gaussianThresholdError_def (μ σ : Bool → ℝ) (t : ℝ) :
    gaussianThresholdError μ σ t =
      (1 / 4 : ℝ) *
        (((gaussianReal (μ false) (groupVar σ false)).real (Set.Iic t) +
          (gaussianReal (-μ false) (groupVar σ false)).real (Set.Ioi t)) +
         ((gaussianReal (μ true) (groupVar σ true)).real (Set.Iic t) +
          (gaussianReal (-μ true) (groupVar σ true)).real (Set.Ioi t))) := rfl

/-- Mean Equalized Odds (`\label{eq::EO}`) at threshold `t : ℝ` (`Ŷ = 𝟙{X > t}`) for the
symmetric two-group Gaussian mixture of Example 2. -/
@[expose] noncomputable def gaussianThresholdMeanEO (μ σ : Bool → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (|(gaussianReal (μ false) (groupVar σ false)).real (Set.Ioi t) -
      (gaussianReal (μ true) (groupVar σ true)).real (Set.Ioi t)| +
     |(gaussianReal (-μ false) (groupVar σ false)).real (Set.Ioi t) -
      (gaussianReal (-μ true) (groupVar σ true)).real (Set.Ioi t)|)

theorem gaussianThresholdMeanEO_def (μ σ : Bool → ℝ) (t : ℝ) :
    gaussianThresholdMeanEO μ σ t =
      (1 / 2 : ℝ) *
        (|(gaussianReal (μ false) (groupVar σ false)).real (Set.Ioi t) -
          (gaussianReal (μ true) (groupVar σ true)).real (Set.Ioi t)| +
         |(gaussianReal (-μ false) (groupVar σ false)).real (Set.Ioi t) -
          (gaussianReal (-μ true) (groupVar σ true)).real (Set.Ioi t)|) := rfl

theorem gaussianThresholdMeanEO_nonneg (μ σ : Bool → ℝ) (t : ℝ) :
    0 ≤ gaussianThresholdMeanEO μ σ t := by
  rw [gaussianThresholdMeanEO_def]
  positivity

private theorem gaussianReal_Ioi_neg_eq_Iic (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal (-m) v).real (Set.Ioi (-t)) = (gaussianReal m v).real (Set.Iic t) := by
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (-t) = Set.Iio t := by
    ext x
    simp
  have hiic : gaussianReal m v (Set.Iio t) = gaussianReal m v (Set.Iic t) := by
    have hdisj : Disjoint (Set.Iio t) {t} := Set.disjoint_singleton_right.mpr (lt_irrefl t)
    rw [← Set.Iio_union_right, measure_union hdisj (measurableSet_singleton t),
      measure_singleton t, add_zero]
  rw [Measure.real_def, Measure.real_def, ← gaussianReal_map_neg,
    Measure.map_apply measurable_neg measurableSet_Ioi, hpre, hiic]

private theorem gaussianReal_Iic_neg_eq_Ioi (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal (-m) v).real (Set.Iic (-t)) = (gaussianReal m v).real (Set.Ioi t) := by
  have h := gaussianReal_Ioi_neg_eq_Iic (-m) hv (-t)
  simpa using h.symm

private theorem gaussianReal_Iic_add_Ioi (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    (gaussianReal m v).real (Set.Iic t) + (gaussianReal m v).real (Set.Ioi t) = 1 := by
  have huniv : (gaussianReal m v).real Set.univ = 1 := probReal_univ
  rw [← Set.Iic_union_Ioi (a := t),
    measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi] at huniv
  exact huniv

/-- Reflection symmetry of the classification error curve around `t = 0` (`fig::normal example`). -/
theorem gaussianThresholdError_even (μ σ : Bool → ℝ) (hσ : ∀ s, 0 < σ s) (t : ℝ) :
    gaussianThresholdError μ σ (-t) = gaussianThresholdError μ σ t := by
  have h1 := gaussianReal_Iic_neg_eq_Ioi (-μ false) (groupVar_ne_zero (hσ false)) t
  have h2 := gaussianReal_Iic_neg_eq_Ioi (-μ true) (groupVar_ne_zero (hσ true)) t
  rw [neg_neg] at h1 h2
  rw [gaussianThresholdError_def, gaussianThresholdError_def,
    gaussianReal_Ioi_neg_eq_Iic (μ false) (groupVar_ne_zero (hσ false)) t, h1,
    gaussianReal_Ioi_neg_eq_Iic (μ true) (groupVar_ne_zero (hσ true)) t, h2]
  ring

/-- Reflection symmetry of the Mean EO curve around `t = 0` (`fig::normal example`). -/
theorem gaussianThresholdMeanEO_even (μ σ : Bool → ℝ) (hσ : ∀ s, 0 < σ s) (t : ℝ) :
    gaussianThresholdMeanEO μ σ (-t) = gaussianThresholdMeanEO μ σ t := by
  have h1 : ∀ s : Bool, (gaussianReal (μ s) (groupVar σ s)).real (Set.Ioi (-t)) =
      1 - (gaussianReal (-μ s) (groupVar σ s)).real (Set.Ioi t) := by
    intro s
    have h0 := gaussianReal_Ioi_neg_eq_Iic (-μ s) (groupVar_ne_zero (hσ s)) t
    rw [neg_neg] at h0
    linarith [gaussianReal_Iic_add_Ioi (-μ s) (groupVar σ s) t]
  have h2 : ∀ s : Bool, (gaussianReal (-μ s) (groupVar σ s)).real (Set.Ioi (-t)) =
      1 - (gaussianReal (μ s) (groupVar σ s)).real (Set.Ioi t) := by
    intro s
    have h0 := gaussianReal_Ioi_neg_eq_Iic (μ s) (groupVar_ne_zero (hσ s)) t
    linarith [gaussianReal_Iic_add_Ioi (μ s) (groupVar σ s) t]
  rw [gaussianThresholdMeanEO_def, gaussianThresholdMeanEO_def, h1 false, h1 true, h2 false,
    h2 true]
  have ha : |(1 - (gaussianReal (-μ false) (groupVar σ false)).real (Set.Ioi t)) -
      (1 - (gaussianReal (-μ true) (groupVar σ true)).real (Set.Ioi t))| =
      |(gaussianReal (-μ false) (groupVar σ false)).real (Set.Ioi t) -
        (gaussianReal (-μ true) (groupVar σ true)).real (Set.Ioi t)| := by
    rw [← abs_neg]
    congr 1
    ring
  have hb : |(1 - (gaussianReal (μ false) (groupVar σ false)).real (Set.Ioi t)) -
      (1 - (gaussianReal (μ true) (groupVar σ true)).real (Set.Ioi t))| =
      |(gaussianReal (μ false) (groupVar σ false)).real (Set.Ioi t) -
        (gaussianReal (μ true) (groupVar σ true)).real (Set.Ioi t)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [ha, hb, add_comm]

private theorem gaussianPDFReal_lt_of_pos {m : ℝ} (hm : 0 < m) {v : ℝ≥0} (hv : v ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal (-m) v x < gaussianPDFReal m v x := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpref : 0 < (√(2 * π * v))⁻¹ := by positivity
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpref
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

private theorem gaussianReal_real_eq_setIntegral (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    (gaussianReal m v).real s = ∫ x in s, gaussianPDFReal m v x := by
  rw [Measure.real_def, gaussianReal_apply_eq_integral m hv s, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x ↦ gaussianPDFReal_nonneg m v x

private theorem gaussianReal_Ioc_neg_lt {m : ℝ} (hm : 0 < m) {v : ℝ≥0} (hv : v ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    (gaussianReal (-m) v).real (Set.Ioc t₁ t₂) < (gaussianReal m v).real (Set.Ioc t₁ t₂) := by
  rw [gaussianReal_real_eq_setIntegral (-m) hv, gaussianReal_real_eq_setIntegral m hv,
    ← sub_pos, ← integral_sub (integrable_gaussianPDFReal m v).integrableOn
      (integrable_gaussianPDFReal (-m) v).integrableOn]
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun x ↦ gaussianPDFReal m v x - gaussianPDFReal (-m) v x) ∩
        Set.Ioc t₁ t₂ = Set.Ioc t₁ t₂ := by
      ext x
      simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      intro hx
      exact ne_of_gt (sub_pos.mpr (gaussianPDFReal_lt_of_pos hm hv (lt_of_le_of_lt ht₁ hx.1)))
    rw [hsupp, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx ↦
      sub_nonneg.mpr (le_of_lt (gaussianPDFReal_lt_of_pos hm hv (lt_of_le_of_lt ht₁ hx.1)))
  · exact ((integrable_gaussianPDFReal m v).sub (integrable_gaussianPDFReal (-m) v)).integrableOn

private theorem group_error_strictMonoOn_nonneg {m : ℝ} (hm : 0 < m) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMonoOn (fun t ↦ (gaussianReal m v).real (Set.Iic t) +
      (gaussianReal (-m) v).real (Set.Ioi t)) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  have h1 : (gaussianReal m v).real (Set.Iic t₂) =
      (gaussianReal m v).real (Set.Iic t₁) + (gaussianReal m v).real (Set.Ioc t₁ t₂) := by
    rw [← Set.Iic_union_Ioc_eq_Iic (le_of_lt ht),
      measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  have h2 : (gaussianReal (-m) v).real (Set.Ioi t₁) =
      (gaussianReal (-m) v).real (Set.Ioc t₁ t₂) + (gaussianReal (-m) v).real (Set.Ioi t₂) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_of_lt ht),
      measureReal_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
  have hlt := gaussianReal_Ioc_neg_lt hm hv ht₁ ht
  linarith

/-- On `[0, ∞)`, the classification error probability of threshold `t` is strictly increasing
(`fig::normal example`, Right, blue curve). -/
theorem gaussianThresholdError_strictly_increasing_nonneg (μ σ : Bool → ℝ)
    (hμ : ∀ s, 0 < μ s) (hσ : ∀ s, 0 < σ s) :
    StrictMonoOn (gaussianThresholdError μ σ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  rw [gaussianThresholdError_def, gaussianThresholdError_def]
  have hf := group_error_strictMonoOn_nonneg (hμ false) (groupVar_ne_zero (hσ false)) ht₁ ht₂ ht
  have ht' := group_error_strictMonoOn_nonneg (hμ true) (groupVar_ne_zero (hσ true)) ht₁ ht₂ ht
  linarith

/-- Without fairness constraints, `t = 0` is the unique global minimizer of the error probability
over all `t ∈ ℝ` (`Section3-Bounds.tex:39-40`). -/
theorem gaussianThresholdError_unique_min_zero (μ σ : Bool → ℝ)
    (hμ : ∀ s, 0 < μ s) (hσ : ∀ s, 0 < σ s) :
    (∀ t : ℝ, gaussianThresholdError μ σ 0 ≤ gaussianThresholdError μ σ t) ∧
    (∀ t : ℝ, gaussianThresholdError μ σ t ≤ gaussianThresholdError μ σ 0 → t = 0) := by
  have hmono := gaussianThresholdError_strictly_increasing_nonneg μ σ hμ hσ
  have heven := gaussianThresholdError_even μ σ hσ
  have habs_eq : ∀ t : ℝ, gaussianThresholdError μ σ |t| = gaussianThresholdError μ σ t := by
    intro t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, heven]
  refine ⟨fun t ↦ ?_, fun t hle ↦ ?_⟩
  · rw [← habs_eq t]
    rcases eq_or_lt_of_le (abs_nonneg t) with h0 | hpos
    · rw [← h0]
    · exact le_of_lt (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg t)) hpos)
  · by_contra hne
    have hpos : 0 < |t| := abs_pos.mpr hne
    have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg t)) hpos
    rw [habs_eq t] at hlt
    linarith

private theorem continuous_gaussianReal_Ioi (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous fun t : ℝ ↦ (gaussianReal m v).real (Set.Ioi t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have heq : (fun t : ℝ ↦ (gaussianReal m v).real (Set.Ioi t)) =
      fun t : ℝ ↦ ∫ x, (Set.Ioi t).indicator (gaussianPDFReal m v) x := by
    ext t
    rw [gaussianReal_real_eq_setIntegral m hv, integral_indicator measurableSet_Ioi]
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (gaussianPDFReal m v)
    (Filter.Eventually.of_forall fun t ↦
      ((stronglyMeasurable_gaussianPDFReal m v).indicator measurableSet_Ioi).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (integrable_gaussianPDFReal m v) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg
      (fun y _ ↦ gaussianPDFReal_nonneg m v y) x)]
    by_cases hx : x ∈ Set.Ioi t <;> simp [hx, gaussianPDFReal_nonneg]
  · have hae : ∀ᵐ x ∂volume, x ≠ t₀ := compl_mem_ae_iff.mpr (measure_singleton t₀)
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hnhds : Set.Ioi x ∈ 𝓝 t₀ := Ioi_mem_nhds hlt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnhds] with t ht
      have h1 : x ∉ Set.Ioi t := Set.notMem_Ioi.mpr (le_of_lt ht)
      have h2 : x ∉ Set.Ioi t₀ := Set.notMem_Ioi.mpr (le_of_lt hlt)
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have hnhds : Set.Iio x ∈ 𝓝 t₀ := Iio_mem_nhds hgt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnhds] with t ht
      have h1 : x ∈ Set.Ioi t := ht
      have h2 : x ∈ Set.Ioi t₀ := hgt
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]

private theorem continuous_gaussianThresholdMeanEO {μ σ : Bool → ℝ} (hσ : ∀ s, 0 < σ s) :
    Continuous (gaussianThresholdMeanEO μ σ) := by
  unfold gaussianThresholdMeanEO
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · exact ((continuous_gaussianReal_Ioi (μ false) (groupVar_ne_zero (hσ false))).sub
      (continuous_gaussianReal_Ioi (μ true) (groupVar_ne_zero (hσ true)))).abs
  · exact ((continuous_gaussianReal_Ioi (-μ false) (groupVar_ne_zero (hσ false))).sub
      (continuous_gaussianReal_Ioi (-μ true) (groupVar_ne_zero (hσ true)))).abs

/-- **Example 2 (`\label{example 2}`, `Section3-Bounds.tex:39-44`, `fig::normal example`)**:
When `t = 0` violates the fairness constraint `Mean EO ≤ τ` (`τ < gaussianThresholdMeanEO μ σ 0`)
and the constraint is feasible (`∃ t₁ > 0, gaussianThresholdMeanEO μ σ t₁ ≤ τ`), there exists
`t_star > 0` such that BOTH `t_star` and `-t_star` (`-t_star ≠ t_star`) satisfy the Mean EO
constraint, achieve the exact same global constrained minimum classification error, and assign
conflicting threshold predictions `decide (t < x)` on every `x ∈ Set.Ioc (-t_star) t_star`. -/
theorem exists_two_distinct_fair_optimal_thresholds {μ σ : Bool → ℝ}
    (hμ : ∀ s, 0 < μ s) (hσ : ∀ s, 0 < σ s) {τ : ℝ}
    (hzero_violates : τ < gaussianThresholdMeanEO μ σ 0)
    (hfeasible : ∃ t₁ : ℝ, 0 < t₁ ∧ gaussianThresholdMeanEO μ σ t₁ ≤ τ) :
    ∃ t_star : ℝ,
      0 < t_star ∧
      -t_star ≠ t_star ∧
      gaussianThresholdMeanEO μ σ t_star ≤ τ ∧
      gaussianThresholdMeanEO μ σ (-t_star) ≤ τ ∧
      (∀ t : ℝ, gaussianThresholdMeanEO μ σ t ≤ τ →
        gaussianThresholdError μ σ t_star ≤ gaussianThresholdError μ σ t) ∧
      gaussianThresholdError μ σ (-t_star) = gaussianThresholdError μ σ t_star ∧
      (∀ x ∈ Set.Ioc (-t_star) t_star, decide (-t_star < x) ≠ decide (t_star < x)) := by
  rcases hfeasible with ⟨t₁, ht₁_pos, ht₁_fair⟩
  let S : Set ℝ :=
    Set.Icc 0 t₁ ∩ (gaussianThresholdMeanEO μ σ) ⁻¹' Set.Iic τ
  have hS_compact : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage (continuous_gaussianThresholdMeanEO hσ))
  have hS_ne : S.Nonempty := ⟨t₁, ⟨le_of_lt ht₁_pos, le_rfl⟩, ht₁_fair⟩
  let t_star := sInf S
  have ht_mem : t_star ∈ S := hS_compact.sInf_mem hS_ne
  have ht_nonneg : 0 ≤ t_star := ht_mem.1.1
  have ht_le_t₁ : t_star ≤ t₁ := ht_mem.1.2
  have ht_fair : gaussianThresholdMeanEO μ σ t_star ≤ τ := ht_mem.2
  have ht_pos : 0 < t_star := by
    rcases eq_or_lt_of_le ht_nonneg with h0 | hpos
    · exfalso
      rw [← h0] at ht_fair
      linarith
    · exact hpos
  have hmono := gaussianThresholdError_strictly_increasing_nonneg μ σ hμ hσ
  have heven_err := gaussianThresholdError_even μ σ hσ
  have heven_eo := gaussianThresholdMeanEO_even μ σ hσ
  refine ⟨t_star, ht_pos, by linarith, ht_fair, ?_, ?_, heven_err t_star, ?_⟩
  · rw [heven_eo]
    exact ht_fair
  · intro t ht
    have habs_fair : gaussianThresholdMeanEO μ σ |t| ≤ τ := by
      rcases le_total 0 t with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rwa [abs_of_nonpos h0, heven_eo]
    have habs_err : gaussianThresholdError μ σ |t| = gaussianThresholdError μ σ t := by
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, heven_err]
    rw [← habs_err]
    have ht_le_abs : t_star ≤ |t| := by
      by_cases hle1 : |t| ≤ t₁
      · exact csInf_le hS_compact.bddBelow ⟨⟨abs_nonneg t, hle1⟩, habs_fair⟩
      · linarith
    rcases eq_or_lt_of_le ht_le_abs with heq | hlt
    · rw [heq]
    · exact le_of_lt (hmono (Set.mem_Ici.mpr ht_nonneg) (Set.mem_Ici.mpr (abs_nonneg t)) hlt)
  · intro x hx
    simp only [Set.mem_Ioc] at hx
    have h1 : decide (-t_star < x) = true := decide_eq_true hx.1
    have h2 : decide (t_star < x) = false := decide_eq_false (not_lt.mpr hx.2)
    rw [h1, h2]
    decide

private theorem gaussianReal_Ioi_rescale (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianReal m (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)).real (Set.Ioi t) =
      (gaussianReal 0 1).real (Set.Ioi ((t - m) / σ)) := by
  have hinv : σ⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hσ)
  have hmul_map : (gaussianReal m (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)).map (fun x : ℝ ↦ σ⁻¹ * x) =
      gaussianReal (σ⁻¹ * m) (⟨(σ⁻¹) ^ 2, sq_nonneg σ⁻¹⟩ * ⟨σ ^ 2, sq_nonneg σ⟩) :=
    gaussianReal_map_const_mul σ⁻¹
  have hmap : (gaussianReal m (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)).map (fun x : ℝ ↦ σ⁻¹ * x + (-m / σ)) =
      gaussianReal 0 1 := by
    rw [← Function.comp_def (· + (-m / σ)) (fun x : ℝ ↦ σ⁻¹ * x),
      ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
      hmul_map, gaussianReal_map_add_const]
    congr 1
    · field_simp
      ring
    · ext
      change (σ⁻¹) ^ 2 * σ ^ 2 = 1
      field_simp
  have hpre : (fun x : ℝ ↦ σ⁻¹ * x + (-m / σ)) ⁻¹' Set.Ioi ((t - m) / σ) = Set.Ioi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi]
    have hlin : σ⁻¹ * x + -m / σ = (x - m) / σ := by ring
    rw [hlin, div_lt_div_iff_of_pos_right hσ]
    constructor <;> intro h <;> linarith
  rw [Measure.real_def, Measure.real_def, ← hmap,
    Measure.map_apply ((measurable_const_mul _).add_const _) measurableSet_Ioi, hpre]

private theorem standardGaussian_Ioi_two_le :
    (gaussianReal 0 1).real (Set.Ioi 2) ≤ 1 / 15 := by
  rw [gaussianReal_real_eq_setIntegral 0 one_ne_zero]
  have hsqrt : (5 / 2 : ℝ) ≤ √(2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
    linarith
  have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hdom : ∀ x ∈ Set.Ioi (2 : ℝ),
      gaussianPDFReal 0 1 x ≤ (√(2 * π))⁻¹ * (x * Real.exp (-x ^ 2 / 2)) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h1 : Real.exp (-x ^ 2 / 2) ≤ x * Real.exp (-x ^ 2 / 2) := by
      nlinarith [Real.exp_pos (-x ^ 2 / 2)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hint_deriv : ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-x ^ 2 / 2) = Real.exp (-2) := by
    have hderiv : ∀ x ∈ Set.Ici (2 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -Real.exp (-u ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-x) x :=
        ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by ring)
      exact (h1.exp.neg).congr_deriv (by ring)
    have htend : Tendsto (fun u : ℝ ↦ -Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun u : ℝ ↦ -u ^ 2 / 2) atTop atBot := by
        have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num)
        have hneg : Tendsto (fun u : ℝ ↦ -u ^ 2) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hsq
        exact hneg.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      simpa using (Real.tendsto_exp_atBot.comp hlim).neg
    have hint_g : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) (Set.Ioi 2) volume := by
      have : (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) =
          fun x : ℝ ↦ x * Real.exp (-(1 / 2) * x ^ 2) := by
        ext x; ring_nf
      rw [this]
      exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_g htend
    simpa [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num] using hftc
  have hint_le : ∫ x in Set.Ioi (2 : ℝ), gaussianPDFReal 0 1 x ≤
      (√(2 * π))⁻¹ * Real.exp (-2) := by
    calc
      ∫ x in Set.Ioi (2 : ℝ), gaussianPDFReal 0 1 x ≤
          ∫ x in Set.Ioi (2 : ℝ), (√(2 * π))⁻¹ * (x * Real.exp (-x ^ 2 / 2)) := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn ?_
          measurableSet_Ioi hdom
        have : (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) =
            fun x : ℝ ↦ x * Real.exp (-(1 / 2) * x ^ 2) := by
          ext x; ring_nf
        exact ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
          (Filter.Eventually.of_forall fun x ↦ by ring_nf)).const_mul _ |>.integrableOn
      _ = (√(2 * π))⁻¹ * ∫ x in Set.Ioi (2 : ℝ), x * Real.exp (-x ^ 2 / 2) :=
        integral_const_mul _ _
      _ = (√(2 * π))⁻¹ * Real.exp (-2) := by rw [hint_deriv]
  have hinv_sqrt : (√(2 * π))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hinv_exp : Real.exp (-2) ≤ 1 / 6 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hprod : (√(2 * π))⁻¹ * Real.exp (-2) ≤ (2 / 5) * (1 / 6) :=
    mul_le_mul hinv_sqrt hinv_exp (le_of_lt (Real.exp_pos (-2))) (by norm_num)
  linarith

private theorem standardGaussian_Ioc_half_two_gt :
    1 / 10 < (gaussianReal 0 1).real (Set.Ioc (1 / 2) 2) := by
  have hunion : (gaussianReal 0 1).real (Set.Ioc (1 / 2) 2) =
      (gaussianReal 0 1).real (Set.Ioc (1 / 2) 1) +
        (gaussianReal 0 1).real (Set.Ioc 1 2) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2),
      measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  rw [hunion]
  have hpos2 : 0 < (gaussianReal 0 1).real (Set.Ioc 1 2) := by
    rw [gaussianReal_real_eq_setIntegral 0 one_ne_zero,
      setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (gaussianPDFReal 0 1) ∩ Set.Ioc 1 2 = Set.Ioc 1 2 := by
        ext x
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        intro _
        exact ne_of_gt (gaussianPDFReal_pos 0 1 x one_ne_zero)
      rw [hsupp, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun x _ ↦ gaussianPDFReal_nonneg 0 1 x
    · exact (integrable_gaussianPDFReal 0 1).integrableOn
  have hge1 : 1 / 10 ≤ (gaussianReal 0 1).real (Set.Ioc (1 / 2) 1) := by
    rw [gaussianReal_real_eq_setIntegral 0 one_ne_zero]
    have hsqrt : √(2 * π) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have hpi : π < 4 := Real.pi_lt_four
      linarith
    have hexp_half : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have hlt : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith
    have hlow : ∀ x ∈ Set.Ioc (1 / 2 : ℝ) 1, 1 / 5 ≤ gaussianPDFReal 0 1 x := by
      intro x hx
      simp only [Set.mem_Ioc] at hx
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hsq : -(1 / 2 : ℝ) ≤ -x ^ 2 / 2 := by nlinarith [hx.1, hx.2]
      have hexp_x : (3 / 5 : ℝ) ≤ Real.exp (-x ^ 2 / 2) :=
        hexp_half.trans (Real.exp_le_exp.mpr hsq)
      have hinv_s : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (by positivity), inv_div, div_one]
        exact hsqrt
      nlinarith
    calc
      (1 / 10 : ℝ) = ∫ _ in Set.Ioc (1 / 2 : ℝ) 1, (1 / 5 : ℝ) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      _ ≤ ∫ x in Set.Ioc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hlow
  linarith

/-- Concrete instantiation of Example 2 (`Section3-Bounds.tex:39-44`, `fig::normal example`) for
`μ = (1 / 2, 1)`, `σ = (1, 1 / 2)`, and fairness threshold `τ = 1 / 10`: `t = 0` violates
`Mean EO ≤ 1 / 10` whereas `t₁ = 3 / 2` satisfies `Mean EO ≤ 1 / 10`, yielding two distinct
symmetric optimal fair thresholds `±t_star`. -/
theorem example_two_fair_optimal_thresholds_concrete :
    let μ : Bool → ℝ := fun s ↦ if s then 1 else 1 / 2
    let σ : Bool → ℝ := fun s ↦ if s then 1 / 2 else 1
    ∃ t_star : ℝ,
      0 < t_star ∧
      -t_star ≠ t_star ∧
      gaussianThresholdMeanEO μ σ t_star ≤ 1 / 10 ∧
      gaussianThresholdMeanEO μ σ (-t_star) ≤ 1 / 10 ∧
      (∀ t : ℝ, gaussianThresholdMeanEO μ σ t ≤ 1 / 10 →
        gaussianThresholdError μ σ t_star ≤ gaussianThresholdError μ σ t) ∧
      gaussianThresholdError μ σ (-t_star) = gaussianThresholdError μ σ t_star ∧
      (∀ x ∈ Set.Ioc (-t_star) t_star, decide (-t_star < x) ≠ decide (t_star < x)) := by
  intro μ σ
  have hμ : ∀ s, 0 < μ s := fun s ↦ by cases s <;> simp [μ]
  have hσ : ∀ s, 0 < σ s := fun s ↦ by cases s <;> simp [σ]
  refine exists_two_distinct_fair_optimal_thresholds hμ hσ ?_ ⟨3 / 2, by norm_num, ?_⟩
  · rw [gaussianThresholdMeanEO_def]
    have h0f : (gaussianReal (μ false) (groupVar σ false)).real (Set.Ioi 0) =
        (gaussianReal 0 1).real (Set.Ioi (-1 / 2)) := by
      have hr := gaussianReal_Ioi_rescale (1 / 2) zero_lt_one 0
      dsimp only [μ, σ, groupVar]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hr]
      norm_num
    have h0t : (gaussianReal (μ true) (groupVar σ true)).real (Set.Ioi 0) =
        (gaussianReal 0 1).real (Set.Ioi (-2)) := by
      have hr := gaussianReal_Ioi_rescale 1 (by norm_num : (0 : ℝ) < 1 / 2) 0
      dsimp only [μ, σ, groupVar]
      simp only [↓reduceIte]
      rw [hr]
      norm_num
    have h0nf : (gaussianReal (-μ false) (groupVar σ false)).real (Set.Ioi 0) =
        1 - (gaussianReal 0 1).real (Set.Ioi (-1 / 2)) := by
      have hneg := gaussianReal_Ioi_neg_eq_Iic (μ false) (groupVar_ne_zero (hσ false)) 0
      simp only [neg_zero] at hneg
      linarith [gaussianReal_Iic_add_Ioi (μ false) (groupVar σ false) 0, h0f]
    have h0nt : (gaussianReal (-μ true) (groupVar σ true)).real (Set.Ioi 0) =
        1 - (gaussianReal 0 1).real (Set.Ioi (-2)) := by
      have hneg := gaussianReal_Ioi_neg_eq_Iic (μ true) (groupVar_ne_zero (hσ true)) 0
      simp only [neg_zero] at hneg
      linarith [gaussianReal_Iic_add_Ioi (μ true) (groupVar σ true) 0, h0t]
    have hdiff : (gaussianReal 0 1).real (Set.Ioi (-2)) -
        (gaussianReal 0 1).real (Set.Ioi (-1 / 2)) =
        (gaussianReal 0 1).real (Set.Ioc (1 / 2) 2) := by
      have h2 : (gaussianReal 0 1).real (Set.Ioi (-2)) =
          (gaussianReal 0 1).real (Set.Iic 2) := by
        simpa using gaussianReal_Ioi_neg_eq_Iic 0 one_ne_zero 2
      have h1 : (gaussianReal 0 1).real (Set.Ioi (-1 / 2)) =
          (gaussianReal 0 1).real (Set.Iic (1 / 2)) := by
        have := gaussianReal_Ioi_neg_eq_Iic 0 one_ne_zero (1 / 2)
        rw [neg_zero] at this
        have hneg : -(1 / 2 : ℝ) = -1 / 2 := by ring
        rw [hneg] at this
        exact this
      rw [h2, h1, ← Set.Iic_union_Ioc_eq_Iic (by norm_num : (1 / 2 : ℝ) ≤ 2),
        measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
      ring
    rw [h0f, h0t, h0nf, h0nt]
    have hle : (gaussianReal 0 1).real (Set.Ioi (-1 / 2)) ≤
        (gaussianReal 0 1).real (Set.Ioi (-2)) := by
      linarith [standardGaussian_Ioc_half_two_gt]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith [standardGaussian_Ioc_half_two_gt]
  · rw [gaussianThresholdMeanEO_def]
    have h1f : (gaussianReal (μ false) (groupVar σ false)).real (Set.Ioi (3 / 2)) =
        (gaussianReal 0 1).real (Set.Ioi 1) := by
      have hr := gaussianReal_Ioi_rescale (1 / 2) zero_lt_one (3 / 2)
      dsimp only [μ, σ, groupVar]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hr]
      norm_num
    have h1t : (gaussianReal (μ true) (groupVar σ true)).real (Set.Ioi (3 / 2)) =
        (gaussianReal 0 1).real (Set.Ioi 1) := by
      have hr := gaussianReal_Ioi_rescale 1 (by norm_num : (0 : ℝ) < 1 / 2) (3 / 2)
      dsimp only [μ, σ, groupVar]
      simp only [↓reduceIte]
      rw [hr]
      norm_num
    have h1nf : (gaussianReal (-μ false) (groupVar σ false)).real (Set.Ioi (3 / 2)) =
        (gaussianReal 0 1).real (Set.Ioi 2) := by
      have hr := gaussianReal_Ioi_rescale (-(1 / 2)) zero_lt_one (3 / 2)
      dsimp only [μ, σ, groupVar]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hr]
      norm_num
    have h1nt : (gaussianReal (-μ true) (groupVar σ true)).real (Set.Ioi (3 / 2)) =
        (gaussianReal 0 1).real (Set.Ioi 5) := by
      have hr := gaussianReal_Ioi_rescale (-1) (by norm_num : (0 : ℝ) < 1 / 2) (3 / 2)
      dsimp only [μ, σ, groupVar]
      simp only [↓reduceIte]
      rw [hr]
      norm_num
    rw [h1f, h1t, sub_self, abs_zero, zero_add, h1nf, h1nt]
    have h5_nonneg : 0 ≤ (gaussianReal 0 1).real (Set.Ioi 5) := measureReal_nonneg
    have h5_le_2 : (gaussianReal 0 1).real (Set.Ioi 5) ≤ (gaussianReal 0 1).real (Set.Ioi 2) :=
      measureReal_mono (Set.Ioi_subset_Ioi (by norm_num))
    rw [abs_of_nonneg (by linarith)]
    linarith [standardGaussian_Ioi_two_le]

/-- Joint law of the symmetric two-group Gaussian mixture `(S, Y, X)` from Example 2. -/
noncomputable def gaussianMixtureJointMeasure (μ σ : Bool → ℝ) :
    Measure (Bool × Bool × ℝ) :=
  (1 / 4 : ℝ≥0∞) •
    ((Measure.dirac false).prod
      ((Measure.dirac true).prod (gaussianReal (μ false) (groupVar σ false))) +
     (Measure.dirac false).prod
      ((Measure.dirac false).prod (gaussianReal (-μ false) (groupVar σ false))) +
     (Measure.dirac true).prod
      ((Measure.dirac true).prod (gaussianReal (μ true) (groupVar σ true))) +
     (Measure.dirac true).prod
      ((Measure.dirac false).prod (gaussianReal (-μ true) (groupVar σ true))))

instance instIsProbabilityMeasureGaussianMixtureJointMeasure (μ σ : Bool → ℝ) :
    IsProbabilityMeasure (gaussianMixtureJointMeasure μ σ) := by
  refine ⟨?_⟩
  rw [gaussianMixtureJointMeasure]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply]
  have h1 : ((Measure.dirac false).prod
      ((Measure.dirac true).prod (gaussianReal (μ false) (groupVar σ false)))) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  have h2 : ((Measure.dirac false).prod
      ((Measure.dirac false).prod (gaussianReal (-μ false) (groupVar σ false)))) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  have h3 : ((Measure.dirac true).prod
      ((Measure.dirac true).prod (gaussianReal (μ true) (groupVar σ true)))) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  have h4 : ((Measure.dirac true).prod
      ((Measure.dirac false).prod (gaussianReal (-μ true) (groupVar σ true)))) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  rw [h1, h2, h3, h4]
  norm_num only [one_div, one_add_one_eq_two, two_add_one_eq_three]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma gaussianMixture_cond_eq {μ σ : Bool → ℝ} (s y : Bool) (t : ℝ) :
    ((gaussianMixtureJointMeasure μ σ)[|
        {ω : Bool × Bool × ℝ | ω.1 = s ∧ ω.2.1 = y}]).real
        {ω : Bool × Bool × ℝ | decide (t < ω.2.2) = true} =
      (gaussianReal (if y then μ s else -μ s) (groupVar σ s)).real (Set.Ioi t) := by
  let P := gaussianMixtureJointMeasure μ σ
  let A : Set (Bool × Bool × ℝ) := {ω | ω.1 = s ∧ ω.2.1 = y}
  let B : Set (Bool × Bool × ℝ) := {ω | decide (t < ω.2.2) = true}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.inter (measurable_fst (measurableSet_singleton s))
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton y))
  have hterm : ∀ (s₀ y₀ : Bool) (m : ℝ) (v : ℝ≥0) (C : Set ℝ),
      MeasurableSet C →
      ((Measure.dirac s₀).prod ((Measure.dirac y₀).prod (gaussianReal m v)))
          (A ∩ (Set.univ ×ˢ (Set.univ ×ˢ C))) =
        if s₀ = s ∧ y₀ = y then gaussianReal m v C else 0 := by
    intro s₀ y₀ m v C _
    have hset : A ∩ (Set.univ ×ˢ (Set.univ ×ˢ C) : Set (Bool × Bool × ℝ)) =
        ({s} ×ˢ ({y} ×ˢ C)) := by
      ext ⟨a, b, r⟩
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_singleton_iff]
      tauto
    rw [hset, Measure.prod_prod, Measure.prod_prod,
      Measure.dirac_apply' _ (measurableSet_singleton s),
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hs : s₀ = s <;> by_cases hy : y₀ = y
    · subst hs hy
      simp
    · simp [hs, hy]
    · simp [hs, hy]
    · simp [hs, hy]
  have hP_eval : ∀ (C : Set ℝ), MeasurableSet C →
      P (A ∩ (Set.univ ×ˢ (Set.univ ×ˢ C))) =
        (1 / 4 : ℝ≥0∞) * gaussianReal (if y then μ s else -μ s) (groupVar σ s) C := by
    intro C hC
    simp only [P, gaussianMixtureJointMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      FunLike.coe_add, Pi.add_apply,
      hterm false true _ _ C hC, hterm false false _ _ C hC,
      hterm true true _ _ C hC, hterm true false _ _ C hC]
    cases s <;> cases y <;> simp
  have hPA : P A = (1 / 4 : ℝ≥0∞) := by
    have h := hP_eval Set.univ MeasurableSet.univ
    have hAu : A ∩ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ) : Set (Bool × Bool × ℝ)) = A := by
      ext ⟨a, b, r⟩
      simp
    rw [hAu, measure_univ, mul_one] at h
    exact h
  have hAB : P (A ∩ B) =
      (1 / 4 : ℝ≥0∞) * gaussianReal (if y then μ s else -μ s) (groupVar σ s) (Set.Ioi t) := by
    have hBu : B = (Set.univ ×ˢ (Set.univ ×ˢ Set.Ioi t) : Set (Bool × Bool × ℝ)) := by
      ext ⟨a, b, r⟩
      simp [B]
    rw [hBu]
    exact hP_eval (Set.Ioi t) measurableSet_Ioi
  rw [Measure.real, ProbabilityTheory.cond_apply hA_meas, hPA, hAB, ← mul_assoc]
  have hinv_cancel : (1 / 4 : ℝ≥0∞)⁻¹ * (1 / 4 : ℝ≥0∞) = 1 := by
    rw [ENNReal.inv_mul_cancel] <;> norm_num
  rw [hinv_cancel, one_mul, Measure.real]

/-- Bridge between Example 2's `gaussianThresholdMeanEO` and `meanEO` on the 4-component symmetric
Gaussian mixture `gaussianMixtureJointMeasure μ σ`. -/
theorem gaussianThresholdMeanEO_eq_meanEO (μ σ : Bool → ℝ) (t : ℝ) :
    gaussianThresholdMeanEO μ σ t =
      meanEO (gaussianMixtureJointMeasure μ σ)
        (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ decide (t < ω.2.2)) := by
  rw [gaussianThresholdMeanEO_def, meanEO_def, tprGroup_def, tprGroup_def,
    fprGroup_def, fprGroup_def,
    gaussianMixture_cond_eq false true t, gaussianMixture_cond_eq true true t,
    gaussianMixture_cond_eq false false t, gaussianMixture_cond_eq true false t]
  simp

end ExampleTwo

end Papers.arxiv_2306_09425
