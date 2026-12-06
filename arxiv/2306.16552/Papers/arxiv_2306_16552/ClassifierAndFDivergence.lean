module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyu Zhong, Ravi Tandon, "Learning Fair
   Classifiers via Min-Max F-divergence Regularization", arXiv:2306.16552 (v1),
   https://arxiv.org/abs/2306.16552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Randomized Classifiers, Conditional Prediction Rates, and $F$-Divergences

This module formalizes the classifier model, group-conditional prediction distributions, and
$F$-divergence foundations from Section II and Table I of Meiyu Zhong and Ravi Tandon, *Learning
Fair Classifiers via
Min-Max F-divergence Regularization* (`arXiv:2306.16552v1`):

1. **Randomized and thresholded binary classifier model**: a randomized binary classifier on a
   feature space `α` is represented by its positive-prediction probability map `c : α → ℝ` taking
   values in `[0, 1]` (`IsProbClassifier`), with conditional label probabilities `predProbPos`
   ($\pi(1 \mid x)$) and `predProbNeg` ($\pi(0 \mid x) = 1 - \pi(1 \mid x)$) depending only on the
   feature $x$ and not on the sensitive attribute $Z$ (Equation (1)). We also define thresholded
   deterministic classifiers (`thresholdClassifier`), prove convex-combination closure
   (`isProbClassifier_sum`), and establish Bochner integrability for measurable classifiers
   (`integrable_comp_of_isProbClassifier`).
2. **Group-conditional and group-label-conditional prediction rates and distributions**: given a
   sample space `Ω` with measure `μ`, feature map `X : Ω → α`, true binary label `Y : Ω → Bool`,
   and sensitive attribute `Z : Ω → G`, we define `groupEvent`, `groupLabelEvent`, conditional
   positive prediction probabilities `condPosRate` ($\pi(1 \mid Z = i)$) and `condLabelPosRate`
   ($\pi(1 \mid Z = i, Y = y)$), their `[0, 1]` bounds, linearity under finite linear combinations
   (`condPosRate_sum`, `condLabelPosRate_sum`), and induced Bernoulli prediction distributions
   `condPredMeasure` ($\pi_i$) and `condLabelPredMeasure` ($\pi_{i, y}$).
3. **$F$-divergence expectation representation and canonical generators**: we prove automatic
   right-hand continuity at `0` for convex lower-semicontinuous functions on `[0, ∞)`
   (`tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn`), establish the Bochner expectation
   formula $D_f(P \parallel Q) = \mathbb{E}_Q[f(dP/dQ)]$ (`fDiv_eq_ofReal_integral`,
   `fDiv_toReal_eq_integral`) for general convex generators with $f(1) = 0$ (including
   sign-changing generators such as KL divergence), and define the canonical generators `klGen`,
   `chiSqGen`, `sqHellingerGen`, and `tvGen` with exact bridges to `InformationTheory.fDiv`,
   `klDiv`, `chiSqDiv`, `hellingerSq`, and `MeasureTheory.tvDist`.

## Main declarations

* `Papers.arxiv_2306_16552.IsProbClassifier`, `Papers.arxiv_2306_16552.predProbPos`,
  `Papers.arxiv_2306_16552.predProbNeg`, `Papers.arxiv_2306_16552.thresholdClassifier`,
  `Papers.arxiv_2306_16552.isProbClassifier_sum`,
  `Papers.arxiv_2306_16552.integrable_comp_of_isProbClassifier`
* `Papers.arxiv_2306_16552.groupEvent`, `Papers.arxiv_2306_16552.groupLabelEvent`,
  `Papers.arxiv_2306_16552.condPosRate`, `Papers.arxiv_2306_16552.condLabelPosRate`,
  `Papers.arxiv_2306_16552.condPosRate_sum`, `Papers.arxiv_2306_16552.condLabelPosRate_sum`,
  `Papers.arxiv_2306_16552.condPredMeasure`, `Papers.arxiv_2306_16552.condLabelPredMeasure`
* `Papers.arxiv_2306_16552.tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn`,
  `Papers.arxiv_2306_16552.fDiv_eq_ofReal_integral`,
  `Papers.arxiv_2306_16552.fDiv_toReal_eq_integral`,
  `Papers.arxiv_2306_16552.klGen`, `Papers.arxiv_2306_16552.chiSqGen`,
  `Papers.arxiv_2306_16552.sqHellingerGen`, `Papers.arxiv_2306_16552.tvGen`,
  `Papers.arxiv_2306_16552.fDiv_klGen_eq_klDiv`,
  `Papers.arxiv_2306_16552.fDiv_chiSqGen_eq_chiSqDiv`,
  `Papers.arxiv_2306_16552.fDiv_sqHellingerGen_eq_hellingerSq`,
  `Papers.arxiv_2306_16552.fDiv_tvGen_eq_tvDist`

## Source correspondence

* `main.tex`:
  Section II (, lines 89–108), Equation (1) (`main.tex:93–99`),
  Definition 1 (`main.tex:101–107`), group-conditional distributions (`main.tex:118–140, 170–171`),
  and Table I prediction threshold (`main.tex:296`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16552

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Randomized and thresholded binary classifier model -/

section ClassifierModel

variable {α : Type*}

/-- A randomized binary classifier on feature space `α`, represented by its positive-prediction
probability map `c : α → ℝ` ($\pi(1 \mid x) = P(\hat{Y} = 1 \mid X = x)$), is valid when
`c x ∈ [0, 1]` for every feature `x : α`. Notice that `c` takes only the feature `x : α` as input
and does not use the sensitive attribute $Z$. -/
@[nolint defsWithUnderscore]
def IsProbClassifier (c : α → ℝ) : Prop :=
  ∀ x, c x ∈ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsProbClassifier`. -/
theorem isProbClassifier_def (c : α → ℝ) :
    IsProbClassifier c = (∀ x, c x ∈ Set.Icc (0 : ℝ) 1) := by rfl

/-- Characterization of `IsProbClassifier` via pointwise bounds `0 ≤ c x` and `c x ≤ 1`. -/
@[simp, grind =]
theorem isProbClassifier_iff {c : α → ℝ} :
    IsProbClassifier c ↔ ∀ x, 0 ≤ c x ∧ c x ≤ 1 := by rfl

/-- Every valid probability classifier is pointwise nonnegative. -/
theorem IsProbClassifier.nonneg {c : α → ℝ} (hc : IsProbClassifier c) (x : α) :
    0 ≤ c x := (hc x).1

/-- Every valid probability classifier is pointwise bounded above by `1`. -/
theorem IsProbClassifier.le_one {c : α → ℝ} (hc : IsProbClassifier c) (x : α) :
    c x ≤ 1 := (hc x).2

/-- Every valid probability classifier maps each feature into `Set.Icc 0 1`. -/
theorem IsProbClassifier.mem_Icc {c : α → ℝ} (hc : IsProbClassifier c) (x : α) :
    c x ∈ Set.Icc (0 : ℝ) 1 := hc x

/-- A constant classifier with value `p ∈ [0, 1]` is a valid probability classifier. -/
theorem isProbClassifier_const {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbClassifier (fun _ : α ↦ p) :=
  fun _ ↦ ⟨hp0, hp1⟩

/-- Conditional probability of predicting the positive label $\hat{Y} = 1$ given feature $X = x$,
denoted $\pi(1 \mid x) = P(\hat{Y} = 1 \mid X = x)$ in Equation (1). -/
@[nolint defsWithUnderscore]
def predProbPos (c : α → ℝ) (x : α) : ℝ := c x

/-- Definitional unfolding of `predProbPos`. -/
theorem predProbPos_def (c : α → ℝ) (x : α) : predProbPos c x = c x := by rfl

/-- Evaluation of `predProbPos`. -/
@[simp, grind =]
theorem predProbPos_apply (c : α → ℝ) (x : α) : predProbPos c x = c x := by rfl

/-- Conditional probability of predicting the negative label $\hat{Y} = 0$ given feature $X = x$,
denoted $\pi(0 \mid x) = P(\hat{Y} = 0 \mid X = x) = 1 - \pi(1 \mid x)$ in Equation (1). -/
@[nolint defsWithUnderscore]
def predProbNeg (c : α → ℝ) (x : α) : ℝ := 1 - c x

/-- Definitional unfolding of `predProbNeg`. -/
theorem predProbNeg_def (c : α → ℝ) (x : α) : predProbNeg c x = 1 - c x := by rfl

/-- Evaluation of `predProbNeg`. -/
@[simp, grind =]
theorem predProbNeg_apply (c : α → ℝ) (x : α) : predProbNeg c x = 1 - c x := by rfl

/-- For every feature `x`, the negative and positive conditional prediction probabilities sum to
`1`: $\pi(0 \mid x) + \pi(1 \mid x) = 1$. -/
theorem predProbNeg_add_predProbPos (c : α → ℝ) (x : α) :
    predProbNeg c x + predProbPos c x = 1 :=
  sub_add_cancel 1 (c x)

/-- For every feature `x`, the positive and negative conditional prediction probabilities sum to
`1`: $\pi(1 \mid x) + \pi(0 \mid x) = 1$. -/
theorem predProbPos_add_predProbNeg (c : α → ℝ) (x : α) :
    predProbPos c x + predProbNeg c x = 1 :=
  add_sub_cancel (c x) 1

/-- Nonnegativity of $\pi(1 \mid x)$ for a valid probability classifier. -/
theorem predProbPos_nonneg {c : α → ℝ} (hc : IsProbClassifier c) (x : α) :
    0 ≤ predProbPos c x := hc.nonneg x

/-- Upper bound $\pi(1 \mid x) \le 1$ for a valid probability classifier. -/
theorem predProbPos_le_one {c : α → ℝ} (hc : IsProbClassifier c) (x : α) :
    predProbPos c x ≤ 1 := hc.le_one x

/-- Nonnegativity of $\pi(0 \mid x)$ for a valid probability classifier. -/
theorem predProbNeg_nonneg {c : α → ℝ} (hc : IsProbClassifier c) (x : α) :
    0 ≤ predProbNeg c x := sub_nonneg.mpr (hc.le_one x)

/-- Upper bound $\pi(0 \mid x) \le 1$ for a valid probability classifier. -/
theorem predProbNeg_le_one {c : α → ℝ} (hc : IsProbClassifier c) (x : α) :
    predProbNeg c x ≤ 1 := sub_le_self 1 (hc.nonneg x)

/-- The complementary prediction map `predProbNeg c` is also a valid probability classifier whenever
`c` is. -/
theorem isProbClassifier_predProbNeg {c : α → ℝ} (hc : IsProbClassifier c) :
    IsProbClassifier (predProbNeg c) :=
  fun x ↦ ⟨predProbNeg_nonneg hc x, predProbNeg_le_one hc x⟩

/-- **Convex-combination closure of `IsProbClassifier`**: a finite mixture
`x ↦ ∑ r ∈ s, β r * c r x` of valid probability classifiers `c r` with nonnegative weights `β r`
summing to `1` is again a valid probability classifier. -/
theorem isProbClassifier_sum {ι : Type*} (s : Finset ι) {β : ι → ℝ} {c : ι → α → ℝ}
    (hc : ∀ r ∈ s, IsProbClassifier (c r)) (hβ : ∀ r ∈ s, 0 ≤ β r)
    (hsum : ∑ r ∈ s, β r = 1) :
    IsProbClassifier (fun x ↦ ∑ r ∈ s, β r * c r x) := by
  intro x
  refine ⟨Finset.sum_nonneg fun r hr ↦ mul_nonneg (hβ r hr) ((hc r hr).nonneg x), ?_⟩
  calc ∑ r ∈ s, β r * c r x
      ≤ ∑ r ∈ s, β r * 1 := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact mul_le_mul_of_nonneg_left ((hc r hr).le_one x) (hβ r hr)
    _ = 1 := by simp [hsum]

/-- Thresholded deterministic binary classifier obtained by comparing a score `score : α → ℝ`
against a decision threshold `τ : ℝ` (such as `τ = 0.5` in Table I): predicts `1` when
`τ ≤ score x` and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def thresholdClassifier (score : α → ℝ) (τ : ℝ) (x : α) : ℝ :=
  @ite ℝ (τ ≤ score x) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `thresholdClassifier`. -/
theorem thresholdClassifier_def (score : α → ℝ) (τ : ℝ) (x : α) :
    thresholdClassifier score τ x = @ite ℝ (τ ≤ score x) (Classical.propDecidable _) 1 0 := by rfl

/-- Evaluation of `thresholdClassifier` when the score meets or exceeds the threshold. -/
theorem thresholdClassifier_of_le {score : α → ℝ} {τ : ℝ} {x : α} (h : τ ≤ score x) :
    thresholdClassifier score τ x = 1 := by
  rw [thresholdClassifier_def, ite_eq_left h]

/-- Evaluation of `thresholdClassifier` when the score lies strictly below the threshold. -/
theorem thresholdClassifier_of_gt {score : α → ℝ} {τ : ℝ} {x : α} (h : score x < τ) :
    thresholdClassifier score τ x = 0 := by
  rw [thresholdClassifier_def, ite_eq_right (not_le.mpr h)]

/-- Every thresholded deterministic classifier is a valid probability classifier. -/
theorem isProbClassifier_thresholdClassifier (score : α → ℝ) (τ : ℝ) :
    IsProbClassifier (thresholdClassifier score τ) := by
  intro x
  by_cases h : τ ≤ score x
  · rw [thresholdClassifier_of_le h]; exact ⟨zero_le_one, le_rfl⟩
  · rw [thresholdClassifier_of_gt (not_le.mp h)]; exact ⟨le_rfl, zero_le_one⟩

end ClassifierModel

section ClassifierIntegrability

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- Any `μ`-a.e. measurable probability classifier `c` on a finite measure space has Bochner
integrable composition `ω ↦ c (X ω)`. -/
theorem integrable_comp_of_isProbClassifier {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} {c : α → ℝ} (hc : IsProbClassifier c)
    (hmeas : AEMeasurable (fun ω ↦ c (X ω)) μ) :
    Integrable (fun ω ↦ c (X ω)) μ := by
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hc.nonneg (X ω))]
  exact hc.le_one (X ω)

/-- Any `μ`-a.e. measurable probability classifier `c` on a finite measure space is Bochner
integrable on every subset `s : Set Ω`. -/
theorem integrableOn_comp_of_isProbClassifier {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} {c : α → ℝ} (hc : IsProbClassifier c)
    (hmeas : AEMeasurable (fun ω ↦ c (X ω)) μ) (s : Set Ω) :
    IntegrableOn (fun ω ↦ c (X ω)) s μ :=
  (integrable_comp_of_isProbClassifier hc hmeas).integrableOn

end ClassifierIntegrability

/-! ### 2. Group-conditional and group-label-conditional prediction rates -/

section GroupEvents

variable {Ω G : Type*}

/-- The event `{ω : Ω | Z ω = i}` where the sensitive attribute `Z` takes value `i : G`. -/
@[nolint defsWithUnderscore]
def groupEvent (Z : Ω → G) (i : G) : Set Ω :=
  {ω | Z ω = i}

/-- Definitional unfolding of `groupEvent`. -/
theorem groupEvent_def (Z : Ω → G) (i : G) :
    groupEvent Z i = {ω | Z ω = i} := by rfl

/-- Membership characterization for `groupEvent`. -/
@[simp, grind =]
theorem mem_groupEvent_iff {Z : Ω → G} {i : G} {ω : Ω} :
    ω ∈ groupEvent Z i ↔ Z ω = i := by rfl

/-- The event `{ω : Ω | Z ω = i ∧ Y ω = y}` where the sensitive attribute `Z` takes value `i : G`
and the true binary label `Y` takes value `y : Bool`. -/
@[nolint defsWithUnderscore]
def groupLabelEvent (Y : Ω → Bool) (Z : Ω → G) (i : G) (y : Bool) : Set Ω :=
  {ω | Z ω = i ∧ Y ω = y}

/-- Definitional unfolding of `groupLabelEvent`. -/
theorem groupLabelEvent_def (Y : Ω → Bool) (Z : Ω → G) (i : G) (y : Bool) :
    groupLabelEvent Y Z i y = {ω | Z ω = i ∧ Y ω = y} := by rfl

/-- Membership characterization for `groupLabelEvent`. -/
@[simp, grind =]
theorem mem_groupLabelEvent_iff {Y : Ω → Bool} {Z : Ω → G} {i : G} {y : Bool} {ω : Ω} :
    ω ∈ groupLabelEvent Y Z i y ↔ Z ω = i ∧ Y ω = y := by rfl

end GroupEvents

section ConditionalRates

variable {Ω α G : Type*} [MeasurableSpace Ω]

/-- Group-conditional positive prediction probability $\pi(1 \mid Z = i)$, defined as the
measure-theoretic conditional expectation (set average) `⨍ ω in groupEvent Z i, c (X ω) ∂μ` of
the classifier's positive prediction probability over sensitive group `i`. -/
@[nolint defsWithUnderscore]
noncomputable def condPosRate (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) (i : G) : ℝ :=
  ⨍ ω in groupEvent Z i, c (X ω) ∂μ

/-- Definitional unfolding of `condPosRate`. -/
theorem condPosRate_def (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) (i : G) :
    condPosRate μ X Z c i = ⨍ ω in groupEvent Z i, c (X ω) ∂μ := by rfl

/-- Group-and-label-conditional positive prediction probability $\pi(1 \mid Z = i, Y = y)$,
defined as the measure-theoretic set average `⨍ ω in groupLabelEvent Y Z i y, c (X ω) ∂μ`. -/
@[nolint defsWithUnderscore]
noncomputable def condLabelPosRate (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i : G) (y : Bool) : ℝ :=
  ⨍ ω in groupLabelEvent Y Z i y, c (X ω) ∂μ

/-- Definitional unfolding of `condLabelPosRate`. -/
theorem condLabelPosRate_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i : G) (y : Bool) :
    condLabelPosRate μ X Y Z c i y = ⨍ ω in groupLabelEvent Y Z i y, c (X ω) ∂μ := by rfl

private lemma setAverage_le_one_of_le_one (μ : Measure Ω) (s : Set Ω) {f : Ω → ℝ}
    (hf : ∀ ω, f ω ≤ 1) : (⨍ ω in s, f ω ∂μ) ≤ 1 := by
  rw [setAverage_eq, smul_eq_mul]
  by_cases hint : IntegrableOn f s μ; swap
  · rw [integral_undef hint, mul_zero]; exact zero_le_one
  by_cases hs0 : μ s = 0
  · rw [Measure.real, hs0, ENNReal.toReal_zero, inv_zero, zero_mul]; exact zero_le_one
  by_cases hs_top : μ s = ∞
  · rw [Measure.real, hs_top, ENNReal.toReal_top, inv_zero, zero_mul]; exact zero_le_one
  have hpos : 0 < μ.real s := ENNReal.toReal_pos hs0 hs_top
  have hle : ∫ ω in s, f ω ∂μ ≤ ∫ _ in s, (1 : ℝ) ∂μ :=
    integral_mono hint (integrableOn_const hs_top) hf
  rw [setIntegral_const, smul_eq_mul, mul_one] at hle
  exact (inv_mul_le_iff₀ hpos).mpr (by linarith)

/-- Nonnegativity of the group-conditional positive prediction probability $\pi(1 \mid Z = i)$
for any valid probability classifier `c`. -/
theorem condPosRate_nonneg (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i : G) :
    0 ≤ condPosRate μ X Z c i :=
  average_nonneg fun ω ↦ hc.nonneg (X ω)

/-- Upper bound $\pi(1 \mid Z = i) \le 1$ on the group-conditional positive prediction probability
for any valid probability classifier `c`. -/
theorem condPosRate_le_one (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i : G) :
    condPosRate μ X Z c i ≤ 1 :=
  setAverage_le_one_of_le_one μ (groupEvent Z i) fun ω ↦ hc.le_one (X ω)

/-- The group-conditional positive prediction probability $\pi(1 \mid Z = i)$ lies in `[0, 1]`
for any valid probability classifier `c`. -/
theorem condPosRate_mem_Icc (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i : G) :
    condPosRate μ X Z c i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨condPosRate_nonneg μ X Z hc i, condPosRate_le_one μ X Z hc i⟩

/-- For a constant classifier `c = fun _ ↦ p` on a group event of nonzero finite measure, the
group-conditional positive prediction rate equals `p`. -/
theorem condPosRate_const (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (p : ℝ) {i : G}
    (h0 : μ (groupEvent Z i) ≠ 0) (htop : μ (groupEvent Z i) ≠ ∞) :
    condPosRate μ X Z (fun _ ↦ p) i = p :=
  setAverage_const h0 htop p

/-- Nonnegativity of the group-and-label-conditional positive prediction probability
$\pi(1 \mid Z = i, Y = y)$ for any valid probability classifier `c`. -/
theorem condLabelPosRate_nonneg (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i : G) (y : Bool) :
    0 ≤ condLabelPosRate μ X Y Z c i y :=
  average_nonneg fun ω ↦ hc.nonneg (X ω)

/-- Upper bound $\pi(1 \mid Z = i, Y = y) \le 1$ on the group-and-label-conditional positive
prediction probability for any valid probability classifier `c`. -/
theorem condLabelPosRate_le_one (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i : G) (y : Bool) :
    condLabelPosRate μ X Y Z c i y ≤ 1 :=
  setAverage_le_one_of_le_one μ (groupLabelEvent Y Z i y) fun ω ↦ hc.le_one (X ω)

/-- The group-and-label-conditional positive prediction probability $\pi(1 \mid Z = i, Y = y)$
lies in `[0, 1]` for any valid probability classifier `c`. -/
theorem condLabelPosRate_mem_Icc (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i : G) (y : Bool) :
    condLabelPosRate μ X Y Z c i y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨condLabelPosRate_nonneg μ X Y Z hc i y, condLabelPosRate_le_one μ X Y Z hc i y⟩

/-- For a constant classifier `c = fun _ ↦ p` on a group-label event of nonzero finite measure, the
group-and-label-conditional positive prediction rate equals `p`. -/
theorem condLabelPosRate_const (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (p : ℝ) {i : G} {y : Bool} (h0 : μ (groupLabelEvent Y Z i y) ≠ 0)
    (htop : μ (groupLabelEvent Y Z i y) ≠ ∞) :
    condLabelPosRate μ X Y Z (fun _ ↦ p) i y = p :=
  setAverage_const h0 htop p

/-- **Linearity of `condPosRate` under finite linear combinations of classifiers**: the
group-conditional positive prediction rate of `x ↦ ∑ r ∈ s, β r * c r x` is the corresponding
linear combination `∑ r ∈ s, β r * condPosRate μ X Z (c r) i`. -/
theorem condPosRate_sum {ι : Type*} (s : Finset ι) (μ : Measure Ω) (X : Ω → α) (Z : Ω → G)
    (β : ι → ℝ) (c : ι → α → ℝ) (i : G)
    (hint : ∀ r ∈ s, IntegrableOn (fun ω ↦ c r (X ω)) (groupEvent Z i) μ) :
    condPosRate μ X Z (fun x ↦ ∑ r ∈ s, β r * c r x) i =
      ∑ r ∈ s, β r * condPosRate μ X Z (c r) i := by
  rw [condPosRate_def, setAverage_fun_finsetSum fun r hr ↦ (hint r hr).const_mul (β r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [condPosRate_def, average_const_mul]

/-- **Linearity of `condLabelPosRate` under finite linear combinations of classifiers**: the
group-and-label-conditional positive prediction rate of `x ↦ ∑ r ∈ s, β r * c r x` is the
corresponding linear combination `∑ r ∈ s, β r * condLabelPosRate μ X Y Z (c r) i y`. -/
theorem condLabelPosRate_sum {ι : Type*} (s : Finset ι) (μ : Measure Ω) (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) (β : ι → ℝ) (c : ι → α → ℝ) (i : G) (y : Bool)
    (hint : ∀ r ∈ s, IntegrableOn (fun ω ↦ c r (X ω)) (groupLabelEvent Y Z i y) μ) :
    condLabelPosRate μ X Y Z (fun x ↦ ∑ r ∈ s, β r * c r x) i y =
      ∑ r ∈ s, β r * condLabelPosRate μ X Y Z (c r) i y := by
  rw [condLabelPosRate_def, setAverage_fun_finsetSum fun r hr ↦ (hint r hr).const_mul (β r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [condLabelPosRate_def, average_const_mul]

/-- Group-conditional Bernoulli prediction distribution $\pi_i \sim \pi(\hat{Y} \mid Z = i)$ on
`Bool`, assigning probability mass `condPosRate μ X Z c i` to `true` ($\hat{Y} = 1$) and
`1 - condPosRate μ X Z c i` to `false` ($\hat{Y} = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def condPredMeasure (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i : G) : Measure Bool :=
  bernoulliMeasure true false ⟨condPosRate μ X Z c i, condPosRate_mem_Icc μ X Z hc i⟩

/-- Definitional unfolding of `condPredMeasure`. -/
theorem condPredMeasure_def (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i : G) :
    condPredMeasure μ X Z hc i =
      bernoulliMeasure true false ⟨condPosRate μ X Z c i, condPosRate_mem_Icc μ X Z hc i⟩ := by
  rfl

/-- `condPredMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCondPredMeasure (μ : Measure Ω) (X : Ω → α) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i : G) :
    IsProbabilityMeasure (condPredMeasure μ X Z hc i) := by
  rw [condPredMeasure_def]; infer_instance

/-- Real probability mass assigned by `condPredMeasure` to `true` ($\hat{Y} = 1$). -/
@[simp, grind =]
theorem condPredMeasure_real_true (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i : G) :
    (condPredMeasure μ X Z hc i).real {true} = condPosRate μ X Z c i := by
  rw [condPredMeasure_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]

/-- Real probability mass assigned by `condPredMeasure` to `false` ($\hat{Y} = 0$). -/
@[simp, grind =]
theorem condPredMeasure_real_false (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i : G) :
    (condPredMeasure μ X Z hc i).real {false} = 1 - condPosRate μ X Z c i := by
  rw [condPredMeasure_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]

/-- Group-and-label-conditional Bernoulli prediction distribution
$\pi_{i, y} \sim \pi(\hat{Y} \mid Z = i, Y = y)$ on `Bool`, assigning probability mass
`condLabelPosRate μ X Y Z c i y` to `true` ($\hat{Y} = 1$) and
`1 - condLabelPosRate μ X Y Z c i y` to `false` ($\hat{Y} = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def condLabelPredMeasure (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i : G) (y : Bool) : Measure Bool :=
  bernoulliMeasure true false
    ⟨condLabelPosRate μ X Y Z c i y, condLabelPosRate_mem_Icc μ X Y Z hc i y⟩

/-- Definitional unfolding of `condLabelPredMeasure`. -/
theorem condLabelPredMeasure_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i : G) (y : Bool) :
    condLabelPredMeasure μ X Y Z hc i y =
      bernoulliMeasure true false
        ⟨condLabelPosRate μ X Y Z c i y, condLabelPosRate_mem_Icc μ X Y Z hc i y⟩ := by rfl

/-- `condLabelPredMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCondLabelPredMeasure (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool)
    (Z : Ω → G) {c : α → ℝ} (hc : IsProbClassifier c) (i : G) (y : Bool) :
    IsProbabilityMeasure (condLabelPredMeasure μ X Y Z hc i y) := by
  rw [condLabelPredMeasure_def]; infer_instance

/-- Real probability mass assigned by `condLabelPredMeasure` to `true` ($\hat{Y} = 1$). -/
@[simp, grind =]
theorem condLabelPredMeasure_real_true (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i : G) (y : Bool) :
    (condLabelPredMeasure μ X Y Z hc i y).real {true} = condLabelPosRate μ X Y Z c i y := by
  rw [condLabelPredMeasure_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]

/-- Real probability mass assigned by `condLabelPredMeasure` to `false` ($\hat{Y} = 0$). -/
@[simp, grind =]
theorem condLabelPredMeasure_real_false (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i : G) (y : Bool) :
    (condLabelPredMeasure μ X Y Z hc i y).real {false} = 1 - condLabelPosRate μ X Y Z c i y := by
  rw [condLabelPredMeasure_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]

end ConditionalRates

/-! ### 3. Definition 1: $F$-divergence expectation formula and canonical generators -/

section FDivergenceInstances

variable {α : Type*} [MeasurableSpace α]

/-- **Automatic right-continuity at `0` for convex lower-semicontinuous generators on `[0, ∞)`**
(Definition 1): any function $f : [0, \infty) \to \mathbb{R}$ that is convex and
lower-semicontinuous on $[0, \infty)$ with $f(1) = 0$ satisfies $\lim_{t \downarrow 0} f(t) = f(0)$.
-/
theorem tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hlsc : LowerSemicontinuousOn f (Set.Ici 0))
    (hf1 : f 1 = 0) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  rw [tendsto_order]
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact (hlsc 0 (Set.mem_Ici.mpr le_rfl) y hy).filter_mono
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  · have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * f 0) (𝓝[>] 0) (𝓝 (f 0)) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * f 0) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlim.eventually (gt_mem_nhds hy)] with t ht hlt
    have hcvx := hf.2 (Set.mem_Ici.mpr le_rfl) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, hf1, mul_one] at hcvx
    exact hcvx.trans_lt hlt

private lemma fDivShifted_subgrad_eq_ofReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {t : ℝ} (ht : 0 ≤ t) :
    let a := fDivSubgrad f
    0 ≤ f t - a * (t - 1) ∧ fDivShifted f a t = ENNReal.ofReal (f t - a * (t - 1)) := by
  intro a
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hlim_real :
        Tendsto (fun u : ℝ ↦ f u - a * (u - 1)) (𝓝[>] 0) (𝓝 (f 0 - a * (0 - 1))) :=
      hcont0.sub ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
    have hf0 : 0 ≤ f 0 - a * (0 - 1) := ge_of_tendsto hlim_real
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun u hu ↦ sub_nonneg.mpr (ha u hu)))
    have hcont := (continuousOn_fDivShifted hf hf1 ha 0 (Set.mem_Ici.mpr le_rfl)).tendsto
      |>.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hev : fDivShifted f a =ᶠ[𝓝[>] 0] fun u ↦ ENNReal.ofReal (f u - a * (u - 1)) :=
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun u hu ↦ fDivShifted_of_pos f a hu)
    exact ⟨hf0, tendsto_nhds_unique (hcont.congr' hev)
      ((ENNReal.continuous_ofReal.tendsto _).comp hlim_real)⟩
  · exact ⟨sub_nonneg.mpr (ha t ht_pos), fDivShifted_of_pos f a ht_pos⟩

/-- **Nonnegativity of the Radon–Nikodym expectation $E_Q[f(dP/dQ)]$** (Jensen's inequality for
$F$-divergences): for probability measures $P \ll Q$ and a right-continuous convex generator $f$
on $(0, \infty)$ with $f(1) = 0$, $0 \le E_Q[f(dP/dQ)]$. -/
theorem integral_rnDeriv_nonneg_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q) :
    0 ≤ ∫ x, f (P.rnDeriv Q x).toReal ∂Q := by
  set a := fDivSubgrad f
  have hrn_int : Integrable (fun x ↦ (P.rnDeriv Q x).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  have hlin_int : Integrable (fun x ↦ a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    (hrn_int.sub (integrable_const 1)).const_mul a
  have hlin_zero : ∫ x, a * ((P.rnDeriv Q x).toReal - 1) ∂Q = 0 := by
    rw [integral_const_mul, integral_sub hrn_int (integrable_const 1),
      Measure.integral_toReal_rnDeriv hPQ, integral_const, probReal_univ, probReal_univ,
      smul_eq_mul, mul_one, sub_self, mul_zero]
  have hnn : 0 ≤ ∫ x, (f (P.rnDeriv Q x).toReal - a * ((P.rnDeriv Q x).toReal - 1)) ∂Q :=
    integral_nonneg fun x ↦ (fDivShifted_subgrad_eq_ofReal hf hf1 hcont0 ENNReal.toReal_nonneg).1
  rw [integral_sub hint hlin_int, hlin_zero, sub_zero] at hnn
  exact hnn

/-- **Bochner integral formula for `fDiv`** (Definition 1): for probability measures $P \ll Q$ and
any right-continuous convex generator $f$ on $(0, \infty)$ with $f(1) = 0$ such that
$x \mapsto f((dP/dQ)(x))$ is $Q$-integrable (including sign-changing generators such as KL),
$D_f(P \parallel Q) = \mathrm{ENNReal.ofReal}(E_Q[f(dP/dQ)])$. -/
theorem fDiv_eq_ofReal_integral {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q) :
    fDiv f P Q = ENNReal.ofReal (∫ x, f (P.rnDeriv Q x).toReal ∂Q) := by
  set a := fDivSubgrad f
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  have hrn_int : Integrable (fun x ↦ (P.rnDeriv Q x).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  have hlin_int : Integrable (fun x ↦ a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    (hrn_int.sub (integrable_const 1)).const_mul a
  have hsub_int :
      Integrable (fun x ↦ f (P.rnDeriv Q x).toReal - a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    hint.sub hlin_int
  have hlin_zero : ∫ x, a * ((P.rnDeriv Q x).toReal - 1) ∂Q = 0 := by
    rw [integral_const_mul, integral_sub hrn_int (integrable_const 1),
      Measure.integral_toReal_rnDeriv hPQ, integral_const, probReal_univ, probReal_univ,
      smul_eq_mul, mul_one, sub_self, mul_zero]
  rw [fDiv_eq_lintegral_of_subgrad hf hf1 ha hPQ]
  have hcongr : (fun x ↦ fDivShifted f a (P.rnDeriv Q x).toReal) =
      fun x ↦ ENNReal.ofReal (f (P.rnDeriv Q x).toReal - a * ((P.rnDeriv Q x).toReal - 1)) :=
    funext fun x ↦ (fDivShifted_subgrad_eq_ofReal hf hf1 hcont0 ENNReal.toReal_nonneg).2
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsub_int
    (ae_of_all _ fun x ↦ (fDivShifted_subgrad_eq_ofReal hf hf1 hcont0 ENNReal.toReal_nonneg).1),
    integral_sub hint hlin_int, hlin_zero, sub_zero]

/-- **Real-valued expectation formula for `fDiv`** (Definition 1): for probability measures
$P \ll Q$ and a right-continuous convex generator $f$ on $(0, \infty)$ with $f(1) = 0$ such that
$x \mapsto f((dP/dQ)(x))$ is $Q$-integrable,
$(D_f(P \parallel Q)).\mathrm{toReal} = E_Q[f(dP/dQ)]$. -/
theorem fDiv_toReal_eq_integral {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q) :
    (fDiv f P Q).toReal = ∫ x, f (P.rnDeriv Q x).toReal ∂Q := by
  rw [fDiv_eq_ofReal_integral hf hf1 hcont0 hPQ hint,
    ENNReal.toReal_ofReal (integral_rnDeriv_nonneg_of_convexOn hf hf1 hcont0 hPQ hint)]

/-- **Bochner integral formula for `fDiv` under convex lower-semicontinuity on `[0, ∞)`**
(Definition 1): for $f : [0, \infty) \to \mathbb{R}$ convex and lower-semicontinuous on
$[0, \infty)$ with $f(1) = 0$, $D_f(P \parallel Q) = \mathrm{ENNReal.ofReal}(E_Q[f(dP/dQ)])$. -/
theorem fDiv_eq_ofReal_integral_of_lsc {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hlsc : LowerSemicontinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q) :
    fDiv f P Q = ENNReal.ofReal (∫ x, f (P.rnDeriv Q x).toReal ∂Q) :=
  fDiv_eq_ofReal_integral (hf.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf1
    (tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn hf hlsc hf1) hPQ hint

/-- **Real-valued expectation formula for `fDiv` under convex lower-semicontinuity on `[0, ∞)`**
(Definition 1): $(D_f(P \parallel Q)).\mathrm{toReal} = E_Q[f(dP/dQ)]$. -/
theorem fDiv_toReal_eq_integral_of_lsc {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hlsc : LowerSemicontinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q) :
    (fDiv f P Q).toReal = ∫ x, f (P.rnDeriv Q x).toReal ∂Q :=
  fDiv_toReal_eq_integral (hf.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf1
    (tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn hf hlsc hf1) hPQ hint

/-- Kullback–Leibler generator function $f(x) = x \log x$. -/
@[nolint defsWithUnderscore]
noncomputable def klGen (x : ℝ) : ℝ := x * Real.log x

/-- Definitional unfolding of `klGen`. -/
theorem klGen_def (x : ℝ) : klGen x = x * Real.log x := by rfl

/-- Evaluation of `klGen`. -/
@[simp, grind =]
theorem klGen_apply (x : ℝ) : klGen x = x * Real.log x := by rfl

/-- Value of `klGen` at `0`. -/
theorem klGen_zero : klGen 0 = 0 := by simp

/-- Normalization `klGen 1 = 0`. -/
theorem klGen_one : klGen 1 = 0 := by simp

/-- The Kullback–Leibler generator `klGen` is convex on `(0, ∞)`. -/
theorem convexOn_klGen : ConvexOn ℝ (Set.Ioi 0) klGen :=
  convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)

/-- The $F$-divergence generated by `klGen` ($f(x) = x \log x$) coincides with the Kullback–Leibler
divergence `klDiv P Q`. -/
theorem fDiv_klGen_eq_klDiv (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    fDiv klGen P Q = klDiv P Q :=
  fDiv_mul_log P Q

/-- Pearson $\chi^2$ generator function $f(x) = (x - 1)^2$. -/
@[nolint defsWithUnderscore]
def chiSqGen (x : ℝ) : ℝ := (x - 1) ^ 2

/-- Definitional unfolding of `chiSqGen`. -/
theorem chiSqGen_def (x : ℝ) : chiSqGen x = (x - 1) ^ 2 := by rfl

/-- Evaluation of `chiSqGen`. -/
@[simp, grind =]
theorem chiSqGen_apply (x : ℝ) : chiSqGen x = (x - 1) ^ 2 := by rfl

/-- Normalization `chiSqGen 1 = 0`. -/
theorem chiSqGen_one : chiSqGen 1 = 0 := by simp

/-- Pointwise nonnegativity of the Pearson $\chi^2$ generator `chiSqGen`. -/
theorem chiSqGen_nonneg (x : ℝ) : 0 ≤ chiSqGen x := sq_nonneg (x - 1)

/-- The Pearson $\chi^2$ generator `chiSqGen` is convex on `(0, ∞)`. -/
theorem convexOn_chiSqGen : ConvexOn ℝ (Set.Ioi 0) chiSqGen := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
  simp only [chiSqGen_apply, smul_eq_mul] at h ⊢
  rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h

/-- The $F$-divergence generated by `chiSqGen` ($f(x) = (x - 1)^2$) coincides with the Pearson
$\chi^2$ divergence `chiSqDiv P Q`. -/
theorem fDiv_chiSqGen_eq_chiSqDiv (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    fDiv chiSqGen P Q = chiSqDiv P Q :=
  fDiv_sub_one_sq P Q

/-- Squared Hellinger (SH) generator function $f(x) = (1 - \sqrt{x})^2$. -/
@[nolint defsWithUnderscore]
noncomputable def sqHellingerGen (x : ℝ) : ℝ := (1 - √x) ^ 2

/-- Definitional unfolding of `sqHellingerGen`. -/
theorem sqHellingerGen_def (x : ℝ) : sqHellingerGen x = (1 - √x) ^ 2 := by rfl

/-- Evaluation of `sqHellingerGen`. -/
@[simp, grind =]
theorem sqHellingerGen_apply (x : ℝ) : sqHellingerGen x = (1 - √x) ^ 2 := by rfl

/-- Normalization `sqHellingerGen 1 = 0`. -/
theorem sqHellingerGen_one : sqHellingerGen 1 = 0 := by simp

/-- Pointwise nonnegativity of the squared Hellinger generator `sqHellingerGen`. -/
theorem sqHellingerGen_nonneg (x : ℝ) : 0 ≤ sqHellingerGen x := sq_nonneg (1 - √x)

/-- Symmetry identity $(1 - \sqrt{x})^2 = (\sqrt{x} - 1)^2$ for `sqHellingerGen`. -/
theorem sqHellingerGen_eq_sqrt_sub_one_sq (x : ℝ) :
    sqHellingerGen x = (√x - 1) ^ 2 := by
  rw [sqHellingerGen_apply]; ring

/-- The squared Hellinger generator `sqHellingerGen` is convex on `(0, ∞)`. -/
theorem convexOn_sqHellingerGen : ConvexOn ℝ (Set.Ioi 0) sqHellingerGen := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hx0 : 0 ≤ x := le_of_lt hx; have hy0 : 0 ≤ y := le_of_lt hy
  have hconc := strictConcaveOn_sqrt.concaveOn.2 hx0 hy0 hu hv huv
  simp only [sqHellingerGen_apply, smul_eq_mul] at hconc ⊢
  have hexp {z : ℝ} (hz : 0 ≤ z) : (1 - √z) ^ 2 = z - 2 * √z + 1 := by
    rw [sub_sq, Real.sq_sqrt hz]; ring
  rw [hexp (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)), hexp hx0, hexp hy0]; linarith

/-- For probability measures $P \ll Q$, the $F$-divergence generated by `sqHellingerGen`
($f(x) = (1 - \sqrt{x})^2$) coincides with `ENNReal.ofReal (hellingerSq P Q)`. -/
theorem fDiv_sqHellingerGen_eq_hellingerSq {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv sqHellingerGen P Q = ENNReal.ofReal (hellingerSq P Q) := by
  have hfun : sqHellingerGen = fun t : ℝ ↦ (√t - 1) ^ 2 :=
    funext sqHellingerGen_eq_sqrt_sub_one_sq
  rw [hfun, fDiv_sqrt_sub_one_sq hPQ]

/-- Normalized Total Variation generator function $f(x) = |x - 1| / 2$. -/
@[nolint defsWithUnderscore]
noncomputable def tvGen (x : ℝ) : ℝ := |x - 1| / 2

/-- Definitional unfolding of `tvGen`. -/
theorem tvGen_def (x : ℝ) : tvGen x = |x - 1| / 2 := by rfl

/-- Evaluation of `tvGen`. -/
@[simp, grind =]
theorem tvGen_apply (x : ℝ) : tvGen x = |x - 1| / 2 := by rfl

/-- Normalization `tvGen 1 = 0`. -/
theorem tvGen_one : tvGen 1 = 0 := by simp

/-- Pointwise nonnegativity of the Total Variation generator `tvGen`. -/
theorem tvGen_nonneg (x : ℝ) : 0 ≤ tvGen x := by
  rw [tvGen_apply]; positivity

/-- The Total Variation generator `tvGen` is convex on `(0, ∞)`. -/
theorem convexOn_tvGen : ConvexOn ℝ (Set.Ioi 0) tvGen := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [tvGen_apply, smul_eq_mul]
  have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
    rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  linarith

/-- For probability measures $P \ll Q$, the $F$-divergence generated by `tvGen`
($f(x) = |x - 1| / 2$) equals `ENNReal.ofReal (tvDist P Q / 2)`. -/
theorem fDiv_tvGen_eq_tvDist {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv tvGen P Q = ENNReal.ofReal (tvDist P Q / 2) :=
  fDiv_abs_sub_one_div_two hPQ

end FDivergenceInstances

end Papers.arxiv_2306_16552
