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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_16552.GroupFairness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fairness–Accuracy Tradeoff, Convex Hull Achievability, FA-ROC, and FA-AUC

This module formalizes Section IV-A (, `main.tex:230–315`) and Figure 2 of Meiyu Zhong and Ravi
Tandon, *Learning Fair Classifiers via Min-Max
F-divergence Regularization* (`arXiv:2306.16552v1`):

1. **Classifier accuracy (`main.tex:231`)**: for a randomized binary classifier `c : α → ℝ`
   ($\pi(1 \mid x) = c(x)$, $\pi(0 \mid x) = 1 - c(x)$), we define the pointwise agreement
   `predAgreement` and overall accuracy $\mathrm{Acc}(\pi) = \Pr(\hat{Y} = Y)$ (`classifierAcc`),
   prove `[0, 1]` bounds (`classifierAcc_mem_Icc`), evaluate constant-classifier accuracy
   (`classifierAcc_const_half`), and prove exact affine linearity under convex combinations of
   classifiers (`classifierAcc_sum`, Equation (8), `main.tex:259–260`).
2. **Achievability of fairness–accuracy pairs and Proposition 1 (,
   `main.tex:233–269`)**: we define achievability of $(\epsilon, a)$ with respect to Demographic
   Parity (`IsAchievableDP`) and Equalized Odds (`IsAchievableEO`) (Definition 4), prove that
   finite convex combinations of achievable pairs remain achievable (`isAchievableDP_sum`,
   `isAchievableEO_sum`), and deduce that the fairness–accuracy ROC sets `faRocDP` and `faRocEO`
   (`main.tex:309–310`) are convex (`convex_faRocDP`, `convex_faRocEO`) and contain the convex
   hull of any subset of achievable pairs (`convexHull_subset_faRocDP`,
   `convexHull_subset_faRocEO`).
3. **Low-bias FA-ROC, FA-AUC, and Low-bias FA-AUC (`main.tex:312–315`, Figure 2(a))**: we define
   `lowBiasFaRocDP` and `lowBiasFaRocEO` ($\epsilon \le \zeta$), prove their convexity, define the
   FA-ROC accuracy frontier `faRocFrontier`, prove its monotonicity (`monotoneOn_faRocFrontier`),
   concavity (`concaveOn_faRocFrontier`), and unconstrained saturation, define `faAuc` and
   `lowBiasFaAuc`, prove their `[0, 1]` bounds and order preservation, and establish the exact
   masking identity
   $\mathrm{FA\text{-}AUC}(S, B) = \frac{\zeta}{B}\,\mathrm{LowBias\text{-}FA\text{-}AUC}(S, \zeta)
   + (1 - \frac{\zeta}{B}) a_{\mathrm{unc}}$.
4. **Concrete non-vacuity and benchmark witness**: we construct an explicit correlated joint
   distribution on `Bool × Bool` (`benchmarkJointMeasure`) and compute its exact FA-ROC curve,
   frontier, `faAuc`, and `lowBiasFaAuc` (`exists_bool_faRoc_and_auc_witness`).

## Main declarations

* `Papers.arxiv_2306_16552.predAgreement`, `Papers.arxiv_2306_16552.classifierAcc`,
  `Papers.arxiv_2306_16552.classifierAcc_mem_Icc`, `Papers.arxiv_2306_16552.classifierAcc_sum`
* `Papers.arxiv_2306_16552.IsMeasurableProbClassifier`,
  `Papers.arxiv_2306_16552.IsAchievableDP`, `Papers.arxiv_2306_16552.IsAchievableEO`,
  `Papers.arxiv_2306_16552.isAchievableDP_sum`, `Papers.arxiv_2306_16552.isAchievableEO_sum`
* `Papers.arxiv_2306_16552.faRocDP`, `Papers.arxiv_2306_16552.faRocEO`,
  `Papers.arxiv_2306_16552.convex_faRocDP`, `Papers.arxiv_2306_16552.convex_faRocEO`,
  `Papers.arxiv_2306_16552.convexHull_subset_faRocDP`,
  `Papers.arxiv_2306_16552.convexHull_subset_faRocEO`,
  `Papers.arxiv_2306_16552.lowBiasFaRocDP`, `Papers.arxiv_2306_16552.lowBiasFaRocEO`
* `Papers.arxiv_2306_16552.faRocFrontier`,
  `Papers.arxiv_2306_16552.monotoneOn_faRocFrontier`,
  `Papers.arxiv_2306_16552.concaveOn_faRocFrontier`,
  `Papers.arxiv_2306_16552.faAuc`, `Papers.arxiv_2306_16552.lowBiasFaAuc`,
  `Papers.arxiv_2306_16552.faAuc_eq_weighted_lowBiasFaAuc`
* `Papers.arxiv_2306_16552.benchmarkJointMeasure`,
  `Papers.arxiv_2306_16552.exists_bool_faRoc_and_auc_witness`

## Source correspondence

* `main.tex`:
  Section IV-A (, lines 230–315), classifier accuracy (`main.tex:231`),
  Definition 4 (`main.tex:233–234`), Proposition 1 (, `main.tex:236–269`),
  Equation (8) (`main.tex:259–260`), $\mathrm{FA\text{-}ROC}_{\mathrm{DP}}$ and
  $\mathrm{FA\text{-}ROC}_{\mathrm{EO}}$ (`main.tex:309–310`), Low-bias FA-ROC (`main.tex:314`),
  and Figure 2(a) (, `auc.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16552

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Classifier Accuracy and Measurable Probability Classifiers (`main.tex:231`) -/

section ClassifierAccuracy

variable {Ω α : Type*}

/-- Pointwise conditional prediction agreement $\Pr(\hat{Y} = Y \mid X = X(\omega), Y = Y(\omega))$
of a randomized binary classifier `c : α → ℝ`: equals `c (X ω)` when `Y ω = true` and
`1 - c (X ω)` when `Y ω = false`. -/
@[nolint defsWithUnderscore]
def predAgreement (X : Ω → α) (Y : Ω → Bool) (c : α → ℝ) (ω : Ω) : ℝ :=
  if Y ω then c (X ω) else 1 - c (X ω)

/-- Definitional unfolding of `predAgreement`. -/
theorem predAgreement_def (X : Ω → α) (Y : Ω → Bool) (c : α → ℝ) (ω : Ω) :
    predAgreement X Y c ω = if Y ω then c (X ω) else 1 - c (X ω) := by rfl

/-- Evaluation of `predAgreement` when `Y ω = true`. -/
@[simp, grind =]
theorem predAgreement_true (X : Ω → α) (Y : Ω → Bool) (c : α → ℝ) {ω : Ω} (h : Y ω = true) :
    predAgreement X Y c ω = c (X ω) := by
  simp [predAgreement_def, h]

/-- Evaluation of `predAgreement` when `Y ω = false`. -/
@[simp, grind =]
theorem predAgreement_false (X : Ω → α) (Y : Ω → Bool) (c : α → ℝ) {ω : Ω} (h : Y ω = false) :
    predAgreement X Y c ω = 1 - c (X ω) := by
  simp [predAgreement_def, h]

/-- Pointwise nonnegativity of `predAgreement` for any valid probability classifier. -/
theorem predAgreement_nonneg (X : Ω → α) (Y : Ω → Bool) {c : α → ℝ} (hc : IsProbClassifier c)
    (ω : Ω) :
    0 ≤ predAgreement X Y c ω := by
  cases h : Y ω
  · rw [predAgreement_false X Y c h, ← predProbNeg_def]; exact predProbNeg_nonneg hc (X ω)
  · rw [predAgreement_true X Y c h]; exact hc.nonneg (X ω)

/-- Pointwise upper bound `1` on `predAgreement` for any valid probability classifier. -/
theorem predAgreement_le_one (X : Ω → α) (Y : Ω → Bool) {c : α → ℝ} (hc : IsProbClassifier c)
    (ω : Ω) :
    predAgreement X Y c ω ≤ 1 := by
  cases h : Y ω
  · rw [predAgreement_false X Y c h, ← predProbNeg_def]; exact predProbNeg_le_one hc (X ω)
  · rw [predAgreement_true X Y c h]; exact hc.le_one (X ω)

/-- Pointwise affine linearity of `predAgreement` under affine combinations with weights summing
to `1`. -/
theorem predAgreement_sum {ι : Type*} (s : Finset ι) (X : Ω → α) (Y : Ω → Bool)
    {β : ι → ℝ} (c : ι → α → ℝ) (hsum : ∑ r ∈ s, β r = 1) (ω : Ω) :
    predAgreement X Y (fun x ↦ ∑ r ∈ s, β r * c r x) ω =
      ∑ r ∈ s, β r * predAgreement X Y (c r) ω := by
  cases h : Y ω
  · simp only [predAgreement_false X Y _ h]
    calc 1 - ∑ r ∈ s, β r * c r (X ω)
        = (∑ r ∈ s, β r) * 1 - ∑ r ∈ s, β r * c r (X ω) := by rw [hsum, one_mul]
      _ = ∑ r ∈ s, (β r * 1 - β r * c r (X ω)) := by
            rw [Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ r ∈ s, β r * (1 - c r (X ω)) := by
            refine Finset.sum_congr rfl fun r _ ↦ by ring
  · simp only [predAgreement_true X Y _ h]

/-- A randomized binary classifier `c : α → ℝ` is measurable on `(Ω, μ, X)` when `c` takes values
in `[0, 1]` and `ω ↦ c (X ω)` is `μ`-almost-everywhere measurable. -/
@[nolint defsWithUnderscore]
def IsMeasurableProbClassifier [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α)
    (c : α → ℝ) : Prop :=
  IsProbClassifier c ∧ AEMeasurable (fun ω ↦ c (X ω)) μ

/-- Definitional unfolding of `IsMeasurableProbClassifier`. -/
theorem isMeasurableProbClassifier_def [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α)
    (c : α → ℝ) :
    IsMeasurableProbClassifier μ X c =
      (IsProbClassifier c ∧ AEMeasurable (fun ω ↦ c (X ω)) μ) := by rfl

/-- Any measurable classifier `c : α → ℝ` composed with an a.e.-measurable feature map `X`
yields an `IsMeasurableProbClassifier`. -/
theorem isMeasurableProbClassifier_of_measurable [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : Ω → α} {c : α → ℝ} (hc : IsProbClassifier c)
    (hc_meas : Measurable c) (hX : AEMeasurable X μ) :
    IsMeasurableProbClassifier μ X c :=
  ⟨hc, hc_meas.comp_aemeasurable hX⟩

/-- A constant classifier `fun _ ↦ p` (`p ∈ [0, 1]`) is an `IsMeasurableProbClassifier`. -/
theorem isMeasurableProbClassifier_const [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMeasurableProbClassifier μ X (fun _ ↦ p) :=
  ⟨isProbClassifier_const hp0 hp1, aemeasurable_const⟩

/-- Convex-combination closure of `IsMeasurableProbClassifier`. -/
theorem isMeasurableProbClassifier_sum [MeasurableSpace Ω] {ι : Type*} (s : Finset ι)
    (μ : Measure Ω) (X : Ω → α) {β : ι → ℝ} {c : ι → α → ℝ}
    (hc : ∀ r ∈ s, IsMeasurableProbClassifier μ X (c r))
    (hβ : ∀ r ∈ s, 0 ≤ β r) (hsum : ∑ r ∈ s, β r = 1) :
    IsMeasurableProbClassifier μ X (fun x ↦ ∑ r ∈ s, β r * c r x) := by
  have hmeas : AEMeasurable (fun ω ↦ ∑ r ∈ s, β r * c r (X ω)) μ := by
    convert Finset.aemeasurable_sum s fun r hr ↦ (hc r hr).2.const_mul (β r) using 1
    ext ω
    simp [Finset.sum_apply]
  exact ⟨isProbClassifier_sum s (fun r hr ↦ (hc r hr).1) hβ hsum, hmeas⟩

/-- Bochner integrability of `predAgreement` on any finite measure space when `Y` and `c ∘ X` are
`μ`-almost-everywhere measurable. -/
theorem integrable_predAgreement [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} {Y : Ω → Bool} {c : α → ℝ} (hY : AEMeasurable Y μ)
    (hc : IsMeasurableProbClassifier μ X c) :
    Integrable (predAgreement X Y c) μ := by
  have hind : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    measurable_of_countable _
  have h1 : AEMeasurable (fun ω ↦ if Y ω then (1 : ℝ) else 0) μ := hind.comp_aemeasurable hY
  have hmeas : AEMeasurable (predAgreement X Y c) μ := by
    have heq : predAgreement X Y c =
        fun ω ↦ (if Y ω then (1 : ℝ) else 0) * c (X ω) +
          (1 - (if Y ω then (1 : ℝ) else 0)) * (1 - c (X ω)) := by
      ext ω
      cases h : Y ω <;> simp [h]
    rw [heq]
    exact (h1.mul hc.2).add ((aemeasurable_const.sub h1).mul (aemeasurable_const.sub hc.2))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (predAgreement_nonneg X Y hc.1 ω)]
  exact predAgreement_le_one X Y hc.1 ω

/-- **Classifier accuracy** $\mathrm{Acc}(\pi) = \Pr(\hat{Y} = Y)$ (`main.tex:231`): expected
conditional prediction agreement $\int_\Omega \mathrm{predAgreement}\, X\, Y\, c\, d\mu$. -/
@[nolint defsWithUnderscore]
noncomputable def classifierAcc [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α)
    (Y : Ω → Bool) (c : α → ℝ) : ℝ :=
  ∫ ω, predAgreement X Y c ω ∂μ

/-- Definitional unfolding of `classifierAcc`. -/
theorem classifierAcc_def [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α)
    (Y : Ω → Bool) (c : α → ℝ) :
    classifierAcc μ X Y c = ∫ ω, predAgreement X Y c ω ∂μ := by rfl

/-- Nonnegativity of `classifierAcc` for any valid probability classifier. -/
theorem classifierAcc_nonneg [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α)
    (Y : Ω → Bool) {c : α → ℝ} (hc : IsProbClassifier c) :
    0 ≤ classifierAcc μ X Y c :=
  integral_nonneg (predAgreement_nonneg X Y hc)

/-- Upper bound `classifierAcc μ X Y c ≤ 1` on a probability space. -/
theorem classifierAcc_le_one [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → Bool) {c : α → ℝ} (hY : AEMeasurable Y μ)
    (hc : IsMeasurableProbClassifier μ X c) :
    classifierAcc μ X Y c ≤ 1 := by
  rw [classifierAcc_def]
  calc ∫ ω, predAgreement X Y c ω ∂μ
      ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono (integrable_predAgreement hY hc) (integrable_const 1)
          (predAgreement_le_one X Y hc.1)
    _ = 1 := by simp

/-- `classifierAcc` takes values in `[0, 1]` on a probability space. -/
theorem classifierAcc_mem_Icc [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → Bool) {c : α → ℝ} (hY : AEMeasurable Y μ)
    (hc : IsMeasurableProbClassifier μ X c) :
    classifierAcc μ X Y c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨classifierAcc_nonneg μ X Y hc.1, classifierAcc_le_one μ X Y hY hc⟩

/-- The uniform random-guess classifier `fun _ ↦ 1 / 2` achieves accuracy `1 / 2` on every
probability space regardless of the data distribution. -/
theorem classifierAcc_const_half [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → Bool) :
    classifierAcc μ X Y (fun _ ↦ 1 / 2) = 1 / 2 := by
  have heq : predAgreement X Y (fun _ ↦ 1 / 2) = fun _ ↦ (1 / 2 : ℝ) := by
    ext ω
    cases h : Y ω
    · simp [h]; norm_num
    · simp [h]
  rw [classifierAcc_def, heq, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Exact affine linearity of `classifierAcc` under convex combinations** (Equation (8),
`main.tex:259–260`): for weights `β r` summing to `1`,
$\mathrm{Acc}(\sum_r \beta_r c_r) = \sum_r \beta_r \mathrm{Acc}(c_r)$. -/
theorem classifierAcc_sum [MeasurableSpace Ω] {ι : Type*} (s : Finset ι) (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → Bool) {β : ι → ℝ} (c : ι → α → ℝ) (hsum : ∑ r ∈ s, β r = 1)
    (hint : ∀ r ∈ s, Integrable (predAgreement X Y (c r)) μ) :
    classifierAcc μ X Y (fun x ↦ ∑ r ∈ s, β r * c r x) =
      ∑ r ∈ s, β r * classifierAcc μ X Y (c r) := by
  simp_rw [classifierAcc_def, predAgreement_sum s X Y c hsum]
  rw [integral_finsetSum s fun r hr ↦ (hint r hr).const_mul (β r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul]

end ClassifierAccuracy

/-! ### 2. Achievable Fairness–Accuracy Pairs, Proposition 1, and FA-ROC (`main.tex:233–315`) -/

section AchievabilityAndFaRoc

variable {Ω α G : Type*} [MeasurableSpace Ω] [Fintype G]

/-- **Achievability w.r.t. Demographic Parity (Definition 4, `main.tex:233–234`)**: a pair
`(ε, a)` is achievable w.r.t. DP if there exists a valid measurable probability classifier `c`
with `classifierAcc μ X Y c ≥ a` and `deltaDP μ X Z c ≤ ε`. -/
@[nolint defsWithUnderscore]
def IsAchievableDP (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (ε a : ℝ) : Prop :=
  ∃ c : α → ℝ, IsMeasurableProbClassifier μ X c ∧
    a ≤ classifierAcc μ X Y c ∧ deltaDP μ X Z c ≤ ε

/-- Definitional unfolding of `IsAchievableDP`. -/
theorem isAchievableDP_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (ε a : ℝ) :
    IsAchievableDP μ X Y Z ε a =
      (∃ c : α → ℝ, IsMeasurableProbClassifier μ X c ∧
        a ≤ classifierAcc μ X Y c ∧ deltaDP μ X Z c ≤ ε) := by rfl

/-- **Achievability w.r.t. Equalized Odds (Definition 4, `main.tex:233–234`)**: a pair
`(ε, a)` is achievable w.r.t. EO if there exists a valid measurable probability classifier `c`
with `classifierAcc μ X Y c ≥ a` and `deltaEO μ X Y Z c ≤ ε`. -/
@[nolint defsWithUnderscore]
def IsAchievableEO (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (ε a : ℝ) : Prop :=
  ∃ c : α → ℝ, IsMeasurableProbClassifier μ X c ∧
    a ≤ classifierAcc μ X Y c ∧ deltaEO μ X Y Z c ≤ ε

/-- Definitional unfolding of `IsAchievableEO`. -/
theorem isAchievableEO_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (ε a : ℝ) :
    IsAchievableEO μ X Y Z ε a =
      (∃ c : α → ℝ, IsMeasurableProbClassifier μ X c ∧
        a ≤ classifierAcc μ X Y c ∧ deltaEO μ X Y Z c ≤ ε) := by rfl

/-- Monotonicity of DP achievability: enlarging the bias allowance `ε ≤ ε'` and relaxing the
accuracy floor `a' ≤ a` preserves achievability. -/
theorem IsAchievableDP.mono {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {ε ε' a a' : ℝ} (h : IsAchievableDP μ X Y Z ε a) (hε : ε ≤ ε') (ha : a' ≤ a) :
    IsAchievableDP μ X Y Z ε' a' := by
  rcases h with ⟨c, hc, hacc, hdp⟩
  exact ⟨c, hc, ha.trans hacc, hdp.trans hε⟩

/-- Monotonicity of EO achievability: enlarging the bias allowance `ε ≤ ε'` and relaxing the
accuracy floor `a' ≤ a` preserves achievability. -/
theorem IsAchievableEO.mono {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {ε ε' a a' : ℝ} (h : IsAchievableEO μ X Y Z ε a) (hε : ε ≤ ε') (ha : a' ≤ a) :
    IsAchievableEO μ X Y Z ε' a' := by
  rcases h with ⟨c, hc, hacc, heo⟩
  exact ⟨c, hc, ha.trans hacc, heo.trans hε⟩

/-- Any DP-achievable pair `(ε, a)` has `0 ≤ ε`. -/
theorem IsAchievableDP.nonneg_eps {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {ε a : ℝ} (h : IsAchievableDP μ X Y Z ε a) :
    0 ≤ ε := by
  rcases h with ⟨c, _, _, hdp⟩
  exact (deltaDP_nonneg μ X Z c).trans hdp

/-- Any EO-achievable pair `(ε, a)` has `0 ≤ ε`. -/
theorem IsAchievableEO.nonneg_eps {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {ε a : ℝ} (h : IsAchievableEO μ X Y Z ε a) :
    0 ≤ ε := by
  rcases h with ⟨c, _, _, heo⟩
  exact (deltaEO_nonneg μ X Y Z c).trans heo

/-- On a probability space, any DP-achievable pair `(ε, a)` has `a ≤ 1`. -/
theorem IsAchievableDP.le_one_acc {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G} (hY : AEMeasurable Y μ)
    {ε a : ℝ} (h : IsAchievableDP μ X Y Z ε a) :
    a ≤ 1 := by
  rcases h with ⟨c, hc, hacc, _⟩
  exact hacc.trans (classifierAcc_le_one μ X Y hY hc)

/-- On a probability space, any EO-achievable pair `(ε, a)` has `a ≤ 1`. -/
theorem IsAchievableEO.le_one_acc {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G} (hY : AEMeasurable Y μ)
    {ε a : ℝ} (h : IsAchievableEO μ X Y Z ε a) :
    a ≤ 1 := by
  rcases h with ⟨c, hc, hacc, _⟩
  exact hacc.trans (classifierAcc_le_one μ X Y hY hc)

/-- Unconditional baseline achievability w.r.t. DP: on any probability space where every sensitive
group has nonzero probability, `(0, 1 / 2)` is achievable (witnessed by the constant `1 / 2`
classifier). -/
theorem isAchievableDP_zero_half (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (h0 : ∀ i : G, μ (groupEvent Z i) ≠ 0) :
    IsAchievableDP μ X Y Z 0 (1 / 2) := by
  refine ⟨fun _ ↦ 1 / 2, isMeasurableProbClassifier_const μ X (by norm_num) (by norm_num),
    (classifierAcc_const_half μ X Y).ge, ?_⟩
  exact le_of_eq (deltaDP_eq_zero_iff.mpr
    (hasDemographicParity_const μ X Z (1 / 2) h0 fun i ↦ measure_ne_top μ _))

/-- Unconditional baseline achievability w.r.t. EO: on any probability space where every group-label
slice has nonzero probability, `(0, 1 / 2)` is achievable (witnessed by the constant `1 / 2`
classifier). -/
theorem isAchievableEO_zero_half (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (h0 : ∀ (i : G) (y : Bool), μ (groupLabelEvent Y Z i y) ≠ 0) :
    IsAchievableEO μ X Y Z 0 (1 / 2) := by
  refine ⟨fun _ ↦ 1 / 2, isMeasurableProbClassifier_const μ X (by norm_num) (by norm_num),
    (classifierAcc_const_half μ X Y).ge, ?_⟩
  exact le_of_eq (deltaEO_eq_zero_iff.mpr
    (hasEqualizedOdds_const μ X Y Z (1 / 2) h0 fun i y ↦ measure_ne_top μ _))

/-- **Proposition 1 (, `main.tex:236–269`) for Demographic Parity**:
if $(\epsilon_r, a_r)_{r \in s}$ are DP-achievable fairness–accuracy pairs, then any convex
combination $(\sum_{r \in s} \beta_r \epsilon_r, \sum_{r \in s} \beta_r a_r)$ with
$\beta_r \ge 0$ and $\sum_{r \in s} \beta_r = 1$ is also DP-achievable. -/
theorem isAchievableDP_sum {ι : Type*} (s : Finset ι) (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G) (hY : AEMeasurable Y μ)
    {β ε a : ι → ℝ} (hβ : ∀ r ∈ s, 0 ≤ β r) (hsum : ∑ r ∈ s, β r = 1)
    (hach : ∀ r ∈ s, IsAchievableDP μ X Y Z (ε r) (a r)) :
    IsAchievableDP μ X Y Z (∑ r ∈ s, β r * ε r) (∑ r ∈ s, β r * a r) := by
  classical
  choose c hc hacc hdp using fun r (hr : r ∈ s) ↦ hach r hr
  let c' : ι → α → ℝ := fun r ↦ if hr : r ∈ s then c r hr else fun _ ↦ 1 / 2
  have hc' : ∀ r ∈ s, IsMeasurableProbClassifier μ X (c' r) := fun r hr ↦ by
    simpa [c', hr] using hc r hr
  refine ⟨fun x ↦ ∑ r ∈ s, β r * c' r x,
    isMeasurableProbClassifier_sum s μ X hc' hβ hsum, ?_, ?_⟩
  · rw [classifierAcc_sum s μ X Y c' hsum fun r hr ↦ integrable_predAgreement hY (hc' r hr)]
    refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (hβ r hr)
    simpa [c', hr] using hacc r hr
  · calc deltaDP μ X Z (fun x ↦ ∑ r ∈ s, β r * c' r x)
        ≤ ∑ r ∈ s, β r * deltaDP μ X Z (c' r) :=
          deltaDP_sum_le s μ X Z c' hβ fun i r hr ↦
            integrableOn_comp_of_isProbClassifier (hc' r hr).1 (hc' r hr).2 (groupEvent Z i)
      _ ≤ ∑ r ∈ s, β r * ε r := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (hβ r hr)
          simpa [c', hr] using hdp r hr

/-- **Proposition 1 (, `main.tex:236–269`) for Equalized Odds**:
if $(\epsilon_r, a_r)_{r \in s}$ are EO-achievable fairness–accuracy pairs, then any convex
combination $(\sum_{r \in s} \beta_r \epsilon_r, \sum_{r \in s} \beta_r a_r)$ with
$\beta_r \ge 0$ and $\sum_{r \in s} \beta_r = 1$ is also EO-achievable. -/
theorem isAchievableEO_sum {ι : Type*} (s : Finset ι) (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G) (hY : AEMeasurable Y μ)
    {β ε a : ι → ℝ} (hβ : ∀ r ∈ s, 0 ≤ β r) (hsum : ∑ r ∈ s, β r = 1)
    (hach : ∀ r ∈ s, IsAchievableEO μ X Y Z (ε r) (a r)) :
    IsAchievableEO μ X Y Z (∑ r ∈ s, β r * ε r) (∑ r ∈ s, β r * a r) := by
  classical
  choose c hc hacc heo using fun r (hr : r ∈ s) ↦ hach r hr
  let c' : ι → α → ℝ := fun r ↦ if hr : r ∈ s then c r hr else fun _ ↦ 1 / 2
  have hc' : ∀ r ∈ s, IsMeasurableProbClassifier μ X (c' r) := fun r hr ↦ by
    simpa [c', hr] using hc r hr
  refine ⟨fun x ↦ ∑ r ∈ s, β r * c' r x,
    isMeasurableProbClassifier_sum s μ X hc' hβ hsum, ?_, ?_⟩
  · rw [classifierAcc_sum s μ X Y c' hsum fun r hr ↦ integrable_predAgreement hY (hc' r hr)]
    refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (hβ r hr)
    simpa [c', hr] using hacc r hr
  · calc deltaEO μ X Y Z (fun x ↦ ∑ r ∈ s, β r * c' r x)
        ≤ ∑ r ∈ s, β r * deltaEO μ X Y Z (c' r) :=
          deltaEO_sum_le s μ X Y Z c' hβ fun y i r hr ↦
            integrableOn_comp_of_isProbClassifier (hc' r hr).1 (hc' r hr).2
              (groupLabelEvent Y Z i y)
      _ ≤ ∑ r ∈ s, β r * ε r := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (hβ r hr)
          simpa [c', hr] using heo r hr

/-- **Fairness–Accuracy Receiver Operating Characteristic w.r.t. Demographic Parity**
(`main.tex:309`): $\mathrm{FA\text{-}ROC}_{\mathrm{DP}} = \{(\epsilon, a) : (\epsilon, a) \text{ is
achievable w.r.t. DP}\}$. -/
@[nolint defsWithUnderscore]
def faRocDP (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | IsAchievableDP μ X Y Z p.1 p.2}

/-- Definitional unfolding of `faRocDP`. -/
theorem faRocDP_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G) :
    faRocDP μ X Y Z = {p : ℝ × ℝ | IsAchievableDP μ X Y Z p.1 p.2} := by rfl

/-- Membership characterization for `faRocDP`. -/
@[simp, grind =]
theorem mem_faRocDP_iff {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {p : ℝ × ℝ} :
    p ∈ faRocDP μ X Y Z ↔ IsAchievableDP μ X Y Z p.1 p.2 := by rfl

/-- **Fairness–Accuracy Receiver Operating Characteristic w.r.t. Equalized Odds**
(`main.tex:310`): $\mathrm{FA\text{-}ROC}_{\mathrm{EO}} = \{(\epsilon, a) : (\epsilon, a) \text{ is
achievable w.r.t. EO}\}$. -/
@[nolint defsWithUnderscore]
def faRocEO (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | IsAchievableEO μ X Y Z p.1 p.2}

/-- Definitional unfolding of `faRocEO`. -/
theorem faRocEO_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G) :
    faRocEO μ X Y Z = {p : ℝ × ℝ | IsAchievableEO μ X Y Z p.1 p.2} := by rfl

/-- Membership characterization for `faRocEO`. -/
@[simp, grind =]
theorem mem_faRocEO_iff {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {p : ℝ × ℝ} :
    p ∈ faRocEO μ X Y Z ↔ IsAchievableEO μ X Y Z p.1 p.2 := by rfl

/-- **Convexity of $\mathrm{FA\text{-}ROC}_{\mathrm{DP}}$ (Proposition 1,
)**: the set of all DP-achievable fairness–accuracy pairs is convex in
`ℝ × ℝ`. -/
theorem convex_faRocDP (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) (hY : AEMeasurable Y μ) :
    Convex ℝ (faRocDP μ X Y Z) := by
  intro p hp q hq u v hu hv huv
  have hsum : ∑ b : Bool, (if b then u else v) = 1 := by simp [huv]
  have h := isAchievableDP_sum Finset.univ μ X Y Z hY
    (β := fun b : Bool ↦ if b then u else v)
    (ε := fun b : Bool ↦ if b then p.1 else q.1)
    (a := fun b : Bool ↦ if b then p.2 else q.2)
    (fun b _ ↦ by cases b <;> assumption) hsum
    (fun b _ ↦ by cases b <;> simpa using (by first | exact hp | exact hq))
  simpa using h

/-- **Convexity of $\mathrm{FA\text{-}ROC}_{\mathrm{EO}}$ (Proposition 1,
)**: the set of all EO-achievable fairness–accuracy pairs is convex in
`ℝ × ℝ`. -/
theorem convex_faRocEO (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) (hY : AEMeasurable Y μ) :
    Convex ℝ (faRocEO μ X Y Z) := by
  intro p hp q hq u v hu hv huv
  have hsum : ∑ b : Bool, (if b then u else v) = 1 := by simp [huv]
  have h := isAchievableEO_sum Finset.univ μ X Y Z hY
    (β := fun b : Bool ↦ if b then u else v)
    (ε := fun b : Bool ↦ if b then p.1 else q.1)
    (a := fun b : Bool ↦ if b then p.2 else q.2)
    (fun b _ ↦ by cases b <;> assumption) hsum
    (fun b _ ↦ by cases b <;> simpa using (by first | exact hp | exact hq))
  simpa using h

/-- **Convex-hull achievability (Proposition 1, , `main.tex:238`)**:
for any set `S` of DP-achievable fairness–accuracy pairs, the convex hull `convexHull ℝ S` is
contained in $\mathrm{FA\text{-}ROC}_{\mathrm{DP}}$. -/
theorem convexHull_subset_faRocDP (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) (hY : AEMeasurable Y μ)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ faRocDP μ X Y Z) :
    convexHull ℝ S ⊆ faRocDP μ X Y Z :=
  convexHull_min hS (convex_faRocDP μ X Y Z hY)

/-- **Convex-hull achievability (Proposition 1, , `main.tex:238`)**:
for any set `S` of EO-achievable fairness–accuracy pairs, the convex hull `convexHull ℝ S` is
contained in $\mathrm{FA\text{-}ROC}_{\mathrm{EO}}$. -/
theorem convexHull_subset_faRocEO (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) (hY : AEMeasurable Y μ)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ faRocEO μ X Y Z) :
    convexHull ℝ S ⊆ faRocEO μ X Y Z :=
  convexHull_min hS (convex_faRocEO μ X Y Z hY)

/-- **Low-bias FA-ROC w.r.t. Demographic Parity (`main.tex:314`)**: all DP-achievable
fairness–accuracy pairs `(ε, a)` with bias at most the unconstrained threshold `ζ` (`ε ≤ ζ`). -/
@[nolint defsWithUnderscore]
def lowBiasFaRocDP (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (ζ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ faRocDP μ X Y Z | p.1 ≤ ζ}

/-- Definitional unfolding of `lowBiasFaRocDP`. -/
theorem lowBiasFaRocDP_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G) (ζ : ℝ) :
    lowBiasFaRocDP μ X Y Z ζ = {p ∈ faRocDP μ X Y Z | p.1 ≤ ζ} := by rfl

/-- Membership characterization for `lowBiasFaRocDP`. -/
@[simp, grind =]
theorem mem_lowBiasFaRocDP_iff {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {ζ : ℝ} {p : ℝ × ℝ} :
    p ∈ lowBiasFaRocDP μ X Y Z ζ ↔ IsAchievableDP μ X Y Z p.1 p.2 ∧ p.1 ≤ ζ := by rfl

/-- **Low-bias FA-ROC w.r.t. Equalized Odds (`main.tex:314`)**: all EO-achievable
fairness–accuracy pairs `(ε, a)` with bias at most the unconstrained threshold `ζ` (`ε ≤ ζ`). -/
@[nolint defsWithUnderscore]
def lowBiasFaRocEO (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (ζ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ faRocEO μ X Y Z | p.1 ≤ ζ}

/-- Definitional unfolding of `lowBiasFaRocEO`. -/
theorem lowBiasFaRocEO_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G) (ζ : ℝ) :
    lowBiasFaRocEO μ X Y Z ζ = {p ∈ faRocEO μ X Y Z | p.1 ≤ ζ} := by rfl

/-- Membership characterization for `lowBiasFaRocEO`. -/
@[simp, grind =]
theorem mem_lowBiasFaRocEO_iff {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {ζ : ℝ} {p : ℝ × ℝ} :
    p ∈ lowBiasFaRocEO μ X Y Z ζ ↔ IsAchievableEO μ X Y Z p.1 p.2 ∧ p.1 ≤ ζ := by rfl

/-- Convexity of the low-bias FA-ROC set `lowBiasFaRocDP μ X Y Z ζ`. -/
theorem convex_lowBiasFaRocDP (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) (hY : AEMeasurable Y μ) (ζ : ℝ) :
    Convex ℝ (lowBiasFaRocDP μ X Y Z ζ) := by
  intro p hp q hq u v hu hv huv
  refine ⟨(convex_faRocDP μ X Y Z hY) hp.1 hq.1 hu hv huv, ?_⟩
  calc (u • p + v • q).1 = u * p.1 + v * q.1 := rfl
    _ ≤ u * ζ + v * ζ :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 hu) (mul_le_mul_of_nonneg_left hq.2 hv)
    _ = ζ := by linear_combination ζ * huv

/-- Convexity of the low-bias FA-ROC set `lowBiasFaRocEO μ X Y Z ζ`. -/
theorem convex_lowBiasFaRocEO (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) (hY : AEMeasurable Y μ) (ζ : ℝ) :
    Convex ℝ (lowBiasFaRocEO μ X Y Z ζ) := by
  intro p hp q hq u v hu hv huv
  refine ⟨(convex_faRocEO μ X Y Z hY) hp.1 hq.1 hu hv huv, ?_⟩
  calc (u • p + v • q).1 = u * p.1 + v * q.1 := rfl
    _ ≤ u * ζ + v * ζ :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 hu) (mul_le_mul_of_nonneg_left hq.2 hv)
    _ = ζ := by linear_combination ζ * huv

end AchievabilityAndFaRoc

/-! ### 3. FA-ROC Accuracy Frontier, FA-AUC, and Low-Bias FA-AUC (`main.tex:312–315`, Figure 2) -/

section FaRocFrontierAndAuc

/-- Upper accuracy frontier
$f_{\mathrm{ROC}}(\epsilon) = \sup \{a \in \mathbb{R} : (\epsilon, a) \in S\}$ of a
fairness–accuracy tradeoff set `S : Set (ℝ × ℝ)` at bias level `ε : ℝ` (Figure 2(a)). -/
@[nolint defsWithUnderscore]
noncomputable def faRocFrontier (S : Set (ℝ × ℝ)) (ε : ℝ) : ℝ :=
  sSup {a : ℝ | (ε, a) ∈ S}

/-- Definitional unfolding of `faRocFrontier`. -/
theorem faRocFrontier_def (S : Set (ℝ × ℝ)) (ε : ℝ) :
    faRocFrontier S ε = sSup {a : ℝ | (ε, a) ∈ S} := by rfl

/-- When `{a : ℝ | (ε, a) ∈ S}` is nonempty and bounded above by `1`, `faRocFrontier S ε ≤ 1`. -/
theorem faRocFrontier_le_one {S : Set (ℝ × ℝ)} {ε : ℝ}
    (hne : {a : ℝ | (ε, a) ∈ S}.Nonempty) (hub : ∀ a, (ε, a) ∈ S → a ≤ 1) :
    faRocFrontier S ε ≤ 1 :=
  csSup_le hne hub

/-- When `(ε, a₀) ∈ S` and `{a : ℝ | (ε, a) ∈ S}` is bounded above, `a₀ ≤ faRocFrontier S ε`. -/
theorem le_faRocFrontier {S : Set (ℝ × ℝ)} {ε a₀ : ℝ}
    (hbdd : BddAbove {a : ℝ | (ε, a) ∈ S}) (hmem : (ε, a₀) ∈ S) :
    a₀ ≤ faRocFrontier S ε :=
  le_csSup hbdd hmem

/-- **Monotonicity of the FA-ROC frontier**: if `S` is upward-closed in `ε` on `[0, ∞)` and
every slice `{a | (ε, a) ∈ S}` for `ε ≥ 0` is nonempty and bounded above by `1`, then
`faRocFrontier S` is monotone non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_faRocFrontier {S : Set (ℝ × ℝ)}
    (hmono : ∀ {ε₁ ε₂ a : ℝ}, 0 ≤ ε₁ → ε₁ ≤ ε₂ → (ε₁, a) ∈ S → (ε₂, a) ∈ S)
    (hne : ∀ ε ≥ 0, {a : ℝ | (ε, a) ∈ S}.Nonempty)
    (hub : ∀ ε ≥ 0, ∀ a, (ε, a) ∈ S → a ≤ 1) :
    MonotoneOn (faRocFrontier S) (Set.Ici 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  exact csSup_le_csSup ⟨1, hub ε₂ hε₂⟩ (hne ε₁ hε₁) fun a ha ↦ hmono hε₁ hle ha

/-- **Concavity of the FA-ROC frontier**: if `S` is convex in `ℝ × ℝ` and every slice
`{a | (ε, a) ∈ S}` for `ε ≥ 0` is nonempty and bounded above by `1`, then `faRocFrontier S` is
concave on `[0, ∞)`. -/
theorem concaveOn_faRocFrontier {S : Set (ℝ × ℝ)} (hconv : Convex ℝ S)
    (hne : ∀ ε ≥ 0, {a : ℝ | (ε, a) ∈ S}.Nonempty)
    (hub : ∀ ε ≥ 0, ∀ a, (ε, a) ∈ S → a ≤ 1) :
    ConcaveOn ℝ (Set.Ici 0) (faRocFrontier S) := by
  refine ⟨convex_Ici (0 : ℝ), fun ε₁ hε₁ ε₂ hε₂ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_mul, zero_add] at huv ⊢
    rw [huv, one_mul, one_mul]
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [zero_mul, add_zero] at huv ⊢
    rw [huv, one_mul, one_mul]
  have hε_nn : 0 ≤ u * ε₁ + v * ε₂ := add_nonneg (mul_nonneg hu hε₁) (mul_nonneg hv hε₂)
  have hbdd : BddAbove {a : ℝ | (u * ε₁ + v * ε₂, a) ∈ S} := ⟨1, hub _ hε_nn⟩
  have hpair : ∀ a₁ a₂ : ℝ, (ε₁, a₁) ∈ S → (ε₂, a₂) ∈ S →
      u * a₁ + v * a₂ ≤ faRocFrontier S (u * ε₁ + v * ε₂) := by
    intro a₁ a₂ ha₁ ha₂
    have hm : u • (ε₁, a₁) + v • (ε₂, a₂) ∈ S := hconv ha₁ ha₂ hu hv huv
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hm
    exact le_csSup hbdd hm
  have hstep1 : ∀ a₂ : ℝ, (ε₂, a₂) ∈ S →
      u * faRocFrontier S ε₁ + v * a₂ ≤ faRocFrontier S (u * ε₁ + v * ε₂) := by
    intro a₂ ha₂
    have hle1 : faRocFrontier S ε₁ ≤ (faRocFrontier S (u * ε₁ + v * ε₂) - v * a₂) / u := by
      refine csSup_le (hne ε₁ hε₁) fun a₁ ha₁ ↦ ?_
      exact (le_div_iff₀ hu_pos).mpr (by linarith [hpair a₁ a₂ ha₁ ha₂])
    have hmul := mul_le_mul_of_nonneg_left hle1 hu
    rw [mul_div_cancel₀ _ hu_pos.ne'] at hmul
    linarith
  have hle2 : faRocFrontier S ε₂ ≤
      (faRocFrontier S (u * ε₁ + v * ε₂) - u * faRocFrontier S ε₁) / v := by
    refine csSup_le (hne ε₂ hε₂) fun a₂ ha₂ ↦ ?_
    exact (le_div_iff₀ hv_pos).mpr (by linarith [hstep1 a₂ ha₂])
  have hmul2 := mul_le_mul_of_nonneg_left hle2 hv
  rw [mul_div_cancel₀ _ hv_pos.ne'] at hmul2
  linarith

/-- **Saturation of the FA-ROC frontier above the unconstrained threshold `ζ`** (Figure 2(a)):
if `(ζ, a_unc) ∈ S` and `a_unc` upper-bounds the accuracy of every pair in `S`, then for all
`ε ≥ ζ`, `faRocFrontier S ε = a_unc`. -/
theorem faRocFrontier_eq_of_ge {S : Set (ℝ × ℝ)} {ζ a_unc ε : ℝ}
    (hmono : ∀ {ε₁ ε₂ a : ℝ}, ε₁ ≤ ε₂ → (ε₁, a) ∈ S → (ε₂, a) ∈ S)
    (hunc : (ζ, a_unc) ∈ S) (hmax : ∀ ε' a, (ε', a) ∈ S → a ≤ a_unc) (hε : ζ ≤ ε) :
    faRocFrontier S ε = a_unc := by
  apply le_antisymm
  · exact csSup_le ⟨a_unc, hmono hε hunc⟩ fun a ha ↦ hmax ε a ha
  · exact le_csSup ⟨a_unc, fun a ha ↦ hmax ε a ha⟩ (hmono hε hunc)

/-- **Area under the Fairness–Accuracy ROC curve (`FA-AUC`, Figure 2(a))**: normalized area
$\frac{1}{B} \int_0^B f_{\mathrm{ROC}}(\epsilon)\, d\epsilon$ over the bias range `[0, B]`
(with `B = 1` in normalized binary-group plots). -/
@[nolint defsWithUnderscore]
noncomputable def faAuc (S : Set (ℝ × ℝ)) (B : ℝ) : ℝ :=
  (∫ ε in (0 : ℝ)..B, faRocFrontier S ε) / B

/-- Definitional unfolding of `faAuc`. -/
theorem faAuc_def (S : Set (ℝ × ℝ)) (B : ℝ) :
    faAuc S B = (∫ ε in (0 : ℝ)..B, faRocFrontier S ε) / B := by rfl

/-- **Low-bias FA-AUC (`main.tex:314`, Figure 2(a))**: normalized area
$\frac{1}{\zeta} \int_0^\zeta f_{\mathrm{ROC}}(\epsilon)\, d\epsilon$ over the low-bias region
`[0, ζ]`, equal to $\mathrm{Area}(A) / \mathrm{Area}(A + C)$ in Figure 2(a). -/
@[nolint defsWithUnderscore]
noncomputable def lowBiasFaAuc (S : Set (ℝ × ℝ)) (ζ : ℝ) : ℝ :=
  (∫ ε in (0 : ℝ)..ζ, faRocFrontier S ε) / ζ

/-- Definitional unfolding of `lowBiasFaAuc`. -/
theorem lowBiasFaAuc_def (S : Set (ℝ × ℝ)) (ζ : ℝ) :
    lowBiasFaAuc S ζ = (∫ ε in (0 : ℝ)..ζ, faRocFrontier S ε) / ζ := by rfl

/-- `lowBiasFaAuc S ζ` equals `faAuc S ζ` (the normalized frontier integral over `[0, ζ]`). -/
theorem lowBiasFaAuc_eq_faAuc (S : Set (ℝ × ℝ)) (ζ : ℝ) :
    lowBiasFaAuc S ζ = faAuc S ζ := by rfl

/-- `lowBiasFaAuc S ζ` coincides with the normalized integral of the frontier of the restricted
low-bias set `{p ∈ S | p.1 ≤ ζ}` over `[0, ζ]` whenever `0 ≤ ζ`. -/
theorem lowBiasFaAuc_eq_integral_restricted (S : Set (ℝ × ℝ)) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    lowBiasFaAuc S ζ = (∫ ε in (0 : ℝ)..ζ, faRocFrontier {p ∈ S | p.1 ≤ ζ} ε) / ζ := by
  rw [lowBiasFaAuc_def]
  congr 1
  refine intervalIntegral.integral_congr fun ε hε ↦ ?_
  rw [Set.uIcc_of_le hζ] at hε
  simp only [faRocFrontier_def]
  congr 1
  ext a
  simp [hε.2]

/-- `[0, 1]` bounds on `faAuc S B` when `0 < B`, the frontier is monotone on `[0, B]`, and
takes values in `[0, 1]` on `[0, B]`. -/
theorem faAuc_mem_Icc {S : Set (ℝ × ℝ)} {B : ℝ} (hB : 0 < B)
    (hmono : MonotoneOn (faRocFrontier S) (Set.Icc 0 B))
    (hbnd : ∀ ε ∈ Set.Icc 0 B, faRocFrontier S ε ∈ Set.Icc 0 1) :
    faAuc S B ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : IntervalIntegrable (faRocFrontier S) volume 0 B :=
    (hmono.mono (by rw [Set.uIcc_of_le hB.le])).intervalIntegrable
  rw [faAuc_def]
  refine ⟨div_nonneg ?_ hB.le, (div_le_one hB).mpr ?_⟩
  · have h0 := intervalIntegral.integral_mono_on hB.le intervalIntegrable_const hint
      fun ε hε ↦ (hbnd ε hε).1
    simpa using h0
  · have h1 := intervalIntegral.integral_mono_on hB.le hint intervalIntegrable_const
      fun ε hε ↦ (hbnd ε hε).2
    simpa using h1

/-- `[0, 1]` bounds on `lowBiasFaAuc S ζ` when `0 < ζ`, the frontier is monotone on `[0, ζ]`,
and takes values in `[0, 1]` on `[0, ζ]`. -/
theorem lowBiasFaAuc_mem_Icc {S : Set (ℝ × ℝ)} {ζ : ℝ} (hζ : 0 < ζ)
    (hmono : MonotoneOn (faRocFrontier S) (Set.Icc 0 ζ))
    (hbnd : ∀ ε ∈ Set.Icc 0 ζ, faRocFrontier S ε ∈ Set.Icc 0 1) :
    lowBiasFaAuc S ζ ∈ Set.Icc (0 : ℝ) 1 :=
  faAuc_mem_Icc hζ hmono hbnd

/-- Order preservation of `faAuc`: if `S₁ ⊆ S₂`, both frontiers are monotone on `[0, B]`,
`S₁`-slices are nonempty, and `S₂`-slices are bounded above on `[0, B]`, then
`faAuc S₁ B ≤ faAuc S₂ B`. -/
theorem faAuc_mono_set {S₁ S₂ : Set (ℝ × ℝ)} {B : ℝ} (hB : 0 < B) (hsub : S₁ ⊆ S₂)
    (hmono₁ : MonotoneOn (faRocFrontier S₁) (Set.Icc 0 B))
    (hmono₂ : MonotoneOn (faRocFrontier S₂) (Set.Icc 0 B))
    (hne₁ : ∀ ε ∈ Set.Icc 0 B, {a : ℝ | (ε, a) ∈ S₁}.Nonempty)
    (hbdd₂ : ∀ ε ∈ Set.Icc 0 B, BddAbove {a : ℝ | (ε, a) ∈ S₂}) :
    faAuc S₁ B ≤ faAuc S₂ B := by
  have hint₁ : IntervalIntegrable (faRocFrontier S₁) volume 0 B :=
    (hmono₁.mono (by rw [Set.uIcc_of_le hB.le])).intervalIntegrable
  have hint₂ : IntervalIntegrable (faRocFrontier S₂) volume 0 B :=
    (hmono₂.mono (by rw [Set.uIcc_of_le hB.le])).intervalIntegrable
  rw [faAuc_def, faAuc_def]
  refine div_le_div_of_nonneg_right ?_ hB.le
  refine intervalIntegral.integral_mono_on hB.le hint₁ hint₂ fun ε hε ↦ ?_
  exact csSup_le_csSup (hbdd₂ ε hε) (hne₁ ε hε) fun a ha ↦ hsub ha

/-- Order preservation of `lowBiasFaAuc`: if `S₁ ⊆ S₂`, both frontiers are monotone on `[0, ζ]`,
`S₁`-slices are nonempty, and `S₂`-slices are bounded above on `[0, ζ]`, then
`lowBiasFaAuc S₁ ζ ≤ lowBiasFaAuc S₂ ζ`. -/
theorem lowBiasFaAuc_mono_set {S₁ S₂ : Set (ℝ × ℝ)} {ζ : ℝ} (hζ : 0 < ζ) (hsub : S₁ ⊆ S₂)
    (hmono₁ : MonotoneOn (faRocFrontier S₁) (Set.Icc 0 ζ))
    (hmono₂ : MonotoneOn (faRocFrontier S₂) (Set.Icc 0 ζ))
    (hne₁ : ∀ ε ∈ Set.Icc 0 ζ, {a : ℝ | (ε, a) ∈ S₁}.Nonempty)
    (hbdd₂ : ∀ ε ∈ Set.Icc 0 ζ, BddAbove {a : ℝ | (ε, a) ∈ S₂}) :
    lowBiasFaAuc S₁ ζ ≤ lowBiasFaAuc S₂ ζ :=
  faAuc_mono_set hζ hsub hmono₁ hmono₂ hne₁ hbdd₂

/-- **Exact low-bias masking identity (`main.tex:314`, Figure 2(a))**: when `0 < ζ ≤ B` and the
FA-ROC frontier saturates at the unconstrained accuracy `a_unc` on `[ζ, B]`, the overall `FA-AUC`
over `[0, B]` decomposes as the convex combination
$\mathrm{FA\text{-}AUC}(S, B) = \frac{\zeta}{B}\,\mathrm{LowBias\text{-}FA\text{-}AUC}(S, \zeta)
+ \left(1 - \frac{\zeta}{B}\right) a_{\mathrm{unc}}$. -/
theorem faAuc_eq_weighted_lowBiasFaAuc {S : Set (ℝ × ℝ)} {ζ B a_unc : ℝ}
    (hζ : 0 < ζ) (hζB : ζ ≤ B)
    (hint : IntervalIntegrable (faRocFrontier S) volume 0 ζ)
    (hsat : ∀ ε ∈ Set.Icc ζ B, faRocFrontier S ε = a_unc) :
    faAuc S B = (ζ / B) * lowBiasFaAuc S ζ + (1 - ζ / B) * a_unc := by
  have hB : 0 < B := hζ.trans_le hζB
  have hcongr : ∀ ε ∈ Set.uIoc ζ B, a_unc = faRocFrontier S ε := by
    intro ε hε
    rw [Set.uIoc_of_le hζB] at hε
    exact (hsat ε ⟨hε.1.le, hε.2⟩).symm
  have hint₂ : IntervalIntegrable (faRocFrontier S) volume ζ B :=
    intervalIntegrable_const.congr hcongr
  have hint_eq : ∫ ε in ζ..B, faRocFrontier S ε = (B - ζ) * a_unc := by
    have h1 : ∫ ε in ζ..B, faRocFrontier S ε = ∫ _ in ζ..B, a_unc := by
      refine intervalIntegral.integral_congr fun ε hε ↦ ?_
      rw [Set.uIcc_of_le hζB] at hε
      exact hsat ε hε
    rw [h1, intervalIntegral.integral_const, smul_eq_mul]
  have hsplit : ∫ ε in (0 : ℝ)..B, faRocFrontier S ε =
      (∫ ε in (0 : ℝ)..ζ, faRocFrontier S ε) + (B - ζ) * a_unc := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint hint₂, hint_eq]
  rw [faAuc_def, lowBiasFaAuc_def, hsplit]
  field_simp [hζ.ne', hB.ne']

/-- **Low-bias masking gap shrinkage (`main.tex:314`)**: if two tradeoff sets `S₁` and `S₂` share
the same unconstrained bias threshold `ζ ∈ (0, B]` and unconstrained accuracy `a_unc`, then the
difference in full `FA-AUC` is attenuated by `ζ / B` relative to `Low-bias FA-AUC`. -/
theorem faAuc_sub_eq_scaled_lowBiasFaAuc_sub {S₁ S₂ : Set (ℝ × ℝ)} {ζ B a_unc : ℝ}
    (hζ : 0 < ζ) (hζB : ζ ≤ B)
    (hint₁ : IntervalIntegrable (faRocFrontier S₁) volume 0 ζ)
    (hint₂ : IntervalIntegrable (faRocFrontier S₂) volume 0 ζ)
    (hsat₁ : ∀ ε ∈ Set.Icc ζ B, faRocFrontier S₁ ε = a_unc)
    (hsat₂ : ∀ ε ∈ Set.Icc ζ B, faRocFrontier S₂ ε = a_unc) :
    faAuc S₁ B - faAuc S₂ B = (ζ / B) * (lowBiasFaAuc S₁ ζ - lowBiasFaAuc S₂ ζ) := by
  rw [faAuc_eq_weighted_lowBiasFaAuc hζ hζB hint₁ hsat₁,
    faAuc_eq_weighted_lowBiasFaAuc hζ hζB hint₂ hsat₂]
  ring

end FaRocFrontierAndAuc

/-! ### 4. Concrete Non-Vacuity and Benchmark FA-ROC / FA-AUC Witness -/

section BenchmarkWitness

/-- Correlated joint distribution on `Ω = Bool × Bool` (feature `X = id`, label `Y = Prod.fst`,
sensitive group `Z = Prod.snd`) with weights `5/16` on `(true, true)` and `(false, false)` and
`3/16` on `(false, true)` and `(true, false)`. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkJointMeasure : Measure (Bool × Bool) :=
  (5 / 16 : ℝ≥0∞) • Measure.dirac (true, true) +
    (3 / 16 : ℝ≥0∞) • Measure.dirac (false, true) +
    (3 / 16 : ℝ≥0∞) • Measure.dirac (true, false) +
    (5 / 16 : ℝ≥0∞) • Measure.dirac (false, false)

private lemma ennreal_div_ofNat_ne_top (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ 0) :
    a / b ≠ ⊤ :=
  ENNReal.div_ne_top ha hb

instance : IsProbabilityMeasure benchmarkJointMeasure where
  measure_univ := by
    have h516 : (5 / 16 : ℝ≥0∞) ≠ ⊤ :=
      ennreal_div_ofNat_ne_top 5 16 ENNReal.ofNat_ne_top (by norm_num)
    have h316 : (3 / 16 : ℝ≥0∞) ≠ ⊤ :=
      ennreal_div_ofNat_ne_top 3 16 ENNReal.ofNat_ne_top (by norm_num)
    have h12 : (5 / 16 + 3 / 16 : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h516, h316⟩
    have h123 : (5 / 16 + 3 / 16 + 3 / 16 : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h12, h316⟩
    have h1234 : (5 / 16 + 3 / 16 + 3 / 16 + 5 / 16 : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨h123, h516⟩
    have h1 : ((5 / 16 + 3 / 16 + 3 / 16 + 5 / 16 : ℝ≥0∞)).toReal = (1 : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_add h123 h516, ENNReal.toReal_add h12 h316, ENNReal.toReal_add h516 h316]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num
    have h2 : (5 / 16 + 3 / 16 + 3 / 16 + 5 / 16 : ℝ≥0∞) = 1 :=
      (ENNReal.toReal_eq_toReal_iff' h1234 ENNReal.one_ne_top).mp h1
    simpa only [benchmarkJointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one] using h2

private theorem integrable_smul_dirac {c : ℝ≥0∞} (hc : c ≠ ⊤) (x : Bool × Bool)
    (f : Bool × Bool → ℝ) :
    Integrable f (c • Measure.dirac x) := by
  have : IsFiniteMeasure (c • Measure.dirac x) := ⟨by simp [lt_top_iff_ne_top, hc]⟩
  refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable ‖f x‖ ?_
  rw [ae_iff]
  simp [smul_apply]

private theorem integral_benchmark (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂benchmarkJointMeasure =
      (5 / 16) * f (true, true) + (3 / 16) * f (false, true) +
        (3 / 16) * f (true, false) + (5 / 16) * f (false, false) := by
  have h516 : (5 / 16 : ℝ≥0∞) ≠ ⊤ :=
    ennreal_div_ofNat_ne_top 5 16 ENNReal.ofNat_ne_top (by norm_num)
  have h316 : (3 / 16 : ℝ≥0∞) ≠ ⊤ :=
    ennreal_div_ofNat_ne_top 3 16 ENNReal.ofNat_ne_top (by norm_num)
  have h1 := integrable_smul_dirac h516 (true, true) f
  have h2 := integrable_smul_dirac h316 (false, true) f
  have h3 := integrable_smul_dirac h316 (true, false) f
  have h4 := integrable_smul_dirac h516 (false, false) f
  simp only [benchmarkJointMeasure]
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
    integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    smul_eq_mul]

private theorem benchmark_acc (c : Bool × Bool → ℝ) :
    classifierAcc benchmarkJointMeasure id Prod.fst c =
      (5 / 16) * c (true, true) + (3 / 16) * (1 - c (false, true)) +
        (3 / 16) * c (true, false) + (5 / 16) * (1 - c (false, false)) := by
  rw [classifierAcc_def, integral_benchmark]
  simp

private theorem measurableSet_benchmark_groupEvent (z : Bool) :
    MeasurableSet (groupEvent (Prod.snd : Bool × Bool → Bool) z) := by
  rw [groupEvent_def]
  exact (measurable_of_countable (Prod.snd : Bool × Bool → Bool)) (measurableSet_singleton z)

private theorem benchmark_groupEvent_real (z : Bool) :
    benchmarkJointMeasure.real (groupEvent Prod.snd z) = 1 / 2 := by
  have hmeas := measurableSet_benchmark_groupEvent z
  have hsum : ∫ ω, (groupEvent (Prod.snd : Bool × Bool → Bool) z).indicator (fun _ ↦ (1 : ℝ)) ω
      ∂benchmarkJointMeasure = 1 / 2 := by
    rw [integral_benchmark]
    cases z <;> simp [groupEvent_def] <;> norm_num
  simpa [integral_indicator hmeas] using hsum

private theorem benchmark_condPosRate_true (c : Bool × Bool → ℝ) :
    condPosRate benchmarkJointMeasure id Prod.snd c true =
      (5 / 8) * c (true, true) + (3 / 8) * c (false, true) := by
  have hmeas := measurableSet_benchmark_groupEvent true
  rw [condPosRate_def, setAverage_eq, benchmark_groupEvent_real true,
    ← integral_indicator hmeas, integral_benchmark]
  simp only [groupEvent_def, Set.indicator_apply, Set.mem_ofPred_eq, id_eq, ↓reduceIte,
    Bool.false_eq_true]
  ring

private theorem benchmark_condPosRate_false (c : Bool × Bool → ℝ) :
    condPosRate benchmarkJointMeasure id Prod.snd c false =
      (3 / 8) * c (true, false) + (5 / 8) * c (false, false) := by
  have hmeas := measurableSet_benchmark_groupEvent false
  rw [condPosRate_def, setAverage_eq, benchmark_groupEvent_real false,
    ← integral_indicator hmeas, integral_benchmark]
  simp only [groupEvent_def, Set.indicator_apply, Set.mem_ofPred_eq, id_eq, ↓reduceIte,
    Bool.true_eq_false]
  ring

private theorem benchmark_deltaDP (c : Bool × Bool → ℝ) :
    deltaDP benchmarkJointMeasure id Prod.snd c =
      |(5 / 4) * c (true, true) + (3 / 4) * c (false, true) -
        (3 / 4) * c (true, false) - (5 / 4) * c (false, false)| := by
  rw [deltaDP_bool_eq, pairwiseDP_def, benchmark_condPosRate_false, benchmark_condPosRate_true,
    abs_sub_comm, ← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
  congr 1
  ring

private theorem benchmark_acc_le (c : Bool × Bool → ℝ) (hc : IsProbClassifier c) :
    classifierAcc benchmarkJointMeasure id Prod.fst c ≤
      7 / 8 + deltaDP benchmarkJointMeasure id Prod.snd c / 4 := by
  rw [benchmark_acc, benchmark_deltaDP]
  have h01 : 0 ≤ c (false, true) := hc.nonneg (false, true)
  have h10 : c (true, false) ≤ 1 := hc.le_one (true, false)
  have habs := le_abs_self ((5 / 4) * c (true, true) + (3 / 4) * c (false, true) -
    (3 / 4) * c (true, false) - (5 / 4) * c (false, false))
  linarith

/-- **Exact benchmark FA-ROC and FA-AUC witness**: under `benchmarkJointMeasure` on `Bool × Bool`
with feature `X = id`, label `Y = Prod.fst`, and sensitive group `Z = Prod.snd`:
1. The unconstrained threshold is `ζ = 1 / 2` and unconstrained accuracy is `a_unc = 1`.
2. For every `ε ∈ [0, 1 / 2]`, `faRocFrontier (faRocDP ...) ε = 7 / 8 + ε / 4`.
3. For every `ε ≥ 1 / 2`, `faRocFrontier (faRocDP ...) ε = 1`.
4. Over `[0, 1]`, `lowBiasFaAuc (faRocDP ...) (1 / 2) = 15 / 16` and
   `faAuc (faRocDP ...) 1 = 31 / 32`. -/
theorem exists_bool_faRoc_and_auc_witness :
    let S := faRocDP benchmarkJointMeasure id Prod.fst Prod.snd
    (∀ ε ∈ Set.Icc (0 : ℝ) (1 / 2), faRocFrontier S ε = 7 / 8 + ε / 4) ∧
      (∀ ε ≥ (1 / 2 : ℝ), faRocFrontier S ε = 1) ∧
      lowBiasFaAuc S (1 / 2) = 15 / 16 ∧
      faAuc S 1 = 31 / 32 := by
  let S := faRocDP benchmarkJointMeasure id Prod.fst Prod.snd
  have hY : AEMeasurable (Prod.fst : Bool × Bool → Bool) benchmarkJointMeasure :=
    (measurable_of_countable _).aemeasurable
  have hgrp0 : ∀ z : Bool, benchmarkJointMeasure (groupEvent Prod.snd z) ≠ 0 := by
    intro z h0
    have hr := benchmark_groupEvent_real z
    simp [measureReal_def, h0] at hr
  have hbdd : ∀ ε : ℝ, BddAbove {a : ℝ | (ε, a) ∈ S} := fun ε ↦
    ⟨1, fun a ha ↦ ha.le_one_acc hY⟩
  have hfront_le : ∀ ε ≥ 0, faRocFrontier S ε ≤ 7 / 8 + ε / 4 := by
    intro ε hε
    refine csSup_le ?_ fun a ⟨c, hc, hacc, hdp⟩ ↦ ?_
    · exact ⟨1 / 2, (isAchievableDP_zero_half benchmarkJointMeasure id Prod.fst Prod.snd hgrp0).mono
        hε le_rfl⟩
    · linarith [benchmark_acc_le c hc.1]
  have hfront_low : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 2), faRocFrontier S ε = 7 / 8 + ε / 4 := by
    intro ε hε
    let cε : Bool × Bool → ℝ := fun x ↦ match x with
      | (true, true) => 4 / 5 + (2 / 5) * ε
      | (false, true) => 0
      | (true, false) => 1
      | (false, false) => 1 / 5 - (2 / 5) * ε
    have hcε : IsMeasurableProbClassifier benchmarkJointMeasure id cε := by
      refine ⟨isProbClassifier_iff.mpr fun x ↦ ?_, (measurable_of_countable cε).aemeasurable⟩
      rcases x with ⟨_ | _, _ | _⟩ <;> simp only [cε] <;> constructor <;> linarith [hε.1, hε.2]
    have hdp_eq : deltaDP benchmarkJointMeasure id Prod.snd cε = ε := by
      rw [benchmark_deltaDP]
      simp only [cε]
      rw [abs_of_nonneg (by linarith [hε.1])]
      ring
    have hacc_eq : classifierAcc benchmarkJointMeasure id Prod.fst cε = 7 / 8 + ε / 4 := by
      rw [benchmark_acc]
      simp only [cε]
      ring
    exact le_antisymm (hfront_le ε hε.1)
      (le_faRocFrontier (hbdd ε) ⟨cε, hcε, hacc_eq.ge, hdp_eq.le⟩)
  have hfront_high : ∀ ε ≥ (1 / 2 : ℝ), faRocFrontier S ε = 1 := by
    intro ε hε
    let cunc : Bool × Bool → ℝ := fun x ↦ if x.1 then 1 else 0
    have hcunc : IsMeasurableProbClassifier benchmarkJointMeasure id cunc := by
      refine ⟨isProbClassifier_iff.mpr fun x ↦ ?_, (measurable_of_countable cunc).aemeasurable⟩
      rcases x with ⟨_ | _, _ | _⟩ <;> simp [cunc]
    have hdp_eq : deltaDP benchmarkJointMeasure id Prod.snd cunc = 1 / 2 := by
      rw [benchmark_deltaDP]
      simp only [cunc]
      norm_num
    have hacc_eq : classifierAcc benchmarkJointMeasure id Prod.fst cunc = 1 := by
      rw [benchmark_acc]
      simp only [cunc]
      norm_num
    have hmem : (1 / 2, (1 : ℝ)) ∈ S := ⟨cunc, hcunc, hacc_eq.ge, hdp_eq.le⟩
    refine faRocFrontier_eq_of_ge (fun hle hp ↦ hp.mono hle le_rfl) hmem
      (fun ε' a ha ↦ ha.le_one_acc hY) hε
  have hint_low : IntervalIntegrable (faRocFrontier S) volume 0 (1 / 2) := by
    refine ((by fun_prop : Continuous (fun ε : ℝ ↦ 7 / 8 + ε / 4)).intervalIntegrable 0 (1 / 2))
      |>.congr fun ε hε ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hε
    exact (hfront_low ε ⟨hε.1.le, hε.2⟩).symm
  have hlow_auc : lowBiasFaAuc S (1 / 2) = 15 / 16 := by
    rw [lowBiasFaAuc_def]
    have hcongr : ∫ ε in (0 : ℝ)..(1 / 2), faRocFrontier S ε =
        ∫ ε in (0 : ℝ)..(1 / 2), (7 / 8 + ε / 4) := by
      refine intervalIntegral.integral_congr fun ε hε ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hε
      exact hfront_low ε hε
    rw [hcongr]
    have hderiv : ∀ ε ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ (7 / 8) * x + (1 / 8) * x ^ 2) (7 / 8 + ε / 4) ε := by
      intro ε _
      have hd1 : HasDerivAt (fun x : ℝ ↦ (7 / 8) * x) (7 / 8) ε := by
        simpa using (hasDerivAt_id ε).const_mul (7 / 8 : ℝ)
      have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 8) * x ^ 2) (ε / 4) ε := by
        convert (hasDerivAt_pow 2 ε).const_mul (1 / 8 : ℝ) using 1
        ring
      exact hd1.add hd2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))
    rw [hftc]
    norm_num
  have hfull_auc : faAuc S 1 = 31 / 32 := by
    rw [faAuc_eq_weighted_lowBiasFaAuc (ζ := 1 / 2) (B := 1) (a_unc := 1)
      (by norm_num) (by norm_num) hint_low (fun ε hε ↦ hfront_high ε hε.1), hlow_auc]
    norm_num
  exact ⟨hfront_low, hfront_high, hlow_auc, hfull_auc⟩

end BenchmarkWitness

end Papers.arxiv_2306_16552
