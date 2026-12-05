module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Vexler, Alan D. Hutson, "A
   Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric
   Applications", arXiv:2303.07986, https://arxiv.org/abs/2303.07986. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.TwoMeasureSufficiency
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Characterization of Most and More Powerful Test Statistics

Formalizes Section 1 and Propositions 1.1 and 2.1 (`\label{pr1}`,
Section 2.2 `\label{sc22}`, together with Appendix proofs at `Paper.tex:938-1000`) of Albert
Vexler and Alan D. Hutson, *A Characterization of Most(More) Powerful Test Statistics with Simple
Nonparametric Applications* (`arXiv:2303.07986`), verified under standard Lean axioms:

## Main declarations

- **Likelihood ratio, power orderings, and monotone invariance (Section 1)**:
  `Papers.arxiv_2303_07986.likelihoodRatio`, `Papers.arxiv_2303_07986.IsMostPowerfulStat`,
  `Papers.arxiv_2303_07986.IsRandomizedMostPowerfulStat`,
  `Papers.arxiv_2303_07986.IsMorePowerfulStat`,
  `Papers.arxiv_2303_07986.isMostPowerfulStat_likelihoodRatio`,
  `Papers.arxiv_2303_07986.isMostPowerfulStat_comp_strictMono`,
  `Papers.arxiv_2303_07986.isMorePowerfulStat_comp_strictMono`.
- **Marginal calibration, interval squeeze, and non-sufficiency counterexample (Proposition 1.1)**:
  `Papers.arxiv_2303_07986.IsCalibratedStat`,
  `Papers.arxiv_2303_07986.proposition_1_1_calibrated`,
  `Papers.arxiv_2303_07986.proposition_1_1_density`,
  `Papers.arxiv_2303_07986.likelihoodRatio_interval_prob_bounds`,
  `Papers.arxiv_2303_07986.likelihoodRatio_hasDerivAt_cdf_eq`,
  `Papers.arxiv_2303_07986.self_likelihoodRatio_eq`,
  `Papers.arxiv_2303_07986.exists_marginal_calibrated_not_mostPowerful`.
- **Joint calibration and rectangle probability bounds (Proposition 2.1)**:
  `Papers.arxiv_2303_07986.IsJointlyCalibratedStat`,
  `Papers.arxiv_2303_07986.eqOn_Ici_prod_fst_mul_of_isJointlyCalibratedStat_withDensity`,
  `Papers.arxiv_2303_07986.proposition_2_1_jointlyCalibrated`,
  `Papers.arxiv_2303_07986.proposition_2_1_joint_density`,
  `Papers.arxiv_2303_07986.likelihoodRatio_rect_prob_bounds`,
  `Papers.arxiv_2303_07986.marginal_density_eq_of_joint_density_eq`,
  `Papers.arxiv_2303_07986.ae_eq_of_isJointlyCalibratedStat_self`,
  `Papers.arxiv_2303_07986.isJointlyCalibratedStat_iff_ae_eq_of_withDensity`.

## Source correspondence

- `Paper.tex` lines 151–198,
  lines 246–257, and lines 938–1000 (Appendix).
-/

public section

namespace Papers.arxiv_2303_07986

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology

/-! ### 1. Likelihood Ratio, Power Orderings, and Monotone Invariance -/

section LikelihoodRatioAndPower

/-- Extended real-valued likelihood ratio $\Lambda(x) = f_1(x) / f_0(x)$ on $\{f_0 > 0\}$ and $0$
elsewhere. -/
@[expose] noncomputable def likelihoodRatio {Ω : Type*} (f₀ f₁ : Ω → ℝ) (x : Ω) : ℝ :=
  if 0 < f₀ x then f₁ x / f₀ x else 0

/-- Definitional unfolding of `likelihoodRatio`. -/
lemma likelihoodRatio_def {Ω : Type*} (f₀ f₁ : Ω → ℝ) :
    likelihoodRatio f₀ f₁ = fun x ↦ if 0 < f₀ x then f₁ x / f₀ x else 0 := rfl

/-- Pointwise evaluation of `likelihoodRatio`. -/
@[simp, grind =] lemma likelihoodRatio_apply {Ω : Type*} (f₀ f₁ : Ω → ℝ) (x : Ω) :
    likelihoodRatio f₀ f₁ x = if 0 < f₀ x then f₁ x / f₀ x else 0 := rfl

/-- On the positivity locus $\{f_0 > 0\}$, `likelihoodRatio f₀ f₁ x` equals `f₁ x / f₀ x`. -/
lemma likelihoodRatio_of_pos {Ω : Type*} {f₀ f₁ : Ω → ℝ} {x : Ω} (hx : 0 < f₀ x) :
    likelihoodRatio f₀ f₁ x = f₁ x / f₀ x := by
  rw [likelihoodRatio_apply, ite_eq_left hx]

/-- Nonnegativity of `likelihoodRatio f₀ f₁` whenever $f_1 \ge 0$. -/
lemma likelihoodRatio_nonneg {Ω : Type*} (f₀ : Ω → ℝ) {f₁ : Ω → ℝ} (hf₁ : 0 ≤ f₁) (x : Ω) :
    0 ≤ likelihoodRatio f₀ f₁ x := by
  rw [likelihoodRatio_apply]
  by_cases hx : 0 < f₀ x
  · rw [ite_eq_left hx]; exact div_nonneg (hf₁ x) hx.le
  · rw [ite_eq_right hx]

/-- Borel measurability of `likelihoodRatio f₀ f₁` for measurable densities $f_0, f_1$. -/
theorem measurable_likelihoodRatio {Ω : Type*} [MeasurableSpace Ω] {f₀ f₁ : Ω → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) : Measurable (likelihoodRatio f₀ f₁) :=
  Measurable.ite (measurableSet_lt measurable_const hf₀) (hf₁.div hf₀) measurable_const

/-- Density representation $P_1 = \Lambda \cdot P_0$ when $P_k = f_k \cdot \tau$ and $f_0 > 0$
$\tau$-almost everywhere. -/
theorem withDensity_eq_withDensity_likelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x) :
    P₁ = P₀.withDensity (fun x ↦ ENNReal.ofReal (likelihoodRatio f₀ f₁ x)) := by
  simpa only [likelihoodRatio_def] using
    withDensity_eq_withDensity_div hP₀ hP₁ hf₀_meas hf₁_meas hf₀_pos

/-- Non-randomized upper-tail most powerful test statistic property: every strict $\{T > C\}$ and
non-strict $\{T \ge C\}$ threshold test is most powerful at its own Type I size. -/
@[expose] def IsMostPowerfulStat {Ω : Type*} [MeasurableSpace Ω]
    (P₀ P₁ : Measure Ω) (T : Ω → ℝ) : Prop :=
  (∀ C : ℝ, IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' Ioi C).indicator 1) P₀)
    ((T ⁻¹' Ioi C).indicator 1)) ∧
  (∀ C : ℝ, IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' Ici C).indicator 1) P₀)
    ((T ⁻¹' Ici C).indicator 1))

/-- Definitional unfolding of `IsMostPowerfulStat`. -/
lemma isMostPowerfulStat_def {Ω : Type*} [MeasurableSpace Ω] (P₀ P₁ : Measure Ω) (T : Ω → ℝ) :
    IsMostPowerfulStat P₀ P₁ T =
      ((∀ C : ℝ, IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' Ioi C).indicator 1) P₀)
          ((T ⁻¹' Ioi C).indicator 1)) ∧
        (∀ C : ℝ, IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' Ici C).indicator 1) P₀)
          ((T ⁻¹' Ici C).indicator 1))) := rfl

/-- Equivalence characterization of `IsMostPowerfulStat`. -/
@[simp, grind =] lemma isMostPowerfulStat_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T : Ω → ℝ} :
    IsMostPowerfulStat P₀ P₁ T ↔
      (∀ C : ℝ, IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' Ioi C).indicator 1) P₀)
        ((T ⁻¹' Ioi C).indicator 1)) ∧
      (∀ C : ℝ, IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' Ici C).indicator 1) P₀)
        ((T ⁻¹' Ici C).indicator 1)) := Iff.rfl

/-- Randomized upper-tail most powerful test statistic property: for all $C \in \mathbb{R}$ and
$\gamma \in [0, 1]$, `statThresholdTest T C γ` is most powerful at its own Type I size. -/
@[expose] def IsRandomizedMostPowerfulStat {Ω : Type*} [MeasurableSpace Ω]
    (P₀ P₁ : Measure Ω) (T : Ω → ℝ) : Prop :=
  ∀ C : ℝ, ∀ γ ∈ Icc (0 : ℝ) 1,
    IsMostPowerfulTest P₀ P₁ (testPower (statThresholdTest T C γ) P₀) (statThresholdTest T C γ)

/-- Definitional unfolding of `IsRandomizedMostPowerfulStat`. -/
lemma isRandomizedMostPowerfulStat_def {Ω : Type*} [MeasurableSpace Ω]
    (P₀ P₁ : Measure Ω) (T : Ω → ℝ) :
    IsRandomizedMostPowerfulStat P₀ P₁ T =
      (∀ C : ℝ, ∀ γ ∈ Icc (0 : ℝ) 1,
        IsMostPowerfulTest P₀ P₁ (testPower (statThresholdTest T C γ) P₀)
          (statThresholdTest T C γ)) := rfl

/-- Equivalence characterization of `IsRandomizedMostPowerfulStat`. -/
@[simp, grind =] lemma isRandomizedMostPowerfulStat_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T : Ω → ℝ} :
    IsRandomizedMostPowerfulStat P₀ P₁ T ↔
      ∀ C : ℝ, ∀ γ ∈ Icc (0 : ℝ) 1,
        IsMostPowerfulTest P₀ P₁ (testPower (statThresholdTest T C γ) P₀)
          (statThresholdTest T C γ) := Iff.rfl

/-- Randomized threshold optimality implies non-randomized strict and non-strict threshold
optimality (evaluating at $\gamma = 0$ and $\gamma = 1$). -/
theorem IsRandomizedMostPowerfulStat.isMostPowerfulStat {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T : Ω → ℝ} (h : IsRandomizedMostPowerfulStat P₀ P₁ T) :
    IsMostPowerfulStat P₀ P₁ T := by
  refine ⟨fun C ↦ ?_, fun C ↦ ?_⟩
  · have h0 : (T ⁻¹' Ioi C).indicator (1 : Ω → ℝ) = statThresholdTest T C 0 := by
      ext ω; rw [statThresholdTest_apply]; by_cases hω : C < T ω <;> simp [hω]
    rw [h0]; exact h C 0 (left_mem_Icc.mpr zero_le_one)
  · have h1 : (T ⁻¹' Ici C).indicator (1 : Ω → ℝ) = statThresholdTest T C 1 := by
      ext ω; rw [statThresholdTest_apply]
      by_cases hω : C < T ω
      · simp [hω, hω.le]
      · by_cases heq : T ω = C
        · simp [heq]
        · simp [hω, heq, lt_of_le_of_ne (not_lt.mp hω) heq]
    rw [h1]; exact h C 1 (right_mem_Icc.mpr zero_le_one)

/-- When $P_1 \ll P_0$ and $T$ has no atoms under $P_0$, `IsMostPowerfulStat` implies
`IsRandomizedMostPowerfulStat`. -/
theorem IsMostPowerfulStat.isRandomizedMostPowerfulStat_of_atomless {Ω : Type*}
    [MeasurableSpace Ω] {P₀ P₁ : Measure Ω} {T : Ω → ℝ} (hac : P₁ ≪ P₀)
    (hT_meas : Measurable T) (hatom : ∀ c : ℝ, P₀ {ω | T ω = c} = 0)
    (hmp : IsMostPowerfulStat P₀ P₁ T) : IsRandomizedMostPowerfulStat P₀ P₁ T := by
  intro C γ hγ
  have hae₀ : statThresholdTest T C γ =ᵐ[P₀] (T ⁻¹' Ioi C).indicator 1 := by
    have hnull : ∀ᵐ ω ∂P₀, T ω ≠ C := by
      rw [ae_iff]; simpa [Classical.not_not] using hatom C
    filter_upwards [hnull] with ω hne
    rw [statThresholdTest_apply]
    by_cases hgt : C < T ω
    · simp [hgt]
    · simp [hgt, hne]
  have hp₀ : testPower (statThresholdTest T C γ) P₀ =
      testPower ((T ⁻¹' Ioi C).indicator 1) P₀ := by
    rw [testPower_def, testPower_def]
    exact integral_congr_ae hae₀
  have hp₁ : testPower (statThresholdTest T C γ) P₁ =
      testPower ((T ⁻¹' Ioi C).indicator 1) P₁ := by
    rw [testPower_def, testPower_def]
    exact integral_congr_ae (hac hae₀)
  obtain ⟨_, _, hdom⟩ := isMostPowerfulTest_iff.mp (hmp.1 C)
  rw [isMostPowerfulTest_iff]
  refine ⟨isRandomizedTest_statThresholdTest hT_meas C hγ, le_rfl, fun φ hφ hle ↦ ?_⟩
  rw [hp₁]
  exact hdom φ hφ (hle.trans_eq hp₀)

/-- Comparative upper-tail power dominance: $T_1$ is at least as powerful as $T_2$ across all
matching Type I error thresholds. -/
@[expose] def IsMorePowerfulStat {Ω : Type*} [MeasurableSpace Ω]
    (P₀ P₁ : Measure Ω) (T₁ T₂ : Ω → ℝ) : Prop :=
  (∀ C U : ℝ, P₀.real (T₂ ⁻¹' Ioi U) ≤ P₀.real (T₁ ⁻¹' Ioi C) →
    P₁.real (T₂ ⁻¹' Ioi U) ≤ P₁.real (T₁ ⁻¹' Ioi C)) ∧
  (∀ C U : ℝ, P₀.real (T₂ ⁻¹' Ici U) ≤ P₀.real (T₁ ⁻¹' Ici C) →
    P₁.real (T₂ ⁻¹' Ici U) ≤ P₁.real (T₁ ⁻¹' Ici C))

/-- Definitional unfolding of `IsMorePowerfulStat`. -/
lemma isMorePowerfulStat_def {Ω : Type*} [MeasurableSpace Ω]
    (P₀ P₁ : Measure Ω) (T₁ T₂ : Ω → ℝ) :
    IsMorePowerfulStat P₀ P₁ T₁ T₂ =
      ((∀ C U : ℝ, P₀.real (T₂ ⁻¹' Ioi U) ≤ P₀.real (T₁ ⁻¹' Ioi C) →
          P₁.real (T₂ ⁻¹' Ioi U) ≤ P₁.real (T₁ ⁻¹' Ioi C)) ∧
        (∀ C U : ℝ, P₀.real (T₂ ⁻¹' Ici U) ≤ P₀.real (T₁ ⁻¹' Ici C) →
          P₁.real (T₂ ⁻¹' Ici U) ≤ P₁.real (T₁ ⁻¹' Ici C))) := rfl

/-- Equivalence characterization of `IsMorePowerfulStat`. -/
@[simp, grind =] lemma isMorePowerfulStat_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T₁ T₂ : Ω → ℝ} :
    IsMorePowerfulStat P₀ P₁ T₁ T₂ ↔
      (∀ C U : ℝ, P₀.real (T₂ ⁻¹' Ioi U) ≤ P₀.real (T₁ ⁻¹' Ioi C) →
        P₁.real (T₂ ⁻¹' Ioi U) ≤ P₁.real (T₁ ⁻¹' Ioi C)) ∧
      (∀ C U : ℝ, P₀.real (T₂ ⁻¹' Ici U) ≤ P₀.real (T₁ ⁻¹' Ici C) →
        P₁.real (T₂ ⁻¹' Ici U) ≤ P₁.real (T₁ ⁻¹' Ici C)) := Iff.rfl

/-- Any most powerful statistic dominates every measurable competitor statistic. -/
theorem IsMorePowerfulStat.of_isMostPowerfulStat {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T₁ T₂ : Ω → ℝ} (hmp : IsMostPowerfulStat P₀ P₁ T₁)
    (hT₂ : Measurable T₂) : IsMorePowerfulStat P₀ P₁ T₁ T₂ := by
  refine ⟨fun C U h₀ ↦ ?_, fun C U h₀ ↦ ?_⟩
  · have hdom := (isMostPowerfulTest_iff.mp (hmp.1 C)).2.2
      ((T₂ ⁻¹' Ioi U).indicator 1) (isRandomizedTest_indicator_one (hT₂ measurableSet_Ioi))
    have h₁ := (isMostPowerfulTest_iff.mp (hmp.1 C)).1.measurable
    have hm_eq : MeasurableSet {x | (T₁ ⁻¹' Ioi C).indicator (1 : Ω → ℝ) x = 1} :=
      measurableSet_eq_fun h₁ measurable_const
    have hmC : MeasurableSet (T₁ ⁻¹' Ioi C) := by
      convert hm_eq using 1; ext x; by_cases hx : x ∈ T₁ ⁻¹' Ioi C <;> simp [hx]
    rw [testPower_indicator_one (hT₂ measurableSet_Ioi), testPower_indicator_one hmC,
      testPower_indicator_one (hT₂ measurableSet_Ioi), testPower_indicator_one hmC] at hdom
    exact hdom h₀
  · have hdom := (isMostPowerfulTest_iff.mp (hmp.2 C)).2.2
      ((T₂ ⁻¹' Ici U).indicator 1) (isRandomizedTest_indicator_one (hT₂ measurableSet_Ici))
    have h₁ := (isMostPowerfulTest_iff.mp (hmp.2 C)).1.measurable
    have hm_eq : MeasurableSet {x | (T₁ ⁻¹' Ici C).indicator (1 : Ω → ℝ) x = 1} :=
      measurableSet_eq_fun h₁ measurable_const
    have hmC : MeasurableSet (T₁ ⁻¹' Ici C) := by
      convert hm_eq using 1; ext x; by_cases hx : x ∈ T₁ ⁻¹' Ici C <;> simp [hx]
    rw [testPower_indicator_one (hT₂ measurableSet_Ici), testPower_indicator_one hmC,
      testPower_indicator_one (hT₂ measurableSet_Ici), testPower_indicator_one hmC] at hdom
    exact hdom h₀

/-- If $P_1 = \Lambda \cdot P_0$ with measurable $\Lambda \ge 0$ $P_0$-almost everywhere, then
$\Lambda$ satisfies `IsRandomizedMostPowerfulStat`. -/
theorem isRandomizedMostPowerfulStat_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) :
    IsRandomizedMostPowerfulStat P₀ P₁ Λ :=
  fun C _ hγ ↦ isMostPowerfulTest_statThresholdTest_of_withDensity hP₁ hΛ_meas hΛ_nonneg C hγ

/-- If $P_1 = \Lambda \cdot P_0$ with measurable $\Lambda \ge 0$ $P_0$-almost everywhere, then
$\Lambda$ satisfies `IsMostPowerfulStat`. -/
theorem isMostPowerfulStat_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) :
    IsMostPowerfulStat P₀ P₁ Λ :=
  ⟨isMostPowerfulTest_indicator_Ioi_of_withDensity hP₁ hΛ_meas hΛ_nonneg,
   isMostPowerfulTest_indicator_Ici_of_withDensity hP₁ hΛ_meas hΛ_nonneg⟩

/-- Neyman–Pearson optimality of `likelihoodRatio f₀ f₁` when $P_k = f_k \cdot \tau$ with
$f_1 \ge 0$ and $f_0 > 0$ $\tau$-almost everywhere. -/
theorem isMostPowerfulStat_likelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x) :
    IsMostPowerfulStat P₀ P₁ (likelihoodRatio f₀ f₁) :=
  isMostPowerfulStat_of_withDensity
    (withDensity_eq_withDensity_likelihoodRatio hP₀ hP₁ hf₀_meas hf₁_meas hf₀_pos)
    (measurable_likelihoodRatio hf₀_meas hf₁_meas)
    (ae_of_all P₀ (likelihoodRatio_nonneg f₀ hf₁_nonneg))

private lemma strictMono_preimage_upper_cases {L : ℝ → ℝ} (hL : StrictMono L) {U : Set ℝ}
    (hU : ∀ ⦃x y : ℝ⦄, x ∈ U → x ≤ y → y ∈ U) :
    L ⁻¹' U = ∅ ∨ L ⁻¹' U = univ ∨ (∃ s : ℝ, L ⁻¹' U = Ioi s) ∨ (∃ s : ℝ, L ⁻¹' U = Ici s) := by
  set S : Set ℝ := L ⁻¹' U
  by_cases hS : S = ∅
  · exact Or.inl hS
  by_cases hSc : Sᶜ = ∅
  · exact Or.inr (Or.inl (compl_empty_iff.mp hSc))
  obtain ⟨y₀, hy₀⟩ := nonempty_iff_ne_empty.mpr hS
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hSc
  have hbdd : BddBelow S := ⟨x₀, fun y hy ↦ by
    by_contra hlt
    exact hx₀ (hU hy (hL.monotone (not_le.mp hlt).le))⟩
  set s := sInf S
  by_cases hs : s ∈ S
  · exact Or.inr (Or.inr (Or.inr ⟨s, Set.ext fun x ↦
      ⟨fun hx ↦ csInf_le hbdd hx, fun hx ↦ hU hs (hL.monotone hx)⟩⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨s, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩))
    · exact lt_of_le_of_ne (csInf_le hbdd hx) fun hxs ↦ hs (hxs ▸ hx)
    · by_contra hxS
      have hle : ∀ y ∈ S, x ≤ y := fun y hy ↦ by
        by_contra hyx
        exact hxS (hU hy (hL.monotone (not_le.mp hyx).le))
      exact not_lt_of_ge (le_csInf ⟨y₀, hy₀⟩ hle) hx

private lemma isMostPowerfulTest_of_strictMono_preimage {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hac : P₁ ≪ P₀) {T : Ω → ℝ} (hT : IsMostPowerfulStat P₀ P₁ T) {S : Set ℝ}
    (hS : S = ∅ ∨ S = univ ∨ (∃ s : ℝ, S = Ioi s) ∨ (∃ s : ℝ, S = Ici s)) :
    IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' S).indicator 1) P₀)
      ((T ⁻¹' S).indicator 1) := by
  rcases hS with rfl | rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · simp only [preimage_empty, indicator_empty]
    rw [isMostPowerfulTest_iff]
    refine ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, le_rfl, fun φ hφ hle ↦ ?_⟩
    rw [testPower_def, testPower_def] at hle ⊢
    have h0 : ∫ ω, φ ω ∂P₀ = 0 := le_antisymm (by simpa using hle) (integral_nonneg hφ.nonneg)
    have hae₁ : φ =ᵐ[P₁] 0 :=
      hac ((integral_eq_zero_iff_of_nonneg hφ.nonneg (hφ.integrable P₀)).1 h0)
    rw [integral_congr_ae hae₁, Pi.zero_def, integral_zero]
  · simp only [preimage_univ, indicator_univ, testPower_one_left, probReal_univ]
    rw [isMostPowerfulTest_iff]
    refine ⟨isRandomizedTest_const ⟨zero_le_one, le_rfl⟩, by simp, fun φ hφ _ ↦ ?_⟩
    simpa only [testPower_one_left, probReal_univ] using hφ.testPower_le_one P₁
  · exact hT.1 s
  · exact hT.2 s

/-- Invariance of `IsMostPowerfulStat` under post-composition by any strictly increasing function
$L : \mathbb{R} \to \mathbb{R}$ when $P_1 \ll P_0$. -/
theorem isMostPowerfulStat_comp_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hac : P₁ ≪ P₀) {T : Ω → ℝ} (hT : IsMostPowerfulStat P₀ P₁ T)
    {L : ℝ → ℝ} (hL : StrictMono L) :
    IsMostPowerfulStat P₀ P₁ (L ∘ T) :=
  ⟨fun C ↦ by
    change IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' (L ⁻¹' Ioi C)).indicator 1) P₀)
      ((T ⁻¹' (L ⁻¹' Ioi C)).indicator 1)
    exact isMostPowerfulTest_of_strictMono_preimage hac hT
      (strictMono_preimage_upper_cases hL fun _ _ hx hxy ↦ lt_of_lt_of_le hx hxy),
   fun C ↦ by
    change IsMostPowerfulTest P₀ P₁ (testPower ((T ⁻¹' (L ⁻¹' Ici C)).indicator 1) P₀)
      ((T ⁻¹' (L ⁻¹' Ici C)).indicator 1)
    exact isMostPowerfulTest_of_strictMono_preimage hac hT
      (strictMono_preimage_upper_cases hL fun _ _ hx hxy ↦ le_trans hx hxy)⟩

/-- Mutual comparative power equivalence between $T$ and $L \circ T$ for any strictly increasing
measurable transformation $L : \mathbb{R} \to \mathbb{R}$ when $T_\ast P_1 \ll T_\ast P_0$. -/
theorem isMorePowerfulStat_comp_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : Ω → ℝ} (hac : P₁.map T ≪ P₀.map T) (hT : Measurable T)
    {L : ℝ → ℝ} (hL : StrictMono L) (hL_meas : Measurable L) :
    IsMorePowerfulStat P₀ P₁ (L ∘ T) T ∧ IsMorePowerfulStat P₀ P₁ T (L ∘ T) := by
  have h_imp : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      (A ⊆ B ∨ B ⊆ A) → P₀.real (T ⁻¹' B) ≤ P₀.real (T ⁻¹' A) →
      P₁.real (T ⁻¹' B) ≤ P₁.real (T ⁻¹' A) := by
    intro A B hA hB h_nest h₀
    rcases h_nest with hAB | hBA
    · have h_sub : T ⁻¹' A ⊆ T ⁻¹' B := Set.preimage_mono hAB
      have hsdiff : P₀.real (T ⁻¹' B \ T ⁻¹' A) = P₀.real (T ⁻¹' B) - P₀.real (T ⁻¹' A) :=
        measureReal_sdiff h_sub (hT hA)
      have h_diff₀ : P₀ (T ⁻¹' B \ T ⁻¹' A) = 0 := by
        rw [← measureReal_eq_zero_iff, hsdiff, le_antisymm h₀ (measureReal_mono h_sub), sub_self]
      have h_diff₁ : P₁ (T ⁻¹' B \ T ⁻¹' A) = 0 := by
        change P₁ (T ⁻¹' (B \ A)) = 0
        rw [← Measure.map_apply hT (hB.diff hA)]
        exact hac (by rwa [Measure.map_apply hT (hB.diff hA)])
      have h_le : P₁ (T ⁻¹' B) ≤ P₁ (T ⁻¹' A) := by
        calc P₁ (T ⁻¹' B) = P₁ (T ⁻¹' A ∪ (T ⁻¹' B \ T ⁻¹' A)) := by
              rw [Set.union_sdiff_cancel h_sub]
          _ ≤ P₁ (T ⁻¹' A) + P₁ (T ⁻¹' B \ T ⁻¹' A) := measure_union_le _ _
          _ = P₁ (T ⁻¹' A) := by rw [h_diff₁, add_zero]
      exact ENNReal.toReal_mono (measure_ne_top P₁ _) h_le
    · exact measureReal_mono (Set.preimage_mono hBA)
  have h_nest_gt : ∀ C U : ℝ, {x | C < L x} ⊆ {x | U < x} ∨ {x | U < x} ⊆ {x | C < L x} := by
    intro C U
    by_cases h : ∃ x₀, C < L x₀ ∧ x₀ ≤ U
    · obtain ⟨x₀, hx₀C, hx₀U⟩ := h
      exact Or.inr fun x (hx : U < x) ↦ lt_trans hx₀C (hL (lt_of_le_of_lt hx₀U hx))
    · push Not at h; exact Or.inl fun x (hx : C < L x) ↦ h x hx
  have h_nest_ge : ∀ C U : ℝ, {x | C ≤ L x} ⊆ {x | U ≤ x} ∨ {x | U ≤ x} ⊆ {x | C ≤ L x} := by
    intro C U
    by_cases h : ∃ x₀, C ≤ L x₀ ∧ x₀ ≤ U
    · obtain ⟨x₀, hx₀C, hx₀U⟩ := h
      exact Or.inr fun x (hx : U ≤ x) ↦ le_trans hx₀C (hL.monotone (le_trans hx₀U hx))
    · push Not at h; exact Or.inl fun x (hx : C ≤ L x) ↦ le_of_lt (h x hx)
  refine ⟨⟨fun C U h₀ ↦ h_imp (hL_meas measurableSet_Ioi) measurableSet_Ioi (h_nest_gt C U) h₀,
      fun C U h₀ ↦ h_imp (hL_meas measurableSet_Ici) measurableSet_Ici (h_nest_ge C U) h₀⟩,
    ⟨fun C U h₀ ↦ h_imp measurableSet_Ioi (hL_meas measurableSet_Ioi) (h_nest_gt U C).symm h₀,
      fun C U h₀ ↦ h_imp measurableSet_Ici (hL_meas measurableSet_Ici) (h_nest_ge U C).symm h₀⟩⟩

end LikelihoodRatioAndPower

/-! ### 2. Marginal Likelihood-Ratio Calibration and Proposition 1.1 -/

section MarginalCalibration

/-- Marginal likelihood-ratio pushforward calibration: $T_\ast P_1 = u_+ \cdot T_\ast P_0$. -/
@[expose] def IsCalibratedStat {Ω : Type*} [MeasurableSpace Ω]
    (P₀ P₁ : Measure Ω) (T : Ω → ℝ) : Prop :=
  P₁.map T = (P₀.map T).withDensity (fun u ↦ ENNReal.ofReal (max u 0))

/-- Definitional unfolding of `IsCalibratedStat`. -/
lemma isCalibratedStat_def {Ω : Type*} [MeasurableSpace Ω] (P₀ P₁ : Measure Ω) (T : Ω → ℝ) :
    IsCalibratedStat P₀ P₁ T =
      (P₁.map T = (P₀.map T).withDensity (fun u ↦ ENNReal.ofReal (max u 0))) := rfl

/-- Equivalence characterization of `IsCalibratedStat`. -/
@[simp, grind =] lemma isCalibratedStat_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T : Ω → ℝ} :
    IsCalibratedStat P₀ P₁ T ↔
      P₁.map T = (P₀.map T).withDensity (fun u ↦ ENNReal.ofReal (max u 0)) := Iff.rfl

/-- Any measurable $P_0$-almost-everywhere nonnegative Radon–Nikodym density $T$ with
$P_1 = T \cdot P_0$ is marginally calibrated. -/
theorem isCalibratedStat_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T : Ω → ℝ}
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)))
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) :
    IsCalibratedStat P₀ P₁ T := by
  have hm : Measurable fun u : ℝ ↦ ENNReal.ofReal (max u 0) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  have hP₁' : P₁ = P₀.withDensity ((fun u : ℝ ↦ ENNReal.ofReal (max u 0)) ∘ T) := by
    rw [hP₁]
    refine withDensity_congr_ae (hT_nonneg.mono fun ω hω ↦ ?_)
    dsimp only [Function.comp_apply, Pi.zero_apply] at hω ⊢
    rw [max_eq_left hω]
  rw [isCalibratedStat_iff, hP₁', Measure.map_withDensity_comp hT_meas hm]

private lemma eqOn_Ici_of_withDensity_eq {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : 0 ≤ f) (hg_nn : 0 ≤ g)
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (heq : volume.withDensity (fun u ↦ ENNReal.ofReal (f u)) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (g u))) :
    ∀ u ∈ Ici (0 : ℝ), f u = g u := by
  have h_le : ∀ {a b : ℝ → ℝ}, Measurable a → Measurable b → 0 ≤ b →
      ContinuousOn a (Ici 0) → ContinuousOn b (Ici 0) →
      volume.withDensity (fun u ↦ ENNReal.ofReal (a u)) =
        volume.withDensity (fun u ↦ ENNReal.ofReal (b u)) →
      ∀ u ∈ Ici (0 : ℝ), a u ≤ b u := by
    intro a b ha_m hb_m hb_nn ha_c hb_c hwd u hu
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (a u - b u) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have ha_nhds : {x | a u - ε < a x} ∈ 𝓝[Ici 0] u :=
      ha_c u hu (Ioi_mem_nhds (by linarith))
    have hb_nhds : {x | b x < b u + ε} ∈ 𝓝[Ici 0] u :=
      hb_c u hu (Iio_mem_nhds (by linarith))
    rw [Metric.mem_nhdsWithin_iff] at ha_nhds hb_nhds
    obtain ⟨δ₁, hδ₁, ha_ball⟩ := ha_nhds
    obtain ⟨δ₂, hδ₂, hb_ball⟩ := hb_nhds
    set δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    let S : Set ℝ := Icc u (u + δ)
    have hS_meas : MeasurableSet S := measurableSet_Icc
    have hS_vol : (volume : Measure ℝ) S = ENNReal.ofReal δ := by
      simp [S, Real.volume_Icc]
    have hlo : ENNReal.ofReal (a u - ε) * ENNReal.ofReal δ ≤
        (volume.withDensity fun x ↦ ENNReal.ofReal (a x)) S := by
      rw [withDensity_apply _ hS_meas, ← hS_vol, ← setLIntegral_const]
      refine setLIntegral_mono' hS_meas fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      have hx0 : x ∈ Ici (0 : ℝ) := le_trans hu hx.1
      have hdist : dist x u < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have hx2 : x ≤ u + δ := hx.2
        dsimp [δ] at hx2
        linarith [min_le_left δ₁ δ₂]
      exact (ha_ball ⟨hdist, hx0⟩).le
    have hhi : (volume.withDensity fun x ↦ ENNReal.ofReal (b x)) S ≤
        ENNReal.ofReal (b u + ε) * ENNReal.ofReal δ := by
      rw [withDensity_apply _ hS_meas, ← hS_vol, ← setLIntegral_const]
      refine setLIntegral_mono' hS_meas fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      have hx0 : x ∈ Ici (0 : ℝ) := le_trans hu hx.1
      have hdist : dist x u < δ₂ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have hx2 : x ≤ u + δ := hx.2
        dsimp [δ] at hx2
        linarith [min_le_right δ₁ δ₂]
      exact (hb_ball ⟨hdist, hx0⟩).le
    rw [hwd] at hlo
    have hle_prod := hlo.trans hhi
    have hlt_real : b u + ε < a u - ε := by dsimp [ε]; linarith
    have hb0 : 0 ≤ b u := hb_nn u
    have hb_pos : 0 ≤ b u + ε := by linarith
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle_prod
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hb_pos, ENNReal.toReal_ofReal hδ.le] at hreal
    nlinarith
  exact fun u hu ↦ le_antisymm (h_le hf_meas hg_meas hg_nn hf_cont hg_cont heq u hu)
    (h_le hg_meas hf_meas hf_nn hg_cont hf_cont heq.symm u hu)

/-- Pointwise Lebesgue density identity $f_1^T(u) = u\,f_0^T(u)$ on $[0, \infty)$ for any
calibrated statistic admitting continuous pushforward densities on $[0, \infty)$. -/
theorem eqOn_Ici_mul_of_isCalibratedStat_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T : Ω → ℝ} {f₀ f₁ : ℝ → ℝ}
    (hcal : IsCalibratedStat P₀ P₁ T)
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nonneg : 0 ≤ f₀) (hf₁_nonneg : 0 ≤ f₁)
    (hf₀_cont : ContinuousOn f₀ (Ici 0)) (hf₁_cont : ContinuousOn f₁ (Ici 0))
    (hmap₀ : P₀.map T = volume.withDensity (fun u ↦ ENNReal.ofReal (f₀ u)))
    (hmap₁ : P₁.map T = volume.withDensity (fun u ↦ ENNReal.ofReal (f₁ u))) :
    ∀ u ∈ Ici (0 : ℝ), f₁ u = u * f₀ u := by
  have hm_pos : Measurable fun u : ℝ ↦ ENNReal.ofReal (max u 0) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  have hwd : volume.withDensity (fun u ↦ ENNReal.ofReal (f₁ u)) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (max u 0 * f₀ u)) := by
    have h1 := isCalibratedStat_iff.mp hcal
    rw [hmap₁, hmap₀, ← withDensity_mul volume hf₀_meas.ennreal_ofReal hm_pos] at h1
    refine h1.trans (withDensity_congr_ae (ae_of_all _ fun u ↦ ?_))
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hf₀_nonneg u), mul_comm]
  have hg_meas : Measurable fun u : ℝ ↦ max u 0 * f₀ u :=
    (measurable_id.max measurable_const).mul hf₀_meas
  have hg_nn : 0 ≤ fun u : ℝ ↦ max u 0 * f₀ u :=
    fun u ↦ mul_nonneg (le_max_right u 0) (hf₀_nonneg u)
  have hg_cont : ContinuousOn (fun u : ℝ ↦ max u 0 * f₀ u) (Ici 0) :=
    ((continuous_id.max continuous_const).continuousOn).mul hf₀_cont
  intro u hu
  have heq := eqOn_Ici_of_withDensity_eq hf₁_meas hg_meas hf₁_nonneg hg_nn
    hf₁_cont hg_cont hwd u hu
  rwa [max_eq_left hu] at heq

/-- Marginal pushforward calibration of `likelihoodRatio f₀ f₁` for $(P_0, P_1)$. -/
theorem proposition_1_1_calibrated {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x) :
    IsCalibratedStat P₀ P₁ (likelihoodRatio f₀ f₁) :=
  isCalibratedStat_of_withDensity
    (withDensity_eq_withDensity_likelihoodRatio hP₀ hP₁ hf₀_meas hf₁_meas hf₀_pos)
    (measurable_likelihoodRatio hf₀_meas hf₁_meas)
    (ae_of_all P₀ (likelihoodRatio_nonneg f₀ hf₁_nonneg))

/-- Marginal Lebesgue density identity $f_1^\Lambda(u) = u\,f_0^\Lambda(u)$ on $[0, \infty)$ for
continuous pushforward densities of `likelihoodRatio f₀ f₁`. -/
theorem proposition_1_1_density {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} {f₀ f₁ : Ω → ℝ} {f₀_lr f₁_lr : ℝ → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x)
    (hf₀_lr_meas : Measurable f₀_lr) (hf₁_lr_meas : Measurable f₁_lr)
    (hf₀_lr_nonneg : 0 ≤ f₀_lr) (hf₁_lr_nonneg : 0 ≤ f₁_lr)
    (hf₀_lr_cont : ContinuousOn f₀_lr (Ici 0)) (hf₁_lr_cont : ContinuousOn f₁_lr (Ici 0))
    (hmap₀ : P₀.map (likelihoodRatio f₀ f₁) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (f₀_lr u)))
    (hmap₁ : P₁.map (likelihoodRatio f₀ f₁) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (f₁_lr u))) :
    ∀ u ∈ Ici (0 : ℝ), f₁_lr u = u * f₀_lr u :=
  eqOn_Ici_mul_of_isCalibratedStat_withDensity
    (proposition_1_1_calibrated hP₀ hP₁ hf₀_meas hf₁_meas hf₁_nonneg hf₀_pos)
    hf₀_lr_meas hf₁_lr_meas hf₀_lr_nonneg hf₁_lr_nonneg hf₀_lr_cont hf₁_lr_cont hmap₀ hmap₁

private lemma integrable_of_withDensity_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁] {Λ : Ω → ℝ}
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ ω, 0 ≤ Λ ω) : Integrable Λ P₀ := by
  refine ⟨hΛ_meas.aestronglyMeasurable, ?_⟩
  have h_lint : ∫⁻ ω, ‖Λ ω‖ₑ ∂P₀ = P₁ univ := by
    simp_rw [fun ω ↦ Real.eNorm_of_nonneg (hΛ_nonneg ω)]
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hP₁]
  rw [HasFiniteIntegral, h_lint]; exact measure_lt_top P₁ univ

private lemma setIntegral_likelihoodRatio_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {Λ : Ω → ℝ}
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ ω, 0 ≤ Λ ω)
    {E : Set Ω} (hE : MeasurableSet E) :
    P₁.real E = ∫ ω in E, Λ ω ∂P₀ := by
  rw [← integral_indicator_one hE, hP₁,
    integral_withDensity_eq_integral_toReal_smul hΛ_meas.ennreal_ofReal
      (ae_of_all P₀ fun _ ↦ ENNReal.ofReal_lt_top) _,
    ← integral_indicator hE]
  congr 1 with ω
  by_cases hω : ω ∈ E <;> simp [hω, ENNReal.toReal_ofReal (hΛ_nonneg ω)]

private lemma likelihoodRatio_set_prob_bounds {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x)
    {E : Set Ω} (hE : MeasurableSet E) {a b : ℝ}
    (ha : ∀ ω ∈ E, a ≤ likelihoodRatio f₀ f₁ ω)
    (hb : ∀ ω ∈ E, likelihoodRatio f₀ f₁ ω ≤ b) :
    a * P₀.real E ≤ P₁.real E ∧ P₁.real E ≤ b * P₀.real E := by
  set Λ := likelihoodRatio f₀ f₁
  have hP₁' := withDensity_eq_withDensity_likelihoodRatio hP₀ hP₁ hf₀_meas hf₁_meas hf₀_pos
  have hΛ_meas := measurable_likelihoodRatio hf₀_meas hf₁_meas
  have hΛ_nonneg := likelihoodRatio_nonneg f₀ hf₁_nonneg
  have hΛ_int := integrable_of_withDensity_nonneg hP₁' hΛ_meas hΛ_nonneg
  rw [setIntegral_likelihoodRatio_eq_measureReal hP₁' hΛ_meas hΛ_nonneg hE]
  refine ⟨?_, ?_⟩
  · have hlo := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P₀ E))
      hΛ_int.integrableOn hE ha
    rwa [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] at hlo
  · have hhi := setIntegral_mono_on hΛ_int.integrableOn
      (integrableOn_const (hs := measure_ne_top P₀ E)) hE hb
    rwa [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] at hhi

/-- Interval probability bounds $(u - s)\,\Pr_0(u - s \le \Lambda \le u) \le
\Pr_1(u - s \le \Lambda \le u) \le u\,\Pr_0(u - s \le \Lambda \le u)$ for all
$u, s \in \mathbb{R}$. -/
theorem likelihoodRatio_interval_prob_bounds {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x) (u s : ℝ) :
    (u - s) * P₀.real {ω | likelihoodRatio f₀ f₁ ω ∈ Icc (u - s) u} ≤
        P₁.real {ω | likelihoodRatio f₀ f₁ ω ∈ Icc (u - s) u} ∧
      P₁.real {ω | likelihoodRatio f₀ f₁ ω ∈ Icc (u - s) u} ≤
        u * P₀.real {ω | likelihoodRatio f₀ f₁ ω ∈ Icc (u - s) u} :=
  likelihoodRatio_set_prob_bounds hP₀ hP₁ hf₀_meas hf₁_meas hf₁_nonneg hf₀_pos
    ((measurable_likelihoodRatio hf₀_meas hf₁_meas) measurableSet_Icc)
    (fun _ hω ↦ hω.1) (fun _ hω ↦ hω.2)

/-- Cumulative distribution derivative squeeze: if $F_k(t) = \Pr_k(\Lambda \le t)$ have
derivatives $f_k^\Lambda(u)$ at $u \in \mathbb{R}$, then $f_1^\Lambda(u) = u\,f_0^\Lambda(u)$. -/
theorem likelihoodRatio_hasDerivAt_cdf_eq {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x)
    {F₀ F₁ : ℝ → ℝ} {f₀_lr f₁_lr : ℝ → ℝ} {u : ℝ}
    (hF₀ : ∀ t : ℝ, F₀ t = P₀.real {ω | likelihoodRatio f₀ f₁ ω ≤ t})
    (hF₁ : ∀ t : ℝ, F₁ t = P₁.real {ω | likelihoodRatio f₀ f₁ ω ≤ t})
    (hd₀ : HasDerivAt F₀ (f₀_lr u) u) (hd₁ : HasDerivAt F₁ (f₁_lr u) u) :
    f₁_lr u = u * f₀_lr u := by
  set Λ := likelihoodRatio f₀ f₁
  have hΛ_meas := measurable_likelihoodRatio hf₀_meas hf₁_meas
  have h_diff_eq : ∀ (P : Measure Ω) [IsProbabilityMeasure P] (F : ℝ → ℝ),
      (∀ t : ℝ, F t = P.real {ω | Λ ω ≤ t}) → ∀ s : ℝ, 0 < s →
      F u - F (u - s) = P.real (Λ ⁻¹' Ioc (u - s) u) := fun P _ F hF s hs ↦ by
    have hsub : Λ ⁻¹' Iic (u - s) ⊆ Λ ⁻¹' Iic u := fun ω hω ↦ le_trans hω (by linarith)
    have hsdiff : (Λ ⁻¹' Iic u) \ (Λ ⁻¹' Iic (u - s)) = Λ ⁻¹' Ioc (u - s) u := by
      ext ω; simp [not_le, and_comm]
    rw [hF u, hF (u - s)]; change P.real (Λ ⁻¹' Iic u) - P.real (Λ ⁻¹' Iic (u - s)) = _
    rw [← measureReal_sdiff hsub (hΛ_meas measurableSet_Iic), hsdiff]
  have h_squeeze : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (u - s) * ((F₀ u - F₀ (u - s)) / s) ≤ (F₁ u - F₁ (u - s)) / s ∧
      (F₁ u - F₁ (u - s)) / s ≤ u * ((F₀ u - F₀ (u - s)) / s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [h_diff_eq P₀ F₀ hF₀ s hs, h_diff_eq P₁ F₁ hF₁ s hs]
    obtain ⟨hlo, hhi⟩ := likelihoodRatio_set_prob_bounds hP₀ hP₁ hf₀_meas hf₁_meas hf₁_nonneg
      hf₀_pos (hΛ_meas measurableSet_Ioc) (fun _ hω ↦ hω.1.le) (fun _ hω ↦ hω.2)
    exact ⟨by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hlo hs.le,
      by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hhi hs.le⟩
  have h_tendsto_neg : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun s : ℝ ↦ -s) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).neg
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact neg_ne_zero.mpr hs.ne'
  have h_quot_tendsto : ∀ (F : ℝ → ℝ) (d : ℝ), HasDerivAt F d u →
      Tendsto (fun s : ℝ ↦ (F u - F (u - s)) / s) (𝓝[>] 0) (𝓝 d) := fun F d hd ↦ by
    refine (hd.tendsto_slope_zero.comp h_tendsto_neg).congr fun s ↦ ?_
    dsimp only [Function.comp_apply]
    rw [smul_eq_mul, ← sub_eq_add_neg, inv_neg, neg_mul, ← div_eq_inv_mul, ← neg_div, neg_sub]
  have ht₀ := h_quot_tendsto F₀ (f₀_lr u) hd₀
  have ht₁ := h_quot_tendsto F₁ (f₁_lr u) hd₁
  have h_id : Tendsto (fun s : ℝ ↦ u - s) (𝓝[>] 0) (𝓝 u) := by
    have h0 : Tendsto (fun s : ℝ ↦ u - s) (𝓝 (0 : ℝ)) (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht₁
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (h_id.mul ht₀) (tendsto_const_nhds.mul ht₀)
      (h_squeeze.mono fun _ h ↦ h.1) (h_squeeze.mono fun _ h ↦ h.2))

/-- Self-likelihood-ratio fixed point: if $f_1^\Lambda(u) = u\,f_0^\Lambda(u)$ on $[0, \infty)$
and $f_0^\Lambda(u) > 0$ at $u \ge 0$, then `likelihoodRatio f₀_lr f₁_lr u = u`. -/
theorem self_likelihoodRatio_eq {f₀_lr f₁_lr : ℝ → ℝ}
    (h_eq : ∀ u ∈ Ici (0 : ℝ), f₁_lr u = u * f₀_lr u)
    {u : ℝ} (hu : 0 ≤ u) (hf₀_pos : 0 < f₀_lr u) :
    likelihoodRatio f₀_lr f₁_lr u = u ∧ f₁_lr u / f₀_lr u = u := by
  have hdiv : f₁_lr u / f₀_lr u = u := by rw [h_eq u hu, mul_div_cancel_right₀ _ hf₀_pos.ne']
  exact ⟨(likelihoodRatio_of_pos hf₀_pos).trans hdiv, hdiv⟩

/-! #### Counterexample to the Marginal Converse of Proposition 1.1 -/

private noncomputable def gauss2Null : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1

private noncomputable def gauss2Alt : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1

private noncomputable def marginalGaussStat (x : Fin 2 → ℝ) : ℝ :=
  Real.exp (x 0 - 1 / 2)

private noncomputable def jointGaussLRStat (x : Fin 2 → ℝ) : ℝ :=
  Real.exp (x 0 + x 1 - 1)

private lemma gaussianReal_one_one_eq_withDensity :
    gaussianReal 1 1 = (gaussianReal 0 1).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (y - 1 / 2))) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hm : Measurable (fun y : ℝ ↦ Real.exp (y - 1 / 2)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero 1 hv, gaussianReal_of_var_ne_zero 0 hv,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) hm.ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all volume fun y ↦ ?_)
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [show -(y - 1) ^ 2 / 2 = -y ^ 2 / 2 + (y - 1 / 2) by ring, Real.exp_add]; ring

private lemma gauss2Alt_eq_withDensity_jointGaussLRStat :
    gauss2Alt = gauss2Null.withDensity (fun x ↦ ENNReal.ofReal (jointGaussLRStat x)) := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal (1 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (y - 1 / 2))
  have hg : Measurable g :=
    (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (y - 1 / 2)).ennreal_ofReal
  have hm_prod : Measurable (fun p : ℝ × ℝ ↦ g p.1 * g p.2) :=
    (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have h0 : gauss2Null.map e = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
  have h1 : gauss2Alt.map e = (gaussianReal 1 1).prod (gaussianReal 1 1) :=
    (measurePreserving_finTwoArrow (gaussianReal 1 1)).map_eq
  have hprod : ((gaussianReal 0 1).withDensity g).prod ((gaussianReal 0 1).withDensity g) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
        (fun p : ℝ × ℝ ↦ g p.1 * g p.2) := by
    have : IsFiniteMeasure ((gaussianReal 0 1).withDensity g) := by
      rw [← gaussianReal_one_one_eq_withDensity]; infer_instance
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ (hA.prod hB),
      setLIntegral_prod _ hm_prod.aemeasurable.restrict]
    simp_rw [lintegral_const_mul _ hg]
    rw [lintegral_mul_const _ hg]
  have hmap_eq : gauss2Alt.map e =
      (gauss2Null.withDensity (fun x ↦ ENNReal.ofReal (jointGaussLRStat x))).map e := by
    rw [h1, gaussianReal_one_one_eq_withDensity, hprod, ← h0]
    have hcomp : (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (jointGaussLRStat x)) =
        (fun p : ℝ × ℝ ↦ g p.1 * g p.2) ∘ e := by
      funext x
      simp only [Function.comp_apply, e, g, MeasurableEquiv.finTwoArrow_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 1
      rw [jointGaussLRStat]
      congr 1; ring
    rw [hcomp, ← Measure.map_withDensity_comp e.measurable hm_prod]
  calc gauss2Alt = (gauss2Alt.map e).map e.symm := by
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    _ = ((gauss2Null.withDensity (fun x ↦ ENNReal.ofReal (jointGaussLRStat x))).map e).map
          e.symm := by rw [hmap_eq]
    _ = gauss2Null.withDensity (fun x ↦ ENNReal.ofReal (jointGaussLRStat x)) := by
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]

private lemma isCalibratedStat_marginalGaussStat :
    IsCalibratedStat gauss2Null gauss2Alt marginalGaussStat := by
  have h0_eval : gauss2Null.map (fun x : Fin 2 → ℝ ↦ x 0) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).map_eq
  have h1_eval : gauss2Alt.map (fun x : Fin 2 → ℝ ↦ x 0) = gaussianReal 1 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 1 1) 0).map_eq
  have hg_meas : Measurable (fun y : ℝ ↦ Real.exp (y - 1 / 2)) := by fun_prop
  have hm_pos : Measurable (fun u : ℝ ↦ ENNReal.ofReal (max u 0)) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  rw [isCalibratedStat_iff,
    show marginalGaussStat = (fun y : ℝ ↦ Real.exp (y - 1 / 2)) ∘ (fun x : Fin 2 → ℝ ↦ x 0)
      from rfl,
    ← Measure.map_map hg_meas (measurable_pi_apply 0),
    ← Measure.map_map hg_meas (measurable_pi_apply 0), h0_eval, h1_eval,
    gaussianReal_one_one_eq_withDensity, ← Measure.map_withDensity_comp hg_meas hm_pos]
  refine congr_arg _ (withDensity_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only [Function.comp_apply]; rw [max_eq_left (Real.exp_pos _).le]

private lemma gaussianReal_zero_real_Ioi_zero (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Ioi 0) = 1 / 2 := by
  have hns : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hneg : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have h_ioi_iio : (gaussianReal 0 v).real (Ioi 0) = (gaussianReal 0 v).real (Iio 0) := by
    conv_lhs => rw [← hneg]
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi,
      show (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp]
  have h_ae : (Iic (0 : ℝ)) =ᵐ[gaussianReal 0 v] Iio 0 :=
    (ae_subset.2 (measure_mono_null (fun x ⟨h1, h2⟩ ↦ mem_singleton_iff.mpr
      (le_antisymm h1 (not_lt.mp h2))) (@measure_singleton _ _ _ hns 0))).antisymm
      (Filter.Eventually.of_forall fun _ h ↦ h.le)
  have hsum := probReal_add_probReal_compl (μ := gaussianReal 0 v) (s := Ioi (0 : ℝ))
    measurableSet_Ioi
  rw [compl_Ioi, measureReal_congr h_ae, ← h_ioi_iio] at hsum; linarith

private lemma gaussianReal_zero_one_real_Ioi_lt_of_lt {a b : ℝ} (hab : a < b) :
    (gaussianReal 0 1).real (Ioi b) < (gaussianReal 0 1).real (Ioi a) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hdiff_eq : (gaussianReal 0 1).real (Ioi a) - (gaussianReal 0 1).real (Ioi b) =
      (gaussianReal 0 1).real (Ioc a b) := by
    rw [← measureReal_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi,
      show Ioi a \ Ioi b = Ioc a b by ext x; simp]
  suffices hpos : 0 < (gaussianReal 0 1).real (Ioc a b) by linarith
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv (Ioc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      gaussianPDFReal_nonneg 0 1 _),
    integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).integrableOn]
  have hsupp : Function.support (gaussianPDFReal 0 1) = univ :=
    Set.ext fun x ↦ ⟨fun _ ↦ mem_univ x, fun _ ↦ (gaussianPDFReal_pos 0 1 x hv).ne'⟩
  rw [hsupp, Measure.restrict_apply' measurableSet_Ioc, univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma not_isMostPowerfulStat_marginalGaussStat :
    ¬ IsMostPowerfulStat gauss2Null gauss2Alt marginalGaussStat := by
  intro hmp
  let C : ℝ := Real.exp (- 1 / 2)
  let U : ℝ := Real.exp (- 1)
  have hpre_T : marginalGaussStat ⁻¹' Ioi C = {x : Fin 2 → ℝ | 0 < x 0} := by
    ext x; simp only [marginalGaussStat, C, mem_preimage, mem_Ioi, mem_ofPred_eq, Real.exp_lt_exp]
    constructor <;> intro h <;> linarith
  have hpre_Λ : jointGaussLRStat ⁻¹' Ioi U = {x : Fin 2 → ℝ | 0 < x 0 + x 1} := by
    ext x; simp only [jointGaussLRStat, U, mem_preimage, mem_Ioi, mem_ofPred_eq, Real.exp_lt_exp]
    constructor <;> intro h <;> linarith
  have h0_eval : gauss2Null.map (fun x : Fin 2 → ℝ ↦ x 0) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).map_eq
  have h1_eval : gauss2Alt.map (fun x : Fin 2 → ℝ ↦ x 0) = gaussianReal 1 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 1 1) 0).map_eq
  have hindep₀ : IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1) gauss2Null :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hindep₁ : IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1) gauss2Alt :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have h0_sum : gauss2Null.map (fun x : Fin 2 → ℝ ↦ x 0 + x 1) = gaussianReal 0 2 := by
    simpa [Pi.add_def, one_add_one_eq_two] using
      gaussianReal_add_gaussianReal_of_indepFun hindep₀
        ⟨(measurable_pi_apply 0).aemeasurable, h0_eval⟩
        ⟨(measurable_pi_apply 1).aemeasurable,
          (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1).map_eq⟩
  have h1_sum : gauss2Alt.map (fun x : Fin 2 → ℝ ↦ x 0 + x 1) = gaussianReal 2 2 := by
    simpa [Pi.add_def, one_add_one_eq_two] using
      gaussianReal_add_gaussianReal_of_indepFun hindep₁
        ⟨(measurable_pi_apply 0).aemeasurable, h1_eval⟩
        ⟨(measurable_pi_apply 1).aemeasurable,
          (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 1 1) 1).map_eq⟩
  have hm_sum : Measurable (fun x : Fin 2 → ℝ ↦ x 0 + x 1) := by fun_prop
  have htie_T : gauss2Null.real (marginalGaussStat ⁻¹' Ioi C) = 1 / 2 := by
    rw [hpre_T]; change gauss2Null.real ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' Ioi 0) = 1 / 2
    rw [← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioi, h0_eval]
    exact gaussianReal_zero_real_Ioi_zero 1 one_ne_zero
  have htie_Λ : gauss2Null.real (jointGaussLRStat ⁻¹' Ioi U) = 1 / 2 := by
    rw [hpre_Λ]; change gauss2Null.real ((fun x : Fin 2 → ℝ ↦ x 0 + x 1) ⁻¹' Ioi 0) = 1 / 2
    rw [← map_measureReal_apply hm_sum measurableSet_Ioi, h0_sum]
    exact gaussianReal_zero_real_Ioi_zero 2 two_ne_zero
  have hpow_T : gauss2Alt.real (marginalGaussStat ⁻¹' Ioi C) =
      (gaussianReal 0 1).real (Ioi (-1)) := by
    rw [hpre_T]; change gauss2Alt.real ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' Ioi 0) = _
    rw [← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioi, h1_eval]
    have hshift : (gaussianReal 1 1).map (fun y : ℝ ↦ y - 1) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_sub_const (μ := 1) (v := 1) 1
    rw [← hshift, map_measureReal_apply (by fun_prop : Measurable fun y : ℝ ↦ y - 1)
      measurableSet_Ioi, show (fun y : ℝ ↦ y - 1) ⁻¹' Ioi (-1) = Ioi 0 by ext y; simp]
  have hpow_Λ : gauss2Alt.real (jointGaussLRStat ⁻¹' Ioi U) =
      (gaussianReal 0 1).real (Ioi (- Real.sqrt 2)) := by
    rw [hpre_Λ]; change gauss2Alt.real ((fun x : Fin 2 → ℝ ↦ x 0 + x 1) ⁻¹' Ioi 0) = _
    rw [← map_measureReal_apply hm_sum measurableSet_Ioi, h1_sum]
    let g : ℝ → ℝ := fun z ↦ (z - 2) / Real.sqrt 2
    have hg_map : (gaussianReal 2 2).map g = gaussianReal 0 1 := by
      rw [show g = (fun w : ℝ ↦ w / Real.sqrt 2) ∘ (fun z : ℝ ↦ z - 2) from rfl,
        ← Measure.map_map (by fun_prop : Measurable fun w : ℝ ↦ w / Real.sqrt 2)
          (by fun_prop : Measurable fun z : ℝ ↦ z - 2),
        gaussianReal_map_sub_const 2, sub_self, gaussianReal_map_div_const]
      congr 1
      · simp
      · apply Subtype.ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpre2 : g ⁻¹' Ioi (- Real.sqrt 2) = Ioi 0 := by
      ext z; simp only [g, mem_preimage, mem_Ioi]
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), neg_mul,
        Real.mul_self_sqrt (by norm_num)]
      constructor <;> intro h <;> linarith
    rw [← hg_map, map_measureReal_apply (by fun_prop : Measurable g) measurableSet_Ioi, hpre2]
  have hΛ_meas : Measurable jointGaussLRStat := by unfold jointGaussLRStat; fun_prop
  have hdom := (IsMorePowerfulStat.of_isMostPowerfulStat hmp hΛ_meas).1 C U (by rw [htie_T, htie_Λ])
  rw [hpow_T, hpow_Λ] at hdom
  have hlt_sqrt : - Real.sqrt 2 < - 1 := by
    have h12 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  exact not_lt_of_ge hdom (gaussianReal_zero_one_real_Ioi_lt_of_lt hlt_sqrt)

/-- Two-dimensional Gaussian counterexample showing that marginal likelihood-ratio calibration
alone does not imply optimality: on $\mathcal{N}(0, 1)^{\otimes 2}$ versus
$\mathcal{N}(1, 1)^{\otimes 2}$, $T(x_0, x_1) = \exp(x_0 - 1/2)$ satisfies `IsCalibratedStat` yet
is not most powerful, while the joint likelihood ratio $\Lambda(x_0, x_1) = \exp(x_0 + x_1 - 1)$
is most powerful. -/
theorem exists_marginal_calibrated_not_mostPowerful :
    ∃ (P₀ P₁ : Measure (Fin 2 → ℝ)) (T Λ : (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      Measurable T ∧ (∀ x, 0 < T x) ∧
      IsCalibratedStat P₀ P₁ T ∧ ¬ IsMostPowerfulStat P₀ P₁ T ∧
      IsMostPowerfulStat P₀ P₁ Λ := by
  let _ : IsProbabilityMeasure gauss2Null := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure gauss2Alt := Measure.pi.instIsProbabilityMeasure _
  have hΛ_mp : IsMostPowerfulStat gauss2Null gauss2Alt jointGaussLRStat :=
    isMostPowerfulStat_of_withDensity gauss2Alt_eq_withDensity_jointGaussLRStat
      (by unfold jointGaussLRStat; fun_prop) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  exact ⟨gauss2Null, gauss2Alt, marginalGaussStat, jointGaussLRStat,
    inferInstance, inferInstance,
    by unfold marginalGaussStat; fun_prop, fun _ ↦ Real.exp_pos _,
    isCalibratedStat_marginalGaussStat, not_isMostPowerfulStat_marginalGaussStat, hΛ_mp⟩

end MarginalCalibration

/-! ### 3. Joint Calibration and Propositions 2.1 & 2.2 -/

section JointCalibration

/-- Joint likelihood-ratio pushforward calibration of $(T, A)$ for $(P_0, P_1)$:
$(T, A)_\ast P_1 = ((u, v) \mapsto u_+) \cdot (T, A)_\ast P_0$. -/
@[expose] def IsJointlyCalibratedStat {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P₀ P₁ : Measure Ω) (T : Ω → ℝ) (A : Ω → E) : Prop :=
  P₁.map (fun ω ↦ (T ω, A ω)) =
    (P₀.map (fun ω ↦ (T ω, A ω))).withDensity (fun p ↦ ENNReal.ofReal (max p.1 0))

/-- Definitional unfolding of `IsJointlyCalibratedStat`. -/
lemma isJointlyCalibratedStat_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P₀ P₁ : Measure Ω) (T : Ω → ℝ) (A : Ω → E) :
    IsJointlyCalibratedStat P₀ P₁ T A =
      (P₁.map (fun ω ↦ (T ω, A ω)) =
        (P₀.map (fun ω ↦ (T ω, A ω))).withDensity (fun p ↦ ENNReal.ofReal (max p.1 0))) := rfl

/-- Equivalence characterization of `IsJointlyCalibratedStat`. -/
@[simp, grind =] lemma isJointlyCalibratedStat_iff {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P₀ P₁ : Measure Ω} {T : Ω → ℝ} {A : Ω → E} :
    IsJointlyCalibratedStat P₀ P₁ T A ↔
      P₁.map (fun ω ↦ (T ω, A ω)) =
        (P₀.map (fun ω ↦ (T ω, A ω))).withDensity (fun p ↦ ENNReal.ofReal (max p.1 0)) := Iff.rfl

/-- If $P_1 = T \cdot P_0$ with measurable $T \ge 0$ $P_0$-almost everywhere, then $(T, A)$ is
jointly calibrated for every measurable auxiliary statistic $A : \Omega \to E$. -/
theorem isJointlyCalibratedStat_of_withDensity {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P₀ P₁ : Measure Ω} {T : Ω → ℝ} {A : Ω → E}
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)))
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) (hA_meas : Measurable A) :
    IsJointlyCalibratedStat P₀ P₁ T A := by
  have hm : Measurable fun p : ℝ × E ↦ ENNReal.ofReal (max p.1 0) :=
    (measurable_fst.max measurable_const).ennreal_ofReal
  have hP₁' : P₁ = P₀.withDensity
      ((fun p : ℝ × E ↦ ENNReal.ofReal (max p.1 0)) ∘ fun ω ↦ (T ω, A ω)) := by
    rw [hP₁]
    refine withDensity_congr_ae (hT_nonneg.mono fun ω hω ↦ ?_)
    dsimp only [Function.comp_apply, Pi.zero_apply] at hω ⊢
    rw [max_eq_left hω]
  rw [isJointlyCalibratedStat_iff, hP₁', Measure.map_withDensity_comp (hT_meas.prodMk hA_meas) hm]

/-- Projecting joint calibration of $(T, A)$ onto the first coordinate yields marginal
calibration of $T$. -/
theorem IsJointlyCalibratedStat.isCalibratedStat {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P₀ P₁ : Measure Ω} {T : Ω → ℝ} {A : Ω → E}
    (h : IsJointlyCalibratedStat P₀ P₁ T A) (hT : Measurable T) (hA : Measurable A) :
    IsCalibratedStat P₀ P₁ T := by
  have hm : Measurable fun u : ℝ ↦ ENNReal.ofReal (max u 0) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  have hfst := congrArg (fun μ : Measure (ℝ × E) ↦ μ.map Prod.fst)
    (isJointlyCalibratedStat_iff.mp h)
  rw [Measure.map_map measurable_fst (hT.prodMk hA),
    show (Prod.fst : ℝ × E → ℝ) ∘ (fun ω ↦ (T ω, A ω)) = T from rfl,
    show (fun p : ℝ × E ↦ ENNReal.ofReal (max p.1 0)) =
      (fun u : ℝ ↦ ENNReal.ofReal (max u 0)) ∘ Prod.fst from rfl,
    Measure.map_withDensity_comp measurable_fst hm,
    Measure.map_map measurable_fst (hT.prodMk hA)] at hfst
  exact hfst

private lemma eqOn_Ici_prod_of_withDensity_eq {f g : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : 0 ≤ f) (hg_nn : 0 ≤ g)
    (hf_cont : ContinuousOn f (Ici 0 ×ˢ univ)) (hg_cont : ContinuousOn g (Ici 0 ×ˢ univ))
    (heq : volume.withDensity (fun p ↦ ENNReal.ofReal (f p)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (g p))) :
    ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), f p = g p := by
  have h_le : ∀ {a b : ℝ × ℝ → ℝ}, Measurable a → Measurable b → 0 ≤ b →
      ContinuousOn a (Ici 0 ×ˢ univ) → ContinuousOn b (Ici 0 ×ˢ univ) →
      volume.withDensity (fun p ↦ ENNReal.ofReal (a p)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (b p)) →
      ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), a p ≤ b p := by
    intro a b ha_m hb_m hb_nn ha_c hb_c hwd p hp
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (a p - b p) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have ha_nhds : {q | a p - ε < a q} ∈ 𝓝[Ici 0 ×ˢ univ] p :=
      ha_c p hp (Ioi_mem_nhds (by linarith))
    have hb_nhds : {q | b q < b p + ε} ∈ 𝓝[Ici 0 ×ˢ univ] p :=
      hb_c p hp (Iio_mem_nhds (by linarith))
    rw [Metric.mem_nhdsWithin_iff] at ha_nhds hb_nhds
    obtain ⟨δ₁, hδ₁, ha_ball⟩ := ha_nhds
    obtain ⟨δ₂, hδ₂, hb_ball⟩ := hb_nhds
    set δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    let S : Set (ℝ × ℝ) := Icc p.1 (p.1 + δ) ×ˢ Icc p.2 (p.2 + δ)
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hS_vol : (volume : Measure (ℝ × ℝ)) S = ENNReal.ofReal δ * ENNReal.ofReal δ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      simp
    have hdist_mem : ∀ q ∈ S, q ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) ∧ dist q p ≤ δ := fun q hq ↦ by
      refine ⟨⟨le_trans hp.1 hq.1.1, mem_univ _⟩, ?_⟩
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1.1)]; linarith [hq.1.2]
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.2.1)]; linarith [hq.2.2]
    have hlo : ENNReal.ofReal (a p - ε) * (ENNReal.ofReal δ * ENNReal.ofReal δ) ≤
        (volume.withDensity fun q ↦ ENNReal.ofReal (a q)) S := by
      rw [withDensity_apply _ hS_meas, ← hS_vol, ← setLIntegral_const]
      refine setLIntegral_mono' hS_meas fun q hq ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hq0, hqd⟩ := hdist_mem q hq
      exact (ha_ball ⟨lt_of_le_of_lt hqd (by dsimp [δ]; linarith [min_le_left δ₁ δ₂]), hq0⟩).le
    have hhi : (volume.withDensity fun q ↦ ENNReal.ofReal (b q)) S ≤
        ENNReal.ofReal (b p + ε) * (ENNReal.ofReal δ * ENNReal.ofReal δ) := by
      rw [withDensity_apply _ hS_meas, ← hS_vol, ← setLIntegral_const]
      refine setLIntegral_mono' hS_meas fun q hq ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hq0, hqd⟩ := hdist_mem q hq
      exact (hb_ball ⟨lt_of_le_of_lt hqd (by dsimp [δ]; linarith [min_le_right δ₁ δ₂]), hq0⟩).le
    rw [hwd] at hlo
    have hle_prod := hlo.trans hhi
    have hlt_real : b p + ε < a p - ε := by dsimp [ε]; linarith
    have hvol_pos : 0 < δ * δ := mul_pos hδ hδ
    have hvol_fin : ENNReal.ofReal δ * ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hb0 : 0 ≤ b p := hb_nn p
    have hb_pos : 0 ≤ b p + ε := by linarith
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_fin) hle_prod
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hb_pos,
      ENNReal.toReal_ofReal hδ.le] at hreal
    nlinarith
  exact fun p hp ↦ le_antisymm (h_le hf_meas hg_meas hg_nn hf_cont hg_cont heq p hp)
    (h_le hg_meas hf_meas hf_nn hg_cont hf_cont heq.symm p hp)

/-- Pointwise joint Lebesgue density identity $f_1^{T, A}(u, v) = u\,f_0^{T, A}(u, v)$ on
$[0, \infty) \times \mathbb{R}$ when $(T, A)$ is jointly calibrated with continuous joint
densities. -/
theorem eqOn_Ici_prod_fst_mul_of_isJointlyCalibratedStat_withDensity {Ω : Type*}
    [MeasurableSpace Ω] {P₀ P₁ : Measure Ω} {T A : Ω → ℝ} {f₀_joint f₁_joint : ℝ × ℝ → ℝ}
    (hjoint : IsJointlyCalibratedStat P₀ P₁ T A)
    (hf₀_j_meas : Measurable f₀_joint) (hf₁_j_meas : Measurable f₁_joint)
    (hf₀_j_nonneg : 0 ≤ f₀_joint) (hf₁_j_nonneg : 0 ≤ f₁_joint)
    (hf₀_j_cont : ContinuousOn f₀_joint (Ici 0 ×ˢ univ))
    (hf₁_j_cont : ContinuousOn f₁_joint (Ici 0 ×ˢ univ))
    (hmap₀ : P₀.map (fun ω ↦ (T ω, A ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₀_joint p)))
    (hmap₁ : P₁.map (fun ω ↦ (T ω, A ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₁_joint p))) :
    ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), f₁_joint p = p.1 * f₀_joint p := by
  have hm_pos : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (max p.1 0) :=
    (measurable_fst.max measurable_const).ennreal_ofReal
  have hwd : volume.withDensity (fun p ↦ ENNReal.ofReal (f₁_joint p)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (max p.1 0 * f₀_joint p)) := by
    have h1 := isJointlyCalibratedStat_iff.mp hjoint
    rw [hmap₁, hmap₀, ← withDensity_mul volume hf₀_j_meas.ennreal_ofReal hm_pos] at h1
    refine h1.trans (withDensity_congr_ae (ae_of_all _ fun p ↦ ?_))
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hf₀_j_nonneg p), mul_comm]
  have hg_meas : Measurable fun p : ℝ × ℝ ↦ max p.1 0 * f₀_joint p :=
    (measurable_fst.max measurable_const).mul hf₀_j_meas
  have hg_nn : 0 ≤ fun p : ℝ × ℝ ↦ max p.1 0 * f₀_joint p :=
    fun p ↦ mul_nonneg (le_max_right p.1 0) (hf₀_j_nonneg p)
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ max p.1 0 * f₀_joint p) (Ici 0 ×ˢ univ) :=
    ((continuous_fst.max continuous_const).continuousOn).mul hf₀_j_cont
  intro p hp
  have heq := eqOn_Ici_prod_of_withDensity_eq hf₁_j_meas hg_meas hf₁_j_nonneg hg_nn
    hf₁_j_cont hg_cont hwd p hp
  rwa [max_eq_left hp.1] at heq

/-- Joint pushforward calibration of $(\Lambda, A)$ for $(P_0, P_1)$ and any measurable auxiliary
statistic $A : \Omega \to E$. -/
theorem proposition_2_1_jointlyCalibrated {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {τ P₀ P₁ : Measure Ω} {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x)
    {A : Ω → E} (hA_meas : Measurable A) :
    IsJointlyCalibratedStat P₀ P₁ (likelihoodRatio f₀ f₁) A :=
  isJointlyCalibratedStat_of_withDensity
    (withDensity_eq_withDensity_likelihoodRatio hP₀ hP₁ hf₀_meas hf₁_meas hf₀_pos)
    (measurable_likelihoodRatio hf₀_meas hf₁_meas)
    (ae_of_all P₀ (likelihoodRatio_nonneg f₀ hf₁_nonneg))
    hA_meas

/-- Joint Lebesgue density identity $f_1^{\Lambda, A}(u, v) = u\,f_0^{\Lambda, A}(u, v)$ on
$[0, \infty) \times \mathbb{R}$ for continuous joint pushforward densities. -/
theorem proposition_2_1_joint_density {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} {f₀ f₁ : Ω → ℝ} {A : Ω → ℝ} {f₀_joint f₁_joint : ℝ × ℝ → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x) (hA_meas : Measurable A)
    (hf₀_j_meas : Measurable f₀_joint) (hf₁_j_meas : Measurable f₁_joint)
    (hf₀_j_nonneg : 0 ≤ f₀_joint) (hf₁_j_nonneg : 0 ≤ f₁_joint)
    (hf₀_j_cont : ContinuousOn f₀_joint (Ici 0 ×ˢ univ))
    (hf₁_j_cont : ContinuousOn f₁_joint (Ici 0 ×ˢ univ))
    (hmap₀ : P₀.map (fun ω ↦ (likelihoodRatio f₀ f₁ ω, A ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₀_joint p)))
    (hmap₁ : P₁.map (fun ω ↦ (likelihoodRatio f₀ f₁ ω, A ω)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (f₁_joint p))) :
    ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), f₁_joint p = p.1 * f₀_joint p :=
  eqOn_Ici_prod_fst_mul_of_isJointlyCalibratedStat_withDensity
    (proposition_2_1_jointlyCalibrated hP₀ hP₁ hf₀_meas hf₁_meas hf₁_nonneg hf₀_pos hA_meas)
    hf₀_j_meas hf₁_j_meas hf₀_j_nonneg hf₁_j_nonneg hf₀_j_cont hf₁_j_cont hmap₀ hmap₁

/-- Rectangle probability squeeze bounds $(u - s)\,\Pr_0(u - s < \Lambda < u,\, A < v) \le
\Pr_1(u - s < \Lambda < u,\, A < v) \le u\,\Pr_0(u - s < \Lambda < u,\, A < v)$ for all
$u, s, v \in \mathbb{R}$. -/
theorem likelihoodRatio_rect_prob_bounds {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {f₀ f₁ : Ω → ℝ} {A : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hP₁ : P₁ = τ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ x ∂τ, 0 < f₀ x) (hA_meas : Measurable A)
    (u s v : ℝ) :
    (u - s) * P₀.real {ω | likelihoodRatio f₀ f₁ ω ∈ Ioo (u - s) u ∧ A ω < v} ≤
        P₁.real {ω | likelihoodRatio f₀ f₁ ω ∈ Ioo (u - s) u ∧ A ω < v} ∧
      P₁.real {ω | likelihoodRatio f₀ f₁ ω ∈ Ioo (u - s) u ∧ A ω < v} ≤
        u * P₀.real {ω | likelihoodRatio f₀ f₁ ω ∈ Ioo (u - s) u ∧ A ω < v} :=
  likelihoodRatio_set_prob_bounds hP₀ hP₁ hf₀_meas hf₁_meas hf₁_nonneg hf₀_pos
    (((measurable_likelihoodRatio hf₀_meas hf₁_meas) measurableSet_Ioo).inter
      (hA_meas measurableSet_Iio))
    (fun _ hω ↦ hω.1.1.le) (fun _ hω ↦ hω.1.2.le)

/-- Marginal density recovery by integrating $f_1^{T, A}(u, v) = u\,f_0^{T, A}(u, v)$ over
$v \in \mathbb{R}$. -/
theorem marginal_density_eq_of_joint_density_eq {f₀_joint f₁_joint : ℝ × ℝ → ℝ} {u : ℝ}
    (h_eq : ∀ v : ℝ, f₁_joint (u, v) = u * f₀_joint (u, v)) :
    ∫ v : ℝ, f₁_joint (u, v) = u * ∫ v : ℝ, f₀_joint (u, v) := by
  simp_rw [h_eq]; exact integral_const_mul u (fun v ↦ f₀_joint (u, v))

/-- Testing joint calibration of $(T, \Lambda)$ forces $T = \Lambda$ $P_0$-almost everywhere. -/
theorem ae_eq_of_isJointlyCalibratedStat_self {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T)
    (hjoint : IsJointlyCalibratedStat P₀ P₁ T Λ) :
    T =ᵐ[P₀] Λ := by
  have hm_pair : Measurable fun ω ↦ (T ω, Λ ω) := hT_meas.prodMk hΛ_meas
  have hm_fst : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (max p.1 0) :=
    (measurable_fst.max measurable_const).ennreal_ofReal
  have hT_int : Integrable T P₀ := by
    refine ⟨hT_meas.aestronglyMeasurable, ?_⟩
    have hae_enorm : (fun ω ↦ ‖T ω‖ₑ) =ᵐ[P₀] fun ω ↦ ENNReal.ofReal (max (T ω) 0) :=
      hT_nonneg.mono fun ω hω ↦ by
        dsimp only [Pi.zero_apply] at hω ⊢
        rw [Real.eNorm_of_nonneg hω, max_eq_left hω]
    have hlint : ∫⁻ ω, ‖T ω‖ₑ ∂P₀ = (P₁.map (fun ω ↦ (T ω, Λ ω))) univ := by
      rw [lintegral_congr_ae hae_enorm, isJointlyCalibratedStat_iff.mp hjoint,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_map hm_fst hm_pair]
    rw [HasFiniteIntegral, hlint]
    exact measure_lt_top _ _
  have hΛ_int : Integrable Λ P₀ := by
    refine ⟨hΛ_meas.aestronglyMeasurable, ?_⟩
    have hae_enorm : (fun ω ↦ ‖Λ ω‖ₑ) =ᵐ[P₀] fun ω ↦ ENNReal.ofReal (Λ ω) :=
      hΛ_nonneg.mono fun _ hω ↦ by
        dsimp only [Pi.zero_apply] at hω ⊢
        exact Real.eNorm_of_nonneg hω
    have hlint : ∫⁻ ω, ‖Λ ω‖ₑ ∂P₀ = P₁ univ := by
      rw [lintegral_congr_ae hae_enorm, ← setLIntegral_univ,
        ← withDensity_apply _ MeasurableSet.univ, ← hP₁]
    rw [HasFiniteIntegral, hlint]; exact measure_lt_top P₁ univ
  have hset_eq : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      ∫ ω in (fun ω ↦ (T ω, Λ ω)) ⁻¹' B, T ω ∂P₀ =
        ∫ ω in (fun ω ↦ (T ω, Λ ω)) ⁻¹' B, Λ ω ∂P₀ := fun B hB ↦ by
    have hpre : MeasurableSet ((fun ω ↦ (T ω, Λ ω)) ⁻¹' B) := hm_pair hB
    have h1 : P₁.real ((fun ω ↦ (T ω, Λ ω)) ⁻¹' B) =
        ∫ ω in (fun ω ↦ (T ω, Λ ω)) ⁻¹' B, Λ ω ∂P₀ := by
      rw [← integral_indicator_one hpre, hP₁,
        integral_withDensity_eq_integral_toReal_smul hΛ_meas.ennreal_ofReal
          (ae_of_all P₀ fun _ ↦ ENNReal.ofReal_lt_top) _, ← integral_indicator hpre]
      refine integral_congr_ae (hΛ_nonneg.mono fun ω hω ↦ ?_)
      dsimp only [Pi.zero_apply] at hω ⊢
      by_cases hmem : ω ∈ (fun ω ↦ (T ω, Λ ω)) ⁻¹' B <;>
        simp [hmem, ENNReal.toReal_ofReal hω]
    have h2 : P₁.real ((fun ω ↦ (T ω, Λ ω)) ⁻¹' B) =
        ∫ ω in (fun ω ↦ (T ω, Λ ω)) ⁻¹' B, T ω ∂P₀ := by
      have hm_int : Measurable fun x : ℝ × ℝ ↦ max x.1 0 * B.indicator 1 x :=
        (measurable_fst.max measurable_const).mul (measurable_one.indicator hB)
      rw [← map_measureReal_apply hm_pair hB, ← integral_indicator_one hB,
        isJointlyCalibratedStat_iff.mp hjoint,
        integral_withDensity_eq_integral_toReal_smul hm_fst
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
      simp_rw [ENNReal.toReal_ofReal (le_max_right _ 0), smul_eq_mul]
      rw [integral_map hm_pair.aemeasurable hm_int.aestronglyMeasurable,
        ← integral_indicator hpre]
      refine integral_congr_ae (hT_nonneg.mono fun ω hω ↦ ?_)
      dsimp only [Pi.zero_apply] at hω ⊢
      by_cases hmem : (T ω, Λ ω) ∈ B <;> simp [hmem, max_eq_left hω]
    exact h2.symm.trans h1
  let B₁ : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let B₂ : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hB₁ : MeasurableSet B₁ := measurableSet_lt measurable_fst measurable_snd
  have hB₂ : MeasurableSet B₂ := measurableSet_lt measurable_snd measurable_fst
  have hdiff₁ : ∫ ω in {ω | T ω < Λ ω}, (Λ ω - T ω) ∂P₀ = 0 := by
    rw [integral_sub hΛ_int.integrableOn hT_int.integrableOn]
    exact sub_eq_zero.mpr (hset_eq B₁ hB₁).symm
  have hdiff₂ : ∫ ω in {ω | Λ ω < T ω}, (T ω - Λ ω) ∂P₀ = 0 := by
    rw [integral_sub hT_int.integrableOn hΛ_int.integrableOn]
    exact sub_eq_zero.mpr (hset_eq B₂ hB₂)
  have hae₁ : ∀ᵐ ω ∂P₀, ¬ T ω < Λ ω := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem (hm_pair hB₁)).mono fun ω (hω : T ω < Λ ω) ↦ sub_nonneg.mpr hω.le)
      (hΛ_int.sub hT_int).integrableOn).mp hdiff₁
    rw [EventuallyEq, ae_restrict_iff' (hm_pair hB₁)] at h0
    filter_upwards [h0] with ω hω hlt
    exact (sub_pos.mpr hlt).ne' (hω hlt)
  have hae₂ : ∀ᵐ ω ∂P₀, ¬ Λ ω < T ω := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem (hm_pair hB₂)).mono fun ω (hω : Λ ω < T ω) ↦ sub_nonneg.mpr hω.le)
      (hT_int.sub hΛ_int).integrableOn).mp hdiff₂
    rw [EventuallyEq, ae_restrict_iff' (hm_pair hB₂)] at h0
    filter_upwards [h0] with ω hω hlt
    exact (sub_pos.mpr hlt).ne' (hω hlt)
  filter_upwards [hae₁, hae₂] with ω h₁ h₂
  exact le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)

/-- Joint calibration of $(T, A)$ against every measurable real statistic $A$ is equivalent to
$T = \Lambda$ $P_0$-almost everywhere. -/
theorem isJointlyCalibratedStat_iff_ae_eq_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {Λ T : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ)
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) :
    (∀ A : Ω → ℝ, Measurable A → IsJointlyCalibratedStat P₀ P₁ T A) ↔ T =ᵐ[P₀] Λ := by
  refine ⟨fun hjoint ↦ ae_eq_of_isJointlyCalibratedStat_self hP₁ hΛ_meas hΛ_nonneg hT_meas
      hT_nonneg (hjoint Λ hΛ_meas), fun hT_ae A hA ↦ ?_⟩
  have hP₁_T : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (T ω)) := by
    rw [hP₁]
    refine withDensity_congr_ae (hT_ae.symm.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω]
  exact isJointlyCalibratedStat_of_withDensity hP₁_T hT_meas hT_nonneg hA

/-- Integrability under $P_0$ of any measurable $P_0$-almost-everywhere nonnegative calibrated
statistic. -/
theorem integrable_of_isCalibratedStat {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₁] {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) (hcal : IsCalibratedStat P₀ P₁ T) :
    Integrable T P₀ := by
  refine ⟨hT_meas.aestronglyMeasurable, ?_⟩
  have hm : Measurable fun u : ℝ ↦ ENNReal.ofReal (max u 0) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  have hae_enorm : (fun ω ↦ ‖T ω‖ₑ) =ᵐ[P₀] fun ω ↦ ENNReal.ofReal (max (T ω) 0) :=
    hT_nonneg.mono fun ω hω ↦ by
      dsimp only [Pi.zero_apply] at hω ⊢
      rw [Real.eNorm_of_nonneg hω, max_eq_left hω]
  have hlint : ∫⁻ ω, ‖T ω‖ₑ ∂P₀ = (P₁.map T) univ := by
    rw [lintegral_congr_ae hae_enorm, isCalibratedStat_iff.mp hcal,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_map hm hT_meas]
  rw [HasFiniteIntegral, hlint]
  exact measure_lt_top _ _

/-- Expectation identity $\int h(T(\omega))\,\mathrm{d}P_1(\omega) =
\int h(T(\omega)) T(\omega)\,\mathrm{d}P_0(\omega)$ for bounded measurable compositions with a
calibrated statistic $T \ge 0$. -/
theorem integral_comp_eq_of_isCalibratedStat {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT_nonneg : 0 ≤ᵐ[P₀] T) (hcal : IsCalibratedStat P₀ P₁ T)
    {h : ℝ → ℝ} (hh_meas : Measurable h) :
    ∫ ω, h (T ω) ∂P₁ = ∫ ω, h (T ω) * T ω ∂P₀ := by
  have hm : Measurable fun u : ℝ ↦ ENNReal.ofReal (max u 0) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  have hm_int : Measurable fun x : ℝ ↦ max x 0 * h x :=
    (measurable_id.max measurable_const).mul hh_meas
  rw [← integral_map hT_meas.aemeasurable hh_meas.aestronglyMeasurable,
    isCalibratedStat_iff.mp hcal,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) h]
  simp_rw [ENNReal.toReal_ofReal (le_max_right _ 0), smul_eq_mul]
  rw [integral_map hT_meas.aemeasurable hm_int.aestronglyMeasurable]
  refine integral_congr_ae (hT_nonneg.mono fun ω hω ↦ ?_)
  dsimp only [Pi.zero_apply] at hω ⊢
  rw [max_eq_left hω, mul_comm]

end JointCalibration

end Papers.arxiv_2303_07986
