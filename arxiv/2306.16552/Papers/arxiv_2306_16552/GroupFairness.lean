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

public import Papers.arxiv_2306_16552.ClassifierAndFDivergence

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Group Fairness: Demographic Parity, Equalized Odds, and Total-Variation Bridges

This module formalizes the group fairness notions, aggregate discrepancy measures, total-variation
bridges, convexity properties, and groupwise TPR/FPR decompositions from Section II and Appendix
B-C (`main.tex:523`) of Meiyu Zhong and Ravi Tandon, *Learning Fair
Classifiers via Min-Max F-divergence Regularization* (`arXiv:2306.16552v1`):

1. **Demographic Parity (DP) and $\Delta_{\mathrm{DP}}$**: we define demographic parity
   (`HasDemographicParity`, Definition 2), pairwise and aggregate demographic parity gaps
   (`pairwiseDP`, `deltaDP`, Equation (2) ), the multi-class generalization
   (`HasDemographicParityMulti`, `deltaDPMulti`, `main.tex:128`), exact total-variation distance
   bridges (`tvDist_bernoulliMeasure`, `pairwiseDP_eq_half_tvDist`, `deltaDP_bool_eq_tvDist`,
   `deltaDP_eq_sum_half_tvDist`), characterization of $\Delta_{\mathrm{DP}} = 0$ as perfect
   demographic parity (`deltaDP_eq_zero_iff`), and convexity of $\Delta_{\mathrm{DP}}$ under convex
   combinations of classifiers (`deltaDP_sum_le`, `main.tex:263–266`).
2. **Equalized Odds (EO), $\Delta_{\mathrm{EO}}$, and Groupwise TPR/FPR**: we define equalized odds
   (`HasEqualizedOdds`, Definition 3), pairwise and aggregate equalized odds gaps (`pairwiseEO`,
   `deltaEO`, Equation (3) ), groupwise true positive and false positive rates
   (`groupTPR`, `groupFPR`, `deltaEO_eq_sum_tpr_fpr`, `main.tex:523`), characterization of
   $\Delta_{\mathrm{EO}} = 0$ (`deltaEO_eq_zero_iff`), total-variation bridges, and convexity under
   convex combinations of classifiers (`deltaEO_sum_le`).
3. **Concrete non-vacuity and benchmark witnesses**: we construct explicit probability spaces on
   `Bool` and `Bool × Bool` with fair and unfair classifiers (`exists_bool_dp_and_eo_witnesses`).

## Main declarations

* `Papers.arxiv_2306_16552.HasDemographicParity`, `Papers.arxiv_2306_16552.pairwiseDP`,
  `Papers.arxiv_2306_16552.deltaDP`, `Papers.arxiv_2306_16552.deltaDP_eq_zero_iff`,
  `Papers.arxiv_2306_16552.deltaDP_bool_eq`, `Papers.arxiv_2306_16552.tvDist_bernoulliMeasure`,
  `Papers.arxiv_2306_16552.pairwiseDP_eq_half_tvDist`,
  `Papers.arxiv_2306_16552.deltaDP_bool_eq_tvDist`,
  `Papers.arxiv_2306_16552.pairwiseDP_sum_le`, `Papers.arxiv_2306_16552.deltaDP_sum_le`,
  `Papers.arxiv_2306_16552.HasDemographicParityMulti`, `Papers.arxiv_2306_16552.deltaDPMulti`,
  `Papers.arxiv_2306_16552.deltaDPMulti_eq_zero_iff`,
  `Papers.arxiv_2306_16552.deltaDPMulti_bool_eq_two_mul_deltaDP`
* `Papers.arxiv_2306_16552.HasEqualizedOdds`, `Papers.arxiv_2306_16552.pairwiseEO`,
  `Papers.arxiv_2306_16552.deltaEO`, `Papers.arxiv_2306_16552.groupTPR`,
  `Papers.arxiv_2306_16552.groupFPR`, `Papers.arxiv_2306_16552.deltaEO_eq_sum_tpr_fpr`,
  `Papers.arxiv_2306_16552.deltaEO_eq_zero_iff`, `Papers.arxiv_2306_16552.deltaEO_bool_eq`,
  `Papers.arxiv_2306_16552.pairwiseEO_sum_le`, `Papers.arxiv_2306_16552.deltaEO_sum_le`
* `Papers.arxiv_2306_16552.exists_bool_dp_and_eo_witnesses`

## Source correspondence

* `main.tex`:
  Definition 2 and Equation (2) (, `main.tex:109–128`),
  Definition 3 and Equation (3) (, `main.tex:130–140`),
  convexity of $\Delta_{\mathrm{DP}}$ (, `main.tex:263–266`),
  and groupwise TPR/FPR (`main.tex:523`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16552

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Definition 2: Demographic Parity, $\Delta_{\mathrm{DP}}$, TV bridge, and Multi-Class -/

section DemographicParity

variable {Ω α G : Type*} [MeasurableSpace Ω]

/-- **Demographic Parity (DP)** (Definition 2): a binary classifier `c : α → ℝ` satisfies
demographic parity if its group-conditional positive prediction rate is invariant across all pairs
of distinct sensitive groups: $\pi(1 \mid Z = i) = \pi(1 \mid Z = j)$ for all $i \neq j$. -/
@[nolint defsWithUnderscore]
def HasDemographicParity (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) : Prop :=
  ∀ i j : G, i ≠ j → condPosRate μ X Z c i = condPosRate μ X Z c j

/-- Definitional unfolding of `HasDemographicParity`. -/
theorem hasDemographicParity_def (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) :
    HasDemographicParity μ X Z c =
      (∀ i j : G, i ≠ j → condPosRate μ X Z c i = condPosRate μ X Z c j) := by rfl

/-- Characterization of `HasDemographicParity`. -/
@[simp, grind =]
theorem hasDemographicParity_iff {μ : Measure Ω} {X : Ω → α} {Z : Ω → G} {c : α → ℝ} :
    HasDemographicParity μ X Z c ↔
      ∀ i j : G, i ≠ j → condPosRate μ X Z c i = condPosRate μ X Z c j := by rfl

/-- Demographic parity is equivalent to unconditional equality of group-conditional positive
prediction rates across all pairs `(i, j)`. -/
theorem hasDemographicParity_iff_forall {μ : Measure Ω} {X : Ω → α} {Z : Ω → G} {c : α → ℝ} :
    HasDemographicParity μ X Z c ↔
      ∀ i j : G, condPosRate μ X Z c i = condPosRate μ X Z c j := by
  refine ⟨fun h i j ↦ ?_, fun h i j _ ↦ h i j⟩
  by_cases hij : i = j
  · subst hij; rfl
  · exact h i j hij

/-- Any constant classifier `fun _ ↦ p` satisfies demographic parity whenever every sensitive group
event has nonzero finite measure. -/
theorem hasDemographicParity_const (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (p : ℝ)
    (h0 : ∀ i : G, μ (groupEvent Z i) ≠ 0) (htop : ∀ i : G, μ (groupEvent Z i) ≠ ∞) :
    HasDemographicParity μ X Z (fun _ ↦ p) := by
  intro i j _
  rw [condPosRate_const μ X Z p (h0 i) (htop i), condPosRate_const μ X Z p (h0 j) (htop j)]

/-- Pairwise demographic parity gap $|\pi(1 \mid Z = i) - \pi(1 \mid Z = j)|$ between sensitive
groups `i` and `j`. -/
@[nolint defsWithUnderscore]
noncomputable def pairwiseDP (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ)
    (i j : G) : ℝ :=
  |condPosRate μ X Z c i - condPosRate μ X Z c j|

/-- Definitional unfolding of `pairwiseDP`. -/
theorem pairwiseDP_def (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) (i j : G) :
    pairwiseDP μ X Z c i j = |condPosRate μ X Z c i - condPosRate μ X Z c j| := by rfl

/-- Self-comparison of pairwise demographic parity gap vanishes. -/
@[simp, grind =]
theorem pairwiseDP_self (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) (i : G) :
    pairwiseDP μ X Z c i i = 0 := by
  simp [pairwiseDP_def]

/-- Symmetry of the pairwise demographic parity gap across groups `i` and `j`. -/
theorem pairwiseDP_comm (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) (i j : G) :
    pairwiseDP μ X Z c i j = pairwiseDP μ X Z c j i :=
  abs_sub_comm _ _

/-- Nonnegativity of the pairwise demographic parity gap. -/
theorem pairwiseDP_nonneg (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) (i j : G) :
    0 ≤ pairwiseDP μ X Z c i j :=
  abs_nonneg _

/-- For any valid probability classifier `c`, the pairwise demographic parity gap is at most `1`. -/
theorem pairwiseDP_le_one (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i j : G) :
    pairwiseDP μ X Z c i j ≤ 1 := by
  rw [pairwiseDP_def, abs_sub_le_iff]
  have hi0 := condPosRate_nonneg μ X Z hc i
  have hi1 := condPosRate_le_one μ X Z hc i
  have hj0 := condPosRate_nonneg μ X Z hc j
  have hj1 := condPosRate_le_one μ X Z hc j
  constructor <;> linarith

/-- The pairwise demographic parity gap between groups `i` and `j` vanishes if and only if
$\pi(1 \mid Z = i) = \pi(1 \mid Z = j)$. -/
@[simp, grind =]
theorem pairwiseDP_eq_zero_iff {μ : Measure Ω} {X : Ω → α} {Z : Ω → G} {c : α → ℝ} {i j : G} :
    pairwiseDP μ X Z c i j = 0 ↔ condPosRate μ X Z c i = condPosRate μ X Z c j := by
  rw [pairwiseDP_def, abs_eq_zero, sub_eq_zero]

/-- Triangle inequality for the pairwise demographic parity gap across three groups `i, j, k`. -/
theorem pairwiseDP_triangle (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) (i j k : G) :
    pairwiseDP μ X Z c i k ≤ pairwiseDP μ X Z c i j + pairwiseDP μ X Z c j k :=
  abs_sub_le _ _ _

/-- **Convexity of `pairwiseDP` under convex combinations of classifiers**
(`main.tex:263–266`): for nonnegative weights `β r`, the pairwise demographic parity gap
of `x ↦ ∑ r ∈ s, β r * c r x` is bounded above by `∑ r ∈ s, β r * pairwiseDP μ X Z (c r) i j`. -/
theorem pairwiseDP_sum_le {ι : Type*} (s : Finset ι) (μ : Measure Ω) (X : Ω → α) (Z : Ω → G)
    {β : ι → ℝ} (c : ι → α → ℝ) (i j : G) (hβ : ∀ r ∈ s, 0 ≤ β r)
    (hint_i : ∀ r ∈ s, IntegrableOn (fun ω ↦ c r (X ω)) (groupEvent Z i) μ)
    (hint_j : ∀ r ∈ s, IntegrableOn (fun ω ↦ c r (X ω)) (groupEvent Z j) μ) :
    pairwiseDP μ X Z (fun x ↦ ∑ r ∈ s, β r * c r x) i j ≤
      ∑ r ∈ s, β r * pairwiseDP μ X Z (c r) i j := by
  rw [pairwiseDP_def, condPosRate_sum s μ X Z β c i hint_i, condPosRate_sum s μ X Z β c j hint_j,
    ← Finset.sum_sub_distrib]
  calc |∑ r ∈ s, (β r * condPosRate μ X Z (c r) i - β r * condPosRate μ X Z (c r) j)|
      ≤ ∑ r ∈ s, |β r * condPosRate μ X Z (c r) i - β r * condPosRate μ X Z (c r) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ s, β r * pairwiseDP μ X Z (c r) i j := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hβ r hr), pairwiseDP_def]

/-- **Standard Demographic Parity gap $\Delta_{\mathrm{DP}}$** (Equation (2),
): sum of pairwise conditional positive-prediction probability differences
$\sum_{i \neq j} |\pi(1 \mid Z = i) - \pi(1 \mid Z = j)|$ over all ordered pairs of distinct
sensitive groups in a finite group set `G`. -/
@[nolint defsWithUnderscore]
noncomputable def deltaDP [Fintype G] (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) : ℝ :=
  ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
    |condPosRate μ X Z c i - condPosRate μ X Z c j|

/-- Definitional unfolding of `deltaDP`. -/
theorem deltaDP_def [Fintype G] (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) :
    deltaDP μ X Z c =
      ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        |condPosRate μ X Z c i - condPosRate μ X Z c j| := by rfl

/-- Expression for `deltaDP` as the sum of `pairwiseDP` over distinct pairs `(i, j)`. -/
theorem deltaDP_eq_sum_pairwiseDP [Fintype G] (μ : Measure Ω) (X : Ω → α) (Z : Ω → G)
    (c : α → ℝ) :
    deltaDP μ X Z c =
      ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        pairwiseDP μ X Z c i j := by rfl

/-- Expression for `deltaDP` as the full double sum over all `(i, j) : G × G` (since diagonal terms
`i = j` vanish). -/
theorem deltaDP_eq_sum_univ [Fintype G] (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) :
    deltaDP μ X Z c = ∑ i : G, ∑ j : G, pairwiseDP μ X Z c i j := by
  rw [deltaDP_eq_sum_pairwiseDP]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_subset (@Finset.filter_subset _ _ (Classical.decPred _) _) fun j _ hj ↦ ?_
  rw [@Finset.mem_filter _ _ (Classical.decPred _), not_and, not_ne_iff] at hj
  rw [hj (Finset.mem_univ j), pairwiseDP_self]

/-- Nonnegativity of the demographic parity gap $\Delta_{\mathrm{DP}} \ge 0$. -/
theorem deltaDP_nonneg [Fintype G] (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) (c : α → ℝ) :
    0 ≤ deltaDP μ X Z c :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **Characterization of $\Delta_{\mathrm{DP}} = 0$**: the demographic parity gap vanishes if and
only if the classifier satisfies perfect demographic parity (`HasDemographicParity`). -/
@[simp, grind =]
theorem deltaDP_eq_zero_iff [Fintype G] {μ : Measure Ω} {X : Ω → α} {Z : Ω → G} {c : α → ℝ} :
    deltaDP μ X Z c = 0 ↔ HasDemographicParity μ X Z c := by
  rw [deltaDP_def, HasDemographicParity]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hi j
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ j, hij.symm⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp hj)
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hj
    rw [h i j hj.2.symm, sub_self, abs_zero]

/-- For binary sensitive groups `G = Bool`, $\Delta_{\mathrm{DP}}$ equals twice the pairwise
demographic parity gap `2 * pairwiseDP μ X Z c false true`. -/
theorem deltaDP_bool_eq (μ : Measure Ω) (X : Ω → α) (Z : Ω → Bool) (c : α → ℝ) :
    deltaDP μ X Z c = 2 * pairwiseDP μ X Z c false true := by
  rw [deltaDP_eq_sum_univ, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    pairwiseDP_self, pairwiseDP_self, pairwiseDP_comm μ X Z c true false]
  ring

/-- **Convexity of $\Delta_{\mathrm{DP}}$ under convex combinations of classifiers**
(, `main.tex:263–266`): for nonnegative weights `β r`,
$\Delta_{\mathrm{DP}}(\sum_r \beta_r c_r) \le \sum_r \beta_r \Delta_{\mathrm{DP}}(c_r)$. -/
theorem deltaDP_sum_le [Fintype G] {ι : Type*} (s : Finset ι) (μ : Measure Ω) (X : Ω → α)
    (Z : Ω → G) {β : ι → ℝ} (c : ι → α → ℝ) (hβ : ∀ r ∈ s, 0 ≤ β r)
    (hint : ∀ (i : G), ∀ r ∈ s, IntegrableOn (fun ω ↦ c r (X ω)) (groupEvent Z i) μ) :
    deltaDP μ X Z (fun x ↦ ∑ r ∈ s, β r * c r x) ≤
      ∑ r ∈ s, β r * deltaDP μ X Z (c r) := by
  rw [deltaDP_eq_sum_univ]
  calc ∑ i : G, ∑ j : G, pairwiseDP μ X Z (fun x ↦ ∑ r ∈ s, β r * c r x) i j
      ≤ ∑ i : G, ∑ j : G, ∑ r ∈ s, β r * pairwiseDP μ X Z (c r) i j := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact pairwiseDP_sum_le s μ X Z c i j hβ (hint i) (hint j)
    _ = ∑ r ∈ s, ∑ i : G, ∑ j : G, β r * pairwiseDP μ X Z (c r) i j := by
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ r ∈ s, β r * deltaDP μ X Z (c r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [deltaDP_eq_sum_univ]
        simp_rw [← Finset.mul_sum]

/-! #### Total-Variation distance bridge for Demographic Parity -/

private lemma bernoulliMeasure_restrict_true_le {p q : unitInterval} (hpq : p ≤ q) :
    (bernoulliMeasure true false p).restrict {true} ≤
      (bernoulliMeasure true false q).restrict {true} := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  by_cases ht : true ∈ s
  · have h_eq : s ∩ {true} = {true} := by
      ext b; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_right_iff_imp]
      rintro rfl; exact ht
    rw [h_eq,
      bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
    exact ENNReal.coe_le_coe.mpr hpq
  · have h_eq : s ∩ {true} = ∅ := Set.inter_singleton_eq_empty.mpr ht
    simp [h_eq]

private lemma bernoulliMeasure_restrict_compl_true_le {p q : unitInterval} (hpq : p ≤ q) :
    (bernoulliMeasure true false q).restrict {true}ᶜ ≤
      (bernoulliMeasure true false p).restrict {true}ᶜ := by
  have hcompl : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  rw [hcompl]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  by_cases hf : false ∈ s
  · have h_eq : s ∩ {false} = {false} := by
      ext b; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_right_iff_imp]
      rintro rfl; exact hf
    rw [h_eq,
      bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
      bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
    have hreal : (p : ℝ) ≤ (q : ℝ) := Subtype.coe_le_coe.mpr hpq
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (sub_le_sub_left hreal 1))
  · have h_eq : s ∩ {false} = ∅ := Set.inter_singleton_eq_empty.mpr hf
    simp [h_eq]

/-- **Total-variation distance between Bernoulli measures on `Bool`**:
`tvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) = 2 * |(p : ℝ) - q|`. -/
theorem tvDist_bernoulliMeasure (p q : unitInterval) :
    tvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      2 * |(p : ℝ) - q| := by
  have hle_case {a b : unitInterval} (hab : a ≤ b) :
      tvDist (bernoulliMeasure true false a) (bernoulliMeasure true false b) =
        2 * ((b : ℝ) - a) := by
    rw [← tvDist_restrict_add_compl (s := {true}) (measurableSet_singleton true),
      tvDist_of_le (bernoulliMeasure_restrict_true_le hab),
      tvDist_of_ge (bernoulliMeasure_restrict_compl_true_le hab)]
    have hcompl : ({true}ᶜ : Set Bool) = {false} := by ext x; cases x <;> simp
    rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
      measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, hcompl,
      bernoulliMeasure_real_apply_of_mem_of_notMem b (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_mem_of_notMem a (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_notMem_of_mem a (measurableSet_singleton false) (by simp) rfl,
      bernoulliMeasure_real_apply_of_notMem_of_mem b (measurableSet_singleton false) (by simp) rfl]
    ring
  rcases le_total p q with hpq | hqp
  · have hreal : (p : ℝ) ≤ (q : ℝ) := Subtype.coe_le_coe.mpr hpq
    rw [hle_case hpq, abs_of_nonpos (sub_nonpos.mpr hreal)]; ring
  · have hreal : (q : ℝ) ≤ (p : ℝ) := Subtype.coe_le_coe.mpr hqp
    rw [tvDist_comm, hle_case hqp, abs_of_nonneg (sub_nonneg.mpr hreal)]

/-- **Total-variation bridge for `pairwiseDP`**: the pairwise demographic parity gap between groups
`i` and `j` equals half the signed-measure total-variation distance `tvDist` between the
group-conditional Bernoulli prediction distributions $\pi_i$ and $\pi_j$. -/
theorem pairwiseDP_eq_half_tvDist (μ : Measure Ω) (X : Ω → α) (Z : Ω → G) {c : α → ℝ}
    (hc : IsProbClassifier c) (i j : G) :
    pairwiseDP μ X Z c i j =
      tvDist (condPredMeasure μ X Z hc i) (condPredMeasure μ X Z hc j) / 2 := by
  rw [condPredMeasure_def, condPredMeasure_def, tvDist_bernoulliMeasure, pairwiseDP_def]
  ring

/-- The signed-measure total-variation distance `tvDist` between group-conditional Bernoulli
prediction distributions $\pi_i$ and $\pi_j$ equals `2 * pairwiseDP μ X Z c i j`. -/
theorem tvDist_condPredMeasure_eq_two_mul_pairwiseDP (μ : Measure Ω) (X : Ω → α) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i j : G) :
    tvDist (condPredMeasure μ X Z hc i) (condPredMeasure μ X Z hc j) =
      2 * pairwiseDP μ X Z c i j := by
  rw [condPredMeasure_def, condPredMeasure_def, tvDist_bernoulliMeasure, pairwiseDP_def]

/-- **Total-variation bridge for binary-group $\Delta_{\mathrm{DP}}$** (`main.tex:128`): for binary
sensitive groups `G = Bool`, $\Delta_{\mathrm{DP}}$ coincides with the signed-measure
total-variation distance `tvDist` between the two group-conditional prediction distributions. -/
theorem deltaDP_bool_eq_tvDist (μ : Measure Ω) (X : Ω → α) (Z : Ω → Bool) {c : α → ℝ}
    (hc : IsProbClassifier c) :
    deltaDP μ X Z c =
      tvDist (condPredMeasure μ X Z hc false) (condPredMeasure μ X Z hc true) := by
  rw [deltaDP_bool_eq, tvDist_condPredMeasure_eq_two_mul_pairwiseDP]

/-- **Total-variation bridge for general multi-group $\Delta_{\mathrm{DP}}$**: across any finite
sensitive group set `G`, $\Delta_{\mathrm{DP}}$ is the sum of normalized total-variation distances
`tvDist (condPredMeasure μ X Z hc i) (condPredMeasure μ X Z hc j) / 2` over all ordered distinct
group pairs `(i, j)`. -/
theorem deltaDP_eq_sum_half_tvDist [Fintype G] (μ : Measure Ω) (X : Ω → α) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) :
    deltaDP μ X Z c =
      ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        tvDist (condPredMeasure μ X Z hc i) (condPredMeasure μ X Z hc j) / 2 := by
  rw [deltaDP_eq_sum_pairwiseDP]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact pairwiseDP_eq_half_tvDist μ X Z hc i j

/-! #### Multi-class Demographic Parity generalization (`main.tex:128`) -/

/-- **Multi-class Demographic Parity**: a family of group-conditional class prediction probability
distributions `p : G → YHat → ℝ` ($\pi(\hat{Y} = \hat{y} \mid Z = i)$) satisfies multi-class
demographic parity if $\pi(\hat{Y} = \hat{y} \mid Z = i) = \pi(\hat{Y} = \hat{y} \mid Z = j)$ for
every predicted class $\hat{y}$ and all $i \neq j$. -/
@[nolint defsWithUnderscore]
def HasDemographicParityMulti {YHat : Type*} (p : G → YHat → ℝ) : Prop :=
  ∀ (y : YHat) (i j : G), i ≠ j → p i y = p j y

/-- Definitional unfolding of `HasDemographicParityMulti`. -/
theorem hasDemographicParityMulti_def {YHat : Type*} (p : G → YHat → ℝ) :
    HasDemographicParityMulti p =
      (∀ (y : YHat) (i j : G), i ≠ j → p i y = p j y) := by rfl

/-- Characterization of `HasDemographicParityMulti`. -/
@[simp, grind =]
theorem hasDemographicParityMulti_iff {YHat : Type*} {p : G → YHat → ℝ} :
    HasDemographicParityMulti p ↔
      ∀ (y : YHat) (i j : G), i ≠ j → p i y = p j y := by rfl

/-- **Multi-class Demographic Parity gap** (`main.tex:128`):
$\sum_{\hat{y}} \sum_{i \neq j}
  |\pi(\hat{Y} = \hat{y} \mid Z = i) - \pi(\hat{Y} = \hat{y} \mid Z = j)|$. -/
@[nolint defsWithUnderscore]
noncomputable def deltaDPMulti {YHat : Type*} [Fintype G] [Fintype YHat]
    (p : G → YHat → ℝ) : ℝ :=
  ∑ y : YHat, ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
    |p i y - p j y|

/-- Definitional unfolding of `deltaDPMulti`. -/
theorem deltaDPMulti_def {YHat : Type*} [Fintype G] [Fintype YHat] (p : G → YHat → ℝ) :
    deltaDPMulti p =
      ∑ y : YHat, ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        |p i y - p j y| := by rfl

/-- Nonnegativity of the multi-class demographic parity gap. -/
theorem deltaDPMulti_nonneg {YHat : Type*} [Fintype G] [Fintype YHat] (p : G → YHat → ℝ) :
    0 ≤ deltaDPMulti p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The multi-class demographic parity gap vanishes if and only if multi-class demographic parity
holds for every predicted class. -/
@[simp, grind =]
theorem deltaDPMulti_eq_zero_iff {YHat : Type*} [Fintype G] [Fintype YHat] {p : G → YHat → ℝ} :
    deltaDPMulti p = 0 ↔ HasDemographicParityMulti p := by
  rw [deltaDPMulti_def, HasDemographicParityMulti]
  refine ⟨fun h y i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hy := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h y
      (Finset.mem_univ y)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp hy i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hi j
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ j, hij.symm⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp hj)
  · refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j hj ↦ ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hj
    rw [h y i j hj.2.symm, sub_self, abs_zero]

/-- On binary prediction labels `YHat = Bool`, when $p(i, \mathrm{true}) = \pi(1 \mid Z = i)$ and
$p(i, \mathrm{false}) = 1 - \pi(1 \mid Z = i)$, the multi-class demographic parity sum over
$\hat{y} \in \{0, 1\}$ equals `2 * deltaDP μ X Z c`. -/
theorem deltaDPMulti_bool_eq_two_mul_deltaDP [Fintype G] (μ : Measure Ω) (X : Ω → α)
    (Z : Ω → G) (c : α → ℝ) {p : G → Bool → ℝ}
    (htrue : ∀ i, p i true = condPosRate μ X Z c i)
    (hfalse : ∀ i, p i false = 1 - condPosRate μ X Z c i) :
    deltaDPMulti p = 2 * deltaDP μ X Z c := by
  rw [deltaDPMulti_def, Fintype.sum_bool, two_mul, deltaDP_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [htrue i, htrue j]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfalse i, hfalse j,
      show (1 - condPosRate μ X Z c i) - (1 - condPosRate μ X Z c j) =
        -(condPosRate μ X Z c i - condPosRate μ X Z c j) by ring, abs_neg]

end DemographicParity

/-! ### 2. Definition 3: Equalized Odds, $\Delta_{\mathrm{EO}}$, and Groupwise TPR/FPR -/

section EqualizedOdds

variable {Ω α G : Type*} [MeasurableSpace Ω]

/-- **Equalized Odds (EO)** (Definition 3): a binary classifier `c : α → ℝ` satisfies equalized odds
if its group-and-label-conditional positive prediction rate is invariant across all pairs of
distinct sensitive groups for each true label $y \in \{0, 1\}$:
$\pi(1 \mid Z = i, Y = y) = \pi(1 \mid Z = j, Y = y)$ for all $i \neq j$ and $y \in \{0, 1\}$. -/
@[nolint defsWithUnderscore]
def HasEqualizedOdds (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) : Prop :=
  ∀ (y : Bool) (i j : G), i ≠ j →
    condLabelPosRate μ X Y Z c i y = condLabelPosRate μ X Y Z c j y

/-- Definitional unfolding of `HasEqualizedOdds`. -/
theorem hasEqualizedOdds_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) :
    HasEqualizedOdds μ X Y Z c =
      (∀ (y : Bool) (i j : G), i ≠ j →
        condLabelPosRate μ X Y Z c i y = condLabelPosRate μ X Y Z c j y) := by rfl

/-- Characterization of `HasEqualizedOdds`. -/
@[simp, grind =]
theorem hasEqualizedOdds_iff {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {c : α → ℝ} :
    HasEqualizedOdds μ X Y Z c ↔
      ∀ (y : Bool) (i j : G), i ≠ j →
        condLabelPosRate μ X Y Z c i y = condLabelPosRate μ X Y Z c j y := by rfl

/-- Equalized odds is equivalent to unconditional equality of group-and-label-conditional positive
prediction rates across all pairs `(i, j)` and labels `y : Bool`. -/
theorem hasEqualizedOdds_iff_forall {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool}
    {Z : Ω → G} {c : α → ℝ} :
    HasEqualizedOdds μ X Y Z c ↔
      ∀ (y : Bool) (i j : G),
        condLabelPosRate μ X Y Z c i y = condLabelPosRate μ X Y Z c j y := by
  refine ⟨fun h y i j ↦ ?_, fun h y i j _ ↦ h y i j⟩
  by_cases hij : i = j
  · subst hij; rfl
  · exact h y i j hij

/-- Any constant classifier `fun _ ↦ p` satisfies equalized odds whenever every group-label event
has nonzero finite measure. -/
theorem hasEqualizedOdds_const (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (p : ℝ) (h0 : ∀ (i : G) (y : Bool), μ (groupLabelEvent Y Z i y) ≠ 0)
    (htop : ∀ (i : G) (y : Bool), μ (groupLabelEvent Y Z i y) ≠ ∞) :
    HasEqualizedOdds μ X Y Z (fun _ ↦ p) := by
  intro y i j _
  rw [condLabelPosRate_const μ X Y Z p (h0 i y) (htop i y),
    condLabelPosRate_const μ X Y Z p (h0 j y) (htop j y)]

/-- Groupwise true positive rate $\mathrm{TPR}_i(\pi) = \pi(1 \mid Z = i, Y = 1)$ for sensitive
group `i : G` (`main.tex:523`). -/
@[nolint defsWithUnderscore]
noncomputable def groupTPR (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i : G) : ℝ :=
  condLabelPosRate μ X Y Z c i true

/-- Definitional unfolding of `groupTPR`. -/
theorem groupTPR_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i : G) :
    groupTPR μ X Y Z c i = condLabelPosRate μ X Y Z c i true := by rfl

/-- Groupwise false positive rate $\mathrm{FPR}_i(\pi) = \pi(1 \mid Z = i, Y = 0)$ for sensitive
group `i : G` (`main.tex:523`). -/
@[nolint defsWithUnderscore]
noncomputable def groupFPR (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i : G) : ℝ :=
  condLabelPosRate μ X Y Z c i false

/-- Definitional unfolding of `groupFPR`. -/
theorem groupFPR_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i : G) :
    groupFPR μ X Y Z c i = condLabelPosRate μ X Y Z c i false := by rfl

/-- Equalized odds holds if and only if both groupwise TPR and groupwise FPR are equal across
all distinct pairs of sensitive groups (`main.tex:523`). -/
theorem hasEqualizedOdds_iff_tpr_fpr {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool}
    {Z : Ω → G} {c : α → ℝ} :
    HasEqualizedOdds μ X Y Z c ↔
      (∀ i j : G, i ≠ j → groupTPR μ X Y Z c i = groupTPR μ X Y Z c j) ∧
      (∀ i j : G, i ≠ j → groupFPR μ X Y Z c i = groupFPR μ X Y Z c j) := by
  rw [hasEqualizedOdds_iff]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ h true i j hij, fun i j hij ↦ h false i j hij⟩, ?_⟩
  rintro ⟨htpr, hfpr⟩ (_ | _) i j hij
  · exact hfpr i j hij
  · exact htpr i j hij

/-- Pairwise equalized odds gap $|\pi(1 \mid Z = i, Y = y) - \pi(1 \mid Z = j, Y = y)|$ between
sensitive groups `i` and `j` conditioned on ground-truth label `y : Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def pairwiseEO (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i j : G) (y : Bool) : ℝ :=
  |condLabelPosRate μ X Y Z c i y - condLabelPosRate μ X Y Z c j y|

/-- Definitional unfolding of `pairwiseEO`. -/
theorem pairwiseEO_def (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i j : G) (y : Bool) :
    pairwiseEO μ X Y Z c i j y =
      |condLabelPosRate μ X Y Z c i y - condLabelPosRate μ X Y Z c j y| := by rfl

/-- Self-comparison of pairwise equalized odds gap vanishes. -/
@[simp, grind =]
theorem pairwiseEO_self (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i : G) (y : Bool) :
    pairwiseEO μ X Y Z c i i y = 0 := by
  simp [pairwiseEO_def]

/-- Symmetry of the pairwise equalized odds gap across groups `i` and `j`. -/
theorem pairwiseEO_comm (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i j : G) (y : Bool) :
    pairwiseEO μ X Y Z c i j y = pairwiseEO μ X Y Z c j i y :=
  abs_sub_comm _ _

/-- Nonnegativity of the pairwise equalized odds gap. -/
theorem pairwiseEO_nonneg (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) (i j : G) (y : Bool) :
    0 ≤ pairwiseEO μ X Y Z c i j y :=
  abs_nonneg _

/-- For any valid probability classifier `c`, the pairwise equalized odds gap is at most `1`. -/
theorem pairwiseEO_le_one (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i j : G) (y : Bool) :
    pairwiseEO μ X Y Z c i j y ≤ 1 := by
  rw [pairwiseEO_def, abs_sub_le_iff]
  have hi0 := condLabelPosRate_nonneg μ X Y Z hc i y
  have hi1 := condLabelPosRate_le_one μ X Y Z hc i y
  have hj0 := condLabelPosRate_nonneg μ X Y Z hc j y
  have hj1 := condLabelPosRate_le_one μ X Y Z hc j y
  constructor <;> linarith

/-- The pairwise equalized odds gap vanishes if and only if the group-and-label-conditional positive
prediction rates agree. -/
@[simp, grind =]
theorem pairwiseEO_eq_zero_iff {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {c : α → ℝ} {i j : G} {y : Bool} :
    pairwiseEO μ X Y Z c i j y = 0 ↔
      condLabelPosRate μ X Y Z c i y = condLabelPosRate μ X Y Z c j y := by
  rw [pairwiseEO_def, abs_eq_zero, sub_eq_zero]

/-- **Total-variation bridge for `pairwiseEO`**: the pairwise equalized odds gap equals half the
signed-measure total-variation distance `tvDist` between the group-and-label-conditional Bernoulli
prediction distributions $\pi_{i, y}$ and $\pi_{j, y}$. -/
theorem pairwiseEO_eq_half_tvDist (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    {c : α → ℝ} (hc : IsProbClassifier c) (i j : G) (y : Bool) :
    pairwiseEO μ X Y Z c i j y =
      tvDist (condLabelPredMeasure μ X Y Z hc i y) (condLabelPredMeasure μ X Y Z hc j y) / 2 := by
  rw [condLabelPredMeasure_def, condLabelPredMeasure_def, tvDist_bernoulliMeasure, pairwiseEO_def]
  ring

/-- **Convexity of `pairwiseEO` under convex combinations of classifiers**: for nonnegative weights
`β r`, the pairwise equalized odds gap of `x ↦ ∑ r ∈ s, β r * c r x` is bounded above by
`∑ r ∈ s, β r * pairwiseEO μ X Y Z (c r) i j y`. -/
theorem pairwiseEO_sum_le {ι : Type*} (s : Finset ι) (μ : Measure Ω) (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) {β : ι → ℝ} (c : ι → α → ℝ) (i j : G) (y : Bool)
    (hβ : ∀ r ∈ s, 0 ≤ β r)
    (hint_i : ∀ r ∈ s, IntegrableOn (fun ω ↦ c r (X ω)) (groupLabelEvent Y Z i y) μ)
    (hint_j : ∀ r ∈ s, IntegrableOn (fun ω ↦ c r (X ω)) (groupLabelEvent Y Z j y) μ) :
    pairwiseEO μ X Y Z (fun x ↦ ∑ r ∈ s, β r * c r x) i j y ≤
      ∑ r ∈ s, β r * pairwiseEO μ X Y Z (c r) i j y := by
  rw [pairwiseEO_def, condLabelPosRate_sum s μ X Y Z β c i y hint_i,
    condLabelPosRate_sum s μ X Y Z β c j y hint_j, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ s,
        (β r * condLabelPosRate μ X Y Z (c r) i y - β r * condLabelPosRate μ X Y Z (c r) j y)|
      ≤ ∑ r ∈ s,
          |β r * condLabelPosRate μ X Y Z (c r) i y - β r * condLabelPosRate μ X Y Z (c r) j y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ s, β r * pairwiseEO μ X Y Z (c r) i j y := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hβ r hr), pairwiseEO_def]

/-- **Standard Equalized Odds gap $\Delta_{\mathrm{EO}}$** (Equation (3), ):
$\sum_{y \in \{0, 1\}} \sum_{i \neq j} |\pi(1 \mid Z = i, Y = y) - \pi(1 \mid Z = j, Y = y)|$. -/
@[nolint defsWithUnderscore]
noncomputable def deltaEO [Fintype G] (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) : ℝ :=
  ∑ y : Bool, ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
    |condLabelPosRate μ X Y Z c i y - condLabelPosRate μ X Y Z c j y|

/-- Definitional unfolding of `deltaEO`. -/
theorem deltaEO_def [Fintype G] (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) :
    deltaEO μ X Y Z c =
      ∑ y : Bool, ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        |condLabelPosRate μ X Y Z c i y - condLabelPosRate μ X Y Z c j y| := by rfl

/-- Expression for `deltaEO` as the sum of `pairwiseEO` over labels `y` and distinct group pairs
`(i, j)`. -/
theorem deltaEO_eq_sum_pairwiseEO [Fintype G] (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool)
    (Z : Ω → G) (c : α → ℝ) :
    deltaEO μ X Y Z c =
      ∑ y : Bool, ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        pairwiseEO μ X Y Z c i j y := by rfl

/-- Expression for `deltaEO` as the full sum over `y : Bool` and all `(i, j) : G × G` (since
diagonal terms `i = j` vanish). -/
theorem deltaEO_eq_sum_univ [Fintype G] (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) :
    deltaEO μ X Y Z c = ∑ y : Bool, ∑ i : G, ∑ j : G, pairwiseEO μ X Y Z c i j y := by
  rw [deltaEO_eq_sum_pairwiseEO]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_subset (@Finset.filter_subset _ _ (Classical.decPred _) _) fun j _ hj ↦ ?_
  rw [@Finset.mem_filter _ _ (Classical.decPred _), not_and, not_ne_iff] at hj
  rw [hj (Finset.mem_univ j), pairwiseEO_self]

/-- **Groupwise TPR and FPR decomposition of $\Delta_{\mathrm{EO}}$** (`main.tex:523`):
$\Delta_{\mathrm{EO}}(\pi) = \sum_{i \neq j} |\mathrm{TPR}_i(\pi) - \mathrm{TPR}_j(\pi)| +
\sum_{i \neq j} |\mathrm{FPR}_i(\pi) - \mathrm{FPR}_j(\pi)|$. -/
theorem deltaEO_eq_sum_tpr_fpr [Fintype G] (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool)
    (Z : Ω → G) (c : α → ℝ) :
    deltaEO μ X Y Z c =
      (∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        |groupTPR μ X Y Z c i - groupTPR μ X Y Z c j|) +
      (∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        |groupFPR μ X Y Z c i - groupFPR μ X Y Z c j|) := by
  rw [deltaEO_def, Fintype.sum_bool]
  rfl

/-- Nonnegativity of the equalized odds gap $\Delta_{\mathrm{EO}} \ge 0$. -/
theorem deltaEO_nonneg [Fintype G] (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : α → ℝ) :
    0 ≤ deltaEO μ X Y Z c :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **Characterization of $\Delta_{\mathrm{EO}} = 0$**: the equalized odds gap vanishes if and only
if the classifier satisfies equalized odds (`HasEqualizedOdds`). -/
@[simp, grind =]
theorem deltaEO_eq_zero_iff [Fintype G] {μ : Measure Ω} {X : Ω → α} {Y : Ω → Bool} {Z : Ω → G}
    {c : α → ℝ} :
    deltaEO μ X Y Z c = 0 ↔ HasEqualizedOdds μ X Y Z c := by
  rw [deltaEO_def, HasEqualizedOdds]
  refine ⟨fun h y i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hy := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h y
      (Finset.mem_univ y)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp hy i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hi j
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ j, hij.symm⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp hj)
  · refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j hj ↦ ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hj
    rw [h y i j hj.2.symm, sub_self, abs_zero]

/-- For binary sensitive groups `G = Bool`, $\Delta_{\mathrm{EO}}$ equals twice the sum of the
label-conditioned pairwise equalized odds gaps for $y \in \{\mathrm{false}, \mathrm{true}\}$. -/
theorem deltaEO_bool_eq (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → Bool) (c : α → ℝ) :
    deltaEO μ X Y Z c =
      2 * (pairwiseEO μ X Y Z c false true false + pairwiseEO μ X Y Z c false true true) := by
  rw [deltaEO_eq_sum_univ, Fintype.sum_bool]
  simp only [Fintype.sum_bool, pairwiseEO_self, pairwiseEO_comm μ X Y Z c true false]
  ring

/-- **Total-variation bridge for $\Delta_{\mathrm{EO}}$**: across any finite sensitive group set
`G`, $\Delta_{\mathrm{EO}}$ equals the sum over `y : Bool` and distinct pairs `(i, j)` of half the
total-variation distances between the group-and-label-conditional prediction distributions. -/
theorem deltaEO_eq_sum_half_tvDist [Fintype G] (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool)
    (Z : Ω → G) {c : α → ℝ} (hc : IsProbClassifier c) :
    deltaEO μ X Y Z c =
      ∑ y : Bool, ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        tvDist (condLabelPredMeasure μ X Y Z hc i y) (condLabelPredMeasure μ X Y Z hc j y) / 2 := by
  rw [deltaEO_eq_sum_pairwiseEO]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  exact pairwiseEO_eq_half_tvDist μ X Y Z hc i j y

/-- **Convexity of $\Delta_{\mathrm{EO}}$ under convex combinations of classifiers**: for
nonnegative weights `β r`,
$\Delta_{\mathrm{EO}}(\sum_r \beta_r c_r) \le \sum_r \beta_r \Delta_{\mathrm{EO}}(c_r)$. -/
theorem deltaEO_sum_le [Fintype G] {ι : Type*} (s : Finset ι) (μ : Measure Ω) (X : Ω → α)
    (Y : Ω → Bool) (Z : Ω → G) {β : ι → ℝ} (c : ι → α → ℝ) (hβ : ∀ r ∈ s, 0 ≤ β r)
    (hint : ∀ (y : Bool) (i : G), ∀ r ∈ s,
      IntegrableOn (fun ω ↦ c r (X ω)) (groupLabelEvent Y Z i y) μ) :
    deltaEO μ X Y Z (fun x ↦ ∑ r ∈ s, β r * c r x) ≤
      ∑ r ∈ s, β r * deltaEO μ X Y Z (c r) := by
  rw [deltaEO_eq_sum_univ]
  calc ∑ y : Bool, ∑ i : G, ∑ j : G, pairwiseEO μ X Y Z (fun x ↦ ∑ r ∈ s, β r * c r x) i j y
      ≤ ∑ y : Bool, ∑ i : G, ∑ j : G, ∑ r ∈ s, β r * pairwiseEO μ X Y Z (c r) i j y := by
        refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ ?_
        exact pairwiseEO_sum_le s μ X Y Z c i j y hβ (hint y i) (hint y j)
    _ = ∑ y : Bool, ∑ r ∈ s, ∑ i : G, ∑ j : G, β r * pairwiseEO μ X Y Z (c r) i j y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ r ∈ s, ∑ y : Bool, ∑ i : G, ∑ j : G, β r * pairwiseEO μ X Y Z (c r) i j y :=
        Finset.sum_comm
    _ = ∑ r ∈ s, β r * deltaEO μ X Y Z (c r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [deltaEO_eq_sum_univ]
        simp_rw [← Finset.mul_sum]

end EqualizedOdds

/-! ### 3. Concrete non-vacuity and benchmark witnesses -/

section Witnesses

/-- **Non-vacuity and benchmark witness on `Bool`**: under the symmetric Bernoulli probability
measure `μ = Ber(true, false, 1 / 2)` on `Ω = Bool` with feature map `X = id`, label `Y = id`,
and sensitive group attribute `Z = id`:
1. The constant classifier `c₀ = fun _ ↦ 1 / 2` satisfies `IsProbClassifier c₀`,
   `HasDemographicParity μ id id c₀`, and `deltaDP μ id id c₀ = 0`.
2. The feature-disparate classifier `c₁ b = if b then 3 / 4 else 1 / 4` satisfies
   `IsProbClassifier c₁`, has group-conditional positive prediction rates
   `condPosRate μ id id c₁ true = 3 / 4` and `condPosRate μ id id c₁ false = 1 / 4`, pairwise gap
   `pairwiseDP μ id id c₁ false true = 1 / 2`, aggregate gap `deltaDP μ id id c₁ = 1 > 0`, and
   `¬ HasDemographicParity μ id id c₁`. -/
theorem exists_bool_dp_and_eo_witnesses :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let c₀ : Bool → ℝ := fun _ ↦ 1 / 2
    let c₁ : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
    IsProbabilityMeasure μ ∧
      IsProbClassifier c₀ ∧
      HasDemographicParity μ id id c₀ ∧
      deltaDP μ id id c₀ = 0 ∧
      IsProbClassifier c₁ ∧
      condPosRate μ id id c₁ true = 3 / 4 ∧
      condPosRate μ id id c₁ false = 1 / 4 ∧
      pairwiseDP μ id id c₁ false true = 1 / 2 ∧
      deltaDP μ id id c₁ = 1 ∧
      ¬ HasDemographicParity μ id id c₁ := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false q
  let c₀ : Bool → ℝ := fun _ ↦ 1 / 2
  let c₁ : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  have hc₀ : IsProbClassifier c₀ := isProbClassifier_const (by norm_num) (by norm_num)
  have hc₁ : IsProbClassifier c₁ :=
    isProbClassifier_iff.mpr fun b ↦ by cases b <;> dsimp [c₁] <;> constructor <;> norm_num
  have hgev (b : Bool) : groupEvent (id : Bool → Bool) b = {b} := by
    ext ω; simp [groupEvent_def]
  have hμ_true_real : μ.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hμ_false_real : μ.real {false} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
      (by simp) rfl]
    norm_num [q]
  have hμ_ne_zero (b : Bool) : μ (groupEvent (id : Bool → Bool) b) ≠ 0 := by
    rw [hgev b]
    intro h0
    have hr : μ.real {b} = 0 := by simp [Measure.real, h0]
    cases b
    · linarith [hμ_false_real]
    · linarith [hμ_true_real]
  have hdp₀ : HasDemographicParity μ id id c₀ :=
    hasDemographicParity_const μ id id (1 / 2) hμ_ne_zero fun b ↦ measure_ne_top μ _
  have hrate_true : condPosRate μ id id c₁ true = 3 / 4 := by
    rw [condPosRate_def, hgev true, setAverage_eq, integral_singleton, hμ_true_real]
    dsimp [c₁]; norm_num
  have hrate_false : condPosRate μ id id c₁ false = 1 / 4 := by
    rw [condPosRate_def, hgev false, setAverage_eq, integral_singleton, hμ_false_real]
    dsimp [c₁]; norm_num
  have hpair₁ : pairwiseDP μ id id c₁ false true = 1 / 2 := by
    rw [pairwiseDP_def, hrate_false, hrate_true]; norm_num
  have hdelta₁ : deltaDP μ id id c₁ = 1 := by
    rw [deltaDP_bool_eq, hpair₁]; norm_num
  have hnot_dp₁ : ¬ HasDemographicParity μ id id c₁ := by
    rw [← deltaDP_eq_zero_iff, hdelta₁]; norm_num
  exact ⟨inferInstance, hc₀, hdp₀, deltaDP_eq_zero_iff.mpr hdp₀, hc₁, hrate_true, hrate_false,
    hpair₁, hdelta₁, hnot_dp₁⟩

end Witnesses

end Papers.arxiv_2306_16552
