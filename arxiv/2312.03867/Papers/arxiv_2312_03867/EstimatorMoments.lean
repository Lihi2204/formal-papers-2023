module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.Definitions
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Data Sampling Distributions, CVaR Test Estimator Moments, and Appendix C Bounds

Formalization of Section 5 and Appendix C (Lemmas 3–8) of `arXiv:2312.03867v2`: weighted and
attribute-specific sampling budgets (`Section 5.1`), CVaR test estimators (`Section 5.2`),
conditional moments over `iidProductPMF` and `groupSamplePMF` (`lem::apx_avg-first-order`–
`lem::apx_var-second-order`), binomial weight bounds (`lem:apx_weight_bounds`), and
`lem:apx_CVaRUpperBound`.

## Formalization notes

* In `main.tex` (`\label{def:attributesampling}`, lines 970–978),
  `M_g = Ber(min{γ w_g, 1}) (n/γ)` satisfies `∑_g E[M_g] = n` only when `γ * max_g w_g ≤ 1`; if
  `∃ g, 1 < γ * w_g` (`n > 0`, `γ > 0`), then `∑_g E[M_g] < n`
  (`erratum_attrSampleDist_budget_strict_lt`).
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

section DataBudgetAndSampling

/-- **Data budget (`def:databudget`)**: a family of group sample-count distributions
`μ : G → Measure ℝ` satisfies the expected data budget `n` if `∑_{g ∈ 𝒢} 𝔼[M_g] = n`. -/
def HasDataBudget {G : Type*} [Fintype G] (n : ℕ) (μ : G → Measure ℝ) : Prop :=
  ∑ g : G, (μ g)[id] = (n : ℝ)

lemma hasDataBudget_def {G : Type*} [Fintype G] (n : ℕ) (μ : G → Measure ℝ) :
    HasDataBudget n μ = (∑ g : G, (μ g)[id] = (n : ℝ)) := by rfl

@[simp] lemma hasDataBudget_iff {G : Type*} [Fintype G] (n : ℕ) (μ : G → Measure ℝ) :
    HasDataBudget n μ ↔ ∑ g : G, (μ g)[id] = (n : ℝ) := Iff.rfl

/-- Group sample count `M_g ~ Bin(n, v_g)` under weighted sampling (`def:weightedsampling`). -/
noncomputable def weightedSampleDist {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) : Measure ℕ :=
  ProbabilityTheory.binomial n ⟨v g, hv.mem_Icc g⟩
lemma weightedSampleDist_def {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ) (hv : IsProbDist v)
    (g : G) : weightedSampleDist n v hv g = ProbabilityTheory.binomial n ⟨v g, hv.mem_Icc g⟩ := by
  rfl
instance instIsProbabilityMeasureWeightedSampleDist {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) : IsProbabilityMeasure (weightedSampleDist n v hv g) := by
  rw [weightedSampleDist_def]; infer_instance
lemma weightedSampleDist_real_singleton {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) (k : ℕ) : (weightedSampleDist n v hv g).real {k} =
      (n.choose k : ℝ) * (v g) ^ k * (1 - v g) ^ (n - k) := by
  rw [weightedSampleDist_def, binomial_real_singleton]
lemma weightedSampleDist_real_zero {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) : (weightedSampleDist n v hv g).real {0} = (1 - v g) ^ n := by
  rw [weightedSampleDist_def, binomial_real_zero]
lemma weightedSampleDist_real_one {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) :
    (weightedSampleDist n v hv g).real {1} = (n : ℝ) * v g * (1 - v g) ^ (n - 1) := by
  rw [weightedSampleDist_real_singleton, Nat.choose_one_right, pow_one]
lemma weightedSampleDist_real_ge_one {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) :
    (weightedSampleDist n v hv g).real {k : ℕ | 1 ≤ k} = 1 - (1 - v g) ^ n := by
  rw [show ({k : ℕ | 1 ≤ k} : Set ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp [Nat.one_le_iff_ne_zero],
    measureReal_compl (measurableSet_singleton 0), weightedSampleDist_real_zero]
  simp [measureReal_def]
lemma weightedSampleDist_real_ge_two {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) : (weightedSampleDist n v hv g).real {k : ℕ | 2 ≤ k} =
      1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1) := by
  rw [show ({k : ℕ | 2 ≤ k} : Set ℕ) = ({0, 1} : Set ℕ)ᶜ by ext k; simp; omega,
    measureReal_compl (by simp), show ({0, 1} : Set ℕ) = {0} ∪ {1} from rfl,
    measureReal_union (by simp : Disjoint ({0} : Set ℕ) {1}) (measurableSet_singleton 1),
    weightedSampleDist_real_zero, weightedSampleDist_real_one]
  simp [measureReal_def]; ring
lemma toPMF_weightedSampleDist_eq_zero_of_lt {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) {k : ℕ} (hk : n < k) :
    (weightedSampleDist n v hv g).toPMF k = 0 := by
  rw [Measure.toPMF_apply, weightedSampleDist_def, binomial_singleton,
    Nat.choose_eq_zero_of_lt hk]; simp
lemma expectation_weightedSampleDist {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) (g : G) :
    (weightedSampleDist n v hv g)[(Nat.cast : ℕ → ℝ)] = v g * (n : ℝ) := by
  rw [weightedSampleDist_def]
  exact integral_of_hasLaw_binomial (X := (Nat.cast : ℕ → ℝ))
    ⟨Measurable.aemeasurable .of_discrete, rfl⟩

/-- **Data budget for weighted sampling (`def:databudget`, `def:weightedsampling`)**:
`∑_{g ∈ 𝒢} 𝔼[M_g] = n`. -/
theorem sum_expectation_weightedSampleDist {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) :
    ∑ g : G, (weightedSampleDist n v hv g)[(Nat.cast : ℕ → ℝ)] = (n : ℝ) := by
  simp_rw [expectation_weightedSampleDist, ← Finset.sum_mul, hv.sum_eq_one, one_mul]

/-- Weighted sampling pushed forward to `ℝ` satisfies `HasDataBudget n` (`def:databudget`,
`def:weightedsampling`). -/
theorem hasDataBudget_weightedSampleDist {G : Type*} [Fintype G] (n : ℕ) (v : G → ℝ)
    (hv : IsProbDist v) :
    HasDataBudget n (fun g ↦ (weightedSampleDist n v hv g).map (Nat.cast : ℕ → ℝ)) := by
  rw [hasDataBudget_iff]
  have hmap (g : G) : ((weightedSampleDist n v hv g).map (Nat.cast : ℕ → ℝ))[id] =
      (weightedSampleDist n v hv g)[(Nat.cast : ℕ → ℝ)] :=
    integral_map (Measurable.of_discrete.aemeasurable) aestronglyMeasurable_id
  simp_rw [hmap]
  exact sum_expectation_weightedSampleDist n v hv

/-- Group sample count `M_g ~ Ber(min{γ w_g, 1}) * (n / γ)` under attribute-specific sampling
(`def:attributesampling`), guarded at `γ ≤ 0`. -/
noncomputable def attrSampleDist {G : Type*} (n : ℕ) (γ : ℝ) (w : G → ℝ) (g : G) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (if 0 < γ then (n : ℝ) / γ else 0) 0
    ⟨min (max (γ * w g) 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
lemma attrSampleDist_def {G : Type*} (n : ℕ) (γ : ℝ) (w : G → ℝ) (g : G) :
    attrSampleDist n γ w g = ProbabilityTheory.bernoulliMeasure (if 0 < γ then (n : ℝ) / γ else 0)
      0 ⟨min (max (γ * w g) 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ := by
  rfl
instance instIsProbabilityMeasureAttrSampleDist {G : Type*} (n : ℕ) (γ : ℝ) (w : G → ℝ) (g : G) :
    IsProbabilityMeasure (attrSampleDist n γ w g) := by rw [attrSampleDist_def]; infer_instance
lemma expectation_attrSampleDist {G : Type*} (n : ℕ) (γ : ℝ) (w : G → ℝ) (g : G) :
    (attrSampleDist n γ w g)[id] =
      min (max (γ * w g) 0) 1 * (if 0 < γ then (n : ℝ) / γ else 0) := by
  rw [attrSampleDist_def, integral_bernoulliMeasure]; simp [smul_eq_mul]

/-- **Data budget for attribute-specific sampling (`def:databudget`, `def:attributesampling`)**:
when `γ > 0` and `∀ g, γ * w_g ≤ 1`, `∑_{g ∈ 𝒢} 𝔼[M_g] = n`. -/
theorem sum_expectation_attrSampleDist {G : Type*} [Fintype G] (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {w : G → ℝ} (hw : IsProbDist w) (hle : ∀ g : G, γ * w g ≤ 1) :
    ∑ g : G, (attrSampleDist n γ w g)[id] = (n : ℝ) := by
  simp_rw [show ∀ g : G, (attrSampleDist n γ w g)[id] = (n : ℝ) * w g from fun g ↦ by
      rw [expectation_attrSampleDist, ite_eq_left hγ,
        max_eq_left (mul_nonneg hγ.le (hw.nonneg g)), min_eq_left (hle g)]; field_simp [hγ.ne'],
    ← Finset.mul_sum, hw.sum_eq_one, mul_one]

/-- Attribute-specific sampling satisfies `HasDataBudget n` when `γ > 0` and `∀ g, γ * w_g ≤ 1`
(`def:databudget`, `def:attributesampling`). -/
theorem hasDataBudget_attrSampleDist {G : Type*} [Fintype G] (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {w : G → ℝ} (hw : IsProbDist w) (hle : ∀ g : G, γ * w g ≤ 1) :
    HasDataBudget n (attrSampleDist n γ w) :=
  (hasDataBudget_iff n _).mpr (sum_expectation_attrSampleDist n hγ hw hle)

/-- **Compiled-source discrepancy (`def:attributesampling`)**: whenever `0 < n`, `0 < γ`, and
`∃ g, 1 < γ * w_g`, the expected dataset size under `attrSampleDist` is `< n`. -/
theorem erratum_attrSampleDist_budget_strict_lt {G : Type*} [Fintype G] {n : ℕ} (hn : 0 < n)
    {γ : ℝ} (hγ : 0 < γ) {w : G → ℝ} (hw : IsProbDist w) (hex : ∃ g : G, 1 < γ * w g) :
    ∑ g : G, (attrSampleDist n γ w g)[id] < (n : ℝ) := by
  obtain ⟨g₀, hg₀⟩ := hex
  refine (Finset.sum_lt_sum (fun g _ ↦ ?_) ⟨g₀, Finset.mem_univ g₀, ?_⟩).trans_eq
    (by rw [← Finset.mul_sum, hw.sum_eq_one, mul_one])
  · rw [expectation_attrSampleDist, ite_eq_left hγ, max_eq_left (mul_nonneg hγ.le (hw.nonneg g))]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
      (by field_simp [hγ.ne'])
  · rw [expectation_attrSampleDist, ite_eq_left hγ,
      max_eq_left (mul_nonneg hγ.le (hw.nonneg g₀)), min_eq_right hg₀.le]
    exact (mul_lt_mul_of_pos_right hg₀ (by positivity)).trans_eq (by field_simp [hγ.ne'])

/-- Concrete witness for `erratum_attrSampleDist_budget_strict_lt` (`w = (3/4, 1/4)`, `γ = 2`,
`n = 2`). -/
theorem erratum_attrSampleDist_budget_witness : IsProbDist (binaryPrior (3 / 4 : ℝ)) ∧
    (∃ g : Fin 2, 1 < (2 : ℝ) * binaryPrior (3 / 4 : ℝ) g) ∧
    ∑ g : Fin 2, (attrSampleDist 2 2 (binaryPrior (3 / 4 : ℝ)) g)[id] < 2 := by
  have hw := isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hex : ∃ g : Fin 2, 1 < (2 : ℝ) * binaryPrior (3 / 4 : ℝ) g := ⟨0, by simp; norm_num⟩
  exact ⟨hw, hex, erratum_attrSampleDist_budget_strict_lt (by norm_num) (by norm_num) hw hex⟩

end DataBudgetAndSampling

section Estimators

private lemma sum_eq_filter_card {Z : Type*} {m : ℕ} {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) (ω : Fin m → Z) :
    (∑ i : Fin m, L (ω i)) = ((Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1).card : ℝ) := by
  classical
  rw [Finset.sum_congr rfl fun i _ ↦ show L (ω i) = if L (ω i) = 1 then (1 : ℝ) else 0 by
    rcases hL (ω i) with h0 | h1
    · rw [h0, ite_eq_right (by norm_num)]
    · rw [h1, ite_eq_left rfl], Finset.sum_boole]

/-- First-order group empirical mean `(∑_{i=1}^m L(z_i)) / m`, returning `0` when `m = 0`
(`def:estimator`, `eq:first-order-estimator`). -/
noncomputable def firstOrderGroupEst {Z : Type*} (L : Z → ℝ) (m : ℕ) (z : Fin m → Z) : ℝ :=
  if m = 0 then 0 else (∑ i : Fin m, L (z i)) / (m : ℝ)
lemma firstOrderGroupEst_def {Z : Type*} (L : Z → ℝ) (m : ℕ) (z : Fin m → Z) :
    firstOrderGroupEst L m z = if m = 0 then 0 else (∑ i : Fin m, L (z i)) / (m : ℝ) := by rfl
@[simp] lemma firstOrderGroupEst_zero {Z : Type*} (L : Z → ℝ) (z : Fin 0 → Z) :
    firstOrderGroupEst L 0 z = 0 := by rw [firstOrderGroupEst_def, ite_eq_left rfl]
lemma firstOrderGroupEst_eq_div {Z : Type*} (L : Z → ℝ) {m : ℕ} (hm : 0 < m) (z : Fin m → Z) :
    firstOrderGroupEst L m z = (∑ i : Fin m, L (z i)) / (m : ℝ) := by
  rw [firstOrderGroupEst_def, ite_eq_right hm.ne']
lemma firstOrderGroupEst_mem_Icc {Z : Type*} {L : Z → ℝ} (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (z : Fin m → Z) : firstOrderGroupEst L m z ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [firstOrderGroupEst_zero]; exact ⟨le_rfl, zero_le_one⟩
  · rw [firstOrderGroupEst_eq_div L hm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hL (z i)).1) hm_pos.le,
      (div_le_one hm_pos).mpr ((Finset.sum_le_sum fun i _ ↦ (hL (z i)).2).trans_eq (by simp))⟩

/-- Second-order U-statistic `S(S - 1) / (m(m - 1))`, returning `0` when `m ≤ 1`
(`def:estimator`, `eq:second-order-estimator`). -/
noncomputable def secondOrderGroupEst {Z : Type*} (L : Z → ℝ) (m : ℕ) (z : Fin m → Z) : ℝ :=
  if m ≤ 1 then 0
  else let S := ∑ i : Fin m, L (z i); (S * (S - 1)) / ((m : ℝ) * ((m : ℝ) - 1))
lemma secondOrderGroupEst_def {Z : Type*} (L : Z → ℝ) (m : ℕ) (z : Fin m → Z) :
    secondOrderGroupEst L m z = if m ≤ 1 then 0
      else let S := ∑ i : Fin m, L (z i); (S * (S - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) := by rfl
@[simp] lemma secondOrderGroupEst_zero {Z : Type*} (L : Z → ℝ) (z : Fin 0 → Z) :
    secondOrderGroupEst L 0 z = 0 := by rw [secondOrderGroupEst_def, ite_eq_left (by decide)]
@[simp] lemma secondOrderGroupEst_one {Z : Type*} (L : Z → ℝ) (z : Fin 1 → Z) :
    secondOrderGroupEst L 1 z = 0 := by rw [secondOrderGroupEst_def, ite_eq_left (by decide)]
lemma secondOrderGroupEst_eq_zero_of_le_one {Z : Type*} (L : Z → ℝ) {m : ℕ} (hm : m ≤ 1)
    (z : Fin m → Z) : secondOrderGroupEst L m z = 0 := by
  rw [secondOrderGroupEst_def, ite_eq_left hm]
lemma secondOrderGroupEst_eq_div {Z : Type*} (L : Z → ℝ) {m : ℕ} (hm : 2 ≤ m) (z : Fin m → Z) :
    secondOrderGroupEst L m z = ((∑ i : Fin m, L (z i)) * ((∑ i : Fin m, L (z i)) - 1)) /
      ((m : ℝ) * ((m : ℝ) - 1)) := by
  rw [secondOrderGroupEst_def, ite_eq_right (Nat.not_le.mpr hm)]
lemma secondOrderGroupEst_mem_Icc {Z : Type*} {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1)
    (m : ℕ) (z : Fin m → Z) : secondOrderGroupEst L m z ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hm : m ≤ 1
  · rw [secondOrderGroupEst_eq_zero_of_le_one L hm]; exact ⟨le_rfl, zero_le_one⟩
  · have hm2 : 2 ≤ m := Nat.lt_of_not_ge hm
    classical
    let A : Finset (Fin m) := Finset.univ.filter fun i ↦ L (z i) = 1
    have hcard_le : (A.card : ℝ) ≤ (m : ℝ) :=
      mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin m)
    have hm_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (m : ℝ) := mod_cast hm2; nlinarith
    rw [secondOrderGroupEst_eq_div L hm2, sum_eq_filter_card hL z]
    rcases Nat.eq_zero_or_pos A.card with hc0 | hc1
    · rw [hc0]; simp
    · have hc_ge : (1 : ℝ) ≤ (A.card : ℝ) := mod_cast hc1
      exact ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hm_pos.le,
        (div_le_one hm_pos).mpr (by nlinarith)⟩

/-- First-order weighted sum estimator `\widehat{F}_2(w)` (`def:estimator`). -/
noncomputable def firstOrderSumEst {G Z : Type*} [Fintype G] (w p₁ : G → ℝ) (L : Z → ℝ)
    (M : G → ℕ) (z : ∀ g : G, Fin (M g) → Z) : ℝ :=
  ∑ g : G, (w g / p₁ g) * firstOrderGroupEst L (M g) (z g)
lemma firstOrderSumEst_def {G Z : Type*} [Fintype G] (w p₁ : G → ℝ) (L : Z → ℝ) (M : G → ℕ)
    (z : ∀ g : G, Fin (M g) → Z) : firstOrderSumEst w p₁ L M z =
      ∑ g : G, (w g / p₁ g) * firstOrderGroupEst L (M g) (z g) := by rfl

/-- Second-order weighted sum estimator `\widehat{F}_1(w)` (`def:estimator`). -/
noncomputable def secondOrderSumEst {G Z : Type*} [Fintype G] (w p₂ : G → ℝ) (L : Z → ℝ)
    (M : G → ℕ) (z : ∀ g : G, Fin (M g) → Z) : ℝ :=
  ∑ g : G, (w g / p₂ g) * secondOrderGroupEst L (M g) (z g)
lemma secondOrderSumEst_def {G Z : Type*} [Fintype G] (w p₂ : G → ℝ) (L : Z → ℝ) (M : G → ℕ)
    (z : ∀ g : G, Fin (M g) → Z) : secondOrderSumEst w p₂ L M z =
      ∑ g : G, (w g / p₂ g) * secondOrderGroupEst L (M g) (z g) := by rfl

/-- Combined CVaR test statistic `\widehat{F}(w)` (`def:estimator`). -/
noncomputable def cvarTestEstimator {G Z : Type*} [Fintype G] (w p₁ p₂ : G → ℝ) (L : Z → ℝ)
    (M : G → ℕ) (z : ∀ g : G, Fin (M g) → Z) : ℝ :=
  secondOrderSumEst w p₂ L M z - (firstOrderSumEst w p₁ L M z) ^ 2
lemma cvarTestEstimator_def {G Z : Type*} [Fintype G] (w p₁ p₂ : G → ℝ) (L : Z → ℝ) (M : G → ℕ)
    (z : ∀ g : G, Fin (M g) → Z) : cvarTestEstimator w p₁ p₂ L M z =
      secondOrderSumEst w p₂ L M z - (firstOrderSumEst w p₁ L M z) ^ 2 := by rfl

end Estimators

section FixedSampleMoments

lemma iidProductPMF_toReal_apply {Z : Type*} (P : PMF Z) (m : ℕ) (ω : Fin m → Z) :
    (iidProductPMF P m ω).toReal = ∏ i : Fin m, (P (ω i)).toReal := by
  rw [iidProductPMF_apply, ENNReal.toReal_prod]

private lemma sum_powersetCard_prod_eq_choose {Z : Type*} {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) {m : ℕ} (ω : Fin m → Z) (r : ℕ) :
    (r.factorial : ℝ) * ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        ∏ i ∈ A, L (ω i) =
      (Nat.descFactorial (Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1).card r : ℝ) := by
  classical
  let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1
  have hprod : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      (∏ i ∈ A, L (ω i)) = if A ⊆ B then (1 : ℝ) else 0 := fun A _ ↦ by
    by_cases hsub : A ⊆ B
    · rw [ite_eq_left hsub]
      exact Finset.prod_eq_one fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2
    · rw [ite_eq_right hsub]; obtain ⟨i, hiA, hiB⟩ := Finset.not_subset.mp hsub
      exact Finset.prod_eq_zero hiA
        ((hL (ω i)).resolve_right fun h1 ↦ hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
  have hfilt : ((Finset.univ : Finset (Fin m)).powersetCard r).filter (· ⊆ B) =
      B.powersetCard r := by ext A; simp [Finset.mem_powersetCard, and_comm]
  rw [Finset.sum_congr rfl hprod, Finset.sum_boole, hfilt, Finset.card_powersetCard,
    ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]

private lemma cast_descFactorial_two (k : ℕ) :
    (Nat.descFactorial k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k <;> simp [Nat.descFactorial_succ]; ring
private lemma cast_descFactorial_three (k : ℕ) :
    (Nat.descFactorial k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  rcases k with _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
private lemma cast_descFactorial_four (k : ℕ) :
    (Nat.descFactorial k 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  rcases k with _ | _ | _ | k <;> simp [Nat.descFactorial_succ]; ring

variable {Z : Type*} [Fintype Z]

lemma iidProductPMF_expectation_prod (P : PMF Z) (m : ℕ) (f : Fin m → Z → ℝ) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * ∏ i : Fin m, f i (ω i) =
      ∏ i : Fin m, ∑ z : Z, (P z).toReal * f i z := by
  simp_rw [show ∀ ω : Fin m → Z, (iidProductPMF P m ω).toReal * ∏ i : Fin m, f i (ω i) =
    ∏ i : Fin m, ((P (ω i)).toReal * f i (ω i)) from fun ω ↦ by
      rw [iidProductPMF_toReal_apply, Finset.prod_mul_distrib]]
  exact (Fintype.prod_sum fun i z ↦ (P z).toReal * f i z).symm

lemma iidProductPMF_expectation_finset_prod (P : PMF Z) (m : ℕ) (s : Finset (Fin m))
    (h : Fin m → Z → ℝ) : ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * ∏ i ∈ s, h i (ω i) =
      ∏ i ∈ s, ∑ z : Z, (P z).toReal * h i z := by
  classical
  let f : Fin m → Z → ℝ := fun i z ↦ if i ∈ s then h i z else 1
  simp_rw [show ∀ ω : Fin m → Z, ∏ i ∈ s, h i (ω i) = ∏ i : Fin m, f i (ω i) from fun ω ↦ by
    rw [← Finset.univ_inter s, ← Finset.prod_ite_mem], iidProductPMF_expectation_prod,
    show ∀ i : Fin m, ∑ z : Z, (P z).toReal * f i z =
      if i ∈ s then ∑ z : Z, (P z).toReal * h i z else 1 from fun i ↦ by
        by_cases hi : i ∈ s <;> simp [f, hi, P.sum_toReal_eq_one],
    Finset.prod_ite_mem, Finset.univ_inter]

lemma iidProductPMF_expectation_coord (P : PMF Z) (m : ℕ) (i : Fin m) (L : Z → ℝ) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * L (ω i) = ∑ z : Z, (P z).toReal * L z := by
  simpa using iidProductPMF_expectation_finset_prod P m {i} (fun _ ↦ L)

lemma iidProductPMF_expectation_pair (P : PMF Z) (m : ℕ) {i j : Fin m} (hij : i ≠ j)
    (L₁ L₂ : Z → ℝ) : ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * (L₁ (ω i) * L₂ (ω j)) =
      (∑ z : Z, (P z).toReal * L₁ z) * (∑ z : Z, (P z).toReal * L₂ z) := by
  classical
  let h : Fin m → Z → ℝ := fun k z ↦ if k = i then L₁ z else L₂ z
  simp_rw [show ∀ ω : Fin m → Z, L₁ (ω i) * L₂ (ω j) =
    ∏ k ∈ ({i, j} : Finset (Fin m)), h k (ω k) from fun ω ↦ by
      rw [Finset.prod_pair hij]; simp [h, hij.symm],
    iidProductPMF_expectation_finset_prod, Finset.prod_pair hij]
  simp [h, hij.symm]

/-- Fixed-`m` conditional expectation of `firstOrderGroupEst` (`m ≥ 1`). -/
theorem expectation_firstOrderGroupEst_fixed (P : PMF Z) (L : Z → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * firstOrderGroupEst L m ω =
      ∑ z : Z, (P z).toReal * L z := by
  simp_rw [show ∀ ω : Fin m → Z, (iidProductPMF P m ω).toReal * firstOrderGroupEst L m ω =
    ∑ i : Fin m, ((iidProductPMF P m ω).toReal * L (ω i)) / (m : ℝ) from fun ω ↦ by
      rw [firstOrderGroupEst_eq_div L hm, mul_div_assoc', Finset.mul_sum, Finset.sum_div]]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_div, iidProductPMF_expectation_coord]
  simp [(Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]

/-- Fixed-`m` conditional variance bound for `firstOrderGroupEst` (`m ≥ 1`): `Var ≤ 1 / (4 m)`. -/
theorem variance_firstOrderGroupEst_fixed (P : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal *
        (firstOrderGroupEst L m ω - ∑ z : Z, (P z).toReal * L z) ^ 2 ≤ 1 / (4 * (m : ℝ)) := by
  have hinner : ∀ i : Fin m, (∑ ω : Fin m → Z, ∑ j : Fin m,
        (iidProductPMF P m ω).toReal * (L (ω i) * L (ω j))) =
      (∑ z : Z, (P z).toReal * L z ^ 2) +
        ((m : ℝ) - 1) * (∑ z : Z, (P z).toReal * L z) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : (∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * (L (ω i) * L (ω i))) =
        ∑ z : Z, (P z).toReal * L z ^ 2 := by
      simp_rw [← sq]; exact iidProductPMF_expectation_coord P m i (fun z ↦ L z ^ 2)
    have hoff : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
          ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * (L (ω i) * L (ω j)) =
        ((m : ℝ) - 1) * (∑ z : Z, (P z).toReal * L z) ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [iidProductPMF_expectation_pair P m (Finset.ne_of_mem_erase hj).symm L L, ← sq],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    rw [hdiag, hoff]
  have hexp_sq : ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * (firstOrderGroupEst L m ω) ^ 2 =
      ((∑ z : Z, (P z).toReal * L z ^ 2) +
        ((m : ℝ) - 1) * (∑ z : Z, (P z).toReal * L z) ^ 2) / (m : ℝ) := by
    rw [Finset.sum_congr rfl fun ω _ ↦ show
        (iidProductPMF P m ω).toReal * (firstOrderGroupEst L m ω) ^ 2 =
          (∑ i : Fin m, ∑ j : Fin m, (iidProductPMF P m ω).toReal * (L (ω i) * L (ω j))) /
            (m : ℝ) ^ 2 by
        rw [firstOrderGroupEst_eq_div L hm, div_pow, ← mul_div_assoc]; congr 1
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [Finset.mul_sum],
      ← Finset.sum_div, Finset.sum_comm]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]
  have heq : ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal *
      (firstOrderGroupEst L m ω - ∑ z : Z, (P z).toReal * L z) ^ 2 =
      ((∑ z : Z, (P z).toReal * L z ^ 2) - (∑ z : Z, (P z).toReal * L z) ^ 2) / (m : ℝ) := by
    rw [Finset.sum_congr rfl fun ω _ ↦ show (iidProductPMF P m ω).toReal *
        (firstOrderGroupEst L m ω - ∑ z, (P z).toReal * L z) ^ 2 =
        (iidProductPMF P m ω).toReal * (firstOrderGroupEst L m ω) ^ 2 -
          (2 * ∑ z, (P z).toReal * L z) *
            ((iidProductPMF P m ω).toReal * firstOrderGroupEst L m ω) +
          (∑ z, (P z).toReal * L z) ^ 2 * (iidProductPMF P m ω).toReal by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (iidProductPMF P m).sum_toReal_eq_one, expectation_firstOrderGroupEst_fixed P L hm, hexp_sq]
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]; ring
  rw [heq]; let E₁ : ℝ := ∑ z : Z, (P z).toReal * L z
  have hE2_le : (∑ z : Z, (P z).toReal * L z ^ 2) ≤ E₁ := Finset.sum_le_sum fun z _ ↦
    mul_le_mul_of_nonneg_left (by nlinarith [(hL z).1, (hL z).2]) ENNReal.toReal_nonneg
  have hquad : E₁ - E₁ ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * E₁ - 1)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact ((div_le_div_of_nonneg_right (by linarith) hm_pos.le).trans
    (div_le_div_of_nonneg_right hquad hm_pos.le)).trans_eq (by ring)

private lemma expectation_descFactorial_card (P : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) (m r : ℕ) : ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal *
        (Nat.descFactorial (Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1).card r : ℝ) =
      (Nat.descFactorial m r : ℝ) * (∑ z : Z, (P z).toReal * L z) ^ r := by
  rw [Finset.sum_congr rfl fun ω _ ↦ show (iidProductPMF P m ω).toReal *
        (Nat.descFactorial (Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1).card r : ℝ) =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (r.factorial : ℝ) * ((iidProductPMF P m ω).toReal * ∏ i ∈ A, L (ω i)) by
      rw [← sum_powersetCard_prod_eq_choose hL ω r, mul_left_comm, Finset.mul_sum,
        Finset.mul_sum],
    Finset.sum_comm, Finset.sum_congr rfl fun A hAm ↦ show
      (∑ ω : Fin m → Z, (r.factorial : ℝ) * ((iidProductPMF P m ω).toReal * ∏ i ∈ A, L (ω i))) =
        (r.factorial : ℝ) * (∑ z : Z, (P z).toReal * L z) ^ r by
      rw [← Finset.mul_sum, iidProductPMF_expectation_finset_prod, Finset.prod_const,
        (Finset.mem_powersetCard.mp hAm).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_comm (m.choose r : ℝ), ← Nat.cast_mul,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- Fixed-`m` conditional expectation of `secondOrderGroupEst` (`lem::apx_avg-second-order`,
`m ≥ 2`). -/
theorem expectation_secondOrderGroupEst_fixed (P : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) {m : ℕ} (hm : 2 ≤ m) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * secondOrderGroupEst L m ω =
      (∑ z : Z, (P z).toReal * L z) ^ 2 := by
  rw [Finset.sum_congr rfl fun ω _ ↦ show
      (iidProductPMF P m ω).toReal * secondOrderGroupEst L m ω =
      ((iidProductPMF P m ω).toReal *
        (Nat.descFactorial (Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1).card 2 : ℝ)) /
        ((m : ℝ) * ((m : ℝ) - 1)) by
      rw [secondOrderGroupEst_eq_div L hm, sum_eq_filter_card hL ω, cast_descFactorial_two]; ring,
    ← Finset.sum_div, expectation_descFactorial_card P hL m 2, cast_descFactorial_two]
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (m : ℝ) := mod_cast hm; linarith
  field_simp [(Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0), hm1_ne]

private lemma expectation_mem_Icc (P : PMF Z) {L : Z → ℝ} (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) :
    (∑ z : Z, (P z).toReal * L z) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hL z).1,
    (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hL z).2
      ENNReal.toReal_nonneg).trans_eq (by simp [P.sum_toReal_eq_one])⟩

private lemma variance_secondOrderGroupEst_fixed_le_ratio (P : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) {m : ℕ} (hm : 2 ≤ m) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal *
        (secondOrderGroupEst L m ω - (∑ z : Z, (P z).toReal * L z) ^ 2) ^ 2 ≤
      ((m : ℝ) - 3 / 2) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have hexp_sq : ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal * (secondOrderGroupEst L m ω) ^ 2 =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * (∑ z, (P z).toReal * L z) ^ 4 +
        4 * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (∑ z, (P z).toReal * L z) ^ 3) +
        2 * ((m : ℝ) * ((m : ℝ) - 1) * (∑ z, (P z).toReal * L z) ^ 2)) /
        ((m : ℝ) * ((m : ℝ) - 1)) ^ 2 := by
    rw [Finset.sum_congr rfl fun ω _ ↦ show
        (iidProductPMF P m ω).toReal * (secondOrderGroupEst L m ω) ^ 2 =
          ((iidProductPMF P m ω).toReal *
              (Nat.descFactorial (Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1).card 4 : ℝ) +
            4 * ((iidProductPMF P m ω).toReal *
              (Nat.descFactorial (Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1).card 3 : ℝ)) +
            2 * ((iidProductPMF P m ω).toReal *
              (Nat.descFactorial (Finset.univ.filter fun i : Fin m ↦ L (ω i) = 1).card 2 : ℝ))) /
            ((m : ℝ) * ((m : ℝ) - 1)) ^ 2 by
        rw [secondOrderGroupEst_eq_div L hm, div_pow, ← mul_div_assoc, sum_eq_filter_card hL ω,
          cast_descFactorial_four, cast_descFactorial_three, cast_descFactorial_two]
        congr 1; ring,
      ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, expectation_descFactorial_card P hL m 4,
      expectation_descFactorial_card P hL m 3, expectation_descFactorial_card P hL m 2,
      cast_descFactorial_four, cast_descFactorial_three, cast_descFactorial_two]
  let E₁ : ℝ := ∑ z : Z, (P z).toReal * L z
  have heq : ∑ ω : Fin m → Z,
      (iidProductPMF P m ω).toReal * (secondOrderGroupEst L m ω - E₁ ^ 2) ^ 2 =
      (4 * ((m : ℝ) - 2) * E₁ ^ 3 * (1 - E₁) + 2 * E₁ ^ 2 * (1 - E₁ ^ 2)) /
        ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [Finset.sum_congr rfl fun ω _ ↦ show (iidProductPMF P m ω).toReal *
        (secondOrderGroupEst L m ω - E₁ ^ 2) ^ 2 =
        (iidProductPMF P m ω).toReal * (secondOrderGroupEst L m ω) ^ 2 -
          (2 * E₁ ^ 2) * ((iidProductPMF P m ω).toReal * secondOrderGroupEst L m ω) +
          E₁ ^ 4 * (iidProductPMF P m ω).toReal by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (iidProductPMF P m).sum_toReal_eq_one, expectation_secondOrderGroupEst_fixed P hL hm,
      hexp_sq]
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (m : ℝ) := mod_cast hm; linarith
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0), hm1_ne]; ring
  rw [heq]
  obtain ⟨h0, h1⟩ := expectation_mem_Icc P (L := L) fun z ↦ by
    rcases hL z with h | h <;> rw [h] <;> norm_num
  have hsq : E₁ ^ 2 ≤ 1 := by nlinarith
  have h14 : E₁ * (1 - E₁) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * E₁ - 1)]
  have hE3 : E₁ ^ 3 * (1 - E₁) ≤ 1 / 4 := by
    calc E₁ ^ 3 * (1 - E₁) = E₁ ^ 2 * (E₁ * (1 - E₁)) := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hsq h14 (mul_nonneg h0 (sub_nonneg.mpr h1)) zero_le_one
      _ = 1 / 4 := one_mul _
  have hE2 : E₁ ^ 2 * (1 - E₁ ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * E₁ ^ 2 - 1)]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := mod_cast hm
  exact div_le_div_of_nonneg_right (by nlinarith) (by nlinarith)

/-- Sharper fixed-`m` variance bound for `secondOrderGroupEst` (`m ≥ 2`): `Var ≤ 1 / m`. -/
theorem variance_secondOrderGroupEst_fixed_le_inv (P : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) {m : ℕ} (hm : 2 ≤ m) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal *
        (secondOrderGroupEst L m ω - (∑ z : Z, (P z).toReal * L z) ^ 2) ^ 2 ≤ 1 / (m : ℝ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := mod_cast hm
  calc _ ≤ ((m : ℝ) - 3 / 2) / ((m : ℝ) * ((m : ℝ) - 1)) :=
        variance_secondOrderGroupEst_fixed_le_ratio P hL hm
    _ ≤ ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) :=
        div_le_div_of_nonneg_right (by linarith) (by nlinarith)
    _ = 1 / (m : ℝ) := by
        field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ) - 1 ≠ 0 by linarith]

/-- Fixed-`m` variance bound for `secondOrderGroupEst` (`m ≥ 2`): `Var ≤ 2 / m`. -/
theorem variance_secondOrderGroupEst_fixed (P : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) {m : ℕ} (hm : 2 ≤ m) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal *
        (secondOrderGroupEst L m ω - (∑ z : Z, (P z).toReal * L z) ^ 2) ^ 2 ≤ 2 / (m : ℝ) :=
  (variance_secondOrderGroupEst_fixed_le_inv P hL hm).trans
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg m))

/-- Uniform fixed-`m` variance bound for `secondOrderGroupEst` (`m ≥ 2`): `Var ≤ 1 / 4`. -/
theorem variance_secondOrderGroupEst_fixed_le_quarter (P : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) {m : ℕ} (hm : 2 ≤ m) :
    ∑ ω : Fin m → Z, (iidProductPMF P m ω).toReal *
        (secondOrderGroupEst L m ω - (∑ z : Z, (P z).toReal * L z) ^ 2) ^ 2 ≤ 1 / 4 := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := mod_cast hm
  have hquad : 4 * ((m : ℝ) - 3 / 2) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    rcases Nat.eq_or_lt_of_le hm with rfl | hm3
    · norm_num
    · have : (3 : ℝ) ≤ (m : ℝ) := mod_cast hm3; nlinarith
  exact (variance_secondOrderGroupEst_fixed_le_ratio P hL hm).trans
    (by rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; linarith)

end FixedSampleMoments

section GroupSamplePMFMoments

/-- Joint PMF of `(M_g, z₁, …, z_{M_g})` with `M_g ~ Q` and `z | M_g = m ~ P_g^m`. -/
noncomputable def groupSamplePMF {Z : Type*} (Q : PMF ℕ) (P_g : PMF Z) :
    PMF (Σ m : ℕ, Fin m → Z) := Q.bind fun m ↦ (iidProductPMF P_g m).map fun z ↦ ⟨m, z⟩
lemma groupSamplePMF_def {Z : Type*} (Q : PMF ℕ) (P_g : PMF Z) :
    groupSamplePMF Q P_g = Q.bind fun m ↦ (iidProductPMF P_g m).map fun z ↦ ⟨m, z⟩ := by rfl
lemma groupSamplePMF_apply {Z : Type*} (Q : PMF ℕ) (P_g : PMF Z) (m : ℕ) (z : Fin m → Z) :
    groupSamplePMF Q P_g ⟨m, z⟩ = Q m * iidProductPMF P_g m z := by
  classical
  rw [groupSamplePMF_def, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'; simp [show (⟨m, z⟩ : Σ k, Fin k → Z) ≠ ⟨m, z'⟩ from
        fun h ↦ hz' (by simpa using h.symm)]
  · intro k hk; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ ?_, mul_zero]
    simp [show (⟨m, z⟩ : Σ n, Fin n → Z) ≠ ⟨k, z'⟩ from fun h ↦ hk (congrArg Sigma.fst h).symm]
lemma groupSamplePMF_toReal_apply {Z : Type*} (Q : PMF ℕ) (P_g : PMF Z) (m : ℕ) (z : Fin m → Z) :
    (groupSamplePMF Q P_g ⟨m, z⟩).toReal = (Q m).toReal * (iidProductPMF P_g m z).toReal := by
  rw [groupSamplePMF_apply, ENNReal.toReal_mul]

lemma pmf_summable_toReal {α : Type*} (p : PMF α) : Summable fun x ↦ (p x).toReal :=
  ENNReal.summable_toReal (p.tsum_coe ▸ ENNReal.one_ne_top)

lemma pmf_tsum_toReal_eq_one {α : Type*} (p : PMF α) : ∑' x : α, (p x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (PMF.apply_ne_top p), p.tsum_coe, ENNReal.toReal_one]

lemma summable_pmf_toReal_mul {α : Type*} (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : Summable fun x ↦ (p x).toReal * f x :=
  ((pmf_summable_toReal p).mul_left C).of_norm_bounded fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg

lemma tsum_groupSamplePMF_mul {Z : Type*} [Fintype Z] (Q : PMF ℕ) (P_g : PMF Z)
    (f : (Σ m : ℕ, Fin m → Z) → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF Q P_g x).toReal * f x =
      ∑' m : ℕ, (Q m).toReal * ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * f ⟨m, z⟩ := by
  have hsum := summable_pmf_toReal_mul (groupSamplePMF Q P_g) hf
  rw [hsum.tsum_sigma' fun m ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [groupSamplePMF_toReal_apply, mul_assoc]

private lemma tsum_ite_ge_toReal_eq (Q : PMF ℕ) (k₀ : ℕ) :
    (∑' m : ℕ, if k₀ ≤ m then (Q m).toReal else 0) =
      1 - ∑ m ∈ Finset.range k₀, (Q m).toReal := by
  have hQ := pmf_summable_toReal Q
  have hge : Summable fun m : ℕ ↦ if k₀ ≤ m then (Q m).toReal else 0 :=
    .of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hQ
  have hlt : Summable fun m : ℕ ↦ if m < k₀ then (Q m).toReal else 0 :=
    .of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hQ
  have hadd : (∑' m : ℕ, if k₀ ≤ m then (Q m).toReal else 0) +
      (∑' m : ℕ, if m < k₀ then (Q m).toReal else 0) = 1 := by
    rw [← hge.tsum_add hlt, tsum_congr fun m ↦ by
      by_cases hm : k₀ ≤ m
      · rw [ite_eq_left hm, ite_eq_right (Nat.not_lt.mpr hm), add_zero]
      · rw [ite_eq_right hm, ite_eq_left (Nat.lt_of_not_ge hm), zero_add],
      pmf_tsum_toReal_eq_one Q]
  have hfin : (∑' m : ℕ, if m < k₀ then (Q m).toReal else 0) =
      ∑ m ∈ Finset.range k₀, (Q m).toReal := by
    rw [tsum_eq_sum (s := Finset.range k₀) fun m hm ↦ ite_eq_right (by simpa using hm)]
    exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.mp hm)
  linarith

private lemma tsum_ite_ge_one_toReal_eq (Q : PMF ℕ) :
    (∑' m : ℕ, if 1 ≤ m then (Q m).toReal else 0) = 1 - (Q 0).toReal := by
  simpa using tsum_ite_ge_toReal_eq Q 1

private lemma tsum_ite_ge_two_toReal_eq (Q : PMF ℕ) :
    (∑' m : ℕ, if 2 ≤ m then (Q m).toReal else 0) = 1 - (Q 0).toReal - (Q 1).toReal := by
  rw [tsum_ite_ge_toReal_eq Q 2, Finset.sum_range_succ, Finset.sum_range_one]; ring

variable {Z : Type*} [Fintype Z]

private lemma avg_groupSamplePMF_eq (Q : PMF ℕ) (P_g : PMF Z) (f : (m : ℕ) → (Fin m → Z) → ℝ)
    {C : ℝ} (hf_bd : ∀ m z, |f m z| ≤ C) (k₀ : ℕ) (c : ℝ)
    (hf0 : ∀ m < k₀, ∀ z, f m z = 0)
    (hfc : ∀ m, k₀ ≤ m → ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * f m z = c) :
    ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF Q P_g x).toReal * f x.1 x.2 =
      c * (∑' m : ℕ, if k₀ ≤ m then (Q m).toReal else 0) := by
  rw [tsum_groupSamplePMF_mul Q P_g (fun x ↦ f x.1 x.2) (fun x ↦ hf_bd x.1 x.2),
    tsum_congr fun m ↦ show
      (Q m).toReal * ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * f m z =
        c * (if k₀ ≤ m then (Q m).toReal else 0) by
      by_cases hm : k₀ ≤ m
      · rw [hfc m hm, ite_eq_left hm, mul_comm]
      · simp_rw [hf0 m (Nat.lt_of_not_ge hm), mul_zero, Finset.sum_const_zero, ite_eq_right hm,
          mul_zero],
    tsum_mul_left]

private lemma var_groupSamplePMF_quarter_le (Q : PMF ℕ) (P_g : PMF Z)
    (f : (m : ℕ) → (Fin m → Z) → ℝ) (hf_bd : ∀ m z, f m z ∈ Set.Icc (0 : ℝ) 1)
    (k₀ : ℕ) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hf0 : ∀ m < k₀, ∀ z, f m z = 0)
    (hfc : ∀ m, k₀ ≤ m → ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * f m z = c)
    (hfv : ∀ m, k₀ ≤ m →
      ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * (f m z - c) ^ 2 ≤ 1 / 4) :
    let p : ℝ := ∑' m : ℕ, if k₀ ≤ m then (Q m).toReal else 0
    ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF Q P_g x).toReal * (f x.1 x.2 - c * p) ^ 2 ≤
      (5 / 4 : ℝ) * p := by
  dsimp only; set p : ℝ := ∑' m : ℕ, if k₀ ≤ m then (Q m).toReal else 0
  have hQ := pmf_summable_toReal Q
  have hge : Summable fun m : ℕ ↦ if k₀ ≤ m then (Q m).toReal else 0 :=
    .of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hQ
  have hp_nn : 0 ≤ p := tsum_nonneg fun m ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hp_le : p ≤ 1 := hge.tsum_le_tsum (fun m ↦ by
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hQ |>.trans_eq
    (pmf_tsum_toReal_eq_one Q)
  have hbd : ∀ x : Σ m : ℕ, Fin m → Z, |(f x.1 x.2 - c * p) ^ 2| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hfI := hf_bd x.1 x.2
    have hcp1 : c * p ≤ 1 := (mul_le_mul_of_nonneg_left hp_le hc.1).trans_eq (mul_one c) |>.trans
      hc.2
    have hcp0 : 0 ≤ c * p := mul_nonneg hc.1 hp_nn
    nlinarith [hfI.1, hfI.2]
  rw [tsum_groupSamplePMF_mul Q P_g (fun x ↦ (f x.1 x.2 - c * p) ^ 2) hbd]
  have hinner : ∀ m : ℕ,
      (Q m).toReal * ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * (f m z - c * p) ^ 2 ≤
        (if k₀ ≤ m then (Q m).toReal * (1 / 4 : ℝ) else 0) +
          (Q m).toReal * (if k₀ ≤ m then (c * (1 - p)) ^ 2 else (c * p) ^ 2) := fun m ↦ by
    by_cases hm : k₀ ≤ m
    · rw [ite_eq_left hm, ite_eq_left hm, show
        ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * (f m z - c * p) ^ 2 =
          (∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * (f m z - c) ^ 2) +
            (c * (1 - p)) ^ 2 by
        rw [Finset.sum_congr rfl fun z _ ↦ show (iidProductPMF P_g m z).toReal *
            (f m z - c * p) ^ 2 = (iidProductPMF P_g m z).toReal * (f m z - c) ^ 2 +
              (2 * (c - c * p)) * ((iidProductPMF P_g m z).toReal * f m z -
                c * (iidProductPMF P_g m z).toReal) +
              (c - c * p) ^ 2 * (iidProductPMF P_g m z).toReal by ring,
          Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (iidProductPMF P_g m).sum_toReal_eq_one, hfc m hm]; ring, mul_add]
      linarith [mul_le_mul_of_nonneg_left (hfv m hm) (ENNReal.toReal_nonneg (a := Q m))]
    · rw [ite_eq_right hm, ite_eq_right hm, zero_add]
      simp_rw [hf0 m (Nat.lt_of_not_ge hm), zero_sub, neg_sq, ← Finset.sum_mul,
        (iidProductPMF P_g m).sum_toReal_eq_one, one_mul, le_rfl]
  have hL_sum : Summable fun m : ℕ ↦
      (Q m).toReal * ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * (f m z - c * p) ^ 2 :=
    (hQ.mul_left 1).of_nonneg_of_le
      (fun m ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))
      fun m ↦ by
        rw [one_mul]; refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
        calc ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * (f m z - c * p) ^ 2
            ≤ ∑ z : Fin m → Z, (iidProductPMF P_g m z).toReal * 1 := Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (hbd ⟨m, z⟩)) ENNReal.toReal_nonneg
          _ = 1 := by simp_rw [mul_one]; exact (iidProductPMF P_g m).sum_toReal_eq_one
  have hR1 : Summable fun m : ℕ ↦ if k₀ ≤ m then (Q m).toReal * (1 / 4 : ℝ) else 0 := by
    convert hge.mul_left (1 / 4 : ℝ) using 1; ext m; split_ifs <;> ring
  have hR2 : Summable fun m : ℕ ↦
      (Q m).toReal * (if k₀ ≤ m then (c * (1 - p)) ^ 2 else (c * p) ^ 2) :=
    (hQ.mul_left ((c * p) ^ 2)).add ((hge.mul_left ((c * (1 - p)) ^ 2 - (c * p) ^ 2)))
      |>.congr fun m ↦ by by_cases hm : k₀ ≤ m <;> simp [hm] <;> ring
  have htsum_le := hL_sum.tsum_le_tsum hinner (hR1.add hR2)
  rw [hR1.tsum_add hR2] at htsum_le
  have ht1 : (∑' m : ℕ, if k₀ ≤ m then (Q m).toReal * (1 / 4 : ℝ) else 0) = p / 4 := by
    rw [tsum_congr fun m ↦ show (if k₀ ≤ m then (Q m).toReal * (1 / 4 : ℝ) else 0) =
        (1 / 4 : ℝ) * (if k₀ ≤ m then (Q m).toReal else 0) by split_ifs <;> ring,
      tsum_mul_left]; dsimp [p]; ring
  have ht2 : (∑' m : ℕ, (Q m).toReal * (if k₀ ≤ m then (c * (1 - p)) ^ 2 else (c * p) ^ 2)) =
      c ^ 2 * p * (1 - p) := by
    rw [tsum_congr fun m ↦ show (Q m).toReal * (if k₀ ≤ m then (c * (1 - p)) ^ 2 else (c * p) ^ 2) =
        (c * p) ^ 2 * (Q m).toReal +
          ((c * (1 - p)) ^ 2 - (c * p) ^ 2) * (if k₀ ≤ m then (Q m).toReal else 0) by
        by_cases hm : k₀ ≤ m <;> simp [hm] <;> ring,
      (hQ.mul_left _).tsum_add (hge.mul_left _), tsum_mul_left, tsum_mul_left,
      pmf_tsum_toReal_eq_one Q]
    change (c * p) ^ 2 * 1 + ((c * (1 - p)) ^ 2 - (c * p) ^ 2) * p = _; ring
  have hcsq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have h2 : c ^ 2 * p * (1 - p) ≤ p := by nlinarith [mul_nonneg hp_nn (sub_nonneg.mpr hp_le)]
  linarith

/-- **Lemma 4 (`lem::apx_avg-first-order`)**: `𝔼[firstOrderGroupEst] = E_g * P(M_g ≥ 1)`. -/
theorem avg_firstOrderGroupEst (Q : PMF ℕ) (P_g : PMF Z) (L : Z → ℝ) :
    ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF Q P_g x).toReal * firstOrderGroupEst L x.1 x.2 =
      (∑ z : Z, (P_g z).toReal * L z) * (1 - (Q 0).toReal) := by
  have hL_bd : ∀ m (z : Fin m → Z), |firstOrderGroupEst L m z| ≤ ∑ w : Z, |L w| := fun m z ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [firstOrderGroupEst_zero, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · have hm_abs : |(m : ℝ)| = m := abs_of_nonneg (Nat.cast_nonneg m)
      rw [firstOrderGroupEst_eq_div L hm, abs_div, hm_abs,
        div_le_iff₀ (Nat.cast_pos.mpr hm)]
      calc |∑ i : Fin m, L (z i)| ≤ ∑ i : Fin m, |L (z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, ∑ w : Z, |L w| := Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (f := fun w ↦ |L w|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ (z i))
        _ = (∑ w : Z, |L w|) * (m : ℝ) := by simp [mul_comm]
  rw [← tsum_ite_ge_one_toReal_eq Q]
  exact avg_groupSamplePMF_eq Q P_g (firstOrderGroupEst L) hL_bd 1 _
    (fun m hm z ↦ by rw [firstOrderGroupEst_def, ite_eq_left (by omega)])
    (fun m hm ↦ expectation_firstOrderGroupEst_fixed P_g L hm)

/-- **Lemma 5 (`lem::apx_var-first-order`)**: `Var[firstOrderGroupEst] ≤ (5 / 4) * P(M_g ≥ 1)`. -/
theorem var_firstOrderGroupEst (Q : PMF ℕ) (P_g : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) :
    let E₁ : ℝ := ∑ z : Z, (P_g z).toReal * L z; let p₁ : ℝ := 1 - (Q 0).toReal
    ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF Q P_g x).toReal *
        (firstOrderGroupEst L x.1 x.2 - E₁ * p₁) ^ 2 ≤ (5 / 4 : ℝ) * p₁ := by
  have hb := var_groupSamplePMF_quarter_le Q P_g (firstOrderGroupEst L)
    (fun m z ↦ firstOrderGroupEst_mem_Icc hL m z) 1 _
    (expectation_mem_Icc P_g hL)
    (fun m hm z ↦ by rw [firstOrderGroupEst_def, ite_eq_left (by omega)])
    (fun m hm ↦ expectation_firstOrderGroupEst_fixed P_g L hm)
    fun m hm ↦ (variance_firstOrderGroupEst_fixed P_g hL hm).trans (by
      have : (1 : ℝ) ≤ m := mod_cast hm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  rwa [tsum_ite_ge_one_toReal_eq Q] at hb

/-- **Lemma 6 (`lem::apx_avg-second-order`)**: `𝔼[secondOrderGroupEst] = E_g^2 * P(M_g ≥ 2)`. -/
theorem avg_secondOrderGroupEst (Q : PMF ℕ) (P_g : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) :
    ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF Q P_g x).toReal * secondOrderGroupEst L x.1 x.2 =
      (∑ z : Z, (P_g z).toReal * L z) ^ 2 * (1 - (Q 0).toReal - (Q 1).toReal) := by
  rw [← tsum_ite_ge_two_toReal_eq Q]
  exact avg_groupSamplePMF_eq Q P_g (secondOrderGroupEst L)
    (fun m z ↦ by
      have hm := secondOrderGroupEst_mem_Icc hL m z
      rw [abs_of_nonneg hm.1]; exact hm.2)
    2 _ (fun m hm z ↦ secondOrderGroupEst_eq_zero_of_le_one L (by omega) z)
    (fun m hm ↦ expectation_secondOrderGroupEst_fixed P_g hL hm)

/-- **Lemma 7 (`lem::apx_var-second-order`)**:
`Var[secondOrderGroupEst] ≤ (5 / 4) * P(M_g ≥ 2)`. -/
theorem var_secondOrderGroupEst (Q : PMF ℕ) (P_g : PMF Z) {L : Z → ℝ}
    (hL : ∀ z, L z = 0 ∨ L z = 1) :
    let E₁ : ℝ := ∑ z : Z, (P_g z).toReal * L z; let p₂ : ℝ := 1 - (Q 0).toReal - (Q 1).toReal
    ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF Q P_g x).toReal *
        (secondOrderGroupEst L x.1 x.2 - E₁ ^ 2 * p₂) ^ 2 ≤ (5 / 4 : ℝ) * p₂ := by
  have hE1 := expectation_mem_Icc P_g (L := L) fun z ↦ by
    rcases hL z with h | h <;> rw [h] <;> norm_num
  have hb := var_groupSamplePMF_quarter_le Q P_g (secondOrderGroupEst L)
    (fun m z ↦ secondOrderGroupEst_mem_Icc hL m z) 2 _
    ⟨sq_nonneg _, by nlinarith [hE1.1, hE1.2]⟩
    (fun m hm z ↦ secondOrderGroupEst_eq_zero_of_le_one L (by omega) z)
    (fun m hm ↦ expectation_secondOrderGroupEst_fixed P_g hL hm)
    (fun m hm ↦ variance_secondOrderGroupEst_fixed_le_quarter P_g hL hm)
  rwa [tsum_ite_ge_two_toReal_eq Q] at hb

end GroupSamplePMFMoments

section AppendixCWeightAndCVaRBounds

private lemma binomial_subset_sum_le_one {n : ℕ} {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {s : Finset ℕ} (hs : s ⊆ Finset.range (n + 1)) :
    ∑ k ∈ s, (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) ≤ 1 := by
  let f : ℕ → ℝ := fun k ↦ v ^ k * (1 - v) ^ (n - k) * (n.choose k : ℝ)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hs fun k _ _ ↦
    mul_nonneg (mul_nonneg (pow_nonneg hv0 k) (pow_nonneg (sub_nonneg.mpr hv1) (n - k)))
      (Nat.cast_nonneg _)
  have h1 : ∑ k ∈ Finset.range (n + 1), f k = 1 := by dsimp [f]; rw [← add_pow]; simp
  rw [Finset.sum_congr rfl fun k _ ↦ show (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) = f k by
    dsimp [f]; ring]; linarith

private lemma binomial_sum_zero_one_le_one {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) : (1 - v) ^ n + (n : ℝ) * v * (1 - v) ^ (n - 1) ≤ 1 := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := binomial_subset_sum_le_one hv0 hv1 hsub
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
  simpa [Nat.choose_one_right, mul_assoc] using hle

lemma one_sub_inv_nat_pow_ge_exp_neg_one {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-1) ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := mod_cast (by omega : 1 < n)
  have hpos_sub : 0 < (n : ℝ) - 1 := sub_pos.mpr hn1
  have hpos_base : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact hn1
  have hexp_base : (1 - 1 / (n : ℝ))⁻¹ ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
    rw [show (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) by
      field_simp [hpos_base.ne', hpos_sub.ne']; ring]
    linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hpos_base.le) hexp_base (n - 1)
  rw [inv_pow, ← Real.exp_nat_mul, show (n - 1 : ℕ) * (1 / ((n : ℝ) - 1)) = 1 by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_one_div_cancel hpos_sub.ne']] at hpow
  rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (pow_pos hpos_base (n - 1)) hpow

private lemma one_sub_pow_ge_exp_neg_one {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hnv : (n : ℝ) * v ≤ 1) :
    Real.exp (-1) ≤ (1 - v) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n)
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
  exact (one_sub_inv_nat_pow_ge_exp_neg_one hn).trans
    (pow_le_pow_left₀ hbase_nn (by linarith [(le_div_iff₀' hn_pos).mpr hnv]) (n - 1))

/-- **Lemma 3 (`lem:apx_weight_bounds`, part 1)**: for `n ≥ 2`, `0 ≤ v`, `n * v ≤ 1`,
`n * v / e ≤ 1 - (1 - v)^n`. -/
theorem binomial_ge_one_lower_bound {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv0 : 0 ≤ v)
    (hnv : (n : ℝ) * v ≤ 1) : (n : ℝ) * v / Real.exp 1 ≤ 1 - (1 - v) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n)
  have hv1 : v ≤ 1 := by have : (1 : ℝ) ≤ (n : ℝ) := mod_cast (by omega : 1 ≤ n); nlinarith
  have hbin := binomial_sum_zero_one_le_one (n := n) (by omega) hv0 hv1
  have hmul :=
    mul_le_mul_of_nonneg_left (one_sub_pow_ge_exp_neg_one hn hnv) (mul_nonneg hn_pos.le hv0)
  rw [Real.exp_neg, ← div_eq_mul_inv] at hmul; linarith

/-- **Lemma 3 (`lem:apx_weight_bounds`, part 2)**: for `n ≥ 2`, `0 ≤ v`, `n * v ≤ 1`,
`n^2 * v^2 / (4 e) ≤ 1 - (1 - v)^n - n * v * (1 - v)^(n - 1)`. -/
theorem binomial_ge_two_lower_bound {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv0 : 0 ≤ v)
    (hnv : (n : ℝ) * v ≤ 1) : (n : ℝ) ^ 2 * v ^ 2 / (4 * Real.exp 1) ≤
      1 - (1 - v) ^ n - (n : ℝ) * v * (1 - v) ^ (n - 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hv1 : v ≤ 1 := by nlinarith
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hbin : (1 - v) ^ n + (n : ℝ) * v * (1 - v) ^ (n - 1) +
      (n.choose 2 : ℝ) * v ^ 2 * (1 - v) ^ (n - 2) ≤ 1 := by
    have hle := binomial_subset_sum_le_one hv0 hv1 hsub
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at hle
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul,
      Nat.choose_one_right, pow_one] at hle; linarith
  have hchoose : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    have h2 : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by rw [Nat.choose_two_right, Nat.mul_div_cancel']; exact
        (Nat.even_mul_pred_self n).two_dvd : 2 * n.choose 2 = n * (n - 1))
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2; nlinarith
  have hpow_ge : (1 - v) ^ (n - 1) ≤ (1 - v) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hv1) (n - 2)) (by linarith)
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hchoose (sq_nonneg v))
    ((one_sub_pow_ge_exp_neg_one hn hnv).trans hpow_ge) (Real.exp_pos (-1)).le
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg v))
  rw [Real.exp_neg] at hmul
  linarith [show (n : ℝ) ^ 2 * v ^ 2 / (4 * Real.exp 1) =
    (n : ℝ) ^ 2 / 4 * v ^ 2 * (Real.exp 1)⁻¹ by ring]

lemma weightedSampleDist_ge_one_lower_bound {G : Type*} [Fintype G] {n : ℕ} (hn : 2 ≤ n)
    {v : G → ℝ} (hv : IsProbDist v) {g : G} (hnv : (n : ℝ) * v g ≤ 1) :
    (n : ℝ) * v g / Real.exp 1 ≤ (weightedSampleDist n v hv g).real {k : ℕ | 1 ≤ k} :=
  (weightedSampleDist_real_ge_one n v hv g).symm ▸
    binomial_ge_one_lower_bound hn (hv.nonneg g) hnv

lemma weightedSampleDist_ge_two_lower_bound {G : Type*} [Fintype G] {n : ℕ} (hn : 2 ≤ n)
    {v : G → ℝ} (hv : IsProbDist v) {g : G} (hnv : (n : ℝ) * v g ≤ 1) :
    (n : ℝ) ^ 2 * (v g) ^ 2 / (4 * Real.exp 1) ≤
      (weightedSampleDist n v hv g).real {k : ℕ | 2 ≤ k} :=
  (weightedSampleDist_real_ge_two n v hv g).symm ▸
    binomial_ge_two_lower_bound hn (hv.nonneg g) hnv

/-- Inverse `(k + 1)⁻¹` expectation bound for `Bin(n, v)`: `𝔼[(M + 1)⁻¹] ≤ 1 / (n v)`. -/
theorem binomial_inv_add_one_expectation_le {n : ℕ} (hn : 0 < n) {v : ℝ} (hv0 : 0 < v)
    (hv1 : v ≤ 1) : ∑ k ∈ Finset.Iic n,
      (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) * v) := by
  have hnv_pos : 0 < ((n : ℝ) + 1) * v := by positivity
  have hterm : ∀ k ∈ Finset.Iic n, (((n : ℝ) + 1) * v) *
        ((n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) / ((k : ℝ) + 1)) =
      ((n + 1).choose (k + 1) : ℝ) * v ^ (k + 1) * (1 - v) ^ ((n + 1) - (k + 1)) := fun k _ ↦ by
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hch : ((n : ℝ) + 1) * (n.choose k : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := mod_cast Nat.add_one_mul_choose_eq n k
    rw [Nat.succ_sub_succ n k, pow_succ,
      show (((n : ℝ) + 1) * v) * ((n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) / ((k : ℝ) + 1)) =
        (((n : ℝ) + 1) * (n.choose k : ℝ)) / ((k : ℝ) + 1) * (v ^ k * v * (1 - v) ^ (n - k)) by
        ring, hch, mul_div_cancel_right₀ _ hk_ne]; ring
  have hbin : (∑ j ∈ Finset.range (n + 2),
        ((n + 1).choose j : ℝ) * v ^ j * (1 - v) ^ ((n + 1) - j)) = 1 := by
    rw [Finset.sum_congr rfl fun j _ ↦ show ((n + 1).choose j : ℝ) * v ^ j *
          (1 - v) ^ ((n + 1) - j) =
        v ^ j * (1 - v) ^ ((n + 1) - j) * ((n + 1).choose j : ℝ) by ring, ← add_pow]; simp
  rw [Finset.sum_range_succ'] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one]
    at hbin
  have hsum : (((n : ℝ) + 1) * v) * ∑ k ∈ Finset.Iic n,
      (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) / ((k : ℝ) + 1) ≤ 1 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Nat.range_succ_eq_Iic]
    linarith [pow_nonneg (sub_nonneg.mpr hv1) (n + 1)]
  exact ((le_div_iff₀' hnv_pos).mpr hsum).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))

/-- Upper bound `(1 - v)^n ≤ 1 / (n v)` for `n ≥ 1`, `0 < v ≤ 1`. -/
theorem binomial_prob_zero_le_inv {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (1 - v) ^ n ≤ 1 / ((n : ℝ) * v) := by
  have h2 : (1 - v) ^ n ≤ (Real.exp ((n : ℝ) * v))⁻¹ := by
    rw [← Real.exp_neg, show -((n : ℝ) * v) = (n : ℕ) * (-v) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hv1) (by linarith [Real.add_one_le_exp (-v)]) n
  exact h2.trans ((inv_anti₀ (mul_pos (mod_cast hn) hv0)
    (by linarith [Real.add_one_le_exp ((n : ℝ) * v)])).trans_eq (one_div _).symm)

/-- Upper bound `(1 - v)^n + n * v * (1 - v)^(n - 1) ≤ 4 / (n v)` for `n ≥ 2`, `1 ≤ n * v ≤ n`. -/
theorem binomial_prob_le_one_le_four_div {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hnv : 1 ≤ (n : ℝ) * v)
    (hv1 : v ≤ 1) : (1 - v) ^ n + (n : ℝ) * v * (1 - v) ^ (n - 1) ≤ 4 / ((n : ℝ) * v) := by
  have hv0 : 0 < v := by have : (0 : ℝ) < (n : ℝ) := mod_cast (by omega : 0 < n); nlinarith
  by_cases h4 : (n : ℝ) * v ≤ 4
  · exact (binomial_sum_zero_one_le_one (n := n) (by omega) hv0.le hv1).trans
      ((one_le_div (by linarith)).mpr h4)
  · rw [not_le] at h4
    let x : ℝ := (n : ℝ) * v; let y : ℝ := x / 2
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hy_le : y ≤ ((n - 1 : ℕ) : ℝ) * v := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn; dsimp [y, x]; nlinarith
    have h1_exp : (1 - v) ^ (n - 1) ≤ (Real.exp y)⁻¹ := by
      calc (1 - v) ^ (n - 1) ≤ (Real.exp (-v)) ^ (n - 1) :=
            pow_le_pow_left₀ (sub_nonneg.mpr hv1) (by linarith [Real.add_one_le_exp (-v)]) (n - 1)
        _ = Real.exp (-(((n - 1 : ℕ) : ℝ) * v)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp y)⁻¹ := Real.exp_neg y
    have hexp_sum : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        Real.sum_le_exp_of_nonneg (by dsimp [y, x]; linarith) 4
    have hpoly : x ^ 2 / 3 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
      have : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 - x ^ 2 / 3 =
          ((y - 2) ^ 3 + (y - 3) ^ 2 + 5) / 6 := by dsimp [y]; ring
      linarith [pow_nonneg (by dsimp [y, x]; linarith : 0 ≤ y - 2) 3, sq_nonneg (y - 3)]
    have h1_inv : (Real.exp y)⁻¹ ≤ 3 / x ^ 2 := by
      simpa [one_div] using
        (inv_anti₀ (by positivity : 0 < x ^ 2 / 3) (hpoly.trans hexp_sum)).trans_eq (by ring)
    have h1_mul : x * (1 - v) ^ (n - 1) ≤ 3 / x :=
      (mul_le_mul_of_nonneg_left (h1_exp.trans h1_inv) hx_pos.le).trans_eq
        (by field_simp [hx_pos.ne'])
    linarith [binomial_prob_zero_le_inv (n := n) (by omega) hv0 hv1, h1_mul,
      show 1 / x + 3 / x = 4 / x by ring]

/-- **Lemma 8 (`lem:apx_CVaRUpperBound`)**:
`(1 - α) * F_CVaR_α(w; P, L)^2 ≤ ∑_g w_g E_g^2 - L̄(w)^2`. -/
theorem sum_sq_condGroupQoS_sub_avg_sq_ge_cvar {Z G : Type*} [Fintype Z] [Fintype G] {α : ℝ}
    (hα : α < 1) {w : G → ℝ} (hw : IsProbDist w) (P : PMF Z) (group : Z → G) (L : Z → ℝ) :
    (1 - α) * cvarFairness α w P group L ^ 2 ≤
      ∑ g : G, w g * condGroupQoS P group L g ^ 2 - avgQualityOfService P group L w ^ 2 := by
  obtain ⟨Q, hQ_mem, hQ_eq⟩ := Finset.exists_mem_eq_sup' (cvarFeasibleSubsets_nonempty w hα.le)
    (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g)
  have hQ_sub : ∑ g ∈ Q, w g ≤ 1 - α := mem_cvarFeasibleSubsets_iff.mp hQ_mem
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hcs : (∑ g ∈ Q, w g * groupFairnessGap P group L w g) ^ 2 ≤
      (∑ g ∈ Q, w g) * ∑ g ∈ Q, w g * groupFairnessGap P group L w g ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Q
      (fun g ↦ Real.sqrt (w g)) (fun g ↦ Real.sqrt (w g) * groupFairnessGap P group L w g)
    simpa [Finset.sum_congr rfl fun g _ ↦ show Real.sqrt (w g) *
            (Real.sqrt (w g) * groupFairnessGap P group L w g) =
          w g * groupFairnessGap P group L w g by
          rw [← mul_assoc, Real.mul_self_sqrt (hw.nonneg g)],
      Finset.sum_congr rfl fun g _ ↦ Real.sq_sqrt (hw.nonneg g),
      Finset.sum_congr rfl fun g _ ↦ show (Real.sqrt (w g) * groupFairnessGap P group L w g) ^ 2 =
        w g * groupFairnessGap P group L w g ^ 2 by rw [mul_pow, Real.sq_sqrt (hw.nonneg g)]]
      using h1
  have hexpand : ∑ g : G, w g * groupFairnessGap P group L w g ^ 2 =
      ∑ g : G, w g * condGroupQoS P group L g ^ 2 - avgQualityOfService P group L w ^ 2 := by
    rw [Finset.sum_congr rfl fun g _ ↦ show w g * groupFairnessGap P group L w g ^ 2 =
        w g * condGroupQoS P group L g ^ 2 - (2 * avgQualityOfService P group L w) *
          (w g * condGroupQoS P group L g) + avgQualityOfService P group L w ^ 2 * w g by
        rw [groupFairnessGap_def, sq_abs]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← avgQualityOfService_def, hw.sum_eq_one]; ring
  have hbound := hcs.trans ((mul_le_mul_of_nonneg_right hQ_sub (Finset.sum_nonneg fun g _ ↦
      mul_nonneg (hw.nonneg g) (sq_nonneg _))).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q) fun g _ _ ↦
          mul_nonneg (hw.nonneg g) (sq_nonneg _)) h1α.le))
  rw [cvarFairness_eq_of_lt_one hα, hQ_eq, ← hexpand,
    show (1 - α) * ((1 - α)⁻¹ * ∑ g ∈ Q, w g * groupFairnessGap P group L w g) ^ 2 =
      (1 - α)⁻¹ * (∑ g ∈ Q, w g * groupFairnessGap P group L w g) ^ 2 by
      rw [mul_pow]; field_simp [h1α.ne']]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr h1α.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ h1α.ne', one_mul])

end AppendixCWeightAndCVaRBounds

end Papers.arxiv_2312_03867
