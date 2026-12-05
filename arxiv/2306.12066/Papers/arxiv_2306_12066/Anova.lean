module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Fout, Bailey K. Fosdick, "Fr\'echet
   Covariance and MANOVA Tests for Random Objects in Multiple Metric Spaces", arXiv:2306.12066,
   https://arxiv.org/abs/2306.12066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12066.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Multi-Group Fréchet ANOVA in Bounded Metric Spaces

This module formalizes the multi-group Fréchet ANOVA framework reviewed in Section 2 of Fout and
Fosdick (`arXiv:2306.12066`), following Dubey and Müller (2019).

## Main declarations

* `Papers.arxiv_2306_12066.totalSampleSize`, `Papers.arxiv_2306_12066.groupProportion`,
  `Papers.arxiv_2306_12066.pooledEmpiricalMeasure`: total sample size $n = \sum_j n_j$, group
  proportions $\gamma_j = n_j / n$, and the pooled empirical measure.
* `Papers.arxiv_2306_12066.IsPooledSampleFrechetMean`,
  `Papers.arxiv_2306_12066.pooledSampleFrechetVariance`: pooled sample Fréchet mean and
  variance, variational characterizations, and weighted group decomposition.
* `Papers.arxiv_2306_12066.IsGroupFrechetMeans`,
  `Papers.arxiv_2306_12066.anovaNullHypothesis`: group Fréchet means and the simultaneous null
  hypothesis $H_0$ of equal group Fréchet means and equal group Fréchet variances.
* `Papers.arxiv_2306_12066.anovaFStat`, `Papers.arxiv_2306_12066.anovaFStat_nonneg`,
  `Papers.arxiv_2306_12066.isPooledSampleFrechetMean_euclidean_eq`,
  `Papers.arxiv_2306_12066.anovaFStat_euclidean_eq`: between-group statistic $F_s$,
  nonnegativity, and Euclidean $L^2$ specialization.
* `Papers.arxiv_2306_12066.sampleVarOfFrechetVar`, `Papers.arxiv_2306_12066.anovaUStat`,
  `Papers.arxiv_2306_12066.anovaTStat`: sample variance of the sample Fréchet variance,
  pairwise variance-comparison statistic $U_s$, and combined ANOVA statistic $T_s$.

## Source correspondence

* Section 2 (`main.tex` lines 181–222): group means and variances (lines 184–191), ANOVA null
  $H_0$ (line 194), pooled mean/variance (lines 198–199), proportions $\gamma_j$ (line 201),
  $F_s$ and $U_s$ (lines 204–205), $\widehat{\mathrm{Var}}(\widehat{\sigma_{js}^2})$ (line 209),
  and $T_s$ (line 216).

## Formalization Notes

In `main.tex` line 199 (Eq. (11)), the display for $\widehat{\sigma_{ps}^2}$ writes $\sum_{j=1}^J
\frac{1}{n_j} \sum_{i=1}^{n_j} d_s^2(\hat{\mu}_{js}, X_{jsi})$ rather than the pooled-mean average
$\frac{1}{n} \sum_{j=1}^J \sum_{i=1}^{n_j} d_s^2(\hat{\mu}_{ps}, X_{jsi})$; see
`README.md#formalization-notes` and `Papers/arxiv_2306_12066/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open MeasureTheory Finset
open scoped ENNReal BigOperators RealInnerProductSpace

/-! ### 1. Group Sample Sizes, Proportions, and Pooled Empirical Measure -/

section GroupSizes

/-- Total sample size $n = \sum_{j=1}^J n_j$ across `J` groups. -/
def totalSampleSize {J : ℕ} (n : Fin J → ℕ) : ℕ :=
  ∑ j : Fin J, n j

/-- Definitional unfolding of `totalSampleSize`. -/
theorem totalSampleSize_def {J : ℕ} (n : Fin J → ℕ) :
    totalSampleSize n = ∑ j : Fin J, n j := by rfl

/-- Each group sample size is at most `totalSampleSize n`. -/
theorem le_totalSampleSize {J : ℕ} (n : Fin J → ℕ) (j : Fin J) :
    n j ≤ totalSampleSize n := by
  rw [totalSampleSize_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- If `0 < J` and every group has positive sample size, then `0 < totalSampleSize n`. -/
theorem totalSampleSize_pos {J : ℕ} (hJ : 0 < J) {n : Fin J → ℕ} (hn : ∀ j, 0 < n j) :
    0 < totalSampleSize n :=
  lt_of_lt_of_le (hn ⟨0, hJ⟩) (le_totalSampleSize n ⟨0, hJ⟩)

/-- Group proportion $\gamma_j = n_j / n$ of observations belonging to group `j`. -/
def groupProportion {J : ℕ} (n : Fin J → ℕ) (j : Fin J) : ℝ :=
  (n j : ℝ) / (totalSampleSize n : ℝ)

/-- Definitional unfolding of `groupProportion`. -/
theorem groupProportion_def {J : ℕ} (n : Fin J → ℕ) (j : Fin J) :
    groupProportion n j = (n j : ℝ) / (totalSampleSize n : ℝ) := by rfl

/-- Every group proportion is nonnegative. -/
theorem groupProportion_nonneg {J : ℕ} (n : Fin J → ℕ) (j : Fin J) :
    0 ≤ groupProportion n j := by
  rw [groupProportion_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- When `0 < totalSampleSize n`, the group proportions sum to `1`. -/
theorem sum_groupProportion_eq_one {J : ℕ} {n : Fin J → ℕ} (hN : 0 < totalSampleSize n) :
    ∑ j : Fin J, groupProportion n j = 1 := by
  simp_rw [groupProportion_def, ← Finset.sum_div]
  rw [← Nat.cast_sum, ← totalSampleSize_def, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- Product of `groupProportion n j` with `(n j : ℝ)⁻¹` equals `(totalSampleSize n : ℝ)⁻¹` when
`0 < n j`. -/
theorem groupProportion_mul_inv {J : ℕ} {n : Fin J → ℕ} {j : Fin J} (hj : 0 < n j) :
    groupProportion n j * (n j : ℝ)⁻¹ = (totalSampleSize n : ℝ)⁻¹ := by
  rw [groupProportion_def, div_mul_eq_mul_div, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hj.ne'),
    one_div]

end GroupSizes

section PooledEmpiricalMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem card_sigma_fin {J : ℕ} (n : Fin J → ℕ) :
    Fintype.card (Σ j : Fin J, Fin (n j)) = totalSampleSize n := by
  rw [Fintype.card_sigma, totalSampleSize_def]
  simp only [Fintype.card_fin]

/-- Pooled empirical measure $\frac{1}{n} \sum_{j=1}^J \sum_{i=1}^{n_j} \delta_{X_{ji}}$ over
all groups, realized via `TauCeti.Probability.empiricalFiniteMeasure`. -/
def pooledEmpiricalMeasure {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω) :
    Measure Ω :=
  (TauCeti.Probability.empiricalFiniteMeasure (fun p : Σ j : Fin J, Fin (n j) ↦ X p.1 p.2) :
    Measure Ω)

/-- Definitional unfolding of `pooledEmpiricalMeasure`. -/
theorem pooledEmpiricalMeasure_def {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω) :
    pooledEmpiricalMeasure X =
      (TauCeti.Probability.empiricalFiniteMeasure (fun p : Σ j : Fin J, Fin (n j) ↦ X p.1 p.2) :
        Measure Ω) := by rfl

/-- Explicit normalized Dirac-sum expansion of `pooledEmpiricalMeasure`. -/
theorem pooledEmpiricalMeasure_eq_inv_smul_sum {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, Fin (n j) → Ω) :
    pooledEmpiricalMeasure X =
      (totalSampleSize n : ℝ≥0∞)⁻¹ •
        ∑ j : Fin J, ∑ i : Fin (n j), Measure.dirac (X j i) := by
  rw [pooledEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    card_sigma_fin, ← Finset.smul_sum, Fintype.sum_sigma]

/-- For positive total sample size `0 < totalSampleSize n`, `pooledEmpiricalMeasure X` is a
probability measure. -/
theorem isProbabilityMeasure_pooledEmpiricalMeasure {J : ℕ} {n : Fin J → ℕ}
    (hN : 0 < totalSampleSize n) (X : ∀ j : Fin J, Fin (n j) → Ω) :
    IsProbabilityMeasure (pooledEmpiricalMeasure X) := by
  have hcard : 0 < Fintype.card (Σ j : Fin J, Fin (n j)) := by rwa [card_sigma_fin]
  have _ : Nonempty (Σ j : Fin J, Fin (n j)) := Fintype.card_pos_iff.mp hcard
  rw [pooledEmpiricalMeasure_def]
  infer_instance

/-- Bochner integral with respect to `pooledEmpiricalMeasure X` for any strongly measurable
function. -/
theorem integral_pooledEmpiricalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω) {f : Ω → E}
    (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(pooledEmpiricalMeasure X) =
      (totalSampleSize n : ℝ)⁻¹ • ∑ j : Fin J, ∑ i : Fin (n j), f (X j i) := by
  rw [pooledEmpiricalMeasure_def, TauCeti.Probability.integral_empiricalFiniteMeasure hf,
    card_sigma_fin, Fintype.sum_sigma]

end PooledEmpiricalMeasure

/-! ### 2. Pooled Sample Fréchet Mean, Variance, and Null Hypothesis -/

section PooledFrechetMeanVar

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- Pooled sample Fréchet variance
$\widehat{\sigma_p^2} = \frac{1}{n} \sum_{j=1}^J \sum_{i=1}^{n_j} d(\hat{\mu}_p, X_{ji})^2$. -/
def pooledSampleFrechetVariance {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) : ℝ :=
  (totalSampleSize n : ℝ)⁻¹ * ∑ j : Fin J, ∑ i : Fin (n j), dist μ_p (X j i) ^ 2

/-- Definitional unfolding of `pooledSampleFrechetVariance`. -/
theorem pooledSampleFrechetVariance_def {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) :
    pooledSampleFrechetVariance X μ_p =
      (totalSampleSize n : ℝ)⁻¹ * ∑ j : Fin J, ∑ i : Fin (n j), dist μ_p (X j i) ^ 2 := by
  rfl

/-- `pooledSampleFrechetVariance` is always nonnegative. -/
theorem pooledSampleFrechetVariance_nonneg {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, Fin (n j) → Ω) (μ_p : Ω) : 0 ≤ pooledSampleFrechetVariance X μ_p :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At any point `ω`, `pooledSampleFrechetVariance X ω` is the $\gamma_j$-weighted average of the
group sample Fréchet variances about `ω`. -/
theorem pooledSampleFrechetVariance_eq_sum_groupProportion {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, Fin (n j) → Ω) (ω : Ω) :
    pooledSampleFrechetVariance X ω =
      ∑ j : Fin J, groupProportion n j * sampleFrechetVariance (X j) ω := by
  rw [pooledSampleFrechetVariance_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sampleFrechetVariance_def]
  rcases Nat.eq_zero_or_pos (n j) with hj0 | hjpos
  · simp [hj0, groupProportion_def]
  · rw [← mul_assoc, groupProportion_mul_inv hjpos]

section Measurable

variable [MeasurableSpace Ω]

/-- `μ_p` is a pooled sample Fréchet mean of `X` if it is a Fréchet mean of
`pooledEmpiricalMeasure X`. -/
def IsPooledSampleFrechetMean {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) : Prop :=
  IsFrechetMean (pooledEmpiricalMeasure X) μ_p

/-- Definitional unfolding of `IsPooledSampleFrechetMean`. -/
theorem isPooledSampleFrechetMean_def {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) :
    IsPooledSampleFrechetMean X μ_p = IsFrechetMean (pooledEmpiricalMeasure X) μ_p := by rfl

/-- Characterization of `IsPooledSampleFrechetMean`. -/
@[simp, grind =]
theorem isPooledSampleFrechetMean_iff {J : ℕ} {n : Fin J → ℕ}
    {X : ∀ j : Fin J, Fin (n j) → Ω} {μ_p : Ω} :
    IsPooledSampleFrechetMean X μ_p ↔ IsFrechetMean (pooledEmpiricalMeasure X) μ_p := by rfl

/-- `frechetVariance` of `pooledEmpiricalMeasure X` equals `pooledSampleFrechetVariance X`. -/
theorem frechetVariance_pooledEmpiricalMeasure [OpensMeasurableSpace Ω] {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, Fin (n j) → Ω) (ω : Ω) :
    frechetVariance (pooledEmpiricalMeasure X) ω = pooledSampleFrechetVariance X ω := by
  rw [frechetVariance_def, integral_pooledEmpiricalMeasure X (stronglyMeasurable_dist_sq ω),
    smul_eq_mul, pooledSampleFrechetVariance_def]

/-- For `0 < totalSampleSize n`, `IsPooledSampleFrechetMean X μ_p` holds if and only if `μ_p`
minimizes `pooledSampleFrechetVariance X` over all `ω : Ω`. -/
theorem isPooledSampleFrechetMean_iff_le [OpensMeasurableSpace Ω] {J : ℕ} {n : Fin J → ℕ}
    (hN : 0 < totalSampleSize n) (X : ∀ j : Fin J, Fin (n j) → Ω) (μ_p : Ω) :
    IsPooledSampleFrechetMean X μ_p ↔
      ∀ ω : Ω, pooledSampleFrechetVariance X μ_p ≤ pooledSampleFrechetVariance X ω := by
  have _ := isProbabilityMeasure_pooledEmpiricalMeasure hN X
  have hinv_ne_zero : ((totalSampleSize n : ℝ≥0∞)⁻¹) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hinv_ne_top : ((totalSampleSize n : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hint : Integrable (fun x ↦ dist μ_p x ^ 2) (pooledEmpiricalMeasure X) := by
    rw [pooledEmpiricalMeasure_eq_inv_smul_sum, integrable_smul_measure hinv_ne_zero hinv_ne_top,
      integrable_finsetSum_measure]
    intro j _
    rw [integrable_finsetSum_measure]
    exact fun _ _ ↦ integrable_dirac' (stronglyMeasurable_dist_sq μ_p) (by simp)
  rw [isPooledSampleFrechetMean_iff, isFrechetMean_iff_integral_le hint]
  simp_rw [frechetVariance_pooledEmpiricalMeasure]

/-- For `0 < totalSampleSize n`, `IsPooledSampleFrechetMean X μ_p` holds if and only if `μ_p`
minimizes the unnormalized pooled sum of squared distances. -/
theorem isPooledSampleFrechetMean_iff_unnormalized_sum_le [OpensMeasurableSpace Ω]
    {J : ℕ} {n : Fin J → ℕ} (hN : 0 < totalSampleSize n) (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) :
    IsPooledSampleFrechetMean X μ_p ↔
      ∀ ω : Ω,
        ∑ j : Fin J, ∑ i : Fin (n j), dist μ_p (X j i) ^ 2 ≤
          ∑ j : Fin J, ∑ i : Fin (n j), dist ω (X j i) ^ 2 := by
  rw [isPooledSampleFrechetMean_iff_le hN]
  have hN_pos : (0 : ℝ) < (totalSampleSize n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  refine forall_congr' fun ω ↦ ?_
  rw [pooledSampleFrechetVariance_def, pooledSampleFrechetVariance_def,
    mul_le_mul_iff_right₀ hN_pos]

/-- If `μ₀` is a sample Fréchet mean of every group `X j`, then it is a pooled sample Fréchet
mean of `X`. -/
theorem isPooledSampleFrechetMean_of_common [OpensMeasurableSpace Ω] {J : ℕ} {n : Fin J → ℕ}
    (hN : 0 < totalSampleSize n) (hn : ∀ j, 0 < n j) (X : ∀ j : Fin J, Fin (n j) → Ω)
    {μ₀ : Ω} (hgrp : ∀ j, IsSampleFrechetMean (X j) μ₀) :
    IsPooledSampleFrechetMean X μ₀ := by
  rw [isPooledSampleFrechetMean_iff_le hN]
  intro ω
  simp_rw [pooledSampleFrechetVariance_eq_sum_groupProportion]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (groupProportion_nonneg n j)
  exact (isSampleFrechetMean_iff_sum_le (hn j) (X j) μ₀).mp (hgrp j) ω

/-- `μ` is a family of group Fréchet means for `P` if `IsFrechetMean (P j) (μ j)` for all `j`. -/
def IsGroupFrechetMeans {J : ℕ} (P : Fin J → Measure Ω) (μ : Fin J → Ω) : Prop :=
  ∀ j : Fin J, IsFrechetMean (P j) (μ j)

/-- Definitional unfolding of `IsGroupFrechetMeans`. -/
theorem isGroupFrechetMeans_def {J : ℕ} (P : Fin J → Measure Ω) (μ : Fin J → Ω) :
    IsGroupFrechetMeans P μ = ∀ j : Fin J, IsFrechetMean (P j) (μ j) := by rfl

/-- Characterization of `IsGroupFrechetMeans`. -/
@[simp, grind =]
theorem isGroupFrechetMeans_iff {J : ℕ} {P : Fin J → Measure Ω} {μ : Fin J → Ω} :
    IsGroupFrechetMeans P μ ↔ ∀ j : Fin J, IsFrechetMean (P j) (μ j) := by rfl

/-- Single-space Fréchet ANOVA null hypothesis
$H_0 : \mu_1 = \cdots = \mu_J,\; \sigma_1^2 = \cdots = \sigma_J^2$. -/
def anovaNullHypothesis {J : ℕ} (P : Fin J → Measure Ω) (μ : Fin J → Ω) : Prop :=
  (∀ j₁ j₂ : Fin J, μ j₁ = μ j₂) ∧
    (∀ j₁ j₂ : Fin J, frechetVariance (P j₁) (μ j₁) = frechetVariance (P j₂) (μ j₂))

/-- Definitional unfolding of `anovaNullHypothesis`. -/
theorem anovaNullHypothesis_def {J : ℕ} (P : Fin J → Measure Ω) (μ : Fin J → Ω) :
    anovaNullHypothesis P μ =
      ((∀ j₁ j₂ : Fin J, μ j₁ = μ j₂) ∧
        (∀ j₁ j₂ : Fin J, frechetVariance (P j₁) (μ j₁) = frechetVariance (P j₂) (μ j₂))) := by
  rfl

/-- Characterization of `anovaNullHypothesis`. -/
@[simp, grind =]
theorem anovaNullHypothesis_iff {J : ℕ} {P : Fin J → Measure Ω} {μ : Fin J → Ω} :
    anovaNullHypothesis P μ ↔
      (∀ j₁ j₂ : Fin J, μ j₁ = μ j₂) ∧
        (∀ j₁ j₂ : Fin J, frechetVariance (P j₁) (μ j₁) = frechetVariance (P j₂) (μ j₂)) := by
  rfl

/-- Identical group measures and identical group means satisfy `anovaNullHypothesis`. -/
theorem anovaNullHypothesis_of_eq {J : ℕ} {P : Fin J → Measure Ω} {μ : Fin J → Ω}
    (hP : ∀ j₁ j₂ : Fin J, P j₁ = P j₂) (hμ : ∀ j₁ j₂ : Fin J, μ j₁ = μ j₂) :
    anovaNullHypothesis P μ :=
  ⟨hμ, fun j₁ j₂ ↦ by rw [hP j₁ j₂, hμ j₁ j₂]⟩

end Measurable

end PooledFrechetMeanVar

/-! ### 3. Between-Group Statistic $F_s$ and Euclidean Specialization -/

section AnovaFStat

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- Between-group Fréchet ANOVA statistic
$F_s = \widehat{\sigma_{ps}^2} - \sum_{j=1}^J \gamma_j \widehat{\sigma_{js}^2}$. -/
def anovaFStat {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) (μ_grp : Fin J → Ω) : ℝ :=
  pooledSampleFrechetVariance X μ_p -
    ∑ j : Fin J, groupProportion n j * sampleFrechetVariance (X j) (μ_grp j)

/-- Definitional unfolding of `anovaFStat`. -/
theorem anovaFStat_def {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) (μ_grp : Fin J → Ω) :
    anovaFStat X μ_p μ_grp =
      pooledSampleFrechetVariance X μ_p -
        ∑ j : Fin J, groupProportion n j * sampleFrechetVariance (X j) (μ_grp j) := by rfl

/-- Decomposition of `anovaFStat` as a $\gamma_j$-weighted sum of excess group variances about
`μ_p`. -/
theorem anovaFStat_eq_sum_groupProportion_sub {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, Fin (n j) → Ω) (μ_p : Ω) (μ_grp : Fin J → Ω) :
    anovaFStat X μ_p μ_grp =
      ∑ j : Fin J,
        groupProportion n j *
          (sampleFrechetVariance (X j) μ_p - sampleFrechetVariance (X j) (μ_grp j)) := by
  rw [anovaFStat_def, pooledSampleFrechetVariance_eq_sum_groupProportion,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Whenever every group has positive sample size and `μ_grp j` is a sample Fréchet mean of
group `j`, `anovaFStat X μ_p μ_grp` is nonnegative. -/
theorem anovaFStat_nonneg [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {J : ℕ} {n : Fin J → ℕ}
    (hn : ∀ j, 0 < n j) (X : ∀ j : Fin J, Fin (n j) → Ω) (μ_p : Ω) {μ_grp : Fin J → Ω}
    (hgrp : ∀ j, IsSampleFrechetMean (X j) (μ_grp j)) :
    0 ≤ anovaFStat X μ_p μ_grp := by
  rw [anovaFStat_eq_sum_groupProportion_sub]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (groupProportion_nonneg n j) ?_
  exact sub_nonneg.mpr ((isSampleFrechetMean_iff_sum_le (hn j) (X j) (μ_grp j)).mp (hgrp j) μ_p)

/-- When every group mean `μ_grp j` equals `μ_p`, `anovaFStat` vanishes. -/
theorem anovaFStat_eq_zero_of_const_mean {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    {μ_p : Ω} {μ_grp : Fin J → Ω} (hconst : ∀ j, μ_grp j = μ_p) :
    anovaFStat X μ_p μ_grp = 0 := by
  rw [anovaFStat_eq_sum_groupProportion_sub]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hconst j, sub_self, mul_zero]

end AnovaFStat

section EuclideanAnova

variable {d : ℕ}

private theorem weighted_sum_norm_sq_eq {J : ℕ} {w : Fin J → ℝ} (hw : ∑ j : Fin J, w j = 1)
    (m : Fin J → EuclideanSpace ℝ (Fin d)) (ω : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin J, w j * ‖m j - ω‖ ^ 2 =
      ‖(∑ j : Fin J, w j • m j) - ω‖ ^ 2 +
        ∑ j : Fin J, w j * ‖m j - ∑ k : Fin J, w k • m k‖ ^ 2 := by
  set μ := ∑ j : Fin J, w j • m j
  have hsum : ∑ j : Fin J, w j • (m j - μ) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, sub_self, μ]
  have hcross : ∑ j : Fin J, w j * ⟪m j - μ, μ - ω⟫ = 0 := by
    calc
      ∑ j : Fin J, w j * ⟪m j - μ, μ - ω⟫
        = ∑ j : Fin J, ⟪w j • (m j - μ), μ - ω⟫ :=
            Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪∑ j : Fin J, w j • (m j - μ), μ - ω⟫ := (sum_inner _ _ _).symm
      _ = 0 := by rw [hsum, inner_zero_left]
  calc
    ∑ j : Fin J, w j * ‖m j - ω‖ ^ 2
      = ∑ j : Fin J, w j * (‖m j - μ‖ ^ 2 + 2 * ⟪m j - μ, μ - ω⟫ + ‖μ - ω‖ ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← norm_add_sq_real, sub_add_sub_cancel]
    _ = (∑ j : Fin J, w j * ‖m j - μ‖ ^ 2) + 2 * (∑ j : Fin J, w j * ⟪m j - μ, μ - ω⟫) +
          (∑ j : Fin J, w j) * ‖μ - ω‖ ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ‖μ - ω‖ ^ 2 + ∑ j : Fin J, w j * ‖m j - μ‖ ^ 2 := by
          rw [hcross, mul_zero, add_zero, hw, one_mul, add_comm]

/-- Parallel-axis identity for Euclidean pooled sample Fréchet variance around the weighted
group mean `∑ j, groupProportion n j • TauCeti.finiteMean ℝ (X j)`. -/
theorem euclidean_pooled_sample_sum_sq_eq {J : ℕ} {n : Fin J → ℕ} (hN : 0 < totalSampleSize n)
    (X : ∀ j : Fin J, Fin (n j) → EuclideanSpace ℝ (Fin d))
    (ω : EuclideanSpace ℝ (Fin d)) :
    pooledSampleFrechetVariance X ω =
      ‖(∑ j : Fin J, groupProportion n j • TauCeti.finiteMean ℝ (X j)) - ω‖ ^ 2 +
        pooledSampleFrechetVariance X
          (∑ j : Fin J, groupProportion n j • TauCeti.finiteMean ℝ (X j)) := by
  set μ := ∑ j : Fin J, groupProportion n j • TauCeti.finiteMean ℝ (X j)
  have hdecomp (y : EuclideanSpace ℝ (Fin d)) :
      pooledSampleFrechetVariance X y =
        ∑ j : Fin J, groupProportion n j * ‖TauCeti.finiteMean ℝ (X j) - y‖ ^ 2 +
          ∑ j : Fin J,
            groupProportion n j * sampleFrechetVariance (X j) (TauCeti.finiteMean ℝ (X j)) := by
    rw [pooledSampleFrechetVariance_eq_sum_groupProportion, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (n j) with hj0 | hjpos
    · simp [hj0, groupProportion_def]
    · rw [← mul_add, sampleFrechetVariance_def, sampleFrechetVariance_def,
        euclidean_sample_sum_sq_eq hjpos (X j) y]
  rw [hdecomp ω, hdecomp μ, weighted_sum_norm_sq_eq (sum_groupProportion_eq_one hN) _ ω]
  ring

/-- In `EuclideanSpace ℝ (Fin d)`, for `0 < totalSampleSize n`, the pooled sample Fréchet mean
exists uniquely and equals `∑ j, groupProportion n j • TauCeti.finiteMean ℝ (X j)`. -/
theorem isPooledSampleFrechetMean_euclidean_iff {J : ℕ} {n : Fin J → ℕ}
    (hN : 0 < totalSampleSize n) (X : ∀ j : Fin J, Fin (n j) → EuclideanSpace ℝ (Fin d))
    (μ_p : EuclideanSpace ℝ (Fin d)) :
    IsPooledSampleFrechetMean X μ_p ↔
      μ_p = ∑ j : Fin J, groupProportion n j • TauCeti.finiteMean ℝ (X j) := by
  set μ := ∑ j : Fin J, groupProportion n j • TauCeti.finiteMean ℝ (X j)
  rw [isPooledSampleFrechetMean_iff_le hN, euclidean_pooled_sample_sum_sq_eq hN X μ_p]
  constructor
  · intro h
    have h0 := h μ
    rw [euclidean_pooled_sample_sum_sq_eq hN X μ, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_add] at h0
    have hsq0 : ‖μ - μ_p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  · rintro rfl ω
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      euclidean_pooled_sample_sum_sq_eq hN X ω]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- In `EuclideanSpace ℝ (Fin d)`, any pooled sample Fréchet mean equals
`∑ j : Fin J, groupProportion n j • TauCeti.finiteMean ℝ (X j)`. -/
theorem isPooledSampleFrechetMean_euclidean_eq {J : ℕ} {n : Fin J → ℕ}
    (hN : 0 < totalSampleSize n) (X : ∀ j : Fin J, Fin (n j) → EuclideanSpace ℝ (Fin d))
    {μ_p : EuclideanSpace ℝ (Fin d)} (hpool : IsPooledSampleFrechetMean X μ_p) :
    μ_p = ∑ j : Fin J, groupProportion n j • TauCeti.finiteMean ℝ (X j) :=
  (isPooledSampleFrechetMean_euclidean_iff hN X μ_p).mp hpool

/-- In `EuclideanSpace ℝ (Fin d)`, `anovaFStat` about any center `μ_p` reduces to the weighted
between-group sum of squared Euclidean distances $\sum_{j=1}^J \gamma_j \|\hat{\mu}_j - \mu_p\|^2$.
-/
theorem anovaFStat_euclidean_eq {J : ℕ} {n : Fin J → ℕ} (hn : ∀ j, 0 < n j)
    (X : ∀ j : Fin J, Fin (n j) → EuclideanSpace ℝ (Fin d))
    (μ_p : EuclideanSpace ℝ (Fin d)) {μ_grp : Fin J → EuclideanSpace ℝ (Fin d)}
    (hgrp : ∀ j, IsSampleFrechetMean (X j) (μ_grp j)) :
    anovaFStat X μ_p μ_grp = ∑ j : Fin J, groupProportion n j * ‖μ_grp j - μ_p‖ ^ 2 := by
  have hμg : ∀ j, μ_grp j = TauCeti.finiteMean ℝ (X j) :=
    fun j ↦ (isSampleFrechetMean_euclidean_iff (hn j) (X j) (μ_grp j)).mp (hgrp j)
  rw [anovaFStat_eq_sum_groupProportion_sub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sampleFrechetVariance_def, sampleFrechetVariance_def, hμg j,
    euclidean_sample_sum_sq_eq (hn j) (X j) μ_p, add_sub_cancel_right]

/-- In `EuclideanSpace ℝ (Fin d)`, when `μ_p` is a pooled sample Fréchet mean, `anovaFStat` reduces
to the classical between-group ANOVA sum of squares around the weighted mean of group means
$\sum_{j=1}^J \gamma_j \|\hat{\mu}_j - \sum_{k=1}^J \gamma_k \hat{\mu}_k\|^2$. -/
theorem anovaFStat_euclidean_pooled_eq {J : ℕ} {n : Fin J → ℕ} (hn : ∀ j, 0 < n j)
    (X : ∀ j : Fin J, Fin (n j) → EuclideanSpace ℝ (Fin d))
    {μ_p : EuclideanSpace ℝ (Fin d)} {μ_grp : Fin J → EuclideanSpace ℝ (Fin d)}
    (hpool : IsPooledSampleFrechetMean X μ_p)
    (hgrp : ∀ j, IsSampleFrechetMean (X j) (μ_grp j)) :
    anovaFStat X μ_p μ_grp =
      ∑ j : Fin J,
        groupProportion n j * ‖μ_grp j - ∑ k : Fin J, groupProportion n k • μ_grp k‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [anovaFStat_def, pooledSampleFrechetVariance_def]
  · have hN : 0 < totalSampleSize n := totalSampleSize_pos hJ hn
    have hμg : ∀ j, μ_grp j = TauCeti.finiteMean ℝ (X j) :=
      fun j ↦ (isSampleFrechetMean_euclidean_iff (hn j) (X j) (μ_grp j)).mp (hgrp j)
    have hμp : μ_p = ∑ k : Fin J, groupProportion n k • μ_grp k := by
      rw [isPooledSampleFrechetMean_euclidean_eq hN X hpool]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hμg k]
    rw [anovaFStat_euclidean_eq hn X μ_p hgrp, hμp]

end EuclideanAnova

/-! ### 4. Sample Variance of Fréchet Variance, $U_s$, and $T_s$ -/

section AnovaUTStats

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- Sample variance estimator of the sample Fréchet variance:
$\widehat{\mathrm{Var}}(\widehat{\sigma^2}) = \frac{1}{n} \sum_{i=1}^n d(\hat{\mu}, X_i)^4 -
\left(\frac{1}{n} \sum_{i=1}^n d(\hat{\mu}, X_i)^2\right)^2$. -/
def sampleVarOfFrechetVar {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, dist μ_hat (X i) ^ 4 -
    ((n : ℝ)⁻¹ * ∑ i : Fin n, dist μ_hat (X i) ^ 2) ^ 2

/-- Definitional unfolding of `sampleVarOfFrechetVar`. -/
theorem sampleVarOfFrechetVar_def {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) :
    sampleVarOfFrechetVar X μ_hat =
      (n : ℝ)⁻¹ * ∑ i : Fin n, dist μ_hat (X i) ^ 4 -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, dist μ_hat (X i) ^ 2) ^ 2 := by rfl

/-- `sampleVarOfFrechetVar` is always nonnegative. -/
theorem sampleVarOfFrechetVar_nonneg {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) :
    0 ≤ sampleVarOfFrechetVar X μ_hat := by
  rw [sampleVarOfFrechetVar_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i ↦ dist μ_hat (X i) ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hpow : ∑ i : Fin n, (dist μ_hat (X i) ^ 2) ^ 2 = ∑ i : Fin n, dist μ_hat (X i) ^ 4 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpow] at hcs
    rw [sub_nonneg, mul_pow, inv_pow]
    calc
      ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, dist μ_hat (X i) ^ 2) ^ 2
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ i : Fin n, dist μ_hat (X i) ^ 4) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, dist μ_hat (X i) ^ 4 := by
            field_simp [hn_pos.ne']

/-- Pairwise variance-comparison U-statistic
$U_s = \sum_{j < j'} \frac{\gamma_j \gamma_{j'}}{\widehat{\mathrm{Var}}(\widehat{\sigma_{js}^2})
\widehat{\mathrm{Var}}(\widehat{\sigma_{j's}^2})}
(\widehat{\sigma_{js}^2} - \widehat{\sigma_{j's}^2})^2$. -/
def anovaUStat {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_grp : Fin J → Ω) : ℝ :=
  ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j,
    (groupProportion n j * groupProportion n j' /
      (sampleVarOfFrechetVar (X j) (μ_grp j) * sampleVarOfFrechetVar (X j') (μ_grp j'))) *
      (sampleFrechetVariance (X j) (μ_grp j) - sampleFrechetVariance (X j') (μ_grp j')) ^ 2

/-- Definitional unfolding of `anovaUStat`. -/
theorem anovaUStat_def {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_grp : Fin J → Ω) :
    anovaUStat X μ_grp =
      ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j,
        (groupProportion n j * groupProportion n j' /
          (sampleVarOfFrechetVar (X j) (μ_grp j) * sampleVarOfFrechetVar (X j') (μ_grp j'))) *
          (sampleFrechetVariance (X j) (μ_grp j) -
            sampleFrechetVariance (X j') (μ_grp j')) ^ 2 := by rfl

/-- `anovaUStat` is always nonnegative. -/
theorem anovaUStat_nonneg {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_grp : Fin J → Ω) : 0 ≤ anovaUStat X μ_grp := by
  rw [anovaUStat_def]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦ ?_
  refine mul_nonneg (div_nonneg ?_ ?_) (sq_nonneg _)
  · exact mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n j')
  · exact mul_nonneg (sampleVarOfFrechetVar_nonneg (X j) (μ_grp j))
      (sampleVarOfFrechetVar_nonneg (X j') (μ_grp j'))

/-- When all group sample Fréchet variances are equal, `anovaUStat` vanishes. -/
theorem anovaUStat_eq_zero_of_const_var {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, Fin (n j) → Ω) {μ_grp : Fin J → Ω}
    (hvar : ∀ j₁ j₂ : Fin J,
      sampleFrechetVariance (X j₁) (μ_grp j₁) = sampleFrechetVariance (X j₂) (μ_grp j₂)) :
    anovaUStat X μ_grp = 0 := by
  rw [anovaUStat_def]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
  rw [hvar j j', sub_self, zero_pow two_ne_zero, mul_zero]

/-- Combined Fréchet ANOVA test statistic
$T_s = \frac{n U_s}{\sum_{j=1}^J \gamma_j / \widehat{\mathrm{Var}}(\widehat{\sigma_{js}^2})} +
\frac{n F_s^2}{\sum_{j=1}^J \gamma_j^2 \widehat{\mathrm{Var}}(\widehat{\sigma_{js}^2})}$. -/
def anovaTStat {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) (μ_grp : Fin J → Ω) : ℝ :=
  (totalSampleSize n : ℝ) * anovaUStat X μ_grp /
      (∑ j : Fin J, groupProportion n j / sampleVarOfFrechetVar (X j) (μ_grp j)) +
    (totalSampleSize n : ℝ) * anovaFStat X μ_p μ_grp ^ 2 /
      (∑ j : Fin J, groupProportion n j ^ 2 * sampleVarOfFrechetVar (X j) (μ_grp j))

/-- Definitional unfolding of `anovaTStat`. -/
theorem anovaTStat_def {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) (μ_grp : Fin J → Ω) :
    anovaTStat X μ_p μ_grp =
      (totalSampleSize n : ℝ) * anovaUStat X μ_grp /
          (∑ j : Fin J, groupProportion n j / sampleVarOfFrechetVar (X j) (μ_grp j)) +
        (totalSampleSize n : ℝ) * anovaFStat X μ_p μ_grp ^ 2 /
          (∑ j : Fin J, groupProportion n j ^ 2 * sampleVarOfFrechetVar (X j) (μ_grp j)) := by
  rfl

/-- `anovaTStat` is always nonnegative. -/
theorem anovaTStat_nonneg {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_p : Ω) (μ_grp : Fin J → Ω) : 0 ≤ anovaTStat X μ_p μ_grp := by
  rw [anovaTStat_def]
  refine add_nonneg (div_nonneg ?_ ?_) (div_nonneg ?_ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (anovaUStat_nonneg X μ_grp)
  · exact Finset.sum_nonneg fun j _ ↦
      div_nonneg (groupProportion_nonneg n j) (sampleVarOfFrechetVar_nonneg (X j) (μ_grp j))
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (sampleVarOfFrechetVar_nonneg (X j) (μ_grp j))

end AnovaUTStats

end Papers.arxiv_2306_12066
