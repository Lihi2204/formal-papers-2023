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

public import Papers.arxiv_2306_12066.Anova
public import Papers.arxiv_2306_12066.Basic
public import Papers.arxiv_2306_12066.Covariance
public import Papers.arxiv_2306_12066.ManovaStatistics

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Formalization Notes on Statement Discrepancies

This module records formalization notes and explicit counterexamples on genuine metric-space
carriers for three statement discrepancies identified while formalizing Fout and Fosdick
(`arXiv:2306.12066`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_12066.literalSourcePooledVar`,
  `Papers.arxiv_2306_12066.literalSourceAnovaFStat`,
  `Papers.arxiv_2306_12066.exists_literalSourceAnovaFStat_ne_betweenGroup`,
  `Papers.arxiv_2306_12066.exists_boundedSpace_literalSourceAnovaFStat_ne_anovaFStat`:
  formalization of the literal pooled-variance expression $\sum_{j=1}^J \frac{1}{n_j}
  \sum_{i=1}^{n_j} d_s^2(\hat{\mu}_{js}, X_{jsi})$, showing that it equals the unweighted sum of
  within-group sample Fréchet variances and can both overestimate (`1 ≠ 0` under identical group
  means) and underestimate (`0 ≠ 1` under distinct constant groups) the repaired between-group
  ANOVA statistic `anovaFStat`.
* `Papers.arxiv_2306_12066.exists_coord_nondeg_not_posDef_frechetCovMatrix`,
  `Papers.arxiv_2306_12066.exists_boundedSpace_coord_nondeg_not_posDef_frechetCovMatrix`:
  explicit three-point probability-space witness showing that coordinatewise non-degeneracy of
  the distance vector $d_\mu(\mathbf{X})$ (strictly positive marginal variances, strictly positive
  Fréchet variances, non-constant coordinates, and unique well-separated Fréchet means) does not
  alone imply strict positive definiteness of `frechetCovMatrix`, motivating the linear
  non-concentration hypothesis in `posDef_frechetCovMatrix_of_support_ne_zero`.
* `Papers.arxiv_2306_12066.exists_not_posDef_sampleCenteredCorrMatrix_of_posDef_sampleCov`,
  `Papers.arxiv_2306_12066.exists_boundedSpace_not_posDef_sampleCenteredCorrMatrix`:
  explicit three-observation Euclidean and bounded-ball witnesses whose sample distance vectors
  span $\mathbb{R}^2$ (so `sampleFrechetCovMatrix` is strictly positive definite and marginal
  centered distance variances are strictly positive), yet whose centered sample Fréchet
  correlation matrix `sampleCenteredCorrMatrix` ($\widehat{P}$) equals the positive semidefinite
  all-ones matrix and is neither positive definite nor invertible.

## Source correspondence

* Section 2 (`main.tex` lines 198–204): literal pooled sample variance display on line 199 and
  resulting $F_s$ statistic on line 204, compared against `pooledSampleFrechetVariance` and
  `anovaFStat` in `Papers.arxiv_2306_12066.Anova`.
* Section 4 (`main.tex` lines 334–349): coordinatewise non-degeneracy phrasing in Lemma 1
  (lines 336 and 348), compared against `posDef_frechetCovMatrix` and
  `posDef_frechetCovMatrix_of_support_ne_zero` in `Papers.arxiv_2306_12066.Covariance`.
* Section 5.2 (`main.tex` lines 470–479): centered sample correlation matrix $\widehat{P}_j$ on
  line 471 and SPD Riemannian distance expressions $R_{P,\mathrm{AIRM}}$ and
  $R_{P,\mathrm{LERM}}$ involving $\widehat{P}_j^{-1}$ and $\mathrm{Log}(\widehat{P}_j)$ on lines
  477–478 under the standing positive-definiteness assumption on sample covariance matrices
  (line 359).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal BigOperators

private theorem boundedSpace_closedBall {E : Type*} [SeminormedAddCommGroup E] (R : ℝ) :
    BoundedSpace (Metric.closedBall (0 : E) R) := by
  rw [Metric.boundedSpace_iff]
  refine ⟨2 * R, fun a b ↦ ?_⟩
  have ha : dist a.1 0 ≤ R := Metric.mem_closedBall.mp a.2
  have hb : dist b.1 0 ≤ R := Metric.mem_closedBall.mp b.2
  have htri : dist a.1 b.1 ≤ dist a.1 0 + dist 0 b.1 := dist_triangle a.1 0 b.1
  rw [dist_comm 0 b.1] at htri
  change dist a.1 b.1 ≤ 2 * R
  linarith

private theorem sampleFrechetVariance_subtype {E : Type*} [PseudoMetricSpace E] {S : Set E}
    {n : ℕ} (X : Fin n → S) (ω : S) :
    sampleFrechetVariance X ω = sampleFrechetVariance (fun i ↦ (X i).1) ω.1 := by
  rw [sampleFrechetVariance_def, sampleFrechetVariance_def]; rfl

private theorem isSampleFrechetMean_subtype_iff {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {S : Set E} {n : ℕ} (hn : 0 < n) (X : Fin n → S) {μ₀ : S}
    (hE : ∀ ω : E, IsSampleFrechetMean (fun i ↦ (X i).1) ω ↔ ω = μ₀.1) (ω : S) :
    IsSampleFrechetMean X ω ↔ ω = μ₀ := by
  rw [isSampleFrechetMean_iff_sum_le hn]
  constructor
  · intro h
    have hmE : IsSampleFrechetMean (fun i ↦ (X i).1) ω.1 := by
      rw [isSampleFrechetMean_iff_sum_le hn]; intro y
      have h0 := (isSampleFrechetMean_iff_sum_le hn _ _).mp ((hE μ₀.1).mpr rfl) y
      have hle : sampleFrechetVariance (fun i ↦ (X i).1) ω.1 ≤
          sampleFrechetVariance (fun i ↦ (X i).1) μ₀.1 := by
        simpa only [sampleFrechetVariance_subtype] using h μ₀
      exact le_trans hle h0
    exact Subtype.ext ((hE ω.1).mp hmE)
  · rintro rfl y
    simpa only [sampleFrechetVariance_subtype] using
      (isSampleFrechetMean_iff_sum_le hn _ _).mp ((hE ω.1).mpr rfl) y.1

private theorem isPooledSampleFrechetMean_subtype_of_euclidean {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} {J : ℕ} {n : Fin J → ℕ}
    (hN : 0 < totalSampleSize n) (X : ∀ j : Fin J, Fin (n j) → S) {μ_p : S}
    (hE : IsPooledSampleFrechetMean (fun j i ↦ (X j i).1) μ_p.1) :
    IsPooledSampleFrechetMean X μ_p := by
  rw [isPooledSampleFrechetMean_iff_le hN]; intro ω
  have hle := (isPooledSampleFrechetMean_iff_le hN _ _).mp hE ω.1
  rw [pooledSampleFrechetVariance_def, pooledSampleFrechetVariance_def] at hle
  rw [pooledSampleFrechetVariance_def, pooledSampleFrechetVariance_def]; exact hle

/-! ### 1. Pooled Sample Fréchet Variance Display Discrepancy -/

section PooledVarianceDiscrepancy

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- Literal pooled-variance expression $\sum_{j=1}^J \frac{1}{n_j} \sum_{i=1}^{n_j}
d(\hat{\mu}_j, X_{ji})^2$ summing unweighted within-group average squared distances around the
group sample centers `μ_grp j`. -/
def literalSourcePooledVar {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_grp : Fin J → Ω) : ℝ :=
  ∑ j : Fin J, (n j : ℝ)⁻¹ * ∑ i : Fin (n j), dist (μ_grp j) (X j i) ^ 2

/-- Definitional unfolding of `literalSourcePooledVar`. -/
theorem literalSourcePooledVar_def {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_grp : Fin J → Ω) :
    literalSourcePooledVar X μ_grp =
      ∑ j : Fin J, (n j : ℝ)⁻¹ * ∑ i : Fin (n j), dist (μ_grp j) (X j i) ^ 2 := by
  rfl

/-- `literalSourcePooledVar` equals the unweighted sum of within-group sample Fréchet variances. -/
theorem literalSourcePooledVar_eq_sum_sampleFrechetVariance {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, Fin (n j) → Ω) (μ_grp : Fin J → Ω) :
    literalSourcePooledVar X μ_grp =
      ∑ j : Fin J, sampleFrechetVariance (X j) (μ_grp j) := by
  rw [literalSourcePooledVar_def]
  exact Finset.sum_congr rfl fun _ _ ↦ (sampleFrechetVariance_def _ _).symm

/-- Between-group ANOVA statistic obtained by substituting `literalSourcePooledVar` in place of
`pooledSampleFrechetVariance`. -/
def literalSourceAnovaFStat {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_grp : Fin J → Ω) : ℝ :=
  literalSourcePooledVar X μ_grp -
    ∑ j : Fin J, groupProportion n j * sampleFrechetVariance (X j) (μ_grp j)

/-- Definitional unfolding of `literalSourceAnovaFStat`. -/
theorem literalSourceAnovaFStat_def {J : ℕ} {n : Fin J → ℕ} (X : ∀ j : Fin J, Fin (n j) → Ω)
    (μ_grp : Fin J → Ω) :
    literalSourceAnovaFStat X μ_grp =
      literalSourcePooledVar X μ_grp -
        ∑ j : Fin J, groupProportion n j * sampleFrechetVariance (X j) (μ_grp j) := by
  rfl

/-- `literalSourceAnovaFStat` reduces to $\sum_{j=1}^J (1 - \gamma_j) \widehat{\sigma_j^2}$, a
purely within-group variance combination insensitive to shifts between group centers. -/
theorem literalSourceAnovaFStat_eq_sum_one_sub_groupProportion {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, Fin (n j) → Ω) (μ_grp : Fin J → Ω) :
    literalSourceAnovaFStat X μ_grp =
      ∑ j : Fin J, (1 - groupProportion n j) * sampleFrechetVariance (X j) (μ_grp j) := by
  rw [literalSourceAnovaFStat_def, literalSourcePooledVar_eq_sum_sampleFrechetVariance,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def e1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ r

private theorem e1_zero : e1 0 = 0 := by ext i; simp [e1]

private theorem dist_e1 (a b : ℝ) : dist (e1 a) (e1 b) = |a - b| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]; simp [e1, Real.sqrt_sq_eq_abs]

private theorem finiteMean_two_e1 (a b : ℝ) :
    TauCeti.finiteMean ℝ ![e1 a, e1 b] = e1 ((a + b) / 2) := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum]; ext i; fin_cases i; simp [e1, Fin.sum_univ_two]; ring

private theorem finiteMean_three_e1 (a b c : ℝ) :
    TauCeti.finiteMean ℝ ![e1 a, e1 b, e1 c] = e1 ((a + b + c) / 3) := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum]; ext i; fin_cases i; simp [e1, Fin.sum_univ_three]; ring

private abbrev Ball1 : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2

private def toBall1 (r : ℝ) (hr : |r| ≤ 2) : Ball1 :=
  ⟨e1 r, by rw [Metric.mem_closedBall, ← e1_zero, dist_e1]; simpa using hr⟩

/-- Two-way Euclidean statement-discrepancy witness for `literalSourceAnovaFStat` with `J = 2` and
positive group sizes `n = fun _ ↦ 2`:
1. For two identical spread groups `![-1, 1]` and `![-1, 1]`, the unique group and pooled sample
   Fréchet means all coincide at `0` so the between-group sum of squares and `anovaFStat` equal
   `0`, whereas `literalSourceAnovaFStat = 1`.
2. For two distinct constant groups `![0, 0]` and `![2, 2]`, the unique group sample Fréchet means
   differ and `anovaFStat = 1`, whereas `literalSourceAnovaFStat = 0`. -/
theorem exists_literalSourceAnovaFStat_ne_betweenGroup :
    (∃ (X : ∀ _ : Fin 2, Fin 2 → EuclideanSpace ℝ (Fin 1))
        (μ_p : EuclideanSpace ℝ (Fin 1))
        (μ_grp : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ ω, IsPooledSampleFrechetMean (n := fun _ ↦ 2) X ω ↔ ω = μ_p) ∧
      (∀ j ω, IsSampleFrechetMean (X j) ω ↔ ω = μ_grp j) ∧
      ∑ j : Fin 2, groupProportion (fun _ ↦ 2) j * ‖μ_grp j - μ_p‖ ^ 2 = 0 ∧
      anovaFStat (n := fun _ ↦ 2) X μ_p μ_grp = 0 ∧
      literalSourceAnovaFStat (n := fun _ ↦ 2) X μ_grp = 1) ∧
    (∃ (X : ∀ _ : Fin 2, Fin 2 → EuclideanSpace ℝ (Fin 1))
        (μ_p : EuclideanSpace ℝ (Fin 1))
        (μ_grp : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ ω, IsPooledSampleFrechetMean (n := fun _ ↦ 2) X ω ↔ ω = μ_p) ∧
      (∀ j ω, IsSampleFrechetMean (X j) ω ↔ ω = μ_grp j) ∧
      anovaFStat (n := fun _ ↦ 2) X μ_p μ_grp = 1 ∧
      literalSourceAnovaFStat (n := fun _ ↦ 2) X μ_grp = 0) := by
  have hN : totalSampleSize (fun _ : Fin 2 ↦ 2) = 4 := by simp [totalSampleSize_def]
  have hN_pos : 0 < totalSampleSize (fun _ : Fin 2 ↦ 2) := by omega
  have hprop (j : Fin 2) : groupProportion (fun _ : Fin 2 ↦ 2) j = 1 / 2 := by
    simp [groupProportion_def, hN]; norm_num
  constructor
  · let X1 : ∀ _ : Fin 2, Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ ![e1 (-1), e1 1]
    have hfm : TauCeti.finiteMean ℝ ![e1 (-1), e1 1] = 0 := by
      rw [finiteMean_two_e1]; simpa using e1_zero
    refine ⟨X1, 0, fun _ ↦ 0, ?_, ?_, by simp,
      anovaFStat_eq_zero_of_const_mean _ fun _ ↦ rfl, ?_⟩
    · intro ω; rw [isPooledSampleFrechetMean_euclidean_iff hN_pos]; simp [X1, hfm]
    · intro j ω; rw [isSampleFrechetMean_euclidean_iff (by decide)]; simp [X1, hfm]
    · rw [literalSourceAnovaFStat_eq_sum_one_sub_groupProportion]
      have hvar : sampleFrechetVariance ![e1 (-1), e1 1] 0 = 1 := by
        rw [sampleFrechetVariance_def, Fin.sum_univ_two, ← e1_zero]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_e1]; norm_num
      simp [X1, hprop, hvar]; norm_num
  · let X2 : ∀ _ : Fin 2, Fin 2 → EuclideanSpace ℝ (Fin 1) := ![![e1 0, e1 0], ![e1 2, e1 2]]
    have hfm0 : TauCeti.finiteMean ℝ ![e1 0, e1 0] = e1 0 := by rw [finiteMean_two_e1]; norm_num
    have hfm2 : TauCeti.finiteMean ℝ ![e1 2, e1 2] = e1 2 := by rw [finiteMean_two_e1]; norm_num
    have hpool_eq :
        (∑ j : Fin 2, groupProportion (fun _ : Fin 2 ↦ 2) j • TauCeti.finiteMean ℝ (X2 j)) =
          e1 1 := by
      rw [Fin.sum_univ_two]
      simp only [X2, Matrix.cons_val_zero, Matrix.cons_val_one, hfm0, hfm2, hprop]
      ext i; fin_cases i; simp [e1]
    have hgrp : ∀ j : Fin 2, IsSampleFrechetMean (X2 j) (![e1 0, e1 2] j) := by
      intro j; rw [isSampleFrechetMean_euclidean_iff (by decide)]
      fin_cases j <;> simp [X2, hfm0, hfm2]
    refine ⟨X2, e1 1, ![e1 0, e1 2],
      fun ω ↦ by rw [isPooledSampleFrechetMean_euclidean_iff hN_pos, hpool_eq],
      fun j ω ↦ by rw [isSampleFrechetMean_euclidean_iff (by decide)]; fin_cases j <;>
        simp [X2, hfm0, hfm2], ?_, ?_⟩
    · rw [anovaFStat_euclidean_eq (fun _ ↦ by decide) X2 (e1 1) hgrp]
      have h0 : ‖e1 0 - e1 1‖ = 1 := by rw [← dist_eq_norm, dist_e1]; norm_num
      have h1 : ‖e1 2 - e1 1‖ = 1 := by rw [← dist_eq_norm, dist_e1]; norm_num
      simp [Fin.sum_univ_two, hprop, h0, h1]; norm_num
    · rw [literalSourceAnovaFStat_eq_sum_one_sub_groupProportion]
      simp [X2, Fin.sum_univ_two, sampleFrechetVariance_def]

/-- Bounded-metric-space counterpart of `exists_literalSourceAnovaFStat_ne_betweenGroup`, realized
on the compact closed ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2`. -/
theorem exists_boundedSpace_literalSourceAnovaFStat_ne_anovaFStat :
    ∃ (Ω : Type) (_ : MetricSpace Ω) (_ : BoundedSpace Ω) (_ : MeasurableSpace Ω)
      (_ : BorelSpace Ω) (_ : Nonempty Ω),
      (∃ (X : ∀ _ : Fin 2, Fin 2 → Ω) (μ_p : Ω) (μ_grp : Fin 2 → Ω),
        IsPooledSampleFrechetMean (n := fun _ ↦ 2) X μ_p ∧
        (∀ j, IsSampleFrechetMean (X j) (μ_grp j)) ∧
        anovaFStat (n := fun _ ↦ 2) X μ_p μ_grp = 0 ∧
        literalSourceAnovaFStat (n := fun _ ↦ 2) X μ_grp = 1) ∧
      (∃ (X : ∀ _ : Fin 2, Fin 2 → Ω) (μ_p : Ω) (μ_grp : Fin 2 → Ω),
        IsPooledSampleFrechetMean (n := fun _ ↦ 2) X μ_p ∧
        (∀ j, IsSampleFrechetMean (X j) (μ_grp j)) ∧
        anovaFStat (n := fun _ ↦ 2) X μ_p μ_grp = 1 ∧
        literalSourceAnovaFStat (n := fun _ ↦ 2) X μ_grp = 0) := by
  have hN : totalSampleSize (fun _ : Fin 2 ↦ 2) = 4 := by simp [totalSampleSize_def]
  have hN_pos : 0 < totalSampleSize (fun _ : Fin 2 ↦ 2) := by omega
  have hprop (j : Fin 2) : groupProportion (fun _ : Fin 2 ↦ 2) j = 1 / 2 := by
    simp [groupProportion_def, hN]; norm_num
  let bm1 : Ball1 := toBall1 (-1) (by norm_num)
  let b0 : Ball1 := toBall1 0 (by norm_num)
  let b1 : Ball1 := toBall1 1 (by norm_num)
  let b2 : Ball1 := toBall1 2 (by norm_num)
  refine ⟨Ball1, inferInstance, boundedSpace_closedBall 2, inferInstance, inferInstance, ⟨b0⟩,
    ?_, ?_⟩
  · let X : ∀ _ : Fin 2, Fin 2 → Ball1 := fun _ ↦ ![bm1, b1]
    have hE : ∀ ω, IsSampleFrechetMean (fun i ↦ (![bm1, b1] i).1) ω ↔ ω = b0.1 := by
      intro ω; rw [isSampleFrechetMean_euclidean_iff (by decide)]
      have heq : (fun i ↦ (![bm1, b1] i).1) = ![e1 (-1), e1 1] := by
        ext i k; fin_cases i <;> simp [bm1, b1, toBall1]
      rw [heq, finiteMean_two_e1]; norm_num; rfl
    have hgrp : ∀ j : Fin 2, IsSampleFrechetMean (X j) b0 :=
      fun _ ↦ (isSampleFrechetMean_subtype_iff (by decide) ![bm1, b1] hE b0).mpr rfl
    refine ⟨X, b0, fun _ ↦ b0,
      isPooledSampleFrechetMean_of_common hN_pos (fun _ ↦ by decide) X hgrp, hgrp,
      anovaFStat_eq_zero_of_const_mean _ fun _ ↦ rfl, ?_⟩
    rw [literalSourceAnovaFStat_eq_sum_one_sub_groupProportion]
    have hvar : sampleFrechetVariance ![bm1, b1] b0 = 1 := by
      rw [sampleFrechetVariance_def, Fin.sum_univ_two]
      change (2 : ℝ)⁻¹ * (dist (e1 0) (e1 (-1)) ^ 2 + dist (e1 0) (e1 1) ^ 2) = 1
      rw [dist_e1, dist_e1]; norm_num
    simp [X, hprop, hvar]; norm_num
  · let X : ∀ _ : Fin 2, Fin 2 → Ball1 := ![![b0, b0], ![b2, b2]]
    have hgrp : ∀ j : Fin 2, IsSampleFrechetMean (X j) (![b0, b2] j) := by
      intro j; rw [isSampleFrechetMean_iff_sum_le (by decide)]
      intro ω; fin_cases j <;> simp [sampleFrechetVariance_def, X, Fin.sum_univ_two]
    have hpoolE : IsPooledSampleFrechetMean (n := fun _ ↦ 2) (fun j i ↦ (X j i).1) b1.1 := by
      rw [isPooledSampleFrechetMean_euclidean_iff hN_pos, Fin.sum_univ_two]
      have h0 : TauCeti.finiteMean ℝ (fun i ↦ (X 0 i).1) = e1 0 := by
        have : (fun i ↦ (X 0 i).1) = ![e1 0, e1 0] := by ext i k; fin_cases i <;> rfl
        rw [this, finiteMean_two_e1]; norm_num
      have h2 : TauCeti.finiteMean ℝ (fun i ↦ (X 1 i).1) = e1 2 := by
        have : (fun i ↦ (X 1 i).1) = ![e1 2, e1 2] := by ext i k; fin_cases i <;> rfl
        rw [this, finiteMean_two_e1]; norm_num
      rw [h0, h2, hprop 0, hprop 1]; ext k; fin_cases k; simp [b1, toBall1, e1]
    refine ⟨X, b1, ![b0, b2],
      isPooledSampleFrechetMean_subtype_of_euclidean hN_pos X hpoolE, hgrp, ?_, ?_⟩
    · rw [anovaFStat_def, pooledSampleFrechetVariance_def, hN]
      have hd10 : dist b1 b0 = 1 := by change dist (e1 1) (e1 0) = 1; rw [dist_e1]; norm_num
      have hd12 : dist b1 b2 = 1 := by change dist (e1 1) (e1 2) = 1; rw [dist_e1]; norm_num
      simp [X, Fin.sum_univ_two, sampleFrechetVariance_def, hd10, hd12]; norm_num
    · rw [literalSourceAnovaFStat_eq_sum_one_sub_groupProportion]
      simp [X, Fin.sum_univ_two, sampleFrechetVariance_def]

end PooledVarianceDiscrepancy

/-! ### 2. Population Fréchet Covariance Matrix Non-Degeneracy Discrepancy -/

section PopulationCovMatrixDiscrepancy

private def unifFin3 : Measure (Fin 3) := sampleEmpiricalMeasure (id : Fin 3 → Fin 3)

private theorem isProbabilityMeasure_unifFin3 : IsProbabilityMeasure unifFin3 :=
  isProbabilityMeasure_sampleEmpiricalMeasure (by decide) id

private theorem integral_unifFin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 3 → E) :
    ∫ ω, f ω ∂unifFin3 = (3 : ℝ)⁻¹ • (f 0 + f 1 + f 2) := by
  rw [unifFin3, sampleEmpiricalMeasure_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [Fin.sum_univ_three]

private theorem unifFin3_ne_zero_of_mem {s : Set (Fin 3)} {i : Fin 3} (hi : i ∈ s) :
    unifFin3 s ≠ 0 := by
  rw [unifFin3, sampleEmpiricalMeasure_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply MeasurableSet.of_discrete]
  simp only [Fintype.card_fin, id_eq, ne_eq, mul_eq_zero, ENNReal.inv_eq_zero,
    ENNReal.natCast_ne_top, false_or]
  intro hsum
  have hi0 := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
  simp [Set.indicator_of_mem hi] at hi0

private theorem map_unifFin3_eq_sampleEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω]
    (Y : Fin 3 → Ω) :
    unifFin3.map Y = sampleEmpiricalMeasure Y := by
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, unifFin3, sampleEmpiricalMeasure_def,
    sampleEmpiricalMeasure_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply MeasurableSet.of_discrete,
    TauCeti.Probability.empiricalFiniteMeasure_apply hs]
  rfl

/-- Explicit three-point probability-space counterexample in `EuclideanSpace ℝ (Fin 1)` showing
that coordinatewise non-degeneracy of the distance vector $d_\mu(\mathbf{X})$ (unique marginal
Fréchet means with uniform quadratic well-separation, `L²` integrability, strictly positive scalar
variances `8 / 9`, strictly positive Fréchet variances `8 / 3`, and non-constant distance
coordinates) does not imply positive definiteness of `frechetCovMatrix`. -/
theorem exists_coord_nondeg_not_posDef_frechetCovMatrix :
    ∃ (P : Measure (Fin 3)) (_ : IsProbabilityMeasure P)
      (X : ∀ _ : Fin 2, Fin 3 → EuclideanSpace ℝ (Fin 1))
      (μ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ s ω, IsFrechetMean (P.map (X s)) ω ↔ ω = μ s) ∧
      (∀ s ε, 0 < ε → ∀ ω, ε < dist ω (μ s) →
        frechetVariance (P.map (X s)) (μ s) + ε ^ 2 ≤ frechetVariance (P.map (X s)) ω) ∧
      (∀ s, MemLp (fun ω ↦ dist (X s ω) (μ s)) 2 P) ∧
      (∀ s, Var[fun ω ↦ dist (X s ω) (μ s); P] = 8 / 9) ∧
      (∀ s, frechetVariance (P.map (X s)) (μ s) = 8 / 3) ∧
      (∀ s (c : ℝ), P {ω | popDistVec X μ ω s ≠ c} ≠ 0) ∧
      ¬ (frechetCovMatrix P X μ).PosDef := by
  have : IsProbabilityMeasure unifFin3 := isProbabilityMeasure_unifFin3
  let v : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![e1 (-2), e1 0, e1 2]
  let X : ∀ _ : Fin 2, Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ v
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hv_mean : TauCeti.finiteMean ℝ v = 0 := by
    rw [show v = ![e1 (-2), e1 0, e1 2] from rfl, finiteMean_three_e1]; simpa using e1_zero
  have hmap (s : Fin 2) : unifFin3.map (X s) = sampleEmpiricalMeasure v :=
    map_unifFin3_eq_sampleEmpiricalMeasure v
  refine ⟨unifFin3, inferInstance, X, μ, ?_, ?_, fun _ ↦ MemLp.of_discrete, ?_, ?_, ?_, ?_⟩
  · intro s ω
    rw [hmap s, ← isSampleFrechetMean_iff, isSampleFrechetMean_euclidean_iff (by decide), hv_mean]
  · intro s ε hε ω hdist
    rw [hmap s, frechetVariance_sampleEmpiricalMeasure, frechetVariance_sampleEmpiricalMeasure,
      sampleFrechetVariance_def, sampleFrechetVariance_def,
      euclidean_sample_sum_sq_eq (by decide) v ω, hv_mean, show μ s = 0 from rfl]
    have hd : ε ≤ ‖(0 : EuclideanSpace ℝ (Fin 1)) - ω‖ := by
      simpa [μ, dist_comm ω 0, dist_eq_norm] using hdist.le
    nlinarith
  · intro s
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_unifFin3]
    have hexp : (∫ ω, dist (X s ω) (μ s) ∂unifFin3) = 4 / 3 := by
      rw [integral_unifFin3]; simp [X, v, μ, ← e1_zero, dist_e1]; norm_num
    rw [hexp]; simp [X, v, μ, ← e1_zero, dist_e1]; norm_num
  · intro s
    rw [hmap s, frechetVariance_sampleEmpiricalMeasure, sampleFrechetVariance_def]
    simp [v, μ, ← e1_zero, dist_e1, Fin.sum_univ_three]; norm_num
  · intro s c
    by_cases hc : c = 2
    · exact unifFin3_ne_zero_of_mem (i := 1)
        (by simp [popDistVec_apply, X, v, μ, ← e1_zero, hc])
    · exact unifFin3_ne_zero_of_mem (i := 0)
        (by simp [popDistVec_apply, X, v, μ, ← e1_zero, dist_e1, Ne.symm hc])
  · intro hpd
    let z : Fin 2 → ℝ := ![1, -1]
    have hz : z ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [z] at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hz
    have hdot (i : Fin 3) : z ⬝ᵥ popDistVec X μ i = 0 := by
      simp [dotProduct, Fin.sum_univ_two, z, popDistVec_apply, X, μ]
    have hzero : star z ⬝ᵥ (frechetCovMatrix unifFin3 X μ *ᵥ z) = 0 := by
      rw [star_trivial, dotProduct_mulVec_frechetCovMatrix_eq_integral_sq unifFin3 X μ
        (fun _ ↦ MemLp.of_discrete) z, integral_unifFin3]
      simp [hdot]
    linarith

/-- Bounded-metric-space counterpart of `exists_coord_nondeg_not_posDef_frechetCovMatrix` on the
compact closed ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2`. -/
theorem exists_boundedSpace_coord_nondeg_not_posDef_frechetCovMatrix :
    ∃ (Ω : Fin 2 → Type) (_ : ∀ s, MetricSpace (Ω s)) (_ : ∀ s, BoundedSpace (Ω s))
      (_ : ∀ s, MeasurableSpace (Ω s)) (_ : ∀ s, BorelSpace (Ω s)) (_ : ∀ s, Nonempty (Ω s))
      (P : Measure (Fin 3)) (_ : IsProbabilityMeasure P)
      (X : ∀ s, Fin 3 → Ω s) (μ : ∀ s, Ω s),
      (∀ s ω, IsFrechetMean (P.map (X s)) ω ↔ ω = μ s) ∧
      (∀ s, 0 < Var[fun ω ↦ dist (X s ω) (μ s); P]) ∧
      (∀ s, 0 < frechetVariance (P.map (X s)) (μ s)) ∧
      (∀ s (c : ℝ), P {ω | popDistVec X μ ω s ≠ c} ≠ 0) ∧
      ¬ (frechetCovMatrix P X μ).PosDef := by
  have : IsProbabilityMeasure unifFin3 := isProbabilityMeasure_unifFin3
  let b0 : Ball1 := toBall1 0 (by norm_num)
  let vb : Fin 3 → Ball1 := ![toBall1 (-2) (by norm_num), b0, toBall1 2 (by norm_num)]
  let X : ∀ _ : Fin 2, Fin 3 → Ball1 := fun _ ↦ vb
  let μ : Fin 2 → Ball1 := fun _ ↦ b0
  have hvE : (fun i ↦ (vb i).1) = ![e1 (-2), e1 0, e1 2] := by ext i k; fin_cases i <;> rfl
  have hmeanE : ∀ ω, IsSampleFrechetMean (fun i ↦ (vb i).1) ω ↔ ω = b0.1 := by
    intro ω; rw [isSampleFrechetMean_euclidean_iff (by decide), hvE, finiteMean_three_e1]
    norm_num; rfl
  refine ⟨fun _ ↦ Ball1, fun _ ↦ inferInstance, fun _ ↦ boundedSpace_closedBall 2,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ ⟨b0⟩, unifFin3, inferInstance, X, μ,
    fun _ ω ↦ (map_unifFin3_eq_sampleEmpiricalMeasure vb ▸ isSampleFrechetMean_iff.symm).trans
      (isSampleFrechetMean_subtype_iff (by decide) vb hmeanE ω),
    ?_, ?_, ?_, ?_⟩
  · intro s
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_unifFin3]
    have hexp : (∫ ω, dist (X s ω) (μ s) ∂unifFin3) = 4 / 3 := by
      rw [integral_unifFin3]; simp [X, vb, μ, b0, toBall1, Subtype.dist_eq, dist_e1]; norm_num
    rw [hexp]; simp [X, vb, μ, b0, toBall1, Subtype.dist_eq, dist_e1]; norm_num
  · intro s
    rw [map_unifFin3_eq_sampleEmpiricalMeasure, frechetVariance_sampleEmpiricalMeasure,
      sampleFrechetVariance_def]
    simp [X, vb, μ, b0, toBall1, Subtype.dist_eq, dist_e1, Fin.sum_univ_three]
  · intro s c
    by_cases hc : c = 2
    · exact unifFin3_ne_zero_of_mem (i := 1)
        (by simp [popDistVec_apply, X, vb, μ, b0, toBall1, Subtype.dist_eq, hc])
    · refine unifFin3_ne_zero_of_mem (i := 0) ?_
      simp [popDistVec_apply, X, vb, μ, b0, toBall1, Subtype.dist_eq, dist_e1, Ne.symm hc]
  · intro hpd
    let z : Fin 2 → ℝ := ![1, -1]
    have hz : z ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [z] at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hz
    have hdot (i : Fin 3) : z ⬝ᵥ popDistVec X μ i = 0 := by
      simp [dotProduct, Fin.sum_univ_two, z, popDistVec_apply, X, μ]
    have hzero : star z ⬝ᵥ (frechetCovMatrix unifFin3 X μ *ᵥ z) = 0 := by
      rw [star_trivial, dotProduct_mulVec_frechetCovMatrix_eq_integral_sq unifFin3 X μ
        (fun _ ↦ MemLp.of_discrete) z, integral_unifFin3]
      simp [hdot]
    linarith

end PopulationCovMatrixDiscrepancy

/-! ### 3. Centered Sample Fréchet Correlation Matrix Singularity Discrepancy -/

section CenteredCorrMatrixDiscrepancy

private def e2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private theorem dist_e2_zero_eq (a b r : ℝ) (hr : 0 ≤ r) (hab : a ^ 2 + b ^ 2 = r ^ 2) :
    dist (e2 a b) 0 = r := by
  rw [dist_zero_right, EuclideanSpace.norm_eq]
  simp only [e2, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  rw [hab, Real.sqrt_sq hr]

private theorem finiteMean_three_e2_zero {a1 b1 a2 b2 a3 b3 : ℝ}
    (ha : a1 + a2 + a3 = 0) (hb : b1 + b2 + b3 = 0) :
    TauCeti.finiteMean ℝ ![e2 a1 b1, e2 a2 b2, e2 a3 b3] = 0 := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum]
  ext k; fin_cases k <;> simp [e2, Fin.sum_univ_three] <;> linarith

private def corrWitE : ∀ _ : Fin 2, Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![![e2 4 3, e2 4 (-3), e2 (-8) 0], ![e2 9 12, e2 9 (-12), e2 (-18) 0]]

private theorem corrWitE_props :
    let μ_hat : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ s ω, IsSampleFrechetMean (corrWitE s) ω ↔ ω = μ_hat s) ∧
    (∀ s, 0 < (3 : ℝ)⁻¹ *
      ∑ i : Fin 3,
        (dist (corrWitE s i) (μ_hat s) - sampleMeanDist (corrWitE s) (μ_hat s)) ^ 2) ∧
    Submodule.span ℝ (Set.range (sampleDistVec corrWitE μ_hat)) = ⊤ ∧
    (sampleFrechetCovMatrix corrWitE μ_hat).PosDef ∧
    sampleCenteredCorrMatrix corrWitE μ_hat = Matrix.of (fun _ _ ↦ (1 : ℝ)) ∧
    (sampleCenteredCorrMatrix corrWitE μ_hat).PosSemidef ∧
    (sampleCenteredCorrMatrix corrWitE μ_hat).det = 0 ∧
    ¬ IsUnit (sampleCenteredCorrMatrix corrWitE μ_hat) ∧
    ¬ (sampleCenteredCorrMatrix corrWitE μ_hat).PosDef := by
  intro μ_hat
  have hd00 : dist (corrWitE 0 0) 0 = 5 := dist_e2_zero_eq 4 3 5 (by norm_num) (by norm_num)
  have hd01 : dist (corrWitE 0 1) 0 = 5 := dist_e2_zero_eq 4 (-3) 5 (by norm_num) (by norm_num)
  have hd02 : dist (corrWitE 0 2) 0 = 8 := dist_e2_zero_eq (-8) 0 8 (by norm_num) (by norm_num)
  have hd10 : dist (corrWitE 1 0) 0 = 15 := dist_e2_zero_eq 9 12 15 (by norm_num) (by norm_num)
  have hd11 : dist (corrWitE 1 1) 0 = 15 :=
    dist_e2_zero_eq 9 (-12) 15 (by norm_num) (by norm_num)
  have hd12 : dist (corrWitE 1 2) 0 = 18 :=
    dist_e2_zero_eq (-18) 0 18 (by norm_num) (by norm_num)
  have hm0 : sampleMeanDist (corrWitE 0) 0 = 6 := by
    rw [sampleMeanDist_def, Fin.sum_univ_three, hd00, hd01, hd02]; norm_num
  have hm1 : sampleMeanDist (corrWitE 1) 0 = 16 := by
    rw [sampleMeanDist_def, Fin.sum_univ_three, hd10, hd11, hd12]; norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hspan : Submodule.span ℝ (Set.range (sampleDistVec corrWitE μ_hat)) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hv0 : sampleDistVec corrWitE μ_hat 0 = ![5, 15] := by
      ext s; fin_cases s <;> simp [sampleDistVec_apply, μ_hat, hd00, hd10]
    have hv2 : sampleDistVec corrWitE μ_hat 2 = ![8, 18] := by
      ext s; fin_cases s <;> simp [sampleDistVec_apply, μ_hat, hd02, hd12]
    have hw_eq : w = (-(3 / 5 : ℝ) * w 0 + (4 / 15 : ℝ) * w 1) • (![5, 15] : Fin 2 → ℝ) +
        ((1 / 2 : ℝ) * w 0 - (1 / 6 : ℝ) * w 1) • (![8, 18] : Fin 2 → ℝ) := by
      ext s; fin_cases s <;> simp <;> ring
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, hv0⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, hv2⟩))
  have hcorr01 : sampleCenteredFrechetCorr (corrWitE 0) (corrWitE 1) 0 0 = 1 := by
    rw [sampleCenteredFrechetCorr_def, sampleCenteredFrechetCov_def]
    simp only [Fin.sum_univ_three, hd00, hd01, hd02, hd10, hd11, hd12, hm0, hm1]
    norm_num [hsqrt4]
  have hcorr10 : sampleCenteredFrechetCorr (corrWitE 1) (corrWitE 0) 0 0 = 1 := by
    rw [sampleCenteredFrechetCorr_def, sampleCenteredFrechetCov_def]
    simp only [Fin.sum_univ_three, hd00, hd01, hd02, hd10, hd11, hd12, hm0, hm1]
    norm_num [hsqrt4]
  have hmat : sampleCenteredCorrMatrix corrWitE μ_hat = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext s s'; fin_cases s <;> fin_cases s' <;> simp [μ_hat, hcorr01, hcorr10]
  have hpsd : (sampleCenteredCorrMatrix corrWitE μ_hat).PosSemidef :=
    posSemidef_sampleCenteredCorrMatrix corrWitE μ_hat
  have hdet : (sampleCenteredCorrMatrix corrWitE μ_hat).det = 0 := by
    rw [hmat, Matrix.det_fin_two]; norm_num
  have hnu : ¬ IsUnit (sampleCenteredCorrMatrix corrWitE μ_hat) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  refine ⟨?_, ?_, hspan, posDef_sampleFrechetCovMatrix (by decide) corrWitE μ_hat hspan,
    hmat, hpsd, hdet, hnu, fun hpd ↦ hnu hpd.isUnit⟩
  · intro s ω; rw [isSampleFrechetMean_euclidean_iff (by decide)]
    fin_cases s
    · have h0 : TauCeti.finiteMean ℝ (corrWitE 0) = 0 :=
        finiteMean_three_e2_zero (by norm_num) (by norm_num)
      simp [μ_hat, h0]
    · have h1 : TauCeti.finiteMean ℝ (corrWitE 1) = 0 :=
        finiteMean_three_e2_zero (by norm_num) (by norm_num)
      simp [μ_hat, h1]
  · intro s; fin_cases s
    · change 0 < (3 : ℝ)⁻¹ *
        ∑ i : Fin 3, (dist (corrWitE 0 i) 0 - sampleMeanDist (corrWitE 0) 0) ^ 2
      rw [Fin.sum_univ_three, hd00, hd01, hd02, hm0]; norm_num
    · change 0 < (3 : ℝ)⁻¹ *
        ∑ i : Fin 3, (dist (corrWitE 1 i) 0 - sampleMeanDist (corrWitE 1) 0) ^ 2
      rw [Fin.sum_univ_three, hd10, hd11, hd12, hm1]; norm_num

/-- Explicit `n = 3` sample in `EuclideanSpace ℝ (Fin 2)` whose sample Fréchet means are unique,
whose marginal centered distance variances are strictly positive, and whose sample distance
vectors span `Fin 2 → ℝ` so `sampleFrechetCovMatrix` is strictly positive definite, yet whose
centered sample Fréchet correlation matrix `sampleCenteredCorrMatrix` equals the positive
semidefinite all-ones matrix and is neither positive definite nor invertible. -/
theorem exists_not_posDef_sampleCenteredCorrMatrix_of_posDef_sampleCov :
    ∃ (X : ∀ _ : Fin 2, Fin 3 → EuclideanSpace ℝ (Fin 2))
      (μ_hat : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ s ω, IsSampleFrechetMean (X s) ω ↔ ω = μ_hat s) ∧
      (∀ s, 0 < (3 : ℝ)⁻¹ *
        ∑ i : Fin 3, (dist (X s i) (μ_hat s) - sampleMeanDist (X s) (μ_hat s)) ^ 2) ∧
      Submodule.span ℝ (Set.range (sampleDistVec X μ_hat)) = ⊤ ∧
      (sampleFrechetCovMatrix X μ_hat).PosDef ∧
      sampleCenteredCorrMatrix X μ_hat = Matrix.of (fun _ _ ↦ (1 : ℝ)) ∧
      (sampleCenteredCorrMatrix X μ_hat).PosSemidef ∧
      (sampleCenteredCorrMatrix X μ_hat).det = 0 ∧
      ¬ IsUnit (sampleCenteredCorrMatrix X μ_hat) ∧
      ¬ (sampleCenteredCorrMatrix X μ_hat).PosDef :=
  ⟨corrWitE, fun _ ↦ 0, corrWitE_props⟩

private abbrev Ball2 : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 18

private def toBall2 (a b r : ℝ) (hr : 0 ≤ r) (hab : a ^ 2 + b ^ 2 = r ^ 2) (hle : r ≤ 18) :
    Ball2 :=
  ⟨e2 a b, by rw [Metric.mem_closedBall, dist_e2_zero_eq a b r hr hab]; exact hle⟩

private def corrWitBall : ∀ _ : Fin 2, Fin 3 → Ball2 :=
  ![![toBall2 4 3 5 (by norm_num) (by norm_num) (by norm_num),
      toBall2 4 (-3) 5 (by norm_num) (by norm_num) (by norm_num),
      toBall2 (-8) 0 8 (by norm_num) (by norm_num) (by norm_num)],
    ![toBall2 9 12 15 (by norm_num) (by norm_num) (by norm_num),
      toBall2 9 (-12) 15 (by norm_num) (by norm_num) (by norm_num),
      toBall2 (-18) 0 18 (by norm_num) (by norm_num) (by norm_num)]]

private def zeroBall2 : Fin 2 → Ball2 :=
  fun _ ↦ ⟨0, Metric.mem_closedBall_self (by norm_num)⟩

/-- Bounded-metric-space counterpart of
`exists_not_posDef_sampleCenteredCorrMatrix_of_posDef_sampleCov` on the compact closed ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 18`. -/
theorem exists_boundedSpace_not_posDef_sampleCenteredCorrMatrix :
    ∃ (Ω : Fin 2 → Type) (_ : ∀ s, MetricSpace (Ω s)) (_ : ∀ s, BoundedSpace (Ω s))
      (_ : ∀ s, MeasurableSpace (Ω s)) (_ : ∀ s, BorelSpace (Ω s)) (_ : ∀ s, Nonempty (Ω s))
      (X : ∀ s, Fin 3 → Ω s) (μ_hat : ∀ s, Ω s),
      (∀ s ω, IsSampleFrechetMean (X s) ω ↔ ω = μ_hat s) ∧
      (∀ s, 0 < (3 : ℝ)⁻¹ *
        ∑ i : Fin 3, (dist (X s i) (μ_hat s) - sampleMeanDist (X s) (μ_hat s)) ^ 2) ∧
      (sampleFrechetCovMatrix X μ_hat).PosDef ∧
      (sampleCenteredCorrMatrix X μ_hat).PosSemidef ∧
      ¬ IsUnit (sampleCenteredCorrMatrix X μ_hat) ∧
      ¬ (sampleCenteredCorrMatrix X μ_hat).PosDef := by
  rcases corrWitE_props with ⟨hmeanE, hvarE, _, hpdE, _, hpsdE, _, hnuE, hnpdE⟩
  have hval (s : Fin 2) : (fun i ↦ (corrWitBall s i).1) = corrWitE s := by
    ext i k; fin_cases s <;> fin_cases i <;> rfl
  have hmd (s : Fin 2) : sampleMeanDist (corrWitBall s) (zeroBall2 s) =
      sampleMeanDist (corrWitE s) 0 := by
    rw [sampleMeanDist_def, sampleMeanDist_def, ← hval s]; rfl
  have hcov : sampleFrechetCovMatrix corrWitBall zeroBall2 =
      sampleFrechetCovMatrix corrWitE (fun _ ↦ 0) := by
    ext s s'
    rw [sampleFrechetCovMatrix_apply, sampleFrechetCovMatrix_apply, sampleFrechetCov_def,
      sampleFrechetCov_def, ← hval s, ← hval s']
    rfl
  have hcorr : sampleCenteredCorrMatrix corrWitBall zeroBall2 =
      sampleCenteredCorrMatrix corrWitE (fun _ ↦ 0) := by
    ext s s'; simp only [sampleCenteredCorrMatrix_apply]
    split_ifs
    · rfl
    · rw [sampleCenteredFrechetCorr_def, sampleCenteredFrechetCorr_def,
        sampleCenteredFrechetCov_def, sampleCenteredFrechetCov_def, hmd s, hmd s',
        ← hval s, ← hval s']
      rfl
  refine ⟨fun _ ↦ Ball2, fun _ ↦ inferInstance, fun _ ↦ boundedSpace_closedBall 18,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ ⟨zeroBall2 0⟩, corrWitBall, zeroBall2,
    fun s ω ↦ isSampleFrechetMean_subtype_iff (by decide) (corrWitBall s)
      (fun y ↦ by rw [hval s]; exact hmeanE s y) ω,
    fun s ↦ ?_, hcov ▸ hpdE, hcorr ▸ hpsdE, hcorr ▸ hnuE, hcorr ▸ hnpdE⟩
  have hs := hvarE s
  rw [← hmd s, ← hval s] at hs
  exact hs

end CenteredCorrMatrixDiscrepancy

end Papers.arxiv_2306_12066
