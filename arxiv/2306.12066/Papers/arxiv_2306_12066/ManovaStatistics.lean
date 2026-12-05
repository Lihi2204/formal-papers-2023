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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2306_12066.Anova
public import Papers.arxiv_2306_12066.Basic
public import Papers.arxiv_2306_12066.Covariance
public import Papers.arxiv_2306_12066.RiemannianGeometry

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Multi-Space Fréchet MANOVA Covariance Matrices and Test Statistics

This module formalizes the multi-group, multi-space Fréchet MANOVA framework from Sections 5.1,
5.2, and 5.3 of Fout and Fosdick (`arXiv:2306.12066v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_12066.manovaNullHypothesis`,
  `Papers.arxiv_2306_12066.pooledFrechetCovMatrix`,
  `Papers.arxiv_2306_12066.groupMeanFrechetCovMatrix`,
  `Papers.arxiv_2306_12066.pooledSampleFrechetCovMatrix`,
  `Papers.arxiv_2306_12066.sampleGroupMeanFrechetCovMatrix`: multi-space MANOVA null hypothesis
  ($\mathbf{\mu}_1 = \dots = \mathbf{\mu}_J$ and $\Sigma_1 = \dots = \Sigma_J$), population and
  sample pooled covariance matrices ($\Sigma_p, \widehat{\Sigma}_p$), and weighted group-mean
  covariance matrices ($\Sigma_g, \widehat{\Sigma}_g$), with $\Sigma_p = \Sigma_g$ under the null.
* `Papers.arxiv_2306_12066.pillaiFrechetTrace`,
  `Papers.arxiv_2306_12066.pillaiFrechetTrace_eq_trace_one_sub`,
  `Papers.arxiv_2306_12066.pillaiFrechetTrace_eq_sum_eigenvalues`,
  `Papers.arxiv_2306_12066.betweenGroupDistSSP`,
  `Papers.arxiv_2306_12066.withinGroupDistSSP`,
  `Papers.arxiv_2306_12066.pillaiDistTrace`: classical MANOVA adaptations
  $\Lambda_{\mathrm{pillai}}$ and $\Lambda_{\mathrm{pillai}, d}$, spectral trace identity via
  $I - \Sigma_p^{-1/2} \Sigma_g \Sigma_p^{-1/2}$, Euclidean distance SSP decomposition, and sharp
  bounds $0 \le \Lambda_{\mathrm{pillai}, d} \le |S|$.
* `Papers.arxiv_2306_12066.riemMeanStatEuc`, `Papers.arxiv_2306_12066.riemMeanStatAIRM`,
  `Papers.arxiv_2306_12066.riemMeanStatLERM`, `Papers.arxiv_2306_12066.riemCovStatEuc`,
  `Papers.arxiv_2306_12066.riemCovStatAIRM`, `Papers.arxiv_2306_12066.riemCovStatLERM`,
  `Papers.arxiv_2306_12066.sampleCenteredCorrMatrix`,
  `Papers.arxiv_2306_12066.posSemidef_sampleCenteredCorrMatrix`,
  `Papers.arxiv_2306_12066.riemCorrStatEuc`, `Papers.arxiv_2306_12066.riemCorrStatAIRM`,
  `Papers.arxiv_2306_12066.riemCorrStatLERM`: Riemannian SPD geometry test statistics for means,
  covariances, and centered correlation matrices across Euclidean, AIRM, and LERM metrics.
* `Papers.arxiv_2306_12066.covAnovaFStat`, `Papers.arxiv_2306_12066.sampleVarOfFrechetCov`,
  `Papers.arxiv_2306_12066.covAnovaUStat`, `Papers.arxiv_2306_12066.covAnovaTStat`: pairwise
  Fréchet ANOVA statistics $F_{ss'}$, $U_{ss'}$, and $T_{ss'}$ for Fréchet covariances.

## Source correspondence

* Section 5 & Section 5.1 (`main.tex` lines 377–431): `manovaNullHypothesis`, $\Sigma_p$,
  $\widehat{\Sigma}_p$, $\Sigma_g$, $\widehat{\Sigma}_g$, $\Lambda_{\mathrm{pillai}}$, and
  $\Lambda_{\mathrm{pillai}, d}$.
* Section 5.2 (`main.tex` lines 432–481): $R_{\mu, *}$, $R_{\Sigma, *}$, centered sample
  correlation matrix $\widehat{P}_j$, and $R_{P, *}$.
* Section 5.3 (`main.tex` lines 482–499): $T_{ss'}$, $F_{ss'}$, and $U_{ss'}$.

## Formalization Notes

* Formalization note on Section 5.2 (`main.tex` lines 474–478): $\widehat{P}_j$ is always positive
  semidefinite (`posSemidef_sampleCenteredCorrMatrix`), whereas positive definiteness of
  $\widehat{\Sigma}_j$ alone does not force $\widehat{P}_j$ to be strictly positive definite (see
  `Papers/arxiv_2306_12066/Errata.lean` and `README.md#formalization-notes`). Zero-vanishing
  characterizations for `riemCorrStatAIRM` and `riemCorrStatLERM` therefore include explicit
  `PosDef` hypotheses on the group correlation matrices.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius BigOperators

/-! ### 1. Multi-Space Null Hypothesis and Group / Pooled Covariance Matrices -/

section NullAndPopCovariances

variable {Ω₀ S : Type*} [MeasurableSpace Ω₀] {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
  {J : ℕ}

/-- Multi-space Fréchet MANOVA null hypothesis: equality of group mean vectors and group Fréchet
covariance matrices across all `J` groups. -/
def manovaNullHypothesis (P : Fin J → Measure Ω₀) (X : Fin J → ∀ s, Ω₀ → Ω s)
    (μ : Fin J → ∀ s, Ω s) : Prop :=
  (∀ j₁ j₂ : Fin J, ∀ s : S, μ j₁ s = μ j₂ s) ∧
    (∀ j₁ j₂ : Fin J,
      frechetCovMatrix (P j₁) (X j₁) (μ j₁) = frechetCovMatrix (P j₂) (X j₂) (μ j₂))

/-- Definitional unfolding of `manovaNullHypothesis`. -/
theorem manovaNullHypothesis_def (P : Fin J → Measure Ω₀) (X : Fin J → ∀ s, Ω₀ → Ω s)
    (μ : Fin J → ∀ s, Ω s) :
    manovaNullHypothesis P X μ =
      ((∀ j₁ j₂ : Fin J, ∀ s : S, μ j₁ s = μ j₂ s) ∧
        (∀ j₁ j₂ : Fin J,
          frechetCovMatrix (P j₁) (X j₁) (μ j₁) =
            frechetCovMatrix (P j₂) (X j₂) (μ j₂))) := by rfl

/-- Logical equivalence unfolding `manovaNullHypothesis`. -/
@[simp, grind =]
theorem manovaNullHypothesis_iff {P : Fin J → Measure Ω₀} {X : Fin J → ∀ s, Ω₀ → Ω s}
    {μ : Fin J → ∀ s, Ω s} :
    manovaNullHypothesis P X μ ↔
      (∀ j₁ j₂ : Fin J, ∀ s : S, μ j₁ s = μ j₂ s) ∧
        (∀ j₁ j₂ : Fin J,
          frechetCovMatrix (P j₁) (X j₁) (μ j₁) =
            frechetCovMatrix (P j₂) (X j₂) (μ j₂)) := by rfl

/-- Identical group laws, random object maps, and mean vectors satisfy `manovaNullHypothesis`. -/
theorem manovaNullHypothesis_of_eq {P : Fin J → Measure Ω₀} {X : Fin J → ∀ s, Ω₀ → Ω s}
    {μ : Fin J → ∀ s, Ω s} (hP : ∀ j₁ j₂ : Fin J, P j₁ = P j₂)
    (hX : ∀ j₁ j₂ : Fin J, X j₁ = X j₂) (hμ : ∀ j₁ j₂ : Fin J, ∀ s : S, μ j₁ s = μ j₂ s) :
    manovaNullHypothesis P X μ :=
  ⟨hμ, fun j₁ j₂ ↦ by rw [hP j₁ j₂, hX j₁ j₂, funext (hμ j₁ j₂)]⟩

/-- Population pooled Fréchet covariance matrix $\Sigma_p = \sum_{j=1}^J \gamma_j
\Sigma_j(\mathbf{\mu}_p)$ around `μ_p`. -/
def pooledFrechetCovMatrix (γ : Fin J → ℝ) (P : Fin J → Measure Ω₀)
    (X : Fin J → ∀ s, Ω₀ → Ω s) (μ_p : ∀ s, Ω s) : Matrix S S ℝ :=
  ∑ j : Fin J, γ j • frechetCovMatrix (P j) (X j) μ_p

/-- Definitional unfolding of `pooledFrechetCovMatrix`. -/
theorem pooledFrechetCovMatrix_def (γ : Fin J → ℝ) (P : Fin J → Measure Ω₀)
    (X : Fin J → ∀ s, Ω₀ → Ω s) (μ_p : ∀ s, Ω s) :
    pooledFrechetCovMatrix γ P X μ_p = ∑ j : Fin J, γ j • frechetCovMatrix (P j) (X j) μ_p := by
  rfl

/-- Entrywise formula for `pooledFrechetCovMatrix`. -/
@[simp, grind =]
theorem pooledFrechetCovMatrix_apply (γ : Fin J → ℝ) (P : Fin J → Measure Ω₀)
    (X : Fin J → ∀ s, Ω₀ → Ω s) (μ_p : ∀ s, Ω s) (s s' : S) :
    pooledFrechetCovMatrix γ P X μ_p s s' =
      ∑ j : Fin J, γ j * frechetCov (P j) (X j s) (X j s') (μ_p s) (μ_p s') := by
  simp [pooledFrechetCovMatrix_def, Matrix.sum_apply]

/-- Population weighted group-mean Fréchet covariance matrix $\Sigma_g = \sum_{j=1}^J \gamma_j
\Sigma_j$. -/
def groupMeanFrechetCovMatrix (γ : Fin J → ℝ) (P : Fin J → Measure Ω₀)
    (X : Fin J → ∀ s, Ω₀ → Ω s) (μ : Fin J → ∀ s, Ω s) : Matrix S S ℝ :=
  ∑ j : Fin J, γ j • frechetCovMatrix (P j) (X j) (μ j)

/-- Definitional unfolding of `groupMeanFrechetCovMatrix`. -/
theorem groupMeanFrechetCovMatrix_def (γ : Fin J → ℝ) (P : Fin J → Measure Ω₀)
    (X : Fin J → ∀ s, Ω₀ → Ω s) (μ : Fin J → ∀ s, Ω s) :
    groupMeanFrechetCovMatrix γ P X μ =
      ∑ j : Fin J, γ j • frechetCovMatrix (P j) (X j) (μ j) := by rfl

/-- Entrywise formula for `groupMeanFrechetCovMatrix`. -/
@[simp, grind =]
theorem groupMeanFrechetCovMatrix_apply (γ : Fin J → ℝ) (P : Fin J → Measure Ω₀)
    (X : Fin J → ∀ s, Ω₀ → Ω s) (μ : Fin J → ∀ s, Ω s) (s s' : S) :
    groupMeanFrechetCovMatrix γ P X μ s s' =
      ∑ j : Fin J, γ j * frechetCov (P j) (X j s) (X j s') (μ j s) (μ j s') := by
  simp [groupMeanFrechetCovMatrix_def, Matrix.sum_apply]

/-- Symmetry of `groupMeanFrechetCovMatrix`. -/
theorem isSymm_groupMeanFrechetCovMatrix (γ : Fin J → ℝ) (P : Fin J → Measure Ω₀)
    (X : Fin J → ∀ s, Ω₀ → Ω s) (μ : Fin J → ∀ s, Ω s) :
    (groupMeanFrechetCovMatrix γ P X μ).IsSymm := by
  rw [groupMeanFrechetCovMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_smul, (isSymm_frechetCovMatrix (P j) (X j) (μ j)).eq]

/-- Under `manovaNullHypothesis` with weights summing to `1`,
$\Sigma_p = \Sigma_g = \Sigma_{j_0}$. -/
theorem groupMeanFrechetCovMatrix_eq_of_manovaNullHypothesis {γ : Fin J → ℝ}
    (hγ : ∑ j : Fin J, γ j = 1) {P : Fin J → Measure Ω₀} {X : Fin J → ∀ s, Ω₀ → Ω s}
    {μ : Fin J → ∀ s, Ω s} (h₀ : manovaNullHypothesis P X μ) (j₀ : Fin J) :
    pooledFrechetCovMatrix γ P X (μ j₀) = groupMeanFrechetCovMatrix γ P X μ ∧
      groupMeanFrechetCovMatrix γ P X μ = frechetCovMatrix (P j₀) (X j₀) (μ j₀) := by
  rcases manovaNullHypothesis_iff.mp h₀ with ⟨hμ, hcov⟩
  refine ⟨?_, ?_⟩
  · rw [pooledFrechetCovMatrix_def, groupMeanFrechetCovMatrix_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [funext (hμ j₀ j)]
  · have hconst : ∑ j : Fin J, γ j • frechetCovMatrix (P j) (X j) (μ j) =
        ∑ j : Fin J, γ j • frechetCovMatrix (P j₀) (X j₀) (μ j₀) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hcov j j₀]
    rw [groupMeanFrechetCovMatrix_def, hconst, ← Finset.sum_smul, hγ, one_smul]

end NullAndPopCovariances

section PooledAndGroupSampleCovariances

/-- Pooled sample Fréchet covariance $\widehat{\sigma}_{pss'}$ across `J` groups. -/
def pooledSampleFrechetCov {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂]
    {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_p₁ : Ω₁) (μ_p₂ : Ω₂) : ℝ :=
  (totalSampleSize n : ℝ)⁻¹ *
    ∑ j : Fin J, ∑ i : Fin (n j), dist (X₁ j i) μ_p₁ * dist (X₂ j i) μ_p₂

/-- Definitional unfolding of `pooledSampleFrechetCov`. -/
theorem pooledSampleFrechetCov_def {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂]
    {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_p₁ : Ω₁) (μ_p₂ : Ω₂) :
    pooledSampleFrechetCov X₁ X₂ μ_p₁ μ_p₂ =
      (totalSampleSize n : ℝ)⁻¹ *
        ∑ j : Fin J, ∑ i : Fin (n j), dist (X₁ j i) μ_p₁ * dist (X₂ j i) μ_p₂ := by rfl

/-- Self-covariance `pooledSampleFrechetCov` equals `pooledSampleFrechetVariance`. -/
theorem pooledSampleFrechetCov_self {Ω₁ : Type*} [PseudoMetricSpace Ω₁] {J : ℕ} {n : Fin J → ℕ}
    (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁) (μ_p₁ : Ω₁) :
    pooledSampleFrechetCov X₁ X₁ μ_p₁ μ_p₁ = pooledSampleFrechetVariance X₁ μ_p₁ := by
  rw [pooledSampleFrechetCov_def, pooledSampleFrechetVariance_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [dist_comm (X₁ j i) μ_p₁, sq]

/-- `pooledSampleFrechetCov` as the `groupProportion`-weighted sum of group sample covariances. -/
theorem pooledSampleFrechetCov_eq_sum_groupProportion {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁]
    [PseudoMetricSpace Ω₂] {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_p₁ : Ω₁) (μ_p₂ : Ω₂) :
    pooledSampleFrechetCov X₁ X₂ μ_p₁ μ_p₂ =
      ∑ j : Fin J, groupProportion n j * sampleFrechetCov (X₁ j) (X₂ j) μ_p₁ μ_p₂ := by
  rw [pooledSampleFrechetCov_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (n j) with hnj | hnj
  · have : IsEmpty (Fin (n j)) := hnj ▸ Fin.isEmpty
    simp [groupProportion_def, hnj, sampleFrechetCov_def]
  · rw [sampleFrechetCov_def, ← mul_assoc, groupProportion_mul_inv hnj]

/-- Flattened pooled multi-space sample indexed by `Fin (totalSampleSize n)`. -/
def pooledSample {S : Type*} {Ω : S → Type*} {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (s : S) (k : Fin (totalSampleSize n)) : Ω s :=
  let p := finSigmaFinEquiv.symm (k.cast (totalSampleSize_def n))
  X p.1 s p.2

/-- Definitional unfolding of `pooledSample`. -/
theorem pooledSample_def {S : Type*} {Ω : S → Type*} {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) :
    pooledSample X = fun s k ↦
      X (finSigmaFinEquiv.symm (k.cast (totalSampleSize_def n))).1 s
        (finSigmaFinEquiv.symm (k.cast (totalSampleSize_def n))).2 := by rfl

/-- Coordinate evaluation of `pooledSample`. -/
@[simp, grind =]
theorem pooledSample_apply {S : Type*} {Ω : S → Type*} {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (s : S) (k : Fin (totalSampleSize n)) :
    pooledSample X s k =
      X (finSigmaFinEquiv.symm (k.cast (totalSampleSize_def n))).1 s
        (finSigmaFinEquiv.symm (k.cast (totalSampleSize_def n))).2 := by rfl

private lemma sum_fin_totalSampleSize {M : Type*} [AddCommMonoid M] {J : ℕ} {n : Fin J → ℕ}
    (f : Fin (totalSampleSize n) → M) :
    ∑ k : Fin (totalSampleSize n), f k =
      ∑ j : Fin J, ∑ i : Fin (n j),
        f ((finSigmaFinEquiv ⟨j, i⟩).cast (totalSampleSize_def n).symm) := by
  let e : ((j : Fin J) × Fin (n j)) ≃ Fin (totalSampleSize n) :=
    finSigmaFinEquiv.trans (finCongr (totalSampleSize_def n).symm)
  rw [← Equiv.sum_comp e f, Fintype.sum_sigma]
  rfl

/-- Evaluation of `pooledSample` on the flattened index of group `j`, observation `i`. -/
theorem pooledSample_finSigmaFinEquiv {S : Type*} {Ω : S → Type*} {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (s : S) (j : Fin J) (i : Fin (n j)) :
    pooledSample X s ((finSigmaFinEquiv ⟨j, i⟩).cast (totalSampleSize_def n).symm) = X j s i := by
  have h : finSigmaFinEquiv.symm
      (((finSigmaFinEquiv ⟨j, i⟩).cast (totalSampleSize_def n).symm).cast
        (totalSampleSize_def n)) = ⟨j, i⟩ := by simp
  rw [pooledSample_apply, h]

variable {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}

/-- Sample pooled Fréchet covariance matrix $\widehat{\Sigma}_p$. -/
def pooledSampleFrechetCovMatrix (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_p : ∀ s, Ω s) : Matrix S S ℝ :=
  sampleFrechetCovMatrix (pooledSample X) μ_p

/-- Definitional unfolding of `pooledSampleFrechetCovMatrix`. -/
theorem pooledSampleFrechetCovMatrix_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_p : ∀ s, Ω s) :
    pooledSampleFrechetCovMatrix X μ_p = sampleFrechetCovMatrix (pooledSample X) μ_p := by rfl

/-- Entrywise formula for `pooledSampleFrechetCovMatrix`. -/
@[simp, grind =]
theorem pooledSampleFrechetCovMatrix_apply (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_p : ∀ s, Ω s) (s s' : S) :
    pooledSampleFrechetCovMatrix X μ_p s s' =
      pooledSampleFrechetCov (fun j ↦ X j s) (fun j ↦ X j s') (μ_p s) (μ_p s') := by
  rw [pooledSampleFrechetCovMatrix_def, sampleFrechetCovMatrix_apply, sampleFrechetCov_def,
    pooledSampleFrechetCov_def, sum_fin_totalSampleSize]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [pooledSample_finSigmaFinEquiv, pooledSample_finSigmaFinEquiv]

/-- Diagonal entries of `pooledSampleFrechetCovMatrix` equal `pooledSampleFrechetVariance`. -/
theorem pooledSampleFrechetCovMatrix_diag_eq (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_p : ∀ s, Ω s) (s : S) :
    pooledSampleFrechetCovMatrix X μ_p s s =
      pooledSampleFrechetVariance (fun j ↦ X j s) (μ_p s) := by
  rw [pooledSampleFrechetCovMatrix_apply, pooledSampleFrechetCov_self]

/-- Weighted-sum representation of `pooledSampleFrechetCovMatrix` around `μ_p`. -/
theorem pooledSampleFrechetCovMatrix_eq_sum_groupProportion
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s) :
    pooledSampleFrechetCovMatrix X μ_p =
      ∑ j : Fin J, groupProportion n j • sampleFrechetCovMatrix (X j) μ_p := by
  ext s s'; simp [pooledSampleFrechetCov_eq_sum_groupProportion, Matrix.sum_apply]

/-- Symmetry of `pooledSampleFrechetCovMatrix`. -/
theorem isSymm_pooledSampleFrechetCovMatrix (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_p : ∀ s, Ω s) : (pooledSampleFrechetCovMatrix X μ_p).IsSymm :=
  isSymm_sampleFrechetCovMatrix (pooledSample X) μ_p

/-- Positive semidefiniteness of `pooledSampleFrechetCovMatrix`. -/
theorem posSemidef_pooledSampleFrechetCovMatrix [Finite S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s) :
    (pooledSampleFrechetCovMatrix X μ_p).PosSemidef :=
  posSemidef_sampleFrechetCovMatrix (pooledSample X) μ_p

/-- Positive definiteness of `pooledSampleFrechetCovMatrix` when pooled distance vectors span
`S → ℝ`. -/
theorem posDef_pooledSampleFrechetCovMatrix [Finite S] (hN : 0 < totalSampleSize n)
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (hspan : Submodule.span ℝ (Set.range (sampleDistVec (pooledSample X) μ_p)) = ⊤) :
    (pooledSampleFrechetCovMatrix X μ_p).PosDef :=
  posDef_sampleFrechetCovMatrix hN (pooledSample X) μ_p hspan

/-- Sample weighted group-mean Fréchet covariance matrix $\widehat{\Sigma}_g = \sum_{j=1}^J
\gamma_j \widehat{\Sigma}_j$. -/
def sampleGroupMeanFrechetCovMatrix (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : Matrix S S ℝ :=
  ∑ j : Fin J, groupProportion n j • sampleFrechetCovMatrix (X j) (μ_grp j)

/-- Definitional unfolding of `sampleGroupMeanFrechetCovMatrix`. -/
theorem sampleGroupMeanFrechetCovMatrix_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    sampleGroupMeanFrechetCovMatrix X μ_grp =
      ∑ j : Fin J, groupProportion n j • sampleFrechetCovMatrix (X j) (μ_grp j) := by rfl

/-- Entrywise formula for `sampleGroupMeanFrechetCovMatrix`. -/
@[simp, grind =]
theorem sampleGroupMeanFrechetCovMatrix_apply (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (s s' : S) :
    sampleGroupMeanFrechetCovMatrix X μ_grp s s' =
      ∑ j : Fin J,
        groupProportion n j * sampleFrechetCov (X j s) (X j s') (μ_grp j s) (μ_grp j s') := by
  simp [sampleGroupMeanFrechetCovMatrix_def, Matrix.sum_apply]

/-- Symmetry of `sampleGroupMeanFrechetCovMatrix`. -/
theorem isSymm_sampleGroupMeanFrechetCovMatrix (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : (sampleGroupMeanFrechetCovMatrix X μ_grp).IsSymm := by
  rw [sampleGroupMeanFrechetCovMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_smul, (isSymm_sampleFrechetCovMatrix (X j) (μ_grp j)).eq]

private lemma posSemidef_sum {ι : Type*} (s : Finset ι) {A : ι → Matrix S S ℝ}
    (hA : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hA a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Positive semidefiniteness of `sampleGroupMeanFrechetCovMatrix`. -/
theorem posSemidef_sampleGroupMeanFrechetCovMatrix [Finite S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    (sampleGroupMeanFrechetCovMatrix X μ_grp).PosSemidef := by
  rw [sampleGroupMeanFrechetCovMatrix_def]
  exact posSemidef_sum Finset.univ fun j _ ↦
    (posSemidef_sampleFrechetCovMatrix (X j) (μ_grp j)).smul (groupProportion_nonneg n j)

/-- Positive definiteness of `sampleGroupMeanFrechetCovMatrix` whenever at least one group `j₀`
with positive sample size has a positive definite sample covariance matrix. -/
theorem posDef_sampleGroupMeanFrechetCovMatrix [Finite S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    {j₀ : Fin J} (hn₀ : 0 < n j₀) (hpos₀ : (sampleFrechetCovMatrix (X j₀) (μ_grp j₀)).PosDef) :
    (sampleGroupMeanFrechetCovMatrix X μ_grp).PosDef := by
  rw [sampleGroupMeanFrechetCovMatrix_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hN : 0 < totalSampleSize n := lt_of_lt_of_le hn₀ (le_totalSampleSize n j₀)
  have hγ₀ : 0 < groupProportion n j₀ := by
    rw [groupProportion_def]; exact div_pos (Nat.cast_pos.mpr hn₀) (Nat.cast_pos.mpr hN)
  exact (hpos₀.smul hγ₀).add_posSemidef (posSemidef_sum _ fun j _ ↦
    (posSemidef_sampleFrechetCovMatrix (X j) (μ_grp j)).smul (groupProportion_nonneg n j))

/-- Positive definiteness of `sampleGroupMeanFrechetCovMatrix` when `0 < J` and all groups have
positive sample sizes and positive definite sample covariance matrices. -/
theorem posDef_sampleGroupMeanFrechetCovMatrix_of_forall [Finite S] (hJ : 0 < J)
    (hn : ∀ j, 0 < n j) (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    (hpos : ∀ j, (sampleFrechetCovMatrix (X j) (μ_grp j)).PosDef) :
    (sampleGroupMeanFrechetCovMatrix X μ_grp).PosDef :=
  posDef_sampleGroupMeanFrechetCovMatrix X μ_grp (hn ⟨0, hJ⟩) (hpos ⟨0, hJ⟩)

end PooledAndGroupSampleCovariances

/-! ### 2. Adaptations of Classical MANOVA Statistics -/

section PillaiFrechet

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Multi-space Fréchet Pillai–Bartlett trace $\Lambda_{\mathrm{pillai}} = \mathrm{tr}((\Sigma_p -
\Sigma_g) \Sigma_p^{-1})$. -/
def pillaiFrechetTrace (S_p S_g : Matrix S S ℝ) : ℝ := ((S_p - S_g) * S_p⁻¹).trace

/-- Definitional unfolding of `pillaiFrechetTrace`. -/
theorem pillaiFrechetTrace_def (S_p S_g : Matrix S S ℝ) :
    pillaiFrechetTrace S_p S_g = ((S_p - S_g) * S_p⁻¹).trace := by rfl

/-- `pillaiFrechetTrace` vanishes when `S_p = S_g`. -/
@[simp]
theorem pillaiFrechetTrace_self (S_p : Matrix S S ℝ) : pillaiFrechetTrace S_p S_p = 0 := by
  simp [pillaiFrechetTrace_def]

/-- When `S_p` is positive definite, $\Lambda_{\mathrm{pillai}} = \mathrm{tr}(I - \Sigma_g
\Sigma_p^{-1})$. -/
theorem pillaiFrechetTrace_eq_trace_one_sub {S_p : Matrix S S ℝ} (hSp : S_p.PosDef)
    (S_g : Matrix S S ℝ) : pillaiFrechetTrace S_p S_g = (1 - S_g * S_p⁻¹).trace := by
  have hdet : IsUnit S_p.det := (Matrix.isUnit_iff_isUnit_det _).mp hSp.isUnit
  rw [pillaiFrechetTrace_def, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hdet]

/-- Symmetry of the similarity representative $I - \Sigma_p^{-1/2} \Sigma_g \Sigma_p^{-1/2}$. -/
theorem isSymm_one_sub_sqrt_inv_mul_sqrt_inv (S_p : Matrix S S ℝ) {S_g : Matrix S S ℝ}
    (hSg : S_g.IsSymm) : (1 - (CFC.sqrt S_p)⁻¹ * S_g * (CFC.sqrt S_p)⁻¹).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.forstnerMiddle_def]
  exact Matrix.isHermitian_one.sub
    (Matrix.isHermitian_forstnerMiddle S_p (Matrix.isHermitian_iff_isSymm.mpr hSg))

/-- Similarity between $I - \Sigma_g \Sigma_p^{-1}$ and $I - \Sigma_p^{-1/2} \Sigma_g
\Sigma_p^{-1/2}$ for positive definite `S_p`. -/
theorem one_sub_mul_inv_similar_symm {S_p : Matrix S S ℝ} (hSp : S_p.PosDef)
    (S_g : Matrix S S ℝ) :
    CFC.sqrt S_p * (1 - (CFC.sqrt S_p)⁻¹ * S_g * (CFC.sqrt S_p)⁻¹) * (CFC.sqrt S_p)⁻¹ =
      1 - S_g * S_p⁻¹ := by
  have hdet : IsUnit (CFC.sqrt S_p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSp.isStrictlyPositive.isUnit_cfcSqrt S_p)
  have hmul_inv : CFC.sqrt S_p * (CFC.sqrt S_p)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hR_sq : CFC.sqrt S_p * CFC.sqrt S_p = S_p :=
    CFC.sqrt_mul_sqrt_self S_p hSp.posSemidef.nonneg
  have hinv_sq : (CFC.sqrt S_p)⁻¹ * (CFC.sqrt S_p)⁻¹ = S_p⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc
      S_p * ((CFC.sqrt S_p)⁻¹ * (CFC.sqrt S_p)⁻¹)
        = (CFC.sqrt S_p * (CFC.sqrt S_p * (CFC.sqrt S_p)⁻¹)) * (CFC.sqrt S_p)⁻¹ := by
            nth_rw 1 [← hR_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmul_inv, Matrix.mul_one, hmul_inv]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  congr 1
  calc
    CFC.sqrt S_p * ((CFC.sqrt S_p)⁻¹ * S_g * (CFC.sqrt S_p)⁻¹) * (CFC.sqrt S_p)⁻¹
      = (CFC.sqrt S_p * (CFC.sqrt S_p)⁻¹) * S_g * ((CFC.sqrt S_p)⁻¹ * (CFC.sqrt S_p)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = S_g * S_p⁻¹ := by rw [hmul_inv, Matrix.one_mul, hinv_sq]

/-- Characteristic polynomial equality between $I - \Sigma_g \Sigma_p^{-1}$ and its symmetric
similarity representative. -/
theorem charpoly_one_sub_mul_inv_eq {S_p : Matrix S S ℝ} (hSp : S_p.PosDef)
    (S_g : Matrix S S ℝ) :
    (1 - S_g * S_p⁻¹).charpoly =
      (1 - (CFC.sqrt S_p)⁻¹ * S_g * (CFC.sqrt S_p)⁻¹).charpoly := by
  have hdet : IsUnit (CFC.sqrt S_p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSp.isStrictlyPositive.isUnit_cfcSqrt S_p)
  rw [← one_sub_mul_inv_similar_symm hSp S_g, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Spectral trace formula: when `S_p` is positive definite and `S_g` is symmetric,
`pillaiFrechetTrace` equals the sum of eigenvalues of $I - \Sigma_p^{-1/2} \Sigma_g
\Sigma_p^{-1/2}$. -/
theorem pillaiFrechetTrace_eq_sum_eigenvalues {S_p : Matrix S S ℝ} (hSp : S_p.PosDef)
    {S_g : Matrix S S ℝ} (hSg : S_g.IsSymm) :
    pillaiFrechetTrace S_p S_g =
      ∑ s : S,
        (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_one_sub_sqrt_inv_mul_sqrt_inv S_p hSg)).eigenvalues s := by
  set hM : (1 - (CFC.sqrt S_p)⁻¹ * S_g * (CFC.sqrt S_p)⁻¹).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_one_sub_sqrt_inv_mul_sqrt_inv S_p hSg)
  have hdet : IsUnit (CFC.sqrt S_p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSp.isStrictlyPositive.isUnit_cfcSqrt S_p)
  rw [pillaiFrechetTrace_eq_trace_one_sub hSp S_g, ← one_sub_mul_inv_similar_symm hSp S_g,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.trace_eq_sum_eigenvalues

end PillaiFrechet

section PillaiDist

variable {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}

/-- Group mean distance vector $\bar{d}_{js} = \frac{1}{n_j} \sum_{i=1}^{n_j} d(X_{jsi},
\hat{\mu}_{js})$. -/
def groupDistMean (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    (j : Fin J) (s : S) : ℝ :=
  (n j : ℝ)⁻¹ * ∑ i : Fin (n j), dist (X j s i) (μ_grp j s)

/-- Definitional unfolding of `groupDistMean`. -/
theorem groupDistMean_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (j : Fin J) :
    groupDistMean X μ_grp j =
      fun s ↦ (n j : ℝ)⁻¹ * ∑ i : Fin (n j), dist (X j s i) (μ_grp j s) := by rfl

/-- Coordinate evaluation of `groupDistMean`. -/
@[simp, grind =]
theorem groupDistMean_apply (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (j : Fin J) (s : S) :
    groupDistMean X μ_grp j s =
      (n j : ℝ)⁻¹ * ∑ i : Fin (n j), dist (X j s i) (μ_grp j s) := by rfl

/-- Grand mean distance vector $\bar{d}_s = \frac{1}{N} \sum_{j=1}^J \sum_{i=1}^{n_j} d(X_{jsi},
\hat{\mu}_{js})$. -/
def grandDistMean (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    (s : S) : ℝ :=
  (totalSampleSize n : ℝ)⁻¹ * ∑ j : Fin J, ∑ i : Fin (n j), dist (X j s i) (μ_grp j s)

/-- Definitional unfolding of `grandDistMean`. -/
theorem grandDistMean_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    grandDistMean X μ_grp =
      fun s ↦ (totalSampleSize n : ℝ)⁻¹ *
        ∑ j : Fin J, ∑ i : Fin (n j), dist (X j s i) (μ_grp j s) := by rfl

/-- Coordinate evaluation of `grandDistMean`. -/
@[simp, grind =]
theorem grandDistMean_apply (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (s : S) :
    grandDistMean X μ_grp s =
      (totalSampleSize n : ℝ)⁻¹ * ∑ j : Fin J, ∑ i : Fin (n j), dist (X j s i) (μ_grp j s) := by
  rfl

/-- `grandDistMean` equals the `groupProportion`-weighted average of `groupDistMean`. -/
theorem grandDistMean_eq_sum_groupProportion (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (s : S) :
    grandDistMean X μ_grp s = ∑ j : Fin J, groupProportion n j * groupDistMean X μ_grp j s := by
  rw [grandDistMean_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (n j) with hnj | hnj
  · have : IsEmpty (Fin (n j)) := hnj ▸ Fin.isEmpty
    simp [groupProportion_def, hnj]
  · rw [groupDistMean_apply, ← mul_assoc, groupProportion_mul_inv hnj]

/-- Between-group SSP matrix of distance vectors $H_d = \sum_{j=1}^J n_j (\bar{d}_j - \bar{d})
(\bar{d}_j - \bar{d})^T$. -/
def betweenGroupDistSSP (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : Matrix S S ℝ :=
  ∑ j : Fin J, (n j : ℝ) •
    Matrix.vecMulVec (groupDistMean X μ_grp j - grandDistMean X μ_grp)
      (groupDistMean X μ_grp j - grandDistMean X μ_grp)

/-- Definitional unfolding of `betweenGroupDistSSP`. -/
theorem betweenGroupDistSSP_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    betweenGroupDistSSP X μ_grp =
      ∑ j : Fin J, (n j : ℝ) •
        Matrix.vecMulVec (groupDistMean X μ_grp j - grandDistMean X μ_grp)
          (groupDistMean X μ_grp j - grandDistMean X μ_grp) := by rfl

/-- Entrywise formula for `betweenGroupDistSSP`. -/
@[simp, grind =]
theorem betweenGroupDistSSP_apply (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (s s' : S) :
    betweenGroupDistSSP X μ_grp s s' =
      ∑ j : Fin J, (n j : ℝ) *
        ((groupDistMean X μ_grp j s - grandDistMean X μ_grp s) *
          (groupDistMean X μ_grp j s' - grandDistMean X μ_grp s')) := by
  simp [betweenGroupDistSSP_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Within-group SSP matrix of distance vectors $E_d = \sum_{j=1}^J \sum_{i=1}^{n_j}
(d_{\hat{\mu} j i} - \bar{d}_j)(d_{\hat{\mu} j i} - \bar{d}_j)^T$. -/
def withinGroupDistSSP (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : Matrix S S ℝ :=
  ∑ j : Fin J, ∑ i : Fin (n j),
    Matrix.vecMulVec (sampleDistVec (X j) (μ_grp j) i - groupDistMean X μ_grp j)
      (sampleDistVec (X j) (μ_grp j) i - groupDistMean X μ_grp j)

/-- Definitional unfolding of `withinGroupDistSSP`. -/
theorem withinGroupDistSSP_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    withinGroupDistSSP X μ_grp =
      ∑ j : Fin J, ∑ i : Fin (n j),
        Matrix.vecMulVec (sampleDistVec (X j) (μ_grp j) i - groupDistMean X μ_grp j)
          (sampleDistVec (X j) (μ_grp j) i - groupDistMean X μ_grp j) := by rfl

/-- Entrywise formula for `withinGroupDistSSP`. -/
@[simp, grind =]
theorem withinGroupDistSSP_apply (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (s s' : S) :
    withinGroupDistSSP X μ_grp s s' =
      ∑ j : Fin J, ∑ i : Fin (n j),
        (dist (X j s i) (μ_grp j s) - groupDistMean X μ_grp j s) *
          (dist (X j s' i) (μ_grp j s') - groupDistMean X μ_grp j s') := by
  simp [withinGroupDistSSP_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma posSemidef_vecMulVec_self [Finite S] (v : S → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  have := Fintype.ofFinite S
  have hsymm : (Matrix.vecMulVec v v).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext s s'
    rw [Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun z ↦ ?_
  have hdot : star z ⬝ᵥ (Matrix.vecMulVec v v *ᵥ z) = (z ⬝ᵥ v) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot]; exact sq_nonneg _

/-- Positive semidefiniteness of `betweenGroupDistSSP`. -/
theorem posSemidef_betweenGroupDistSSP [Finite S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    (betweenGroupDistSSP X μ_grp).PosSemidef := by
  rw [betweenGroupDistSSP_def]
  exact posSemidef_sum Finset.univ fun j _ ↦
    (posSemidef_vecMulVec_self _).smul (Nat.cast_nonneg (n j))

/-- Positive semidefiniteness of `withinGroupDistSSP`. -/
theorem posSemidef_withinGroupDistSSP [Finite S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    (withinGroupDistSSP X μ_grp).PosSemidef := by
  rw [withinGroupDistSSP_def]
  exact posSemidef_sum Finset.univ fun j _ ↦
    posSemidef_sum Finset.univ fun _ _ ↦ posSemidef_vecMulVec_self _

/-- Euclidean MANOVA SSP partition identity for distance vectors around `grandDistMean`. -/
theorem totalDistSSP_eq_between_add_within
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    (∑ j : Fin J, ∑ i : Fin (n j),
      Matrix.vecMulVec (sampleDistVec (X j) (μ_grp j) i - grandDistMean X μ_grp)
        (sampleDistVec (X j) (μ_grp j) i - grandDistMean X μ_grp)) =
      betweenGroupDistSSP X μ_grp + withinGroupDistSSP X μ_grp := by
  ext s s'
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.sub_apply, sampleDistVec_apply,
    Matrix.add_apply, betweenGroupDistSSP_apply, withinGroupDistSSP_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (n j) with hnj | hnj
  · have : IsEmpty (Fin (n j)) := hnj ▸ Fin.isEmpty
    simp [hnj]
  · have hnj_ne : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnj.ne'
    have hsum_u : ∀ t : S,
        ∑ i : Fin (n j), (dist (X j t i) (μ_grp j t) - groupDistMean X μ_grp j t) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, groupDistMean_apply, mul_inv_cancel_left₀ hnj_ne, sub_self]
    set a := groupDistMean X μ_grp j s - grandDistMean X μ_grp s
    set b := groupDistMean X μ_grp j s' - grandDistMean X μ_grp s'
    have hsplit : ∀ i : Fin (n j),
        (dist (X j s i) (μ_grp j s) - grandDistMean X μ_grp s) *
            (dist (X j s' i) (μ_grp j s') - grandDistMean X μ_grp s') =
          a * b + (dist (X j s i) (μ_grp j s) - groupDistMean X μ_grp j s) * b +
            a * (dist (X j s' i) (μ_grp j s') - groupDistMean X μ_grp j s') +
            (dist (X j s i) (μ_grp j s) - groupDistMean X μ_grp j s) *
              (dist (X j s' i) (μ_grp j s') - groupDistMean X μ_grp j s') := fun i ↦ by
      dsimp only [a, b]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_u, zero_mul,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_assoc]

/-- Distance-vector Pillai–Bartlett trace $\Lambda_{\mathrm{pillai}, d} = \mathrm{tr}(H_d
(H_d + E_d)^{-1})$. -/
def pillaiDistTrace [Fintype S] [DecidableEq S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  (betweenGroupDistSSP X μ_grp *
    (betweenGroupDistSSP X μ_grp + withinGroupDistSSP X μ_grp)⁻¹).trace

/-- Definitional unfolding of `pillaiDistTrace`. -/
theorem pillaiDistTrace_def [Fintype S] [DecidableEq S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    pillaiDistTrace X μ_grp =
      (betweenGroupDistSSP X μ_grp *
        (betweenGroupDistSSP X μ_grp + withinGroupDistSSP X μ_grp)⁻¹).trace := by rfl

private lemma trace_mul_nonneg_of_posSemidef [Fintype S]
    {A B : Matrix S S ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  rw [Matrix.trace_mul_comm, ← hA.trace_sqrt_mul_mul_sqrt B]
  have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (a := A))).isHermitian
  have hpsd : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    nth_rw 2 [← hsqrt_herm.eq]; exact hB.mul_mul_conjTranspose_same (CFC.sqrt A)
  exact hpsd.trace_nonneg

/-- `pillaiDistTrace` is always nonnegative. -/
theorem pillaiDistTrace_nonneg [Fintype S] [DecidableEq S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    0 ≤ pillaiDistTrace X μ_grp :=
  trace_mul_nonneg_of_posSemidef (posSemidef_betweenGroupDistSSP X μ_grp)
    ((posSemidef_betweenGroupDistSSP X μ_grp).add (posSemidef_withinGroupDistSSP X μ_grp)).inv

/-- `pillaiDistTrace` is bounded above by `Fintype.card S`. -/
theorem pillaiDistTrace_le_card [Fintype S] [DecidableEq S]
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    pillaiDistTrace X μ_grp ≤ Fintype.card S := by
  rw [pillaiDistTrace_def]
  set H := betweenGroupDistSSP X μ_grp
  set E := withinGroupDistSSP X μ_grp
  by_cases hdet : IsUnit (H + E).det
  · have hsum : (H * (H + E)⁻¹).trace + (E * (H + E)⁻¹).trace = Fintype.card S := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.trace_one]
    have hE_nonneg : 0 ≤ (E * (H + E)⁻¹).trace :=
      trace_mul_nonneg_of_posSemidef (posSemidef_withinGroupDistSSP X μ_grp)
        ((posSemidef_betweenGroupDistSSP X μ_grp).add (posSemidef_withinGroupDistSSP X μ_grp)).inv
    linarith
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.mul_zero, Matrix.trace_zero]
    exact Nat.cast_nonneg _

end PillaiDist

/-! ### 3. Statistics Based on Riemannian Geometry -/

section PairwiseHelper

private lemma pairwise_upperTriangular_sum_eq_zero_iff {J : ℕ} {n : Fin J → ℕ}
    (hn : ∀ j : Fin J, 0 < n j) {M : Type*} (A : Fin J → M) (d : M → M → ℝ)
    (hd_nonneg : ∀ j j', 0 ≤ d (A j) (A j'))
    (hd_zero : ∀ j j', d (A j) (A j') = 0 ↔ A j = A j') :
    (∑ j : Fin J, ∑ j' ∈ Finset.Ioi j,
      groupProportion n j * groupProportion n j' * d (A j) (A j') = 0) ↔
      ∀ j₁ j₂ : Fin J, A j₁ = A j₂ := by
  constructor
  · intro hsum j₁ j₂
    have hterm : ∀ j : Fin J, ∀ j' ∈ Finset.Ioi j, A j = A j' := fun j j' hj' ↦ by
      have hN : 0 < totalSampleSize n := lt_of_lt_of_le (hn j) (le_totalSampleSize n j)
      have hγj : 0 < groupProportion n j := by
        rw [groupProportion_def]; exact div_pos (Nat.cast_pos.mpr (hn j)) (Nat.cast_pos.mpr hN)
      have hγj' : 0 < groupProportion n j' := by
        rw [groupProportion_def]; exact div_pos (Nat.cast_pos.mpr (hn j')) (Nat.cast_pos.mpr hN)
      have houter :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun k' _ ↦
          mul_nonneg (mul_nonneg (groupProportion_nonneg n k) (groupProportion_nonneg n k'))
            (hd_nonneg k k')).mp hsum j (Finset.mem_univ j)
      have hinner :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
          mul_nonneg (mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n k'))
            (hd_nonneg j k')).mp houter j' hj'
      exact (hd_zero j j').mp ((mul_eq_zero.mp hinner).resolve_left (mul_pos hγj hγj').ne')
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact hterm j₁ j₂ (Finset.mem_Ioi.mpr hlt)
    · rfl
    · exact (hterm j₂ j₁ (Finset.mem_Ioi.mpr hgt)).symm
  · intro heq
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [(hd_zero j j').mpr (heq j j'), mul_zero]

end PairwiseHelper

section RiemannianEuc

variable {S : Type*} [Fintype S] {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ}
  {n : Fin J → ℕ}

/-- Euclidean Riemannian mean-difference statistic $R_{\mu, \mathrm{Euc}} =
d_{\mathrm{Euc}}(\widehat{\Sigma}_p, \widehat{\Sigma}_g)$. -/
def riemMeanStatEuc (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  spdDistEuc (pooledSampleFrechetCovMatrix X μ_p) (sampleGroupMeanFrechetCovMatrix X μ_grp)

/-- Definitional unfolding of `riemMeanStatEuc`. -/
theorem riemMeanStatEuc_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemMeanStatEuc X μ_p μ_grp =
      spdDistEuc (pooledSampleFrechetCovMatrix X μ_p)
        (sampleGroupMeanFrechetCovMatrix X μ_grp) := by rfl

/-- Nonnegativity of `riemMeanStatEuc`. -/
theorem riemMeanStatEuc_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemMeanStatEuc X μ_p μ_grp := spdDistEuc_nonneg _ _

/-- `riemMeanStatEuc` vanishes if and only if $\widehat{\Sigma}_p = \widehat{\Sigma}_g$. -/
theorem riemMeanStatEuc_eq_zero_iff (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemMeanStatEuc X μ_p μ_grp = 0 ↔
      pooledSampleFrechetCovMatrix X μ_p = sampleGroupMeanFrechetCovMatrix X μ_grp :=
  spdDistEuc_eq_zero_iff _ _

/-- Euclidean Riemannian pairwise covariance statistic $R_{\Sigma, \mathrm{Euc}}$. -/
def riemCovStatEuc (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
    spdDistEuc (sampleFrechetCovMatrix (X j) (μ_grp j))
      (sampleFrechetCovMatrix (X j') (μ_grp j'))

/-- Definitional unfolding of `riemCovStatEuc`. -/
theorem riemCovStatEuc_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemCovStatEuc X μ_grp =
      ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
        spdDistEuc (sampleFrechetCovMatrix (X j) (μ_grp j))
          (sampleFrechetCovMatrix (X j') (μ_grp j')) := by rfl

/-- Nonnegativity of `riemCovStatEuc`. -/
theorem riemCovStatEuc_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemCovStatEuc X μ_grp :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n j'))
      (spdDistEuc_nonneg _ _)

/-- For positive group sizes, `riemCovStatEuc = 0` iff all group covariance matrices coincide. -/
theorem riemCovStatEuc_eq_zero_iff (hn : ∀ j : Fin J, 0 < n j)
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    riemCovStatEuc X μ_grp = 0 ↔ ∀ j₁ j₂ : Fin J,
      sampleFrechetCovMatrix (X j₁) (μ_grp j₁) = sampleFrechetCovMatrix (X j₂) (μ_grp j₂) :=
  pairwise_upperTriangular_sum_eq_zero_iff hn (fun j ↦ sampleFrechetCovMatrix (X j) (μ_grp j))
    spdDistEuc (fun _ _ ↦ spdDistEuc_nonneg _ _) (fun _ _ ↦ spdDistEuc_eq_zero_iff _ _)

end RiemannianEuc

section CenteredCorrMatrix

/-- Centered sample Fréchet correlation matrix $\widehat{P}(s, s') = \mathbf{1}_{s = s'} +
\mathbf{1}_{s \neq s'} \hat{\rho}'_{ss'}$. -/
def sampleCenteredCorrMatrix {n : ℕ} {S : Type*} [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) : Matrix S S ℝ :=
  fun s s' ↦ if s = s' then 1 else sampleCenteredFrechetCorr (X s) (X s') (μ_hat s) (μ_hat s')

/-- Definitional unfolding of `sampleCenteredCorrMatrix`. -/
theorem sampleCenteredCorrMatrix_def {n : ℕ} {S : Type*} [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) :
    sampleCenteredCorrMatrix X μ_hat = fun s s' ↦
      if s = s' then 1 else sampleCenteredFrechetCorr (X s) (X s') (μ_hat s) (μ_hat s') := by rfl

/-- Entrywise formula for `sampleCenteredCorrMatrix`. -/
@[simp, grind =]
theorem sampleCenteredCorrMatrix_apply {n : ℕ} {S : Type*} [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) (s s' : S) :
    sampleCenteredCorrMatrix X μ_hat s s' =
      if s = s' then 1 else sampleCenteredFrechetCorr (X s) (X s') (μ_hat s) (μ_hat s') := by rfl

private lemma sampleCenteredFrechetCorr_comm {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁]
    [PseudoMetricSpace Ω₂] {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂)
    (μ_hat₁ : Ω₁) (μ_hat₂ : Ω₂) :
    sampleCenteredFrechetCorr X₁ X₂ μ_hat₁ μ_hat₂ =
      sampleCenteredFrechetCorr X₂ X₁ μ_hat₂ μ_hat₁ := by
  rw [sampleCenteredFrechetCorr_def, sampleCenteredFrechetCorr_def, sampleCenteredFrechetCov_comm]
  congr 2; ring

/-- Symmetry of `sampleCenteredCorrMatrix`. -/
theorem isSymm_sampleCenteredCorrMatrix {n : ℕ} {S : Type*} [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) :
    (sampleCenteredCorrMatrix X μ_hat).IsSymm := by
  ext s s'
  by_cases h : s = s'
  · subst h; simp
  · have h' : s' ≠ s := Ne.symm h
    simp only [Matrix.transpose_apply, sampleCenteredCorrMatrix_apply, h, h', ↓reduceIte]
    exact sampleCenteredFrechetCorr_comm (X s') (X s) (μ_hat s') (μ_hat s)

/-- `sampleCenteredCorrMatrix` is always positive semidefinite, even when `n = 0` or when some
metric-space coordinates have zero centered distance variance. -/
theorem posSemidef_sampleCenteredCorrMatrix {n : ℕ} {S : Type*} [Finite S] [DecidableEq S]
    {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s)
    (μ_hat : ∀ s, Ω s) : (sampleCenteredCorrMatrix X μ_hat).PosSemidef := by
  have := Fintype.ofFinite S
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_sampleCenteredCorrMatrix X μ_hat)) fun z ↦ ?_
  set u : S → Fin n → ℝ := fun s i ↦ dist (X s i) (μ_hat s) - sampleMeanDist (X s) (μ_hat s)
  set v : S → ℝ := fun s ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u s i ^ 2
  have hv_nonneg : ∀ s, 0 ≤ v s := fun s ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  set w : Fin n → S → ℝ := fun i s ↦ if v s = 0 then 0 else u s i / √(v s)
  have hentry : ∀ s s' : S, sampleCenteredCorrMatrix X μ_hat s s' =
      (n : ℝ)⁻¹ * (∑ i : Fin n, w i s * w i s') + if s = s' ∧ v s = 0 then 1 else 0 := by
    intro s s'
    rw [sampleCenteredCorrMatrix_apply]
    by_cases hss : s = s'
    · subst hss
      by_cases hvs : v s = 0
      · simp [w, hvs]
      · have hvp : 0 < v s := (hv_nonneg s).lt_of_ne' hvs
        have hsum_w : (n : ℝ)⁻¹ * ∑ i : Fin n, w i s * w i s = 1 := by
          simp only [w, hvs, ↓reduceIte]
          have hsq : ∀ i : Fin n, u s i / √(v s) * (u s i / √(v s)) = u s i ^ 2 / v s := by
            intro _
            rw [div_mul_div_comm, ← Real.sqrt_mul (hv_nonneg s), Real.sqrt_mul_self (hv_nonneg s),
              sq]
          simp_rw [hsq, ← Finset.sum_div]; rw [mul_div_assoc', div_self hvp.ne']
        simp [hvs, hsum_w]
    · simp only [hss, ↓reduceIte, false_and, add_zero]
      rw [sampleCenteredFrechetCorr_def, sampleCenteredFrechetCov_def]
      change (n : ℝ)⁻¹ * (∑ i : Fin n, u s i * u s' i) / √(v s * v s') =
        (n : ℝ)⁻¹ * ∑ i : Fin n, w i s * w i s'
      by_cases hvs : v s = 0
      · simp [w, hvs]
      · by_cases hvs' : v s' = 0
        · simp [w, hvs']
        · simp only [w, hvs, hvs', ↓reduceIte]
          rw [Real.sqrt_mul (hv_nonneg s), mul_div_assoc]; congr 1
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ (div_mul_div_comm _ _ _ _).symm
  have hrow : ∀ s : S, z s * (sampleCenteredCorrMatrix X μ_hat *ᵥ z) s =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ s' : S, (z s * w i s) * (z s' * w i s')) +
        if v s = 0 then z s ^ 2 else 0 := fun s ↦ by
    simp only [Matrix.mulVec, dotProduct, hentry, add_mul, Finset.sum_add_distrib, mul_add]
    congr 1
    · simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · have hite : (∑ x : S, (if s = x ∧ v s = 0 then (1 : ℝ) else 0) * z x) =
          if v s = 0 then z s else 0 := by by_cases hvs : v s = 0 <;> simp [hvs]
      rw [hite]; by_cases hvs : v s = 0 <;> simp [hvs, sq]
  have hquad : star z ⬝ᵥ (sampleCenteredCorrMatrix X μ_hat *ᵥ z) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (∑ s : S, z s * w i s) ^ 2) +
        ∑ s : S, if v s = 0 then z s ^ 2 else 0 := by
    simp only [star_trivial, dotProduct]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 2
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hquad]
  refine add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun s _ ↦ ?_)
  split_ifs
  · exact sq_nonneg (z s)
  · exact le_rfl

end CenteredCorrMatrix

section RiemannianSPDAndCorr

variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
  {J : ℕ} {n : Fin J → ℕ}

/-- Affine-invariant Riemannian mean-difference statistic $R_{\mu, \mathrm{AIRM}}$. -/
def riemMeanStatAIRM (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  spdDistAIRM (pooledSampleFrechetCovMatrix X μ_p) (sampleGroupMeanFrechetCovMatrix X μ_grp)

/-- Definitional unfolding of `riemMeanStatAIRM`. -/
theorem riemMeanStatAIRM_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemMeanStatAIRM X μ_p μ_grp =
      spdDistAIRM (pooledSampleFrechetCovMatrix X μ_p)
        (sampleGroupMeanFrechetCovMatrix X μ_grp) := by rfl

/-- Nonnegativity of `riemMeanStatAIRM`. -/
theorem riemMeanStatAIRM_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemMeanStatAIRM X μ_p μ_grp := spdDistAIRM_nonneg _ _

/-- For positive definite $\widehat{\Sigma}_p, \widehat{\Sigma}_g$, `riemMeanStatAIRM = 0` iff
$\widehat{\Sigma}_p = \widehat{\Sigma}_g$. -/
theorem riemMeanStatAIRM_eq_zero_iff (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (hSp : (pooledSampleFrechetCovMatrix X μ_p).PosDef)
    (hSg : (sampleGroupMeanFrechetCovMatrix X μ_grp).PosDef) :
    riemMeanStatAIRM X μ_p μ_grp = 0 ↔
      pooledSampleFrechetCovMatrix X μ_p = sampleGroupMeanFrechetCovMatrix X μ_grp :=
  spdDistAIRM_eq_zero_iff hSp hSg

/-- Log-Euclidean Riemannian mean-difference statistic $R_{\mu, \mathrm{LERM}}$. -/
def riemMeanStatLERM (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  spdDistLERM (pooledSampleFrechetCovMatrix X μ_p) (sampleGroupMeanFrechetCovMatrix X μ_grp)

/-- Definitional unfolding of `riemMeanStatLERM`. -/
theorem riemMeanStatLERM_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemMeanStatLERM X μ_p μ_grp =
      spdDistLERM (pooledSampleFrechetCovMatrix X μ_p)
        (sampleGroupMeanFrechetCovMatrix X μ_grp) := by rfl

/-- Nonnegativity of `riemMeanStatLERM`. -/
theorem riemMeanStatLERM_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemMeanStatLERM X μ_p μ_grp := spdDistLERM_nonneg _ _

/-- For positive definite $\widehat{\Sigma}_p, \widehat{\Sigma}_g$, `riemMeanStatLERM = 0` iff
$\widehat{\Sigma}_p = \widehat{\Sigma}_g$. -/
theorem riemMeanStatLERM_eq_zero_iff (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) (hSp : (pooledSampleFrechetCovMatrix X μ_p).PosDef)
    (hSg : (sampleGroupMeanFrechetCovMatrix X μ_grp).PosDef) :
    riemMeanStatLERM X μ_p μ_grp = 0 ↔
      pooledSampleFrechetCovMatrix X μ_p = sampleGroupMeanFrechetCovMatrix X μ_grp :=
  spdDistLERM_eq_zero_iff hSp hSg

/-- Affine-invariant Riemannian pairwise covariance statistic $R_{\Sigma, \mathrm{AIRM}}$. -/
def riemCovStatAIRM (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
    spdDistAIRM (sampleFrechetCovMatrix (X j) (μ_grp j))
      (sampleFrechetCovMatrix (X j') (μ_grp j'))

/-- Definitional unfolding of `riemCovStatAIRM`. -/
theorem riemCovStatAIRM_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemCovStatAIRM X μ_grp =
      ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
        spdDistAIRM (sampleFrechetCovMatrix (X j) (μ_grp j))
          (sampleFrechetCovMatrix (X j') (μ_grp j')) := by rfl

/-- Nonnegativity of `riemCovStatAIRM`. -/
theorem riemCovStatAIRM_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemCovStatAIRM X μ_grp :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n j'))
      (spdDistAIRM_nonneg _ _)

/-- For positive group sizes and `PosDef` group covariance matrices, `riemCovStatAIRM = 0` iff all
group sample covariance matrices coincide. -/
theorem riemCovStatAIRM_eq_zero_iff (hn : ∀ j : Fin J, 0 < n j)
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    (hpos : ∀ j : Fin J, (sampleFrechetCovMatrix (X j) (μ_grp j)).PosDef) :
    riemCovStatAIRM X μ_grp = 0 ↔ ∀ j₁ j₂ : Fin J,
      sampleFrechetCovMatrix (X j₁) (μ_grp j₁) = sampleFrechetCovMatrix (X j₂) (μ_grp j₂) :=
  pairwise_upperTriangular_sum_eq_zero_iff hn (fun j ↦ sampleFrechetCovMatrix (X j) (μ_grp j))
    spdDistAIRM (fun _ _ ↦ spdDistAIRM_nonneg _ _)
    (fun j j' ↦ spdDistAIRM_eq_zero_iff (hpos j) (hpos j'))

/-- Log-Euclidean Riemannian pairwise covariance statistic $R_{\Sigma, \mathrm{LERM}}$. -/
def riemCovStatLERM (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
    spdDistLERM (sampleFrechetCovMatrix (X j) (μ_grp j))
      (sampleFrechetCovMatrix (X j') (μ_grp j'))

/-- Definitional unfolding of `riemCovStatLERM`. -/
theorem riemCovStatLERM_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemCovStatLERM X μ_grp =
      ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
        spdDistLERM (sampleFrechetCovMatrix (X j) (μ_grp j))
          (sampleFrechetCovMatrix (X j') (μ_grp j')) := by rfl

/-- Nonnegativity of `riemCovStatLERM`. -/
theorem riemCovStatLERM_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemCovStatLERM X μ_grp :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n j'))
      (spdDistLERM_nonneg _ _)

/-- For positive group sizes and `PosDef` group covariance matrices, `riemCovStatLERM = 0` iff all
group sample covariance matrices coincide. -/
theorem riemCovStatLERM_eq_zero_iff (hn : ∀ j : Fin J, 0 < n j)
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    (hpos : ∀ j : Fin J, (sampleFrechetCovMatrix (X j) (μ_grp j)).PosDef) :
    riemCovStatLERM X μ_grp = 0 ↔ ∀ j₁ j₂ : Fin J,
      sampleFrechetCovMatrix (X j₁) (μ_grp j₁) = sampleFrechetCovMatrix (X j₂) (μ_grp j₂) :=
  pairwise_upperTriangular_sum_eq_zero_iff hn (fun j ↦ sampleFrechetCovMatrix (X j) (μ_grp j))
    spdDistLERM (fun _ _ ↦ spdDistLERM_nonneg _ _)
    (fun j j' ↦ spdDistLERM_eq_zero_iff (hpos j) (hpos j'))

/-- Euclidean Riemannian pairwise centered-correlation statistic $R_{P, \mathrm{Euc}}$. -/
def riemCorrStatEuc (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
    spdDistEuc (sampleCenteredCorrMatrix (X j) (μ_grp j))
      (sampleCenteredCorrMatrix (X j') (μ_grp j'))

/-- Definitional unfolding of `riemCorrStatEuc`. -/
theorem riemCorrStatEuc_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemCorrStatEuc X μ_grp =
      ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
        spdDistEuc (sampleCenteredCorrMatrix (X j) (μ_grp j))
          (sampleCenteredCorrMatrix (X j') (μ_grp j')) := by rfl

/-- Nonnegativity of `riemCorrStatEuc`. -/
theorem riemCorrStatEuc_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemCorrStatEuc X μ_grp :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n j'))
      (spdDistEuc_nonneg _ _)

/-- For positive group sizes, `riemCorrStatEuc = 0` iff all group correlation matrices are
equal. -/
theorem riemCorrStatEuc_eq_zero_iff (hn : ∀ j : Fin J, 0 < n j)
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) :
    riemCorrStatEuc X μ_grp = 0 ↔ ∀ j₁ j₂ : Fin J,
      sampleCenteredCorrMatrix (X j₁) (μ_grp j₁) = sampleCenteredCorrMatrix (X j₂) (μ_grp j₂) :=
  pairwise_upperTriangular_sum_eq_zero_iff hn
    (fun j ↦ sampleCenteredCorrMatrix (X j) (μ_grp j)) spdDistEuc
    (fun _ _ ↦ spdDistEuc_nonneg _ _) (fun _ _ ↦ spdDistEuc_eq_zero_iff _ _)

/-- Affine-invariant Riemannian pairwise centered-correlation statistic $R_{P, \mathrm{AIRM}}$. -/
def riemCorrStatAIRM (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
    spdDistAIRM (sampleCenteredCorrMatrix (X j) (μ_grp j))
      (sampleCenteredCorrMatrix (X j') (μ_grp j'))

/-- Definitional unfolding of `riemCorrStatAIRM`. -/
theorem riemCorrStatAIRM_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemCorrStatAIRM X μ_grp =
      ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
        spdDistAIRM (sampleCenteredCorrMatrix (X j) (μ_grp j))
          (sampleCenteredCorrMatrix (X j') (μ_grp j')) := by rfl

/-- Nonnegativity of `riemCorrStatAIRM`. -/
theorem riemCorrStatAIRM_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemCorrStatAIRM X μ_grp :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n j'))
      (spdDistAIRM_nonneg _ _)

/-- For positive group sizes and `PosDef` group correlation matrices, `riemCorrStatAIRM = 0` iff
all group centered correlation matrices coincide. -/
theorem riemCorrStatAIRM_eq_zero_iff (hn : ∀ j : Fin J, 0 < n j)
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    (hpos : ∀ j : Fin J, (sampleCenteredCorrMatrix (X j) (μ_grp j)).PosDef) :
    riemCorrStatAIRM X μ_grp = 0 ↔ ∀ j₁ j₂ : Fin J,
      sampleCenteredCorrMatrix (X j₁) (μ_grp j₁) = sampleCenteredCorrMatrix (X j₂) (μ_grp j₂) :=
  pairwise_upperTriangular_sum_eq_zero_iff hn
    (fun j ↦ sampleCenteredCorrMatrix (X j) (μ_grp j)) spdDistAIRM
    (fun _ _ ↦ spdDistAIRM_nonneg _ _) (fun j j' ↦ spdDistAIRM_eq_zero_iff (hpos j) (hpos j'))

/-- Log-Euclidean Riemannian pairwise centered-correlation statistic $R_{P, \mathrm{LERM}}$. -/
def riemCorrStatLERM (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s) : ℝ :=
  ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
    spdDistLERM (sampleCenteredCorrMatrix (X j) (μ_grp j))
      (sampleCenteredCorrMatrix (X j') (μ_grp j'))

/-- Definitional unfolding of `riemCorrStatLERM`. -/
theorem riemCorrStatLERM_def (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) :
    riemCorrStatLERM X μ_grp =
      ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j, groupProportion n j * groupProportion n j' *
        spdDistLERM (sampleCenteredCorrMatrix (X j) (μ_grp j))
          (sampleCenteredCorrMatrix (X j') (μ_grp j')) := by rfl

/-- Nonnegativity of `riemCorrStatLERM`. -/
theorem riemCorrStatLERM_nonneg (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s)
    (μ_grp : Fin J → ∀ s, Ω s) : 0 ≤ riemCorrStatLERM X μ_grp :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n j'))
      (spdDistLERM_nonneg _ _)

/-- For positive group sizes and `PosDef` group correlation matrices, `riemCorrStatLERM = 0` iff
all group centered correlation matrices coincide. -/
theorem riemCorrStatLERM_eq_zero_iff (hn : ∀ j : Fin J, 0 < n j)
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    (hpos : ∀ j : Fin J, (sampleCenteredCorrMatrix (X j) (μ_grp j)).PosDef) :
    riemCorrStatLERM X μ_grp = 0 ↔ ∀ j₁ j₂ : Fin J,
      sampleCenteredCorrMatrix (X j₁) (μ_grp j₁) = sampleCenteredCorrMatrix (X j₂) (μ_grp j₂) :=
  pairwise_upperTriangular_sum_eq_zero_iff hn
    (fun j ↦ sampleCenteredCorrMatrix (X j) (μ_grp j)) spdDistLERM
    (fun _ _ ↦ spdDistLERM_nonneg _ _) (fun j j' ↦ spdDistLERM_eq_zero_iff (hpos j) (hpos j'))

end RiemannianSPDAndCorr

/-! ### 4. Statistics Based on the Fréchet ANOVA for Covariances -/

section CovarianceFrechetAnova

variable {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂]

/-- Between-group Fréchet covariance statistic $F_{ss'} = \widehat{\sigma}_{pss'} - \sum_{j=1}^J
\gamma_j \widehat{\sigma}_{jss'}$. -/
def covAnovaFStat {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_p₁ : Ω₁) (μ_p₂ : Ω₂)
    (μ_grp₁ : Fin J → Ω₁) (μ_grp₂ : Fin J → Ω₂) : ℝ :=
  pooledSampleFrechetCov X₁ X₂ μ_p₁ μ_p₂ -
    ∑ j : Fin J, groupProportion n j * sampleFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j)

/-- Definitional unfolding of `covAnovaFStat`. -/
theorem covAnovaFStat_def {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_p₁ : Ω₁) (μ_p₂ : Ω₂)
    (μ_grp₁ : Fin J → Ω₁) (μ_grp₂ : Fin J → Ω₂) :
    covAnovaFStat X₁ X₂ μ_p₁ μ_p₂ μ_grp₁ μ_grp₂ =
      pooledSampleFrechetCov X₁ X₂ μ_p₁ μ_p₂ -
        ∑ j : Fin J,
          groupProportion n j * sampleFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j) := by rfl

/-- Entries of $\widehat{\Sigma}_p - \widehat{\Sigma}_g$ coincide with `covAnovaFStat`. -/
theorem covAnovaFStat_eq_sub_covMatrix_apply {S : Type*} {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (X : ∀ j : Fin J, ∀ s : S, Fin (n j) → Ω s) (μ_p : ∀ s, Ω s) (μ_grp : Fin J → ∀ s, Ω s)
    (s s' : S) :
    covAnovaFStat (fun j ↦ X j s) (fun j ↦ X j s') (μ_p s) (μ_p s')
        (fun j ↦ μ_grp j s) (fun j ↦ μ_grp j s') =
      (pooledSampleFrechetCovMatrix X μ_p - sampleGroupMeanFrechetCovMatrix X μ_grp) s s' := by
  simp [covAnovaFStat_def]

/-- Sample variance estimator $\widehat{\mathrm{Var}}(\widehat{\sigma}_{jss'})$ of a group sample
Fréchet covariance. -/
def sampleVarOfFrechetCov {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂)
    (μ_hat₁ : Ω₁) (μ_hat₂ : Ω₂) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, dist (X₁ i) μ_hat₁ ^ 2 * dist (X₂ i) μ_hat₂ ^ 2) -
    sampleFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ ^ 2

/-- Definitional unfolding of `sampleVarOfFrechetCov`. -/
theorem sampleVarOfFrechetCov_def {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂)
    (μ_hat₁ : Ω₁) (μ_hat₂ : Ω₂) :
    sampleVarOfFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, dist (X₁ i) μ_hat₁ ^ 2 * dist (X₂ i) μ_hat₂ ^ 2) -
        sampleFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ ^ 2 := by rfl

/-- `sampleVarOfFrechetCov` is always nonnegative. -/
theorem sampleVarOfFrechetCov_nonneg {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂)
    (μ_hat₁ : Ω₁) (μ_hat₂ : Ω₂) : 0 ≤ sampleVarOfFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ := by
  rw [sampleVarOfFrechetCov_def, sampleFrechetCov_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i ↦ dist (X₁ i) μ_hat₁ * dist (X₂ i) μ_hat₂)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hpow : ∑ i : Fin n, (dist (X₁ i) μ_hat₁ * dist (X₂ i) μ_hat₂) ^ 2 =
        ∑ i : Fin n, dist (X₁ i) μ_hat₁ ^ 2 * dist (X₂ i) μ_hat₂ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpow] at hcs; rw [sub_nonneg, mul_pow, inv_pow]
    calc
      ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, dist (X₁ i) μ_hat₁ * dist (X₂ i) μ_hat₂) ^ 2
        ≤ ((n : ℝ) ^ 2)⁻¹ *
            ((n : ℝ) * ∑ i : Fin n, dist (X₁ i) μ_hat₁ ^ 2 * dist (X₂ i) μ_hat₂ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, dist (X₁ i) μ_hat₁ ^ 2 * dist (X₂ i) μ_hat₂ ^ 2 := by
          field_simp [hn_pos.ne']

/-- Pairwise Fréchet covariance U-statistic $U_{ss'}$. -/
def covAnovaUStat {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_grp₁ : Fin J → Ω₁) (μ_grp₂ : Fin J → Ω₂) : ℝ :=
  ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j,
    (groupProportion n j * groupProportion n j' /
      (sampleVarOfFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j) *
        sampleVarOfFrechetCov (X₁ j') (X₂ j') (μ_grp₁ j') (μ_grp₂ j'))) *
      (sampleFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j) -
        sampleFrechetCov (X₁ j') (X₂ j') (μ_grp₁ j') (μ_grp₂ j')) ^ 2

/-- Definitional unfolding of `covAnovaUStat`. -/
theorem covAnovaUStat_def {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_grp₁ : Fin J → Ω₁) (μ_grp₂ : Fin J → Ω₂) :
    covAnovaUStat X₁ X₂ μ_grp₁ μ_grp₂ =
      ∑ j : Fin J, ∑ j' ∈ Finset.Ioi j,
        (groupProportion n j * groupProportion n j' /
          (sampleVarOfFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j) *
            sampleVarOfFrechetCov (X₁ j') (X₂ j') (μ_grp₁ j') (μ_grp₂ j'))) *
          (sampleFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j) -
            sampleFrechetCov (X₁ j') (X₂ j') (μ_grp₁ j') (μ_grp₂ j')) ^ 2 := by rfl

/-- `covAnovaUStat` is always nonnegative. -/
theorem covAnovaUStat_nonneg {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_grp₁ : Fin J → Ω₁) (μ_grp₂ : Fin J → Ω₂) :
    0 ≤ covAnovaUStat X₁ X₂ μ_grp₁ μ_grp₂ := by
  rw [covAnovaUStat_def]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (div_nonneg (mul_nonneg (groupProportion_nonneg n j) (groupProportion_nonneg n j'))
      (mul_nonneg (sampleVarOfFrechetCov_nonneg (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j))
        (sampleVarOfFrechetCov_nonneg (X₁ j') (X₂ j') (μ_grp₁ j') (μ_grp₂ j')))) (sq_nonneg _)

/-- Combined Fréchet ANOVA statistic $T_{ss'}$ for covariances. -/
def covAnovaTStat {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_p₁ : Ω₁) (μ_p₂ : Ω₂)
    (μ_grp₁ : Fin J → Ω₁) (μ_grp₂ : Fin J → Ω₂) : ℝ :=
  (totalSampleSize n : ℝ) * covAnovaUStat X₁ X₂ μ_grp₁ μ_grp₂ /
      (∑ j : Fin J,
        groupProportion n j / sampleVarOfFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j)) +
    (totalSampleSize n : ℝ) * covAnovaFStat X₁ X₂ μ_p₁ μ_p₂ μ_grp₁ μ_grp₂ ^ 2 /
      (∑ j : Fin J,
        groupProportion n j ^ 2 * sampleVarOfFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j))

/-- Definitional unfolding of `covAnovaTStat`. -/
theorem covAnovaTStat_def {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_p₁ : Ω₁) (μ_p₂ : Ω₂)
    (μ_grp₁ : Fin J → Ω₁) (μ_grp₂ : Fin J → Ω₂) :
    covAnovaTStat X₁ X₂ μ_p₁ μ_p₂ μ_grp₁ μ_grp₂ =
      (totalSampleSize n : ℝ) * covAnovaUStat X₁ X₂ μ_grp₁ μ_grp₂ /
          (∑ j : Fin J,
            groupProportion n j / sampleVarOfFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j)) +
        (totalSampleSize n : ℝ) * covAnovaFStat X₁ X₂ μ_p₁ μ_p₂ μ_grp₁ μ_grp₂ ^ 2 /
          (∑ j : Fin J,
            groupProportion n j ^ 2 *
              sampleVarOfFrechetCov (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j)) := by rfl

/-- `covAnovaTStat` is always nonnegative. -/
theorem covAnovaTStat_nonneg {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (X₂ : ∀ j : Fin J, Fin (n j) → Ω₂) (μ_p₁ : Ω₁) (μ_p₂ : Ω₂)
    (μ_grp₁ : Fin J → Ω₁) (μ_grp₂ : Fin J → Ω₂) :
    0 ≤ covAnovaTStat X₁ X₂ μ_p₁ μ_p₂ μ_grp₁ μ_grp₂ := by
  rw [covAnovaTStat_def]
  refine add_nonneg (div_nonneg ?_ ?_) (div_nonneg ?_ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (covAnovaUStat_nonneg X₁ X₂ μ_grp₁ μ_grp₂)
  · exact Finset.sum_nonneg fun j _ ↦ div_nonneg (groupProportion_nonneg n j)
      (sampleVarOfFrechetCov_nonneg (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j))
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _)
      (sampleVarOfFrechetCov_nonneg (X₁ j) (X₂ j) (μ_grp₁ j) (μ_grp₂ j))

/-- Diagonal self-specialization of `sampleVarOfFrechetCov` recovers `sampleVarOfFrechetVar`. -/
theorem sampleVarOfFrechetCov_self {n : ℕ} (X₁ : Fin n → Ω₁) (μ_hat₁ : Ω₁) :
    sampleVarOfFrechetCov X₁ X₁ μ_hat₁ μ_hat₁ = sampleVarOfFrechetVar X₁ μ_hat₁ := by
  rw [sampleVarOfFrechetCov_def, sampleVarOfFrechetVar_def,
    sampleFrechetCov_self_eq_sampleFrechetVariance, sampleFrechetVariance_def]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dist_comm (X₁ i) μ_hat₁]; ring

/-- Diagonal self-specialization of `covAnovaTStat` recovers single-space `anovaTStat`. -/
theorem covAnovaTStat_self {J : ℕ} {n : Fin J → ℕ} (X₁ : ∀ j : Fin J, Fin (n j) → Ω₁)
    (μ_p₁ : Ω₁) (μ_grp₁ : Fin J → Ω₁) :
    covAnovaTStat X₁ X₁ μ_p₁ μ_p₁ μ_grp₁ μ_grp₁ = anovaTStat X₁ μ_p₁ μ_grp₁ := by
  have hF : covAnovaFStat X₁ X₁ μ_p₁ μ_p₁ μ_grp₁ μ_grp₁ = anovaFStat X₁ μ_p₁ μ_grp₁ := by
    simp [covAnovaFStat_def, anovaFStat_def, pooledSampleFrechetCov_self,
      sampleFrechetCov_self_eq_sampleFrechetVariance]
  have hU : covAnovaUStat X₁ X₁ μ_grp₁ μ_grp₁ = anovaUStat X₁ μ_grp₁ := by
    simp [covAnovaUStat_def, anovaUStat_def, sampleVarOfFrechetCov_self,
      sampleFrechetCov_self_eq_sampleFrechetVariance]
  simp [covAnovaTStat_def, anovaTStat_def, hF, hU, sampleVarOfFrechetCov_self]

end CovarianceFrechetAnova

end Papers.arxiv_2306_12066
