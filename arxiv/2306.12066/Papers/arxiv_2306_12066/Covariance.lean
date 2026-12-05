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

public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2306_12066.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Fréchet Covariance, Correlation, and Covariance Matrices

This module formalizes two-space population and sample Fréchet covariances and correlations from
Section 3 and multi-space Fréchet covariance matrices and Lemma 1 from Section 4 of Fout and
Fosdick (`arXiv:2306.12066`).

## Main declarations

* `Papers.arxiv_2306_12066.frechetCov`, `Papers.arxiv_2306_12066.sampleFrechetCov`:
  non-centered population and sample Fréchet covariances, together with nonnegativity, symmetry,
  diagonal reduction to Fréchet variance, and Euclidean absolute-deviation specialization
  contrasted with classical signed covariance.
* `Papers.arxiv_2306_12066.centeredFrechetCov`, `Papers.arxiv_2306_12066.sampleMeanDist`,
  `Papers.arxiv_2306_12066.sampleCenteredFrechetCov`: centered population and sample Fréchet
  covariances via `ProbabilityTheory.covariance`, plus an explicit two-point witness with strictly
  negative centered Fréchet covariance.
* `Papers.arxiv_2306_12066.frechetCorr`, `Papers.arxiv_2306_12066.sampleFrechetCorr`,
  `Papers.arxiv_2306_12066.centeredFrechetCorr`,
  `Papers.arxiv_2306_12066.sampleCenteredFrechetCorr`: non-centered (`[0, 1]`) and centered
  (`[-1, 1]`) population and sample Fréchet correlations, reusing `ProbabilityTheory.pearsonCorr`.
* `Papers.arxiv_2306_12066.popDistVec`, `Papers.arxiv_2306_12066.sampleDistVec`,
  `Papers.arxiv_2306_12066.frechetCovMatrix`,
  `Papers.arxiv_2306_12066.sampleFrechetCovMatrix`: $S$-space distance vectors and Fréchet
  covariance matrices with outer-product Bochner integral and empirical average representations.
* `Papers.arxiv_2306_12066.posSemidef_frechetCovMatrix`,
  `Papers.arxiv_2306_12066.posSemidef_frechetCovMatrix_of_integrable_sq`,
  `Papers.arxiv_2306_12066.posSemidef_sampleFrechetCovMatrix`,
  `Papers.arxiv_2306_12066.posDef_frechetCovMatrix`,
  `Papers.arxiv_2306_12066.posDef_frechetCovMatrix_of_integrable_sq`,
  `Papers.arxiv_2306_12066.posDef_frechetCovMatrix_of_support_ne_zero`,
  `Papers.arxiv_2306_12066.posDef_sampleFrechetCovMatrix`: positive semidefiniteness and
  positive definiteness of population and sample Fréchet covariance matrices.

## Source correspondence

* Section 3 (`main.tex` lines 225–319): equations (21)–(28) (non-centered and centered Fréchet
  covariances and correlations, Euclidean reduction on line 258, negative centered covariance on
  line 273, `[0, 1]` and `[-1, 1]` correlation bounds on line 288).
* Section 4 (`main.tex` lines 320–358): equations (29)–(30), outer-product representations
  $\Sigma = E[d_\mu d_\mu^T]$ and $\widehat{\Sigma} = \frac{1}{n} \sum_{i=1}^n d_{\hat{\mu}i}
  d_{\hat{\mu}i}^T$, and Lemma 1.

## Formalization Notes

In Lemma 1 (`main.tex` lines 336 and 348), strict positive definiteness of $\Sigma$ requires linear
non-degeneracy of the distance vector $d_\mu(\mathbf{X})$ rather than coordinatewise non-degeneracy
alone; see `README.md#formalization-notes` and `Papers/arxiv_2306_12066/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder

/-! ### 1. Non-Centered Two-Space Fréchet Covariance -/

section NonCenteredCovariance

variable {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀] [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂]

/-- Non-centered population Fréchet covariance
$\sigma_{ss'} = \int d(X_1(\omega), \mu_1) d(X_2(\omega), \mu_2) \, dP(\omega)$ of a joint random
object pair `(X₁, X₂)` on `(Ω₀, P)` about centers `(μ₁, μ₂)`. -/
def frechetCov (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) : ℝ :=
  ∫ ω, dist (X₁ ω) μ₁ * dist (X₂ ω) μ₂ ∂P

/-- Definitional unfolding of `frechetCov`. -/
theorem frechetCov_def (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) :
    frechetCov P X₁ X₂ μ₁ μ₂ = ∫ ω, dist (X₁ ω) μ₁ * dist (X₂ ω) μ₂ ∂P := by
  rfl

/-- `frechetCov` is always nonnegative because metric distances are nonnegative. -/
theorem frechetCov_nonneg (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) :
    0 ≤ frechetCov P X₁ X₂ μ₁ μ₂ :=
  integral_nonneg fun _ ↦ mul_nonneg dist_nonneg dist_nonneg

/-- `frechetCov` is symmetric in the two random object spaces. -/
theorem frechetCov_comm (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) :
    frechetCov P X₁ X₂ μ₁ μ₂ = frechetCov P X₂ X₁ μ₂ μ₁ := by
  rw [frechetCov_def, frechetCov_def]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

/-- Diagonal specialization of `frechetCov`: the self-covariance equals the expected squared
distance $\int d(\mu_1, X_1(\omega))^2 \, dP(\omega)$. -/
theorem frechetCov_self_eq_integral_sq (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (μ₁ : Ω₁) :
    frechetCov P X₁ X₁ μ₁ μ₁ = ∫ ω, dist μ₁ (X₁ ω) ^ 2 ∂P := by
  rw [frechetCov_def]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [dist_comm μ₁, sq]

/-- Diagonal specialization of `frechetCov` to `frechetVariance` of the pushforward law `P.map X₁`
when `X₁` is `AEMeasurable`. -/
theorem frechetCov_self_eq_frechetVariance_map [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]
    (P : Measure Ω₀) {X₁ : Ω₀ → Ω₁} (hX₁ : AEMeasurable X₁ P) (μ₁ : Ω₁) :
    frechetCov P X₁ X₁ μ₁ μ₁ = frechetVariance (P.map X₁) μ₁ := by
  rw [frechetVariance_def,
    integral_map hX₁ (stronglyMeasurable_dist_sq μ₁).aestronglyMeasurable,
    frechetCov_self_eq_integral_sq]

/-- Non-centered sample Fréchet covariance
$\widehat{\sigma}_{ss'} = \frac{1}{n} \sum_{i=1}^n d(X_{1i}, \hat{\mu}_1) d(X_{2i}, \hat{\mu}_2)$.
-/
def sampleFrechetCov {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, dist (X₁ i) μ_hat₁ * dist (X₂ i) μ_hat₂

/-- Definitional unfolding of `sampleFrechetCov`. -/
theorem sampleFrechetCov_def {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) :
    sampleFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, dist (X₁ i) μ_hat₁ * dist (X₂ i) μ_hat₂ := by
  rfl

/-- `sampleFrechetCov` is always nonnegative. -/
theorem sampleFrechetCov_nonneg {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) :
    0 ≤ sampleFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg dist_nonneg dist_nonneg)

/-- `sampleFrechetCov` is symmetric in the two sample sequences. -/
theorem sampleFrechetCov_comm {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) :
    sampleFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ = sampleFrechetCov X₂ X₁ μ_hat₂ μ_hat₁ := by
  rw [sampleFrechetCov_def, sampleFrechetCov_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Diagonal specialization of `sampleFrechetCov` to `sampleFrechetVariance`. -/
theorem sampleFrechetCov_self_eq_sampleFrechetVariance {n : ℕ} (X₁ : Fin n → Ω₁) (μ_hat₁ : Ω₁) :
    sampleFrechetCov X₁ X₁ μ_hat₁ μ_hat₁ = sampleFrechetVariance X₁ μ_hat₁ := by
  rw [sampleFrechetCov_def, sampleFrechetVariance_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dist_comm μ_hat₁, sq]

end NonCenteredCovariance

section EuclideanReduction

/-- On `ℝ`, non-centered `frechetCov` reduces to $E[|X_1 - \mu_1| |X_2 - \mu_2|]$ rather than
classical signed Euclidean covariance. -/
theorem frechetCov_real_eq_integral_abs_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (X₁ X₂ : Ω₀ → ℝ) (μ₁ μ₂ : ℝ) :
    frechetCov P X₁ X₂ μ₁ μ₂ = ∫ ω, |X₁ ω - μ₁| * |X₂ ω - μ₂| ∂P := by
  rw [frechetCov_def]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.dist_eq, Real.dist_eq]

/-- Countermonotonic Rademacher witness on `(Bool, fairBoolMeasure)` showing that `frechetCov` is
strictly positive (`= 1`) around the true means `(0, 0)` while classical Euclidean covariance is
strictly negative (`= -1`). -/
theorem frechetCov_pos_and_covariance_neg_rademacherBool :
    0 < frechetCov fairBoolMeasure rademacherBool (-rademacherBool) 0 0 ∧
      cov[rademacherBool, -rademacherBool; fairBoolMeasure] < 0 := by
  constructor
  · rw [frechetCov_real_eq_integral_abs_mul, integral_fairBoolMeasure]
    simp
  · rw [covariance_neg_right, covariance_self Measurable.of_discrete.aemeasurable,
      variance_rademacherBool]
    norm_num

end EuclideanReduction

/-! ### 2. Centered Two-Space Fréchet Covariance -/

section CenteredCovariance

variable {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀] [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂]

/-- Centered population Fréchet covariance
$\sigma'_{ss'} = \mathrm{Cov}_P(d(X_1, \mu_1), d(X_2, \mu_2))$, defined directly via
`ProbabilityTheory.covariance`. -/
def centeredFrechetCov (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) : ℝ :=
  cov[fun ω ↦ dist (X₁ ω) μ₁, fun ω ↦ dist (X₂ ω) μ₂; P]

/-- Definitional unfolding of `centeredFrechetCov`. -/
theorem centeredFrechetCov_def (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁)
    (μ₂ : Ω₂) :
    centeredFrechetCov P X₁ X₂ μ₁ μ₂ =
      cov[fun ω ↦ dist (X₁ ω) μ₁, fun ω ↦ dist (X₂ ω) μ₂; P] := by
  rfl

/-- `centeredFrechetCov` is symmetric in the two random object spaces. -/
theorem centeredFrechetCov_comm (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁)
    (μ₂ : Ω₂) :
    centeredFrechetCov P X₁ X₂ μ₁ μ₂ = centeredFrechetCov P X₂ X₁ μ₂ μ₁ := by
  rw [centeredFrechetCov_def, centeredFrechetCov_def, covariance_comm]

/-- Explicit centered-expectation integral formula for `centeredFrechetCov`. -/
theorem centeredFrechetCov_eq_integral (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂)
    (μ₁ : Ω₁) (μ₂ : Ω₂) :
    centeredFrechetCov P X₁ X₂ μ₁ μ₂ =
      ∫ ω, (dist (X₁ ω) μ₁ - ∫ ω', dist (X₁ ω') μ₁ ∂P) *
        (dist (X₂ ω) μ₂ - ∫ ω', dist (X₂ ω') μ₂ ∂P) ∂P := by
  rw [centeredFrechetCov_def, covariance]

/-- Empirical mean distance $\overline{d}_s = \frac{1}{n} \sum_{i=1}^n d(X_i, \hat{\mu})$ of a
finite sample to a center `μ_hat`. -/
def sampleMeanDist {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, dist (X i) μ_hat

/-- Definitional unfolding of `sampleMeanDist`. -/
theorem sampleMeanDist_def {Ω : Type*} [PseudoMetricSpace Ω] {n : ℕ} (X : Fin n → Ω)
    (μ_hat : Ω) :
    sampleMeanDist X μ_hat = (n : ℝ)⁻¹ * ∑ i : Fin n, dist (X i) μ_hat := by
  rfl

/-- Centered sample Fréchet covariance
$\widehat{\sigma}'_{ss'} = \frac{1}{n} \sum_{i=1}^n (d(X_{1i}, \hat{\mu}_1) - \overline{d}_1)
(d(X_{2i}, \hat{\mu}_2) - \overline{d}_2)$. -/
def sampleCenteredFrechetCov {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    (dist (X₁ i) μ_hat₁ - sampleMeanDist X₁ μ_hat₁) *
      (dist (X₂ i) μ_hat₂ - sampleMeanDist X₂ μ_hat₂)

/-- Definitional unfolding of `sampleCenteredFrechetCov`. -/
theorem sampleCenteredFrechetCov_def {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂)
    (μ_hat₁ : Ω₁) (μ_hat₂ : Ω₂) :
    sampleCenteredFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (dist (X₁ i) μ_hat₁ - sampleMeanDist X₁ μ_hat₁) *
          (dist (X₂ i) μ_hat₂ - sampleMeanDist X₂ μ_hat₂) := by
  rfl

/-- `sampleCenteredFrechetCov` is symmetric in the two sample sequences. -/
theorem sampleCenteredFrechetCov_comm {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂)
    (μ_hat₁ : Ω₁) (μ_hat₂ : Ω₂) :
    sampleCenteredFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ =
      sampleCenteredFrechetCov X₂ X₁ μ_hat₂ μ_hat₁ := by
  rw [sampleCenteredFrechetCov_def, sampleCenteredFrechetCov_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Explicit two-point witness on `(Bool, fairBoolMeasure)` showing that `centeredFrechetCov` can
be strictly negative (`= -1 / 36 < 0`) when the distance deviations in the two spaces vary
inversely. -/
theorem exists_centeredFrechetCov_neg :
    ∃ (X₁ X₂ : Bool → ℝ), centeredFrechetCov fairBoolMeasure X₁ X₂ 0 0 < 0 := by
  refine ⟨fun b ↦ if b then (1 / 3 : ℝ) else (2 / 3 : ℝ),
    fun b ↦ if b then (2 / 3 : ℝ) else (1 / 3 : ℝ), ?_⟩
  rw [centeredFrechetCov_eq_integral, integral_fairBoolMeasure, integral_fairBoolMeasure,
    integral_fairBoolMeasure]
  norm_num [Real.dist_eq]

/-- Explicit two-observation sample witness showing that `sampleCenteredFrechetCov` can also be
strictly negative (`= -1 / 36 < 0`). -/
theorem exists_sampleCenteredFrechetCov_neg :
    ∃ (X₁ X₂ : Fin 2 → ℝ), sampleCenteredFrechetCov X₁ X₂ 0 0 < 0 := by
  refine ⟨![(1 / 3 : ℝ), 2 / 3], ![(2 / 3 : ℝ), 1 / 3], ?_⟩
  simp only [sampleCenteredFrechetCov_def, sampleMeanDist_def, Fin.sum_univ_two]
  norm_num [Real.dist_eq]

end CenteredCovariance

/-! ### 3. Non-Centered and Centered Fréchet Correlations -/

section Correlations

variable {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀] [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂]

/-- Non-centered population Fréchet correlation
$\rho_{ss'} = \frac{E[d(X_1, \mu_1) d(X_2, \mu_2)]}{\sqrt{E[d(X_1, \mu_1)^2]
E[d(X_2, \mu_2)^2]}}$. -/
def frechetCorr (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) : ℝ :=
  frechetCov P X₁ X₂ μ₁ μ₂ /
    √((∫ ω, dist (X₁ ω) μ₁ ^ 2 ∂P) * ∫ ω, dist (X₂ ω) μ₂ ^ 2 ∂P)

/-- Definitional unfolding of `frechetCorr`. -/
theorem frechetCorr_def (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) :
    frechetCorr P X₁ X₂ μ₁ μ₂ =
      frechetCov P X₁ X₂ μ₁ μ₂ /
        √((∫ ω, dist (X₁ ω) μ₁ ^ 2 ∂P) * ∫ ω, dist (X₂ ω) μ₂ ^ 2 ∂P) := by
  rfl

/-- `frechetCorr` is symmetric in the two random object spaces. -/
theorem frechetCorr_comm (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) :
    frechetCorr P X₁ X₂ μ₁ μ₂ = frechetCorr P X₂ X₁ μ₂ μ₁ := by
  rw [frechetCorr_def, frechetCorr_def, frechetCov_comm,
    mul_comm (∫ ω, dist (X₁ ω) μ₁ ^ 2 ∂P)]

/-- Identification of the denominator of `frechetCorr` with the product of pushforward
`frechetVariance`s when `X₁` and `X₂` are `AEMeasurable`. -/
theorem frechetCorr_eq_div_frechetVariance_map [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂] (P : Measure Ω₀) {X₁ : Ω₀ → Ω₁}
    {X₂ : Ω₀ → Ω₂} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (μ₁ : Ω₁) (μ₂ : Ω₂) :
    frechetCorr P X₁ X₂ μ₁ μ₂ =
      frechetCov P X₁ X₂ μ₁ μ₂ /
        √(frechetVariance (P.map X₁) μ₁ * frechetVariance (P.map X₂) μ₂) := by
  rw [frechetCorr_def, ← frechetCov_self_eq_frechetVariance_map P hX₁ μ₁,
    ← frechetCov_self_eq_frechetVariance_map P hX₂ μ₂, frechetCov_self_eq_integral_sq,
    frechetCov_self_eq_integral_sq]
  simp_rw [dist_comm μ₁, dist_comm μ₂]

/-- `frechetCorr` is always nonnegative. -/
theorem frechetCorr_nonneg (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) :
    0 ≤ frechetCorr P X₁ X₂ μ₁ μ₂ :=
  div_nonneg (frechetCov_nonneg P X₁ X₂ μ₁ μ₂) (Real.sqrt_nonneg _)

/-- For square-integrable distances, `frechetCorr` is bounded above by `1`. -/
theorem frechetCorr_le_one (P : Measure Ω₀) {X₁ : Ω₀ → Ω₁} {X₂ : Ω₀ → Ω₂} {μ₁ : Ω₁} {μ₂ : Ω₂}
    (hX₁ : MemLp (fun ω ↦ dist (X₁ ω) μ₁) 2 P) (hX₂ : MemLp (fun ω ↦ dist (X₂ ω) μ₂) 2 P) :
    frechetCorr P X₁ X₂ μ₁ μ₂ ≤ 1 := by
  rw [frechetCorr_def]
  set d := √((∫ ω, dist (X₁ ω) μ₁ ^ 2 ∂P) * ∫ ω, dist (X₂ ω) μ₂ ^ 2 ∂P)
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  by_cases hd : d = 0
  · simp [hd]
  · rw [div_le_one (hd_nonneg.lt_of_ne' hd),
      ← Real.sqrt_sq (frechetCov_nonneg P X₁ X₂ μ₁ μ₂)]
    exact Real.sqrt_le_sqrt
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hX₁ hX₂)

/-- Non-centered population Fréchet correlation lies in `[0, 1]` whenever both distance functions
belong to `L²(P)`. -/
theorem frechetCorr_mem_Icc (P : Measure Ω₀) {X₁ : Ω₀ → Ω₁} {X₂ : Ω₀ → Ω₂} {μ₁ : Ω₁} {μ₂ : Ω₂}
    (hX₁ : MemLp (fun ω ↦ dist (X₁ ω) μ₁) 2 P) (hX₂ : MemLp (fun ω ↦ dist (X₂ ω) μ₂) 2 P) :
    frechetCorr P X₁ X₂ μ₁ μ₂ ∈ Set.Icc 0 1 :=
  ⟨frechetCorr_nonneg P X₁ X₂ μ₁ μ₂, frechetCorr_le_one P hX₁ hX₂⟩

/-- Non-centered sample Fréchet correlation
$\hat{\rho}_{ss'} = \frac{\widehat{\sigma}_{ss'}}{\sqrt{\widehat{\sigma}_s^2
\widehat{\sigma}_{s'}^2}}$. -/
def sampleFrechetCorr {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) : ℝ :=
  sampleFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ /
    √(sampleFrechetVariance X₁ μ_hat₁ * sampleFrechetVariance X₂ μ_hat₂)

/-- Definitional unfolding of `sampleFrechetCorr`. -/
theorem sampleFrechetCorr_def {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) :
    sampleFrechetCorr X₁ X₂ μ_hat₁ μ_hat₂ =
      sampleFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ /
        √(sampleFrechetVariance X₁ μ_hat₁ * sampleFrechetVariance X₂ μ_hat₂) := by
  rfl

/-- Non-centered sample Fréchet correlation always lies in `[0, 1]`. -/
theorem sampleFrechetCorr_mem_Icc {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) :
    sampleFrechetCorr X₁ X₂ μ_hat₁ μ_hat₂ ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (sampleFrechetCov_nonneg X₁ X₂ μ_hat₁ μ_hat₂) (Real.sqrt_nonneg _), ?_⟩
  rw [sampleFrechetCorr_def]
  set d := √(sampleFrechetVariance X₁ μ_hat₁ * sampleFrechetVariance X₂ μ_hat₂)
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  by_cases hd : d = 0
  · simp [hd]
  · rw [div_le_one (hd_nonneg.lt_of_ne' hd),
      ← Real.sqrt_sq (sampleFrechetCov_nonneg X₁ X₂ μ_hat₁ μ_hat₂)]
    refine Real.sqrt_le_sqrt ?_
    rw [sampleFrechetCov_def, sampleFrechetVariance_def, sampleFrechetVariance_def]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n ↦ dist (X₁ i) μ_hat₁) (fun i : Fin n ↦ dist (X₂ i) μ_hat₂)
    have hdist₁ : ∑ i : Fin n, dist μ_hat₁ (X₁ i) ^ 2 = ∑ i : Fin n, dist (X₁ i) μ_hat₁ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [dist_comm]
    have hdist₂ : ∑ i : Fin n, dist μ_hat₂ (X₂ i) ^ 2 = ∑ i : Fin n, dist (X₂ i) μ_hat₂ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [dist_comm]
    rw [hdist₁, hdist₂]
    calc
      ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (X₁ i) μ_hat₁ * dist (X₂ i) μ_hat₂) ^ 2
        = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, dist (X₁ i) μ_hat₁ * dist (X₂ i) μ_hat₂) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 *
            ((∑ i : Fin n, dist (X₁ i) μ_hat₁ ^ 2) * ∑ i : Fin n, dist (X₂ i) μ_hat₂ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (X₁ i) μ_hat₁ ^ 2) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (X₂ i) μ_hat₂ ^ 2) := by ring

/-- Centered population Fréchet correlation $\rho'_{ss'}$, defined directly as the Pearson linear
correlation `ProbabilityTheory.pearsonCorr` of the distance functions. -/
def centeredFrechetCorr (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) : ℝ :=
  ProbabilityTheory.pearsonCorr (fun ω ↦ dist (X₁ ω) μ₁) (fun ω ↦ dist (X₂ ω) μ₂) P

/-- Definitional unfolding of `centeredFrechetCorr`. -/
theorem centeredFrechetCorr_def (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁)
    (μ₂ : Ω₂) :
    centeredFrechetCorr P X₁ X₂ μ₁ μ₂ =
      ProbabilityTheory.pearsonCorr (fun ω ↦ dist (X₁ ω) μ₁) (fun ω ↦ dist (X₂ ω) μ₂) P := by
  rfl

/-- `centeredFrechetCorr` is symmetric in the two random object spaces. -/
theorem centeredFrechetCorr_comm (P : Measure Ω₀) (X₁ : Ω₀ → Ω₁) (X₂ : Ω₀ → Ω₂) (μ₁ : Ω₁)
    (μ₂ : Ω₂) :
    centeredFrechetCorr P X₁ X₂ μ₁ μ₂ = centeredFrechetCorr P X₂ X₁ μ₂ μ₁ := by
  rw [centeredFrechetCorr_def, centeredFrechetCorr_def, pearsonCorr_comm]

/-- Centered population Fréchet correlation lies in `[-1, 1]` under a finite measure whenever both
distance functions belong to `L²(P)`. -/
theorem centeredFrechetCorr_mem_Icc (P : Measure Ω₀) [IsFiniteMeasure P] {X₁ : Ω₀ → Ω₁}
    {X₂ : Ω₀ → Ω₂} {μ₁ : Ω₁} {μ₂ : Ω₂} (hX₁ : MemLp (fun ω ↦ dist (X₁ ω) μ₁) 2 P)
    (hX₂ : MemLp (fun ω ↦ dist (X₂ ω) μ₂) 2 P) :
    centeredFrechetCorr P X₁ X₂ μ₁ μ₂ ∈ Set.Icc (-1) 1 := by
  rw [centeredFrechetCorr_def]
  exact pearsonCorr_mem_Icc hX₁ hX₂

/-- Centered sample Fréchet correlation $\hat{\rho}'_{ss'}$. -/
def sampleCenteredFrechetCorr {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ_hat₁ : Ω₁)
    (μ_hat₂ : Ω₂) : ℝ :=
  sampleCenteredFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ /
    √(((n : ℝ)⁻¹ * ∑ i : Fin n, (dist (X₁ i) μ_hat₁ - sampleMeanDist X₁ μ_hat₁) ^ 2) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (dist (X₂ i) μ_hat₂ - sampleMeanDist X₂ μ_hat₂) ^ 2))

/-- Definitional unfolding of `sampleCenteredFrechetCorr`. -/
theorem sampleCenteredFrechetCorr_def {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂)
    (μ_hat₁ : Ω₁) (μ_hat₂ : Ω₂) :
    sampleCenteredFrechetCorr X₁ X₂ μ_hat₁ μ_hat₂ =
      sampleCenteredFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ /
        √(((n : ℝ)⁻¹ * ∑ i : Fin n, (dist (X₁ i) μ_hat₁ - sampleMeanDist X₁ μ_hat₁) ^ 2) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (dist (X₂ i) μ_hat₂ - sampleMeanDist X₂ μ_hat₂) ^ 2)) := by
  rfl

/-- Centered sample Fréchet correlation always lies in `[-1, 1]`. -/
theorem sampleCenteredFrechetCorr_mem_Icc {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂)
    (μ_hat₁ : Ω₁) (μ_hat₂ : Ω₂) :
    sampleCenteredFrechetCorr X₁ X₂ μ_hat₁ μ_hat₂ ∈ Set.Icc (-1) 1 := by
  refine abs_le.mp ?_
  rw [sampleCenteredFrechetCorr_def, abs_div]
  set u : Fin n → ℝ := fun i ↦ dist (X₁ i) μ_hat₁ - sampleMeanDist X₁ μ_hat₁
  set v : Fin n → ℝ := fun i ↦ dist (X₂ i) μ_hat₂ - sampleMeanDist X₂ μ_hat₂
  set d := √(((n : ℝ)⁻¹ * ∑ i : Fin n, u i ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, v i ^ 2))
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  rw [abs_of_nonneg hd_nonneg]
  by_cases hd : d = 0
  · simp [hd]
  · rw [div_le_one (hd_nonneg.lt_of_ne' hd), ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sampleCenteredFrechetCov_def]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    calc
      ((n : ℝ)⁻¹ * ∑ i : Fin n, u i * v i) ^ 2
        = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, u i * v i) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((∑ i : Fin n, u i ^ 2) * ∑ i : Fin n, v i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, u i ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, v i ^ 2) := by ring

end Correlations

/-! ### 4. Multi-Space Distance Vectors, Fréchet Covariance Matrices, and Positive Definiteness -/

section CovarianceMatrices

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- Population distance vector $d_\mu(\mathbf{X})(\omega)_s = d(X_s(\omega), \mu_s)$ across a
family `S` of metric spaces. -/
def popDistVec {Ω₀ S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s) (ω : Ω₀) (s : S) : ℝ :=
  dist (X s ω) (μ s)

/-- Definitional unfolding of `popDistVec`. -/
theorem popDistVec_def {Ω₀ S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s) (ω : Ω₀) (s : S) :
    popDistVec X μ ω s = dist (X s ω) (μ s) := by
  rfl

/-- Coordinate evaluation of `popDistVec`. -/
@[simp, grind =]
theorem popDistVec_apply {Ω₀ S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s) (ω : Ω₀) (s : S) :
    popDistVec X μ ω s = dist (X s ω) (μ s) := by
  rfl

/-- Sample distance vector $d_{\hat{\mu} i, s} = d(X_{si}, \hat{\mu}_s)$ for the `i`-th
observation across `S` metric spaces. -/
def sampleDistVec {n : ℕ} {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) (i : Fin n) (s : S) : ℝ :=
  dist (X s i) (μ_hat s)

/-- Definitional unfolding of `sampleDistVec`. -/
theorem sampleDistVec_def {n : ℕ} {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) (i : Fin n) (s : S) :
    sampleDistVec X μ_hat i s = dist (X s i) (μ_hat s) := by
  rfl

/-- Coordinate evaluation of `sampleDistVec`. -/
@[simp, grind =]
theorem sampleDistVec_apply {n : ℕ} {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) (i : Fin n) (s : S) :
    sampleDistVec X μ_hat i s = dist (X s i) (μ_hat s) := by
  rfl

/-- Population Fréchet covariance matrix $\Sigma(s, s') = \mathrm{frechetCov}\ P\ (X\ s)\ (X\ s')
(\mu\ s)\ (\mu\ s')$ across `S` metric spaces. -/
def frechetCovMatrix {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s) : Matrix S S ℝ :=
  fun s s' ↦ frechetCov P (X s) (X s') (μ s) (μ s')

/-- Definitional unfolding of `frechetCovMatrix`. -/
theorem frechetCovMatrix_def {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s) :
    frechetCovMatrix P X μ = fun s s' ↦ frechetCov P (X s) (X s') (μ s) (μ s') := by
  rfl

/-- Entrywise formula for `frechetCovMatrix`. -/
@[simp, grind =]
theorem frechetCovMatrix_apply {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s) (s s' : S) :
    frechetCovMatrix P X μ s s' = frechetCov P (X s) (X s') (μ s) (μ s') := by
  rfl

/-- Diagonal entries of `frechetCovMatrix` equal the expected squared distances (Fréchet
variances). -/
theorem frechetCovMatrix_diag_eq_integral_sq {S : Type*} {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s) (s : S) :
    frechetCovMatrix P X μ s s = ∫ ω, dist (μ s) (X s ω) ^ 2 ∂P := by
  rw [frechetCovMatrix_apply, frechetCov_self_eq_integral_sq]

/-- Sample Fréchet covariance matrix $\widehat{\Sigma}(s, s') = \mathrm{sampleFrechetCov}\ (X\ s)
(X\ s')\ (\hat{\mu}\ s)\ (\hat{\mu}\ s')$ across `S` metric spaces. -/
def sampleFrechetCovMatrix {n : ℕ} {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) : Matrix S S ℝ :=
  fun s s' ↦ sampleFrechetCov (X s) (X s') (μ_hat s) (μ_hat s')

/-- Definitional unfolding of `sampleFrechetCovMatrix`. -/
theorem sampleFrechetCovMatrix_def {n : ℕ} {S : Type*} {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) :
    sampleFrechetCovMatrix X μ_hat =
      fun s s' ↦ sampleFrechetCov (X s) (X s') (μ_hat s) (μ_hat s') := by
  rfl

/-- Entrywise formula for `sampleFrechetCovMatrix`. -/
@[simp, grind =]
theorem sampleFrechetCovMatrix_apply {n : ℕ} {S : Type*} {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) (s s' : S) :
    sampleFrechetCovMatrix X μ_hat s s' = sampleFrechetCov (X s) (X s') (μ_hat s) (μ_hat s') := by
  rfl

/-- Diagonal entries of `sampleFrechetCovMatrix` equal `sampleFrechetVariance`. -/
theorem sampleFrechetCovMatrix_diag_eq_sampleFrechetVariance {n : ℕ} {S : Type*}
    {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s)
    (s : S) :
    sampleFrechetCovMatrix X μ_hat s s = sampleFrechetVariance (X s) (μ_hat s) := by
  rw [sampleFrechetCovMatrix_apply, sampleFrechetCov_self_eq_sampleFrechetVariance]

/-- Outer-product empirical representation of `sampleFrechetCovMatrix`:
$\widehat{\Sigma} = \frac{1}{n} \sum_{i=1}^n d_{\hat{\mu} i} d_{\hat{\mu} i}^T$. -/
theorem sampleFrechetCovMatrix_eq_avg_vecMulVec {n : ℕ} {S : Type*} {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) :
    sampleFrechetCovMatrix X μ_hat =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        Matrix.vecMulVec (sampleDistVec X μ_hat i) (sampleDistVec X μ_hat i) := by
  ext s s'
  simp [sampleFrechetCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Identification of `sampleFrechetCovMatrix` with `TauCeti.sampleSecondMoment` of the sample
distance vectors. -/
theorem sampleFrechetCovMatrix_eq_sampleSecondMoment {n : ℕ} {S : Type*} {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) :
    sampleFrechetCovMatrix X μ_hat = TauCeti.sampleSecondMoment (sampleDistVec X μ_hat) := by
  ext s s'
  simp [sampleFrechetCov_def, TauCeti.finiteMean_eq_inv_smul_sum]

section BochnerIntegralOuterProduct

open scoped Matrix.Norms.Elementwise

/-- Outer-product Bochner integral representation of `frechetCovMatrix`:
$\Sigma = \int d_\mu(\mathbf{X}) d_\mu(\mathbf{X})^T \, dP$, under integrability of pairwise
distance products. -/
theorem frechetCovMatrix_eq_integral_vecMulVec {S : Type*} [Fintype S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s)
    (hInt : ∀ s s', Integrable (fun ω ↦ dist (X s ω) (μ s) * dist (X s' ω) (μ s')) P) :
    frechetCovMatrix P X μ =
      ∫ ω, Matrix.vecMulVec (popDistVec X μ ω) (popDistVec X μ ω) ∂P := by
  have hrow (r : S) : Integrable (fun ω ↦ fun c : S ↦
      dist (X r ω) (μ r) * dist (X c ω) (μ c)) P :=
    integrable_pi_iff.mpr fun c ↦ hInt r c
  ext s s'
  change frechetCov P (X s) (X s') (μ s) (μ s') =
    ((∫ ω, (fun r c : S ↦ dist (X r ω) (μ r) * dist (X c ω) (μ c)) ∂P) s) s'
  rw [MeasureTheory.eval_integral hrow s, MeasureTheory.eval_integral (fun c ↦ hInt s c) s',
    frechetCov_def]

end BochnerIntegralOuterProduct

/-- `frechetCovMatrix` is always symmetric. -/
theorem isSymm_frechetCovMatrix {S : Type*} {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)]
    (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s) :
    (frechetCovMatrix P X μ).IsSymm := by
  ext s s'
  simpa only [Matrix.transpose_apply, frechetCovMatrix_apply] using
    frechetCov_comm P (X s') (X s) (μ s') (μ s)

/-- `sampleFrechetCovMatrix` is always symmetric. -/
theorem isSymm_sampleFrechetCovMatrix {n : ℕ} {S : Type*} {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) :
    (sampleFrechetCovMatrix X μ_hat).IsSymm := by
  ext s s'
  simpa only [Matrix.transpose_apply, sampleFrechetCovMatrix_apply] using
    sampleFrechetCov_comm (X s') (X s) (μ_hat s') (μ_hat s)

/-- Quadratic form identity for `frechetCovMatrix`:
$z^T \Sigma z = \int (z \cdot d_\mu(\mathbf{X})(\omega))^2 \, dP(\omega)$. -/
theorem dotProduct_mulVec_frechetCovMatrix_eq_integral_sq {S : Type*} [Fintype S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s)
    (hX : ∀ s, MemLp (fun ω ↦ dist (X s ω) (μ s)) 2 P) (z : S → ℝ) :
    z ⬝ᵥ (frechetCovMatrix P X μ *ᵥ z) = ∫ ω, (z ⬝ᵥ popDistVec X μ ω) ^ 2 ∂P := by
  have hInt (s s' : S) :
      Integrable (fun ω ↦ z s * z s' * (dist (X s ω) (μ s) * dist (X s' ω) (μ s'))) P :=
    ((hX s).integrable_mul (hX s')).const_mul (z s * z s')
  have hlhs : z ⬝ᵥ (frechetCovMatrix P X μ *ᵥ z) =
      ∑ s : S, ∑ s' : S, ∫ ω, z s * z s' * (dist (X s ω) (μ s) * dist (X s' ω) (μ s')) ∂P := by
    simp only [dotProduct, Matrix.mulVec, frechetCovMatrix_apply, frechetCov_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    have hmul : z s * ((∫ ω, dist (X s ω) (μ s) * dist (X s' ω) (μ s') ∂P) * z s') =
        (z s * z s') * ∫ ω, dist (X s ω) (μ s) * dist (X s' ω) (μ s') ∂P := by ring
    rw [hmul, ← integral_const_mul]
  rw [hlhs]
  have hsum : (∑ s : S, ∑ s' : S,
        ∫ ω, z s * z s' * (dist (X s ω) (μ s) * dist (X s' ω) (μ s')) ∂P) =
      ∫ ω, ∑ s : S, ∑ s' : S,
        z s * z s' * (dist (X s ω) (μ s) * dist (X s' ω) (μ s')) ∂P := by
    have hinner (s : S) :
        (∑ s' : S, ∫ ω, z s * z s' * (dist (X s ω) (μ s) * dist (X s' ω) (μ s')) ∂P) =
          ∫ ω, ∑ s' : S, z s * z s' * (dist (X s ω) (μ s) * dist (X s' ω) (μ s')) ∂P :=
      (integral_finsetSum Finset.univ fun s' _ ↦ hInt s s').symm
    simp_rw [hinner]
    exact (integral_finsetSum Finset.univ
      fun s _ ↦ integrable_finsetSum Finset.univ fun s' _ ↦ hInt s s').symm
  rw [hsum]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  simp only [dotProduct, popDistVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Quadratic form identity for `sampleFrechetCovMatrix`:
$z^T \widehat{\Sigma} z = \frac{1}{n} \sum_{i=1}^n (z \cdot d_{\hat{\mu} i})^2$. -/
theorem dotProduct_mulVec_sampleFrechetCovMatrix_eq_sum_sq {n : ℕ} {S : Type*} [Fintype S]
    {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s)
    (z : S → ℝ) :
    z ⬝ᵥ (sampleFrechetCovMatrix X μ_hat *ᵥ z) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (z ⬝ᵥ sampleDistVec X μ_hat i) ^ 2 := by
  have hlhs : z ⬝ᵥ (sampleFrechetCovMatrix X μ_hat *ᵥ z) =
      (n : ℝ)⁻¹ * ∑ s : S, ∑ s' : S, ∑ i : Fin n,
        z s * z s' * (dist (X s i) (μ_hat s) * dist (X s' i) (μ_hat s')) := by
    simp only [dotProduct, Matrix.mulVec, sampleFrechetCovMatrix_apply, sampleFrechetCov_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs]
  congr 1
  have hcomm1 : (∑ s : S, ∑ s' : S, ∑ i : Fin n,
        z s * z s' * (dist (X s i) (μ_hat s) * dist (X s' i) (μ_hat s'))) =
      ∑ s : S, ∑ i : Fin n, ∑ s' : S,
        z s * z s' * (dist (X s i) (μ_hat s) * dist (X s' i) (μ_hat s')) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, sampleDistVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring

/-- When every distance coordinate belongs to `L²(P)`, the population Fréchet covariance matrix
`frechetCovMatrix P X μ` is positive semidefinite. -/
theorem posSemidef_frechetCovMatrix {S : Type*} [Finite S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s)
    (hX : ∀ s, MemLp (fun ω ↦ dist (X s ω) (μ s)) 2 P) :
    (frechetCovMatrix P X μ).PosSemidef := by
  have := Fintype.ofFinite S
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_frechetCovMatrix P X μ)) fun z ↦ ?_
  rw [star_trivial, dotProduct_mulVec_frechetCovMatrix_eq_integral_sq P X μ hX z]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Positive semidefiniteness of `frechetCovMatrix P X μ` expressed directly in terms of
`AEMeasurable` distance coordinates and integrable squared distances. -/
theorem posSemidef_frechetCovMatrix_of_integrable_sq {S : Type*} [Finite S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s)
    (hMeas : ∀ s, AEStronglyMeasurable (fun ω ↦ dist (X s ω) (μ s)) P)
    (hInt : ∀ s, Integrable (fun ω ↦ dist (X s ω) (μ s) ^ 2) P) :
    (frechetCovMatrix P X μ).PosSemidef := by
  refine posSemidef_frechetCovMatrix P X μ fun s ↦ ?_
  rw [memLp_two_iff_integrable_sq (hMeas s)]
  exact hInt s

/-- The sample Fréchet covariance matrix `sampleFrechetCovMatrix X μ_hat` is always positive
semidefinite. -/
theorem posSemidef_sampleFrechetCovMatrix {n : ℕ} {S : Type*} [Finite S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s) :
    (sampleFrechetCovMatrix X μ_hat).PosSemidef := by
  rw [sampleFrechetCovMatrix_eq_sampleSecondMoment]
  exact TauCeti.posSemidef_sampleSecondMoment (sampleDistVec X μ_hat)

/-- If every distance coordinate belongs to `L²(P)` and every nonzero vector `z : S → ℝ` has
strictly positive expected squared inner product with `popDistVec X μ`, then
`frechetCovMatrix P X μ` is positive definite. -/
theorem posDef_frechetCovMatrix {S : Type*} [Fintype S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s)
    (hX : ∀ s, MemLp (fun ω ↦ dist (X s ω) (μ s)) 2 P)
    (hnondeg : ∀ z : S → ℝ, z ≠ 0 → 0 < ∫ ω, (z ⬝ᵥ popDistVec X μ ω) ^ 2 ∂P) :
    (frechetCovMatrix P X μ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_frechetCovMatrix P X μ)) fun z hz ↦ ?_
  rw [star_trivial, dotProduct_mulVec_frechetCovMatrix_eq_integral_sq P X μ hX z]
  exact hnondeg z hz

/-- Positive definiteness of `frechetCovMatrix P X μ` expressed in terms of integrable squared
distances and positive directional second moments. -/
theorem posDef_frechetCovMatrix_of_integrable_sq {S : Type*} [Fintype S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s)
    (hMeas : ∀ s, AEStronglyMeasurable (fun ω ↦ dist (X s ω) (μ s)) P)
    (hInt : ∀ s, Integrable (fun ω ↦ dist (X s ω) (μ s) ^ 2) P)
    (hnondeg : ∀ z : S → ℝ, z ≠ 0 → 0 < ∫ ω, (z ⬝ᵥ popDistVec X μ ω) ^ 2 ∂P) :
    (frechetCovMatrix P X μ).PosDef := by
  refine posDef_frechetCovMatrix P X μ (fun s ↦ ?_) hnondeg
  rw [memLp_two_iff_integrable_sq (hMeas s)]
  exact hInt s

/-- Non-null support of every nonzero linear combination `z ⬝ᵥ popDistVec X μ ω` implies strictly
positive directional second moment `0 < ∫ ω, (z ⬝ᵥ popDistVec X μ ω) ^ 2 ∂P`. -/
theorem integral_dotProduct_popDistVec_sq_pos_of_support_ne_zero {S : Type*} [Fintype S]
    {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s)
    (μ : ∀ s, Ω s) (hX : ∀ s, MemLp (fun ω ↦ dist (X s ω) (μ s)) 2 P)
    {z : S → ℝ} (hsupp : P {ω | z ⬝ᵥ popDistVec X μ ω ≠ 0} ≠ 0) :
    0 < ∫ ω, (z ⬝ᵥ popDistVec X μ ω) ^ 2 ∂P := by
  have hdot_Lp : MemLp (fun ω ↦ z ⬝ᵥ popDistVec X μ ω) 2 P := by
    have heq : (fun ω ↦ z ⬝ᵥ popDistVec X μ ω) =
        ∑ s : S, fun ω ↦ z s * dist (X s ω) (μ s) := by
      ext ω
      simp [dotProduct]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun s _ ↦ (hX s).const_mul (z s)
  have hsq_int : Integrable (fun ω ↦ (z ⬝ᵥ popDistVec X μ ω) ^ 2) P := by
    have hmul : Integrable (fun ω ↦ z ⬝ᵥ popDistVec X μ ω * z ⬝ᵥ popDistVec X μ ω) P :=
      hdot_Lp.integrable_mul hdot_Lp
    exact hmul.congr (.of_forall fun _ ↦ (sq _).symm)
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int, pos_iff_ne_zero]
  have hsupp_eq : Function.support (fun ω ↦ (z ⬝ᵥ popDistVec X μ ω) ^ 2) =
      {ω | z ⬝ᵥ popDistVec X μ ω ≠ 0} := by
    ext ω
    simp [Function.mem_support]
  rwa [hsupp_eq]

/-- If every distance coordinate belongs to `L²(P)` and `popDistVec X μ` does not concentrate on
any proper linear hyperplane (`P {ω | z ⬝ᵥ popDistVec X μ ω ≠ 0} ≠ 0` for all `z ≠ 0`), then
`frechetCovMatrix P X μ` is positive definite. -/
theorem posDef_frechetCovMatrix_of_support_ne_zero {S : Type*} [Fintype S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (P : Measure Ω₀) (X : ∀ s, Ω₀ → Ω s) (μ : ∀ s, Ω s)
    (hX : ∀ s, MemLp (fun ω ↦ dist (X s ω) (μ s)) 2 P)
    (hsupp : ∀ z : S → ℝ, z ≠ 0 → P {ω | z ⬝ᵥ popDistVec X μ ω ≠ 0} ≠ 0) :
    (frechetCovMatrix P X μ).PosDef :=
  posDef_frechetCovMatrix P X μ hX fun z hz ↦
    integral_dotProduct_popDistVec_sq_pos_of_support_ne_zero P X μ hX (hsupp z hz)

/-- If `0 < n` and the sample distance vectors `{sampleDistVec X μ_hat i}` span `S → ℝ`, then
`sampleFrechetCovMatrix X μ_hat` is positive definite. -/
theorem posDef_sampleFrechetCovMatrix {n : ℕ} {S : Type*} [Finite S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] (hn : 0 < n) (X : ∀ s, Fin n → Ω s) (μ_hat : ∀ s, Ω s)
    (hspan : Submodule.span ℝ (Set.range (sampleDistVec X μ_hat)) = ⊤) :
    (sampleFrechetCovMatrix X μ_hat).PosDef := by
  have := Fintype.ofFinite S
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_sampleFrechetCovMatrix X μ_hat)) fun z hz ↦ ?_
  rw [star_trivial, dotProduct_mulVec_sampleFrechetCovMatrix_eq_sum_sq]
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (z ⬝ᵥ sampleDistVec X μ_hat i) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine hnonneg.lt_of_ne' fun hzero ↦ hz ?_
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hsum_zero : ∑ i : Fin n, (z ⬝ᵥ sampleDistVec X μ_hat i) ^ 2 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hn_ne
  have hdot_zero (i : Fin n) : z ⬝ᵥ sampleDistVec X μ_hat i = 0 :=
    sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i
        (Finset.mem_univ i))
  have hall_orth : ∀ v ∈ Submodule.span ℝ (Set.range (sampleDistVec X μ_hat)), z ⬝ᵥ v = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      exact hdot_zero i
    · simp
    · intro x y _ _ hx hy
      rw [dotProduct_add, hx, hy, add_zero]
    · intro a x _ hx
      rw [dotProduct_smul, hx, smul_zero]
  have hzz : z ⬝ᵥ z = 0 := hall_orth z (by rw [hspan]; trivial)
  ext s
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (z i)).mp hzz s
      (Finset.mem_univ s) |> fun h ↦ by simpa [sq] using h)

end CovarianceMatrices

end Papers.arxiv_2306_12066
