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

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# Fréchet Means, Variances, Euclidean Specialization, Wasserstein-2, and Frobenius Norm

This module formalizes single-space Fréchet means and variances from Section 2 and the auxiliary
metric-space formulas from Appendix A of Fout and Fosdick (`arXiv:2306.12066`).

## Main declarations

* `Papers.arxiv_2306_12066.sampleEmpiricalMeasure`,
  `Papers.arxiv_2306_12066.frechetVariance`,
  `Papers.arxiv_2306_12066.sampleFrechetVariance`,
  `Papers.arxiv_2306_12066.IsFrechetMean`,
  `Papers.arxiv_2306_12066.IsSampleFrechetMean`: population and sample Fréchet means and
  variances, defined on `TauCeti.Probability.empiricalFiniteMeasure` and
  `TauCeti.IsFrechetBarycenter 2`.
* `Papers.arxiv_2306_12066.isFrechetMean_euclidean_iff`,
  `Papers.arxiv_2306_12066.frechetVariance_euclidean_eq_trace_covMatrix`,
  `Papers.arxiv_2306_12066.isSampleFrechetMean_euclidean_iff`: Euclidean $L^2$ specialization
  identifying Fréchet means with Bochner and arithmetic means.
* `Papers.arxiv_2306_12066.wassersteinEDist_gaussianReal_unitVar`: $W_2(N(a, 1), N(b, 1)) =
  |a - b|$.
* `Papers.arxiv_2306_12066.frobenius_norm_eq_sqrt_sum_eigenvalues₀_min`:
  $\|A\|_F = \sqrt{\sum_{i=1}^{\min(m, n)} \lambda_i(A^T A)}$.

## Source correspondence

* Section 2 (`main.tex` lines 151–171): equations (1)–(4) (Fréchet mean, sample Fréchet mean,
  Fréchet variance, sample Fréchet variance) and Euclidean specialization (line 162).
* Appendix A (`main.tex` lines 853–881): Wasserstein-$2$ distance between unit-variance univariate
  normals (line 873) and Frobenius norm spectral identity (line 877).

## Formalization Notes

None for the single-space and Appendix A definitions formalized here; multi-group ANOVA source
discrepancies are documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal BigOperators RealInnerProductSpace MatrixOrder

/-! ### 1. Population and Sample Fréchet Means and Variances -/

section EmpiricalMeasures

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Empirical measure $\frac{1}{n} \sum_{i=1}^n \delta_{X_i}$ of a finite sample `X : Fin n → Ω`,
realized via `TauCeti.Probability.empiricalFiniteMeasure`. -/
def sampleEmpiricalMeasure {n : ℕ} (X : Fin n → Ω) : Measure Ω :=
  (TauCeti.Probability.empiricalFiniteMeasure X : Measure Ω)

/-- Definitional unfolding of `sampleEmpiricalMeasure`. -/
theorem sampleEmpiricalMeasure_def {n : ℕ} (X : Fin n → Ω) :
    sampleEmpiricalMeasure X = (TauCeti.Probability.empiricalFiniteMeasure X : Measure Ω) := by
  rfl

/-- Explicit normalized Dirac-sum expansion of `sampleEmpiricalMeasure`. -/
theorem sampleEmpiricalMeasure_eq_inv_smul_sum {n : ℕ} (X : Fin n → Ω) :
    sampleEmpiricalMeasure X = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (X i) := by
  rw [sampleEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Fintype.card_fin, Finset.smul_sum]

/-- For nonempty sample size `0 < n`, `sampleEmpiricalMeasure X` is a probability measure. -/
theorem isProbabilityMeasure_sampleEmpiricalMeasure {n : ℕ} (hn : 0 < n) (X : Fin n → Ω) :
    IsProbabilityMeasure (sampleEmpiricalMeasure X) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [sampleEmpiricalMeasure_def]
  infer_instance

end EmpiricalMeasures

section SampleFrechetVariance

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- Sample Fréchet variance $\widehat{\sigma^2} = \frac{1}{n} \sum_{i=1}^n d(\hat{\mu}, X_i)^2$. -/
def sampleFrechetVariance {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, dist μ_hat (X i) ^ 2

/-- Definitional unfolding of `sampleFrechetVariance`. -/
theorem sampleFrechetVariance_def {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) :
    sampleFrechetVariance X μ_hat = (n : ℝ)⁻¹ * ∑ i : Fin n, dist μ_hat (X i) ^ 2 := by
  rfl

/-- `sampleFrechetVariance` is always nonnegative. -/
theorem sampleFrechetVariance_nonneg {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) :
    0 ≤ sampleFrechetVariance X μ_hat :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end SampleFrechetVariance

section FrechetMeanVar

variable {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]

/-- Population Fréchet variance $\sigma^2 = \int d(\mu, x)^2 \, dP(x)$ of a measure `P` about a
center `μ`. -/
def frechetVariance (P : Measure Ω) (μ : Ω) : ℝ :=
  ∫ x, dist μ x ^ 2 ∂P

/-- Definitional unfolding of `frechetVariance`. -/
theorem frechetVariance_def (P : Measure Ω) (μ : Ω) :
    frechetVariance P μ = ∫ x, dist μ x ^ 2 ∂P := by
  rfl

/-- `frechetVariance` is always nonnegative. -/
theorem frechetVariance_nonneg (P : Measure Ω) (μ : Ω) : 0 ≤ frechetVariance P μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `μ` is a population Fréchet mean of `P` if it is a finite `2`-Fréchet barycenter in the sense
of `TauCeti.IsFrechetBarycenter 2 P μ`. -/
def IsFrechetMean (P : Measure Ω) (μ : Ω) : Prop :=
  TauCeti.IsFrechetBarycenter 2 P μ

/-- Definitional unfolding of `IsFrechetMean`. -/
theorem isFrechetMean_def (P : Measure Ω) (μ : Ω) :
    IsFrechetMean P μ = TauCeti.IsFrechetBarycenter 2 P μ := by
  rfl

/-- Characterization of `IsFrechetMean`. -/
@[simp, grind =]
theorem isFrechetMean_iff {P : Measure Ω} {μ : Ω} :
    IsFrechetMean P μ ↔ TauCeti.IsFrechetBarycenter 2 P μ := by
  rfl

/-- `TauCeti.frechetPower 2` reduces to `ENNReal.ofReal` of `frechetVariance` when the squared
distance is integrable. -/
theorem frechetPower_two_eq_ofReal_frechetVariance
    {P : Measure Ω} {ω : Ω} (hint : Integrable (fun x ↦ dist ω x ^ 2) P) :
    TauCeti.frechetPower 2 P ω = ENNReal.ofReal (frechetVariance P ω) := by
  rw [TauCeti.frechetPower_def, frechetVariance_def, ENNReal.toReal_ofNat]
  calc
    ∫⁻ x, edist ω x ^ (2 : ℝ) ∂P = ∫⁻ x, ENNReal.ofReal (dist ω x ^ 2) ∂P := by
      refine lintegral_congr fun x ↦ ?_
      rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
    _ = ENNReal.ofReal (∫ x, dist ω x ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm

/-- On a finite measure space, square-distance integrability at one center `μ` transfers to every
other center `ω`. -/
theorem integrable_dist_sq_of_one [OpensMeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {μ ω : Ω} (hμ : Integrable (fun x ↦ dist μ x ^ 2) P) :
    Integrable (fun x ↦ dist ω x ^ 2) P := by
  have hm : AEStronglyMeasurable (fun x ↦ dist ω x ^ 2) P :=
    ((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable
  refine ((hμ.const_mul 2).add (integrable_const (2 * dist ω μ ^ 2))).mono' hm
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : dist ω x ≤ dist ω μ + dist μ x := dist_triangle ω μ x
  have hsq : (dist ω μ + dist μ x) ^ 2 ≤ 2 * dist μ x ^ 2 + 2 * dist ω μ ^ 2 := by
    nlinarith [sq_nonneg (dist ω μ - dist μ x)]
  exact (pow_le_pow_left₀ dist_nonneg htri 2).trans hsq

/-- Under finite second moments, `IsFrechetMean P μ` holds if and only if `μ` minimizes the
expected squared distance `frechetVariance P ω` over all `ω : Ω`. -/
theorem isFrechetMean_iff_integral_le [OpensMeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Ω} (hInt : Integrable (fun x ↦ dist μ x ^ 2) P) :
    IsFrechetMean P μ ↔ ∀ ω : Ω, frechetVariance P μ ≤ frechetVariance P ω := by
  have hhm : ∀ z, AEMeasurable (fun y ↦ edist z y) P :=
    fun z ↦ (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [isFrechetMean_iff,
    TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hhm]
  have hfin : TauCeti.frechetRadius 2 P μ ≠ ⊤ := by
    intro htop
    have hr := TauCeti.frechetRadius_rpow_eq_frechetPower (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      (hhm μ)
    rw [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos two_pos,
      frechetPower_two_eq_ofReal_frechetVariance hInt] at hr
    exact ENNReal.ofReal_ne_top hr.symm
  refine ⟨fun h ω ↦ ?_, fun h ↦ ⟨hfin, fun ω ↦ ?_⟩⟩
  · have hω_int := integrable_dist_sq_of_one (ω := ω) hInt
    have hpow := h.2 ω
    rw [frechetPower_two_eq_ofReal_frechetVariance hInt,
      frechetPower_two_eq_ofReal_frechetVariance hω_int,
      ENNReal.ofReal_le_ofReal_iff (frechetVariance_nonneg P ω)] at hpow
    exact hpow
  · have hω_int := integrable_dist_sq_of_one (ω := ω) hInt
    rw [frechetPower_two_eq_ofReal_frechetVariance hInt,
      frechetPower_two_eq_ofReal_frechetVariance hω_int]
    exact ENNReal.ofReal_le_ofReal (h ω)

/-- `μ_hat` is a sample Fréchet mean of `X : Fin n → Ω` if it is a Fréchet mean of the empirical
measure `sampleEmpiricalMeasure X`. -/
def IsSampleFrechetMean {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) : Prop :=
  IsFrechetMean (sampleEmpiricalMeasure X) μ_hat

/-- Definitional unfolding of `IsSampleFrechetMean`. -/
theorem isSampleFrechetMean_def {n : ℕ} (X : Fin n → Ω) (μ_hat : Ω) :
    IsSampleFrechetMean X μ_hat = IsFrechetMean (sampleEmpiricalMeasure X) μ_hat := by
  rfl

/-- Characterization of `IsSampleFrechetMean`. -/
@[simp, grind =]
theorem isSampleFrechetMean_iff {n : ℕ} {X : Fin n → Ω} {μ_hat : Ω} :
    IsSampleFrechetMean X μ_hat ↔ IsFrechetMean (sampleEmpiricalMeasure X) μ_hat := by
  rfl

/-- Strong measurability of `x ↦ dist ω x ^ 2` under `OpensMeasurableSpace`. -/
theorem stronglyMeasurable_dist_sq [OpensMeasurableSpace Ω] (ω : Ω) :
    StronglyMeasurable (fun x : Ω ↦ dist ω x ^ 2) :=
  ((continuous_const.dist continuous_id).pow 2).measurable.stronglyMeasurable

/-- `frechetVariance` of `sampleEmpiricalMeasure X` equals `sampleFrechetVariance X`. -/
theorem frechetVariance_sampleEmpiricalMeasure [OpensMeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω) (ω : Ω) :
    frechetVariance (sampleEmpiricalMeasure X) ω = sampleFrechetVariance X ω := by
  rw [frechetVariance_def, sampleEmpiricalMeasure_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure (stronglyMeasurable_dist_sq ω),
    Fintype.card_fin, smul_eq_mul, sampleFrechetVariance_def]

/-- For `0 < n`, `IsSampleFrechetMean X μ_hat` holds if and only if `μ_hat` minimizes the
empirical sum of squared distances over all `ω : Ω`. -/
theorem isSampleFrechetMean_iff_sum_le [OpensMeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω) (μ_hat : Ω) :
    IsSampleFrechetMean X μ_hat ↔
      ∀ ω : Ω, sampleFrechetVariance X μ_hat ≤ sampleFrechetVariance X ω := by
  have _ := isProbabilityMeasure_sampleEmpiricalMeasure hn X
  have hinv_ne_zero : ((n : ℝ≥0∞)⁻¹) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  have hinv_ne_top : ((n : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hint : Integrable (fun x ↦ dist μ_hat x ^ 2) (sampleEmpiricalMeasure X) := by
    rw [sampleEmpiricalMeasure_eq_inv_smul_sum, integrable_smul_measure hinv_ne_zero hinv_ne_top,
      integrable_finsetSum_measure]
    exact fun _ _ ↦ integrable_dirac' (stronglyMeasurable_dist_sq μ_hat) (by simp)
  rw [isSampleFrechetMean_iff, isFrechetMean_iff_integral_le hint]
  simp_rw [frechetVariance_sampleEmpiricalMeasure]

/-- For `0 < n`, `IsSampleFrechetMean X μ_hat` holds if and only if `μ_hat` minimizes the
unnormalized empirical sum of squared distances. -/
theorem isSampleFrechetMean_iff_unnormalized_sum_le [OpensMeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω) (μ_hat : Ω) :
    IsSampleFrechetMean X μ_hat ↔
      ∀ ω : Ω, ∑ i : Fin n, dist μ_hat (X i) ^ 2 ≤ ∑ i : Fin n, dist ω (X i) ^ 2 := by
  rw [isSampleFrechetMean_iff_sum_le hn]
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  refine forall_congr' fun ω ↦ ?_
  rw [sampleFrechetVariance_def, sampleFrechetVariance_def, mul_le_mul_iff_right₀ hn_pos]

end FrechetMeanVar

/-! ### 2. Euclidean $L^2$ Specialization -/

section EuclideanSpecialization

variable {d : ℕ}

/-- In Euclidean space `EuclideanSpace ℝ (Fin d)` equipped with the $L^2$ metric, the population
Fréchet mean of any probability measure with finite second moment exists uniquely and equals its
Bochner mean `∫ x, x ∂P`. -/
theorem isFrechetMean_euclidean_iff (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (μ : EuclideanSpace ℝ (Fin d)) :
    IsFrechetMean P μ ↔ μ = ∫ x, x ∂P := by
  have hInt (ω : EuclideanSpace ℝ (Fin d)) : Integrable (fun x ↦ dist ω x ^ 2) P := by
    have hmem : MemLp (fun x ↦ ω - x) 2 P := (memLp_const ω).sub hP
    simpa only [dist_eq_norm] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [isFrechetMean_iff_integral_le (hInt μ)]
  have hvar (ω : EuclideanSpace ℝ (Fin d)) :
      frechetVariance P ω = ‖∫ x, x ∂P - ω‖ ^ 2 + Matrix.trace (TauCeti.covMatrix P) := by
    rw [frechetVariance_def]
    simpa only [dist_comm ω, dist_eq_norm] using
      TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hP ω
  simp_rw [hvar]
  constructor
  · intro h
    have h0 := h (∫ x, x ∂P)
    rw [sub_self, norm_zero, sq_eq_zero_iff.mpr rfl] at h0
    have hsq0 : ‖∫ x, x ∂P - μ‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  · rintro rfl ω
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- In Euclidean space `EuclideanSpace ℝ (Fin d)`, the Fréchet variance equals the trace of the
covariance matrix `TauCeti.covMatrix P`. -/
theorem frechetVariance_euclidean_eq_trace_covMatrix (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    frechetVariance P (∫ x, x ∂P) = Matrix.trace (TauCeti.covMatrix P) := by
  rw [frechetVariance_def]
  have h :=
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hP (∫ x, x ∂P)
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h
  simpa only [dist_comm (∫ x, x ∂P), dist_eq_norm] using h

/-- Parallel-axis identity for Euclidean sample Fréchet variance: the average squared distance to
`ω` equals `‖finiteMean ℝ X - ω‖ ^ 2` plus the sample Fréchet variance at `finiteMean ℝ X`. -/
theorem euclidean_sample_sum_sq_eq {n : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ω : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, dist ω (X i) ^ 2 =
      ‖TauCeti.finiteMean ℝ X - ω‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n, dist (TauCeti.finiteMean ℝ X) (X i) ^ 2 := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  set m := TauCeti.finiteMean ℝ X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcross : ∑ i : Fin n, ⟪X i - m, m - ω⟫ = 0 := by
    rw [← sum_inner, TauCeti.sum_sub_finiteMean, inner_zero_left]
  have hsum : ∑ i : Fin n, ‖X i - ω‖ ^ 2 =
      ∑ i : Fin n, ‖X i - m‖ ^ 2 + (n : ℝ) * ‖m - ω‖ ^ 2 := by
    calc
      ∑ i : Fin n, ‖X i - ω‖ ^ 2
        = ∑ i : Fin n, (‖X i - m‖ ^ 2 + 2 * ⟪X i - m, m - ω⟫ + ‖m - ω‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← norm_add_sq_real, sub_add_sub_cancel]
      _ = (∑ i : Fin n, ‖X i - m‖ ^ 2) + 2 * (∑ i : Fin n, ⟪X i - m, m - ω⟫) +
            ∑ _i : Fin n, ‖m - ω‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i : Fin n, ‖X i - m‖ ^ 2 + (n : ℝ) * ‖m - ω‖ ^ 2 := by
            rw [hcross, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
  have hdist (y : EuclideanSpace ℝ (Fin d)) :
      ∑ i : Fin n, dist y (X i) ^ 2 = ∑ i : Fin n, ‖X i - y‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dist_comm, dist_eq_norm]
  rw [hdist ω, hdist m, hsum, mul_add]
  field_simp [hn_pos.ne']
  ring

/-- In Euclidean space `EuclideanSpace ℝ (Fin d)`, for `0 < n`, the sample Fréchet mean of
`X : Fin n → EuclideanSpace ℝ (Fin d)` exists uniquely and equals the arithmetic sample mean
`TauCeti.finiteMean ℝ X`. -/
theorem isSampleFrechetMean_euclidean_iff {n : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (μ_hat : EuclideanSpace ℝ (Fin d)) :
    IsSampleFrechetMean X μ_hat ↔ μ_hat = TauCeti.finiteMean ℝ X := by
  rw [isSampleFrechetMean_iff_sum_le hn]
  simp only [sampleFrechetVariance_def]
  rw [euclidean_sample_sum_sq_eq hn X μ_hat]
  constructor
  · intro h
    have h0 := h (TauCeti.finiteMean ℝ X)
    rw [euclidean_sample_sum_sq_eq hn X (TauCeti.finiteMean ℝ X), sub_self, norm_zero,
      zero_pow two_ne_zero, zero_add] at h0
    have hsq0 : ‖TauCeti.finiteMean ℝ X - μ_hat‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  · rintro rfl ω
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      euclidean_sample_sum_sq_eq hn X ω]
    exact le_add_of_nonneg_left (sq_nonneg _)

end EuclideanSpecialization

/-! ### 3. Appendix A: Wasserstein-2 Distance Between Unit-Variance Normals -/

section WassersteinGaussian

/-- For univariate normal distributions with identical unit variance `gaussianReal a 1` and
`gaussianReal b 1`, the quadratic Wasserstein distance equals `|a - b|`. -/
theorem wassersteinEDist_gaussianReal_unitVar (a b : ℝ) :
    TauCeti.wassersteinEDist 2
      (ProbabilityTheory.gaussianReal a 1) (ProbabilityTheory.gaussianReal b 1) =
      ENNReal.ofReal |a - b| := by
  let e : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) :=
    { toFun := EuclideanSpace.single 0
      invFun := fun x ↦ x 0
      left_inv := fun r ↦ by simp
      right_inv := fun x ↦ by
        ext i
        fin_cases i
        simp
      isometry_toFun := fun x y ↦ by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← PiLp.single_sub,
          PiLp.norm_single, Real.norm_eq_abs] }
  have he_meas : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap_eq (m : ℝ) :
      (ProbabilityTheory.gaussianReal m 1).map e =
        ProbabilityTheory.multivariateGaussian (EuclideanSpace.single 0 m) 1 := by
    have h1 := EuclideanSpace.multivariateGaussian_eq_map_single
      (EuclideanSpace.single (0 : Fin 1) m) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hm : (EuclideanSpace.single (0 : Fin 1) m) default = m := by simp
    rw [hm, Matrix.one_apply_eq, Real.toNNReal_one, Fin.default_eq_zero] at h1
    exact h1.symm
  rw [← TauCeti.wassersteinEDist_map_eq (p := 2) he_meas e.isometry, hmap_eq a, hmap_eq b,
    TauCeti.wassersteinEDist_two_multivariateGaussian Matrix.PosDef.one Matrix.PosSemidef.one]
  congr 1
  rw [TauCeti.gaussianWassersteinSq_def, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
    Matrix.mul_one, CFC.sqrt_one, Matrix.mul_one, CFC.sqrt_one, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one]
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single (0 : Fin 1) b‖ =
      |a - b| := by
    rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
  rw [hnorm, show |a - b| ^ 2 + 1 + 1 - 2 * 1 = |a - b| ^ 2 by ring, Real.sqrt_sq (abs_nonneg _)]

end WassersteinGaussian

/-! ### 4. Appendix A: Frobenius Norm Spectral Formula -/

section FrobeniusSpectral

open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm of a real `m × n` matrix equals the trace of `Aᵀ * A`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Frobenius norm spectral formula**: for an `m × n` real matrix `A`, the Frobenius norm equals
$\sqrt{\sum_{i=1}^{\min(m, n)} \lambda_i(A^T A)}$, where $\lambda_0 \ge \lambda_1 \ge \cdots$ are
the sorted eigenvalues of `Aᵀ * A` (= `Aᴴ * A`). -/
theorem frobenius_norm_eq_sqrt_sum_eigenvalues₀_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = √(∑ i : Fin (min m n),
      (isHermitian_conjTranspose_mul_self A).eigenvalues₀
        (Fin.castLE (by simpa only [Fintype.card_fin] using Nat.min_le_right m n) i)) := by
  set hG : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have hG_tr : (Aᵀ * A).trace = (Aᴴ * A).trace := by
    simp only [conjTranspose_eq_transpose_of_trivial]
  have htr : (Aᴴ * A).trace =
      ∑ i : Fin (min m n),
        hG.eigenvalues₀
          (Fin.castLE (by simpa only [Fintype.card_fin] using Nat.min_le_right m n) i) := by
    have h1 : (Aᴴ * A).trace = ∑ j : Fin n, hG.eigenvalues j := by
      simpa only [pow_one, RCLike.ofReal_real_eq_id, id_eq] using
        hG.trace_pow_eq_sum_eigenvalues_pow 1
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have h2 :
        ∑ j : Fin n, hG.eigenvalues j = ∑ i : Fin (Fintype.card (Fin n)), hG.eigenvalues₀ i := by
      refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
      exact (hG.eigenvalues_apply_equivOfCardEq i).symm
    rw [h1, h2]
    rcases le_or_gt m n with hmn | hnm
    · have hrank : (Aᴴ * A).rank ≤ m := by
        calc
          (Aᴴ * A).rank ≤ Aᴴ.rank := Matrix.rank_mul_le_left Aᴴ A
          _ ≤ m := by
            simpa only [conjTranspose_eq_transpose_of_trivial] using Aᵀ.rank_le_width
      have hG_psd : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
      have hsplit : ∑ i : Fin (Fintype.card (Fin n)), hG.eigenvalues₀ i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ) < m),
            hG.eigenvalues₀ i := by
        have htail : ∑ i ∈ Finset.univ.filter
              (fun i : Fin (Fintype.card (Fin n)) ↦ ¬ (i : ℕ) < m),
            hG.eigenvalues₀ i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          exact hG_psd.eigenvalues₀_eq_zero_of_rank_le hrank i
            (by simpa [Finset.mem_filter, not_lt] using hi)
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ) < m), htail, add_zero]
      rw [hsplit]
      refine (Finset.sum_bij (t := Finset.univ.filter
          (fun i : Fin (Fintype.card (Fin n)) ↦ (i : ℕ) < m))
        (fun (i : Fin (min m n)) _ ↦
          Fin.castLE (by rw [Fintype.card_fin]; exact Nat.min_le_right m n) i)
        (fun i _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left m n)⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
      refine ⟨⟨j.1, lt_min (Finset.mem_filter.mp hj).2
        (by simpa only [Fintype.card_fin] using j.isLt)⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · refine (Fintype.sum_equiv (finCongr (by rw [Fintype.card_fin, min_eq_right hnm.le])) _ _
        fun i ↦ ?_).symm
      exact congrArg hG.eigenvalues₀ (Fin.ext rfl)
  rw [← Real.sqrt_sq (norm_nonneg A), frobenius_norm_sq_eq_trace_transpose_mul, hG_tr, htr]

end FrobeniusSpectral

end Papers.arxiv_2306_12066
