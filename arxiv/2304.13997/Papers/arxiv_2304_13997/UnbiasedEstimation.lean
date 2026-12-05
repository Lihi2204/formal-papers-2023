module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Damaschke, Volker Kühn, Holger Nobach,
   "Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral
   Densities from Gappy Data", arXiv:2304.13997 (v1), https://arxiv.org/abs/2304.13997. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13997.Basic
public import PaperLib.Statistics.TimeSeries.Autocovariance

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Expectation, Bias, and Consistency of Gappy Estimators

This module formalizes the stochastic properties of the gappy time-series estimators defined in
`Papers.arxiv_2304_13997.Basic` over discrete-time weakly stationary processes on probability
spaces:

- `Papers.arxiv_2304_13997.crossCovariance` and
  `Papers.arxiv_2304_13997.IsJointlyWeaklyStationary`: lag-`k` cross-covariance `γ_{xy,k}` and
  joint weak stationarity of two processes `X, Y : ℤ → Ω → ℝ`.
- `Papers.arxiv_2304_13997.IsWeaklyStationary.integral_mul_eq`,
  `Papers.arxiv_2304_13997.IsWeaklyStationary.integral_sq_eq`, and
  `Papers.arxiv_2304_13997.IsJointlyWeaklyStationary.integral_mul_eq`: second-order product
  expectation identities `E[X_t X_s] = γ(s - t) + μ^2` and `E[X_t Y_s] = γ_{xy}(s - t) + μ_x μ_y`.
- `Papers.arxiv_2304_13997.integral_gappyMean_eq`: exact unbiasedness `E[\bar{z}] = μ` of the
  gappy sample mean (Eq. (4)).
- `Papers.arxiv_2304_13997.meanEstimatorVariance` and
  `Papers.arxiv_2304_13997.variance_gappyMean_eq`: exact finite-sample variance `σ_{\bar{z}}^2` of
  the gappy sample mean (Eq. (23)).
- `Papers.arxiv_2304_13997.integral_gappySampleVariance_eq`: exact finite-sample expectation
  `E[s^2] = σ^2 - σ_{\bar{z}}^2` of the weighted sample variance (Eq. (24) and Appendix A,
  Eqs. (53)–(55)).
- `Papers.arxiv_2304_13997.correctedSampleVariance`,
  `Papers.arxiv_2304_13997.integral_correctedSampleVariance_eq`, and
  `Papers.arxiv_2304_13997.classical_bessel_correction`: bias-corrected sample variance
  `\hat{s}^2 = s^2 + σ_{\bar{z}}^2` (Eq. (25)) and reduction to Bessel's `1/(N - 1)` correction for
  uncorrelated unit-weight observations (Footnote 2).
- `Papers.arxiv_2304_13997.integral_spectralDensityFromCov_eq`,
  `Papers.arxiv_2304_13997.integral_gappyPSD_eq_true`, and
  `Papers.arxiv_2304_13997.integral_gappyCrossPSD_eq_true`: spectral unbiasedness via linearity
  of the discrete Fourier transform (Sections 2.2–2.3).
- `Papers.arxiv_2304_13997.meanEstimatorVariance_le_of_finite_memory` and
  `Papers.arxiv_2304_13997.variance_gappyMean_le_of_finite_memory`: finite-memory `O(1 / D)`
  variance decay bound establishing `L^2`-consistency as total valid weight `D → ∞` (Section 4.2).

## Source correspondence

Corresponds to `Gappy_BiasFree_arXiv.tex` (`arXiv:2304.13997v1`):

- Section 2.1 (Eqs. (1)–(6)): `integral_gappyMean_eq`.
- Section 2.2 (Eqs. (7), (13)–(14), line 443): `integral_spectralDensityFromCov_eq`,
  `integral_gappyPSD_eq_true`.
- Section 2.3 (Eqs. (15), (21)–(22), line 501): `crossCovariance`,
  `IsJointlyWeaklyStationary`, `integral_gappyCrossPSD_eq_true`.
- Section 3.1 (Eqs. (23)–(25), Footnote 2): `meanEstimatorVariance`, `variance_gappyMean_eq`,
  `integral_gappySampleVariance_eq`, `correctedSampleVariance`,
  `integral_correctedSampleVariance_eq`, `classical_bessel_correction`.
- Section 4.2 (`\label{sec:RMS}`, lines 951–961): `meanEstimatorVariance_le_of_finite_memory`,
  `variance_gappyMean_le_of_finite_memory`.
- Appendix A (`\label{sec:appexpvari}`, Eqs. (53)–(55)): `integral_gappySampleVariance_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators Finset ProbabilityTheory

namespace Papers.arxiv_2304_13997

/-! ### Cross-covariance and joint weak stationarity -/

section JointStationarity

/-- Lag-`k` cross-covariance `γ_{xy,k} = Cov_μ(X_0, Y_k)` of two discrete-time real-valued
stochastic processes `X, Y : ℤ → Ω → ℝ` (Eq. (15)). -/
noncomputable def crossCovariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) (k : ℤ) : ℝ :=
  cov[X 0, Y k; μ]

/-- Function-level definitional equality for `crossCovariance`. -/
lemma crossCovariance_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) :
    crossCovariance X Y μ = fun k ↦ cov[X 0, Y k; μ] := by
  unfold crossCovariance
  rfl

/-- Pointwise evaluation of `crossCovariance` at lag `k`. -/
@[simp, grind =]
lemma crossCovariance_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) (k : ℤ) :
    crossCovariance X Y μ k = cov[X 0, Y k; μ] := by
  unfold crossCovariance
  rfl

/-- Joint weak stationarity of two discrete-time real-valued processes `X, Y : ℤ → Ω → ℝ`:
each process is weakly stationary and `Cov_μ(X_t, Y_s) = Cov_μ(X_0, Y_{s - t})` for all
`t, s : ℤ`. -/
def IsJointlyWeaklyStationary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.IsWeaklyStationary X μ ∧
    ProbabilityTheory.IsWeaklyStationary Y μ ∧
    ∀ t s : ℤ, cov[X t, Y s; μ] = cov[X 0, Y (s - t); μ]

/-- Definitional equality for `IsJointlyWeaklyStationary`. -/
lemma isJointlyWeaklyStationary_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) :
    IsJointlyWeaklyStationary X Y μ =
      (ProbabilityTheory.IsWeaklyStationary X μ ∧
        ProbabilityTheory.IsWeaklyStationary Y μ ∧
        ∀ t s : ℤ, cov[X t, Y s; μ] = cov[X 0, Y (s - t); μ]) := by
  unfold IsJointlyWeaklyStationary
  rfl

/-- Unfolding equivalence characterizing `IsJointlyWeaklyStationary`. -/
@[simp, grind =]
lemma isJointlyWeaklyStationary_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsJointlyWeaklyStationary X Y μ ↔
      ProbabilityTheory.IsWeaklyStationary X μ ∧
        ProbabilityTheory.IsWeaklyStationary Y μ ∧
        ∀ t s : ℤ, cov[X t, Y s; μ] = cov[X 0, Y (s - t); μ] := by
  unfold IsJointlyWeaklyStationary
  exact Iff.rfl

/-- The first component of a jointly weakly stationary pair is weakly stationary. -/
lemma IsJointlyWeaklyStationary.left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} (hXY : IsJointlyWeaklyStationary X Y μ) :
    ProbabilityTheory.IsWeaklyStationary X μ := hXY.1

/-- The second component of a jointly weakly stationary pair is weakly stationary. -/
lemma IsJointlyWeaklyStationary.right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} (hXY : IsJointlyWeaklyStationary X Y μ) :
    ProbabilityTheory.IsWeaklyStationary Y μ := hXY.2.1

/-- For a jointly weakly stationary pair `(X, Y)`, `Cov_μ(X_t, Y_s) = γ_{xy}(s - t)`. -/
theorem IsJointlyWeaklyStationary.cov_eq_crossCovariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} (hXY : IsJointlyWeaklyStationary X Y μ) (t s : ℤ) :
    cov[X t, Y s; μ] = crossCovariance X Y μ (s - t) := hXY.2.2 t s

/-- For a jointly weakly stationary pair `(X, Y)`, `Cov_μ(X_t, Y_{t + k}) = γ_{xy}(k)`. -/
theorem IsJointlyWeaklyStationary.cov_add_eq_crossCovariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} (hXY : IsJointlyWeaklyStationary X Y μ) (t k : ℤ) :
    cov[X t, Y (t + k); μ] = crossCovariance X Y μ k := by
  rw [hXY.cov_eq_crossCovariance, add_sub_cancel_left]

/-- Any weakly stationary process is jointly weakly stationary with itself. -/
theorem IsWeaklyStationary.isJointlyWeaklyStationary_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : ProbabilityTheory.IsWeaklyStationary X μ) :
    IsJointlyWeaklyStationary X X μ := by
  refine ⟨hX, hX, fun t s ↦ ?_⟩
  calc cov[X t, X s; μ]
      = ProbabilityTheory.autocovariance X μ (t - s) := hX.cov_eq_autocovariance t s
    _ = ProbabilityTheory.autocovariance X μ (s - t) := hX.autocovariance_sub_comm t s
    _ = cov[X (s - t), X 0; μ] := rfl
    _ = cov[X 0, X (s - t); μ] := ProbabilityTheory.covariance_comm _ _

end JointStationarity

/-! ### Second-order product expectation formulas -/

section ProductExpectations

/-- Second-order product expectation for a weakly stationary process on a probability space:
`E[X_t X_s] = γ_X(s - t) + μ^2`. -/
theorem IsWeaklyStationary.integral_mul_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX : ProbabilityTheory.IsWeaklyStationary X μ) (t s : ℤ) :
    ∫ ω, X t ω * X s ω ∂μ =
      ProbabilityTheory.autocovariance X μ (s - t) + (∫ ω, X 0 ω ∂μ) ^ 2 := by
  have hcov := ProbabilityTheory.covariance_eq_sub (hX.memLp t) (hX.memLp s)
  rw [hX.cov_eq_autocovariance t s, hX.autocovariance_sub_comm t s, hX.integral_eq t,
    hX.integral_eq s] at hcov
  change ProbabilityTheory.autocovariance X μ (s - t) =
    (∫ ω, X t ω * X s ω ∂μ) - (∫ ω, X 0 ω ∂μ) * (∫ ω, X 0 ω ∂μ) at hcov
  linarith [sq (∫ ω, X 0 ω ∂μ)]

/-- Second-moment identity for a weakly stationary process on a probability space:
`E[X_t^2] = γ_X(0) + μ^2`. -/
theorem IsWeaklyStationary.integral_sq_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hX : ProbabilityTheory.IsWeaklyStationary X μ) (t : ℤ) :
    ∫ ω, X t ω ^ 2 ∂μ =
      ProbabilityTheory.autocovariance X μ 0 + (∫ ω, X 0 ω ∂μ) ^ 2 := by
  simp_rw [sq]
  rw [IsWeaklyStationary.integral_mul_eq hX t t, sub_self, sq]

/-- Second-order product expectation for a jointly weakly stationary pair on a probability space:
`E[X_t Y_s] = γ_{xy}(s - t) + μ_x μ_y`. -/
theorem IsJointlyWeaklyStationary.integral_mul_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℤ → Ω → ℝ}
    (hXY : IsJointlyWeaklyStationary X Y μ) (t s : ℤ) :
    ∫ ω, X t ω * Y s ω ∂μ =
      crossCovariance X Y μ (s - t) + (∫ ω, X 0 ω ∂μ) * (∫ ω, Y 0 ω ∂μ) := by
  have hcov := ProbabilityTheory.covariance_eq_sub (hXY.left.memLp t) (hXY.right.memLp s)
  rw [hXY.cov_eq_crossCovariance t s, hXY.left.integral_eq t, hXY.right.integral_eq s] at hcov
  change crossCovariance X Y μ (s - t) =
    (∫ ω, X t ω * Y s ω ∂μ) - (∫ ω, X 0 ω ∂μ) * (∫ ω, Y 0 ω ∂μ) at hcov
  linarith

end ProductExpectations

/-! ### Unbiasedness and variance of the gappy mean estimator -/

section MeanEstimator

private lemma gappyMean_eq_of_mul_eq {N : ℕ} (w x z : Fin N → ℝ)
    (h : ∀ i : Fin N, w i * z i = w i * x i) :
    gappyMean w z = gappyMean w x := by
  simp only [gappyMean_def, h]

private lemma gappySampleVariance_eq_of_mul_eq {N : ℕ} (w x z : Fin N → ℝ)
    (h : ∀ i : Fin N, w i * z i = w i * x i) :
    gappySampleVariance w z = gappySampleVariance w x := by
  have hm : gappyMean w z = gappyMean w x := gappyMean_eq_of_mul_eq w x z h
  simp only [gappySampleVariance_def, hm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases mul_eq_mul_left_iff.mp (h i) with hzi | hwi
  · rw [hzi]
  · simp [hwi]

/-- **Unbiasedness of the gappy sample mean (Eq. (4)).** If `X` is weakly stationary with
respect to a probability measure `μ`, `D = totalWeight w ≠ 0`, and `w_i Z_i = w_i X_i` for every
`i : Fin N`, then `E[\bar{z}] = E[X_0]`. -/
theorem integral_gappyMean_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    (w : Fin N → ℝ) (Z : Fin N → Ω → ℝ)
    (hD : totalWeight w ≠ 0)
    (hmask : ∀ (i : Fin N) (ω : Ω), w i * Z i ω = w i * X i.1 ω) :
    ∫ ω, gappyMean w (fun i ↦ Z i ω) ∂μ = ∫ ω, X 0 ω ∂μ := by
  have hcongr : (fun ω ↦ gappyMean w (fun i ↦ Z i ω)) =
      fun ω ↦ (totalWeight w)⁻¹ * ∑ i : Fin N, w i * X i.1 ω := by
    ext ω
    rw [gappyMean_eq_of_mul_eq w (fun i ↦ X i.1 ω) (fun i ↦ Z i ω) (fun i ↦ hmask i ω),
      gappyMean_def]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ w i * X i.1 ω) μ := fun i _ ↦
    ((hX.memLp i.1).integrable one_le_two).const_mul (w i)
  rw [hcongr, integral_const_mul, integral_finsetSum _ hint]
  simp_rw [integral_const_mul, hX.integral_eq]
  rw [← Finset.sum_mul, ← totalWeight_def, inv_mul_cancel_left₀ hD]

/-- Variance formula `σ_{\bar{z}}^2 = D^{-2} ∑_{i=0}^{N-1} ∑_{j=0}^{N-1} w_i w_j γ_{j - i}` for
the weighted mean estimator (Eq. (23)). -/
noncomputable def meanEstimatorVariance {N : ℕ} (w : Fin N → ℝ) (γ : ℤ → ℝ) : ℝ :=
  (totalWeight w ^ 2)⁻¹ *
    ∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))

/-- Definitional equality for `meanEstimatorVariance`. -/
lemma meanEstimatorVariance_def {N : ℕ} (w : Fin N → ℝ) (γ : ℤ → ℝ) :
    meanEstimatorVariance w γ =
      (totalWeight w ^ 2)⁻¹ *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ)) := by
  unfold meanEstimatorVariance
  rfl

/-- **Exact variance of the gappy sample mean (Eq. (23)).** For any weakly stationary process `X`
on a probability space and masked observations `w_i Z_i = w_i X_i`,
`Var(\bar{z}) = D^{-2} ∑_i ∑_j w_i w_j γ_X(j - i)`. -/
theorem variance_gappyMean_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    (w : Fin N → ℝ) (Z : Fin N → Ω → ℝ)
    (hmask : ∀ (i : Fin N) (ω : Ω), w i * Z i ω = w i * X i.1 ω) :
    Var[fun ω ↦ gappyMean w (fun i ↦ Z i ω); μ] =
      meanEstimatorVariance w (ProbabilityTheory.autocovariance X μ) := by
  have hcongr : (fun ω ↦ gappyMean w (fun i ↦ Z i ω)) =
      fun ω ↦ (totalWeight w)⁻¹ * ∑ i : Fin N, w i * X i.1 ω := by
    ext ω
    rw [gappyMean_eq_of_mul_eq w (fun i ↦ X i.1 ω) (fun i ↦ Z i ω) (fun i ↦ hmask i ω),
      gappyMean_def]
  rw [hcongr, ProbabilityTheory.variance_const_mul, inv_pow,
    ProbabilityTheory.variance_fun_sum fun i ↦ (hX.memLp i.1).const_mul (w i),
    meanEstimatorVariance_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
    hX.cov_eq_autocovariance i.1 j.1, hX.autocovariance_sub_comm i.1 j.1, mul_assoc]

end MeanEstimator

/-! ### Sample variance bias, Bessel correction, and short-record adjustment -/

section VarianceEstimator

/-- **Finite-sample expectation of the weighted sample variance (Eq. (24) and Appendix A,
Eqs. (53)–(55)).** Under weak stationarity and `D = totalWeight w ≠ 0`,
`E[s^2] = γ_X(0) - σ_{\bar{z}}^2`. -/
theorem integral_gappySampleVariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    (w : Fin N → ℝ) (Z : Fin N → Ω → ℝ)
    (hD : totalWeight w ≠ 0)
    (hmask : ∀ (i : Fin N) (ω : Ω), w i * Z i ω = w i * X i.1 ω) :
    ∫ ω, gappySampleVariance w (fun i ↦ Z i ω) ∂μ =
      ProbabilityTheory.autocovariance X μ 0 -
        meanEstimatorVariance w (ProbabilityTheory.autocovariance X μ) := by
  have hcongr : (fun ω ↦ gappySampleVariance w (fun i ↦ Z i ω)) =
      fun ω ↦ (totalWeight w ^ 2)⁻¹ *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * (X i.1 ω ^ 2 - X i.1 ω * X j.1 ω) := by
    ext ω
    rw [gappySampleVariance_eq_of_mul_eq w (fun i ↦ X i.1 ω) (fun i ↦ Z i ω)
      (fun i ↦ hmask i ω), gappySampleVariance_eq_double_sum w (fun i ↦ X i.1 ω) hD]
  have hint_term : ∀ (i j : Fin N),
      Integrable (fun ω ↦ w i * w j * (X i.1 ω ^ 2 - X i.1 ω * X j.1 ω)) μ := fun i j ↦
    (((hX.memLp i.1).integrable_sq).sub
      ((hX.memLp i.1).integrable_mul (hX.memLp j.1))).const_mul (w i * w j)
  rw [hcongr, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term i j]
  have hsum_eq :
      (∑ i ∈ (Finset.univ : Finset (Fin N)),
        ∫ ω, ∑ j : Fin N, w i * w j * (X i.1 ω ^ 2 - X i.1 ω * X j.1 ω) ∂μ) =
      ∑ i : Fin N, ∑ j : Fin N,
        (w i * w j * ProbabilityTheory.autocovariance X μ 0 -
          w i * w j * ProbabilityTheory.autocovariance X μ ((j.1 : ℤ) - (i.1 : ℤ))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_term i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_sub (f := fun ω ↦ X i.1 ω ^ 2) (g := fun ω ↦ X i.1 ω * X j.1 ω)
        ((hX.memLp i.1).integrable_sq)
        ((hX.memLp i.1).integrable_mul (hX.memLp j.1)),
      IsWeaklyStationary.integral_sq_eq hX i.1,
      IsWeaklyStationary.integral_mul_eq hX i.1 j.1]
    ring
  rw [hsum_eq]
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← totalWeight_def w, mul_sub, meanEstimatorVariance_def]
  have hD2 : totalWeight w ^ 2 ≠ 0 := pow_ne_zero 2 hD
  congr 1
  calc (totalWeight w ^ 2)⁻¹ *
        (totalWeight w * totalWeight w * ProbabilityTheory.autocovariance X μ 0)
      = (totalWeight w ^ 2)⁻¹ *
          (totalWeight w ^ 2 * ProbabilityTheory.autocovariance X μ 0) := by ring
    _ = ProbabilityTheory.autocovariance X μ 0 := inv_mul_cancel_left₀ hD2 _

/-- Bias-corrected sample variance estimator `\hat{s}^2 = s^2 + σ_{\bar{z}}^2` (Eq. (25)). -/
noncomputable def correctedSampleVariance {N : ℕ} (w z : Fin N → ℝ) (σ_zbar_sq : ℝ) : ℝ :=
  gappySampleVariance w z + σ_zbar_sq

/-- Definitional equality for `correctedSampleVariance`. -/
lemma correctedSampleVariance_def {N : ℕ} (w z : Fin N → ℝ) (σ_zbar_sq : ℝ) :
    correctedSampleVariance w z σ_zbar_sq = gappySampleVariance w z + σ_zbar_sq := by
  unfold correctedSampleVariance
  rfl

/-- **Unbiasedness of the corrected sample variance estimator (Eq. (25) and Appendix A,
Eq. (55)).** Adding `σ_{\bar{z}}^2 = meanEstimatorVariance w γ_X` to `s^2` yields an exact
bias-free estimator of the true process variance `γ_X(0)`. -/
theorem integral_correctedSampleVariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    (w : Fin N → ℝ) (Z : Fin N → Ω → ℝ)
    (hD : totalWeight w ≠ 0)
    (hmask : ∀ (i : Fin N) (ω : Ω), w i * Z i ω = w i * X i.1 ω) :
    ∫ ω, correctedSampleVariance w (fun i ↦ Z i ω)
      (meanEstimatorVariance w (ProbabilityTheory.autocovariance X μ)) ∂μ =
      ProbabilityTheory.autocovariance X μ 0 := by
  have hint_s2 : Integrable (fun ω ↦ gappySampleVariance w (fun i ↦ Z i ω)) μ := by
    have hcongr : (fun ω ↦ gappySampleVariance w (fun i ↦ Z i ω)) =
        fun ω ↦ (totalWeight w ^ 2)⁻¹ *
          ∑ i : Fin N, ∑ j : Fin N, w i * w j * (X i.1 ω ^ 2 - X i.1 ω * X j.1 ω) := by
      ext ω
      rw [gappySampleVariance_eq_of_mul_eq w (fun i ↦ X i.1 ω) (fun i ↦ Z i ω)
        (fun i ↦ hmask i ω), gappySampleVariance_eq_double_sum w (fun i ↦ X i.1 ω) hD]
    rw [hcongr]
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (((hX.memLp i.1).integrable_sq).sub
        ((hX.memLp i.1).integrable_mul (hX.memLp j.1))).const_mul (w i * w j)
  simp_rw [correctedSampleVariance_def]
  rw [integral_add hint_s2 (integrable_const _),
    integral_gappySampleVariance_eq hX w Z hD hmask, integral_const, probReal_univ, one_smul,
    sub_add_cancel]

/-- For unit weights `w_i = 1` (`1 ≤ N`) and an uncorrelated covariance sequence (`γ_k = 0` for
`k ≠ 0`), the variance of the sample mean simplifies to `γ_0 / N`. -/
theorem meanEstimatorVariance_one_of_uncorrelated {N : ℕ} (hN : 1 ≤ N) {γ : ℤ → ℝ}
    (huncorr : ∀ k : ℤ, k ≠ 0 → γ k = 0) :
    meanEstimatorVariance (fun _ : Fin N ↦ (1 : ℝ)) γ = γ 0 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanEstimatorVariance_def, totalWeight_one]
  have hsum :
      (∑ i : Fin N, ∑ j : Fin N, (1 : ℝ) * 1 * γ ((j.1 : ℤ) - (i.1 : ℤ))) = (N : ℝ) * γ 0 := by
    have hinner : ∀ i : Fin N,
        (∑ j : Fin N, (1 : ℝ) * 1 * γ ((j.1 : ℤ) - (i.1 : ℤ))) = γ 0 := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
      · simp
      · have hne : (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := by
          intro hsub
          apply hji
          exact Fin.ext (by omega)
        simp [huncorr _ hne]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, div_eq_inv_mul]
  field_simp [hN0]

/-- **Reduction to Bessel's correction (Section 3.1, Footnote 2).** When `2 ≤ N`, all weights equal
`1`, and the process is uncorrelated (`γ_X(k) = 0` for `k ≠ 0`), we have
`σ_{\bar{z}}^2 = γ_X(0) / N` and Bessel's estimator
`\hat{s}^2 = (N - 1)^{-1} ∑_{i=0}^{N-1} (z_i - \bar{z})^2` satisfies the self-consistent
variance correction identity `\hat{s}^2 = s^2 + \hat{s}^2 / N`. -/
theorem classical_bessel_correction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : ℕ} (hN : 2 ≤ N)
    {X : ℤ → Ω → ℝ}
    (huncorr : ∀ k : ℤ, k ≠ 0 → ProbabilityTheory.autocovariance X μ k = 0)
    (z : Fin N → ℝ) :
    meanEstimatorVariance (fun _ : Fin N ↦ (1 : ℝ)) (ProbabilityTheory.autocovariance X μ) =
      ProbabilityTheory.autocovariance X μ 0 / (N : ℝ) ∧
    correctedSampleVariance (fun _ : Fin N ↦ (1 : ℝ)) z
        ((((N : ℝ) - 1)⁻¹ *
          ∑ i : Fin N, (z i - gappyMean (fun _ : Fin N ↦ (1 : ℝ)) z) ^ 2) / (N : ℝ)) =
      ((N : ℝ) - 1)⁻¹ *
        ∑ i : Fin N, (z i - gappyMean (fun _ : Fin N ↦ (1 : ℝ)) z) ^ 2 := by
  refine ⟨meanEstimatorVariance_one_of_uncorrelated (by omega) huncorr, ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  simp only [correctedSampleVariance_def, gappySampleVariance_def, totalWeight_one, one_mul]
  let S : ℝ := ∑ x : Fin N, (z x - gappyMean (fun _ : Fin N ↦ (1 : ℝ)) z) ^ 2
  change (N : ℝ)⁻¹ * S + (((N : ℝ) - 1)⁻¹ * S) / (N : ℝ) = ((N : ℝ) - 1)⁻¹ * S
  field_simp [hN0, hNm1]
  ring

/-- Unbiasedness of Bessel's classical `1 / (N - 1)` sample variance estimator for an uncorrelated
weakly stationary process with `2 ≤ N`. -/
theorem integral_bessel_sampleVariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 2 ≤ N)
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    (huncorr : ∀ k : ℤ, k ≠ 0 → ProbabilityTheory.autocovariance X μ k = 0) :
    ∫ ω, ((N : ℝ) - 1)⁻¹ *
        ∑ i : Fin N, (X i.1 ω - gappyMean (fun _ : Fin N ↦ (1 : ℝ)) (fun k ↦ X k.1 ω)) ^ 2 ∂μ =
      ProbabilityTheory.autocovariance X μ 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  let w : Fin N → ℝ := fun _ ↦ 1
  have hD : totalWeight w ≠ 0 := by
    rw [totalWeight_one]
    exact hN0
  have hrel : ∀ ω : Ω,
      ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, (X i.1 ω - gappyMean w (fun k ↦ X k.1 ω)) ^ 2 =
        ((N : ℝ) / ((N : ℝ) - 1)) * gappySampleVariance w (fun i ↦ X i.1 ω) := by
    intro ω
    rw [gappySampleVariance_def, totalWeight_one]
    dsimp only [w]
    simp only [one_mul]
    let S : ℝ :=
      ∑ x : Fin N, (X x.1 ω - gappyMean (fun _ : Fin N ↦ (1 : ℝ)) (fun i ↦ X i.1 ω)) ^ 2
    change ((N : ℝ) - 1)⁻¹ * S = ((N : ℝ) / ((N : ℝ) - 1)) * ((N : ℝ)⁻¹ * S)
    field_simp [hN0, hNm1]
  rw [funext hrel, integral_const_mul,
    integral_gappySampleVariance_eq hX w (fun i ω ↦ X i.1 ω) hD (fun _ _ ↦ rfl),
    meanEstimatorVariance_one_of_uncorrelated (by omega) huncorr]
  field_simp [hN0, hNm1]

end VarianceEstimator

/-! ### Spectral unbiasedness via linearity of the discrete Fourier transform -/

section SpectralUnbiasedness

/-- **Linearity of the discrete spectral density estimator (Sections 2.2–2.3, lines 443 and 501).**
For any lag window `[K₁, K₂]` and integrable covariance estimates `C k : Ω → ℝ`, the expectation of
`spectralDensityFromCov dt K₁ K₂ (fun k ↦ C k ω) j` equals `spectralDensityFromCov` applied to the
expected covariance sequence `k ↦ ∫ ω, C k ω ∂μ`. -/
theorem integral_spectralDensityFromCov_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (dt : ℝ) (K₁ K₂ : ℤ) (C : ℤ → Ω → ℝ) (j : ℤ)
    (hC : ∀ k ∈ Finset.Icc K₁ K₂, Integrable (C k) μ) :
    ∫ ω, spectralDensityFromCov dt K₁ K₂ (fun k ↦ C k ω) j ∂μ =
      spectralDensityFromCov dt K₁ K₂ (fun k ↦ ∫ ω, C k ω ∂μ) j := by
  let e : ℤ → ℂ := fun k ↦
    Complex.exp (-2 * ↑Real.pi * Complex.I * ((j * k : ℤ) : ℂ) / ((K₂ - K₁ + 1 : ℤ) : ℂ))
  have hint : ∀ k ∈ Finset.Icc K₁ K₂, Integrable (fun ω ↦ (C k ω : ℂ) * e k) μ :=
    fun k hk ↦ (hC k hk).ofReal.mul_const (e k)
  simp_rw [spectralDensityFromCov_def]
  change (∫ ω, (dt : ℂ) * ∑ k ∈ Finset.Icc K₁ K₂, (C k ω : ℂ) * e k ∂μ) =
    (dt : ℂ) * ∑ k ∈ Finset.Icc K₁ K₂, ((∫ ω, C k ω ∂μ : ℝ) : ℂ) * e k
  rw [integral_const_mul, integral_finsetSum _ hint]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const]
  congr 2
  exact integral_ofReal

/-- **Unbiasedness of the empirical power spectral density (Section 2.2, line 443).** Whenever the
empirical autocovariance estimator `C_k` is integrable and unbiased (`E[C_k] = γ_k`) on the lag
window `[-⌊K/2⌋, ⌊(K-1)/2⌋]`, the empirical PSD `S_j` has expectation equal to the discrete
Fourier transform of the true autocovariance sequence `γ` on that window. -/
theorem integral_gappyPSD_eq_true {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : ℕ} (dt : ℝ) (K : ℕ) (w : Fin N → ℝ) (Z : Fin N → Ω → ℝ)
    (γ : ℤ → ℝ) (j : ℤ)
    (hC : ∀ k ∈ Finset.Icc (-((K / 2 : ℕ) : ℤ)) (((K - 1) / 2 : ℕ) : ℤ),
      Integrable (fun ω ↦ gappyAutocovariance w (fun i ↦ Z i ω) k) μ)
    (hunbiased : ∀ k ∈ Finset.Icc (-((K / 2 : ℕ) : ℤ)) (((K - 1) / 2 : ℕ) : ℤ),
      ∫ ω, gappyAutocovariance w (fun i ↦ Z i ω) k ∂μ = γ k) :
    ∫ ω, gappyPSD dt K w (fun i ↦ Z i ω) j ∂μ =
      spectralDensityFromCov dt (-((K / 2 : ℕ) : ℤ)) (((K - 1) / 2 : ℕ) : ℤ) γ j := by
  simp_rw [gappyPSD_def]
  rw [integral_spectralDensityFromCov_eq dt _ _ _ j hC, spectralDensityFromCov_def,
    spectralDensityFromCov_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hunbiased k hk]

/-- **Unbiasedness of the empirical cross-power spectral density (Section 2.3, line 501).**
Whenever the empirical cross-covariance estimator `C_{xy,k}` is integrable and unbiased
(`E[C_{xy,k}] = γ_{xy,k}`) on `[K₁, K₂]`, the empirical cross-PSD `S_{xy,j}` has expectation equal
to the discrete Fourier transform of the true cross-covariance sequence `γ_{xy}` on `[K₁, K₂]`. -/
theorem integral_gappyCrossPSD_eq_true {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N_x N_y : ℕ} (dt : ℝ) (K₁ K₂ : ℤ)
    (w_x : Fin N_x → ℝ) (Z_x : Fin N_x → Ω → ℝ)
    (w_y : Fin N_y → ℝ) (Z_y : Fin N_y → Ω → ℝ)
    (γ_xy : ℤ → ℝ) (j : ℤ)
    (hC : ∀ k ∈ Finset.Icc K₁ K₂,
      Integrable (fun ω ↦ gappyCrossCovariance w_x (fun i ↦ Z_x i ω) w_y (fun i ↦ Z_y i ω) k) μ)
    (hunbiased : ∀ k ∈ Finset.Icc K₁ K₂,
      ∫ ω, gappyCrossCovariance w_x (fun i ↦ Z_x i ω) w_y (fun i ↦ Z_y i ω) k ∂μ = γ_xy k) :
    ∫ ω, gappyCrossPSD dt K₁ K₂ w_x (fun i ↦ Z_x i ω) w_y (fun i ↦ Z_y i ω) j ∂μ =
      spectralDensityFromCov dt K₁ K₂ γ_xy j := by
  simp_rw [gappyCrossPSD_def]
  rw [integral_spectralDensityFromCov_eq dt K₁ K₂ _ j hC,
    spectralDensityFromCov_def, spectralDensityFromCov_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hunbiased k hk]

end SpectralUnbiasedness

/-! ### Finite-memory consistency bound (Section 4.2) -/

section Consistency

private lemma card_fin_abs_sub_le (N : ℕ) (i : Fin N) (M : ℕ) :
    #(Finset.univ.filter fun j : Fin N ↦ |(j.1 : ℤ) - (i.1 : ℤ)| ≤ (M : ℤ)) ≤ 2 * M + 1 := by
  have hinj : Set.InjOn (fun j : Fin N ↦ (j.1 : ℤ))
      (Finset.univ.filter fun j : Fin N ↦ |(j.1 : ℤ) - (i.1 : ℤ)| ≤ (M : ℤ)) :=
    fun j₁ _ j₂ _ h ↦ Fin.ext (Int.ofNat.inj h)
  have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ |(j.1 : ℤ) - (i.1 : ℤ)| ≤ (M : ℤ)),
      (j.1 : ℤ) ∈ Finset.Icc ((i.1 : ℤ) - (M : ℤ)) ((i.1 : ℤ) + (M : ℤ)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_le] at hj
    simp only [Finset.mem_Icc]
    omega
  calc #(Finset.univ.filter fun j : Fin N ↦ |(j.1 : ℤ) - (i.1 : ℤ)| ≤ (M : ℤ))
      ≤ #(Finset.Icc ((i.1 : ℤ) - (M : ℤ)) ((i.1 : ℤ) + (M : ℤ))) :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (((i.1 : ℤ) + (M : ℤ)) + 1 - ((i.1 : ℤ) - (M : ℤ))).toNat := Int.card_Icc _ _
    _ = 2 * M + 1 := by omega

/-- **Finite-memory variance decay bound for `meanEstimatorVariance` (Section 4.2,
lines 951–961).** For binary weights `w_i ∈ {0, 1}` with `D = totalWeight w > 0` and any
autocovariance sequence satisfying `|γ(m)| ≤ γ(0)` and finite memory `γ(m) = 0` for `|m| > M`,
`meanEstimatorVariance w γ ≤ ((2 M + 1) γ(0)) / D`. -/
theorem meanEstimatorVariance_le_of_finite_memory {N : ℕ} {w : Fin N → ℝ}
    (hw : IsBinaryWeights w) (hD : 0 < totalWeight w) {γ : ℤ → ℝ} {M : ℕ}
    (hmem : ∀ m : ℤ, (M : ℤ) < |m| → γ m = 0)
    (hbound : ∀ m : ℤ, |γ m| ≤ γ 0) :
    meanEstimatorVariance w γ ≤ ((2 * (M : ℝ) + 1) * γ 0) / totalWeight w := by
  have hγ0 : 0 ≤ γ 0 := (abs_nonneg (γ 0)).trans (hbound 0)
  rw [meanEstimatorVariance_def]
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) ≤
        w i * ((2 * (M : ℝ) + 1) * γ 0) := by
    intro i
    have hfactor :
        (∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) =
          w i * ∑ j : Fin N, w j * γ ((j.1 : ℤ) - (i.1 : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg i)
    have hterm : ∀ j : Fin N,
        w j * γ ((j.1 : ℤ) - (i.1 : ℤ)) ≤
          if |(j.1 : ℤ) - (i.1 : ℤ)| ≤ (M : ℤ) then γ 0 else 0 := by
      intro j
      split_ifs with hle
      · calc w j * γ ((j.1 : ℤ) - (i.1 : ℤ))
            ≤ w j * γ 0 :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound _)) (hw.nonneg j)
          _ ≤ 1 * γ 0 := mul_le_mul_of_nonneg_right (hw.le_one j) hγ0
          _ = γ 0 := one_mul _
      · have hgt : (M : ℤ) < |(j.1 : ℤ) - (i.1 : ℤ)| := not_le.mp hle
        simp [hmem _ hgt]
    calc (∑ j : Fin N, w j * γ ((j.1 : ℤ) - (i.1 : ℤ)))
        ≤ ∑ j : Fin N, if |(j.1 : ℤ) - (i.1 : ℤ)| ≤ (M : ℤ) then γ 0 else 0 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (#(Finset.univ.filter fun j : Fin N ↦ |(j.1 : ℤ) - (i.1 : ℤ)| ≤ (M : ℤ)) : ℝ) * γ 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * M + 1 : ℕ) : ℝ) * γ 0 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_fin_abs_sub_le N i M)) hγ0
      _ = (2 * (M : ℝ) + 1) * γ 0 := by push_cast; ring
  have hsum_le :
      (∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) ≤
        totalWeight w * ((2 * (M : ℝ) + 1) * γ 0) := by
    calc (∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ)))
        ≤ ∑ i : Fin N, w i * ((2 * (M : ℝ) + 1) * γ 0) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = totalWeight w * ((2 * (M : ℝ) + 1) * γ 0) := by
          rw [← Finset.sum_mul, ← totalWeight_def]
  have hinv_nonneg : 0 ≤ (totalWeight w ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  calc (totalWeight w ^ 2)⁻¹ *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))
      ≤ (totalWeight w ^ 2)⁻¹ * (totalWeight w * ((2 * (M : ℝ) + 1) * γ 0)) :=
        mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
    _ = ((2 * (M : ℝ) + 1) * γ 0) / totalWeight w := by
        field_simp [hD.ne']

/-- **Finite-memory consistency bound for the gappy sample mean (Section 4.2, lines 951–961).**
For a weakly stationary process `X` with finite memory `γ_X(m) = 0` for `|m| > M` and binary
weights `w_i ∈ {0, 1}` with `D = totalWeight w > 0`,
`Var(\bar{z}) ≤ ((2 M + 1) γ_X(0)) / D`, so `Var(\bar{z}) → 0` as `D → ∞`. -/
theorem variance_gappyMean_le_of_finite_memory {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    {w : Fin N → ℝ} (hw : IsBinaryWeights w) (hD : 0 < totalWeight w)
    (Z : Fin N → Ω → ℝ)
    (hmask : ∀ (i : Fin N) (ω : Ω), w i * Z i ω = w i * X i.1 ω)
    {M : ℕ} (hmem : ∀ m : ℤ, (M : ℤ) < |m| → ProbabilityTheory.autocovariance X μ m = 0) :
    Var[fun ω ↦ gappyMean w (fun i ↦ Z i ω); μ] ≤
      ((2 * (M : ℝ) + 1) * ProbabilityTheory.autocovariance X μ 0) / totalWeight w := by
  rw [variance_gappyMean_eq hX w Z hmask]
  exact meanEstimatorVariance_le_of_finite_memory hw hD hmem hX.abs_autocovariance_le

end Consistency

/-! ### Non-vacuity check on a nontrivial weakly stationary process -/

section NonVacuity

/-- Non-vacuity witness: instantiating `integral_gappyMean_eq` and
`integral_correctedSampleVariance_eq` on the nontrivial weakly stationary process from
`ProbabilityTheory.exists_nontrivial_isWeaklyStationary_pos_autocovariance` with binary mask
`![1, 0, 1]` and an arbitrary faulty value `42` at the missing sample `i = 1`. -/
theorem nonvacuity_unbiased_gappyMean_and_variance :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ)
      (Z : Fin 3 → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        ProbabilityTheory.IsWeaklyStationary X μ ∧
        IsBinaryWeights (![1, 0, 1] : Fin 3 → ℝ) ∧
        totalWeight (![1, 0, 1] : Fin 3 → ℝ) = 2 ∧
        (∀ (i : Fin 3) (ω : Ω), (![1, 0, 1] : Fin 3 → ℝ) i * Z i ω =
          (![1, 0, 1] : Fin 3 → ℝ) i * X i.1 ω) ∧
        (∫ ω, gappyMean (![1, 0, 1] : Fin 3 → ℝ) (fun i ↦ Z i ω) ∂μ = ∫ ω, X 0 ω ∂μ) ∧
        (∫ ω, correctedSampleVariance (![1, 0, 1] : Fin 3 → ℝ) (fun i ↦ Z i ω)
          (meanEstimatorVariance (![1, 0, 1] : Fin 3 → ℝ)
            (ProbabilityTheory.autocovariance X μ)) ∂μ = 1) := by
  rcases ProbabilityTheory.exists_nontrivial_isWeaklyStationary_pos_autocovariance with
    ⟨Ω, mΩ, μ, X, hNontriv, hProb, hStat, hγ0, _⟩
  let w : Fin 3 → ℝ := ![1, 0, 1]
  let Z : Fin 3 → Ω → ℝ := fun i ω ↦ if i = 1 then 42 else X i.1 ω
  have hw_bin : IsBinaryWeights w := by
    rw [isBinaryWeights_iff]
    intro i
    fin_cases i <;> simp [w]
  have hw_tot : totalWeight w = 2 := by
    simp [totalWeight_def, Fin.sum_univ_three, w]
    norm_num
  have hD : totalWeight w ≠ 0 := by
    rw [hw_tot]
    norm_num
  have hmask : ∀ (i : Fin 3) (ω : Ω), w i * Z i ω = w i * X i.1 ω := by
    intro i ω
    fin_cases i <;> simp [w, Z]
  refine ⟨Ω, mΩ, μ, X, Z, hNontriv, hProb, hStat, hw_bin, hw_tot, hmask,
    integral_gappyMean_eq hStat w Z hD hmask, ?_⟩
  rw [integral_correctedSampleVariance_eq hStat w Z hD hmask, hγ0]

end NonVacuity

end Papers.arxiv_2304_13997
