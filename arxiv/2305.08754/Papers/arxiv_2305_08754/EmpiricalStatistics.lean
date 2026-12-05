module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2305_08754.ControlledFunctions
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Empirical Statistics and Basis-Aligned Deviation Vanishing for AMP

This module formalizes deterministic and random empirical statistics, canonical bridges to
`ProbabilityTheory.variance` and `TauCeti.Probability.empiricalMeasureOfFintype`, and basis-aligned
deviation vanishing lemmas from Section I, Section II.A, Section IV, and Appendix H of Dang Qua
Nguyen and Taejoon Kim, *"On the Stability of Approximate Message Passing with Independent
Measurement Ensembles"* (`arXiv:2305.08754v4`), proved under standard Lean axioms.

## Main declarations

* `vecInner`, `vecMean`, `vecSecondMoment`, `vecVariance`: normalized inner product
  $\langle \mathbf{u}, \mathbf{v} \rangle$ and deterministic empirical sample moments.
* `measureMean`, `measureSecondMoment`, `measureVariance`, `measureVariance_eq_variance`: first
  moment, second moment, and variance of a real measure with exact identification with
  `ProbabilityTheory.variance id μ`.
* `empiricalDist`, `empiricalDist_eq_empiricalMeasureOfFintype`, `integral_empiricalDist`,
  `empiricalLaw`, `empiricalLaw_eq_of_hasLaw`, `integral_empiricalLaw_eq_integral_empiricalDist`:
  deterministic empirical distribution $\widehat{\mathbf{v}}$, canonical bridge to
  `TauCeti.Probability.empiricalMeasureOfFintype`, and empirical law of a random vector.
* `linCombVec`, `tendsto_vecMean_linCombVec_zero`, `tendsto_vecSecondMoment_linCombVec_zero`,
  `tendsto_vecVariance_linCombVec_zero`, `tendsto_empiricalDist_dirac_zero_of_vecSecondMoment`:
  empirical moment and weak-convergence vanishing of
  $\mathbf{M}_t \overrightarrow{\mathbf{o}}_t(1)$.
* `integrable_rpow_of_tendsto_empiricalDist_lp`,
  `tendsto_avg_gaussianReal_of_tendsto_empiricalDist_lp`:
  $L^q$ moment integrability and Gaussian-convolution empirical-average convergence from weak
  convergence `empiricalDist (w N) ⇒ μ_W` under uniform $\ell^q$ moment bounds.

## Source correspondence

* Section I (`Intro.tex` line 14) and Section II.A (`Prem.tex` lines 15–43) ↔ `vecInner`,
  `vecMean`, `vecSecondMoment`, `vecVariance`, `measureMean`, `measureSecondMoment`,
  `measureVariance`, `measureVariance_eq_variance`, `empiricalDist`,
  `empiricalDist_eq_empiricalMeasureOfFintype`, `integral_empiricalDist`,
  `measureMean_empiricalDist`, `measureSecondMoment_empiricalDist`, `measureVariance_empiricalDist`,
  `empiricalLaw`, `empiricalLaw_eq_of_hasLaw`, `integral_empiricalLaw_eq_integral_empiricalDist`,
  `measureMean_empiricalLaw`, `measureSecondMoment_empiricalLaw`.
* Section IV (`Proof2Steps.tex` lines 132–133) and Appendix H (`Appendix.tex` lines 103–126 and
  334–337, eqs. `\label{eq:3.3a}`–`\label{eq:3.3b}`) ↔ `linCombVec`, `abs_vecMean_linCombVec_le`,
  `vecSecondMoment_linCombVec_le`, `vecVariance_linCombVec_le`, `tendsto_vecMean_linCombVec_zero`,
  `tendsto_vecSecondMoment_linCombVec_zero`, `tendsto_vecVariance_linCombVec_zero`,
  `tendsto_empiricalDist_dirac_zero_of_vecSecondMoment`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

/-! ### Part A: Deterministic Empirical Statistics -/

/-- The normalized inner product $\langle \mathbf{u}, \mathbf{v} \rangle =
\frac{1}{n} \sum_{i=1}^n u_i v_i$ on `Fin n → ℝ`. -/
noncomputable def vecInner {n : ℕ} (u v : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, u i * v i

/-- Defining formula for `vecInner`. -/
theorem vecInner_def {n : ℕ} (u v : Fin n → ℝ) :
    vecInner u v = (n : ℝ)⁻¹ * ∑ i : Fin n, u i * v i := rfl

/-- The normalized inner product with `0` on the left is `0`. -/
@[simp, grind =]
theorem vecInner_zero_left {n : ℕ} (v : Fin n → ℝ) : vecInner 0 v = 0 := by simp [vecInner]

/-- The normalized inner product with `0` on the right is `0`. -/
@[simp, grind =]
theorem vecInner_zero_right {n : ℕ} (u : Fin n → ℝ) : vecInner u 0 = 0 := by simp [vecInner]

/-- The normalized inner product `vecInner` is symmetric. -/
theorem vecInner_comm {n : ℕ} (u v : Fin n → ℝ) : vecInner u v = vecInner v u := by
  simp only [vecInner, mul_comm (u _)]

/-- Linearity of `vecInner` in the left argument under addition. -/
theorem vecInner_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℝ) :
    vecInner (u₁ + u₂) v = vecInner u₁ v + vecInner u₂ v := by
  simp only [vecInner, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Linearity of `vecInner` in the right argument under addition. -/
theorem vecInner_add_right {n : ℕ} (u v₁ v₂ : Fin n → ℝ) :
    vecInner u (v₁ + v₂) = vecInner u v₁ + vecInner u v₂ := by
  simp only [vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `vecInner` in the left argument under subtraction. -/
theorem vecInner_sub_left {n : ℕ} (u₁ u₂ v : Fin n → ℝ) :
    vecInner (u₁ - u₂) v = vecInner u₁ v - vecInner u₂ v := by
  simp only [vecInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Linearity of `vecInner` in the right argument under subtraction. -/
theorem vecInner_sub_right {n : ℕ} (u v₁ v₂ : Fin n → ℝ) :
    vecInner u (v₁ - v₂) = vecInner u v₁ - vecInner u v₂ := by
  simp only [vecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication in the left argument of `vecInner`. -/
theorem vecInner_smul_left {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    vecInner (c • u) v = c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- Scalar multiplication in the right argument of `vecInner`. -/
theorem vecInner_smul_right {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    vecInner u (c • v) = c * vecInner u v := by
  rw [vecInner_comm, vecInner_smul_left, vecInner_comm]

/-- Finite-sum linearity in the left argument of `vecInner`. -/
theorem vecInner_sum_left {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin n → ℝ)
    (v : Fin n → ℝ) :
    vecInner (fun i ↦ ∑ r ∈ s, f r i) v = ∑ r ∈ s, vecInner (f r) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecInner]
  | @insert a s ha ih =>
    have hrew : (fun i ↦ ∑ r ∈ insert a s, f r i) = f a + fun i ↦ ∑ r ∈ s, f r i := by
      ext i; exact Finset.sum_insert ha
    rw [hrew, vecInner_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum linearity in the right argument of `vecInner`. -/
theorem vecInner_sum_right {ι : Type*} {n : ℕ} (u : Fin n → ℝ) (s : Finset ι)
    (f : ι → Fin n → ℝ) :
    vecInner u (fun i ↦ ∑ r ∈ s, f r i) = ∑ r ∈ s, vecInner u (f r) := by
  rw [vecInner_comm, vecInner_sum_left]
  exact Finset.sum_congr rfl fun r _ ↦ vecInner_comm _ _

/-- The self inner product `vecInner u u` equals `n⁻¹ * (vecL2Norm u) ^ 2`. -/
theorem vecInner_self_eq_inv_mul_sq_vecL2Norm {n : ℕ} (u : Fin n → ℝ) :
    vecInner u u = (n : ℝ)⁻¹ * (vecL2Norm u) ^ 2 := by
  rw [vecInner, sq_vecL2Norm]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ (sq (u i)).symm)

/-- Expressing `vecInner u v` via the `EuclideanSpace ℝ (Fin n)` inner product. -/
theorem vecInner_eq_inv_mul_inner_toLp {n : ℕ} (u v : Fin n → ℝ) :
    vecInner u v = (n : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
      (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  simp only [vecInner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    mul_comm (v _)]

/-- The self inner product `vecInner u u` is nonnegative. -/
@[simp]
theorem vecInner_self_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecInner u u := by
  rw [vecInner_self_eq_inv_mul_sq_vecL2Norm]; positivity

/-- Cauchy–Schwarz inequality: $\langle \mathbf{u}, \mathbf{v} \rangle^2 \le
\langle \mathbf{u}, \mathbf{u} \rangle \langle \mathbf{v}, \mathbf{v} \rangle$. -/
theorem sq_vecInner_le_mul_vecInner_self {n : ℕ} (u v : Fin n → ℝ) :
    (vecInner u v) ^ 2 ≤ vecInner u u * vecInner v v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) u v
  calc
    (vecInner u v) ^ 2 = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, u i * v i) ^ 2 := by rw [vecInner, mul_pow]
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((∑ i : Fin n, (u i) ^ 2) * ∑ i : Fin n, (v i) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = vecInner u u * vecInner v v := by simp only [vecInner, ← sq]; ring

/-- Empirical sample mean $\langle \mathbf{v} \rangle = \frac{1}{n} \sum_{i=1}^n v_i$. -/
noncomputable def vecMean {n : ℕ} (v : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, v i

/-- Defining formula for `vecMean`. -/
theorem vecMean_def {n : ℕ} (v : Fin n → ℝ) : vecMean v = (n : ℝ)⁻¹ * ∑ i : Fin n, v i := rfl

/-- Empirical sample second moment $\langle \mathbf{v}^2 \rangle =
\frac{1}{n} \sum_{i=1}^n v_i^2$. -/
noncomputable def vecSecondMoment {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2

/-- Defining formula for `vecSecondMoment`. -/
theorem vecSecondMoment_def {n : ℕ} (v : Fin n → ℝ) :
    vecSecondMoment v = (n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2 := rfl

/-- Empirical sample variance $\langle \mathbf{v} \rangle_2 =
\frac{1}{n} \sum_{i=1}^n (v_i - \langle \mathbf{v} \rangle)^2$. -/
noncomputable def vecVariance {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (v i - vecMean v) ^ 2

/-- Defining formula for `vecVariance`. -/
theorem vecVariance_def {n : ℕ} (v : Fin n → ℝ) :
    vecVariance v = (n : ℝ)⁻¹ * ∑ i : Fin n, (v i - vecMean v) ^ 2 := rfl

/-- The empirical sample second moment `vecSecondMoment v` coincides with `vecInner v v`. -/
@[simp, grind =]
theorem vecSecondMoment_eq_vecInner_self {n : ℕ} (v : Fin n → ℝ) :
    vecSecondMoment v = vecInner v v := by simp only [vecSecondMoment, vecInner, sq]

/-- The empirical sample second moment equals `n⁻¹ * (vecL2Norm v) ^ 2`. -/
theorem vecSecondMoment_eq_inv_mul_sq_vecL2Norm {n : ℕ} (v : Fin n → ℝ) :
    vecSecondMoment v = (n : ℝ)⁻¹ * (vecL2Norm v) ^ 2 := by
  rw [vecSecondMoment_eq_vecInner_self, vecInner_self_eq_inv_mul_sq_vecL2Norm]

/-- The empirical sample second moment is nonnegative. -/
theorem vecSecondMoment_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecSecondMoment v := by
  rw [vecSecondMoment_eq_vecInner_self]; exact vecInner_self_nonneg v

/-- The empirical sample variance is nonnegative. -/
@[simp]
theorem vecVariance_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecVariance v :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i - vecMean v))

/-- For `0 < n`, $\langle \mathbf{v} \rangle_2 = \langle \mathbf{v}^2 \rangle -
\langle \mathbf{v} \rangle^2$. -/
theorem vecVariance_eq_vecSecondMoment_sub_sq_vecMean {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    vecVariance v = vecSecondMoment v - (vecMean v) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ i : Fin n, (v i - vecMean v) ^ 2 =
      (∑ i : Fin n, (v i) ^ 2) - 2 * vecMean v * (∑ i : Fin n, v i) +
        (n : ℝ) * (vecMean v) ^ 2 := by
    calc
      ∑ i : Fin n, (v i - vecMean v) ^ 2
        = ∑ i : Fin n, (((v i) ^ 2 - 2 * vecMean v * v i) + (vecMean v) ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin n, (v i) ^ 2) - (∑ i : Fin n, 2 * vecMean v * v i) +
            ∑ _i : Fin n, (vecMean v) ^ 2 := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : Fin n, (v i) ^ 2) - 2 * vecMean v * (∑ i : Fin n, v i) +
            (n : ℝ) * (vecMean v) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
  rw [vecVariance, hsum, vecSecondMoment, vecMean]; field_simp [hn']; ring

/-- $\langle \mathbf{v} \rangle^2 \le \langle \mathbf{v}^2 \rangle$. -/
theorem sq_vecMean_le_vecSecondMoment {n : ℕ} (v : Fin n → ℝ) :
    (vecMean v) ^ 2 ≤ vecSecondMoment v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vecMean, vecSecondMoment]
  · linarith [vecVariance_nonneg v, vecVariance_eq_vecSecondMoment_sub_sq_vecMean hn v]

/-- $|\langle \mathbf{v} \rangle| \le \frac{1}{n} \sum_{i=1}^n |v_i|$. -/
theorem abs_vecMean_le_avg_abs {n : ℕ} (v : Fin n → ℝ) :
    |vecMean v| ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |v i| := by
  rw [vecMean, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- $\langle \mathbf{v} \rangle_2 \le \langle \mathbf{v}^2 \rangle$. -/
theorem vecVariance_le_vecSecondMoment {n : ℕ} (v : Fin n → ℝ) :
    vecVariance v ≤ vecSecondMoment v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vecVariance, vecSecondMoment]
  · rw [vecVariance_eq_vecSecondMoment_sub_sq_vecMean hn]; linarith [sq_nonneg (vecMean v)]

/-- Homogeneity of `vecMean` under scalar multiplication. -/
theorem vecMean_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : vecMean (c • v) = c * vecMean v := by
  simp only [vecMean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Quadratic homogeneity of `vecSecondMoment` under scalar multiplication. -/
theorem vecSecondMoment_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    vecSecondMoment (c • v) = c ^ 2 * vecSecondMoment v := by
  simp only [vecSecondMoment, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring

/-- Quadratic homogeneity of `vecVariance` under scalar multiplication. -/
theorem vecVariance_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    vecVariance (c • v) = c ^ 2 * vecVariance v := by
  simp only [vecVariance, Pi.smul_apply, smul_eq_mul, vecMean_smul]
  have h : ∑ i : Fin n, (c * v i - c * vecMean v) ^ 2 =
      c ^ 2 * ∑ i : Fin n, (v i - vecMean v) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h]; ring

/-- The first moment $\langle \mu \rangle = \int_{\mathbb{R}} x\,\mu(dx)$ of a real measure. -/
noncomputable def measureMean (μ : Measure ℝ) : ℝ := ∫ x : ℝ, x ∂μ

/-- Defining formula for `measureMean`. -/
theorem measureMean_def (μ : Measure ℝ) : measureMean μ = ∫ x : ℝ, x ∂μ := rfl

/-- The second moment $\langle \mu^2 \rangle = \int_{\mathbb{R}} x^2\,\mu(dx)$ of a real
measure. -/
noncomputable def measureSecondMoment (μ : Measure ℝ) : ℝ := ∫ x : ℝ, x ^ 2 ∂μ

/-- Defining formula for `measureSecondMoment`. -/
theorem measureSecondMoment_def (μ : Measure ℝ) : measureSecondMoment μ = ∫ x : ℝ, x ^ 2 ∂μ := rfl

/-- The variance $\langle \mu \rangle_2 = \int_{\mathbb{R}} (x - \langle \mu \rangle)^2\,\mu(dx)$
of a real measure. -/
noncomputable def measureVariance (μ : Measure ℝ) : ℝ := ∫ x : ℝ, (x - measureMean μ) ^ 2 ∂μ

/-- Defining formula for `measureVariance`. -/
theorem measureVariance_def (μ : Measure ℝ) :
    measureVariance μ = ∫ x : ℝ, (x - measureMean μ) ^ 2 ∂μ := rfl

/-- Exact identification of `measureVariance μ` with `ProbabilityTheory.variance id μ`. -/
theorem measureVariance_eq_variance (μ : Measure ℝ) :
    measureVariance μ = ProbabilityTheory.variance id μ :=
  (ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable).symm

/-- The first moment of `gaussianReal m v` is `m`. -/
@[simp, grind =]
theorem measureMean_gaussianReal (m : ℝ) (v : ℝ≥0) :
    measureMean (gaussianReal m v) = m := integral_id_gaussianReal

/-- The second moment of `gaussianReal m v` is `v + m ^ 2`. -/
@[simp, grind =]
theorem measureSecondMoment_gaussianReal (m : ℝ) (v : ℝ≥0) :
    measureSecondMoment (gaussianReal m v) = (v : ℝ) + m ^ 2 :=
  TauCeti.Probability.integral_sq_gaussianReal m v

/-- The second moment of a centered Gaussian `gaussianReal 0 v` is `v`. -/
@[grind =]
theorem measureSecondMoment_gaussianReal_zero (v : ℝ≥0) :
    measureSecondMoment (gaussianReal 0 v) = (v : ℝ) := by simp [measureSecondMoment_gaussianReal]

/-- The variance of `gaussianReal m v` is `v`. -/
@[simp, grind =]
theorem measureVariance_gaussianReal (m : ℝ) (v : ℝ≥0) :
    measureVariance (gaussianReal m v) = (v : ℝ) := by
  simpa [measureVariance, measureMean_gaussianReal] using
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v 1

/-- The empirical distribution $\widehat{\mathbf{v}} = \frac{1}{n} \sum_{i=1}^n \delta_{\{v_i\}}$
of a deterministic vector `v : Fin n → ℝ`. -/
noncomputable def empiricalDist {n : ℕ} (v : Fin n → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (v i)

/-- Defining formula for `empiricalDist`. -/
theorem empiricalDist_def {n : ℕ} (v : Fin n → ℝ) :
    empiricalDist v = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (v i) := rfl

/-- Canonical identification of `empiricalDist v` with
`(TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ)` when `n ≠ 0`. -/
theorem empiricalDist_eq_empiricalMeasureOfFintype {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    empiricalDist v = (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
    ← Finset.smul_sum, empiricalDist]

/-- When `n ≠ 0`, `empiricalDist v` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureEmpiricalDist {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    IsProbabilityMeasure (empiricalDist v) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp [empiricalDist, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)]

/-- Integration against $\widehat{\mathbf{v}}$ computes $\frac{1}{n} \sum_{i=1}^n f(v_i)$. -/
theorem integral_empiricalDist {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ x : ℝ, f x ∂(empiricalDist v) = (n : ℝ)⁻¹ * ∑ i : Fin n, f (v i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htoReal : ((n : ℝ≥0∞)⁻¹).toReal = (n : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
  rw [empiricalDist, integral_smul_measure, htoReal, smul_eq_mul,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
  exact congrArg ((n : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun i _ ↦ integral_dirac' f (v i) hf.stronglyMeasurable)

/-- $\langle \widehat{\mathbf{v}} \rangle = \langle \mathbf{v} \rangle$ for `0 < n`. -/
@[simp, grind =]
theorem measureMean_empiricalDist {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    measureMean (empiricalDist v) = vecMean v := integral_empiricalDist hn v measurable_id

/-- $\langle \widehat{\mathbf{v}}^2 \rangle = \langle \mathbf{v}^2 \rangle$ for `0 < n`. -/
@[simp, grind =]
theorem measureSecondMoment_empiricalDist {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    measureSecondMoment (empiricalDist v) = vecSecondMoment v :=
  integral_empiricalDist hn v (measurable_id.pow_const 2)

/-- $\langle \widehat{\mathbf{v}} \rangle_2 = \langle \mathbf{v} \rangle_2$ for `0 < n`. -/
@[simp, grind =]
theorem measureVariance_empiricalDist {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    measureVariance (empiricalDist v) = vecVariance v := by
  rw [measureVariance, measureMean_empiricalDist hn]
  exact integral_empiricalDist hn v ((measurable_id.sub measurable_const).pow_const 2)

/-! ### Part B: Empirical Law of a Random Vector and Basis-Aligned Deviation Vanishing -/

/-- The empirical law $\widehat{\mathbf{v}} = \frac{1}{n} \sum_{i=1}^n P \circ v_i^{-1}$ of a
random vector `v : Ω → Fin n → ℝ` under `P`. -/
noncomputable def empiricalLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, P.map (fun ω ↦ v ω i)

/-- Defining formula for `empiricalLaw`. -/
theorem empiricalLaw_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) :
    empiricalLaw P v = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, P.map (fun ω ↦ v ω i) := rfl

/-- When `P` is a probability measure, `0 < n`, and each coordinate of `v` is a.e. measurable,
`empiricalLaw P v` is a probability measure. -/
theorem isProbabilityMeasure_empiricalLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {v : Ω → Fin n → ℝ}
    (hv : ∀ i : Fin n, AEMeasurable (fun ω ↦ v ω i) P) :
    IsProbabilityMeasure (empiricalLaw P v) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmap : ∀ i : Fin n, (P.map (fun ω ↦ v ω i)) Set.univ = 1 := fun i ↦ by
      rw [Measure.map_apply_of_aemeasurable (hv i) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    simp [empiricalLaw, hmap, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)]

/-- If each coordinate $v_i$ has law $\mu_i$ under `P`, then $\widehat{\mathbf{v}} =
\frac{1}{n} \sum_{i=1}^n \mu_i$. -/
theorem empiricalLaw_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) (μ : Fin n → Measure ℝ)
    (h : ∀ i : Fin n, HasLaw (fun ω ↦ v ω i) (μ i) P) :
    empiricalLaw P v = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, μ i := by simp only [empiricalLaw, (h _).map_eq]

/-- For measurable `f : ℝ → ℝ` integrable along each $v_i$, $\widehat{\mathbf{v}} f =
\mathbb{E}[\widehat{\mathbf{v}(\omega)} f]$. -/
theorem integral_empiricalLaw_eq_integral_empiricalDist {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) (P : Measure Ω) {v : Ω → Fin n → ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hint : ∀ i : Fin n, Integrable (fun ω ↦ f (v ω i)) P)
    (hv : ∀ i : Fin n, AEMeasurable (fun ω ↦ v ω i) P) :
    ∫ x : ℝ, f x ∂(empiricalLaw P v) = ∫ ω : Ω, (∫ x : ℝ, f x ∂(empiricalDist (v ω))) ∂P := by
  have hint_map : ∀ i : Fin n, Integrable f (P.map (fun ω ↦ v ω i)) := fun i ↦
    (integrable_map_measure hf.aestronglyMeasurable (hv i)).mpr (hint i)
  rw [empiricalLaw, integral_smul_measure, integral_finsetSum_measure fun i _ ↦ hint_map i]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_empiricalDist hn _ hf]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  exact congrArg ((n : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun i _ ↦ integral_map (hv i) hf.aestronglyMeasurable)

/-- If $v_i \sim \mu_i$ with integrable identity, then $\langle \widehat{\mathbf{v}} \rangle =
\frac{1}{n} \sum_{i=1}^n \langle \mu_i \rangle$. -/
theorem measureMean_empiricalLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) (μ : Fin n → Measure ℝ)
    (h : ∀ i : Fin n, HasLaw (fun ω ↦ v ω i) (μ i) P)
    (hint : ∀ i : Fin n, Integrable (fun x : ℝ ↦ x) (μ i)) :
    measureMean (empiricalLaw P v) = (n : ℝ)⁻¹ * ∑ i : Fin n, measureMean (μ i) := by
  rw [empiricalLaw_eq_of_hasLaw P v μ h, measureMean, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ hint i]
  simp [measureMean]

/-- If $v_i \sim \mu_i$ with finite second moment, then $\langle \widehat{\mathbf{v}}^2 \rangle =
\frac{1}{n} \sum_{i=1}^n \langle \mu_i^2 \rangle$. -/
theorem measureSecondMoment_empiricalLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) (μ : Fin n → Measure ℝ)
    (h : ∀ i : Fin n, HasLaw (fun ω ↦ v ω i) (μ i) P)
    (hint : ∀ i : Fin n, Integrable (fun x : ℝ ↦ x ^ 2) (μ i)) :
    measureSecondMoment (empiricalLaw P v) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, measureSecondMoment (μ i) := by
  rw [empiricalLaw_eq_of_hasLaw P v μ h, measureSecondMoment, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ hint i]
  simp [measureSecondMoment]

/-- The linear combination vector $(\mathbf{M}_t \overrightarrow{\mathbf{o}}_t)_i =
\sum_{j=0}^{t-1} o_j m_i^j$. -/
def linCombVec {n t : ℕ} (o : Fin t → ℝ) (m : Fin t → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j : Fin t, o j * m j i

/-- Defining formula for `linCombVec`. -/
theorem linCombVec_def {n t : ℕ} (o : Fin t → ℝ) (m : Fin t → Fin n → ℝ) :
    linCombVec o m = fun i ↦ ∑ j : Fin t, o j * m j i := rfl

/-- Coordinate evaluation of `linCombVec`. -/
@[simp, grind =]
theorem linCombVec_apply {n t : ℕ} (o : Fin t → ℝ) (m : Fin t → Fin n → ℝ)
    (i : Fin n) : linCombVec o m i = ∑ j : Fin t, o j * m j i := rfl

/-- The empirical mean of `linCombVec o m` is the linear combination of the column means. -/
theorem vecMean_linCombVec {n t : ℕ} (o : Fin t → ℝ) (m : Fin t → Fin n → ℝ) :
    vecMean (linCombVec o m) = ∑ j : Fin t, o j * vecMean (m j) := by
  simp only [vecMean, linCombVec]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]; ring

/-- $|\langle \mathbf{M}_t \overrightarrow{\mathbf{o}}_t \rangle| \le
\sum_{j=0}^{t-1} |o_j| \frac{1}{n} \sum_{i=1}^n |m_i^j|$. -/
theorem abs_vecMean_linCombVec_le {n t : ℕ} (o : Fin t → ℝ) (m : Fin t → Fin n → ℝ) :
    |vecMean (linCombVec o m)| ≤
      ∑ j : Fin t, |o j| * ((n : ℝ)⁻¹ * ∑ i : Fin n, |m j i|) := by
  rw [vecMean_linCombVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_vecMean_le_avg_abs (m j)) (abs_nonneg (o j))

/-- Cauchy–Schwarz bound $\langle (\mathbf{M}_t \overrightarrow{\mathbf{o}}_t)^2 \rangle \le
t \sum_{j=0}^{t-1} o_j^2 \langle \mathbf{m}^j, \mathbf{m}^j \rangle$. -/
theorem vecSecondMoment_linCombVec_le {n t : ℕ} (o : Fin t → ℝ) (m : Fin t → Fin n → ℝ) :
    vecSecondMoment (linCombVec o m) ≤
      (t : ℝ) * ∑ j : Fin t, (o j) ^ 2 * vecInner (m j) (m j) := by
  have hpoint : ∀ i : Fin n,
      (∑ j : Fin t, o j * m j i) ^ 2 ≤ (t : ℝ) * ∑ j : Fin t, (o j) ^ 2 * (m j i) ^ 2 := fun i ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (fun _ : Fin t ↦ (1 : ℝ)) (fun j : Fin t ↦ o j * m j i)
    simpa [mul_pow] using hcs
  calc
    vecSecondMoment (linCombVec o m)
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((t : ℝ) * ∑ j : Fin t, (o j) ^ 2 * (m j i) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpoint i)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (t : ℝ) * ∑ j : Fin t, (o j) ^ 2 * vecInner (m j) (m j) := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (n : ℝ)⁻¹ (t : ℝ), mul_assoc, Finset.sum_comm]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [vecInner, ← sq, ← Finset.mul_sum]; ring

/-- Cauchy–Schwarz bound $\langle \mathbf{M}_t \overrightarrow{\mathbf{o}}_t \rangle_2 \le
t \sum_{j=0}^{t-1} o_j^2 \langle \mathbf{m}^j, \mathbf{m}^j \rangle$. -/
theorem vecVariance_linCombVec_le {n t : ℕ} (o : Fin t → ℝ) (m : Fin t → Fin n → ℝ) :
    vecVariance (linCombVec o m) ≤
      (t : ℝ) * ∑ j : Fin t, (o j) ^ 2 * vecInner (m j) (m j) :=
  (vecVariance_le_vecSecondMoment _).trans (vecSecondMoment_linCombVec_le o m)

/-- If $o_j(N) \to 0$ and $\frac{1}{n(N)} \sum_{i=1}^{n(N)} |m_i^j(N)| \to L_j$, then
$\langle \mathbf{M}_t(N) \overrightarrow{\mathbf{o}}_t(N) \rangle \to 0$. -/
theorem tendsto_vecMean_linCombVec_zero {t : ℕ} {n : ℕ → ℕ}
    {o : ℕ → Fin t → ℝ} {m : (N : ℕ) → Fin t → Fin (n N) → ℝ} {L : Fin t → ℝ}
    (ho : ∀ j : Fin t, Tendsto (fun N ↦ o N j) atTop (𝓝 0))
    (hm : ∀ j : Fin t,
      Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N), |m N j i|) atTop (𝓝 (L j))) :
    Tendsto (fun N ↦ vecMean (linCombVec (o N) (m N))) atTop (𝓝 0) := by
  have h0 : ∀ j : Fin t, Tendsto (fun N ↦ |o N j|) atTop (𝓝 0) := fun j ↦ by
    simpa using (ho j).abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun N ↦ by simpa [Real.norm_eq_abs] using abs_vecMean_linCombVec_le (o N) (m N)) ?_)
  simpa using tendsto_finsetSum Finset.univ fun j _ ↦ (h0 j).mul (hm j)

/-- If $o_j(N) \to 0$ and $\langle \mathbf{m}^j(N), \mathbf{m}^j(N) \rangle \to L_j$, then
$\langle (\mathbf{M}_t(N) \overrightarrow{\mathbf{o}}_t(N))^2 \rangle \to 0$. -/
theorem tendsto_vecSecondMoment_linCombVec_zero {t : ℕ} {n : ℕ → ℕ}
    {o : ℕ → Fin t → ℝ} {m : (N : ℕ) → Fin t → Fin (n N) → ℝ} {L : Fin t → ℝ}
    (ho : ∀ j : Fin t, Tendsto (fun N ↦ o N j) atTop (𝓝 0))
    (hm : ∀ j : Fin t, Tendsto (fun N ↦ vecInner (m N j) (m N j)) atTop (𝓝 (L j))) :
    Tendsto (fun N ↦ vecSecondMoment (linCombVec (o N) (m N))) atTop (𝓝 0) := by
  refine squeeze_zero (fun N ↦ vecSecondMoment_nonneg (linCombVec (o N) (m N)))
    (fun N ↦ vecSecondMoment_linCombVec_le (o N) (m N)) ?_
  simpa using tendsto_const_nhds.mul
    (tendsto_finsetSum Finset.univ fun j _ ↦ ((ho j).pow 2).mul (hm j))

/-- If $o_j(N) \to 0$ and $\langle \mathbf{m}^j(N), \mathbf{m}^j(N) \rangle \to L_j$, then
$\langle \mathbf{M}_t(N) \overrightarrow{\mathbf{o}}_t(N) \rangle_2 \to 0$. -/
theorem tendsto_vecVariance_linCombVec_zero {t : ℕ} {n : ℕ → ℕ}
    {o : ℕ → Fin t → ℝ} {m : (N : ℕ) → Fin t → Fin (n N) → ℝ} {L : Fin t → ℝ}
    (ho : ∀ j : Fin t, Tendsto (fun N ↦ o N j) atTop (𝓝 0))
    (hm : ∀ j : Fin t, Tendsto (fun N ↦ vecInner (m N j) (m N j)) atTop (𝓝 (L j))) :
    Tendsto (fun N ↦ vecVariance (linCombVec (o N) (m N))) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ vecVariance_nonneg _) (fun _ ↦ vecVariance_le_vecSecondMoment _)
    (tendsto_vecSecondMoment_linCombVec_zero ho hm)

/-- Weak convergence of `empiricalDist (v N)` to `Measure.dirac 0` in `ProbabilityMeasure ℝ`
whenever `0 < n N` and `vecSecondMoment (v N) → 0`. -/
theorem tendsto_empiricalDist_dirac_zero_of_vecSecondMoment {n : ℕ → ℕ}
    (hn : ∀ N, 0 < n N) {v : (N : ℕ) → Fin (n N) → ℝ}
    (hv : Tendsto (fun N ↦ vecSecondMoment (v N)) atTop (𝓝 0)) :
    have : ∀ N, NeZero (n N) := fun N ↦ ⟨(hn N).ne'⟩
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨empiricalDist (v N), inferInstance⟩)
      atTop (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
  have : ∀ N, NeZero (n N) := fun N ↦ ⟨(hn N).ne'⟩
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_dirac, inner_zero_left, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have havg_abs : Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N), |v N i|) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N ↦ ((n N : ℝ)⁻¹ * ∑ i : Fin (n N), |v N i|) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ by
        have h1 := sq_vecMean_le_vecSecondMoment (fun i ↦ |v N i|)
        simpa [vecMean, vecSecondMoment] using h1) hv
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hsqrt
    exact squeeze_zero
      (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (fun _ ↦ le_abs_self _) hsqrt
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using havg_abs.const_mul |t|)
  have hn_pos : (0 : ℝ) < n N := Nat.cast_pos.mpr (hn N)
  have htoReal : ((n N : ℝ≥0∞)⁻¹).toReal = (n N : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
  have hchar : charFun (empiricalDist (v N)) t - 1 =
      (((n N : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin (n N), (Complex.exp (((t * v N i : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [charFun_apply_real, empiricalDist, integral_smul_measure, htoReal, Complex.real_smul,
      integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
    have hsum : (∑ i : Fin (n N),
          ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂Measure.dirac (v N i)) =
        ∑ i : Fin (n N), Complex.exp (((t * v N i : ℝ) : ℂ) * Complex.I) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_dirac]; push_cast; ring_nf
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_sub, show (((n N : ℝ)⁻¹ : ℝ) : ℂ) * (n N : ℂ) = 1 from by
        exact_mod_cast inv_mul_cancel₀ hn_pos.ne']
  rw [hchar, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hterm : ∀ i : Fin (n N),
      ‖Complex.exp (((t * v N i : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |t| * |v N i| := fun i ↦ by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * v N i)
    rwa [mul_comm Complex.I, Real.norm_eq_abs, abs_mul] at h
  calc
    (n N : ℝ)⁻¹ * ‖∑ i : Fin (n N), (Complex.exp (((t * v N i : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
        (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ‖Complex.exp (((t * v N i : ℝ) : ℂ) * Complex.I) - 1‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n N : ℝ)⁻¹ * ∑ i : Fin (n N), (|t| * |v N i|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hn_pos.le)
    _ = |t| * ((n N : ℝ)⁻¹ * ∑ i : Fin (n N), |v N i|) := by rw [← Finset.mul_sum]; ring

/-- Under weak convergence `empiricalDist (w N) ⇒ μ_W` and a uniform eventual $\ell^q$ moment
bound, `x ↦ |x| ^ q` is `μ_W`-integrable with integral at most `max C_w 0`. -/
theorem integrable_rpow_of_tendsto_empiricalDist_lp {n : ℕ → ℕ}
    (hn_ev : ∀ᶠ N in atTop, 0 < n N) {w : (N : ℕ) → Fin (n N) → ℝ}
    {q C_w : ℝ} (hq0 : 0 ≤ q)
    (hw_lp : ∀ᶠ N in atTop, (n N : ℝ)⁻¹ * vecLpSum q (w N) ≤ C_w)
    {μ_W : Measure ℝ} [IsProbabilityMeasure μ_W]
    (hw_weak : ∀ ψ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N)) atTop
        (𝓝 (∫ x : ℝ, ψ x ∂μ_W))) :
    Integrable (fun x : ℝ ↦ |x| ^ q) μ_W ∧ ∫ x : ℝ, |x| ^ q ∂μ_W ≤ max C_w 0 := by
  have hpow_cont : Continuous (fun x : ℝ ↦ |x| ^ q) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hq0
  let f : ℕ → BoundedContinuousFunction ℝ ℝ := fun M ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : ℝ ↦ min (M : ℝ) (|x| ^ q), continuous_const.min hpow_cont⟩ (M : ℝ)
      fun x y ↦ by
        rw [Real.dist_eq]
        have hx0 : 0 ≤ min (M : ℝ) (|x| ^ q) :=
          le_min (Nat.cast_nonneg M) (Real.rpow_nonneg (abs_nonneg x) q)
        have hy0 : 0 ≤ min (M : ℝ) (|y| ^ q) :=
          le_min (Nat.cast_nonneg M) (Real.rpow_nonneg (abs_nonneg y) q)
        have hxM : min (M : ℝ) (|x| ^ q) ≤ (M : ℝ) := min_le_left _ _
        have hyM : min (M : ℝ) (|y| ^ q) ≤ (M : ℝ) := min_le_left _ _
        change |min (M : ℝ) (|x| ^ q) - min (M : ℝ) (|y| ^ q)| ≤ (M : ℝ)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hlim_M : ∀ M : ℕ, ∫ x : ℝ, f M x ∂μ_W ≤ max C_w 0 := by
    intro M
    refine le_of_tendsto (hw_weak (f M)) ?_
    filter_upwards [hn_ev, hw_lp] with N hn hlp
    rw [integral_empiricalDist hn (w N) (f M).continuous.measurable]
    calc
      (n N : ℝ)⁻¹ * ∑ i : Fin (n N), f M (w N i)
        ≤ (n N : ℝ)⁻¹ * ∑ i : Fin (n N), |w N i| ^ q := by
          gcongr with i _
          exact min_le_right _ _
      _ = (n N : ℝ)⁻¹ * vecLpSum q (w N) := rfl
      _ ≤ C_w := hlp
      _ ≤ max C_w 0 := le_max_left _ _
  have hlin_M : ∀ M : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal (f M x) ∂μ_W ≤ ENNReal.ofReal (max C_w 0) := by
    intro M
    have hf_nn : 0 ≤ᵐ[μ_W] f M := Filter.Eventually.of_forall fun x ↦
      le_min (Nat.cast_nonneg M) (Real.rpow_nonneg (abs_nonneg x) q)
    rw [← ofReal_integral_eq_lintegral_ofReal ((f M).integrable μ_W) hf_nn]
    exact ENNReal.ofReal_le_ofReal (hlim_M M)
  have hsup_eq : ∀ x : ℝ, (⨆ M : ℕ, ENNReal.ofReal (f M x)) = ENNReal.ofReal (|x| ^ q) := by
    intro x
    refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (|x| ^ q)
    exact le_iSup_of_le M (ENNReal.ofReal_le_ofReal (le_min hM le_rfl))
  have hmono : Monotone (fun M x ↦ ENNReal.ofReal (f M x)) := fun M₁ M₂ hM x ↦
    ENNReal.ofReal_le_ofReal (le_min ((min_le_left _ _).trans (Nat.cast_le.mpr hM))
      (min_le_right _ _))
  have hlin_pow : ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ q) ∂μ_W ≤ ENNReal.ofReal (max C_w 0) := by
    calc
      ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ q) ∂μ_W
        = ∫⁻ x : ℝ, (⨆ M : ℕ, ENNReal.ofReal (f M x)) ∂μ_W := by simp_rw [hsup_eq]
      _ = ⨆ M : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (f M x) ∂μ_W :=
          lintegral_iSup (fun M ↦ (f M).continuous.measurable.ennreal_ofReal) hmono
      _ ≤ ENNReal.ofReal (max C_w 0) := iSup_le hlin_M
  have hint : Integrable (fun x : ℝ ↦ |x| ^ q) μ_W := by
    refine ⟨hpow_cont.aestronglyMeasurable, ?_⟩
    have heq : (fun x : ℝ ↦ ‖|x| ^ q‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal (|x| ^ q) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
    rw [HasFiniteIntegral, heq]
    exact hlin_pow.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hnn : 0 ≤ᵐ[μ_W] fun x : ℝ ↦ |x| ^ q :=
    Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg x) q
  rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right C_w 0),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlin_pow

private noncomputable def cutoffHat (R x : ℝ) : ℝ := max 0 (min 1 (R + 1 - |x|))

private lemma cutoffHat_nonneg (R x : ℝ) : 0 ≤ cutoffHat R x := le_max_left _ _

private lemma cutoffHat_le_one (R x : ℝ) : cutoffHat R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma continuous_cutoffHat (R : ℝ) : Continuous (cutoffHat R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma cutoffHat_eq_one_of_abs_le {R x : ℝ} (hx : |x| ≤ R) : cutoffHat R x = 1 := by
  have h1 : 1 ≤ R + 1 - |x| := by linarith
  simp [cutoffHat, min_eq_left h1]

private lemma cutoffHat_eq_zero_of_le_abs {R x : ℝ} (hx : R + 1 ≤ |x|) : cutoffHat R x = 0 := by
  have h0 : R + 1 - |x| ≤ 0 := by linarith
  have hmin : min 1 (R + 1 - |x|) ≤ 0 := min_le_of_right_le h0
  simp [cutoffHat, max_eq_left hmin]

private lemma abs_mul_cutoffHat_le {C p R b w₀ : ℝ} (hp0 : 0 ≤ p) (hC : 0 ≤ C) (hR : 1 ≤ R)
    {φ : ℝ → ℝ → ℝ} (hφ_poly : ∀ b w₀, |φ b w₀| ≤ C * (1 + |b| ^ p + |w₀| ^ p)) :
    |φ b w₀ * cutoffHat R b * cutoffHat R w₀| ≤ C * (1 + 2 * (R + 1) ^ p) := by
  by_cases hb : R + 1 ≤ |b|
  · rw [cutoffHat_eq_zero_of_le_abs hb, mul_zero, zero_mul, abs_zero]
    exact mul_nonneg hC (by positivity)
  · by_cases hw : R + 1 ≤ |w₀|
    · rw [cutoffHat_eq_zero_of_le_abs hw, mul_zero, abs_zero]
      exact mul_nonneg hC (by positivity)
    · have hb' : |b| ≤ R + 1 := le_of_not_ge hb
      have hw' : |w₀| ≤ R + 1 := le_of_not_ge hw
      have hcb : |cutoffHat R b| ≤ 1 :=
        abs_le.mpr ⟨by linarith [cutoffHat_nonneg R b], cutoffHat_le_one R b⟩
      have hcw : |cutoffHat R w₀| ≤ 1 :=
        abs_le.mpr ⟨by linarith [cutoffHat_nonneg R w₀], cutoffHat_le_one R w₀⟩
      calc
        |φ b w₀ * cutoffHat R b * cutoffHat R w₀|
          = |φ b w₀| * |cutoffHat R b| * |cutoffHat R w₀| := by simp only [abs_mul]
        _ ≤ |φ b w₀| * 1 * 1 := by gcongr
        _ = |φ b w₀| := by ring
        _ ≤ C * (1 + |b| ^ p + |w₀| ^ p) := hφ_poly b w₀
        _ ≤ C * (1 + (R + 1) ^ p + (R + 1) ^ p) := by gcongr
        _ = C * (1 + 2 * (R + 1) ^ p) := by ring

private lemma abs_sub_mul_cutoffHat_le {C p q R b w₀ : ℝ} (hp0 : 0 < p) (hpq : p < q)
    (hC : 0 ≤ C) (hR : 1 ≤ R) {φ : ℝ → ℝ → ℝ}
    (hφ_poly : ∀ b w₀, |φ b w₀| ≤ C * (1 + |b| ^ p + |w₀| ^ p)) :
    |φ b w₀ - φ b w₀ * cutoffHat R b * cutoffHat R w₀| ≤
      3 * C * R ^ (-(q - p)) * (|b| ^ q + |w₀| ^ q) := by
  have hfac : φ b w₀ - φ b w₀ * cutoffHat R b * cutoffHat R w₀ =
      φ b w₀ * (1 - cutoffHat R b * cutoffHat R w₀) := by ring
  have hR_pos : 0 < R := by linarith
  by_cases hbox : |b| ≤ R ∧ |w₀| ≤ R
  · rw [cutoffHat_eq_one_of_abs_le hbox.1, cutoffHat_eq_one_of_abs_le hbox.2, mul_one, mul_one,
      sub_self, abs_zero]
    positivity
  · have hm_gt : R < max |b| |w₀| := by
      rw [not_and_or, not_le, not_le] at hbox
      exact hbox.elim (fun h ↦ lt_of_lt_of_le h (le_max_left _ _))
        (fun h ↦ lt_of_lt_of_le h (le_max_right _ _))
    let m : ℝ := max |b| |w₀|
    have hm1 : 1 < m := lt_of_le_of_lt hR hm_gt
    have hm_pos : 0 < m := by linarith
    have h1_le_mp : 1 ≤ m ^ p := Real.one_le_rpow hm1.le hp0.le
    have hbp_le : |b| ^ p ≤ m ^ p :=
      Real.rpow_le_rpow (abs_nonneg b) (le_max_left _ _) hp0.le
    have hwp_le : |w₀| ^ p ≤ m ^ p :=
      Real.rpow_le_rpow (abs_nonneg w₀) (le_max_right _ _) hp0.le
    have hpoly_m : 1 + |b| ^ p + |w₀| ^ p ≤ 3 * m ^ p := by linarith
    have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq.le
    have hR_pow : R ^ (q - p) ≤ m ^ (q - p) :=
      Real.rpow_le_rpow hR_pos.le hm_gt.le hqp
    have hmp_le : m ^ p ≤ R ^ (-(q - p)) * m ^ q := by
      calc
        m ^ p = R ^ (-(q - p)) * R ^ (q - p) * m ^ p := by
          rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ R ^ (-(q - p)) * m ^ (q - p) * m ^ p := by gcongr
        _ = R ^ (-(q - p)) * (m ^ (q - p) * m ^ p) := by ring
        _ = R ^ (-(q - p)) * m ^ q := by
          rw [← Real.rpow_add hm_pos, sub_add_cancel]
    have hmq_le : m ^ q ≤ |b| ^ q + |w₀| ^ q := by
      rcases le_total |b| |w₀| with hbw | hwb
      · have hm_eq : m = |w₀| := max_eq_right hbw
        rw [hm_eq]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg b) q)
      · have hm_eq : m = |b| := max_eq_left hwb
        rw [hm_eq]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg w₀) q)
    have hcut_prod_nonneg : 0 ≤ cutoffHat R b * cutoffHat R w₀ :=
      mul_nonneg (cutoffHat_nonneg R b) (cutoffHat_nonneg R w₀)
    have hcut_prod_le : cutoffHat R b * cutoffHat R w₀ ≤ 1 := by
      calc
        cutoffHat R b * cutoffHat R w₀ ≤ 1 * 1 :=
          mul_le_mul (cutoffHat_le_one R b) (cutoffHat_le_one R w₀)
            (cutoffHat_nonneg R w₀) zero_le_one
        _ = 1 := one_mul 1
    have hcut_abs : |1 - cutoffHat R b * cutoffHat R w₀| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |φ b w₀ - φ b w₀ * cutoffHat R b * cutoffHat R w₀|
        = |φ b w₀| * |1 - cutoffHat R b * cutoffHat R w₀| := by rw [hfac, abs_mul]
      _ ≤ |φ b w₀| * 1 := mul_le_mul_of_nonneg_left hcut_abs (abs_nonneg _)
      _ = |φ b w₀| := mul_one _
      _ ≤ C * (1 + |b| ^ p + |w₀| ^ p) := hφ_poly b w₀
      _ ≤ C * (3 * m ^ p) := mul_le_mul_of_nonneg_left hpoly_m hC
      _ ≤ C * (3 * (R ^ (-(q - p)) * m ^ q)) := by gcongr
      _ ≤ C * (3 * (R ^ (-(q - p)) * (|b| ^ q + |w₀| ^ q))) := by gcongr
      _ = 3 * C * R ^ (-(q - p)) * (|b| ^ q + |w₀| ^ q) := by ring

/-- Under weak convergence `empiricalDist (w N) ⇒ μ_W` and a uniform eventual $\ell^q$ moment
bound, Gaussian-convolved empirical averages of a continuous `p`-polynomial-growth function
(`0 < p < q`) converge to the product expectation against `gaussianReal 0 1` and `μ_W`. -/
theorem tendsto_avg_gaussianReal_of_tendsto_empiricalDist_lp {n : ℕ → ℕ}
    (hn_ev : ∀ᶠ N in atTop, 0 < n N) {w : (N : ℕ) → Fin (n N) → ℝ}
    {σ₀ C p q C_w : ℝ} (hp0 : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hw_lp : ∀ᶠ N in atTop, (n N : ℝ)⁻¹ * vecLpSum q (w N) ≤ C_w)
    (φ : ℝ → ℝ → ℝ) (hφ_cont : Continuous (fun u : ℝ × ℝ ↦ φ u.1 u.2))
    (hφ_poly : ∀ b w₀, |φ b w₀| ≤ C * (1 + |b| ^ p + |w₀| ^ p))
    {μ_W : Measure ℝ} [IsProbabilityMeasure μ_W]
    (hw_weak : ∀ ψ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N)) atTop
        (𝓝 (∫ x : ℝ, ψ x ∂μ_W))) :
    Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
        ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂gaussianReal 0 1) atTop
      (𝓝 (∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂((gaussianReal 0 1).prod μ_W))) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hq0 : 0 < q := hp0.trans hpq
  obtain ⟨hw_q_int, hw_q_le⟩ :=
    integrable_rpow_of_tendsto_empiricalDist_lp hn_ev hq0.le hw_lp hw_weak
  have hz_q_int : Integrable (fun z : ℝ ↦ |z| ^ q) γ :=
    ProbabilityTheory.integrable_rpow_abs_of_integrable_exp_mul (t := 1) one_ne_zero
      (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
      (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)) hq0.le
  have hz_p_int : Integrable (fun z : ℝ ↦ |z| ^ p) γ :=
    ProbabilityTheory.integrable_rpow_abs_of_integrable_exp_mul (t := 1) one_ne_zero
      (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
      (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)) hp0.le
  have hz_sq_int : Integrable (fun z : ℝ ↦ |σ₀ * z| ^ q) γ := by
    have heq : (fun z : ℝ ↦ |σ₀ * z| ^ q) = fun z : ℝ ↦ |σ₀| ^ q * |z| ^ q := by
      ext z
      rw [abs_mul, Real.mul_rpow (abs_nonneg σ₀) (abs_nonneg z)]
    rw [heq]
    exact hz_q_int.const_mul (|σ₀| ^ q)
  have hz_sp_int : Integrable (fun z : ℝ ↦ |σ₀ * z| ^ p) γ := by
    have heq : (fun z : ℝ ↦ |σ₀ * z| ^ p) = fun z : ℝ ↦ |σ₀| ^ p * |z| ^ p := by
      ext z
      rw [abs_mul, Real.mul_rpow (abs_nonneg σ₀) (abs_nonneg z)]
    rw [heq]
    exact hz_p_int.const_mul (|σ₀| ^ p)
  have hw_p_int : Integrable (fun x : ℝ ↦ |x| ^ p) μ_W := by
    refine ((integrable_const (1 : ℝ)).add hw_q_int).mono'
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
    rcases le_or_gt |x| 1 with hx1 | hx1
    · exact (Real.rpow_le_one (abs_nonneg x) hx1 hp0.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) q))
    · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hpq.le).trans
        (le_add_of_nonneg_left zero_le_one)
  have hφ_u_cont : Continuous (fun u : ℝ × ℝ ↦ φ (σ₀ * u.1) u.2) :=
    hφ_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hφ_prod_int : Integrable (fun u : ℝ × ℝ ↦ φ (σ₀ * u.1) u.2) (γ.prod μ_W) := by
    refine ((((integrable_const (1 : ℝ)).add (hz_sp_int.comp_fst μ_W)).add
      (hw_p_int.comp_snd γ)).const_mul C).mono' hφ_u_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hφ_poly (σ₀ * u.1) u.2
  have hφ_z_int : ∀ w₀ : ℝ, Integrable (fun z : ℝ ↦ φ (σ₀ * z) w₀) γ := fun w₀ ↦ by
    refine ((((integrable_const (1 + |w₀| ^ p)).add hz_sp_int)).const_mul C).mono'
      (hφ_cont.comp ((continuous_const.mul continuous_id).prodMk
        continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hφ_poly (σ₀ * z) w₀).trans (le_of_eq (by simp only [Pi.add_apply]; ring))
  have h1_prod : Integrable (fun u : ℝ × ℝ ↦ |σ₀ * u.1| ^ q) (γ.prod μ_W) :=
    hz_sq_int.comp_fst μ_W
  have h2_prod : Integrable (fun u : ℝ × ℝ ↦ |u.2| ^ q) (γ.prod μ_W) :=
    hw_q_int.comp_snd γ
  have hprod_sum :
      ∫ u : ℝ × ℝ, (|σ₀ * u.1| ^ q + |u.2| ^ q) ∂(γ.prod μ_W) =
        (∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + ∫ x : ℝ, |x| ^ q ∂μ_W := by
    rw [integral_add h1_prod h2_prod, integral_prod _ h1_prod, integral_prod_symm _ h2_prod]
    simp only [integral_const, probReal_univ, one_smul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := 3 * C * ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + max C_w 0)
  have hR_tend : Tendsto (fun R : ℝ ↦ B * R ^ (-(q - p))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).const_mul B
  have hR_ev : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ B * R ^ (-(q - p)) < ε / 3 :=
    (eventually_ge_atTop (1 : ℝ)).and (hR_tend.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨R, hR1, hRB⟩ := hR_ev.exists
  let χ : ℝ × ℝ → ℝ := fun u ↦ φ u.1 u.2 * cutoffHat R u.1 * cutoffHat R u.2
  have hχ_cont : Continuous χ :=
    (hφ_cont.mul ((continuous_cutoffHat R).comp continuous_fst)).mul
      ((continuous_cutoffHat R).comp continuous_snd)
  let M : ℝ := C * (1 + 2 * (R + 1) ^ p)
  have hM_bound : ∀ b w₀ : ℝ, |χ (b, w₀)| ≤ M := fun b w₀ ↦
    abs_mul_cutoffHat_le hp0.le hC hR1 hφ_poly
  have hψ_cont : Continuous (fun w₀ : ℝ ↦ ∫ z : ℝ, χ (σ₀ * z, w₀) ∂γ) := by
    refine continuous_of_dominated (bound := fun _ : ℝ ↦ M) ?_ ?_ (integrable_const M) ?_
    · intro w₀
      exact (hχ_cont.comp ((continuous_const.mul continuous_id).prodMk
        continuous_const)).aestronglyMeasurable
    · intro w₀
      exact Filter.Eventually.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs] using hM_bound (σ₀ * z) w₀
    · exact Filter.Eventually.of_forall fun z ↦
        hχ_cont.comp (continuous_const.prodMk continuous_id)
  let ψ : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun w₀ : ℝ ↦ ∫ z : ℝ, χ (σ₀ * z, w₀) ∂γ, hψ_cont⟩
      (2 * M) fun x y ↦ by
        have hx : ‖∫ z : ℝ, χ (σ₀ * z, x) ∂γ‖ ≤ M :=
          (norm_integral_le_of_norm_le_const (μ := γ)
            (Filter.Eventually.of_forall fun z ↦ by
              simpa only [Real.norm_eq_abs] using hM_bound (σ₀ * z) x)).trans
            (by simp [probReal_univ])
        have hy : ‖∫ z : ℝ, χ (σ₀ * z, y) ∂γ‖ ≤ M :=
          (norm_integral_le_of_norm_le_const (μ := γ)
            (Filter.Eventually.of_forall fun z ↦ by
              simpa only [Real.norm_eq_abs] using hM_bound (σ₀ * z) y)).trans
            (by simp [probReal_univ])
        change dist (∫ z : ℝ, χ (σ₀ * z, x) ∂γ) (∫ z : ℝ, χ (σ₀ * z, y) ∂γ) ≤ 2 * M
        exact (dist_le_norm_add_norm _ _).trans (by linarith)
  have hχ_prod_int : Integrable (fun u : ℝ × ℝ ↦ χ (σ₀ * u.1, u.2)) (γ.prod μ_W) :=
    Integrable.of_bound
      (hχ_cont.comp ((continuous_const.mul continuous_fst).prodMk
        continuous_snd)).aestronglyMeasurable
      M (Filter.Eventually.of_forall fun u ↦ by
        simpa only [Real.norm_eq_abs] using hM_bound (σ₀ * u.1) u.2)
  have hχ_z_int : ∀ w₀ : ℝ, Integrable (fun z : ℝ ↦ χ (σ₀ * z, w₀)) γ := fun w₀ ↦
    Integrable.of_bound
      (hχ_cont.comp ((continuous_const.mul continuous_id).prodMk
        continuous_const)).aestronglyMeasurable
      M (Filter.Eventually.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs] using hM_bound (σ₀ * z) w₀)
  have hL_fubini : ∫ w₀ : ℝ, ψ w₀ ∂μ_W = ∫ u : ℝ × ℝ, χ (σ₀ * u.1, u.2) ∂(γ.prod μ_W) :=
    (integral_prod_symm (fun u : ℝ × ℝ ↦ χ (σ₀ * u.1, u.2)) hχ_prod_int).symm
  have hL_tail :
      |∫ u : ℝ × ℝ, χ (σ₀ * u.1, u.2) ∂(γ.prod μ_W) -
          ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W)| ≤
        B * R ^ (-(q - p)) := by
    have hsub_int : Integrable (fun u : ℝ × ℝ ↦
        3 * C * R ^ (-(q - p)) * (|σ₀ * u.1| ^ q + |u.2| ^ q)) (γ.prod μ_W) :=
      (h1_prod.add h2_prod).const_mul _
    calc
      |∫ u : ℝ × ℝ, χ (σ₀ * u.1, u.2) ∂(γ.prod μ_W) -
          ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W)|
        = |∫ u : ℝ × ℝ, (χ (σ₀ * u.1, u.2) - φ (σ₀ * u.1) u.2) ∂(γ.prod μ_W)| := by
          rw [integral_sub hχ_prod_int hφ_prod_int]
      _ ≤ ∫ u : ℝ × ℝ, |χ (σ₀ * u.1, u.2) - φ (σ₀ * u.1) u.2| ∂(γ.prod μ_W) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u : ℝ × ℝ, 3 * C * R ^ (-(q - p)) * (|σ₀ * u.1| ^ q + |u.2| ^ q) ∂(γ.prod μ_W) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hsub_int (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [abs_sub_comm]
          exact abs_sub_mul_cutoffHat_le hp0 hpq hC hR1 hφ_poly
      _ = 3 * C * R ^ (-(q - p)) *
            ∫ u : ℝ × ℝ, (|σ₀ * u.1| ^ q + |u.2| ^ q) ∂(γ.prod μ_W) :=
          integral_const_mul _ _
      _ = 3 * C * R ^ (-(q - p)) * ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + ∫ x : ℝ, |x| ^ q ∂μ_W) := by
          rw [hprod_sum]
      _ ≤ 3 * C * R ^ (-(q - p)) * ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + max C_w 0) := by
          have hR_pow_nn : 0 ≤ R ^ (-(q - p)) := Real.rpow_nonneg (by linarith) _
          gcongr
      _ = B * R ^ (-(q - p)) := by simp only [B]; ring
  have hN_weak_ev : ∀ᶠ N in atTop,
      |∫ x : ℝ, ψ x ∂empiricalDist (w N) - ∫ x : ℝ, ψ x ∂μ_W| < ε / 3 := by
    have h := (Metric.tendsto_atTop.mp (hw_weak ψ)) (ε / 3) (by linarith)
    refine eventually_atTop.mpr ?_
    obtain ⟨N₀, hN₀⟩ := h
    exact ⟨N₀, fun N hN ↦ by simpa only [Real.dist_eq] using hN₀ N hN⟩
  have h_all : ∀ᶠ N in atTop,
      0 < n N ∧ (n N : ℝ)⁻¹ * vecLpSum q (w N) ≤ C_w ∧
        |∫ x : ℝ, ψ x ∂empiricalDist (w N) - ∫ x : ℝ, ψ x ∂μ_W| < ε / 3 :=
    hn_ev.and (hw_lp.and hN_weak_ev)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_all
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rcases hN₀ N hN with ⟨hn, hlp, hweak_N⟩
  have hn_pos : (0 : ℝ) < n N := Nat.cast_pos.mpr hn
  have hψ_N : ∫ x : ℝ, ψ x ∂empiricalDist (w N) =
      (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, χ (σ₀ * z, w N i) ∂γ :=
    integral_empiricalDist hn (w N) ψ.continuous.measurable
  have hN_tail :
      |(n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂γ -
          ∫ x : ℝ, ψ x ∂empiricalDist (w N)| ≤ B * R ^ (-(q - p)) := by
    rw [hψ_N]
    have hdiff :
        (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂γ -
          (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, χ (σ₀ * z, w N i) ∂γ =
        (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
          ∫ z : ℝ, (φ (σ₀ * z) (w N i) - χ (σ₀ * z, w N i)) ∂γ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_sub (hφ_z_int (w N i)) (hχ_z_int (w N i))]
    have hterm : ∀ i : Fin (n N),
        |∫ z : ℝ, (φ (σ₀ * z) (w N i) - χ (σ₀ * z, w N i)) ∂γ| ≤
          3 * C * R ^ (-(q - p)) * ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + |w N i| ^ q) := fun i ↦ by
      have hsub_z : Integrable
          (fun z : ℝ ↦ 3 * C * R ^ (-(q - p)) * (|σ₀ * z| ^ q + |w N i| ^ q)) γ :=
        (hz_sq_int.add (integrable_const (|w N i| ^ q))).const_mul _
      calc
        |∫ z : ℝ, (φ (σ₀ * z) (w N i) - χ (σ₀ * z, w N i)) ∂γ|
          ≤ ∫ z : ℝ, |φ (σ₀ * z) (w N i) - χ (σ₀ * z, w N i)| ∂γ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ, 3 * C * R ^ (-(q - p)) * (|σ₀ * z| ^ q + |w N i| ^ q) ∂γ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              hsub_z (Filter.Eventually.of_forall fun z ↦
                abs_sub_mul_cutoffHat_le hp0 hpq hC hR1 hφ_poly)
        _ = 3 * C * R ^ (-(q - p)) * ∫ z : ℝ, (|σ₀ * z| ^ q + |w N i| ^ q) ∂γ :=
            integral_const_mul _ _
        _ = 3 * C * R ^ (-(q - p)) * ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + |w N i| ^ q) := by
            rw [integral_add hz_sq_int (integrable_const _)]
            simp only [integral_const, probReal_univ, one_smul]
    calc
      |(n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂γ -
          (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, χ (σ₀ * z, w N i) ∂γ|
        = |(n N : ℝ)⁻¹ * ∑ i : Fin (n N),
            ∫ z : ℝ, (φ (σ₀ * z) (w N i) - χ (σ₀ * z, w N i)) ∂γ| := by rw [hdiff]
      _ = (n N : ℝ)⁻¹ * |∑ i : Fin (n N),
            ∫ z : ℝ, (φ (σ₀ * z) (w N i) - χ (σ₀ * z, w N i)) ∂γ| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
            |∫ z : ℝ, (φ (σ₀ * z) (w N i) - χ (σ₀ * z, w N i)) ∂γ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
            3 * C * R ^ (-(q - p)) * ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + |w N i| ^ q) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
            (inv_nonneg.mpr hn_pos.le)
      _ = 3 * C * R ^ (-(q - p)) *
            ((n N : ℝ)⁻¹ * ∑ i : Fin (n N), ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + |w N i| ^ q)) := by
          rw [← Finset.mul_sum]; ring
      _ = 3 * C * R ^ (-(q - p)) *
            ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + (n N : ℝ)⁻¹ * vecLpSum q (w N)) := by
          congr 1
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul,
            vecLpSum_def]
      _ ≤ 3 * C * R ^ (-(q - p)) * ((∫ z : ℝ, |σ₀ * z| ^ q ∂γ) + max C_w 0) := by
          have hR_pow_nn : 0 ≤ R ^ (-(q - p)) := Real.rpow_nonneg (by linarith) _
          gcongr
          exact hlp.trans (le_max_left _ _)
      _ = B * R ^ (-(q - p)) := by simp only [B]; ring
  rw [Real.dist_eq]
  have htri :
      |(n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂γ -
          ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W)| ≤
        |(n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂γ -
            ∫ x : ℝ, ψ x ∂empiricalDist (w N)| +
          |∫ x : ℝ, ψ x ∂empiricalDist (w N) - ∫ x : ℝ, ψ x ∂μ_W| +
          |∫ x : ℝ, ψ x ∂μ_W - ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W)| := by
    have h1 := abs_add_le
      ((n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂γ -
        ∫ x : ℝ, ψ x ∂empiricalDist (w N))
      (∫ x : ℝ, ψ x ∂empiricalDist (w N) - ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W))
    have h2 := abs_add_le
      (∫ x : ℝ, ψ x ∂empiricalDist (w N) - ∫ x : ℝ, ψ x ∂μ_W)
      (∫ x : ℝ, ψ x ∂μ_W - ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W))
    have heq1 :
        (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂γ -
          ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W) =
        ((n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂γ -
          ∫ x : ℝ, ψ x ∂empiricalDist (w N)) +
        (∫ x : ℝ, ψ x ∂empiricalDist (w N) - ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W)) := by
      ring
    have heq2 :
        ∫ x : ℝ, ψ x ∂empiricalDist (w N) - ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W) =
        (∫ x : ℝ, ψ x ∂empiricalDist (w N) - ∫ x : ℝ, ψ x ∂μ_W) +
        (∫ x : ℝ, ψ x ∂μ_W - ∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂(γ.prod μ_W)) := by
      ring
    linarith [heq1 ▸ h1, heq2 ▸ h2]
  rw [← hL_fubini] at hL_tail
  dsimp only [γ] at htri hN_tail hL_tail
  linarith

end Papers.arxiv_2305_08754
