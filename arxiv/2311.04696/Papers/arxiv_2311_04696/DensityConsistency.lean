module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song,
   "Quantification and cross-fitting inference of asymmetric relations under generative exposure
   mapping models", arXiv:2311.04696 (v7), https://arxiv.org/abs/2311.04696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.Statistics.Nonparametric.SelfConsistentConsistency
public import PaperLib.Statistics.Nonparametric.SelfConsistentDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.PSeries

/-!
# Self-Consistent Density Estimation and Strong Consistency (Section 5.1)

This module formalizes Section 5.1 of Purkayastha and Song (`arXiv:2311.04696v7`), defining the
symmetric kernel density class, kernel density estimator and mean integrated squared error, the
Fourier-domain self-consistent density estimator (`sceEstimator`), Assumptions 2–4
(`SatisfiesAssump11`, `SatisfiesAssump12`, `SatisfiesAssump13`), pointwise/a.e. and uniform
strong consistency (Theorem 2), and a concrete standard normal i.i.d. witness under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2311.04696».IsSymmetricDensityKernel`, `kdeDensity`, `charFun_kdeDensity_eq_mul`,
  `densityMISE`: symmetric nonnegative unit-mass kernel class, kernel density estimator, Fourier
  product representation, and mean integrated squared error.
* `Papers.«arxiv-2311.04696».sceFilterSeq`, `sceKernelFourier`, `sceCharFun`, `sceEstimator`:
  acceptable-frequency low-pass filter, optimal Fourier kernel multiplier, smoothed characteristic
  function, and real inverse-Fourier self-consistent density estimator.
* `Papers.«arxiv-2311.04696».SatisfiesAssump11`, `SatisfiesAssump12`, `SatisfiesAssump13`:
  density square-integrability and characteristic-function integrability (Assumption 2), repaired
  low-pass cutoff growth/rate condition (Assumption 3), and density continuity (Assumption 4).
* `Papers.«arxiv-2311.04696».sceEstimator_tendsto_ae`,
  `sceEstimator_tendsto_ae_of_continuousAt`, `sceEstimator_uniform_tendsto_ae`:
  almost-everywhere, continuity-point, and uniform almost sure consistency (Theorem 2).
* `Papers.«arxiv-2311.04696».exists_iid_gaussian_sceEstimator_consistency`:
  concrete standard Gaussian i.i.d. sequence on `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)`
  with `T n = (n : ℝ) ^ (1 / 4 : ℝ)` satisfying Assumptions 2–4 and uniform convergence.

## Source correspondence

Formalizes `01_main_v2.tex`, Section 5.1 (lines 315–374):
`eqn:kde`, `eqn:mise`, `eqn:kernel_fouriertransformed`, Assumptions 2–4 (`ass:th_1_1`–`ass:th_1_3`),
and Theorem 2 (`thm:strong_conv`).
-/

public section

namespace Papers.arxiv_2311_04696

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal NNReal

/-! ### 1. Kernel class, MISE, and the self-consistent density estimator -/

section Estimator

/-- Class `𝕂` of symmetric nonnegative Lebesgue probability kernels on `ℝ`. -/
def IsSymmetricDensityKernel (K : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ K x) ∧ (∀ x : ℝ, K (-x) = K x) ∧ Integrable K volume ∧ ∫ t : ℝ, K t = 1

/-- Definitional characterization of `IsSymmetricDensityKernel`. -/
theorem isSymmetricDensityKernel_def (K : ℝ → ℝ) :
    IsSymmetricDensityKernel K ↔
      (∀ x : ℝ, 0 ≤ K x) ∧ (∀ x : ℝ, K (-x) = K x) ∧ Integrable K volume ∧ ∫ t : ℝ, K t = 1 :=
  Iff.rfl

/-- Simp characterization of `IsSymmetricDensityKernel`. -/
@[simp, grind =]
theorem isSymmetricDensityKernel_iff {K : ℝ → ℝ} :
    IsSymmetricDensityKernel K ↔
      (∀ x : ℝ, 0 ≤ K x) ∧ (∀ x : ℝ, K (-x) = K x) ∧ Integrable K volume ∧ ∫ t : ℝ, K t = 1 :=
  Iff.rfl

theorem IsSymmetricDensityKernel.nonneg {K : ℝ → ℝ} (hK : IsSymmetricDensityKernel K) (x : ℝ) :
    0 ≤ K x :=
  hK.1 x

theorem IsSymmetricDensityKernel.even {K : ℝ → ℝ} (hK : IsSymmetricDensityKernel K) (x : ℝ) :
    K (-x) = K x :=
  hK.2.1 x

theorem IsSymmetricDensityKernel.integrable {K : ℝ → ℝ} (hK : IsSymmetricDensityKernel K) :
    Integrable K volume :=
  hK.2.2.1

theorem IsSymmetricDensityKernel.integral_eq_one {K : ℝ → ℝ} (hK : IsSymmetricDensityKernel K) :
    ∫ t : ℝ, K t = 1 :=
  hK.2.2.2

/-- Kernel density estimator `n⁻¹ ∑_{j < n} K(z - x_j)` (guarded to `0` at `n = 0`). -/
noncomputable def kdeDensity (K : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K (z - x j)

/-- Unapplied definitional equality for `kdeDensity`. -/
theorem kdeDensity_def (K : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    kdeDensity K x n = fun z ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K (z - x j) := by
  rfl

/-- Evaluation formula for `kdeDensity`. -/
@[simp, grind =]
theorem kdeDensity_apply (K : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    kdeDensity K x n z = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K (z - x j) := by
  rfl

/-- Nonnegativity of `kdeDensity` for nonnegative kernels. -/
theorem kdeDensity_nonneg {K : ℝ → ℝ} (hK : ∀ x : ℝ, 0 ≤ K x) (x : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    0 ≤ kdeDensity K x n z := by
  rw [kdeDensity_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun j _ ↦ hK (z - x j))

/-- Lebesgue integrability of `kdeDensity K x n` for integrable kernels. -/
theorem integrable_kdeDensity {K : ℝ → ℝ} (hK : Integrable K volume) (x : ℕ → ℝ) (n : ℕ) :
    Integrable (kdeDensity K x n) volume := by
  rw [kdeDensity_def]
  exact (integrable_finsetSum _ fun j _ ↦ hK.comp_sub_right (x j)).const_mul _

/-- Unit mass of `kdeDensity K x n` for `0 < n` and symmetric density kernels `K`. -/
theorem isProbabilityDensity_kdeDensity {K : ℝ → ℝ} (hK : IsSymmetricDensityKernel K)
    (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    InformationTheory.IsProbabilityDensity (kdeDensity K x n) := by
  refine ⟨kdeDensity_nonneg hK.nonneg x n, integrable_kdeDensity hK.integrable x n, ?_⟩
  simp_rw [kdeDensity_apply]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hK.integrable.comp_sub_right (x j)]
  simp_rw [integral_sub_right_eq_self K, hK.integral_eq_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

private lemma charFun_withDensity_ofReal {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f volume) (t : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) t =
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ) ∂volume := by
  have hwd : (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hf.aemeasurable.mk f x)) :=
    withDensity_congr_ae ((hf.aemeasurable.ae_eq_mk).fun_comp ENNReal.ofReal)
  rw [charFun_apply_real, hwd, integral_withDensity_eq_integral_toReal_smul
    hf.aemeasurable.measurable_mk.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hf.aemeasurable.ae_eq_mk.mono fun x hx ↦ ?_)
  dsimp only
  rw [← hx, ENNReal.toReal_ofReal (hf0 x), Complex.real_smul, mul_comm]

/-- Fourier transform factorization `φ̂(t) = κ(t) * C_n(t)` for kernel density estimators. -/
theorem charFun_kdeDensity_eq_mul {K : ℝ → ℝ} (hK0 : ∀ x : ℝ, 0 ≤ K x)
    (hK : Integrable K volume) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    charFun (volume.withDensity fun z ↦ ENNReal.ofReal (kdeDensity K x n z)) t =
      charFun (volume.withDensity fun s ↦ ENNReal.ofReal (K s)) t *
        ProbabilityTheory.empiricalCharFun x n t := by
  have h_kde_int := integrable_kdeDensity hK x n
  rw [charFun_withDensity_ofReal (kdeDensity_nonneg hK0 x n) h_kde_int,
    charFun_withDensity_ofReal hK0 hK]
  have hint_j (j : ℕ) : Integrable (fun z : ℝ ↦
      Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) * (K (z - x j) : ℂ)) volume := by
    refine (hK.comp_sub_right (x j)).norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ((by fun_prop : Continuous fun z : ℝ ↦
        Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I)).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hK.comp_sub_right (x j)).aestronglyMeasurable)
    · rw [norm_mul, show (t : ℂ) * (z : ℂ) * Complex.I = (((t * z : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hrew : (fun z : ℝ ↦
      Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) * (kdeDensity K x n z : ℂ)) =
      fun z : ℝ ↦ (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n,
        Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) * (K (z - x j) : ℂ) := by
    funext z
    simp only [kdeDensity_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum]
    rw [mul_left_comm, Finset.mul_sum]
  rw [hrew, integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j j]
  have hterm (j : ℕ) :
      (∫ z : ℝ, Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) * (K (z - x j) : ℂ) ∂volume) =
        (∫ s : ℝ, Complex.exp ((t : ℂ) * (s : ℂ) * Complex.I) * (K s : ℂ) ∂volume) *
          Complex.exp (Complex.I * (t : ℂ) * (x j : ℂ)) := by
    rw [← integral_add_right_eq_self (fun z : ℝ ↦
      Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) * (K (z - x j) : ℂ)) (x j)]
    have hshift : (fun s : ℝ ↦
        Complex.exp ((t : ℂ) * ((s + x j : ℝ) : ℂ) * Complex.I) * (K (s + x j - x j) : ℂ)) =
        fun s : ℝ ↦ (Complex.exp ((t : ℂ) * (s : ℂ) * Complex.I) * (K s : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (x j : ℂ)) := by
      funext s
      rw [add_sub_cancel_right, Complex.ofReal_add,
        show (t : ℂ) * ((s : ℂ) + (x j : ℂ)) * Complex.I =
          (t : ℂ) * (s : ℂ) * Complex.I + Complex.I * (t : ℂ) * (x j : ℂ) by ring,
        Complex.exp_add]
      ring
    rw [hshift, integral_mul_const]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [ProbabilityTheory.empiricalCharFun_def]
  ring

/-- Mean integrated squared error `MISE(fHat, f) = E[∫ (fHat(x) - f(x))² dx]`. -/
noncomputable def densityMISE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fHat : Ω → ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ ω : Ω, ∫ z : ℝ, (fHat ω z - f z) ^ 2 ∂volume ∂P

/-- Unapplied definitional equality for `densityMISE`. -/
theorem densityMISE_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fHat : Ω → ℝ → ℝ) (f : ℝ → ℝ) :
    densityMISE P fHat f = ∫ ω : Ω, ∫ z : ℝ, (fHat ω z - f z) ^ 2 ∂volume ∂P := by
  rfl

/-- Evaluation formula for `densityMISE`. -/
@[simp, grind =]
theorem densityMISE_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fHat : Ω → ℝ → ℝ) (f : ℝ → ℝ) :
    densityMISE P fHat f = ∫ ω : Ω, ∫ z : ℝ, (fHat ω z - f z) ^ 2 ∂volume ∂P := by
  rfl

/-- Nonnegativity of `densityMISE`. -/
theorem densityMISE_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fHat : Ω → ℝ → ℝ) (f : ℝ → ℝ) :
    0 ≤ densityMISE P fHat f :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Low-pass acceptable-frequency filter set `A_n` for cutoff sequence `T : ℕ → ℝ`. -/
def sceFilterSeq (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  ProbabilityTheory.sceAcceptableSet (T n) x n

/-- Definitional equality for `sceFilterSeq`. -/
theorem sceFilterSeq_def (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    sceFilterSeq T x n = ProbabilityTheory.sceAcceptableSet (T n) x n := by
  rfl

/-- Membership characterization for `sceFilterSeq`. -/
@[simp, grind =]
theorem mem_sceFilterSeq_iff {T : ℕ → ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ} :
    t ∈ sceFilterSeq T x n ↔
      |t| ≤ T n ∧ 1 < n ∧ 4 * ((n : ℝ) - 1) ≤ ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2 := by
  rw [sceFilterSeq_def, ProbabilityTheory.mem_sceAcceptableSet_iff]

/-- Borel measurability of `sceFilterSeq T x n`. -/
theorem measurableSet_sceFilterSeq (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (sceFilterSeq T x n) :=
  measurableSet_sceAcceptableSet (T n) x n

/-- `sceFilterSeq T x n` is bounded inside `[-T n, T n]`. -/
theorem sceFilterSeq_subset_Icc (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    sceFilterSeq T x n ⊆ Icc (-T n) (T n) :=
  sceAcceptableSet_subset_Icc (T n) x n

/-- Negation symmetry of `sceFilterSeq T x n`. -/
theorem mem_sceFilterSeq_neg {T : ℕ → ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ} :
    -t ∈ sceFilterSeq T x n ↔ t ∈ sceFilterSeq T x n :=
  mem_sceAcceptableSet_neg

/-- Zero frequency belongs to `sceFilterSeq T x n` whenever `0 ≤ T n` and `1 < n`. -/
theorem zero_mem_sceFilterSeq {T : ℕ → ℝ} {n : ℕ} (hT : 0 ≤ T n) (x : ℕ → ℝ) (hn : 1 < n) :
    0 ∈ sceFilterSeq T x n :=
  zero_mem_sceAcceptableSet hT x hn

/-- Optimal MISE Fourier kernel `κ̂_n(t)` on the acceptable-frequency filter
`sceFilterSeq T x n`. -/
noncomputable def sceKernelFourier (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.sceKernelFourier (sceFilterSeq T x n) x n t

/-- Unapplied definitional equality for `sceKernelFourier`. -/
theorem sceKernelFourier_def (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    sceKernelFourier T x n = ProbabilityTheory.sceKernelFourier (sceFilterSeq T x n) x n := by
  rfl

/-- Evaluation lemma for `sceKernelFourier`. -/
@[simp, grind =]
theorem sceKernelFourier_apply (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    sceKernelFourier T x n t = ProbabilityTheory.sceKernelFourier (sceFilterSeq T x n) x n t := by
  rfl

/-- Explicit formula for `sceKernelFourier` on acceptable frequencies `t ∈ sceFilterSeq T x n`. -/
theorem sceKernelFourier_of_mem {T : ℕ → ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ sceFilterSeq T x n) :
    sceKernelFourier T x n t =
      (n : ℝ) / (2 * ((n : ℝ) - 1)) *
        (1 + Real.sqrt (1 - 4 * ((n : ℝ) - 1) / ‖(n : ℂ) * empiricalCharFun x n t‖ ^ 2)) := by
  have hmem := mem_sceFilterSeq_iff.mp ht
  exact ProbabilityTheory.sceKernelFourier_of_mem ht hmem.2.1 hmem.2.2

/-- Vanishing of `sceKernelFourier` outside `sceFilterSeq T x n`. -/
theorem sceKernelFourier_of_notMem {T : ℕ → ℝ} {x : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∉ sceFilterSeq T x n) :
    sceKernelFourier T x n t = 0 :=
  ProbabilityTheory.sceKernelFourier_of_notMem ht

/-- Nonnegativity of `sceKernelFourier`. -/
theorem sceKernelFourier_nonneg (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ sceKernelFourier T x n t :=
  ProbabilityTheory.sceKernelFourier_nonneg _ x n t

/-- Uniform upper bound `sceKernelFourier T x n t ≤ 2`. -/
theorem sceKernelFourier_le_two (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    sceKernelFourier T x n t ≤ 2 :=
  ProbabilityTheory.sceKernelFourier_le_two _ x n t

/-- Fourier-domain self-consistent characteristic function `φ̂_n(t) = κ̂_n(t) * C_n(t)`. -/
noncomputable def sceCharFun (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ProbabilityTheory.sceCharFun (sceFilterSeq T x n) x n t

/-- Unapplied definitional equality for `sceCharFun`. -/
theorem sceCharFun_def (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    sceCharFun T x n = ProbabilityTheory.sceCharFun (sceFilterSeq T x n) x n := by
  rfl

/-- Evaluation formula `φ̂_n(t) = κ̂_n(t) * C_n(t)` for `sceCharFun`. -/
@[simp, grind =]
theorem sceCharFun_apply (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    sceCharFun T x n t =
      (sceKernelFourier T x n t : ℂ) * ProbabilityTheory.empiricalCharFun x n t := by
  rw [sceCharFun_def, ProbabilityTheory.sceCharFun_apply, sceKernelFourier_apply]

/-- Lebesgue integrability of `sceCharFun T x n` for every `T`, `x`, `n`. -/
theorem integrable_sceCharFun (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    Integrable (sceCharFun T x n) volume :=
  integrable_sceCharFun_of_subset_Icc (measurableSet_sceFilterSeq T x n)
    (sceFilterSeq_subset_Icc T x n) x n

/-- Self-consistent density estimator (SCE) `f̂_n(z)` obtained by Fourier inversion of `φ̂_n`. -/
noncomputable def sceEstimator (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ProbabilityTheory.sceDensity (sceFilterSeq T x n) x n z

/-- Unapplied definitional equality for `sceEstimator`. -/
theorem sceEstimator_def (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    sceEstimator T x n = ProbabilityTheory.sceDensity (sceFilterSeq T x n) x n := by
  rfl

/-- Evaluation formula for `sceEstimator`. -/
@[simp, grind =]
theorem sceEstimator_apply (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    sceEstimator T x n z = ProbabilityTheory.sceDensity (sceFilterSeq T x n) x n z := by
  rfl

/-- Integral representation of `sceEstimator` as the real inverse Fourier transform of `φ̂_n`. -/
theorem sceEstimator_eq_integral (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    sceEstimator T x n z =
      (2 * Real.pi)⁻¹ *
        (∫ t : ℝ, Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) *
          sceCharFun T x n t ∂volume).re := by
  rw [sceEstimator_apply, sceDensity_def, sceCharFun_def]

/-- Continuity of `sceEstimator T x n` on `ℝ` for every `T`, `x`, `n`. -/
theorem continuous_sceEstimator (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    Continuous (sceEstimator T x n) :=
  continuous_sceDensity_of_subset_Icc (measurableSet_sceFilterSeq T x n)
    (sceFilterSeq_subset_Icc T x n) x n

/-- Borel measurability of `sceEstimator T x n` on `ℝ`. -/
theorem measurable_sceEstimator (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    Measurable (sceEstimator T x n) :=
  (continuous_sceEstimator T x n).measurable

/-- Deterministic uniform error bound comparing `sceEstimator` to the inverse Fourier integral of
`charFun μ`. -/
theorem abs_sceEstimator_sub_fourierInv_le {μ : Measure ℝ} (hμ : Integrable (charFun μ) volume)
    {T : ℕ → ℝ} {n : ℕ} (hT : 0 ≤ T n) (x : ℕ → ℝ) (hn : 1 < n) (z : ℝ) :
    |sceEstimator T x n z - ProbabilityTheory.sceFourierInv μ z| ≤
      (2 * Real.pi)⁻¹ *
        ((∫ t in Icc (-T n) (T n), ‖empiricalCharFun x n t - charFun μ t‖ ∂volume) +
          4 * T n / Real.sqrt ((n : ℝ) - 1) +
          ∫ t in (Icc (-T n) (T n))ᶜ, ‖charFun μ t‖ ∂volume) := by
  rw [sceEstimator_apply, sceFilterSeq_def, ProbabilityTheory.sceFourierInv_def]
  exact ProbabilityTheory.abs_sceDensity_sub_fourierInv_le hμ hT x hn z

end Estimator

/-! ### 2. Regularity and cutoff assumptions for strong consistency -/

section Assumptions

/-- Square-integrable Lebesgue probability density whose characteristic function is integrable. -/
def SatisfiesAssump11 (f : ℝ → ℝ) : Prop :=
  InformationTheory.IsProbabilityDensity f ∧
    Integrable (fun x : ℝ ↦ f x ^ 2) volume ∧
    Integrable (charFun (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x))) volume

/-- Definitional characterization of `SatisfiesAssump11`. -/
theorem satisfiesAssump11_def (f : ℝ → ℝ) :
    SatisfiesAssump11 f ↔
      InformationTheory.IsProbabilityDensity f ∧
        Integrable (fun x : ℝ ↦ f x ^ 2) volume ∧
        Integrable (charFun (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x))) volume :=
  Iff.rfl

/-- Simp characterization of `SatisfiesAssump11`. -/
@[simp, grind =]
theorem satisfiesAssump11_iff {f : ℝ → ℝ} :
    SatisfiesAssump11 f ↔
      InformationTheory.IsProbabilityDensity f ∧
        Integrable (fun x : ℝ ↦ f x ^ 2) volume ∧
        Integrable (charFun (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x))) volume :=
  Iff.rfl

theorem SatisfiesAssump11.isProbabilityDensity {f : ℝ → ℝ} (hf : SatisfiesAssump11 f) :
    InformationTheory.IsProbabilityDensity f :=
  hf.1

theorem SatisfiesAssump11.nonneg {f : ℝ → ℝ} (hf : SatisfiesAssump11 f) (x : ℝ) : 0 ≤ f x :=
  hf.1.nonneg x

theorem SatisfiesAssump11.integrable {f : ℝ → ℝ} (hf : SatisfiesAssump11 f) :
    Integrable f volume :=
  hf.1.integrable

theorem SatisfiesAssump11.integral_eq_one {f : ℝ → ℝ} (hf : SatisfiesAssump11 f) :
    ∫ x : ℝ, f x = 1 :=
  hf.1.integral_eq_one

theorem SatisfiesAssump11.integrable_sq {f : ℝ → ℝ} (hf : SatisfiesAssump11 f) :
    Integrable (fun x : ℝ ↦ f x ^ 2) volume :=
  hf.2.1

theorem SatisfiesAssump11.integrable_charFun {f : ℝ → ℝ} (hf : SatisfiesAssump11 f) :
    Integrable (charFun (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x))) volume :=
  hf.2.2

theorem SatisfiesAssump11.isProbabilityMeasure_withDensity {f : ℝ → ℝ} (hf : SatisfiesAssump11 f) :
    IsProbabilityMeasure (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)) :=
  hf.1.isProbabilityMeasure_withDensity

/-- Any probability density with Lebesgue-integrable characteristic function is automatically
bounded a.e. by Fourier inversion and hence square-integrable, satisfying `SatisfiesAssump11`. -/
theorem satisfiesAssump11_of_integrable_charFun {f : ℝ → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f)
    (hφ : Integrable (charFun (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (f x))) volume) :
    SatisfiesAssump11 f := by
  refine ⟨hf, ?_, hφ⟩
  set μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  set M : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ ∂volume
  have hbound : ∀ z : ℝ, |ProbabilityTheory.sceFourierInv μ z| ≤ M := fun z ↦ by
    rw [ProbabilityTheory.sceFourierInv_def, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
    congr 1; funext t
    rw [norm_mul, show -(t : ℂ) * (z : ℂ) * Complex.I = (((-(t * z) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hae := ProbabilityTheory.ae_eq_sceFourierInv hf.nonneg hf.integrable hφ
  refine (hf.integrable.const_mul M).mono' ((hf.integrable.aestronglyMeasurable.pow 2)) ?_
  filter_upwards [hae] with x hx
  have hfx_le : f x ≤ M := by
    have h1 := hbound x
    rw [← hx, abs_of_nonneg (hf.nonneg x)] at h1
    exact h1
  rw [Real.norm_of_nonneg (sq_nonneg (f x)), sq, mul_comm M (f x)]
  exact mul_le_mul_of_nonneg_left hfx_le (hf.nonneg x)

/-- Repaired low-pass cutoff rate condition: `T n → ∞`, `T n / √n → 0`, and
`∑ exp(-c n / (T_n^2 + 1)) < ∞` for all `c > 0`. -/
def SatisfiesAssump12 (T : ℕ → ℝ) : Prop :=
  Tendsto T atTop atTop ∧
    Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)))

/-- Definitional characterization of `SatisfiesAssump12`. -/
theorem satisfiesAssump12_def (T : ℕ → ℝ) :
    SatisfiesAssump12 T ↔
      Tendsto T atTop atTop ∧
        Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0) ∧
        ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1))) :=
  Iff.rfl

/-- Simp characterization of `SatisfiesAssump12`. -/
@[simp, grind =]
theorem satisfiesAssump12_iff {T : ℕ → ℝ} :
    SatisfiesAssump12 T ↔
      Tendsto T atTop atTop ∧
        Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0) ∧
        ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1))) :=
  Iff.rfl

theorem SatisfiesAssump12.tendsto_atTop {T : ℕ → ℝ} (hT : SatisfiesAssump12 T) :
    Tendsto T atTop atTop :=
  hT.1

theorem SatisfiesAssump12.tendsto_div_sqrt {T : ℕ → ℝ} (hT : SatisfiesAssump12 T) :
    Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0) :=
  hT.2.1

theorem SatisfiesAssump12.summable_exp {T : ℕ → ℝ} (hT : SatisfiesAssump12 T) {c : ℝ}
    (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1))) :=
  hT.2.2 c hc

/-- Under `SatisfiesAssump12 T`, the low-pass band `[-T n, T n]` has Lebesgue volume tending to
infinity (`V([-T_n, T_n]) → ∞`). -/
theorem SatisfiesAssump12.tendsto_volumeReal_Icc {T : ℕ → ℝ} (hT : SatisfiesAssump12 T) :
    Tendsto (fun n : ℕ ↦ volume.real (Icc (-T n) (T n))) atTop atTop := by
  have h2T : Tendsto (fun n : ℕ ↦ 2 * T n) atTop atTop :=
    hT.tendsto_atTop.const_mul_atTop (by norm_num)
  refine h2T.congr' ?_
  filter_upwards [hT.tendsto_atTop.eventually_ge_atTop (0 : ℝ)] with n hn
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Under `SatisfiesAssump12 T`, `V([-T_n, T_n]) / √n → 0`. -/
theorem SatisfiesAssump12.tendsto_volumeReal_Icc_div_sqrt {T : ℕ → ℝ} (hT : SatisfiesAssump12 T) :
    Tendsto (fun n : ℕ ↦ volume.real (Icc (-T n) (T n)) / Real.sqrt n) atTop (𝓝 0) := by
  have h2T : Tendsto (fun n : ℕ ↦ 2 * (T n / Real.sqrt n)) atTop (𝓝 0) := by
    simpa using hT.tendsto_div_sqrt.const_mul 2
  refine h2T.congr' ?_
  filter_upwards [hT.tendsto_atTop.eventually_ge_atTop (0 : ℝ)] with n hn
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Continuity of `f` on `ℝ`. -/
def SatisfiesAssump13 (f : ℝ → ℝ) : Prop :=
  Continuous f

/-- Definitional characterization of `SatisfiesAssump13`. -/
theorem satisfiesAssump13_def (f : ℝ → ℝ) : SatisfiesAssump13 f ↔ Continuous f :=
  Iff.rfl

/-- Simp characterization of `SatisfiesAssump13`. -/
@[simp, grind =]
theorem satisfiesAssump13_iff {f : ℝ → ℝ} : SatisfiesAssump13 f ↔ Continuous f :=
  Iff.rfl

theorem SatisfiesAssump13.continuous {f : ℝ → ℝ} (hf : SatisfiesAssump13 f) : Continuous f :=
  hf

end Assumptions

/-! ### 3. Strong consistency and concrete standard Gaussian witness -/

section StrongConsistency

/-- Under `SatisfiesAssump11`, `SatisfiesAssump12`, and i.i.d. sampling from density `f`, for
`P`-almost every `ω`, `sceEstimator T (fun k ↦ X k ω) n z → f z` for Lebesgue-almost every
`z : ℝ`. -/
theorem sceEstimator_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f : ℝ → ℝ}
    (h11 : SatisfiesAssump11 f)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {T : ℕ → ℝ} (h12 : SatisfiesAssump12 T) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂volume,
      Tendsto (fun n : ℕ ↦ sceEstimator T (fun k ↦ X k ω) n z) atTop (𝓝 (f z)) := by
  simpa only [sceEstimator_def, sceFilterSeq_def] using
    ProbabilityTheory.tendsto_sceDensity_ae hX hindep hident h11.nonneg h11.integrable hmap
      h11.integrable_charFun h12.tendsto_atTop h12.tendsto_div_sqrt
      (fun _ hc ↦ h12.summable_exp hc)

/-- Under `SatisfiesAssump11` and `SatisfiesAssump12`, almost surely
`sceEstimator T (fun k ↦ X k ω) n z → f z` simultaneously at every continuity point `z` of `f`.
-/
theorem sceEstimator_tendsto_ae_of_continuousAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f : ℝ → ℝ}
    (h11 : SatisfiesAssump11 f)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {T : ℕ → ℝ} (h12 : SatisfiesAssump12 T) :
    ∀ᵐ ω ∂P, ∀ z : ℝ, ContinuousAt f z →
      Tendsto (fun n : ℕ ↦ sceEstimator T (fun k ↦ X k ω) n z) atTop (𝓝 (f z)) := by
  simpa only [sceEstimator_def, sceFilterSeq_def] using
    ProbabilityTheory.tendsto_sceDensity_ae_of_continuousAt hX hindep hident h11.nonneg
      h11.integrable hmap h11.integrable_charFun h12.tendsto_atTop h12.tendsto_div_sqrt
      (fun _ hc ↦ h12.summable_exp hc)

/-- Under `SatisfiesAssump11`, `SatisfiesAssump12`, `SatisfiesAssump13`, and i.i.d. sampling from
density `f`, `⨆ z : ℝ, |sceEstimator T (fun k ↦ X k ω) n z - f z| → 0` `P`-almost surely. -/
theorem sceEstimator_uniform_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f : ℝ → ℝ}
    (h11 : SatisfiesAssump11 f) (h13 : SatisfiesAssump13 f)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {T : ℕ → ℝ} (h12 : SatisfiesAssump12 T) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ⨆ z : ℝ, |sceEstimator T (fun k ↦ X k ω) n z - f z|) atTop (𝓝 0) := by
  simpa only [sceEstimator_def, sceFilterSeq_def] using
    ProbabilityTheory.tendsto_iSup_abs_sceDensity_sub_ae hX hindep hident h11.nonneg
      h11.integrable h13.continuous hmap h11.integrable_charFun h12.tendsto_atTop
      h12.tendsto_div_sqrt (fun _ hc ↦ h12.summable_exp hc)

/-- Standard normal density `gaussianPDFReal 0 1` satisfies `SatisfiesAssump11`. -/
theorem satisfiesAssump11_gaussianPDFReal_zero_one :
    SatisfiesAssump11 (gaussianPDFReal 0 1) := by
  have h_pdf : InformationTheory.IsProbabilityDensity (gaussianPDFReal 0 1) :=
    ⟨gaussianPDFReal_nonneg 0 1, integrable_gaussianPDFReal 0 1,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩
  have hφ : Integrable
      (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x))) volume := by
    have heq : (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) =
        gaussianReal 0 1 := (gaussianReal_of_var_ne_zero 0 one_ne_zero).symm
    rw [heq]
    have hchar : charFun (gaussianReal 0 1) = fun t : ℝ ↦
        Complex.exp (-(1 / 2 : ℝ) * (t : ℂ) ^ 2) := funext fun t ↦ by
      rw [charFun_gaussianReal]; congr 1; push_cast; ring
    rw [hchar]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.mono'
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(1 / 2 : ℝ) * (t : ℂ) ^ 2)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [show -(1 / 2 : ℝ) * (t : ℂ) ^ 2 = ((-(1 / 2 : ℝ) * t ^ 2 : ℝ) : ℂ) by
            push_cast; ring,
          Complex.norm_exp_ofReal, Real.norm_of_nonneg (Real.exp_pos _).le])
  exact satisfiesAssump11_of_integrable_charFun h_pdf hφ

/-- Standard normal density `gaussianPDFReal 0 1` satisfies `SatisfiesAssump13`. -/
theorem satisfiesAssump13_gaussianPDFReal_zero_one :
    SatisfiesAssump13 (gaussianPDFReal 0 1) := by
  rw [satisfiesAssump13_iff]
  have hfun : (gaussianPDFReal 0 1 : ℝ → ℝ) = fun x ↦
      (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / 2) := funext fun x ↦ by
    simp [gaussianPDFReal_def]
  rw [hfun]
  fun_prop

/-- Low-pass cutoff `T n = (n : ℝ) ^ (1 / 4 : ℝ)` satisfies `SatisfiesAssump12`. -/
theorem satisfiesAssump12_rpow_quarter :
    SatisfiesAssump12 (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) := by
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  · have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [T]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
    congr 1; norm_num
  · intro c hc
    have h_dom : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-2 : ℝ))) := by
      have h1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
        ((Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)).comp_injective
          Nat.succ_injective
      refine h1.congr fun n ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity)]
    have h_lim : Tendsto (fun n : ℕ ↦
        Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)) / (((n : ℝ) + 1) ^ (-2 : ℝ))) atTop (𝓝 0) := by
      have h_pow : Tendsto (fun x : ℝ ↦ x ^ 4 * Real.exp (-((c / 2) * x))) atTop (𝓝 0) := by
        have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
          (tendsto_const_mul_atTop_of_pos (half_pos hc) |>.mpr tendsto_id)
        have hmul : Tendsto (fun x : ℝ ↦ (c / 2) ^ (-4 : ℤ) *
            (((c / 2) * x) ^ 4 * Real.exp (-((c / 2) * x)))) atTop (𝓝 0) := by
          simpa using ht.const_mul ((c / 2) ^ (-4 : ℤ))
        refine hmul.congr fun x ↦ ?_
        have hc0 : c / 2 ≠ 0 := (half_pos hc).ne'
        rw [mul_pow, zpow_neg]
        norm_cast
        field_simp [hc0]
      have h_sqrt_lim : Tendsto (fun n : ℕ ↦
          Real.sqrt n ^ 4 * Real.exp (-((c / 2) * Real.sqrt n))) atTop (𝓝 0) :=
        h_pow.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg (Real.exp_pos _).le (by positivity)) ?_
        (by simpa using h_sqrt_lim.const_mul 4)
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hT2 : (T n) ^ 2 = Real.sqrt n := by
        dsimp only [T]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
        congr 1; norm_num
      have hT2_le : (T n) ^ 2 + 1 ≤ 2 * Real.sqrt n := by
        rw [hT2]
        linarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)]
      have hexp_le : Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)) ≤
          Real.exp (-((c / 2) * Real.sqrt n)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [show -c * (n : ℝ) / ((T n) ^ 2 + 1) = -(c * (n : ℝ) / ((T n) ^ 2 + 1)) by ring,
          neg_le_neg_iff, le_div_iff₀ (by positivity)]
        calc (c / 2) * Real.sqrt n * ((T n) ^ 2 + 1)
            ≤ (c / 2) * Real.sqrt n * (2 * Real.sqrt n) := by gcongr
          _ = c * (Real.sqrt n * Real.sqrt n) := by ring
          _ = c * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      have hrhs_le : (((n : ℝ) + 1) ^ (-2 : ℝ))⁻¹ ≤ 4 * (Real.sqrt n) ^ 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, inv_inv]
        have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
        have h2 : ((Real.sqrt n) ^ 4) = (n : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hn_pos.le]
        rw [h2]
        nlinarith
      calc Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)) / (((n : ℝ) + 1) ^ (-2 : ℝ))
          = Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)) * ((((n : ℝ) + 1) ^ (-2 : ℝ))⁻¹) :=
            div_eq_mul_inv _ _
        _ ≤ Real.exp (-((c / 2) * Real.sqrt n)) * (4 * (Real.sqrt n) ^ 4) :=
            mul_le_mul hexp_le hrhs_le (by positivity) (by positivity)
        _ = 4 * (Real.sqrt n ^ 4 * Real.exp (-((c / 2) * Real.sqrt n))) := by ring
    obtain ⟨N : ℕ, hN⟩ := (Metric.tendsto_atTop.mp h_lim) 1 zero_lt_one
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
      (h_dom.comp_injective (add_left_injective N))
    have hm := hN (m + N) (Nat.le_add_left N m)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))] at hm
    exact (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mp hm.le

/-- Concrete non-degenerate witness: an i.i.d. standard Gaussian sequence on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ gaussianReal 0 1))` with cutoff `T n = n ^ (1 / 4)`
jointly satisfies `SatisfiesAssump11`, `SatisfiesAssump12`, `SatisfiesAssump13`, and uniform
almost sure convergence of `sceEstimator`. -/
theorem exists_iid_gaussian_sceEstimator_consistency :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
    IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      P.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) ∧
      SatisfiesAssump11 (gaussianPDFReal 0 1) ∧
      SatisfiesAssump12 T ∧
      SatisfiesAssump13 (gaussianPDFReal 0 1) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        ⨆ z : ℝ, |sceEstimator T (fun k ↦ X k ω) n z - gaussianPDFReal 0 1 z|)
        atTop (𝓝 0) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hmap : P.map (X 0) =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [Measure.infinitePi_map_eval, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl
  have h11 := satisfiesAssump11_gaussianPDFReal_zero_one
  have h12 := satisfiesAssump12_rpow_quarter
  have h13 := satisfiesAssump13_gaussianPDFReal_zero_one
  have hcons := sceEstimator_uniform_tendsto_ae (fun k ↦ (hX_meas k).aemeasurable) hindep
    hident h11 h13 hmap h12
  exact ⟨hP_prob, hindep, hident, hmap, h11, h12, h13, hcons⟩

end StrongConsistency

end Papers.arxiv_2311_04696
