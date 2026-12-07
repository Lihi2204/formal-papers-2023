module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.PeriodicApprox
public import PaperLib.Probability.Gaussian.ContinuousModification
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Gaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Probability.StochasticProcess.ContinuousGaussianMoments
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Continuous-Path Periodic Gaussian Measure on $C([0,1]^d, \mathbb{R})$

Constructs the centered Gaussian Borel probability measure $\mu_d$ on $C([0,1]^d, \mathbb{R})$
with real periodic covariance kernel $K_d^\omega(\mathbf{x}, \mathbf{y}) =
\sum_{\mathbf{h} \in \mathbb{Z}^d} \omega(\mathbf{h})^{-2} \cos(2\pi \mathbf{h} \cdot
(\mathbf{x} - \mathbf{y}))$, proves that any centered continuous-path Gaussian process on a
compact second-countable locally compact space defines an `IsGaussian` Borel measure on
$C(T, \mathbb{R})$, and proves existence and uniqueness of the centered Gaussian Borel probability
measure on $C([0,1]^d, \mathbb{R})$ with covariance kernel `periodicRealKernelOnCube d ω`.

## Main declarations

* `Papers.arxiv_2304_14748.UnitCube`: unit cube $[0, 1]^d$ (`Fin d → unitInterval`).
* `Papers.arxiv_2304_14748.periodicRealKernel`,
  `Papers.arxiv_2304_14748.periodicRealKernelOnCube`: real periodic covariance kernel $K_d^\omega$.
* `Papers.arxiv_2304_14748.isGaussian_of_isMeanCovGaussianProcess`: every centered continuous-path
  Gaussian process on $C(T, \mathbb{R})$ is `IsGaussian`.
* `Papers.arxiv_2304_14748.exists_periodicGaussianMeasure`,
  `Papers.arxiv_2304_14748.periodicGaussianMeasure_unique`: existence and uniqueness of the
  centered Gaussian Borel probability measure on $C([0,1]^d, \mathbb{R})$.

## Source correspondence

Supports Section 5 (`main.tex:1278-1344`) of `arXiv:2304.14748v1`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate ProbabilityTheory unitInterval

namespace Papers.arxiv_2304_14748

/-! ### 1. Domain $[0,1]^d$ and Real Periodic Covariance Kernel -/

section RealKernel

/-- The $d$-dimensional unit cube $[0, 1]^d := \mathrm{Fin}\,d \to [0, 1]$. -/
abbrev UnitCube (d : ℕ) : Type := Fin d → I

private lemma summable_periodicRealKernel_terms (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (x y : Fin d → ℝ) :
    Summable fun h : Fin d → ℤ ↦
      (ω h ^ 2)⁻¹ * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j)) := by
  refine Summable.of_norm_bounded hω_sum.1 fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
  exact mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) (Real.abs_cos_le_one _)

/-- Real periodic covariance kernel
$K_d^\omega(\mathbf{x}, \mathbf{y}) = \sum_{\mathbf{h} \in \mathbb{Z}^d}
\omega(\mathbf{h})^{-2} \cos(2\pi \mathbf{h} \cdot (\mathbf{x} - \mathbf{y}))$ on
$\mathbb{R}^d$. -/
noncomputable def periodicRealKernel (d : ℕ) (ω : (Fin d → ℤ) → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑' h : Fin d → ℤ,
    (ω h ^ 2)⁻¹ * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j))

/-- Real periodic covariance kernel restricted to $[0, 1]^d$. -/
noncomputable def periodicRealKernelOnCube (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    (x y : UnitCube d) : ℝ :=
  periodicRealKernel d ω (fun j ↦ (x j : ℝ)) (fun j ↦ (y j : ℝ))

/-- Definitional unfolding of `periodicRealKernel`. -/
theorem periodicRealKernel_def (d : ℕ) (ω : (Fin d → ℤ) → ℝ) (x y : Fin d → ℝ) :
    periodicRealKernel d ω x y =
      ∑' h : Fin d → ℤ,
        (ω h ^ 2)⁻¹ * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j)) := by
  rfl

/-- Definitional unfolding of `periodicRealKernelOnCube`. -/
theorem periodicRealKernelOnCube_def (d : ℕ) (ω : (Fin d → ℤ) → ℝ) (x y : UnitCube d) :
    periodicRealKernelOnCube d ω x y =
      ∑' h : Fin d → ℤ,
        (ω h ^ 2)⁻¹ *
          Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * ((x j : ℝ) - (y j : ℝ))) := by
  rfl

private lemma periodicRealKernel_eq_complex (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h) (x y : Fin d → ℝ) :
    (periodicRealKernel d ω x y : ℂ) =
      ∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
        UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle)) := by
  have hsumC : Summable fun h : Fin d → ℤ ↦
      (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
        UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle)) := by
    refine Summable.of_norm_bounded hω_sum.1 fun h ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (sq_nonneg _)), norm_mFourier_apply, mul_one]
  have hre : (∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
      UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))) =
      (((∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ *
        (UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))).re) : ℝ) : ℂ) := by
    have hconj := (Equiv.neg (Fin d → ℤ)).tsum_eq (fun h : Fin d → ℤ ↦
      (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
        UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle)))
    have hterm (h : Fin d → ℤ) :
        (((ω (-h) ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier (-h) (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle)) =
        star ((((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))) := by
      rw [hω_sym h, UnitAddTorus.mFourier_neg, star_mul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def, mul_comm]
    have hconj' : (∑' h : Fin d → ℤ, star ((((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
        UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle)))) =
        ∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle)) := by
      simpa only [Equiv.neg_apply, hterm] using hconj
    have heq_star : star (∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
        UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))) =
        ∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle)) := by
      calc star (∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
              UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle)))
          = ∑' h : Fin d → ℤ, star ((((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
              UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))) := by
              simp only [Complex.star_def, Complex.conj_tsum]
        _ = _ := hconj'
    have him : (∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
        UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))).im = 0 := by
      have h1 := congrArg Complex.im heq_star
      simp only [Complex.star_def, Complex.conj_im] at h1
      linarith
    have hre' : (∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
        UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))).re =
        ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ *
          (UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))).re := by
      change Complex.reCLM (∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))) = _
      rw [Complex.reCLM.map_tsum hsumC]
      refine tsum_congr fun h ↦ ?_
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    apply Complex.ext
    · rw [Complex.ofReal_re, hre']
    · rw [Complex.ofReal_im, him]
  rw [hre]
  congr 1
  refine tsum_congr fun h ↦ ?_
  congr 1
  have hprod : (UnitAddTorus.mFourier h (fun j ↦ ((x j - y j : ℝ) : UnitAddCircle))) =
      Complex.exp (((2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j - y j) : ℝ) : ℂ) *
        Complex.I) := by
    change (∏ j : Fin d, fourier (h j) ((x j - y j : ℝ) : UnitAddCircle)) = _
    simp only [fourier_coe_apply]
    rw [← Complex.exp_sum]
    refine congrArg Complex.exp ?_
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod, Complex.exp_ofReal_mul_I_re]

/-- Identification of `periodicRealKernelOnCube` with the reproducing kernel of
`PeriodicSobolevSpace d ω` when `ω` is symmetric (`ω (-h) = ω h`). -/
theorem periodicRealKernelOnCube_eq_kernel (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h) (x y : UnitCube d) :
    (periodicRealKernelOnCube d ω x y : ℂ) =
      RKHS.kernel (PeriodicSobolevSpace d ω)
        (fun j ↦ ((x j : ℝ) : UnitAddCircle))
        (fun j ↦ ((y j : ℝ) : UnitAddCircle)) 1 := by
  rw [periodicRealKernelOnCube, periodicRealKernel_eq_complex d ω hω_sym,
    UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum]
  refine tsum_congr fun h ↦ ?_
  have hsub : (fun j : Fin d ↦ ((x j - y j : ℝ) : UnitAddCircle)) =
      (fun j ↦ ((x j : ℝ) : UnitAddCircle)) - (fun j ↦ ((y j : ℝ) : UnitAddCircle)) := by
    ext j
    simp [QuotientAddGroup.mk_sub]
  rw [hsub]
  push_cast
  rfl

private lemma isCovarianceKernel_periodicRealKernel (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    ProbabilityTheory.IsCovarianceKernel (periodicRealKernel d ω) := fun S ↦ by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ ?_) fun c ↦ ?_
  · simp only [Matrix.of_apply, star_trivial]
    refine tsum_congr fun h ↦ ?_
    congr 1
    rw [← Real.cos_neg, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine congrArg (2 * Real.pi * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  · have hsum_term (i j : S) : Summable fun h : Fin d → ℤ ↦
        c i * c j * ((ω h ^ 2)⁻¹ *
          Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * (i.1 k - j.1 k))) :=
      (summable_periodicRealKernel_terms d ω i.1 j.1).mul_left _
    have hquad : dotProduct (star c)
          (Matrix.mulVec (Matrix.of fun i j : S ↦ periodicRealKernel d ω i.1 j.1) c) =
        ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ *
          ((∑ i : S, c i * Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * i.1 k)) ^ 2 +
            (∑ i : S, c i * Real.sin (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * i.1 k)) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      simp_rw [show ∀ i j : S, c i * (periodicRealKernel d ω i.1 j.1 * c j) =
          c i * c j * periodicRealKernel d ω i.1 j.1 by intro i j; ring]
      simp_rw [periodicRealKernel, ← tsum_mul_left]
      have hinner (i : S) : (∑ j : S, ∑' h : Fin d → ℤ, c i * c j * ((ω h ^ 2)⁻¹ *
            Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * (i.1 k - j.1 k)))) =
          ∑' h : Fin d → ℤ, ∑ j : S, c i * c j * ((ω h ^ 2)⁻¹ *
            Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * (i.1 k - j.1 k))) :=
        (Summable.tsum_finsetSum (fun j _ ↦ hsum_term i j)).symm
      simp_rw [hinner]
      rw [← Summable.tsum_finsetSum (fun i _ ↦ summable_sum fun j _ ↦ hsum_term i j)]
      refine tsum_congr fun h ↦ ?_
      have htrig (i j : S) :
          Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * (i.1 k - j.1 k)) =
            Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * i.1 k) *
              Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * j.1 k) +
            Real.sin (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * i.1 k) *
              Real.sin (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * j.1 k) := by
        rw [← Real.cos_sub]
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      simp_rw [htrig]
      simp_rw [show ∀ i j : S, c i * c j * ((ω h ^ 2)⁻¹ *
          (Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * i.1 k) *
            Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * j.1 k) +
          Real.sin (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * i.1 k) *
            Real.sin (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * j.1 k))) =
          (ω h ^ 2)⁻¹ *
            ((c i * Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * i.1 k)) *
              (c j * Real.cos (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * j.1 k)) +
            (c i * Real.sin (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * i.1 k)) *
              (c j * Real.sin (2 * Real.pi * ∑ k : Fin d, (h k : ℝ) * j.1 k))) by
        intro i j; ring]
      simp_rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hquad]
    exact tsum_nonneg fun h ↦
      mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma abs_sin_le_abs_rpow {t γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    |Real.sin t| ≤ |t| ^ γ := by
  by_cases ht : |t| ≤ 1
  · calc |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
      _ = |t| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |t| ^ γ := by
        by_cases ht0 : |t| = 0
        · simp [ht0, hγ0.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht0)) ht hγ1
  · push Not at ht
    exact (Real.abs_sin_le_one t).trans (Real.one_le_rpow ht.le hγ0.le)

private lemma abs_sin_fin_sum_le {d : ℕ} (f : Fin d → ℝ) :
    |Real.sin (∑ j : Fin d, f j)| ≤ ∑ j : Fin d, |Real.sin (f j)| := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Real.sin_add]
    calc |Real.sin (f 0) * Real.cos (∑ i : Fin n, f i.succ) +
          Real.cos (f 0) * Real.sin (∑ i : Fin n, f i.succ)|
        ≤ |Real.sin (f 0) * Real.cos (∑ i : Fin n, f i.succ)| +
          |Real.cos (f 0) * Real.sin (∑ i : Fin n, f i.succ)| := abs_add_le _ _
      _ = |Real.sin (f 0)| * |Real.cos (∑ i : Fin n, f i.succ)| +
          |Real.cos (f 0)| * |Real.sin (∑ i : Fin n, f i.succ)| := by rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (f 0)| * 1 + 1 * |Real.sin (∑ i : Fin n, f i.succ)| := by
          gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _]
      _ = |Real.sin (f 0)| + |Real.sin (∑ i : Fin n, f i.succ)| := by ring
      _ ≤ |Real.sin (f 0)| + ∑ i : Fin n, |Real.sin (f i.succ)| := by
          gcongr; exact ih (fun i ↦ f i.succ)
      _ = ∑ j : Fin (n + 1), |Real.sin (f j)| := (Fin.sum_univ_succ fun j ↦ |Real.sin (f j)|).symm

private lemma periodicRealKernel_increment_le (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hsum_reg : Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    ∃ C ≥ 0, ∀ u v : Fin d → ℝ,
      periodicRealKernel d ω u u + periodicRealKernel d ω v v - 2 * periodicRealKernel d ω u v ≤
        C * dist u v ^ (2 * γ) := by
  let S := ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)
  have hS : 0 ≤ S := tsum_nonneg fun h ↦
    mul_nonneg (inv_nonneg.2 (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨4 * (d : ℝ) * Real.pi ^ (2 * γ) * S, by positivity, fun u v ↦ ?_⟩
  have hdiff : periodicRealKernel d ω u u + periodicRealKernel d ω v v -
      2 * periodicRealKernel d ω u v =
      ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ *
        (4 * Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) ^ 2) := by
    have h1 := summable_periodicRealKernel_terms d ω u u
    have h2 := summable_periodicRealKernel_terms d ω v v
    have h3 := (summable_periodicRealKernel_terms d ω u v).mul_left 2
    rw [periodicRealKernel, periodicRealKernel, periodicRealKernel, ← tsum_mul_left,
      ← h1.tsum_add h2, ← (h1.add h2).tsum_sub h3]
    refine tsum_congr fun h ↦ ?_
    have hdiag (w : Fin d → ℝ) :
        Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (w j - w j)) = 1 := by
      simp
    rw [hdiag u, hdiag v]
    have hcos : Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) =
        1 - 2 * Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) ^ 2 := by
      rw [show 2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j) =
          2 * (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) by ring, Real.cos_two_mul',
        Real.cos_sq']
      ring
    rw [hcos]
    ring
  rw [hdiff]
  have hpt (h : Fin d → ℤ) :
      (ω h ^ 2)⁻¹ * (4 * Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) ^ 2) ≤
        (4 * (d : ℝ) * Real.pi ^ (2 * γ) * dist u v ^ (2 * γ)) *
          ((ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) := by
    have hsin : Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) ^ 2 ≤
        (d : ℝ) * Real.pi ^ (2 * γ) * dist u v ^ (2 * γ) * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ) := by
      have habs : |Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j))| ≤
          ∑ j : Fin d, (Real.pi * |(h j : ℝ)| * dist u v) ^ γ := by
        rw [Finset.mul_sum]
        calc |Real.sin (∑ j : Fin d, Real.pi * ((h j : ℝ) * (u j - v j)))|
            ≤ ∑ j : Fin d, |Real.sin (Real.pi * ((h j : ℝ) * (u j - v j)))| :=
              abs_sin_fin_sum_le _
          _ ≤ ∑ j : Fin d, |Real.pi * ((h j : ℝ) * (u j - v j))| ^ γ :=
              Finset.sum_le_sum fun j _ ↦ abs_sin_le_abs_rpow hγ0 hγ1
          _ ≤ ∑ j : Fin d, (Real.pi * |(h j : ℝ)| * dist u v) ^ γ := by
              refine Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hγ0.le
              calc |Real.pi * ((h j : ℝ) * (u j - v j))|
                  = Real.pi * (|(h j : ℝ)| * |u j - v j|) := by
                    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
                _ = Real.pi * |(h j : ℝ)| * dist (u j) (v j) := by rw [Real.dist_eq, mul_assoc]
                _ ≤ Real.pi * |(h j : ℝ)| * dist u v := by gcongr; exact dist_le_pi_dist u v j
      have hsq : Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) ^ 2 ≤
          (∑ j : Fin d, (Real.pi * |(h j : ℝ)| * dist u v) ^ γ) ^ 2 := by
        rw [← sq_abs (Real.sin _)]
        exact sq_le_sq'
          (by linarith [abs_nonneg (Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)))])
          habs
      have hcs : (∑ j : Fin d, (Real.pi * |(h j : ℝ)| * dist u v) ^ γ) ^ 2 ≤
          (d : ℝ) * ∑ j : Fin d, ((Real.pi * |(h j : ℝ)| * dist u v) ^ γ) ^ 2 := by
        have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ (Real.pi * |(h j : ℝ)| * dist u v) ^ γ)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs'
        exact hcs'
      refine hsq.trans (hcs.trans_eq ?_)
      have hterm_sq (j : Fin d) :
          ((Real.pi * |(h j : ℝ)| * dist u v) ^ γ) ^ 2 =
            Real.pi ^ (2 * γ) * dist u v ^ (2 * γ) * |(h j : ℝ)| ^ (2 * γ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by positivity) dist_nonneg, Real.mul_rpow Real.pi_pos.le (abs_nonneg _)]
        have h2γ : γ * (2 : ℕ) = 2 * γ := by norm_num; ring
        rw [h2γ]
        ring
      simp_rw [hterm_sq, ← Finset.mul_sum]
      ring
    calc (ω h ^ 2)⁻¹ * (4 * Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) ^ 2)
        ≤ (ω h ^ 2)⁻¹ * (4 * ((d : ℝ) * Real.pi ^ (2 * γ) * dist u v ^ (2 * γ) *
            ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ))) := by
          gcongr
      _ = (4 * (d : ℝ) * Real.pi ^ (2 * γ) * dist u v ^ (2 * γ)) *
            ((ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) := by ring
  have hsumL : Summable fun h : Fin d → ℤ ↦
      (ω h ^ 2)⁻¹ * (4 * Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun h ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (by positivity))
      (fun h ↦ mul_le_mul_of_nonneg_left (by
        have hs1 := Real.sin_sq_le_one (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j))
        linarith) (inv_nonneg.2 (sq_nonneg _))) (hω_sum.1.mul_right 4)
  calc (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ *
          (4 * Real.sin (Real.pi * ∑ j : Fin d, (h j : ℝ) * (u j - v j)) ^ 2))
      ≤ ∑' h : Fin d → ℤ, (4 * (d : ℝ) * Real.pi ^ (2 * γ) * dist u v ^ (2 * γ)) *
          ((ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :=
        hsumL.tsum_le_tsum hpt (hsum_reg.mul_left _)
    _ = (4 * (d : ℝ) * Real.pi ^ (2 * γ) * S) * dist u v ^ (2 * γ) := by
        rw [tsum_mul_left]; ring

end RealKernel

/-! ### 2. `IsGaussian` for Centered Continuous-Path Gaussian Processes -/

section ContinuousPathGaussian

private lemma norm_exp_mul_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · have hn : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
      simpa [Complex.norm_real, Complex.norm_I] using hθ
    have h1 := Complex.norm_exp_sub_one_sub_id_le hn
    have hsq : ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 := by
      simp [Complex.norm_real, Complex.norm_I]
    rw [hsq] at h1
    linarith [sq_nonneg θ]
  · push Not at hθ
    have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hθ_norm : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
      simp [Complex.norm_real, Complex.norm_I]
    have htri : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤
        ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ + ‖(θ : ℂ) * Complex.I‖ := by
      calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
          ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ :=
            norm_sub_le _ _
        _ ≤ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + ‖(θ : ℂ) * Complex.I‖ := by
            gcongr
            exact norm_sub_le _ _
    rw [hexp, norm_one, hθ_norm] at htri
    have hsq : 1 ≤ θ ^ 2 := by
      have h1 : 1 ≤ |θ| ^ 2 := by nlinarith [abs_nonneg θ]
      simpa [sq_abs] using h1
    have hlin : |θ| ≤ θ ^ 2 := by
      have h1 : |θ| ≤ |θ| ^ 2 := by nlinarith [abs_nonneg θ]
      simpa [sq_abs] using h1
    linarith

private lemma tendsto_two_pow_mul_exp_sub_one_sub (t x : ℝ) :
    Tendsto (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) *
        (Complex.exp (((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) - 1 -
          ((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (-((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ))) := by
  let u : ℕ → ℝ := fun n ↦ t / (Real.sqrt 2) ^ n * x
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have hpow : Tendsto (fun n : ℕ ↦ (Real.sqrt 2) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hsqrt_gt
    have hinv : Tendsto (fun n : ℕ ↦ t / (Real.sqrt 2) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    simpa [u] using hinv.mul_const x
  have hcos_lim : Tendsto (fun θ : ℝ ↦ (Real.cos θ - 1) / θ ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    have hsin_lim : Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [div_eq_inv_mul] using hd
    have hhalf : Tendsto (fun θ : ℝ ↦ (Real.sin (θ / 2) / (θ / 2)) ^ 2 * (-1 / 2))
        (𝓝[≠] 0) (𝓝 (1 ^ 2 * (-1 / 2))) := by
      have hcont : Continuous (fun θ : ℝ ↦ θ / 2) := continuous_id.div_const 2
      have hdiv : Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(hcont.tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ ≠ 0)
        simp [hθ]
      exact ((hsin_lim.comp hdiv).pow 2).mul_const (-1 / 2)
    rw [one_pow, one_mul] at hhalf
    refine hhalf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ ≠ 0)
    have hcos2 : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
      linarith
    rw [hcos2]
    field_simp [hθ]
  have hsin_lim2 : Tendsto (fun θ : ℝ ↦ (Real.sin θ - θ) / θ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hbound : ∀ θ : ℝ, θ ≠ 0 → ‖(Real.sin θ - θ) / θ ^ 2‖ ≤ |θ| := by
      intro θ hθ
      have h1 : |Real.sin θ - θ| ≤ |θ| ^ 3 / 2 := by
        have hderiv : ∀ y : ℝ, |y| ≤ |θ| → |Real.cos y - 1| ≤ y ^ 2 / 2 := by
          intro y _
          have h := Real.cos_two_mul' (y / 2)
          rw [show 2 * (y / 2) = y by ring, Real.cos_sq'] at h
          have hsin : Real.sin (y / 2) ^ 2 ≤ (y / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (y / 2)), ← sq_abs (y / 2)]
            exact sq_le_sq'
              (by linarith [abs_nonneg (Real.sin (y / 2)), Real.abs_sin_le_abs (x := y / 2)])
              (Real.abs_sin_le_abs)
          rw [abs_of_nonpos (sub_nonpos.2 (Real.cos_le_one y))]
          linarith
        have hmvt : ∃ c ∈ Set.Icc (min 0 θ) (max 0 θ),
            |Real.sin θ - θ| = |(Real.cos c - 1) * (θ - 0)| := by
          by_cases h0θ : 0 ≤ θ
          · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun y ↦ Real.sin y - y)
              (fun y ↦ Real.cos y - 1) (lt_of_le_of_ne h0θ (Ne.symm hθ))
              (by fun_prop) (fun y _ ↦ (Real.hasDerivAt_sin y).sub (hasDerivAt_id y))
            refine ⟨c, ?_, ?_⟩
            · rw [min_eq_left h0θ, max_eq_right h0θ]
              exact ⟨hc.1.le, hc.2.le⟩
            · have hslope : Real.cos c - 1 = (Real.sin θ - θ) / θ := by
                calc Real.cos c - 1 = (Real.sin θ - θ - (Real.sin 0 - 0)) / (θ - 0) := hce
                  _ = (Real.sin θ - θ) / θ := by simp
              rw [sub_zero, hslope, abs_mul, abs_div, div_mul_cancel₀ _ (abs_ne_zero.2 hθ)]
          · push Not at h0θ
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun y ↦ Real.sin y - y)
              (fun y ↦ Real.cos y - 1) h0θ
              (by fun_prop) (fun y _ ↦ (Real.hasDerivAt_sin y).sub (hasDerivAt_id y))
            refine ⟨c, ?_, ?_⟩
            · rw [min_eq_right h0θ.le, max_eq_left h0θ.le]
              exact ⟨hc.1.le, hc.2.le⟩
            · have hslope : Real.cos c - 1 = (Real.sin θ - θ) / θ := by
                calc Real.cos c - 1 = (Real.sin 0 - 0 - (Real.sin θ - θ)) / (0 - θ) := hce
                  _ = (Real.sin θ - θ) / θ := by simp; ring
              rw [sub_zero, hslope, abs_mul, abs_div, div_mul_cancel₀ _ (abs_ne_zero.2 hθ)]
        obtain ⟨c, hc, hce⟩ := hmvt
        have hc_abs : |c| ≤ |θ| := by
          rw [abs_le]
          rcases le_total 0 θ with h0θ | hθ0
          · rw [min_eq_left h0θ, max_eq_right h0θ] at hc
            rw [abs_of_nonneg h0θ]
            exact ⟨by linarith [hc.1], hc.2⟩
          · rw [min_eq_right hθ0, max_eq_left hθ0] at hc
            rw [abs_of_nonpos hθ0]
            exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
        rw [hce, sub_zero, abs_mul]
        have hc2 := hderiv c hc_abs
        have hsq_le : c ^ 2 ≤ θ ^ 2 := sq_le_sq.2 hc_abs
        calc |Real.cos c - 1| * |θ|
            ≤ (c ^ 2 / 2) * |θ| := mul_le_mul_of_nonneg_right hc2 (abs_nonneg θ)
          _ ≤ (θ ^ 2 / 2) * |θ| := by gcongr
          _ = |θ| ^ 3 / 2 := by rw [← sq_abs θ]; ring
      rw [Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_ne_zero hθ)]
      calc |Real.sin θ - θ| ≤ |θ| ^ 3 / 2 := h1
        _ ≤ |θ| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg θ) 3]
        _ = |θ| * θ ^ 2 := by rw [← sq_abs θ]; ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_abs : Tendsto (fun θ : ℝ ↦ |θ|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_abs
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ ≠ 0)
    exact hbound θ hθ
  have hC_lim : Tendsto (fun θ : ℝ ↦
      (Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I) / (θ ^ 2 : ℂ))
      (𝓝[≠] 0) (𝓝 (-1 / 2 : ℂ)) := by
    have hre : Tendsto (fun θ : ℝ ↦
        (((Real.cos θ - 1) / θ ^ 2 : ℝ) : ℂ) +
          (((Real.sin θ - θ) / θ ^ 2 : ℝ) : ℂ) * Complex.I) (𝓝[≠] 0)
        (𝓝 (((-1 / 2 : ℝ) : ℂ) + (0 : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hcos_lim).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hsin_lim2).mul_const Complex.I)
    have hre' : Tendsto (fun θ : ℝ ↦
        (((Real.cos θ - 1) / θ ^ 2 : ℝ) : ℂ) +
          (((Real.sin θ - θ) / θ ^ 2 : ℝ) : ℂ) * Complex.I) (𝓝[≠] 0)
        (𝓝 (-1 / 2 : ℂ)) := by
      simpa [zero_mul, add_zero] using hre
    refine hre'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ ≠ 0)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    field_simp [hθ]
    ring
  by_cases htx : t * x = 0
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have hun : u n = 0 := by
      dsimp [u]
      rw [show t / (Real.sqrt 2) ^ n * x = (t * x) / (Real.sqrt 2) ^ n by ring, htx, zero_div]
    have hun' : t / (Real.sqrt 2) ^ n * x = 0 := hun
    have htx2 : t ^ 2 * x ^ 2 / 2 = 0 := by
      rw [show t ^ 2 * x ^ 2 / 2 = (t * x) ^ 2 / 2 by ring, htx]; ring
    simp [hun', htx2]
  · have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ by
      dsimp [u]
      rw [show t / (Real.sqrt 2) ^ n * x = (t * x) / (Real.sqrt 2) ^ n by ring]
      exact div_ne_zero htx (pow_ne_zero _ (Real.sqrt_pos.2 zero_lt_two).ne')
    have hu_within : Tendsto u atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0 (Eventually.of_forall hu_ne)
    have hlim := ((hC_lim.comp hu_within).mul_const ((t ^ 2 * x ^ 2 : ℝ) : ℂ))
    have hval : (-1 / 2 : ℂ) * ((t ^ 2 * x ^ 2 : ℝ) : ℂ) = -((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hun := hu_ne n
    have hpow2 : (((2 ^ n : ℕ) : ℝ)) * (u n) ^ 2 = t ^ 2 * x ^ 2 := by
      dsimp [u]
      rw [mul_pow, div_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt zero_le_two,
        show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n by norm_cast]
      field_simp [pow_ne_zero n (two_ne_zero)]
    have hpow2C : (((2 ^ n : ℕ) : ℂ)) * (u n : ℂ) ^ 2 = ((t ^ 2 * x ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hpow2
    rw [← hpow2C]
    change (Complex.exp ((u n : ℂ) * Complex.I) - 1 - (u n : ℂ) * Complex.I) / (u n : ℂ) ^ 2 *
        (((2 ^ n : ℕ) : ℂ) * (u n : ℂ) ^ 2) =
      ((2 ^ n : ℕ) : ℂ) *
        (Complex.exp ((u n : ℂ) * Complex.I) - 1 - (u n : ℂ) * Complex.I)
    field_simp [Complex.ofReal_ne_zero.2 hun]

private lemma tendsto_one_add_div_two_pow (z : ℕ → ℂ) (L : ℂ)
    (hz : Tendsto z atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 + z n / ((2 ^ n : ℕ) : ℂ)) ^ (2 ^ n)) atTop (𝓝 (Complex.exp L)) := by
  have hlog : Tendsto (fun w : ℂ ↦ (Complex.log (1 + w) - w) / w) (𝓝[≠] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) 1 0 := by
      have h2 := (Complex.hasDerivAt_log
        (by simp : (1 + (0 : ℂ)) ∈ Complex.slitPlane)).comp_const_add 1 (0 : ℂ)
      simpa using h2
    have ht := hd.tendsto_slope_zero
    have hsub : Tendsto (fun w : ℂ ↦ w⁻¹ * Complex.log (1 + w) - 1) (𝓝[≠] 0) (𝓝 0) := by
      simpa [sub_self] using ht.sub_const 1
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    field_simp [hw]
  have hw0 : Tendsto (fun n : ℕ ↦ z n / ((2 ^ n : ℕ) : ℂ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((2 ^ n : ℕ) : ℂ))⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv, Complex.norm_natCast]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two))
    simpa [div_eq_mul_inv] using hz.mul hinv
  have hmul : Tendsto (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * Complex.log (1 + z n / ((2 ^ n : ℕ) : ℂ)))
      atTop (𝓝 L) := by
    let err : ℕ → ℂ := fun n ↦
      if z n = 0 then 0
      else (Complex.log (1 + z n / ((2 ^ n : ℕ) : ℂ)) - z n / ((2 ^ n : ℕ) : ℂ)) /
        (z n / ((2 ^ n : ℕ) : ℂ))
    have herr0 : Tendsto err atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlog ε hε
      rw [Metric.tendsto_atTop] at hw0
      obtain ⟨N, hN⟩ := hw0 δ hδ_pos
      refine ⟨N, fun n hn ↦ ?_⟩
      dsimp only [err]
      split_ifs with hz0
      · simpa using hε
      · have hwn0 : z n / ((2 ^ n : ℕ) : ℂ) ≠ 0 :=
          div_ne_zero hz0 (Nat.cast_ne_zero.2 (pow_ne_zero n two_ne_zero))
        exact hδ hwn0 (hN n hn)
    have hlim : Tendsto (fun n : ℕ ↦ z n * (1 + err n)) atTop (𝓝 (L * (1 + 0))) :=
      hz.mul (tendsto_const_nhds.add herr0)
    rw [add_zero, mul_one] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp only [err]
    split_ifs with hz0
    · simp [hz0]
    · have hwn0 : z n / ((2 ^ n : ℕ) : ℂ) ≠ 0 :=
        div_ne_zero hz0 (Nat.cast_ne_zero.2 (pow_ne_zero n two_ne_zero))
      field_simp [hwn0, Nat.cast_ne_zero.2 (pow_ne_zero n two_ne_zero)]
      ring
  have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp hmul
  refine hexp_lim.congr' ?_
  rw [Metric.tendsto_atTop] at hw0
  obtain ⟨N, hN⟩ := hw0 (1 / 2) (by norm_num)
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have hlt : ‖z n / ((2 ^ n : ℕ) : ℂ)‖ < 1 / 2 := by
    simpa [dist_zero_right] using hN n hn
  have hne : 1 + z n / ((2 ^ n : ℕ) : ℂ) ≠ 0 := by
    intro h0
    have hnorm : ‖z n / ((2 ^ n : ℕ) : ℂ)‖ = 1 := by
      have : z n / ((2 ^ n : ℕ) : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith
  dsimp only [Function.comp_def]
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

/-- **Continuous-path Gaussian processes are Banach-space Gaussian**: any Borel probability measure
$\mu$ on $C(T, \mathbb{R})$ (for compact second-countable locally compact $T$) whose coordinate
evaluations form a centered mean-covariance Gaussian process satisfies
`ProbabilityTheory.IsGaussian μ`. -/
theorem isGaussian_of_isMeanCovGaussianProcess
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T]
    [LocallyCompactSpace T] {K : T → T → ℝ} {μ : Measure C(T, ℝ)}
    [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess (fun t (γ : C(T, ℝ)) ↦ γ t) 0 K μ) :
    ProbabilityTheory.IsGaussian μ := by
  have hgp := hμ.isGaussianProcess
  have hmean : ∀ t : T, ∫ γ : C(T, ℝ), γ t ∂μ = 0 := hμ.integral_eq
  have hmem : MemLp id 2 μ := hgp.memLp_continuousMap (f := id) (by simp)
  have hrot : (μ.prod μ).map (ContinuousLinearMap.rotation (Real.pi / 4)) = μ.prod μ := by
    simpa [Measure.map_id] using hgp.map_prod_rotation_eq_self (f := id) hmean (Real.pi / 4)
  refine ProbabilityTheory.isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  let ν : Measure ℝ := μ.map L
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).2 inferInstance
  have hL_mem : MemLp L 2 μ := L.comp_memLp' hmem
  have hν_mem : MemLp id 2 ν := by
    rw [show id = fun x : ℝ ↦ x from rfl]
    change MemLp (fun x : ℝ ↦ x) 2 (μ.map L)
    exact (memLp_map_measure_iff aestronglyMeasurable_id L.continuous.aemeasurable).2 hL_mem
  have hL_mean : ∫ γ : C(T, ℝ), L γ ∂μ = 0 := by
    have h1 := L.integral_comp_comm (hgp.integrable_continuousMap (f := id))
    have h2 : (∫ γ : C(T, ℝ), id γ ∂μ) = 0 := by
      ext t
      rw [hgp.integral_continuousMap_apply (f := id) t]
      simpa using hmean t
    rw [h2, map_zero] at h1
    exact h1
  have hν_mean : ∫ x : ℝ, x ∂ν = 0 := by
    change ∫ x : ℝ, id x ∂(μ.map L) = 0
    rw [integral_map L.continuous.aemeasurable aestronglyMeasurable_id]
    exact hL_mean
  have hν_int_sq : Integrable (fun x : ℝ ↦ x ^ 2) ν := by
    simpa using hν_mem.integrable_norm_pow (by norm_num)
  have hν_int_id : Integrable (fun x : ℝ ↦ x) ν := hν_mem.integrable one_le_two
  let σ2 : ℝ := ∫ x : ℝ, x ^ 2 ∂ν
  have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun x ↦ sq_nonneg x
  have hrot_ν : (ν.prod ν).map (ContinuousLinearMap.rotation (Real.pi / 4)) = ν.prod ν := by
    have hcomm : (ContinuousLinearMap.rotation (Real.pi / 4) : ℝ × ℝ → ℝ × ℝ) ∘ Prod.map L L =
        Prod.map L L ∘ ContinuousLinearMap.rotation (Real.pi / 4) := by
      ext p <;> simp [ContinuousLinearMap.rotation_apply]
    dsimp only [ν]
    rw [Measure.map_prod_map μ μ L.continuous.measurable L.continuous.measurable,
      Measure.map_map (ContinuousLinearMap.rotation (Real.pi / 4)).continuous.measurable
        (L.continuous.measurable.prodMap L.continuous.measurable),
      hcomm,
      ← Measure.map_map (L.continuous.measurable.prodMap L.continuous.measurable)
        (ContinuousLinearMap.rotation (Real.pi / 4)).continuous.measurable,
      hrot]
  have hcf_half (t : ℝ) : charFun ν t = charFun ν (t / Real.sqrt 2) ^ 2 := by
    have hfst : (ν.prod ν).map Prod.fst = ν := by
      simp [Measure.map_fst_prod]
    have h1 : charFun ν t =
        ∫ p : ℝ × ℝ, Complex.exp ((t * p.1 : ℝ) * Complex.I) ∂(ν.prod ν) := by
      rw [charFun_apply]
      conv_lhs => rw [← hfst]
      rw [integral_map measurable_fst.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      simp [RCLike.inner_apply, mul_comm]
    rw [h1, ← hrot_ν, integral_map
      (ContinuousLinearMap.rotation (Real.pi / 4)).continuous.aemeasurable (by fun_prop)]
    have hrot_pt (p : ℝ × ℝ) :
        (ContinuousLinearMap.rotation (Real.pi / 4) p).1 =
          p.1 / Real.sqrt 2 + p.2 / Real.sqrt 2 := by
      rw [ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [smul_eq_mul]
      field_simp [Real.sqrt_ne_zero'.2 zero_lt_two]
      rw [Real.sq_sqrt zero_le_two]
    have hsplit : (fun p : ℝ × ℝ ↦
        Complex.exp ((t * (ContinuousLinearMap.rotation (Real.pi / 4) p).1 : ℝ) * Complex.I)) =
        fun p : ℝ × ℝ ↦
          Complex.exp ((t / Real.sqrt 2 * p.1 : ℝ) * Complex.I) *
            Complex.exp ((t / Real.sqrt 2 * p.2 : ℝ) * Complex.I) := by
      ext p
      rw [hrot_pt, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit, integral_prod_mul
      (f := fun x : ℝ ↦ Complex.exp ((t / Real.sqrt 2 * x : ℝ) * Complex.I))
      (g := fun y : ℝ ↦ Complex.exp ((t / Real.sqrt 2 * y : ℝ) * Complex.I))]
    rw [charFun_apply, sq]
    simp [RCLike.inner_apply, mul_comm]
  have hcf_pow (t : ℝ) (n : ℕ) : charFun ν t = charFun ν (t / (Real.sqrt 2) ^ n) ^ (2 ^ n) := by
    induction n generalizing t with
    | zero => simp
    | succ k ih =>
      rw [hcf_half t, ih (t / Real.sqrt 2), ← pow_mul, div_div, pow_succ, pow_succ']
      simp only [mul_comm (Real.sqrt 2), mul_comm 2]
  let vσ : ℝ≥0 := ⟨σ2, hσ2_nn⟩
  have hvσ_prob : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 vσ) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 vσ
  refine ⟨0, vσ, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  let z : ℕ → ℂ := fun n ↦ ((2 ^ n : ℕ) : ℂ) * (charFun ν (t / (Real.sqrt 2) ^ n) - 1)
  have hz_eq (n : ℕ) :
      z n = ∫ x : ℝ, ((2 ^ n : ℕ) : ℂ) *
        (Complex.exp (((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) - 1 -
          ((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) ∂ν := by
    have h1 : Integrable
        (fun x : ℝ ↦ Complex.exp (((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I)) ν :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    have h2 : Integrable (fun _ : ℝ ↦ (1 : ℂ)) ν := integrable_const 1
    have h3 : Integrable (fun x : ℝ ↦ ((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) ν := by
      have h3' :
          Integrable (fun x : ℝ ↦ ((t / (Real.sqrt 2) ^ n : ℝ) : ℂ) * Complex.I * (x : ℂ)) ν :=
        (Complex.ofRealCLM.integrable_comp hν_int_id).const_mul _
      refine h3'.congr (ae_of_all _ fun x ↦ ?_)
      push_cast; ring
    have h3_int : (∫ x : ℝ, ((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I ∂ν) = 0 := by
      have h3'' : (fun x : ℝ ↦ ((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) =
          fun x ↦ (((t / (Real.sqrt 2) ^ n : ℝ) : ℂ) * Complex.I) * Complex.ofRealCLM x := by
        ext x; simp only [Complex.ofRealCLM_apply]; push_cast; ring
      rw [h3'', integral_const_mul, Complex.ofRealCLM.integral_comp_comm hν_int_id, hν_mean,
        map_zero, mul_zero]
    have h12 : Integrable
        (fun x : ℝ ↦ Complex.exp (((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) - 1) ν :=
      h1.sub h2
    have hdiff : (∫ x : ℝ, (Complex.exp (((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) - 1 -
          ((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) ∂ν) =
        charFun ν (t / (Real.sqrt 2) ^ n) - 1 := by
      rw [integral_sub h12 h3, integral_sub h1 h2, h3_int, sub_zero]
      have hint1 : (∫ _ : ℝ, (1 : ℂ) ∂ν) = 1 := by
        simp [integral_const, Measure.real_def]
      rw [hint1]
      congr 1
    rw [integral_const_mul, hdiff]
  have hz_lim : Tendsto z atTop (𝓝 (-((t ^ 2 * σ2 / 2 : ℝ) : ℂ))) := by
    have hdom_int : Integrable (fun x : ℝ ↦ 3 * t ^ 2 * x ^ 2) ν := hν_int_sq.const_mul _
    have hlim_int := tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 3 * t ^ 2 * x ^ 2)
      (fun n ↦ (by fun_prop : AEStronglyMeasurable _ ν)) hdom_int
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [norm_mul, Complex.norm_natCast]
        have hnb := norm_exp_mul_I_sub_one_sub_le (t / (Real.sqrt 2) ^ n * x)
        calc ((2 ^ n : ℕ) : ℝ) *
              ‖Complex.exp (((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I) - 1 -
                ((t / (Real.sqrt 2) ^ n * x : ℝ) : ℂ) * Complex.I‖
            ≤ ((2 ^ n : ℕ) : ℝ) * (3 * (t / (Real.sqrt 2) ^ n * x) ^ 2) :=
              mul_le_mul_of_nonneg_left hnb (Nat.cast_nonneg _)
          _ = 3 * t ^ 2 * x ^ 2 := by
              rw [mul_pow, div_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt zero_le_two,
                show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n by norm_cast]
              field_simp [pow_ne_zero n (two_ne_zero)])
      (ae_of_all _ fun x ↦ tendsto_two_pow_mul_exp_sub_one_sub t x)
    have hlim_int' : Tendsto z atTop
        (𝓝 (∫ x : ℝ, -((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) ∂ν)) :=
      hlim_int.congr (fun n ↦ (hz_eq n).symm)
    have hint_val : (∫ x : ℝ, -((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) ∂ν) =
        -((t ^ 2 * σ2 / 2 : ℝ) : ℂ) := by
      have hfun : (fun x : ℝ ↦ -((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ)) =
          fun x ↦ -((t ^ 2 / 2 : ℝ) : ℂ) * Complex.ofRealCLM (x ^ 2) := by
        ext x; simp only [Complex.ofRealCLM_apply]; push_cast; ring
      rw [hfun, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hν_int_sq]
      simp only [Complex.ofRealCLM_apply]
      change -((t ^ 2 / 2 : ℝ) : ℂ) * (σ2 : ℂ) = -(((t ^ 2 * σ2 / 2 : ℝ) : ℂ))
      push_cast
      ring
    rwa [hint_val] at hlim_int'
  have hcf_eq : (fun n : ℕ ↦ charFun ν (t / (Real.sqrt 2) ^ n) ^ (2 ^ n)) =
      fun n : ℕ ↦ (1 + z n / ((2 ^ n : ℕ) : ℂ)) ^ (2 ^ n) := by
    ext n
    dsimp [z]
    have h0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero n two_ne_zero)
    field_simp [h0]
    ring
  have hlim_const : Tendsto (fun _ : ℕ ↦ charFun ν t) atTop (𝓝 (charFun ν t)) := tendsto_const_nhds
  have hlim_pow : Tendsto (fun n : ℕ ↦ (1 + z n / ((2 ^ n : ℕ) : ℂ)) ^ (2 ^ n)) atTop
      (𝓝 (Complex.exp (-((t ^ 2 * σ2 / 2 : ℝ) : ℂ)))) :=
    tendsto_one_add_div_two_pow z _ hz_lim
  simp_rw [← hcf_eq, ← hcf_pow] at hlim_pow
  rw [tendsto_nhds_unique hlim_const hlim_pow, ProbabilityTheory.charFun_gaussianReal]
  simp only [Complex.ofReal_zero]
  congr 1
  rw [show (vσ : ℝ) = σ2 from rfl]
  push_cast
  ring

end ContinuousPathGaussian

/-! ### 3. Existence and Uniqueness on $C([0,1]^d, \mathbb{R})$ -/

section ExistenceAndUniqueness

private noncomputable def unitCubeToRn (d : ℕ) : C(UnitCube d, Fin d → ℝ) :=
  ⟨fun x j ↦ (x j : ℝ), continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)⟩

/-- **Existence of centered Gaussian Borel probability measure on $C([0,1]^d, \mathbb{R})$**:
for any weight satisfying trace summability and a Hölder increment summability condition
`∃ γ ∈ (0, 1], Summable (fun h ↦ (ω h ^ 2)⁻¹ * ∑ j, |h j|^(2γ))`, there exists a Borel probability
measure `μ` on $C([0,1]^d, \mathbb{R})$ whose coordinate evaluations form a centered Gaussian
process with covariance kernel `periodicRealKernelOnCube d ω`. -/
theorem exists_periodicGaussianMeasure (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    ∃ μ : Measure C(UnitCube d, ℝ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.IsMeanCovGaussianProcess (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0
        (periodicRealKernelOnCube d ω) μ := by
  obtain ⟨γ, hγ0, hγ1, hsum_reg⟩ := hω_reg
  obtain ⟨C, hC0, hinc⟩ := periodicRealKernel_increment_le d ω hγ0 hγ1 hsum_reg
  obtain ⟨μR, hμR_prob, hμR⟩ :=
    ProbabilityTheory.exists_continuousMap_law_of_isCovarianceKernel_rpow
      (d := d) (K := periodicRealKernel d ω) (α := 2 * γ) (by positivity)
      (isCovarianceKernel_periodicRealKernel d ω)
      (fun _ _ ↦ ⟨C, hC0, fun u v _ _ ↦ hinc u v⟩)
  let φ : C(UnitCube d, Fin d → ℝ) := unitCubeToRn d
  let Tmap : C(Fin d → ℝ, ℝ) → C(UnitCube d, ℝ) := ProbabilityTheory.continuousPullbackMap 1 φ
  let μ : Measure C(UnitCube d, ℝ) := μR.map Tmap
  have hT_meas : Measurable Tmap := ProbabilityTheory.measurable_continuousPullbackMap 1 φ
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).2 hμR_prob
  refine ⟨μ, hμ_prob, ?_⟩
  have hgp : ProbabilityTheory.IsGaussianProcess (fun x (f : C(UnitCube d, ℝ)) ↦ f x) μ := by
    refine ⟨fun S ↦ ?_⟩
    let J : Finset (Fin d → ℝ) := S.image φ
    have hI_law := hμR.isGaussianProcess.hasGaussianLaw J
    let proj : (J → ℝ) →L[ℝ] (S → ℝ) :=
      { toFun := fun v i ↦ v ⟨φ i.1, Finset.mem_image_of_mem φ i.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hlaw_eq : (fun f : C(UnitCube d, ℝ) ↦ S.restrict (fun x ↦ f x)) ∘ Tmap =
        proj ∘ (fun g : C(Fin d → ℝ, ℝ) ↦ J.restrict (fun t ↦ g t)) := by
      ext g i
      simp [Tmap, proj]
    have hlaw : ProbabilityTheory.HasGaussianLaw
        ((fun f : C(UnitCube d, ℝ) ↦ S.restrict (fun x ↦ f x)) ∘ Tmap) μR := by
      rw [hlaw_eq]
      exact hI_law.map proj
    have hae : Measurable (fun f : C(UnitCube d, ℝ) ↦ S.restrict (fun x ↦ f x)) :=
      measurable_pi_iff.2 fun i ↦ ContinuousMap.measurable_eval i.1
    refine ⟨hae.aemeasurable, ?_⟩
    rw [show μ = μR.map Tmap from rfl, Measure.map_map hae hT_meas]
    exact hlaw.isGaussian_map
  refine ⟨hgp, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [integral_map hT_meas.aemeasurable
      (ContinuousMap.measurable_eval x).aestronglyMeasurable]
    have hpt : (fun g : C(Fin d → ℝ, ℝ) ↦ (Tmap g) x) = fun g ↦ g (φ x) := funext fun g ↦ by
      simp [Tmap, ProbabilityTheory.continuousPullbackMap_apply]
    rw [hpt]
    exact hμR.integral_eq (φ x)
  · have hcov_eq : cov[fun f : C(UnitCube d, ℝ) ↦ f x, fun f ↦ f y; μ] =
        cov[fun g : C(Fin d → ℝ, ℝ) ↦ g (φ x), fun g ↦ g (φ y); μR] := by
      rw [ProbabilityTheory.covariance_map
        (ContinuousMap.measurable_eval x).aestronglyMeasurable
        (ContinuousMap.measurable_eval y).aestronglyMeasurable hT_meas.aemeasurable]
      congr 1 <;> ext g <;> simp [Tmap, ProbabilityTheory.continuousPullbackMap_apply]
    rw [hcov_eq, hμR.covariance_eq (φ x) (φ y)]
    rfl

/-- **Uniqueness of centered Gaussian Borel probability measure on $C([0,1]^d, \mathbb{R})$**:
any two Borel probability measures on $C([0,1]^d, \mathbb{R})$ with coordinate mean $0$ and
covariance kernel `periodicRealKernelOnCube d ω` coincide. -/
theorem periodicGaussianMeasure_unique (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    {μ₁ μ₂ : Measure C(UnitCube d, ℝ)}
    (h₁ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ₁)
    (h₂ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ₂) :
    μ₁ = μ₂ :=
  ProbabilityTheory.eq_of_isMeanCovGaussianProcess_continuousMap h₁ h₂

end ExistenceAndUniqueness

end Papers.arxiv_2304_14748
