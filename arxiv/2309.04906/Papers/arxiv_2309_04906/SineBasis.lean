module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredy M. Sobrado Suárez, Lesly D. Barbosa
   Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes, "Stability and
   Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic
   Effects and Intermediate Damping", arXiv:2309.04906 (v1), https://arxiv.org/abs/2309.04906.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2309_04906.DirichletLaplacian
public import TauCeti.Analysis.Fourier.SineSeries

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Orthonormal Fourier Sine Basis and Exact Spectral Identifications on $(0, l)$

This module constructs the canonical orthonormal Fourier sine `HilbertBasis` on `L2Interval l`
($l > 0$) and proves two-way spectral characterizations of $H_0^1(0, l; \mathbb{C})$ and
$\mathfrak{D}(A) = H^2(0, l; \mathbb{C}) \cap H_0^1(0, l; \mathbb{C})$ under standard Lean
axioms for `arXiv:2309.04906v1`.

## Main declarations

* `Papers.«arxiv-2309.04906».dirichletEigval`, `sineModeFun`, `cosineModeFun`, `sineModeL2`,
  `cosineModeL2`, `sineBasis`
* `Papers.«arxiv-2309.04906».weakDeriv_sineBasis`, `dirichletLaplacian_sineBasis`,
  `inner_cosineModeL2_weakDeriv`, `intervalIntegral_weakDeriv_eq_zero`,
  `norm_weakDeriv_sq_eq_tsum`
* `Papers.«arxiv-2309.04906».mem_h1ZeroSubmodule_iff_summable`,
  `sineBasis_repr_dirichletLaplacian`, `mem_h2DirichletSubmodule_iff_summable`

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 2, lines 317–339: spectral decomposition of
  $A = -\partial_{xx}$ on $L^2(0, l)$ with domain $H^2(0, l) \cap H_0^1(0, l)$ and norm identity
  $\|z_x\|^2 = \langle A z, z \rangle$.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real Topology lp

namespace Papers.arxiv_2309_04906

section SpectralIdentification

/-- Eigenvalues $\mu_k = ((k + 1)\pi / l)^2$ ($k \in \mathbb{N}$) of the 1D Dirichlet Laplacian on
$(0, l)$. -/
def dirichletEigval (l : ℝ) (k : ℕ) : ℝ :=
  (((k : ℝ) + 1) * Real.pi / l) ^ 2

theorem dirichletEigval_def (l : ℝ) (k : ℕ) :
    dirichletEigval l k = (((k : ℝ) + 1) * Real.pi / l) ^ 2 := by rfl

@[simp, grind =]
theorem dirichletEigval_apply (l : ℝ) (k : ℕ) :
    dirichletEigval l k = (((k : ℝ) + 1) * Real.pi / l) ^ 2 := by rfl

private def dirichletFreq (l : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * Real.pi / l

private lemma dirichletFreq_pos {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 < dirichletFreq l k := by
  rw [dirichletFreq]; positivity [Real.pi_pos]

private lemma dirichletEigval_eq_freq_sq (l : ℝ) (k : ℕ) :
    dirichletEigval l k = (dirichletFreq l k) ^ 2 := rfl

theorem dirichletEigval_pos {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 < dirichletEigval l k :=
  sq_pos_of_pos (dirichletFreq_pos hl k)

theorem sqrt_dirichletEigval {l : ℝ} (hl : 0 < l) (k : ℕ) :
    Real.sqrt (dirichletEigval l k) = ((k : ℝ) + 1) * Real.pi / l :=
  Real.sqrt_sq (dirichletFreq_pos hl k).le

/-- Uniform lower bound $(\pi / l)^2 \le \mu_k$ for $l > 0$. -/
theorem sq_pi_div_le_dirichletEigval {l : ℝ} (hl : 0 < l) (k : ℕ) :
    (Real.pi / l) ^ 2 ≤ dirichletEigval l k := by
  rw [dirichletEigval_apply]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : Real.pi / l ≤ ((k : ℝ) + 1) * Real.pi / l :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hl.le
  exact sq_le_sq₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos]) |>.mpr h1

theorem tendsto_dirichletEigval {l : ℝ} (hl : 0 < l) :
    Tendsto (dirichletEigval l) cofinite atTop := by
  rw [Nat.cofinite_eq_atTop]
  have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (Real.pi / l)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
      (div_pos Real.pi_pos hl)
  exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1).congr fun k ↦ by
    simp only [Function.comp_apply, dirichletEigval_apply, mul_div_assoc]

private lemma summable_inv_dirichletEigval {l : ℝ} (_hl : 0 < l) :
    Summable fun k : ℕ ↦ (dirichletEigval l k)⁻¹ := by
  have hp0 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hp : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    refine ((summable_nat_add_iff 1).mpr hp0).congr fun k ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  refine (hp.mul_left ((l / Real.pi) ^ 2)).congr fun k ↦ ?_
  rw [dirichletEigval_apply, div_pow, div_pow, mul_pow, inv_div, mul_one_div, div_div,
    mul_comm (Real.pi ^ 2)]

private lemma summable_norm_of_eigval_mul_sq {l : ℝ} (hl : 0 < l) {a : ℕ → ℂ}
    (ha : Summable fun k : ℕ ↦ dirichletEigval l k * ‖a k‖ ^ 2) :
    Summable fun k : ℕ ↦ ‖a k‖ := by
  have hpq : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h1 : Summable fun k : ℕ ↦ ((dirichletEigval l k)⁻¹ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
    (summable_inv_dirichletEigval hl).congr fun k ↦ by
      rw [← Real.rpow_mul (inv_nonneg.mpr (dirichletEigval_pos hl k).le)]; norm_num
  have h2 : Summable fun k : ℕ ↦ ((dirichletEigval l k) ^ (1 / 2 : ℝ) * ‖a k‖) ^ (2 : ℝ) :=
    ha.congr fun k ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (dirichletEigval_pos hl k).le _) (norm_nonneg _),
        ← Real.rpow_mul (dirichletEigval_pos hl k).le, Real.rpow_two]
      norm_num
  refine (Real.summable_mul_of_Lp_Lq_of_nonneg hpq
    (fun k ↦ Real.rpow_nonneg (inv_nonneg.mpr (dirichletEigval_pos hl k).le) _)
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _) (norm_nonneg _))
    h1 h2).congr fun k ↦ ?_
  rw [← mul_assoc, Real.inv_rpow (dirichletEigval_pos hl k).le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (dirichletEigval_pos hl k) _).ne', one_mul]

/-- Normalized Fourier sine mode $e_k(x) = \sqrt{2/l} \sin((k + 1)\pi x / l)$ in $\mathbb{C}$. -/
def sineModeFun (l : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / l) * Real.sin (((k : ℝ) + 1) * Real.pi * x / l) : ℝ) : ℂ)

/-- Normalized Fourier cosine mode $c_k(x) = \sqrt{2/l} \cos((k + 1)\pi x / l)$ in $\mathbb{C}$. -/
def cosineModeFun (l : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 / l) * Real.cos (((k : ℝ) + 1) * Real.pi * x / l) : ℝ) : ℂ)

private lemma contDiff_sineModeFun (l : ℝ) (k : ℕ) : ContDiff ℝ 1 (sineModeFun l k) := by
  have h1 : ContDiff ℝ 1 (fun x : ℝ ↦ ((k : ℝ) + 1) * Real.pi * x / l) := by fun_prop
  have h2 : ContDiff ℝ 1 (fun x : ℝ ↦
      Real.sqrt (2 / l) * Real.sin (((k : ℝ) + 1) * Real.pi * x / l)) :=
    contDiff_const.mul (Real.contDiff_sin.comp h1)
  exact Complex.ofRealCLM.contDiff.comp h2

private lemma contDiff_cosineModeFun (l : ℝ) (k : ℕ) : ContDiff ℝ 1 (cosineModeFun l k) := by
  have h1 : ContDiff ℝ 1 (fun x : ℝ ↦ ((k : ℝ) + 1) * Real.pi * x / l) := by fun_prop
  have h2 : ContDiff ℝ 1 (fun x : ℝ ↦
      Real.sqrt (2 / l) * Real.cos (((k : ℝ) + 1) * Real.pi * x / l)) :=
    contDiff_const.mul (Real.contDiff_cos.comp h1)
  exact Complex.ofRealCLM.contDiff.comp h2

private lemma continuous_sineModeFun (l : ℝ) (k : ℕ) : Continuous (sineModeFun l k) :=
  (contDiff_sineModeFun l k).continuous

private lemma continuous_cosineModeFun (l : ℝ) (k : ℕ) : Continuous (cosineModeFun l k) :=
  (contDiff_cosineModeFun l k).continuous

private lemma norm_sineModeFun_le (l : ℝ) (k : ℕ) (x : ℝ) :
    ‖sineModeFun l k x‖ ≤ Real.sqrt (2 / l) := by
  rw [sineModeFun, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma norm_cosineModeFun_le (l : ℝ) (k : ℕ) (x : ℝ) :
    ‖cosineModeFun l k x‖ ≤ Real.sqrt (2 / l) := by
  rw [cosineModeFun, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

private lemma hasDerivAt_linearFreq (a l x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * Real.pi * t / l) (a * Real.pi / l) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ (a * Real.pi / l) * t) ((a * Real.pi / l) * 1) x :=
    (hasDerivAt_id' x).const_mul (a * Real.pi / l)
  have hfun : (fun t : ℝ ↦ (a * Real.pi / l) * t) = fun t : ℝ ↦ a * Real.pi * t / l :=
    funext fun t ↦ by ring
  rw [hfun, mul_one] at h0
  exact h0

private lemma hasDerivAt_sineModeFun (l : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (sineModeFun l k) ((dirichletFreq l k : ℂ) * cosineModeFun l k x) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + 1) * Real.pi * t / l) (dirichletFreq l k) x :=
    hasDerivAt_linearFreq ((k : ℝ) + 1) l x
  have hsin0 := (Real.hasDerivAt_sin (((k : ℝ) + 1) * Real.pi * x / l)).scomp x hlin
  have hsin := hsin0.const_mul (Real.sqrt (2 / l))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hsin
  have hfun : (Complex.ofRealCLM ∘ fun y : ℝ ↦
      Real.sqrt (2 / l) * (Real.sin ∘ fun t : ℝ ↦ ((k : ℝ) + 1) * Real.pi * t / l) y) =
      sineModeFun l k := rfl
  have hval : Complex.ofRealCLM (Real.sqrt (2 / l) *
      (dirichletFreq l k • Real.cos (((k : ℝ) + 1) * Real.pi * x / l))) =
      (dirichletFreq l k : ℂ) * cosineModeFun l k x := by
    simp only [Complex.ofRealCLM_apply, smul_eq_mul, cosineModeFun, Complex.ofReal_mul]
    ring
  rw [hfun, hval] at hc
  exact hc

private lemma hasDerivAt_cosineModeFun (l : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (cosineModeFun l k) (-((dirichletFreq l k : ℂ) * sineModeFun l k x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + 1) * Real.pi * t / l) (dirichletFreq l k) x :=
    hasDerivAt_linearFreq ((k : ℝ) + 1) l x
  have hcos0 := (Real.hasDerivAt_cos (((k : ℝ) + 1) * Real.pi * x / l)).scomp x hlin
  have hcos := hcos0.const_mul (Real.sqrt (2 / l))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hcos
  have hfun : (Complex.ofRealCLM ∘ fun y : ℝ ↦
      Real.sqrt (2 / l) * (Real.cos ∘ fun t : ℝ ↦ ((k : ℝ) + 1) * Real.pi * t / l) y) =
      cosineModeFun l k := rfl
  have hval : Complex.ofRealCLM (Real.sqrt (2 / l) *
      (dirichletFreq l k • -Real.sin (((k : ℝ) + 1) * Real.pi * x / l))) =
      -((dirichletFreq l k : ℂ) * sineModeFun l k x) := by
    simp only [Complex.ofRealCLM_apply, smul_eq_mul, sineModeFun, mul_neg, Complex.ofReal_neg,
      Complex.ofReal_mul]
    ring
  rw [hfun, hval] at hc
  exact hc

private lemma deriv_sineModeFun (l : ℝ) (k : ℕ) :
    deriv (sineModeFun l k) = fun x ↦ (dirichletFreq l k : ℂ) * cosineModeFun l k x :=
  funext fun x ↦ (hasDerivAt_sineModeFun l k x).deriv

private lemma deriv_cosineModeFun (l : ℝ) (k : ℕ) :
    deriv (cosineModeFun l k) = fun x ↦ -((dirichletFreq l k : ℂ) * sineModeFun l k x) :=
  funext fun x ↦ (hasDerivAt_cosineModeFun l k x).deriv

private lemma isInH1ZeroInterval_sineModeFun {l : ℝ} (hl : 0 < l) (k : ℕ) :
    TauCeti.IsInH1ZeroInterval 0 l (sineModeFun l k) := by
  rw [TauCeti.isInH1ZeroInterval_iff]
  refine ⟨TauCeti.isInH1Interval_of_contDiff (contDiff_sineModeFun l k), by simp [sineModeFun], ?_⟩
  simp only [sineModeFun, mul_div_cancel_right₀ _ hl.ne']
  have hsin : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (k + 1)
  simp [hsin]

private lemma isInH1Interval_cosineModeFun (l : ℝ) (k : ℕ) :
    TauCeti.IsInH1Interval 0 l (cosineModeFun l k) :=
  TauCeti.isInH1Interval_of_contDiff (contDiff_cosineModeFun l k)

/-- `L2Interval l` class of the $k$-th normalized sine mode. -/
def sineModeL2 {l : ℝ} (hl : 0 < l) (k : ℕ) : L2Interval l :=
  toL2Interval (sineModeFun l k) (isInH1ZeroInterval_sineModeFun hl k).isInH1Interval.isInL2Interval

/-- `L2Interval l` class of the $k$-th normalized cosine mode. -/
def cosineModeL2 (l : ℝ) (k : ℕ) : L2Interval l :=
  toL2Interval (cosineModeFun l k) (isInH1Interval_cosineModeFun l k).isInL2Interval

private lemma integral_cos_int_pi {l : ℝ} (hl : 0 < l) {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..l, Real.cos ((m : ℝ) * Real.pi * x / l) = 0 := by
  have hc : (m : ℝ) * Real.pi / l ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero) hl.ne'
  have hd : ∀ x ∈ uIcc 0 l, HasDerivAt
      (fun t : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * t / l) / ((m : ℝ) * Real.pi / l))
      (Real.cos ((m : ℝ) * Real.pi * x / l)) x := fun x _ ↦ by
    have hlin := hasDerivAt_linearFreq (m : ℝ) l x
    have hs := ((Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x / l)).scomp x hlin).div_const
      ((m : ℝ) * Real.pi / l)
    have hval : ((m : ℝ) * Real.pi / l) • Real.cos ((m : ℝ) * Real.pi * x / l) /
        ((m : ℝ) * Real.pi / l) = Real.cos ((m : ℝ) * Real.pi * x / l) := by
      rw [smul_eq_mul, mul_div_cancel_left₀ _ hc]
    rw [hval] at hs
    exact hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 l)]
  simp only [mul_zero, zero_div, Real.sin_zero, mul_div_cancel_right₀ _ hl.ne']
  rw [Real.sin_int_mul_pi, zero_div, sub_self]

private lemma integral_sin_mul_sin {l : ℝ} (hl : 0 < l) (j k : ℕ) :
    ∫ x in (0 : ℝ)..l,
      Real.sin (((j : ℝ) + 1) * Real.pi * x / l) *
        Real.sin (((k : ℝ) + 1) * Real.pi * x / l) = if j = k then l / 2 else 0 := by
  have hprod : ∀ x : ℝ,
      Real.sin (((j : ℝ) + 1) * Real.pi * x / l) *
        Real.sin (((k : ℝ) + 1) * Real.pi * x / l) =
      (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / l) -
        Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x / l)) / 2 := fun x ↦ by
    have h1 := Real.cos_sub (((j : ℝ) + 1) * Real.pi * x / l) (((k : ℝ) + 1) * Real.pi * x / l)
    have h2 := Real.cos_add (((j : ℝ) + 1) * Real.pi * x / l) (((k : ℝ) + 1) * Real.pi * x / l)
    have ha : (((j : ℝ) + 1) * Real.pi * x / l) - (((k : ℝ) + 1) * Real.pi * x / l) =
        (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / l := by push_cast; ring
    have hb : (((j : ℝ) + 1) * Real.pi * x / l) + (((k : ℝ) + 1) * Real.pi * x / l) =
        (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x / l := by push_cast; ring
    rw [ha] at h1; rw [hb] at h2; linarith
  simp_rw [hprod, sub_div]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 l)
    (Continuous.intervalIntegrable (by fun_prop) 0 l),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_pi hl (by omega : (j : ℤ) + (k : ℤ) + 2 ≠ 0), zero_div, sub_zero]
  split_ifs with hjk
  · subst hjk; simp
  · rw [integral_cos_int_pi hl (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hjk)), zero_div]

private lemma integral_cos_mul_cos {l : ℝ} (hl : 0 < l) (j k : ℕ) :
    ∫ x in (0 : ℝ)..l,
      Real.cos (((j : ℝ) + 1) * Real.pi * x / l) *
        Real.cos (((k : ℝ) + 1) * Real.pi * x / l) = if j = k then l / 2 else 0 := by
  have hprod : ∀ x : ℝ,
      Real.cos (((j : ℝ) + 1) * Real.pi * x / l) *
        Real.cos (((k : ℝ) + 1) * Real.pi * x / l) =
      (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / l) +
        Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x / l)) / 2 := fun x ↦ by
    have h1 := Real.cos_sub (((j : ℝ) + 1) * Real.pi * x / l) (((k : ℝ) + 1) * Real.pi * x / l)
    have h2 := Real.cos_add (((j : ℝ) + 1) * Real.pi * x / l) (((k : ℝ) + 1) * Real.pi * x / l)
    have ha : (((j : ℝ) + 1) * Real.pi * x / l) - (((k : ℝ) + 1) * Real.pi * x / l) =
        (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x / l := by push_cast; ring
    have hb : (((j : ℝ) + 1) * Real.pi * x / l) + (((k : ℝ) + 1) * Real.pi * x / l) =
        (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x / l := by push_cast; ring
    rw [ha] at h1; rw [hb] at h2; linarith
  simp_rw [hprod, add_div]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 l)
    (Continuous.intervalIntegrable (by fun_prop) 0 l),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_pi hl (by omega : (j : ℤ) + (k : ℤ) + 2 ≠ 0), zero_div, add_zero]
  split_ifs with hjk
  · subst hjk; simp
  · rw [integral_cos_int_pi hl (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hjk)), zero_div]

private lemma inner_sineModeL2 {l : ℝ} (hl : 0 < l) (j k : ℕ) :
    ⟪sineModeL2 hl j, sineModeL2 hl k⟫_ℂ = if j = k then 1 else 0 := by
  rw [sineModeL2, sineModeL2, inner_toL2Interval_eq_pairing hl.le, TauCeti.l2IntervalPairing_apply]
  have hfun : (fun y ↦ sineModeFun l k y * star (sineModeFun l j y)) =
      fun y ↦ (((2 / l) * (Real.sin (((j : ℝ) + 1) * Real.pi * y / l) *
        Real.sin (((k : ℝ) + 1) * Real.pi * y / l)) : ℝ) : ℂ) := by
    ext y
    simp only [sineModeFun, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (2 / l) * Real.sqrt (2 / l) = 2 / l := Real.mul_self_sqrt (by positivity)
    calc
      Real.sqrt (2 / l) * Real.sin (((k : ℝ) + 1) * Real.pi * y / l) *
          (Real.sqrt (2 / l) * Real.sin (((j : ℝ) + 1) * Real.pi * y / l))
        = (Real.sqrt (2 / l) * Real.sqrt (2 / l)) *
            (Real.sin (((j : ℝ) + 1) * Real.pi * y / l) *
              Real.sin (((k : ℝ) + 1) * Real.pi * y / l)) := by ring
      _ = (2 / l) * (Real.sin (((j : ℝ) + 1) * Real.pi * y / l) *
            Real.sin (((k : ℝ) + 1) * Real.pi * y / l)) := by rw [hsq]
  rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_sin_mul_sin hl j k]
  split_ifs <;> simp [hl.ne']

private lemma orthonormal_sineModeL2 {l : ℝ} (hl : 0 < l) :
    Orthonormal ℂ (sineModeL2 hl) :=
  orthonormal_iff_ite.mpr (inner_sineModeL2 hl)

private lemma inner_cosineModeL2 {l : ℝ} (hl : 0 < l) (j k : ℕ) :
    ⟪cosineModeL2 l j, cosineModeL2 l k⟫_ℂ = if j = k then 1 else 0 := by
  rw [cosineModeL2, cosineModeL2, inner_toL2Interval_eq_pairing hl.le,
    TauCeti.l2IntervalPairing_apply]
  have hfun : (fun y ↦ cosineModeFun l k y * star (cosineModeFun l j y)) =
      fun y ↦ (((2 / l) * (Real.cos (((j : ℝ) + 1) * Real.pi * y / l) *
        Real.cos (((k : ℝ) + 1) * Real.pi * y / l)) : ℝ) : ℂ) := by
    ext y
    simp only [cosineModeFun, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (2 / l) * Real.sqrt (2 / l) = 2 / l := Real.mul_self_sqrt (by positivity)
    calc
      Real.sqrt (2 / l) * Real.cos (((k : ℝ) + 1) * Real.pi * y / l) *
          (Real.sqrt (2 / l) * Real.cos (((j : ℝ) + 1) * Real.pi * y / l))
        = (Real.sqrt (2 / l) * Real.sqrt (2 / l)) *
            (Real.cos (((j : ℝ) + 1) * Real.pi * y / l) *
              Real.cos (((k : ℝ) + 1) * Real.pi * y / l)) := by ring
      _ = (2 / l) * (Real.cos (((j : ℝ) + 1) * Real.pi * y / l) *
            Real.cos (((k : ℝ) + 1) * Real.pi * y / l)) := by rw [hsq]
  rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_cos_mul_cos hl j k]
  split_ifs <;> simp [hl.ne']

private lemma orthonormal_cosineModeL2 {l : ℝ} (hl : 0 < l) :
    Orthonormal ℂ (cosineModeL2 l) :=
  orthonormal_iff_ite.mpr (inner_cosineModeL2 hl)

/-- Completeness of the normalized sine modes in `L2Interval l`, deduced from
`TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero` on real and imaginary parts. -/
private lemma orthogonal_sineModeL2_eq_bot {l : ℝ} (hl : 0 < l) :
    (Submodule.span ℂ (Set.range (sineModeL2 hl)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have horth : ∀ k : ℕ, ⟪sineModeL2 hl k, u⟫_ℂ = 0 := fun k ↦
    (Submodule.mem_orthogonal (Submodule.span ℂ (Set.range (sineModeL2 hl))) u).mp hu _
      (Submodule.subset_span ⟨k, rfl⟩)
  have hu_lp_Ioc : MemLp (u : ℝ → ℂ) 2 (volume.restrict (Ioc 0 l)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp u
  have hre_lp : MemLp (fun x ↦ ((u : ℝ → ℂ) x).re) 2 (volume.restrict (Ioc 0 l)) :=
    Complex.reCLM.comp_memLp' hu_lp_Ioc
  have him_lp : MemLp (fun x ↦ ((u : ℝ → ℂ) x).im) 2 (volume.restrict (Ioc 0 l)) :=
    Complex.imCLM.comp_memLp' hu_lp_Ioc
  have hre_int : IntegrableOn (fun x ↦ ((u : ℝ → ℂ) x).re) (Ioc 0 l) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioc 0 l)) := ⟨by simp⟩
    exact hre_lp.integrable one_le_two
  have him_int : IntegrableOn (fun x ↦ ((u : ℝ → ℂ) x).im) (Ioc 0 l) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioc 0 l)) := ⟨by simp⟩
    exact him_lp.integrable one_le_two
  have hint_zero : ∀ k : ℕ, ∫ x in (0 : ℝ)..l,
      (u : ℝ → ℂ) x * (Real.sin (((k : ℝ) + 1) * Real.pi * x / l) : ℂ) = 0 := by
    intro k
    have hk := horth k
    rw [sineModeL2, inner_eq_l2IntervalPairing_swap hl.le _ _
      (coeFn_toL2Interval _ _) EventuallyEq.rfl, TauCeti.l2IntervalPairing_apply] at hk
    have hfun : (fun x ↦ (u : ℝ → ℂ) x * star (sineModeFun l k x)) =
        fun x ↦ (Real.sqrt (2 / l) : ℂ) *
          ((u : ℝ → ℂ) x * (Real.sin (((k : ℝ) + 1) * Real.pi * x / l) : ℂ)) := by
      ext x
      simp only [sineModeFun, Complex.star_def, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
      ring
    rw [hfun, intervalIntegral.integral_const_mul] at hk
    have hne : (Real.sqrt (2 / l) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp hk).resolve_left hne
  have hint_u : IntervalIntegrable (u : ℝ → ℂ) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mpr
      (by
        have : IsFiniteMeasure (volume.restrict (Ioc 0 l)) := ⟨by simp⟩
        exact hu_lp_Ioc.integrable one_le_two)
  have hcont_sin : ∀ k : ℕ,
      Continuous fun x : ℝ ↦ (Real.sin (((k : ℝ) + 1) * Real.pi * x / l) : ℂ) := fun k ↦
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (by fun_prop))
  have hre_sin : ∀ m : ℕ, 0 < m →
      ∫ x in (0 : ℝ)..l,
        ((u : ℝ → ℂ) x).re * Real.sin ((m : ℝ) * Real.pi * (x - 0) / (l - 0)) = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hprod_int : IntervalIntegrable
        (fun x ↦ (u : ℝ → ℂ) x * (Real.sin (((k : ℝ) + 1) * Real.pi * x / l) : ℂ)) volume 0 l := by
      simpa [mul_comm] using hint_u.continuousOn_mul (hcont_sin k).continuousOn
    have hre := congrArg Complex.re (hint_zero k)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hprod_int] at hre
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re, Nat.cast_succ] using hre
  have him_sin : ∀ m : ℕ, 0 < m →
      ∫ x in (0 : ℝ)..l,
        ((u : ℝ → ℂ) x).im * Real.sin ((m : ℝ) * Real.pi * (x - 0) / (l - 0)) = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hprod_int : IntervalIntegrable
        (fun x ↦ (u : ℝ → ℂ) x * (Real.sin (((k : ℝ) + 1) * Real.pi * x / l) : ℂ)) volume 0 l := by
      simpa [mul_comm] using hint_u.continuousOn_mul (hcont_sin k).continuousOn
    have him := congrArg Complex.im (hint_zero k)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hprod_int] at him
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, sub_zero, Complex.zero_im, Nat.cast_succ] using him
  have hre_Ioo : (fun x ↦ ((u : ℝ → ℂ) x).re) =ᵐ[volume.restrict (Ioo 0 l)] 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
      (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hre_int hre_sin)
  have him_Ioo : (fun x ↦ ((u : ℝ → ℂ) x).im) =ᵐ[volume.restrict (Ioo 0 l)] 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
      (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero him_int him_sin)
  apply Lp.ext
  filter_upwards [hre_Ioo, him_Ioo, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo 0 l))] with x hrx hix h0
  rw [h0, Pi.zero_apply]
  exact Complex.ext hrx hix

/-- Canonical orthonormal Fourier sine `HilbertBasis` of `L2Interval l` ($l > 0$). -/
def sineBasis (l : ℝ) (hl : 0 < l) : HilbertBasis ℕ ℂ (L2Interval l) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sineModeL2 hl) (orthogonal_sineModeL2_eq_bot hl)

@[simp]
theorem sineBasis_apply {l : ℝ} (hl : 0 < l) (k : ℕ) :
    sineBasis l hl k = sineModeL2 hl k := by
  simp [sineBasis]

theorem coeFn_sineBasis_ae_eq {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ((sineBasis l hl k : L2Interval l) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] sineModeFun l k := by
  rw [sineBasis_apply]
  exact coeFn_toL2Interval (sineModeFun l k) _

theorem sineBasis_mem_h1ZeroSubmodule {l : ℝ} (hl : 0 < l) (k : ℕ) :
    sineBasis l hl k ∈ h1ZeroSubmodule l := by
  rw [sineBasis_apply]
  exact toL2Interval_mem_h1ZeroSubmodule (isInH1ZeroInterval_sineModeFun hl k)

theorem sineBasis_mem_h2DirichletSubmodule {l : ℝ} (hl : 0 < l) (k : ℕ) :
    sineBasis l hl k ∈ h2DirichletSubmodule l := by
  rw [mem_h2DirichletSubmodule_iff, memH2Dirichlet_iff]
  refine ⟨sineModeFun l k, (dirichletFreq l k : ℂ) • cosineModeFun l k,
    isInH1ZeroInterval_sineModeFun hl k,
    (isInH1Interval_cosineModeFun l k).const_smul (dirichletFreq l k : ℂ),
    coeFn_sineBasis_ae_eq hl k, ?_⟩
  rw [deriv_sineModeFun]
  rfl

theorem weakDeriv_sineBasis {l : ℝ} (hl : 0 < l) (k : ℕ) :
    weakDeriv l hl ⟨sineBasis l hl k, sineBasis_mem_h1ZeroSubmodule hl k⟩ =
      (Real.sqrt (dirichletEigval l k) : ℂ) • cosineModeL2 l k := by
  rw [weakDeriv_eq_toL2Interval hl _ (isInH1ZeroInterval_sineModeFun hl k)
      (coeFn_sineBasis_ae_eq hl k),
    sqrt_dirichletEigval hl k, cosineModeL2, ← toL2Interval_smul, toL2Interval_eq_iff,
    deriv_sineModeFun]
  rfl

theorem dirichletLaplacian_sineBasis {l : ℝ} (hl : 0 < l) (k : ℕ) :
    dirichletLaplacian l hl ⟨sineBasis l hl k, sineBasis_mem_h2DirichletSubmodule hl k⟩ =
      (dirichletEigval l k : ℂ) • sineBasis l hl k := by
  have hdf : deriv (sineModeFun l k) =ᵐ[volume.restrict (Ioo 0 l)]
      (dirichletFreq l k : ℂ) • cosineModeFun l k := by
    rw [deriv_sineModeFun]; rfl
  let uk : h2DirichletSubmodule l := ⟨sineBasis l hl k, sineBasis_mem_h2DirichletSubmodule hl k⟩
  change dirichletLaplacian l hl uk = (dirichletEigval l k : ℂ) • sineBasis l hl k
  rw [dirichletLaplacian_eq_toL2Interval hl uk (isInH1ZeroInterval_sineModeFun hl k)
      ((isInH1Interval_cosineModeFun l k).const_smul (dirichletFreq l k : ℂ))
      (coeFn_sineBasis_ae_eq hl k) hdf,
    sineBasis_apply, sineModeL2, ← toL2Interval_smul, toL2Interval_eq_iff]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hd := ((hasDerivAt_cosineModeFun l k x).const_smul (dirichletFreq l k : ℂ)).deriv
  simp only [Pi.neg_apply, hd, Pi.smul_apply, smul_eq_mul, dirichletEigval_eq_freq_sq,
    Complex.ofReal_pow]
  ring

/-- Continuous linear functional `v ↦ ∫ s in 0..t, v s` on `L2Interval l` for `0 ≤ t ≤ l`,
realized as `innerSL ℂ ind` for an `indicatorConstLp` vector. -/
private lemma exists_inner_eq_intervalIntegral {l t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) :
    ∃ ind : L2Interval l, ∀ v : L2Interval l, ⟪ind, v⟫_ℂ = ∫ s in (0 : ℝ)..t, (v : ℝ → ℂ) s := by
  have hfin : (volume.restrict (Ioo 0 l)) (Ioo 0 t) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    exact ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne
  refine ⟨indicatorConstLp 2 (measurableSet_Ioo (a := 0) (b := t)) hfin (1 : ℂ), fun v ↦ ?_⟩
  have h1 := L2.inner_indicatorConstLp_one (μ := volume.restrict (Ioo 0 l))
    (measurableSet_Ioo (a := 0) (b := t)) hfin v
  have hinter : Ioo 0 t ∩ Ioo 0 l = Ioo 0 t := inter_eq_left.mpr (Ioo_subset_Ioo_right htl)
  rw [Measure.restrict_restrict measurableSet_Ioo, hinter] at h1
  rw [intervalIntegral.integral_of_le ht0, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact h1

private lemma intervalIntegral_congr_ae_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_ae measurableSet_Ioo
    (((ae_restrict_iff' measurableSet_Ioo).mp h).mono fun x hx hmem ↦ hx hmem)

/-- Termwise interval integration of a uniformly bounded series of continuous functions `ℝ → ℂ`. -/
private lemma intervalIntegral_tsum_of_continuous {a b : ℝ} {F : ℕ → ℝ → ℂ} {M : ℕ → ℝ}
    (hcont : ∀ n, Continuous (F n)) (hM : Summable M)
    (hbound : ∀ n x, ‖F n x‖ ≤ M n) :
    ∫ x in a..b, (∑' n : ℕ, F n x) = ∑' n : ℕ, ∫ x in a..b, F n x := by
  let fc : ℕ → C(ℝ, ℂ) := fun n ↦ ⟨F n, hcont n⟩
  have hnorm : Summable fun n : ℕ ↦ ‖(fc n).restrict (⟨uIcc a b, isCompact_uIcc⟩ : Compacts ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (ContinuousMap.norm_le _ ((norm_nonneg (F n 0)).trans (hbound n 0))).mpr
        fun x ↦ hbound n x.1)
      hM
  exact (intervalIntegral.hasSum_intervalIntegral_of_summable_norm hnorm).tsum_eq.symm

/-- Completeness of the cosine modes + constant `1`: if `v : L2Interval l` has zero mean on
`(0, l)` and is orthogonal to all `cosineModeL2 l k`, then `v = 0`. -/
private lemma eq_zero_of_integral_zero_and_inner_cosineModeL2_eq_zero {l : ℝ} (hl : 0 < l)
    (v : L2Interval l) (hmean : ∫ x in (0 : ℝ)..l, (v : ℝ → ℂ) x = 0)
    (hcos : ∀ k : ℕ, ⟪cosineModeL2 l k, v⟫_ℂ = 0) : v = 0 := by
  have hv_lp : TauCeti.IsInL2Interval 0 l (v : ℝ → ℂ) := TauCeti.isInL2Interval_iff.mpr (Lp.memLp v)
  let F : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, (v : ℝ → ℂ) s
  have hF_cont : ContinuousOn F (Icc 0 l) := by
    rw [← uIcc_of_le hl.le]
    exact intervalIntegral.continuousOn_primitive_interval' (hv_lp.intervalIntegrable hl.le)
      left_mem_uIcc
  have hF_h1 : TauCeti.IsInH1ZeroInterval 0 l F := by
    rw [TauCeti.isInH1ZeroInterval_iff]
    exact ⟨TauCeti.isInH1Interval_of_integral_eq_sub hF_cont (Lp.memLp v)
      (fun t _ ↦ by simp [F]), by simp [F], hmean⟩
  have hF_deriv : deriv F =ᵐ[volume.restrict (Ioo 0 l)] (v : ℝ → ℂ) :=
    (hF_h1.isInH1Interval.ae_eq_deriv
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hv_lp.integrableOn)).symm
  let uF : L2Interval l := toL2Interval F hF_h1.isInH1Interval.isInL2Interval
  have hrepr : ∀ k : ℕ, (sineBasis l hl).repr uF k = 0 := by
    intro k
    rw [HilbertBasis.repr_apply_apply, sineBasis_apply, sineModeL2,
      inner_toL2Interval_eq_pairing hl.le]
    have hibp := TauCeti.l2IntervalPairing_deriv_of_h1Zero hl.le
      (isInH1Interval_cosineModeFun l k) hF_h1
    have hconj := congrArg star hibp
    rw [TauCeti.star_l2IntervalPairing, star_neg, TauCeti.star_l2IntervalPairing] at hconj
    have hlhs : TauCeti.l2IntervalPairing 0 l F (deriv (cosineModeFun l k)) =
        -(dirichletFreq l k : ℂ) * TauCeti.l2IntervalPairing 0 l F (sineModeFun l k) := by
      have heq : deriv (cosineModeFun l k) = (-(dirichletFreq l k : ℂ)) • sineModeFun l k :=
        funext fun t ↦ by simp [deriv_cosineModeFun]
      rw [heq, TauCeti.l2IntervalPairing_smul_right, star_neg, Complex.star_def,
        Complex.conj_ofReal]
    have hrhs : TauCeti.l2IntervalPairing 0 l (deriv F) (cosineModeFun l k) =
        ⟪cosineModeL2 l k, v⟫_ℂ := by
      rw [cosineModeL2, inner_eq_l2IntervalPairing_swap hl.le _ _
        (coeFn_toL2Interval _ _) hF_deriv.symm]
    rw [hlhs, hrhs, hcos k, neg_zero] at hconj
    have hne : -(dirichletFreq l k : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (dirichletFreq_pos hl k).ne')
    exact (mul_eq_zero.mp hconj).resolve_left hne
  have huF0 : uF = 0 := (sineBasis l hl).repr.injective (by ext k; simp [hrepr k])
  have hF_ae : F =ᵐ[volume.restrict (Ioo 0 l)] (fun _ ↦ (0 : ℂ)) :=
    (coeFn_toL2Interval F _).symm.trans (huF0 ▸ Lp.coeFn_zero ℂ 2 _)
  have hdF_zero : deriv F =ᵐ[volume.restrict (Ioo 0 l)] (fun _ ↦ (0 : ℂ)) := by
    have heq : EqOn F (fun _ ↦ (0 : ℂ)) (Ioo 0 l) :=
      Measure.eqOn_open_of_ae_eq hF_ae isOpen_Ioo (hF_cont.mono Ioo_subset_Icc_self)
        continuousOn_const
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx ↦ by
      rw [Filter.EventuallyEq.deriv_eq
        (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ heq hy)]
      simp
  apply Lp.ext
  exact (hF_deriv.symm.trans hdF_zero).trans (Lp.coeFn_zero ℂ 2 _).symm

/-- Integration by parts for the cosine coefficient of `weakDeriv`:
`⟪cosineModeL2 l k, weakDeriv l hl u⟫_ℂ = √(dirichletEigval l k) * (sineBasis l hl).repr u k`. -/
theorem inner_cosineModeL2_weakDeriv {l : ℝ} (hl : 0 < l) (u : h1ZeroSubmodule l) (k : ℕ) :
    ⟪cosineModeL2 l k, weakDeriv l hl u⟫_ℂ =
      (Real.sqrt (dirichletEigval l k) : ℂ) * (sineBasis l hl).repr (u : L2Interval l) k := by
  obtain ⟨f, hf, huf⟩ := memH1Zero_iff l u.1 |>.mp (mem_h1ZeroSubmodule_iff l u.1 |>.mp u.2)
  have hdu := coeFn_weakDeriv_ae_eq hl u hf huf
  rw [cosineModeL2, inner_eq_l2IntervalPairing_swap hl.le _ _ (coeFn_toL2Interval _ _) hdu,
    HilbertBasis.repr_apply_apply,
    inner_eq_l2IntervalPairing_swap hl.le _ _ (coeFn_sineBasis_ae_eq hl k) huf]
  have hibp := TauCeti.l2IntervalPairing_deriv_of_h1Zero hl.le
    (isInH1Interval_cosineModeFun l k) hf
  have hconj := congrArg star hibp
  rw [TauCeti.star_l2IntervalPairing, star_neg, TauCeti.star_l2IntervalPairing] at hconj
  have hlhs : TauCeti.l2IntervalPairing 0 l f (deriv (cosineModeFun l k)) =
      -(dirichletFreq l k : ℂ) * TauCeti.l2IntervalPairing 0 l f (sineModeFun l k) := by
    have heq : deriv (cosineModeFun l k) = (-(dirichletFreq l k : ℂ)) • sineModeFun l k :=
      funext fun t ↦ by simp [deriv_cosineModeFun]
    rw [heq, TauCeti.l2IntervalPairing_smul_right, star_neg, Complex.star_def,
      Complex.conj_ofReal]
  rw [hlhs, neg_mul] at hconj
  have hsqrt : Real.sqrt (dirichletEigval l k) = dirichletFreq l k := by
    rw [sqrt_dirichletEigval hl k, dirichletFreq]
  rw [hsqrt]
  exact neg_inj.mp hconj.symm

/-- Zero-mean property of `weakDeriv` on $H_0^1(0, l)$: `∫_0^l ∂_x u = 0`. -/
theorem intervalIntegral_weakDeriv_eq_zero {l : ℝ} (hl : 0 < l) (u : h1ZeroSubmodule l) :
    ∫ x in (0 : ℝ)..l, (weakDeriv l hl u : ℝ → ℂ) x = 0 := by
  obtain ⟨f, hf, huf⟩ := memH1Zero_iff l u.1 |>.mp (mem_h1ZeroSubmodule_iff l u.1 |>.mp u.2)
  rw [intervalIntegral_congr_ae_Ioo hl.le (coeFn_weakDeriv_ae_eq hl u hf huf),
    hf.isInH1Interval.integral_deriv_eq_sub ⟨le_rfl, hl.le⟩ ⟨hl.le, le_rfl⟩,
    hf.left_eq_zero, hf.right_eq_zero, sub_self]

/-- Parseval identity for `weakDeriv` on `h1ZeroSubmodule l`:
`‖weakDeriv l hl u‖ ^ 2 = ∑' k, dirichletEigval l k * ‖(sineBasis l hl).repr u k‖ ^ 2`. -/
theorem norm_weakDeriv_sq_eq_tsum {l : ℝ} (hl : 0 < l) (u : h1ZeroSubmodule l) :
    ‖weakDeriv l hl u‖ ^ 2 =
      ∑' k : ℕ, dirichletEigval l k * ‖(sineBasis l hl).repr (u : L2Interval l) k‖ ^ 2 := by
  have hsum_sq : Summable fun k : ℕ ↦
      dirichletEigval l k * ‖(sineBasis l hl).repr (u : L2Interval l) k‖ ^ 2 := by
    refine ((orthonormal_cosineModeL2 hl).summable_norm_apply_sq
      (InnerProductSpace.toDual ℂ (L2Interval l) (weakDeriv l hl u))).congr fun k ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, norm_inner_symm, inner_cosineModeL2_weakDeriv hl u k,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (dirichletEigval_pos hl k).le]
  let c : ℕ → ℂ := fun k ↦
    (Real.sqrt (dirichletEigval l k) : ℂ) * (sineBasis l hl).repr (u : L2Interval l) k
  have hc_lp : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hsum_sq.congr fun k ↦ ?_
    simp only [c, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (dirichletEigval_pos hl k).le]
  let cLp : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨c, hc_lp⟩
  let cosIso := (orthonormal_cosineModeL2 hl).orthogonalFamily.linearIsometry
  let w : L2Interval l := cosIso cLp
  have hw_hs : HasSum (fun k : ℕ ↦ c k • cosineModeL2 l k) w := by
    simpa [cosIso, w, cLp] using
      (orthonormal_cosineModeL2 hl).orthogonalFamily.hasSum_linearIsometry cLp
  have hdiff_cos : ∀ k : ℕ, ⟪cosineModeL2 l k, weakDeriv l hl u - w⟫_ℂ = 0 := by
    intro k
    rw [inner_sub_right, inner_cosineModeL2_weakDeriv hl u k]
    have hinner_w := ((innerSL ℂ (cosineModeL2 l k)).hasSum hw_hs).tsum_eq
    have hterm : (fun j : ℕ ↦ (innerSL ℂ (cosineModeL2 l k)) (c j • cosineModeL2 l j)) =
        fun j : ℕ ↦ if j = k then c k else 0 := by
      ext j
      simp only [innerSL_apply_apply, inner_smul_right, inner_cosineModeL2 hl k j]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    rw [hterm, tsum_ite_eq, innerSL_apply_apply] at hinner_w
    exact sub_eq_zero.mpr hinner_w
  have hmean_w : ∫ x in (0 : ℝ)..l, (w : ℝ → ℂ) x = 0 := by
    obtain ⟨oneL2, hone_int⟩ := exists_inner_eq_intervalIntegral hl.le le_rfl
    rw [← hone_int w]
    have hsum_one := ((innerSL ℂ oneL2).hasSum hw_hs).tsum_eq
    rw [innerSL_apply_apply] at hsum_one
    have hzero_k : ∀ k : ℕ, (innerSL ℂ oneL2) (c k • cosineModeL2 l k) = 0 := by
      intro k
      rw [innerSL_apply_apply, inner_smul_right, hone_int (cosineModeL2 l k)]
      have hcongr := intervalIntegral_congr_ae_Ioo hl.le
        (coeFn_toL2Interval (cosineModeFun l k) (isInH1Interval_cosineModeFun l k).isInL2Interval)
      change ∫ s in (0 : ℝ)..l, (cosineModeL2 l k : ℝ → ℂ) s =
        ∫ s in (0 : ℝ)..l, cosineModeFun l k s at hcongr
      rw [hcongr]
      unfold cosineModeFun
      simp_rw [Complex.ofReal_mul]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      have hcos0 : ∫ x in (0 : ℝ)..l, Real.cos (((k : ℝ) + 1) * Real.pi * x / l) = 0 := by
        simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using
          integral_cos_int_pi hl (m := (k : ℤ) + 1) (by omega)
      simp [hcos0]
    simp only [hzero_k, tsum_zero] at hsum_one
    exact hsum_one.symm
  have hmean_diff : ∫ x in (0 : ℝ)..l, ((weakDeriv l hl u - w : L2Interval l) : ℝ → ℂ) x = 0 := by
    rw [intervalIntegral_congr_ae_Ioo hl.le (Lp.coeFn_sub (weakDeriv l hl u) w)]
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub
        ((TauCeti.isInL2Interval_iff.mpr (Lp.memLp _)).intervalIntegrable hl.le)
        ((TauCeti.isInL2Interval_iff.mpr (Lp.memLp _)).intervalIntegrable hl.le),
      intervalIntegral_weakDeriv_eq_zero hl u, hmean_w, sub_self]
  have hw_eq : weakDeriv l hl u = w := sub_eq_zero.mp <|
    eq_zero_of_integral_zero_and_inner_cosineModeL2_eq_zero hl _ hmean_diff hdiff_cos
  rw [hw_eq, show ‖w‖ = ‖cLp‖ from cosIso.norm_map cLp]
  have hlp_norm := (lp.hasSum_norm (p := 2) (by norm_num) cLp).tsum_eq
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp_norm
  rw [← hlp_norm]
  refine tsum_congr fun k ↦ ?_
  change ‖c k‖ ^ 2 = dirichletEigval l k * ‖(sineBasis l hl).repr (u : L2Interval l) k‖ ^ 2
  simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (dirichletEigval_pos hl k).le]

/-- **Exact spectral characterization of $H_0^1(0, l; \mathbb{C})$**:
`u ∈ h1ZeroSubmodule l ↔ Summable fun k ↦ dirichletEigval l k * ‖(sineBasis l hl).repr u k‖ ^ 2`. -/
theorem mem_h1ZeroSubmodule_iff_summable {l : ℝ} (hl : 0 < l) (u : L2Interval l) :
    u ∈ h1ZeroSubmodule l ↔
      Summable fun k : ℕ ↦ dirichletEigval l k * ‖(sineBasis l hl).repr u k‖ ^ 2 := by
  constructor
  · intro hu
    exact ((orthonormal_cosineModeL2 hl).summable_norm_apply_sq
      (InnerProductSpace.toDual ℂ (L2Interval l) (weakDeriv l hl ⟨u, hu⟩))).congr fun k ↦ by
      rw [InnerProductSpace.toDual_apply_apply, norm_inner_symm,
        inner_cosineModeL2_weakDeriv hl ⟨u, hu⟩ k, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (dirichletEigval_pos hl k).le]
  · intro hsum
    let c : ℕ → ℂ := fun k ↦ (sineBasis l hl).repr u k
    have hc_abs : Summable fun k : ℕ ↦ ‖c k‖ := summable_norm_of_eigval_mul_sq hl hsum
    have hM_sum : Summable fun k : ℕ ↦ ‖c k‖ * Real.sqrt (2 / l) := hc_abs.mul_right _
    have hbound : ∀ k : ℕ, ∀ x : ℝ,
        ‖c k * sineModeFun l k x‖ ≤ ‖c k‖ * Real.sqrt (2 / l) := fun k x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_sineModeFun_le l k x) (norm_nonneg _)
    let f : ℝ → ℂ := fun x ↦ ∑' k : ℕ, c k * sineModeFun l k x
    have hf_cont : Continuous f :=
      continuous_tsum (fun k ↦ continuous_const.mul (continuous_sineModeFun l k)) hM_sum hbound
    have hf0 : f 0 = 0 := by simp [f, sineModeFun]
    have hfl : f l = 0 := by
      have hsin : ∀ k : ℕ, sineModeFun l k l = 0 := fun k ↦ by
        simp only [sineModeFun, mul_div_cancel_right₀ _ hl.ne']
        have hs : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (k + 1)
        simp [hs]
      simp [f, hsin]
    let d : ℕ → ℂ := fun k ↦ (Real.sqrt (dirichletEigval l k) : ℂ) * c k
    have hd_lp : Memℓp d 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      refine hsum.congr fun k ↦ ?_
      change dirichletEigval l k * ‖c k‖ ^ 2 = ‖d k‖ ^ (2 : ℝ≥0∞).toReal
      simp only [d, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (dirichletEigval_pos hl k).le]
    let dLp : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨d, hd_lp⟩
    let gLp : L2Interval l :=
      (orthonormal_cosineModeL2 hl).orthogonalFamily.linearIsometry dLp
    have hg_hs : HasSum (fun k : ℕ ↦ d k • cosineModeL2 l k) gLp := by
      simpa [gLp, dLp] using
        (orthonormal_cosineModeL2 hl).orthogonalFamily.hasSum_linearIsometry dLp
    have hftc : ∀ t ∈ Ioo 0 l, ∫ s in (0 : ℝ)..t, (gLp : ℝ → ℂ) s = f t - f 0 := by
      intro t ht
      obtain ⟨ind, hind_apply⟩ := exists_inner_eq_intervalIntegral ht.1.le ht.2.le
      rw [← hind_apply gLp, hf0, sub_zero]
      have hsum_t := ((innerSL ℂ ind).hasSum hg_hs).tsum_eq
      rw [innerSL_apply_apply] at hsum_t
      rw [← hsum_t]
      refine tsum_congr fun k ↦ ?_
      rw [innerSL_apply_apply, inner_smul_right, hind_apply (cosineModeL2 l k)]
      have hcongr := intervalIntegral_congr_ae_Ioo ht.1.le
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)
          (coeFn_toL2Interval (cosineModeFun l k)
            (isInH1Interval_cosineModeFun l k).isInL2Interval))
      change ∫ s in (0 : ℝ)..t, (cosineModeL2 l k : ℝ → ℂ) s =
        ∫ s in (0 : ℝ)..t, cosineModeFun l k s at hcongr
      rw [hcongr]
      have hint_k := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_sineModeFun l k s)
        ((continuous_const.mul (continuous_cosineModeFun l k)).intervalIntegrable 0 t)
      rw [intervalIntegral.integral_const_mul] at hint_k
      have hsin0 : sineModeFun l k 0 = 0 := by simp [sineModeFun]
      rw [hsin0, sub_zero] at hint_k
      have hd_eq : d k = (dirichletFreq l k : ℂ) * c k := by
        change (Real.sqrt (dirichletEigval l k) : ℂ) * c k = (dirichletFreq l k : ℂ) * c k
        rw [sqrt_dirichletEigval hl k, dirichletFreq]
      rw [hd_eq]
      calc
        ((dirichletFreq l k : ℂ) * c k) * ∫ s in (0 : ℝ)..t, cosineModeFun l k s
            = c k * ((dirichletFreq l k : ℂ) * ∫ s in (0 : ℝ)..t, cosineModeFun l k s) := by ring
        _ = c k * sineModeFun l k t := by rw [hint_k]
    have hf_h1 : TauCeti.IsInH1ZeroInterval 0 l f := by
      rw [TauCeti.isInH1ZeroInterval_iff]
      exact ⟨TauCeti.isInH1Interval_of_integral_eq_sub hf_cont.continuousOn (Lp.memLp gLp) hftc,
        hf0, hfl⟩
    let uf : L2Interval l := toL2Interval f hf_h1.isInH1Interval.isInL2Interval
    have huf_eq : uf = u := by
      apply (sineBasis l hl).repr.injective; ext k
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
        inner_eq_l2IntervalPairing_swap hl.le _ _
          (coeFn_sineBasis_ae_eq hl k) (coeFn_toL2Interval f _),
        TauCeti.l2IntervalPairing_apply]
      have hmul_eq : (fun x ↦ f x * star (sineModeFun l k x)) =
          fun x ↦ ∑' j : ℕ, c j * (sineModeFun l j x * star (sineModeFun l k x)) := by
        ext x; simp only [f, ← tsum_mul_right, mul_assoc]
      rw [hmul_eq, intervalIntegral_tsum_of_continuous
        (F := fun j x ↦ c j * (sineModeFun l j x * star (sineModeFun l k x)))
        (fun j ↦ continuous_const.mul
          ((continuous_sineModeFun l j).mul (continuous_sineModeFun l k).star))
        (hM_sum.mul_right (Real.sqrt (2 / l)))
        (fun j x ↦ by
          rw [norm_mul (c j), norm_mul (sineModeFun l j x), norm_star, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_sineModeFun_le l j x) (norm_sineModeFun_le l k x)
              (norm_nonneg _) (Real.sqrt_nonneg _))
            (norm_nonneg _))]
      have hterm : (fun j : ℕ ↦
          ∫ x in (0 : ℝ)..l, c j * (sineModeFun l j x * star (sineModeFun l k x))) =
          fun j : ℕ ↦ if j = k then c k else 0 := by
        ext j
        rw [intervalIntegral.integral_const_mul]
        have hij := inner_sineModeL2 hl k j
        rw [sineModeL2, sineModeL2, inner_toL2Interval_eq_pairing hl.le,
          TauCeti.l2IntervalPairing_apply] at hij
        rw [hij]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
      rw [hterm, tsum_ite_eq]
      exact HilbertBasis.repr_apply_apply (sineBasis l hl) u k
    exact (mem_h1ZeroSubmodule_iff l u).mpr
      ((memH1Zero_iff l u).mpr ⟨f, hf_h1, huf_eq ▸ coeFn_toL2Interval f _⟩)

/-- Sine-basis coordinates of `dirichletLaplacian l hl u` equal `μ_k * c_k`. -/
theorem sineBasis_repr_dirichletLaplacian {l : ℝ} (hl : 0 < l) (u : h2DirichletSubmodule l)
    (k : ℕ) :
    (sineBasis l hl).repr (dirichletLaplacian l hl u) k =
      (dirichletEigval l k : ℂ) * (sineBasis l hl).repr (u : L2Interval l) k := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_dirichletLaplacian_right hl u ⟨sineBasis l hl k, sineBasis_mem_h1ZeroSubmodule hl k⟩,
    weakDeriv_sineBasis hl k, inner_smul_left, Complex.conj_ofReal,
    inner_cosineModeL2_weakDeriv hl ⟨(u : L2Interval l),
      h2DirichletSubmodule_le_h1ZeroSubmodule l u.2⟩ k,
    HilbertBasis.repr_apply_apply, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (dirichletEigval_pos hl k).le]

/-- **Exact spectral characterization of $\mathfrak{D}(A) = H^2(0, l) \cap H_0^1(0, l)$**:
`u ∈ h2DirichletSubmodule l ↔ Summable fun k ↦ (dirichletEigval l k) ^ 2 * ‖repr u k‖ ^ 2`. -/
theorem mem_h2DirichletSubmodule_iff_summable {l : ℝ} (hl : 0 < l) (u : L2Interval l) :
    u ∈ h2DirichletSubmodule l ↔
      Summable fun k : ℕ ↦ (dirichletEigval l k) ^ 2 * ‖(sineBasis l hl).repr u k‖ ^ 2 := by
  constructor
  · intro hu
    let u2 : h2DirichletSubmodule l := ⟨u, hu⟩
    have hparseval := (sineBasis l hl).summable_norm_sq_inner (dirichletLaplacian l hl u2)
    refine hparseval.congr fun k ↦ ?_
    have hk := sineBasis_repr_dirichletLaplacian hl u2 k
    rw [HilbertBasis.repr_apply_apply] at hk
    rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dirichletEigval_pos hl k).le,
      mul_pow]
  · intro hsum
    have hsum1 : Summable fun k : ℕ ↦ dirichletEigval l k * ‖(sineBasis l hl).repr u k‖ ^ 2 := by
      have hc : 0 < (Real.pi / l) ^ 2 := by positivity [Real.pi_pos]
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (dirichletEigval_pos hl k).le (sq_nonneg _))
        (fun k ↦ ?_) (hsum.mul_left ((Real.pi / l) ^ 2)⁻¹)
      have hlow := sq_pi_div_le_dirichletEigval hl k
      have hprod : (Real.pi / l) ^ 2 * (dirichletEigval l k * ‖(sineBasis l hl).repr u k‖ ^ 2) ≤
          (dirichletEigval l k) ^ 2 * ‖(sineBasis l hl).repr u k‖ ^ 2 := calc
        (Real.pi / l) ^ 2 * (dirichletEigval l k * ‖(sineBasis l hl).repr u k‖ ^ 2)
            ≤ dirichletEigval l k * (dirichletEigval l k * ‖(sineBasis l hl).repr u k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hlow
            (mul_nonneg (dirichletEigval_pos hl k).le (sq_nonneg _))
        _ = (dirichletEigval l k) ^ 2 * ‖(sineBasis l hl).repr u k‖ ^ 2 := by ring
      exact (le_inv_mul_iff₀ hc).mpr hprod
    have hu1 : u ∈ h1ZeroSubmodule l := (mem_h1ZeroSubmodule_iff_summable hl u).mpr hsum1
    let c : ℕ → ℂ := fun k ↦ (sineBasis l hl).repr u k
    let d : ℕ → ℂ := fun k ↦ (Real.sqrt (dirichletEigval l k) : ℂ) * c k
    have hd_sq : Summable fun k : ℕ ↦ dirichletEigval l k * ‖d k‖ ^ 2 :=
      hsum.congr fun k ↦ by
        change (dirichletEigval l k) ^ 2 * ‖c k‖ ^ 2 = dirichletEigval l k * ‖d k‖ ^ 2
        simp only [d, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (dirichletEigval_pos hl k).le]
        ring
    have hd_abs : Summable fun k : ℕ ↦ ‖d k‖ := summable_norm_of_eigval_mul_sq hl hd_sq
    have hM_sum : Summable fun k : ℕ ↦ ‖d k‖ * Real.sqrt (2 / l) := hd_abs.mul_right _
    have hbound : ∀ k : ℕ, ∀ x : ℝ,
        ‖d k * cosineModeFun l k x‖ ≤ ‖d k‖ * Real.sqrt (2 / l) := fun k x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_cosineModeFun_le l k x) (norm_nonneg _)
    let g : ℝ → ℂ := fun x ↦ ∑' k : ℕ, d k * cosineModeFun l k x
    have hg_cont : Continuous g :=
      continuous_tsum (fun k ↦ continuous_const.mul (continuous_cosineModeFun l k)) hM_sum hbound
    let e : ℕ → ℂ := fun k ↦ -((dirichletEigval l k : ℂ) * c k)
    have he_lp : Memℓp e 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      refine hsum.congr fun k ↦ ?_
      change (dirichletEigval l k) ^ 2 * ‖c k‖ ^ 2 = ‖e k‖ ^ (2 : ℝ≥0∞).toReal
      simp only [e, ENNReal.toReal_ofNat, Real.rpow_two, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (dirichletEigval_pos hl k).le, mul_pow]
    let eLp : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨e, he_lp⟩
    let hLp : L2Interval l := (sineBasis l hl).repr.symm eLp
    have hh_hs : HasSum (fun k : ℕ ↦ e k • sineBasis l hl k) hLp := by
      have h0 := (sineBasis l hl).hasSum_repr hLp
      have hrep : (sineBasis l hl).repr hLp = eLp := LinearIsometryEquiv.apply_symm_apply _ eLp
      rw [hrep] at h0
      exact h0
    have hftc_g : ∀ t ∈ Ioo 0 l, ∫ s in (0 : ℝ)..t, (hLp : ℝ → ℂ) s = g t - g 0 := by
      intro t ht
      obtain ⟨ind, hind_apply⟩ := exists_inner_eq_intervalIntegral ht.1.le ht.2.le
      rw [← hind_apply hLp]
      have hsum_t := ((innerSL ℂ ind).hasSum hh_hs).tsum_eq
      rw [innerSL_apply_apply] at hsum_t
      have hg_sub : g t - g 0 =
          ∑' k : ℕ, (d k * cosineModeFun l k t - d k * cosineModeFun l k 0) :=
        ((Summable.of_norm_bounded hM_sum fun k ↦ hbound k t).tsum_sub
          (Summable.of_norm_bounded hM_sum fun k ↦ hbound k 0)).symm
      rw [← hsum_t, hg_sub]
      refine tsum_congr fun k ↦ ?_
      rw [innerSL_apply_apply, inner_smul_right, hind_apply (sineBasis l hl k),
        intervalIntegral_congr_ae_Ioo ht.1.le
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)
            (coeFn_sineBasis_ae_eq hl k))]
      have hint_k := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_cosineModeFun l k s)
        (((continuous_const.mul (continuous_sineModeFun l k)).neg).intervalIntegrable 0 t)
      simp_rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hint_k
      have hd_eq : d k = (dirichletFreq l k : ℂ) * c k := by
        change (Real.sqrt (dirichletEigval l k) : ℂ) * c k = (dirichletFreq l k : ℂ) * c k
        rw [sqrt_dirichletEigval hl k, dirichletFreq]
      have he_eq : e k = -((dirichletFreq l k : ℂ) ^ 2 * c k) := by
        change -((dirichletEigval l k : ℂ) * c k) = -((dirichletFreq l k : ℂ) ^ 2 * c k)
        rw [dirichletEigval_eq_freq_sq, Complex.ofReal_pow]
      rw [hd_eq, he_eq]
      calc
        -((dirichletFreq l k : ℂ) ^ 2 * c k) * ∫ s in (0 : ℝ)..t, sineModeFun l k s
            = ((dirichletFreq l k : ℂ) * c k) *
                (-((dirichletFreq l k : ℂ) * ∫ s in (0 : ℝ)..t, sineModeFun l k s)) := by ring
        _ = ((dirichletFreq l k : ℂ) * c k) * (cosineModeFun l k t - cosineModeFun l k 0) := by
          rw [hint_k]
        _ = (dirichletFreq l k : ℂ) * c k * cosineModeFun l k t -
              (dirichletFreq l k : ℂ) * c k * cosineModeFun l k 0 := by ring
    have hg_h1 : TauCeti.IsInH1Interval 0 l g :=
      TauCeti.isInH1Interval_of_integral_eq_sub hg_cont.continuousOn (Lp.memLp hLp) hftc_g
    let ug : L2Interval l := toL2Interval g hg_h1.isInL2Interval
    have hug_eq : ug = weakDeriv l hl ⟨u, hu1⟩ := by
      apply sub_eq_zero.mp
      refine eq_zero_of_integral_zero_and_inner_cosineModeL2_eq_zero hl
        (ug - weakDeriv l hl ⟨u, hu1⟩) ?_ ?_
      · have hg_mean : ∫ x in (0 : ℝ)..l, g x = 0 := by
          change ∫ x in (0 : ℝ)..l, (∑' j : ℕ, d j * cosineModeFun l j x) = 0
          rw [intervalIntegral_tsum_of_continuous
            (F := fun j x ↦ d j * cosineModeFun l j x)
            (fun j ↦ continuous_const.mul (continuous_cosineModeFun l j)) hM_sum hbound]
          have hzero : ∀ j : ℕ, ∫ x in (0 : ℝ)..l, d j * cosineModeFun l j x = 0 := fun j ↦ by
            rw [intervalIntegral.integral_const_mul]
            unfold cosineModeFun
            simp_rw [Complex.ofReal_mul]
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
            have hcos0 : ∫ x in (0 : ℝ)..l, Real.cos (((j : ℝ) + 1) * Real.pi * x / l) = 0 := by
              simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using
                integral_cos_int_pi hl (m := (j : ℤ) + 1) (by omega)
            simp [hcos0]
          simp [hzero]
        rw [intervalIntegral_congr_ae_Ioo hl.le (Lp.coeFn_sub ug (weakDeriv l hl ⟨u, hu1⟩))]
        simp only [Pi.sub_apply]
        have hcongr_ug := intervalIntegral_congr_ae_Ioo hl.le
          (coeFn_toL2Interval g hg_h1.isInL2Interval)
        change ∫ x in (0 : ℝ)..l, (ug : ℝ → ℂ) x = ∫ x in (0 : ℝ)..l, g x at hcongr_ug
        rw [intervalIntegral.integral_sub
            ((TauCeti.isInL2Interval_iff.mpr (Lp.memLp _)).intervalIntegrable hl.le)
            ((TauCeti.isInL2Interval_iff.mpr (Lp.memLp _)).intervalIntegrable hl.le),
          hcongr_ug, hg_mean, intervalIntegral_weakDeriv_eq_zero hl ⟨u, hu1⟩, sub_self]
      · intro k
        rw [inner_sub_right, inner_cosineModeL2_weakDeriv hl ⟨u, hu1⟩ k]
        have hug_cos : ⟪cosineModeL2 l k, ug⟫_ℂ = d k := by
          rw [cosineModeL2, inner_toL2Interval_eq_pairing hl.le, TauCeti.l2IntervalPairing_apply]
          have hmul_eq : (fun x ↦ g x * star (cosineModeFun l k x)) =
              fun x ↦ ∑' j : ℕ, d j * (cosineModeFun l j x * star (cosineModeFun l k x)) := by
            ext x; simp only [g, ← tsum_mul_right, mul_assoc]
          rw [hmul_eq, intervalIntegral_tsum_of_continuous
            (F := fun j x ↦ d j * (cosineModeFun l j x * star (cosineModeFun l k x)))
            (fun j ↦ continuous_const.mul
              ((continuous_cosineModeFun l j).mul (continuous_cosineModeFun l k).star))
            (hM_sum.mul_right (Real.sqrt (2 / l)))
            (fun j x ↦ by
              rw [norm_mul (d j), norm_mul (cosineModeFun l j x), norm_star, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (norm_cosineModeFun_le l j x) (norm_cosineModeFun_le l k x)
                  (norm_nonneg _) (Real.sqrt_nonneg _))
                (norm_nonneg _))]
          have hterm : (fun j : ℕ ↦
              ∫ x in (0 : ℝ)..l, d j * (cosineModeFun l j x * star (cosineModeFun l k x))) =
              fun j : ℕ ↦ if j = k then d k else 0 := by
            ext j
            rw [intervalIntegral.integral_const_mul]
            have hij := inner_cosineModeL2 hl k j
            rw [cosineModeL2, cosineModeL2, inner_toL2Interval_eq_pairing hl.le,
              TauCeti.l2IntervalPairing_apply] at hij
            rw [hij]
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk, Ne.symm hjk]
          rw [hterm, tsum_ite_eq]
        rw [hug_cos]
        exact sub_self _
    obtain ⟨f, hf, huf⟩ := memH1Zero_iff l u |>.mp (mem_h1ZeroSubmodule_iff l u |>.mp hu1)
    have hdf : deriv f =ᵐ[volume.restrict (Ioo 0 l)] g :=
      (coeFn_weakDeriv_ae_eq hl ⟨u, hu1⟩ hf huf).symm.trans
        (hug_eq ▸ coeFn_toL2Interval g _)
    exact (mem_h2DirichletSubmodule_iff l u).mpr
      ((memH2Dirichlet_iff l u).mpr ⟨f, g, hf, hg_h1, huf, hdf⟩)

end SpectralIdentification

end Papers.arxiv_2309_04906
