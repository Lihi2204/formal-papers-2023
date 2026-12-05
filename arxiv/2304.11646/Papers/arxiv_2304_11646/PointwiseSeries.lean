module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Convergence of Positive-Frequency Trigonometric Stieltjes Integrals

Formalization of Proposition 3.8 and sharpness of the same-sign frequency
hypothesis from Section 3.1 ("Pointwise Convergence", lines 468–520) of `arXiv:2304.11646`
(`main.tex`).

## Main declarations

- **Positive-frequency trigonometric series and Cauchy tail bounds**:
  `posFreqSeriesTrunc`, `posFreqSeries`, `posFreqSeriesRangeTrunc`, `posFreqSeriesRange`,
  `tendstoUniformly_posFreqSeriesTrunc`, `deriv_posFreqSeriesTrunc`,
  `norm_integral_posFreqSeriesTrunc_mul_deriv_sub_le`,
  `norm_integral_deriv_mul_posFreqSeriesTrunc_sub_le`,
  `exists_tendsto_integral_posFreqSeriesRangeTrunc_mul_deriv`,
  `exists_tendsto_integral_posFreqSeriesTrunc_mul_deriv`.
- **Opposite-sign frequency divergence sharpness**:
  `integral_oppositeSignFreq_zero_one`, `tendsto_norm_integral_oppositeSignFreq_atTop`,
  `not_exists_tendsto_integral_oppositeSignFreq`.

## Source correspondence

- Prop. 3.8 (`\label{prop:ref-2}`, lines 470–520) & sharpness (line 507):
  `posFreqSeriesTrunc`, `posFreqSeries`, `deriv_posFreqSeriesTrunc`,
  `norm_integral_posFreqSeriesTrunc_mul_deriv_sub_le`,
  `norm_integral_deriv_mul_posFreqSeriesTrunc_sub_le`,
  `exists_tendsto_integral_posFreqSeriesTrunc_mul_deriv`,
  `integral_oppositeSignFreq_zero_one`,
  `tendsto_norm_integral_oppositeSignFreq_atTop`,
  `not_exists_tendsto_integral_oppositeSignFreq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2304_11646

/-! ### 1. Positive-frequency trigonometric series and Stieltjes integral convergence -/

/-- One-indexed partial sum $\sum_{n=1}^N c_n e^{i \alpha_n t}$ on $\mathbb{R}$. -/
noncomputable def posFreqSeriesTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ))

theorem posFreqSeriesTrunc_def (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    posFreqSeriesTrunc c α N t =
      ∑ n ∈ Finset.Icc 1 N, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ)) := rfl

@[simp, grind =] theorem posFreqSeriesTrunc_apply (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    posFreqSeriesTrunc c α N t =
      ∑ n ∈ Finset.Icc 1 N, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ)) := rfl

/-- One-indexed infinite trigonometric series $\sum_{n=1}^\infty c_n e^{i \alpha_n t}$. -/
noncomputable def posFreqSeries (c : ℕ → ℂ) (α : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, c (n + 1) * Complex.exp (Complex.I * (α (n + 1) : ℂ) * (t : ℂ))

theorem posFreqSeries_def (c : ℕ → ℂ) (α : ℕ → ℝ) (t : ℝ) :
    posFreqSeries c α t =
      ∑' n : ℕ, c (n + 1) * Complex.exp (Complex.I * (α (n + 1) : ℂ) * (t : ℂ)) := rfl

@[simp, grind =] theorem posFreqSeries_apply (c : ℕ → ℂ) (α : ℕ → ℝ) (t : ℝ) :
    posFreqSeries c α t =
      ∑' n : ℕ, c (n + 1) * Complex.exp (Complex.I * (α (n + 1) : ℂ) * (t : ℂ)) := rfl

/-- Zero-indexed partial sum $\sum_{n=0}^{N-1} c_n e^{i \alpha_n t}$ over `Finset.range N`. -/
noncomputable def posFreqSeriesRangeTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ))

theorem posFreqSeriesRangeTrunc_def (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    posFreqSeriesRangeTrunc c α N t =
      ∑ n ∈ Finset.range N, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ)) := rfl

@[simp, grind =] theorem posFreqSeriesRangeTrunc_apply (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    posFreqSeriesRangeTrunc c α N t =
      ∑ n ∈ Finset.range N, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ)) := rfl

/-- Zero-indexed infinite trigonometric series $\sum_{n=0}^\infty c_n e^{i \alpha_n t}$. -/
noncomputable def posFreqSeriesRange (c : ℕ → ℂ) (α : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ))

theorem posFreqSeriesRange_def (c : ℕ → ℂ) (α : ℕ → ℝ) (t : ℝ) :
    posFreqSeriesRange c α t =
      ∑' n : ℕ, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ)) := rfl

@[simp, grind =] theorem posFreqSeriesRange_apply (c : ℕ → ℂ) (α : ℕ → ℝ) (t : ℝ) :
    posFreqSeriesRange c α t =
      ∑' n : ℕ, c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ)) := rfl

/-- Index-shift identity relating `posFreqSeriesTrunc` to `posFreqSeriesRangeTrunc`. -/
theorem posFreqSeriesTrunc_eq_posFreqSeriesRangeTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    posFreqSeriesTrunc c α N t =
      posFreqSeriesRangeTrunc (fun n ↦ c (n + 1)) (fun n ↦ α (n + 1)) N t := by
  rw [posFreqSeriesTrunc_def, posFreqSeriesRangeTrunc_def]
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), Finset.sum_range_succ, ih]

/-- Index-shift identity relating `posFreqSeries` to `posFreqSeriesRange`. -/
theorem posFreqSeries_eq_posFreqSeriesRange (c : ℕ → ℂ) (α : ℕ → ℝ) (t : ℝ) :
    posFreqSeries c α t = posFreqSeriesRange (fun n ↦ c (n + 1)) (fun n ↦ α (n + 1)) t := rfl

private lemma norm_term_eq (z : ℂ) (ω t : ℝ) :
    ‖z * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = ‖z‖ := by
  rw [norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma summable_posFreqSeriesRange_term {c : ℕ → ℂ} (hc : Summable (fun n ↦ ‖c n‖))
    (α : ℕ → ℝ) (t : ℝ) :
    Summable (fun n : ℕ ↦ c n * Complex.exp (Complex.I * (α n : ℂ) * (t : ℂ))) :=
  Summable.of_norm_bounded hc fun n ↦ (norm_term_eq (c n) (α n) t).le

/-- Pointwise summability of `posFreqSeries` under $\sum_{n=0}^\infty \|c_n\| < \infty$. -/
theorem summable_posFreqSeries_term {c : ℕ → ℂ} (hc : Summable (fun n ↦ ‖c n‖))
    (α : ℕ → ℝ) (t : ℝ) :
    Summable (fun n : ℕ ↦ c (n + 1) * Complex.exp (Complex.I * (α (n + 1) : ℂ) * (t : ℂ))) :=
  summable_posFreqSeriesRange_term ((summable_nat_add_iff 1).mpr hc) (fun n ↦ α (n + 1)) t

/-- Uniform convergence of `posFreqSeriesRangeTrunc c α N` to `posFreqSeriesRange c α`. -/
theorem tendstoUniformly_posFreqSeriesRangeTrunc {c : ℕ → ℂ} (hc : Summable (fun n ↦ ‖c n‖))
    (α : ℕ → ℝ) :
    TendstoUniformly (posFreqSeriesRangeTrunc c α) (posFreqSeriesRange c α) Filter.atTop :=
  tendstoUniformly_tsum_nat hc fun n t ↦ (norm_term_eq (c n) (α n) t).le

/-- Uniform convergence of `posFreqSeriesTrunc c α N` to `posFreqSeries c α`. -/
theorem tendstoUniformly_posFreqSeriesTrunc {c : ℕ → ℂ} (hc : Summable (fun n ↦ ‖c n‖))
    (α : ℕ → ℝ) :
    TendstoUniformly (posFreqSeriesTrunc c α) (posFreqSeries c α) Filter.atTop := by
  rw [show posFreqSeriesTrunc c α = posFreqSeriesRangeTrunc (fun n ↦ c (n + 1))
      (fun n ↦ α (n + 1)) from funext₂ (posFreqSeriesTrunc_eq_posFreqSeriesRangeTrunc c α)]
  exact tendstoUniformly_posFreqSeriesRangeTrunc ((summable_nat_add_iff 1).mpr hc) _

private lemma contDiff_cexp_term (z : ℂ) (ω : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ z * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
  contDiff_const.mul
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

/-- Smoothness ($C^\infty$) of `posFreqSeriesRangeTrunc c α N`. -/
theorem contDiff_posFreqSeriesRangeTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (posFreqSeriesRangeTrunc c α N) :=
  ContDiff.sum fun n _ ↦ contDiff_cexp_term (c n) (α n)

/-- Smoothness ($C^\infty$) of `posFreqSeriesTrunc c α N`. -/
theorem contDiff_posFreqSeriesTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (posFreqSeriesTrunc c α N) :=
  ContDiff.sum fun n _ ↦ contDiff_cexp_term (c n) (α n)

private lemma hasDerivAt_cexp_term (z : ℂ) (ω r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ z * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      ((Complex.I * (ω : ℂ)) * z * Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ))) r := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (ω : ℂ) * (t : ℂ))
      (Complex.I * (ω : ℂ)) r := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (Complex.I * (ω : ℂ))
  simpa only [mul_comm, mul_left_comm, mul_assoc] using (hlin.cexp).const_mul z

/-- Exact `HasDerivAt` formula for `posFreqSeriesRangeTrunc c α N`. -/
theorem hasDerivAt_posFreqSeriesRangeTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    HasDerivAt (posFreqSeriesRangeTrunc c α N) (∑ n ∈ Finset.range N,
      (Complex.I * (α n : ℂ)) * c n * Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ))) r :=
  HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_cexp_term (c n) (α n) r

/-- Exact derivative formula for `posFreqSeriesRangeTrunc c α N`. -/
theorem deriv_posFreqSeriesRangeTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    deriv (posFreqSeriesRangeTrunc c α N) r = ∑ n ∈ Finset.range N,
      (Complex.I * (α n : ℂ)) * c n * Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ)) :=
  (hasDerivAt_posFreqSeriesRangeTrunc c α N r).deriv

/-- Exact `HasDerivAt` formula for `posFreqSeriesTrunc c α N`. -/
theorem hasDerivAt_posFreqSeriesTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    HasDerivAt (posFreqSeriesTrunc c α N) (∑ n ∈ Finset.Icc 1 N,
      (Complex.I * (α n : ℂ)) * c n * Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ))) r :=
  HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_cexp_term (c n) (α n) r

/-- Exact derivative formula for `posFreqSeriesTrunc c α N`:
$f_N'(r) = \sum_{n=1}^N (i \alpha_n) c_n e^{i \alpha_n r}$. -/
theorem deriv_posFreqSeriesTrunc (c : ℕ → ℂ) (α : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    deriv (posFreqSeriesTrunc c α N) r = ∑ n ∈ Finset.Icc 1 N,
      (Complex.I * (α n : ℂ)) * c n * Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ)) :=
  (hasDerivAt_posFreqSeriesTrunc c α N r).deriv

private lemma integral_cexp_I_mul_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (s t : ℝ) :
    ∫ r in s..t, Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ)) =
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
        Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) / (Complex.I * (ω : ℂ)) := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hderiv : ∀ r ∈ Set.uIcc s t,
      HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) / (Complex.I * (ω : ℂ)))
        (Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ))) r := fun r _ ↦ by
    have h1 := hasDerivAt_cexp_term (1 : ℂ) ω r
    simp only [one_mul, mul_one] at h1
    simpa only [mul_comm (Complex.I * (ω : ℂ)), mul_div_cancel_right₀ _ hIω] using
      h1.div_const (Complex.I * (ω : ℂ))
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (r : ℂ))) MeasureTheory.volume s t :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable s t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma norm_freq_kernel_le_two {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀) (s t : ℝ) :
    ‖(Complex.I * (β₀ : ℂ)) *
        ((Complex.exp (Complex.I * ((α₀ + β₀ : ℝ) : ℂ) * (t : ℂ)) -
          Complex.exp (Complex.I * ((α₀ + β₀ : ℝ) : ℂ) * (s : ℂ))) /
          (Complex.I * ((α₀ + β₀ : ℝ) : ℂ)))‖ ≤ 2 := by
  have hsum : 0 < α₀ + β₀ := add_pos hα hβ
  have ht := norm_term_eq 1 (α₀ + β₀) t
  have hs := norm_term_eq 1 (α₀ + β₀) s
  simp only [one_mul, norm_one] at ht hs
  have hdiff : ‖Complex.exp (Complex.I * ((α₀ + β₀ : ℝ) : ℂ) * (t : ℂ)) -
      Complex.exp (Complex.I * ((α₀ + β₀ : ℝ) : ℂ) * (s : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [ht, hs]; norm_num)
  rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hβ.le, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hsum.le]
  calc β₀ * (‖Complex.exp (Complex.I * ((α₀ + β₀ : ℝ) : ℂ) * (t : ℂ)) -
          Complex.exp (Complex.I * ((α₀ + β₀ : ℝ) : ℂ) * (s : ℂ))‖ / (α₀ + β₀))
      ≤ β₀ * (2 / (α₀ + β₀)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff hsum.le) hβ.le
    _ = 2 * (β₀ / (α₀ + β₀)) := by ring
    _ ≤ 2 * 1 := by gcongr; exact (div_le_one hsum).mpr (by linarith)
    _ = 2 := mul_one 2

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun r ↦ ∑ i ∈ s, f i r) MeasureTheory.volume a b := by
  rw [show (fun r ↦ ∑ i ∈ s, f i r) = ∑ i ∈ s, f i from by ext r; simp only [Finset.sum_apply]]
  exact IntervalIntegrable.sum s h

private lemma norm_integral_finset_posFreq_le (c d : ℕ → ℂ) (α β : ℕ → ℝ)
    (A B : Finset ℕ) (hα : ∀ n ∈ A, 0 < α n) (hβ : ∀ m ∈ B, 0 < β m) (s t : ℝ) :
    ‖∫ r in s..t, (∑ n ∈ A, c n * Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ))) *
        (∑ m ∈ B, (Complex.I * (β m : ℂ)) * d m *
          Complex.exp (Complex.I * (β m : ℂ) * (r : ℂ)))‖ ≤
      2 * (∑ n ∈ A, ‖c n‖) * (∑ m ∈ B, ‖d m‖) := by
  have hint_inner : ∀ n m : ℕ, IntervalIntegrable
      (fun r : ℝ ↦ (c n * d m * (Complex.I * (β m : ℂ))) *
        Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (r : ℂ))) MeasureTheory.volume s t :=
    fun n m ↦ (contDiff_cexp_term _ (α n + β m)).continuous.intervalIntegrable s t
  have hint_outer : ∀ n ∈ A, IntervalIntegrable
      (fun r : ℝ ↦ ∑ m ∈ B, (c n * d m * (Complex.I * (β m : ℂ))) *
        Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (r : ℂ))) MeasureTheory.volume s t :=
    fun n _ ↦ intervalIntegrable_finset_sum_fun B fun m _ ↦ hint_inner n m
  have hprod : ∀ r : ℝ, (∑ n ∈ A, c n * Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ))) *
      (∑ m ∈ B, (Complex.I * (β m : ℂ)) * d m * Complex.exp (Complex.I * (β m : ℂ) * (r : ℂ))) =
      ∑ n ∈ A, ∑ m ∈ B, (c n * d m * (Complex.I * (β m : ℂ))) *
        Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (r : ℂ)) := fun r ↦ by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ)) *
        Complex.exp (Complex.I * (β m : ℂ) * (r : ℂ)) =
        Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (r : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (c n * Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ))) *
          ((Complex.I * (β m : ℂ)) * d m * Complex.exp (Complex.I * (β m : ℂ) * (r : ℂ)))
        = (c n * d m * (Complex.I * (β m : ℂ))) * (Complex.exp (Complex.I * (α n : ℂ) * (r : ℂ)) *
            Complex.exp (Complex.I * (β m : ℂ) * (r : ℂ))) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hprod]; rw [intervalIntegral.integral_finsetSum hint_outer]
  have heval : (∑ n ∈ A, ∫ r in s..t, ∑ m ∈ B, (c n * d m * (Complex.I * (β m : ℂ))) *
        Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (r : ℂ))) =
      ∑ n ∈ A, ∑ m ∈ B, (c n * d m) * ((Complex.I * (β m : ℂ)) *
        ((Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (t : ℂ)) -
          Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (s : ℂ))) /
          (Complex.I * ((α n + β m : ℝ) : ℂ)))) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [intervalIntegral.integral_finsetSum (fun m _ ↦ hint_inner n m)]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [intervalIntegral.integral_const_mul,
          integral_cexp_I_mul_of_ne_zero (add_pos (hα n hn) (hβ m hm)).ne', mul_assoc]
  rw [heval]
  calc ‖∑ n ∈ A, ∑ m ∈ B, (c n * d m) * ((Complex.I * (β m : ℂ)) *
          ((Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (t : ℂ)) -
            Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (s : ℂ))) /
            (Complex.I * ((α n + β m : ℝ) : ℂ))))‖
      ≤ ∑ n ∈ A, ‖∑ m ∈ B, (c n * d m) * ((Complex.I * (β m : ℂ)) *
          ((Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (t : ℂ)) -
            Complex.exp (Complex.I * ((α n + β m : ℝ) : ℂ) * (s : ℂ))) /
            (Complex.I * ((α n + β m : ℝ) : ℂ))))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ A, ∑ m ∈ B, (2 * ‖c n‖ * ‖d m‖) :=
        Finset.sum_le_sum fun n hn ↦ (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m hm ↦ by
          rw [norm_mul, norm_mul]
          exact (mul_le_mul_of_nonneg_left (norm_freq_kernel_le_two (hα n hn) (hβ m hm) s t)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ = 2 * (∑ n ∈ A, ‖c n‖) * (∑ m ∈ B, ‖d m‖) := by
        rw [show ∑ n ∈ A, ∑ m ∈ B, 2 * ‖c n‖ * ‖d m‖ =
            ∑ n ∈ A, (2 * ‖c n‖) * ∑ m ∈ B, ‖d m‖ from
          Finset.sum_congr rfl fun n _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum],
          ← Finset.sum_mul, ← Finset.mul_sum]

private lemma sum_Icc_sub_sum_Icc {E : Type*} [AddCommGroup E] (f : ℕ → E) {M N : ℕ}
    (hMN : M ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, f n) - (∑ n ∈ Finset.Icc 1 M, f n) =
      ∑ n ∈ Finset.Icc (M + 1) N, f n := by
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hunion : Finset.Icc 1 M ∪ Finset.Icc (M + 1) N = Finset.Icc 1 N := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma sum_range_sub_sum_range {E : Type*} [AddCommGroup E] (f : ℕ → E) {M N : ℕ}
    (hMN : M ≤ N) :
    (∑ n ∈ Finset.range N, f n) - (∑ n ∈ Finset.range M, f n) = ∑ n ∈ Finset.Ico M N, f n := by
  rw [← Finset.sum_range_add_sum_Ico f hMN, add_sub_cancel_left]

/-- First Cauchy tail estimate for positive-frequency partial sums ($M \le N$). -/
theorem norm_integral_posFreqSeriesTrunc_mul_deriv_sub_le {c d : ℕ → ℂ} {α β : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 < α n) (hβ : ∀ n, 1 ≤ n → 0 < β n) {M N : ℕ} (hMN : M ≤ N) (s t : ℝ) :
    ‖∫ r in s..t, posFreqSeriesTrunc c α N r *
        (deriv (posFreqSeriesTrunc d β N) r - deriv (posFreqSeriesTrunc d β M) r)‖ ≤
      2 * (∑ n₁ ∈ Finset.Icc 1 N, ‖c n₁‖) * (∑ n₂ ∈ Finset.Icc (M + 1) N, ‖d n₂‖) := by
  simp_rw [show ∀ r : ℝ, posFreqSeriesTrunc c α N r *
      (deriv (posFreqSeriesTrunc d β N) r - deriv (posFreqSeriesTrunc d β M) r) =
      (∑ n₁ ∈ Finset.Icc 1 N, c n₁ * Complex.exp (Complex.I * (α n₁ : ℂ) * (r : ℂ))) *
      (∑ n₂ ∈ Finset.Icc (M + 1) N, (Complex.I * (β n₂ : ℂ)) * d n₂ *
        Complex.exp (Complex.I * (β n₂ : ℂ) * (r : ℂ))) from fun r ↦ by
    rw [posFreqSeriesTrunc_def, deriv_posFreqSeriesTrunc, deriv_posFreqSeriesTrunc,
      sum_Icc_sub_sum_Icc _ hMN]]
  exact norm_integral_finset_posFreq_le c d α β (Finset.Icc 1 N) (Finset.Icc (M + 1) N)
    (fun n hn ↦ hα n (Finset.mem_Icc.mp hn).1)
    (fun m hm ↦ hβ m (by have := (Finset.mem_Icc.mp hm).1; omega)) s t

/-- Second Cauchy tail estimate for positive-frequency partial sums ($M \le N$). -/
theorem norm_integral_deriv_mul_posFreqSeriesTrunc_sub_le {c d : ℕ → ℂ} {α β : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 < α n) (hβ : ∀ n, 1 ≤ n → 0 < β n) {M N : ℕ} (hMN : M ≤ N) (s t : ℝ) :
    ‖∫ r in s..t, deriv (posFreqSeriesTrunc d β M) r *
        (posFreqSeriesTrunc c α N r - posFreqSeriesTrunc c α M r)‖ ≤
      2 * (∑ n₁ ∈ Finset.Icc (M + 1) N, ‖c n₁‖) * (∑ n₂ ∈ Finset.Icc 1 N, ‖d n₂‖) := by
  simp_rw [show ∀ r : ℝ, deriv (posFreqSeriesTrunc d β M) r *
      (posFreqSeriesTrunc c α N r - posFreqSeriesTrunc c α M r) =
      (∑ n₁ ∈ Finset.Icc (M + 1) N, c n₁ * Complex.exp (Complex.I * (α n₁ : ℂ) * (r : ℂ))) *
      (∑ n₂ ∈ Finset.Icc 1 M, (Complex.I * (β n₂ : ℂ)) * d n₂ *
        Complex.exp (Complex.I * (β n₂ : ℂ) * (r : ℂ))) from fun r ↦ by
    rw [mul_comm, posFreqSeriesTrunc_def, posFreqSeriesTrunc_def, deriv_posFreqSeriesTrunc,
      sum_Icc_sub_sum_Icc _ hMN]]
  have hle : ∑ n₂ ∈ Finset.Icc 1 M, ‖d n₂‖ ≤ ∑ n₂ ∈ Finset.Icc 1 N, ‖d n₂‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN) fun _ _ _ ↦
      norm_nonneg _
  exact (norm_integral_finset_posFreq_le c d α β (Finset.Icc (M + 1) N) (Finset.Icc 1 M)
    (fun n hn ↦ hα n (by have := (Finset.mem_Icc.mp hn).1; omega))
    (fun m hm ↦ hβ m (Finset.mem_Icc.mp hm).1) s t).trans
    (mul_le_mul_of_nonneg_left hle
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))

/-- Zero-indexed pointwise convergence of positive-frequency trigonometric Stieltjes integrals. -/
theorem exists_tendsto_integral_posFreqSeriesRangeTrunc_mul_deriv {c d : ℕ → ℂ} {α β : ℕ → ℝ}
    (hα : ∀ n : ℕ, 0 < α n) (hβ : ∀ n : ℕ, 0 < β n)
    (hc : Summable (fun n ↦ ‖c n‖)) (hd : Summable (fun n ↦ ‖d n‖)) (s t : ℝ) :
    ∃ L : ℂ, Filter.Tendsto (fun N ↦ ∫ r in s..t,
      posFreqSeriesRangeTrunc c α N r * deriv (posFreqSeriesRangeTrunc d β N) r)
      Filter.atTop (𝓝 L) := by
  let S : ℕ → ℂ := fun N ↦ ∫ r in s..t,
    posFreqSeriesRangeTrunc c α N r * deriv (posFreqSeriesRangeTrunc d β N) r
  suffices hC : CauchySeq S from cauchySeq_tendsto_of_complete hC
  have hstep : ∀ {M N : ℕ}, M ≤ N → ‖S N - S M‖ ≤
      2 * (∑' n, ‖c n‖) * (∑ n₂ ∈ Finset.Ico M N, ‖d n₂‖) +
      2 * (∑ n₁ ∈ Finset.Ico M N, ‖c n₁‖) * (∑' n, ‖d n‖) := by
    intro M N hMN
    have hcf : ∀ K, Continuous (posFreqSeriesRangeTrunc c α K) :=
      fun K ↦ (contDiff_posFreqSeriesRangeTrunc c α K).continuous
    have hcg' : ∀ K, Continuous (deriv (posFreqSeriesRangeTrunc d β K)) :=
      fun K ↦ (contDiff_posFreqSeriesRangeTrunc d β K).continuous_deriv (by simp)
    have hsplit : S N - S M = (∫ r in s..t, posFreqSeriesRangeTrunc c α N r *
          (deriv (posFreqSeriesRangeTrunc d β N) r - deriv (posFreqSeriesRangeTrunc d β M) r)) +
        (∫ r in s..t, (posFreqSeriesRangeTrunc c α N r - posFreqSeriesRangeTrunc c α M r) *
          deriv (posFreqSeriesRangeTrunc d β M) r) := by
      have hint_prod : ∀ K : ℕ, IntervalIntegrable
          (fun r ↦ posFreqSeriesRangeTrunc c α K r * deriv (posFreqSeriesRangeTrunc d β K) r)
          MeasureTheory.volume s t := fun K ↦ ((hcf K).mul (hcg' K)).intervalIntegrable s t
      have hint1 : IntervalIntegrable (fun r ↦ posFreqSeriesRangeTrunc c α N r *
          (deriv (posFreqSeriesRangeTrunc d β N) r - deriv (posFreqSeriesRangeTrunc d β M) r))
          MeasureTheory.volume s t :=
        ((hcf N).mul ((hcg' N).sub (hcg' M))).intervalIntegrable s t
      have hint2 : IntervalIntegrable (fun r ↦ (posFreqSeriesRangeTrunc c α N r -
          posFreqSeriesRangeTrunc c α M r) * deriv (posFreqSeriesRangeTrunc d β M) r)
          MeasureTheory.volume s t :=
        (((hcf N).sub (hcf M)).mul (hcg' M)).intervalIntegrable s t
      dsimp only [S]
      rw [← intervalIntegral.integral_sub (hint_prod N) (hint_prod M),
        ← intervalIntegral.integral_add hint1 hint2]
      congr 1; ext r; ring
    have hb1 : ‖∫ r in s..t, posFreqSeriesRangeTrunc c α N r *
        (deriv (posFreqSeriesRangeTrunc d β N) r - deriv (posFreqSeriesRangeTrunc d β M) r)‖ ≤
        2 * (∑' n, ‖c n‖) * (∑ n₂ ∈ Finset.Ico M N, ‖d n₂‖) := by
      simp_rw [show ∀ r : ℝ, posFreqSeriesRangeTrunc c α N r *
          (deriv (posFreqSeriesRangeTrunc d β N) r - deriv (posFreqSeriesRangeTrunc d β M) r) =
          (∑ n₁ ∈ Finset.range N, c n₁ * Complex.exp (Complex.I * (α n₁ : ℂ) * (r : ℂ))) *
          (∑ n₂ ∈ Finset.Ico M N, (Complex.I * (β n₂ : ℂ)) * d n₂ *
            Complex.exp (Complex.I * (β n₂ : ℂ) * (r : ℂ))) from fun r ↦ by
        rw [posFreqSeriesRangeTrunc_def, deriv_posFreqSeriesRangeTrunc,
          deriv_posFreqSeriesRangeTrunc, sum_range_sub_sum_range _ hMN]]
      exact (norm_integral_finset_posFreq_le c d α β (Finset.range N) (Finset.Ico M N)
        (fun n _ ↦ hα n) (fun m _ ↦ hβ m) s t).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hc.sum_le_tsum _ fun _ _ ↦ norm_nonneg _) zero_le_two)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    have hb2 : ‖∫ r in s..t, (posFreqSeriesRangeTrunc c α N r - posFreqSeriesRangeTrunc c α M r) *
        deriv (posFreqSeriesRangeTrunc d β M) r‖ ≤
        2 * (∑ n₁ ∈ Finset.Ico M N, ‖c n₁‖) * (∑' n, ‖d n‖) := by
      simp_rw [show ∀ r : ℝ, (posFreqSeriesRangeTrunc c α N r - posFreqSeriesRangeTrunc c α M r) *
          deriv (posFreqSeriesRangeTrunc d β M) r =
          (∑ n₁ ∈ Finset.Ico M N, c n₁ * Complex.exp (Complex.I * (α n₁ : ℂ) * (r : ℂ))) *
          (∑ n₂ ∈ Finset.range M, (Complex.I * (β n₂ : ℂ)) * d n₂ *
            Complex.exp (Complex.I * (β n₂ : ℂ) * (r : ℂ))) from fun r ↦ by
        rw [posFreqSeriesRangeTrunc_def, posFreqSeriesRangeTrunc_def,
          deriv_posFreqSeriesRangeTrunc, sum_range_sub_sum_range _ hMN]]
      exact (norm_integral_finset_posFreq_le c d α β (Finset.Ico M N) (Finset.range M)
        (fun n _ ↦ hα n) (fun m _ ↦ hβ m) s t).trans (mul_le_mul_of_nonneg_left
          (hd.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
          (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  rw [Metric.cauchySeq_iff']; intro ε hε
  let B : ℝ := ∑' n, ‖c n‖ + ∑' n, ‖d n‖ + 1
  have htsum_c : 0 ≤ ∑' n, ‖c n‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  have htsum_d : 0 ≤ ∑' n, ‖d n‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := ε / (2 * B)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Mc, hMc⟩ := Metric.cauchySeq_iff.mp hc.hasSum.tendsto_sum_nat.cauchySeq δ hδ
  obtain ⟨Md, hMd⟩ := Metric.cauchySeq_iff.mp hd.hasSum.tendsto_sum_nat.cauchySeq δ hδ
  refine ⟨max Mc Md, fun N hN ↦ ?_⟩
  have hIc : ∑ n ∈ Finset.Ico (max Mc Md) N, ‖c n‖ < δ := by
    have hdist := hMc N ((le_max_left Mc Md).trans hN) (max Mc Md) (le_max_left Mc Md)
    rwa [Real.dist_eq, sum_range_sub_sum_range _ hN,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hdist
  have hId : ∑ n ∈ Finset.Ico (max Mc Md) N, ‖d n‖ < δ := by
    have hdist := hMd N ((le_max_right Mc Md).trans hN) (max Mc Md) (le_max_right Mc Md)
    rwa [Real.dist_eq, sum_range_sub_sum_range _ hN,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hdist
  rw [dist_eq_norm]
  calc ‖S N - S (max Mc Md)‖
      ≤ 2 * (∑' n, ‖c n‖) * (∑ n₂ ∈ Finset.Ico (max Mc Md) N, ‖d n₂‖) +
          2 * (∑ n₁ ∈ Finset.Ico (max Mc Md) N, ‖c n₁‖) * (∑' n, ‖d n‖) := hstep hN
    _ ≤ 2 * (∑' n, ‖c n‖) * δ + 2 * δ * (∑' n, ‖d n‖) := by gcongr
    _ = 2 * δ * (∑' n, ‖c n‖ + ∑' n, ‖d n‖) := by ring
    _ < 2 * δ * B := mul_lt_mul_of_pos_left (by dsimp [B]; linarith) (by positivity)
    _ = ε := by dsimp [δ]; field_simp [hB_pos.ne']

/-- Pointwise convergence of positive-frequency trigonometric Stieltjes integrals: given
$\alpha_n > 0$ and $\beta_n > 0$ for all $n \ge 1$ and $\sum \|c_n\| < \infty$,
$\sum \|d_n\| < \infty$, the Stieltjes integrals $\int_s^t f_N(r) g_N'(r)\,\mathrm{d}r$ of
$f_N(t) = \sum_{n=1}^N c_n e^{i \alpha_n t}$ and $g_N(t) = \sum_{n=1}^N d_n e^{i \beta_n t}$
converge as $N \to \infty$ for all $s, t \in \mathbb{R}$. -/
theorem exists_tendsto_integral_posFreqSeriesTrunc_mul_deriv {c d : ℕ → ℂ} {α β : ℕ → ℝ}
    (hα : ∀ n, 1 ≤ n → 0 < α n) (hβ : ∀ n, 1 ≤ n → 0 < β n)
    (hc : Summable (fun n ↦ ‖c n‖)) (hd : Summable (fun n ↦ ‖d n‖)) (s t : ℝ) :
    ∃ L : ℂ, Filter.Tendsto (fun N ↦ ∫ r in s..t,
      posFreqSeriesTrunc c α N r * deriv (posFreqSeriesTrunc d β N) r) Filter.atTop (𝓝 L) := by
  rw [show (fun N ↦ ∫ r in s..t, posFreqSeriesTrunc c α N r * deriv (posFreqSeriesTrunc d β N) r)
      = (fun N ↦ ∫ r in s..t,
          posFreqSeriesRangeTrunc (fun n ↦ c (n + 1)) (fun n ↦ α (n + 1)) N r *
            deriv (posFreqSeriesRangeTrunc (fun n ↦ d (n + 1)) (fun n ↦ β (n + 1)) N) r) from
      funext fun N ↦ by rw [show posFreqSeriesTrunc c α N = posFreqSeriesRangeTrunc
        (fun n ↦ c (n + 1)) (fun n ↦ α (n + 1)) N from
        funext (posFreqSeriesTrunc_eq_posFreqSeriesRangeTrunc c α N),
      show posFreqSeriesTrunc d β N = posFreqSeriesRangeTrunc (fun n ↦ d (n + 1))
        (fun n ↦ β (n + 1)) N from funext (posFreqSeriesTrunc_eq_posFreqSeriesRangeTrunc d β N)]]
  exact exists_tendsto_integral_posFreqSeriesRangeTrunc_mul_deriv
    (fun n ↦ hα (n + 1) (Nat.le_add_left 1 n)) (fun n ↦ hβ (n + 1) (Nat.le_add_left 1 n))
    ((summable_nat_add_iff 1).mpr hc) ((summable_nat_add_iff 1).mpr hd) s t

/-! ### 2. Sharpness of the positive-frequency hypothesis -/

private lemma cexp_pow_two_pi_I (k : ℕ) (hk : 1 ≤ k) :
    Complex.exp (Complex.I * (((2 : ℝ) ^ k * Real.pi : ℝ) : ℂ)) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have h2pow : (((2 : ℝ) ^ (m + 1) * Real.pi : ℝ) : ℂ) =
      (((2 ^ m : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) := by
    push_cast; rw [pow_succ']; ring
  rw [mul_comm Complex.I _, h2pow, mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I (2 ^ m : ℕ)

private lemma integral_cexp_opposite_sign (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    ∫ r in (0 : ℝ)..1,
      Complex.exp (Complex.I * (((2 : ℝ) ^ n₁ * Real.pi - (2 : ℝ) ^ n₂ * Real.pi : ℝ) : ℂ) *
        (r : ℂ)) = if n₁ = n₂ then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, one_smul]
  · have hne : (2 : ℝ) ^ n₁ * Real.pi - (2 : ℝ) ^ n₂ * Real.pi ≠ 0 := fun heq ↦ h <| by
      exact_mod_cast pow_right_injective₀ (by norm_num) (by norm_num)
        (mul_right_cancel₀ Real.pi_ne_zero (sub_eq_zero.mp heq))
    rw [integral_cexp_I_mul_of_ne_zero hne]
    have h1 : Complex.exp (Complex.I * (((2 : ℝ) ^ n₁ * Real.pi -
        (2 : ℝ) ^ n₂ * Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have hexp : Complex.I * (((2 : ℝ) ^ n₁ * Real.pi - (2 : ℝ) ^ n₂ * Real.pi : ℝ) : ℂ) *
            ((1 : ℝ) : ℂ) =
          Complex.I * (((2 : ℝ) ^ n₁ * Real.pi : ℝ) : ℂ) -
            Complex.I * (((2 : ℝ) ^ n₂ * Real.pi : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp, Complex.exp_sub, cexp_pow_two_pi_I n₁ hn₁, cexp_pow_two_pi_I n₂ hn₂, div_one]
    simp only [Complex.ofReal_one] at h1
    rw [Complex.ofReal_one, h1]; simp

private noncomputable def negHalfPowC (n : ℕ) : ℂ := (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)

private lemma summable_norm_negHalfPowC : Summable (fun n : ℕ ↦ ‖negHalfPowC n‖) := by
  have hq : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine (summable_geometric_of_lt_one (by positivity) hq).congr fun n ↦ ?_
  dsimp [negHalfPowC]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-- Exact evaluation on $[0, 1]$ showing necessity of same-sign frequencies: for
$c_n = d_n = 2^{-n/2}$ ($\sum \|c_n\| < \infty$) with $\alpha_n = 2^n \pi > 0$ and
$\beta_n = -2^n \pi < 0$, the integral $\int_0^1 f_N(r) g_N'(r)\,\mathrm{d}r$ equals
$-i \pi N$. -/
theorem integral_oppositeSignFreq_zero_one (N : ℕ) :
    (∫ r in (0 : ℝ)..1,
      posFreqSeriesTrunc (fun n ↦ (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ))
        (fun n ↦ (2 : ℝ) ^ n * Real.pi) N r *
      deriv (fun u : ℝ ↦ posFreqSeriesTrunc (fun n ↦ (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ))
        (fun n ↦ -((2 : ℝ) ^ n * Real.pi)) N u) r) =
      -Complex.I * (Real.pi : ℂ) * (N : ℂ) := by
  let c : ℕ → ℂ := fun n ↦ (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
  let α : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n * Real.pi
  let β : ℕ → ℝ := fun n ↦ -((2 : ℝ) ^ n * Real.pi)
  have hint_inner : ∀ n₁ n₂ : ℕ, IntervalIntegrable
      (fun r : ℝ ↦ (c n₁ * c n₂ * (Complex.I * (β n₂ : ℂ))) *
        Complex.exp (Complex.I * ((α n₁ + β n₂ : ℝ) : ℂ) * (r : ℂ))) MeasureTheory.volume 0 1 :=
    fun n₁ n₂ ↦ (contDiff_cexp_term _ (α n₁ + β n₂)).continuous.intervalIntegrable 0 1
  have hint_outer : ∀ n₁ ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun r : ℝ ↦ ∑ n₂ ∈ Finset.Icc 1 N, (c n₁ * c n₂ * (Complex.I * (β n₂ : ℂ))) *
        Complex.exp (Complex.I * ((α n₁ + β n₂ : ℝ) : ℂ) * (r : ℂ))) MeasureTheory.volume 0 1 :=
    fun n₁ _ ↦ intervalIntegrable_finset_sum_fun (Finset.Icc 1 N) fun n₂ _ ↦ hint_inner n₁ n₂
  change ∫ r in (0 : ℝ)..1, posFreqSeriesTrunc c α N r * deriv (posFreqSeriesTrunc c β N) r = _
  have hprod : ∀ r : ℝ, posFreqSeriesTrunc c α N r * deriv (posFreqSeriesTrunc c β N) r =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, (c n₁ * c n₂ * (Complex.I * (β n₂ : ℂ))) *
        Complex.exp (Complex.I * ((α n₁ + β n₂ : ℝ) : ℂ) * (r : ℂ)) := fun r ↦ by
    rw [posFreqSeriesTrunc_def, deriv_posFreqSeriesTrunc, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    have hexp : Complex.exp (Complex.I * (α n₁ : ℂ) * (r : ℂ)) *
        Complex.exp (Complex.I * (β n₂ : ℂ) * (r : ℂ)) =
        Complex.exp (Complex.I * ((α n₁ + β n₂ : ℝ) : ℂ) * (r : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (c n₁ * Complex.exp (Complex.I * (α n₁ : ℂ) * (r : ℂ))) *
          ((Complex.I * (β n₂ : ℂ)) * c n₂ * Complex.exp (Complex.I * (β n₂ : ℂ) * (r : ℂ)))
        = (c n₁ * c n₂ * (Complex.I * (β n₂ : ℂ))) *
            (Complex.exp (Complex.I * (α n₁ : ℂ) * (r : ℂ)) *
              Complex.exp (Complex.I * (β n₂ : ℂ) * (r : ℂ))) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hprod]; rw [intervalIntegral.integral_finsetSum hint_outer]
  have hdiag : ∀ n ∈ Finset.Icc 1 N,
      c n * c n * (Complex.I * (β n : ℂ)) = -Complex.I * (Real.pi : ℂ) := fun n _ ↦ by
    have hpow : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ n = 1 := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [← Real.rpow_add h2pos, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add h2pos,
        show -(n : ℝ) / 2 + -(n : ℝ) / 2 + (n : ℝ) = 0 by ring, Real.rpow_zero]
    have hpowC : (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((2 : ℝ) ^ n : ℂ) = 1 := by exact_mod_cast hpow
    dsimp [c, β]; push_cast
    calc (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.I * -(((2 : ℝ) ^ n : ℂ) * (Real.pi : ℂ)))
        = -Complex.I * (Real.pi : ℂ) * ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((2 : ℝ) ^ n : ℂ)) := by ring
      _ = -Complex.I * (Real.pi : ℂ) := by rw [hpowC, mul_one]
  calc ∑ n₁ ∈ Finset.Icc 1 N, ∫ r in (0 : ℝ)..1, ∑ n₂ ∈ Finset.Icc 1 N,
          (c n₁ * c n₂ * (Complex.I * (β n₂ : ℂ))) *
          Complex.exp (Complex.I * ((α n₁ + β n₂ : ℝ) : ℂ) * (r : ℂ))
      = ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
          (c n₁ * c n₂ * (Complex.I * (β n₂ : ℂ))) * (if n₁ = n₂ then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun n₁ hn₁ ↦ by
          rw [intervalIntegral.integral_finsetSum fun n₂ _ ↦ hint_inner n₁ n₂]
          exact Finset.sum_congr rfl fun n₂ hn₂ ↦ by
            rw [intervalIntegral.integral_const_mul,
              show α n₁ + β n₂ = (2 : ℝ) ^ n₁ * Real.pi - (2 : ℝ) ^ n₂ * Real.pi by
                dsimp [α, β]; ring,
              integral_cexp_opposite_sign n₁ n₂
                (Finset.mem_Icc.mp hn₁).1 (Finset.mem_Icc.mp hn₂).1]
    _ = ∑ n₁ ∈ Finset.Icc 1 N, (c n₁ * c n₁ * (Complex.I * (β n₁ : ℂ))) :=
        Finset.sum_congr rfl fun n₁ hn₁ ↦ by
          rw [Finset.sum_eq_single n₁
            (fun n₂ _ hne ↦ by simp [Ne.symm hne]) (fun hm ↦ absurd hn₁ hm)]
          simp
    _ = ∑ _n₁ ∈ Finset.Icc 1 N, (-Complex.I * (Real.pi : ℂ)) := Finset.sum_congr rfl hdiag
    _ = -Complex.I * (Real.pi : ℂ) * (N : ℂ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

/-- Divergence of the norm to $+\infty$ for the opposite-sign frequency witness, demonstrating
sharpness of the positive-frequency hypothesis even under absolute summability
$\sum \|c_n\| < \infty$. -/
theorem tendsto_norm_integral_oppositeSignFreq_atTop :
    Summable (fun n : ℕ ↦ ‖(((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)‖) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ‖∫ r in (0 : ℝ)..1,
          posFreqSeriesTrunc (fun n ↦ (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ))
            (fun n ↦ (2 : ℝ) ^ n * Real.pi) N r *
          deriv (fun u : ℝ ↦ posFreqSeriesTrunc (fun n ↦ (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ))
            (fun n ↦ -((2 : ℝ) ^ n * Real.pi)) N u) r‖)
        Filter.atTop Filter.atTop := by
  refine ⟨summable_norm_negHalfPowC, ?_⟩
  simp_rw [integral_oppositeSignFreq_zero_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg Real.pi_pos.le]
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop Real.pi_pos

/-- Nonexistence of any limit for the opposite-sign frequency witness. -/
theorem not_exists_tendsto_integral_oppositeSignFreq :
    ¬ ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ ↦ ∫ r in (0 : ℝ)..1,
        posFreqSeriesTrunc (fun n ↦ (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ))
          (fun n ↦ (2 : ℝ) ^ n * Real.pi) N r *
        deriv (fun u : ℝ ↦ posFreqSeriesTrunc (fun n ↦ (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ))
          (fun n ↦ -((2 : ℝ) ^ n * Real.pi)) N u) r)
      Filter.atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_atTop_of_tendsto_nhds hL.norm tendsto_norm_integral_oppositeSignFreq_atTop.2

end Papers.arxiv_2304_11646
