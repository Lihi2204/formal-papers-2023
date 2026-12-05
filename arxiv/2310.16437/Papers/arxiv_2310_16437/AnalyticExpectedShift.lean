module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Michael T. Schaub,
   "Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH",
   arXiv:2310.16437v1, https://arxiv.org/abs/2310.16437v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analytic Expected Multiplicative Shift Functions

This module formalizes the analytic expected peak functions $\expP_{\psi, S}(\varphi, V, s)$
from Definition 3.5 and Appendix D.1 of
*Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH* (`arXiv:2310.16437v1`),
together with the non-zero orientational variance Gaussian convolution and the NIPH least-squares
parameter estimation objective.

## Main declarations

- `Papers.arxiv_2310_16437.expectedPeak1DZeroVar`: zero-variance expected multiplicative shift
  $\expP^{(1)}_{\psi, S}(\varphi, 0, s)$ for $1$-dimensional homology.
- `Papers.arxiv_2310_16437.expectedPeak0DZeroVar`: zero-variance expected multiplicative shift
  $\expP^{(0)}_{\psi, S}(\varphi, 0, s)$ for $0$-dimensional homology.
- `Papers.arxiv_2310_16437.expectedPeakConvolved`: Gaussian-folded expected peak
  $(2\pi V)^{-1/2} \int_{-\infty}^\infty e^{-t^2/(2V)} f_0(\varphi + t)\,dt$ for $V > 0$.
- `Papers.arxiv_2310_16437.niphLeastSquaresObjective`: least-squares objective
  $\sum_{d \in D} (\expP_d(\varphi, V, s) - \mathrm{peak}_d(X))^2$.

## Source correspondence

- Section 3.2 (Definition 3.5) and Appendix D.1:
  `expectedPeak1DZeroVar`, `expectedPeak1DZeroVar_pos`, `expectedPeak1DZeroVar_aligned`,
  `expectedPeak1DZeroVar_ortho`, `expectedPeak0DZeroVar`, `expectedPeak0DZeroVar_eq_sub`,
  `expectedPeak0DZeroVar_aligned`, `expectedPeak0DZeroVar_ortho`, `expectedPeakConvolved`,
  `expectedPeakConvolved_bounds`, `niphLeastSquaresObjective`, `niphLeastSquaresObjective_nonneg`.

## Formalization Notes

None (the typographical extra exponent in `\cos^2 (\varphi-\psi)^2` in Appendix D.1 is parsed as
$\cos^2(\varphi - \psi)$ matching the planar geometry and Theorem 3.7).
-/

@[expose] public section

namespace Papers.arxiv_2310_16437

open MeasureTheory

/-! ### Appendix D.1: Zero-Variance Expected Multiplicative Shifts -/

section ZeroVarianceExpectedShift

/-- Zero-variance expected multiplicative shift for $1$-dimensional homology:
$$\expP^{(1)}_{\psi, S}(\varphi, 0, s) =
\min\left(\frac{S}{\sqrt{1 + (S^2 - 1)\cos^2(\varphi - \psi)}},
\frac{s S}{\sqrt{1 + (S^2 - 1)\sin^2(\varphi - \psi)}}\right).$$ -/
noncomputable def expectedPeak1DZeroVar (ψ S φ s : ℝ) : ℝ :=
  min (S / Real.sqrt (1 + (S ^ 2 - 1) * Real.cos (φ - ψ) ^ 2))
    (s * S / Real.sqrt (1 + (S ^ 2 - 1) * Real.sin (φ - ψ) ^ 2))

/-- Definitional formula for `expectedPeak1DZeroVar`. -/
theorem expectedPeak1DZeroVar_def (ψ S φ s : ℝ) :
    expectedPeak1DZeroVar ψ S φ s =
      min (S / Real.sqrt (1 + (S ^ 2 - 1) * Real.cos (φ - ψ) ^ 2))
        (s * S / Real.sqrt (1 + (S ^ 2 - 1) * Real.sin (φ - ψ) ^ 2)) := rfl

private lemma one_add_sq_sub_one_mul_sq_pos {S c : ℝ} (hS : 0 < S) (hc : c ^ 2 ≤ 1) :
    0 < 1 + (S ^ 2 - 1) * c ^ 2 := by
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS
  rcases eq_or_lt_of_le hc0 with h0 | hpos
  · rw [← h0]; norm_num
  · nlinarith [mul_pos hS2 hpos]

/-- For $S > 0$ and $s > 0$, `expectedPeak1DZeroVar ψ S φ s` is strictly positive. -/
theorem expectedPeak1DZeroVar_pos {ψ S φ s : ℝ} (hS : 0 < S) (hs : 0 < s) :
    0 < expectedPeak1DZeroVar ψ S φ s := by
  rw [expectedPeak1DZeroVar_def, lt_min_iff]
  refine ⟨div_pos hS (Real.sqrt_pos.mpr (one_add_sq_sub_one_mul_sq_pos hS (Real.cos_sq_le_one _))),
    div_pos (mul_pos hs hS)
      (Real.sqrt_pos.mpr (one_add_sq_sub_one_mul_sq_pos hS (Real.sin_sq_le_one _)))⟩

/-- When probing parallel to the orientation ($\psi = \varphi$) with $S > 0$,
$\expP^{(1)}_{\varphi, S}(\varphi, 0, s) = \min(1, s S)$. -/
theorem expectedPeak1DZeroVar_aligned (φ : ℝ) {S : ℝ} (hS : 0 < S) (s : ℝ) :
    expectedPeak1DZeroVar φ S φ s = min 1 (s * S) := by
  rw [expectedPeak1DZeroVar_def]
  simp only [sub_self, Real.cos_zero, one_pow, mul_one, add_sub_cancel, Real.sqrt_sq hS.le,
    div_self hS.ne', Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, Real.sqrt_one, div_one]

/-- When probing orthogonally to the orientation ($\psi = \varphi + \pi/2$) with $S > 0$,
$\expP^{(1)}_{\varphi + \pi/2, S}(\varphi, 0, s) = \min(S, s)$. -/
theorem expectedPeak1DZeroVar_ortho (φ : ℝ) {S : ℝ} (hS : 0 < S) (s : ℝ) :
    expectedPeak1DZeroVar (φ + Real.pi / 2) S φ s = min S s := by
  rw [expectedPeak1DZeroVar_def]
  have hdiff : φ - (φ + Real.pi / 2) = -(Real.pi / 2) := by ring
  rw [hdiff, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    Real.sqrt_one, div_one, neg_sq, one_pow, mul_one, add_sub_cancel, Real.sqrt_sq hS.le]
  rw [mul_div_cancel_right₀ s hS.ne']

/-- Zero-variance expected multiplicative shift for $0$-dimensional homology:
$$\expP^{(0)}_{\psi, S}(\varphi, 0, s) =
\min\left(\sqrt{S^2 \cos^2(\varphi - \psi) + \sin^2(\varphi - \psi)}, s\right).$$ -/
noncomputable def expectedPeak0DZeroVar (ψ S φ s : ℝ) : ℝ :=
  min (Real.sqrt (S ^ 2 * Real.cos (φ - ψ) ^ 2 + Real.sin (φ - ψ) ^ 2)) s

/-- Definitional formula for `expectedPeak0DZeroVar`. -/
theorem expectedPeak0DZeroVar_def (ψ S φ s : ℝ) :
    expectedPeak0DZeroVar ψ S φ s =
      min (Real.sqrt (S ^ 2 * Real.cos (φ - ψ) ^ 2 + Real.sin (φ - ψ) ^ 2)) s := rfl

/-- Pythagorean rewriting for the zero-dimensional expected multiplicative shift:
$S^2 \cos^2(\varphi - \psi) + \sin^2(\varphi - \psi) = (S^2 - 1)\cos^2(\varphi - \psi) + 1$. -/
theorem expectedPeak0DZeroVar_eq_sub (ψ S φ s : ℝ) :
    expectedPeak0DZeroVar ψ S φ s =
      min (Real.sqrt ((S ^ 2 - 1) * Real.cos (φ - ψ) ^ 2 + 1)) s := by
  rw [expectedPeak0DZeroVar_def]
  congr 2
  have hpyth := Real.sin_sq_add_cos_sq (φ - ψ)
  linarith

/-- When probing parallel to the orientation ($\psi = \varphi$) with $0 \le S$,
$\expP^{(0)}_{\varphi, S}(\varphi, 0, s) = \min(S, s)$. -/
theorem expectedPeak0DZeroVar_aligned (φ : ℝ) {S : ℝ} (hS : 0 ≤ S) (s : ℝ) :
    expectedPeak0DZeroVar φ S φ s = min S s := by
  rw [expectedPeak0DZeroVar_def]
  simp [Real.sqrt_sq hS]

/-- When probing orthogonally to the orientation ($\psi = \varphi + \pi/2$),
$\expP^{(0)}_{\varphi + \pi/2, S}(\varphi, 0, s) = \min(1, s)$. -/
theorem expectedPeak0DZeroVar_ortho (φ S s : ℝ) :
    expectedPeak0DZeroVar (φ + Real.pi / 2) S φ s = min 1 s := by
  rw [expectedPeak0DZeroVar_def]
  have hdiff : φ - (φ + Real.pi / 2) = -(Real.pi / 2) := by ring
  rw [hdiff, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  simp

/-- For $1 \le S$ and $1 \le s$, `expectedPeak0DZeroVar ψ S φ s` lies in $[1, \min(S, s)]$. -/
theorem expectedPeak0DZeroVar_bounds (ψ : ℝ) {S : ℝ} (hS : 1 ≤ S) (φ : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    1 ≤ expectedPeak0DZeroVar ψ S φ s ∧ expectedPeak0DZeroVar ψ S φ s ≤ min S s := by
  rw [expectedPeak0DZeroVar_eq_sub]
  have hS2 : 0 ≤ S ^ 2 - 1 := by nlinarith
  have hc0 : 0 ≤ Real.cos (φ - ψ) ^ 2 := sq_nonneg _
  have hc1 : Real.cos (φ - ψ) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hrad_lo : 1 ≤ (S ^ 2 - 1) * Real.cos (φ - ψ) ^ 2 + 1 := by nlinarith
  have hrad_hi : (S ^ 2 - 1) * Real.cos (φ - ψ) ^ 2 + 1 ≤ S ^ 2 := by nlinarith
  have hsqrt_lo : 1 ≤ Real.sqrt ((S ^ 2 - 1) * Real.cos (φ - ψ) ^ 2 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt hrad_lo
  have hsqrt_hi : Real.sqrt ((S ^ 2 - 1) * Real.cos (φ - ψ) ^ 2 + 1) ≤ S := by
    calc _ ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hrad_hi
      _ = S := Real.sqrt_sq (by linarith)
  exact ⟨le_min hsqrt_lo hs, min_le_min hsqrt_hi le_rfl⟩

/-- Continuity of `expectedPeak0DZeroVar` in the orientation angle $\varphi$. -/
theorem continuous_expectedPeak0DZeroVar (ψ S s : ℝ) :
    Continuous (fun φ : ℝ ↦ expectedPeak0DZeroVar ψ S φ s) := by
  unfold expectedPeak0DZeroVar
  fun_prop

/-- Continuity of `expectedPeak1DZeroVar` in the orientation angle $\varphi$ when $S > 0$. -/
theorem continuous_expectedPeak1DZeroVar (ψ : ℝ) {S : ℝ} (hS : 0 < S) (s : ℝ) :
    Continuous (fun φ : ℝ ↦ expectedPeak1DZeroVar ψ S φ s) := by
  unfold expectedPeak1DZeroVar
  refine Continuous.min ?_ ?_
  · refine continuous_const.div ?_ fun φ ↦
      (Real.sqrt_pos.mpr (one_add_sq_sub_one_mul_sq_pos hS (Real.cos_sq_le_one _))).ne'
    fun_prop
  · refine continuous_const.div ?_ fun φ ↦
      (Real.sqrt_pos.mpr (one_add_sq_sub_one_mul_sq_pos hS (Real.sin_sq_le_one _))).ne'
    fun_prop

end ZeroVarianceExpectedShift

/-! ### Gaussian Folding for Non-Zero Orientational Variance and Optimization Objective -/

section NonZeroVarianceAndObjective

/-- Gaussian-folded expected multiplicative shift for orientational variance $V > 0$:
$$\expP_{\psi, S}(\varphi, V, s) =
\frac{1}{\sqrt{2\pi V}} \int_{-\infty}^{\infty} e^{-t^2 / (2V)} f_0(\varphi + t)\,dt.$$ -/
noncomputable def expectedPeakConvolved (f0 : ℝ → ℝ) (φ V : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * V))⁻¹ * ∫ t : ℝ, Real.exp (-t ^ 2 / (2 * V)) * f0 (φ + t)

/-- Definitional formula for `expectedPeakConvolved`. -/
theorem expectedPeakConvolved_def (f0 : ℝ → ℝ) (φ V : ℝ) :
    expectedPeakConvolved f0 φ V =
      (Real.sqrt (2 * Real.pi * V))⁻¹ * ∫ t : ℝ, Real.exp (-t ^ 2 / (2 * V)) * f0 (φ + t) := rfl

private lemma gaussian_kernel_integrable {V : ℝ} (hV : 0 < V) :
    Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * V))) := by
  have hb : 0 < (2 * V)⁻¹ := inv_pos.mpr (by positivity)
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using integrable_exp_neg_mul_sq hb

private lemma gaussian_kernel_integral {V : ℝ} (hV : 0 < V) :
    ∫ t : ℝ, Real.exp (-t ^ 2 / (2 * V)) = Real.sqrt (2 * Real.pi * V) := by
  have hb : 0 < (2 * V)⁻¹ := inv_pos.mpr (by positivity)
  have h := integral_gaussian (2 * V)⁻¹
  have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * V))) =
      fun t : ℝ ↦ Real.exp (-(2 * V)⁻¹ * t ^ 2) := by
    ext t; ring_nf
  rw [heq, h]
  congr 1
  field_simp

/-- If the zero-variance shift function $f_0$ is measurable and bounded between $m$ and $M$, then
for any $V > 0$ and $\varphi \in \mathbb{R}$, the Gaussian-folded expected peak satisfies
$m \le \expP(\varphi, V, s) \le M$. -/
theorem expectedPeakConvolved_bounds {f0 : ℝ → ℝ} (hf0 : Measurable f0) {m M : ℝ}
    (hm : ∀ x, m ≤ f0 x) (hM : ∀ x, f0 x ≤ M) (φ : ℝ) {V : ℝ} (hV : 0 < V) :
    m ≤ expectedPeakConvolved f0 φ V ∧ expectedPeakConvolved f0 φ V ≤ M := by
  have hgauss_int := gaussian_kernel_integrable hV
  have hgauss_val := gaussian_kernel_integral hV
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * V) := Real.sqrt_pos.mpr (by positivity)
  have hC : ∀ x, |f0 x| ≤ max |m| |M| := fun x ↦
    abs_le.mpr ⟨by linarith [hm x, neg_abs_le m, le_max_left |m| |M|],
      by linarith [hM x, le_abs_self M, le_max_right |m| |M|]⟩
  have hmeas_shift : Measurable (fun t : ℝ ↦ f0 (φ + t)) :=
    hf0.comp (measurable_const.add measurable_id)
  have hint_prod : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * V)) * f0 (φ + t)) := by
    refine Integrable.mono' (hgauss_int.mul_const (max |m| |M|))
      ((Continuous.measurable (by continuity)).mul hmeas_shift).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC (φ + t)) (Real.exp_pos _).le
  have hint_m : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * V)) * m) := hgauss_int.mul_const m
  have hint_M : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * V)) * M) := hgauss_int.mul_const M
  have hle_m : m * Real.sqrt (2 * Real.pi * V) ≤
      ∫ t : ℝ, Real.exp (-t ^ 2 / (2 * V)) * f0 (φ + t) := by
    have h1 := integral_mono hint_m hint_prod fun t ↦
      mul_le_mul_of_nonneg_left (hm (φ + t)) (Real.exp_pos _).le
    rw [integral_mul_const, hgauss_val, mul_comm (Real.sqrt _)] at h1
    exact h1
  have hle_M : ∫ t : ℝ, Real.exp (-t ^ 2 / (2 * V)) * f0 (φ + t) ≤
      M * Real.sqrt (2 * Real.pi * V) := by
    have h1 := integral_mono hint_prod hint_M fun t ↦
      mul_le_mul_of_nonneg_left (hM (φ + t)) (Real.exp_pos _).le
    rw [integral_mul_const, hgauss_val, mul_comm (Real.sqrt _)] at h1
    exact h1
  rw [expectedPeakConvolved_def]
  constructor
  · calc m = (Real.sqrt (2 * Real.pi * V))⁻¹ * (m * Real.sqrt (2 * Real.pi * V)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hle_m (inv_nonneg.mpr hsqrt_pos.le)
  · calc _ ≤ (Real.sqrt (2 * Real.pi * V))⁻¹ * (M * Real.sqrt (2 * Real.pi * V)) :=
          mul_le_mul_of_nonneg_left hle_M (inv_nonneg.mpr hsqrt_pos.le)
      _ = M := by field_simp

/-- Concrete instantiation of `expectedPeakConvolved_bounds` on the $0$-dimensional zero-variance
expected shift function: for $1 \le S$, $1 \le s$, and $V > 0$, the Gaussian-folded $0$-D expected
peak lies in $[1, \min(S, s)]$. -/
theorem expectedPeakConvolved_0D_bounds (ψ : ℝ) {S : ℝ} (hS : 1 ≤ S) (φ : ℝ) {V : ℝ} (hV : 0 < V)
    {s : ℝ} (hs : 1 ≤ s) :
    1 ≤ expectedPeakConvolved (fun φ' ↦ expectedPeak0DZeroVar ψ S φ' s) φ V ∧
      expectedPeakConvolved (fun φ' ↦ expectedPeak0DZeroVar ψ S φ' s) φ V ≤ min S s :=
  expectedPeakConvolved_bounds (continuous_expectedPeak0DZeroVar ψ S s).measurable
    (fun φ' ↦ (expectedPeak0DZeroVar_bounds ψ hS φ' hs).1)
    (fun φ' ↦ (expectedPeak0DZeroVar_bounds ψ hS φ' hs).2) φ hV

/-- Least-squares parameter estimation objective:
$$\sum_{d \in D} \left(\expP_d(\varphi, V, s) - \mathrm{peak}_d(X)\right)^2.$$ -/
def niphLeastSquaresObjective {ι : Type*} (D : Finset ι) (expP : ι → ℝ → ℝ → ℝ → ℝ)
    (peak : ι → ℝ) (φ V s : ℝ) : ℝ :=
  ∑ d ∈ D, (expP d φ V s - peak d) ^ 2

/-- Definitional formula for `niphLeastSquaresObjective`. -/
theorem niphLeastSquaresObjective_def {ι : Type*} (D : Finset ι) (expP : ι → ℝ → ℝ → ℝ → ℝ)
    (peak : ι → ℝ) (φ V s : ℝ) :
    niphLeastSquaresObjective D expP peak φ V s = ∑ d ∈ D, (expP d φ V s - peak d) ^ 2 := rfl

/-- The NIPH least-squares objective is always non-negative. -/
theorem niphLeastSquaresObjective_nonneg {ι : Type*} (D : Finset ι) (expP : ι → ℝ → ℝ → ℝ → ℝ)
    (peak : ι → ℝ) (φ V s : ℝ) :
    0 ≤ niphLeastSquaresObjective D expP peak φ V s :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When the observed peaks match $\expP_d(\varphi_0, V_0, s_0)$ for every $d \in D$, the
least-squares objective attains its global minimum value $0$ at $(\varphi_0, V_0, s_0)$. -/
theorem niphLeastSquaresObjective_eq_zero_of_exact {ι : Type*} (D : Finset ι)
    (expP : ι → ℝ → ℝ → ℝ → ℝ) (peak : ι → ℝ) {φ₀ V₀ s₀ : ℝ}
    (hexact : ∀ d ∈ D, peak d = expP d φ₀ V₀ s₀) :
    niphLeastSquaresObjective D expP peak φ₀ V₀ s₀ = 0 := by
  rw [niphLeastSquaresObjective_def]
  exact Finset.sum_eq_zero fun d hd ↦ by simp [hexact d hd]

end NonZeroVarianceAndObjective

end Papers.arxiv_2310_16437
