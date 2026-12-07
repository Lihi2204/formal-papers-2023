module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shivani Aeri, Rakesh Kumar,
Dumitru Baleanu, and Kottakkaran Sooppy Nisar, "Vieta-Lucas Wavelet based schemes
for the numerical solution of the singular models", arXiv:2306.16876 (v2),
https://arxiv.org/abs/2306.16876v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2306_16876.VietaLucas

import Mathlib.Topology.Algebra.Polynomial

/-!
# Vieta-Lucas Wavelets, Weighted Measure, Orthonormality, and Function Approximation

This module formalizes the Vieta-Lucas wavelet family on `[0, 2)`, its dyadic cell partition,
the piecewise cell weight and global finite weighted measure `waveletMeasure`, orthonormality
of the wavelet basis, wavelet inner-product coefficients, truncated series expansions in matrix
dot-product form, and the explicit six-element worked basis at `k = 2, M = 3`:

1. **Normalized Vieta-Lucas polynomials**: `normalizedVietaLucas` (incorporating the `1 / √π` vs.
   `1 / √(2π)` normalization via `vietaLucasAlpha`), uniform bound `√(2 / π)` on `[-2, 2]`, and
   weighted orthonormality on `[-2, 2]`.
2. **Dyadic translation and support partition**: `hatS`, `waveletLeft`, `waveletRight`, and
   `waveletSupport`, partitioning `[0, 2)` into `2 ^ (k - 1)` pairwise disjoint half-open
   subintervals of length `2 ^ (2 - k)` for `1 ≤ k`, together with affine coordinate inclusion in
   `[-2, 2)`.
3. **Vieta-Lucas wavelets and flattened vector**: `vietaLucasWavelet`, uniform bound
   `2 ^ ((k + 1) / 2) / √π`, shifted Vieta-Lucas evaluation identity, vanishing outside `[0, 2)`
   for out-of-range translation indices `s = 0` or `s > 2 ^ (k - 1)`, the index equivalence
   `waveletIndexEquiv`, the flattened vector `waveletVec`, and the six explicit `k = 2, M = 3`
   piecewise formulas.
4. **Wavelet weights, global finite measure, orthonormality, and truncated series**:
   `waveletCellWeight`, `waveletWeight`, `waveletMeasure`, unconditional `IsFiniteMeasure`,
   `L²`-orthonormality with respect to both `waveletCellWeight` and `waveletMeasure`,
   `waveletCoeff`, `waveletCoeffVec`, and `truncatedWaveletSeries_eq_dotProduct`.

## Main declarations

* Normalized Vieta-Lucas polynomials:
  `normalizedVietaLucas`, `normalizedVietaLucas_def`, `normalizedVietaLucas_zero`,
  `normalizedVietaLucas_succ`, `normalizedVietaLucas_eq_div_sqrt_alpha`,
  `abs_normalizedVietaLucas_le`, `intervalIntegrable_normalizedVietaLucas_mul_weight`,
  `integral_normalizedVietaLucas_mul_weight`.
* Dyadic translation and support partition:
  `hatS`, `hatS_def`, `waveletLeft`, `waveletLeft_def`, `waveletRight`, `waveletRight_def`,
  `waveletSupport`, `waveletSupport_def`, `waveletLeft_lt_waveletRight`,
  `waveletLeft_eq_div_zpow`, `waveletRight_eq_div_zpow`, `waveletLeft_one`,
  `waveletRight_two_pow`, `waveletSupport_subset_Ico`, `disjoint_waveletSupport`,
  `biUnion_waveletSupport`, `disjoint_waveletSupport_Ico_of_gt`,
  `disjoint_waveletSupport_zero_Ico`, `affineArg_mem_Ico`, `affineArg_mem_Icc`.
* Vieta-Lucas wavelets, flattened vector, and `k = 2, M = 3` worked formulas:
  `vietaLucasWavelet`, `vietaLucasWavelet_def`, `vietaLucasWavelet_of_mem`,
  `vietaLucasWavelet_of_notMem`, `abs_vietaLucasWavelet_le`,
  `vietaLucasWavelet_eq_shifted`, `vietaLucasWavelet_eq_zero_on_Ico_of_gt`,
  `vietaLucasWavelet_eq_zero_on_Ico_zero`, `waveletIndexEquiv`, `waveletIndexEquiv_def`,
  `val_waveletIndexEquiv`, `waveletVec`, `waveletVec_def`, `waveletVec_waveletIndexEquiv`,
  `waveletVec_two_three_zero`, `waveletVec_two_three_one`, `waveletVec_two_three_two`,
  `waveletVec_two_three_three`, `waveletVec_two_three_four`, `waveletVec_two_three_five`.
* Weights, global measure, orthonormality, and truncated series:
  `waveletCellWeight`, `waveletCellWeight_def`, `waveletCellWeight_nonneg`,
  `waveletWeight`, `waveletWeight_def`, `waveletWeight_nonneg`, `waveletWeight_eq_cellWeight`,
  `waveletMeasure`, `waveletMeasure_def`, `instIsFiniteMeasureWaveletMeasure`,
  `waveletMeasure_univ_of_one_le`, `integral_vietaLucasWavelet_mul_cellWeight`,
  `integral_vietaLucasWavelet_mul_waveletMeasure`, `integral_waveletVec_mul_waveletMeasure`,
  `measurable_vietaLucasWavelet`, `memLp_vietaLucasWavelet`, `integrable_vietaLucasWavelet`,
  `memLp_of_continuousOn`, `integrable_mul_vietaLucasWavelet_of_memLp`,
  `integrable_mul_vietaLucasWavelet_of_continuousOn`, `waveletCoeff`, `waveletCoeff_def`,
  `waveletCoeff_eq_integral_waveletMeasure`, `waveletCoeff_eq_zero_of_gt`,
  `waveletCoeff_eq_zero_zero`, `waveletCoeffVec`, `waveletCoeffVec_def`,
  `waveletCoeffVec_waveletIndexEquiv`, `truncatedWaveletSeries`, `truncatedWaveletSeries_def`,
  `truncatedWaveletSeries_eq_dotProduct`.

## Source correspondence

* `arXiv:2306.16876v2` (`main.tex`):
  - Section 4 (`\label{sec4}`, lines 306–362):
    - Definition 4.1 & Eq. `\label{4a}` (lines 317–335):
      `normalizedVietaLucas`, `hatS`, `waveletLeft`, `waveletRight`, `waveletSupport`,
      `vietaLucasWavelet`, `abs_vietaLucasWavelet_le`.
    - Remark 4.1 (lines 337–339):
      `waveletCellWeight`, `waveletWeight`, `waveletMeasure`,
      `integral_vietaLucasWavelet_mul_cellWeight`,
      `integral_vietaLucasWavelet_mul_waveletMeasure`.
    - Definition 4.2 & Eqs. `\label{5a}`–`\label{s1}`, `\label{eq4zi}` (lines 341–362):
      `waveletCoeff`, `waveletCoeff_eq_integral_waveletMeasure`,
      `waveletIndexEquiv`, `waveletVec`, `waveletCoeffVec`,
      `truncatedWaveletSeries`, `truncatedWaveletSeries_eq_dotProduct`.
  - Section 5:
    - Eq. `\label{6b}` and indicator definition (lines 390–400):
      `waveletLeft_eq_div_zpow`, `waveletRight_eq_div_zpow`,
      `vietaLucasWavelet_eq_shifted`.
    - Worked `k = 2, M = 3` discrete wavelet family (lines 439–467):
      `waveletVec_two_three_zero` through `waveletVec_two_three_five`.

-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2306_16876

section NormalizedVietaLucas

/-- Normalized Vieta-Lucas polynomial `\widehat{\mathrm{VL}}_m(\zeta)`: equals `1 / √π` for
`m = 0` and `(1 / √(2π)) * C_m(\zeta)` for `m ≥ 1`. -/
noncomputable def normalizedVietaLucas (m : ℕ) (ζ : ℝ) : ℝ :=
  if m = 0 then 1 / √Real.pi
  else (1 / √(2 * Real.pi)) * (Polynomial.Chebyshev.C ℝ m).eval ζ

/-- Definitional unfolding of `normalizedVietaLucas`. -/
theorem normalizedVietaLucas_def (m : ℕ) (ζ : ℝ) :
    normalizedVietaLucas m ζ =
      if m = 0 then 1 / √Real.pi
      else (1 / √(2 * Real.pi)) * (Polynomial.Chebyshev.C ℝ m).eval ζ :=
  rfl

/-- Evaluation of the degree-`0` normalized Vieta-Lucas polynomial: `1 / √π`. -/
@[simp, grind =]
theorem normalizedVietaLucas_zero (ζ : ℝ) :
    normalizedVietaLucas 0 ζ = 1 / √Real.pi := by
  simp [normalizedVietaLucas_def]

/-- Evaluation of the normalized Vieta-Lucas polynomial of positive degree `m + 1`. -/
@[simp, grind =]
theorem normalizedVietaLucas_succ (m : ℕ) (ζ : ℝ) :
    normalizedVietaLucas (m + 1) ζ =
      (1 / √(2 * Real.pi)) * (Polynomial.Chebyshev.C ℝ (m + 1)).eval ζ := by
  simp [normalizedVietaLucas_def]

/-- Unified normalization identity via `vietaLucasAlpha`:
`normalizedVietaLucas m ζ = √(1 / (2 * π * vietaLucasAlpha m)) * (C ℝ m).eval ζ`. -/
theorem normalizedVietaLucas_eq_div_sqrt_alpha (m : ℕ) (ζ : ℝ) :
    normalizedVietaLucas m ζ =
      √(1 / (2 * Real.pi * vietaLucasAlpha m)) * (Polynomial.Chebyshev.C ℝ m).eval ζ := by
  cases m with
  | zero =>
    have h4 : √(4 * Real.pi) = 2 * √Real.pi := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [normalizedVietaLucas_zero, vietaLucasAlpha_zero, Nat.cast_zero,
      Polynomial.Chebyshev.C_zero, Polynomial.eval_ofNat, Real.sqrt_div (by norm_num),
      Real.sqrt_one]
    have hsq : 2 * Real.pi * 2 = 4 * Real.pi := by ring
    rw [hsq, h4]
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  | succ k =>
    rw [normalizedVietaLucas_succ, vietaLucasAlpha_succ, mul_one,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
    push_cast
    rfl

/-- Uniform bound `|normalizedVietaLucas m ζ| ≤ √(2 / π)` for every `m : ℕ` and `ζ ∈ [-2, 2]`. -/
theorem abs_normalizedVietaLucas_le (m : ℕ) {ζ : ℝ} (hζ : ζ ∈ Set.Icc (-2) 2) :
    |normalizedVietaLucas m ζ| ≤ √(2 / Real.pi) := by
  cases m with
  | zero =>
    rw [normalizedVietaLucas_zero, abs_of_nonneg (by positivity),
      ← Real.sqrt_one, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) Real.pi_nonneg)
  | succ k =>
    rw [normalizedVietaLucas_succ, abs_mul, abs_of_nonneg (by positivity)]
    have hc := abs_eval_C_le_two (k + 1) hζ
    have hle : 1 / √(2 * Real.pi) * |(Polynomial.Chebyshev.C ℝ (k + 1)).eval ζ| ≤
        1 / √(2 * Real.pi) * 2 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    refine hle.trans_eq ?_
    have hsqrt2 : √(2 * Real.pi) = √2 * √Real.pi :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), hsqrt2]
    field_simp [hpi, h2]
    rw [Real.sq_sqrt (by norm_num)]

/-- For all `n, m : ℕ`, `normalizedVietaLucas n ζ * normalizedVietaLucas m ζ * vietaLucasWeight ζ`
is interval-integrable on `(-2)..2`. -/
theorem intervalIntegrable_normalizedVietaLucas_mul_weight (n m : ℕ) :
    IntervalIntegrable
      (fun ζ ↦ normalizedVietaLucas n ζ * normalizedVietaLucas m ζ * vietaLucasWeight ζ)
      MeasureTheory.volume (-2) 2 := by
  have hfun : (fun ζ ↦ normalizedVietaLucas n ζ * normalizedVietaLucas m ζ *
        vietaLucasWeight ζ) =
      fun ζ ↦ (√(1 / (2 * Real.pi * vietaLucasAlpha n)) *
          √(1 / (2 * Real.pi * vietaLucasAlpha m))) *
        ((Polynomial.Chebyshev.C ℝ n).eval ζ * (Polynomial.Chebyshev.C ℝ m).eval ζ *
          vietaLucasWeight ζ) := by
    ext ζ
    rw [normalizedVietaLucas_eq_div_sqrt_alpha n ζ, normalizedVietaLucas_eq_div_sqrt_alpha m ζ]
    ring
  rw [hfun]
  exact (intervalIntegrable_eval_C_mul_eval_C_vietaLucasWeight n m).const_mul _

/-- Weighted `L²([-2, 2])` orthonormality of normalized Vieta-Lucas polynomials against
`vietaLucasWeight`. -/
theorem integral_normalizedVietaLucas_mul_weight (n m : ℕ) :
    ∫ ζ in (-2 : ℝ)..2,
      normalizedVietaLucas n ζ * normalizedVietaLucas m ζ * vietaLucasWeight ζ =
      if n = m then 1 else 0 := by
  have hfun : (fun ζ ↦ normalizedVietaLucas n ζ * normalizedVietaLucas m ζ *
        vietaLucasWeight ζ) =
      fun ζ ↦ (√(1 / (2 * Real.pi * vietaLucasAlpha n)) *
          √(1 / (2 * Real.pi * vietaLucasAlpha m))) *
        ((Polynomial.Chebyshev.C ℝ n).eval ζ * (Polynomial.Chebyshev.C ℝ m).eval ζ *
          vietaLucasWeight ζ) := by
    ext ζ
    rw [normalizedVietaLucas_eq_div_sqrt_alpha n ζ, normalizedVietaLucas_eq_div_sqrt_alpha m ζ]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    integral_eval_C_mul_eval_C_vietaLucasWeight n m]
  by_cases hnm : n = m
  · subst hnm
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have ha_pos : 0 < vietaLucasAlpha n := vietaLucasAlpha_pos n
    rw [← Real.sqrt_mul (by positivity), ← sq, Real.sqrt_sq (by positivity)]
    by_cases hn0 : n = 0
    · subst hn0
      rw [ite_eq_left rfl, vietaLucasAlpha_zero]
      field_simp [Real.pi_ne_zero]
      norm_num
    · rw [ite_eq_right hn0]
      rcases n with _ | k
      · exact absurd rfl hn0
      · rw [vietaLucasAlpha_succ]
        field_simp [Real.pi_ne_zero]
  · rw [ite_eq_right hnm, ite_eq_right hnm, mul_zero]

end NormalizedVietaLucas

section DyadicSupport

/-- Dyadic translation shift `\hat{s} = 2 * (2 * s - 1)`. -/
def hatS (s : ℕ) : ℝ :=
  2 * (2 * (s : ℝ) - 1)

/-- Definitional unfolding of `hatS`. -/
theorem hatS_def (s : ℕ) : hatS s = 2 * (2 * (s : ℝ) - 1) :=
  rfl

/-- Left endpoint `(hatS s - 2) / 2 ^ k` of the `s`-th wavelet cell at dilation level `k`. -/
noncomputable def waveletLeft (k s : ℕ) : ℝ :=
  (hatS s - 2) / (2 : ℝ) ^ k

/-- Definitional unfolding of `waveletLeft`. -/
theorem waveletLeft_def (k s : ℕ) : waveletLeft k s = (hatS s - 2) / (2 : ℝ) ^ k :=
  rfl

/-- Right endpoint `(hatS s + 2) / 2 ^ k` of the `s`-th wavelet cell at dilation level `k`. -/
noncomputable def waveletRight (k s : ℕ) : ℝ :=
  (hatS s + 2) / (2 : ℝ) ^ k

/-- Definitional unfolding of `waveletRight`. -/
theorem waveletRight_def (k s : ℕ) : waveletRight k s = (hatS s + 2) / (2 : ℝ) ^ k :=
  rfl

/-- Half-open dyadic support cell `[waveletLeft k s, waveletRight k s)` at dilation level `k` and
translation index `s`. -/
noncomputable def waveletSupport (k s : ℕ) : Set ℝ :=
  Set.Ico (waveletLeft k s) (waveletRight k s)

/-- Definitional unfolding of `waveletSupport`. -/
theorem waveletSupport_def (k s : ℕ) :
    waveletSupport k s = Set.Ico (waveletLeft k s) (waveletRight k s) :=
  rfl

/-- Strict inequality `waveletLeft k s < waveletRight k s` for every `k, s : ℕ`. -/
theorem waveletLeft_lt_waveletRight (k s : ℕ) : waveletLeft k s < waveletRight k s := by
  rw [waveletLeft_def, waveletRight_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private lemma two_zpow_sub_two (k : ℕ) :
    (2 : ℝ) ^ ((k : ℤ) - 2) = (2 : ℝ) ^ k / 4 := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  norm_num

/-- Shifted-coordinate formula `waveletLeft k s = (s - 1) / 2 ^ (k - 2)` (with integer exponent). -/
theorem waveletLeft_eq_div_zpow (k s : ℕ) :
    waveletLeft k s = ((s : ℝ) - 1) / (2 : ℝ) ^ ((k : ℤ) - 2) := by
  rw [waveletLeft_def, hatS_def, two_zpow_sub_two]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  field_simp [h2k]
  ring

/-- Shifted-coordinate formula `waveletRight k s = s / 2 ^ (k - 2)` (with integer exponent). -/
theorem waveletRight_eq_div_zpow (k s : ℕ) :
    waveletRight k s = (s : ℝ) / (2 : ℝ) ^ ((k : ℤ) - 2) := by
  rw [waveletRight_def, hatS_def, two_zpow_sub_two]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  field_simp [h2k]
  ring

private lemma waveletRight_eq_waveletLeft_succ (k s : ℕ) :
    waveletRight k s = waveletLeft k (s + 1) := by
  rw [waveletRight_eq_div_zpow, waveletLeft_eq_div_zpow, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma waveletLeft_mono (k : ℕ) {s s' : ℕ} (h : s ≤ s') :
    waveletLeft k s ≤ waveletLeft k s' := by
  rw [waveletLeft_def, waveletLeft_def, hatS_def, hatS_def]
  have hs : (s : ℝ) ≤ (s' : ℝ) := Nat.cast_le.mpr h
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma waveletRight_mono (k : ℕ) {s s' : ℕ} (h : s ≤ s') :
    waveletRight k s ≤ waveletRight k s' := by
  rw [waveletRight_def, waveletRight_def, hatS_def, hatS_def]
  have hs : (s : ℝ) ≤ (s' : ℝ) := Nat.cast_le.mpr h
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- At `s = 1`, the left cell endpoint `waveletLeft k 1` is `0` for every `k : ℕ`. -/
@[simp]
theorem waveletLeft_one (k : ℕ) : waveletLeft k 1 = 0 := by
  rw [waveletLeft_def, hatS_def]
  norm_num

/-- For `1 ≤ k`, the rightmost cell endpoint `waveletRight k (2 ^ (k - 1))` equals `2`. -/
theorem waveletRight_two_pow {k : ℕ} (hk : 1 ≤ k) :
    waveletRight k (2 ^ (k - 1)) = 2 := by
  rw [waveletRight_eq_div_zpow, Nat.cast_pow, Nat.cast_ofNat, two_zpow_sub_two]
  have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have h2km : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) two_ne_zero
  rw [div_div_eq_mul_div, hk_pow]
  field_simp [h2km]
  norm_num

/-- For `1 ≤ k` and `1 ≤ s ≤ 2 ^ (k - 1)`, the support cell `waveletSupport k s` is contained in
`[0, 2)`. -/
theorem waveletSupport_subset_Ico {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1)) :
    waveletSupport k s ⊆ Set.Ico (0 : ℝ) 2 := by
  intro ζ hζ
  rw [waveletSupport_def, Set.mem_Ico] at hζ
  have hL : 0 ≤ waveletLeft k s := by
    rw [← waveletLeft_one k]
    exact waveletLeft_mono k hs1
  have hR : waveletRight k s ≤ 2 := by
    rw [← waveletRight_two_pow hk]
    exact waveletRight_mono k hs2
  exact ⟨hL.trans hζ.1, hζ.2.trans_le hR⟩

/-- Distinct translation indices `s ≠ s'` yield pairwise disjoint wavelet supports at level `k`. -/
theorem disjoint_waveletSupport {k s s' : ℕ} (h : s ≠ s') :
    Disjoint (waveletSupport k s) (waveletSupport k s') := by
  refine Set.disjoint_left.mpr fun ζ hζ1 hζ2 ↦ ?_
  rw [waveletSupport_def, Set.mem_Ico] at hζ1 hζ2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : waveletRight k s ≤ waveletLeft k s' := by
      rw [waveletRight_eq_waveletLeft_succ]
      exact waveletLeft_mono k hlt
    linarith [hζ1.2, hζ2.1, hle]
  · have hle : waveletRight k s' ≤ waveletLeft k s := by
      rw [waveletRight_eq_waveletLeft_succ]
      exact waveletLeft_mono k hgt
    linarith [hζ2.2, hζ1.1, hle]

private lemma biUnion_waveletSupport_Icc (k n : ℕ) (hn : 1 ≤ n) :
    (⋃ s ∈ Finset.Icc 1 n, waveletSupport k s) =
      Set.Ico (waveletLeft k 1) (waveletRight k n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · simp [waveletSupport_def]
    · have hm : 1 ≤ m' + 1 := by omega
      have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.set_biUnion_insert, ih hm, waveletSupport_def]
      have hstep : waveletRight k (m' + 1) = waveletLeft k (m' + 2) :=
        waveletRight_eq_waveletLeft_succ k (m' + 1)
      have h1 : waveletLeft k 1 ≤ waveletRight k (m' + 1) :=
        (waveletLeft_mono k hm).trans (waveletLeft_lt_waveletRight k (m' + 1)).le
      have h2 : waveletLeft k (m' + 2) ≤ waveletRight k (m' + 2) :=
        (waveletLeft_lt_waveletRight k (m' + 2)).le
      ext ζ
      simp only [Set.mem_union, Set.mem_Ico]
      constructor
      · rintro (⟨hL, hR⟩ | ⟨hL, hR⟩)
        · exact ⟨h1.trans (by rw [hstep]; exact hL), hR⟩
        · exact ⟨hL, hR.trans_le (by rw [hstep]; exact h2)⟩
      · intro ⟨hL, hR⟩
        by_cases hcmp : ζ < waveletLeft k (m' + 2)
        · exact Or.inr ⟨hL, by rw [hstep]; exact hcmp⟩
        · exact Or.inl ⟨not_lt.mp hcmp, hR⟩

/-- For `1 ≤ k`, the dyadic supports `waveletSupport k s` for `1 ≤ s ≤ 2 ^ (k - 1)` partition
`[0, 2)`. -/
theorem biUnion_waveletSupport {k : ℕ} (hk : 1 ≤ k) :
    (⋃ s ∈ Finset.Icc 1 (2 ^ (k - 1)), waveletSupport k s) = Set.Ico (0 : ℝ) 2 := by
  have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by norm_num)
  rw [biUnion_waveletSupport_Icc k (2 ^ (k - 1)) hpos, waveletLeft_one, waveletRight_two_pow hk]

/-- For `1 ≤ k` and `2 ^ (k - 1) < s`, `waveletSupport k s` is disjoint from `[0, 2)`. -/
theorem disjoint_waveletSupport_Ico_of_gt {k s : ℕ} (hk : 1 ≤ k) (hs : 2 ^ (k - 1) < s) :
    Disjoint (waveletSupport k s) (Set.Ico (0 : ℝ) 2) := by
  refine Set.disjoint_left.mpr fun ζ hζ1 hζ2 ↦ ?_
  rw [waveletSupport_def, Set.mem_Ico] at hζ1
  rw [Set.mem_Ico] at hζ2
  have hle : 2 ≤ waveletLeft k s := by
    rw [← waveletRight_two_pow hk, waveletRight_eq_waveletLeft_succ]
    exact waveletLeft_mono k hs
  linarith [hζ1.1, hζ2.2, hle]

/-- For every `k : ℕ`, the `s = 0` support cell `waveletSupport k 0` lies below `0` and is
disjoint from `[0, 2)`. -/
theorem disjoint_waveletSupport_zero_Ico (k : ℕ) :
    Disjoint (waveletSupport k 0) (Set.Ico (0 : ℝ) 2) := by
  refine Set.disjoint_left.mpr fun ζ hζ1 hζ2 ↦ ?_
  rw [waveletSupport_def, Set.mem_Ico] at hζ1
  rw [Set.mem_Ico] at hζ2
  have hR : waveletRight k 0 = 0 := by simp [waveletRight_def, hatS_def]
  linarith [hζ1.2, hζ2.1, hR]

/-- Membership `ζ ∈ waveletSupport k s` maps the affine coordinate `2 ^ k * ζ - hatS s` into
`[-2, 2)`. -/
theorem affineArg_mem_Ico {k s : ℕ} {ζ : ℝ} (hζ : ζ ∈ waveletSupport k s) :
    (2 : ℝ) ^ k * ζ - hatS s ∈ Set.Ico (-2 : ℝ) 2 := by
  rw [waveletSupport_def, waveletLeft_def, waveletRight_def, Set.mem_Ico] at hζ
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlo : hatS s - 2 ≤ (2 : ℝ) ^ k * ζ :=
    (div_le_iff₀' h2k_pos).mp hζ.1
  have hhi : (2 : ℝ) ^ k * ζ < hatS s + 2 :=
    (lt_div_iff₀' h2k_pos).mp hζ.2
  exact ⟨by linarith, by linarith⟩

/-- Membership `ζ ∈ waveletSupport k s` maps the affine coordinate `2 ^ k * ζ - hatS s` into
`[-2, 2]`. -/
theorem affineArg_mem_Icc {k s : ℕ} {ζ : ℝ} (hζ : ζ ∈ waveletSupport k s) :
    (2 : ℝ) ^ k * ζ - hatS s ∈ Set.Icc (-2 : ℝ) 2 :=
  Set.Ico_subset_Icc_self (affineArg_mem_Ico hζ)

end DyadicSupport

section WaveletsAndVector

/-- The Vieta-Lucas wavelet `\Upsilon_{s,m}(\zeta) = \Upsilon(k, s, m, \zeta)` supported on the
dyadic interval `waveletSupport k s`. -/
noncomputable def vietaLucasWavelet (k s m : ℕ) : ℝ → ℝ :=
  Set.indicator (waveletSupport k s)
    (fun ζ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s))

/-- Definitional unfolding of `vietaLucasWavelet`. -/
theorem vietaLucasWavelet_def (k s m : ℕ) :
    vietaLucasWavelet k s m =
      Set.indicator (waveletSupport k s)
        (fun ζ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s)) :=
  rfl

/-- Evaluation of `vietaLucasWavelet k s m` inside its support `waveletSupport k s`. -/
theorem vietaLucasWavelet_of_mem {k s m : ℕ} {ζ : ℝ} (hζ : ζ ∈ waveletSupport k s) :
    vietaLucasWavelet k s m ζ =
      (2 : ℝ) ^ ((k : ℝ) / 2) * normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s) := by
  rw [vietaLucasWavelet_def, Set.indicator_of_mem hζ]

/-- Vanishing of `vietaLucasWavelet k s m` outside its support `waveletSupport k s`. -/
theorem vietaLucasWavelet_of_notMem {k s m : ℕ} {ζ : ℝ} (hζ : ζ ∉ waveletSupport k s) :
    vietaLucasWavelet k s m ζ = 0 := by
  rw [vietaLucasWavelet_def, Set.indicator_of_notMem hζ]

/-- Global uniform bound `|vietaLucasWavelet k s m ζ| ≤ 2 ^ ((k + 1) / 2) / √π` for all
`k, s, m : ℕ` and `ζ : ℝ`. -/
theorem abs_vietaLucasWavelet_le (k s m : ℕ) (ζ : ℝ) :
    |vietaLucasWavelet k s m ζ| ≤ (2 : ℝ) ^ (((k : ℝ) + 1) / 2) / √Real.pi := by
  by_cases hζ : ζ ∈ waveletSupport k s
  · rw [vietaLucasWavelet_of_mem hζ, abs_mul, abs_of_nonneg (by positivity)]
    have hnorm := abs_normalizedVietaLucas_le m (affineArg_mem_Icc hζ)
    have hle : (2 : ℝ) ^ ((k : ℝ) / 2) * |normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s)| ≤
        (2 : ℝ) ^ ((k : ℝ) / 2) * √(2 / Real.pi) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    refine hle.trans_eq ?_
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (2 : ℝ),
      ← mul_div_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  · rw [vietaLucasWavelet_of_notMem hζ, abs_zero]
    positivity

/-- Shifted Vieta-Lucas polynomial representation on `waveletSupport k s`:
`vietaLucasWavelet k s m ζ = 2 ^ (k / 2) * √(1 / (2π α_m)) * VL*_m(2 ^ (k - 1) * ζ - 2s + 2)`. -/
theorem vietaLucasWavelet_eq_shifted (k s m : ℕ) {ζ : ℝ} (hζ : ζ ∈ waveletSupport k s) :
    vietaLucasWavelet k s m ζ =
      (2 : ℝ) ^ ((k : ℝ) / 2) * √(1 / (2 * Real.pi * vietaLucasAlpha m)) *
        (shiftedVietaLucas ℝ m).eval ((2 : ℝ) ^ ((k : ℤ) - 1) * ζ - 2 * (s : ℝ) + 2) := by
  rw [vietaLucasWavelet_of_mem hζ, normalizedVietaLucas_eq_div_sqrt_alpha, eval_shiftedVietaLucas]
  have hpow : 2 * ((2 : ℝ) ^ ((k : ℤ) - 1) * ζ - 2 * (s : ℝ) + 2) - 2 =
      (2 : ℝ) ^ k * ζ - hatS s := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 1) = (2 : ℝ) ^ k := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 1) =
          (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ ((k : ℤ) - 1) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (1 : ℤ) + ((k : ℤ) - 1) = (k : ℤ) by omega, zpow_natCast]
    rw [hatS_def]
    linear_combination ζ * h2
  rw [hpow]
  ring

/-- On `[0, 2)`, `vietaLucasWavelet k s m` vanishes for all out-of-range indices `s > 2 ^ (k - 1)`
when `1 ≤ k`. -/
theorem vietaLucasWavelet_eq_zero_on_Ico_of_gt {k s m : ℕ} (hk : 1 ≤ k) (hs : 2 ^ (k - 1) < s)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    vietaLucasWavelet k s m ζ = 0 :=
  vietaLucasWavelet_of_notMem ((disjoint_waveletSupport_Ico_of_gt hk hs).notMem_of_mem_right hζ)

/-- On `[0, 2)`, `vietaLucasWavelet k 0 m` vanishes identically. -/
theorem vietaLucasWavelet_eq_zero_on_Ico_zero (k m : ℕ) {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    vietaLucasWavelet k 0 m ζ = 0 :=
  vietaLucasWavelet_of_notMem ((disjoint_waveletSupport_zero_Ico k).notMem_of_mem_right hζ)

/-- Row-major index equivalence between `(s, m) : Fin (2 ^ (k - 1)) × Fin M` and the flattened
wavelet index `Fin (2 ^ (k - 1) * M)`. -/
def waveletIndexEquiv (k M : ℕ) : Fin (2 ^ (k - 1)) × Fin M ≃ Fin (2 ^ (k - 1) * M) :=
  finProdFinEquiv

/-- Definitional unfolding of `waveletIndexEquiv`. -/
theorem waveletIndexEquiv_def (k M : ℕ) :
    waveletIndexEquiv k M = finProdFinEquiv :=
  rfl

/-- Explicit flattened index formula `(waveletIndexEquiv k M (s, m)).1 = s.1 * M + m.1`. -/
@[simp]
theorem val_waveletIndexEquiv (k M : ℕ) (p : Fin (2 ^ (k - 1)) × Fin M) :
    (waveletIndexEquiv k M p).1 = p.1.1 * M + p.2.1 := by
  change p.2.1 + M * p.1.1 = p.1.1 * M + p.2.1
  ring

/-- Flattened Vieta-Lucas wavelet vector `\Upsilon(ζ) : Fin (2 ^ (k - 1) * M) → ℝ`. -/
noncomputable def waveletVec (k M : ℕ) (ζ : ℝ) (idx : Fin (2 ^ (k - 1) * M)) : ℝ :=
  vietaLucasWavelet k (idx.1 / M + 1) (idx.1 % M) ζ

/-- Definitional unfolding of `waveletVec`. -/
theorem waveletVec_def (k M : ℕ) (ζ : ℝ) (idx : Fin (2 ^ (k - 1) * M)) :
    waveletVec k M ζ idx = vietaLucasWavelet k (idx.1 / M + 1) (idx.1 % M) ζ :=
  rfl

/-- Compatibility of `waveletVec` with the row-major index equivalence `waveletIndexEquiv`. -/
@[simp]
theorem waveletVec_waveletIndexEquiv (k M : ℕ) (ζ : ℝ)
    (s : Fin (2 ^ (k - 1))) (m : Fin M) :
    waveletVec k M ζ (waveletIndexEquiv k M (s, m)) =
      vietaLucasWavelet k (s.1 + 1) m.1 ζ := by
  have hm : 0 < M := Nat.pos_of_ne_zero (fun h ↦ by rw [h] at m; exact Fin.elim0 m)
  rw [waveletVec_def, val_waveletIndexEquiv, add_comm (s.1 * M) m.1, mul_comm s.1 M,
    Nat.add_mul_div_left m.1 s.1 hm, Nat.div_eq_of_lt m.2, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]

private lemma waveletSupport_two_one : waveletSupport 2 1 = Set.Ico (0 : ℝ) 1 := by
  rw [waveletSupport_def, waveletLeft_one, waveletRight_def, hatS_def]
  norm_num

private lemma waveletSupport_two_two : waveletSupport 2 2 = Set.Ico (1 : ℝ) 2 := by
  rw [waveletSupport_def, waveletLeft_def, waveletRight_def, hatS_def]
  norm_num

private lemma two_rpow_half_two : (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 := by
  norm_num

private lemma two_mul_div_sqrt_two_pi :
    (2 : ℝ) * ((√Real.pi)⁻¹ * (√2)⁻¹) * 2 = 2 * √2 / √Real.pi := by
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hpi, h2]
  rw [Real.sq_sqrt (by norm_num)]

private lemma waveletVec_two_three_eq_ite (ζ : ℝ) (idx : Fin (2 ^ (2 - 1) * 3))
    (a b : ℝ) (hsupp : waveletSupport 2 (idx.1 / 3 + 1) = Set.Ico a b)
    (g : ℝ → ℝ)
    (hg : ∀ x, x ∈ Set.Ico a b →
      (2 : ℝ) ^ ((2 : ℝ) / 2) *
        normalizedVietaLucas (idx.1 % 3) ((2 : ℝ) ^ 2 * x - hatS (idx.1 / 3 + 1)) = g x) :
    waveletVec 2 3 ζ idx = if a ≤ ζ ∧ ζ < b then g ζ else 0 := by
  rw [waveletVec_def]
  split_ifs with hζ
  · have hmem : ζ ∈ waveletSupport 2 (idx.1 / 3 + 1) := by rwa [hsupp, Set.mem_Ico]
    rw [vietaLucasWavelet_of_mem hmem]
    exact hg ζ hζ
  · have hnot : ζ ∉ waveletSupport 2 (idx.1 / 3 + 1) := by rwa [hsupp, Set.mem_Ico]
    exact vietaLucasWavelet_of_notMem hnot

/-- Explicit piecewise formula for the first worked wavelet `Υ_{1,0}` at `k = 2, M = 3`. -/
theorem waveletVec_two_three_zero (ζ : ℝ) :
    waveletVec 2 3 ζ 0 = if 0 ≤ ζ ∧ ζ < 1 then 2 / √Real.pi else 0 := by
  refine waveletVec_two_three_eq_ite ζ 0 0 1 waveletSupport_two_one (fun _ ↦ 2 / √Real.pi)
    fun x _ ↦ ?_
  simp [div_eq_mul_inv]

/-- Explicit piecewise formula for the second worked wavelet `Υ_{1,1}` at `k = 2, M = 3`. -/
theorem waveletVec_two_three_one (ζ : ℝ) :
    waveletVec 2 3 ζ 1 = if 0 ≤ ζ ∧ ζ < 1 then (2 * √2 / √Real.pi) * (2 * ζ - 1) else 0 := by
  refine waveletVec_two_three_eq_ite ζ 1 0 1 waveletSupport_two_one
    (fun x ↦ (2 * √2 / √Real.pi) * (2 * x - 1)) fun x _ ↦ ?_
  rw [show ((1 : Fin (2 ^ (2 - 1) * 3)).1 % 3) = 1 by decide,
    show ((1 : Fin (2 ^ (2 - 1) * 3)).1 / 3 + 1) = 1 by decide,
    two_rpow_half_two, normalizedVietaLucas_succ, Nat.cast_zero, zero_add,
    Polynomial.Chebyshev.C_one, Polynomial.eval_X, hatS_def]
  norm_num
  rw [show (4 : ℝ) * x - 2 = 2 * (2 * x - 1) by ring, ← mul_assoc, ← mul_assoc,
    two_mul_div_sqrt_two_pi]

/-- Explicit piecewise formula for the third worked wavelet `Υ_{1,2}` at `k = 2, M = 3`. -/
theorem waveletVec_two_three_two (ζ : ℝ) :
    waveletVec 2 3 ζ 2 =
      if 0 ≤ ζ ∧ ζ < 1 then (2 * √2 / √Real.pi) * (8 * ζ ^ 2 - 8 * ζ + 1) else 0 := by
  refine waveletVec_two_three_eq_ite ζ 2 0 1 waveletSupport_two_one
    (fun x ↦ (2 * √2 / √Real.pi) * (8 * x ^ 2 - 8 * x + 1)) fun x _ ↦ ?_
  rw [show ((2 : Fin (2 ^ (2 - 1) * 3)).1 % 3) = 2 by decide,
    show ((2 : Fin (2 ^ (2 - 1) * 3)).1 / 3 + 1) = 1 by decide,
    two_rpow_half_two, normalizedVietaLucas_succ, Nat.cast_one, show (1 + 1 : ℤ) = 2 by rfl,
    Polynomial.Chebyshev.C_two, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, hatS_def]
  norm_num
  rw [show (4 * x - 2) ^ 2 - 2 = 2 * (8 * x ^ 2 - 8 * x + 1) by ring,
    ← mul_assoc, ← mul_assoc, two_mul_div_sqrt_two_pi]

/-- Explicit piecewise formula for the fourth worked wavelet `Υ_{2,0}` at `k = 2, M = 3`. -/
theorem waveletVec_two_three_three (ζ : ℝ) :
    waveletVec 2 3 ζ 3 = if 1 ≤ ζ ∧ ζ < 2 then 2 / √Real.pi else 0 := by
  refine waveletVec_two_three_eq_ite ζ 3 1 2 waveletSupport_two_two (fun _ ↦ 2 / √Real.pi)
    fun x _ ↦ ?_
  simp [div_eq_mul_inv]

/-- Explicit piecewise formula for the fifth worked wavelet `Υ_{2,1}` at `k = 2, M = 3`. -/
theorem waveletVec_two_three_four (ζ : ℝ) :
    waveletVec 2 3 ζ 4 = if 1 ≤ ζ ∧ ζ < 2 then (2 * √2 / √Real.pi) * (2 * ζ - 3) else 0 := by
  refine waveletVec_two_three_eq_ite ζ 4 1 2 waveletSupport_two_two
    (fun x ↦ (2 * √2 / √Real.pi) * (2 * x - 3)) fun x _ ↦ ?_
  rw [show ((4 : Fin (2 ^ (2 - 1) * 3)).1 % 3) = 1 by decide,
    show ((4 : Fin (2 ^ (2 - 1) * 3)).1 / 3 + 1) = 2 by decide,
    two_rpow_half_two, normalizedVietaLucas_succ, Nat.cast_zero, zero_add,
    Polynomial.Chebyshev.C_one, Polynomial.eval_X, hatS_def]
  norm_num
  rw [show (4 : ℝ) * x - 6 = 2 * (2 * x - 3) by ring, ← mul_assoc, ← mul_assoc,
    two_mul_div_sqrt_two_pi]

/-- Explicit piecewise formula for the sixth worked wavelet `Υ_{2,2}` at `k = 2, M = 3`. -/
theorem waveletVec_two_three_five (ζ : ℝ) :
    waveletVec 2 3 ζ 5 =
      if 1 ≤ ζ ∧ ζ < 2 then (2 * √2 / √Real.pi) * (8 * ζ ^ 2 - 24 * ζ + 17) else 0 := by
  refine waveletVec_two_three_eq_ite ζ 5 1 2 waveletSupport_two_two
    (fun x ↦ (2 * √2 / √Real.pi) * (8 * x ^ 2 - 24 * x + 17)) fun x _ ↦ ?_
  rw [show ((5 : Fin (2 ^ (2 - 1) * 3)).1 % 3) = 2 by decide,
    show ((5 : Fin (2 ^ (2 - 1) * 3)).1 / 3 + 1) = 2 by decide,
    two_rpow_half_two, normalizedVietaLucas_succ, Nat.cast_one, show (1 + 1 : ℤ) = 2 by rfl,
    Polynomial.Chebyshev.C_two, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, hatS_def]
  norm_num
  rw [show (4 * x - 6) ^ 2 - 2 = 2 * (8 * x ^ 2 - 24 * x + 17) by ring,
    ← mul_assoc, ← mul_assoc, two_mul_div_sqrt_two_pi]

end WaveletsAndVector

section MeasureAndOrthonormality

open MeasureTheory

/-- Cell weight function `w_s(ζ) = w(2 ^ k * ζ - hatS s)` associated with the `s`-th dyadic
wavelet cell at dilation level `k`. -/
noncomputable def waveletCellWeight (k s : ℕ) (ζ : ℝ) : ℝ :=
  vietaLucasWeight ((2 : ℝ) ^ k * ζ - hatS s)

/-- Definitional unfolding of `waveletCellWeight`. -/
theorem waveletCellWeight_def (k s : ℕ) (ζ : ℝ) :
    waveletCellWeight k s ζ = vietaLucasWeight ((2 : ℝ) ^ k * ζ - hatS s) :=
  rfl

/-- Nonnegativity of `waveletCellWeight k s ζ` everywhere on `ℝ`. -/
theorem waveletCellWeight_nonneg (k s : ℕ) (ζ : ℝ) : 0 ≤ waveletCellWeight k s ζ := by
  rw [waveletCellWeight_def, vietaLucasWeight_def]
  positivity

/-- Global piecewise wavelet weight on `[0, 2)` obtained by summing the cell weights `w_s` over
the dyadic partition `1 ≤ s ≤ 2 ^ (k - 1)`. -/
noncomputable def waveletWeight (k : ℕ) (ζ : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)), Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ

/-- Definitional unfolding of `waveletWeight`. -/
theorem waveletWeight_def (k : ℕ) (ζ : ℝ) :
    waveletWeight k ζ =
      ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
        Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ :=
  rfl

/-- Nonnegativity of the global wavelet weight `waveletWeight k ζ` everywhere on `ℝ`. -/
theorem waveletWeight_nonneg (k : ℕ) (ζ : ℝ) : 0 ≤ waveletWeight k ζ := by
  rw [waveletWeight_def]
  exact Finset.sum_nonneg fun s _ ↦
    Set.indicator_nonneg (fun _ _ ↦ waveletCellWeight_nonneg k s _) _

/-- Inside the `s`-th dyadic cell (`1 ≤ s ≤ 2 ^ (k - 1)`), `waveletWeight k` coincides with
`waveletCellWeight k s`. -/
theorem waveletWeight_eq_cellWeight {k s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1))
    {ζ : ℝ} (hζ : ζ ∈ waveletSupport k s) :
    waveletWeight k ζ = waveletCellWeight k s ζ := by
  rw [waveletWeight_def, Finset.sum_eq_single s]
  · exact Set.indicator_of_mem hζ _
  · intro s' _ hs'
    exact Set.indicator_of_notMem ((disjoint_waveletSupport hs'.symm).notMem_of_mem_left hζ) _
  · intro hs_not
    exact absurd (Finset.mem_Icc.mpr ⟨hs1, hs2⟩) hs_not

/-- Global finite weighted Lebesgue measure on `[0, 2)` with density `waveletWeight k`. -/
noncomputable def waveletMeasure (k : ℕ) : Measure ℝ :=
  (volume.withDensity (fun ζ ↦ ENNReal.ofReal (waveletWeight k ζ))).restrict (Set.Ico (0 : ℝ) 2)

/-- Definitional unfolding of `waveletMeasure`. -/
theorem waveletMeasure_def (k : ℕ) :
    waveletMeasure k =
      (volume.withDensity (fun ζ ↦ ENNReal.ofReal (waveletWeight k ζ))).restrict
        (Set.Ico (0 : ℝ) 2) :=
  rfl

private lemma measurable_vietaLucasWeight :
    Measurable vietaLucasWeight := by
  have hfun : vietaLucasWeight = fun ζ : ℝ ↦ 1 / √(4 - ζ ^ 2) := by
    ext ζ
    exact vietaLucasWeight_def ζ
  rw [hfun]
  have hcont : Continuous (fun ζ : ℝ ↦ √(4 - ζ ^ 2)) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt
  exact measurable_const.div hcont.measurable

private lemma measurable_waveletCellWeight (k s : ℕ) :
    Measurable (waveletCellWeight k s) := by
  have hfun : waveletCellWeight k s =
      fun ζ ↦ vietaLucasWeight ((2 : ℝ) ^ k * ζ - hatS s) := by
    ext ζ
    exact waveletCellWeight_def k s ζ
  rw [hfun]
  exact measurable_vietaLucasWeight.comp
    ((measurable_const.mul measurable_id).sub measurable_const)

private lemma measurableSet_waveletSupport (k s : ℕ) : MeasurableSet (waveletSupport k s) := by
  rw [waveletSupport_def]
  exact measurableSet_Ico

private lemma measurable_waveletWeight (k : ℕ) :
    Measurable (waveletWeight k) := by
  have hfun : waveletWeight k =
      fun ζ ↦ ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
        Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ := by
    ext ζ
    exact waveletWeight_def k ζ
  rw [hfun]
  exact Finset.measurable_sum _ fun s _ ↦
    (measurable_waveletCellWeight k s).indicator (measurableSet_waveletSupport k s)

private lemma intervalIntegrable_vietaLucasWeight_self :
    IntervalIntegrable vietaLucasWeight volume (-2) 2 := by
  simpa using intervalIntegrable_vietaLucasWeight_mul_contOn
    (f := fun _ ↦ 1) continuousOn_const

private lemma intervalIntegrable_waveletCellWeight (k s : ℕ) :
    IntervalIntegrable (waveletCellWeight k s) volume (waveletLeft k s) (waveletRight k s) := by
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hsub : IntervalIntegrable
      (fun y : ℝ ↦ vietaLucasWeight (y - hatS s))
      volume (-2 + hatS s) (2 + hatS s) :=
    intervalIntegrable_vietaLucasWeight_self.comp_sub_right (hatS s)
  have hmul : IntervalIntegrable
      (fun ζ : ℝ ↦ vietaLucasWeight ((2 : ℝ) ^ k * ζ - hatS s))
      volume ((-2 + hatS s) / (2 : ℝ) ^ k) ((2 + hatS s) / (2 : ℝ) ^ k) :=
    hsub.comp_mul_left (c := (2 : ℝ) ^ k)
  have hleft : (-2 + hatS s) / (2 : ℝ) ^ k = waveletLeft k s := by
    rw [waveletLeft_def]; ring_nf
  have hright : (2 + hatS s) / (2 : ℝ) ^ k = waveletRight k s := by
    rw [waveletRight_def]; ring_nf
  rw [hleft, hright] at hmul
  exact hmul.congr fun ζ _ ↦ (waveletCellWeight_def k s ζ).symm

private lemma lintegral_waveletCellWeight_lt_top (k s : ℕ) :
    ∫⁻ ζ, ENNReal.ofReal (Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ) ∂volume <
      ⊤ := by
  have hint : IntegrableOn (waveletCellWeight k s) (waveletSupport k s) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le
      (waveletLeft_lt_waveletRight k s).le).mp (intervalIntegrable_waveletCellWeight k s)
  have hfin : ∫⁻ ζ in waveletSupport k s, ENNReal.ofReal (waveletCellWeight k s ζ) ∂volume < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ζ ↦ ?_) hint.2
    rw [Real.eNorm_of_nonneg (waveletCellWeight_nonneg k s ζ)]
  have heq :
      (fun ζ ↦ ENNReal.ofReal (Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ)) =
        Set.indicator (waveletSupport k s) (fun ζ ↦ ENNReal.ofReal (waveletCellWeight k s ζ)) := by
    ext ζ
    by_cases hζ : ζ ∈ waveletSupport k s <;> simp [hζ]
  rw [heq, lintegral_indicator (measurableSet_waveletSupport k s)]
  exact hfin

/-- For every `k : ℕ` (including `k = 0`), `waveletMeasure k` is a finite measure. -/
instance instIsFiniteMeasureWaveletMeasure (k : ℕ) : IsFiniteMeasure (waveletMeasure k) := by
  have hlt : ∫⁻ ζ, ENNReal.ofReal (waveletWeight k ζ) ∂volume < ⊤ := by
    have hsum : (fun ζ ↦ ENNReal.ofReal (waveletWeight k ζ)) =
        fun ζ ↦ ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
          ENNReal.ofReal (Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ) := by
      ext ζ
      rw [waveletWeight_def, ENNReal.ofReal_sum_of_nonneg]
      intro s _
      exact Set.indicator_nonneg (fun _ _ ↦ waveletCellWeight_nonneg k s _) _
    rw [hsum, lintegral_finsetSum _ fun s _ ↦
      ((measurable_waveletCellWeight k s).indicator
        (measurableSet_waveletSupport k s)).ennreal_ofReal]
    exact ENNReal.sum_lt_top.mpr fun s _ ↦ lintegral_waveletCellWeight_lt_top k s
  have hfin_wd :
      IsFiniteMeasure (volume.withDensity (fun ζ ↦ ENNReal.ofReal (waveletWeight k ζ))) :=
    isFiniteMeasure_withDensity hlt.ne
  rw [waveletMeasure_def]
  infer_instance

private lemma integral_vietaLucasWeight_eq_pi :
    ∫ ζ in (-2 : ℝ)..2, vietaLucasWeight ζ = Real.pi := by
  have h00 := integral_eval_C_mul_eval_C_vietaLucasWeight_zero
  have hfun : (fun ζ : ℝ ↦
        (Polynomial.Chebyshev.C ℝ 0).eval ζ *
          (Polynomial.Chebyshev.C ℝ 0).eval ζ *
          vietaLucasWeight ζ) =
      fun ζ : ℝ ↦ 4 * vietaLucasWeight ζ := by
    ext ζ
    simp only [Polynomial.Chebyshev.C_zero, Polynomial.eval_ofNat]
    ring
  rw [hfun, intervalIntegral.integral_const_mul] at h00
  linarith

private lemma integral_waveletCellWeight_support (k s : ℕ) :
    ∫ ζ in (waveletLeft k s)..(waveletRight k s), waveletCellWeight k s ζ =
      Real.pi / (2 : ℝ) ^ k := by
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hfun : waveletCellWeight k s =
      fun ζ ↦ vietaLucasWeight ((2 : ℝ) ^ k * ζ - hatS s) := by
    ext ζ
    exact waveletCellWeight_def k s ζ
  have hleft : (2 : ℝ) ^ k * waveletLeft k s - hatS s = -2 := by
    rw [waveletLeft_def]
    field_simp [h2k]
    ring
  have hright : (2 : ℝ) ^ k * waveletRight k s - hatS s = 2 := by
    rw [waveletRight_def]
    field_simp [h2k]
    ring
  rw [hfun, intervalIntegral.integral_comp_mul_sub
    vietaLucasWeight h2k (hatS s), hleft, hright, smul_eq_mul,
    integral_vietaLucasWeight_eq_pi, div_eq_inv_mul]

/-- Exact total mass `waveletMeasure k Set.univ = ENNReal.ofReal (π / 2)` for every `1 ≤ k`. -/
theorem waveletMeasure_univ_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    waveletMeasure k Set.univ = ENNReal.ofReal (Real.pi / 2) := by
  rw [waveletMeasure_def, Measure.restrict_apply .univ, Set.univ_inter,
    withDensity_apply _ measurableSet_Ico]
  have hsum : (fun ζ ↦ ENNReal.ofReal (waveletWeight k ζ)) =
      fun ζ ↦ ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
        ENNReal.ofReal (Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ) := by
    ext ζ
    rw [waveletWeight_def, ENNReal.ofReal_sum_of_nonneg]
    intro s _
    exact Set.indicator_nonneg (fun _ _ ↦ waveletCellWeight_nonneg k s _) _
  rw [hsum, lintegral_finsetSum _ fun s _ ↦
    ((measurable_waveletCellWeight k s).indicator
      (measurableSet_waveletSupport k s)).ennreal_ofReal]
  have hterm : ∀ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
      ∫⁻ ζ in Set.Ico (0 : ℝ) 2,
          ENNReal.ofReal (Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ) ∂volume =
        ENNReal.ofReal (Real.pi / (2 : ℝ) ^ k) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hsub := waveletSupport_subset_Ico hk hs.1 hs.2
    have hcongr : ∫⁻ ζ in Set.Ico (0 : ℝ) 2,
          ENNReal.ofReal (Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ) ∂volume =
        ∫⁻ ζ in waveletSupport k s, ENNReal.ofReal (waveletCellWeight k s ζ) ∂volume := by
      have hind :
          (fun ζ ↦
            ENNReal.ofReal (Set.indicator (waveletSupport k s) (waveletCellWeight k s) ζ)) =
            Set.indicator (waveletSupport k s)
              (fun ζ ↦ ENNReal.ofReal (waveletCellWeight k s ζ)) := by
        ext ζ
        by_cases hζ : ζ ∈ waveletSupport k s <;> simp [hζ]
      rw [hind, lintegral_indicator (measurableSet_waveletSupport k s),
        Measure.restrict_restrict (measurableSet_waveletSupport k s),
        Set.inter_eq_left.mpr hsub]
    rw [hcongr]
    have hlt := (waveletLeft_lt_waveletRight k s).le
    have hIoc : ∫⁻ ζ in waveletSupport k s, ENNReal.ofReal (waveletCellWeight k s ζ) ∂volume =
        ∫⁻ ζ in Set.Ioc (waveletLeft k s) (waveletRight k s),
          ENNReal.ofReal (waveletCellWeight k s ζ) ∂volume := by
      rw [waveletSupport_def]
      exact setLIntegral_congr Ico_ae_eq_Ioc
    rw [hIoc]
    have hint : IntegrableOn (waveletCellWeight k s) (Set.Ioc (waveletLeft k s) (waveletRight k s))
        volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt).mp
        (intervalIntegrable_waveletCellWeight k s)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ζ ↦ waveletCellWeight_nonneg k s ζ),
      ← intervalIntegral.integral_of_le hlt, integral_waveletCellWeight_support k s]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc',
    show (2 : ℝ) ^ (k - 1) * Real.pi / (2 : ℝ) ^ k =
      Real.pi * ((2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ k) by ring]
  have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have h2km : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) two_ne_zero
  rw [hk_pow]
  field_simp [h2km]

private lemma intervalIntegral_zero_two_eq_support {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {g : ℝ → ℝ} (hg : ∀ ζ, ζ ∉ waveletSupport k s → g ζ = 0) :
    ∫ ζ in (0 : ℝ)..2, g ζ = ∫ ζ in (waveletLeft k s)..(waveletRight k s), g ζ := by
  have hsub : waveletSupport k s ⊆ Set.Ico (0 : ℝ) 2 :=
    waveletSupport_subset_Ico hk hs1 hs2
  have hIco_02 : ∀ ζ, ζ ∉ Set.Ico (0 : ℝ) 2 → g ζ = 0 :=
    fun ζ hζ ↦ hg ζ fun hmem ↦ hζ (hsub hmem)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← integral_Ico_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hIco_02,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    waveletSupport_def, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (waveletLeft_lt_waveletRight k s).le]

/-- Weighted orthonormality of Vieta-Lucas wavelets on `[0, 2]` against `waveletCellWeight k s`
for `1 ≤ k` and `1 ≤ s, s' ≤ 2 ^ (k - 1)`. -/
theorem integral_vietaLucasWavelet_mul_cellWeight {k s s' : ℕ} (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1)) (hs' : 1 ≤ s') (hs'2 : s' ≤ 2 ^ (k - 1))
    (n m : ℕ) :
    ∫ ζ in (0 : ℝ)..2,
      vietaLucasWavelet k s n ζ * vietaLucasWavelet k s' m ζ * waveletCellWeight k s ζ =
      if s = s' ∧ n = m then 1 else 0 := by
  by_cases hss' : s = s'
  · subst hss'
    have hzero : ∀ ζ, ζ ∉ waveletSupport k s →
        vietaLucasWavelet k s n ζ * vietaLucasWavelet k s m ζ * waveletCellWeight k s ζ = 0 :=
      fun ζ hζ ↦ by rw [vietaLucasWavelet_of_notMem hζ, zero_mul, zero_mul]
    rw [intervalIntegral_zero_two_eq_support hk hs hs2 hzero]
    have hlt := (waveletLeft_lt_waveletRight k s).le
    have hcongr : ∫ ζ in (waveletLeft k s)..(waveletRight k s),
          vietaLucasWavelet k s n ζ * vietaLucasWavelet k s m ζ * waveletCellWeight k s ζ =
        ∫ ζ in (waveletLeft k s)..(waveletRight k s),
          (2 : ℝ) ^ k *
            (normalizedVietaLucas n ((2 : ℝ) ^ k * ζ - hatS s) *
              normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s) *
              vietaLucasWeight ((2 : ℝ) ^ k * ζ - hatS s)) := by
      rw [intervalIntegral.integral_of_le hlt, intervalIntegral.integral_of_le hlt,
        ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun ζ hζ ↦ ?_
      have hmem : ζ ∈ waveletSupport k s := by rwa [waveletSupport_def]
      rw [vietaLucasWavelet_of_mem hmem, vietaLucasWavelet_of_mem hmem, waveletCellWeight_def]
      have h2sq : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ k := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves, Real.rpow_natCast]
      linear_combination (normalizedVietaLucas n ((2 : ℝ) ^ k * ζ - hatS s) *
        normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s) *
        vietaLucasWeight ((2 : ℝ) ^ k * ζ - hatS s)) * h2sq
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have hleft : (2 : ℝ) ^ k * waveletLeft k s - hatS s = -2 := by
      rw [waveletLeft_def]; field_simp [h2k]; ring
    have hright : (2 : ℝ) ^ k * waveletRight k s - hatS s = 2 := by
      rw [waveletRight_def]; field_simp [h2k]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub
        (fun u ↦ normalizedVietaLucas n u * normalizedVietaLucas m u *
          vietaLucasWeight u) h2k (hatS s),
      hleft, hright, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2k, one_mul,
      integral_normalizedVietaLucas_mul_weight n m]
    simp
  · have hzero : (fun ζ ↦ vietaLucasWavelet k s n ζ * vietaLucasWavelet k s' m ζ *
          waveletCellWeight k s ζ) = fun _ ↦ 0 := by
      ext ζ
      by_cases hζ : ζ ∈ waveletSupport k s
      · have hnot : ζ ∉ waveletSupport k s' :=
          (disjoint_waveletSupport hss').notMem_of_mem_left hζ
        rw [vietaLucasWavelet_of_notMem hnot, mul_zero, zero_mul]
      · rw [vietaLucasWavelet_of_notMem hζ, zero_mul, zero_mul]
    rw [hzero, intervalIntegral.integral_zero]
    simp [hss']

private lemma integral_waveletMeasure_eq_intervalIntegral_cellWeight {k s : ℕ} (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1)) {f : ℝ → ℝ}
    (hf : ∀ ζ, ζ ∉ waveletSupport k s → f ζ = 0) :
    ∫ ζ, f ζ ∂waveletMeasure k =
      ∫ ζ in (0 : ℝ)..2, f ζ * waveletCellWeight k s ζ := by
  have hsub : waveletSupport k s ⊆ Set.Ico (0 : ℝ) 2 :=
    waveletSupport_subset_Ico hk hs1 hs2
  rw [waveletMeasure_def]
  change ∫ ζ in Set.Ico (0 : ℝ) 2, f ζ ∂(volume.withDensity
      (fun ζ ↦ ENNReal.ofReal (waveletWeight k ζ))) =
    ∫ ζ in (0 : ℝ)..2, f ζ * waveletCellWeight k s ζ
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_waveletWeight k).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f measurableSet_Ico]
  have hfun : (fun ζ ↦ (ENNReal.ofReal (waveletWeight k ζ)).toReal • f ζ) =
      fun ζ ↦ f ζ * waveletCellWeight k s ζ := by
    ext ζ
    rw [ENNReal.toReal_ofReal (waveletWeight_nonneg k ζ), smul_eq_mul, mul_comm]
    by_cases hζ : ζ ∈ waveletSupport k s
    · rw [waveletWeight_eq_cellWeight hs1 hs2 hζ]
    · rw [hf ζ hζ, zero_mul, zero_mul]
  have hzero_Ico : ∀ ζ, ζ ∉ Set.Ico (0 : ℝ) 2 → f ζ * waveletCellWeight k s ζ = 0 :=
    fun ζ hζ ↦ by rw [hf ζ fun hmem ↦ hζ (hsub hmem), zero_mul]
  rw [hfun, setIntegral_eq_integral_of_forall_compl_eq_zero hzero_Ico,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_Ico,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

/-- Global weighted `L²` orthonormality of Vieta-Lucas wavelets with respect to `waveletMeasure k`
for `1 ≤ k` and `1 ≤ s, s' ≤ 2 ^ (k - 1)`. -/
theorem integral_vietaLucasWavelet_mul_waveletMeasure {k s s' : ℕ} (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1)) (hs' : 1 ≤ s') (hs'2 : s' ≤ 2 ^ (k - 1))
    (n m : ℕ) :
    ∫ ζ, vietaLucasWavelet k s n ζ * vietaLucasWavelet k s' m ζ ∂waveletMeasure k =
      if s = s' ∧ n = m then 1 else 0 := by
  have hzero : ∀ ζ, ζ ∉ waveletSupport k s →
      vietaLucasWavelet k s n ζ * vietaLucasWavelet k s' m ζ = 0 :=
    fun ζ hζ ↦ by rw [vietaLucasWavelet_of_notMem hζ, zero_mul]
  rw [integral_waveletMeasure_eq_intervalIntegral_cellWeight hk hs hs2 hzero]
  exact integral_vietaLucasWavelet_mul_cellWeight hk hs hs2 hs' hs'2 n m

/-- Global weighted `L²` orthonormality of the flattened wavelet vector `waveletVec k M` with
respect to `waveletMeasure k` for `1 ≤ k`. -/
theorem integral_waveletVec_mul_waveletMeasure {k M : ℕ} (hk : 1 ≤ k)
    (i j : Fin (2 ^ (k - 1) * M)) :
    ∫ ζ, waveletVec k M ζ i * waveletVec k M ζ j ∂waveletMeasure k =
      if i = j then 1 else 0 := by
  have hm : 0 < M := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, mul_zero] at i
    exact Fin.elim0 i
  have hs1 : 1 ≤ i.1 / M + 1 := Nat.le_add_left 1 _
  have hs2 : i.1 / M + 1 ≤ 2 ^ (k - 1) := by
    have hdiv : i.1 / M < 2 ^ (k - 1) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (mul_comm _ _))
    omega
  have hs1' : 1 ≤ j.1 / M + 1 := Nat.le_add_left 1 _
  have hs2' : j.1 / M + 1 ≤ 2 ^ (k - 1) := by
    have hdiv : j.1 / M < 2 ^ (k - 1) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.2 (mul_comm _ _))
    omega
  simp_rw [waveletVec_def]
  rw [integral_vietaLucasWavelet_mul_waveletMeasure hk hs1 hs2 hs1' hs2']
  have hiff : (i.1 / M = j.1 / M ∧ i.1 % M = j.1 % M) ↔ i = j := by
    constructor
    · intro ⟨hq, hr⟩
      ext
      calc i.1 = M * (i.1 / M) + i.1 % M := (Nat.div_add_mod i.1 M).symm
        _ = M * (j.1 / M) + j.1 % M := by rw [hq, hr]
        _ = j.1 := Nat.div_add_mod j.1 M
    · intro hij
      subst hij
      exact ⟨rfl, rfl⟩
  simp [hiff]

/-- Borel measurability of `vietaLucasWavelet k s m` on `ℝ`. -/
theorem measurable_vietaLucasWavelet (k s m : ℕ) : Measurable (vietaLucasWavelet k s m) := by
  have hfun : vietaLucasWavelet k s m =
      Set.indicator (waveletSupport k s)
        (fun ζ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s)) := by
    ext ζ
    exact vietaLucasWavelet_def k s m ▸ rfl
  rw [hfun, waveletSupport_def]
  refine Measurable.indicator ?_ measurableSet_Ico
  have hcont : Continuous (fun ζ : ℝ ↦ normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s)) := by
    cases m with
    | zero =>
      simp only [normalizedVietaLucas_zero]
      exact continuous_const
    | succ n =>
      simp only [normalizedVietaLucas_succ]
      exact continuous_const.mul
        ((Polynomial.Chebyshev.C ℝ (n + 1)).continuous.comp
          ((continuous_const.mul continuous_id).sub continuous_const))
  exact measurable_const.mul hcont.measurable

/-- Every wavelet `vietaLucasWavelet k s m` lies in `L²(waveletMeasure k)`. -/
theorem memLp_vietaLucasWavelet (k s m : ℕ) :
    MemLp (vietaLucasWavelet k s m) 2 (waveletMeasure k) :=
  MemLp.of_bound (measurable_vietaLucasWavelet k s m).aestronglyMeasurable
    ((2 : ℝ) ^ (((k : ℝ) + 1) / 2) / √Real.pi)
    (ae_of_all _ fun ζ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_vietaLucasWavelet_le k s m ζ)

/-- Every wavelet `vietaLucasWavelet k s m` is integrable with respect to `waveletMeasure k`. -/
theorem integrable_vietaLucasWavelet (k s m : ℕ) :
    Integrable (vietaLucasWavelet k s m) (waveletMeasure k) :=
  (memLp_vietaLucasWavelet k s m).integrable (by norm_num)

/-- Every function continuous on `[0, 2]` lies in `L²(waveletMeasure k)`. -/
theorem memLp_of_continuousOn {k : ℕ} {Y : ℝ → ℝ} (hY : ContinuousOn Y (Set.Icc 0 2)) :
    MemLp Y 2 (waveletMeasure k) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  have hae_meas : AEStronglyMeasurable Y (waveletMeasure k) := by
    have hcont_meas : ContinuousOn Y (Set.Ico (0 : ℝ) 2) :=
      hY.mono Set.Ico_subset_Icc_self
    have hsub : AEStronglyMeasurable Y
        ((volume.withDensity (fun ζ ↦ ENNReal.ofReal (waveletWeight k ζ))).restrict
          (Set.Ico (0 : ℝ) 2)) :=
      (hcont_meas.aestronglyMeasurable measurableSet_Ico)
    simpa [waveletMeasure_def] using hsub
  refine MemLp.of_bound hae_meas C ?_
  rw [waveletMeasure_def, ae_restrict_iff' measurableSet_Ico]
  refine ae_of_all _ fun ζ hζ ↦ hC ζ (Set.Ico_subset_Icc_self hζ)

/-- Product integrability against `vietaLucasWavelet k s m` for functions in
`L²(waveletMeasure k)`. -/
theorem integrable_mul_vietaLucasWavelet_of_memLp {k s m : ℕ} {Y : ℝ → ℝ}
    (hY : MemLp Y 2 (waveletMeasure k)) :
    Integrable (fun ζ ↦ Y ζ * vietaLucasWavelet k s m ζ) (waveletMeasure k) :=
  hY.integrable_mul (memLp_vietaLucasWavelet k s m)

/-- Product integrability against `vietaLucasWavelet k s m` for functions continuous on
`[0, 2]`. -/
theorem integrable_mul_vietaLucasWavelet_of_continuousOn {k s m : ℕ} {Y : ℝ → ℝ}
    (hY : ContinuousOn Y (Set.Icc 0 2)) :
    Integrable (fun ζ ↦ Y ζ * vietaLucasWavelet k s m ζ) (waveletMeasure k) :=
  integrable_mul_vietaLucasWavelet_of_memLp (memLp_of_continuousOn hY)

/-- Vieta-Lucas wavelet expansion coefficient `\Lambda_{s, m}` of `Y : ℝ → ℝ` at dilation level
`k`, translation index `s`, and polynomial degree `m`. -/
noncomputable def waveletCoeff (k s m : ℕ) (Y : ℝ → ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..2, Y ζ * vietaLucasWavelet k s m ζ * waveletCellWeight k s ζ

/-- Definitional unfolding of `waveletCoeff`. -/
theorem waveletCoeff_def (k s m : ℕ) (Y : ℝ → ℝ) :
    waveletCoeff k s m Y =
      ∫ ζ in (0 : ℝ)..2, Y ζ * vietaLucasWavelet k s m ζ * waveletCellWeight k s ζ :=
  rfl

/-- Identification of the cell-weighted wavelet coefficient `waveletCoeff k s m Y` with the
global `L²(waveletMeasure k)` inner-product integral for `1 ≤ k` and `1 ≤ s ≤ 2 ^ (k - 1)`. -/
theorem waveletCoeff_eq_integral_waveletMeasure {k s m : ℕ} (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1)) (Y : ℝ → ℝ) :
    waveletCoeff k s m Y = ∫ ζ, Y ζ * vietaLucasWavelet k s m ζ ∂waveletMeasure k := by
  have hzero : ∀ ζ, ζ ∉ waveletSupport k s → Y ζ * vietaLucasWavelet k s m ζ = 0 :=
    fun ζ hζ ↦ by rw [vietaLucasWavelet_of_notMem hζ, mul_zero]
  rw [waveletCoeff_def, integral_waveletMeasure_eq_intervalIntegral_cellWeight hk hs1 hs2 hzero]

/-- Vanishing of `waveletCoeff k s m Y` for out-of-range translation indices `s > 2 ^ (k - 1)`
when `1 ≤ k`. -/
theorem waveletCoeff_eq_zero_of_gt {k s m : ℕ} (hk : 1 ≤ k) (hs : 2 ^ (k - 1) < s)
    (Y : ℝ → ℝ) : waveletCoeff k s m Y = 0 := by
  rw [waveletCoeff_def, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ ?_
  rw [vietaLucasWavelet_eq_zero_on_Ico_of_gt hk hs hζ, mul_zero, zero_mul]

/-- Vanishing of `waveletCoeff k 0 m Y` at translation index `s = 0`. -/
theorem waveletCoeff_eq_zero_zero (k m : ℕ) (Y : ℝ → ℝ) : waveletCoeff k 0 m Y = 0 := by
  rw [waveletCoeff_def, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ ?_
  rw [vietaLucasWavelet_eq_zero_on_Ico_zero k m hζ, mul_zero, zero_mul]

/-- Flattened wavelet coefficient vector `\Lambda : Fin (2 ^ (k - 1) * M) → ℝ`. -/
noncomputable def waveletCoeffVec (k M : ℕ) (Y : ℝ → ℝ)
    (idx : Fin (2 ^ (k - 1) * M)) : ℝ :=
  waveletCoeff k (idx.1 / M + 1) (idx.1 % M) Y

/-- Definitional unfolding of `waveletCoeffVec`. -/
theorem waveletCoeffVec_def (k M : ℕ) (Y : ℝ → ℝ) (idx : Fin (2 ^ (k - 1) * M)) :
    waveletCoeffVec k M Y idx = waveletCoeff k (idx.1 / M + 1) (idx.1 % M) Y :=
  rfl

/-- Compatibility of `waveletCoeffVec` with `waveletIndexEquiv`. -/
@[simp]
theorem waveletCoeffVec_waveletIndexEquiv (k M : ℕ) (Y : ℝ → ℝ)
    (s : Fin (2 ^ (k - 1))) (m : Fin M) :
    waveletCoeffVec k M Y (waveletIndexEquiv k M (s, m)) = waveletCoeff k (s.1 + 1) m.1 Y := by
  have hm : 0 < M := Nat.pos_of_ne_zero (fun h ↦ by rw [h] at m; exact Fin.elim0 m)
  rw [waveletCoeffVec_def, val_waveletIndexEquiv, add_comm (s.1 * M) m.1, mul_comm s.1 M,
    Nat.add_mul_div_left m.1 s.1 hm, Nat.div_eq_of_lt m.2, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]

/-- Truncated Vieta-Lucas wavelet series approximation `\bar{Y}(\zeta)` of order `(k, M)`. -/
noncomputable def truncatedWaveletSeries (k M : ℕ) (Y : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
    ∑ m ∈ Finset.range M, waveletCoeff k s m Y * vietaLucasWavelet k s m ζ

/-- Definitional unfolding of `truncatedWaveletSeries`. -/
theorem truncatedWaveletSeries_def (k M : ℕ) (Y : ℝ → ℝ) (ζ : ℝ) :
    truncatedWaveletSeries k M Y ζ =
      ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
        ∑ m ∈ Finset.range M, waveletCoeff k s m Y * vietaLucasWavelet k s m ζ :=
  rfl

/-- Matrix dot-product representation of the truncated Vieta-Lucas wavelet series:
`truncatedWaveletSeries k M Y ζ = dotProduct (waveletCoeffVec k M Y) (waveletVec k M ζ)`. -/
theorem truncatedWaveletSeries_eq_dotProduct (k M : ℕ) (Y : ℝ → ℝ) (ζ : ℝ) :
    truncatedWaveletSeries k M Y ζ =
      dotProduct (waveletCoeffVec k M Y) (waveletVec k M ζ) := by
  rw [dotProduct]
  have hreidx :
      (∑ idx : Fin (2 ^ (k - 1) * M), waveletCoeffVec k M Y idx * waveletVec k M ζ idx) =
        ∑ p : Fin (2 ^ (k - 1)) × Fin M,
          waveletCoeffVec k M Y (waveletIndexEquiv k M p) *
            waveletVec k M ζ (waveletIndexEquiv k M p) := by
    exact (Equiv.sum_comp (waveletIndexEquiv k M)
      (fun idx ↦ waveletCoeffVec k M Y idx * waveletVec k M ζ idx)).symm
  rw [hreidx, Fintype.sum_prod_type]
  simp_rw [waveletCoeffVec_waveletIndexEquiv, waveletVec_waveletIndexEquiv]
  rw [Fin.sum_univ_eq_sum_range
    (fun s ↦ ∑ m : Fin M, waveletCoeff k (s + 1) m.1 Y * vietaLucasWavelet k (s + 1) m.1 ζ)]
  have hinner : ∀ s : ℕ,
      (∑ m : Fin M, waveletCoeff k (s + 1) m.1 Y * vietaLucasWavelet k (s + 1) m.1 ζ) =
        ∑ m ∈ Finset.range M, waveletCoeff k (s + 1) m Y * vietaLucasWavelet k (s + 1) m ζ :=
    fun s ↦ Fin.sum_univ_eq_sum_range
      (fun m ↦ waveletCoeff k (s + 1) m Y * vietaLucasWavelet k (s + 1) m ζ) M
  simp_rw [hinner]
  have himg : (Finset.range (2 ^ (k - 1))).image (· + 1) = Finset.Icc 1 (2 ^ (k - 1)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨x - 1, by omega, by omega⟩⟩
  rw [truncatedWaveletSeries_def, ← himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]

end MeasureAndOrthonormality

end Papers.arxiv_2306_16876
