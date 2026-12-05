module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.Defs

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.Sinc
import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Time-Domain Window Admissibility, Localization, and Poisson Summation

Formalization of the foundational time-window results in Section 4
of Melanie Kircheis, Daniel Potts, and Manfred Tasche, *On numerical realizations of Shannon's
sampling theorem* (`arXiv:2306.17594`), under standard Lean axioms. Explicit Fourier transforms,
error bounds, counterexamples, and robustness estimates are proved in `TimeWindowFT.lean`,
`TimeWindowError.lean`, `TimeWindowBounds.lean`, `SinhWindowError.lean`, `TimeWindowErrata.lean`,
and `TimeWindowRobustness.lean`.

## Main declarations

* Admissibility, interpolation, localization, and benchmark signal:
  `sinhWindow_mem_isTimeWindow`, `cKBWindow_mem_isTimeWindow`, `regShannonSum_interpolating`,
  `regShannonSum_localized_support`, `regShannonSum_eq_truncSum_on_Icc`,
  `sinc_shift_isPaleyWiener`, `testBandlimitedFn_mem_isBandlimited`,
  `testBandlimitedFn_norm_sq`, `testBandlimitedFn_mem_and_norm`
* Poisson summation for regularized `sinc` kernels:
  `summable_interval_integral_of_integrable`, `poisson_summation_regSincKernel`

## Source correspondence (`Shannonsampl.tex`)

* `\label{eq:varphisinh}`, `\label{eq:varphicKB}`: `sinhWindow_mem_isTimeWindow`,
  `cKBWindow_mem_isTimeWindow`
* `\label{eq:regShannon}`, `\label{eq:xi}`: `regShannonSum_interpolating`,
  `regShannonSum_localized_support`, `regShannonSum_eq_truncSum_on_Icc`
* `\label{eq:test_func}`: `testBandlimitedFn_mem_isBandlimited`, `testBandlimitedFn_norm_sq`,
  `testBandlimitedFn_mem_and_norm`
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. Window Admissibility, Interpolation, Localization, and Benchmark Signal -/

private lemma windowBeta_pos {N L : ℝ} (hNL : N < L) (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m) :
    0 < windowBeta N L m := by
  rw [windowBeta_apply]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hLN : 0 < L - N := sub_pos.mpr hNL
  positivity

private lemma besselI_zero_gt_one_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.besselI 0 x := by
  have hsum : HasSum (fun j : ℕ ↦ (x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
      (Real.besselI 0 x) := by
    simpa [Nat.cast_zero, add_zero, sq] using Real.hasSum_besselI_natCast 0 x
  have hnonneg : ∀ j : ℕ, 0 ≤ (x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) := fun j ↦ by positivity
  have hle : ∑ j ∈ Finset.range 2, (x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) ≤
      Real.besselI 0 x := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range 2) fun j _ ↦ hnonneg j
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  norm_num at hle
  have hsq : 0 < (x / 2) ^ 2 := sq_pos_of_pos (half_pos hx)
  linarith

private lemma besselI_zero_monotoneOn_nonneg : MonotoneOn (Real.besselI 0) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hsx : HasSum (fun j : ℕ ↦ (x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
      (Real.besselI 0 x) := by
    simpa [Nat.cast_zero, add_zero, sq] using Real.hasSum_besselI_natCast 0 x
  have hsy : HasSum (fun j : ℕ ↦ (y / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
      (Real.besselI 0 y) := by
    simpa [Nat.cast_zero, add_zero, sq] using Real.hasSum_besselI_natCast 0 y
  refine hasSum_le (fun j ↦ ?_) hsx hsy
  gcongr

private lemma sqrt_one_sub_scaled_sq_mem_Icc {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m)
    {t : ℝ} (ht : |t| ≤ (m : ℝ) / L) :
    Real.sqrt (1 - (L * t / (m : ℝ)) ^ 2) ∈ Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have habs : |L * t / (m : ℝ)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hm_pos, div_le_one hm_pos]
    exact (le_div_iff₀' hL).mp ht
  have hsq : (L * t / (m : ℝ)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (L * t / (m : ℝ))]
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sqrt_le_left zero_le_one]
  nlinarith [sq_nonneg (L * t / (m : ℝ))]

private lemma sqrt_one_sub_scaled_sq_antitone {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m) :
    AntitoneOn (fun t : ℝ ↦ Real.sqrt (1 - (L * t / (m : ℝ)) ^ 2)) (Icc 0 ((m : ℝ) / L)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 ≤ L * t₁ / (m : ℝ) := by positivity [ht₁.1]
  have h2 : L * t₁ / (m : ℝ) ≤ L * t₂ / (m : ℝ) := by gcongr
  nlinarith

/-- The `sinh`-type time window function `φ_sinh` belongs to `Φ_{m/L}` for `0 < N < L` and
`2 ≤ m`. -/
theorem sinhWindow_mem_isTimeWindow {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ} (hm : 2 ≤ m) :
    IsTimeWindow L m (sinhWindow N L m) := by
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR : 0 < (m : ℝ) / L := div_pos hm_pos hL
  have hβ : 0 < windowBeta N L m := windowBeta_pos hNL hL hm
  have hsinhβ : 0 < Real.sinh (windowBeta N L m) := Real.sinh_pos_iff.mpr hβ
  rw [isTimeWindow_iff, sinhWindow_def]
  refine ⟨fun t ↦ ⟨Real.sinhWindow_nonneg hβ.le hR.le t, Real.sinhWindow_le_one hβ hR t⟩,
    fun t ht ↦ Real.sinhWindow_eq_zero_of_lt ht,
    Real.even_sinhWindow (windowBeta N L m) ((m : ℝ) / L),
    (Real.continuous_sinhWindow (windowBeta N L m) hR).continuousOn, ?_,
    Real.sinhWindow_zero hβ hR⟩
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have ht₁' : |t₁| ≤ (m : ℝ) / L := abs_le.mpr ⟨by linarith [ht₁.1, hR], ht₁.2⟩
  have ht₂' : |t₂| ≤ (m : ℝ) / L := abs_le.mpr ⟨by linarith [ht₂.1, hR], ht₂.2⟩
  dsimp only
  rw [Real.sinhWindow_of_le ht₁', Real.sinhWindow_of_le ht₂']
  refine div_le_div_of_nonneg_right (Real.sinh_le_sinh.mpr ?_) hsinhβ.le
  have hdiv_eq : ∀ t : ℝ, t / ((m : ℝ) / L) = L * t / (m : ℝ) := fun t ↦ by
    rw [div_div_eq_mul_div, mul_comm]
  rw [hdiv_eq t₁, hdiv_eq t₂]
  exact mul_le_mul_of_nonneg_left
    (sqrt_one_sub_scaled_sq_antitone hL hm ht₁ ht₂ ht₁₂) hβ.le

/-- The continuous Kaiser–Bessel time window function `φ_cKB` belongs to `Φ_{m/L}` for
`0 < N < L` and `2 ≤ m`. -/
theorem cKBWindow_mem_isTimeWindow {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ} (hm : 2 ≤ m) :
    IsTimeWindow L m (cKBWindow N L m) := by
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hβ : 0 < windowBeta N L m := windowBeta_pos hNL hL hm
  have hIβ : 1 < Real.besselI 0 (windowBeta N L m) := besselI_zero_gt_one_of_pos hβ
  have hden : 0 < Real.besselI 0 (windowBeta N L m) - 1 := sub_pos.mpr hIβ
  rw [isTimeWindow_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [cKBWindow_apply]
    split_ifs with ht
    · obtain ⟨hg0, hg1⟩ := sqrt_one_sub_scaled_sq_mem_Icc hL hm ht
      have harg0 : 0 ≤ windowBeta N L m * Real.sqrt (1 - (L * t / (m : ℝ)) ^ 2) :=
        mul_nonneg hβ.le hg0
      have harg1 : windowBeta N L m * Real.sqrt (1 - (L * t / (m : ℝ)) ^ 2) ≤ windowBeta N L m :=
        mul_le_of_le_one_right hβ.le hg1
      refine ⟨div_nonneg (sub_nonneg.mpr (Real.one_le_besselI_zero_left _)) hden.le, ?_⟩
      rw [div_le_one hden]
      linarith [besselI_zero_monotoneOn_nonneg harg0 hβ.le harg1]
    · exact ⟨le_rfl, zero_le_one⟩
  · intro t ht
    rw [cKBWindow_apply, ite_eq_right_iff]
    intro hle
    exact False.elim (not_le_of_gt ht hle)
  · intro t
    simp only [cKBWindow_apply, abs_neg, mul_neg, neg_div, neg_sq]
  · have hI : Continuous (Real.besselI 0) := by
      simpa [Nat.cast_zero] using Real.continuous_besselI_natCast 0
    have hcont : Continuous (fun t : ℝ ↦
        (Real.besselI 0 (windowBeta N L m * Real.sqrt (1 - (L * t / (m : ℝ)) ^ 2)) - 1) /
          (Real.besselI 0 (windowBeta N L m) - 1)) := by fun_prop
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    rw [cKBWindow_apply, ite_eq_left_iff]
    intro hnot
    exact False.elim (hnot (abs_le.mpr ht))
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    have ht₁' : |t₁| ≤ (m : ℝ) / L := abs_le.mpr ⟨by linarith [ht₁.1, div_pos hm_pos hL], ht₁.2⟩
    have ht₂' : |t₂| ≤ (m : ℝ) / L := abs_le.mpr ⟨by linarith [ht₂.1, div_pos hm_pos hL], ht₂.2⟩
    rw [cKBWindow_apply, cKBWindow_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd ht₁' h), ite_eq_left_iff.mpr (fun h ↦ absurd ht₂' h)]
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ 1) hden.le
    refine besselI_zero_monotoneOn_nonneg ?_ ?_ ?_
    · exact mul_nonneg hβ.le (sqrt_one_sub_scaled_sq_mem_Icc hL hm ht₂').1
    · exact mul_nonneg hβ.le (sqrt_one_sub_scaled_sq_mem_Icc hL hm ht₁').1
    · exact mul_le_mul_of_nonneg_left
        (sqrt_one_sub_scaled_sq_antitone hL hm ht₁ ht₂ ht₁₂) hβ.le
  · have h0 : |(0 : ℝ)| ≤ (m : ℝ) / L := by simp [div_nonneg hm_pos.le hL.le]
    rw [cKBWindow_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    simp only [mul_zero, zero_div, sq, sub_zero, Real.sqrt_one, mul_one]
    exact div_self hden.ne'

/-- The regularized Shannon sampling formula `(R_{φ, m} f)(t)` interpolates `f` at every grid
point `n / L` (`n ∈ ℤ`) whenever `φ ∈ Φ_{m/L}`. -/
theorem regShannonSum_interpolating {L : ℝ} (hL : L ≠ 0) {m : ℕ} {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) (f : ℝ → ℂ) (n : ℤ) :
    regShannonSum L φ f ((n : ℝ) / L) = f ((n : ℝ) / L) := by
  rw [regShannonSum_apply]
  have hsingle : ∀ k : ℤ, k ≠ n →
      f ((k : ℝ) / L) * (regSincKernel L φ ((n : ℝ) / L - (k : ℝ) / L) : ℂ) = 0 := by
    intro k hkn
    rw [regSincKernel_apply]
    have harg : L * Real.pi * ((n : ℝ) / L - (k : ℝ) / L) = ((n - k : ℤ) : ℝ) * Real.pi := by
      push_cast
      field_simp [hL]
    have hnk : ((n - k : ℤ) : ℝ) * Real.pi ≠ 0 := by
      refine mul_ne_zero ?_ Real.pi_ne_zero
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hkn))
    rw [harg, Real.sinc_of_ne_zero hnk, Real.sin_int_mul_pi, zero_div, zero_mul,
      Complex.ofReal_zero, mul_zero]
  rw [tsum_eq_single n hsingle, regSincKernel_apply]
  have hφ0 : φ 0 = 1 := (isTimeWindow_iff.mp hφ).2.2.2.2.2
  simp [hφ0]

/-- Localized sampling property: for `φ ∈ Φ_{m/L}` and `0 < L`, every nonzero summand of
`regShannonSum L φ f t` satisfies `|(k : ℝ) - L * t| ≤ m`, and at most `2 * m + 1` summands are
nonzero. -/
theorem regShannonSum_localized_support {L : ℝ} (hL : 0 < L) {m : ℕ} {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) (f : ℝ → ℂ) (t : ℝ) :
    (∀ k : ℤ, f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) ≠ 0 →
      |(k : ℝ) - L * t| ≤ (m : ℝ)) ∧
    ∃ S : Finset ℤ, S.card ≤ 2 * m + 1 ∧
      ∀ k : ℤ, f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) ≠ 0 → k ∈ S := by
  have hsupp : ∀ x : ℝ, (m : ℝ) / L < |x| → φ x = 0 := (isTimeWindow_iff.mp hφ).2.1
  have hbound : ∀ k : ℤ, f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) ≠ 0 →
      |(k : ℝ) - L * t| ≤ (m : ℝ) := by
    intro k hk
    by_contra hgt
    push Not at hgt
    have hgt' : (m : ℝ) / L < |t - (k : ℝ) / L| := by
      rw [div_lt_iff₀ hL]
      have heq : |t - (k : ℝ) / L| * L = |(k : ℝ) - L * t| := by
        rw [← abs_of_pos hL, ← abs_mul, abs_sub_comm]
        congr 1
        rw [abs_of_pos hL]
        field_simp [hL.ne']
      linarith
    apply hk
    simp [regSincKernel_apply, hsupp _ hgt']
  refine ⟨hbound, ?_⟩
  let a : ℤ := ⌈L * t - (m : ℝ)⌉
  refine ⟨Finset.Icc a (a + 2 * (m : ℤ)), ?_, ?_⟩
  · have hcard : (Finset.Icc a (a + 2 * (m : ℤ))).card = 2 * m + 1 := by
      rw [Int.card_Icc]
      omega
    exact hcard.le
  · intro k hk
    have hk_le := abs_le.mp (hbound k hk)
    rw [Finset.mem_Icc]
    refine ⟨Int.ceil_le.mpr (by linarith), ?_⟩
    have ha : L * t - (m : ℝ) ≤ (a : ℝ) := Int.le_ceil _
    have hk_int : (k : ℝ) < (a + 2 * (m : ℤ) + 1 : ℤ) := by
      push_cast
      linarith
    exact Int.lt_add_one_iff.mp (Int.cast_lt.mp hk_int)

/-- On `t ∈ [-1, 1]` with `L = (L_nat : ℝ) > 0`, the regularized Shannon sampling series reduces
to the finite symmetric sum `regShannonTruncSum L (L_nat + m) φ f t`. -/
theorem regShannonSum_eq_truncSum_on_Icc {L_nat : ℕ} (hL_nat : 0 < L_nat) {L : ℝ}
    (hL : L = (L_nat : ℝ)) {m : ℕ} {φ : ℝ → ℝ} (hφ : IsTimeWindow L m φ) (f : ℝ → ℂ)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    regShannonSum L φ f t = regShannonTruncSum L (L_nat + m) φ f t := by
  have hL_pos : 0 < L := by rw [hL]; exact_mod_cast hL_nat
  rw [regShannonSum_apply, regShannonTruncSum_apply]
  refine tsum_eq_sum fun k hk ↦ ?_
  by_contra hne
  have hle := (regShannonSum_localized_support hL_pos hφ f t).1 k hne
  have ht_abs : |L * t| ≤ (L_nat : ℝ) := by
    rw [abs_mul, abs_of_pos hL_pos, hL]
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    nlinarith [show (0 : ℝ) ≤ (L_nat : ℝ) by positivity]
  have hk_abs : |(k : ℝ)| ≤ (L_nat + m : ℕ) := by
    push_cast
    have htri : |(k : ℝ)| ≤ |(k : ℝ) - L * t| + |L * t| := by
      simpa using abs_add_le ((k : ℝ) - L * t) (L * t)
    linarith
  apply hk
  rw [Finset.mem_Icc]
  have hk_int : |k| ≤ ((L_nat + m : ℕ) : ℤ) := by
    exact_mod_cast hk_abs
  exact abs_le.mp hk_int

private def specBox (N τ : ℝ) (ξ : ℝ) : ℂ :=
  Set.indicator (Icc (-N / 2) (N / 2))
    (fun w : ℝ ↦ ((1 / N : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (w : ℂ)))
    ξ

private lemma integrable_specBox (N τ : ℝ) :
    Integrable (specBox N τ) volume := by
  have hcont : Continuous (fun w : ℝ ↦
      ((1 / N : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (w : ℂ))) := by
    fun_prop
  exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma memLp_two_specBox (N τ : ℝ) :
    MemLp (specBox N τ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (integrable_specBox N τ).aestronglyMeasurable).mpr ?_
  have hsq : Integrable ((Icc (-N / 2) (N / 2)).indicator (fun _ : ℝ ↦ (1 / N) ^ 2)) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine hsq.congr (.of_forall fun ξ ↦ ?_)
  simp only [specBox, Set.indicator_apply]
  split_ifs with hξ
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (ξ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    rw [hexp, one_pow, mul_one]
  · simp

private lemma norm_toLp_sq_eq_integral {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp f hf, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private lemma integrable_cexp_mul_specBox (N τ t : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) * specBox N τ ξ)
      volume := by
  have hc : Continuous (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I)) := by
    have h1 : Continuous (fun ξ : ℝ ↦
        Complex.exp (((2 * Real.pi * (ξ * t) : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    convert h1 using 2 with ξ
    simp only [RCLike.inner_apply, conj_trivial]
    ring_nf
  refine (integrable_specBox N τ).norm.mono'
    (hc.aestronglyMeasurable.mul (integrable_specBox N τ).aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourierInv_specBox_eq_sinc {N : ℝ} (hN : 0 < N) (τ t : ℝ) :
    𝓕⁻ (specBox N τ) t = (Real.sinc (N * Real.pi * (t - τ)) : ℂ) := by
  rw [Real.fourierInv_eq']
  have hrew :
      (fun v : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪v, t⟫_ℝ) * Complex.I) • specBox N τ v) =
      Set.indicator (Icc (-N / 2) (N / 2)) (fun ξ : ℝ ↦
        ((1 / N : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((t - τ : ℝ) : ℂ) * (ξ : ℂ))) := by
    ext ξ
    simp only [specBox, Set.indicator_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    split_ifs with hξ
    · rw [← mul_assoc, mul_comm _ ((1 / N : ℝ) : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · ring
  rw [hrew, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
  by_cases hdt : t - τ = 0
  · rw [hdt]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, Real.sinc_zero, Complex.ofReal_one]
    push_cast; field_simp [hN.ne']; ring
  · have hc : 2 * Real.pi * (t - τ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hdt
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I)) hc (a := -N / 2) (b := N / 2)
    have hrew2 : (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((t - τ : ℝ) : ℂ) * (ξ : ℂ))) =
        fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * (t - τ) * ξ : ℝ) : ℂ) * Complex.I) := by
      ext ξ; congr 1; push_cast; ring
    rw [hrew2, hcomp]
    have ha : 2 * Real.pi * (t - τ) * (-N / 2) = -(N * Real.pi * (t - τ)) := by ring
    have hb : 2 * Real.pi * (t - τ) * (N / 2) = N * Real.pi * (t - τ) := by ring
    rw [ha, hb, integral_exp_mul_I_eq_sinc, Complex.real_smul]
    push_cast; field_simp [hN.ne', hdt, Real.pi_ne_zero]
    have hdtC : ((t : ℂ) - (τ : ℂ)) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (sub_ne_zero.mp hdt))
    exact mul_div_cancel_left₀ _ hdtC

/-- Shifted normalized `sinc` functions `t ↦ sinc(N π (t - τ))` belong to `𝓑_{N/2}(ℝ)` for `0 < N`.
-/
theorem sinc_shift_isPaleyWiener {N : ℝ} (hN : 0 < N) (τ : ℝ) :
    MeasureTheory.IsPaleyWiener (N / 2) (fun t : ℝ ↦ (Real.sinc (N * Real.pi * (t - τ)) : ℂ)) := by
  have hmem := memLp_two_specBox N τ
  set g : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hmem.toLp (specBox N τ))
  have hpw_g : MeasureTheory.Lp.IsPaleyWiener (N / 2) g := by
    rw [MeasureTheory.Lp.isPaleyWiener_iff]
    have hfg : Lp.fourierTransformₗᵢ ℝ ℂ g = hmem.toLp (specBox N τ) :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
    rw [hfg]
    filter_upwards [hmem.coeFn_toLp] with ξ hξ hlt
    rw [hξ, specBox, Set.indicator_of_notMem]
    intro hmemIcc
    exact not_le_of_gt hlt (abs_le.mpr ⟨by linarith [hmemIcc.1], hmemIcc.2⟩)
  have hae : (g : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ (Real.sinc (N * Real.pi * (t - τ)) : ℂ) := by
    refine hpw_g.coeFn_ae_eq_paleyWienerExt.trans (.of_forall fun t ↦ ?_)
    dsimp only
    rw [hpw_g.paleyWienerExt_real_eq_fourierInv t, ← fourierInv_specBox_eq_sinc hN τ t]
    have hfg : Lp.fourierTransformₗᵢ ℝ ℂ g = hmem.toLp (specBox N τ) :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
    rw [hfg, Real.fourierInv_eq', Real.fourierInv_eq']
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with ξ hξ
    rw [hξ]
  exact (MeasureTheory.isPaleyWiener_congr_ae hae).mp hpw_g.isPaleyWiener_coeFn

/-- For every `0 < N`, the normalized benchmark function `testBandlimitedFn N` belongs to the
Paley–Wiener space `𝓑_{N/2}(ℝ)`. -/
theorem testBandlimitedFn_mem_isBandlimited {N : ℝ} (hN : 0 < N) :
    IsBandlimitedHalfN N (testBandlimitedFn N) := by
  rw [isBandlimitedHalfN_iff]
  have h0 := sinc_shift_isPaleyWiener hN 0
  have h1 := sinc_shift_isPaleyWiener hN 1
  have hcomb : MeasureTheory.IsPaleyWiener (N / 2)
      (((Real.sqrt (4 * N / 5) : ℝ) : ℂ) •
        ((fun t : ℝ ↦ (Real.sinc (N * Real.pi * (t - 0)) : ℂ)) +
          ((1 / 2 : ℝ) : ℂ) • (fun t : ℝ ↦ (Real.sinc (N * Real.pi * (t - 1)) : ℂ)))) :=
    (h0.add (h1.smul _)).smul _
  refine hcomb.of_ae_eq (.of_forall fun t ↦ ?_)
  simp [testBandlimitedFn_apply, sub_zero]

/-- Exact squared `L²` norm of `testBandlimitedFn N` for `0 < N`, equal to `1` whenever
`N = (N_nat : ℝ)` is a positive integer. -/
theorem testBandlimitedFn_norm_sq {N : ℝ} (hN : 0 < N) :
    ∫ t : ℝ, ‖testBandlimitedFn N t‖ ^ 2 = 1 + 4 * Real.sin (N * Real.pi) / (5 * N * Real.pi) := by
  let c : ℂ := ((Real.sqrt (4 * N / 5) : ℝ) : ℂ)
  let spec : ℝ → ℂ := fun ξ ↦ c * (specBox N 0 ξ + ((1 / 2 : ℝ) : ℂ) * specBox N 1 ξ)
  have hmem_spec : MemLp spec 2 volume :=
    ((memLp_two_specBox N 0).add ((memLp_two_specBox N 1).const_mul _)).const_smul c
  set u : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hmem_spec.toLp spec)
  have hpw_u : MeasureTheory.Lp.IsPaleyWiener (N / 2) u := by
    rw [MeasureTheory.Lp.isPaleyWiener_iff]
    have hfg : Lp.fourierTransformₗᵢ ℝ ℂ u = hmem_spec.toLp spec :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
    rw [hfg]
    filter_upwards [hmem_spec.coeFn_toLp] with ξ hξ hlt
    have hnot : ξ ∉ Icc (-N / 2) (N / 2) :=
      fun hmemIcc ↦ not_le_of_gt hlt (abs_le.mpr ⟨by linarith [hmemIcc.1], hmemIcc.2⟩)
    rw [hξ]; dsimp only [spec, specBox]
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]; ring
  have hu_ae : (u : ℝ → ℂ) =ᵐ[volume] testBandlimitedFn N := by
    refine hpw_u.coeFn_ae_eq_paleyWienerExt.trans (.of_forall fun t ↦ ?_)
    dsimp only
    rw [hpw_u.paleyWienerExt_real_eq_fourierInv t]
    have hfg : Lp.fourierTransformₗᵢ ℝ ℂ u = hmem_spec.toLp spec :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
    have hinv_eq : 𝓕⁻ (Lp.fourierTransformₗᵢ ℝ ℂ u : ℝ → ℂ) t = 𝓕⁻ spec t := by
      rw [hfg, Real.fourierInv_eq', Real.fourierInv_eq']
      refine integral_congr_ae ?_
      filter_upwards [hmem_spec.coeFn_toLp] with ξ hξ
      rw [hξ]
    rw [hinv_eq]
    have hlin : 𝓕⁻ spec t = c * (𝓕⁻ (specBox N 0) t + ((1 / 2 : ℝ) : ℂ) * 𝓕⁻ (specBox N 1) t) := by
      simp only [spec, Real.fourierInv_eq', smul_eq_mul]
      have hsplit : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) *
          (c * (specBox N 0 ξ + ((1 / 2 : ℝ) : ℂ) * specBox N 1 ξ))) =
          fun ξ : ℝ ↦ c * (Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) * specBox N 0 ξ +
            ((1 / 2 : ℝ) : ℂ) * (Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) *
              specBox N 1 ξ)) := by ext ξ; ring
      rw [hsplit, integral_const_mul,
        integral_add (integrable_cexp_mul_specBox N 0 t)
          ((integrable_cexp_mul_specBox N 1 t).const_mul _),
        integral_const_mul]
    rw [hlin, fourierInv_specBox_eq_sinc hN 0 t, fourierInv_specBox_eq_sinc hN 1 t]
    simp [c, testBandlimitedFn_apply, sub_zero]
  have hplancherel : ∫ t : ℝ, ‖testBandlimitedFn N t‖ ^ 2 = ∫ ξ : ℝ, ‖spec ξ‖ ^ 2 := by
    have h1 : ∫ t : ℝ, ‖testBandlimitedFn N t‖ ^ 2 = ∫ t : ℝ, ‖(u : ℝ → ℂ) t‖ ^ 2 :=
      integral_congr_ae (hu_ae.mono fun t ht ↦ by dsimp; rw [ht])
    have h2 : ∫ t : ℝ, ‖(u : ℝ → ℂ) t‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [Lp.norm_def]
      change ∫ t : ℝ, ‖(u : ℝ → ℂ) t‖ ^ 2 = (eLpNorm (u : ℝ → ℂ) 2 volume).toReal ^ 2
      rw [(Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      norm_num
    have h3 : ‖u‖ ^ 2 = ‖hmem_spec.toLp spec‖ ^ 2 := by
      rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map u, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
    linarith [norm_toLp_sq_eq_integral hmem_spec]
  rw [hplancherel]
  have hnorm_eq : (fun ξ : ℝ ↦ ‖spec ξ‖ ^ 2) =
      Set.indicator (Icc (-N / 2) (N / 2))
        (fun ξ : ℝ ↦ (4 / (5 * N)) * (5 / 4 + Real.cos (2 * Real.pi * ξ))) := by
    ext ξ
    simp only [spec, specBox, Set.indicator_apply]
    split_ifs with hξ
    · rw [norm_mul, mul_pow]
      have hc_sq : ‖c‖ ^ 2 = 4 * N / 5 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
      have hterm : ‖((1 / N : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (0 : ℂ) * (ξ : ℂ)) +
          ((1 / 2 : ℝ) : ℂ) * (((1 / N : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (ξ : ℂ)))‖ ^ 2 =
          (1 / N) ^ 2 * (5 / 4 + Real.cos (2 * Real.pi * ξ)) := by
        have hfac : ((1 / N : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (0 : ℂ) * (ξ : ℂ)) +
            ((1 / 2 : ℝ) : ℂ) * (((1 / N : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (ξ : ℂ))) =
            ((1 / N : ℝ) : ℂ) *
              (1 + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((-(2 * Real.pi * ξ) : ℝ) * Complex.I)) := by
          simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
          push_cast
          ring_nf
        rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← Complex.normSq_eq_norm_sq]
        congr 1
        rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
          Complex.add_im, Complex.one_im, Complex.mul_im, mul_one, zero_add, Real.cos_neg,
          Real.sin_neg]
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * ξ)]
      rw [hc_sq]
      convert congrArg ((4 * N / 5) * ·) hterm using 1
      field_simp [hN.ne']
    · simp
  have hcos_int :
      IntervalIntegrable (fun ξ : ℝ ↦ Real.cos (2 * Real.pi * ξ)) volume (-N / 2) (N / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [hnorm_eq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hcos_int]
  have hint_cos : ∫ ξ in (-N / 2)..(N / 2), Real.cos (2 * Real.pi * ξ) =
      Real.sin (N * Real.pi) / Real.pi := by
    have hcomp := intervalIntegral.integral_comp_mul_left Real.cos
      (by positivity : 2 * Real.pi ≠ 0) (a := -N / 2) (b := N / 2)
    have ha : 2 * Real.pi * (-N / 2) = -(N * Real.pi) := by ring
    have hb : 2 * Real.pi * (N / 2) = N * Real.pi := by ring
    rw [hcomp, ha, hb, integral_cos, Real.sin_neg]
    simp only [smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    ring
  rw [intervalIntegral.integral_const, hint_cos]
  simp only [smul_eq_mul]
  field_simp [hN.ne', Real.pi_ne_zero]
  ring

/-- The benchmark function `testBandlimitedFn (N_nat : ℝ)` (`N_nat : ℕ`, `0 < N_nat`) belongs to
`𝓑_{N/2}(ℝ)` and has unit `L²` norm. -/
theorem testBandlimitedFn_mem_and_norm {N_nat : ℕ} (hN : 0 < N_nat) :
    IsBandlimitedHalfN (N_nat : ℝ) (testBandlimitedFn (N_nat : ℝ)) ∧
      ∫ t : ℝ, ‖testBandlimitedFn (N_nat : ℝ) t‖ ^ 2 = 1 := by
  have hN_pos : (0 : ℝ) < (N_nat : ℝ) := by exact_mod_cast hN
  refine ⟨testBandlimitedFn_mem_isBandlimited hN_pos, ?_⟩
  rw [testBandlimitedFn_norm_sq hN_pos, Real.sin_nat_mul_pi]
  ring

/-! ### 2. Poisson Summation and General Error Bound (`Theorem:error-Rmf`) -/

private lemma sinc_mul_eq_integral_cexp {L : ℝ} (hL : 0 < L) (t : ℝ) :
    (Real.sinc (L * Real.pi * t) : ℂ) =
      ((1 / L : ℝ) : ℂ) *
        ∫ u in (-L / 2)..(L / 2), Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) := by
  have h0 := fourierInv_specBox_eq_sinc hL 0 t
  rw [sub_zero] at h0
  rw [← h0, Real.fourierInv_eq']
  have hrew : (fun v : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪v, t⟫_ℝ) * Complex.I) • specBox L 0 v) =
      Set.indicator (Icc (-L / 2) (L / 2)) (fun u : ℝ ↦
        ((1 / L : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ))) := by
    ext u
    simp only [specBox, Set.indicator_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    split_ifs with hu
    · simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    · ring
  rw [hrew, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]

private lemma timeWindow_nonneg {L : ℝ} {m : ℕ} {φ : ℝ → ℝ} (hφ : IsTimeWindow L m φ) (t : ℝ) :
    0 ≤ φ t :=
  ((isTimeWindow_iff.mp hφ).1 t).1

private lemma timeWindow_le_one {L : ℝ} {m : ℕ} {φ : ℝ → ℝ} (hφ : IsTimeWindow L m φ) (t : ℝ) :
    φ t ≤ 1 :=
  ((isTimeWindow_iff.mp hφ).1 t).2

private lemma integrable_timeWindow {L : ℝ} (_hL : 0 < L) {m : ℕ} (hm : 2 ≤ m) {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) :
    Integrable φ volume := by
  have hsupp : ∀ x : ℝ, (m : ℝ) / L < |x| → φ x = 0 := (isTimeWindow_iff.mp hφ).2.1
  have hcont : ContinuousOn φ (Icc (-((m : ℝ) / L)) ((m : ℝ) / L)) :=
    (isTimeWindow_iff.mp hφ).2.2.2.1
  have hind : φ = Set.indicator (Icc (-((m : ℝ) / L)) ((m : ℝ) / L)) φ := by
    ext x
    rw [Set.indicator_apply]
    split_ifs with hx
    · rfl
    · refine hsupp x ?_
      rw [← not_le]
      exact fun hle ↦ hx (abs_le.mp hle)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hIcc_lt : volume (Icc (-((m : ℝ) / L)) ((m : ℝ) / L)) < ⊤ := isCompact_Icc.measure_lt_top
  rw [hind]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  exact IntegrableOn.of_bound hIcc_lt (hcont.aestronglyMeasurable measurableSet_Icc) 1
    (ae_restrict_of_forall_mem measurableSet_Icc fun x _ ↦ by
      rw [Real.norm_of_nonneg (timeWindow_nonneg hφ x)]
      exact timeWindow_le_one hφ x)

private lemma continuous_regSincKernel {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m) {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) :
    Continuous (regSincKernel L φ) := by
  let R : ℝ := (m : ℝ) / L
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR_pos : 0 < R := div_pos hm_pos hL
  have hsupp : ∀ x : ℝ, R < |x| → φ x = 0 := (isTimeWindow_iff.mp hφ).2.1
  have hrew : regSincKernel L φ = fun t : ℝ ↦ Real.sinc (L * Real.pi * t) * φ t := by
    ext t; exact regSincKernel_apply L φ t
  have hcont_in : ContinuousOn (regSincKernel L φ) (Icc (-R) R) := by
    rw [hrew]
    intro x hx
    exact ((Real.continuous_sinc.comp
      (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt).mul
      ((isTimeWindow_iff.mp hφ).2.2.2.1 x hx)
  have hbdy_neg : regSincKernel L φ (-R) = 0 := by
    rw [regSincKernel_apply]
    have harg : L * Real.pi * (-R) = -((m : ℝ) * Real.pi) := by
      dsimp only [R]
      field_simp [hL.ne']
    rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero (by positivity [Real.pi_pos]),
      Real.sin_nat_mul_pi, zero_div, zero_mul]
  have hbdy_pos : regSincKernel L φ R = 0 := by
    rw [regSincKernel_apply]
    have harg : L * Real.pi * R = (m : ℝ) * Real.pi := by
      dsimp only [R]
      field_simp [hL.ne']
    rw [harg, Real.sinc_of_ne_zero (by positivity [Real.pi_pos]),
      Real.sin_nat_mul_pi, zero_div, zero_mul]
  have hcont_left : ContinuousOn (regSincKernel L φ) (Iic (-R)) := by
    have heq : EqOn (regSincKernel L φ) (fun _ ↦ 0) (Iic (-R)) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact hbdy_neg
      · rw [regSincKernel_apply, hsupp x (lt_abs.mpr (Or.inr (by linarith))), mul_zero]
    exact continuousOn_const.congr heq
  have hcont_right : ContinuousOn (regSincKernel L φ) (Ici R) := by
    have heq : EqOn (regSincKernel L φ) (fun _ ↦ 0) (Ici R) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact hbdy_pos
      · rw [regSincKernel_apply, hsupp x (lt_abs.mpr (Or.inl hlt)), mul_zero]
    exact continuousOn_const.congr heq
  have hunion : Iic (-R) ∪ (Icc (-R) R ∪ Ici R) = univ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total x (-R) with h1 | h2
    · exact Or.inl h1
    · rcases le_total x R with h3 | h4
      · exact Or.inr (Or.inl ⟨h2, h3⟩)
      · exact Or.inr (Or.inr h4)
  rw [← continuousOn_univ, ← hunion]
  exact hcont_left.union_of_isClosed
    (hcont_in.union_of_isClosed hcont_right isClosed_Icc isClosed_Ici)
    isClosed_Iic (isClosed_Icc.union isClosed_Ici)

private lemma fourier_timeWindow_eq_cos_integral {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m)
    {φ : ℝ → ℝ} (hφ : IsTimeWindow L m φ) (v : ℝ) :
    ∫ s : ℝ, (φ s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (s : ℂ)) =
      ((∫ s : ℝ, φ s * Real.cos (2 * Real.pi * v * s) : ℝ) : ℂ) := by
  have hint_φ : Integrable φ volume := integrable_timeWindow hL hm hφ
  have heven : Function.Even φ := (isTimeWindow_iff.mp hφ).2.2.1
  have hrew : (fun s : ℝ ↦ (φ s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (s : ℂ))) =
      fun s : ℝ ↦ ((φ s * Real.cos (2 * Real.pi * v * s) : ℝ) : ℂ) -
        ((φ s * Real.sin (2 * Real.pi * v * s) : ℝ) : ℂ) * Complex.I := by
    ext s
    have harg : -2 * Real.pi * Complex.I * (v : ℂ) * (s : ℂ) =
        ((-(2 * Real.pi * v * s) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hint_cos : Integrable (fun s : ℝ ↦ φ s * Real.cos (2 * Real.pi * v * s)) volume :=
    hint_φ.norm.mono'
      (hint_φ.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeWindow_nonneg hφ s)]
        exact mul_le_of_le_one_right (timeWindow_nonneg hφ s) (Real.abs_cos_le_one _))
  have hint_sin : Integrable (fun s : ℝ ↦ φ s * Real.sin (2 * Real.pi * v * s)) volume :=
    hint_φ.norm.mono'
      (hint_φ.aestronglyMeasurable.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeWindow_nonneg hφ s)]
        exact mul_le_of_le_one_right (timeWindow_nonneg hφ s) (Real.abs_sin_le_one _))
  have hodd_zero : ∫ s : ℝ, φ s * Real.sin (2 * Real.pi * v * s) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun s : ℝ ↦ φ s * Real.sin (2 * Real.pi * v * s)) volume
    have heq : (fun s : ℝ ↦ φ (-s) * Real.sin (2 * Real.pi * v * (-s))) =
        fun s : ℝ ↦ -(φ s * Real.sin (2 * Real.pi * v * s)) := by
      ext s; rw [heven s, mul_neg, Real.sin_neg]; ring
    rw [heq, integral_neg] at hneg
    linarith
  have hint_sin_I : Integrable
      (fun s : ℝ ↦ ((φ s * Real.sin (2 * Real.pi * v * s) : ℝ) : ℂ) * Complex.I) volume :=
    hint_sin.ofReal.mul_const Complex.I
  rw [hrew, integral_sub
      (f := fun s : ℝ ↦ ((φ s * Real.cos (2 * Real.pi * v * s) : ℝ) : ℂ))
      (g := fun s : ℝ ↦ ((φ s * Real.sin (2 * Real.pi * v * s) : ℝ) : ℂ) * Complex.I)
      hint_cos.ofReal hint_sin_I,
    integral_complex_ofReal, integral_mul_const, integral_complex_ofReal, hodd_zero]
  simp

private lemma fourier_regSincKernel_eq_integral {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m)
    {φ : ℝ → ℝ} (hφ : IsTimeWindow L m φ) (v : ℝ) :
    ∫ s : ℝ, (regSincKernel L φ s : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (s : ℂ)) =
      ((1 / L : ℝ) : ℂ) *
        ((∫ u in (v - L / 2)..(v + L / 2),
          ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * u * s) : ℝ) : ℂ) := by
  let μU : Measure ℝ := volume.restrict (Icc (-L / 2) (L / 2))
  let F : ℝ × ℝ → ℂ := fun p ↦
    (φ p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((p.2 - v : ℝ) : ℂ) * (p.1 : ℂ))
  have hF_meas : AEStronglyMeasurable F (volume.prod μU) := by
    have hφ_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (φ p.1 : ℂ)) (volume.prod μU) :=
      (integrable_timeWindow hL hm hφ).ofReal.aestronglyMeasurable.comp_fst
    have hexp_cont : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((p.2 - v : ℝ) : ℂ) * (p.1 : ℂ))) := by
      fun_prop
    exact hφ_meas.mul hexp_cont.aestronglyMeasurable
  have hF_int : Integrable F (volume.prod μU) := by
    have hfin : IsFiniteMeasure μU := ⟨by simp [μU]⟩
    have hprod_dom : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * (1 : ℝ)) (volume.prod μU) :=
      (integrable_timeWindow hL hm hφ).mul_prod (integrable_const (1 : ℝ))
    refine hprod_dom.mono' hF_meas (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (timeWindow_nonneg hφ p.1), mul_one]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((p.2 - v : ℝ) : ℂ) * (p.1 : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    rw [hexp1, mul_one]
  have hrew : (fun s : ℝ ↦ (regSincKernel L φ s : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (s : ℂ))) =
      fun s : ℝ ↦ ((1 / L : ℝ) : ℂ) * ∫ u in Icc (-L / 2) (L / 2), F (s, u) := by
    ext s
    rw [regSincKernel_apply, Complex.ofReal_mul, sinc_mul_eq_integral_cexp hL s,
      intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hmul : (((1 / L : ℝ) : ℂ) * ∫ u in Icc (-L / 2) (L / 2),
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (s : ℂ))) *
        (φ s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (s : ℂ)) =
        ((1 / L : ℝ) : ℂ) * ∫ u in Icc (-L / 2) (L / 2), F (s, u) := by
      let c_s : ℂ := (φ s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (s : ℂ))
      have h1 : (((1 / L : ℝ) : ℂ) * ∫ u in Icc (-L / 2) (L / 2),
            Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (s : ℂ))) * c_s =
          ((1 / L : ℝ) : ℂ) * (c_s * ∫ u in Icc (-L / 2) (L / 2),
            Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (s : ℂ))) := by ring
      rw [mul_assoc, h1, ← integral_const_mul c_s]
      congr 1
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only [F, c_s]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    exact hmul
  rw [hrew, integral_const_mul, MeasureTheory.integral_integral_swap hF_int]
  congr 1
  have hinner : (fun u : ℝ ↦ ∫ s : ℝ, F (s, u)) =
      fun u : ℝ ↦ ((∫ s : ℝ, φ s * Real.cos (2 * Real.pi * (v - u) * s) : ℝ) : ℂ) := by
    ext u
    have hFeq : (fun s : ℝ ↦ F (s, u)) = fun s : ℝ ↦
        (φ s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((v - u : ℝ) : ℂ) * (s : ℂ)) := by
      ext s; dsimp only [F]; congr 2; push_cast; ring
    rw [hFeq, fourier_timeWindow_eq_cos_integral hL hm hφ (v - u)]
  rw [hinner, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_ofReal]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun w : ℝ ↦ ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * w * s)) v (a := -L / 2) (b := L / 2)
  have hb : v - (-L / 2) = v + L / 2 := by ring
  rw [hb] at hsub
  exact hsub

private lemma eq_zero_add_div_of_not_mem_Icc {L R : ℝ} (hL : 0 < L) {g : ℝ → ℂ}
    (hg_supp : ∀ y : ℝ, R < |y| → g y = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / L)) {k : ℤ}
    (hk : k ∉ Finset.Icc (-((⌈L * R⌉₊ + 2 : ℕ) : ℤ)) ((⌈L * R⌉₊ + 2 : ℕ) : ℤ)) :
    g (x + (k : ℝ) / L) = 0 := by
  let M : ℕ := ⌈L * R⌉₊ + 2
  refine hg_supp _ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hM_ge : L * R ≤ (M : ℝ) - 2 := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (L * R)]
  rcases hk with hlt | hgt
  · have hk_le : (k : ℝ) ≤ -((M : ℝ) + 1) := by
      have : k ≤ -(M : ℤ) - 1 := by omega
      exact_mod_cast this
    have hy : R < -(x + (k : ℝ) / L) := by
      have h1 : (k : ℝ) / L ≤ -((M : ℝ) + 1) / L := div_le_div_of_nonneg_right hk_le hL.le
      have h2 : R ≤ ((M : ℝ) - 2) / L := (le_div_iff₀' hL).mpr hM_ge
      have h12 : ((M : ℝ) - 2) / L + 1 / L < ((M : ℝ) + 1) / L := by
        rw [← add_div]; exact div_lt_div_of_pos_right (by linarith) hL
      have hneg1 : -(((M : ℝ) + 1) / L) = -((M : ℝ) + 1) / L := by ring
      linarith [hx.2]
    exact lt_abs.mpr (Or.inr hy)
  · have hk_ge : (M : ℝ) + 1 ≤ (k : ℝ) := by
      have : (M : ℤ) + 1 ≤ k := by omega
      exact_mod_cast this
    have hy : R < x + (k : ℝ) / L := by
      have h1 : ((M : ℝ) + 1) / L ≤ (k : ℝ) / L := div_le_div_of_nonneg_right hk_ge hL.le
      have h2 : R ≤ ((M : ℝ) - 2) / L := (le_div_iff₀' hL).mpr hM_ge
      have h12 : ((M : ℝ) - 2) / L < ((M : ℝ) + 1) / L := div_lt_div_of_pos_right (by linarith) hL
      linarith [hx.1]
    exact lt_abs.mpr (Or.inl hy)

private lemma integral_periodization_eq {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} (hg_cont : Continuous g)
    {R : ℝ} (hg_supp : ∀ y : ℝ, R < |y| → g y = 0) :
    ∫ x in (0 : ℝ)..(1 / L), (∑' k : ℤ, g (x + (k : ℝ) / L)) = ∫ y : ℝ, g y := by
  let M : ℕ := ⌈L * R⌉₊ + 2
  have hrew : EqOn (fun x : ℝ ↦ ∑' k : ℤ, g (x + (k : ℝ) / L))
      (fun x : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g (x + (k : ℝ) / L)) (Icc 0 (1 / L)) :=
    fun _ hx ↦ tsum_eq_sum fun _ hk ↦ eq_zero_add_div_of_not_mem_Icc hL hg_supp hx hk
  have hint_sum_eq : ∀ s : Finset ℤ,
      ∫ x in (0 : ℝ)..(1 / L), ∑ k ∈ s, g (x + (k : ℝ) / L) =
        ∑ k ∈ s, ∫ x in (0 : ℝ)..(1 / L), g (x + (k : ℝ) / L) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_int : IntervalIntegrable (fun x : ℝ ↦ g (x + (a : ℝ) / L)) volume 0 (1 / L) :=
        (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (1 / L)
      have hs'_int :
          IntervalIntegrable (fun x : ℝ ↦ ∑ k ∈ s', g (x + (k : ℝ) / L)) volume 0 (1 / L) := by
        clear ih ha ha_int
        induction s' using Finset.induction_on with
        | empty => simp
        | @insert b s'' hb ihs =>
          simp only [Finset.sum_insert hb]
          exact ((hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0
            (1 / L)).add ihs
      rw [intervalIntegral.integral_add ha_int hs'_int]
      exact congrArg₂ (· + ·) rfl ih
  rw [intervalIntegral.integral_congr (uIcc_of_le (one_div_pos.mpr hL).le ▸ hrew),
    hint_sum_eq (Finset.Icc (-(M : ℤ)) (M : ℤ))]
  have hshift : ∀ k : ℤ, ∫ x in (0 : ℝ)..(1 / L), g (x + (k : ℝ) / L) =
      ∫ y in ((k : ℝ) / L)..(((k + 1 : ℤ) : ℝ) / L), g y := by
    intro k
    have hcomp := intervalIntegral.integral_comp_add_right g ((k : ℝ) / L) (a := 0) (b := 1 / L)
    have ha : 0 + (k : ℝ) / L = (k : ℝ) / L := zero_add _
    have hb : 1 / L + (k : ℝ) / L = ((k + 1 : ℤ) : ℝ) / L := by push_cast; ring
    rw [ha, hb] at hcomp
    exact hcomp
  simp_rw [hshift]
  have hadj : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∫ y in ((k : ℝ) / L)..(((k + 1 : ℤ) : ℝ) / L), g y =
      ∫ y in ((-(M : ℤ) : ℝ) / L)..((((M : ℤ) + 1 : ℤ) : ℝ) / L), g y := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun n : ℕ ↦ ((-(M : ℤ) + (n : ℤ) : ℤ) : ℝ) / L) (n := 2 * M + 1)
      (fun n _ ↦ hg_cont.intervalIntegrable _ _)
    have hidx : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∫ y in ((k : ℝ) / L)..(((k + 1 : ℤ) : ℝ) / L), g y =
        ∑ n ∈ Finset.range (2 * M + 1),
          ∫ y in (((-(M : ℤ) + (n : ℤ) : ℤ) : ℝ) / L)..
            (((-(M : ℤ) + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L), g y := by
      refine Finset.sum_bij (fun k _ ↦ (k + (M : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro n hn; rw [Finset.mem_range] at hn
        refine ⟨-(M : ℤ) + (n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        have hkn : (-(M : ℤ) + ((k + (M : ℤ)).toNat : ℤ)) = k := by omega
        have hkn1 : (-(M : ℤ) + (((k + (M : ℤ)).toNat + 1 : ℕ) : ℤ)) = k + 1 := by omega
        rw [hkn, hkn1]
    rw [hidx, hsum]
    congr 2 <;> · push_cast; ring
  rw [hadj]
  let A : ℝ := (-(M : ℤ) : ℝ) / L
  let B : ℝ := (((M : ℤ) + 1 : ℤ) : ℝ) / L
  have hAB : A ≤ B := by dsimp only [A, B]; gcongr; norm_cast; omega
  have hA_lt : A < -R := by
    dsimp only [A]; rw [div_lt_iff₀ hL]
    have hM_ge : L * R ≤ (M : ℝ) - 2 := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (L * R)]
    push_cast; nlinarith
  have hB_gt : R < B := by
    dsimp only [B]; rw [lt_div_iff₀ hL]
    have hM_ge : L * R ≤ (M : ℝ) - 2 := by dsimp only [M]; push_cast; linarith [Nat.le_ceil (L * R)]
    push_cast; nlinarith
  have hg_int : Integrable g volume := by
    have hind : g = Set.indicator (Icc A B) g := by
      ext y; rw [Set.indicator_apply]; split_ifs with hy
      · rfl
      · refine hg_supp y ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hlt | hgt
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl (lt_trans hB_gt hgt))
    rw [hind]; exact hg_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [intervalIntegral.integral_of_le hAB, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [Set.indicator_apply]; split_ifs with hy
  · rfl
  · symm; refine hg_supp y ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hlt | hgt
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (lt_trans hB_gt hgt))

/-- Interval integrals of an `L¹` function over shifted `L`-intervals are summable over `ℤ`. -/
theorem summable_interval_integral_of_integrable {φHat : ℝ → ℝ}
    (hφHat : Integrable φHat volume) {L : ℝ} (hL : 0 < L) (v : ℝ) :
    Summable (fun j : ℤ ↦
      |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), φHat u|) := by
  have h_le : ∀ j : ℤ,
      |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), φHat u| ≤
        ∫ u in Ioc (v - (j : ℝ) * L - L / 2) (v - (j : ℝ) * L + L / 2), ‖φHat u‖ := by
    intro j
    rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le (by linarith)]
    exact norm_integral_le_integral_norm _
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℤ ↦
      Ioc (v - (j : ℝ) * L - L / 2) (v - (j : ℝ) * L + L / 2)) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro u hui huj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith [hui.1, huj.2]
    · have hij' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      nlinarith [hui.2, huj.1]
  have hsum_le : Measure.sum (fun j : ℤ ↦
      volume.restrict (Ioc (v - (j : ℝ) * L - L / 2) (v - (j : ℝ) * L + L / 2))) ≤ volume := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.sum_apply _ hs]
    simp_rw [Measure.restrict_apply hs]
    rw [← MeasureTheory.measure_iUnion
      (fun i j hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right)
      (fun _ ↦ hs.inter measurableSet_Ioc)]
    exact measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  exact (hφHat.mono_measure hsum_le).summable_integral.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_le

/-- Poisson summation for the regularized kernel `ξ(t) = sinc(L π t) φ(t)`. -/
theorem poisson_summation_regSincKernel {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m)
    {φ : ℝ → ℝ} (hφ : IsTimeWindow L m φ)
    (hφHat_int : Integrable (fun v : ℝ ↦ ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * v * s)) volume)
    (t v : ℝ) :
    (∑' k : ℤ, (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / L : ℂ) * (v : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) *
        ∑' j : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ)) *
          ((∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2),
            ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * u * s) : ℝ) : ℂ) := by
  let T : ℝ := 1 / L
  have hT : 0 < T := one_div_pos.mpr hL
  let g : ℝ → ℂ := fun y : ℝ ↦
    (regSincKernel L φ (t - y) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((t - y : ℝ) : ℂ) * (v : ℂ))
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp
      ((continuous_regSincKernel hL hm hφ).comp (continuous_const.sub continuous_id))).mul
      (Complex.continuous_exp.comp (by fun_prop))
  have hsupp : ∀ x : ℝ, (m : ℝ) / L < |x| → φ x = 0 := (isTimeWindow_iff.mp hφ).2.1
  have hg_supp : ∀ y : ℝ, |t| + (m : ℝ) / L < |y| → g y = 0 := by
    intro y hy
    have hty : (m : ℝ) / L < |t - y| := by
      have htri : |y| ≤ |t| + |t - y| := by
        calc |y| = |t - (t - y)| := by ring_nf
          _ ≤ |t| + |t - y| := abs_sub t (t - y)
      linarith
    simp [g, regSincKernel_apply, hsupp _ hty]
  let H : ℝ → ℂ := fun x : ℝ ↦ ∑' k : ℤ, g (x + (k : ℝ) / L)
  have hH_cont : ContinuousOn H (Icc 0 T) := by
    let M : ℕ := ⌈L * (|t| + (m : ℝ) / L)⌉₊ + 2
    have heq : EqOn H (fun x : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g (x + (k : ℝ) / L))
        (Icc 0 T) :=
      fun _ hx ↦ tsum_eq_sum fun _ hk ↦ eq_zero_add_div_of_not_mem_Icc hL hg_supp hx hk
    have hsum_cont :
        Continuous (fun x : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g (x + (k : ℝ) / L)) := by
      induction Finset.Icc (-(M : ℤ)) (M : ℤ) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hg_cont.comp (continuous_id.add continuous_const)).add ih
    exact hsum_cont.continuousOn.congr heq
  let φHat : ℝ → ℝ := fun w : ℝ ↦ ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * w * s)
  let c : ℤ → ℂ := fun j : ℤ ↦
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ)) *
      ((∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), φHat u : ℝ) : ℂ)
  have hc_eq : ∀ j : ℤ, fourierCoeffOn hT H j = c j := by
    intro j
    rw [fourierCoeffOn_eq_integral, sub_zero]
    have h1 : (∫ x in (0 : ℝ)..T, fourier (-j) (x : AddCircle T) • H x) =
        ∫ y : ℝ, g y * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (y : ℂ) * (L : ℂ)) := by
      have hrew_int : (∫ x in (0 : ℝ)..T, fourier (-j) (x : AddCircle T) • H x) =
          ∫ x in (0 : ℝ)..(1 / L), ∑' k : ℤ,
            (g (x + (k : ℝ) / L) *
              Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) * (L : ℂ))) := by
        have hT1 : T = 1 / L := rfl
        conv_lhs => rw [hT1]
        congr 1 with x
        rw [smul_eq_mul, fourier_coe_apply]
        have harg : (2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) * (x : ℂ) / (T : ℂ)) =
            -2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) * (L : ℂ) := by
          dsimp only [T]; push_cast; field_simp [hL.ne']
        rw [harg, mul_comm, ← tsum_mul_right]
      have hg_j : ∀ x : ℝ, ∀ k : ℤ,
          g (x + (k : ℝ) / L) *
              Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) * (L : ℂ)) =
            g (x + (k : ℝ) / L) *
              Complex.exp
                (-2 * Real.pi * Complex.I * (j : ℂ) * ((x + (k : ℝ) / L : ℝ) : ℂ) * (L : ℂ)) := by
        intro x k; congr 1
        have hper :
            Complex.exp
                (-2 * Real.pi * Complex.I * (j : ℂ) * ((x + (k : ℝ) / L : ℝ) : ℂ) * (L : ℂ)) =
              Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) * (L : ℂ)) *
                Complex.exp (((-(j * k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hL.ne']; ring
        rw [hper, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp_rw [hg_j] at hrew_int
      have hcont_j : Continuous (fun y : ℝ ↦
          g y * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (y : ℂ) * (L : ℂ))) :=
        hg_cont.mul (Complex.continuous_exp.comp (by fun_prop))
      have hsupp_j : ∀ y : ℝ, |t| + (m : ℝ) / L < |y| →
          g y * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (y : ℂ) * (L : ℂ)) = 0 := by
        intro y hy; rw [hg_supp y hy, zero_mul]
      rw [hrew_int, integral_periodization_eq hL hcont_j hsupp_j]
    rw [h1]
    have hsub_y := MeasureTheory.integral_sub_left_eq_self
      (fun s : ℝ ↦ (regSincKernel L φ s : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((t - s : ℝ) : ℂ) * (L : ℂ))) volume t
    have hrew_y : (fun y : ℝ ↦
        g y * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (y : ℂ) * (L : ℂ))) =
        fun y : ℝ ↦
          (regSincKernel L φ (t - y) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((t - y : ℝ) : ℂ) * (v : ℂ)) *
            Complex.exp
              (-2 * Real.pi * Complex.I * (j : ℂ) * ((t - (t - y) : ℝ) : ℂ) * (L : ℂ)) := by
      ext y; simp only [g, sub_sub_cancel]
    rw [hrew_y, hsub_y]
    have hfactor : (fun s : ℝ ↦
        (regSincKernel L φ s : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((t - s : ℝ) : ℂ) * (L : ℂ))) =
        fun s : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ)) *
            ((regSincKernel L φ s : ℂ) *
              Complex.exp
                (-2 * Real.pi * Complex.I * ((v - (j : ℝ) * L : ℝ) : ℂ) * (s : ℂ))) := by
      ext s
      calc (regSincKernel L φ s : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((t - s : ℝ) : ℂ) * (L : ℂ))
          = (regSincKernel L φ s : ℂ) *
              (Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ)) *
                Complex.exp
                  (-2 * Real.pi * Complex.I * (j : ℂ) * ((t - s : ℝ) : ℂ) * (L : ℂ))) := by
            rw [mul_assoc]
        _ = (regSincKernel L φ s : ℂ) *
              (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ)) *
                Complex.exp
                  (-2 * Real.pi * Complex.I * ((v - (j : ℝ) * L : ℝ) : ℂ) * (s : ℂ))) := by
            congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        _ = Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ)) *
              ((regSincKernel L φ s : ℂ) *
                Complex.exp
                  (-2 * Real.pi * Complex.I * ((v - (j : ℝ) * L : ℝ) : ℂ) * (s : ℂ))) := by
            ring
    rw [hfactor, integral_const_mul,
      fourier_regSincKernel_eq_integral hL hm hφ (v - (j : ℝ) * L)]
    have hinvT : (1 / T : ℝ) = L := one_div_one_div L
    rw [hinvT, Complex.real_smul]
    dsimp only [c, φHat]; push_cast; field_simp [hL.ne']
  have hc_sum : Summable c := by
    refine Summable.of_norm_bounded (summable_interval_integral_of_integrable hφHat_int hL v)
      fun j ↦ ?_
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    rw [hexp1, one_mul]
  have hT_fact : Fact (0 < T) := ⟨hT⟩
  let S : ℝ → ℂ := fun x : ℝ ↦ ∑' j : ℤ, c j * fourier j (x : AddCircle T)
  have hfourier_norm : ∀ (k : ℤ) (x : ℝ), ‖fourier k (x : AddCircle T)‖ = 1 := by
    intro k x
    rw [fourier_coe_apply, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have hS_cont : Continuous S := by
    refine continuous_tsum (fun j ↦ continuous_const.mul
      ((fourier j).continuous.comp (AddCircle.continuous_mk' T))) hc_sum.norm fun j x ↦ ?_
    rw [norm_mul, hfourier_norm, mul_one]
  have hS_coeff : ∀ n : ℤ, fourierCoeffOn hT S n = c n := by
    intro n
    rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hT.le]
    simp only [smul_eq_mul]
    have hint_eq_S : (∫ x in Ioc 0 T, (fourier (-n) (x : AddCircle T)) * S x) =
        ∫ x in Ioc 0 T,
          ∑' j : ℤ, c j * (fourier (-n) (x : AddCircle T) * fourier j (x : AddCircle T)) := by
      congr 1 with x
      dsimp only [S]
      rw [← tsum_mul_left]
      congr 1 with j
      ring
    rw [hint_eq_S, MeasureTheory.integral_tsum]
    · have hsingle : ∀ j : ℤ, j ≠ n →
          (∫ x in Ioc 0 T,
            c j * (fourier (-n) (x : AddCircle T) * fourier j (x : AddCircle T))) = 0 := by
        intro j hjn
        rw [integral_const_mul]
        have hfcj := TauCeti.fourierCoeffOn_fourier hT j n
        rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hT.le,
          Pi.single_eq_of_ne hjn.symm] at hfcj
        have hzero_int :
            ∫ x in Ioc 0 T, fourier (-n) (x : AddCircle T) • fourier j (x : AddCircle T) = 0 := by
          by_contra hne
          have h1 : (1 / T : ℝ) ≠ 0 := by positivity
          exact h1 ((smul_eq_zero.mp hfcj).resolve_right hne)
        convert mul_zero (c j) using 2
      rw [tsum_eq_single n hsingle, integral_const_mul]
      have hfcn := TauCeti.fourierCoeffOn_fourier hT n n
      rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hT.le,
        Pi.single_eq_same] at hfcn
      have hint_one :
          ∫ x in Ioc 0 T, fourier (-n) (x : AddCircle T) * fourier n (x : AddCircle T) =
            ((T : ℝ) : ℂ) := by
        have h1 : (1 / T : ℝ) •
            ∫ x in Ioc 0 T, fourier (-n) (x : AddCircle T) * fourier n (x : AddCircle T) = 1 := by
          simpa [smul_eq_mul] using hfcn
        rw [Complex.real_smul] at h1
        have hTne : ((T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        calc ∫ x in Ioc 0 T, fourier (-n) (x : AddCircle T) * fourier n (x : AddCircle T)
            = ((T : ℝ) : ℂ) * (((1 / T : ℝ) : ℂ) *
                ∫ x in Ioc 0 T, fourier (-n) (x : AddCircle T) * fourier n (x : AddCircle T)) := by
              push_cast; field_simp [hTne]
          _ = ((T : ℝ) : ℂ) * 1 := by rw [h1]
          _ = ((T : ℝ) : ℂ) := mul_one _
      rw [hint_one, Complex.real_smul]
      have hTne : ((T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      push_cast; field_simp [hTne]
    · intro j
      exact (continuous_const.mul (((fourier (-n)).continuous.comp (AddCircle.continuous_mk' T)).mul
        ((fourier j).continuous.comp (AddCircle.continuous_mk' T)))).aestronglyMeasurable
    · have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp [Real.volume_Ioc]⟩
      have hmeas_lt : volume (Ioc 0 T) < ⊤ := by simp [Real.volume_Ioc]
      have hsum_nn : Summable (fun j : ℤ ↦ Real.toNNReal ‖c j‖ * (volume (Ioc 0 T)).toNNReal) :=
        NNReal.summable_coe.mp (by
          have h := hc_sum.norm.mul_right (volume (Ioc 0 T)).toReal
          refine h.congr fun j ↦ ?_
          simp only [NNReal.coe_mul, Real.coe_toNNReal _ (norm_nonneg _)]
          rfl)
      refine ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum_nn)
        (tsum_le_tsum fun j ↦ ?_)
      have hle : ∫⁻ x in Ioc 0 T, ‖c j * (fourier (-n) (x : AddCircle T) *
          fourier j (x : AddCircle T))‖ₑ ≤ ∫⁻ _ in Ioc 0 T, (‖c j‖ₑ : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_Ioc fun x _ ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [norm_mul, hfourier_norm, mul_one, le_rfl]
      refine hle.trans_eq ?_
      rw [setLIntegral_const, ENNReal.coe_mul, ENNReal.coe_toNNReal hmeas_lt.ne,
        ← ofReal_norm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
      exact congrArg (· * volume (Ioc 0 T))
        (ENNReal.coe_inj.mpr (Subtype.ext (Real.coe_toNNReal _ (norm_nonneg _)).symm))
  have hEq : EqOn H S (Icc 0 T) :=
    TauCeti.eqOn_Icc_of_fourierCoeffOn_eq hT (uIcc_of_le hT.le ▸ hH_cont) hS_cont.continuousOn
      fun n ↦ (hc_eq n).trans (hS_coeff n).symm
  have h0 := hEq ⟨le_rfl, hT.le⟩
  dsimp only [H, S] at h0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at h0
  have hfactor_lhs :
      (∑' k : ℤ, (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / L : ℂ) * (v : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) * ∑' k : ℤ, g ((k : ℝ) / L) := by
    rw [← tsum_mul_left]
    congr 1 with k
    calc (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / L : ℂ) * (v : ℂ))
        = (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((t - (k : ℝ) / L : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))) := by
          congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) * g ((k : ℝ) / L) := by
          dsimp only [g]; ring
  rw [hfactor_lhs, h0]

end Papers.arxiv_2306_17594

