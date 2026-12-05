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

public import Papers.arxiv_2306_17594.FrequencyWindow

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Smooth Frequency Window Functions

Formalization of the cubic Hermite and raised-cosine frequency window constructions and
truncation error estimates in Section 3 of Kircheis, Potts, and
Tasche, *On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`), under
standard Lean axioms. Convolution-based windows (`Lemma:convwithrho`, `Ex:conv_Bspline`, and
`Ex:Natterer`) reside in `ConvFreqWindows.lean`.

## Main declarations

* Cubic Hermite frequency window: `isFreqWindow_cub`, `cubFreqWindow_eq_freqWindow`,
  `invFourierWindow_cubFreqWindow`, `cubFreqWindow_truncation_error`
* Raised-cosine frequency window: `isFreqWindow_cos`, `cosFreqWindow_eq_freqWindow`,
  `invFourierWindow_cosFreqWindow`, `cosFreqWindow_truncation_error`

## Source correspondence (`Shannonsampl.tex`)

* `\label{Ex:cubicfrequencywindow}`, `\label{eq:err_est_psi3}`: `isFreqWindow_cub`,
  `cubFreqWindow_eq_freqWindow`, `invFourierWindow_cubFreqWindow`, `cubFreqWindow_truncation_error`
* `\label{Ex:coswindow}`, `\label{eq:psi_cos}`: `isFreqWindow_cos`,
  `cosFreqWindow_eq_freqWindow`, `invFourierWindow_cosFreqWindow`, `cosFreqWindow_truncation_error`

## Formalization Notes

None in Section 3.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. Cubic Hermite Frequency Window (`Example Ex:cubicfrequencywindow`) -/

/-- The cubic Hermite transition profile is admissible on `[N / 2, L / 2]` whenever `N < L`. -/
theorem isFreqWindow_cub {N L : ℝ} (hNL : N < L) :
    IsFreqWindow N L
      (fun v : ℝ ↦ (16 / (L - N) ^ 3) * (v - L / 2) ^ 2 * (v - (3 * N - L) / 4)) := by
  rw [isFreqWindow_iff]
  have hLN : 0 < L - N := sub_pos.mpr hNL
  refine ⟨by fun_prop, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · dsimp only
    have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hxN : 0 ≤ x - N / 2 := sub_nonneg.mpr hx.1
    have hyL : 0 ≤ L / 2 - y := sub_nonneg.mpr hy.2
    have hdiff : (16 / (L - N) ^ 3) * (x - L / 2) ^ 2 * (x - (3 * N - L) / 4) -
        (16 / (L - N) ^ 3) * (y - L / 2) ^ 2 * (y - (3 * N - L) / 4) =
        (8 / (L - N) ^ 3) * (y - x) * (3 * (x - N / 2) * (y - x) +
          6 * (x - N / 2) * (L / 2 - y) + (y - x) ^ 2 + 3 * (y - x) * (L / 2 - y)) := by
      field_simp [hLN.ne']; ring
    have hnonneg : 0 ≤ (8 / (L - N) ^ 3) * (y - x) * (3 * (x - N / 2) * (y - x) +
        6 * (x - N / 2) * (L / 2 - y) + (y - x) ^ 2 + 3 * (y - x) * (L / 2 - y)) := by positivity
    linarith
  · field_simp [hLN.ne']; ring
  · simp

/-- `cubFreqWindow N L` coincides with `freqWindow N L` for the cubic Hermite profile. -/
theorem cubFreqWindow_eq_freqWindow (N L : ℝ) :
    cubFreqWindow N L = freqWindow N L
      (fun v : ℝ ↦ (16 / (L - N) ^ 3) * (v - L / 2) ^ 2 * (v - (3 * N - L) / 4)) := by
  ext v; simp [cubFreqWindow_apply, freqWindow_apply]

/-- Inverse Fourier transform of `cubFreqWindow N L`. -/
theorem invFourierWindow_cubFreqWindow {N L : ℝ} (hN : 0 < N) (hNL : N < L) (t : ℝ) :
    invFourierWindow L (cubFreqWindow N L) t = cubTimeWindow N L t := by
  have hL : 0 < L := by linarith
  have hLN : 0 < L - N := sub_pos.mpr hNL
  have hNL_sum : 0 < N + L := by linarith
  rw [cubFreqWindow_eq_freqWindow, invFourierWindow_freqWindow_eq hN hNL (isFreqWindow_cub hNL)]
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, Real.cos_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, cubTimeWindow_apply, ite_true]
    let F₀ : ℝ → ℝ := fun v ↦ (16 / (L - N) ^ 3) *
      ((v - L / 2) ^ 3 * (v - (3 * N - L) / 4) / 3 - (v - L / 2) ^ 4 / 12)
    have hF₀ : ∫ v in (N / 2)..(L / 2),
        (16 / (L - N) ^ 3) * (v - L / 2) ^ 2 * (v - (3 * N - L) / 4) =
        F₀ (L / 2) - F₀ (N / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F₀) (fun v _ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hd1 : HasDerivAt (fun x : ℝ ↦ (x - L / 2) ^ 3) (3 * (v - L / 2) ^ 2 * 1) v := by
        convert ((hasDerivAt_id' v).sub_const (L / 2)).pow 3 using 1
      have hd2 : HasDerivAt (fun x : ℝ ↦ x - (3 * N - L) / 4) 1 v :=
        (hasDerivAt_id' v).sub_const ((3 * N - L) / 4)
      have hd3 : HasDerivAt (fun x : ℝ ↦ (x - L / 2) ^ 4) (4 * (v - L / 2) ^ 3 * 1) v := by
        convert ((hasDerivAt_id' v).sub_const (L / 2)).pow 4 using 1
      convert (((hd1.mul hd2).div_const 3).sub (hd3.div_const 12)).const_mul
        (16 / (L - N) ^ 3) using 1
      ring
    rw [hF₀]; dsimp only [F₀]; field_simp [hLN.ne']; ring
  · set ω := 2 * Real.pi * t
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    have hF1 : ∫ v in (0 : ℝ)..(N / 2), Real.cos (2 * Real.pi * v * t) =
        Real.sin (ω * (N / 2)) / ω := by
      rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦ Real.cos (ω * v + 0))
            (fun v _ ↦ by congr 1; dsimp only [ω]; ring),
          integral_cos_lin, ite_eq_right_iff.mpr fun h ↦ absurd h hω]; simp
    let P : ℝ → ℝ := fun v ↦ (16 / (L - N) ^ 3) * (v - L / 2) ^ 2 * (v - (3 * N - L) / 4)
    let P₁ : ℝ → ℝ := fun v ↦ (48 / (L - N) ^ 3) * (v - L / 2) * (v - N / 2)
    let P₂ : ℝ → ℝ := fun v ↦ (48 / (L - N) ^ 3) * (2 * v - (N + L) / 2)
    let P₃ : ℝ := 96 / (L - N) ^ 3
    let F : ℝ → ℝ := fun v ↦ P v * Real.sin (ω * v) / ω + P₁ v * Real.cos (ω * v) / ω ^ 2 -
      P₂ v * Real.sin (ω * v) / ω ^ 3 - P₃ * Real.cos (ω * v) / ω ^ 4
    have hF2 : ∫ v in (N / 2)..(L / 2), P v * Real.cos (2 * Real.pi * v * t) =
        F (L / 2) - F (N / 2) := by
      rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦ P v * Real.cos (ω * v))
        (fun v _ ↦ by congr 2; dsimp only [ω]; ring)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun v _ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hdP : HasDerivAt P (P₁ v) v := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - L / 2) ^ 2) (2 * (v - L / 2) * 1) v := by
          convert ((hasDerivAt_id' v).sub_const (L / 2)).pow 2 using 1; ring
        have h2 : HasDerivAt (fun x : ℝ ↦ x - (3 * N - L) / 4) 1 v :=
          (hasDerivAt_id' v).sub_const ((3 * N - L) / 4)
        convert ((h1.mul h2).const_mul (16 / (L - N) ^ 3)) using 1
        · ext x; dsimp only [P]; simp only [Pi.mul_apply]; ring
        · dsimp only [P₁]; ring
      have hdP₁ : HasDerivAt P₁ (P₂ v) v := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x - L / 2) 1 v := (hasDerivAt_id' v).sub_const (L / 2)
        have h2 : HasDerivAt (fun x : ℝ ↦ x - N / 2) 1 v := (hasDerivAt_id' v).sub_const (N / 2)
        convert ((h1.mul h2).const_mul (48 / (L - N) ^ 3)) using 1
        · ext x; dsimp only [P₁]; simp only [Pi.mul_apply]; ring
        · dsimp only [P₂]; ring
      have hdP₂ : HasDerivAt P₂ P₃ v := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x - (N + L) / 2) (2 * 1) v :=
          ((hasDerivAt_id' v).const_mul 2).sub_const ((N + L) / 2)
        convert h1.const_mul (48 / (L - N) ^ 3) using 1; dsimp only [P₃]; ring
      have hdsin : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * v) * (ω * 1)) v :=
        (Real.hasDerivAt_sin (ω * v)).comp v ((hasDerivAt_id' v).const_mul ω)
      have hdcos : HasDerivAt (fun x : ℝ ↦ Real.cos (ω * x)) (-Real.sin (ω * v) * (ω * 1)) v :=
        (Real.hasDerivAt_cos (ω * v)).comp v ((hasDerivAt_id' v).const_mul ω)
      have ht1 : HasDerivAt (fun x : ℝ ↦ P x * Real.sin (ω * x) / ω)
          ((P₁ v * Real.sin (ω * v) + P v * (Real.cos (ω * v) * (ω * 1))) / ω) v :=
        (hdP.mul hdsin).div_const ω
      have ht2 : HasDerivAt (fun x : ℝ ↦ P₁ x * Real.cos (ω * x) / ω ^ 2)
          ((P₂ v * Real.cos (ω * v) + P₁ v * (-Real.sin (ω * v) * (ω * 1))) / ω ^ 2) v :=
        (hdP₁.mul hdcos).div_const (ω ^ 2)
      have ht3 : HasDerivAt (fun x : ℝ ↦ P₂ x * Real.sin (ω * x) / ω ^ 3)
          ((P₃ * Real.sin (ω * v) + P₂ v * (Real.cos (ω * v) * (ω * 1))) / ω ^ 3) v :=
        (hdP₂.mul hdsin).div_const (ω ^ 3)
      have ht4 : HasDerivAt (fun x : ℝ ↦ P₃ * Real.cos (ω * x) / ω ^ 4)
          ((P₃ * (-Real.sin (ω * v) * (ω * 1))) / ω ^ 4) v :=
        (hdcos.const_mul P₃).div_const (ω ^ 4)
      convert ((ht1.add ht2).sub ht3).sub ht4 using 1; field_simp [hω]; ring
    rw [hF1, hF2]
    have hLHS : 2 * (Real.sin (ω * (N / 2)) / ω + (F (L / 2) - F (N / 2))) =
        -(48 / ((L - N) ^ 2 * ω ^ 3)) * (Real.sin (ω * (L / 2)) + Real.sin (ω * (N / 2))) +
          (192 / ((L - N) ^ 3 * ω ^ 4)) * (Real.cos (ω * (N / 2)) - Real.cos (ω * (L / 2))) := by
      dsimp only [F, P, P₁, P₂, P₃]; field_simp [hLN.ne', hω]; ring
    rw [hLHS, Real.sin_add_sin, Real.cos_sub_cos,
      show (ω * (L / 2) + ω * (N / 2)) / 2 = ((L + N) / 2) * Real.pi * t by dsimp only [ω]; ring,
      show (ω * (L / 2) - ω * (N / 2)) / 2 = ((L - N) / 2) * Real.pi * t by dsimp only [ω]; ring,
      show (ω * (N / 2) + ω * (L / 2)) / 2 = ((L + N) / 2) * Real.pi * t by dsimp only [ω]; ring,
      show (ω * (N / 2) - ω * (L / 2)) / 2 = -(((L - N) / 2) * Real.pi * t) by dsimp only [ω]; ring,
      Real.sin_neg, cubTimeWindow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht,
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) ht),
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) ht)]
    dsimp only [ω]; field_simp [hLN.ne', Real.pi_ne_zero, ht]; ring

/-- Truncation error bound and uniform convergence on `[-1, 1]` for the cubic Hermite frequency
window (`Theorem Thm:err_est_psi3`). -/
theorem cubFreqWindow_truncation_error {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandlimitedHalfN N f) (hsum : Summable (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖)) :
    (∀ T : ℕ, L < (T : ℝ) → ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖f t - freqRegPartialSum L T (cubTimeWindow N L) f t‖ ≤
        Real.sqrt (2 * L / 5) * (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) *
          ((T : ℝ) - L) ^ (-(5 : ℝ) / 2) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) ∧
      Tendsto (fun T : ℕ ↦ sSup ((fun t : ℝ ↦
        ‖f t - freqRegPartialSum L T (cubTimeWindow N L) f t‖) '' Icc (-1) 1)) atTop (𝓝 0) := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  have hLN : 0 < L - N := sub_pos.mpr hNL
  have hrep : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      f ((k : ℝ) / L) * (((1 / L) * cubTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)) (f t) := by
    intro t
    convert (freqWindow_series_representation hN hlam hL hf_cont hf hsum
      (isFreqWindow_cub hNL)).1 t using 1
    ext k; rw [← cubFreqWindow_eq_freqWindow N L, invFourierWindow_cubFreqWindow hN hNL]
  have hdecay : ∀ x : ℝ, x ≠ 0 → |(1 / L) * cubTimeWindow N L x| ≤
      (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) / (L ^ 3 * |x| ^ 3) := by
    intro x hx; have habs_x : 0 < |x| := abs_pos.mpr hx
    rw [cubTimeWindow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / L), abs_of_pos (by positivity : 0 < (L + N) / 2),
      Real.sinc_of_ne_zero (by positivity), abs_div, abs_div, abs_mul (12 : ℝ),
      abs_of_pos (by positivity : 0 < (12 : ℝ)),
      abs_of_pos (by positivity : 0 < Real.pi ^ 2 * x ^ 2 * (L - N) ^ 2)]
    have hs1 : |Real.sin (((L + N) / 2) * Real.pi * x)| / |((L + N) / 2) * Real.pi * x| ≤
        1 / (((L + N) / 2) * Real.pi * |x|) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (L + N) / 2), abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    have hs2 : |Real.sinc (((L - N) / 2) * Real.pi * x) -
        Real.cos (((L - N) / 2) * Real.pi * x)| ≤ 2 := by
      calc |Real.sinc (((L - N) / 2) * Real.pi * x) - Real.cos (((L - N) / 2) * Real.pi * x)|
          ≤ |Real.sinc (((L - N) / 2) * Real.pi * x)| +
              |Real.cos (((L - N) / 2) * Real.pi * x)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sinc_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    calc (1 / L) * (((L + N) / 2) *
          (|Real.sin (((L + N) / 2) * Real.pi * x)| / |((L + N) / 2) * Real.pi * x|) *
          (12 * |Real.sinc (((L - N) / 2) * Real.pi * x) -
            Real.cos (((L - N) / 2) * Real.pi * x)| /
            (Real.pi ^ 2 * x ^ 2 * (L - N) ^ 2)))
        ≤ (1 / L) * (((L + N) / 2) * (1 / (((L + N) / 2) * Real.pi * |x|)) *
            (12 * 2 / (Real.pi ^ 2 * x ^ 2 * (L - N) ^ 2))) := by gcongr
      _ = (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) / (L ^ 3 * |x| ^ 3) := by
          rw [hL, show x ^ 2 = |x| ^ 2 by rw [sq_abs]]
          field_simp [hN.ne', hlam.ne', (by linarith : 1 + lam ≠ 0),
            (by linarith : 2 + lam ≠ 0), Real.pi_ne_zero, hx]; ring
  have hmain := freqReg_truncation_error_of_decay (by norm_num : 2 ≤ 3) hL_pos hNL
    (by positivity) hdecay hf_cont hf hrep
  convert hmain using 4; norm_num

/-! ### 2. Raised-Cosine Frequency Window (`Example Ex:coswindow`) -/

/-- The raised-cosine transition profile is admissible on `[N / 2, L / 2]` whenever `N < L`. -/
theorem isFreqWindow_cos {N L : ℝ} (hNL : N < L) :
    IsFreqWindow N L
      (fun v : ℝ ↦ 1 / 2 + (1 / 2) * Real.cos ((2 * v - N) / (L - N) * Real.pi)) := by
  rw [isFreqWindow_iff]
  have hLN : 0 < L - N := sub_pos.mpr hNL
  refine ⟨by fun_prop, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · dsimp only
    have hθ₁ : 0 ≤ (2 * x - N) / (L - N) * Real.pi :=
      mul_nonneg (div_nonneg (by linarith [hx.1]) hLN.le) Real.pi_pos.le
    have hθ₂ : (2 * y - N) / (L - N) * Real.pi ≤ Real.pi :=
      mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hLN).mpr (by linarith [hy.2]))
    have hθ_le : (2 * x - N) / (L - N) * Real.pi ≤ (2 * y - N) / (L - N) * Real.pi :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hLN.le) Real.pi_pos.le
    have hcos : Real.cos ((2 * y - N) / (L - N) * Real.pi) ≤
        Real.cos ((2 * x - N) / (L - N) * Real.pi) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hθ₁, hθ_le.trans hθ₂⟩ ⟨hθ₁.trans hθ_le, hθ₂⟩ hθ_le
    linarith
  · rw [show (2 * (N / 2) - N) / (L - N) * Real.pi = 0 by ring, Real.cos_zero]; ring
  · rw [show (2 * (L / 2) - N) / (L - N) * Real.pi = Real.pi by field_simp [hLN.ne'],
      Real.cos_pi]; ring

/-- `cosFreqWindow N L` coincides with `freqWindow N L` for the raised-cosine profile. -/
theorem cosFreqWindow_eq_freqWindow (N L : ℝ) :
    cosFreqWindow N L = freqWindow N L
      (fun v : ℝ ↦ 1 / 2 + (1 / 2) * Real.cos ((2 * v - N) / (L - N) * Real.pi)) := by
  ext v; simp [cosFreqWindow_apply, freqWindow_apply]

private lemma cosTimeWindow_even (N L : ℝ) : Function.Even (cosTimeWindow N L) := by
  intro t; simp only [cosTimeWindow_apply, abs_neg, neg_sq, mul_neg, Real.sinc_neg, Real.cos_neg]

private lemma invFourierWindow_cosFreqWindow_nonneg {N L : ℝ} (hN : 0 < N) (hNL : N < L)
    {t : ℝ} (ht0 : 0 ≤ t) :
    invFourierWindow L (cosFreqWindow N L) t = cosTimeWindow N L t := by
  have hL : 0 < L := by linarith
  have hLN : 0 < L - N := sub_pos.mpr hNL
  have hNL_sum : 0 < N + L := by linarith
  rw [cosFreqWindow_eq_freqWindow, invFourierWindow_freqWindow_eq hN hNL (isFreqWindow_cos hNL)]
  set α := 2 * Real.pi / (L - N)
  set β := -N * Real.pi / (L - N)
  have hα : α ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hLN.ne'
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  by_cases ht : t = 0
  · subst ht
    have hne : |0| ≠ 1 / (L - N) := by rw [abs_zero]; exact ne_of_lt (one_div_pos.mpr hLN)
    simp only [mul_zero, Real.cos_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, cosTimeWindow_apply, hne, ite_false, Real.sinc_zero]
    have hsplit : ∫ v in (N / 2)..(L / 2),
        (1 / 2 + (1 / 2) * Real.cos ((2 * v - N) / (L - N) * Real.pi)) =
        (∫ _ in (N / 2)..(L / 2), (1 / 2 : ℝ)) +
          (1 / 2) * ∫ v in (N / 2)..(L / 2), Real.cos (α * v + β) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_; dsimp only [α, β]; ring_nf
    rw [hsplit, intervalIntegral.integral_const, smul_eq_mul, integral_cos_lin,
      ite_eq_right_iff.mpr fun h ↦ absurd h hα,
      show α * (L / 2) + β = Real.pi by dsimp only [α, β]; field_simp [hLN.ne']; ring,
      show α * (N / 2) + β = 0 by dsimp only [α, β]; ring, Real.sin_pi, Real.sin_zero]; ring
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    set ω := 2 * Real.pi * t
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    have hω_pos : 0 < ω := by dsimp only [ω]; positivity
    have hαω_pos : 0 < α + ω := by linarith
    have hF1 : ∫ v in (0 : ℝ)..(N / 2), Real.cos (2 * Real.pi * v * t) =
        Real.sin (ω * (N / 2)) / ω := by
      rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦ Real.cos (ω * v + 0))
            (fun v _ ↦ by congr 1; dsimp only [ω]; ring),
          integral_cos_lin, ite_eq_right_iff.mpr fun h ↦ absurd h hω]; simp
    have hF2 : ∫ v in (N / 2)..(L / 2),
        (1 / 2 + (1 / 2) * Real.cos ((2 * v - N) / (L - N) * Real.pi)) *
          Real.cos (2 * Real.pi * v * t) =
        (1 / 2) * (∫ v in (N / 2)..(L / 2), Real.cos (ω * v + 0)) +
          ((1 / 4) * (∫ v in (N / 2)..(L / 2), Real.cos ((α + ω) * v + β)) +
            (1 / 4) * (∫ v in (N / 2)..(L / 2), Real.cos ((α - ω) * v + β))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have harg : (2 * v - N) / (L - N) * Real.pi = α * v + β := by dsimp only [α, β]; ring
      have hprod := Real.two_mul_cos_mul_cos (α * v + β) (ω * v)
      rw [harg, show 2 * Real.pi * v * t = ω * v by dsimp only [ω]; ring, add_zero,
        show (α + ω) * v + β = α * v + β + ω * v by ring,
        show (α - ω) * v + β = α * v + β - ω * v by ring]; linarith
    rw [hF1, hF2, integral_cos_lin, integral_cos_lin, integral_cos_lin,
      ite_eq_right_iff.mpr fun h ↦ absurd h hω, ite_eq_right_iff.mpr fun h ↦ absurd h hαω_pos.ne']
    by_cases ht1 : t = 1 / (L - N)
    · have habs_t : |t| = 1 / (L - N) := by rw [abs_of_pos ht_pos, ht1]
      have hω_eq_α : ω = α := by dsimp only [ω, α]; rw [ht1]; ring
      have hα_sub_ω : α - ω = 0 := sub_eq_zero.mpr hω_eq_α.symm
      rw [hα_sub_ω, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        cosTimeWindow_apply, habs_t, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        hω_eq_α, add_zero, add_zero,
        show α * (L / 2) = Real.pi + N * Real.pi / (L - N) by
          dsimp only [α]; field_simp [hLN.ne']; ring,
        show α * (N / 2) = N * Real.pi / (L - N) by dsimp only [α]; ring,
        show (α + α) * (L / 2) + β = Real.pi + (Real.pi + N * Real.pi / (L - N)) by
          dsimp only [α, β]; field_simp [hLN.ne']; ring,
        show (α + α) * (N / 2) + β = N * Real.pi / (L - N) by dsimp only [α, β]; ring,
        show β = -(N * Real.pi / (L - N)) by dsimp only [β]; ring,
        Real.sin_add, Real.sin_add, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.cos_neg]; ring
    · have habs_t : |t| ≠ 1 / (L - N) := by rwa [abs_of_pos ht_pos]
      have hα_sub_ω : α - ω ≠ 0 := by
        intro h0; apply ht1; have h1 : 2 * Real.pi / (L - N) = 2 * Real.pi * t := sub_eq_zero.mp h0
        field_simp [hLN.ne', Real.pi_ne_zero] at h1 ⊢; linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα_sub_ω,
        cosTimeWindow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h habs_t,
        show (α + ω) * (L / 2) + β = Real.pi + ω * (L / 2) by
          dsimp only [α, β]; field_simp [hLN.ne']; ring,
        show (α + ω) * (N / 2) + β = ω * (N / 2) by dsimp only [α, β]; ring,
        show (α - ω) * (L / 2) + β = Real.pi - ω * (L / 2) by
          dsimp only [α, β]; field_simp [hLN.ne']; ring,
        show (α - ω) * (N / 2) + β = -(ω * (N / 2)) by dsimp only [α, β]; ring,
        add_zero, add_zero, Real.sin_add, Real.sin_sub, Real.sin_pi, Real.cos_pi, Real.sin_neg]
      simp only [zero_mul, zero_add, neg_one_mul, zero_sub, neg_neg]
      have hcomb : 2 * (Real.sin (ω * (N / 2)) / ω +
            ((1 / 2) * ((Real.sin (ω * (L / 2)) - Real.sin (ω * (N / 2))) / ω) +
              ((1 / 4) * ((-Real.sin (ω * (L / 2)) - Real.sin (ω * (N / 2))) / (α + ω)) +
                (1 / 4) * ((Real.sin (ω * (L / 2)) - -Real.sin (ω * (N / 2))) / (α - ω))))) =
          (Real.sin (ω * (L / 2)) + Real.sin (ω * (N / 2))) *
            (α ^ 2 / (ω * (α + ω) * (α - ω))) := by
        field_simp [hω, hαω_pos.ne', hα_sub_ω]; ring
      rw [hcomb, Real.sin_add_sin,
        show (ω * (L / 2) + ω * (N / 2)) / 2 = ((L + N) / 2) * Real.pi * t by dsimp only [ω]; ring,
        show (ω * (L / 2) - ω * (N / 2)) / 2 = ((L - N) / 2) * Real.pi * t by dsimp only [ω]; ring,
        Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) ht)]
      have hden : 1 - t ^ 2 * (L - N) ^ 2 ≠ 0 := by
        intro h0; apply ht1
        have hsq : (t * (L - N)) ^ 2 = 1 ^ 2 := by nlinarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · exact eq_one_div_of_mul_eq_one_left hpos
        · exfalso; nlinarith
      have hden1 : 1 - t * L + t * N ≠ 0 := by
        intro h0; apply hden; linear_combination (1 + t * L - t * N) * h0
      dsimp only [α, ω]; field_simp [hLN.ne', Real.pi_ne_zero, ht, hden]
      generalize Real.sin ((L + N) * Real.pi * t / 2) = s
      generalize Real.cos (Real.pi * t * (L - N) / 2) = c
      have hfac : (1 - t ^ 2 * (L - N) ^ 2) * (1 - t * L + t * N)⁻¹ = 1 + t * L - t * N := by
        rw [show 1 - t ^ 2 * (L - N) ^ 2 = (1 + t * L - t * N) * (1 - t * L + t * N) by ring,
          mul_inv_cancel_right₀ hden1]
      linear_combination s * c * hfac

/-- Inverse Fourier transform of `cosFreqWindow N L`. -/
theorem invFourierWindow_cosFreqWindow {N L : ℝ} (hN : 0 < N) (hNL : N < L) (t : ℝ) :
    invFourierWindow L (cosFreqWindow N L) t = cosTimeWindow N L t := by
  rcases le_or_gt 0 t with ht | ht
  · exact invFourierWindow_cosFreqWindow_nonneg hN hNL ht
  · rw [← neg_neg t, invFourierWindow_even L (cosFreqWindow N L) (-t),
      cosTimeWindow_even N L (-t)]
    exact invFourierWindow_cosFreqWindow_nonneg hN hNL (by linarith)

private lemma tsum_rpow_tail_le_smooth {L : ℝ} {T m : ℕ} (hTL : L < (T : ℝ)) (hm : 2 ≤ m) :
    Summable (fun n : ℕ ↦ 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) ∧
      ((∑' n : ℕ, 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) ≤
        ((T : ℝ) - L) ^ (1 - 2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hint_fn : ∀ a b : ℝ, (T : ℝ) ≤ a → a ≤ b →
      IntervalIntegrable (fun u : ℝ ↦ (u - L) ^ (-(2 * (m : ℝ)))) volume a b := by
    intro a b ha hab; refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
    exact ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (by linarith [hu.1])
  have hstep : ∀ n : ℕ, 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m) ≤
      ∫ u in (n + T : ℝ)..(n + T + 1 : ℝ), (u - L) ^ (-(2 * (m : ℝ))) := by
    intro n; have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [show 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m) =
      ∫ _ in (n + T : ℝ)..(n + T + 1 : ℝ), (1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) by simp]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hint_fn _ _ (by linarith) (by linarith)) fun u hu ↦ ?_
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith), Nat.cast_mul, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (by linarith [hu.2]) (by linarith)
  have hpart : ∀ M : ℕ, (∑ n ∈ Finset.range M, 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) ≤
      ((T : ℝ) - L) ^ (1 - 2 * (m : ℝ)) / (2 * (m : ℝ) - 1) := by
    intro M; have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hadj : (∑ n ∈ Finset.range M,
          ∫ u in (n + T : ℝ)..(n + T + 1 : ℝ), (u - L) ^ (-(2 * (m : ℝ)))) =
        ∫ u in (T : ℝ)..(T + M : ℝ), (u - L) ^ (-(2 * (m : ℝ))) := by
      have htele := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u : ℝ ↦ (u - L) ^ (-(2 * (m : ℝ)))) (a := fun n : ℕ ↦ (n + T : ℝ))
        (n := M) fun k _ ↦ by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          exact hint_fn (k + T : ℝ) ((k + 1 : ℕ) + T : ℝ) (by linarith) (by push_cast; linarith)
      convert htele using 1 <;> [refine Finset.sum_congr rfl fun n _ ↦ ?_; skip] <;>
        [push_cast; push_cast] <;> ring_nf
    let F : ℝ → ℝ := fun u ↦ (u - L) ^ (1 - 2 * (m : ℝ)) / (1 - 2 * (m : ℝ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (T : ℝ)) (b := (T : ℝ) + M)
      (f := F) (fun u hu ↦ by
        rw [uIcc_of_le (by linarith)] at hu
        convert (((hasDerivAt_id' u).sub_const L).rpow_const
          (p := 1 - 2 * (m : ℝ)) (Or.inl (by linarith [hu.1]))).div_const (1 - 2 * (m : ℝ)) using 1
        rw [show 1 - 2 * (m : ℝ) - 1 = -(2 * (m : ℝ)) by ring, one_mul,
          mul_div_cancel_left₀ _ (by linarith)])
      (hint_fn _ _ le_rfl (by linarith))
    have hbound_ftc : F (T + M : ℝ) - F (T : ℝ) ≤
        ((T : ℝ) - L) ^ (1 - 2 * (m : ℝ)) / (2 * (m : ℝ) - 1) := by
      dsimp only [F]
      rw [show 1 - 2 * (m : ℝ) = -(2 * (m : ℝ) - 1) by ring, div_neg, div_neg, neg_sub_neg]
      linarith [div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ (T + M : ℝ) - L)
        (-(2 * (m : ℝ) - 1))) hm_pos.le]
    linarith [Finset.sum_le_sum (s := Finset.range M) fun n _ ↦ hstep n, hadj, hftc, hbound_ftc]
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m) := fun n ↦ by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : 0 < (n : ℝ) + (T : ℝ) + 1 - L := by linarith
    positivity
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

private lemma discrete_cauchy_schwarz_smooth {ι : Type*} (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (hu2 : Summable (fun i ↦ u i ^ 2)) (hv2 : Summable (fun i ↦ v i ^ 2)) :
    Summable (fun i ↦ u i * v i) ∧
      (∑' i : ι, u i * v i) ≤ Real.sqrt (∑' i : ι, u i ^ 2) * Real.sqrt (∑' i : ι, v i ^ 2) := by
  have hfin : ∀ s : Finset ι,
      (∑ i ∈ s, u i * v i) ≤ Real.sqrt (∑' i : ι, u i ^ 2) * Real.sqrt (∑' i : ι, v i ^ 2) := by
    intro s; rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans <|
      mul_le_mul (hu2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (hv2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨summable_of_sum_le (fun i ↦ mul_nonneg (hu i) (hv i)) hfin,
    Real.tsum_le_of_sum_le (fun i ↦ mul_nonneg (hu i) (hv i)) hfin⟩

private lemma fourierCoeffOn_fourierTransform_neg_smooth {N L : ℝ} (hL : 0 < L) (hNL : N < L)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) (k : ℤ) :
    let hab : -L / 2 < L / 2 := by linarith
    let F := (isBandlimitedHalfN_iff.mp hf).memLp_two.toLp f
    fourierCoeffOn hab (Lp.fourierTransformₗᵢ ℝ ℂ F : ℝ → ℂ) (-k) =
      ((1 / L : ℝ) : ℂ) * f ((k : ℝ) / L) := by
  intro hab F; have hpw := (isBandlimitedHalfN_iff.mp hf).lp_isPaleyWiener
  have hlen : L / 2 - -L / 2 = L := by ring
  rw [fourierCoeffOn_eq_integral, Complex.real_smul, one_div]
  have h_eq_pw : ∫ v in (-L / 2)..(L / 2),
      _root_.fourier (- -k) (v : AddCircle (L / 2 - -L / 2)) •
        (Lp.fourierTransformₗᵢ ℝ ℂ F : ℝ → ℂ) v =
      Lp.paleyWienerExt (N / 2) F ((k : ℝ) / L) := by
    rw [intervalIntegral.integral_of_le hab.le, Lp.paleyWienerExt_apply,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc, ← neg_div]
    refine integral_congr_ae ?_
    filter_upwards [Lp.isPaleyWiener_iff.mp hpw] with v hv
    by_cases hvN : v ∈ Icc (-N / 2) (N / 2)
    · have hvL : v ∈ Ioc (-L / 2) (L / 2) := ⟨by linarith [hvN.1], by linarith [hvN.2]⟩
      rw [Set.indicator_of_mem hvL, Set.indicator_of_mem hvN, neg_neg, smul_eq_mul,
        _root_.fourier_coe_apply, mul_comm]; congr 2; rw [hlen]; push_cast; ring
    · have hgt : N / 2 < |v| := by
        rw [mem_Icc] at hvN; by_contra hle; push Not at hle
        have hmem := abs_le.mp hle; exact hvN ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [Set.indicator_of_notMem hvN]
      by_cases hvL : v ∈ Ioc (-L / 2) (L / 2)
      · rw [Set.indicator_of_mem hvL, smul_eq_mul, hv hgt, mul_zero]
      · rw [Set.indicator_of_notMem hvL]
  have hcast_div : (((k : ℝ) / L : ℝ) : ℂ) = (((k : ℝ) : ℂ) / (L : ℂ)) := by push_cast; rfl
  rw [h_eq_pw, ← hcast_div,
    ← (isBandlimitedHalfN_iff.mp hf).eq_paleyWienerExt_of_continuous hf_cont ((k : ℝ) / L), hlen]
  push_cast; ring

private lemma l2_norm_sq_eq_integral_smooth (F : Lp ℂ 2 volume) :
    ‖F‖ ^ 2 = ∫ x : ℝ, ‖(F : ℝ → ℂ) x‖ ^ 2 := by
  rw [← RCLike.ofReal_inj (K := ℂ)]
  have hre := inner_self_eq_norm_sq (𝕜 := ℂ) F; rw [L2.inner_def] at hre
  have hint_int : Integrable (fun x : ℝ ↦ ‖(F : ℝ → ℂ) x‖ ^ 2) volume := by
    simpa using (Lp.memLp F).integrable_norm_rpow (by norm_num) (by norm_num)
  have hint : ∫ x : ℝ, inner ℂ ((F : ℝ → ℂ) x) ((F : ℝ → ℂ) x) =
      ((∫ x : ℝ, ‖(F : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Complex.ofRealCLM_apply, RCLike.inner_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [← hre, hint]; rfl

private lemma oversampled_parseval_smooth {N L : ℝ} (hL : 0 < L) (hNL : N < L)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) :
    HasSum (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖ ^ 2) (L * ∫ s : ℝ, ‖f s‖ ^ 2) := by
  have hab : -L / 2 < L / 2 := by linarith
  have hlen : L / 2 - -L / 2 = L := by ring
  let F := (isBandlimitedHalfN_iff.mp hf).memLp_two.toLp f
  let FHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ F : ℝ → ℂ)
  have hsum_on := hasSum_sq_fourierCoeffOn hab
    ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ F)).restrict (Ioc (-L / 2) (L / 2)))
  rw [← (Equiv.neg ℤ).hasSum_iff] at hsum_on
  change HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hab FHat (-k)‖ ^ 2) _ at hsum_on
  have hterm : (fun k : ℤ ↦ ‖fourierCoeffOn hab FHat (-k)‖ ^ 2) =
      fun k : ℤ ↦ (1 / L) ^ 2 * ‖f ((k : ℝ) / L)‖ ^ 2 := by
    ext k; rw [fourierCoeffOn_fourierTransform_neg_smooth hL hNL hf_cont hf k, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / L), mul_pow]
  rw [hterm] at hsum_on
  have h_int_eq : ∫ v in (-L / 2)..(L / 2), ‖FHat v‖ ^ 2 = ∫ s : ℝ, ‖f s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
    have h1 : ∫ v : ℝ, (Ioc (-L / 2) (L / 2)).indicator (fun x ↦ ‖FHat x‖ ^ 2) v =
        ∫ v : ℝ, ‖FHat v‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.isPaleyWiener_iff.mp (isBandlimitedHalfN_iff.mp hf).lp_isPaleyWiener]
        with v hv
      by_cases hvL : v ∈ Ioc (-L / 2) (L / 2)
      · exact Set.indicator_of_mem hvL _
      · rw [Set.indicator_of_notMem hvL]
        have hgt : N / 2 < |v| := by
          by_contra hle; push Not at hle
          have hm := abs_le.mp hle; exact hvL ⟨by linarith [hm.1], by linarith [hm.2]⟩
        dsimp only [FHat]; rw [hv hgt, norm_zero, sq, mul_zero]
    rw [h1, ← l2_norm_sq_eq_integral_smooth, LinearIsometryEquiv.norm_map,
      l2_norm_sq_eq_integral_smooth]
    refine integral_congr_ae ?_
    filter_upwards [(isBandlimitedHalfN_iff.mp hf).memLp_two.coeFn_toLp] with s hs; rw [hs]
  rw [hlen, smul_eq_mul, h_int_eq] at hsum_on
  convert hsum_on.mul_left (L ^ 2) using 1 <;> [ext k; skip] <;> field_simp [hL.ne']

private lemma freqReg_truncation_error_of_tail_decay {N L C r : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hL : 0 < L) (hNL : N < L) (hC : 0 ≤ C) (hr : 0 ≤ r) {ψ : ℝ → ℝ}
    (hdecay : ∀ x : ℝ, r < |x| → |(1 / L) * ψ x| ≤ C / (L ^ m * |x| ^ m))
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f)
    (hrep : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      f ((k : ℝ) / L) * (((1 / L) * ψ (t - (k : ℝ) / L) : ℝ) : ℂ)) (f t)) :
    (∀ T : ℕ, L + L * r < (T : ℝ) → ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖f t - freqRegPartialSum L T ψ f t‖ ≤
        Real.sqrt (2 * L / (2 * (m : ℝ) - 1)) * C *
          ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2)) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) ∧
      Tendsto (fun T : ℕ ↦ sSup ((fun t : ℝ ↦ ‖f t - freqRegPartialSum L T ψ f t‖) '' Icc (-1) 1))
        atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hparseval := oversampled_parseval_smooth hL hNL hf_cont hf
  have hrate : ∀ (T : ℕ) (hTLr : L + L * r < (T : ℝ)) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      ‖f t - freqRegPartialSum L T ψ f t‖ ≤
        Real.sqrt (2 * L / (2 * (m : ℝ) - 1)) * C *
          ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2)) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by
    intro T hTLr t ht; have hTL : L < (T : ℝ) := by nlinarith
    let S := ↑((Finset.Icc (-(T : ℤ)) (T : ℤ) : Set ℤ)ᶜ)
    let a : ℤ → ℂ := fun k ↦ f ((k : ℝ) / L) * (((1 / L) * ψ (t - (k : ℝ) / L) : ℝ) : ℂ)
    have htail_nat : ∀ x : S, T + 1 ≤ x.1.natAbs := fun x ↦ by
      have hx_not := x.2; dsimp only [S] at hx_not
      rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc] at hx_not; omega
    have htail_k : ∀ x : S, (T + 1 : ℝ) ≤ (x.1.natAbs : ℝ) := fun x ↦ by exact_mod_cast htail_nat x
    have hgap : ∀ x : S, (x.1.natAbs : ℝ) - L ≤ L * |t - (x.1 : ℝ) / L| := fun x ↦ by
      have h1 : L * |t - (x.1 : ℝ) / L| = |L * t - (x.1 : ℝ)| := by
        conv_lhs => arg 1; rw [← abs_of_pos hL]
        rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hL.ne']
      have hLt_abs : |L * t| ≤ L := by rw [abs_mul, abs_of_pos hL]; nlinarith [abs_le.mpr ht]
      have hx_abs : |(x.1 : ℝ)| = (x.1.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [h1]
      calc (x.1.natAbs : ℝ) - L ≤ |(x.1 : ℝ)| - |L * t| := by linarith
        _ ≤ |(x.1 : ℝ) - L * t| := abs_sub_abs_le_abs_sub _ _
        _ = |L * t - (x.1 : ℝ)| := abs_sub_comm _ _
    let e : ℕ ⊕ ℕ ≃ S :=
      { toFun := fun z ↦ match z with
          | Sum.inl n => ⟨(n + T + 1 : ℤ), by
              dsimp only [S]; rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega⟩
          | Sum.inr n => ⟨-((n + T + 1 : ℤ)), by
              dsimp only [S]; rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega⟩
        invFun := fun x ↦ if 0 ≤ x.1 then Sum.inl (x.1 - (T + 1)).toNat
          else Sum.inr (-x.1 - (T + 1)).toNat
        left_inv := fun z ↦ by
          rcases z with n | n <;> simp only [] <;> split_ifs <;> congr 1 <;> omega
        right_inv := fun x ↦ by
          have hx_not := x.2; dsimp only [S] at hx_not
          rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc] at hx_not
          by_cases hx : 0 ≤ x.1 <;> simp only [hx, ↓reduceIte] <;> ext <;> dsimp only <;> omega }
    let g : ℕ → ℝ := fun n ↦ C ^ 2 * (1 / ((n + T + 1 : ℝ) - L) ^ (2 * m))
    have hv_le_g : ∀ x : S, |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2 ≤ g (x.1.natAbs - (T + 1)) := by
      intro x; have hpos_gap : 0 < (x.1.natAbs : ℝ) - L := by linarith [htail_k x, hTL]
      have hgt_r : r < |t - (x.1 : ℝ) / L| :=
        lt_of_mul_lt_mul_left (by linarith [htail_k x, hgap x] : L * r < L * |t - (x.1 : ℝ) / L|)
          hL.le
      have hd2 : |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ≤ C / ((x.1.natAbs : ℝ) - L) ^ m := by
        calc |(1 / L) * ψ (t - (x.1 : ℝ) / L)|
            ≤ C / (L ^ m * |t - (x.1 : ℝ) / L| ^ m) := hdecay _ hgt_r
          _ = C / (L * |t - (x.1 : ℝ) / L|) ^ m := by rw [mul_pow]
          _ ≤ C / ((x.1.natAbs : ℝ) - L) ^ m := by gcongr; exact hgap x
      dsimp only [g]
      rw [show ((x.1.natAbs - (T + 1) : ℕ) : ℝ) + T + 1 = (x.1.natAbs : ℝ) by
        rw [Nat.cast_sub (htail_nat x)]; push_cast; ring]
      calc |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2 ≤ (C / ((x.1.natAbs : ℝ) - L) ^ m) ^ 2 := by gcongr
        _ = C ^ 2 * (1 / ((x.1.natAbs : ℝ) - L) ^ (2 * m)) := by
            rw [div_pow, ← pow_mul, mul_comm m 2]; ring
    obtain ⟨hg_sum_base, hg_tsum_base⟩ := tsum_rpow_tail_le_smooth hTL hm
    have hg_sum : Summable g := hg_sum_base.mul_left (C ^ 2)
    have hsum_pair : Summable (Sum.elim g g) := by
      have h1 : Summable (Sum.elim g (0 : ℕ → ℝ)) :=
        ⟨_, (Sum.inl_injective.hasSum_iff fun z hz ↦ match z with
          | Sum.inl n => absurd ⟨n, rfl⟩ hz | Sum.inr _ => rfl).mp hg_sum.hasSum⟩
      have h2 : Summable (Sum.elim (0 : ℕ → ℝ) g) :=
        ⟨_, (Sum.inr_injective.hasSum_iff fun z hz ↦ match z with
          | Sum.inl _ => rfl | Sum.inr n => absurd ⟨n, rfl⟩ hz).mp hg_sum.hasSum⟩
      convert h1.add h2 using 1; ext (n | n) <;> simp
    have hcomp_eq : (fun z : ℕ ⊕ ℕ ↦ g ((e z).1.natAbs - (T + 1))) = Sum.elim g g := by
      ext z; rcases z with n | n <;> simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] <;>
        congr 1 <;> omega
    have hS_g_sum : Summable (fun x : S ↦ g (x.1.natAbs - (T + 1))) :=
      (e.summable_iff (f := fun x : S ↦ g (x.1.natAbs - (T + 1)))).mp
        (hsum_pair.congr fun z ↦ congr_fun hcomp_eq.symm z)
    have hS_g_tsum : (∑' x : S, g (x.1.natAbs - (T + 1))) = 2 * ∑' n : ℕ, g n := by
      rw [← e.tsum_eq (fun x : S ↦ g (x.1.natAbs - (T + 1))), hcomp_eq,
        _root_.Summable.tsum_sum (f := Sum.elim g g) hg_sum hg_sum]
      simp only [Sum.elim_inl, Sum.elim_inr, two_mul]
    have hv_sum : Summable (fun x : S ↦ |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2) :=
      hS_g_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hv_le_g
    have hv_tsum : (∑' x : S, |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2) ≤
        2 * (C ^ 2 * (((T : ℝ) - L) ^ (1 - 2 * (m : ℝ)) / (2 * (m : ℝ) - 1))) := by
      calc ∑' x : S, |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2
          ≤ ∑' x : S, g (x.1.natAbs - (T + 1)) := Summable.tsum_le_tsum hv_le_g hv_sum hS_g_sum
        _ = 2 * (C ^ 2 * ∑' n : ℕ, 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) := by
            rw [hS_g_tsum, tsum_mul_left]
        _ ≤ 2 * (C ^ 2 * (((T : ℝ) - L) ^ (1 - 2 * (m : ℝ)) / (2 * (m : ℝ) - 1))) := by gcongr
    have hu_sum : Summable (fun x : S ↦ ‖f ((x.1 : ℝ) / L)‖ ^ 2) := hparseval.summable.subtype _
    have hu_tsum : (∑' x : S, ‖f ((x.1 : ℝ) / L)‖ ^ 2) ≤ L * ∫ s : ℝ, ‖f s‖ ^ 2 := by
      calc ∑' x : S, ‖f ((x.1 : ℝ) / L)‖ ^ 2
          ≤ ∑' k : ℤ, ‖f ((k : ℝ) / L)‖ ^ 2 :=
            hu_sum.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
              (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hparseval.summable
        _ = L * ∫ s : ℝ, ‖f s‖ ^ 2 := hparseval.tsum_eq
    obtain ⟨hcs_sum, hcs_tsum⟩ := discrete_cauchy_schwarz_smooth
      (fun x : S ↦ ‖f ((x.1 : ℝ) / L)‖) (fun x : S ↦ |(1 / L) * ψ (t - (x.1 : ℝ) / L)|)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ abs_nonneg _) hu_sum hv_sum
    have ha_sub_norm : Summable (fun x : S ↦ ‖a x.1‖) := by
      convert hcs_sum using 1; ext x; dsimp only [a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha_sum : Summable a := by
      rw [← summable_subtype_and_compl (s := Finset.Icc (-(T : ℤ)) (T : ℤ))]
      exact ⟨(Finset.finite_toSet _).summable a, Summable.of_norm ha_sub_norm⟩
    rw [← (hrep t).tsum_eq, freqRegPartialSum_apply]
    change ‖(∑' k : ℤ, a k) - ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), a k‖ ≤ _
    rw [show (∑' k : ℤ, a k) - ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), a k = ∑' x : S, a x.1 by
      rw [← ha_sum.sum_add_tsum_compl (s := Finset.Icc (-(T : ℤ)) (T : ℤ))]; ring]
    have hsqrt_v : Real.sqrt (∑' x : S, |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2) ≤
        Real.sqrt (2 / (2 * (m : ℝ) - 1)) * C * ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2)) := by
      calc Real.sqrt (∑' x : S, |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2)
          ≤ Real.sqrt ((2 / (2 * (m : ℝ) - 1)) * C ^ 2 * ((T : ℝ) - L) ^ (1 - 2 * (m : ℝ))) :=
            Real.sqrt_le_sqrt (hv_tsum.trans_eq (by ring))
        _ = Real.sqrt (2 / (2 * (m : ℝ) - 1)) * C * ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hC,
              Real.sqrt_eq_rpow (((T : ℝ) - L) ^ (1 - 2 * (m : ℝ))), ← Real.rpow_mul (by linarith)]
            congr 2; ring
    have hsqrt_u : Real.sqrt (∑' x : S, ‖f ((x.1 : ℝ) / L)‖ ^ 2) ≤
        Real.sqrt L * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) :=
      (Real.sqrt_le_sqrt hu_tsum).trans_eq (Real.sqrt_mul hL.le _)
    calc ‖∑' x : S, a x.1‖ ≤ ∑' x : S, ‖a x.1‖ := norm_tsum_le_tsum_norm ha_sub_norm
      _ = ∑' x : S, ‖f ((x.1 : ℝ) / L)‖ * |(1 / L) * ψ (t - (x.1 : ℝ) / L)| := by
          congr 1; ext x; dsimp only [a]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑' x : S, ‖f ((x.1 : ℝ) / L)‖ ^ 2) *
            Real.sqrt (∑' x : S, |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2) := hcs_tsum
      _ ≤ (Real.sqrt L * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) * (Real.sqrt (2 / (2 * (m : ℝ) - 1)) *
            C * ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2))) :=
          mul_le_mul hsqrt_u hsqrt_v (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt (2 * L / (2 * (m : ℝ) - 1)) * C *
            ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2)) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by
          rw [← show Real.sqrt L * Real.sqrt (2 / (2 * (m : ℝ) - 1)) =
            Real.sqrt (2 * L / (2 * (m : ℝ) - 1)) by rw [← Real.sqrt_mul hL.le]; congr 1; ring]
          ring
  refine ⟨hrate, ?_⟩
  let K : ℝ := Real.sqrt (2 * L / (2 * (m : ℝ) - 1)) * C * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)
  have hK_nonneg : 0 ≤ K := by positivity
  have hlim_rpow : Tendsto (fun T : ℕ ↦ K * ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2)))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun T : ℕ ↦ (T : ℝ) - L) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < (2 * (m : ℝ) - 1) / 2)).comp
      hsub).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rpow
    (Filter.Eventually.of_forall fun T ↦
      Real.sSup_nonneg <| by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop ⌈L + L * r⌉₊] with T hT
  have hTLr : L + L * r < (T : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hT)
  refine csSup_le ⟨‖f 0 - freqRegPartialSum L T ψ f 0‖, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; exact (hrate T hTLr t ht).trans_eq (by dsimp only [K]; ring)

/-- Truncation error bound and uniform convergence on `[-1, 1]` for the raised-cosine frequency
window (`Example Ex:coswindow`). -/
theorem cosFreqWindow_truncation_error {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandlimitedHalfN N f) (hsum : Summable (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖)) :
    (∀ T : ℕ, L < (T : ℝ) → ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖f t - freqRegPartialSum L T (cosTimeWindow N L) f t‖ ≤
        Real.sqrt (2 * L / 5) * (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) *
          ((T : ℝ) - L) ^ (-(5 : ℝ) / 2) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) ∧
      Tendsto (fun T : ℕ ↦ sSup ((fun t : ℝ ↦
        ‖f t - freqRegPartialSum L T (cosTimeWindow N L) f t‖) '' Icc (-1) 1)) atTop (𝓝 0) := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  have hLN : 0 < L - N := sub_pos.mpr hNL
  have hrep : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      f ((k : ℝ) / L) * (((1 / L) * cosTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)) (f t) := by
    intro t
    convert (freqWindow_series_representation hN hlam hL hf_cont hf hsum
      (isFreqWindow_cos hNL)).1 t using 1
    ext k; rw [← cosFreqWindow_eq_freqWindow N L, invFourierWindow_cosFreqWindow hN hNL]
  have hdecay : ∀ x : ℝ, x ≠ 0 → |(1 / L) * cosTimeWindow N L x| ≤
      (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) / (L ^ 3 * |x| ^ 3) := by
    intro x hx; have habs_x : 0 < |x| := abs_pos.mpr hx
    set u : ℝ := (L - N) * |x|
    have hu_pos : 0 < u := mul_pos hLN habs_x
    have hpi_lt32 : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
    have hpi2_le : Real.pi ^ 2 ≤ 10.24 := by nlinarith [Real.pi_pos]
    have hpi3_le : Real.pi ^ 3 ≤ 33 := by nlinarith [Real.pi_pos, hpi2_le]
    have hpi_const : 4 / (3 * Real.pi) ≤ 24 / Real.pi ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, hpi2_le]
    have htwo_thirds : 2 / 3 ≤ 24 / Real.pi ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hquarter : 1 / 4 ≤ 24 / Real.pi ^ 3 := by linarith
    have hcoeff_eq : (24 / Real.pi ^ 3) / (L * (L - N) ^ 2 * |x| ^ 3) =
        (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) / (L ^ 3 * |x| ^ 3) := by
      rw [hL]
      field_simp [hN.ne', hlam.ne', (by linarith : 1 + lam ≠ 0), Real.pi_ne_zero, habs_x.ne']
      ring
    by_cases hu2 : 2 < u
    · have hx_ne1 : |x| ≠ 1 / (L - N) := by
        intro h1; apply hu2.not_ge; dsimp only [u]; rw [h1, mul_one_div_cancel hLN.ne']; norm_num
      have hsq_gt4 : 4 < x ^ 2 * (L - N) ^ 2 := by
        have : 2 ^ 2 < u ^ 2 := by nlinarith
        dsimp only [u] at this; rw [mul_pow, sq_abs] at this; linarith
      have hden_ge : (3 / 4) * (L - N) ^ 2 * |x| ^ 2 ≤ |1 - x ^ 2 * (L - N) ^ 2| := by
        rw [abs_of_neg (by linarith : 1 - x ^ 2 * (L - N) ^ 2 < 0), sq_abs]; linarith
      rw [cosTimeWindow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne1, abs_mul, abs_mul,
        abs_mul, abs_of_pos (by positivity : 0 < 1 / L),
        abs_of_pos (by positivity : 0 < (L + N) / 2),
        Real.sinc_of_ne_zero (by positivity), abs_div, abs_div]
      have hs1 : |Real.sin (((L + N) / 2) * Real.pi * x)| / |((L + N) / 2) * Real.pi * x| ≤
          1 / (((L + N) / 2) * Real.pi * |x|) := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (L + N) / 2), abs_of_pos Real.pi_pos]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      have hs2 : |Real.cos (((L - N) / 2) * Real.pi * x)| / |1 - x ^ 2 * (L - N) ^ 2| ≤
          1 / ((3 / 4) * (L - N) ^ 2 * |x| ^ 2) :=
        div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity) hden_ge
      calc (1 / L) * (((L + N) / 2) *
            (|Real.sin (((L + N) / 2) * Real.pi * x)| / |((L + N) / 2) * Real.pi * x|) *
            (|Real.cos (((L - N) / 2) * Real.pi * x)| / |1 - x ^ 2 * (L - N) ^ 2|))
          ≤ (1 / L) * (((L + N) / 2) * (1 / (((L + N) / 2) * Real.pi * |x|)) *
              (1 / ((3 / 4) * (L - N) ^ 2 * |x| ^ 2))) := by gcongr
        _ = (4 / (3 * Real.pi)) / (L * (L - N) ^ 2 * |x| ^ 3) := by
            field_simp [hL_pos.ne', (by linarith : L + N ≠ 0), hLN.ne', Real.pi_ne_zero, habs_x.ne']
        _ ≤ (24 / Real.pi ^ 3) / (L * (L - N) ^ 2 * |x| ^ 3) := by gcongr
        _ = _ := hcoeff_eq
    · push Not at hu2
      by_cases hu1 : u = 1
      · have hx1 : |x| = 1 / (L - N) := by
          dsimp only [u] at hu1; field_simp [hLN.ne'] at hu1 ⊢; linarith
        rw [cosTimeWindow_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < 1 / L), abs_of_pos (by positivity : 0 < (L - N) / 4)]
        calc (1 / L) * (((L - N) / 4) * |Real.cos (N * Real.pi / (L - N))|)
            ≤ (1 / L) * (((L - N) / 4) * 1) := by gcongr; exact Real.abs_cos_le_one _
          _ = (1 / 4) / (L * (L - N) ^ 2 * |x| ^ 3) := by
              rw [hx1]; field_simp [hL_pos.ne', hLN.ne']
          _ ≤ (24 / Real.pi ^ 3) / (L * (L - N) ^ 2 * |x| ^ 3) := by gcongr
          _ = _ := hcoeff_eq
      · have hx_ne1 : |x| ≠ 1 / (L - N) := by
          intro h1; apply hu1; dsimp only [u]; rw [h1, mul_one_div_cancel hLN.ne']
        have hcos_ratio :
            |Real.cos (((L - N) / 2) * Real.pi * x)| / |1 - x ^ 2 * (L - N) ^ 2| ≤
              (Real.pi / 2) / (1 + u) := by
          have habs_cos : |Real.cos (((L - N) / 2) * Real.pi * x)| =
              |Real.sin (Real.pi / 2 - Real.pi / 2 * u)| := by
            have hceven : Real.cos (((L - N) / 2) * Real.pi * x) =
                Real.cos (Real.pi / 2 * u) := by
              rcases le_total 0 x with hx0 | hx0
              · dsimp only [u]; rw [abs_of_nonneg hx0]; congr 1; ring
              · dsimp only [u]; rw [abs_of_nonpos hx0, ← Real.cos_neg]; congr 1; ring
            rw [hceven, ← Real.sin_pi_div_two_sub]
          have hsin_le : |Real.sin (Real.pi / 2 - Real.pi / 2 * u)| ≤
              (Real.pi / 2) * |1 - u| := by
            calc |Real.sin (Real.pi / 2 - Real.pi / 2 * u)|
                ≤ |Real.pi / 2 - Real.pi / 2 * u| := Real.abs_sin_le_abs
              _ = (Real.pi / 2) * |1 - u| := by
                  rw [show Real.pi / 2 - Real.pi / 2 * u = (Real.pi / 2) * (1 - u) by ring,
                    abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
          have hden_fac : |1 - x ^ 2 * (L - N) ^ 2| = |1 - u| * (1 + u) := by
            have h1 : 1 - x ^ 2 * (L - N) ^ 2 = (1 - u) * (1 + u) := by
              have hsq : x ^ 2 * (L - N) ^ 2 = u ^ 2 := by
                dsimp only [u]; rw [mul_pow, sq_abs]; ring
              rw [hsq]; ring
            rw [h1, abs_mul, abs_of_pos (by linarith : 0 < 1 + u)]
          rw [habs_cos, hden_fac]
          have h1u_pos : 0 < |1 - u| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hu1))
          calc |Real.sin (Real.pi / 2 - Real.pi / 2 * u)| / (|1 - u| * (1 + u))
              ≤ ((Real.pi / 2) * |1 - u|) / (|1 - u| * (1 + u)) :=
                div_le_div_of_nonneg_right hsin_le (by positivity)
            _ = (Real.pi / 2) / (1 + u) := by field_simp [h1u_pos.ne', (by linarith : 1 + u ≠ 0)]
        rw [cosTimeWindow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne1, abs_mul, abs_mul,
          abs_mul, abs_of_pos (by positivity : 0 < 1 / L),
          abs_of_pos (by positivity : 0 < (L + N) / 2),
          Real.sinc_of_ne_zero (by positivity), abs_div, abs_div]
        have hs1 : |Real.sin (((L + N) / 2) * Real.pi * x)| / |((L + N) / 2) * Real.pi * x| ≤
            1 / (((L + N) / 2) * Real.pi * |x|) := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (L + N) / 2),
            abs_of_pos Real.pi_pos]
          exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        have hu_quad : u ^ 2 / (2 * (1 + u)) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg u]
        calc (1 / L) * (((L + N) / 2) *
              (|Real.sin (((L + N) / 2) * Real.pi * x)| / |((L + N) / 2) * Real.pi * x|) *
              (|Real.cos (((L - N) / 2) * Real.pi * x)| / |1 - x ^ 2 * (L - N) ^ 2|))
            ≤ (1 / L) * (((L + N) / 2) * (1 / (((L + N) / 2) * Real.pi * |x|)) *
                ((Real.pi / 2) / (1 + u))) := by gcongr
          _ = (u ^ 2 / (2 * (1 + u))) / (L * (L - N) ^ 2 * |x| ^ 3) := by
              dsimp only [u]
              field_simp [hL_pos.ne', (by linarith : L + N ≠ 0), hLN.ne', Real.pi_ne_zero,
                habs_x.ne', (by linarith : 1 + (L - N) * |x| ≠ 0)]
          _ ≤ (2 / 3) / (L * (L - N) ^ 2 * |x| ^ 3) := by gcongr
          _ ≤ (24 / Real.pi ^ 3) / (L * (L - N) ^ 2 * |x| ^ 3) := by gcongr
          _ = _ := hcoeff_eq
  have hmain := freqReg_truncation_error_of_decay (by norm_num : 2 ≤ 3) hL_pos hNL
    (by positivity) hdecay hf_cont hf hrep
  convert hmain using 4; norm_num

end Papers.arxiv_2306_17594
