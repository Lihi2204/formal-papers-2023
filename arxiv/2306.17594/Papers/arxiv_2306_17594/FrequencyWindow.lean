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

import PaperLib.Analysis.Fourier.BandLimited
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Regularization with a Frequency Window Function

Formalization of the first half of Section 3 of Kircheis, Potts,
and Tasche, *On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`), under
standard Lean axioms. Smooth window examples (`Ex:cubicfrequencywindow`, `Ex:coswindow`,
`Lemma:convwithrho`, `Ex:conv_Bspline`, `Ex:Natterer`) are formalized in `SmoothFreqWindows.lean`.

## Main declarations

* General frequency windows and sampling series: `freqWindow_even`, `continuous_freqWindow`,
  `invFourierWindow_even`, `abs_invFourierWindow_lt`, `invFourierWindow_freqWindow_eq`,
  `freqWindow_series_representation`
* Linear (de La Vallée-Poussin) frequency window: `isFreqWindow_lin`, `linFreqWindow_eq_freqWindow`,
  `integral_cos_lin`, `invFourierWindow_linFreqWindow`, `linTimeWindow_sup_norm`,
  `tendsto_linTimeWindow_div_L`, `linFreqWindow_periodized_sum_sq_le`,
  `linFreqWindow_periodized_sum_sq_eq_zero_half`, `abs_linTimeWindow_div_L_le`,
  `freqReg_truncation_error_of_decay`, `linFreqWindow_truncation_error`
* Normalized sinc benchmark: `sinc_normalized_isBandlimited_and_norm`

## Source correspondence (`Shannonsampl.tex`)

* `\label{eq:hatpsi(v)}`, `\label{eq:psi}`: `freqWindow_even`, `continuous_freqWindow`,
  `abs_invFourierWindow_lt`
* `\label{Ex:hatpsilin}`, `\label{eq:psilin}`: `isFreqWindow_lin`,
  `linFreqWindow_eq_freqWindow`, `invFourierWindow_linFreqWindow`, `linTimeWindow_sup_norm`,
  `tendsto_linTimeWindow_div_L`, `linFreqWindow_periodized_sum_sq_le`,
  `linFreqWindow_periodized_sum_sq_eq_zero_half`
* `\label{Thm:regulpsi}`, `\label{eq:f=sum}`: `freqWindow_series_representation`
* `\label{Thm:convregulpsi}`, `\label{eq:max|f-PTf|}`: `abs_linTimeWindow_div_L_le`,
  `linFreqWindow_truncation_error`
* `\label{ex:visualization_frequency_window}`: `sinc_normalized_isBandlimited_and_norm`

## Formalization Notes

None in Section 3.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter AddCircle
open scoped Topology FourierTransform InnerProductSpace

namespace Papers.arxiv_2306_17594

/-! ### 1. General Properties of Frequency Window Functions -/

/-- Any frequency window function `freqWindow N L χ` is even. -/
theorem freqWindow_even (N L : ℝ) (χ : ℝ → ℝ) : Function.Even (freqWindow N L χ) := by
  intro v
  simp only [freqWindow_apply, abs_neg]

/-- `freqWindow N L χ v = 1` whenever `|v| ≤ N / 2`. -/
theorem freqWindow_eq_one_of_abs_le {N L : ℝ} {χ : ℝ → ℝ} {v : ℝ} (hv : |v| ≤ N / 2) :
    freqWindow N L χ v = 1 := by
  simp [freqWindow_apply, hv]

/-- `freqWindow N L χ v = 0` whenever `N < L` and `L / 2 ≤ |v|`. -/
theorem freqWindow_eq_zero_of_le_abs {N L : ℝ} {χ : ℝ → ℝ} (hNL : N < L) {v : ℝ}
    (hv : L / 2 ≤ |v|) : freqWindow N L χ v = 0 := by
  have h1 : ¬ |v| ≤ N / 2 := by linarith
  have h2 : ¬ |v| < L / 2 := not_lt.mpr hv
  simp [freqWindow_apply, h1, h2]

/-- An admissible frequency window takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem freqWindow_mem_Icc {N L : ℝ} {χ : ℝ → ℝ} (hχ : IsFreqWindow N L χ) (v : ℝ) :
    freqWindow N L χ v ∈ Icc (0 : ℝ) 1 := by
  rcases isFreqWindow_iff.mp hχ with ⟨_, hanti, h1, h0⟩
  simp only [freqWindow_apply]
  split_ifs with hv1 hv2
  · exact ⟨zero_le_one, le_rfl⟩
  · have hmem : |v| ∈ Icc (N / 2) (L / 2) := ⟨le_of_not_ge hv1, le_of_lt hv2⟩
    have hN : N / 2 ∈ Icc (N / 2) (L / 2) := ⟨le_rfl, le_trans hmem.1 hmem.2⟩
    have hL : L / 2 ∈ Icc (N / 2) (L / 2) := ⟨le_trans hmem.1 hmem.2, le_rfl⟩
    exact ⟨h0 ▸ hanti hmem hL (le_of_lt hv2), h1 ▸ hanti hN hmem (le_of_not_ge hv1)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- An admissible frequency window `freqWindow N L χ` is continuous on `ℝ`. -/
theorem continuous_freqWindow {N L : ℝ} {χ : ℝ → ℝ} (hNL : N < L) (hχ : IsFreqWindow N L χ) :
    Continuous (freqWindow N L χ) := by
  rcases isFreqWindow_iff.mp hχ with ⟨hcont, _, h1, h0⟩
  let g : ℝ → ℝ := fun u ↦ if u ≤ N / 2 then 1 else if u < L / 2 then χ u else 0
  have hg_eq : freqWindow N L χ = fun v ↦ g |v| := by ext v; simp [freqWindow_apply, g]
  rw [hg_eq]
  refine Continuous.comp (g := g) (f := abs) ?_ continuous_abs
  have h1' : ContinuousOn g (Icc (N / 2) (L / 2)) := by
    refine hcont.congr fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hlt1
    · simp [g, h1]
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt2
      · simp [g, h0, show ¬ L / 2 ≤ N / 2 by linarith]
      · simp [g, show ¬ u ≤ N / 2 by linarith, hlt2]
  have h2' : ContinuousOn g (Iic (N / 2)) :=
    (continuousOn_const (c := (1 : ℝ))).congr fun u hu ↦ by simp [g, show u ≤ N / 2 from hu]
  have h3' : ContinuousOn g (Ici (L / 2)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun u hu ↦ by
      simp [g, show ¬ u ≤ N / 2 by linarith [hu.out], not_lt.mpr hu]
  have h12 : ContinuousOn g (Iic (L / 2)) := by
    rw [show Iic (L / 2) = Icc (N / 2) (L / 2) ∪ Iic (N / 2) by
      ext u; simp only [mem_Iic, mem_union, mem_Icc]; constructor
      · intro h; by_cases h' : u ≤ N / 2
        · exact Or.inr h'
        · exact Or.inl ⟨by linarith, h⟩
      · rintro (⟨_, h⟩ | h)
        · exact h
        · linarith]
    exact h1'.union_of_isClosed h2' isClosed_Icc isClosed_Iic
  have h123 : ContinuousOn g univ := by
    rw [← Iic_union_Ici (a := L / 2)]
    exact h12.union_of_isClosed h3' isClosed_Iic isClosed_Ici
  exact continuousOn_univ.mp h123

/-- The time-domain inverse Fourier window `invFourierWindow L ψHat` is even. -/
theorem invFourierWindow_even (L : ℝ) (ψHat : ℝ → ℝ) :
    Function.Even (invFourierWindow L ψHat) := by
  intro t; simp only [invFourierWindow_apply]; congr 1
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [show 2 * Real.pi * v * -t = -(2 * Real.pi * v * t) by ring, Real.cos_neg]

private lemma invFourierWindow_eq_integral_Icc {L : ℝ} (hL : 0 < L) {ψHat : ℝ → ℝ}
    (heven : Function.Even ψHat) (hint : IntervalIntegrable ψHat volume (-L / 2) (L / 2))
    (t : ℝ) :
    ((invFourierWindow L ψHat t : ℝ) : ℂ) =
      ∫ v in (-L / 2)..(L / 2),
        (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) := by
  have hint_real : IntervalIntegrable (fun v : ℝ ↦ (ψHat v : ℂ)) volume (-L / 2) (L / 2) :=
    ⟨hint.1.ofReal, hint.2.ofReal⟩
  have hint_c : IntervalIntegrable
      (fun v : ℝ ↦ (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)))
      volume (-L / 2) (L / 2) :=
    hint_real.mul_continuousOn (by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))).continuousOn
  have hsub1 : uIcc (-L / 2) 0 ⊆ uIcc (-L / 2) (L / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_right (by linarith)
  have hsub2 : uIcc 0 (L / 2) ⊆ uIcc (-L / 2) (L / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_left (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_c.mono_set hsub1)
    (hint_c.mono_set hsub2)]
  have hneg : ∫ v in (-L / 2)..(0 : ℝ),
      (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) =
      ∫ v in (0 : ℝ)..(L / 2),
        (ψHat v : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun v : ℝ ↦ (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)))
      (a := (0 : ℝ)) (b := L / 2)
    simp only [neg_zero] at hcomp; rw [← neg_div] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [heven v]; congr 2; push_cast; ring
  have hint_c2 : IntervalIntegrable
      (fun v : ℝ ↦ (ψHat v : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))))
      volume 0 (L / 2) :=
    (hint_real.mul_continuousOn (by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)))).continuousOn).mono_set hsub2
  rw [hneg, ← intervalIntegral.integral_add hint_c2 (hint_c.mono_set hsub2),
    invFourierWindow_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) +
      Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))) =
      (2 * Real.cos (2 * Real.pi * v * t) : ℝ) := by
    rw [show 2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ) =
      ((2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I by push_cast; ring, ← neg_mul, ← Complex.two_cos]
    push_cast; ring
  calc (2 : ℂ) * ((ψHat v * Real.cos (2 * Real.pi * v * t) : ℝ) : ℂ)
      = (ψHat v : ℂ) * ((2 * Real.cos (2 * Real.pi * v * t) : ℝ) : ℂ) := by push_cast; ring
    _ = (ψHat v : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))) +
        (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) := by
      rw [add_comm, ← hexp, mul_add]

/-- Strict uniform bound `|ψ(t)| < L` for every admissible frequency window (`eq:f=sum`). -/
theorem abs_invFourierWindow_lt {N L : ℝ} (hN : 0 < N) (hNL : N < L) {χ : ℝ → ℝ}
    (hχ : IsFreqWindow N L χ) (t : ℝ) :
    |invFourierWindow L (freqWindow N L χ) t| < L := by
  have hL : 0 < L := by linarith
  have hcont_ψ := continuous_freqWindow hNL hχ
  by_cases ht : t = 0
  · subst ht
    have hlt : ∫ v in (0 : ℝ)..(L / 2), freqWindow N L χ v <
        ∫ v in (0 : ℝ)..(L / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith) hcont_ψ.continuousOn continuousOn_const
        (fun v _ ↦ (freqWindow_mem_Icc hχ v).2)
        ⟨L / 2, right_mem_Icc.mpr (by linarith), ?_⟩
      rw [freqWindow_eq_zero_of_le_abs hNL (by simp [abs_of_pos (by linarith : 0 < L / 2)])]
      exact zero_lt_one
    have hnonneg : 0 ≤ ∫ v in (0 : ℝ)..(L / 2), freqWindow N L χ v :=
      intervalIntegral.integral_nonneg (by linarith) fun v _ ↦ (freqWindow_mem_Icc hχ v).1
    simp only [invFourierWindow_apply, mul_zero, Real.cos_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnonneg hlt ⊢
    rw [abs_of_nonneg (mul_nonneg two_pos.le hnonneg)]; linarith
  · have habs_int : |invFourierWindow L (freqWindow N L χ) t| ≤
        2 * ∫ v in (0 : ℝ)..(L / 2), |Real.cos (2 * Real.pi * v * t)| := by
      rw [invFourierWindow_apply, abs_mul, abs_of_pos two_pos]
      gcongr
      calc |∫ v in (0 : ℝ)..(L / 2), freqWindow N L χ v * Real.cos (2 * Real.pi * v * t)|
          ≤ ∫ v in (0 : ℝ)..(L / 2), |freqWindow N L χ v * Real.cos (2 * Real.pi * v * t)| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ v in (0 : ℝ)..(L / 2), |Real.cos (2 * Real.pi * v * t)| := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hcont_ψ.mul (by fun_prop)).abs.intervalIntegrable _ _)
              ((by fun_prop : Continuous fun v ↦
                |Real.cos (2 * Real.pi * v * t)|).intervalIntegrable _ _) fun v _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (freqWindow_mem_Icc hχ v).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (freqWindow_mem_Icc hχ v).2
    let v₀ := min (L / 4) (1 / (4 * |t|))
    have hv₀_pos : 0 < v₀ := lt_min (by linarith) (by positivity)
    have hθ_pos : 0 < 2 * Real.pi * v₀ * |t| := by positivity
    have hθ_le_half : 2 * Real.pi * v₀ * |t| ≤ Real.pi / 2 := by
      calc 2 * Real.pi * v₀ * |t| ≤ 2 * Real.pi * (1 / (4 * |t|)) * |t| := by
            gcongr; exact min_le_right _ _
        _ = Real.pi / 2 := by field_simp [abs_ne_zero.mpr ht]; ring
    have hcos_lt : |Real.cos (2 * Real.pi * v₀ * t)| < 1 := by
      have hcos_eq : Real.cos (2 * Real.pi * v₀ * t) = Real.cos (2 * Real.pi * v₀ * |t|) := by
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
        · rw [abs_of_neg ht0, show 2 * Real.pi * v₀ * -t = -(2 * Real.pi * v₀ * t) by ring,
            Real.cos_neg]
      have hsin_pos : 0 < Real.sin (2 * Real.pi * v₀ * |t|) :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_of_le_of_lt hθ_le_half (half_lt_self Real.pi_pos))
      rw [hcos_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * v₀ * |t|)]
    have hlt : ∫ v in (0 : ℝ)..(L / 2), |Real.cos (2 * Real.pi * v * t)| <
        ∫ v in (0 : ℝ)..(L / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith) (by fun_prop) continuousOn_const (fun v _ ↦ Real.abs_cos_le_one _)
        ⟨v₀, ⟨hv₀_pos.le, le_trans (min_le_left _ _) (by linarith)⟩, hcos_lt⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hlt; linarith

/-- Decomposition of `invFourierWindow L (freqWindow N L χ) t` into `[0, N/2]` and `[N/2, L/2]`. -/
theorem invFourierWindow_freqWindow_eq {N L : ℝ} (hN : 0 < N) (hNL : N < L) {χ : ℝ → ℝ}
    (hχ : IsFreqWindow N L χ) (t : ℝ) :
    invFourierWindow L (freqWindow N L χ) t =
      2 * ((∫ v in (0 : ℝ)..(N / 2), Real.cos (2 * Real.pi * v * t)) +
        ∫ v in (N / 2)..(L / 2), χ v * Real.cos (2 * Real.pi * v * t)) := by
  have hL : 0 < L := by linarith
  rcases isFreqWindow_iff.mp hχ with ⟨_, _, h1, h0⟩
  have hcont_prod : Continuous fun v : ℝ ↦ freqWindow N L χ v * Real.cos (2 * Real.pi * v * t) :=
    (continuous_freqWindow hNL hχ).mul (by fun_prop)
  rw [invFourierWindow_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont_prod.intervalIntegrable (μ := volume) 0 (N / 2))
    (hcont_prod.intervalIntegrable (μ := volume) (N / 2) (L / 2))]
  congr 1
  refine congrArg₂ (· + ·) (intervalIntegral.integral_congr fun v hv ↦ ?_)
    (intervalIntegral.integral_congr fun v hv ↦ ?_)
  · rw [uIcc_of_le (by linarith)] at hv
    rw [freqWindow_eq_one_of_abs_le (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩), one_mul]
  · rw [uIcc_of_le (by linarith)] at hv
    rcases eq_or_lt_of_le hv.1 with rfl | hv1
    · rw [freqWindow_eq_one_of_abs_le (by simp [abs_of_pos (by linarith : 0 < N / 2)]), h1]
    · rcases eq_or_lt_of_le hv.2 with rfl | hv2
      · rw [freqWindow_eq_zero_of_le_abs hNL (by simp [abs_of_pos (by linarith : 0 < L / 2)]), h0]
      · simp only [freqWindow_apply, abs_of_pos (by linarith : 0 < v),
          show ¬ v ≤ N / 2 by linarith, hv2, ↓reduceIte]

/-! ### 2. Linear Frequency Window (`Example Ex:hatpsilin`) and Bessel / Non-Riesz Remark -/

/-- The affine transition profile `χ_lin(v) = 1 - (2v - N) / (L - N)` is admissible on
`[N / 2, L / 2]` whenever `N < L`. -/
theorem isFreqWindow_lin {N L : ℝ} (hNL : N < L) :
    IsFreqWindow N L (fun v : ℝ ↦ 1 - (2 * v - N) / (L - N)) := by
  rw [isFreqWindow_iff]
  have hLN : 0 < L - N := sub_pos.mpr hNL
  refine ⟨by fun_prop, fun x _ y _ hxy ↦ ?_, ?_, ?_⟩
  · dsimp only
    gcongr
  · field_simp [hLN.ne']
    ring
  · field_simp [hLN.ne']
    ring

/-- `linFreqWindow N L` coincides with `freqWindow N L` for the affine transition profile. -/
theorem linFreqWindow_eq_freqWindow (N L : ℝ) :
    linFreqWindow N L = freqWindow N L (fun v : ℝ ↦ 1 - (2 * v - N) / (L - N)) := by
  ext v
  simp [linFreqWindow_apply, freqWindow_apply]

/-- Closed-form interval integral of `cos(a * v + b)` on `[p, q]`. -/
theorem integral_cos_lin (a b p q : ℝ) :
    ∫ v in p..q, Real.cos (a * v + b) =
      if a = 0 then (q - p) * Real.cos b
      else (Real.sin (a * q + b) - Real.sin (a * p + b)) / a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, sub_div]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.sin (a * x + b) / a) (fun v _ ↦ ?_)
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (a * x + b)) _ _)
    change HasDerivAt ((Real.sin ∘ fun x : ℝ ↦ a * x + b) / fun _ : ℝ ↦ a) _ v
    convert (((Real.hasDerivAt_sin (a * v + b)).comp v
      (((hasDerivAt_id' v).const_mul a).add_const b)).div_const a) using 1
    field_simp [ha]

/-- Inverse Fourier transform of `linFreqWindow N L`. -/
theorem invFourierWindow_linFreqWindow {N L : ℝ} (hN : 0 < N) (hNL : N < L) (t : ℝ) :
    invFourierWindow L (linFreqWindow N L) t = linTimeWindow N L t := by
  have hL : 0 < L := by linarith
  have hLN : 0 < L - N := sub_pos.mpr hNL
  have hNL_sum : 0 < N + L := by linarith
  rw [linFreqWindow_eq_freqWindow, invFourierWindow_freqWindow_eq hN hNL (isFreqWindow_lin hNL)]
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, Real.cos_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, linTimeWindow_apply, Real.sinc_zero]
    have hF2 : ∫ v in (N / 2)..(L / 2), (1 - (2 * v - N) / (L - N)) =
        (L / 2 - (2 * (L / 2) - N) ^ 2 / (4 * (L - N))) -
          (N / 2 - (2 * (N / 2) - N) ^ 2 / (4 * (L - N))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ x - (2 * x - N) ^ 2 / (4 * (L - N))) (fun v _ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 * x - N) ^ 2) (2 * (2 * v - N) * 2) v := by
        convert (((hasDerivAt_id' v).const_mul 2).sub_const N).pow 2 using 1; simp
      convert (hasDerivAt_id' v).sub (h1.div_const (4 * (L - N))) using 1
      field_simp [hLN.ne']; ring
    rw [hF2]; field_simp [hLN.ne']; ring
  · set ω := 2 * Real.pi * t
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    have hF1 : ∫ v in (0 : ℝ)..(N / 2), Real.cos (2 * Real.pi * v * t) =
        Real.sin (ω * (N / 2)) / ω := by
      rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦ Real.cos (ω * v + 0))
            (fun v _ ↦ by congr 1; dsimp only [ω]; ring),
          integral_cos_lin, ite_eq_right_iff.mpr fun h ↦ absurd h hω]
      simp
    let F₂ : ℝ → ℝ := fun v ↦
      (1 - (2 * v - N) / (L - N)) * Real.sin (ω * v) / ω -
        (2 / ((L - N) * ω ^ 2)) * Real.cos (ω * v)
    have hF2 : ∫ v in (N / 2)..(L / 2),
        (1 - (2 * v - N) / (L - N)) * Real.cos (2 * Real.pi * v * t) =
        F₂ (L / 2) - F₂ (N / 2) := by
      rw [intervalIntegral.integral_congr
        (g := fun v : ℝ ↦ (1 - (2 * v - N) / (L - N)) * Real.cos (ω * v))
        (fun v _ ↦ by congr 2; dsimp only [ω]; ring)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F₂) (fun v _ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - (2 * x - N) / (L - N)) (-2 / (L - N)) v := by
        convert (hasDerivAt_const v (1 : ℝ)).sub
          ((((hasDerivAt_id' v).const_mul 2).sub_const N).div_const (L - N)) using 1
        ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω) (Real.cos (ω * v)) v := by
        change HasDerivAt ((Real.sin ∘ fun x : ℝ ↦ ω * x) / fun _ : ℝ ↦ ω) _ v
        convert (((Real.hasDerivAt_sin (ω * v)).comp v
          ((hasDerivAt_id' v).const_mul ω)).div_const ω) using 1
        field_simp [hω]
      have hd3 : HasDerivAt (fun x : ℝ ↦ (2 / ((L - N) * ω ^ 2)) * Real.cos (ω * x))
          ((2 / ((L - N) * ω ^ 2)) * (-Real.sin (ω * v) * ω)) v := by
        change HasDerivAt (fun x : ℝ ↦ (2 / ((L - N) * ω ^ 2)) * (Real.cos ∘ fun y ↦ ω * y) x) _ v
        convert (((Real.hasDerivAt_cos (ω * v)).comp v
          ((hasDerivAt_id' v).const_mul ω)).const_mul _) using 1
        ring
      convert (hd1.mul hd2).sub hd3 using 1
      · ext x; dsimp only [F₂]; simp [mul_div_assoc]
      · field_simp [hLN.ne', hω]; ring
    rw [hF1, hF2]
    have hLHS : 2 * (Real.sin (ω * (N / 2)) / ω + (F₂ (L / 2) - F₂ (N / 2))) =
        (4 / ((L - N) * ω ^ 2)) * (Real.cos (ω * (N / 2)) - Real.cos (ω * (L / 2))) := by
      dsimp only [F₂]; field_simp [hLN.ne', hω]; ring
    rw [hLHS, Real.cos_sub_cos,
      show (ω * (N / 2) + ω * (L / 2)) / 2 = ((N + L) / 2) * Real.pi * t by dsimp only [ω]; ring,
      show (ω * (N / 2) - ω * (L / 2)) / 2 = -(((L - N) / 2) * Real.pi * t) by dsimp only [ω]; ring,
      Real.sin_neg, linTimeWindow_apply,
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) ht),
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) ht)]
    dsimp only [ω]; field_simp [hLN.ne', Real.pi_ne_zero, ht]; ring

/-- Peak amplitude and uniform supremum bound of `(1 / L) * ψ_lin` (`Example Ex:hatpsilin`):
`(1 / L) * linTimeWindow N L 0 = (2 + λ) / (2 + 2 * λ) < 1` and
`|(1 / L) * linTimeWindow N L t| ≤ (2 + λ) / (2 + 2 * λ)` for all `t : ℝ`. -/
theorem linTimeWindow_sup_norm {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) :
    (1 / L) * linTimeWindow N L 0 = (2 + lam) / (2 + 2 * lam) ∧
      (2 + lam) / (2 + 2 * lam) < 1 ∧
      ∀ t : ℝ, |(1 / L) * linTimeWindow N L t| ≤ (2 + lam) / (2 + 2 * lam) := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hpeak : (1 / L) * linTimeWindow N L 0 = (2 + lam) / (2 + 2 * lam) := by
    simp only [linTimeWindow_apply, mul_zero, Real.sinc_zero, mul_one]
    rw [hL]
    field_simp [hN.ne', (by linarith : 2 + 2 * lam ≠ 0)]
    ring
  refine ⟨hpeak, ?_, fun t ↦ ?_⟩
  · rw [div_lt_one (by linarith)]
    linarith
  · rw [← hpeak, linTimeWindow_apply, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / L), abs_of_pos (by positivity : 0 < (N + L) / 2)]
    calc (1 / L) * ((N + L) / 2 * |Real.sinc (((N + L) / 2) * Real.pi * t)| *
            |Real.sinc (((L - N) / 2) * Real.pi * t)|)
        ≤ (1 / L) * ((N + L) / 2 * 1 * 1) := by
          gcongr
          · exact Real.abs_sinc_le_one _
          · exact Real.abs_sinc_le_one _
      _ = (1 / L) * (((N + L) / 2) * Real.sinc 0 * Real.sinc 0) := by
          simp [Real.sinc_zero]
      _ = (1 / L) * linTimeWindow N L 0 := by
          simp [linTimeWindow_apply]

/-- As `L → N⁺`, `(1 / L) * linTimeWindow N L t` converges to `Real.sinc (N * Real.pi * t)`
(`Example Ex:hatpsilin`). -/
theorem tendsto_linTimeWindow_div_L {N : ℝ} (hN : 0 < N) (t : ℝ) :
    Tendsto (fun L : ℝ ↦ (1 / L) * linTimeWindow N L t) (𝓝[>] N)
      (𝓝 (Real.sinc (N * Real.pi * t))) := by
  have hcontAt : ContinuousAt (fun L : ℝ ↦ (1 / L) * linTimeWindow N L t) N := by
    simp only [linTimeWindow_def]
    have h1 : ContinuousAt (fun L : ℝ ↦ (1 : ℝ) / L) N :=
      continuousAt_const.div continuousAt_id hN.ne'
    have h2 : ContinuousAt (fun L : ℝ ↦ ((N + L) / 2) *
        Real.sinc (((N + L) / 2) * Real.pi * t)) N :=
      Continuous.continuousAt (by fun_prop)
    have h3 : ContinuousAt (fun L : ℝ ↦ Real.sinc (((L - N) / 2) * Real.pi * t)) N :=
      Continuous.continuousAt (by fun_prop)
    exact h1.mul (h2.mul h3)
  have htend := (hcontAt.continuousWithinAt (s := Ioi N)).tendsto
  convert htend using 2
  simp only [linTimeWindow_apply, sub_self, zero_div, zero_mul, Real.sinc_zero, mul_one]
  have hNN : (N + N) / 2 = N := by ring
  rw [hNN]
  field_simp [hN.ne']

private lemma linFreqWindow_scaled_eq_zero {N L lam u : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) (hu : 1 / 2 ≤ |u|) :
    linFreqWindow N L (L * u) = 0 := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  rw [linFreqWindow_eq_freqWindow]
  refine freqWindow_eq_zero_of_le_abs hNL ?_
  rw [abs_mul, abs_of_pos hL_pos]
  calc L / 2 = L * (1 / 2) := by ring
    _ ≤ L * |u| := mul_le_mul_of_nonneg_left hu hL_pos.le

/-- Periodized squared spectrum bound (`Remark` lines 788–801):
`(1 / L ^ 2) * ∑' k : ℤ, (linFreqWindow N L (L * v + L * k)) ^ 2 ≤ 1 / L ^ 2` for all `v : ℝ`. -/
theorem linFreqWindow_periodized_sum_sq_le {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) (v : ℝ) :
    (1 / L ^ 2) * ∑' k : ℤ, (linFreqWindow N L (L * v + L * (k : ℝ))) ^ 2 ≤ 1 / L ^ 2 := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  have hterm_le_one : ∀ k : ℤ, (linFreqWindow N L (L * v + L * (k : ℝ))) ^ 2 ≤ 1 := fun k ↦ by
    have hm := linFreqWindow_eq_freqWindow N L ▸ freqWindow_mem_Icc (isFreqWindow_lin hNL)
      (L * v + L * (k : ℝ))
    nlinarith [hm.1, hm.2]
  have hsupp : ∀ k : ℤ, (linFreqWindow N L (L * v + L * (k : ℝ))) ^ 2 ≠ 0 →
      |v + (k : ℝ)| < 1 / 2 := fun k hk ↦ by
    by_contra hnot; push Not at hnot
    have hzero := linFreqWindow_scaled_eq_zero hN hlam hL (u := v + (k : ℝ)) hnot
    rw [show L * (v + (k : ℝ)) = L * v + L * (k : ℝ) by ring] at hzero
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, not_true_eq_false]
      at hk
  have hunique : ∀ k₁ k₂ : ℤ, (linFreqWindow N L (L * v + L * (k₁ : ℝ))) ^ 2 ≠ 0 →
      (linFreqWindow N L (L * v + L * (k₂ : ℝ))) ^ 2 ≠ 0 → k₁ = k₂ := fun k₁ k₂ hk₁ hk₂ ↦ by
    have h1 := abs_lt.mp (hsupp k₁ hk₁); have h2 := abs_lt.mp (hsupp k₂ hk₂)
    have hsub : |(k₁ - k₂ : ℤ)| < 1 := by
      exact_mod_cast (abs_lt.mpr ⟨by linarith, by linarith⟩ : |(k₁ : ℝ) - (k₂ : ℝ)| < 1)
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hsub)
  have htsum_le : ∑' k : ℤ, (linFreqWindow N L (L * v + L * (k : ℝ))) ^ 2 ≤ 1 := by
    by_cases hex : ∃ k₀ : ℤ, (linFreqWindow N L (L * v + L * (k₀ : ℝ))) ^ 2 ≠ 0
    · rcases hex with ⟨k₀, hk₀⟩
      rw [tsum_eq_single k₀ fun k hk ↦ by by_contra hne; exact hk (hunique k k₀ hne hk₀)]
      exact hterm_le_one k₀
    · push Not at hex; simp only [hex, tsum_zero, zero_le_one]
  exact mul_le_of_le_one_right (by positivity) htsum_le

/-- Vanishing of the periodized squared spectrum at half-integers (`Remark` lines 788–801):
`(1 / L ^ 2) * ∑' k : ℤ, (linFreqWindow N L (L * (1 / 2 + m) + L * k)) ^ 2 = 0` for `m : ℤ`. -/
theorem linFreqWindow_periodized_sum_sq_eq_zero_half {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) (m : ℤ) :
    (1 / L ^ 2) *
      ∑' k : ℤ, (linFreqWindow N L (L * (1 / 2 + (m : ℝ)) + L * (k : ℝ))) ^ 2 = 0 := by
  have hzero : ∀ k : ℤ, linFreqWindow N L (L * (1 / 2 + (m : ℝ)) + L * (k : ℝ)) = 0 := fun k ↦ by
    rw [show L * (1 / 2 + (m : ℝ)) + L * (k : ℝ) = L * ((m + k : ℤ) + 1 / 2) by push_cast; ring]
    refine linFreqWindow_scaled_eq_zero hN hlam hL ?_
    set n : ℤ := m + k
    rcases le_or_gt 0 n with hn | hn
    · have : (0 : ℝ) ≤ (n : ℝ) := Int.cast_nonneg_iff.mpr hn
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      rw [abs_of_nonpos (by linarith)]; linarith
  simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero, mul_zero]

/-! ### 3. Frequency-Window Representation (`Theorem Thm:regulpsi`) -/

private lemma fourierCoeffOn_fourierTransform_neg {N L : ℝ} (hL : 0 < L) (hNL : N < L)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) (k : ℤ) :
    let hab : -L / 2 < L / 2 := by linarith
    let F := (isBandlimitedHalfN_iff.mp hf).memLp_two.toLp f
    fourierCoeffOn hab (Lp.fourierTransformₗᵢ ℝ ℂ F : ℝ → ℂ) (-k) =
      ((1 / L : ℝ) : ℂ) * f ((k : ℝ) / L) := by
  intro hab F
  have hpw := (isBandlimitedHalfN_iff.mp hf).lp_isPaleyWiener
  have hlen : L / 2 - -L / 2 = L := by ring
  rw [fourierCoeffOn_eq_integral, Complex.real_smul, one_div]
  have h_eq_pw : ∫ v in (-L / 2)..(L / 2),
      fourier (- -k) (v : AddCircle (L / 2 - -L / 2)) • (Lp.fourierTransformₗᵢ ℝ ℂ F : ℝ → ℂ) v =
      Lp.paleyWienerExt (N / 2) F ((k : ℝ) / L) := by
    rw [intervalIntegral.integral_of_le hab.le, Lp.paleyWienerExt_apply,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc, ← neg_div]
    refine integral_congr_ae ?_
    filter_upwards [Lp.isPaleyWiener_iff.mp hpw] with v hv
    by_cases hvN : v ∈ Icc (-N / 2) (N / 2)
    · have hvL : v ∈ Ioc (-L / 2) (L / 2) :=
        ⟨by linarith [hvN.1], by linarith [hvN.2]⟩
      rw [Set.indicator_of_mem hvL, Set.indicator_of_mem hvN, neg_neg, smul_eq_mul,
        fourier_coe_apply, mul_comm]
      congr 2
      have hcast : (L / 2 - -L / 2 : ℝ) = L := by ring
      rw [hcast]
      push_cast
      ring
    · have hgt : N / 2 < |v| := by
        rw [mem_Icc] at hvN
        by_contra hle
        push Not at hle
        have hmem := abs_le.mp hle
        exact hvN ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [Set.indicator_of_notMem hvN]
      by_cases hvL : v ∈ Ioc (-L / 2) (L / 2)
      · rw [Set.indicator_of_mem hvL, smul_eq_mul, hv hgt, mul_zero]
      · rw [Set.indicator_of_notMem hvL]
  have hcast_div : (((k : ℝ) / L : ℝ) : ℂ) = (((k : ℝ) : ℂ) / (L : ℂ)) := by push_cast; rfl
  rw [h_eq_pw, ← hcast_div,
    ← (isBandlimitedHalfN_iff.mp hf).eq_paleyWienerExt_of_continuous hf_cont
    ((k : ℝ) / L), hlen]
  push_cast
  ring

private lemma l2_norm_sq_eq_integral (F : Lp ℂ 2 volume) :
    ‖F‖ ^ 2 = ∫ x : ℝ, ‖(F : ℝ → ℂ) x‖ ^ 2 := by
  rw [← RCLike.ofReal_inj (K := ℂ)]
  have hre := inner_self_eq_norm_sq (𝕜 := ℂ) F
  rw [L2.inner_def] at hre
  have hint_int : Integrable (fun x : ℝ ↦ ‖(F : ℝ → ℂ) x‖ ^ 2) volume := by
    simpa using (Lp.memLp F).integrable_norm_rpow (by norm_num) (by norm_num)
  have hint : ∫ x : ℝ, ⟪(F : ℝ → ℂ) x, (F : ℝ → ℂ) x⟫_ℂ =
      ((∫ x : ℝ, ‖(F : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Complex.ofRealCLM_apply, RCLike.inner_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [← hre, hint]; rfl

private lemma oversampled_parseval {N L : ℝ} (hL : 0 < L) (hNL : N < L)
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
    ext k
    rw [fourierCoeffOn_fourierTransform_neg hL hNL hf_cont hf k, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / L), mul_pow]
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
          have hm := abs_le.mp hle
          exact hvL ⟨by linarith [hm.1], by linarith [hm.2]⟩
        dsimp only [FHat]; rw [hv hgt, norm_zero, sq, mul_zero]
    rw [h1, ← l2_norm_sq_eq_integral, LinearIsometryEquiv.norm_map, l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(isBandlimitedHalfN_iff.mp hf).memLp_two.coeFn_toLp] with s hs
    rw [hs]
  rw [hlen, smul_eq_mul, h_int_eq] at hsum_on
  convert hsum_on.mul_left (L ^ 2) using 1
  · ext k; field_simp [hL.ne']
  · field_simp [hL.ne']

/-- Representation theorem for frequency-window regularization (`Theorem Thm:regulpsi`):
pointwise, absolute, and uniform convergence on `ℝ`. -/
theorem freqWindow_series_representation {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandlimitedHalfN N f) (hsum : Summable (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖))
    {χ : ℝ → ℝ} (hχ : IsFreqWindow N L χ) :
    (∀ t : ℝ, HasSum (fun k : ℤ ↦
        f ((k : ℝ) / L) *
          (((1 / L) * invFourierWindow L (freqWindow N L χ) (t - (k : ℝ) / L) : ℝ) : ℂ))
      (f t)) ∧
      (∀ t : ℝ, Summable (fun k : ℤ ↦
        ‖f ((k : ℝ) / L) *
          (((1 / L) * invFourierWindow L (freqWindow N L χ) (t - (k : ℝ) / L) : ℝ) : ℂ)‖)) ∧
      TendstoUniformly
        (fun T : ℕ ↦ freqRegPartialSum L T (invFourierWindow L (freqWindow N L χ)) f) f atTop := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  have hab : -L / 2 < L / 2 := by linarith
  have hlen : L / 2 - -L / 2 = L := by ring
  have hcont_ψ := continuous_freqWindow hNL hχ
  have heven_ψ := freqWindow_even N L χ
  let F := (isBandlimitedHalfN_iff.mp hf).memLp_two.toLp f
  let FHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ F : ℝ → ℂ)
  have hpointwise : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      f ((k : ℝ) / L) *
        (((1 / L) * invFourierWindow L (freqWindow N L χ) (t - (k : ℝ) / L) : ℝ) : ℂ))
      (f t) := by
    intro t
    have : Fact (0 < L) := ⟨hL_pos⟩
    let g : ℝ → ℂ := fun v ↦
      (freqWindow N L χ v : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))
    have hg_cont : Continuous g := by fun_prop
    have hU_mem : MemLp (AddCircle.liftIoc L (-L / 2) FHat) 2 (@haarAddCircle L ⟨hL_pos⟩) := by
      have h1 : MemLp FHat 2 (volume.restrict (Ioc (-L / 2) (-L / 2 + L))) := by
        rw [show -L / 2 + L = L / 2 by ring]
        exact (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ F)).restrict _
      exact h1.memLp_liftIoc.haarAddCircle
    have hW_mem : MemLp (AddCircle.liftIoc L (-L / 2) g) 2 (@haarAddCircle L ⟨hL_pos⟩) := by
      have : Fact (volume (Ioc (-L / 2) (-L / 2 + L)) < ⊤) := ⟨measure_Ioc_lt_top⟩
      refine (MemLp.of_bound hg_cont.aestronglyMeasurable 1 (.of_forall fun v ↦ ?_))
        |>.memLp_liftIoc.haarAddCircle
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (freqWindow_mem_Icc hχ v).1,
        show -2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ) =
          ((-2 * Real.pi * t * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (freqWindow_mem_Icc hχ v).2
    let u := hU_mem.toLp (AddCircle.liftIoc L (-L / 2) FHat)
    let w := hW_mem.toLp (AddCircle.liftIoc L (-L / 2) g)
    have hinner := (innerSL ℂ w).hasSum ((@fourierBasis L ⟨hL_pos⟩).hasSum_repr u)
    have hcoeff_u : ∀ k : ℤ, fourierCoeff u k = fourierCoeffOn hab FHat k := fun k ↦ by
      rw [congr_fun (fourierCoeff_congr_ae hU_mem.coeFn_toLp) k, fourierCoeff_liftIoc_eq]
      congr 1; ring
    have hcoeff_w : ∀ k : ℤ, fourierCoeff w k = fourierCoeffOn hab g k := fun k ↦ by
      rw [congr_fun (fourierCoeff_congr_ae hW_mem.coeFn_toLp) k, fourierCoeff_liftIoc_eq]
      congr 1; ring
    have hterm_inner : ∀ k : ℤ,
        ((innerSL ℂ w) ((@fourierBasis L ⟨hL_pos⟩).repr u k • (@fourierBasis L ⟨hL_pos⟩) k)) =
          star (fourierCoeffOn hab g k) * fourierCoeffOn hab FHat k := fun k ↦ by
      rw [innerSL_apply_apply, inner_smul_right, mul_comm, fourierBasis_repr, hcoeff_u k,
        ← inner_conj_symm, ← HilbertBasis.repr_apply_apply, fourierBasis_repr, hcoeff_w k]
      rfl
    rw [show (fun k : ℤ ↦
          ((innerSL ℂ w) ((@fourierBasis L ⟨hL_pos⟩).repr u k • (@fourierBasis L ⟨hL_pos⟩) k))) =
        fun k : ℤ ↦ star (fourierCoeffOn hab g k) * fourierCoeffOn hab FHat k from
      funext hterm_inner, ← (Equiv.neg ℤ).hasSum_iff] at hinner
    change HasSum (fun k : ℤ ↦ star (fourierCoeffOn hab g (-k)) * fourierCoeffOn hab FHat (-k))
      _ at hinner
    have hg_coeff : ∀ k : ℤ,
        star (fourierCoeffOn hab g (-k)) =
          ((1 / L : ℝ) : ℂ) *
            ((invFourierWindow L (freqWindow N L χ) (t - (k : ℝ) / L) : ℝ) : ℂ) := by
      intro k
      rw [fourierCoeffOn_eq_integral, Complex.real_smul, one_div, star_mul, hlen,
        Complex.star_def, Complex.conj_ofReal]
      have hconj_int : starRingEnd ℂ (∫ v in (-L / 2)..(L / 2),
          fourier (- -k) (v : AddCircle L) • g v) =
          ∫ v in (-L / 2)..(L / 2), (freqWindow N L χ v : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((t - (k : ℝ) / L : ℝ) : ℂ) * (v : ℂ)) := by
        rw [intervalIntegral.integral_of_le hab.le, ← integral_conj,
          ← intervalIntegral.integral_of_le hab.le]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        dsimp only [g]
        rw [neg_neg, smul_eq_mul, fourier_coe_apply, map_mul (starRingEnd ℂ),
          map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj,
          mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        simp only [map_mul, map_div₀, map_neg, map_ofNat, map_intCast, Complex.conj_ofReal,
          Complex.conj_I]
        push_cast; ring
      rw [hconj_int, ← invFourierWindow_eq_integral_Icc hL_pos heven_ψ
        (hcont_ψ.intervalIntegrable _ _) (t - (k : ℝ) / L)]
      push_cast; ring
    have hinner_val : ⟪w, u⟫_ℂ = ((1 / L : ℝ) : ℂ) * f t := by
      rw [L2.inner_def]
      have h1 : ∫ x : AddCircle L, ⟪w x, u x⟫_ℂ ∂haarAddCircle =
          ∫ x : AddCircle L, star (AddCircle.liftIoc L (-L / 2) g x) *
            AddCircle.liftIoc L (-L / 2) FHat x ∂haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards [hW_mem.coeFn_toLp, hU_mem.coeFn_toLp] with x hwx hux
        rw [hwx, hux, RCLike.inner_apply']; rfl
      have h2 : ∫ x : AddCircle L,
          star (AddCircle.liftIoc L (-L / 2) g x) * AddCircle.liftIoc L (-L / 2) FHat x =
          ∫ v in (-L / 2)..(-L / 2 + L), star (g v) * FHat v := by
        have hlift : (fun x : AddCircle L ↦
            star (AddCircle.liftIoc L (-L / 2) g x) * AddCircle.liftIoc L (-L / 2) FHat x) =
            AddCircle.liftIoc L (-L / 2) (fun v : ℝ ↦ star (g v) * FHat v) := by
          ext x; induction x using QuotientAddGroup.induction_on with | H v => rfl
        rw [hlift, AddCircle.integral_liftIoc_eq_intervalIntegral]
      rw [h1, AddCircle.integral_haarAddCircle, Complex.real_smul, one_div, h2,
        show -L / 2 + L = L / 2 by ring, intervalIntegral.integral_of_le hab.le,
        ← integral_indicator measurableSet_Ioc,
        (isBandlimitedHalfN_iff.mp hf).eq_paleyWienerExt_of_continuous hf_cont t,
        Lp.paleyWienerExt_apply, ← integral_indicator measurableSet_Icc, ← neg_div]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [Lp.isPaleyWiener_iff.mp (isBandlimitedHalfN_iff.mp hf).lp_isPaleyWiener]
        with v hv
      by_cases hvN : v ∈ Icc (-N / 2) (N / 2)
      · have hvL : v ∈ Ioc (-L / 2) (L / 2) := ⟨by linarith [hvN.1], by linarith [hvN.2]⟩
        rw [Set.indicator_of_mem hvL, Set.indicator_of_mem hvN]
        dsimp only [g]
        rw [freqWindow_eq_one_of_abs_le (abs_le.mpr ⟨by linarith [hvN.1], by linarith [hvN.2]⟩),
          Complex.ofReal_one, one_mul, Complex.star_def, ← Complex.exp_conj, mul_comm]
        congr 2; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      · have hgt : N / 2 < |v| := by
          rw [mem_Icc] at hvN; by_contra hle; push Not at hle
          have hm := abs_le.mp hle; exact hvN ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [Set.indicator_of_notMem hvN]
        by_cases hvL : v ∈ Ioc (-L / 2) (L / 2)
        · rw [Set.indicator_of_mem hvL]; dsimp only [FHat]; rw [hv hgt, mul_zero]
        · rw [Set.indicator_of_notMem hvL]
    have hmul := hinner.mul_left (L : ℂ)
    rw [innerSL_apply_apply, hinner_val] at hmul
    convert hmul using 1
    · ext k; rw [hg_coeff k, fourierCoeffOn_fourierTransform_neg hL_pos hNL hf_cont hf k]
      push_cast; field_simp [hL_pos.ne']
    · push_cast; field_simp [hL_pos.ne']
  have habs_bound : ∀ (t : ℝ) (k : ℤ),
      ‖f ((k : ℝ) / L) *
        (((1 / L) * invFourierWindow L (freqWindow N L χ) (t - (k : ℝ) / L) : ℝ) : ℂ)‖ ≤
      ‖f ((k : ℝ) / L)‖ := fun t k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / L)]
    exact mul_le_of_le_one_right (norm_nonneg _) <|
      (mul_le_mul_of_nonneg_left (abs_invFourierWindow_lt hN hNL hχ _).le (by positivity)).trans_eq
        (one_div_mul_cancel hL_pos.ne')
  refine ⟨hpointwise, fun t ↦ hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (habs_bound t), ?_⟩
  have h_exhaust : Tendsto (fun T : ℕ ↦ Finset.Icc (-(T : ℤ)) (T : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun s ↦ ⟨s.sup Int.natAbs, fun T hT k hk ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
    have hle : ((k.natAbs : ℤ)) ≤ (T : ℤ) := Int.ofNat_le.mpr (le_trans (Finset.le_sup hk) hT)
    rwa [Int.natCast_natAbs] at hle
  have htail_zero : Tendsto
      (fun T : ℕ ↦ (∑' k : ℤ, ‖f ((k : ℝ) / L)‖) -
        ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖f ((k : ℝ) / L)‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' k : ℤ, ‖f ((k : ℝ) / L)‖)).sub
      (hsum.hasSum.comp h_exhaust)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [htail_zero.eventually (Iio_mem_nhds hε)] with T hT t
  rw [dist_eq_norm, ← (hpointwise t).tsum_eq, freqRegPartialSum_apply]
  let a : ℤ → ℂ := fun k ↦
    f ((k : ℝ) / L) *
      (((1 / L) * invFourierWindow L (freqWindow N L χ) (t - (k : ℝ) / L) : ℝ) : ℂ)
  have ha_sum : Summable a :=
    Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (habs_bound t))
  rw [show (∑' k : ℤ, a k) - ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), a k =
      ∑' x : ↑((Finset.Icc (-(T : ℤ)) (T : ℤ) : Set ℤ)ᶜ), a x by
    rw [← ha_sum.sum_add_tsum_compl (s := Finset.Icc (-(T : ℤ)) (T : ℤ))]; ring]
  calc ‖∑' x : ↑((Finset.Icc (-(T : ℤ)) (T : ℤ) : Set ℤ)ᶜ), a x‖
      ≤ ∑' x : ↑((Finset.Icc (-(T : ℤ)) (T : ℤ) : Set ℤ)ᶜ), ‖a x‖ :=
        norm_tsum_le_tsum_norm (ha_sum.subtype _).norm
    _ ≤ ∑' x : ↑((Finset.Icc (-(T : ℤ)) (T : ℤ) : Set ℤ)ᶜ), ‖f ((x : ℝ) / L)‖ :=
        Summable.tsum_le_tsum (fun x ↦ habs_bound t x) (ha_sum.subtype _).norm (hsum.subtype _)
    _ = (∑' k : ℤ, ‖f ((k : ℝ) / L)‖) -
          ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖f ((k : ℝ) / L)‖ := by
        rw [← hsum.sum_add_tsum_compl (s := Finset.Icc (-(T : ℤ)) (T : ℤ))]; ring
    _ < ε := hT

/-! ### 4. Convergence Rate for `ψ_lin` (`Theorem Thm:convregulpsi`) & Benchmark Function -/

/-- Pointwise quadratic decay of the scaled linear window kernel `(1 / L) * ψ_lin(x)` for
`x ≠ 0` (`Theorem Thm:convregulpsi`). -/
theorem abs_linTimeWindow_div_L_le {N L lam x : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) (hx : x ≠ 0) :
    |(1 / L) * linTimeWindow N L x| ≤ 2 / (L * N * lam * Real.pi ^ 2 * x ^ 2) := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hLN : 0 < L - N := by rw [hL]; nlinarith
  have habs_x : 0 < |x| := abs_pos.mpr hx
  rw [linTimeWindow_apply, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / L), abs_of_pos (by positivity : 0 < (N + L) / 2),
    Real.sinc_of_ne_zero (by positivity), Real.sinc_of_ne_zero (by positivity), abs_div, abs_div]
  have hs1 : |Real.sin (((N + L) / 2) * Real.pi * x)| / |((N + L) / 2) * Real.pi * x| ≤
      1 / (((N + L) / 2) * Real.pi * |x|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (N + L) / 2), abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hs2 : |Real.sin (((L - N) / 2) * Real.pi * x)| / |((L - N) / 2) * Real.pi * x| ≤
      1 / (((L - N) / 2) * Real.pi * |x|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (L - N) / 2), abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  calc (1 / L) * (((N + L) / 2) *
        (|Real.sin (((N + L) / 2) * Real.pi * x)| / |((N + L) / 2) * Real.pi * x|) *
        (|Real.sin (((L - N) / 2) * Real.pi * x)| / |((L - N) / 2) * Real.pi * x|))
      ≤ (1 / L) * (((N + L) / 2) * (1 / (((N + L) / 2) * Real.pi * |x|)) *
          (1 / (((L - N) / 2) * Real.pi * |x|))) := by gcongr
    _ = 2 / (L * N * lam * Real.pi ^ 2 * x ^ 2) := by
        rw [hL, show x ^ 2 = |x| * |x| by rw [← sq, sq_abs]]
        field_simp [hN.ne', hlam.ne', (by linarith : 1 + lam ≠ 0),
          (by linarith : 2 + lam ≠ 0), Real.pi_ne_zero, hx]
        ring

private lemma tsum_rpow_tail_le {L : ℝ} {T m : ℕ} (hTL : L < (T : ℝ)) (hm : 2 ≤ m) :
    Summable (fun n : ℕ ↦ 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) ∧
      ((∑' n : ℕ, 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) ≤
        ((T : ℝ) - L) ^ (1 - 2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hint_fn : ∀ a b : ℝ, (T : ℝ) ≤ a → a ≤ b →
      IntervalIntegrable (fun u : ℝ ↦ (u - L) ^ (-(2 * (m : ℝ)))) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (by linarith [hu.1])
  have hstep : ∀ n : ℕ, 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m) ≤
      ∫ u in (n + T : ℝ)..(n + T + 1 : ℝ), (u - L) ^ (-(2 * (m : ℝ))) := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [show 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m) =
      ∫ _ in (n + T : ℝ)..(n + T + 1 : ℝ), (1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) by simp]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hint_fn _ _ (by linarith) (by linarith)) fun u hu ↦ ?_
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith), Nat.cast_mul, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (by linarith [hu.2]) (by linarith)
  have hpart : ∀ M : ℕ, (∑ n ∈ Finset.range M, 1 / ((n + T + 1 : ℝ) - L) ^ (2 * m)) ≤
      ((T : ℝ) - L) ^ (1 - 2 * (m : ℝ)) / (2 * (m : ℝ) - 1) := by
    intro M
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hadj : (∑ n ∈ Finset.range M,
          ∫ u in (n + T : ℝ)..(n + T + 1 : ℝ), (u - L) ^ (-(2 * (m : ℝ)))) =
        ∫ u in (T : ℝ)..(T + M : ℝ), (u - L) ^ (-(2 * (m : ℝ))) := by
      have htele := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u : ℝ ↦ (u - L) ^ (-(2 * (m : ℝ)))) (a := fun n : ℕ ↦ (n + T : ℝ))
        (n := M) fun k _ ↦ by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          exact hint_fn (k + T : ℝ) ((k + 1 : ℕ) + T : ℝ) (by linarith) (by push_cast; linarith)
      convert htele using 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_; push_cast; ring
      · push_cast; ring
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

private lemma discrete_cauchy_schwarz {ι : Type*} (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (hu2 : Summable (fun i ↦ u i ^ 2)) (hv2 : Summable (fun i ↦ v i ^ 2)) :
    Summable (fun i ↦ u i * v i) ∧
      (∑' i : ι, u i * v i) ≤ Real.sqrt (∑' i : ι, u i ^ 2) * Real.sqrt (∑' i : ι, v i ^ 2) := by
  have hfin : ∀ s : Finset ι,
      (∑ i ∈ s, u i * v i) ≤ Real.sqrt (∑' i : ι, u i ^ 2) * Real.sqrt (∑' i : ι, v i ^ 2) := by
    intro s
    rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans <|
      mul_le_mul (hu2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (hv2.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨summable_of_sum_le (fun i ↦ mul_nonneg (hu i) (hv i)) hfin,
    Real.tsum_le_of_sum_le (fun i ↦ mul_nonneg (hu i) (hv i)) hfin⟩

/-- General algebraic truncation error bound on `[-1, 1]` for any frequency window kernel
satisfying `|(1/L) ψ(x)| ≤ C / (L^m |x|^m)`. -/
theorem freqReg_truncation_error_of_decay {N L C : ℝ} {m : ℕ} (hm : 2 ≤ m) (hL : 0 < L)
    (hNL : N < L) (hC : 0 ≤ C) {ψ : ℝ → ℝ}
    (hdecay : ∀ x : ℝ, x ≠ 0 → |(1 / L) * ψ x| ≤ C / (L ^ m * |x| ^ m))
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f)
    (hrep : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      f ((k : ℝ) / L) * (((1 / L) * ψ (t - (k : ℝ) / L) : ℝ) : ℂ)) (f t)) :
    (∀ T : ℕ, L < (T : ℝ) → ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖f t - freqRegPartialSum L T ψ f t‖ ≤
        Real.sqrt (2 * L / (2 * (m : ℝ) - 1)) * C *
          ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2)) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) ∧
      Tendsto (fun T : ℕ ↦ sSup ((fun t : ℝ ↦ ‖f t - freqRegPartialSum L T ψ f t‖) '' Icc (-1) 1))
        atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hparseval := oversampled_parseval hL hNL hf_cont hf
  have hrate : ∀ (T : ℕ) (hTL : L < (T : ℝ)) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      ‖f t - freqRegPartialSum L T ψ f t‖ ≤
        Real.sqrt (2 * L / (2 * (m : ℝ) - 1)) * C *
          ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2)) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by
    intro T hTL t ht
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
      intro x
      have hpos_gap : 0 < (x.1.natAbs : ℝ) - L := by linarith [htail_k x, hTL]
      have hx_ne : t - (x.1 : ℝ) / L ≠ 0 := fun h0 ↦ by
        have hpos := lt_of_lt_of_le hpos_gap (hgap x); rw [h0, abs_zero, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hd2 : |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ≤ C / ((x.1.natAbs : ℝ) - L) ^ m := by
        calc |(1 / L) * ψ (t - (x.1 : ℝ) / L)|
            ≤ C / (L ^ m * |t - (x.1 : ℝ) / L| ^ m) := hdecay _ hx_ne
          _ = C / (L * |t - (x.1 : ℝ) / L|) ^ m := by rw [mul_pow]
          _ ≤ C / ((x.1.natAbs : ℝ) - L) ^ m := by gcongr; exact hgap x
      dsimp only [g]
      rw [show ((x.1.natAbs - (T + 1) : ℕ) : ℝ) + T + 1 = (x.1.natAbs : ℝ) by
        rw [Nat.cast_sub (htail_nat x)]; push_cast; ring]
      calc |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2
          ≤ (C / ((x.1.natAbs : ℝ) - L) ^ m) ^ 2 := by gcongr
        _ = C ^ 2 * (1 / ((x.1.natAbs : ℝ) - L) ^ (2 * m)) := by
            rw [div_pow, ← pow_mul, mul_comm m 2]; ring
    obtain ⟨hg_sum_base, hg_tsum_base⟩ := tsum_rpow_tail_le hTL hm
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
    obtain ⟨hcs_sum, hcs_tsum⟩ := discrete_cauchy_schwarz
      (fun x : S ↦ ‖f ((x.1 : ℝ) / L)‖) (fun x : S ↦ |(1 / L) * ψ (t - (x.1 : ℝ) / L)|)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ abs_nonneg _) hu_sum hv_sum
    have ha_sub_norm : Summable (fun x : S ↦ ‖a x.1‖) := by
      convert hcs_sum using 1
      ext x; dsimp only [a]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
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
              Real.sqrt_eq_rpow (((T : ℝ) - L) ^ (1 - 2 * (m : ℝ))),
              ← Real.rpow_mul (by linarith)]
            congr 2; ring
    have hsqrt_u : Real.sqrt (∑' x : S, ‖f ((x.1 : ℝ) / L)‖ ^ 2) ≤
        Real.sqrt L * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) :=
      (Real.sqrt_le_sqrt hu_tsum).trans_eq (Real.sqrt_mul hL.le _)
    calc ‖∑' x : S, a x.1‖
        ≤ ∑' x : S, ‖a x.1‖ := norm_tsum_le_tsum_norm ha_sub_norm
      _ = ∑' x : S, ‖f ((x.1 : ℝ) / L)‖ * |(1 / L) * ψ (t - (x.1 : ℝ) / L)| := by
          congr 1; ext x; dsimp only [a]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑' x : S, ‖f ((x.1 : ℝ) / L)‖ ^ 2) *
            Real.sqrt (∑' x : S, |(1 / L) * ψ (t - (x.1 : ℝ) / L)| ^ 2) := hcs_tsum
      _ ≤ (Real.sqrt L * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) *
            (Real.sqrt (2 / (2 * (m : ℝ) - 1)) * C *
              ((T : ℝ) - L) ^ (-((2 * (m : ℝ) - 1) / 2))) :=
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
  filter_upwards [eventually_gt_atTop ⌈L⌉₊] with T hT
  have hTL : L < (T : ℝ) := lt_of_le_of_lt (Nat.le_ceil L) (Nat.cast_lt.mpr hT)
  refine csSup_le ⟨‖f 0 - freqRegPartialSum L T ψ f 0‖, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hrate T hTL t ht).trans_eq (by dsimp only [K]; ring)

/-- Truncation error bound and uniform convergence on `[-1, 1]` for the linear frequency window
(`Theorem Thm:convregulpsi`). -/
theorem linFreqWindow_truncation_error {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandlimitedHalfN N f) (hsum : Summable (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖)) :
    (∀ T : ℕ, L < (T : ℝ) → ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖f t - freqRegPartialSum L T (linTimeWindow N L) f t‖ ≤
        Real.sqrt (2 * L / 3) * (2 * (1 + lam) / (Real.pi ^ 2 * lam)) *
          ((T : ℝ) - L) ^ (-(3 : ℝ) / 2) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) ∧
      Tendsto (fun T : ℕ ↦
          sSup ((fun t : ℝ ↦ ‖f t - freqRegPartialSum L T (linTimeWindow N L) f t‖) '' Icc (-1) 1))
        atTop (𝓝 0) := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  have hrep : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      f ((k : ℝ) / L) * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)) (f t) := by
    intro t
    convert (freqWindow_series_representation hN hlam hL hf_cont hf hsum
      (isFreqWindow_lin hNL)).1 t using 1
    ext k; rw [← linFreqWindow_eq_freqWindow N L, invFourierWindow_linFreqWindow hN hNL]
  have hdecay : ∀ x : ℝ, x ≠ 0 →
      |(1 / L) * linTimeWindow N L x| ≤
        (2 * (1 + lam) / (Real.pi ^ 2 * lam)) / (L ^ 2 * |x| ^ 2) := fun x hx ↦
    (abs_linTimeWindow_div_L_le hN hlam hL hx).trans_eq <| by
      rw [hL, sq_abs]
      field_simp [hN.ne', hlam.ne', (by linarith : 1 + lam ≠ 0), Real.pi_ne_zero, hx]
  have hmain := freqReg_truncation_error_of_decay (by norm_num : 2 ≤ 2) hL_pos hNL
    (by positivity) hdecay hf_cont hf hrep
  convert hmain using 4; norm_num

/-- The normalized `sinc` benchmark function `f(t) = √N sinc(N π t)` lies in `𝓑_{N/2}(ℝ)` and
has unit `L²(ℝ)` norm (`Example ex:visualization_frequency_window`). -/
theorem sinc_normalized_isBandlimited_and_norm {N : ℝ} (hN : 0 < N) :
    IsBandlimitedHalfN N (fun t : ℝ ↦ ((Real.sqrt N * Real.sinc (N * Real.pi * t) : ℝ) : ℂ)) ∧
      ∫ t : ℝ, ‖((Real.sqrt N * Real.sinc (N * Real.pi * t) : ℝ) : ℂ)‖ ^ 2 = 1 := by
  have hint_sinc : ∫ t : ℝ, (Real.sinc (N * Real.pi * t)) ^ 2 = 1 / N := by
    rw [Measure.integral_comp_mul_left (fun x : ℝ ↦ (Real.sinc x) ^ 2) (N * Real.pi),
      MeasureTheory.integral_sinc_sq, abs_of_pos (inv_pos.mpr (by positivity)), smul_eq_mul]
    field_simp [hN.ne', Real.pi_ne_zero]
  have hnorm : ∫ t : ℝ, ‖((Real.sqrt N * Real.sinc (N * Real.pi * t) : ℝ) : ℂ)‖ ^ 2 = 1 := by
    rw [show (fun t : ℝ ↦ ‖((Real.sqrt N * Real.sinc (N * Real.pi * t) : ℝ) : ℂ)‖ ^ 2) =
        fun t : ℝ ↦ N * (Real.sinc (N * Real.pi * t)) ^ 2 by
      ext t; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hN.le],
      integral_const_mul, hint_sinc, mul_one_div_cancel hN.ne']
  refine ⟨?_, hnorm⟩
  rw [isBandlimitedHalfN_iff]
  let g : ℝ → ℂ := (Icc (-N / 2) (N / 2)).indicator (fun _ : ℝ ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ))
  have hg_mem : MemLp g 2 volume := by
    have hint : Integrable g volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hsq : Integrable ((Icc (-N / 2) (N / 2)).indicator (fun _ : ℝ ↦ (1 / N : ℝ))) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr
      (hsq.congr (.of_forall fun ξ ↦ ?_))
    by_cases hξ : ξ ∈ Icc (-N / 2) (N / 2)
    · dsimp only [g]
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_nonneg (Real.sqrt_nonneg N), inv_pow, Real.sq_sqrt hN.le, one_div]
    · dsimp only [g]
      rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, norm_zero, sq, mul_zero]
  let fHat : Lp ℂ 2 volume := hg_mem.toLp g
  let fLp : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm fHat
  have hfpw : Lp.IsPaleyWiener (N / 2) fLp := by
    rw [Lp.isPaleyWiener_iff, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
    filter_upwards [hg_mem.coeFn_toLp] with ξ hξ hlt
    rw [hξ]; dsimp only [g]
    rw [Set.indicator_of_notMem]
    intro hmem
    have : |ξ| ≤ N / 2 := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    linarith
  have hext_eq : ∀ t : ℝ, Lp.paleyWienerExt (N / 2) fLp (t : ℂ) =
      ((Real.sqrt N * Real.sinc (N * Real.pi * t) : ℝ) : ℂ) := by
    intro t
    rw [Lp.paleyWienerExt_apply, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply,
      show ∫ ξ in Icc (-(N / 2)) (N / 2),
        (fHat : ℝ → ℂ) ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
          ∫ ξ in (-N / 2)..(N / 2), Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) by
        rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
          ← integral_const_mul, ← integral_indicator measurableSet_Icc,
          ← integral_indicator measurableSet_Icc, ← neg_div]
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
        by_cases hmem : ξ ∈ Icc (-N / 2) (N / 2)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hξ]; dsimp only [g]
          rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]]
    by_cases ht : t = 0
    · subst ht
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, mul_one, Real.sinc_zero]
      rw [Complex.real_smul, mul_one, show N / 2 - -N / 2 = N by ring,
        ← Complex.ofReal_mul, inv_mul_eq_div, Real.div_sqrt]
    · rw [integral_exp_mul_complex (a := -N / 2) (b := N / 2) (by simp [Real.pi_ne_zero, ht]),
        show (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((N / 2 : ℝ) : ℂ)) -
              Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((-N / 2 : ℝ) : ℂ))) /
            (2 * Real.pi * Complex.I * (t : ℂ)) =
            ((N * Real.sinc (N * Real.pi * t) : ℝ) : ℂ) by
          rw [show 2 * Real.pi * Complex.I * (t : ℂ) * ((N / 2 : ℝ) : ℂ) =
                ((N * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            show 2 * Real.pi * Complex.I * (t : ℂ) * ((-N / 2 : ℝ) : ℂ) =
                ((- (N * Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
            Real.sinc_of_ne_zero (by positivity : N * Real.pi * t ≠ 0),
            Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sin]
          push_cast
          have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
          field_simp [Real.pi_ne_zero, ht, Complex.I_ne_zero, hN_ne]; ring,
        ← Complex.ofReal_mul, ← mul_assoc, inv_mul_eq_div, Real.div_sqrt]
  exact hfpw.isPaleyWiener_coeFn.of_ae_eq
    (hfpw.coeFn_ae_eq_paleyWienerExt.trans (.of_forall hext_eq))

end Papers.arxiv_2306_17594

