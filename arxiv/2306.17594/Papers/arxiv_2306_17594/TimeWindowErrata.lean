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

public import Papers.arxiv_2306_17594.TimeWindowError

import PaperLib.Analysis.Fourier.BandLimited
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# Section 4 Source-Errata Counterexamples
(`Theorem:error-Rmf`, `Thm:error-sinhregShannon`)

Explicit counterexamples certifying the two Section 4 errata in Melanie Kircheis, Daniel Potts,
and Manfred Tasche, *On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`),
under standard Lean axioms:

1. `theorem_error_Rmf_counterexample`: disproves the unadjusted `E₁ + E₂` error claim of
   `\label{Theorem:error-Rmf}` (which omits the `j ≠ 0` aliasing tail) using the tent window
   `φ(t) = max 0 (1 - |t|) ∈ Φ_{2/2}` (`N = 1`, `L = 2`, `m = 2`, `E₂ = 0`, `E₁ < 0.1705`) and
   `f(t) = sinc(π (t - 1/4)) ∈ 𝓑_{1/2}(ℝ)` (`‖f‖_{L²(ℝ)} = 1`) evaluated at `t = 1/4`, where
   `‖f(1/4) - (R_{φ, 2} f)(1/4)‖ = 1 - 52 √2 / (9 π²) > 0.1720 > E₁ + E₂`.
2. `counterexample_thm_error_sinhregShannon`: disproves the unit prefactor `1` in
   `\label{Thm:error-sinhregShannon}` using `N = 1`,
   `λ = 50`, `L = 51`, `m = 2`, `f = testBandlimitedFn 1`, and `t = 1 / 102`, where
   `‖f(1/102) - (R_{sinh, 2} f)(1/102)‖ > 0.004 > e^{-100 π / 51} = √N e^{-m π λ / (1 + λ)}`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. Elementary Polynomial Bounds for `sin` -/

private lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun y ↦ Real.cos y + y ^ 2 / 2 - y ^ 4 / 24
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (-Real.sin y + y - y ^ 3 / 6) y := by
    intro y
    have h1 := Real.hasDerivAt_cos y
    have h2 := (hasDerivAt_pow 2 y).div_const 2
    have h4 := (hasDerivAt_pow 4 y).div_const 24
    refine ((h1.add h2).sub h4).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hg_anti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont.continuousOn
      (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hg_deriv y).deriv]
        have hy' : 0 ≤ y := interior_subset hy
        linarith [Real.sin_ge_sub_cube hy'])
  have hle : g x ≤ g 0 := hg_anti (le_refl 0) hx hx
  dsimp only [g] at hle
  norm_num at hle
  linarith

private lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let h : ℝ → ℝ := fun y ↦ Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120)
  have hh_cont : Continuous h := by fun_prop
  have hh_deriv : ∀ y : ℝ, HasDerivAt h (Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)) y := by
    intro y
    have h1 := Real.hasDerivAt_sin y
    have h2 := hasDerivAt_id y
    have h3 := (hasDerivAt_pow 3 y).div_const 6
    have h5 := (hasDerivAt_pow 5 y).div_const 120
    refine (h1.sub ((h2.sub h3).add h5)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hh_anti : AntitoneOn h (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hh_cont.continuousOn
      (fun y _ ↦ (hh_deriv y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hh_deriv y).deriv]
        have hy' : 0 ≤ y := interior_subset hy
        linarith [cos_le_poly4 hy'])
  have hle : h x ≤ h 0 := hh_anti (le_refl 0) hx hx
  dsimp only [h] at hle
  norm_num at hle
  linarith

private lemma poly5_monotoneOn :
    MonotoneOn (fun y : ℝ ↦ y - y ^ 3 / 6 + y ^ 5 / 120) (Icc 0 (158 / 100)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
    (fun y _ ↦ by fun_prop) fun y hy ↦ ?_
  rw [interior_Icc] at hy
  have hd : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120)
      (1 - y ^ 2 / 2 + y ^ 4 / 24) y := by
    have h1 := hasDerivAt_id y
    have h3 := (hasDerivAt_pow 3 y).div_const 6
    have h5 := (hasDerivAt_pow 5 y).div_const 120
    refine ((h1.sub h3).add h5).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  rw [hd.deriv]
  have hy2 : y ^ 2 ≤ (158 / 100 : ℝ) ^ 2 := by nlinarith [hy.1, hy.2]
  have hid : 1 - y ^ 2 / 2 + y ^ 4 / 24 = ((6 - y ^ 2) ^ 2 - 12) / 24 := by ring
  rw [hid]
  have h6 : (35 / 10 : ℝ) ≤ 6 - y ^ 2 := by nlinarith
  have hsq : (12 : ℝ) ≤ (6 - y ^ 2) ^ 2 := by nlinarith
  linarith

/-! ### 2. Counterexample to Unadjusted `\label{Theorem:error-Rmf}` -/

private def tentWindow (t : ℝ) : ℝ := max 0 (1 - |t|)

private lemma tentWindow_isTimeWindow : IsTimeWindow 2 2 tentWindow := by
  rw [isTimeWindow_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [tentWindow]
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    linarith [abs_nonneg t]
  · intro t ht
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num] at ht
    dsimp only [tentWindow]
    exact max_eq_left (by linarith)
  · intro t; dsimp only [tentWindow]; simp only [abs_neg]
  · exact (continuous_const.max (continuous_const.sub continuous_abs)).continuousOn
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp only [tentWindow]
    rw [abs_of_nonneg ht₁.1, abs_of_nonneg ht₂.1]
    exact max_le_max le_rfl (by linarith)
  · dsimp only [tentWindow]; norm_num

private lemma tentWindow_fourierTransform (u : ℝ) :
    (∫ s : ℝ, tentWindow s * Real.cos (2 * Real.pi * u * s)) = (Real.sinc (Real.pi * u)) ^ 2 := by
  have hind : (fun s : ℝ ↦ tentWindow s * Real.cos (2 * Real.pi * u * s)) =
      Set.indicator (Icc (-1) 1)
        (fun s : ℝ ↦ (1 - |s|) * Real.cos (2 * Real.pi * u * s)) := by
    ext s
    rw [Set.indicator_apply]
    dsimp only [tentWindow]
    split_ifs with hs
    · have habs : |s| ≤ 1 := abs_le.mpr hs
      rw [max_eq_right (by linarith)]
    · have hgt : 1 < |s| := lt_of_not_ge fun hle ↦ hs (abs_le.mp hle)
      rw [max_eq_left (by linarith), zero_mul]
  rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hcont : Continuous (fun s : ℝ ↦ (1 - |s|) * Real.cos (2 * Real.pi * u * s)) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0)
    (hcont.intervalIntegrable (μ := volume) 0 1)).symm
  have hleft : (∫ s in (-1 : ℝ)..0, (1 - |s|) * Real.cos (2 * Real.pi * u * s)) =
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (2 * Real.pi * u * s) := by
    have hcomp := (intervalIntegral.integral_comp_neg
      (fun s : ℝ ↦ (1 - |s|) * Real.cos (2 * Real.pi * u * s)) (a := (0 : ℝ)) (b := 1)).symm
    simp only [neg_zero] at hcomp
    rw [hcomp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [abs_neg, abs_of_nonneg hs.1, mul_neg, Real.cos_neg]
  have hright : (∫ s in (0 : ℝ)..1, (1 - |s|) * Real.cos (2 * Real.pi * u * s)) =
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (2 * Real.pi * u * s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [abs_of_nonneg hs.1]
  rw [hsplit, hleft, hright, ← two_mul]
  by_cases hu : u = 0
  · subst hu
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s := by
      intro s _
      refine ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  · have hc_ne : 2 * Real.pi * u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦
          (1 - x) * Real.sin (2 * Real.pi * u * x) / (2 * Real.pi * u) -
            Real.cos (2 * Real.pi * u * x) / (2 * Real.pi * u) ^ 2)
          ((1 - s) * Real.cos (2 * Real.pi * u * s)) s := by
      intro s _
      have harg : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * u * x) (2 * Real.pi * u) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi * u)
      have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * u * x))
          (Real.cos (2 * Real.pi * u * s) * (2 * Real.pi * u)) s :=
        (Real.hasDerivAt_sin (2 * Real.pi * u * s)).comp s harg
      have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * u * x))
          (-Real.sin (2 * Real.pi * u * s) * (2 * Real.pi * u)) s :=
        (Real.hasDerivAt_cos (2 * Real.pi * u * s)).comp s harg
      have h1s : HasDerivAt (fun x : ℝ ↦ (1 - x) : ℝ → ℝ) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hmul := (h1s.fun_mul hsin).div_const (2 * Real.pi * u)
      have hsub := hmul.sub (hcos.div_const ((2 * Real.pi * u) ^ 2))
      refine hsub.congr_deriv ?_
      field_simp [hc_ne]
      ring
    have hcont_r : Continuous (fun s : ℝ ↦ (1 - s) * Real.cos (2 * Real.pi * u * s)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_r.intervalIntegrable 0 1)]
    have hpiu : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
    rw [Real.sinc_of_ne_zero hpiu, div_pow]
    have hcos_two : Real.cos (2 * Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u) ^ 2 := by
      rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
    simp only [sub_self, zero_mul, zero_div, sub_zero, mul_one, mul_zero,
      Real.cos_zero, Real.sin_zero]
    rw [hcos_two]
    field_simp [hc_ne, hpiu]
    ring

private lemma integrable_sinc_pi_sq :
    Integrable (fun u : ℝ ↦ (Real.sinc (Real.pi * u)) ^ 2) volume := by
  have hsinc : Integrable (fun x : ℝ ↦ Real.sinc x ^ 2) volume :=
    MeasureTheory.memLp_two_sinc.integrable_sq
  exact (MeasureTheory.integrable_comp_mul_left_iff (fun x : ℝ ↦ Real.sinc x ^ 2)
    Real.pi_ne_zero).mpr hsinc

private lemma sinc_pi_sq_integral_full :
    (∫ u : ℝ, (Real.sinc (Real.pi * u)) ^ 2) = 1 := by
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun x : ℝ ↦ (Real.sinc x) ^ 2) Real.pi
  rw [hcomp, smul_eq_mul, MeasureTheory.integral_sinc_sq,
    abs_of_pos (inv_pos.mpr Real.pi_pos), inv_mul_cancel₀ Real.pi_ne_zero]

private lemma one_sub_integral_sinc_pi_sq_neg_one_one_le :
    1 - (∫ u in (-1 : ℝ)..1, (Real.sinc (Real.pi * u)) ^ 2) ≤ 1 / Real.pi ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ (Real.sinc (Real.pi * u)) ^ 2
  have hg_cont : Continuous g :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    dsimp only [g]; rw [mul_neg, Real.sinc_neg]
  have tail_le : ∀ R : ℝ, 1 ≤ R →
      (∫ u in (-R)..R, g u) - (∫ u in (-1 : ℝ)..1, g u) ≤
        (1 / Real.pi ^ 2) * (1 + 1 / (2 * Real.pi * R ^ 2) + 1 / (2 * Real.pi ^ 2 * R ^ 3)) := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-R) (-1))
      (hg_cont.intervalIntegrable (μ := volume) (-1) 1)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-R) 1)
      (hg_cont.intervalIntegrable (μ := volume) 1 R)).symm
    have hleft : (∫ u in (-R)..(-1 : ℝ), g u) = ∫ u in (1 : ℝ)..R, g u := by
      have hcomp := (intervalIntegral.integral_comp_neg g (a := (1 : ℝ)) (b := R)).symm
      rw [hcomp]
      exact intervalIntegral.integral_congr fun u _ ↦ hg_even u
    have hdiff_eq : (∫ u in (-R)..R, g u) - (∫ u in (-1 : ℝ)..1, g u) =
        2 * ∫ u in (1 : ℝ)..R, g u := by
      linarith
    rw [hdiff_eq]
    have h2g : (2 : ℝ) * ∫ u in (1 : ℝ)..R, g u =
        (1 / Real.pi ^ 2) *
          ((1 - 1 / R) - ∫ u in (1 : ℝ)..R, Real.cos (2 * Real.pi * u) / u ^ 2) := by
      have hu_ne : ∀ u ∈ uIcc (1 : ℝ) R, u ≠ 0 := fun u hu ↦ by
        rw [uIcc_of_le hR] at hu; linarith [hu.1]
      have hinv2_int : IntervalIntegrable (fun u : ℝ ↦ 1 / u ^ 2) volume 1 R :=
        (continuousOn_const.div (continuous_pow 2).continuousOn
          (fun u hu ↦ pow_ne_zero 2 (hu_ne u hu))).intervalIntegrable
      have hcos2_int : IntervalIntegrable
          (fun u : ℝ ↦ Real.cos (2 * Real.pi * u) / u ^ 2) volume 1 R :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuous_pow 2).continuousOn
          (fun u hu ↦ pow_ne_zero 2 (hu_ne u hu))).intervalIntegrable
      have hcongr_g : 2 * ∫ u in (1 : ℝ)..R, g u =
          (1 / Real.pi ^ 2) *
            ∫ u in (1 : ℝ)..R, (1 / u ^ 2 - Real.cos (2 * Real.pi * u) / u ^ 2) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hR] at hu
        have hu0 : u ≠ 0 := by linarith [hu.1]
        have hpiu : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu0
        dsimp only [g]
        rw [Real.sinc_of_ne_zero hpiu, div_pow]
        have hct : 1 - Real.cos (2 * Real.pi * u) = 2 * Real.sin (Real.pi * u) ^ 2 := by
          have := Real.cos_two_mul (Real.pi * u)
          have h1 := Real.sin_sq_add_cos_sq (Real.pi * u)
          rw [show 2 * (Real.pi * u) = 2 * Real.pi * u by ring] at this
          linarith
        field_simp [Real.pi_ne_zero, hu0]
        nlinarith [hct]
      have hinv2_val : ∫ u in (1 : ℝ)..R, (1 : ℝ) / u ^ 2 = 1 - 1 / R := by
        have hd : ∀ u ∈ uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / u ^ 2) u := by
          intro u hu
          have hu0 := hu_ne u hu
          refine ((hasDerivAt_const u (-1 : ℝ)).fun_div (hasDerivAt_id u) hu0).congr_deriv ?_
          simp only [id_eq]; field_simp [hu0]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hinv2_int]
        norm_num; ring
      rw [hcongr_g, intervalIntegral.integral_sub hinv2_int hcos2_int, hinv2_val]
    have hcos2_lb : -(1 / (2 * Real.pi * R ^ 2)) - 1 / (2 * Real.pi ^ 2 * R ^ 3) ≤
        ∫ u in (1 : ℝ)..R, Real.cos (2 * Real.pi * u) / u ^ 2 := by
      have hu_ne : ∀ u ∈ uIcc (1 : ℝ) R, u ≠ 0 := fun u hu ↦ by
        rw [uIcc_of_le hR] at hu; linarith [hu.1]
      have h1_int : IntervalIntegrable
          (fun u : ℝ ↦ Real.cos (2 * Real.pi * u) / u ^ 2) volume 1 R :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuous_pow 2).continuousOn
          (fun u hu ↦ pow_ne_zero 2 (hu_ne u hu))).intervalIntegrable
      have h2_int : IntervalIntegrable
          (fun u : ℝ ↦ Real.sin (2 * Real.pi * u) / (Real.pi * u ^ 3)) volume 1 R :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuous_const.mul (continuous_pow 3)).continuousOn
          (fun u hu ↦ mul_ne_zero Real.pi_ne_zero (pow_ne_zero 3 (hu_ne u hu)))).intervalIntegrable
      have hd1 : ∀ u ∈ uIcc (1 : ℝ) R,
          HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi * x ^ 2))
            (Real.cos (2 * Real.pi * u) / u ^ 2 -
              Real.sin (2 * Real.pi * u) / (Real.pi * u ^ 3)) u := by
        intro u hu
        have hu0 := hu_ne u hu
        have harg : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) u := by
          simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
        have hnum : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x))
            (Real.cos (2 * Real.pi * u) * (2 * Real.pi)) u :=
          (Real.hasDerivAt_sin (2 * Real.pi * u)).comp u harg
        have hden : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x ^ 2) (4 * Real.pi * u) u := by
          refine ((hasDerivAt_pow 2 u).const_mul (2 * Real.pi)).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        refine (hnum.fun_div hden (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
          (pow_ne_zero 2 hu0))).congr_deriv ?_
        field_simp [Real.pi_ne_zero, hu0]; ring
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (h1_int.sub h2_int)
      rw [intervalIntegral.integral_sub h1_int h2_int] at hftc1
      rw [mul_one, Real.sin_two_pi, zero_div, sub_zero] at hftc1
      have h3_int : IntervalIntegrable
          (fun u : ℝ ↦ Real.sin (2 * Real.pi * u) / u ^ 3) volume 1 R :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuous_pow 3).continuousOn
          (fun u hu ↦ pow_ne_zero 3 (hu_ne u hu))).intervalIntegrable
      have h4_int : IntervalIntegrable
          (fun u : ℝ ↦ 3 * Real.cos (2 * Real.pi * u) / (2 * Real.pi * u ^ 4)) volume 1 R :=
        ((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).continuousOn.div
          (continuous_const.mul (continuous_pow 4)).continuousOn
          (fun u hu ↦ mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
            (pow_ne_zero 4 (hu_ne u hu)))).intervalIntegrable
      have hd2 : ∀ u ∈ uIcc (1 : ℝ) R,
          HasDerivAt (fun x : ℝ ↦ -Real.cos (2 * Real.pi * x) / (2 * Real.pi * x ^ 3))
            (Real.sin (2 * Real.pi * u) / u ^ 3 +
              3 * Real.cos (2 * Real.pi * u) / (2 * Real.pi * u ^ 4)) u := by
        intro u hu
        have hu0 := hu_ne u hu
        have harg : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) u := by
          simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
        have hnum : HasDerivAt (fun x : ℝ ↦ -Real.cos (2 * Real.pi * x))
            (-(-Real.sin (2 * Real.pi * u) * (2 * Real.pi))) u :=
          ((Real.hasDerivAt_cos (2 * Real.pi * u)).comp u harg).fun_neg
        have hden : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x ^ 3) (6 * Real.pi * u ^ 2) u := by
          refine ((hasDerivAt_pow 3 u).const_mul (2 * Real.pi)).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        refine (hnum.fun_div hden (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
          (pow_ne_zero 3 hu0))).congr_deriv ?_
        field_simp [Real.pi_ne_zero, hu0]; ring
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (h3_int.add h4_int)
      rw [intervalIntegral.integral_add h3_int h4_int] at hftc2
      rw [mul_one, Real.cos_two_pi, one_pow, mul_one] at hftc2
      have h4_le : |∫ u in (1 : ℝ)..R, 3 * Real.cos (2 * Real.pi * u) / (2 * Real.pi * u ^ 4)| ≤
          1 / (2 * Real.pi) := by
        have hinv4_int : IntervalIntegrable
            (fun u : ℝ ↦ 3 / (2 * Real.pi * u ^ 4)) volume 1 R :=
          (continuousOn_const.div (continuous_const.mul (continuous_pow 4)).continuousOn
            (fun u hu ↦ mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
              (pow_ne_zero 4 (hu_ne u hu)))).intervalIntegrable
        have hinv4_val : ∫ u in (1 : ℝ)..R, 3 / (2 * Real.pi * u ^ 4) =
            (1 - 1 / R ^ 3) / (2 * Real.pi) := by
          have hd : ∀ u ∈ uIcc (1 : ℝ) R,
              HasDerivAt (fun x : ℝ ↦ -1 / (2 * Real.pi * x ^ 3))
                (3 / (2 * Real.pi * u ^ 4)) u := by
            intro u hu
            have hu0 := hu_ne u hu
            have hden : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x ^ 3) (6 * Real.pi * u ^ 2) u := by
              refine ((hasDerivAt_pow 3 u).const_mul (2 * Real.pi)).congr_deriv ?_
              simp only [Nat.cast_ofNat]; ring
            refine ((hasDerivAt_const u (-1 : ℝ)).fun_div hden
              (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
                (pow_ne_zero 3 hu0))).congr_deriv ?_
            field_simp [Real.pi_ne_zero, hu0]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hinv4_int]
          field_simp [Real.pi_ne_zero, hR_pos.ne']; ring
        calc |∫ u in (1 : ℝ)..R, 3 * Real.cos (2 * Real.pi * u) / (2 * Real.pi * u ^ 4)|
            ≤ ∫ u in (1 : ℝ)..R, |3 * Real.cos (2 * Real.pi * u) / (2 * Real.pi * u ^ 4)| :=
              intervalIntegral.abs_integral_le_integral_abs hR
          _ ≤ ∫ u in (1 : ℝ)..R, 3 / (2 * Real.pi * u ^ 4) := by
              refine intervalIntegral.integral_mono_on hR h4_int.abs hinv4_int fun u hu ↦ ?_
              have hu_pos : 0 < u := by linarith [hu.1]
              rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3),
                abs_of_pos (by positivity : 0 < 2 * Real.pi * u ^ 4)]
              exact div_le_div_of_nonneg_right
                (mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)) (by positivity)
          _ = (1 - 1 / R ^ 3) / (2 * Real.pi) := hinv4_val
          _ ≤ 1 / (2 * Real.pi) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              linarith [show 0 ≤ 1 / R ^ 3 by positivity]
      have hsin3_lb : -(1 / (2 * Real.pi * R ^ 3)) ≤
          ∫ u in (1 : ℝ)..R, Real.sin (2 * Real.pi * u) / u ^ 3 := by
        have hcos_lb : -1 / (2 * Real.pi * R ^ 3) ≤
            -Real.cos (2 * Real.pi * R) / (2 * Real.pi * R ^ 3) := by
          have : -Real.cos (2 * Real.pi * R) ≥ -1 := by linarith [Real.cos_le_one (2 * Real.pi * R)]
          exact div_le_div_of_nonneg_right this (by positivity)
        have h4_ub := (abs_le.mp h4_le).2
        have hneg_pi : (-1 : ℝ) / (2 * Real.pi) = -(1 / (2 * Real.pi)) := by ring
        have hneg_r3 : (-1 : ℝ) / (2 * Real.pi * R ^ 3) = -(1 / (2 * Real.pi * R ^ 3)) := by ring
        linarith
      have h2_eq : (∫ u in (1 : ℝ)..R, Real.sin (2 * Real.pi * u) / (Real.pi * u ^ 3)) =
          (1 / Real.pi) * ∫ u in (1 : ℝ)..R, Real.sin (2 * Real.pi * u) / u ^ 3 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        field_simp [Real.pi_ne_zero]
      have hsin_bdy_lb : -(1 / (2 * Real.pi * R ^ 2)) ≤
          Real.sin (2 * Real.pi * R) / (2 * Real.pi * R ^ 2) := by
        have h1 : (-1 : ℝ) / (2 * Real.pi * R ^ 2) ≤
            Real.sin (2 * Real.pi * R) / (2 * Real.pi * R ^ 2) :=
          div_le_div_of_nonneg_right (Real.neg_one_le_sin (2 * Real.pi * R)) (by positivity)
        rwa [neg_div] at h1
      have h2_lb : -(1 / (2 * Real.pi ^ 2 * R ^ 3)) ≤
          (1 / Real.pi) * ∫ u in (1 : ℝ)..R, Real.sin (2 * Real.pi * u) / u ^ 3 := by
        calc -(1 / (2 * Real.pi ^ 2 * R ^ 3))
            = (1 / Real.pi) * (-(1 / (2 * Real.pi * R ^ 3))) := by
              field_simp [Real.pi_ne_zero, hR_pos.ne']
          _ ≤ (1 / Real.pi) * ∫ u in (1 : ℝ)..R, Real.sin (2 * Real.pi * u) / u ^ 3 :=
              mul_le_mul_of_nonneg_left hsin3_lb (by positivity)
      linarith
    rw [h2g]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [show 0 ≤ 1 / R by positivity]
  have hlim_lhs : Tendsto (fun R : ℝ ↦ (∫ u in (-R)..R, g u) - ∫ u in (-1 : ℝ)..1, g u)
      atTop (𝓝 (1 - ∫ u in (-1 : ℝ)..1, g u)) := by
    have hfull := MeasureTheory.intervalIntegral_tendsto_integral integrable_sinc_pi_sq
      tendsto_neg_atTop_atBot tendsto_id
    rw [show (∫ u : ℝ, g u) = 1 from sinc_pi_sq_integral_full] at hfull
    exact hfull.sub tendsto_const_nhds
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      (1 / Real.pi ^ 2) * (1 + 1 / (2 * Real.pi * R ^ 2) + 1 / (2 * Real.pi ^ 2 * R ^ 3)))
      atTop (𝓝 (1 / Real.pi ^ 2)) := by
    have h1 : Tendsto (fun R : ℝ ↦ 1 / (2 * Real.pi * R ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity))
    have h2 : Tendsto (fun R : ℝ ↦ 1 / (2 * Real.pi ^ 2 * R ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by positivity))
    have h3 : Tendsto (fun R : ℝ ↦
        (1 / Real.pi ^ 2) * (1 + 1 / (2 * Real.pi * R ^ 2) + 1 / (2 * Real.pi ^ 2 * R ^ 3)))
        atTop (𝓝 ((1 / Real.pi ^ 2) * (1 + 0 + 0))) :=
      ((tendsto_const_nhds.add h1).add h2).const_mul (1 / Real.pi ^ 2)
    simpa using h3
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ tail_le R hR)

private def quadSincUB (i : ℕ) : ℚ :=
  let a : ℚ := 1 / 2 + (i : ℚ) / 48
  let y : ℚ := (31416 / 10000) * (1 - a)
  (y - y ^ 3 / 6 + y ^ 5 / 120) / ((314159 / 100000) * a)

private def quadTerm (i : ℕ) : ℚ := (1 / 48 : ℚ) * (quadSincUB i) ^ 2

private lemma sum_quadTerm_le : (∑ i ∈ Finset.range 24, quadTerm i) ≤ 691 / 10000 := by
  norm_num [Finset.sum_range_succ, quadTerm, quadSincUB]

private lemma integral_sinc_pi_sq_half_one_le :
    (∫ u in (1 / 2 : ℝ)..1, (Real.sinc (Real.pi * u)) ^ 2) ≤ 691 / 10000 := by
  let g : ℝ → ℝ := fun u ↦ (Real.sinc (Real.pi * u)) ^ 2
  have hg_cont : Continuous g :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  let pts : ℕ → ℝ := fun i ↦ 1 / 2 + (i : ℝ) / 48
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := pts) (n := 24) (fun i _ ↦ hg_cont.intervalIntegrable _ _)
  have hpts0 : pts 0 = 1 / 2 := by dsimp [pts]; norm_num
  have hpts24 : pts 24 = 1 := by dsimp [pts]; norm_num
  rw [hpts0, hpts24] at hsum
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hterm : ∀ i ∈ Finset.range 24,
      (∫ u in pts i..pts (i + 1), g u) ≤ ((quadTerm i : ℚ) : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle_i : pts i ≤ pts (i + 1) := by dsimp only [pts]; push_cast; linarith
    have ha_lo : 1 / 2 ≤ pts i := by
      dsimp only [pts]; have : (0 : ℝ) ≤ (i : ℝ) / 48 := by positivity
      linarith
    have hb_hi : pts (i + 1) ≤ 1 := by
      dsimp only [pts]
      have : ((i + 1 : ℕ) : ℝ) ≤ 24 := by exact_mod_cast hi
      linarith
    have hlen : pts (i + 1) - pts i = 1 / 48 := by
      dsimp only [pts]; push_cast; ring
    have hmono : (∫ u in pts i..pts (i + 1), g u) ≤ (1 / 48 : ℝ) * g (pts i) := by
      have h1 : (∫ u in pts i..pts (i + 1), g u) ≤
          ∫ _ in pts i..pts (i + 1), g (pts i) := by
        refine intervalIntegral.integral_mono_on hle_i
          (hg_cont.intervalIntegrable _ _) intervalIntegrable_const fun u hu ↦ ?_
        have hu_lo : 0 ≤ Real.pi * pts i := mul_nonneg Real.pi_pos.le (by linarith)
        have hu_hi : Real.pi * u ≤ Real.pi := by nlinarith [Real.pi_pos, hu.2, hb_hi]
        have hpi_u_nn : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le (by linarith [ha_lo, hu.1])
        have hanti : Real.sinc (Real.pi * u) ≤ Real.sinc (Real.pi * pts i) :=
          Real.antitoneOn_sinc_Icc ⟨hu_lo, by nlinarith [Real.pi_pos, hu.1, hu_hi]⟩
            ⟨hpi_u_nn, hu_hi⟩ (by nlinarith [Real.pi_pos, hu.1])
        have hnn : 0 ≤ Real.sinc (Real.pi * u) :=
          Real.sinc_nonneg_of_abs_le_pi (abs_le.mpr ⟨by nlinarith [Real.pi_pos, ha_lo, hu.1],
            hu_hi⟩)
        dsimp only [g]
        exact sq_le_sq' (by linarith) hanti
      simpa [intervalIntegral.integral_const, smul_eq_mul, hlen] using h1
    have hsin_refl : Real.sin (Real.pi * pts i) = Real.sin (Real.pi * (1 - pts i)) := by
      rw [show Real.pi * (1 - pts i) = Real.pi - Real.pi * pts i by ring, Real.sin_pi_sub]
    have h1a_nn : 0 ≤ 1 - pts i := by linarith
    have h1a_le : 1 - pts i ≤ 1 / 2 := by linarith
    have hy_real : Real.pi * (1 - pts i) ≤ (31416 / 10000 : ℝ) * (1 - pts i) :=
      mul_le_mul_of_nonneg_right hpi_hi.le h1a_nn
    have hy_ub : (31416 / 10000 : ℝ) * (1 - pts i) ≤ 158 / 100 := by nlinarith
    have hsin_ub : Real.sin (Real.pi * pts i) ≤
        ((let a : ℚ := 1 / 2 + (i : ℚ) / 48
          let y : ℚ := (31416 / 10000) * (1 - a)
          y - y ^ 3 / 6 + y ^ 5 / 120 : ℚ) : ℝ) := by
      rw [hsin_refl]
      have hs1 := sin_le_poly5 (mul_nonneg Real.pi_pos.le h1a_nn)
      have hm := poly5_monotoneOn
        ⟨mul_nonneg Real.pi_pos.le h1a_nn, by linarith⟩
        ⟨by positivity, hy_ub⟩ hy_real
      have hcast : ((let a : ℚ := 1 / 2 + (i : ℚ) / 48
          let y : ℚ := (31416 / 10000) * (1 - a)
          y - y ^ 3 / 6 + y ^ 5 / 120 : ℚ) : ℝ) =
          ((31416 / 10000 : ℝ) * (1 - pts i)) -
            ((31416 / 10000 : ℝ) * (1 - pts i)) ^ 3 / 6 +
            ((31416 / 10000 : ℝ) * (1 - pts i)) ^ 5 / 120 := by
        dsimp only [pts]; push_cast; ring
      linarith
    have hden_lb : ((314159 / 100000 : ℝ) * pts i) ≤ Real.pi * pts i :=
      mul_le_mul_of_nonneg_right hpi_lo.le (by linarith)
    have hpia_pos : 0 < Real.pi * pts i := mul_pos Real.pi_pos (by linarith)
    have hsin_nn : 0 ≤ Real.sin (Real.pi * pts i) := by
      rw [hsin_refl]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h1a_nn)
        (by nlinarith [Real.pi_pos])
    have hsinc_ub : Real.sinc (Real.pi * pts i) ≤ ((quadSincUB i : ℚ) : ℝ) := by
      rw [Real.sinc_of_ne_zero hpia_pos.ne']
      have hden_pos : 0 < (314159 / 100000 : ℝ) * pts i := by positivity
      calc Real.sin (Real.pi * pts i) / (Real.pi * pts i)
          ≤ Real.sin (Real.pi * pts i) / ((314159 / 100000 : ℝ) * pts i) :=
            div_le_div_of_nonneg_left hsin_nn hden_pos hden_lb
        _ ≤ ((let a : ℚ := 1 / 2 + (i : ℚ) / 48
              let y : ℚ := (31416 / 10000) * (1 - a)
              y - y ^ 3 / 6 + y ^ 5 / 120 : ℚ) : ℝ) / ((314159 / 100000 : ℝ) * pts i) :=
            div_le_div_of_nonneg_right hsin_ub hden_pos.le
        _ = ((quadSincUB i : ℚ) : ℝ) := by dsimp only [quadSincUB, pts]; push_cast; ring
    have hsinc_nn : 0 ≤ Real.sinc (Real.pi * pts i) :=
      div_nonneg hsin_nn hpia_pos.le |>.trans_eq (Real.sinc_of_ne_zero hpia_pos.ne').symm
    have hg_ub : g (pts i) ≤ (((quadSincUB i) ^ 2 : ℚ) : ℝ) := by
      dsimp only [g]
      push_cast
      exact sq_le_sq' (by linarith) hsinc_ub
    calc (∫ u in pts i..pts (i + 1), g u) ≤ (1 / 48 : ℝ) * g (pts i) := hmono
      _ ≤ (1 / 48 : ℝ) * (((quadSincUB i) ^ 2 : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_left hg_ub (by positivity)
      _ = ((quadTerm i : ℚ) : ℝ) := by dsimp only [quadTerm]; push_cast; ring
  have hsum_q : ((∑ i ∈ Finset.range 24, quadTerm i : ℚ) : ℝ) ≤ (691 / 10000 : ℝ) := by
    have hq : ((∑ i ∈ Finset.range 24, quadTerm i : ℚ) : ℝ) ≤ ((691 / 10000 : ℚ) : ℝ) := by
      exact_mod_cast sum_quadTerm_le
    exact hq.trans_eq (by norm_num)
  calc (∫ u in (1 / 2 : ℝ)..1, g u) = ∑ i ∈ Finset.range 24, ∫ u in pts i..pts (i + 1), g u :=
        hsum.symm
    _ ≤ ∑ i ∈ Finset.range 24, ((quadTerm i : ℚ) : ℝ) := Finset.sum_le_sum hterm
    _ = ((∑ i ∈ Finset.range 24, quadTerm i : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ 691 / 10000 := hsum_q

private lemma errorConstE1_tent_lt :
    errorConstE1 2 1 2 (fun v : ℝ ↦ ∫ s : ℝ, tentWindow s * Real.cos (2 * Real.pi * v * s)) <
      1705 / 10000 := by
  let g : ℝ → ℝ := fun u ↦ (Real.sinc (Real.pi * u)) ^ 2
  have hg_cont : Continuous g :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    dsimp only [g]; rw [mul_neg, Real.sinc_neg]
  have hrew : (fun v : ℝ ↦ ∫ s : ℝ, tentWindow s * Real.cos (2 * Real.pi * v * s)) = g :=
    funext tentWindow_fourierTransform
  rw [errorConstE1_def, hrew, show (1 / 2 : ℝ) = (1 : ℝ) / 2 by rfl]
  simp only [Real.sqrt_one, one_mul, show (2 : ℝ) / 2 = 1 by norm_num]
  have hpt : ∀ v ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |1 - ∫ u in (v - 1)..(v + 1), g u| ≤ 1 / Real.pi ^ 2 + 691 / 10000 := by
    have hnonneg_case : ∀ v ∈ Icc (0 : ℝ) (1 / 2),
        |1 - ∫ u in (v - 1)..(v + 1), g u| ≤ 1 / Real.pi ^ 2 + 691 / 10000 := by
      intro v hv
      have hle_full : ∫ u in (v - 1)..(v + 1), g u ≤ 1 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        calc ∫ u in Ioc (v - 1) (v + 1), g u
            ≤ ∫ u : ℝ, g u :=
              setIntegral_le_integral integrable_sinc_pi_sq (.of_forall fun _ ↦ sq_nonneg _)
          _ = 1 := sinc_pi_sq_integral_full
      rw [abs_of_nonneg (sub_nonneg.mpr hle_full)]
      have hmono_int : ∫ u in (-1 / 2 : ℝ)..1, g u ≤ ∫ u in (v - 1)..(v + 1), g u :=
        intervalIntegral.integral_mono_interval (by linarith [hv.2]) (by norm_num)
          (by linarith [hv.1]) (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hg_cont.intervalIntegrable (μ := volume) _ _)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-1) (-1 / 2))
        (hg_cont.intervalIntegrable (μ := volume) (-1 / 2) 1)).symm
      have hsymm : (∫ u in (-1 : ℝ)..(-1 / 2), g u) = ∫ u in (1 / 2 : ℝ)..1, g u := by
        have hcomp := (intervalIntegral.integral_comp_neg g (a := (1 / 2 : ℝ)) (b := 1)).symm
        rw [show -(1 / 2 : ℝ) = -1 / 2 by ring] at hcomp
        rw [hcomp]
        exact intervalIntegral.integral_congr fun u _ ↦ hg_even u
      linarith [one_sub_integral_sinc_pi_sq_neg_one_one_le, integral_sinc_pi_sq_half_one_le]
    intro v hv
    by_cases hv0 : 0 ≤ v
    · exact hnonneg_case v ⟨hv0, hv.2⟩
    · have hnv : -v ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hv.1]⟩
      have heq : ∫ u in (v - 1)..(v + 1), g u = ∫ u in (-v - 1)..(-v + 1), g u := by
        have hcomp := (intervalIntegral.integral_comp_neg g (a := -v - 1) (b := -v + 1)).symm
        have ha : -(-v + 1) = v - 1 := by ring
        have hb : -(-v - 1) = v + 1 := by ring
        rw [ha, hb] at hcomp
        rw [hcomp]
        exact intervalIntegral.integral_congr fun u _ ↦ hg_even u
      rw [heq]
      exact hnonneg_case (-v) hnv
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hinv_pi2 : 1 / Real.pi ^ 2 < 101322 / 1000000 := by
    rw [div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  have hne : ((fun v : ℝ ↦ |1 - ∫ u in (v - 1)..(v + 1), g u|) ''
      Icc (-1 / 2 : ℝ) (1 / 2)).Nonempty :=
    ⟨|1 - ∫ u in (0 - 1 : ℝ)..(0 + 1), g u|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hcsup : sSup ((fun v : ℝ ↦ |1 - ∫ u in (v - 1)..(v + 1), g u|) ''
      Icc (-1 / 2 : ℝ) (1 / 2)) ≤ 1 / Real.pi ^ 2 + 691 / 10000 := by
    refine csSup_le hne ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hpt v ⟨by linarith [hv.1], hv.2⟩
  linarith

/-- Explicit counterexample disproving the unadjusted `E₁ + E₂` error bound claimed in
`\label{Theorem:error-Rmf}` (without the `j ≠ 0` aliasing term): for the tent window
`φ(t) = max 0 (1 - |t|) ∈ Φ_{2/2}` with `N = 1`, `L = 2`, `m = 2`, and the unit-`L²` bandlimited
signal `f(t) = sinc(π (t - 1/4)) ∈ 𝓑_{1/2}(ℝ)`, we have `E₂(2, 2) = 0` and `E₁ < 0.1705`,
while `‖f(1/4) - (R_{φ, 2} f)(1/4)‖ = 1 - 52 √2 / (9 π²) > 0.1720 > E₁ + E₂`. -/
theorem theorem_error_Rmf_counterexample :
    let N : ℝ := 1
    let L : ℝ := 2
    let m : ℕ := 2
    let φ : ℝ → ℝ := fun t ↦ max 0 (1 - |t|)
    let φHat : ℝ → ℝ := fun v ↦ ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * v * s)
    let f : ℝ → ℂ := fun t ↦ (Real.sinc (Real.pi * (t - 1 / 4)) : ℂ)
    let t : ℝ := 1 / 4
    0 < N ∧ N < L ∧ 2 ≤ m ∧ IsTimeWindow L m φ ∧ Integrable φHat volume ∧
      Continuous f ∧ IsBandlimitedHalfN N f ∧ (∫ s : ℝ, ‖f s‖ ^ 2) = 1 ∧
      (errorConstE1 m N L φHat + errorConstE2 m L φ) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) <
        ‖f t - regShannonSum L φ f t‖ := by
  dsimp only
  have hφ : IsTimeWindow 2 2 tentWindow := tentWindow_isTimeWindow
  have hf_cont : Continuous (fun t : ℝ ↦ (Real.sinc (Real.pi * (t - 1 / 4)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sinc.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hf_pw : IsBandlimitedHalfN 1 (fun t : ℝ ↦ (Real.sinc (Real.pi * (t - 1 / 4)) : ℂ)) := by
    rw [isBandlimitedHalfN_iff]
    simpa [one_mul] using sinc_shift_isPaleyWiener (N := 1) zero_lt_one (1 / 4)
  have hf_norm : (∫ s : ℝ, ‖(Real.sinc (Real.pi * (s - 1 / 4)) : ℂ)‖ ^ 2) = 1 := by
    have hrew : (fun s : ℝ ↦ ‖(Real.sinc (Real.pi * (s - 1 / 4)) : ℂ)‖ ^ 2) =
        fun s : ℝ ↦ (Real.sinc (Real.pi * (s - 1 / 4))) ^ 2 := by
      ext s; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hrew, integral_sub_right_eq_self (fun s : ℝ ↦ (Real.sinc (Real.pi * s)) ^ 2) (1 / 4)]
    exact sinc_pi_sq_integral_full
  have hφHat_int : Integrable (fun v : ℝ ↦ ∫ s : ℝ, tentWindow s * Real.cos (2 * Real.pi * v * s))
      volume :=
    integrable_sinc_pi_sq.congr (.of_forall fun v ↦ (tentWindow_fourierTransform v).symm)
  refine ⟨zero_lt_one, by norm_num, le_rfl, hφ, hφHat_int, hf_cont, hf_pw, hf_norm, ?_⟩
  rw [hf_norm, Real.sqrt_one, mul_one]
  have hE2 : errorConstE2 2 2 tentWindow = 0 := by
    rw [errorConstE2_def]
    have hphi1 : tentWindow (((2 : ℕ) : ℝ) / 2) = 0 := by
      dsimp only [tentWindow]; norm_num
    rw [hphi1, mul_zero]
  have hE1 :
      errorConstE1 2 1 2 (fun v : ℝ ↦ ∫ s : ℝ, tentWindow s * Real.cos (2 * Real.pi * v * s)) <
        1705 / 10000 := errorConstE1_tent_lt
  have hsum_eq :
      regShannonSum 2 tentWindow (fun s : ℝ ↦ (Real.sinc (Real.pi * (s - 1 / 4)) : ℂ)) (1 / 4) =
        ((52 * Real.sqrt 2 / (9 * Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [regShannonSum_apply]
    have htsum : (∑' k : ℤ,
        (Real.sinc (Real.pi * ((k : ℝ) / 2 - 1 / 4)) : ℂ) *
          (regSincKernel 2 tentWindow (1 / 4 - (k : ℝ) / 2) : ℂ)) =
        ∑ k ∈ Finset.Icc (-1 : ℤ) 2,
          (Real.sinc (Real.pi * ((k : ℝ) / 2 - 1 / 4)) : ℂ) *
            (regSincKernel 2 tentWindow (1 / 4 - (k : ℝ) / 2) : ℂ) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      by_contra hne
      have hloc := (regShannonSum_localized_support (L := 2) (by norm_num) hφ
        (fun s : ℝ ↦ (Real.sinc (Real.pi * (s - 1 / 4)) : ℂ)) (1 / 4)).1 k hne
      obtain ⟨hlo, hhi⟩ := abs_le.mp hloc
      have hk_int : -1 ≤ k ∧ k ≤ 2 := by
        constructor
        · have : ((-2 : ℤ) : ℝ) < (k : ℝ) := by norm_num; linarith
          have hlt : (-2 : ℤ) < k := by exact_mod_cast this
          omega
        · have : (k : ℝ) < ((3 : ℤ) : ℝ) := by norm_num; linarith
          have hlt : k < (3 : ℤ) := by exact_mod_cast this
          omega
      exact hk (Finset.mem_Icc.mpr hk_int)
    rw [htsum]
    have hsin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hsin_3pi4 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add,
        Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring
    have ht_m1 : (Real.sinc (Real.pi * ((-1 : ℤ) / 2 - 1 / 4)) : ℂ) *
        (regSincKernel 2 tentWindow (1 / 4 - (-1 : ℤ) / 2) : ℂ) =
        ((-Real.sqrt 2 / (9 * Real.pi ^ 2) : ℝ) : ℂ) := by
      rw [regSincKernel_apply, show ((-1 : ℤ) : ℝ) = -1 by norm_num,
        show Real.pi * (-1 / 2 - 1 / 4) = -(3 * Real.pi / 4) by ring,
        show (1 / 4 - -1 / 2 : ℝ) = 3 / 4 by ring,
        show 2 * Real.pi * (3 / 4 : ℝ) = 3 * Real.pi / 2 by ring,
        Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero (by positivity), hsin_3pi4, hsin_3pi2]
      have hphi : tentWindow (3 / 4) = 1 / 4 := by
        dsimp only [tentWindow]; norm_num
      rw [hphi, ← Complex.ofReal_mul]; congr 1
      field_simp [Real.pi_ne_zero]; ring
    have ht_0 : (Real.sinc (Real.pi * ((0 : ℤ) / 2 - 1 / 4)) : ℂ) *
        (regSincKernel 2 tentWindow (1 / 4 - (0 : ℤ) / 2) : ℂ) =
        ((3 * Real.sqrt 2 / Real.pi ^ 2 : ℝ) : ℂ) := by
      rw [regSincKernel_apply, show ((0 : ℤ) : ℝ) = 0 by norm_num,
        show Real.pi * (0 / 2 - 1 / 4) = -(Real.pi / 4) by ring,
        show (1 / 4 - 0 / 2 : ℝ) = 1 / 4 by ring,
        show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
        Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero (by positivity), hsin_pi4, hsin_pi2]
      have hphi : tentWindow (1 / 4) = 3 / 4 := by
        dsimp only [tentWindow]; norm_num
      rw [hphi, ← Complex.ofReal_mul]; congr 1
      field_simp [Real.pi_ne_zero]
    have ht_1 : (Real.sinc (Real.pi * ((1 : ℤ) / 2 - 1 / 4)) : ℂ) *
        (regSincKernel 2 tentWindow (1 / 4 - (1 : ℤ) / 2) : ℂ) =
        ((3 * Real.sqrt 2 / Real.pi ^ 2 : ℝ) : ℂ) := by
      rw [regSincKernel_apply, show ((1 : ℤ) : ℝ) = 1 by norm_num,
        show Real.pi * (1 / 2 - 1 / 4) = Real.pi / 4 by ring,
        show (1 / 4 - 1 / 2 : ℝ) = -(1 / 4) by ring,
        show 2 * Real.pi * (-(1 / 4) : ℝ) = -(Real.pi / 2) by ring,
        Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero (by positivity), hsin_pi4, hsin_pi2]
      have hphi : tentWindow (-(1 / 4)) = 3 / 4 := by
        dsimp only [tentWindow]; norm_num
      rw [hphi, ← Complex.ofReal_mul]; congr 1
      field_simp [Real.pi_ne_zero]
    have ht_2 : (Real.sinc (Real.pi * ((2 : ℤ) / 2 - 1 / 4)) : ℂ) *
        (regSincKernel 2 tentWindow (1 / 4 - (2 : ℤ) / 2) : ℂ) =
        ((-Real.sqrt 2 / (9 * Real.pi ^ 2) : ℝ) : ℂ) := by
      rw [regSincKernel_apply, show ((2 : ℤ) : ℝ) = 2 by norm_num,
        show Real.pi * (2 / 2 - 1 / 4) = 3 * Real.pi / 4 by ring,
        show (1 / 4 - 2 / 2 : ℝ) = -(3 / 4) by ring,
        show 2 * Real.pi * (-(3 / 4) : ℝ) = -(3 * Real.pi / 2) by ring,
        Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero (by positivity), hsin_3pi4, hsin_3pi2]
      have hphi : tentWindow (-(3 / 4)) = 1 / 4 := by
        dsimp only [tentWindow]; norm_num
      rw [hphi, ← Complex.ofReal_mul]; congr 1
      field_simp [Real.pi_ne_zero]; ring
    rw [show Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [ht_m1, ht_0, ht_1, ht_2, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 1; ring
  have htent_eq : (fun t : ℝ ↦ max 0 (1 - |t|)) = tentWindow := rfl
  rw [htent_eq, hsum_eq, show Real.pi * (1 / 4 - 1 / 4) = 0 by ring, Real.sinc_zero,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsq2_ub : Real.sqrt 2 < 141422 / 100000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hfrac_lt : 52 * Real.sqrt 2 / (9 * Real.pi ^ 2) < 828 / 1000 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hgt : 172 / 1000 < |1 - 52 * Real.sqrt 2 / (9 * Real.pi ^ 2)| := by
    have := le_abs_self (1 - 52 * Real.sqrt 2 / (9 * Real.pi ^ 2))
    linarith
  have hE1' :
      errorConstE1 2 1 2
        (fun v : ℝ ↦ ∫ s : ℝ, max 0 (1 - |s|) * Real.cos (2 * Real.pi * v * s)) <
        1705 / 10000 := hE1
  linarith [hE1', hE2, hgt]

/-! ### 3. Counterexample to Unit Prefactor in `\label{Thm:error-sinhregShannon}` -/

private lemma sinc_pos_div_lower {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) :
    1 - y ^ 2 / 6 ≤ Real.sinc x := by
  rw [Real.sinc_of_ne_zero hx0.ne']
  have h1 := Real.sin_gt_sub_cube hx0
  have h2 : 1 - x ^ 2 / 6 < Real.sin x / x := by
    rw [lt_div_iff₀ hx0]
    nlinarith
  have h3 : 1 - y ^ 2 / 6 ≤ 1 - x ^ 2 / 6 := by nlinarith
  linarith

private lemma exp_sinh_ratio_upper_15 {β : ℝ} (hβ_lo : 61599 / 10000 < β) :
    Real.sinh (β * (Real.sqrt 15 / 4)) / Real.sinh β ≤ 8225 / 10000 := by
  have hβ_pos : 0 < β := by linarith
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ_pos
  set r₁ : ℝ := Real.sqrt 15 / 4
  have hr1_pos : 0 < r₁ := by positivity
  have hr1_le1 : r₁ ≤ 1 := by
    dsimp only [r₁]; rw [div_le_one (by norm_num)]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr1_lt : r₁ < 96825 / 100000 := by
    dsimp only [r₁]; rw [div_lt_iff₀ (by norm_num)]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (96825 / 100000 : ℝ) * 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hratio_le : Real.sinh (β * r₁) / Real.sinh β ≤ Real.exp (β * (r₁ - 1)) := by
    rw [Real.sinh_eq, Real.sinh_eq]
    have hden_pos : 0 < Real.exp β - Real.exp (-β) := by
      have : (Real.exp β - Real.exp (-β)) / 2 = Real.sinh β := (Real.sinh_eq β).symm
      linarith
    have hnum_le : Real.exp (β * r₁) - Real.exp (-(β * r₁)) ≤
        Real.exp (β * (r₁ - 1)) * (Real.exp β - Real.exp (-β)) := by
      have hexp_le : Real.exp (-(β * (r₁ + 1))) ≤ Real.exp (-(β * r₁)) :=
        Real.exp_le_exp.mpr (by nlinarith [hβ_pos])
      have h1 : Real.exp (β * (r₁ - 1)) * Real.exp β = Real.exp (β * r₁) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (β * (r₁ - 1)) * Real.exp (-β) = Real.exp (β * r₁ - 2 * β) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(β * r₁)) ≥ Real.exp (β * r₁ - 2 * β) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hβ_pos, hr1_le1]
      linarith
    have hdiv2 : ((Real.exp (β * r₁) - Real.exp (-(β * r₁))) / 2) /
        ((Real.exp β - Real.exp (-β)) / 2) =
        (Real.exp (β * r₁) - Real.exp (-(β * r₁))) / (Real.exp β - Real.exp (-β)) := by
      field_simp
    rw [hdiv2, div_le_iff₀ hden_pos]
    exact hnum_le
  have harg_gt : (19557 / 100000 : ℝ) < β * (1 - r₁) := by nlinarith
  have hexp_ge : 1 / (8225 / 10000 : ℝ) < Real.exp (19557 / 100000) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (19557 / 100000 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hs
    norm_num at hs; linarith
  have hexp_ge' : 1 / (8225 / 10000 : ℝ) < Real.exp (β * (1 - r₁)) :=
    hexp_ge.trans (Real.exp_lt_exp.mpr harg_gt)
  have hneg_le : Real.exp (β * (r₁ - 1)) ≤ 8225 / 10000 := by
    rw [show β * (r₁ - 1) = -(β * (1 - r₁)) by ring, Real.exp_neg, ← one_div]
    rw [div_le_iff₀ (Real.exp_pos _)]
    have h1 : (1 : ℝ) < (8225 / 10000 : ℝ) * Real.exp (β * (1 - r₁)) := by
      have := mul_lt_mul_of_pos_left hexp_ge' (by norm_num : (0 : ℝ) < 8225 / 10000)
      linarith
    linarith
  linarith

private lemma exp_sinh_ratio_lower_7 {β : ℝ} (hβ_lo : 61599 / 10000 < β)
    (hβ_hi : β < 616 / 100) :
    124 / 1000 ≤ Real.sinh (β * (Real.sqrt 7 / 4)) / Real.sinh β := by
  have hβ_pos : 0 < β := by linarith
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ_pos
  set r₃ : ℝ := Real.sqrt 7 / 4
  have hr3_gt : 6614 / 10000 < r₃ := by
    dsimp only [r₃]; rw [lt_div_iff₀ (by norm_num)]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (6614 / 10000 : ℝ) * 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnum_ge : Real.exp (β * (r₃ - 1)) * (1 - Real.exp (-2 * β * r₃)) ≤
      (Real.exp (β * r₃) - Real.exp (-(β * r₃))) / Real.exp β := by
    rw [le_div_iff₀ (Real.exp_pos β)]
    have h1 : Real.exp (β * (r₃ - 1)) * (1 - Real.exp (-2 * β * r₃)) * Real.exp β =
        Real.exp (β * r₃) - Real.exp (-(β * r₃)) := by
      have ha : Real.exp (β * (r₃ - 1)) * Real.exp β = Real.exp (β * r₃) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (β * (r₃ - 1)) * Real.exp (-2 * β * r₃) * Real.exp β =
          Real.exp (-(β * r₃)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    linarith
  have hden_le : 0 < Real.exp β - Real.exp (-β) ∧ Real.exp β - Real.exp (-β) ≤ Real.exp β := by
    refine ⟨?_, by linarith [Real.exp_pos (-β)]⟩
    have : (Real.exp β - Real.exp (-β)) / 2 = Real.sinh β := (Real.sinh_eq β).symm
    linarith
  have hsinh_ge : Real.exp (β * (r₃ - 1)) * (1 - Real.exp (-2 * β * r₃)) ≤
      Real.sinh (β * r₃) / Real.sinh β := by
    rw [Real.sinh_eq, Real.sinh_eq]
    have hdiv2 : ((Real.exp (β * r₃) - Real.exp (-(β * r₃))) / 2) /
        ((Real.exp β - Real.exp (-β)) / 2) =
        (Real.exp (β * r₃) - Real.exp (-(β * r₃))) / (Real.exp β - Real.exp (-β)) := by
      field_simp
    rw [hdiv2]
    have hnn : 0 ≤ Real.exp (β * r₃) - Real.exp (-(β * r₃)) := by
      have : -(β * r₃) ≤ β * r₃ := by nlinarith [hβ_pos, hr3_gt]
      linarith [Real.exp_le_exp.mpr this]
    exact hnum_ge.trans (div_le_div_of_nonneg_left hnn hden_le.1 hden_le.2)
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h8_gt : 8 < 2 * β * r₃ := by nlinarith
  have hexp8 : (2500 : ℝ) < Real.exp (2 * β * r₃) := by
    have hp : (2500 : ℝ) < (27 / 10 : ℝ) ^ 8 := by norm_num
    have hpow : (27 / 10 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    have hlt := hpow.trans (Real.exp_lt_exp.mpr (by push_cast; linarith : ((8 : ℕ) : ℝ) * 1 <
      2 * β * r₃))
    linarith
  have h1m_ge : 9996 / 10000 ≤ 1 - Real.exp (-2 * β * r₃) := by
    rw [show -2 * β * r₃ = -(2 * β * r₃) by ring, Real.exp_neg]
    have : (Real.exp (2 * β * r₃))⁻¹ < 1 / 2500 := by
      rw [one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
      exact hexp8
    linarith
  have harg_lt : β * (1 - r₃) < 20858 / 10000 := by nlinarith
  have hu_bound : Real.exp (20858 / 40000 : ℝ) ≤ 16846 / 10000 := by
    have hb := Real.exp_bound' (x := (20858 / 40000 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hb
    norm_num at hb; linarith
  have hexp_ub : Real.exp (β * (1 - r₃)) < 8058 / 1000 := by
    have hpow : Real.exp (20858 / 40000 : ℝ) ^ 4 ≤ (16846 / 10000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hu_bound 4
    rw [← Real.exp_nat_mul] at hpow
    have h1 : Real.exp (β * (1 - r₃)) < Real.exp ((4 : ℕ) * (20858 / 40000 : ℝ)) :=
      Real.exp_lt_exp.mpr (by push_cast; linarith)
    norm_num at hpow
    linarith
  have hneg_lb : 1000 / 8058 < Real.exp (β * (r₃ - 1)) := by
    rw [show β * (r₃ - 1) = -(β * (1 - r₃)) by ring, Real.exp_neg,
      lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    norm_num; linarith [hexp_ub]
  nlinarith

/-- Explicit counterexample disproving the unit prefactor `1` in
`\label{Thm:error-sinhregShannon}`: at `N = 1`, `λ = 50`,
`L = 51`, `m = 2`, `f = testBandlimitedFn 1 ∈ 𝓑_{1/2}(ℝ)` satisfies `‖f‖_{L²(ℝ)} = 1`, yet at
`t = 1 / 102`,
`‖f(1 / 102) - (R_{sinh, 2} f)(1 / 102)‖ > √N e^{-m π λ / (1 + λ)} ‖f‖_{L²(ℝ)}`. -/
theorem counterexample_thm_error_sinhregShannon :
    let N : ℝ := 1
    let lam : ℝ := 50
    let L : ℝ := N * (1 + lam)
    let m : ℕ := 2
    let f : ℝ → ℂ := testBandlimitedFn N
    let t : ℝ := 1 / 102
    0 < N ∧ 0 < lam ∧ 2 ≤ m ∧ Continuous f ∧ IsBandlimitedHalfN N f ∧
      (∫ s : ℝ, ‖f s‖ ^ 2) = 1 ∧
      Real.sqrt N * Real.exp (-(m : ℝ) * Real.pi * lam / (1 + lam)) *
          Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) <
        ‖f t - regShannonSum L (sinhWindow N L m) f t‖ := by
  dsimp only
  have hm : (2 : ℕ) ≤ 2 := le_rfl
  have hL_val : (1 : ℝ) * (1 + 50) = 51 := by norm_num
  have hmem := testBandlimitedFn_mem_and_norm (N_nat := 1) zero_lt_one
  simp only [Nat.cast_one] at hmem
  have hf_cont : Continuous (testBandlimitedFn 1) := by
    have hfun : testBandlimitedFn 1 = fun t : ℝ ↦
        ((Real.sqrt (4 * 1 / 5) *
          (Real.sinc (1 * Real.pi * t) + (1 / 2) * Real.sinc (1 * Real.pi * (t - 1))) : ℝ) : ℂ) :=
      testBandlimitedFn_def 1
    rw [hfun]; fun_prop
  refine ⟨zero_lt_one, by norm_num, hm, hf_cont, hmem.1, hmem.2, ?_⟩
  rw [hmem.2, Real.sqrt_one, one_mul, mul_one, hL_val]
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hexp_bound : Real.exp (-(2 : ℕ) * Real.pi * 50 / (1 + 50)) < 1 / 250 := by
    have h1 : (6 : ℝ) < (2 : ℝ) * Real.pi * 50 / (1 + 50) := by nlinarith
    have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (250 : ℝ) < Real.exp 1 ^ 6 := by
      have : (250 : ℝ) < (27 / 10 : ℝ) ^ 6 := by norm_num
      linarith [pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 6 ≠ 0)]
    have hexp6 : (250 : ℝ) < Real.exp 6 := by
      have h6 : Real.exp 1 ^ 6 = Real.exp ((6 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 6).symm
      rw [h6, show ((6 : ℕ) : ℝ) * 1 = 6 by norm_num] at hpow
      exact hpow
    have hlt := hexp6.trans (Real.exp_lt_exp.mpr h1)
    rw [show -((2 : ℕ) : ℝ) * Real.pi * 50 / (1 + 50) = -((2 : ℝ) * Real.pi * 50 / (1 + 50)) by
      push_cast; ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    rw [show (1 + 50 : ℝ) = 51 by norm_num] at hlt
    exact hlt
  have hφ : IsTimeWindow 51 2 (sinhWindow 1 51 2) :=
    sinhWindow_mem_isTimeWindow zero_lt_one (by norm_num) hm
  have hβ_eq : windowBeta 1 51 2 = 100 * Real.pi / 51 := by
    rw [windowBeta_apply]; ring
  have hβ_lo : (61599 / 10000 : ℝ) < windowBeta 1 51 2 := by rw [hβ_eq]; nlinarith
  have hβ_hi : windowBeta 1 51 2 < (616 / 100 : ℝ) := by rw [hβ_eq]; nlinarith
  set β : ℝ := windowBeta 1 51 2
  set w₁ : ℝ := Real.sinh (β * (Real.sqrt 15 / 4)) / Real.sinh β
  set w₃ : ℝ := Real.sinh (β * (Real.sqrt 7 / 4)) / Real.sinh β
  have hw1_ub : w₁ ≤ 8225 / 10000 := exp_sinh_ratio_upper_15 hβ_lo
  have hw3_lb : 124 / 1000 ≤ w₃ := exp_sinh_ratio_lower_7 hβ_lo hβ_hi
  have htsum_eq : regShannonSum 51 (sinhWindow 1 51 2) (testBandlimitedFn 1) (1 / 102) =
      ∑ k ∈ Finset.Icc (-1 : ℤ) 2,
        testBandlimitedFn 1 ((k : ℝ) / 51) *
          (regSincKernel 51 (sinhWindow 1 51 2) (1 / 102 - (k : ℝ) / 51) : ℂ) := by
    rw [regShannonSum_apply]
    refine tsum_eq_sum fun k hk ↦ ?_
    by_contra hne
    have hloc := (regShannonSum_localized_support (L := 51) (by norm_num) hφ
      (testBandlimitedFn 1) (1 / 102)).1 k hne
    obtain ⟨hlo, hhi⟩ := abs_le.mp hloc
    have hk_int : -1 ≤ k ∧ k ≤ 2 := by
      constructor
      · have : ((-2 : ℤ) : ℝ) < (k : ℝ) := by norm_num; linarith
        have hlt : (-2 : ℤ) < k := by exact_mod_cast this
        omega
      · have : (k : ℝ) < ((3 : ℤ) : ℝ) := by norm_num; linarith
        have hlt : k < (3 : ℤ) := by exact_mod_cast this
        omega
    exact hk (Finset.mem_Icc.mpr hk_int)
  let f_nr : ℝ → ℝ := fun s ↦ Real.sinc (Real.pi * s) + (1 / 2) * Real.sinc (Real.pi * (s - 1))
  have hf_val :
      ∀ s : ℝ, testBandlimitedFn 1 s = ((Real.sqrt (4 / 5) * f_nr s : ℝ) : ℂ) := fun s ↦ by
    rw [testBandlimitedFn_apply]; simp only [one_mul, f_nr]
    congr 2; norm_num
  have hker_0 : regSincKernel 51 (sinhWindow 1 51 2) (1 / 102 - (0 : ℤ) / 51) =
      (2 / Real.pi) * w₁ := by
    rw [regSincKernel_apply, sinhWindow_apply]
    have harg1 : (51 : ℝ) * Real.pi * (1 / 102 - ((0 : ℤ) : ℝ) / 51) = Real.pi / 2 := by
      norm_num; ring
    have habs : |1 / 102 - ((0 : ℤ) : ℝ) / 51| ≤ ((2 : ℕ) : ℝ) / 51 := by norm_num
    have hsq : Real.sqrt (1 - ((1 / 102 - ((0 : ℤ) : ℝ) / 51) / (((2 : ℕ) : ℝ) / 51)) ^ 2) =
        Real.sqrt 15 / 4 := by
      rw [show 1 - ((1 / 102 - ((0 : ℤ) : ℝ) / 51) / (((2 : ℕ) : ℝ) / 51)) ^ 2 = 15 / 16 by
          norm_num,
        Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [harg1, Real.sinc_pi_div_two, Real.sinhWindow_of_le habs, hsq]
  have hker_1 : regSincKernel 51 (sinhWindow 1 51 2) (1 / 102 - (1 : ℤ) / 51) =
      (2 / Real.pi) * w₁ := by
    rw [regSincKernel_apply, sinhWindow_apply]
    have harg1 : (51 : ℝ) * Real.pi * (1 / 102 - ((1 : ℤ) : ℝ) / 51) = -(Real.pi / 2) := by
      norm_num; ring
    have habs : |1 / 102 - ((1 : ℤ) : ℝ) / 51| ≤ ((2 : ℕ) : ℝ) / 51 := by norm_num
    have hsq : Real.sqrt (1 - ((1 / 102 - ((1 : ℤ) : ℝ) / 51) / (((2 : ℕ) : ℝ) / 51)) ^ 2) =
        Real.sqrt 15 / 4 := by
      rw [show 1 - ((1 / 102 - ((1 : ℤ) : ℝ) / 51) / (((2 : ℕ) : ℝ) / 51)) ^ 2 = 15 / 16 by
          norm_num,
        Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [harg1, Real.sinc_neg, Real.sinc_pi_div_two, Real.sinhWindow_of_le habs, hsq]
  have hker_m1 : regSincKernel 51 (sinhWindow 1 51 2) (1 / 102 - (-1 : ℤ) / 51) =
      -(2 / (3 * Real.pi)) * w₃ := by
    rw [regSincKernel_apply, sinhWindow_apply]
    have harg1 : (51 : ℝ) * Real.pi * (1 / 102 - ((-1 : ℤ) : ℝ) / 51) = 3 * Real.pi / 2 := by
      norm_num; ring
    have hsinc3 : Real.sinc (3 * Real.pi / 2) = -(2 / (3 * Real.pi)) := by
      rw [Real.sinc_of_ne_zero (by positivity),
        show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add,
        Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      field_simp [Real.pi_ne_zero]; ring
    have habs : |1 / 102 - ((-1 : ℤ) : ℝ) / 51| ≤ ((2 : ℕ) : ℝ) / 51 := by norm_num
    have hsq : Real.sqrt (1 - ((1 / 102 - ((-1 : ℤ) : ℝ) / 51) / (((2 : ℕ) : ℝ) / 51)) ^ 2) =
        Real.sqrt 7 / 4 := by
      rw [show 1 - ((1 / 102 - ((-1 : ℤ) : ℝ) / 51) / (((2 : ℕ) : ℝ) / 51)) ^ 2 = 7 / 16 by
          norm_num,
        Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [harg1, hsinc3, Real.sinhWindow_of_le habs, hsq]
  have hker_2 : regSincKernel 51 (sinhWindow 1 51 2) (1 / 102 - (2 : ℤ) / 51) =
      -(2 / (3 * Real.pi)) * w₃ := by
    rw [regSincKernel_apply, sinhWindow_apply]
    have harg1 : (51 : ℝ) * Real.pi * (1 / 102 - ((2 : ℤ) : ℝ) / 51) = -(3 * Real.pi / 2) := by
      norm_num; ring
    have hsinc3 : Real.sinc (3 * Real.pi / 2) = -(2 / (3 * Real.pi)) := by
      rw [Real.sinc_of_ne_zero (by positivity),
        show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add,
        Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      field_simp [Real.pi_ne_zero]; ring
    have habs : |1 / 102 - ((2 : ℤ) : ℝ) / 51| ≤ ((2 : ℕ) : ℝ) / 51 := by norm_num
    have hsq : Real.sqrt (1 - ((1 / 102 - ((2 : ℤ) : ℝ) / 51) / (((2 : ℕ) : ℝ) / 51)) ^ 2) =
        Real.sqrt 7 / 4 := by
      rw [show 1 - ((1 / 102 - ((2 : ℤ) : ℝ) / 51) / (((2 : ℕ) : ℝ) / 51)) ^ 2 = 7 / 16 by
          norm_num,
        Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [harg1, Real.sinc_neg, hsinc3, Real.sinhWindow_of_le habs, hsq]
  have hdiff_eq : testBandlimitedFn 1 (1 / 102) -
      regShannonSum 51 (sinhWindow 1 51 2) (testBandlimitedFn 1) (1 / 102) =
      ((Real.sqrt (4 / 5) * (f_nr (1 / 102) -
        (w₁ * (2 / Real.pi) * (f_nr 0 + f_nr (1 / 51)) -
          w₃ * (2 / (3 * Real.pi)) * (f_nr (-1 / 51) + f_nr (2 / 51)))) : ℝ) : ℂ) := by
    rw [htsum_eq, show Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hf_val, hf_val, hf_val, hf_val, hf_val, hker_m1, hker_0, hker_1, hker_2]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zero_div]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    congr 1; ring
  have hf0_eq : f_nr 0 = 1 := by
    dsimp only [f_nr]
    rw [mul_zero, Real.sinc_zero, zero_sub, mul_neg, mul_one, Real.sinc_neg, Real.sinc_pi]
    ring
  have hf1_ub : f_nr (1 / 51) ≤ 101 / 100 := by
    dsimp only [f_nr]
    have hshift : Real.sinc (Real.pi * (1 / 51 - 1)) = (1 / 50) * Real.sinc (Real.pi / 51) := by
      have harg : Real.pi * (1 / 51 - 1) = -(50 * (Real.pi / 51)) := by ring
      rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero (by positivity)]
      have hsin : Real.sin (50 * (Real.pi / 51)) = Real.sin (Real.pi / 51) := by
        rw [show 50 * (Real.pi / 51) = Real.pi - Real.pi / 51 by ring, Real.sin_pi_sub]
      rw [hsin]; field_simp [Real.pi_ne_zero]
    rw [show Real.pi * (1 / 51 : ℝ) = Real.pi / 51 by ring, hshift]
    have hs1 : Real.sinc (Real.pi / 51) ≤ 1 := (abs_le.mp (Real.abs_sinc_le_one _)).2
    linarith
  have hf_half_lb : 10047 / 10000 ≤ f_nr (1 / 102) := by
    dsimp only [f_nr]
    have hshift : Real.sinc (Real.pi * (1 / 102 - 1)) = (1 / 101) * Real.sinc (Real.pi / 102) := by
      have harg : Real.pi * (1 / 102 - 1) = -(101 * (Real.pi / 102)) := by ring
      rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero (by positivity)]
      have hsin : Real.sin (101 * (Real.pi / 102)) = Real.sin (Real.pi / 102) := by
        rw [show 101 * (Real.pi / 102) = Real.pi - Real.pi / 102 by ring, Real.sin_pi_sub]
      rw [hsin]; field_simp [Real.pi_ne_zero]
    rw [show Real.pi * (1 / 102 : ℝ) = Real.pi / 102 by ring, hshift]
    have hs : 1 - (31416 / 10000 / 102 : ℝ) ^ 2 / 6 ≤ Real.sinc (Real.pi / 102) :=
      sinc_pos_div_lower (by positivity) (by linarith)
    linarith
  have hfm1_lb : 9897 / 10000 ≤ f_nr (-1 / 51) := by
    dsimp only [f_nr]
    have hshift : Real.sinc (Real.pi * (-1 / 51 - 1)) = -(1 / 52) * Real.sinc (Real.pi / 51) := by
      have harg : Real.pi * (-1 / 51 - 1) = -(52 * (Real.pi / 51)) := by ring
      rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero (by positivity)]
      have hsin : Real.sin (52 * (Real.pi / 51)) = -Real.sin (Real.pi / 51) := by
        rw [show 52 * (Real.pi / 51) = Real.pi + Real.pi / 51 by ring, Real.sin_add,
          Real.sin_pi, Real.cos_pi]
        ring
      rw [hsin]; field_simp [Real.pi_ne_zero]
    rw [show Real.pi * (-1 / 51 : ℝ) = -(Real.pi / 51) by ring, Real.sinc_neg, hshift]
    have hs : 1 - (31416 / 10000 / 51 : ℝ) ^ 2 / 6 ≤ Real.sinc (Real.pi / 51) :=
      sinc_pos_div_lower (by positivity) (by linarith)
    linarith
  have hf2_lb : 10178 / 10000 ≤ f_nr (2 / 51) := by
    dsimp only [f_nr]
    have hshift : Real.sinc (Real.pi * (2 / 51 - 1)) = (2 / 49) * Real.sinc (2 * Real.pi / 51) := by
      have harg : Real.pi * (2 / 51 - 1) = -(49 * Real.pi / 51) := by ring
      rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero (by positivity)]
      have hsin : Real.sin (49 * Real.pi / 51) = Real.sin (2 * Real.pi / 51) := by
        rw [show 49 * Real.pi / 51 = Real.pi - 2 * Real.pi / 51 by ring, Real.sin_pi_sub]
      rw [hsin]; field_simp [Real.pi_ne_zero]
    rw [show Real.pi * (2 / 51 : ℝ) = 2 * Real.pi / 51 by ring, hshift]
    have hs : 1 - (2 * (31416 / 10000) / 51 : ℝ) ^ 2 / 6 ≤ Real.sinc (2 * Real.pi / 51) :=
      sinc_pos_div_lower (by positivity) (by linarith)
    linarith
  have hpi_inv1 : 2 / Real.pi < 2 / (314159 / 100000) := by
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
  have hpi_inv3 : 2 / (3 * (31416 / 10000)) < 2 / (3 * Real.pi) := by
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have hw1_nn : 0 ≤ w₁ := div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
    (Real.sinh_pos_iff.mpr (by linarith)).le
  have hterm_pos : 0 < f_nr 0 + f_nr (1 / 51) := by
    have : 0 ≤ f_nr (1 / 51) := by
      rw [show f_nr (1 / 51) = (101 / 100) * Real.sinc (Real.pi / 51) by
        dsimp only [f_nr]
        have hshift : Real.sinc (Real.pi * (1 / 51 - 1)) = (1 / 50) * Real.sinc (Real.pi / 51) := by
          have harg : Real.pi * (1 / 51 - 1) = -(50 * (Real.pi / 51)) := by ring
          rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
            Real.sinc_of_ne_zero (by positivity)]
          have hsin : Real.sin (50 * (Real.pi / 51)) = Real.sin (Real.pi / 51) := by
            rw [show 50 * (Real.pi / 51) = Real.pi - Real.pi / 51 by ring, Real.sin_pi_sub]
          rw [hsin]; field_simp [Real.pi_ne_zero]
        rw [show Real.pi * (1 / 51 : ℝ) = Real.pi / 51 by ring, hshift]; ring]
      exact mul_nonneg (by norm_num) (Real.sinc_nonneg_of_abs_le_pi
        (abs_le.mpr ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩))
    linarith [hf0_eq]
  have hsub1 : w₁ * (2 / Real.pi) * (f_nr 0 + f_nr (1 / 51)) ≤
      (8225 / 10000) * (2 / (314159 / 100000)) * (201 / 100) := by
    have h1 : w₁ * (2 / Real.pi) ≤ (8225 / 10000) * (2 / (314159 / 100000)) :=
      mul_le_mul hw1_ub hpi_inv1.le (by positivity) (by norm_num)
    exact mul_le_mul h1 (by linarith) hterm_pos.le (by norm_num)
  have hsub2 : (124 / 1000 : ℝ) * (2 / (3 * (31416 / 10000))) * (9897 / 10000 + 10178 / 10000) ≤
      w₃ * (2 / (3 * Real.pi)) * (f_nr (-1 / 51) + f_nr (2 / 51)) := by
    have h1 : (124 / 1000 : ℝ) * (2 / (3 * (31416 / 10000))) ≤ w₃ * (2 / (3 * Real.pi)) :=
      mul_le_mul hw3_lb hpi_inv3.le (by norm_num) (by linarith)
    exact mul_le_mul h1 (by linarith) (by norm_num) (by positivity)
  have hdiff_nr : 46 / 10000 < f_nr (1 / 102) -
      (w₁ * (2 / Real.pi) * (f_nr 0 + f_nr (1 / 51)) -
        w₃ * (2 / (3 * Real.pi)) * (f_nr (-1 / 51) + f_nr (2 / 51))) := by
    linarith
  have hsqrt45 : (89 / 100 : ℝ) < Real.sqrt (4 / 5) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 89 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
  have hpos_val : 1 / 250 < Real.sqrt (4 / 5) * (f_nr (1 / 102) -
      (w₁ * (2 / Real.pi) * (f_nr 0 + f_nr (1 / 51)) -
        w₃ * (2 / (3 * Real.pi)) * (f_nr (-1 / 51) + f_nr (2 / 51)))) := by
    nlinarith
  have hlt := hpos_val.trans_le (le_abs_self _)
  linarith

end Papers.arxiv_2306_17594

end

