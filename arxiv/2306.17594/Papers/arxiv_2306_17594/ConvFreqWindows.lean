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
public import PaperLib.Analysis.Gabor.SplineWindow

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution Frequency Windows, B-Splines, and Natterer's Mollifier

Formalization of the convolutional frequency-window construction,
general order-`n` centered cardinal B-spline examples, `C^1`/`C^∞`
regularity propagation, and Natterer's infinitely differentiable mollifier
in Section 3 of Kircheis, Potts, and Tasche,
*On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`), under standard
Lean axioms.

## Main declarations

* General convolution construction and smoothness propagation:
  `convFreqWindow_mem_isFreqWindow`, `invFourierWindow_convFreqWindow`,
  `contDiff_succ_convFreqWindow`, `contDiff_convFreqWindow`
* Centered cardinal B-spline densities (`Example Ex:conv_Bspline`):
  `bsplineDensity`, `bsplineDensity_admissible`, `invFourierWindow_bsplineDensity`,
  `bspline1_convTimeWindow_eq_linTimeWindow`, `bspline2_freqWindow_and_invFourier`,
  `bspline2_truncation_error`
* Natterer's mollifier (`Example Ex:Natterer`):
  `nattererDensity_admissible`, `nattererFreqWindow_admissible`

## Source correspondence (`Shannonsampl.tex`)

* `\label{Lemma:convwithrho}`, `\label{eq:psiconv}`:
  `convFreqWindow_mem_isFreqWindow`, `invFourierWindow_convFreqWindow`,
  `contDiff_succ_convFreqWindow`, `contDiff_convFreqWindow`
* `\label{Ex:conv_Bspline}`, `\label{eq:psi_conv2}`: `bsplineDensity`,
  `bsplineDensity_admissible`, `invFourierWindow_bsplineDensity`,
  `bspline1_convTimeWindow_eq_linTimeWindow`, `bspline2_freqWindow_and_invFourier`,
  `bspline2_truncation_error`
* `\label{Ex:Natterer}`: `nattererDensity_admissible`, `nattererFreqWindow_admissible`

## Formalization Notes

None in Section 3.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. General Convolution Construction and Smoothness Propagation -/

private lemma convFreqWindow_eq_integral_shift (N L : ℝ) (ρ : ℝ → ℝ) (v : ℝ) :
    convFreqWindow N L ρ v = ∫ w in (v - (N + L) / 4)..(v + (N + L) / 4), ρ w := by
  rw [convFreqWindow_apply, intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ ρ w) v]
  congr 1; ring

private lemma convFreqWindow_even {N L : ℝ} {ρ : ℝ → ℝ} (hρ_even : Function.Even ρ) :
    Function.Even (convFreqWindow N L ρ) := by
  intro v
  rw [convFreqWindow_apply, convFreqWindow_apply,
    show (∫ w in (-(N + L) / 4)..((N + L) / 4), ρ (-v - w)) =
      ∫ w in (-(N + L) / 4)..((N + L) / 4), ρ (-v + -w) from
      intervalIntegral.integral_congr fun w _ ↦ by congr 1,
    intervalIntegral.integral_comp_neg (fun w : ℝ ↦ ρ (-v + w))]
  simp only [neg_neg, neg_div]
  refine intervalIntegral.integral_congr fun w _ ↦ ?_
  rw [show -v + w = -(v - w) by ring, hρ_even (v - w)]

private lemma convFreqWindow_eq_zero_of_le_abs {N L : ℝ} (hN : 0 ≤ N) (hNL : N < L) {ρ : ℝ → ℝ}
    (hρ_even : Function.Even ρ) (hρ_supp : ∀ v : ℝ, (L - N) / 4 < |v| → ρ v = 0)
    {v : ℝ} (hv : L / 2 ≤ |v|) : convFreqWindow N L ρ v = 0 := by
  have h_zero_nonneg : ∀ u : ℝ, L / 2 ≤ u → convFreqWindow N L ρ u = 0 := by
    intro u hu
    have hpos_sum : 0 < N + L := by linarith [sub_pos.mpr hNL]
    rw [convFreqWindow_eq_integral_shift, intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_zero_of_forall_eq_zero]
    intro w hw; apply hρ_supp; rw [abs_of_pos (by linarith [hw.1])]; linarith [hw.1]
  rcases le_or_gt 0 v with hv0 | hv0
  · exact h_zero_nonneg v (by rwa [abs_of_nonneg hv0] at hv)
  · rw [← neg_neg v, convFreqWindow_even hρ_even (-v)]
    exact h_zero_nonneg (-v) (by rwa [abs_of_neg hv0] at hv)

private lemma continuous_convFreqWindow {N L : ℝ} {ρ : ℝ → ℝ} (hρ_int : Integrable ρ volume) :
    Continuous (convFreqWindow N L ρ) := by
  have hprim : Continuous fun x : ℝ ↦ ∫ w in (0 : ℝ)..x, ρ w :=
    intervalIntegral.continuous_primitive (fun a b ↦ hρ_int.intervalIntegrable) 0
  have heq : convFreqWindow N L ρ = fun v : ℝ ↦
      (∫ w in (0 : ℝ)..(v + (N + L) / 4), ρ w) - (∫ w in (0 : ℝ)..(v - (N + L) / 4), ρ w) := by
    ext v; rw [convFreqWindow_eq_integral_shift, ← intervalIntegral.integral_add_adjacent_intervals
      (hρ_int.intervalIntegrable (a := 0) (b := v - (N + L) / 4))
      (hρ_int.intervalIntegrable (a := v - (N + L) / 4) (b := v + (N + L) / 4))]; ring
  rw [heq]; exact (hprim.comp (by fun_prop)).sub (hprim.comp (by fun_prop))

/-- Convolution construction of frequency window functions (`Lemma Lemma:convwithrho`). -/
theorem convFreqWindow_mem_isFreqWindow {N L : ℝ} (hN : 0 ≤ N) (hNL : N < L) {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ v : ℝ, 0 ≤ ρ v) (hρ_even : Function.Even ρ)
    (hρ_int : Integrable ρ volume) (hρ_supp : ∀ v : ℝ, (L - N) / 4 < |v| → ρ v = 0)
    (hρ_one : ∫ v : ℝ, ρ v = 1) :
    IsFreqWindow N L (convFreqWindow N L ρ) ∧
      (∀ v : ℝ, |v| ≤ N / 2 → convFreqWindow N L ρ v = 1) ∧
      (∀ v : ℝ, L / 2 ≤ |v| → convFreqWindow N L ρ v = 0) := by
  have hLN : 0 < L - N := sub_pos.mpr hNL
  set R := (L - N) / 4
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have h_one : ∀ v : ℝ, |v| ≤ N / 2 → convFreqWindow N L ρ v = 1 := by
    intro v hv; have hv_bounds := abs_le.mp hv
    rw [convFreqWindow_eq_integral_shift, intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_eq_integral_of_forall_compl_eq_zero, hρ_one]
    intro w hw; apply hρ_supp; rw [mem_Icc, not_and_or, not_le, not_le] at hw; dsimp only [R]
    rcases hw with hw1 | hw2
    · rw [abs_of_neg (by linarith)]; linarith [hv_bounds.1]
    · rw [abs_of_pos (by linarith)]; linarith [hv_bounds.2]
  have h_zero : ∀ v : ℝ, L / 2 ≤ |v| → convFreqWindow N L ρ v = 0 := fun _ hv ↦
    convFreqWindow_eq_zero_of_le_abs hN hNL hρ_even hρ_supp hv
  have h_anti : AntitoneOn (convFreqWindow N L ρ) (Icc (N / 2) (L / 2)) := by
    intro x hx y hy hxy
    have htrunc : ∀ v ∈ Icc (N / 2) (L / 2),
        convFreqWindow N L ρ v = ∫ w in (v - (N + L) / 4)..R, ρ w := by
      intro v hv
      rw [convFreqWindow_eq_integral_shift, ← intervalIntegral.integral_add_adjacent_intervals
        (hρ_int.intervalIntegrable (a := v - (N + L) / 4) (b := R))
        (hρ_int.intervalIntegrable (a := R) (b := v + (N + L) / 4))]
      have htail0 : ∫ w in R..(v + (N + L) / 4), ρ w = 0 := by
        rw [intervalIntegral.integral_of_le (by dsimp only [R]; linarith [hv.1]),
          setIntegral_eq_zero_of_forall_eq_zero]
        intro w hw; apply hρ_supp; rw [abs_of_pos (lt_trans hR_pos hw.1)]; exact hw.1
      rw [htail0, add_zero]
    rw [htrunc x hx, htrunc y hy]
    refine intervalIntegral.integral_mono_interval (by linarith)
      (by dsimp only [R]; linarith [hy.2]) le_rfl (.of_forall fun w ↦ hρ_nonneg w)
      hρ_int.intervalIntegrable
  refine ⟨?_, h_one, h_zero⟩
  rw [isFreqWindow_iff]
  refine ⟨(@continuous_convFreqWindow N L ρ hρ_int).continuousOn, h_anti,
    h_one (N / 2) (by rw [abs_of_nonneg (by linarith)]),
    h_zero (L / 2) (by rw [abs_of_pos (by linarith)])⟩

/-- Inverse Fourier transform of a convolution frequency window. -/
theorem invFourierWindow_convFreqWindow {N L : ℝ} (hN : 0 < N) (hNL : N < L) {ρ : ℝ → ℝ}
    (hρ_even : Function.Even ρ) (hρ_int : Integrable ρ volume)
    (hρ_supp : ∀ v : ℝ, (L - N) / 4 < |v| → ρ v = 0) (t : ℝ) :
    invFourierWindow L (convFreqWindow N L ρ) t = convTimeWindow N L
      (fun s : ℝ ↦ 2 * ∫ v in (0 : ℝ)..((L - N) / 4), ρ v * Real.cos (2 * Real.pi * v * s)) t := by
  have hL : 0 < L := by linarith
  have hLN : 0 < L - N := sub_pos.mpr hNL
  have hNL_sum : 0 < N + L := by linarith
  set R := (L - N) / 4; have hR_pos : 0 < R := by dsimp only [R]; positivity
  set A := (N + L) / 4; have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hcont_ψ := @continuous_convFreqWindow N L ρ hρ_int
  have heven_ψ := convFreqWindow_even (N := N) (L := L) hρ_even
  have h_half_to_symm : invFourierWindow L (convFreqWindow N L ρ) t =
      ∫ v in (-L / 2)..(L / 2), convFreqWindow N L ρ v * Real.cos (2 * Real.pi * v * t) := by
    have hcont_prod : Continuous fun v : ℝ ↦
        convFreqWindow N L ρ v * Real.cos (2 * Real.pi * v * t) := hcont_ψ.mul (by fun_prop)
    rw [invFourierWindow_apply, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_prod.intervalIntegrable (-L / 2) 0) (hcont_prod.intervalIntegrable 0 (L / 2))]
    have hneg : ∫ v in (-L / 2)..(0 : ℝ), convFreqWindow N L ρ v * Real.cos (2 * Real.pi * v * t) =
        ∫ v in (0 : ℝ)..(L / 2), convFreqWindow N L ρ v * Real.cos (2 * Real.pi * v * t) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun v : ℝ ↦ convFreqWindow N L ρ v * Real.cos (2 * Real.pi * v * t)) (a := 0) (b := L / 2)
      simp only [neg_zero] at hcomp; rw [← neg_div] at hcomp; rw [← hcomp]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [heven_ψ v, show 2 * Real.pi * -v * t = -(2 * Real.pi * v * t) by ring, Real.cos_neg]
    rw [hneg, two_mul]
  have h_symm_to_line :
      (∫ v in (-L / 2)..(L / 2), convFreqWindow N L ρ v * Real.cos (2 * Real.pi * v * t)) =
      ∫ v : ℝ, (∫ w in Ioc (-A) A, ρ (v - w)) * Real.cos (2 * Real.pi * v * t) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only; rw [convFreqWindow_apply, intervalIntegral.integral_of_le (by linarith)]
      congr 2; simp only [A]; ring_nf
    · intro v hv; rw [mem_Ioc, not_and_or, not_lt, not_le] at hv
      have hge : L / 2 ≤ |v| := by
        rcases hv with hv1 | hv2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [convFreqWindow_eq_zero_of_le_abs hN.le hNL hρ_even hρ_supp hge, zero_mul]
  have hprod_int : Integrable
      (Function.uncurry fun v w : ℝ ↦ ρ (v - w) * Real.cos (2 * Real.pi * v * t))
      (volume.prod (volume.restrict (Ioc (-A) A))) := by
    have hqmp : MeasureTheory.QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
        (volume.prod (volume.restrict (Ioc (-A) A))) volume :=
      MeasureTheory.quasiMeasurePreserving_sub volume (volume.restrict (Ioc (-A) A))
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun v w : ℝ ↦ ρ (v - w) * Real.cos (2 * Real.pi * v * t))
        (volume.prod (volume.restrict (Ioc (-A) A))) :=
      (hρ_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).mul
        (Continuous.aestronglyMeasurable
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos (2 * Real.pi * p.1 * t)))
    have hdom : Integrable (Function.uncurry fun v w : ℝ ↦ ‖ρ (v - w)‖)
        (volume.prod (volume.restrict (Ioc (-A) A))) := by
      have : Fact (volume (Ioc (-A) A) < ⊤) := ⟨measure_Ioc_lt_top⟩
      rw [integrable_prod_iff' (f := Function.uncurry fun v w : ℝ ↦ ‖ρ (v - w)‖)
        (hρ_int.norm.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)]
      refine ⟨.of_forall fun w ↦ hρ_int.norm.comp_sub_right w, ?_⟩
      dsimp only [Function.uncurry]
      have hconst : (fun w : ℝ ↦ ∫ v : ℝ, ‖‖ρ (v - w)‖‖) = fun _ : ℝ ↦ ∫ u : ℝ, ‖ρ u‖ := by
        ext w; simp only [norm_norm]
        exact MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ ‖ρ u‖) w
      rw [hconst]; exact integrable_const _
    refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hfubini :
      (∫ v : ℝ, (∫ w in Ioc (-A) A, ρ (v - w)) * Real.cos (2 * Real.pi * v * t)) =
      ∫ w in Ioc (-A) A, ∫ v : ℝ, ρ (v - w) * Real.cos (2 * Real.pi * v * t) := by
    have hmul_in : (fun v : ℝ ↦ (∫ w in Ioc (-A) A, ρ (v - w)) * Real.cos (2 * Real.pi * v * t)) =
        fun v : ℝ ↦ ∫ w in Ioc (-A) A, ρ (v - w) * Real.cos (2 * Real.pi * v * t) := by
      ext v; rw [MeasureTheory.integral_mul_const]
    rw [hmul_in]; exact MeasureTheory.integral_integral_swap hprod_int
  set Cρ : ℝ := ∫ u : ℝ, ρ u * Real.cos (2 * Real.pi * u * t)
  have hinner_eval : ∀ w : ℝ, (∫ v : ℝ, ρ (v - w) * Real.cos (2 * Real.pi * v * t)) =
      Cρ * Real.cos (2 * Real.pi * w * t) := by
    intro w; rw [← MeasureTheory.integral_add_right_eq_self
      (fun v : ℝ ↦ ρ (v - w) * Real.cos (2 * Real.pi * v * t)) w]
    have hexp : (fun u : ℝ ↦ ρ (u + w - w) * Real.cos (2 * Real.pi * (u + w) * t)) =
        fun u : ℝ ↦ ρ u * Real.cos (2 * Real.pi * u * t) * Real.cos (2 * Real.pi * w * t) -
          ρ u * Real.sin (2 * Real.pi * u * t) * Real.sin (2 * Real.pi * w * t) := by
      ext u; rw [add_sub_cancel_right,
        show 2 * Real.pi * (u + w) * t = 2 * Real.pi * u * t + 2 * Real.pi * w * t by ring,
        Real.cos_add]; ring
    have hint_c : Integrable
        (fun u : ℝ ↦ ρ u * Real.cos (2 * Real.pi * u * t) * Real.cos (2 * Real.pi * w * t))
        volume := ((hρ_int.bdd_mul
        (by fun_prop : Continuous fun u : ℝ ↦ Real.cos (2 * Real.pi * u * t)).aestronglyMeasurable
        (.of_forall fun u ↦ Real.abs_cos_le_one _)).congr
        (.of_forall fun u ↦ mul_comm _ _)).mul_const _
    have hint_s : Integrable
        (fun u : ℝ ↦ ρ u * Real.sin (2 * Real.pi * u * t) * Real.sin (2 * Real.pi * w * t))
        volume := ((hρ_int.bdd_mul
        (by fun_prop : Continuous fun u : ℝ ↦ Real.sin (2 * Real.pi * u * t)).aestronglyMeasurable
        (.of_forall fun u ↦ Real.abs_sin_le_one _)).congr
        (.of_forall fun u ↦ mul_comm _ _)).mul_const _
    have hodd_zero : ∫ u : ℝ, ρ u * Real.sin (2 * Real.pi * u * t) = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self (μ := volume)
        (fun u : ℝ ↦ ρ u * Real.sin (2 * Real.pi * u * t))
      have hodd : (fun u : ℝ ↦ ρ (-u) * Real.sin (2 * Real.pi * -u * t)) =
          fun u : ℝ ↦ -(ρ u * Real.sin (2 * Real.pi * u * t)) := by
        ext u; rw [hρ_even u, show 2 * Real.pi * -u * t = -(2 * Real.pi * u * t) by ring,
          Real.sin_neg, mul_neg]
      rw [hodd, integral_neg] at hneg; linarith
    rw [hexp, integral_sub hint_c hint_s, integral_mul_const, integral_mul_const,
      hodd_zero, zero_mul, sub_zero]
  have houter_eval : (∫ w in Ioc (-A) A, Real.cos (2 * Real.pi * w * t)) =
      ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) := by
    rw [← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_congr (g := fun w : ℝ ↦ Real.cos ((2 * Real.pi * t) * w + 0))
        (fun w _ ↦ by congr 1; ring), integral_cos_lin]
    by_cases ht : t = 0
    · subst ht; simp [A]; ring
    · have hω : 2 * Real.pi * t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω,
        Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) Real.pi_ne_zero) ht)]
      dsimp only [A]
      rw [show 2 * Real.pi * t * ((N + L) / 4) + 0 = ((N + L) / 2) * Real.pi * t by ring,
        show 2 * Real.pi * t * -((N + L) / 4) + 0 = -(((N + L) / 2) * Real.pi * t) by ring,
        Real.sin_neg]
      field_simp [hNL_sum.ne', Real.pi_ne_zero, ht]; ring
  have hCρ_eval : Cρ = 2 * ∫ v in (0 : ℝ)..R, ρ v * Real.cos (2 * Real.pi * v * t) := by
    have hint_full : Integrable (fun u : ℝ ↦ ρ u * Real.cos (2 * Real.pi * u * t)) volume :=
      (hρ_int.bdd_mul
        (by fun_prop : Continuous fun u : ℝ ↦ Real.cos (2 * Real.pi * u * t)).aestronglyMeasurable
        (.of_forall fun u ↦ Real.abs_cos_le_one _)).congr (.of_forall fun u ↦ mul_comm _ _)
    have hline_to_symm : Cρ = ∫ u in (-R)..R, ρ u * Real.cos (2 * Real.pi * u * t) := by
      dsimp only [Cρ]; rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro u hu; rw [mem_Icc, not_and_or, not_le, not_le] at hu
      have hgt : R < |u| := by
        rcases hu with hu1 | hu2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hρ_supp u hgt, zero_mul]
    rw [hline_to_symm, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_full.intervalIntegrable (a := -R) (b := 0))
      (hint_full.intervalIntegrable (a := 0) (b := R))]
    have hneg : ∫ u in (-R)..(0 : ℝ), ρ u * Real.cos (2 * Real.pi * u * t) =
        ∫ u in (0 : ℝ)..R, ρ u * Real.cos (2 * Real.pi * u * t) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ ρ u * Real.cos (2 * Real.pi * u * t)) (a := (0 : ℝ)) (b := R)
      simp only [neg_zero] at hcomp; rw [← hcomp]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hρ_even u, show 2 * Real.pi * -u * t = -(2 * Real.pi * u * t) by ring, Real.cos_neg]
    rw [hneg]; ring
  rw [h_half_to_symm, h_symm_to_line, hfubini]; simp_rw [hinner_eval]
  rw [MeasureTheory.integral_const_mul, houter_eval, hCρ_eval, convTimeWindow_apply]; ring

private lemma hasDerivAt_convFreqWindow {N L : ℝ} {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (v : ℝ) :
    HasDerivAt (convFreqWindow N L ρ)
      (ρ (v + (N + L) / 4) - ρ (v - (N + L) / 4)) v := by
  have hprim : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ∫ w in (0 : ℝ)..y, ρ w) (ρ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable 0 x)
      hρ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hρ_cont.continuousAt
  have heq : convFreqWindow N L ρ = fun y : ℝ ↦
      (∫ w in (0 : ℝ)..(y + (N + L) / 4), ρ w) -
        (∫ w in (0 : ℝ)..(y - (N + L) / 4), ρ w) := by
    ext y
    rw [convFreqWindow_eq_integral_shift, ← intervalIntegral.integral_add_adjacent_intervals
      (hρ_cont.intervalIntegrable 0 (y - (N + L) / 4))
      (hρ_cont.intervalIntegrable (y - (N + L) / 4) (y + (N + L) / 4))]
    ring
  rw [heq]
  have hd1 := ((hprim (v + (N + L) / 4)).comp v ((hasDerivAt_id v).add_const _)).congr_deriv
    (by ring)
  have hd2 := ((hprim (v - (N + L) / 4)).comp v ((hasDerivAt_id v).sub_const _)).congr_deriv
    (by ring)
  exact hd1.sub hd2

/-- If `ρ : ℝ → ℝ` is `C^n`, then the convolved frequency window `convFreqWindow N L ρ` is
`C^{n + 1}` (`Section 3`, convolutional smoothing). -/
theorem contDiff_succ_convFreqWindow {N L : ℝ} {ρ : ℝ → ℝ} {n : ℕ}
    (hρ : ContDiff ℝ (n : ℕ∞) ρ) :
    ContDiff ℝ ((n + 1 : ℕ) : ℕ∞) (convFreqWindow N L ρ) := by
  rw [show (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 by norm_cast,
    contDiff_succ_iff_deriv]
  have hderiv : ∀ v : ℝ,
      HasDerivAt (convFreqWindow N L ρ) (ρ (v + (N + L) / 4) - ρ (v - (N + L) / 4)) v :=
    hasDerivAt_convFreqWindow hρ.continuous
  refine ⟨fun v ↦ (hderiv v).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
  have hdeq : deriv (convFreqWindow N L ρ) =
      fun v : ℝ ↦ ρ (v + (N + L) / 4) - ρ (v - (N + L) / 4) :=
    funext fun v ↦ (hderiv v).deriv
  rw [hdeq]
  exact (hρ.comp (contDiff_id.add contDiff_const)).sub
    (hρ.comp (contDiff_id.sub contDiff_const))

/-- If `ρ : ℝ → ℝ` is `C^∞`, then `convFreqWindow N L ρ` is `C^∞` (`Section 3`). -/
theorem contDiff_convFreqWindow {N L : ℝ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (convFreqWindow N L ρ) := by
  rw [contDiff_infty]
  intro n
  exact (contDiff_succ_convFreqWindow (contDiff_infty.mp hρ n)).of_le
    (by exact_mod_cast Nat.le_succ n)

/-! ### 2. Centered Cardinal B-Spline Densities (`Example Ex:conv_Bspline`) -/

/-- Scaled centered cardinal B-spline mollifier
`ρ_n(v) = (2 n / (L - N)) M_n(2 n v / (L - N))` (`Example Ex:conv_Bspline`), built on the
canonical `Gabor.centeredBSpline n`. -/
def bsplineDensity (N L : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (2 * (n : ℝ) / (L - N)) * Gabor.centeredBSpline n ((2 * (n : ℝ) / (L - N)) * v)

theorem bsplineDensity_def (N L : ℝ) (n : ℕ) :
    bsplineDensity N L n = fun v : ℝ ↦
      (2 * (n : ℝ) / (L - N)) * Gabor.centeredBSpline n ((2 * (n : ℝ) / (L - N)) * v) := by
  unfold bsplineDensity; rfl

@[simp, grind =]
theorem bsplineDensity_apply (N L : ℝ) (n : ℕ) (v : ℝ) :
    bsplineDensity N L n v =
      (2 * (n : ℝ) / (L - N)) * Gabor.centeredBSpline n ((2 * (n : ℝ) / (L - N)) * v) := by
  unfold bsplineDensity; rfl

private lemma centeredBSpline_mul_sin_integral_zero (n : ℕ) (ω : ℝ) :
    ∫ u : ℝ, Gabor.centeredBSpline n u * Real.sin (ω * u) = 0 := by
  have hneg := MeasureTheory.integral_neg_eq_self (μ := volume)
    (fun u : ℝ ↦ Gabor.centeredBSpline n u * Real.sin (ω * u))
  have hodd : (fun u : ℝ ↦ Gabor.centeredBSpline n (-u) * Real.sin (ω * -u)) =
      fun u : ℝ ↦ -(Gabor.centeredBSpline n u * Real.sin (ω * u)) := by
    ext u; rw [Gabor.centeredBSpline_even n u, mul_neg, Real.sin_neg, mul_neg]
  rw [hodd, integral_neg] at hneg
  linarith

private lemma integral_centeredBSpline_mul_cos {n : ℕ} (hn : 1 ≤ n) (ω : ℝ) :
    ∫ u : ℝ, Gabor.centeredBSpline n u * Real.cos (ω * u) = (Real.sinc (ω / 2)) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (fun u : ℝ ↦ Gabor.centeredBSpline 1 u * Real.cos (ω * u)) =
        Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun u : ℝ ↦ Real.cos (ω * u)) := by
      ext u; rw [Gabor.centeredBSpline_one_apply]
      by_cases hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · have hu' : u ∈ Icc (-(1 : ℝ) / 2) (1 / 2) := by simpa [neg_div] using hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu', one_mul]
      · have hu' : u ∉ Icc (-(1 : ℝ) / 2) (1 / 2) := by simpa [neg_div] using hu
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu', zero_mul]
    rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_congr (g := fun u : ℝ ↦ Real.cos (ω * u + 0))
        (fun u _ ↦ by congr 1; ring), integral_cos_lin]
    simp only [pow_one]
    by_cases hω : ω = 0
    · subst hω; simp [Real.sinc_zero]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω,
        Real.sinc_of_ne_zero (div_ne_zero hω two_ne_zero)]
      rw [show ω * (1 / 2 : ℝ) + 0 = ω / 2 by ring,
        show ω * (-1 / 2 : ℝ) + 0 = -(ω / 2) by ring, Real.sin_neg]
      field_simp [hω]; ring
  | succ k hk ih =>
    let Bk : ℝ → ℝ := Gabor.centeredBSpline k
    let B1 : ℝ → ℝ := Gabor.centeredBSpline 1
    have hconv : ∀ u : ℝ, Gabor.centeredBSpline (k + 1) u = ∫ y : ℝ, Bk y * B1 (u - y) := by
      intro u; rw [Gabor.centeredBSpline_succ hk, MeasureTheory.convolution_mul]
    simp_rw [hconv]
    have hprod_int : Integrable
        (Function.uncurry fun u y : ℝ ↦ (Bk y * B1 (u - y)) * Real.cos (ω * u))
        (volume.prod volume) := by
      have hqmp_snd : MeasureTheory.QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ)
          (volume.prod volume) volume := Measure.quasiMeasurePreserving_snd
      have hqmp_sub : MeasureTheory.QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
          (volume.prod volume) volume := MeasureTheory.quasiMeasurePreserving_sub volume volume
      have hmeas_b : AEStronglyMeasurable
          (Function.uncurry fun u y : ℝ ↦ Bk y * B1 (u - y)) (volume.prod volume) :=
        ((Gabor.integrable_centeredBSpline k).aestronglyMeasurable.comp_quasiMeasurePreserving
          hqmp_snd).mul
          ((Gabor.integrable_centeredBSpline 1).aestronglyMeasurable.comp_quasiMeasurePreserving
            hqmp_sub)
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun u y : ℝ ↦ (Bk y * B1 (u - y)) * Real.cos (ω * u))
          (volume.prod volume) :=
        hmeas_b.mul
          (Continuous.aestronglyMeasurable
            (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos (ω * p.1)))
      have hmeas_norm :
          AEStronglyMeasurable (Function.uncurry fun u y : ℝ ↦ ‖Bk y * B1 (u - y)‖)
            (volume.prod volume) := hmeas_b.norm
      have hdom : Integrable (Function.uncurry fun u y : ℝ ↦ ‖Bk y * B1 (u - y)‖)
          (volume.prod volume) := by
        rw [integrable_prod_iff' hmeas_norm]
        refine ⟨.of_forall fun y ↦ ?_, ?_⟩
        · change Integrable (fun u : ℝ ↦ ‖Bk y * B1 (u - y)‖) volume
          simpa only [norm_mul] using
            ((Gabor.integrable_centeredBSpline 1).norm.comp_sub_right y).const_mul ‖Bk y‖
        · have hslice : (fun y : ℝ ↦ ∫ u : ℝ, ‖Bk y * B1 (u - y)‖) =
              fun y : ℝ ↦ ‖Bk y‖ * ∫ z : ℝ, ‖B1 z‖ := by
            ext y
            simp_rw [norm_mul, integral_const_mul,
              MeasureTheory.integral_sub_right_eq_self (fun z : ℝ ↦ ‖B1 z‖) y]
          simp only [Function.uncurry, norm_norm]
          rw [hslice]
          exact (Gabor.integrable_centeredBSpline k).norm.mul_const _
      refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hfubini :
        (∫ u : ℝ, (∫ y : ℝ, Bk y * B1 (u - y)) * Real.cos (ω * u)) =
        ∫ y : ℝ, Bk y * ∫ u : ℝ, B1 (u - y) * Real.cos (ω * u) := by
      have h1 : (fun u : ℝ ↦ (∫ y : ℝ, Bk y * B1 (u - y)) * Real.cos (ω * u)) =
          fun u : ℝ ↦ ∫ y : ℝ, (Bk y * B1 (u - y)) * Real.cos (ω * u) := by
        ext u; rw [MeasureTheory.integral_mul_const]
      have h2 : (fun y : ℝ ↦ ∫ u : ℝ, (Bk y * B1 (u - y)) * Real.cos (ω * u)) =
          fun y : ℝ ↦ Bk y * ∫ u : ℝ, B1 (u - y) * Real.cos (ω * u) := by
        ext y; simp_rw [mul_assoc, MeasureTheory.integral_const_mul]
      rw [h1, MeasureTheory.integral_integral_swap hprod_int, h2]
    have hinner : ∀ y : ℝ,
        (∫ u : ℝ, B1 (u - y) * Real.cos (ω * u)) = Real.sinc (ω / 2) * Real.cos (ω * y) := by
      intro y
      rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ B1 (u - y) * Real.cos (ω * u)) y]
      have hexp : (fun z : ℝ ↦ B1 (z + y - y) * Real.cos (ω * (z + y))) =
          fun z : ℝ ↦ B1 z * Real.cos (ω * z) * Real.cos (ω * y) -
            B1 z * Real.sin (ω * z) * Real.sin (ω * y) := by
        ext z; rw [add_sub_cancel_right, show ω * (z + y) = ω * z + ω * y by ring, Real.cos_add]
        ring
      have hint_c : Integrable (fun z : ℝ ↦ B1 z * Real.cos (ω * z) * Real.cos (ω * y)) volume :=
        (((Gabor.integrable_centeredBSpline 1).bdd_mul
          (by fun_prop : Continuous fun z : ℝ ↦ Real.cos (ω * z)).aestronglyMeasurable
          (.of_forall fun z ↦ Real.abs_cos_le_one _)).congr
          (.of_forall fun z ↦ mul_comm _ _)).mul_const _
      have hint_s : Integrable (fun z : ℝ ↦ B1 z * Real.sin (ω * z) * Real.sin (ω * y)) volume :=
        (((Gabor.integrable_centeredBSpline 1).bdd_mul
          (by fun_prop : Continuous fun z : ℝ ↦ Real.sin (ω * z)).aestronglyMeasurable
          (.of_forall fun z ↦ Real.abs_sin_le_one _)).congr
          (.of_forall fun z ↦ mul_comm _ _)).mul_const _
      have hbase : ∫ z : ℝ, B1 z * Real.cos (ω * z) = Real.sinc (ω / 2) := by
        have hb1 : (fun z : ℝ ↦ B1 z * Real.cos (ω * z)) =
            Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun z : ℝ ↦ Real.cos (ω * z)) := by
          ext z; dsimp only [B1]; rw [Gabor.centeredBSpline_one_apply]
          by_cases hz : z ∈ Icc (-1 / 2 : ℝ) (1 / 2)
          · have hz' : z ∈ Icc (-(1 : ℝ) / 2) (1 / 2) := by simpa [neg_div] using hz
            rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', one_mul]
          · have hz' : z ∉ Icc (-(1 : ℝ) / 2) (1 / 2) := by simpa [neg_div] using hz
            rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', zero_mul]
        rw [hb1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
          intervalIntegral.integral_congr (g := fun z : ℝ ↦ Real.cos (ω * z + 0))
            (fun z _ ↦ by congr 1; ring), integral_cos_lin]
        by_cases hω : ω = 0
        · subst hω; simp [Real.sinc_zero]; norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω,
            Real.sinc_of_ne_zero (div_ne_zero hω two_ne_zero)]
          rw [show ω * (1 / 2 : ℝ) + 0 = ω / 2 by ring,
            show ω * (-1 / 2 : ℝ) + 0 = -(ω / 2) by ring, Real.sin_neg]
          field_simp [hω]; ring
      rw [hexp, integral_sub hint_c hint_s, integral_mul_const, integral_mul_const,
        centeredBSpline_mul_sin_integral_zero 1 ω, zero_mul, sub_zero, hbase, mul_comm]
    rw [hfubini]
    simp_rw [hinner]
    have hpull : (fun y : ℝ ↦ Bk y * (Real.sinc (ω / 2) * Real.cos (ω * y))) =
        fun y : ℝ ↦ Real.sinc (ω / 2) * (Bk y * Real.cos (ω * y)) := by
      ext y; ring
    rw [hpull, MeasureTheory.integral_const_mul, ih, pow_succ']

/-- Admissibility of the scaled centered B-spline mollifier `bsplineDensity N L n` and induced
frequency window `convFreqWindow N L (bsplineDensity N L n)` for every `1 ≤ n`
(`Example Ex:conv_Bspline`, `Lemma Lemma:convwithrho`). -/
theorem bsplineDensity_admissible {N L : ℝ} (hN : 0 ≤ N) (hNL : N < L) {n : ℕ} (hn : 1 ≤ n) :
    (∀ v : ℝ, 0 ≤ bsplineDensity N L n v) ∧
      Function.Even (bsplineDensity N L n) ∧
      (∀ v : ℝ, (L - N) / 4 < |v| → bsplineDensity N L n v = 0) ∧
      Integrable (bsplineDensity N L n) volume ∧
      (∫ v : ℝ, bsplineDensity N L n v = 1) ∧
      IsFreqWindow N L (convFreqWindow N L (bsplineDensity N L n)) ∧
      (∀ v : ℝ, |v| ≤ N / 2 → convFreqWindow N L (bsplineDensity N L n) v = 1) ∧
      (∀ v : ℝ, L / 2 ≤ |v| → convFreqWindow N L (bsplineDensity N L n) v = 0) := by
  have hLN : 0 < L - N := sub_pos.mpr hNL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := 2 * (n : ℝ) / (L - N)
  have hα : 0 < α := by dsimp only [α]; positivity
  have hnonneg : ∀ v : ℝ, 0 ≤ bsplineDensity N L n v := fun v ↦ by
    rw [bsplineDensity_apply]; exact mul_nonneg hα.le (Gabor.centeredBSpline_nonneg n _)
  have heven : Function.Even (bsplineDensity N L n) := fun v ↦ by
    rw [bsplineDensity_apply, bsplineDensity_apply, mul_neg, Gabor.centeredBSpline_even]
  have hsupp : ∀ v : ℝ, (L - N) / 4 < |v| → bsplineDensity N L n v = 0 := fun v hv ↦ by
    rw [bsplineDensity_apply]
    have hnot : α * v ∉ Icc (-(n : ℝ) / 2) ((n : ℝ) / 2) := by
      intro hmem
      have habs : |α * v| ≤ (n : ℝ) / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
      rw [abs_mul, abs_of_pos hα] at habs
      have hcalc : (n : ℝ) / 2 < α * |v| := by
        dsimp only [α]; rw [div_mul_eq_mul_div, lt_div_iff₀ hLN]; nlinarith
      linarith
    rw [Gabor.centeredBSpline_eq_zero_of_notMem hn hnot, mul_zero]
  have hint : Integrable (bsplineDensity N L n) volume := by
    rw [bsplineDensity_def]
    exact ((Gabor.integrable_centeredBSpline n).comp_mul_left' hα.ne').const_mul α
  have hone : ∫ v : ℝ, bsplineDensity N L n v = 1 := by
    rw [bsplineDensity_def, MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left (Gabor.centeredBSpline n) α,
      abs_of_pos (inv_pos.mpr hα), Gabor.integral_centeredBSpline hn, smul_eq_mul, mul_one,
      mul_inv_cancel₀ hα.ne']
  obtain ⟨hwin, h1, h0⟩ :=
    convFreqWindow_mem_isFreqWindow hN hNL hnonneg heven hint hsupp hone
  exact ⟨hnonneg, heven, hsupp, hint, hone, hwin, h1, h0⟩

/-- Explicit inverse Fourier transform for every centered cardinal B-spline mollifier `1 ≤ n`
(`Example Ex:conv_Bspline`): `ρ̌_n(t) = (sinc(((L - N) / (2 n)) π t))^n` and
`invFourierWindow L (convFreqWindow N L ρ_n) = convTimeWindow N L ρ̌_n`. -/
theorem invFourierWindow_bsplineDensity {N L : ℝ} (hN : 0 < N) (hNL : N < L) {n : ℕ}
    (hn : 1 ≤ n) (t : ℝ) :
    (2 * ∫ v in (0 : ℝ)..((L - N) / 4),
        bsplineDensity N L n v * Real.cos (2 * Real.pi * v * t) =
      (Real.sinc (((L - N) / (2 * (n : ℝ))) * Real.pi * t)) ^ n) ∧
    (invFourierWindow L (convFreqWindow N L (bsplineDensity N L n)) t =
      convTimeWindow N L
        (fun s : ℝ ↦ (Real.sinc (((L - N) / (2 * (n : ℝ))) * Real.pi * s)) ^ n) t) := by
  have hLN : 0 < L - N := sub_pos.mpr hNL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := 2 * (n : ℝ) / (L - N)
  have hα : 0 < α := by dsimp only [α]; positivity
  set R : ℝ := (L - N) / 4
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  obtain ⟨_, heven, hsupp, hint, _, _, _, _⟩ := bsplineDensity_admissible hN.le hNL hn
  have hhalf : ∀ s : ℝ,
      2 * ∫ v in (0 : ℝ)..R, bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s) =
        (Real.sinc (((L - N) / (2 * (n : ℝ))) * Real.pi * s)) ^ n := by
    intro s
    have hint_prod :
        Integrable (fun v : ℝ ↦ bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s))
          volume :=
      (hint.bdd_mul
        (by fun_prop : Continuous fun v : ℝ ↦ Real.cos (2 * Real.pi * v * s)).aestronglyMeasurable
        (.of_forall fun v ↦ Real.abs_cos_le_one _)).congr (.of_forall fun v ↦ mul_comm _ _)
    have hline_to_symm :
        ∫ v : ℝ, bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s) =
          ∫ v in (-R)..R, bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro v hv; rw [mem_Icc, not_and_or, not_le, not_le] at hv
      have hgt : R < |v| := by
        rcases hv with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hsupp v hgt, zero_mul]
    have hsymm_to_half :
        ∫ v in (-R)..R, bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s) =
          2 * ∫ v in (0 : ℝ)..R, bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_prod.intervalIntegrable (a := -R) (b := 0))
        (hint_prod.intervalIntegrable (a := 0) (b := R))]
      have hneg : ∫ v in (-R)..(0 : ℝ), bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s) =
          ∫ v in (0 : ℝ)..R, bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (fun v : ℝ ↦ bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s))
          (a := (0 : ℝ)) (b := R)
        simp only [neg_zero] at hcomp; rw [← hcomp]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [heven v, show 2 * Real.pi * -v * s = -(2 * Real.pi * v * s) by ring, Real.cos_neg]
      rw [hneg]; ring
    set ω : ℝ := (L - N) / (n : ℝ) * Real.pi * s
    have hω_cos : ∀ v : ℝ, Real.cos (2 * Real.pi * v * s) = Real.cos (ω * (α * v)) := fun v ↦ by
      congr 1; dsimp only [ω, α]; field_simp [hLN.ne', hn_pos.ne']
    have hscale :
        ∫ v : ℝ, bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s) =
          ∫ u : ℝ, Gabor.centeredBSpline n u * Real.cos (ω * u) := by
      have hfun :
          (fun v : ℝ ↦ bsplineDensity N L n v * Real.cos (2 * Real.pi * v * s)) =
            fun v : ℝ ↦ α * (Gabor.centeredBSpline n (α * v) * Real.cos (ω * (α * v))) := by
        ext v; rw [bsplineDensity_apply, hω_cos]; dsimp only [α]; ring
      rw [hfun, MeasureTheory.integral_const_mul,
        MeasureTheory.Measure.integral_comp_mul_left
          (fun u : ℝ ↦ Gabor.centeredBSpline n u * Real.cos (ω * u)) α,
        abs_of_pos (inv_pos.mpr hα), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    rw [← hsymm_to_half, ← hline_to_symm, hscale, integral_centeredBSpline_mul_cos hn ω]
    congr 2; dsimp only [ω]; ring
  refine ⟨hhalf t, ?_⟩
  rw [invFourierWindow_convFreqWindow hN hNL heven hint hsupp t]
  dsimp only [R] at hhalf
  simp_rw [convTimeWindow_apply, hhalf t]

/-- First-order B-spline reduction (`Example Ex:conv_Bspline`, line 1231): for `n = 1`,
`convFreqWindow N L (bsplineDensity N L 1)` recovers `linTimeWindow N L` under
`invFourierWindow`. -/
theorem bspline1_convTimeWindow_eq_linTimeWindow {N L : ℝ} (hN : 0 < N) (hNL : N < L) :
    (∀ t : ℝ, 2 * ∫ v in (0 : ℝ)..((L - N) / 4),
        bsplineDensity N L 1 v * Real.cos (2 * Real.pi * v * t) =
      Real.sinc (((L - N) / 2) * Real.pi * t)) ∧
      (∀ t : ℝ, invFourierWindow L (convFreqWindow N L (bsplineDensity N L 1)) t =
        linTimeWindow N L t) ∧
      (∀ t : ℝ, convTimeWindow N L
        (fun s : ℝ ↦ 2 * ∫ v in (0 : ℝ)..((L - N) / 4),
          bsplineDensity N L 1 v * Real.cos (2 * Real.pi * v * s)) t =
        linTimeWindow N L t) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h := (invFourierWindow_bsplineDensity hN hNL (le_refl 1) t).1
    simpa [Nat.cast_one, mul_one, pow_one] using h
  · have h := (invFourierWindow_bsplineDensity hN hNL (le_refl 1) t).2
    simpa [Nat.cast_one, mul_one, pow_one, convTimeWindow_apply, linTimeWindow_apply] using h
  · have h1 := (invFourierWindow_bsplineDensity hN hNL (le_refl 1) t).1
    rw [convTimeWindow_apply]
    simpa [Nat.cast_one, mul_one, pow_one, linTimeWindow_apply] using
      congrArg (fun x ↦ ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) * x) h1

/-- Second-order B-spline frequency-window admissibility, `C^1` regularity, and Fourier pair
identity `invFourierWindow L (convFreqWindow N L (bsplineDensity N L 2)) = bspline2TimeWindow N L`
(`Example Ex:conv_Bspline`). -/
theorem bspline2_freqWindow_and_invFourier {N L : ℝ} (hN : 0 < N) (hNL : N < L) :
    IsFreqWindow N L (convFreqWindow N L (bsplineDensity N L 2)) ∧
      ContDiff ℝ (1 : ℕ∞) (convFreqWindow N L (bsplineDensity N L 2)) ∧
      (∀ t : ℝ, invFourierWindow L (convFreqWindow N L (bsplineDensity N L 2)) t =
        bspline2TimeWindow N L t) := by
  obtain ⟨_, _, _, _, _, hwin, _, _⟩ := bsplineDensity_admissible hN.le hNL (by omega : 1 ≤ 2)
  have hcont : Continuous (bsplineDensity N L 2) := by
    rw [bsplineDensity_def]
    exact continuous_const.mul
      ((Gabor.continuous_centeredBSpline (le_refl 2)).comp (continuous_const.mul continuous_id))
  have hC1 : ContDiff ℝ (1 : ℕ∞) (convFreqWindow N L (bsplineDensity N L 2)) := by
    simpa using contDiff_succ_convFreqWindow (contDiff_zero.mpr hcont)
  refine ⟨hwin, hC1, fun t ↦ ?_⟩
  have h := (invFourierWindow_bsplineDensity hN hNL (by omega : 1 ≤ 2) t).2
  rw [h, convTimeWindow_apply, bspline2TimeWindow_apply]
  congr 3; push_cast; ring

/-- Truncation error bound and uniform convergence on `[-1, 1]` for the second-order B-spline
convolution window (`Example Ex:conv_Bspline`). -/
theorem bspline2_truncation_error {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : IsBandlimitedHalfN N f) (hsum : Summable (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖)) :
    (∀ T : ℕ, L < (T : ℝ) → ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖f t - freqRegPartialSum L T (bspline2TimeWindow N L) f t‖ ≤
        Real.sqrt (2 * L / 5) * (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) *
          ((T : ℝ) - L) ^ (-(5 : ℝ) / 2) * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) ∧
      Tendsto (fun T : ℕ ↦ sSup ((fun t : ℝ ↦
        ‖f t - freqRegPartialSum L T (bspline2TimeWindow N L) f t‖) '' Icc (-1) 1))
        atTop (𝓝 0) := by
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  have hLN : 0 < L - N := sub_pos.mpr hNL
  obtain ⟨_, _, _, _, _, hwin, h_one, h_zero⟩ :=
    bsplineDensity_admissible hN.le hNL (by omega : 1 ≤ 2)
  have hrep : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      f ((k : ℝ) / L) * (((1 / L) * bspline2TimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)) (f t) := by
    intro t
    have hconv_even : Function.Even (convFreqWindow N L (bsplineDensity N L 2)) :=
      convFreqWindow_even (bsplineDensity_admissible hN.le hNL (by omega : 1 ≤ 2)).2.1
    have hfw_eq : freqWindow N L (convFreqWindow N L (bsplineDensity N L 2)) =
        convFreqWindow N L (bsplineDensity N L 2) := by
      ext v; simp only [freqWindow_apply]
      split_ifs with hv1 hv2
      · exact (h_one v hv1).symm
      · rcases le_total 0 v with hv0 | hv0
        · rw [abs_of_nonneg hv0]
        · rw [abs_of_nonpos hv0, hconv_even v]
      · exact (h_zero v (not_lt.mp hv2)).symm
    have hift := (bspline2_freqWindow_and_invFourier hN hNL).2.2
    convert (freqWindow_series_representation hN hlam hL hf_cont hf hsum hwin).1 t using 1
    ext k; rw [hfw_eq, hift]
  have hdecay : ∀ x : ℝ, x ≠ 0 → |(1 / L) * bspline2TimeWindow N L x| ≤
      (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) / (L ^ 3 * |x| ^ 3) := by
    intro x hx; have habs_x : 0 < |x| := abs_pos.mpr hx
    rw [bspline2TimeWindow_apply, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / L), abs_of_pos (by positivity : 0 < (N + L) / 2),
      Real.sinc_of_ne_zero (by positivity), Real.sinc_of_ne_zero (by positivity),
      abs_div, abs_pow, abs_div]
    have hs1 : |Real.sin (((N + L) / 2) * Real.pi * x)| / |((N + L) / 2) * Real.pi * x| ≤
        1 / (((N + L) / 2) * Real.pi * |x|) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (N + L) / 2), abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    have hs2 : (|Real.sin (((L - N) / 4) * Real.pi * x)| / |((L - N) / 4) * Real.pi * x|) ^ 2 ≤
        (1 / (((L - N) / 4) * Real.pi * |x|)) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (L - N) / 4), abs_of_pos Real.pi_pos]
      gcongr; exact Real.abs_sin_le_one _
    calc (1 / L) * (((N + L) / 2) *
          (|Real.sin (((N + L) / 2) * Real.pi * x)| / |((N + L) / 2) * Real.pi * x|) *
          (|Real.sin (((L - N) / 4) * Real.pi * x)| / |((L - N) / 4) * Real.pi * x|) ^ 2)
        ≤ (1 / L) * (((N + L) / 2) * (1 / (((N + L) / 2) * Real.pi * |x|)) *
            (1 / (((L - N) / 4) * Real.pi * |x|)) ^ 2) := by gcongr
      _ = 16 / (L * (L - N) ^ 2 * Real.pi ^ 3 * |x| ^ 3) := by
          field_simp [hL_pos.ne', (by linarith : N + L ≠ 0), hLN.ne', Real.pi_ne_zero, habs_x.ne']
          ring
      _ ≤ 24 / (L * (L - N) ^ 2 * Real.pi ^ 3 * |x| ^ 3) := by gcongr; norm_num
      _ = (24 * (1 + lam) ^ 2 / (Real.pi ^ 3 * lam ^ 2)) / (L ^ 3 * |x| ^ 3) := by
          rw [hL]
          field_simp [hN.ne', hlam.ne', (by linarith : 1 + lam ≠ 0), Real.pi_ne_zero, habs_x.ne']
          ring
  have hmain := freqReg_truncation_error_of_decay (by norm_num : 2 ≤ 3) hL_pos hNL
    (by positivity) hdecay hf_cont hf hrep
  convert hmain using 4; norm_num

/-! ### 3. Natterer's `C^∞` Mollifier (`Example Ex:Natterer`) -/

/-- Admissibility and `C^∞` smoothness of Natterer's mollifier (`Example Ex:Natterer`). -/
theorem nattererDensity_admissible {N L : ℝ} (hNL : N < L) :
    (∀ v : ℝ, 0 ≤ nattererDensity N L v) ∧ Function.Even (nattererDensity N L) ∧
      (∀ v : ℝ, (L - N) / 4 ≤ |v| → nattererDensity N L v = 0) ∧
      Integrable (nattererDensity N L) volume ∧ (∫ v : ℝ, nattererDensity N L v = 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (nattererDensity N L) := by
  have hLN : 0 < L - N := sub_pos.mpr hNL
  set R := (L - N) / 4; have hR_pos : 0 < R := by dsimp only [R]; positivity
  let g : ℝ → ℝ := fun v ↦ expNegInvGlue (1 - (4 * v / (L - N)) ^ 2)
  have hg_contDiff : ContDiff ℝ (⊤ : ℕ∞) g := expNegInvGlue.contDiff.comp (by fun_prop)
  have hg_eq : ∀ v : ℝ, g v =
      if |v| < R then Real.exp (((4 * v / (L - N)) ^ 2 - 1)⁻¹) else 0 := by
    intro v; dsimp only [g, R]
    by_cases hv : |v| < (L - N) / 4
    · have hlt1 : |4 * v / (L - N)| < 1 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hLN,
          div_lt_one hLN]; linarith
      have hpos : 0 < 1 - (4 * v / (L - N)) ^ 2 := by
        have : (4 * v / (L - N)) ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hlt1); linarith
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, expNegInvGlue,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos)]
      congr 1; rw [← inv_neg, neg_sub]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, expNegInvGlue.zero_of_nonpos]
      have hge1 : 1 ≤ |4 * v / (L - N)| := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hLN,
          le_div_iff₀ hLN]; linarith [not_lt.mp hv]
      have hsq : 1 ^ 2 ≤ (4 * v / (L - N)) ^ 2 := sq_le_sq.mpr (by simpa using hge1); linarith
  set I := ∫ u in (0 : ℝ)..R, Real.exp (((4 * u / (L - N)) ^ 2 - 1)⁻¹)
  have hI_eq : I = ∫ u in (0 : ℝ)..R, g u := by
    dsimp only [I]
    rw [intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_of_le hR_pos.le,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hg_eq u, ite_eq_left_iff.mpr fun h ↦ absurd (by rw [abs_of_pos hu.1]; exact hu.2) h]
  have hI_pos : 0 < I := by
    rw [hI_eq]
    refine intervalIntegral.integral_pos hR_pos hg_contDiff.continuous.continuousOn
      (fun u _ ↦ expNegInvGlue.nonneg _) ⟨0, left_mem_Icc.mpr hR_pos.le, ?_⟩
    dsimp only [g]; simpa using expNegInvGlue.pos_of_pos zero_lt_one
  have hdens_eq : nattererDensity N L = fun v : ℝ ↦ (1 / (2 * I)) * g v := by
    ext v; rw [nattererDensity_apply, hg_eq v]; dsimp only [I, R]; split_ifs <;> ring
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (nattererDensity N L) := by
    rw [hdens_eq]; exact contDiff_const.mul hg_contDiff
  have hnonneg : ∀ v : ℝ, 0 ≤ nattererDensity N L v := fun v ↦ by
    rw [hdens_eq]; exact mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
  have heven : Function.Even (nattererDensity N L) := fun v ↦ by
    simp only [nattererDensity_apply, abs_neg]
    by_cases hv : |v| < (L - N) / 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
      congr 2; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
  have hsupp : ∀ v : ℝ, R ≤ |v| → nattererDensity N L v = 0 := fun v hv ↦ by
    simp [nattererDensity_apply, R, not_lt.mpr hv]
  have hint : Integrable (nattererDensity N L) volume := by
    refine hsmooth.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun v hv ↦ ?_)
    rw [Function.mem_support] at hv; by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot; apply hv; apply hsupp
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hone : ∫ v : ℝ, nattererDensity N L v = 1 := by
    have hline_to_symm :
        ∫ v : ℝ, nattererDensity N L v = ∫ v in (-R)..R, nattererDensity N L v := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro v hv; rw [mem_Ioc, not_and_or, not_lt, not_le] at hv; apply hsupp
      rcases hv with hv1 | hv2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hline_to_symm, ← intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable (a := -R) (b := 0)) (hint.intervalIntegrable (a := 0) (b := R))]
    have hneg : ∫ v in (-R)..(0 : ℝ), nattererDensity N L v =
        ∫ v in (0 : ℝ)..R, nattererDensity N L v := by
      have hcomp := intervalIntegral.integral_comp_neg (nattererDensity N L) (a := (0 : ℝ)) (b := R)
      simp only [neg_zero] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun v _ ↦ heven v
    rw [hneg, hdens_eq, intervalIntegral.integral_const_mul, ← hI_eq]
    field_simp [hI_pos.ne']; ring
  exact ⟨hnonneg, heven, hsupp, hint, hone, hsmooth⟩

/-- Admissibility and `C^∞` smoothness of Natterer's convolved frequency window
`\hat{\psi}_\infty = convFreqWindow N L (nattererDensity N L)` (`Example Ex:Natterer`). -/
theorem nattererFreqWindow_admissible {N L : ℝ} (hN : 0 ≤ N) (hNL : N < L) :
    IsFreqWindow N L (convFreqWindow N L (nattererDensity N L)) ∧
      Function.Even (convFreqWindow N L (nattererDensity N L)) ∧
      (∀ v : ℝ, |v| ≤ N / 2 → convFreqWindow N L (nattererDensity N L) v = 1) ∧
      (∀ v : ℝ, L / 2 ≤ |v| → convFreqWindow N L (nattererDensity N L) v = 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) (convFreqWindow N L (nattererDensity N L)) := by
  obtain ⟨hnonneg, heven, hsupp_le, hint, hone, hsmooth⟩ := nattererDensity_admissible hNL
  have hsupp : ∀ v : ℝ, (L - N) / 4 < |v| → nattererDensity N L v = 0 :=
    fun v hv ↦ hsupp_le v hv.le
  obtain ⟨hwin, h1, h0⟩ :=
    convFreqWindow_mem_isFreqWindow hN hNL hnonneg heven hint hsupp hone
  exact ⟨hwin, convFreqWindow_even heven, h1, h0, contDiff_convFreqWindow hsmooth⟩

end Papers.arxiv_2306_17594
