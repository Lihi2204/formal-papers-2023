module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Errata Witness: Oscillatory Derivative Counterexample

This module provides the compiling counterexample `erratum_riemannlebesgue5new_part2_counterexample`
for `\label{riemannlebesgue5new}` Part 2 of `main.tex`
(`arXiv:2301.07106`).

## Main declarations

* `erratum_riemannlebesgue5new_part2_counterexample`: there exists `f ∈ C¹(ℝ)` of very moderate
  decrease whose derivative is of very moderate decrease and oscillatory, yet `deriv f ∉ L¹(ℝ)`
  and `HasImproperFourierAt f 2 L` holds for no `L : ℂ` (`\label{riemannlebesgue5new}` Part 2).

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{riemannlebesgue5new}` Part 2, lines 877--882:
    `erratum_riemannlebesgue5new_part2_counterexample`.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2301_07106

private def oscSawDeriv (t : ℝ) : ℝ :=
  ((|Int.floor (t / Real.pi)| : ℝ) + 1)⁻¹ * Real.sin (2 * t)

private def oscSaw (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, oscSawDeriv t

private lemma oscSawDeriv_eqOn_Ioo (i : ℤ) :
    ∀ t ∈ Set.Ioo ((i : ℝ) * (Real.pi / 4)) (((i + 1 : ℤ) : ℝ) * (Real.pi / 4)),
      oscSawDeriv t = ((|(i / 4 : ℤ)| : ℝ) + 1)⁻¹ * Real.sin (2 * t) := by
  intro t ht
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfl : Int.floor (t / Real.pi) = i / 4 := by
    rw [Int.floor_eq_iff]
    have hmod_nn : 0 ≤ i % 4 := Int.emod_nonneg i (by norm_num)
    have hmod_lt : i % 4 < 4 := Int.emod_lt_of_pos i (by norm_num)
    have hdiv : 4 * (i / 4) + i % 4 = i := Int.mul_ediv_add_emod i 4
    have hlo_i : 4 * (i / 4) ≤ i := by omega
    have hhi_i : i + 1 ≤ 4 * (i / 4 + 1) := by omega
    have hlo_r : ((i / 4 : ℤ) : ℝ) ≤ (i : ℝ) / 4 := by
      have : (4 : ℝ) * ((i / 4 : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlo_i
      linarith
    have hhi_r : ((i + 1 : ℤ) : ℝ) / 4 ≤ ((i / 4 : ℤ) : ℝ) + 1 := by
      have : ((i + 1 : ℤ) : ℝ) ≤ (4 : ℝ) * (((i / 4 : ℤ) : ℝ) + 1) := by
        exact_mod_cast hhi_i
      linarith
    have ht1 : (i : ℝ) / 4 < t / Real.pi := by
      rw [lt_div_iff₀ hpi]
      linarith [ht.1]
    have ht2 : t / Real.pi < ((i + 1 : ℤ) : ℝ) / 4 := by
      rw [div_lt_iff₀ hpi]
      linarith [ht.2]
    exact ⟨hlo_r.trans ht1.le, ht2.trans_le hhi_r⟩
  dsimp [oscSawDeriv]
  rw [hfl]

private lemma oscSawDeriv_eqOn_pi_Ioo (n : ℤ) :
    ∀ t ∈ Set.Ioo ((n : ℝ) * Real.pi) (((n + 1 : ℤ) : ℝ) * Real.pi),
      oscSawDeriv t = ((|n| : ℝ) + 1)⁻¹ * Real.sin (2 * t) := by
  intro t ht
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfl : Int.floor (t / Real.pi) = n := by
    rw [Int.floor_eq_iff]
    have ht1 : (n : ℝ) < t / Real.pi := by
      rw [lt_div_iff₀ hpi]
      exact ht.1
    have ht2 : t / Real.pi < (n : ℝ) + 1 := by
      rw [div_lt_iff₀ hpi]
      push_cast at ht
      exact ht.2
    exact ⟨ht1.le, ht2⟩
  dsimp [oscSawDeriv]
  rw [hfl]

private lemma continuous_oscSawDeriv : Continuous oscSawDeriv := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let n : ℤ := Int.floor (t₀ / Real.pi)
  have hle : (n : ℝ) ≤ t₀ / Real.pi := Int.floor_le (t₀ / Real.pi)
  have hlt : t₀ / Real.pi < (n : ℝ) + 1 := Int.lt_floor_add_one (t₀ / Real.pi)
  rcases hle.eq_or_lt with heq | hgt
  · have ht0 : t₀ = (n : ℝ) * Real.pi := by
      rw [heq, div_mul_cancel₀ _ Real.pi_ne_zero]
    have hval0 : oscSawDeriv t₀ = 0 := by
      dsimp [oscSawDeriv]
      rw [ht0, show 2 * ((n : ℝ) * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi, mul_zero]
    rw [ContinuousAt, hval0]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun t : ℝ ↦ |Real.sin (2 * t)|) (fun _ ↦ norm_nonneg _) ?_ ?_)
    · intro t
      rw [Real.norm_eq_abs]
      dsimp [oscSawDeriv]
      rw [abs_mul]
      have hden_ge : (1 : ℝ) ≤ (|Int.floor (t / Real.pi)| : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (|Int.floor (t / Real.pi)| : ℝ) := by exact_mod_cast abs_nonneg _
        linarith
      have hinv_le : ((|Int.floor (t / Real.pi)| : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hden_ge
      have hinv_nn : 0 ≤ ((|Int.floor (t / Real.pi)| : ℝ) + 1)⁻¹ := by positivity
      calc |((|Int.floor (t / Real.pi)| : ℝ) + 1)⁻¹| * |Real.sin (2 * t)|
          = ((|Int.floor (t / Real.pi)| : ℝ) + 1)⁻¹ * |Real.sin (2 * t)| := by
            rw [abs_of_nonneg hinv_nn]
        _ ≤ 1 * |Real.sin (2 * t)| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
        _ = |Real.sin (2 * t)| := one_mul _
    · have hcont_sin : Continuous (fun t : ℝ ↦ |Real.sin (2 * t)|) := by fun_prop
      have h0 : |Real.sin (2 * t₀)| = 0 := by
        rw [ht0, show 2 * ((n : ℝ) * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_int_mul_pi, abs_zero]
      simpa [h0] using (hcont_sin.continuousAt (x := t₀)).tendsto
  · have hmem : t₀ ∈ Set.Ioo ((n : ℝ) * Real.pi) (((n + 1 : ℤ) : ℝ) * Real.pi) := by
      refine ⟨(lt_div_iff₀ Real.pi_pos).mp hgt, (div_lt_iff₀ Real.pi_pos).mp ?_⟩
      push_cast
      exact hlt
    have hcont_ref : Continuous (fun t : ℝ ↦ ((|n| : ℝ) + 1)⁻¹ * Real.sin (2 * t)) := by
      fun_prop
    refine hcont_ref.continuousAt.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    exact (oscSawDeriv_eqOn_pi_Ioo n t ht).symm

private lemma oscSawDeriv_isVeryModerateDecrease : IsVeryModerateDecrease oscSawDeriv := by
  refine ⟨continuous_oscSawDeriv, Real.pi, Real.pi_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := zero_lt_one.trans ht
  let k : ℤ := Int.floor (t / Real.pi)
  have hk1 : (k : ℝ) ≤ t / Real.pi := Int.floor_le _
  have hk2 : t / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have habs_le : |t / Real.pi| ≤ (|k| : ℝ) + 1 := by
    have hk_abs : |(k : ℝ)| = (|k| : ℝ) := by exact_mod_cast rfl
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -(|k| : ℝ) ≤ (k : ℝ) := by rw [← hk_abs]; exact neg_abs_le (k : ℝ)
      linarith
    · have : (k : ℝ) ≤ (|k| : ℝ) := by rw [← hk_abs]; exact le_abs_self (k : ℝ)
      linarith
  have hden_ge : |t| / Real.pi ≤ (|k| : ℝ) + 1 := by
    simpa [abs_div, abs_of_pos Real.pi_pos] using habs_le
  have hinv_le : ((|k| : ℝ) + 1)⁻¹ ≤ Real.pi / |t| := by
    have h1 := inv_anti₀ (div_pos ht_pos Real.pi_pos) hden_ge
    simpa [inv_div] using h1
  have hinv_nn : 0 ≤ ((|k| : ℝ) + 1)⁻¹ := by positivity
  calc |oscSawDeriv t| = ((|k| : ℝ) + 1)⁻¹ * |Real.sin (2 * t)| := by
        dsimp [oscSawDeriv, k]
        rw [abs_mul, abs_of_nonneg hinv_nn]
    _ ≤ ((|k| : ℝ) + 1)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hinv_nn
    _ = ((|k| : ℝ) + 1)⁻¹ := mul_one _
    _ ≤ Real.pi / |t| := hinv_le

private lemma oscSawDeriv_isOscillatory : IsOscillatory oscSawDeriv := by
  refine ⟨continuous_oscSawDeriv, fun i : ℤ ↦ (i : ℝ) * (Real.pi / 4), Real.pi / 4,
    by positivity, fun i ↦ ?_, fun i ↦ ?_⟩
  · push_cast
    rw [show ((i : ℝ) + 1) * (Real.pi / 4) - (i : ℝ) * (Real.pi / 4) = Real.pi / 4 by ring]
  · let a : ℝ := (i : ℝ) * (Real.pi / 4)
    let b : ℝ := ((i + 1 : ℤ) : ℝ) * (Real.pi / 4)
    have hsub : Set.Ioo a b ⊆ Set.Icc a b := Set.Ioo_subset_Icc_self
    let q : ℤ := i / 4
    let r : ℤ := i % 4
    have hdiv : 4 * q + r = i := Int.mul_ediv_add_emod i 4
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
      have h0 : 0 ≤ r := Int.emod_nonneg i (by norm_num)
      have h4 : r < 4 := Int.emod_lt_of_pos i (by norm_num)
      omega
    have hc_pos : 0 < ((|q| : ℝ) + 1)⁻¹ := by positivity
    have hsin_mono : MonotoneOn (fun t : ℝ ↦ Real.sin (2 * t)) (Set.Icc a b) ∨
        AntitoneOn (fun t : ℝ ↦ Real.sin (2 * t)) (Set.Icc a b) := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (2 * Real.cos (2 * x)) x :=
        fun x ↦ by
          have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
            simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
          have h : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * x) * 2) x :=
            (Real.hasDerivAt_sin (2 * x)).comp x h2x
          convert h using 1
          ring
      have hcos_eq : ∀ x : ℝ,
          Real.cos (2 * x) = Real.cos (2 * x - ((2 * q : ℤ) : ℝ) * Real.pi) := by
        intro x
        have hper := Real.cos_periodic.int_mul q (2 * x - ((2 * q : ℤ) : ℝ) * Real.pi)
        have heq : 2 * x - ((2 * q : ℤ) : ℝ) * Real.pi + (q : ℝ) * (2 * Real.pi) = 2 * x := by
          push_cast; ring
        rw [heq] at hper
        exact hper
      rcases hr_cases with hr0 | hr1 | hr2 | hr3
      · left
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (by fun_prop) (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        have hx := interior_subset hx
        rw [(hderiv x).deriv, hcos_eq x]
        have hθ : 2 * x - ((2 * q : ℤ) : ℝ) * Real.pi ∈ Set.Icc 0 (Real.pi / 2) := by
          have ha_eq : a = (q : ℝ) * Real.pi := by
            dsimp [a]; have : (i : ℝ) = 4 * (q : ℝ) := by exact_mod_cast (by omega : i = 4 * q)
            rw [this]; ring
          have hb_eq : b = (q : ℝ) * Real.pi + Real.pi / 4 := by
            dsimp [b]; have : ((i + 1 : ℤ) : ℝ) = 4 * (q : ℝ) + 1 := by
              exact_mod_cast (by omega : i + 1 = 4 * q + 1)
            rw [this]; ring
          have hx1 := hx.1; have hx2 := hx.2
          rw [ha_eq] at hx1; rw [hb_eq] at hx2
          push_cast
          exact ⟨by linarith, by linarith⟩
        exact mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc (by
          refine ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩))
      · right
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (by fun_prop) (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        have hx := interior_subset hx
        rw [(hderiv x).deriv, hcos_eq x]
        have hθ : 2 * x - ((2 * q : ℤ) : ℝ) * Real.pi ∈ Set.Icc (Real.pi / 2) Real.pi := by
          have ha_eq : a = (q : ℝ) * Real.pi + Real.pi / 4 := by
            dsimp [a]; have : (i : ℝ) = 4 * (q : ℝ) + 1 := by
              exact_mod_cast (by omega : i = 4 * q + 1)
            rw [this]; ring
          have hb_eq : b = (q : ℝ) * Real.pi + Real.pi / 2 := by
            dsimp [b]; have : ((i + 1 : ℤ) : ℝ) = 4 * (q : ℝ) + 2 := by
              exact_mod_cast (by omega : i + 1 = 4 * q + 2)
            rw [this]; ring
          have hx1 := hx.1; have hx2 := hx.2
          rw [ha_eq] at hx1; rw [hb_eq] at hx2
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hcn : Real.cos (2 * x - ((2 * q : ℤ) : ℝ) * Real.pi) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
        linarith
      · right
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (by fun_prop) (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        have hx := interior_subset hx
        rw [(hderiv x).deriv, hcos_eq x,
          show 2 * x - ((2 * q : ℤ) : ℝ) * Real.pi =
            (2 * x - ((2 * q : ℤ) : ℝ) * Real.pi - Real.pi) + Real.pi by ring,
          Real.cos_add_pi]
        have hθ : 2 * x - ((2 * q : ℤ) : ℝ) * Real.pi - Real.pi ∈ Set.Icc 0 (Real.pi / 2) := by
          have ha_eq : a = (q : ℝ) * Real.pi + Real.pi / 2 := by
            dsimp [a]; have : (i : ℝ) = 4 * (q : ℝ) + 2 := by
              exact_mod_cast (by omega : i = 4 * q + 2)
            rw [this]; ring
          have hb_eq : b = (q : ℝ) * Real.pi + 3 * Real.pi / 4 := by
            dsimp [b]; have : ((i + 1 : ℤ) : ℝ) = 4 * (q : ℝ) + 3 := by
              exact_mod_cast (by omega : i + 1 = 4 * q + 3)
            rw [this]; ring
          have hx1 := hx.1; have hx2 := hx.2
          rw [ha_eq] at hx1; rw [hb_eq] at hx2
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hcp : 0 ≤ Real.cos (2 * x - ((2 * q : ℤ) : ℝ) * Real.pi - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        linarith
      · left
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (by fun_prop) (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        have hx := interior_subset hx
        rw [(hderiv x).deriv, hcos_eq x,
          show 2 * x - ((2 * q : ℤ) : ℝ) * Real.pi =
            (2 * x - ((2 * q : ℤ) : ℝ) * Real.pi - Real.pi) + Real.pi by ring,
          Real.cos_add_pi]
        have hθ : 2 * x - ((2 * q : ℤ) : ℝ) * Real.pi - Real.pi ∈
            Set.Icc (Real.pi / 2) Real.pi := by
          have ha_eq : a = (q : ℝ) * Real.pi + 3 * Real.pi / 4 := by
            dsimp [a]; have : (i : ℝ) = 4 * (q : ℝ) + 3 := by
              exact_mod_cast (by omega : i = 4 * q + 3)
            rw [this]; ring
          have hb_eq : b = (q : ℝ) * Real.pi + Real.pi := by
            dsimp [b]; have : ((i + 1 : ℤ) : ℝ) = 4 * (q : ℝ) + 4 := by
              exact_mod_cast (by omega : i + 1 = 4 * q + 4)
            rw [this]; ring
          have hx1 := hx.1; have hx2 := hx.2
          rw [ha_eq] at hx1; rw [hb_eq] at hx2
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hcn : Real.cos (2 * x - ((2 * q : ℤ) : ℝ) * Real.pi - Real.pi) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
        linarith
    rcases hsin_mono with hinc | hdec
    · left
      intro x hx y hy hxy
      rw [oscSawDeriv_eqOn_Ioo i x hx, oscSawDeriv_eqOn_Ioo i y hy]
      exact mul_le_mul_of_nonneg_left (hinc (hsub hx) (hsub hy) hxy) hc_pos.le
    · right
      intro x hx y hy hxy
      rw [oscSawDeriv_eqOn_Ioo i x hx, oscSawDeriv_eqOn_Ioo i y hy]
      exact mul_le_mul_of_nonneg_left (hdec (hsub hx) (hsub hy) hxy) hc_pos.le

private lemma integral_oscSawDeriv_pi_cell (n : ℤ) :
    ∫ t in ((n : ℝ) * Real.pi)..(((n + 1 : ℤ) : ℝ) * Real.pi), oscSawDeriv t = 0 := by
  have hle : (n : ℝ) * Real.pi ≤ ((n + 1 : ℤ) : ℝ) * Real.pi := by
    have : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
    exact mul_le_mul_of_nonneg_right this Real.pi_pos.le
  have hcongr : ∫ t in ((n : ℝ) * Real.pi)..(((n + 1 : ℤ) : ℝ) * Real.pi), oscSawDeriv t =
      ∫ t in ((n : ℝ) * Real.pi)..(((n + 1 : ℤ) : ℝ) * Real.pi),
        ((|n| : ℝ) + 1)⁻¹ * Real.sin (2 * t) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    exact oscSawDeriv_eqOn_pi_Ioo n t ht
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsin_int :
      ∫ t in ((n : ℝ) * Real.pi)..(((n + 1 : ℤ) : ℝ) * Real.pi), Real.sin (2 * t) = 0 := by
    let G : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.cos (2 * t)
    have hderiv : ∀ t ∈ Set.uIcc ((n : ℝ) * Real.pi) (((n + 1 : ℤ) : ℝ) * Real.pi),
        HasDerivAt G (Real.sin (2 * t)) t := fun t _ ↦ by
      have h2t : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * t) * 2) t :=
        (Real.hasDerivAt_cos (2 * t)).comp t h2t
      have hG : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.cos (2 * x))
          (-(1 / 2 : ℝ) * (-Real.sin (2 * t) * 2)) t := hcos.const_mul (-(1 / 2 : ℝ))
      convert hG using 1
      ring
    have hint_sin : IntervalIntegrable (fun t : ℝ ↦ Real.sin (2 * t)) volume
        ((n : ℝ) * Real.pi) (((n + 1 : ℤ) : ℝ) * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sin]
    dsimp [G]
    have hc1 : Real.cos (2 * ((n : ℝ) * Real.pi)) = 1 := by
      rw [show 2 * ((n : ℝ) * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_int_mul_pi, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    have hc2 : Real.cos (2 * (((n + 1 : ℤ) : ℝ) * Real.pi)) = 1 := by
      rw [show 2 * (((n + 1 : ℤ) : ℝ) * Real.pi) = ((2 * (n + 1) : ℤ) : ℝ) * Real.pi by
          push_cast; ring, Real.cos_int_mul_pi, zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    rw [hc1, hc2, sub_self]
  rw [hsin_int, mul_zero]

private lemma oscSaw_int_mul_pi (n : ℤ) : oscSaw ((n : ℝ) * Real.pi) = 0 := by
  have hstep : ∀ k : ℤ, oscSaw (((k + 1 : ℤ) : ℝ) * Real.pi) = oscSaw ((k : ℝ) * Real.pi) := by
    intro k
    dsimp [oscSaw]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (continuous_oscSawDeriv.intervalIntegrable (μ := volume) 0 ((k : ℝ) * Real.pi))
      (continuous_oscSawDeriv.intervalIntegrable (μ := volume)
        ((k : ℝ) * Real.pi) (((k + 1 : ℤ) : ℝ) * Real.pi))
    rw [integral_oscSawDeriv_pi_cell k, add_zero] at hadd
    exact hadd.symm
  have hind : ∀ m : ℕ, oscSaw ((m : ℝ) * Real.pi) = 0 ∧ oscSaw ((-(m : ℤ) : ℝ) * Real.pi) = 0 := by
    intro m
    induction m with
    | zero => simp [oscSaw]
    | succ m ih =>
      constructor
      · have h1 := hstep (m : ℤ)
        have h1' : oscSaw (((m + 1 : ℕ) : ℝ) * Real.pi) = oscSaw ((m : ℝ) * Real.pi) := by
          simpa [Nat.cast_add, Nat.cast_one] using h1
        exact h1'.trans ih.1
      · have h1 := hstep (-(m : ℤ) - 1)
        have heq1 : (((-(m : ℤ) - 1 + 1 : ℤ) : ℝ)) = (-(m : ℤ) : ℝ) := by
          push_cast; ring
        have heq2 : (((-(m : ℤ) - 1 : ℤ) : ℝ)) = (-((m + 1 : ℕ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [heq1, heq2] at h1
        exact h1.symm.trans ih.2
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using (hind m).1
  · simpa using (hind m).2

private lemma oscSaw_isVeryModerateDecrease : IsVeryModerateDecrease oscSaw := by
  have hderiv : ∀ x : ℝ, HasDerivAt oscSaw (oscSawDeriv x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (continuous_oscSawDeriv.intervalIntegrable 0 x)
      continuous_oscSawDeriv.stronglyMeasurable.stronglyMeasurableAtFilter
      continuous_oscSawDeriv.continuousAt
  have hcont : Continuous oscSaw := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  refine ⟨hcont, Real.pi ^ 2, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < |x| := zero_lt_one.trans hx
  let k : ℤ := Int.floor (x / Real.pi)
  have hk1 : (k : ℝ) ≤ x / Real.pi := Int.floor_le _
  have hk2 : x / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hkx : (k : ℝ) * Real.pi ≤ x := by
    have := mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le
    simpa [div_mul_cancel₀ _ Real.pi_ne_zero] using this
  have hxk : x < ((k + 1 : ℤ) : ℝ) * Real.pi := by
    have := mul_lt_mul_of_pos_right hk2 Real.pi_pos
    push_cast
    simpa [div_mul_cancel₀ _ Real.pi_ne_zero] using this
  have hdiff : oscSaw x = ∫ t in ((k : ℝ) * Real.pi)..x, oscSawDeriv t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (continuous_oscSawDeriv.intervalIntegrable (μ := volume) 0 ((k : ℝ) * Real.pi))
      (continuous_oscSawDeriv.intervalIntegrable (μ := volume) ((k : ℝ) * Real.pi) x)
    have h0 : ∫ t in (0 : ℝ)..((k : ℝ) * Real.pi), oscSawDeriv t = 0 := oscSaw_int_mul_pi k
    dsimp [oscSaw] at h0 ⊢
    rw [h0, zero_add] at hadd
    exact hadd.symm
  have hpt : ∀ t ∈ Set.Icc ((k : ℝ) * Real.pi) x, |oscSawDeriv t| ≤ ((|k| : ℝ) + 1)⁻¹ := by
    intro t ht
    by_cases ht_eq : t = (k : ℝ) * Real.pi
    · rw [ht_eq]
      dsimp [oscSawDeriv]
      rw [show 2 * ((k : ℝ) * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi, mul_zero, abs_zero]
      positivity
    · have ht_oo : t ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k + 1 : ℤ) : ℝ) * Real.pi) :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht_eq), ht.2.trans_lt hxk⟩
      rw [oscSawDeriv_eqOn_pi_Ioo k t ht_oo, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((|k| : ℝ) + 1)⁻¹)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hint_abs : IntervalIntegrable (fun t : ℝ ↦ |oscSawDeriv t|) volume ((k : ℝ) * Real.pi) x :=
    continuous_oscSawDeriv.abs.intervalIntegrable _ _
  have hnorm_bd : |oscSaw x| ≤ (x - (k : ℝ) * Real.pi) * ((|k| : ℝ) + 1)⁻¹ := by
    rw [hdiff]
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (f := oscSawDeriv) (μ := volume) hkx
    have h2 := intervalIntegral.integral_mono_on hkx hint_abs
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const (((|k| : ℝ) + 1)⁻¹), smul_eq_mul] at h2
    exact (Real.norm_eq_abs _).symm.le.trans (h1.trans h2)
  have hlen : x - (k : ℝ) * Real.pi ≤ Real.pi := by
    have : x ≤ ((k + 1 : ℤ) : ℝ) * Real.pi := hxk.le
    push_cast at this
    linarith
  have habs_le : |x / Real.pi| ≤ (|k| : ℝ) + 1 := by
    have hk_abs : |(k : ℝ)| = (|k| : ℝ) := by exact_mod_cast rfl
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -(|k| : ℝ) ≤ (k : ℝ) := by rw [← hk_abs]; exact neg_abs_le (k : ℝ)
      linarith
    · have : (k : ℝ) ≤ (|k| : ℝ) := by rw [← hk_abs]; exact le_abs_self (k : ℝ)
      linarith
  have hden_ge : |x| / Real.pi ≤ (|k| : ℝ) + 1 := by
    simpa [abs_div, abs_of_pos Real.pi_pos] using habs_le
  have hinv_le : ((|k| : ℝ) + 1)⁻¹ ≤ Real.pi / |x| := by
    have h1 := inv_anti₀ (div_pos hx_pos Real.pi_pos) hden_ge
    simpa [inv_div] using h1
  calc |oscSaw x| ≤ (x - (k : ℝ) * Real.pi) * ((|k| : ℝ) + 1)⁻¹ := hnorm_bd
    _ ≤ Real.pi * (Real.pi / |x|) :=
        mul_le_mul hlen hinv_le (by positivity) Real.pi_pos.le
    _ = Real.pi ^ 2 / |x| := by ring

/-- Counterexample for `\label{riemannlebesgue5new}` Part 2
(`main.tex`, lines 877--882): there exists `f ∈ C¹(ℝ)` of very
moderate decrease whose derivative is of very moderate decrease and oscillatory, yet
`deriv f ∉ L¹(ℝ)` (disproving `df/dx ∈ L¹` in the proof) and `symmTruncFourier f (N * π) 2 → -∞`
in real part, so `HasImproperFourierAt f 2 L` fails for every `L : ℂ` (disproving that `F(f)(k)`
is defined for all `k ≠ 0`). -/
theorem erratum_riemannlebesgue5new_part2_counterexample :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      IsVeryModerateDecrease f ∧
      IsVeryModerateDecrease (deriv f) ∧
      IsOscillatory (deriv f) ∧
      ¬ Integrable (deriv f) ∧
      ∀ L : ℂ, ¬ HasImproperFourierAt (fun x : ℝ ↦ (f x : ℂ)) 2 L := by
  refine ⟨oscSaw, ?_⟩
  have hderiv : ∀ x : ℝ, HasDerivAt oscSaw (oscSawDeriv x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (continuous_oscSawDeriv.intervalIntegrable 0 x)
      continuous_oscSawDeriv.stronglyMeasurable.stronglyMeasurableAtFilter
      continuous_oscSawDeriv.continuousAt
  have hderiv_eq : deriv oscSaw = oscSawDeriv := funext fun x ↦ (hderiv x).deriv
  have hcd1 : ContDiff ℝ 1 oscSaw :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hderiv x).differentiableAt, by
      rw [hderiv_eq]; exact continuous_oscSawDeriv⟩
  have hcell_sin2 : ∀ n : ℤ,
      ∫ t in ((n : ℝ) * Real.pi)..(((n + 1 : ℤ) : ℝ) * Real.pi),
        oscSawDeriv t * Real.sin (2 * t) =
      ((|n| : ℝ) + 1)⁻¹ * (Real.pi / 2) := by
    intro n
    have hle : (n : ℝ) * Real.pi ≤ ((n + 1 : ℤ) : ℝ) * Real.pi := by
      have : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
      exact mul_le_mul_of_nonneg_right this Real.pi_pos.le
    have hcongr : ∫ t in ((n : ℝ) * Real.pi)..(((n + 1 : ℤ) : ℝ) * Real.pi),
        oscSawDeriv t * Real.sin (2 * t) =
        ∫ t in ((n : ℝ) * Real.pi)..(((n + 1 : ℤ) : ℝ) * Real.pi),
          ((|n| : ℝ) + 1)⁻¹ * (Real.sin (2 * t)) ^ 2 := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [oscSawDeriv_eqOn_pi_Ioo n t ht]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hsq_eq : (fun t : ℝ ↦ (Real.sin (2 * t)) ^ 2) =
        fun t : ℝ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (4 * t) := by
      ext t
      rw [Real.sin_sq_eq_half_sub, show 2 * (2 * t) = 4 * t by ring]
      ring
    rw [hsq_eq]
    let H : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t - (1 / 8 : ℝ) * Real.sin (4 * t)
    have hH : ∀ t ∈ Set.uIcc ((n : ℝ) * Real.pi) (((n + 1 : ℤ) : ℝ) * Real.pi),
        HasDerivAt H ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (4 * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
      have h4x : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 t := by
        simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
      have hsin4 : HasDerivAt (fun x : ℝ ↦ Real.sin (4 * x)) (Real.cos (4 * t) * 4) t :=
        (Real.hasDerivAt_sin (4 * t)).comp t h4x
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 8 : ℝ) * Real.sin (4 * x))
          ((1 / 8 : ℝ) * (Real.cos (4 * t) * 4)) t := hsin4.const_mul (1 / 8 : ℝ)
      have hsub : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * Real.sin (4 * x))
          ((1 / 2 : ℝ) - (1 / 8 : ℝ) * (Real.cos (4 * t) * 4)) t := h1.sub h2
      convert hsub using 1
      ring
    have hint_cos : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (4 * t))
        volume ((n : ℝ) * Real.pi) (((n + 1 : ℤ) : ℝ) * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint_cos]
    dsimp [H]
    have hs1 : Real.sin (4 * ((n : ℝ) * Real.pi)) = 0 := by
      rw [show 4 * ((n : ℝ) * Real.pi) = ((4 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    have hs2 : Real.sin (4 * (((n + 1 : ℤ) : ℝ) * Real.pi)) = 0 := by
      rw [show 4 * (((n + 1 : ℤ) : ℝ) * Real.pi) = ((4 * (n + 1) : ℤ) : ℝ) * Real.pi by
          push_cast; ring, Real.sin_int_mul_pi]
    rw [hs1, hs2]
    push_cast
    ring
  have hsum_0N : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..((N : ℝ) * Real.pi), oscSawDeriv t * Real.sin (2 * t) =
        (Real.pi / 2) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hcont_mul : Continuous (fun t : ℝ ↦ oscSawDeriv t * Real.sin (2 * t)) :=
        continuous_oscSawDeriv.mul (by fun_prop)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_mul.intervalIntegrable (μ := volume) 0 ((N : ℝ) * Real.pi))
        (hcont_mul.intervalIntegrable (μ := volume)
          ((N : ℝ) * Real.pi) (((N + 1 : ℕ) : ℝ) * Real.pi))
      have hcell : ∫ t in ((N : ℝ) * Real.pi)..(((N + 1 : ℕ) : ℝ) * Real.pi),
          oscSawDeriv t * Real.sin (2 * t) = ((N : ℝ) + 1)⁻¹ * (Real.pi / 2) := by
        simpa using hcell_sin2 (N : ℤ)
      rw [← hadd, ih, hcell, Finset.sum_range_succ]
      ring
  have htend_harm : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹)
      atTop atTop := by
    simpa only [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hnot_int : ¬ Integrable (deriv oscSaw) := by
    rw [hderiv_eq]
    intro hint
    let M : ℝ := ∫ t : ℝ, |oscSawDeriv t|
    have hbd_N : ∀ N : ℕ, (Real.pi / 2) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤ M := by
      intro N
      have hnonneg : ∀ t : ℝ, 0 ≤ |oscSawDeriv t| := fun _ ↦ abs_nonneg _
      have hle_M : ∫ t in (0 : ℝ)..((N : ℝ) * Real.pi), |oscSawDeriv t| ≤ M := by
        have hpos : (0 : ℝ) ≤ (N : ℝ) * Real.pi := by positivity
        rw [intervalIntegral.integral_of_le hpos]
        exact setIntegral_le_integral hint.abs (.of_forall hnonneg)
      have hle_int : ∫ t in (0 : ℝ)..((N : ℝ) * Real.pi), oscSawDeriv t * Real.sin (2 * t) ≤
          ∫ t in (0 : ℝ)..((N : ℝ) * Real.pi), |oscSawDeriv t| := by
        refine intervalIntegral.integral_mono_on (by positivity)
          ((continuous_oscSawDeriv.mul (by fun_prop)).intervalIntegrable _ _)
          (continuous_oscSawDeriv.abs.intervalIntegrable _ _) fun t _ ↦ ?_
        calc oscSawDeriv t * Real.sin (2 * t) ≤ |oscSawDeriv t * Real.sin (2 * t)| :=
              le_abs_self _
          _ = |oscSawDeriv t| * |Real.sin (2 * t)| := abs_mul _ _
          _ ≤ |oscSawDeriv t| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |oscSawDeriv t| := mul_one _
      rw [hsum_0N N] at hle_int
      exact hle_int.trans hle_M
    have htend : Tendsto (fun N : ℕ ↦ (Real.pi / 2) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹)
        atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) htend_harm
    have hcontr : ∀ᶠ N in atTop, M < (Real.pi / 2) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ :=
      htend.eventually_gt_atTop M
    obtain ⟨N, hN⟩ := hcontr.exists
    linarith [hbd_N N, hN]
  refine ⟨hcd1, oscSaw_isVeryModerateDecrease, ?_, ?_, hnot_int, ?_⟩
  · rw [hderiv_eq]; exact oscSawDeriv_isVeryModerateDecrease
  · rw [hderiv_eq]; exact oscSawDeriv_isOscillatory
  · intro L hL
    let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
    have hc₀_pos : 0 < c₀ := by positivity
    have hsymm_re : ∀ N : ℕ,
        (symmTruncFourier (fun x : ℝ ↦ (oscSaw x : ℂ)) ((N : ℝ) * Real.pi) 2).re ≤
          -(c₀ * Real.pi / 4) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
      intro N
      let R : ℝ := (N : ℝ) * Real.pi
      let u : ℝ → ℂ := fun y ↦ (oscSaw y : ℂ)
      let u' : ℝ → ℂ := fun y ↦ (oscSawDeriv y : ℂ)
      let v : ℝ → ℂ := fun y ↦ (Complex.I / 2) * Complex.exp (-(y * 2 : ℂ) * Complex.I)
      let v' : ℝ → ℂ := fun y ↦ Complex.exp (-(y * 2 : ℂ) * Complex.I)
      have hu : ∀ y ∈ Set.uIcc (-R) R, HasDerivAt u (u' y) y := fun y _ ↦
        (hderiv y).ofReal_comp
      have hv : ∀ y ∈ Set.uIcc (-R) R, HasDerivAt v (v' y) y := by
        intro y _
        have h1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * (2 : ℂ)) * Complex.I)
            (-(1 : ℂ) * (2 : ℂ) * Complex.I) y := by
          have hid := Complex.ofRealCLM.hasDerivAt (x := y)
          simpa [Complex.ofRealCLM_apply] using ((hid.mul_const (2 : ℂ)).neg).mul_const Complex.I
        convert h1.cexp.const_mul (Complex.I / 2) using 1
        dsimp [v']
        calc Complex.exp (-(y * 2 : ℂ) * Complex.I)
              = Complex.exp (-(y * 2 : ℂ) * Complex.I) * (-(Complex.I * Complex.I)) := by simp
          _ = (Complex.I / 2) * (Complex.exp (-(y * 2 : ℂ) * Complex.I) *
              (-(1 : ℂ) * 2 * Complex.I)) := by ring
      have hu'_int : IntervalIntegrable u' volume (-R) R :=
        (Complex.continuous_ofReal.comp continuous_oscSawDeriv).intervalIntegrable (-R) R
      have hv'_int : IntervalIntegrable v' volume (-R) R :=
        (by fun_prop : Continuous v').intervalIntegrable (-R) R
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
      have hu_pos : u R = 0 := by
        dsimp [u, R]
        have h0 : oscSaw ((N : ℝ) * Real.pi) = 0 := by
          simpa using oscSaw_int_mul_pi (N : ℤ)
        rw [h0, Complex.ofReal_zero]
      have hu_neg : u (-R) = 0 := by
        dsimp [u, R]
        have h0 := oscSaw_int_mul_pi (-(N : ℤ))
        have heq : -((N : ℝ) * Real.pi) = ((-(N : ℤ) : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [heq]
        have h0' : oscSaw (((-(N : ℤ) : ℤ) : ℝ) * Real.pi) = 0 := h0
        rw [h0', Complex.ofReal_zero]
      have hcomm : ∫ y in (-R)..R, Complex.exp (-(y * 2 : ℂ) * Complex.I) * (oscSaw y : ℂ) =
          ∫ y in (-R)..R, u y * v' y := by
        refine intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
      have hint_eq : ∫ y in (-R)..R, Complex.exp (-(y * 2 : ℂ) * Complex.I) * (oscSaw y : ℂ) =
          -∫ y in (-R)..R, (oscSawDeriv y : ℂ) *
            ((Complex.I / 2) * Complex.exp (-(y * 2 : ℂ) * Complex.I)) := by
        rw [hcomm, hibp, hu_pos, hu_neg, zero_mul, zero_mul, sub_zero, zero_sub]
      have hsymm_rew : symmTruncFourier (fun x : ℝ ↦ (oscSaw x : ℂ)) R 2 =
          c₀ • ∫ y in (-R)..R, Complex.exp (-(y * 2 : ℂ) * Complex.I) * (oscSaw y : ℂ) := by
        rw [symmTruncFourier_def]
        dsimp [c₀]
      change (symmTruncFourier (fun x : ℝ ↦ (oscSaw x : ℂ)) R 2).re ≤ _
      rw [hsymm_rew, hint_eq, smul_neg, Complex.neg_re, Complex.real_smul]
      have hre_smul : ((c₀ : ℂ) * ∫ y in (-R)..R, (oscSawDeriv y : ℂ) *
            ((Complex.I / 2) * Complex.exp (-(y * 2 : ℂ) * Complex.I))).re =
          c₀ * (∫ y in (-R)..R, (oscSawDeriv y : ℂ) *
            ((Complex.I / 2) * Complex.exp (-(y * 2 : ℂ) * Complex.I))).re := by
        simp [c₀]
      rw [hre_smul]
      have hre_int : (∫ y in (-R)..R, (oscSawDeriv y : ℂ) *
            ((Complex.I / 2) * Complex.exp (-(y * 2 : ℂ) * Complex.I))).re =
          ∫ y in (-R)..R, ((oscSawDeriv y : ℂ) *
            ((Complex.I / 2) * Complex.exp (-(y * 2 : ℂ) * Complex.I))).re := by
        have hint_c : IntervalIntegrable (fun y : ℝ ↦ (oscSawDeriv y : ℂ) *
            ((Complex.I / 2) * Complex.exp (-(y * 2 : ℂ) * Complex.I))) volume (-R) R :=
          ((Complex.continuous_ofReal.comp continuous_oscSawDeriv).mul
            (by fun_prop)).intervalIntegrable (-R) R
        exact (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
      rw [hre_int]
      have hre_integrand : (fun y : ℝ ↦ ((oscSawDeriv y : ℂ) *
            ((Complex.I / 2) * Complex.exp (-(y * 2 : ℂ) * Complex.I))).re) =
          fun y : ℝ ↦ (1 / 2 : ℝ) * (oscSawDeriv y * Real.sin (2 * y)) := by
        ext y
        have hexp : Complex.exp (-(y * 2 : ℂ) * Complex.I) =
            (Real.cos (2 * y) : ℂ) - (Real.sin (2 * y) : ℂ) * Complex.I := by
          rw [show -(y * 2 : ℂ) * Complex.I = (((-(2 * y) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_mul_I]
          simp
          ring
        rw [hexp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.div_ofNat_re, Complex.I_re, zero_div, Complex.div_ofNat_im, Complex.I_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_im, mul_zero, add_zero, sub_self]
        ring
      rw [hre_integrand, intervalIntegral.integral_const_mul]
      have hsplit : ∫ y in (-R)..R, oscSawDeriv y * Real.sin (2 * y) =
          (∫ y in (-R)..0, oscSawDeriv y * Real.sin (2 * y)) +
            (∫ y in (0 : ℝ)..R, oscSawDeriv y * Real.sin (2 * y)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_oscSawDeriv.mul (by fun_prop)).intervalIntegrable (-R) 0)
          ((continuous_oscSawDeriv.mul (by fun_prop)).intervalIntegrable 0 R)).symm
      have hneg_nn : 0 ≤ ∫ y in (-R)..0, oscSawDeriv y * Real.sin (2 * y) := by
        have hR_nn : -R ≤ 0 := neg_nonpos.mpr (by dsimp [R]; positivity)
        refine intervalIntegral.integral_nonneg hR_nn fun y _ ↦ ?_
        dsimp [oscSawDeriv]
        rw [mul_assoc]
        exact mul_nonneg (by positivity) (mul_self_nonneg (Real.sin (2 * y)))
      have hpos_eq : ∫ y in (0 : ℝ)..R, oscSawDeriv y * Real.sin (2 * y) =
          (Real.pi / 2) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := hsum_0N N
      have hge : (Real.pi / 2) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤
          ∫ y in (-R)..R, oscSawDeriv y * Real.sin (2 * y) := by
        linarith [hsplit, hneg_nn, hpos_eq]
      nlinarith [hc₀_pos]
    have htend_N : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.pi) atTop atTop :=
      Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop
    have htend_L : Tendsto (fun N : ℕ ↦
        (symmTruncFourier (fun x : ℝ ↦ (oscSaw x : ℂ)) ((N : ℝ) * Real.pi) 2).re)
        atTop (𝓝 L.re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp (hL.comp htend_N))
    have hneg_coef : -(c₀ * Real.pi / 4) < 0 := by
      have : 0 < c₀ * Real.pi / 4 := by positivity
      linarith
    have htend_bot : Tendsto (fun N : ℕ ↦
        -(c₀ * Real.pi / 4) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hneg_coef htend_harm
    have hlt_ev : ∀ᶠ N : ℕ in atTop,
        (symmTruncFourier (fun x : ℝ ↦ (oscSaw x : ℂ)) ((N : ℝ) * Real.pi) 2).re < L.re - 1 := by
      filter_upwards [htend_bot.eventually_lt_atBot (L.re - 1)] with N hN
      exact (hsymm_re N).trans_lt hN
    have hgt_ev : ∀ᶠ N : ℕ in atTop,
        L.re - 1 < (symmTruncFourier (fun x : ℝ ↦ (oscSaw x : ℂ)) ((N : ℝ) * Real.pi) 2).re :=
      htend_L.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨N, h1, h2⟩ := (hlt_ev.and hgt_ev).exists
    linarith

end Papers.arxiv_2301_07106
