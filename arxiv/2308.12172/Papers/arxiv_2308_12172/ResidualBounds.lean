module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Kozyreff, "Multiple-scale analysis of the simplest large-delay differential equation",
arXiv:2308.12172 (2023), https://arxiv.org/abs/2308.12172v1. Original paper copyright (c) 2023
Gregory Kozyreff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2308_12172.PeriodicDiffusion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigorous `O(T⁻³)` DDE Residual Estimate for the Multiple-Scale Approximation

This module proves that the two-time multiple-scale approximation `multiscaleApprox r T Y`
derived in Sections 1 and 3 of Gregory Kozyreff,
*Multiple-scale analysis of the simplest large-delay differential equation* (`arXiv:2308.12172`),
satisfies the linear delay-differential equation `y'(t) + y(t) = r * y(t - T)` up to an
explicit `O(T⁻³)` residual on diffusive time slabs `0 ≤ t ≤ Z * T³`.

## Main declarations

* `Papers.arxiv_2308_12172.multiscaleApprox_residual_bound`: for any `r > 0`, `Z ≥ 0`, and smooth
  1-periodic diffusion solution `Y` satisfying `PeriodicDiffusionSol Z Y Ys Yss Yz`, there exist
  `T₀ > 0` and `C ≥ 0` such that for all `T ≥ T₀` and `t ∈ [0, Z * T³]`,
  `|y_approx'(t) + y_approx(t) - r * y_approx(t - T)| ≤ multiscaleFactor r s z * (C / T³)`.
* `Papers.arxiv_2308_12172.multiscaleApprox_residual_bound_r_one`: specialization to `r = 1`,
  giving the uniform absolute `O(T⁻³)` DDE residual
  `|y_approx'(t) + y_approx(t) - y_approx(t - T)| ≤ C / T³` on `0 ≤ t ≤ Z * T³`.

## Source correspondence

* `KozySIREV2023pourArxiv.tex`:
  - eqs. `\label{sol}` and `\label{intro:diffusion}` (lines 131–140):
    `multiscaleApprox_residual_bound`, `multiscaleApprox_residual_bound_r_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped Real

namespace Papers.arxiv_2308_12172

private lemma exp_small_taylor_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ 3 * |x| ^ 3 := by
  have hseg_abs : ∀ (a u : ℝ), u ∈ segment ℝ (0 : ℝ) a → |u| ≤ |a| := fun a u hu ↦ by
    rw [segment_eq_image'] at hu
    rcases hu with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simpa [zero_add, smul_eq_mul, abs_mul, abs_of_nonneg ht0] using
      mul_le_of_le_one_left (abs_nonneg a) ht1
  have hexp1 : ∀ w : ℝ, |w| ≤ 1 → |Real.exp w - 1| ≤ 3 * |w| := fun w hw ↦ by
    have hdiff : Differentiable ℝ Real.exp := Real.differentiable_exp
    have hexp_1_lt_3 : Real.exp 1 ≤ 3 := by
      have h6 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
        have h := Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)
        linarith
      have h6_inv : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
        rw [show (1 / 6 : ℝ) = -(-1 / 6) by ring, Real.exp_neg]
        rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        simpa using h6
      have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hpow]
      have h6p : (Real.exp (1 / 6 : ℝ)) ^ 6 < (6 / 5 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ h6_inv (Real.exp_pos _).le (by norm_num)
      linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]
    have hd_bd : ∀ u ∈ Icc (-1 : ℝ) 1, ‖deriv Real.exp u‖ ≤ 3 := fun u hu ↦ by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos u).le]
      exact (Real.exp_le_exp.mpr hu.2).trans hexp_1_lt_3
    have hmvt := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ hdiff u) hd_bd (x := (0 : ℝ)) (by norm_num) (y := w) (abs_le.mp hw)
    simpa [Real.exp_zero, Real.norm_eq_abs] using hmvt
  have hexp2 : ∀ w : ℝ, |w| ≤ 1 → |Real.exp w - (1 + w)| ≤ 3 * w ^ 2 := fun w hw ↦ by
    have hdiff : Differentiable ℝ (fun u : ℝ ↦ Real.exp u - u) :=
      Real.differentiable_exp.sub differentiable_id
    have hd_bd : ∀ u ∈ segment ℝ (0 : ℝ) w,
        ‖deriv (fun t : ℝ ↦ Real.exp t - t) u‖ ≤ 3 * |w| := fun u hu ↦ by
      have hu_abs := hseg_abs w u hu
      have hderiv : deriv (fun t : ℝ ↦ Real.exp t - t) u = Real.exp u - 1 :=
        ((Real.hasDerivAt_exp u).sub (hasDerivAt_id u)).deriv
      rw [hderiv, Real.norm_eq_abs]
      calc |Real.exp u - 1| ≤ 3 * |u| := hexp1 u (hu_abs.trans hw)
        _ ≤ 3 * |w| := by gcongr
    have hmvt := (convex_segment (0 : ℝ) w).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ hdiff u) hd_bd (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
    simp only [Real.exp_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have hsub : Real.exp w - w - 1 = Real.exp w - (1 + w) := by ring
    rw [hsub] at hmvt
    rw [← sq_abs w]
    exact hmvt.trans_eq (by ring)
  have hdiff3 : Differentiable ℝ (fun u : ℝ ↦ Real.exp u - (u + u ^ 2 / 2)) :=
    Real.differentiable_exp.sub (differentiable_id.add ((differentiable_id.pow 2).div_const 2))
  have hd_bd3 : ∀ u ∈ segment ℝ (0 : ℝ) x,
      ‖deriv (fun t : ℝ ↦ Real.exp t - (t + t ^ 2 / 2)) u‖ ≤ 3 * x ^ 2 := fun u hu ↦ by
    have hu_abs := hseg_abs x u hu
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      have h := (hasDerivAt_id u).pow 2
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv
        (by norm_num)
    have hderiv : deriv (fun t : ℝ ↦ Real.exp t - (t + t ^ 2 / 2)) u = Real.exp u - (1 + u) := by
      have h := (Real.hasDerivAt_exp u).sub ((hasDerivAt_id u).add (hp.div_const 2))
      refine h.deriv.trans ?_
      ring
    rw [hderiv, Real.norm_eq_abs]
    calc |Real.exp u - (1 + u)| ≤ 3 * u ^ 2 := hexp2 u (hu_abs.trans hx)
      _ ≤ 3 * x ^ 2 := by
          have : u ^ 2 ≤ x ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
          linarith
  have hmvt3 := (convex_segment (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ hdiff3 u) hd_bd3 (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero, Real.norm_eq_abs] at hmvt3
  have hsub3 : Real.exp x - (x + x ^ 2 / 2) - 1 = Real.exp x - (1 + x + x ^ 2 / 2) := by ring
  rw [hsub3] at hmvt3
  calc |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ 3 * x ^ 2 * |x| := hmvt3
    _ = 3 * |x| ^ 3 := by rw [← sq_abs x]; ring

private lemma residual_alg_cancel (T L Y Ys Yss Yz Ydel R_exp R_Y : ℝ) (hT : T ≠ 0)
    (hpde : Yz = (1 / 2) * Yss) :
    let a₁ : ℝ := -1
    let a₂ : ℝ := 1 + L
    let dsdT : ℝ := (1 + a₁ / T + a₂ / T ^ 2) / T
    let dzdT : ℝ := 1 / T ^ 3
    let ds : ℝ := 1 / T - (1 + L) / T ^ 2
    let dz : ℝ := -(1 / T ^ 2)
    (hR_exp : R_exp = Real.exp (L / T - (L + L ^ 2 / 2) / T ^ 2) - (1 + L / T - L / T ^ 2)) →
    (hR_Y : R_Y = Ydel - (Y + ds * Ys + dz * Yz + (ds ^ 2 / 2) * Yss)) →
    ((dsdT * L - dzdT * (L ^ 2 / 2)) * Y + dsdT * Ys + dzdT * Yz) + Y -
        Real.exp (L / T - (L + L ^ 2 / 2) / T ^ 2) * Ydel =
      ((L * a₂ - L ^ 2 / 2) / T ^ 3 * Y +
        (a₂ + L * a₂ + L) / T ^ 3 * Ys +
        (1 + L) / T ^ 3 * Yz +
        (2 * a₂ - L) / (2 * T ^ 3) * Yss) +
      (-(L * a₂) / T ^ 4 * Ys - L / T ^ 4 * Yz -
        (a₂ ^ 2 - 2 * L * a₂ - L) / (2 * T ^ 4) * Yss) +
      (-(L * a₂ ^ 2 + 2 * L * a₂) / (2 * T ^ 5) * Yss +
        L * a₂ ^ 2 / (2 * T ^ 6) * Yss) -
      (R_exp * Ydel + (1 + L / T - L / T ^ 2) * R_Y) := by
  intro a₁ a₂ dsdT dzdT ds dz hR_exp hR_Y
  have hexp : Real.exp (L / T - (L + L ^ 2 / 2) / T ^ 2) = (1 + L / T - L / T ^ 2) + R_exp := by
    linarith
  have hY : Ydel = (Y + ds * Ys + dz * Yz + (ds ^ 2 / 2) * Yss) + R_Y := by linarith
  rw [hexp, hY, hpde]
  dsimp only [dsdT, dzdT, ds, dz, a₁, a₂]
  field_simp [hT]
  ring

private lemma residual_poly_part_bound {T L Y Ys Yss Yz M : ℝ} (hT1 : 1 ≤ T) (hMpos : 0 < M)
    (hY : |Y| ≤ M) (hYs : |Ys| ≤ M) (hYss : |Yss| ≤ M) (hYz : |Yz| ≤ M) :
    let a₂ : ℝ := 1 + L
    let P : ℝ := 1 + |L| + L ^ 2
    |((L * a₂ - L ^ 2 / 2) / T ^ 3 * Y +
        (a₂ + L * a₂ + L) / T ^ 3 * Ys +
        (1 + L) / T ^ 3 * Yz +
        (2 * a₂ - L) / (2 * T ^ 3) * Yss) +
      (-(L * a₂) / T ^ 4 * Ys - L / T ^ 4 * Yz -
        (a₂ ^ 2 - 2 * L * a₂ - L) / (2 * T ^ 4) * Yss) +
      (-(L * a₂ ^ 2 + 2 * L * a₂) / (2 * T ^ 5) * Yss +
        L * a₂ ^ 2 / (2 * T ^ 6) * Yss)| ≤
      (64 * M * P ^ 3) / T ^ 3 := by
  intro a₂ P
  have hTpos : 0 < T := by linarith
  have hP1 : 1 ≤ P := by linarith [abs_nonneg L, sq_nonneg L]
  have hP2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  have hP3 : P ^ 2 ≤ P ^ 3 := by
    calc P ^ 2 = P ^ 2 * 1 := (mul_one _).symm
      _ ≤ P ^ 2 * P := by gcongr
      _ = P ^ 3 := by ring
  have ha2_bd : |a₂| ≤ P := by
    calc |1 + L| ≤ 1 + |L| := by simpa using abs_add_le (1 : ℝ) L
      _ ≤ P := by linarith [sq_nonneg L]
  have ha2_sq : a₂ ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha2_bd 2
  have hL_bd : |L| ≤ P := by linarith [sq_nonneg L]
  have hL2_bd : L ^ 2 ≤ P := by linarith [abs_nonneg L]
  have hT4_ge : T ^ 3 ≤ T ^ 4 := by
    calc T ^ 3 = T ^ 3 * 1 := (mul_one _).symm
      _ ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ = T ^ 4 := by ring
  have hT5_ge : T ^ 3 ≤ T ^ 5 := by
    have hT45 : T ^ 4 ≤ T ^ 5 := by
      calc T ^ 4 = T ^ 4 * 1 := (mul_one _).symm
        _ ≤ T ^ 4 * T := mul_le_mul_of_nonneg_left hT1 (by positivity)
        _ = T ^ 5 := by ring
    exact hT4_ge.trans hT45
  have hT6_ge : T ^ 3 ≤ T ^ 6 := by
    have hT56 : T ^ 5 ≤ T ^ 6 := by
      calc T ^ 5 = T ^ 5 * 1 := (mul_one _).symm
        _ ≤ T ^ 5 * T := mul_le_mul_of_nonneg_left hT1 (by positivity)
        _ = T ^ 6 := by ring
    exact hT5_ge.trans hT56
  have hP13 : P ≤ P ^ 3 := hP2.trans hP3
  have hc1 : |(L * a₂ - L ^ 2 / 2) / T ^ 3 * Y| ≤ 2 * M * P ^ 2 / T ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < T ^ 3)]
    have hnum : |L * a₂ - L ^ 2 / 2| ≤ 2 * P ^ 2 := by
      have hL2nn : 0 ≤ L ^ 2 := sq_nonneg L
      calc |L * a₂ - L ^ 2 / 2| ≤ |L * a₂| + |L ^ 2 / 2| := abs_sub _ _
        _ = |L| * |a₂| + L ^ 2 / 2 := by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ L ^ 2 / 2)]
        _ ≤ P * P + P ^ 2 := add_le_add (mul_le_mul hL_bd ha2_bd (abs_nonneg _) (by positivity))
              (by linarith only [hL2_bd, hP2, hL2nn])
        _ = 2 * P ^ 2 := by ring
    calc (|L * a₂ - L ^ 2 / 2| / T ^ 3) * |Y| ≤ ((2 * P ^ 2) / T ^ 3) * M := by gcongr
      _ = 2 * M * P ^ 2 / T ^ 3 := by ring
  have hc2 : |(a₂ + L * a₂ + L) / T ^ 3 * Ys| ≤ 3 * M * P ^ 2 / T ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < T ^ 3)]
    have hnum : |a₂ + L * a₂ + L| ≤ 3 * P ^ 2 := by
      calc |a₂ + L * a₂ + L| ≤ |a₂ + L * a₂| + |L| := abs_add_le _ _
        _ ≤ (|a₂| + |L| * |a₂|) + |L| := by
              gcongr
              exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ (P + P * P) + P := by gcongr
        _ ≤ P ^ 2 + P ^ 2 + P ^ 2 := by linarith only [hP2]
        _ = 3 * P ^ 2 := by ring
    calc (|a₂ + L * a₂ + L| / T ^ 3) * |Ys| ≤ ((3 * P ^ 2) / T ^ 3) * M := by gcongr
      _ = 3 * M * P ^ 2 / T ^ 3 := by ring
  have hc3 : |(1 + L) / T ^ 3 * Yz| ≤ M * P / T ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < T ^ 3)]
    calc (|1 + L| / T ^ 3) * |Yz| ≤ (P / T ^ 3) * M := by gcongr
      _ = M * P / T ^ 3 := by ring
  have hc4 : |(2 * a₂ - L) / (2 * T ^ 3) * Yss| ≤ 2 * M * P / T ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * T ^ 3)]
    have hnum : |2 * a₂ - L| ≤ 4 * P := by
      calc |2 * a₂ - L| ≤ |2 * a₂| + |L| := abs_sub _ _
        _ = 2 * |a₂| + |L| := by rw [abs_mul, abs_of_pos zero_lt_two]
        _ ≤ 2 * P + P := by gcongr
        _ ≤ 4 * P := by linarith only [hP1]
    calc (|2 * a₂ - L| / (2 * T ^ 3)) * |Yss| ≤ ((4 * P) / (2 * T ^ 3)) * M := by gcongr
      _ = 2 * M * P / T ^ 3 := by ring
  have hc5 : |-(L * a₂) / T ^ 4 * Ys| ≤ M * P ^ 2 / T ^ 3 := by
    rw [abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < T ^ 4)]
    calc (|L| * |a₂| / T ^ 4) * |Ys| ≤ (P * P / T ^ 3) * M := by gcongr
      _ = M * P ^ 2 / T ^ 3 := by ring
  have hc6 : |L / T ^ 4 * Yz| ≤ M * P / T ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < T ^ 4)]
    calc (|L| / T ^ 4) * |Yz| ≤ (P / T ^ 3) * M := by gcongr
      _ = M * P / T ^ 3 := by ring
  have hc7 : |(a₂ ^ 2 - 2 * L * a₂ - L) / (2 * T ^ 4) * Yss| ≤ 2 * M * P ^ 2 / T ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * T ^ 4)]
    have hnum : |a₂ ^ 2 - 2 * L * a₂ - L| ≤ 4 * P ^ 2 := by
      calc |a₂ ^ 2 - 2 * L * a₂ - L| ≤ |a₂ ^ 2 - 2 * L * a₂| + |L| := abs_sub _ _
        _ ≤ (a₂ ^ 2 + 2 * |L| * |a₂|) + |L| := by
              gcongr
              exact (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg (sq_nonneg a₂), abs_mul, abs_mul, abs_of_pos zero_lt_two])
        _ ≤ (P ^ 2 + 2 * P * P) + P := by gcongr
        _ ≤ (P ^ 2 + 2 * P * P) + P ^ 2 := by gcongr
        _ = 4 * P ^ 2 := by ring
    calc (|a₂ ^ 2 - 2 * L * a₂ - L| / (2 * T ^ 4)) * |Yss|
        ≤ ((4 * P ^ 2) / (2 * T ^ 3)) * M := by gcongr
      _ = 2 * M * P ^ 2 / T ^ 3 := by ring
  have hc8 : |-(L * a₂ ^ 2 + 2 * L * a₂) / (2 * T ^ 5) * Yss| ≤ 2 * M * P ^ 3 / T ^ 3 := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * T ^ 5)]
    have hnum : |L * a₂ ^ 2 + 2 * L * a₂| ≤ 4 * P ^ 3 := by
      calc |L * a₂ ^ 2 + 2 * L * a₂| ≤ |L * a₂ ^ 2| + |2 * L * a₂| := abs_add_le _ _
        _ = |L| * a₂ ^ 2 + 2 * |L| * |a₂| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg a₂), abs_mul, abs_mul,
                abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        _ ≤ P * P ^ 2 + 2 * P * P := by gcongr
        _ ≤ P * P ^ 2 + 2 * P ^ 3 := by linarith only [hP3]
        _ ≤ 4 * P ^ 3 := by
              calc P * P ^ 2 + 2 * P ^ 3 = 3 * P ^ 3 := by ring
                _ ≤ 4 * P ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc (|L * a₂ ^ 2 + 2 * L * a₂| / (2 * T ^ 5)) * |Yss|
        ≤ ((4 * P ^ 3) / (2 * T ^ 3)) * M := by gcongr
      _ = 2 * M * P ^ 3 / T ^ 3 := by ring
  have hc9 : |L * a₂ ^ 2 / (2 * T ^ 6) * Yss| ≤ M * P ^ 3 / T ^ 3 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * T ^ 6),
      abs_of_nonneg (sq_nonneg a₂)]
    have hnum9 : |L| * a₂ ^ 2 ≤ P * P ^ 2 :=
      mul_le_mul hL_bd ha2_sq (sq_nonneg _) (by positivity)
    have hden9 : 1 * T ^ 3 ≤ 2 * T ^ 6 := by
      calc 1 * T ^ 3 = T ^ 3 := one_mul _
        _ ≤ T ^ 6 := hT6_ge
        _ ≤ 2 * T ^ 6 := le_mul_of_one_le_left (by positivity) (by norm_num)
    calc (|L| * a₂ ^ 2 / (2 * T ^ 6)) * |Yss| ≤ (P * P ^ 2 / (1 * T ^ 3)) * M :=
          mul_le_mul (div_le_div₀ (by positivity) hnum9 (by positivity) hden9) hYss
            (abs_nonneg _) (by positivity)
      _ = M * P ^ 3 / T ^ 3 := by ring
  set q1 := (L * a₂ - L ^ 2 / 2) / T ^ 3 * Y
  set q2 := (a₂ + L * a₂ + L) / T ^ 3 * Ys
  set q3 := (1 + L) / T ^ 3 * Yz
  set q4 := (2 * a₂ - L) / (2 * T ^ 3) * Yss
  set q5 := -(L * a₂) / T ^ 4 * Ys
  set q6 := L / T ^ 4 * Yz
  set q7 := (a₂ ^ 2 - 2 * L * a₂ - L) / (2 * T ^ 4) * Yss
  set q8 := -(L * a₂ ^ 2 + 2 * L * a₂) / (2 * T ^ 5) * Yss
  set q9 := L * a₂ ^ 2 / (2 * T ^ 6) * Yss
  have htri9 : |(q1 + q2 + q3 + q4) + (q5 - q6 - q7) + (q8 + q9)| ≤
      (|q1| + |q2| + |q3| + |q4|) + (|q5| + |q6| + |q7|) + (|q8| + |q9|) := by
    have h12 : |q1 + q2| ≤ |q1| + |q2| := abs_add_le q1 q2
    have h123 : |q1 + q2 + q3| ≤ |q1| + |q2| + |q3| :=
      (abs_add_le (q1 + q2) q3).trans (add_le_add_left h12 _)
    have hb1 : |q1 + q2 + q3 + q4| ≤ |q1| + |q2| + |q3| + |q4| :=
      (abs_add_le (q1 + q2 + q3) q4).trans (add_le_add_left h123 _)
    have hb2 : |q5 - q6 - q7| ≤ |q5| + |q6| + |q7| :=
      (abs_sub (q5 - q6) q7).trans (add_le_add_left (abs_sub q5 q6) _)
    have hb3 : |q8 + q9| ≤ |q8| + |q9| := abs_add_le q8 q9
    have hb12 : |(q1 + q2 + q3 + q4) + (q5 - q6 - q7)| ≤
        (|q1| + |q2| + |q3| + |q4|) + (|q5| + |q6| + |q7|) :=
      (abs_add_le _ _).trans (add_le_add hb1 hb2)
    exact (abs_add_le _ _).trans (add_le_add hb12 hb3)
  have hMP1 : M * P ≤ M * P ^ 3 := mul_le_mul_of_nonneg_left hP13 hMpos.le
  have hMP2 : M * P ^ 2 ≤ M * P ^ 3 := mul_le_mul_of_nonneg_left hP3 hMpos.le
  calc |(q1 + q2 + q3 + q4) + (q5 - q6 - q7) + (q8 + q9)|
      ≤ (|q1| + |q2| + |q3| + |q4|) + (|q5| + |q6| + |q7|) + (|q8| + |q9|) := htri9
    _ ≤ (2 * M * P ^ 2 / T ^ 3 + 3 * M * P ^ 2 / T ^ 3 + M * P / T ^ 3 + 2 * M * P / T ^ 3) +
          (M * P ^ 2 / T ^ 3 + M * P / T ^ 3 + 2 * M * P ^ 2 / T ^ 3) +
          (2 * M * P ^ 3 / T ^ 3 + M * P ^ 3 / T ^ 3) :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hc1 hc2) hc3) hc4)
            (add_le_add (add_le_add hc5 hc6) hc7)) (add_le_add hc8 hc9)
    _ = (4 * (M * P) + 8 * (M * P ^ 2) + 3 * (M * P ^ 3)) / T ^ 3 := by ring
    _ ≤ (4 * (M * P ^ 3) + 8 * (M * P ^ 3) + 3 * (M * P ^ 3)) / T ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith only [hMP1, hMP2]
    _ ≤ (64 * M * P ^ 3) / T ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hMP3nn : 0 ≤ M * P ^ 3 := by positivity
          linarith only [hMP3nn]

/-- Universal `O(T⁻³)` relative DDE residual bound on a diffusive slab `0 ≤ z ≤ Z`
(i.e. `0 ≤ t ≤ Z * T³`): for any `r > 0`, `Z ≥ 0`, and smooth 1-periodic solution `Y` of
`∂_z Y = (1/2) ∂_s² Y` satisfying `PeriodicDiffusionSol Z Y Ys Yss Yz`, there exist constants
`T₀ > 0` and `C ≥ 0` such that for all `T ≥ T₀` and `t ∈ [0, Z * T³]`, the multiple-scale
approximation `y_approx := multiscaleApprox r T Y` satisfies
`|y_approx'(t) + y_approx(t) - r * y_approx(t - T)| ≤ multiscaleFactor r s z * (C / T³)`. -/
theorem multiscaleApprox_residual_bound {r Z : ℝ} (hr : 0 < r) (_hZ : 0 ≤ Z)
    {Y Ys Yss Yz : ℝ → ℝ → ℝ} (hsol : PeriodicDiffusionSol Z Y Ys Yss Yz) :
    ∃ T₀ > 0, ∃ C ≥ 0, ∀ {T t : ℝ}, T₀ ≤ T → t ∈ Icc 0 (Z * T ^ 3) →
      |deriv (multiscaleApprox r T Y) t + multiscaleApprox r T Y t -
        r * multiscaleApprox r T Y (t - T)| ≤
        multiscaleFactor r (strainedFastTime (-1) (1 + Real.log r) T t) (slowTime T t) *
          (C / T ^ 3) := by
  obtain ⟨M, hMpos, hMtay⟩ := hsol.taylor_bound
  set L : ℝ := Real.log r
  set a₁ : ℝ := -1
  set a₂ : ℝ := 1 + L
  set T₀ : ℝ := max 4 (max (4 * (1 + |L|)) (4 * (|L| + L ^ 2)))
  have hT₀pos : 0 < T₀ := by positivity
  set K_exp : ℝ := 3 * (|L| + |L + L ^ 2 / 2|) ^ 3 + |L| * |L + L ^ 2 / 2| + (L + L ^ 2 / 2) ^ 2 / 2
  set P : ℝ := 1 + |L| + L ^ 2
  refine ⟨T₀, hT₀pos, 64 * M * P ^ 3 + 16 * M * K_exp + 16 * M * (1 + |L|) ^ 3,
    by positivity, ?_⟩
  intro T t hT ht
  have hTge4 : 4 ≤ T := le_trans (le_max_left _ _) hT
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT4L1 : 4 * (1 + |L|) ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4L2 : 4 * (|L| + L ^ 2) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  set s : ℝ := strainedFastTime a₁ a₂ T t
  set z : ℝ := slowTime T t
  set ds : ℝ := 1 / T - (1 + L) / T ^ 2
  set dz : ℝ := -(1 / T ^ 2)
  set x : ℝ := L / T - (L + L ^ 2 / 2) / T ^ 2
  have hz_mem : z ∈ Icc (-1 : ℝ) Z := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ z := div_nonneg ht.1 (by positivity)
      linarith
    · change slowTime T t ≤ Z
      rw [slowTime_def, div_le_iff₀ (by positivity)]
      exact ht.2
  have hds_abs : |ds| ≤ 1 / T + (1 + |L|) / T ^ 2 := by
    calc |1 / T - (1 + L) / T ^ 2| ≤ |1 / T| + |(1 + L) / T ^ 2| := abs_sub _ _
      _ = 1 / T + |1 + L| / T ^ 2 := by
            rw [abs_of_pos (by positivity : 0 < 1 / T), abs_div,
              abs_of_pos (by positivity : 0 < T ^ 2)]
      _ ≤ 1 / T + (1 + |L|) / T ^ 2 := by
            gcongr; simpa using abs_add_le (1 : ℝ) L
  have hds_le : |ds| ≤ 2 / T := by
    have hL_le : (1 + |L|) / T ≤ 1 := (div_le_one hTpos).mpr (by linarith)
    calc |ds| ≤ 1 / T + (1 + |L|) / T ^ 2 := hds_abs
      _ = 1 / T + ((1 + |L|) / T) / T := by ring
      _ ≤ 1 / T + 1 / T := by gcongr
      _ = 2 / T := by ring
  have hds_le1 : |ds| ≤ 1 := hds_le.trans ((div_le_one hTpos).mpr (by linarith))
  have hdz_abs : |dz| = 1 / T ^ 2 := by
    simp only [dz, abs_neg, abs_of_pos (by positivity : 0 < 1 / T ^ 2)]
  have hdz_le1 : |dz| ≤ 1 := by
    rw [hdz_abs, div_le_one (by positivity)]
    nlinarith
  have hx_abs : |x| ≤ (|L| + |L + L ^ 2 / 2|) / T := by
    calc |L / T - (L + L ^ 2 / 2) / T ^ 2|
        ≤ |L / T| + |(L + L ^ 2 / 2) / T ^ 2| := abs_sub _ _
      _ = |L| / T + |L + L ^ 2 / 2| / T ^ 2 := by
            rw [abs_div, abs_div, abs_of_pos hTpos, abs_of_pos (by positivity : 0 < T ^ 2)]
      _ ≤ |L| / T + |L + L ^ 2 / 2| / T := by
            gcongr
            exact le_self_pow₀ hT1 (by norm_num)
      _ = (|L| + |L + L ^ 2 / 2|) / T := by ring
  have hx_le1 : |x| ≤ 1 := by
    have hLsum : |L| + |L + L ^ 2 / 2| ≤ |L| + (|L| + L ^ 2 / 2) := by
      gcongr
      have hsqnn : 0 ≤ L ^ 2 / 2 := by positivity
      calc |L + L ^ 2 / 2| ≤ |L| + |L ^ 2 / 2| := abs_add_le L (L ^ 2 / 2)
        _ = |L| + L ^ 2 / 2 := by rw [abs_of_nonneg hsqnn]
    refine hx_abs.trans ((div_le_one hTpos).mpr ?_)
    linarith [abs_nonneg L, sq_nonneg L]
  have hMt := hMtay s z ds dz hz_mem hds_le1 hdz_le1
  have hY_bd := hMt.1
  have hYs_bd := hMt.2.1
  have hYss_bd := hMt.2.2.1
  have hYz_bd := hMt.2.2.2.1
  have hderiv := (hasDerivAt_multiscaleApprox hr T hsol.hasFDeriv_Y t).deriv
  have hs_shift : strainedFastTime a₁ a₂ T (t - T) = (s - 1) + ds := by
    rw [strainedFastTime_sub_delay a₁ a₂ hTpos.ne' t]
    simp only [s, a₁, a₂, ds]
    ring
  have hz_shift : slowTime T (t - T) = z + dz := by
    rw [slowTime_sub_delay hTpos.ne' t]
    simp only [z, dz]
    ring
  have hY_per : Y ((s - 1) + ds) (z + dz) = Y (s + ds) (z + dz) := by
    have heq : (s - 1) + ds = (s + ds) - 1 := by ring
    rw [heq, hsol.periodic]
  have hr_fac : r * multiscaleFactor r ((s - 1) + ds) (z + dz) =
      Real.exp x * multiscaleFactor r s z := by
    have heq1 : (s - 1) + ds = s - (1 - 1 / T + (1 + L) / T ^ 2) := by simp only [ds]; ring
    have heq2 : z + dz = z - 1 / T ^ 2 := by simp only [dz]; ring
    rw [heq1, heq2, multiscaleFactor_delay_ratio hr T s z, ← mul_assoc]
    have hrr : r * (r⁻¹ * Real.exp (L / T - (L + L ^ 2 / 2) / T ^ 2)) = Real.exp x := by
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [hrr]
  rw [hderiv, multiscaleApprox_def, multiscaleApprox_def, hs_shift, hz_shift, hY_per]
  have hr_approx_del : r * (multiscaleFactor r (s - 1 + ds) (z + dz) * Y (s + ds) (z + dz)) =
      multiscaleFactor r s z * (Real.exp x * Y (s + ds) (z + dz)) := by
    calc r * (multiscaleFactor r (s - 1 + ds) (z + dz) * Y (s + ds) (z + dz))
        = (r * multiscaleFactor r (s - 1 + ds) (z + dz)) * Y (s + ds) (z + dz) := by ring
      _ = (Real.exp x * multiscaleFactor r s z) * Y (s + ds) (z + dz) := by rw [hr_fac]
      _ = multiscaleFactor r s z * (Real.exp x * Y (s + ds) (z + dz)) := by ring
  rw [hr_approx_del]
  have hfac_pos : 0 < multiscaleFactor r s z := by
    rw [multiscaleFactor_def]
    exact mul_pos (Real.rpow_pos_of_pos hr s) (Real.exp_pos _)
  set dsdT : ℝ := (1 + a₁ / T + a₂ / T ^ 2) / T
  set dzdT : ℝ := 1 / T ^ 3
  set R_exp : ℝ := Real.exp x - (1 + L / T - L / T ^ 2)
  set R_Y : ℝ := Y (s + ds) (z + dz) -
    (Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z)
  have hcancel_alg := residual_alg_cancel T L (Y s z) (Ys s z) (Yss s z) (Yz s z)
    (Y (s + ds) (z + dz)) R_exp R_Y hTpos.ne' (hsol.pde s z) rfl rfl
  have hR_exp_bd : |R_exp| ≤ K_exp / T ^ 3 := by
    have hexp_t := exp_small_taylor_bound hx_le1
    have hsplit_exp : R_exp = (Real.exp x - (1 + x + x ^ 2 / 2)) +
        ((1 + x + x ^ 2 / 2) - (1 + L / T - L / T ^ 2)) := by
      simp only [R_exp]; ring
    have hpoly : (1 + x + x ^ 2 / 2) - (1 + L / T - L / T ^ 2) =
        (-L * (L + L ^ 2 / 2)) / T ^ 3 + ((L + L ^ 2 / 2) ^ 2 / 2) / T ^ 4 := by
      simp only [x]
      field_simp [hTpos.ne']
      ring
    have hx3 : 3 * |x| ^ 3 ≤ (3 * (|L| + |L + L ^ 2 / 2|) ^ 3) / T ^ 3 := by
      calc 3 * |x| ^ 3 ≤ 3 * ((|L| + |L + L ^ 2 / 2|) / T) ^ 3 := by gcongr
        _ = (3 * (|L| + |L + L ^ 2 / 2|) ^ 3) / T ^ 3 := by ring
    have hp1 : |(-L * (L + L ^ 2 / 2)) / T ^ 3| ≤ (|L| * |L + L ^ 2 / 2|) / T ^ 3 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < T ^ 3)]
    have hp2 : |((L + L ^ 2 / 2) ^ 2 / 2) / T ^ 4| ≤ ((L + L ^ 2 / 2) ^ 2 / 2) / T ^ 3 := by
      rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos (by positivity : 0 < T ^ 4)]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc T ^ 3 = T ^ 3 * 1 := (mul_one _).symm
        _ ≤ T ^ 3 * T := by gcongr
        _ = T ^ 4 := by ring
    calc |R_exp| ≤ |Real.exp x - (1 + x + x ^ 2 / 2)| +
            |(1 + x + x ^ 2 / 2) - (1 + L / T - L / T ^ 2)| := by
          rw [hsplit_exp]; exact abs_add_le _ _
      _ ≤ (3 * (|L| + |L + L ^ 2 / 2|) ^ 3) / T ^ 3 +
            (|(-L * (L + L ^ 2 / 2)) / T ^ 3| + |((L + L ^ 2 / 2) ^ 2 / 2) / T ^ 4|) := by
          rw [hpoly]; exact add_le_add (hexp_t.trans hx3) (abs_add_le _ _)
      _ ≤ (3 * (|L| + |L + L ^ 2 / 2|) ^ 3) / T ^ 3 +
            ((|L| * |L + L ^ 2 / 2|) / T ^ 3 + ((L + L ^ 2 / 2) ^ 2 / 2) / T ^ 3) := by
          gcongr
      _ = K_exp / T ^ 3 := by simp only [K_exp]; ring
  have hR_Y_bd : |R_Y| ≤ 11 * M / T ^ 3 := by
    have hds3 : |ds| ^ 3 ≤ 8 / T ^ 3 := by
      calc |ds| ^ 3 ≤ (2 / T) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hds_le 3
        _ = 8 / T ^ 3 := by ring
    have hdsdz : |ds| * |dz| ≤ 2 / T ^ 3 := by
      rw [hdz_abs]
      calc |ds| * (1 / T ^ 2) ≤ (2 / T) * (1 / T ^ 2) := by gcongr
        _ = 2 / T ^ 3 := by ring
    have hdz2 : |dz| ^ 2 ≤ 1 / T ^ 3 := by
      rw [hdz_abs]
      have hT34 : T ^ 3 ≤ T ^ 4 := by
        calc T ^ 3 = T ^ 3 * 1 := (mul_one _).symm
          _ ≤ T ^ 3 * T := by gcongr
          _ = T ^ 4 := by ring
      calc (1 / T ^ 2) ^ 2 = 1 / T ^ 4 := by ring
        _ ≤ 1 / T ^ 3 := div_le_div_of_nonneg_left zero_le_one (by positivity) hT34
    have hsum_bd : |ds| ^ 3 + |ds| * |dz| + |dz| ^ 2 ≤ 11 / T ^ 3 := by
      calc |ds| ^ 3 + |ds| * |dz| + |dz| ^ 2 ≤ 8 / T ^ 3 + 2 / T ^ 3 + 1 / T ^ 3 :=
            add_le_add (add_le_add hds3 hdsdz) hdz2
        _ = 11 / T ^ 3 := by ring
    calc |R_Y| ≤ M * (|ds| ^ 3 + |ds| * |dz| + |dz| ^ 2) := hMt.2.2.2.2
      _ ≤ M * (11 / T ^ 3) := mul_le_mul_of_nonneg_left hsum_bd hMpos.le
      _ = 11 * M / T ^ 3 := by ring
  have hY_del_bd : |Y (s + ds) (z + dz)| ≤ 7 * M := by
    have hY_lin : |Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z| ≤
        M * (1 + 1 + 1 + 1 / 2) := by
      have hds2_le : ds ^ 2 / 2 ≤ 1 / 2 := by
        have h1 : ds ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ds) hds_le1 2
        linarith
      have htri4 : |Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z| ≤
          |Y s z| + |ds * Ys s z| + |dz * Yz s z| + |(ds ^ 2 / 2) * Yss s z| := by
        have ha := abs_add_le (Y s z + ds * Ys s z + dz * Yz s z) ((ds ^ 2 / 2) * Yss s z)
        have hb := abs_add_le (Y s z + ds * Ys s z) (dz * Yz s z)
        have hc := abs_add_le (Y s z) (ds * Ys s z)
        linarith
      calc |Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z|
          ≤ |Y s z| + |ds * Ys s z| + |dz * Yz s z| + |(ds ^ 2 / 2) * Yss s z| := htri4
        _ = |Y s z| + |ds| * |Ys s z| + |dz| * |Yz s z| + (ds ^ 2 / 2) * |Yss s z| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ds ^ 2 / 2)]
        _ ≤ M + 1 * M + 1 * M + (1 / 2) * M := by gcongr
        _ = M * (1 + 1 + 1 + 1 / 2) := by ring
    have hRY_crude : |R_Y| ≤ 3 * M := by
      have h1 : |ds| ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hds_le1 3
      have h2 : |ds| * |dz| ≤ 1 := by
        calc |ds| * |dz| ≤ 1 * 1 := mul_le_mul hds_le1 hdz_le1 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h3 : |dz| ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hdz_le1 2
      have hsum : |ds| ^ 3 + |ds| * |dz| + |dz| ^ 2 ≤ 1 + 1 + 1 :=
        add_le_add (add_le_add h1 h2) h3
      calc |R_Y| ≤ M * (|ds| ^ 3 + |ds| * |dz| + |dz| ^ 2) := hMt.2.2.2.2
        _ ≤ M * (1 + 1 + 1) := mul_le_mul_of_nonneg_left hsum hMpos.le
        _ = 3 * M := by ring
    have hY_eq : Y (s + ds) (z + dz) =
        (Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z) + R_Y := by
      simp only [R_Y]; ring
    rw [hY_eq]
    calc |(Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z) + R_Y|
        ≤ |Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z| + |R_Y| := abs_add_le _ _
      _ ≤ M * (1 + 1 + 1 + 1 / 2) + 3 * M := add_le_add hY_lin hRY_crude
      _ ≤ 7 * M := by linarith only [hMpos]
  have h1L_bd : |1 + L / T - L / T ^ 2| ≤ 21 / 16 := by
    have hL4 : |L| / T ≤ 1 / 4 := by
      rw [div_le_iff₀ hTpos]
      linarith only [hT4L1, hTpos]
    have hL16 : |L| / T ^ 2 ≤ 1 / 16 := by
      calc |L| / T ^ 2 = (|L| / T) / T := by ring
        _ ≤ (1 / 4) / 4 := div_le_div₀ (by positivity) hL4 (by norm_num) hTge4
        _ = 1 / 16 := by norm_num
    calc |1 + L / T - L / T ^ 2| ≤ |1 + L / T| + |L / T ^ 2| := abs_sub _ _
      _ ≤ (1 + |L| / T) + |L| / T ^ 2 := by
            gcongr
            · exact (abs_add_le (1 : ℝ) (L / T)).trans_eq
                (by rw [abs_one, abs_div, abs_of_pos hTpos])
            · rw [abs_div, abs_of_pos (by positivity : 0 < T ^ 2)]
      _ ≤ (1 + 1 / 4) + 1 / 16 := by linarith only [hL4, hL16]
      _ = 21 / 16 := by norm_num
  have hrem_exp : |R_exp * Y (s + ds) (z + dz)| ≤ (16 * M * K_exp) / T ^ 3 := by
    rw [abs_mul]
    have hK0 : 0 ≤ K_exp := by positivity
    calc |R_exp| * |Y (s + ds) (z + dz)| ≤ (K_exp / T ^ 3) * (7 * M) :=
          mul_le_mul hR_exp_bd hY_del_bd (abs_nonneg _) (by positivity)
      _ ≤ (K_exp / T ^ 3) * (16 * M) := by gcongr; linarith only [hMpos]
      _ = (16 * M * K_exp) / T ^ 3 := by ring
  have hrem_Y : |(1 + L / T - L / T ^ 2) * R_Y| ≤ (16 * M * (1 + |L|) ^ 3) / T ^ 3 := by
    rw [abs_mul]
    have h1L3 : 1 ≤ (1 + |L|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg L])
    calc |1 + L / T - L / T ^ 2| * |R_Y| ≤ (21 / 16) * (11 * M / T ^ 3) :=
          mul_le_mul h1L_bd hR_Y_bd (abs_nonneg _) (by positivity)
      _ = ((231 / 16) * M) / T ^ 3 := by ring
      _ ≤ (16 * M) / T ^ 3 := by gcongr; norm_num
      _ = (16 * M * 1) / T ^ 3 := by ring
      _ ≤ (16 * M * (1 + |L|) ^ 3) / T ^ 3 := by gcongr
  have hpoly_part := residual_poly_part_bound (L := L) hT1 hMpos hY_bd hYs_bd hYss_bd hYz_bd
  have hfactor : |multiscaleFactor r s z *
      (((dsdT * L - dzdT * (L ^ 2 / 2)) * Y s z + dsdT * Ys s z + dzdT * Yz s z) + Y s z) -
      multiscaleFactor r s z * (Real.exp x * Y (s + ds) (z + dz))| =
      multiscaleFactor r s z * |((dsdT * L - dzdT * (L ^ 2 / 2)) * Y s z +
        dsdT * Ys s z + dzdT * Yz s z) + Y s z - Real.exp x * Y (s + ds) (z + dz)| := by
    rw [← mul_sub, abs_mul, abs_of_pos hfac_pos]
  rw [← mul_add, hfactor]
  refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
  rw [hcancel_alg]
  set pA := ((L * a₂ - L ^ 2 / 2) / T ^ 3 * Y s z +
      (a₂ + L * a₂ + L) / T ^ 3 * Ys s z +
      (1 + L) / T ^ 3 * Yz s z +
      (2 * a₂ - L) / (2 * T ^ 3) * Yss s z) +
    (-(L * a₂) / T ^ 4 * Ys s z - L / T ^ 4 * Yz s z -
      (a₂ ^ 2 - 2 * L * a₂ - L) / (2 * T ^ 4) * Yss s z) +
    (-(L * a₂ ^ 2 + 2 * L * a₂) / (2 * T ^ 5) * Yss s z +
      L * a₂ ^ 2 / (2 * T ^ 6) * Yss s z)
  set pB := R_exp * Y (s + ds) (z + dz)
  set pC := (1 + L / T - L / T ^ 2) * R_Y
  have htri3 : |pA - (pB + pC)| ≤ |pA| + |pB| + |pC| := by
    have h1 := abs_sub pA (pB + pC)
    have h2 := abs_add_le pB pC
    linarith only [h1, h2]
  calc |pA - (pB + pC)| ≤ |pA| + |pB| + |pC| := htri3
    _ ≤ (64 * M * P ^ 3) / T ^ 3 + (16 * M * K_exp) / T ^ 3 +
          (16 * M * (1 + |L|) ^ 3) / T ^ 3 :=
          add_le_add (add_le_add hpoly_part hrem_exp) hrem_Y
    _ = (64 * M * P ^ 3 + 16 * M * K_exp + 16 * M * (1 + |L|) ^ 3) / T ^ 3 := by ring

/-- When `r = 1`, `multiscaleFactor 1 s z = 1`, so `multiscaleApprox 1 T Y` has a uniform
absolute `O(T⁻³)` DDE residual on every diffusive slab `0 ≤ t ≤ Z * T³`. -/
theorem multiscaleApprox_residual_bound_r_one {Z : ℝ} (hZ : 0 ≤ Z)
    {Y Ys Yss Yz : ℝ → ℝ → ℝ} (hsol : PeriodicDiffusionSol Z Y Ys Yss Yz) :
    ∃ T₀ > 0, ∃ C ≥ 0, ∀ {T t : ℝ}, T₀ ≤ T → t ∈ Icc 0 (Z * T ^ 3) →
      |deriv (multiscaleApprox 1 T Y) t + multiscaleApprox 1 T Y t -
        multiscaleApprox 1 T Y (t - T)| ≤ C / T ^ 3 := by
  obtain ⟨T₀, hT₀, C, hC, hbd⟩ := multiscaleApprox_residual_bound zero_lt_one hZ hsol
  refine ⟨T₀, hT₀, C, hC, fun {T t} hT ht ↦ ?_⟩
  have h := hbd hT ht
  simpa only [multiscaleFactor_one, one_mul] using h

end Papers.arxiv_2308_12172
