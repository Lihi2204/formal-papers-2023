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

public import Papers.arxiv_2306_17594.TimeWindowFT

import PaperLib.Analysis.RadonTransform.BesselZero
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# Bessel Decay Bounds and Main-Lobe Integral for the `sinh` Time Window

Supporting analytic estimates for the repaired exponential error bound of `φ_sinh` in Section 4 of
Melanie Kircheis, Daniel Potts, and Manfred Tasche, *On numerical realizations of Shannon's
sampling theorem* (`arXiv:2306.17594`), under standard Lean axioms.

## Main declarations

* `abs_besselJ_zero_le_div_sqrt`: Liouville decay bound `|J_0(x)| ≤ 3 / (2 √x)` for `1 ≤ x`.
* `abs_besselJ_one_le_div_sqrt`: Liouville decay bound `|J_1(x)| ≤ 3 / √x` for `1 ≤ x`.
* `continuous_sinhWindowFT`, `integrable_sinhWindowFT`: continuity and `L¹` integrability of
  `φ̂_sinh`.
* `integral_sinh_main_lobe`: exact main-lobe integral
  `∫_{-1}^1 (π / (2 √(1 - w²))) I_1(β √(1 - w²)) dw = (π / β) (cosh β - 1)`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. Liouville Decay Bounds for `J_0` and `J_1` -/

private lemma hasDerivAt_inv_two_sqrt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ 1 / (2 * Real.sqrt t)) (-(1 / (4 * y * Real.sqrt y))) y := by
  have h2s : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt y))) y :=
    (Real.hasDerivAt_sqrt hy.ne').const_mul 2
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  refine ((hasDerivAt_const y (1 : ℝ)).fun_div h2s (by positivity)).congr_deriv ?_
  field_simp [hy.ne', hne]
  rw [hsq]
  ring

private lemma hasDerivAt_inv_sqrt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.sqrt t) (-(1 / (2 * y * Real.sqrt y))) y := by
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  refine ((hasDerivAt_const y (1 : ℝ)).fun_div (Real.hasDerivAt_sqrt hy.ne') hne).congr_deriv ?_
  field_simp [hy.ne', hne]
  rw [hsq]
  ring

/-- Liouville energy-method decay bound `|J_0(x)| ≤ 3 / (2 √x)` for all `1 ≤ x`. -/
theorem abs_besselJ_zero_le_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    |Real.besselJ 0 x| ≤ 3 / (2 * Real.sqrt x) := by
  let u0 : ℝ → ℝ := fun t ↦ Real.sqrt t * Real.besselJ 0 t
  let v0 : ℝ → ℝ := fun t ↦
    (1 / (2 * Real.sqrt t)) * Real.besselJ 0 t - Real.sqrt t * Real.besselJ 1 t
  have hdu0 : ∀ y : ℝ, 0 < y → HasDerivAt u0 (v0 y) y := fun y hy ↦ by
    refine ((Real.hasDerivAt_sqrt hy.ne').fun_mul
      (Real.hasDerivAt_besselJ_zero y)).congr_deriv ?_
    dsimp only [v0]; ring
  have hdv0 : ∀ y : ℝ, 0 < y → HasDerivAt v0 (-(1 + 1 / (4 * y ^ 2)) * u0 y) y := by
    intro y hy
    let v0' : ℝ → ℝ := fun t ↦
      (1 / (2 * Real.sqrt t)) * Real.besselJ 0 t - (1 / Real.sqrt t) * (t * Real.besselJ 1 t)
    have h1 := (hasDerivAt_inv_two_sqrt hy).fun_mul (Real.hasDerivAt_besselJ_zero y)
    have h2 := (hasDerivAt_inv_sqrt hy).fun_mul (Real.hasDerivAt_mul_besselJ_one y)
    have hev : v0' =ᶠ[𝓝 y] v0 := by
      filter_upwards [eventually_gt_nhds hy] with t ht
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      dsimp only [v0', v0]; field_simp [hne]; rw [hsq]
    refine ((h1.fun_sub h2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    dsimp only [u0]; field_simp [hy.ne', hne]; rw [hsq]; ring
  let E0 : ℝ → ℝ := fun t ↦ (1 + 1 / (4 * t ^ 2)) * u0 t ^ 2 + v0 t ^ 2
  have hdE0 : ∀ y : ℝ, 0 < y → HasDerivAt E0 (-(1 / (2 * y ^ 3)) * u0 y ^ 2) y := by
    intro y hy
    have hp : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * y) y :=
      ((hasDerivAt_pow 2 y).const_mul 4).congr_deriv (by norm_num; ring)
    have hcoeff : HasDerivAt (fun t : ℝ ↦ 1 + 1 / (4 * t ^ 2)) (-(1 / (2 * y ^ 3))) y := by
      refine ((hasDerivAt_const y (1 : ℝ)).fun_add
        ((hasDerivAt_const y (1 : ℝ)).fun_div hp (by positivity))).congr_deriv ?_
      field_simp [hy.ne']; ring
    refine ((hcoeff.fun_mul ((hdu0 y hy).fun_pow 2)).fun_add
      ((hdv0 y hy).fun_pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hE0_anti : AntitoneOn E0 (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun y hy ↦ (hdE0 y (lt_of_lt_of_le zero_lt_one hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hdE0 y (lt_of_lt_of_le zero_lt_one
        (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (interior_subset hy)
        rw [(hdE0 y hy_pos).deriv]
        have hnn : 0 ≤ (1 / (2 * y ^ 3)) * u0 y ^ 2 := by positivity
        linarith)
  have hJ0_1 : |Real.besselJ 0 1| ≤ 1 := by simpa using Real.abs_besselJ_natCast_le_one 0 1
  have hJ1_1 : |Real.besselJ 1 1| ≤ 1 / 2 := by
    have h := Real.abs_besselJ_le_div_Gamma (ν := 1) (x := 1) (by norm_num) zero_lt_one
    have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    rwa [hG2, Real.rpow_one, div_one] at h
  have hv0_1 : |v0 1| ≤ 1 := by
    dsimp only [v0]; norm_num [Real.sqrt_one]
    calc |1 / 2 * Real.besselJ 0 1 - Real.besselJ 1 1|
        ≤ |1 / 2 * Real.besselJ 0 1| + |Real.besselJ 1 1| := abs_sub _ _
      _ = 1 / 2 * |Real.besselJ 0 1| + |Real.besselJ 1 1| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ 1 / 2 * 1 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  have hE0_1 : E0 1 ≤ 9 / 4 := by
    dsimp only [E0, u0]; norm_num [Real.sqrt_one]
    have h1 : Real.besselJ 0 1 ^ 2 ≤ 1 := by
      nlinarith [sq_abs (Real.besselJ 0 1), abs_nonneg (Real.besselJ 0 1)]
    have h2 : v0 1 ^ 2 ≤ 1 := by nlinarith [sq_abs (v0 1), abs_nonneg (v0 1)]
    linarith
  have hE0_x : u0 x ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have h1 : u0 x ^ 2 ≤ E0 x := by
      dsimp only [E0]
      have hpos : 0 ≤ 1 / (4 * x ^ 2) * u0 x ^ 2 + v0 x ^ 2 := by positivity
      linarith
    have h2 : E0 x ≤ E0 1 := hE0_anti le_rfl hx hx
    linarith
  have habs_u0 : |u0 x| ≤ 3 / 2 := abs_le.mpr (abs_le_of_sq_le_sq' hE0_x (by norm_num))
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hx)
  dsimp only [u0] at habs_u0
  rw [abs_mul, abs_of_pos hsqx] at habs_u0
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith

/-- Liouville energy-method decay bound `|J_1(x)| ≤ 3 / √x` for all `1 ≤ x`. -/
theorem abs_besselJ_one_le_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    |Real.besselJ 1 x| ≤ 3 / Real.sqrt x := by
  let u1 : ℝ → ℝ := fun t ↦ Real.sqrt t * Real.besselJ 1 t
  let v1 : ℝ → ℝ := fun t ↦
    Real.sqrt t * Real.besselJ 0 t - (1 / (2 * Real.sqrt t)) * Real.besselJ 1 t
  have hdu1 : ∀ y : ℝ, 0 < y → HasDerivAt u1 (v1 y) y := by
    intro y hy
    let u1' : ℝ → ℝ := fun t ↦ (1 / Real.sqrt t) * (t * Real.besselJ 1 t)
    have hev : u1' =ᶠ[𝓝 y] u1 := by
      filter_upwards [eventually_gt_nhds hy] with t ht
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      dsimp only [u1', u1]; field_simp [hne]; rw [hsq]
    refine (((hasDerivAt_inv_sqrt hy).fun_mul
      (Real.hasDerivAt_mul_besselJ_one y)).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    dsimp only [v1]; field_simp [hy.ne', hne]; rw [hsq]; ring
  have hdv1 : ∀ y : ℝ, 0 < y → HasDerivAt v1 (-(1 - 3 / (4 * y ^ 2)) * u1 y) y := by
    intro y hy
    have hd_inv2y : HasDerivAt (fun t : ℝ ↦ 1 / (2 * t * Real.sqrt t))
        (-(3 / (4 * y ^ 2 * Real.sqrt y))) y := by
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.sqrt t) (3 * Real.sqrt y) y := by
        have hp := ((hasDerivAt_id y).const_mul 2).fun_mul (Real.hasDerivAt_sqrt hy.ne')
        refine hp.congr_deriv ?_
        have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
        have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
        simp only [id_eq]; field_simp [hne]; rw [hsq]; ring
      have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
      have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
      refine ((hasDerivAt_const y (1 : ℝ)).fun_div hden (by positivity)).congr_deriv ?_
      field_simp [hy.ne', hne]; norm_num
    let v1' : ℝ → ℝ := fun t ↦
      Real.sqrt t * Real.besselJ 0 t - (1 / (2 * t * Real.sqrt t)) * (t * Real.besselJ 1 t)
    have h1 := (Real.hasDerivAt_sqrt hy.ne').fun_mul (Real.hasDerivAt_besselJ_zero y)
    have h2 := hd_inv2y.fun_mul (Real.hasDerivAt_mul_besselJ_one y)
    have hev : v1' =ᶠ[𝓝 y] v1 := by
      filter_upwards [eventually_gt_nhds hy] with t ht
      dsimp only [v1', v1]; field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']
    refine ((h1.fun_sub h2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    dsimp only [u1]; field_simp [hy.ne', hne]; rw [hsq]; ring
  let denom : ℝ → ℝ := fun t ↦ 1 - 3 / (4 * t ^ 2)
  have hdenom_pos : ∀ y : ℝ, 1 ≤ y → 0 < denom y := fun y hy ↦ by
    dsimp only [denom]
    have h4y : 4 ≤ 4 * y ^ 2 := by nlinarith
    have hdiv : 3 / (4 * y ^ 2) ≤ 3 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4y
    linarith
  let E1 : ℝ → ℝ := fun t ↦ u1 t ^ 2 + v1 t ^ 2 / denom t
  have hdE1 : ∀ y : ℝ, 1 ≤ y →
      HasDerivAt E1 (-((3 / (2 * y ^ 3)) * v1 y ^ 2 / denom y ^ 2)) y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
    have hd_den : HasDerivAt denom (3 / (2 * y ^ 3)) y := by
      have hp : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * y) y :=
        ((hasDerivAt_pow 2 y).const_mul 4).congr_deriv (by norm_num; ring)
      have h3 := (hasDerivAt_const y (3 : ℝ)).fun_div hp (by positivity)
      refine ((hasDerivAt_const y (1 : ℝ)).fun_sub h3).congr_deriv ?_
      field_simp [hy_pos.ne']; ring
    have hdiv := ((hdv1 y hy_pos).fun_pow 2).fun_div hd_den (hdenom_pos y hy).ne'
    refine (((hdu1 y hy_pos).fun_pow 2).fun_add hdiv).congr_deriv ?_
    have h4y3 : 4 * y ^ 2 - 3 ≠ 0 := by nlinarith
    dsimp only [denom]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [h4y3, hy_pos.ne']; ring
  have hE1_anti : AntitoneOn E1 (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun y hy ↦ (hdE1 y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hdE1 y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        have hy1 : 1 ≤ y := interior_subset hy
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
        have hden_pos : 0 < denom y := hdenom_pos y hy1
        rw [(hdE1 y hy1).deriv]
        exact neg_nonpos.mpr (by positivity))
  have hJ0_1 : |Real.besselJ 0 1| ≤ 1 := by simpa using Real.abs_besselJ_natCast_le_one 0 1
  have hJ1_1 : |Real.besselJ 1 1| ≤ 1 / 2 := by
    have h := Real.abs_besselJ_le_div_Gamma (ν := 1) (x := 1) (by norm_num) zero_lt_one
    have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    rwa [hG2, Real.rpow_one, div_one] at h
  have hv1_1 : |v1 1| ≤ 5 / 4 := by
    dsimp only [v1]; norm_num [Real.sqrt_one]
    calc |Real.besselJ 0 1 - 1 / 2 * Real.besselJ 1 1|
        ≤ |Real.besselJ 0 1| + |1 / 2 * Real.besselJ 1 1| := abs_sub _ _
      _ = |Real.besselJ 0 1| + 1 / 2 * |Real.besselJ 1 1| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ 1 + 1 / 2 * (1 / 2) := by linarith
      _ = 5 / 4 := by norm_num
  have hE1_1 : E1 1 ≤ 9 := by
    dsimp only [E1, u1, denom]; norm_num [Real.sqrt_one]
    have h1 : Real.besselJ 1 1 ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs (Real.besselJ 1 1), abs_nonneg (Real.besselJ 1 1)]
    have h2 : v1 1 ^ 2 ≤ 25 / 16 := by nlinarith [sq_abs (v1 1), abs_nonneg (v1 1)]
    linarith
  have hE1_x : u1 x ^ 2 ≤ (3 : ℝ) ^ 2 := by
    have h1 : u1 x ^ 2 ≤ E1 x := by
      dsimp only [E1]
      have hpos : 0 ≤ v1 x ^ 2 / denom x := div_nonneg (sq_nonneg _) (hdenom_pos x hx).le
      linarith
    have h2 : E1 x ≤ E1 1 := hE1_anti le_rfl hx hx
    linarith
  have habs_u1 : |u1 x| ≤ 3 := abs_le.mpr (abs_le_of_sq_le_sq' hE1_x (by norm_num))
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hx)
  dsimp only [u1] at habs_u1
  rw [abs_mul, abs_of_pos hsqx] at habs_u1
  rw [le_div_iff₀ hsqx, mul_comm]
  exact habs_u1

/-! ### 2. Continuity and Integrability of `φ̂_sinh` -/

/-- Continuity of the Fourier transform `φ̂_sinh(v) = ∫ s, φ_sinh(s) cos(2 π v s) ds`. -/
theorem continuous_sinhWindowFT {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ}
    (hm : 2 ≤ m) :
    Continuous (fun v : ℝ ↦ ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * v * s)) := by
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR : 0 < (m : ℝ) / L := div_pos hm_pos hL
  have heq : (fun v : ℝ ↦ ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * v * s)) =
      fun v : ℝ ↦ Real.sqrt (2 * Real.pi) *
        (MeasureTheory.bochnerFourier
          (fun s : ℝ ↦ (Real.sinhWindow (windowBeta N L m) ((m : ℝ) / L) s : ℂ))
          (2 * Real.pi * v)).re :=
    funext (sinhWindowFT_eq_re_bochnerFourier hN hNL hm)
  rw [heq]
  exact continuous_const.mul (Complex.continuous_re.comp
    ((MeasureTheory.continuous_bochnerFourier_sinhWindow (windowBeta N L m) hR).comp
      (continuous_const.mul continuous_id)))

private lemma integrable_sinhWindowFT_tail {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ}
    (hm : 2 ≤ m) :
    Integrable
      (fun v : ℝ ↦ ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * v * s)) volume := by
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := windowBeta N L m
  have hβ : 0 < β := by
    dsimp only [β]; rw [windowBeta_apply]; have : 0 < L - N := sub_pos.mpr hNL; positivity
  let φHat : ℝ → ℝ := fun v ↦ ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * v * s)
  have hcont : Continuous φHat := continuous_sinhWindowFT hN hNL hm
  have heven : ∀ v : ℝ, φHat (-v) = φHat v := fun v ↦ by
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only; rw [show 2 * Real.pi * (-v) * s = -(2 * Real.pi * v * s) by ring, Real.cos_neg]
  let c : ℝ := 2 * Real.pi * (m : ℝ) / (β * L)
  have hc_pos : 0 < c := by positivity
  let R₀ : ℝ := max (2 / c) (2 / (β * c))
  have hR₀_pos : 0 < R₀ := lt_max_of_lt_left (by positivity)
  have hsinhβ_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  let C : ℝ := (2 * (m : ℝ) / (L * Real.sinh β)) *
    ((Real.pi / 2) * (12 / (Real.sqrt β * Real.sqrt c * c)))
  have htail : ∀ v : ℝ, R₀ ≤ v → |φHat v| ≤ C * v ^ (-(3 / 2 : ℝ)) := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le hR₀_pos hv
    set w : ℝ := c * v
    have hw_ge2 : 2 ≤ w := by
      have hv1 := le_trans (le_max_left _ _) hv
      have := mul_le_mul_of_nonneg_left hv1 hc_pos.le
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
    have hbw_ge2 : 2 ≤ β * w := by
      have hv2 := le_trans (le_max_right _ _) hv
      have := mul_le_mul_of_nonneg_left hv2 (mul_pos hβ hc_pos).le
      rw [mul_div_cancel₀ _ (mul_pos hβ hc_pos).ne'] at this
      nlinarith
    have hw_gt1 : 1 < |w| := by rw [abs_of_pos (by linarith)]; linarith
    have hft := sinhWindow_fourierTransform hN hNL hm v
    dsimp only at hft
    change φHat v = (2 * (m : ℝ) / (L * Real.sinh β)) *
      (if |w| < 1 then Real.pi / (2 * Real.sqrt (1 - w ^ 2)) *
          Real.besselI 1 (β * Real.sqrt (1 - w ^ 2))
        else if |w| = 1 then Real.pi * β / 4
        else Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
          Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))) at hft
    rw [hft, ite_eq_right_iff.mpr (fun h ↦ absurd hw_gt1 (not_lt.mpr h.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd (h ▸ hw_gt1) (lt_irrefl 1))]
    have hw2_sub : (w / 2) ^ 2 ≤ w ^ 2 - 1 := by nlinarith
    have hsq_ge : w / 2 ≤ Real.sqrt (w ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ w / 2)]
      exact Real.sqrt_le_sqrt hw2_sub
    have hsq_pos : 0 < Real.sqrt (w ^ 2 - 1) := lt_of_lt_of_le (by linarith) hsq_ge
    have hz_ge1 : 1 ≤ β * Real.sqrt (w ^ 2 - 1) := by
      have := mul_le_mul_of_nonneg_left hsq_ge hβ.le
      linarith
    have hJ1 := abs_besselJ_one_le_div_sqrt hz_ge1
    have hinv_r : 1 / Real.sqrt (w ^ 2 - 1) ≤ 2 / w := by
      rw [div_le_div_iff₀ hsq_pos (by linarith), one_mul]
      linarith
    have hinv_sqz :
        1 / Real.sqrt (β * Real.sqrt (w ^ 2 - 1)) ≤ 2 / (Real.sqrt β * Real.sqrt w) := by
      have hlow : Real.sqrt β * Real.sqrt w / 2 ≤ Real.sqrt (β * Real.sqrt (w ^ 2 - 1)) := by
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
        have h1 : Real.sqrt (β * w / 2) ≤ Real.sqrt (β * Real.sqrt (w ^ 2 - 1)) :=
          Real.sqrt_le_sqrt (by nlinarith [hβ])
        have h2 :
            Real.sqrt β * Real.sqrt w / 2 ≤ Real.sqrt β * Real.sqrt w / Real.sqrt 2 :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr zero_lt_two) hsqrt2
        have h3 : Real.sqrt β * Real.sqrt w / Real.sqrt 2 = Real.sqrt (β * w / 2) := by
          rw [Real.sqrt_div (mul_nonneg hβ.le (by linarith)), Real.sqrt_mul hβ.le]
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hr_nn : 0 ≤ 1 / Real.sqrt (w ^ 2 - 1) := by positivity
    have hprod_le :
        (Real.pi / 2) * (1 / Real.sqrt (w ^ 2 - 1)) *
            |Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))| ≤
          (Real.pi / 2) * (12 / (Real.sqrt β * Real.sqrt c * c)) * v ^ (-(3 / 2 : ℝ)) := by
      have hJ1' :
          |Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))| ≤ 6 / (Real.sqrt β * Real.sqrt w) := by
        calc |Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))|
            ≤ 3 * (1 / Real.sqrt (β * Real.sqrt (w ^ 2 - 1))) :=
              hJ1.trans_eq (div_eq_mul_one_div _ _)
          _ ≤ 3 * (2 / (Real.sqrt β * Real.sqrt w)) := by gcongr
          _ = 6 / (Real.sqrt β * Real.sqrt w) := by ring
      have hstep :
          (Real.pi / 2) * (1 / Real.sqrt (w ^ 2 - 1)) *
              |Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))| ≤
            (Real.pi / 2) * (2 / w) * (6 / (Real.sqrt β * Real.sqrt w)) := by
        gcongr
      have hrew :
          (Real.pi / 2) * (2 / w) * (6 / (Real.sqrt β * Real.sqrt w)) =
            (Real.pi / 2) * (12 / (Real.sqrt β * Real.sqrt c * c)) * v ^ (-(3 / 2 : ℝ)) := by
        have hsq_b : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
        have hsq_c : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        have hsq_v : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
        have hvp : v ^ (-(3 / 2 : ℝ)) = 1 / (v * Real.sqrt v) := by
          rw [Real.rpow_neg hv_pos.le, Real.sqrt_eq_rpow,
            show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hv_pos, Real.rpow_one,
            ← one_div]
        rw [hvp]
        dsimp only [w]
        rw [Real.sqrt_mul hc_pos.le v]
        field_simp [hsq_b, hsq_c, hsq_v, hc_pos.ne', hv_pos.ne']
        ring
      linarith
    have hpref_nn : 0 ≤ 2 * (m : ℝ) / (L * Real.sinh β) := by positivity
    rw [abs_mul, abs_of_nonneg hpref_nn, abs_mul,
      abs_of_pos (div_pos Real.pi_pos (by positivity))]
    calc (2 * (m : ℝ) / (L * Real.sinh β)) *
          (Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
            |Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))|)
        = (2 * (m : ℝ) / (L * Real.sinh β)) *
            ((Real.pi / 2) * (1 / Real.sqrt (w ^ 2 - 1)) *
              |Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))|) := by ring
      _ ≤ (2 * (m : ℝ) / (L * Real.sinh β)) *
            ((Real.pi / 2) * (12 / (Real.sqrt β * Real.sqrt c * c)) * v ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_le hpref_nn
      _ = C * v ^ (-(3 / 2 : ℝ)) := by dsimp only [C]; ring
  have h_right : IntegrableOn φHat (Ioi R₀) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt
        (by norm_num : -(3 / 2 : ℝ) < -1) hR₀_pos).const_mul C).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs]
    exact htail v (le_of_lt hv)
  have h_left : IntegrableOn φHat (Iic (-R₀)) volume := by
    have hcomp : Integrable (fun v : ℝ ↦ (Ioi R₀).indicator φHat (-v)) volume :=
      (h_right.integrable_indicator measurableSet_Ioi).comp_neg
    have hind_eq : (fun v : ℝ ↦ (Ioi R₀).indicator φHat (-v)) = (Iio (-R₀)).indicator φHat := by
      ext v
      simp only [Set.indicator_apply, mem_Ioi, mem_Iio]
      by_cases hv : v < -R₀
      · have hv' : R₀ < -v := by linarith
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hv' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hv h, heven v]
      · have hv' : ¬(R₀ < -v) := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv',
          ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    rw [hind_eq, integrable_indicator_iff measurableSet_Iio] at hcomp
    rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact hcomp
  have h_mid : IntegrableOn φHat (Icc (-R₀) R₀) volume := hcont.integrableOn_Icc
  have huniv : Iic (-R₀) ∪ (Icc (-R₀) R₀ ∪ Ioi R₀) = univ := by
    ext v; simp only [mem_union, mem_Iic, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases le_or_gt v (-R₀) with h1 | h2
    · exact Or.inl h1
    · rcases le_or_gt v R₀ with h3 | h4
      · exact Or.inr (Or.inl ⟨h2.le, h3⟩)
      · exact Or.inr (Or.inr h4)
  rw [← integrableOn_univ, ← huniv]
  exact h_left.union (h_mid.union h_right)

/-- Integrability of `φ̂_sinh` on `ℝ` for `0 < N < L` and `2 ≤ m`. -/
theorem integrable_sinhWindowFT {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ}
    (hm : 2 ≤ m) :
    Integrable
      (fun v : ℝ ↦ ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * v * s)) volume := by
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR : 0 < (m : ℝ) / L := div_pos hm_pos hL
  by_cases hβ1 : 1 ≤ windowBeta N L m
  · have heq : (fun v : ℝ ↦ ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * v * s)) =
        fun v : ℝ ↦ Real.sqrt (2 * Real.pi) *
          (MeasureTheory.bochnerFourier
            (fun s : ℝ ↦ (Real.sinhWindow (windowBeta N L m) ((m : ℝ) / L) s : ℂ))
            (2 * Real.pi * v)).re :=
      funext (sinhWindowFT_eq_re_bochnerFourier hN hNL hm)
    rw [heq]
    have hboch := (MeasureTheory.integrable_bochnerFourier_sinhWindow hβ1 hR).comp_mul_left'
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact hboch.re.const_mul (Real.sqrt (2 * Real.pi))
  · exact integrable_sinhWindowFT_tail hN hNL hm

/-! ### 3. Main-Lobe Integral Identity for `φ̂_sinh` -/

private lemma integral_sin_subst_even {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioo (-1) 1))
    {M : ℝ} (hg_bound : ∀ w ∈ Ioo (-1) 1, |g w| ≤ M)
    {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_eq : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), g (Real.sin θ) * Real.cos θ = h θ)
    (hh_even : ∀ θ : ℝ, h (-θ) = h θ) :
    (∫ w in (-1 : ℝ)..1, g w) = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
  have himg : Real.sin '' Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
      (max (-(Real.pi / 2)) (Real.pi / 2)) = Ioo (-1) 1 := by
    rw [min_eq_left (by linarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])]
    ext s; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
      have hsq : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      exact abs_lt.mp (by rw [← sq_lt_one_iff_abs_lt_one]; exact hsq)
    · intro hs
      exact ⟨Real.arcsin s, ⟨Real.neg_pi_div_two_lt_arcsin.mpr hs.1,
        Real.arcsin_lt_pi_div_two.mpr hs.2⟩, Real.sin_arcsin hs.1.le hs.2.le⟩
  have hcont_g : ContinuousOn g
      (Real.sin '' Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
        (max (-(Real.pi / 2)) (Real.pi / 2))) := by
    rwa [himg]
  have hint_g : IntegrableOn g (Real.sin '' uIcc (-(Real.pi / 2)) (Real.pi / 2)) volume := by
    have himg_icc : Real.sin '' uIcc (-(Real.pi / 2)) (Real.pi / 2) = Icc (-1) 1 := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      ext s; constructor
      · rintro ⟨θ, _, rfl⟩; exact ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
      · intro hs
        have hiv := intermediate_value_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)
          (by linarith [Real.pi_pos]) Real.continuous_sin.continuousOn
        rw [Real.sin_neg, Real.sin_pi_div_two] at hiv
        exact hiv hs
    rw [himg_icc, IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      (hg_cont.aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.norm_eq_abs]
    exact hg_bound w hw
  have hsing : volume ({-(Real.pi / 2), Real.pi / 2} : Set ℝ) = 0 := by
    rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
  have hae : ∀ᵐ θ ∂volume, θ ≠ -(Real.pi / 2) ∧ θ ≠ Real.pi / 2 := by
    rw [ae_iff]; refine measure_mono_null (fun θ hθ ↦ ?_) hsing
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hθ
    simpa using hθ
  have hcomp_int : IntegrableOn ((g ∘ Real.sin) * Real.cos)
      (uIcc (-(Real.pi / 2)) (Real.pi / 2)) volume := by
    refine hh_cont.continuousOn.integrableOn_uIcc.congr ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIcc] with θ ⟨h1, h2⟩ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    dsimp only [Function.comp_apply, Pi.mul_apply]
    exact (hh_eq θ ⟨lt_of_le_of_ne hθ.1 h1.symm, lt_of_le_of_ne hθ.2 h2⟩).symm
  have hsubst := intervalIntegral.integral_comp_mul_deriv'''
    (a := -(Real.pi / 2)) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos) (g := g)
    Real.continuous_sin.continuousOn
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt)
    hcont_g hint_g hcomp_int
  rw [Real.sin_neg, Real.sin_pi_div_two] at hsubst
  have heq_θ : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (g ∘ Real.sin) θ * Real.cos θ) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), h θ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with θ ⟨_, h2⟩ hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    dsimp only [Function.comp_apply]
    exact hh_eq θ ⟨hθ.1, lt_of_le_of_ne hθ.2 h2⟩
  have hsplit : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), h θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) (-(Real.pi / 2)) 0)
      (hh_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))).symm
    have hneg := intervalIntegral.integral_comp_neg h (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [neg_zero] at hneg
    have hcongr : ∫ x in (0 : ℝ)..(Real.pi / 2), h (-x) = ∫ x in (0 : ℝ)..(Real.pi / 2), h x :=
      intervalIntegral.integral_congr fun x _ ↦ hh_even x
    rw [hcongr] at hneg
    linarith
  rw [← hsubst, heq_θ, hsplit]

private lemma integral_cos_pow_odd (j : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j + 1) =
      ((2 : ℝ) ^ (2 * j) * (j.factorial : ℝ) ^ 2) / ((2 * j + 1).factorial : ℝ) := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero, zero_add, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      one_pow, mul_one, Nat.factorial_one, div_one]
    rw [integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  | succ k ih =>
    have hstep :
        ((2 * k + 3 : ℝ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (k + 1) + 1) =
          ((2 * k + 2 : ℝ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k + 1) := by
      let u : ℝ → ℝ := fun θ ↦ Real.cos θ ^ (2 * k + 2)
      let v : ℝ → ℝ := Real.sin
      let u' : ℝ → ℝ := fun θ ↦ -((2 * k + 2 : ℝ) * Real.cos θ ^ (2 * k + 1) * Real.sin θ)
      let v' : ℝ → ℝ := Real.cos
      have hu : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt u (u' θ) θ := by
        intro θ _
        have h1 := (Real.hasDerivAt_cos θ).pow (2 * k + 2)
        refine h1.congr_deriv ?_
        dsimp only [u', Nat.add_sub_cancel]; push_cast; ring
      have hv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt v (v' θ) θ :=
        fun θ _ ↦ Real.hasDerivAt_sin θ
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        ((by continuity : Continuous u').intervalIntegrable _ _)
        (Real.continuous_cos.intervalIntegrable _ _)
      have hbdy : u (Real.pi / 2) * v (Real.pi / 2) - u 0 * v 0 = 0 := by
        dsimp only [u, v]; simp
      rw [hbdy] at hibp
      have hlhs : (∫ θ in (0 : ℝ)..(Real.pi / 2), u θ * v' θ) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (k + 1) + 1) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp only [u, v']; ring
      have hrhs : (∫ θ in (0 : ℝ)..(Real.pi / 2), u' θ * v θ) =
          -((2 * k + 2 : ℝ)) *
            ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k + 1)) -
              (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (k + 1) + 1))) := by
        have hrew : (fun θ : ℝ ↦ u' θ * v θ) = fun θ : ℝ ↦
            -((2 * k + 2 : ℝ)) *
              (Real.cos θ ^ (2 * k + 1) - Real.cos θ ^ (2 * (k + 1) + 1)) := by
          ext θ; dsimp only [u', v]
          have hsc : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq θ]
          calc -((2 * k + 2 : ℝ) * Real.cos θ ^ (2 * k + 1) * Real.sin θ) * Real.sin θ
              = -((2 * k + 2 : ℝ)) * (Real.cos θ ^ (2 * k + 1) * (Real.sin θ * Real.sin θ)) := by
                ring
            _ = -((2 * k + 2 : ℝ)) * (Real.cos θ ^ (2 * k + 1) * (1 - Real.cos θ ^ 2)) := by
                rw [hsc]
            _ = -((2 * k + 2 : ℝ)) *
                  (Real.cos θ ^ (2 * k + 1) - Real.cos θ ^ (2 * (k + 1) + 1)) := by
                rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
        rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          ((by continuity :
            Continuous fun x : ℝ ↦ Real.cos x ^ (2 * k + 1)).intervalIntegrable _ _)
          ((by continuity :
            Continuous fun x : ℝ ↦ Real.cos x ^ (2 * (k + 1) + 1)).intervalIntegrable _ _)]
      rw [hlhs, hrhs] at hibp
      linarith
    have hden : ((2 * k + 3 : ℝ)) ≠ 0 := by positivity
    have heq : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (k + 1) + 1)) =
        ((2 * k + 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k + 1)) /
          (2 * k + 3 : ℝ) := by
      rw [eq_div_iff hden, mul_comm]; exact hstep
    rw [heq, ih]
    have hf1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℝ)) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((2 * (k + 1) + 1).factorial : ℝ) =
        ((2 * k + 3 : ℝ)) * ((2 * k + 2 : ℝ)) * ((2 * k + 1).factorial : ℝ) := by
      have : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    field_simp

private lemma hasSum_cosh_sub_one (β : ℝ) :
    HasSum (fun j : ℕ ↦ β ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ)) (Real.cosh β - 1) := by
  have hexp_pos : HasSum (fun n : ℕ ↦ β ^ n / (n.factorial : ℝ)) (Real.exp β) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp β
  have hexp_neg : HasSum (fun n : ℕ ↦ (-β) ^ n / (n.factorial : ℝ)) (Real.exp (-β)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-β)
  have havg : HasSum (fun n : ℕ ↦ (β ^ n + (-β) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh β) := by
    rw [Real.cosh_eq]
    refine ((hexp_pos.add hexp_neg).div_const 2).congr_fun fun n ↦ ?_
    ring
  have hodd : HasSum (fun k : ℕ ↦
      (β ^ (2 * k + 1) + (-β) ^ (2 * k + 1)) / (2 * ((2 * k + 1).factorial : ℝ))) 0 := by
    refine hasSum_zero.congr_fun fun k ↦ ?_
    rw [Odd.neg_pow ⟨k, rfl⟩]
    ring
  have heven_summ : Summable (fun k : ℕ ↦
      (β ^ (2 * k) + (-β) ^ (2 * k)) / (2 * ((2 * k).factorial : ℝ))) :=
    havg.summable.comp_injective (fun a b h ↦ by omega)
  have huniq := havg.unique (heven_summ.hasSum.even_add_odd hodd)
  rw [add_zero] at huniq
  have hcosh : HasSum (fun k : ℕ ↦ β ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh β) := by
    rw [huniq]
    refine heven_summ.hasSum.congr_fun fun k ↦ ?_
    rw [pow_mul, pow_mul, neg_sq]
    ring
  have hshift := (hasSum_nat_add_iff' 1).mpr hcosh
  rw [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
  refine hshift.congr_fun fun j ↦ ?_
  rw [add_comm j 1]

/-- Exact main-lobe integral
`∫_{-1}^1 (π / (2 √(1 - w²))) I_1(β √(1 - w²)) dw = (π / β) (cosh β - 1)` for `0 < β`. -/
theorem integral_sinh_main_lobe {β : ℝ} (hβ : 0 < β) :
    (∫ w in (-1 : ℝ)..1,
        Real.pi / (2 * Real.sqrt (1 - w ^ 2)) * Real.besselI 1 (β * Real.sqrt (1 - w ^ 2))) =
      (Real.pi / β) * (Real.cosh β - 1) := by
  have heq := integral_sin_subst_even
    (g := fun w ↦
      Real.pi / (2 * Real.sqrt (1 - w ^ 2)) * Real.besselI 1 (β * Real.sqrt (1 - w ^ 2)))
    (M := (Real.pi * β / 4) * Real.exp ((β / 2) ^ 2))
    (by
      have hI1 : Continuous (Real.besselI 1) := by
        simpa [Nat.cast_one] using Real.continuous_besselI_natCast 1
      refine ContinuousOn.mul ?_ (hI1.comp (by fun_prop)).continuousOn
      refine ContinuousOn.div continuousOn_const
        ((continuous_const.mul
          (by fun_prop : Continuous fun w : ℝ ↦ Real.sqrt (1 - w ^ 2))).continuousOn)
        fun w hw ↦ ?_
      exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2])).ne')
    (fun w hw ↦ by
      have hw1 : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
      set r : ℝ := Real.sqrt (1 - w ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hw1
      have hr_le1 : r ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one]; nlinarith [sq_nonneg w]
      have hs := Real.hasSum_besselI_natCast 1 (β * r)
      simp only [Nat.cast_one] at hs
      have hexp : HasSum (fun j : ℕ ↦ ((β * r / 2) * ((β / 2) ^ 2) ^ j / (j.factorial : ℝ)))
          ((β * r / 2) * Real.exp ((β / 2) ^ 2)) := by
        have h1 : HasSum (fun j : ℕ ↦ ((β / 2) ^ 2) ^ j / (j.factorial : ℝ))
            (Real.exp ((β / 2) ^ 2)) := by
          simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((β / 2) ^ 2)
        refine (h1.mul_left (β * r / 2)).congr_fun fun j ↦ ?_
        ring
      have hI1_nn : 0 ≤ Real.besselI 1 (β * r) := by
        rw [← hs.tsum_eq]
        exact tsum_nonneg fun j ↦ by positivity
      have hI1_le : Real.besselI 1 (β * r) ≤ (β * r / 2) * Real.exp ((β / 2) ^ 2) := by
        refine hasSum_le (fun j ↦ ?_) hs hexp
        have hf1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
        have hpow :
            (β * r / 2) ^ (2 * j + 1) = (β * r / 2) * ((β / 2) ^ 2) ^ j * (r ^ 2) ^ j := by
          rw [pow_add, pow_one, pow_mul, show (β * r / 2) ^ 2 = (β / 2) ^ 2 * r ^ 2 by ring,
            mul_pow]
          ring
        have hr2_le : (r ^ 2) ^ j ≤ 1 := pow_le_one₀ (sq_nonneg r) (by nlinarith)
        rw [hpow]
        calc (β * r / 2) * ((β / 2) ^ 2) ^ j * (r ^ 2) ^ j /
              ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
            ≤ (β * r / 2) * ((β / 2) ^ 2) ^ j * 1 / ((j.factorial : ℝ) * 1) := by
              gcongr
          _ = (β * r / 2) * ((β / 2) ^ 2) ^ j / (j.factorial : ℝ) := by ring
      rw [abs_of_nonneg (mul_nonneg (by positivity) hI1_nn)]
      calc Real.pi / (2 * r) * Real.besselI 1 (β * r)
          ≤ Real.pi / (2 * r) * ((β * r / 2) * Real.exp ((β / 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left hI1_le (by positivity)
        _ = (Real.pi * β / 4) * Real.exp ((β / 2) ^ 2) := by
            field_simp [hr_pos.ne']; ring)
    (h := fun θ ↦ (Real.pi / 2) * Real.besselI 1 (β * Real.cos θ))
    (by
      have hI1 : Continuous (Real.besselI 1) := by
        simpa [Nat.cast_one] using Real.continuous_besselI_natCast 1
      exact continuous_const.mul (hI1.comp (continuous_const.mul Real.continuous_cos)))
    (fun θ hθ ↦ by
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
      have hsc : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
        rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          Real.sqrt_sq hcos_pos.le]
      rw [hsc]; field_simp [hcos_pos.ne'])
    (fun θ ↦ by rw [Real.cos_neg])
  rw [heq, intervalIntegral.integral_const_mul]
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let F : ℕ → ℝ → ℝ := fun j θ ↦
    ((β / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) *
      Real.cos θ ^ (2 * j + 1)
  have hdom_sum : Summable (fun j : ℕ ↦
      (β / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) := by
    simpa [Nat.cast_one] using (Real.hasSum_besselI_natCast 1 β).summable
  have hdom : HasSum (fun j : ℕ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), F j θ)
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.besselI 1 (β * Real.cos θ)) := by
    simp_rw [intervalIntegral.integral_of_le hpi2]
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun j _ ↦ (β / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))
      (fun j ↦ (by continuity : Continuous (F j)).aestronglyMeasurable)
      (fun j ↦ .of_forall fun θ ↦ ?_)
      (.of_forall fun _ ↦ hdom_sum)
      (integrableOn_const (by simp [Real.volume_Ioc]))
      (.of_forall fun θ ↦ ?_)
    · dsimp only [F]
      have hcoeff_nn :
          0 ≤ (β / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by
        positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff_nn, abs_pow]
      exact mul_le_of_le_one_right hcoeff_nn
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
    · have hs := Real.hasSum_besselI_natCast 1 (β * Real.cos θ)
      simp only [Nat.cast_one] at hs
      refine hs.congr_fun fun j ↦ ?_
      dsimp only [F]
      rw [show β * Real.cos θ / 2 = (β / 2) * Real.cos θ by ring, mul_pow]
      ring
  have hcosh := (hasSum_cosh_sub_one β).div_const β
  have hint_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.besselI 1 (β * Real.cos θ) =
      (Real.cosh β - 1) / β := by
    refine hdom.unique (hcosh.congr_fun fun j ↦ ?_)
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_cos_pow_odd j]
    have hpow : β ^ (2 * (j + 1)) = β * β ^ (2 * j + 1) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ]; ring
    have hfac2 : ((2 * (j + 1)).factorial : ℝ) =
        2 * ((j + 1 : ℝ)) * ((2 * j + 1).factorial : ℝ) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfac1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℝ)) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hpow, hfac2, hfac1, div_pow, show (2 : ℝ) ^ (2 * j + 1) = 2 * (2 : ℝ) ^ (2 * j) by
      rw [pow_succ]; ring]
    field_simp [hβ.ne']
  rw [hint_eq]
  ring

end Papers.arxiv_2306_17594

end
