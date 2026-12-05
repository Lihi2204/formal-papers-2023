module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01356.Quadtree

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Geometric Properties of the Hyperbolic Quadtree

This module proves the four properties of the hyperbolic quadtree `Q(P)` stated in the main
theorem of Section 3.1 of `main.tex` (`arXiv:2305.01356`,
`main.tex:314-498`), together with a formalization-note counterexample and sharp repairs for the
root child-count bound.

## Main results

* `child_diam_ratio_bounds`: Theorem Part 1 (`main.tex:317`), `0.42 < diam(C') / diam(C) < 0.561`.
* `quadtreeCell_diam_le_two_mul_pow`: upper bound `diam(C) ≤ 2 · 2^ℓ` for all levels `ℓ ∈ ℤ`.
* `cell_fatness`: Theorem Part 2 (`main.tex:318`), every quadtree cell contains an open hyperbolic
  ball of diameter `≥ (1 / (10 * √d)) * (2 * diam(C))`.
* `cell_numChildren_bound`, `root_numChildren_sharp_bound`, `root_numChildren_uniform_repair`,
  `root_numChildren_fixed_dim`, and `root_numChildren_uniform_bound_counterexample`: Theorem Part 3
  (`main.tex:319`), including the counterexample showing that no `d`-independent constant `K`
  satisfies `max(2^d, d^{K · d · diam(P)})` when `diam(P) ≪ 1` and `rootLevel ≥ 2`, plus both the
  uniform repair `max(2^d, d^{6 · d · max 1 (diam P)})` and the fixed-`d` bound.
* `same_level_nonneg_isometric`, `same_level_neg_width_ratio`: Theorem Part 4 (`main.tex:320`).
-/

public section

open Metric Set
open scoped BigOperators

noncomputable section

namespace Papers.arxiv_2305_01356

/-! ### Elementary `arsinh` and `exp` bounds (`main.tex:325-400`) -/

section NumericalHelpers

private lemma arsinh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ x := by
  have h : x ≤ Real.sinh x := by
    have hmono : MonotoneOn (fun t ↦ Real.sinh t - t) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sinh.sub continuous_id).continuousOn
      · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
          (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        rw [hd.deriv]
        linarith [Real.one_le_cosh t]
    have hle := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
    simp only [Real.sinh_zero, sub_zero, sub_nonneg] at hle
    exact hle
  have := Real.arsinh_strictMono.monotone h
  rwa [Real.arsinh_sinh] at this

private lemma sub_cube_div_six_le_arsinh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - x ^ 3 / 6 ≤ Real.arsinh x := by
  have hmono : MonotoneOn (fun t ↦ Real.arsinh t - (t - t ^ 3 / 6)) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (Real.continuous_arsinh.sub
        (continuous_id.sub ((continuous_id.pow 3).div_const 6))).continuousOn
    · exact (Real.differentiable_arsinh.sub
        (differentiable_id.sub ((differentiable_id.pow 3).div_const 6))).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2.le
      have hderiv : HasDerivAt (fun s ↦ Real.arsinh s - (s - s ^ 3 / 6))
          ((√(1 + t ^ 2))⁻¹ - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_arsinh t
        have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
          have hsub := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
          have hval : (1 : ℝ) - (3 : ℕ) * t ^ (3 - 1) / 6 = 1 - t ^ 2 / 2 := by
            norm_num; ring
          rw [hval] at hsub
          exact hsub
        exact h1.sub h2
      rw [hderiv.deriv]
      have hsqrt_pos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [sub_nonneg, inv_eq_one_div, le_div_iff₀ hsqrt_pos]
      have hnn : 0 ≤ 1 - t ^ 2 / 2 := by nlinarith
      have hsq : ((1 - t ^ 2 / 2) * √(1 + t ^ 2)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hfac : 1 - (1 - t ^ 2 / 2) ^ 2 * (1 + t ^ 2) = t ^ 4 * (3 - t ^ 2) / 4 := by ring
        have hpos : 0 ≤ t ^ 4 * (3 - t ^ 2) / 4 := by
          have : 0 ≤ 3 - t ^ 2 := by nlinarith
          positivity
        linarith
      nlinarith
  have := hmono (by simp : (0 : ℝ) ∈ Icc 0 1) ⟨hx0, hx1⟩ hx0
  simp at this
  linarith

private lemma log_two_mul_lt_arsinh {x : ℝ} (hx : 0 < x) :
    Real.log (2 * x) < Real.arsinh x := by
  rw [Real.arsinh]
  apply Real.log_lt_log (by positivity)
  have : x < √(1 + x ^ 2) := by
    rw [Real.lt_sqrt hx.le]; nlinarith
  linarith

private lemma arsinh_lt_log_four_mul {x : ℝ} (hx : 1 ≤ x) :
    Real.arsinh x < Real.log (4 * x) := by
  rw [Real.arsinh]
  apply Real.log_lt_log (by positivity)
  have : √(1 + x ^ 2) < 3 * x := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

private lemma arsinh_le_log_four_mul_of_half {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.arsinh x ≤ Real.log (4 * x) := by
  rw [Real.arsinh]
  apply Real.log_le_log (by positivity)
  have : √(1 + x ^ 2) ≤ 3 * x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

-- Rational `exp` bracket via `Real.exp_bound` on `|y| ≤ 1` with `n = 6`
private lemma exp_bounds_small {y : ℝ} (hy : |y| ≤ 1) :
    (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) - |y| ^ 6 * 7 / 4320 ≤ Real.exp y ∧
    Real.exp y ≤ (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) +
      |y| ^ 6 * 7 / 4320 := by
  have hb := Real.exp_bound hy (n := 6) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have herr : |y| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * (6 : ℕ)) : ℝ) =
      |y| ^ 6 * 7 / 4320 := by
    norm_num [Nat.factorial]
    ring
  rw [hsum, herr] at hb
  have h := abs_le.mp hb
  exact ⟨by linarith, by linarith⟩

private lemma arsinh_half_bounds :
    (0.4811 : ℝ) < Real.arsinh (1 / 2) ∧ Real.arsinh (1 / 2) < (0.4813 : ℝ) := by
  constructor
  · rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have h1 := (exp_bounds_small (y := 0.4811) (by norm_num)).2
    have h2 := (exp_bounds_small (y := -0.4811) (by norm_num)).1
    norm_num at h1 h2; linarith
  · rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have h1 := (exp_bounds_small (y := 0.4813) (by norm_num)).1
    have h2 := (exp_bounds_small (y := -0.4813) (by norm_num)).2
    norm_num at h1 h2; linarith

private lemma arsinh_one_bounds :
    (0.8813 : ℝ) < Real.arsinh 1 ∧ Real.arsinh 1 < (0.8815 : ℝ) := by
  -- Use `exp (2 * t) = (exp t)^2` so `|t| < 0.45` and `|t|^6 * 7 / 4320 < 1.4e-5`
  constructor
  · rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have hp := (exp_bounds_small (y := 0.44065) (by norm_num)).2
    have hm := (exp_bounds_small (y := -0.44065) (by norm_num)).1
    norm_num at hp hm
    have he1 : Real.exp (0.8813 : ℝ) = (Real.exp 0.44065) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he2 : Real.exp (-0.8813 : ℝ) = (Real.exp (-0.44065)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2p : (Real.exp 0.44065) ^ 2 < (1.55374 : ℝ) ^ 2 := by gcongr; linarith
    have h2m : (0.64359 : ℝ) ^ 2 < (Real.exp (-0.44065)) ^ 2 := by gcongr; linarith
    rw [he1, he2]; norm_num at h2p h2m; linarith
  · rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have hp := (exp_bounds_small (y := 0.44075) (by norm_num)).1
    have hm := (exp_bounds_small (y := -0.44075) (by norm_num)).2
    norm_num at hp hm
    have he1 : Real.exp (0.8815 : ℝ) = (Real.exp 0.44075) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he2 : Real.exp (-0.8815 : ℝ) = (Real.exp (-0.44075)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2p : (1.55384 : ℝ) ^ 2 < (Real.exp 0.44075) ^ 2 := by gcongr; linarith
    have h2m : (Real.exp (-0.44075)) ^ 2 < (0.64360 : ℝ) ^ 2 := by gcongr; linarith
    rw [he1, he2]; norm_num at h2p h2m; linarith

private lemma arsinh_four_bounds :
    (2.0946 : ℝ) < Real.arsinh 4 ∧ Real.arsinh 4 < (2.0948 : ℝ) := by
  -- Use `exp (6 * t) = (exp t)^6` with `|t| < 0.35`, where `|t|^6 * 7 / 4320 < 3e-6`
  constructor
  · rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have hp := (exp_bounds_small (y := 0.3491) (by norm_num)).2
    have hm := (exp_bounds_small (y := -0.3491) (by norm_num)).1
    norm_num at hp hm
    have he1 : Real.exp (2.0946 : ℝ) = (Real.exp 0.3491) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he2 : Real.exp (-2.0946 : ℝ) = (Real.exp (-0.3491)) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h6p : (Real.exp 0.3491) ^ 6 < (1.4178 : ℝ) ^ 6 := by gcongr; linarith
    have h6m : (0.7053 : ℝ) ^ 6 < (Real.exp (-0.3491)) ^ 6 := by gcongr; linarith
    rw [he1, he2]; norm_num at h6p h6m; linarith
  · rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have hp := (exp_bounds_small (y := 2.0948 / 6) (by norm_num)).1
    have hm := (exp_bounds_small (y := -(2.0948 / 6)) (by norm_num)).2
    norm_num at hp hm
    have he1 : Real.exp (2.0948 : ℝ) = (Real.exp (2.0948 / 6)) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he2 : Real.exp (-2.0948 : ℝ) = (Real.exp (-(2.0948 / 6))) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h6p : (1.41783 : ℝ) ^ 6 < (Real.exp (2.0948 / 6)) ^ 6 := by gcongr; linarith
    have h6m : (Real.exp (-(2.0948 / 6))) ^ 6 < (0.70535 : ℝ) ^ 6 := by gcongr; linarith
    rw [he1, he2]; norm_num at h6p h6m; linarith

private lemma arsinh_sixty_four_bounds :
    (4.851 : ℝ) < Real.arsinh 64 ∧ Real.arsinh 64 < (4.853 : ℝ) := by
  have hln2_lo := Real.log_two_gt_d9
  have hln2_hi := Real.log_two_lt_d9
  constructor
  · have h1 := log_two_mul_lt_arsinh (x := (64 : ℝ)) (by norm_num)
    have h128 : Real.log (2 * (64 : ℝ)) = 7 * Real.log 2 := by
      rw [show (2 : ℝ) * 64 = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h128] at h1
    linarith
  · rw [Real.arsinh]
    have hsq : √(1 + (64 : ℝ) ^ 2) < 64.008 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlt : Real.log (64 + √(1 + (64 : ℝ) ^ 2)) < Real.log (128.01 : ℝ) :=
      Real.log_lt_log (by positivity) (by linarith)
    have h2 : Real.log (128.01 : ℝ) = 7 * Real.log 2 + Real.log (128.01 / 128) := by
      have h128 : (128.01 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * (128.01 / 128) := by norm_num
      rw [h128, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have h3 : Real.log (128.01 / 128) ≤ 128.01 / 128 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith

private lemma two_rpow_one_eighth_lt : (2 : ℝ) ^ (1 / 8 : ℝ) < (1.091 : ℝ) := by
  have h : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 < (1.091 : ℝ) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpos : 0 ≤ (2 : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (by norm_num) _
  by_contra hge
  push Not at hge
  have : (1.091 : ℝ) ^ 8 ≤ ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) hge 8
  linarith

private lemma neg_level_rad_le {ℓ : ℤ} (hneg : ℓ ≤ -1) {α : ℝ}
    (hα_pos : 0 < α) (hα1 : α ≤ 1) :
    let u : ℝ := (2 : ℝ) ^ ℓ
    (1 / 2 : ℝ) * √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u) ≤ 0.28 := by
  intro u
  have hu_pos : 0 < u := zpow_pos (by norm_num) ℓ
  have h2u_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ u := Real.one_le_rpow (by norm_num) hu_pos.le
  rcases eq_or_lt_of_le hneg with rfl | hneg2
  · have hu_eq : u = 1 / 2 := by norm_num [u]
    have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) = √2 := (Real.sqrt_eq_rpow 2).symm
    have hlo : (1.414 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hhi : √2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hu_eq, hsqrt2]
    have hαsq : α ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hα_pos.le hα1 2
    have hsub : (√2 - 1) ^ 2 ≤ (0.415 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at hsub
    have hnum : α ^ 2 * (1 / 2 : ℝ) ^ 2 + (√2 - 1) ^ 2 ≤ 0.422225 := by linarith
    have hq : (α ^ 2 * (1 / 2 : ℝ) ^ 2 + (√2 - 1) ^ 2) / √2 ≤ (0.56 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    have hsq : √((α ^ 2 * (1 / 2 : ℝ) ^ 2 + (√2 - 1) ^ 2) / √2) ≤ 0.56 :=
      (Real.sqrt_le_left (by norm_num)).mpr hq
    linarith
  · have hu_le4 : u ≤ 1 / 4 := by
      calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have h2u_le : (2 : ℝ) ^ u ≤ (1.19 : ℝ) := by
      have h1 : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_le4
      have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (1.19 : ℝ) := by
        by_contra hgt; push Not at hgt
        have h4 : (1.19 : ℝ) ^ 4 < ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
        have hrhs : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hrhs] at h4
        norm_num at h4
      exact h1.trans h2
    have hαsq : α ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hα_pos.le hα1 2
    have husq : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le4 2
    have h1 : α ^ 2 * u ^ 2 ≤ 1 ^ 2 * (1 / 4 : ℝ) ^ 2 :=
      mul_le_mul hαsq husq (sq_nonneg u) (by norm_num)
    have h2 : ((2 : ℝ) ^ u - 1) ^ 2 ≤ (0.19 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at h1 h2
    have hnum : α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2 ≤ 0.25 := by linarith
    have hq : (α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u ≤ (0.56 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    have hsq : √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u) ≤ 0.56 :=
      (Real.sqrt_le_left (by norm_num)).mpr hq
    linarith

private lemma child_diam_ratio_neg {ℓ : ℤ} (hneg : ℓ ≤ -1) {α α' : ℝ}
    (hα_half : 1 / 2 < α) (hα1 : α ≤ 1) (hα'_half : 1 / 2 < α')
    (hα'_le : α' ≤ α) (hα'_ge : α * (2 : ℝ) ^ (-((2 : ℝ) ^ ℓ / 2)) ≤ α') :
    let u : ℝ := (2 : ℝ) ^ ℓ
    let x : ℝ := (1 / 2 : ℝ) * √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u)
    let y : ℝ :=
      (1 / 2 : ℝ) * √((α' ^ 2 * (u / 2) ^ 2 + ((2 : ℝ) ^ (u / 2) - 1) ^ 2) / (2 : ℝ) ^ (u / 2))
    (0.42 : ℝ) < Real.arsinh y / Real.arsinh x ∧
    Real.arsinh y / Real.arsinh x < (0.561 : ℝ) := by
  intro u x y
  have hu_pos : 0 < u := zpow_pos (by norm_num) ℓ
  have hu_le : u ≤ 1 / 2 := by
    calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hneg
      _ = 1 / 2 := by norm_num
  set s : ℝ := (2 : ℝ) ^ (u / 2)
  have hs_gt1 : 1 < s := Real.one_lt_rpow (by norm_num) (by linarith)
  have hs_sq : s ^ 2 = (2 : ℝ) ^ u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have h2u_sub : (2 : ℝ) ^ u - 1 = (s - 1) * (s + 1) := by rw [← hs_sq]; ring
  set Nx : ℝ := α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2
  set Ny : ℝ := α' ^ 2 * (u / 2) ^ 2 + (s - 1) ^ 2
  have hx_eq : x = (1 / 2 : ℝ) * √(Nx / (2 : ℝ) ^ u) := rfl
  have hy_eq : y = (1 / 2 : ℝ) * √(Ny / s) := rfl
  have hx_pos : 0 < x := by
    rw [hx_eq]
    apply mul_pos (by norm_num)
    apply Real.sqrt_pos.mpr
    apply div_pos _ (Real.rpow_pos_of_pos (by norm_num) _)
    have : 0 < α ^ 2 * u ^ 2 := mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hu_pos)
    dsimp only [Nx]; linarith [sq_nonneg ((2 : ℝ) ^ u - 1)]
  have hy_pos : 0 < y := by
    rw [hy_eq]
    apply mul_pos (by norm_num)
    apply Real.sqrt_pos.mpr
    apply div_pos _ (by linarith)
    have : 0 < α' ^ 2 * (u / 2) ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))
    dsimp only [Ny]; linarith [sq_nonneg (s - 1)]
  have hNy_le : Ny ≤ Nx / 4 := by
    have hαsq : α' ^ 2 ≤ α ^ 2 := by nlinarith
    have h1 : α' ^ 2 * (u / 2) ^ 2 ≤ α ^ 2 * u ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right hαsq (sq_nonneg (u / 2))
      linarith [show α ^ 2 * (u / 2) ^ 2 = α ^ 2 * u ^ 2 / 4 by ring]
    have h2 : (s - 1) ^ 2 ≤ ((2 : ℝ) ^ u - 1) ^ 2 / 4 := by
      rw [h2u_sub, mul_pow]
      have h4s : (4 : ℝ) ≤ (s + 1) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left h4s (sq_nonneg (s - 1))
      linarith
    dsimp only [Ny, Nx]; linarith
  have hNy_ge : Nx / (4 * s ^ 2) ≤ Ny := by
    have h1 : α ^ 2 * u ^ 2 / (4 * s ^ 2) ≤ α' ^ 2 * (u / 2) ^ 2 := by
      have hpow : (2 : ℝ) ^ (-(u / 2)) = s⁻¹ := Real.rpow_neg (by norm_num) (u / 2)
      have hα'_ge' : α * s⁻¹ ≤ α' := by simpa [u, hpow] using hα'_ge
      have hsq : α ^ 2 / s ^ 2 ≤ α' ^ 2 := by
        have hnn : 0 ≤ α * s⁻¹ := mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))
        have := mul_self_le_mul_self hnn hα'_ge'
        have heq : α * s⁻¹ * (α * s⁻¹) = α ^ 2 / s ^ 2 := by field_simp [hs_gt1.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (u / 2))
      linarith [show α ^ 2 / s ^ 2 * (u / 2) ^ 2 = α ^ 2 * u ^ 2 / (4 * s ^ 2) by ring]
    have h2 : ((2 : ℝ) ^ u - 1) ^ 2 / (4 * s ^ 2) ≤ (s - 1) ^ 2 := by
      rw [h2u_sub, mul_pow, div_le_iff₀ (by positivity)]
      have hle2s : (s + 1) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hle2s (sq_nonneg (s - 1))
      linarith
    dsimp only [Ny, Nx]
    have hsplit : (α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (4 * s ^ 2) =
        α ^ 2 * u ^ 2 / (4 * s ^ 2) + ((2 : ℝ) ^ u - 1) ^ 2 / (4 * s ^ 2) := by ring
    linarith
  have hsq_s_pos : 0 < √s := Real.sqrt_pos.mpr (by linarith)
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy_le_x : y ≤ (1 / 2 : ℝ) * √s * x := by
    rw [hx_eq, hy_eq]
    have h1 : Ny / s ≤ (s / 4) * (Nx / (2 : ℝ) ^ u) := by
      rw [← hs_sq]
      rw [show s / 4 * (Nx / s ^ 2) = (Nx / 4) / s by field_simp [hs_gt1.ne']]
      exact div_le_div_of_nonneg_right hNy_le (by linarith)
    have h2 := Real.sqrt_le_sqrt h1
    have hsq_s4 : √(s / 4) = √s / 2 := by rw [Real.sqrt_div (by linarith), hsq4]
    rw [Real.sqrt_mul (by positivity), hsq_s4] at h2
    linarith
  have hy_ge_x : (1 / 2 : ℝ) * (√s)⁻¹ * x ≤ y := by
    rw [hx_eq, hy_eq]
    have h1 : (1 / (4 * s)) * (Nx / (2 : ℝ) ^ u) ≤ Ny / s := by
      rw [← hs_sq]
      rw [show 1 / (4 * s) * (Nx / s ^ 2) = (Nx / (4 * s ^ 2)) / s by field_simp [hs_gt1.ne']]
      exact div_le_div_of_nonneg_right hNy_ge (by linarith)
    have h2 := Real.sqrt_le_sqrt h1
    have hsq_inv : √(1 / (4 * s)) = 1 / (2 * √s) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsq4]
    rw [Real.sqrt_mul (by positivity), hsq_inv] at h2
    linarith [show (1 / 2 : ℝ) * (1 / (2 * √s) * √(Nx / (2 : ℝ) ^ u)) =
      1 / 2 * (√s)⁻¹ * (1 / 2 * √(Nx / (2 : ℝ) ^ u)) by field_simp [hsq_s_pos.ne']]
  have hsq_s_le : √s < 1.091 := by
    have h1 : √s = (2 : ℝ) ^ (u / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h1]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : u / 4 ≤ 1 / 8)).trans_lt two_rpow_one_eighth_lt
  have hx_le : x ≤ 0.28 := neg_level_rad_le hneg (by linarith) hα1
  have hy_le : y ≤ 0.28 := by
    have h1 : (1 / 2 : ℝ) * √s * x ≤ (1 / 2 : ℝ) * 1.091 * 0.28 := by
      have hmul1 : (1 / 2 : ℝ) * √s ≤ (1 / 2 : ℝ) * 1.091 := by linarith
      exact mul_le_mul hmul1 hx_le hx_pos.le (by norm_num)
    linarith
  have hx_arsinh_ge : 0.986 * x ≤ Real.arsinh x := by
    have h1 := sub_cube_div_six_le_arsinh hx_pos.le (by linarith)
    have hxsq : x ^ 2 ≤ (0.28 : ℝ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le 2
    have hx3 : x ^ 3 ≤ (0.28 : ℝ) ^ 2 * x := by
      have := mul_le_mul_of_nonneg_right hxsq hx_pos.le
      linarith [show x ^ 3 = x ^ 2 * x by ring]
    norm_num at hx3
    linarith
  have hy_arsinh_ge : 0.986 * y ≤ Real.arsinh y := by
    have h1 := sub_cube_div_six_le_arsinh hy_pos.le (by linarith)
    have hysq : y ^ 2 ≤ (0.28 : ℝ) ^ 2 := pow_le_pow_left₀ hy_pos.le hy_le 2
    have hy3 : y ^ 3 ≤ (0.28 : ℝ) ^ 2 * y := by
      have := mul_le_mul_of_nonneg_right hysq hy_pos.le
      linarith [show y ^ 3 = y ^ 2 * y by ring]
    norm_num at hy3
    linarith
  have hx_arsinh_le : Real.arsinh x ≤ x := arsinh_le_self hx_pos.le
  have hy_arsinh_le : Real.arsinh y ≤ y := arsinh_le_self hy_pos.le
  have harsinh_x_pos : 0 < Real.arsinh x := by linarith
  constructor
  · rw [lt_div_iff₀ harsinh_x_pos]
    have hinv : (1 / 1.091 : ℝ) < (√s)⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) hsq_s_pos]; exact hsq_s_le
    have hfac : (0.42 : ℝ) < 0.986 * (1 / 2 : ℝ) * (√s)⁻¹ := by linarith
    have hmul : 0.42 * x < 0.986 * ((1 / 2 : ℝ) * (√s)⁻¹ * x) := by
      have := mul_lt_mul_of_pos_right hfac hx_pos
      linarith [show 0.986 * (1 / 2 : ℝ) * (√s)⁻¹ * x = 0.986 * ((1 / 2 : ℝ) * (√s)⁻¹ * x) by ring]
    linarith
  · rw [div_lt_iff₀ harsinh_x_pos]
    have hfac : (1 / 2 : ℝ) * √s < 0.561 * 0.986 := by linarith
    have hmul : (1 / 2 : ℝ) * √s * x < 0.561 * (0.986 * x) := by
      have := mul_lt_mul_of_pos_right hfac hx_pos
      linarith [show 0.561 * 0.986 * x = 0.561 * (0.986 * x) by ring]
    linarith

private lemma child_diam_ratio_zero {α' : ℝ} (hα : α' = 1 ∨ α' = (2 : ℝ) ^ (-(1 / 2 : ℝ))) :
    let x : ℝ := (1 / 2 : ℝ) * √((α' ^ 2 * (1 / 4 : ℝ) + (√2 - 1) ^ 2) / √2)
    (0.42 : ℝ) < Real.arsinh x / Real.arsinh (1 / 2) ∧
    Real.arsinh x / Real.arsinh (1 / 2) < (0.561 : ℝ) := by
  intro x
  have h12 := arsinh_half_bounds
  have hden_pos : 0 < Real.arsinh (1 / 2) := by linarith
  have hs2_lo : (1.4142 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : √2 < (1.4143 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_sub_lo : (0.4142 : ℝ) ^ 2 < (√2 - 1) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hs2_sub_hi : (√2 - 1) ^ 2 < (0.4143 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  norm_num at hs2_sub_lo hs2_sub_hi
  rcases hα with rfl | hαs2
  · have hx_lo : (0.272 : ℝ) < x := by
      dsimp only [x]
      have hq : (0.544 : ℝ) ^ 2 < (1 ^ 2 * (1 / 4 : ℝ) + (√2 - 1) ^ 2) / √2 := by
        rw [lt_div_iff₀ (by linarith)]; norm_num; linarith
      have hsq := (Real.lt_sqrt (by norm_num)).mpr hq
      linarith
    have hx_hi : x < (0.27302 : ℝ) := by
      dsimp only [x]
      have hq : (1 ^ 2 * (1 / 4 : ℝ) + (√2 - 1) ^ 2) / √2 < (0.54604 : ℝ) ^ 2 := by
        rw [div_lt_iff₀ (by linarith)]; norm_num; linarith
      have hsq := (Real.sqrt_lt' (by norm_num)).mpr hq
      linarith
    have hax_lo : (0.268 : ℝ) < Real.arsinh x := by
      have h1 := sub_cube_div_six_le_arsinh (by linarith : 0 ≤ x) (by linarith : x ≤ 1)
      have hx3 : x ^ 3 < (0.28 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      norm_num at hx3; linarith
    have hax_hi : Real.arsinh x < (0.2698 : ℝ) := by
      rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_eq]
      have hp := (exp_bounds_small (y := 0.2698) (by norm_num)).1
      have hm := (exp_bounds_small (y := -0.2698) (by norm_num)).2
      norm_num at hp hm; linarith
    exact ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩
  · have hα'sq : α' ^ 2 = 1 / 2 := by
      rw [hαs2, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have hx_eq : x = (1 / 2 : ℝ) * √(((1 / 2 : ℝ) * (1 / 4 : ℝ) + (√2 - 1) ^ 2) / √2) := by
      dsimp only [x]; rw [hα'sq]
    have hx_lo : (0.228 : ℝ) < x := by
      rw [hx_eq]
      have hq : (0.456 : ℝ) ^ 2 < ((1 / 2 : ℝ) * (1 / 4 : ℝ) + (√2 - 1) ^ 2) / √2 := by
        rw [lt_div_iff₀ (by linarith)]; norm_num; linarith
      have hsq := (Real.lt_sqrt (by norm_num)).mpr hq
      linarith
    have hx_hi : x < (0.230 : ℝ) := by
      rw [hx_eq]
      have hq : ((1 / 2 : ℝ) * (1 / 4 : ℝ) + (√2 - 1) ^ 2) / √2 < (0.460 : ℝ) ^ 2 := by
        rw [div_lt_iff₀ (by linarith)]; norm_num; linarith
      have hsq := (Real.sqrt_lt' (by norm_num)).mpr hq
      linarith
    have hax_lo : (0.225 : ℝ) < Real.arsinh x := by
      have h1 := sub_cube_div_six_le_arsinh (by linarith : 0 ≤ x) (by linarith : x ≤ 1)
      have hx3 : x ^ 3 < (0.23 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      norm_num at hx3; linarith
    have hax_hi : Real.arsinh x < (0.230 : ℝ) :=
      (arsinh_le_self (by linarith)).trans_lt hx_hi
    exact ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩

end NumericalHelpers

/-! ### Main Theorem on Quadtree Properties (`main.tex:314-498`) -/

section QuadtreeProperties

variable {d : ℕ}

/-- **Theorem Part 1 (`main.tex:317`)**: If `C'` is a child cell of `C` in the hyperbolic quadtree
`Q(P)`, then `0.42 < diam(C') / diam(C) < 0.561`. -/
theorem child_diam_ratio_bounds (hd : 2 ≤ d) {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card)
    {ℓ : ℤ} {C C' : Horobox d} (hC : IsQuadtreeCell hd P hcard ℓ C)
    (hchild : IsChildCell d ℓ C C') :
    (0.42 : ℝ) < Metric.diam C'.toSet / Metric.diam C.toSet ∧
    Metric.diam C'.toSet / Metric.diam C.toSet < (0.561 : ℝ) := by
  have hC' : IsQuadtreeCell hd P hcard (ℓ - 1) C' := IsQuadtreeCell.child hC hchild
  obtain ⟨_, hC_pos, hC_neg, hratio⟩ := quadtreeCell_properties hd hcard hC
  obtain ⟨_, hC'_pos, hC'_neg, _⟩ := quadtreeCell_properties hd hcard hC'
  by_cases h4 : 4 ≤ ℓ
  · -- Case `ℓ ≥ 4`: `7/16 ≤ ratio ≤ 8/15` (`main.tex:326-341`)
    have hdiamC := (hC_pos (by omega)).2
    have hdiamC' := (hC'_pos (by omega)).2
    rw [hdiamC, hdiamC', mul_div_mul_left _ _ two_ne_zero]
    set a : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1) - 2)
    set b : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2)
    have h2l1 : (8 : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1) := by
      have : (3 : ℤ) ≤ ℓ - 1 := by omega
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (ℓ - 1) := zpow_le_zpow_right₀ (by norm_num) this
    have h2l_eq : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
      rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega
    have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by linarith)
    have hb1 : 1 ≤ b := Real.one_le_rpow (by norm_num) (by linarith)
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have harsinh_b_pos : 0 < Real.arsinh b := by
      rw [← Real.arsinh_zero]; exact Real.arsinh_strictMono hb_pos
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlog_4a : Real.log (4 * a) = (2 : ℝ) ^ (ℓ - 1) * Real.log 2 := by
      have h1 : 4 * a = (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1)) := by
        simp only [a]
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
        ring_nf
      rw [h1, Real.log_rpow (by norm_num)]
    have hlog_2b : Real.log (2 * b) = ((2 : ℝ) ^ ℓ - 1) * Real.log 2 := by
      have h1 : 2 * b = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) := by
        simp only [b]
        rw [show (2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) =
            (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) by norm_num,
          ← Real.rpow_add (by norm_num)]
        ring_nf
      rw [h1, Real.log_rpow (by norm_num)]
    have hlog_2a : Real.log (2 * a) = ((2 : ℝ) ^ (ℓ - 1) - 1) * Real.log 2 := by
      have h1 : 2 * a = (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1) - 1) := by
        simp only [a]
        rw [show (2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1) - 2) =
            (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ (ℓ - 1) - 2) by norm_num,
          ← Real.rpow_add (by norm_num)]
        ring_nf
      rw [h1, Real.log_rpow (by norm_num)]
    have hlog_4b : Real.log (4 * b) = (2 : ℝ) ^ ℓ * Real.log 2 := by
      have h1 : 4 * b = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ) := by
        simp only [b]
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
        ring_nf
      rw [h1, Real.log_rpow (by norm_num)]
    constructor
    · rw [lt_div_iff₀ harsinh_b_pos]
      have hnum := log_two_mul_lt_arsinh ha_pos
      have hden := arsinh_lt_log_four_mul hb1
      rw [hlog_2a] at hnum
      rw [hlog_4b] at hden
      nlinarith
    · rw [div_lt_iff₀ harsinh_b_pos]
      have hnum := arsinh_lt_log_four_mul ha1
      have hden := log_two_mul_lt_arsinh hb_pos
      rw [hlog_4a] at hnum
      rw [hlog_2b] at hden
      nlinarith
  · by_cases hneg : ℓ ≤ -1
    · -- Case `ℓ ≤ -1`: unified algebraic bound using `t - t^3/6 ≤ arsinh t ≤ t`
      obtain ⟨α, hα_half, hα1, hCw, hdiamC⟩ := hC_neg (by omega)
      obtain ⟨α', hα'_half, hα'1, hC'w, hdiamC'⟩ := hC'_neg (by omega)
      have hα_rel := hratio hchild (by omega)
      have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
      have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
      have h2l1_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1) := zpow_pos (by norm_num) (ℓ - 1)
      have hα_eq : C.width * √((d : ℝ) - 1) / (2 : ℝ) ^ ℓ = α := by
        rw [hCw]; field_simp [hsd.ne', h2l_pos.ne']
      have hα'_eq : C'.width * √((d : ℝ) - 1) / (2 : ℝ) ^ (ℓ - 1) = α' := by
        rw [hC'w]; field_simp [hsd.ne', h2l1_pos.ne']
      simp only [hα_eq, hα'_eq] at hα_rel
      set u : ℝ := (2 : ℝ) ^ ℓ
      have hu_pos : 0 < u := h2l_pos
      have hu_le : u ≤ 1 / 2 := by
        calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hneg
          _ = 1 / 2 := by norm_num
      have hu2 : (2 : ℝ) ^ (ℓ - 1) = u / 2 := by rw [zpow_sub₀ two_ne_zero, zpow_one]
      have h4l : (4 : ℝ) ^ ℓ = u ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
          mul_comm, zpow_mul, zpow_natCast]
      have h4l1 : (4 : ℝ) ^ (ℓ - 1) = (u / 2) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
          mul_comm, zpow_mul, zpow_natCast, hu2]
      have hα'_le : α' ≤ α := by
        rcases hα_rel with h1 | h2
        · have := (div_eq_one_iff_eq (by linarith : α ≠ 0)).mp h1; linarith
        · have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (u / 2) :=
            Real.one_le_rpow (by norm_num) (by linarith)
          have hle1 : (2 : ℝ) ^ (-(u / 2)) ≤ 1 := by
            rw [Real.rpow_neg (by norm_num)]
            exact inv_le_one_of_one_le₀ hge1
          rw [hu2] at h2
          have := (div_eq_iff (by linarith : α ≠ 0)).mp h2
          nlinarith
      have hα'_ge : α * (2 : ℝ) ^ (-(u / 2)) ≤ α' := by
        rcases hα_rel with h1 | h2
        · have heq := (div_eq_one_iff_eq (by linarith : α ≠ 0)).mp h1
          have hle1 : (2 : ℝ) ^ (-(u / 2)) ≤ 1 := by
            rw [Real.rpow_neg (by norm_num)]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by linarith))
          nlinarith
        · rw [hu2] at h2
          have := (div_eq_iff (by linarith : α ≠ 0)).mp h2
          nlinarith
      rw [hdiamC, hdiamC', mul_div_mul_left _ _ two_ne_zero, h4l, h4l1, hu2]
      exact child_diam_ratio_neg hneg hα_half hα1 hα'_half hα'_le hα'_ge
    · -- Remaining finite cases: `ℓ ∈ {0, 1, 2, 3}`
      have hcases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · -- Case `ℓ = 0` (`C` at level 0, `C'` at level `-1` with `α' ∈ {1/√2, 1}`)
        have hdiamC : Metric.diam C.toSet = 2 * Real.arsinh (1 / 2) := by
          have h := (hC_pos le_rfl).2
          rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (0 : ℤ) - 2) = 1 / 2 by norm_num] at h
          exact h
        obtain ⟨α', _, _, hC'w, hdiamC'⟩ := hC'_neg (by omega)
        have hα_rel := hratio hchild le_rfl
        have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
        have hCw := (hC_pos le_rfl).1
        have hα_eq : C.width * √((d : ℝ) - 1) / (2 : ℝ) ^ (0 : ℤ) = 1 := by
          rw [hCw]; simp [hsd.ne']
        have hα'_eq : C'.width * √((d : ℝ) - 1) / (2 : ℝ) ^ ((-1 : ℤ)) = α' := by
          rw [show (0 : ℤ) - 1 = -1 from rfl] at hC'w
          rw [hC'w]; field_simp [hsd.ne']
        simp only [show (0 : ℤ) - 1 = -1 from rfl, hα_eq, hα'_eq, div_one] at hα_rel
        have h2m1 : (2 : ℝ) ^ (-1 : ℤ) = (1 / 2 : ℝ) := by norm_num
        rw [h2m1] at hα_rel
        rw [hdiamC, hdiamC', mul_div_mul_left _ _ two_ne_zero,
          show (0 : ℤ) - 1 = -1 from rfl, h2m1, ← Real.sqrt_eq_rpow,
          show (4 : ℝ) ^ (-1 : ℤ) = (1 / 4 : ℝ) by norm_num]
        exact child_diam_ratio_zero hα_rel
      · -- Case `ℓ = 1`
        have hC_d : Metric.diam C.toSet = 2 * Real.arsinh 1 := by
          have h := (hC_pos (by omega)).2
          rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (1 : ℤ) - 2) = 1 by norm_num] at h
          exact h
        have hC'_d : Metric.diam C'.toSet = 2 * Real.arsinh (1 / 2) := by
          have h := (hC'_pos (by omega)).2
          rw [show (2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℤ) - 1) - 2) = 1 / 2 by norm_num] at h
          exact h
        rw [hC_d, hC'_d, mul_div_mul_left _ _ two_ne_zero]
        have h12 := arsinh_half_bounds
        have h1 := arsinh_one_bounds
        have hden : 0 < Real.arsinh 1 := by linarith
        exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_iff₀ hden).mpr (by linarith)⟩
      · -- Case `ℓ = 2`
        have hC_d : Metric.diam C.toSet = 2 * Real.arsinh 4 := by
          have h := (hC_pos (by omega)).2
          rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℤ) - 2) = 4 by norm_num] at h
          exact h
        have hC'_d : Metric.diam C'.toSet = 2 * Real.arsinh 1 := by
          have h := (hC'_pos (by omega)).2
          rw [show (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℤ) - 1) - 2) = 1 by norm_num] at h
          exact h
        rw [hC_d, hC'_d, mul_div_mul_left _ _ two_ne_zero]
        have h1 := arsinh_one_bounds
        have h4 := arsinh_four_bounds
        have hden : 0 < Real.arsinh 4 := by linarith
        exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_iff₀ hden).mpr (by linarith)⟩
      · -- Case `ℓ = 3`
        have hC_d : Metric.diam C.toSet = 2 * Real.arsinh 64 := by
          have h := (hC_pos (by omega)).2
          rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (3 : ℤ) - 2) = 64 by norm_num] at h
          exact h
        have hC'_d : Metric.diam C'.toSet = 2 * Real.arsinh 4 := by
          have h := (hC'_pos (by omega)).2
          rw [show (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℤ) - 1) - 2) = 4 by norm_num] at h
          exact h
        rw [hC_d, hC'_d, mul_div_mul_left _ _ two_ne_zero]
        have h4 := arsinh_four_bounds
        have h64 := arsinh_sixty_four_bounds
        have hden : 0 < Real.arsinh 64 := by linarith
        exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_iff₀ hden).mpr (by linarith)⟩

/-- Upper bound `diam(C) ≤ 2 * 2^ℓ` for every cell of level `ℓ ∈ ℤ` (`main.tex:434-443`). -/
theorem quadtreeCell_diam_le_two_mul_pow (hd : 2 ≤ d) {P : Finset (HypSpace d)}
    (hcard : 2 ≤ P.card) {ℓ : ℤ} {C : Horobox d} (hC : IsQuadtreeCell hd P hcard ℓ C) :
    Metric.diam C.toSet ≤ 2 * (2 : ℝ) ^ ℓ := by
  obtain ⟨_, hpos, hneg, _⟩ := quadtreeCell_properties hd hcard hC
  by_cases hℓ : 0 ≤ ℓ
  · rw [(hpos hℓ).2]
    have hu : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_zpow₀ (by norm_num) hℓ
    have hx : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h1 := arsinh_le_log_four_mul_of_half hx
    have h4x : 4 * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      ring_nf
    rw [h4x, Real.log_rpow (by norm_num)] at h1
    have hln2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  · obtain ⟨α, _, hα1, _, hdiam⟩ := hneg (by omega)
    rw [hdiam]
    set u : ℝ := (2 : ℝ) ^ ℓ
    have hu_pos : 0 < u := zpow_pos (by norm_num) ℓ
    have hu_le : u ≤ 1 / 2 := by
      calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have h4l : (4 : ℝ) ^ ℓ = u ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
        mul_comm, zpow_mul, zpow_natCast]
    rw [h4l]
    have h2u_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ u := Real.one_le_rpow (by norm_num) hu_pos.le
    have h2u_sub : (2 : ℝ) ^ u - 1 ≤ u := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hln2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
      have ht_nonneg : 0 ≤ Real.log 2 * u :=
        mul_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hu_pos.le
      have ht_le1 : Real.log 2 * u ≤ 1 := by nlinarith
      have hexp := Real.exp_bound (x := Real.log 2 * u) (by rwa [abs_of_nonneg ht_nonneg])
        (n := 2) (by norm_num)
      have hsum : ∑ m ∈ Finset.range 2, (Real.log 2 * u) ^ m / (m.factorial : ℝ) =
          1 + Real.log 2 * u := by
        simp [Finset.sum_range_succ, Nat.factorial]
      have herr : |Real.log 2 * u| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ)) : ℝ) =
          (Real.log 2 * u) ^ 2 * (3 / 4) := by
        rw [abs_of_nonneg ht_nonneg]; norm_num [Nat.factorial]
      rw [hsum, herr] at hexp
      have hup := (abs_le.mp hexp).2
      nlinarith
    have hrad : √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u) ≤ 2 * u := by
      rw [Real.sqrt_le_left (by linarith)]
      have hnum : α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2 ≤ 2 * u ^ 2 := by
        have h1 : α ^ 2 ≤ 1 := by nlinarith
        have h2 : ((2 : ℝ) ^ u - 1) ^ 2 ≤ u ^ 2 := by nlinarith
        nlinarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have harsinh := arsinh_le_self (by positivity :
      0 ≤ (1 / 2 : ℝ) * √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u))
    linarith

/-- **Theorem Part 2 (`main.tex:318, 421-465`)**: Every hyperbolic quadtree cell `C` is
`Ω(1 / √d)`-fat: it contains an open hyperbolic ball `B ⊆ C.toSet` whose hyperbolic diameter is at
least `(1 / (10 * √d)) * (2 * diam C)` (and hence at least `(1 / (5 * √d)) * diam C`), where
`2 * diam C` upper-bounds the circumscribed-ball diameter. -/
theorem cell_fatness (hd : 2 ≤ d) {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card)
    {ℓ : ℤ} {C : Horobox d} (hC : IsQuadtreeCell hd P hcard ℓ C) :
    ∃ (m : HypSpace d) (r : ℝ),
      0 < r ∧ Metric.ball m r ⊆ C.toSet ∧
      (1 / (10 * √(d : ℝ))) * (2 * Metric.diam C.toSet) ≤ Metric.diam (Metric.ball m r) := by
  obtain ⟨hh, hpos, hneg, _⟩ := quadtreeCell_properties hd hcard hC
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd1 : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsd_le : √((d : ℝ) - 1) ≤ √(d : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < C.height := by rw [hh]; exact zpow_pos (by norm_num) ℓ
  have hw_pos : 0 < C.width := by
    by_cases hℓ : 0 ≤ ℓ
    · rw [(hpos hℓ).1]; exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hsd1
    · obtain ⟨α, hα, _, hw, _⟩ := hneg (by omega)
      rw [hw]; exact div_pos (mul_pos (by linarith) (zpow_pos (by norm_num) ℓ)) hsd1
  obtain ⟨m, hr_pos, hsub, _, hdiamB⟩ := C.exists_inscribed_ball hw_pos hh_pos
  refine ⟨m, _, hr_pos, hsub, ?_⟩
  rw [hdiamB]
  have hdiamC := quadtreeCell_diam_le_two_mul_pow hd hcard hC
  have hln2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  suffices hgoal : (2 / (5 * √(d : ℝ))) * (2 : ℝ) ^ ℓ ≤
      min (C.height * Real.log 2) (Real.log (C.width + 1)) by
    have h1 : (1 / (10 * √(d : ℝ))) * (2 * Metric.diam C.toSet) ≤
        (2 / (5 * √(d : ℝ))) * (2 : ℝ) ^ ℓ := by
      have : (1 / (10 * √(d : ℝ))) * (2 * (2 * (2 : ℝ) ^ ℓ)) =
          (2 / (5 * √(d : ℝ))) * (2 : ℝ) ^ ℓ := by ring
      nlinarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 10 * √(d : ℝ))]
    exact h1.trans hgoal
  apply le_min
  · rw [hh]
    have hsd_ge1 : (1 : ℝ) ≤ √(d : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
    have hfac : 2 / (5 * √(d : ℝ)) ≤ Real.log 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [mul_comm ((2 : ℝ) ^ ℓ)]
    exact mul_le_mul_of_nonneg_right hfac (zpow_pos (by norm_num : (0 : ℝ) < 2) ℓ).le
  · have hlog_ge_of_le1 : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w / 2 ≤ Real.log (w + 1) := by
      intro w hw0 hw1
      have h1 : Real.exp (w / 2) ≤ w + 1 := by
        have hb := Real.exp_bound (x := w / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
          (n := 2) (by norm_num)
        have hsum : ∑ m ∈ Finset.range 2, (w / 2) ^ m / (m.factorial : ℝ) = 1 + w / 2 := by
          simp [Finset.sum_range_succ, Nat.factorial]
        have herr : |w / 2| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ)) : ℝ) =
            (w / 2) ^ 2 * (3 / 4) := by
          rw [abs_of_nonneg (by linarith)]; norm_num [Nat.factorial]
        rw [hsum, herr] at hb
        have hup := (abs_le.mp hb).2
        nlinarith
      calc w / 2 = Real.log (Real.exp (w / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log (w + 1) := Real.log_le_log (Real.exp_pos _) h1
    by_cases hℓ : 0 ≤ ℓ
    · have hw_eq := (hpos hℓ).1
      set u : ℝ := (2 : ℝ) ^ ℓ
      by_cases hw1 : C.width ≤ 1
      · have h2u_ge : u ≤ (2 : ℝ) ^ (u - 1) := by
          have hn : u = ((2 ^ ℓ.toNat : ℕ) : ℝ) := by
            simp only [u]
            conv_lhs => rw [← Int.toNat_of_nonneg hℓ]
            rw [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
          have hpow : (2 : ℝ) ^ (u - 1) = (2 : ℝ) ^ (2 ^ ℓ.toNat - 1 : ℕ) := by
            rw [hn, ← Real.rpow_natCast]
            congr 1
            rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          rw [hpow, hn]
          have hnat : 2 ^ ℓ.toNat ≤ 2 ^ (2 ^ ℓ.toNat - 1) := by
            cases h0 : ℓ.toNat with
            | zero => norm_num
            | succ m =>
              apply Nat.pow_le_pow_right (by norm_num)
              have := Nat.lt_two_pow_self (n := m + 1)
              omega
          exact_mod_cast hnat
        have hstep : u / (2 * √(d : ℝ)) ≤ C.width / 2 := by
          rw [hw_eq]
          calc u / (2 * √(d : ℝ)) ≤ (2 : ℝ) ^ (u - 1) / (2 * √((d : ℝ) - 1)) := by gcongr
            _ = (2 : ℝ) ^ (u - 1) / √((d : ℝ) - 1) / 2 := by ring
        calc (2 / (5 * √(d : ℝ))) * u ≤ u / (2 * √(d : ℝ)) := by
              have : (2 / (5 * √(d : ℝ))) * u = (4 / 10) * (u / √(d : ℝ)) := by ring
              have : u / (2 * √(d : ℝ)) = (5 / 10) * (u / √(d : ℝ)) := by ring
              have : 0 ≤ u / √(d : ℝ) := by positivity
              linarith
          _ ≤ C.width / 2 := hstep
          _ ≤ Real.log (C.width + 1) := hlog_ge_of_le1 C.width hw_pos.le hw1
      · push Not at hw1
        by_cases hu17 : u ≤ (1.7 : ℝ) * √(d : ℝ)
        · have hlog_ge : Real.log 2 ≤ Real.log (C.width + 1) :=
            Real.log_le_log (by norm_num) (by linarith)
          have h1 : (2 / (5 * √(d : ℝ))) * u ≤ 0.68 := by
            have := mul_le_mul_of_nonneg_left hu17
              (by positivity : 0 ≤ 2 / (5 * √(d : ℝ)))
            have heq : 2 / (5 * √(d : ℝ)) * (1.7 * √(d : ℝ)) = 0.68 := by
              field_simp [hsd.ne']; ring
            linarith
          linarith
        · push Not at hu17
          have hsd_ge : (1.414 : ℝ) < √(d : ℝ) := by
            rw [Real.lt_sqrt (by norm_num)]
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith
          have hu_ge4 : 4 ≤ u := by
            have hu_gt2 : (2 : ℝ) < u := by nlinarith
            have hℓ2 : 2 ≤ ℓ := by
              by_contra hlt; push Not at hlt
              have : u ≤ 2 := by
                calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (1 : ℤ) :=
                      zpow_le_zpow_right₀ (by norm_num) (by omega)
                  _ = 2 := by norm_num
              linarith
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
              _ ≤ (2 : ℝ) ^ ℓ := zpow_le_zpow_right₀ (by norm_num) hℓ2
          have hlog3 : Real.log 3 < 1.1 := by
            have h1 : (3 : ℝ) < Real.exp 1.1 := by
              have h2 : (3 : ℝ) < (Real.exp 0.55) ^ 2 := by
                have hp := (exp_bounds_small (y := 0.55) (by norm_num)).1
                norm_num at hp
                have hlo : (1.733 : ℝ) < Real.exp 0.55 := by linarith
                nlinarith
              rw [← Real.exp_nat_mul] at h2
              norm_num at h2 ⊢
              exact h2
            calc Real.log 3 < Real.log (Real.exp 1.1) := Real.log_lt_log (by norm_num) h1
              _ = 1.1 := Real.log_exp _
          have hlog_sd' : Real.log (√(d : ℝ)) ≤ √(d : ℝ) / 3 + 0.1 := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hsd (by norm_num : (0 : ℝ) < 3))
            rw [Real.log_div hsd.ne' (by norm_num)] at h1
            linarith
          have hlog_w : (u - 1) * Real.log 2 - Real.log (√(d : ℝ)) ≤ Real.log (C.width + 1) := by
            have h1 : (2 : ℝ) ^ (u - 1) / √(d : ℝ) ≤ C.width + 1 := by
              rw [hw_eq]
              have : (2 : ℝ) ^ (u - 1) / √(d : ℝ) ≤ (2 : ℝ) ^ (u - 1) / √((d : ℝ) - 1) := by
                gcongr
              linarith
            have h2 := Real.log_le_log (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hsd) h1
            rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' hsd.ne',
              Real.log_rpow (by norm_num)] at h2
            exact h2
          have hleft : (2 / (5 * √(d : ℝ))) * u ≤ 0.283 * u := by
            have hfac : 2 / (5 * √(d : ℝ)) ≤ 0.283 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            exact mul_le_mul_of_nonneg_right hfac (by linarith)
          nlinarith
    · -- Case `ℓ < 0`: `C.width = α * 2^ℓ / √(d - 1) ≤ 1/2`
      obtain ⟨α, hα_lo, hα_hi, hw_eq, _⟩ := hneg (by omega)
      set u : ℝ := (2 : ℝ) ^ ℓ
      have hu_pos : 0 < u := zpow_pos (by norm_num) ℓ
      have hu_le : u ≤ 1 / 2 := by
        calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      have hsd1_ge1 : (1 : ℝ) ≤ √((d : ℝ) - 1) := by
        have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        rw [Real.one_le_sqrt]; linarith
      have hw_le_half : C.width ≤ 1 / 2 := by
        rw [hw_eq, div_le_iff₀ hsd1]; nlinarith
      have hlog_tight : (4 / 5 : ℝ) * C.width ≤ Real.log (C.width + 1) := by
        have h1 : Real.exp ((4 / 5 : ℝ) * C.width) ≤ C.width + 1 := by
          have hb := Real.exp_bound (x := (4 / 5 : ℝ) * C.width)
            (by rw [abs_of_nonneg (by linarith)]; linarith) (n := 3) (by norm_num)
          have hsum : ∑ m ∈ Finset.range 3, ((4 / 5 : ℝ) * C.width) ^ m / (m.factorial : ℝ) =
              1 + (4 / 5 : ℝ) * C.width + ((4 / 5 : ℝ) * C.width) ^ 2 / 2 := by
            simp [Finset.sum_range_succ, Nat.factorial]
          have herr : |(4 / 5 : ℝ) * C.width| ^ 3 *
              ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ)) : ℝ) =
              ((4 / 5 : ℝ) * C.width) ^ 3 * (2 / 9) := by
            rw [abs_of_nonneg (by linarith)]; norm_num [Nat.factorial]
          rw [hsum, herr] at hb
          have hup := (abs_le.mp hb).2
          have hcw3 : C.width ^ 3 ≤ C.width ^ 2 / 2 := by nlinarith
          nlinarith [sq_nonneg C.width]
        calc (4 / 5 : ℝ) * C.width = Real.log (Real.exp ((4 / 5 : ℝ) * C.width)) :=
              (Real.log_exp _).symm
          _ ≤ Real.log (C.width + 1) := Real.log_le_log (Real.exp_pos _) h1
      have hw_ge : u / (2 * √(d : ℝ)) ≤ C.width := by
        rw [hw_eq]
        calc u / (2 * √(d : ℝ)) = (1 / 2 : ℝ) * u / √(d : ℝ) := by ring
          _ ≤ α * u / √((d : ℝ) - 1) := by gcongr
      calc (2 / (5 * √(d : ℝ))) * u = (4 / 5 : ℝ) * (u / (2 * √(d : ℝ))) := by ring
        _ ≤ (4 / 5 : ℝ) * C.width := by linarith
        _ ≤ Real.log (C.width + 1) := hlog_tight

/-- **Theorem Part 3a (`main.tex:319, 468-476`)**: Every quadtree cell `C` at level `ℓ` has at most
`max (2^d) (2 ^ (2 * d * diam C))` children. -/
theorem cell_numChildren_bound (hd : 2 ≤ d) {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card)
    {ℓ : ℤ} {C : Horobox d} (hC : IsQuadtreeCell hd P hcard ℓ C) :
    (numChildren d ℓ : ℝ) ≤
      max ((2 : ℝ) ^ d) ((2 : ℝ) ^ (2 * (d : ℝ) * Metric.diam C.toSet)) := by
  by_cases hle : ℓ ≤ 0
  · rw [numChildren_of_nonpos d hle]
    apply le_max_of_le_left
    exact_mod_cast le_rfl
  · rw [numChildren_of_pos d (not_le.mp hle)]
    apply le_max_of_le_right
    obtain ⟨_, hpos, _, _⟩ := quadtreeCell_properties hd hcard hC
    have hdiam := (hpos (by omega)).2
    set k : ℕ := 2 ^ (ℓ - 1).toNat
    have hk_ge1 : 1 ≤ k := Nat.one_le_two_pow
    have h2l_eq : (2 : ℝ) ^ ℓ = 2 * (k : ℝ) := by
      have h1 : ℓ = (ℓ - 1).toNat + 1 := by omega
      conv_lhs => rw [h1, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one]
      simp only [k, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hkd : (k : ℝ) * ((d : ℝ) - 1) + 1 ≤ 2 * (d : ℝ) * Metric.diam C.toSet := by
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [hdiam, h2l_eq]
      by_cases hk1 : k = 1
      · rw [hk1]
        have h1 := arsinh_one_bounds.1
        simp only [Nat.cast_one, mul_one, sub_self, Real.rpow_zero]
        nlinarith
      · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        have harg_pos : 0 < (2 : ℝ) ^ (2 * (k : ℝ) - 2) := Real.rpow_pos_of_pos (by norm_num) _
        have hlog := log_two_mul_lt_arsinh harg_pos
        have h2a : 2 * (2 : ℝ) ^ (2 * (k : ℝ) - 2) = (2 : ℝ) ^ (2 * (k : ℝ) - 1) := by
          rw [show (2 : ℝ) * (2 : ℝ) ^ (2 * (k : ℝ) - 2) =
              (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * (k : ℝ) - 2) by norm_num,
            ← Real.rpow_add (by norm_num)]
          ring_nf
        rw [h2a, Real.log_rpow (by norm_num)] at hlog
        have hln2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hk_le : (k : ℝ) ≤ Real.arsinh ((2 : ℝ) ^ (2 * (k : ℝ) - 2)) := by nlinarith
        nlinarith
    have hnat_le : (2 ^ (k * (d - 1)) + 1 : ℕ) ≤ 2 ^ (k * (d - 1) + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add_left Nat.one_le_two_pow _
    have hcast_le : ((2 ^ (k * (d - 1)) + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) - 1) + 1) := by
      have h1 : ((2 ^ (k * (d - 1)) + 1 : ℕ) : ℝ) ≤ ((2 ^ (k * (d - 1) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      refine h1.trans_eq ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    exact hcast_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hkd)

/-- **Theorem Part 3b (exact sharp bound, `main.tex:484-486`)**: The root of `Q(P)` has at most
`max (2^d) ((4 * √(d - 1) * exp (diam P))^(d - 1) + 1)` children. -/
theorem root_numChildren_sharp_bound (hd : 2 ≤ d)
    (P : Finset (HypSpace d)) (hcard : 2 ≤ P.card) :
    (numChildren d (rootLevel hd P hcard) : ℝ) ≤
      max ((2 : ℝ) ^ d)
        ((4 * √((d : ℝ) - 1) * Real.exp (Metric.diam (P : Set (HypSpace d)))) ^ (d - 1) + 1) := by
  set ℓ : ℤ := rootLevel hd P hcard
  by_cases hle : ℓ ≤ 0
  · rw [numChildren_of_nonpos d hle]
    apply le_max_of_le_left; exact_mod_cast le_rfl
  · rw [numChildren_of_pos d (not_le.mp hle)]
    apply le_max_of_le_right
    have hP : P.Nonempty := Finset.card_pos.mp (by omega)
    set C0 := minBoundingHorobox P hP
    set D : ℝ := Metric.diam (P : Set (HypSpace d))
    have hspec := rootLevel_spec hd P hcard
    have hnot_fit : ¬ (C0.width ≤ levelWidth d (ℓ - 1) ∧ C0.height ≤ levelHeight (ℓ - 1)) := by
      intro hfit
      have := hspec.2 (ℓ - 1) hfit.1 hfit.2
      omega
    set k : ℕ := 2 ^ (ℓ - 1).toNat
    have hk_eq : (2 : ℝ) ^ (ℓ - 1) = (k : ℝ) := by
      simp only [k]
      conv_lhs => rw [← Int.toNat_of_nonneg (by omega : 0 ≤ ℓ - 1)]
      rw [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hsd1 : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
    have hsd1_ge1 : (1 : ℝ) ≤ √((d : ℝ) - 1) := by rw [Real.one_le_sqrt]; linarith
    have hpow_le : ((2 : ℝ) ^ k) ≤ 4 * √((d : ℝ) - 1) * Real.exp D := by
      rw [not_and_or, not_le, not_le] at hnot_fit
      rcases hnot_fit with hw_gt | hh_gt
      · rw [levelWidth_of_nonneg d (by omega : (0 : ℤ) ≤ ℓ - 1), hk_eq] at hw_gt
        have h1 : (2 : ℝ) ^ ((k : ℝ) - 1) < C0.width * √((d : ℝ) - 1) :=
          (div_lt_iff₀ hsd1).mp hw_gt
        have h2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ ((k : ℝ) - 1) := by
          rw [← Real.rpow_natCast, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          ring
        have hw_diam := minBoundingHorobox_width_le_two_mul_exp_diam_sub_one hd hP
        have hstep : (2 : ℝ) ^ k < 4 * √((d : ℝ) - 1) * (Real.exp D - 1) := by nlinarith
        nlinarith [Real.exp_pos D]
      · rw [levelHeight_eq, hk_eq] at hh_gt
        have hh_diam := minBoundingHorobox_height_mul_log_le_diam hP
        have hstep : (k : ℝ) * Real.log 2 < D := by
          calc (k : ℝ) * Real.log 2 < C0.height * Real.log 2 :=
                mul_lt_mul_of_pos_right hh_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
            _ ≤ D := hh_diam
        have hexp : (2 : ℝ) ^ k < Real.exp D := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_comm (Real.log 2)]
          exact Real.exp_lt_exp.mpr hstep
        nlinarith [Real.exp_pos D]
    have hpow_d : ((2 ^ (k * (d - 1)) + 1 : ℕ) : ℝ) = ((2 : ℝ) ^ k) ^ (d - 1) + 1 := by
      push_cast
      rw [pow_mul]
    rw [hpow_d]
    have hpow_mono := pow_le_pow_left₀ (by positivity) hpow_le (d - 1)
    linarith

/-- **Theorem Part 3b (uniform asymptotic repair, `main.tex:319`)**: Uniformly across all `d ≥ 2`
and finite `P ⊂ ℍ^d` with `|P| ≥ 2`, the root has at most
`max (2^d) (d ^ (6 * d * max 1 (diam P)))` children. -/
theorem root_numChildren_uniform_repair (hd : 2 ≤ d)
    (P : Finset (HypSpace d)) (hcard : 2 ≤ P.card) :
    (numChildren d (rootLevel hd P hcard) : ℝ) ≤
      max ((2 : ℝ) ^ d)
        ((d : ℝ) ^ (6 * (d : ℝ) * max 1 (Metric.diam (P : Set (HypSpace d))))) := by
  refine (root_numChildren_sharp_bound hd P hcard).trans (max_le_max_left _ ?_)
  set D : ℝ := Metric.diam (P : Set (HypSpace d))
  set M : ℝ := max 1 D
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMD : D ≤ M := le_max_right _ _
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsd_le : √((d : ℝ) - 1) ≤ (d : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hexp_le : Real.exp D ≤ (d : ℝ) ^ (2 * M) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < d)]
    apply Real.exp_le_exp.mpr
    have hlogd : (0.69 : ℝ) ≤ Real.log (d : ℝ) := by
      calc (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        _ ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd_r
    nlinarith
  have hbase : 4 * √((d : ℝ) - 1) * Real.exp D ≤ (d : ℝ) ^ (5 * M) := by
    have h4 : (4 : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hd1 : √((d : ℝ) - 1) ≤ (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hsd_le
    calc 4 * √((d : ℝ) - 1) * Real.exp D
        ≤ (d : ℝ) ^ (2 : ℝ) * (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (2 * M) := by gcongr
      _ = (d : ℝ) ^ (2 + 1 + 2 * M) := by
          rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      _ ≤ (d : ℝ) ^ (5 * M) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpow : (4 * √((d : ℝ) - 1) * Real.exp D) ^ (d - 1) ≤ (d : ℝ) ^ (5 * M * (d - 1 : ℕ)) := by
    calc (4 * √((d : ℝ) - 1) * Real.exp D) ^ (d - 1)
        ≤ ((d : ℝ) ^ (5 * M)) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hbase _
      _ = (d : ℝ) ^ (5 * M * (d - 1 : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have h1_le : (1 : ℝ) ≤ (d : ℝ) ^ (5 * M * (d - 1 : ℕ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have h2_le : 2 * (d : ℝ) ^ (5 * M * (d - 1 : ℕ)) ≤ (d : ℝ) ^ (6 * (d : ℝ) * M) := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hd_r
    calc 2 * (d : ℝ) ^ (5 * M * (d - 1 : ℕ))
        ≤ (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (5 * M * (d - 1 : ℕ)) := by gcongr
      _ = (d : ℝ) ^ (1 + 5 * M * (d - 1 : ℕ)) := by rw [← Real.rpow_add (by linarith)]
      _ ≤ (d : ℝ) ^ (6 * (d : ℝ) * M) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub]
          nlinarith
  linarith

/-- **Theorem Part 3b (fixed-dimension form, `main.tex:319`)**: For any fixed dimension `d ≥ 2`,
there exists a constant `K_d > 0` such that the root of `Q(P)` has at most
`max (2^d) (d ^ (K_d * d * diam P))` children for every finite `P ⊂ ℍ^d` with `|P| ≥ 2`. -/
theorem root_numChildren_fixed_dim (hd : 2 ≤ d) :
    ∃ K > (0 : ℝ), ∀ (P : Finset (HypSpace d)) (hcard : 2 ≤ P.card),
      (numChildren d (rootLevel hd P hcard) : ℝ) ≤
        max ((2 : ℝ) ^ d) ((d : ℝ) ^ (K * (d : ℝ) * Metric.diam (P : Set (HypSpace d)))) := by
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd1 : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  let δ₀ : ℝ := Real.log (1 + 1 / (2 * √((d : ℝ) - 1)))
  have hδ₀_pos : 0 < δ₀ := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  refine ⟨max 6 (6 / δ₀), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun P hcard ↦ ?_⟩
  set ℓ : ℤ := rootLevel hd P hcard
  by_cases hℓ1 : ℓ ≤ 1
  · apply le_max_of_le_left
    by_cases hle : ℓ ≤ 0
    · rw [numChildren_of_nonpos d hle]; exact_mod_cast le_rfl
    · rw [numChildren_of_pos d (not_le.mp hle)]
      have hℓ_eq : ℓ = 1 := by omega
      rw [hℓ_eq]
      simp only [sub_self, Int.toNat_zero, pow_zero, one_mul]
      have hnat : 2 ^ (d - 1) + 1 ≤ 2 ^ d := by
        have h2 : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_two]
        have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
        omega
      exact_mod_cast hnat
  · have hP : P.Nonempty := Finset.card_pos.mp (by omega)
    set C0 := minBoundingHorobox P hP
    set D : ℝ := Metric.diam (P : Set (HypSpace d))
    have hnot_fit : ¬ (C0.width ≤ levelWidth d 1 ∧ C0.height ≤ levelHeight 1) := by
      intro hfit
      have := (rootLevel_spec hd P hcard).2 1 hfit.1 hfit.2
      omega
    have hD_ge : δ₀ ≤ D := by
      rw [not_and_or, not_le, not_le] at hnot_fit
      rcases hnot_fit with hw_gt | hh_gt
      · rw [levelWidth_of_nonneg d (by omega : (0 : ℤ) ≤ 1)] at hw_gt
        have h2w : 2 / √((d : ℝ) - 1) < C0.width := by
          rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (1 : ℤ) - 1) = 2 by norm_num] at hw_gt
          exact hw_gt
        have hw_le := minBoundingHorobox_width_le_two_mul_exp_diam_sub_one hd hP
        have hexp : 1 + 1 / (2 * √((d : ℝ) - 1)) ≤ Real.exp D := by
          have h1 : 1 / √((d : ℝ) - 1) ≤ Real.exp D - 1 := by
            dsimp only [C0, D] at h2w ⊢
            have h2div : 2 / √((d : ℝ) - 1) = 2 * (1 / √((d : ℝ) - 1)) := by ring
            linarith
          have h2 : 1 / (2 * √((d : ℝ) - 1)) ≤ 1 / √((d : ℝ) - 1) :=
            div_le_div_of_nonneg_left zero_le_one hsd1 (by linarith)
          linarith
        calc δ₀ = Real.log (1 + 1 / (2 * √((d : ℝ) - 1))) := rfl
          _ ≤ Real.log (Real.exp D) := Real.log_le_log (by positivity) hexp
          _ = D := Real.log_exp D
      · rw [levelHeight_eq] at hh_gt
        have hh_le := minBoundingHorobox_height_mul_log_le_diam hP
        have h1 : 2 * Real.log 2 ≤ D := by
          have h2 : (2 : ℝ) < C0.height := by simpa using hh_gt
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        have h2 : δ₀ ≤ Real.log 2 := by
          apply Real.log_le_log (by positivity)
          have : (1 : ℝ) ≤ √((d : ℝ) - 1) := by rw [Real.one_le_sqrt]; linarith
          have : 1 / (2 * √((d : ℝ) - 1)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
          linarith
        linarith
    refine (root_numChildren_uniform_repair hd P hcard).trans (max_le_max_left _ ?_)
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    apply Real.rpow_le_rpow_of_exponent_le hd_r
    have hexp_le : 6 * max 1 D ≤ max 6 (6 / δ₀) * D := by
      rcases le_total 1 D with h1D | hD1
      · rw [max_eq_right h1D]
        have : (6 : ℝ) ≤ max 6 (6 / δ₀) := le_max_left _ _
        nlinarith
      · rw [max_eq_left hD1]
        have h1 : 6 / δ₀ ≤ max 6 (6 / δ₀) := le_max_right _ _
        have h2 : (6 : ℝ) ≤ (6 / δ₀) * D := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀_pos]; linarith
        nlinarith
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by linarith
    calc 6 * (d : ℝ) * max 1 D = (d : ℝ) * (6 * max 1 D) := by ring
      _ ≤ (d : ℝ) * (max 6 (6 / δ₀) * D) := mul_le_mul_of_nonneg_left hexp_le hd_nn
      _ = max 6 (6 / δ₀) * (d : ℝ) * D := by ring

/-- **Formalization Note Counterexample (`main.tex:319, 478-490`)**: No dimension-independent
constant `K` satisfies `numChildren (root P) ≤ max (2^d) (d ^ (K · d · diam P))` uniformly for all
`d ≥ 2` and finite `P ⊂ ℍ^d` with `|P| ≥ 2`. Witnessed by two points at height `1` separated
horizontally by `3 / √(d - 1)`, which force `rootLevel = 2` (`4^{d-1} + 1` children) while
`diam(P) ≤ 3 / √(d - 1)`. -/
theorem root_numChildren_uniform_bound_counterexample :
    ∀ K : ℝ, ∃ (d : ℕ) (hd : 2 ≤ d) (P : Finset (HypSpace d)) (hcard : 2 ≤ P.card),
      max ((2 : ℝ) ^ d) ((d : ℝ) ^ (K * (d : ℝ) * Metric.diam (P : Set (HypSpace d)))) <
        (numChildren d (rootLevel hd P hcard) : ℝ) := by
  classical
  intro K
  obtain ⟨M, hM⟩ := exists_nat_gt (max 10 (6 * |K|))
  let m : ℕ := max M 10
  let d : ℕ := m ^ 4 + 1
  have hm_ge10 : 10 ≤ m := le_max_right _ _
  have hd : 2 ≤ d := by
    have : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
    omega
  have hd_gt : (d : ℝ) - 1 = (m : ℝ) ^ 4 := by
    simp only [d, Nat.cast_add, Nat.cast_pow, Nat.cast_one]; ring
  have hsd : √((d : ℝ) - 1) = (m : ℝ) ^ 2 := by
    rw [hd_gt, show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  let x0 : EuclideanSpace ℝ (Fin (d - 1)) := 0
  let x1 : EuclideanSpace ℝ (Fin (d - 1)) :=
    WithLp.toLp 2 (fun k ↦ if k = ⟨0, by omega⟩ then 3 / √((d : ℝ) - 1) else 0)
  let p0 : HypSpace d := HypSpace.mk x0 1 zero_lt_one
  let p1 : HypSpace d := HypSpace.mk x1 1 zero_lt_one
  have hp01 : p0 ≠ p1 := by
    intro h
    have h0 := congrArg (fun p : HypSpace d ↦ p.coord ⟨0, by omega⟩) h
    simp only [p0, p1, x0, x1, HypSpace.coord_mk, PiLp.zero_apply, ↓reduceIte] at h0
    have hpos : (0 : ℝ) < 3 / √((d : ℝ) - 1) := by rw [hsd]; positivity
    linarith
  let P : Finset (HypSpace d) := {p0, p1}
  have hcard : 2 ≤ P.card := by rw [Finset.card_pair hp01]
  have hP : P.Nonempty := ⟨p0, by simp [P]⟩
  have hC0_w : (minBoundingHorobox P hP).width = 3 / √((d : ℝ) - 1) := by
    rw [minBoundingHorobox_width_eq hd P hP]
    have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hzMin : P.inf' hP (fun p ↦ p.height) = 1 := by simp [P, p0, p1]
    have hcoord0 : P.sup' hP (fun p ↦ p.coord ⟨0, by omega⟩) -
        P.inf' hP (fun p ↦ p.coord ⟨0, by omega⟩) = 3 / √((d : ℝ) - 1) := by
      have hpos : (0 : ℝ) ≤ 3 / √((d : ℝ) - 1) := by rw [hsd]; positivity
      simp [P, p0, p1, x0, x1, max_eq_right hpos, min_eq_left hpos]
    have hcoord_le : ∀ k : Fin (d - 1),
        P.sup' hP (fun p ↦ p.coord k) - P.inf' hP (fun p ↦ p.coord k) ≤ 3 / √((d : ℝ) - 1) := by
      intro k
      by_cases hk : k = ⟨0, by omega⟩
      · subst hk; exact hcoord0.le
      · have h0 : P.sup' hP (fun p ↦ p.coord k) - P.inf' hP (fun p ↦ p.coord k) = 0 := by
          simp [P, p0, p1, x0, x1, hk]
        rw [h0, hsd]; positivity
    have hsup : Finset.univ.sup' hne
        (fun k ↦ P.sup' hP (fun p ↦ p.coord k) - P.inf' hP (fun p ↦ p.coord k)) =
        3 / √((d : ℝ) - 1) := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun k _ ↦ hcoord_le k
      · rw [← hcoord0]
        exact Finset.le_sup' (f := fun k ↦
          P.sup' hP (fun p ↦ p.coord k) - P.inf' hP (fun p ↦ p.coord k))
          (Finset.mem_univ ⟨0, by omega⟩)
    rw [hsup, hzMin, div_one]
  have hC0_h : (minBoundingHorobox P hP).height = 0 := by
    rw [minBoundingHorobox_height_eq]
    have hzMin : P.inf' hP (fun p ↦ p.height) = 1 := by simp [P, p0, p1]
    have hzMax : P.sup' hP (fun p ↦ p.height) = 1 := by simp [P, p0, p1]
    simp [hzMin, hzMax]
  have hℓ_eq : rootLevel hd P hcard = 2 := by
    have hspec := rootLevel_spec hd P hcard
    have hfit2 : (minBoundingHorobox P hP).width ≤ levelWidth d 2 ∧
        (minBoundingHorobox P hP).height ≤ levelHeight 2 := by
      rw [hC0_w, hC0_h, levelWidth_of_nonneg d (by omega), levelHeight_eq]
      refine ⟨?_, by positivity⟩
      rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℤ) - 1) = 8 by norm_num]
      exact div_le_div_of_nonneg_right (by norm_num) (by rw [hsd]; positivity)
    have hle2 : rootLevel hd P hcard ≤ 2 := hspec.2 2 hfit2.1 hfit2.2
    have hgt1 : 1 < rootLevel hd P hcard := by
      by_contra hle1; push Not at hle1
      have hw1 : (minBoundingHorobox P hP).width ≤ levelWidth d 1 :=
        hspec.1.1.trans ((levelWidth_strictMono hd).monotone hle1)
      rw [hC0_w, levelWidth_of_nonneg d (by omega)] at hw1
      rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (1 : ℤ) - 1) = 2 by norm_num] at hw1
      have hpos : (0 : ℝ) < √((d : ℝ) - 1) := by rw [hsd]; positivity
      have := (div_le_div_iff_of_pos_right hpos).mp hw1
      linarith
    omega
  have hdiam_le : Metric.diam (P : Set (HypSpace d)) ≤ 3 / (m : ℝ) ^ 2 := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro a ha b hb
    simp only [P, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ha hb
    have hdist01 : dist p0 p1 ≤ 3 / (m : ℝ) ^ 2 := by
      rw [HypSpace.dist_eq]
      have hnorm : ‖x0 - x1‖ ^ 2 = (3 / (m : ℝ) ^ 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ k : Fin (d - 1),
            ‖(x0 - x1).ofLp k‖ ^ 2 =
              if k = ⟨0, by omega⟩ then (3 / (m : ℝ) ^ 2) ^ 2 else 0 := by
          intro k
          by_cases hk : k = ⟨0, by omega⟩
          · subst hk
            simp [x0, x1, hsd]
          · simp [x0, x1, hk]
        simp_rw [hterm]
        simp
      simp only [p0, p1, hnorm, sub_self, zero_pow two_ne_zero, add_zero, mul_one, div_one,
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / (m : ℝ) ^ 2)]
      have := arsinh_le_self (by positivity : (0 : ℝ) ≤ 1 / 2 * (3 / (m : ℝ) ^ 2))
      linarith
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [dist_self]; positivity
    · exact hdist01
    · rw [dist_comm]; exact hdist01
    · rw [dist_self]; positivity
  refine ⟨d, hd, P, hcard, ?_⟩
  have hnc : (numChildren d (rootLevel hd P hcard) : ℝ) = (2 : ℝ) ^ (2 * (d - 1)) + 1 := by
    rw [hℓ_eq, numChildren_of_pos d (by omega)]
    norm_num
  rw [hnc]
  apply max_lt
  · have h1 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 * (d - 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · have hm_r : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge10
    have hK_lt : 6 * |K| < (m : ℝ) := by
      have h1 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left M 10
      linarith [(le_max_right (10 : ℝ) (6 * |K|)).trans_lt hM]
    have hm4_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have hd_le : (d : ℝ) ≤ 2 * (m : ℝ) ^ 4 := by
      simp only [d, Nat.cast_add, Nat.cast_pow, Nat.cast_one]; linarith
    have hlog_d_clean : Real.log (d : ℝ) ≤ (1.1 : ℝ) * (m : ℝ) := by
      have h1 : Real.log (d : ℝ) ≤ Real.log (2 * (m : ℝ) ^ 4) :=
        Real.log_le_log (by positivity) hd_le
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at h1
      have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 8)
      rw [Real.log_div (by positivity) (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h2
      have hln2_hi : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      norm_num at h1 h2
      linarith
    have hexp_bound : K * (d : ℝ) * Metric.diam (P : Set (HypSpace d)) * Real.log (d : ℝ) <
        (2 * (d - 1) : ℕ) * Real.log 2 := by
      have h1 : K * (d : ℝ) * Metric.diam (P : Set (HypSpace d)) ≤
          |K| * (2 * (m : ℝ) ^ 4) * (3 / (m : ℝ) ^ 2) := by
        have hK_le : K ≤ |K| := le_abs_self K
        have hmul1 : K * (d : ℝ) ≤ |K| * (2 * (m : ℝ) ^ 4) := by
          calc K * (d : ℝ) ≤ |K| * (d : ℝ) :=
                mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg d)
            _ ≤ |K| * (2 * (m : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left hd_le (abs_nonneg K)
        have hdiam_nn : 0 ≤ Metric.diam (P : Set (HypSpace d)) := Metric.diam_nonneg
        calc K * (d : ℝ) * Metric.diam (P : Set (HypSpace d))
            ≤ |K| * (2 * (m : ℝ) ^ 4) * Metric.diam (P : Set (HypSpace d)) :=
              mul_le_mul_of_nonneg_right hmul1 hdiam_nn
          _ ≤ |K| * (2 * (m : ℝ) ^ 4) * (3 / (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hdiam_le (by positivity)
      have hsimp : |K| * (2 * (m : ℝ) ^ 4) * (3 / (m : ℝ) ^ 2) = 6 * |K| * (m : ℝ) ^ 2 := by
        field_simp [(by positivity : (m : ℝ) ≠ 0)]; ring
      rw [hsimp] at h1
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
      have hprod : K * (d : ℝ) * Metric.diam (P : Set (HypSpace d)) * Real.log (d : ℝ) ≤
          6 * |K| * (m : ℝ) ^ 2 * ((1.1 : ℝ) * (m : ℝ)) := by
        calc K * (d : ℝ) * Metric.diam (P : Set (HypSpace d)) * Real.log (d : ℝ)
            ≤ 6 * |K| * (m : ℝ) ^ 2 * Real.log (d : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hlogd_nn
          _ ≤ 6 * |K| * (m : ℝ) ^ 2 * ((1.1 : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_d_clean (by positivity)
      have hrhs : ((2 * (d - 1) : ℕ) : ℝ) * Real.log 2 = 2 * (m : ℝ) ^ 4 * Real.log 2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one, hd_gt]
      rw [hrhs]
      have hln2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm3_pos : 0 < (m : ℝ) ^ 3 := by positivity
      have hstep : 6 * |K| * (m : ℝ) ^ 2 * ((1.1 : ℝ) * (m : ℝ)) < (1.1 : ℝ) * (m : ℝ) ^ 4 := by
        have := mul_lt_mul_of_pos_right hK_lt (mul_pos (by norm_num : (0 : ℝ) < 1.1) hm3_pos)
        linarith [show 6 * |K| * (m : ℝ) ^ 2 * ((1.1 : ℝ) * (m : ℝ)) =
            6 * |K| * (1.1 * (m : ℝ) ^ 3) by ring,
          show (m : ℝ) * (1.1 * (m : ℝ) ^ 3) = 1.1 * (m : ℝ) ^ 4 by ring]
      nlinarith [show (0 : ℝ) < (m : ℝ) ^ 4 by positivity]
    have hlt : (d : ℝ) ^ (K * (d : ℝ) * Metric.diam (P : Set (HypSpace d))) <
        (2 : ℝ) ^ (2 * (d - 1)) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < d), ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_lt_exp.mpr
      linarith [mul_comm (Real.log (d : ℝ)) (K * (d : ℝ) * Metric.diam (P : Set (HypSpace d))),
        mul_comm (Real.log 2) ((2 * (d - 1) : ℕ) : ℝ)]
    linarith

/-- **Theorem Part 4a (`main.tex:320`)**: Any two quadtree cells of the same level `ℓ ≥ 0` are
isometric via a hyperbolic similarity transformation. -/
theorem same_level_nonneg_isometric (hd : 2 ≤ d) {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card)
    {ℓ : ℤ} (hℓ : 0 ≤ ℓ) {C₁ C₂ : Horobox d}
    (hC₁ : IsQuadtreeCell hd P hcard ℓ C₁) (hC₂ : IsQuadtreeCell hd P hcard ℓ C₂) :
    ∃ (f : HypSpace d ≃ᵢ HypSpace d),
      f '' C₁.toClosedSet = C₂.toClosedSet ∧ f '' C₁.toSet = C₂.toSet := by
  obtain ⟨hh₁, hpos₁, _, _⟩ := quadtreeCell_properties hd hcard hC₁
  obtain ⟨hh₂, hpos₂, _, _⟩ := quadtreeCell_properties hd hcard hC₂
  exact Horobox.congruent_of_width_height_eq C₁ C₂
    ((hpos₁ hℓ).1.trans (hpos₂ hℓ).1.symm) (hh₁.trans hh₂.symm)

/-- **Theorem Part 4b (`main.tex:320`)**: Any two quadtree cells of the same level `ℓ < 0` have the
same height and widths differing by strictly less than a factor of `2`. -/
theorem same_level_neg_width_ratio (hd : 2 ≤ d) {P : Finset (HypSpace d)} (hcard : 2 ≤ P.card)
    {ℓ : ℤ} (hℓ : ℓ < 0) {C₁ C₂ : Horobox d}
    (hC₁ : IsQuadtreeCell hd P hcard ℓ C₁) (hC₂ : IsQuadtreeCell hd P hcard ℓ C₂) :
    C₁.height = C₂.height ∧ C₁.width < 2 * C₂.width ∧ C₂.width < 2 * C₁.width := by
  obtain ⟨hh₁, _, hneg₁, _⟩ := quadtreeCell_properties hd hcard hC₁
  obtain ⟨hh₂, _, hneg₂, _⟩ := quadtreeCell_properties hd hcard hC₂
  obtain ⟨α₁, hα₁_lo, hα₁_hi, hw₁, _⟩ := hneg₁ hℓ
  obtain ⟨α₂, hα₂_lo, hα₂_hi, hw₂, _⟩ := hneg₂ hℓ
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hfac_pos : 0 < (2 : ℝ) ^ ℓ / √((d : ℝ) - 1) :=
    div_pos (zpow_pos (by norm_num) ℓ) (Real.sqrt_pos.mpr hd1)
  refine ⟨hh₁.trans hh₂.symm, ?_, ?_⟩
  · rw [hw₁, hw₂, mul_div_assoc, mul_div_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) hfac_pos
  · rw [hw₁, hw₂, mul_div_assoc, mul_div_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) hfac_pos

end QuadtreeProperties

end Papers.arxiv_2305_01356
