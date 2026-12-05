/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Kaslik, Emanuel-Attila Kokovics, Anca
   Radulescu, "Stability of coupled Wilson-Cowan systems with distributed delays",
   arXiv:2307.06628, https://arxiv.org/abs/2307.06628. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2307_06628.Model

import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Weak Gamma Kernel Critical-Frequency and Parameter-Region Analysis

Appendix 1 of Kaslik–Kökövics–Rădulescu (`arXiv:2307.06628`, `main2.tex` L728–831):
trigonometric reduction, monotonicity, and Case 1 / Case 2 root classifications (`weakGammaF`,
`weakGammaG`, `weakGammaOmegaMax`, `weakGammaU1`–`weakGammaU3`, `weakGammaOmegaMinus` / `Plus`,
`weakGammaVMinus` / `Plus`, `weakGammaCase1_*`, `weakGammaCyanMinus` / `Plus`,
`weakGammaCase2_*`, `case2_no_root_region_iff`, `weakGammaCyan_bounds`).

Source discrepancies (`main2.tex` L728–831):
- L752 prints `u_{1,3} = (-1 + \sqrt{\beta} \mp \sqrt{-4\sqrt{\beta} + \beta}) / \sqrt{2}`;
  actual zeros of `weakGammaG β ·` (`\beta ≥ 16`) are `(β^{1/4} \mp \sqrt{\sqrt{\beta} - 4}) / 2`.
- L766, L772 (Cases B/C) print `0 < \alpha < 4 - 2\sqrt{\beta}` (empty for `\beta > 16`) instead
  of `-2\sqrt{\beta} < \alpha < 4 - 2\sqrt{\beta}`.
- L813 omits `\sqrt{\cdot}` and L816 omits `^2` on `\alpha` inside `\sqrt{\alpha^2 - 4\beta}`.
- L822–826 overlook Case 2 four-root region `\alpha < -8`, `-16 - 4\alpha < \beta < \alpha^2/4`.
-/

public section

namespace Papers.arxiv_2307_06628

open Real Set

private lemma lt_sq_nn {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by nlinarith
private lemma le_sq_nn {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith
private lemma eq_sq_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith
private lemma one_lt_sqrt_of {x : ℝ} (hx : 1 < x) : 1 < Real.sqrt x :=
  lt_sq_nn (Real.sqrt_nonneg x) (by rw [one_pow, Real.sq_sqrt (by linarith)]; exact hx)
private lemma one_le_sqrt_of {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.sqrt x :=
  le_sq_nn (Real.sqrt_nonneg x) (by rw [one_pow, Real.sq_sqrt (by linarith)]; exact hx)

/-! ### 1. Case 1 Functions, Trigonometric Identity, and Endpoints -/

/-- Case 1 frequency function `f(ω)` in Appendix 1 (`\eqref{alpha_above}`). -/
@[expose] noncomputable def weakGammaF (β ω : ℝ) : ℝ :=
  -(Real.sqrt β * (-2 + 4 / (1 + ω ^ 2)) +
    4 * (-1 + ω ^ 2 + 2 * ω * Real.sqrt (-1 + Real.sqrt β / (1 + ω ^ 2))))

/-- Definitional unfolding of `weakGammaF`. -/
lemma weakGammaF_def (β ω : ℝ) :
    weakGammaF β ω = -(Real.sqrt β * (-2 + 4 / (1 + ω ^ 2)) +
      4 * (-1 + ω ^ 2 + 2 * ω * Real.sqrt (-1 + Real.sqrt β / (1 + ω ^ 2)))) := rfl

/-- Auxiliary factor `g(ω) = 1 - ω * √(-1 + √β / (1 + ω²))` (`f = 4 g² - 2√β`). -/
@[expose] noncomputable def weakGammaG (β ω : ℝ) : ℝ :=
  1 - ω * Real.sqrt (-1 + Real.sqrt β / (1 + ω ^ 2))

/-- Definitional unfolding of `weakGammaG`. -/
lemma weakGammaG_def (β ω : ℝ) :
    weakGammaG β ω = 1 - ω * Real.sqrt (-1 + Real.sqrt β / (1 + ω ^ 2)) := rfl

/-- Upper frequency endpoint `ω_max = √(√β - 1)` for Case 1 (`β > 1`). -/
@[expose] noncomputable def weakGammaOmegaMax (β : ℝ) : ℝ := Real.sqrt (Real.sqrt β - 1)

/-- Definitional unfolding of `weakGammaOmegaMax`. -/
lemma weakGammaOmegaMax_def (β : ℝ) : weakGammaOmegaMax β = Real.sqrt (Real.sqrt β - 1) := rfl

/-- Positivity of `weakGammaOmegaMax β` when `1 < β`. -/
lemma weakGammaOmegaMax_pos {β : ℝ} (hβ : 1 < β) : 0 < weakGammaOmegaMax β :=
  Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_sqrt_of hβ))

/-- Square of `weakGammaOmegaMax β` when `1 ≤ β`. -/
lemma sq_weakGammaOmegaMax {β : ℝ} (hβ : 1 ≤ β) : weakGammaOmegaMax β ^ 2 = Real.sqrt β - 1 :=
  Real.sq_sqrt (sub_nonneg.mpr (one_le_sqrt_of hβ))

private lemma rad_nn {β ω : ℝ} (hβ : 1 ≤ β) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ weakGammaOmegaMax β) :
    0 ≤ -1 + Real.sqrt β / (1 + ω ^ 2) := by
  have hsq : ω ^ 2 ≤ weakGammaOmegaMax β ^ 2 := by nlinarith only [hω₀, hω₁]
  rw [sq_weakGammaOmegaMax hβ] at hsq
  linarith [(one_le_div (by positivity : 0 < 1 + ω ^ 2)).mpr (by linarith)]

/-- Factorization `weakGammaF β ω = 4 * (weakGammaG β ω)² - 2 * √β` on `[0, ω_max]`. -/
theorem weakGammaF_eq_four_sq {β ω : ℝ} (hβ : 1 < β) (hω₀ : 0 ≤ ω)
    (hω₁ : ω ≤ weakGammaOmegaMax β) :
    weakGammaF β ω = 4 * weakGammaG β ω ^ 2 - 2 * Real.sqrt β := by
  have hden : 1 + ω ^ 2 ≠ 0 := (by positivity); have hsq := Real.sq_sqrt (rad_nn hβ.le hω₀ hω₁)
  rw [weakGammaF_def, weakGammaG_def]
  calc _ = 4 - 8 * ω * Real.sqrt (-1 + Real.sqrt β / (1 + ω ^ 2)) +
        4 * ω ^ 2 * (-1 + Real.sqrt β / (1 + ω ^ 2)) - 2 * Real.sqrt β := by field_simp; ring
    _ = _ := by linear_combination -4 * ω ^ 2 * hsq

/-- Trigonometric reduction `\eqref{alpha_above_parabola}` = `weakGammaF β ω` on `[0, ω_max]`. -/
theorem cos_two_arctan_weakGamma {β ω : ℝ} (hβ : 1 < β) (hω₀ : 0 ≤ ω)
    (hω₁ : ω ≤ weakGammaOmegaMax β) :
    2 * Real.sqrt β *
        Real.cos (2 * (Real.arctan (Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1)) +
          Real.arctan ω)) =
      weakGammaF β ω := by
  have hr : 0 ≤ Real.sqrt β / (ω ^ 2 + 1) - 1 := by
    rw [add_comm (ω ^ 2) 1, sub_eq_neg_add]; exact rad_nn hβ.le hω₀ hω₁
  set x := Real.sqrt (Real.sqrt β / (ω ^ 2 + 1) - 1)
  have hden1 : ω ^ 2 + 1 ≠ 0 := by positivity
  have hsqrt : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + ω ^ 2) = Real.sqrt (Real.sqrt β) := by
    rw [← Real.sqrt_mul (by positivity), show (1 + x ^ 2) * (1 + ω ^ 2) = Real.sqrt β by
      rw [show 1 + x ^ 2 = Real.sqrt β / (ω ^ 2 + 1) by rw [Real.sq_sqrt hr]; ring]
      field_simp; ring]
  have hcos : Real.cos (Real.arctan x + Real.arctan ω) =
      weakGammaG β ω / Real.sqrt (Real.sqrt β) := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan,
      weakGammaG_def, show Real.sqrt (-1 + Real.sqrt β / (1 + ω ^ 2)) = x by dsimp [x]; ring_nf,
      ← hsqrt]; ring
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith); have hsβ_ne := hsβ.ne'
  rw [Real.cos_two_mul, hcos, div_pow, Real.sq_sqrt hsβ.le, weakGammaF_eq_four_sq hβ hω₀ hω₁]
  field_simp; ring

/-- Endpoint value `weakGammaG β 0 = 1`. -/
@[simp] lemma weakGammaG_zero (β : ℝ) : weakGammaG β 0 = 1 := by simp [weakGammaG_def]

/-- Endpoint value `weakGammaF β 0 = 4 - 2 * √β`. -/
@[simp] lemma weakGammaF_zero (β : ℝ) : weakGammaF β 0 = 4 - 2 * Real.sqrt β := by
  rw [weakGammaF_def]; ring_nf

/-- Endpoint value `weakGammaG β (weakGammaOmegaMax β) = 1` for `1 ≤ β`. -/
lemma weakGammaG_omegaMax {β : ℝ} (hβ : 1 ≤ β) : weakGammaG β (weakGammaOmegaMax β) = 1 := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr (by linarith)
  rw [weakGammaG_def, sq_weakGammaOmegaMax hβ, show 1 + (Real.sqrt β - 1) = Real.sqrt β by ring,
    div_self hsβ.ne', neg_add_cancel, Real.sqrt_zero, mul_zero, sub_zero]

/-- Endpoint value `weakGammaF β (weakGammaOmegaMax β) = 4 - 2 * √β` for `1 < β`. -/
lemma weakGammaF_omegaMax {β : ℝ} (hβ : 1 < β) :
    weakGammaF β (weakGammaOmegaMax β) = 4 - 2 * Real.sqrt β := by
  rw [weakGammaF_eq_four_sq hβ (weakGammaOmegaMax_pos hβ).le le_rfl,
    weakGammaG_omegaMax hβ.le]; ring

/-! ### 2. Critical Points, Monotonicity, and Sign of `weakGammaG` -/

/-- Interior turning point `u₂ = √(-1 + β^{1/4})` where `weakGammaG` attains its minimum. -/
@[expose] noncomputable def weakGammaU2 (β : ℝ) : ℝ := Real.sqrt (-1 + Real.sqrt (Real.sqrt β))

/-- Definitional unfolding of `weakGammaU2`. -/
lemma weakGammaU2_def (β : ℝ) : weakGammaU2 β = Real.sqrt (-1 + Real.sqrt (Real.sqrt β)) := rfl

/-- Smaller zero `u₁ = (β^{1/4} - √(√β - 4)) / 2` of `weakGammaG β ·` for `β ≥ 16`. -/
@[expose] noncomputable def weakGammaU1 (β : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt β) - Real.sqrt (Real.sqrt β - 4)) / 2

/-- Definitional unfolding of `weakGammaU1`. -/
lemma weakGammaU1_def (β : ℝ) :
    weakGammaU1 β = (Real.sqrt (Real.sqrt β) - Real.sqrt (Real.sqrt β - 4)) / 2 := rfl

/-- Larger zero `u₃ = (β^{1/4} + √(√β - 4)) / 2` of `weakGammaG β ·` for `β ≥ 16`. -/
@[expose] noncomputable def weakGammaU3 (β : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt β) + Real.sqrt (Real.sqrt β - 4)) / 2

/-- Definitional unfolding of `weakGammaU3`. -/
lemma weakGammaU3_def (β : ℝ) :
    weakGammaU3 β = (Real.sqrt (Real.sqrt β) + Real.sqrt (Real.sqrt β - 4)) / 2 := rfl

/-- Ordering `0 < u₂ < ω_max` for `1 < β`. -/
theorem weakGammaU2_bounds {β : ℝ} (hβ : 1 < β) :
    0 < weakGammaU2 β ∧ weakGammaU2 β < weakGammaOmegaMax β := by
  have hr1 := one_lt_sqrt_of (one_lt_sqrt_of hβ)
  rw [weakGammaU2_def, weakGammaOmegaMax_def]
  exact ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_lt_sqrt (by linarith)
    (by nlinarith only [Real.sq_sqrt (Real.sqrt_nonneg β), hr1])⟩

private lemma sq_weakGammaU2 {β : ℝ} (hβ : 1 ≤ β) :
    weakGammaU2 β ^ 2 = Real.sqrt (Real.sqrt β) - 1 := by
  rw [weakGammaU2_def, Real.sq_sqrt (by linarith [one_le_sqrt_of (one_le_sqrt_of hβ)])]; ring

/-- Minimum value `weakGammaG β u₂ = 2 - β^{1/4}` for `1 < β`. -/
theorem weakGammaG_u2 {β : ℝ} (hβ : 1 < β) :
    weakGammaG β (weakGammaU2 β) = 2 - Real.sqrt (Real.sqrt β) := by
  have hr1 := one_lt_sqrt_of (one_lt_sqrt_of hβ)
  rw [weakGammaG_def,
    show 1 + weakGammaU2 β ^ 2 = Real.sqrt (Real.sqrt β) by linarith [sq_weakGammaU2 hβ.le],
    div_eq_of_eq_mul (by linarith) (Real.mul_self_sqrt (Real.sqrt_nonneg β)).symm,
    weakGammaU2_def, neg_add_eq_sub, Real.mul_self_sqrt (by linarith)]
  ring

/-- Critical value `weakGammaF β u₂ = 2 * (8 - 8 * β^{1/4} + √β)` for `1 < β`. -/
theorem weakGammaF_u2 {β : ℝ} (hβ : 1 < β) :
    weakGammaF β (weakGammaU2 β) = 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β) := by
  have hbu := weakGammaU2_bounds hβ
  rw [weakGammaF_eq_four_sq hβ hbu.1.le hbu.2.le, weakGammaG_u2 hβ]
  linear_combination 4 * Real.sq_sqrt (Real.sqrt_nonneg β)

private lemma one_sub_g_eq {β ω : ℝ} (hω₀ : 0 ≤ ω) :
    1 - weakGammaG β ω = Real.sqrt (ω ^ 2 * (-1 + Real.sqrt β / (1 + ω ^ 2))) := by
  rw [weakGammaG_def, sub_sub_cancel, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω₀]

private lemma weakGammaG_lt_of_diff_pos {β a b : ℝ} (hβ : 1 < β)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ weakGammaOmegaMax β) (hb₀ : 0 ≤ b)
    (hpos : 0 < ((1 + b ^ 2) - (1 + a ^ 2)) * (Real.sqrt β - (1 + a ^ 2) * (1 + b ^ 2))) :
    weakGammaG β b < weakGammaG β a := by
  have h1 : 1 + a ^ 2 ≠ 0 := (by positivity); have h2 : 1 + b ^ 2 ≠ 0 := by positivity
  have hdiff : b ^ 2 * (-1 + Real.sqrt β / (1 + b ^ 2)) -
      a ^ 2 * (-1 + Real.sqrt β / (1 + a ^ 2)) =
      ((1 + b ^ 2) - (1 + a ^ 2)) * (Real.sqrt β - (1 + a ^ 2) * (1 + b ^ 2)) /
        ((1 + a ^ 2) * (1 + b ^ 2)) := by field_simp; ring
  have hlt := Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg a) (rad_nn hβ.le ha₀ ha₁))
    (sub_pos.mp (hdiff ▸ div_pos hpos (by positivity)))
  rw [← one_sub_g_eq ha₀, ← one_sub_g_eq hb₀] at hlt; linarith only [hlt]

/-- `weakGammaG β` is strictly decreasing on `[0, u₂]` for `1 < β`. -/
theorem strictAntiOn_weakGammaG {β : ℝ} (hβ : 1 < β) :
    StrictAntiOn (weakGammaG β) (Icc 0 (weakGammaU2 β)) := fun ω₁ h₁ ω₂ h₂ hlt ↦ by
  have hbu := weakGammaU2_bounds hβ
  have ht12 : 1 + ω₁ ^ 2 < 1 + ω₂ ^ 2 := by nlinarith only [h₁.1, hlt]
  have ht2 : 1 + ω₂ ^ 2 ≤ Real.sqrt (Real.sqrt β) := by
    nlinarith only [h₂.1, h₂.2, sq_weakGammaU2 hβ.le]
  exact weakGammaG_lt_of_diff_pos hβ h₁.1 (h₁.2.trans hbu.2.le) h₂.1 (mul_pos (sub_pos.mpr ht12)
    (sub_pos.mpr (by nlinarith only [ht12, ht2, Real.sq_sqrt (Real.sqrt_nonneg β),
      (by positivity : 0 < 1 + ω₁ ^ 2)])))

/-- `weakGammaG β` is strictly increasing on `[u₂, ω_max]` for `1 < β`. -/
theorem strictMonoOn_weakGammaG {β : ℝ} (hβ : 1 < β) :
    StrictMonoOn (weakGammaG β) (Icc (weakGammaU2 β) (weakGammaOmegaMax β)) :=
  fun ω₁ h₁ ω₂ h₂ hlt ↦ by
    have hbu := weakGammaU2_bounds hβ; have hω₁0 := hbu.1.le.trans h₁.1
    have ht12 : 1 + ω₁ ^ 2 < 1 + ω₂ ^ 2 := by nlinarith only [hω₁0, hlt]
    have ht1 : Real.sqrt (Real.sqrt β) ≤ 1 + ω₁ ^ 2 := by
      nlinarith only [hbu.1, h₁.1, sq_weakGammaU2 hβ.le]
    have hpos : 0 < Real.sqrt (Real.sqrt β) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    exact weakGammaG_lt_of_diff_pos hβ (hbu.1.le.trans h₂.1) h₂.2 hω₁0
      (mul_pos_of_neg_of_neg (sub_neg.mpr ht12) (sub_neg.mpr
        (by nlinarith only [ht12, ht1, Real.sq_sqrt (Real.sqrt_nonneg β), hpos])))

private lemma g_zero_of_biquad {β ω : ℝ} (hω₀ : 0 ≤ ω)
    (heq : ω ^ 4 + (2 - Real.sqrt β) * ω ^ 2 + 1 = 0) : weakGammaG β ω = 0 := by
  have hden : 0 < 1 + ω ^ 2 := by positivity
  have hmul : (1 + ω ^ 2) * (ω ^ 2 * (-1 + Real.sqrt β / (1 + ω ^ 2)) - 1) =
      -(ω ^ 4 + (2 - Real.sqrt β) * ω ^ 2 + 1) := by field_simp; ring
  have hsub := one_sub_g_eq (β := β) hω₀
  rw [show ω ^ 2 * (-1 + Real.sqrt β / (1 + ω ^ 2)) = 1 by nlinarith only [hmul, heq, hden],
    Real.sqrt_one] at hsub; linarith only [hsub]

/-- Properties of `weakGammaU1` and `weakGammaU3` for `16 ≤ β`: ordering
`0 < u₁ ≤ u₂ ≤ u₃ < ω_max` (strict for `16 < β`), `g(u₁) = g(u₃) = 0`, and
`f(u₁) = f(u₃) = -2√β`. -/
theorem weakGammaU1_u3_props {β : ℝ} (hβ : 16 ≤ β) :
    0 < weakGammaU1 β ∧ weakGammaU1 β ≤ weakGammaU2 β ∧
      weakGammaU2 β ≤ weakGammaU3 β ∧ weakGammaU3 β < weakGammaOmegaMax β ∧
      (16 < β → weakGammaU1 β < weakGammaU2 β ∧ weakGammaU2 β < weakGammaU3 β) ∧
      weakGammaG β (weakGammaU1 β) = 0 ∧ weakGammaG β (weakGammaU3 β) = 0 ∧
      weakGammaF β (weakGammaU1 β) = -2 * Real.sqrt β ∧
      weakGammaF β (weakGammaU3 β) = -2 * Real.sqrt β := by
  have hβ1 : 1 < β := by linarith
  set s := Real.sqrt β; set r := Real.sqrt s; set q := Real.sqrt (s - 4)
  have hs4 : 4 ≤ s := le_sq_nn (Real.sqrt_nonneg β) (by rw [Real.sq_sqrt (by linarith)]; linarith)
  have hrsq : r ^ 2 = s := Real.sq_sqrt (by linarith)
  have hr2 : 2 ≤ r := le_sq_nn (Real.sqrt_nonneg s) (by rw [hrsq]; linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _; have hqsq : q ^ 2 = s - 4 := Real.sq_sqrt (by linarith)
  have hu1_pos : 0 < weakGammaU1 β := by
    rw [weakGammaU1_def]; change 0 < (r - q) / 2; nlinarith only [hrsq, hqsq, hq0, hr2]
  have hu2_pos := (weakGammaU2_bounds hβ1).1; have hu2_sq := sq_weakGammaU2 hβ1.le
  have hu3_pos : 0 < weakGammaU3 β := by
    rw [weakGammaU3_def]; change 0 < (r + q) / 2; linarith only [hr2, hq0]
  have hu1_sq : weakGammaU1 β ^ 2 = (s - 2 - r * q) / 2 := by
    rw [weakGammaU1_def]; change ((r - q) / 2) ^ 2 = _; linear_combination (hrsq + hqsq) / 4
  have hu3_sq : weakGammaU3 β ^ 2 = (s - 2 + r * q) / 2 := by
    rw [weakGammaU3_def]; change ((r + q) / 2) ^ 2 = _; linear_combination (hrsq + hqsq) / 4
  have hu1_le_u2 : weakGammaU1 β ≤ weakGammaU2 β := le_sq_nn hu2_pos.le (by
    rw [hu1_sq, hu2_sq, ← hrsq]
    nlinarith only [show r - 2 ≤ q by nlinarith only [hrsq, hqsq, hq0], hr2])
  have hu2_le_u3 : weakGammaU2 β ≤ weakGammaU3 β :=
    le_sq_nn hu3_pos.le (by rw [hu3_sq, hu2_sq, ← hrsq]; nlinarith only [hr2, hq0])
  have hu3_lt_max : weakGammaU3 β < weakGammaOmegaMax β := lt_sq_nn (weakGammaOmegaMax_pos hβ1).le
    (by rw [hu3_sq, sq_weakGammaOmegaMax hβ1.le]
        linarith only [(lt_sq_nn (by linarith : 0 ≤ s)
          (by rw [mul_pow, hrsq, hqsq]; nlinarith only [hs4]) : r * q < s)])
  have hstrict : 16 < β → weakGammaU1 β < weakGammaU2 β ∧ weakGammaU2 β < weakGammaU3 β :=
    fun h16 ↦ by
      have hs4' : 4 < s :=
        lt_sq_nn (Real.sqrt_nonneg β) (by rw [Real.sq_sqrt (by linarith)]; linarith)
      have hr2' : 2 < r := lt_sq_nn (Real.sqrt_nonneg s) (by rw [hrsq]; linarith)
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith only [hs4'])
      exact ⟨lt_sq_nn hu2_pos.le (by
          rw [hu1_sq, hu2_sq, ← hrsq]
          nlinarith only [show r - 2 < q by nlinarith only [hrsq, hqsq, hq_pos], hr2']),
        lt_sq_nn hu3_pos.le (by rw [hu3_sq, hu2_sq, ← hrsq]; nlinarith only [hr2', hq_pos])⟩
  have hsum : weakGammaU1 β ^ 2 + weakGammaU3 β ^ 2 = s - 2 := by rw [hu1_sq, hu3_sq]; ring
  have hprod2 : weakGammaU1 β ^ 2 * weakGammaU3 β ^ 2 = 1 := by
    rw [← mul_pow, show weakGammaU1 β * weakGammaU3 β = 1 by
      rw [weakGammaU1_def, weakGammaU3_def]; change ((r - q) / 2) * ((r + q) / 2) = 1
      linear_combination (hrsq - hqsq) / 4, one_pow]
  have hu1_max := hu1_le_u2.trans (hu2_le_u3.trans hu3_lt_max.le)
  have hg1 := g_zero_of_biquad hu1_pos.le
    (by linear_combination weakGammaU1 β ^ 2 * hsum - hprod2)
  have hg3 := g_zero_of_biquad hu3_pos.le
    (by linear_combination weakGammaU3 β ^ 2 * hsum - hprod2)
  refine ⟨hu1_pos, hu1_le_u2, hu2_le_u3, hu3_lt_max, hstrict, hg1, hg3,
    by rw [weakGammaF_eq_four_sq hβ1 hu1_pos.le hu1_max, hg1]; ring,
    by rw [weakGammaF_eq_four_sq hβ1 hu3_pos.le hu3_lt_max.le, hg3]; ring⟩

private lemma weakGammaG_ge_u2 {β ω : ℝ} (hβ : 1 < β) (hω₀ : 0 ≤ ω)
    (hω₁ : ω ≤ weakGammaOmegaMax β) : weakGammaG β (weakGammaU2 β) ≤ weakGammaG β ω := by
  have hbu := weakGammaU2_bounds hβ
  rcases lt_trichotomy ω (weakGammaU2 β) with hlt | rfl | hgt
  · exact (strictAntiOn_weakGammaG hβ ⟨hω₀, hlt.le⟩ ⟨hbu.1.le, le_rfl⟩ hlt).le
  · exact le_rfl
  · exact (strictMonoOn_weakGammaG hβ ⟨le_rfl, hbu.2.le⟩ ⟨hgt.le, hω₁⟩ hgt).le

/-- On `[0, ω_max]`, `weakGammaG β ω > 0` everywhere when `1 < β < 16`. -/
theorem weakGammaG_pos_of_lt_sixteen {β : ℝ} (hβ₁ : 1 < β) (hβ₁₆ : β < 16) :
    ∀ ω ∈ Icc 0 (weakGammaOmegaMax β), 0 < weakGammaG β ω := fun ω hω ↦ by
  have hs4 : Real.sqrt β < 4 :=
    lt_sq_nn (by norm_num) (by rw [Real.sq_sqrt (by linarith)]; linarith)
  have hr2 : Real.sqrt (Real.sqrt β) < 2 :=
    lt_sq_nn (by norm_num) (by rw [Real.sq_sqrt (Real.sqrt_nonneg β)]; linarith only [hs4])
  exact lt_of_lt_of_le (by rw [weakGammaG_u2 hβ₁]; linarith)
    (weakGammaG_ge_u2 hβ₁ hω.1 hω.2)

/-! ### 3. Case 1 Root Formulas (`ω_∓`, `v_∓`) and Exact Root Classification -/

/-- Outer smaller root `ω_-` for Case 1 (`\eqref{gray_region}`). -/
@[expose] noncomputable def weakGammaOmegaMinus (α β : ℝ) : ℝ :=
  Real.sqrt (-8 - α - Real.sqrt ((α - 2 * Real.sqrt β) *
    (16 + α - 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) +
    4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2)

/-- Definitional unfolding of `weakGammaOmegaMinus`. -/
lemma weakGammaOmegaMinus_def (α β : ℝ) : weakGammaOmegaMinus α β =
    Real.sqrt (-8 - α - Real.sqrt ((α - 2 * Real.sqrt β) *
      (16 + α - 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) +
      4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2) := rfl

/-- Outer larger root `ω_+` for Case 1 (`\eqref{gray_region}`). -/
@[expose] noncomputable def weakGammaOmegaPlus (α β : ℝ) : ℝ :=
  Real.sqrt (-8 - α + Real.sqrt ((α - 2 * Real.sqrt β) *
    (16 + α - 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) +
    4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2)

/-- Definitional unfolding of `weakGammaOmegaPlus`. -/
lemma weakGammaOmegaPlus_def (α β : ℝ) : weakGammaOmegaPlus α β =
    Real.sqrt (-8 - α + Real.sqrt ((α - 2 * Real.sqrt β) *
      (16 + α - 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) +
      4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2) := rfl

/-- Inner smaller root `v_-` for the Case 1 four-root region (`\eqref{pink_region}`). -/
@[expose] noncomputable def weakGammaVMinus (α β : ℝ) : ℝ :=
  Real.sqrt (-8 - α - Real.sqrt ((α - 2 * Real.sqrt β) *
    (16 + α + 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) -
    4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2)

/-- Definitional unfolding of `weakGammaVMinus`. -/
lemma weakGammaVMinus_def (α β : ℝ) : weakGammaVMinus α β =
    Real.sqrt (-8 - α - Real.sqrt ((α - 2 * Real.sqrt β) *
      (16 + α + 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) -
      4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2) := rfl

/-- Inner larger root `v_+` for the Case 1 four-root region (`\eqref{pink_region}`). -/
@[expose] noncomputable def weakGammaVPlus (α β : ℝ) : ℝ :=
  Real.sqrt (-8 - α + Real.sqrt ((α - 2 * Real.sqrt β) *
    (16 + α + 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) -
    4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2)

/-- Definitional unfolding of `weakGammaVPlus`. -/
lemma weakGammaVPlus_def (α β : ℝ) : weakGammaVPlus α β =
    Real.sqrt (-8 - α + Real.sqrt ((α - 2 * Real.sqrt β) *
      (16 + α + 8 * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) -
      4 * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2) := rfl

private lemma weakGammaQuad_eq {β c ω : ℝ} (hβ : 1 < β) (hω₀ : 0 ≤ ω)
    (hω₁ : ω ≤ weakGammaOmegaMax β) :
    (ω ^ 2) ^ 2 + (1 - Real.sqrt β + (1 - c) ^ 2) * ω ^ 2 + (1 - c) ^ 2 =
      (1 + ω ^ 2) * ((1 - c) ^ 2 - (1 - weakGammaG β ω) ^ 2) := by
  have hden : 0 < 1 + ω ^ 2 := by positivity
  have hsq : (1 - weakGammaG β ω) ^ 2 = ω ^ 2 * (-1 + Real.sqrt β / (1 + ω ^ 2)) := by
    rw [one_sub_g_eq hω₀]; exact Real.sq_sqrt (mul_nonneg (sq_nonneg ω) (rad_nn hβ.le hω₀ hω₁))
  rw [hsq]; field_simp; ring

private lemma weakGammaG_eq_iff_quad {β c ω : ℝ} (hβ : 1 < β) (hc : c ≤ 1)
    (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ weakGammaOmegaMax β) :
    weakGammaG β ω = c ↔
      (ω ^ 2) ^ 2 + (1 - Real.sqrt β + (1 - c) ^ 2) * ω ^ 2 + (1 - c) ^ 2 = 0 := by
  have h1ω : 0 < 1 + ω ^ 2 := by positivity
  have h1g : 0 ≤ 1 - weakGammaG β ω := by rw [one_sub_g_eq hω₀]; exact Real.sqrt_nonneg _
  rw [weakGammaQuad_eq hβ hω₀ hω₁, mul_eq_zero]
  refine ⟨fun hg ↦ Or.inr (by rw [hg, sub_self]), fun h ↦ h.elim
    (fun h0 ↦ by linarith only [h1ω, h0])
    (fun h0 ↦ by nlinarith only [h0, h1g, sub_nonneg.mpr hc])⟩

private lemma quad_roots_of_eval_neg (B C D : ℝ) {l m r : ℝ} (hC : 0 < C)
    (hD : D = 16 * (B ^ 2 - 4 * C)) (hl0 : 0 ≤ l) (hlm : l < m) (hmr : m < r)
    (hPl : 0 < l ^ 2 + B * l + C) (hPm : m ^ 2 + B * m + C < 0) (hPr : 0 < r ^ 2 + B * r + C) :
    0 < D ∧ 0 < (-4 * B - Real.sqrt D) ∧
      l < (-4 * B - Real.sqrt D) / 8 ∧ (-4 * B - Real.sqrt D) / 8 < m ∧
      m < (-4 * B + Real.sqrt D) / 8 ∧ (-4 * B + Real.sqrt D) / 8 < r ∧
      ∀ x : ℝ, x ^ 2 + B * x + C = 0 ↔
        x = (-4 * B - Real.sqrt D) / 8 ∨ x = (-4 * B + Real.sqrt D) / 8 := by
  have hdisc : 0 < B ^ 2 - 4 * C := by
    have : (2 * m + B) ^ 2 = 4 * (m ^ 2 + B * m + C) + (B ^ 2 - 4 * C) := by ring
    nlinarith only [this, hPm, sq_nonneg (2 * m + B)]
  have hDpos : 0 < D := by linarith only [hD, hdisc]
  set x1 := (-4 * B - Real.sqrt D) / 8; set x2 := (-4 * B + Real.sqrt D) / 8
  have hfact : ∀ x : ℝ, x ^ 2 + B * x + C = (x - x1) * (x - x2) := fun x ↦ by
    rw [show C = (16 * B ^ 2 - Real.sqrt D ^ 2) / 64 by rw [Real.sq_sqrt hDpos.le, hD]; ring]
    simp only [x1, x2]; ring
  have hx12 : x1 < x2 := by dsimp [x1, x2]; linarith only [Real.sqrt_pos.mpr hDpos]
  have hm_prod : (m - x1) * (m - x2) < 0 := hfact m ▸ hPm
  have hx1m : x1 < m := by nlinarith only [hm_prod, hx12]
  have hmx2 : m < x2 := by nlinarith only [hm_prod, hx12]
  have hx1_pos : 0 < x1 := by have h0 := hfact 0; nlinarith only [hC, h0, hl0, hlm, hmx2]
  refine ⟨hDpos, by dsimp [x1] at hx1_pos; linarith only [hx1_pos],
    by nlinarith only [hfact l ▸ hPl, hlm, hmx2], hx1m, hmx2,
    by nlinarith only [hfact r ▸ hPr, hmr, hx1m],
    fun x ↦ by rw [hfact x, mul_eq_zero, sub_eq_zero, sub_eq_zero]⟩

private noncomputable def wgRoot (s sg α β : ℝ) : ℝ :=
  Real.sqrt (-8 - α + sg * Real.sqrt ((α - 2 * Real.sqrt β) *
    (16 + α - 8 * s * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β)) +
    4 * s * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β) / (2 * Real.sqrt 2)

private lemma wgRoot_1m (α β : ℝ) : wgRoot 1 (-1) α β = weakGammaOmegaMinus α β := by
  rw [wgRoot, weakGammaOmegaMinus_def]; simp only [mul_one, neg_one_mul, ← sub_eq_add_neg]
private lemma wgRoot_1p (α β : ℝ) : wgRoot 1 1 α β = weakGammaOmegaPlus α β := by
  rw [wgRoot, weakGammaOmegaPlus_def]; simp only [mul_one, one_mul]
private lemma wgRoot_m1m (α β : ℝ) : wgRoot (-1) (-1) α β = weakGammaVMinus α β := by
  rw [wgRoot, weakGammaVMinus_def]
  simp only [mul_neg_one, neg_mul, sub_neg_eq_add, one_mul, ← sub_eq_add_neg]
private lemma wgRoot_m1p (α β : ℝ) : wgRoot (-1) 1 α β = weakGammaVPlus α β := by
  rw [wgRoot, weakGammaVPlus_def]
  simp only [mul_neg_one, neg_mul, sub_neg_eq_add, one_mul, ← sub_eq_add_neg]

private lemma branch_quad_coeffs {s α β : ℝ} (hs : s ^ 2 = 1) (hα : -2 * Real.sqrt β < α) :
    (-4 : ℝ) * (1 - Real.sqrt β +
        (1 - s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β)) ^ 2) =
      -8 - α + 4 * s * Real.sqrt (α + 2 * Real.sqrt β) + 2 * Real.sqrt β ∧
    16 * ((1 - Real.sqrt β +
          (1 - s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β)) ^ 2) ^ 2 -
        4 * (1 - s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β)) ^ 2) =
      (α - 2 * Real.sqrt β) *
        (16 + α - 8 * s * Real.sqrt (α + 2 * Real.sqrt β) - 2 * Real.sqrt β) := by
  set R := Real.sqrt (α + 2 * Real.sqrt β)
  have hsR2 : (s * R) ^ 2 = α + 2 * Real.sqrt β := by
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (by linarith)]
  rw [show (1 - s * (1 / 2 : ℝ) * R) ^ 2 = 1 - s * R + (α + 2 * Real.sqrt β) / 4 by
    linear_combination hsR2 / 4]
  exact ⟨by ring, by linear_combination 16 * hsR2⟩

private lemma weakGammaF_eq_iff_branches {α β ω : ℝ} (hβ : 1 < β) (hα : -2 * Real.sqrt β < α)
    (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ weakGammaOmegaMax β) :
    weakGammaF β ω = α ↔
      weakGammaG β ω = (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) ∨
        weakGammaG β ω = -(1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) := by
  rw [weakGammaF_eq_four_sq hβ hω₀ hω₁]
  have hRsq := Real.sq_sqrt (by linarith : 0 ≤ α + 2 * Real.sqrt β)
  have hdiff : 4 * weakGammaG β ω ^ 2 - 2 * Real.sqrt β - α =
      (2 * weakGammaG β ω - Real.sqrt (α + 2 * Real.sqrt β)) *
        (2 * weakGammaG β ω + Real.sqrt (α + 2 * Real.sqrt β)) := by linear_combination hRsq
  rw [← sub_eq_zero, hdiff, mul_eq_zero]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith only [h]

private lemma branch_roots_of_eval {s α β l r : ℝ} (hβ : 1 < β) (hs : s ^ 2 = 1)
    (hα₁ : -2 * Real.sqrt β < α) (hc1 : s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) < 1)
    (hl0 : 0 ≤ l) (hlm : l < weakGammaU2 β) (hmr : weakGammaU2 β < r)
    (hr_max : r ≤ weakGammaOmegaMax β)
    (hgl : s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) < weakGammaG β l)
    (hgm : weakGammaG β (weakGammaU2 β) < s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β))
    (hgr : s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) < weakGammaG β r) :
    l < wgRoot s (-1) α β ∧ wgRoot s (-1) α β < weakGammaU2 β ∧
      weakGammaU2 β < wgRoot s 1 α β ∧ wgRoot s 1 α β < r ∧
      ∀ ω ∈ Icc 0 (weakGammaOmegaMax β),
        weakGammaG β ω = s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) ↔
          ω = wgRoot s (-1) α β ∨ ω = wgRoot s 1 α β := by
  have hbu := weakGammaU2_bounds hβ
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = s * (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = 1 - Real.sqrt β + (1 - c) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = (1 - c) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = 16 * (B ^ 2 - 4 * C) := ⟨_, rfl⟩
  have hc1' : c < 1 := hc_def ▸ hc1; have hcoeffs := branch_quad_coeffs hs hα₁
  have hP : ∀ {ω : ℝ}, 0 ≤ ω → ω ≤ weakGammaOmegaMax β →
      0 ≤ 1 - weakGammaG β ω ∧ (ω ^ 2) ^ 2 + B * ω ^ 2 + C =
        (1 + ω ^ 2) * ((weakGammaG β ω - c) * ((1 - c) + (1 - weakGammaG β ω))) :=
    fun {ω} h0 h1 ↦ ⟨by rw [one_sub_g_eq h0]; exact Real.sqrt_nonneg _, by
      rw [hB_def, hC_def, weakGammaQuad_eq hβ h0 h1]; ring⟩
  have hpos : ∀ {ω : ℝ}, 0 ≤ ω → ω ≤ weakGammaOmegaMax β → c < weakGammaG β ω →
      0 < (ω ^ 2) ^ 2 + B * ω ^ 2 + C := fun {ω} h0 h1 hg ↦ by
    obtain ⟨h1g, hE⟩ := hP h0 h1; rw [hE]
    exact mul_pos (by positivity) (mul_pos (sub_pos.mpr hg)
      (add_pos_of_pos_of_nonneg (sub_pos.mpr hc1') h1g))
  rcases quad_roots_of_eval_neg B C D (hC_def ▸ sq_pos_of_pos (sub_pos.mpr hc1')) hD_def
      (sq_nonneg l) (pow_lt_pow_left₀ hlm hl0 (by norm_num))
      (pow_lt_pow_left₀ hmr hbu.1.le (by norm_num))
      (hpos hl0 (hlm.le.trans hbu.2.le) (hc_def ▸ hgl))
      (by obtain ⟨h1g, hE⟩ := hP hbu.1.le hbu.2.le; rw [hE]
          exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos
            (sub_neg.mpr (hc_def ▸ hgm)) (add_pos_of_pos_of_nonneg (sub_pos.mpr hc1') h1g)))
      (hpos (hl0.trans (hlm.trans hmr).le) hr_max (hc_def ▸ hgr)) with
    ⟨_, hnum1, hlx, hxm, hmx, hxr, hiff⟩
  have hwg : ∀ sg : ℝ,
      wgRoot s sg α β = Real.sqrt ((-4 * B + sg * Real.sqrt D) / 8) := fun sg ↦ by
    rw [wgRoot, Real.sqrt_div' _ (by norm_num),
      show Real.sqrt 8 = 2 * Real.sqrt 2 by rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)],
      hD_def, hB_def, hC_def, hc_def, hcoeffs.1, hcoeffs.2]
    exact congrArg (· / (2 * Real.sqrt 2)) (congrArg Real.sqrt (by ring))
  have hωm_nn : 0 ≤ wgRoot s (-1) α β := hwg (-1) ▸ Real.sqrt_nonneg _
  have hωp_nn : 0 ≤ wgRoot s 1 α β := hwg 1 ▸ Real.sqrt_nonneg _
  have hωm_sq : wgRoot s (-1) α β ^ 2 = (-4 * B - Real.sqrt D) / 8 := by
    rw [hwg, neg_one_mul, ← sub_eq_add_neg, Real.sq_sqrt (div_nonneg hnum1.le (by norm_num))]
  have hωp_sq : wgRoot s 1 α β ^ 2 = (-4 * B + Real.sqrt D) / 8 := by
    rw [hwg, one_mul, Real.sq_sqrt
      (div_nonneg (by linarith only [hnum1, Real.sqrt_nonneg D]) (by norm_num))]
  refine ⟨lt_sq_nn hωm_nn (hωm_sq.symm ▸ hlx), lt_sq_nn hbu.1.le (hωm_sq.symm ▸ hxm),
    lt_sq_nn hωp_nn (hωp_sq.symm ▸ hmx),
    lt_sq_nn (hl0.trans (hlm.trans hmr).le) (hωp_sq.symm ▸ hxr), fun ω hω ↦ ?_⟩
  rw [← hc_def, weakGammaG_eq_iff_quad hβ hc1'.le hω.1 hω.2, ← hB_def, ← hC_def, hiff (ω ^ 2),
    ← hωm_sq, ← hωp_sq]
  exact ⟨fun h ↦ h.imp (eq_sq_nn hω.1 hωm_nn) (eq_sq_nn hω.1 hωp_nn),
    fun h ↦ h.imp (congrArg (· ^ 2)) (congrArg (· ^ 2))⟩

private lemma outer_omega_roots {α β : ℝ} (hβ : 1 < β) (hα₁ : -2 * Real.sqrt β < α)
    (hα₂ : α < 4 - 2 * Real.sqrt β)
    (hgu2 : weakGammaG β (weakGammaU2 β) < (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β)) :
    0 < weakGammaOmegaMinus α β ∧ weakGammaOmegaMinus α β < weakGammaU2 β ∧
      weakGammaU2 β < weakGammaOmegaPlus α β ∧ weakGammaOmegaPlus α β < weakGammaOmegaMax β ∧
      ∀ ω ∈ Icc 0 (weakGammaOmegaMax β),
        weakGammaG β ω = (1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) ↔
          ω = weakGammaOmegaMinus α β ∨ ω = weakGammaOmegaPlus α β := by
  have hbu := weakGammaU2_bounds hβ
  have hR_lt2 : Real.sqrt (α + 2 * Real.sqrt β) < 2 :=
    lt_sq_nn (by norm_num) (by rw [Real.sq_sqrt (by linarith)]; linarith)
  have hg := branch_roots_of_eval hβ (s := 1) (α := α) (by norm_num) hα₁ (by linarith) le_rfl
    hbu.1 hbu.2 le_rfl (by rw [weakGammaG_zero]; linarith) (by simpa using hgu2)
    (by rw [weakGammaG_omegaMax hβ.le]; linarith)
  simpa only [one_mul, wgRoot_1m, wgRoot_1p] using hg

/-- Case 1 no-root region (`\eqref{region_above_parabola}`): for `1 < β < 16` and
`α < 2(8 - 8β^{1/4} + √β)` (in particular on `\eqref{region_above_parabola}` where `-2√β < α`),
`weakGammaF β ω ≠ α` on `[0, ω_max]`. -/
theorem weakGammaCase1_no_roots {α β : ℝ} (hβ₁ : 1 < β) (hβ₁₆ : β < 16)
    (hα₂ : α < 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β)) :
    ∀ ω ∈ Icc 0 (weakGammaOmegaMax β), weakGammaF β ω ≠ α := fun ω hω heq ↦ by
  have hbu := weakGammaU2_bounds hβ₁
  have hg_pos := weakGammaG_pos_of_lt_sixteen hβ₁ hβ₁₆ (weakGammaU2 β) ⟨hbu.1.le, hbu.2.le⟩
  have hf := weakGammaF_eq_four_sq hβ₁ hbu.1.le hbu.2.le
  rw [weakGammaF_u2 hβ₁] at hf; rw [weakGammaF_eq_four_sq hβ₁ hω.1 hω.2] at heq
  nlinarith only [hg_pos, weakGammaG_ge_u2 hβ₁ hω.1 hω.2, hf, heq, hα₂]

/-- Case 1 two-root (gray) region (`\eqref{gray_region}`): for `1 < β` and
`2(8 - 8β^{1/4} + √β) < α < 4 - 2√β` (automatically forcing `β < 81`), `weakGammaF β ω = α` on
`[0, ω_max]` has exact roots `0 < ω_- < u₂ < ω_+ < ω_max`. -/
theorem weakGammaCase1_gray_roots {α β : ℝ} (hβ₁ : 1 < β)
    (hα₁ : 2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β) < α)
    (hα₂ : α < 4 - 2 * Real.sqrt β) :
    0 < weakGammaOmegaMinus α β ∧ weakGammaOmegaMinus α β < weakGammaU2 β ∧
      weakGammaU2 β < weakGammaOmegaPlus α β ∧ weakGammaOmegaPlus α β < weakGammaOmegaMax β ∧
      ∀ ω ∈ Icc 0 (weakGammaOmegaMax β),
        weakGammaF β ω = α ↔
          ω = weakGammaOmegaMinus α β ∨ ω = weakGammaOmegaPlus α β := by
  have hbu := weakGammaU2_bounds hβ₁
  have hfu2 : 4 * weakGammaG β (weakGammaU2 β) ^ 2 - 2 * Real.sqrt β < α := by
    rw [← weakGammaF_eq_four_sq hβ₁ hbu.1.le hbu.2.le, weakGammaF_u2 hβ₁]; exact hα₁
  have hα_gt : -2 * Real.sqrt β < α := by
    nlinarith only [hfu2, sq_nonneg (weakGammaG β (weakGammaU2 β))]
  have hgu2_sq : weakGammaG β (weakGammaU2 β) ^ 2 <
      ((1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith only [hfu2]
  have hg := outer_omega_roots hβ₁ hα_gt hα₂ (lt_sq_nn (by positivity) hgu2_sq)
  refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, fun ω hω ↦ ?_⟩
  rw [weakGammaF_eq_iff_branches hβ₁ hα_gt hω.1 hω.2, hg.2.2.2.2 ω hω]
  exact ⟨fun h ↦ h.elim id fun h ↦ False.elim (by
    nlinarith only [weakGammaG_ge_u2 hβ₁ hω.1 hω.2, hgu2_sq, h,
      Real.sqrt_nonneg (α + 2 * Real.sqrt β)]), Or.inl⟩

/-- Case 1 four-root (pink) region (`\eqref{pink_region}`): for `16 < β` and
`-2√β < α < min (4 - 2√β) (2(8 - 8β^{1/4} + √β))`, `weakGammaF β ω = α` on `[0, ω_max]` has
exact roots `0 < ω_- < u₁ < v_- < u₂ < v_+ < u₃ < ω_+ < ω_max`. -/
theorem weakGammaCase1_pink_roots {α β : ℝ} (hβ : 16 < β) (hα₁ : -2 * Real.sqrt β < α)
    (hα₂ : α < min (4 - 2 * Real.sqrt β)
      (2 * (8 - 8 * Real.sqrt (Real.sqrt β) + Real.sqrt β))) :
    0 < weakGammaOmegaMinus α β ∧ weakGammaOmegaMinus α β < weakGammaU1 β ∧
      weakGammaU1 β < weakGammaVMinus α β ∧ weakGammaVMinus α β < weakGammaU2 β ∧
      weakGammaU2 β < weakGammaVPlus α β ∧ weakGammaVPlus α β < weakGammaU3 β ∧
      weakGammaU3 β < weakGammaOmegaPlus α β ∧ weakGammaOmegaPlus α β < weakGammaOmegaMax β ∧
      ∀ ω ∈ Icc 0 (weakGammaOmegaMax β),
        weakGammaF β ω = α ↔
          ω = weakGammaOmegaMinus α β ∨ ω = weakGammaVMinus α β ∨
            ω = weakGammaVPlus α β ∨ ω = weakGammaOmegaPlus α β := by
  have hβ1 : 1 < β := (by linarith); have hbu := weakGammaU2_bounds hβ1
  have hu13 := weakGammaU1_u3_props hβ.le; have hstrict := hu13.2.2.2.2.1 hβ
  have hR_pos : 0 < Real.sqrt (α + 2 * Real.sqrt β) := Real.sqrt_pos.mpr (by linarith)
  have hgu2_neg : weakGammaG β (weakGammaU2 β) < 0 := by
    have := strictAntiOn_weakGammaG hβ1 ⟨hu13.1.le, hstrict.1.le⟩ ⟨hbu.1.le, le_rfl⟩ hstrict.1
    linarith only [this, hu13.2.2.2.2.2.1]
  have hgu2_lt_neg : weakGammaG β (weakGammaU2 β) <
      -(1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β) := by
    have hsq : (-(1 / 2 : ℝ) * Real.sqrt (α + 2 * Real.sqrt β)) ^ 2 <
        weakGammaG β (weakGammaU2 β) ^ 2 := by
      rw [mul_pow, neg_sq, Real.sq_sqrt (by linarith)]
      linarith only [lt_of_lt_of_le hα₂ (min_le_right _ _), weakGammaF_u2 hβ1,
        weakGammaF_eq_four_sq hβ1 hbu.1.le hbu.2.le]
    nlinarith only [hsq, hgu2_neg, hR_pos]
  have hω := outer_omega_roots hβ1 hα₁ (lt_of_lt_of_le hα₂ (min_le_left _ _))
    (by linarith only [hgu2_neg, hR_pos])
  have hv := branch_roots_of_eval hβ1 (s := -1) (α := α) (by norm_num) hα₁ (by linarith)
    hu13.1.le hstrict.1 hstrict.2 hu13.2.2.2.1.le (by rw [hu13.2.2.2.2.2.1]; linarith)
    (by simpa [neg_mul] using hgu2_lt_neg) (by rw [hu13.2.2.2.2.2.2.1]; linarith)
  simp only [neg_mul, one_mul, wgRoot_m1m, wgRoot_m1p] at hv
  have hg_ωm := (hω.2.2.2.2 _ ⟨hω.1.le, hω.2.1.le.trans hbu.2.le⟩).mpr (Or.inl rfl)
  have hg_ωp := (hω.2.2.2.2 _ ⟨hbu.1.le.trans hω.2.2.1.le, hω.2.2.2.1.le⟩).mpr (Or.inr rfl)
  have hωm_lt_u1 : weakGammaOmegaMinus α β < weakGammaU1 β := lt_of_not_ge fun hle ↦ by
    linarith only [(strictAntiOn_weakGammaG hβ1).antitoneOn ⟨hu13.1.le, hstrict.1.le⟩
      ⟨hω.1.le, hω.2.1.le⟩ hle, hg_ωm, hu13.2.2.2.2.2.1, hR_pos]
  have hu3_lt_ωp : weakGammaU3 β < weakGammaOmegaPlus α β := lt_of_not_ge fun hle ↦ by
    linarith only [(strictMonoOn_weakGammaG hβ1).monotoneOn ⟨hω.2.2.1.le, hω.2.2.2.1.le⟩
      ⟨hstrict.2.le, hu13.2.2.2.1.le⟩ hle, hg_ωp, hu13.2.2.2.2.2.2.1, hR_pos]
  refine ⟨hω.1, hωm_lt_u1, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hu3_lt_ωp, hω.2.2.2.1,
    fun ω hω_mem ↦ ?_⟩
  rw [weakGammaF_eq_iff_branches hβ1 hα₁ hω_mem.1 hω_mem.2, neg_mul, hω.2.2.2.2 ω hω_mem,
    hv.2.2.2.2 ω hω_mem]; tauto

/-! ### 4. Case 2 (`β < α² / 4`, `α < 2`): No-Root, Cyan 2-Root, and 4-Root Regions -/

/-- Smaller Case 2 critical frequency `ω_-` (`A = |α - √(α² - 4β)| > 8`,
`\eqref{cyan_region}`). -/
@[expose] noncomputable def weakGammaCyanMinus (A : ℝ) : ℝ :=
  (-Real.sqrt (-8 + A) + Real.sqrt A) / (2 * Real.sqrt 2)

/-- Definitional unfolding of `weakGammaCyanMinus`. -/
lemma weakGammaCyanMinus_def (A : ℝ) :
    weakGammaCyanMinus A = (-Real.sqrt (-8 + A) + Real.sqrt A) / (2 * Real.sqrt 2) := rfl

/-- Larger Case 2 critical frequency `ω_+` (`A = |α - √(α² - 4β)| > 8`,
`\eqref{cyan_region}`). -/
@[expose] noncomputable def weakGammaCyanPlus (A : ℝ) : ℝ :=
  (Real.sqrt (-8 + A) + Real.sqrt A) / (2 * Real.sqrt 2)

/-- Definitional unfolding of `weakGammaCyanPlus`. -/
lemma weakGammaCyanPlus_def (A : ℝ) :
    weakGammaCyanPlus A = (Real.sqrt (-8 + A) + Real.sqrt A) / (2 * Real.sqrt 2) := rfl

/-- No real solutions to `(ω / (ω² + 1))² = 2 / A` when `0 < A < 8`. -/
theorem weakGammaCase2_no_roots_of_lt_eight {A : ℝ} (hA0 : 0 < A) (hA8 : A < 8) :
    ∀ ω : ℝ, (ω / (ω ^ 2 + 1)) ^ 2 ≠ 2 / A := fun ω heq ↦ by
  have hle : (ω / (ω ^ 2 + 1)) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg (ω ^ 2 - 1)]
  have hgt : 1 / 4 < 2 / A := by rw [div_lt_div_iff₀ (by norm_num) hA0]; linarith only [hA8]
  linarith only [hle, hgt, heq]

/-- Characterization of `|α - √(α² - 4β)| < 8` in `α < 2`, `α - 1 < β < α² / 4`
(`\eqref{region_below_parabola}`). -/
theorem case2_no_root_region_iff {α β : ℝ} (hα : α < 2) (hβ₁ : α - 1 < β)
    (hβ₂ : β < α ^ 2 / 4) :
    |α - Real.sqrt (α ^ 2 - 4 * β)| < 8 ↔ -8 < α ∧ -16 - 4 * α < β := by
  have hd_pos : 0 < Real.sqrt (α ^ 2 - 4 * β) := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : Real.sqrt (α ^ 2 - 4 * β) ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [abs_of_neg (by linarith), neg_sub]
    refine ⟨fun hlt ↦ ⟨by linarith, by nlinarith only [hlt, hd_pos, hd_sq]⟩, fun ⟨_, hβ16⟩ ↦
      by linarith [lt_sq_nn (by linarith : 0 ≤ 8 + α) (by rw [hd_sq]; nlinarith only [hβ16])]⟩
  · have hlt8 : |α - Real.sqrt (α ^ 2 - 4 * β)| < 8 := by
      rcases le_or_gt 0 β with hβ0 | hβ0
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_sq_nn hα0.le (by rw [hd_sq]; linarith)))]; linarith
      · rw [abs_of_neg (sub_neg.mpr (lt_sq_nn hd_pos.le (by rw [hd_sq]; linarith))), neg_sub]
        linarith [lt_sq_nn (by linarith : 0 ≤ 2 - α) (by rw [hd_sq]; linarith)]
    exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ hlt8⟩

/-- In the Case 2 no-root region, the second root parameter `|α + √(α² - 4β)| < 8` also holds. -/
lemma case2_no_root_region_both_lt_eight {α β : ℝ} (hα : α < 2) (hβ₁ : α - 1 < β)
    (hβ₂ : β < α ^ 2 / 4) (hα8 : -8 < α) (hβ16 : -16 - 4 * α < β) :
    |α - Real.sqrt (α ^ 2 - 4 * β)| < 8 ∧ |α + Real.sqrt (α ^ 2 - 4 * β)| < 8 := by
  have hd_lt : Real.sqrt (α ^ 2 - 4 * β) < 2 - α :=
    lt_sq_nn (by linarith) (by rw [Real.sq_sqrt (by linarith)]; linarith)
  exact ⟨(case2_no_root_region_iff hα hβ₁ hβ₂).mpr ⟨hα8, hβ16⟩,
    abs_lt.mpr ⟨by linarith [Real.sqrt_nonneg (α ^ 2 - 4 * β)], by linarith⟩⟩

/-- Bounds and reciprocal identity for `weakGammaCyanMinus A` and `weakGammaCyanPlus A`
when `8 < A`. -/
theorem weakGammaCyan_bounds {A : ℝ} (hA : 8 < A) :
    0 < weakGammaCyanMinus A ∧ weakGammaCyanMinus A < 1 ∧ 1 < weakGammaCyanPlus A ∧
      weakGammaCyanMinus A * weakGammaCyanPlus A = 1 := by
  have hAsq := Real.sq_sqrt (by linarith : 0 ≤ A)
  have hqsq := Real.sq_sqrt (by linarith : 0 ≤ -8 + A)
  have hq_lt_A : Real.sqrt (-8 + A) < Real.sqrt A :=
    lt_sq_nn (Real.sqrt_nonneg A) (by rw [hqsq, hAsq]; linarith)
  have hprod : weakGammaCyanMinus A * weakGammaCyanPlus A = 1 := by
    rw [weakGammaCyanMinus_def, weakGammaCyanPlus_def]; field_simp
    linear_combination hAsq - hqsq - 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hm_pos : 0 < weakGammaCyanMinus A := by
    rw [weakGammaCyanMinus_def]; exact div_pos (by linarith) (by positivity)
  have hm_lt_p : weakGammaCyanMinus A < weakGammaCyanPlus A := by
    rw [weakGammaCyanMinus_def, weakGammaCyanPlus_def]
    gcongr; linarith [Real.sqrt_pos.mpr (by linarith : 0 < -8 + A)]
  exact ⟨hm_pos, by nlinarith only [hm_pos, hm_lt_p, hprod],
    by nlinarith only [hm_pos, hm_lt_p, hprod], hprod⟩

/-- Exact positive root characterization `\eqref{cyan_region}` of `(ω / (ω² + 1))² = 2 / A`
for `8 < A`. -/
theorem weakGammaCase2_roots_iff {A ω : ℝ} (hA : 8 < A) (hω : 0 < ω) :
    (ω / (ω ^ 2 + 1)) ^ 2 = 2 / A ↔ ω = weakGammaCyanMinus A ∨ ω = weakGammaCyanPlus A := by
  have hA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by linarith)
  have hAsq := Real.sq_sqrt (by linarith : 0 ≤ A); have h2sq : Real.sqrt 2 ^ 2 = 2 := by simp
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_eq : (ω / (ω ^ 2 + 1)) ^ 2 = 2 / A ↔
      Real.sqrt 2 * (ω * ω) + (-Real.sqrt A) * ω + Real.sqrt 2 = 0 := by
    rw [show 2 / A = (Real.sqrt 2 / Real.sqrt A) ^ 2 by rw [div_pow, h2sq, hAsq]]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := eq_sq_nn (by positivity) (by positivity) h
      rw [div_eq_div_iff (by positivity) hA_pos.ne'] at h1; linear_combination -h1
    · rw [show ω / (ω ^ 2 + 1) = Real.sqrt 2 / Real.sqrt A by
        rw [div_eq_div_iff (by positivity) hA_pos.ne']; linarith only [h]]
  have hdisc : discrim (Real.sqrt 2) (-Real.sqrt A) (Real.sqrt 2) =
      Real.sqrt (-8 + A) * Real.sqrt (-8 + A) := by
    rw [discrim, ← sq, Real.sq_sqrt (by linarith : 0 ≤ -8 + A), neg_sq, hAsq,
      show 4 * Real.sqrt 2 * Real.sqrt 2 = 4 * Real.sqrt 2 ^ 2 by ring, h2sq]; ring
  rw [hsq_eq, quadratic_eq_zero_iff h2_pos.ne' hdisc, neg_neg, weakGammaCyanMinus_def,
    weakGammaCyanPlus_def]
  constructor <;> rintro (h | h) <;> [right; left; right; left] <;> rw [h] <;> ring

private lemma weakGammaCyanMinus_strictAnti {A₂ A₁ : ℝ} (hA₂ : 8 < A₂) (hlt : A₂ < A₁) :
    weakGammaCyanMinus A₁ < weakGammaCyanMinus A₂ := by
  have hinv : ∀ A : ℝ, 8 < A →
      weakGammaCyanMinus A = (4 / Real.sqrt 2) / (Real.sqrt A + Real.sqrt (-8 + A)) :=
    fun A hA ↦ by
      have hs : 0 < Real.sqrt A + Real.sqrt (-8 + A) := by positivity
      have h2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
      rw [weakGammaCyanMinus_def, div_eq_div_iff (by positivity) hs.ne',
        show (-Real.sqrt (-8 + A) + Real.sqrt A) * (Real.sqrt A + Real.sqrt (-8 + A)) = 8 by
          linear_combination Real.sq_sqrt (by linarith : 0 ≤ A) -
            Real.sq_sqrt (by linarith : 0 ≤ -8 + A)]
      field_simp; ring
  rw [hinv A₁ (hA₂.trans hlt), hinv A₂ hA₂]
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add (Real.sqrt_lt_sqrt (by linarith) hlt)
      (Real.sqrt_lt_sqrt (by linarith) (by linarith)))

/-- Four-root Case 2 subcase (`α < -8`, `-16 - 4α < β < α² / 4`): both
`A₁ = |α - √(α² - 4β)|` and `A₂ = |α + √(α² - 4β)|` exceed `8`, giving four strictly ordered
positive roots `0 < ω_{1,-} < ω_{2,-} < 1 < ω_{2,+} < ω_{1,+}`. -/
theorem weakGammaCase2_four_roots {α β : ℝ} (hα : α < -8) (hβ₁ : -16 - 4 * α < β)
    (hβ₂ : β < α ^ 2 / 4) :
    let A₁ := |α - Real.sqrt (α ^ 2 - 4 * β)|
    let A₂ := |α + Real.sqrt (α ^ 2 - 4 * β)|
    8 < A₂ ∧ A₂ < A₁ ∧
      0 < weakGammaCyanMinus A₁ ∧ weakGammaCyanMinus A₁ < weakGammaCyanMinus A₂ ∧
      weakGammaCyanMinus A₂ < 1 ∧ 1 < weakGammaCyanPlus A₂ ∧
      weakGammaCyanPlus A₂ < weakGammaCyanPlus A₁ ∧
      (weakGammaCyanMinus A₁ / (weakGammaCyanMinus A₁ ^ 2 + 1)) ^ 2 = 2 / A₁ ∧
      (weakGammaCyanPlus A₁ / (weakGammaCyanPlus A₁ ^ 2 + 1)) ^ 2 = 2 / A₁ ∧
      (weakGammaCyanMinus A₂ / (weakGammaCyanMinus A₂ ^ 2 + 1)) ^ 2 = 2 / A₂ ∧
      (weakGammaCyanPlus A₂ / (weakGammaCyanPlus A₂ ^ 2 + 1)) ^ 2 = 2 / A₂ := by
  set d := Real.sqrt (α ^ 2 - 4 * β)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
  have hd_lt8 : d < -α - 8 := lt_sq_nn (by linarith) (by rw [hd_sq]; linarith)
  have hA₂_gt8 : 8 < |α + d| := by rw [abs_of_neg (by linarith)]; linarith
  have hA₂_lt_A₁ : |α + d| < |α - d| := by
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  have hA₁_gt8 := hA₂_gt8.trans hA₂_lt_A₁
  set A₁ := |α - d|; set A₂ := |α + d|
  have hb₁ := weakGammaCyan_bounds hA₁_gt8; have hb₂ := weakGammaCyan_bounds hA₂_gt8
  have hm_lt := weakGammaCyanMinus_strictAnti hA₂_gt8 hA₂_lt_A₁
  exact ⟨hA₂_gt8, hA₂_lt_A₁, hb₁.1, hm_lt, hb₂.2.1, hb₂.2.2.1,
    by nlinarith only [hb₁.1, hb₂.1, hb₁.2.2.1, hb₂.2.2.1, hb₁.2.2.2, hb₂.2.2.2, hm_lt],
    (weakGammaCase2_roots_iff hA₁_gt8 hb₁.1).mpr (Or.inl rfl),
    (weakGammaCase2_roots_iff hA₁_gt8 (lt_trans zero_lt_one hb₁.2.2.1)).mpr (Or.inr rfl),
    (weakGammaCase2_roots_iff hA₂_gt8 hb₂.1).mpr (Or.inl rfl),
    (weakGammaCase2_roots_iff hA₂_gt8 (lt_trans zero_lt_one hb₂.2.2.1)).mpr (Or.inr rfl)⟩

/-- Explicit non-vacuity witness `(α, β) = (-12, 35)` for the four-root Case 2 subregion. -/
theorem weakGammaCase2_four_roots_witness :
    ∃ α β : ℝ, α < -8 ∧ -16 - 4 * α < β ∧ β < α ^ 2 / 4 ∧
      8 < |α + Real.sqrt (α ^ 2 - 4 * β)| ∧
      |α + Real.sqrt (α ^ 2 - 4 * β)| < |α - Real.sqrt (α ^ 2 - 4 * β)| ∧
      0 < weakGammaCyanMinus |α - Real.sqrt (α ^ 2 - 4 * β)| ∧
      weakGammaCyanMinus |α - Real.sqrt (α ^ 2 - 4 * β)| <
        weakGammaCyanMinus |α + Real.sqrt (α ^ 2 - 4 * β)| ∧
      weakGammaCyanMinus |α + Real.sqrt (α ^ 2 - 4 * β)| < 1 ∧
      1 < weakGammaCyanPlus |α + Real.sqrt (α ^ 2 - 4 * β)| ∧
      weakGammaCyanPlus |α + Real.sqrt (α ^ 2 - 4 * β)| <
        weakGammaCyanPlus |α - Real.sqrt (α ^ 2 - 4 * β)| := by
  have h := weakGammaCase2_four_roots (by norm_num : (-12 : ℝ) < -8)
    (by norm_num : -16 - 4 * (-12 : ℝ) < 35) (by norm_num)
  exact ⟨-12, 35, by norm_num, by norm_num, by norm_num,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

end Papers.arxiv_2307_06628
