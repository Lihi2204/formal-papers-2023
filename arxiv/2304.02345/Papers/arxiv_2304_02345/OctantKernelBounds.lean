module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.FoschiIdentity
public import Papers.arxiv_2304_02345.PlancherelSymmetrization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Octant Kernel Bounds

Localization half-width `epsilonPrime` and the pointwise 8-sign octant average upper bound
(`radialKernelWeight_octant_avg_le`) needed for localized Step 5 (`\eqref{eq step5}`, Section 2,
lines 149–158) of Lars Becker, *Sharp Fourier extension for functions with localized support on
the circle* (`arXiv:2304.02345`).

## Main declarations

- `Papers.arxiv_2304_02345.epsilonPrime`
- `Papers.arxiv_2304_02345.radialKernelWeight_octant_avg_le`

## Source correspondence

In `main.tex`:
- Section 1 (line 100): `epsilonPrime`.
- Section 2 (`\eqref{eq step5}`, line 155): `radialKernelWeight_octant_avg_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02345

/-! ### Localization Radius `ε'` and Octant Kernel Bounds -/

/-- Localization half-width `ε' = √(3 / 8) * ε` for antipodal intervals on the circle. -/
noncomputable def epsilonPrime (ε : ℝ) : ℝ :=
  Real.sqrt (3 / 8) * ε

/-- Definitional expansion of `epsilonPrime`. -/
theorem epsilonPrime_def (ε : ℝ) : epsilonPrime ε = Real.sqrt (3 / 8) * ε := by rfl

/-- `epsilonPrime ε` is nonnegative when `0 ≤ ε`. -/
lemma epsilonPrime_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ epsilonPrime ε := by
  rw [epsilonPrime_def]
  exact mul_nonneg (Real.sqrt_nonneg _) hε

/-- `epsilonPrime ε` is strictly positive when `0 < ε`. -/
lemma epsilonPrime_pos {ε : ℝ} (hε : 0 < ε) : 0 < epsilonPrime ε := by
  rw [epsilonPrime_def]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hε

/-- Square identity `(epsilonPrime ε) ^ 2 = (3 / 8) * ε ^ 2`. -/
lemma epsilonPrime_sq (ε : ℝ) : epsilonPrime ε ^ 2 = (3 / 8) * ε ^ 2 := by
  rw [epsilonPrime_def, mul_pow, Real.sq_sqrt (by norm_num)]

private lemma radialKernelWeight_aligned_le {a b c : ℝ}
    (ha : |a| ≤ epsilonPrime (1 / 20)) (hb : |b| ≤ epsilonPrime (1 / 20))
    (hc : |c| ≤ epsilonPrime (1 / 20)) :
    radialKernelWeight ‖sumThree ![a, b, c]‖ ≤ 2909 / 100 := by
  have heps2 : epsilonPrime (1 / 20) ^ 2 = 3 / 3200 := by
    rw [epsilonPrime_sq]; norm_num
  have hdiff_ab : |a - b| ≤ 2 * epsilonPrime (1 / 20) := (abs_sub a b).trans (by linarith)
  have hdiff_bc : |b - c| ≤ 2 * epsilonPrime (1 / 20) := (abs_sub b c).trans (by linarith)
  have hdiff_ac : |a - c| ≤ 2 * epsilonPrime (1 / 20) := (abs_sub a c).trans (by linarith)
  have hcos_lb : ∀ u : ℝ, |u| ≤ 2 * epsilonPrime (1 / 20) → 1 - 6 / 3200 ≤ Real.cos u := by
    intro u hu
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
    have h2 : u ^ 2 ≤ 4 * epsilonPrime (1 / 20) ^ 2 := by
      have : |u| ^ 2 ≤ (2 * epsilonPrime (1 / 20)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hu 2
      nlinarith [sq_abs u]
    linarith
  have hsq_eq : ‖sumThree ![a, b, c]‖ ^ 2 =
      3 + 2 * Real.cos (a - b) + 2 * Real.cos (b - c) + 2 * Real.cos (a - c) := by
    rw [← weightA_def, weightA_eq_cos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Real.cos_neg (c - a), neg_sub]
  have hsq_ge : 9 - 36 / 3200 ≤ ‖sumThree ![a, b, c]‖ ^ 2 := by
    linarith [hcos_lb (a - b) hdiff_ab, hcos_lb (b - c) hdiff_bc, hcos_lb (a - c) hdiff_ac]
  have hsq_le : ‖sumThree ![a, b, c]‖ ^ 2 ≤ 9 := by
    linarith [Real.cos_le_one (a - b), Real.cos_le_one (b - c), Real.cos_le_one (a - c)]
  set r := ‖sumThree ![a, b, c]‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr_ge : 2998 / 1000 ≤ r := by nlinarith
  have hr_le : r ≤ 3 := by nlinarith
  rw [radialKernelWeight_def]
  rcases eq_or_lt_of_le hr_le with hr3_eq | hr3
  · rw [hr3_eq]; simp [rhoFormula_def]; norm_num
  · have hr1 : 1 < r := by linarith
    have hrho := rhoFormula_le_of_gt_one hr1 hr3
    have hprod : (346 / 100 : ℝ) ^ 2 ≤ (r - 1) * (3 + r) := by nlinarith
    have hsqrt_ge : 346 / 100 ≤ Real.sqrt ((r - 1) * (3 + r)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 346 / 100)]
      exact Real.sqrt_le_sqrt hprod
    have hden_ge : (1998 / 1000) * (346 / 100) ≤ (r - 1) * Real.sqrt ((r - 1) * (3 + r)) :=
      mul_le_mul (by linarith) hsqrt_ge (by norm_num) (by linarith)
    have hnum_le : 8 * Real.pi ≤ 8 * (31416 / 10000) := by
      linarith [Real.pi_lt_d4]
    have hrho_le : rhoFormula r ≤ (8 * (31416 / 10000)) / ((1998 / 1000) * (346 / 100)) :=
      hrho.trans (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge)
    have hsq1_nn : 0 ≤ r ^ 2 - 1 := by nlinarith
    have hsq1_le : r ^ 2 - 1 ≤ 8 := by linarith
    calc
      (r ^ 2 - 1) * rhoFormula r ≤ 8 * ((8 * (31416 / 10000)) / ((1998 / 1000) * (346 / 100))) :=
        mul_le_mul hsq1_le hrho_le (rhoFormula_nonneg r) (by norm_num)
      _ ≤ 2909 / 100 := by norm_num

private lemma sqrt_mul_neg_log_le_two {t : ℝ} (ht0 : 0 < t) :
    Real.sqrt t * (-Real.log t) ≤ 2 := by
  have h1 : -Real.log t = 2 * Real.log (Real.sqrt t)⁻¹ := by
    rw [Real.log_inv, Real.log_sqrt ht0.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht0))
  have h3 : Real.sqrt t * ((Real.sqrt t)⁻¹ - 1) ≤ 1 := by
    rw [mul_sub, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht0).ne', mul_one]
    linarith [Real.sqrt_nonneg t]
  have h4 : Real.sqrt t * Real.log (Real.sqrt t)⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg t)).trans h3
  have h5 : Real.sqrt t * (-Real.log t) = 2 * (Real.sqrt t * Real.log (Real.sqrt t)⁻¹) := by
    rw [h1]; ring
  linarith

private lemma fourth_root_mul_neg_log_le_four {t : ℝ} (ht0 : 0 < t) :
    Real.sqrt (Real.sqrt t) * (-Real.log t) ≤ 4 := by
  have hst0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have h1 : Real.sqrt (Real.sqrt t) * (-Real.log t) =
      2 * (Real.sqrt (Real.sqrt t) * (-Real.log (Real.sqrt t))) := by
    rw [Real.log_sqrt ht0.le]; ring
  linarith [sqrt_mul_neg_log_le_two hst0]

private lemma radialKernelWeight_mixed_le {a b c : ℝ}
    (ha : |a| ≤ epsilonPrime (1 / 20)) (hb : |b| ≤ epsilonPrime (1 / 20))
    (hc : |c| ≤ epsilonPrime (1 / 20)) :
    radialKernelWeight ‖sumThree ![a, b, c + Real.pi]‖ ≤ 45 / 100 := by
  have heps2 : epsilonPrime (1 / 20) ^ 2 = 3 / 3200 := by
    rw [epsilonPrime_sq]; norm_num
  have hdiff_ab : |a - b| ≤ 2 * epsilonPrime (1 / 20) := (abs_sub a b).trans (by linarith)
  have hdiff_bc : |b - c| ≤ 2 * epsilonPrime (1 / 20) := (abs_sub b c).trans (by linarith)
  have hdiff_ac : |a - c| ≤ 2 * epsilonPrime (1 / 20) := (abs_sub a c).trans (by linarith)
  have hcos_lb : ∀ u : ℝ, |u| ≤ 2 * epsilonPrime (1 / 20) → 1 - 6 / 3200 ≤ Real.cos u := by
    intro u hu
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
    have h2 : u ^ 2 ≤ 4 * epsilonPrime (1 / 20) ^ 2 := by
      have : |u| ^ 2 ≤ (2 * epsilonPrime (1 / 20)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hu 2
      nlinarith [sq_abs u]
    linarith
  have hsq_eq : ‖sumThree ![a, b, c + Real.pi]‖ ^ 2 =
      3 + 2 * Real.cos (a - b) - 2 * Real.cos (b - c) - 2 * Real.cos (a - c) := by
    rw [← weightA_def, weightA_eq_cos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_add_eq_sub_sub, Real.cos_sub_pi]
    rw [show c + Real.pi - a = -(a - c) + Real.pi by ring, Real.cos_add_pi, Real.cos_neg]
    ring
  have hsq_ge : 1 - 12 / 3200 ≤ ‖sumThree ![a, b, c + Real.pi]‖ ^ 2 := by
    linarith [hcos_lb (a - b) hdiff_ab, Real.cos_le_one (b - c), Real.cos_le_one (a - c)]
  have hsq_le : ‖sumThree ![a, b, c + Real.pi]‖ ^ 2 ≤ 1 + 24 / 3200 := by
    linarith [Real.cos_le_one (a - b), hcos_lb (b - c) hdiff_bc, hcos_lb (a - c) hdiff_ac]
  set r := ‖sumThree ![a, b, c + Real.pi]‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr_ge : 99 / 100 ≤ r := by nlinarith
  have hr_le : r ≤ 101 / 100 := by nlinarith
  rw [radialKernelWeight_def]
  rcases ne_or_eq r 1 with hr1 | hr1_eq
  · set t := |r - 1|
    have ht0 : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hr1)
    have ht_le : t ≤ 4 / 1000 := by
      have h1 : |r ^ 2 - 1| ≤ 24 / 3200 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |r ^ 2 - 1| = (r + 1) * t := by
        rw [show r ^ 2 - 1 = (r + 1) * (r - 1) by ring, abs_mul, abs_of_pos (by linarith)]
      nlinarith
    have hasy := asymptotics_rhoFormula (by linarith : |r - 1| ≤ 1 / 10) hr1
    rw [abs_sub_comm 1 r] at hasy
    have hrho_le : rhoFormula r ≤
        -6 * Real.log t + 12 * Real.log 2 - 22 * t * Real.log t + 23 * t := by
      linarith [(abs_le.mp hasy).2]
    have ht_log_nn : 0 ≤ t * (-Real.log t) :=
      mul_nonneg ht0.le (neg_nonneg.mpr (Real.log_nonpos ht0.le (by linarith)))
    have hlog2_lt : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
    have ht_log_sharp : t * (-Real.log t) ≤ 28 / 1000 := by
      rcases le_or_gt t (1 / 1000) with ht_small | ht_mid
      · have h4_log := fourth_root_mul_neg_log_le_four ht0
        have hst_le : Real.sqrt t ≤ 32 / 1000 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32 / 1000)]
          exact Real.sqrt_le_sqrt (by linarith)
        have h4_le : Real.sqrt (Real.sqrt t) ≤ 18 / 100 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18 / 100)]
          exact Real.sqrt_le_sqrt (by linarith)
        have heq : t * (-Real.log t) =
            Real.sqrt t *
              (Real.sqrt (Real.sqrt t) * (Real.sqrt (Real.sqrt t) * (-Real.log t))) := by
          rw [← mul_assoc (Real.sqrt (Real.sqrt t)), Real.mul_self_sqrt (Real.sqrt_nonneg t),
            ← mul_assoc, Real.mul_self_sqrt ht0.le]
        rw [heq]
        have h1 : Real.sqrt (Real.sqrt t) * (Real.sqrt (Real.sqrt t) * (-Real.log t)) ≤
            (18 / 100) * 4 :=
          mul_le_mul h4_le h4_log (mul_nonneg (Real.sqrt_nonneg _)
            (neg_nonneg.mpr (Real.log_nonpos ht0.le (by linarith)))) (by norm_num)
        nlinarith [Real.sqrt_nonneg t]
      · have hlog1000 : Real.log 1000 < 7 := by
          have h1000 : (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
          have hle := Real.log_le_log (by norm_num) h1000
          rw [Real.log_pow] at hle
          push_cast at hle; linarith
        have hneg_log : -Real.log t ≤ 7 := by
          have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 1000) ht_mid.le
          rw [one_div, Real.log_inv] at h1
          linarith
        nlinarith
    have htrho : t * rhoFormula r ≤
        6 * (28 / 1000) + 12 * (7 / 10) * (4 / 1000) +
          22 * (4 / 1000) * (28 / 1000) + 23 * (4 / 1000) ^ 2 := by
      have h1 : t * rhoFormula r ≤ 6 * (t * (-Real.log t)) + 12 * Real.log 2 * t +
          22 * t * (t * (-Real.log t)) + 23 * t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hrho_le ht0.le]
      nlinarith [sq_nonneg t]
    have habs_le : |(r ^ 2 - 1) * rhoFormula r| ≤ 45 / 100 := by
      rw [abs_mul, abs_of_nonneg (rhoFormula_nonneg r),
        show |r ^ 2 - 1| = (r + 1) * t by
          rw [show r ^ 2 - 1 = (r + 1) * (r - 1) by ring, abs_mul, abs_of_pos (by linarith)],
        mul_assoc]
      have hmul : (r + 1) * (t * rhoFormula r) ≤
          (201 / 100) * (6 * (28 / 1000) + 12 * (7 / 10) * (4 / 1000) +
            22 * (4 / 1000) * (28 / 1000) + 23 * (4 / 1000) ^ 2) :=
        mul_le_mul (by linarith) htrho (mul_nonneg ht0.le (rhoFormula_nonneg r)) (by norm_num)
      linarith
    exact (le_abs_self _).trans habs_le
  · rw [hr1_eq]; norm_num

/-- **8-sign octant average bound**: for `ε ≤ 1 / 20` and `(θ₀, θ₁, θ₂) ∈ [-ε', ε']³`, the
average of `radialKernelWeight ‖±ω(θ₀) ± ω(θ₁) ± ω(θ₂)‖` over all 8 signs is at most `761 / 100`. -/
theorem radialKernelWeight_octant_avg_le {ε : ℝ} (hε : ε ≤ 1 / 20)
    {θ₀ θ₁ θ₂ : ℝ} (h0 : |θ₀| ≤ epsilonPrime ε) (h1 : |θ₁| ≤ epsilonPrime ε)
    (h2 : |θ₂| ≤ epsilonPrime ε) :
    ((radialKernelWeight ‖sumThree ![θ₀, θ₁, θ₂]‖ +
      radialKernelWeight ‖sumThree ![θ₀, θ₁, θ₂ + Real.pi]‖ +
      radialKernelWeight ‖sumThree ![θ₀, θ₁ + Real.pi, θ₂]‖ +
      radialKernelWeight ‖sumThree ![θ₀ + Real.pi, θ₁, θ₂]‖ +
      radialKernelWeight ‖sumThree ![θ₀, θ₁ + Real.pi, θ₂ + Real.pi]‖ +
      radialKernelWeight ‖sumThree ![θ₀ + Real.pi, θ₁, θ₂ + Real.pi]‖ +
      radialKernelWeight ‖sumThree ![θ₀ + Real.pi, θ₁ + Real.pi, θ₂]‖ +
      radialKernelWeight ‖sumThree ![θ₀ + Real.pi, θ₁ + Real.pi, θ₂ + Real.pi]‖) / 8) ≤
      761 / 100 := by
  have heps_le : epsilonPrime ε ≤ epsilonPrime (1 / 20) :=
    mul_le_mul_of_nonneg_left hε (Real.sqrt_nonneg _)
  have ha : |θ₀| ≤ epsilonPrime (1 / 20) := h0.trans heps_le
  have hb : |θ₁| ≤ epsilonPrime (1 / 20) := h1.trans heps_le
  have hc : |θ₂| ≤ epsilonPrime (1 / 20) := h2.trans heps_le
  have h_000 := radialKernelWeight_aligned_le ha hb hc
  have h_001 := radialKernelWeight_mixed_le ha hb hc
  have h_010 : radialKernelWeight ‖sumThree ![θ₀, θ₁ + Real.pi, θ₂]‖ ≤ 45 / 100 := by
    have hnorm : ‖sumThree ![θ₀, θ₁ + Real.pi, θ₂]‖ = ‖sumThree ![θ₀, θ₂, θ₁ + Real.pi]‖ := by
      congr 1; simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      abel
    rw [hnorm]; exact radialKernelWeight_mixed_le ha hc hb
  have h_100 : radialKernelWeight ‖sumThree ![θ₀ + Real.pi, θ₁, θ₂]‖ ≤ 45 / 100 := by
    have hnorm : ‖sumThree ![θ₀ + Real.pi, θ₁, θ₂]‖ = ‖sumThree ![θ₁, θ₂, θ₀ + Real.pi]‖ := by
      congr 1; simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      abel
    rw [hnorm]; exact radialKernelWeight_mixed_le hb hc ha
  have h_011 : radialKernelWeight ‖sumThree ![θ₀, θ₁ + Real.pi, θ₂ + Real.pi]‖ ≤ 45 / 100 := by
    have hnorm : ‖sumThree ![θ₀, θ₁ + Real.pi, θ₂ + Real.pi]‖ =
        ‖sumThree ![θ₁, θ₂, θ₀ + Real.pi]‖ := by
      have hvec : sumThree ![θ₀, θ₁ + Real.pi, θ₂ + Real.pi] =
          -sumThree ![θ₁, θ₂, θ₀ + Real.pi] := by
        simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          circlePoint_add_pi]
        abel
      rw [hvec, norm_neg]
    rw [hnorm]; exact radialKernelWeight_mixed_le hb hc ha
  have h_101 : radialKernelWeight ‖sumThree ![θ₀ + Real.pi, θ₁, θ₂ + Real.pi]‖ ≤ 45 / 100 := by
    have hnorm : ‖sumThree ![θ₀ + Real.pi, θ₁, θ₂ + Real.pi]‖ =
        ‖sumThree ![θ₀, θ₂, θ₁ + Real.pi]‖ := by
      have hvec : sumThree ![θ₀ + Real.pi, θ₁, θ₂ + Real.pi] =
          -sumThree ![θ₀, θ₂, θ₁ + Real.pi] := by
        simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          circlePoint_add_pi]
        abel
      rw [hvec, norm_neg]
    rw [hnorm]; exact radialKernelWeight_mixed_le ha hc hb
  have h_110 : radialKernelWeight ‖sumThree ![θ₀ + Real.pi, θ₁ + Real.pi, θ₂]‖ ≤ 45 / 100 := by
    have hnorm : ‖sumThree ![θ₀ + Real.pi, θ₁ + Real.pi, θ₂]‖ =
        ‖sumThree ![θ₀, θ₁, θ₂ + Real.pi]‖ := by
      have hvec : sumThree ![θ₀ + Real.pi, θ₁ + Real.pi, θ₂] =
          -sumThree ![θ₀, θ₁, θ₂ + Real.pi] := by
        simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          circlePoint_add_pi]
        abel
      rw [hvec, norm_neg]
    rw [hnorm]; exact radialKernelWeight_mixed_le ha hb hc
  have h_111 : radialKernelWeight ‖sumThree ![θ₀ + Real.pi, θ₁ + Real.pi, θ₂ + Real.pi]‖ ≤
      2909 / 100 := by
    have hnorm : ‖sumThree ![θ₀ + Real.pi, θ₁ + Real.pi, θ₂ + Real.pi]‖ =
        ‖sumThree ![θ₀, θ₁, θ₂]‖ := by
      have hvec : sumThree ![θ₀ + Real.pi, θ₁ + Real.pi, θ₂ + Real.pi] =
          -sumThree ![θ₀, θ₁, θ₂] := by
        simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          circlePoint_add_pi]
        abel
      rw [hvec, norm_neg]
    rw [hnorm]; exact h_000
  linarith

end Papers.arxiv_2304_02345
