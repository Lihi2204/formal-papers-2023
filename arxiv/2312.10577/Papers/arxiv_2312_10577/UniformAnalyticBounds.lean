module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

/-!
# Analytic Exponential, Logarithm, and Gamma Bounds for Remark 3

Elementary real-analytic inequalities on $x = 2 - \alpha \in (0, 1)$ supporting the general-$M$
Remark 3 uniform-grid positive definiteness analysis in `Papers.arxiv_2312_10577`:

* `Papers.arxiv_2312_10577.rpow_three_sub_two_le_gamma`: the bound $3^x - 1 \le 2^x \Gamma(x + 1)$
  controlling the boundary row sum of $\bm{S}^L$ at cell $0$.
* `Papers.arxiv_2312_10577.f2_pos_on_Ioo`, `Papers.arxiv_2312_10577.f3_pos_on_Ioo`,
  `Papers.arxiv_2312_10577.f4_pos_on_Ioo`, `Papers.arxiv_2312_10577.f5_pos_on_Ioo`:
  strict positivity of the rational-power combinations governing the sub/super-diagonal sums
  $S^L_{c, c + 1} > 0$.
* `Papers.arxiv_2312_10577.h1_neg_on_Ioo`: strict negativity of the $(1, 1)$ diagonal numerator
  across $x \in (0, 1)$.

## Source correspondence

* Supporting analytic inequalities for Section 2, Remark 3 in
  `Fast_BCFD.Revision.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_10577

/-- Sharp row-sum Gamma bound $3^x - 1 \le 2^x \Gamma(x + 1)$ for $x \in (0, 1)$. -/
lemma rpow_three_sub_two_le_gamma {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (3 : ℝ) ^ x - 1 ≤ (2 : ℝ) ^ x * Real.Gamma (x + 1) := by
  set y : ℝ := 1 - x
  have hy0 : 0 < y := sub_pos.mpr hx1
  have hy1 : y < 1 := by dsimp [y]; linarith
  have hexp_bound : Real.exp (2 / 5 : ℝ) < 3 / 2 := by
    have hb :=
      Real.exp_bound' (x := (2 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb
    linarith
  have hlog32 : (2 / 5 : ℝ) < Real.log (3 / 2) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_bound
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h32y : 1 + (2 / 5 : ℝ) * y ≤ (3 / 2 : ℝ) ^ y := by
    calc 1 + (2 / 5 : ℝ) * y = (2 / 5 : ℝ) * y + 1 := by ring
      _ ≤ Real.log (3 / 2) * y + 1 := by gcongr
      _ ≤ Real.exp (Real.log (3 / 2) * y) := Real.add_one_le_exp _
      _ = (3 / 2 : ℝ) ^ y := by rw [Real.rpow_def_of_pos (by norm_num)]
  have h2y : 1 + (69 / 100 : ℝ) * y ≤ (2 : ℝ) ^ y := by
    calc 1 + (69 / 100 : ℝ) * y = (69 / 100 : ℝ) * y + 1 := by ring
      _ ≤ Real.log 2 * y + 1 := by gcongr
      _ ≤ Real.exp (Real.log 2 * y) := Real.add_one_le_exp _
      _ = (2 : ℝ) ^ y := by rw [Real.rpow_def_of_pos (by norm_num)]
  have h32_inv : (3 / 2 : ℝ) ^ x = (3 / 2 : ℝ) / (3 / 2 : ℝ) ^ y := by
    have h1 : (3 / 2 : ℝ) ^ (1 : ℝ) = (3 / 2 : ℝ) ^ x * (3 / 2 : ℝ) ^ y := by
      rw [← Real.rpow_add (by norm_num), show x + y = 1 by dsimp [y]; ring]
    have hpos : 0 < (3 / 2 : ℝ) ^ y := Real.rpow_pos_of_pos (by norm_num) y
    rw [Real.rpow_one] at h1
    exact eq_div_of_mul_eq hpos.ne' h1.symm
  have h2_inv : (2⁻¹ : ℝ) ^ x = (1 / 2 : ℝ) * (2 : ℝ) ^ y := by
    have h1 : (2 : ℝ) ^ x * (2 : ℝ) ^ y = 2 := by
      rw [← Real.rpow_add (by norm_num), show x + y = 1 by dsimp [y]; ring, Real.rpow_one]
    have h2x_pos : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    rw [Real.inv_rpow (by norm_num), inv_eq_iff_eq_inv]
    field_simp [h2x_pos.ne']
    linarith
  have h32_le : (3 / 2 : ℝ) ^ x ≤ (3 / 2 : ℝ) / (1 + (2 / 5 : ℝ) * y) := by
    rw [h32_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) h32y
  have h2_ge : (1 / 2 : ℝ) * (1 + (69 / 100 : ℝ) * y) ≤ (2⁻¹ : ℝ) ^ x := by
    rw [h2_inv]; gcongr
  have hlhs_le : (3 / 2 : ℝ) ^ x - (2⁻¹ : ℝ) ^ x ≤ 1 - (7 / 10 : ℝ) * y := by
    have hdiv_le :
        (3 / 2 : ℝ) / (1 + (2 / 5 : ℝ) * y) - (1 / 2 : ℝ) * (1 + (69 / 100 : ℝ) * y) ≤
          1 - (7 / 10 : ℝ) * y := by
      have hden : 0 < 1 + (2 / 5 : ℝ) * y := by linarith
      rw [← sub_nonneg, show 1 - (7 / 10 : ℝ) * y -
          ((3 / 2 : ℝ) / (1 + (2 / 5 : ℝ) * y) - (1 / 2 : ℝ) * (1 + (69 / 100 : ℝ) * y)) =
          y * (49 / 200 - (71 / 500) * y) / (1 + (2 / 5 : ℝ) * y) by
        field_simp [hden.ne']; ring]
      exact div_nonneg (mul_nonneg hy0.le (by linarith)) hden.le
    linarith
  have hGamma52_lt : Real.Gamma (5 / 2) < 27 / 20 := by
    have hG32 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG52 : Real.Gamma (5 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32,
        Real.Gamma_one_half_eq]
      ring
    have hsqrt_pi : Real.sqrt Real.pi < 9 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_d2]
    rw [hG52]; linarith
  have hGamma_lb : 1 - (7 / 10 : ℝ) * y ≤ Real.Gamma (x + 1) := by
    set d : ℝ := 3 / 2 - x
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have ha_nn : 0 ≤ (1 / 2 : ℝ) / d := by positivity
    have hb_nn : 0 ≤ y / d := by positivity
    have hsum1 : (1 / 2 : ℝ) / d + y / d = 1 := by
      rw [← add_div, show (1 / 2 : ℝ) + y = d by dsimp [d, y]; ring, div_self hd_pos.ne']
    have hcomb : ((1 / 2 : ℝ) / d) * (x + 1) + (y / d) * (5 / 2 : ℝ) = 2 := by
      field_simp [hd_pos.ne']; dsimp [d, y]; ring
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    have hc := Real.convexOn_Gamma.2 (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 5 / 2)) ha_nn hb_nn hsum1
    simp only [smul_eq_mul] at hc
    rw [hcomb, hG2] at hc
    have hc' : 2 * d ≤ Real.Gamma (x + 1) + 2 * y * Real.Gamma (5 / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 * d by positivity)
      have hrhs : (2 * d) * ((1 / 2 / d) * Real.Gamma (x + 1) + (y / d) * Real.Gamma (5 / 2)) =
          Real.Gamma (x + 1) + 2 * y * Real.Gamma (5 / 2) := by
        field_simp [hd_pos.ne']
      linarith
    have hlt_mul : y * Real.Gamma (5 / 2) ≤ (27 / 20 : ℝ) * y := by nlinarith
    have hd_eq : d = 1 / 2 + y := by dsimp [d, y]; ring
    linarith
  have hdiv_bound : (3 / 2 : ℝ) ^ x - (2⁻¹ : ℝ) ^ x ≤ Real.Gamma (x + 1) :=
    hlhs_le.trans hGamma_lb
  have h2x_pos : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have hlhs_eq : (2 : ℝ) ^ x * ((3 / 2 : ℝ) ^ x - (2⁻¹ : ℝ) ^ x) = (3 : ℝ) ^ x - 1 := by
    rw [mul_sub, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  nlinarith

private lemma continuousOn_linRpow_term {b : ℝ} (hb : 0 < b) (A B : ℝ) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ (A + B * t) * b ^ t) s :=
  (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
    (continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl hb.ne')

private lemma log_bounds_of_exp_n5 {r lo hi : ℝ} (hr : 0 < r)
    (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hhi0 : 0 ≤ hi) (hhi1 : hi ≤ 1)
    (hlo_cmp : 1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6 + lo ^ 4 / 24 + lo ^ 5 * (6 / 600) < r)
    (hhi_cmp : r < 1 + hi + hi ^ 2 / 2 + hi ^ 3 / 6 + hi ^ 4 / 24 - hi ^ 5 * (6 / 600)) :
    lo < Real.log r ∧ Real.log r < hi := by
  have hb_lo := Real.exp_bound (x := lo)
    (by rw [abs_of_nonneg hlo0]; exact hlo1) (n := 5) (by decide)
  have hb_hi := Real.exp_bound (x := hi)
    (by rw [abs_of_nonneg hhi0]; exact hhi1) (n := 5) (by decide)
  rw [abs_of_nonneg hlo0] at hb_lo
  rw [abs_of_nonneg hhi0] at hb_hi
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    at hb_lo hb_hi
  have hlo_exp : Real.exp lo < r := by
    have := (abs_sub_le_iff.mp hb_lo).1
    norm_num at this hlo_cmp
    linarith
  have hhi_exp : r < Real.exp hi := by
    have := (abs_sub_le_iff.mp hb_hi).2
    norm_num at this hhi_cmp
    linarith
  exact ⟨(Real.lt_log_iff_exp_lt hr).mpr hlo_exp, (Real.log_lt_iff_lt_exp hr).mpr hhi_exp⟩

private lemma log_prime_bounds :
    (6931 / 10000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 ∧
    (10981 / 10000 : ℝ) < Real.log 3 ∧ Real.log 3 < 10992 / 10000 ∧
    (16092 / 10000 : ℝ) < Real.log 5 ∧ Real.log 5 < 16104 / 10000 ∧
    (19452 / 10000 : ℝ) < Real.log 7 ∧ Real.log 7 < 19474 / 10000 := by
  have hl2_lo : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 6932 / 10000 := by linarith [Real.log_two_lt_d9]
  have hl32 := log_bounds_of_exp_n5 (r := (3 / 2 : ℝ)) (lo := 405 / 1000) (hi := 406 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hl54 := log_bounds_of_exp_n5 (r := (5 / 4 : ℝ)) (lo := 223 / 1000) (hi := 224 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hl76 := log_bounds_of_exp_n5 (r := (7 / 6 : ℝ)) (lo := 154 / 1000) (hi := 155 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    have : 2 * Real.log 2 = Real.log 4 := by
      rw [← Real.log_rpow (by norm_num) 2]; norm_num
    rw [this, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog7 : Real.log 7 = Real.log 2 + Real.log 3 + Real.log (7 / 6) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hl2_lo, hl2_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma rpow_half_bounds {b lo hi : ℝ}
    (h1 : lo ^ 2 < b) (h2 : b < hi ^ 2) (hhi : 0 ≤ hi) :
    lo ≤ b ^ (1 / 2 : ℝ) ∧ b ^ (1 / 2 : ℝ) ≤ hi := by
  have hsq : b ^ (1 / 2 : ℝ) = Real.sqrt b := (Real.sqrt_eq_rpow b).symm
  rw [hsq]
  exact ⟨Real.le_sqrt_of_sq_le h1.le, (Real.sqrt_le_left hhi).mpr h2.le⟩

private lemma linRpow_term_le {b A B A_hi B_hi L R x p_lo p_hi : ℝ}
    (hb : 0 < b) (hL : 0 ≤ L) (hx1 : L ≤ x) (hx2 : x ≤ R)
    (hA : A ≤ A_hi) (hB : B ≤ B_hi) (hp0 : 0 ≤ p_lo) (hp1 : p_lo ≤ b ^ x) (hp2 : b ^ x ≤ p_hi) :
    (A + B * x) * b ^ x ≤
      if 0 ≤ max (A_hi + B_hi * L) (A_hi + B_hi * R) then
        max (A_hi + B_hi * L) (A_hi + B_hi * R) * p_hi
      else
        max (A_hi + B_hi * L) (A_hi + B_hi * R) * p_lo := by
  have hx0 : 0 ≤ x := hL.trans hx1
  have hlin1 : A + B * x ≤ A_hi + B_hi * x := by nlinarith
  have hlin2 : A_hi + B_hi * x ≤ max (A_hi + B_hi * L) (A_hi + B_hi * R) := by
    rcases le_or_gt 0 B_hi with hB0 | hB0
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hlin : A + B * x ≤ max (A_hi + B_hi * L) (A_hi + B_hi * R) := hlin1.trans hlin2
  have hbp : 0 ≤ b ^ x := Real.rpow_nonneg hb.le x
  split_ifs with hmax
  · rcases le_or_gt (A + B * x) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg hbp).trans
        (mul_nonneg hmax (hp0.trans (hp1.trans hp2)))
    · exact mul_le_mul hlin hp2 hbp hmax
  · have hmax_neg : max (A_hi + B_hi * L) (A_hi + B_hi * R) ≤ 0 := le_of_not_ge hmax
    exact (mul_le_mul_of_nonneg_right hlin hbp).trans (mul_le_mul_of_nonpos_left hp1 hmax_neg)

private lemma hasDerivAt_linRpow_sum_term (b A B : ℝ) {x : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t ↦ (A + B * t) * b ^ t)
      ((B + A * Real.log b + B * Real.log b * x) * b ^ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ A + B * t) B x :=
    ((hasDerivAt_const x A).add ((hasDerivAt_id' x).const_mul B)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ b ^ t) (Real.log b * 1 * b ^ x) x :=
    (hasDerivAt_id' x).const_rpow hb
  convert h1.mul h2 using 1
  ring

/-- Strict positivity of the `(0, 1)` adjacent-sum numerator for `M ≥ 3` across `x ∈ (0, 1)`. -/
lemma f2_pos_on_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < (2 : ℝ) ^ x + (3 : ℝ) ^ x * (1 - 7 / 2 * x) +
      (5 : ℝ) ^ x * (3 / 2 * x - 1) + 2 * x + 1 := by
  let g : ℝ → ℝ := fun t ↦ (1 + 2 * t) * (1 / 3 : ℝ) ^ t + (1 + 0 * t) * (2 / 3 : ℝ) ^ t +
    (1 + (-7 / 2) * t) * (1 : ℝ) ^ t + (-1 + 3 / 2 * t) * (5 / 3 : ℝ) ^ t
  have hg_at1 : g 1 = 0 := by dsimp [g]; norm_num
  have hg_eq : ∀ t, g t * (3 : ℝ) ^ t =
      (2 : ℝ) ^ t + (3 : ℝ) ^ t * (1 - 7 / 2 * t) + (5 : ℝ) ^ t * (3 / 2 * t - 1) + 2 * t + 1 := by
    intro t
    dsimp [g]
    have h13 : (1 / 3 : ℝ) ^ t * (3 : ℝ) ^ t = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h23 : (2 / 3 : ℝ) ^ t * (3 : ℝ) ^ t = (2 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h53 : (5 / 3 : ℝ) ^ t * (3 : ℝ) ^ t = (5 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [Real.one_rpow]
    calc ((1 + 2 * t) * (1 / 3 : ℝ) ^ t + (1 + 0 * t) * (2 / 3 : ℝ) ^ t +
            (1 + (-7 / 2) * t) * 1 + (-1 + 3 / 2 * t) * (5 / 3 : ℝ) ^ t) * (3 : ℝ) ^ t
        = (1 + 2 * t) * ((1 / 3 : ℝ) ^ t * (3 : ℝ) ^ t) +
            (1 + 0 * t) * ((2 / 3 : ℝ) ^ t * (3 : ℝ) ^ t) +
            (1 + (-7 / 2) * t) * (3 : ℝ) ^ t +
            (-1 + 3 / 2 * t) * ((5 / 3 : ℝ) ^ t * (3 : ℝ) ^ t) := by ring
      _ = _ := by rw [h13, h23, h53]; ring
  rw [← hg_eq x]
  refine mul_pos ?_ (Real.rpow_pos_of_pos (by norm_num) x)
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi, hl5_lo, hl5_hi, _, _⟩ := log_prime_bounds
  have hl13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hl23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl53 : Real.log (5 / 3 : ℝ) = Real.log 5 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hsq13 := rpow_half_bounds (b := (1 / 3 : ℝ)) (lo := 57 / 100) (hi := 58 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  have hsq23 := rpow_half_bounds (b := (2 / 3 : ℝ)) (lo := 81 / 100) (hi := 82 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  have hsq53 := rpow_half_bounds (b := (5 / 3 : ℝ)) (lo := 129 / 100) (hi := 130 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuousOn_linRpow_term (by norm_num) 1 2 _).add
      (continuousOn_linRpow_term (by norm_num) 1 0 _)).add
      (continuousOn_linRpow_term (by norm_num) 1 (-7 / 2) _) |>.add
      (continuousOn_linRpow_term (by norm_num) (-1) (3 / 2) _)
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 := hasDerivAt_linRpow_sum_term (b := (1 / 3 : ℝ)) 1 2 (x := t) (by norm_num)
    have h2 := hasDerivAt_linRpow_sum_term (b := (2 / 3 : ℝ)) 1 0 (x := t) (by norm_num)
    have h3 := hasDerivAt_linRpow_sum_term (b := (1 : ℝ)) 1 (-7 / 2) (x := t) (by norm_num)
    have h4 := hasDerivAt_linRpow_sum_term (b := (5 / 3 : ℝ)) (-1) (3 / 2) (x := t) (by norm_num)
    have htot : HasDerivAt g _ t := ((h1.add h2).add h3).add h4
    rw [htot.deriv, Real.log_one, Real.one_rpow]
    rcases le_or_gt t (1 / 2) with ht12 | ht12
    · have hp13_lo : (57 / 100 : ℝ) ≤ (1 / 3 : ℝ) ^ t :=
        hsq13.1.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht12)
      have hp13_hi : (1 / 3 : ℝ) ^ t ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.1.le
      have hp23_lo : (81 / 100 : ℝ) ≤ (2 / 3 : ℝ) ^ t :=
        hsq23.1.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht12)
      have hp23_hi : (2 / 3 : ℝ) ^ t ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.1.le
      have hp53_lo : (1 : ℝ) ≤ (5 / 3 : ℝ) ^ t := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1.le
      have hp53_hi : (5 / 3 : ℝ) ^ t ≤ 130 / 100 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht12).trans hsq53.2
      have t1 := linRpow_term_le (b := (1 / 3 : ℝ)) (L := 0) (R := 1 / 2)
        (A := 2 + 1 * Real.log (1 / 3)) (B := 2 * Real.log (1 / 3))
        (A_hi := 2 - 10981 / 10000) (B_hi := -2 * (10981 / 10000))
        (by norm_num) le_rfl ht.1.le ht12 (by linarith [hl13]) (by linarith [hl13])
        (by norm_num) hp13_lo hp13_hi
      have t2 := linRpow_term_le (b := (2 / 3 : ℝ)) (L := 0) (R := 1 / 2)
        (A := 0 + 1 * Real.log (2 / 3)) (B := 0 * Real.log (2 / 3))
        (A_hi := 6932 / 10000 - 10981 / 10000) (B_hi := 0)
        (by norm_num) le_rfl ht.1.le ht12 (by linarith [hl23]) (by linarith)
        (by norm_num) hp23_lo hp23_hi
      have t4 := linRpow_term_le (b := (5 / 3 : ℝ)) (L := 0) (R := 1 / 2)
        (A := 3 / 2 + (-1) * Real.log (5 / 3)) (B := 3 / 2 * Real.log (5 / 3))
        (A_hi := 3 / 2 - (16092 / 10000 - 10992 / 10000))
        (B_hi := 3 / 2 * (16104 / 10000 - 10981 / 10000))
        (by norm_num) le_rfl ht.1.le ht12 (by linarith [hl53]) (by linarith [hl53])
        (by norm_num) hp53_lo hp53_hi
      norm_num at t1 t2 t4
      linarith
    · have hp13_lo : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) ^ t := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.2.le
      have hp13_hi : (1 / 3 : ℝ) ^ t ≤ 58 / 100 :=
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht12.le).trans hsq13.2
      have hp23_lo : (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ t := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.2.le
      have hp23_hi : (2 / 3 : ℝ) ^ t ≤ 82 / 100 :=
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht12.le).trans hsq23.2
      have hp53_lo : (129 / 100 : ℝ) ≤ (5 / 3 : ℝ) ^ t :=
        hsq53.1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht12.le)
      have hp53_hi : (5 / 3 : ℝ) ^ t ≤ 5 / 3 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2.le
      have t1 := linRpow_term_le (b := (1 / 3 : ℝ)) (L := 1 / 2) (R := 1)
        (A := 2 + 1 * Real.log (1 / 3)) (B := 2 * Real.log (1 / 3))
        (A_hi := 2 - 10981 / 10000) (B_hi := -2 * (10981 / 10000))
        (by norm_num) (by norm_num) ht12.le ht.2.le (by linarith [hl13]) (by linarith [hl13])
        (by norm_num) hp13_lo hp13_hi
      have t2 := linRpow_term_le (b := (2 / 3 : ℝ)) (L := 1 / 2) (R := 1)
        (A := 0 + 1 * Real.log (2 / 3)) (B := 0 * Real.log (2 / 3))
        (A_hi := 6932 / 10000 - 10981 / 10000) (B_hi := 0)
        (by norm_num) (by norm_num) ht12.le ht.2.le (by linarith [hl23]) (by linarith)
        (by norm_num) hp23_lo hp23_hi
      have t4 := linRpow_term_le (b := (5 / 3 : ℝ)) (L := 1 / 2) (R := 1)
        (A := 3 / 2 + (-1) * Real.log (5 / 3)) (B := 3 / 2 * Real.log (5 / 3))
        (A_hi := 3 / 2 - (16092 / 10000 - 10992 / 10000))
        (B_hi := 3 / 2 * (16104 / 10000 - 10981 / 10000))
        (by norm_num) (by norm_num) ht12.le ht.2.le (by linarith [hl53]) (by linarith [hl53])
        (by norm_num) hp53_lo hp53_hi
      norm_num at t1 t2 t4
      linarith
  rw [← hg_at1]
  exact hg_anti ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1

/-- Strict positivity of the `(1, 2)` adjacent-sum numerator for `M = 3` across `x ∈ (0, 1)`. -/
lemma f3_pos_on_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < 3 * (2 : ℝ) ^ x + (3 : ℝ) ^ x * (1 - 1 / 2 * x) + (5 : ℝ) ^ x * (1 / 2 * x - 2) := by
  let g : ℝ → ℝ := fun t ↦
    3 + (1 + (-1 / 2) * t) * (3 / 2 : ℝ) ^ t + (-2 + 1 / 2 * t) * (5 / 2 : ℝ) ^ t
  have hg_at1 : g 1 = 0 := by dsimp [g]; norm_num
  have hg_eq : ∀ t, g t * (2 : ℝ) ^ t =
      3 * (2 : ℝ) ^ t + (3 : ℝ) ^ t * (1 - 1 / 2 * t) + (5 : ℝ) ^ t * (1 / 2 * t - 2) := by
    intro t; dsimp [g]
    have h32 : (3 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = (3 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h52 : (5 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = (5 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    calc (3 + (1 + (-1 / 2) * t) * (3 / 2 : ℝ) ^ t +
            (-2 + 1 / 2 * t) * (5 / 2 : ℝ) ^ t) * (2 : ℝ) ^ t
        = 3 * (2 : ℝ) ^ t + (1 + (-1 / 2) * t) * ((3 / 2 : ℝ) ^ t * (2 : ℝ) ^ t) +
            (-2 + 1 / 2 * t) * ((5 / 2 : ℝ) ^ t * (2 : ℝ) ^ t) := by ring
      _ = _ := by rw [h32, h52]; ring
  rw [← hg_eq x]
  refine mul_pos ?_ (Real.rpow_pos_of_pos (by norm_num) x)
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi, hl5_lo, hl5_hi, _, _⟩ := log_prime_bounds
  have hl32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl52 : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_const.add (continuousOn_linRpow_term (by norm_num) 1 (-1 / 2) _)).add
      (continuousOn_linRpow_term (by norm_num) (-2) (1 / 2) _)
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 := hasDerivAt_linRpow_sum_term (b := (3 / 2 : ℝ)) 1 (-1 / 2) (x := t) (by norm_num)
    have h2 := hasDerivAt_linRpow_sum_term (b := (5 / 2 : ℝ)) (-2) (1 / 2) (x := t) (by norm_num)
    have htot : HasDerivAt g _ t := ((hasDerivAt_const t 3).add h1).add h2
    rw [htot.deriv, zero_add]
    have hp32_lo : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1.le
    have hp32_hi : (3 / 2 : ℝ) ^ t ≤ 3 / 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2.le
    have hp52_lo : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1.le
    have hp52_hi : (5 / 2 : ℝ) ^ t ≤ 5 / 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2.le
    have t1 := linRpow_term_le (b := (3 / 2 : ℝ)) (L := 0) (R := 1)
      (A := -1 / 2 + 1 * Real.log (3 / 2)) (B := -1 / 2 * Real.log (3 / 2))
      (A_hi := -1 / 2 + (10992 / 10000 - 6931 / 10000))
      (B_hi := -1 / 2 * (10981 / 10000 - 6932 / 10000))
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith [hl32]) (by linarith [hl32])
      (by norm_num) hp32_lo hp32_hi
    have t2 := linRpow_term_le (b := (5 / 2 : ℝ)) (L := 0) (R := 1)
      (A := 1 / 2 + (-2) * Real.log (5 / 2)) (B := 1 / 2 * Real.log (5 / 2))
      (A_hi := 1 / 2 - 2 * (16092 / 10000 - 6932 / 10000))
      (B_hi := 1 / 2 * (16104 / 10000 - 6931 / 10000))
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith [hl52]) (by linarith [hl52])
      (by norm_num) hp52_lo hp52_hi
    norm_num at t1 t2
    linarith
  rw [← hg_at1]
  exact hg_anti ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1

/-- Strict positivity of the `(1, 2)` adjacent-sum numerator for `M ≥ 4` across `x ∈ (0, 1)`. -/
lemma f4_pos_on_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < (5 : ℝ) ^ x * (x - 4) - 1 / 2 * (7 : ℝ) ^ x * (x - 6) -
      4 * (4 : ℝ) ^ x + 6 * (2 : ℝ) ^ x - 1 / 2 * (3 : ℝ) ^ x * (x - 2) := by
  let g : ℝ → ℝ := fun t ↦ (-4 + 1 * t) * (5 / 4 : ℝ) ^ t +
    (3 + (-1 / 2) * t) * (7 / 4 : ℝ) ^ t + (-4) + (6 + 0 * t) * (1 / 2 : ℝ) ^ t +
    (1 + (-1 / 2) * t) * (3 / 4 : ℝ) ^ t
  have hg_at1 : g 1 = 0 := by dsimp [g]; norm_num
  have hg_eq : ∀ t, g t * (4 : ℝ) ^ t =
      (5 : ℝ) ^ t * (t - 4) - 1 / 2 * (7 : ℝ) ^ t * (t - 6) -
        4 * (4 : ℝ) ^ t + 6 * (2 : ℝ) ^ t - 1 / 2 * (3 : ℝ) ^ t * (t - 2) := by
    intro t; dsimp [g]
    have h54 : (5 / 4 : ℝ) ^ t * (4 : ℝ) ^ t = (5 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h74 : (7 / 4 : ℝ) ^ t * (4 : ℝ) ^ t = (7 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h12 : (1 / 2 : ℝ) ^ t * (4 : ℝ) ^ t = (2 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h34 : (3 / 4 : ℝ) ^ t * (4 : ℝ) ^ t = (3 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    calc ((-4 + 1 * t) * (5 / 4 : ℝ) ^ t + (3 + (-1 / 2) * t) * (7 / 4 : ℝ) ^ t +
            (-4) + (6 + 0 * t) * (1 / 2 : ℝ) ^ t + (1 + (-1 / 2) * t) * (3 / 4 : ℝ) ^ t) *
            (4 : ℝ) ^ t
        = (-4 + 1 * t) * ((5 / 4 : ℝ) ^ t * (4 : ℝ) ^ t) +
            (3 + (-1 / 2) * t) * ((7 / 4 : ℝ) ^ t * (4 : ℝ) ^ t) + (-4) * (4 : ℝ) ^ t +
            (6 + 0 * t) * ((1 / 2 : ℝ) ^ t * (4 : ℝ) ^ t) +
            (1 + (-1 / 2) * t) * ((3 / 4 : ℝ) ^ t * (4 : ℝ) ^ t) := by ring
      _ = _ := by rw [h54, h74, h12, h34]; ring
  rw [← hg_eq x]
  refine mul_pos ?_ (Real.rpow_pos_of_pos (by norm_num) x)
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi, hl5_lo, hl5_hi, hl7_lo, hl7_hi⟩ := log_prime_bounds
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.log_rpow (by norm_num)]
  have hl54 : Real.log (5 / 4 : ℝ) = Real.log 5 - Real.log 4 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl74 : Real.log (7 / 4 : ℝ) = Real.log 7 - Real.log 4 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hl34 : Real.log (3 / 4 : ℝ) = Real.log 3 - Real.log 4 :=
    Real.log_div (by norm_num) (by norm_num)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((((continuousOn_linRpow_term (by norm_num) (-4) 1 _).add
      (continuousOn_linRpow_term (by norm_num) 3 (-1 / 2) _)).add continuousOn_const).add
      (continuousOn_linRpow_term (by norm_num) 6 0 _)).add
      (continuousOn_linRpow_term (by norm_num) 1 (-1 / 2) _)
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 := hasDerivAt_linRpow_sum_term (b := (5 / 4 : ℝ)) (-4) 1 (x := t) (by norm_num)
    have h2 := hasDerivAt_linRpow_sum_term (b := (7 / 4 : ℝ)) 3 (-1 / 2) (x := t) (by norm_num)
    have h3 := hasDerivAt_linRpow_sum_term (b := (1 / 2 : ℝ)) 6 0 (x := t) (by norm_num)
    have h4 := hasDerivAt_linRpow_sum_term (b := (3 / 4 : ℝ)) 1 (-1 / 2) (x := t) (by norm_num)
    have htot : HasDerivAt g _ t := (((h1.add h2).add (hasDerivAt_const t (-4))).add h3).add h4
    rw [htot.deriv, add_zero]
    have t1 := linRpow_term_le (b := (5 / 4 : ℝ)) (L := 0) (R := 1) (p_lo := 1) (p_hi := 5 / 4)
      (A := 1 + (-4) * Real.log (5 / 4)) (B := 1 * Real.log (5 / 4))
      (A_hi := 1 - 4 * (16092 / 10000 - 2 * 6932 / 10000))
      (B_hi := 16104 / 10000 - 2 * 6931 / 10000)
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith [hl54, hl4]) (by linarith [hl54, hl4])
      (by norm_num) (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1.le)
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2.le)
    have t2 := linRpow_term_le (b := (7 / 4 : ℝ)) (L := 0) (R := 1) (p_lo := 1) (p_hi := 7 / 4)
      (A := -1 / 2 + 3 * Real.log (7 / 4)) (B := -1 / 2 * Real.log (7 / 4))
      (A_hi := -1 / 2 + 3 * (19474 / 10000 - 2 * 6931 / 10000))
      (B_hi := -1 / 2 * (19452 / 10000 - 2 * 6932 / 10000))
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith [hl74, hl4]) (by linarith [hl74, hl4])
      (by norm_num) (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1.le)
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2.le)
    have t3 := linRpow_term_le (b := (1 / 2 : ℝ)) (L := 0) (R := 1)
      (p_lo := 1 / 2) (p_hi := 1)
      (A := 0 + 6 * Real.log (1 / 2)) (B := 0 * Real.log (1 / 2))
      (A_hi := -6 * (6931 / 10000)) (B_hi := 0)
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith [hl12]) (by linarith)
      (by norm_num)
      (by simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.2.le)
      (by simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.1.le)
    have t4 := linRpow_term_le (b := (3 / 4 : ℝ)) (L := 0) (R := 1)
      (p_lo := 3 / 4) (p_hi := 1)
      (A := -1 / 2 + 1 * Real.log (3 / 4)) (B := -1 / 2 * Real.log (3 / 4))
      (A_hi := -1 / 2 + (10992 / 10000 - 2 * 6931 / 10000))
      (B_hi := -1 / 2 * (10981 / 10000 - 2 * 6932 / 10000))
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith [hl34, hl4]) (by linarith [hl34, hl4])
      (by norm_num)
      (by simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.2.le)
      (by simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.1.le)
    norm_num at t1 t2 t3 t4
    linarith
  rw [← hg_at1]
  exact hg_anti ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1

/-- Strict positivity of the interior Toeplitz subdiagonal sum `(c, c + 1)` for `c ≥ 2`. -/
lemma f5_pos_on_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < (2 : ℝ) ^ x * (7 + (3 : ℝ) ^ (x + 1) - (2 : ℝ) ^ (x + 3)) := by
  refine mul_pos (Real.rpow_pos_of_pos (by norm_num) x) ?_
  let g : ℝ → ℝ := fun t ↦ 7 + (3 : ℝ) ^ (t + 1) - (2 : ℝ) ^ (t + 3)
  have hg_at1 : g 1 = 0 := by dsimp [g]; norm_num
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_const.add
      (continuousOn_const.rpow (continuousOn_id.add continuousOn_const)
        fun _ _ ↦ Or.inl (by norm_num))).sub
      (continuousOn_const.rpow (continuousOn_id.add continuousOn_const)
        fun _ _ ↦ Or.inl (by norm_num))
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 :
        HasDerivAt (fun s : ℝ ↦ (3 : ℝ) ^ (s + 1)) (Real.log 3 * 1 * (3 : ℝ) ^ (t + 1)) t :=
      ((hasDerivAt_id' t).add_const 1).const_rpow (by norm_num)
    have h2 :
        HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (s + 3)) (Real.log 2 * 1 * (2 : ℝ) ^ (t + 3)) t :=
      ((hasDerivAt_id' t).add_const 3).const_rpow (by norm_num)
    have htot : HasDerivAt g _ t := ((hasDerivAt_const t 7).add h1).sub h2
    rw [htot.deriv, zero_add]
    have hlog : 9 * Real.log 3 < 16 * Real.log 2 := by
      rw [show (9 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 9) by simp [Real.log_pow],
        show (16 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 16) by simp [Real.log_pow]]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have h32 : (3 / 2 : ℝ) ^ t < 3 / 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ht.2
    have h3_eq : (3 : ℝ) ^ (t + 1) = 3 * (2 : ℝ) ^ t * (3 / 2 : ℝ) ^ t := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one,
        show (3 : ℝ) ^ t = (2 : ℝ) ^ t * (3 / 2 : ℝ) ^ t by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
      ring
    have h2_eq : (2 : ℝ) ^ (t + 3) = 8 * (2 : ℝ) ^ t := by
      rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; ring
    have h2t_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [h3_eq, h2_eq]
    nlinarith [mul_pos hlog3_pos h2t_pos]
  rw [← hg_at1]
  exact hg_anti ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1

/-- Strict negativity of the `(1, 1)` diagonal numerator of $\bm{B}^L$ across `x ∈ (0, 1)`. -/
lemma h1_neg_on_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (5 : ℝ) ^ x * (4 - x) - 2 * (3 : ℝ) ^ x * (2 - x) - 4 * (2 : ℝ) ^ x - x < 0 := by
  let g : ℝ → ℝ := fun t ↦ (-4 + 1 * t) * (5 / 2 : ℝ) ^ t +
    (4 + (-2) * t) * (3 / 2 : ℝ) ^ t + 4 + (0 + 1 * t) * (1 / 2 : ℝ) ^ t
  have hg_at1 : g 1 = 0 := by dsimp [g]; norm_num
  have hg_eq : ∀ t, g t * (2 : ℝ) ^ t =
      -((5 : ℝ) ^ t * (4 - t) - 2 * (3 : ℝ) ^ t * (2 - t) - 4 * (2 : ℝ) ^ t - t) := by
    intro t; dsimp [g]
    have h52 : (5 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = (5 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h32 : (3 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = (3 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h12 : (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    calc ((-4 + 1 * t) * (5 / 2 : ℝ) ^ t + (4 + (-2) * t) * (3 / 2 : ℝ) ^ t + 4 +
            (0 + 1 * t) * (1 / 2 : ℝ) ^ t) * (2 : ℝ) ^ t
        = (-4 + 1 * t) * ((5 / 2 : ℝ) ^ t * (2 : ℝ) ^ t) +
            (4 + (-2) * t) * ((3 / 2 : ℝ) ^ t * (2 : ℝ) ^ t) + 4 * (2 : ℝ) ^ t +
            (0 + 1 * t) * ((1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t) := by ring
      _ = _ := by rw [h52, h32, h12]; ring
  rw [← neg_pos, ← hg_eq x]
  refine mul_pos ?_ (Real.rpow_pos_of_pos (by norm_num) x)
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi, hl5_lo, hl5_hi, _, _⟩ := log_prime_bounds
  have hl52 : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (((continuousOn_linRpow_term (by norm_num) (-4) 1 _).add
      (continuousOn_linRpow_term (by norm_num) 4 (-2) _)).add continuousOn_const).add
      (continuousOn_linRpow_term (by norm_num) 0 1 _)
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 := hasDerivAt_linRpow_sum_term (b := (5 / 2 : ℝ)) (-4) 1 (x := t) (by norm_num)
    have h2 := hasDerivAt_linRpow_sum_term (b := (3 / 2 : ℝ)) 4 (-2) (x := t) (by norm_num)
    have h3 := hasDerivAt_linRpow_sum_term (b := (1 / 2 : ℝ)) 0 1 (x := t) (by norm_num)
    have htot : HasDerivAt g _ t := ((h1.add h2).add (hasDerivAt_const t 4)).add h3
    rw [htot.deriv, add_zero]
    have t1 := linRpow_term_le (b := (5 / 2 : ℝ)) (L := 0) (R := 1) (p_lo := 1) (p_hi := 5 / 2)
      (A := 1 + (-4) * Real.log (5 / 2)) (B := 1 * Real.log (5 / 2))
      (A_hi := 1 - 4 * (16092 / 10000 - 6932 / 10000))
      (B_hi := 16104 / 10000 - 6931 / 10000)
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith [hl52]) (by linarith [hl52])
      (by norm_num) (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1.le)
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2.le)
    have t2 := linRpow_term_le (b := (3 / 2 : ℝ)) (L := 0) (R := 1) (p_lo := 1) (p_hi := 3 / 2)
      (A := -2 + 4 * Real.log (3 / 2)) (B := -2 * Real.log (3 / 2))
      (A_hi := -2 + 4 * (10992 / 10000 - 6931 / 10000))
      (B_hi := -2 * (10981 / 10000 - 6932 / 10000))
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith [hl32]) (by linarith [hl32])
      (by norm_num) (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1.le)
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2.le)
    have t3 := linRpow_term_le (b := (1 / 2 : ℝ)) (L := 0) (R := 1)
      (p_lo := 1 / 2) (p_hi := 1)
      (A := 1 + 0 * Real.log (1 / 2)) (B := 1 * Real.log (1 / 2))
      (A_hi := 1) (B_hi := -(6931 / 10000))
      (by norm_num) le_rfl ht.1.le ht.2.le (by linarith) (by linarith [hl12])
      (by norm_num)
      (by simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.2.le)
      (by simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht.1.le)
    norm_num at t1 t2 t3
    linarith
  rw [← hg_at1]
  exact hg_anti ⟨hx0.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1

end Papers.arxiv_2312_10577
