module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Theorem1Refutation

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Interior Refutation of Theorem 1(ii) at `b = -1 / 2`, `α = 0`

Disproof under standard Lean axioms showing that even at the strictly interior parameter
`b = -1 / 2` (`‖b‖ = 1 / 2 < 1`), the Theorem 1(ii) radius estimate `thm1RadiusStarlikeOrder 0 1`
is strictly smaller than the actual `S*(0)` starlike radius of `InClassK1 (-1 / 2)`. Every
member `f ∈ InClassK1 (-1 / 2)` maps `Metric.ball 0 (187 / 500)` into the right half-plane via a
Schwarz–Pick boundary estimate and Cayley real-part split.

## Main declarations

- `Papers.arxiv_2305_16210.thm1RadiusStarlikeOrder_zero_lt_starlikeRadius_neg_half`:
  strict inequality `thm1RadiusStarlikeOrder 0 ‖2 * (-1 / 2 : ℂ)‖ <
  starlikeRadius (starlikeOrderKernel 0) {f | InClassK1 (-1 / 2) f}`.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`):

- Theorem 1(ii) (`\label{Theorem 1}`, `L206-209`, `L259`, `L346-361`) and the negative-parameter
  sharpness claim (`Remark`, `L310-325`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

private lemma neg_re_lt_of_norm_lt {z : ℂ} {c : ℝ} (hz : ‖z‖ < c) : -c < z.re :=
  (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)).1

private lemma conj_neg_half : starRingEnd ℂ (-1 / 2 : ℂ) = -1 / 2 := by
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl, conj_ofReal]

private lemma norm_le_add_div_one_add_mul_half {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_maps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1)) (hψ0 : ψ 0 = -1 / 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ψ z‖ ≤ (‖z‖ + 1 / 2) / (1 + 1 / 2 * ‖z‖) := by
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hψ_diff hψ_maps hz (mem_ball_self one_pos)
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_zero_right, hψ0, norm_div]
    at hsp
  have hstar : starRingEnd ℂ (-1 / 2 : ℂ) = -1 / 2 := conj_neg_half
  have hb_lt : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have hs1 : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
  have hden_pos : 0 < ‖1 - starRingEnd ℂ (-1 / 2 : ℂ) * ψ z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hs1.le hb_lt
  have hnum_le : ‖ψ z - (-1 / 2)‖ ≤ ‖z‖ * ‖1 - starRingEnd ℂ (-1 / 2 : ℂ) * ψ z‖ :=
    (div_le_iff₀ hden_pos).mp hsp
  have hsq_le : ‖ψ z - (-1 / 2)‖ ^ 2 ≤
      ‖z‖ ^ 2 * ‖1 - starRingEnd ℂ (-1 / 2 : ℂ) * ψ z‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hnum_le
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using this
  have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (ψ z) (-1 / 2)
  have h1r2_pos : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hden_lower : 1 - (1 / 2) * ‖ψ z‖ ≤ ‖1 - starRingEnd ℂ (-1 / 2 : ℂ) * ψ z‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (-1 / 2 : ℂ) * ψ z)
    simpa [norm_one, norm_mul, Complex.norm_conj, hstar] using hsub
  have hbs_pos : 0 < 1 - (1 / 2) * ‖ψ z‖ := by nlinarith [norm_nonneg (ψ z)]
  have hden_sq_lower : (1 - (1 / 2) * ‖ψ z‖) ^ 2 ≤ ‖1 - starRingEnd ℂ (-1 / 2 : ℂ) * ψ z‖ ^ 2 :=
    sq_le_sq' (by linarith) hden_lower
  have hineq1 : (1 - ‖z‖ ^ 2) * (1 - (1 / 2) * ‖ψ z‖) ^ 2 ≤
      (1 - ‖ψ z‖ ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) := by
    calc (1 - ‖z‖ ^ 2) * (1 - (1 / 2) * ‖ψ z‖) ^ 2
        ≤ (1 - ‖z‖ ^ 2) * ‖1 - starRingEnd ℂ (-1 / 2 : ℂ) * ψ z‖ ^ 2 := by gcongr
      _ ≤ ‖1 - starRingEnd ℂ (-1 / 2 : ℂ) * ψ z‖ ^ 2 - ‖ψ z - (-1 / 2)‖ ^ 2 := by linarith
      _ = (1 - ‖ψ z‖ ^ 2) * (1 - ‖(-1 / 2 : ℂ)‖ ^ 2) := hdef
      _ = (1 - ‖ψ z‖ ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) := by norm_num
  have hineq2 : (‖ψ z‖ - 1 / 2) ^ 2 ≤ (‖z‖ * (1 - (1 / 2) * ‖ψ z‖)) ^ 2 := by linarith
  have hlin : ‖ψ z‖ - 1 / 2 ≤ ‖z‖ * (1 - (1 / 2) * ‖ψ z‖) := by
    by_cases hs_ge : (1 / 2 : ℝ) ≤ ‖ψ z‖
    · exact (abs_of_nonneg (sub_nonneg.mpr hs_ge)) ▸
        (abs_le_of_sq_le_sq' hineq2 (by positivity)).2
    · linarith [show 0 ≤ ‖z‖ * (1 - (1 / 2) * ‖ψ z‖) by positivity]
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma neg_half_large_re_bound {f : ℂ → ℂ} (hf : InClassK1 (-1 / 2) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (187 / 500)) (hre_gt : 1 / 14 < |z.re|) :
    0 < (logDerivNormalized f z).re := by
  let r₀ : ℝ := 187 / 500
  have hz_lt : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  have hzr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
  obtain ⟨hp, hderiv⟩ := hf.isNormalizedCaratheodory
  have hp_der : deriv (fun w ↦ dslope f 0 w * (1 - w ^ 2)) 0 = 2 * (-1 / 2 : ℂ) := hderiv
  obtain ⟨hcay_re, hcay_norm⟩ := cayley_re_eq_one_sub_norm_pow_four_div z (one_sub_sq_ne_zero hz1)
  rw [hf.logDerivNormalized_eq hz1, add_re]
  have hmcc :=
    PaperLib.Complex.IsNormalizedCaratheodory.norm_mul_deriv_div_le hp hp_der (by norm_num) hz1
  set s : ℝ := ‖z‖
  have hs0 : 0 ≤ s := norm_nonneg z
  have hnorm_half : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm_half] at hmcc
  have hmcc_mono :
      (2 * s / (1 - s ^ 2)) * ((1 / 2) * s ^ 2 + 2 * s + 1 / 2) / (s ^ 2 + 2 * (1 / 2) * s + 1) ≤
        (2 * r₀ / (1 - r₀ ^ 2)) * ((1 / 2) * r₀ ^ 2 + 2 * r₀ + 1 / 2) /
          (r₀ ^ 2 + 2 * (1 / 2) * r₀ + 1) := by
    have hs1 : s < 1 := hzr1
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
    have h1r2 : 0 < 1 - r₀ ^ 2 := by norm_num [r₀]
    have hden_s : 0 < s ^ 2 + s + 1 := by positivity
    have hden_r : 0 < r₀ ^ 2 + r₀ + 1 := by positivity
    have hLHS :
        (2 * s / (1 - s ^ 2)) * ((1 / 2) * s ^ 2 + 2 * s + 1 / 2) /
            (s ^ 2 + 2 * (1 / 2) * s + 1) =
          s * (s ^ 2 + 4 * s + 1) / ((1 - s ^ 2) * (s ^ 2 + s + 1)) := by
      field_simp [h1s2.ne', hden_s.ne']
      ring
    have hRHS :
        (2 * r₀ / (1 - r₀ ^ 2)) * ((1 / 2) * r₀ ^ 2 + 2 * r₀ + 1 / 2) /
            (r₀ ^ 2 + 2 * (1 / 2) * r₀ + 1) =
          r₀ * (r₀ ^ 2 + 4 * r₀ + 1) / ((1 - r₀ ^ 2) * (r₀ ^ 2 + r₀ + 1)) := by
      field_simp [h1r2.ne', hden_r.ne']
      ring
    rw [hLHS, hRHS, div_le_div_iff₀ (mul_pos h1s2 hden_s) (mul_pos h1r2 hden_r)]
    have hrs : 0 ≤ r₀ - s := sub_nonneg.mpr hz_lt.le
    have hdiff1 : r₀ * (r₀ ^ 2 + 4 * r₀ + 1) * (s ^ 2 + s + 1) -
        s * (s ^ 2 + 4 * s + 1) * (r₀ ^ 2 + r₀ + 1) =
        (r₀ - s) * (r₀ ^ 2 * s ^ 2 + r₀ ^ 2 * s + r₀ * s ^ 2 + r₀ ^ 2 + 4 * r₀ * s +
          s ^ 2 + 4 * r₀ + 4 * s + 1) := by ring
    have hnum_mono : s * (s ^ 2 + 4 * s + 1) * (r₀ ^ 2 + r₀ + 1) ≤
        r₀ * (r₀ ^ 2 + 4 * r₀ + 1) * (s ^ 2 + s + 1) := by
      have hp : 0 ≤ (r₀ - s) * (r₀ ^ 2 * s ^ 2 + r₀ ^ 2 * s + r₀ * s ^ 2 + r₀ ^ 2 +
          4 * r₀ * s + s ^ 2 + 4 * r₀ + 4 * s + 1) := by positivity
      linarith
    have hden_mono : 1 - r₀ ^ 2 ≤ 1 - s ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ s * (s ^ 2 + 4 * s + 1))
      (by positivity : 0 ≤ r₀ ^ 2 + r₀ + 1)]
  have hmcc_num :
      (2 * r₀ / (1 - r₀ ^ 2)) * ((1 / 2) * r₀ ^ 2 + 2 * r₀ + 1 / 2) /
        (r₀ ^ 2 + 2 * (1 / 2) * r₀ + 1) < 7571 / 10000 := by
    dsimp only [r₀]; norm_num
  have hre_mcc : -(7571 / 10000 : ℝ) <
      (z * deriv (fun w ↦ dslope f 0 w * (1 - w ^ 2)) z /
        (dslope f 0 z * (1 - z ^ 2))).re :=
    neg_re_lt_of_norm_lt ((hmcc.trans hmcc_mono).trans_lt hmcc_num)
  have hzre_sq : (1 / 196 : ℝ) < z.re ^ 2 := by
    have hsq : (1 / 14 : ℝ) ^ 2 < |z.re| ^ 2 := sq_lt_sq' (by linarith [abs_nonneg z.re]) hre_gt
    rw [sq_abs] at hsq
    linarith
  have hnorm_lt : ‖1 - z ^ 2‖ ^ 2 < (1 + r₀ ^ 2) ^ 2 - 1 / 49 := by
    have hssq : s ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith) hz_lt
    have hsq1 : (1 + s ^ 2) ^ 2 < (1 + r₀ ^ 2) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg r₀]
    have h4re : (1 / 49 : ℝ) < 4 * z.re ^ 2 := by linarith only [hzre_sq]
    exact hcay_norm ▸ sub_lt_sub hsq1 h4re
  have hnorm_pos : 0 < ‖1 - z ^ 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (one_sub_sq_ne_zero hz1))
  have hden_cay : 0 < (1 + r₀ ^ 2) ^ 2 - 1 / 49 := by dsimp only [r₀]; norm_num
  have h1z4 : 0 < 1 - ‖z‖ ^ 4 := by
    have : ‖z‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg z) hzr1 (by norm_num)
    linarith
  have hre_cay : (7571 / 10000 : ℝ) < ((1 + z ^ 2) / (1 - z ^ 2)).re := by
    rw [hcay_re]
    have h1 : (1 - r₀ ^ 4) / ((1 + r₀ ^ 2) ^ 2 - 1 / 49) < (1 - ‖z‖ ^ 4) / ‖1 - z ^ 2‖ ^ 2 :=
      calc (1 - r₀ ^ 4) / ((1 + r₀ ^ 2) ^ 2 - 1 / 49)
          < (1 - ‖z‖ ^ 4) / ((1 + r₀ ^ 2) ^ 2 - 1 / 49) := by
            have h4 : ‖z‖ ^ 4 < r₀ ^ 4 := pow_lt_pow_left₀ hz_lt (norm_nonneg z) (by norm_num)
            gcongr
        _ < (1 - ‖z‖ ^ 4) / ‖1 - z ^ 2‖ ^ 2 := div_lt_div_of_pos_left h1z4 hnorm_pos hnorm_lt
    have h2 : (7571 / 10000 : ℝ) ≤ (1 - r₀ ^ 4) / ((1 + r₀ ^ 2) ^ 2 - 1 / 49) := by
      dsimp only [r₀]; norm_num
    linarith
  linarith only [hre_mcc, hre_cay]

private lemma neg_half_schwarz_shift_bounds {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_maps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1)) (hψ0 : ψ 0 = -1 / 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (187 / 500)) :
    ‖ψ z‖ < 37 / 50 ∧ ‖ψ z + 1 / 2‖ < 7 / 20 ∧ ‖deriv ψ z‖ < 1 / (1 - (187 / 500 : ℝ) ^ 2) := by
  let r₀ : ℝ := 187 / 500
  have hz_lt : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  have hzr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
  have hψ_bd : ‖ψ z‖ < 37 / 50 := by
    have hle := norm_le_add_div_one_add_mul_half hψ_diff hψ_maps hψ0 hz1
    have hmono : (‖z‖ + 1 / 2) / (1 + 1 / 2 * ‖z‖) < (r₀ + 1 / 2) / (1 + 1 / 2 * r₀) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (r₀ + 1 / 2) * (1 + 1 / 2 * ‖z‖) - (‖z‖ + 1 / 2) * (1 + 1 / 2 * r₀) =
          (3 / 4 : ℝ) * (r₀ - ‖z‖) := by ring
      exact sub_pos.mp (hdiff ▸ mul_pos (by norm_num) (sub_pos.mpr hz_lt))
    have hnum : (r₀ + 1 / 2) / (1 + 1 / 2 * r₀) < 37 / 50 := by dsimp only [r₀]; norm_num
    linarith
  have hw_bd : ‖(ψ z + 1 / 2) / (1 + 1 / 2 * ψ z)‖ < r₀ := by
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hψ_diff hψ_maps hz1 (mem_ball_self one_pos)
    rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_zero_right, hψ0] at hsp
    have hrew : (ψ z - (-1 / 2)) / (1 - starRingEnd ℂ (-1 / 2 : ℂ) * ψ z) =
        (ψ z + 1 / 2) / (1 + 1 / 2 * ψ z) := by
      rw [conj_neg_half]
      ring
    rw [hrew] at hsp
    exact hsp.trans_lt hz_lt
  have hψ_shift_bd : ‖ψ z + 1 / 2‖ < 7 / 20 := by
    let w : ℂ := (ψ z + 1 / 2) / (1 + 1 / 2 * ψ z)
    have h1pψ : 1 + (1 / 2 : ℂ) * ψ z ≠ 0 := by
      intro h0
      have hn1 : (1 : ℝ) ≤ ‖(1 / 2 : ℂ) * ψ z‖ := by
        have : (1 / 2 : ℂ) * ψ z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      have hn2 : ‖(1 / 2 : ℂ) * ψ z‖ < 1 / 2 := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        linarith
      linarith
    have h2pψ : (2 : ℂ) + ψ z ≠ 0 := fun h0 ↦ h1pψ (by linear_combination (1 / 2 : ℂ) * h0)
    have h1mw : 1 - w / 2 ≠ 0 := by
      intro h0
      have : w / 2 = 1 := (sub_eq_zero.mp h0).symm
      have hn1 : ‖w / 2‖ = 1 := by rw [this, norm_one]
      have hn2 : ‖w / 2‖ < 1 / 2 := by
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have : r₀ < 1 := by dsimp only [r₀]; norm_num
        linarith
      linarith
    have hid_w : ψ z + 1 / 2 = (3 / 4 : ℂ) * w / (1 - w / 2) := by
      have h1mw2 : 1 - w / 2 = (3 / 4 : ℂ) / (1 + (1 / 2 : ℂ) * ψ z) := by
        dsimp only [w]
        field_simp [h1pψ, h2pψ]
        ring
      dsimp only [w]
      rw [h1mw2]
      field_simp [h1pψ, h2pψ]
    have hlow : 1 - r₀ / 2 < ‖1 - w / 2‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) (w / 2)
      have hw2 : ‖w / 2‖ < r₀ / 2 := by
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        linarith
      rw [norm_one] at hsub
      linarith
    have hlow_pos : 0 < 1 - r₀ / 2 := by dsimp only [r₀]; norm_num
    rw [hid_w, norm_div, norm_mul, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
    calc (3 / 4) * ‖w‖ / ‖1 - w / 2‖
        < (3 / 4) * r₀ / ‖1 - w / 2‖ :=
          div_lt_div_of_pos_right (by linarith) (hlow_pos.trans hlow)
      _ < (3 / 4) * r₀ / (1 - r₀ / 2) :=
          div_lt_div_of_pos_left (by positivity) hlow_pos hlow
      _ < 7 / 20 := by dsimp only [r₀]; norm_num
  have hψ'_bd : ‖deriv ψ z‖ < 1 / (1 - r₀ ^ 2) := by
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hψ_maps hz1
    have h1ψ : 0 < 1 - ‖ψ z‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hψ_maps hz1))
    have h1z : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzr1
    have hle1 : ‖deriv ψ z‖ ≤ (1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
      rw [le_div_iff₀ h1z]
      exact (div_le_div_iff₀ h1ψ h1z).mp hsp |>.trans_eq (by ring)
    have hle2 : (1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2) < 1 / (1 - r₀ ^ 2) := by
      have h1r0 : 0 < 1 - r₀ ^ 2 := by dsimp only [r₀]; norm_num
      rw [div_lt_div_iff₀ h1z h1r0]
      have hlt_sq : ‖z‖ ^ 2 < r₀ ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖ψ z‖]
    exact hle1.trans_lt hle2
  exact ⟨hψ_bd, hψ_shift_bd, hψ'_bd⟩

private lemma neg_half_interior_point_re_pos {f : ℂ → ℂ} (hf : InClassK1 (-1 / 2) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (187 / 500)) :
    0 < (logDerivNormalized f z).re := by
  by_cases hre_gt : 1 / 14 < |z.re|
  · exact neg_half_large_re_bound hf hz hre_gt
  · push Not at hre_gt
    let r₀ : ℝ := 187 / 500
    have hz_lt : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
    obtain ⟨hp, hderiv⟩ := hf.isNormalizedCaratheodory
    have hp_der : deriv (fun w ↦ dslope f 0 w * (1 - w ^ 2)) 0 = 2 * (-1 / 2 : ℂ) := hderiv
    let p : ℂ → ℂ := fun w ↦ dslope f 0 w * (1 - w ^ 2)
    have hp0 : IsCaratheodoryOrder 0 p :=
      isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp
    obtain ⟨ω, hω, hω_d0, hp_eq⟩ := hp0.exists_schwarzMap
    have hω0 : deriv ω 0 = -1 / 2 := by rw [hω_d0, hp_der]; norm_num
    let ψ : ℂ → ℂ := dslope ω 0
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
    have hψ0 : ψ 0 = -1 / 2 := (dslope_same ω 0).trans hω0
    have hψ_maps : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hω.norm_dslope_le_one hw) fun hmax ↦ ?_
      have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) w := fun u hu ↦ by
        simp only [Function.comp_apply, hmax]
        exact hω.norm_dslope_le_one hu
      have hconst := eq_const_of_exists_max hψ_diff hw hismax
      have h0 : ‖ψ 0‖ = 1 := by rw [hconst (mem_ball_self one_pos)]; exact hmax
      rw [hψ0] at h0
      norm_num at h0
    have hω_eq : ∀ w : ℂ, ω w = w * ψ w := fun w ↦ by
      have h := sub_smul_dslope ω 0 w
      rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
      exact h.symm
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz1))).ne_zero
    have h1pω : 1 + ω z ≠ 0 := by
      intro h0
      apply hp.ne_zero hz1
      change p z = 0
      rw [hp_eq z hz1, show ((1 - 2 * (0 : ℝ) : ℝ) : ℂ) = 1 by norm_num, one_mul, h0, zero_div]
    have hω_d : HasDerivAt ω (ψ z + z * deriv ψ z) z := by
      have hψd : HasDerivAt ψ (deriv ψ z) z :=
        (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt
      rw [show ω = fun w ↦ w * ψ w from funext hω_eq]
      simpa using (hasDerivAt_id' z).fun_mul hψd
    have hpd : deriv p z = 2 * (ψ z + z * deriv ψ z) / (1 - ω z) ^ 2 := by
      have hev : p =ᶠ[𝓝 z] fun w ↦ (1 + ω w) / (1 - ω w) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz1) fun w hw ↦ by simpa using hp_eq w hw
      have hdiv := (hω_d.const_add 1).fun_div (hω_d.const_sub 1) h1ω
      rw [hev.deriv_eq, hdiv.deriv]
      ring
    let u : ℂ := z * ψ z
    have hu_eq : u = ω z := (hω_eq z).symm
    have h1u2 : 1 - u ^ 2 ≠ 0 := by
      rw [hu_eq, show 1 - ω z ^ 2 = (1 - ω z) * (1 + ω z) by ring]
      exact mul_ne_zero h1ω h1pω
    have hlog_p : z * deriv p z / p z =
        -z + 2 * z * (ψ z + 1 / 2) + 2 * u ^ 3 / (1 - u ^ 2) +
          2 * z ^ 2 * deriv ψ z / (1 - u ^ 2) := by
      have hpz : p z = (1 + u) / (1 - u) := by
        have h := hp_eq z hz1
        norm_num at h
        rwa [← hu_eq] at h
      have h1mu : 1 - u ≠ 0 := hu_eq ▸ h1ω
      have h1pu : 1 + u ≠ 0 := hu_eq ▸ h1pω
      rw [hpd, hpz, ← hu_eq]
      field_simp [h1mu, h1pu, h1u2]
      ring
    obtain ⟨hψ_bd, hψ_shift_bd, hψ'_bd⟩ :=
      neg_half_schwarz_shift_bounds hψ_diff hψ_maps hψ0 hz
    have hu_bd : ‖u‖ < r₀ * (37 / 50) := by
      dsimp only [u]; rw [norm_mul]
      rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
      · rw [← hz0, zero_mul]; dsimp only [r₀]; norm_num
      · exact (mul_lt_mul_of_pos_left hψ_bd hzpos).trans_le
          (mul_le_mul_of_nonneg_right hz_lt.le (by norm_num))
    have h1u2_low : 1 - (r₀ * (37 / 50)) ^ 2 < ‖1 - u ^ 2‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) (u ^ 2)
      rw [norm_one, norm_pow] at hsub
      have hsq : ‖u‖ ^ 2 < (r₀ * (37 / 50)) ^ 2 := by nlinarith [norm_nonneg u]
      linarith
    have h1u2_pos : 0 < 1 - (r₀ * (37 / 50)) ^ 2 := by dsimp only [r₀]; norm_num
    have ht1 : (-z).re ≥ -(1 / 14 : ℝ) := by
      rw [neg_re]; linarith [(abs_le.mp hre_gt).2]
    have ht2 : -(262 / 1000 : ℝ) < (2 * z * (ψ z + 1 / 2)).re := by
      have hbd : ‖2 * z * (ψ z + 1 / 2)‖ < 262 / 1000 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hm1 : 2 * ‖z‖ * ‖ψ z + 1 / 2‖ < 2 * r₀ * (7 / 20) := by
          have := mul_le_mul_of_nonneg_right hz_lt.le (norm_nonneg (ψ z + 1 / 2))
          nlinarith [norm_nonneg z]
        have hm2 : 2 * (187 / 500 : ℝ) * (7 / 20) < 262 / 1000 := by norm_num
        dsimp only [r₀] at hm1
        linarith only [hm1, hm2]
      exact neg_re_lt_of_norm_lt hbd
    have ht3 : -(46 / 1000 : ℝ) < (2 * u ^ 3 / (1 - u ^ 2)).re := by
      have hbd : ‖2 * u ^ 3 / (1 - u ^ 2)‖ < 46 / 1000 := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
        have hu3 : ‖u‖ ^ 3 < (r₀ * (37 / 50)) ^ 3 :=
          pow_lt_pow_left₀ hu_bd (norm_nonneg u) (by norm_num)
        have hq : 2 * ‖u‖ ^ 3 / ‖1 - u ^ 2‖ <
            2 * (r₀ * (37 / 50)) ^ 3 / (1 - (r₀ * (37 / 50)) ^ 2) :=
          calc 2 * ‖u‖ ^ 3 / ‖1 - u ^ 2‖
              < 2 * (r₀ * (37 / 50)) ^ 3 / ‖1 - u ^ 2‖ :=
                div_lt_div_of_pos_right (by linarith) (h1u2_pos.trans h1u2_low)
            _ < 2 * (r₀ * (37 / 50)) ^ 3 / (1 - (r₀ * (37 / 50)) ^ 2) :=
                div_lt_div_of_pos_left (by dsimp only [r₀]; norm_num) h1u2_pos h1u2_low
        have hn : 2 * ((187 / 500 : ℝ) * (37 / 50)) ^ 3 /
            (1 - ((187 / 500) * (37 / 50)) ^ 2) < 46 / 1000 := by norm_num
        dsimp only [r₀] at hq
        linarith only [hq, hn]
      exact neg_re_lt_of_norm_lt hbd
    have ht4 : -(353 / 1000 : ℝ) < (2 * z ^ 2 * deriv ψ z / (1 - u ^ 2)).re := by
      have hbd : ‖2 * z ^ 2 * deriv ψ z / (1 - u ^ 2)‖ < 353 / 1000 := by
        rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        have hz2 : 2 * ‖z‖ ^ 2 ≤ 2 * (187 / 500 : ℝ) ^ 2 := by
          have := sq_lt_sq' (by linarith [norm_nonneg z]) hz_lt
          dsimp only [r₀] at this
          linarith only [this]
        have hnum : 2 * ‖z‖ ^ 2 * ‖deriv ψ z‖ <
            2 * (187 / 500 : ℝ) ^ 2 * (1 / (1 - (187 / 500 : ℝ) ^ 2)) :=
          (mul_le_mul_of_nonneg_right hz2 (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left hψ'_bd (by norm_num))
        have hq : 2 * ‖z‖ ^ 2 * ‖deriv ψ z‖ / ‖1 - u ^ 2‖ <
            2 * (187 / 500 : ℝ) ^ 2 * (1 / (1 - (187 / 500 : ℝ) ^ 2)) /
              (1 - ((187 / 500 : ℝ) * (37 / 50)) ^ 2) :=
          calc 2 * ‖z‖ ^ 2 * ‖deriv ψ z‖ / ‖1 - u ^ 2‖
              < 2 * (187 / 500 : ℝ) ^ 2 * (1 / (1 - (187 / 500 : ℝ) ^ 2)) / ‖1 - u ^ 2‖ :=
                div_lt_div_of_pos_right hnum (h1u2_pos.trans h1u2_low)
            _ < 2 * (187 / 500 : ℝ) ^ 2 * (1 / (1 - (187 / 500 : ℝ) ^ 2)) /
                  (1 - ((187 / 500 : ℝ) * (37 / 50)) ^ 2) := by
                dsimp only [r₀] at h1u2_pos h1u2_low
                exact div_lt_div_of_pos_left (by norm_num) h1u2_pos h1u2_low
        have hn : 2 * (187 / 500 : ℝ) ^ 2 * (1 / (1 - (187 / 500 : ℝ) ^ 2)) /
            (1 - ((187 / 500 : ℝ) * (37 / 50)) ^ 2) < 353 / 1000 := by norm_num
        linarith only [hq, hn]
      exact neg_re_lt_of_norm_lt hbd
    have hcay_ge : (754 / 1000 : ℝ) < ((1 + z ^ 2) / (1 - z ^ 2)).re := by
      have hq1 := cayley_re_ge_one_sub_sq_div hz1
      have hq2 : (1 - r₀ ^ 2) / (1 + r₀ ^ 2) < (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hz2 : ‖z‖ ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hz_lt
        have he1 : (1 - r₀ ^ 2) * (1 + ‖z‖ ^ 2) = 1 + ‖z‖ ^ 2 - r₀ ^ 2 - r₀ ^ 2 * ‖z‖ ^ 2 := by
          ring
        have he2 : (1 - ‖z‖ ^ 2) * (1 + r₀ ^ 2) = 1 + r₀ ^ 2 - ‖z‖ ^ 2 - r₀ ^ 2 * ‖z‖ ^ 2 := by
          ring
        linarith only [hz2, he1, he2]
      have hq3 : (754 / 1000 : ℝ) < (1 - (187 / 500 : ℝ) ^ 2) / (1 + (187 / 500) ^ 2) := by
        norm_num
      dsimp only [r₀] at hq2
      linarith only [hq1, hq2, hq3]
    rw [hf.logDerivNormalized_eq hz1, add_re, hlog_p, add_re, add_re, add_re]
    linarith only [ht1, ht2, ht3, ht4, hcay_ge]

/-- **Interior Theorem 1(ii) refutation (`b = -1 / 2`, `α = 0`):** even for the strictly interior
parameter `b = -1 / 2` (`‖b‖ = 1 / 2 < 1`), `thm1RadiusStarlikeOrder 0 1` is strictly smaller than
the `S*(0)` starlike radius of `InClassK1 (-1 / 2)`. -/
theorem thm1RadiusStarlikeOrder_zero_lt_starlikeRadius_neg_half :
    thm1RadiusStarlikeOrder 0 ‖2 * (-1 / 2 : ℂ)‖ <
      starlikeRadius (starlikeOrderKernel 0) {f | InClassK1 (-1 / 2) f} := by
  have hn : ‖2 * (-1 / 2 : ℂ)‖ = 1 := by norm_num
  rw [hn, thm1RadiusStarlikeOrder_def]
  have hlt : smallestRootInUnitInterval (thm1PolyStarlikeOrder 0 1) < 187 / 500 := by
    have hcont : Continuous (thm1PolyStarlikeOrder 0 1) := by
      rw [funext (thm1PolyStarlikeOrder_apply 0 1)]; fun_prop
    have h0 : 0 < thm1PolyStarlikeOrder 0 1 0 := by rw [thm1PolyStarlikeOrder_apply]; norm_num
    have h1 : thm1PolyStarlikeOrder 0 1 1 < 0 := by rw [thm1PolyStarlikeOrder_apply]; norm_num
    have hr : thm1PolyStarlikeOrder 0 1 (187 / 500) < 0 := by
      rw [thm1PolyStarlikeOrder_apply]; norm_num
    have hle := smallestRootInUnitInterval_le_of_nonpos hcont.continuousOn h0 (by norm_num) hr.le
    have hz := smallestRootInUnitInterval_eq_zero_of_pos_neg hcont.continuousOn h0 h1
    exact lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hz; linarith
  refine hlt.trans_le (le_starlikeRadius_of_forall (by norm_num) (by norm_num) fun f hf ↦ ?_)
  refine (isMaMindaStarlikeOnBall_iff_mapsTo (differentiableOn_starlikeOrderKernel 0)
    (injOn_starlikeOrderKernel zero_lt_one) (starlikeOrderKernel_zero 0)).mpr
    ⟨by norm_num, by norm_num, hf.isNormalizedAnalytic,
     fun z hz ↦ hf.dslope_ne_zero (ball_subset_ball (by norm_num) hz), fun z hz ↦ ?_⟩
  rw [image_starlikeOrderKernel_ball zero_lt_one, Set.mem_ofPred_eq]
  exact neg_half_interior_point_re_pos hf hz

end Papers.arxiv_2305_16210
