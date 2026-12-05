module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2311_04065.DeformedODE
public import Papers.arxiv_2311_04065.ExactSolutions
public import Papers.arxiv_2311_04065.Residue
public import Papers.arxiv_2311_04065.Transcendental
public import Papers.arxiv_2311_04065.EnvelopesMajorantIterates
public import Papers.arxiv_2311_04065.EnvelopesMajorantBounds
public import Papers.arxiv_2311_04065.EnvelopesMajorantParams
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Boundary-Layer Majorant Residue Nonpositivity

Proves `residueFunc_partialPlus_nonpos_half`, showing that the normalized ODE residue
`residueFunc z (qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) ≤ 0` along the entire boundary-layer
interval `z ∈ [√(t⁻¹), t⁻¹]` for all `1 ≤ B` and `t ∈ (0, 1 / 2)`.

## Source correspondence

* `heat-arxiv.tex`, Section 5.2.

## Formalization Notes

None in this residue estimate (see `README.md#formalization-notes` for the `1 ≤ B` requirement
in Section 5.2).
-/

public section

namespace Papers.arxiv_2311_04065

open Set

private lemma residueFunc_expr (y q C ε : ℝ) :
    residueFunc y q C ε =
      (1 - q ^ 2 * (1 + ε) ^ 2 / 4) * 5 * y ^ 4
        + 7 * (1 - ε) * C * y ^ ((5 : ℝ) / 2)
        - 2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * y
        - ε * (1 - ε) * C ^ 3 * y ^ (-(1 : ℝ) / 2)
        - ε ^ 2 * C ^ 4 * y ^ (-2 : ℝ)
        + 5 * q ^ 2 * (1 + ε) ^ 2 / 4 := rfl

private lemma residue_cert_half_70 {s : ℝ} (hs1 : 1 / 2 ≤ s) (hs2 : s ≤ 7 / 10) :
    0 ≤ -(s * (5 - 10 * s ^ 2) - 3 * (1 - s) +
      (273 / 100) * s ^ 4 * (1 - s) + (9 / 40) * s ^ 2 * (1 - s)) := by
  have ha : 0 ≤ s - 1 / 2 := sub_nonneg.mpr hs1
  have hv : 0 ≤ 7 / 10 - s := sub_nonneg.mpr hs2
  have hpos : (0 : ℝ) ≤ (437 / 3200) * ((7 / 10) - s) ^ 5
      + (7507 / 16000) * (s - (1 / 2)) * ((7 / 10) - s) ^ 4
      + (43533 / 40000) * (s - (1 / 2)) ^ 2 * ((7 / 10) - s) ^ 3
      + (381639 / 200000) * (s - (1 / 2)) ^ 3 * ((7 / 10) - s) ^ 2
      + (3503809 / 2000000) * (s - (1 / 2)) ^ 4 * ((7 / 10) - s)
      + (6002831 / 10000000) * (s - (1 / 2)) ^ 5 := by positivity
  have hid : (7 / 10 - 1 / 2 : ℝ) ^ 5 * (-(s * (5 - 10 * s ^ 2) - 3 * (1 - s) +
      (273 / 100) * s ^ 4 * (1 - s) + (9 / 40) * s ^ 2 * (1 - s))) =
      (437 / 3200) * ((7 / 10) - s) ^ 5
        + (7507 / 16000) * (s - (1 / 2)) * ((7 / 10) - s) ^ 4
        + (43533 / 40000) * (s - (1 / 2)) ^ 2 * ((7 / 10) - s) ^ 3
        + (381639 / 200000) * (s - (1 / 2)) ^ 3 * ((7 / 10) - s) ^ 2
        + (3503809 / 2000000) * (s - (1 / 2)) ^ 4 * ((7 / 10) - s)
        + (6002831 / 10000000) * (s - (1 / 2)) ^ 5 := by ring
  rw [← hid] at hpos
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (7 / 10 - 1 / 2) ^ 5)).mp hpos

private lemma residue_cert_70_one {s : ℝ} (hs1 : 7 / 10 ≤ s) (hs2 : s ≤ 1) :
    0 ≤ -(5 - 10 * s ^ 2 - s * (1 - s) * 6 +
      (39 / 20) * s ^ 2 * (1 - s) + (9 / 56) * (1 - s)) := by
  have ha : 0 ≤ s - 7 / 10 := sub_nonneg.mpr hs1
  have hv : 0 ≤ 1 - s := sub_nonneg.mpr hs2
  have hpos : (0 : ℝ) ≤ (115519 / 140000) * (1 - s) ^ 3
      + (5289 / 875) * (s - (7 / 10)) * (1 - s) ^ 2
      + (28467 / 2800) * (s - (7 / 10)) ^ 2 * (1 - s)
      + 5 * (s - (7 / 10)) ^ 3 := by positivity
  have hid : (1 - 7 / 10 : ℝ) ^ 3 * (-(5 - 10 * s ^ 2 - s * (1 - s) * 6 +
      (39 / 20) * s ^ 2 * (1 - s) + (9 / 56) * (1 - s))) =
      (115519 / 140000) * (1 - s) ^ 3
        + (5289 / 875) * (s - (7 / 10)) * (1 - s) ^ 2
        + (28467 / 2800) * (s - (7 / 10)) ^ 2 * (1 - s)
        + 5 * (s - (7 / 10)) ^ 3 := by ring
  rw [← hid] at hpos
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 - 7 / 10) ^ 3)).mp hpos

private lemma residueFunc_partialPlus_Q_ge_one {t q C ep z : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hz_c : z ∈ Icc (Real.sqrt t⁻¹) t⁻¹)
    (hep_lo_t3 : 1 + (2 / 5) * t ^ 3 < ep) (hep_ub : ep < 1 + (13 / 20) * t ^ 3)
    (hC_pos : 0 < C) (hC_lt1 : C < 1) (h19 : 19 / 20 < C * ep)
    (hQ_ge1 : 1 ≤ q * (1 + ep) / 2) :
    residueFunc z q C ep ≤ 0 := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have hep_gt1 : 1 < ep := by linarith only [hep_lo_t3, ht3_pos]
  have hep_173 : ep < 173 / 160 := by linarith only [hep_ub, ht3_lt]
  have hep_pos : 0 < ep := by linarith only [hep_gt1]
  have hC_152 : 152 / 173 < C := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 173)]
    nlinarith only [h19, hep_173, hC_pos]
  set r := Real.sqrt t⁻¹
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_gt_sq2 : Real.sqrt 2 < r := Real.sqrt_lt_sqrt (by norm_num) hT
  have hr_gt1414 : 1414 / 1000 < r := by
    have : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
    exact this.trans hr_gt_sq2
  have hz_pos : 0 < z := lt_of_lt_of_le (by linarith only [hr_gt1414]) hz_c.1
  set Q := q * (1 + ep) / 2
  set K := 2 * (4 * ep - 1 - ep ^ 2) * C ^ 2
  have hquad_gt2 : 2 < 4 * ep - 1 - ep ^ 2 := by nlinarith only [hep_gt1, hep_173]
  have hK_gt3 : 3 < K := by
    dsimp [K]
    have hC2 : (152 / 173 : ℝ) ^ 2 < C ^ 2 := by nlinarith only [hC_152, hC_pos]
    nlinarith only [hquad_gt2, hC2]
  have hres_z : residueFunc z q C ep = 5 * (1 - Q ^ 2) * z ^ 4 + 5 * Q ^ 2 +
      7 * (1 - ep) * C * z ^ ((5 : ℝ) / 2) - K * z +
      ep * (ep - 1) * C ^ 3 * z ^ (-(1 : ℝ) / 2) -
      ep ^ 2 * C ^ 4 * z ^ (-2 : ℝ) := by
    rw [residueFunc_expr]; dsimp [Q, K]; ring
  have hpm12_le1 : z ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hz_c.1, hr_gt1414]) (by norm_num)
  have hz_m12_nn : 0 ≤ z ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hz_pos.le _
  have hC3_le1 : C ^ 3 ≤ 1 := pow_le_one₀ hC_pos.le hC_lt1.le
  have hC3_nn : 0 ≤ C ^ 3 := pow_nonneg hC_pos.le 3
  have hep_sm9 : ep * (ep - 1) < 9 / 100 := by nlinarith only [hep_gt1, hep_173]
  have hzm2_nonneg : 0 ≤ ep ^ 2 * C ^ 4 * z ^ (-2 : ℝ) := by positivity
  rw [hres_z]
  have hQ2_ge1 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ_ge1
  have hz4_ge4 : 4 ≤ z ^ 4 := by
    have hz2 : 2 ≤ z ^ 2 := by
      have h1 : Real.sqrt 2 ≤ z := hr_gt_sq2.le.trans hz_c.1
      calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
        _ ≤ z ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h1 2
    nlinarith only [hz2]
  have h5_le5 : 5 * (1 - Q ^ 2) * z ^ 4 + 5 * Q ^ 2 ≤ 5 := by
    have hsub : 0 ≤ (Q ^ 2 - 1) * (z ^ 4 - 1) :=
      mul_nonneg (sub_nonneg.mpr hQ2_ge1) (by linarith only [hz4_ge4])
    have heq : 5 * (1 - Q ^ 2) * z ^ 4 + 5 * Q ^ 2 = 5 - 5 * ((Q ^ 2 - 1) * (z ^ 4 - 1)) := by
      ring
    linarith only [heq, hsub]
  have hz52_nn : 0 ≤ z ^ ((5 : ℝ) / 2) := Real.rpow_nonneg hz_pos.le _
  have h7_np : 7 * (1 - ep) * C * z ^ ((5 : ℝ) / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith only [hep_gt1])) hC_pos.le)
      hz52_nn
  have hsm9 : ep * (ep - 1) * C ^ 3 * z ^ (-(1 : ℝ) / 2) ≤ 9 / 100 := by
    have hCz : C ^ 3 * z ^ (-(1 : ℝ) / 2) ≤ 1 := by
      nlinarith only [hC3_le1, hpm12_le1, hC3_nn, hz_m12_nn]
    have hprod : ep * (ep - 1) * C ^ 3 * z ^ (-(1 : ℝ) / 2) =
        (ep * (ep - 1)) * (C ^ 3 * z ^ (-(1 : ℝ) / 2)) := by ring
    have h1 : (ep * (ep - 1)) * (C ^ 3 * z ^ (-(1 : ℝ) / 2)) ≤ (ep * (ep - 1)) * 1 :=
      mul_le_mul_of_nonneg_left hCz (mul_nonneg hep_pos.le (sub_nonneg.mpr hep_gt1.le))
    linarith only [hprod, h1, hep_sm9]
  rcases le_or_gt 2 z with hz_ge2 | hz_lt2
  · have hKz : 6 ≤ K * z := by nlinarith only [hK_gt3, hz_ge2]
    linarith only [h5_le5, h7_np, hKz, hsm9, hzm2_nonneg]
  · have hz2_lt4 : z ^ (-2 : ℝ) ≥ 1 / 4 := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hz_pos.le, Real.rpow_ofNat]
      have h1 : z ^ 2 < 4 := by nlinarith only [hz_pos, hz_lt2]
      rw [ge_iff_le, le_inv_comm₀ (by norm_num) (by positivity)]
      norm_num; exact h1.le
    have hzm2_lb : (19 / 20 : ℝ) ^ 2 * (152 / 173) ^ 2 / 4 ≤ ep ^ 2 * C ^ 4 * z ^ (-2 : ℝ) := by
      have hce2 : (19 / 20 : ℝ) ^ 2 ≤ (ep * C) ^ 2 := by nlinarith only [h19, hep_pos, hC_pos]
      have hc2 : (152 / 173 : ℝ) ^ 2 ≤ C ^ 2 := by nlinarith only [hC_152, hC_pos]
      have hprod1 : (19 / 20 : ℝ) ^ 2 * (152 / 173) ^ 2 ≤ ep ^ 2 * C ^ 4 := by
        have heq : ep ^ 2 * C ^ 4 = (ep * C) ^ 2 * C ^ 2 := by ring
        rw [heq]; exact mul_le_mul hce2 hc2 (by positivity) (by positivity)
      have hprod2 := mul_le_mul hprod1 hz2_lt4 (by norm_num) (by positivity)
      linarith only [hprod2]
    rcases le_or_gt t (9 / 25) with ht_925 | ht_925
    · have hz_ge_53 : 5 / 3 ≤ z := by
        have hr_53 : 5 / 3 ≤ r := by
          rw [Real.le_sqrt (by norm_num) (by positivity), le_inv_comm₀ (by positivity) ht0]
          norm_num; exact ht_925
        exact hr_53.trans hz_c.1
      have hC2_152 : (152 / 173 : ℝ) ^ 2 < C ^ 2 := by nlinarith only [hC_152, hC_pos]
      have hK_exact : 4 * (152 / 173 : ℝ) ^ 2 < K := by
        dsimp [K]; nlinarith only [hquad_gt2, hC2_152]
      have hKz' : 4 * (152 / 173 : ℝ) ^ 2 * (5 / 3) ≤ K * z := by
        have := mul_le_mul hK_exact.le hz_ge_53 (by norm_num) (by positivity)
        linarith only [this]
      linarith only [h5_le5, h7_np, hKz', hsm9, hzm2_lb]
    · rcases le_or_gt t (11 / 25) with ht_1125 | ht_1125
      · have hz_ge_32 : 3 / 2 ≤ z := by
          have hr_32 : 3 / 2 ≤ r := by
            rw [Real.le_sqrt (by norm_num) (by positivity), le_inv_comm₀ (by positivity) ht0]
            norm_num; linarith only [ht_1125]
          exact hr_32.trans hz_c.1
        have ht3_ge : (9 / 25 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht_925.le 3
        have ht3_le : t ^ 3 ≤ (11 / 25) ^ 3 := pow_le_pow_left₀ ht0.le ht_1125 3
        have hep_lo : 1018 / 1000 ≤ ep := by linarith only [hep_lo_t3, ht3_ge]
        have hep_hi : ep ≤ 53 / 50 := by linarith only [hep_ub, ht3_le]
        have hC_95 : 95 / 106 ≤ C := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 106)]
          nlinarith only [h19, hep_hi, hC_pos]
        have hquad_lo : 203 / 100 ≤ 4 * ep - 1 - ep ^ 2 := by
          have hd : 4 * ep - 1 - ep ^ 2 - (4 * (1018 / 1000) - 1 - (1018 / 1000) ^ 2) =
              (ep - 1018 / 1000) * (4 - ep - 1018 / 1000) := by ring
          have hp : 0 ≤ (ep - 1018 / 1000) * (4 - ep - 1018 / 1000) :=
            mul_nonneg (by linarith only [hep_lo]) (by linarith only [hep_hi])
          linarith only [hd, hp]
        have hK_lo : 2 * (203 / 100) * (95 / 106) ^ 2 ≤ K := by
          dsimp [K]
          have hC2 : (95 / 106 : ℝ) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by norm_num) hC_95 2
          nlinarith only [hquad_lo, hC2]
        have hKz : 2 * (203 / 100) * (95 / 106) ^ 2 * (3 / 2) ≤ K * z := by
          have := mul_le_mul hK_lo hz_ge_32 (by norm_num) (by positivity)
          linarith only [this]
        have hz52_ge : 27 / 10 ≤ z ^ ((5 : ℝ) / 2) := by
          have h1 : (3 / 2 : ℝ) ^ ((5 : ℝ) / 2) ≤ z ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) hz_ge_32 (by norm_num)
          have h2 : (27 / 10 : ℝ) ≤ (3 / 2 : ℝ) ^ ((5 : ℝ) / 2) := by
            rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
              Real.rpow_two, ← Real.sqrt_eq_rpow]
            have hs : 6 / 5 ≤ Real.sqrt (3 / 2) := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            nlinarith only [hs]
          exact h2.trans h1
        have h7_le : 7 * (1 - ep) * C * z ^ ((5 : ℝ) / 2) ≤
            -7 * (18 / 1000) * (95 / 106) * (27 / 10) := by
          have h1 : 7 * (18 / 1000) * (95 / 106) * (27 / 10) ≤
              7 * (ep - 1) * C * z ^ ((5 : ℝ) / 2) := by
            have ha : (18 / 1000 : ℝ) ≤ ep - 1 := by linarith only [hep_lo]
            have hm1 : 7 * (18 / 1000) * (95 / 106) ≤ 7 * (ep - 1) * C := by
              nlinarith only [ha, hC_95]
            exact mul_le_mul hm1 hz52_ge (by norm_num) (by positivity)
          linarith only [h1]
        have hsm : ep * (ep - 1) * C ^ 3 * z ^ (-(1 : ℝ) / 2) ≤ (53 / 50) * (3 / 50) := by
          have h1 : ep * (ep - 1) ≤ (53 / 50) * (3 / 50) := by nlinarith only [hep_gt1, hep_hi]
          have hCz : C ^ 3 * z ^ (-(1 : ℝ) / 2) ≤ 1 := by
            nlinarith only [hC3_le1, hpm12_le1, hC3_nn, hz_m12_nn]
          have hprod : ep * (ep - 1) * C ^ 3 * z ^ (-(1 : ℝ) / 2) =
              (ep * (ep - 1)) * (C ^ 3 * z ^ (-(1 : ℝ) / 2)) := by ring
          have hm : (ep * (ep - 1)) * (C ^ 3 * z ^ (-(1 : ℝ) / 2)) ≤ (ep * (ep - 1)) * 1 :=
            mul_le_mul_of_nonneg_left hCz (mul_nonneg hep_pos.le (sub_nonneg.mpr hep_gt1.le))
          linarith only [hprod, hm, h1]
        have hzm2_95 : (19 / 20 : ℝ) ^ 2 * (95 / 106) ^ 2 / 4 ≤
            ep ^ 2 * C ^ 4 * z ^ (-2 : ℝ) := by
          have hce2 : (19 / 20 : ℝ) ^ 2 ≤ (ep * C) ^ 2 := by nlinarith only [h19, hep_pos, hC_pos]
          have hc2 : (95 / 106 : ℝ) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by norm_num) hC_95 2
          have hprod1 : (19 / 20 : ℝ) ^ 2 * (95 / 106) ^ 2 ≤ ep ^ 2 * C ^ 4 := by
            have heq : ep ^ 2 * C ^ 4 = (ep * C) ^ 2 * C ^ 2 := by ring
            rw [heq]; exact mul_le_mul hce2 hc2 (by positivity) (by positivity)
          have hm := mul_le_mul hprod1 hz2_lt4 (by norm_num) (by positivity)
          linarith only [hm]
        linarith only [h5_le5, h7_le, hKz, hsm, hzm2_95]
      · have ht3_ge : (11 / 25 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht_1125.le 3
        have hep_lo : 1034 / 1000 ≤ ep := by linarith only [hep_lo_t3, ht3_ge]
        have hquad_lo : 206 / 100 ≤ 4 * ep - 1 - ep ^ 2 := by
          have hd : 4 * ep - 1 - ep ^ 2 - (4 * (1034 / 1000) - 1 - (1034 / 1000) ^ 2) =
              (ep - 1034 / 1000) * (4 - ep - 1034 / 1000) := by ring
          have hp : 0 ≤ (ep - 1034 / 1000) * (4 - ep - 1034 / 1000) :=
            mul_nonneg (by linarith only [hep_lo]) (by linarith only [hep_173])
          linarith only [hd, hp]
        have hK_lo : 2 * (206 / 100) * (152 / 173) ^ 2 ≤ K := by
          dsimp [K]
          have hC2 : (152 / 173 : ℝ) ^ 2 ≤ C ^ 2 := by nlinarith only [hC_152, hC_pos]
          nlinarith only [hquad_lo, hC2]
        have hKz : 2 * (206 / 100) * (152 / 173) ^ 2 * (1414 / 1000) ≤ K * z := by
          have hz_1414 : (1414 / 1000 : ℝ) ≤ z := by linarith only [hr_gt1414, hz_c.1]
          have := mul_le_mul hK_lo hz_1414 (by norm_num) (by positivity)
          linarith only [this]
        have hz52_ge : 237 / 100 ≤ z ^ ((5 : ℝ) / 2) := by
          have hsq2 : Real.sqrt 2 ≤ z := hr_gt_sq2.le.trans hz_c.1
          have h1 : (Real.sqrt 2) ^ ((5 : ℝ) / 2) ≤ z ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (Real.sqrt_nonneg 2) hsq2 (by norm_num)
          have h2 : (237 / 100 : ℝ) ≤ (Real.sqrt 2) ^ ((5 : ℝ) / 2) := by
            rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num,
              Real.rpow_add (Real.sqrt_pos.mpr zero_lt_two),
              Real.rpow_two, Real.sq_sqrt zero_le_two, ← Real.sqrt_eq_rpow]
            have h4 : (237 / 100 : ℝ) ^ 2 ≤ 4 * Real.sqrt 2 := by
              have h8 : ((237 / 100 : ℝ) ^ 2) ^ 2 ≤ 4 ^ 2 * 2 := by norm_num
              have hpos : 0 < 4 * Real.sqrt 2 := by positivity
              nlinarith only [h8, hpos, Real.sq_sqrt zero_le_two]
            have hpos2 : 0 ≤ 2 * Real.sqrt (Real.sqrt 2) := by positivity
            nlinarith only [h4, Real.sq_sqrt (Real.sqrt_nonneg 2), hpos2]
          exact h2.trans h1
        have h7_le : 7 * (1 - ep) * C * z ^ ((5 : ℝ) / 2) ≤
            -7 * (34 / 1000) * (152 / 173) * (237 / 100) := by
          have h1 : 7 * (34 / 1000) * (152 / 173) * (237 / 100) ≤
              7 * (ep - 1) * C * z ^ ((5 : ℝ) / 2) := by
            have ha : (34 / 1000 : ℝ) ≤ ep - 1 := by linarith only [hep_lo]
            have hm1 : 7 * (34 / 1000) * (152 / 173) ≤ 7 * (ep - 1) * C := by
              nlinarith only [ha, hC_152]
            exact mul_le_mul hm1 hz52_ge (by norm_num) (by positivity)
          linarith only [h1]
        linarith only [h5_le5, h7_le, hKz, hsm9, hzm2_lb]

private lemma residueFunc_partialPlus_Q_lt_one {t q C ep z : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hz_c : z ∈ Icc (Real.sqrt t⁻¹) t⁻¹)
    (hq_pos : 0 < q) (hep_gt1 : 1 < ep) (hep_ub : ep < 1 + (13 / 20) * t ^ 3)
    (hC_pos : 0 < C) (hC_lt1 : C < 1) (h19 : 19 / 20 < C * ep)
    (hQ_lt1 : q * (1 + ep) / 2 < 1) (hR2_lt : residueFunc t⁻¹ q C ep < -5) :
    residueFunc z q C ep ≤ 0 := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have hep_173 : ep < 173 / 160 := by linarith only [hep_ub, ht3_lt]
  have hep_pos : 0 < ep := by linarith only [hep_gt1]
  have hC_152 : 152 / 173 < C := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 173)]
    nlinarith only [h19, hep_173, hC_pos]
  set r := Real.sqrt t⁻¹
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_gt_sq2 : Real.sqrt 2 < r := Real.sqrt_lt_sqrt (by norm_num) hT
  have hr_gt1414 : 1414 / 1000 < r := by
    have : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
    exact this.trans hr_gt_sq2
  have hz_pos : 0 < z := lt_of_lt_of_le (by linarith only [hr_gt1414]) hz_c.1
  set Q := q * (1 + ep) / 2
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  set K := 2 * (4 * ep - 1 - ep ^ 2) * C ^ 2
  have hquad_gt2 : 2 < 4 * ep - 1 - ep ^ 2 := by nlinarith only [hep_gt1, hep_173]
  have hK_gt3 : 3 < K := by
    dsimp [K]
    have hC2 : (152 / 173 : ℝ) ^ 2 < C ^ 2 := by nlinarith only [hC_152, hC_pos]
    nlinarith only [hquad_gt2, hC2]
  have hres_z : residueFunc z q C ep = 5 * (1 - Q ^ 2) * z ^ 4 + 5 * Q ^ 2 +
      7 * (1 - ep) * C * z ^ ((5 : ℝ) / 2) - K * z +
      ep * (ep - 1) * C ^ 3 * z ^ (-(1 : ℝ) / 2) -
      ep ^ 2 * C ^ 4 * z ^ (-2 : ℝ) := by
    rw [residueFunc_expr]; dsimp [Q, K]; ring
  have hpm12_le1 : z ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hz_c.1, hr_gt1414]) (by norm_num)
  have hz_m12_nn : 0 ≤ z ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hz_pos.le _
  have hC3_le1 : C ^ 3 ≤ 1 := pow_le_one₀ hC_pos.le hC_lt1.le
  have hC3_nn : 0 ≤ C ^ 3 := pow_nonneg hC_pos.le 3
  have hep_sm9 : ep * (ep - 1) < 9 / 100 := by nlinarith only [hep_gt1, hep_173]
  have hzm2_nonneg : 0 ≤ ep ^ 2 * C ^ 4 * z ^ (-2 : ℝ) := by positivity
  set s := z * t
  have hs_pos : 0 < s := mul_pos hz_pos ht0
  have hs_le1 : s ≤ 1 := by
    dsimp [s]
    calc z * t ≤ t⁻¹ * t := mul_le_mul_of_nonneg_right hz_c.2 ht0.le
      _ = 1 := inv_mul_cancel₀ ht0.ne'
  have hz_eq : z = s * t⁻¹ := by dsimp [s]; field_simp [ht0.ne']
  have ht_le_s2 : t ≤ s ^ 2 := by
    have hsq : r ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hr_pos.le hz_c.1 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hmul : t⁻¹ * t ^ 2 ≤ z ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
    have heq1 : t⁻¹ * t ^ 2 = t := by field_simp [ht0.ne']
    have heq2 : z ^ 2 * t ^ 2 = s ^ 2 := by dsimp [s]; ring
    linarith only [hmul, heq1, heq2]
  have hsqrt_t_le_s : Real.sqrt t ≤ s := by
    rw [Real.sqrt_le_iff]; exact ⟨hs_pos.le, ht_le_s2⟩
  have h1mQ : 0 < 1 - Q ^ 2 := by nlinarith only [hQ_pos, hQ_lt1]
  have h5Q2 : 5 * Q ^ 2 < 5 := by nlinarith only [hQ_pos, hQ_lt1]
  have hprod_t52 : (t⁻¹) ^ ((5 : ℝ) / 2) * t ^ 3 = Real.sqrt t := by
    set w := Real.sqrt t
    have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
    have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
    have ht52 : (t⁻¹) ^ ((5 : ℝ) / 2) = (w⁻¹) ^ 5 := by
      rw [Real.inv_rpow ht0.le, ht_eq, ← Real.rpow_natCast w 2, ← Real.rpow_mul hw_pos.le,
        show ((2 : ℕ) : ℝ) * (5 / 2) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    rw [ht52, ht_eq]
    field_simp [hw_pos.ne']
  have h7_T_ub : 7 * (ep - 1) * C * (t⁻¹) ^ ((5 : ℝ) / 2) ≤ (91 / 20) * Real.sqrt t := by
    have hep_3 : 7 * (ep - 1) * C ≤ 7 * ((13 / 20) * t ^ 3) * 1 := by
      have h1 : ep - 1 ≤ (13 / 20) * t ^ 3 := by linarith only [hep_ub]
      have h2 : 7 * (ep - 1) * C ≤ 7 * (ep - 1) * 1 :=
        mul_le_mul_of_nonneg_left hC_lt1.le (by linarith only [hep_gt1])
      linarith only [h1, h2]
    have hp52_nn : 0 ≤ (t⁻¹) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    calc 7 * (ep - 1) * C * (t⁻¹) ^ ((5 : ℝ) / 2)
        ≤ 7 * ((13 / 20) * t ^ 3) * 1 * (t⁻¹) ^ ((5 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hep_3 hp52_nn
      _ = (91 / 20) * ((t⁻¹) ^ ((5 : ℝ) / 2) * t ^ 3) := by ring
      _ = (91 / 20) * Real.sqrt t := by rw [hprod_t52]
  have hR2_unfold : 5 * (1 - Q ^ 2) * (t⁻¹) ^ 4 + 5 * Q ^ 2 +
      7 * (1 - ep) * C * (t⁻¹) ^ ((5 : ℝ) / 2) - K * t⁻¹ +
      ep * (ep - 1) * C ^ 3 * (t⁻¹) ^ (-(1 : ℝ) / 2) -
      ep ^ 2 * C ^ 4 * (t⁻¹) ^ (-2 : ℝ) < -5 := by
    convert hR2_lt using 1; rw [residueFunc_expr]; dsimp [Q, K]; ring
  rcases le_or_gt s (1 / 2) with hs_half | hs_gt_half
  · have ht_14 : t ≤ 1 / 4 := by nlinarith only [ht_le_s2, hs_pos, hs_half]
    have hT_4 : 4 ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht0]; norm_num; exact ht_14
    have ht2_le : t ^ 2 ≤ 1 / 16 := by nlinarith only [ht0, ht_14]
    have ht3_le : t ^ 3 ≤ 1 / 64 := by nlinarith only [ht0, ht_14, ht2_le]
    have hsqrt_le : Real.sqrt t ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; exact ht_14
    have hTm2_ub : ep ^ 2 * C ^ 4 * (t⁻¹) ^ (-2 : ℝ) ≤ 1 / 10 := by
      have hpm2 : (t⁻¹) ^ (-2 : ℝ) = t ^ 2 := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg (by positivity),
          Real.rpow_ofNat, inv_pow, inv_inv]
      have hep2 : ep ^ 2 ≤ 6 / 5 := by nlinarith only [hep_gt1, hep_173]
      have hC4 : C ^ 4 ≤ 1 := pow_le_one₀ hC_pos.le hC_lt1.le
      rw [hpm2]
      have hm1 : ep ^ 2 * C ^ 4 ≤ 6 / 5 := by nlinarith only [hep2, hC4, pow_nonneg hC_pos.le 4]
      nlinarith only [hm1, ht2_le, sq_nonneg t]
    have hAT4_lt : 5 * (1 - Q ^ 2) * (t⁻¹) ^ 4 < K * t⁻¹ := by
      have h5Q2_nn : 0 ≤ 5 * Q ^ 2 := by positivity
      have h7_gt : -(91 / 40 : ℝ) ≤ 7 * (1 - ep) * C * (t⁻¹) ^ ((5 : ℝ) / 2) := by
        nlinarith only [h7_T_ub, hsqrt_le]
      have h_sm_nn : 0 ≤ ep * (ep - 1) * C ^ 3 * (t⁻¹) ^ (-(1 : ℝ) / 2) := by
        have : 0 ≤ (t⁻¹) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
        have : 0 ≤ ep - 1 := by linarith only [hep_gt1]
        positivity
      linarith only [hR2_unfold, h5Q2_nn, h7_gt, h_sm_nn, hTm2_ub]
    have hz4_eq : z ^ 4 = (t⁻¹) ^ 4 * s ^ 4 := by rw [hz_eq]; ring
    have hs4_le : s ^ 4 ≤ (1 / 8) * s := by
      calc s ^ 4 = s * s ^ 3 := by ring
        _ ≤ s * (1 / 2) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs_half 3) hs_pos.le
        _ = (1 / 8) * s := by ring
    have hA_z4 : 5 * (1 - Q ^ 2) * z ^ 4 ≤ (1 / 8) * (K * z) := by
      calc 5 * (1 - Q ^ 2) * z ^ 4 = (5 * (1 - Q ^ 2) * (t⁻¹) ^ 4) * s ^ 4 := by
            rw [hz4_eq]; ring
        _ ≤ (K * t⁻¹) * ((1 / 8) * s) :=
            mul_le_mul hAT4_lt.le hs4_le (pow_nonneg hs_pos.le 4) (by positivity)
        _ = (1 / 8) * (K * z) := by rw [hz_eq]; ring
    have hz_ge2 : 2 ≤ z := by
      have hr_2 : 2 ≤ r := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hT_4]
      exact hr_2.trans hz_c.1
    have hKz_gt : 6 ≤ K * z := by nlinarith only [hK_gt3, hz_ge2]
    have h1m_np : 7 * (1 - ep) * C * z ^ ((5 : ℝ) / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith only [hep_gt1])) hC_pos.le)
        (Real.rpow_nonneg hz_pos.le _)
    have hsm_z : ep * (ep - 1) * C ^ 3 * z ^ (-(1 : ℝ) / 2) ≤ 1 / 50 := by
      have h1 : ep * (ep - 1) ≤ (173 / 160) * ((13 / 20) * (1 / 64)) := by
        nlinarith only [hep_gt1, hep_ub, hep_173, ht3_le]
      have hCz : C ^ 3 * z ^ (-(1 : ℝ) / 2) ≤ 1 := by
        nlinarith only [hC3_le1, hpm12_le1, hC3_nn, hz_m12_nn]
      have hprod : ep * (ep - 1) * C ^ 3 * z ^ (-(1 : ℝ) / 2) =
          (ep * (ep - 1)) * (C ^ 3 * z ^ (-(1 : ℝ) / 2)) := by ring
      have hm : (ep * (ep - 1)) * (C ^ 3 * z ^ (-(1 : ℝ) / 2)) ≤ (ep * (ep - 1)) * 1 :=
        mul_le_mul_of_nonneg_left hCz (mul_nonneg hep_pos.le (sub_nonneg.mpr hep_gt1.le))
      linarith only [hprod, hm, h1]
    rw [hres_z]; linarith only [hA_z4, h5Q2, h1m_np, hKz_gt, hsm_z, hzm2_nonneg]
  · have hs_Icc : s ∈ Icc (1 / 2) 1 := ⟨hs_gt_half.le, hs_le1⟩
    have hs2_le_s : s ^ 2 ≤ s := by nlinarith only [hs_pos, hs_le1]
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hR_scale : residueFunc z q C ep - s ^ 2 * residueFunc t⁻¹ q C ep =
        5 * (1 - Q ^ 2) * (t⁻¹) ^ 4 * (s ^ 4 - s ^ 2) +
        5 * Q ^ 2 * (1 - s ^ 2) +
        7 * (ep - 1) * C * (t⁻¹) ^ ((5 : ℝ) / 2) * (s ^ 2 - s ^ ((5 : ℝ) / 2)) -
        s * (1 - s) * (K * t⁻¹) +
        ep * (ep - 1) * C ^ 3 * (t⁻¹) ^ (-(1 : ℝ) / 2) * (s ^ (-(1 : ℝ) / 2) - s ^ 2) -
        ep ^ 2 * C ^ 4 * (t⁻¹) ^ (-2 : ℝ) * (s ^ (-2 : ℝ) - s ^ 2) := by
      rw [hres_z, show residueFunc t⁻¹ q C ep = 5 * (1 - Q ^ 2) * (t⁻¹) ^ 4 + 5 * Q ^ 2 +
          7 * (1 - ep) * C * (t⁻¹) ^ ((5 : ℝ) / 2) - K * t⁻¹ +
          ep * (ep - 1) * C ^ 3 * (t⁻¹) ^ (-(1 : ℝ) / 2) -
          ep ^ 2 * C ^ 4 * (t⁻¹) ^ (-2 : ℝ) by rw [residueFunc_expr]; dsimp [Q, K]; ring]
      simp_rw [hz_eq, Real.mul_rpow hs_pos.le (inv_nonneg.mpr ht0.le)]
      ring
    have hterm_54 : 5 * (1 - Q ^ 2) * (t⁻¹) ^ 4 * (s ^ 4 - s ^ 2) ≤ 0 := by
      have hs42 : s ^ 4 - s ^ 2 ≤ 0 := by
        have : s ^ 4 ≤ s ^ 2 := by nlinarith only [hs_pos, hs_le1, hs2_le_s]
        linarith only [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hs42
    have hterm_5Q : 5 * Q ^ 2 * (1 - s ^ 2) ≤ 5 * (1 - s ^ 2) := by
      have : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs_pos, hs_le1]
      nlinarith only [h5Q2, this]
    have h1msq : 1 - Real.sqrt s ≤ (3 / 5) * (1 - s) := by
      have h49 : 2 / 3 ≤ Real.sqrt s := by
        rw [Real.le_sqrt (by norm_num) hs_pos.le]; norm_num; linarith only [hs_gt_half]
      have hden : 5 / 3 ≤ 1 + Real.sqrt s := by linarith only [h49]
      have hmul : (1 - Real.sqrt s) * (1 + Real.sqrt s) = 1 - s := by
        nlinarith only [Real.sq_sqrt hs_pos.le]
      have hnn : 0 ≤ 1 - Real.sqrt s := sub_nonneg.mpr (Real.sqrt_le_one.mpr hs_le1)
      nlinarith only [hmul, hden, hnn]
    have hs52_eq : s ^ 2 - s ^ ((5 : ℝ) / 2) = s ^ 2 * (1 - Real.sqrt s) := by
      have heq : s ^ ((5 : ℝ) / 2) = s ^ 2 * Real.sqrt s := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hs_pos]; norm_num
      rw [heq]; ring
    have hs2_52_nn : 0 ≤ s ^ 2 - s ^ ((5 : ℝ) / 2) := by
      rw [hs52_eq]
      exact mul_nonneg hs2_nn (sub_nonneg.mpr (Real.sqrt_le_one.mpr hs_le1))
    have hterm_7_base : 7 * (ep - 1) * C * (t⁻¹) ^ ((5 : ℝ) / 2) * (s ^ 2 - s ^ ((5 : ℝ) / 2)) ≤
        (273 / 100) * Real.sqrt t * s ^ 2 * (1 - s) := by
      have hm1 : 7 * (ep - 1) * C * (t⁻¹) ^ ((5 : ℝ) / 2) * (s ^ 2 - s ^ ((5 : ℝ) / 2)) ≤
          ((91 / 20) * Real.sqrt t) * (s ^ 2 * ((3 / 5) * (1 - s))) := by
        have hsub : s ^ 2 - s ^ ((5 : ℝ) / 2) ≤ s ^ 2 * ((3 / 5) * (1 - s)) := by
          rw [hs52_eq]; exact mul_le_mul_of_nonneg_left h1msq hs2_nn
        exact mul_le_mul h7_T_ub hsub hs2_52_nn (by positivity)
      linarith only [hm1]
    have hsm_diff : s ^ (-(1 : ℝ) / 2) - s ^ 2 ≤ (5 / 2) * (1 - s) := by
      set u := Real.sqrt s
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hs_pos
      have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr hs_le1
      have hu_ge7 : 7 / 10 ≤ u := by
        rw [Real.le_sqrt (by norm_num) hs_pos.le]; norm_num; linarith only [hs_gt_half]
      have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs_pos.le).symm
      have hsm : s ^ (-(1 : ℝ) / 2) = u⁻¹ := by
        rw [hs_eq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
        norm_num; rw [Real.rpow_neg_one]
      rw [hsm, hs_eq]
      have heq1 : u⁻¹ - (u ^ 2) ^ 2 = (1 - u) * (1 + u + u ^ 2 + u ^ 3 + u ^ 4) / u := by
        field_simp [hu_pos.ne']; ring
      have heq2 : (5 / 2 : ℝ) * (1 - u ^ 2) = (5 / 2) * (1 - u) * (1 + u) := by ring
      rw [heq1, heq2, div_le_iff₀ hu_pos]
      have hpoly_nn : 0 ≤ 2 * u ^ 3 + 4 * u ^ 2 + u - 2 := by
        have h1 : (7 / 10 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith only [hu_ge7]
        have h2 : (7 / 10 : ℝ) ^ 3 ≤ u ^ 3 := by nlinarith only [hu_ge7, h1]
        linarith only [hu_ge7, h1, h2]
      have hdiff : (5 / 2) * (1 - u) * (1 + u) * u -
          (1 - u) * (1 + u + u ^ 2 + u ^ 3 + u ^ 4) =
          (1 / 2) * (1 - u) ^ 2 * (2 * u ^ 3 + 4 * u ^ 2 + u - 2) := by ring
      have hprod := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (sq_nonneg (1 - u))) hpoly_nn
      linarith only [hdiff, hprod]
    have hsm_nn : 0 ≤ s ^ (-(1 : ℝ) / 2) - s ^ 2 := by
      have h1 : s ^ 2 ≤ 1 := pow_le_one₀ hs_pos.le hs_le1
      have h2 : 1 ≤ s ^ (-(1 : ℝ) / 2) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs_pos hs_le1 (by norm_num)
      linarith only [h1, h2]
    have hterm_ep3_base : ep * (ep - 1) * C ^ 3 * (t⁻¹) ^ (-(1 : ℝ) / 2) *
        (s ^ (-(1 : ℝ) / 2) - s ^ 2) ≤ (9 / 40) * Real.sqrt t * (1 - s) := by
      have hsqrt_t : (t⁻¹) ^ (-(1 : ℝ) / 2) = Real.sqrt t := by
        rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
        congr 1; norm_num
      rw [hsqrt_t]
      have h1 : ep * (ep - 1) * C ^ 3 * Real.sqrt t ≤ (9 / 100) * Real.sqrt t := by
        have ha : ep * (ep - 1) * C ^ 3 ≤ 9 / 100 := by
          have hC3 : C ^ 3 ≤ 1 := hC3_le1
          nlinarith only [hep_sm9, hC3, hC3_nn, hep_gt1]
        exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg t)
      have hm := mul_le_mul h1 hsm_diff hsm_nn (by positivity)
      linarith only [hm]
    have hterm_ep4_np : 0 ≤ ep ^ 2 * C ^ 4 * (t⁻¹) ^ (-2 : ℝ) * (s ^ (-2 : ℝ) - s ^ 2) := by
      have h1 : s ^ 2 ≤ 1 := pow_le_one₀ hs_pos.le hs_le1
      have h2 : 1 ≤ s ^ (-2 : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs_pos hs_le1 (by norm_num)
      have hpm2_nn : 0 ≤ (t⁻¹) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
      have hsub : 0 ≤ s ^ (-2 : ℝ) - s ^ 2 := sub_nonneg.mpr (h1.trans h2)
      positivity
    have hs2_R2 : s ^ 2 * residueFunc t⁻¹ q C ep ≤ -(5 : ℝ) * s ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hR2_lt.le hs2_nn
      linarith only [hm]
    have hR_le : residueFunc z q C ep ≤ 5 * (1 - s ^ 2) - 5 * s ^ 2 +
        (273 / 100) * Real.sqrt t * s ^ 2 * (1 - s) -
        s * (1 - s) * (K * t⁻¹) + (9 / 40) * Real.sqrt t * (1 - s) := by
      linarith only [hR_scale, hs2_R2, hterm_54, hterm_5Q, hterm_7_base, hterm_ep3_base,
        hterm_ep4_np]
    rcases le_or_gt s (7 / 10) with hs_70 | hs_70
    · have hT_s2 : s⁻¹ ^ 2 ≤ t⁻¹ := by
        have heq : s⁻¹ ^ 2 = (s ^ 2)⁻¹ := inv_pow s 2
        rw [heq, inv_le_inv₀ (by positivity) ht0]
        exact ht_le_s2
      have hKT : s * (1 - s) * (3 * s⁻¹ ^ 2) ≤ s * (1 - s) * (K * t⁻¹) := by
        have h3s : 3 * s⁻¹ ^ 2 ≤ K * t⁻¹ :=
          mul_le_mul hK_gt3.le hT_s2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h3s (mul_nonneg hs_pos.le (sub_nonneg.mpr hs_le1))
      have hKT_eq : s * (1 - s) * (3 * s⁻¹ ^ 2) * s = 3 * (1 - s) := by
        field_simp [hs_pos.ne']
      have h7_s : (273 / 100) * Real.sqrt t * s ^ 2 * (1 - s) ≤
          (273 / 100) * s ^ 3 * (1 - s) := by
        have h1 : (273 / 100) * Real.sqrt t ≤ (273 / 100) * s := by
          linarith only [hsqrt_t_le_s]
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hs2_nn)
          (sub_nonneg.mpr hs_le1)
        have heq : (273 / 100) * s * s ^ 2 * (1 - s) = (273 / 100) * s ^ 3 * (1 - s) := by ring
        linarith only [hm, heq]
      have h3_s : (9 / 40) * Real.sqrt t * (1 - s) ≤ (9 / 40) * s * (1 - s) := by
        have h1 : (9 / 40) * Real.sqrt t ≤ (9 / 40) * s := by linarith only [hsqrt_t_le_s]
        exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hs_le1)
      have hm := mul_le_mul_of_nonneg_right (show residueFunc z q C ep ≤ 5 - 10 * s ^ 2 +
          (273 / 100) * s ^ 3 * (1 - s) - s * (1 - s) * (3 * s⁻¹ ^ 2) +
          (9 / 40) * s * (1 - s) by linarith only [hR_le, hKT, h7_s, h3_s]) hs_pos.le
      have hexp : (5 - 10 * s ^ 2 + (273 / 100) * s ^ 3 * (1 - s) -
          s * (1 - s) * (3 * s⁻¹ ^ 2) + (9 / 40) * s * (1 - s)) * s =
          -( -(s * (5 - 10 * s ^ 2) - 3 * (1 - s) + (273 / 100) * s ^ 4 * (1 - s) +
            (9 / 40) * s ^ 2 * (1 - s))) := by
        have : s * (1 - s) * (3 * s⁻¹ ^ 2) * s = 3 * (1 - s) := hKT_eq
        linarith only [this, show (5 - 10 * s ^ 2 + (273 / 100) * s ^ 3 * (1 - s) -
            s * (1 - s) * (3 * s⁻¹ ^ 2) + (9 / 40) * s * (1 - s)) * s =
          s * (5 - 10 * s ^ 2) + (273 / 100) * s ^ 4 * (1 - s) + (9 / 40) * s ^ 2 * (1 - s) -
            s * (1 - s) * (3 * s⁻¹ ^ 2) * s by ring]
      have hpoly := residue_cert_half_70 hs_Icc.1 hs_70
      rw [hexp] at hm
      have hrs_np : residueFunc z q C ep * s ≤ 0 := by linarith only [hm, hpoly]
      exact nonpos_of_mul_nonpos_left hrs_np hs_pos
    · have hsqrt_t_57 : Real.sqrt t ≤ 5 / 7 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num; linarith only [ht1]
      have hKT : s * (1 - s) * 6 ≤ s * (1 - s) * (K * t⁻¹) := by
        have h6 : 6 ≤ K * t⁻¹ := by nlinarith only [hK_gt3, hT]
        exact mul_le_mul_of_nonneg_left h6 (mul_nonneg hs_pos.le (sub_nonneg.mpr hs_le1))
      have h7_s : (273 / 100) * Real.sqrt t * s ^ 2 * (1 - s) ≤
          (39 / 20) * s ^ 2 * (1 - s) := by
        have h1 : (273 / 100) * Real.sqrt t ≤ 39 / 20 := by nlinarith only [hsqrt_t_57]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hs2_nn)
          (sub_nonneg.mpr hs_le1)
      have h3_s : (9 / 40) * Real.sqrt t * (1 - s) ≤ (9 / 56) * (1 - s) := by
        have h1 : (9 / 40) * Real.sqrt t ≤ 9 / 56 := by nlinarith only [hsqrt_t_57]
        exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hs_le1)
      have hpoly := residue_cert_70_one hs_70.le hs_le1
      linarith only [hR_le, hKT, h7_s, h3_s, hpoly]

/-- Boundary-layer residue nonpositivity for `yPartialPlus B t` across `1 ≤ B` and
`t ∈ (0, 1 / 2)` on `z ∈ [√(t⁻¹), t⁻¹]`. -/
theorem residueFunc_partialPlus_nonpos_half {B t z : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hz_c : z ∈ Icc (Real.sqrt t⁻¹) t⁻¹) :
    residueFunc z (qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) ≤ 0 := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  obtain ⟨hc0_lo, hc0_hi, _, _, _, _, _⟩ := partialPlus_firstIterate_bounds hB ht
  obtain ⟨hq2_ge, _, _, _, _, h19, hc2_736, hc2_hi, hR2_lt⟩ :=
    partialPlus_param_bounds_half hB ht
  set q := qTwoPlus B t; set C := cTwoPlus B t; set ep := epsPlus B t
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, by linarith only [ht1]⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_lo_t3 : 1 + (2 / 5) * t ^ 3 < ep := by dsimp [ep]; rw [epsPlus_def]; exact hep_mem.1
  have hep_gt1 : 1 < ep := by linarith only [hep_lo_t3, ht3_pos]
  have hep_ub : ep < 1 + (13 / 20) * t ^ 3 := by dsimp [ep]; rw [epsPlus_def]; exact hep_mem.2
  have hep_pos : 0 < ep := by linarith only [hep_gt1]
  have hC_pos : 0 < C := lt_trans (by norm_num) hc2_736
  have hC_lt1 : C < 1 := lt_trans hc2_hi ((inv_lt_one₀ hep_pos).mpr hep_gt1)
  have hq_pos : 0 < q := by
    have : 37 / 40 < qZeroPlus t := by rw [qZeroPlus_def]; linarith only [ht3_lt]
    linarith only [this, hq2_ge, show (0 : ℝ) ≤ t ^ 4 by positivity]
  rcases le_or_gt 1 (q * (1 + ep) / 2) with hQ_ge1 | hQ_lt1
  · exact residueFunc_partialPlus_Q_ge_one ht hz_c hep_lo_t3 hep_ub hC_pos hC_lt1 h19 hQ_ge1
  · exact residueFunc_partialPlus_Q_lt_one ht hz_c hq_pos hep_gt1 hep_ub hC_pos hC_lt1 h19 hQ_lt1
      hR2_lt

end Papers.arxiv_2311_04065
