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
public import Papers.arxiv_2311_04065.EnvelopesMajorantIterates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04065.EnvelopesMajorantCertsTwoThirds
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Partial Boundary-Layer Majorant Comparison on `[1 / 2, 2 / 3)`

Extends Proposition 5.3 (`yHeat_le_yPartialPlus`) from `t ∈ (0, 1 / 2)` to the full
boundary-layer regime `t ∈ [1 / 2, 2 / 3)` for `1 ≤ B`, proving
`yHeat_le_yPartialPlus_two_thirds`.

## Source correspondence

* `heat-arxiv.tex`, Section 5.2.

## Formalization Notes

None in the `[1 / 2, 2 / 3)` partial-majorant estimates formalized here (all results are proved
under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2311_04065

open Set Topology

/-! ### 4. Second-Iterate Scale-Factor Bounds (`qTwoPlus`) on `[1 / 2, 2 / 3)` -/

private lemma fourth_root_half1_bounds {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 7 / 12) :
    84089 / 100000 ≤ t ^ ((1 : ℝ) / 4) ∧ t ^ ((1 : ℝ) / 4) ≤ 17479 / 20000 := by
  have ht0 : 0 < t := by linarith
  have hw := fourth_root_t_props ht0
  set w := t ^ ((1 : ℝ) / 4)
  refine ⟨?_, ?_⟩
  · by_contra h; rw [not_le] at h
    have : w ^ 4 < (84089 / 100000 : ℝ) ^ 4 := pow_lt_pow_left₀ h hw.1.le (by norm_num)
    linarith [hw.2.2, ht1]
  · by_contra h; rw [not_le] at h
    have : (17479 / 20000 : ℝ) ^ 4 < w ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    linarith [hw.2.2, ht2]

private lemma fourth_root_half2_bounds {t : ℝ} (ht1 : 7 / 12 ≤ t) (ht2 : t < 2 / 3) :
    87393 / 100000 ≤ t ^ ((1 : ℝ) / 4) ∧ t ^ ((1 : ℝ) / 4) ≤ 90361 / 100000 := by
  have ht0 : 0 < t := by linarith
  have hw := fourth_root_t_props ht0
  set w := t ^ ((1 : ℝ) / 4)
  refine ⟨?_, ?_⟩
  · by_contra h; rw [not_le] at h
    have : w ^ 4 < (87393 / 100000 : ℝ) ^ 4 := pow_lt_pow_left₀ h hw.1.le (by norm_num)
    linarith [hw.2.2, ht1]
  · by_contra h; rw [not_le] at h
    have : (90361 / 100000 : ℝ) ^ 4 < w ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    linarith [hw.2.2, ht2]

private lemma epsPlus_coarse_two_thirds {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) :
    1 < epsPlus B t ∧ epsPlus B t < 118 / 100 ∧ 0 < epsPlus B t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hep_tight := epsPlus_tight_two_thirds hB ht
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 8 / 27 := by
    have h1 := pow_lt_pow_left₀ ht.2 ht0.le (by norm_num : 3 ≠ 0)
    norm_num at h1; exact h1
  have hep_gt1 : 1 < epsPlus B t := by linarith only [hep_tight.1, ht3_pos]
  have hep_lt : epsPlus B t < 118 / 100 := by linarith only [hep_tight.2, ht3_lt]
  exact ⟨hep_gt1, hep_lt, zero_lt_one.trans hep_gt1⟩

private lemma cOnePlus_and_qTwoPlus_bounds_two_thirds {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) :
    0 < cOnePlus B t ∧ cOnePlus B t < (epsPlus B t)⁻¹ ∧
      residueFunc t⁻¹ (qOnePlus B t) (cOnePlus B t) (epsPlus B t) < 0 ∧
      qTwoPlus B t < qOnePlus B t ∧
      1 < qTwoPlus B t * (1 + epsPlus B t) / 2 ∧
      0 < qTwoPlus B t ∧
      (t ≤ 7 / 12 → qTwoPlus B t ≤ 6 / 5 ∧
        Q2QuadW1 (t ^ ((1 : ℝ) / 4)) ≤ qTwoPlus B t * (1 + epsPlus B t) / 2 ∧
        1 < Q2QuadW1 (t ^ ((1 : ℝ) / 4))) ∧
      (7 / 12 ≤ t → qTwoPlus B t ≤ 142 / 100 ∧
        Q2QuadW2 (t ^ ((1 : ℝ) / 4)) ≤ qTwoPlus B t * (1 + epsPlus B t) / 2 ∧
        1 < Q2QuadW2 (t ^ ((1 : ℝ) / 4))) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hT1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr (by linarith [ht.2])
  have hZ1 : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hT1 (by norm_num)
  have hep_tight := epsPlus_tight_two_thirds hB ht
  obtain ⟨hep_gt1, hep_lt, hep_pos⟩ := epsPlus_coarse_two_thirds hB ht
  have hq1_glob := qOnePlus_global_bounds_two_thirds hB ht
  have hq1_pos : 0 < qOnePlus B t := by linarith only [hq1_glob.1]
  have hsqrt2 : 1414 / 1000 < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hL1 : 1 < (3 / 2) * Real.sqrt 2 * (B / qOnePlus B t) / epsPlus B t := by
    rw [show (3 / 2) * Real.sqrt 2 * (B / qOnePlus B t) / epsPlus B t =
        (3 / 2) * Real.sqrt 2 * B / (qOnePlus B t * epsPlus B t) by ring,
      lt_div_iff₀ (mul_pos hq1_pos hep_pos)]
    have hqe : qOnePlus B t * epsPlus B t < (142 / 100) * (118 / 100) :=
      mul_lt_mul' hq1_glob.2 hep_lt hep_pos.le (by positivity)
    nlinarith only [hqe, hsqrt2, hB]
  have hc1_bds := genTransUpper_bounds_of_one_lt_alpha hZ1 hep_gt1 hL1
  have hc1_pos : 0 < cOnePlus B t := by
    rw [cOnePlus_def]
    have hfp : 0 ≤ tanhFixedPt ((3 / 2) * Real.sqrt 2 * (B / qOnePlus B t) / epsPlus B t) /
        epsPlus B t := div_nonneg (tanhFixedPt_nonneg _) hep_pos.le
    exact lt_of_le_of_lt hfp hc1_bds.2.1
  have hc1_hi : cOnePlus B t < (epsPlus B t)⁻¹ := by rw [cOnePlus_def]; exact hc1_bds.2.2
  have hc1_lt1 : cOnePlus B t < 1 := hc1_hi.trans (inv_lt_one_of_one_lt₀ hep_gt1)
  set q1 := qOnePlus B t; set c1 := cOnePlus B t; set ep := epsPlus B t
  set Q1 := q1 * (1 + ep) / 2
  have ht4_pos : 0 < t ^ 4 := by positivity
  have hR1_eq : t ^ 4 * residueFunc t⁻¹ q1 c1 ep =
      5 * (1 - Q1 ^ 2 * (1 - t ^ 4)) - 7 * (ep - 1) * c1 * (t * Real.sqrt t) -
        2 * (4 * ep - 1 - ep ^ 2) * c1 ^ 2 * t ^ 3 +
        ep * (ep - 1) * c1 ^ 3 * (t ^ 4 * Real.sqrt t) - ep ^ 2 * c1 ^ 4 * t ^ 6 := by
    have hr5 : (t⁻¹) ^ ((5 : ℝ) / 2) = t⁻¹ ^ 2 * Real.sqrt t⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two (t⁻¹), ← Real.rpow_add (inv_pos.mpr ht0)]
      norm_num
    have hrm12 : (t⁻¹) ^ (-(1 : ℝ) / 2) = Real.sqrt t := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul ht0.le,
        show (-1 : ℝ) * (-(1 : ℝ) / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hrm2 : (t⁻¹) ^ (-2 : ℝ) = t ^ 2 := by
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]; norm_num
    have hsqrt_mul : t ^ 4 * (t⁻¹ ^ 2 * Real.sqrt t⁻¹) = t * Real.sqrt t := by
      rw [Real.sqrt_inv t, inv_pow]
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      field_simp [ht0.ne', (Real.sqrt_pos.mpr ht0).ne']
      linarith only [hsq, show t ^ 4 = t ^ 2 * t ^ 2 by ring]
    rw [residueFunc_def, hr5, hrm12, hrm2]
    dsimp [Q1]
    calc t ^ 4 * ((1 - q1 ^ 2 * (1 + ep) ^ 2 / 4) * 5 * (t⁻¹) ^ 4 +
          7 * (1 - ep) * c1 * (t⁻¹ ^ 2 * Real.sqrt t⁻¹) -
          2 * (4 * ep - 1 - ep ^ 2) * c1 ^ 2 * t⁻¹ -
          ep * (1 - ep) * c1 ^ 3 * Real.sqrt t -
          ep ^ 2 * c1 ^ 4 * t ^ 2 +
          5 * q1 ^ 2 * (1 + ep) ^ 2 / 4)
        = (1 - (q1 * (1 + ep) / 2) ^ 2) * 5 * (t ^ 4 * (t⁻¹) ^ 4) +
          7 * (1 - ep) * c1 * (t ^ 4 * (t⁻¹ ^ 2 * Real.sqrt t⁻¹)) -
          2 * (4 * ep - 1 - ep ^ 2) * c1 ^ 2 * (t ^ 4 * t⁻¹) -
          ep * (1 - ep) * c1 ^ 3 * (t ^ 4 * Real.sqrt t) -
          ep ^ 2 * c1 ^ 4 * t ^ 6 +
          5 * (q1 * (1 + ep) / 2) ^ 2 * t ^ 4 := by ring
      _ = _ := by
          rw [hsqrt_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 ht0.ne'),
            show t ^ 4 * t⁻¹ = t ^ 3 by field_simp [ht0.ne']]
          ring
  have hep_quad : 0 ≤ 4 * ep - 1 - ep ^ 2 := by nlinarith only [hep_gt1, hep_lt]
  have hR1_ub_gen : t ^ 4 * residueFunc t⁻¹ q1 c1 ep ≤
      5 * (1 - Q1 ^ 2 * (1 - t ^ 4)) + ep * (ep - 1) * (t ^ 4 * Real.sqrt t) := by
    have h1 : 0 ≤ 7 * (ep - 1) * c1 * (t * Real.sqrt t) := by positivity
    have h2 : 0 ≤ 2 * (4 * ep - 1 - ep ^ 2) * c1 ^ 2 * t ^ 3 := by positivity
    have h3 : 0 ≤ ep ^ 2 * c1 ^ 4 * t ^ 6 := by positivity
    have hc3 : c1 ^ 3 ≤ 1 := pow_le_one₀ hc1_pos.le hc1_lt1.le
    have h4 : ep * (ep - 1) * c1 ^ 3 * (t ^ 4 * Real.sqrt t) ≤
        ep * (ep - 1) * (t ^ 4 * Real.sqrt t) := by
      have hpos : 0 ≤ ep * (ep - 1) * (t ^ 4 * Real.sqrt t) := by positivity
      nlinarith only [hc3, hpos]
    linarith only [hR1_eq, h1, h2, h3, h4]
  have hR1_neg : residueFunc t⁻¹ q1 c1 ep < 0 := by
    suffices h : t ^ 4 * residueFunc t⁻¹ q1 c1 ep < 0 by
      by_contra hge; rw [not_lt] at hge
      linarith [mul_nonneg ht4_pos.le hge]
    rcases le_or_gt t (7 / 12) with h | h
    · have ht4_le : t ^ 4 ≤ (7 / 12) ^ 4 := pow_le_pow_left₀ ht0.le h 4
      have hsqrt_le : Real.sqrt t ≤ 4 / 5 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith only [h]]
      have hQ1 : 109 / 100 ≤ Q1 := by
        have hep_lo : 105 / 100 ≤ ep := by
          have : 1 / 8 ≤ t ^ 3 := by nlinarith only [ht.1, sq_nonneg t]
          linarith only [hep_tight.1, this]
        dsimp [Q1]; nlinarith only [hq1_glob.1, hep_lo]
      have h1mt4 : 18335 / 20736 ≤ 1 - t ^ 4 := by linarith only [ht4_le]
      have hq1mt4 : (109 / 100 : ℝ) ^ 2 * (18335 / 20736) ≤ Q1 ^ 2 * (1 - t ^ 4) := by
        nlinarith only [hQ1, h1mt4]
      have htail : ep * (ep - 1) * (t ^ 4 * Real.sqrt t) ≤
          (118 / 100) * (18 / 100) * ((7 / 12) ^ 4 * (4 / 5)) := by
        have ht4r : t ^ 4 * Real.sqrt t ≤ (7 / 12) ^ 4 * (4 / 5) :=
          mul_le_mul ht4_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        have hepr : ep * (ep - 1) ≤ (118 / 100) * (18 / 100) := by
          nlinarith only [hep_gt1, hep_lt]
        exact mul_le_mul hepr ht4r (by positivity) (by positivity)
      linarith only [hR1_ub_gen, hq1mt4, htail]
    · have hq_bds := qOnePlus_bounds_half2 hB ⟨h.le, ht.2⟩
      have hu := q1_uniform_bounds_half2 ⟨h.le, ht.2⟩
      have hq1_lo : 117 / 100 ≤ q1 := hu.1.trans hq_bds.1
      have hep_lo : 108 / 100 ≤ ep := by
        have : (7 / 12 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
        linarith only [hep_tight.1, this]
      have hQ1 : 121 / 100 ≤ Q1 := by dsimp [Q1]; nlinarith only [hq1_lo, hep_lo]
      have ht4_le : t ^ 4 ≤ (2 / 3) ^ 4 := pow_le_pow_left₀ ht0.le ht.2.le 4
      have h1mt4 : 65 / 81 ≤ 1 - t ^ 4 := by linarith only [ht4_le]
      have hq1mt4 : (121 / 100 : ℝ) ^ 2 * (65 / 81) ≤ Q1 ^ 2 * (1 - t ^ 4) := by
        nlinarith only [hQ1, h1mt4]
      have hsqrt_le : Real.sqrt t ≤ 5 / 6 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith only [ht.2]]
      have htail : ep * (ep - 1) * (t ^ 4 * Real.sqrt t) ≤
          (118 / 100) * (18 / 100) * ((2 / 3) ^ 4 * (5 / 6)) := by
        have ht4r : t ^ 4 * Real.sqrt t ≤ (2 / 3) ^ 4 * (5 / 6) :=
          mul_le_mul ht4_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        have hepr : ep * (ep - 1) ≤ (118 / 100) * (18 / 100) := by
          nlinarith only [hep_gt1, hep_lt]
        exact mul_le_mul hepr ht4r (by positivity) (by positivity)
      linarith only [hR1_ub_gen, hq1mt4, htail]
  have hB2_ge1 : 1 ≤ B ^ 2 := by nlinarith only [hB]
  have hq2_lt_q1 : qTwoPlus B t < q1 := by
    rw [qTwoPlus_def]
    have hdiv_neg : residueFunc t⁻¹ q1 c1 ep / (20 * B ^ 2) * t ^ 4 < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hR1_neg (by positivity)) ht4_pos
    linarith only [hdiv_neg]
  have hq2_ge_20 : q1 + t ^ 4 * residueFunc t⁻¹ q1 c1 ep / 20 ≤ qTwoPlus B t := by
    rw [qTwoPlus_def]
    have hmul : (t ^ 4 * residueFunc t⁻¹ q1 c1 ep) / 20 ≤
        residueFunc t⁻¹ q1 c1 ep / (20 * B ^ 2) * t ^ 4 := by
      rw [show residueFunc t⁻¹ q1 c1 ep / (20 * B ^ 2) * t ^ 4 =
          (t ^ 4 * residueFunc t⁻¹ q1 c1 ep) / (20 * B ^ 2) by ring]
      have hnum_neg : t ^ 4 * residueFunc t⁻¹ q1 c1 ep < 0 := mul_neg_of_pos_of_neg ht4_pos hR1_neg
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hnum_neg, hB2_ge1]
    linarith only [hmul]
  have hw := fourth_root_t_props ht0
  set w := t ^ ((1 : ℝ) / 4)
  have hR1_lb : ∀ q_lo q_hi, q_lo ≤ q1 → q1 ≤ q_hi → 0 ≤ q_lo →
      5 - 5 * (q_hi * (1 + (1 + 59 / 100 * t ^ 3)) / 2) ^ 2 +
        5 * (q_lo * (1 + (1 + 11 / 25 * t ^ 3)) / 2) ^ 2 * t ^ 4 -
        7 * (59 / 100 * t ^ 3) * t * uHi t -
        2 * (4 * (1 + 59 / 100 * t ^ 3) - 1 - (1 + 11 / 25 * t ^ 3) ^ 2) * t ^ 3 -
        (1 + 59 / 100 * t ^ 3) ^ 2 * t ^ 6 ≤ t ^ 4 * residueFunc t⁻¹ q1 c1 ep := by
    intro q_lo q_hi hq_lo hq_hi hq_lo_nn
    have hQ1_lo : q_lo * (1 + (1 + 11 / 25 * t ^ 3)) / 2 ≤ Q1 := by
      dsimp [Q1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hq_lo (by linarith only [hep_tight.1]) (by positivity) hq1_pos.le) zero_le_two
    have hQ1_hi : Q1 ≤ q_hi * (1 + (1 + 59 / 100 * t ^ 3)) / 2 := by
      dsimp [Q1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hq_hi (by linarith only [hep_tight.2])
          (by linarith only [hep_pos]) (by linarith only [hq1_pos, hq_hi])) zero_le_two
    have hQ1_lo_nn : 0 ≤ q_lo * (1 + (1 + 11 / 25 * t ^ 3)) / 2 := by positivity
    have h1 : Q1 ^ 2 ≤ (q_hi * (1 + (1 + 59 / 100 * t ^ 3)) / 2) ^ 2 := by
      have hQ1_nn : 0 ≤ Q1 := by positivity
      nlinarith only [hQ1_hi, hQ1_nn]
    have h2 : (q_lo * (1 + (1 + 11 / 25 * t ^ 3)) / 2) ^ 2 * t ^ 4 ≤ Q1 ^ 2 * t ^ 4 := by
      have hsq : (q_lo * (1 + (1 + 11 / 25 * t ^ 3)) / 2) ^ 2 ≤ Q1 ^ 2 := by
        nlinarith only [hQ1_lo, hQ1_lo_nn]
      exact mul_le_mul_of_nonneg_right hsq ht4_pos.le
    have hu_hi : Real.sqrt t ≤ uHi t := (sqrt_t_bounds_two_thirds ht).2
    have h3 : 7 * (ep - 1) * c1 * (t * Real.sqrt t) ≤ 7 * (59 / 100 * t ^ 3) * t * uHi t := by
      have ha : 0 ≤ ep - 1 := by linarith only [hep_gt1]
      have hb : ep - 1 ≤ 59 / 100 * t ^ 3 := by linarith only [hep_tight.2]
      have htr : t * Real.sqrt t ≤ t * uHi t := mul_le_mul_of_nonneg_left hu_hi ht0.le
      have htr_nn : 0 ≤ t * Real.sqrt t := by positivity
      have h7 : 7 * (ep - 1) * c1 ≤ 7 * (59 / 100 * t ^ 3) := by
        have : c1 ≤ 1 := hc1_lt1.le
        nlinarith only [hb, hc1_pos, this, ha]
      calc 7 * (ep - 1) * c1 * (t * Real.sqrt t)
          ≤ 7 * (59 / 100 * t ^ 3) * (t * Real.sqrt t) := mul_le_mul_of_nonneg_right h7 htr_nn
        _ ≤ 7 * (59 / 100 * t ^ 3) * (t * uHi t) := mul_le_mul_of_nonneg_left htr (by positivity)
        _ = 7 * (59 / 100 * t ^ 3) * t * uHi t := by ring
    have h4 : 2 * (4 * ep - 1 - ep ^ 2) * c1 ^ 2 * t ^ 3 ≤
        2 * (4 * (1 + 59 / 100 * t ^ 3) - 1 - (1 + 11 / 25 * t ^ 3) ^ 2) * t ^ 3 := by
      have hqep : 4 * ep - 1 - ep ^ 2 ≤
          4 * (1 + 59 / 100 * t ^ 3) - 1 - (1 + 11 / 25 * t ^ 3) ^ 2 := by
        have hsq : (1 + 11 / 25 * t ^ 3) ^ 2 ≤ ep ^ 2 := by
          have : 0 ≤ 1 + 11 / 25 * t ^ 3 := by positivity
          nlinarith only [hep_tight.1, this]
        linarith only [hep_tight.2, hsq]
      have hc2 : c1 ^ 2 ≤ 1 := pow_le_one₀ hc1_pos.le hc1_lt1.le
      have hmul : (4 * ep - 1 - ep ^ 2) * c1 ^ 2 ≤
          4 * (1 + 59 / 100 * t ^ 3) - 1 - (1 + 11 / 25 * t ^ 3) ^ 2 := by
        simpa only [mul_one] using
          mul_le_mul hqep hc2 (sq_nonneg c1) (by linarith only [hep_quad, hqep])
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmul zero_le_two) (by positivity : 0 ≤ t ^ 3)
      linarith only [hmul2]
    have h5 : 0 ≤ ep * (ep - 1) * c1 ^ 3 * (t ^ 4 * Real.sqrt t) := by positivity
    have h6 : ep ^ 2 * c1 ^ 4 * t ^ 6 ≤ (1 + 59 / 100 * t ^ 3) ^ 2 * t ^ 6 := by
      have hsq : ep ^ 2 ≤ (1 + 59 / 100 * t ^ 3) ^ 2 := by nlinarith only [hep_tight.2, hep_pos]
      have hc4 : c1 ^ 4 ≤ 1 := pow_le_one₀ hc1_pos.le hc1_lt1.le
      have hmul : ep ^ 2 * c1 ^ 4 ≤ (1 + 59 / 100 * t ^ 3) ^ 2 := by
        simpa only [mul_one] using
          mul_le_mul hsq hc4 (pow_nonneg hc1_pos.le 4) (by positivity)
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    have hid_lhs : 5 * (1 - Q1 ^ 2 * (1 - t ^ 4)) = 5 - 5 * Q1 ^ 2 + 5 * Q1 ^ 2 * t ^ 4 := by ring
    linarith only [hR1_eq, hid_lhs, h1, h2, h3, h4, h5, h6]
  have hQ2_1 : t ≤ 7 / 12 → Q2QuadW1 w ≤ qTwoPlus B t * (1 + ep) / 2 ∧ 1 < Q2QuadW1 w := by
    intro ht_le
    obtain ⟨hw_lo, hw_hi⟩ := fourth_root_half1_bounds ht.1 ht_le
    have hq1_b := qOnePlus_bounds_half1 hB ⟨ht.1, ht_le⟩
    have hq1_u := q1_uniform_bounds_half1 ⟨ht.1, ht_le⟩
    have hR := hR1_lb (q1Lo1 t) (q1Hi1 t) hq1_b.1 hq1_b.2 (by linarith only [hq1_u.1])
    have hcert_t := sub_nonneg.mp (Q2QuadT1_cert ht.1 ht_le)
    have hcert_w := sub_nonneg.mp (Q2QuadW1_cert hw_lo hw_hi)
    rw [hw.2.2] at hcert_w
    have hq2_nn : Q2QuadT1 t ≤ qTwoPlus B t * (1 + (1 + 11 / 25 * t ^ 3)) / 2 := by
      have : q1Lo1 t + (5 - 5 * (q1Hi1 t * (1 + (1 + 59 / 100 * t ^ 3)) / 2) ^ 2 +
          5 * (q1Lo1 t * (1 + (1 + 11 / 25 * t ^ 3)) / 2) ^ 2 * t ^ 4 -
          7 * (59 / 100 * t ^ 3) * t * uHi t -
          2 * (4 * (1 + 59 / 100 * t ^ 3) - 1 - (1 + 11 / 25 * t ^ 3) ^ 2) * t ^ 3 -
          (1 + 59 / 100 * t ^ 3) ^ 2 * t ^ 6) / 20 ≤ qTwoPlus B t := by
        linarith only [hq1_b.1, hR, hq2_ge_20]
      nlinarith only [hcert_t, this, show (0 : ℝ) < 1 + (1 + 11 / 25 * t ^ 3) by positivity]
    have hQ2_gt1 : 1 < Q2QuadW1 w := Q2QuadW1_gt_one w
    have hQ2_pos : 0 ≤ Q2QuadT1 t := by linarith only [hQ2_gt1, hcert_w]
    have hq2_pos' : 0 ≤ qTwoPlus B t := by
      have : 0 ≤ qTwoPlus B t * (1 + (1 + 11 / 25 * t ^ 3)) / 2 := hQ2_pos.trans hq2_nn
      nlinarith only [this, show (0 : ℝ) < 1 + (1 + 11 / 25 * t ^ 3) by positivity]
    have hep_cmp : qTwoPlus B t * (1 + (1 + 11 / 25 * t ^ 3)) / 2 ≤
        qTwoPlus B t * (1 + ep) / 2 := by
      nlinarith only [hq2_pos', hep_tight.1]
    exact ⟨hcert_w.trans (hq2_nn.trans hep_cmp), hQ2_gt1⟩
  have hQ2_2 : 7 / 12 ≤ t → Q2QuadW2 w ≤ qTwoPlus B t * (1 + ep) / 2 ∧ 1 < Q2QuadW2 w := by
    intro ht_ge
    obtain ⟨hw_lo, hw_hi⟩ := fourth_root_half2_bounds ht_ge ht.2
    have hq1_b := qOnePlus_bounds_half2 hB ⟨ht_ge, ht.2⟩
    have hq1_u := q1_uniform_bounds_half2 ⟨ht_ge, ht.2⟩
    have hR := hR1_lb (q1Lo2 t) (q1Hi2 t) hq1_b.1 hq1_b.2 (by linarith only [hq1_u.1])
    have hcert_t := sub_nonneg.mp (Q2QuadT2_cert ht_ge ht.2.le)
    have hcert_w := sub_nonneg.mp (Q2QuadW2_cert hw_lo hw_hi)
    rw [hw.2.2] at hcert_w
    have hq2_nn : Q2QuadT2 t ≤ qTwoPlus B t * (1 + (1 + 11 / 25 * t ^ 3)) / 2 := by
      have : q1Lo2 t + (5 - 5 * (q1Hi2 t * (1 + (1 + 59 / 100 * t ^ 3)) / 2) ^ 2 +
          5 * (q1Lo2 t * (1 + (1 + 11 / 25 * t ^ 3)) / 2) ^ 2 * t ^ 4 -
          7 * (59 / 100 * t ^ 3) * t * uHi t -
          2 * (4 * (1 + 59 / 100 * t ^ 3) - 1 - (1 + 11 / 25 * t ^ 3) ^ 2) * t ^ 3 -
          (1 + 59 / 100 * t ^ 3) ^ 2 * t ^ 6) / 20 ≤ qTwoPlus B t := by
        linarith only [hq1_b.1, hR, hq2_ge_20]
      nlinarith only [hcert_t, this, show (0 : ℝ) < 1 + (1 + 11 / 25 * t ^ 3) by positivity]
    have hQ2_gt1 : 1 < Q2QuadW2 w := Q2QuadW2_gt_one w
    have hQ2_pos : 0 ≤ Q2QuadT2 t := by linarith only [hQ2_gt1, hcert_w]
    have hq2_pos' : 0 ≤ qTwoPlus B t := by
      have : 0 ≤ qTwoPlus B t * (1 + (1 + 11 / 25 * t ^ 3)) / 2 := hQ2_pos.trans hq2_nn
      nlinarith only [this, show (0 : ℝ) < 1 + (1 + 11 / 25 * t ^ 3) by positivity]
    have hep_cmp : qTwoPlus B t * (1 + (1 + 11 / 25 * t ^ 3)) / 2 ≤
        qTwoPlus B t * (1 + ep) / 2 := by
      nlinarith only [hq2_pos', hep_tight.1]
    exact ⟨hcert_w.trans (hq2_nn.trans hep_cmp), hQ2_gt1⟩
  have hQ2_gt1 : 1 < qTwoPlus B t * (1 + ep) / 2 := by
    rcases le_or_gt t (7 / 12) with h | h
    · exact (hQ2_1 h).2.trans_le (hQ2_1 h).1
    · exact (hQ2_2 h.le).2.trans_le (hQ2_2 h.le).1
  have hq2_pos : 0 < qTwoPlus B t := by nlinarith only [hQ2_gt1, hep_pos]
  refine ⟨hc1_pos, hc1_hi, hR1_neg, hq2_lt_q1, hQ2_gt1, hq2_pos, ?_, ?_⟩
  · intro ht_le
    have hq1_b := qOnePlus_bounds_half1 hB ⟨ht.1, ht_le⟩
    have hu := q1_uniform_bounds_half1 ⟨ht.1, ht_le⟩
    exact ⟨(hq2_lt_q1.trans_le hq1_b.2).le.trans hu.2, hQ2_1 ht_le⟩
  · intro ht_ge
    have hq1_b := qOnePlus_bounds_half2 hB ⟨ht_ge, ht.2⟩
    have hu := q1_uniform_bounds_half2 ⟨ht_ge, ht.2⟩
    exact ⟨(hq2_lt_q1.trans_le hq1_b.2).le.trans hu.2, hQ2_2 ht_ge⟩

/-! ### 5. Lower Bound `47 / 50 < cTwoPlus B t * epsPlus B t` on `[1 / 2, 2 / 3)` -/

private lemma exp_two_mul_tanh_two_thirds (x : ℝ) :
    Real.exp (2 * x) = (1 + Real.tanh x) / (1 - Real.tanh x) := by
  rw [Real.one_add_tanh, Real.one_sub_tanh,
    div_div_div_cancel_right₀ (Real.cosh_pos x).ne', ← Real.exp_sub]
  congr 1; ring

private lemma one_div_cosh_sq_eq (x : ℝ) :
    1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc]
  linarith only [hcs]

private lemma exp_one_ge_lb : (1957 / 720 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]

private lemma exp_rem_ge_lb {r : ℝ} (hr : 0 ≤ r) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 ≤ Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg hr 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]

private lemma exp_rem_le_ub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 +
      r ^ 6 * 7 / 4320 := by
  have h := Real.exp_bound' hr0 hr1 (by norm_num : 0 < 6)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private lemma tanhFixedPt_gt_of_exp_lb {Λ a : ℝ} (hΛ : 1 < Λ) (ha0 : 0 < a) (ha1 : a < 1)
    (hexp : (1 + a) / (1 - a) < Real.exp (2 * Λ * a)) :
    a < tanhFixedPt Λ := by
  rw [lt_tanhFixedPt_iff hΛ ha0,
    show 2 * Λ * a = 2 * (Λ * a) by ring, exp_two_mul_tanh_two_thirds,
    div_lt_div_iff₀ (sub_pos.mpr ha1) (sub_pos.mpr (Real.tanh_lt_one _))] at *
  linarith only [hexp]

private lemma tanhFixedPt_lt_of_exp_ub {Λ b : ℝ} (hΛ : 1 < Λ) (hb0 : 0 < b) (hb1 : b < 1)
    (hexp : Real.exp (2 * Λ * b) < (1 + b) / (1 - b)) :
    tanhFixedPt Λ < b := by
  by_contra hle; rw [not_lt] at hle
  have htanh_lt : Real.tanh (Λ * b) < b := by
    rw [show 2 * Λ * b = 2 * (Λ * b) by ring, exp_two_mul_tanh_two_thirds,
      div_lt_div_iff₀ (sub_pos.mpr (Real.tanh_lt_one _)) (sub_pos.mpr hb1)] at hexp
    linarith only [hexp]
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hfix := tanhFixedPt_eq_tanh Λ
    rw [← heq] at hfix
    linarith only [hfix, htanh_lt]
  · have hlt' := lt_tanh_mul_of_lt_tanhFixedPt hΛ hb0 hlt
    linarith only [hlt', htanh_lt]

private lemma transSolUpper_gt_47_50_of_arg {ζ Λ : ℝ} (_hΛ : 1 < Λ) (_hζ : 1 < ζ)
    (harg : 349 / 200 <
      Λ * tanhFixedPt Λ + Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2)) :
    47 / 50 < transSolUpper ζ Λ := by
  have hexp3 : (1957 / 720 : ℝ) ^ 3 ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by positivity) exp_one_ge_lb 3
    rwa [← Real.exp_nat_mul, show (3 : ℕ) * (1 : ℝ) = 3 by norm_num] at h
  have hexp_rem := exp_rem_ge_lb (by norm_num : (0 : ℝ) ≤ 49 / 100)
  have hgt : 97 / 3 < Real.exp (2 * (Λ * tanhFixedPt Λ +
      Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2))) := by
    have harg2 : (3 : ℝ) + 49 / 100 < 2 * (Λ * tanhFixedPt Λ +
        Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2)) := by
      linarith only [harg]
    have hmul := mul_le_mul hexp3 hexp_rem (by positivity) (by positivity)
    have hnum : (97 / 3 : ℝ) < (1957 / 720) ^ 3 * (1 + 49 / 100 + (49 / 100) ^ 2 / 2 +
        (49 / 100) ^ 3 / 6 + (49 / 100) ^ 4 / 24 + (49 / 100) ^ 5 / 120) := by norm_num
    have hexp_lt := Real.exp_lt_exp.mpr harg2
    rw [Real.exp_add] at hexp_lt
    linarith only [hnum, hmul, hexp_lt]
  rw [exp_two_mul_tanh_two_thirds,
    show (97 / 3 : ℝ) = (1 + 47 / 50) / (1 - 47 / 50) by norm_num,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 47 / 50)
      (sub_pos.mpr (Real.tanh_lt_one _))] at hgt
  rw [transSolUpper_def]
  linarith only [hgt]

private lemma cTwoPlus_bounds_two_thirds {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) :
    47 / 50 < cTwoPlus B t * epsPlus B t ∧ 0 < cTwoPlus B t ∧
      cTwoPlus B t < (epsPlus B t)⁻¹ := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hT1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr (by linarith [ht.2])
  have hZ1 : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hT1 (by norm_num)
  have hep_tight := epsPlus_tight_two_thirds hB ht
  obtain ⟨hep_gt1, hep_lt, hep_pos⟩ := epsPlus_coarse_two_thirds hB ht
  obtain ⟨_, _, _, _, hQ2_gt1, hq2_pos, hq2_h1, hq2_h2⟩ :=
    cOnePlus_and_qTwoPlus_bounds_two_thirds hB ht
  set q2 := qTwoPlus B t; set ep := epsPlus B t
  set Λ := (3 / 2) * Real.sqrt 2 * (B / q2) / ep
  set ζ := genTransZetaUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2)) ep 1
  set u := transSolUpper ζ Λ
  have hsqrt2 : 14142 / 10000 < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hΛ_ge127 : 127 / 100 ≤ Λ := by
    rw [show Λ = (3 / 2) * Real.sqrt 2 * B / (q2 * ep) by dsimp [Λ]; ring,
      le_div_iff₀ (mul_pos hq2_pos hep_pos)]
    have hq2_le : q2 ≤ 142 / 100 := by
      rcases le_or_gt t (7 / 12) with h | h
      · exact (hq2_h1 h).1.trans (by norm_num)
      · exact (hq2_h2 h.le).1
    have ht3_lt : t ^ 3 < 8 / 27 := by
      have h1 := pow_lt_pow_left₀ ht.2 ht0.le (by norm_num : 3 ≠ 0)
      norm_num at h1; exact h1
    have hep_lt' : ep < 47 / 40 := by linarith only [hep_tight.2, ht3_lt]
    have hqe : q2 * ep < (142 / 100) * (47 / 40) :=
      mul_lt_mul' hq2_le hep_lt' hep_pos.le (by positivity)
    nlinarith only [hqe, hsqrt2, hB]
  have hΛ1 : 1 < Λ := by linarith only [hΛ_ge127]
  have hc2_bds := genTransUpper_bounds_of_one_lt_alpha hZ1 hep_gt1 hΛ1
  have hζ_gt : 1 < ζ := hc2_bds.1
  have hc2_pos : 0 < cTwoPlus B t := by
    rw [cTwoPlus_def]
    have hfp : 0 ≤ tanhFixedPt Λ / ep := div_nonneg (tanhFixedPt_nonneg _) hep_pos.le
    exact lt_of_le_of_lt hfp hc2_bds.2.1
  have hc2_hi : cTwoPlus B t < ep⁻¹ := by rw [cTwoPlus_def]; exact hc2_bds.2.2
  have hu_mem := transSolUpper_mem_Ioo hΛ1 hζ_gt
  have hu_pos : 0 < u := lt_trans (tanhFixedPt_mem_Ioo hΛ1).1 hu_mem.1
  have hu1 : u < 1 := hu_mem.2
  have hC_eq : cTwoPlus B t = 2 * u / (1 + ep - (1 - ep) * u) := by
    rw [cTwoPlus_def, genTransUpper_def, genTransC_def]
    have hL : 1 / ep * ((3 / 2) * Real.sqrt 2 * (B / q2)) = Λ := by dsimp [Λ]; ring
    rw [hL]; dsimp [u, ζ, ep]; ring
  have hden_pos : 0 < 1 + ep - (1 - ep) * u := by nlinarith only [hep_gt1, hu_pos, hu1]
  have hden_le : 1 + ep - (1 - ep) * u ≤ 2 * ep := by nlinarith only [hep_gt1, hu1]
  have hu_le_Cep : u ≤ cTwoPlus B t * ep := by
    have hdiv : u / ep ≤ cTwoPlus B t := by
      rw [hC_eq, div_le_div_iff₀ hep_pos hden_pos]; nlinarith only [hden_le, hu_pos]
    exact (div_le_iff₀ hep_pos).mp hdiv
  have hζ_ub_of : ∀ T_ub ep_ub : ℝ, t⁻¹ ≤ T_ub → ep ≤ ep_ub → 1 < T_ub → 1 < ep_ub →
      ζ ≤ (2 * ep_ub * (T_ub * Real.sqrt T_ub) + 1 - ep_ub) / (1 + ep_ub) := by
    intro T_ub ep_ub hTub hep_ub hTub1 hep_ub1
    have hT_rpow : t⁻¹ ^ ((3 : ℝ) / 2) = t⁻¹ * Real.sqrt t⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (inv_nonneg.mpr ht0.le) (by norm_num)]
      norm_num
    have hsqrt_T : Real.sqrt t⁻¹ ≤ Real.sqrt T_ub := Real.sqrt_le_sqrt hTub
    have hZ_ub : t⁻¹ ^ ((3 : ℝ) / 2) ≤ T_ub * Real.sqrt T_ub := by
      rw [hT_rpow]
      exact mul_le_mul hTub hsqrt_T (Real.sqrt_nonneg _) (by linarith only [hTub1])
    have hζ_eq : ζ = (2 * ep * t⁻¹ ^ ((3 : ℝ) / 2) + 1 - ep) / (1 + ep) := by
      dsimp [ζ]; rw [genTransZetaUpper_def]
      have hden : (1 : ℝ) + (1 - ep) * 1 / (2 * ep) = (1 + ep) / (2 * ep) := by
        field_simp [hep_pos.ne']; ring
      rw [hden]
      field_simp [hep_pos.ne', (show 1 + ep ≠ 0 by linarith only [hep_pos])]
      ring
    rw [hζ_eq]
    have hnum_le : 2 * ep * t⁻¹ ^ ((3 : ℝ) / 2) + 1 - ep ≤
        2 * ep * (T_ub * Real.sqrt T_ub) + 1 - ep := by
      have : 0 ≤ 2 * ep := by positivity
      nlinarith only [hZ_ub, this]
    have hstep1 : (2 * ep * t⁻¹ ^ ((3 : ℝ) / 2) + 1 - ep) / (1 + ep) ≤
        (2 * ep * (T_ub * Real.sqrt T_ub) + 1 - ep) / (1 + ep) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have hstep2 : (2 * ep * (T_ub * Real.sqrt T_ub) + 1 - ep) / (1 + ep) ≤
        (2 * ep_ub * (T_ub * Real.sqrt T_ub) + 1 - ep_ub) / (1 + ep_ub) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hT3_gt1 : 1 < T_ub * Real.sqrt T_ub := by
        have : 1 < Real.sqrt T_ub := (Real.lt_sqrt (by positivity)).mpr (by linarith only [hTub1])
        nlinarith only [hTub1, this]
      have hid : (2 * ep_ub * (T_ub * Real.sqrt T_ub) + 1 - ep_ub) * (1 + ep) -
          (2 * ep * (T_ub * Real.sqrt T_ub) + 1 - ep) * (1 + ep_ub) =
          2 * (ep_ub - ep) * (T_ub * Real.sqrt T_ub - 1) := by ring
      have hpos : 0 ≤ 2 * (ep_ub - ep) * (T_ub * Real.sqrt T_ub - 1) :=
        mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hep_ub)) (sub_nonneg.mpr hT3_gt1.le)
      linarith only [hid, hpos]
    exact hstep1.trans hstep2
  have hart_lb : ∀ z_ub : ℝ, 1 < z_ub → ζ ≤ z_ub → z_ub⁻¹ ≤ Real.artanh ζ⁻¹ := by
    intro z_ub hz_ub1 hζ_le
    have hζ0 : 0 < ζ := zero_lt_one.trans hζ_gt
    have hzinv : z_ub⁻¹ ≤ ζ⁻¹ := inv_anti₀ hζ0 hζ_le
    exact hzinv.trans (Real.self_le_artanh (inv_nonneg.mpr hζ0.le) (inv_lt_one_of_one_lt₀ hζ_gt))
  have hcosh_eq : 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 =
      1 - Λ * (1 - tanhFixedPt Λ ^ 2) := by
    have h := one_div_cosh_sq_eq (Λ * tanhFixedPt Λ)
    rw [tanhFixedPt_eq_tanh] at h
    rw [div_eq_mul_one_div, h]
  have hδ_pos : 0 < 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 :=
    sub_pos.mpr (div_cosh_sq_tanhFixedPt_lt_one hΛ1)
  have hδ_lt1 : 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 < 1 := by
    have : 0 < Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 := by positivity
    linarith only [this]
  suffices h47 : 47 / 50 < u from ⟨h47.trans_le hu_le_Cep, hc2_pos, hc2_hi⟩
  apply transSolUpper_gt_47_50_of_arg hΛ1 hζ_gt
  have hexp1_ub : Real.exp 1 ≤ 27182818286 / 10000000000 := by
    have h := Real.exp_one_lt_d9.le
    norm_num at h ⊢
    exact h
  have hexp2_lb : (1957 / 720 : ℝ) ^ 2 ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by positivity) exp_one_ge_lb 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (1 : ℝ) = 2 by norm_num] at h
  have hexp2_ub : Real.exp 2 ≤ (27182818286 / 10000000000 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_ub 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (1 : ℝ) = 2 by norm_num] at h
  have hexp3_lb : (1957 / 720 : ℝ) ^ 3 ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by positivity) exp_one_ge_lb 3
    rwa [← Real.exp_nat_mul, show (3 : ℕ) * (1 : ℝ) = 3 by norm_num] at h
  have hexp3_ub : Real.exp 3 ≤ (27182818286 / 10000000000 : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_ub 3
    rwa [← Real.exp_nat_mul, show (3 : ℕ) * (1 : ℝ) = 3 by norm_num] at h
  rcases le_or_gt t (7 / 12) with ht_le | ht_gt
  · have hq2_le : q2 ≤ 6 / 5 := (hq2_h1 ht_le).1
    have hep_le : ep ≤ 1118 / 1000 := by
      have : t ^ 3 ≤ (7 / 12) ^ 3 := pow_le_pow_left₀ ht0.le ht_le 3
      linarith only [hep_tight.2, this]
    have hΛ_lo : 1581 / 1000 ≤ Λ := by
      rw [show Λ = (3 / 2) * Real.sqrt 2 * B / (q2 * ep) by dsimp [Λ]; ring,
        le_div_iff₀ (mul_pos hq2_pos hep_pos)]
      have hqe : q2 * ep ≤ (6 / 5) * (1118 / 1000) :=
        mul_le_mul hq2_le hep_le hep_pos.le (by positivity)
      nlinarith only [hqe, hsqrt2, hB]
    have hζ_ub : ζ ≤ 294 / 100 := by
      have hT_ub : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht0 (by norm_num)]; norm_num; exact ht.1
      have h1 := hζ_ub_of 2 (1118 / 1000) hT_ub hep_le (by norm_num) (by norm_num)
      have hsqrt2_ub : Real.sqrt 2 ≤ 1415 / 1000 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have h2 : (2 * (1118 / 1000) * (2 * Real.sqrt 2) + 1 - 1118 / 1000) /
          (1 + 1118 / 1000) ≤ 294 / 100 := by
        rw [div_le_iff₀ (by norm_num)]
        linarith only [hsqrt2_ub]
      exact h1.trans h2
    have hart : 100 / 294 ≤ Real.artanh ζ⁻¹ := by
      have h := hart_lb (294 / 100) (by norm_num) hζ_ub
      rw [show (294 / 100 : ℝ)⁻¹ = 100 / 294 by norm_num] at h
      exact h
    rcases lt_or_ge Λ (17 / 10) with hΛ_lt1 | hΛ_ge17
    · have hc0_lo : 884 / 1000 < tanhFixedPt Λ := by
        refine tanhFixedPt_gt_of_exp_lb hΛ1 (by norm_num) (by norm_num) ?_
        have harg_le : (2 : ℝ) + 7952 / 10000 ≤ 2 * Λ * (884 / 1000) := by
          nlinarith only [hΛ_lo]
        have hr := exp_rem_ge_lb (by norm_num : (0 : ℝ) ≤ 7952 / 10000)
        have hm := mul_le_mul hexp2_lb hr (by positivity) (by positivity)
        have hnum : (1 + 884 / 1000 : ℝ) / (1 - 884 / 1000) < (1957 / 720) ^ 2 *
            (1 + 7952 / 10000 + (7952 / 10000) ^ 2 / 2 +
              (7952 / 10000) ^ 3 / 6 + (7952 / 10000) ^ 4 / 24 +
              (7952 / 10000) ^ 5 / 120) := by norm_num
        have hexp_le := Real.exp_le_exp.mpr harg_le
        rw [Real.exp_add] at hexp_le
        linarith only [hnum, hm, hexp_le]
      have hc0_hi : tanhFixedPt Λ < 920 / 1000 := by
        refine tanhFixedPt_lt_of_exp_ub hΛ1 (by norm_num) (by norm_num) ?_
        have harg_le : 2 * Λ * (920 / 1000) ≤ (3 : ℝ) + 128 / 1000 := by
          nlinarith only [hΛ_lt1]
        have hr := exp_rem_le_ub (by norm_num : (0 : ℝ) ≤ 128 / 1000) (by norm_num)
        have hm := mul_le_mul hexp3_ub hr (by positivity) (by positivity)
        have hnum : (27182818286 / 10000000000 : ℝ) ^ 3 *
            (1 + 128 / 1000 + (128 / 1000) ^ 2 / 2 + (128 / 1000) ^ 3 / 6 +
              (128 / 1000) ^ 4 / 24 + (128 / 1000) ^ 5 / 120 +
              (128 / 1000) ^ 6 * 7 / 4320) <
            (1 + 920 / 1000 : ℝ) / (1 - 920 / 1000) := by norm_num
        have hexp_le := Real.exp_le_exp.mpr harg_le
        rw [Real.exp_add] at hexp_le
        linarith only [hnum, hm, hexp_le]
      have hc0_pos : 0 < tanhFixedPt Λ := (tanhFixedPt_mem_Ioo hΛ1).1
      have hden_ub : 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 ≤
          1 - (1581 / 1000) * (1 - (920 / 1000) ^ 2) := by
        rw [hcosh_eq]
        have hc2 : tanhFixedPt Λ ^ 2 ≤ (920 / 1000) ^ 2 := by nlinarith only [hc0_pos, hc0_hi]
        have h1mc : 0 ≤ 1 - (920 / 1000) ^ 2 := by norm_num
        nlinarith only [hc2, hΛ_lo, h1mc]
      have hdiv_lb : (100 / 294 : ℝ) / (1 - (1581 / 1000) * (1 - (920 / 1000) ^ 2)) ≤
          Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) := by
        have h1 : Real.artanh ζ⁻¹ / (1 - (1581 / 1000) * (1 - (920 / 1000) ^ 2)) ≤
            Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) :=
          div_le_div_of_nonneg_left (by linarith only [hart]) hδ_pos hden_ub
        have h2 : (100 / 294 : ℝ) / (1 - (1581 / 1000) * (1 - (920 / 1000) ^ 2)) ≤
            Real.artanh ζ⁻¹ / (1 - (1581 / 1000) * (1 - (920 / 1000) ^ 2)) :=
          div_le_div_of_nonneg_right hart (by norm_num)
        exact h2.trans h1
      have hmul_lo : (1581 / 1000 : ℝ) * (884 / 1000) < Λ * tanhFixedPt Λ := by
        nlinarith only [hΛ_lo, hc0_lo]
      linarith only [hmul_lo, hdiv_lb]
    · have hc0_lo : 908 / 1000 < tanhFixedPt Λ := by
        refine tanhFixedPt_gt_of_exp_lb hΛ1 (by norm_num) (by norm_num) ?_
        have harg_le : (3 : ℝ) + 872 / 10000 ≤ 2 * Λ * (908 / 1000) := by
          nlinarith only [hΛ_ge17]
        have hr := exp_rem_ge_lb (by norm_num : (0 : ℝ) ≤ 872 / 10000)
        have hm := mul_le_mul hexp3_lb hr (by positivity) (by positivity)
        have hnum : (1 + 908 / 1000 : ℝ) / (1 - 908 / 1000) < (1957 / 720) ^ 3 *
            (1 + 872 / 10000 + (872 / 10000) ^ 2 / 2 +
              (872 / 10000) ^ 3 / 6 + (872 / 10000) ^ 4 / 24 +
              (872 / 10000) ^ 5 / 120) := by norm_num
        have hexp_le := Real.exp_le_exp.mpr harg_le
        rw [Real.exp_add] at hexp_le
        linarith only [hnum, hm, hexp_le]
      have hdiv_ge : Real.artanh ζ⁻¹ ≤
          Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) :=
        le_div_self (by linarith only [hart]) hδ_pos hδ_lt1.le
      have hmul_lo : (17 / 10 : ℝ) * (908 / 1000) < Λ * tanhFixedPt Λ := by
        nlinarith only [hΛ_ge17, hc0_lo]
      linarith only [hmul_lo, hart, hdiv_ge]
  · have hT_ub : t⁻¹ ≤ 12 / 7 := by rw [inv_le_comm₀ ht0 (by norm_num)]; norm_num; exact ht_gt.le
    have hζ_ub : ζ ≤ 235 / 100 := by
      have h1 := hζ_ub_of (12 / 7) (118 / 100) hT_ub hep_lt.le (by norm_num) (by norm_num)
      have hsqrt_ub : Real.sqrt (12 / 7) ≤ 131 / 100 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have h2 : (2 * (118 / 100) * ((12 / 7) * Real.sqrt (12 / 7)) + 1 - 118 / 100) /
          (1 + 118 / 100) ≤ 235 / 100 := by
        rw [div_le_iff₀ (by norm_num)]
        linarith only [hsqrt_ub]
      exact h1.trans h2
    have hart : 100 / 235 ≤ Real.artanh ζ⁻¹ := by
      have h := hart_lb (235 / 100) (by norm_num) hζ_ub
      rw [show (235 / 100 : ℝ)⁻¹ = 100 / 235 by norm_num] at h
      exact h
    rcases lt_or_ge Λ (133 / 100) with hΛ_lt | hΛ_ge1
    · have hc0_lo : 725 / 1000 < tanhFixedPt Λ := by
        refine tanhFixedPt_gt_of_exp_lb hΛ1 (by norm_num) (by norm_num) ?_
        have harg_le : (1 : ℝ) + 8415 / 10000 ≤ 2 * Λ * (725 / 1000) := by
          nlinarith only [hΛ_ge127]
        have hr := exp_rem_ge_lb (by norm_num : (0 : ℝ) ≤ 8415 / 10000)
        have hm := mul_le_mul exp_one_ge_lb hr (by positivity) (by positivity)
        have hnum : (1 + 725 / 1000 : ℝ) / (1 - 725 / 1000) < (1957 / 720) *
            (1 + 8415 / 10000 + (8415 / 10000) ^ 2 / 2 + (8415 / 10000) ^ 3 / 6 +
              (8415 / 10000) ^ 4 / 24 + (8415 / 10000) ^ 5 / 120) := by norm_num
        have hexp_le := Real.exp_le_exp.mpr harg_le
        rw [Real.exp_add] at hexp_le
        linarith only [hnum, hm, hexp_le]
      have hc0_hi : tanhFixedPt Λ < 774 / 1000 := by
        refine tanhFixedPt_lt_of_exp_ub hΛ1 (by norm_num) (by norm_num) ?_
        have harg_le : 2 * Λ * (774 / 1000) ≤ (2 : ℝ) + 5884 / 100000 := by
          nlinarith only [hΛ_lt]
        have hr := exp_rem_le_ub (by norm_num : (0 : ℝ) ≤ 5884 / 100000) (by norm_num)
        have hm := mul_le_mul hexp2_ub hr (by positivity) (by positivity)
        have hnum : (27182818286 / 10000000000 : ℝ) ^ 2 *
            (1 + 5884 / 100000 + (5884 / 100000) ^ 2 / 2 + (5884 / 100000) ^ 3 / 6 +
              (5884 / 100000) ^ 4 / 24 + (5884 / 100000) ^ 5 / 120 +
              (5884 / 100000) ^ 6 * 7 / 4320) <
            (1 + 774 / 1000 : ℝ) / (1 - 774 / 1000) := by norm_num
        have hexp_le := Real.exp_le_exp.mpr harg_le
        rw [Real.exp_add] at hexp_le
        linarith only [hnum, hm, hexp_le]
      have hc0_pos : 0 < tanhFixedPt Λ := (tanhFixedPt_mem_Ioo hΛ1).1
      have hden_ub : 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 ≤
          1 - (127 / 100) * (1 - (774 / 1000) ^ 2) := by
        rw [hcosh_eq]
        have hc2 : tanhFixedPt Λ ^ 2 ≤ (774 / 1000) ^ 2 := by nlinarith only [hc0_pos, hc0_hi]
        have h1mc : 0 ≤ 1 - (774 / 1000) ^ 2 := by norm_num
        nlinarith only [hc2, hΛ_ge127, h1mc]
      have hdiv_lb : (100 / 235 : ℝ) / (1 - (127 / 100) * (1 - (774 / 1000) ^ 2)) ≤
          Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) := by
        have h1 : Real.artanh ζ⁻¹ / (1 - (127 / 100) * (1 - (774 / 1000) ^ 2)) ≤
            Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) :=
          div_le_div_of_nonneg_left (by linarith only [hart]) hδ_pos hden_ub
        have h2 : (100 / 235 : ℝ) / (1 - (127 / 100) * (1 - (774 / 1000) ^ 2)) ≤
            Real.artanh ζ⁻¹ / (1 - (127 / 100) * (1 - (774 / 1000) ^ 2)) :=
          div_le_div_of_nonneg_right hart (by norm_num)
        exact h2.trans h1
      have hmul_lo : (127 / 100 : ℝ) * (725 / 1000) < Λ * tanhFixedPt Λ := by
        nlinarith only [hΛ_ge127, hc0_lo]
      linarith only [hmul_lo, hdiv_lb]
    · rcases lt_or_ge Λ (140 / 100) with hΛ_lt2 | hΛ_ge2
      · have hc0_lo : 773 / 1000 < tanhFixedPt Λ := by
          refine tanhFixedPt_gt_of_exp_lb hΛ1 (by norm_num) (by norm_num) ?_
          have harg_le : (2 : ℝ) + 5618 / 100000 ≤ 2 * Λ * (773 / 1000) := by
            nlinarith only [hΛ_ge1]
          have hr := exp_rem_ge_lb (by norm_num : (0 : ℝ) ≤ 5618 / 100000)
          have hm := mul_le_mul hexp2_lb hr (by positivity) (by positivity)
          have hnum : (1 + 773 / 1000 : ℝ) / (1 - 773 / 1000) < (1957 / 720) ^ 2 *
              (1 + 5618 / 100000 + (5618 / 100000) ^ 2 / 2 +
                (5618 / 100000) ^ 3 / 6 + (5618 / 100000) ^ 4 / 24 +
                (5618 / 100000) ^ 5 / 120) := by norm_num
          have hexp_le := Real.exp_le_exp.mpr harg_le
          rw [Real.exp_add] at hexp_le
          linarith only [hnum, hm, hexp_le]
        have hc0_hi : tanhFixedPt Λ < 815 / 1000 := by
          refine tanhFixedPt_lt_of_exp_ub hΛ1 (by norm_num) (by norm_num) ?_
          have harg_le : 2 * Λ * (815 / 1000) ≤ (2 : ℝ) + 282 / 1000 := by
            nlinarith only [hΛ_lt2]
          have hr := exp_rem_le_ub (by norm_num : (0 : ℝ) ≤ 282 / 1000) (by norm_num)
          have hm := mul_le_mul hexp2_ub hr (by positivity) (by positivity)
          have hnum : (27182818286 / 10000000000 : ℝ) ^ 2 *
              (1 + 282 / 1000 + (282 / 1000) ^ 2 / 2 + (282 / 1000) ^ 3 / 6 +
                (282 / 1000) ^ 4 / 24 + (282 / 1000) ^ 5 / 120 +
                (282 / 1000) ^ 6 * 7 / 4320) <
              (1 + 815 / 1000 : ℝ) / (1 - 815 / 1000) := by norm_num
          have hexp_le := Real.exp_le_exp.mpr harg_le
          rw [Real.exp_add] at hexp_le
          linarith only [hnum, hm, hexp_le]
        have hc0_pos : 0 < tanhFixedPt Λ := (tanhFixedPt_mem_Ioo hΛ1).1
        have hden_ub : 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 ≤
            1 - (133 / 100) * (1 - (815 / 1000) ^ 2) := by
          rw [hcosh_eq]
          have hc2 : tanhFixedPt Λ ^ 2 ≤ (815 / 1000) ^ 2 := by nlinarith only [hc0_pos, hc0_hi]
          have h1mc : 0 ≤ 1 - (815 / 1000) ^ 2 := by norm_num
          nlinarith only [hc2, hΛ_ge1, h1mc]
        have hdiv_lb : (100 / 235 : ℝ) / (1 - (133 / 100) * (1 - (815 / 1000) ^ 2)) ≤
            Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) := by
          have h1 : Real.artanh ζ⁻¹ / (1 - (133 / 100) * (1 - (815 / 1000) ^ 2)) ≤
              Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) :=
            div_le_div_of_nonneg_left (by linarith only [hart]) hδ_pos hden_ub
          have h2 : (100 / 235 : ℝ) / (1 - (133 / 100) * (1 - (815 / 1000) ^ 2)) ≤
              Real.artanh ζ⁻¹ / (1 - (133 / 100) * (1 - (815 / 1000) ^ 2)) :=
            div_le_div_of_nonneg_right hart (by norm_num)
          exact h2.trans h1
        have hmul_lo : (133 / 100 : ℝ) * (773 / 1000) < Λ * tanhFixedPt Λ := by
          nlinarith only [hΛ_ge1, hc0_lo]
        linarith only [hmul_lo, hdiv_lb]
      · rcases lt_or_ge Λ (153 / 100) with hΛ_lt3 | hΛ_ge3
        · have hc0_lo : 814 / 1000 < tanhFixedPt Λ := by
            refine tanhFixedPt_gt_of_exp_lb hΛ1 (by norm_num) (by norm_num) ?_
            have harg_le : (2 : ℝ) + 2792 / 10000 ≤ 2 * Λ * (814 / 1000) := by
              nlinarith only [hΛ_ge2]
            have hr := exp_rem_ge_lb (by norm_num : (0 : ℝ) ≤ 2792 / 10000)
            have hm := mul_le_mul hexp2_lb hr (by positivity) (by positivity)
            have hnum : (1 + 814 / 1000 : ℝ) / (1 - 814 / 1000) < (1957 / 720) ^ 2 *
                (1 + 2792 / 10000 + (2792 / 10000) ^ 2 / 2 +
                  (2792 / 10000) ^ 3 / 6 + (2792 / 10000) ^ 4 / 24 +
                  (2792 / 10000) ^ 5 / 120) := by norm_num
            have hexp_le := Real.exp_le_exp.mpr harg_le
            rw [Real.exp_add] at hexp_le
            linarith only [hnum, hm, hexp_le]
          have hc0_hi : tanhFixedPt Λ < 870 / 1000 := by
            refine tanhFixedPt_lt_of_exp_ub hΛ1 (by norm_num) (by norm_num) ?_
            have harg_le : 2 * Λ * (870 / 1000) ≤ (2 : ℝ) + 6622 / 10000 := by
              nlinarith only [hΛ_lt3]
            have hr := exp_rem_le_ub (by norm_num : (0 : ℝ) ≤ 6622 / 10000) (by norm_num)
            have hm := mul_le_mul hexp2_ub hr (by positivity) (by positivity)
            have hnum : (27182818286 / 10000000000 : ℝ) ^ 2 *
                (1 + 6622 / 10000 + (6622 / 10000) ^ 2 / 2 + (6622 / 10000) ^ 3 / 6 +
                  (6622 / 10000) ^ 4 / 24 + (6622 / 10000) ^ 5 / 120 +
                  (6622 / 10000) ^ 6 * 7 / 4320) <
                (1 + 870 / 1000 : ℝ) / (1 - 870 / 1000) := by norm_num
            have hexp_le := Real.exp_le_exp.mpr harg_le
            rw [Real.exp_add] at hexp_le
            linarith only [hnum, hm, hexp_le]
          have hc0_pos : 0 < tanhFixedPt Λ := (tanhFixedPt_mem_Ioo hΛ1).1
          have hden_ub : 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 ≤
              1 - (140 / 100) * (1 - (870 / 1000) ^ 2) := by
            rw [hcosh_eq]
            have hc2 : tanhFixedPt Λ ^ 2 ≤ (870 / 1000) ^ 2 := by nlinarith only [hc0_pos, hc0_hi]
            have h1mc : 0 ≤ 1 - (870 / 1000) ^ 2 := by norm_num
            nlinarith only [hc2, hΛ_ge2, h1mc]
          have hdiv_lb : (100 / 235 : ℝ) / (1 - (140 / 100) * (1 - (870 / 1000) ^ 2)) ≤
              Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) := by
            have h1 : Real.artanh ζ⁻¹ / (1 - (140 / 100) * (1 - (870 / 1000) ^ 2)) ≤
                Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) :=
              div_le_div_of_nonneg_left (by linarith only [hart]) hδ_pos hden_ub
            have h2 : (100 / 235 : ℝ) / (1 - (140 / 100) * (1 - (870 / 1000) ^ 2)) ≤
                Real.artanh ζ⁻¹ / (1 - (140 / 100) * (1 - (870 / 1000) ^ 2)) :=
              div_le_div_of_nonneg_right hart (by norm_num)
            exact h2.trans h1
          have hmul_lo : (140 / 100 : ℝ) * (814 / 1000) < Λ * tanhFixedPt Λ := by
            nlinarith only [hΛ_ge2, hc0_lo]
          linarith only [hmul_lo, hdiv_lb]
        · have hc0_lo : 869 / 1000 < tanhFixedPt Λ := by
            refine tanhFixedPt_gt_of_exp_lb hΛ1 (by norm_num) (by norm_num) ?_
            have harg_le : (2 : ℝ) + 65914 / 100000 ≤ 2 * Λ * (869 / 1000) := by
              nlinarith only [hΛ_ge3]
            have hr := exp_rem_ge_lb (by norm_num : (0 : ℝ) ≤ 65914 / 100000)
            have hm := mul_le_mul hexp2_lb hr (by positivity) (by positivity)
            have hnum : (1 + 869 / 1000 : ℝ) / (1 - 869 / 1000) < (1957 / 720) ^ 2 *
                (1 + 65914 / 100000 + (65914 / 100000) ^ 2 / 2 +
                  (65914 / 100000) ^ 3 / 6 + (65914 / 100000) ^ 4 / 24 +
                  (65914 / 100000) ^ 5 / 120) := by norm_num
            have hexp_le := Real.exp_le_exp.mpr harg_le
            rw [Real.exp_add] at hexp_le
            linarith only [hnum, hm, hexp_le]
          have hdiv_ge : Real.artanh ζ⁻¹ ≤
              Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) :=
            le_div_self (by linarith only [hart]) hδ_pos hδ_lt1.le
          have hmul_lo : (153 / 100 : ℝ) * (869 / 1000) < Λ * tanhFixedPt Λ := by
            nlinarith only [hΛ_ge3, hc0_lo]
          linarith only [hmul_lo, hart, hdiv_ge]

/-! ### 6. Residue Nonpositivity, Entry Slope Comparison, and Proposition 5.3 on `[1 / 2, 2 / 3)` -/

private lemma residueFunc_partialPlus_nonpos_two_thirds {B t z : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) (hz : z ∈ Icc (Real.sqrt t⁻¹) t⁻¹) :
    residueFunc z (qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) ≤ 0 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hw := fourth_root_t_props ht0
  set w := t ^ ((1 : ℝ) / 4)
  have hw_pos : 0 < w := hw.1
  have hw_lt1 : w < 1 := by
    by_contra h; rw [not_lt] at h
    have : 1 ≤ w ^ 4 := one_le_pow₀ h
    linarith only [this, hw.2.2, ht.2]
  have hep_tight := epsPlus_tight_two_thirds hB ht
  obtain ⟨hep_gt1, hep_lt, hep_pos⟩ := epsPlus_coarse_two_thirds hB ht
  obtain ⟨_, _, _, _, hQ2_gt1, hq2_pos, hq2_h1, hq2_h2⟩ :=
    cOnePlus_and_qTwoPlus_bounds_two_thirds hB ht
  obtain ⟨hm_lo, hc2_pos, hc2_hi⟩ := cTwoPlus_bounds_two_thirds hB ht
  set q2 := qTwoPlus B t; set c2 := cTwoPlus B t; set ep := epsPlus B t
  set Q2 := q2 * (1 + ep) / 2
  set m := c2 * ep
  have hm_lt1 : m < 1 := by
    calc c2 * ep < ep⁻¹ * ep := mul_lt_mul_of_pos_right hc2_hi hep_pos
      _ = 1 := inv_mul_cancel₀ hep_pos.ne'
  have hr_eq : Real.sqrt t⁻¹ = (w⁻¹) ^ 2 := by
    rw [Real.sqrt_inv t, ← hw.2.1, inv_pow]
  have hr_gt1 : 1 < Real.sqrt t⁻¹ := by
    rw [hr_eq]; exact one_lt_pow₀ ((one_lt_inv₀ hw_pos).mpr hw_lt1) (by norm_num)
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hz.1
  set u := Real.sqrt z
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hz_pos
  have hz_eq : z = u ^ 2 := (Real.sq_sqrt hz_pos.le).symm
  have hu_ge : w⁻¹ ≤ u := by
    have hsq : (w⁻¹) ^ 2 ≤ u ^ 2 := by rw [← hr_eq, ← hz_eq]; exact hz.1
    by_contra h; rw [not_le] at h
    have : u ^ 2 < (w⁻¹) ^ 2 := pow_lt_pow_left₀ h hu_pos.le (by norm_num)
    linarith only [hsq, this]
  have hu_inv_le : u⁻¹ ≤ w := by
    have h1 := inv_anti₀ (inv_pos.mpr hw_pos) hu_ge
    rwa [inv_inv] at h1
  have hres_sq : ep ^ 2 * w ^ 8 * residueFunc z q2 c2 ep =
      5 * ep ^ 2 * w ^ 8 - 5 * ep ^ 2 * (Q2 ^ 2 - 1) * ((z ^ 4 - 1) * w ^ 8) -
        7 * m * (ep - 1) * ep * (u ^ 5 * w ^ 8) -
        2 * m ^ 2 * (4 * ep - 1 - ep ^ 2) * (z * w ^ 8) +
        m ^ 3 * (ep - 1) * (u⁻¹ * w ^ 8) - m ^ 4 * (z⁻¹ ^ 2 * w ^ 8) := by
    have hu_sq : z = u ^ 2 := hz_eq
    rw [hu_sq, residueFunc_sq hu_pos q2 c2 ep]
    dsimp [Q2, m]
    have hne : ep ≠ 0 := hep_pos.ne'
    have hu2 : (u ^ 2)⁻¹ ^ 2 = (u ^ 2) ^ (-2 : ℝ) := by norm_num
    field_simp
    ring
  have hz4w8 : 1 - w ^ 8 ≤ (z ^ 4 - 1) * w ^ 8 := by
    have hz4_ge : (w⁻¹) ^ 8 ≤ z ^ 4 := by
      have hsq : (w⁻¹) ^ 2 ≤ z := by rw [← hr_eq]; exact hz.1
      calc (w⁻¹) ^ 8 = ((w⁻¹) ^ 2) ^ 4 := by ring
        _ ≤ z ^ 4 := pow_le_pow_left₀ (by positivity) hsq 4
    have h1 : (w⁻¹) ^ 8 * w ^ 8 = 1 := by field_simp [hw_pos.ne']
    nlinarith only [hz4_ge, h1, show 0 < w ^ 8 by positivity]
  have hu5w8 : w ^ 3 ≤ u ^ 5 * w ^ 8 := by
    have hu5 : (w⁻¹) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by positivity) hu_ge 5
    have h1 : (w⁻¹) ^ 5 * w ^ 8 = w ^ 3 := by field_simp [hw_pos.ne']
    nlinarith only [hu5, h1, show 0 < w ^ 8 by positivity]
  have hzw8 : w ^ 6 ≤ z * w ^ 8 := by
    have hz_ge : (w⁻¹) ^ 2 ≤ z := by rw [← hr_eq]; exact hz.1
    have h1 : (w⁻¹) ^ 2 * w ^ 8 = w ^ 6 := by field_simp [hw_pos.ne']
    nlinarith only [hz_ge, h1, show 0 < w ^ 8 by positivity]
  have huinvw8 : u⁻¹ * w ^ 8 ≤ w ^ 9 := by
    have h1 : w * w ^ 8 = w ^ 9 := by ring
    nlinarith only [hu_inv_le, h1, show 0 < w ^ 8 by positivity]
  have hzinvw8 : w ^ 16 ≤ z⁻¹ ^ 2 * w ^ 8 := by
    have hzinv : t ≤ z⁻¹ := by
      have h1 := inv_anti₀ hz_pos hz.2
      rwa [inv_inv] at h1
    have hzinv2 : t ^ 2 ≤ z⁻¹ ^ 2 := pow_le_pow_left₀ ht0.le hzinv 2
    have ht2w8 : t ^ 2 * w ^ 8 = w ^ 16 := by rw [← hw.2.2]; ring
    nlinarith only [hzinv2, ht2w8, show 0 < w ^ 8 by positivity]
  have hmain_ub : ∀ ep_lo ep_hi Q2_lo : ℝ,
      ep_lo ≤ ep → ep ≤ ep_hi → 1 ≤ ep_lo → ep_hi ≤ 118 / 100 →
      Q2_lo ≤ Q2 → 1 ≤ Q2_lo →
      ep ^ 2 * w ^ 8 * residueFunc z q2 c2 ep ≤
        5 * ep_hi ^ 2 * w ^ 8 -
          5 * ep_lo ^ 2 * (Q2_lo ^ 2 - 1) * (1 - w ^ 8) -
          7 * (47 / 50) * (ep_lo - 1) * ep_lo * w ^ 3 -
          2 * (47 / 50) ^ 2 * (4 * ep_lo - 1 - ep_lo ^ 2) * w ^ 6 +
          (ep_hi - 1) * w ^ 9 - (47 / 50) ^ 4 * w ^ 16 := by
    intro ep_lo ep_hi Q2_lo hep_lo hep_hi hep_lo1 hep_hi118 hQ2_lo hQ2_lo1
    have h1 : 5 * ep ^ 2 * w ^ 8 ≤ 5 * ep_hi ^ 2 * w ^ 8 := by
      have : ep ^ 2 ≤ ep_hi ^ 2 := by nlinarith only [hep_hi, hep_pos]
      nlinarith only [this, show 0 < w ^ 8 by positivity]
    have h2 : 5 * ep_lo ^ 2 * (Q2_lo ^ 2 - 1) * (1 - w ^ 8) ≤
        5 * ep ^ 2 * (Q2 ^ 2 - 1) * ((z ^ 4 - 1) * w ^ 8) := by
      have hep2 : ep_lo ^ 2 ≤ ep ^ 2 := by nlinarith only [hep_lo, hep_lo1]
      have hQ22 : Q2_lo ^ 2 - 1 ≤ Q2 ^ 2 - 1 := by nlinarith only [hQ2_lo, hQ2_lo1]
      have hnn1 : 0 ≤ Q2_lo ^ 2 - 1 := by nlinarith only [hQ2_lo1]
      have hnn2 : 0 ≤ 1 - w ^ 8 := sub_nonneg.mpr (pow_le_one₀ hw_pos.le hw_lt1.le)
      have hmul1 : 5 * ep_lo ^ 2 * (Q2_lo ^ 2 - 1) ≤ 5 * ep ^ 2 * (Q2 ^ 2 - 1) :=
        mul_le_mul (by nlinarith only [hep2]) hQ22 hnn1 (by positivity)
      have hmul1_nn : 0 ≤ 5 * ep_lo ^ 2 * (Q2_lo ^ 2 - 1) := mul_nonneg (by positivity) hnn1
      exact mul_le_mul hmul1 hz4w8 hnn2 (hmul1_nn.trans hmul1)
    have h3 : 7 * (47 / 50) * (ep_lo - 1) * ep_lo * w ^ 3 ≤
        7 * m * (ep - 1) * ep * (u ^ 5 * w ^ 8) := by
      have hm1 : 7 * (47 / 50) ≤ 7 * m := by linarith only [hm_lo]
      have he1 : 0 ≤ ep_lo - 1 := sub_nonneg.mpr hep_lo1
      have he2 : ep_lo - 1 ≤ ep - 1 := sub_le_sub_right hep_lo 1
      have hm2 : 7 * (47 / 50) * (ep_lo - 1) ≤ 7 * m * (ep - 1) :=
        mul_le_mul hm1 he2 he1 (by positivity)
      have hm3 : 7 * (47 / 50) * (ep_lo - 1) * ep_lo ≤ 7 * m * (ep - 1) * ep :=
        mul_le_mul hm2 hep_lo (by positivity) (by positivity)
      exact mul_le_mul hm3 hu5w8 (by positivity) (by positivity)
    have h4 : 2 * (47 / 50) ^ 2 * (4 * ep_lo - 1 - ep_lo ^ 2) * w ^ 6 ≤
        2 * m ^ 2 * (4 * ep - 1 - ep ^ 2) * (z * w ^ 8) := by
      have hm2 : (47 / 50 : ℝ) ^ 2 ≤ m ^ 2 := by nlinarith only [hm_lo]
      have hq_nn : 0 ≤ 4 * ep_lo - 1 - ep_lo ^ 2 := by
        nlinarith only [hep_lo1, hep_lo, hep_hi, hep_hi118]
      have hq_le : 4 * ep_lo - 1 - ep_lo ^ 2 ≤ 4 * ep - 1 - ep ^ 2 := by
        have hdiff : (4 * ep - 1 - ep ^ 2) - (4 * ep_lo - 1 - ep_lo ^ 2) =
            (ep - ep_lo) * (4 - (ep + ep_lo)) := by ring
        have hpos : 0 ≤ (ep - ep_lo) * (4 - (ep + ep_lo)) :=
          mul_nonneg (sub_nonneg.mpr hep_lo) (by linarith only [hep_lo, hep_hi, hep_hi118])
        linarith only [hdiff, hpos]
      have hm3 : 2 * (47 / 50) ^ 2 * (4 * ep_lo - 1 - ep_lo ^ 2) ≤
          2 * m ^ 2 * (4 * ep - 1 - ep ^ 2) :=
        mul_le_mul (by nlinarith only [hm2]) hq_le hq_nn (by positivity)
      have hm3_nn : 0 ≤ 2 * (47 / 50 : ℝ) ^ 2 * (4 * ep_lo - 1 - ep_lo ^ 2) :=
        mul_nonneg (by positivity) hq_nn
      exact mul_le_mul hm3 hzw8 (by positivity) (hm3_nn.trans hm3)
    have h5 : m ^ 3 * (ep - 1) * (u⁻¹ * w ^ 8) ≤ (ep_hi - 1) * w ^ 9 := by
      have hm3 : m ^ 3 ≤ 1 := pow_le_one₀ (mul_pos hc2_pos hep_pos).le hm_lt1.le
      have he1 : 0 ≤ ep - 1 := by linarith only [hep_gt1]
      have hm3_e : m ^ 3 * (ep - 1) ≤ ep_hi - 1 := by
        calc m ^ 3 * (ep - 1) ≤ 1 * (ep - 1) := mul_le_mul_of_nonneg_right hm3 he1
          _ ≤ ep_hi - 1 := by linarith only [hep_hi]
      exact mul_le_mul hm3_e huinvw8 (by positivity) (by linarith only [hep_gt1, hep_hi])
    have h6 : (47 / 50) ^ 4 * w ^ 16 ≤ m ^ 4 * (z⁻¹ ^ 2 * w ^ 8) := by
      have hm4 : (47 / 50 : ℝ) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm_lo.le 4
      exact mul_le_mul hm4 hzinvw8 (by positivity) (by positivity)
    linarith only [hres_sq, h1, h2, h3, h4, h5, h6]
  suffices hneg : ep ^ 2 * w ^ 8 * residueFunc z q2 c2 ep ≤ 0 from
    nonpos_of_mul_nonpos_right hneg (mul_pos (sq_pos_of_pos hep_pos) (pow_pos hw_pos 8))
  rcases le_or_gt t (7 / 12) with ht_le | ht_gt
  · obtain ⟨hw_lo, hw_hi⟩ := fourth_root_half1_bounds ht.1 ht_le
    have h_eplo := sub_nonneg.mp (epLoW1_cert hw_lo hw_hi)
    have h_ephi := sub_nonneg.mp (epHiW1_cert hw_lo hw_hi)
    have h12 : w ^ 12 = t ^ 3 := by rw [← hw.2.2]; ring
    rw [h12] at h_eplo h_ephi
    have hq2_b := hq2_h1 ht_le
    have hepLo1 : 1 ≤ epLoW1 w := epLoW1_ge_one hw_lo hw_hi
    have hepHi118 : epHiW1 w ≤ 118 / 100 := epHiW1_le hw_lo hw_hi
    have hcert := res_cert_1 hw_lo hw_hi
    have hub := hmain_ub (epLoW1 w) (epHiW1 w) (Q2QuadW1 w)
      (by linarith only [h_eplo, hep_tight.1]) (by linarith only [h_ephi, hep_tight.2])
      hepLo1 hepHi118 hq2_b.2.1 hq2_b.2.2.le
    linarith only [hub, hcert]
  · obtain ⟨hw_lo, hw_hi⟩ := fourth_root_half2_bounds ht_gt.le ht.2
    have h_eplo := sub_nonneg.mp (epLoW2_cert hw_lo hw_hi)
    have h_ephi := sub_nonneg.mp (epHiW2_cert hw_lo hw_hi)
    have h12 : w ^ 12 = t ^ 3 := by rw [← hw.2.2]; ring
    rw [h12] at h_eplo h_ephi
    have hq2_b := hq2_h2 ht_gt.le
    have hepLo1 : 1 ≤ epLoW2 w := epLoW2_ge_one hw_lo hw_hi
    have hepHi118 : epHiW2 w ≤ 118 / 100 := epHiW2_le hw_lo hw_hi
    have hcert := res_cert_2 hw_lo hw_hi
    have hub := hmain_ub (epLoW2 w) (epHiW2 w) (Q2QuadW2 w)
      (by linarith only [h_eplo, hep_tight.1]) (by linarith only [h_ephi, hep_tight.2])
      hepLo1 hepHi118 hq2_b.2.1 hq2_b.2.2.le
    linarith only [hub, hcert]

private lemma partialPlus_slope_at_sqrt_le_two_thirds {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) :
    deformedSlope (B / qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) (Real.sqrt t⁻¹) ≤
      B * Real.sqrt (heatPoly (Real.sqrt t⁻¹) + heatDelta B t⁻¹) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hT1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr (by linarith [ht.2])
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hw := fourth_root_t_props ht0
  set w := t ^ ((1 : ℝ) / 4)
  have hw_pos : 0 < w := hw.1
  have hw_lt1 : w < 1 := by
    by_contra h; rw [not_lt] at h
    have : 1 ≤ w ^ 4 := one_le_pow₀ h
    linarith only [this, hw.2.2, ht.2]
  set r := Real.sqrt t⁻¹
  have hr_eq : r = (w⁻¹) ^ 2 := by dsimp [r]; rw [Real.sqrt_inv t, ← hw.2.1, inv_pow]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_gt1 : 1 < r := by
    rw [hr_eq]; exact one_lt_pow₀ ((one_lt_inv₀ hw_pos).mpr hw_lt1) (by norm_num)
  have hrad_nn : 0 ≤ 1 - 5 * w ^ 8 + 4 * w ^ 10 := by
    have hid : heatPoly r = (w⁻¹) ^ 10 * (1 - 5 * w ^ 8 + 4 * w ^ 10) := by
      rw [heatPoly_def, hr_eq]; field_simp [hw_pos.ne']
    have hp_nn : 0 ≤ heatPoly r := heatPoly_nonneg_of_neg_one_le (by linarith only [hr_gt1])
    rw [hid] at hp_nn
    exact nonneg_of_mul_nonneg_right hp_nn (by positivity)
  have hsqrt_le : B * Real.sqrt (heatPoly r) ≤ B * Real.sqrt (heatPoly r + heatDelta B t⁻¹) :=
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith only [(heatDelta_pos hB0 hT1).le])) hB0.le
  refine le_trans ?_ hsqrt_le
  have hpoly_sqrt :
      Real.sqrt (heatPoly r) = (w⁻¹) ^ 5 * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) := by
    have hid : heatPoly r = ((w⁻¹) ^ 5) ^ 2 * (1 - 5 * w ^ 8 + 4 * w ^ 10) := by
      rw [heatPoly_def, hr_eq]; field_simp [hw_pos.ne']
    rw [hid, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hep_tight := epsPlus_tight_two_thirds hB ht
  have ht3_pos : 0 < t ^ 3 := by positivity
  have hep_gt1 : 1 < epsPlus B t := by linarith only [hep_tight.1, ht3_pos]
  have hep_pos : 0 < epsPlus B t := zero_lt_one.trans hep_gt1
  obtain ⟨_, _, _, _, hQ2_gt1, hq2_pos, hq2_h1, hq2_h2⟩ :=
    cOnePlus_and_qTwoPlus_bounds_two_thirds hB ht
  obtain ⟨hm_lo, hc2_pos, _⟩ := cTwoPlus_bounds_two_thirds hB ht
  set q2 := qTwoPlus B t; set c2 := cTwoPlus B t; set ep := epsPlus B t
  set Q2 := q2 * (1 + ep) / 2
  set m := c2 * ep
  have hslope_eq : ep * Q2 * w ^ 5 / B * deformedSlope (B / q2) c2 ep r =
      ep * (1 - m * w ^ 3) + m * w ^ 3 - m ^ 2 * w ^ 6 := by
    have hr52 : r ^ ((5 : ℝ) / 2) = (w⁻¹) ^ 5 := by
      rw [hr_eq, ← Real.rpow_natCast (w⁻¹) 2, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_natCast]
    have hrm12 : r ^ (-(1 : ℝ) / 2) = w := by
      rw [hr_eq, ← Real.rpow_natCast (w⁻¹) 2, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_neg_one]
    rw [deformedSlope_def, hr52, hrm12, hr_eq]
    dsimp [Q2, m]
    field_simp [hw_pos.ne', hB0.ne', hq2_pos.ne', hep_pos.ne', (show 1 + ep ≠ 0 by linarith)]
    ring
  have hrhs_eq : ep * Q2 * w ^ 5 / B * (B * Real.sqrt (heatPoly r)) =
      ep * Q2 * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) := by
    rw [hpoly_sqrt]; field_simp [hw_pos.ne', hB0.ne']
  have hlhs_le : ep * (1 - m * w ^ 3) + m * w ^ 3 - m ^ 2 * w ^ 6 ≤
      ep * (1 - (47 / 50) * w ^ 3) + (47 / 50) * w ^ 3 - (47 / 50) ^ 2 * w ^ 6 := by
    have hid : (ep * (1 - (47 / 50) * w ^ 3) + (47 / 50) * w ^ 3 - (47 / 50) ^ 2 * w ^ 6) -
        (ep * (1 - m * w ^ 3) + m * w ^ 3 - m ^ 2 * w ^ 6) =
        (m - 47 / 50) * w ^ 3 * ((ep - 1) + (m + 47 / 50) * w ^ 3) := by ring
    have hnn : 0 ≤ (m - 47 / 50) * w ^ 3 * ((ep - 1) + (m + 47 / 50) * w ^ 3) := by
      have hm0 : 0 ≤ m - 47 / 50 := sub_nonneg.mpr hm_lo.le
      have he0 : 0 ≤ (ep - 1) + (m + 47 / 50) * w ^ 3 := by
        have : 0 ≤ m := mul_nonneg hc2_pos.le hep_pos.le
        have hw3 : 0 ≤ w ^ 3 := pow_nonneg hw_pos.le 3
        nlinarith only [hep_gt1, this, hw3]
      exact mul_nonneg (mul_nonneg hm0 (pow_nonneg hw_pos.le 3)) he0
    linarith only [hid, hnn]
  have hcert_step : ∀ ep_lo Q2_lo : ℝ,
      ep_lo ≤ ep → Q2_lo ≤ Q2 → 0 < ep_lo → 0 < Q2_lo →
      (ep_lo * (1 - 47 / 50 * w ^ 3) + 47 / 50 * w ^ 3 - (47 / 50) ^ 2 * w ^ 6) ^ 2 ≤
        (ep_lo * Q2_lo) ^ 2 * (1 - 5 * w ^ 8 + 4 * w ^ 10) →
      ep * (1 - (47 / 50) * w ^ 3) + (47 / 50) * w ^ 3 - (47 / 50) ^ 2 * w ^ 6 ≤
        ep * Q2 * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) := by
    intro ep_lo Q2_lo hep_lo hQ2_lo hep_lo0 hQ2_lo0 hsq
    have hsq_eq : (ep_lo * Q2_lo) ^ 2 * (1 - 5 * w ^ 8 + 4 * w ^ 10) =
        (ep_lo * Q2_lo * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]; ring
    rw [hsq_eq] at hsq
    have hrhs_nn : 0 ≤ ep_lo * Q2_lo * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) := by positivity
    have h1 : ep_lo * (1 - 47 / 50 * w ^ 3) + 47 / 50 * w ^ 3 - (47 / 50) ^ 2 * w ^ 6 ≤
        ep_lo * Q2_lo * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) := by
      have hroot := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hrhs_nn] at hroot
      exact le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm ▸ hroot)
    have hw3_lt1 : w ^ 3 < 1 := pow_lt_one₀ hw_pos.le hw_lt1 (by norm_num)
    have htail_pos : 0 ≤ 47 / 50 * w ^ 3 - (47 / 50) ^ 2 * w ^ 6 := by
      have : (47 / 50) * w ^ 3 ≤ 1 := by nlinarith only [hw3_lt1, pow_pos hw_pos 3]
      nlinarith only [this, pow_pos hw_pos 3]
    have hgap_nn : 0 ≤ Q2_lo * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) - (1 - 47 / 50 * w ^ 3) := by
      have hmul : 0 ≤ ep_lo * (Q2_lo * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) -
          (1 - 47 / 50 * w ^ 3)) := by linarith only [h1, htail_pos]
      exact nonneg_of_mul_nonneg_right hmul hep_lo0
    have hgap_le : Q2_lo * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) - (1 - 47 / 50 * w ^ 3) ≤
        Q2 * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) - (1 - 47 / 50 * w ^ 3) := by
      have : 0 ≤ Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) := Real.sqrt_nonneg _
      nlinarith only [hQ2_lo, this]
    have h2 : ep_lo * (Q2_lo * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) - (1 - 47 / 50 * w ^ 3)) ≤
        ep * (Q2 * Real.sqrt (1 - 5 * w ^ 8 + 4 * w ^ 10) - (1 - 47 / 50 * w ^ 3)) :=
      mul_le_mul hep_lo hgap_le hgap_nn hep_pos.le
    linarith only [h1, h2]
  have hfac_pos : 0 < ep * Q2 * w ^ 5 / B := by positivity
  suffices hfin : ep * Q2 * w ^ 5 / B * deformedSlope (B / q2) c2 ep r ≤
      ep * Q2 * w ^ 5 / B * (B * Real.sqrt (heatPoly r)) from
    le_of_mul_le_mul_left hfin hfac_pos
  rw [hslope_eq, hrhs_eq]
  refine hlhs_le.trans ?_
  rcases le_or_gt t (7 / 12) with ht_le | ht_gt
  · obtain ⟨hw_lo, hw_hi⟩ := fourth_root_half1_bounds ht.1 ht_le
    have h_eplo := sub_nonneg.mp (epLoW1_cert hw_lo hw_hi)
    have h12 : w ^ 12 = t ^ 3 := by rw [← hw.2.2]; ring
    rw [h12] at h_eplo
    have hq2_b := hq2_h1 ht_le
    have hepLo_pos : 0 < epLoW1 w := lt_of_lt_of_le zero_lt_one (epLoW1_ge_one hw_lo hw_hi)
    exact hcert_step (epLoW1 w) (Q2QuadW1 w) (by linarith only [h_eplo, hep_tight.1])
      hq2_b.2.1 hepLo_pos (by linarith only [hq2_b.2.2]) (sub_nonneg.mp (slope_cert_1 hw_lo hw_hi))
  · obtain ⟨hw_lo, hw_hi⟩ := fourth_root_half2_bounds ht_gt.le ht.2
    have h_eplo := sub_nonneg.mp (epLoW2_cert hw_lo hw_hi)
    have h12 : w ^ 12 = t ^ 3 := by rw [← hw.2.2]; ring
    rw [h12] at h_eplo
    have hq2_b := hq2_h2 ht_gt.le
    have hepLo_pos : 0 < epLoW2 w := lt_of_lt_of_le zero_lt_one (epLoW2_ge_one hw_lo hw_hi)
    exact hcert_step (epLoW2 w) (Q2QuadW2 w) (by linarith only [h_eplo, hep_tight.1])
      hq2_b.2.1 hepLo_pos (by linarith only [hq2_b.2.2]) (sub_nonneg.mp (slope_cert_2 hw_lo hw_hi))

/-- **Proposition 5.3 (`prop:partial+`) on `[1 / 2, 2 / 3)`**: For `1 ≤ B` and
`t ∈ [1 / 2, 2 / 3)`, `yPartialPlus B t` satisfies the deformed ODE on `(-∞, 1]` and bounds
`yHeat B t⁻¹` from above whenever `yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]`. -/
theorem yHeat_le_yPartialPlus_two_thirds {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 2 : ℝ) (2 / 3)) :
    (∀ x ≤ 1, HasDerivAt (yPartialPlus B t)
      (Real.sqrt 2 * deformedSlope (B / qTwoPlus B t) (cTwoPlus B t)
        (epsPlus B t) (yPartialPlus B t x)) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, yHeat B t⁻¹ x ∈ Icc (Real.sqrt t⁻¹) t⁻¹ →
      yHeat B t⁻¹ x ≤ yPartialPlus B t x) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hT1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr (by linarith [ht.2])
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hep_tight := epsPlus_tight_two_thirds hB ht
  have ht3_pos : 0 < t ^ 3 := by positivity
  obtain ⟨_, _, _, _, _, hq_pos, _, _⟩ := cOnePlus_and_qTwoPlus_bounds_two_thirds hB ht
  obtain ⟨_, hC_pos, hc2_hi⟩ := cTwoPlus_bounds_two_thirds hB ht
  set q := qTwoPlus B t; set tB := B / q; set C := cTwoPlus B t; set ep := epsPlus B t
  have htB : 0 < tB := div_pos hB0 hq_pos
  have hep_gt1 : 1 < ep := by linarith only [hep_tight.1, ht3_pos]
  have hep_pos : 0 < ep := zero_lt_one.trans hep_gt1
  have hεC1 : ep * C < 1 := by
    calc ep * C < ep * ep⁻¹ := mul_lt_mul_of_pos_left hc2_hi hep_pos
      _ = 1 := mul_inv_cancel₀ hep_pos.ne'
  have hZ1 : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hT1 (by norm_num)
  have hεCT : ep * C < t⁻¹ ^ ((3 : ℝ) / 2) := hεC1.trans hZ1
  have hy_eq : yPartialPlus B t = yDeformed tB C ep t⁻¹ := by
    ext w; exact yPartialPlus_def B t w
  simp_rw [hy_eq]
  refine ⟨fun x hx ↦ hasDerivAt_yDeformed htB hep_pos hC_pos hεCT hx, ?_⟩
  set r := Real.sqrt t⁻¹
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_gt1 : 1 < r := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact hT1)
  have hrT : r ≤ t⁻¹ := by
    rw [Real.sqrt_le_left (zero_lt_one.trans hT1).le]; nlinarith only [hT1]
  set F := deformedSlope tB C ep
  set G : ℝ → ℝ := fun z ↦ B * Real.sqrt (heatPoly z + heatDelta B t⁻¹)
  have hF_cont : ContinuousOn F (Icc r t⁻¹) :=
    (continuousOn_deformedSlope tB C ep).mono fun z hz ↦
      Set.mem_Ioi.mpr (by linarith only [hz.1, hr_pos])
  have hG_cont : ContinuousOn G (Icc r t⁻¹) :=
    continuousOn_const.mul ((continuous_heatPoly.add continuous_const).sqrt.continuousOn)
  have hF_pos : ∀ z ∈ Icc r t⁻¹, 0 < F z := fun z hz ↦ deformedSlope_pos htB hep_pos hC_pos
    (hεC1.trans (Real.one_lt_rpow (by linarith only [hz.1, hr_gt1]) (by norm_num)))
  have hG_pos : ∀ z ∈ Icc r t⁻¹, 0 < G z := fun z hz ↦ mul_pos hB0 (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith only [hz.1, hr_gt1]))
      (heatDelta_pos hB0 hT1)))
  have hFG : ∀ z ∈ Icc r t⁻¹, F z ≤ G z := by
    refine le_of_sq_deriv_le hrT hF_cont hG_cont
      (fun z hz ↦ (hF_pos z hz).le) (fun z hz ↦ (hG_pos z hz).le) ?_
      (d := fun z ↦ 5 * B ^ 2 * (z ^ 4 - 1) - deformedAccel tB C ep z) ?_ ?_
    · exact partialPlus_slope_at_sqrt_le_two_thirds hB ht
    · intro z hz
      have hz_pos : 0 < z := by linarith only [hz.1, hr_pos]
      have hp_pos : 0 < heatPoly z + heatDelta B t⁻¹ :=
        add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith only [hz.1, hr_gt1]))
          (heatDelta_pos hB0 hT1)
      have hG2 : HasDerivAt (fun u ↦ G u ^ 2) (5 * B ^ 2 * (z ^ 4 - 1)) z := by
        have hev : (fun u ↦ G u ^ 2) =ᶠ[𝓝 z] fun u ↦ B ^ 2 * (heatPoly u + heatDelta B t⁻¹) := by
          filter_upwards [(continuous_heatPoly.add continuous_const).continuousAt.eventually
            (lt_mem_nhds hp_pos)] with u hu
          have hu' : 0 < heatPoly u + heatDelta B t⁻¹ := hu
          dsimp [G]; rw [mul_pow, Real.sq_sqrt hu'.le]
        refine (((hasDerivAt_heatPoly z).add_const _).const_mul (B ^ 2)).congr_of_eventuallyEq
          hev |>.congr_deriv (by ring)
      exact hG2.sub (hasDerivAt_deformedSlope_sq tB C ep hz_pos)
    · intro z hz
      have hz_pos : 0 < z := by linarith only [hz.1, hr_pos]
      rw [sub_nonneg]
      have hacc : deformedAccel tB C ep z - 5 * B ^ 2 * (z ^ 4 - 1) =
          (4 * B ^ 2 / (q ^ 2 * (1 + ep) ^ 2)) * residueFunc z q C ep := by
        rw [deformedAccel_sub_five_mul (B := B) (C := C) hz_pos hq_pos.ne'
          (by linarith only [hep_pos] : 1 + ep ≠ 0), residueFunc_def]
      have hfac : 0 ≤ 4 * B ^ 2 / (q ^ 2 * (1 + ep) ^ 2) := by positivity
      have hres_le : residueFunc z q C ep ≤ 0 :=
        residueFunc_partialPlus_nonpos_two_thirds hB ht (Ioo_subset_Icc_self hz)
      have hmul := mul_nonpos_of_nonneg_of_nonpos hfac hres_le
      linarith only [hacc, hmul]
  exact firstOrderIVP_backward_comparison_le hrT hF_cont hG_cont hF_pos hG_pos
    ((continuousOn_yDeformed htB hep_pos hC_pos hεCT).mono Icc_subset_Iic_self)
    (yHeat_isHeatBVP hB0 hT1).1
    ((strictMonoOn_yDeformed htB hep_pos hC_pos hεCT).monotoneOn.mono Icc_subset_Iic_self)
    (yHeat_strictMonoOn hB0 hT1).monotoneOn
    (yDeformed_at_one hep_pos hC_pos (zero_lt_one.trans hT1).le) (yHeat_one hB0 hT1)
    (fun x hx _ ↦ hasDerivAt_yDeformed htB hep_pos hC_pos hεCT hx.2.le)
    (fun x hx _ ↦ (yHeat_hasDerivAt hB0 hT1 hx).congr_deriv (by dsimp [G]; ring)) hFG

end Papers.arxiv_2311_04065
