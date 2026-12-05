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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Partial Boundary-Layer Majorant Scale-Factor Bounds

Establishes lower and upper bounds on the first and second majorant scale-factor iterates
`qOnePlus B t` and `qTwoPlus B t` across `1 ≤ B` and `t ∈ (0, 1 / 2)`, supporting Proposition 5.3.

## Source correspondence

* `heat-arxiv.tex`, Section 5.2.

## Formalization Notes

None in these scale-factor estimates (see `README.md#formalization-notes` for the `1 ≤ B`
requirement in Section 5.2).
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

private lemma exp_two_mul_tanh (x : ℝ) :
    Real.exp (2 * x) = (1 + Real.tanh x) / (1 - Real.tanh x) := by
  rw [Real.one_add_tanh, Real.one_sub_tanh,
    div_div_div_cancel_right₀ (Real.cosh_pos x).ne', ← Real.exp_sub]
  congr 1; ring

/-- For `1 ≤ B`, `967 / 1000 < cZeroPlus B`. -/
theorem tanhFixedPt_gt_of_967 {B : ℝ} (hB : 1 ≤ B) :
    967 / 1000 < cZeroPlus B := by
  rw [cZeroPlus_def]
  have hL : 1 < (3 / 2) * Real.sqrt 2 * B := by
    have hsq : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
    nlinarith only [hB, hsq]
  rw [lt_tanhFixedPt_iff hL (by norm_num)]
  have hexp1 : (1957 / 720 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
  have hexp01 : (221 / 200 : ℝ) ≤ Real.exp (1 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
  have h41 : (41 / 10 : ℝ) < 2 * ((3 / 2) * Real.sqrt 2 * B * (967 / 1000)) := by
    have hsq : (41 / 10 : ℝ) ^ 2 < (2 * (3 / 2) * (967 / 1000)) ^ 2 * 2 := by norm_num
    have hpos : 0 < 2 * (3 / 2) * (967 / 1000) * Real.sqrt 2 := by positivity
    have hsq2 : (2 * (3 / 2) * (967 / 1000) * Real.sqrt 2) ^ 2 =
        (2 * (3 / 2) * (967 / 1000)) ^ 2 * 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    have h1 : (41 / 10 : ℝ) < 2 * (3 / 2) * (967 / 1000) * Real.sqrt 2 := by
      nlinarith only [hsq, hsq2, hpos]
    nlinarith only [hB, h1]
  have hexp_split : Real.exp (41 / 10) = Real.exp 1 ^ 4 * Real.exp (1 / 10) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have hgt : (1967 / 33 : ℝ) < Real.exp (2 * ((3 / 2) * Real.sqrt 2 * B * (967 / 1000))) := by
    have h4 : (1957 / 720 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by positivity) hexp1 4
    have hpow : (1967 / 33 : ℝ) < (1957 / 720 : ℝ) ^ 4 * (221 / 200) := by norm_num
    have hmul : (1957 / 720 : ℝ) ^ 4 * (221 / 200) ≤ Real.exp 1 ^ 4 * Real.exp (1 / 10) :=
      mul_le_mul h4 hexp01 (by positivity) (by positivity)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpow hmul) (hexp_split ▸ Real.exp_lt_exp.mpr h41).le
  rw [exp_two_mul_tanh, show (1967 / 33 : ℝ) = (1 + 967 / 1000) / (1 - 967 / 1000) by norm_num,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 967 / 1000)
      (sub_pos.mpr (Real.tanh_lt_one _))] at hgt
  linarith only [hgt]

private lemma qOnePlus_num_anti {t C₁ C₂ : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2))
    (hC₁ : 24 / 25 ≤ C₁) (hC : C₁ ≤ C₂) :
    1 + (4 / 5) * C₂ * t ^ 4 * Real.sqrt t - (1 - (4 / 5) * t ^ 3) * C₂ ^ 2 * t ^ 3 ≤
      1 + (4 / 5) * C₁ * t ^ 4 * Real.sqrt t - (1 - (4 / 5) * t ^ 3) * C₁ ^ 2 * t ^ 3 := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hw0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hw_lt : Real.sqrt t < 3 / 4 := by nlinarith only [Real.sq_sqrt ht0.le, ht1]
  have ht3 : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have ht3_pos : 0 < t ^ 3 := by positivity
  have hd : (1 + (4 / 5) * C₁ * t ^ 4 * Real.sqrt t - (1 - (4 / 5) * t ^ 3) * C₁ ^ 2 * t ^ 3) -
      (1 + (4 / 5) * C₂ * t ^ 4 * Real.sqrt t - (1 - (4 / 5) * t ^ 3) * C₂ ^ 2 * t ^ 3) =
      (C₂ - C₁) * t ^ 3 * ((1 - (4 / 5) * t ^ 3) * (C₁ + C₂) - (4 / 5) * t * Real.sqrt t) := by
    ring
  have hbr : 0 ≤ (1 - (4 / 5) * t ^ 3) * (C₁ + C₂) - (4 / 5) * t * Real.sqrt t := by
    nlinarith only [ht0, ht1, ht3, hw0, hw_lt, hC₁, hC]
  linarith only [hd, mul_nonneg (mul_nonneg (sub_nonneg.mpr hC) ht3_pos.le) hbr]

private lemma p_hi_77_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw_hi : w ≤ 71 / 100) :
    0 ≤ ((1 + (77 / 100) * (w ^ 2) ^ 3) * (1 - (2 / 5) * (w ^ 2) ^ 3) *
        (1 - (5 / 2) * (w ^ 2) ^ 4 + (13 / 8) * (w ^ 2) ^ 5) -
      (1 + (4 / 5) * (967 / 1000) * (w ^ 2) ^ 4 * w -
        (1 - (4 / 5) * (w ^ 2) ^ 3) * (967 / 1000) ^ 2 * (w ^ 2) ^ 3)) := by
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · norm_num
  · set P := ((1 + (77 / 100) * (w ^ 2) ^ 3) * (1 - (2 / 5) * (w ^ 2) ^ 3) *
        (1 - (5 / 2) * (w ^ 2) ^ 4 + (13 / 8) * (w ^ 2) ^ 5) -
      (1 + (4 / 5) * (967 / 1000) * (w ^ 2) ^ 4 * w -
        (1 - (4 / 5) * (w ^ 2) ^ 3) * (967 / 1000) ^ 2 * (w ^ 2) ^ 3)) / (w ^ 2) ^ 3
    have hP : 0 ≤ P := by
      rcases le_or_gt w (1 / 2) with hw_half | hw_half
      · have hv : 0 ≤ 1 / 2 - w := sub_nonneg.mpr hw_half
        have hcert : (0 : ℝ) ≤ (1305089 / 1000000) * ((1 / 2) - w) ^ 16
            + (1305089 / 62500) * w * ((1 / 2) - w) ^ 15
            + (1949821 / 12500) * w ^ 2 * ((1 / 2) - w) ^ 14
            + (36100157 / 50000) * w ^ 3 * ((1 / 2) - w) ^ 13
            + (926892577 / 400000) * w ^ 4 * ((1 / 2) - w) ^ 12
            + (2733402451 / 500000) * w ^ 5 * ((1 / 2) - w) ^ 11
            + (784364650871 / 80000000) * w ^ 6 * ((1 / 2) - w) ^ 10
            + (109056051191 / 8000000) * w ^ 7 * ((1 / 2) - w) ^ 9
            + (475030233733 / 32000000) * w ^ 8 * ((1 / 2) - w) ^ 8
            + (50790837681 / 4000000) * w ^ 9 * ((1 / 2) - w) ^ 7
            + (4351292643153 / 512000000) * w ^ 10 * ((1 / 2) - w) ^ 6
            + (5633288001087 / 1280000000) * w ^ 11 * ((1 / 2) - w) ^ 5
            + (884255007519 / 512000000) * w ^ 12 * ((1 / 2) - w) ^ 4
            + (63470931957 / 128000000) * w ^ 13 * ((1 / 2) - w) ^ 3
            + (100414809531 / 1024000000) * w ^ 14 * ((1 / 2) - w) ^ 2
            + (6094220067 / 512000000) * w ^ 15 * ((1 / 2) - w)
            + (54514780119 / 81920000000) * w ^ 16 := by positivity
        have hid : (1 / 2 : ℝ) ^ 16 * P =
            (1305089 / 1000000) * ((1 / 2) - w) ^ 16
              + (1305089 / 62500) * w * ((1 / 2) - w) ^ 15
              + (1949821 / 12500) * w ^ 2 * ((1 / 2) - w) ^ 14
              + (36100157 / 50000) * w ^ 3 * ((1 / 2) - w) ^ 13
              + (926892577 / 400000) * w ^ 4 * ((1 / 2) - w) ^ 12
              + (2733402451 / 500000) * w ^ 5 * ((1 / 2) - w) ^ 11
              + (784364650871 / 80000000) * w ^ 6 * ((1 / 2) - w) ^ 10
              + (109056051191 / 8000000) * w ^ 7 * ((1 / 2) - w) ^ 9
              + (475030233733 / 32000000) * w ^ 8 * ((1 / 2) - w) ^ 8
              + (50790837681 / 4000000) * w ^ 9 * ((1 / 2) - w) ^ 7
              + (4351292643153 / 512000000) * w ^ 10 * ((1 / 2) - w) ^ 6
              + (5633288001087 / 1280000000) * w ^ 11 * ((1 / 2) - w) ^ 5
              + (884255007519 / 512000000) * w ^ 12 * ((1 / 2) - w) ^ 4
              + (63470931957 / 128000000) * w ^ 13 * ((1 / 2) - w) ^ 3
              + (100414809531 / 1024000000) * w ^ 14 * ((1 / 2) - w) ^ 2
              + (6094220067 / 512000000) * w ^ 15 * ((1 / 2) - w)
              + (54514780119 / 81920000000) * w ^ 16 := by
          dsimp [P]; field_simp [hw_pos.ne']; ring
        rw [← hid] at hcert
        exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 2) ^ 16)).mp hcert
      · have ha : 0 ≤ w - 1 / 2 := sub_nonneg.mpr hw_half.le
        have hv : 0 ≤ 71 / 100 - w := sub_nonneg.mpr hw_hi
        have hcert : (0 : ℝ) ≤ (54514780119 / 81920000000) * ((71 / 100) - w) ^ 16
            + (2590763174379 / 256000000000) * (w - (1 / 2)) * ((71 / 100) - w) ^ 15
            + (367803954552159 / 5120000000000) * (w - (1 / 2)) ^ 2 * ((71 / 100) - w) ^ 14
            + (40415426872857351 / 128000000000000) * (w - (1 / 2)) ^ 3 * ((71 / 100) - w) ^ 13
            + (24603560666679452913 / 25600000000000000) * (w - (1 / 2)) ^ 4
                * ((71 / 100) - w) ^ 12
            + (3433671039251085417099 / 1600000000000000000) * (w - (1 / 2)) ^ 5
                * ((71 / 100) - w) ^ 11
            + (581110497178851616629093 / 160000000000000000000) * (w - (1 / 2)) ^ 6
                * ((71 / 100) - w) ^ 10
            + (151818183534110022917811 / 32000000000000000000) * (w - (1 / 2)) ^ 7
                * ((71 / 100) - w) ^ 9
            + (2469666557927264197889673 / 512000000000000000000) * (w - (1 / 2)) ^ 8
                * ((71 / 100) - w) ^ 8
            + (12217129710115271642859861 / 3200000000000000000000) * (w - (1 / 2)) ^ 9
                * ((71 / 100) - w) ^ 7
            + (3734589607312364026401924189 / 1600000000000000000000000) * (w - (1 / 2)) ^ 10
                * ((71 / 100) - w) ^ 6
            + (43325697872307104731383482457 / 40000000000000000000000000) * (w - (1 / 2)) ^ 11
                * ((71 / 100) - w) ^ 5
            + (591624261201256069425356665017 / 1600000000000000000000000000)
                * (w - (1 / 2)) ^ 12 * ((71 / 100) - w) ^ 4
            + (1758407554221744539286322681581 / 20000000000000000000000000000)
                * (w - (1 / 2)) ^ 13 * ((71 / 100) - w) ^ 3
            + (26258778779227209451259473364631 / 2000000000000000000000000000000)
                * (w - (1 / 2)) ^ 14 * ((71 / 100) - w) ^ 2
            + (241368957481859061791358564761949 / 250000000000000000000000000000000)
                * (w - (1 / 2)) ^ 15 * ((71 / 100) - w)
            + (1947651283856865271536511717809879 / 200000000000000000000000000000000000)
                * (w - (1 / 2)) ^ 16 := by positivity
        have hid : (71 / 100 - 1 / 2 : ℝ) ^ 16 * P =
            (54514780119 / 81920000000) * ((71 / 100) - w) ^ 16
              + (2590763174379 / 256000000000) * (w - (1 / 2)) * ((71 / 100) - w) ^ 15
              + (367803954552159 / 5120000000000) * (w - (1 / 2)) ^ 2 * ((71 / 100) - w) ^ 14
              + (40415426872857351 / 128000000000000) * (w - (1 / 2)) ^ 3 * ((71 / 100) - w) ^ 13
              + (24603560666679452913 / 25600000000000000) * (w - (1 / 2)) ^ 4
                  * ((71 / 100) - w) ^ 12
              + (3433671039251085417099 / 1600000000000000000) * (w - (1 / 2)) ^ 5
                  * ((71 / 100) - w) ^ 11
              + (581110497178851616629093 / 160000000000000000000) * (w - (1 / 2)) ^ 6
                  * ((71 / 100) - w) ^ 10
              + (151818183534110022917811 / 32000000000000000000) * (w - (1 / 2)) ^ 7
                  * ((71 / 100) - w) ^ 9
              + (2469666557927264197889673 / 512000000000000000000) * (w - (1 / 2)) ^ 8
                  * ((71 / 100) - w) ^ 8
              + (12217129710115271642859861 / 3200000000000000000000) * (w - (1 / 2)) ^ 9
                  * ((71 / 100) - w) ^ 7
              + (3734589607312364026401924189 / 1600000000000000000000000) * (w - (1 / 2)) ^ 10
                  * ((71 / 100) - w) ^ 6
              + (43325697872307104731383482457 / 40000000000000000000000000) * (w - (1 / 2)) ^ 11
                  * ((71 / 100) - w) ^ 5
              + (591624261201256069425356665017 / 1600000000000000000000000000)
                  * (w - (1 / 2)) ^ 12 * ((71 / 100) - w) ^ 4
              + (1758407554221744539286322681581 / 20000000000000000000000000000)
                  * (w - (1 / 2)) ^ 13 * ((71 / 100) - w) ^ 3
              + (26258778779227209451259473364631 / 2000000000000000000000000000000)
                  * (w - (1 / 2)) ^ 14 * ((71 / 100) - w) ^ 2
              + (241368957481859061791358564761949 / 250000000000000000000000000000000)
                  * (w - (1 / 2)) ^ 15 * ((71 / 100) - w)
              + (1947651283856865271536511717809879 / 200000000000000000000000000000000000)
                  * (w - (1 / 2)) ^ 16 := by
          dsimp [P]; field_simp [hw_pos.ne']; ring
        rw [← hid] at hcert
        exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (71 / 100 - 1 / 2) ^ 16)).mp
          hcert
    have heq : (w ^ 2) ^ 3 * P =
        ((1 + (77 / 100) * (w ^ 2) ^ 3) * (1 - (2 / 5) * (w ^ 2) ^ 3) *
            (1 - (5 / 2) * (w ^ 2) ^ 4 + (13 / 8) * (w ^ 2) ^ 5) -
          (1 + (4 / 5) * (967 / 1000) * (w ^ 2) ^ 4 * w -
            (1 - (4 / 5) * (w ^ 2) ^ 3) * (967 / 1000) ^ 2 * (w ^ 2) ^ 3)) := by
      dsimp [P]; field_simp [hw_pos.ne']
    rw [← heq]; exact mul_nonneg (by positivity) hP

/-- Upper bound `qOnePlus B t ≤ 1 + (77 / 100) * t ^ 3` for `1 ≤ B` and `t ∈ (0, 1 / 2)`. -/
theorem qOnePlus_le_77 {B t : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    qOnePlus B t ≤ 1 + (77 / 100) * t ^ 3 := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hc0_967 : 967 / 1000 < cZeroPlus B := tanhFixedPt_gt_of_967 hB
  obtain ⟨hD_lo, _⟩ := sqrt_one_sub_five_t4_bounds ht
  set D := Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)
  have ht3 : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have ht4 : t ^ 4 < 1 / 16 := by nlinarith only [ht0, ht1, ht3]
  have ht5_pos : 0 < t ^ 5 := by positivity
  have hD_pos : 0 < D := lt_trans (by nlinarith only [ht4, ht5_pos]) hD_lo
  have hden_pos : 0 < (1 - (2 / 5) * t ^ 3) * D := mul_pos (by linarith only [ht3]) hD_pos
  have hq1_eq : qOnePlus B t =
      (1 + (4 / 5) * cZeroPlus B * t ^ 4 * Real.sqrt t -
        (1 - (4 / 5) * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) /
        ((1 - (2 / 5) * t ^ 3) * D) := by
    rw [qOnePlus_def, qPlusExact_inv_eq ht0, epsZeroPlus_def]
    have h1 : 1 + (1 - (4 / 5) * t ^ 3) = 2 * (1 - (2 / 5) * t ^ 3) := by ring
    have h2 : 1 - (1 - (4 / 5) * t ^ 3) = (4 / 5) * t ^ 3 := by ring
    have heq2 : 2 / (1 + (1 - (4 / 5) * t ^ 3)) = 1 / (1 - (2 / 5) * t ^ 3) := by
      rw [h1]; field_simp [show (1 - (2 / 5) * t ^ 3 : ℝ) ≠ 0 by linarith only [ht3]]
    rw [heq2, h2, one_div_mul_eq_div, div_div, mul_comm (1 - (2 / 5) * t ^ 3) _]
    congr 1; ring
  rw [hq1_eq, div_le_iff₀ hden_pos]
  have hnum_le := qOnePlus_num_anti ht (by norm_num : (24 / 25 : ℝ) ≤ 967 / 1000) hc0_967.le
  have hden_ge : (1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5) ≤
      (1 - (2 / 5) * t ^ 3) * D :=
    mul_le_mul_of_nonneg_left hD_lo.le (by linarith only [ht3])
  have hmul : (1 + (77 / 100) * t ^ 3) *
      ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5)) ≤
      (1 + (77 / 100) * t ^ 3) * ((1 - (2 / 5) * t ^ 3) * D) :=
    mul_le_mul_of_nonneg_left hden_ge (by positivity)
  set w := Real.sqrt t
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
  have hw_hi : w ≤ 71 / 100 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; nlinarith only [ht1]
  have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
  have hpoly := p_hi_77_nonneg hw_pos.le hw_hi
  rw [← ht_eq] at hpoly
  linarith only [hnum_le, hmul, hpoly]

private lemma qZeroPlus_add_le_qOnePlus_of_quarter {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (1 / 4 : ℝ) (1 / 2)) :
    qZeroPlus t + (23 / 10) * t ^ 4 ≤ qOnePlus B t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have ht_ioo : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht0, ht.2⟩
  obtain ⟨hc0_lo, hc0_hi, _, _, _, _, _⟩ := partialPlus_firstIterate_bounds hB ht_ioo
  obtain ⟨hD_lo, hD_hi⟩ := sqrt_one_sub_five_t4_bounds ht_ioo
  set D := Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)
  have ht3 : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht.2, sq_nonneg t]
  have ht4 : t ^ 4 < 1 / 16 := by nlinarith only [ht0, ht.2, ht3]
  have ht5_pos : 0 < t ^ 5 := by positivity
  have hD_pos : 0 < D := lt_trans (by nlinarith only [ht4, ht5_pos]) hD_lo
  have hden_pos : 0 < (1 - (2 / 5) * t ^ 3) * D := mul_pos (by linarith only [ht3]) hD_pos
  have hq1_eq : qOnePlus B t =
      (1 + (4 / 5) * cZeroPlus B * t ^ 4 * Real.sqrt t -
        (1 - (4 / 5) * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) /
        ((1 - (2 / 5) * t ^ 3) * D) := by
    rw [qOnePlus_def, qPlusExact_inv_eq ht0, epsZeroPlus_def]
    have h1 : 1 + (1 - (4 / 5) * t ^ 3) = 2 * (1 - (2 / 5) * t ^ 3) := by ring
    have h2 : 1 - (1 - (4 / 5) * t ^ 3) = (4 / 5) * t ^ 3 := by ring
    have heq2 : 2 / (1 + (1 - (4 / 5) * t ^ 3)) = 1 / (1 - (2 / 5) * t ^ 3) := by
      rw [h1]; field_simp [show (1 - (2 / 5) * t ^ 3 : ℝ) ≠ 0 by linarith only [ht3]]
    rw [heq2, h2, one_div_mul_eq_div, div_div, mul_comm (1 - (2 / 5) * t ^ 3) _]
    congr 1; ring
  rw [hq1_eq, le_div_iff₀ hden_pos, qZeroPlus_def]
  have hnum_ge := qOnePlus_num_anti ht_ioo (hc0_lo.le) hc0_hi.le
  have hden_le : (1 - (2 / 5) * t ^ 3) * D ≤
      (1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + 2 * t ^ 5) :=
    mul_le_mul_of_nonneg_left hD_hi (by linarith only [ht3])
  have hmul : (1 - (3 / 5) * t ^ 3 + (23 / 10) * t ^ 4) * ((1 - (2 / 5) * t ^ 3) * D) ≤
      (1 - (3 / 5) * t ^ 3 + (23 / 10) * t ^ 4) *
        ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + 2 * t ^ 5)) :=
    mul_le_mul_of_nonneg_left hden_le (by linarith only [ht3, show (0 : ℝ) ≤ t ^ 4 by positivity])
  set w := Real.sqrt t
  have hw_lo : 1 / 2 ≤ w := by rw [Real.le_sqrt (by norm_num) ht0.le]; norm_num; exact ht.1
  have hw_hi : w ≤ 71 / 100 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; nlinarith only [ht.2]
  have hw_pos : 0 < w := lt_of_lt_of_le (by norm_num) hw_lo
  have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
  have ha : 0 ≤ w - 1 / 2 := sub_nonneg.mpr hw_lo
  have hv : 0 ≤ 71 / 100 - w := sub_nonneg.mpr hw_hi
  set P := ((1 + (4 / 5) * 1 * (w ^ 2) ^ 4 * w -
        (1 - (4 / 5) * (w ^ 2) ^ 3) * 1 ^ 2 * (w ^ 2) ^ 3) -
      (1 - (3 / 5) * (w ^ 2) ^ 3 + (23 / 10) * (w ^ 2) ^ 4) *
        ((1 - (2 / 5) * (w ^ 2) ^ 3) * (1 - (5 / 2) * (w ^ 2) ^ 4 + 2 * (w ^ 2) ^ 5))) /
      (w ^ 2) ^ 4
  have hid : (71 / 100 - 1 / 2 : ℝ) ^ 16 * P =
      (27873 / 204800) * ((71 / 100) - w) ^ 16
        + (41061303 / 20480000) * (w - (1 / 2)) * ((71 / 100) - w) ^ 15
        + (28138137723 / 2048000000) * (w - (1 / 2)) ^ 2 * ((71 / 100) - w) ^ 14
        + (743741973639 / 12800000000) * (w - (1 / 2)) ^ 3 * ((71 / 100) - w) ^ 13
        + (868660182946773 / 5120000000000) * (w - (1 / 2)) ^ 4 * ((71 / 100) - w) ^ 12
        + (46411522889630661 / 128000000000000) * (w - (1 / 2)) ^ 5 * ((71 / 100) - w) ^ 11
        + (7511202939396311883 / 12800000000000000) * (w - (1 / 2)) ^ 6 * ((71 / 100) - w) ^ 10
        + (117487309236827258223 / 160000000000000000) * (w - (1 / 2)) ^ 7
            * ((71 / 100) - w) ^ 9
        + (23028024761553512037573 / 32000000000000000000) * (w - (1 / 2)) ^ 8
            * ((71 / 100) - w) ^ 8
        + (445317654222763272116001 / 800000000000000000000) * (w - (1 / 2)) ^ 9
            * ((71 / 100) - w) ^ 7
        + (5461427612585448908045397 / 16000000000000000000000) * (w - (1 / 2)) ^ 10
            * ((71 / 100) - w) ^ 6
        + (20768241305822460844352049 / 125000000000000000000000) * (w - (1 / 2)) ^ 11
            * ((71 / 100) - w) ^ 5
        + (12785897531684266525857271671 / 200000000000000000000000000) * (w - (1 / 2)) ^ 12
            * ((71 / 100) - w) ^ 4
        + (95560228465940455054436160387 / 5000000000000000000000000000) * (w - (1 / 2)) ^ 13
            * ((71 / 100) - w) ^ 3
        + (2116906152170728766550888554001 / 500000000000000000000000000000)
            * (w - (1 / 2)) ^ 14 * ((71 / 100) - w) ^ 2
        + (3881589567865645711946907295467 / 6250000000000000000000000000000)
            * (w - (1 / 2)) ^ 15 * ((71 / 100) - w)
        + (56183522137734229387667264642283 / 1250000000000000000000000000000000)
            * (w - (1 / 2)) ^ 16 := by
    dsimp [P]; field_simp [hw_pos.ne']; ring
  have hcert : (0 : ℝ) ≤ (71 / 100 - 1 / 2 : ℝ) ^ 16 * P := by rw [hid]; positivity
  have hP : 0 ≤ P :=
    (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (71 / 100 - 1 / 2) ^ 16)).mp hcert
  have hpoly : 0 ≤ (1 + (4 / 5) * 1 * t ^ 4 * w - (1 - (4 / 5) * t ^ 3) * 1 ^ 2 * t ^ 3) -
      (1 - (3 / 5) * t ^ 3 + (23 / 10) * t ^ 4) *
        ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + 2 * t ^ 5)) := by
    have heq : (w ^ 2) ^ 4 * P =
        (1 + (4 / 5) * 1 * (w ^ 2) ^ 4 * w - (1 - (4 / 5) * (w ^ 2) ^ 3) * 1 ^ 2 * (w ^ 2) ^ 3) -
          (1 - (3 / 5) * (w ^ 2) ^ 3 + (23 / 10) * (w ^ 2) ^ 4) *
            ((1 - (2 / 5) * (w ^ 2) ^ 3) * (1 - (5 / 2) * (w ^ 2) ^ 4 + 2 * (w ^ 2) ^ 5)) := by
      dsimp [P]; field_simp [hw_pos.ne']
    rw [ht_eq, ← heq]; exact mul_nonneg (by positivity) hP
  linarith only [hnum_ge, hmul, hpoly]

/-- Convex-hull lower bound on `qTwoPlus B t` and `qTwoPlus B t < qOnePlus B t` for `1 ≤ B` and
`t ∈ (0, 1 / 2)`. -/
theorem qTwoPlus_ge_hull {B t : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    qTwoPlus B t < qOnePlus B t ∧
      (11 / 20) * qZeroPlus t + (9 / 20) * qOnePlus B t +
          residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t) / 20 * t ^ 4 ≤
        qTwoPlus B t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have ht4_pos : 0 < t ^ 4 := by positivity
  obtain ⟨hc0_lo, hc0_hi, hq1_lo, _, _, hR1_lt, _⟩ := partialPlus_firstIterate_bounds hB ht
  have hq1_le_77 := qOnePlus_le_77 hB ht
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, by linarith only [ht1]⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_gt1 : 1 < epsPlus B t := by rw [epsPlus_def]; linarith only [hep_mem.1, ht3_pos]
  have hep_ub : epsPlus B t < 1 + (13 / 20) * t ^ 3 := by
    rw [epsPlus_def]; linarith only [hep_mem.2]
  have hq2_lt : qTwoPlus B t < qOnePlus B t := by
    rw [qTwoPlus_def]
    have h20B : 0 < 20 * B ^ 2 := by positivity
    have hneg : residueFunc t⁻¹ (qOnePlus B t) (cOnePlus B t) (epsPlus B t) / (20 * B ^ 2) * t ^ 4 <
        0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith only [hR1_lt]) h20B) ht4_pos
    linarith only [hneg]
  set R1 := residueFunc t⁻¹ (qOnePlus B t) (cOnePlus B t) (epsPlus B t)
  set R10 := residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t)
  have hd_q1 : R1 - R10 = -(5 / 4) * (1 + epsPlus B t) ^ 2 * ((t⁻¹) ^ 4 - 1) *
      (qOnePlus B t - qZeroPlus t) * (qOnePlus B t + qZeroPlus t) := by
    dsimp [R1, R10]; rw [residueFunc_expr, residueFunc_expr]; ring
  have hq1_sub_nn : 0 ≤ qOnePlus B t - qZeroPlus t := by linarith only [hq1_lo, ht4_pos]
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have hT4_pos : 0 < (t⁻¹) ^ 4 := by positivity
  have hT4_sub : ((t⁻¹) ^ 4 - 1) * (qOnePlus B t - qZeroPlus t) ≤
      (t⁻¹) ^ 4 * (qOnePlus B t - qZeroPlus t) := by
    nlinarith only [hq1_sub_nn]
  have h1ep_ub : 1 + epsPlus B t < 333 / 160 := by linarith only [hep_ub, ht3_lt]
  have h1ep_pos : 0 < 1 + epsPlus B t := by linarith only [hep_gt1]
  have hq_sum_ub : qOnePlus B t + qZeroPlus t ≤ 1617 / 800 := by
    rw [qZeroPlus_def]; linarith only [hq1_le_77, ht3_lt]
  have hq_sum_nn : 0 ≤ qOnePlus B t + qZeroPlus t := by
    have hq0_nn : 0 ≤ qZeroPlus t := by rw [qZeroPlus_def]; linarith only [ht3_lt]
    linarith only [hq0_nn, hq1_lo, ht4_pos]
  have hfac_ub : (5 / 4) * (1 + epsPlus B t) ^ 2 * (qOnePlus B t + qZeroPlus t) ≤ 11 := by
    have hsq : (1 + epsPlus B t) ^ 2 ≤ (333 / 160) ^ 2 := by nlinarith only [h1ep_pos, h1ep_ub]
    have hmul : (5 / 4) * (1 + epsPlus B t) ^ 2 * (qOnePlus B t + qZeroPlus t) ≤
        (5 / 4) * (333 / 160) ^ 2 * (1617 / 800) := by
      have hm1 : (5 / 4 : ℝ) * (1 + epsPlus B t) ^ 2 ≤ (5 / 4) * (333 / 160) ^ 2 := by
        linarith only [hsq]
      exact mul_le_mul hm1 hq_sum_ub hq_sum_nn (by norm_num)
    linarith only [hmul]
  have hprod_ub : (5 / 4) * (1 + epsPlus B t) ^ 2 * ((t⁻¹) ^ 4 - 1) *
      (qOnePlus B t - qZeroPlus t) * (qOnePlus B t + qZeroPlus t) ≤
      11 * ((t⁻¹) ^ 4 * (qOnePlus B t - qZeroPlus t)) := by
    have hT4_ge : 1 ≤ (t⁻¹) ^ 4 := one_le_pow₀ (by linarith only [hT])
    calc (5 / 4) * (1 + epsPlus B t) ^ 2 * ((t⁻¹) ^ 4 - 1) *
          (qOnePlus B t - qZeroPlus t) * (qOnePlus B t + qZeroPlus t)
        = ((5 / 4) * (1 + epsPlus B t) ^ 2 * (qOnePlus B t + qZeroPlus t)) *
            (((t⁻¹) ^ 4 - 1) * (qOnePlus B t - qZeroPlus t)) := by ring
      _ ≤ 11 * ((t⁻¹) ^ 4 * (qOnePlus B t - qZeroPlus t)) :=
          mul_le_mul hfac_ub hT4_sub (mul_nonneg (sub_nonneg.mpr hT4_ge) hq1_sub_nn) (by norm_num)
  have hR1_lb : R10 - 11 * ((t⁻¹) ^ 4 * (qOnePlus B t - qZeroPlus t)) ≤ R1 := by
    linarith only [hd_q1, hprod_ub]
  have h20 : (20 : ℝ) ≤ 20 * B ^ 2 := by nlinarith only [hB]
  have hdiv : (R10 - 11 * ((t⁻¹) ^ 4 * (qOnePlus B t - qZeroPlus t))) / 20 ≤
      R1 / (20 * B ^ 2) := by
    have hneg : R1 ≤ 0 := by linarith only [hR1_lt]
    calc (R10 - 11 * ((t⁻¹) ^ 4 * (qOnePlus B t - qZeroPlus t))) / 20 ≤ R1 / 20 := by
          linarith only [hR1_lb]
      _ ≤ R1 / (20 * B ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [h20, hneg]
  have ht4_inv : (t⁻¹) ^ 4 * t ^ 4 = 1 := by field_simp [ht0.ne']
  have heq : (R10 - 11 * ((t⁻¹) ^ 4 * (qOnePlus B t - qZeroPlus t))) / 20 * t ^ 4 =
      R10 / 20 * t ^ 4 - (11 / 20) * (qOnePlus B t - qZeroPlus t) := by
    calc _ = R10 / 20 * t ^ 4 - (11 / 20) * (((t⁻¹) ^ 4 * t ^ 4) *
          (qOnePlus B t - qZeroPlus t)) := by ring
      _ = _ := by rw [ht4_inv, one_mul]
  have hmul := mul_le_mul_of_nonneg_right hdiv ht4_pos.le
  rw [heq] at hmul
  refine ⟨hq2_lt, ?_⟩
  rw [qTwoPlus_def]
  dsimp [R1] at hmul
  linarith only [hmul]

private lemma r10_ge_neg_one_of_ge_7_20 {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ico (7 / 20 : ℝ) (1 / 2)) :
    -1 ≤ residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have ht_ioo : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht0, ht.2⟩
  have hT_gt : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht.2]
  have hT_le : t⁻¹ ≤ 20 / 7 := by rw [inv_le_comm₀ ht0 (by norm_num)]; norm_num; exact ht.1
  obtain ⟨hc0_lo, hc0_hi, hq1_lo, hq1_hi, hc_bds, _, _⟩ := partialPlus_firstIterate_bounds hB ht_ioo
  have hc0_967 : 967 / 1000 < cZeroPlus B := tanhFixedPt_gt_of_967 hB
  have ht4_nn : (0 : ℝ) ≤ t ^ 4 := by positivity
  have hq0_le_q1 : qZeroPlus t ≤ qOnePlus B t := by linarith only [hq1_lo, ht4_nn]
  obtain ⟨hc1_lo, _, hc1_hi, _⟩ := hc_bds (qOnePlus B t) hq0_le_q1 hq1_hi
  rw [← cOnePlus_def] at hc1_lo hc1_hi
  have hc1_pos : 0 < cOnePlus B t := lt_trans (by norm_num) hc1_lo
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, by linarith only [ht.2]⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_gt1 : 1 < epsPlus B t := by
    rw [epsPlus_def]; linarith only [hep_mem.1, show (0 : ℝ) < t ^ 3 by positivity]
  have hep_ub : epsPlus B t < 1 + (13 / 20) * t ^ 3 := by
    rw [epsPlus_def]; linarith only [hep_mem.2]
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht.2, sq_nonneg t]
  have hep_173 : epsPlus B t < 173 / 160 := by linarith only [hep_ub, ht3_lt]
  have hep_pos : 0 < epsPlus B t := by linarith only [hep_gt1]
  have hep_lo : 20343 / 20000 ≤ epsPlus B t := by
    have ht3_ge : (7 / 20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht.1 3
    rw [epsPlus_def]; linarith only [hep_mem.1, ht3_ge]
  have hc1_ub : cOnePlus B t < 20000 / 20343 := by
    have hinv : (epsPlus B t)⁻¹ ≤ (20343 / 20000)⁻¹ := inv_anti₀ (by norm_num) hep_lo
    linarith only [hc1_hi, hinv]
  have hc1_lt1 : cOnePlus B t < 1 := lt_trans hc1_ub (by norm_num)
  have hc_sub_ub : cOnePlus B t - cZeroPlus B < 17 / 1000 := by linarith only [hc1_ub, hc0_967]
  have hR0 : residueFunc t⁻¹ (qZeroPlus t) (cZeroPlus B) (epsPlus B t) = 0 := by
    simpa [qZeroPlus_def, epsPlus_def] using residueFunc_epsPartialPlus ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  set R10 := residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t)
  have hdiff_eq : R10 =
      7 * (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) * (t⁻¹) ^ ((5 : ℝ) / 2) +
        -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
          (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ +
        -epsPlus B t * (1 - epsPlus B t) *
          (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) * (t⁻¹) ^ (-(1 : ℝ) / 2) +
        -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) * (t⁻¹) ^ (-2 : ℝ) := by
    rw [← sub_zero R10, ← hR0]; dsimp [R10]; repeat rw [residueFunc_expr]
    ring
  have hquad_pos : 0 < 4 * epsPlus B t - 1 - epsPlus B t ^ 2 := by
    nlinarith only [hep_gt1, hep_173]
  have hquad_lt : 4 * epsPlus B t - 1 - epsPlus B t ^ 2 < 11 / 5 := by
    nlinarith only [hep_gt1, hep_173]
  have h1 : -(1 / 5 : ℝ) ≤ 7 * (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) *
      (t⁻¹) ^ ((5 : ℝ) / 2) := by
    have hp52_pos : 0 < (t⁻¹) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    rcases le_or_gt (cOnePlus B t) (cZeroPlus B) with hle | hlt
    · have h0 : 0 ≤ 7 * (epsPlus B t - 1) * (cZeroPlus B - cOnePlus B t) *
          (t⁻¹) ^ ((5 : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hep_gt1]))
          (by linarith only [hle])) hp52_pos.le
      linarith only [h0]
    · have hsqrt_T : Real.sqrt t⁻¹ < 17 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith only [hT_le]
      have hT52_eq : (t⁻¹) ^ ((5 : ℝ) / 2) = (t⁻¹) ^ 2 * Real.sqrt t⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; norm_num
      have hT52_le : (t⁻¹) ^ ((5 : ℝ) / 2) ≤ 14 := by
        have hT2_le : (t⁻¹) ^ 2 ≤ (20 / 7) ^ 2 := by nlinarith only [hT_gt, hT_le]
        rw [hT52_eq]; nlinarith only [hT2_le, hsqrt_T, Real.sqrt_nonneg t⁻¹]
      have hsub_nn : 0 ≤ cOnePlus B t - cZeroPlus B := sub_nonneg.mpr hlt.le
      have hep_sm : epsPlus B t - 1 < 13 / 160 := by linarith only [hep_173]
      have hprod : (epsPlus B t - 1) * (cOnePlus B t - cZeroPlus B) * (t⁻¹) ^ ((5 : ℝ) / 2) ≤
          (13 / 160) * (17 / 1000) * 14 := by
        have hm1 : (epsPlus B t - 1) * (cOnePlus B t - cZeroPlus B) ≤ (13 / 160) * (17 / 1000) :=
          mul_le_mul hep_sm.le hc_sub_ub.le hsub_nn (by norm_num)
        exact mul_le_mul hm1 hT52_le hp52_pos.le (by norm_num)
      linarith only [hprod]
  have h2 : -(1 / 2 : ℝ) ≤ -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
      (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ := by
    rcases le_or_gt (cOnePlus B t) (cZeroPlus B) with hle | hlt
    · have hsq : 0 ≤ cZeroPlus B ^ 2 - cOnePlus B t ^ 2 := by
        nlinarith only [hle, hc1_pos, hc0_lo]
      have hpos : 0 ≤ 2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
          (cZeroPlus B ^ 2 - cOnePlus B t ^ 2) * t⁻¹ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hquad_pos.le) hsq) (by positivity)
      linarith only [hpos]
    · have hsq_le : cOnePlus B t ^ 2 - cZeroPlus B ^ 2 ≤ 34 / 1000 := by
        have hid : cOnePlus B t ^ 2 - cZeroPlus B ^ 2 =
            (cOnePlus B t - cZeroPlus B) * (cOnePlus B t + cZeroPlus B) := by ring
        nlinarith only [hid, hc_sub_ub, hc1_lt1, hc0_hi, hlt]
      have hsq_nn : 0 ≤ cOnePlus B t ^ 2 - cZeroPlus B ^ 2 := by
        nlinarith only [hlt, hc0_lo]
      have hprod : (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
          (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ (11 / 5) * (34 / 1000) * (20 / 7) := by
        have hm1 := mul_le_mul hquad_lt.le hsq_le hsq_nn (by norm_num)
        exact mul_le_mul hm1 hT_le (by positivity) (by norm_num)
      linarith only [hprod]
  have h3 : -(1 / 25 : ℝ) ≤ -epsPlus B t * (1 - epsPlus B t) *
      (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) * (t⁻¹) ^ (-(1 : ℝ) / 2) := by
    have he_nn : 0 ≤ epsPlus B t * (epsPlus B t - 1) := by nlinarith only [hep_gt1]
    have he_lt : epsPlus B t * (epsPlus B t - 1) ≤ 1 / 10 := by nlinarith only [hep_gt1, hep_173]
    have hdiff : -(2 / 5 : ℝ) ≤ cOnePlus B t ^ 3 - cZeroPlus B ^ 3 := by
      have hc0_3 : cZeroPlus B ^ 3 ≤ 1 := pow_le_one₀ (by linarith only [hc0_lo]) hc0_hi.le
      have hc1_3 : (3 / 5 : ℝ) ≤ cOnePlus B t ^ 3 := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 736 / 865) hc1_lo.le 3
        linarith only [hpow]
      linarith only [hc0_3, hc1_3]
    have hpm12 : (t⁻¹) ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hT_gt]) (by norm_num)
    have hpm12_nn : 0 ≤ (t⁻¹) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hprod : -(1 / 25 : ℝ) ≤ epsPlus B t * (epsPlus B t - 1) *
        (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) := by
      nlinarith only [he_nn, he_lt, hdiff]
    have heq : -epsPlus B t * (1 - epsPlus B t) * (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) *
        (t⁻¹) ^ (-(1 : ℝ) / 2) =
        (epsPlus B t * (epsPlus B t - 1) * (cOnePlus B t ^ 3 - cZeroPlus B ^ 3)) *
          (t⁻¹) ^ (-(1 : ℝ) / 2) := by ring
    rw [heq]; nlinarith only [hprod, hpm12, hpm12_nn]
  have h4 : -(1 / 20 : ℝ) ≤ -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) *
      (t⁻¹) ^ (-2 : ℝ) := by
    have hdiff : cOnePlus B t ^ 4 - cZeroPlus B ^ 4 ≤ 1 / 10 := by
      have hc1_4 : cOnePlus B t ^ 4 ≤ (20000 / 20343 : ℝ) ^ 4 :=
        pow_le_pow_left₀ hc1_pos.le hc1_ub.le 4
      have hc0_4 : (967 / 1000 : ℝ) ^ 4 ≤ cZeroPlus B ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hc0_967.le 4
      linarith only [hc1_4, hc0_4]
    have hep_sq : epsPlus B t ^ 2 < 6 / 5 := by nlinarith only [hep_gt1, hep_173]
    have hprod : -(3 / 25 : ℝ) ≤ -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) := by
      nlinarith only [hdiff, hep_gt1, hep_sq]
    have hpm2_eq : (t⁻¹) ^ (-2 : ℝ) = t ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.rpow_ofNat, inv_pow, inv_inv]
    have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht0, ht.2]
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    rw [hpm2_eq]; nlinarith only [hprod, ht2_le, ht2_nn]
  rw [hdiff_eq]; linarith only [h1, h2, h3, h4]

/-- Piecewise lower and upper bounds on `qTwoPlus B t` for `1 ≤ B` and `t ∈ (0, 1 / 2)`. -/
theorem qTwoPlus_bounds {B t : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    qZeroPlus t + (1 / 2) * t ^ 4 ≤ qTwoPlus B t ∧
      qTwoPlus B t < qOnePlus B t ∧
      (t ∈ Ico (1 / 4 : ℝ) (7 / 20) → qZeroPlus t + (43 / 50) * t ^ 4 ≤ qTwoPlus B t) ∧
      (t ∈ Ico (7 / 20 : ℝ) (1 / 2) →
        qZeroPlus t + (197 / 200) * t ^ 4 ≤ qTwoPlus B t ∧ 49 / 50 ≤ qTwoPlus B t) := by
  have ht0 : 0 < t := ht.1
  have ht4_pos : 0 < t ^ 4 := by positivity
  obtain ⟨_, _, hq1_lo, _, _, _, hR10_lo⟩ := partialPlus_firstIterate_bounds hB ht
  obtain ⟨hq2_lt, h_hull⟩ := qTwoPlus_ge_hull hB ht
  have hlo_half : qZeroPlus t + (1 / 2) * t ^ 4 ≤ qTwoPlus B t := by
    have h1 : -(7 / 2 : ℝ) / 20 * t ^ 4 ≤
        residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t) / 20 * t ^ 4 := by
      nlinarith only [hR10_lo, ht4_pos]
    linarith only [h_hull, h1, hq1_lo, ht4_pos]
  refine ⟨hlo_half, hq2_lt, ?_, ?_⟩
  · intro ht_mid
    have hq1_23 := qZeroPlus_add_le_qOnePlus_of_quarter hB ⟨ht_mid.1, ht.2⟩
    have h1 : -(7 / 2 : ℝ) / 20 * t ^ 4 ≤
        residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t) / 20 * t ^ 4 := by
      nlinarith only [hR10_lo, ht4_pos]
    linarith only [h_hull, h1, hq1_23]
  · intro ht_hi
    have hq1_23 := qZeroPlus_add_le_qOnePlus_of_quarter hB
      ⟨le_trans (by norm_num) ht_hi.1, ht_hi.2⟩
    have hR10_1 := r10_ge_neg_one_of_ge_7_20 hB ht_hi
    have h1 : -(1 : ℝ) / 20 * t ^ 4 ≤
        residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t) / 20 * t ^ 4 := by
      nlinarith only [hR10_1, ht4_pos]
    have h_197 : qZeroPlus t + (197 / 200) * t ^ 4 ≤ qTwoPlus B t := by
      linarith only [h_hull, h1, hq1_23]
    have h49 : 49 / 50 ≤ qZeroPlus t + (197 / 200) * t ^ 4 := by
      have ha : 0 ≤ t := ht0.le
      have hv : 0 ≤ 1 / 2 - t := sub_nonneg.mpr ht_hi.2.le
      have hpos : (0 : ℝ) ≤ (1 / 50) * (1 / 2 - t) ^ 4 + (2 / 25) * t * (1 / 2 - t) ^ 3 +
          (3 / 25) * t ^ 2 * (1 / 2 - t) ^ 2 + (1 / 200) * t ^ 3 * (1 / 2 - t) +
          (21 / 3200) * t ^ 4 := by positivity
      have hid : (1 / 2 : ℝ) ^ 4 * (1 - (3 / 5) * t ^ 3 + (197 / 200) * t ^ 4 - 49 / 50) =
          (1 / 50) * (1 / 2 - t) ^ 4 + (2 / 25) * t * (1 / 2 - t) ^ 3 +
            (3 / 25) * t ^ 2 * (1 / 2 - t) ^ 2 + (1 / 200) * t ^ 3 * (1 / 2 - t) +
            (21 / 3200) * t ^ 4 := by ring
      rw [← hid] at hpos
      have hsub := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 2) ^ 4)).mp hpos
      rw [qZeroPlus_def]; linarith only [hsub]
    exact ⟨h_197, h49.trans h_197⟩

end Papers.arxiv_2311_04065
