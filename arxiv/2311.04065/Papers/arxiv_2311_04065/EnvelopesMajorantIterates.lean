module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2311_04065.DeformedODE
public import Papers.arxiv_2311_04065.Residue
public import Papers.arxiv_2311_04065.Transcendental

/-!
# Partial Boundary-Layer Majorant Parameters and First-Iterate Estimates

Definitions and first-iterate parameter and residue estimates for the partial boundary-layer upper
envelope `yPartialPlus` in Section 5.2 of Halic (`arXiv:2311.04065`):

1. Initial parameters `qZeroPlus` (`q_{0+}(t)`), `epsZeroPlus` (`ε_{0+}(t)`), `cZeroPlus`
   (`C_{0+}(B)`), deformation parameter `epsPlus` (`ε_+(B, t)`), and right-endpoint slope-matching
   factor `qPlusExact` (`q_+(T, ε, C)`).
2. First and second iterate parameters `qOnePlus`, `cOnePlus`, `qTwoPlus`, `cTwoPlus`, and partial
   upper envelope `yPartialPlus` (`y_+(x)`).
3. Small-`t` expansion `qPlusExact_inv_eq`, denominator bracket `sqrt_one_sub_five_t4_bounds`, and
   first-iterate bounds `partialPlus_firstIterate_bounds` for `1 ≤ B` and `t ∈ (0, 1 / 2)`.

## Source correspondence

* `heat-arxiv.tex`, Section 5.2.

## Formalization Notes

None in the parameter definitions and first-iterate estimates formalized here (all results are
proved under standard Lean axioms).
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

/-! ### 1. Partial Majorant Parameter Definitions -/

/-- Initial scale factor `q_{0+}(t) = 1 - (3 / 5) t³` for the partial majorant. -/
noncomputable def qZeroPlus (t : ℝ) : ℝ := 1 - (3 / 5) * t ^ 3

/-- Unfolding identity for `qZeroPlus`. -/
theorem qZeroPlus_def (t : ℝ) : qZeroPlus t = 1 - (3 / 5) * t ^ 3 := by unfold qZeroPlus; rfl

/-- Initial deformation parameter `ε_{0+}(t) = 1 - (4 / 5) t³` for the partial majorant. -/
noncomputable def epsZeroPlus (t : ℝ) : ℝ := 1 - (4 / 5) * t ^ 3

/-- Unfolding identity for `epsZeroPlus`. -/
theorem epsZeroPlus_def (t : ℝ) : epsZeroPlus t = 1 - (4 / 5) * t ^ 3 := by unfold epsZeroPlus; rfl

/-- Asymptotic left-boundary parameter `C_{0+}(B) = c₀((3 / 2) √2 B)`. -/
noncomputable def cZeroPlus (B : ℝ) : ℝ := tanhFixedPt ((3 / 2) * Real.sqrt 2 * B)

/-- Unfolding identity for `cZeroPlus`. -/
theorem cZeroPlus_def (B : ℝ) : cZeroPlus B = tanhFixedPt ((3 / 2) * Real.sqrt 2 * B) := by
  unfold cZeroPlus; rfl

/-- Partial majorant deformation parameter `ε_+(B, t) = ε_+(t, C_{0+}(B))`. -/
noncomputable def epsPlus (B t : ℝ) : ℝ := epsPartialPlus t (cZeroPlus B)

/-- Unfolding identity for `epsPlus`. -/
theorem epsPlus_def (B t : ℝ) : epsPlus B t = epsPartialPlus t (cZeroPlus B) := by
  unfold epsPlus; rfl

/-- Right-endpoint slope-matching scale factor `q_+(T, ε, C)` without the `Δ` term. -/
noncomputable def qPlusExact (T ε C : ℝ) : ℝ :=
  2 / (1 + ε) * (T ^ ((5 : ℝ) / 2) + (1 - ε) * C * T - ε * C ^ 2 * T ^ (-(1 : ℝ) / 2)) /
    Real.sqrt (T ^ 5 - 5 * T + 4)

/-- Unfolding identity for `qPlusExact`. -/
theorem qPlusExact_def (T ε C : ℝ) :
    qPlusExact T ε C =
      2 / (1 + ε) * (T ^ ((5 : ℝ) / 2) + (1 - ε) * C * T - ε * C ^ 2 * T ^ (-(1 : ℝ) / 2)) /
        Real.sqrt (T ^ 5 - 5 * T + 4) := by
  unfold qPlusExact; rfl

/-- First-iterate scale factor `q_{1+}(B, t) = q_+(t⁻¹, ε_{0+}(t), C_{0+}(B))`. -/
noncomputable def qOnePlus (B t : ℝ) : ℝ := qPlusExact t⁻¹ (epsZeroPlus t) (cZeroPlus B)

/-- Unfolding identity for `qOnePlus`. -/
theorem qOnePlus_def (B t : ℝ) :
    qOnePlus B t = qPlusExact t⁻¹ (epsZeroPlus t) (cZeroPlus B) := by
  unfold qOnePlus; rfl

/-- First-iterate boundary parameter `C_{1+}(B, t)`. -/
noncomputable def cOnePlus (B t : ℝ) : ℝ :=
  genTransUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2))
    ((3 / 2) * Real.sqrt 2 * (B / qOnePlus B t)) (epsPlus B t) 1

/-- Unfolding identity for `cOnePlus`. -/
theorem cOnePlus_def (B t : ℝ) :
    cOnePlus B t =
      genTransUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2))
        ((3 / 2) * Real.sqrt 2 * (B / qOnePlus B t)) (epsPlus B t) 1 := by
  unfold cOnePlus; rfl

/-- Gradient-corrected second-iterate scale factor `q_{2+}(B, t)`. -/
noncomputable def qTwoPlus (B t : ℝ) : ℝ :=
  qOnePlus B t + residueFunc t⁻¹ (qOnePlus B t) (cOnePlus B t) (epsPlus B t) / (20 * B ^ 2) * t ^ 4

/-- Unfolding identity for `qTwoPlus`. -/
theorem qTwoPlus_def (B t : ℝ) :
    qTwoPlus B t =
      qOnePlus B t +
        residueFunc t⁻¹ (qOnePlus B t) (cOnePlus B t) (epsPlus B t) / (20 * B ^ 2) * t ^ 4 := by
  unfold qTwoPlus; rfl

/-- Second-iterate boundary parameter `C_{2+}(B, t)`. -/
noncomputable def cTwoPlus (B t : ℝ) : ℝ :=
  genTransUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2))
    ((3 / 2) * Real.sqrt 2 * (B / qTwoPlus B t)) (epsPlus B t) 1

/-- Unfolding identity for `cTwoPlus`. -/
theorem cTwoPlus_def (B t : ℝ) :
    cTwoPlus B t =
      genTransUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2))
        ((3 / 2) * Real.sqrt 2 * (B / qTwoPlus B t)) (epsPlus B t) 1 := by
  unfold cTwoPlus; rfl

/-- Partial upper envelope `y_+(x)` along the boundary layer `y ∈ [√(t⁻¹), t⁻¹]`. -/
noncomputable def yPartialPlus (B t x : ℝ) : ℝ :=
  yDeformed (B / qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) t⁻¹ x

/-- Unfolding identity for `yPartialPlus`. -/
theorem yPartialPlus_def (B t x : ℝ) :
    yPartialPlus B t x = yDeformed (B / qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) t⁻¹ x := by
  unfold yPartialPlus; rfl

/-! ### 2. Small-`t` Expansion, Denominator Bracket, and Hyperbolic Estimates -/

/-- Exact small-`t` formula for `qPlusExact t⁻¹ ε C` in terms of `t` and `√t` for `0 < t`. -/
theorem qPlusExact_inv_eq {t ε C : ℝ} (ht0 : 0 < t) :
    qPlusExact t⁻¹ ε C =
      2 / (1 + ε) * (1 + (1 - ε) * C * (t * Real.sqrt t) - ε * C ^ 2 * t ^ 3) /
        Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) := by
  set w := Real.sqrt t
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
  have hw_ne : w ≠ 0 := hw_pos.ne'
  have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
  have htinv : t⁻¹ = (w⁻¹) ^ 2 := by rw [ht_eq, inv_pow]
  have hp52 : (t⁻¹) ^ ((5 : ℝ) / 2) = (w⁻¹) ^ 5 := by
    rw [htinv, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hw_pos.le)]; norm_num
  have hpm12 : (t⁻¹) ^ (-(1 : ℝ) / 2) = w := by
    rw [htinv, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hw_pos.le),
      show (2 : ℕ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  have hpoly : (t⁻¹) ^ 5 - 5 * t⁻¹ + 4 = (w⁻¹) ^ 10 * (1 - 5 * t ^ 4 + 4 * t ^ 5) := by
    rw [ht_eq]; field_simp
  have hsqrt : Real.sqrt ((t⁻¹) ^ 5 - 5 * t⁻¹ + 4) =
      (w⁻¹) ^ 5 * Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) := by
    rw [hpoly, Real.sqrt_mul (by positivity),
      show (w⁻¹) ^ 10 = ((w⁻¹) ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [qPlusExact_def, hp52, hpm12, hsqrt, ht_eq]
  change 2 / (1 + ε) * ((w⁻¹) ^ 5 + (1 - ε) * C * (w ^ 2)⁻¹ - ε * C ^ 2 * w) /
      ((w⁻¹) ^ 5 * Real.sqrt (1 - 5 * (w ^ 2) ^ 4 + 4 * (w ^ 2) ^ 5)) =
    2 / (1 + ε) * (1 + (1 - ε) * C * (w ^ 2 * w) - ε * C ^ 2 * (w ^ 2) ^ 3) /
      Real.sqrt (1 - 5 * (w ^ 2) ^ 4 + 4 * (w ^ 2) ^ 5)
  field_simp

/-- Two-sided polynomial bracket for `√(1 - 5 t⁴ + 4 t⁵)` on `(0, 1 / 2)`. -/
theorem sqrt_one_sub_five_t4_bounds {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5 < Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) ∧
      Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5) ≤ 1 - (5 / 2) * t ^ 4 + 2 * t ^ 5 := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have ht3 : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have ht4 : t ^ 4 < 1 / 16 := by nlinarith only [ht0, ht1, ht3]
  have ht5_pos : 0 < t ^ 5 := by positivity
  have hlo_pos : 0 < 1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5 := by nlinarith only [ht4, ht5_pos]
  have hhi_pos : 0 ≤ 1 - (5 / 2) * t ^ 4 + 2 * t ^ 5 := by nlinarith only [ht4, ht5_pos]
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt hlo_pos.le]
    have hdiff : (1 - 5 * t ^ 4 + 4 * t ^ 5) - (1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5) ^ 2 =
        t ^ 5 * (3 / 4 - (25 / 4) * t ^ 3 + (65 / 8) * t ^ 4 - (169 / 64) * t ^ 5) := by ring
    have ht4_pos : 0 < t ^ 4 := by positivity
    have hbr : 0 < 3 / 4 - (25 / 4) * t ^ 3 + (65 / 8) * t ^ 4 - (169 / 64) * t ^ 5 := by
      have h54 : (169 / 64) * t ^ 5 ≤ (17 / 8) * t ^ 4 := by nlinarith only [ht0, ht1, ht4_pos]
      rcases le_or_gt t (1 / 3) with ht_le | ht_gt
      · have h3_le : t ^ 3 ≤ 1 / 27 := by nlinarith only [ht0, ht_le, sq_nonneg t]
        nlinarith only [h54, h3_le, ht4_pos]
      · have hpoly : ((25 / 4) - 6 * t) * t ^ 3 < 3 / 4 := by
          have h3_pos : 0 < t ^ 3 := by positivity
          nlinarith only [ht_gt, ht3, h3_pos]
        nlinarith only [h54, hpoly]
    linarith [mul_pos ht5_pos hbr]
  · rw [Real.sqrt_le_iff]
    refine ⟨hhi_pos, ?_⟩
    have hdiff : (1 - (5 / 2) * t ^ 4 + 2 * t ^ 5) ^ 2 - (1 - 5 * t ^ 4 + 4 * t ^ 5) =
        ((5 / 2) * t ^ 4 - 2 * t ^ 5) ^ 2 := by ring
    linarith [sq_nonneg ((5 / 2) * t ^ 4 - 2 * t ^ 5)]

/-- Lower bound `24 / 25 < tanhFixedPt Λ` whenever `21 / 10 ≤ Λ`. -/
theorem tanhFixedPt_gt_of_21_10 {Λ : ℝ} (hΛ : 21 / 10 ≤ Λ) :
    24 / 25 < tanhFixedPt Λ := by
  have h1 : (1 : ℝ) < 21 / 10 := by norm_num
  suffices h0 : 24 / 25 < tanhFixedPt (21 / 10) from h0.trans_le (tanhFixedPt_mono hΛ)
  rw [lt_tanhFixedPt_iff h1 (by norm_num)]
  have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have h49 : (49 : ℝ) < Real.exp (2 * (21 / 10 * (24 / 25))) := by
    have h4 : (49 : ℝ) < Real.exp 1 ^ 4 := by
      have h3 := pow_le_pow_left₀ (by positivity) hexp1 4
      linarith [show (49 : ℝ) < (8 / 3 : ℝ) ^ 4 by norm_num]
    rw [← Real.exp_nat_mul] at h4
    exact h4.trans (Real.exp_lt_exp.mpr (by norm_num))
  have h_tanh : Real.exp (2 * (21 / 10 * (24 / 25))) =
      (1 + Real.tanh (21 / 10 * (24 / 25))) / (1 - Real.tanh (21 / 10 * (24 / 25))) := by
    rw [Real.one_add_tanh, Real.one_sub_tanh,
      div_div_div_cancel_right₀ (Real.cosh_pos _).ne', ← Real.exp_sub]
    congr 1; ring
  rw [h_tanh, show (49 : ℝ) = (1 + 24 / 25) / (1 - 24 / 25) by norm_num,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 24 / 25)
      (sub_pos.mpr (Real.tanh_lt_one _))] at h49
  linarith

private lemma tanhFixedPt_gt_of_7_4 {Λ : ℝ} (hΛ : 7 / 4 ≤ Λ) :
    23 / 25 < tanhFixedPt Λ := by
  have h1 : (1 : ℝ) < 7 / 4 := by norm_num
  suffices h0 : 23 / 25 < tanhFixedPt (7 / 4) from h0.trans_le (tanhFixedPt_mono hΛ)
  rw [lt_tanhFixedPt_iff h1 (by norm_num)]
  have hexp1 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hexp_rem : (124 / 100 : ℝ) ≤ Real.exp (11 / 50) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 50) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hexp_split : Real.exp (2 * (7 / 4 * (23 / 25))) =
      Real.exp 1 ^ 3 * Real.exp (11 / 50) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have h_gt24 : (24 : ℝ) < Real.exp (2 * (7 / 4 * (23 / 25))) := by
    rw [hexp_split]
    have h3 : (163 / 60 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by positivity) hexp1 3
    nlinarith only [h3, hexp_rem]
  have h_tanh : Real.exp (2 * (7 / 4 * (23 / 25))) =
      (1 + Real.tanh (7 / 4 * (23 / 25))) / (1 - Real.tanh (7 / 4 * (23 / 25))) := by
    rw [Real.one_add_tanh, Real.one_sub_tanh,
      div_div_div_cancel_right₀ (Real.cosh_pos _).ne', ← Real.exp_sub]
    congr 1; ring
  rw [h_tanh, show (24 : ℝ) = (1 + 23 / 25) / (1 - 23 / 25) by norm_num,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 23 / 25)
      (sub_pos.mpr (Real.tanh_lt_one _))] at h_gt24
  linarith

private lemma three_half_mul_lt_cosh_sq {Λ : ℝ} (hΛ : 7 / 4 ≤ Λ) :
    (7 / 2) * Λ < Real.cosh (Λ * tanhFixedPt Λ) ^ 2 := by
  have ha : 23 / 25 < tanhFixedPt Λ := tanhFixedPt_gt_of_7_4 hΛ
  set u := Λ * tanhFixedPt Λ
  have hu : (161 / 100 : ℝ) < u := by dsimp [u]; nlinarith only [hΛ, ha]
  have hΛ_le : Λ ≤ (25 / 23) * u := by dsimp [u]; nlinarith only [hΛ, ha]
  have hexp : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hcosh : (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  set r : ℝ := 161 / 100
  have hv : 0 < u - r := sub_pos.mpr hu
  have h2 : r ^ 2 + 2 * r * (u - r) ≤ u ^ 2 := by nlinarith only [sq_nonneg (u - r)]
  have h3 : r ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu.le 3
  have h4 : r ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu.le 4
  have h5 : r ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu.le 5
  have hlin_cosh : (497 / 100 : ℝ) + (261 / 100) * (u - r) ≤
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 := by
    dsimp [r] at h2 h3 h4 h5 ⊢
    linarith only [h2, h3, h4, h5]
  have hcosh_sq : ((497 / 100 + (261 / 100) * (u - r)) / 2) ^ 2 ≤ Real.cosh u ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_right hlin_cosh zero_le_two).trans hcosh) 2
  have hpoly : (7 / 2) * ((25 / 23) * u) < ((497 / 100 + (261 / 100) * (u - r)) / 2) ^ 2 := by
    have hdiff : ((497 / 100 + (261 / 100) * (u - r)) / 2) ^ 2 - (7 / 2) * ((25 / 23) * u) =
        2009 / 40000 + (1233491 / 460000) * (u - r) + (68121 / 40000) * (u - r) ^ 2 := by
      dsimp [r]; ring
    have hpos : 0 < (2009 / 40000 : ℝ) + (1233491 / 460000) * (u - r) +
        (68121 / 40000) * (u - r) ^ 2 := by positivity
    linarith only [hdiff, hpos]
  nlinarith only [hΛ_le, hcosh_sq, hpoly]

private lemma artanh_le_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.artanh x ≤ x / (1 - x) := by
  rw [Real.artanh]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith) h1x
  rw [Real.log_sqrt hpos.le]
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hsub : (1 + x) / (1 - x) - 1 = 2 * (x / (1 - x)) := by field_simp [h1x.ne']; ring
  linarith

/-! ### 3. First-Iterate Parameter and Residue Bounds -/

private lemma qOnePlus_bounds {B t : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    24 / 25 < cZeroPlus B ∧ cZeroPlus B < 1 ∧
    qZeroPlus t + (19 / 10) * t ^ 4 ≤ qOnePlus B t ∧
    qOnePlus B t ≤ 1 + (9 / 10) * t ^ 3 := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hc0_lo : 24 / 25 < cZeroPlus B := by
    rw [cZeroPlus_def]; refine tanhFixedPt_gt_of_ge_Lmin ?_
    have hsq2 : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
    nlinarith only [hB, hsq2]
  have hc0_hi : cZeroPlus B < 1 := tanhFixedPt_lt_one _
  set w := Real.sqrt t
  have hw0 : 0 < w := Real.sqrt_pos.mpr ht0
  have hw_sq : w ^ 2 = t := Real.sq_sqrt ht0.le
  have hw_lt : w < 3 / 4 := by nlinarith only [hw_sq, ht1]
  have ht2 : t ^ 2 < 1 / 4 := by nlinarith only [ht0, ht1]
  have ht3 : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, ht2]
  have ht4 : t ^ 4 < 1 / 16 := by nlinarith only [ht0, ht1, ht3]
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht4_pos : 0 < t ^ 4 := by positivity
  have ht5_pos : 0 < t ^ 5 := by positivity
  obtain ⟨hD_lo, hD_hi⟩ := sqrt_one_sub_five_t4_bounds ht
  set D := Real.sqrt (1 - 5 * t ^ 4 + 4 * t ^ 5)
  have hD_pos : 0 < D := lt_trans (by nlinarith only [ht4, ht5_pos]) hD_lo
  have hden_pos : 0 < (1 - (2 / 5) * t ^ 3) * D := mul_pos (by linarith) hD_pos
  have hq1_eq : qOnePlus B t =
      (1 + (4 / 5) * cZeroPlus B * t ^ 4 * w - (1 - (4 / 5) * t ^ 3) * cZeroPlus B ^ 2 * t ^ 3) /
        ((1 - (2 / 5) * t ^ 3) * D) := by
    rw [qOnePlus_def, qPlusExact_inv_eq ht0, epsZeroPlus_def]
    have h1 : 1 + (1 - (4 / 5) * t ^ 3) = 2 * (1 - (2 / 5) * t ^ 3) := by ring
    have h2 : 1 - (1 - (4 / 5) * t ^ 3) = (4 / 5) * t ^ 3 := by ring
    have heq2 : 2 / (1 + (1 - (4 / 5) * t ^ 3)) = 1 / (1 - (2 / 5) * t ^ 3) := by
      rw [h1]; field_simp [show (1 - (2 / 5) * t ^ 3 : ℝ) ≠ 0 by linarith]
    rw [heq2, h2, one_div_mul_eq_div, div_div, mul_comm (1 - (2 / 5) * t ^ 3) _]
    congr 1; ring
  have hnum_anti : ∀ C₁ C₂ : ℝ, 24 / 25 ≤ C₁ → C₁ ≤ C₂ →
      1 + (4 / 5) * C₂ * t ^ 4 * w - (1 - (4 / 5) * t ^ 3) * C₂ ^ 2 * t ^ 3 ≤
      1 + (4 / 5) * C₁ * t ^ 4 * w - (1 - (4 / 5) * t ^ 3) * C₁ ^ 2 * t ^ 3 := by
    intro C₁ C₂ hC₁ hC
    have hd : (1 + (4 / 5) * C₁ * t ^ 4 * w - (1 - (4 / 5) * t ^ 3) * C₁ ^ 2 * t ^ 3) -
        (1 + (4 / 5) * C₂ * t ^ 4 * w - (1 - (4 / 5) * t ^ 3) * C₂ ^ 2 * t ^ 3) =
        (C₂ - C₁) * t ^ 3 * ((1 - (4 / 5) * t ^ 3) * (C₁ + C₂) - (4 / 5) * t * w) := by ring
    have hbr : 0 ≤ (1 - (4 / 5) * t ^ 3) * (C₁ + C₂) - (4 / 5) * t * w := by
      nlinarith only [ht0, ht1, ht3, hw0, hw_lt, hC₁, hC]
    have h0 : 0 ≤ (C₂ - C₁) * t ^ 3 *
        ((1 - (4 / 5) * t ^ 3) * (C₁ + C₂) - (4 / 5) * t * w) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hC) ht3_pos.le) hbr
    linarith
  have hq1_lo : qZeroPlus t + (19 / 10) * t ^ 4 ≤ qOnePlus B t := by
    rw [hq1_eq, qZeroPlus_def, le_div_iff₀ hden_pos]
    have hnum_ge := hnum_anti (cZeroPlus B) 1 hc0_lo.le hc0_hi.le
    have hden_le : (1 - (2 / 5) * t ^ 3) * D ≤
        (1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + 2 * t ^ 5) :=
      mul_le_mul_of_nonneg_left hD_hi (by linarith)
    have hmul : (1 - (3 / 5) * t ^ 3 + (19 / 10) * t ^ 4) * ((1 - (2 / 5) * t ^ 3) * D) ≤
        (1 - (3 / 5) * t ^ 3 + (19 / 10) * t ^ 4) *
          ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + 2 * t ^ 5)) :=
      mul_le_mul_of_nonneg_left hden_le (by linarith)
    have ht6_pos : 0 < t ^ 6 := by positivity
    have hpoly : (1 - (3 / 5) * t ^ 3 + (19 / 10) * t ^ 4) *
        ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + 2 * t ^ 5)) ≤
        1 + (4 / 5) * 1 * t ^ 4 * w - (1 - (4 / 5) * t ^ 3) * 1 ^ 2 * t ^ 3 := by
      have hid : (1 + (4 / 5) * 1 * t ^ 4 * w - (1 - (4 / 5) * t ^ 3) * 1 ^ 2 * t ^ 3) -
          (1 - (3 / 5) * t ^ 3 + (19 / 10) * t ^ 4) *
            ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + 2 * t ^ 5)) =
          (4 / 5) * (t ^ 4 * w) + t ^ 4 * ((3 / 5) - 2 * t + (14 / 25) * t ^ 2 -
            (87 / 50) * t ^ 3 + (27 / 4) * t ^ 4 - (19 / 5) * t ^ 5 + (3 / 5) * t ^ 6 -
            (119 / 50) * t ^ 7 + (38 / 25) * t ^ 8) := by ring
      have htw : (7 / 5 : ℝ) * t ≤ w := by nlinarith only [ht0, ht1, hw0, hw_sq]
      have hterm1 : (28 / 25) * t ^ 5 ≤ (4 / 5) * (t ^ 4 * w) := by nlinarith only [htw, ht4_pos]
      have hrest : 0 ≤ (3 / 5) - (22 / 25) * t + (14 / 25) * t ^ 2 -
          (87 / 50) * t ^ 3 + (27 / 4) * t ^ 4 - (19 / 5) * t ^ 5 + (3 / 5) * t ^ 6 -
          (119 / 50) * t ^ 7 + (38 / 25) * t ^ 8 := by
        have ht8_nn : 0 ≤ (38 / 25) * t ^ 8 := by positivity
        have ht6_pos : 0 < t ^ 6 := by positivity
        have ht7 : (119 / 50) * t ^ 7 ≤ (119 / 100) * t ^ 6 := by nlinarith only [ht0, ht1, ht6_pos]
        have ht6_4 : (59 / 100) * t ^ 6 ≤ (59 / 400) * t ^ 4 := by
          have : t ^ 6 ≤ (1 / 4) * t ^ 4 := by nlinarith only [ht2, ht4_pos]
          linarith only [this]
        have ht5_4 : (19 / 5) * t ^ 5 ≤ (19 / 10) * t ^ 4 := by nlinarith only [ht0, ht1, ht4_pos]
        have h_hi_deg : 0 ≤ (27 / 4) * t ^ 4 - (19 / 5) * t ^ 5 + (3 / 5) * t ^ 6 -
            (119 / 50) * t ^ 7 + (38 / 25) * t ^ 8 - (1881 / 400) * t ^ 4 := by
          linarith only [ht8_nn, ht7, ht6_4, ht5_4]
        have h_lo_deg : 0 ≤ (3 / 5) - (22 / 25) * t + (14 / 25) * t ^ 2 -
            (87 / 50) * t ^ 3 + (1881 / 400) * t ^ 4 := by
          have h3_le : t ^ 3 ≤ (1 / 2) * t ^ 2 := by nlinarith only [ht0, ht1, sq_nonneg t]
          nlinarith only [ht0, ht1, ht2, h3_le, ht4_pos]
        linarith only [h_hi_deg, h_lo_deg]
      have : 0 ≤ t ^ 4 * ((3 / 5) - (22 / 25) * t + (14 / 25) * t ^ 2 -
          (87 / 50) * t ^ 3 + (27 / 4) * t ^ 4 - (19 / 5) * t ^ 5 + (3 / 5) * t ^ 6 -
          (119 / 50) * t ^ 7 + (38 / 25) * t ^ 8) := mul_nonneg ht4_pos.le hrest
      linarith
    linarith
  have hq1_hi : qOnePlus B t ≤ 1 + (9 / 10) * t ^ 3 := by
    rw [hq1_eq, div_le_iff₀ hden_pos]
    have hnum_le := hnum_anti (24 / 25) (cZeroPlus B) le_rfl hc0_lo.le
    have hden_ge : (1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5) ≤
        (1 - (2 / 5) * t ^ 3) * D :=
      mul_le_mul_of_nonneg_left hD_lo.le (by linarith)
    have hmul : (1 + (9 / 10) * t ^ 3) *
        ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5)) ≤
        (1 + (9 / 10) * t ^ 3) * ((1 - (2 / 5) * t ^ 3) * D) :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hpoly : 1 + (4 / 5) * (24 / 25 : ℝ) * t ^ 4 * w -
        (1 - (4 / 5) * t ^ 3) * (24 / 25 : ℝ) ^ 2 * t ^ 3 ≤
        (1 + (9 / 10) * t ^ 3) *
          ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5)) := by
      have hid : (1 + (9 / 10) * t ^ 3) *
          ((1 - (2 / 5) * t ^ 3) * (1 - (5 / 2) * t ^ 4 + (13 / 8) * t ^ 5)) -
          (1 + (4 / 5) * (24 / 25 : ℝ) * t ^ 4 * w -
            (1 - (4 / 5) * t ^ 3) * (24 / 25 : ℝ) ^ 2 * t ^ 3) =
          t ^ 3 * ((1777 / 1250) - (96 / 125) * (t * w) - (5 / 2) * t + (13 / 8) * t ^ 2 -
            (3429 / 3125) * t ^ 3 - (5 / 4) * t ^ 4 + (13 / 16) * t ^ 5 +
            (9 / 10) * t ^ 7 - (117 / 200) * t ^ 8) := by ring
      have htw_le : t * w ≤ 3 / 8 := by nlinarith only [ht0, ht1, hw0, hw_lt]
      have hbr : 0 ≤ (1777 / 1250) - (96 / 125) * (t * w) - (5 / 2) * t + (13 / 8) * t ^ 2 -
          (3429 / 3125) * t ^ 3 - (5 / 4) * t ^ 4 + (13 / 16) * t ^ 5 +
          (9 / 10) * t ^ 7 - (117 / 200) * t ^ 8 := by
        have ht7_pos : 0 < t ^ 7 := by positivity
        have ht8 : (117 / 200) * t ^ 8 ≤ (9 / 10) * t ^ 7 := by nlinarith only [ht0, ht1, ht7_pos]
        have hlin : (5 / 2) * t ≤ 1 + (13 / 8) * t ^ 2 := by
          nlinarith only [sq_nonneg (t - 1 / 2), ht0, ht1]
        nlinarith only [htw_le, ht8, hlin, ht3, ht4, ht3_pos, ht4_pos, ht5_pos, ht7_pos]
      linarith [mul_nonneg ht3_pos.le hbr]
    linarith
  exact ⟨hc0_lo, hc0_hi, hq1_lo, hq1_hi⟩

private lemma c_genTransUpper_bounds {B t q : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2))
    (hq_lo : qZeroPlus t ≤ q) (hq_hi : q ≤ 1 + (9 / 10) * t ^ 3) :
    let C := genTransUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2)) ((3 / 2) * Real.sqrt 2 * (B / q))
      (epsPlus B t) 1
    736 / 865 < C ∧
      tanhFixedPt ((3 / 2) * Real.sqrt 2 * (B / q) / epsPlus B t) / epsPlus B t < C ∧
      C < (epsPlus B t)⁻¹ := by
  intro C
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  obtain ⟨hc0_lo, hc0_hi, _, _⟩ := qOnePlus_bounds hB ht
  have hep_mem := epsPartialPlus_mem_Ioo ⟨ht0, by linarith⟩ ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_gt1 : 1 < epsPlus B t := by rw [epsPlus_def]; linarith [hep_mem.1]
  have hep_ub : epsPlus B t < 1 + (13 / 20) * t ^ 3 := by rw [epsPlus_def]; linarith [hep_mem.2]
  have hep_173 : epsPlus B t < 173 / 160 := by linarith
  have hq0_lo : 37 / 40 < qZeroPlus t := by rw [qZeroPlus_def]; linarith
  have hq_ub : q < 89 / 80 := by linarith
  have hq_pos : 0 < q := by linarith
  have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hZ_gt : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hBq : 80 / 89 < B / q := by rw [lt_div_iff₀ hq_pos]; nlinarith only [hB, hq_ub, hq_pos]
  have hL : 7 / 4 < (3 / 2) * Real.sqrt 2 * (B / q) / epsPlus B t := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith only [hBq, hsqrt2, hep_gt1, hep_173]
  have hb := genTransUpper_bounds_of_one_lt_alpha (L := (3 / 2) * Real.sqrt 2 * (B / q))
    hZ_gt hep_gt1 (by linarith)
  have hfp := tanhFixedPt_gt_of_7_4 hL.le
  have hlo : 736 / 865 <
      tanhFixedPt ((3 / 2) * Real.sqrt 2 * (B / q) / epsPlus B t) / epsPlus B t := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith only [hfp, hep_gt1, hep_173]
  exact ⟨hlo.trans hb.2.1, hb.2.1, hb.2.2⟩

private lemma tanhFixedPt_mvt_rel {x y : ℝ} (hx : 7 / 4 ≤ x) (hxy : x < y) :
    tanhFixedPt y - tanhFixedPt x ≤ (1 / 2) * ((y - x) / x) := by
  set a := tanhFixedPt x; set b := tanhFixedPt y
  have ha_mem := tanhFixedPt_mem_Ioo (by linarith : 1 < x)
  have hb_mem := tanhFixedPt_mem_Ioo (by linarith : 1 < y)
  have harg_lt : x * a < y * b :=
    calc x * a < x * b :=
        mul_lt_mul_of_pos_left
          (tanhFixedPt_strictMono (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) hxy)
          (by linarith)
      _ < y * b := mul_lt_mul_of_pos_right hxy hb_mem.1
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope Real.tanh (1 / Real.cosh · ^ 2)
    harg_lt Real.continuous_tanh.continuousOn fun z _ ↦ Real.hasDerivAt_tanh z
  have hcosh_gt : (7 / 2) * x < Real.cosh ξ ^ 2 := by
    have h1 := three_half_mul_lt_cosh_sq hx
    have hxa_pos : 0 < x * a := mul_pos (by linarith) ha_mem.1
    have hξ_pos : 0 < ξ := hxa_pos.trans hξ.1
    have habs : |x * a| ≤ |ξ| := by
      rw [abs_of_pos hxa_pos, abs_of_pos hξ_pos]; exact hξ.1.le
    have hsq : Real.cosh (x * a) ^ 2 ≤ Real.cosh ξ ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_cosh.mpr habs) 2
    linarith only [h1, hsq]
  have hba_eq : (b - a) / (y * b - x * a) =
      (Real.tanh (y * b) - Real.tanh (x * a)) / (y * b - x * a) := by
    dsimp [b, a]; rw [tanhFixedPt_eq_tanh y, tanhFixedPt_eq_tanh x]
  have hslope_eq : (b - a) / (y * b - x * a) = 1 / Real.cosh ξ ^ 2 := hba_eq.trans hξd.symm
  have hslope : (b - a) / (y * b - x * a) ≤ 1 / ((7 / 2) * x) :=
    hslope_eq ▸ one_div_le_one_div_of_le (by positivity) hcosh_gt.le
  have hba_le : b - a ≤ (1 / ((7 / 2) * x)) * (y * b - x * a) := by
    rwa [div_le_iff₀ (sub_pos.mpr harg_lt)] at hslope
  have hsplit : y * b - x * a = (y - x) * b + x * (b - a) := by ring
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (tanhFixedPt_mono hxy.le)
  have h1 : (1 / ((7 / 2) * x)) * ((y - x) * b) ≤ (1 / ((7 / 2) * x)) * (y - x) := by
    have : (y - x) * b ≤ y - x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb_mem.2.le (by linarith)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : (1 / ((7 / 2) * x)) * (x * (b - a)) = (2 / 7) * (b - a) := by
    field_simp [show x ≠ 0 by linarith]
  rw [hsplit, mul_add, h2] at hba_le
  have h3 : (1 / ((7 / 2) * x)) * (y - x) = (2 / 7) * ((y - x) / x) := by ring
  have hdiv_nn : 0 ≤ (y - x) / x := div_nonneg (by linarith) (by linarith)
  change b - a ≤ (1 / 2) * ((y - x) / x)
  linarith only [hba_le, h1, h3, hdiv_nn]

private lemma cZeroPlus_upper_diff_bounds {B t q : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2))
    (hq_lo : qZeroPlus t ≤ q) (hq_hi : q ≤ 1 + (9 / 10) * t ^ 3) :
    let C := genTransUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2)) ((3 / 2) * Real.sqrt 2 * (B / q))
      (epsPlus B t) 1
    cZeroPlus B - C ≤ (3 / 2) * t ^ 3 ∧ (C - cZeroPlus B) * t⁻¹ ≤ 31 / 100 := by
  intro C
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  obtain ⟨hc0_lo, hc0_hi, _, _⟩ := qOnePlus_bounds hB ht
  have hep_mem := epsPartialPlus_mem_Ioo ⟨ht0, by linarith only [ht1]⟩ ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_gt1 : 1 < epsPlus B t := by rw [epsPlus_def]; linarith only [hep_mem.1, ht3_pos]
  have hep_ub : epsPlus B t < 1 + (13 / 20) * t ^ 3 := by
    rw [epsPlus_def]; linarith only [hep_mem.2]
  have hep_173 : epsPlus B t < 173 / 160 := by linarith only [hep_ub, ht3_lt]
  have hq0_lo : 37 / 40 < qZeroPlus t := by rw [qZeroPlus_def]; linarith only [ht3_lt]
  have hq_ub : q < 89 / 80 := by linarith only [hq_hi, ht3_lt]
  have hq_pos : 0 < q := by linarith only [hq0_lo, hq_lo]
  have hep_pos : 0 < epsPlus B t := by linarith only [hep_gt1]
  have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  set Λ₀ := (3 / 2) * Real.sqrt 2 * B
  set Λ₁ := (3 / 2) * Real.sqrt 2 * (B / q) / epsPlus B t
  have hΛ₀_gt : 2 < Λ₀ := by dsimp [Λ₀]; nlinarith only [hB, hsqrt2]
  have hΛ₁_74 : 7 / 4 < Λ₁ := by
    dsimp [Λ₁]; rw [lt_div_iff₀ hep_pos]
    have hBq : 80 / 89 < B / q := by rw [lt_div_iff₀ hq_pos]; nlinarith only [hB, hq_ub, hq_pos]
    nlinarith only [hBq, hsqrt2, hep_gt1, hep_173]
  have hΛ₁_gt : 1 < Λ₁ := by linarith only [hΛ₁_74]
  have hZ_gt : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow (by linarith only [hT]) (by norm_num)
  set ζ := genTransZetaUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2)) (epsPlus B t) 1
  have hζ_gt : 1 < ζ := (genTransUpper_bounds_of_one_lt_alpha hZ_gt hep_gt1 (by linarith)).1
  set u := transSolUpper ζ Λ₁
  have hu_mem := transSolUpper_mem_Ioo hΛ₁_gt hζ_gt
  have hu_pos : 0 < u := lt_trans (tanhFixedPt_mem_Ioo hΛ₁_gt).1 hu_mem.1
  have hu1 : u < 1 := hu_mem.2
  have hC_eq : C = 2 * 1 * u / (1 + epsPlus B t - (1 - epsPlus B t) * u) := by
    dsimp [C, u, ζ, Λ₁]; rw [genTransUpper_def, genTransC_def, one_div_mul_eq_div]
  have hden_pos : 0 < 1 + epsPlus B t - (1 - epsPlus B t) * u := by
    nlinarith only [hep_gt1, hu_pos, hu1]
  have hden_le : 1 + epsPlus B t - (1 - epsPlus B t) * u ≤ 2 * epsPlus B t := by
    nlinarith only [hep_gt1, hu1]
  have hC_ge : u / epsPlus B t ≤ C := by
    rw [hC_eq, div_le_div_iff₀ hep_pos hden_pos]; nlinarith only [hden_le, hu_pos]
  have hC_le_u : C ≤ u := by
    rw [hC_eq, div_le_iff₀ hden_pos]
    have hsub_nn : 0 ≤ u * (epsPlus B t - 1) * (1 + u) :=
      mul_nonneg (mul_nonneg hu_pos.le (by linarith only [hep_gt1])) (by linarith only [hu_pos])
    linarith only [hsub_nn]
  have hqe_lo : 1 - (23 / 100) * t ^ 3 ≤ q * epsPlus B t := by
    have hq_ge : 1 - (3 / 5) * t ^ 3 ≤ q := by rw [qZeroPlus_def] at hq_lo; exact hq_lo
    have hep_ge : 1 + (2 / 5) * t ^ 3 ≤ epsPlus B t := by
      rw [epsPlus_def]; linarith only [hep_mem.1]
    have hprod : (1 - (3 / 5) * t ^ 3) * (1 + (2 / 5) * t ^ 3) ≤ q * epsPlus B t :=
      mul_le_mul hq_ge hep_ge (by positivity) (by linarith only [hq0_lo, hq_lo])
    have ht6_le : t ^ 6 ≤ (1 / 8) * t ^ 3 := by
      nlinarith only [show t ^ 6 = t ^ 3 * t ^ 3 by ring, ht3_pos, ht3_lt]
    have : (1 - (3 / 5) * t ^ 3) * (1 + (2 / 5) * t ^ 3) =
        1 - (1 / 5) * t ^ 3 - (6 / 25) * t ^ 6 := by ring
    linarith only [hprod, this, ht6_le]
  have hqe_hi : q * epsPlus B t ≤ 1 + (17 / 10) * t ^ 3 := by
    have hprod : q * epsPlus B t ≤ (1 + (9 / 10) * t ^ 3) * (1 + (13 / 20) * t ^ 3) :=
      mul_le_mul hq_hi hep_ub.le hep_pos.le (by positivity)
    have ht6_pos : 0 < t ^ 6 := by positivity
    have : (1 + (9 / 10) * t ^ 3) * (1 + (13 / 20) * t ^ 3) =
        1 + (31 / 20) * t ^ 3 + (117 / 200) * t ^ 6 := by ring
    nlinarith only [hprod, this, ht3_pos, ht3_lt, ht6_pos]
  refine ⟨?_, ?_⟩
  · have hfp : tanhFixedPt Λ₀ - tanhFixedPt Λ₁ ≤ (17 / 20) * t ^ 3 := by
      rcases le_or_gt Λ₀ Λ₁ with hle | hlt
      · linarith only [tanhFixedPt_mono hle, ht3_pos]
      · have hdiff_le := tanhFixedPt_mvt_rel hΛ₁_74.le hlt
        have hΛ_rel : (Λ₀ - Λ₁) / Λ₁ ≤ (17 / 10) * t ^ 3 := by
          have h1 : Λ₀ = Λ₁ * (q * epsPlus B t) := by
            dsimp [Λ₀, Λ₁]; field_simp [hq_pos.ne', hep_pos.ne']
          rw [h1, show (Λ₁ * (q * epsPlus B t) - Λ₁) / Λ₁ = q * epsPlus B t - 1 by
            field_simp [show Λ₁ ≠ 0 by linarith only [hΛ₁_gt]]]
          linarith only [hqe_hi]
        linarith only [hdiff_le, hΛ_rel]
    have hu_ge : tanhFixedPt Λ₁ ≤ u := hu_mem.1.le
    have hC_ep : u ≤ C * epsPlus B t := (div_le_iff₀ hep_pos).mp hC_ge
    have hu_sub_C : u - C ≤ (13 / 20) * t ^ 3 := by
      have h1 : (u - C) * epsPlus B t ≤ u * (epsPlus B t - 1) := by nlinarith only [hC_ep]
      have h2 : u * (epsPlus B t - 1) ≤ (13 / 20) * t ^ 3 * epsPlus B t := by
        nlinarith only [hu1, hep_gt1, hep_ub, ht3_pos]
      exact le_of_mul_le_mul_right (h1.trans h2) hep_pos
    rw [cZeroPlus_def] at *
    change tanhFixedPt Λ₀ - C ≤ (3 / 2) * t ^ 3
    linarith only [hfp, hu_ge, hu_sub_C]
  · have hfp_up : tanhFixedPt Λ₁ - tanhFixedPt Λ₀ ≤ (1 / 8) * t ^ 3 := by
      rcases le_or_gt Λ₁ Λ₀ with hle | hlt
      · linarith only [tanhFixedPt_mono hle, ht3_pos]
      · have hdiff_le := tanhFixedPt_mvt_rel (by linarith only [hΛ₀_gt] : 7 / 4 ≤ Λ₀) hlt
        have hΛ_rel : (Λ₁ - Λ₀) / Λ₀ ≤ (1 / 4) * t ^ 3 := by
          have h1 : Λ₁ = Λ₀ / (q * epsPlus B t) := by dsimp [Λ₁, Λ₀]; ring
          have hqe_pos : 0 < q * epsPlus B t := by linarith only [hqe_lo, ht3_lt]
          rw [h1, show (Λ₀ / (q * epsPlus B t) - Λ₀) / Λ₀ =
            (1 - q * epsPlus B t) / (q * epsPlus B t) by
              field_simp [show Λ₀ ≠ 0 by linarith only [hΛ₀_gt]]]
          rw [div_le_iff₀ hqe_pos]; nlinarith only [hqe_lo, ht3_pos, ht3_lt]
        linarith only [hdiff_le, hΛ_rel]
    have hu_sub : u - tanhFixedPt Λ₁ ≤ (48 / 175) * t := by
      set a₁ := tanhFixedPt Λ₁
      have ha₁ := tanhFixedPt_mem_Ioo hΛ₁_gt
      have hinv_Ioo : ζ⁻¹ ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [inv_pos.mpr (zero_lt_one.trans hζ_gt)], inv_lt_one_of_one_lt₀ hζ_gt⟩
      set δ₁ := 1 - Λ₁ / Real.cosh (Λ₁ * a₁) ^ 2
      have hcosh_gt := three_half_mul_lt_cosh_sq hΛ₁_74.le
      have hcosh_pos : 0 < Real.cosh (Λ₁ * a₁) ^ 2 := by positivity
      have hδ₁_pos : 0 < δ₁ := by
        dsimp [δ₁]; rw [sub_pos, div_lt_one hcosh_pos]; linarith only [hcosh_gt, hΛ₁_gt]
      set γ₁ := Real.artanh ζ⁻¹ / δ₁
      have hγ₁_pos : 0 < γ₁ := div_pos (Real.artanh_pos ⟨inv_pos.mpr (zero_lt_one.trans hζ_gt),
        hinv_Ioo.2⟩) hδ₁_pos
      obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope Real.tanh (1 / Real.cosh · ^ 2)
        (lt_add_of_pos_right (Λ₁ * a₁) hγ₁_pos)
        Real.continuous_tanh.continuousOn fun z _ ↦ Real.hasDerivAt_tanh z
      have hcosh_ξ : Real.cosh (Λ₁ * a₁) ^ 2 ≤ Real.cosh ξ ^ 2 := by
        have hpos : 0 < Λ₁ * a₁ := mul_pos (by linarith only [hΛ₁_gt]) ha₁.1
        have hξ_pos : 0 < ξ := hpos.trans hξ.1
        have habs : |Λ₁ * a₁| ≤ |ξ| := by
          rw [abs_of_pos hpos, abs_of_pos hξ_pos]; exact hξ.1.le
        exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_cosh.mpr habs) 2
      have hu_sub_le : u - a₁ ≤ Real.artanh ζ⁻¹ / (Real.cosh (Λ₁ * a₁) ^ 2 - Λ₁) := by
        have h1 : u - a₁ = Real.tanh (Λ₁ * a₁ + γ₁) - Real.tanh (Λ₁ * a₁) := by
          dsimp [u, γ₁, δ₁, a₁]; rw [transSolUpper_def, tanhFixedPt_eq_tanh]
        have hsub : (Λ₁ * a₁ + γ₁) - Λ₁ * a₁ = γ₁ := by ring
        rw [hsub, eq_comm, div_eq_iff hγ₁_pos.ne', one_div_mul_eq_div] at hξd
        have h2 : u - a₁ ≤ γ₁ / Real.cosh (Λ₁ * a₁) ^ 2 := by
          rw [h1, hξd]
          exact div_le_div_of_nonneg_left hγ₁_pos.le hcosh_pos hcosh_ξ
        have h3 : γ₁ / Real.cosh (Λ₁ * a₁) ^ 2 =
            Real.artanh ζ⁻¹ / (Real.cosh (Λ₁ * a₁) ^ 2 - Λ₁) := by
          dsimp [γ₁, δ₁]
          field_simp [hcosh_pos.ne', show Real.cosh (Λ₁ * a₁) ^ 2 - Λ₁ ≠ 0 by
            linarith only [hcosh_gt, hΛ₁_gt]]
        exact h2.trans_eq h3
      have hart_le : Real.artanh ζ⁻¹ ≤ 1 / (ζ - 1) := by
        have h1 := artanh_le_div_one_sub (inv_nonneg.mpr (zero_lt_one.trans hζ_gt).le) hinv_Ioo.2
        have h2 : ζ⁻¹ / (1 - ζ⁻¹) = 1 / (ζ - 1) := by
          field_simp [(zero_lt_one.trans hζ_gt).ne', show ζ - 1 ≠ 0 by linarith only [hζ_gt]]
        linarith only [h1, h2]
      have hζ_sub : t⁻¹ ^ ((3 : ℝ) / 2) - 1 ≤ ζ - 1 := by
        dsimp [ζ]; rw [genTransZetaUpper_def]
        have hden : 0 < 1 + (1 - epsPlus B t) * 1 / (2 * epsPlus B t) := by
          rw [show 1 + (1 - epsPlus B t) * 1 / (2 * epsPlus B t) =
            (epsPlus B t + 1) / (2 * epsPlus B t) by field_simp [hep_pos.ne']; ring]
          positivity
        rw [div_sub_one hden.ne', le_div_iff₀ hden]
        have hsub : (t⁻¹ ^ ((3 : ℝ) / 2) + (1 - epsPlus B t) * 1 / (2 * epsPlus B t)) -
            (1 + (1 - epsPlus B t) * 1 / (2 * epsPlus B t)) = t⁻¹ ^ ((3 : ℝ) / 2) - 1 := by ring
        rw [hsub]
        have hden_le1 : 1 + (1 - epsPlus B t) * 1 / (2 * epsPlus B t) ≤ 1 := by
          have : (1 - epsPlus B t) * 1 / (2 * epsPlus B t) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith only [hep_gt1]) (by positivity)
          linarith only [this]
        exact mul_le_of_le_one_right (by linarith only [hZ_gt]) hden_le1
      have hT_rpow : t⁻¹ ≤ (6 / 5) * (t⁻¹ ^ ((3 : ℝ) / 2) - 1) := by
        set r := Real.sqrt t⁻¹
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
        have hr_sq : r ^ 2 = t⁻¹ := Real.sq_sqrt (by positivity)
        have hr_gt : 1414 / 1000 < r := by
          rw [Real.lt_sqrt (by positivity)]; norm_num; linarith only [hT]
        have hr3 : t⁻¹ ^ ((3 : ℝ) / 2) = r ^ 3 := by
          dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hr3, ← hr_sq]; nlinarith only [hr_pos, hr_gt]
      have h1_zeta : 1 / (ζ - 1) ≤ (6 / 5) * t := by
        rw [div_le_iff₀ (by linarith only [hζ_gt])]
        have h1t : (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht0.ne').symm
        have hprod : t⁻¹ * t ≤ ((6 / 5) * (ζ - 1)) * t :=
          mul_le_mul_of_nonneg_right (by linarith only [hT_rpow, hζ_sub]) ht0.le
        linarith only [h1t, hprod]
      have hden_lb : (35 / 8 : ℝ) ≤ Real.cosh (Λ₁ * a₁) ^ 2 - Λ₁ := by
        linarith only [hcosh_gt, hΛ₁_74]
      calc u - a₁ ≤ Real.artanh ζ⁻¹ / (Real.cosh (Λ₁ * a₁) ^ 2 - Λ₁) := hu_sub_le
        _ ≤ ((6 / 5) * t) / (35 / 8) :=
            div_le_div₀ (by positivity) (hart_le.trans h1_zeta) (by norm_num) hden_lb
        _ = (48 / 175) * t := by ring
    have htot : C - cZeroPlus B ≤ (48 / 175) * t + (1 / 8) * t ^ 3 := by
      rw [cZeroPlus_def]; linarith only [hC_le_u, hu_sub, hfp_up]
    have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
    have ht3_t : t ^ 3 * t⁻¹ = t ^ 2 := by field_simp [ht0.ne']
    have ht2_lt : t ^ 2 < 1 / 4 := by nlinarith only [ht0, ht1]
    have hmul := mul_le_mul_of_nonneg_right htot (inv_nonneg.mpr ht0.le)
    rw [add_mul, mul_assoc, htt, mul_assoc, ht3_t] at hmul
    linarith only [hmul, ht2_lt]

private lemma residueFunc_qOnePlus_bounds {B t : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    let R1 := residueFunc t⁻¹ (qOnePlus B t) (cOnePlus B t) (epsPlus B t)
    let R10 := residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t)
    R1 < -6 ∧ -(7 / 2) ≤ R10 := by
  intro R1 R10
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have ht4_pos : 0 < t ^ 4 := by positivity
  obtain ⟨hc0_lo, hc0_hi, hq1_lo, hq1_hi⟩ := qOnePlus_bounds hB ht
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, by linarith only [ht1]⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_gt1 : 1 < epsPlus B t := by rw [epsPlus_def]; linarith only [hep_mem.1, ht3_pos]
  have hep_ub : epsPlus B t < 1 + (13 / 20) * t ^ 3 := by
    rw [epsPlus_def]; linarith only [hep_mem.2]
  have hep_173 : epsPlus B t < 173 / 160 := by linarith only [hep_ub, ht3_lt]
  have hR0 : residueFunc t⁻¹ (qZeroPlus t) (cZeroPlus B) (epsPlus B t) = 0 := by
    simpa [qZeroPlus_def, epsPlus_def] using
      residueFunc_epsPartialPlus ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  have hq0_lo : 37 / 40 < qZeroPlus t := by rw [qZeroPlus_def]; linarith only [ht3_lt]
  have hq0_lt_q1 : qZeroPlus t < qOnePlus B t := by linarith only [hq1_lo, ht4_pos]
  obtain ⟨hc1_lo, _, hc1_hi⟩ := c_genTransUpper_bounds hB ht hq0_lt_q1.le hq1_hi
  have hc1_pos : 0 < cOnePlus B t := lt_trans (by norm_num) hc1_lo
  have hc1_lt1 : cOnePlus B t < 1 := lt_trans hc1_hi ((inv_lt_one₀ (by linarith)).mpr hep_gt1)
  obtain ⟨hc0_sub_c1, hc1_T⟩ := cZeroPlus_upper_diff_bounds hB ht hq0_lt_q1.le hq1_hi
  rw [← cOnePlus_def] at hc0_sub_c1 hc1_T
  have hquad_pos : 0 < 4 * epsPlus B t - 1 - epsPlus B t ^ 2 := by
    nlinarith only [hep_gt1, hep_173]
  have hquad_lt : 4 * epsPlus B t - 1 - epsPlus B t ^ 2 < 11 / 5 := by
    nlinarith only [hep_gt1, hep_173]
  have hp52_le : (t⁻¹) ^ ((5 : ℝ) / 2) ≤ (t⁻¹) ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) (by norm_num)
  have hp52_pos : 0 < (t⁻¹) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have ht3_t3 : t ^ 3 * (t⁻¹) ^ 3 = 1 := by field_simp [ht0.ne']
  have hpm12 : (t⁻¹) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hT]) (by norm_num)
  have hpm12_nn : 0 ≤ (t⁻¹) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hpm2 : (t⁻¹) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hT]) (by norm_num)
  have hpm2_nn : 0 ≤ (t⁻¹) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hdiff_eq : R10 =
      7 * (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) * (t⁻¹) ^ ((5 : ℝ) / 2) +
        -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
          (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ +
        -epsPlus B t * (1 - epsPlus B t) *
          (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) * (t⁻¹) ^ (-(1 : ℝ) / 2) +
        -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) * (t⁻¹) ^ (-2 : ℝ) := by
    rw [← sub_zero R10, ← hR0]; dsimp [R10]; repeat rw [residueFunc_expr]
    ring
  have hR10_lo : -(7 / 2) ≤ R10 := by
    rw [hdiff_eq]
    have h1 : -(1 / 5 : ℝ) ≤ 7 * (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) *
        (t⁻¹) ^ ((5 : ℝ) / 2) := by
      have hdiff : cOnePlus B t - cZeroPlus B ≤ 1 / 25 := by linarith only [hc1_lt1, hc0_lo]
      have hprod : -(13 / 500) * t ^ 3 ≤ (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) := by
        nlinarith only [hep_gt1, hep_ub, hdiff, ht3_pos]
      calc -(1 / 5 : ℝ) ≤ -(91 / 500) * (t ^ 3 * (t⁻¹) ^ 3) := by linarith only [ht3_t3]
        _ = 7 * (-(13 / 500) * t ^ 3) * (t⁻¹) ^ 3 := by ring
        _ ≤ 7 * (-(13 / 500) * t ^ 3) * (t⁻¹) ^ ((5 : ℝ) / 2) :=
            mul_le_mul_of_nonpos_left hp52_le (by nlinarith only [ht3_pos])
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right hprod
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hp52_pos.le)
            linarith only [this]
    have h2 : -(69 / 25 : ℝ) ≤ -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
        (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ := by
      have hsq_t : (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ 31 / 50 := by
        have hid : (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
            ((cOnePlus B t - cZeroPlus B) * t⁻¹) * (cOnePlus B t + cZeroPlus B) := by ring
        nlinarith only [hid, hc1_T, hc1_pos, hc1_lt1, hc0_lo, hc0_hi]
      have hmul : 2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
          ((cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹) ≤ 69 / 25 := by
        nlinarith only [hsq_t, hquad_pos, hquad_lt]
      linarith only [hmul, show -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
        (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
        -(2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
          ((cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹)) by ring]
    have h3 : -(1 / 5 : ℝ) ≤ -epsPlus B t * (1 - epsPlus B t) *
        (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) * (t⁻¹) ^ (-(1 : ℝ) / 2) := by
      have he_nn : 0 ≤ epsPlus B t * (epsPlus B t - 1) := by nlinarith only [hep_gt1]
      have he_lt : epsPlus B t * (epsPlus B t - 1) < 1 / 5 := by nlinarith only [hep_gt1, hep_173]
      have hdiff : -(1 : ℝ) ≤ cOnePlus B t ^ 3 - cZeroPlus B ^ 3 := by
        have : cZeroPlus B ^ 3 ≤ 1 := pow_le_one₀ (by linarith only [hc0_lo]) hc0_hi.le
        have : 0 ≤ cOnePlus B t ^ 3 := by positivity
        linarith only [this, ‹cZeroPlus B ^ 3 ≤ 1›]
      have hprod : -(1 / 5 : ℝ) ≤ -epsPlus B t * (1 - epsPlus B t) *
          (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) := by
        have : -epsPlus B t * (1 - epsPlus B t) * (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) =
            epsPlus B t * (epsPlus B t - 1) * (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) := by ring
        nlinarith only [this, he_nn, he_lt, hdiff]
      nlinarith only [hprod, hpm12, hpm12_nn]
    have h4 : -(6 / 25 : ℝ) ≤ -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) *
        (t⁻¹) ^ (-2 : ℝ) := by
      have hc0_4 : 4 / 5 ≤ cZeroPlus B ^ 4 := by
        calc (4 / 5 : ℝ) ≤ (24 / 25) ^ 4 := by norm_num
          _ ≤ cZeroPlus B ^ 4 := pow_le_pow_left₀ (by norm_num) hc0_lo.le 4
      have hdiff : cOnePlus B t ^ 4 - cZeroPlus B ^ 4 ≤ 1 / 5 := by
        have : cOnePlus B t ^ 4 ≤ 1 := pow_le_one₀ hc1_pos.le hc1_lt1.le
        linarith only [this, hc0_4]
      have hep_sq : epsPlus B t ^ 2 < 6 / 5 := by nlinarith only [hep_gt1, hep_173]
      have hprod : -(6 / 25 : ℝ) ≤ -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) := by
        nlinarith only [hdiff, hep_gt1, hep_sq]
      nlinarith only [hprod, hpm2, hpm2_nn]
    linarith only [h1, h2, h3, h4]
  have hR10_hi : R10 ≤ 57 / 10 := by
    rw [hdiff_eq]
    have h1 : 7 * (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) *
        (t⁻¹) ^ ((5 : ℝ) / 2) ≤ 1 := by
      have hprod : (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) ≤ (39 / 40) * t ^ 6 := by
        rcases le_or_gt (cOnePlus B t) (cZeroPlus B) with hle | hlt
        · have : 0 ≤ epsPlus B t - 1 := by linarith only [hep_gt1]
          have : 0 ≤ cZeroPlus B - cOnePlus B t := by linarith only [hle]
          nlinarith only [hep_ub, hc0_sub_c1, this, show (1 - epsPlus B t) *
            (cOnePlus B t - cZeroPlus B) = (epsPlus B t - 1) * (cZeroPlus B - cOnePlus B t) by ring]
        · have hle0 : (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith only [hep_gt1]) (by linarith only [hlt])
          have h6nn : 0 ≤ (39 / 40 : ℝ) * t ^ 6 := by positivity
          exact hle0.trans h6nn
      have ht6_t3 : t ^ 6 * (t⁻¹) ^ 3 = t ^ 3 := by field_simp [ht0.ne']
      calc 7 * (1 - epsPlus B t) * (cOnePlus B t - cZeroPlus B) * (t⁻¹) ^ ((5 : ℝ) / 2)
          ≤ 7 * ((39 / 40) * t ^ 6) * (t⁻¹) ^ ((5 : ℝ) / 2) := by
              have := mul_le_mul_of_nonneg_right hprod
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hp52_pos.le)
              linarith only [this]
        _ ≤ 7 * ((39 / 40) * t ^ 6) * (t⁻¹) ^ 3 :=
            mul_le_mul_of_nonneg_left hp52_le (by positivity)
        _ = (273 / 40) * (t ^ 6 * (t⁻¹) ^ 3) := by ring
        _ ≤ 1 := by rw [ht6_t3]; linarith only [ht3_lt]
    have h2 : -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
        (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ 33 / 10 := by
      have hid : -(cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
          ((cZeroPlus B - cOnePlus B t) * t⁻¹) * (cZeroPlus B + cOnePlus B t) := by ring
      have ht3_t : t ^ 3 * t⁻¹ = t ^ 2 := by field_simp [ht0.ne']
      have ht2_lt : t ^ 2 < 1 / 4 := by nlinarith only [ht0, ht1]
      have hsq_le : -(cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ 3 / 4 := by
        have hc_le : (cZeroPlus B - cOnePlus B t) * t⁻¹ ≤ (3 / 2) * t ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hc0_sub_c1 (inv_nonneg.mpr ht0.le)
          nlinarith only [hm, ht3_t]
        nlinarith only [hid, hc_le, hc1_pos, hc1_lt1, hc0_lo, hc0_hi, ht2_lt, ht0]
      have heq2 : -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
          (cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
          2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
            (-(cOnePlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹) := by ring
      rw [heq2]; nlinarith only [hsq_le, hquad_pos, hquad_lt]
    have h3 : -epsPlus B t * (1 - epsPlus B t) *
        (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) * (t⁻¹) ^ (-(1 : ℝ) / 2) ≤ 1 / 5 := by
      have he_nn : 0 ≤ epsPlus B t * (epsPlus B t - 1) := by nlinarith only [hep_gt1]
      have he_lt : epsPlus B t * (epsPlus B t - 1) < 1 / 5 := by nlinarith only [hep_gt1, hep_173]
      have hdiff : cOnePlus B t ^ 3 - cZeroPlus B ^ 3 ≤ 1 := by
        have : cOnePlus B t ^ 3 ≤ 1 := pow_le_one₀ hc1_pos.le hc1_lt1.le
        have : 0 ≤ cZeroPlus B ^ 3 := pow_nonneg (by linarith only [hc0_lo]) 3
        linarith only [‹cOnePlus B t ^ 3 ≤ 1›, this]
      have hprod : -epsPlus B t * (1 - epsPlus B t) *
          (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) ≤ 1 / 5 := by
        have : -epsPlus B t * (1 - epsPlus B t) * (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) =
            epsPlus B t * (epsPlus B t - 1) * (cOnePlus B t ^ 3 - cZeroPlus B ^ 3) := by ring
        nlinarith only [this, he_nn, he_lt, hdiff]
      nlinarith only [hprod, hpm12, hpm12_nn]
    have h4 : -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) *
        (t⁻¹) ^ (-2 : ℝ) ≤ 6 / 5 := by
      have hdiff : cZeroPlus B ^ 4 - cOnePlus B t ^ 4 ≤ 1 := by
        have : cZeroPlus B ^ 4 ≤ 1 := pow_le_one₀ (by linarith only [hc0_lo]) hc0_hi.le
        have : 0 ≤ cOnePlus B t ^ 4 := pow_nonneg hc1_pos.le 4
        linarith only [‹cZeroPlus B ^ 4 ≤ 1›, this]
      have hep_sq : epsPlus B t ^ 2 < 6 / 5 := by nlinarith only [hep_gt1, hep_173]
      have hprod : -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) ≤ 6 / 5 := by
        have : -epsPlus B t ^ 2 * (cOnePlus B t ^ 4 - cZeroPlus B ^ 4) =
            epsPlus B t ^ 2 * (cZeroPlus B ^ 4 - cOnePlus B t ^ 4) := by ring
        nlinarith only [this, hdiff, hep_gt1, hep_sq]
      nlinarith only [hprod, hpm2, hpm2_nn]
    linarith only [h1, h2, h3, h4]
  set P := (5 / 4) * (1 + epsPlus B t) ^ 2 *
    (((t⁻¹) ^ 4 - 1) * (qOnePlus B t - qZeroPlus t)) * (qOnePlus B t + qZeroPlus t)
  have hd_q : R1 - R10 = -P := by
    dsimp [P, R1, R10]; rw [residueFunc_expr, residueFunc_expr]; ring
  have h1 : 9 < (5 / 4) * (1 + epsPlus B t) ^ 2 * (qOnePlus B t + qZeroPlus t) := by
    nlinarith only [hep_gt1, hq0_lt_q1, hq0_lo]
  have ht4_lt : t ^ 4 < 1 / 16 := by nlinarith only [ht0, ht1, ht3_lt]
  have h2 : 57 / 32 ≤ ((t⁻¹) ^ 4 - 1) * (qOnePlus B t - qZeroPlus t) := by
    have hT4_pos : 0 < (t⁻¹) ^ 4 - 1 := by
      have : 1 < (t⁻¹) ^ 4 := one_lt_pow₀ (by linarith only [hT]) (by norm_num)
      linarith only [this]
    have hprod : ((t⁻¹) ^ 4 - 1) * ((19 / 10) * t ^ 4) ≤
        ((t⁻¹) ^ 4 - 1) * (qOnePlus B t - qZeroPlus t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hq1_lo]) hT4_pos.le
    have heq : ((t⁻¹) ^ 4 - 1) * ((19 / 10) * t ^ 4) = (19 / 10) * (1 - t ^ 4) := by
      field_simp [ht0.ne']
    rw [heq] at hprod; linarith only [hprod, ht4_lt]
  have hprod : (9 : ℝ) * (57 / 32) ≤ P := by
    have hmul := mul_le_mul h1.le h2 (by norm_num) (by linarith only [h1])
    dsimp [P]; linarith only [hmul, show (5 / 4) * (1 + epsPlus B t) ^ 2 *
      (((t⁻¹) ^ 4 - 1) * (qOnePlus B t - qZeroPlus t)) * (qOnePlus B t + qZeroPlus t) =
      (5 / 4) * (1 + epsPlus B t) ^ 2 * (qOnePlus B t + qZeroPlus t) *
        (((t⁻¹) ^ 4 - 1) * (qOnePlus B t - qZeroPlus t)) by ring]
  exact ⟨by linarith only [hd_q, hR10_hi, hprod], hR10_lo⟩

/-- Combined first-iterate parameter and residue estimates for `1 ≤ B` and `t ∈ (0, 1 / 2)`. -/
theorem partialPlus_firstIterate_bounds {B t : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    24 / 25 < cZeroPlus B ∧ cZeroPlus B < 1 ∧
    qZeroPlus t + (19 / 10) * t ^ 4 ≤ qOnePlus B t ∧ qOnePlus B t ≤ 1 + (9 / 10) * t ^ 3 ∧
    (∀ q, qZeroPlus t ≤ q → q ≤ 1 + (9 / 10) * t ^ 3 →
      let C := genTransUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2)) ((3 / 2) * Real.sqrt 2 * (B / q))
        (epsPlus B t) 1
      736 / 865 < C ∧
      tanhFixedPt ((3 / 2) * Real.sqrt 2 * (B / q) / epsPlus B t) / epsPlus B t < C ∧
      C < (epsPlus B t)⁻¹ ∧ cZeroPlus B - C ≤ (3 / 2) * t ^ 3) ∧
    residueFunc t⁻¹ (qOnePlus B t) (cOnePlus B t) (epsPlus B t) < -6 ∧
    -(7 / 2) ≤ residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t) := by
  obtain ⟨h1, h2, h3, h4⟩ := qOnePlus_bounds hB ht
  obtain ⟨h6, h7⟩ := residueFunc_qOnePlus_bounds hB ht
  exact ⟨h1, h2, h3, h4,
    fun q hlo hhi ↦ ⟨(c_genTransUpper_bounds hB ht hlo hhi).1,
      (c_genTransUpper_bounds hB ht hlo hhi).2.1,
      (c_genTransUpper_bounds hB ht hlo hhi).2.2,
      (cZeroPlus_upper_diff_bounds hB ht hlo hhi).1⟩,
    h6, h7⟩

end Papers.arxiv_2311_04065
