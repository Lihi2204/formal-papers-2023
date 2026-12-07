module

public import Papers.arxiv_2312_01683.Defs

import Mathlib.Topology.Order.IntermediateValue

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, Jinjie Liu, "Copositivity
   criteria of a class of fourth order 3-dimensional symmetric tensors", arXiv:2312.01683,
   https://arxiv.org/abs/2312.01683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Copositivity Criteria for 3rd-Order and Unit-Diagonal 4th-Order 2D Symmetric Tensors

Formalizes Section 1 Theorem 1.3 Part 1 (`\label{thm:13}`, 3rd-order 2-dimensional symmetric tensor
copositivity and strict copositivity criteria, including the boundary counterexample and full sharp
characterization without positive-diagonal restriction) and Section 2 Lemma 2.1 (`\label{lem:21}`,
analytic necessary and sufficient conditions for copositivity of unit-diagonal 4th-order
2-dimensional symmetric tensors and univariate quartic polynomials on `[0, ∞)`) of
`arXiv:2312.01683v3`. Lemma 2.2, Corollaries 2.1–2.2, and Theorem 1.3 Part 2 are formalized in
`Papers.arxiv_2312_01683.BinaryQuarticCorollaries`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01683

open CubicTensor

/-! ### Section 1: Theorem 1.3 Part 1 (3rd-Order 2-Dimensional Symmetric Tensors) -/

/-- Discriminant quantity for a 3rd-order 2-dimensional symmetric tensor (`main.tex:195`):
`4 t₁₁₁ t₁₂₂³ + 4 t₁₁₂³ t₂₂₂ + t₁₁₁² t₂₂₂² - 6 t₁₁₁ t₁₁₂ t₁₂₂ t₂₂₂ - 3 t₁₁₂² t₁₂₂²`. -/
def disc32 (T : CubicTensor 3 2 ℝ) : ℝ :=
  4 * T ![0, 0, 0] * T ![0, 1, 1] ^ 3 + 4 * T ![0, 0, 1] ^ 3 * T ![1, 1, 1] +
    T ![0, 0, 0] ^ 2 * T ![1, 1, 1] ^ 2 -
    6 * T ![0, 0, 0] * T ![0, 0, 1] * T ![0, 1, 1] * T ![1, 1, 1] -
    3 * T ![0, 0, 1] ^ 2 * T ![0, 1, 1] ^ 2

theorem disc32_def (T : CubicTensor 3 2 ℝ) :
    disc32 T =
      4 * T ![0, 0, 0] * T ![0, 1, 1] ^ 3 + 4 * T ![0, 0, 1] ^ 3 * T ![1, 1, 1] +
        T ![0, 0, 0] ^ 2 * T ![1, 1, 1] ^ 2 -
        6 * T ![0, 0, 0] * T ![0, 0, 1] * T ![0, 1, 1] * T ![1, 1, 1] -
        3 * T ![0, 0, 1] ^ 2 * T ![0, 1, 1] ^ 2 := rfl

/-- Nonnegativity criterion on `[0, ∞)` for a cubic polynomial `a t³ + 3 b t² + 3 c t + d` with
`a > 0` and `d > 0` (Schmidt–Heß [19], Qi–Song–Zhang [20], `main.tex:192-195`). -/
theorem forall_nonneg_gen_cubic_nonneg_iff {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) ↔
      (0 ≤ b ∧ 0 ≤ c) ∨
        0 ≤ 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 -
          6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 := by
  set D := 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 -
    6 * a * b * c * d - 3 * b ^ 2 * c ^ 2
  have hD_id : a ^ 2 * D =
      (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3) ^ 2 + 4 * (a * c - b ^ 2) ^ 3 := by
    dsimp [D]; ring
  by_cases hbc : 0 ≤ b ∧ 0 ≤ c
  · refine ⟨fun _ ↦ Or.inl hbc, fun _ t ht ↦ ?_⟩
    rcases hbc with ⟨hb, hc⟩
    positivity
  · have hbc_neg : b < 0 ∨ c < 0 := by
      rw [not_and_or] at hbc
      exact hbc.imp lt_of_not_ge lt_of_not_ge
    by_cases hdelta : b ^ 2 - a * c ≤ 0
    · have hac : 0 ≤ a * c - b ^ 2 := by linarith
      have hall : ∀ t : ℝ, 0 ≤ t → 0 ≤ a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d := by
        intro t ht
        have hid : a ^ 2 * (a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) =
            (a * t) * ((a * t + 3 * b / 2) ^ 2 + 3 * b ^ 2 / 4 + 3 * (a * c - b ^ 2)) +
              a ^ 2 * d := by ring
        have hpos : 0 ≤ a ^ 2 * (a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) := by
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right hpos (sq_pos_of_pos ha)
      have hD_nonneg : 0 ≤ D := by
        have ha2D : 0 ≤ a ^ 2 * D := by
          rw [hD_id]; positivity
        exact nonneg_of_mul_nonneg_right ha2D (sq_pos_of_pos ha)
      exact ⟨fun _ ↦ Or.inr hD_nonneg, fun _ ↦ hall⟩
    · push Not at hdelta
      set s := Real.sqrt (b ^ 2 - a * c)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hdelta
      have hs_sq : s ^ 2 = b ^ 2 - a * c := Real.sq_sqrt hdelta.le
      have hac_eq : a * c = b ^ 2 - s ^ 2 := by linarith
      set tp := (-b + s) / a
      set tm := (-b - s) / a
      have htp_pos : 0 < tp := by
        refine div_pos ?_ ha
        rcases hbc_neg with hb | hc
        · linarith
        · have hsb : b ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
          have habs : |b| < |s| := sq_lt_sq.mp hsb
          rw [abs_of_pos hs_pos] at habs
          linarith [(le_abs_self b).trans_lt habs]
      have h2sb : 0 < 2 * s - b := by
        rcases hbc_neg with hb | hc
        · linarith
        · have hsb : b ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
          have habs : |b| < |s| := sq_lt_sq.mp hsb
          rw [abs_of_pos hs_pos] at habs
          linarith [(le_abs_self b).trans_lt habs]
      have hG_scale : ∀ u : ℝ,
          a ^ 2 * (a * (u / a) ^ 3 + 3 * b * (u / a) ^ 2 + 3 * c * (u / a) + d) =
            u ^ 3 + 3 * b * u ^ 2 + 3 * (a * c) * u + a ^ 2 * d := by
        intro u
        have ha_ne : a ≠ 0 := ha.ne'
        field_simp
      have hGtp_val : a ^ 2 * (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d) =
          (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3) - 2 * s ^ 3 := by
        dsimp [tp]
        rw [hG_scale (-b + s)]
        linear_combination 3 * s * hs_sq
      have hGtm_val : a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d) =
          (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3) + 2 * s ^ 3 := by
        dsimp [tm]
        rw [hG_scale (-b - s)]
        linear_combination -3 * s * hs_sq
      have hGtm_id : a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d) - a ^ 2 * d =
          (b + s) ^ 2 * (2 * s - b) := by
        rw [hGtm_val]
        linear_combination -3 * b * hs_sq
      have hGtm_pos : 0 < a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d := by
        have h1 : 0 < a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d) := by
          have : 0 ≤ (b + s) ^ 2 * (2 * s - b) := by positivity
          have : 0 < a ^ 2 * d := by positivity
          linarith
        exact pos_of_mul_pos_right h1 (sq_nonneg a)
      have hprod : (a ^ 2 * (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d)) *
          (a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d)) = a ^ 2 * D := by
        rw [hGtp_val, hGtm_val, hD_id]
        linear_combination -4 * (s ^ 4 + s ^ 2 * (b ^ 2 - a * c) + (b ^ 2 - a * c) ^ 2) * hs_sq
      have hGtp_iff_D : 0 ≤ a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d ↔ 0 ≤ D := by
        have h1 : 0 ≤ a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d ↔
            0 ≤ a ^ 2 * (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d) :=
          ⟨fun h ↦ mul_nonneg (sq_nonneg a) h,
           fun h ↦ nonneg_of_mul_nonneg_right h (sq_pos_of_pos ha)⟩
        have h2 : 0 ≤ D ↔ 0 ≤ a ^ 2 * D :=
          ⟨fun h ↦ mul_nonneg (sq_nonneg a) h,
           fun h ↦ nonneg_of_mul_nonneg_right h (sq_pos_of_pos ha)⟩
        rw [h1, h2, ← hprod]
        have htm2 : 0 < a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d) :=
          mul_pos (sq_pos_of_pos ha) hGtm_pos
        exact ⟨fun h ↦ mul_nonneg h htm2.le, fun h ↦ nonneg_of_mul_nonneg_left h htm2⟩
      constructor
      · intro hall
        exact Or.inr (hGtp_iff_D.mp (hall tp htp_pos.le))
      · intro h_or t ht
        have hD : 0 ≤ D := h_or.resolve_left hbc
        have hGtp : 0 ≤ a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d := hGtp_iff_D.mpr hD
        by_cases hlin : 0 ≤ a * t + b + 2 * s
        · have hdiff : a ^ 2 * ((a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) -
              (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d)) =
              (a * t + b - s) ^ 2 * (a * t + b + 2 * s) := by
            rw [mul_sub, hGtp_val]
            linear_combination 3 * (a * t + b) * hs_sq
          have hge : 0 ≤ a ^ 2 * ((a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) -
              (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d)) := by
            rw [hdiff]; positivity
          have hsub := nonneg_of_mul_nonneg_right hge (sq_pos_of_pos ha)
          linarith
        · push Not at hlin
          have hdiff : a ^ 2 * (a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) - a ^ 2 * d =
              (a * t) ^ 3 + 3 * (a * t) * ((-b) * (-b - 2 * s - a * t) + s * (-2 * b - s)) := by
            linear_combination 3 * a * t * hs_sq
          have hat : 0 ≤ a * t := mul_nonneg ha.le ht
          have h1 : 0 < -b - 2 * s - a * t := by linarith
          have h2 : 0 < -b := by linarith
          have h3 : 0 < -2 * b - s := by linarith
          have hge : 0 ≤ a ^ 2 * (a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) := by
            have : 0 ≤ (a * t) ^ 3 +
                3 * (a * t) * ((-b) * (-b - 2 * s - a * t) + s * (-2 * b - s)) := by positivity
            have : 0 < a ^ 2 * d := by positivity
            linarith
          exact nonneg_of_mul_nonneg_right hge (sq_pos_of_pos ha)

/-- Positivity criterion on `[0, ∞)` for a cubic polynomial `a t³ + 3 b t² + 3 c t + d` with
`a > 0` and `d > 0` (Qi–Song–Zhang [20], `main.tex:192-195`). -/
theorem forall_nonneg_gen_cubic_pos_iff {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∀ t : ℝ, 0 ≤ t → 0 < a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) ↔
      (0 ≤ b ∧ 0 ≤ c) ∨
        0 < 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 -
          6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 := by
  set D := 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 -
    6 * a * b * c * d - 3 * b ^ 2 * c ^ 2
  have hD_id : a ^ 2 * D =
      (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3) ^ 2 + 4 * (a * c - b ^ 2) ^ 3 := by
    dsimp [D]; ring
  by_cases hbc : 0 ≤ b ∧ 0 ≤ c
  · refine ⟨fun _ ↦ Or.inl hbc, fun _ t ht ↦ ?_⟩
    rcases hbc with ⟨hb, hc⟩
    positivity
  · have hbc_neg : b < 0 ∨ c < 0 := by
      rw [not_and_or] at hbc
      exact hbc.imp lt_of_not_ge lt_of_not_ge
    by_cases hdelta : b ^ 2 - a * c ≤ 0
    · have hac : 0 ≤ a * c - b ^ 2 := by linarith
      have hb_neg : b < 0 := by
        rcases hbc_neg with hb | hc
        · exact hb
        · exfalso
          have : a * c < 0 := mul_neg_of_pos_of_neg ha hc
          nlinarith [sq_nonneg b]
      have hall : ∀ t : ℝ, 0 ≤ t → 0 < a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d := by
        intro t ht
        have hid : a ^ 2 * (a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) =
            (a * t) * ((a * t + 3 * b / 2) ^ 2 + 3 * b ^ 2 / 4 + 3 * (a * c - b ^ 2)) +
              a ^ 2 * d := by ring
        have hpos : 0 < a ^ 2 * (a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) := by
          rw [hid]
          have : 0 ≤ (a * t) * ((a * t + 3 * b / 2) ^ 2 + 3 * b ^ 2 / 4 + 3 * (a * c - b ^ 2)) :=
            by positivity
          have : 0 < a ^ 2 * d := by positivity
          linarith
        exact pos_of_mul_pos_right hpos (sq_nonneg a)
      have hD_pos : 0 < D := by
        have ha2D : 0 < a ^ 2 * D := by
          rw [hD_id]
          have h1 : 0 < a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3 := by
            have : a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3 =
                a ^ 2 * d - 3 * b * (a * c - b ^ 2) - b ^ 3 := by ring
            rw [this]
            have : 0 ≤ -3 * b * (a * c - b ^ 2) :=
              mul_nonneg (by linarith) hac
            have : 0 < -b ^ 3 := by
              have : b ^ 3 < 0 := Odd.pow_neg (by decide) hb_neg
              linarith
            have : 0 < a ^ 2 * d := by positivity
            linarith
          positivity
        exact pos_of_mul_pos_right ha2D (sq_nonneg a)
      exact ⟨fun _ ↦ Or.inr hD_pos, fun _ ↦ hall⟩
    · push Not at hdelta
      set s := Real.sqrt (b ^ 2 - a * c)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hdelta
      have hs_sq : s ^ 2 = b ^ 2 - a * c := Real.sq_sqrt hdelta.le
      set tp := (-b + s) / a
      set tm := (-b - s) / a
      have htp_pos : 0 < tp := by
        refine div_pos ?_ ha
        rcases hbc_neg with hb | hc
        · linarith
        · have hsb : b ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
          have habs : |b| < |s| := sq_lt_sq.mp hsb
          rw [abs_of_pos hs_pos] at habs
          linarith [(le_abs_self b).trans_lt habs]
      have h2sb : 0 < 2 * s - b := by
        rcases hbc_neg with hb | hc
        · linarith
        · have hsb : b ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
          have habs : |b| < |s| := sq_lt_sq.mp hsb
          rw [abs_of_pos hs_pos] at habs
          linarith [(le_abs_self b).trans_lt habs]
      have hG_scale : ∀ u : ℝ,
          a ^ 2 * (a * (u / a) ^ 3 + 3 * b * (u / a) ^ 2 + 3 * c * (u / a) + d) =
            u ^ 3 + 3 * b * u ^ 2 + 3 * (a * c) * u + a ^ 2 * d := by
        intro u
        have ha_ne : a ≠ 0 := ha.ne'
        field_simp
      have hGtp_val : a ^ 2 * (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d) =
          (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3) - 2 * s ^ 3 := by
        dsimp [tp]
        rw [hG_scale (-b + s)]
        linear_combination 3 * s * hs_sq
      have hGtm_val : a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d) =
          (a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3) + 2 * s ^ 3 := by
        dsimp [tm]
        rw [hG_scale (-b - s)]
        linear_combination -3 * s * hs_sq
      have hGtm_id : a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d) - a ^ 2 * d =
          (b + s) ^ 2 * (2 * s - b) := by
        rw [hGtm_val]
        linear_combination -3 * b * hs_sq
      have hGtm_pos : 0 < a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d := by
        have h1 : 0 < a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d) := by
          have : 0 ≤ (b + s) ^ 2 * (2 * s - b) := by positivity
          have : 0 < a ^ 2 * d := by positivity
          linarith
        exact pos_of_mul_pos_right h1 (sq_nonneg a)
      have hprod : (a ^ 2 * (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d)) *
          (a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d)) = a ^ 2 * D := by
        rw [hGtp_val, hGtm_val, hD_id]
        linear_combination -4 * (s ^ 4 + s ^ 2 * (b ^ 2 - a * c) + (b ^ 2 - a * c) ^ 2) * hs_sq
      have hGtp_iff_D : 0 < a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d ↔ 0 < D := by
        have h1 : 0 < a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d ↔
            0 < a ^ 2 * (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d) :=
          ⟨fun h ↦ mul_pos (sq_pos_of_pos ha) h,
           fun h ↦ pos_of_mul_pos_right h (sq_nonneg a)⟩
        have h2 : 0 < D ↔ 0 < a ^ 2 * D :=
          ⟨fun h ↦ mul_pos (sq_pos_of_pos ha) h,
           fun h ↦ pos_of_mul_pos_right h (sq_nonneg a)⟩
        rw [h1, h2, ← hprod]
        have htm2 : 0 < a ^ 2 * (a * tm ^ 3 + 3 * b * tm ^ 2 + 3 * c * tm + d) :=
          mul_pos (sq_pos_of_pos ha) hGtm_pos
        exact ⟨fun h ↦ mul_pos h htm2, fun h ↦ pos_of_mul_pos_left h htm2.le⟩
      constructor
      · intro hall
        exact Or.inr (hGtp_iff_D.mp (hall tp htp_pos.le))
      · intro h_or t ht
        have hD : 0 < D := h_or.resolve_left hbc
        have hGtp : 0 < a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d := hGtp_iff_D.mpr hD
        by_cases hlin : 0 ≤ a * t + b + 2 * s
        · have hdiff : a ^ 2 * ((a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) -
              (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d)) =
              (a * t + b - s) ^ 2 * (a * t + b + 2 * s) := by
            rw [mul_sub, hGtp_val]
            linear_combination 3 * (a * t + b) * hs_sq
          have hge : 0 ≤ a ^ 2 * ((a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) -
              (a * tp ^ 3 + 3 * b * tp ^ 2 + 3 * c * tp + d)) := by
            rw [hdiff]; positivity
          have hsub := nonneg_of_mul_nonneg_right hge (sq_pos_of_pos ha)
          linarith
        · push Not at hlin
          have hdiff : a ^ 2 * (a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) - a ^ 2 * d =
              (a * t) ^ 3 + 3 * (a * t) * ((-b) * (-b - 2 * s - a * t) + s * (-2 * b - s)) := by
            linear_combination 3 * a * t * hs_sq
          have hat : 0 ≤ a * t := mul_nonneg ha.le ht
          have h1 : 0 < -b - 2 * s - a * t := by linarith
          have h2 : 0 < -b := by linarith
          have h3 : 0 < -2 * b - s := by linarith
          have hge : 0 < a ^ 2 * (a * t ^ 3 + 3 * b * t ^ 2 + 3 * c * t + d) := by
            have : 0 ≤ (a * t) ^ 3 +
                3 * (a * t) * ((-b) * (-b - 2 * s - a * t) + s * (-2 * b - s)) := by positivity
            have : 0 < a ^ 2 * d := by positivity
            linarith
          exact pos_of_mul_pos_right hge (sq_nonneg a)

/-- Unit-coefficient nonnegativity criterion for `t³ + 3 B t² + 3 C t + 1` on `t ≥ 0`
(`main.tex:192-195`). -/
theorem forall_nonneg_cubic_nonneg_iff (B C : ℝ) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 3 + 3 * B * t ^ 2 + 3 * C * t + 1) ↔
      (0 ≤ B ∧ 0 ≤ C) ∨ 0 ≤ 1 + 4 * B ^ 3 + 4 * C ^ 3 - 6 * B * C - 3 * B ^ 2 * C ^ 2 := by
  simpa [one_mul, mul_one, add_comm, add_left_comm, add_assoc] using
    (forall_nonneg_gen_cubic_nonneg_iff (a := 1) (b := B) (c := C) (d := 1) zero_lt_one zero_lt_one)

/-- Unit-coefficient positivity criterion for `t³ + 3 B t² + 3 C t + 1` on `t ≥ 0`
(`main.tex:192-195`). -/
theorem forall_nonneg_cubic_pos_iff (B C : ℝ) :
    (∀ t : ℝ, 0 ≤ t → 0 < t ^ 3 + 3 * B * t ^ 2 + 3 * C * t + 1) ↔
      (0 ≤ B ∧ 0 ≤ C) ∨ 0 < 1 + 4 * B ^ 3 + 4 * C ^ 3 - 6 * B * C - 3 * B ^ 2 * C ^ 2 := by
  simpa [one_mul, mul_one, add_comm, add_left_comm, add_assoc] using
    (forall_nonneg_gen_cubic_pos_iff (a := 1) (b := B) (c := C) (d := 1) zero_lt_one zero_lt_one)

/-- **Theorem 1.3 Part 1 (`\label{thm:13}`, `main.tex:194-195`, copositive case)**:
A 3rd-order 2-dimensional symmetric tensor `T` with `T ![0, 0, 0] > 0` and `T ![1, 1, 1] > 0` is
copositive if and only if either `T ![0, 0, 1] ≥ 0` and `T ![0, 1, 1] ≥ 0`, or `disc32 T ≥ 0`. -/
theorem IsSymmetric.isCopositive_three_two_iff {T : CubicTensor 3 2 ℝ} (hT : T.IsSymmetric)
    (h0 : 0 < T ![0, 0, 0]) (h1 : 0 < T ![1, 1, 1]) :
    T.IsCopositive ↔ (0 ≤ T ![0, 0, 1] ∧ 0 ≤ T ![0, 1, 1]) ∨ 0 ≤ disc32 T := by
  dsimp only [disc32]
  rw [← forall_nonneg_gen_cubic_nonneg_iff h0 h1]
  constructor
  · intro hcop t ht
    have h := hcop ![t, 1] fun i ↦ by fin_cases i <;> simp [ht]
    rw [IsSymmetric.homogForm_three_two hT] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  · intro hpoly x hx
    rw [IsSymmetric.homogForm_three_two hT]
    have hx0 : 0 ≤ x 0 := hx 0
    have hx1 : 0 ≤ x 1 := hx 1
    rcases eq_or_lt_of_le hx1 with hx1_eq | hx1_pos
    · rw [← hx1_eq]
      have : T ![0, 0, 0] * x 0 ^ 3 + 3 * T ![0, 0, 1] * x 0 ^ 2 * 0 +
          3 * T ![0, 1, 1] * x 0 * 0 ^ 2 + T ![1, 1, 1] * 0 ^ 3 =
          T ![0, 0, 0] * x 0 ^ 3 := by ring
      rw [this]
      positivity
    · have ht : 0 ≤ x 0 / x 1 := div_nonneg hx0 hx1_pos.le
      have hg := hpoly (x 0 / x 1) ht
      have hscale : T ![0, 0, 0] * x 0 ^ 3 + 3 * T ![0, 0, 1] * x 0 ^ 2 * x 1 +
          3 * T ![0, 1, 1] * x 0 * x 1 ^ 2 + T ![1, 1, 1] * x 1 ^ 3 =
          x 1 ^ 3 * (T ![0, 0, 0] * (x 0 / x 1) ^ 3 + 3 * T ![0, 0, 1] * (x 0 / x 1) ^ 2 +
            3 * T ![0, 1, 1] * (x 0 / x 1) + T ![1, 1, 1]) := by
        have hx1_ne : x 1 ≠ 0 := hx1_pos.ne'
        field_simp
      rw [hscale]
      exact mul_nonneg (pow_nonneg hx1 3) hg

/-- **Counterexample to literal Theorem 1.3 Part 1 at the zero-diagonal boundary
(`\label{thm:13}`, `main.tex:194-195`)**:
The symmetric 3rd-order 2-dimensional tensor `T = mkSymm3D2 0 0 (-1) 1` satisfies
`T ![0, 0, 0] = 0 ≥ 0`, `T ![1, 1, 1] = 1 ≥ 0`, and `disc32 T = 0 ≥ 0`, yet
`T.homogForm ![1, 1] = -2 < 0`, so `T` is not copositive. -/
theorem cex_thm13_part1_boundary :
    ∃ T : CubicTensor 3 2 ℝ, T.IsSymmetric ∧
      0 ≤ T ![0, 0, 0] ∧ 0 ≤ T ![1, 1, 1] ∧ 0 ≤ disc32 T ∧ ¬T.IsCopositive := by
  let T : CubicTensor 3 2 ℝ := mkSymm3D2 0 0 (-1) 1
  have hT : T.IsSymmetric := isSymmetric_mkSymm3D2 0 0 (-1) 1
  have h000 : T ![0, 0, 0] = 0 := rfl
  have h001 : T ![0, 0, 1] = 0 := rfl
  have h011 : T ![0, 1, 1] = -1 := rfl
  have h111 : T ![1, 1, 1] = 1 := rfl
  refine ⟨T, hT, by rw [h000], by rw [h111]; norm_num, ?_, ?_⟩
  · dsimp only [disc32]; rw [h000, h001, h011, h111]; norm_num
  · intro hcop
    have h := hcop ![1, 1] (fun i ↦ by fin_cases i <;> norm_num)
    rw [IsSymmetric.homogForm_three_two hT, h000, h001, h011, h111] at h
    norm_num at h

/-- **Theorem 1.3 Part 1 (`\label{thm:13}`, repaired `main.tex:194-195`, all diagonal values)**:
A 3rd-order 2-dimensional symmetric tensor `T` is copositive if and only if `T ![0, 0, 0] ≥ 0`,
`T ![1, 1, 1] ≥ 0`, and either (`T ![0, 0, 1] ≥ 0` and `T ![0, 1, 1] ≥ 0`) or (`disc32 T ≥ 0`,
with `T ![0, 0, 1] > 0` whenever `T ![0, 0, 0] = 0` and `T ![0, 1, 1] > 0` whenever
`T ![1, 1, 1] = 0`). -/
theorem IsSymmetric.isCopositive_three_two_iff_all {T : CubicTensor 3 2 ℝ} (hT : T.IsSymmetric) :
    T.IsCopositive ↔
      0 ≤ T ![0, 0, 0] ∧ 0 ≤ T ![1, 1, 1] ∧
        ((0 ≤ T ![0, 0, 1] ∧ 0 ≤ T ![0, 1, 1]) ∨
          (0 ≤ disc32 T ∧
            (T ![0, 0, 0] = 0 → 0 < T ![0, 0, 1]) ∧
            (T ![1, 1, 1] = 0 → 0 < T ![0, 1, 1]))) := by
  set a := T ![0, 0, 0]
  set b := T ![0, 0, 1]
  set c := T ![0, 1, 1]
  set d := T ![1, 1, 1]
  constructor
  · intro hcop
    have ha : 0 ≤ a := by
      have h := hcop ![1, 0] (fun i ↦ by fin_cases i <;> norm_num)
      rw [IsSymmetric.homogForm_three_two hT] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have hd : 0 ≤ d := by
      have h := hcop ![0, 1] (fun i ↦ by fin_cases i <;> norm_num)
      rw [IsSymmetric.homogForm_three_two hT] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    refine ⟨ha, hd, ?_⟩
    rcases eq_or_lt_of_le ha with ha0 | ha_pos <;> rcases eq_or_lt_of_le hd with hd0 | hd_pos
    · have hb : 0 ≤ b := by
        by_contra hlt; push Not at hlt
        let t : ℝ := (|c| + 1) / (-b)
        have ht : 0 < t := div_pos (by positivity) (by linarith)
        have h := hcop ![t, 1] (fun i ↦ by fin_cases i <;> simp [ht.le])
        rw [IsSymmetric.homogForm_three_two hT] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
        have hbt : b * t = -(|c| + 1) := by
          dsimp only [t]; field_simp [hlt.ne]
        have hval : a * t ^ 3 + 3 * b * t ^ 2 * 1 + 3 * c * t * 1 ^ 2 + d * 1 ^ 3 =
            3 * t * (b * t + c) := by rw [← ha0, ← hd0]; ring
        rw [hval, hbt] at h
        have hle : c ≤ |c| := le_abs_self c
        nlinarith
      have hc : 0 ≤ c := by
        by_contra hlt; push Not at hlt
        let t : ℝ := (|b| + 1) / (-c)
        have ht : 0 < t := div_pos (by positivity) (by linarith)
        have h := hcop ![1, t] (fun i ↦ by fin_cases i <;> simp [ht.le])
        rw [IsSymmetric.homogForm_three_two hT] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
        have hct : c * t = -(|b| + 1) := by
          dsimp only [t]; field_simp [hlt.ne]
        have hval : a * 1 ^ 3 + 3 * b * 1 ^ 2 * t + 3 * c * 1 * t ^ 2 + d * t ^ 3 =
            3 * t * (b + c * t) := by rw [← ha0, ← hd0]; ring
        rw [hval, hct] at h
        have hle : b ≤ |b| := le_abs_self b
        nlinarith
      exact Or.inl ⟨hb, hc⟩
    · have hb : 0 ≤ b := by
        by_contra hlt; push Not at hlt
        let t : ℝ := (3 * |c| + d + 1) / (3 * (-b)) + 1
        have ht1 : 1 ≤ t := by
          have : 0 ≤ (3 * |c| + d + 1) / (3 * (-b)) := div_nonneg (by positivity) (by linarith)
          linarith
        have h := hcop ![t, 1] (fun i ↦ by fin_cases i <;> simp [show 0 ≤ t by linarith])
        rw [IsSymmetric.homogForm_three_two hT] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
        have hbt : 3 * (-b) * t = 3 * |c| + d + 1 + 3 * (-b) := by
          dsimp only [t]; field_simp [hlt.ne]; ring
        have hle : c ≤ |c| := le_abs_self c
        have hval : a * t ^ 3 + 3 * b * t ^ 2 * 1 + 3 * c * t * 1 ^ 2 + d * 1 ^ 3 =
            -(3 * (-b) * t) * t + 3 * c * t + d := by rw [← ha0]; ring
        rw [hval, hbt] at h
        nlinarith
      rcases eq_or_lt_of_le hb with hb0 | hb_pos
      · have hc : 0 ≤ c := by
          by_contra hlt; push Not at hlt
          let t : ℝ := (d + 1) / (3 * (-c))
          have ht : 0 < t := div_pos (by linarith) (by linarith)
          have h := hcop ![t, 1] (fun i ↦ by fin_cases i <;> simp [ht.le])
          rw [IsSymmetric.homogForm_three_two hT] at h
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
          have hct : 3 * c * t = -(d + 1) := by
            dsimp only [t]; field_simp [hlt.ne]
          have hval : a * t ^ 3 + 3 * b * t ^ 2 * 1 + 3 * c * t * 1 ^ 2 + d * 1 ^ 3 =
              3 * c * t + d := by rw [← ha0, ← hb0]; ring
          rw [hval, hct] at h
          linarith
        exact Or.inl ⟨hb, hc⟩
      · rcases le_or_gt 0 c with hc | hc_neg
        · exact Or.inl ⟨hb, hc⟩
        · right
          refine ⟨?_, fun _ ↦ hb_pos, fun h ↦ absurd h hd_pos.ne'⟩
          let t : ℝ := -c / (2 * b)
          have ht : 0 < t := div_pos (by linarith) (by linarith)
          have h := hcop ![t, 1] (fun i ↦ by fin_cases i <;> simp [ht.le])
          rw [IsSymmetric.homogForm_three_two hT] at h
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
          have hval : a * t ^ 3 + 3 * b * t ^ 2 * 1 + 3 * c * t * 1 ^ 2 + d * 1 ^ 3 =
              (4 * b * d - 3 * c ^ 2) / (4 * b) := by
            rw [← ha0]; dsimp only [t]; field_simp [hb_pos.ne']; ring
          rw [hval] at h
          have hquad : 0 ≤ 4 * b * d - 3 * c ^ 2 := by
            have := mul_nonneg h (show 0 ≤ 4 * b by linarith)
            rwa [div_mul_cancel₀ _ (by linarith)] at this
          have hdisc : disc32 T = b ^ 2 * (4 * b * d - 3 * c ^ 2) := by
            change 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 -
              6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 = _
            rw [← ha0]; ring
          rw [hdisc]
          positivity
    · have hc : 0 ≤ c := by
        by_contra hlt; push Not at hlt
        let t : ℝ := (3 * |b| + a + 1) / (3 * (-c)) + 1
        have ht1 : 1 ≤ t := by
          have : 0 ≤ (3 * |b| + a + 1) / (3 * (-c)) := div_nonneg (by positivity) (by linarith)
          linarith
        have h := hcop ![1, t] (fun i ↦ by fin_cases i <;> simp [show 0 ≤ t by linarith])
        rw [IsSymmetric.homogForm_three_two hT] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
        have hct : 3 * (-c) * t = 3 * |b| + a + 1 + 3 * (-c) := by
          dsimp only [t]; field_simp [hlt.ne]; ring
        have hle : b ≤ |b| := le_abs_self b
        have hval : a * 1 ^ 3 + 3 * b * 1 ^ 2 * t + 3 * c * 1 * t ^ 2 + d * t ^ 3 =
            -(3 * (-c) * t) * t + 3 * b * t + a := by rw [← hd0]; ring
        rw [hval, hct] at h
        nlinarith
      rcases eq_or_lt_of_le hc with hc0 | hc_pos
      · have hb : 0 ≤ b := by
          by_contra hlt; push Not at hlt
          let t : ℝ := (a + 1) / (3 * (-b))
          have ht : 0 < t := div_pos (by linarith) (by linarith)
          have h := hcop ![1, t] (fun i ↦ by fin_cases i <;> simp [ht.le])
          rw [IsSymmetric.homogForm_three_two hT] at h
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
          have hbt : 3 * b * t = -(a + 1) := by
            dsimp only [t]; field_simp [hlt.ne]
          have hval : a * 1 ^ 3 + 3 * b * 1 ^ 2 * t + 3 * c * 1 * t ^ 2 + d * t ^ 3 =
              a + 3 * b * t := by rw [← hd0, ← hc0]; ring
          rw [hval, hbt] at h
          linarith
        exact Or.inl ⟨hb, hc⟩
      · rcases le_or_gt 0 b with hb | hb_neg
        · exact Or.inl ⟨hb, hc⟩
        · right
          refine ⟨?_, fun h ↦ absurd h ha_pos.ne', fun _ ↦ hc_pos⟩
          let t : ℝ := -b / (2 * c)
          have ht : 0 < t := div_pos (by linarith) (by linarith)
          have h := hcop ![1, t] (fun i ↦ by fin_cases i <;> simp [ht.le])
          rw [IsSymmetric.homogForm_three_two hT] at h
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
          have hval : a * 1 ^ 3 + 3 * b * 1 ^ 2 * t + 3 * c * 1 * t ^ 2 + d * t ^ 3 =
              (4 * a * c - 3 * b ^ 2) / (4 * c) := by
            rw [← hd0]; dsimp only [t]; field_simp [hc_pos.ne']; ring
          rw [hval] at h
          have hquad : 0 ≤ 4 * a * c - 3 * b ^ 2 := by
            have := mul_nonneg h (show 0 ≤ 4 * c by linarith)
            rwa [div_mul_cancel₀ _ (by linarith)] at this
          have hdisc : disc32 T = c ^ 2 * (4 * a * c - 3 * b ^ 2) := by
            change 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 -
              6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 = _
            rw [← hd0]; ring
          rw [hdisc]
          positivity
    · rcases (IsSymmetric.isCopositive_three_two_iff hT ha_pos hd_pos).mp hcop with hbc | hdisc
      · exact Or.inl hbc
      · exact Or.inr ⟨hdisc, fun h ↦ absurd h ha_pos.ne', fun h ↦ absurd h hd_pos.ne'⟩
  · rintro ⟨ha, hd, ⟨hb, hc⟩ | ⟨hdisc, hab, hdc⟩⟩
    · intro x hx
      rw [IsSymmetric.homogForm_three_two hT]
      have hx0 : 0 ≤ x 0 := hx 0
      have hx1 : 0 ≤ x 1 := hx 1
      positivity
    · rcases eq_or_lt_of_le ha with ha0 | ha_pos <;> rcases eq_or_lt_of_le hd with hd0 | hd_pos
      · have hb : 0 < b := hab ha0.symm
        have hc : 0 < c := hdc hd0.symm
        intro x hx
        rw [IsSymmetric.homogForm_three_two hT]
        have hx0 : 0 ≤ x 0 := hx 0
        have hx1 : 0 ≤ x 1 := hx 1
        positivity
      · have hb : 0 < b := hab ha0.symm
        have hdisc_eq : disc32 T = b ^ 2 * (4 * b * d - 3 * c ^ 2) := by
          change 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 -
            6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 = _
          rw [← ha0]; ring
        have hquad : 0 ≤ 4 * b * d - 3 * c ^ 2 :=
          nonneg_of_mul_nonneg_right (hdisc_eq ▸ hdisc) (by positivity)
        intro x hx
        rw [IsSymmetric.homogForm_three_two hT]
        have hx0 : 0 ≤ x 0 := hx 0
        have hx1 : 0 ≤ x 1 := hx 1
        have hsq : a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3 =
            x 1 * ((2 * b * x 0 + c * x 1) ^ 2 * 3 + (4 * b * d - 3 * c ^ 2) * x 1 ^ 2) /
              (4 * b) := by
          rw [← ha0]; field_simp [hb.ne']; ring
        rw [hsq]
        positivity
      · have hc : 0 < c := hdc hd0.symm
        have hdisc_eq : disc32 T = c ^ 2 * (4 * a * c - 3 * b ^ 2) := by
          change 4 * a * c ^ 3 + 4 * b ^ 3 * d + a ^ 2 * d ^ 2 -
            6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 = _
          rw [← hd0]; ring
        have hquad : 0 ≤ 4 * a * c - 3 * b ^ 2 :=
          nonneg_of_mul_nonneg_right (hdisc_eq ▸ hdisc) (by positivity)
        intro x hx
        rw [IsSymmetric.homogForm_three_two hT]
        have hx0 : 0 ≤ x 0 := hx 0
        have hx1 : 0 ≤ x 1 := hx 1
        have hsq : a * x 0 ^ 3 + 3 * b * x 0 ^ 2 * x 1 + 3 * c * x 0 * x 1 ^ 2 + d * x 1 ^ 3 =
            x 0 * ((2 * c * x 1 + b * x 0) ^ 2 * 3 + (4 * a * c - 3 * b ^ 2) * x 0 ^ 2) /
              (4 * c) := by
          rw [← hd0]; field_simp [hc.ne']; ring
        rw [hsq]
        positivity
      · exact (IsSymmetric.isCopositive_three_two_iff hT ha_pos hd_pos).mpr (Or.inr hdisc)

/-- **Theorem 1.3 Part 1 (`\label{thm:13}`, `main.tex:194-195`, strictly copositive case)**:
A 3rd-order 2-dimensional symmetric tensor `T` is strictly copositive if and only if
`T ![0, 0, 0] > 0`, `T ![1, 1, 1] > 0`, and either `T ![0, 0, 1] ≥ 0 ∧ T ![0, 1, 1] ≥ 0` or
`disc32 T > 0`. -/
theorem IsSymmetric.isStrictlyCopositive_three_two_iff {T : CubicTensor 3 2 ℝ}
    (hT : T.IsSymmetric) :
    T.IsStrictlyCopositive ↔
      0 < T ![0, 0, 0] ∧ 0 < T ![1, 1, 1] ∧
        ((0 ≤ T ![0, 0, 1] ∧ 0 ≤ T ![0, 1, 1]) ∨ 0 < disc32 T) := by
  constructor
  · intro hscop
    have h0 : 0 < T ![0, 0, 0] := by
      have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦
        (by norm_num : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))
      have h := hscop ![1, 0] (fun i ↦ by fin_cases i <;> norm_num) hne
      rw [IsSymmetric.homogForm_three_two hT] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have h1 : 0 < T ![1, 1, 1] := by
      have hne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦
        (by norm_num : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (1 : Fin 2))
      have h := hscop ![0, 1] (fun i ↦ by fin_cases i <;> norm_num) hne
      rw [IsSymmetric.homogForm_three_two hT] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    refine ⟨h0, h1, (forall_nonneg_gen_cubic_pos_iff h0 h1).mp fun t ht ↦ ?_⟩
    have hne : (![t, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦
      (by norm_num : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (1 : Fin 2))
    have h := hscop ![t, 1] (fun i ↦ by fin_cases i <;> simp [ht]) hne
    rw [IsSymmetric.homogForm_three_two hT] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  · rintro ⟨h0, h1, hcond⟩ x hx hne
    have hpoly := (forall_nonneg_gen_cubic_pos_iff h0 h1).mpr hcond
    rw [IsSymmetric.homogForm_three_two hT]
    have hx0 : 0 ≤ x 0 := hx 0
    have hx1 : 0 ≤ x 1 := hx 1
    rcases eq_or_lt_of_le hx1 with hx1_eq | hx1_pos
    · have hx0_pos : 0 < x 0 := by
        rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_pos
        · exfalso
          apply hne
          ext i
          fin_cases i
          · exact hx0_eq.symm
          · exact hx1_eq.symm
        · exact hx0_pos
      rw [← hx1_eq]
      have : T ![0, 0, 0] * x 0 ^ 3 + 3 * T ![0, 0, 1] * x 0 ^ 2 * 0 +
          3 * T ![0, 1, 1] * x 0 * 0 ^ 2 + T ![1, 1, 1] * 0 ^ 3 =
          T ![0, 0, 0] * x 0 ^ 3 := by ring
      rw [this]
      positivity
    · have ht : 0 ≤ x 0 / x 1 := div_nonneg hx0 hx1_pos.le
      have hg := hpoly (x 0 / x 1) ht
      have hscale : T ![0, 0, 0] * x 0 ^ 3 + 3 * T ![0, 0, 1] * x 0 ^ 2 * x 1 +
          3 * T ![0, 1, 1] * x 0 * x 1 ^ 2 + T ![1, 1, 1] * x 1 ^ 3 =
          x 1 ^ 3 * (T ![0, 0, 0] * (x 0 / x 1) ^ 3 + 3 * T ![0, 0, 1] * (x 0 / x 1) ^ 2 +
            3 * T ![0, 1, 1] * (x 0 / x 1) + T ![1, 1, 1]) := by
        have hx1_ne : x 1 ≠ 0 := hx1_pos.ne'
        field_simp
      rw [hscale]
      exact mul_pos (pow_pos hx1_pos 3) hg

/-! ### Section 2: Lemma 2.1 (Quartic Copositivity Criteria) -/

/-- Normalized quartic discriminant `\Delta'(a, b, c)` from Lemma 2.1 (`main.tex:247`):
`(1 - 4 a c + 3 b²)³ - 27 (b + 2 a b c - b³ - c² - a²)²`. -/
def quarticDiscPrime (a b c : ℝ) : ℝ :=
  (1 - 4 * a * c + 3 * b ^ 2) ^ 3 - 27 * (b + 2 * a * b * c - b ^ 3 - c ^ 2 - a ^ 2) ^ 2

theorem quarticDiscPrime_def (a b c : ℝ) :
    quarticDiscPrime a b c =
      (1 - 4 * a * c + 3 * b ^ 2) ^ 3 -
        27 * (b + 2 * a * b * c - b ^ 3 - c ^ 2 - a ^ 2) ^ 2 := rfl

private lemma exists_quartic_param (b q : ℝ) :
    ∃ z₁ : ℝ, 0 ≤ z₁ ^ 2 - (6 * b - 6) ∧ z₁ * (z₁ ^ 2 - (6 * b - 6)) = -8 * q := by
  set m := max (0 : ℝ) (6 * b - 6)
  have hm0 : 0 ≤ m := le_max_left 0 (6 * b - 6)
  have hmb : 6 * b - 6 ≤ m := le_max_right 0 (6 * b - 6)
  set r₀ := Real.sqrt m
  have hr₀_nonneg : 0 ≤ r₀ := Real.sqrt_nonneg m
  have hr₀_sq : r₀ ^ 2 = m := Real.sq_sqrt hm0
  have hfr₀ : r₀ * (r₀ ^ 2 - (6 * b - 6)) = 0 := by
    rw [hr₀_sq]
    rcases le_total (6 * b - 6) 0 with hle | hge
    · have hm_eq : m = 0 := max_eq_left hle
      have hr₀_eq : r₀ = 0 := by dsimp [r₀]; rw [hm_eq, Real.sqrt_zero]
      rw [hr₀_eq, zero_mul]
    · have hm_eq : m = 6 * b - 6 := max_eq_right hge
      rw [hm_eq, sub_self, mul_zero]
  set R := r₀ + |8 * q| + 1
  have hr₀_le_R : r₀ ≤ R := by
    have : 0 ≤ |8 * q| := abs_nonneg (8 * q)
    dsimp [R]; linarith
  have hfR : |8 * q| ≤ R * (R ^ 2 - (6 * b - 6)) := by
    have hR_ge1 : 1 ≤ R := by
      have : 0 ≤ |8 * q| := abs_nonneg (8 * q)
      dsimp [R]; linarith
    have hR2 : 1 ≤ R ^ 2 - (6 * b - 6) := by
      have h1 : r₀ ^ 2 + 1 ≤ R ^ 2 := by
        have : 0 ≤ |8 * q| := abs_nonneg (8 * q)
        dsimp [R]; nlinarith
      linarith [hr₀_sq]
    have h2 : R * 1 ≤ R * (R ^ 2 - (6 * b - 6)) :=
      mul_le_mul_of_nonneg_left hR2 (by linarith)
    dsimp [R] at h2 ⊢
    linarith
  let f : ℝ → ℝ := fun z ↦ z * (z ^ 2 - (6 * b - 6))
  have hf_cont : Continuous f := by fun_prop
  rcases le_total 0 (-8 * q) with hq_nonneg | hq_nonpos
  · have hmem : -8 * q ∈ Set.Icc (f r₀) (f R) := by
      refine ⟨by dsimp [f]; linarith [hfr₀], ?_⟩
      dsimp [f]
      have : -8 * q ≤ |8 * q| := by
        rw [show (-8 * q : ℝ) = -(8 * q) by ring]
        exact neg_le_abs (8 * q)
      linarith [hfR]
    obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ :=
      intermediate_value_Icc hr₀_le_R hf_cont.continuousOn hmem
    refine ⟨z₁, ?_, hz₁_eq⟩
    have hz₁_ge : r₀ ≤ z₁ := hz₁_mem.1
    have : r₀ ^ 2 ≤ z₁ ^ 2 := by nlinarith
    linarith [hr₀_sq]
  · have h_le : -R ≤ -r₀ := neg_le_neg hr₀_le_R
    have hmem : -8 * q ∈ Set.Icc (f (-R)) (f (-r₀)) := by
      refine ⟨?_, by dsimp [f]; linarith [hfr₀]⟩
      dsimp [f]
      have : -|8 * q| ≤ -8 * q := by
        have h1 : 8 * q ≤ |8 * q| := le_abs_self (8 * q)
        linarith
      linarith [hfR]
    obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ :=
      intermediate_value_Icc h_le hf_cont.continuousOn hmem
    refine ⟨z₁, ?_, hz₁_eq⟩
    have hz₁_le : z₁ ≤ -r₀ := hz₁_mem.2
    have : r₀ ^ 2 ≤ z₁ ^ 2 := by nlinarith
    linarith [hr₀_sq]

/-- **Lemma 2.1 (`\label{lem:21}`, `main.tex:240-248`, univariate quartic polynomial form)**:
For `g(t) = t⁴ + 4 a t³ + 6 b t² + 4 c t + 1`, `g(t) ≥ 0` for all `t ≥ 0` if and only if one of the
following holds:
1. `quarticDiscPrime a b c ≤ 0` and `a + c > 0`;
2. `a ≥ 0`, `c ≥ 0`, and `1 + 3 b ≥ 0`;
3. `quarticDiscPrime a b c ≥ 0`, `|a - c| ≤ √(6 b + 2)`, and either `-1 ≤ 3 b ≤ 3` or
   (`b > 1` and `a + c ≥ -√(6 b - 2)`). -/
theorem forall_nonneg_quartic_nonneg_iff (a b c : ℝ) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 4 + 4 * a * t ^ 3 + 6 * b * t ^ 2 + 4 * c * t + 1) ↔
      (quarticDiscPrime a b c ≤ 0 ∧ 0 < a + c) ∨
        (0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ 1 + 3 * b) ∨
        (0 ≤ quarticDiscPrime a b c ∧ |a - c| ≤ Real.sqrt (6 * b + 2) ∧
          ((-1 ≤ 3 * b ∧ 3 * b ≤ 3) ∨ (1 < b ∧ -Real.sqrt (6 * b - 2) ≤ a + c))) := by
  set p := a + c
  set q := a - c
  obtain ⟨z₁, hu0, hz₁u⟩ := exists_quartic_param b q
  set u := z₁ ^ 2 - (6 * b - 6)
  have hu_nonneg : 0 ≤ u := hu0
  have hb_eq : b = (z₁ ^ 2 + 6 - u) / 6 := by dsimp [u]; ring
  have h6b_eq : 6 * b = z₁ ^ 2 + 6 - u := by dsimp [u]; ring
  set Z := z₁ ^ 2
  have hZ_nonneg : 0 ≤ Z := sq_nonneg z₁
  set s := Real.sqrt (Z + 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = z₁ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs_gt : |z₁| < s := by
    have : z₁ ^ 2 < s ^ 2 := by rw [hs_sq]; linarith
    have habs := sq_lt_sq.mp this
    rwa [abs_of_pos hs_pos] at habs
  set t₁ := (z₁ + s) / 2
  set t₂ := (-z₁ + s) / 2
  have ht₁_pos : 0 < t₁ := by
    dsimp [t₁]
    have : -s < z₁ := (abs_lt.mp hs_gt).1
    linarith
  have ht₂_pos : 0 < t₂ := by
    dsimp [t₂]
    have : z₁ < s := (abs_lt.mp hs_gt).2
    linarith
  set p₁ := s * (u - 8) / 8
  have hsos : ∀ t : ℝ,
      t ^ 4 + 4 * a * t ^ 3 + 6 * b * t ^ 2 + 4 * c * t + 1 =
        (t - t₁) ^ 2 * ((t - t₂) ^ 2 + u * t₂ * t / 2) + 2 * (p - p₁) * t * (t ^ 2 + 1) := by
    intro t
    have he_b : 6 * b - (z₁ ^ 2 + 6 - u) = 0 := by linarith [h6b_eq]
    have he_q : 8 * (a - c) + z₁ * u = 0 := by
      have : z₁ * u = -8 * q := hz₁u
      dsimp [q] at this
      linarith
    have he_s : s ^ 2 - (z₁ ^ 2 + 4) = 0 := by linarith [hs_sq]
    dsimp [t₁, t₂, p₁, p]
    linear_combination
      t ^ 2 * he_b + ((t ^ 3 - t) / 4) * he_q +
        (-s ^ 2 / 16 + s * (-t * u / 16 + t / 2) + t ^ 2 * u / 4 - 3 * t ^ 2 / 2 -
          t * u * z₁ / 16 + z₁ ^ 2 / 16 - 1 / 4) * he_s
  have hpoly_iff_p₁ :
      (∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 4 + 4 * a * t ^ 3 + 6 * b * t ^ 2 + 4 * c * t + 1) ↔
        p₁ ≤ p := by
    constructor
    · intro hall
      have h1 := hall t₁ ht₁_pos.le
      rw [hsos t₁] at h1
      have h2 : 0 ≤ 2 * (p - p₁) * t₁ * (t₁ ^ 2 + 1) := by linarith
      have h3 : 0 < 2 * t₁ * (t₁ ^ 2 + 1) := by positivity
      have h4 : 0 ≤ (p - p₁) * (2 * t₁ * (t₁ ^ 2 + 1)) := by linarith
      have h5 := nonneg_of_mul_nonneg_left h4 h3
      linarith
    · intro hp t ht
      rw [hsos t]
      have : 0 ≤ p - p₁ := sub_nonneg.mpr hp
      positivity
  rw [hpoly_iff_p₁]
  set P := p ^ 2
  set Q := q ^ 2
  set P₁ := (Z + 4) * (u - 8) ^ 2 / 64
  have hP₁_eq : p₁ ^ 2 = P₁ := by
    dsimp [p₁, P₁, Z]
    linear_combination ((u - 8) ^ 2 / 64) * hs_sq
  have hQ_eq : Q = Z * u ^ 2 / 64 := by
    have h1 : (z₁ * u) ^ 2 = (-8 * q) ^ 2 := by rw [hz₁u]
    dsimp [Q, Z]
    linarith
  have hQu_id : 64 * (Q - (6 * b + 2)) = (u - 8) * (Z * u + 8 * Z + 64) := by
    rw [hQ_eq, h6b_eq]
    dsimp [Z]; ring
  have hZu_pos : 0 < Z * u + 8 * Z + 64 := by positivity
  have hQ_le_iff_u : Q ≤ 6 * b + 2 ↔ u ≤ 8 := by
    constructor
    · intro hle
      have h1 : (u - 8) * (Z * u + 8 * Z + 64) ≤ 0 := by linarith [hQu_id]
      have h2 : u - 8 ≤ 0 := nonpos_of_mul_nonpos_left h1 hZu_pos
      linarith
    · intro hu8
      have h1 : (u - 8) * (Z * u + 8 * Z + 64) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hZu_pos.le
      linarith [hQu_id]
  have hp₁_nonpos_iff_u : p₁ ≤ 0 ↔ u ≤ 8 := by
    dsimp [p₁]
    constructor
    · intro hle
      have h1 : s * (u - 8) ≤ 0 := by linarith
      have h2 : u - 8 ≤ 0 := nonpos_of_mul_nonpos_right h1 hs_pos
      linarith
    · intro hu8
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith)) (by norm_num)
  set A₁ := (-Z ^ 2 - Z * (u ^ 2 + 4 * u + 64) / 2 + 32 * u - 128) / 16
  set Q₂ := ((32 * P + 16 * A₁) ^ 2 + Z * (4 * u - Z) ^ 3) / 1024
  have hdisc_factor : quarticDiscPrime a b c = (P₁ - P) * Q₂ := by
    have hPQ : quarticDiscPrime a b c =
        (1 - (P - Q) + 3 * b ^ 2) ^ 3 -
          27 * (b + b * (P - Q) / 2 - b ^ 3 - (P + Q) / 2) ^ 2 := by
      dsimp [quarticDiscPrime, P, Q, p, q]; ring
    rw [hPQ, hb_eq, hQ_eq]
    dsimp [P₁, Q₂, A₁, Z]
    ring
  have hQ₂_id2 : 256 * Q₂ =
      u * (2 * Z + u) ^ 3 + 16 * ((Z - 4 * u) * (Z + 14 * u) + 54 * u ^ 2) * (P₁ - P) +
        256 * (P₁ - P) ^ 2 := by
    dsimp [Q₂, A₁, P₁]; ring
  have hQ₂_id3 : 4096 * Q₂ =
      Z * u * (4 * Z ^ 2 * u + Z * u ^ 3 + 8 * Z * u ^ 2 + (8 * Z - 11 * u) ^ 2 + 135 * u ^ 2) +
        128 * Z * (2 * Z + u ^ 2 + 4 * u) * ((6 * b - 2) - P) +
        4096 * ((6 * b - 2) - P) ^ 2 := by
    rw [h6b_eq]
    dsimp [Q₂, A₁, Z]; ring
  have hQ₂_nonneg_of_P_le_P₁ : P ≤ P₁ → 0 ≤ Q₂ := by
    intro hle
    rcases le_or_gt (4 * u) Z with hZ4u | hZ4u
    · have h1 : 0 ≤ Z - 4 * u := by linarith
      have h2 : 0 ≤ P₁ - P := by linarith
      have h3 : 0 ≤ 256 * Q₂ := by rw [hQ₂_id2]; positivity
      linarith
    · have h1 : 0 ≤ 4 * u - Z := by linarith
      dsimp [Q₂]
      positivity
  have hQ₂_pos_of_Z_ge_4u_P_le_Q : 4 * u ≤ Z → P ≤ Q → 0 < Q₂ := by
    intro hZ4u hPQ
    set d := Z - 4 * u
    have hd : 0 ≤ d := sub_nonneg.mpr hZ4u
    have hZ_d : Z = 4 * u + d := by dsimp [d]; ring
    set R := 24 * u ^ 2 + 32 * d + 96 * u + 128
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have h1 : -(32 * P + 16 * A₁) = 32 * (Q - P) + d ^ 2 + 10 * u * d + R := by
      rw [hQ_eq]
      dsimp [A₁, R, d]
      ring
    have h2 : (d ^ 2 + 10 * u * d + R) ^ 2 ≤ (32 * P + 16 * A₁) ^ 2 := by
      have h3 : 0 ≤ 32 * (Q - P) := by linarith only [hPQ]
      have h4 : 0 ≤ d ^ 2 + 10 * u * d + R := by positivity
      have h5 : d ^ 2 + 10 * u * d + R ≤ -(32 * P + 16 * A₁) := by linarith only [h1, h3]
      have hsq : (d ^ 2 + 10 * u * d + R) ^ 2 ≤ (-(32 * P + 16 * A₁)) ^ 2 := by
        nlinarith only [h4, h5]
      linarith only [hsq, show (-(32 * P + 16 * A₁)) ^ 2 = (32 * P + 16 * A₁) ^ 2 by ring]
    have h3 : (d ^ 2 + 10 * u * d + R) ^ 2 + Z * (4 * u - Z) ^ 3 =
        16 * u * d ^ 3 + 2 * d ^ 2 * R + (10 * u * d + R) ^ 2 := by
      dsimp [d]; ring
    have h4 : 0 < 16 * u * d ^ 3 + 2 * d ^ 2 * R + (10 * u * d + R) ^ 2 := by positivity
    have h5 : 0 < (32 * P + 16 * A₁) ^ 2 + Z * (4 * u - Z) ^ 3 := by linarith only [h2, h3, h4]
    dsimp [Q₂]
    linarith only [h5]
  have h6b2_sub_P₁ : 64 * ((6 * b - 2) - P₁) =
      u * ((Z - u) * (16 - u) + u * (12 - u)) := by
    rw [h6b_eq]
    dsimp [P₁, Z]; ring
  constructor
  · intro hp
    rcases lt_or_ge 8 u with hu8 | hu8
    · have hp₁_pos : 0 < p₁ := by
        dsimp [p₁]
        exact div_pos (mul_pos hs_pos (by linarith)) (by norm_num)
      have hp_pos : 0 < p := hp₁_pos.trans_le hp
      have hP₁_le_P : P₁ ≤ P := by
        rw [← hP₁_eq]
        dsimp [P]
        nlinarith only [hp, hp₁_pos]
      rcases le_or_gt 0 Q₂ with hQ₂ | hQ₂
      · refine Or.inl ⟨?_, hp_pos⟩
        rw [hdisc_factor]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hP₁_le_P) hQ₂
      · refine Or.inr (Or.inl ?_)
        have hZ4u : 4 * u ≤ Z := by
          by_contra hlt
          push Not at hlt
          have hsub : 0 ≤ 4 * u - Z := sub_nonneg.mpr hlt.le
          have hnn : 0 ≤ Q₂ := by dsimp [Q₂]; positivity
          linarith only [hQ₂, hnn]
        have hQ_lt_P : Q < P := by
          by_contra hle
          push Not at hle
          have hpos := hQ₂_pos_of_Z_ge_4u_P_le_Q hZ4u hle
          linarith only [hQ₂, hpos]
        have h4ac : 0 < 4 * a * c := by
          have hid : 4 * a * c = P - Q := by dsimp [P, Q, p, q]; ring
          linarith only [hQ_lt_P, hid]
        have ha_pos : 0 ≤ a := by
          by_contra ha_neg
          push Not at ha_neg
          have hc_pos : 0 < c := by dsimp [p] at hp_pos; linarith only [ha_neg, hp_pos]
          have hneg : 4 * a * c < 0 := by nlinarith only [ha_neg, hc_pos]
          linarith only [h4ac, hneg]
        have hc_pos : 0 ≤ c := by
          by_contra hc_neg
          push Not at hc_neg
          have hnonpos : 4 * a * c ≤ 0 := by nlinarith only [ha_pos, hc_neg]
          linarith only [h4ac, hnonpos]
        have h13b : 0 ≤ 1 + 3 * b := by
          have hid : 2 * (1 + 3 * b) = Z + 8 - u := by
            have h6 : 6 * b = Z + 6 - u := h6b_eq
            linarith only [h6]
          linarith only [hid, hZ4u, hu8]
        exact ⟨ha_pos, hc_pos, h13b⟩
    · have hQ_le : Q ≤ 6 * b + 2 := hQ_le_iff_u.mpr hu8
      have h6b2_nonneg : 0 ≤ 6 * b + 2 := le_trans (sq_nonneg q) hQ_le
      have h3b_ge : -1 ≤ 3 * b := by linarith only [h6b2_nonneg]
      have habs_le : |a - c| ≤ Real.sqrt (6 * b + 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hQ_le
      rcases lt_or_ge 0 p with hp_pos | hp_nonpos
      · rcases le_or_gt (quarticDiscPrime a b c) 0 with hdisc | hdisc
        · exact Or.inl ⟨hdisc, hp_pos⟩
        · refine Or.inr (Or.inr ⟨hdisc.le, habs_le, ?_⟩)
          rcases le_or_gt (3 * b) 3 with h3b | h3b
          · exact Or.inl ⟨h3b_ge, h3b⟩
          · refine Or.inr ⟨by linarith only [h3b], ?_⟩
            have hsqrt_nn : 0 ≤ Real.sqrt (6 * b - 2) := Real.sqrt_nonneg (6 * b - 2)
            linarith only [hp_pos, hsqrt_nn]
      · have hp₁_le_0 : p₁ ≤ 0 := hp₁_nonpos_iff_u.mpr hu8
        have hP_le_P₁ : P ≤ P₁ := by
          rw [← hP₁_eq]
          dsimp [P]
          nlinarith only [hp, hp_nonpos, hp₁_le_0]
        have hdisc_nonneg : 0 ≤ quarticDiscPrime a b c := by
          rw [hdisc_factor]
          exact mul_nonneg (sub_nonneg.mpr hP_le_P₁) (hQ₂_nonneg_of_P_le_P₁ hP_le_P₁)
        refine Or.inr (Or.inr ⟨hdisc_nonneg, habs_le, ?_⟩)
        rcases le_or_gt (3 * b) 3 with h3b | h3b
        · exact Or.inl ⟨h3b_ge, h3b⟩
        · refine Or.inr ⟨by linarith only [h3b], ?_⟩
          have hZu : u ≤ Z := by
            have h6 : 6 * b = Z + 6 - u := h6b_eq
            linarith only [h6, h3b]
          have hP₁_le_6b2 : P₁ ≤ 6 * b - 2 := by
            have h1 : 0 ≤ Z - u := sub_nonneg.mpr hZu
            have h2 : 0 ≤ 16 - u := by linarith only [hu8]
            have h3 : 0 ≤ 12 - u := by linarith only [hu8]
            have h4 : 0 ≤ u * ((Z - u) * (16 - u) + u * (12 - u)) := by positivity
            linarith only [h6b2_sub_P₁, h4]
          have hP_le_6b2 : P ≤ 6 * b - 2 := hP_le_P₁.trans hP₁_le_6b2
          have habs_p : |p| ≤ Real.sqrt (6 * b - 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt hP_le_6b2
          have hneg_le : -p ≤ |p| := neg_le_abs p
          linarith only [habs_p, hneg_le]
  · rintro (⟨hdisc, hp_pos⟩ | ⟨ha0, hc0, h3b⟩ | ⟨hdisc, habs_le, h3b_cases⟩)
    · rcases le_or_gt u 8 with hu8 | hu8
      · exact (hp₁_nonpos_iff_u.mpr hu8).trans hp_pos.le
      · have hp₁_pos : 0 < p₁ := by
          dsimp [p₁]
          exact div_pos (mul_pos hs_pos (by linarith only [hu8])) (by norm_num)
        by_contra hlt
        push Not at hlt
        have hP_lt_P₁ : P < P₁ := by
          rw [← hP₁_eq]
          dsimp [P]
          nlinarith only [hp_pos, hlt, hp₁_pos]
        have hQ₂_pos : 0 < Q₂ := by
          rcases le_or_gt (4 * u) Z with hZ4u | hZ4u
          · have h1 : 0 ≤ Z - 4 * u := sub_nonneg.mpr hZ4u
            have h2 : 0 < P₁ - P := sub_pos.mpr hP_lt_P₁
            have h3 : 0 < 256 * Q₂ := by rw [hQ₂_id2]; positivity
            linarith only [h3]
          · rcases eq_or_lt_of_le hZ_nonneg with hZ0 | hZ_pos
            · have hA₁0 : 32 * P + 16 * A₁ = 32 * (P + u - 4) := by
                dsimp [A₁]; rw [← hZ0]; ring
              have hpos : 0 < 32 * P + 16 * A₁ := by
                rw [hA₁0]
                have hP_nn : 0 ≤ P := sq_nonneg p
                linarith only [hP_nn, hu8]
              dsimp [Q₂]
              rw [← hZ0, zero_mul, add_zero]
              positivity
            · have h4uZ : 0 < 4 * u - Z := sub_pos.mpr hZ4u
              dsimp [Q₂]
              positivity
        have hdisc_pos : 0 < quarticDiscPrime a b c := by
          rw [hdisc_factor]
          exact mul_pos (sub_pos.mpr hP_lt_P₁) hQ₂_pos
        linarith only [hdisc, hdisc_pos]
    · rw [← hpoly_iff_p₁]
      intro t ht
      have hid : t ^ 4 + 4 * a * t ^ 3 + 6 * b * t ^ 2 + 4 * c * t + 1 =
          (t ^ 2 - 1) ^ 2 + 2 * (1 + 3 * b) * t ^ 2 + 4 * a * t ^ 3 + 4 * c * t := by ring
      rw [hid]
      positivity
    · have h6b2_nonneg : 0 ≤ 6 * b + 2 := by
        rcases h3b_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith only [h1]
      have hQ_le : Q ≤ 6 * b + 2 := by
        have h1 : |a - c| ^ 2 ≤ (Real.sqrt (6 * b + 2)) ^ 2 :=
           pow_le_pow_left₀ (abs_nonneg (a - c)) habs_le 2
        rwa [sq_abs, Real.sq_sqrt h6b2_nonneg] at h1
      have hu8 : u ≤ 8 := hQ_le_iff_u.mp hQ_le
      have hp₁_le_0 : p₁ ≤ 0 := hp₁_nonpos_iff_u.mpr hu8
      by_contra hlt
      push Not at hlt
      have hp_neg : p < 0 := hlt.trans_le hp₁_le_0
      have hP₁_lt_P : P₁ < P := by
        rw [← hP₁_eq]
        dsimp [P]
        nlinarith only [hlt, hp₁_le_0, hp_neg]
      have hQ₂_pos : 0 < Q₂ := by
        rcases h3b_cases with ⟨_, h3b_le⟩ | ⟨hb1, hp_ge⟩
        · have hZu : Z ≤ u := by
            have h6 : 6 * b = Z + 6 - u := h6b_eq
            linarith only [h6, h3b_le]
          rcases eq_or_lt_of_le hZ_nonneg with hZ0 | hZ_pos
          · have hP₁_z0 : P₁ = (u - 8) ^ 2 / 16 := by
              dsimp [P₁]; rw [← hZ0]; ring
            have hP₁_ge : 4 - u ≤ P₁ := by
              rw [hP₁_z0]
              have hu_sq : 0 ≤ u ^ 2 := sq_nonneg u
              linarith only [hu_sq]
            have hP_gt : 4 - u < P := hP₁_ge.trans_lt hP₁_lt_P
            have hA₁0 : 32 * P + 16 * A₁ = 32 * (P - (4 - u)) := by
              dsimp [A₁]; rw [← hZ0]; ring
            have hpos : 0 < 32 * P + 16 * A₁ := by rw [hA₁0]; linarith only [hP_gt]
            dsimp [Q₂]
            rw [← hZ0, zero_mul, add_zero]
            positivity
          · have h4uZ : 0 < 4 * u - Z := by linarith only [hZu, hZ_pos]
            dsimp [Q₂]
            positivity
        · have h6b2_pos : 0 < 6 * b - 2 := by linarith only [hb1]
          have hP_le_6b2 : P ≤ 6 * b - 2 := by
            have h1 : 0 ≤ -p := by linarith only [hp_neg]
            have h2 : -p ≤ Real.sqrt (6 * b - 2) := by linarith only [hp_ge]
            have h3 : (-p) ^ 2 ≤ (Real.sqrt (6 * b - 2)) ^ 2 :=
              pow_le_pow_left₀ h1 h2 2
            rw [neg_sq, Real.sq_sqrt h6b2_pos.le] at h3
            exact h3
          have hZ_pos : 0 < Z := by
            have h6 : 6 * b = Z + 6 - u := h6b_eq
            linarith only [h6, hb1, hu_nonneg]
          have hdiff_ge : 0 ≤ (6 * b - 2) - P := sub_nonneg.mpr hP_le_6b2
          rcases eq_or_lt_of_le hdiff_ge with hdiff_eq | hdiff_pos
          · have hu_pos : 0 < u := by
              rcases eq_or_lt_of_le hu_nonneg with hu0_eq | hu_pos
              · exfalso
                have hP₁_u0 : P₁ = 6 * b - 2 := by
                  rw [h6b_eq]; dsimp [P₁]; rw [← hu0_eq]; ring
                linarith only [hP₁_lt_P, hP_le_6b2, hP₁_u0]
              · exact hu_pos
            have h1 : 0 < 4096 * Q₂ := by rw [hQ₂_id3]; positivity
            linarith only [h1]
          · have h1 : 0 < 4096 * Q₂ := by rw [hQ₂_id3]; positivity
            linarith only [h1]
      have hdisc_neg : quarticDiscPrime a b c < 0 := by
        rw [hdisc_factor]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hP₁_lt_P) hQ₂_pos
      linarith only [hdisc, hdisc_neg]

/-- Bridge between copositivity of a unit-diagonal 4th-order 2-dimensional symmetric tensor and
nonnegativity of `t⁴ + 4 a t³ + 6 b t² + 4 c t + 1` on `[0, ∞)` (`main.tex:231-241`). -/
theorem IsSymmetric.isCopositive_four_two_unit_iff_quartic {T : CubicTensor 4 2 ℝ}
    (hT : T.IsSymmetric) (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1) :
    T.IsCopositive ↔
      ∀ t : ℝ, 0 ≤ t →
        0 ≤ t ^ 4 + 4 * T ![0, 0, 0, 1] * t ^ 3 + 6 * T ![0, 0, 1, 1] * t ^ 2 +
          4 * T ![0, 1, 1, 1] * t + 1 := by
  constructor
  · intro hcop t ht
    have h := hcop ![t, 1] fun i ↦ by fin_cases i <;> simp [ht]
    rw [IsSymmetric.homogForm_four_two hT, h0, h1] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  · intro hpoly x hx
    rw [IsSymmetric.homogForm_four_two hT, h0, h1]
    have hx0 : 0 ≤ x 0 := hx 0
    have hx1 : 0 ≤ x 1 := hx 1
    rcases eq_or_lt_of_le hx1 with hx1_eq | hx1_pos
    · rw [← hx1_eq]
      have : 1 * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * 0 +
          6 * T ![0, 0, 1, 1] * x 0 ^ 2 * 0 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * 0 ^ 3 +
          1 * 0 ^ 4 = x 0 ^ 4 := by ring
      rw [this]
      positivity
    · have ht : 0 ≤ x 0 / x 1 := div_nonneg hx0 hx1_pos.le
      have hg := hpoly (x 0 / x 1) ht
      have hscale : 1 * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
          6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
          1 * x 1 ^ 4 =
          x 1 ^ 4 * ((x 0 / x 1) ^ 4 + 4 * T ![0, 0, 0, 1] * (x 0 / x 1) ^ 3 +
            6 * T ![0, 0, 1, 1] * (x 0 / x 1) ^ 2 + 4 * T ![0, 1, 1, 1] * (x 0 / x 1) + 1) := by
        have hx1_ne : x 1 ≠ 0 := hx1_pos.ne'
        field_simp
      rw [hscale]
      exact mul_nonneg (pow_nonneg hx1 4) hg

/-- **Lemma 2.1 (`\label{lem:21}`, `main.tex:240-248`)**:
Let `T` be a 4th-order 2-dimensional symmetric tensor with `T ![0, 0, 0, 0] = 1` and
`T ![1, 1, 1, 1] = 1`, and let `a = T ![0, 0, 0, 1]`, `b = T ![0, 0, 1, 1]`,
`c = T ![0, 1, 1, 1]`. Then `T` is copositive if and only if one of conditions (1), (2), or (3)
holds. -/
theorem IsSymmetric.isCopositive_four_two_unit_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1) :
    T.IsCopositive ↔
      (quarticDiscPrime (T ![0, 0, 0, 1]) (T ![0, 0, 1, 1]) (T ![0, 1, 1, 1]) ≤ 0 ∧
        0 < T ![0, 0, 0, 1] + T ![0, 1, 1, 1]) ∨
      (0 ≤ T ![0, 0, 0, 1] ∧ 0 ≤ T ![0, 1, 1, 1] ∧ 0 ≤ 1 + 3 * T ![0, 0, 1, 1]) ∨
      (0 ≤ quarticDiscPrime (T ![0, 0, 0, 1]) (T ![0, 0, 1, 1]) (T ![0, 1, 1, 1]) ∧
        |T ![0, 0, 0, 1] - T ![0, 1, 1, 1]| ≤ Real.sqrt (6 * T ![0, 0, 1, 1] + 2) ∧
        ((-1 ≤ 3 * T ![0, 0, 1, 1] ∧ 3 * T ![0, 0, 1, 1] ≤ 3) ∨
          (1 < T ![0, 0, 1, 1] ∧
            -Real.sqrt (6 * T ![0, 0, 1, 1] - 2) ≤ T ![0, 0, 0, 1] + T ![0, 1, 1, 1]))) := by
  rw [IsSymmetric.isCopositive_four_two_unit_iff_quartic hT h0 h1,
    forall_nonneg_quartic_nonneg_iff]

end Papers.arxiv_2312_01683
