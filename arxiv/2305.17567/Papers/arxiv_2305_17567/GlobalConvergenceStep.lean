module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzi Amy Guo, Donghao Ying, Javad Lavaei,
   Zuo-Jun Max Shen, "No-Regret Learning in Dynamic Competition with Reference Effects Under
   Logit Demand", arXiv:2305.17567 (v1), https://arxiv.org/abs/2305.17567v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17567/README.md.
-/

public import Papers.arxiv_2305_17567.LyapunovH

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Convergence of OPGA — Single-Step Weighted $\ell_1$ & Boundary Bounds

This module provides the single-step projection sign-preservation bounds, weighted $\ell_1$
contraction/jump bounds, and boundary gradient-gap estimates used in **Part 1** of the proof of
**Theorem 4.1** of Guo, Ying, Lavaei, and Shen
(`arXiv:2305.17567v1`, `appendix/appendix_C.tex:1-320`).

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.coordWeightedDist_opgaNextPrice_le_of_same_sign`:
  Single-coordinate weighted $\ell_1$ contraction when `Real.sign` is preserved (`eq: L_improve_0`).
- `Papers.arxiv_2305_17567.DuopolyMarket.weightedL1Dist_opgaNextPrice_le_of_same_sign`:
  Single-step weighted $\ell_1$ descent when neither coordinate crosses $p_i^{\star\star}$.
- `Papers.arxiv_2305_17567.DuopolyMarket.weightedL1Dist_opgaNextPrice_le_of_sign_ne_both`:
  Single-step weighted $\ell_1$ contraction when both coordinates cross $p_i^{\star\star}$
  (`appendix/appendix_C.tex:118`).
- `Papers.arxiv_2305_17567.DuopolyMarket.signGrad_ge_boundary_sub`:
  Boundary comparison estimate along $p_{-i} = p_{-i}^{\star\star}$.
- `Papers.arxiv_2305_17567.DuopolyMarket.signGrad_sub_ge_price_sub_div`:
  Quantitative inverse-price separation lower bound.
- `Papers.arxiv_2305_17567.DuopolyMarket.exists_boundary_grad_gap_quad1`,
  `DuopolyMarket.exists_boundary_grad_gap_quad3`:
  Positive boundary gradient gaps on $p_L = p_L^{\star\star}$ (`appendix/appendix_C.tex:220, 270`).

## Source correspondence

- Appendix C (`appendix/appendix_C.tex:61-86, 118, 156, 220, 270, 288`): Single-step weighted
  $\ell_1$ bounds (`eq: L_improve_0`), sign-change bounds,
  and boundary gradient gaps.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section ProjectionAndSign

private theorem real_sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private theorem abs_sub_le_abs_sub_of_sign_ne {y x1 x2 : ℝ}
    (h : Real.sign (y - x1) ≠ Real.sign (y - x2)) : |y - x2| ≤ |x2 - x1| := by
  rcases lt_trichotomy (y - x1) 0 with h1 | h1 | h1
  · rcases lt_trichotomy (y - x2) 0 with h2 | h2 | h2
    · exact absurd ((Real.sign_of_neg h1).trans (Real.sign_of_neg h2).symm) h
    · rw [h2, abs_zero]
      exact abs_nonneg _
    · rw [abs_of_pos h2, abs_of_neg (by linarith : x2 - x1 < 0)]
      linarith
  · rw [sub_eq_zero.mp h1, abs_sub_comm]
  · rcases lt_trichotomy (y - x2) 0 with h2 | h2 | h2
    · rw [abs_of_neg h2, abs_of_pos (by linarith : 0 < x2 - x1)]
      linarith
    · rw [h2, abs_zero]
      exact abs_nonneg _
    · exact absurd ((Real.sign_of_pos h1).trans (Real.sign_of_pos h2).symm) h

private theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h]
    norm_num
  · simp
  · rw [Real.sign_of_pos h]
    norm_num

private theorem neg_of_sign_eq_neg_one {x : ℝ} (h : Real.sign x = -1) : x < 0 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact hlt
  · simp at h
  · rw [Real.sign_of_pos hgt] at h
    norm_num at h

private theorem pos_of_sign_eq_one {x : ℝ} (h : Real.sign x = 1) : 0 < x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt] at h
    norm_num at h
  · simp at h
  · exact hgt

end ProjectionAndSign

section SingleStepWeightedL1

variable (m : DuopolyMarket)

/-- Coordinate weighted distance $|p_i^{\star\star} - p_i| / (b_i + c_i)$. -/
noncomputable def coordWeightedDist (i : Firm) (p : PriceVec) : ℝ :=
  |m.sne i - p i| / (m.b i + m.c i)

/-- Definitional equality for `coordWeightedDist`. -/
theorem coordWeightedDist_def (i : Firm) (p : PriceVec) :
    m.coordWeightedDist i p = |m.sne i - p i| / (m.b i + m.c i) := by
  rfl

/-- Non-negativity of `coordWeightedDist`. -/
theorem coordWeightedDist_nonneg (i : Firm) (p : PriceVec) :
    0 ≤ m.coordWeightedDist i p := by
  rw [coordWeightedDist_def]
  have hβ := m.beta_pos i
  positivity

/-- Decomposition of `weightedL1Dist` into firm `i` and firm `i.other`. -/
theorem weightedL1Dist_eq_self_add_other (i : Firm) (p : PriceVec) :
    m.weightedL1Dist p =
      m.coordWeightedDist i p + m.coordWeightedDist i.other p := by
  rw [weightedL1Dist_def]
  cases i <;> simp [coordWeightedDist_def, add_comm]

/-- Single-coordinate weighted distance contraction when `Real.sign` is preserved across an OPGA
step. -/
theorem coordWeightedDist_opgaNextPrice_le_of_same_sign (hsne : m.sne ∈ m.priceBox)
    (i : Firm) {eta : ℝ} (heta : 0 ≤ eta) {p r : PriceVec}
    (hsame : Real.sign (m.sne i - m.opgaNextPrice eta p r i) = Real.sign (m.sne i - p i)) :
    m.coordWeightedDist i (m.opgaNextPrice eta p r) ≤
      m.coordWeightedDist i p - eta * (m.signGrad i p - m.lrConst * ‖r - p‖) := by
  rcases lt_trichotomy (m.sne i) (p i) with hgt | heq | hlt
  · have hβ : 0 < m.b i + m.c i := m.beta_pos i
    set z := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r)
    have hproj_le : |m.sne i - m.opgaNextPrice eta p r i| ≤ |m.sne i - z| := by
      rw [opgaNextPrice_apply, abs_sub_comm (m.sne i), abs_sub_comm (m.sne i)]
      exact m.abs_projPrice_sub_le_of_mem (hsne i)
    have hsign_p : Real.sign (m.sne i - p i) = -1 := Real.sign_of_neg (sub_neg.mpr hgt)
    have hproj_gt : m.sne i < m.projPrice z := by
      have hneg := neg_of_sign_eq_neg_one (hsame.trans hsign_p)
      rw [opgaNextPrice_apply] at hneg
      linarith
    have hz_gt : m.sne i < z := by
      have hpmin_le : m.pMin ≤ m.sne i := (hsne i).1
      rcases le_total z m.pMin with hz1 | hz1
      · rw [m.projPrice_of_le_left hz1] at hproj_gt
        linarith
      · rcases le_total m.pMax z with hz2 | hz2
        · rw [m.projPrice_of_right_le hz2] at hproj_gt
          linarith
        · rw [m.projPrice_of_mem ⟨hz1, hz2⟩] at hproj_gt
          exact hproj_gt
    have hsign_z : Real.sign (m.sne i - z) = Real.sign (m.sne i - p i) :=
      (Real.sign_of_neg (sub_neg.mpr hz_gt)).trans hsign_p.symm
    have hz_eq : |m.sne i - z| =
        |m.sne i - p i| -
          eta * (m.b i + m.c i) * (Real.sign (m.sne i - p i) * m.scaledGrad i p r) := by
      rw [← real_sign_mul_self, hsign_z, ← real_sign_mul_self (m.sne i - p i)]
      simp only [z]
      ring
    have hlip : Real.sign (m.sne i - p i) * m.scaledGrad i p p - m.lrConst * ‖r - p‖ ≤
        Real.sign (m.sne i - p i) * m.scaledGrad i p r := by
      have hdiff : |Real.sign (m.sne i - p i) * m.scaledGrad i p r -
          Real.sign (m.sne i - p i) * m.scaledGrad i p p| ≤ m.lrConst * ‖r - p‖ := by
        rw [← mul_sub, abs_mul]
        calc
          |Real.sign (m.sne i - p i)| * |m.scaledGrad i p r - m.scaledGrad i p p|
              ≤ 1 * (m.lrConst * ‖r - p‖) :=
            mul_le_mul (abs_sign_le_one _) (m.abs_scaledGrad_sub_scaledGrad_ref_le i p r p)
              (abs_nonneg _) zero_le_one
          _ = m.lrConst * ‖r - p‖ := one_mul _
      linarith [(abs_le.mp hdiff).1]
    simp only [coordWeightedDist_def, signGrad_def]
    rw [div_le_iff₀ hβ]
    have hmul_lip : eta * (m.b i + m.c i) *
        (Real.sign (m.sne i - p i) * m.scaledGrad i p p - m.lrConst * ‖r - p‖) ≤
        eta * (m.b i + m.c i) * (Real.sign (m.sne i - p i) * m.scaledGrad i p r) :=
      mul_le_mul_of_nonneg_left hlip (mul_nonneg heta hβ.le)
    calc
      |m.sne i - m.opgaNextPrice eta p r i|
          ≤ |m.sne i - p i| -
              eta * (m.b i + m.c i) * (Real.sign (m.sne i - p i) * m.scaledGrad i p r) :=
            hproj_le.trans_eq hz_eq
      _ ≤ |m.sne i - p i| -
            eta * (m.b i + m.c i) *
              (Real.sign (m.sne i - p i) * m.scaledGrad i p p - m.lrConst * ‖r - p‖) := by
            linarith
      _ = (|m.sne i - p i| / (m.b i + m.c i) -
            eta * (Real.sign (m.sne i - p i) * m.scaledGrad i p p - m.lrConst * ‖r - p‖)) *
            (m.b i + m.c i) := by
            field_simp [hβ.ne']
  · have hnext_eq : m.opgaNextPrice eta p r i = m.sne i := by
      have h0 : Real.sign (m.sne i - m.opgaNextPrice eta p r i) = 0 := by
        simpa [heq] using hsame
      exact (sub_eq_zero.mp (Real.sign_eq_zero_iff.mp h0)).symm
    simp only [coordWeightedDist_def, signGrad_def, hnext_eq, ← heq, sub_self, abs_zero, zero_div,
      Real.sign_zero, zero_mul, zero_sub, mul_neg, neg_neg]
    exact mul_nonneg heta (mul_nonneg m.lrConst_pos.le (norm_nonneg _))
  · have hβ : 0 < m.b i + m.c i := m.beta_pos i
    set z := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r)
    have hproj_le : |m.sne i - m.opgaNextPrice eta p r i| ≤ |m.sne i - z| := by
      rw [opgaNextPrice_apply, abs_sub_comm (m.sne i), abs_sub_comm (m.sne i)]
      exact m.abs_projPrice_sub_le_of_mem (hsne i)
    have hsign_p : Real.sign (m.sne i - p i) = 1 := Real.sign_of_pos (sub_pos.mpr hlt)
    have hproj_lt : m.projPrice z < m.sne i := by
      have hpos := pos_of_sign_eq_one (hsame.trans hsign_p)
      rw [opgaNextPrice_apply] at hpos
      linarith
    have hz_lt : z < m.sne i := by
      have hsne_le : m.sne i ≤ m.pMax := (hsne i).2
      rcases le_total m.pMax z with hz2 | hz2
      · rw [m.projPrice_of_right_le hz2] at hproj_lt
        linarith
      · rcases le_total z m.pMin with hz1 | hz1
        · rw [m.projPrice_of_le_left hz1] at hproj_lt
          linarith
        · rw [m.projPrice_of_mem ⟨hz1, hz2⟩] at hproj_lt
          exact hproj_lt
    have hsign_z : Real.sign (m.sne i - z) = Real.sign (m.sne i - p i) :=
      (Real.sign_of_pos (sub_pos.mpr hz_lt)).trans hsign_p.symm
    have hz_eq : |m.sne i - z| =
        |m.sne i - p i| -
          eta * (m.b i + m.c i) * (Real.sign (m.sne i - p i) * m.scaledGrad i p r) := by
      rw [← real_sign_mul_self, hsign_z, ← real_sign_mul_self (m.sne i - p i)]
      simp only [z]
      ring
    have hlip : Real.sign (m.sne i - p i) * m.scaledGrad i p p - m.lrConst * ‖r - p‖ ≤
        Real.sign (m.sne i - p i) * m.scaledGrad i p r := by
      have hdiff : |Real.sign (m.sne i - p i) * m.scaledGrad i p r -
          Real.sign (m.sne i - p i) * m.scaledGrad i p p| ≤ m.lrConst * ‖r - p‖ := by
        rw [← mul_sub, abs_mul]
        calc
          |Real.sign (m.sne i - p i)| * |m.scaledGrad i p r - m.scaledGrad i p p|
              ≤ 1 * (m.lrConst * ‖r - p‖) :=
            mul_le_mul (abs_sign_le_one _) (m.abs_scaledGrad_sub_scaledGrad_ref_le i p r p)
              (abs_nonneg _) zero_le_one
          _ = m.lrConst * ‖r - p‖ := one_mul _
      linarith [(abs_le.mp hdiff).1]
    simp only [coordWeightedDist_def, signGrad_def]
    rw [div_le_iff₀ hβ]
    have hmul_lip : eta * (m.b i + m.c i) *
        (Real.sign (m.sne i - p i) * m.scaledGrad i p p - m.lrConst * ‖r - p‖) ≤
        eta * (m.b i + m.c i) * (Real.sign (m.sne i - p i) * m.scaledGrad i p r) :=
      mul_le_mul_of_nonneg_left hlip (mul_nonneg heta hβ.le)
    calc
      |m.sne i - m.opgaNextPrice eta p r i|
          ≤ |m.sne i - p i| -
              eta * (m.b i + m.c i) * (Real.sign (m.sne i - p i) * m.scaledGrad i p r) :=
            hproj_le.trans_eq hz_eq
      _ ≤ |m.sne i - p i| -
            eta * (m.b i + m.c i) *
              (Real.sign (m.sne i - p i) * m.scaledGrad i p p - m.lrConst * ‖r - p‖) := by
            linarith
      _ = (|m.sne i - p i| / (m.b i + m.c i) -
            eta * (Real.sign (m.sne i - p i) * m.scaledGrad i p p - m.lrConst * ‖r - p‖)) *
            (m.b i + m.c i) := by
            field_simp [hβ.ne']

/-- When coordinate `i` changes sign across an OPGA step, its weighted distance after the step
is bounded by `eta * m.mgBound`. -/
theorem coordWeightedDist_opgaNextPrice_le_of_sign_ne (i : Firm) {eta : ℝ} (heta : 0 ≤ eta)
    {p r : PriceVec} (hp : p ∈ m.priceBox)
    (hne : Real.sign (m.sne i - m.opgaNextPrice eta p r i) ≠ Real.sign (m.sne i - p i)) :
    m.coordWeightedDist i (m.opgaNextPrice eta p r) ≤ eta * m.mgBound := by
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have h1 : |m.sne i - m.opgaNextPrice eta p r i| ≤
      |m.opgaNextPrice eta p r i - p i| :=
    abs_sub_le_abs_sub_of_sign_ne hne.symm
  have h2 : |m.opgaNextPrice eta p r i - p i| ≤
      |eta * ((m.b i + m.c i) * m.scaledGrad i p r)| := by
    rw [opgaNextPrice_apply]
    simpa using m.abs_projPrice_sub_le_of_mem (hp i)
      (x := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r))
  have h3 : |eta * ((m.b i + m.c i) * m.scaledGrad i p r)| ≤
      eta * (m.b i + m.c i) * m.mgBound := by
    rw [abs_mul, abs_mul, abs_of_nonneg heta, abs_of_pos hβ]
    have hg := m.abs_scaledGrad_le_mgBound i hp r
    nlinarith [mul_nonneg heta hβ.le]
  simp only [coordWeightedDist_def]
  rw [div_le_iff₀ hβ]
  linarith

/-- If coordinate `i` changes sign across an OPGA step from `p ∈ m.priceBox`, then
`-m.lrConst * ‖r - p‖ ≤ m.signGrad i p`. -/
theorem signGrad_ge_neg_lrConst_of_sign_ne (i : Firm) {eta : ℝ} (heta : 0 ≤ eta)
    {p r : PriceVec} (hp : p ∈ m.priceBox)
    (hne : Real.sign (m.sne i - m.opgaNextPrice eta p r i) ≠ Real.sign (m.sne i - p i)) :
    -m.lrConst * ‖r - p‖ ≤ m.signGrad i p := by
  by_contra hlt
  push Not at hlt
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have hlip := abs_le.mp (m.abs_scaledGrad_sub_scaledGrad_ref_le i p r p)
  set z := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r)
  rcases lt_trichotomy (m.sne i) (p i) with hgt | heq | hlt_p
  · have hneg : m.sne i - p i < 0 := sub_neg.mpr hgt
    rw [signGrad_def, Real.sign_of_neg hneg] at hlt
    have hgrad_pos : 0 < m.scaledGrad i p r := by linarith [hlip.1]
    have hp_le_z : p i ≤ z := by
      have : 0 ≤ eta * ((m.b i + m.c i) * m.scaledGrad i p r) := by positivity
      linarith [show z = p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r) from rfl]
    have hp_le_proj : p i ≤ m.projPrice z := by
      have hp_min : m.pMin ≤ z := (hp i).1.trans hp_le_z
      rcases le_total m.pMax z with hz2 | hz2
      · rw [m.projPrice_of_right_le hz2]
        exact (hp i).2
      · rw [m.projPrice_of_mem ⟨hp_min, hz2⟩]
        exact hp_le_z
    have hsame : Real.sign (m.sne i - m.opgaNextPrice eta p r i) =
        Real.sign (m.sne i - p i) := by
      rw [opgaNextPrice_apply, Real.sign_of_neg (sub_neg.mpr (hgt.trans_le hp_le_proj)),
        Real.sign_of_neg hneg]
    exact hne hsame
  · rw [signGrad_def, ← heq, sub_self, Real.sign_zero, zero_mul] at hlt
    have hnn : 0 ≤ m.lrConst * ‖r - p‖ := mul_nonneg m.lrConst_pos.le (norm_nonneg _)
    linarith
  · have hpos : 0 < m.sne i - p i := sub_pos.mpr hlt_p
    rw [signGrad_def, Real.sign_of_pos hpos] at hlt
    have hgrad_neg : m.scaledGrad i p r < 0 := by linarith [hlip.2]
    have hz_le_p : z ≤ p i := by
      have : eta * ((m.b i + m.c i) * m.scaledGrad i p r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos heta (mul_nonpos_of_nonneg_of_nonpos hβ.le hgrad_neg.le)
      linarith [show z = p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r) from rfl]
    have hproj_le_p : m.projPrice z ≤ p i := by
      have hz_max : z ≤ m.pMax := hz_le_p.trans (hp i).2
      rcases le_total z m.pMin with hz1 | hz1
      · rw [m.projPrice_of_le_left hz1]
        exact (hp i).1
      · rw [m.projPrice_of_mem ⟨hz1, hz_max⟩]
        exact hz_le_p
    have hsame : Real.sign (m.sne i - m.opgaNextPrice eta p r i) =
        Real.sign (m.sne i - p i) := by
      rw [opgaNextPrice_apply, Real.sign_of_pos (sub_pos.mpr (hproj_le_p.trans_lt hlt_p)),
        Real.sign_of_pos hpos]
    exact hne hsame

/-- Unconditional single-coordinate weighted distance growth bound `≤ d_i(p) + eta * m.mgBound`. -/
theorem coordWeightedDist_opgaNextPrice_le_add (i : Firm) {eta : ℝ} (heta : 0 ≤ eta)
    {p r : PriceVec} (hp : p ∈ m.priceBox) :
    m.coordWeightedDist i (m.opgaNextPrice eta p r) ≤
      m.coordWeightedDist i p + eta * m.mgBound := by
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have htri : |m.sne i - m.opgaNextPrice eta p r i| ≤
      |m.sne i - p i| + |m.opgaNextPrice eta p r i - p i| := by
    have heq : m.sne i - m.opgaNextPrice eta p r i =
        (m.sne i - p i) - (m.opgaNextPrice eta p r i - p i) := by ring
    rw [heq]
    exact abs_sub _ _
  have hstep : |m.opgaNextPrice eta p r i - p i| ≤ eta * (m.b i + m.c i) * m.mgBound := by
    rw [opgaNextPrice_apply]
    have hproj := m.abs_projPrice_sub_le_of_mem (hp i)
      (x := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r))
    have hadd : p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r) - p i =
        eta * ((m.b i + m.c i) * m.scaledGrad i p r) := by ring
    rw [hadd, abs_mul, abs_mul, abs_of_nonneg heta, abs_of_pos hβ] at hproj
    have hg := m.abs_scaledGrad_le_mgBound i hp r
    nlinarith [mul_nonneg heta hβ.le]
  simp only [coordWeightedDist_def]
  rw [div_le_iff₀ hβ]
  calc
    |m.sne i - m.opgaNextPrice eta p r i|
        ≤ |m.sne i - p i| + eta * (m.b i + m.c i) * m.mgBound := by linarith
    _ = (|m.sne i - p i| / (m.b i + m.c i) + eta * m.mgBound) * (m.b i + m.c i) := by
          field_simp [hβ.ne']

/-- If `eta * m.mgBound < m.coordWeightedDist i p`, then coordinate `i` cannot cross
$p_i^{\star\star}$ in a single OPGA step. -/
theorem sign_opgaNextPrice_eq_of_gt (i : Firm) {eta : ℝ} (heta : 0 ≤ eta)
    {p r : PriceVec} (hp : p ∈ m.priceBox)
    (hgt : eta * m.mgBound < m.coordWeightedDist i p) :
    Real.sign (m.sne i - m.opgaNextPrice eta p r i) = Real.sign (m.sne i - p i) := by
  by_contra hne
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have h1 : |m.sne i - p i| ≤ |m.opgaNextPrice eta p r i - p i| := by
    rw [abs_sub_comm (m.opgaNextPrice eta p r i)]
    exact abs_sub_le_abs_sub_of_sign_ne hne
  have h2 : |m.opgaNextPrice eta p r i - p i| ≤ eta * (m.b i + m.c i) * m.mgBound := by
    rw [opgaNextPrice_apply]
    have hproj := m.abs_projPrice_sub_le_of_mem (hp i)
      (x := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r))
    have hadd : p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r) - p i =
        eta * ((m.b i + m.c i) * m.scaledGrad i p r) := by ring
    rw [hadd, abs_mul, abs_mul, abs_of_nonneg heta, abs_of_pos hβ] at hproj
    have hg := m.abs_scaledGrad_le_mgBound i hp r
    nlinarith [mul_nonneg heta hβ.le]
  simp only [coordWeightedDist_def] at hgt
  rw [lt_div_iff₀ hβ] at hgt
  linarith

/-- Total weighted-$\ell_1$ contraction on an OPGA step preserving `Real.sign` in both
coordinates. -/
theorem weightedL1Dist_opgaNextPrice_le_of_same_sign (hsne : m.sne ∈ m.priceBox)
    {eta : ℝ} (heta : 0 ≤ eta) {p r : PriceVec}
    (hH : Real.sign (m.sne .H - m.opgaNextPrice eta p r .H) = Real.sign (m.sne .H - p .H))
    (hL : Real.sign (m.sne .L - m.opgaNextPrice eta p r .L) = Real.sign (m.sne .L - p .L)) :
    m.weightedL1Dist (m.opgaNextPrice eta p r) ≤
      m.weightedL1Dist p - eta * (m.lyapG p - 2 * m.lrConst * ‖r - p‖) := by
  have cH := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne .H heta hH
  have cL := m.coordWeightedDist_opgaNextPrice_le_of_same_sign hsne .L heta hL
  rw [weightedL1Dist_def, weightedL1Dist_def, lyapG_def]
  simp only [coordWeightedDist_def] at cH cL
  linarith

/-- If both coordinates change `Real.sign` in one OPGA step (a jump between opposite quadrants),
then `weightedL1Dist` after the step is at most `2 * eta * m.mgBound`. -/
theorem weightedL1Dist_opgaNextPrice_le_of_sign_ne_both {eta : ℝ} (heta : 0 ≤ eta)
    {p r : PriceVec} (hp : p ∈ m.priceBox)
    (hH : Real.sign (m.sne .H - m.opgaNextPrice eta p r .H) ≠ Real.sign (m.sne .H - p .H))
    (hL : Real.sign (m.sne .L - m.opgaNextPrice eta p r .L) ≠ Real.sign (m.sne .L - p .L)) :
    m.weightedL1Dist (m.opgaNextPrice eta p r) ≤ 2 * eta * m.mgBound := by
  have cH := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .H heta hp hH
  have cL := m.coordWeightedDist_opgaNextPrice_le_of_sign_ne .L heta hp hL
  rw [weightedL1Dist_def]
  simp only [coordWeightedDist_def] at cH cL
  linarith

end SingleStepWeightedL1

section BoundaryAndMonotoneLemmas

variable (m : DuopolyMarket)

/-- Lipschitz bound of own demand $d_i(\mathbf{p}, \mathbf{p})$ with respect to the competitor's
price $p_{-i}$:
$$|d_i(\mathbf{p}, \mathbf{p}) - d_i((p_i, x), (p_i, x))| \le \frac{1}{4} b_{-i} |p_{-i} - x|.$$ -/
theorem abs_demand_self_sub_update_other_le (i : Firm) (p : PriceVec) (x : ℝ) :
    |m.demand i p p -
        m.demand i (updatePriceVec p i.other x) (updatePriceVec p i.other x)| ≤
      (1 / 4) * m.b i.other * |p i.other - x| := by
  set q := updatePriceVec p i.other x
  let g : ℝ → ℝ := fun t ↦ m.demand i ((1 - t) • q + t • p) ((1 - t) • q + t • p)
  let v := p i.other - x
  have hpath : ∀ t : ℝ, HasDerivAt g
      (v * m.b i.other * m.demand i ((1 - t) • q + t • p) ((1 - t) • q + t • p) *
        m.demand i.other ((1 - t) • q + t • p) ((1 - t) • q + t • p)) t := by
    intro t
    set pt := (1 - t) • q + t • p
    have hui : HasDerivAt (fun s ↦ m.utility i ((1 - s) • q + s • p)
        ((1 - s) • q + s • p)) 0 t := by
      have hfn : (fun s : ℝ ↦ m.utility i ((1 - s) • q + s • p) ((1 - s) • q + s • p)) =
          fun _ : ℝ ↦ m.a i - m.b i * p i := by
        ext (s : ℝ)
        rw [utility_self]
        have hqi : q i = p i := by
          have heq : i = i.other.other := (Firm.other_other i).symm
          rw [heq]
          exact updatePriceVec_other p i.other x
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqi]
        ring
      rw [hfn]
      exact hasDerivAt_const t _
    have huo : HasDerivAt (fun s ↦ m.utility i.other ((1 - s) • q + s • p)
        ((1 - s) • q + s • p)) (-m.b i.other * v) t := by
      have hfn : (fun s ↦ m.utility i.other ((1 - s) • q + s • p) ((1 - s) • q + s • p)) =
          fun s ↦ (-m.b i.other * v) * s + (m.a i.other - m.b i.other * x) := by
        ext s
        rw [utility_self]
        have hqo : q i.other = x := updatePriceVec_self p i.other x
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqo, v]
        ring
      rw [hfn]
      simpa using ((hasDerivAt_id t).const_mul (-m.b i.other * v)).add_const
        (m.a i.other - m.b i.other * x)
    have hei : HasDerivAt (fun s ↦ Real.exp (m.utility i ((1 - s) • q + s • p)
        ((1 - s) • q + s • p))) (Real.exp (m.utility i pt pt) * 0) t := HasDerivAt.exp hui
    have heo : HasDerivAt (fun s ↦ Real.exp (m.utility i.other ((1 - s) • q + s • p)
        ((1 - s) • q + s • p))) (Real.exp (m.utility i.other pt pt) * (-m.b i.other * v)) t :=
      HasDerivAt.exp huo
    have hden_ne : 1 + Real.exp (m.utility i pt pt) + Real.exp (m.utility i.other pt pt) ≠ 0 := by
      positivity
    have hdiv := hei.div (((hasDerivAt_const t 1).add hei).add heo) hden_ne
    refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [g]
      cases i <;>
        simp only [demand_def, Firm.other_H, Firm.other_L, Pi.div_apply, Pi.add_apply]
    · cases i <;> simp only [Pi.add_apply, demand_def, Firm.other_H, Firm.other_L] <;>
        field_simp [hden_ne] <;> ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖v * m.b i.other * m.demand i ((1 - t) • q + t • p) ((1 - t) • q + t • p) *
        m.demand i.other ((1 - t) • q + t • p) ((1 - t) • q + t • p)‖ ≤
      (1 / 4) * m.b i.other * |p i.other - x| := by
    intro t _
    set pt := (1 - t) • q + t • p
    have hd1 : 0 < m.demand i pt pt := m.demand_pos i pt pt
    have hd2 : 0 < m.demand i.other pt pt := m.demand_pos i.other pt pt
    have hsum : m.demand i pt pt + m.demand i.other pt pt < 1 :=
      m.demand_add_other_lt_one i pt pt
    have hprod : m.demand i pt pt * m.demand i.other pt pt ≤ 1 / 4 := by
      nlinarith [sq_nonneg (m.demand i pt pt - m.demand i.other pt pt)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (m.hb i.other),
      abs_of_pos hd1, abs_of_pos hd2]
    have hb_pos : 0 < m.b i.other := m.hb i.other
    dsimp only [v]
    have hv_nonneg : 0 ≤ |p i.other - x| := abs_nonneg _
    calc
      |p i.other - x| * m.b i.other * m.demand i pt pt * m.demand i.other pt pt
          = m.b i.other * |p i.other - x| * (m.demand i pt pt * m.demand i.other pt pt) := by ring
      _ ≤ m.b i.other * |p i.other - x| * (1 / 4) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg hb_pos.le hv_nonneg)
      _ = 1 / 4 * m.b i.other * |p i.other - x| := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hpath t).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = m.demand i p p := by simp [g]
  have hg0 : g 0 = m.demand i q q := by simp [g]
  simpa [hg1, hg0, Real.norm_eq_abs] using hmvt

/-- Lower bound of $\widehat{G}_i(\mathbf{p})$ by $\mathcal{G}$ on the boundary
$p_{-i} = p_{-i}^{\star\star}$ minus
$(1/4) b_{-i} (b_{-i} + c_{-i}) \frac{|p_{-i}^{\star\star} - p_{-i}|}{b_{-i} + c_{-i}}$. -/
theorem signGrad_ge_boundary_sub (i : Firm) (p : PriceVec) :
    m.lyapG (updatePriceVec p i.other (m.sne i.other)) -
        (1 / 4) * m.b i.other * (m.b i.other + m.c i.other) *
          m.coordWeightedDist i.other p ≤
      m.signGrad i p := by
  set pb := updatePriceVec p i.other (m.sne i.other)
  have hlyap : m.lyapG pb = m.signGrad i pb := by
    rw [m.lyapG_eq_self_add_other i pb]
    simp [signGrad_def, pb]
  have hdiff : |m.signGrad i p - m.signGrad i pb| ≤
      (1 / 4) * m.b i.other * (m.b i.other + m.c i.other) *
        m.coordWeightedDist i.other p := by
    have hpi : pb i = p i := by
      have heq : i = i.other.other := (Firm.other_other i).symm
      rw [heq]
      exact updatePriceVec_other p i.other (m.sne i.other)
    have hgrad_sub : m.scaledGrad i p p - m.scaledGrad i pb pb =
        m.demand i p p - m.demand i pb pb := by
      simp only [scaledGrad_apply, hpi]
      ring
    rw [signGrad_def, signGrad_def, hpi, ← mul_sub, hgrad_sub, abs_mul]
    have hdem := m.abs_demand_self_sub_update_other_le i p (m.sne i.other)
    have hβo : 0 < m.b i.other + m.c i.other := m.beta_pos i.other
    have hdist_eq : |p i.other - m.sne i.other| =
        (m.b i.other + m.c i.other) * m.coordWeightedDist i.other p := by
      simp only [coordWeightedDist_def]
      rw [abs_sub_comm]
      field_simp [hβo.ne']
    rw [hdist_eq] at hdem
    calc
      |Real.sign (m.sne i - p i)| * |m.demand i p p - m.demand i pb pb|
          ≤ 1 * ((1 / 4) * m.b i.other *
              ((m.b i.other + m.c i.other) * m.coordWeightedDist i.other p)) :=
            mul_le_mul (abs_sign_le_one _) hdem (abs_nonneg _) zero_le_one
      _ = (1 / 4) * m.b i.other * (m.b i.other + m.c i.other) *
            m.coordWeightedDist i.other p := by ring
  linarith [(abs_le.mp hdiff).1]

/-- Quantitative inverse-price separation lower bound along the same strict side of
$p_i^{\star\star}$:
$$\widehat{G}_i(\mathbf{p}_2) - \widehat{G}_i(\mathbf{p}_1) \ge
  \frac{|p_{2,i} - p_{1,i}|}{(b_i + c_i) \overline{p}^2}.$$ -/
theorem signGrad_sub_ge_price_sub_div (i : Firm)
    {p1 p2 : PriceVec} (hp1 : p1 ∈ m.priceBox) (hp2 : p2 ∈ m.priceBox)
    (hother : p1 i.other = p2 i.other)
    (hsame : 0 < (m.sne i - p1 i) * (m.sne i - p2 i))
    (habs : |m.sne i - p1 i| ≤ |m.sne i - p2 i|) :
    |p2 i - p1 i| / ((m.b i + m.c i) * m.pMax ^ 2) ≤
      m.signGrad i p2 - m.signGrad i p1 := by
  have hp1_pos : 0 < p1 i := m.coord_pos_of_mem_priceBox hp1 i
  have hp2_pos : 0 < p2 i := m.coord_pos_of_mem_priceBox hp2 i
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  have hp1_ne : m.sne i - p1 i ≠ 0 := fun h ↦ by simp [h] at hsame
  have hdem_mono : ∀ {x y : ℝ}, x ≤ y →
      m.demand i (updatePriceVec p1 i y) (updatePriceVec p1 i y) ≤
        m.demand i (updatePriceVec p1 i x) (updatePriceVec p1 i x) := by
    intro x y hxy
    simp only [demand_def]
    have hu_self : m.utility i (updatePriceVec p1 i y) (updatePriceVec p1 i y) ≤
        m.utility i (updatePriceVec p1 i x) (updatePriceVec p1 i x) := by
      rw [utility_self, utility_self, updatePriceVec_self, updatePriceVec_self]
      nlinarith [m.hb i]
    have hu_other : m.utility i.other (updatePriceVec p1 i y) (updatePriceVec p1 i y) =
        m.utility i.other (updatePriceVec p1 i x) (updatePriceVec p1 i x) := by
      rw [utility_self, utility_self, updatePriceVec_other, updatePriceVec_other]
    rw [hu_other]
    have hexp : Real.exp (m.utility i (updatePriceVec p1 i y) (updatePriceVec p1 i y)) ≤
        Real.exp (m.utility i (updatePriceVec p1 i x) (updatePriceVec p1 i x)) :=
      Real.exp_le_exp.mpr hu_self
    have hden1 : 0 < 1 + Real.exp (m.utility i (updatePriceVec p1 i y) (updatePriceVec p1 i y)) +
        Real.exp (m.utility i.other (updatePriceVec p1 i x) (updatePriceVec p1 i x)) := by
      positivity
    have hden2 : 0 < 1 + Real.exp (m.utility i (updatePriceVec p1 i x) (updatePriceVec p1 i x)) +
        Real.exp (m.utility i.other (updatePriceVec p1 i x) (updatePriceVec p1 i x)) := by
      positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [Real.exp_pos (m.utility i (updatePriceVec p1 i y) (updatePriceVec p1 i y)),
      Real.exp_pos (m.utility i (updatePriceVec p1 i x) (updatePriceVec p1 i x)),
      Real.exp_pos (m.utility i.other (updatePriceVec p1 i x) (updatePriceVec p1 i x))]
  have hp1_upd : updatePriceVec p1 i (p1 i) = p1 := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
  have hp2_upd : updatePriceVec p1 i (p2 i) = p2 := by
    ext j
    rcases Firm.eq_or_eq_other j i with rfl | rfl
    · simp
    · simp [hother]
  have hprod_le : p1 i * p2 i ≤ m.pMax ^ 2 := by
    have h1 := (hp1 i).2
    have h2 := (hp2 i).2
    nlinarith [hp1_pos, hp2_pos]
  rcases lt_or_gt_of_ne hp1_ne with hneg1 | hpos1
  · have hneg2 : m.sne i - p2 i < 0 := by
      by_contra h2
      push Not at h2
      nlinarith
    have hp1_le_p2 : p1 i ≤ p2 i := by
      have a1 : |m.sne i - p1 i| = p1 i - m.sne i := (abs_of_neg hneg1).trans (by ring)
      have a2 : |m.sne i - p2 i| = p2 i - m.sne i := (abs_of_neg hneg2).trans (by ring)
      linarith
    have hdem_le : m.demand i p2 p2 ≤ m.demand i p1 p1 := by
      have hd := hdem_mono hp1_le_p2
      rwa [hp1_upd, hp2_upd] at hd
    rw [signGrad_def, signGrad_def, Real.sign_of_neg hneg1, Real.sign_of_neg hneg2]
    simp only [scaledGrad_apply]
    have hinv_diff : (p2 i - p1 i) / ((m.b i + m.c i) * m.pMax ^ 2) ≤
        1 / ((m.b i + m.c i) * p1 i) - 1 / ((m.b i + m.c i) * p2 i) := by
      have heq : 1 / ((m.b i + m.c i) * p1 i) - 1 / ((m.b i + m.c i) * p2 i) =
          (p2 i - p1 i) / ((m.b i + m.c i) * (p1 i * p2 i)) := by
        field_simp [hβ.ne', hp1_pos.ne', hp2_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hp1_le_p2)
        (mul_pos hβ (mul_pos hp1_pos hp2_pos))
        (mul_le_mul_of_nonneg_left hprod_le hβ.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hp1_le_p2)]
    linarith
  · have hpos2 : 0 < m.sne i - p2 i := by
      by_contra h2
      push Not at h2
      nlinarith
    have hp2_le_p1 : p2 i ≤ p1 i := by
      have a1 : |m.sne i - p1 i| = m.sne i - p1 i := abs_of_pos hpos1
      have a2 : |m.sne i - p2 i| = m.sne i - p2 i := abs_of_pos hpos2
      linarith
    have hdem_le : m.demand i p1 p1 ≤ m.demand i p2 p2 := by
      have hd := hdem_mono hp2_le_p1
      rwa [hp1_upd, hp2_upd] at hd
    rw [signGrad_def, signGrad_def, Real.sign_of_pos hpos1, Real.sign_of_pos hpos2]
    simp only [scaledGrad_apply]
    have hinv_diff : (p1 i - p2 i) / ((m.b i + m.c i) * m.pMax ^ 2) ≤
        1 / ((m.b i + m.c i) * p2 i) - 1 / ((m.b i + m.c i) * p1 i) := by
      have heq : 1 / ((m.b i + m.c i) * p2 i) - 1 / ((m.b i + m.c i) * p1 i) =
          (p1 i - p2 i) / ((m.b i + m.c i) * (p1 i * p2 i)) := by
        field_simp [hβ.ne', hp1_pos.ne', hp2_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hp2_le_p1)
        (mul_pos hβ (mul_pos hp1_pos hp2_pos))
        (mul_le_mul_of_nonneg_left hprod_le hβ.le)
    rw [abs_of_nonpos (sub_nonpos.mpr hp2_le_p1), neg_sub]
    linarith

private theorem isCompact_priceBox : IsCompact m.priceBox := by
  let e : PriceVec ≃ₜ (Firm → ℝ) := PiLp.homeomorph 2 (fun _ : Firm ↦ ℝ)
  have hpre : m.priceBox = e ⁻¹' Set.pi Set.univ (fun _ : Firm ↦ Set.Icc m.pMin m.pMax) := by
    ext p
    simp [priceBox_def, priceInterval_def, e, Pi.le_def, forall_and]
    rfl
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Boundary gradient-gap lower bound on the quadrant-1 boundary
$\{\mathbf{p} \in \mathcal{P}^2 \mid p_H \ge p_H^{\star\star},\ p_L = p_L^{\star\star},\
\varepsilon(\mathbf{p}) \ge \epsilon_0\}$. -/
theorem exists_boundary_grad_gap_quad1 {eps0 : ℝ} (heps0 : 0 < eps0) :
    ∃ Mbnd > 0, ∀ p ∈ m.priceBox, m.sne .H ≤ p .H → p .L = m.sne .L →
      eps0 ≤ m.weightedL1Dist p →
      Mbnd ≤ m.signGrad .H p - m.scaledGrad .L p p := by
  let coord : Firm → PriceVec → ℝ := fun i p ↦ p i
  have hcoord : ∀ i : Firm, Continuous (coord i) := fun i ↦
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) i
  have hdist_cont : Continuous (fun p : PriceVec ↦ m.weightedL1Dist p) := by
    have heq : (fun p : PriceVec ↦ m.weightedL1Dist p) =
        fun p ↦ |m.sne .H - coord .H p| / (m.b .H + m.c .H) +
          |m.sne .L - coord .L p| / (m.b .L + m.c .L) := by
      ext p
      exact m.weightedL1Dist_def p
    rw [heq]
    exact (((continuous_const.sub (hcoord .H)).abs.div_const _).add
      ((continuous_const.sub (hcoord .L)).abs.div_const _))
  let B : Set PriceVec := {p : PriceVec | p ∈ m.priceBox ∧ m.sne .H ≤ p .H ∧
    p .L = m.sne .L ∧ eps0 ≤ m.weightedL1Dist p}
  have hBeq : B = (m.priceBox ∩ {p | m.sne .H ≤ coord .H p}) ∩
      ({p | coord .L p = m.sne .L} ∩ {p | eps0 ≤ m.weightedL1Dist p}) := by
    ext p; simp [B, coord]; tauto
  have hB_closed : IsClosed B := by
    rw [hBeq]
    exact ((m.isCompact_priceBox.isClosed.inter
      (isClosed_le continuous_const (hcoord .H))).inter
      ((isClosed_eq (hcoord .L) continuous_const).inter
        (isClosed_le continuous_const hdist_cont)))
  have hB_sub : B ⊆ m.priceBox := fun _ h ↦ h.1
  let f : PriceVec → ℝ := fun p ↦ m.signGrad .H p - m.scaledGrad .L p p
  have hf_cont : ContinuousOn f B := by
    have hu : ∀ k : Firm, Continuous (fun p : PriceVec ↦ m.utility k p p) := fun k ↦ by
      have heq : (fun p : PriceVec ↦ m.utility k p p) =
          fun p ↦ m.a k - m.b k * coord k p := by
        ext p; rw [utility_self]
      rw [heq]
      exact continuous_const.sub (continuous_const.mul (hcoord k))
    have hd : ∀ k : Firm, Continuous (fun p : PriceVec ↦ m.demand k p p) := fun k ↦ by
      have heq : (fun p : PriceVec ↦ m.demand k p p) =
          fun p ↦ Real.exp (m.utility k p p) /
            (1 + Real.exp (m.utility k p p) + Real.exp (m.utility k.other p p)) := by
        ext p; rw [demand_def]
      rw [heq]
      refine (Real.continuous_exp.comp (hu k)).div ?_ (fun p ↦ by positivity)
      exact (continuous_const.add (Real.continuous_exp.comp (hu k))).add
        (Real.continuous_exp.comp (hu k.other))
    have hg : ∀ k : Firm, ContinuousOn (fun p : PriceVec ↦ m.scaledGrad k p p) B := fun k ↦ by
      have heq : (fun p : PriceVec ↦ m.scaledGrad k p p) =
          fun p ↦ 1 / ((m.b k + m.c k) * coord k p) + m.demand k p p - 1 := by
        ext p; rw [scaledGrad_apply]
      rw [heq]
      refine ((continuousOn_const.div (continuous_const.mul (hcoord k)).continuousOn ?_).add
        (hd k).continuousOn).sub continuousOn_const
      intro p hp
      exact mul_ne_zero (m.beta_pos k).ne' (m.coord_pos_of_mem_priceBox hp.1 k).ne'
    have hsign_eq : Set.EqOn f (fun p ↦ -m.scaledGrad .H p p - m.scaledGrad .L p p) B := by
      intro p hp
      have hHgt : m.sne .H < p .H := by
        rcases eq_or_lt_of_le hp.2.1 with heq | hlt
        · have h0 : m.weightedL1Dist p = 0 := by
            rw [weightedL1Dist_def, ← heq, hp.2.2.1]; simp
          linarith [hp.2.2.2]
        · exact hlt
      simp only [f, signGrad_def, Real.sign_of_neg (sub_neg.mpr hHgt)]
      ring
    exact (((hg .H).neg).sub (hg .L)).congr hsign_eq
  have hf_pos : ∀ p ∈ B, 0 < f p := by
    intro p hp
    have hHgt : m.sne .H < p .H := by
      rcases eq_or_lt_of_le hp.2.1 with heq | hlt
      · have h0 : m.weightedL1Dist p = 0 := by
          rw [weightedL1Dist_def, ← heq, hp.2.2.1]; simp
        linarith [hp.2.2.2]
      · exact hlt
    have hsneH := m.scaledGrad_sne .H
    have hsneL := m.scaledGrad_sne .L
    simp only [scaledGrad_apply] at hsneH hsneL
    have hsneH_pos : 0 < m.sne .H := m.sne_pos .H
    have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
    have hinv_lt : 1 / ((m.b .H + m.c .H) * p .H) < 1 / ((m.b .H + m.c .H) * m.sne .H) :=
      div_lt_div_of_pos_left zero_lt_one (mul_pos hβH hsneH_pos)
        (mul_lt_mul_of_pos_left hHgt hβH)
    have hno_lt : m.noPurchaseProb m.sne m.sne < m.noPurchaseProb p p := by
      have huH : m.utility .H p p < m.utility .H m.sne m.sne := by
        rw [utility_self, utility_self]
        nlinarith [m.hb .H]
      have huL : m.utility .L p p = m.utility .L m.sne m.sne := by
        rw [utility_self, utility_self, hp.2.2.1]
      simp only [noPurchaseProb_def, demand_def, Firm.other_H, Firm.other_L, huL]
      have hexp : Real.exp (m.utility .H p p) <
          Real.exp (m.utility .H m.sne m.sne) := Real.exp_lt_exp.mpr huH
      have hden1 : 0 < 1 + Real.exp (m.utility .H p p) +
          Real.exp (m.utility .L m.sne m.sne) := by positivity
      have hden2 : 0 < 1 + Real.exp (m.utility .H m.sne m.sne) +
          Real.exp (m.utility .L m.sne m.sne) := by positivity
      have heq1 : 1 - Real.exp (m.utility .H m.sne m.sne) /
          (1 + Real.exp (m.utility .H m.sne m.sne) +
            Real.exp (m.utility .L m.sne m.sne)) -
          Real.exp (m.utility .L m.sne m.sne) /
          (1 + Real.exp (m.utility .L m.sne m.sne) +
            Real.exp (m.utility .H m.sne m.sne)) =
          1 / (1 + Real.exp (m.utility .H m.sne m.sne) +
            Real.exp (m.utility .L m.sne m.sne)) := by
        field_simp [hden2.ne']
        ring
      have heq2 : 1 - Real.exp (m.utility .H p p) /
          (1 + Real.exp (m.utility .H p p) +
            Real.exp (m.utility .L m.sne m.sne)) -
          Real.exp (m.utility .L m.sne m.sne) /
          (1 + Real.exp (m.utility .L m.sne m.sne) +
            Real.exp (m.utility .H p p)) =
          1 / (1 + Real.exp (m.utility .H p p) +
            Real.exp (m.utility .L m.sne m.sne)) := by
        field_simp [hden1.ne']
        ring
      rw [heq1, heq2]
      exact div_lt_div_of_pos_left zero_lt_one hden1 (by linarith)
    simp only [f, signGrad_def, Real.sign_of_neg (sub_neg.mpr hHgt), scaledGrad_apply, hp.2.2.1]
    rw [noPurchaseProb_def, noPurchaseProb_def] at hno_lt
    linarith
  rcases B.eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨1, zero_lt_one, fun p hp1 hp2 hp3 hp4 ↦ ?_⟩
    have hmem : p ∈ B := ⟨hp1, hp2, hp3, hp4⟩
    rw [h_empty] at hmem
    exact absurd hmem (Set.notMem_empty p)
  · have hB_compact : IsCompact B := m.isCompact_priceBox.of_isClosed_subset hB_closed hB_sub
    obtain ⟨p0, hp0_mem, hp0_min⟩ := hB_compact.exists_isMinOn h_ne hf_cont
    exact ⟨f p0, hf_pos p0 hp0_mem, fun p hp1 hp2 hp3 hp4 ↦ hp0_min ⟨hp1, hp2, hp3, hp4⟩⟩

/-- Boundary gradient-gap lower bound on the quadrant-3 boundary
$\{\mathbf{p} \in \mathcal{P}^2 \mid p_H \le p_H^{\star\star},\ p_L = p_L^{\star\star},\
\varepsilon(\mathbf{p}) \ge \epsilon_0\}$. -/
theorem exists_boundary_grad_gap_quad3 {eps0 : ℝ} (heps0 : 0 < eps0) :
    ∃ Mbnd > 0, ∀ p ∈ m.priceBox, p .H ≤ m.sne .H → p .L = m.sne .L →
      eps0 ≤ m.weightedL1Dist p →
      Mbnd ≤ m.signGrad .H p + m.scaledGrad .L p p := by
  let coord : Firm → PriceVec → ℝ := fun i p ↦ p i
  have hcoord : ∀ i : Firm, Continuous (coord i) := fun i ↦
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) i
  have hdist_cont : Continuous (fun p : PriceVec ↦ m.weightedL1Dist p) := by
    have heq : (fun p : PriceVec ↦ m.weightedL1Dist p) =
        fun p ↦ |m.sne .H - coord .H p| / (m.b .H + m.c .H) +
          |m.sne .L - coord .L p| / (m.b .L + m.c .L) := by
      ext p
      exact m.weightedL1Dist_def p
    rw [heq]
    exact (((continuous_const.sub (hcoord .H)).abs.div_const _).add
      ((continuous_const.sub (hcoord .L)).abs.div_const _))
  let B : Set PriceVec := {p : PriceVec | p ∈ m.priceBox ∧ p .H ≤ m.sne .H ∧
    p .L = m.sne .L ∧ eps0 ≤ m.weightedL1Dist p}
  have hBeq : B = (m.priceBox ∩ {p | coord .H p ≤ m.sne .H}) ∩
      ({p | coord .L p = m.sne .L} ∩ {p | eps0 ≤ m.weightedL1Dist p}) := by
    ext p; simp [B, coord]; tauto
  have hB_closed : IsClosed B := by
    rw [hBeq]
    exact ((m.isCompact_priceBox.isClosed.inter
      (isClosed_le (hcoord .H) continuous_const)).inter
      ((isClosed_eq (hcoord .L) continuous_const).inter
        (isClosed_le continuous_const hdist_cont)))
  have hB_sub : B ⊆ m.priceBox := fun _ h ↦ h.1
  let f : PriceVec → ℝ := fun p ↦ m.signGrad .H p + m.scaledGrad .L p p
  have hf_cont : ContinuousOn f B := by
    have hu : ∀ k : Firm, Continuous (fun p : PriceVec ↦ m.utility k p p) := fun k ↦ by
      have heq : (fun p : PriceVec ↦ m.utility k p p) =
          fun p ↦ m.a k - m.b k * coord k p := by
        ext p; rw [utility_self]
      rw [heq]
      exact continuous_const.sub (continuous_const.mul (hcoord k))
    have hd : ∀ k : Firm, Continuous (fun p : PriceVec ↦ m.demand k p p) := fun k ↦ by
      have heq : (fun p : PriceVec ↦ m.demand k p p) =
          fun p ↦ Real.exp (m.utility k p p) /
            (1 + Real.exp (m.utility k p p) + Real.exp (m.utility k.other p p)) := by
        ext p; rw [demand_def]
      rw [heq]
      refine (Real.continuous_exp.comp (hu k)).div ?_ (fun p ↦ by positivity)
      exact (continuous_const.add (Real.continuous_exp.comp (hu k))).add
        (Real.continuous_exp.comp (hu k.other))
    have hg : ∀ k : Firm, ContinuousOn (fun p : PriceVec ↦ m.scaledGrad k p p) B := fun k ↦ by
      have heq : (fun p : PriceVec ↦ m.scaledGrad k p p) =
          fun p ↦ 1 / ((m.b k + m.c k) * coord k p) + m.demand k p p - 1 := by
        ext p; rw [scaledGrad_apply]
      rw [heq]
      refine ((continuousOn_const.div (continuous_const.mul (hcoord k)).continuousOn ?_).add
        (hd k).continuousOn).sub continuousOn_const
      intro p hp
      exact mul_ne_zero (m.beta_pos k).ne' (m.coord_pos_of_mem_priceBox hp.1 k).ne'
    have hsign_eq : Set.EqOn f (fun p ↦ m.scaledGrad .H p p + m.scaledGrad .L p p) B := by
      intro p hp
      have hHlt : p .H < m.sne .H := by
        rcases eq_or_lt_of_le hp.2.1 with heq | hlt
        · have h0 : m.weightedL1Dist p = 0 := by
            rw [weightedL1Dist_def, heq, hp.2.2.1]; simp
          linarith [hp.2.2.2]
        · exact hlt
      simp only [f, signGrad_def, Real.sign_of_pos (sub_pos.mpr hHlt), one_mul]
    exact ((hg .H).add (hg .L)).congr hsign_eq
  have hf_pos : ∀ p ∈ B, 0 < f p := by
    intro p hp
    have hHlt : p .H < m.sne .H := by
      rcases eq_or_lt_of_le hp.2.1 with heq | hlt
      · have h0 : m.weightedL1Dist p = 0 := by
          rw [weightedL1Dist_def, heq, hp.2.2.1]; simp
        linarith [hp.2.2.2]
      · exact hlt
    have hsneH := m.scaledGrad_sne .H
    have hsneL := m.scaledGrad_sne .L
    simp only [scaledGrad_apply] at hsneH hsneL
    have hpH_pos : 0 < p .H := m.coord_pos_of_mem_priceBox hp.1 .H
    have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
    have hinv_gt : 1 / ((m.b .H + m.c .H) * m.sne .H) < 1 / ((m.b .H + m.c .H) * p .H) :=
      div_lt_div_of_pos_left zero_lt_one (mul_pos hβH hpH_pos)
        (mul_lt_mul_of_pos_left hHlt hβH)
    have hno_gt : m.noPurchaseProb p p < m.noPurchaseProb m.sne m.sne := by
      have huH : m.utility .H m.sne m.sne < m.utility .H p p := by
        rw [utility_self, utility_self]
        nlinarith [m.hb .H]
      have huL : m.utility .L p p = m.utility .L m.sne m.sne := by
        rw [utility_self, utility_self, hp.2.2.1]
      simp only [noPurchaseProb_def, demand_def, Firm.other_H, Firm.other_L, huL]
      have hexp : Real.exp (m.utility .H m.sne m.sne) <
          Real.exp (m.utility .H p p) := Real.exp_lt_exp.mpr huH
      have hden1 : 0 < 1 + Real.exp (m.utility .H m.sne m.sne) +
          Real.exp (m.utility .L m.sne m.sne) := by positivity
      have hden2 : 0 < 1 + Real.exp (m.utility .H p p) +
          Real.exp (m.utility .L m.sne m.sne) := by positivity
      have heq1 : 1 - Real.exp (m.utility .H p p) /
          (1 + Real.exp (m.utility .H p p) +
            Real.exp (m.utility .L m.sne m.sne)) -
          Real.exp (m.utility .L m.sne m.sne) /
          (1 + Real.exp (m.utility .L m.sne m.sne) +
            Real.exp (m.utility .H p p)) =
          1 / (1 + Real.exp (m.utility .H p p) +
            Real.exp (m.utility .L m.sne m.sne)) := by
        field_simp [hden2.ne']
        ring
      have heq2 : 1 - Real.exp (m.utility .H m.sne m.sne) /
          (1 + Real.exp (m.utility .H m.sne m.sne) +
            Real.exp (m.utility .L m.sne m.sne)) -
          Real.exp (m.utility .L m.sne m.sne) /
          (1 + Real.exp (m.utility .L m.sne m.sne) +
            Real.exp (m.utility .H m.sne m.sne)) =
          1 / (1 + Real.exp (m.utility .H m.sne m.sne) +
            Real.exp (m.utility .L m.sne m.sne)) := by
        field_simp [hden1.ne']
        ring
      rw [heq1, heq2]
      exact div_lt_div_of_pos_left zero_lt_one hden1 (by linarith)
    simp only [f, signGrad_def, Real.sign_of_pos (sub_pos.mpr hHlt), scaledGrad_apply, hp.2.2.1]
    rw [noPurchaseProb_def, noPurchaseProb_def] at hno_gt
    linarith
  rcases B.eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨1, zero_lt_one, fun p hp1 hp2 hp3 hp4 ↦ ?_⟩
    have hmem : p ∈ B := ⟨hp1, hp2, hp3, hp4⟩
    rw [h_empty] at hmem
    exact absurd hmem (Set.notMem_empty p)
  · have hB_compact : IsCompact B := m.isCompact_priceBox.of_isClosed_subset hB_closed hB_sub
    obtain ⟨p0, hp0_mem, hp0_min⟩ := hB_compact.exists_isMinOn h_ne hf_cont
    exact ⟨f p0, hf_pos p0 hp0_mem, fun p hp1 hp2 hp3 hp4 ↦ hp0_min ⟨hp1, hp2, hp3, hp4⟩⟩

end BoundaryAndMonotoneLemmas
end DuopolyMarket

end Papers.arxiv_2305_17567
