module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import Papers.arxiv_2309_09710.Section3CHelpers

/-!
# Section 3 (Part 1): Hyperbolic-Cross Approximation Error in $C(Q)$ (Lemma 3.1)

Formalizes Lemma 3.1 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 839–1009).

## Main declarations

* `lemma_boundErrHCC_eq` (Case I: $r_1 = r_2$, $\gamma = 1$).
* `lemma_boundErrHCC_succ_reg`, `lemma_boundErrHCC_succ_one`, `lemma_boundErrHCC_succ_crit3`,
  `lemma_boundErrHCC_succ_crit2` (Case II: $r_1 = r_2 + 1$).
* `lemma_boundErrHCC_gt_succ_reg`, `lemma_boundErrHCC_gt_succ_crit1`,
  `lemma_boundErrHCC_gt_succ_crit3`, `lemma_boundErrHCC_gt_succ_crit2` (Case III: $r_1 > r_2 + 1$).

## Source correspondence

* `main.tex`, Lemma 3.1 `\label{lemma_BoundErrHCC}` (lines 839–1009).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-- Inner hyperbolic-cross remainder sum for a shifted index pair `(l, m)`. -/
private def innerRemSum (r₁ r₂ : ℕ) (γ n : ℝ) (f : L2Square) (lm : ℕ × ℕ) : ℝ :=
  (∑' ij : ℕ × ℕ,
    if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
        ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
      |fourierLegendreCoeff f ij.1 ij.2| *
        (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
    else 0) +
  (∑' ij : ℕ × ℕ,
    if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
        (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
      |fourierLegendreCoeff f ij.1 ij.2| *
        (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
    else 0)

/-- Common parameter inequalities for $r_2 < r_1$ and $\mu > 2r_1 - 1/s + 3/2$. -/
private lemma lt_beta_props {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ < r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    1 ≤ r₁ ∧ (2 : ℝ) ≤ 2 * ((r₁ : ℝ) - (r₂ : ℝ)) ∧
      2 < μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 ∧
      2 < μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2 ∧
      1 ≤ γC₁ r₁ r₂ s μ ∧ γC₁ r₁ r₂ s μ < γC₂ r₁ r₂ s μ ∧ γC₂ r₁ r₂ s μ < γC₃ r₁ r₂ s μ := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr.le
  have hr_diff : (2 : ℝ) ≤ 2 * ((r₁ : ℝ) - (r₂ : ℝ)) := by
    have hnat : r₂ + 1 ≤ r₁ := hr
    have hcast : (r₂ : ℝ) + 1 ≤ r₁ := by exact_mod_cast hnat
    linarith
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
  have hβ₁ : 2 < β₁ := by dsimp [β₁]; linarith
  have hβ₂ : 2 < β₂ := by dsimp [β₁, β₂] at hβ₁ ⊢; linarith
  have hn2 : μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2 = β₂ := rfl
  have hd2 : μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 = β₁ := rfl
  have hn3 : μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2 = β₂ - 2 := by dsimp [β₂]; ring
  have hd3 : μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2 = β₁ - 2 := by dsimp [β₁]; ring
  have hc1 : 1 ≤ γC₁ r₁ r₂ s μ := by
    rw [γC₁_def, hn3, hd2]
    exact (one_le_div (by linarith)).mpr (by dsimp [β₁, β₂] at *; linarith)
  have h12 : γC₁ r₁ r₂ s μ < γC₂ r₁ r₂ s μ := by
    rw [γC₁_def, γC₂_def, hn2, hd2, hn3]
    exact (div_lt_div_iff_of_pos_right (by linarith)).mpr (by linarith)
  have h23 : γC₂ r₁ r₂ s μ < γC₃ r₁ r₂ s μ := by
    rw [γC₂_def, γC₃_def, hn2, hd2, hn3, hd3]
    have hlt_β : β₁ < β₂ := by dsimp [β₁, β₂]; linarith
    exact (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  exact ⟨hr₁, hr_diff, hβ₁, hβ₂, hc1, h12, h23⟩

/-- Pointwise dominance of the outer-complement remainder series by `inner_rem_tail_le`. -/
private lemma outer_rem_tsum_le_tail_mul {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ C_tail > 0, ∀ (n : ℝ) (f : L2Square), MemMixedSmoothSpace s μ f →
      (∑' lm : ℕ × ℕ,
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ∑' ij : ℕ × ℕ,
              if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                |fourierLegendreCoeff f ij.1 ij.2| *
                  (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
              else 0
        else 0) ≤
      C_tail * mixedSmoothNorm s μ f *
        (∑' lm : ℕ × ℕ,
          if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
            ((lm.1 : ℝ) + 1 / 2) *
              ((lm.1 + r₁ : ℕ) : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) *
              (((lm.2 : ℝ) + 1 / 2) *
                ((lm.2 + r₂ : ℕ) : ℝ) ^ (-(μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2)))
          else 0) := by
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
  have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
  have hβ₁_gt2 : 2 < β₁ := by dsimp [β₁]; linarith
  have hβ₂_gt2 : 2 < β₂ := by dsimp [β₁, β₂] at hβ₁_gt2 ⊢; linarith
  obtain ⟨C_tail, hC_tail, hbd_tail⟩ := inner_rem_tail_le hs hr₂ hr hμ
  refine ⟨C_tail, hC_tail, fun n f hf ↦ ?_⟩
  rw [← tsum_mul_left]
  have hs_rhs : Summable (fun lm : ℕ × ℕ ↦ C_tail * mixedSmoothNorm s μ f *
      (if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
        ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) *
          (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂)) else 0)) := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun lm ↦ ?_)
      ((Real.summable_nat_add_rpow_of_lt_neg_one (by linarith : 1 - β₁ < -1) r₁ hr₁).mul_of_nonneg
        (Real.summable_nat_add_rpow_of_lt_neg_one (by linarith : 1 - β₂ < -1) r₂ hr₂)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity))).mul_left _
    by_cases hnot : lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
    · simp only [hnot, not_false_eq_true, ↓reduceIte]
      have hl_le : ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) ≤
          ((lm.1 + r₁ : ℕ) : ℝ) ^ (1 - β₁) := by
        have hpos : (0 : ℝ) < ((lm.1 + r₁ : ℕ) : ℝ) :=
          by exact_mod_cast (by omega : 0 < lm.1 + r₁)
        have hle : (lm.1 : ℝ) + 1 / 2 ≤ ((lm.1 + r₁ : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ r₁ by exact_mod_cast hr₁]
        calc _ ≤ ((lm.1 + r₁ : ℕ) : ℝ) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = _ := by
              conv_lhs => lhs; rw [← Real.rpow_one (((lm.1 + r₁ : ℕ) : ℝ))]
              rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
      have hm_le : ((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂) ≤
          ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - β₂) := by
        have hpos : (0 : ℝ) < ((lm.2 + r₂ : ℕ) : ℝ) :=
          by exact_mod_cast (by omega : 0 < lm.2 + r₂)
        have hle : (lm.2 : ℝ) + 1 / 2 ≤ ((lm.2 + r₂ : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ r₂ by exact_mod_cast hr₂]
        calc _ ≤ ((lm.2 + r₂ : ℕ) : ℝ) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = _ := by
              conv_lhs => lhs; rw [← Real.rpow_one (((lm.2 + r₂ : ℕ) : ℝ))]
              rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
      exact mul_le_mul hl_le hm_le (by positivity) (by positivity)
    · simp only [hnot, ↓reduceIte]; positivity
  have hpt_out : ∀ lm : ℕ × ℕ,
      (if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          ∑' ij : ℕ × ℕ,
            if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              |fourierLegendreCoeff f ij.1 ij.2| *
                (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
            else 0
      else 0) ≤
      C_tail * mixedSmoothNorm s μ f *
        (if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) *
            (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂)) else 0) := by
    intro lm
    by_cases hnot : lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
    · simp only [hnot, not_false_eq_true, ↓reduceIte]
      have h1 := hbd_tail ((lm.1 + r₁ : ℕ) : ℝ) ((lm.2 + r₂ : ℕ) : ℝ)
        (by exact_mod_cast hr₁.trans (Nat.le_add_left r₁ lm.1))
        (by exact_mod_cast hr₂.trans (Nat.le_add_left r₂ lm.2)) f hf
      calc _ ≤ ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            (C_tail * mixedSmoothNorm s μ f * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-β₁) *
              ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    · simp [hnot]
  have hs_lhs : Summable (fun lm : ℕ × ℕ ↦
      if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          ∑' ij : ℕ × ℕ,
            if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              |fourierLegendreCoeff f ij.1 ij.2| *
                (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
            else 0
      else 0) :=
    Summable.of_nonneg_of_le
      (fun lm ↦ by
        by_cases hnot : lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
        · simp only [hnot, not_false_eq_true, ↓reduceIte]
          exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
        · simp [hnot])
      hpt_out hs_rhs
  exact hs_lhs.tsum_le_tsum hpt_out hs_rhs

/-- Outer-complement remainder bound when $1 - \beta_1 + (\beta_2 - 2)/\gamma > -1$. -/
private lemma outer_rem_tsum_le_nonlog {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) (hγ : 1 ≤ γ)
    (hθ : -1 < 1 - (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
      ((μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' lm : ℕ × ℕ,
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ∑' ij : ℕ × ℕ,
              if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                |fourierLegendreCoeff f ij.1 ij.2| *
                  (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
              else 0
        else 0) ≤
      C * mixedSmoothNorm s μ f * n ^ (2 - (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) := by
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
  have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
  obtain ⟨C_tail, hC_tail, hdom⟩ := outer_rem_tsum_le_tail_mul hs hr₁ hr₂ hr hμ (γ := γ)
  obtain ⟨C_out, hC_out, hbd_out⟩ :=
    (outer_shift_complement_sum_le hr₁ hr₂ hγ (by linarith) (by linarith)).1 hθ
  refine ⟨C_tail * C_out, by positivity, fun n hn f hf ↦ ?_⟩
  calc _ ≤ C_tail * mixedSmoothNorm s μ f *
          (C_out * n ^ (2 - (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2))) :=
        (hdom n f hf).trans (mul_le_mul_of_nonneg_left (hbd_out n hn)
          (mul_nonneg hC_tail.le (mixedSmoothNorm_nonneg s μ f)))
    _ = _ := by ring

/-- Outer-complement remainder bound at the critical equality $1 - \beta_1 + (\beta_2 - 2)/\gamma
= -1$. -/
private lemma outer_rem_tsum_le_log {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) (hγ : 1 ≤ γ)
    (hθ : 1 - (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
      ((μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ = -1) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' lm : ℕ × ℕ,
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ∑' ij : ℕ × ℕ,
              if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                |fourierLegendreCoeff f ij.1 ij.2| *
                  (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
              else 0
        else 0) ≤
      C * mixedSmoothNorm s μ f * n ^ (2 - (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) * Real.log n := by
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
  have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
  obtain ⟨C_tail, hC_tail, hdom⟩ := outer_rem_tsum_le_tail_mul hs hr₁ hr₂ hr hμ (γ := γ)
  obtain ⟨C_out, hC_out, hbd_out⟩ :=
    (outer_shift_complement_sum_le hr₁ hr₂ hγ (by linarith) (by linarith)).2 hθ
  refine ⟨C_tail * C_out, by positivity, fun n hn f hf ↦ ?_⟩
  calc _ ≤ C_tail * mixedSmoothNorm s μ f *
          (C_out * n ^ (2 - (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) * Real.log n) :=
        (hdom n f hf).trans (mul_le_mul_of_nonneg_left (hbd_out n hn)
          (mul_nonneg hC_tail.le (mixedSmoothNorm_nonneg s μ f)))
    _ = _ := by ring

/-- Pointwise inner-tail bound on the first part of `innerRemSum` for `(l, m) ∈ S`. -/
private lemma innerRemA_le {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) (hγ : 1 ≤ γ) :
    ∃ C_tail > 0, ∀ (n : ℝ), 2 ≤ n → ∀ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ∀ f : L2Square, MemMixedSmoothSpace s μ f →
        (∑' ij : ℕ × ℕ,
          if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
              ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            |fourierLegendreCoeff f ij.1 ij.2| *
              (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
          else 0) ≤
        C_tail * mixedSmoothNorm s μ f *
          n ^ (-(μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) *
          ((lm.2 + r₂ : ℕ) : ℝ) ^
            (γ * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) - (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2)) := by
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  obtain ⟨C_tail, hC_tail, hbd_tail⟩ := inner_rem_tail_le hs hr₂ hr hμ
  refine ⟨C_tail, hC_tail, fun n hn lm hlm f hf ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  have hM1 : 1 ≤ ((lm.2 + r₂ : ℕ) : ℝ) :=
    by exact_mod_cast hr₂.trans (Nat.le_add_left r₂ lm.2)
  have hM_pos : 0 < ((lm.2 + r₂ : ℕ) : ℝ) := by linarith
  have hMγ_pos : 0 < ((lm.2 + r₂ : ℕ) : ℝ) ^ γ := Real.rpow_pos_of_pos hM_pos γ
  have hnM1 : 1 ≤ n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 := by
    rw [add_zero]
    have hLM := (Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mp hlm
    have hL1 : (1 : ℝ) ≤ ((lm.1 + r₁ : ℕ) : ℝ) :=
      by exact_mod_cast hr₁.trans (Nat.le_add_left r₁ lm.1)
    exact (one_le_div hMγ_pos).mpr (by nlinarith)
  have hA := hbd_tail _ _ hnM1 hM1 f hf
  have hpowA : (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0) ^ (-β₁) *
      ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂) =
      n ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂) := by
    rw [add_zero, Real.div_rpow hn_pos.le hMγ_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hMγ_pos.le, ← Real.rpow_mul hM_pos.le, mul_assoc, ← Real.rpow_add hM_pos]
    congr 2
    ring
  calc _ ≤ C_tail * mixedSmoothNorm s μ f *
        ((n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0) ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-β₂)) := by
        linarith
    _ = _ := by rw [hpowA]; ring

/-- Sums a pointwise subcritical inner-remainder bound `(A₁ + A₂) * n^(-β₁) * M^(γ * β₁ - β₂)`
over `hyperbolicCrossShift`. -/
private lemma inner_shift_sum_subcrit_le {r₁ r₂ : ℕ} {γ n β₁ β₂ A₁ A₂ : ℝ} {f : L2Square}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hA : ∀ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      (∑' ij : ℕ × ℕ,
        if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
            ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤ A₁ * n ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂))
    (hB : ∀ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤ A₂ * n ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂))
    {K : ℝ}
    (h2A : n ^ (-β₁) *
      (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
          ((lm.2 + r₂ : ℕ) : ℝ) ^ ((γ * β₁ - β₂ + 1) - 1))) ≤ K) :
    ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) * innerRemSum r₁ r₂ γ n f lm ≤
      (A₁ + A₂) * K := by
  calc _ ≤ ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        (A₁ + A₂) * n ^ (-β₁) *
          (((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
            ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂))) := by
        refine Finset.sum_le_sum fun lm hlm ↦ ?_
        dsimp only [innerRemSum]
        calc _ ≤ ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              (A₁ * n ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂) +
                A₂ * n ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hA lm hlm) (hB lm hlm)) (by positivity)
          _ = _ := by ring
    _ = (A₁ + A₂) *
          (n ^ (-β₁) * ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
              ((lm.2 + r₂ : ℕ) : ℝ) ^ ((γ * β₁ - β₂ + 1) - 1))) := by
        rw [← Finset.mul_sum, mul_assoc, add_sub_cancel_right]
    _ ≤ (A₁ + A₂) * K := mul_le_mul_of_nonneg_left h2A (add_nonneg hA₁ hA₂)

/-- Sums a pointwise supercritical inner-remainder bound over `hyperbolicCrossShift`. -/
private lemma inner_shift_sum_supercrit_le {r₁ r₂ : ℕ} {γ n β₁ β₂ A₁ A₂ : ℝ} {f : L2Square}
    (hn : 0 ≤ n) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hA : ∀ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      (∑' ij : ℕ × ℕ,
        if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ + 0 ≤ (ij.1 : ℝ) ∧
            ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤ A₁ * n ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂))
    (hB : ∀ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤ A₂ * n ^ (-β₂ / γ) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (β₂ / γ - β₁))
    {K₁ K₂ : ℝ}
    (h2A : n ^ (-β₁) *
      (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
          ((lm.2 + r₂ : ℕ) : ℝ) ^ ((γ * β₁ - β₂ + 1) - 1))) ≤ K₁)
    (hshB : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (β₂ / γ - β₁) *
        (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ ((1 : ℝ) - 1)) ≤ K₂) :
    ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) * innerRemSum r₁ r₂ γ n f lm ≤
      A₁ * K₁ + A₂ * n ^ (-β₂ / γ) * K₂ := by
  have hsplit : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) * innerRemSum r₁ r₂ γ n f lm ≤
      A₁ * (n ^ (-β₁) * ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
          ((lm.2 + r₂ : ℕ) : ℝ) ^ ((γ * β₁ - β₂ + 1) - 1))) +
      (A₂ * n ^ (-β₂ / γ)) * ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (β₂ / γ - β₁) *
          (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ ((1 : ℝ) - 1)) := by
    calc _ ≤ ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          (A₁ * n ^ (-β₁) *
            (((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
              ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂))) +
          (A₂ * n ^ (-β₂ / γ)) *
            (((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (β₂ / γ - β₁) *
              (((lm.2 : ℝ) + 1 / 2) * 1))) := by
          refine Finset.sum_le_sum fun lm hlm ↦ ?_
          dsimp only [innerRemSum]
          calc _ ≤ ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
                (A₁ * n ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂) +
                  A₂ * n ^ (-β₂ / γ) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (β₂ / γ - β₁)) :=
              mul_le_mul_of_nonneg_left (add_le_add (hA lm hlm) (hB lm hlm)) (by positivity)
            _ = _ := by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc A₁, add_sub_cancel_right,
            ← Finset.mul_sum]
          simp only [sub_self, Real.rpow_zero]
  exact hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left h2A hA₁)
    (mul_le_mul_of_nonneg_left hshB (mul_nonneg hA₂ (Real.rpow_nonneg hn _))))

/-- Master approximation bound in $C(Q)$ for $r_2 < r_1$ across all non-critical regimes
$(1 \le \gamma < \gamma_{C, 1}) \cup (\gamma_{C, 1} < \gamma < \gamma_{C, 2}) \cup
(\gamma_{C, 2} < \gamma < \gamma_{C, 3})$. -/
private lemma boundErrHCC_lt_reg_master {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s)
    (hr₂ : 1 ≤ r₂) (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hγ : (1 ≤ γ ∧ γ < γC₁ r₁ r₂ s μ) ∨
      (γC₁ r₁ r₂ s μ < γ ∧ γ < γC₂ r₁ r₂ s μ) ∨
      (γC₂ r₁ r₂ s μ < γ ∧ γ < γC₃ r₁ r₂ s μ)) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) := by
  obtain ⟨hr₁, _, hβ₁_gt2, hβ₂_gt2, hc1, h12, h23⟩ := lt_beta_props hs hr₂ hr hμ
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hden2 : μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 = β₁ := rfl
  have hnum3 : μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2 = β₂ - 2 := by dsimp [β₂]; ring
  have hden3 : μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2 = β₁ - 2 := by dsimp [β₁]; ring
  have hγ_ge1 : 1 ≤ γ := by rcases hγ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hγ_lt3 : γ < γC₃ r₁ r₂ s μ := by
    rcases hγ with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hθ_pos : -1 < 1 - β₁ + (β₂ - 2) / γ := by
    rw [γC₃_def, hnum3, hden3] at hγ_lt3
    have hmul : (β₁ - 2) * γ < β₂ - 2 := by nlinarith [(lt_div_iff₀ (by linarith)).mp hγ_lt3]
    have hgt : β₁ - 2 < (β₂ - 2) / γ := (lt_div_iff₀ (by linarith)).mpr hmul
    linarith
  obtain ⟨C_tail, hC_tail, hbd_A⟩ := innerRemA_le hs hr₁ hr₂ hr.le hμ hγ_ge1
  obtain ⟨C_out, hC_out, hbd_out⟩ := outer_rem_tsum_le_nonlog hs hr₁ hr₂ hr.le hμ hγ_ge1 hθ_pos
  have hexp_eq : 2 - β₁ = -μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2 := by dsimp [β₁]; ring
  by_cases hsub : γ < γC₂ r₁ r₂ s μ
  · have hb_cond : γ * β₁ - β₂ + 1 < -1 ∨
        (-1 < γ * β₁ - β₂ + 1 ∧ -1 < 1 - β₁ + (β₂ - 2) / γ) := by
      rcases hγ with ⟨_, hlt1⟩ | ⟨hgt1, _⟩ | ⟨hgt2, _⟩
      · rw [γC₁_def, hnum3, hden2] at hlt1
        exact Or.inl (by linarith [(lt_div_iff₀ (by linarith)).mp hlt1])
      · rw [γC₁_def, hnum3, hden2] at hgt1
        exact Or.inr ⟨by linarith [(div_lt_iff₀ (by linarith)).mp hgt1], hθ_pos⟩
      · exact absurd hsub (not_lt_of_gt hgt2)
    obtain ⟨C_2A, hC_2A, hbd_2A⟩ := (shift_2A_bound hs hr₁ hr₂ hr.le hμ hγ_ge1).1 hb_cond
    obtain ⟨C_2B, hC_2B, hbd_2B⟩ := inner_rem_band_lt_le hs hr₁ hr₂ hr.le hμ hγ_ge1 hsub
    refine ⟨(2 : ℝ) ^ (r₁ + r₂ + 1) * (C_out + (C_tail + C_2B) * C_2A),
      by positivity, fun n hn f hf ↦ ?_⟩
    have hdec := norm_mixedDerivC_sub_hcTruncC_decomp (n := n) hs hr₂ hr.le hμ hγ_ge1 hf
    have hin := inner_shift_sum_subcrit_le
      (mul_nonneg hC_tail.le (mixedSmoothNorm_nonneg s μ f))
      (mul_nonneg hC_2B.le (mixedSmoothNorm_nonneg s μ f))
      (fun lm hlm ↦ hbd_A n hn lm hlm f hf)
      (fun lm hlm ↦ hbd_2B n hn lm.1 lm.2 hlm f hf) (hbd_2A n hn)
    rw [← hexp_eq]
    calc _ ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) * (C_out * mixedSmoothNorm s μ f * n ^ (2 - β₁) +
            (C_tail * mixedSmoothNorm s μ f + C_2B * mixedSmoothNorm s μ f) *
              (C_2A * n ^ (2 - β₁))) :=
          hdec.trans
            (mul_le_mul_of_nonneg_left (add_le_add (hbd_out n hn f hf) hin) (by positivity))
      _ = _ := by ring
  · have hγ_gt2 : γC₂ r₁ r₂ s μ < γ := by
      rcases hγ with ⟨_, hlt1⟩ | ⟨_, hlt2⟩ | ⟨hgt2, _⟩
      · exact absurd (hlt1.trans h12) hsub
      · exact absurd hlt2 hsub
      · exact hgt2
    have hb_gt : -1 < γ * β₁ - β₂ + 1 := by
      have hgt1 : γC₁ r₁ r₂ s μ < γ := h12.trans hγ_gt2
      rw [γC₁_def, hnum3, hden2] at hgt1
      linarith [(div_lt_iff₀ (by linarith)).mp hgt1]
    obtain ⟨C_2A, hC_2A, hbd_2A⟩ :=
      (shift_2A_bound hs hr₁ hr₂ hr.le hμ hγ_ge1).1 (Or.inr ⟨hb_gt, hθ_pos⟩)
    obtain ⟨C_2B, hC_2B, hbd_2B⟩ := inner_rem_band_gt_le hs hr₁ hr₂ hr.le hμ hγ_ge1 hγ_gt2
    have hθ_gt : -1 < 1 + (β₂ / γ - β₁) - ((1 : ℝ) + 1) / γ := by
      have : 1 + (β₂ / γ - β₁) - ((1 : ℝ) + 1) / γ = 1 - β₁ + (β₂ - 2) / γ := by
        field_simp [show (0 : ℝ) < γ by linarith |>.ne']; ring
      rwa [this]
    obtain ⟨C_shB, hC_shB, hbd_shB⟩ :=
      Real.sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt hr₁ hr₂ (by linarith)
        (by norm_num : (-1 : ℝ) < 1) hθ_gt
    refine ⟨(2 : ℝ) ^ (r₁ + r₂ + 1) * (C_out + C_tail * C_2A + C_2B * C_shB),
      by positivity, fun n hn f hf ↦ ?_⟩
    have hdec := norm_mixedDerivC_sub_hcTruncC_decomp (n := n) hs hr₂ hr.le hμ hγ_ge1 hf
    have hn_pos : 0 < n := by linarith
    have hin := inner_shift_sum_supercrit_le hn_pos.le
      (mul_nonneg hC_tail.le (mixedSmoothNorm_nonneg s μ f))
      (mul_nonneg hC_2B.le (mixedSmoothNorm_nonneg s μ f))
      (fun lm hlm ↦ hbd_A n hn lm hlm f hf)
      (fun lm hlm ↦ hbd_2B n hn lm.1 lm.2 hlm f hf) (hbd_2A n hn) (hbd_shB n hn)
    have hpow_shB : (C_2B * mixedSmoothNorm s μ f) * n ^ (-β₂ / γ) *
        (C_shB * n ^ (2 + (β₂ / γ - β₁))) =
        C_2B * mixedSmoothNorm s μ f * (C_shB * n ^ (2 - β₁)) := by
      calc _ = C_2B * mixedSmoothNorm s μ f * (C_shB * (n ^ (-β₂ / γ) * n ^ (2 + (β₂ / γ - β₁)))) :=
            by ring
        _ = _ := by rw [← Real.rpow_add hn_pos, show -β₂ / γ + (2 + (β₂ / γ - β₁)) = 2 - β₁ by ring]
    rw [hpow_shB] at hin
    rw [← hexp_eq]
    calc _ ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) * (C_out * mixedSmoothNorm s μ f * n ^ (2 - β₁) +
            ((C_tail * mixedSmoothNorm s μ f) * (C_2A * n ^ (2 - β₁)) +
              C_2B * mixedSmoothNorm s μ f * (C_shB * n ^ (2 - β₁)))) :=
          hdec.trans
            (mul_le_mul_of_nonneg_left (add_le_add (hbd_out n hn f hf) hin) (by positivity))
      _ = _ := by ring

/-- Critical bound at $\gamma = \gamma_{C, 1}$ for any $r_2 < r_1$ (covering both Case II
$\gamma = 1$ and Case III $\gamma = \gamma_{C, 1}$). -/
private lemma boundErrHCC_lt_crit1 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f -
          hcTruncC r₁ r₂ n (γC₁ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) * Real.log n := by
  obtain ⟨hr₁, _, hβ₁_gt2, hβ₂_gt2, hγ_ge1, hγ_lt2, _⟩ := lt_beta_props hs hr₂ hr hμ
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  set γ := γC₁ r₁ r₂ s μ
  have hγ_eq : γ = (β₂ - 2) / β₁ := by
    dsimp [γ]; rw [γC₁_def, show μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2 = β₂ - 2 by dsimp [β₂]; ring]
  have hb_eq : γ * β₁ - β₂ + 1 = -1 := by
    rw [hγ_eq, div_mul_cancel₀ _ (by linarith)]; ring
  have hθ_pos : -1 < 1 - β₁ + (β₂ - 2) / γ := by
    have : (β₂ - 2) / γ = β₁ := by
      rw [hγ_eq]; field_simp [show (0 : ℝ) < β₂ - 2 by linarith, show (0 : ℝ) < β₁ by linarith]
    linarith
  obtain ⟨C_tail, hC_tail, hbd_A⟩ := innerRemA_le hs hr₁ hr₂ hr.le hμ hγ_ge1
  obtain ⟨C_out, hC_out, hbd_out⟩ := outer_rem_tsum_le_nonlog hs hr₁ hr₂ hr.le hμ hγ_ge1 hθ_pos
  obtain ⟨C_2A, hC_2A, hbd_2A⟩ := (shift_2A_bound hs hr₁ hr₂ hr.le hμ hγ_ge1).2 (Or.inl hb_eq)
  obtain ⟨C_2B, hC_2B, hbd_2B⟩ := inner_rem_band_lt_le hs hr₁ hr₂ hr.le hμ hγ_ge1 hγ_lt2
  have hexp_eq : 2 - β₁ = -μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2 := by dsimp [β₁]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(2 : ℝ) ^ (r₁ + r₂ + 1) *
      (C_out * (Real.log 2) ^ (-1 : ℝ) + (C_tail + C_2B) * C_2A),
    by positivity, fun n hn f hf ↦ ?_⟩
  have hdec := norm_mixedDerivC_sub_hcTruncC_decomp (n := n) hs hr₂ hr.le hμ hγ_ge1 hf
  have hn_pos : 0 < n := by linarith
  have h1_log : (1 : ℝ) ≤ (Real.log 2) ^ (-1 : ℝ) * Real.log n := by
    simpa using rpow_log_le_of_le (β := 0) (α := 1) zero_le_one hn
  have hin := inner_shift_sum_subcrit_le
    (mul_nonneg hC_tail.le (mixedSmoothNorm_nonneg s μ f))
    (mul_nonneg hC_2B.le (mixedSmoothNorm_nonneg s μ f))
    (fun lm hlm ↦ hbd_A n hn lm hlm f hf)
    (fun lm hlm ↦ hbd_2B n hn lm.1 lm.2 hlm f hf) (hbd_2A n hn)
  rw [← hexp_eq]
  have hout_nn : 0 ≤ C_out * mixedSmoothNorm s μ f * n ^ (2 - β₁) :=
    mul_nonneg (mul_nonneg hC_out.le (mixedSmoothNorm_nonneg s μ f)) (by positivity)
  calc _ ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) *
          (C_out * mixedSmoothNorm s μ f * n ^ (2 - β₁) * ((Real.log 2) ^ (-1 : ℝ) * Real.log n) +
            (C_tail * mixedSmoothNorm s μ f + C_2B * mixedSmoothNorm s μ f) *
              (C_2A * n ^ (2 - β₁) * Real.log n)) := by
        refine hdec.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hin) (by positivity))
        exact (hbd_out n hn f hf).trans (le_mul_of_one_le_right hout_nn h1_log)
    _ = _ := by ring

/-- Critical bound at $\gamma = \gamma_{C, 2}$ for any $r_2 < r_1$ (covering both Case II
$\gamma = \gamma_{C, 12}$ and Case III $\gamma = \gamma_{C, 2}$). -/
private lemma boundErrHCC_lt_crit2 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f -
          hcTruncC r₁ r₂ n (γC₂ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
          (Real.log n) ^ (1 - 1 / s) := by
  obtain ⟨hr₁, hr_diff, hβ₁_gt2, hβ₂_gt2, hc1, h12, _⟩ := lt_beta_props hs hr₂ hr hμ
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  set γ := γC₂ r₁ r₂ s μ
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
  have hγ_ge1 : 1 ≤ γ := hc1.trans h12.le
  have hγ_eq : γ = β₂ / β₁ := by dsimp [γ]; rw [γC₂_def]
  have hb_eq : γ * β₁ - β₂ + 1 = 1 := by
    rw [hγ_eq, div_mul_cancel₀ _ (by linarith)]; ring
  have hb_gt : -1 < γ * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) -
      (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) + 1 := by
    have : γ * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) -
        (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) + 1 = γ * β₁ - β₂ + 1 := rfl
    linarith [hb_eq]
  have hθ_pos : -1 < 1 - β₁ + (β₂ - 2) / γ := by
    have hlt_β : β₁ < β₂ := by dsimp [β₁, β₂]; linarith
    have h1 : (β₂ - 2) / γ = β₁ * (β₂ - 2) / β₂ := by
      rw [hγ_eq]; field_simp [show (0 : ℝ) < β₁ by linarith, show (0 : ℝ) < β₂ by linarith]
    have h2 : β₁ - 2 < β₁ * (β₂ - 2) / β₂ := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨C_tail, hC_tail, hbd_A⟩ := innerRemA_le hs hr₁ hr₂ hr.le hμ hγ_ge1
  obtain ⟨C_out, hC_out, hbd_out⟩ := outer_rem_tsum_le_nonlog hs hr₁ hr₂ hr.le hμ hγ_ge1 hθ_pos
  obtain ⟨C_2A, hC_2A, hbd_2A⟩ :=
    (shift_2A_bound hs hr₁ hr₂ hr.le hμ hγ_ge1).1 (Or.inr ⟨hb_gt, hθ_pos⟩)
  obtain ⟨C_2B, hC_2B, hbd_2B⟩ := inner_rem_band_eq_le hs hr₁ hr₂ hr.le hμ hγ_ge1 rfl
  have hexp_eq : 2 - β₁ = -μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2 := by dsimp [β₁]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_nn : 0 ≤ 1 - 1 / s := by linarith
  refine ⟨(2 : ℝ) ^ (r₁ + r₂ + 1) *
      ((C_out + C_tail * C_2A) * (Real.log 2) ^ (-(1 - 1 / s)) + C_2B * C_2A),
    by positivity, fun n hn f hf ↦ ?_⟩
  have hdec := norm_mixedDerivC_sub_hcTruncC_decomp (n := n) hs hr₂ hr.le hμ hγ_ge1 hf
  have hn_pos : 0 < n := by linarith
  have h1_log : (1 : ℝ) ≤ (Real.log 2) ^ (-(1 - 1 / s)) * (Real.log n) ^ (1 - 1 / s) := by
    simpa using rpow_log_le_of_le (β := 0) (α := 1 - 1 / s) hexp_nn hn
  have hlog_nn : 0 ≤ (Real.log n) ^ (1 - 1 / s) :=
    Real.rpow_nonneg (hlog2_pos.trans_le (Real.log_le_log two_pos hn)).le _
  have hin := inner_shift_sum_subcrit_le
    (mul_nonneg hC_tail.le (mixedSmoothNorm_nonneg s μ f))
    (mul_nonneg (mul_nonneg hC_2B.le (mixedSmoothNorm_nonneg s μ f)) hlog_nn)
    (fun lm hlm ↦ hbd_A n hn lm hlm f hf)
    (fun lm hlm ↦ by
      have hB := hbd_2B n hn lm.1 lm.2 hlm f hf
      have hpowB : ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂) = 1 := by
        rw [show γ * β₁ - β₂ = 0 by linarith [hb_eq], Real.rpow_zero]
      calc _ ≤ C_2B * mixedSmoothNorm s μ f * n ^ (-β₁) * (Real.log n) ^ (1 - 1 / s) := hB
        _ = (C_2B * mixedSmoothNorm s μ f * (Real.log n) ^ (1 - 1 / s)) *
              n ^ (-β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (γ * β₁ - β₂) := by rw [hpowB]; ring)
    (hbd_2A n hn)
  rw [← hexp_eq]
  have hcoef_nn : 0 ≤ (C_out + C_tail * C_2A) * mixedSmoothNorm s μ f * n ^ (2 - β₁) :=
    mul_nonneg (mul_nonneg (by positivity) (mixedSmoothNorm_nonneg s μ f)) (by positivity)
  calc _ ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) *
          ((C_out + C_tail * C_2A) * mixedSmoothNorm s μ f * n ^ (2 - β₁) *
              ((Real.log 2) ^ (-(1 - 1 / s)) * (Real.log n) ^ (1 - 1 / s)) +
            C_2B * C_2A * mixedSmoothNorm s μ f * n ^ (2 - β₁) * (Real.log n) ^ (1 - 1 / s)) := by
        refine hdec.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc _ ≤ C_out * mixedSmoothNorm s μ f * n ^ (2 - β₁) +
                (C_tail * mixedSmoothNorm s μ f +
                  C_2B * mixedSmoothNorm s μ f * (Real.log n) ^ (1 - 1 / s)) *
                  (C_2A * n ^ (2 - β₁)) :=
              add_le_add (hbd_out n hn f hf) hin
          _ = (C_out + C_tail * C_2A) * mixedSmoothNorm s μ f * n ^ (2 - β₁) +
                C_2B * C_2A * mixedSmoothNorm s μ f * n ^ (2 - β₁) * (Real.log n) ^ (1 - 1 / s) :=
              by ring
          _ ≤ _ := add_le_add (le_mul_of_one_le_right hcoef_nn h1_log) le_rfl
    _ = _ := by ring

/-- Critical bound at $\gamma = \gamma_{C, 3}$ for any $r_2 < r_1$ (covering both Case II
$\gamma = \gamma_{C, 13}$ and Case III $\gamma = \gamma_{C, 3}$). -/
private lemma boundErrHCC_lt_crit3 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f -
          hcTruncC r₁ r₂ n (γC₃ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) * Real.log n := by
  obtain ⟨hr₁, _, hβ₁_gt2, hβ₂_gt2, hc1, h12, hγ_gt2⟩ := lt_beta_props hs hr₂ hr hμ
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  set γ := γC₃ r₁ r₂ s μ
  have hγ_ge1 : 1 ≤ γ := hc1.trans (h12.trans hγ_gt2).le
  have hγ_pos : 0 < γ := by linarith
  have hnum3 : μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2 = β₂ - 2 := by dsimp [β₂]; ring
  have hden3 : μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2 = β₁ - 2 := by dsimp [β₁]; ring
  have hγ_eq : γ = (β₂ - 2) / (β₁ - 2) := by dsimp [γ]; rw [γC₃_def, hnum3, hden3]
  have hθ_eq : 1 - β₁ + (β₂ - 2) / γ = -1 := by
    have : (β₂ - 2) / γ = β₁ - 2 := by
      rw [hγ_eq]; field_simp [show (0 : ℝ) < β₂ - 2 by linarith, show (0 : ℝ) < β₁ - 2 by linarith]
    linarith
  have hb_gt : -1 < γ * β₁ - β₂ + 1 := by
    have hgt1 : γC₁ r₁ r₂ s μ < γ := h12.trans hγ_gt2
    rw [γC₁_def, hnum3] at hgt1
    have : β₂ - 2 < γ * β₁ := (div_lt_iff₀ (by linarith)).mp hgt1
    linarith
  obtain ⟨C_tail, hC_tail, hbd_A⟩ := innerRemA_le hs hr₁ hr₂ hr.le hμ hγ_ge1
  obtain ⟨C_out, hC_out, hbd_out⟩ := outer_rem_tsum_le_log hs hr₁ hr₂ hr.le hμ hγ_ge1 hθ_eq
  obtain ⟨C_2A, hC_2A, hbd_2A⟩ :=
    (shift_2A_bound hs hr₁ hr₂ hr.le hμ hγ_ge1).2 (Or.inr ⟨hb_gt, hθ_eq⟩)
  obtain ⟨C_2B, hC_2B, hbd_2B⟩ := inner_rem_band_gt_le hs hr₁ hr₂ hr.le hμ hγ_ge1 hγ_gt2
  have hθ_shB : 1 + (β₂ / γ - β₁) - ((1 : ℝ) + 1) / γ = -1 := by
    have : 1 + (β₂ / γ - β₁) - ((1 : ℝ) + 1) / γ = 1 - β₁ + (β₂ - 2) / γ := by
      field_simp [hγ_pos.ne']; ring
    rw [this, hθ_eq]
  obtain ⟨C_shB, hC_shB, hbd_shB⟩ :=
    Real.sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt hr₁ hr₂ hγ_pos
      (by norm_num : (-1 : ℝ) < 1) hθ_shB
  have hexp_eq : 2 - β₁ = -μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2 := by dsimp [β₁]; ring
  refine ⟨(2 : ℝ) ^ (r₁ + r₂ + 1) * (C_out + C_tail * C_2A + C_2B * C_shB),
    by positivity, fun n hn f hf ↦ ?_⟩
  have hdec := norm_mixedDerivC_sub_hcTruncC_decomp (n := n) hs hr₂ hr.le hμ hγ_ge1 hf
  have hn_pos : 0 < n := by linarith
  have hin := inner_shift_sum_supercrit_le hn_pos.le
    (mul_nonneg hC_tail.le (mixedSmoothNorm_nonneg s μ f))
    (mul_nonneg hC_2B.le (mixedSmoothNorm_nonneg s μ f))
    (fun lm hlm ↦ hbd_A n hn lm hlm f hf)
    (fun lm hlm ↦ hbd_2B n hn lm.1 lm.2 hlm f hf) (hbd_2A n hn) (hbd_shB n hn)
  have hpow_shB : (C_2B * mixedSmoothNorm s μ f) * n ^ (-β₂ / γ) *
      (C_shB * n ^ (2 + (β₂ / γ - β₁)) * Real.log n) =
      C_2B * mixedSmoothNorm s μ f * (C_shB * n ^ (2 - β₁) * Real.log n) := by
    calc _ = C_2B * mixedSmoothNorm s μ f *
            (C_shB * (n ^ (-β₂ / γ) * n ^ (2 + (β₂ / γ - β₁))) * Real.log n) := by ring
      _ = _ := by rw [← Real.rpow_add hn_pos, show -β₂ / γ + (2 + (β₂ / γ - β₁)) = 2 - β₁ by ring]
  rw [hpow_shB] at hin
  rw [← hexp_eq]
  calc _ ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) * (C_out * mixedSmoothNorm s μ f * n ^ (2 - β₁) * Real.log n +
          ((C_tail * mixedSmoothNorm s μ f) * (C_2A * n ^ (2 - β₁) * Real.log n) +
            C_2B * mixedSmoothNorm s μ f * (C_shB * n ^ (2 - β₁) * Real.log n))) :=
        hdec.trans
          (mul_le_mul_of_nonneg_left (add_le_add (hbd_out n hn f hf) hin) (by positivity))
    _ = _ := by ring

/-! ### Public Theorems of Lemma 3.1 -/

/-- Lemma 3.1 (Case I): Approximation error of hyperbolic-cross truncation in $C(Q)$
when $r_1 = r_2$ and $\gamma = 1$. -/
theorem lemma_boundErrHCC_eq {r₁ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₁ f - hcTruncC r₁ r₁ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
          (Real.log n) ^ (2 - 1 / s) := by
  set β := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  have hs_pos : 0 < s := by linarith
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hβ_gt2 : 2 < β := by dsimp [β]; linarith
  have hθ_eq : 1 - β + (β - 2) / (1 : ℝ) = -1 := by ring
  have hb_gt : -1 < (1 : ℝ) * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) -
      (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) + 1 := by linarith
  have hγ2_eq : (1 : ℝ) = γC₂ r₁ r₁ s μ := by
    rw [γC₂_def, div_self (by dsimp [β] at hβ_gt2; linarith)]
  obtain ⟨C_tail, hC_tail, hbd_A⟩ := innerRemA_le hs hr₁ hr₁ le_rfl hμ (le_refl (1 : ℝ))
  obtain ⟨C_out, hC_out, hbd_out⟩ := outer_rem_tsum_le_log hs hr₁ hr₁ le_rfl hμ le_rfl hθ_eq
  obtain ⟨C_2A, hC_2A, hbd_2A⟩ :=
    (shift_2A_bound hs hr₁ hr₁ le_rfl hμ le_rfl).2 (Or.inr ⟨hb_gt, hθ_eq⟩)
  obtain ⟨C_2B, hC_2B, hbd_2B⟩ := inner_rem_band_eq_le hs hr₁ hr₁ le_rfl hμ le_rfl hγ2_eq
  have hexp_eq : 2 - β = -μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2 := by dsimp [β]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(2 : ℝ) ^ (r₁ + r₁ + 1) *
      ((C_out + C_tail * C_2A) * (Real.log 2) ^ (1 / s - 1) + C_2B * C_2A),
    by positivity, fun n hn f hf ↦ ?_⟩
  have hdec := norm_mixedDerivC_sub_hcTruncC_decomp (n := n) hs hr₁ le_rfl hμ le_rfl hf
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := hlog2_pos.trans_le (Real.log_le_log two_pos hn)
  have hlog_le : Real.log n ≤ (Real.log 2) ^ (1 / s - 1) * (Real.log n) ^ (2 - 1 / s) := by
    have h1 := rpow_log_le_of_le (by linarith : (1 : ℝ) ≤ 2 - 1 / s) hn
    rwa [Real.rpow_one, show (1 : ℝ) - (2 - 1 / s) = 1 / s - 1 by ring] at h1
  have hlog_prod : Real.log n * (Real.log n) ^ (1 - 1 / s) = (Real.log n) ^ (2 - 1 / s) := by
    conv_lhs => lhs; rw [← Real.rpow_one (Real.log n)]
    rw [← Real.rpow_add hlog_pos, show (1 : ℝ) + (1 - 1 / s) = 2 - 1 / s by ring]
  have hlog_nn : 0 ≤ (Real.log n) ^ (1 - 1 / s) := Real.rpow_nonneg hlog_pos.le _
  have hin := inner_shift_sum_subcrit_le
    (mul_nonneg hC_tail.le (mixedSmoothNorm_nonneg s μ f))
    (mul_nonneg (mul_nonneg hC_2B.le (mixedSmoothNorm_nonneg s μ f)) hlog_nn)
    (fun lm hlm ↦ hbd_A n hn lm hlm f hf)
    (fun lm hlm ↦ by
      have hB := hbd_2B n hn lm.1 lm.2 hlm f hf
      have hpowB : ((lm.2 + r₁ : ℕ) : ℝ) ^ ((1 : ℝ) * β - β) = 1 := by
        rw [show (1 : ℝ) * β - β = 0 by ring, Real.rpow_zero]
      calc _ ≤ C_2B * mixedSmoothNorm s μ f * n ^ (-β) * (Real.log n) ^ (1 - 1 / s) := hB
        _ = (C_2B * mixedSmoothNorm s μ f * (Real.log n) ^ (1 - 1 / s)) *
              n ^ (-β) * ((lm.2 + r₁ : ℕ) : ℝ) ^ ((1 : ℝ) * β - β) := by rw [hpowB]; ring)
    (hbd_2A n hn)
  rw [← hexp_eq]
  have hcoef_nn : 0 ≤ (C_out + C_tail * C_2A) * mixedSmoothNorm s μ f * n ^ (2 - β) :=
    mul_nonneg (mul_nonneg (by positivity) (mixedSmoothNorm_nonneg s μ f)) (by positivity)
  calc _ ≤ (2 : ℝ) ^ (r₁ + r₁ + 1) *
          ((C_out + C_tail * C_2A) * mixedSmoothNorm s μ f * n ^ (2 - β) *
              ((Real.log 2) ^ (1 / s - 1) * (Real.log n) ^ (2 - 1 / s)) +
            C_2B * C_2A * mixedSmoothNorm s μ f * n ^ (2 - β) * (Real.log n) ^ (2 - 1 / s)) := by
        refine hdec.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc _ ≤ C_out * mixedSmoothNorm s μ f * n ^ (2 - β) * Real.log n +
                (C_tail * mixedSmoothNorm s μ f +
                  C_2B * mixedSmoothNorm s μ f * (Real.log n) ^ (1 - 1 / s)) *
                  (C_2A * n ^ (2 - β) * Real.log n) :=
              add_le_add (hbd_out n hn f hf) hin
          _ = (C_out + C_tail * C_2A) * mixedSmoothNorm s μ f * n ^ (2 - β) * Real.log n +
                C_2B * C_2A * mixedSmoothNorm s μ f * n ^ (2 - β) *
                  (Real.log n * (Real.log n) ^ (1 - 1 / s)) := by ring
          _ ≤ _ := by
              rw [hlog_prod]
              exact add_le_add (mul_le_mul_of_nonneg_left hlog_le hcoef_nn) le_rfl
    _ = _ := by ring

/-- Lemma 3.1 (Case II, non-critical regimes): Approximation error of hyperbolic-cross truncation
in $C(Q)$ when $r_1 = r_2 + 1$ and
$\gamma \in (1, \gamma_{C, 12}) \cup (\gamma_{C, 12}, \gamma_{C, 13})$. -/
theorem lemma_boundErrHCC_succ_reg {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hγ : (1 < γ ∧ γ < γC₁₂ r₁ s μ) ∨ (γC₁₂ r₁ s μ < γ ∧ γ < γC₁₃ r₁ s μ)) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) := by
  obtain ⟨h1, h2, h3⟩ := γC_succ_eq hr hμ
  refine boundErrHCC_lt_reg_master hs hr₂ (by omega) hμ ?_
  rw [h1, h2, h3]
  rcases hγ with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Lemma 3.1 (Case II, $\gamma = 1$): Approximation error of hyperbolic-cross truncation
in $C(Q)$ when $r_1 = r_2 + 1$ and $\gamma = 1$. -/
theorem lemma_boundErrHCC_succ_one {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) * Real.log n := by
  obtain ⟨c, hc, hbd⟩ := boundErrHCC_lt_crit1 hs hr₂ (by omega) hμ
  refine ⟨c, hc, fun n hn f hf ↦ ?_⟩
  have h1 := hbd n hn f hf
  rwa [(γC_succ_eq hr hμ).1] at h1

/-- Lemma 3.1 (Case II, $\gamma = \gamma_{C, 13}$): Approximation error of hyperbolic-cross
truncation in $C(Q)$ when $r_1 = r_2 + 1$ and $\gamma = \gamma_{C, 13}$. -/
theorem lemma_boundErrHCC_succ_crit3 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f -
          hcTruncC r₁ r₂ n (γC₁₃ r₁ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) * Real.log n := by
  obtain ⟨c, hc, hbd⟩ := boundErrHCC_lt_crit3 hs hr₂ (by omega) hμ
  refine ⟨c, hc, fun n hn f hf ↦ ?_⟩
  have h1 := hbd n hn f hf
  rwa [(γC_succ_eq hr hμ).2.2] at h1

/-- Lemma 3.1 (Case II, $\gamma = \gamma_{C, 12}$): Approximation error of hyperbolic-cross
truncation in $C(Q)$ when $r_1 = r_2 + 1$ and $\gamma = \gamma_{C, 12}$. -/
theorem lemma_boundErrHCC_succ_crit2 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₁ = r₂ + 1) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f -
          hcTruncC r₁ r₂ n (γC₁₂ r₁ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
          (Real.log n) ^ (1 - 1 / s) := by
  obtain ⟨c, hc, hbd⟩ := boundErrHCC_lt_crit2 hs hr₂ (by omega) hμ
  refine ⟨c, hc, fun n hn f hf ↦ ?_⟩
  have h1 := hbd n hn f hf
  rwa [(γC_succ_eq hr hμ).2.1] at h1

/-- Lemma 3.1 (Case III, non-critical regimes): Approximation error of hyperbolic-cross
truncation in $C(Q)$ when $r_2 + 1 < r_1$ and
$\gamma \in [1, \gamma_{C, 1}) \cup (\gamma_{C, 1}, \gamma_{C, 2})
\cup (\gamma_{C, 2}, \gamma_{C, 3})$. -/
theorem lemma_boundErrHCC_gt_succ_reg {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ + 1 < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hγ : (1 ≤ γ ∧ γ < γC₁ r₁ r₂ s μ) ∨
      (γC₁ r₁ r₂ s μ < γ ∧ γ < γC₂ r₁ r₂ s μ) ∨
      (γC₂ r₁ r₂ s μ < γ ∧ γ < γC₃ r₁ r₂ s μ)) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f - hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) :=
  boundErrHCC_lt_reg_master hs hr₂ (by omega) hμ hγ

/-- Lemma 3.1 (Case III, $\gamma = \gamma_{C, 1}$): Approximation error of hyperbolic-cross
truncation in $C(Q)$ when $r_2 + 1 < r_1$ and $\gamma = \gamma_{C, 1}$. -/
theorem lemma_boundErrHCC_gt_succ_crit1 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ + 1 < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f -
          hcTruncC r₁ r₂ n (γC₁ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) * Real.log n :=
  boundErrHCC_lt_crit1 hs hr₂ (by omega) hμ

/-- Lemma 3.1 (Case III, $\gamma = \gamma_{C, 3}$): Approximation error of hyperbolic-cross
truncation in $C(Q)$ when $r_2 + 1 < r_1$ and $\gamma = \gamma_{C, 3}$. -/
theorem lemma_boundErrHCC_gt_succ_crit3 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ + 1 < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f -
          hcTruncC r₁ r₂ n (γC₃ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) * Real.log n :=
  boundErrHCC_lt_crit3 hs hr₂ (by omega) hμ

/-- Lemma 3.1 (Case III, $\gamma = \gamma_{C, 2}$): Approximation error of hyperbolic-cross
truncation in $C(Q)$ when $r_2 + 1 < r_1$ and $\gamma = \gamma_{C, 2}$. -/
theorem lemma_boundErrHCC_gt_succ_crit2 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ + 1 < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivC r₁ r₂ f -
          hcTruncC r₁ r₂ n (γC₂ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 3 / 2) *
          (Real.log n) ^ (1 - 1 / s) :=
  boundErrHCC_lt_crit2 hs hr₂ (by omega) hμ

end Papers.arxiv_2309_09710
