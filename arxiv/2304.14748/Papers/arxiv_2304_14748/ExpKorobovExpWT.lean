module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.ExpKorobovExpBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Exponential `(s, t)`-Weak Tractability for Exponential-Weight Korobov Spaces

Proves the non-entropy exponential `(s, t)`-weak tractability characterizations and sufficiency
bounds for `ExpKorobovSpace d ω₀ a b` under both `abs` and `nor`:
* `s ≥ 1, t = 1` (`expKorobov_expSTWT_s_ge_one_t_one_of_tendsto`);
* `0 < s < 1, 0 < t ≤ 1` (`expKorobov_expSTWT_lt_one_s_le_one_t_iff`);
* `s = 1, 0 < t < 1` (`expKorobov_expSTWT_one_lt_one_of_tendsto` and the box lower-bound
  contradiction `expKorobov_expSTWT_one_lt_one_case2_contra`);
* `1 < s, 0 < t < 1` (`expKorobov_expSTWT_gt_one_lt_one_of_tendsto`).

## Main declarations

* `Papers.arxiv_2304_14748.expKorobov_expSTWT_s_ge_one_t_one_of_tendsto`
* `Papers.arxiv_2304_14748.expKorobov_expSTWT_lt_one_s_le_one_t_iff`
* `Papers.arxiv_2304_14748.expKorobov_expSTWT_one_lt_one_of_tendsto`
* `Papers.arxiv_2304_14748.expKorobov_expSTWT_one_lt_one_case2_contra`
* `Papers.arxiv_2304_14748.expKorobov_expSTWT_gt_one_lt_one_of_tendsto`

## Source correspondence

From `main.tex` (`arXiv:2304.14748v1`, Section 5, Subsection 5.2):
* Theorem 5.4 Part 2 and Theorem 5.6 Part 4:
  `expKorobov_expSTWT_s_ge_one_t_one_of_tendsto`.
* Theorem 5.6 Part 5 and Theorem 5.8 Part 3 (`main.tex:1812-1817`):
  `expKorobov_expSTWT_lt_one_s_le_one_t_iff`.
* Theorem 5.6 Part 6 and Theorem 5.8 Part 4 (`main.tex:1820-1823`):
  `expKorobov_expSTWT_one_lt_one_of_tendsto`, `expKorobov_expSTWT_one_lt_one_case2_contra`.
* Theorem 5.6 Part 7 and Theorem 5.8 Part 5 (`main.tex:1826-1830`):
  `expKorobov_expSTWT_gt_one_lt_one_of_tendsto`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Sublinear Exponential-Ratio, Trace-Logarithm, and Harmonic-Tail Helpers -/

section Helpers

private lemma rpow_term_lt_of_ge {c a b δ X : ℝ} (hc : 0 ≤ c) (hab : a < b) (hδ : 0 < δ)
    (hX : max 1 ((3 * (c + 1) / δ) ^ (1 / (b - a))) ≤ X) :
    c * X ^ a < (δ / 3) * X ^ b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hX)
  have hpow : 3 * (c + 1) / δ ≤ X ^ (b - a) := calc
    3 * (c + 1) / δ = ((3 * (c + 1) / δ) ^ (1 / (b - a))) ^ (b - a) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hba.ne', Real.rpow_one]
    _ ≤ X ^ (b - a) := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hX) hba.le
  have h1 : c + 1 ≤ (δ / 3) * X ^ (b - a) := by
    have := mul_le_mul_of_nonneg_left hpow (show 0 ≤ δ / 3 by positivity)
    rwa [show (δ / 3) * (3 * (c + 1) / δ) = c + 1 by field_simp [hδ.ne']] at this
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hX_pos a).le
  rw [mul_assoc, ← Real.rpow_add hX_pos, sub_add_cancel] at h2
  linarith [Real.rpow_pos_of_pos hX_pos a]

private lemma const_lt_rpow_of_ge {c b δ X : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hδ : 0 < δ)
    (hX : max 1 ((3 * (c + 1) / δ) ^ (1 / b)) ≤ X) : c < (δ / 3) * X ^ b := by
  simpa using rpow_term_lt_of_ge (a := 0) hc hb hδ (by rw [sub_zero]; exact hX)

private lemma one_le_tsum_univariate {ω₀ α β : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hα : 0 < α) (hβ : 0 < β) : 1 ≤ ∑' m : ℤ, ω₀ ^ (α * |(m : ℝ)| ^ β) := by
  linarith [one_add_two_rpow_le_tsum hω₀ hω₁ hα hβ, (Real.rpow_pos_of_pos hω₀ α).le]

private lemma log_le_of_le_one_add {z u : ℝ} (hz : 0 < z) (h : z ≤ 1 + u) : Real.log z ≤ u := by
  linarith [Real.log_le_sub_one_of_pos hz]

private lemma exp_stwt_ratio_lt_of_bound {c₁ c₂ c₃ α₁ α β₁ β : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hα₁ : 0 < α₁) (hα : α₁ < α) (hβ₁ : 0 < β₁) (hβ : β₁ < β) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      M ≤ ε⁻¹ + (d : ℝ) →
        c₁ * (1 + Real.log ε⁻¹) ^ α₁ + c₂ * (d : ℝ) ^ β₁ + c₃ <
          δ * ((1 + Real.log ε⁻¹) ^ α + (d : ℝ) ^ β) := by
  intro δ hδ
  let A : ℝ := max 1 ((3 * (c₁ + 1) / δ) ^ (1 / (α - α₁)))
  let B : ℝ := max 1 ((3 * (c₂ + 1) / δ) ^ (1 / (β - β₁)))
  let C_bnd : ℝ := c₁ * A ^ α₁ + c₂ * B ^ β₁ + c₃
  have hC_nn : 0 ≤ C_bnd := by positivity
  let L₁ : ℝ := max A (max 1 ((3 * (C_bnd + 1) / δ) ^ (1 / α)))
  let D₁ : ℝ := max B (max 1 ((3 * (C_bnd + 1) / δ) ^ (1 / β)))
  refine ⟨2 * Real.exp L₁ + 2 * D₁, fun d ε hd hε hε1 hM ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let L : ℝ := 1 + Real.log ε⁻¹
  have hL_pos : 0 < L := by linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
  have hLa_pos : 0 < (δ / 3) * L ^ α := by positivity
  have hdb_pos : 0 < (δ / 3) * (d : ℝ) ^ β := by positivity
  have h0A : 0 ≤ c₁ * A ^ α₁ := (by positivity); have h0B : 0 ≤ c₂ * B ^ β₁ := by positivity
  rcases le_or_gt (Real.exp L₁) ε⁻¹ with hε_big | hε_small
  · have hL1_le : L₁ ≤ L := by
      linarith [(Real.log_exp L₁).symm.trans_le (Real.log_le_log (Real.exp_pos _) hε_big)]
    have h1 := rpow_term_lt_of_ge hc₁ hα hδ ((le_max_left _ _).trans hL1_le)
    have hC := const_lt_rpow_of_ge hC_nn (hα₁.trans hα) hδ ((le_max_right _ _).trans hL1_le)
    have h2 : c₂ * (d : ℝ) ^ β₁ ≤ c₂ * B ^ β₁ + (δ / 3) * (d : ℝ) ^ β := by
      rcases le_or_gt B (d : ℝ) with hBd | hBd
      · linarith [rpow_term_lt_of_ge hc₂ hβ hδ hBd]
      · linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd_pos.le hBd.le hβ₁.le) hc₂]
    dsimp [C_bnd] at hC; linarith
  · have hd_big : D₁ ≤ (d : ℝ) := by
      have : 0 ≤ D₁ := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
      linarith [(Real.exp_pos L₁).le]
    have h2 := rpow_term_lt_of_ge hc₂ hβ hδ ((le_max_left _ _).trans hd_big)
    have hC := const_lt_rpow_of_ge hC_nn (hβ₁.trans hβ) hδ ((le_max_right _ _).trans hd_big)
    have h1 : c₁ * L ^ α₁ ≤ c₁ * A ^ α₁ + (δ / 3) * L ^ α := by
      rcases le_or_gt A L with hAL | hAL
      · linarith [rpow_term_lt_of_ge hc₁ hα hδ hAL]
      · linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_pos.le hAL.le hα₁.le) hc₁]
    dsimp [C_bnd] at hC; linarith

private lemma abs_div_log_lt_of_ne {n : ℕ} {s t : ℝ} {d : ℕ} {ε δ : ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (h : n ≠ 0 → Real.log (n : ℝ) < δ * ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t)) :
    |Real.log (n : ℝ) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t)| < δ := by
  by_cases hn0 : n = 0
  · simp [hn0, hδ]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    have hL : 0 < 1 + Real.log ε⁻¹ := by
      linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
    have hden : 0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; positivity
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hn1) hden.le)]
    exact (div_lt_iff₀ hden).mpr (h hn0)

private lemma log_expKorobovWorstAll_abs_le_of_rpow_trace {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {d : ℕ} (hd : 1 ≤ d)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {ε : ℝ} (hε0 : 0 < ε)
    (hne :
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε ≠ 0) :
    let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
    Real.log (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) ≤
      ((2 * τ) / (1 - τ)) * Real.log ε⁻¹ + (1 / (1 - τ)) *
        ∑ j : Fin d, Real.log (∑' m : ℤ, ω₀ ^ (τ * a j.1 * |(m : ℝ)| ^ (b j.1))) := by
  intro _ _
  have hn1 : (1 : ℝ) ≤ (expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne)
  have htr := infoComplexity_le_of_rpow_trace hp d hd hτ0 hτ1 ErrorCriterion.abs hε0
  dsimp only at htr
  rw [criVal_abs, Real.one_rpow, mul_one, tsum_expKorobovWeight_inv_sq (hp.scale_a hτ0) d] at htr
  have hf_pos : ∀ j : Fin d, 0 < ∑' m : ℤ, ω₀ ^ (τ * a j.1 * |(m : ℝ)| ^ (b j.1)) := fun j ↦
    lt_of_lt_of_le zero_lt_one (one_le_tsum_univariate hp.ω₀_pos hp.ω₀_lt_one
      (mul_pos hτ0 (hp.a_pos j.1)) (hp.b_pos j.1))
  have hprod_pos : 0 < ∏ j : Fin d, ∑' m : ℤ, ω₀ ^ (τ * a j.1 * |(m : ℝ)| ^ (b j.1)) :=
    Finset.prod_pos fun j _ ↦ hf_pos j
  have hlog_le := Real.log_le_log (lt_of_lt_of_le zero_lt_one hn1) htr
  rwa [Real.log_mul (Real.rpow_pos_of_pos hε0 _).ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
    Real.log_rpow hε0, Real.log_rpow hprod_pos, Real.log_prod fun j _ ↦ (hf_pos j).ne',
    show -(2 * τ) / (1 - τ) * Real.log ε = ((2 * τ) / (1 - τ)) * Real.log ε⁻¹ by
      rw [Real.log_inv]; ring] at hlog_le

private lemma card_filter_fin_lt_le (d J : ℕ) :
    (Finset.univ.filter (fun j : Fin d ↦ j.1 < J)).card ≤ J :=
  (Finset.card_le_card_of_injOn Fin.val
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range J)

private lemma sum_filter_le_Ico {d a : ℕ} {S : Finset (Fin d)} (ha : ∀ j ∈ S, a ≤ j.1)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) : ∑ j ∈ S, f j.1 ≤ ∑ k ∈ Finset.Ico a d, f k := by
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ Fin.ext h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦
    let ⟨j, hj, h⟩ := Finset.mem_image.mp hk; h ▸ Finset.mem_Ico.mpr ⟨ha j hj, j.2⟩)
    fun k _ _ ↦ hf k

private lemma sum_fin_split_lt {d : ℕ} (J : ℕ) (f : Fin d → ℝ) :
    ∑ j : Fin d, f j = (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < J), f j) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1), f j := by
  simpa [not_lt] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.1 < J) f).symm

private lemma log_tsum_univariate_le {ω₀ α₀ b_star α β : ℝ}
    (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1) (hα₀ : 0 < α₀) (hb_star : 0 < b_star)
    (hα : α₀ ≤ α) (hβ : b_star ≤ β) :
    Real.log (∑' m : ℤ, ω₀ ^ (α * |(m : ℝ)| ^ β)) ≤
      2 * (1 + tailGeomConst ω₀ α₀ b_star) * ω₀ ^ α :=
  log_le_of_le_one_add (zero_lt_one.trans_le (one_le_tsum_univariate hω₀ hω₁ (hα₀.trans_le hα)
    (hb_star.trans_le hβ))) (tsum_univariate_le_one_add_const hω₀ hω₁ hα₀ hb_star hα hβ)

private lemma sum_Ico_pred_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico a b, (F j - F (j - 1)) = F (b - 1) - F (a - 1) := by
  have hsh : Finset.Ico a b = Finset.image (fun k : ℕ ↦ a + k) (Finset.range (b - a)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - a, by omega, by omega⟩, fun ⟨k, _, h⟩ ↦ by omega⟩
  rw [hsh, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h),
    Finset.sum_congr rfl (fun k _ ↦ by congr 2 <;> omega : ∀ k ∈ Finset.range (b - a),
      F (a + k) - F (a + k - 1) = F (a - 1 + (k + 1)) - F (a - 1 + k)),
    Finset.sum_range_sub (fun k : ℕ ↦ F (a - 1 + k)) (b - a), add_zero,
    show a - 1 + (b - a) = b - 1 by omega]

private lemma sum_Ico_inv_sq_le_of_two_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ j ∈ Finset.Ico a b, ((j : ℝ) ^ 2)⁻¹ ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · have hterm : ∀ j ∈ Finset.Ico a b,
        ((j : ℝ) ^ 2)⁻¹ ≤ (-((j : ℝ)⁻¹)) - (-(((j - 1 : ℕ) : ℝ)⁻¹)) := fun j hj ↦ by
      have hj2 : 2 ≤ j := le_trans ha (Finset.mem_Ico.mp hj).1
      have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
      have hj2r : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj2
      rw [neg_sub_neg, inv_sub_inv hj1.ne' hj0.ne',
        show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
        sub_sub_cancel, one_div]
      exact inv_anti₀ (by nlinarith) (by nlinarith)
    have hsum := (Finset.sum_le_sum hterm).trans_eq
      (sum_Ico_pred_sub (by omega) hab.le (fun k : ℕ ↦ -((k : ℝ)⁻¹)))
    linarith [show (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg _)]

private lemma sum_Ico_one_inv_sq_le (d : ℕ) : ∑ j ∈ Finset.Ico 1 d, ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases le_or_gt d 1 with hd1 | hd1
  · rw [Finset.Ico_eq_empty_of_le hd1, Finset.sum_empty]; norm_num
  · rw [show Finset.Ico 1 d = insert 1 (Finset.Ico 2 d) by ext j; simp; omega,
      Finset.sum_insert (by simp)]
    have htail := sum_Ico_inv_sq_le_of_two_le (a := 2) (b := d) le_rfl
    norm_num at htail ⊢; linarith

private lemma expSTWT_s_one_of_tail_le {ω₀ : ℝ} {a b : ℕ → ℝ} (hp : IsExpKorobovParams ω₀ a b)
    {t : ℝ} (ht0 : 0 < t)
    (htail : ∀ {δ τ C_τ : ℝ}, 0 < δ → τ = min (1 / 2) (δ / 16) → 0 < C_τ →
      ∃ (J : ℕ) (C₀ c_d : ℝ), 0 ≤ C₀ ∧ 0 ≤ c_d ∧ c_d ≤ δ / 4 ∧ ∀ d : ℕ, 1 ≤ d →
        (1 / (1 - τ)) * (C_τ * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1),
          ω₀ ^ (τ * a j.1)) ≤ C₀ + c_d * (d : ℝ) ^ t) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    IsExpSTWT nAbs 1 t := by
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  intro nAbs δ hδ
  let τ : ℝ := min (1 / 2) (δ / 16)
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1τ_ge : (1 / 2 : ℝ) ≤ 1 - τ := by linarith [min_le_left (1 / 2) (δ / 16)]
  have hcoef_eps : (2 * τ) / (1 - τ) ≤ δ / 4 :=
    (div_le_div₀ (by positivity) (by linarith [min_le_right (1 / 2) (δ / 16)] : 2 * τ ≤ δ / 8)
      (by norm_num) h1τ_ge).trans_eq (by ring)
  let C_τ : ℝ := 2 * (1 + tailGeomConst ω₀ (τ * a 0) b_star)
  have hC_τ_pos : 0 < C_τ := by linarith [tailGeomConst_nonneg hp.ω₀_pos (τ * a 0) b_star]
  obtain ⟨J, C₀, c_d, hC₀_nn, _, hc_d_le, htail_bd⟩ := htail hδ rfl hC_τ_pos
  let C_tot : ℝ := (J : ℝ) * (C_τ / (1 - τ)) + C₀
  obtain ⟨M, hM⟩ := exp_stwt_ratio_lt_of_bound (c₁ := 0) (c₂ := 0) (c₃ := C_tot)
    le_rfl le_rfl (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (half_pos ht0) (half_lt_self ht0) (δ / 2) (half_pos hδ)
  refine ⟨M, fun d ε hd hε hε1 hlarge ↦ abs_div_log_lt_of_ne hd hε hε1 hδ fun hn0 ↦ ?_⟩
  let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have htr := log_expKorobovWorstAll_abs_le_of_rpow_trace hp hd hτ0 hτ1 hε hn0
  have hterm1 : ((2 * τ) / (1 - τ)) * Real.log ε⁻¹ ≤ (δ / 4) * (1 + Real.log ε⁻¹) :=
    (mul_le_mul_of_nonneg_right hcoef_eps (Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le))).trans
      (by linarith)
  have hlog_Z : ∀ j : ℕ,
      Real.log (∑' m : ℤ, ω₀ ^ (τ * a j * |(m : ℝ)| ^ (b j))) ≤ C_τ * ω₀ ^ (τ * a j) :=
    fun j ↦ log_tsum_univariate_le hp.ω₀_pos hp.ω₀_lt_one (mul_pos hτ0 hp.a_zero_pos) hb_star
      (mul_le_mul_of_nonneg_left (hp.a_mono (Nat.zero_le j)) hτ0.le) (hbi j)
  have hpart := sum_fin_split_lt J (fun j : Fin d ↦ (1 / (1 - τ)) * (C_τ * ω₀ ^ (τ * a j.1)))
  have hhead_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < J),
      (1 / (1 - τ)) * (C_τ * ω₀ ^ (τ * a j.1)) ≤ (J : ℝ) * (C_τ / (1 - τ)) := by
    have hle : ∀ j : Fin d, (1 / (1 - τ)) * (C_τ * ω₀ ^ (τ * a j.1)) ≤ C_τ / (1 - τ) :=
      fun j ↦ by
        have := Real.rpow_le_one hp.ω₀_pos.le hp.ω₀_lt_one.le (mul_pos hτ0 (hp.a_pos j.1)).le
        rw [show C_τ / (1 - τ) = (1 / (1 - τ)) * (C_τ * 1) by ring]; gcongr
    exact ((Finset.sum_le_sum fun j _ ↦ hle j).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_fin_lt_le d J)) (by positivity))
  have h1 : (1 / (1 - τ)) * ∑ j : Fin d,
      Real.log (∑' m : ℤ, ω₀ ^ (τ * a j.1 * |(m : ℝ)| ^ (b j.1))) ≤
      ∑ j : Fin d, (1 / (1 - τ)) * (C_τ * ω₀ ^ (τ * a j.1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (s := Finset.univ) fun (j : Fin d) _ ↦
      mul_le_mul_of_nonneg_left (hlog_Z j.1) (by positivity)
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1),
      (1 / (1 - τ)) * (C_τ * ω₀ ^ (τ * a j.1)) ≤ C₀ + (δ / 4) * (d : ℝ) ^ t := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact (htail_bd d hd).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hc_d_le (Real.rpow_nonneg hd_pos.le t)))
  have hC_lt := hM d ε hd hε hε1 hlarge
  simp only [zero_mul, zero_add, Real.rpow_one] at hC_lt
  rw [Real.rpow_one]; dsimp [C_tot] at hC_lt; change Real.log (nAbs d ε : ℝ) ≤ _ at htr
  linarith [show (0 : ℝ) < δ * ((1 + Real.log ε⁻¹) + (d : ℝ) ^ t) by
    have := Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le); positivity]

end Helpers

/-! ### 2. Part 4: `EXP-(s, 1)-WT` for `s ≥ 1` and `EXP-WT` -/

section ExpWTSGeOne

/-- **Theorem 5.4 (Part 2) / Theorem 5.6 (Part 4) (Sufficiency)**: if `a j → ∞`, then
`ExpKorobovSpace d ω₀ a b` is `EXP-WT` and `EXP-(s, 1)-WT` for all `s ≥ 1`, under both `abs`
and `nor`. -/
theorem expKorobov_expSTWT_s_ge_one_t_one_of_tendsto {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s : ℝ} (hs : 1 ≤ s)
    (htend : Tendsto a atTop atTop) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦ let _ := factExpKorobovPos hp d;
      let _ := factExpKorobovSum hp d; expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    let nNor : ℕ → ℝ → ℕ := fun d ε ↦ let _ := factExpKorobovPos hp d;
      let _ := factExpKorobovSum hp d; expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
    IsExpWT nAbs ∧ IsExpWT nNor ∧ IsExpSTWT nAbs s 1 ∧ IsExpSTWT nNor s 1 := by
  intro nAbs nNor
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  have hwt_abs : IsExpWT nAbs := by
    refine expSTWT_s_one_of_tail_le hp zero_lt_one fun {δ τ C_τ} hδ hτ_eq hC_τ_pos ↦ ?_
    have hτ0 : 0 < τ := hτ_eq ▸ lt_min (by norm_num) (by positivity)
    have h1τ_pos : 0 < 1 - τ := by linarith [hτ_eq ▸ min_le_left (1 / 2) (δ / 16)]
    let A_thr : ℝ := Real.log (4 * C_τ / ((1 - τ) * δ)) / (τ * Real.log ω₀⁻¹)
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (htend (Filter.eventually_ge_atTop A_thr))
    refine ⟨J, 0, δ / 4, le_rfl, by positivity, le_rfl, fun d _ ↦ ?_⟩
    have htail_j : ∀ j : ℕ, J ≤ j → (1 / (1 - τ)) * (C_τ * ω₀ ^ (τ * a j)) ≤ δ / 4 :=
      fun j hj ↦ by
        have := mul_le_mul_of_nonneg_left (hJ j hj) (mul_pos hτ0 hlogω).le
        rw [show (τ * Real.log ω₀⁻¹) * A_thr = Real.log (4 * C_τ / ((1 - τ) * δ)) by
          dsimp [A_thr]; exact mul_div_cancel₀ _ (mul_pos hτ0 hlogω).ne'] at this
        have hω_le : ω₀ ^ (τ * a j) ≤ ((1 - τ) * δ) / (4 * C_τ) := by
          rw [Real.rpow_def_of_pos hp.ω₀_pos,
            show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg],
            show ((1 - τ) * δ) / (4 * C_τ) = Real.exp (-Real.log (4 * C_τ / ((1 - τ) * δ))) by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]]
          exact Real.exp_le_exp.mpr (by linarith)
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω_le hC_τ_pos.le)
          (by positivity)).trans_eq (by field_simp [h1τ_pos.ne', hC_τ_pos.ne'])
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J ≤ j.1),
        (1 / (1 - τ)) * (C_τ * ω₀ ^ (τ * a j.1)) ≤ (d : ℝ) * (δ / 4) :=
      ((Finset.sum_le_sum fun (j : Fin d) hj ↦
        htail_j j.1 (Finset.mem_filter.mp hj).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))) (by positivity))
    rw [Finset.mul_sum, Finset.mul_sum, Real.rpow_one, zero_add]
    exact hsum_le.trans_eq (mul_comm _ _)
  have hstwt_abs : IsExpSTWT nAbs s 1 := fun δ hδ ↦ by
    obtain ⟨M, hM⟩ := hwt_abs δ hδ
    refine ⟨M, fun d ε hd hε hε1 hlarge ↦ abs_div_log_lt_of_ne hd hε hε1 hδ fun _ ↦ ?_⟩
    have hL1 : 1 ≤ 1 + Real.log ε⁻¹ := by linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hden_pos : 0 < (1 + Real.log ε⁻¹) ^ (1 : ℝ) + (d : ℝ) ^ (1 : ℝ) := by positivity
    exact ((div_lt_iff₀ hden_pos).mp (abs_lt.mp (hM d ε hd hε hε1 hlarge)).2).trans_le
      (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_le_rpow_of_exponent_le hL1 hs]) hδ.le)
  exact ⟨hwt_abs, expKorobov_expSTWT_nor_of_abs hp hwt_abs,
    hstwt_abs, expKorobov_expSTWT_nor_of_abs hp hstwt_abs⟩

end ExpWTSGeOne

/-! ### 3. Part 5: `EXP-(s, t)-WT` for `0 < s < 1` and `0 < t ≤ 1` -/

section ExpWTLtOne

private lemma rpow_exp_le_factorial_div {ω₀ x : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hx : 0 < x) (N : ℕ) :
    ω₀ ^ x ≤ ((N.factorial : ℝ) / (Real.log ω₀⁻¹) ^ N) * (x ^ N)⁻¹ := by
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hω₀).mpr hω₁)
  let u : ℝ := x * Real.log ω₀⁻¹
  have hexp_ge : u ^ N / (N.factorial : ℝ) ≤ Real.exp u :=
    (Finset.single_le_sum (f := fun i ↦ u ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans
      (Real.sum_le_exp_of_nonneg (mul_pos hx hlogω).le (N + 1))
  rw [Real.rpow_def_of_pos hω₀, show Real.log ω₀ * x = -u by
      rw [show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg]]; dsimp [u]; ring,
    Real.exp_neg]
  exact (inv_anti₀ (by positivity) hexp_ge).trans_eq (by
    dsimp [u]; rw [mul_pow, inv_div, div_eq_mul_inv, mul_inv]; ring)

private lemma exists_univ_tsum_le_of_lt_one {ω₀ b_star : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hb_star : 0 < b_star) :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ {β u : ℝ}, b_star ≤ β → 0 < u → u < 1 →
      ∑' m : ℤ, ω₀ ^ (u * |(m : ℝ)| ^ β) ≤ 1 + C_lo * u ^ (-b_star⁻¹) := by
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hω₀).mpr hω₁)
  let N_b : ℕ := Nat.ceil (2 / b_star)
  have hNb_ge : (2 : ℝ) ≤ b_star * (N_b : ℝ) := by
    linarith [(div_le_iff₀ hb_star).mp (Nat.le_ceil (2 / b_star))]
  let C_lo : ℝ := 2 * (1 + (N_b.factorial : ℝ)) * ((Real.log ω₀⁻¹) ^ (-b_star⁻¹) + 1)
  refine ⟨C_lo, by positivity, fun {β u} hβ hu0 hu1 ↦ ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hb_star hβ
  have hsum_β : Summable fun m : ℤ ↦ ω₀ ^ (u * |(m : ℝ)| ^ β) := by
    simpa only [expKorobovUnivariateWeight_inv_sq hω₀] using
      summable_expKorobovUnivariateWeight_inv_sq hω₀ hω₁ hu0 hβ_pos
  have hsum_b : Summable fun m : ℤ ↦ ω₀ ^ (u * |(m : ℝ)| ^ b_star) := by
    simpa only [expKorobovUnivariateWeight_inv_sq hω₀] using
      summable_expKorobovUnivariateWeight_inv_sq hω₀ hω₁ hu0 hb_star
  have hle_b : ∑' m : ℤ, ω₀ ^ (u * |(m : ℝ)| ^ β) ≤ ∑' m : ℤ, ω₀ ^ (u * |(m : ℝ)| ^ b_star) :=
    hsum_β.tsum_le_tsum (fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [Real.zero_rpow hβ_pos.ne', Real.zero_rpow hb_star.ne']
      · exact rpow_le_rpow_of_le_one_of_le hω₀ hω₁.le (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Int.one_le_abs hm) hβ) hu0.le))
      hsum_b
  have hpos_sum := summable_rpow_nat_add_rpow hω₀ hω₁ hu0 hb_star
  have htsum_eq : ∑' m : ℤ, ω₀ ^ (u * |(m : ℝ)| ^ b_star) =
      1 + 2 * ∑' n : ℕ, ω₀ ^ (u * (n + 1 : ℝ) ^ b_star) := by
    have hnn := hsum_b.comp_injective Nat.cast_injective
    have hng := hsum_b.comp_injective (fun x y (h : (-(x + 1 : ℕ) : ℤ) = -(y + 1 : ℕ)) ↦ by omega)
    have h0 := hnn.tsum_eq_zero_add
    simp only [Function.comp_apply, Nat.cast_zero, Int.cast_zero, abs_zero,
      Real.zero_rpow hb_star.ne', mul_zero, Real.rpow_zero] at h0
    rw [tsum_of_nat_of_neg_add_one hnn hng, h0]
    have h_abs : ∀ n : ℕ, |(n : ℝ) + 1| = (n : ℝ) + 1 := fun n ↦ abs_of_nonneg (by positivity)
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
      Nat.cast_one, abs_neg, h_abs, add_assoc, two_mul]
  let c : ℝ := u * Real.log ω₀⁻¹; have hc : 0 < c := mul_pos hu0 hlogω
  let M₁ : ℕ := Nat.ceil (c ^ (-b_star⁻¹))
  have hM₁_ge1 : 1 ≤ M₁ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hc _)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_ge1
  have hhead : ∑ n ∈ Finset.range M₁, ω₀ ^ (u * (n + 1 : ℝ) ^ b_star) ≤ (M₁ : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ Real.rpow_le_one hω₀.le hω₁.le (by positivity)).trans (by simp)
  have htail_le : (∑' n : ℕ, ω₀ ^ (u * ((n + M₁ : ℕ) + 1 : ℝ) ^ b_star)) ≤
      (N_b.factorial : ℝ) * (M₁ : ℝ) := by
    have hcM : 1 ≤ c * (M₁ : ℝ) ^ b_star := (mul_inv_cancel₀ hc.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left ((by rw [← Real.rpow_mul hc.le, neg_mul,
        inv_mul_cancel₀ hb_star.ne', Real.rpow_neg_one] : c⁻¹ = (c ^ (-b_star⁻¹)) ^ b_star).symm ▸
        Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hb_star.le) hc.le)
    have hpt : ∀ n : ℕ, ω₀ ^ (u * ((n + M₁ : ℕ) + 1 : ℝ) ^ b_star) ≤
        (N_b.factorial : ℝ) * (M₁ : ℝ) ^ 2 * (((n + M₁ + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun n ↦ by
      let y : ℝ := ((n + M₁ + 1 : ℕ) : ℝ); let x : ℝ := u * y ^ b_star
      have harg_eq : x * Real.log ω₀⁻¹ = (c * (M₁ : ℝ) ^ b_star) * (y / (M₁ : ℝ)) ^ b_star := by
        rw [Real.div_rpow (Nat.cast_nonneg _) hM₁_pos.le]
        dsimp [x, c, y]; field_simp [hM₁_pos.ne']
      have hpow_ge : (y / (M₁ : ℝ)) ^ 2 ≤ (x * Real.log ω₀⁻¹) ^ N_b := calc
        (y / (M₁ : ℝ)) ^ 2 = (y / (M₁ : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ (y / (M₁ : ℝ)) ^ (b_star * (N_b : ℝ)) := Real.rpow_le_rpow_of_exponent_le
            ((one_le_div hM₁_pos).mpr (by dsimp [y]; exact_mod_cast (by omega : M₁ ≤ n + M₁ + 1)))
            hNb_ge
        _ = ((y / (M₁ : ℝ)) ^ b_star) ^ N_b := by
            rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ ≤ (x * Real.log ω₀⁻¹) ^ N_b := pow_le_pow_left₀ (by positivity)
            (by rw [harg_eq]; exact le_mul_of_one_le_left (by positivity) hcM) N_b
      have hinv_le : ((x * Real.log ω₀⁻¹) ^ N_b)⁻¹ ≤ (M₁ : ℝ) ^ 2 * (y ^ 2)⁻¹ := by
        have h := inv_anti₀ (by positivity : 0 < (y / (M₁ : ℝ)) ^ 2) hpow_ge
        rwa [div_pow, inv_div, div_eq_mul_inv] at h
      rw [show ((n + M₁ : ℕ) + 1 : ℝ) = y by dsimp [y]; push_cast; ring]
      exact ((rpow_exp_le_factorial_div hω₀ hω₁ (by positivity) N_b).trans_eq
        (by rw [mul_pow, mul_inv, div_eq_mul_inv]; ring)).trans
        ((mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg N_b.factorial)).trans_eq (by ring))
    refine ((summable_nat_add_iff M₁).mpr hpos_sum).tsum_le_of_sum_range_le fun K ↦ ?_
    have hbij : ∑ n ∈ Finset.range K, (((n + M₁ + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (M₁ : ℝ)⁻¹ := by
      have hIco : Finset.Ico (M₁ + 1) (M₁ + 1 + K) =
          Finset.image (fun n : ℕ ↦ n + M₁ + 1) (Finset.range K) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨j - (M₁ + 1), by omega, by omega⟩, fun ⟨n, _, _⟩ ↦ by omega⟩
      have h := sum_Ico_inv_sq_le_of_two_le (a := M₁ + 1) (b := M₁ + 1 + K) (by omega)
      rw [hIco, Finset.sum_image (fun _ _ _ _ h ↦ by omega)] at h; simpa using h
    have hsum_le : ∑ n ∈ Finset.range K, ω₀ ^ (u * ((n + M₁ : ℕ) + 1 : ℝ) ^ b_star) ≤
        ((N_b.factorial : ℝ) * (M₁ : ℝ) ^ 2) * (M₁ : ℝ)⁻¹ :=
      (Finset.sum_le_sum fun n _ ↦ hpt n).trans (by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hbij (by positivity))
    exact hsum_le.trans_eq (by field_simp [hM₁_pos.ne'])
  have hsum_nat_le : ∑' n : ℕ, ω₀ ^ (u * (n + 1 : ℝ) ^ b_star) ≤
      (1 + (N_b.factorial : ℝ)) * (M₁ : ℝ) := by linarith [hpos_sum.sum_add_tsum_nat_add M₁]
  have hM₁_bound : (M₁ : ℝ) ≤ ((Real.log ω₀⁻¹) ^ (-b_star⁻¹) + 1) * u ^ (-b_star⁻¹) := by
    have h1_le_u : 1 ≤ u ^ (-b_star⁻¹) := by
      rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le]
      exact Real.one_le_rpow ((one_le_inv₀ hu0).mpr hu1.le) (inv_nonneg.mpr hb_star.le)
    have hlt : (M₁ : ℝ) < c ^ (-b_star⁻¹) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [c] at hlt; rw [Real.mul_rpow hu0.le hlogω.le, mul_comm] at hlt; linarith
  have := mul_le_mul_of_nonneg_left hM₁_bound (by positivity : 0 ≤ 1 + (N_b.factorial : ℝ))
  dsimp [C_lo] at *; linarith

private lemma sum_Icc_log_div_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, Real.log ((n : ℝ) / (j : ℝ)) ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_log : ∑ j ∈ Finset.Icc 1 n, Real.log (j : ℝ) = Real.log (n.factorial : ℝ) := by
      rw [← Real.log_prod fun j hj ↦ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1).ne',
        show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext x; simp,
        ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial n]
    have hpow_le : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
      (Finset.single_le_sum (f := fun i ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1))
    have hrew : ∑ j ∈ Finset.Icc 1 n, Real.log ((n : ℝ) / (j : ℝ)) =
        Real.log ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
      rw [Finset.sum_congr rfl fun j hj ↦
          Real.log_div hn_pos.ne' (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1).ne',
        Finset.sum_sub_distrib, Finset.sum_const,
        show (Finset.Icc 1 n).card = n by rw [Nat.card_Icc]; omega, nsmul_eq_mul,
        ← Real.log_pow, hsum_log,
        Real.log_div (pow_pos hn_pos n).ne' (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']
    exact hrew ▸ (Real.log_le_log (by positivity) hpow_le).trans_eq (Real.log_exp _)

private lemma sum_finset_log_real_div_le {S : Finset ℕ} {X : ℝ} (hX : 0 < X)
    (hS : ∀ j ∈ S, 1 ≤ j ∧ (j : ℝ) < X) : ∑ j ∈ S, Real.log (X / (j : ℝ)) ≤ 2 * X := by
  rcases lt_or_ge X 1 with hX1 | hX1
  · have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      linarith [(Nat.one_le_cast (α := ℝ).mpr (hS j hj).1), (hS j hj).2]
    rw [hS_empty, Finset.sum_empty]; linarith
  · let n : ℕ := Nat.floor X; have hn1 : 1 ≤ n := Nat.floor_pos.mpr hX1
    have hX_lt' : X < ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one X
    have h1 := Finset.sum_le_sum fun j hj ↦
      Real.log_le_log (div_pos hX (Nat.cast_pos.mpr (hS j hj).1))
        (div_le_div_of_nonneg_right hX_lt'.le (Nat.cast_nonneg j))
    have h2 : ∑ j ∈ S, Real.log (((n + 1 : ℕ) : ℝ) / (j : ℝ)) ≤
        ∑ j ∈ Finset.Icc 1 (n + 1), Real.log (((n + 1 : ℕ) : ℝ) / (j : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_Icc.mpr
          ⟨(hS j hj).1, by exact_mod_cast ((hS j hj).2.trans hX_lt').le⟩)
        fun j hj _ ↦ Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr
          (Finset.mem_Icc.mp hj).1)).mpr (by exact_mod_cast (Finset.mem_Icc.mp hj).2))
    have hn_le2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * X := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hX.le]
    exact h1.trans (h2.trans ((sum_Icc_log_div_le (n + 1)).trans hn_le2))

private lemma exists_rpow_exp_le_inv_sq {ω₀ r : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1) (hr : 0 < r) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ y : ℝ, 1 ≤ y → ω₀ ^ (y ^ r) ≤ C_tail * (y ^ 2)⁻¹ := by
  let N_r : ℕ := Nat.ceil (2 / r)
  have hNr_ge : (2 : ℝ) ≤ r * (N_r : ℝ) := by linarith [(div_le_iff₀ hr).mp (Nat.le_ceil (2 / r))]
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hω₀).mpr hω₁)
  refine ⟨(N_r.factorial : ℝ) / (Real.log ω₀⁻¹) ^ N_r, by positivity, fun y hy1 ↦ ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hy2_le : y ^ 2 ≤ (y ^ r) ^ N_r := calc
    y ^ 2 = y ^ (2 : ℝ) := (Real.rpow_natCast y 2).symm
    _ ≤ y ^ (r * (N_r : ℝ)) := Real.rpow_le_rpow_of_exponent_le hy1 hNr_ge
    _ = (y ^ r) ^ N_r := by rw [Real.rpow_mul hy_pos.le, Real.rpow_natCast]
  exact (rpow_exp_le_factorial_div hω₀ hω₁ (Real.rpow_pos_of_pos hy_pos r) N_r).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hy_pos 2) hy2_le) (by positivity))

private lemma sum_tail_inv_sq_mul_le {d : ℕ} {J_τ : ℝ} (hJτ : 0 < J_τ)
    {S : Finset (Fin d)} (h1 : ∀ j ∈ S, 1 ≤ j.1) (hge : ∀ j ∈ S, J_τ ≤ (j.1 : ℝ)) :
    J_τ ^ 2 * ∑ j ∈ S, ((j.1 : ℝ) ^ 2)⁻¹ ≤ 2 * J_τ := by
  rcases le_or_gt J_τ 1 with hJ1 | hJ1
  · have h2 := (sum_filter_le_Ico h1 _ fun _ ↦ by positivity).trans (sum_Ico_one_inv_sq_le d)
    have hJsq : J_τ ^ 2 ≤ J_τ := by rw [sq]; exact mul_le_of_le_one_right hJτ.le hJ1
    nlinarith
  · let K_τ : ℕ := Nat.ceil J_τ; have hK2 : 2 ≤ K_τ := Nat.lt_ceil.mpr (by simpa using hJ1)
    have h2 := (sum_filter_le_Ico (fun j hj ↦ Nat.ceil_le.mpr (hge j hj)) _
      fun _ ↦ by positivity).trans (sum_Ico_inv_sq_le_of_two_le hK2)
    have hK1_ge : J_τ / 2 ≤ ((K_τ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.le_ceil J_τ, show (2 : ℝ) ≤ (K_τ : ℝ) from Nat.cast_le.mpr hK2]
    have hinv_le := (inv_anti₀ (half_pos hJτ) hK1_ge).trans_eq (inv_div _ _)
    exact (mul_le_mul_of_nonneg_left (h2.trans hinv_le) (sq_nonneg _)).trans_eq
      (by field_simp [hJτ.ne'])

private lemma log_Z_head_and_mid_le
    {ω₀ b_star C_hi C_lo C_max η₀ s L τ r J_τ j_real a_val Z_val : ℝ}
    (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1) (hb_star : 0 < b_star) (hC_hi : 0 < C_hi) (hC_lo : 0 < C_lo)
    (hC_max : max (1 + C_hi) (1 + C_lo * a_val ^ (-b_star⁻¹)) ≤ C_max)
    (hη₀ : 0 < η₀) (_hs1 : s < 1) (hL : 1 ≤ L) (hτ_def : τ = η₀ * L ^ (s - 1)) (hτ1 : τ < 1)
    (ha_pos : 0 < a_val) (hZ_ge1 : 1 ≤ Z_val)
    (hZ_hi : 1 ≤ τ * a_val → Z_val ≤ 1 + C_hi * ω₀ ^ (τ * a_val))
    (hZ_lo : τ * a_val < 1 → Z_val ≤ 1 + C_lo * (τ * a_val) ^ (-b_star⁻¹)) :
    (Real.log Z_val ≤
      Real.log C_max + b_star⁻¹ * Real.log η₀⁻¹ + b_star⁻¹ * (1 - s) * Real.log L) ∧
      (0 < j_real → j_real < J_τ → 0 < J_τ → 0 < r → ((j_real / J_τ) ^ r ≤ τ * a_val) →
        Real.log Z_val ≤ max C_hi (Real.log (1 + C_lo)) +
          (r / b_star) * Real.log (J_τ / j_real)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hτ0 : 0 < τ := by rw [hτ_def]; exact mul_pos hη₀ (Real.rpow_pos_of_pos hL_pos _)
  have hZ_pos : 0 < Z_val := lt_of_lt_of_le zero_lt_one hZ_ge1
  have hC_max_pos : 0 < C_max := (by linarith : (0 : ℝ) < 1 + C_hi).trans_le
    ((le_max_left _ _).trans hC_max)
  constructor
  · have hτ_pow_ge1 : 1 ≤ τ ^ (-b_star⁻¹) := by
      rw [Real.rpow_neg hτ0.le, ← Real.inv_rpow hτ0.le]
      exact Real.one_le_rpow ((one_le_inv₀ hτ0).mpr hτ1.le) (inv_nonneg.mpr hb_star.le)
    have hZ_le_max : Z_val ≤ C_max * τ ^ (-b_star⁻¹) := by
      rcases le_or_gt 1 (τ * a_val) with hu | hu
      · have hω1 := Real.rpow_le_one hω₀.le hω₁.le (by positivity : 0 ≤ τ * a_val)
        exact (by linarith [hZ_hi hu, mul_le_mul_of_nonneg_left hω1 hC_hi.le] :
          Z_val ≤ 1 + C_hi).trans (((le_max_left _ _).trans hC_max).trans
          (le_mul_of_one_le_right hC_max_pos.le hτ_pow_ge1))
      · have h2 : Z_val ≤ (1 + C_lo * a_val ^ (-b_star⁻¹)) * τ ^ (-b_star⁻¹) := by
          have := hZ_lo hu
          rw [Real.mul_rpow hτ0.le ha_pos.le, mul_comm (τ ^ (-b_star⁻¹))] at this
          nlinarith [show 0 ≤ C_lo * a_val ^ (-b_star⁻¹) by positivity]
        exact h2.trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC_max) (by positivity))
    have hlog_le := Real.log_le_log hZ_pos hZ_le_max
    rw [Real.log_mul hC_max_pos.ne' (Real.rpow_pos_of_pos hτ0 _).ne', Real.log_rpow hτ0,
      show -b_star⁻¹ * Real.log τ = b_star⁻¹ * Real.log τ⁻¹ by rw [Real.log_inv]; ring,
      show τ⁻¹ = η₀⁻¹ * L ^ (1 - s) by
        rw [hτ_def, mul_inv, ← Real.rpow_neg hL_pos.le, show -(s - 1) = 1 - s by ring],
      Real.log_mul (inv_pos.mpr hη₀).ne' (Real.rpow_pos_of_pos hL_pos _).ne',
      Real.log_rpow hL_pos] at hlog_le
    linarith
  · intro hj_pos hj_lt hJ_τ_pos hr_pos hratio
    have hratio_ge1 : 1 ≤ J_τ / j_real := (one_le_div hj_pos).mpr hj_lt.le
    rcases le_or_gt 1 (τ * a_val) with hu | hu
    · have hlog1 : Real.log Z_val ≤ C_hi := log_le_of_le_one_add hZ_pos (by
        linarith [hZ_hi hu, mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hω₀.le hω₁.le (by positivity : 0 ≤ τ * a_val)) hC_hi.le])
      linarith [le_max_left C_hi (Real.log (1 + C_lo)),
        mul_nonneg (div_nonneg hr_pos.le hb_star.le) (Real.log_nonneg hratio_ge1)]
    · have h3 : (τ * a_val) ^ (-b_star⁻¹) ≤ (J_τ / j_real) ^ (r / b_star) :=
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (div_pos hj_pos hJ_τ_pos) r)
          hratio (neg_nonpos.mpr (inv_nonneg.mpr hb_star.le))).trans_eq (by
            rw [← Real.rpow_mul (div_pos hj_pos hJ_τ_pos).le,
              show r * -b_star⁻¹ = -(r / b_star) by ring,
              Real.rpow_neg (div_pos hj_pos hJ_τ_pos).le,
              ← Real.inv_rpow (div_pos hj_pos hJ_τ_pos).le, inv_div])
      have hpow_ge1 : 1 ≤ (J_τ / j_real) ^ (r / b_star) :=
        Real.one_le_rpow hratio_ge1 (div_nonneg hr_pos.le hb_star.le)
      have hlog_le := Real.log_le_log hZ_pos (by have := hZ_lo hu; nlinarith :
        Z_val ≤ (1 + C_lo) * (J_τ / j_real) ^ (r / b_star))
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (div_pos hJ_τ_pos hj_pos) _).ne',
        Real.log_rpow (div_pos hJ_τ_pos hj_pos)] at hlog_le
      linarith [le_max_right C_hi (Real.log (1 + C_lo))]

private lemma expSTWT_lt_one_abs_of_tendsto {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t)
    (htend : Tendsto (fun j : ℕ ↦ a j / (j : ℝ) ^ ((1 - s) / s)) atTop atTop) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    IsExpSTWT nAbs s t := by
  intro nAbs δ hδ
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  let r : ℝ := (1 - s) / s; have hr_pos : 0 < r := div_pos h1s_pos hs0
  let η₀ : ℝ := min (1 / 2) (δ / 16)
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨C_lo, hC_lo_pos, hZ_lo_all⟩ :=
    exists_univ_tsum_le_of_lt_one hp.ω₀_pos hp.ω₀_lt_one hb_star
  let C_hi : ℝ := 2 * (1 + tailGeomConst ω₀ 1 b_star)
  have hC_hi_pos : 0 < C_hi := by linarith [tailGeomConst_nonneg hp.ω₀_pos 1 b_star]
  let C₁_mid : ℝ := max C_hi (Real.log (1 + C_lo)); let C_sum : ℝ := C₁_mid + 2 * (r / b_star)
  obtain ⟨C_tail, hC_tail_pos, htail_decay⟩ :=
    exists_rpow_exp_le_inv_sq hp.ω₀_pos hp.ω₀_lt_one hr_pos
  let C_both : ℝ := C_sum + 2 * C_hi * C_tail
  have hC_both_pos : 0 < C_both := by
    have : 0 < C₁_mid := lt_of_lt_of_le hC_hi_pos (le_max_left _ _); positivity
  let κ : ℝ := η₀⁻¹ * (8 * C_both / δ) ^ r + 1; have hκ_pos : 0 < κ := by positivity
  have hκ_bound : 2 * C_both * (η₀ * κ) ^ (-s / (1 - s)) ≤ δ / 4 := by
    have h1 : (8 * C_both / δ) ^ r ≤ η₀ * κ := by
      dsimp [κ]; conv_rhs => rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hη₀_pos.ne']
      linarith
    have h2 : (η₀ * κ) ^ (-r⁻¹) ≤ δ / (8 * C_both) :=
      ((Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr
        (inv_nonneg.mpr hr_pos.le))).trans_eq (by rw [← Real.rpow_mul (by positivity),
          mul_neg, mul_inv_cancel₀ hr_pos.ne', Real.rpow_neg_one])).trans_eq (inv_div _ _)
    rw [show -s / (1 - s) = -r⁻¹ by dsimp [r]; rw [neg_div, inv_div]]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * C_both)).trans_eq
      (by field_simp [hC_both_pos.ne']; ring)
  obtain ⟨J₀_raw, hJ₀⟩ := Filter.eventually_atTop.mp (htend (Filter.eventually_ge_atTop κ))
  let J₀ : ℕ := max 1 J₀_raw; have hJ₀_ge1 : 1 ≤ J₀ := le_max_left _ _
  have hJ₀_a : ∀ j : ℕ, J₀ ≤ j → κ * (j : ℝ) ^ r ≤ a j := fun j hj ↦
    (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (le_trans hJ₀_ge1 hj)) r)).mp
      (hJ₀ j (le_trans (le_max_right _ _) hj))
  let C_max : ℝ := max (1 + C_hi) (1 + C_lo * (a 0) ^ (-b_star⁻¹))
  let C_A : ℝ := Real.log C_max + b_star⁻¹ * Real.log η₀⁻¹; let C_B : ℝ := b_star⁻¹ * (1 - s)
  have hC_A_nn : 0 ≤ C_A := add_nonneg
    (Real.log_nonneg ((by linarith : 1 ≤ 1 + C_hi).trans (le_max_left _ _)))
    (mul_nonneg (inv_nonneg.mpr hb_star.le)
      (Real.log_nonneg ((one_le_inv₀ hη₀_pos).mpr (by linarith [min_le_left (1 / 2) (δ / 16)]))))
  let C_head : ℝ := 2 * (J₀ : ℝ) * (C_A + C_B * (2 / s))
  obtain ⟨M, hM⟩ := exp_stwt_ratio_lt_of_bound (c₁ := C_head) (c₂ := 0) (c₃ := 0)
    (by positivity) le_rfl le_rfl (half_pos hs0) (half_lt_self hs0) (half_pos ht0)
    (half_lt_self ht0) (δ / 2) (half_pos hδ)
  refine ⟨M, fun d ε hd hε hε1 hlarge ↦ abs_div_log_lt_of_ne hd hε hε1 hδ fun hn0 ↦ ?_⟩
  let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
  let L : ℝ := 1 + Real.log ε⁻¹
  have hL_ge1 : 1 ≤ L := by linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let τ : ℝ := η₀ * L ^ (s - 1); have hτ0 : 0 < τ := by positivity
  have hτ_le_half : τ ≤ 1 / 2 := (mul_le_of_le_one_right hη₀_pos.le
    (Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by linarith))).trans (min_le_left _ _)
  have hτ1 : τ < 1 := (by linarith); have h1τ_ge : (1 / 2 : ℝ) ≤ 1 - τ := by linarith
  have h1τ_inv_le : 1 / (1 - τ) ≤ 2 := by
    rw [one_div]; exact (inv_anti₀ (by norm_num) h1τ_ge).trans_eq (by norm_num)
  have htr := log_expKorobovWorstAll_abs_le_of_rpow_trace hp hd hτ0 hτ1 hε hn0
  have hterm1 : ((2 * τ) / (1 - τ)) * Real.log ε⁻¹ ≤ (δ / 4) * L ^ s := by
    have h1 : (2 * τ) / (1 - τ) ≤ 4 * τ :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1τ_ge).trans_eq (by ring)
    have h2 : ((2 * τ) / (1 - τ)) * Real.log ε⁻¹ ≤ 4 * η₀ * L ^ s :=
      (mul_le_mul h1 (by dsimp [L]; linarith : Real.log ε⁻¹ ≤ L)
        (Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le))
        (by positivity)).trans_eq (by dsimp [τ]; rw [mul_assoc, mul_assoc,
          ← Real.rpow_add_one hL_pos.ne', sub_add_cancel]; ring)
    exact h2.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (min_le_right (1 / 2) (δ / 16)) (by norm_num)).trans_eq (by ring)) (by positivity))
  let Z : ℕ → ℝ := fun j ↦ ∑' m : ℤ, ω₀ ^ (τ * a j * |(m : ℝ)| ^ (b j))
  have hZ_ge1 : ∀ j : ℕ, 1 ≤ Z j := fun j ↦
    one_le_tsum_univariate hp.ω₀_pos hp.ω₀_lt_one (mul_pos hτ0 (hp.a_pos j)) (hp.b_pos j)
  have hZ_pos : ∀ j : ℕ, 0 < Z j := fun j ↦ by linarith [hZ_ge1 j]
  have hlogZ_nn : ∀ j : ℕ, 0 ≤ Real.log (Z j) := fun j ↦ Real.log_nonneg (hZ_ge1 j)
  have hZ_hi : ∀ j : ℕ, 1 ≤ τ * a j → Z j ≤ 1 + C_hi * ω₀ ^ (τ * a j) := fun j hu ↦ by
    simpa [Z, C_hi] using tsum_univariate_le_one_add_const hp.ω₀_pos hp.ω₀_lt_one
      (show (0 : ℝ) < 1 by norm_num) hb_star hu (hbi j)
  have hZ_lo : ∀ j : ℕ, τ * a j < 1 → Z j ≤ 1 + C_lo * (τ * a j) ^ (-b_star⁻¹) :=
    fun j hu ↦ hZ_lo_all (hbi j) (mul_pos hτ0 (hp.a_pos j)) hu
  let J_τ : ℝ := (τ * κ) ^ (-s / (1 - s))
  have hJ_τ_pos : 0 < J_τ := Real.rpow_pos_of_pos (mul_pos hτ0 hκ_pos) _
  have hJ_τ_eq : J_τ = (η₀ * κ) ^ (-s / (1 - s)) * L ^ s := by
    dsimp [J_τ, τ]; rw [mul_right_comm, Real.mul_rpow (by positivity)
      (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le]
    congr 2; field_simp [h1s_pos.ne']; ring
  have hτa_ratio : ∀ j : ℕ, J₀ ≤ j → ((j : ℝ) / J_τ) ^ r ≤ τ * a j := fun j hj ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hJ₀_a j hj) hτ0.le
    rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg j) (inv_nonneg.mpr hJ_τ_pos.le),
      Real.inv_rpow hJ_τ_pos.le, ← Real.rpow_neg hJ_τ_pos.le, (by
        dsimp [J_τ]; rw [← Real.rpow_mul (mul_pos hτ0 hκ_pos).le, show (-s / (1 - s)) * (-r) = 1
          by dsimp [r]; field_simp [h1s_pos.ne', hs0.ne'], Real.rpow_one] : J_τ ^ (-r) = τ * κ),
      mul_comm]; linarith
  have hhm := fun j : ℕ ↦
    have ha0_le : a j ^ (-b_star⁻¹) ≤ a 0 ^ (-b_star⁻¹) := Real.rpow_le_rpow_of_nonpos
      hp.a_zero_pos (hp.a_mono (Nat.zero_le j)) (neg_nonpos.mpr (inv_nonneg.mpr hb_star.le))
    log_Z_head_and_mid_le (j_real := (j : ℝ)) (J_τ := J_τ) (r := r) (L := L)
      hp.ω₀_pos hp.ω₀_lt_one hb_star hC_hi_pos hC_lo_pos
      (max_le (le_max_left _ _) ((by gcongr : 1 + C_lo * a j ^ (-b_star⁻¹) ≤
        1 + C_lo * a 0 ^ (-b_star⁻¹)).trans (le_max_right _ _)))
      hη₀_pos hs1 hL_ge1 rfl hτ1 (hp.a_pos j) (hZ_ge1 j) (hZ_hi j) (hZ_lo j)
  let S_head := Finset.univ.filter (fun j : Fin d ↦ j.1 < J₀)
  let S_mid := Finset.univ.filter (fun j : Fin d ↦ J₀ ≤ j.1 ∧ (j.1 : ℝ) < J_τ)
  let S_tail := Finset.univ.filter (fun j : Fin d ↦ J₀ ≤ j.1 ∧ J_τ ≤ (j.1 : ℝ))
  have hsplit_sum : (∑ j : Fin d, Real.log (Z j.1)) ≤ (∑ j ∈ S_head, Real.log (Z j.1)) +
      (∑ j ∈ S_mid, Real.log (Z j.1)) + (∑ j ∈ S_tail, Real.log (Z j.1)) := by
    have p1 := sum_fin_split_lt J₀ (fun j : Fin d ↦ Real.log (Z j.1))
    have p2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin d ↦
      J₀ ≤ j.1)) (fun j : Fin d ↦ (j.1 : ℝ) < J_τ) (fun j ↦ Real.log (Z j.1))).symm
    simp only [not_lt, Finset.filter_filter] at p2
    change _ = (∑ j ∈ S_mid, _) + ∑ j ∈ S_tail, _ at p2; linarith
  have hsum_head : (1 / (1 - τ)) * ∑ j ∈ S_head, Real.log (Z j.1) ≤ C_head * L ^ (s / 2) := by
    have hlogL : Real.log L ≤ (2 / s) * L ^ (s / 2) := by
      simpa [inv_div] using expKorobov_log_le_inv_mul_rpow hL_pos (half_pos hs0)
    have hterm : ∀ j ∈ S_head, Real.log (Z j.1) ≤ (C_A + C_B * (2 / s)) * L ^ (s / 2) :=
      fun j _ ↦ by
        linarith [(hhm j.1).1, mul_le_mul_of_nonneg_left hlogL (by positivity : 0 ≤ C_B),
          le_mul_of_one_le_right hC_A_nn (Real.one_le_rpow hL_ge1 (half_pos hs0).le)]
    have hsum_s : ∑ j ∈ S_head, Real.log (Z j.1) ≤
        (J₀ : ℝ) * ((C_A + C_B * (2 / s)) * L ^ (s / 2)) :=
      ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_filter_fin_lt_le d J₀)) (by positivity))
    exact (mul_le_mul h1τ_inv_le hsum_s (Finset.sum_nonneg fun j _ ↦ hlogZ_nn j.1)
      zero_le_two).trans_eq (by dsimp [C_head]; ring)
  have hsum_mid : ∑ j ∈ S_mid, Real.log (Z j.1) ≤ C_sum * J_τ := by
    have hterm : ∀ j ∈ S_mid,
        Real.log (Z j.1) ≤ C₁_mid + (r / b_star) * Real.log (J_τ / (j.1 : ℝ)) := fun j hj ↦
      (hhm j.1).2 (Nat.cast_pos.mpr (le_trans hJ₀_ge1 (Finset.mem_filter.mp hj).2.1))
        (Finset.mem_filter.mp hj).2.2 hJ_τ_pos hr_pos
        (hτa_ratio j.1 (Finset.mem_filter.mp hj).2.1)
    have hcard_le : (S_mid.card : ℝ) ≤ J_τ := (Nat.cast_le.mpr
      ((Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ Finset.mem_Icc.mpr
        ⟨le_trans hJ₀_ge1 (Finset.mem_filter.mp hj).2.1,
          Nat.le_floor (Finset.mem_filter.mp hj).2.2.le⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (by rw [Nat.card_Icc]; omega))).trans
      (Nat.floor_le hJ_τ_pos.le)
    have hsum_ratio : ∑ j ∈ S_mid, Real.log (J_τ / (j.1 : ℝ)) ≤ 2 * J_τ := by
      rw [← Finset.sum_image (f := fun k : ℕ ↦ Real.log (J_τ / (k : ℝ)))
        (fun _ _ _ _ h ↦ Fin.ext h)]
      exact sum_finset_log_real_div_le hJ_τ_pos fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        exact ⟨le_trans hJ₀_ge1 (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2⟩
    have hsm : ∑ j ∈ S_mid, Real.log (Z j.1) ≤
        (S_mid.card : ℝ) * C₁_mid + (r / b_star) * ∑ j ∈ S_mid, Real.log (J_τ / (j.1 : ℝ)) := by
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum hterm
    have : 0 ≤ C₁_mid := (hC_hi_pos.trans_le (le_max_left _ _)).le; dsimp [C_sum]
    nlinarith [mul_le_mul_of_nonneg_right hcard_le this,
      mul_le_mul_of_nonneg_left hsum_ratio (by positivity : 0 ≤ r / b_star)]
  have hsum_tail : ∑ j ∈ S_tail, Real.log (Z j.1) ≤ 2 * C_hi * C_tail * J_τ := by
    have hterm : ∀ j ∈ S_tail,
        Real.log (Z j.1) ≤ C_hi * C_tail * J_τ ^ 2 * ((j.1 : ℝ) ^ 2)⁻¹ := fun j hj ↦ by
      have hy1 : 1 ≤ (j.1 : ℝ) / J_τ := (one_le_div hJ_τ_pos).mpr (Finset.mem_filter.mp hj).2.2
      have hlog1 := log_le_of_le_one_add (hZ_pos j.1) (hZ_hi j.1
        ((Real.one_le_rpow hy1 hr_pos.le).trans (hτa_ratio j.1 (Finset.mem_filter.mp hj).2.1)))
      have hω_le := rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le
        (hτa_ratio j.1 (Finset.mem_filter.mp hj).2.1)
      exact (hlog1.trans (mul_le_mul_of_nonneg_left (hω_le.trans (htail_decay _ hy1))
        hC_hi_pos.le)).trans_eq (by rw [div_pow, inv_div, div_eq_mul_inv]; ring)
    have hinv_sum := sum_tail_inv_sq_mul_le (S := S_tail) hJ_τ_pos
      (fun j hj ↦ le_trans hJ₀_ge1 (Finset.mem_filter.mp hj).2.1)
      fun j hj ↦ (Finset.mem_filter.mp hj).2.2
    have hsum_le : ∑ j ∈ S_tail, Real.log (Z j.1) ≤
        (C_hi * C_tail) * (J_τ ^ 2 * ∑ j ∈ S_tail, ((j.1 : ℝ) ^ 2)⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum]; simp_rw [← mul_assoc]; exact Finset.sum_le_sum hterm
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left hinv_sum (by positivity)).trans_eq (by ring))
  have hmid_tail_bound : (1 / (1 - τ)) *
      ((∑ j ∈ S_mid, Real.log (Z j.1)) + ∑ j ∈ S_tail, Real.log (Z j.1)) ≤ (δ / 4) * L ^ s := by
    have h1 := (mul_le_mul h1τ_inv_le (by dsimp [C_both]; linarith :
      (∑ j ∈ S_mid, Real.log (Z j.1)) + ∑ j ∈ S_tail, Real.log (Z j.1) ≤ C_both * J_τ)
      (add_nonneg (Finset.sum_nonneg fun j _ ↦ hlogZ_nn j.1)
        (Finset.sum_nonneg fun j _ ↦ hlogZ_nn j.1)) zero_le_two).trans_eq (by rw [hJ_τ_eq])
    exact h1.trans ((mul_le_mul_of_nonneg_right hκ_bound (by positivity)).trans_eq' (by ring))
  have hhead_lt := hM d ε hd hε hε1 hlarge; simp only [zero_mul, add_zero] at hhead_lt
  have hmul := mul_le_mul_of_nonneg_left hsplit_sum (show 0 ≤ 1 / (1 - τ) by positivity)
  change Real.log (nAbs d ε : ℝ) ≤ _ at htr
  dsimp [L] at *; linarith [mul_nonneg (by positivity : 0 ≤ δ / 2) (Real.rpow_nonneg hd_pos.le t)]

/-- **Theorem 5.6 (Part 5) / Theorem 5.8 (Part 3)**: for `0 < s < 1` and `0 < t ≤ 1`,
`ExpKorobovSpace d ω₀ a b` is `EXP-(s, t)-WT` (under either `abs` or `nor`) iff
`a_j / j^{(1 - s) / s} → ∞` as `j → ∞`. -/
theorem expKorobov_expSTWT_lt_one_s_le_one_t_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦ let _ := factExpKorobovPos hp d;
      let _ := factExpKorobovSum hp d; expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    let nNor : ℕ → ℝ → ℕ := fun d ε ↦ let _ := factExpKorobovPos hp d;
      let _ := factExpKorobovSum hp d; expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
    let P : Prop := Tendsto (fun j : ℕ ↦ a j / (j : ℝ) ^ ((1 - s) / s)) atTop atTop
    (IsExpSTWT nAbs s t ↔ P) ∧ (IsExpSTWT nNor s t ↔ P) := by
  intro nAbs nNor P
  let r : ℝ := (1 - s) / s; have hr_pos : 0 < r := div_pos (sub_pos.mpr hs1) hs0
  have hnecessity : IsExpSTWT nNor s t → P := by
    intro hSTWT; by_contra hnotP
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ a j / (j : ℝ) ^ r < K₀ := by
      dsimp [P] at hnotP; rw [Filter.tendsto_atTop] at hnotP; push Not at hnotP
      simpa only [Filter.frequently_atTop] using hnotP
    let K : ℝ := max 1 K₀; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨C₀, C₁, _, hC₁_pos, hcube⟩ := expKorobov_nWorstAll_nor_gt_half_card_of_cube hp
    let C_den : ℝ := (C₁ * (1 + K)) ^ s + 1; have hC_den_pos : 0 < C_den := by positivity
    let δ : ℝ := (Real.log 2 / 2) / C_den; obtain ⟨M, hM⟩ := hSTWT δ (by positivity)
    obtain ⟨j, hjN, hj_lt⟩ := hK₀ (max 2 (Nat.ceil M))
    have hj2 : 2 ≤ j := le_trans (le_max_left _ _) hjN
    let d : ℕ := j + 1; have hd1 : 1 ≤ d := by omega
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd_M : M ≤ (d : ℝ) := by
      have : (Nat.ceil M : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hjN)
      linarith [Nat.le_ceil M, show (j : ℝ) ≤ (d : ℝ) by push_cast [d]; linarith]
    have ha_le : a (d - 1) ≤ K * (d : ℝ) ^ r := by
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      rw [show d - 1 = j by omega]
      exact (((div_lt_iff₀ (Real.rpow_pos_of_pos hj_pos r)).mp (lt_of_lt_of_le hj_lt
        (le_max_right _ _))).le).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        hj_pos.le (by push_cast [d]; linarith) hr_pos.le) hK_pos.le)
    let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
    obtain ⟨hε_pos, hε_lt1, h2d, hlogε⟩ := hcube d hd1
    let ε : ℝ := (1 / 4 : ℝ) * Real.exp (-((1 + C₀) * (d : ℝ))) * ω₀ ^ ((d : ℝ) * a (d - 1) / 2)
    have hlogn_gt : (Real.log 2 / 2) * (d : ℝ) < Real.log (nNor d ε : ℝ) := by
      have h2m1 : (2 : ℝ) ^ (d - 1) < (nNor d ε : ℝ) := by
        conv_lhs at h2d => rw [show d = d - 1 + 1 by omega, pow_succ']
        linarith
      have hhalf : (d : ℝ) / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd1, Nat.cast_one]
        linarith [show (2 : ℝ) ≤ (d : ℝ) from Nat.cast_le.mpr (by dsimp [d]; omega)]
      have hlog_step : ((d - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (nNor d ε : ℝ) := by
        simpa using Real.log_lt_log (by positivity) h2m1
      linarith [mul_le_mul_of_nonneg_right hhalf (Real.log_pos one_lt_two).le]
    have hL_pos : 0 < 1 + Real.log ε⁻¹ := by
      linarith [Real.log_nonneg ((one_le_inv₀ hε_pos).mpr hε_lt1.le)]
    have hdenom_le : (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t ≤ C_den * (d : ℝ) := by
      have hpow_eq : (d : ℝ) * (d : ℝ) ^ r = (d : ℝ) ^ (1 / s) := by
        rw [← Real.rpow_one_add' hd_pos.le (by dsimp [r]; positivity)]
        congr 1; dsimp [r]; field_simp [hs0.ne']; ring
      have hL_le : 1 + Real.log ε⁻¹ ≤ C₁ * (1 + K) * (d : ℝ) ^ (1 / s) := by
        have h1 : 1 + a (d - 1) ≤ (1 + K) * (d : ℝ) ^ r := by
          nlinarith [Real.one_le_rpow hd_ge1 hr_pos.le]
        exact hlogε.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
          (by rw [← hpow_eq]; ring))
      have hLs_le : (1 + Real.log ε⁻¹) ^ s ≤ (C₁ * (1 + K)) ^ s * (d : ℝ) :=
        (Real.rpow_le_rpow hL_pos.le hL_le hs0.le).trans_eq (by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd_pos.le _),
            ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hs0.ne', Real.rpow_one])
      have hdt_le : (d : ℝ) ^ t ≤ (d : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hd_ge1 ht1).trans_eq (Real.rpow_one _)
      dsimp [C_den]; linarith
    have hnum_lt := ((div_lt_iff₀ (by positivity : 0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t)).mp
      (abs_lt.mp (hM d ε hd1 hε_pos hε_lt1 (by linarith [inv_pos.mpr hε_pos]))).2).trans_le
      (mul_le_mul_of_nonneg_left hdenom_le (by positivity))
    rw [show δ * (C_den * (d : ℝ)) = (Real.log 2 / 2) * (d : ℝ) by
      dsimp [δ]; field_simp [hC_den_pos.ne']] at hnum_lt; linarith
  have hsufficiency := expSTWT_lt_one_abs_of_tendsto hp hs0 hs1 ht0
  have habs_to_nor := expKorobov_expSTWT_nor_of_abs (s := s) (t := t) hp
  exact ⟨⟨fun h ↦ hnecessity (habs_to_nor h), hsufficiency⟩,
    ⟨hnecessity, fun h ↦ habs_to_nor (hsufficiency h)⟩⟩

end ExpWTLtOne

/-! ### 4. Part 6: `EXP-(1, t)-WT` for `0 < t < 1` (Sufficiency & Box Lower Bound) -/

section ExpWTOneLtOne

/-- **Theorem 5.6 (Part 6) / Theorem 5.8 (Part 4) (Sufficiency)**: if `0 < t < 1` and
`a_j / ln j → ∞`, then `ExpKorobovSpace d ω₀ a b` is `EXP-(1, t)-WT` under `abs` and `nor`. -/
theorem expKorobov_expSTWT_one_lt_one_of_tendsto {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {t : ℝ} (ht0 : 0 < t) (_ht1 : t < 1)
    (htend : Tendsto (fun j : ℕ ↦ a j / Real.log (j : ℝ)) atTop atTop) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦ let _ := factExpKorobovPos hp d;
      let _ := factExpKorobovSum hp d; expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    let nNor : ℕ → ℝ → ℕ := fun d ε ↦ let _ := factExpKorobovPos hp d;
      let _ := factExpKorobovSum hp d; expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
    IsExpSTWT nAbs 1 t ∧ IsExpSTWT nNor 1 t := by
  intro nAbs nNor
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  have hstwt_abs : IsExpSTWT nAbs 1 t := by
    refine expSTWT_s_one_of_tail_le hp ht0 fun {δ τ C_τ} hδ hτ_eq hC_τ_pos ↦ ?_
    have hτ0 : 0 < τ := hτ_eq ▸ lt_min (by norm_num) (by positivity)
    have h1τ_inv : 1 / (1 - τ) ≤ 2 := by
      rw [one_div]; exact (inv_anti₀ (by norm_num) (by
        linarith [hτ_eq ▸ min_le_left (1 / 2) (δ / 16)] : (1 / 2 : ℝ) ≤ 1 - τ)).trans_eq
        (by norm_num)
    let A_thr : ℝ := 2 / (τ * Real.log ω₀⁻¹)
    obtain ⟨J₀_raw, hJ₀⟩ := Filter.eventually_atTop.mp (htend (Filter.eventually_ge_atTop A_thr))
    let J₀ : ℕ := max 2 J₀_raw
    refine ⟨J₀, 2 * C_τ, 0, by positivity, le_rfl, by positivity, fun d _ ↦ ?_⟩
    have htail_j : ∀ j : ℕ, J₀ ≤ j → ω₀ ^ (τ * a j) ≤ ((j : ℝ) ^ 2)⁻¹ := fun j hj ↦ by
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hj)
      have ha_ge : A_thr * Real.log (j : ℝ) ≤ a j :=
        (le_div_iff₀ (Real.log_pos (by linarith))).mp (hJ₀ j (le_trans (le_max_right _ _) hj))
      have hmul : 2 * Real.log (j : ℝ) ≤ τ * a j * Real.log ω₀⁻¹ := by
        have := mul_le_mul_of_nonneg_left ha_ge (mul_pos hτ0 hlogω).le
        rw [← mul_assoc, show (τ * Real.log ω₀⁻¹) * A_thr = 2 by
          dsimp [A_thr]; exact mul_div_cancel₀ _ (mul_pos hτ0 hlogω).ne'] at this; linarith
      rw [Real.rpow_def_of_pos hp.ω₀_pos,
        show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg],
        show ((j : ℝ) ^ 2)⁻¹ = Real.exp (-(2 * Real.log (j : ℝ))) by
          rw [Real.exp_neg, ← Real.log_rpow (by linarith), Real.exp_log (by positivity),
            Real.rpow_two]]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsum_inv : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ J₀ ≤ j.1), ((j.1 : ℝ) ^ 2)⁻¹ ≤ 1 :=
      (sum_filter_le_Ico (fun _ hj ↦ le_trans (le_max_left _ _) (Finset.mem_filter.mp hj).2)
        (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) fun _ ↦ by positivity).trans
        (by simpa using sum_Ico_inv_sq_le_of_two_le (a := 2) (b := d) le_rfl)
    have hsum_ω := mul_le_of_le_one_right hC_τ_pos.le ((Finset.sum_le_sum fun (j : Fin d) hj ↦
      htail_j j.1 (Finset.mem_filter.mp hj).2).trans hsum_inv)
    linarith [mul_le_mul h1τ_inv hsum_ω (mul_nonneg hC_τ_pos.le
      (Finset.sum_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le)) zero_le_two]
  exact ⟨hstwt_abs, expKorobov_expSTWT_nor_of_abs hp hstwt_abs⟩

private lemma choose_ge_div_pow {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ((d : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose d k : ℝ) := by
  have hterm : ∀ i ∈ Finset.range k,
      (d : ℝ) / (k : ℝ) ≤ ((d - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ) := fun i hi ↦ by
    have hik : i < k := Finset.mem_range.mp hi
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (by omega)),
      Nat.cast_sub hik.le, Nat.cast_sub (hik.le.trans hkd)]
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hkd) (Nat.cast_nonneg i)]
  have hprod := (by rw [Finset.prod_const, Finset.card_range] :
      ((d : ℝ) / (k : ℝ)) ^ k = ∏ _i ∈ Finset.range k, (d : ℝ) / (k : ℝ)) ▸
    prod_finset_le_prod_finset_of_nonneg (Finset.range k) (fun _ _ ↦ by positivity) hterm
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self, Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'] at hprod; exact hprod

/-- **Theorem 5.6 (Part 6) / Theorem 5.8 (Part 4) (Box Lower-Bound Contradiction)**:
if `0 < t < 1`, `IsExpSTWT nNor 1 t` is incompatible with having arbitrarily large dimensions `d`
where `a (d - 1) ≤ K * ln d` and `∑_{j < d} ω₀^{a_j} ≤ ⌊d^{(t + 1)/2}⌋`. -/
theorem expKorobov_expSTWT_one_lt_one_case2_contra {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hSTWT :
      let nNor : ℕ → ℝ → ℕ := fun d ε ↦
        let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
        expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
      IsExpSTWT nNor 1 t)
    (hcase : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
      a (d - 1) ≤ K * Real.log (d : ℝ) ∧
      ∑ j : Fin d, ω₀ ^ (a j.1) ≤ (Nat.floor ((d : ℝ) ^ ((t + 1) / 2)) : ℝ)) :
    False := by
  let nNor : ℕ → ℝ → ℕ := fun d ε ↦
    let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
    expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
  let u : ℝ := (t + 1) / 2
  have hu0 : 0 < u := (by dsimp [u]; linarith); have hu1 : u < 1 := by dsimp [u]; linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  obtain ⟨C₀, hC₀, he₀_le⟩ := initialErr_expKorobov_le_exp_sum hp
  obtain ⟨K, hK_pos, hcase_d⟩ := hcase
  let C_den : ℝ := (1 + Real.log 4 + 1 + C₀) + K * Real.log ω₀⁻¹ / 2 + 1
  have hC_den_pos : 0 < C_den := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity
  let δ : ℝ := ((1 - u) / 4) / C_den
  obtain ⟨M, hM⟩ := hSTWT δ (by positivity)
  let N : ℕ := max 3 (max (Nat.ceil M) (max (Nat.ceil ((2 : ℝ) ^ u⁻¹))
    (Nat.ceil ((4 * Real.log 2 / (1 - u)) ^ u⁻¹))))
  obtain ⟨d, hdN, ha_d, hsum_d⟩ := hcase_d N
  have hd3 : 3 ≤ d := le_trans (le_max_left _ _) hdN; have hd1 : 1 ≤ d := by omega
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd_ge1 : 1 ≤ Real.log (d : ℝ) := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hpow_u : ∀ x : ℝ, 0 ≤ x → Nat.ceil (x ^ u⁻¹) ≤ d → x ≤ (d : ℝ) ^ u := fun x hx hceil ↦ by
    simpa [← Real.rpow_mul hx, inv_mul_cancel₀ hu0.ne'] using Real.rpow_le_rpow (by positivity)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)) hu0.le
  have hdu_ge2 := hpow_u 2 (by norm_num) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdN)))
  have hdu_ge_log2 := hpow_u (4 * Real.log 2 / (1 - u)) (by positivity)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdN)))
  let k : ℕ := Nat.floor ((d : ℝ) ^ u)
  have hk1 : 1 ≤ k := Nat.floor_pos.mpr (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_le_du : (k : ℝ) ≤ (d : ℝ) ^ u := Nat.floor_le (Real.rpow_nonneg hd_pos.le u)
  have hk_le_d : k ≤ d := Nat.cast_le (α := ℝ).mp (hk_le_du.trans
    ((Real.rpow_le_rpow_of_exponent_le hd_ge1 hu1.le).trans_eq (Real.rpow_one _)))
  have hdu_le_2k : (d : ℝ) ^ u / 2 ≤ (k : ℝ) := by linarith [Nat.lt_floor_add_one ((d : ℝ) ^ u)]
  let F : Finset (Fin d → ℤ) := (Finset.univ.powersetCard k).image
    (fun S : Finset (Fin d) ↦ fun j : Fin d ↦ if j ∈ S then 1 else 0)
  have hF_card : F.card = Nat.choose d k := by
    rw [Finset.card_image_of_injective _ (fun S₁ S₂ h ↦ by
      ext j; have hj := congrFun h j
      by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [h1, h2] at hj ⊢),
      Finset.card_powersetCard, Finset.card_fin]
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [hF_card]; exact Nat.choose_pos hk_le_d)
  let R : ℝ := (k : ℝ) * K * Real.log (d : ℝ)
  let ε : ℝ := (1 / 4 : ℝ) * Real.exp (-((1 + C₀) * (k : ℝ))) * ω₀ ^ (R / 2)
  have hε_pos : 0 < ε :=
    mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.rpow_pos_of_pos hp.ω₀_pos _)
  have hε_lt1 : ε < 1 := (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hp.ω₀_pos.le
    hp.ω₀_lt_one.le (by dsimp [R]; nlinarith [mul_pos hk_pos hK_pos]))).trans_lt
    ((mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by nlinarith))).trans_lt
      (by norm_num))
  let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
  let e₀ := initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))
  have he₀_pos : 0 < e₀ := initialErr_periodicEmbeddingInfty_pos d hd1 _
  have he₀_bnd : e₀ ≤ Real.exp ((1 + C₀) * (k : ℝ)) :=
    (he₀_le d hd1).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_d (by linarith)))
  have hF_low : ∀ h ∈ F, (2 * ε * criVal ErrorCriterion.nor e₀) ^ 2 <
      (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ := fun h hh ↦ by
    rcases Finset.mem_image.mp hh with ⟨S, hS, rfl⟩
    have hpt : ∀ j : Fin d, a j.1 * |(if j ∈ S then (1 : ℤ) else 0 : ℝ)| ^ (b j.1) ≤
        if j ∈ S then a (d - 1) else 0 := fun j ↦ by
      by_cases hj : j ∈ S
      · simpa [hj] using hp.a_mono (Nat.le_pred_of_lt j.2)
      · simp [hj, Real.zero_rpow (hp.b_pos j.1).ne']
    have hsum_h : ∑ j : Fin d, a j.1 * |(if j ∈ S then (1 : ℤ) else 0 : ℝ)| ^ (b j.1) ≤ R :=
      (Finset.sum_le_sum fun j _ ↦ hpt j).trans (by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          (Finset.mem_powersetCard.mp hS).2]
        dsimp [R]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha_d (Nat.cast_nonneg _))
    have hrhs_ge : ω₀ ^ R ≤ (expKorobovWeight d ω₀ a b
        (fun j ↦ if j ∈ S then (1 : ℤ) else 0) ^ 2)⁻¹ := by
      rw [expKorobovWeight_inv_sq hp.ω₀_pos]
      exact rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le (by simpa using hsum_h)
    have hlhs_le : 2 * ε * criVal ErrorCriterion.nor e₀ ≤ (1 / 2 : ℝ) * ω₀ ^ (R / 2) := by
      have he_prod := (mul_le_mul_of_nonneg_left he₀_bnd (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
      rw [criVal_nor, show 2 * ε * e₀ = (1 / 2) * (Real.exp (-((1 + C₀) * (k : ℝ))) * e₀) *
        ω₀ ^ (R / 2) by dsimp [ε]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num) he_prod) (Real.rpow_pos_of_pos hp.ω₀_pos _).le
    have hlhs_sq : (2 * ε * criVal ErrorCriterion.nor e₀) ^ 2 ≤ (1 / 4 : ℝ) * ω₀ ^ R :=
      (pow_le_pow_left₀ (by rw [criVal_nor]; exact mul_nonneg (by positivity) he₀_pos.le)
        hlhs_le 2).trans_eq (by rw [mul_pow, ← Real.rpow_natCast (ω₀ ^ (R / 2)) 2,
          ← Real.rpow_mul hp.ω₀_pos.le]; norm_num)
    linarith [Real.rpow_pos_of_pos hp.ω₀_pos R]
  have hgt_nat := expKorobov_nWorstAll_gt_half_card_of_finset hp d hd1 ErrorCriterion.nor
    hε_pos F hF_ne hF_low
  rw [hF_card] at hgt_nat
  have hgt_real : (d : ℝ) ^ ((k : ℝ) * (1 - u)) < 2 * (nNor d ε : ℝ) :=
    ((le_of_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, mul_comm])).trans
      ((pow_le_pow_left₀ (Real.rpow_nonneg hd_pos.le _) (by
        rw [Real.rpow_sub hd_pos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hd_pos.le hk_pos hk_le_du) k).trans
        (choose_ge_div_pow hk1 hk_le_d))).trans_lt (by exact_mod_cast hgt_nat)
  have hlogn_gt : ((1 - u) / 4) * (d : ℝ) ^ u * Real.log (d : ℝ) < Real.log (nNor d ε : ℝ) := by
    have hn_pos : (0 : ℝ) < (nNor d ε : ℝ) := by
      linarith [Real.rpow_pos_of_pos hd_pos ((k : ℝ) * (1 - u))]
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hd_pos _) hgt_real
    rw [Real.log_rpow hd_pos, Real.log_mul two_ne_zero hn_pos.ne'] at h1
    have hlog2_le : Real.log 2 ≤ ((1 - u) / 4) * (d : ℝ) ^ u * Real.log (d : ℝ) :=
      ((le_of_eq (by field_simp [h1u.ne'])).trans (mul_le_mul_of_nonneg_left hdu_ge_log2
        (by positivity))).trans (le_mul_of_one_le_right (by positivity) hlogd_ge1)
    nlinarith [mul_le_mul_of_nonneg_right hdu_le_2k h1u.le,
      show 0 ≤ Real.log (d : ℝ) by linarith]
  have hlogε_eq : Real.log ε⁻¹ = Real.log 4 + (1 + C₀) * (k : ℝ) + (R / 2) * Real.log ω₀⁻¹ := by
    have hinv : ε⁻¹ = 4 * Real.exp ((1 + C₀) * (k : ℝ)) * (ω₀⁻¹) ^ (R / 2) := by
      dsimp [ε]; rw [mul_inv, mul_inv, Real.exp_neg, inv_inv,
        ← Real.inv_rpow hp.ω₀_pos.le]; norm_num
    rw [hinv, Real.log_mul (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr hp.ω₀_pos) _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow (inv_pos.mpr hp.ω₀_pos)]
  have hdenom_le : (1 + Real.log ε⁻¹) ^ (1 : ℝ) + (d : ℝ) ^ t ≤
      C_den * (d : ℝ) ^ u * Real.log (d : ℝ) := by
    have h1_le_kulog : (k : ℝ) ≤ (d : ℝ) ^ u * Real.log (d : ℝ) :=
      hk_le_du.trans (le_mul_of_one_le_right (by positivity) hlogd_ge1)
    have hdt_le : (d : ℝ) ^ t ≤ (d : ℝ) ^ u * Real.log (d : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hd_ge1 (by dsimp [u]; linarith : t ≤ u)).trans
        (le_mul_of_one_le_right (by positivity) hlogd_ge1)
    have hlin2 : (R / 2) * Real.log ω₀⁻¹ ≤
        (K * Real.log ω₀⁻¹ / 2) * ((d : ℝ) ^ u * Real.log (d : ℝ)) := by
      rw [show (R / 2) * Real.log ω₀⁻¹ = (K * Real.log ω₀⁻¹ / 2) * ((k : ℝ) * Real.log (d : ℝ)) by
        dsimp [R]; ring]; gcongr
    rw [Real.rpow_one, hlogε_eq]; dsimp [C_den]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4),
      (by nlinarith : 1 ≤ (d : ℝ) ^ u * Real.log (d : ℝ))]
  have hM_le : M ≤ ε⁻¹ + (d : ℝ) := by
    have : (Nat.ceil M : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hdN))
    linarith [Nat.le_ceil M, inv_pos.mpr hε_pos]
  have hdenom_pos : 0 < (1 + Real.log ε⁻¹) ^ (1 : ℝ) + (d : ℝ) ^ t := by
    have := Real.log_nonneg ((one_le_inv₀ hε_pos).mpr hε_lt1.le); positivity
  have hnum_lt := ((div_lt_iff₀ hdenom_pos).mp
    (abs_lt.mp (hM d ε hd1 hε_pos hε_lt1 hM_le)).2).trans_le
    (mul_le_mul_of_nonneg_left hdenom_le (by positivity))
  rw [show δ * (C_den * (d : ℝ) ^ u * Real.log (d : ℝ)) =
    ((1 - u) / 4) * (d : ℝ) ^ u * Real.log (d : ℝ) by
    dsimp [δ]; field_simp [hC_den_pos.ne']] at hnum_lt; linarith

end ExpWTOneLtOne

/-! ### 5. Part 7: `EXP-(s, t)-WT` for `s > 1` and `0 < t < 1` -/

section ExpWTGtOneLtOne

private noncomputable def logPlus (x : ℝ) : ℝ := max 1 (Real.log x)

private lemma one_le_logPlus (x : ℝ) : 1 ≤ logPlus x := le_max_left _ _

private lemma log_le_logPlus (x : ℝ) : Real.log x ≤ logPlus x := le_max_right _ _

private lemma inv_four_logPlus_le (x : ℝ) : (4 * logPlus x)⁻¹ ≤ 1 / 4 := (inv_anti₀ (by norm_num)
  (by linarith [one_le_logPlus x] : (4 : ℝ) ≤ 4 * logPlus x)).trans_eq (by norm_num)

private lemma logPlus_le_inv_mul_rpow {x γ : ℝ} (hx : 1 ≤ x) (hγ : 0 < γ) :
    logPlus x ≤ max 1 γ⁻¹ * x ^ γ := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  refine max_le ?_ ((expKorobov_log_le_inv_mul_rpow hx_pos hγ).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hx_pos _).le))
  simpa using mul_le_mul (le_max_left 1 γ⁻¹) (Real.one_le_rpow hx hγ.le)
    zero_le_one (by positivity)

private lemma sum_Ico_rpow_neg_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Ico a b, (j : ℝ) ^ (t - 1) ≤ t⁻¹ * (b : ℝ) ^ t := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hterm : ∀ j ∈ Finset.Ico a b,
        t * (j : ℝ) ^ (t - 1) ≤ (j : ℝ) ^ t - ((j - 1 : ℕ) : ℝ) ^ t := fun j hj ↦ by
      have hj1 : 1 ≤ j := le_trans ha (Finset.mem_Ico.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have h1_eq : 1 - (j : ℝ)⁻¹ = ((j - 1 : ℕ) : ℝ) / (j : ℝ) := by
        rw [Nat.cast_sub hj1, Nat.cast_one, sub_div, div_self hj_pos.ne', one_div]
      have hm := mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted ht0.le
        (sub_pos.mpr ht1).le (by linarith [inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hj1 :
          (1 : ℝ) ≤ (j : ℝ))]) zero_le_one (by ring : t + (1 - t) = 1))
        (Real.rpow_pos_of_pos hj_pos t).le
      rw [Real.one_rpow, mul_one, Real.div_rpow (Nat.cast_nonneg _) hj_pos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hj_pos t).ne',
        show (t * (((j - 1 : ℕ) : ℝ) / (j : ℝ)) + (1 - t) * 1) * (j : ℝ) ^ t =
          (j : ℝ) ^ t - t * ((j : ℝ)⁻¹ * (j : ℝ) ^ t) by rw [← h1_eq]; ring,
        show (j : ℝ)⁻¹ * (j : ℝ) ^ t = (j : ℝ) ^ (t - 1) by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hj_pos]; congr 1; ring] at hm
      linarith
    have hsum := (Finset.sum_le_sum hterm).trans_eq
      (sum_Ico_pred_sub ha hab.le (fun k : ℕ ↦ (k : ℝ) ^ t))
    rw [← Finset.mul_sum] at hsum
    exact (le_inv_mul_iff₀ ht0).mpr (by
      linarith [Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le (α := ℝ).mpr (by omega : b - 1 ≤ b)) ht0.le,
        Real.rpow_nonneg (Nat.cast_nonneg (a - 1)) t])

private lemma gt1_lt1_logPlus_mul_L_le {s t L : ℝ} {d : ℕ} (hs : 1 < s) (ht0 : 0 < t)
    (hL : 1 ≤ L) (hd : 1 ≤ d) :
    let p' : ℝ := (1 + s) / 2; let q' : ℝ := p' / (p' - 1)
    let C_d : ℝ := max 1 ((t / (2 * q'))⁻¹)
    logPlus (d : ℝ) * L ≤ L ^ p' / p' + C_d ^ q' * (d : ℝ) ^ (t / 2) / q' := by
  intro p' q' C_d
  have hp'1 : 1 < p' := (by dsimp [p']; linarith); have hp'_pos : 0 < p' := by linarith
  have hq'_pos : 0 < q' := div_pos hp'_pos (sub_pos.mpr hp'1)
  have hw : p'⁻¹ + q'⁻¹ = 1 := by
    dsimp [q']; field_simp [hp'_pos.ne', (sub_pos.mpr hp'1).ne']; ring
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd := logPlus_le_inv_mul_rpow hd_ge1 (div_pos ht0 (mul_pos zero_lt_two hq'_pos))
  have ham := Real.geom_mean_le_arith_mean2_weighted (inv_pos.mpr hp'_pos).le
    (inv_pos.mpr hq'_pos).le (Real.rpow_nonneg (by linarith : 0 ≤ L) p')
    (Real.rpow_nonneg (by positivity : 0 ≤ C_d * (d : ℝ) ^ (t / (2 * q'))) q') hw
  rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hp'_pos.ne', Real.rpow_one,
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq'_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le,
    show t / (2 * q') * q' = t / 2 by field_simp [hq'_pos.ne']] at ham
  have h1 := mul_le_mul_of_nonneg_left hlogd (by linarith : 0 ≤ L)
  rw [mul_comm L (logPlus (d : ℝ))] at h1; exact h1.trans (ham.trans_eq (by ring))

private lemma gt1_lt1_small_g_sum_le {ω₀ : ℝ} {a b : ℕ → ℝ} (hp : IsExpKorobovParams ω₀ a b)
    {t C₀ : ℝ} (ht0 : 0 < t) (hC₀ : 0 ≤ C₀) (d : ℕ) (hd : 1 ≤ d)
    {Z : ℕ → ℝ} (hZ_pos : ∀ j, 0 < Z j)
    (hZ_bd : ∀ j, Z j ≤ 1 + C₀ * (ω₀ ^ (a j)) ^ (1 - (4 * logPlus (d : ℝ))⁻¹)) :
    let η := (4 * logPlus (d : ℝ))⁻¹; let K_d := Nat.ceil ((d : ℝ) ^ (t / 2))
    let S₁ := Finset.univ.filter (fun j : Fin d ↦ ω₀ ^ (a j.1) < (d : ℝ) ^ (-4 : ℝ))
    let S₂ := Finset.univ.filter (fun j : Fin d ↦ (d : ℝ) ^ (-4 : ℝ) ≤ ω₀ ^ (a j.1) ∧ j.1 < K_d)
    (1 / η) * ((∑ j ∈ S₁, Real.log (Z j.1)) + ∑ j ∈ S₂, Real.log (Z j.1)) ≤
      12 * C₀ * max 1 (4 / t) * (d : ℝ) ^ (3 * t / 4) := by
  intro η K_d S₁ S₂
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1η_eq : 1 / η = 4 * logPlus (d : ℝ) := by dsimp [η]; rw [one_div, inv_inv]
  have hη_le : η ≤ 1 / 4 := inv_four_logPlus_le (d : ℝ)
  have hlog_Z : ∀ j, Real.log (Z j) ≤ C₀ * (ω₀ ^ (a j)) ^ (1 - η) :=
    fun j ↦ log_le_of_le_one_add (hZ_pos j) (hZ_bd j)
  have hS₁ : ∑ j ∈ S₁, Real.log (Z j.1) ≤ C₀ * (d : ℝ) ^ (t / 2) := by
    have hterm : ∀ j ∈ S₁, Real.log (Z j.1) ≤ C₀ * (d : ℝ) ^ (-2 : ℝ) := fun j hj ↦
      (hlog_Z j.1).trans (mul_le_mul_of_nonneg_left (((Real.rpow_le_rpow
        (Real.rpow_pos_of_pos hp.ω₀_pos _).le (Finset.mem_filter.mp hj).2.le
        (by linarith : 0 ≤ 1 - η)).trans_eq (by rw [← Real.rpow_mul hd_pos.le])).trans
        (Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith))) hC₀)
    exact (((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin d)))
        (by positivity)).trans_eq (by
        rw [mul_left_comm, ← Real.rpow_one_add' hd_pos.le (by norm_num),
          show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one]))).trans
      (mul_le_mul_of_nonneg_left
        ((inv_le_one_of_one_le₀ hd_ge1).trans (Real.one_le_rpow hd_ge1 (half_pos ht0).le)) hC₀)
  have hS₂ : ∑ j ∈ S₂, Real.log (Z j.1) ≤ 2 * C₀ * (d : ℝ) ^ (t / 2) := by
    have hcard : (S₂.card : ℝ) ≤ (K_d : ℝ) := Nat.cast_le.mpr
      ((Finset.card_le_card fun _ hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩).trans (card_filter_fin_lt_le d K_d))
    have hKd : (K_d : ℝ) ≤ 2 * (d : ℝ) ^ (t / 2) := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ (t / 2) := Real.one_le_rpow hd_ge1 (half_pos ht0).le
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ) ^ (t / 2) by positivity)]
    have hsum : ∑ j ∈ S₂, Real.log (Z j.1) ≤ (S₂.card : ℝ) * C₀ :=
      (Finset.sum_le_sum fun (j : Fin d) _ ↦ (hlog_Z j.1).trans (mul_le_of_le_one_right hC₀
        (Real.rpow_le_one (Real.rpow_pos_of_pos hp.ω₀_pos _).le
          (Real.rpow_le_one hp.ω₀_pos.le hp.ω₀_lt_one.le (hp.a_pos j.1).le)
          (by linarith)))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    nlinarith
  have hlogd : logPlus (d : ℝ) ≤ max 1 (4 / t) * (d : ℝ) ^ (t / 4) := by
    simpa [show (t / 4)⁻¹ = 4 / t by ring] using
      logPlus_le_inv_mul_rpow (γ := t / 4) hd_ge1 (by positivity)
  rw [h1η_eq]
  have hS₁₂ : ∑ j ∈ S₁, Real.log (Z j.1) + ∑ j ∈ S₂, Real.log (Z j.1) ≤
      3 * C₀ * (d : ℝ) ^ (t / 2) := by linarith
  have h1 : 4 * logPlus (d : ℝ) * ((∑ j ∈ S₁, Real.log (Z j.1)) + ∑ j ∈ S₂, Real.log (Z j.1)) ≤
      12 * C₀ * (d : ℝ) ^ (t / 2) * logPlus (d : ℝ) :=
    (mul_le_mul_of_nonneg_left hS₁₂ (by linarith [one_le_logPlus (d : ℝ)])).trans_eq (by ring)
  exact (h1.trans (mul_le_mul_of_nonneg_left hlogd (by positivity))).trans_eq (by
    rw [show 12 * C₀ * (d : ℝ) ^ (t / 2) * (max 1 (4 / t) * (d : ℝ) ^ (t / 4)) =
      12 * C₀ * max 1 (4 / t) * ((d : ℝ) ^ (t / 4) * (d : ℝ) ^ (t / 2)) by ring,
      ← Real.rpow_add hd_pos, show t / 4 + t / 2 = 3 * t / 4 by ring])

private lemma gt1_lt1_tail_term_le {t C₀ C_log δ' g_val Z_val : ℝ} {d j : ℕ}
    (ht0 : 0 < t) (ht1 : t < 1) (hC₀ : 0 < C₀) (hC_log : 2 / (t * (1 - t)) ≤ C_log)
    (hC_log1 : 1 ≤ C_log) (hd : 1 ≤ d) (hj : 1 ≤ j) (hg_pos : 0 < g_val)
    (hZ_ge1 : 1 ≤ Z_val) (hZ_bd : Z_val ≤ 1 + C₀ * g_val ^ (1 - (4 * logPlus (d : ℝ))⁻¹))
    (hj_Kd : (d : ℝ) ^ (t / 2) ≤ (j : ℝ)) (hj_g : (d : ℝ) ^ (-4 : ℝ) ≤ g_val)
    (hj_g_rpow : (j : ℝ) ^ (1 - t) * g_val ≤ 1)
    (hj_δ' : (j : ℝ) ^ (1 - t) * g_val * logPlus g_val⁻¹ ≤ δ') :
    4 * logPlus (d : ℝ) * Real.log Z_val ≤
      4 * C₀ * Real.exp 1 * C_log * δ' * (j : ℝ) ^ (t - 1) := by
  let η : ℝ := (4 * logPlus (d : ℝ))⁻¹
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hZ_pos : 0 < Z_val := lt_of_lt_of_le zero_lt_one hZ_ge1
  have hlp_pos : 0 < logPlus (d : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_logPlus _)
  have hη_pos : 0 < η := inv_pos.mpr (mul_pos (by norm_num) hlp_pos)
  have hη_le : η ≤ 1 / 4 := inv_four_logPlus_le (d : ℝ)
  have hg_exp : g_val ^ (-η) ≤ Real.exp 1 := by
    have hlog_inv : Real.log g_val⁻¹ ≤ 4 * logPlus (d : ℝ) :=
      ((Real.log_le_log (inv_pos.mpr hg_pos) ((inv_anti₀ (Real.rpow_pos_of_pos hd_pos _)
        hj_g).trans_eq (by rw [← Real.rpow_neg hd_pos.le, neg_neg]))).trans_eq
        (Real.log_rpow hd_pos 4)).trans
        (mul_le_mul_of_nonneg_left (log_le_logPlus d) (by norm_num))
    rw [Real.rpow_def_of_pos hg_pos,
      show Real.log g_val * (-η) = η * Real.log g_val⁻¹ by rw [Real.log_inv]; ring]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hlog_inv hη_pos.le).trans_eq
      (by dsimp [η]; exact inv_mul_cancel₀ (mul_pos (by norm_num) hlp_pos).ne'))
  have hlogZ_j : Real.log Z_val ≤ C₀ * Real.exp 1 * g_val := by
    have hg_1η : g_val ^ (1 - η) ≤ Real.exp 1 * g_val := by
      rw [show 1 - η = 1 + -η by ring, Real.rpow_one_add' hg_pos.le (by linarith)]; nlinarith
    exact (log_le_of_le_one_add hZ_pos hZ_bd).trans (by nlinarith)
  have hlog_d_g : logPlus (d : ℝ) ≤ C_log * logPlus g_val⁻¹ := by
    have hlog_dj : (t / 2) * Real.log (d : ℝ) ≤ Real.log (j : ℝ) := by
      simpa [Real.log_rpow hd_pos] using Real.log_le_log (Real.rpow_pos_of_pos hd_pos _) hj_Kd
    have hlog_jg : (1 - t) * Real.log (j : ℝ) ≤ logPlus g_val⁻¹ := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hj_pos _)
        (by simpa [one_div] using (le_div_iff₀ hg_pos).mpr hj_g_rpow)
      rw [Real.log_rpow hj_pos] at h1; exact h1.trans (log_le_logPlus _)
    have hcomb : (t * (1 - t) / 2) * Real.log (d : ℝ) ≤ logPlus g_val⁻¹ := by
      have := mul_le_mul_of_nonneg_left hlog_dj (sub_pos.mpr ht1).le; linarith
    have hlogd_le : Real.log (d : ℝ) ≤ C_log * logPlus g_val⁻¹ :=
      ((mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 / (t * (1 - t)))).trans_eq'
        (by field_simp [ht0.ne', (sub_pos.mpr ht1).ne'])).trans
        (mul_le_mul_of_nonneg_right hC_log (zero_le_one.trans (one_le_logPlus _)))
    exact max_le (by
      simpa using mul_le_mul hC_log1 (one_le_logPlus _) zero_le_one (zero_le_one.trans hC_log1))
      hlogd_le
  have hg_logPlus_le : g_val * logPlus g_val⁻¹ ≤ δ' * (j : ℝ) ^ (t - 1) :=
    ((mul_le_mul_of_nonneg_left hj_δ' (Real.rpow_pos_of_pos hj_pos (t - 1)).le).trans_eq'
      (by rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hj_pos,
        show (t - 1) + (1 - t) = 0 by ring, Real.rpow_zero, one_mul])).trans_eq (mul_comm _ _)
  have h1 : 4 * logPlus (d : ℝ) * Real.log Z_val ≤
      4 * C₀ * Real.exp 1 * C_log * (g_val * logPlus g_val⁻¹) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hlog_d_g (by norm_num)) hlogZ_j
      (Real.log_nonneg hZ_ge1)
      (mul_nonneg (by norm_num)
        (mul_nonneg (zero_le_one.trans hC_log1) (zero_le_one.trans (one_le_logPlus _))))).trans_eq
      (by ring)
  exact h1.trans ((mul_le_mul_of_nonneg_left hg_logPlus_le
    (by positivity : 0 ≤ 4 * C₀ * Real.exp 1 * C_log)).trans_eq (by ring))

/-- **Theorem 5.6 (Part 7) / Theorem 5.8 (Part 5) (Sufficiency)**: if `s > 1`, `0 < t < 1`, and
`j^{1 - t} a_j ω₀^{a_j} → 0` as `j → ∞`, then `ExpKorobovSpace d ω₀ a b` is `EXP-(s, t)-WT` under
both `abs` and `nor`. -/
theorem expKorobov_expSTWT_gt_one_lt_one_of_tendsto {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s t : ℝ} (hs : 1 < s) (ht0 : 0 < t) (ht1 : t < 1)
    (htend : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0)) :
    let nAbs : ℕ → ℝ → ℕ := fun d ε ↦ let _ := factExpKorobovPos hp d;
      let _ := factExpKorobovSum hp d; expKorobovWorstAll ω₀ a b ErrorCriterion.abs d ε
    let nNor : ℕ → ℝ → ℕ := fun d ε ↦ let _ := factExpKorobovPos hp d;
      let _ := factExpKorobovSum hp d; expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε
    IsExpSTWT nAbs s t ∧ IsExpSTWT nNor s t := by
  intro nAbs nNor
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  have hstwt_abs : IsExpSTWT nAbs s t := by
    intro δ hδ
    let C₀ : ℝ := 2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star)
    have hC₀_pos : 0 < C₀ := by linarith [tailGeomConst_nonneg hp.ω₀_pos (a 0 / 2) b_star]
    let g : ℕ → ℝ := fun j ↦ ω₀ ^ (a j)
    have hg_pos : ∀ j, 0 < g j := fun j ↦ Real.rpow_pos_of_pos hp.ω₀_pos _
    let C_log : ℝ := max 1 (2 / (t * (1 - t))); let C_mul : ℝ := 4 * C₀ * Real.exp 1 * C_log * t⁻¹
    have hC_log_pos : 0 < C_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ' : ℝ := (δ / 2) / C_mul; let c_a : ℝ := max (a 0 * Real.log ω₀⁻¹)⁻¹ 1 * Real.log ω₀⁻¹
    have hδ'_pos : 0 < δ' := div_pos (half_pos hδ) (by positivity)
    have hc_a_pos : 0 < c_a := by positivity
    have hlogPlus_g : ∀ j : ℕ, logPlus (g j)⁻¹ ≤ c_a * a j := fun j ↦ by
      have ha0_pos : 0 < a 0 * Real.log ω₀⁻¹ := mul_pos hp.a_zero_pos hlogω
      have hinv_eq : Real.log (g j)⁻¹ = a j * Real.log ω₀⁻¹ := by
        dsimp [g]; rw [Real.log_inv, Real.log_rpow hp.ω₀_pos,
          show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg]]; ring
      rw [logPlus, hinv_eq, show c_a * a j = max (a 0 * Real.log ω₀⁻¹)⁻¹ 1 * (a j * Real.log ω₀⁻¹)
        by dsimp [c_a]; ring]
      exact max_le ((inv_mul_cancel₀ ha0_pos.ne').symm.trans_le (mul_le_mul (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (hp.a_mono (Nat.zero_le j)) hlogω.le) ha0_pos.le
        (by positivity)))
        (le_mul_of_one_le_left (mul_pos (hp.a_pos j) hlogω).le (le_max_right _ _))
    obtain ⟨J₁_raw, hJ₁⟩ := Metric.tendsto_atTop.mp htend (min (a 0) (δ' / c_a))
      (lt_min hp.a_zero_pos (div_pos hδ'_pos hc_a_pos))
    let J₁ : ℕ := max 1 J₁_raw; have hJ₁_ge1 : 1 ≤ J₁ := le_max_left _ _
    have hJ₁_bd : ∀ j : ℕ, J₁ ≤ j →
        (j : ℝ) ^ (1 - t) * g j ≤ 1 ∧ (j : ℝ) ^ (1 - t) * g j * logPlus (g j)⁻¹ ≤ δ' := by
      intro j hj
      have hj_raw : (j : ℝ) ^ (1 - t) * a j * g j < min (a 0) (δ' / c_a) := by
        simpa [Real.dist_eq, g] using lt_of_le_of_lt (le_abs_self _)
          (hJ₁ j (le_trans (le_max_right _ _) hj))
      have hnn : 0 ≤ (j : ℝ) ^ (1 - t) * g j :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hg_pos j).le
      exact ⟨le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (hp.a_mono (Nat.zero_le j))
          hnn).trans (by linarith [lt_of_lt_of_le hj_raw (min_le_left (a 0) (δ' / c_a))]))
          hp.a_zero_pos,
        ((mul_le_mul_of_nonneg_left (hlogPlus_g j) hnn).trans_eq (by ring)).trans
          ((mul_le_mul_of_nonneg_left (lt_of_lt_of_le hj_raw (min_le_right _ _)).le
            hc_a_pos.le).trans_eq (mul_div_cancel₀ _ hc_a_pos.ne'))⟩
    let p' : ℝ := (1 + s) / 2; let q' : ℝ := p' / (p' - 1)
    let C_d : ℝ := max 1 ((t / (2 * q'))⁻¹)
    have hp'_pos : 0 < p' := by dsimp [p']; linarith
    have hq'_pos : 0 < q' := div_pos hp'_pos (by dsimp [p']; linarith : 0 < p' - 1)
    let c₁ : ℝ := 8 / p'; let c₂ : ℝ := 8 * C_d ^ q' / q' + 12 * C₀ * max 1 (4 / t)
    let c₃ : ℝ := 4 * (J₁ : ℝ) * max 1 ((2 / t) * Real.log (J₁ : ℝ)) * C₀
    have hc₃_nn : 0 ≤ c₃ := by
      have : 1 ≤ max 1 ((2 / t) * Real.log (J₁ : ℝ)) := le_max_left _ _; positivity
    obtain ⟨M, hM⟩ := exp_stwt_ratio_lt_of_bound (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      (by positivity) (by positivity) hc₃_nn hp'_pos (by dsimp [p']; linarith : p' < s)
      (by positivity : 0 < 3 * t / 4) (by linarith : 3 * t / 4 < t) (δ / 2) (half_pos hδ)
    refine ⟨M, fun d ε hd hε hε1 hlarge ↦ abs_div_log_lt_of_ne hd hε hε1 hδ fun hn0 ↦ ?_⟩
    let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
    let L : ℝ := 1 + Real.log ε⁻¹
    have hL1 : 1 ≤ L := by linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    let η : ℝ := (4 * logPlus (d : ℝ))⁻¹; let τ : ℝ := 1 - η
    have hlp_pos : 0 < logPlus (d : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_logPlus _)
    have h1η_eq : 1 / η = 4 * logPlus (d : ℝ) := by dsimp [η]; rw [one_div, inv_inv]
    have hη_pos : 0 < η := inv_pos.mpr (mul_pos (by norm_num) hlp_pos)
    have hτ_ge : 1 / 2 ≤ τ := by linarith [inv_four_logPlus_le (d : ℝ)]
    have hτ0 : 0 < τ := (by linarith); have hτ1 : τ < 1 := by dsimp [τ]; linarith
    have htr := log_expKorobovWorstAll_abs_le_of_rpow_trace hp hd hτ0 hτ1 hε hn0
    rw [show 1 - τ = η by dsimp [τ]; ring] at htr
    have hterm1 : ((2 * τ) / η) * Real.log ε⁻¹ ≤
        (8 / p') * L ^ p' + (8 * C_d ^ q' / q') * (d : ℝ) ^ (3 * t / 4) := by
      have h4lp : 0 ≤ 4 * logPlus (d : ℝ) := (mul_pos (by norm_num) hlp_pos).le
      have h1 : ((2 * τ) / η) * Real.log ε⁻¹ ≤ 8 * (logPlus (d : ℝ) * L) := by
        rw [div_eq_mul_inv, show η⁻¹ = 4 * logPlus (d : ℝ) by simpa [one_div] using h1η_eq]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [τ]; linarith : 2 * τ ≤ 2) h4lp)
          (by dsimp [L]; linarith : Real.log ε⁻¹ ≤ L)
          (Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le))
          (mul_nonneg (by norm_num) h4lp)).trans_eq (by ring)
      have h2 : 8 * (logPlus (d : ℝ) * L) ≤
          (8 / p') * L ^ p' + (8 * C_d ^ q' / q') * (d : ℝ) ^ (t / 2) :=
        (mul_le_mul_of_nonneg_left (gt1_lt1_logPlus_mul_L_le hs ht0 hL1 hd)
          (by norm_num)).trans_eq (by dsimp [p', q']; ring)
      exact h1.trans (h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith : t / 2 ≤ 3 * t / 4))
        (by positivity))))
    let Z : ℕ → ℝ := fun j ↦ ∑' m : ℤ, ω₀ ^ (τ * a j * |(m : ℝ)| ^ (b j))
    have hZ_ge1 : ∀ j, 1 ≤ Z j := fun j ↦
      one_le_tsum_univariate hp.ω₀_pos hp.ω₀_lt_one (mul_pos hτ0 (hp.a_pos j)) (hp.b_pos j)
    have hZ_pos : ∀ j, 0 < Z j := fun j ↦ zero_lt_one.trans_le (hZ_ge1 j)
    have hZ_bd : ∀ j, Z j ≤ 1 + C₀ * (g j) ^ (1 - η) := fun j ↦ by
      rw [show (g j) ^ (1 - η) = ω₀ ^ (τ * a j) by
        dsimp [g, τ]; rw [← Real.rpow_mul hp.ω₀_pos.le, mul_comm]]
      have ha_ge : a 0 / 2 ≤ τ * a j := by
        have := mul_le_mul hτ_ge (hp.a_mono (Nat.zero_le j)) hp.a_zero_pos.le hτ0.le; linarith
      simpa [Z, C₀] using tsum_univariate_le_one_add_const hp.ω₀_pos hp.ω₀_lt_one
        (half_pos hp.a_zero_pos) hb_star ha_ge (hbi j)
    let K_d : ℕ := Nat.ceil ((d : ℝ) ^ (t / 2))
    let S₁ := Finset.univ.filter (fun j : Fin d ↦ g j.1 < (d : ℝ) ^ (-4 : ℝ))
    let S₂ := Finset.univ.filter (fun j : Fin d ↦ (d : ℝ) ^ (-4 : ℝ) ≤ g j.1 ∧ j.1 < K_d)
    let S₃ := Finset.univ.filter (fun j : Fin d ↦ (d : ℝ) ^ (-4 : ℝ) ≤ g j.1 ∧ K_d ≤ j.1)
    let S₃_hd := S₃.filter (fun j : Fin d ↦ j.1 < J₁)
    let S₃_tl := S₃.filter (fun j : Fin d ↦ J₁ ≤ j.1)
    have hsplit_all : ∑ j : Fin d, Real.log (Z j.1) ≤
        ((∑ j ∈ S₁, Real.log (Z j.1)) + ∑ j ∈ S₂, Real.log (Z j.1)) +
          ((∑ j ∈ S₃_hd, Real.log (Z j.1)) + ∑ j ∈ S₃_tl, Real.log (Z j.1)) := by
      have p1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
        (fun j : Fin d ↦ g j.1 < (d : ℝ) ^ (-4 : ℝ)) (fun j ↦ Real.log (Z j.1))).symm
      have p2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin d ↦
        (d : ℝ) ^ (-4 : ℝ) ≤ g j.1)) (fun j : Fin d ↦ j.1 < K_d) (fun j ↦ Real.log (Z j.1))).symm
      have p3 := (Finset.sum_filter_add_sum_filter_not S₃ (fun j : Fin d ↦ j.1 < J₁)
        (fun j ↦ Real.log (Z j.1))).symm
      simp only [not_lt, Finset.filter_filter] at p1 p2 p3
      change _ = (∑ j ∈ S₁, _) + _ at p1; change _ = (∑ j ∈ S₂, _) + ∑ j ∈ S₃, _ at p2
      change _ = (∑ j ∈ S₃_hd, _) + ∑ j ∈ S₃_tl, _ at p3; linarith
    have hS₁₂ := gt1_lt1_small_g_sum_le hp ht0 hC₀_pos.le d hd hZ_pos hZ_bd; dsimp only at hS₁₂
    have hS₃_hd : (1 / η) * ∑ j ∈ S₃_hd, Real.log (Z j.1) ≤ c₃ := by
      rcases S₃_hd.eq_empty_or_nonempty with h_emp | ⟨j₀, hj₀⟩
      · rw [h_emp, Finset.sum_empty, mul_zero]; exact hc₃_nn
      · have hj₀_Kd : (d : ℝ) ^ (t / 2) ≤ (J₁ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
          ((Finset.mem_filter.mp (Finset.mem_filter.mp hj₀).1).2.2.trans
            (Finset.mem_filter.mp hj₀).2.le))
        have hlogd_le : logPlus (d : ℝ) ≤ max 1 ((2 / t) * Real.log (J₁ : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left
            ((Real.log_rpow hd_pos (t / 2)).symm.trans_le
              (Real.log_le_log (Real.rpow_pos_of_pos hd_pos _) hj₀_Kd))
            (by positivity : 0 ≤ 2 / t)
          exact max_le (le_max_left _ _) ((hm.trans_eq' (by field_simp [ht0.ne'])).trans
            (le_max_right _ _))
        have hsum_hd : ∑ j ∈ S₃_hd, Real.log (Z j.1) ≤ (J₁ : ℝ) * C₀ :=
          ((Finset.sum_le_sum fun j _ ↦ (log_le_of_le_one_add (hZ_pos j.1) (hZ_bd j.1)).trans
            (mul_le_of_le_one_right hC₀_pos.le (Real.rpow_le_one (hg_pos j.1).le
              (Real.rpow_le_one hp.ω₀_pos.le hp.ω₀_lt_one.le (hp.a_pos j.1).le)
              hτ0.le))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card fun _ hj ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩).trans
              (card_filter_fin_lt_le d J₁))) hC₀_pos.le)
        rw [h1η_eq]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hlogd_le (by norm_num)) hsum_hd
          (Finset.sum_nonneg fun j _ ↦ Real.log_nonneg (hZ_ge1 j.1))
          (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _)))).trans_eq
          (by dsimp [c₃]; ring)
    have hS₃_tl : (1 / η) * ∑ j ∈ S₃_tl, Real.log (Z j.1) ≤ (δ / 2) * (d : ℝ) ^ t := by
      have hterm : ∀ j ∈ S₃_tl,
          (1 / η) * Real.log (Z j.1) ≤ 4 * C₀ * Real.exp 1 * C_log * δ' * (j.1 : ℝ) ^ (t - 1) :=
        fun j hj ↦ by
          have h1 := (Finset.mem_filter.mp hj).1; have h2 := (Finset.mem_filter.mp hj).2
          rw [h1η_eq]
          exact gt1_lt1_tail_term_le ht0 ht1 hC₀_pos (le_max_right _ _) (le_max_left _ _) hd
            (le_trans hJ₁_ge1 h2) (hg_pos j.1) (hZ_ge1 j.1) (hZ_bd j.1)
            ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_filter.mp h1).2.2))
            (Finset.mem_filter.mp h1).2.1 (hJ₁_bd j.1 h2).1 (hJ₁_bd j.1 h2).2
      have hsum_ico : ∑ j ∈ S₃_tl, (j.1 : ℝ) ^ (t - 1) ≤ t⁻¹ * (d : ℝ) ^ t :=
        (sum_filter_le_Ico (fun _ hj ↦ le_trans hJ₁_ge1 (Finset.mem_filter.mp hj).2)
          (fun k : ℕ ↦ (k : ℝ) ^ (t - 1)) fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _).trans
          (sum_Ico_rpow_neg_le ht0 ht1 (a := 1) le_rfl)
      have h1 : ∑ j ∈ S₃_tl, (1 / η) * Real.log (Z j.1) ≤
          (4 * C₀ * Real.exp 1 * C_log * δ') * (t⁻¹ * (d : ℝ) ^ t) :=
        (Finset.sum_le_sum hterm).trans
          (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_ico (by positivity))
      rw [Finset.mul_sum]
      exact h1.trans_eq (by
        dsimp [δ', C_mul]
        field_simp [hC₀_pos.ne', hC_log_pos.ne', ht0.ne', (Real.exp_pos 1).ne'])
    have hM_lt := hM d ε hd hε hε1 hlarge
    have hmul_split := mul_le_mul_of_nonneg_left hsplit_all (div_pos zero_lt_one hη_pos).le
    have hL_nn : 0 ≤ L ^ s := Real.rpow_nonneg (by linarith) s
    dsimp [c₁, c₂, L, η] at *; linarith [mul_nonneg (by positivity : 0 ≤ δ / 2) hL_nn]
  exact ⟨hstwt_abs, expKorobov_expSTWT_nor_of_abs hp hstwt_abs⟩

end ExpWTGtOneLtOne

end Papers.arxiv_2304_14748
