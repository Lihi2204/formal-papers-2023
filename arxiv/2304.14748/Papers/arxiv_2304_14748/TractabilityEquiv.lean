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

public import Papers.arxiv_2304_14748.TractabilityDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equivalences of Tractability for $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$

Formalizes Theorem 2.4 and Section 4 (Theorems 4.1, 4.2, 4.4, 4.5, and Remark 4.3) of Geng and
Wang (`arXiv:2304.14748`), establishing the equivalence of all twelve algebraic and exponential
tractability notions (`SPT`, `PT`, `QPT`, `WT`, `(s,t)-WT`, `UWT`) between general linear
information $\Lambda^{\mathrm{all}}$ and standard information $\Lambda^{\mathrm{std}}$ in the
worst case setting for the absolute or normalized error criterion, together with equality of the
`ALG-SPT` and `EXP-SPT` exponents and two-sided bounds on the `EXP-QPT` and `ALG-QPT` exponents.

## Main declarations

* `Papers.arxiv_2304_14748.thm4_1_algPT_iff`, `thm4_1_algSPT_iff`, `thm4_1_algSPTExponent_eq`:
  Theorem 4.1 (`ALG-PT`, `ALG-SPT`, and equality of `ALG-p^⋆`).
* `Papers.arxiv_2304_14748.algQPT_iff`, `algSTWT_iff`, `algWT_iff`, `algUWT_iff`:
  algebraic quasi-polynomial and weak tractability equivalences.
* `Papers.arxiv_2304_14748.expPT_iff`, `expSPT_iff`, `expSPTExponent_eq`:
  exponential polynomial and strong polynomial tractability equivalences and equality of `EXP-p^⋆`.
* `Papers.arxiv_2304_14748.thm4_2_expQPT_iff`, `remark4_3_expQPTExponent_le`,
  `remark4_3_algQPTExponent_le`, `remark4_3_expQPTExponent`, `remark4_3_algQPTExponent`:
  Theorem 4.2 (`EXP-QPT`) and Remark 4.3 (two-sided QPT exponent bounds).
* `Papers.arxiv_2304_14748.thm4_4_expSTWT_iff`, `expWT_iff`, `thm4_5_expUWT_iff`:
  Theorems 4.4 and 4.5 (`EXP-(s,t)-WT`, `EXP-WT`, and `EXP-UWT`).
* `Papers.arxiv_2304_14748.thm2_4_tractability_equivalences`:
  Theorem 2.4 combining all twelve tractability equivalences and both `SPT` exponent equalities.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Subsection 2.3 and Section 4):
* Subsection 2.3 (`\label{2.19}`, Theorem 2.4): `thm2_4_tractability_equivalences`.
* Section 4, Theorem 4.1: `thm4_1_algPT_iff`, `thm4_1_algSPT_iff`, `thm4_1_algSPTExponent_eq`.
* Section 4, Theorem 4.2: `thm4_2_expQPT_iff`.
* Section 4, Remark 4.3: `expQPTExponent_le_of_le`, `algQPTExponent_le_of_le`,
  `remark4_3_expQPTExponent_le`, `remark4_3_algQPTExponent_le`, `remark4_3_expQPTExponent`,
  `remark4_3_algQPTExponent`.
* Section 4, Theorem 4.4: `thm4_4_expSTWT_iff`, `expWT_iff`.
* Section 4, Theorem 4.5: `thm4_5_expUWT_iff`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2304_14748

/-! ### 1. Elementary Logarithmic and Rescaling Inequalities -/

section Helpers

private lemma div_pos_and_lt_one {ε c₂ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hc₂ : 1 ≤ c₂) :
    0 < ε / c₂ ∧ ε / c₂ < 1 :=
  ⟨div_pos hε (lt_of_lt_of_le zero_lt_one hc₂),
    lt_of_le_of_lt (div_le_self (le_of_lt hε) hc₂) hε1⟩

private lemma log_inv_nonneg {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : 0 ≤ Real.log ε⁻¹ :=
  Real.log_nonneg ((one_le_inv₀ hε).mpr (le_of_lt hε1))

private lemma log_nat_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (d : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr hd)

private lemma log_inv_div_eq {ε c₂ : ℝ} (hε : 0 < ε) (hc₂ : 1 ≤ c₂) :
    Real.log ((ε / c₂)⁻¹) = Real.log ε⁻¹ + Real.log c₂ := by
  have hc₂pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one hc₂
  rw [inv_div, div_eq_mul_inv, Real.log_mul (ne_of_gt hc₂pos) (inv_ne_zero (ne_of_gt hε)),
    add_comm]

private lemma one_add_add_le_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 + (x + y) ≤ (1 + x) * (1 + y) := by
  nlinarith

private lemma log_one_add_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (1 + a + b) ≤ Real.log (1 + a) + Real.log (1 + b) := by
  have h1 : 0 < 1 + a + b := by linarith
  have h2 : 0 < 1 + a := by linarith
  have h3 : 0 < 1 + b := by linarith
  have hle : 1 + a + b ≤ (1 + a) * (1 + b) := by nlinarith
  calc Real.log (1 + a + b)
      ≤ Real.log ((1 + a) * (1 + b)) := Real.log_le_log h1 hle
    _ = Real.log (1 + a) + Real.log (1 + b) := Real.log_mul (ne_of_gt h2) (ne_of_gt h3)

private lemma one_add_log_inv_div_le {ε c₂ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hc₂ : 1 ≤ c₂) :
    1 + Real.log ((ε / c₂)⁻¹) ≤ (1 + Real.log c₂) * (1 + Real.log ε⁻¹) := by
  rw [log_inv_div_eq hε hc₂, mul_comm]
  exact one_add_add_le_mul (log_inv_nonneg hε hε1) (Real.log_nonneg hc₂)

private lemma one_add_log_log_inv_div_le {ε c₂ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hc₂ : 1 ≤ c₂) :
    1 + Real.log (Real.log ((ε / c₂)⁻¹) + 1) ≤
      (1 + Real.log (Real.log c₂ + 1)) * (1 + Real.log (Real.log ε⁻¹ + 1)) := by
  have hlog : Real.log (Real.log ((ε / c₂)⁻¹) + 1) ≤
      Real.log (Real.log ε⁻¹ + 1) + Real.log (Real.log c₂ + 1) := by
    have heq1 : Real.log ((ε / c₂)⁻¹) + 1 = 1 + Real.log ε⁻¹ + Real.log c₂ := by
      rw [log_inv_div_eq hε hc₂]; ring
    rw [heq1, add_comm (Real.log ε⁻¹) 1, add_comm (Real.log c₂) 1]
    exact log_one_add_add_le (log_inv_nonneg hε hε1) (Real.log_nonneg hc₂)
  have h1 : 0 ≤ Real.log (Real.log ε⁻¹ + 1) :=
    Real.log_nonneg (by linarith [log_inv_nonneg hε hε1])
  have h2 : 0 ≤ Real.log (Real.log c₂ + 1) :=
    Real.log_nonneg (by linarith [Real.log_nonneg hc₂])
  calc 1 + Real.log (Real.log ((ε / c₂)⁻¹) + 1)
      ≤ 1 + (Real.log (Real.log ε⁻¹ + 1) + Real.log (Real.log c₂ + 1)) := by linarith
    _ ≤ (1 + Real.log (Real.log ε⁻¹ + 1)) * (1 + Real.log (Real.log c₂ + 1)) :=
        one_add_add_le_mul h1 h2
    _ = (1 + Real.log (Real.log c₂ + 1)) * (1 + Real.log (Real.log ε⁻¹ + 1)) := mul_comm _ _

private lemma algPT_bound_transfer {nAll nStd : ℕ → ℝ → ℕ} {c₁ : ℕ} {c₂ C p q : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂))
    (hC : 0 < C)
    (hall : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nAll d ε : ℝ) ≤ C * (d : ℝ) ^ q * ε⁻¹ ^ p) :
    0 < 2 * (c₁ : ℝ) * C * c₂ ^ p ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
        (nStd d ε : ℝ) ≤ 2 * (c₁ : ℝ) * C * c₂ ^ p * (d : ℝ) ^ q * ε⁻¹ ^ p := by
  have hc₁pos : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hc₁)
  have hc₂pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one hc₂
  refine ⟨by positivity, fun d ε hd hε hε1 ↦ ?_⟩
  obtain ⟨hε', hε'1⟩ := div_pos_and_lt_one hε hε1 hc₂
  have h1 : (nStd d ε : ℝ) ≤ 2 * (c₁ : ℝ) * (nAll d (ε / c₂) : ℝ) := by
    exact_mod_cast h_bound d ε hd hε hε1
  have h2 := hall d (ε / c₂) hd hε' hε'1
  have h3 : (ε / c₂)⁻¹ ^ p = c₂ ^ p * ε⁻¹ ^ p := by
    rw [inv_div, div_eq_mul_inv, Real.mul_rpow (le_of_lt hc₂pos) (inv_nonneg.mpr (le_of_lt hε))]
  calc (nStd d ε : ℝ)
      ≤ 2 * (c₁ : ℝ) * (nAll d (ε / c₂) : ℝ) := h1
    _ ≤ 2 * (c₁ : ℝ) * (C * (d : ℝ) ^ q * (ε / c₂)⁻¹ ^ p) := by gcongr
    _ = 2 * (c₁ : ℝ) * C * c₂ ^ p * (d : ℝ) ^ q * ε⁻¹ ^ p := by rw [h3]; ring

private lemma expPT_bound_transfer {nAll nStd : ℕ → ℝ → ℕ} {c₁ : ℕ} {c₂ C p q : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂))
    (hC : 0 < C) (hp : 0 ≤ p)
    (hall : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nAll d ε : ℝ) ≤ C * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p) :
    0 < 2 * (c₁ : ℝ) * C * (1 + Real.log c₂) ^ p ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
        (nStd d ε : ℝ) ≤
          2 * (c₁ : ℝ) * C * (1 + Real.log c₂) ^ p * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p := by
  have hc₁pos : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hc₁)
  have hbase : 0 < 1 + Real.log c₂ := by linarith [Real.log_nonneg hc₂]
  refine ⟨by positivity, fun d ε hd hε hε1 ↦ ?_⟩
  obtain ⟨hε', hε'1⟩ := div_pos_and_lt_one hε hε1 hc₂
  have h1 : (nStd d ε : ℝ) ≤ 2 * (c₁ : ℝ) * (nAll d (ε / c₂) : ℝ) := by
    exact_mod_cast h_bound d ε hd hε hε1
  have h2 := hall d (ε / c₂) hd hε' hε'1
  have hlog_le : Real.log ((ε / c₂)⁻¹) + 1 ≤ (1 + Real.log c₂) * (Real.log ε⁻¹ + 1) := by
    have := one_add_log_inv_div_le hε hε1 hc₂; linarith
  have hnonneg : 0 ≤ Real.log ((ε / c₂)⁻¹) + 1 := by linarith [log_inv_nonneg hε' hε'1]
  have h3 : (Real.log ((ε / c₂)⁻¹) + 1) ^ p ≤
      (1 + Real.log c₂) ^ p * (Real.log ε⁻¹ + 1) ^ p :=
    calc (Real.log ((ε / c₂)⁻¹) + 1) ^ p
        ≤ ((1 + Real.log c₂) * (Real.log ε⁻¹ + 1)) ^ p := Real.rpow_le_rpow hnonneg hlog_le hp
      _ = (1 + Real.log c₂) ^ p * (Real.log ε⁻¹ + 1) ^ p :=
          Real.mul_rpow (le_of_lt hbase) (by linarith [log_inv_nonneg hε hε1])
  have hdq : 0 ≤ (d : ℝ) ^ q := Real.rpow_nonneg (Nat.cast_nonneg d) q
  calc (nStd d ε : ℝ)
      ≤ 2 * (c₁ : ℝ) * (nAll d (ε / c₂) : ℝ) := h1
    _ ≤ 2 * (c₁ : ℝ) * (C * (d : ℝ) ^ q * (Real.log ((ε / c₂)⁻¹) + 1) ^ p) := by gcongr
    _ ≤ 2 * (c₁ : ℝ) * (C * (d : ℝ) ^ q *
          ((1 + Real.log c₂) ^ p * (Real.log ε⁻¹ + 1) ^ p)) := by gcongr
    _ = 2 * (c₁ : ℝ) * C * (1 + Real.log c₂) ^ p * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p := by ring

private lemma algQPT_bound_transfer {nAll nStd : ℕ → ℝ → ℕ} {c₁ : ℕ} {c₂ C t : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂))
    (hC : 0 < C) (ht : 0 ≤ t)
    (hall : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nAll d ε : ℝ) ≤ C * Real.exp (t * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹))) :
    0 < 2 * (c₁ : ℝ) * C ∧ 0 ≤ t * (1 + Real.log c₂) ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
        (nStd d ε : ℝ) ≤
          2 * (c₁ : ℝ) * C *
            Real.exp (t * (1 + Real.log c₂) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹)) := by
  have hc₁pos : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hc₁)
  have hlogc₂ : 0 ≤ Real.log c₂ := Real.log_nonneg hc₂
  refine ⟨by positivity, by positivity, fun d ε hd hε hε1 ↦ ?_⟩
  obtain ⟨hε', hε'1⟩ := div_pos_and_lt_one hε hε1 hc₂
  have h1 : (nStd d ε : ℝ) ≤ 2 * (c₁ : ℝ) * (nAll d (ε / c₂) : ℝ) := by
    exact_mod_cast h_bound d ε hd hε hε1
  have h2 := hall d (ε / c₂) hd hε' hε'1
  have hdlog : 0 ≤ t * (1 + Real.log (d : ℝ)) := by have := log_nat_nonneg hd; positivity
  have hexp : t * (1 + Real.log (d : ℝ)) * (1 + Real.log ((ε / c₂)⁻¹)) ≤
      t * (1 + Real.log c₂) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) :=
    calc t * (1 + Real.log (d : ℝ)) * (1 + Real.log ((ε / c₂)⁻¹))
        ≤ t * (1 + Real.log (d : ℝ)) * ((1 + Real.log c₂) * (1 + Real.log ε⁻¹)) :=
          mul_le_mul_of_nonneg_left (one_add_log_inv_div_le hε hε1 hc₂) hdlog
      _ = t * (1 + Real.log c₂) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) := by ring
  calc (nStd d ε : ℝ)
      ≤ 2 * (c₁ : ℝ) * (nAll d (ε / c₂) : ℝ) := h1
    _ ≤ 2 * (c₁ : ℝ) *
          (C * Real.exp (t * (1 + Real.log (d : ℝ)) * (1 + Real.log ((ε / c₂)⁻¹)))) := by gcongr
    _ ≤ 2 * (c₁ : ℝ) *
          (C * Real.exp
            (t * (1 + Real.log c₂) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹))) := by gcongr
    _ = 2 * (c₁ : ℝ) * C *
          Real.exp (t * (1 + Real.log c₂) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹)) := by ring

private lemma expQPT_bound_transfer {nAll nStd : ℕ → ℝ → ℕ} {c₁ : ℕ} {c₂ C t : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂))
    (hC : 0 < C) (ht : 0 ≤ t)
    (hall : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nAll d ε : ℝ) ≤
        C * Real.exp (t * (1 + Real.log (d : ℝ)) * (1 + Real.log (Real.log ε⁻¹ + 1)))) :
    0 < 2 * (c₁ : ℝ) * C ∧ 0 ≤ t * (1 + Real.log (Real.log c₂ + 1)) ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
        (nStd d ε : ℝ) ≤
          2 * (c₁ : ℝ) * C *
            Real.exp (t * (1 + Real.log (Real.log c₂ + 1)) * (1 + Real.log (d : ℝ)) *
              (1 + Real.log (Real.log ε⁻¹ + 1))) := by
  have hc₁pos : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hc₁)
  have hlogc₂ : 0 ≤ Real.log (Real.log c₂ + 1) :=
    Real.log_nonneg (by linarith [Real.log_nonneg hc₂])
  refine ⟨by positivity, by positivity, fun d ε hd hε hε1 ↦ ?_⟩
  obtain ⟨hε', hε'1⟩ := div_pos_and_lt_one hε hε1 hc₂
  have h1 : (nStd d ε : ℝ) ≤ 2 * (c₁ : ℝ) * (nAll d (ε / c₂) : ℝ) := by
    exact_mod_cast h_bound d ε hd hε hε1
  have h2 := hall d (ε / c₂) hd hε' hε'1
  have hdlog : 0 ≤ t * (1 + Real.log (d : ℝ)) := by have := log_nat_nonneg hd; positivity
  have hexp : t * (1 + Real.log (d : ℝ)) * (1 + Real.log (Real.log ((ε / c₂)⁻¹) + 1)) ≤
      t * (1 + Real.log (Real.log c₂ + 1)) * (1 + Real.log (d : ℝ)) *
        (1 + Real.log (Real.log ε⁻¹ + 1)) :=
    calc t * (1 + Real.log (d : ℝ)) * (1 + Real.log (Real.log ((ε / c₂)⁻¹) + 1))
        ≤ t * (1 + Real.log (d : ℝ)) *
            ((1 + Real.log (Real.log c₂ + 1)) * (1 + Real.log (Real.log ε⁻¹ + 1))) :=
          mul_le_mul_of_nonneg_left (one_add_log_log_inv_div_le hε hε1 hc₂) hdlog
      _ = t * (1 + Real.log (Real.log c₂ + 1)) * (1 + Real.log (d : ℝ)) *
            (1 + Real.log (Real.log ε⁻¹ + 1)) := by ring
  calc (nStd d ε : ℝ)
      ≤ 2 * (c₁ : ℝ) * (nAll d (ε / c₂) : ℝ) := h1
    _ ≤ 2 * (c₁ : ℝ) *
          (C * Real.exp
            (t * (1 + Real.log (d : ℝ)) * (1 + Real.log (Real.log ((ε / c₂)⁻¹) + 1)))) := by
        gcongr
    _ ≤ 2 * (c₁ : ℝ) *
          (C * Real.exp
            (t * (1 + Real.log (Real.log c₂ + 1)) * (1 + Real.log (d : ℝ)) *
              (1 + Real.log (Real.log ε⁻¹ + 1)))) := by gcongr
    _ = 2 * (c₁ : ℝ) * C *
          Real.exp (t * (1 + Real.log (Real.log c₂ + 1)) * (1 + Real.log (d : ℝ)) *
            (1 + Real.log (Real.log ε⁻¹ + 1))) := by ring

private lemma stwt_reverse_of_le {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    {φ ψ : ℕ → ℝ → ℝ}
    (hden : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → 0 < φ d ε + ψ d ε)
    (hstd : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      M ≤ ε⁻¹ + (d : ℝ) → |Real.log (nStd d ε : ℝ) / (φ d ε + ψ d ε)| < δ) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      M ≤ ε⁻¹ + (d : ℝ) → |Real.log (nAll d ε : ℝ) / (φ d ε + ψ d ε)| < δ := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hstd δ hδ
  refine ⟨M, fun d ε hd hε hε1 hlarge ↦ ?_⟩
  have hD : 0 < φ d ε + ψ d ε := hden d ε hd hε hε1
  by_cases hn : nAll d ε = 0
  · simp [hn, hδ]
  · have hle1 : (1 : ℝ) ≤ (nAll d ε : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have hlog_le : Real.log (nAll d ε : ℝ) ≤ Real.log (nStd d ε : ℝ) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one hle1) (Nat.cast_le.mpr (h_le d ε hd hε hε1))
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hle1) (le_of_lt hD))]
    calc Real.log (nAll d ε : ℝ) / (φ d ε + ψ d ε)
        ≤ Real.log (nStd d ε : ℝ) / (φ d ε + ψ d ε) :=
          div_le_div_of_nonneg_right hlog_le (le_of_lt hD)
      _ ≤ |Real.log (nStd d ε : ℝ) / (φ d ε + ψ d ε)| := le_abs_self _
      _ < δ := hM d ε hd hε hε1 hlarge

private lemma stwt_forward_transfer {nAll nStd : ℕ → ℝ → ℕ} {c₁ : ℕ} {c₂ K : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hK : 1 ≤ K)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂))
    {φ ψ : ℕ → ℝ → ℝ}
    (hden : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → 0 < φ d ε + ψ d ε)
    (hden_scale : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      φ d (ε / c₂) + ψ d (ε / c₂) ≤ K * (φ d ε + ψ d ε))
    (hdom : ∀ δ : ℝ, 0 < δ → ∃ M₂ : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      M₂ ≤ ε⁻¹ + (d : ℝ) → Real.log (2 * (c₁ : ℝ)) / (φ d ε + ψ d ε) ≤ δ / 2)
    (hall : ∀ δ : ℝ, 0 < δ → ∃ M₁ : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      M₁ ≤ ε⁻¹ + (d : ℝ) → |Real.log (nAll d ε : ℝ) / (φ d ε + ψ d ε)| < δ) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      M ≤ ε⁻¹ + (d : ℝ) → |Real.log (nStd d ε : ℝ) / (φ d ε + ψ d ε)| < δ := by
  intro δ hδ
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨M₁, hM₁⟩ := hall (δ / (2 * K)) (by positivity)
  obtain ⟨M₂, hM₂⟩ := hdom δ hδ
  refine ⟨max M₁ M₂, fun d ε hd hε hε1 hlarge ↦ ?_⟩
  have hD : 0 < φ d ε + ψ d ε := hden d ε hd hε hε1
  by_cases hn : nStd d ε = 0
  · simp [hn, hδ]
  · obtain ⟨hε', hε'1⟩ := div_pos_and_lt_one hε hε1 hc₂
    have h_all_ne : nAll d (ε / c₂) ≠ 0 := by
      intro h0; have := h_bound d ε hd hε hε1; rw [h0, mul_zero] at this; omega
    have hstd1 : (1 : ℝ) ≤ (nStd d ε : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have hall1 : (1 : ℝ) ≤ (nAll d (ε / c₂) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr h_all_ne)
    have h2c₁_pos : (0 : ℝ) < 2 * (c₁ : ℝ) := by
      have : (1 : ℝ) ≤ (c₁ : ℝ) := Nat.one_le_cast.mpr hc₁; linarith
    have h_cast_le : (nStd d ε : ℝ) ≤ (2 * (c₁ : ℝ)) * (nAll d (ε / c₂) : ℝ) := by
      exact_mod_cast h_bound d ε hd hε hε1
    have hlog_std : Real.log (nStd d ε : ℝ) ≤
        Real.log (2 * (c₁ : ℝ)) + Real.log (nAll d (ε / c₂) : ℝ) :=
      calc Real.log (nStd d ε : ℝ)
          ≤ Real.log ((2 * (c₁ : ℝ)) * (nAll d (ε / c₂) : ℝ)) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one hstd1) h_cast_le
        _ = Real.log (2 * (c₁ : ℝ)) + Real.log (nAll d (ε / c₂) : ℝ) :=
            Real.log_mul (ne_of_gt h2c₁_pos) (ne_of_gt (lt_of_lt_of_le zero_lt_one hall1))
    have hD' : 0 < φ d (ε / c₂) + ψ d (ε / c₂) := hden d (ε / c₂) hd hε' hε'1
    have hlog_all0 : 0 ≤ Real.log (nAll d (ε / c₂) : ℝ) := Real.log_nonneg hall1
    have hinv_le : ε⁻¹ ≤ (ε / c₂)⁻¹ := by
      rw [inv_div, div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr (le_of_lt hε)) hc₂
    have hq_all : Real.log (nAll d (ε / c₂) : ℝ) / (φ d (ε / c₂) + ψ d (ε / c₂)) <
        δ / (2 * K) :=
      calc Real.log (nAll d (ε / c₂) : ℝ) / (φ d (ε / c₂) + ψ d (ε / c₂))
          ≤ |Real.log (nAll d (ε / c₂) : ℝ) / (φ d (ε / c₂) + ψ d (ε / c₂))| := le_abs_self _
        _ < δ / (2 * K) := hM₁ d (ε / c₂) hd hε' hε'1 (by linarith [le_of_max_le_left hlarge])
    have hterm2 : Real.log (nAll d (ε / c₂) : ℝ) / (φ d ε + ψ d ε) < δ / 2 := by
      have h1 : Real.log (nAll d (ε / c₂) : ℝ) / (φ d ε + ψ d ε) ≤
          (Real.log (nAll d (ε / c₂) : ℝ) / (φ d (ε / c₂) + ψ d (ε / c₂))) * K := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hD hD']
        calc Real.log (nAll d (ε / c₂) : ℝ) * (φ d (ε / c₂) + ψ d (ε / c₂))
            ≤ Real.log (nAll d (ε / c₂) : ℝ) * (K * (φ d ε + ψ d ε)) :=
              mul_le_mul_of_nonneg_left (hden_scale d ε hd hε hε1) hlog_all0
          _ = Real.log (nAll d (ε / c₂) : ℝ) * K * (φ d ε + ψ d ε) := by ring
      calc Real.log (nAll d (ε / c₂) : ℝ) / (φ d ε + ψ d ε)
          ≤ (Real.log (nAll d (ε / c₂) : ℝ) / (φ d (ε / c₂) + ψ d (ε / c₂))) * K := h1
        _ < (δ / (2 * K)) * K := mul_lt_mul_of_pos_right hq_all hKpos
        _ = δ / 2 := by field_simp
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hstd1) (le_of_lt hD))]
    calc Real.log (nStd d ε : ℝ) / (φ d ε + ψ d ε)
        ≤ (Real.log (2 * (c₁ : ℝ)) + Real.log (nAll d (ε / c₂) : ℝ)) / (φ d ε + ψ d ε) :=
          div_le_div_of_nonneg_right hlog_std (le_of_lt hD)
      _ = Real.log (2 * (c₁ : ℝ)) / (φ d ε + ψ d ε) +
            Real.log (nAll d (ε / c₂) : ℝ) / (φ d ε + ψ d ε) := add_div _ _ _
      _ < δ / 2 + δ / 2 :=
          add_lt_add_of_le_of_lt (hM₂ d ε hd hε hε1 (le_of_max_le_right hlarge)) hterm2
      _ = δ := add_halves δ

private lemma iInf_scale_le {P Q : ℝ≥0 → Prop} {α : ℝ} (hα1 : 1 ≤ α)
    (htrans : ∀ t : ℝ≥0, P t → Q ⟨(t : ℝ) * α, mul_nonneg t.2 (le_trans zero_le_one hα1)⟩) :
    (⨅ (t : ℝ≥0) (_ : Q t), (t : ℝ≥0∞)) ≤
      ENNReal.ofReal α * (⨅ (t : ℝ≥0) (_ : P t), (t : ℝ≥0∞)) := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  set κ : ℝ≥0∞ := ENNReal.ofReal α
  have hκ0 : κ ≠ 0 := by simp [κ, hαpos]
  rw [mul_comm, ← ENNReal.div_le_iff hκ0 ENNReal.ofReal_ne_top]
  refine le_iInf fun (t : ℝ≥0) ↦ le_iInf fun hp ↦ ?_
  rw [ENNReal.div_le_iff hκ0 ENNReal.ofReal_ne_top, mul_comm]
  let t' : ℝ≥0 := ⟨(t : ℝ) * α, mul_nonneg t.2 (le_of_lt hαpos)⟩
  have ht'_eq : (t' : ℝ≥0∞) = κ * (t : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, show (t' : ℝ) = (t : ℝ) * α from rfl,
      ENNReal.ofReal_mul t.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_comm]
  rw [← ht'_eq]
  exact iInf_le_of_le t' (iInf_le _ (htrans t hp))

end Helpers

/-! ### 2. Theorem 4.1: `ALG-PT`, `ALG-SPT`, and `ALG-p^⋆` -/

section Theorem41

/-- **Theorem 4.1 (Part 1)**: `ALG-PT` for $\Lambda^{\mathrm{all}}$ is equivalent to `ALG-PT`
for $\Lambda^{\mathrm{std}}$. -/
theorem thm4_1_algPT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsAlgPT nAll ↔ IsAlgPT nStd :=
  ⟨fun ⟨C, p, q, hC, hp, hq, hall⟩ ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
    obtain ⟨hC', hstd⟩ := algPT_bound_transfer hc₁ hc₂ hb hC hall
    exact ⟨2 * (c₁ : ℝ) * C * c₂ ^ p, p, q, hC', hp, hq, hstd⟩,
   fun ⟨C, p, q, hC, hp, hq, hstd⟩ ↦ ⟨C, p, q, hC, hp, hq, fun d ε hd hε hε1 ↦
    le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩⟩

/-- **Theorem 4.1 (Part 2)**: `ALG-SPT` for $\Lambda^{\mathrm{all}}$ is equivalent to `ALG-SPT`
for $\Lambda^{\mathrm{std}}$. -/
theorem thm4_1_algSPT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsAlgSPT nAll ↔ IsAlgSPT nStd :=
  ⟨fun ⟨C, p, hC, hp, hall⟩ ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
    obtain ⟨hC', hstd⟩ := algPT_bound_transfer (q := 0) hc₁ hc₂ hb hC (fun d ε hd hε hε1 ↦ by
      simpa using hall d ε hd hε hε1)
    exact ⟨2 * (c₁ : ℝ) * C * c₂ ^ p, p, hC', hp, fun d ε hd hε hε1 ↦ by
      simpa using hstd d ε hd hε hε1⟩,
   fun ⟨C, p, hC, hp, hstd⟩ ↦ ⟨C, p, hC, hp, fun d ε hd hε hε1 ↦
    le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩⟩

/-- **Theorem 4.1 (Part 3)**: The `ALG-SPT` exponents for $\Lambda^{\mathrm{all}}$ and
$\Lambda^{\mathrm{std}}$ coincide: `ALG-p^⋆(Λ^all) = ALG-p^⋆(Λ^std)`. -/
theorem thm4_1_algSPTExponent_eq {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    algSPTExponent nAll = algSPTExponent nStd := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
  refine iInf_congr fun (p : ℝ≥0) ↦ ?_
  have hiff : (∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → (nAll d ε : ℝ) ≤ C * ε⁻¹ ^ (p : ℝ)) ↔
      (∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → (nStd d ε : ℝ) ≤ C * ε⁻¹ ^ (p : ℝ)) :=
    ⟨fun ⟨C, hC, hall⟩ ↦ by
      obtain ⟨hC', hstd⟩ := algPT_bound_transfer (q := 0) hc₁ hc₂ hb hC (fun d ε hd hε hε1 ↦ by
        simpa using hall d ε hd hε hε1)
      exact ⟨2 * (c₁ : ℝ) * C * c₂ ^ (p : ℝ), hC', fun d ε hd hε hε1 ↦ by
        simpa using hstd d ε hd hε hε1⟩,
     fun ⟨C, hC, hstd⟩ ↦ ⟨C, hC, fun d ε hd hε hε1 ↦
      le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩⟩
  simp only [hiff]

end Theorem41

/-! ### 3. Algebraic QPT and Weak Tractability Equivalences -/

section AlgQPTAndWT

/-- `ALG-QPT` for $\Lambda^{\mathrm{all}}$ is equivalent to `ALG-QPT` for
$\Lambda^{\mathrm{std}}$. -/
theorem algQPT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsAlgQPT nAll ↔ IsAlgQPT nStd :=
  ⟨fun ⟨C, t, hC, ht, hall⟩ ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
    obtain ⟨hC', ht', hstd⟩ := algQPT_bound_transfer hc₁ hc₂ hb hC ht hall
    exact ⟨2 * (c₁ : ℝ) * C, t * (1 + Real.log c₂), hC', ht', hstd⟩,
   fun ⟨C, t, hC, ht, hstd⟩ ↦ ⟨C, t, hC, ht, fun d ε hd hε hε1 ↦
    le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩⟩

/-- For fixed `s, t > 0`, `ALG-(s,t)-WT` for $\Lambda^{\mathrm{all}}$ is equivalent to
`ALG-(s,t)-WT` for $\Lambda^{\mathrm{std}}$. -/
theorem algSTWT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgSTWT nAll s t ↔ IsAlgSTWT nStd s t := by
  have hden : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → 0 < ε⁻¹ ^ s + (d : ℝ) ^ t := by
    intro d ε hd hε _
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
    positivity
  refine ⟨fun hall ↦ ?_, stwt_reverse_of_le h_le hden⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
  have hc₂pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one hc₂
  have hK : 1 ≤ c₂ ^ s := Real.one_le_rpow hc₂ (le_of_lt hs)
  refine stwt_forward_transfer hc₁ hc₂ hK hb hden (fun d ε hd hε hε1 ↦ ?_) (fun δ hδ ↦ ?_) hall
  · have h1 : (ε / c₂)⁻¹ ^ s = c₂ ^ s * ε⁻¹ ^ s := by
      rw [inv_div, div_eq_mul_inv, Real.mul_rpow (le_of_lt hc₂pos) (inv_nonneg.mpr (le_of_lt hε))]
    have hd_nonneg : 0 ≤ (d : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg d) t
    calc (ε / c₂)⁻¹ ^ s + (d : ℝ) ^ t
        = c₂ ^ s * ε⁻¹ ^ s + (d : ℝ) ^ t := by rw [h1]
      _ ≤ c₂ ^ s * ε⁻¹ ^ s + c₂ ^ s * (d : ℝ) ^ t := by
          gcongr; exact le_mul_of_one_le_left hd_nonneg hK
      _ = c₂ ^ s * (ε⁻¹ ^ s + (d : ℝ) ^ t) := by ring
  · let L := Real.log (2 * (c₁ : ℝ))
    let B := max 1 (max ((2 * L / δ) ^ s⁻¹) ((2 * L / δ) ^ t⁻¹))
    refine ⟨2 * B, fun d ε hd hε hε1 hlarge ↦ ?_⟩
    have hL0 : 0 ≤ L := by
      have : (1 : ℝ) ≤ (c₁ : ℝ) := Nat.one_le_cast.mpr hc₁; exact Real.log_nonneg (by linarith)
    have hD : 0 < ε⁻¹ ^ s + (d : ℝ) ^ t := hden d ε hd hε hε1
    have h2L_le : 2 * L / δ ≤ ε⁻¹ ^ s + (d : ℝ) ^ t := by
      by_cases hcase : B ≤ ε⁻¹
      · have hBs : (2 * L / δ) ^ s⁻¹ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
        have hpow : ((2 * L / δ) ^ s⁻¹) ^ s ≤ ε⁻¹ ^ s :=
          Real.rpow_le_rpow (by positivity) (le_trans hBs hcase) (le_of_lt hs)
        rw [Real.rpow_inv_rpow (by positivity) (ne_of_gt hs)] at hpow
        linarith [Real.rpow_nonneg (Nat.cast_nonneg d) t]
      · push Not at hcase
        have hBt : (2 * L / δ) ^ t⁻¹ ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
        have hpow : ((2 * L / δ) ^ t⁻¹) ^ t ≤ (d : ℝ) ^ t :=
          Real.rpow_le_rpow (by positivity) (le_trans hBt (by linarith)) (le_of_lt ht)
        rw [Real.rpow_inv_rpow (by positivity) (ne_of_gt ht)] at hpow
        linarith [Real.rpow_nonneg (inv_nonneg.mpr (le_of_lt hε)) s]
    rw [div_le_iff₀ hδ] at h2L_le
    rw [div_le_iff₀ hD]
    linarith [show 2 * L = δ * (2 * L / δ) by field_simp]

/-- `ALG-WT` for $\Lambda^{\mathrm{all}}$ is equivalent to `ALG-WT` for $\Lambda^{\mathrm{std}}$. -/
theorem algWT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsAlgWT nAll ↔ IsAlgWT nStd :=
  algSTWT_iff h_le h_bound zero_lt_one zero_lt_one

/-- `ALG-UWT` for $\Lambda^{\mathrm{all}}$ is equivalent to `ALG-UWT` for
$\Lambda^{\mathrm{std}}$. -/
theorem algUWT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsAlgUWT nAll ↔ IsAlgUWT nStd :=
  ⟨fun hall α β hα hβ ↦ (algSTWT_iff h_le h_bound hα hβ).mp (hall α β hα hβ),
   fun hstd α β hα hβ ↦ (algSTWT_iff h_le h_bound hα hβ).mpr (hstd α β hα hβ)⟩

end AlgQPTAndWT

/-! ### 4. Exponential Tractability: Theorems 4.2, 4.4, 4.5, and Remark 4.3 -/

section ExponentialTractability

/-- `EXP-PT` for $\Lambda^{\mathrm{all}}$ is equivalent to `EXP-PT` for $\Lambda^{\mathrm{std}}$. -/
theorem expPT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsExpPT nAll ↔ IsExpPT nStd :=
  ⟨fun ⟨C, p, q, hC, hp, hq, hall⟩ ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
    obtain ⟨hC', hstd⟩ := expPT_bound_transfer hc₁ hc₂ hb hC hp hall
    exact ⟨2 * (c₁ : ℝ) * C * (1 + Real.log c₂) ^ p, p, q, hC', hp, hq, hstd⟩,
   fun ⟨C, p, q, hC, hp, hq, hstd⟩ ↦ ⟨C, p, q, hC, hp, hq, fun d ε hd hε hε1 ↦
    le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩⟩

/-- `EXP-SPT` for $\Lambda^{\mathrm{all}}$ is equivalent to `EXP-SPT` for
$\Lambda^{\mathrm{std}}$. -/
theorem expSPT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsExpSPT nAll ↔ IsExpSPT nStd :=
  ⟨fun ⟨C, p, hC, hp, hall⟩ ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
    obtain ⟨hC', hstd⟩ := expPT_bound_transfer (q := 0) hc₁ hc₂ hb hC hp (fun d ε hd hε hε1 ↦ by
      simpa using hall d ε hd hε hε1)
    exact ⟨2 * (c₁ : ℝ) * C * (1 + Real.log c₂) ^ p, p, hC', hp, fun d ε hd hε hε1 ↦ by
      simpa using hstd d ε hd hε hε1⟩,
   fun ⟨C, p, hC, hp, hstd⟩ ↦ ⟨C, p, hC, hp, fun d ε hd hε hε1 ↦
    le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩⟩

/-- The `EXP-SPT` exponents for $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ coincide:
`EXP-p^⋆(Λ^all) = EXP-p^⋆(Λ^std)`. -/
theorem expSPTExponent_eq {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    expSPTExponent nAll = expSPTExponent nStd := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
  refine iInf_congr fun (p : ℝ≥0) ↦ ?_
  have hiff : (∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
        (nAll d ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ (p : ℝ)) ↔
      (∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
        (nStd d ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ (p : ℝ)) :=
    ⟨fun ⟨C, hC, hall⟩ ↦ by
      obtain ⟨hC', hstd⟩ := expPT_bound_transfer (q := 0) hc₁ hc₂ hb hC p.2 (fun d ε hd hε hε1 ↦ by
        simpa using hall d ε hd hε hε1)
      exact ⟨2 * (c₁ : ℝ) * C * (1 + Real.log c₂) ^ (p : ℝ), hC', fun d ε hd hε hε1 ↦ by
        simpa using hstd d ε hd hε hε1⟩,
     fun ⟨C, hC, hstd⟩ ↦ ⟨C, hC, fun d ε hd hε hε1 ↦
      le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩⟩
  simp only [hiff]

/-- **Theorem 4.2**: `EXP-QPT` for $\Lambda^{\mathrm{all}}$ is equivalent to `EXP-QPT` for
$\Lambda^{\mathrm{std}}$. -/
theorem thm4_2_expQPT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsExpQPT nAll ↔ IsExpQPT nStd :=
  ⟨fun ⟨C, t, hC, ht, hall⟩ ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
    obtain ⟨hC', ht', hstd⟩ := expQPT_bound_transfer hc₁ hc₂ hb hC ht hall
    exact ⟨2 * (c₁ : ℝ) * C, t * (1 + Real.log (Real.log c₂ + 1)), hC', ht', hstd⟩,
   fun ⟨C, t, hC, ht, hstd⟩ ↦ ⟨C, t, hC, ht, fun d ε hd hε hε1 ↦
    le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩⟩

/-- **Remark 4.3 (Lower bound for `EXP-t^⋆`)**:
`EXP-t^⋆(Λ^all) ≤ EXP-t^⋆(Λ^std)` from `n^⋆(ε, d; Λ^all) ≤ n^⋆(ε, d; Λ^std)`. -/
theorem expQPTExponent_le_of_le {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε) :
    expQPTExponent nAll ≤ expQPTExponent nStd :=
  le_iInf fun (t : ℝ≥0) ↦ le_iInf fun ⟨C, hC, hstd⟩ ↦
    iInf_le_of_le t (iInf_le _ ⟨C, hC, fun d ε hd hε hε1 ↦
      le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩)

/-- **Remark 4.3 (Lower bound for `ALG-t^⋆`)**:
`ALG-t^⋆(Λ^all) ≤ ALG-t^⋆(Λ^std)` from `n^⋆(ε, d; Λ^all) ≤ n^⋆(ε, d; Λ^std)`. -/
theorem algQPTExponent_le_of_le {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε) :
    algQPTExponent nAll ≤ algQPTExponent nStd :=
  le_iInf fun (t : ℝ≥0) ↦ le_iInf fun ⟨C, hC, hstd⟩ ↦
    iInf_le_of_le t (iInf_le _ ⟨C, hC, fun d ε hd hε hε1 ↦
      le_trans (Nat.cast_le.mpr (h_le d ε hd hε hε1)) (hstd d ε hd hε hε1)⟩)

/-- **Remark 4.3 (Upper bound for `EXP-t^⋆`)**:
`EXP-t^⋆(Λ^std) ≤ (1 + ln(ln c₂ + 1)) * EXP-t^⋆(Λ^all)`. -/
theorem remark4_3_expQPTExponent_le {nAll nStd : ℕ → ℝ → ℕ} {c₁ : ℕ} {c₂ : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    expQPTExponent nStd ≤
      ENNReal.ofReal (1 + Real.log (Real.log c₂ + 1)) * expQPTExponent nAll := by
  have hα1 : 1 ≤ 1 + Real.log (Real.log c₂ + 1) := by
    have := Real.log_nonneg (by linarith [Real.log_nonneg hc₂] : 1 ≤ Real.log c₂ + 1); linarith
  exact iInf_scale_le hα1 fun t ⟨C, hC, hall⟩ ↦ by
    obtain ⟨hC', _, hstd⟩ := expQPT_bound_transfer hc₁ hc₂ h_bound hC t.2 hall
    exact ⟨2 * (c₁ : ℝ) * C, hC', hstd⟩

/-- **Remark 4.3 (Upper bound for `ALG-t^⋆`)**:
`ALG-t^⋆(Λ^std) ≤ (1 + ln c₂) * ALG-t^⋆(Λ^all)`. -/
theorem remark4_3_algQPTExponent_le {nAll nStd : ℕ → ℝ → ℕ} {c₁ : ℕ} {c₂ : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    algQPTExponent nStd ≤ ENNReal.ofReal (1 + Real.log c₂) * algQPTExponent nAll := by
  have hα1 : 1 ≤ 1 + Real.log c₂ := by linarith [Real.log_nonneg hc₂]
  exact iInf_scale_le hα1 fun t ⟨C, hC, hall⟩ ↦ by
    obtain ⟨hC', _, hstd⟩ := algQPT_bound_transfer hc₁ hc₂ h_bound hC t.2 hall
    exact ⟨2 * (c₁ : ℝ) * C, hC', hstd⟩

/-- **Remark 4.3 (Full two-sided `EXP-t^⋆` comparison)**:
`EXP-t^⋆(Λ^all) ≤ EXP-t^⋆(Λ^std) ≤ (1 + ln(ln c₂ + 1)) * EXP-t^⋆(Λ^all)`. -/
theorem remark4_3_expQPTExponent {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    {c₁ : ℕ} {c₂ : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    expQPTExponent nAll ≤ expQPTExponent nStd ∧
      expQPTExponent nStd ≤
        ENNReal.ofReal (1 + Real.log (Real.log c₂ + 1)) * expQPTExponent nAll :=
  ⟨expQPTExponent_le_of_le h_le, remark4_3_expQPTExponent_le hc₁ hc₂ h_bound⟩

/-- **Remark 4.3 (Full two-sided `ALG-t^⋆` comparison)**:
`ALG-t^⋆(Λ^all) ≤ ALG-t^⋆(Λ^std) ≤ (1 + ln c₂) * ALG-t^⋆(Λ^all)`. -/
theorem remark4_3_algQPTExponent {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    {c₁ : ℕ} {c₂ : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h_bound : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    algQPTExponent nAll ≤ algQPTExponent nStd ∧
      algQPTExponent nStd ≤ ENNReal.ofReal (1 + Real.log c₂) * algQPTExponent nAll :=
  ⟨algQPTExponent_le_of_le h_le, remark4_3_algQPTExponent_le hc₁ hc₂ h_bound⟩

/-- **Theorem 4.4 (Part 1)**: For fixed `s, t > 0`, `EXP-(s,t)-WT` for $\Lambda^{\mathrm{all}}$
is equivalent to `EXP-(s,t)-WT` for $\Lambda^{\mathrm{std}}$. -/
theorem thm4_4_expSTWT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsExpSTWT nAll s t ↔ IsExpSTWT nStd s t := by
  have hden : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by
    intro d ε hd hε hε1
    have hlog : 0 < 1 + Real.log ε⁻¹ := by linarith [log_inv_nonneg hε hε1]
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
    positivity
  refine ⟨fun hall ↦ ?_, stwt_reverse_of_le h_le hden⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := h_bound
  have hbase : 1 ≤ 1 + Real.log c₂ := by linarith [Real.log_nonneg hc₂]
  have hK : 1 ≤ (1 + Real.log c₂) ^ s := Real.one_le_rpow hbase (le_of_lt hs)
  refine stwt_forward_transfer hc₁ hc₂ hK hb hden (fun d ε hd hε hε1 ↦ ?_) (fun δ hδ ↦ ?_) hall
  · obtain ⟨hε', hε'1⟩ := div_pos_and_lt_one hε hε1 hc₂
    have hlog_nonneg : 0 ≤ 1 + Real.log ((ε / c₂)⁻¹) := by linarith [log_inv_nonneg hε' hε'1]
    have h1 : (1 + Real.log ((ε / c₂)⁻¹)) ^ s ≤
        (1 + Real.log c₂) ^ s * (1 + Real.log ε⁻¹) ^ s :=
      calc (1 + Real.log ((ε / c₂)⁻¹)) ^ s
          ≤ ((1 + Real.log c₂) * (1 + Real.log ε⁻¹)) ^ s :=
            Real.rpow_le_rpow hlog_nonneg (one_add_log_inv_div_le hε hε1 hc₂) (le_of_lt hs)
        _ = (1 + Real.log c₂) ^ s * (1 + Real.log ε⁻¹) ^ s :=
            Real.mul_rpow (by linarith) (by linarith [log_inv_nonneg hε hε1])
    have hd_nonneg : 0 ≤ (d : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg d) t
    calc (1 + Real.log ((ε / c₂)⁻¹)) ^ s + (d : ℝ) ^ t
        ≤ (1 + Real.log c₂) ^ s * (1 + Real.log ε⁻¹) ^ s +
            (1 + Real.log c₂) ^ s * (d : ℝ) ^ t := by
          gcongr; exact le_mul_of_one_le_left hd_nonneg hK
      _ = (1 + Real.log c₂) ^ s * ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) := by ring
  · let L := Real.log (2 * (c₁ : ℝ))
    let B := max 1 (max ((2 * L / δ) ^ s⁻¹) ((2 * L / δ) ^ t⁻¹))
    refine ⟨2 * max (Real.exp B) B, fun d ε hd hε hε1 hlarge ↦ ?_⟩
    have hL0 : 0 ≤ L := by
      have : (1 : ℝ) ≤ (c₁ : ℝ) := Nat.one_le_cast.mpr hc₁; exact Real.log_nonneg (by linarith)
    have hD : 0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := hden d ε hd hε hε1
    have h2L_le : 2 * L / δ ≤ (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by
      by_cases hcase : Real.exp B ≤ ε⁻¹
      · have hBlog : B ≤ Real.log ε⁻¹ := by
          have := Real.log_le_log (Real.exp_pos B) hcase; rwa [Real.log_exp] at this
        have hBs : (2 * L / δ) ^ s⁻¹ ≤ 1 + Real.log ε⁻¹ := by
          have := le_trans (le_max_left _ _) (le_max_right _ _ : _ ≤ B); linarith
        have hpow : ((2 * L / δ) ^ s⁻¹) ^ s ≤ (1 + Real.log ε⁻¹) ^ s :=
          Real.rpow_le_rpow (by positivity) hBs (le_of_lt hs)
        rw [Real.rpow_inv_rpow (by positivity) (ne_of_gt hs)] at hpow
        linarith [Real.rpow_nonneg (Nat.cast_nonneg d) t]
      · push Not at hcase
        have hexp_le : Real.exp B ≤ max (Real.exp B) B := le_max_left _ _
        have hB_le : B ≤ max (Real.exp B) B := le_max_right _ _
        have hBt : (2 * L / δ) ^ t⁻¹ ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
        have hpow : ((2 * L / δ) ^ t⁻¹) ^ t ≤ (d : ℝ) ^ t :=
          Real.rpow_le_rpow (by positivity) (le_trans hBt (by linarith)) (le_of_lt ht)
        rw [Real.rpow_inv_rpow (by positivity) (ne_of_gt ht)] at hpow
        linarith [Real.rpow_nonneg (by linarith [log_inv_nonneg hε hε1] : 0 ≤ 1 + Real.log ε⁻¹) s]
    rw [div_le_iff₀ hδ] at h2L_le
    rw [div_le_iff₀ hD]
    linarith [show 2 * L = δ * (2 * L / δ) by field_simp]

/-- **Theorem 4.4 (Part 2)**: `EXP-WT` for $\Lambda^{\mathrm{all}}$ is equivalent to `EXP-WT`
for $\Lambda^{\mathrm{std}}$. -/
theorem expWT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsExpWT nAll ↔ IsExpWT nStd :=
  thm4_4_expSTWT_iff h_le h_bound zero_lt_one zero_lt_one

/-- **Theorem 4.5**: `EXP-UWT` for $\Lambda^{\mathrm{all}}$ is equivalent to `EXP-UWT`
for $\Lambda^{\mathrm{std}}$. -/
theorem thm4_5_expUWT_iff {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    IsExpUWT nAll ↔ IsExpUWT nStd :=
  ⟨fun hall α β hα hβ ↦ (thm4_4_expSTWT_iff h_le h_bound hα hβ).mp (hall α β hα hβ),
   fun hstd α β hα hβ ↦ (thm4_4_expSTWT_iff h_le h_bound hα hβ).mpr (hstd α β hα hβ)⟩

end ExponentialTractability

/-! ### 5. Theorem 2.4: Combined Tractability Equivalences -/

section Theorem24

/-- **Theorem 2.4**: For the approximation problem $\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}$
in the worst case setting for the absolute or normalized error criterion, all twelve algebraic
and exponential tractability notions (`SPT`, `PT`, `QPT`, `WT`, `(s,t)-WT`, `UWT`) are equivalent
between $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$, and the `SPT` exponents coincide:
`ALG-p^⋆(Λ^all) = ALG-p^⋆(Λ^std)` and `EXP-p^⋆(Λ^all) = EXP-p^⋆(Λ^std)`. -/
theorem thm2_4_tractability_equivalences {nAll nStd : ℕ → ℝ → ℕ}
    (h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε)
    (h_bound : ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁ * nAll d (ε / c₂)) :
    (IsAlgSPT nAll ↔ IsAlgSPT nStd) ∧
    (IsAlgPT nAll ↔ IsAlgPT nStd) ∧
    (IsAlgQPT nAll ↔ IsAlgQPT nStd) ∧
    (IsAlgWT nAll ↔ IsAlgWT nStd) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsAlgSTWT nAll s t ↔ IsAlgSTWT nStd s t)) ∧
    (IsAlgUWT nAll ↔ IsAlgUWT nStd) ∧
    (IsExpSPT nAll ↔ IsExpSPT nStd) ∧
    (IsExpPT nAll ↔ IsExpPT nStd) ∧
    (IsExpQPT nAll ↔ IsExpQPT nStd) ∧
    (IsExpWT nAll ↔ IsExpWT nStd) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsExpSTWT nAll s t ↔ IsExpSTWT nStd s t)) ∧
    (IsExpUWT nAll ↔ IsExpUWT nStd) ∧
    algSPTExponent nAll = algSPTExponent nStd ∧
    expSPTExponent nAll = expSPTExponent nStd :=
  ⟨thm4_1_algSPT_iff h_le h_bound,
   thm4_1_algPT_iff h_le h_bound,
   algQPT_iff h_le h_bound,
   algWT_iff h_le h_bound,
   fun _ _ hs ht ↦ algSTWT_iff h_le h_bound hs ht,
   algUWT_iff h_le h_bound,
   expSPT_iff h_le h_bound,
   expPT_iff h_le h_bound,
   thm4_2_expQPT_iff h_le h_bound,
   expWT_iff h_le h_bound,
   fun _ _ hs ht ↦ thm4_4_expSTWT_iff h_le h_bound hs ht,
   thm4_5_expUWT_iff h_le h_bound,
   thm4_1_algSPTExponent_eq h_le h_bound,
   expSPTExponent_eq h_le h_bound⟩

end Theorem24

end Papers.arxiv_2304_14748
