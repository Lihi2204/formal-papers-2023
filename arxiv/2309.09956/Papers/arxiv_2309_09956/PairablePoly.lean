module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09956.Pairability
public import Papers.arxiv_2309_09956.RandomGraphLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Existence of Small `k`-Pairable Graph States (Proposition 3)

Formalizes Proposition 3 (`prop:pairability`, `main.tex:423-457`) of Nathan Claudet, Mehdi Mhalla,
and Simon Perdrix, *Small $k$-pairable states* (`arXiv:2309.09956`): for every constant
`c > 125 * exp 2 / 4`, for all sufficiently large `k`, there exists a `k`-pairable (indeed CLOCC
`k`-pairable) graph state on `⌊c * k ^ 3 * (log k) ^ 3⌋₊` qubits.

## Main results

* `Papers.arxiv_2309_09956.exists_kPairableCLOCC_graphState_poly`: CLOCC strengthening of
  Proposition 3 (`prop:pairability`, `main.tex:423-457`).
* `Papers.arxiv_2309_09956.exists_kPairable_graphState_poly`: Proposition 3
  (`prop:pairability`, `main.tex:423-457`).
-/

public section

namespace Papers.arxiv_2309_09956

open MeasureTheory ProbabilityTheory SimpleGraph Finset

section ElementaryLogBounds

/-- For any `A > 0` and `x > 0`, `log x ≤ log A + x / A - 1`. -/
private theorem log_le_log_add_div_sub_one {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    Real.log x ≤ Real.log A + x / A - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hA)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hA)] at h
  linarith

private theorem log_ge_one_of_four_le {k : ℕ} (hk : 4 ≤ k) : (1 : ℝ) ≤ Real.log (k : ℝ) := by
  have h4 : Real.exp 1 ≤ (k : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) h4

/-- Chernoff bound `(1)` from `main.tex:448-452`. -/
private theorem prop4_bound1 {c c₁ : ℝ} {n k t : ℕ} {μ : ℝ}
    (hc₁_gt5 : 5 < c₁) (hk4 : 4 ≤ k)
    (hlog_ge1 : 1 ≤ Real.log (k : ℝ))
    (hM1 : 2 * (2 * |Real.log c| + 6 * |Real.log (12 / (c₁ - 5))| + 12) / (c₁ - 5) ≤
      Real.log (k : ℝ))
    (hn_pos : (0 : ℝ) < (n : ℝ)) (ht_gt : c₁ * (k : ℝ) * Real.log (k : ℝ) - 1 < (t : ℝ))
    (hμ_pos : 0 < μ) (hμ_le_2k : μ ≤ 2 * (k : ℝ)) (ht_gt_3k : 3 * (k : ℝ) < (t : ℝ))
    (hlog_pow : Real.log (((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k) ≤
      5 * (k : ℝ) * Real.log (k : ℝ) + 6 * (k : ℝ) * Real.log (Real.log (k : ℝ)) +
        (2 * |Real.log c| + 1) * (k : ℝ)) :
    ((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k *
      Real.exp (-(((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ))) <
      Real.exp 1 / 2 := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  set δ₁ : ℝ := c₁ - 5
  have hδ₁ : 0 < δ₁ := by linarith
  set A₁ : ℝ := 12 / δ₁
  have hA₁ : 0 < A₁ := by positivity
  set C₁ : ℝ := 2 * |Real.log c| + 6 * |Real.log A₁| + 12
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
    Real.log_div (ne_of_gt (Real.exp_pos 1)) (by norm_num), Real.log_exp]
  have hfrac_lb : (t : ℝ) - 7 * (k : ℝ) - 1 ≤
      ((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ) := by
    have hden_pos : 0 < (t : ℝ) + 1 - (k : ℝ) + μ := by linarith
    have hnum_le : (t : ℝ) - 3 * (k : ℝ) ≤ (t : ℝ) + 1 - (k : ℝ) - μ := by linarith
    have hden_le : (t : ℝ) + 1 - (k : ℝ) + μ ≤ (t : ℝ) + (k : ℝ) + 1 := by linarith
    have hsq : ((t : ℝ) - 3 * (k : ℝ)) ^ 2 ≤ ((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hnum_le 2
    have hstep1 : ((t : ℝ) - 3 * (k : ℝ)) ^ 2 / ((t : ℝ) + (k : ℝ) + 1) ≤
        ((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ) := by
      calc ((t : ℝ) - 3 * (k : ℝ)) ^ 2 / ((t : ℝ) + (k : ℝ) + 1)
          ≤ ((t : ℝ) - 3 * (k : ℝ)) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
        _ ≤ ((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ) :=
            div_le_div_of_nonneg_right hsq (le_of_lt hden_pos)
    have hstep2 : (t : ℝ) - 7 * (k : ℝ) - 1 ≤
        ((t : ℝ) - 3 * (k : ℝ)) ^ 2 / ((t : ℝ) + (k : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hid : ((t : ℝ) - 3 * (k : ℝ)) ^ 2 -
          ((t : ℝ) - 7 * (k : ℝ) - 1) * ((t : ℝ) + (k : ℝ) + 1) =
          16 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1 := by ring
      have hpos : 0 ≤ 16 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1 := by positivity
      linarith
    linarith
  have hloglog1 : Real.log (Real.log (k : ℝ)) ≤
      Real.log A₁ + (δ₁ / 12) * Real.log (k : ℝ) - 1 := by
    have h := log_le_log_add_div_sub_one hA₁ hlog_pos
    have hdiv : Real.log (k : ℝ) / A₁ = (δ₁ / 12) * Real.log (k : ℝ) := by
      dsimp only [A₁]; field_simp
    linarith
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2lt
      _ = 1 := Real.log_exp 1
  have hC1_le : C₁ ≤ (δ₁ / 2) * Real.log (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ δ₁ / 2)
    have hsimp : (δ₁ / 2) * (2 * C₁ / δ₁) = C₁ := by field_simp
    linarith
  have hlA1 : Real.log A₁ ≤ |Real.log A₁| := le_abs_self _
  have h1 : 6 * (k : ℝ) * Real.log (Real.log (k : ℝ)) ≤
      (δ₁ / 2) * (k : ℝ) * Real.log (k : ℝ) + (6 * |Real.log A₁| - 6) * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (show Real.log (Real.log (k : ℝ)) ≤
      |Real.log A₁| + (δ₁ / 12) * Real.log (k : ℝ) - 1 by linarith)
      (by positivity : (0 : ℝ) ≤ 6 * (k : ℝ))
    linarith
  have h2 : (6 * |Real.log A₁| - 6) * (k : ℝ) + (2 * |Real.log c| + 1) * (k : ℝ) +
      7 * (k : ℝ) + 2 + Real.log 2 < C₁ * (k : ℝ) := by
    have hC1_eq : C₁ * (k : ℝ) = (2 * |Real.log c| + 6 * |Real.log A₁| + 12) * (k : ℝ) := rfl
    linarith
  have h3 : C₁ * (k : ℝ) ≤ (δ₁ / 2) * (k : ℝ) * Real.log (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hC1_le (le_of_lt hk_pos)
    linarith
  have hδ1_eq : c₁ * (k : ℝ) * Real.log (k : ℝ) =
      5 * (k : ℝ) * Real.log (k : ℝ) + δ₁ * (k : ℝ) * Real.log (k : ℝ) := by
    dsimp only [δ₁]; ring
  linarith

/-- Lemma 2 exponent bound `(2)` from `main.tex:448, 454`. -/
private theorem prop4_bound2 {c c₁ c₂ : ℝ} {n k t : ℕ}
    (hc₁_pos : 0 < c₁) (hc₂_gt5 : 5 < c₂)
    (h5_lt_α : 5 < 4 * Real.exp (-2) * c / c₂ ^ 2)
    (hk4 : 4 ≤ k) (ht1 : 1 ≤ t) (h2kt_lt_n : 2 * k + t < n)
    (hlog_ge1 : 1 ≤ Real.log (k : ℝ))
    (hM2 : 4 * (2 * |Real.log c| + 6 * |Real.log (12 / (4 * Real.exp (-2) * c / c₂ ^ 2 - 5))| +
      |Real.log c₁| + 14) / (4 * Real.exp (-2) * c / c₂ ^ 2 - 5) ≤ Real.log (k : ℝ))
    (hk8 : 8 / (4 * Real.exp (-2) * c / c₂ ^ 2 - 5) ≤ (k : ℝ))
    (hn_pos : (0 : ℝ) < (n : ℝ))
    (hn_gt : c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 - 1 < (n : ℝ))
    (ht_le : (t : ℝ) ≤ c₁ * (k : ℝ) * Real.log (k : ℝ))
    (h2kt_le : 2 * (k : ℝ) + (t : ℝ) ≤ c₂ * (k : ℝ) * Real.log (k : ℝ))
    (hlog_pow : Real.log (((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k) ≤
      5 * (k : ℝ) * Real.log (k : ℝ) + 6 * (k : ℝ) * Real.log (Real.log (k : ℝ)) +
        (2 * |Real.log c| + 1) * (k : ℝ)) :
    ((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k *
      ((t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
        (4 * Real.exp (-2) / (2 * (k : ℝ) + (t : ℝ)) ^ 2)))) <
      Real.exp 1 / 2 := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc₂_pos : 0 < c₂ := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  set δ₂ : ℝ := 4 * Real.exp (-2) * c / c₂ ^ 2 - 5
  have hδ₂ : 0 < δ₂ := by linarith
  set A₂ : ℝ := 12 / δ₂
  have hA₂ : 0 < A₂ := by positivity
  set C₂ : ℝ := 2 * |Real.log c| + 6 * |Real.log A₂| + |Real.log c₁| + 14
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (ne_of_gt ht_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
    Real.log_div (ne_of_gt (Real.exp_pos 1)) (by norm_num), Real.log_exp]
  have hlogt_le : Real.log (t : ℝ) ≤ |Real.log c₁| + 2 * Real.log (k : ℝ) := by
    have h1 : Real.log (t : ℝ) ≤ Real.log (c₁ * (k : ℝ) * Real.log (k : ℝ)) :=
      Real.log_le_log ht_pos ht_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (ne_of_gt hc₁_pos) (ne_of_gt hk_pos)] at h1
    have hll : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
      have := Real.log_le_sub_one_of_pos hlog_pos
      linarith
    have hlc1 : Real.log c₁ ≤ |Real.log c₁| := le_abs_self _
    linarith
  have hmt_eq : ((n - 2 * k : ℕ) : ℝ) - (t : ℝ) = (n : ℝ) - (2 * (k : ℝ) + (t : ℝ)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hmt_ge : c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 - c₂ * (k : ℝ) * Real.log (k : ℝ) - 1 <
      ((n - 2 * k : ℕ) : ℝ) - (t : ℝ) := by
    rw [hmt_eq]; linarith
  have hmt_nonneg : 0 ≤ ((n - 2 * k : ℕ) : ℝ) - (t : ℝ) := by
    rw [hmt_eq]
    have : ((2 * k + t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt h2kt_lt_n
    push_cast at this; linarith
  have hden_le : (2 * (k : ℝ) + (t : ℝ)) ^ 2 ≤
      c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2 := by
    have h1 : (2 * (k : ℝ) + (t : ℝ)) ^ 2 ≤ (c₂ * (k : ℝ) * Real.log (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2kt_le 2
    linarith [show (c₂ * (k : ℝ) * Real.log (k : ℝ)) ^ 2 =
      c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2 by ring]
  have hmain_lb : (5 + δ₂) * (k : ℝ) * Real.log (k : ℝ) - 8 <
      (((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
        (4 * Real.exp (-2) / (2 * (k : ℝ) + (t : ℝ)) ^ 2) := by
    have hstep1 : (((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
          (4 * Real.exp (-2) / (c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2)) ≤
        (((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
          (4 * Real.exp (-2) / (2 * (k : ℝ) + (t : ℝ)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hmt_nonneg
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hstep2 : (c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 -
          c₂ * (k : ℝ) * Real.log (k : ℝ) - 1) *
          (4 * Real.exp (-2) / (c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2)) <
        (((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
          (4 * Real.exp (-2) / (c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2)) :=
      mul_lt_mul_of_pos_right hmt_ge (by positivity)
    have hexpand : (c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 -
          c₂ * (k : ℝ) * Real.log (k : ℝ) - 1) *
          (4 * Real.exp (-2) / (c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2)) =
        (5 + δ₂) * (k : ℝ) * Real.log (k : ℝ) -
          4 * Real.exp (-2) / (c₂ * (k : ℝ) * Real.log (k : ℝ)) -
          4 * Real.exp (-2) / (c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2) := by
      have hcoef : 4 * Real.exp (-2) * c / c₂ ^ 2 = 5 + δ₂ := by linarith
      have hne1 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hne2 : Real.log (k : ℝ) ≠ 0 := ne_of_gt hlog_pos
      have hne3 : c₂ ≠ 0 := ne_of_gt hc₂_pos
      rw [← hcoef]
      field_simp
    have he1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hge1 : 1 ≤ c₂ * (k : ℝ) * Real.log (k : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) hlog_ge1
    have hrem1 : 4 * Real.exp (-2) / (c₂ * (k : ℝ) * Real.log (k : ℝ)) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hrem2 : 4 * Real.exp (-2) / (c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hge2 : 1 ≤ (c₂ * (k : ℝ) * Real.log (k : ℝ)) ^ 2 := one_le_pow₀ hge1
      linarith [show (c₂ * (k : ℝ) * Real.log (k : ℝ)) ^ 2 =
        c₂ ^ 2 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2 by ring]
    linarith
  have hloglog2 : Real.log (Real.log (k : ℝ)) ≤
      Real.log A₂ + (δ₂ / 12) * Real.log (k : ℝ) - 1 := by
    have h := log_le_log_add_div_sub_one hA₂ hlog_pos
    have hdiv : Real.log (k : ℝ) / A₂ = (δ₂ / 12) * Real.log (k : ℝ) := by
      dsimp only [A₂]; field_simp
    linarith
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2lt
      _ = 1 := Real.log_exp 1
  have hC2_le : C₂ ≤ (δ₂ / 4) * Real.log (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hM2 (by positivity : (0 : ℝ) ≤ δ₂ / 4)
    have hsimp : (δ₂ / 4) * (4 * C₂ / δ₂) = C₂ := by field_simp
    linarith
  have h2log_le : 2 * Real.log (k : ℝ) ≤ (δ₂ / 4) * (k : ℝ) * Real.log (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk8 (by positivity : (0 : ℝ) ≤ δ₂ / 4)
    have hsimp : (δ₂ / 4) * (8 / δ₂) = 2 := by field_simp; norm_num
    have hmul2 := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ (δ₂ / 4) * (k : ℝ))
      (le_of_lt hlog_pos)
    linarith
  have hlA2 : Real.log A₂ ≤ |Real.log A₂| := le_abs_self _
  have h1 : 6 * (k : ℝ) * Real.log (Real.log (k : ℝ)) ≤
      (δ₂ / 2) * (k : ℝ) * Real.log (k : ℝ) + 6 * |Real.log A₂| * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (show Real.log (Real.log (k : ℝ)) ≤
      |Real.log A₂| + (δ₂ / 12) * Real.log (k : ℝ) by linarith)
      (by positivity : (0 : ℝ) ≤ 6 * (k : ℝ))
    linarith
  have h2 : (2 * |Real.log c| + 1) * (k : ℝ) + 6 * |Real.log A₂| * (k : ℝ) +
      |Real.log c₁| + 8 + Real.log 2 < C₂ * (k : ℝ) := by
    have hC2_eq : C₂ * (k : ℝ) =
        (2 * |Real.log c| + 6 * |Real.log A₂| + |Real.log c₁| + 14) * (k : ℝ) := rfl
    have hlc1_k : |Real.log c₁| ≤ |Real.log c₁| * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (k : ℝ))
        (abs_nonneg (Real.log c₁))
      linarith
    linarith
  have h3 : C₂ * (k : ℝ) ≤ (δ₂ / 4) * (k : ℝ) * Real.log (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hC2_le (le_of_lt hk_pos)
    linarith
  linarith

/-- Analytic threshold lemma for Proposition 3 (`main.tex:448-455`). -/
private theorem exists_k0_prop4 {c : ℝ} (hc : 125 * Real.exp 2 / 4 < c) :
    ∃ c₁ : ℝ, 5 < c₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let n := Nat.floor (c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3)
      let t := Nat.floor (c₁ * (k : ℝ) * Real.log (k : ℝ))
      let p : ℝ := 2 / (2 * (k : ℝ) + (t : ℝ))
      let μ : ℝ := 2 * (k : ℝ) * ((k : ℝ) - 1) * p
      4 ≤ k ∧ 1 ≤ t ∧ 2 * k + t < n ∧
        0 < μ ∧ μ < (t : ℝ) + 1 - (k : ℝ) ∧
        ((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k *
          Real.exp (-(((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ))) <
          Real.exp 1 / 2 ∧
        ((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k *
          ((t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
            (4 * Real.exp (-2) / (2 * (k : ℝ) + (t : ℝ)) ^ 2)))) <
          Real.exp 1 / 2 := by
  have hexp_mul : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  have h25 : (25 : ℝ) < 4 * c / (5 * Real.exp 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  set R : ℝ := Real.sqrt (4 * c / (5 * Real.exp 2))
  have hR5 : 5 < R := by
    have hsq25 : (5 : ℝ) = Real.sqrt 25 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq25]
    exact Real.sqrt_lt_sqrt (by norm_num) h25
  set c₁ : ℝ := (10 + R) / 3
  set c₂ : ℝ := (5 + 2 * R) / 3
  have hc₁_gt5 : 5 < c₁ := by dsimp only [c₁]; linarith
  have hc₁_lt_c₂ : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith
  have hc₂_lt_R : c₂ < R := by dsimp only [c₂]; linarith
  have h5_lt_α : 5 < 4 * Real.exp (-2) * c / c₂ ^ 2 := by
    have hRsq : R ^ 2 = 4 * c / (5 * Real.exp 2) := Real.sq_sqrt (by linarith)
    have hc₂sq : c₂ ^ 2 < 4 * c / (5 * Real.exp 2) := by
      rw [← hRsq]; nlinarith
    have hc₂_pos : 0 < c₂ := by linarith
    rw [lt_div_iff₀ (by positivity)]
    have h3 : 5 * Real.exp 2 * c₂ ^ 2 < 4 * c := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 5 * Real.exp 2)).mp hc₂sq
      linarith
    have h4 := mul_lt_mul_of_pos_left h3 (Real.exp_pos (-2))
    have h5 : Real.exp (-2) * (5 * Real.exp 2 * c₂ ^ 2) = 5 * c₂ ^ 2 := by
      calc Real.exp (-2) * (5 * Real.exp 2 * c₂ ^ 2)
          = 5 * (Real.exp (-2) * Real.exp 2) * c₂ ^ 2 := by ring
        _ = 5 * c₂ ^ 2 := by rw [hexp_mul, mul_one]
    linarith
  have hc_pos : 0 < c := by
    have : 0 < 125 * Real.exp 2 / 4 := by positivity
    linarith
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_gt5 : 5 < c₂ := by linarith
  set δ₁ : ℝ := c₁ - 5
  set δ₂ : ℝ := 4 * Real.exp (-2) * c / c₂ ^ 2 - 5
  set C₁ : ℝ := 2 * |Real.log c| + 6 * |Real.log (12 / δ₁)| + 12
  set C₂ : ℝ := 2 * |Real.log c| + 6 * |Real.log (12 / δ₂)| + |Real.log c₁| + 14
  set M_log : ℝ :=
    max (max (2 * C₁ / δ₁ + 2) (4 * C₂ / δ₂ + 2)) (max (2 / (c₂ - c₁) + 1) (c₂ / c + 2))
  set K_lin : ℝ := max (8 / δ₂ + 4) (c₂ / c + 4)
  refine ⟨c₁, hc₁_gt5, max (Nat.ceil (Real.exp M_log)) (Nat.ceil K_lin) + 4, fun k hk => ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (k : ℝ) := log_ge_one_of_four_le hk4
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlog_geM : M_log ≤ Real.log (k : ℝ) := by
    have hk_exp : Real.exp M_log ≤ (k : ℝ) := by
      have h1 : Nat.ceil (Real.exp M_log) ≤ k := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc M_log = Real.log (Real.exp M_log) := (Real.log_exp _).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos _) hk_exp
  have hk_geK : K_lin ≤ (k : ℝ) := by
    have h1 : Nat.ceil K_lin ≤ k := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set n : ℕ := Nat.floor (c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3)
  set t : ℕ := Nat.floor (c₁ * (k : ℝ) * Real.log (k : ℝ))
  set p : ℝ := 2 / (2 * (k : ℝ) + (t : ℝ))
  set μ : ℝ := 2 * (k : ℝ) * ((k : ℝ) - 1) * p
  have hn_le : (n : ℝ) ≤ c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 :=
    Nat.floor_le (by positivity)
  have hn_gt : c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 - 1 < (n : ℝ) :=
    Nat.sub_one_lt_floor _
  have ht_le : (t : ℝ) ≤ c₁ * (k : ℝ) * Real.log (k : ℝ) :=
    Nat.floor_le (by positivity)
  have ht_gt : c₁ * (k : ℝ) * Real.log (k : ℝ) - 1 < (t : ℝ) :=
    Nat.sub_one_lt_floor _
  have h5k_le : 5 * (k : ℝ) ≤ c₁ * (k : ℝ) * Real.log (k : ℝ) := by
    calc 5 * (k : ℝ) = 5 * (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ c₁ * (k : ℝ) * Real.log (k : ℝ) := by
        have h1 : 5 * (k : ℝ) ≤ c₁ * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (le_of_lt hc₁_gt5) (le_of_lt hk_pos)
        exact mul_le_mul h1 hlog_ge1 zero_le_one (by positivity)
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have h2kt_le : 2 * (k : ℝ) + (t : ℝ) ≤ c₂ * (k : ℝ) * Real.log (k : ℝ) := by
    have hlog_c : 2 / (c₂ - c₁) ≤ Real.log (k : ℝ) := by
      have : 2 / (c₂ - c₁) + 1 ≤ M_log := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have h2le : 2 ≤ (c₂ - c₁) * Real.log (k : ℝ) := by
      rwa [div_le_iff₀ (by linarith : 0 < c₂ - c₁), mul_comm] at hlog_c
    have hmul := mul_le_mul_of_nonneg_right h2le (le_of_lt hk_pos)
    linarith [show (c₂ - c₁) * Real.log (k : ℝ) * (k : ℝ) =
      c₂ * (k : ℝ) * Real.log (k : ℝ) - c₁ * (k : ℝ) * Real.log (k : ℝ) by ring]
  have h2kt_lt_n : 2 * k + t < n := by
    have hkc : c₂ / c ≤ (k : ℝ) := by
      have : c₂ / c + 4 ≤ K_lin := le_max_right _ _
      linarith
    have hc2_le : c₂ ≤ c * (k : ℝ) := by
      rwa [div_le_iff₀ hc_pos, mul_comm] at hkc
    have hltR : ((2 * k + t : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      have h1 : c₂ * (k : ℝ) * Real.log (k : ℝ) ≤ c * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hc2_le (le_of_lt (mul_pos hk_pos hlog_pos))
        linarith [show c₂ * ((k : ℝ) * Real.log (k : ℝ)) = c₂ * (k : ℝ) * Real.log (k : ℝ) by ring,
          show c * (k : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) =
            c * (k : ℝ) ^ 2 * Real.log (k : ℝ) by ring]
      have h2 : c * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤
          c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 / 4 := by
        have hpow : (1 : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := one_le_pow₀ hlog_ge1
        have hbase : 0 ≤ c * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by positivity
        have hmul1 : (1 : ℝ) ≤ ((k : ℝ) / 4) * (Real.log (k : ℝ)) ^ 2 := by
          have : (1 : ℝ) ≤ (k : ℝ) / 4 := by linarith
          exact one_le_mul_of_one_le_of_one_le this hpow
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 hbase
        have hprod_eq : c * (k : ℝ) ^ 2 * Real.log (k : ℝ) *
            (((k : ℝ) / 4) * (Real.log (k : ℝ)) ^ 2) =
            c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 / 4 := by ring
        linarith
      have h3 : (1 : ℝ) < c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 / 4 := by
        have hpow3 : (1 : ℝ) ≤ (Real.log (k : ℝ)) ^ 3 := one_le_pow₀ hlog_ge1
        have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        have hc100 : 100 < c := by
          have he2 : (7 : ℝ) < Real.exp 2 := by
            have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith
          linarith
        have hprod1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3 :=
          one_le_mul_of_one_le_of_one_le hk3 hpow3
        have hmul := mul_le_mul_of_nonneg_left hprod1 (le_of_lt hc_pos)
        linarith
      linarith
    exact_mod_cast hltR
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  have hμ_le_2k : μ ≤ 2 * (k : ℝ) := by
    dsimp only [μ, p]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hmul : 2 * (k : ℝ) * ((k : ℝ) - 1) * 2 ≤ 2 * (k : ℝ) * (2 * (k : ℝ)) := by
      have : 2 * ((k : ℝ) - 1) ≤ 2 * (k : ℝ) := by linarith
      have h1 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      linarith
    have hkt : 0 ≤ 2 * (k : ℝ) * (t : ℝ) := by positivity
    linarith
  have ht_gt_3k : 3 * (k : ℝ) < (t : ℝ) := by linarith
  have hμ_lt : μ < (t : ℝ) + 1 - (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hlogn_le : Real.log (n : ℝ) ≤
      Real.log c + 3 * Real.log (k : ℝ) + 3 * Real.log (Real.log (k : ℝ)) := by
    calc Real.log (n : ℝ)
        ≤ Real.log (c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3) := Real.log_le_log hn_pos hn_le
      _ = Real.log (c * (k : ℝ) ^ 3) + Real.log ((Real.log (k : ℝ)) ^ 3) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log c + Real.log ((k : ℝ) ^ 3) + Real.log ((Real.log (k : ℝ)) ^ 3) := by
          rw [Real.log_mul (ne_of_gt hc_pos) (by positivity)]
      _ = Real.log c + 3 * Real.log (k : ℝ) + 3 * Real.log (Real.log (k : ℝ)) := by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog_pow : Real.log (((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k) ≤
      5 * (k : ℝ) * Real.log (k : ℝ) + 6 * (k : ℝ) * Real.log (Real.log (k : ℝ)) +
        (2 * |Real.log c| + 1) * (k : ℝ) := by
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_pow, Real.log_exp,
      Real.log_mul (by norm_num) (ne_of_gt hk_pos)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlc : Real.log c ≤ |Real.log c| := le_abs_self _
    push_cast
    have hinner : 2 * Real.log (n : ℝ) + 1 - (Real.log 2 + Real.log (k : ℝ)) ≤
        5 * Real.log (k : ℝ) + 6 * Real.log (Real.log (k : ℝ)) + (2 * |Real.log c| + 1) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (le_of_lt hk_pos)
    linarith
  have hM1 : 2 * C₁ / δ₁ ≤ Real.log (k : ℝ) := by
    have : 2 * C₁ / δ₁ + 2 ≤ M_log := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hM2 : 4 * C₂ / δ₂ ≤ Real.log (k : ℝ) := by
    have : 4 * C₂ / δ₂ + 2 ≤ M_log := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hk8 : 8 / δ₂ ≤ (k : ℝ) := by
    have : 8 / δ₂ + 4 ≤ K_lin := le_max_left _ _
    linarith
  exact ⟨hk4, ht1, h2kt_lt_n, hμ_pos, hμ_lt,
    prop4_bound1 hc₁_gt5 hk4 hlog_ge1 hM1 hn_pos ht_gt hμ_pos hμ_le_2k ht_gt_3k hlog_pow,
    prop4_bound2 hc₁_pos hc₂_gt5 h5_lt_α hk4 ht1 h2kt_lt_n hlog_ge1 hM2 hk8 hn_pos hn_gt ht_le
      h2kt_le hlog_pow⟩

end ElementaryLogBounds

section Proposition4

/-- Counting bound on `k`-matchings on `Fin n`: `d * k! * 2^k ≤ n^(2k)` (`main.tex:446`). -/
private theorem card_isMatchingGraph_mul_le (n k : ℕ)
    [DecidablePred fun π : SimpleGraph (Fin n) => IsMatchingGraph π k] :
    (Finset.univ.filter fun π : SimpleGraph (Fin n) => IsMatchingGraph π k).card *
      k.factorial * 2 ^ k ≤ n ^ (2 * k) := by
  classical
  let Idx := Finset.univ.filter fun π : SimpleGraph (Fin n) => IsMatchingGraph π k
  -- For each `π ∈ Idx`, fix an enumeration of its `k` edges and an ordered pair for each edge.
  have henum : ∀ π : Idx, Nonempty (Fin k ≃ π.1.edgeSet) := fun ⟨π, hπ⟩ => by
    have hmatch : IsMatchingGraph π k := (Finset.mem_filter.mp hπ).2
    have hcard : Fintype.card π.edgeSet = k := by
      rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', hmatch.edgeSet_ncard]
    exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])⟩
  let enum (π : Idx) : Fin k ≃ π.1.edgeSet := (henum π).some
  have hpair : ∀ e : { e : Sym2 (Fin n) // ¬ e.IsDiag },
      ∃ p : Fin n × Fin n, s(p.1, p.2) = e.1 ∧ p.1 ≠ p.2 := fun ⟨e, hnd⟩ => by
    induction e using Sym2.ind with
    | _ a b => exact ⟨(a, b), rfl, Sym2.mk_isDiag_iff.not.mp hnd⟩
  let ordPair (π : Idx) (j : Fin k) : Fin n × Fin n :=
    (hpair ⟨(enum π j).1, π.1.not_isDiag_of_mem_edgeSet (enum π j).2⟩).choose
  have hordPair_spec : ∀ (π : Idx) (j : Fin k),
      s((ordPair π j).1, (ordPair π j).2) = (enum π j).1 ∧
      (ordPair π j).1 ≠ (ordPair π j).2 := fun π j =>
    (hpair ⟨(enum π j).1, π.1.not_isDiag_of_mem_edgeSet (enum π j).2⟩).choose_spec
  let f : Idx × Equiv.Perm (Fin k) × (Fin k → Bool) → (Fin k → Fin n × Fin n) :=
    fun ⟨π, σ, orient⟩ i =>
      let p := ordPair π (σ i)
      if orient i then (p.2, p.1) else p
  have hf_inj : Function.Injective f := by
    rintro ⟨π₁, σ₁, o₁⟩ ⟨π₂, σ₂, o₂⟩ hEq
    have hsym : ∀ i : Fin k, s((f (π₁, σ₁, o₁) i).1, (f (π₁, σ₁, o₁) i).2) =
        (enum π₁ (σ₁ i)).1 := fun i => by
      dsimp only [f]
      split_ifs
      · rw [Sym2.eq_swap]; exact (hordPair_spec π₁ (σ₁ i)).1
      · exact (hordPair_spec π₁ (σ₁ i)).1
    have hsym₂ : ∀ i : Fin k, s((f (π₂, σ₂, o₂) i).1, (f (π₂, σ₂, o₂) i).2) =
        (enum π₂ (σ₂ i)).1 := fun i => by
      dsimp only [f]
      split_ifs
      · rw [Sym2.eq_swap]; exact (hordPair_spec π₂ (σ₂ i)).1
      · exact (hordPair_spec π₂ (σ₂ i)).1
    have hedge_eq : π₁.1.edgeSet = π₂.1.edgeSet := by
      ext e
      constructor
      · intro he
        let j : Fin k := (enum π₁).symm ⟨e, he⟩
        let i : Fin k := σ₁.symm j
        have hi : (enum π₁ (σ₁ i)).1 = e := by simp [i, j]
        have h1 : (enum π₂ (σ₂ i)).1 = e := by
          rw [← hsym₂ i, ← hEq, hsym i, hi]
        rw [← h1]; exact (enum π₂ (σ₂ i)).2
      · intro he
        let j : Fin k := (enum π₂).symm ⟨e, he⟩
        let i : Fin k := σ₂.symm j
        have hi : (enum π₂ (σ₂ i)).1 = e := by simp [i, j]
        have h1 : (enum π₁ (σ₁ i)).1 = e := by
          rw [← hsym i, hEq, hsym₂ i, hi]
        rw [← h1]; exact (enum π₁ (σ₁ i)).2
    have hπ : π₁ = π₂ := Subtype.ext (SimpleGraph.edgeSet_inj.mp hedge_eq)
    subst hπ
    have hσ : σ₁ = σ₂ := by
      ext i
      have h1 : (enum π₁ (σ₁ i)).1 = (enum π₁ (σ₂ i)).1 := by
        rw [← hsym i, hEq, hsym₂ i]
      have h2 := (enum π₁).injective (Subtype.ext h1)
      exact congrArg Fin.val h2
    subst hσ
    have ho : o₁ = o₂ := by
      funext i
      have hi := congrFun hEq i
      dsimp only [f] at hi
      have hne := (hordPair_spec π₁ (σ₁ i)).2
      cases ho1 : o₁ i <;> cases ho2 : o₂ i
      · rfl
      · simp only [ho1, ho2, Bool.false_eq_true, ↓reduceIte] at hi
        exact absurd (congrArg Prod.fst hi) hne
      · simp only [ho1, ho2, Bool.false_eq_true, ↓reduceIte] at hi
        exact absurd (congrArg Prod.fst hi).symm hne
      · rfl
    subst ho; rfl
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool] at hcard
  have hrhs : (n * n) ^ k = n ^ (2 * k) := by rw [← sq, ← pow_mul]
  simpa [Idx, mul_assoc, hrhs] using hcard

/-- Real Stirling upper bound on the number of `k`-matchings on `Fin n` (`main.tex:446`). -/
private theorem card_isMatchingGraph_real_le {n k : ℕ} (hk : 1 ≤ k)
    [DecidablePred fun π : SimpleGraph (Fin n) => IsMatchingGraph π k] :
    ((Finset.univ.filter fun π : SimpleGraph (Fin n) => IsMatchingGraph π k).card : ℝ) ≤
      (Real.exp 1)⁻¹ * ((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k := by
  classical
  have hnat : ((Finset.univ.filter fun π : SimpleGraph (Fin n) => IsMatchingGraph π k).card : ℝ) *
      (k.factorial : ℝ) * (2 : ℝ) ^ k ≤ (n : ℝ) ^ (2 * k) := by
    exact_mod_cast card_isMatchingGraph_mul_le n k
  have hfac := factorial_ge_pow_div_exp hk
  have hden_pos : 0 < (k : ℝ) ^ k / Real.exp ((k : ℝ) - 1) * (2 : ℝ) ^ k := by positivity
  have hmul_le :
      ((Finset.univ.filter fun π : SimpleGraph (Fin n) => IsMatchingGraph π k).card : ℝ) *
      ((k : ℝ) ^ k / Real.exp ((k : ℝ) - 1) * (2 : ℝ) ^ k) ≤ (n : ℝ) ^ (2 * k) := by
    calc _ ≤ ((Finset.univ.filter fun π : SimpleGraph (Fin n) => IsMatchingGraph π k).card : ℝ) *
            ((k.factorial : ℝ) * (2 : ℝ) ^ k) := by
          gcongr
      _ = ((Finset.univ.filter fun π : SimpleGraph (Fin n) => IsMatchingGraph π k).card : ℝ) *
            (k.factorial : ℝ) * (2 : ℝ) ^ k := by ring
      _ ≤ (n : ℝ) ^ (2 * k) := hnat
  have hrhs_eq : (n : ℝ) ^ (2 * k) / ((k : ℝ) ^ k / Real.exp ((k : ℝ) - 1) * (2 : ℝ) ^ k) =
      (Real.exp 1)⁻¹ * ((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k := by
    rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have hexp_sub : Real.exp ((k : ℝ) - 1) = Real.exp ((k : ℝ) * 1) * (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hexp_sub]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hkk : (k : ℝ) ^ k ≠ 0 := by positivity
    have he1 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    field_simp
  rw [← hrhs_eq, le_div_iff₀ hden_pos]
  exact hmul_le

/-- Per-matching bad-event probability bound in Proposition 3 (`main.tex:431-444`):
combining coordinate factorization on `E_K`, Lemma 2
(`binomialRandom_prob_no_indepSet_matching_pairs_le`),
and the Chernoff bound (`binomialRandom_real_edgeCount_ge_le`). -/
private theorem binomialRandom_prob_not_vertexMinor_matching_le {n k t : ℕ}
    (p : unitInterval) {π : SimpleGraph (Fin n)} (hπ : IsMatchingGraph π k)
    (ht1 : 1 ≤ t) (h2kt : 2 * k + t ≤ n)
    (hμ_pos : 0 < 2 * (k : ℝ) * ((k : ℝ) - 1) * (p : ℝ))
    (hμ_lt : 2 * (k : ℝ) * ((k : ℝ) - 1) * (p : ℝ) < (t : ℝ) + 1 - (k : ℝ)) :
    let K := matchedVertices π
    let μ := 2 * (k : ℝ) * ((k : ℝ) - 1) * (p : ℝ)
    (SimpleGraph.binomialRandom (Fin n) p).real
        { G : SimpleGraph (Fin n) | ¬ IsVertexMinorOn G K (π.induce (K : Set (Fin n))) } ≤
      (t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ (2 * k + t - 2))) +
        Real.exp (-(((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ))) := by
  classical
  let V := Fin n
  let ι := { e : Sym2 V // ¬ e.IsDiag }
  let K : Finset V := matchedVertices π
  have hKcard : K.card = 2 * k := hπ.card_matchedVertices
  let M : Finset V := Finset.univ \ K
  have hKM : Disjoint K M := disjoint_sdiff_self_right
  have hMcard : M.card = n - 2 * k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hKcard]
  let E_K : Finset ι := Finset.univ.filter fun e : ι => ∀ v ∈ e.1, v ∈ K
  let diffOf (α : E_K → Bool) : Finset (Sym2 V) :=
    (E_K.attach.filter fun e => (α e = true) ≠ (e.1.1 ∈ π.edgeSet)).image fun e => e.1.1
  let diffG (G : SimpleGraph V) : Finset (Sym2 V) :=
    diffOf (fun e : E_K => (edgeBoolEquiv V).symm G e.1)
  have hdiffOf_spec : ∀ (α : E_K → Bool) (e : Sym2 V), e ∈ diffOf α →
      ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ K := by
    intro α e he
    obtain ⟨⟨⟨e', hnd⟩, heK⟩, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hnd, (Finset.mem_filter.mp heK).2⟩
  have hdiffG_mem : ∀ (G : SimpleGraph V) (a b : K), a ≠ b →
      (G.Adj a.1 b.1 ↔ ¬ (π.induce (K : Set V)).Adj a b) → s(a.1, b.1) ∈ diffG G := by
    intro G a b hab hiff
    have habV : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    have hnd : ¬ (s(a.1, b.1) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.not.mpr habV
    have heK : (⟨s(a.1, b.1), hnd⟩ : ι) ∈ E_K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact a.2
      · exact b.2
    refine Finset.mem_image.mpr ⟨⟨⟨s(a.1, b.1), hnd⟩, heK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
    have hG_eq : ((edgeBoolEquiv V).symm G ⟨s(a.1, b.1), hnd⟩ = true) ↔ G.Adj a.1 b.1 := by
      have := edgeBoolEquiv_mem_edgeSet ((edgeBoolEquiv V).symm G) ⟨s(a.1, b.1), hnd⟩
      rw [(edgeBoolEquiv V).apply_symm_apply G, SimpleGraph.mem_edgeSet] at this
      exact this.symm
    intro hEq
    have h1 : G.Adj a.1 b.1 ↔ π.Adj a.1 b.1 := by
      rw [← hG_eq, hEq, SimpleGraph.mem_edgeSet]
    exact (hiff.mp (h1.mpr (by tauto))) (by simp only [SimpleGraph.induce_adj]; tauto)
  -- Split bad event into `B` (`|diffG G| ≤ t` and no toggle) and `C` (`|diffG G| > t`).
  let B : Set (SimpleGraph V) :=
    { G : SimpleGraph V | (diffG G).card ≤ t ∧
      ∀ S : Finset V, S ⊆ M → G.IsIndepSet (S : Set V) →
        ∃ e ∈ diffG G, ∀ u ∈ S, G.neighborSet u ∩ (K : Set V) ≠ { v : V | v ∈ e } }
  let C : Set (SimpleGraph V) := { G : SimpleGraph V | t + 1 ≤ (diffG G).card }
  have hsub_BC : { G : SimpleGraph V | ¬ IsVertexMinorOn G K (π.induce (K : Set V)) } ⊆ B ∪ C := by
    intro G hnot
    by_cases hle : (diffG G).card ≤ t
    · left
      refine ⟨hle, fun S hSM hSind => ?_⟩
      by_contra hall
      push Not at hall
      apply hnot
      refine isVertexMinorOn_of_indepSet_toggles G K S hSind _ fun a b hab hiff => ?_
      obtain ⟨u, huS, huEq⟩ := hall s(a.1, b.1) (hdiffG_mem G a b hab hiff)
      refine ⟨u, huS, fun v hvK => ?_⟩
      have hv_iff : v ∈ G.neighborSet u ∩ (K : Set V) ↔
          v ∈ ({ w : V | w ∈ s(a.1, b.1) } : Set V) := by
        rw [huEq]
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe, hvK, and_true,
        Set.mem_ofPred_eq, Sym2.mem_iff] at hv_iff
      exact hv_iff
    · right; simp only [C, Set.mem_ofPred_eq]; omega
  have hunion_le : (SimpleGraph.binomialRandom V p).real
      { G : SimpleGraph V | ¬ IsVertexMinorOn G K (π.induce (K : Set V)) } ≤
      (SimpleGraph.binomialRandom V p).real B + (SimpleGraph.binomialRandom V p).real C :=
    (measureReal_mono hsub_BC).trans (measureReal_union_le B C)
  -- Part 1: Bound `G(V, p).real B` via coordinate factorization on `E_K` + Lemma 2.
  let D (α : E_K → Bool) (ω : ι → Bool) : Prop :=
    (diffOf α).card ≤ t ∧
      ∀ S : Finset V, S ⊆ M → (edgeBoolEquiv V ω).IsIndepSet (S : Set V) →
        ∃ e ∈ diffOf α, ∀ u ∈ S,
          (edgeBoolEquiv V ω).neighborSet u ∩ (K : Set V) ≠ { v : V | v ∈ e }
  have hindep : ∀ (α : E_K → Bool) (ω₁ ω₂ : ι → Bool),
      (∀ e, e ∉ E_K → ω₁ e = ω₂ e) → (D α ω₁ ↔ D α ω₂) := by
    intro α ω₁ ω₂ hEq
    have hM_adj : ∀ u ∈ M, ∀ v : V,
        (edgeBoolEquiv V ω₁).Adj u v ↔ (edgeBoolEquiv V ω₂).Adj u v := by
      intro u huM v
      rw [edgeBoolEquiv_adj, edgeBoolEquiv_adj]
      refine exists_congr fun huv => ?_
      have hnotEK : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ : ι) ∉ E_K := by
        intro hmem
        have huK : u ∈ K := (Finset.mem_filter.mp hmem).2 u (Sym2.mem_mk_left u v)
        exact Finset.disjoint_left.mp hKM huK huM
      rw [hEq _ hnotEK]
    refine and_congr_right fun _ => forall₂_congr fun S hSM => ?_
    have hind_iff : (edgeBoolEquiv V ω₁).IsIndepSet (S : Set V) ↔
        (edgeBoolEquiv V ω₂).IsIndepSet (S : Set V) := by
      constructor <;> intro h x hx y hy hxy hadj
      · exact h hx hy hxy ((hM_adj x (hSM hx) y).mpr hadj)
      · exact h hx hy hxy ((hM_adj x (hSM hx) y).mp hadj)
    refine imp_congr hind_iff <| exists_congr fun e => and_congr_right fun _ =>
      forall₂_congr fun u huS => not_congr ?_
    have hN_eq : (edgeBoolEquiv V ω₁).neighborSet u ∩ (K : Set V) =
        (edgeBoolEquiv V ω₂).neighborSet u ∩ (K : Set V) := by
      ext v
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hM_adj u (hSM huS) v]
    rw [hN_eq]
  have hB_eq : B = { G : SimpleGraph V | D (fun e : E_K => (edgeBoolEquiv V).symm G e.1)
      ((edgeBoolEquiv V).symm G) } := by
    ext G; simp [B, D, diffG]
  have hB_le : (SimpleGraph.binomialRandom V p).real B ≤
      (t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
        (1 - (p : ℝ)) ^ (2 * k + t - 2))) := by
    rw [hB_eq, binomialRandom_real_factor_dep p E_K D hindep]
    set boundB : ℝ := (t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
      (1 - (p : ℝ)) ^ (2 * k + t - 2)))
    have hper : ∀ α : E_K → Bool,
        (SimpleGraph.binomialRandom V p).real
            { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } ≤ boundB := by
      intro α
      by_cases hr : (diffOf α).card ≤ t
      · have hset : { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } =
            { G : SimpleGraph V | ∀ S : Finset V, S ⊆ M → G.IsIndepSet (S : Set V) →
              ∃ e ∈ diffOf α, ∀ u ∈ S, G.neighborSet u ∩ (K : Set V) ≠ { v : V | v ∈ e } } := by
          ext G; simp [D, hr]
        rw [hset]
        have hl2 := binomialRandom_prob_no_indepSet_matching_pairs_le p hKM (hdiffOf_spec α)
        rw [hKcard, hMcard] at hl2
        refine hl2.trans ?_
        have hrR : ((diffOf α).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
        have h1mp0 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
        have h1mp1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
        have hpow : (1 - (p : ℝ)) ^ (2 * k + t - 2) ≤
            (1 - (p : ℝ)) ^ (2 * k + (diffOf α).card - 2) :=
          pow_le_pow_of_le_one h1mp0 h1mp1 (by omega)
        have hm_ge_t : (t : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) := by
          have : t ≤ n - 2 * k := by omega
          exact_mod_cast this
        have hdiff_le : ((n - 2 * k : ℕ) : ℝ) - (t : ℝ) ≤
            ((n - 2 * k : ℕ) : ℝ) - ((diffOf α).card : ℝ) := by linarith
        have hexp_le : -((((n - 2 * k : ℕ) : ℝ) - ((diffOf α).card : ℝ)) * (p : ℝ) ^ 2 *
              (1 - (p : ℝ)) ^ (2 * k + (diffOf α).card - 2)) ≤
            -((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
              (1 - (p : ℝ)) ^ (2 * k + t - 2)) := by
          have h1 : (((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
                (1 - (p : ℝ)) ^ (2 * k + t - 2) ≤
              (((n - 2 * k : ℕ) : ℝ) - ((diffOf α).card : ℝ)) * (p : ℝ) ^ 2 *
                (1 - (p : ℝ)) ^ (2 * k + (diffOf α).card - 2) := by
            have hnn1 : 0 ≤ ((n - 2 * k : ℕ) : ℝ) - (t : ℝ) := by linarith
            have hnn2 : 0 ≤ ((n - 2 * k : ℕ) : ℝ) - ((diffOf α).card : ℝ) := by linarith
            have hp2 : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg _
            have hq1 : 0 ≤ (1 - (p : ℝ)) ^ (2 * k + t - 2) := pow_nonneg h1mp0 _
            calc (((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
                  (1 - (p : ℝ)) ^ (2 * k + t - 2)
                ≤ (((n - 2 * k : ℕ) : ℝ) - ((diffOf α).card : ℝ)) * (p : ℝ) ^ 2 *
                  (1 - (p : ℝ)) ^ (2 * k + t - 2) := by
                  nlinarith [mul_nonneg hp2 hq1]
              _ ≤ _ := by
                  exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hnn2 hp2)
          linarith
        exact mul_le_mul hrR (Real.exp_le_exp.mpr hexp_le) (le_of_lt (Real.exp_pos _))
          (by positivity)
      · have hemp : { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } = ∅ := by
          ext G; simp [D, hr]
        rw [hemp, measureReal_empty]
        dsimp only [boundB]; positivity
    calc ∑ α : E_K → Bool, bernoulliWeight p α *
            (SimpleGraph.binomialRandom V p).real
              { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) }
        ≤ ∑ α : E_K → Bool, bernoulliWeight p α * boundB :=
          Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_left (hper α) (bernoulliWeight_nonneg p α)
      _ = (∑ α : E_K → Bool, bernoulliWeight p α) * boundB := (Finset.sum_mul ..).symm
      _ = boundB := by rw [sum_bernoulliWeight_univ, one_mul]
  -- Part 2: Bound `G(V, p).real C` via Chernoff bound on `F = E_K \ π.edgeSet`.
  let F : Finset ι := E_K.filter fun e : ι => e.1 ∉ π.edgeSet
  have hEK_card : E_K.card = (2 * k).choose 2 := by
    have hbij : E_K.card = (K.powersetCard 2).card := by
      refine Finset.card_bij (fun (e : ι) _ => Finset.univ.filter (· ∈ e.1)) ?_ ?_ ?_
      · intro ⟨e, hnd⟩ he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
          have htoF : Finset.univ.filter (· ∈ s(a, b)) = ({a, b} : Finset V) := by
            ext v; simp [Sym2.mem_iff]
          rw [htoF, Finset.mem_powersetCard]
          refine ⟨fun v hv => ?_, Finset.card_pair hab⟩
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact (Finset.mem_filter.mp he).2 _ (Sym2.mem_mk_left _ _)
          · rw [Finset.mem_singleton.mp hv']
            exact (Finset.mem_filter.mp he).2 b (Sym2.mem_mk_right a b)
      · intro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ hEq
        apply Subtype.ext
        apply Sym2.ext; intro v
        have hv := congrArg (v ∈ ·) hEq
        simpa using hv
      · intro P hP
        obtain ⟨hPK, hP2⟩ := Finset.mem_powersetCard.mp hP
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP2
        have hnd : ¬ (s(a, b) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.not.mpr hab
        refine ⟨⟨s(a, b), hnd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, ?_⟩
        · rcases Sym2.mem_iff.mp hv with hv | hv
          · rw [hv]; exact hPK (Finset.mem_insert_self a {b})
          · rw [hv]; exact hPK (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        · ext v; simp
    rw [hbij, Finset.card_powersetCard, hKcard]
  have hπE_card : (E_K.filter fun e : ι => e.1 ∈ π.edgeSet).card = k := by
    have hset : ((E_K.filter fun e : ι => e.1 ∈ π.edgeSet).image Subtype.val : Set (Sym2 V)) =
        π.edgeSet := by
      ext e
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, E_K,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', _⟩, ⟨_, he'⟩, rfl⟩; exact he'
      · intro he
        have hnd := π.not_isDiag_of_mem_edgeSet he
        refine ⟨⟨e, hnd⟩, ⟨fun v hv => ?_, he⟩, rfl⟩
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hv with hv | hv
          · rw [hv]; exact (hπ.mem_matchedVertices_iff a).mpr ⟨b, he⟩
          · rw [hv]; exact (hπ.mem_matchedVertices_iff b).mpr ⟨a, (π.adj_comm _ _).mp he⟩
    have h1 := Finset.card_image_of_injective
      (E_K.filter fun e : ι => e.1 ∈ π.edgeSet) Subtype.val_injective
    rw [← h1, ← Set.ncard_coe_finset, hset, hπ.edgeSet_ncard]
  have hF_card : (F.card : ℝ) = 2 * (k : ℝ) * ((k : ℝ) - 1) := by
    have htot := Finset.card_filter_add_card_filter_not (s := E_K) (fun e : ι => e.1 ∈ π.edgeSet)
    rw [hEK_card, hπE_card] at htot
    change k + F.card = (2 * k).choose 2 at htot
    have hch2 : (2 * k).choose 2 = k * (2 * k - 1) := by
      rw [Nat.choose_two_right]
      have : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
        rw [mul_assoc, Nat.mul_div_right _ (by norm_num)]
      exact this
    have hk1 : 1 ≤ k := by
      by_contra hk0; push Not at hk0
      have : k = 0 := by omega
      subst this; simp at hμ_pos
    have hFn : F.card = 2 * k * (k - 1) := by
      have h2k1 : 1 ≤ 2 * k := by omega
      have hsum : F.card + k = k * (2 * k - 1) := by omega
      zify [hk1, h2k1] at hsum ⊢
      linarith
    rw [hFn, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk1, Nat.cast_one]
  -- Show `C ⊆ { G | t + 1 - k ≤ #{ e ∈ F | e ∈ G.edgeSet } }`.
  have hC_sub : C ⊆ { G : SimpleGraph V |
      (t : ℝ) + 1 - (k : ℝ) ≤
        (({ e ∈ (F : Set ι) | e.1 ∈ G.edgeSet }).ncard : ℝ) } := by
    intro G hGC
    have hcard_le : (diffG G).card ≤
        k + ({ e ∈ (F : Set ι) | e.1 ∈ G.edgeSet }).ncard := by
      have h1 : (diffG G).card ≤
          (E_K.filter fun e : ι => (e.1 ∈ G.edgeSet) ≠ (e.1 ∈ π.edgeSet)).card := by
        dsimp only [diffG, diffOf]
        calc ((E_K.attach.filter _).image _).card
            ≤ (E_K.attach.filter fun e =>
                (((edgeBoolEquiv V).symm G e.1 = true) ≠ (e.1.1 ∈ π.edgeSet))).card :=
              Finset.card_image_le
          _ = (E_K.filter fun e : ι => (e.1 ∈ G.edgeSet) ≠ (e.1 ∈ π.edgeSet)).card := by
              refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
              · intro ⟨e, heK⟩ he
                have hmem := (Finset.mem_filter.mp he).2
                have hG : ((edgeBoolEquiv V).symm G e = true) ↔ e.1 ∈ G.edgeSet := by
                  have := edgeBoolEquiv_mem_edgeSet ((edgeBoolEquiv V).symm G) e
                  rw [(edgeBoolEquiv V).apply_symm_apply G] at this
                  exact this.symm
                exact Finset.mem_filter.mpr ⟨heK, by rwa [← hG]⟩
              · intro e he
                have ⟨heK, hne⟩ := Finset.mem_filter.mp he
                have hG : ((edgeBoolEquiv V).symm G e = true) ↔ e.1 ∈ G.edgeSet := by
                  have := edgeBoolEquiv_mem_edgeSet ((edgeBoolEquiv V).symm G) e
                  rw [(edgeBoolEquiv V).apply_symm_apply G] at this
                  exact this.symm
                exact ⟨⟨e, heK⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by rwa [hG]⟩, rfl⟩
      have hsub_u : (E_K.filter fun e : ι => (e.1 ∈ G.edgeSet) ≠ (e.1 ∈ π.edgeSet)) ⊆
          (E_K.filter fun e : ι => e.1 ∈ π.edgeSet) ∪ (F.filter fun e : ι => e.1 ∈ G.edgeSet) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heK, hne⟩
        by_cases hπe : e.1 ∈ π.edgeSet
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heK, hπe⟩)
        · have hGe : e.1 ∈ G.edgeSet := by
            by_contra hno
            exact hne (propext ⟨fun h => absurd h hno, fun h => absurd h hπe⟩)
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heK, hπe⟩, hGe⟩)
      have h2 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      rw [hπE_card] at h2
      have hnc : ({ e ∈ (F : Set ι) | e.1 ∈ G.edgeSet }).ncard =
          (F.filter fun e : ι => e.1 ∈ G.edgeSet).card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext e; simp
      omega
    have hGC' : (t : ℝ) + 1 ≤ ((diffG G).card : ℝ) := by exact_mod_cast hGC
    have hcard_leR : ((diffG G).card : ℝ) ≤
        (k : ℝ) + (({ e ∈ (F : Set ι) | e.1 ∈ G.edgeSet }).ncard : ℝ) := by exact_mod_cast hcard_le
    simp only [Set.mem_ofPred_eq]
    linarith
  set μ : ℝ := 2 * (k : ℝ) * ((k : ℝ) - 1) * (p : ℝ)
  set δ : ℝ := ((t : ℝ) + 1 - (k : ℝ) - μ) / μ
  have hδ : 0 ≤ δ := div_nonneg (by linarith) (le_of_lt hμ_pos)
  have hch := binomialRandom_real_edgeCount_ge_le p F hδ
  rw [hF_card] at hch
  have h1d : (1 + δ) * μ = (t : ℝ) + 1 - (k : ℝ) := by
    dsimp only [δ]; field_simp [ne_of_gt hμ_pos]; ring
  have hexp_eq : δ ^ 2 * μ / (2 + δ) =
      ((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ) := by
    dsimp only [δ]
    have hμ0 : μ ≠ 0 := ne_of_gt hμ_pos
    have hden0 : (t : ℝ) + 1 - (k : ℝ) + μ ≠ 0 := by linarith
    field_simp
    ring
  rw [h1d, hexp_eq] at hch
  have hC_le : (SimpleGraph.binomialRandom V p).real C ≤
      Real.exp (-(((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ))) :=
    (measureReal_mono hC_sub).trans hch
  linarith

/-- CLOCC strengthening of **Proposition 3 (`prop:pairability`, `main.tex:423-457`)**: for every
constant `c > 125 * exp 2 / 4`, there exists `k₀` such that for every `k > k₀`, there is a graph
`G` on `⌊c * k ^ 3 * (log k) ^ 3⌋₊` vertices whose graph state `|G⟩` is `k`-pairable by CLOCC
protocols. -/
theorem exists_kPairableCLOCC_graphState_poly {c : ℝ} (hc : 125 * Real.exp 2 / 4 < c) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      ∃ G : SimpleGraph (Fin (Nat.floor (c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3))),
        IsKPairableCLOCC (graphState G) k := by
  classical
  obtain ⟨c₁, _, k₀, hk₀⟩ := exists_k0_prop4 hc
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hk4, ht1, h2kt_lt_n, hμ_pos, hμ_lt, h1_bound, h2_bound⟩ := hk₀ k hk
  set n : ℕ := Nat.floor (c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3)
  set t : ℕ := Nat.floor (c₁ * (k : ℝ) * Real.log (k : ℝ))
  have hp_mem : 2 / (2 * (k : ℝ) + (t : ℝ)) ∈ unitInterval := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  let p : unitInterval := ⟨2 / (2 * (k : ℝ) + (t : ℝ)), hp_mem⟩
  let Idx : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun π : SimpleGraph (Fin n) => IsMatchingGraph π k
  let badEvent (π : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
    { G : SimpleGraph (Fin n) |
      ¬ IsVertexMinorOn G (matchedVertices π) (π.induce (matchedVertices π : Set (Fin n))) }
  set μ : ℝ := 2 * (k : ℝ) * ((k : ℝ) - 1) * (p : ℝ)
  set p₀ : ℝ :=
    (t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
      (4 * Real.exp (-2) / (2 * (k : ℝ) + (t : ℝ)) ^ 2))) +
    Real.exp (-(((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ)))
  have hbad_le : ∀ π ∈ Idx, (SimpleGraph.binomialRandom (Fin n) p).real (badEvent π) ≤ p₀ := by
    intro π hπ
    have hmatch : IsMatchingGraph π k := (Finset.mem_filter.mp hπ).2
    have hmain := binomialRandom_prob_not_vertexMinor_matching_le p hmatch ht1
      (le_of_lt h2kt_lt_n) hμ_pos hμ_lt
    -- Replace `p^2 * (1 - p)^(2k + t - 2)` by the lower bound `4 * exp(-2) / (2k + t)^2` (Lemma 3).
    have htech : 4 * Real.exp (-2) / ((2 * k + t : ℕ) : ℝ) ^ 2 <
        (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * k + t - 2) := by
      have h := technical1_nat_lower_bound (n := 2 * k + t) (by omega)
      have hcast : ((2 * k + t : ℕ) : ℝ) = 2 * (k : ℝ) + (t : ℝ) := by push_cast; ring
      simpa only [p, hcast] using h
    have hcast : ((2 * k + t : ℕ) : ℝ) = 2 * (k : ℝ) + (t : ℝ) := by push_cast; ring
    rw [hcast] at htech
    have hm_ge_t : 0 ≤ ((n - 2 * k : ℕ) : ℝ) - (t : ℝ) := by
      have : t ≤ n - 2 * k := by omega
      have : (t : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hexp_mono : Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ (2 * k + t - 2))) ≤
        Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
          (4 * Real.exp (-2) / (2 * (k : ℝ) + (t : ℝ)) ^ 2))) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt htech) hm_ge_t
      linarith [show (((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
          ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * k + t - 2)) =
          (((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
            (1 - (p : ℝ)) ^ (2 * k + t - 2) by ring]
    have hterm_le : (t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) * (p : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ (2 * k + t - 2))) ≤
        (t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
          (4 * Real.exp (-2) / (2 * (k : ℝ) + (t : ℝ)) ^ 2))) :=
      mul_le_mul_of_nonneg_left hexp_mono (by positivity)
    exact hmain.trans (by linarith)
  have hdp_lt : (Idx.card : ℝ) * p₀ < 1 := by
    have hcard_le := card_isMatchingGraph_real_le (n := n) (k := k) (by omega)
    have hp₀_nn : 0 ≤ p₀ := by dsimp only [p₀]; positivity
    calc (Idx.card : ℝ) * p₀
        ≤ (Real.exp 1)⁻¹ * ((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k * p₀ :=
          mul_le_mul_of_nonneg_right hcard_le hp₀_nn
      _ = (Real.exp 1)⁻¹ *
          (((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k *
              ((t : ℝ) * Real.exp (-((((n - 2 * k : ℕ) : ℝ) - (t : ℝ)) *
                (4 * Real.exp (-2) / (2 * (k : ℝ) + (t : ℝ)) ^ 2)))) +
           ((n : ℝ) ^ 2 * Real.exp 1 / (2 * (k : ℝ))) ^ k *
              Real.exp (-(((t : ℝ) + 1 - (k : ℝ) - μ) ^ 2 / ((t : ℝ) + 1 - (k : ℝ) + μ)))) := by
          dsimp only [p₀]; ring
      _ < (Real.exp 1)⁻¹ * (Real.exp 1 / 2 + Real.exp 1 / 2) :=
          mul_lt_mul_of_pos_left (add_lt_add h2_bound h1_bound) (by positivity)
      _ = 1 := by field_simp [ne_of_gt (Real.exp_pos 1)]; ring
  obtain ⟨G, hG⟩ := exists_not_mem_of_unionBound (SimpleGraph.binomialRandom (Fin n) p) Idx
    badEvent (fun _ _ => measurableSet_simpleGraph_of_fintype _) hbad_le hdp_lt
  refine ⟨G, ?_⟩
  rw [isKPairableCLOCC_iff_all_perfectMatching_vertexMinor G (by rw [Fintype.card_fin]; omega)]
  intro K hK H hH
  let π : SimpleGraph (Fin n) := extendByIsolated K H
  have hπ : IsMatchingGraph π k := isMatchingGraph_extendByIsolated hK hH
  have hπ_mem : π ∈ Idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩
  have hvm := hG π hπ_mem
  simp only [badEvent, Set.mem_ofPred_eq, not_not] at hvm
  have hM_eq : matchedVertices π = K := by
    ext v
    rw [hπ.mem_matchedVertices_iff]
    constructor
    · rintro ⟨w, hvw⟩
      exact ((extendByIsolated_adj K H v w).mp hvw).1
    · intro hvK
      obtain ⟨w, hvw, _⟩ := hH.existsUnique_adj ⟨v, hvK⟩
      exact ⟨w.1, (extendByIsolated_adj K H v w.1).mpr ⟨hvK, w.2, hvw⟩⟩
  have hind_eq : π.induce (K : Set (Fin n)) = H := extendByIsolated_induce K H
  rw [hM_eq, hind_eq] at hvm
  exact hvm

/-- **Proposition 3 (`prop:pairability`, `main.tex:423-457`)**: For every constant
`c > 125 * exp 2 / 4`, there exists `k₀` such that for every `k > k₀`, there exists a `k`-pairable
graph state on `⌊c * k ^ 3 * (log k) ^ 3⌋₊` qubits. -/
theorem exists_kPairable_graphState_poly {c : ℝ} (hc : 125 * Real.exp 2 / 4 < c) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      ∃ G : SimpleGraph (Fin (Nat.floor (c * (k : ℝ) ^ 3 * (Real.log (k : ℝ)) ^ 3))),
        IsKPairable (graphState G) k := by
  obtain ⟨k₀, hk₀⟩ := exists_kPairableCLOCC_graphState_poly hc
  exact ⟨k₀, fun k hk => let ⟨G, hG⟩ := hk₀ k hk; ⟨G, hG.toLOCC⟩⟩

end Proposition4

end Papers.arxiv_2309_09956

end
