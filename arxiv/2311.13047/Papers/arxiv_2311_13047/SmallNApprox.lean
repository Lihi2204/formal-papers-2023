module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Papers.arxiv_2311_13047.BinetError

/-!
# Exponential Approximation for Small $n < 2^{k/2}$

This module formalizes Section 3.3 (`\eqref{eq3.9}`–`\eqref{eq3.14}`) of Batte and Luca
(`arXiv:2311.13047v1`), bounding $|L_n^{(k)} - 3 \cdot 2^{n - 2}|$ by
$3 \cdot 2^{n - 2} \cdot \frac{36}{2^{k / 2}}$ whenever $k \ge 2$, $n \ge k + 1$, and
$n < 2^{k/2}$.

## Main declarations

- `Papers.arxiv_2311_13047.small_n_three_mul_two_pow_approx`: Section 3.3 approximation
  `\eqref{eq3.14}` for $k \ge 2$, $n \ge k + 1$, and $n^2 < 2^k$.

## Source correspondence

- Section 3.3, `\eqref{eq3.9}`–`\eqref{eq3.14}`: `small_n_three_mul_two_pow_approx`.
-/

public section

open Finset

namespace Papers.arxiv_2311_13047

private lemma sixteen_mul_sq_lt_25_mul_two_pow {k : ℕ} (hk : 2 ≤ k) :
    16 * (k : ℝ) ^ 2 < 25 * (2 : ℝ) ^ k := by
  have hnat : 16 * k ^ 2 < 25 * 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rcases (by omega : m ≤ 4 ∨ 5 ≤ m) with hm4 | hm5
      · interval_cases m <;> decide
      · have hlin : 32 * m + 16 ≤ 16 * m ^ 2 := by nlinarith
        calc 16 * (m + 1) ^ 2 = 16 * m ^ 2 + (32 * m + 16) := by ring
          _ ≤ 16 * m ^ 2 + 16 * m ^ 2 := by omega
          _ = 2 * (16 * m ^ 2) := by ring
          _ < 2 * (25 * 2 ^ m) := by omega
          _ = 25 * 2 ^ (m + 1) := by rw [pow_succ']; ring
  exact_mod_cast hnat

private lemma two_mul_le_two_pow {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) ≤ (2 : ℝ) ^ k := by
  have hnat : 2 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ']; omega
  exact_mod_cast hnat

private lemma add_one_le_two_pow_sub_one {k : ℕ} (hk : 3 ≤ k) :
    k + 1 ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
    omega

private lemma dominantRoot_sub_two_pow_abs_lt {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hn_lt : n ^ 2 < 2 ^ k) :
    |dominantRoot k ^ (n - 1) - (2 : ℝ) ^ (n - 1)| <
      (2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2) := by
  set α := dominantRoot k
  set lam : ℝ := 2 - α
  have hlam_pos : 0 < lam := sub_pos.mpr (dominantRoot_lt_two hk)
  have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hlam_lt : lam < 1 / (2 : ℝ) ^ (k - 1) := by
    have h1 := two_mul_one_sub_lt_dominantRoot hk
    have hpow : (2 : ℝ) * (2 : ℝ)⁻¹ ^ k = 1 / (2 : ℝ) ^ (k - 1) := by
      rw [inv_pow, hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]
    dsimp [lam]; linarith
  have hpow_ge_sub : (2 : ℝ) ^ (n - 1) * (1 - ((n : ℝ) - 1) * lam) ≤ α ^ (n - 1) := by
    have ha_eq : α = 2 * (1 - lam / 2) := by dsimp [lam]; ring
    rw [ha_eq, mul_pow]
    have hlam_half : lam / 2 < 1 / 2 := by
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k - 1)
      have : lam < 1 / 2 := lt_of_lt_of_le hlam_lt (one_div_le_one_div_of_le (by norm_num) h2k)
      linarith
    have h1x_pos : 0 < 1 - lam / 2 := by linarith
    have hlog_ge : -lam ≤ Real.log (1 - lam / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - lam / 2)⁻¹ - 1 ≤ lam := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1x_pos]
        nlinarith [sq_nonneg lam]
      linarith
    have hpow_exp : Real.exp (((n - 1 : ℕ) : ℝ) * (-lam)) ≤ (1 - lam / 2) ^ (n - 1) := by
      calc Real.exp (((n - 1 : ℕ) : ℝ) * (-lam))
          ≤ Real.exp (((n - 1 : ℕ) : ℝ) * Real.log (1 - lam / 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _))
        _ = (1 - lam / 2) ^ (n - 1) := by
            rw [Real.exp_nat_mul, Real.exp_log h1x_pos]
    have hbern : 1 - ((n - 1 : ℕ) : ℝ) * lam ≤ Real.exp (((n - 1 : ℕ) : ℝ) * (-lam)) := by
      have hb := Real.add_one_le_exp (((n - 1 : ℕ) : ℝ) * (-lam))
      linarith
    have hcomb := hbern.trans hpow_exp
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcomb
    exact mul_le_mul_of_nonneg_left hcomb (pow_nonneg zero_le_two (n - 1))
  have hn_lt_rpow : (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have hsq : (n : ℝ) ^ 2 < ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul two_pos.le,
        show ((k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact_mod_cast hn_lt
    exact (abs_lt_of_sq_lt_sq' hsq (Real.rpow_nonneg two_pos.le _)).2
  have h2half_pos : 0 < (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  have ha_pow_lt : α ^ (n - 1) < (2 : ℝ) ^ (n - 1) :=
    pow_lt_pow_left₀ (dominantRoot_lt_two hk) (dominantRoot_pos hk).le (by omega)
  rw [abs_of_neg (sub_neg.mpr ha_pow_lt), neg_sub]
  have h1 : (2 : ℝ) ^ (n - 1) - α ^ (n - 1) ≤ (2 : ℝ) ^ (n - 1) * (((n : ℝ) - 1) * lam) := by
    linarith [hpow_ge_sub]
  have h2 : ((n : ℝ) - 1) * lam < (2 : ℝ) ^ ((k : ℝ) / 2) / (2 : ℝ) ^ (k - 1) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    have hn1_lt : (n : ℝ) - 1 < (2 : ℝ) ^ ((k : ℝ) / 2) := by linarith
    have h2km1_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) :=
      one_div_pos.mpr (pow_pos two_pos (k - 1))
    calc ((n : ℝ) - 1) * lam
        < ((n : ℝ) - 1) * (1 / (2 : ℝ) ^ (k - 1)) := mul_lt_mul_of_pos_left hlam_lt hn1_pos
      _ < (2 : ℝ) ^ ((k : ℝ) / 2) * (1 / (2 : ℝ) ^ (k - 1)) :=
          mul_lt_mul_of_pos_right hn1_lt h2km1_pos
      _ = _ := by ring
  have h2_eq : (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ ((k : ℝ) / 2) / (2 : ℝ) ^ (k - 1)) =
      (2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have hpow_n : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hsq_half : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ k := by
      rw [← Real.rpow_add two_pos, show (k : ℝ) / 2 + (k : ℝ) / 2 = (k : ℝ) by ring,
        Real.rpow_natCast]
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero (k - 1) two_ne_zero) h2half_pos.ne']
    calc (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2)
        = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ k := by rw [mul_assoc, hsq_half]
      _ = (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (k - 1) * 2) := by rw [hk_pow]
      _ = ((2 : ℝ) ^ (n - 1) * 2) * (2 : ℝ) ^ (k - 1) := by ring
      _ = (2 : ℝ) ^ n * (2 : ℝ) ^ (k - 1) := by rw [hpow_n]
  calc (2 : ℝ) ^ (n - 1) - α ^ (n - 1)
      ≤ (2 : ℝ) ^ (n - 1) * (((n : ℝ) - 1) * lam) := h1
    _ < (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ ((k : ℝ) / 2) / (2 : ℝ) ^ (k - 1)) :=
        mul_lt_mul_of_pos_left h2 (pow_pos two_pos (n - 1))
    _ = (2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2) := h2_eq

private lemma binetCoeff_sub_half_abs_lt {k : ℕ} (hk : 2 ≤ k) :
    |binetCoeff k (dominantRoot k) - 1 / 2| < 2 * (k : ℝ) / (2 : ℝ) ^ k := by
  set α := dominantRoot k
  set lam : ℝ := 2 - α
  have hlam_pos : 0 < lam := sub_pos.mpr (dominantRoot_lt_two hk)
  have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hlam_lt : lam < 1 / (2 : ℝ) ^ (k - 1) := by
    have h1 := two_mul_one_sub_lt_dominantRoot hk
    have hpow : (2 : ℝ) * (2 : ℝ)⁻¹ ^ k = 1 / (2 : ℝ) ^ (k - 1) := by
      rw [inv_pow, hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]
    dsimp [lam]; linarith
  have heta_pos : 0 < binetCoeff k α - 1 / 2 := sub_pos.mpr (binetCoeff_bounds hk).1
  rw [abs_of_pos heta_pos]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hf_lt : binetCoeff 2 α < 3 / 4 := (binetCoeff_bounds (by decide : 2 ≤ 2)).2
    norm_num; linarith
  · have hden_pos : 0 < 2 + (k + 1 : ℝ) * (α - 2) := two_add_mul_dominantRoot_sub_two_pos hk
    have hdiff : binetCoeff k α - 1 / 2 =
        ((k : ℝ) - 1) * lam / (2 * (2 + (k + 1 : ℝ) * (α - 2))) := by
      dsimp [lam]; rw [binetCoeff_def]; field_simp [hden_pos.ne']; ring
    have hden_ge : 2 ≤ 2 * (2 + (k + 1 : ℝ) * (α - 2)) := by
      have hk_le : k + 1 ≤ 2 ^ (k - 1) := add_one_le_two_pow_sub_one hk3
      have hkm : ((k : ℝ) + 1) * lam < 1 := by
        calc ((k : ℝ) + 1) * lam
            < ((k : ℝ) + 1) * (1 / (2 : ℝ) ^ (k - 1)) :=
              mul_lt_mul_of_pos_left hlam_lt (by positivity)
          _ ≤ 1 := by
              rw [mul_one_div, div_le_one (pow_pos two_pos (k - 1))]
              exact_mod_cast hk_le
      have h2a : 2 + (k + 1 : ℝ) * (α - 2) = 2 - (k + 1 : ℝ) * lam := by dsimp [lam]; ring
      linarith
    rw [hdiff]
    have hlam_2k : lam < 2 / (2 : ℝ) ^ k := by
      have hdiv : (2 : ℝ) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ (k - 1) := by
        rw [hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]
      linarith
    have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    calc ((k : ℝ) - 1) * lam / (2 * (2 + (k + 1 : ℝ) * (α - 2)))
        ≤ ((k : ℝ) - 1) * lam / 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hk1_pos.le hlam_pos.le) (by norm_num) hden_ge
      _ < ((k : ℝ) - 1) * (2 / (2 : ℝ) ^ k) / 2 := by gcongr
      _ = ((k : ℝ) - 1) / (2 : ℝ) ^ k := by ring
      _ < 2 * (k : ℝ) / (2 : ℝ) ^ k :=
          div_lt_div_of_pos_right (by linarith) (pow_pos two_pos k)

private lemma small_n_error_terms_sum_lt {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    {delta eta phi : ℝ}
    (hdelta_abs : |delta| < (2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2))
    (heta_abs : |eta| < 2 * (k : ℝ) / (2 : ℝ) ^ k)
    (hphi_abs : |phi| < 4 / (2 : ℝ) ^ k) :
    3 / 2 + (3 / 2 * |delta| + 3 * (2 : ℝ) ^ (n - 1) * |eta| + 3 * |eta| * |delta| +
        (2 : ℝ) ^ (n - 2) * |phi| + |delta| / 2 * |phi| +
        (2 : ℝ) ^ (n - 1) * |eta| * |phi| + |eta| * |delta| * |phi|) <
      3 * (2 : ℝ) ^ (n - 2) * (36 / (2 : ℝ) ^ ((k : ℝ) / 2)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
  have h2nm2_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := pow_pos two_pos (n - 2)
  have h2nm1_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := pow_pos two_pos (n - 1)
  have h2half_pos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  set B : ℝ := 3 * (2 : ℝ) ^ (n - 2) / (2 : ℝ) ^ ((k : ℝ) / 2)
  have hB_pos : 0 < B := div_pos (mul_pos (by norm_num) h2nm2_pos) h2half_pos
  have h2n : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    rw [show n = (n - 2) + 2 by omega, pow_add]; norm_num; ring
  have h2n1 : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_add]; norm_num; ring
  have h2k_sq : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ k := by
    rw [← Real.rpow_add two_pos, show (k : ℝ) / 2 + (k : ℝ) / 2 = (k : ℝ) by ring,
      Real.rpow_natCast]
  have h2k_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
  have h2half_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    nlinarith [h2half_pos, h2k_sq, h2k_ge4]
  have hk_bound : 4 * (k : ℝ) < 5 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have hsq := sixteen_mul_sq_lt_25_mul_two_pow hk
    have hsq2 : (4 * (k : ℝ)) ^ 2 < (5 * (2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := by
      calc (4 * (k : ℝ)) ^ 2 = 16 * (k : ℝ) ^ 2 := by ring
        _ < 25 * (2 : ℝ) ^ k := hsq
        _ = (5 * (2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := by rw [mul_pow, ← h2k_sq]; ring
    exact (abs_lt_of_sq_lt_sq' hsq2 (by positivity)).2
  have hk2_bound : 2 * (k : ℝ) ≤ (2 : ℝ) ^ k := two_mul_le_two_pow hk
  have ht0 : 3 / 2 ≤ 1 * B := by
    have hnk2 : (k : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : (k : ℝ) / 2 ≤ k := by linarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk]
      have : (k : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : k ≤ n - 1)
      linarith
    have hpow : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ (n - 2) := by
      rw [← h2n1]
      calc (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hnk2
        _ = (2 : ℝ) ^ (n - 1) := Real.rpow_natCast _ _
    dsimp [B]; rw [one_mul, le_div_iff₀ h2half_pos]; linarith
  have ht1 : 3 / 2 * |delta| < 2 * B := by
    dsimp [B]
    calc 3 / 2 * |delta| < 3 / 2 * ((2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2)) :=
          mul_lt_mul_of_pos_left hdelta_abs (by norm_num)
      _ = 2 * (3 * (2 : ℝ) ^ (n - 2) / (2 : ℝ) ^ ((k : ℝ) / 2)) := by rw [h2n]; ring
  have ht2 : 3 * (2 : ℝ) ^ (n - 1) * |eta| < 5 * B := by
    have h1 : 3 * (2 : ℝ) ^ (n - 1) * |eta| <
        3 * (2 : ℝ) ^ (n - 1) * (2 * (k : ℝ) / (2 : ℝ) ^ k) :=
      mul_lt_mul_of_pos_left heta_abs (mul_pos (by norm_num) h2nm1_pos)
    have h2 : 3 * (2 : ℝ) ^ (n - 1) * (2 * (k : ℝ) / (2 : ℝ) ^ k) =
        B * (4 * (k : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 2)) := by
      dsimp [B]; rw [h2n1, ← h2k_sq]; field_simp [h2half_pos.ne']; ring
    have h3 : 4 * (k : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 2) < 5 :=
      (div_lt_iff₀ h2half_pos).mpr hk_bound
    nlinarith [mul_lt_mul_of_pos_left h3 hB_pos]
  have ht3 : 3 * |eta| * |delta| < 4 * B := by
    have hmul := mul_lt_mul'' heta_abs hdelta_abs (abs_nonneg _) (abs_nonneg _)
    have h2 : 3 * ((2 * (k : ℝ) / (2 : ℝ) ^ k) * ((2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2))) =
        B * (8 * (k : ℝ) / (2 : ℝ) ^ k) := by
      dsimp [B]; rw [h2n]; field_simp [h2half_pos.ne', h2k_pos.ne']; ring
    have h3 : 8 * (k : ℝ) / (2 : ℝ) ^ k ≤ 4 := (div_le_iff₀ h2k_pos).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h3 hB_pos.le]
  have ht4 : (2 : ℝ) ^ (n - 2) * |phi| < 2 * B := by
    have h1 : (2 : ℝ) ^ (n - 2) * |phi| < (2 : ℝ) ^ (n - 2) * (4 / (2 : ℝ) ^ k) :=
      mul_lt_mul_of_pos_left hphi_abs h2nm2_pos
    have h2 : (2 : ℝ) ^ (n - 2) * (4 / (2 : ℝ) ^ k) =
        B * ((4 / 3 : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 2)) := by
      dsimp [B]; rw [← h2k_sq]; field_simp [h2half_pos.ne']
    have h3 : (4 / 3 : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 2) < 2 :=
      (div_lt_iff₀ h2half_pos).mpr (by linarith)
    nlinarith [mul_lt_mul_of_pos_left h3 hB_pos]
  have ht5 : |delta| / 2 * |phi| < 3 * B := by
    have hmul := mul_lt_mul'' hdelta_abs hphi_abs (abs_nonneg _) (abs_nonneg _)
    have h2 : ((2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2)) / 2 * (4 / (2 : ℝ) ^ k) =
        B * ((8 / 3 : ℝ) / (2 : ℝ) ^ k) := by
      dsimp [B]; rw [h2n]; field_simp [h2half_pos.ne', h2k_pos.ne']; ring
    have h3 : (8 / 3 : ℝ) / (2 : ℝ) ^ k < 3 := (div_lt_iff₀ h2k_pos).mpr (by linarith)
    nlinarith [mul_lt_mul_of_pos_left h3 hB_pos]
  have ht6 : (2 : ℝ) ^ (n - 1) * |eta| * |phi| < 8 * B := by
    have hmul := mul_lt_mul'' heta_abs hphi_abs (abs_nonneg _) (abs_nonneg _)
    have h1 : (2 : ℝ) ^ (n - 1) * (|eta| * |phi|) <
        (2 : ℝ) ^ (n - 1) * ((2 * (k : ℝ) / (2 : ℝ) ^ k) * (4 / (2 : ℝ) ^ k)) :=
      mul_lt_mul_of_pos_left hmul h2nm1_pos
    have h2 : (2 : ℝ) ^ (n - 1) * ((2 * (k : ℝ) / (2 : ℝ) ^ k) * (4 / (2 : ℝ) ^ k)) =
        B * ((16 * (k : ℝ) / 3) / ((2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) / 2))) := by
      dsimp [B]; rw [h2n1, ← h2k_sq]; field_simp [h2half_pos.ne']; ring
    have hden_pos : 0 < (2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) := mul_pos h2k_pos h2half_pos
    have h3 : (16 * (k : ℝ) / 3) / ((2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) / 2)) < 8 := by
      rw [div_lt_iff₀ hden_pos]
      have hk_lt : (2 : ℝ) ^ k < (2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) :=
        lt_mul_of_one_lt_right h2k_pos (by linarith)
      linarith
    nlinarith [mul_lt_mul_of_pos_left h3 hB_pos]
  have ht7 : |eta| * |delta| * |phi| < 11 * B := by
    have h12 := mul_lt_mul'' heta_abs hdelta_abs (abs_nonneg _) (abs_nonneg _)
    have h123 := mul_lt_mul'' h12 hphi_abs (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have h2 : (2 * (k : ℝ) / (2 : ℝ) ^ k) * ((2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2)) *
        (4 / (2 : ℝ) ^ k) = B * ((32 * (k : ℝ) / 3) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
      dsimp [B]; rw [h2n]; field_simp [h2half_pos.ne', h2k_pos.ne']; ring
    have h3 : (32 * (k : ℝ) / 3) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) < 11 := by
      rw [div_lt_iff₀ (mul_pos h2k_pos h2k_pos)]
      have h2k_sq' : 4 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by nlinarith
      nlinarith [hk2_bound, h2k_sq']
    nlinarith [mul_lt_mul_of_pos_left h3 hB_pos]
  have hsum : 3 / 2 + (3 / 2 * |delta| + 3 * (2 : ℝ) ^ (n - 1) * |eta| + 3 * |eta| * |delta| +
      (2 : ℝ) ^ (n - 2) * |phi| + |delta| / 2 * |phi| +
      (2 : ℝ) ^ (n - 1) * |eta| * |phi| + |eta| * |delta| * |phi|) < 36 * B := by linarith
  rwa [show 36 * B = 3 * (2 : ℝ) ^ (n - 2) * (36 / (2 : ℝ) ^ ((k : ℝ) / 2)) by
    dsimp [B]; ring] at hsum

/-- Section 3.3 exponential approximation `\eqref{eq3.14}`: for $k \ge 2$, $n \ge k + 1$, and
$n < 2^{k/2}$ (equivalently $n^2 < 2^k$),
$$\left|L_n^{(k)} - 3 \cdot 2^{n - 2}\right| < 3 \cdot 2^{n - 2} \cdot \frac{36}{2^{k / 2}}.$$ -/
theorem small_n_three_mul_two_pow_approx {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hn_lt : n ^ 2 < 2 ^ k) :
    |(genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)| <
      3 * (2 : ℝ) ^ (n - 2) * (36 / (2 : ℝ) ^ ((k : ℝ) / 2)) := by
  set α := dominantRoot k
  set delta : ℝ := α ^ (n - 1) - (2 : ℝ) ^ (n - 1)
  set eta : ℝ := binetCoeff k α - 1 / 2
  set phi : ℝ := (2 * α - 1) - 3
  have hdelta_abs : |delta| < (2 : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) / 2) :=
    dominantRoot_sub_two_pow_abs_lt hk hn hn_lt
  have heta_abs : |eta| < 2 * (k : ℝ) / (2 : ℝ) ^ k := binetCoeff_sub_half_abs_lt hk
  have hphi_abs : |phi| < 4 / (2 : ℝ) ^ k := by
    have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hlam_lt : 2 - α < 1 / (2 : ℝ) ^ (k - 1) := by
      have h1 := two_mul_one_sub_lt_dominantRoot hk
      have hpow : (2 : ℝ) * (2 : ℝ)⁻¹ ^ k = 1 / (2 : ℝ) ^ (k - 1) := by
        rw [inv_pow, hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]
      linarith
    have hphi_neg : phi < 0 := by dsimp [phi]; linarith [dominantRoot_lt_two hk]
    rw [abs_of_neg hphi_neg]
    have hphi_eq : -phi = 2 * (2 - α) := by dsimp [phi]; ring
    have h2 : 2 * (1 / (2 : ℝ) ^ (k - 1)) = 4 / (2 : ℝ) ^ k := by
      rw [hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]; ring
    linarith [mul_lt_mul_of_pos_left hlam_lt two_pos]
  have herr := abs_genLucas_sub_binet_lt hk (by omega : (2 : ℤ) - k ≤ (n : ℤ))
  have hcast : (genLucas k (n : ℤ) : ℝ) = (genLucasNat k n : ℝ) := by rw [genLucas_natCast]; rfl
  have hzpow : α ^ ((n : ℤ) - 1) = α ^ (n - 1) := by
    rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hcast, hzpow] at herr
  have hsplit : binetCoeff k α * (2 * α - 1) * α ^ (n - 1) - 3 * (2 : ℝ) ^ (n - 2) =
      3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
        (2 : ℝ) ^ (n - 2) * phi + delta / 2 * phi + (2 : ℝ) ^ (n - 1) * eta * phi +
        eta * delta * phi := by
    have ha_pow : α ^ (n - 1) = (2 : ℝ) ^ (n - 1) + delta := by dsimp [delta]; ring
    have hf_eq : binetCoeff k α = 1 / 2 + eta := by dsimp [eta]; ring
    have h2a_eq : 2 * α - 1 = 3 + phi := by dsimp [phi]; ring
    have h2n1 : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    rw [ha_pow, hf_eq, h2a_eq, h2n1]; ring
  have htri : |(genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)| ≤
      |(genLucasNat k n : ℝ) - binetCoeff k α * (2 * α - 1) * α ^ (n - 1)| +
        (3 / 2 * |delta| + 3 * (2 : ℝ) ^ (n - 1) * |eta| + 3 * |eta| * |delta| +
          (2 : ℝ) ^ (n - 2) * |phi| + |delta| / 2 * |phi| + (2 : ℝ) ^ (n - 1) * |eta| * |phi| +
          |eta| * |delta| * |phi|) := by
    calc |(genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)|
        = |((genLucasNat k n : ℝ) - binetCoeff k α * (2 * α - 1) * α ^ (n - 1)) +
            (binetCoeff k α * (2 * α - 1) * α ^ (n - 1) - 3 * (2 : ℝ) ^ (n - 2))| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
          gcongr; rw [hsplit]
          calc |3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
                (2 : ℝ) ^ (n - 2) * phi + delta / 2 * phi +
                (2 : ℝ) ^ (n - 1) * eta * phi + eta * delta * phi|
              ≤ |3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
                  (2 : ℝ) ^ (n - 2) * phi + delta / 2 * phi +
                  (2 : ℝ) ^ (n - 1) * eta * phi| + |eta * delta * phi| := abs_add_le _ _
            _ ≤ |3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
                  (2 : ℝ) ^ (n - 2) * phi + delta / 2 * phi| +
                  |(2 : ℝ) ^ (n - 1) * eta * phi| + |eta * delta * phi| := by
                gcongr; exact abs_add_le _ _
            _ ≤ |3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
                  (2 : ℝ) ^ (n - 2) * phi| + |delta / 2 * phi| +
                  |(2 : ℝ) ^ (n - 1) * eta * phi| + |eta * delta * phi| := by
                gcongr; exact abs_add_le _ _
            _ ≤ |3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta| +
                  |(2 : ℝ) ^ (n - 2) * phi| + |delta / 2 * phi| +
                  |(2 : ℝ) ^ (n - 1) * eta * phi| + |eta * delta * phi| := by
                gcongr; exact abs_add_le _ _
            _ ≤ |3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta| + |3 * eta * delta| +
                  |(2 : ℝ) ^ (n - 2) * phi| + |delta / 2 * phi| +
                  |(2 : ℝ) ^ (n - 1) * eta * phi| + |eta * delta * phi| := by
                gcongr; exact abs_add_le _ _
            _ ≤ |3 / 2 * delta| + |3 * (2 : ℝ) ^ (n - 1) * eta| + |3 * eta * delta| +
                  |(2 : ℝ) ^ (n - 2) * phi| + |delta / 2 * phi| +
                  |(2 : ℝ) ^ (n - 1) * eta * phi| + |eta * delta * phi| := by
                gcongr; exact abs_add_le _ _
            _ = _ := by
                simp only [abs_mul, abs_div, abs_pow,
                  abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
                  abs_of_pos (by norm_num : (0 : ℝ) < 3),
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum := small_n_error_terms_sum_lt hk hn hdelta_abs heta_abs hphi_abs
  linarith

end Papers.arxiv_2311_13047
