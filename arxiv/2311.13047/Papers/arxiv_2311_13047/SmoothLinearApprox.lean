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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Papers.arxiv_2311_13047.BinetError
import Papers.arxiv_2311_13047.UpperBoundN

/-!
# Tightened Linear-in-$n$ Exponential Approximation and 7-Smooth Exponents

This module formalizes the sharpened linear-in-$n$ approximation to $L_n^{(k)}$ near
$3 \cdot 2^{n-2}$ for $k \ge 6$ and $k + 1 \le n \le 2^{k-4}$, the resulting linear-in-$n$ bound on
$|\tau_2|$, and the 7-smooth exponent extraction from Section 4 of Batte and Luca
(`arXiv:2311.13047v1`).

## Main declarations

- `Papers.arxiv_2311_13047.small_n_three_mul_two_pow_approx_linear`:
  $|L_n^{(k)} - 3 \cdot 2^{n-2}| < 3 \cdot 2^{n-2} (6 n / 2^k)$.
- `Papers.arxiv_2311_13047.exp_tau2_eq`,
  `Papers.arxiv_2311_13047.exp_tau2_sub_one_lt_linear`: exact exponential form and linear bound
  for $|e^{\tau_2} - 1|$.
- `Papers.arxiv_2311_13047.abs_tau2_lt_linear`: $|\tau_2| < 12 n / 2^k$.
- `Papers.arxiv_2311_13047.exists_seven_smooth_exps`,
  `Papers.arxiv_2311_13047.seven_smooth_exps_lt`: 7-smooth factorization and exponent bounds.
-/

public section

open Finset

namespace Papers.arxiv_2311_13047

/-! ### 1. Tightened Linear-in-$n$ Exponential Approximation -/

private lemma bernoulli_one_sub_ge {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 - (r : ℝ) * x) * (1 - x) ≤ (1 - x) ^ r * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    nlinarith [mul_nonneg (Nat.cast_nonneg r) (sq_nonneg x), sq_nonneg x]

private lemma two_sub_dominantRoot_lt {k : ℕ} (hk : 2 ≤ k) :
    2 - dominantRoot k < 1 / (2 : ℝ) ^ (k - 1) := by
  have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have h1 := two_mul_one_sub_lt_dominantRoot hk
  have hpow : (2 : ℝ) * (2 : ℝ)⁻¹ ^ k = 1 / (2 : ℝ) ^ (k - 1) := by
    rw [inv_pow, hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]
  linarith

private lemma dominantRoot_sub_two_pow_linear {k n : ℕ} (hk : 6 ≤ k) (hn : k + 1 ≤ n) :
    |dominantRoot k ^ (n - 1) - (2 : ℝ) ^ (n - 1)| <
      (2 : ℝ) ^ (n - 1) * (n : ℝ) / (2 : ℝ) ^ k := by
  set α := dominantRoot k; set lam : ℝ := 2 - α
  have hlam_lt : lam < 1 / (2 : ℝ) ^ (k - 1) := two_sub_dominantRoot_lt (by omega)
  have hlam_half : lam / 2 < 1 / (2 : ℝ) ^ k := by
    have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have h2 : (1 / (2 : ℝ) ^ (k - 1)) / 2 = 1 / (2 : ℝ) ^ k := by
      rw [hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]
    linarith
  have hlam_le1 : lam / 2 ≤ 1 := by
    have h12k : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
    linarith
  have ha_pow_ge : (2 : ℝ) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * (lam / 2)) ≤ α ^ (n - 1) := by
    have ha_eq : α = 2 * (1 - lam / 2) := by dsimp [lam]; ring
    rw [ha_eq, mul_pow]
    exact mul_le_mul_of_nonneg_left (bernoulli_one_sub_ge hlam_le1 (n - 1)) (by positivity)
  have ha_pow_lt : α ^ (n - 1) < (2 : ℝ) ^ (n - 1) :=
    pow_lt_pow_left₀ (dominantRoot_lt_two (by omega)) (dominantRoot_pos (by omega)).le (by omega)
  rw [abs_of_neg (sub_neg.mpr ha_pow_lt), neg_sub]
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn1_lt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
  calc (2 : ℝ) ^ (n - 1) - α ^ (n - 1)
      ≤ (2 : ℝ) ^ (n - 1) * (((n - 1 : ℕ) : ℝ) * (lam / 2)) := by linarith
    _ < (2 : ℝ) ^ (n - 1) * (((n - 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ k)) := by gcongr
    _ < (2 : ℝ) ^ (n - 1) * ((n : ℝ) * (1 / (2 : ℝ) ^ k)) := by gcongr
    _ = (2 : ℝ) ^ (n - 1) * (n : ℝ) / (2 : ℝ) ^ k := by ring

private lemma add_one_le_two_pow_sub_one_six {k : ℕ} (hk : 6 ≤ k) : k + 1 ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
    omega

private lemma binetCoeff_sub_half_abs_lt_linear {k : ℕ} (hk : 6 ≤ k) :
    |binetCoeff k (dominantRoot k) - 1 / 2| < (k : ℝ) / (2 : ℝ) ^ k := by
  set α := dominantRoot k; set lam : ℝ := 2 - α; have hk2 : 2 ≤ k := by omega
  have hlam_pos : 0 < lam := sub_pos.mpr (dominantRoot_lt_two hk2)
  have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hlam_lt : lam < 1 / (2 : ℝ) ^ (k - 1) := two_sub_dominantRoot_lt hk2
  rw [abs_of_pos (sub_pos.mpr (binetCoeff_bounds hk2).1)]
  have hden_pos := two_add_mul_dominantRoot_sub_two_pos hk2
  have hdiff : binetCoeff k α - 1 / 2 =
      ((k : ℝ) - 1) * lam / (2 * (2 + ((k : ℝ) + 1) * (α - 2))) := by
    dsimp [lam]; rw [binetCoeff_def]
    have hne : (2 : ℝ) + ((k : ℝ) + 1) * (α - 2) ≠ 0 := hden_pos.ne'
    field_simp [hne]; ring
  have hden_ge : 2 ≤ 2 * (2 + (k + 1 : ℝ) * (α - 2)) := by
    have hkm : ((k : ℝ) + 1) * lam < 1 := by
      calc ((k : ℝ) + 1) * lam
          < ((k : ℝ) + 1) * (1 / (2 : ℝ) ^ (k - 1)) := by gcongr
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one (pow_pos two_pos (k - 1))]
            exact_mod_cast add_one_le_two_pow_sub_one_six hk
    have h2a : 2 + (k + 1 : ℝ) * (α - 2) = 2 - (k + 1 : ℝ) * lam := by dsimp [lam]; ring
    linarith
  have hlam_2k : lam < 2 / (2 : ℝ) ^ k := by
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ (k - 1) := by
      rw [hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (6 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [hdiff]
  calc ((k : ℝ) - 1) * lam / (2 * (2 + (k + 1 : ℝ) * (α - 2)))
      ≤ ((k : ℝ) - 1) * lam / 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hk1_pos.le hlam_pos.le) (by norm_num) hden_ge
    _ < ((k : ℝ) - 1) * (2 / (2 : ℝ) ^ k) / 2 := by gcongr
    _ = ((k : ℝ) - 1) / (2 : ℝ) ^ k := by ring
    _ < (k : ℝ) / (2 : ℝ) ^ k := div_lt_div_of_pos_right (by linarith) (pow_pos two_pos k)

/-- Tightened linear-in-$n$ exponential approximation: for $k \ge 6$, $k + 1 \le n$, and
$n \le 2^{k - 4}$,
$$\left|L_n^{(k)} - 3 \cdot 2^{n - 2}\right| < 3 \cdot 2^{n - 2} \cdot \frac{6 n}{2^k}.$$ -/
theorem small_n_three_mul_two_pow_approx_linear {k n : ℕ} (hk : 6 ≤ k) (hn : k + 1 ≤ n)
    (hn_le : n ≤ 2 ^ (k - 4)) :
    |(genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)| <
      3 * (2 : ℝ) ^ (n - 2) * (6 * (n : ℝ) / (2 : ℝ) ^ k) := by
  have hk2 : 2 ≤ k := by omega
  set α := dominantRoot k; set delta : ℝ := α ^ (n - 1) - (2 : ℝ) ^ (n - 1)
  set eta : ℝ := binetCoeff k α - 1 / 2; set phi : ℝ := (2 * α - 1) - 3
  have hdelta_abs := dominantRoot_sub_two_pow_linear hk hn
  have heta_abs : |eta| < (n : ℝ) / (2 : ℝ) ^ k :=
    (binetCoeff_sub_half_abs_lt_linear hk).trans
      (div_lt_div_of_pos_right (by exact_mod_cast (by omega : k < n)) (pow_pos two_pos k))
  have hphi_abs : |phi| < 4 / (2 : ℝ) ^ k := by
    have hk_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hlam_lt := two_sub_dominantRoot_lt hk2
    rw [abs_of_neg (by dsimp [phi]; linarith [dominantRoot_lt_two hk2])]
    have hphi_eq : -phi = 2 * (2 - α) := by dsimp [phi]; ring
    have h2 : 2 * (1 / (2 : ℝ) ^ (k - 1)) = 4 / (2 : ℝ) ^ k := by
      rw [hk_pow]; field_simp [pow_ne_zero (k - 1) two_ne_zero]; ring
    linarith [mul_lt_mul_of_pos_left hlam_lt two_pos]
  have herr := abs_genLucas_sub_binet_lt hk2 (by omega : (2 : ℤ) - k ≤ (n : ℤ))
  have hcast : (genLucas k (n : ℤ) : ℝ) = (genLucasNat k n : ℝ) := by rw [genLucas_natCast]; rfl
  have hzpow : α ^ ((n : ℤ) - 1) = α ^ (n - 1) := by
    rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hcast, hzpow] at herr
  have h2n1 : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hsplit : binetCoeff k α * (2 * α - 1) * α ^ (n - 1) - 3 * (2 : ℝ) ^ (n - 2) =
      3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
        (2 : ℝ) ^ (n - 2) * phi + delta / 2 * phi + (2 : ℝ) ^ (n - 1) * eta * phi +
        eta * delta * phi := by
    have ha_pow : α ^ (n - 1) = (2 : ℝ) ^ (n - 1) + delta := by dsimp [delta]; ring
    have hf_eq : binetCoeff k α = 1 / 2 + eta := by dsimp [eta]; ring
    have h2a_eq : 2 * α - 1 = 3 + phi := by dsimp [phi]; ring
    rw [ha_pow, hf_eq, h2a_eq, h2n1]; ring
  have htri : |(genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)| ≤
      |(genLucasNat k n : ℝ) - binetCoeff k α * (2 * α - 1) * α ^ (n - 1)| +
        (3 / 2 * |delta| + 3 * (2 : ℝ) ^ (n - 1) * |eta| + 3 * |eta| * |delta| +
          (2 : ℝ) ^ (n - 2) * |phi| + |delta| / 2 * |phi| + (2 : ℝ) ^ (n - 1) * |eta| * |phi| +
          |eta| * |delta| * |phi|) := by
    have h1 := abs_add_le ((genLucasNat k n : ℝ) - binetCoeff k α * (2 * α - 1) * α ^ (n - 1))
      (binetCoeff k α * (2 * α - 1) * α ^ (n - 1) - 3 * (2 : ℝ) ^ (n - 2))
    rw [show ((genLucasNat k n : ℝ) - binetCoeff k α * (2 * α - 1) * α ^ (n - 1)) +
        (binetCoeff k α * (2 * α - 1) * α ^ (n - 1) - 3 * (2 : ℝ) ^ (n - 2)) =
      (genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2) by ring] at h1
    refine h1.trans (add_le_add_right ?_ _)
    rw [hsplit]
    have ha := abs_add_le (3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
      (2 : ℝ) ^ (n - 2) * phi + delta / 2 * phi + (2 : ℝ) ^ (n - 1) * eta * phi) (eta * delta * phi)
    have hb := abs_add_le (3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
      (2 : ℝ) ^ (n - 2) * phi + delta / 2 * phi) ((2 : ℝ) ^ (n - 1) * eta * phi)
    have hc := abs_add_le (3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta +
      (2 : ℝ) ^ (n - 2) * phi) (delta / 2 * phi)
    have hd := abs_add_le (3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta + 3 * eta * delta)
      ((2 : ℝ) ^ (n - 2) * phi)
    have he := abs_add_le (3 / 2 * delta + 3 * (2 : ℝ) ^ (n - 1) * eta) (3 * eta * delta)
    have hf := abs_add_le (3 / 2 * delta) (3 * (2 : ℝ) ^ (n - 1) * eta)
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      at ha hb hc hd he hf
    linarith
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
  have h2nm2_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := pow_pos two_pos (n - 2)
  have h2nm1_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := pow_pos two_pos (n - 1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast (by omega : 7 ≤ n)
  have h2k_ge64 : (64 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 2 ^ 6 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
  have hn_div_2k : (n : ℝ) / (2 : ℝ) ^ k ≤ 1 / 16 := by
    have hpow : (2 : ℝ) ^ k = 16 * (2 : ℝ) ^ (k - 4) := by
      rw [show k = (k - 4) + 4 by omega, pow_add]; norm_num; ring
    have hn_leR : (n : ℝ) ≤ (2 : ℝ) ^ (k - 4) := by exact_mod_cast hn_le
    rw [div_le_div_iff₀ h2k_pos (by norm_num), hpow]; nlinarith
  have hinv_2k : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) h2k_ge64
  set B : ℝ := 3 * (2 : ℝ) ^ (n - 2) * ((n : ℝ) / (2 : ℝ) ^ k)
  have hB_pos : 0 < B := by positivity
  have ht0 : 3 / 2 ≤ B := by
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : k ≤ n - 1)
    have hmul : (3 / 2 : ℝ) * (2 : ℝ) ^ k ≤ 3 * (2 : ℝ) ^ (n - 2) * (n : ℝ) := by
      have h1 : (3 / 2 : ℝ) * (2 : ℝ) ^ k ≤ 3 / 2 * (2 : ℝ) ^ (n - 1) := by linarith
      rw [h2n1] at h1; nlinarith [h2nm2_pos]
    have hdiv := div_le_div_of_nonneg_right hmul h2k_pos.le
    rw [mul_div_cancel_right₀ _ h2k_pos.ne'] at hdiv
    simpa [B, mul_div_assoc] using hdiv
  have ht1 : 3 / 2 * |delta| < B := by
    have h1 := mul_lt_mul_of_pos_left hdelta_abs (by norm_num : (0 : ℝ) < 3 / 2)
    rwa [show 3 / 2 * ((2 : ℝ) ^ (n - 1) * (n : ℝ) / (2 : ℝ) ^ k) = B by
      dsimp [B]; rw [h2n1]; ring] at h1
  have ht2 : 3 * (2 : ℝ) ^ (n - 1) * |eta| < 2 * B := by
    have h1 := mul_lt_mul_of_pos_left heta_abs (by positivity : 0 < 3 * (2 : ℝ) ^ (n - 1))
    rwa [show 3 * (2 : ℝ) ^ (n - 1) * ((n : ℝ) / (2 : ℝ) ^ k) = 2 * B by
      dsimp [B]; rw [h2n1]; ring] at h1
  have ht3 : 3 * |eta| * |delta| < 1 / 4 * B := by
    have hmul := mul_lt_mul'' heta_abs hdelta_abs (abs_nonneg _) (abs_nonneg _)
    have hid : 3 * (((n : ℝ) / (2 : ℝ) ^ k) * ((2 : ℝ) ^ (n - 1) * (n : ℝ) / (2 : ℝ) ^ k)) =
        2 * B * ((n : ℝ) / (2 : ℝ) ^ k) := by dsimp [B]; rw [h2n1]; ring
    have h2 : 2 * B * ((n : ℝ) / (2 : ℝ) ^ k) ≤ 2 * B * (1 / 16) := by gcongr
    linarith
  have ht4 : (2 : ℝ) ^ (n - 2) * |phi| < 1 / 4 * B := by
    have h1 := mul_lt_mul_of_pos_left hphi_abs h2nm2_pos
    have hid : (2 : ℝ) ^ (n - 2) * (4 / (2 : ℝ) ^ k) * (n : ℝ) = 4 / 3 * B := by dsimp [B]; ring
    have hle : (2 : ℝ) ^ (n - 2) * (4 / (2 : ℝ) ^ k) * 7 ≤ 4 / 3 * B :=
      (mul_le_mul_of_nonneg_left hn7 (by positivity)).trans hid.le
    linarith
  have ht5 : |delta| / 2 * |phi| < 1 / 4 * B := by
    have hmul := mul_lt_mul'' hdelta_abs hphi_abs (abs_nonneg _) (abs_nonneg _)
    have hid : ((2 : ℝ) ^ (n - 1) * (n : ℝ) / (2 : ℝ) ^ k) / 2 * (4 / (2 : ℝ) ^ k) =
        (4 / 3) * B * (1 / (2 : ℝ) ^ k) := by dsimp [B]; rw [h2n1]; ring
    have hle : (4 / 3) * B * (1 / (2 : ℝ) ^ k) ≤ (4 / 3) * B * (1 / 64) := by gcongr
    linarith
  have ht6 : (2 : ℝ) ^ (n - 1) * |eta| * |phi| < 1 / 4 * B := by
    have h1 := mul_lt_mul_of_pos_left
      (mul_lt_mul'' heta_abs hphi_abs (abs_nonneg _) (abs_nonneg _)) h2nm1_pos
    have hid : (2 : ℝ) ^ (n - 1) * (((n : ℝ) / (2 : ℝ) ^ k) * (4 / (2 : ℝ) ^ k)) =
        (8 / 3) * B * (1 / (2 : ℝ) ^ k) := by dsimp [B]; rw [h2n1]; ring
    have hle : (8 / 3) * B * (1 / (2 : ℝ) ^ k) ≤ (8 / 3) * B * (1 / 64) := by gcongr
    linarith
  have ht7 : |eta| * |delta| * |phi| < 1 / 4 * B := by
    have h12 := mul_lt_mul'' heta_abs hdelta_abs (abs_nonneg _) (abs_nonneg _)
    have h123 := mul_lt_mul'' h12 hphi_abs (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have hid : ((n : ℝ) / (2 : ℝ) ^ k) * ((2 : ℝ) ^ (n - 1) * (n : ℝ) / (2 : ℝ) ^ k) *
        (4 / (2 : ℝ) ^ k) = (8 / 3) * B * ((n : ℝ) / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) := by
      dsimp [B]; rw [h2n1]; ring
    have hle : (8 / 3) * B * ((n : ℝ) / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) ≤
        (8 / 3) * B * (1 / 16) * (1 / 64) := by gcongr
    linarith
  have hsum : |(genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)| < 6 * B := by linarith
  rwa [show 6 * B = 3 * (2 : ℝ) ^ (n - 2) * (6 * (n : ℝ) / (2 : ℝ) ^ k) by dsimp [B]; ring] at hsum

/-- Exact exponential identity for the $4$-variable 7-smooth linear form $\tau_2$. -/
theorem exp_tau2_eq {k n a b c d : ℕ} (hn : 2 ≤ n)
    (hfact : genLucasNat k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    Real.exp (((a : ℝ) - n + 2) * Real.log 2 + ((b : ℝ) - 1) * Real.log 3 +
      (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7) =
      (genLucasNat k n : ℝ) / (3 * (2 : ℝ) ^ (n - 2)) := by
  rw [Real.exp_add, Real.exp_add, Real.exp_add]
  have h2 : Real.exp (((a : ℝ) - n + 2) * Real.log 2) = (2 : ℝ) ^ a / (2 : ℝ) ^ (n - 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos]
    have hcast : (a : ℝ) - n + 2 = ((a : ℝ) - ((n - 2 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hn]; ring
    rw [hcast, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
  have h3 : Real.exp (((b : ℝ) - 1) * Real.log 3) = (3 : ℝ) ^ b / 3 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast, Real.rpow_one]
  have h5 : Real.exp ((c : ℝ) * Real.log 5) = (5 : ℝ) ^ c := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5), Real.rpow_natCast]
  have h7 : Real.exp ((d : ℝ) * Real.log 7) = (7 : ℝ) ^ d := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 7), Real.rpow_natCast]
  rw [h2, h3, h5, h7, hfact]; push_cast; field_simp [pow_ne_zero (n - 2) two_ne_zero]

/-- Linear-in-$n$ bound $|e^{\tau_2} - 1| < 6 n / 2^k$ for $k \ge 6$, $k + 1 \le n \le 2^{k-4}$. -/
theorem exp_tau2_sub_one_lt_linear {k n a b c d : ℕ} (hk : 6 ≤ k) (hn : k + 1 ≤ n)
    (hn_le : n ≤ 2 ^ (k - 4)) (hfact : genLucasNat k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    |Real.exp (((a : ℝ) - n + 2) * Real.log 2 + ((b : ℝ) - 1) * Real.log 3 +
      (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7) - 1| < 6 * (n : ℝ) / (2 : ℝ) ^ k := by
  have happrox := small_n_three_mul_two_pow_approx_linear hk hn hn_le
  have hden_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ (n - 2) := by positivity
  rw [exp_tau2_eq (by omega) hfact,
    show (genLucasNat k n : ℝ) / (3 * (2 : ℝ) ^ (n - 2)) - 1 =
      ((genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)) / (3 * (2 : ℝ) ^ (n - 2)) by
      field_simp [hden_pos.ne'],
    abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  linarith

/-- Linear-in-$n$ logarithmic form bound on $\tau_2$: for $k \ge 6$, $k + 1 \le n \le 2^{k-4}$,
and $L_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$,
$$|(a - n + 2) \log 2 + (b - 1) \log 3 + c \log 5 + d \log 7| < \frac{12 n}{2^k}.$$ -/
theorem abs_tau2_lt_linear {k n a b c d : ℕ} (hk : 6 ≤ k) (hn : k + 1 ≤ n)
    (hn_le : n ≤ 2 ^ (k - 4)) (hfact : genLucasNat k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    |((a : ℝ) - n + 2) * Real.log 2 + ((b : ℝ) - 1) * Real.log 3 +
      (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7| < 12 * (n : ℝ) / (2 : ℝ) ^ k := by
  set τ₂ : ℝ := ((a : ℝ) - n + 2) * Real.log 2 + ((b : ℝ) - 1) * Real.log 3 +
    (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7
  have hexp_sub := exp_tau2_sub_one_lt_linear hk hn hn_le hfact
  change |Real.exp τ₂ - 1| < _ at hexp_sub
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
  have h6n_lt_half : 6 * (n : ℝ) / (2 : ℝ) ^ k < 1 / 2 := by
    have hpow : (2 : ℝ) ^ k = 16 * (2 : ℝ) ^ (k - 4) := by
      rw [show k = (k - 4) + 4 by omega, pow_add]; norm_num; ring
    have hn_leR : (n : ℝ) ≤ (2 : ℝ) ^ (k - 4) := by exact_mod_cast hn_le
    rw [div_lt_div_iff₀ h2k_pos (by norm_num), hpow]
    have hpos_km4 : (0 : ℝ) < (2 : ℝ) ^ (k - 4) := pow_pos two_pos (k - 4)
    nlinarith
  have hexp_half : |Real.exp τ₂ - 1| < 1 / 2 := hexp_sub.trans h6n_lt_half
  rcases le_or_gt 0 τ₂ with hpos | hneg
  · have h1 : τ₂ ≤ Real.exp τ₂ - 1 := by linarith [Real.add_one_le_exp τ₂]
    rw [abs_of_nonneg hpos]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hpos))] at hexp_sub
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith [div_lt_div_of_pos_right (by linarith : 6 * (n : ℝ) < 12 * (n : ℝ)) h2k_pos]
  · have hlt : Real.exp τ₂ - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg)
    rw [abs_of_neg hneg]; rw [abs_of_neg hlt] at hexp_sub hexp_half
    have hexp_neg_lt2 : Real.exp (-τ₂) < 2 := by
      rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos τ₂)).mpr (by linarith)
    have h1 : -τ₂ ≤ Real.exp (-τ₂) - 1 := by linarith [Real.add_one_le_exp (-τ₂)]
    have h2 : Real.exp (-τ₂) - 1 = Real.exp (-τ₂) * (1 - Real.exp τ₂) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos τ₂).ne']
    have h4 : Real.exp (-τ₂) * (1 - Real.exp τ₂) < 2 * (6 * (n : ℝ) / (2 : ℝ) ^ k) :=
      mul_lt_mul'' hexp_neg_lt2 (by linarith) (Real.exp_pos _).le (by linarith)
    linarith [show 2 * (6 * (n : ℝ) / (2 : ℝ) ^ k) = 12 * (n : ℝ) / (2 : ℝ) ^ k by ring]

/-! ### 2. 7-Smooth Prime Factorization Exponents -/

/-- If `m ≠ 0` and $P(m) \le 7$, then $m = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ for some
$a, b, c, d \in \mathbb{N}$. -/
theorem exists_seven_smooth_exps {m : ℕ} (hm : m ≠ 0) (hp : largestPrimeFactorNat m ≤ 7) :
    ∃ a b c d : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  have hle : largestPrimeFactorNat m ≤ Nat.nth Nat.Prime (4 - 1) := by
    rwa [show 4 - 1 = 3 by rfl, Nat.nth_prime_three_eq_seven]
  obtain ⟨β, hprod⟩ := (prime_factorization_eq_prod_nth_prime hm (by decide : 1 ≤ 4)).mp hle
  refine ⟨β 0, β 1, β 2, β 3, ?_⟩
  rw [hprod, Fin.prod_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  have h3 : Nat.nth Nat.Prime (3 : Fin 4).1 = 7 := by
    change Nat.nth Nat.Prime 3 = 7; exact Nat.nth_prime_three_eq_seven
  rw [h3]

/-- Upper bounds $a, b, c, d < n + 1$ on the 7-smooth exponents of $L_n^{(k)}$. -/
theorem seven_smooth_exps_lt {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n)
    (hfact : genLucasNat k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    a < n + 1 ∧ b < n + 1 ∧ c < n + 1 ∧ d < n + 1 :=
  ⟨prime_pow_exponent_lt hk hn Nat.prime_two
      (hfact ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _),
   prime_pow_exponent_lt hk hn Nat.prime_three
      (hfact ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _),
   prime_pow_exponent_lt hk hn Nat.prime_five
      (hfact ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
   prime_pow_exponent_lt hk hn (by decide : Nat.Prime 7)
      (hfact ▸ dvd_mul_left _ _)⟩

end Papers.arxiv_2311_13047
