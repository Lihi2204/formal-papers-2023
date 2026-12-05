module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Hemant Bhate, Subhash Kendre,
   "Ramanujan Theta Function Identities and Quadratic Numbers", arXiv:2301.08879,
   https://arxiv.org/abs/2301.08879v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08879.FunctionalIdentities
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generating Functions for Quadratic and Polygonal Numbers

This module formalizes Section 5 (first part) of Masal, Bhate, and Kendre (`arXiv:2301.08879`),
proving Lemma `sn1` (the generating function for quadratic numbers `q ^ (k₁ m² + k₂ m)`), the
direct derivation from `corollary_r4_one` on `(0, 1)`, the theta-shift remark following Lemma `sn1`,
and items (1)–(4) of Corollary `R5` (triangular, square, pentagonal, and hexagonal numbers).

## Main declarations

* `Papers.arxiv_2301_08879.norm_cpow_lt_one_of_pos`,
  `Papers.arxiv_2301_08879.multipliable_one_sub_mul_pow`,
  `Papers.arxiv_2301_08879.qPochhammerInf_eq_tprod`,
  `Papers.arxiv_2301_08879.qPochhammerInf_mul_qPochhammerInf_eq_tprod`: `q`-Pochhammer infinite
  product conversion lemmas.
* `Papers.arxiv_2301_08879.lemma_sn1`: Lemma `sn1` on `ℂ` for all `q ≠ 0` and `k₁, k₂ : ℂ` with
  `‖q ^ (k₁ / 2)‖ < 1`.
* `Papers.arxiv_2301_08879.lemma_sn1_from_corollary_r4`: derivation of Lemma `sn1` directly from
  `corollary_r4_one` for positive real `0 < q < 1` and `0 < k₁`.
* `Papers.arxiv_2301_08879.remark_sn1_shifted_theta`: shift transformation expression of
  `lemma_sn1` using `ramanujanTheta_shift`.
* `Papers.arxiv_2301_08879.corollary_R5_triangular`,
  `Papers.arxiv_2301_08879.corollary_R5_square`,
  `Papers.arxiv_2301_08879.corollary_R5_pentagonal`,
  `Papers.arxiv_2301_08879.corollary_R5_hexagonal`: items (1)–(4) of Corollary `R5`.

## Source correspondence

* Section 5 (`Ramanujan_Theta.tex`): Lemma `sn1` (`lemma_sn1`, `lemma_sn1_from_corollary_r4`),
  Remark following Lemma `sn1` (`remark_sn1_shifted_theta`), and Corollary `R5`(1)–(4)
  (`corollary_R5_triangular`, `corollary_R5_square`, `corollary_R5_pentagonal`,
  `corollary_R5_hexagonal`).

## Formalization Notes

None. (In Corollary `R5`(1), the source prints an unmatched closing parenthesis on the last
product and implicitly assumes `q ≠ 0` so negative fractional powers `q ^ (-1/8)` are defined.)
-/

@[expose] public section

namespace Papers.arxiv_2301_08879

/-! ### Complex power and q-Pochhammer infinite product helpers -/

/-- For `q ≠ 0` with `‖q‖ < 1` and any positive real `r`, `‖q ^ (r : ℂ)‖ < 1`. -/
theorem norm_cpow_lt_one_of_pos {q : ℂ} (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1) {r : ℝ} (hr : 0 < r) :
    ‖q ^ (r : ℂ)‖ < 1 := by
  rw [Complex.cpow_def_of_ne_zero hq₀, Complex.norm_exp, Complex.mul_re,
    Complex.log_re, Complex.ofReal_re, Complex.log_im, Complex.ofReal_im,
    mul_zero, sub_zero, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr hq₀) hq₁) hr

/-- For `‖q‖ < 1` and any `a : ℂ`, `k ↦ 1 - a * q ^ k` is multipliable over `ℕ`. -/
theorem multipliable_one_sub_mul_pow {a q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun k : ℕ ↦ 1 - a * q ^ k := by
  have hs : Summable fun k : ℕ ↦ ‖-(a * q ^ k)‖ := by
    simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hs

/-- Full `ℕ`-indexed infinite product form of `TauCeti.qPochhammerInf a q` for `‖q‖ < 1`. -/
theorem qPochhammerInf_eq_tprod {a q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q = ∏' k : ℕ, (1 - a * q ^ k) := by
  have hf1 : Multipliable fun k : ℕ ↦ 1 - a * q ^ (k + 1) := by
    simpa only [pow_succ', ← mul_assoc] using multipliable_one_sub_mul_pow (a := a * q) hq
  rw [tprod_eq_zero_mul' hf1, pow_zero, mul_one, TauCeti.qPochhammerInf_def]
  congr 1
  exact tprod_congr fun n ↦ by rw [mul_comm a]

/-- Paired `ℕ`-indexed infinite product for
`TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf b q` when `‖q‖ < 1`. -/
theorem qPochhammerInf_mul_qPochhammerInf_eq_tprod {a b q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf b q =
      ∏' k : ℕ, (1 - a * q ^ k) * (1 - b * q ^ k) := by
  rw [qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq,
    ← (multipliable_one_sub_mul_pow (a := a) hq).tprod_mul
      (multipliable_one_sub_mul_pow (a := b) hq)]

private lemma cpow_mul_cpow_natPow {q : ℂ} (hq₀ : q ≠ 0) (c d : ℂ) (k : ℕ) :
    q ^ c * (q ^ d) ^ k = q ^ (c + d * k) := by
  rw [Complex.cpow_def_of_ne_zero hq₀, Complex.cpow_def_of_ne_zero hq₀,
    ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hq₀]
  congr 1; ring

private lemma cpow_natPow_succ {q : ℂ} (hq₀ : q ≠ 0) (d : ℂ) (k : ℕ) :
    (q ^ d) ^ (k + 1) = q ^ (d * ((k + 1 : ℕ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero hq₀, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hq₀]
  congr 1; ring

private lemma qPochhammerInf_base_eq_tprod {q : ℂ} (hq₀ : q ≠ 0) {d : ℂ} (hd : ‖q ^ d‖ < 1) :
    TauCeti.qPochhammerInf (q ^ d) (q ^ d) = ∏' k : ℕ, (1 - q ^ (d * ((k + 1 : ℕ) : ℂ))) := by
  rw [qPochhammerInf_eq_tprod hd]
  refine tprod_congr fun k ↦ ?_
  rw [← pow_succ', cpow_natPow_succ hq₀ d k]

private lemma qPochhammerInf_pair_cpow_eq_tprod {q : ℂ} (hq₀ : q ≠ 0) (s : ℂ) (c₁ c₂ d : ℂ)
    (hd : ‖q ^ d‖ < 1) :
    TauCeti.qPochhammerInf (s * q ^ c₁) (q ^ d) * TauCeti.qPochhammerInf (s * q ^ c₂) (q ^ d) =
      ∏' k : ℕ, (1 - s * q ^ (c₁ + d * k)) * (1 - s * q ^ (c₂ + d * k)) := by
  rw [qPochhammerInf_mul_qPochhammerInf_eq_tprod hd]
  refine tprod_congr fun k ↦ ?_
  rw [mul_assoc s (q ^ c₁), mul_assoc s (q ^ c₂), cpow_mul_cpow_natPow hq₀ c₁ d k,
    cpow_mul_cpow_natPow hq₀ c₂ d k]

/-! ### Lemma sn1: Generating function for quadratic numbers -/

private lemma quad_even_pos_nonneg (m : ℤ) : 0 ≤ 2 * m ^ 2 + m := by
  rcases le_or_gt 0 m with hm | hm
  · positivity
  · nlinarith

private lemma quad_even_neg_nonneg (m : ℤ) : 0 ≤ 2 * m ^ 2 - m := by
  rcases le_or_gt 0 m with hm | hm
  · nlinarith
  · nlinarith

private lemma quad_odd_pos_nonneg (m : ℤ) : 0 ≤ 2 * m ^ 2 + 3 * m + 1 := by
  rcases le_or_gt 0 m with hm | hm
  · positivity
  · have hm1 : m ≤ -1 := by omega
    nlinarith

private lemma quad_odd_neg_nonneg (m : ℤ) : 0 ≤ 2 * m ^ 2 + m := by
  rcases le_or_gt 0 m with hm | hm
  · positivity
  · have hm1 : m ≤ -1 := by omega
    nlinarith

private lemma ramanujanTheta_cpow_even_term {q k₁ k₂ : ℂ} (hq₀ : q ≠ 0) (m : ℤ) :
    (q ^ ((k₁ + 2 * k₂) / 4)) ^ ((m * 2) * (m * 2 + 1) / 2).toNat *
        (q ^ ((k₁ - 2 * k₂) / 4)) ^ ((m * 2) * (m * 2 - 1) / 2).toNat =
      q ^ (k₁ * (m : ℂ) ^ 2 + k₂ * (m : ℂ)) := by
  have hd1 : (m * 2) * (m * 2 + 1) / 2 = 2 * m ^ 2 + m := by
    rw [show (m * 2) * (m * 2 + 1) = 2 * (2 * m ^ 2 + m) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have hd2 : (m * 2) * (m * 2 - 1) / 2 = 2 * m ^ 2 - m := by
    rw [show (m * 2) * (m * 2 - 1) = 2 * (2 * m ^ 2 - m) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have he1 : (((m * 2) * (m * 2 + 1) / 2).toNat : ℂ) = 2 * (m : ℂ) ^ 2 + (m : ℂ) := by
    rw [hd1]
    exact_mod_cast Int.toNat_of_nonneg (quad_even_pos_nonneg m)
  have he2 : (((m * 2) * (m * 2 - 1) / 2).toNat : ℂ) = 2 * (m : ℂ) ^ 2 - (m : ℂ) := by
    rw [hd2]
    exact_mod_cast Int.toNat_of_nonneg (quad_even_neg_nonneg m)
  rw [Complex.cpow_def_of_ne_zero hq₀, Complex.cpow_def_of_ne_zero hq₀,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero hq₀]
  congr 1
  rw [he1, he2]
  ring

/-- Lemma `sn1` (Section 5 of `arXiv:2301.08879`): generating function for the quadratic numbers
`k₁ m² + k₂ m`, valid for all `q, k₁, k₂ : ℂ` with `q ≠ 0` and `‖q ^ (k₁ / 2)‖ < 1`:
`∑' m : ℤ, q ^ (k₁ m² + k₂ m) =`
`((q^{(k₁+2k₂)/4}, q^{(k₁-2k₂)/4}, q^{k₁/2} : q^{k₁/2})_∞ +`
` (-q^{(k₁+2k₂)/4}, -q^{(k₁-2k₂)/4}, q^{k₁/2} : q^{k₁/2})_∞) / 2`. -/
theorem lemma_sn1 {q k₁ k₂ : ℂ} (hq₀ : q ≠ 0) (hk₁ : ‖q ^ (k₁ / 2)‖ < 1) :
    ∑' m : ℤ, q ^ (k₁ * (m : ℂ) ^ 2 + k₂ * (m : ℂ)) =
      (TauCeti.qPochhammerInf (q ^ ((k₁ + 2 * k₂) / 4)) (q ^ (k₁ / 2)) *
          TauCeti.qPochhammerInf (q ^ ((k₁ - 2 * k₂) / 4)) (q ^ (k₁ / 2)) *
          TauCeti.qPochhammerInf (q ^ (k₁ / 2)) (q ^ (k₁ / 2)) +
        TauCeti.qPochhammerInf (-q ^ ((k₁ + 2 * k₂) / 4)) (q ^ (k₁ / 2)) *
          TauCeti.qPochhammerInf (-q ^ ((k₁ - 2 * k₂) / 4)) (q ^ (k₁ / 2)) *
          TauCeti.qPochhammerInf (q ^ (k₁ / 2)) (q ^ (k₁ / 2))) / 2 := by
  let A : ℂ := q ^ ((k₁ + 2 * k₂) / 4)
  let B : ℂ := q ^ ((k₁ - 2 * k₂) / 4)
  have hAB : A * B = q ^ (k₁ / 2) := by
    dsimp [A, B]
    rw [← Complex.cpow_add _ _ hq₀]
    congr 1; ring
  have hAB_norm : ‖A * B‖ < 1 := by rwa [hAB]
  have hneg_norm : ‖(-A) * (-B)‖ < 1 := by simpa only [neg_mul_neg] using hAB_norm
  let g : ℤ → ℂ := fun n ↦ A ^ (n * (n + 1) / 2).toNat * B ^ (n * (n - 1) / 2).toNat
  let g' : ℤ → ℂ := fun n ↦ (-A) ^ (n * (n + 1) / 2).toNat * (-B) ^ (n * (n - 1) / 2).toNat
  have hg_sum : Summable g := summable_ramanujanTheta hAB_norm
  have hg'_sum : Summable g' := summable_ramanujanTheta hneg_norm
  have hsplit := TauCeti.tsum_int_eq_sum_fin_tsum hg_sum 2
  have hsplit' := TauCeti.tsum_int_eq_sum_fin_tsum hg'_sum 2
  rw [Fin.sum_univ_two] at hsplit hsplit'
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one,
    Nat.cast_ofNat] at hsplit hsplit'
  have hg_even (m : ℤ) : g' (m * 2) = g (m * 2) := by
    dsimp [g, g']
    rw [neg_eq_neg_one_mul A, neg_eq_neg_one_mul B, mul_pow, mul_pow]
    have hmul :
        (-1 : ℂ) ^ ((m * 2) * (m * 2 + 1) / 2).toNat * A ^ ((m * 2) * (m * 2 + 1) / 2).toNat *
            ((-1 : ℂ) ^ ((m * 2) * (m * 2 - 1) / 2).toNat *
              B ^ ((m * 2) * (m * 2 - 1) / 2).toNat) =
          (-1 : ℂ) ^ (((m * 2) * (m * 2 + 1) / 2).toNat + ((m * 2) * (m * 2 - 1) / 2).toNat) *
            (A ^ ((m * 2) * (m * 2 + 1) / 2).toNat * B ^ ((m * 2) * (m * 2 - 1) / 2).toNat) := by
      rw [pow_add]; ring
    have hd1 : (m * 2) * (m * 2 + 1) / 2 = 2 * m ^ 2 + m := by
      rw [show (m * 2) * (m * 2 + 1) = 2 * (2 * m ^ 2 + m) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
    have hd2 : (m * 2) * (m * 2 - 1) / 2 = 2 * m ^ 2 - m := by
      rw [show (m * 2) * (m * 2 - 1) = 2 * (2 * m ^ 2 - m) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
    have heven :
        Even (((m * 2) * (m * 2 + 1) / 2).toNat + ((m * 2) * (m * 2 - 1) / 2).toNat) := by
      rw [← Int.even_natCast]
      push_cast
      rw [hd1, hd2, Int.toNat_of_nonneg (quad_even_pos_nonneg m),
        Int.toNat_of_nonneg (quad_even_neg_nonneg m)]
      exact ⟨2 * m ^ 2, by ring⟩
    rw [hmul, heven.neg_one_pow, one_mul]
  have hg_odd (m : ℤ) : g' (m * 2 + 1) = -g (m * 2 + 1) := by
    dsimp [g, g']
    rw [neg_eq_neg_one_mul A, neg_eq_neg_one_mul B, mul_pow, mul_pow]
    have hmul :
        (-1 : ℂ) ^ ((m * 2 + 1) * (m * 2 + 1 + 1) / 2).toNat *
              A ^ ((m * 2 + 1) * (m * 2 + 1 + 1) / 2).toNat *
            ((-1 : ℂ) ^ ((m * 2 + 1) * (m * 2 + 1 - 1) / 2).toNat *
              B ^ ((m * 2 + 1) * (m * 2 + 1 - 1) / 2).toNat) =
          (-1 : ℂ) ^
              (((m * 2 + 1) * (m * 2 + 1 + 1) / 2).toNat +
                ((m * 2 + 1) * (m * 2 + 1 - 1) / 2).toNat) *
            (A ^ ((m * 2 + 1) * (m * 2 + 1 + 1) / 2).toNat *
              B ^ ((m * 2 + 1) * (m * 2 + 1 - 1) / 2).toNat) := by
      rw [pow_add]; ring
    have hd1 : (m * 2 + 1) * (m * 2 + 1 + 1) / 2 = 2 * m ^ 2 + 3 * m + 1 := by
      rw [show (m * 2 + 1) * (m * 2 + 1 + 1) = 2 * (2 * m ^ 2 + 3 * m + 1) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
    have hd2 : (m * 2 + 1) * (m * 2 + 1 - 1) / 2 = 2 * m ^ 2 + m := by
      rw [show (m * 2 + 1) * (m * 2 + 1 - 1) = 2 * (2 * m ^ 2 + m) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
    have hodd :
        Odd (((m * 2 + 1) * (m * 2 + 1 + 1) / 2).toNat +
          ((m * 2 + 1) * (m * 2 + 1 - 1) / 2).toNat) := by
      rw [← Int.odd_natCast]
      push_cast
      rw [hd1, hd2, Int.toNat_of_nonneg (quad_odd_pos_nonneg m),
        Int.toNat_of_nonneg (quad_odd_neg_nonneg m)]
      exact ⟨2 * m ^ 2 + 2 * m, by ring⟩
    rw [hmul, hodd.neg_one_pow, neg_one_mul]
  have hsum_even : (∑' m : ℤ, g (m * 2)) = ∑' m : ℤ, q ^ (k₁ * (m : ℂ) ^ 2 + k₂ * (m : ℂ)) :=
    tsum_congr fun m ↦ ramanujanTheta_cpow_even_term hq₀ m
  have hadd :
      ramanujanTheta A B + ramanujanTheta (-A) (-B) =
        2 * ∑' m : ℤ, q ^ (k₁ * (m : ℂ) ^ 2 + k₂ * (m : ℂ)) := by
    change (∑' n : ℤ, g n) + (∑' n : ℤ, g' n) = _
    rw [hsplit, hsplit', tsum_congr hg_even, tsum_congr hg_odd, tsum_neg, hsum_even]
    ring
  have hjtp1 := ramanujanTheta_eq_qPochhammerInf hAB_norm
  have hjtp2 := ramanujanTheta_eq_qPochhammerInf hneg_norm
  rw [hAB] at hjtp1
  rw [neg_mul_neg, hAB, neg_neg, neg_neg] at hjtp2
  rw [hjtp1, hjtp2] at hadd
  linear_combination -hadd / 2

/-- Direct derivation of Lemma `sn1` from `corollary_r4_one` for positive real `0 < q < 1` and
`0 < k₁`, matching the substitution `x = -τ`, `a = q^{k₁ + 2k₂ + 4}`, `b = q^{k₁ - 2k₂ - 4}`
with `q = e^{π i τ}` in the paper's proof. -/
theorem lemma_sn1_from_corollary_r4 {q k₁ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hk₁ : 0 < k₁)
    (k₂ : ℝ) :
    4 * ∑' m : ℤ, (q : ℂ) ^ ((k₁ * (m : ℝ) ^ 2 + k₂ * m : ℝ) : ℂ) =
      2 * (TauCeti.qPochhammerInf ((q : ℂ) ^ (((k₁ + 2 * k₂) / 4 : ℝ) : ℂ))
              ((q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ)) *
            TauCeti.qPochhammerInf ((q : ℂ) ^ (((k₁ - 2 * k₂) / 4 : ℝ) : ℂ))
              ((q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ)) *
            TauCeti.qPochhammerInf ((q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ))
              ((q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ)) +
          TauCeti.qPochhammerInf (-(q : ℂ) ^ (((k₁ + 2 * k₂) / 4 : ℝ) : ℂ))
              ((q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ)) *
            TauCeti.qPochhammerInf (-(q : ℂ) ^ (((k₁ - 2 * k₂) / 4 : ℝ) : ℂ))
              ((q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ)) *
            TauCeti.qPochhammerInf ((q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ))
              ((q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ))) := by
  let a : ℂ := (q : ℂ) ^ ((k₁ + 2 * k₂ + 4 : ℝ) : ℂ)
  let b : ℂ := (q : ℂ) ^ ((k₁ - 2 * k₂ - 4 : ℝ) : ℂ)
  let x : ℂ := ((Real.log q / Real.pi : ℝ) : ℂ) * Complex.I
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀.ne'
  have hab_eq : a * b = (q : ℂ) ^ ((2 * k₁ : ℝ) : ℂ) := by
    dsimp [a, b]
    rw [← Complex.cpow_add _ _ hqc]
    congr 1; push_cast; ring
  have hab : ‖a * b‖ < 1 := by
    rw [hab_eq]
    exact norm_cpow_lt_one_of_pos hqc
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq₀] using hq₁) (by linarith)
  have hr4 := corollary_r4_one hab x
  have ha14 : a ^ (1 / 4 : ℂ) = (q : ℂ) ^ (((k₁ + 2 * k₂ + 4) / 4 : ℝ) : ℂ) := by
    dsimp [a]
    rw [← Complex.ofReal_cpow hq₀.le, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (Real.rpow_pos_of_pos hq₀ _).le, ← Real.rpow_mul hq₀.le,
      ← Complex.ofReal_cpow hq₀.le]
    congr 2; ring
  have hb14 : b ^ (1 / 4 : ℂ) = (q : ℂ) ^ (((k₁ - 2 * k₂ - 4) / 4 : ℝ) : ℂ) := by
    dsimp [b]
    rw [← Complex.ofReal_cpow hq₀.le, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (Real.rpow_pos_of_pos hq₀ _).le, ← Real.rpow_mul hq₀.le,
      ← Complex.ofReal_cpow hq₀.le]
    congr 2; ring
  have hpow_r (c : ℝ) (r : ℝ) :
      ((q : ℂ) ^ (c : ℂ)) ^ (r : ℂ) = (q : ℂ) ^ ((c * r : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hq₀.le, ← Complex.ofReal_cpow (Real.rpow_pos_of_pos hq₀ _).le,
      ← Real.rpow_mul hq₀.le, ← Complex.ofReal_cpow hq₀.le]
  have hexp_r (r : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * x) = (q : ℂ) ^ (((-2 * r : ℝ) : ℂ)) := by
    dsimp [x]
    have harg :
        2 * Real.pi * Complex.I * (r : ℂ) * (((Real.log q / Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.log (q : ℂ) * ((-2 * r : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      rw [Complex.ofReal_log hq₀.le]
      calc 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) *
              ((Complex.log (q : ℂ) / Real.pi) * Complex.I)
          = 2 * ((Real.pi : ℂ) / Real.pi) * Complex.I ^ 2 * (r : ℂ) * Complex.log (q : ℂ) := by
            ring
        _ = 2 * 1 * (-1) * (r : ℂ) * Complex.log (q : ℂ) := by
            rw [div_self hpi, Complex.I_sq]
        _ = Complex.log (q : ℂ) * (-2 * (r : ℂ)) := by ring
    rw [harg, Complex.cpow_def_of_ne_zero hqc]
  have hlhs_eq :
      4 * ramanujanThetaChar 0 0 2 a b x =
        4 * ∑' m : ℤ, (q : ℂ) ^ ((k₁ * (m : ℝ) ^ 2 + k₂ * m : ℝ) : ℂ) := by
    congr 1
    rw [ramanujanThetaChar_def]
    refine tsum_congr fun m ↦ ?_
    dsimp [a, b]
    rw [hpow_r, hpow_r, show (((m : ℝ) + 0 : ℝ) : ℂ) = ((m : ℝ) : ℂ) by simp,
      show x + 0 = x by exact add_zero x, hexp_r (m : ℝ), ← Complex.cpow_add _ _ hqc,
      ← Complex.cpow_add _ _ hqc]
    congr 1
    push_cast
    ring
  let A : ℂ := (q : ℂ) ^ (((k₁ + 2 * k₂) / 4 : ℝ) : ℂ)
  let B : ℂ := (q : ℂ) ^ (((k₁ - 2 * k₂) / 4 : ℝ) : ℂ)
  have hrhs_term (m : ℤ) :
      ((a ^ (1 / 4 : ℂ)) ^ ((((m : ℝ) + 0) * ((m : ℝ) + 0 + 1 / 1) / 2 : ℝ) : ℂ) : ℂ) *
          ((b ^ (1 / 4 : ℂ)) ^ ((((m : ℝ) + 0) * ((m : ℝ) + 0 - 1 / 1) / 2 : ℝ) : ℂ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) + 0 : ℝ) : ℂ) * (x / 2)) =
        A ^ (m * (m + 1) / 2).toNat * B ^ (m * (m - 1) / 2).toNat := by
    rw [ha14, hb14, hpow_r, hpow_r, add_zero, show (1 / (1 : ℝ) : ℝ) = 1 by norm_num]
    have hexp_half :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x / 2)) =
          (q : ℂ) ^ (((-(m : ℝ) : ℝ) : ℂ)) := by
      rw [show 2 * Real.pi * Complex.I * (m : ℂ) * (x / 2) =
          2 * Real.pi * Complex.I * (((m : ℝ) / 2 : ℝ) : ℂ) * x by push_cast; ring, hexp_r]
      congr 2; ring
    have he1 :
        ((m * (m + 1) / 2).toNat : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have hm1 : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg (by
        rcases le_or_gt 0 m with hm | hm
        · exact mul_nonneg hm (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos hm.le (by omega)) (by decide)
      have hd : (2 : ℤ) * (m * (m + 1) / 2) = m * (m + 1) :=
        Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self m))
      have hz : ((m * (m + 1) / 2).toNat : ℤ) = m * (m + 1) / 2 := Int.toNat_of_nonneg hm1
      have hc : (2 : ℝ) * ((m * (m + 1) / 2).toNat : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
        have hzi : (2 : ℤ) * ((m * (m + 1) / 2).toNat : ℤ) = m * (m + 1) := by
          rw [hz]; exact hd
        exact_mod_cast hzi
      linarith
    have he2 :
        ((m * (m - 1) / 2).toNat : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      have hm2 : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg (by
        rcases le_or_gt 1 m with hm | hm
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by decide)
      have hd : (2 : ℤ) * (m * (m - 1) / 2) = m * (m - 1) :=
        Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))
      have hz : ((m * (m - 1) / 2).toNat : ℤ) = m * (m - 1) / 2 := Int.toNat_of_nonneg hm2
      have hc : (2 : ℝ) * ((m * (m - 1) / 2).toNat : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hzi : (2 : ℤ) * ((m * (m - 1) / 2).toNat : ℤ) = m * (m - 1) := by
          rw [hz]; exact hd
        exact_mod_cast hzi
      linarith
    rw [Complex.ofReal_intCast, ← he1, ← he2]
    dsimp [A, B]
    rw [hexp_half, ← Complex.cpow_add _ _ hqc, ← Complex.cpow_add _ _ hqc]
    have hA_pow :
        ((q : ℂ) ^ (((k₁ + 2 * k₂) / 4 : ℝ) : ℂ)) ^ (m * (m + 1) / 2).toNat =
          (q : ℂ) ^ ((((k₁ + 2 * k₂) / 4 * ((m * (m + 1) / 2).toNat : ℝ) : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hqc, Complex.cpow_def_of_ne_zero hqc,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hB_pow :
        ((q : ℂ) ^ (((k₁ - 2 * k₂) / 4 : ℝ) : ℂ)) ^ (m * (m - 1) / 2).toNat =
          (q : ℂ) ^ ((((k₁ - 2 * k₂) / 4 * ((m * (m - 1) / 2).toNat : ℝ) : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hqc, Complex.cpow_def_of_ne_zero hqc,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have he1c : ((m * (m + 1) / 2).toNat : ℂ) = (m : ℂ) * ((m : ℂ) + 1) / 2 := by
      exact_mod_cast he1
    have he2c : ((m * (m - 1) / 2).toNat : ℂ) = (m : ℂ) * ((m : ℂ) - 1) / 2 := by
      exact_mod_cast he2
    rw [hA_pow, hB_pow, ← Complex.cpow_add _ _ hqc]
    congr 1
    push_cast
    rw [he1c, he2c]
    ring
  have hf0 : ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) =
      ramanujanTheta A B := by
    rw [ramanujanThetaChar_def, ramanujanTheta_def]
    refine tsum_congr fun m ↦ ?_
    have ht := hrhs_term m
    simpa only [Complex.ofReal_zero, add_zero] using ht
  have hpm_sign (m : ℤ) (s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) :
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) + 0 : ℝ) : ℂ) * (x / 2 + (s : ℂ))) =
        (-1 : ℂ) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) + 0 : ℝ) : ℂ) * (x / 2)) := by
    rw [add_zero, mul_add, Complex.exp_add, mul_comm _ (Complex.exp _)]
    congr 1
    rcases hs with rfl | rfl
    · rw [show 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
          (m : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    · rw [show 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * ((-(1 / 2) : ℝ) : ℂ) =
          ((-m : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hf_half (s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) :
      ramanujanThetaChar 0 s 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) =
        ramanujanTheta (-A) (-B) := by
    rw [ramanujanThetaChar_def, ramanujanTheta_def]
    refine tsum_congr fun m ↦ ?_
    rw [hpm_sign m s hs]
    have hmul :
        ((a ^ (1 / 4 : ℂ)) ^ ((((m : ℝ) + 0) * ((m : ℝ) + 0 + 1 / 1) / 2 : ℝ) : ℂ) : ℂ) *
            ((b ^ (1 / 4 : ℂ)) ^ ((((m : ℝ) + 0) * ((m : ℝ) + 0 - 1 / 1) / 2 : ℝ) : ℂ) : ℂ) *
            ((-1 : ℂ) ^ m *
              Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) + 0 : ℝ) : ℂ) * (x / 2))) =
          (-1 : ℂ) ^ m * (A ^ (m * (m + 1) / 2).toNat * B ^ (m * (m - 1) / 2).toNat) := by
      have ht := hrhs_term m
      linear_combination (-1 : ℂ) ^ m * ht
    simp only [add_zero] at hmul ⊢
    rw [hmul, neg_eq_neg_one_mul A, neg_eq_neg_one_mul B, mul_pow, mul_pow]
    have hpow_neg :
        (-1 : ℂ) ^ (m * (m + 1) / 2).toNat * A ^ (m * (m + 1) / 2).toNat *
            ((-1 : ℂ) ^ (m * (m - 1) / 2).toNat * B ^ (m * (m - 1) / 2).toNat) =
          (-1 : ℂ) ^ ((m * (m + 1) / 2).toNat + (m * (m - 1) / 2).toNat) *
            (A ^ (m * (m + 1) / 2).toNat * B ^ (m * (m - 1) / 2).toNat) := by
      rw [pow_add]; ring
    rw [hpow_neg]
    congr 1
    have hsum_sq :
        ((m * (m + 1) / 2).toNat : ℤ) + ((m * (m - 1) / 2).toNat : ℤ) = m ^ 2 := by
      have hm1 : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg (by
        rcases le_or_gt 0 m with hm | hm
        · exact mul_nonneg hm (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos hm.le (by omega)) (by decide)
      have hm2 : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg (by
        rcases le_or_gt 1 m with hm | hm
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by decide)
      have hd1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self m))
      have hd2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
        Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))
      rw [Int.toNat_of_nonneg hm1, Int.toNat_of_nonneg hm2]
      linarith
    rcases Int.even_or_odd m with hm | hm
    · rw [hm.neg_one_zpow]
      have hsq : Even ((m * (m + 1) / 2).toNat + (m * (m - 1) / 2).toNat) := by
        rw [← Int.even_natCast]; push_cast; rw [hsum_sq]; exact hm.pow_of_ne_zero (by decide)
      exact hsq.neg_one_pow.symm
    · rw [hm.neg_one_zpow]
      have hsq : Odd ((m * (m + 1) / 2).toNat + (m * (m - 1) / 2).toNat) := by
        rw [← Int.odd_natCast]; push_cast; rw [hsum_sq]; exact hm.pow
      exact hsq.neg_one_pow.symm
  have hrhs_eq :
      2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
          ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
          ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) =
        2 * (ramanujanTheta A B + ramanujanTheta (-A) (-B)) := by
    rw [hf0, hf_half (1 / 2) (Or.inl rfl), hf_half (-(1 / 2)) (Or.inr rfl)]
    ring
  have hAB : A * B = (q : ℂ) ^ ((k₁ / 2 : ℝ) : ℂ) := by
    dsimp [A, B]
    rw [← Complex.cpow_add _ _ hqc]
    congr 1; push_cast; ring
  have hAB_norm : ‖A * B‖ < 1 := by
    rw [hAB]
    exact norm_cpow_lt_one_of_pos hqc
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq₀] using hq₁) (by linarith)
  have hjtp1 := ramanujanTheta_eq_qPochhammerInf hAB_norm
  have hjtp2 := ramanujanTheta_eq_qPochhammerInf (show ‖(-A) * (-B)‖ < 1 by
    simpa only [neg_mul_neg] using hAB_norm)
  rw [hAB] at hjtp1
  rw [show (-A) * (-B) = A * B by ring, hAB, neg_neg, neg_neg] at hjtp2
  rw [hlhs_eq, hrhs_eq, hjtp1, hjtp2] at hr4
  rw [hr4, add_comm]

/-- Remark following Lemma `sn1`: shifting the theta parameters by an arbitrary integer `n : ℤ`
produces an equivalent expression for the quadratic generating function. -/
theorem remark_sn1_shifted_theta {q k₁ k₂ : ℂ} (hq₀ : q ≠ 0) (hk₁ : ‖q ^ (k₁ / 2)‖ < 1) (n : ℤ) :
    ∑' m : ℤ, q ^ (k₁ * (m : ℂ) ^ 2 + k₂ * (m : ℂ)) =
      ((q ^ ((k₁ + 2 * k₂) / 4)) ^ (n * (n + 1) / 2).toNat *
            (q ^ ((k₁ - 2 * k₂) / 4)) ^ (n * (n - 1) / 2).toNat *
            ramanujanTheta (q ^ ((k₁ + 2 * k₂) / 4) * (q ^ (k₁ / 2)) ^ n)
              (q ^ ((k₁ - 2 * k₂) / 4) * (q ^ (k₁ / 2)) ^ (-n)) +
          (-q ^ ((k₁ + 2 * k₂) / 4)) ^ (n * (n + 1) / 2).toNat *
            (-q ^ ((k₁ - 2 * k₂) / 4)) ^ (n * (n - 1) / 2).toNat *
            ramanujanTheta (-q ^ ((k₁ + 2 * k₂) / 4) * (q ^ (k₁ / 2)) ^ n)
              (-q ^ ((k₁ - 2 * k₂) / 4) * (q ^ (k₁ / 2)) ^ (-n))) / 2 := by
  let A : ℂ := q ^ ((k₁ + 2 * k₂) / 4)
  let B : ℂ := q ^ ((k₁ - 2 * k₂) / 4)
  have hAB : A * B = q ^ (k₁ / 2) := by
    dsimp [A, B]; rw [← Complex.cpow_add _ _ hq₀]; congr 1; ring
  have hAB_norm : ‖A * B‖ < 1 := by rwa [hAB]
  have hAB_ne : A * B ≠ 0 := by
    rw [hAB, Complex.cpow_def_of_ne_zero hq₀]
    exact Complex.exp_ne_zero _
  have hneg_ne : (-A) * (-B) ≠ 0 := by simpa only [neg_mul_neg] using hAB_ne
  have hs1 := ramanujanTheta_shift hAB_norm hAB_ne n
  have hs2 := ramanujanTheta_shift (show ‖(-A) * (-B)‖ < 1 by
    simpa only [neg_mul_neg] using hAB_norm) hneg_ne n
  rw [hAB] at hs1
  rw [show (-A) * (-B) = A * B by ring, hAB] at hs2
  have hsn := lemma_sn1 (k₂ := k₂) hq₀ hk₁
  have hj1 := ramanujanTheta_eq_qPochhammerInf hAB_norm
  have hj2 := ramanujanTheta_eq_qPochhammerInf (show ‖(-A) * (-B)‖ < 1 by
    simpa only [neg_mul_neg] using hAB_norm)
  rw [hAB] at hj1
  rw [show (-A) * (-B) = A * B by ring, hAB, neg_neg, neg_neg] at hj2
  rw [← hj1, ← hj2, hs1, hs2] at hsn
  rw [add_comm] at hsn
  exact hsn

/-! ### Corollary R5 (items 1–4): Triangular, square, pentagonal, and hexagonal numbers -/

/-- Corollary `R5`(1): Generating function for the triangular numbers (`q ≠ 0`, `‖q‖ < 1`):
`2 ∑' m : ℤ, q ^ (m (m + 1) / 2) =`
`∏' k : ℕ, (1 - q^{(k+1)/4}) * [∏' k : ℕ, (1 - q^{(2k+3)/8})(1 - q^{(2k-1)/8}) +`
` ∏' k : ℕ, (1 + q^{(2k+3)/8})(1 + q^{(2k-1)/8})]`. -/
theorem corollary_R5_triangular {q : ℂ} (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1) :
    2 * ∑' m : ℤ, q ^ (m * (m + 1) / 2).toNat =
      (∏' k : ℕ, (1 - q ^ (((k + 1 : ℕ) : ℂ) / 4))) *
        ((∏' k : ℕ, (1 - q ^ ((2 * (k : ℂ) + 3) / 8)) * (1 - q ^ ((2 * (k : ℂ) - 1) / 8))) +
          (∏' k : ℕ, (1 + q ^ ((2 * (k : ℂ) + 3) / 8)) * (1 + q ^ ((2 * (k : ℂ) - 1) / 8)))) := by
  have hk₁ : ‖q ^ ((1 / 2 : ℂ) / 2)‖ < 1 := by
    rw [show (1 / 2 : ℂ) / 2 = (((1 / 4 : ℝ) : ℂ)) by norm_num]
    exact norm_cpow_lt_one_of_pos hq₀ hq₁ (by norm_num)
  have hsn := lemma_sn1 hq₀ hk₁ (k₂ := 1 / 2)
  have h2sn :
      2 * ∑' m : ℤ, q ^ (m * (m + 1) / 2).toNat =
        TauCeti.qPochhammerInf (q ^ (1 / 4 : ℂ)) (q ^ (1 / 4 : ℂ)) *
          (TauCeti.qPochhammerInf (q ^ (3 / 8 : ℂ)) (q ^ (1 / 4 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (-(1 / 8) : ℂ)) (q ^ (1 / 4 : ℂ)) +
            TauCeti.qPochhammerInf (-q ^ (3 / 8 : ℂ)) (q ^ (1 / 4 : ℂ)) *
              TauCeti.qPochhammerInf (-q ^ (-(1 / 8) : ℂ)) (q ^ (1 / 4 : ℂ))) := by
    have hlhs :
        (∑' m : ℤ, q ^ (m * (m + 1) / 2).toNat) =
          ∑' m : ℤ, q ^ ((1 / 2 : ℂ) * (m : ℂ) ^ 2 + (1 / 2 : ℂ) * (m : ℂ)) := by
      refine tsum_congr fun m ↦ ?_
      rw [← Complex.cpow_natCast]
      congr 1
      have hm1 : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg (by
        rcases le_or_gt 0 m with hm | hm
        · exact mul_nonneg hm (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos hm.le (by omega)) (by decide)
      have hd : (2 : ℤ) * (m * (m + 1) / 2) = m * (m + 1) :=
        Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self m))
      have hz : ((m * (m + 1) / 2).toNat : ℤ) = m * (m + 1) / 2 := Int.toNat_of_nonneg hm1
      have hc : (2 : ℂ) * ((m * (m + 1) / 2).toNat : ℂ) = (m : ℂ) * ((m : ℂ) + 1) := by
        exact_mod_cast (by rw [← hz] at hd; exact hd)
      linear_combination hc / 2
    rw [hlhs, hsn]
    rw [show ((1 / 2 : ℂ) + 2 * (1 / 2 : ℂ)) / 4 = (3 / 8 : ℂ) by norm_num,
      show ((1 / 2 : ℂ) - 2 * (1 / 2 : ℂ)) / 4 = (-(1 / 8) : ℂ) by norm_num,
      show (1 / 2 : ℂ) / 2 = (1 / 4 : ℂ) by norm_num]
    ring
  rw [h2sn]
  have h14 : ‖q ^ (1 / 4 : ℂ)‖ < 1 := by
    simpa only [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num] using
      norm_cpow_lt_one_of_pos hq₀ hq₁ (r := 1 / 4) (by norm_num)
  have hbase :
      TauCeti.qPochhammerInf (q ^ (1 / 4 : ℂ)) (q ^ (1 / 4 : ℂ)) =
        ∏' k : ℕ, (1 - q ^ (((k + 1 : ℕ) : ℂ) / 4)) := by
    rw [qPochhammerInf_base_eq_tprod hq₀ h14]
    exact tprod_congr fun k ↦ by congr 2; ring
  have hp1 :
      TauCeti.qPochhammerInf (q ^ (3 / 8 : ℂ)) (q ^ (1 / 4 : ℂ)) *
          TauCeti.qPochhammerInf (q ^ (-(1 / 8) : ℂ)) (q ^ (1 / 4 : ℂ)) =
        ∏' k : ℕ, (1 - q ^ ((2 * (k : ℂ) + 3) / 8)) * (1 - q ^ ((2 * (k : ℂ) - 1) / 8)) := by
    have h := qPochhammerInf_pair_cpow_eq_tprod hq₀ 1 (3 / 8) (-(1 / 8)) (1 / 4) h14
    simp only [one_mul] at h
    rw [h]
    exact tprod_congr fun k ↦ by
      rw [show (3 / 8 : ℂ) + (1 / 4 : ℂ) * k = (2 * (k : ℂ) + 3) / 8 by ring,
        show -(1 / 8 : ℂ) + (1 / 4 : ℂ) * k = (2 * (k : ℂ) - 1) / 8 by ring]
  have hp2 :
      TauCeti.qPochhammerInf (-q ^ (3 / 8 : ℂ)) (q ^ (1 / 4 : ℂ)) *
          TauCeti.qPochhammerInf (-q ^ (-(1 / 8) : ℂ)) (q ^ (1 / 4 : ℂ)) =
        ∏' k : ℕ, (1 + q ^ ((2 * (k : ℂ) + 3) / 8)) * (1 + q ^ ((2 * (k : ℂ) - 1) / 8)) := by
    have h := qPochhammerInf_pair_cpow_eq_tprod hq₀ (-1) (3 / 8) (-(1 / 8)) (1 / 4) h14
    simp only [neg_one_mul, sub_neg_eq_add] at h
    rw [h]
    exact tprod_congr fun k ↦ by
      rw [show (3 / 8 : ℂ) + (1 / 4 : ℂ) * k = (2 * (k : ℂ) + 3) / 8 by ring,
        show -(1 / 8 : ℂ) + (1 / 4 : ℂ) * k = (2 * (k : ℂ) - 1) / 8 by ring]
  rw [hbase, hp1, hp2]

/-- Corollary `R5`(2): Generating function for the square numbers (`‖q‖ < 1`):
`2 + 4 ∑' m : ℕ, q ^ ((m + 1) ^ 2) =`
`∏' k : ℕ, (1 - q^{(k+1)/2}) *`
`[∏' k : ℕ, (1 - q^{(2k+1)/4})^2 + ∏' k : ℕ, (1 + q^{(2k+1)/4})^2]`. -/
theorem corollary_R5_square {q : ℂ} (hq₁ : ‖q‖ < 1) :
    2 + 4 * ∑' m : ℕ, q ^ ((m + 1) ^ 2) =
      (∏' k : ℕ, (1 - q ^ (((k + 1 : ℕ) : ℂ) / 2))) *
        ((∏' k : ℕ, (1 - q ^ ((2 * (k : ℂ) + 1) / 4)) ^ 2) +
          (∏' k : ℕ, (1 + q ^ ((2 * (k : ℂ) + 1) / 4)) ^ 2)) := by
  by_cases hq₀ : q = 0
  · subst hq₀
    have hpow_ne (k : ℕ) : (((k + 1 : ℕ) : ℂ) / 2) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) two_ne_zero
    have hpow_ne2 (k : ℕ) : ((2 * (k : ℂ) + 1) / 4) ≠ 0 := by
      have h : (0 : ℝ) < (2 * (k : ℝ) + 1) / 4 := by positivity
      have hc := Complex.ofReal_ne_zero.mpr h.ne'
      push_cast at hc
      exact hc
    have hzpow (m : ℕ) : (0 : ℂ) ^ ((m + 1) ^ 2) = 0 := zero_pow (by positivity)
    simp only [hzpow, tsum_zero, mul_zero, add_zero]
    have h01 : (∏' k : ℕ, (1 - (0 : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2))) = 1 := by
      simp only [Complex.zero_cpow (hpow_ne _), sub_zero, tprod_one]
    have h02 : (∏' k : ℕ, (1 - (0 : ℂ) ^ ((2 * (k : ℂ) + 1) / 4)) ^ 2) = 1 := by
      simp only [Complex.zero_cpow (hpow_ne2 _), sub_zero, one_pow, tprod_one]
    have h03 : (∏' k : ℕ, (1 + (0 : ℂ) ^ ((2 * (k : ℂ) + 1) / 4)) ^ 2) = 1 := by
      simp only [Complex.zero_cpow (hpow_ne2 _), add_zero, one_pow, tprod_one]
    rw [h01, h02, h03]
    norm_num
  · have h12 : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
      simpa only [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] using
        norm_cpow_lt_one_of_pos hq₀ hq₁ (r := 1 / 2) (by norm_num)
    have hsn := lemma_sn1 hq₀ (k₁ := 1) (k₂ := 0) (by
      simpa only [show (1 / 2 : ℂ) = (1 / 2 : ℂ) from rfl] using h12)
    have hsq_sum : Summable fun m : ℤ ↦ q ^ (m.natAbs ^ 2) := by
      have hgeom : Summable fun m : ℤ ↦ ‖q‖ ^ m.natAbs := by
        rw [summable_int_iff_summable_nat_and_neg]
        refine ⟨(summable_geometric_of_lt_one (norm_nonneg _) hq₁).congr fun n ↦ by
            rw [Int.natAbs_natCast],
          (summable_geometric_of_lt_one (norm_nonneg _) hq₁).congr fun n ↦ by
            rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
      refine .of_norm_bounded hgeom fun m ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) hq₁.le
        (by nlinarith : m.natAbs ≤ m.natAbs ^ 2)
    have hlhs :
        2 + 4 * ∑' m : ℕ, q ^ ((m + 1) ^ 2) =
          2 * ∑' m : ℤ, q ^ ((1 : ℂ) * (m : ℂ) ^ 2 + 0 * (m : ℂ)) := by
      have h1 : Summable fun n : ℕ ↦ q ^ ((n : ℤ).natAbs ^ 2) :=
        hsq_sum.comp_injective Nat.cast_injective
      have h2 : Summable fun n : ℕ ↦ q ^ ((-(n + 1 : ℤ)).natAbs ^ 2) :=
        hsq_sum.comp_injective (fun a b h ↦ by omega)
      have hsplit := tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ q ^ (m.natAbs ^ 2)) h1 h2
      have hnat_eval :
          (∑' n : ℕ, q ^ ((n : ℤ).natAbs ^ 2)) = 1 + ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
        have hnat_congr :
            (∑' n : ℕ, q ^ ((n : ℤ).natAbs ^ 2)) = ∑' n : ℕ, q ^ (n ^ 2) :=
          tsum_congr fun n ↦ by rw [Int.natAbs_natCast]
        have h1' : Summable fun n : ℕ ↦ q ^ (n ^ 2) :=
          h1.congr fun n ↦ by rw [Int.natAbs_natCast]
        rw [hnat_congr, h1'.tsum_eq_zero_add, zero_pow two_ne_zero, pow_zero]
      have hneg_term (n : ℕ) : q ^ ((-(n + 1 : ℤ)).natAbs ^ 2) = q ^ ((n + 1) ^ 2) := by
        congr 2
      have hneg_eval :
          (∑' n : ℕ, q ^ ((-(n + 1 : ℤ)).natAbs ^ 2)) = ∑' n : ℕ, q ^ ((n + 1) ^ 2) :=
        tsum_congr hneg_term
      have hcpow_eq :
          (∑' m : ℤ, q ^ ((1 : ℂ) * (m : ℂ) ^ 2 + 0 * (m : ℂ))) =
            ∑' m : ℤ, q ^ (m.natAbs ^ 2) := by
        refine tsum_congr fun m ↦ ?_
        have hm_sq : ((m.natAbs ^ 2 : ℕ) : ℂ) = (m : ℂ) ^ 2 := by
          rw [Nat.cast_pow, ← Int.cast_natCast m.natAbs, Int.natCast_natAbs,
            ← Int.cast_pow, sq_abs, Int.cast_pow]
        rw [← Complex.cpow_natCast q (m.natAbs ^ 2), hm_sq]
        congr 1
        ring
      rw [hcpow_eq, hsplit, hnat_eval, hneg_eval]
      ring
    rw [hlhs, hsn]
    rw [show ((1 : ℂ) + 2 * 0) / 4 = (1 / 4 : ℂ) by norm_num,
      show ((1 : ℂ) - 2 * 0) / 4 = (1 / 4 : ℂ) by norm_num,
      show (1 : ℂ) / 2 = (1 / 2 : ℂ) by norm_num]
    have h2eq :
        2 * ((TauCeti.qPochhammerInf (q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (1 / 2 : ℂ)) (q ^ (1 / 2 : ℂ)) +
            TauCeti.qPochhammerInf (-q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) *
              TauCeti.qPochhammerInf (-q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (1 / 2 : ℂ)) (q ^ (1 / 2 : ℂ))) / 2) =
          TauCeti.qPochhammerInf (q ^ (1 / 2 : ℂ)) (q ^ (1 / 2 : ℂ)) *
            (TauCeti.qPochhammerInf (q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) *
                TauCeti.qPochhammerInf (q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) +
              TauCeti.qPochhammerInf (-q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) *
                TauCeti.qPochhammerInf (-q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ))) := by
      ring
    rw [h2eq]
    have hbase :
        TauCeti.qPochhammerInf (q ^ (1 / 2 : ℂ)) (q ^ (1 / 2 : ℂ)) =
          ∏' k : ℕ, (1 - q ^ (((k + 1 : ℕ) : ℂ) / 2)) := by
      rw [qPochhammerInf_base_eq_tprod hq₀ h12]
      exact tprod_congr fun k ↦ by congr 2; ring
    have hp1 :
        TauCeti.qPochhammerInf (q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) *
            TauCeti.qPochhammerInf (q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) =
          ∏' k : ℕ, (1 - q ^ ((2 * (k : ℂ) + 1) / 4)) ^ 2 := by
      have h := qPochhammerInf_pair_cpow_eq_tprod hq₀ 1 (1 / 4) (1 / 4) (1 / 2) h12
      simp only [one_mul] at h
      rw [h]
      exact tprod_congr fun k ↦ by
        rw [show (1 / 4 : ℂ) + (1 / 2 : ℂ) * k = (2 * (k : ℂ) + 1) / 4 by ring, sq]
    have hp2 :
        TauCeti.qPochhammerInf (-q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) *
            TauCeti.qPochhammerInf (-q ^ (1 / 4 : ℂ)) (q ^ (1 / 2 : ℂ)) =
          ∏' k : ℕ, (1 + q ^ ((2 * (k : ℂ) + 1) / 4)) ^ 2 := by
      have h := qPochhammerInf_pair_cpow_eq_tprod hq₀ (-1) (1 / 4) (1 / 4) (1 / 2) h12
      simp only [neg_one_mul, sub_neg_eq_add] at h
      rw [h]
      exact tprod_congr fun k ↦ by
        rw [show (1 / 4 : ℂ) + (1 / 2 : ℂ) * k = (2 * (k : ℂ) + 1) / 4 by ring, sq]
    rw [hbase, hp1, hp2]

/-- Corollary `R5`(3): Generating function for the generalized pentagonal numbers (`‖q‖ < 1`):
`2 ∑' m : ℤ, q ^ pentagonal m =`
`∏' k : ℕ, (1 - q^{3(k+1)/4}) * [∏' k : ℕ, (1 - q^{(6k+1)/8})(1 - q^{(6k+5)/8}) +`
` ∏' k : ℕ, (1 + q^{(6k+1)/8})(1 + q^{(6k+5)/8})]`. -/
theorem corollary_R5_pentagonal {q : ℂ} (hq₁ : ‖q‖ < 1) :
    2 * ∑' m : ℤ, q ^ pentagonal m =
      (∏' k : ℕ, (1 - q ^ (3 * ((k + 1 : ℕ) : ℂ) / 4))) *
        ((∏' k : ℕ, (1 - q ^ ((6 * (k : ℂ) + 1) / 8)) * (1 - q ^ ((6 * (k : ℂ) + 5) / 8))) +
          (∏' k : ℕ, (1 + q ^ ((6 * (k : ℂ) + 1) / 8)) * (1 + q ^ ((6 * (k : ℂ) + 5) / 8)))) := by
  by_cases hq₀ : q = 0
  · subst hq₀
    have hsum : (∑' m : ℤ, (0 : ℂ) ^ pentagonal m) = 1 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp [pentagonal_def]
      · intro m hm
        have hpos : 0 < pentagonal m := by
          have h2 : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
          rcases lt_or_gt_of_ne hm with hlt | hgt <;> nlinarith
        exact zero_pow hpos.ne'
    have hn1 (k : ℕ) : (3 * ((k + 1 : ℕ) : ℂ) / 4) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
        (by norm_num)
    have hn2 (k : ℕ) : ((6 * (k : ℂ) + 1) / 8) ≠ 0 := by
      have h : (0 : ℝ) < (6 * (k : ℝ) + 1) / 8 := by positivity
      have hc := Complex.ofReal_ne_zero.mpr h.ne'
      push_cast at hc
      exact hc
    have hn3 (k : ℕ) : ((6 * (k : ℂ) + 5) / 8) ≠ 0 := by
      have h : (0 : ℝ) < (6 * (k : ℝ) + 5) / 8 := by positivity
      have hc := Complex.ofReal_ne_zero.mpr h.ne'
      push_cast at hc
      exact hc
    have h01 : (∏' k : ℕ, (1 - (0 : ℂ) ^ (3 * ((k + 1 : ℕ) : ℂ) / 4))) = 1 := by
      simp only [Complex.zero_cpow (hn1 _), sub_zero, tprod_one]
    have h02 :
        (∏' k : ℕ, (1 - (0 : ℂ) ^ ((6 * (k : ℂ) + 1) / 8)) *
            (1 - (0 : ℂ) ^ ((6 * (k : ℂ) + 5) / 8))) = 1 := by
      simp only [Complex.zero_cpow (hn2 _), Complex.zero_cpow (hn3 _), sub_zero, mul_one, tprod_one]
    have h03 :
        (∏' k : ℕ, (1 + (0 : ℂ) ^ ((6 * (k : ℂ) + 1) / 8)) *
            (1 + (0 : ℂ) ^ ((6 * (k : ℂ) + 5) / 8))) = 1 := by
      simp only [Complex.zero_cpow (hn2 _), Complex.zero_cpow (hn3 _), add_zero, mul_one, tprod_one]
    rw [hsum, h01, h02, h03]
    norm_num
  · have h34 : ‖q ^ (3 / 4 : ℂ)‖ < 1 := by
      simpa only [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by norm_num] using
        norm_cpow_lt_one_of_pos hq₀ hq₁ (r := 3 / 4) (by norm_num)
    have hsn := lemma_sn1 hq₀ (k₁ := 3 / 2) (k₂ := -(1 / 2)) (by
      simpa only [show (3 / 2 : ℂ) / 2 = (3 / 4 : ℂ) by norm_num] using h34)
    have hlhs :
        (∑' m : ℤ, q ^ pentagonal m) =
          ∑' m : ℤ, q ^ ((3 / 2 : ℂ) * (m : ℂ) ^ 2 + (-(1 / 2) : ℂ) * (m : ℂ)) := by
      refine tsum_congr fun m ↦ ?_
      rw [← Complex.cpow_natCast]
      congr 1
      have hc : (2 : ℂ) * ((pentagonal m : ℕ) : ℂ) = (m : ℂ) * (3 * (m : ℂ) - 1) := by
        exact_mod_cast two_mul_natCast_pentagonal m
      linear_combination hc / 2
    rw [hlhs, hsn]
    rw [show ((3 / 2 : ℂ) + 2 * (-(1 / 2))) / 4 = (1 / 8 : ℂ) by norm_num,
      show ((3 / 2 : ℂ) - 2 * (-(1 / 2))) / 4 = (5 / 8 : ℂ) by norm_num,
      show (3 / 2 : ℂ) / 2 = (3 / 4 : ℂ) by norm_num]
    have h2eq :
        2 * ((TauCeti.qPochhammerInf (q ^ (1 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (5 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (3 / 4 : ℂ)) (q ^ (3 / 4 : ℂ)) +
            TauCeti.qPochhammerInf (-q ^ (1 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) *
              TauCeti.qPochhammerInf (-q ^ (5 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (3 / 4 : ℂ)) (q ^ (3 / 4 : ℂ))) / 2) =
          TauCeti.qPochhammerInf (q ^ (3 / 4 : ℂ)) (q ^ (3 / 4 : ℂ)) *
            (TauCeti.qPochhammerInf (q ^ (1 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) *
                TauCeti.qPochhammerInf (q ^ (5 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) +
              TauCeti.qPochhammerInf (-q ^ (1 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) *
                TauCeti.qPochhammerInf (-q ^ (5 / 8 : ℂ)) (q ^ (3 / 4 : ℂ))) := by
      ring
    rw [h2eq]
    have hbase :
        TauCeti.qPochhammerInf (q ^ (3 / 4 : ℂ)) (q ^ (3 / 4 : ℂ)) =
          ∏' k : ℕ, (1 - q ^ (3 * ((k + 1 : ℕ) : ℂ) / 4)) := by
      rw [qPochhammerInf_base_eq_tprod hq₀ h34]
      exact tprod_congr fun k ↦ by congr 2; ring
    have hp1 :
        TauCeti.qPochhammerInf (q ^ (1 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) *
            TauCeti.qPochhammerInf (q ^ (5 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) =
          ∏' k : ℕ, (1 - q ^ ((6 * (k : ℂ) + 1) / 8)) * (1 - q ^ ((6 * (k : ℂ) + 5) / 8)) := by
      have h := qPochhammerInf_pair_cpow_eq_tprod hq₀ 1 (1 / 8) (5 / 8) (3 / 4) h34
      simp only [one_mul] at h
      rw [h]
      exact tprod_congr fun k ↦ by
        rw [show (1 / 8 : ℂ) + (3 / 4 : ℂ) * k = (6 * (k : ℂ) + 1) / 8 by ring,
          show (5 / 8 : ℂ) + (3 / 4 : ℂ) * k = (6 * (k : ℂ) + 5) / 8 by ring]
    have hp2 :
        TauCeti.qPochhammerInf (-q ^ (1 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) *
            TauCeti.qPochhammerInf (-q ^ (5 / 8 : ℂ)) (q ^ (3 / 4 : ℂ)) =
          ∏' k : ℕ, (1 + q ^ ((6 * (k : ℂ) + 1) / 8)) * (1 + q ^ ((6 * (k : ℂ) + 5) / 8)) := by
      have h := qPochhammerInf_pair_cpow_eq_tprod hq₀ (-1) (1 / 8) (5 / 8) (3 / 4) h34
      simp only [neg_one_mul, sub_neg_eq_add] at h
      rw [h]
      exact tprod_congr fun k ↦ by
        rw [show (1 / 8 : ℂ) + (3 / 4 : ℂ) * k = (6 * (k : ℂ) + 1) / 8 by ring,
          show (5 / 8 : ℂ) + (3 / 4 : ℂ) * k = (6 * (k : ℂ) + 5) / 8 by ring]
    rw [hbase, hp1, hp2]

/-- Corollary `R5`(4): Generating function for the hexagonal numbers (`‖q‖ < 1`):
`2 ∑' m : ℤ, q ^ (m (2m - 1)) = ∏' k : ℕ, (1 - q ^ (2k + 2)) * (1 + q ^ k)`. -/
theorem corollary_R5_hexagonal {q : ℂ} (hq₁ : ‖q‖ < 1) :
    2 * ∑' m : ℤ, q ^ (m * (2 * m - 1)).toNat =
      ∏' k : ℕ, (1 - q ^ (2 * k + 2)) * (1 + q ^ k) := by
  by_cases hq₀ : q = 0
  · subst hq₀
    have hsum : (∑' m : ℤ, (0 : ℂ) ^ (m * (2 * m - 1)).toNat) = 1 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro m hm
        have hpos : 0 < (m * (2 * m - 1)).toNat := by
          rcases lt_or_gt_of_ne hm with hlt | hgt <;> nlinarith [Int.toNat_of_nonneg (by
            rcases le_or_gt 1 m with h1 | h1
            · exact mul_nonneg (by omega) (by omega)
            · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega) :
              0 ≤ m * (2 * m - 1))]
        exact zero_pow hpos.ne'
    have hprod : (∏' k : ℕ, (1 - (0 : ℂ) ^ (2 * k + 2)) * (1 + (0 : ℂ) ^ k)) = 2 := by
      refine (hasProd_single (0 : ℕ) fun k hk ↦ ?_).tprod_eq.trans (by norm_num)
      rw [zero_pow (by omega : 2 * k + 2 ≠ 0), zero_pow hk, sub_zero, add_zero, mul_one]
    rw [hsum, hprod, mul_one]
  · have hk₁ : ‖q ^ ((2 : ℂ) / 2)‖ < 1 := by
      simpa only [div_self (two_ne_zero : (2 : ℂ) ≠ 0), Complex.cpow_one] using hq₁
    have hsn := lemma_sn1 hq₀ (k₁ := 2) (k₂ := -1) hk₁
    have hlhs :
        (∑' m : ℤ, q ^ (m * (2 * m - 1)).toNat) =
          ∑' m : ℤ, q ^ ((2 : ℂ) * (m : ℂ) ^ 2 + (-1 : ℂ) * (m : ℂ)) := by
      refine tsum_congr fun m ↦ ?_
      rw [← Complex.cpow_natCast]
      congr 1
      have hnn : 0 ≤ m * (2 * m - 1) := by
        rcases le_or_gt 1 m with h1 | h1
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have hc : ((m * (2 * m - 1)).toNat : ℂ) = (m : ℂ) * (2 * (m : ℂ) - 1) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hc]; ring
    rw [hlhs, hsn]
    rw [show ((2 : ℂ) + 2 * (-1)) / 4 = 0 by norm_num,
      show ((2 : ℂ) - 2 * (-1)) / 4 = 1 by norm_num,
      show (2 : ℂ) / 2 = 1 by norm_num,
      Complex.cpow_zero, Complex.cpow_one, TauCeti.qPochhammerInf_one_left, zero_mul, zero_mul,
      zero_add]
    have h2eq :
        2 * (TauCeti.qPochhammerInf (-1 : ℂ) q * TauCeti.qPochhammerInf (-q) q *
            TauCeti.qPochhammerInf q q / 2) =
          TauCeti.qPochhammerInf (-1 : ℂ) q *
            (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q q) := by
      ring
    rw [h2eq, qPochhammerInf_eq_tprod hq₁, qPochhammerInf_eq_tprod hq₁, qPochhammerInf_eq_tprod hq₁]
    have hm1 := multipliable_one_sub_mul_pow (a := (-1 : ℂ)) hq₁
    have hm2 := multipliable_one_sub_mul_pow (a := -q) hq₁
    have hm3 := multipliable_one_sub_mul_pow (a := q) hq₁
    rw [← hm2.tprod_mul hm3, ← hm1.tprod_mul (hm2.mul hm3)]
    refine tprod_congr fun k ↦ ?_
    have hexp : (1 - (-q) * q ^ k) * (1 - q * q ^ k) = 1 - q ^ (2 * k + 2) := by
      have hsq : (q * q ^ k) ^ 2 = q ^ (2 * k + 2) := by
        rw [← pow_succ', ← pow_mul]; ring_nf
      linear_combination -hsq
    rw [hexp, neg_mul, one_mul, sub_neg_eq_add, mul_comm (1 + q ^ k)]

end Papers.arxiv_2301_08879
