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

public import Papers.arxiv_2301_08879.QuadraticNumbers

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Polygonal Generating Functions and Five-Pentagonal Sums

This module completes Section 5 of Masal, Bhate, and Kendre (`arXiv:2301.08879`), proving items
(5)–(7) of Corollary `R5` (heptagonal, octagonal, and general `r`-gonal generating functions), the
two remarks following Corollary `R5` (the fifth power of the pentagonal generating function with its
exact coefficients for `n = 0, ..., 9`, and the shifted quadratic generating function
`k₁ m² + k₂ m + k₃`).

## Main declarations

* `Papers.arxiv_2301_08879.corollary_R5_heptagonal`,
  `Papers.arxiv_2301_08879.corollary_R5_octagonal`: items (5) and (6) of Corollary `R5`.
* `Papers.arxiv_2301_08879.polygonalNumber`,
  `Papers.arxiv_2301_08879.corollary_R5_rgonal`: general `r`-gonal numbers (`r ≥ 3`) and their
  `q`-Pochhammer generating function identity (Corollary `R5`(7)).
* `Papers.arxiv_2301_08879.fivePentagonalCount`,
  `Papers.arxiv_2301_08879.remark_R5_fivePentagonal_genfun`,
  `Papers.arxiv_2301_08879.fivePentagonalCount_small`,
  `Papers.arxiv_2301_08879.remark_R5_fivePentagonal_expansion`: Remark 1 after Corollary `R5`,
  proving `(∑' m : ℤ, q ^ pentagonal m) ^ 5 = ∑' n : ℕ, fivePentagonalCount n * q ^ n` and the
  exact initial expansion `1 + 5q + 15q² + 30q³ + 45q⁴ + 56q⁵ + 65q⁶ + 85q⁷ + 115q⁸ + 150q⁹ + ...`.
* `Papers.arxiv_2301_08879.remark_R5_shifted_quadratic`: Remark 2 after Corollary `R5` for
  `q ^ (k₁ m² + k₂ m + k₃)`.

## Source correspondence

* Section 5 (`Ramanujan_Theta.tex`): Corollary `R5`(5)–(7) (`corollary_R5_heptagonal`,
  `corollary_R5_octagonal`, `corollary_R5_rgonal`), Remark 1 after `R5`
  (`fivePentagonalCount`, `remark_R5_fivePentagonal_genfun`, `fivePentagonalCount_small`,
  `remark_R5_fivePentagonal_expansion`), and Remark 2 after `R5`
  (`remark_R5_shifted_quadratic`).

## Formalization Notes

None. (Items (5), (6), and (7) implicitly assume `q ≠ 0` where negative exponents appear at `k = 0`
or `r = 3` / `r ≥ 7`.)
-/

@[expose] public section

namespace Papers.arxiv_2301_08879

private lemma cpow_mul_cpow_natPow_p {q : ℂ} (hq₀ : q ≠ 0) (c d : ℂ) (k : ℕ) :
    q ^ c * (q ^ d) ^ k = q ^ (c + d * k) := by
  rw [Complex.cpow_def_of_ne_zero hq₀, Complex.cpow_def_of_ne_zero hq₀,
    ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hq₀]
  congr 1; ring

private lemma cpow_natPow_succ_p {q : ℂ} (hq₀ : q ≠ 0) (d : ℂ) (k : ℕ) :
    (q ^ d) ^ (k + 1) = q ^ (d * ((k + 1 : ℕ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero hq₀, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hq₀]
  congr 1; ring

private lemma qPochhammerInf_base_eq_tprod_p {q : ℂ} (hq₀ : q ≠ 0) {d : ℂ} (hd : ‖q ^ d‖ < 1) :
    TauCeti.qPochhammerInf (q ^ d) (q ^ d) = ∏' k : ℕ, (1 - q ^ (d * ((k + 1 : ℕ) : ℂ))) := by
  rw [qPochhammerInf_eq_tprod hd]
  refine tprod_congr fun k ↦ ?_
  rw [← pow_succ', cpow_natPow_succ_p hq₀ d k]

private lemma qPochhammerInf_pair_cpow_eq_tprod_p {q : ℂ} (hq₀ : q ≠ 0) (s c₁ c₂ d : ℂ)
    (hd : ‖q ^ d‖ < 1) :
    TauCeti.qPochhammerInf (s * q ^ c₁) (q ^ d) * TauCeti.qPochhammerInf (s * q ^ c₂) (q ^ d) =
      ∏' k : ℕ, (1 - s * q ^ (c₁ + d * k)) * (1 - s * q ^ (c₂ + d * k)) := by
  rw [qPochhammerInf_mul_qPochhammerInf_eq_tprod hd]
  refine tprod_congr fun k ↦ ?_
  rw [mul_assoc s (q ^ c₁), mul_assoc s (q ^ c₂), cpow_mul_cpow_natPow_p hq₀ c₁ d k,
    cpow_mul_cpow_natPow_p hq₀ c₂ d k]

/-! ### Corollary R5 (items 5–7): Heptagonal, octagonal, and general r-gonal numbers -/

/-- Corollary `R5`(5): Generating function for the heptagonal numbers (`q ≠ 0`, `‖q‖ < 1`):
`2 ∑' m : ℤ, q ^ (m (5m - 3) / 2) =`
`∏' k : ℕ, (1 - q^{5(k+1)/4}) * [∏' k : ℕ, (1 - q^{(10k-1)/8})(1 - q^{(10k+11)/8}) +`
` ∏' k : ℕ, (1 + q^{(10k-1)/8})(1 + q^{(10k+11)/8})]`. -/
theorem corollary_R5_heptagonal {q : ℂ} (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1) :
    2 * ∑' m : ℤ, q ^ (m * (5 * m - 3) / 2).toNat =
      (∏' k : ℕ, (1 - q ^ (5 * ((k + 1 : ℕ) : ℂ) / 4))) *
        ((∏' k : ℕ, (1 - q ^ ((10 * (k : ℂ) - 1) / 8)) * (1 - q ^ ((10 * (k : ℂ) + 11) / 8))) +
          (∏' k : ℕ,
            (1 + q ^ ((10 * (k : ℂ) - 1) / 8)) * (1 + q ^ ((10 * (k : ℂ) + 11) / 8)))) := by
  have h54 : ‖q ^ (5 / 4 : ℂ)‖ < 1 := by
    simpa only [show ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) by norm_num] using
      norm_cpow_lt_one_of_pos hq₀ hq₁ (by norm_num : (0 : ℝ) < 5 / 4)
  have hsn := lemma_sn1 hq₀ (k₁ := 5 / 2) (k₂ := -(3 / 2)) (by
    simpa only [show (5 / 2 : ℂ) / 2 = (5 / 4 : ℂ) by norm_num] using h54)
  have hlhs :
      (∑' m : ℤ, q ^ (m * (5 * m - 3) / 2).toNat) =
        ∑' m : ℤ, q ^ ((5 / 2 : ℂ) * (m : ℂ) ^ 2 + (-(3 / 2) : ℂ) * (m : ℂ)) := by
    refine tsum_congr fun m ↦ ?_
    rw [← Complex.cpow_natCast]
    congr 1
    have hnn : 0 ≤ m * (5 * m - 3) := by
      rcases le_or_gt 1 m with h1 | h1
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have heven : Even (m * (5 * m - 3)) := by
      rcases Int.even_or_odd m with hm | hm
      · exact hm.mul_right _
      · exact Even.mul_left (by
          obtain ⟨k, rfl⟩ := hm
          exact ⟨5 * k + 1, by ring⟩) m
    have hd : (2 : ℤ) * (m * (5 * m - 3) / 2) = m * (5 * m - 3) :=
      Int.mul_ediv_cancel' (even_iff_two_dvd.mp heven)
    have hz : ((m * (5 * m - 3) / 2).toNat : ℤ) = m * (5 * m - 3) / 2 :=
      Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by decide))
    have hc : (2 : ℂ) * ((m * (5 * m - 3) / 2).toNat : ℂ) = (m : ℂ) * (5 * (m : ℂ) - 3) := by
      exact_mod_cast (by rw [← hz] at hd; exact hd)
    linear_combination hc / 2
  rw [hlhs, hsn]
  rw [show ((5 / 2 : ℂ) + 2 * (-(3 / 2))) / 4 = (-(1 / 8) : ℂ) by norm_num,
    show ((5 / 2 : ℂ) - 2 * (-(3 / 2))) / 4 = (11 / 8 : ℂ) by norm_num,
    show (5 / 2 : ℂ) / 2 = (5 / 4 : ℂ) by norm_num]
  have h2eq :
      2 * ((TauCeti.qPochhammerInf (q ^ (-(1 / 8) : ℂ)) (q ^ (5 / 4 : ℂ)) *
            TauCeti.qPochhammerInf (q ^ (11 / 8 : ℂ)) (q ^ (5 / 4 : ℂ)) *
            TauCeti.qPochhammerInf (q ^ (5 / 4 : ℂ)) (q ^ (5 / 4 : ℂ)) +
          TauCeti.qPochhammerInf (-q ^ (-(1 / 8) : ℂ)) (q ^ (5 / 4 : ℂ)) *
            TauCeti.qPochhammerInf (-q ^ (11 / 8 : ℂ)) (q ^ (5 / 4 : ℂ)) *
            TauCeti.qPochhammerInf (q ^ (5 / 4 : ℂ)) (q ^ (5 / 4 : ℂ))) / 2) =
        TauCeti.qPochhammerInf (q ^ (5 / 4 : ℂ)) (q ^ (5 / 4 : ℂ)) *
          (TauCeti.qPochhammerInf (q ^ (-(1 / 8) : ℂ)) (q ^ (5 / 4 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (11 / 8 : ℂ)) (q ^ (5 / 4 : ℂ)) +
            TauCeti.qPochhammerInf (-q ^ (-(1 / 8) : ℂ)) (q ^ (5 / 4 : ℂ)) *
              TauCeti.qPochhammerInf (-q ^ (11 / 8 : ℂ)) (q ^ (5 / 4 : ℂ))) := by
    ring
  rw [h2eq]
  have hbase :
      TauCeti.qPochhammerInf (q ^ (5 / 4 : ℂ)) (q ^ (5 / 4 : ℂ)) =
        ∏' k : ℕ, (1 - q ^ (5 * ((k + 1 : ℕ) : ℂ) / 4)) := by
    rw [qPochhammerInf_base_eq_tprod_p hq₀ h54]
    exact tprod_congr fun k ↦ by congr 2; ring
  have hp1 :
      TauCeti.qPochhammerInf (q ^ (-(1 / 8) : ℂ)) (q ^ (5 / 4 : ℂ)) *
          TauCeti.qPochhammerInf (q ^ (11 / 8 : ℂ)) (q ^ (5 / 4 : ℂ)) =
        ∏' k : ℕ, (1 - q ^ ((10 * (k : ℂ) - 1) / 8)) * (1 - q ^ ((10 * (k : ℂ) + 11) / 8)) := by
    have h := qPochhammerInf_pair_cpow_eq_tprod_p hq₀ 1 (-(1 / 8)) (11 / 8) (5 / 4) h54
    simp only [one_mul] at h
    rw [h]
    exact tprod_congr fun k ↦ by
      rw [show -(1 / 8 : ℂ) + (5 / 4 : ℂ) * k = (10 * (k : ℂ) - 1) / 8 by ring,
        show (11 / 8 : ℂ) + (5 / 4 : ℂ) * k = (10 * (k : ℂ) + 11) / 8 by ring]
  have hp2 :
      TauCeti.qPochhammerInf (-q ^ (-(1 / 8) : ℂ)) (q ^ (5 / 4 : ℂ)) *
          TauCeti.qPochhammerInf (-q ^ (11 / 8 : ℂ)) (q ^ (5 / 4 : ℂ)) =
        ∏' k : ℕ, (1 + q ^ ((10 * (k : ℂ) - 1) / 8)) * (1 + q ^ ((10 * (k : ℂ) + 11) / 8)) := by
    have h := qPochhammerInf_pair_cpow_eq_tprod_p hq₀ (-1) (-(1 / 8)) (11 / 8) (5 / 4) h54
    simp only [neg_one_mul, sub_neg_eq_add] at h
    rw [h]
    exact tprod_congr fun k ↦ by
      rw [show -(1 / 8 : ℂ) + (5 / 4 : ℂ) * k = (10 * (k : ℂ) - 1) / 8 by ring,
        show (11 / 8 : ℂ) + (5 / 4 : ℂ) * k = (10 * (k : ℂ) + 11) / 8 by ring]
  rw [hbase, hp1, hp2]

/-- Corollary `R5`(6): Generating function for the octagonal numbers (`q ≠ 0`, `‖q‖ < 1`):
`2 ∑' m : ℤ, q ^ (3m² - 2m) =`
`∏' k : ℕ, (1 - q^{3(k+1)/2}) * [∏' k : ℕ, (1 - q^{(6k-1)/4})(1 - q^{(6k+7)/4}) +`
` ∏' k : ℕ, (1 + q^{(6k-1)/4})(1 + q^{(6k+7)/4})]`. -/
theorem corollary_R5_octagonal {q : ℂ} (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1) :
    2 * ∑' m : ℤ, q ^ (3 * m ^ 2 - 2 * m).toNat =
      (∏' k : ℕ, (1 - q ^ (3 * ((k + 1 : ℕ) : ℂ) / 2))) *
        ((∏' k : ℕ, (1 - q ^ ((6 * (k : ℂ) - 1) / 4)) * (1 - q ^ ((6 * (k : ℂ) + 7) / 4))) +
          (∏' k : ℕ, (1 + q ^ ((6 * (k : ℂ) - 1) / 4)) * (1 + q ^ ((6 * (k : ℂ) + 7) / 4)))) := by
  have h32 : ‖q ^ (3 / 2 : ℂ)‖ < 1 := by
    simpa only [show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by norm_num] using
      norm_cpow_lt_one_of_pos hq₀ hq₁ (by norm_num : (0 : ℝ) < 3 / 2)
  have hsn := lemma_sn1 hq₀ (k₁ := 3) (k₂ := -2) (by
    simpa only [show (3 : ℂ) / 2 = (3 / 2 : ℂ) from rfl] using h32)
  have hlhs :
      (∑' m : ℤ, q ^ (3 * m ^ 2 - 2 * m).toNat) =
        ∑' m : ℤ, q ^ ((3 : ℂ) * (m : ℂ) ^ 2 + (-2 : ℂ) * (m : ℂ)) := by
    refine tsum_congr fun m ↦ ?_
    rw [← Complex.cpow_natCast]
    congr 1
    have hnn : 0 ≤ 3 * m ^ 2 - 2 * m := by
      rcases le_or_gt 1 m with h1 | h1
      · nlinarith
      · nlinarith
    have hc : ((3 * m ^ 2 - 2 * m).toNat : ℂ) = 3 * (m : ℂ) ^ 2 - 2 * (m : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hc]; ring
  rw [hlhs, hsn]
  rw [show ((3 : ℂ) + 2 * (-2)) / 4 = (-(1 / 4) : ℂ) by norm_num,
    show ((3 : ℂ) - 2 * (-2)) / 4 = (7 / 4 : ℂ) by norm_num,
    show (3 : ℂ) / 2 = (3 / 2 : ℂ) by norm_num]
  have h2eq :
      2 * ((TauCeti.qPochhammerInf (q ^ (-(1 / 4) : ℂ)) (q ^ (3 / 2 : ℂ)) *
            TauCeti.qPochhammerInf (q ^ (7 / 4 : ℂ)) (q ^ (3 / 2 : ℂ)) *
            TauCeti.qPochhammerInf (q ^ (3 / 2 : ℂ)) (q ^ (3 / 2 : ℂ)) +
          TauCeti.qPochhammerInf (-q ^ (-(1 / 4) : ℂ)) (q ^ (3 / 2 : ℂ)) *
            TauCeti.qPochhammerInf (-q ^ (7 / 4 : ℂ)) (q ^ (3 / 2 : ℂ)) *
            TauCeti.qPochhammerInf (q ^ (3 / 2 : ℂ)) (q ^ (3 / 2 : ℂ))) / 2) =
        TauCeti.qPochhammerInf (q ^ (3 / 2 : ℂ)) (q ^ (3 / 2 : ℂ)) *
          (TauCeti.qPochhammerInf (q ^ (-(1 / 4) : ℂ)) (q ^ (3 / 2 : ℂ)) *
              TauCeti.qPochhammerInf (q ^ (7 / 4 : ℂ)) (q ^ (3 / 2 : ℂ)) +
            TauCeti.qPochhammerInf (-q ^ (-(1 / 4) : ℂ)) (q ^ (3 / 2 : ℂ)) *
              TauCeti.qPochhammerInf (-q ^ (7 / 4 : ℂ)) (q ^ (3 / 2 : ℂ))) := by
    ring
  rw [h2eq]
  have hbase :
      TauCeti.qPochhammerInf (q ^ (3 / 2 : ℂ)) (q ^ (3 / 2 : ℂ)) =
        ∏' k : ℕ, (1 - q ^ (3 * ((k + 1 : ℕ) : ℂ) / 2)) := by
    rw [qPochhammerInf_base_eq_tprod_p hq₀ h32]
    exact tprod_congr fun k ↦ by congr 2; ring
  have hp1 :
      TauCeti.qPochhammerInf (q ^ (-(1 / 4) : ℂ)) (q ^ (3 / 2 : ℂ)) *
          TauCeti.qPochhammerInf (q ^ (7 / 4 : ℂ)) (q ^ (3 / 2 : ℂ)) =
        ∏' k : ℕ, (1 - q ^ ((6 * (k : ℂ) - 1) / 4)) * (1 - q ^ ((6 * (k : ℂ) + 7) / 4)) := by
    have h := qPochhammerInf_pair_cpow_eq_tprod_p hq₀ 1 (-(1 / 4)) (7 / 4) (3 / 2) h32
    simp only [one_mul] at h
    rw [h]
    exact tprod_congr fun k ↦ by
      rw [show -(1 / 4 : ℂ) + (3 / 2 : ℂ) * k = (6 * (k : ℂ) - 1) / 4 by ring,
        show (7 / 4 : ℂ) + (3 / 2 : ℂ) * k = (6 * (k : ℂ) + 7) / 4 by ring]
  have hp2 :
      TauCeti.qPochhammerInf (-q ^ (-(1 / 4) : ℂ)) (q ^ (3 / 2 : ℂ)) *
          TauCeti.qPochhammerInf (-q ^ (7 / 4 : ℂ)) (q ^ (3 / 2 : ℂ)) =
        ∏' k : ℕ, (1 + q ^ ((6 * (k : ℂ) - 1) / 4)) * (1 + q ^ ((6 * (k : ℂ) + 7) / 4)) := by
    have h := qPochhammerInf_pair_cpow_eq_tprod_p hq₀ (-1) (-(1 / 4)) (7 / 4) (3 / 2) h32
    simp only [neg_one_mul, sub_neg_eq_add] at h
    rw [h]
    exact tprod_congr fun k ↦ by
      rw [show -(1 / 4 : ℂ) + (3 / 2 : ℂ) * k = (6 * (k : ℂ) - 1) / 4 by ring,
        show (7 / 4 : ℂ) + (3 / 2 : ℂ) * k = (6 * (k : ℂ) + 7) / 4 by ring]
  rw [hbase, hp1, hp2]

/-- The `m`-th generalized `r`-gonal number `((r - 2) m² + (4 - r) m) / 2`. -/
def polygonalNumber (r : ℕ) (m : ℤ) : ℕ :=
  ((((r : ℤ) - 2) * m ^ 2 + (4 - (r : ℤ)) * m) / 2).toNat

/-- Explicit formula for `polygonalNumber`. -/
theorem polygonalNumber_def (r : ℕ) (m : ℤ) :
    polygonalNumber r m = ((((r : ℤ) - 2) * m ^ 2 + (4 - (r : ℤ)) * m) / 2).toNat :=
  rfl

/-- For `3 ≤ r`, `2 * polygonalNumber r m = (r - 2) m² + (4 - r) m`. -/
theorem two_mul_natCast_polygonalNumber {r : ℕ} (hr : 3 ≤ r) (m : ℤ) :
    (2 : ℤ) * (polygonalNumber r m : ℤ) = ((r : ℤ) - 2) * m ^ 2 + (4 - (r : ℤ)) * m := by
  have hr3 : (3 : ℤ) ≤ r := by exact_mod_cast hr
  have hnn : 0 ≤ ((r : ℤ) - 2) * m ^ 2 + (4 - (r : ℤ)) * m := by
    rcases le_or_gt 1 m with h1 | h1
    · have hfac : ((r : ℤ) - 2) * m ^ 2 + (4 - (r : ℤ)) * m =
          m * (((r : ℤ) - 2) * (m - 1) + 2) := by ring
      rw [hfac]
      exact mul_nonneg (by omega) (by nlinarith)
    · have hfac : ((r : ℤ) - 2) * m ^ 2 + (4 - (r : ℤ)) * m =
          (-m) * (((r : ℤ) - 2) * (-m + 1) - 2) := by ring
      rw [hfac]
      rcases eq_or_lt_of_le (by omega : m ≤ 0) with rfl | hm0
      · simp
      · refine mul_nonneg (by omega) ?_
        have hm1 : 1 ≤ -m := by omega
        nlinarith
  have heven : Even (((r : ℤ) - 2) * m ^ 2 + (4 - (r : ℤ)) * m) := by
    have hev : ((r : ℤ) - 2) * m ^ 2 + (4 - (r : ℤ)) * m =
        (r : ℤ) * (m * (m - 1)) + 2 * (2 * m - m ^ 2) := by ring
    rw [hev]
    exact ((Int.even_mul_pred_self m).mul_left (r : ℤ)).add ⟨2 * m - m ^ 2, by ring⟩
  rw [polygonalNumber_def, Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by decide))]
  exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp heven)

/-- Corollary `R5`(7): Generating function for the `r`-gonal numbers (`r ≥ 3`, `q ≠ 0`, `‖q‖ < 1`):
`2 ∑' m : ℤ, q ^ (((r - 2) m² + (4 - r) m) / 2) =`
`(q^{(r-2)/4}, q^{(6-r)/8}, q^{(3r-10)/8} : q^{(r-2)/4})_∞ +`
`(q^{(r-2)/4}, -q^{(6-r)/8}, -q^{(3r-10)/8} : q^{(r-2)/4})_∞`. -/
theorem corollary_R5_rgonal {r : ℕ} (hr : 3 ≤ r) {q : ℂ} (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1) :
    2 * ∑' m : ℤ, q ^ polygonalNumber r m =
      TauCeti.qPochhammerInf (q ^ (((r : ℂ) - 2) / 4)) (q ^ (((r : ℂ) - 2) / 4)) *
          TauCeti.qPochhammerInf (q ^ ((6 - (r : ℂ)) / 8)) (q ^ (((r : ℂ) - 2) / 4)) *
          TauCeti.qPochhammerInf (q ^ ((3 * (r : ℂ) - 10) / 8)) (q ^ (((r : ℂ) - 2) / 4)) +
        TauCeti.qPochhammerInf (q ^ (((r : ℂ) - 2) / 4)) (q ^ (((r : ℂ) - 2) / 4)) *
          TauCeti.qPochhammerInf (-q ^ ((6 - (r : ℂ)) / 8)) (q ^ (((r : ℂ) - 2) / 4)) *
          TauCeti.qPochhammerInf (-q ^ ((3 * (r : ℂ) - 10) / 8)) (q ^ (((r : ℂ) - 2) / 4)) := by
  have hr_pos : (0 : ℝ) < ((r : ℝ) - 2) / 4 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hk₁ : ‖q ^ ((((r : ℂ) - 2) / 2) / 2)‖ < 1 := by
    rw [show (((r : ℂ) - 2) / 2) / 2 = ((((r : ℝ) - 2) / 4 : ℝ) : ℂ) by push_cast; ring]
    exact norm_cpow_lt_one_of_pos hq₀ hq₁ hr_pos
  have hsn := lemma_sn1 hq₀ hk₁ (k₁ := ((r : ℂ) - 2) / 2) (k₂ := (4 - (r : ℂ)) / 2)
  have hlhs :
      (∑' m : ℤ, q ^ polygonalNumber r m) =
        ∑' m : ℤ, q ^ ((((r : ℂ) - 2) / 2) * (m : ℂ) ^ 2 + ((4 - (r : ℂ)) / 2) * (m : ℂ)) := by
    refine tsum_congr fun m ↦ ?_
    rw [← Complex.cpow_natCast]
    congr 1
    have hc : (2 : ℂ) * (polygonalNumber r m : ℂ) =
        ((r : ℂ) - 2) * (m : ℂ) ^ 2 + (4 - (r : ℂ)) * (m : ℂ) := by
      exact_mod_cast two_mul_natCast_polygonalNumber hr m
    linear_combination hc / 2
  rw [hlhs, hsn]
  rw [show (((r : ℂ) - 2) / 2 + 2 * ((4 - (r : ℂ)) / 2)) / 4 = (6 - (r : ℂ)) / 8 by ring,
    show (((r : ℂ) - 2) / 2 - 2 * ((4 - (r : ℂ)) / 2)) / 4 = (3 * (r : ℂ) - 10) / 8 by ring,
    show (((r : ℂ) - 2) / 2) / 2 = ((r : ℂ) - 2) / 4 by ring]
  ring

/-! ### Remark 1 after R5: Fifth power of the pentagonal generating function -/

/-- Number of ways a natural number `n` can be written as an ordered sum of five generalized
pentagonal numbers `∑_{i=0}^4 pentagonal (t_i)`. -/
noncomputable def fivePentagonalCount (n : ℕ) : ℕ :=
  Nat.card {t : Fin 5 → ℤ // ∑ i : Fin 5, pentagonal (t i) = n}

/-- Explicit cardinality definition of `fivePentagonalCount`. -/
theorem fivePentagonalCount_def (n : ℕ) :
    fivePentagonalCount n = Nat.card {t : Fin 5 → ℤ // ∑ i : Fin 5, pentagonal (t i) = n} :=
  rfl

private lemma natAbs_le_pentagonal (m : ℤ) : m.natAbs ≤ pentagonal m := by
  have h2 : 2 * (pentagonal m : ℤ) = m * (3 * m - 1) := two_mul_natCast_pentagonal m
  rw [← Int.ofNat_le]
  rcases le_or_gt 0 m with hm | hm
  · have habs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
    rw [habs]
    rcases eq_or_lt_of_le hm with rfl | hpos
    · simp
    · have hsq : (0 : ℤ) ≤ (m - 1) * m := mul_nonneg (by omega) (by omega)
      nlinarith
  · have habs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm.le
    rw [habs]
    have hsq : (0 : ℤ) ≤ (m + 1) * m := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith

/-- Only finitely many 5-tuples of integers have generalized pentagonal sum equal to `n`. -/
theorem fivePentagonal_finite (n : ℕ) :
    Finite {t : Fin 5 → ℤ // ∑ i : Fin 5, pentagonal (t i) = n} := by
  let S : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  let φ : {t : Fin 5 → ℤ // ∑ i : Fin 5, pentagonal (t i) = n} → (Fin 5 → S) := fun t i ↦
    ⟨t.1 i, Finset.mem_Icc.mpr <| by
      have hle : pentagonal (t.1 i) ≤ ∑ j : Fin 5, pentagonal (t.1 j) :=
        Finset.single_le_sum (f := fun j : Fin 5 ↦ pentagonal (t.1 j))
          (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [t.2] at hle
      have habs : ((t.1 i).natAbs : ℤ) ≤ n := by exact_mod_cast (natAbs_le_pentagonal _).trans hle
      omega⟩
  refine Finite.of_injective φ fun t₁ t₂ h ↦ Subtype.ext <| funext fun i ↦ ?_
  exact congrArg Subtype.val (congrFun h i)

private lemma summable_norm_pentagonal_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℤ ↦ ‖q ^ pentagonal m‖ := by
  have hgeom : Summable fun m : ℤ ↦ ‖q‖ ^ m.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨(summable_geometric_of_lt_one (norm_nonneg _) hq).congr fun n ↦ by
        rw [Int.natAbs_natCast],
      (summable_geometric_of_lt_one (norm_nonneg _) hq).congr fun n ↦ by
        rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
  refine .of_norm_bounded hgeom fun m ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (natAbs_le_pentagonal m)

/-- Remark 1 after `R5` (`‖q‖ < 1`): the fifth power of the generalized pentagonal generating
function expands as `∑' n : ℕ, (fivePentagonalCount n : ℂ) * q ^ n`. -/
theorem remark_R5_fivePentagonal_genfun {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, q ^ pentagonal m) ^ 5 = ∑' n : ℕ, (fivePentagonalCount n : ℂ) * q ^ n := by
  let f : ℤ → ℂ := fun m ↦ q ^ pentagonal m
  have hsn : Summable fun m : ℤ ↦ ‖f m‖ := summable_norm_pentagonal_pow hq
  have hs2 : Summable fun p : ℤ × ℤ ↦ ‖f p.1 * f p.2‖ := hsn.mul_norm hsn
  have hs3 : Summable fun p : ℤ × ℤ × ℤ ↦ ‖f p.1 * (f p.2.1 * f p.2.2)‖ := hsn.mul_norm hs2
  have hs4 : Summable fun p : ℤ × ℤ × ℤ × ℤ ↦ ‖f p.1 * (f p.2.1 * (f p.2.2.1 * f p.2.2.2))‖ :=
    hsn.mul_norm hs3
  have hs5 :
      Summable fun p : ℤ × ℤ × ℤ × ℤ × ℤ ↦
        ‖f p.1 * (f p.2.1 * (f p.2.2.1 * (f p.2.2.2.1 * f p.2.2.2.2)))‖ :=
    hsn.mul_norm hs4
  have hprod5 :
      (∑' m : ℤ, f m) ^ 5 =
        ∑' p : ℤ × ℤ × ℤ × ℤ × ℤ,
          f p.1 * (f p.2.1 * (f p.2.2.1 * (f p.2.2.2.1 * f p.2.2.2.2))) := by
    rw [show (∑' m : ℤ, f m) ^ 5 =
        (∑' m : ℤ, f m) * ((∑' m : ℤ, f m) * ((∑' m : ℤ, f m) *
          ((∑' m : ℤ, f m) * (∑' m : ℤ, f m)))) by ring]
    rw [tsum_mul_tsum_of_summable_norm hsn hsn]
    rw [tsum_mul_tsum_of_summable_norm hsn hs2]
    rw [tsum_mul_tsum_of_summable_norm hsn hs3]
    rw [tsum_mul_tsum_of_summable_norm hsn hs4]
  let e : (Fin 5 → ℤ) ≃ ℤ × ℤ × ℤ × ℤ × ℤ :=
    { toFun := fun t ↦ (t 0, t 1, t 2, t 3, t 4)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
      left_inv := fun t ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, d, e⟩ ↦ rfl }
  have hpi :
      (∑' p : ℤ × ℤ × ℤ × ℤ × ℤ,
          f p.1 * (f p.2.1 * (f p.2.2.1 * (f p.2.2.2.1 * f p.2.2.2.2)))) =
        ∑' t : Fin 5 → ℤ, q ^ (∑ i : Fin 5, pentagonal (t i)) := by
    rw [← e.tsum_eq]
    refine tsum_congr fun t ↦ ?_
    dsimp [e, f]
    rw [Fin.sum_univ_five, pow_add, pow_add, pow_add, pow_add]
    ring
  have hs_pi : Summable fun t : Fin 5 → ℤ ↦ q ^ (∑ i : Fin 5, pentagonal (t i)) := by
    have hs_norm_pi :
        Summable fun t : Fin 5 → ℤ ↦ ‖q ^ (∑ i : Fin 5, pentagonal (t i))‖ := by
      refine ((e.summable_iff).mpr hs5).congr fun t ↦ ?_
      dsimp [e, f]
      rw [Fin.sum_univ_five, pow_add, pow_add, pow_add, pow_add]
      ring_nf
    exact hs_norm_pi.of_norm
  have hfib := (hs_pi.hasSum.tsum_fiberwise fun t : Fin 5 → ℤ ↦ ∑ i : Fin 5, pentagonal (t i))
  rw [hprod5, hpi, ← hfib.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hfin : Finite ↑((fun t : Fin 5 → ℤ ↦ ∑ i : Fin 5, pentagonal (t i)) ⁻¹' {n}) :=
    fivePentagonal_finite n
  let inst : Fintype ↑((fun t : Fin 5 → ℤ ↦ ∑ i : Fin 5, pentagonal (t i)) ⁻¹' {n}) :=
    @Fintype.ofFinite _ hfin
  have hconst :
      (fun t : (fun t : Fin 5 → ℤ ↦ ∑ i : Fin 5, pentagonal (t i)) ⁻¹' {n} ↦
          q ^ (∑ i : Fin 5, pentagonal (t.1 i))) =
        fun _ ↦ q ^ n := by
    ext ⟨t, ht⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at ht
    rw [ht]
  rw [hconst, @tsum_fintype _ _ _ _ _ _ inst (fun _ ↦ q ^ n), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, fivePentagonalCount_def, ← @Nat.card_eq_fintype_card _ inst]
  rfl

/-- Connection of Remark 1 to Corollary `R5`(3): raising half the right-hand side of
`corollary_R5_pentagonal` to the fifth power yields the five-pentagonal generating function. -/
theorem remark_R5_fivePentagonal_from_corollary {q : ℂ} (hq : ‖q‖ < 1) :
    (((∏' k : ℕ, (1 - q ^ (3 * ((k + 1 : ℕ) : ℂ) / 4))) *
          ((∏' k : ℕ, (1 - q ^ ((6 * (k : ℂ) + 1) / 8)) * (1 - q ^ ((6 * (k : ℂ) + 5) / 8))) +
            (∏' k : ℕ,
              (1 + q ^ ((6 * (k : ℂ) + 1) / 8)) * (1 + q ^ ((6 * (k : ℂ) + 5) / 8))))) / 2) ^ 5 =
      ∑' n : ℕ, (fivePentagonalCount n : ℂ) * q ^ n := by
  rw [← corollary_R5_pentagonal hq, mul_div_cancel_left₀ _ two_ne_zero,
    remark_R5_fivePentagonal_genfun hq]

private lemma pentagonal_le_nine_mem {m : ℤ} (hm : pentagonal m ≤ 9) :
    m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
  have hnot_ge : ¬ 3 ≤ m := by
    intro h3
    have hmono : pentagonal 3 ≤ pentagonal m :=
      pentagonal_strictMonoOn.monotoneOn (by decide : (0 : ℤ) ≤ 3) (by omega : (0 : ℤ) ≤ m) h3
    have h12 : pentagonal 3 = 12 := by
      have h := two_mul_natCast_pentagonal 3
      omega
    omega
  have hnot_le : ¬ m ≤ -3 := by
    intro hm3
    have hanti : pentagonal (-3) ≤ pentagonal m :=
      pentagonal_strictAntiOn.antitoneOn (by omega : m ≤ (0 : ℤ)) (by decide : (-3 : ℤ) ≤ 0) hm3
    have h15 : pentagonal (-3) = 15 := by
      have h := two_mul_natCast_pentagonal (-3)
      omega
    omega
  have hm_lt : m ≤ 2 := by omega
  have hm_gt : -2 ≤ m := by omega
  interval_cases m <;> simp

private def pentSmallVals : Fin 5 → ℕ := ![7, 2, 0, 1, 5]

private def fivePentCountRec : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n =>
    ∑ j : Fin 5, if pentSmallVals j ≤ n then fivePentCountRec k (n - pentSmallVals j) else 0

private lemma card_fin_pent_eq_rec (k n : ℕ) :
    (Finset.univ.filter (fun u : Fin k → Fin 5 ↦ ∑ i : Fin k, pentSmallVals (u i) = n)).card =
      fivePentCountRec k n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp [fivePentCountRec]
    · simp [fivePentCountRec, hn, eq_comm]
  | succ k ih =>
    let e : (Fin (k + 1) → Fin 5) ≃ Fin 5 × (Fin k → Fin 5) :=
      { toFun := fun u ↦ (u 0, fun i ↦ u i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun u ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨a, v⟩ ↦ rfl }
    have hcard :
        (Finset.univ.filter (fun u : Fin (k + 1) → Fin 5 ↦
            ∑ i : Fin (k + 1), pentSmallVals (u i) = n)).card =
          (Finset.univ.filter (fun p : Fin 5 × (Fin k → Fin 5) ↦
            pentSmallVals p.1 + ∑ i : Fin k, pentSmallVals (p.2 i) = n)).card := by
      refine Finset.card_bij (fun u _ ↦ e u) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ e.injective h)
        (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simpa [e, Fin.sum_univ_succ] using hu
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simpa [e, Fin.sum_univ_succ] using hp
    rw [hcard]
    have hfib :
        (Finset.univ.filter (fun p : Fin 5 × (Fin k → Fin 5) ↦
            pentSmallVals p.1 + ∑ i : Fin k, pentSmallVals (p.2 i) = n)).card =
          ∑ j : Fin 5,
            (Finset.univ.filter (fun v : Fin k → Fin 5 ↦
              pentSmallVals j + ∑ i : Fin k, pentSmallVals (v i) = n)).card := by
      rw [← Fintype.card_subtype]
      have hsub :
          {p : Fin 5 × (Fin k → Fin 5) //
              pentSmallVals p.1 + ∑ i : Fin k, pentSmallVals (p.2 i) = n} ≃
            Σ j : Fin 5,
              {v : Fin k → Fin 5 //
                pentSmallVals j + ∑ i : Fin k, pentSmallVals (v i) = n} :=
        { toFun := fun ⟨⟨j, v⟩, hp⟩ ↦ ⟨j, ⟨v, hp⟩⟩
          invFun := fun ⟨j, ⟨v, hv⟩⟩ ↦ ⟨⟨j, v⟩, hv⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr hsub, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun j _ ↦ Fintype.card_subtype _
    rw [hfib, fivePentCountRec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [← ih (n - pentSmallVals j)]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      omega

private lemma fivePentagonalCount_eq_rec {n : ℕ} (hn : n ≤ 9) :
    fivePentagonalCount n = fivePentCountRec 5 n := by
  let g : Fin 5 → ℤ := ![-2, -1, 0, 1, 2]
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
  have hg_val (j : Fin 5) : pentagonal (g j) = pentSmallVals j := by
    have h := two_mul_natCast_pentagonal (g j)
    fin_cases j <;> (simp [g, pentSmallVals] at h ⊢; omega)
  let equivFin :
      {t : Fin 5 → ℤ // ∑ i : Fin 5, pentagonal (t i) = n} ≃
        {u : Fin 5 → Fin 5 // ∑ i : Fin 5, pentSmallVals (u i) = n} :=
    { toFun := fun ⟨t, ht⟩ ↦
        ⟨fun i ↦
          if h0 : t i = -2 then 0
          else if h1 : t i = -1 then 1
          else if h2 : t i = 0 then 2
          else if h3 : t i = 1 then 3
          else 4, by
          have hmem (i : Fin 5) : t i ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
            refine pentagonal_le_nine_mem (le_trans ?_ hn)
            rw [← ht]
            exact Finset.single_le_sum (f := fun j : Fin 5 ↦ pentagonal (t j))
              (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans ht
          have hi := hmem i
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with h | h | h | h | h <;>
            (have hp := two_mul_natCast_pentagonal (t i);
              simp [h, pentSmallVals] at hp ⊢; omega)⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨fun i ↦ g (u i), by
        rw [← hu]
        exact Finset.sum_congr rfl fun i _ ↦ hg_val (u i)⟩
      left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext <| funext fun i ↦ by
        have hmem : t i ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
          refine pentagonal_le_nine_mem (le_trans ?_ hn)
          rw [← ht]
          exact Finset.single_le_sum (f := fun j : Fin 5 ↦ pentagonal (t j))
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h <;> simp [h, g]
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
        generalize hu : u i = j
        fin_cases j <;> simp [g, hu] }
  rw [fivePentagonalCount_def, Nat.card_congr equivFin, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_fin_pent_eq_rec]

/-- Exact values of `fivePentagonalCount n` for `n = 0, ..., 9`:
`1, 5, 15, 30, 45, 56, 65, 85, 115, 150`. -/
theorem fivePentagonalCount_small :
    fivePentagonalCount 0 = 1 ∧
      fivePentagonalCount 1 = 5 ∧
      fivePentagonalCount 2 = 15 ∧
      fivePentagonalCount 3 = 30 ∧
      fivePentagonalCount 4 = 45 ∧
      fivePentagonalCount 5 = 56 ∧
      fivePentagonalCount 6 = 65 ∧
      fivePentagonalCount 7 = 85 ∧
      fivePentagonalCount 8 = 115 ∧
      fivePentagonalCount 9 = 150 := by
  rw [fivePentagonalCount_eq_rec (by decide), fivePentagonalCount_eq_rec (by decide),
    fivePentagonalCount_eq_rec (by decide), fivePentagonalCount_eq_rec (by decide),
    fivePentagonalCount_eq_rec (by decide), fivePentagonalCount_eq_rec (by decide),
    fivePentagonalCount_eq_rec (by decide), fivePentagonalCount_eq_rec (by decide),
    fivePentagonalCount_eq_rec (by decide), fivePentagonalCount_eq_rec (by decide)]
  decide

/-- Initial power series expansion of Remark 1 after `R5` (`‖q‖ < 1`):
`(∑' m : ℤ, q ^ pentagonal m) ^ 5 =`
`1 + 5q + 15q² + 30q³ + 45q⁴ + 56q⁵ + 65q⁶ + 85q⁷ + 115q⁸ + 150q⁹ +`
`∑' n : ℕ, fivePentagonalCount (n + 10) * q ^ (n + 10)`. -/
theorem remark_R5_fivePentagonal_expansion {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, q ^ pentagonal m) ^ 5 =
      (1 + 5 * q + 15 * q ^ 2 + 30 * q ^ 3 + 45 * q ^ 4 + 56 * q ^ 5 + 65 * q ^ 6 +
          85 * q ^ 7 + 115 * q ^ 8 + 150 * q ^ 9) +
        ∑' n : ℕ, (fivePentagonalCount (n + 10) : ℂ) * q ^ (n + 10) := by
  rw [remark_R5_fivePentagonal_genfun hq]
  let f : ℤ → ℂ := fun m ↦ q ^ pentagonal m
  have hsn : Summable fun m : ℤ ↦ ‖f m‖ := summable_norm_pentagonal_pow hq
  have hs2 : Summable fun p : ℤ × ℤ ↦ ‖f p.1 * f p.2‖ := hsn.mul_norm hsn
  have hs3 : Summable fun p : ℤ × ℤ × ℤ ↦ ‖f p.1 * (f p.2.1 * f p.2.2)‖ := hsn.mul_norm hs2
  have hs4 : Summable fun p : ℤ × ℤ × ℤ × ℤ ↦ ‖f p.1 * (f p.2.1 * (f p.2.2.1 * f p.2.2.2))‖ :=
    hsn.mul_norm hs3
  have hs5 :
      Summable fun p : ℤ × ℤ × ℤ × ℤ × ℤ ↦
        ‖f p.1 * (f p.2.1 * (f p.2.2.1 * (f p.2.2.2.1 * f p.2.2.2.2)))‖ :=
    hsn.mul_norm hs4
  let e : (Fin 5 → ℤ) ≃ ℤ × ℤ × ℤ × ℤ × ℤ :=
    { toFun := fun t ↦ (t 0, t 1, t 2, t 3, t 4)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
      left_inv := fun t ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, d, e⟩ ↦ rfl }
  have hs_pi : Summable fun t : Fin 5 → ℤ ↦ q ^ (∑ i : Fin 5, pentagonal (t i)) := by
    have hs_norm_pi :
        Summable fun t : Fin 5 → ℤ ↦ ‖q ^ (∑ i : Fin 5, pentagonal (t i))‖ := by
      refine ((e.summable_iff).mpr hs5).congr fun t ↦ ?_
      dsimp [e, f]
      rw [Fin.sum_univ_five, pow_add, pow_add, pow_add, pow_add]
      ring_nf
    exact hs_norm_pi.of_norm
  let a : ℕ → ℂ := fun n ↦ (fivePentagonalCount n : ℂ) * q ^ n
  have ha_sum : Summable a := by
    have hfib_sum :=
      (hs_pi.hasSum.tsum_fiberwise (fun t : Fin 5 → ℤ ↦ ∑ i : Fin 5, pentagonal (t i))).summable
    refine hfib_sum.congr fun n ↦ ?_
    have hfin : Finite ↑((fun t : Fin 5 → ℤ ↦ ∑ i : Fin 5, pentagonal (t i)) ⁻¹' {n}) :=
      fivePentagonal_finite n
    let inst : Fintype ↑((fun t : Fin 5 → ℤ ↦ ∑ i : Fin 5, pentagonal (t i)) ⁻¹' {n}) :=
      @Fintype.ofFinite _ hfin
    have hconst :
        (fun t : (fun t : Fin 5 → ℤ ↦ ∑ i : Fin 5, pentagonal (t i)) ⁻¹' {n} ↦
            q ^ (∑ i : Fin 5, pentagonal (t.1 i))) =
          fun _ ↦ q ^ n := by
      ext ⟨t, ht⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at ht
      rw [ht]
    dsimp [a]
    rw [hconst, @tsum_fintype _ _ _ _ _ _ inst (fun _ ↦ q ^ n), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, fivePentagonalCount_def, ← @Nat.card_eq_fintype_card _ inst]
    rfl
  rw [← ha_sum.sum_add_tsum_nat_add 10]
  congr 1
  simp only [a, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rcases fivePentagonalCount_small with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  push_cast
  ring

/-! ### Remark 2 after R5: Shifted quadratic generating function -/

/-- Remark 2 after `R5`: generating function for shifted quadratic exponents
`k₁ m² + k₂ m + k₃` (`q ≠ 0`, `‖q ^ (k₁ / 2)‖ < 1`). -/
theorem remark_R5_shifted_quadratic {q k₁ k₂ k₃ : ℂ} (hq₀ : q ≠ 0) (hk₁ : ‖q ^ (k₁ / 2)‖ < 1) :
    ∑' m : ℤ, q ^ (k₁ * (m : ℂ) ^ 2 + k₂ * (m : ℂ) + k₃) =
      q ^ k₃ *
        ((TauCeti.qPochhammerInf (q ^ ((k₁ + 2 * k₂) / 4)) (q ^ (k₁ / 2)) *
            TauCeti.qPochhammerInf (q ^ ((k₁ - 2 * k₂) / 4)) (q ^ (k₁ / 2)) *
            TauCeti.qPochhammerInf (q ^ (k₁ / 2)) (q ^ (k₁ / 2)) +
          TauCeti.qPochhammerInf (-q ^ ((k₁ + 2 * k₂) / 4)) (q ^ (k₁ / 2)) *
            TauCeti.qPochhammerInf (-q ^ ((k₁ - 2 * k₂) / 4)) (q ^ (k₁ / 2)) *
            TauCeti.qPochhammerInf (q ^ (k₁ / 2)) (q ^ (k₁ / 2))) / 2) := by
  have heq :
      (∑' m : ℤ, q ^ (k₁ * (m : ℂ) ^ 2 + k₂ * (m : ℂ) + k₃)) =
        q ^ k₃ * ∑' m : ℤ, q ^ (k₁ * (m : ℂ) ^ 2 + k₂ * (m : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← Complex.cpow_add _ _ hq₀, add_comm k₃]
  rw [heq, lemma_sn1 hq₀ hk₁]

end Papers.arxiv_2301_08879
