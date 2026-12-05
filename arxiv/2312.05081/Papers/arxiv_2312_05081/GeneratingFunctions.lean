module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Arndt-Carlitz
   compositions", arXiv:2312.05081 (v1), https://arxiv.org/abs/2312.05081v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Papers.arxiv_2312_05081.BivariateGF

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Univariate Generating Functions for Arndt-Carlitz Compositions

This module completes Sections 2 and 3 of Helmut Prodinger, *"Arndt-Carlitz compositions"*
(`arXiv:2312.05081v1`), solving the `2 × 2` linear system for `F(z, 1)` and `F(z, z)` whenever
`‖z‖ < 1 / 2` and `denomC z ≠ 0`, certifying `denomC z ≠ 0` by elementary bounds on the bootstrap
neighborhood `Metric.ball (0 : ℂ) (1 / 4)`, proving the convergent `HasSum` generating-function
identities for even-, odd-, and total-length Arndt-Carlitz compositions on `Metric.ball 0 (1 / 4)`
(upgraded to the full convergence disk `Metric.ball (0 : ℂ) rho` and `Metric.ball (0 : ℂ) (1 / 2)`
for `evenBivGF` in `Asymptotics.lean`), and linking them to `Combinatorics.ogf`.

## Main declarations

- `Papers.arxiv_2312_05081.evenBivGF_one_eq_evenGFC_of_denom_ne`,
  `Papers.arxiv_2312_05081.evenBivGF_self_eq_zzGFC_of_denom_ne`: `2 × 2` linear system solution
  for `‖z‖ < 1 / 2` with `denomC z ≠ 0`.
- `Papers.arxiv_2312_05081.denomC_ne_zero_of_norm_lt_quarter`,
  `Papers.arxiv_2312_05081.evenBivGF_one_eq_evenGFC`,
  `Papers.arxiv_2312_05081.evenBivGF_self_eq_zzGFC`: elementary bootstrap solution on
  `Metric.ball 0 (1 / 4)`.
- `Papers.arxiv_2312_05081.hasSum_evenCount_eq_evenGFC`,
  `Papers.arxiv_2312_05081.hasSum_oddCount_eq_oddGFC`,
  `Papers.arxiv_2312_05081.hasSum_totalCount_eq_totalGFC`: analytic generating-function
  identities for `arndtCarlitzEvenCount`, `arndtCarlitzOddCount`, and `arndtCarlitzTotalCount` on
  the bootstrap disk `Metric.ball 0 (1 / 4)` (upgraded to `Metric.ball 0 rho` in
  `Asymptotics.lean`).
- `Papers.arxiv_2312_05081.ArndtCarlitzComp`, `Papers.arxiv_2312_05081.ArndtCarlitzEvenComp`,
  `Papers.arxiv_2312_05081.ArndtCarlitzOddComp`,
  `Papers.arxiv_2312_05081.ogf_arndtCarlitzComp`,
  `Papers.arxiv_2312_05081.ogf_arndtCarlitzEvenComp`,
  `Papers.arxiv_2312_05081.ogf_arndtCarlitzOddComp`: canonical `Combinatorics.ogf` bridges.

## Source correspondence

- Section 2 (`2 × 2` linear system for `F(z, 1)`): `evenBivGF_one_eq_evenGFC_of_denom_ne`,
  `evenBivGF_one_eq_evenGFC`, `hasSum_evenCount_eq_evenGFC`.
- Section 3 (`F(z, z)` and odd-part generating function `z / (1 - z) + F(z, 1) * z / (1 - z) -
  F(z, z)`): `evenBivGF_self_eq_zzGFC_of_denom_ne`, `evenBivGF_self_eq_zzGFC`,
  `hasSum_oddCount_eq_oddGFC`, `hasSum_totalCount_eq_totalGFC`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_05081

open Complex Metric Set Filter Topology

/-! ### Solution of the `2 × 2` linear system on `Metric.ball 0 (1 / 4)` -/

private lemma norm_one_sub_ge_three_quarters {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (3 / 4 : ℝ) ≤ ‖1 - z‖ := by
  have h1 : (3 / 4 : ℝ) ≤ ‖(1 : ℂ)‖ - ‖z‖ := by rw [norm_one]; linarith
  exact h1.trans (norm_sub_norm_le 1 z)

private lemma norm_one_sub_pow_ge_fifteen_sixteenths {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) {m : ℕ}
    (hm : 2 ≤ m) : (15 / 16 : ℝ) ≤ ‖1 - z ^ m‖ := by
  have hpow : ‖z ^ m‖ ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have htri : 1 - (1 / 4 : ℝ) ^ 2 ≤ ‖(1 : ℂ)‖ - ‖z ^ m‖ := by rw [norm_one]; linarith
  linarith [htri.trans (norm_sub_norm_le 1 (z ^ m))]

private lemma norm_alpha1C_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖alpha1C z‖ ≤ 16 / 75 := by
  have hz2 : ‖z‖ ≤ 1 / 2 := by linarith
  have h1z := norm_one_sub_ge_three_quarters hz
  have hsum_term : ∀ k : ℕ, ‖alpha1Term z k‖ ≤ (4 / 25 : ℝ) * (1 / 16) ^ k := by
    intro k
    rw [alpha1Term_def, norm_div, norm_mul, norm_pow]
    have h1 := norm_one_sub_pow_ge_fifteen_sixteenths hz (m := 2 * k + 2) (by omega)
    have h2 : (5 / 12 : ℝ) ≤ ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1))‖ := by
      simpa using prod_one_sub_ge_five_twelfths hz2 (u := 1) (by norm_num) k
    have hden : (25 / 64 : ℝ) ≤
        ‖1 - z ^ (2 * k + 2)‖ * ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1))‖ := by nlinarith
    have hnum : ‖z‖ ^ (2 * k + 2) ≤ (1 / 16 : ℝ) * (1 / 16) ^ k := by
      calc ‖z‖ ^ (2 * k + 2) ≤ (1 / 4 : ℝ) ^ (2 * k + 2) :=
            pow_le_pow_left₀ (norm_nonneg _) hz _
        _ = (1 / 16 : ℝ) * (1 / 16) ^ k := by
            rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add, pow_mul]; norm_num
    calc ‖z‖ ^ (2 * k + 2) /
          (‖1 - z ^ (2 * k + 2)‖ * ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1))‖)
        ≤ ((1 / 16 : ℝ) * (1 / 16) ^ k) / (25 / 64) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = (4 / 25 : ℝ) * (1 / 16) ^ k := by ring
  have hgeom : Summable fun k : ℕ => (4 / 25 : ℝ) * (1 / 16) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm : Summable fun k : ℕ => ‖alpha1Term z k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hsum_term hgeom
  rw [alpha1C_def, norm_mul, norm_div]
  have hts : ‖∑' k, alpha1Term z k‖ ≤ 64 / 375 := by
    refine (norm_tsum_le_tsum_norm hnorm).trans
      ((hnorm.tsum_le_tsum hsum_term hgeom).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hfrac : ‖z‖ / ‖1 - z‖ ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [norm_nonneg (∑' k, alpha1Term z k), div_nonneg (norm_nonneg z) (norm_nonneg (1 - z))]

private lemma norm_alphaZZC_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖alphaZZC z‖ ≤ 4 / 75 := by
  have hz2 : ‖z‖ ≤ 1 / 2 := by linarith
  have h1z := norm_one_sub_ge_three_quarters hz
  have hsum_term : ∀ k : ℕ, ‖alphaZZTerm z k‖ ≤ (1 / 25 : ℝ) * (1 / 16) ^ k := by
    intro k
    rw [alphaZZTerm_def, norm_div, norm_mul, norm_pow]
    have h1 := norm_one_sub_pow_ge_fifteen_sixteenths hz (m := 2 * k + 3) (by omega)
    have h2 : (5 / 12 : ℝ) ≤ ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 2))‖ := by
      simpa [pow_succ] using prod_one_sub_ge_five_twelfths hz2 (u := z) (by linarith) k
    have hden : (25 / 64 : ℝ) ≤
        ‖1 - z ^ (2 * k + 3)‖ * ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 2))‖ := by nlinarith
    have hnum : ‖z‖ ^ (2 * k + 3) ≤ (1 / 64 : ℝ) * (1 / 16) ^ k := by
      calc ‖z‖ ^ (2 * k + 3) ≤ (1 / 4 : ℝ) ^ (2 * k + 3) :=
            pow_le_pow_left₀ (norm_nonneg _) hz _
        _ = (1 / 64 : ℝ) * (1 / 16) ^ k := by
            rw [show 2 * k + 3 = 3 + 2 * k by omega, pow_add, pow_mul]; norm_num
    calc ‖z‖ ^ (2 * k + 3) /
          (‖1 - z ^ (2 * k + 3)‖ * ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 2))‖)
        ≤ ((1 / 64 : ℝ) * (1 / 16) ^ k) / (25 / 64) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = (1 / 25 : ℝ) * (1 / 16) ^ k := by ring
  have hgeom : Summable fun k : ℕ => (1 / 25 : ℝ) * (1 / 16) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm : Summable fun k : ℕ => ‖alphaZZTerm z k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hsum_term hgeom
  rw [alphaZZC_def, norm_mul, norm_div]
  have hts : ‖∑' k, alphaZZTerm z k‖ ≤ 16 / 375 := by
    refine (norm_tsum_le_tsum_norm hnorm).trans
      ((hnorm.tsum_le_tsum hsum_term hgeom).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hfrac : ‖z‖ / ‖1 - z‖ ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [norm_nonneg (∑' k, alphaZZTerm z k), div_nonneg (norm_nonneg z) (norm_nonneg (1 - z))]

private lemma norm_beta1C_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖beta1C z‖ ≤ 16 / 25 := by
  have hz2 : ‖z‖ ≤ 1 / 2 := by linarith
  have hsum_term : ∀ k : ℕ, ‖beta1Term z k‖ ≤ (12 / 5 : ℝ) * (1 / 4) * (1 / 16) ^ k := by
    intro k
    rw [beta1Term_def, norm_neg, norm_div, norm_pow]
    have h2 : (5 / 12 : ℝ) ≤ ‖∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 1))‖ := by
      simpa using prod_one_sub_ge_five_twelfths hz2 (u := 1) (by norm_num) (k + 1)
    have hnum : ‖z‖ ^ (2 * k + 1) ≤ (1 / 4 : ℝ) * (1 / 16) ^ k := by
      calc ‖z‖ ^ (2 * k + 1) ≤ (1 / 4 : ℝ) ^ (2 * k + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hz _
        _ = (1 / 4 : ℝ) * (1 / 16) ^ k := by
            rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_mul]; norm_num
    calc ‖z‖ ^ (2 * k + 1) / ‖∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 1))‖
        ≤ ((1 / 4 : ℝ) * (1 / 16) ^ k) / (5 / 12) :=
          div_le_div₀ (by positivity) hnum (by norm_num) h2
      _ = (12 / 5 : ℝ) * (1 / 4) * (1 / 16) ^ k := by ring
  have hgeom : Summable fun k : ℕ => (12 / 5 : ℝ) * (1 / 4) * (1 / 16) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm : Summable fun k : ℕ => ‖beta1Term z k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hsum_term hgeom
  rw [beta1C_def]
  refine (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum hsum_term hgeom).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma norm_betaZZC_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖betaZZC z‖ ≤ 4 / 25 := by
  have hz2 : ‖z‖ ≤ 1 / 2 := by linarith
  have hsum_term : ∀ k : ℕ, ‖betaZZTerm z k‖ ≤ (12 / 5 : ℝ) * (1 / 16) * (1 / 16) ^ k := by
    intro k
    rw [betaZZTerm_def, norm_neg, norm_div, norm_pow]
    have h2 : (5 / 12 : ℝ) ≤ ‖∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 2))‖ := by
      simpa [pow_succ] using prod_one_sub_ge_five_twelfths hz2 (u := z) (by linarith) (k + 1)
    have hnum : ‖z‖ ^ (2 * k + 2) ≤ (1 / 16 : ℝ) * (1 / 16) ^ k := by
      calc ‖z‖ ^ (2 * k + 2) ≤ (1 / 4 : ℝ) ^ (2 * k + 2) :=
            pow_le_pow_left₀ (norm_nonneg _) hz _
        _ = (1 / 16 : ℝ) * (1 / 16) ^ k := by
            rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add, pow_mul]; norm_num
    calc ‖z‖ ^ (2 * k + 2) / ‖∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 2))‖
        ≤ ((1 / 16 : ℝ) * (1 / 16) ^ k) / (5 / 12) :=
          div_le_div₀ (by positivity) hnum (by norm_num) h2
      _ = (12 / 5 : ℝ) * (1 / 16) * (1 / 16) ^ k := by ring
  have hgeom : Summable fun k : ℕ => (12 / 5 : ℝ) * (1 / 16) * (1 / 16) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm : Summable fun k : ℕ => ‖betaZZTerm z k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hsum_term hgeom
  rw [betaZZC_def]
  refine (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum hsum_term hgeom).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- `denomC z ≠ 0` throughout the elementary bootstrap neighborhood
`Metric.ball (0 : ℂ) (1 / 4)` (upgraded to `Metric.ball (0 : ℂ) rho` in `Asymptotics.lean`). -/
theorem denomC_ne_zero_of_norm_lt_quarter {z : ℂ} (hz : ‖z‖ < 1 / 4) : denomC z ≠ 0 := by
  have ha1 := norm_alpha1C_le hz.le
  have hazz := norm_alphaZZC_le hz.le
  have hb1 := norm_beta1C_le hz.le
  have hbzz := norm_betaZZC_le hz.le
  have h1a : 59 / 75 ≤ ‖1 - alpha1C z‖ := by
    have htri : 59 / 75 ≤ ‖(1 : ℂ)‖ - ‖alpha1C z‖ := by rw [norm_one]; linarith
    exact htri.trans (norm_sub_norm_le 1 (alpha1C z))
  have h1b : 21 / 25 ≤ ‖1 - betaZZC z‖ := by
    have htri : 21 / 25 ≤ ‖(1 : ℂ)‖ - ‖betaZZC z‖ := by rw [norm_one]; linarith
    exact htri.trans (norm_sub_norm_le 1 (betaZZC z))
  have hprod1 : (59 / 75 : ℝ) * (21 / 25) ≤ ‖(1 - alpha1C z) * (1 - betaZZC z)‖ := by
    rw [norm_mul]; nlinarith
  have hprod2 : ‖alphaZZC z * beta1C z‖ ≤ (4 / 75 : ℝ) * (16 / 25) := by
    rw [norm_mul]; nlinarith [norm_nonneg (alphaZZC z), norm_nonneg (beta1C z)]
  have hdet_eq : denomC z = (1 - alpha1C z) * (1 - betaZZC z) - alphaZZC z * beta1C z := by
    rw [denomC_def]; ring
  have hge : 1175 / 1875 ≤ ‖denomC z‖ := by
    rw [hdet_eq]
    have htri := norm_sub_norm_le ((1 - alpha1C z) * (1 - betaZZC z)) (alphaZZC z * beta1C z)
    linarith
  intro h0; rw [h0, norm_zero] at hge; linarith

/-- Closed-form solution `F(z, 1) = evenGFC z` of the `2 × 2` linear system for all
`‖z‖ < 1 / 2` with `denomC z ≠ 0` (Section 2 of `arXiv:2312.05081v1`). -/
theorem evenBivGF_one_eq_evenGFC_of_denom_ne {z : ℂ} (hz : ‖z‖ < 1 / 2)
    (hdet : denomC z ≠ 0) : evenBivGF z 1 = evenGFC z := by
  have heq1 := evenBivGF_eq_alpha_beta hz (u := 1) (by norm_num)
  have heqz := evenBivGF_eq_alpha_beta hz (u := z) (by linarith)
  rw [alphaC_one, betaC_one] at heq1
  rw [alphaC_self, betaC_self] at heqz
  rw [evenGFC_def]
  apply eq_div_of_mul_eq hdet
  rw [num1C_def, denomC_def]
  linear_combination (1 - betaZZC z) * heq1 + beta1C z * heqz

/-- Closed-form solution `F(z, z) = zzGFC z` of the `2 × 2` linear system for all
`‖z‖ < 1 / 2` with `denomC z ≠ 0` (Section 3 of `arXiv:2312.05081v1`). -/
theorem evenBivGF_self_eq_zzGFC_of_denom_ne {z : ℂ} (hz : ‖z‖ < 1 / 2)
    (hdet : denomC z ≠ 0) : evenBivGF z z = zzGFC z := by
  have heq1 := evenBivGF_eq_alpha_beta hz (u := 1) (by norm_num)
  have heqz := evenBivGF_eq_alpha_beta hz (u := z) (by linarith)
  rw [alphaC_one, betaC_one] at heq1
  rw [alphaC_self, betaC_self] at heqz
  rw [zzGFC_def]
  apply eq_div_of_mul_eq hdet
  rw [numZZC_def, denomC_def]
  linear_combination alphaZZC z * heq1 + (1 - alpha1C z) * heqz

/-- Closed-form solution `F(z, 1) = evenGFC z` on the elementary bootstrap neighborhood
`‖z‖ < 1 / 4` (Section 2 of `arXiv:2312.05081v1`; upgraded to `Metric.ball (0 : ℂ) (1 / 2)` in
`Asymptotics.lean`). -/
theorem evenBivGF_one_eq_evenGFC {z : ℂ} (hz : ‖z‖ < 1 / 4) : evenBivGF z 1 = evenGFC z :=
  evenBivGF_one_eq_evenGFC_of_denom_ne (by linarith) (denomC_ne_zero_of_norm_lt_quarter hz)

/-- Closed-form solution `F(z, z) = zzGFC z` on the elementary bootstrap neighborhood
`‖z‖ < 1 / 4` (Section 3 of `arXiv:2312.05081v1`; upgraded to `Metric.ball (0 : ℂ) (1 / 2)` in
`Asymptotics.lean`). -/
theorem evenBivGF_self_eq_zzGFC {z : ℂ} (hz : ‖z‖ < 1 / 4) : evenBivGF z z = zzGFC z :=
  evenBivGF_self_eq_zzGFC_of_denom_ne (by linarith) (denomC_ne_zero_of_norm_lt_quarter hz)

/-! ### Univariate generating functions for even, odd, and total counts (Sections 2 & 3) -/

private lemma summable_evenCount_mul_pow {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable fun n : ℕ => (arndtCarlitzEvenCount n : ℂ) * z ^ n := by
  have hr : 2 * ‖z‖ < 1 := by linarith
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr) fun n => ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  calc (arndtCarlitzEvenCount n : ℝ) * ‖z‖ ^ n ≤ (2 : ℝ) ^ n * ‖z‖ ^ n := by
        gcongr; exact_mod_cast arndtCarlitzEvenCount_le_two_pow n
    _ = (2 * ‖z‖) ^ n := by rw [mul_pow]

/-- Analytic generating-function identity `∑_{n ≥ 0} evenCount(n) z^n = evenGFC(z)` on the
elementary bootstrap neighborhood `Metric.ball (0 : ℂ) (1 / 4)` (upgraded to the full convergence
disk `Metric.ball (0 : ℂ) rho` in `Asymptotics.lean`). -/
theorem hasSum_evenCount_eq_evenGFC {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    HasSum (fun n : ℕ => (arndtCarlitzEvenCount n : ℂ) * z ^ n) (evenGFC z) := by
  rw [mem_ball_zero_iff] at hz
  have hsum := summable_evenCount_mul_pow (by linarith : ‖z‖ < 1 / 2)
  rw [← evenBivGF_one_eq_evenGFC hz, evenBivGF_one_eq_tsum (by linarith)]
  exact hsum.hasSum

private lemma tsum_single_part_eq {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (if 1 ≤ n then (1 : ℂ) else 0) * z ^ n) ∧
      (∑' n : ℕ, (if 1 ≤ n then (1 : ℂ) else 0) * z ^ n) = z / (1 - z) := by
  have hs : Summable fun n : ℕ => (if 1 ≤ n then (1 : ℂ) else 0) * z ^ n :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz) fun n => by
      split_ifs <;> simp [norm_pow]
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_mul, zero_add,
    le_add_iff_nonneg_left, zero_le, one_mul]
  have hrew : (fun m : ℕ => z ^ (m + 1)) = fun m => z * z ^ m := by ext m; rw [pow_succ']
  rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hz]; ring

private lemma summable_even_conv_norm {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable fun p : ℕ × ℕ =>
      ‖if 1 ≤ p.2 then (arndtCarlitzEvenCount p.1 : ℂ) * z ^ (p.1 + p.2) else 0‖ := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hr : 2 * ‖z‖ < 1 := by linarith
  let E2 : ℕ × ℕ → ℂ := fun p =>
    if 1 ≤ p.2 then (arndtCarlitzEvenCount p.1 : ℂ) * z ^ (p.1 + p.2) else 0
  have hs_m : ∀ m : ℕ, Summable fun a : ℕ => ‖E2 (m, a)‖ := fun m => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) hz1).mul_left
        ((arndtCarlitzEvenCount m : ℝ) * ‖z‖ ^ m))
    dsimp only [E2]; split_ifs with ha
    · rw [norm_mul, Complex.norm_natCast, norm_pow, pow_add]; exact le_of_eq (by ring)
    · rw [norm_zero]; positivity
  refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hs_m, ?_⟩
  have hrow : ∀ m : ℕ, (∑' a : ℕ, ‖E2 (m, a)‖) ≤ (‖z‖ / (1 - ‖z‖)) * (2 * ‖z‖) ^ m := by
    intro m
    rw [← (hs_m m).sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [E2, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, norm_zero, zero_add,
      le_add_iff_nonneg_left, zero_le]
    have hrew : (fun d : ℕ => ‖(arndtCarlitzEvenCount m : ℂ) * z ^ (m + (d + 1))‖) =
        fun d => ((arndtCarlitzEvenCount m : ℝ) * ‖z‖ ^ (m + 1)) * ‖z‖ ^ d := by
      ext d; rw [norm_mul, Complex.norm_natCast, norm_pow,
        show m + (d + 1) = m + 1 + d by omega, pow_add]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hz1, pow_succ', mul_pow]
    have hev : (arndtCarlitzEvenCount m : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast arndtCarlitzEvenCount_le_two_pow m
    have h1nz : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have hdiv : ((arndtCarlitzEvenCount m : ℝ) * (‖z‖ * ‖z‖ ^ m)) * (1 - ‖z‖)⁻¹ ≤
        ((2 : ℝ) ^ m * (‖z‖ * ‖z‖ ^ m)) * (1 - ‖z‖)⁻¹ := by gcongr
    refine hdiv.trans_eq ?_; ring
  exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hrow
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left _)

private lemma summable_even_conv_prod {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable fun p : ℕ × ℕ =>
      if 1 ≤ p.2 then (arndtCarlitzEvenCount p.1 : ℂ) * z ^ (p.1 + p.2) else 0 :=
  Summable.of_norm (summable_even_conv_norm hz)

private lemma tsum_even_conv_eq {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable (fun n : ℕ => (∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ)) * z ^ n) ∧
      (∑' n : ℕ, (∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ)) * z ^ n) =
        evenGFC z * (z / (1 - z)) := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hz2 : ‖z‖ < 1 / 2 := by linarith
  let E2 : ℕ × ℕ → ℂ := fun p =>
    if 1 ≤ p.2 then (arndtCarlitzEvenCount p.1 : ℂ) * z ^ (p.1 + p.2) else 0
  have hE2_sum : Summable E2 := summable_even_conv_prod hz
  have hE2_norm : Summable fun p => ‖E2 p‖ := summable_even_conv_norm hz
  have hs_even_conv : Summable fun n : ℕ =>
      (∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ)) * z ^ n := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by positivity) (by linarith : 2 * ‖z‖ < 1)) fun n => ?_
    rw [norm_mul, norm_pow]
    have hsum_le : ‖∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ)‖ ≤ (2 : ℝ) ^ n := by
      calc ‖∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ)‖
          ≤ ∑ a ∈ Finset.Icc 1 n, ‖(arndtCarlitzEvenCount (n - a) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.Icc 1 n, (2 : ℝ) ^ (n - a) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [Complex.norm_natCast]; exact_mod_cast arndtCarlitzEvenCount_le_two_pow (n - a)
        _ = ∑ k ∈ Finset.range n, (2 : ℝ) ^ k := by
            refine Finset.sum_bij (fun a _ => n - a)
              (fun a ha => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ha; omega))
              (fun a₁ ha₁ a₂ ha₂ h => by
                rw [Finset.mem_Icc] at ha₁ ha₂; omega)
              (fun k hk => ⟨n - k, Finset.mem_Icc.mpr
                ⟨by rw [Finset.mem_range] at hk; omega, by omega⟩,
                by rw [Finset.mem_range] at hk; omega⟩)
              (fun _ _ => rfl)
        _ ≤ (2 : ℝ) ^ n := by
            have hgeom : (∑ k ∈ Finset.range n, (2 : ℝ) ^ k) = (2 : ℝ) ^ n - 1 := by
              have := geom_sum_mul (2 : ℝ) n; linarith
            linarith
    calc ‖∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ)‖ * ‖z‖ ^ n
        ≤ (2 : ℝ) ^ n * ‖z‖ ^ n := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = (2 * ‖z‖) ^ n := by rw [mul_pow]
  refine ⟨hs_even_conv, ?_⟩
  let GE : ℕ × (ℕ × ℕ) → ℂ := fun q => if q.2.1 + q.2.2 = q.1 then E2 q.2 else 0
  have hGE_supp : ∀ n : ℕ, ∀ p ∉ Finset.range (n + 1) ×ˢ Finset.range (n + 1), GE (n, p) = 0 := by
    intro n p hp; dsimp only [GE]; split_ifs with heq
    · exfalso; apply hp; simp only [Finset.mem_product, Finset.mem_range]; omega
    · rfl
  have hGE_row_norm : ∀ n : ℕ, Summable fun p : ℕ × ℕ => ‖GE (n, p)‖ := fun n =>
    summable_of_ne_finset_zero (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1))
      fun p hp => by rw [hGE_supp n p hp, norm_zero]
  have hGE_sum : Summable GE := by
    refine Summable.of_norm
      ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hGE_row_norm, ?_⟩)
    refine summable_of_sum_range_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (c := ∑' p : ℕ × ℕ, ‖E2 p‖) fun N => ?_
    rw [← Summable.tsum_finsetSum fun n _ => hGE_row_norm n]
    refine (summable_sum fun n _ => hGE_row_norm n).tsum_le_tsum (fun p => ?_) hE2_norm
    have hle : (∑ n ∈ Finset.range N, ‖GE (n, p)‖) ≤
        ∑ n ∈ Finset.range N, if p.1 + p.2 = n then ‖E2 p‖ else 0 :=
      Finset.sum_le_sum fun n _ => by dsimp only [GE]; split_ifs <;> simp
    refine hle.trans ?_
    rw [Finset.sum_ite_eq (Finset.range N) (p.1 + p.2) (fun _ => ‖E2 p‖)]
    split_ifs <;> simp
  have hfib_e : ∀ n : ℕ,
      (∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ)) * z ^ n =
        ∑' p : ℕ × ℕ, GE (n, p) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1)) (hGE_supp n),
      Finset.sum_product, Finset.sum_comm, Finset.sum_mul]
    have ha_sum :
        (∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ) * z ^ n) =
          ∑ a ∈ Finset.range (n + 1),
            if 1 ≤ a then (arndtCarlitzEvenCount (n - a) : ℂ) * z ^ n else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [ha_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    symm
    refine (Finset.sum_eq_single (n - a) ?_ ?_).trans ?_
    · intro m _ hm
      have hne : m + a ≠ n := by omega
      simp only [GE, hne, ↓reduceIte]
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
    · have hadd : n - a + a = n := by omega
      simp only [GE, E2, hadd, ↓reduceIte]
  simp_rw [hfib_e]
  have hlhs : (∑' n : ℕ, ∑' p : ℕ × ℕ, GE (n, p)) = ∑' q : ℕ × (ℕ × ℕ), GE q :=
    hGE_sum.tsum_prod.symm
  rw [hlhs, ← (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq GE]
  simp_rw [Equiv.prodComm_apply]
  rw [hGE_sum.prod_symm.tsum_prod]
  simp_rw [Prod.swap_prod_mk]
  have hE2_eq : (∑' p : ℕ × ℕ, ∑' n : ℕ, GE (n, p)) = ∑' p : ℕ × ℕ, E2 p := by
    congr 1; ext p
    rw [tsum_eq_single (p.1 + p.2) (fun n hn => by simp only [GE, hn.symm, ↓reduceIte])]
    simp only [GE, ↓reduceIte]
  rw [hE2_eq, hE2_sum.tsum_prod]
  have hrow_e : ∀ m : ℕ, (∑' a : ℕ, E2 (m, a)) =
      ((arndtCarlitzEvenCount m : ℂ) * z ^ m) * (z / (1 - z)) := by
    intro m
    have hs_m := hE2_sum.prod_factor m
    rw [← hs_m.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [E2, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_add,
      le_add_iff_nonneg_left, zero_le]
    have hrew : (fun d : ℕ => (arndtCarlitzEvenCount m : ℂ) * z ^ (m + (d + 1))) =
        fun d => ((arndtCarlitzEvenCount m : ℂ) * z ^ (m + 1)) * z ^ d := by
      ext d; rw [show m + (d + 1) = m + 1 + d by omega, pow_add]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hz1, pow_succ']; ring
  simp_rw [hrow_e, tsum_mul_right, ← evenBivGF_one_eq_tsum hz2, evenBivGF_one_eq_evenGFC hz]

private lemma slice_last_sum_le_evenCount (m a : ℕ) (ha : 1 ≤ a) :
    (∑ k ∈ Finset.Icc 1 m, arndtCarlitzSliceLastCount k m a) ≤ arndtCarlitzEvenCount m := by
  by_cases ham : a ≤ m
  · rw [arndtCarlitzEvenCount_eq_sum_sliceCount]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [arndtCarlitzSliceCount_eq_sum_last_of_pos (by omega)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨ha, ham⟩)
  · have hz0 : (∑ k ∈ Finset.Icc 1 m, arndtCarlitzSliceLastCount k m a) = 0 :=
      Finset.sum_eq_zero fun k _ =>
        arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inr (by omega)))
    rw [hz0]; exact Nat.zero_le _

private lemma tsum_zz_conv_eq {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable (fun n : ℕ =>
      (∑ a ∈ Finset.Icc 1 n,
        (∑ k ∈ Finset.Icc 1 (n - a), (arndtCarlitzSliceLastCount k (n - a) a : ℂ))) * z ^ n) ∧
      (∑' n : ℕ, (∑ a ∈ Finset.Icc 1 n,
        (∑ k ∈ Finset.Icc 1 (n - a), (arndtCarlitzSliceLastCount k (n - a) a : ℂ))) * z ^ n) =
        zzGFC z := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hz2 : ‖z‖ < 1 / 2 := by linarith
  have hE2_norm := summable_even_conv_norm hz
  let S3 : ℕ × ℕ → ℂ := fun p =>
    if 1 ≤ p.2 then (∑ k ∈ Finset.Icc 1 p.1, (arndtCarlitzSliceLastCount k p.1 p.2 : ℂ)) *
      z ^ (p.1 + p.2) else 0
  have hS3_norm : Summable fun p : ℕ × ℕ => ‖S3 p‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, a⟩ => ?_) hE2_norm
    dsimp only [S3]; split_ifs with ha
    · rw [← Nat.cast_sum]
      simp only [norm_mul, Complex.norm_natCast, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast slice_last_sum_le_evenCount m a ha
    · exact le_rfl
  have hS3_sum : Summable S3 := Summable.of_norm hS3_norm
  have hs_zz_conv : Summable fun n : ℕ =>
      (∑ a ∈ Finset.Icc 1 n,
        (∑ k ∈ Finset.Icc 1 (n - a), (arndtCarlitzSliceLastCount k (n - a) a : ℂ))) * z ^ n := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by positivity) (by linarith : 2 * ‖z‖ < 1)) fun n => ?_
    rw [norm_mul, norm_pow]
    have hsum_le : ‖∑ a ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n - a),
          (arndtCarlitzSliceLastCount k (n - a) a : ℂ)‖ ≤ (2 : ℝ) ^ n := by
      calc ‖∑ a ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n - a),
            (arndtCarlitzSliceLastCount k (n - a) a : ℂ)‖
          ≤ ∑ a ∈ Finset.Icc 1 n, ‖∑ k ∈ Finset.Icc 1 (n - a),
              (arndtCarlitzSliceLastCount k (n - a) a : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            rw [Finset.mem_Icc] at ha
            rw [← Nat.cast_sum, Complex.norm_natCast]
            exact_mod_cast slice_last_sum_le_evenCount (n - a) a ha.1
        _ = ∑ k ∈ Finset.range n, (arndtCarlitzEvenCount k : ℝ) := by
            refine Finset.sum_bij (fun a _ => n - a)
              (fun a ha => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ha; omega))
              (fun a₁ ha₁ a₂ ha₂ h => by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
              (fun k hk => ⟨n - k, Finset.mem_Icc.mpr
                ⟨by rw [Finset.mem_range] at hk; omega, by omega⟩,
                by rw [Finset.mem_range] at hk; omega⟩)
              (fun _ _ => rfl)
        _ ≤ ∑ k ∈ Finset.range n, (2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ => by exact_mod_cast arndtCarlitzEvenCount_le_two_pow k
        _ ≤ (2 : ℝ) ^ n := by
            have hgeom : (∑ k ∈ Finset.range n, (2 : ℝ) ^ k) = (2 : ℝ) ^ n - 1 := by
              have := geom_sum_mul (2 : ℝ) n; linarith
            linarith
    calc ‖∑ a ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n - a),
          (arndtCarlitzSliceLastCount k (n - a) a : ℂ)‖ * ‖z‖ ^ n
        ≤ (2 : ℝ) ^ n * ‖z‖ ^ n := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = (2 * ‖z‖) ^ n := by rw [mul_pow]
  refine ⟨hs_zz_conv, ?_⟩
  let GS : ℕ × (ℕ × ℕ) → ℂ := fun q => if q.2.1 + q.2.2 = q.1 then S3 q.2 else 0
  have hGS_supp : ∀ n : ℕ, ∀ p ∉ Finset.range (n + 1) ×ˢ Finset.range (n + 1), GS (n, p) = 0 := by
    intro n p hp; dsimp only [GS]; split_ifs with heq
    · exfalso; apply hp; simp only [Finset.mem_product, Finset.mem_range]; omega
    · rfl
  have hGS_row_norm : ∀ n : ℕ, Summable fun p : ℕ × ℕ => ‖GS (n, p)‖ := fun n =>
    summable_of_ne_finset_zero (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1))
      fun p hp => by rw [hGS_supp n p hp, norm_zero]
  have hGS_sum : Summable GS := by
    refine Summable.of_norm
      ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hGS_row_norm, ?_⟩)
    refine summable_of_sum_range_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (c := ∑' p : ℕ × ℕ, ‖S3 p‖) fun N => ?_
    rw [← Summable.tsum_finsetSum fun n _ => hGS_row_norm n]
    refine (summable_sum fun n _ => hGS_row_norm n).tsum_le_tsum (fun p => ?_) hS3_norm
    have hle : (∑ n ∈ Finset.range N, ‖GS (n, p)‖) ≤
        ∑ n ∈ Finset.range N, if p.1 + p.2 = n then ‖S3 p‖ else 0 :=
      Finset.sum_le_sum fun n _ => by dsimp only [GS]; split_ifs <;> simp
    refine hle.trans ?_
    rw [Finset.sum_ite_eq (Finset.range N) (p.1 + p.2) (fun _ => ‖S3 p‖)]
    split_ifs <;> simp
  have hfib_s : ∀ n : ℕ,
      (∑ a ∈ Finset.Icc 1 n,
        (∑ k ∈ Finset.Icc 1 (n - a), (arndtCarlitzSliceLastCount k (n - a) a : ℂ))) * z ^ n =
        ∑' p : ℕ × ℕ, GS (n, p) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1)) (hGS_supp n),
      Finset.sum_product, Finset.sum_comm, Finset.sum_mul]
    have ha_sum :
        (∑ a ∈ Finset.Icc 1 n,
          (∑ k ∈ Finset.Icc 1 (n - a), (arndtCarlitzSliceLastCount k (n - a) a : ℂ)) * z ^ n) =
        ∑ a ∈ Finset.range (n + 1),
          if 1 ≤ a then (∑ k ∈ Finset.Icc 1 (n - a),
            (arndtCarlitzSliceLastCount k (n - a) a : ℂ)) * z ^ n else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [ha_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    symm
    refine (Finset.sum_eq_single (n - a) ?_ ?_).trans ?_
    · intro m _ hm
      have hne : m + a ≠ n := by omega
      simp only [GS, hne, ↓reduceIte]
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
    · have hadd : n - a + a = n := by omega
      simp only [GS, S3, hadd, ↓reduceIte]
  simp_rw [hfib_s]
  have hlhs : (∑' n : ℕ, ∑' p : ℕ × ℕ, GS (n, p)) = ∑' q : ℕ × (ℕ × ℕ), GS q :=
    hGS_sum.tsum_prod.symm
  rw [hlhs, ← (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq GS]
  simp_rw [Equiv.prodComm_apply]
  rw [hGS_sum.prod_symm.tsum_prod]
  simp_rw [Prod.swap_prod_mk]
  have hS3_eq : (∑' p : ℕ × ℕ, ∑' n : ℕ, GS (n, p)) = ∑' p : ℕ × ℕ, S3 p := by
    congr 1; ext p
    rw [tsum_eq_single (p.1 + p.2) (fun n hn => by simp only [GS, hn.symm, ↓reduceIte])]
    simp only [GS, ↓reduceIte]
  rw [hS3_eq, hS3_sum.tsum_prod]
  have hrow_s : ∀ m : ℕ, (∑' a : ℕ, S3 (m, a)) =
      ∑ k ∈ Finset.Icc 1 m, sliceRow k m z * z ^ m := by
    intro m
    rw [tsum_eq_sum (s := Finset.Icc 1 m) fun a ha => ?_]
    · have hS3_simp : (∑ a ∈ Finset.Icc 1 m, S3 (m, a)) =
          ∑ a ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m,
            (arndtCarlitzSliceLastCount k m a : ℂ) * z ^ (m + a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        simp only [S3, ha1, ↓reduceIte, Finset.sum_mul]
      rw [hS3_simp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sliceRow_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pow_add]; ring
    · rw [Finset.mem_Icc] at ha
      dsimp only [S3]; split_ifs with ha1
      · have hz0 : (∑ k ∈ Finset.Icc 1 m, (arndtCarlitzSliceLastCount k m a : ℂ)) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inr (by omega))),
              Nat.cast_zero]
        rw [hz0, zero_mul]
      · rfl
  simp_rw [hrow_s]
  rw [← evenBivGF_self_eq_zzGFC hz, evenBivGF_def]
  simp_rw [sliceGF_def]
  have hpair_z := summable_slice_pair hz2 (u := z) hz1.le
  rw [← hpair_z.tsum_prod, ← (Equiv.prodComm ℕ ℕ).tsum_eq
    (fun p : ℕ × ℕ => sliceRow (p.1 + 1) p.2 z * z ^ p.2)]
  simp_rw [Equiv.prodComm_apply]
  rw [hpair_z.prod_symm.tsum_prod]
  simp_rw [Prod.swap_prod_mk]
  congr 1; ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sliceRow_def]
  · rw [tsum_eq_sum (s := Finset.range m) fun k hk => ?_]
    · symm
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ => rfl)
    · rw [Finset.mem_range, not_lt] at hk
      have hz0 : sliceRow (k + 1) m z = 0 := by
        rw [sliceRow_def]
        exact Finset.sum_eq_zero fun a _ => by
          rw [arndtCarlitzSliceLastCount_eq_zero_of_invalid (Or.inr (Or.inl (by omega))),
            Nat.cast_zero, zero_mul]
      rw [hz0, zero_mul]

/-- Analytic generating-function identity `∑_{n ≥ 0} oddCount(n) z^n = oddGFC(z)` on the
elementary bootstrap neighborhood `Metric.ball (0 : ℂ) (1 / 4)` (upgraded to the full convergence
disk `Metric.ball (0 : ℂ) rho` in `Asymptotics.lean`). -/
theorem hasSum_oddCount_eq_oddGFC {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    HasSum (fun n : ℕ => (arndtCarlitzOddCount n : ℂ) * z ^ n) (oddGFC z) := by
  rw [mem_ball_zero_iff] at hz
  have hz1 : ‖z‖ < 1 := by linarith
  obtain ⟨hs_single, hts_single⟩ := tsum_single_part_eq hz1
  obtain ⟨hs_even_conv, hts_even_conv⟩ := tsum_even_conv_eq hz
  obtain ⟨hs_zz_conv, hts_zz_conv⟩ := tsum_zz_conv_eq hz
  have hodd_eq : ∀ n : ℕ,
      (arndtCarlitzOddCount n : ℂ) * z ^ n =
        (if 1 ≤ n then (1 : ℂ) else 0) * z ^ n +
          (∑ a ∈ Finset.Icc 1 n, (arndtCarlitzEvenCount (n - a) : ℂ)) * z ^ n -
          (∑ a ∈ Finset.Icc 1 n,
            ∑ k ∈ Finset.Icc 1 (n - a),
              (arndtCarlitzSliceLastCount k (n - a) a : ℂ)) * z ^ n := by
    intro n
    rw [arndtCarlitzOddCount_eq_sum_even_sub]
    push_cast
    rw [Finset.sum_congr rfl fun a ha =>
      Nat.cast_sub (slice_last_sum_le_evenCount (n - a) a (Finset.mem_Icc.mp ha).1)]
    simp only [Finset.sum_sub_distrib, Nat.cast_sum]
    ring
  have hs_odd : Summable fun n : ℕ => (arndtCarlitzOddCount n : ℂ) * z ^ n :=
    ((hs_single.add hs_even_conv).sub hs_zz_conv).congr fun n => (hodd_eq n).symm
  have hts_odd : (∑' n : ℕ, (arndtCarlitzOddCount n : ℂ) * z ^ n) = oddGFC z := by
    simp_rw [hodd_eq]
    rw [(hs_single.add hs_even_conv).tsum_sub hs_zz_conv, hs_single.tsum_add hs_even_conv,
      hts_single, hts_even_conv, hts_zz_conv, oddGFC_def]
  rw [← hts_odd]; exact hs_odd.hasSum

/-- Analytic generating-function identity `∑_{n ≥ 0} totalCount(n) z^n = totalGFC(z)` on the
elementary bootstrap neighborhood `Metric.ball (0 : ℂ) (1 / 4)` (upgraded to the full convergence
disk `Metric.ball (0 : ℂ) rho` in `Asymptotics.lean`). -/
theorem hasSum_totalCount_eq_totalGFC {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    HasSum (fun n : ℕ => (arndtCarlitzTotalCount n : ℂ) * z ^ n) (totalGFC z) := by
  have hev := hasSum_evenCount_eq_evenGFC hz
  have hodd := hasSum_oddCount_eq_oddGFC hz
  rw [totalGFC_def]
  refine (hev.add hodd).congr_fun fun n => ?_
  rw [arndtCarlitzTotalCount_eq_even_add_odd, Nat.cast_add]; ring

/-! ### Canonical `Combinatorics.ogf` formal power series bridges -/

/-- The graded type of all nonempty Arndt-Carlitz compositions, indexed by size `n : ℕ`. -/
abbrev ArndtCarlitzComp := Σ n : ℕ, {c : Composition n // IsArndtCarlitz c ∧ 0 < c.length}

/-- The graded type of nonempty even-length Arndt-Carlitz compositions, indexed by size `n : ℕ`. -/
abbrev ArndtCarlitzEvenComp :=
  Σ n : ℕ, {c : Composition n // IsArndtCarlitz c ∧ Even c.length ∧ 0 < c.length}

/-- The graded type of odd-length Arndt-Carlitz compositions, indexed by size `n : ℕ`. -/
abbrev ArndtCarlitzOddComp := Σ n : ℕ, {c : Composition n // IsArndtCarlitz c ∧ Odd c.length}

private lemma sizeFiber_arndtCarlitzComp (n : ℕ) :
    Combinatorics.sizeFiber (Sigma.fst : ArndtCarlitzComp → ℕ) n =
      Set.range (fun x : arndtCarlitzCompositions n =>
        (⟨n, x.1, (mem_arndtCarlitzCompositions_iff).mp x.2⟩ : ArndtCarlitzComp)) := by
  ext ⟨m, c, hc⟩
  simp only [Combinatorics.mem_sizeFiber_iff, Set.mem_range, Subtype.exists]
  constructor
  · rintro rfl; exact ⟨c, (mem_arndtCarlitzCompositions_iff).mpr hc, rfl⟩
  · rintro ⟨c', _, h⟩; cases h; rfl

private lemma sizeFiber_arndtCarlitzEvenComp (n : ℕ) :
    Combinatorics.sizeFiber (Sigma.fst : ArndtCarlitzEvenComp → ℕ) n =
      Set.range (fun x : arndtCarlitzEvenCompositions n =>
        (⟨n, x.1, (mem_arndtCarlitzEvenCompositions_iff).mp x.2⟩ : ArndtCarlitzEvenComp)) := by
  ext ⟨m, c, hc⟩
  simp only [Combinatorics.mem_sizeFiber_iff, Set.mem_range, Subtype.exists]
  constructor
  · rintro rfl; exact ⟨c, (mem_arndtCarlitzEvenCompositions_iff).mpr hc, rfl⟩
  · rintro ⟨c', _, h⟩; cases h; rfl

private lemma sizeFiber_arndtCarlitzOddComp (n : ℕ) :
    Combinatorics.sizeFiber (Sigma.fst : ArndtCarlitzOddComp → ℕ) n =
      Set.range (fun x : arndtCarlitzOddCompositions n =>
        (⟨n, x.1, (mem_arndtCarlitzOddCompositions_iff).mp x.2⟩ : ArndtCarlitzOddComp)) := by
  ext ⟨m, c, hc⟩
  simp only [Combinatorics.mem_sizeFiber_iff, Set.mem_range, Subtype.exists]
  constructor
  · rintro rfl; exact ⟨c, (mem_arndtCarlitzOddCompositions_iff).mpr hc, rfl⟩
  · rintro ⟨c', _, h⟩; cases h; rfl

/-- Local finiteness of size fibers for `ArndtCarlitzComp`. -/
instance instIsLocallyFiniteSizeArndtCarlitzComp :
    Combinatorics.IsLocallyFiniteSize (Sigma.fst : ArndtCarlitzComp → ℕ) where
  finite_sizeFiber n := by rw [sizeFiber_arndtCarlitzComp]; exact Set.finite_range _

/-- Local finiteness of size fibers for `ArndtCarlitzEvenComp`. -/
instance instIsLocallyFiniteSizeArndtCarlitzEvenComp :
    Combinatorics.IsLocallyFiniteSize (Sigma.fst : ArndtCarlitzEvenComp → ℕ) where
  finite_sizeFiber n := by rw [sizeFiber_arndtCarlitzEvenComp]; exact Set.finite_range _

/-- Local finiteness of size fibers for `ArndtCarlitzOddComp`. -/
instance instIsLocallyFiniteSizeArndtCarlitzOddComp :
    Combinatorics.IsLocallyFiniteSize (Sigma.fst : ArndtCarlitzOddComp → ℕ) where
  finite_sizeFiber n := by rw [sizeFiber_arndtCarlitzOddComp]; exact Set.finite_range _

/-- `Combinatorics.countingSeq` for `ArndtCarlitzComp` agrees with `arndtCarlitzTotalCount`. -/
theorem countingSeq_arndtCarlitzComp (n : ℕ) :
    Combinatorics.countingSeq (Sigma.fst : ArndtCarlitzComp → ℕ) n = arndtCarlitzTotalCount n := by
  have hinj : Function.Injective (fun x : arndtCarlitzCompositions n =>
      (⟨n, x.1, (mem_arndtCarlitzCompositions_iff).mp x.2⟩ : ArndtCarlitzComp)) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨_, h2⟩ := Sigma.mk.inj_iff.mp h
    exact Subtype.ext (Subtype.mk.inj (eq_of_heq h2))
  rw [Combinatorics.countingSeq_def, sizeFiber_arndtCarlitzComp,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
    arndtCarlitzTotalCount_def]

/-- `Combinatorics.countingSeq` for `ArndtCarlitzEvenComp` agrees with `arndtCarlitzEvenCount`. -/
theorem countingSeq_arndtCarlitzEvenComp (n : ℕ) :
    Combinatorics.countingSeq (Sigma.fst : ArndtCarlitzEvenComp → ℕ) n =
      arndtCarlitzEvenCount n := by
  have hinj : Function.Injective (fun x : arndtCarlitzEvenCompositions n =>
      (⟨n, x.1, (mem_arndtCarlitzEvenCompositions_iff).mp x.2⟩ : ArndtCarlitzEvenComp)) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨_, h2⟩ := Sigma.mk.inj_iff.mp h
    exact Subtype.ext (Subtype.mk.inj (eq_of_heq h2))
  rw [Combinatorics.countingSeq_def, sizeFiber_arndtCarlitzEvenComp,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
    arndtCarlitzEvenCount_def]

/-- `Combinatorics.countingSeq` for `ArndtCarlitzOddComp` agrees with `arndtCarlitzOddCount`. -/
theorem countingSeq_arndtCarlitzOddComp (n : ℕ) :
    Combinatorics.countingSeq (Sigma.fst : ArndtCarlitzOddComp → ℕ) n =
      arndtCarlitzOddCount n := by
  have hinj : Function.Injective (fun x : arndtCarlitzOddCompositions n =>
      (⟨n, x.1, (mem_arndtCarlitzOddCompositions_iff).mp x.2⟩ : ArndtCarlitzOddComp)) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨_, h2⟩ := Sigma.mk.inj_iff.mp h
    exact Subtype.ext (Subtype.mk.inj (eq_of_heq h2))
  rw [Combinatorics.countingSeq_def, sizeFiber_arndtCarlitzOddComp,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
    arndtCarlitzOddCount_def]

/-- Ordinary generating function `Combinatorics.ogf ℂ` of `ArndtCarlitzComp`. -/
theorem ogf_arndtCarlitzComp :
    Combinatorics.ogf ℂ (Sigma.fst : ArndtCarlitzComp → ℕ) =
      PowerSeries.mk fun n => (arndtCarlitzTotalCount n : ℂ) := by
  rw [Combinatorics.ogf_def]; congr 1; ext n; rw [countingSeq_arndtCarlitzComp]

/-- Ordinary generating function `Combinatorics.ogf ℂ` of `ArndtCarlitzEvenComp`. -/
theorem ogf_arndtCarlitzEvenComp :
    Combinatorics.ogf ℂ (Sigma.fst : ArndtCarlitzEvenComp → ℕ) =
      PowerSeries.mk fun n => (arndtCarlitzEvenCount n : ℂ) := by
  rw [Combinatorics.ogf_def]; congr 1; ext n; rw [countingSeq_arndtCarlitzEvenComp]

/-- Ordinary generating function `Combinatorics.ogf ℂ` of `ArndtCarlitzOddComp`. -/
theorem ogf_arndtCarlitzOddComp :
    Combinatorics.ogf ℂ (Sigma.fst : ArndtCarlitzOddComp → ℕ) =
      PowerSeries.mk fun n => (arndtCarlitzOddCount n : ℂ) := by
  rw [Combinatorics.ogf_def]; congr 1; ext n; rw [countingSeq_arndtCarlitzOddComp]

end Papers.arxiv_2312_05081
