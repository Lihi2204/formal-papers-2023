module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs
public import Papers.arxiv_2302_05042.VerticalLineZeros
public import Papers.arxiv_2302_05042.VerticalLineRb
public import Papers.arxiv_2302_05042.VerticalLineRc
public import Papers.arxiv_2302_05042.VerticalLineRd
public import Papers.arxiv_2302_05042.VerticalLineRaSums

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Vertical Line Analysis on $\mathcal{R}_a$, First-Order Limits, and Vertical Minimization

This module completes the analysis of $\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + iy)$ on
region $\mathcal{R}_a = [1, 6/5] \times [\sqrt{3}/2, 1]$ (`lemma431_repaired`, `lemmad1`,
`lemmad2`, `lemmad2_strict`), proves the first-order non-degeneracy and mixed limit
$\lim_{(\alpha, y) \to (1, \sqrt{3}/2)}$ (`lemma41_first_order_alpha`, `lemma41_first_order_y`,
`lemma41_mixed_pos`, `lemma41_eq_HHH`), combines the four regions into global vertical monotonicity
(`prop41`, `prop41_strict`), and proves vertical minimization at the hexagonal point (`thm41`,
`thm41_strict`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2302_05042

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff UpperHalfPlane

/-! ### Part 1: Positivity of `lowerBoundLa_repaired` on $\mathcal{R}_a$ (`lemma431_repaired`) -/

private def dH_da (α y : ℝ) : ℝ :=
  18 * Real.pi * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
    8 * Real.pi * y ^ 3 * (y + 1 / (4 * y)) ^ 2 -
    8 * Real.pi ^ 2 * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) ^ 2

private def dH_dy (α y : ℝ) : ℝ :=
  let p1 : ℝ := (y ^ 2 - 1 / 4) ^ 2
  let p1' : ℝ := 4 * y * (y ^ 2 - 1 / 4)
  let q : ℝ := y + 1 / (4 * y)
  let q' : ℝ := 1 - 1 / (4 * y ^ 2)
  let r : ℝ := y ^ 3
  let r' : ℝ := 3 * y ^ 2
  18 * Real.pi * α * (p1' * q + p1 * q') +
    8 * Real.pi * α * (r' * q ^ 2 + r * (2 * q * q')) -
    10 * p1' - 20 * (1 + 0.015) * (r' * q + r * q') -
    4 * Real.pi ^ 2 * α ^ 2 * (p1' * q ^ 2 + p1 * (2 * q * q'))

private theorem pi_pow_bounds :
    (3.1415 : ℝ) < Real.pi ∧ Real.pi < 3.1416 ∧
      (9.86902225 : ℝ) ≤ Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ 9.86965056 ∧
      (31.0035333 : ℝ) ≤ Real.pi ^ 3 ∧ Real.pi ^ 3 ≤ 31.0065004 ∧
      (97.397599 : ℝ) ≤ Real.pi ^ 4 ∧ Real.pi ^ 4 ≤ 97.410026 := by
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2lo : (9.86902225 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [hlo]
  have h2hi : Real.pi ^ 2 ≤ 9.86965056 := by nlinarith [hhi]
  have h3lo : (31.0035333 : ℝ) ≤ Real.pi ^ 3 := by nlinarith [hlo, h2lo]
  have h3hi : Real.pi ^ 3 ≤ 31.0065004 := by nlinarith [hhi, h2hi]
  have h4lo : (97.397599 : ℝ) ≤ Real.pi ^ 4 := by nlinarith [hlo, h3lo]
  have h4hi : Real.pi ^ 4 ≤ 97.410026 := by nlinarith [hhi, h3hi]
  exact ⟨hlo, hhi, h2lo, h2hi, h3lo, h3hi, h4lo, h4hi⟩

private theorem shift_bounds {y : ℝ} (hy_lo : Real.sqrt 3 / 2 ≤ y) (hy_hi : y ≤ 1) :
    0 ≤ y - 19 / 22 ∧ y - 19 / 22 ≤ 3 / 22 := by
  have hy0 : 0 ≤ y := le_trans (by positivity) hy_lo
  have hsq : (3 / 4 : ℝ) ≤ y ^ 2 := by
    have hsqrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have h19 : (19 / 22 : ℝ) ≤ y := by nlinarith
  exact ⟨sub_nonneg.mpr h19, by linarith⟩

private theorem H_rep_one_ge_seven {y : ℝ} (hy_lo : Real.sqrt 3 / 2 ≤ y) (hy_hi : y ≤ 1) :
    7 ≤ H_rep 1 y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  obtain ⟨hw0, hw1⟩ := shift_bounds hy_lo hy_hi
  obtain ⟨h1l, h1u, h2l, h2u, _, _, _, _⟩ := pi_pow_bounds
  set w : ℝ := y - 19 / 22
  have hy : y = 19 / 22 + w := by ring
  have hid : y ^ 2 * (H_rep 1 y - 7) =
      ((-10375198843 / 566899520 : ℝ) + (695096779 / 77948684 : ℝ) * Real.pi +
        (-209091600 / 214358881 : ℝ) * Real.pi ^ 2) +
      ((-519026401 / 5153632 : ℝ) + (258687125 / 3543122 : ℝ) * Real.pi +
        (-198362280 / 19487171 : ℝ) * Real.pi ^ 2) * w +
      ((-610957223 / 2342560 : ℝ) + (82937869 / 322102 : ℝ) * Real.pi +
        (-78366241 / 1771561 : ℝ) * Real.pi ^ 2) * w ^ 2 +
      ((-5199141 / 13310 : ℝ) + (7348255 / 14641 : ℝ) * Real.pi +
        (-17054514 / 161051 : ℝ) * Real.pi ^ 2) * w ^ 3 +
      ((-410277 / 1210 : ℝ) + (1554675 / 2662 : ℝ) * Real.pi +
        (-2273297 / 14641 : ℝ) * Real.pi ^ 2) * w ^ 4 +
      ((-17271 / 110 : ℝ) + (49216 / 121 : ℝ) * Real.pi +
        (-192052 / 1331 : ℝ) * Real.pi ^ 2) * w ^ 5 +
      ((-303 / 10 : ℝ) + (1729 / 11 : ℝ) * Real.pi +
        (-10108 / 121 : ℝ) * Real.pi ^ 2) * w ^ 6 +
      ((26 : ℝ) * Real.pi + (-304 / 11 : ℝ) * Real.pi ^ 2) * w ^ 7 +
      ((-4 : ℝ) * Real.pi ^ 2) * w ^ 8 := by rw [H_rep_apply, hy]; field_simp; ring
  have hb0 : (2 / 25 : ℝ) ≤ (-10375198843 / 566899520 : ℝ) +
      (695096779 / 77948684 : ℝ) * Real.pi +
      (-209091600 / 214358881 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb1 : (1409 / 50 : ℝ) ≤ (-519026401 / 5153632 : ℝ) +
      (258687125 / 3543122 : ℝ) * Real.pi +
      (-198362280 / 19487171 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb2 : (223 / 2 : ℝ) ≤ (-610957223 / 2342560 : ℝ) +
      (82937869 / 322102 : ℝ) * Real.pi +
      (-78366241 / 1771561 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb3 : (14093 / 100 : ℝ) ≤ (-5199141 / 13310 : ℝ) +
      (7348255 / 14641 : ℝ) * Real.pi +
      (-17054514 / 161051 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb4 : (-1841 / 50 : ℝ) ≤ (-410277 / 1210 : ℝ) +
      (1554675 / 2662 : ℝ) * Real.pi +
      (-2273297 / 14641 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb5 : (-15167 / 50 : ℝ) ≤ (-17271 / 110 : ℝ) +
      (49216 / 121 : ℝ) * Real.pi +
      (-192052 / 1331 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb6 : (-361 : ℝ) ≤ (-303 / 10 : ℝ) + (1729 / 11 : ℝ) * Real.pi +
      (-10108 / 121 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb7 : (-19109 / 100 : ℝ) ≤ (26 : ℝ) * Real.pi +
      (-304 / 11 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb8 : (-987 / 25 : ℝ) ≤ (-4 : ℝ) * Real.pi ^ 2 := by linarith only [h2u]
  have h1 : 0 ≤ ((-519026401 / 5153632 : ℝ) + (258687125 / 3543122 : ℝ) * Real.pi +
      (-198362280 / 19487171 : ℝ) * Real.pi ^ 2) * w := by positivity
  have h2 : 0 ≤ ((-610957223 / 2342560 : ℝ) + (82937869 / 322102 : ℝ) * Real.pi +
      (-78366241 / 1771561 : ℝ) * Real.pi ^ 2) * w ^ 2 := by positivity
  have h3 : 0 ≤ ((-5199141 / 13310 : ℝ) + (7348255 / 14641 : ℝ) * Real.pi +
      (-17054514 / 161051 : ℝ) * Real.pi ^ 2) * w ^ 3 := by positivity
  have h4 : (-1841 / 50 : ℝ) * (3 / 22) ^ 4 ≤ ((-410277 / 1210 : ℝ) +
      (1554675 / 2662 : ℝ) * Real.pi + (-2273297 / 14641 : ℝ) * Real.pi ^ 2) * w ^ 4 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb4 (pow_nonneg hw0 4))
  have h5 : (-15167 / 50 : ℝ) * (3 / 22) ^ 5 ≤ ((-17271 / 110 : ℝ) +
      (49216 / 121 : ℝ) * Real.pi + (-192052 / 1331 : ℝ) * Real.pi ^ 2) * w ^ 5 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 5) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb5 (pow_nonneg hw0 5))
  have h6 : (-361 : ℝ) * (3 / 22) ^ 6 ≤ ((-303 / 10 : ℝ) +
      (1729 / 11 : ℝ) * Real.pi + (-10108 / 121 : ℝ) * Real.pi ^ 2) * w ^ 6 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 6) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb6 (pow_nonneg hw0 6))
  have h7 : (-19109 / 100 : ℝ) * (3 / 22) ^ 7 ≤
      ((26 : ℝ) * Real.pi + (-304 / 11 : ℝ) * Real.pi ^ 2) * w ^ 7 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 7) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb7 (pow_nonneg hw0 7))
  have h8 : (-987 / 25 : ℝ) * (3 / 22) ^ 8 ≤ ((-4 : ℝ) * Real.pi ^ 2) * w ^ 8 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 8) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb8 (pow_nonneg hw0 8))
  have hsub : 0 ≤ H_rep 1 y - 7 := nonneg_of_mul_nonneg_right
    (by linarith only [hid, hb0, h1, h2, h3, h4, h5, h6, h7, h8]) (sq_pos_of_pos hy_pos)
  linarith only [hsub]

private theorem H_rep_six_fifths_ge_seven {y : ℝ} (hy_lo : Real.sqrt 3 / 2 ≤ y) (hy_hi : y ≤ 1) :
    7 ≤ H_rep (6 / 5) y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  obtain ⟨hw0, hw1⟩ := shift_bounds hy_lo hy_hi
  obtain ⟨h1l, h1u, h2l, h2u, _, _, _, _⟩ := pi_pow_bounds
  set w : ℝ := y - 19 / 22
  have hy : y = 19 / 22 + w := by ring
  have hid : y ^ 2 * (H_rep (6 / 5) y - 7) =
      ((-10375198843 / 566899520 : ℝ) + (2085290337 / 194871710 : ℝ) * Real.pi +
        (-301091904 / 214358881 : ℝ) * Real.pi ^ 2) +
      ((-519026401 / 5153632 : ℝ) + (155212275 / 1771561 : ℝ) * Real.pi +
        (-1428208416 / 97435855 : ℝ) * Real.pi ^ 2) * w +
      ((-610957223 / 2342560 : ℝ) + (248813607 / 805255 : ℝ) * Real.pi +
        (-2821184676 / 44289025 : ℝ) * Real.pi ^ 2) * w ^ 2 +
      ((-5199141 / 13310 : ℝ) + (8817906 / 14641 : ℝ) * Real.pi +
        (-613962504 / 4026275 : ℝ) * Real.pi ^ 2) * w ^ 3 +
      ((-410277 / 1210 : ℝ) + (932805 / 1331 : ℝ) * Real.pi +
        (-81838692 / 366025 : ℝ) * Real.pi ^ 2) * w ^ 4 +
      ((-17271 / 110 : ℝ) + (295296 / 605 : ℝ) * Real.pi +
        (-6913872 / 33275 : ℝ) * Real.pi ^ 2) * w ^ 5 +
      ((-303 / 10 : ℝ) + (10374 / 55 : ℝ) * Real.pi +
        (-363888 / 3025 : ℝ) * Real.pi ^ 2) * w ^ 6 +
      ((156 / 5 : ℝ) * Real.pi + (-10944 / 275 : ℝ) * Real.pi ^ 2) * w ^ 7 +
      ((-144 / 25 : ℝ) * Real.pi ^ 2) * w ^ 8 := by rw [H_rep_apply, hy]; field_simp; ring
  have hb0 : (29 / 20 : ℝ) ≤ (-10375198843 / 566899520 : ℝ) +
      (2085290337 / 194871710 : ℝ) * Real.pi +
      (-301091904 / 214358881 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb1 : (597 / 20 : ℝ) ≤ (-519026401 / 5153632 : ℝ) +
      (155212275 / 1771561 : ℝ) * Real.pi +
      (-1428208416 / 97435855 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb2 : (4059 / 50 : ℝ) ≤ (-610957223 / 2342560 : ℝ) +
      (248813607 / 805255 : ℝ) * Real.pi +
      (-2821184676 / 44289025 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb3 : (-359 / 100 : ℝ) ≤ (-5199141 / 13310 : ℝ) +
      (8817906 / 14641 : ℝ) * Real.pi +
      (-613962504 / 4026275 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb4 : (-6883 / 20 : ℝ) ≤ (-410277 / 1210 : ℝ) +
      (932805 / 1331 : ℝ) * Real.pi +
      (-81838692 / 366025 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb5 : (-67439 / 100 : ℝ) ≤ (-17271 / 110 : ℝ) +
      (295296 / 605 : ℝ) * Real.pi +
      (-6913872 / 33275 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb6 : (-31251 / 50 : ℝ) ≤ (-303 / 10 : ℝ) + (10374 / 55 : ℝ) * Real.pi +
      (-363888 / 3025 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb7 : (-29477 / 100 : ℝ) ≤ (156 / 5 : ℝ) * Real.pi +
      (-10944 / 275 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb8 : (-1137 / 20 : ℝ) ≤ (-144 / 25 : ℝ) * Real.pi ^ 2 := by linarith only [h2u]
  have h1 : 0 ≤ ((-519026401 / 5153632 : ℝ) + (155212275 / 1771561 : ℝ) * Real.pi +
      (-1428208416 / 97435855 : ℝ) * Real.pi ^ 2) * w := by positivity
  have h2 : 0 ≤ ((-610957223 / 2342560 : ℝ) + (248813607 / 805255 : ℝ) * Real.pi +
      (-2821184676 / 44289025 : ℝ) * Real.pi ^ 2) * w ^ 2 := by positivity
  have h3 : (-359 / 100 : ℝ) * (3 / 22) ^ 3 ≤ ((-5199141 / 13310 : ℝ) +
      (8817906 / 14641 : ℝ) * Real.pi + (-613962504 / 4026275 : ℝ) * Real.pi ^ 2) * w ^ 3 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 3) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb3 (pow_nonneg hw0 3))
  have h4 : (-6883 / 20 : ℝ) * (3 / 22) ^ 4 ≤ ((-410277 / 1210 : ℝ) +
      (932805 / 1331 : ℝ) * Real.pi + (-81838692 / 366025 : ℝ) * Real.pi ^ 2) * w ^ 4 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb4 (pow_nonneg hw0 4))
  have h5 : (-67439 / 100 : ℝ) * (3 / 22) ^ 5 ≤ ((-17271 / 110 : ℝ) +
      (295296 / 605 : ℝ) * Real.pi + (-6913872 / 33275 : ℝ) * Real.pi ^ 2) * w ^ 5 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 5) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb5 (pow_nonneg hw0 5))
  have h6 : (-31251 / 50 : ℝ) * (3 / 22) ^ 6 ≤ ((-303 / 10 : ℝ) +
      (10374 / 55 : ℝ) * Real.pi + (-363888 / 3025 : ℝ) * Real.pi ^ 2) * w ^ 6 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 6) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb6 (pow_nonneg hw0 6))
  have h7 : (-29477 / 100 : ℝ) * (3 / 22) ^ 7 ≤
      ((156 / 5 : ℝ) * Real.pi + (-10944 / 275 : ℝ) * Real.pi ^ 2) * w ^ 7 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 7) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb7 (pow_nonneg hw0 7))
  have h8 : (-1137 / 20 : ℝ) * (3 / 22) ^ 8 ≤ ((-144 / 25 : ℝ) * Real.pi ^ 2) * w ^ 8 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 8) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb8 (pow_nonneg hw0 8))
  have hsub : 0 ≤ H_rep (6 / 5) y - 7 := nonneg_of_mul_nonneg_right
    (by linarith only [hid, hb0, h1, h2, h3, h4, h5, h6, h7, h8]) (sq_pos_of_pos hy_pos)
  linarith only [hsub]

private theorem H_rep_ge_seven {α y : ℝ} (hRa : (α, y) ∈ regionRa) : 7 ≤ H_rep α y := by
  obtain ⟨hα1, hα2, hy_lo, hy_hi, _, _, _, _⟩ := regionRa_bounds hRa
  have h1 := H_rep_one_ge_seven hy_lo hy_hi
  have h2 := H_rep_six_fifths_ge_seven hy_lo hy_hi
  have hid : H_rep α y =
      ((6 / 5 - α) / (1 / 5)) * H_rep 1 y + ((α - 1) / (1 / 5)) * H_rep (6 / 5) y +
        4 * Real.pi ^ 2 * (α - 1) * (6 / 5 - α) * (y ^ 2 - 1 / 4) ^ 2 *
          (y + 1 / (4 * y)) ^ 2 := by
    simp only [H_rep_apply]; ring
  have hc1 : 0 ≤ (6 / 5 - α) / (1 / 5) := by linarith
  have hc2 : 0 ≤ (α - 1) / (1 / 5) := by linarith
  have hquad : 0 ≤ 4 * Real.pi ^ 2 * (α - 1) * (6 / 5 - α) * (y ^ 2 - 1 / 4) ^ 2 *
      (y + 1 / (4 * y)) ^ 2 := by positivity
  have hconv : 7 ≤ ((6 / 5 - α) / (1 / 5)) * H_rep 1 y +
      ((α - 1) / (1 / 5)) * H_rep (6 / 5) y := by
    nlinarith
  linarith

private theorem dH_da_le_fifteen {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    dH_da α y ≤ 15 := by
  obtain ⟨hα1, _, hy_lo, hy_hi, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  obtain ⟨hw0, hw1⟩ := shift_bounds hy_lo hy_hi
  obtain ⟨h1l, h1u, h2l, h2u, _, _, _, _⟩ := pi_pow_bounds
  have hle1 : dH_da α y ≤ dH_da 1 y := by
    have hdiff : dH_da 1 y - dH_da α y =
        8 * Real.pi ^ 2 * (α - 1) * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) ^ 2 := by
      simp only [dH_da]; ring
    have : 0 ≤ dH_da 1 y - dH_da α y := by rw [hdiff]; positivity
    linarith
  set w : ℝ := y - 19 / 22
  have hy : y = 19 / 22 + w := by ring
  have hid : y ^ 2 * (15 - dH_da 1 y) =
      ((5415 / 484 : ℝ) + (-695096779 / 77948684 : ℝ) * Real.pi +
        (418183200 / 214358881 : ℝ) * Real.pi ^ 2) +
      ((285 / 11 : ℝ) + (-258687125 / 3543122 : ℝ) * Real.pi +
        (396724560 / 19487171 : ℝ) * Real.pi ^ 2) * w +
      ((15 : ℝ) + (-82937869 / 322102 : ℝ) * Real.pi +
        (156732482 / 1771561 : ℝ) * Real.pi ^ 2) * w ^ 2 +
      ((-7348255 / 14641 : ℝ) * Real.pi + (34109028 / 161051 : ℝ) * Real.pi ^ 2) * w ^ 3 +
      ((-1554675 / 2662 : ℝ) * Real.pi + (4546594 / 14641 : ℝ) * Real.pi ^ 2) * w ^ 4 +
      ((-49216 / 121 : ℝ) * Real.pi + (384104 / 1331 : ℝ) * Real.pi ^ 2) * w ^ 5 +
      ((-1729 / 11 : ℝ) * Real.pi + (20216 / 121 : ℝ) * Real.pi ^ 2) * w ^ 6 +
      ((-26 : ℝ) * Real.pi + (608 / 11 : ℝ) * Real.pi ^ 2) * w ^ 7 +
      ((8 : ℝ) * Real.pi ^ 2) * w ^ 8 := by
    rw [dH_da, hy]; field_simp; ring
  have hb0 : (121 / 50 : ℝ) ≤ (5415 / 484 : ℝ) + (-695096779 / 77948684 : ℝ) * Real.pi +
      (418183200 / 214358881 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb1 : (-51 / 20 : ℝ) ≤ (285 / 11 : ℝ) + (-258687125 / 3543122 : ℝ) * Real.pi +
      (396724560 / 19487171 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb2 : (7919 / 100 : ℝ) ≤ (15 : ℝ) + (-82937869 / 322102 : ℝ) * Real.pi +
      (156732482 / 1771561 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb3 : (2567 / 5 : ℝ) ≤ (-7348255 / 14641 : ℝ) * Real.pi +
      (34109028 / 161051 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb4 : (122993 / 100 : ℝ) ≤ (-1554675 / 2662 : ℝ) * Real.pi +
      (4546594 / 14641 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb5 : (7851 / 5 : ℝ) ≤ (-49216 / 121 : ℝ) * Real.pi +
      (384104 / 1331 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb6 : (23101 / 20 : ℝ) ≤ (-1729 / 11 : ℝ) * Real.pi +
      (20216 / 121 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have hb7 : (2319 / 5 : ℝ) ≤ (-26 : ℝ) * Real.pi +
      (608 / 11 : ℝ) * Real.pi ^ 2 := by linarith only [h1l, h1u, h2l, h2u]
  have h1 : (-51 / 20 : ℝ) * (3 / 22) ≤ ((285 / 11 : ℝ) + (-258687125 / 3543122 : ℝ) * Real.pi +
      (396724560 / 19487171 : ℝ) * Real.pi ^ 2) * w :=
    (mul_le_mul_of_nonpos_left hw1 (by norm_num)).trans (mul_le_mul_of_nonneg_right hb1 hw0)
  have h2 : 0 ≤ ((15 : ℝ) + (-82937869 / 322102 : ℝ) * Real.pi +
      (156732482 / 1771561 : ℝ) * Real.pi ^ 2) * w ^ 2 := by positivity
  have h3 : 0 ≤ ((-7348255 / 14641 : ℝ) * Real.pi +
      (34109028 / 161051 : ℝ) * Real.pi ^ 2) * w ^ 3 := by positivity
  have h4 : 0 ≤ ((-1554675 / 2662 : ℝ) * Real.pi +
      (4546594 / 14641 : ℝ) * Real.pi ^ 2) * w ^ 4 := by positivity
  have h5 : 0 ≤ ((-49216 / 121 : ℝ) * Real.pi +
      (384104 / 1331 : ℝ) * Real.pi ^ 2) * w ^ 5 := by positivity
  have h6 : 0 ≤ ((-1729 / 11 : ℝ) * Real.pi + (20216 / 121 : ℝ) * Real.pi ^ 2) * w ^ 6 := by
    positivity
  have h7 : 0 ≤ ((-26 : ℝ) * Real.pi + (608 / 11 : ℝ) * Real.pi ^ 2) * w ^ 7 := by positivity
  have h8 : 0 ≤ ((8 : ℝ) * Real.pi ^ 2) * w ^ 8 := by positivity
  have hsub : 0 ≤ 15 - dH_da 1 y := nonneg_of_mul_nonneg_right
    (by linarith only [hid, hb0, h1, h2, h3, h4, h5, h6, h7, h8]) (sq_pos_of_pos hy_pos)
  linarith only [hle1, hsub]

private theorem hasDerivAt_lowerBoundLa_fst {α y : ℝ} :
    HasDerivAt (fun a ↦ lowerBoundLa_repaired a y)
      (9 * Real.pi / y - 4 * (1 + 0.11) * Real.pi ^ 2 * α / y ^ 2 +
        (dH_da α y - Real.pi * (y - 3 / (4 * y)) * H_rep α y) *
          Real.exp (-Real.pi * α * (y - 3 / (4 * y)))) α := by
  have ha : HasDerivAt (fun a : ℝ ↦ a) 1 α := hasDerivAt_id α
  have ha2 : HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * α) α := by
    simpa using ha.fun_pow 2
  have h1 : HasDerivAt (fun a : ℝ ↦ 9 * Real.pi * a / y) (9 * Real.pi / y) α := by
    simpa [mul_one] using (ha.const_mul (9 * Real.pi)).div_const y
  have h2 : HasDerivAt (fun a : ℝ ↦ 2 * (1 + 0.11) * Real.pi ^ 2 * a ^ 2 / y ^ 2)
      (4 * (1 + 0.11) * Real.pi ^ 2 * α / y ^ 2) α := by
    refine ((ha2.const_mul (2 * (1 + 0.11) * Real.pi ^ 2)).div_const (y ^ 2)).congr_deriv ?_
    ring
  have hH : HasDerivAt (fun a : ℝ ↦ H_rep a y) (dH_da α y) α := by
    have hA := (ha.const_mul (18 * Real.pi)).mul_const ((y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)))
    have hB := (ha.const_mul (8 * Real.pi)).mul_const (y ^ 3 * (y + 1 / (4 * y)) ^ 2)
    have hC := hasDerivAt_const α (10 * (y ^ 2 - 1 / 4) ^ 2)
    have hD := hasDerivAt_const α (20 * (1 + 0.015) * y ^ 3 * (y + 1 / (4 * y)))
    have hE := (ha2.const_mul (4 * Real.pi ^ 2)).mul_const
      ((y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) ^ 2)
    have htot := (((hA.fun_add hB).fun_sub hC).fun_sub hD).fun_sub hE
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a ↦ by
      simp only [H_rep_apply]; ring)).congr_deriv ?_
    simp only [dH_da]; ring
  have hexp : HasDerivAt (fun a : ℝ ↦ Real.exp (-Real.pi * a * (y - 3 / (4 * y))))
      (-Real.pi * (y - 3 / (4 * y)) * Real.exp (-Real.pi * α * (y - 3 / (4 * y)))) α := by
    have hin : HasDerivAt (fun a : ℝ ↦ -Real.pi * a * (y - 3 / (4 * y)))
        (-Real.pi * (y - 3 / (4 * y))) α := by
      simpa [mul_assoc] using (ha.const_mul (-Real.pi)).mul_const (y - 3 / (4 * y))
    exact hin.exp.congr_deriv (by ring)
  have hcomb := ((h1.fun_sub (hasDerivAt_const α (5 * (1 + 0.015)))).fun_sub h2).fun_add
    (hH.fun_mul hexp)
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a ↦ by
    simp only [lowerBoundLa_repaired_apply])).congr_deriv ?_
  ring

private theorem lowerBoundLa_antitoneOn_fst {y : ℝ}
    (hy_lo : Real.sqrt 3 / 2 ≤ y) (hy_hi : y ≤ 1) :
    AntitoneOn (fun a ↦ lowerBoundLa_repaired a y) (Icc 1 (6 / 5)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hcont : ContinuousOn (fun a ↦ lowerBoundLa_repaired a y) (Icc 1 (6 / 5)) := fun a _ ↦
    hasDerivAt_lowerBoundLa_fst.continuousAt.continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (6 / 5)) hcont
    (fun a _ ↦ hasDerivAt_lowerBoundLa_fst.differentiableAt.differentiableWithinAt) ?_
  intro a ha
  rw [interior_Icc] at ha
  have hRa : (a, y) ∈ regionRa := (mem_regionRa_iff (a, y)).mpr ⟨ha.1.le, ha.2.le, hy_lo, hy_hi⟩
  obtain ⟨_, _, _, _, _, hy2, _, _⟩ := regionRa_bounds hRa
  rw [hasDerivAt_lowerBoundLa_fst.deriv]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hmain : 9 * Real.pi / y - 4 * (1 + 0.11) * Real.pi ^ 2 * a / y ^ 2 ≤ -15.5 := by
    have hfac : 9 * Real.pi / y - 4 * (1 + 0.11) * Real.pi ^ 2 * a / y ^ 2 =
        (Real.pi / y ^ 2) * (9 * y - 4.44 * Real.pi * a) := by field_simp; ring
    have hlin : 9 * y - 4.44 * Real.pi * a ≤ -4.94826 := by nlinarith [ha.1]
    have hcoef : (3.1415 : ℝ) ≤ Real.pi / y ^ 2 := by
      have hy2_le : y ^ 2 ≤ 1 := by nlinarith
      rw [le_div_iff₀ (sq_pos_of_pos hy_pos)]
      nlinarith
    rw [hfac]; nlinarith
  have hy_sub : 0 ≤ y - 3 / (4 * y) := by
    have h4 : 0 ≤ 4 * y ^ 2 - 3 := by linarith
    have hsub : y - 3 / (4 * y) = (4 * y ^ 2 - 3) / (4 * y) := by field_simp
    rw [hsub]; positivity
  have hH7 : 7 ≤ H_rep a y := H_rep_ge_seven hRa
  have hdH15 : dH_da a y ≤ 15 := dH_da_le_fifteen hRa
  have hbr : dH_da a y - Real.pi * (y - 3 / (4 * y)) * H_rep a y ≤ 15 := by
    have : 0 ≤ Real.pi * (y - 3 / (4 * y)) * H_rep a y := by positivity
    linarith
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hexp_le : Real.exp (-Real.pi * a * (y - 3 / (4 * y))) ≤ 1 := by
    have hnn : 0 ≤ Real.pi * a * (y - 3 / (4 * y)) := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-Real.pi * a * (y - 3 / (4 * y))) := Real.exp_pos _
  have htail : (dH_da a y - Real.pi * (y - 3 / (4 * y)) * H_rep a y) *
      Real.exp (-Real.pi * a * (y - 3 / (4 * y))) ≤ 15 := by
    rcases le_total 0 (dH_da a y - Real.pi * (y - 3 / (4 * y)) * H_rep a y) with hpos | hneg
    · nlinarith
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg hexp_pos.le).trans (by norm_num)
  linarith

private theorem hasDerivAt_H_rep_snd (α : ℝ) {y : ℝ} (hy_pos : 0 < y) :
    HasDerivAt (H_rep α) (dH_dy α y) y := by
  have ht : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
  have hp1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1 / 4) ^ 2) (4 * y * (y ^ 2 - 1 / 4)) y := by
    have h0 := (ht.fun_pow 2).sub_const (1 / 4 : ℝ)
    refine (h0.fun_pow 2).congr_deriv ?_; ring
  have hq : HasDerivAt (fun t : ℝ ↦ t + 1 / (4 * t)) (1 - 1 / (4 * y ^ 2)) y := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (4 * t)⁻¹) (-(4 * y ^ 2)⁻¹) y := by
      have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 y := by simpa using ht.const_mul 4
      refine (h4.inv (by positivity)).congr_deriv (by field_simp)
    refine (ht.fun_add hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [one_div]) |>.congr_deriv (by simp only [one_div]; ring)
  have hq2 : HasDerivAt (fun t : ℝ ↦ (t + 1 / (4 * t)) ^ 2)
      (2 * (y + 1 / (4 * y)) * (1 - 1 / (4 * y ^ 2))) y := by
    simpa using hq.fun_pow 2
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * y ^ 2) y := by
    simpa using ht.fun_pow 3
  have hA := (hp1.fun_mul hq).const_mul (18 * Real.pi * α)
  have hB := (hr.fun_mul hq2).const_mul (8 * Real.pi * α)
  have hC := hp1.const_mul (10 : ℝ)
  have hD := (hr.fun_mul hq).const_mul (20 * (1 + 0.015) : ℝ)
  have hE := (hp1.fun_mul hq2).const_mul (4 * Real.pi ^ 2 * α ^ 2)
  have htot := (((hA.fun_add hB).fun_sub hC).fun_sub hD).fun_sub hE
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp only [H_rep_apply]; ring)).congr_deriv (by simp only [dH_dy])

private theorem hasDerivAt_lowerBoundLa_snd (α : ℝ) {y : ℝ} (hy_pos : 0 < y) :
    HasDerivAt (lowerBoundLa_repaired α)
      (4 * (1 + 0.11) * Real.pi ^ 2 * α ^ 2 / y ^ 3 - 9 * Real.pi * α / y ^ 2 +
        (dH_dy α y - Real.pi * α * (1 + 3 / (4 * y ^ 2)) * H_rep α y) *
          Real.exp (-Real.pi * α * (y - 3 / (4 * y)))) y := by
  have ht : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
  have hinv1 : HasDerivAt (fun t : ℝ ↦ 9 * Real.pi * α / t) (-9 * Real.pi * α / y ^ 2) y := by
    have h := (ht.inv hy_pos.ne').const_mul (9 * Real.pi * α)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [div_eq_mul_inv]; rfl)).congr_deriv (by ring)
  have hinv2 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + 0.11) * Real.pi ^ 2 * α ^ 2 / t ^ 2)
      (-4 * (1 + 0.11) * Real.pi ^ 2 * α ^ 2 / y ^ 3) y := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * y) / (y ^ 2) ^ 2) y :=
      ((ht.fun_pow 2).inv (pow_ne_zero 2 hy_pos.ne')).congr_deriv (by ring)
    have hmul := hsq.const_mul (2 * (1 + 0.11) * Real.pi ^ 2 * α ^ 2)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [div_eq_mul_inv])).congr_deriv ?_
    field_simp; ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * α * (t - 3 / (4 * t))))
      (-Real.pi * α * (1 + 3 / (4 * y ^ 2)) *
        Real.exp (-Real.pi * α * (y - 3 / (4 * y)))) y := by
    have h4 : HasDerivAt (fun t : ℝ ↦ (4 * t)⁻¹) (-(4 * y ^ 2)⁻¹) y := by
      have hm : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 y := by simpa using ht.const_mul 4
      refine (hm.inv (by positivity)).congr_deriv (by field_simp)
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 3 / (4 * t)) (1 + 3 / (4 * y ^ 2)) y := by
      have h3 := ht.fun_sub (h4.const_mul (3 : ℝ))
      refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv
        (by ring)
    exact (hlin.const_mul (-Real.pi * α)).exp.congr_deriv (by ring)
  have hprod := (hasDerivAt_H_rep_snd α hy_pos).fun_mul hexp
  have htot := ((hinv1.fun_sub (hasDerivAt_const y (5 * (1 + 0.015)))).fun_sub hinv2).fun_add
    hprod
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp only [lowerBoundLa_repaired_apply])).congr_deriv ?_
  ring

private theorem DH_six_fifths_nonpos {y : ℝ} (hy_lo : Real.sqrt 3 / 2 ≤ y) (hy_hi : y ≤ 1) :
    dH_dy (6 / 5) y - Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y ≤ 0 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  obtain ⟨hw0, hw1⟩ := shift_bounds hy_lo hy_hi
  obtain ⟨h1l, h1u, h2l, h2u, h3l, h3u, _, _⟩ := pi_pow_bounds
  set w : ℝ := y - 19 / 22
  have hy : y = 19 / 22 + w := by ring
  have hid_y : -y ^ 4 * (dH_dy (6 / 5) y -
        Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y) =
      (-81 / 4000 : ℝ) * Real.pi ^ 3 + ((207 / 800 : ℝ) * Real.pi ^ 2) * y +
        ((-9 / 40 : ℝ) * Real.pi + (-27 / 1000 : ℝ) * Real.pi ^ 3) * y ^ 2 +
        ((-27 / 100 : ℝ) * Real.pi ^ 2) * y ^ 3 +
        ((-27 / 400 : ℝ) * Real.pi + (81 / 125 : ℝ) * Real.pi ^ 3) * y ^ 4 +
        ((3 / 20 : ℝ) + (-72 / 25 : ℝ) * Real.pi ^ 2) * y ^ 5 +
        ((-639 / 25 : ℝ) * Real.pi + (108 / 125 : ℝ) * Real.pi ^ 3) * y ^ 6 +
        ((606 / 5 : ℝ) + (684 / 25 : ℝ) * Real.pi ^ 2) * y ^ 7 +
        ((-4809 / 25 : ℝ) * Real.pi + (-648 / 125 : ℝ) * Real.pi ^ 3) * y ^ 8 +
        ((72 : ℝ) * Real.pi ^ 2) * y ^ 9 + ((-864 / 125 : ℝ) * Real.pi ^ 3) * y ^ 10 := by
    simp only [dH_dy, H_rep_apply]; field_simp; ring
  have hid : -y ^ 4 * (dH_dy (6 / 5) y -
        Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y) =
      ((542585097771 / 12471789440 : ℝ) + (-12063233178429 / 171487104800 : ℝ) * Real.pi +
        (1633773046311 / 58948692275 : ℝ) * Real.pi ^ 2 +
        (-326985807744 / 129687123005 : ℝ) * Real.pi ^ 3) +
      ((199805159817 / 566899520 : ℝ) + (-9754725526521 / 15589736800 : ℝ) * Real.pi +
        (1455833441277 / 5358972025 : ℝ) * Real.pi ^ 2 +
        (-1722656725056 / 58948692275 : ℝ) * Real.pi ^ 3) * w +
      ((7883933511 / 6442040 : ℝ) + (-3470446664637 / 1417248800 : ℝ) * Real.pi +
        (115526051937 / 97435855 : ℝ) * Real.pi ^ 2 +
        (-3923049140856 / 26794860125 : ℝ) * Real.pi ^ 3) * w ^ 2 +
      ((69135471 / 29282 : ℝ) + (-177319972527 / 32210200 : ℝ) * Real.pi +
        (133776691992 / 44289025 : ℝ) * Real.pi ^ 2 +
        (-1031224584888 / 2435896375 : ℝ) * Real.pi ^ 3) * w ^ 3 +
      ((29102775 / 10648 : ℝ) + (-45545083077 / 5856400 : ℝ) * Real.pi +
        (799314876 / 161051 : ℝ) * Real.pi ^ 2 +
        (-175795653024 / 221445125 : ℝ) * Real.pi ^ 3) * w ^ 4 +
      ((4594449 / 2420 : ℝ) + (-9412068 / 1331 : ℝ) * Real.pi +
        (2003104494 / 366025 : ℝ) * Real.pi ^ 2 +
        (-20521850904 / 20131375 : ℝ) * Real.pi ^ 3) * w ^ 5 +
      ((40299 / 55 : ℝ) + (-12229662 / 3025 : ℝ) * Real.pi +
        (135138906 / 33275 : ℝ) * Real.pi ^ 2 +
        (-1674395928 / 1830125 : ℝ) * Real.pi ^ 3) * w ^ 6 +
      ((606 / 5 : ℝ) + (-365484 / 275 : ℝ) * Real.pi + (5930964 / 3025 : ℝ) * Real.pi ^ 2 +
        (-94851648 / 166375 : ℝ) * Real.pi ^ 3) * w ^ 7 +
      ((-4809 / 25 : ℝ) * Real.pi + (6156 / 11 : ℝ) * Real.pi ^ 2 +
        (-3587328 / 15125 : ℝ) * Real.pi ^ 3) * w ^ 8 +
      ((72 : ℝ) * Real.pi ^ 2 + (-16416 / 275 : ℝ) * Real.pi ^ 3) * w ^ 9 +
      ((-864 / 125 : ℝ) * Real.pi ^ 3) * w ^ 10 := by rw [hid_y, hy]; ring
  have hb0 : (357 / 20 : ℝ) ≤ (542585097771 / 12471789440 : ℝ) +
      (-12063233178429 / 171487104800 : ℝ) * Real.pi +
      (1633773046311 / 58948692275 : ℝ) * Real.pi ^ 2 +
      (-326985807744 / 129687123005 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb1 : (3233 / 20 : ℝ) ≤ (199805159817 / 566899520 : ℝ) +
      (-9754725526521 / 15589736800 : ℝ) * Real.pi +
      (1455833441277 / 5358972025 : ℝ) * Real.pi ^ 2 +
      (-1722656725056 / 58948692275 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb2 : (69257 / 100 : ℝ) ≤ (7883933511 / 6442040 : ℝ) +
      (-3470446664637 / 1417248800 : ℝ) * Real.pi +
      (115526051937 / 97435855 : ℝ) * Real.pi ^ 2 +
      (-3923049140856 / 26794860125 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb3 : (34991 / 20 : ℝ) ≤ (69135471 / 29282 : ℝ) +
      (-177319972527 / 32210200 : ℝ) * Real.pi +
      (133776691992 / 44289025 : ℝ) * Real.pi ^ 2 +
      (-1031224584888 / 2435896375 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb4 : (266741 / 100 : ℝ) ≤ (29102775 / 10648 : ℝ) +
      (-45545083077 / 5856400 : ℝ) * Real.pi +
      (799314876 / 161051 : ℝ) * Real.pi ^ 2 +
      (-175795653024 / 221445125 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb5 : (208413 / 100 : ℝ) ≤ (4594449 / 2420 : ℝ) +
      (-9412068 / 1331 : ℝ) * Real.pi + (2003104494 / 366025 : ℝ) * Real.pi ^ 2 +
      (-20521850904 / 20131375 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb6 : (-6391 / 25 : ℝ) ≤ (40299 / 55 : ℝ) + (-12229662 / 3025 : ℝ) * Real.pi +
      (135138906 / 33275 : ℝ) * Real.pi ^ 2 +
      (-1674395928 / 1830125 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb7 : (-59536 / 25 : ℝ) ≤ (606 / 5 : ℝ) + (-365484 / 275 : ℝ) * Real.pi +
      (5930964 / 3025 : ℝ) * Real.pi ^ 2 + (-94851648 / 166375 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb8 : (-121767 / 50 : ℝ) ≤ (-4809 / 25 : ℝ) * Real.pi +
      (6156 / 11 : ℝ) * Real.pi ^ 2 + (-3587328 / 15125 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb9 : (-28509 / 25 : ℝ) ≤ (72 : ℝ) * Real.pi ^ 2 +
      (-16416 / 275 : ℝ) * Real.pi ^ 3 := by linarith only [h2l, h3u]
  have hb10 : (-5358 / 25 : ℝ) ≤ (-864 / 125 : ℝ) * Real.pi ^ 3 := by linarith only [h3u]
  have h1 : 0 ≤ ((199805159817 / 566899520 : ℝ) +
      (-9754725526521 / 15589736800 : ℝ) * Real.pi +
      (1455833441277 / 5358972025 : ℝ) * Real.pi ^ 2 +
      (-1722656725056 / 58948692275 : ℝ) * Real.pi ^ 3) * w := by positivity
  have h2 : 0 ≤ ((7883933511 / 6442040 : ℝ) +
      (-3470446664637 / 1417248800 : ℝ) * Real.pi +
      (115526051937 / 97435855 : ℝ) * Real.pi ^ 2 +
      (-3923049140856 / 26794860125 : ℝ) * Real.pi ^ 3) * w ^ 2 := by positivity
  have h3 : 0 ≤ ((69135471 / 29282 : ℝ) + (-177319972527 / 32210200 : ℝ) * Real.pi +
      (133776691992 / 44289025 : ℝ) * Real.pi ^ 2 +
      (-1031224584888 / 2435896375 : ℝ) * Real.pi ^ 3) * w ^ 3 := by positivity
  have h4 : 0 ≤ ((29102775 / 10648 : ℝ) + (-45545083077 / 5856400 : ℝ) * Real.pi +
      (799314876 / 161051 : ℝ) * Real.pi ^ 2 +
      (-175795653024 / 221445125 : ℝ) * Real.pi ^ 3) * w ^ 4 := by positivity
  have h5 : 0 ≤ ((4594449 / 2420 : ℝ) + (-9412068 / 1331 : ℝ) * Real.pi +
      (2003104494 / 366025 : ℝ) * Real.pi ^ 2 +
      (-20521850904 / 20131375 : ℝ) * Real.pi ^ 3) * w ^ 5 := by positivity
  have h6 : (-6391 / 25 : ℝ) * (3 / 22) ^ 6 ≤ ((40299 / 55 : ℝ) +
      (-12229662 / 3025 : ℝ) * Real.pi + (135138906 / 33275 : ℝ) * Real.pi ^ 2 +
      (-1674395928 / 1830125 : ℝ) * Real.pi ^ 3) * w ^ 6 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 6) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb6 (pow_nonneg hw0 6))
  have h7 : (-59536 / 25 : ℝ) * (3 / 22) ^ 7 ≤ ((606 / 5 : ℝ) +
      (-365484 / 275 : ℝ) * Real.pi + (5930964 / 3025 : ℝ) * Real.pi ^ 2 +
      (-94851648 / 166375 : ℝ) * Real.pi ^ 3) * w ^ 7 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 7) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb7 (pow_nonneg hw0 7))
  have h8 : (-121767 / 50 : ℝ) * (3 / 22) ^ 8 ≤ ((-4809 / 25 : ℝ) * Real.pi +
      (6156 / 11 : ℝ) * Real.pi ^ 2 + (-3587328 / 15125 : ℝ) * Real.pi ^ 3) * w ^ 8 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 8) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb8 (pow_nonneg hw0 8))
  have h9 : (-28509 / 25 : ℝ) * (3 / 22) ^ 9 ≤
      ((72 : ℝ) * Real.pi ^ 2 + (-16416 / 275 : ℝ) * Real.pi ^ 3) * w ^ 9 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 9) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb9 (pow_nonneg hw0 9))
  have h10 : (-5358 / 25 : ℝ) * (3 / 22) ^ 10 ≤ ((-864 / 125 : ℝ) * Real.pi ^ 3) * w ^ 10 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 10) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb10 (pow_nonneg hw0 10))
  have hneg : 0 ≤ -(dH_dy (6 / 5) y -
      Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y) :=
    nonneg_of_mul_nonneg_right
      (by linarith only [hid, hb0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]) (pow_pos hy_pos 4)
  linarith only [hneg]

private theorem exp_quad_num_nonneg {y : ℝ} (hy_lo : Real.sqrt 3 / 2 ≤ y) (hy_hi : y ≤ 1) :
    let t := Real.pi * (6 / 5) * (y - 3 / (4 * y))
    0 ≤ (4 * (1 + 0.11) * Real.pi ^ 2 * (6 / 5) ^ 2 / y ^ 3 -
        9 * Real.pi * (6 / 5) / y ^ 2) * (1 + t + t ^ 2 / 2) +
      (dH_dy (6 / 5) y - Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  obtain ⟨hw0, hw1⟩ := shift_bounds hy_lo hy_hi
  obtain ⟨h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u⟩ := pi_pow_bounds
  set w : ℝ := y - 19 / 22
  have hy : y = 19 / 22 + w := by ring
  set t := Real.pi * (6 / 5) * (y - 3 / (4 * y))
  have hid_y : y ^ 5 * ((4 * (1 + 0.11) * Real.pi ^ 2 * (6 / 5) ^ 2 / y ^ 3 -
          9 * Real.pi * (6 / 5) / y ^ 2) * (1 + t + t ^ 2 / 2) +
        (dH_dy (6 / 5) y -
          Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y)) =
      (80919 / 31250 : ℝ) * Real.pi ^ 4 + ((-1010799 / 100000 : ℝ) * Real.pi ^ 3) * y +
        ((317097 / 20000 : ℝ) * Real.pi ^ 2 + (-107892 / 15625 : ℝ) * Real.pi ^ 4) * y ^ 2 +
        ((-423 / 40 : ℝ) * Real.pi + (484083 / 25000 : ℝ) * Real.pi ^ 3) * y ^ 3 +
        ((-1269 / 100 : ℝ) * Real.pi ^ 2 + (71928 / 15625 : ℝ) * Real.pi ^ 4) * y ^ 4 +
        ((27 / 400 : ℝ) * Real.pi + (-1053 / 125 : ℝ) * Real.pi ^ 3) * y ^ 5 +
        ((-3 / 20 : ℝ) + (72 / 25 : ℝ) * Real.pi ^ 2) * y ^ 6 +
        ((639 / 25 : ℝ) * Real.pi + (-108 / 125 : ℝ) * Real.pi ^ 3) * y ^ 7 +
        ((-606 / 5 : ℝ) + (-684 / 25 : ℝ) * Real.pi ^ 2) * y ^ 8 +
        ((4809 / 25 : ℝ) * Real.pi + (648 / 125 : ℝ) * Real.pi ^ 3) * y ^ 9 +
        ((-72 : ℝ) * Real.pi ^ 2) * y ^ 10 + ((864 / 125 : ℝ) * Real.pi ^ 3) * y ^ 11 := by
    simp only [t, dH_dy, H_rep_apply]; field_simp; ring
  have hid : y ^ 5 * ((4 * (1 + 0.11) * Real.pi ^ 2 * (6 / 5) ^ 2 / y ^ 3 -
          9 * Real.pi * (6 / 5) / y ^ 2) * (1 + t + t ^ 2 / 2) +
        (dH_dy (6 / 5) y -
          Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y)) =
      ((-10309116857649 / 274379367680 : ℝ) +
        (202954974688311 / 3772716305600 : ℝ) * Real.pi +
        (-310067398323891 / 16210890375625 : ℝ) * Real.pi ^ 2 +
        (3833927033488443 / 1783197941318750 : ℝ) * Real.pi ^ 3 +
        (17982 / 228765625 : ℝ) * Real.pi ^ 4) +
      ((-2169441567147 / 6235894720 : ℝ) +
        (201177896928597 / 342974209600 : ℝ) * Real.pi +
        (-789599030763087 / 2947434613750 : ℝ) * Real.pi ^ 2 +
        (57870634480821 / 1473717306875 : ℝ) * Real.pi ^ 3 +
        (-1366632 / 20796875 : ℝ) * Real.pi ^ 4) * w +
      ((-798984106653 / 566899520 : ℝ) +
        (16915095863973 / 6235894720 : ℝ) * Real.pi +
        (-358389093393423 / 267948601250 : ℝ) * Real.pi ^ 2 +
        (104283790542036 / 669871503125 : ℝ) * Real.pi ^ 3 +
        (5178816 / 378125 : ℝ) * Real.pi ^ 4) * w ^ 2 +
      ((-21019673001 / 6442040 : ℝ) +
        (10193299333623 / 1417248800 : ℝ) * Real.pi +
        (-1870320292641 / 487179275 : ℝ) * Real.pi ^ 2 +
        (28826659615896 / 60897409375 : ℝ) * Real.pi ^ 3 +
        (2733264 / 171875 : ℝ) * Real.pi ^ 4) * w ^ 3 +
      ((-1106036493 / 234256 : ℝ) +
        (1574636468571 / 128840800 : ℝ) * Real.pi +
        (-324187960806 / 44289025 : ℝ) * Real.pi ^ 2 +
        (238135483386 / 221445125 : ℝ) * Real.pi ^ 3 +
        (71928 / 15625 : ℝ) * Real.pi ^ 4) * w ^ 4 +
      ((-116404203 / 26620 : ℝ) + (81310941477 / 5856400 : ℝ) * Real.pi +
        (-39012364593 / 4026275 : ℝ) * Real.pi ^ 2 +
        (6709659624 / 4026275 : ℝ) * Real.pi ^ 3) * w ^ 5 +
      ((-6125811 / 2420 : ℝ) + (351483489 / 33275 : ℝ) * Real.pi +
        (-3286924101 / 366025 : ℝ) * Real.pi ^ 2 +
        (662338404 / 366025 : ℝ) * Real.pi ^ 3) * w ^ 6 +
      ((-46056 / 55 : ℝ) + (3140352 / 605 : ℝ) * Real.pi +
        (-191483064 / 33275 : ℝ) * Real.pi ^ 2 +
        (234135144 / 166375 : ℝ) * Real.pi ^ 3) * w ^ 7 +
      ((-606 / 5 : ℝ) + (822339 / 550 : ℝ) * Real.pi +
        (-7393014 / 3025 : ℝ) * Real.pi ^ 2 +
        (11721024 / 15125 : ℝ) * Real.pi ^ 3) * w ^ 8 +
      ((4809 / 25 : ℝ) * Real.pi + (-6840 / 11 : ℝ) * Real.pi ^ 2 +
        (397008 / 1375 : ℝ) * Real.pi ^ 3) * w ^ 9 +
      ((-72 : ℝ) * Real.pi ^ 2 + (8208 / 125 : ℝ) * Real.pi ^ 3) * w ^ 10 +
      ((864 / 125 : ℝ) * Real.pi ^ 3) * w ^ 11 := by
    rw [hid_y, hy]; ring
  have hb0 : (931 / 100 : ℝ) ≤ (-10309116857649 / 274379367680 : ℝ) +
      (202954974688311 / 3772716305600 : ℝ) * Real.pi +
      (-310067398323891 / 16210890375625 : ℝ) * Real.pi ^ 2 +
      (3833927033488443 / 1783197941318750 : ℝ) * Real.pi ^ 3 +
      (17982 / 228765625 : ℝ) * Real.pi ^ 4 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u]
  have hb1 : (1237 / 20 : ℝ) ≤ (-2169441567147 / 6235894720 : ℝ) +
      (201177896928597 / 342974209600 : ℝ) * Real.pi +
      (-789599030763087 / 2947434613750 : ℝ) * Real.pi ^ 2 +
      (57870634480821 / 1473717306875 : ℝ) * Real.pi ^ 3 +
      (-1366632 / 20796875 : ℝ) * Real.pi ^ 4 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u]
  have hb2 : (358 / 5 : ℝ) ≤ (-798984106653 / 566899520 : ℝ) +
      (16915095863973 / 6235894720 : ℝ) * Real.pi +
      (-358389093393423 / 267948601250 : ℝ) * Real.pi ^ 2 +
      (104283790542036 / 669871503125 : ℝ) * Real.pi ^ 3 +
      (5178816 / 378125 : ℝ) * Real.pi ^ 4 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u]
  have hb3 : (-116689 / 50 : ℝ) ≤ (-21019673001 / 6442040 : ℝ) +
      (10193299333623 / 1417248800 : ℝ) * Real.pi +
      (-1870320292641 / 487179275 : ℝ) * Real.pi ^ 2 +
      (28826659615896 / 60897409375 : ℝ) * Real.pi ^ 3 +
      (2733264 / 171875 : ℝ) * Real.pi ^ 4 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u]
  have hb4 : (-478293 / 100 : ℝ) ≤ (-1106036493 / 234256 : ℝ) +
      (1574636468571 / 128840800 : ℝ) * Real.pi +
      (-324187960806 / 44289025 : ℝ) * Real.pi ^ 2 +
      (238135483386 / 221445125 : ℝ) * Real.pi ^ 3 +
      (71928 / 15625 : ℝ) * Real.pi ^ 4 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u]
  have hb5 : (-118022 / 25 : ℝ) ≤ (-116404203 / 26620 : ℝ) +
      (81310941477 / 5856400 : ℝ) * Real.pi +
      (-39012364593 / 4026275 : ℝ) * Real.pi ^ 2 +
      (6709659624 / 4026275 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb6 : (-187543 / 100 : ℝ) ≤ (-6125811 / 2420 : ℝ) +
      (351483489 / 33275 : ℝ) * Real.pi + (-3286924101 / 366025 : ℝ) * Real.pi ^ 2 +
      (662338404 / 366025 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb7 : (115201 / 50 : ℝ) ≤ (-46056 / 55 : ℝ) + (3140352 / 605 : ℝ) * Real.pi +
      (-191483064 / 33275 : ℝ) * Real.pi ^ 2 +
      (234135144 / 166375 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb8 : (448069 / 100 : ℝ) ≤ (-606 / 5 : ℝ) + (822339 / 550 : ℝ) * Real.pi +
      (-7393014 / 3025 : ℝ) * Real.pi ^ 2 +
      (11721024 / 15125 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb9 : (341891 / 100 : ℝ) ≤ (4809 / 25 : ℝ) * Real.pi +
      (-6840 / 11 : ℝ) * Real.pi ^ 2 + (397008 / 1375 : ℝ) * Real.pi ^ 3 := by
    linarith only [h1l, h1u, h2l, h2u, h3l, h3u]
  have hb10 : (6626 / 5 : ℝ) ≤ (-72 : ℝ) * Real.pi ^ 2 +
      (8208 / 125 : ℝ) * Real.pi ^ 3 := by linarith only [h2u, h3l]
  have h1 : 0 ≤ ((-2169441567147 / 6235894720 : ℝ) +
      (201177896928597 / 342974209600 : ℝ) * Real.pi +
      (-789599030763087 / 2947434613750 : ℝ) * Real.pi ^ 2 +
      (57870634480821 / 1473717306875 : ℝ) * Real.pi ^ 3 +
      (-1366632 / 20796875 : ℝ) * Real.pi ^ 4) * w := by positivity
  have h2 : 0 ≤ ((-798984106653 / 566899520 : ℝ) +
      (16915095863973 / 6235894720 : ℝ) * Real.pi +
      (-358389093393423 / 267948601250 : ℝ) * Real.pi ^ 2 +
      (104283790542036 / 669871503125 : ℝ) * Real.pi ^ 3 +
      (5178816 / 378125 : ℝ) * Real.pi ^ 4) * w ^ 2 := by positivity
  have h3 : (-116689 / 50 : ℝ) * (3 / 22) ^ 3 ≤ ((-21019673001 / 6442040 : ℝ) +
      (10193299333623 / 1417248800 : ℝ) * Real.pi +
      (-1870320292641 / 487179275 : ℝ) * Real.pi ^ 2 +
      (28826659615896 / 60897409375 : ℝ) * Real.pi ^ 3 +
      (2733264 / 171875 : ℝ) * Real.pi ^ 4) * w ^ 3 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 3) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb3 (pow_nonneg hw0 3))
  have h4 : (-478293 / 100 : ℝ) * (3 / 22) ^ 4 ≤ ((-1106036493 / 234256 : ℝ) +
      (1574636468571 / 128840800 : ℝ) * Real.pi +
      (-324187960806 / 44289025 : ℝ) * Real.pi ^ 2 +
      (238135483386 / 221445125 : ℝ) * Real.pi ^ 3 +
      (71928 / 15625 : ℝ) * Real.pi ^ 4) * w ^ 4 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb4 (pow_nonneg hw0 4))
  have h5 : (-118022 / 25 : ℝ) * (3 / 22) ^ 5 ≤ ((-116404203 / 26620 : ℝ) +
      (81310941477 / 5856400 : ℝ) * Real.pi + (-39012364593 / 4026275 : ℝ) * Real.pi ^ 2 +
      (6709659624 / 4026275 : ℝ) * Real.pi ^ 3) * w ^ 5 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 5) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb5 (pow_nonneg hw0 5))
  have h6 : (-187543 / 100 : ℝ) * (3 / 22) ^ 6 ≤ ((-6125811 / 2420 : ℝ) +
      (351483489 / 33275 : ℝ) * Real.pi + (-3286924101 / 366025 : ℝ) * Real.pi ^ 2 +
      (662338404 / 366025 : ℝ) * Real.pi ^ 3) * w ^ 6 :=
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw0 hw1 6) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hb6 (pow_nonneg hw0 6))
  have h7 : 0 ≤ ((-46056 / 55 : ℝ) + (3140352 / 605 : ℝ) * Real.pi +
      (-191483064 / 33275 : ℝ) * Real.pi ^ 2 +
      (234135144 / 166375 : ℝ) * Real.pi ^ 3) * w ^ 7 := by positivity
  have h8 : 0 ≤ ((-606 / 5 : ℝ) + (822339 / 550 : ℝ) * Real.pi +
      (-7393014 / 3025 : ℝ) * Real.pi ^ 2 +
      (11721024 / 15125 : ℝ) * Real.pi ^ 3) * w ^ 8 := by positivity
  have h9 : 0 ≤ ((4809 / 25 : ℝ) * Real.pi + (-6840 / 11 : ℝ) * Real.pi ^ 2 +
      (397008 / 1375 : ℝ) * Real.pi ^ 3) * w ^ 9 := by positivity
  have h10 : 0 ≤ ((-72 : ℝ) * Real.pi ^ 2 + (8208 / 125 : ℝ) * Real.pi ^ 3) * w ^ 10 := by
    positivity
  have h11 : 0 ≤ ((864 / 125 : ℝ) * Real.pi ^ 3) * w ^ 11 := by positivity
  have hpos : 0 ≤ y ^ 5 * ((4 * (1 + 0.11) * Real.pi ^ 2 * (6 / 5) ^ 2 / y ^ 3 -
      9 * Real.pi * (6 / 5) / y ^ 2) * (1 + t + t ^ 2 / 2) +
      (dH_dy (6 / 5) y - Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y)) := by
    linarith only [hid, hb0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  exact nonneg_of_mul_nonneg_right hpos (pow_pos hy_pos 5)

private theorem lowerBoundLa_six_fifths_monotoneOn :
    MonotoneOn (fun y ↦ lowerBoundLa_repaired (6 / 5) y) (Icc (Real.sqrt 3 / 2) 1) := by
  have hcont : ContinuousOn (fun y ↦ lowerBoundLa_repaired (6 / 5) y)
      (Icc (Real.sqrt 3 / 2) 1) := fun y hy ↦
    (hasDerivAt_lowerBoundLa_snd (6 / 5)
      (lt_of_lt_of_le (by positivity) hy.1)).continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc (Real.sqrt 3 / 2) 1) hcont
    (fun y hy ↦ (hasDerivAt_lowerBoundLa_snd (6 / 5) (lt_of_lt_of_le (by positivity)
      (interior_subset hy).1)).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  rw [interior_Icc] at hy
  have hy_pos : 0 < y := lt_trans (by positivity) hy.1
  rw [(hasDerivAt_lowerBoundLa_snd (6 / 5) hy_pos).deriv]
  set t : ℝ := Real.pi * (6 / 5) * (y - 3 / (4 * y))
  have ht_nn : 0 ≤ t := by
    have hsq : 3 / 4 ≤ y ^ 2 := by
      have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3, hy.1]
    have h4 : 0 ≤ 4 * y ^ 2 - 3 := by linarith
    have hsub : y - 3 / (4 * y) = (4 * y ^ 2 - 3) / (4 * y) := by field_simp
    rw [show t = Real.pi * (6 / 5) * ((4 * y ^ 2 - 3) / (4 * y)) by rw [← hsub]]
    positivity
  have hsum : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h3 := Real.sum_le_exp_of_nonneg ht_nn 3
    simpa [Finset.sum_range_succ, Nat.factorial] using h3
  have hexp_pos : 0 < 1 + t + t ^ 2 / 2 := by positivity
  have hexp_le : Real.exp (-t) ≤ 1 / (1 + t + t ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hexp_pos hsum
  have hDH : dH_dy (6 / 5) y -
      Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y ≤ 0 :=
    DH_six_fifths_nonpos hy.1.le hy.2.le
  have hmul : (dH_dy (6 / 5) y - Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y) *
      (1 / (1 + t + t ^ 2 / 2)) ≤
      (dH_dy (6 / 5) y - Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y) *
        Real.exp (-t) := mul_le_mul_of_nonpos_left hexp_le hDH
  have hnum := exp_quad_num_nonneg hy.1.le hy.2.le
  have hdiv : 0 ≤ 4 * (1 + 0.11) * Real.pi ^ 2 * (6 / 5) ^ 2 / y ^ 3 -
      9 * Real.pi * (6 / 5) / y ^ 2 +
      (dH_dy (6 / 5) y - Real.pi * (6 / 5) * (1 + 3 / (4 * y ^ 2)) * H_rep (6 / 5) y) *
        (1 / (1 + t + t ^ 2 / 2)) := by
    rw [← mul_div_cancel_right₀ (4 * (1 + 0.11) * Real.pi ^ 2 * (6 / 5) ^ 2 / y ^ 3 -
      9 * Real.pi * (6 / 5) / y ^ 2) hexp_pos.ne', mul_one_div, ← add_div]
    exact div_nonneg hnum hexp_pos.le
  dsimp only [t] at hmul hdiv
  rw [show -(Real.pi * (6 / 5) * (y - 3 / (4 * y))) =
    -Real.pi * (6 / 5) * (y - 3 / (4 * y)) by ring] at hmul
  linarith only [hmul, hdiv]

private theorem lowerBoundLa_six_fifths_at_sqrt_three_div_two :
    (1 / 2 : ℝ) ≤ lowerBoundLa_repaired (6 / 5) (Real.sqrt 3 / 2) := by
  have hy_id (y : ℝ) (hy0 : y ≠ 0) (hy2 : y ^ 2 = 3 / 4) :
      lowerBoundLa_repaired (6 / 5) y =
        -(3864 / 625 : ℝ) * Real.pi ^ 2 + (78 / 5 : ℝ) * (2 * y) * Real.pi - 114 / 5 := by
    have h1 : 1 / (4 * y) = y / 3 := by field_simp; linarith [hy2]
    have h2 : 1 / y = 4 * y / 3 := by field_simp; linarith [hy2]
    have h3 : 1 / y ^ 2 = 4 / 3 := by field_simp; linarith [hy2]
    have hy3 : y ^ 3 = 3 / 4 * y := by linear_combination y * hy2
    have hy4 : y ^ 4 = 9 / 16 := by linear_combination (y ^ 2 + 3 / 4) * hy2
    have hy5 : y ^ 5 = 9 / 16 * y := by linear_combination y * hy4
    have hy6 : y ^ 6 = 27 / 64 := by linear_combination (y ^ 4 + 3 / 4 * y ^ 2 + 9 / 16) * hy2
    have hsub : y - 3 / (4 * y) = 0 := by
      rw [show 3 / (4 * y) = 3 * (1 / (4 * y)) by ring, h1]; ring
    simp only [lowerBoundLa_repaired_apply, H_rep_apply, hsub, mul_zero, Real.exp_zero, mul_one]
    rw [show 9 * Real.pi * (6 / 5) / y = 9 * Real.pi * (6 / 5) * (1 / y) by ring,
      show 2 * (1 + 0.11) * Real.pi ^ 2 * (6 / 5) ^ 2 / y ^ 2 =
        2 * (1 + 0.11) * Real.pi ^ 2 * (6 / 5) ^ 2 * (1 / y ^ 2) by ring,
      h1, h2, h3]
    ring_nf
    rw [hy2, hy3, hy4, hy5, hy6]
    ring
  have hy2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hval := hy_id (Real.sqrt 3 / 2) (by positivity) hy2
  rw [show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring] at hval
  have hsqrt_gt : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨h1l, _, _, h2u, _, _, _, _⟩ := pi_pow_bounds
  have hprod : (1.732 : ℝ) * 3.1415 < Real.sqrt 3 * Real.pi := by nlinarith
  rw [hval]; linarith

/-- Lower bound $L_a(\alpha, y) \ge 1/2$ throughout $\mathcal{R}_a$. -/
theorem lemma431_repaired {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    (1 / 2 : ℝ) ≤ lowerBoundLa_repaired α y := by
  obtain ⟨hα1, hα2, hy_lo, hy_hi, _, _, _, _⟩ := regionRa_bounds hRa
  have hsqrt_le : Real.sqrt 3 / 2 ≤ 1 := by
    have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hstepB := lowerBoundLa_antitoneOn_fst hy_lo hy_hi
    ⟨hα1, hα2⟩ ⟨by norm_num, le_rfl⟩ hα2
  have hstepC := lowerBoundLa_six_fifths_monotoneOn
    ⟨le_rfl, hsqrt_le⟩ ⟨hy_lo, hy_hi⟩ hy_lo
  exact lowerBoundLa_six_fifths_at_sqrt_three_div_two.trans (hstepC.trans hstepB)

/-! ### Part 2: `lemmad1`, `lemmad2_strict`, and `lemmad2` on $\mathcal{R}_a$ -/

/-- Strict positivity of $\partial_{\alpha}(\partial_{yy} + \frac{2}{y}\partial_y)
\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + iy)$ on $\mathcal{R}_a$. -/
theorem lemmad1 {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    0 < deriv (fun a : ℝ ↦
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
      (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y) α := by
  obtain ⟨_, _, _, _, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  have hpos : 0 < Real.pi / y ^ 4 * Real.exp (-Real.pi * α / y) := by positivity
  have hmul : 0 < Real.pi / y ^ 4 * Real.exp (-Real.pi * α / y) *
      lowerBoundLa_repaired α y :=
    mul_pos hpos (lt_of_lt_of_le (by norm_num) (lemma431_repaired hRa))
  exact lt_of_lt_of_le hmul (lemma430_repaired hRa)

/-- Strict positivity of $(\partial_{yy} + \frac{2}{y}\partial_y)
\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + iy)$ on $\mathcal{R}_a$ for $\alpha > 1$. -/
theorem deriv2_add_deriv1_W_half_pos_of_regionRa {α y : ℝ}
    (hRa : (α, y) ∈ regionRa) (hα : 1 < α) :
    0 < deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
      (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  obtain ⟨_, hα2, hy_lo, hy_hi, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  let F : ℝ → ℝ := fun a ↦
    deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
    (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y
  have hcont : ContinuousOn F (Icc 1 α) := fun a ha ↦
    (hasDerivAt_deriv2_add_deriv1_W_half (lt_of_lt_of_le zero_lt_one ha.1)
      hy_pos).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ a ∈ interior (Icc 1 α), 0 < deriv F a := fun a ha ↦ by
    rw [interior_Icc] at ha
    exact lemmad1 ((mem_regionRa_iff (a, y)).mpr ⟨ha.1.le, ha.2.le.trans hα2, hy_lo, hy_hi⟩)
  have hlt := (strictMonoOn_of_deriv_pos (convex_Icc 1 α) hcont hderiv_pos)
    ⟨le_rfl, hα.le⟩ ⟨hα.le, le_rfl⟩ hα
  have hzero : F 1 = 0 := by
    dsimp [F]
    have h1 : deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) 1
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y = 0 :=
      lemma41_zero_alpha_one hy_pos
    have h2 : deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) 1
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y = 0 := by
      have hev : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) 1
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) =ᶠ[𝓝 y]
          fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hy_pos) fun t ht ↦ lemma41_zero_alpha_one ht
      rw [hev.deriv_eq, deriv_const]
    rw [h1, h2, mul_zero, add_zero]
  rw [hzero] at hlt
  exact hlt

/-- Strict vertical monotonicity on $\mathcal{R}_a$ when $\alpha > 1$ and $y > \sqrt{3}/2$. -/
theorem lemmad2_strict {α y : ℝ} (hRa : (α, y) ∈ regionRa)
    (hα : 1 < α) (hy_gt : Real.sqrt 3 / 2 < y) :
    0 < deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  obtain ⟨_, hα2, _, hy_hi, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  have hα_pos : 0 < α := by linarith
  let φ : ℝ → ℝ := fun u ↦ W (1 / (2 * Real.pi)) α
    (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))
  let g : ℝ → ℝ := fun t ↦ t ^ 2 * deriv φ t
  have h_hasDeriv : ∀ t : ℝ, 0 < t →
      HasDerivAt g (t ^ 2 * (deriv (deriv φ) t + (2 / t) * deriv φ t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
      (hasDerivAt_deriv_W_half_im hα_pos ht).differentiableAt.hasDerivAt
    refine (h1.fun_mul h2).congr_deriv ?_; field_simp [ht.ne']; ring
  have hcont : ContinuousOn g (Icc (Real.sqrt 3 / 2) y) := fun t ht ↦
    (h_hasDeriv t (lt_of_lt_of_le (by positivity) ht.1)).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ t ∈ interior (Icc (Real.sqrt 3 / 2) y), 0 < deriv g t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    rw [(h_hasDeriv t ht_pos).deriv]
    exact mul_pos (sq_pos_of_pos ht_pos)
      (deriv2_add_deriv1_W_half_pos_of_regionRa
        ((mem_regionRa_iff (α, t)).mpr ⟨hα.le, hα2, ht.1.le, ht.2.le.trans hy_hi⟩) hα)
  have hlt := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont hderiv_pos)
    ⟨le_rfl, hy_gt.le⟩ ⟨hy_gt.le, le_rfl⟩ hy_gt
  have hzero : g (Real.sqrt 3 / 2) = 0 := by
    dsimp [g, φ]; rw [deriv_W_im_hexagonalPoint hα_pos (1 / (2 * Real.pi)), mul_zero]
  rw [hzero] at hlt
  exact pos_of_mul_pos_right hlt (sq_nonneg y)

/-- Vertical monotonicity $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + iy) \ge 0$
on $\mathcal{R}_a$. -/
theorem lemmad2 {α y : ℝ} (hRa : (α, y) ∈ regionRa) :
    0 ≤ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  obtain ⟨hα1, _, hy_lo, _, _, _, hy_pos, _⟩ := regionRa_bounds hRa
  rcases eq_or_lt_of_le hα1 with rfl | hα_gt
  · rw [lemma41_zero_alpha_one hy_pos]
  · rcases eq_or_lt_of_le hy_lo with hy_eq | hy_gt
    · rw [← hy_eq, lemma41_zero_hexagonal_im (lt_trans zero_lt_one hα_gt)]
    · exact (lemmad2_strict hRa hα_gt hy_gt).le

/-! ### Part 3: Smoothness, Mixed Partial Symmetry, and `Lemma41` (`\eqref{HHH}`) -/

private def phiW (p : ℝ × ℝ) : ℝ :=
  W (1 / (2 * Real.pi)) p.1 (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I))

private def dphiW_dy (p : ℝ × ℝ) : ℝ := deriv (fun u : ℝ ↦ phiW (p.1, u)) p.2

private def d2phiW_dy2 (p : ℝ × ℝ) : ℝ := deriv (fun t : ℝ ↦ dphiW_dy (p.1, t)) p.2

private def d3phiW_dady2 (p : ℝ × ℝ) : ℝ := deriv (fun s : ℝ ↦ d2phiW_dy2 (s, p.2)) p.1

private theorem mem_pos_quad {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    (a, y) ∈ Ioi 0 ×ˢ Ioi 0 := mk_mem_prod ha hy

private theorem contDiffOn_phiW : ContDiffOn ℝ ∞ phiW (Ioi 0 ×ˢ Ioi 0) := by
  have hcomp : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ ↦ W (1 / (2 * Real.pi)) q.1
        (UpperHalfPlane.ofComplex ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I)))
      (Ioi 0 ×ˢ univ ×ˢ Ioi 0) := contDiffOn_W (1 / (2 * Real.pi))
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, ((1 / 2 : ℝ), p.2))) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  exact hcomp.comp hmap.contDiffOn fun p hp ↦ ⟨hp.1, trivial, hp.2⟩

private theorem contDiffAt_phiW {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    ContDiffAt ℝ 4 phiW p :=
  (contDiffOn_phiW.of_le (by simp)).contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hp)

private theorem hasDerivAt_phiW_snd {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ phiW (a, t)) (fderiv ℝ phiW (a, y) (0, 1)) y := by
  have hd : HasFDerivAt phiW (fderiv ℝ phiW (a, y)) (a, y) :=
    (contDiffAt_phiW (mem_pos_quad ha hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ ↦ (a, t)) (0, 1) y :=
    (hasDerivAt_const y a).prodMk (hasDerivAt_id y)
  exact hd.comp_hasDerivAt y hp

private theorem dphiW_dy_eq_fderiv {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    dphiW_dy p = fderiv ℝ phiW p (0, 1) := (hasDerivAt_phiW_snd hp.1 hp.2).deriv

private theorem contDiffAt_dphiW_dy {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    ContDiffAt ℝ 3 dphiW_dy p := by
  have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ phiW q (0, 1)) =ᶠ[𝓝 p] dphiW_dy :=
    Filter.Eventually.mono ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hp)
      fun q hq ↦ (dphiW_dy_eq_fderiv hq).symm
  have hfd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ fderiv ℝ phiW q (0, 1)) p :=
    ((contDiffAt_phiW hp).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact hfd.congr_of_eventuallyEq hev.symm

private theorem hasDerivAt_dphiW_dy_fst {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun s : ℝ ↦ dphiW_dy (s, y)) (fderiv ℝ dphiW_dy (a, y) (1, 0)) a := by
  have hd : HasFDerivAt dphiW_dy (fderiv ℝ dphiW_dy (a, y)) (a, y) :=
    (contDiffAt_dphiW_dy (mem_pos_quad ha hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hp : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a y)
  exact hd.comp_hasDerivAt a hp

private theorem hasDerivAt_dphiW_dy_snd {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ dphiW_dy (a, t)) (fderiv ℝ dphiW_dy (a, y) (0, 1)) y := by
  have hd : HasFDerivAt dphiW_dy (fderiv ℝ dphiW_dy (a, y)) (a, y) :=
    (contDiffAt_dphiW_dy (mem_pos_quad ha hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ ↦ (a, t)) (0, 1) y :=
    (hasDerivAt_const y a).prodMk (hasDerivAt_id y)
  exact hd.comp_hasDerivAt y hp

private theorem d2phiW_dy2_eq_fderiv {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    d2phiW_dy2 p = fderiv ℝ dphiW_dy p (0, 1) := (hasDerivAt_dphiW_dy_snd hp.1 hp.2).deriv

private theorem contDiffAt_d2phiW_dy2 {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    ContDiffAt ℝ 2 d2phiW_dy2 p := by
  have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ dphiW_dy q (0, 1)) =ᶠ[𝓝 p] d2phiW_dy2 :=
    Filter.Eventually.mono ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hp)
      fun q hq ↦ (d2phiW_dy2_eq_fderiv hq).symm
  have hfd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ fderiv ℝ dphiW_dy q (0, 1)) p :=
    ((contDiffAt_dphiW_dy hp).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact hfd.congr_of_eventuallyEq hev.symm

private theorem hasDerivAt_d2phiW_dy2_fst {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun s : ℝ ↦ d2phiW_dy2 (s, y)) (fderiv ℝ d2phiW_dy2 (a, y) (1, 0)) a := by
  have hd : HasFDerivAt d2phiW_dy2 (fderiv ℝ d2phiW_dy2 (a, y)) (a, y) :=
    (contDiffAt_d2phiW_dy2 (mem_pos_quad ha hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hp : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a y)
  exact hd.comp_hasDerivAt a hp

private theorem d3phiW_dady2_eq_fderiv {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    d3phiW_dady2 p = fderiv ℝ d2phiW_dy2 p (1, 0) := (hasDerivAt_d2phiW_dy2_fst hp.1 hp.2).deriv

private theorem continuousAt_d3phiW_dady2 {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    ContinuousAt d3phiW_dady2 p := by
  have hev : (fun q : ℝ × ℝ ↦ fderiv ℝ d2phiW_dy2 q (1, 0)) =ᶠ[𝓝 p] d3phiW_dady2 :=
    Filter.Eventually.mono ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hp)
      fun q hq ↦ (d3phiW_dady2_eq_fderiv hq).symm
  have hfd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ fderiv ℝ d2phiW_dy2 q (1, 0)) p :=
    ((contDiffAt_d2phiW_dy2 hp).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact hfd.continuousAt.congr hev

private theorem deriv_snd_deriv_fst_dphiW_dy {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ dphiW_dy (s, t)) a) y =
      deriv (fun s : ℝ ↦ d2phiW_dy2 (s, y)) a := by
  have hev1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ dphiW_dy (s, t)) a) =ᶠ[𝓝 y]
      fun t : ℝ ↦ fderiv ℝ dphiW_dy (a, t) (1, 0) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hy)
      fun t ht ↦ (hasDerivAt_dphiW_dy_fst ha ht).deriv
  have hev2 : (fun s : ℝ ↦ d2phiW_dy2 (s, y)) =ᶠ[𝓝 a]
      fun s : ℝ ↦ fderiv ℝ dphiW_dy (s, y) (0, 1) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ha)
      fun s hs ↦ d2phiW_dy2_eq_fderiv (mem_pos_quad hs hy)
  rw [hev1.deriv_eq, hev2.deriv_eq]
  have hf2 : ContDiffAt ℝ 2 (fderiv ℝ dphiW_dy) (a, y) :=
    (contDiffAt_dphiW_dy (mem_pos_quad ha hy)).fderiv_right (by norm_num)
  have hdf : HasFDerivAt (fderiv ℝ dphiW_dy) (fderiv ℝ (fderiv ℝ dphiW_dy) (a, y)) (a, y) :=
    (hf2.differentiableAt (by simp)).hasFDerivAt
  have hd_t : HasDerivAt (fun t : ℝ ↦ fderiv ℝ dphiW_dy (a, t) (1, 0))
      (fderiv ℝ (fderiv ℝ dphiW_dy) (a, y) (0, 1) (1, 0)) y := by
    have hp : HasDerivAt (fun t : ℝ ↦ (a, t)) (0, 1) y :=
      (hasDerivAt_const y a).prodMk (hasDerivAt_id y)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp (a, y) hdf).comp_hasDerivAt y hp
  have hd_s : HasDerivAt (fun s : ℝ ↦ fderiv ℝ dphiW_dy (s, y) (0, 1))
      (fderiv ℝ (fderiv ℝ dphiW_dy) (a, y) (1, 0) (0, 1)) a := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a y)
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (a, y) hdf).comp_hasDerivAt a hp
  rw [hd_t.deriv, hd_s.deriv]
  exact ((contDiffAt_dphiW_dy (mem_pos_quad ha hy)).isSymmSndFDerivAt (by norm_num)).eq
    (0, 1) (1, 0)

/-- First-order positivity in $\alpha$ at $\alpha = 1$:
$\partial_{\alpha}\partial_y \mathcal{W}_{1/(2\pi)}(1; \frac{1}{2} + iy) > 0$
for $y > \sqrt{3}/2$. -/
theorem lemma41_first_order_alpha {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    0 < deriv (fun a : ℝ ↦
      deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y) 1 := by
  have hy_pos : 0 < y := lt_trans (by positivity) hy
  rcases le_or_gt 1 y with hy_ge | hy_lt
  · have hd1 : HasDerivAt (fun a : ℝ ↦ dphiW_dy (a, y)) (fderiv ℝ dphiW_dy (1, y) (1, 0)) 1 :=
      hasDerivAt_dphiW_dy_fst zero_lt_one hy_pos
    have hle_ne : 𝓝[>] (1 : ℝ) ≤ 𝓝[≠] (1 : ℝ) :=
      nhdsWithin_mono 1 fun _ hx ↦ ne_of_gt hx
    have htend1 : Tendsto (slope (fun a : ℝ ↦ dphiW_dy (a, y)) 1) (𝓝[>] (1 : ℝ))
        (𝓝 (deriv (fun a : ℝ ↦ dphiW_dy (a, y)) 1)) := by
      rw [hd1.deriv]
      exact (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left hle_ne
    let low : ℝ → ℝ := fun a ↦
      2 * a ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / a) * 0.316 * (a + 1)
    have hlow_tend : Tendsto low (𝓝[>] (1 : ℝ)) (𝓝 (low 1)) := by
      have hcont : ContinuousAt low 1 := by
        dsimp [low]
        refine (((((continuousAt_const.fun_mul
          (continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero))).fun_mul
          continuousAt_const).fun_mul
          (Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div continuousAt_id one_ne_zero))).fun_mul
          continuousAt_const).fun_mul
          (continuousAt_id.fun_add continuousAt_const))
      exact hcont.continuousWithinAt
    have hev : ∀ᶠ a in 𝓝[>] (1 : ℝ),
        low a ≤ slope (fun a : ℝ ↦ dphiW_dy (a, y)) 1 a := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 6 / 5)] with a ha
      have ha0 : 0 < a := by linarith [ha.1]
      have hRb : (a, y) ∈ regionRb := (mem_regionRb_iff (a, y)).mpr ⟨ha.1.le, ha.2.le, hy_ge⟩
      obtain ⟨α₀, _, _, hB, h43⟩ := lemma43_repaired hRb
      have h44 := lemma44_repaired hRb hB
      have hpre : 0 < 2 * a ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / a) := by
        positivity
      have hle : 2 * a ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / a) *
          (0.316 * (a ^ 2 - 1)) ≤ dphiW_dy (a, y) := by
        calc 2 * a ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / a) *
              (0.316 * (a ^ 2 - 1))
            ≤ 2 * a ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / a) *
                lowerBoundLb (regionRbB α₀ y) a y :=
              mul_le_mul_of_nonneg_left h44 hpre.le
          _ ≤ dphiW_dy (a, y) := h43
      have hzero : dphiW_dy (1, y) = 0 := lemma41_zero_alpha_one hy_pos
      have ha1 : 0 < a - 1 := sub_pos.mpr ha.1
      rw [slope_def_field, hzero, sub_zero, le_div_iff₀ ha1]
      calc low a * (a - 1)
          = 2 * a ^ (-(5 / 2 : ℝ)) * Real.sqrt y * Real.exp (-Real.pi * y / a) *
              (0.316 * (a ^ 2 - 1)) := by dsimp [low]; ring
        _ ≤ dphiW_dy (a, y) := hle
    have hle_lim : low 1 ≤ deriv (fun a : ℝ ↦ dphiW_dy (a, y)) 1 :=
      le_of_tendsto_of_tendsto hlow_tend htend1 hev
    have hlow_pos : 0 < low 1 := by
      dsimp [low]
      rw [Real.one_rpow]
      positivity
    exact lt_of_lt_of_le hlow_pos hle_lim
  · let g : ℝ → ℝ := fun t ↦ t ^ 2 * deriv (fun s : ℝ ↦ dphiW_dy (s, t)) 1
    have h_hasDeriv : ∀ t : ℝ, 0 < t →
        HasDerivAt g
          (t ^ 2 * deriv (fun s : ℝ ↦ d2phiW_dy2 (s, t) + (2 / t) * dphiW_dy (s, t)) 1)
          t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_id t).fun_pow 2
      have hsym := deriv_snd_deriv_fst_dphiW_dy zero_lt_one ht
      have h2_raw : HasDerivAt (fun u : ℝ ↦ deriv (fun s : ℝ ↦ dphiW_dy (s, u)) 1)
          (deriv (fun u : ℝ ↦ deriv (fun s : ℝ ↦ dphiW_dy (s, u)) 1) t) t := by
        have hev : (fun u : ℝ ↦ deriv (fun s : ℝ ↦ dphiW_dy (s, u)) 1) =ᶠ[𝓝 t]
            fun u : ℝ ↦ fderiv ℝ dphiW_dy (1, u) (1, 0) :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht)
            fun u hu ↦ (hasDerivAt_dphiW_dy_fst zero_lt_one hu).deriv
        have hfd : DifferentiableAt ℝ (fun u : ℝ ↦ fderiv ℝ dphiW_dy (1, u) (1, 0)) t := by
          have hc : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ fderiv ℝ dphiW_dy q (1, 0)) (1, t) :=
            ((contDiffAt_dphiW_dy (mem_pos_quad zero_lt_one ht)).fderiv_right
              (by norm_num)).clm_apply contDiffAt_const
          exact (hc.differentiableAt (by simp)).comp t
            ((differentiableAt_const 1).prodMk differentiableAt_id)
        exact (hfd.congr_of_eventuallyEq hev).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ ↦ deriv (fun s : ℝ ↦ dphiW_dy (s, u)) 1)
          (deriv (fun s : ℝ ↦ d2phiW_dy2 (s, t)) 1) t := by
        rw [← hsym]; exact h2_raw
      have hsum : deriv (fun s : ℝ ↦ d2phiW_dy2 (s, t) + (2 / t) * dphiW_dy (s, t)) 1 =
          deriv (fun s : ℝ ↦ d2phiW_dy2 (s, t)) 1 +
            (2 / t) * deriv (fun s : ℝ ↦ dphiW_dy (s, t)) 1 := by
        have hda := hasDerivAt_d2phiW_dy2_fst zero_lt_one ht
        have hdb := (hasDerivAt_dphiW_dy_fst zero_lt_one ht).const_mul (2 / t)
        have hda_eq : deriv (fun s : ℝ ↦ d2phiW_dy2 (s, t)) 1 = fderiv ℝ d2phiW_dy2 (1, t) (1, 0) :=
          hda.deriv
        have hdb_eq : deriv (fun s : ℝ ↦ dphiW_dy (s, t)) 1 = fderiv ℝ dphiW_dy (1, t) (1, 0) :=
          (hasDerivAt_dphiW_dy_fst zero_lt_one ht).deriv
        rw [(hda.fun_add hdb).deriv, hda_eq, hdb_eq]
      refine (h1.fun_mul h2).congr_deriv ?_
      rw [hsum]; field_simp [ht.ne']; ring
    have hcont : ContinuousOn g (Icc (Real.sqrt 3 / 2) y) := fun t ht ↦
      (h_hasDeriv t (lt_of_lt_of_le (by positivity) ht.1)).continuousAt.continuousWithinAt
    have hderiv_pos : ∀ t ∈ interior (Icc (Real.sqrt 3 / 2) y), 0 < deriv g t := fun t ht ↦ by
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := lt_trans (by positivity) ht.1
      rw [(h_hasDeriv t ht_pos).deriv]
      exact mul_pos (sq_pos_of_pos ht_pos)
        (lemmad1 ((mem_regionRa_iff (1, t)).mpr
          ⟨le_rfl, by norm_num, ht.1.le, ht.2.le.trans hy_lt.le⟩))
    have hlt := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont hderiv_pos)
      ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy
    have hzero : g (Real.sqrt 3 / 2) = 0 := by
      dsimp [g]
      have hev : (fun s : ℝ ↦ dphiW_dy (s, Real.sqrt 3 / 2)) =ᶠ[𝓝 1] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds zero_lt_one)
          fun s hs ↦ lemma41_zero_hexagonal_im hs
      rw [hev.deriv_eq, deriv_const, mul_zero]
    rw [hzero] at hlt
    exact pos_of_mul_pos_right hlt (sq_nonneg y)

/-- First-order positivity in $y$ at $y = \sqrt{3}/2$:
$\partial_{yy}\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i\frac{\sqrt{3}}{2}) > 0$
for $\alpha > 1$. -/
theorem lemma41_first_order_y {α : ℝ} (hα : 1 < α) :
    0 < deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t)
      (Real.sqrt 3 / 2) := by
  have hzero : deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I)))
      (Real.sqrt 3 / 2) = 0 :=
    lemma41_zero_hexagonal_im (lt_trans zero_lt_one hα)
  have hsqrt_le : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hpos : 0 < deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) (Real.sqrt 3 / 2) +
      (2 / (Real.sqrt 3 / 2)) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) (Real.sqrt 3 / 2) := by
    rcases le_or_gt α (6 / 5) with hα_le | hα_gt
    · exact deriv2_add_deriv1_W_half_pos_of_regionRa
        ((mem_regionRa_iff (α, Real.sqrt 3 / 2)).mpr ⟨hα.le, hα_le, le_rfl, hsqrt_le⟩) hα
    · exact lemmaw1 ((mem_regionRd_iff (α, Real.sqrt 3 / 2)).mpr
        ⟨hα_gt.le, le_rfl, hsqrt_le.trans (by linarith)⟩)
  rw [hzero, mul_zero, add_zero] at hpos
  exact hpos

/-- Positivity of the leading mixed third-order derivative at $(1, \sqrt{3}/2)$:
$\partial_\alpha \partial_{yy} \mathcal{W}_{1/(2\pi)}(1; \frac{1}{2} + i\frac{\sqrt{3}}{2}) > 0$. -/
theorem lemma41_mixed_pos :
    0 < deriv (fun a : ℝ ↦
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t)
        (Real.sqrt 3 / 2)) 1 := by
  have hsqrt_le : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hRa : (1, Real.sqrt 3 / 2) ∈ regionRa :=
    (mem_regionRa_iff (1, Real.sqrt 3 / 2)).mpr ⟨le_rfl, by norm_num, le_rfl, hsqrt_le⟩
  have hd1 := lemmad1 hRa
  have hev : (fun a : ℝ ↦ deriv (fun t : ℝ ↦ dphiW_dy (a, t)) (Real.sqrt 3 / 2) +
      (2 / (Real.sqrt 3 / 2)) * dphiW_dy (a, Real.sqrt 3 / 2)) =ᶠ[𝓝 1]
      fun a : ℝ ↦ deriv (fun t : ℝ ↦ dphiW_dy (a, t)) (Real.sqrt 3 / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with a ha
    have h0 : dphiW_dy (a, Real.sqrt 3 / 2) = 0 := lemma41_zero_hexagonal_im ha
    rw [h0, mul_zero, add_zero]
  change 0 < deriv (fun a : ℝ ↦ deriv (fun t : ℝ ↦ dphiW_dy (a, t)) (Real.sqrt 3 / 2)) 1
  rw [← hev.deriv_eq]
  exact hd1

/-- Second-order mixed-limit identity (`\eqref{HHH}`):
$$\lim_{(\alpha, y) \to (1, \sqrt{3}/2)}
\frac{\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + iy)}
{(\alpha - 1)(y - \sqrt{3}/2)} =
\partial_\alpha \partial_{yy}\mathcal{W}_{1/(2\pi)}(1; \frac{1}{2} + i\frac{\sqrt{3}}{2}) > 0.$$ -/
theorem lemma41_eq_HHH :
    let L : ℝ := deriv (fun a : ℝ ↦
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t)
        (Real.sqrt 3 / 2)) 1
    0 < L ∧
      Tendsto (fun p : ℝ × ℝ ↦
        deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) p.1
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) p.2 /
          ((p.1 - 1) * (p.2 - Real.sqrt 3 / 2)))
        (𝓝 (1, Real.sqrt 3 / 2) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 1 ∧ p.2 ≠ Real.sqrt 3 / 2})
        (𝓝 L) := by
  refine ⟨lemma41_mixed_pos, ?_⟩
  set L : ℝ := d3phiW_dady2 (1, Real.sqrt 3 / 2)
  have hcont : ContinuousAt d3phiW_dady2 (1, Real.sqrt 3 / 2) :=
    continuousAt_d3phiW_dady2 (mem_pos_quad zero_lt_one (by positivity))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  set r : ℝ := min δ₀ (min (1 / 2) (Real.sqrt 3 / 4))
  have hr_pos : 0 < r := lt_min hδ₀ (lt_min (by norm_num) (by positivity))
  rw [Filter.eventually_inf_principal, Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, ?_⟩
  rintro ⟨a, y⟩ hdist ⟨ha_ne, hy_ne⟩
  have hda : |a - 1| < r := (Real.dist_eq a 1 ▸ (le_max_left _ _).trans_lt hdist)
  have hdy : |y - Real.sqrt 3 / 2| < r :=
    (Real.dist_eq y (Real.sqrt 3 / 2) ▸ (le_max_right _ _).trans_lt hdist)
  have ha_pos : 0 < a := by
    have : |a - 1| < 1 / 2 := hda.trans_le (min_le_of_right_le (min_le_left _ _))
    linarith [(abs_lt.mp this).1]
  have hy_lo : Real.sqrt 3 / 4 < y := by
    have : |y - Real.sqrt 3 / 2| < Real.sqrt 3 / 4 :=
      hdy.trans_le (min_le_of_right_le (min_le_right _ _))
    linarith [(abs_lt.mp this).1]
  have hy_hi : y < Real.sqrt 3 := by
    have : |y - Real.sqrt 3 / 2| < Real.sqrt 3 / 4 :=
      hdy.trans_le (min_le_of_right_le (min_le_right _ _))
    linarith [(abs_lt.mp this).2]
  have hy_pos : 0 < y := lt_trans (by positivity) hy_lo
  have h0_f : dphiW_dy (a, Real.sqrt 3 / 2) = 0 := lemma41_zero_hexagonal_im ha_pos
  have h_eta : ∃ η ∈ Ioo (Real.sqrt 3 / 4) (Real.sqrt 3),
      |η - Real.sqrt 3 / 2| < |y - Real.sqrt 3 / 2| ∧
      dphiW_dy (a, y) = (y - Real.sqrt 3 / 2) * d2phiW_dy2 (a, η) := by
    rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
    · have hcont_y : ContinuousOn (fun t : ℝ ↦ dphiW_dy (a, t)) (Icc y (Real.sqrt 3 / 2)) :=
        fun t ht ↦ (hasDerivAt_dphiW_dy_snd ha_pos
          (lt_of_lt_of_le hy_pos ht.1)).continuousAt.continuousWithinAt
      have hdiff_y : ∀ t ∈ Ioo y (Real.sqrt 3 / 2),
          HasDerivAt (fun t : ℝ ↦ dphiW_dy (a, t)) (d2phiW_dy2 (a, t)) t := fun t ht ↦
        (hasDerivAt_dphiW_dy_snd ha_pos (lt_trans hy_pos ht.1)).congr_deriv
          (d2phiW_dy2_eq_fderiv (mem_pos_quad ha_pos (lt_trans hy_pos ht.1))).symm
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ dphiW_dy (a, t))
        (fun t ↦ d2phiW_dy2 (a, t)) hy_lt hcont_y hdiff_y
      refine ⟨η, ⟨hy_lo.trans hη.1, hη.2.trans (by linarith [hy_pos])⟩, ?_, ?_⟩
      · rw [abs_of_neg (sub_neg.mpr hη.2), abs_of_neg (sub_neg.mpr hy_lt)]; linarith [hη.1]
      · rw [h0_f, zero_sub, eq_div_iff (sub_ne_zero.mpr (ne_of_gt hy_lt))] at hslope; linarith
    · have hcont_y : ContinuousOn (fun t : ℝ ↦ dphiW_dy (a, t)) (Icc (Real.sqrt 3 / 2) y) :=
        fun t ht ↦ (hasDerivAt_dphiW_dy_snd ha_pos
          (lt_of_lt_of_le (by positivity) ht.1)).continuousAt.continuousWithinAt
      have hdiff_y : ∀ t ∈ Ioo (Real.sqrt 3 / 2) y,
          HasDerivAt (fun t : ℝ ↦ dphiW_dy (a, t)) (d2phiW_dy2 (a, t)) t := fun t ht ↦
        (hasDerivAt_dphiW_dy_snd ha_pos (lt_trans (by positivity) ht.1)).congr_deriv
          (d2phiW_dy2_eq_fderiv (mem_pos_quad ha_pos (lt_trans (by positivity) ht.1))).symm
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ dphiW_dy (a, t))
        (fun t ↦ d2phiW_dy2 (a, t)) hy_gt hcont_y hdiff_y
      refine ⟨η, ⟨(by linarith [show 0 < Real.sqrt 3 by positivity] :
          Real.sqrt 3 / 4 < Real.sqrt 3 / 2).trans hη.1, hη.2.trans hy_hi⟩, ?_, ?_⟩
      · rw [abs_of_pos (sub_pos.mpr hη.1), abs_of_pos (sub_pos.mpr hy_gt)]; linarith [hη.2]
      · rw [h0_f, sub_zero, eq_div_iff (sub_ne_zero.mpr hy_gt.ne')] at hslope; linarith
  obtain ⟨η, hη_mem, hη_dist, h_fy⟩ := h_eta
  have hη_pos : 0 < η := lt_trans (by positivity) hη_mem.1
  have hg0 : d2phiW_dy2 (1, η) = 0 := by
    have hev : (fun t : ℝ ↦ dphiW_dy (1, t)) =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hη_pos) fun t ht ↦ lemma41_zero_alpha_one ht
    dsimp [d2phiW_dy2]; rw [hev.deriv_eq, deriv_const]
  have h_xi : ∃ ξ, |ξ - 1| < |a - 1| ∧
      d2phiW_dy2 (a, η) = (a - 1) * d3phiW_dady2 (ξ, η) := by
    rcases lt_or_gt_of_ne ha_ne with ha_lt | ha_gt
    · have hcont_a : ContinuousOn (fun s : ℝ ↦ d2phiW_dy2 (s, η)) (Icc a 1) := fun s hs ↦
        (hasDerivAt_d2phiW_dy2_fst (lt_of_lt_of_le ha_pos hs.1)
          hη_pos).continuousAt.continuousWithinAt
      have hdiff_a : ∀ s ∈ Ioo a 1,
          HasDerivAt (fun s : ℝ ↦ d2phiW_dy2 (s, η)) (d3phiW_dady2 (s, η)) s := fun s hs ↦
        (hasDerivAt_d2phiW_dy2_fst (lt_trans ha_pos hs.1) hη_pos).congr_deriv
          (d3phiW_dady2_eq_fderiv (mem_pos_quad (lt_trans ha_pos hs.1) hη_pos)).symm
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ d2phiW_dy2 (s, η))
        (fun s ↦ d3phiW_dady2 (s, η)) ha_lt hcont_a hdiff_a
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr ha_lt)]; linarith [hξ.1]
      · rw [hg0, zero_sub] at hslope
        rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt ha_lt))] at hslope; linarith
    · have hcont_a : ContinuousOn (fun s : ℝ ↦ d2phiW_dy2 (s, η)) (Icc 1 a) := fun s hs ↦
        (hasDerivAt_d2phiW_dy2_fst (lt_of_lt_of_le zero_lt_one hs.1)
          hη_pos).continuousAt.continuousWithinAt
      have hdiff_a : ∀ s ∈ Ioo 1 a,
          HasDerivAt (fun s : ℝ ↦ d2phiW_dy2 (s, η)) (d3phiW_dady2 (s, η)) s := fun s hs ↦
        (hasDerivAt_d2phiW_dy2_fst (lt_trans zero_lt_one hs.1) hη_pos).congr_deriv
          (d3phiW_dady2_eq_fderiv (mem_pos_quad (lt_trans zero_lt_one hs.1) hη_pos)).symm
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ d2phiW_dy2 (s, η))
        (fun s ↦ d3phiW_dady2 (s, η)) ha_gt hcont_a hdiff_a
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr ha_gt)]; linarith [hξ.2]
      · rw [hg0, sub_zero, eq_div_iff (sub_ne_zero.mpr ha_gt.ne')] at hslope; linarith
  obtain ⟨ξ, hξ_dist, h_ga⟩ := h_xi
  have hquot : dphiW_dy (a, y) / ((a - 1) * (y - Real.sqrt 3 / 2)) = d3phiW_dady2 (ξ, η) := by
    have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha_ne
    have h2 : y - Real.sqrt 3 / 2 ≠ 0 := sub_ne_zero.mpr hy_ne
    rw [h_fy, h_ga]
    calc (y - Real.sqrt 3 / 2) * ((a - 1) * d3phiW_dady2 (ξ, η)) /
          ((a - 1) * (y - Real.sqrt 3 / 2))
        = ((a - 1) * (y - Real.sqrt 3 / 2)) * d3phiW_dady2 (ξ, η) /
            ((a - 1) * (y - Real.sqrt 3 / 2)) := by ring
      _ = d3phiW_dady2 (ξ, η) := mul_div_cancel_left₀ _ (mul_ne_zero h1 h2)
  have hξ_eta_dist : dist (ξ, η) (1, Real.sqrt 3 / 2) < δ₀ := by
    have h1 : dist ξ 1 < r := by rw [Real.dist_eq]; exact hξ_dist.trans hda
    have h2 : dist η (Real.sqrt 3 / 2) < r := by rw [Real.dist_eq]; exact hη_dist.trans hdy
    exact (max_lt h1 h2).trans_le (min_le_left _ _)
  change dist (dphiW_dy (a, y) / ((a - 1) * (y - Real.sqrt 3 / 2)))
    (d3phiW_dady2 (1, Real.sqrt 3 / 2)) < ε
  rw [hquot]
  exact hball hξ_eta_dist

/-! ### Part 4: Global Vertical Monotonicity (`prop41`) and Minimization (`thm41`) -/

/-- Global strict vertical monotonicity on $\{\alpha > 1,\; y > \sqrt{3}/2\}$:
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + iy) > 0$. -/
theorem prop41_strict {α y : ℝ} (hα : 1 < α) (hy : Real.sqrt 3 / 2 < y) :
    0 < deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  have hmem : (α, y) ∈ regionRa ∪ regionRb ∪ regionRc ∪ regionRd := by
    rw [region_union_eq]; exact ⟨hα.le, hy.le⟩
  rcases hmem with ((hRa | hRb) | hRc) | hRd
  · exact lemmad2_strict hRa hα hy
  · exact lemma42_strict hRb hα
  · exact lemma409 hRc
  · exact lemmaw2_strict hRd hy

/-- Global vertical monotonicity on $\{\alpha \ge 1,\; y \ge \sqrt{3}/2\}$:
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + iy) \ge 0$. -/
theorem prop41 {α y : ℝ} (hα : 1 ≤ α) (hy : Real.sqrt 3 / 2 ≤ y) :
    0 ≤ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  have hmem : (α, y) ∈ regionRa ∪ regionRb ∪ regionRc ∪ regionRd := by
    rw [region_union_eq]; exact ⟨hα, hy⟩
  rcases hmem with ((hRa | hRb) | hRc) | hRd
  · exact lemmad2 hRa
  · exact lemma42 hRb
  · exact (lemma409 hRc).le
  · exact lemmaw2 hRd

/-- Vertical minimization along $\mathrm{Re}(z) = 1/2$ for all $\alpha \ge 1$:
$\mathcal{W}_{1/(2\pi)}(\alpha; \rho) \le \mathcal{W}_{1/(2\pi)}(\alpha; z)$. -/
theorem thm41 {α : ℝ} (hα : 1 ≤ α) {z : ℍ} (hz : z ∈ verticalLine) :
    W (1 / (2 * Real.pi)) α UpperHalfPlane.hexagonalPoint ≤ W (1 / (2 * Real.pi)) α z := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  let φ : ℝ → ℝ := fun y ↦ W (1 / (2 * Real.pi)) α
    (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (y : ℂ) * Complex.I))
  have hcd := contDiffOn_W_im (1 / (2 * Real.pi)) hα_pos (1 / 2)
  have hcont : ContinuousOn φ (Ici (Real.sqrt 3 / 2)) :=
    hcd.continuousOn.mono fun _ hy ↦ lt_of_lt_of_le (by positivity) hy
  have hdiff : DifferentiableOn ℝ φ (interior (Ici (Real.sqrt 3 / 2))) :=
    (hcd.differentiableOn (by simp)).mono fun _ hy ↦
      lt_of_lt_of_le (by positivity) (interior_subset hy)
  have hderiv : ∀ y ∈ interior (Ici (Real.sqrt 3 / 2)), 0 ≤ deriv φ y := fun y hy ↦ by
    rw [interior_Ici] at hy
    exact prop41 hα hy.le
  have hz_im : Real.sqrt 3 / 2 ≤ z.im := (verticalLine_def ▸ hz).2
  have hmono := (monotoneOn_of_deriv_nonneg (convex_Ici (Real.sqrt 3 / 2)) hcont hdiff hderiv)
    le_rfl hz_im hz_im
  dsimp [φ] at hmono
  rwa [ofComplex_half_add_sqrt_three_div_two_eq_hexagonalPoint,
    ← eq_ofComplex_half_add_im_of_mem_verticalLine hz] at hmono

/-- Strict vertical minimization along $\mathrm{Re}(z) = 1/2$ for $\alpha > 1$ and
$z \ne \rho$: $\mathcal{W}_{1/(2\pi)}(\alpha; \rho) < \mathcal{W}_{1/(2\pi)}(\alpha; z)$. -/
theorem thm41_strict {α : ℝ} (hα : 1 < α) {z : ℍ} (hz : z ∈ verticalLine)
    (hne : z ≠ UpperHalfPlane.hexagonalPoint) :
    W (1 / (2 * Real.pi)) α UpperHalfPlane.hexagonalPoint < W (1 / (2 * Real.pi)) α z := by
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hz_im : Real.sqrt 3 / 2 ≤ z.im := (verticalLine_def ▸ hz).2
  have hy_gt : Real.sqrt 3 / 2 < z.im := by
    refine lt_of_le_of_ne hz_im ?_
    intro heq
    apply hne
    rw [eq_ofComplex_half_add_im_of_mem_verticalLine hz, ← heq,
      ofComplex_half_add_sqrt_three_div_two_eq_hexagonalPoint]
  let φ : ℝ → ℝ := fun y ↦ W (1 / (2 * Real.pi)) α
    (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (y : ℂ) * Complex.I))
  have hcd := contDiffOn_W_im (1 / (2 * Real.pi)) hα_pos (1 / 2)
  have hcont : ContinuousOn φ (Icc (Real.sqrt 3 / 2) z.im) :=
    hcd.continuousOn.mono fun _ hy ↦ lt_of_lt_of_le (by positivity) hy.1
  have hderiv : ∀ y ∈ interior (Icc (Real.sqrt 3 / 2) z.im), 0 < deriv φ y := fun y hy ↦ by
    rw [interior_Icc] at hy
    exact prop41_strict hα hy.1
  have hstrict := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont hderiv)
    ⟨le_rfl, hy_gt.le⟩ ⟨hy_gt.le, le_rfl⟩ hy_gt
  dsimp [φ] at hstrict
  rwa [ofComplex_half_add_sqrt_three_div_two_eq_hexagonalPoint,
    ← eq_ofComplex_half_add_im_of_mem_verticalLine hz] at hstrict

end

end

end Papers.arxiv_2302_05042
