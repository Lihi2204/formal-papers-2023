module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, Mykola A. Shpot, "Two
   closed-form evaluations for the generalized hypergeometric function ${}_4F_3(\frac1{16})$",
   arXiv:2303.07664, https://arxiv.org/abs/2303.07664. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Papers.arxiv_2303_07664.ClausenEvaluations
import Papers.arxiv_2303_07664.EvenOddHypergeometric
import Papers.arxiv_2303_07664.ThreeF2Evaluations

/-!
# Closed-Form ${}_4F_3(1/16)$ Evaluations, $\pi^2$ Series, and $4^{-n}$ Decay Rate

This module formalizes Section 3 and the Clausen reformulations of Remark 2 from Arjun K. Rathie
and Mykola A. Shpot, *"Two closed-form evaluations for the generalized hypergeometric function
${}_4F_3(\frac1{16})$"* (`arXiv:2303.07664`):

1. **Main closed-form ${}_4F_3(1/16)$ evaluations (`\eqref{T1}`, `\eqref{T2}`, Remark 2)**:
   `fourF3_quarter_eq`, `fourF3_three_quarter_eq`, `fourF3_quarter_eq_clausen`, and
   `fourF3_three_quarter_eq_clausen`.
2. **Hypergeometric $\pi^2$ formula, coefficients, and series (`\eqref{MMF}`, `\eqref{MMS}`)**:
   `pi_sq_div_ten_eq_fourF3`, `fourF3CoeffOne`, `fourF3CoeffTwo`, `piSqCombCoeff`, their Gamma and
   normalized central-binomial formulas, and `hasSum_pi_sq_div_ten_mms` /
   `pi_sq_div_ten_eq_tsum_mms`.
3. **Enhanced $4^{-n}$ convergence comparison (`main.tex:278-281`)**:
   exact term ratio `mmsTerm_div_abs_rp1Term_eq`, explicit two-sided bounds
   `mmsTerm_div_abs_rp1Term_bounds`, and asymptotic rate `mmsTerm_div_abs_rp1Term_isTheta`.

## Main declarations

* `Papers.arxiv_2303_07664.fourF3_quarter_eq`,
  `Papers.arxiv_2303_07664.fourF3_three_quarter_eq`,
  `Papers.arxiv_2303_07664.fourF3_quarter_eq_clausen`,
  `Papers.arxiv_2303_07664.fourF3_three_quarter_eq_clausen`.
* `Papers.arxiv_2303_07664.pi_sq_div_ten_eq_fourF3`,
  `Papers.arxiv_2303_07664.fourF3CoeffOne`,
  `Papers.arxiv_2303_07664.fourF3CoeffOne_def`,
  `Papers.arxiv_2303_07664.fourF3CoeffTwo`,
  `Papers.arxiv_2303_07664.fourF3CoeffTwo_def`,
  `Papers.arxiv_2303_07664.piSqCombCoeff`,
  `Papers.arxiv_2303_07664.piSqCombCoeff_def`,
  `Papers.arxiv_2303_07664.fourF3CoeffOne_eq_gamma`,
  `Papers.arxiv_2303_07664.fourF3CoeffTwo_eq_gamma`,
  `Papers.arxiv_2303_07664.piSqCombCoeff_eq_gamma`,
  `Papers.arxiv_2303_07664.piSqCombCoeff_eq_centralBinomHalf`,
  `Papers.arxiv_2303_07664.hasSum_pi_sq_div_ten_mms`,
  `Papers.arxiv_2303_07664.pi_sq_div_ten_eq_tsum_mms`.
* `Papers.arxiv_2303_07664.mmsTerm`,
  `Papers.arxiv_2303_07664.mmsTerm_def`,
  `Papers.arxiv_2303_07664.mmsTerm_eq_summand`,
  `Papers.arxiv_2303_07664.mmsTerm_pos`,
  `Papers.arxiv_2303_07664.rp1Term`,
  `Papers.arxiv_2303_07664.rp1Term_def`,
  `Papers.arxiv_2303_07664.mmsTerm_div_abs_rp1Term_eq`,
  `Papers.arxiv_2303_07664.mmsTerm_div_abs_rp1Term_bounds`,
  `Papers.arxiv_2303_07664.mmsTerm_div_abs_rp1Term_isTheta`.

## Source correspondence

* `main.tex`:
  - Section 3 (`\eqref{T1}`, `\eqref{T2}`, `main.tex:205-232`): `fourF3_quarter_eq`,
    `fourF3_three_quarter_eq`.
  - Section 4 (`main.tex:297-303`): `fourF3_quarter_eq_clausen`,
    `fourF3_three_quarter_eq_clausen`.
  - Section 3 (`\eqref{MMF}`, `main.tex:236-244`): `pi_sq_div_ten_eq_fourF3`.
  - Section 3 (`main.tex:250-268`): `fourF3CoeffOne`, `fourF3CoeffTwo`, `piSqCombCoeff`,
    `fourF3CoeffOne_eq_gamma`, `fourF3CoeffTwo_eq_gamma`, `piSqCombCoeff_eq_gamma`,
    `piSqCombCoeff_eq_centralBinomHalf`.
  - Section 3 (`\eqref{MMS}`, `main.tex:272-277`): `hasSum_pi_sq_div_ten_mms`,
    `pi_sq_div_ten_eq_tsum_mms`.
  - Section 3 (`main.tex:278-281`): `mmsTerm`, `rp1Term`, `mmsTerm_div_abs_rp1Term_eq`,
    `mmsTerm_div_abs_rp1Term_bounds`, `mmsTerm_div_abs_rp1Term_isTheta`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07664

open Filter Polynomial

/-! ### 1. Closed-Form Evaluations of ${}_4F_3(1/16)$ -/

section FourF3Values

/-- Closed-form evaluation of ${}_4F_3(1/4, 1/4, 1/4, 3/4; 1/2, 5/4, 5/4 \mid 1/16)$ in terms
of $\pi^2$ and the trigamma value $\psi'(1/3)$. -/
theorem fourF3_quarter_eq :
    Hypergeometric.generalized ![1 / 4, 1 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 5 / 4]
        (1 / 16 : ℝ) =
      (1 / 2 : ℝ) *
        (Real.pi ^ 2 * (1 / 10 - 1 / (3 * Real.sqrt 3)) +
          (1 / (2 * Real.sqrt 3)) * Real.polygamma 1 (1 / 3)) := by
  have h := threeF2_half_add_neg_eq_fourF3 (1 / 4 : ℝ) (by norm_num)
  rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num, threeF2_half_one_fourth_eq,
    threeF2_half_neg_one_fourth_eq] at h
  calc Hypergeometric.generalized ![1 / 4, 1 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 5 / 4]
        (1 / 16 : ℝ)
      = (1 / 2 : ℝ) * (2 * Hypergeometric.generalized ![1 / 4, 1 / 4, 1 / 4, 3 / 4]
          ![1 / 2, 5 / 4, 5 / 4] (1 / 16 : ℝ)) := by ring
    _ = (1 / 2 : ℝ) * (((1 / (2 * Real.sqrt 3)) * Real.polygamma 1 (1 / 3) -
          Real.pi ^ 2 / (3 * Real.sqrt 3)) + Real.pi ^ 2 / 10) := by rw [← h]
    _ = _ := by ring

/-- Closed-form evaluation of ${}_4F_3(3/4, 3/4, 3/4, 5/4; 3/2, 7/4, 7/4 \mid 1/16)$ in terms
of $\pi^2$ and the trigamma value $\psi'(1/3)$. -/
theorem fourF3_three_quarter_eq :
    Hypergeometric.generalized ![3 / 4, 3 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 7 / 4]
        (1 / 16 : ℝ) =
      36 *
        ((1 / (2 * Real.sqrt 3)) * Real.polygamma 1 (1 / 3) -
          Real.pi ^ 2 * (1 / 10 + 1 / (3 * Real.sqrt 3))) := by
  have h := threeF2_half_sub_neg_eq_fourF3 (1 / 4 : ℝ) (by norm_num)
  rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num, threeF2_half_one_fourth_eq,
    threeF2_half_neg_one_fourth_eq] at h
  calc Hypergeometric.generalized ![3 / 4, 3 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 7 / 4]
        (1 / 16 : ℝ)
      = 36 * ((1 / 4 : ℝ) / 9 * Hypergeometric.generalized ![3 / 4, 3 / 4, 3 / 4, 5 / 4]
          ![3 / 2, 7 / 4, 7 / 4] (1 / 16 : ℝ)) := by ring
    _ = 36 * (((1 / (2 * Real.sqrt 3)) * Real.polygamma 1 (1 / 3) -
          Real.pi ^ 2 / (3 * Real.sqrt 3)) - Real.pi ^ 2 / 10) := by rw [← h]
    _ = _ := by ring

/-- Clausen-function form of ${}_4F_3(1/4, 1/4, 1/4, 3/4; 1/2, 5/4, 5/4 \mid 1/16)$. -/
theorem fourF3_quarter_eq_clausen :
    Hypergeometric.generalized ![1 / 4, 1 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 5 / 4]
        (1 / 16 : ℝ) =
      (1 / 2 : ℝ) * (Real.multipleClausen [2] (Real.pi / 3) + Real.pi ^ 2 / 10) := by
  have h := threeF2_half_add_neg_eq_fourF3 (1 / 4 : ℝ) (by norm_num)
  rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num, threeF2_half_one_fourth_eq_clausen,
    threeF2_half_neg_one_fourth_eq] at h
  linarith

/-- Clausen-function form of ${}_4F_3(3/4, 3/4, 3/4, 5/4; 3/2, 7/4, 7/4 \mid 1/16)$. -/
theorem fourF3_three_quarter_eq_clausen :
    Hypergeometric.generalized ![3 / 4, 3 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 7 / 4]
        (1 / 16 : ℝ) =
      36 * (Real.multipleClausen [2] (Real.pi / 3) - Real.pi ^ 2 / 10) := by
  have h := threeF2_half_sub_neg_eq_fourF3 (1 / 4 : ℝ) (by norm_num)
  rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num, threeF2_half_one_fourth_eq_clausen,
    threeF2_half_neg_one_fourth_eq] at h
  linarith

end FourF3Values

/-! ### 2. Hypergeometric $\pi^2$ Combination, Coefficients, and Rapidly Convergent Series -/

section PiSqSeries

/-- Representation of $\pi^2 / 10$ as a linear combination of the two ${}_4F_3(1/16)$ values,
canceling $\psi'(1/3)$. -/
theorem pi_sq_div_ten_eq_fourF3 :
    Real.pi ^ 2 / 10 =
      Hypergeometric.generalized ![1 / 4, 1 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 5 / 4]
          (1 / 16 : ℝ) -
        (1 / 72 : ℝ) *
          Hypergeometric.generalized ![3 / 4, 3 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 7 / 4]
            (1 / 16 : ℝ) := by
  linarith [fourF3_quarter_eq_clausen, fourF3_three_quarter_eq_clausen]

/-- Unit-argument hypergeometric coefficient $c_1(n)$ for
${}_4F_3(1/4, 1/4, 1/4, 3/4; 1/2, 5/4, 5/4 \mid z)$. -/
@[expose] def fourF3CoeffOne (n : ℕ) : ℝ :=
  Hypergeometric.generalizedCoeff ![1 / 4, 1 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 5 / 4] 1 n

/-- Definitional expansion of `fourF3CoeffOne`. -/
theorem fourF3CoeffOne_def (n : ℕ) :
    fourF3CoeffOne n =
      Hypergeometric.generalizedCoeff ![1 / 4, 1 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 5 / 4] 1 n :=
  rfl

/-- Unit-argument hypergeometric coefficient $c_2(n)$ for
${}_4F_3(3/4, 3/4, 3/4, 5/4; 3/2, 7/4, 7/4 \mid z)$. -/
@[expose] def fourF3CoeffTwo (n : ℕ) : ℝ :=
  Hypergeometric.generalizedCoeff ![3 / 4, 3 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 7 / 4] 1 n

/-- Definitional expansion of `fourF3CoeffTwo`. -/
theorem fourF3CoeffTwo_def (n : ℕ) :
    fourF3CoeffTwo n =
      Hypergeometric.generalizedCoeff ![3 / 4, 3 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 7 / 4] 1 n :=
  rfl

/-- Combined unit-argument coefficient $c(n) = c_1(n) - \frac{1}{72} c_2(n)$ in the $\pi^2 / 10$
series. -/
@[expose] def piSqCombCoeff (n : ℕ) : ℝ := fourF3CoeffOne n - (1 / 72 : ℝ) * fourF3CoeffTwo n

/-- Definitional expansion of `piSqCombCoeff`. -/
theorem piSqCombCoeff_def (n : ℕ) :
    piSqCombCoeff n = fourF3CoeffOne n - (1 / 72 : ℝ) * fourF3CoeffTwo n :=
  rfl

private lemma ascPochhammer_eval_pos_ne_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (by positivity)

private lemma ascPochhammer_div_add_one {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (a + 1) = a / (a + (n : ℝ)) := by
  have hstep : (ascPochhammer ℝ n).eval a * (a + (n : ℝ)) =
      a * (ascPochhammer ℝ n).eval (a + 1) := by
    calc (ascPochhammer ℝ n).eval a * (a + (n : ℝ))
        = (ascPochhammer ℝ (n + 1)).eval a := (ascPochhammer_succ_eval n a).symm
      _ = a * (ascPochhammer ℝ n).eval (a + 1) := by
          rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  have h1 : (ascPochhammer ℝ n).eval (a + 1) ≠ 0 :=
    ascPochhammer_eval_pos_ne_zero (by linarith) n
  have h2 : a + (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2, hstep]

private lemma ascPochhammer_one_fourth_div_five_fourth (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 4 : ℝ) / (ascPochhammer ℝ n).eval (5 / 4 : ℝ) =
      1 / (4 * (n : ℝ) + 1) := by
  have h := ascPochhammer_div_add_one (by norm_num : (0 : ℝ) < 1 / 4) n
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h
  rw [h]
  have hn : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hn' : (1 / 4 : ℝ) + (n : ℝ) ≠ 0 := by positivity
  field_simp [hn, hn']
  ring

private lemma ascPochhammer_three_fourth_div_seven_fourth (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 4 : ℝ) / (ascPochhammer ℝ n).eval (7 / 4 : ℝ) =
      3 / (4 * (n : ℝ) + 3) := by
  have h := ascPochhammer_div_add_one (by norm_num : (0 : ℝ) < 3 / 4) n
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at h
  rw [h]
  have hn : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hn' : (3 / 4 : ℝ) + (n : ℝ) ≠ 0 := by positivity
  field_simp [hn, hn']
  ring

private lemma real_pos_add_nat_ne_zero' {a : ℝ} (ha : 0 < a) (m : ℕ) : a + (m : ℝ) ≠ 0 := by
  positivity

/-- Gamma-function representation of $c_1(n)$. -/
theorem fourF3CoeffOne_eq_gamma (n : ℕ) :
    fourF3CoeffOne n =
      (2 : ℝ) ^ (-(2 * n : ℤ)) * Real.Gamma (2 * n + 1 / 2) /
        ((4 * (n : ℝ) + 1) ^ 2 * Real.Gamma (n + 1 / 2) * (n.factorial : ℝ)) := by
  rw [fourF3CoeffOne_def, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  have h54 : (ascPochhammer ℝ n).eval (5 / 4 : ℝ) ≠ 0 :=
    ascPochhammer_eval_pos_ne_zero (by norm_num) n
  have h12 : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 :=
    ascPochhammer_eval_pos_ne_zero (by norm_num) n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hsplit :
      (ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (1 / 4 : ℝ) *
          (ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (3 / 4 : ℝ) /
        ((n.factorial : ℝ) * ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ n).eval (5 / 4 : ℝ) * (ascPochhammer ℝ n).eval (5 / 4 : ℝ))) =
      ((ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (3 / 4 : ℝ) /
          ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ))) *
        ((ascPochhammer ℝ n).eval (1 / 4 : ℝ) / (ascPochhammer ℝ n).eval (5 / 4 : ℝ)) ^ 2 := by
    field_simp [h54, h12, hfac]
  have hdup := ascPochhammer_two_mul (1 / 2 : ℝ) n
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
    at hdup
  have hg2 := real_ascPochhammer_eq_gamma_div (1 / 2 : ℝ) (2 * n)
    (real_pos_add_nat_ne_zero' (by norm_num))
  have hg1 := real_ascPochhammer_eq_gamma_div (1 / 2 : ℝ) n
    (real_pos_add_nat_ne_zero' (by norm_num))
  rw [show (1 / 2 : ℝ) + ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) + 1 / 2 by push_cast; ring] at hg2
  rw [show (1 / 2 : ℝ) + (n : ℝ) = (n : ℝ) + 1 / 2 by ring] at hg1
  have hprod : (ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (3 / 4 : ℝ) =
      (2 : ℝ) ^ (-(2 * n : ℤ)) * (Real.Gamma (2 * n + 1 / 2) / Real.Gamma (1 / 2)) := by
    rw [← hg2, hdup, show (-(2 * n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; rfl,
      zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    field_simp [hpow]
  rw [hsplit, hprod, hg1, ascPochhammer_one_fourth_div_five_fourth]
  have hghalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hgn : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4n1 : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hghalf, hgn, h4n1, hfac]

/-- Gamma-function representation of $c_2(n)$. -/
theorem fourF3CoeffTwo_eq_gamma (n : ℕ) :
    fourF3CoeffTwo n =
      9 * (2 : ℝ) ^ (-(2 * n : ℤ)) * Real.Gamma (2 * n + 3 / 2) /
        ((4 * (n : ℝ) + 3) ^ 2 * Real.Gamma (n + 3 / 2) * (n.factorial : ℝ)) := by
  rw [fourF3CoeffTwo_def, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  have h74 : (ascPochhammer ℝ n).eval (7 / 4 : ℝ) ≠ 0 :=
    ascPochhammer_eval_pos_ne_zero (by norm_num) n
  have h32 : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) ≠ 0 :=
    ascPochhammer_eval_pos_ne_zero (by norm_num) n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hsplit :
      (ascPochhammer ℝ n).eval (3 / 4 : ℝ) * (ascPochhammer ℝ n).eval (3 / 4 : ℝ) *
          (ascPochhammer ℝ n).eval (3 / 4 : ℝ) * (ascPochhammer ℝ n).eval (5 / 4 : ℝ) /
        ((n.factorial : ℝ) * ((ascPochhammer ℝ n).eval (3 / 2 : ℝ) *
          (ascPochhammer ℝ n).eval (7 / 4 : ℝ) * (ascPochhammer ℝ n).eval (7 / 4 : ℝ))) =
      ((ascPochhammer ℝ n).eval (3 / 4 : ℝ) * (ascPochhammer ℝ n).eval (5 / 4 : ℝ) /
          ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ))) *
        ((ascPochhammer ℝ n).eval (3 / 4 : ℝ) / (ascPochhammer ℝ n).eval (7 / 4 : ℝ)) ^ 2 := by
    field_simp [h74, h32, hfac]
  have hdup := ascPochhammer_two_mul (3 / 2 : ℝ) n
  rw [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num, show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num]
    at hdup
  have hg2 := real_ascPochhammer_eq_gamma_div (3 / 2 : ℝ) (2 * n)
    (real_pos_add_nat_ne_zero' (by norm_num))
  have hg1 := real_ascPochhammer_eq_gamma_div (3 / 2 : ℝ) n
    (real_pos_add_nat_ne_zero' (by norm_num))
  rw [show (3 / 2 : ℝ) + ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) + 3 / 2 by push_cast; ring] at hg2
  rw [show (3 / 2 : ℝ) + (n : ℝ) = (n : ℝ) + 3 / 2 by ring] at hg1
  have hprod : (ascPochhammer ℝ n).eval (3 / 4 : ℝ) * (ascPochhammer ℝ n).eval (5 / 4 : ℝ) =
      (2 : ℝ) ^ (-(2 * n : ℤ)) * (Real.Gamma (2 * n + 3 / 2) / Real.Gamma (3 / 2)) := by
    rw [← hg2, hdup, show (-(2 * n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; rfl,
      zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    field_simp [hpow]
  rw [hsplit, hprod, hg1, ascPochhammer_three_fourth_div_seven_fourth]
  have hg32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hgn : Real.Gamma ((n : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4n3 : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hg32, hgn, h4n3, hfac]
  ring

/-- Simplified Gamma-function representation of $c(n) = c_1(n) - \frac{1}{72} c_2(n)$. -/
theorem piSqCombCoeff_eq_gamma (n : ℕ) :
    piSqCombCoeff n =
      (2 : ℝ) ^ (-(2 * n : ℤ)) *
          (4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) *
          Real.Gamma (2 * n + 1 / 2) /
        (16 * (n.factorial : ℝ) * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 *
          Real.Gamma (n + 3 / 2)) := by
  rw [piSqCombCoeff_def, fourF3CoeffOne_eq_gamma, fourF3CoeffTwo_eq_gamma]
  have hg1 : Real.Gamma ((n : ℝ) + 3 / 2) = ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    rw [show (n : ℝ) + 3 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hg2 : Real.Gamma (2 * (n : ℝ) + 3 / 2) =
      (2 * (n : ℝ) + 1 / 2) * Real.Gamma (2 * (n : ℝ) + 1 / 2) := by
    rw [show 2 * (n : ℝ) + 3 / 2 = (2 * (n : ℝ) + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  rw [hg1, hg2]
  have hgn : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hn12 : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  have h4n1 : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4n3 : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hgn, hn12, h4n1, h4n3, hfac]
  ring

/-- Normalized central-binomial representation of $c(n)$ in terms of
`Real.centralBinomHalf (2 * n)`. -/
theorem piSqCombCoeff_eq_centralBinomHalf (n : ℕ) :
    piSqCombCoeff n =
      (4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) /
        (8 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1)) *
        Real.centralBinomHalf (2 * n) := by
  rw [piSqCombCoeff_eq_gamma]
  have hg_shift : Real.Gamma ((n : ℝ) + 3 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    rw [show (n : ℝ) + 3 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hg2 := real_ascPochhammer_eq_gamma_div (1 / 2 : ℝ) (2 * n)
    (real_pos_add_nat_ne_zero' (by norm_num))
  have hg1 := real_ascPochhammer_eq_gamma_div (1 / 2 : ℝ) n
    (real_pos_add_nat_ne_zero' (by norm_num))
  rw [show (1 / 2 : ℝ) + ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) + 1 / 2 by push_cast; ring] at hg2
  rw [show (1 / 2 : ℝ) + (n : ℝ) = (n : ℝ) + 1 / 2 by ring] at hg1
  have hghalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hgamma2 : Real.Gamma (2 * (n : ℝ) + 1 / 2) =
      Real.Gamma (1 / 2 : ℝ) * (ascPochhammer ℝ (2 * n)).eval (1 / 2 : ℝ) := by
    rw [hg2, mul_div_cancel₀ _ hghalf]
  have hgamma1 : Real.Gamma ((n : ℝ) + 1 / 2) =
      Real.Gamma (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
    rw [hg1, mul_div_cancel₀ _ hghalf]
  have hfac2 : ((2 * n).factorial : ℝ) =
      (2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) :=
    factorial_two_mul_eq_ascPochhammer n
  have hcb : Real.centralBinomHalf (2 * n) =
      (ascPochhammer ℝ (2 * n)).eval (1 / 2 : ℝ) / ((2 * n).factorial : ℝ) :=
    Real.centralBinomHalf_eq_ascPochhammer_div_factorial (2 * n)
  rw [hg_shift, hgamma2, hgamma1, hcb, hfac2,
    show (-(2 * n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
  have h12 : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 :=
    ascPochhammer_eval_pos_ne_zero (by norm_num) n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpow : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have h4n1 : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4n3 : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hn12 : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  field_simp [hghalf, h12, hfac, hpow, h4n1, h4n3, h2n1, hn12]
  ring

private lemma nonResonantLower_ofReal_of_pos {q : ℕ} {b : Fin q → ℝ} (hb : ∀ j, 0 < b j) :
    Hypergeometric.NonResonantLower (Complex.ofReal ∘ b) := by
  intro j m h0
  have hre := congrArg Complex.re h0
  simp only [Function.comp_apply, Complex.add_re, Complex.ofReal_re, Complex.natCast_re,
    Complex.zero_re] at hre
  linarith [hb j, Nat.cast_nonneg (α := ℝ) m]

private lemma piSqCombCoeff_mul_pow_eq (n : ℕ) :
    piSqCombCoeff n * (1 / 16 : ℝ) ^ n =
      (1 / 16 : ℝ) *
        ((4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) /
          ((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (n.factorial : ℝ))) *
        (Real.Gamma (2 * n + 1 / 2) / Real.Gamma (n + 3 / 2)) * (1 / 64 : ℝ) ^ n := by
  rw [piSqCombCoeff_eq_gamma,
    show (-(2 * n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
  have hpow_eq : ((2 : ℝ) ^ (2 * n))⁻¹ * (1 / 16 : ℝ) ^ n = (1 / 64 : ℝ) ^ n := by
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← inv_pow, ← mul_pow]
    norm_num
  have hpow : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have h4n1 : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4n3 : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hgn : Real.Gamma ((n : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  calc
    ((2 : ℝ) ^ (2 * n))⁻¹ *
        (4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) *
        Real.Gamma (2 * (n : ℝ) + 1 / 2) /
      (16 * (n.factorial : ℝ) * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 *
        Real.Gamma ((n : ℝ) + 3 / 2)) * (1 / 16 : ℝ) ^ n
      = (1 / 16 : ℝ) *
          ((4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) /
            ((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (n.factorial : ℝ))) *
          (Real.Gamma (2 * (n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 3 / 2)) *
          (((2 : ℝ) ^ (2 * n))⁻¹ * (1 / 16 : ℝ) ^ n) := by
        field_simp [hpow, h4n1, h4n3, hfac, hgn]
    _ = _ := by rw [hpow_eq]

private lemma hasSum_piSqCombCoeff_mul_pow :
    HasSum (fun n : ℕ ↦ piSqCombCoeff n * (1 / 16 : ℝ) ^ n) (Real.pi ^ 2 / 10) := by
  have hb1 : Hypergeometric.NonResonantLower
      (Complex.ofReal ∘ (![1 / 2, 5 / 4, 5 / 4] : Fin 3 → ℝ)) :=
    nonResonantLower_ofReal_of_pos fun j ↦ by fin_cases j <;> norm_num
  have hb2 : Hypergeometric.NonResonantLower
      (Complex.ofReal ∘ (![3 / 2, 7 / 4, 7 / 4] : Fin 3 → ℝ)) :=
    nonResonantLower_ofReal_of_pos fun j ↦ by fin_cases j <;> norm_num
  have h1 := hasSum_generalized_real_of_abs_lt_one (by decide : 4 ≤ 3 + 1)
    ![1 / 4, 1 / 4, 1 / 4, 3 / 4] hb1 (z := (1 / 16 : ℝ)) (by norm_num)
  have h2 := (hasSum_generalized_real_of_abs_lt_one (by decide : 4 ≤ 3 + 1)
    ![3 / 4, 3 / 4, 3 / 4, 5 / 4] hb2 (z := (1 / 16 : ℝ)) (by norm_num)).mul_left (1 / 72 : ℝ)
  have hsub := h1.sub h2
  rw [← pi_sq_div_ten_eq_fourF3] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  rw [piSqCombCoeff_def, fourF3CoeffOne_def, fourF3CoeffTwo_def]
  ring

/-- `HasSum` form of the rapidly convergent $64^{-n}$ series representation for $\pi^2 / 10$. -/
theorem hasSum_pi_sq_div_ten_mms :
    HasSum
      (fun n : ℕ ↦
        (1 / 16 : ℝ) *
          ((4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) /
            ((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (n.factorial : ℝ))) *
          (Real.Gamma (2 * n + 1 / 2) / Real.Gamma (n + 3 / 2)) * (1 / 64 : ℝ) ^ n)
      (Real.pi ^ 2 / 10) :=
  hasSum_piSqCombCoeff_mul_pow.congr_fun fun n ↦ (piSqCombCoeff_mul_pow_eq n).symm

/-- Infinite-sum `tsum` form of the rapidly convergent $64^{-n}$ series representation for
$\pi^2 / 10$. -/
theorem pi_sq_div_ten_eq_tsum_mms :
    Real.pi ^ 2 / 10 =
      ∑' n : ℕ,
        (1 / 16 : ℝ) *
          ((4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) /
            ((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (n.factorial : ℝ))) *
          (Real.Gamma (2 * n + 1 / 2) / Real.Gamma (n + 3 / 2)) * (1 / 64 : ℝ) ^ n :=
  hasSum_pi_sq_div_ten_mms.tsum_eq.symm

end PiSqSeries

/-! ### 3. Enhanced $4^{-n}$ Convergence Comparison -/

section ConvergenceRate

/-- The $n$-th summand $c(n) \cdot 16^{-n}$ of the accelerated $\pi^2 / 10$ series. -/
@[expose] def mmsTerm (n : ℕ) : ℝ := piSqCombCoeff n * (1 / 16 : ℝ) ^ n

/-- Definitional expansion of `mmsTerm`. -/
theorem mmsTerm_def (n : ℕ) : mmsTerm n = piSqCombCoeff n * (1 / 16 : ℝ) ^ n := rfl

/-- Equality of `mmsTerm n` with the explicit Gamma-ratio summand. -/
theorem mmsTerm_eq_summand (n : ℕ) :
    mmsTerm n =
      (1 / 16 : ℝ) *
        ((4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) /
          ((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (n.factorial : ℝ))) *
        (Real.Gamma (2 * n + 1 / 2) / Real.Gamma (n + 3 / 2)) * (1 / 64 : ℝ) ^ n := by
  rw [mmsTerm_def, piSqCombCoeff_mul_pow_eq]

private lemma mmsTerm_eq_centralBinomHalf (n : ℕ) :
    mmsTerm n =
      (4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) /
        (8 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1)) *
        Real.centralBinomHalf (2 * n) * (1 / 16 : ℝ) ^ n := by
  rw [mmsTerm_def, piSqCombCoeff_eq_centralBinomHalf]

/-- Strict positivity of every summand `mmsTerm n`. -/
theorem mmsTerm_pos (n : ℕ) : 0 < mmsTerm n := by
  rw [mmsTerm_eq_centralBinomHalf]
  have hc := Real.centralBinomHalf_pos (2 * n)
  positivity

/-- The $n$-th summand of ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid -1/4)$. -/
@[expose] def rp1Term (n : ℕ) : ℝ :=
  Hypergeometric.generalizedCoeff ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (-(1 / 4 : ℝ)) n

/-- Definitional expansion of `rp1Term`. -/
theorem rp1Term_def (n : ℕ) :
    rp1Term n =
      Hypergeometric.generalizedCoeff ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (-(1 / 4 : ℝ)) n :=
  rfl

private lemma abs_rp1Term_eq (n : ℕ) :
    |rp1Term n| = Real.centralBinomHalf n / (2 * (n : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ n := by
  rw [rp1Term_def, generalizedCoeff_threeF2_half, abs_mul, abs_div, Real.abs_centralBinomHalf,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 2), abs_pow, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

/-- Exact term-size ratio `mmsTerm n / |rp1Term n|` separating the rational polynomial prefactor,
the normalized central-binomial ratio $c_{2n} / c_n$, and the geometric gain $4^{-n}$. -/
theorem mmsTerm_div_abs_rp1Term_eq (n : ℕ) :
    mmsTerm n / |rp1Term n| =
      ((4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) * (2 * (n : ℝ) + 1) /
        (8 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2)) *
        (Real.centralBinomHalf (2 * n) / Real.centralBinomHalf n) * (1 / 4 : ℝ) ^ n := by
  rw [mmsTerm_eq_centralBinomHalf, abs_rp1Term_eq]
  have h16 : (1 / 16 : ℝ) ^ n = (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  have hc : Real.centralBinomHalf n ≠ 0 := (Real.centralBinomHalf_pos n).ne'
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4n1 : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4n3 : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hp4 : (1 / 4 : ℝ) ^ n ≠ 0 := by positivity
  rw [h16]
  field_simp [hc, h2n1, h4n1, h4n3, hp4]

private lemma polyRatio_bounds (n : ℕ) :
    (3 / 16 : ℝ) ≤
        (4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) * (2 * (n : ℝ) + 1) /
          (8 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2) ∧
      (4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) * (2 * (n : ℝ) + 1) /
          (8 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2) ≤
        1 := by
  let num : ℝ :=
    (4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) * (2 * (n : ℝ) + 1)
  let den : ℝ := 8 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2
  have hden : 0 < den := by dsimp [den]; positivity
  have hdiff_upper : den - num =
      1664 * (n : ℝ) ^ 4 + 2976 * (n : ℝ) ^ 3 + 1704 * (n : ℝ) ^ 2 + 302 * (n : ℝ) + 1 := by
    dsimp [num, den]
    ring
  have hupper_poly : num ≤ den := by
    have hnn : 0 ≤ den - num := by rw [hdiff_upper]; positivity
    linarith
  have hdiff_lower : 16 * num - 3 * den =
      5632 * (n : ℝ) ^ 3 + 9344 * (n : ℝ) ^ 2 + 5152 * (n : ℝ) + 920 := by
    dsimp [num, den]
    ring
  have hlower_poly : (3 / 16 : ℝ) * den ≤ num := by
    have hnn : 0 ≤ 16 * num - 3 * den := by rw [hdiff_lower]; positivity
    linarith
  exact ⟨(le_div_iff₀ hden).mpr hlower_poly, (div_le_one hden).mpr hupper_poly⟩

private lemma centralBinomHalf_two_mul_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ Real.centralBinomHalf (2 * n) / Real.centralBinomHalf n ∧
      Real.centralBinomHalf (2 * n) / Real.centralBinomHalf n ≤ 1 := by
  have hc_pos : 0 < Real.centralBinomHalf n := Real.centralBinomHalf_pos n
  have hanti : Real.centralBinomHalf (2 * n) ≤ Real.centralBinomHalf n :=
    Real.strictAnti_centralBinomHalf.antitone (by omega)
  have hlow := Real.inv_two_mul_sqrt_le_centralBinomHalf (show 1 ≤ 2 * n by omega)
  have hup := Real.centralBinomHalf_le_inv_sqrt n
  have hhalf_le : (1 / 2 : ℝ) * Real.centralBinomHalf n ≤ Real.centralBinomHalf (2 * n) := by
    calc
      (1 / 2 : ℝ) * Real.centralBinomHalf n
          ≤ (1 / 2 : ℝ) * (1 / Real.sqrt (2 * (n : ℝ) + 1)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (1 / Real.sqrt ((2 * n : ℕ) : ℝ)) := by
          gcongr
          push_cast
          linarith
      _ = 1 / (2 * Real.sqrt ((2 * n : ℕ) : ℝ)) := by ring
      _ ≤ Real.centralBinomHalf (2 * n) := hlow
  exact ⟨(le_div_iff₀ hc_pos).mpr hhalf_le, (div_le_one hc_pos).mpr hanti⟩

/-- Two-sided $4^{-n}$ comparison bounds between the accelerated series terms `mmsTerm n` and
the ${}_3F_2(-1/4)$ terms `|rp1Term n|` for all `n ≥ 1`. -/
theorem mmsTerm_div_abs_rp1Term_bounds {n : ℕ} (hn : 1 ≤ n) :
    (3 / 32 : ℝ) * (1 / 4 : ℝ) ^ n ≤ mmsTerm n / |rp1Term n| ∧
      mmsTerm n / |rp1Term n| ≤ (1 / 4 : ℝ) ^ n := by
  rw [mmsTerm_div_abs_rp1Term_eq]
  obtain ⟨hr_low, hr_up⟩ := polyRatio_bounds n
  obtain ⟨hc_low, hc_up⟩ := centralBinomHalf_two_mul_div_bounds hn
  have hrc_low : (3 / 32 : ℝ) ≤
      ((4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) * (2 * (n : ℝ) + 1) /
        (8 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2)) *
        (Real.centralBinomHalf (2 * n) / Real.centralBinomHalf n) := by
    nlinarith
  have hrc_up :
      ((4 * (n : ℝ) * (4 * (n : ℝ) * (12 * (n : ℝ) + 29) + 81) + 71) * (2 * (n : ℝ) + 1) /
        (8 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2)) *
        (Real.centralBinomHalf (2 * n) / Real.centralBinomHalf n) ≤
      1 := by
    nlinarith
  have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  refine ⟨mul_le_mul_of_nonneg_right hrc_low hp, ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hrc_up hp

/-- Exact $\Theta(4^{-n})$ convergence speedup of the accelerated series terms `mmsTerm n` over
the ${}_3F_2(-1/4)$ terms `rp1Term n`. -/
theorem mmsTerm_div_abs_rp1Term_isTheta :
    (fun n : ℕ ↦ mmsTerm n / |rp1Term n|) =Θ[Filter.atTop] fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnn : 0 ≤ mmsTerm n / |rp1Term n| := div_nonneg (mmsTerm_pos n).le (abs_nonneg _)
    have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hp, one_mul]
    exact (mmsTerm_div_abs_rp1Term_bounds hn).2
  · refine Asymptotics.IsBigO.of_bound (32 / 3 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnn : 0 ≤ mmsTerm n / |rp1Term n| := div_nonneg (mmsTerm_pos n).le (abs_nonneg _)
    have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hp]
    linarith [(mmsTerm_div_abs_rp1Term_bounds hn).1]

end ConvergenceRate

end Papers.arxiv_2303_07664

end
