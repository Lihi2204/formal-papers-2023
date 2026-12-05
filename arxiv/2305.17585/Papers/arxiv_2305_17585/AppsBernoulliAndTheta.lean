module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_17585.GeneralMultisection

/-!
# Section 8.7: A Recurring Family of Bernoulli and Jacobi Theta Identities

Formalization of Section 8.7 (`\subsection{A recurring family}`) of C. Vignat and M. Milgram,
*A curious multisection identity by index factorization* (`arXiv:2305.17585`), under standard Lean
axioms.

## Main declarations and source correspondence

- Exponential Bernoulli identity `\eqref{Eq3p3d}`:
  - `summable_bernoulli_exp_lhs`, `summable_bernoulli_exp_rhs`,
    `hasSum_bernoulli_exp_eq`, `tsum_bernoulli_exp_eq`.
- Summation-by-parts interpretation:
  - `bernoulli_finiteDiff`, `exp_inv_one_sub_finiteDiff`,
    `tsum_bernoulli_exp_summation_by_parts`.
- Jacobi theta function `\vartheta_2(0, e^{-\pi x})` (`NIST 20.2.2`) and inner series
  evaluations `\eqref{S1}` and `\eqref{Math2}`:
  - `jacobiThetaTwo`, `jacobiThetaTwo_def`, `hasSum_jacobiThetaTwo`,
    `jacobiThetaTwo_eq_jacobiTheta₃_sub`.
  - `hasSum_exp_neg_four_sq_two_pow` (`\eqref{S1}`),
    `hasSum_exp_neg_odd_sq_four_pow` (`\eqref{Math2}`).
- Recurring Jacobi theta series `\eqref{Eq8A}`, `\eqref{Eq8B1}`, and `\eqref{Eq8D1}`:
  - `summable_bernoulli_jacobiThetaTwo_lhs`, `summable_bernoulli_jacobiThetaTwo_rhs`,
    `tsum_bernoulli_jacobiThetaTwo_eq`, `tsum_bernoulli_jacobiThetaTwo_eq_one` (`\eqref{Eq8A}`).
  - `hasSum_jacobiTheta_reciprocal` (`\eqref{Eq8B1}`).
  - `hasSum_jacobiTheta_quadratic` (`\eqref{Eq8D1}`).

## Formalization Notes

None in Section 8.7.
-/

public section

namespace Papers.arxiv_2305_17585

open Filter Finset
open scoped Real Topology

/-! ### Private summability and Bernoulli-polynomial helpers -/

private lemma bernoulli_odd_eval_zero {p : ℕ} (hp : 1 ≤ p) :
    (Polynomial.bernoulli (2 * p + 1)).eval (0 : ℚ) = 0 := by
  rw [Polynomial.bernoulli_eval_zero]
  exact bernoulli_eq_zero_of_odd ⟨p, rfl⟩ (by omega)

private lemma abs_bernoulli_odd_eval_div_le (p j : ℕ) :
    |(((Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℝ)| ≤
      |((_root_.bernoulli (2 * p + 1) / (2 * p + 1 : ℚ) : ℚ) : ℝ)| + (j : ℝ) ^ (2 * p + 1) := by
  have hne : ((2 * p : ℕ) + 1 : ℚ) ≠ 0 := by positivity
  have heval : (Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ) =
      _root_.bernoulli (2 * p + 1) / (2 * p + 1 : ℚ) +
        ∑ k ∈ Finset.range j, (k : ℚ) ^ (2 * p) := by
    have h := Polynomial.bernoulli_succ_eval j (2 * p)
    rw [Nat.succ_eq_add_one] at h
    rw [h, add_div]
    congr 1
    push_cast at hne ⊢
    exact mul_div_cancel_left₀ _ hne
  rw [heval]
  push_cast
  refine (abs_add_le _ _).trans ?_
  gcongr
  rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
  calc ∑ k ∈ Finset.range j, (k : ℝ) ^ (2 * p)
      ≤ ∑ _k ∈ Finset.range j, (j : ℝ) ^ (2 * p) :=
        Finset.sum_le_sum fun k hk ↦ by
          gcongr
          exact_mod_cast (Finset.mem_range.mp hk).le
    _ = (j : ℝ) ^ (2 * p + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']

private lemma summable_pow_mul_exp_neg_prod (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun q : ℕ × ℕ ↦
      (q.1 : ℝ) ^ k * Real.exp (-c * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ))) := by
  have hr_lt : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_norm : ‖Real.exp (-(c / 2))‖ < 1 := by
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Summable (fun j : ℕ ↦ (j : ℝ) ^ k * (Real.exp (-(c / 2))) ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr_norm
  have h2 : Summable (fun n : ℕ ↦ Real.exp (-(c / 2)) * (Real.exp (-(c / 2))) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have hprod := h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hprod
  have hjle : (q.1 : ℝ) ≤ (2 : ℝ) ^ q.1 := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ q.1 := one_le_pow₀ (by norm_num)
  have hnge : (1 : ℝ) ≤ (q.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q.2]
  have hlin : (q.1 : ℝ) + ((q.2 : ℝ) + 1) ≤ 2 * (((q.2 : ℝ) + 1) * (2 : ℝ) ^ q.1) := by
    nlinarith
  have hexp_le : -c * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ≤
      -(c / 2) * ((q.1 : ℝ) + ((q.2 : ℝ) + 1)) := by
    push_cast
    nlinarith
  calc (q.1 : ℝ) ^ k * Real.exp (-c * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ))
      ≤ (q.1 : ℝ) ^ k * Real.exp (-(c / 2) * ((q.1 : ℝ) + ((q.2 : ℝ) + 1))) := by
        gcongr
    _ = ((q.1 : ℝ) ^ k * (Real.exp (-(c / 2))) ^ q.1) *
          (Real.exp (-(c / 2)) * (Real.exp (-(c / 2))) ^ q.2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma re_mul_ofReal (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma exp_two_pow_ne_one {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    Complex.exp (z * (2 : ℂ) ^ j) ≠ 1 := by
  intro h
  have hnorm : ‖Complex.exp (z * (2 : ℂ) ^ j)‖ = 1 := by rw [h, norm_one]
  rw [Complex.norm_exp] at hnorm
  have hre : (z * (2 : ℂ) ^ j).re = z.re * (2 : ℝ) ^ j := by
    rw [show (2 : ℂ) ^ j = (((2 : ℝ) ^ j : ℝ) : ℂ) by norm_cast, re_mul_ofReal]
  rw [hre] at hnorm
  have hgt : 1 < Real.exp (z.re * (2 : ℝ) ^ j) :=
    Real.one_lt_exp_iff.mpr (mul_pos hz (by positivity))
  linarith

private lemma hasSum_exp_neg_odd_two_pow {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    HasSum (fun n : ℕ ↦ Complex.exp (-z * (((2 * n + 1) * 2 ^ j : ℕ) : ℂ)))
      (Complex.exp (z * (2 : ℂ) ^ j) / (Complex.exp (z * (2 : ℂ) ^ (j + 1)) - 1)) := by
  have hr : ‖Complex.exp (-z * (2 : ℂ) ^ (j + 1))‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (-z * (2 : ℂ) ^ (j + 1)).re = -z.re * (2 : ℝ) ^ (j + 1) := by
      rw [show (2 : ℂ) ^ (j + 1) = (((2 : ℝ) ^ (j + 1) : ℝ) : ℂ) by norm_cast,
        re_mul_ofReal, Complex.neg_re]
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (j + 1)]
  have hgeom := (hasSum_geometric_of_norm_lt_one hr).mul_left (Complex.exp (-z * (2 : ℂ) ^ j))
  have hsum_eq : Complex.exp (-z * (2 : ℂ) ^ j) * (1 - Complex.exp (-z * (2 : ℂ) ^ (j + 1)))⁻¹ =
      Complex.exp (z * (2 : ℂ) ^ j) / (Complex.exp (z * (2 : ℂ) ^ (j + 1)) - 1) := by
    have hne1 : Complex.exp (z * (2 : ℂ) ^ (j + 1)) - 1 ≠ 0 :=
      sub_ne_zero.mpr (exp_two_pow_ne_one hz (j + 1))
    have hne2 : 1 - Complex.exp (-z * (2 : ℂ) ^ (j + 1)) ≠ 0 := by
      intro h0
      have h1 : Complex.exp (-z * (2 : ℂ) ^ (j + 1)) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hr
      exact lt_irrefl 1 hr
    rw [← div_eq_mul_inv, div_eq_div_iff hne2 hne1]
    rw [mul_sub, mul_one, mul_sub, mul_one, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; rw [pow_succ]; ring
    · congr 1; rw [pow_succ]; ring
  rw [hsum_eq] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  rw [pow_succ]
  ring

private lemma hasSum_exp_neg_even_two_pow {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    HasSum (fun n : ℕ ↦ Complex.exp (-z * (((2 * n + 2) * 2 ^ j : ℕ) : ℂ)))
      (1 / (Complex.exp (z * (2 : ℂ) ^ (j + 1)) - 1)) := by
  have hr : ‖Complex.exp (-z * (2 : ℂ) ^ (j + 1))‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (-z * (2 : ℂ) ^ (j + 1)).re = -z.re * (2 : ℝ) ^ (j + 1) := by
      rw [show (2 : ℂ) ^ (j + 1) = (((2 : ℝ) ^ (j + 1) : ℝ) : ℂ) by norm_cast,
        re_mul_ofReal, Complex.neg_re]
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (j + 1)]
  have hgeom := (hasSum_geometric_of_norm_lt_one hr).mul_left
    (Complex.exp (-z * (2 : ℂ) ^ (j + 1)))
  have hsum_eq : Complex.exp (-z * (2 : ℂ) ^ (j + 1)) *
        (1 - Complex.exp (-z * (2 : ℂ) ^ (j + 1)))⁻¹ =
      1 / (Complex.exp (z * (2 : ℂ) ^ (j + 1)) - 1) := by
    have hne1 : Complex.exp (z * (2 : ℂ) ^ (j + 1)) - 1 ≠ 0 :=
      sub_ne_zero.mpr (exp_two_pow_ne_one hz (j + 1))
    have hne2 : 1 - Complex.exp (-z * (2 : ℂ) ^ (j + 1)) ≠ 0 := by
      intro h0
      have h1 : Complex.exp (-z * (2 : ℂ) ^ (j + 1)) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hr
      exact lt_irrefl 1 hr
    rw [← div_eq_mul_inv, div_eq_div_iff hne2 hne1]
    rw [mul_sub, mul_one, one_mul, ← Complex.exp_add]
    have h0 : -z * (2 : ℂ) ^ (j + 1) + z * (2 : ℂ) ^ (j + 1) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [hsum_eq] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  rw [pow_succ]
  ring

private lemma summable_bernoulli_exp_double (p : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun q : ℕ × ℕ ↦
      (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℂ) *
        Complex.exp (-z * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℂ))) := by
  set C : ℝ := |((_root_.bernoulli (2 * p + 1) / (2 * p + 1 : ℚ) : ℚ) : ℝ)|
  have hmaj : Summable (fun q : ℕ × ℕ ↦
      (C + (q.1 : ℝ) ^ (2 * p + 1)) *
        Real.exp (-z.re * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ))) := by
    have h0 := (summable_pow_mul_exp_neg_prod 0 hz).mul_left C
    have h1 := summable_pow_mul_exp_neg_prod (2 * p + 1) hz
    exact (h0.add h1).congr fun q ↦ by simp only [pow_zero, one_mul]; ring
  refine hmaj.of_norm_bounded fun q ↦ ?_
  rw [norm_mul, Complex.norm_exp]
  have hre : (-z * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℂ)).re =
      -z.re * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) := by
    rw [show (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℂ) =
        ((((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) : ℂ) by norm_cast, re_mul_ofReal, Complex.neg_re]
  rw [hre]
  have hcoeff : ‖(((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) /
      (2 * p + 1 : ℚ) : ℚ) : ℂ)‖ ≤ C + (q.1 : ℝ) ^ (2 * p + 1) := by
    rw [show (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) /
        (2 * p + 1 : ℚ) : ℚ) : ℂ) =
      ((((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) /
        (2 * p + 1 : ℚ) : ℚ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    exact abs_bernoulli_odd_eval_div_le p q.1
  have hexp : Real.exp (-z.re * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ)) ≤
      Real.exp (-z.re * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hle : (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ≤ (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right (2 ^ q.1) (by omega)
    nlinarith
  exact mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)

private lemma summable_pow_exp_double (p : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun q : ℕ × ℕ ↦
      ((q.1 : ℂ) ^ (2 * p)) * Complex.exp (-z * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℂ))) := by
  refine (summable_pow_mul_exp_neg_prod (2 * p) hz).of_norm_bounded fun q ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp]
  have hre : (-z * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℂ)).re =
      -z.re * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) := by
    rw [show (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℂ) =
        ((((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) : ℂ) by norm_cast, re_mul_ofReal, Complex.neg_re]
  rw [hre]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hle : (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ≤ (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (2 ^ q.1) (by omega)
  nlinarith

/-! ### Exponential Bernoulli identity and summation by parts -/

/-- Summability of the left-hand side of the exponential Bernoulli identity for `Re(z) > 0`. -/
theorem summable_bernoulli_exp_lhs (p : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun j : ℕ ↦
      (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℂ) *
        Complex.exp (z * (2 : ℂ) ^ (j + 1)) /
        (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1)) := by
  have houter := (summable_bernoulli_exp_double p hz).hasSum.prod_fiberwise fun j ↦
    (hasSum_exp_neg_odd_two_pow hz j).mul_left
      (((Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℂ)
  have hs := (summable_nat_add_iff 1).mpr houter.summable
  exact hs.congr fun j ↦ by rw [mul_div_assoc]

/-- Summability of the right-hand side of the exponential Bernoulli identity for `Re(z) > 0`. -/
theorem summable_bernoulli_exp_rhs (p : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun j : ℕ ↦
      (((j + 1 : ℕ) : ℂ) ^ (2 * p)) / (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1)) := by
  have houter := (summable_pow_exp_double p hz).hasSum.prod_fiberwise fun j ↦
    (hasSum_exp_neg_even_two_pow hz j).mul_left ((j : ℂ) ^ (2 * p))
  have hs := (summable_nat_add_iff 1).mpr houter.summable
  exact hs.congr fun j ↦ by rw [mul_one_div]

/-- The exponential Bernoulli series identity (`\eqref{Eq3p3d}`) in `HasSum` form: for `p ≥ 1` and
`Re(z) > 0`, the odd-Bernoulli exponential series sums to the even-power exponential series. -/
theorem hasSum_bernoulli_exp_eq {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun j : ℕ ↦
      (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℂ) *
        Complex.exp (z * (2 : ℂ) ^ (j + 1)) /
        (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1))
      (∑' j : ℕ, (((j + 1 : ℕ) : ℂ) ^ (2 * p)) /
        (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1)) := by
  have hC := (summable_bernoulli_exp_double p hz).hasSum
  have hD := (summable_pow_exp_double p hz).hasSum
  have hS_eq : (∑' q : ℕ × ℕ,
      (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℂ) *
        Complex.exp (-z * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℂ))) =
      (∑' q : ℕ × ℕ,
        ((q.1 : ℂ) ^ (2 * p)) * Complex.exp (-z * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℂ))) :=
    ex3_1_5_bernoulli_add (𝕜 := ℂ) hp (fun m ↦ Complex.exp (-z * (m : ℂ)))
      (by simpa only [smul_eq_mul] using hC) (by simpa only [smul_eq_mul] using hD)
  have houterL := hC.prod_fiberwise fun j ↦
    (hasSum_exp_neg_odd_two_pow hz j).mul_left
      (((Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℂ)
  have houterR := hD.prod_fiberwise fun j ↦
    (hasSum_exp_neg_even_two_pow hz j).mul_left ((j : ℂ) ^ (2 * p))
  have hLshift : HasSum (fun j : ℕ ↦
      (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℂ) *
        Complex.exp (z * (2 : ℂ) ^ (j + 1)) /
        (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1))
      (∑' q : ℕ × ℕ,
        (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℂ) *
          Complex.exp (-z * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℂ))) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr houterL
    rw [Finset.sum_range_one, Nat.cast_zero, bernoulli_odd_eval_zero hp, zero_div, Rat.cast_zero,
      zero_mul, sub_zero] at h0
    exact h0.congr_fun fun j ↦ by rw [mul_div_assoc]
  have hRshift : HasSum (fun j : ℕ ↦
      (((j + 1 : ℕ) : ℂ) ^ (2 * p)) / (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1))
      (∑' q : ℕ × ℕ,
        ((q.1 : ℂ) ^ (2 * p)) * Complex.exp (-z * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℂ))) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr houterR
    have hpow0 : (0 : ℂ) ^ (2 * p) = 0 := zero_pow (by omega)
    rw [Finset.sum_range_one, Nat.cast_zero, hpow0, zero_mul, sub_zero] at h0
    exact h0.congr_fun fun j ↦ by rw [mul_one_div]
  rw [hRshift.tsum_eq, ← hS_eq]
  exact hLshift

/-- The exponential Bernoulli series identity (`\eqref{Eq3p3d}`): for `p ≥ 1` and `Re(z) > 0`,
`∑_{j ≥ 1} (B_{2p+1}(j) / (2p+1)) e^{z 2^j} / (e^{z 2^{j+1}} - 1)
  = ∑_{j ≥ 1} j^{2p} / (e^{z 2^{j+1}} - 1)`. -/
theorem tsum_bernoulli_exp_eq {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : 0 < z.re) :
    (∑' j : ℕ, (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
        (2 * p + 1 : ℚ) : ℚ) : ℂ) *
        Complex.exp (z * (2 : ℂ) ^ (j + 1)) /
        (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1)) =
    (∑' j : ℕ, (((j + 1 : ℕ) : ℂ) ^ (2 * p)) /
        (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1)) :=
  (hasSum_bernoulli_exp_eq hp hz).tsum_eq

/-- Forward finite difference of the scaled odd-degree Bernoulli polynomial:
`B_{2p+1}(j + 1) / (2p + 1) - B_{2p+1}(j) / (2p + 1) = j^{2p}`. -/
theorem bernoulli_finiteDiff {p : ℕ} (j : ℕ) :
    ((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) / (2 * p + 1 : ℚ)) -
      ((Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ)) =
      (j : ℚ) ^ (2 * p) := by
  have h := Polynomial.bernoulli_eval_one_add (2 * p + 1) (j : ℚ)
  rw [show (1 : ℚ) + (j : ℚ) = ((j + 1 : ℕ) : ℚ) by push_cast; ring,
    Nat.add_sub_cancel] at h
  rw [h, ← sub_div, add_sub_cancel_left]
  have hne : (2 * p + 1 : ℚ) ≠ 0 := by positivity
  push_cast
  exact mul_div_cancel_left₀ _ hne

/-- Forward finite difference of `g(j) = 1 / (1 - e^{z 2^j})`:
`g(j + 1) - g(j) = e^{z 2^j} / (e^{z 2^{j+1}} - 1)`. -/
theorem exp_inv_one_sub_finiteDiff {z : ℂ} (j : ℕ)
    (h1 : Complex.exp (z * (2 : ℂ) ^ j) ≠ 1)
    (h2 : Complex.exp (z * (2 : ℂ) ^ (j + 1)) ≠ 1) :
    1 / (1 - Complex.exp (z * (2 : ℂ) ^ (j + 1))) -
      1 / (1 - Complex.exp (z * (2 : ℂ) ^ j)) =
      Complex.exp (z * (2 : ℂ) ^ j) / (Complex.exp (z * (2 : ℂ) ^ (j + 1)) - 1) := by
  have hsq : Complex.exp (z * (2 : ℂ) ^ (j + 1)) = Complex.exp (z * (2 : ℂ) ^ j) ^ 2 := by
    rw [sq, ← Complex.exp_add]
    congr 1
    rw [pow_succ]
    ring
  have hd1 : 1 - Complex.exp (z * (2 : ℂ) ^ j) ≠ 0 := sub_ne_zero.mpr h1.symm
  have hd2 : 1 - Complex.exp (z * (2 : ℂ) ^ (j + 1)) ≠ 0 := sub_ne_zero.mpr h2.symm
  have hd3 : Complex.exp (z * (2 : ℂ) ^ (j + 1)) - 1 ≠ 0 := sub_ne_zero.mpr h2
  rw [div_sub_div _ _ hd2 hd1, div_eq_div_iff (mul_ne_zero hd2 hd1) hd3]
  rw [hsq]
  ring

/-- Summation-by-parts form of the exponential Bernoulli identity:
`∑_{j ≥ 1} f(j) Δg(j) = - ∑_{j ≥ 1} g(j + 1) Δf(j)` for `f(j) = B_{2p+1}(j) / (2p + 1)` and
`g(j) = 1 / (1 - e^{z 2^j})`. -/
theorem tsum_bernoulli_exp_summation_by_parts {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : 0 < z.re) :
    (∑' j : ℕ,
      (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℂ) *
        (1 / (1 - Complex.exp (z * (2 : ℂ) ^ (j + 2))) -
          1 / (1 - Complex.exp (z * (2 : ℂ) ^ (j + 1))))) =
    -(∑' j : ℕ,
      (1 / (1 - Complex.exp (z * (2 : ℂ) ^ (j + 2)))) *
        ((((Polynomial.bernoulli (2 * p + 1)).eval ((j + 2 : ℕ) : ℚ) /
            (2 * p + 1 : ℚ) : ℚ) : ℂ) -
          (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
            (2 * p + 1 : ℚ) : ℚ) : ℂ))) := by
  have hlhs : (fun j : ℕ ↦
      (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℂ) *
        (1 / (1 - Complex.exp (z * (2 : ℂ) ^ (j + 2))) -
          1 / (1 - Complex.exp (z * (2 : ℂ) ^ (j + 1))))) =
      (fun j : ℕ ↦
        (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
            (2 * p + 1 : ℚ) : ℚ) : ℂ) *
          Complex.exp (z * (2 : ℂ) ^ (j + 1)) /
          (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1)) := by
    ext j
    rw [exp_inv_one_sub_finiteDiff (j + 1) (exp_two_pow_ne_one hz (j + 1))
      (exp_two_pow_ne_one hz (j + 2)), mul_div_assoc]
  have hrhs : (fun j : ℕ ↦
      -((1 / (1 - Complex.exp (z * (2 : ℂ) ^ (j + 2)))) *
        ((((Polynomial.bernoulli (2 * p + 1)).eval ((j + 2 : ℕ) : ℚ) /
            (2 * p + 1 : ℚ) : ℚ) : ℂ) -
          (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
            (2 * p + 1 : ℚ) : ℚ) : ℂ)))) =
      (fun j : ℕ ↦
        (((j + 1 : ℕ) : ℂ) ^ (2 * p)) / (Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1)) := by
    ext j
    have hdf : (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 2 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℂ) -
        (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℂ) = ((j + 1 : ℕ) : ℂ) ^ (2 * p) := by
      have hq := bernoulli_finiteDiff (p := p) (j + 1)
      have hc := congrArg (Rat.cast (K := ℂ)) hq
      simpa only [Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast] using hc
    rw [hdf]
    have hne : Complex.exp (z * (2 : ℂ) ^ (j + 2)) - 1 ≠ 0 :=
      sub_ne_zero.mpr (exp_two_pow_ne_one hz (j + 2))
    have hne' : 1 - Complex.exp (z * (2 : ℂ) ^ (j + 2)) ≠ 0 :=
      sub_ne_zero.mpr (exp_two_pow_ne_one hz (j + 2)).symm
    field_simp [hne, hne']
    ring
  rw [hlhs, ← tsum_neg, hrhs]
  exact tsum_bernoulli_exp_eq hp hz

/-! ### Jacobi theta function `\vartheta_2` and inner Gaussian series evaluations -/

/-- The Jacobi theta function `\vartheta_2(0, e^{-\pi x})`, matching the `q = e^{-\pi x}`
normalization of `Real.jacobiTheta₃`:
`jacobiThetaTwo x = 2 * ∑_{n ≥ 0} exp(-π (n + 1/2)^2 x)`. -/
noncomputable def jacobiThetaTwo (x : ℝ) : ℝ :=
  2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x)

/-- Definitional unfolding of `jacobiThetaTwo`. -/
theorem jacobiThetaTwo_def (x : ℝ) :
    jacobiThetaTwo x = 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x) := by
  rfl

private def natSumNatEquiv : (ℕ ⊕ ℕ) ≃ ℕ where
  toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
  invFun n := if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    cases x with
    | inl m =>
      have h : Even (2 * m) := ⟨m, by omega⟩
      simp [h]
    | inr m =>
      have h : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
      simp [h, show (2 * m + 1) / 2 = m by omega]
  right_inv n := by
    by_cases h : Even n
    · obtain ⟨k, rfl⟩ := h; simp; omega
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      rw [Nat.not_even_iff_odd] at h; obtain ⟨k, rfl⟩ := h; omega

private lemma summable_exp_neg_pi_mul_half_sq_nat {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x)) := by
  have h4 : Summable (fun m : ℕ ↦ Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (x / 4))) :=
    Real.summable_exp_neg_pi_mul_sq_nat (by positivity)
  have hcomp : Summable (fun n : ℕ ↦
      Real.exp (-Real.pi * (((2 * n) + 1 : ℕ) : ℝ) ^ 2 * (x / 4))) :=
    h4.comp_injective (fun _ _ h ↦ by omega)
  refine hcomp.congr fun n ↦ ?_
  congr 1
  push_cast
  ring

/-- Series representation of `jacobiThetaTwo` for `x > 0`. -/
theorem hasSum_jacobiThetaTwo {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x))
      (jacobiThetaTwo x) := by
  rw [jacobiThetaTwo_def]
  exact (summable_exp_neg_pi_mul_half_sq_nat hx).hasSum.mul_left 2

/-- Identity relating `\vartheta_2` and `\vartheta_3` by splitting into odd and even squares:
`jacobiThetaTwo x = Real.jacobiTheta₃ (x / 4) - Real.jacobiTheta₃ x` for `x > 0`. -/
theorem jacobiThetaTwo_eq_jacobiTheta₃_sub {x : ℝ} (hx : 0 < x) :
    jacobiThetaTwo x = Real.jacobiTheta₃ (x / 4) - Real.jacobiTheta₃ x := by
  have hpsi4 : HasSum (fun m : ℕ ↦ Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (x / 4)))
      (Real.riemannPsi (x / 4)) := Real.hasSum_riemannPsi (by positivity)
  have hsum_equiv := natSumNatEquiv.hasSum_iff.mpr hpsi4
  have hl : HasSum (fun n : ℕ ↦
      Real.exp (-Real.pi * (((2 * n) + 1 : ℕ) : ℝ) ^ 2 * (x / 4)))
      (jacobiThetaTwo x / 2) := by
    have h := (summable_exp_neg_pi_mul_half_sq_nat hx).hasSum
    rw [show (∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * x)) =
        jacobiThetaTwo x / 2 by rw [jacobiThetaTwo_def]; ring] at h
    refine h.congr_fun fun n ↦ ?_
    congr 1
    push_cast
    ring
  have hr : HasSum (fun n : ℕ ↦
      Real.exp (-Real.pi * (((2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 * (x / 4)))
      (Real.riemannPsi x) := by
    refine (Real.hasSum_riemannPsi hx).congr_fun fun n ↦ ?_
    congr 1
    push_cast
    ring
  have hsplit : HasSum (fun s : ℕ ⊕ ℕ ↦
      Real.exp (-Real.pi * ((natSumNatEquiv s + 1 : ℕ) : ℝ) ^ 2 * (x / 4)))
      (jacobiThetaTwo x / 2 + Real.riemannPsi x) :=
    hl.sum hr
  have heq : Real.riemannPsi (x / 4) = jacobiThetaTwo x / 2 + Real.riemannPsi x :=
    hsum_equiv.unique hsplit
  rw [Real.riemannPsi_eq_jacobiTheta₃_sub_one_div_two (by positivity),
    Real.riemannPsi_eq_jacobiTheta₃_sub_one_div_two hx] at heq
  linarith

/-- Inner even-index Gaussian series (`\eqref{S1}`):
`∑_{n ≥ 1} exp(-4 x n^2 2^{2j}) = (1/2) (ϑ_3(0, e^{-x 2^{2+2j}}) - 1)` for `x > 0`. -/
theorem hasSum_exp_neg_four_sq_two_pow {x : ℝ} (hx : 0 < x) (j : ℕ) :
    HasSum (fun n : ℕ ↦ Real.exp (-4 * x * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * j)))
      ((1 / 2 : ℝ) * (Real.jacobiTheta₃ (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi) - 1)) := by
  have hy : 0 < x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi := by positivity
  have h := Real.hasSum_riemannPsi hy
  rw [Real.riemannPsi_eq_jacobiTheta₃_sub_one_div_two hy,
    show (Real.jacobiTheta₃ (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi) - 1) / 2 =
      (1 / 2 : ℝ) * (Real.jacobiTheta₃ (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi) - 1) by ring] at h
  refine h.congr_fun fun n ↦ ?_
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [pow_add]
  push_cast
  field_simp [hpi]
  ring

/-- Inner odd-index Gaussian series (`\eqref{Math2}`):
`∑_{n ≥ 1} exp(-x (2n - 1)^2 4^j) = (1/2) ϑ_2(0, e^{-x 2^{2+2j}})` for `x > 0`. -/
theorem hasSum_exp_neg_odd_sq_four_pow {x : ℝ} (hx : 0 < x) (j : ℕ) :
    HasSum (fun n : ℕ ↦ Real.exp (-x * (2 * (n : ℝ) + 1) ^ 2 * (4 : ℝ) ^ j))
      ((1 / 2 : ℝ) * jacobiThetaTwo (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi)) := by
  have hy : 0 < x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi := by positivity
  have h := (hasSum_jacobiThetaTwo hy).mul_left (1 / 2 : ℝ)
  refine h.congr_fun fun n ↦ ?_
  rw [show (1 / 2 : ℝ) * (2 * Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 *
      (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi))) =
      Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 *
        (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi)) by ring]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h4 : (2 : ℝ) ^ (2 + 2 * j) = 4 * (4 : ℝ) ^ j := by
    rw [pow_add, pow_mul]; norm_num
  rw [h4]
  field_simp [hpi]
  ring

/-! ### Recurring Jacobi theta series (`\eqref{Eq8A}`, `\eqref{Eq8B1}`, `\eqref{Eq8D1}`) -/

private lemma exp_neg_sq_le_exp_neg_mul {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.exp (-x * (m : ℝ) ^ 2) ≤ Real.exp (-x * (m : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) m
  nlinarith

private lemma exp_neg_odd_sq_le {x : ℝ} (hx : 0 < x) (q : ℕ × ℕ) :
    Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-x * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ)) := by
  refine (exp_neg_sq_le_exp_neg_mul hx _).trans (Real.exp_le_exp.mpr ?_)
  have hle : (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ≤ (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (2 ^ q.1) (by omega)
  nlinarith

private lemma exp_neg_even_sq_le {x : ℝ} (hx : 0 < x) (q : ℕ × ℕ) :
    Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-x * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ)) := by
  refine (exp_neg_sq_le_exp_neg_mul hx _).trans (Real.exp_le_exp.mpr ?_)
  have hle : (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ≤ (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (2 ^ q.1) (by omega)
  nlinarith

private lemma odd_sq_exponent (x : ℝ) (j n : ℕ) :
    -x * (((2 * n + 1) * 2 ^ j : ℕ) : ℝ) ^ 2 = -x * (2 * (n : ℝ) + 1) ^ 2 * (4 : ℝ) ^ j := by
  have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  push_cast
  rw [mul_pow, h4]
  ring

private lemma even_sq_exponent (x : ℝ) (j n : ℕ) :
    -x * (((2 * n + 2) * 2 ^ j : ℕ) : ℝ) ^ 2 =
      -4 * x * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * j) := by
  have h2 : ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (2 * j) := by rw [← pow_mul, mul_comm]
  push_cast
  rw [mul_pow, h2]
  ring

private lemma summable_bernoulli_gauss_double (p : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun q : ℕ × ℕ ↦
      (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℝ) *
        Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) := by
  set C : ℝ := |((_root_.bernoulli (2 * p + 1) / (2 * p + 1 : ℚ) : ℚ) : ℝ)|
  have hmaj : Summable (fun q : ℕ × ℕ ↦
      (C + (q.1 : ℝ) ^ (2 * p + 1)) *
        Real.exp (-x * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ))) := by
    have h0 := (summable_pow_mul_exp_neg_prod 0 hx).mul_left C
    have h1 := summable_pow_mul_exp_neg_prod (2 * p + 1) hx
    exact (h0.add h1).congr fun q ↦ by simp only [pow_zero, one_mul]; ring
  refine hmaj.of_norm_bounded fun q ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (abs_bernoulli_odd_eval_div_le p q.1) (exp_neg_odd_sq_le hx q)
    (Real.exp_pos _).le (by positivity)

private lemma summable_pow_gauss_double (p : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun q : ℕ × ℕ ↦
      ((q.1 : ℝ) ^ (2 * p)) * Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) := by
  refine (summable_pow_mul_exp_neg_prod (2 * p) hx).of_norm_bounded fun q ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (exp_neg_even_sq_le hx q) (by positivity)

/-- Summability of the left-hand side of the Bernoulli–Jacobi-theta identity for `x > 0`. -/
theorem summable_bernoulli_jacobiThetaTwo_lhs (p : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ ↦
      (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℝ) *
        jacobiThetaTwo (x * (2 : ℝ) ^ (2 + 2 * (j + 1)) / Real.pi)) := by
  have houter := (summable_bernoulli_gauss_double p hx).hasSum.prod_fiberwise fun j ↦ by
    have h := (hasSum_exp_neg_odd_sq_four_pow hx j).mul_left
      (((Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℝ)
    exact h.congr_fun fun n ↦ by rw [odd_sq_exponent]
  have hs := ((summable_nat_add_iff 1).mpr houter.summable).mul_left 2
  exact hs.congr fun j ↦ by ring

/-- Summability of the right-hand side of the Bernoulli–Jacobi-theta identity for `x > 0`. -/
theorem summable_bernoulli_jacobiThetaTwo_rhs (p : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun j : ℕ ↦
      (((j + 1 : ℕ) : ℝ) ^ (2 * p)) *
        (Real.jacobiTheta₃ (x * (2 : ℝ) ^ (2 + 2 * (j + 1)) / Real.pi) - 1)) := by
  have houter := (summable_pow_gauss_double p hx).hasSum.prod_fiberwise fun j ↦ by
    have h := (hasSum_exp_neg_four_sq_two_pow hx j).mul_left ((j : ℝ) ^ (2 * p))
    exact h.congr_fun fun n ↦ by rw [even_sq_exponent]
  have hs := ((summable_nat_add_iff 1).mpr houter.summable).mul_left 2
  exact hs.congr fun j ↦ by ring

/-- General `x > 0` form of `\eqref{Eq8A}`:
`∑_{j ≥ 1} (B_{2p+1}(j) / (2p + 1)) ϑ_2(0, e^{-x 2^{2+2j}})
  = ∑_{j ≥ 1} j^{2p} (ϑ_3(0, e^{-x 2^{2+2j}}) - 1)` for `p ≥ 1` and `x > 0`. -/
theorem tsum_bernoulli_jacobiThetaTwo_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (∑' j : ℕ, (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
        (2 * p + 1 : ℚ) : ℚ) : ℝ) *
        jacobiThetaTwo (x * (2 : ℝ) ^ (2 + 2 * (j + 1)) / Real.pi)) =
    (∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ (2 * p)) *
        (Real.jacobiTheta₃ (x * (2 : ℝ) ^ (2 + 2 * (j + 1)) / Real.pi) - 1)) := by
  have hC := (summable_bernoulli_gauss_double p hx).hasSum
  have hD := (summable_pow_gauss_double p hx).hasSum
  have hS_eq : (∑' q : ℕ × ℕ,
      (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℝ) *
        Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) =
      (∑' q : ℕ × ℕ,
        ((q.1 : ℝ) ^ (2 * p)) *
          Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) :=
    ex3_1_5_bernoulli_add (𝕜 := ℝ) hp (fun m ↦ Real.exp (-x * (m : ℝ) ^ 2))
      (by simpa only [smul_eq_mul] using hC) (by simpa only [smul_eq_mul] using hD)
  have houterL := hC.prod_fiberwise fun j ↦ by
    have h := (hasSum_exp_neg_odd_sq_four_pow hx j).mul_left
      (((Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℝ)
    exact h.congr_fun fun n ↦ by rw [odd_sq_exponent]
  have houterR := hD.prod_fiberwise fun j ↦ by
    have h := (hasSum_exp_neg_four_sq_two_pow hx j).mul_left ((j : ℝ) ^ (2 * p))
    exact h.congr_fun fun n ↦ by rw [even_sq_exponent]
  have hLshift := ((hasSum_nat_add_iff' 1).mpr houterL).mul_left 2
  rw [Finset.sum_range_one, Nat.cast_zero, bernoulli_odd_eval_zero hp, zero_div, Rat.cast_zero,
    zero_mul, sub_zero] at hLshift
  have hRshift := ((hasSum_nat_add_iff' 1).mpr houterR).mul_left 2
  have hpow0 : (0 : ℝ) ^ (2 * p) = 0 := zero_pow (by omega)
  rw [Finset.sum_range_one, Nat.cast_zero, hpow0, zero_mul, sub_zero] at hRshift
  have hL : HasSum (fun j : ℕ ↦
      (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
          (2 * p + 1 : ℚ) : ℚ) : ℝ) *
        jacobiThetaTwo (x * (2 : ℝ) ^ (2 + 2 * (j + 1)) / Real.pi))
      (2 * ∑' q : ℕ × ℕ,
        (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℝ) *
          Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) :=
    hLshift.congr_fun fun j ↦ by ring
  have hR : HasSum (fun j : ℕ ↦
      (((j + 1 : ℕ) : ℝ) ^ (2 * p)) *
        (Real.jacobiTheta₃ (x * (2 : ℝ) ^ (2 + 2 * (j + 1)) / Real.pi) - 1))
      (2 * ∑' q : ℕ × ℕ,
        ((q.1 : ℝ) ^ (2 * p)) *
          Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) :=
    hRshift.congr_fun fun j ↦ by ring
  rw [hL.tsum_eq, hR.tsum_eq, hS_eq]

/-- Specialization of `\eqref{Eq8A}` at `x = 1`:
`∑_{j ≥ 1} (B_{2p+1}(j) / (2p + 1)) ϑ_2(0, e^{-2^{2+2j}})
  = ∑_{j ≥ 1} j^{2p} (ϑ_3(0, e^{-2^{2+2j}}) - 1)` for `p ≥ 1`. -/
theorem tsum_bernoulli_jacobiThetaTwo_eq_one {p : ℕ} (hp : 1 ≤ p) :
    (∑' j : ℕ, (((Polynomial.bernoulli (2 * p + 1)).eval ((j + 1 : ℕ) : ℚ) /
        (2 * p + 1 : ℚ) : ℚ) : ℝ) *
        jacobiThetaTwo ((2 : ℝ) ^ (2 + 2 * (j + 1)) / Real.pi)) =
    (∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ (2 * p)) *
        (Real.jacobiTheta₃ ((2 : ℝ) ^ (2 + 2 * (j + 1)) / Real.pi) - 1)) := by
  simpa only [one_mul] using tsum_bernoulli_jacobiThetaTwo_eq hp zero_lt_one

private lemma hasSum_gauss_nat {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ ↦ Real.exp (-x * ((m + 1 : ℕ) : ℝ) ^ 2))
      ((Real.jacobiTheta₃ (x / Real.pi) - 1) / 2) := by
  have hy : 0 < x / Real.pi := by positivity
  have h := Real.hasSum_riemannPsi hy
  rw [Real.riemannPsi_eq_jacobiTheta₃_sub_one_div_two hy] at h
  refine h.congr_fun fun m ↦ ?_
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- Reciprocal-weighted Jacobi theta series (`\eqref{Eq8B1}`):
`∑_{j ≥ 0} (ϑ_2(0, e^{-x 2^{2+2j}}) / (j + 1)
  + (ϑ_3(0, e^{-x 2^{2+2j}}) - 1) / ((j + 1)(j + 2))) = ϑ_3(0, e^{-x}) - 1` for `x > 0`. -/
theorem hasSum_jacobiTheta_reciprocal {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ ↦
      jacobiThetaTwo (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi) / ((j : ℝ) + 1) +
      (Real.jacobiTheta₃ (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi) - 1) /
        (((j : ℝ) + 1) * ((j : ℝ) + 2)))
      (Real.jacobiTheta₃ (x / Real.pi) - 1) := by
  have hCsum : Summable (fun q : ℕ × ℕ ↦
      ((1 : ℝ) / ((q.1 : ℝ) + 1)) *
        Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) := by
    refine (summable_pow_mul_exp_neg_prod 0 hx).of_norm_bounded fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, one_mul]
    have hcoeff : (1 : ℝ) / ((q.1 : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) q.1]) (by positivity)
    calc ((1 : ℝ) / ((q.1 : ℝ) + 1)) *
          Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)
        ≤ 1 * Real.exp (-x * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ)) :=
          mul_le_mul hcoeff (exp_neg_odd_sq_le hx q) (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-x * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ)) := one_mul _
  have hDsum : Summable (fun q : ℕ × ℕ ↦
      ((1 : ℝ) / (((q.1 : ℝ) + 1) * ((q.1 : ℝ) + 2))) *
        Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) := by
    refine (summable_pow_mul_exp_neg_prod 0 hx).of_norm_bounded fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, one_mul]
    have hcoeff : (1 : ℝ) / (((q.1 : ℝ) + 1) * ((q.1 : ℝ) + 2)) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) q.1]) (by positivity)
    calc ((1 : ℝ) / (((q.1 : ℝ) + 1) * ((q.1 : ℝ) + 2))) *
          Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)
        ≤ 1 * Real.exp (-x * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ)) :=
          mul_le_mul hcoeff (exp_neg_even_sq_le hx q) (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-x * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ)) := one_mul _
  have hC := hCsum.hasSum
  have hD := hDsum.hasSum
  have hmain := (ex3_2_2_add (𝕜 := ℝ) (fun m ↦ Real.exp (-x * (m : ℝ) ^ 2))
    (by simpa only [smul_eq_mul] using hC) (by simpa only [smul_eq_mul] using hD)).2
  have htot : (∑' q : ℕ × ℕ, ((1 : ℝ) / ((q.1 : ℝ) + 1)) *
        Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) +
      (∑' q : ℕ × ℕ, ((1 : ℝ) / (((q.1 : ℝ) + 1) * ((q.1 : ℝ) + 2))) *
        Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) =
      (Real.jacobiTheta₃ (x / Real.pi) - 1) / 2 :=
    hmain.unique (hasSum_gauss_nat hx)
  have houterL := hC.prod_fiberwise fun j ↦ by
    have h := (hasSum_exp_neg_odd_sq_four_pow hx j).mul_left ((1 : ℝ) / ((j : ℝ) + 1))
    exact h.congr_fun fun n ↦ by rw [odd_sq_exponent]
  have houterR := hD.prod_fiberwise fun j ↦ by
    have h := (hasSum_exp_neg_four_sq_two_pow hx j).mul_left
      ((1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))
    exact h.congr_fun fun n ↦ by rw [even_sq_exponent]
  have hcomb := (houterL.add houterR).mul_left 2
  rw [htot, show 2 * ((Real.jacobiTheta₃ (x / Real.pi) - 1) / 2) =
    Real.jacobiTheta₃ (x / Real.pi) - 1 by ring] at hcomb
  exact hcomb.congr_fun fun j ↦ by ring

/-- Quadratic-weighted Jacobi theta series (`\eqref{Eq8D1}`):
`∑_{j ≥ 0} ((-j^2 + j + 1) ϑ_2(0, e^{-x 2^{2+2j}})
  + 2 j (ϑ_3(0, e^{-x 2^{2+2j}}) - 1)) = ϑ_3(0, e^{-x}) - 1` for `x > 0`. -/
theorem hasSum_jacobiTheta_quadratic {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ ↦
      (-((j : ℝ) ^ 2) + (j : ℝ) + 1) *
        jacobiThetaTwo (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi) +
      2 * (j : ℝ) * (Real.jacobiTheta₃ (x * (2 : ℝ) ^ (2 + 2 * j) / Real.pi) - 1))
      (Real.jacobiTheta₃ (x / Real.pi) - 1) := by
  have hCsum : Summable (fun q : ℕ × ℕ ↦
      (-((q.1 : ℝ) ^ 2) + (q.1 : ℝ) + 1) *
        Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) := by
    have hmaj : Summable (fun q : ℕ × ℕ ↦
        ((q.1 : ℝ) ^ 2 + (q.1 : ℝ) + 1) *
          Real.exp (-x * (((q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ))) := by
      have h2 := summable_pow_mul_exp_neg_prod 2 hx
      have h1 := summable_pow_mul_exp_neg_prod 1 hx
      have h0 := summable_pow_mul_exp_neg_prod 0 hx
      exact ((h2.add h1).add h0).congr fun q ↦ by simp only [pow_one, pow_zero, one_mul]; ring
    refine hmaj.of_norm_bounded fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcoeff : |-((q.1 : ℝ) ^ 2) + (q.1 : ℝ) + 1| ≤ (q.1 : ℝ) ^ 2 + (q.1 : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) q.1]
    exact mul_le_mul hcoeff (exp_neg_odd_sq_le hx q) (Real.exp_pos _).le (by positivity)
  have hDsum : Summable (fun q : ℕ × ℕ ↦
      (2 * (q.1 : ℝ)) * Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) := by
    refine ((summable_pow_mul_exp_neg_prod 1 hx).mul_left 2).of_norm_bounded fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_neg_even_sq_le hx q) (by positivity)
  have hC := hCsum.hasSum
  have hD := hDsum.hasSum
  have hmain := (ex3_2_1_add (R := ℝ) (fun m ↦ Real.exp (-x * (m : ℝ) ^ 2))
    (by simpa only [smul_eq_mul] using hC) (by simpa only [smul_eq_mul] using hD)).2
  have htot : (∑' q : ℕ × ℕ, (-((q.1 : ℝ) ^ 2) + (q.1 : ℝ) + 1) *
        Real.exp (-x * (((2 * q.2 + 1) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) +
      (∑' q : ℕ × ℕ, (2 * (q.1 : ℝ)) *
        Real.exp (-x * (((2 * q.2 + 2) * 2 ^ q.1 : ℕ) : ℝ) ^ 2)) =
      (Real.jacobiTheta₃ (x / Real.pi) - 1) / 2 :=
    hmain.unique (hasSum_gauss_nat hx)
  have houterL := hC.prod_fiberwise fun j ↦ by
    have h := (hasSum_exp_neg_odd_sq_four_pow hx j).mul_left (-((j : ℝ) ^ 2) + (j : ℝ) + 1)
    exact h.congr_fun fun n ↦ by rw [odd_sq_exponent]
  have houterR := hD.prod_fiberwise fun j ↦ by
    have h := (hasSum_exp_neg_four_sq_two_pow hx j).mul_left (2 * (j : ℝ))
    exact h.congr_fun fun n ↦ by rw [even_sq_exponent]
  have hcomb := (houterL.add houterR).mul_left 2
  rw [htot, show 2 * ((Real.jacobiTheta₃ (x / Real.pi) - 1) / 2) =
    Real.jacobiTheta₃ (x / Real.pi) - 1 by ring] at hcomb
  exact hcomb.congr_fun fun j ↦ by ring

end Papers.arxiv_2305_17585
