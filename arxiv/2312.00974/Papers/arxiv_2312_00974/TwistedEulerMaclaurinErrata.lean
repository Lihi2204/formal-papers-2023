module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nguyen, "Polynomial formulations of
   Multivariable Arithmetic Progressions of Alternating Powers", arXiv:2312.00974,
   https://arxiv.org/abs/2312.00974. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00974.TwistedEulerMaclaurin

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Formalization Notes Counterexamples for Twisted Euler–Maclaurin Summation

This module provides compiling counterexamples documenting the statement discrepancies in both
parts of Theorem 2 of `main.tex` (upper summation index, boundary
coefficients $C_{l,k}(a)$ versus $\widetilde{C}_{l,k}(0; a)$, and remainder scaling $k^q$ with
argument $x$ versus $k^{q-1}$ with argument $x / k$).

## Main declarations

- `erratum_theorem2_upper_bound_and_boundary`: counterexample for Part 1 ($q = 1$, $f(x) = x$)
- `erratum_theorem2_higher_boundary`: counterexample for Part 1 ($q = 2$, $f(x) = x^2$)
- `erratum_theorem2_part2_scale`: counterexamples for Part 2 ($q = 1$, $g_1(x) = x$ and
  $g_2(x) = x^4$)

## Source correspondence

- `main.tex` (Section 1, lines 191–201; Section 3, lines 387–403):
  counterexamples verifying the discrepancies documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00974

open Finset MeasureTheory intervalIntegral
open scoped BigOperators Interval

/-! ### 1. Source discrepancy counterexamples for Twisted Euler–Maclaurin Summation -/

section ErrataCounterexamples

private lemma exp_pi_mul_I_eq_neg_one : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

private lemma bernoulli_two_map_C : (Polynomial.bernoulli 2).map (algebraMap ℚ ℂ) =
    Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6 : ℂ) := by
  rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.sub_zero, bernoulli_zero, Nat.cast_one, one_mul,
    Polynomial.monomial_zero_left, Polynomial.map_add, Polynomial.map_C, eq_ratCast, Rat.cast_one,
    map_one, Nat.choose_succ_self_right, Nat.reduceSub, bernoulli_one, Polynomial.map_monomial,
    Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Nat.choose_self, Nat.sub_self, bernoulli_two,
    Rat.cast_mul]; norm_num [← Polynomial.X_pow_eq_monomial]; ring

private lemma twistedBernoulliZero_one_two_one : twistedBernoulliZero 1 2 1 = 1 / 2 := by
  rw [twistedBernoulliZero_def, twistedBernoulli_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [Polynomial.bernoulli_one, exp_pi_mul_I_eq_neg_one]

private lemma twistedBernoulliZero_two_two_one : twistedBernoulliZero 2 2 1 = -3 / 4 := by
  rw [twistedBernoulliZero_def, twistedBernoulli_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_one, bernoulli_two_map_C]; simp [exp_pi_mul_I_eq_neg_one]; norm_num

private lemma periodicTwistedBernoulli_one_two_one_zero :
    periodicTwistedBernoulli 1 2 1 0 = -1 / 2 := by
  rw [periodicTwistedBernoulli_eval_zero_one (by decide) (by decide),
    twistedBernoulliZero_one_two_one]; norm_num

private lemma periodicTwistedBernoulli_two_two_one_zero :
    periodicTwistedBernoulli 2 2 1 0 = 1 / 4 := by
  rw [periodicTwistedBernoulli_eval_zero_eq_twistedBernoulli_one (by decide) (by decide),
    twistedBernoulli_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, bernoulli_two_map_C]
  simp [exp_pi_mul_I_eq_neg_one]; norm_num

private lemma periodicTwistedBernoulli_one_two_one_of_Ioo_left {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : periodicTwistedBernoulli 1 2 1 x = -1 / 2 := by
  rw [periodicTwistedBernoulli_def, Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : Int.fract (x - (0 : ℕ) / (2 : ℕ)) = x := by
    simpa using Int.fract_eq_self.mpr ⟨hx.1.le, by linarith [hx.2]⟩
  have hf1 : Int.fract (x - (1 : ℕ) / (2 : ℕ)) = x + 1 / 2 := by
    have h1 : Int.fract (x - 1 / 2) = Int.fract ((x - 1 / 2) + (1 : ℤ)) := by
      rw [Int.fract_add_intCast]
    have h2 : Int.fract ((x - 1 / 2) + (1 : ℤ)) = x + 1 / 2 := by
      rw [Int.cast_one, show x - 1 / 2 + 1 = x + 1 / 2 by ring]
      exact Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa using h1.trans h2
  rw [hf0, hf1]; simp [bernoulliFun, Polynomial.bernoulli_one, exp_pi_mul_I_eq_neg_one]; ring

private lemma periodicTwistedBernoulli_one_two_one_of_Ioo_right {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) : periodicTwistedBernoulli 1 2 1 x = 1 / 2 := by
  rw [periodicTwistedBernoulli_def, Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : Int.fract (x - (0 : ℕ) / (2 : ℕ)) = x := by
    simpa using Int.fract_eq_self.mpr ⟨by linarith [hx.1], hx.2⟩
  have hf1 : Int.fract (x - (1 : ℕ) / (2 : ℕ)) = x - 1 / 2 := by
    rw [Nat.cast_one, Nat.cast_ofNat]
    exact Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hf0, hf1]; simp [bernoulliFun, Polynomial.bernoulli_one, exp_pi_mul_I_eq_neg_one]

private lemma periodicTwistedBernoulli_one_two_one_shift_eq (x : ℝ) :
    periodicTwistedBernoulli 1 2 1 x = periodicTwistedBernoulli 1 2 1 (x - 1) := by
  have h := periodicTwistedBernoulli_add_one 1 2 1 (x - 1); rw [sub_add_cancel] at h; exact h

private lemma iteratedDerivWithin_ofReal_pow (p : ℕ) {a b : ℝ} (hab : a < b) :
    Set.EqOn (iteratedDerivWithin 1 (fun x : ℝ ↦ (x : ℂ) ^ p) (Set.Icc a b))
      (fun x ↦ (p : ℂ) * (x : ℂ) ^ (p - 1)) (Set.Icc a b) := fun x hx ↦ by
  rw [iteratedDerivWithin_one]
  have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ p) ((p : ℂ) * (x : ℂ) ^ (p - 1)) x := by
    convert ((hasDerivAt_id' x).ofReal_comp.pow p) using 1; simp
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private lemma integral_one_two_one_mul_pow_three_piece (c d : ℝ) (hcd : c ≤ d) (s : ℂ)
    (hs : ∀ x ∈ Set.Ioo c d, periodicTwistedBernoulli 1 2 1 x = s) :
    IntervalIntegrable (fun x ↦ periodicTwistedBernoulli 1 2 1 x * (4 * (x : ℂ) ^ 3))
      volume c d ∧ (∫ x in c..d, periodicTwistedBernoulli 1 2 1 x * (4 * (x : ℂ) ^ 3)) =
        s * ((d : ℂ) ^ 4 - (c : ℂ) ^ 4) := by
  have hcon : ∀ x ∈ Set.Ioo c d, periodicTwistedBernoulli 1 2 1 x * (4 * (x : ℂ) ^ 3) =
      (4 * s) * (x : ℂ) ^ 3 := fun x hx ↦ by rw [hs x hx]; ring
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
    have h0 := ((by fun_prop : Continuous fun x : ℝ ↦ (4 * s) * (x : ℂ) ^ 3).intervalIntegrable
      (μ := volume) c d).def'
    rw [Set.uIoc_of_le hcd] at h0
    exact (h0.mono_set Set.Ioo_subset_Ioc_self).congr_fun
      (fun x hx ↦ (hcon x hx).symm) measurableSet_Ioo
  · have hpow : (∫ x in c..d, (x : ℂ) ^ 3) = ((d : ℂ) ^ 4 - (c : ℂ) ^ 4) / 4 := by
      rw [integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (t : ℂ) ^ 4 / 4)
        (f' := fun x ↦ (x : ℂ) ^ 3) (fun x _ ↦ by
          convert (((hasDerivAt_id' x).ofReal_comp.pow 4).div_const (4 : ℂ)) using 1; norm_num)
        ((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 3).intervalIntegrable c d)]; ring
    rw [integral_congr_Ioo_of_le hcd hcon, intervalIntegral.integral_const_mul, hpow]; ring

private lemma integral_periodicTwistedBernoulli_one_two_one_mul_pow_three :
    (∫ x in (0 : ℝ)..2, periodicTwistedBernoulli 1 2 1 x * (4 * (x : ℂ) ^ 3)) = 31 / 8 := by
  have h0 := integral_one_two_one_mul_pow_three_piece 0 (1 / 2) (by norm_num) (-1 / 2)
    fun _ hx ↦ periodicTwistedBernoulli_one_two_one_of_Ioo_left hx
  have h1 := integral_one_two_one_mul_pow_three_piece (1 / 2) 1 (by norm_num) (1 / 2)
    fun _ hx ↦ periodicTwistedBernoulli_one_two_one_of_Ioo_right hx
  have h2 := integral_one_two_one_mul_pow_three_piece 1 (3 / 2) (by norm_num) (-1 / 2)
    fun x hx ↦ by rw [periodicTwistedBernoulli_one_two_one_shift_eq]
                  exact periodicTwistedBernoulli_one_two_one_of_Ioo_left
                    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h3 := integral_one_two_one_mul_pow_three_piece (3 / 2) 2 (by norm_num) (1 / 2)
    fun x hx ↦ by rw [periodicTwistedBernoulli_one_two_one_shift_eq]
                  exact periodicTwistedBernoulli_one_two_one_of_Ioo_right
                    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← integral_add_adjacent_intervals (h0.1.trans h1.1) (h2.1.trans h3.1),
    ← integral_add_adjacent_intervals h0.1 h1.1, ← integral_add_adjacent_intervals h2.1 h3.1,
    h0.2, h1.2, h2.2, h3.2]; norm_num

private lemma integral_one_two_one_const_piece (c d : ℝ) (hcd : c ≤ d) (s : ℂ)
    (hs : ∀ x ∈ Set.Ioo c d, periodicTwistedBernoulli 1 2 1 x = s) :
    IntervalIntegrable (fun x ↦ periodicTwistedBernoulli 1 2 1 x * (1 : ℂ)) volume c d ∧
      (∫ x in c..d, periodicTwistedBernoulli 1 2 1 x * (1 : ℂ)) = ((d - c : ℝ) : ℂ) * s := by
  have hcon : ∀ x ∈ Set.Ioo c d, periodicTwistedBernoulli 1 2 1 x * (1 : ℂ) = s :=
    fun x hx ↦ by rw [hs x hx, mul_one]
  refine ⟨?_, by rw [integral_congr_Ioo_of_le hcd hcon, intervalIntegral.integral_const,
    Complex.real_smul]⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
  have h0 := ((continuous_const (y := s)).intervalIntegrable (μ := volume) c d).def'
  rw [Set.uIoc_of_le hcd] at h0
  exact (h0.mono_set Set.Ioo_subset_Ioc_self).congr_fun
    (fun x hx ↦ (hcon x hx).symm) measurableSet_Ioo

private lemma integral_periodicTwistedBernoulli_one_two_one_zero_one_const :
    (∫ x in (0 : ℝ)..1, periodicTwistedBernoulli 1 2 1 x * (1 : ℂ)) = 0 := by
  have h0 := integral_one_two_one_const_piece 0 (1 / 2) (by norm_num) (-1 / 2)
    fun _ hx ↦ periodicTwistedBernoulli_one_two_one_of_Ioo_left hx
  have h1 := integral_one_two_one_const_piece (1 / 2) 1 (by norm_num) (1 / 2)
    fun _ hx ↦ periodicTwistedBernoulli_one_two_one_of_Ioo_right hx
  rw [← integral_add_adjacent_intervals h0.1 h1.1, h0.2, h1.2]; norm_num

/-- Counterexample to the upper index and $l = 1$ boundary value in the unamended twisted
Euler–Maclaurin summation formula (`f` form): for $q = 1$, $k = 2$, $a = 1$, $m = 0$, $n = 1$,
and $f(x) = x$, the true sum over $r \in [0, 1) \cap \mathbb{Z}$ equals $1/2$, matching
`theorem2_f` (with boundary term $\widetilde{C}_{1,2}(0; 1)(-1)(1 - 0) = 1/2$ and integral
remainder $0$), whereas summing over $r \in [0, 1] \cap \mathbb{Z}$ gives $1 \ne 1/2$ and
substituting $C_{1,2}(1) = 1/2$ in the boundary term gives $-1/2 \ne 1/2$. -/
theorem erratum_theorem2_upper_bound_and_boundary :
    let f : ℝ → ℂ := fun x ↦ (x : ℂ)
    ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) 1) ∧
    (∑ r ∈ Finset.Ico (0 : ℤ) 1, ∑ l ∈ Finset.Icc (1 : ℕ) 2,
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (l : ℂ) / 2) *
        f ((r : ℝ) + (l : ℝ) / 2)) = 1 / 2 ∧
    (∑ r ∈ Finset.Icc (0 : ℤ) 1, ∑ l ∈ Finset.Icc (1 : ℕ) 2,
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (l : ℂ) / 2) *
        f ((r : ℝ) + (l : ℝ) / 2)) = 1 ∧
    (twistedBernoulliZero 1 2 1 * (-1 : ℂ) ^ 1 / ((1 : ℕ).factorial : ℂ) *
        (iteratedDerivWithin 0 f (Set.Icc (0 : ℝ) 1) 1 -
         iteratedDerivWithin 0 f (Set.Icc (0 : ℝ) 1) 0) +
      (-1 : ℂ) ^ (1 + 1) / ((1 : ℕ).factorial : ℂ) *
        ∫ x in (0 : ℝ)..1,
          periodicTwistedBernoulli 1 2 1 x *
            iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) 1) x) = -1 / 2 := by
  intro f
  refine ⟨(Complex.ofRealCLM.contDiff.comp contDiff_id).contDiffOn, ?_, ?_, ?_⟩
  · rw [show Finset.Ico (0 : ℤ) 1 = {0} by decide, Finset.sum_singleton,
      show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [f]; norm_num [exp_pi_mul_I_eq_neg_one]
  · rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide, Finset.sum_pair (by decide),
      show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [f]; norm_num [exp_pi_mul_I_eq_neg_one]
  · have hderiv1 : Set.EqOn (iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) 1)) (fun _ ↦ (1 : ℂ))
        (Set.Icc (0 : ℝ) 1) := by simpa [f] using iteratedDerivWithin_ofReal_pow 1 zero_lt_one
    rw [integral_congr (g := fun x ↦ periodicTwistedBernoulli 1 2 1 x * (1 : ℂ)) fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx; rw [hderiv1 hx],
      integral_periodicTwistedBernoulli_one_two_one_zero_one_const,
      twistedBernoulliZero_one_two_one, iteratedDerivWithin_zero]; simp [f]; norm_num

/-- Higher-order boundary counterexample for twisted Euler–Maclaurin summation:
for $q = 2$, $k = 2$, $a = 1$, $m = 0$, $n = 1$, and $f(x) = x^2$, the $l = 2$ periodic coefficient
is $\widetilde{C}_{2,2}(0; 1) = 1/4$ whereas $C_{2,2}(1) = -3/4$, the $q = 2$ integral remainder
vanishes, and the full unamended RHS (using $C_{l,2}(1)$ plus the $q = 2$ remainder) equals
$-5/4 \ne 3/4$. -/
theorem erratum_theorem2_higher_boundary :
    let f : ℝ → ℂ := fun x ↦ (x : ℂ) ^ 2
    let I01 : Set ℝ := Set.Icc (0 : ℝ) 1
    let lhs : ℂ := ∑ r ∈ Finset.Ico (0 : ℤ) 1, ∑ l ∈ Finset.Icc (1 : ℕ) 2,
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (l : ℂ) / 2) * f ((r : ℝ) + (l : ℝ) / 2)
    let rem : ℂ := (-1 : ℂ) ^ (2 + 1) / ((2 : ℕ).factorial : ℂ) *
      ∫ x in (0 : ℝ)..1, periodicTwistedBernoulli 2 2 1 x * iteratedDerivWithin 2 f I01 x
    let litRhs : ℂ := (∑ l ∈ Finset.Icc (1 : ℕ) 2, twistedBernoulliZero l 2 1 * (-1 : ℂ) ^ l /
      (l.factorial : ℂ) * (iteratedDerivWithin (l - 1) f I01 1 -
        iteratedDerivWithin (l - 1) f I01 0)) + rem
    ContDiffOn ℝ 2 f I01 ∧ lhs = 3 / 4 ∧ periodicTwistedBernoulli 2 2 1 0 = 1 / 4 ∧
      twistedBernoulliZero 2 2 1 = -3 / 4 ∧ rem = 0 ∧ litRhs = -5 / 4 ∧ lhs ≠ litRhs := by
  intro f I01 lhs rem litRhs
  have hcd : ContDiffOn ℝ 2 f I01 :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow 2).contDiffOn
  have hlhs : lhs = 3 / 4 := by
    dsimp only [lhs]
    rw [show Finset.Ico (0 : ℤ) 1 = {0} by decide, Finset.sum_singleton,
      show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [f]; norm_num [exp_pi_mul_I_eq_neg_one]
  have hd1 := iteratedDerivWithin_ofReal_pow 2 zero_lt_one
  have hrem : rem = 0 := by
    have hthm := theorem2_f (q := 2) (k := 2) (by decide) (by decide) (m := 0) (n := 1) (by decide)
      (a := 1) (by decide) (by simpa [I01] using hcd)
    simp only [Int.cast_zero, Int.cast_one, Nat.cast_ofNat] at hthm
    rw [show (∑ r ∈ Finset.Ico (0 : ℤ) 1, ∑ l ∈ Finset.Icc (1 : ℕ) 2,
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (l : ℂ) / 2) *
        f ((r : ℝ) + (l : ℝ) / 2)) = 3 / 4 from hlhs,
      show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hthm
    simp only [Nat.sub_self, iteratedDerivWithin_zero,
      periodicTwistedBernoulli_one_two_one_zero, periodicTwistedBernoulli_two_two_one_zero] at hthm
    rw [show (2 - 1 : ℕ) = 1 from rfl, hd1 (by norm_num), hd1 (by norm_num)] at hthm
    have hrem' := eq_sub_of_add_eq' hthm.symm
    have hrem0 : rem = 3 / 4 - (-(-1 / 2 : ℂ) + 4⁻¹) := by
      dsimp only [rem, I01]; simpa [f] using hrem'
    rw [hrem0]; norm_num
  have hlit : litRhs = -5 / 4 := by
    dsimp only [litRhs]; rw [hrem, add_zero, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp only [Nat.sub_self, iteratedDerivWithin_zero, twistedBernoulliZero_one_two_one,
      twistedBernoulliZero_two_two_one]
    rw [show (2 - 1 : ℕ) = 1 from rfl, hd1 (by norm_num), hd1 (by norm_num)]; simp [f]; norm_num
  exact ⟨hcd, hlhs, periodicTwistedBernoulli_two_two_one_zero, twistedBernoulliZero_two_two_one,
    hrem, hlit, by rw [hlhs, hlit]; norm_num⟩

/-- Counterexample to the boundary value and remainder scaling ($k^q$ vs $k^{q-1}$ and argument
$x$ vs $x/k$) in the unamended scaled twisted Euler–Maclaurin formula (`g` form), for $q = 1$,
$k = 2$, $a = 1$, $m = 0$, $n = 1$:
- For $g_1(x) = x$, the exact sum is $1$, the unamended remainder is $0$, and the full unamended
  RHS is $-1 \ne 1$.
- For $g_2(x) = x^4$, the exact sum is $15$, the repaired remainder is $7$ (with boundary $8$),
  whereas the unamended remainder is $31/4$, giving full unamended RHS $-8 + 31/4 = -1/4 \ne 15$
  and boundary-repaired unamended-remainder RHS $8 + 31/4 = 63/4 \ne 15$. -/
theorem erratum_theorem2_part2_scale :
    let g₁ : ℝ → ℂ := fun x ↦ (x : ℂ); let g₂ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ 4
    let I02 : Set ℝ := Set.Icc ((0 * 2 : ℤ) : ℝ) ((1 * 2 : ℤ) : ℝ)
    let sum₁ : ℂ := ∑ r ∈ Finset.Ioc (0 * (2 : ℤ)) (1 * 2),
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (r : ℂ) / 2) * g₁ (r : ℝ)
    let litRem₁ : ℂ := (-1 : ℂ) ^ (1 + 1) * (2 : ℂ) ^ 1 / ((1 : ℕ).factorial : ℂ) *
      ∫ x in ((0 * 2 : ℤ) : ℝ)..((1 * 2 : ℤ) : ℝ),
        periodicTwistedBernoulli 1 2 1 x * iteratedDerivWithin 1 g₁ I02 x
    let litRhs₁ : ℂ := twistedBernoulliZero 1 2 1 * (-1 : ℂ) ^ 1 * (2 : ℂ) ^ (1 - 1) /
      ((1 : ℕ).factorial : ℂ) * (g₁ (((1 * 2 : ℤ) : ℝ)) - g₁ (((0 * 2 : ℤ) : ℝ))) + litRem₁
    let sum₂ : ℂ := ∑ r ∈ Finset.Ioc (0 * (2 : ℤ)) (1 * 2),
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (r : ℂ) / 2) * g₂ (r : ℝ)
    let repRem₂ : ℂ := (-1 : ℂ) ^ (1 + 1) * (2 : ℂ) ^ (1 - 1) / ((1 : ℕ).factorial : ℂ) *
      ∫ x in ((0 * 2 : ℤ) : ℝ)..((1 * 2 : ℤ) : ℝ),
        periodicTwistedBernoulli 1 2 1 (x / 2) * iteratedDerivWithin 1 g₂ I02 x
    let litRem₂ : ℂ := (-1 : ℂ) ^ (1 + 1) * (2 : ℂ) ^ 1 / ((1 : ℕ).factorial : ℂ) *
      ∫ x in ((0 * 2 : ℤ) : ℝ)..((1 * 2 : ℤ) : ℝ),
        periodicTwistedBernoulli 1 2 1 x * iteratedDerivWithin 1 g₂ I02 x
    let litRhs₂ : ℂ := twistedBernoulliZero 1 2 1 * (-1 : ℂ) ^ 1 * (2 : ℂ) ^ (1 - 1) /
      ((1 : ℕ).factorial : ℂ) * (g₂ (((1 * 2 : ℤ) : ℝ)) - g₂ (((0 * 2 : ℤ) : ℝ))) + litRem₂
    let repBdryLitRem₂ : ℂ := periodicTwistedBernoulli 1 2 1 0 * (-1 : ℂ) ^ 1 * (2 : ℂ) ^ (1 - 1) /
      ((1 : ℕ).factorial : ℂ) * (g₂ (((1 * 2 : ℤ) : ℝ)) - g₂ (((0 * 2 : ℤ) : ℝ))) + litRem₂
    ContDiffOn ℝ 1 g₁ I02 ∧ sum₁ = 1 ∧ litRem₁ = 0 ∧ litRhs₁ = -1 ∧ sum₁ ≠ litRhs₁ ∧
      ContDiffOn ℝ 1 g₂ I02 ∧ sum₂ = 15 ∧ repRem₂ = 7 ∧ litRem₂ = 31 / 4 ∧
      litRhs₂ = -1 / 4 ∧ repBdryLitRem₂ = 63 / 4 ∧ sum₂ ≠ litRhs₂ ∧ sum₂ ≠ repBdryLitRem₂ := by
  intro g₁ g₂ I02 sum₁ litRem₁ litRhs₁ sum₂ repRem₂ litRem₂ litRhs₂ repBdryLitRem₂
  have hg1_cd : ContDiffOn ℝ 1 g₁ I02 := (Complex.ofRealCLM.contDiff.comp contDiff_id).contDiffOn
  have hg2_cd : ContDiffOn ℝ 1 g₂ I02 :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow 4).contDiffOn
  have hsum1 : sum₁ = 1 := by
    dsimp only [sum₁]
    rw [show Finset.Ioc (0 * (2 : ℤ)) (1 * 2) = {1, 2} by decide,
      Finset.sum_pair (by decide)]; simp [g₁, exp_pi_mul_I_eq_neg_one]; norm_num
  have hrem1 : litRem₁ = 0 := by
    have hd1 : Set.EqOn (iteratedDerivWithin 1 g₁ (Set.Icc (0 : ℝ) 2)) (fun _ ↦ (1 : ℂ))
        (Set.Icc (0 : ℝ) 2) := by
      simpa [g₁] using iteratedDerivWithin_ofReal_pow 1 (by norm_num : (0 : ℝ) < 2)
    have h0 := integral_one_two_one_const_piece 0 (1 / 2) (by norm_num) (-1 / 2)
      fun _ hx ↦ periodicTwistedBernoulli_one_two_one_of_Ioo_left hx
    have h1 := integral_one_two_one_const_piece (1 / 2) 1 (by norm_num) (1 / 2)
      fun _ hx ↦ periodicTwistedBernoulli_one_two_one_of_Ioo_right hx
    have h2 := integral_one_two_one_const_piece 1 (3 / 2) (by norm_num) (-1 / 2) fun x hx ↦ by
      rw [periodicTwistedBernoulli_one_two_one_shift_eq]
      exact periodicTwistedBernoulli_one_two_one_of_Ioo_left
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 := integral_one_two_one_const_piece (3 / 2) 2 (by norm_num) (1 / 2) fun x hx ↦ by
      rw [periodicTwistedBernoulli_one_two_one_shift_eq]
      exact periodicTwistedBernoulli_one_two_one_of_Ioo_right
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hint : (∫ x in (0 : ℝ)..2, periodicTwistedBernoulli 1 2 1 x * (1 : ℂ)) = 0 := by
      rw [← integral_add_adjacent_intervals (h0.1.trans h1.1) (h2.1.trans h3.1),
        ← integral_add_adjacent_intervals h0.1 h1.1, ← integral_add_adjacent_intervals h2.1 h3.1,
        h0.2, h1.2, h2.2, h3.2]; norm_num
    dsimp only [litRem₁, I02]
    rw [show ((0 * 2 : ℤ) : ℝ) = 0 by norm_num, show ((1 * 2 : ℤ) : ℝ) = 2 by norm_num,
      integral_congr (g := fun x ↦ periodicTwistedBernoulli 1 2 1 x * (1 : ℂ)) fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hx; rw [hd1 hx], hint]; simp
  have hlit1 : litRhs₁ = -1 := by
    dsimp only [litRhs₁]; rw [hrem1, twistedBernoulliZero_one_two_one]; simp [g₁]
  have hsum2 : sum₂ = 15 := by
    dsimp only [sum₂]
    rw [show Finset.Ioc (0 * (2 : ℤ)) (1 * 2) = {1, 2} by decide,
      Finset.sum_pair (by decide)]; simp [g₂, exp_pi_mul_I_eq_neg_one]; norm_num
  have hrep2 : repRem₂ = 7 := by
    have hthm := theorem2_g (q := 1) (k := 2) le_rfl (by decide) (m := 0) (n := 1) (by decide)
      (a := 1) (by decide) hg2_cd
    simp only [Nat.cast_ofNat, Int.cast_one, Int.cast_zero, zero_mul, one_mul, Finset.Icc_self,
      Finset.sum_singleton, Nat.sub_self, iteratedDerivWithin_zero,
      periodicTwistedBernoulli_one_two_one_zero] at hthm
    rw [show (∑ r ∈ Finset.Ioc (0 : ℤ) 2, Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) *
      (r : ℂ) / 2) * g₂ (r : ℝ)) = 15 by simpa [sum₂] using hsum2] at hthm
    simp only [g₂, Int.cast_ofNat, Nat.factorial_one, Nat.cast_one, div_one, pow_one, pow_zero,
      mul_one] at hthm
    dsimp only [repRem₂, I02]
    rw [show ((0 * 2 : ℤ) : ℝ) = 0 by norm_num, show ((1 * 2 : ℤ) : ℝ) = 2 by norm_num,
      show ((-1 : ℂ) ^ (1 + 1) * (2 : ℂ) ^ (1 - 1) / ((1 : ℕ).factorial : ℂ) * ∫ x in (0 : ℝ)..2,
        periodicTwistedBernoulli 1 2 1 (x / 2) * iteratedDerivWithin 1 g₂ (Set.Icc (0 : ℝ) 2) x) =
          15 - (-1 / 2 : ℂ) * (-1) * ((2 : ℝ) ^ 4 - (0 : ℝ) ^ 4) by
      simpa using (eq_sub_of_add_eq' hthm.symm)]; norm_num
  have hlitrem2 : litRem₂ = 31 / 4 := by
    have hg2_deriv := iteratedDerivWithin_ofReal_pow 4 (by norm_num : (0 : ℝ) < 2)
    dsimp only [litRem₂, I02]
    rw [show ((0 * 2 : ℤ) : ℝ) = 0 by norm_num, show ((1 * 2 : ℤ) : ℝ) = 2 by norm_num,
      integral_congr (g := fun x ↦ periodicTwistedBernoulli 1 2 1 x * (4 * (x : ℂ) ^ 3)) fun x hx ↦
        by rw [Set.uIcc_of_le (by norm_num)] at hx; rw [hg2_deriv hx]; norm_num,
      integral_periodicTwistedBernoulli_one_two_one_mul_pow_three]; norm_num
  have hlit2 : litRhs₂ = -1 / 4 := by
    dsimp only [litRhs₂]; rw [hlitrem2, twistedBernoulliZero_one_two_one]; simp [g₂]; norm_num
  have hrepb2 : repBdryLitRem₂ = 63 / 4 := by
    dsimp only [repBdryLitRem₂]; rw [hlitrem2, periodicTwistedBernoulli_one_two_one_zero]
    simp [g₂]; norm_num
  exact ⟨hg1_cd, hsum1, hrem1, hlit1, by rw [hsum1, hlit1]; norm_num, hg2_cd, hsum2, hrep2,
    hlitrem2, hlit2, hrepb2, by rw [hsum2, hlit2]; norm_num, by rw [hsum2, hrepb2]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2312_00974
