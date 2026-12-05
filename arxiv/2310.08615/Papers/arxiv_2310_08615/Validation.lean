module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Alternative combinatorial sum
   for the probability mass function of the Poisson distribution of order $k$",
   arXiv:2310.08615, https://arxiv.org/abs/2310.08615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonOrderK
public import Papers.arxiv_2310_08615.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Order-Two Validation of Mane's Combinatorial Sum

Formalizes the order-two ($k = 2$) validation section of S. R. Mane, *"Alternative combinatorial
sum for the probability mass function of the Poisson distribution of order $k$"*
(`arXiv:2310.08615`), under standard Lean axioms.

Specifically, this module defines the closed-form $k = 2$ polynomial `k2ClosedPoly` and evaluated
sum `k2ClosedSum`, bridges them to `ProbabilityTheory.poissonOrderKPoly 2`, `manePoly 2`,
`maneSum 2`, `kwonPhilippouPmf 2`, and `ProbabilityTheory.poissonOrderKMeasure 2`, gives the
explicit polynomials $p_0, \dots, p_8$, and verifies every intermediate step of the eight
explicit validation cases $n = 1, \dots, 8$, including empty summation ranges and binomial-vanishing
subsums.

## Main declarations

- **Closed-form $k = 2$ polynomial & PMF**: `k2ClosedPoly`, `k2ClosedPoly_def`, `k2ClosedSum`,
  `k2ClosedSum_def`, `k2ClosedPoly_eval`, `k2ClosedPoly_eq_poissonOrderKPoly`,
  `k2ClosedPoly_eq_manePoly`, `k2ClosedPoly_eq_kmPoly`, `k2ClosedSum_eq_maneSum`,
  `k2ClosedSum_eq_kmSum`, `k2ClosedSum_last_denom_eq`,
  `poissonOrderKMeasure_two_real_singleton`, `kwonPhilippouPmf_two_eq_exp_mul_k2ClosedSum`,
  `kwonPhilippouPmf_two_eq_exp_mul_k2ClosedSum_pos`.
- **Explicit polynomials $p_0, \dots, p_8$**: `k2ClosedSum_zero`–`k2ClosedSum_eight`,
  `k2ClosedSum_eval_zero`–`k2ClosedSum_eval_eight`.
- **Validation Cases 1–8**: `validation_case3_inner_one_eq_zero`,
  `validation_case5_inner_two_eq_zero`, `validation_case6_inner_two_eq_zero`,
  `validation_case7_inner_two_eq_zero`, `validation_case7_inner_three_eq_zero`,
  `validation_case8_inner_two_eq`, `validation_case8_inner_three_eq_zero`,
  `validation_case1`–`validation_case8`.
- **Order-two PMF consistency checks**: `kwonPhilippouPmf_two_pos`,
  `poissonOrderKMeasure_two_eval_zero`–`poissonOrderKMeasure_two_eval_eight`,
  `poissonOrderKMeasure_two_unit_rate_checks`.

## Source correspondence (`main.tex`)

- `eq:pmf_k2`: `k2ClosedPoly`, `k2ClosedSum`, `k2ClosedPoly_eq_poissonOrderKPoly`,
  `k2ClosedSum_eq_maneSum`, `k2ClosedSum_last_denom_eq`,
  `kwonPhilippouPmf_two_eq_exp_mul_k2ClosedSum`.
- `eq:poly_k2`: `k2ClosedSum_zero`–`k2ClosedSum_eight`,
  `k2ClosedSum_eval_zero`–`k2ClosedSum_eval_eight`.
- Cases $n = 1, \dots, 8$: `validation_case1`–`validation_case8` and the auxiliary inner-sum
  vanishing lemmas `validation_case3_inner_one_eq_zero`, `validation_case5_inner_two_eq_zero`,
  `validation_case6_inner_two_eq_zero`, `validation_case7_inner_two_eq_zero`,
  `validation_case7_inner_three_eq_zero`, `validation_case8_inner_two_eq`,
  `validation_case8_inner_three_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2310_08615

/-! ### Closed-Form $k = 2$ Polynomial, Sum, and PMF Bridges -/

/-- Closed-form polynomial for the Poisson distribution of order `2` at index `n`. -/
def k2ClosedPoly (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    Polynomial.C ((1 : ℝ) / (((n - 2 * j).factorial : ℝ) * (j.factorial : ℝ))) *
      Polynomial.X ^ (n - j)

/-- Definitional unfolding of `k2ClosedPoly`. -/
theorem k2ClosedPoly_def (n : ℕ) :
    k2ClosedPoly n = ∑ j ∈ Finset.range (n / 2 + 1),
      Polynomial.C ((1 : ℝ) / (((n - 2 * j).factorial : ℝ) * (j.factorial : ℝ))) *
        Polynomial.X ^ (n - j) := rfl

/-- Closed-form evaluated sum for the Poisson distribution of order `2` at index `n` and `lam`. -/
def k2ClosedSum (n : ℕ) (lam : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    lam ^ (n - j) / (((n - 2 * j).factorial : ℝ) * (j.factorial : ℝ))

/-- Definitional unfolding of `k2ClosedSum`. -/
theorem k2ClosedSum_def (n : ℕ) (lam : ℝ) :
    k2ClosedSum n lam = ∑ j ∈ Finset.range (n / 2 + 1),
      lam ^ (n - j) / (((n - 2 * j).factorial : ℝ) * (j.factorial : ℝ)) := rfl

/-- Evaluation of `k2ClosedPoly n` at `lam : ℝ` equals `k2ClosedSum n lam`. -/
@[simp, grind =]
theorem k2ClosedPoly_eval (n : ℕ) (lam : ℝ) :
    (k2ClosedPoly n).eval lam = k2ClosedSum n lam := by
  rw [k2ClosedPoly_def, k2ClosedSum_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_div, inv_mul_eq_div]

/-- `k2ClosedPoly n` coincides with `ProbabilityTheory.poissonOrderKPoly 2 n`. -/
theorem k2ClosedPoly_eq_poissonOrderKPoly (n : ℕ) :
    k2ClosedPoly n = ProbabilityTheory.poissonOrderKPoly 2 n := by
  rw [k2ClosedPoly_def, poissonOrderKPoly_two_eq]

/-- `k2ClosedPoly n` coincides with `manePoly 2 n`. -/
theorem k2ClosedPoly_eq_manePoly (n : ℕ) : k2ClosedPoly n = manePoly 2 n := by
  rw [k2ClosedPoly_eq_poissonOrderKPoly, manePoly_eq_poissonOrderKPoly 2 n (by omega)]

/-- `k2ClosedPoly n` coincides with `kmPoly 2 n`. -/
theorem k2ClosedPoly_eq_kmPoly (n : ℕ) : k2ClosedPoly n = kmPoly 2 n := by
  rw [k2ClosedPoly_eq_poissonOrderKPoly, kmPoly_eq_poissonOrderKPoly 2 n]

/-- `k2ClosedSum n lam` coincides with `maneSum 2 n lam`. -/
theorem k2ClosedSum_eq_maneSum (n : ℕ) (lam : ℝ) : k2ClosedSum n lam = maneSum 2 n lam := by
  rw [← k2ClosedPoly_eval, k2ClosedPoly_eq_manePoly, manePoly_eval]

/-- `k2ClosedSum n lam` coincides with `kmSum 2 n lam`. -/
theorem k2ClosedSum_eq_kmSum (n : ℕ) (lam : ℝ) : k2ClosedSum n lam = kmSum 2 n lam := by
  rw [← k2ClosedPoly_eval, k2ClosedPoly_eq_kmPoly, kmPoly_eval]

/-- The final factorial factor `(n - 2 * (n / 2))!` in the last term of `k2ClosedSum` is `1`. -/
theorem k2ClosedSum_last_denom_eq (n : ℕ) :
    ((n - 2 * (n / 2)).factorial : ℝ) = 1 := by
  have hle : n - 2 * (n / 2) ≤ 1 := by omega
  interval_cases h : n - 2 * (n / 2) <;> simp

/-- Measure-singleton PMF formula for the Poisson distribution of order `2` via `k2ClosedSum`. -/
theorem poissonOrderKMeasure_two_real_singleton (r : ℝ≥0) (n : ℕ) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {n} =
      Real.exp (-2 * (r : ℝ)) * k2ClosedSum n (r : ℝ) := by
  rw [ProbabilityTheory.poissonOrderKMeasure_real_singleton, ← k2ClosedPoly_eq_poissonOrderKPoly,
    k2ClosedPoly_eval]
  norm_num

/-- PMF formula `kwonPhilippouPmf 2 r n = exp (-2 * r) * k2ClosedSum n r` for `r : ℝ≥0`. -/
theorem kwonPhilippouPmf_two_eq_exp_mul_k2ClosedSum (r : ℝ≥0) (n : ℕ) :
    kwonPhilippouPmf 2 r n = Real.exp (-2 * (r : ℝ)) * k2ClosedSum n (r : ℝ) := by
  rw [kwonPhilippouPmf_def, poissonOrderKMeasure_two_real_singleton]

/-- PMF formula for order `2` and positive real rate `lam`. -/
theorem kwonPhilippouPmf_two_eq_exp_mul_k2ClosedSum_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    kwonPhilippouPmf 2 lam.toNNReal n = Real.exp (-2 * lam) * k2ClosedSum n lam := by
  rw [kwonPhilippouPmf_two_eq_exp_mul_k2ClosedSum, Real.coe_toNNReal lam hlam.le]

/-! ### Explicit Polynomials $p_0, \dots, p_8$ -/

private lemma k2ClosedSum_eval_via_manePoly (n : ℕ) (lam : ℝ) :
    k2ClosedSum n lam = (manePoly 2 n).eval lam := by
  rw [← k2ClosedPoly_eval, k2ClosedPoly_eq_manePoly]

/-- Explicit $k = 2$ polynomial at $n = 0$: $p_0 = 1$. -/
theorem k2ClosedSum_zero (lam : ℝ) : k2ClosedSum 0 lam = 1 := by
  rw [k2ClosedSum_def]; simp

/-- Explicit $k = 2$ polynomial at $n = 1$: $p_1 = \lambda$. -/
theorem k2ClosedSum_one (lam : ℝ) : k2ClosedSum 1 lam = lam := by
  rw [k2ClosedSum_def]; simp

/-- Explicit $k = 2$ factorial sum at $n = 2$. -/
theorem k2ClosedSum_two (lam : ℝ) :
    k2ClosedSum 2 lam =
      lam ^ 2 / (Nat.factorial 2 : ℝ) + lam / ((Nat.factorial 0 : ℝ) * (Nat.factorial 1 : ℝ)) := by
  rw [k2ClosedSum_def, show 2 / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Explicit $k = 2$ factorial sum at $n = 3$. -/
theorem k2ClosedSum_three (lam : ℝ) :
    k2ClosedSum 3 lam =
      lam ^ 3 / (Nat.factorial 3 : ℝ) +
        lam ^ 2 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 1 : ℝ)) := by
  rw [k2ClosedSum_def, show 3 / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Explicit $k = 2$ factorial sum at $n = 4$. -/
theorem k2ClosedSum_four (lam : ℝ) :
    k2ClosedSum 4 lam =
      lam ^ 4 / (Nat.factorial 4 : ℝ) +
        lam ^ 3 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 2 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 2 : ℝ)) := by
  rw [k2ClosedSum_def, show 4 / 2 + 1 = 3 by rfl]
  simp [Finset.sum_range_succ, add_assoc]

/-- Explicit $k = 2$ factorial sum at $n = 5$. -/
theorem k2ClosedSum_five (lam : ℝ) :
    k2ClosedSum 5 lam =
      lam ^ 5 / (Nat.factorial 5 : ℝ) +
        lam ^ 4 / ((Nat.factorial 3 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 3 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 2 : ℝ)) := by
  rw [k2ClosedSum_def, show 5 / 2 + 1 = 3 by rfl]
  simp [Finset.sum_range_succ, add_assoc]

/-- Explicit $k = 2$ factorial sum at $n = 6$. -/
theorem k2ClosedSum_six (lam : ℝ) :
    k2ClosedSum 6 lam =
      lam ^ 6 / (Nat.factorial 6 : ℝ) +
        lam ^ 5 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 3 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 3 : ℝ)) := by
  rw [k2ClosedSum_def, show 6 / 2 + 1 = 4 by rfl]
  simp [Finset.sum_range_succ, add_assoc]

/-- Explicit $k = 2$ factorial sum at $n = 7$. -/
theorem k2ClosedSum_seven (lam : ℝ) :
    k2ClosedSum 7 lam =
      lam ^ 7 / (Nat.factorial 7 : ℝ) +
        lam ^ 6 / ((Nat.factorial 5 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 3 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 3 : ℝ)) := by
  rw [k2ClosedSum_def, show 7 / 2 + 1 = 4 by rfl]
  simp [Finset.sum_range_succ, add_assoc]

/-- Explicit $k = 2$ factorial sum at $n = 8$. -/
theorem k2ClosedSum_eight (lam : ℝ) :
    k2ClosedSum 8 lam =
      lam ^ 8 / (Nat.factorial 8 : ℝ) +
        lam ^ 7 / ((Nat.factorial 6 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 6 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 4 : ℝ)) := by
  rw [k2ClosedSum_def, show 8 / 2 + 1 = 5 by rfl]
  simp [Finset.sum_range_succ, add_assoc]

/-- Simplified polynomial evaluation of `k2ClosedSum 0`. -/
theorem k2ClosedSum_eval_zero (lam : ℝ) : k2ClosedSum 0 lam = 1 := k2ClosedSum_zero lam

/-- Simplified polynomial evaluation of `k2ClosedSum 1`. -/
theorem k2ClosedSum_eval_one (lam : ℝ) : k2ClosedSum 1 lam = lam := k2ClosedSum_one lam

/-- Simplified polynomial evaluation of `k2ClosedSum 2`. -/
theorem k2ClosedSum_eval_two (lam : ℝ) : k2ClosedSum 2 lam = 1 / 2 * lam ^ 2 + lam := by
  rw [k2ClosedSum_eval_via_manePoly, manePoly_two_two]; simp

/-- Simplified polynomial evaluation of `k2ClosedSum 3`. -/
theorem k2ClosedSum_eval_three (lam : ℝ) :
    k2ClosedSum 3 lam = 1 / 6 * lam ^ 3 + lam ^ 2 := by
  rw [k2ClosedSum_eval_via_manePoly, manePoly_two_three]; simp

/-- Simplified polynomial evaluation of `k2ClosedSum 4`. -/
theorem k2ClosedSum_eval_four (lam : ℝ) :
    k2ClosedSum 4 lam = 1 / 24 * lam ^ 4 + 1 / 2 * lam ^ 3 + 1 / 2 * lam ^ 2 := by
  rw [k2ClosedSum_eval_via_manePoly, manePoly_two_four]; simp

/-- Simplified polynomial evaluation of `k2ClosedSum 5`. -/
theorem k2ClosedSum_eval_five (lam : ℝ) :
    k2ClosedSum 5 lam = 1 / 120 * lam ^ 5 + 1 / 6 * lam ^ 4 + 1 / 2 * lam ^ 3 := by
  rw [k2ClosedSum_eval_via_manePoly, manePoly_two_five]; simp

/-- Simplified polynomial evaluation of `k2ClosedSum 6`. -/
theorem k2ClosedSum_eval_six (lam : ℝ) :
    k2ClosedSum 6 lam =
      1 / 720 * lam ^ 6 + 1 / 24 * lam ^ 5 + 1 / 4 * lam ^ 4 + 1 / 6 * lam ^ 3 := by
  rw [k2ClosedSum_eval_via_manePoly, manePoly_two_six]; simp

/-- Simplified polynomial evaluation of `k2ClosedSum 7`. -/
theorem k2ClosedSum_eval_seven (lam : ℝ) :
    k2ClosedSum 7 lam =
      1 / 5040 * lam ^ 7 + 1 / 120 * lam ^ 6 + 1 / 12 * lam ^ 5 + 1 / 6 * lam ^ 4 := by
  rw [k2ClosedSum_eval_via_manePoly, manePoly_two_seven]; simp

/-- Simplified polynomial evaluation of `k2ClosedSum 8`. -/
theorem k2ClosedSum_eval_eight (lam : ℝ) :
    k2ClosedSum 8 lam =
      1 / 40320 * lam ^ 8 + 1 / 720 * lam ^ 7 + 1 / 48 * lam ^ 6 +
        1 / 12 * lam ^ 5 + 1 / 24 * lam ^ 4 := by
  rw [k2ClosedSum_eval_via_manePoly, manePoly_two_eight]; simp

/-! ### Private Summation Expansion & Vanishing Helpers -/

private lemma sum_Icc_of_lt {a b : ℕ} (h : b < a) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a b, f j = 0 := by
  rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

private lemma sum_Icc_one (a : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Finset.Icc a a, f j = f a := by
  rw [Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_two (a : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a (a + 1), f j = f a + f (a + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one]

private lemma sum_Icc_three (a : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a (a + 2), f j = f a + f (a + 1) + f (a + 2) := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_two]

private lemma sum_Icc_four (a : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a (a + 3), f j = f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_three]

private lemma sum_Icc_five (a : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a (a + 4), f j = f a + f (a + 1) + f (a + 2) + f (a + 3) + f (a + 4) := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_four]

private lemma sum_Icc_choose_eq_zero {a b m d : ℕ} (h : ∀ j ∈ Finset.Icc a b, m < j + d)
    (lam : ℝ) :
    ∑ j ∈ Finset.Icc a b, ((m.choose (j + d) : ℝ) * (lam ^ j / (j.factorial : ℝ))) = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Nat.choose_eq_zero_of_lt (h j hj), Nat.cast_zero, zero_mul]

private lemma maneSum_two_block_eq (n r m : ℕ) (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (hn : n = r * 2 + m) (lam : ℝ) :
    maneSum 2 n lam =
      (∑ j ∈ Finset.Icc (r + 1) n,
          ((n - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (r + 1 - i) (n - 1 - 2 * i),
            ((n - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) := by
  rw [maneSum_of_block hr hm1 hm2 hn lam]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_comm i 2]
  rw [show Finset.Icc (r + 1 - i) (n - 2 * i - 1) = Finset.Icc (r + 1 - i) (n - 1 - 2 * i) by
    rw [Nat.sub_right_comm]]

/-! ### Validation Cases 1–8 ($k = 2$, $n = 1, \dots, 8$) -/

/-- Case $n = 1$ validation of Mane's combinatorial sum for $k = 2$. -/
theorem validation_case1 (lam : ℝ) :
    maneSum 2 1 lam =
      ∑ j ∈ Finset.Icc 1 1, ((1 - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    (∑ j ∈ Finset.Icc 1 1, ((1 - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      lam ∧
    lam = k2ClosedSum 1 lam := by
  refine ⟨maneSum_of_le (by omega) (by omega) lam, ?_, (k2ClosedSum_one lam).symm⟩
  rw [sum_Icc_one]; simp

/-- Case $n = 2$ validation of Mane's combinatorial sum for $k = 2$. -/
theorem validation_case2 (lam : ℝ) :
    maneSum 2 2 lam =
      ∑ j ∈ Finset.Icc 1 2, ((2 - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    (∑ j ∈ Finset.Icc 1 2, ((2 - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      (Nat.choose 1 0 : ℝ) * lam +
        (Nat.choose 1 1 : ℝ) * (lam ^ 2 / (Nat.factorial 2 : ℝ)) ∧
    (Nat.choose 1 0 : ℝ) * lam + (Nat.choose 1 1 : ℝ) * (lam ^ 2 / (Nat.factorial 2 : ℝ)) =
      lam / ((Nat.factorial 0 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 2 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 0 : ℝ)) ∧
    lam / ((Nat.factorial 0 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 2 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 0 : ℝ)) = k2ClosedSum 2 lam := by
  refine ⟨maneSum_of_le (by omega) (by omega) lam, ?_, ?_, ?_⟩
  · rw [sum_Icc_two]; simp
  · simp [Nat.choose, Nat.factorial]
  · rw [k2ClosedSum_two]; simp; ring

/-- In Case $n = 3$ ($r = 1$), the $i = 1$ inner summation range `Finset.Icc (2 - 1) (2 - 2 * 1)`
is empty, so the subtracted sum vanishes identically. -/
theorem validation_case3_inner_one_eq_zero (lam : ℝ) :
    Finset.Icc (2 - 1) (2 - 2 * 1) = ∅ ∧
    (-1 : ℝ) ^ (1 - 1) * (lam ^ 1 / (Nat.factorial 1 : ℝ)) *
      ∑ j ∈ Finset.Icc (2 - 1) (2 - 2 * 1),
        ((3 - 2 * 1 - 1).choose (j + 1 - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) = 0 := by
  have hempty : Finset.Icc (2 - 1) (2 - 2 * 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
  exact ⟨hempty, by rw [hempty, Finset.sum_empty, mul_zero]⟩

/-- Case $n = 3$ ($r = 1$) validation of Mane's combinatorial sum for $k = 2$. -/
theorem validation_case3 (lam : ℝ) :
    (3 - 1) / 2 = 1 ∧
    maneSum 2 3 lam =
      (∑ j ∈ Finset.Icc 2 3, (Nat.choose 2 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 1, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (2 - i) (2 - 2 * i),
            ((3 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((∑ j ∈ Finset.Icc 2 3, (Nat.choose 2 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 1, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (2 - i) (2 - 2 * i),
            ((3 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      (Nat.choose 2 1 : ℝ) * (lam ^ 2 / (Nat.factorial 2 : ℝ)) +
        (Nat.choose 2 2 : ℝ) * (lam ^ 3 / (Nat.factorial 3 : ℝ)) - 0 ∧
    (Nat.choose 2 1 : ℝ) * (lam ^ 2 / (Nat.factorial 2 : ℝ)) +
        (Nat.choose 2 2 : ℝ) * (lam ^ 3 / (Nat.factorial 3 : ℝ)) - 0 =
      lam ^ 2 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 3 / ((Nat.factorial 3 : ℝ) * (Nat.factorial 0 : ℝ)) ∧
    lam ^ 2 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 3 / ((Nat.factorial 3 : ℝ) * (Nat.factorial 0 : ℝ)) = k2ClosedSum 3 lam := by
  refine ⟨rfl, maneSum_two_block_eq 3 1 1 (by omega) (by omega) (by omega) rfl lam, ?_, ?_, ?_⟩
  · rw [sum_Icc_two, sum_Icc_one, (validation_case3_inner_one_eq_zero lam).2]
  · simp [Nat.choose, Nat.factorial]; ring
  · rw [k2ClosedSum_three]; simp; ring

/-- Case $n = 4$ ($r = 1$) validation of Mane's combinatorial sum for $k = 2$. -/
theorem validation_case4 (lam : ℝ) :
    (4 - 1) / 2 = 1 ∧
    maneSum 2 4 lam =
      (∑ j ∈ Finset.Icc 2 4, (Nat.choose 3 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 1, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (2 - i) (3 - 2 * i),
            ((4 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((∑ j ∈ Finset.Icc 2 4, (Nat.choose 3 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 1, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (2 - i) (3 - 2 * i),
            ((4 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      (Nat.choose 3 1 : ℝ) * (lam ^ 2 / (Nat.factorial 2 : ℝ)) +
        (Nat.choose 3 2 : ℝ) * (lam ^ 3 / (Nat.factorial 3 : ℝ)) +
        (Nat.choose 3 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((Nat.choose 3 1 : ℝ) * (lam ^ 2 / (Nat.factorial 2 : ℝ)) +
        (Nat.choose 3 2 : ℝ) * (lam ^ 3 / (Nat.factorial 3 : ℝ)) +
        (Nat.choose 3 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 j : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      3 * lam ^ 2 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 3 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 0 : ℝ)) - lam ^ 2 ∧
    3 * lam ^ 2 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 3 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 0 : ℝ)) - lam ^ 2 =
      lam ^ 2 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 3 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 0 : ℝ)) ∧
    lam ^ 2 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 3 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 0 : ℝ)) = k2ClosedSum 4 lam := by
  refine ⟨rfl, maneSum_two_block_eq 4 1 2 (by omega) (by omega) (by omega) rfl lam,
    ?_, ?_, ?_, ?_⟩
  · rw [sum_Icc_three, sum_Icc_one]; simp
  · rw [sum_Icc_one]; norm_num [Nat.choose, Nat.factorial]; ring
  · norm_num [Nat.factorial]; ring
  · rw [k2ClosedSum_four]; simp; ring

/-- In Case $n = 5$ ($r = 2$), the $i = 2$ inner summation range `Finset.Icc 1 0` is empty, so
the $i = 2$ subtracted sum vanishes identically. -/
theorem validation_case5_inner_two_eq_zero (lam : ℝ) :
    Finset.Icc 1 0 = ∅ ∧
    (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
      ∑ j ∈ Finset.Icc 1 0, (Nat.choose 0 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) = 0 ∧
    (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
      ∑ j ∈ Finset.Icc 1 0, (Nat.choose 0 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) = 0 := by
  have hempty : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
  exact ⟨hempty, by rw [hempty, Finset.sum_empty, mul_zero],
    by rw [hempty, Finset.sum_empty, mul_zero]⟩

/-- Case $n = 5$ ($r = 2$) validation of Mane's combinatorial sum for $k = 2$. -/
theorem validation_case5 (lam : ℝ) :
    (5 - 1) / 2 = 2 ∧
    maneSum 2 5 lam =
      (∑ j ∈ Finset.Icc 3 5, (Nat.choose 4 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (3 - i) (4 - 2 * i),
            ((5 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((∑ j ∈ Finset.Icc 3 5, (Nat.choose 4 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (3 - i) (4 - 2 * i),
            ((5 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      (Nat.choose 4 2 : ℝ) * (lam ^ 3 / (Nat.factorial 3 : ℝ)) +
        (Nat.choose 4 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) +
        (Nat.choose 4 4 : ℝ) * (lam ^ 5 / (Nat.factorial 5 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 2 2, (Nat.choose 2 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) +
        (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 0, (Nat.choose 0 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((Nat.choose 4 2 : ℝ) * (lam ^ 3 / (Nat.factorial 3 : ℝ)) +
        (Nat.choose 4 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) +
        (Nat.choose 4 4 : ℝ) * (lam ^ 5 / (Nat.factorial 5 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 2 2, (Nat.choose 2 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) +
        (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 0, (Nat.choose 0 j : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      6 * lam ^ 3 / (Nat.factorial 3 : ℝ) + 4 * lam ^ 4 / (Nat.factorial 4 : ℝ) +
        lam ^ 5 / (Nat.factorial 5 : ℝ) - lam ^ 3 / (Nat.factorial 2 : ℝ) ∧
    6 * lam ^ 3 / (Nat.factorial 3 : ℝ) + 4 * lam ^ 4 / (Nat.factorial 4 : ℝ) +
        lam ^ 5 / (Nat.factorial 5 : ℝ) - lam ^ 3 / (Nat.factorial 2 : ℝ) =
      lam ^ 3 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 3 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 5 : ℝ) * (Nat.factorial 0 : ℝ)) ∧
    lam ^ 3 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 3 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 5 : ℝ) * (Nat.factorial 0 : ℝ)) = k2ClosedSum 5 lam := by
  refine ⟨rfl, maneSum_two_block_eq 5 2 1 (by omega) (by omega) (by omega) rfl lam,
    ?_, ?_, ?_, ?_⟩
  · rw [sum_Icc_three, sum_Icc_two, (validation_case5_inner_two_eq_zero lam).2.2,
      Finset.Icc_eq_empty_of_lt (show 4 - 2 * (1 + 1) < 3 - (1 + 1) by omega)]
    simp [add_assoc]
  · rw [sum_Icc_one, sum_Icc_of_lt (by omega)]; norm_num [Nat.choose, Nat.factorial]; ring
  · norm_num [Nat.factorial]; ring
  · rw [k2ClosedSum_five]; simp; ring

/-- In Case $n = 6$ ($r = 2$), the $i = 2$ inner sum over `j ∈ Finset.Icc 1 1` vanishes because
`Nat.choose 1 (j + 1) = 0`. -/
theorem validation_case6_inner_two_eq_zero (lam : ℝ) :
    ∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) = 0 :=
  sum_Icc_choose_eq_zero (fun j hj => by rw [Finset.mem_Icc] at hj; omega) lam

/-- Case $n = 6$ ($r = 2$) validation of Mane's combinatorial sum for $k = 2$. -/
theorem validation_case6 (lam : ℝ) :
    (6 - 1) / 2 = 2 ∧
    maneSum 2 6 lam =
      (∑ j ∈ Finset.Icc 3 6, (Nat.choose 5 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (3 - i) (5 - 2 * i),
            ((6 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((∑ j ∈ Finset.Icc 3 6, (Nat.choose 5 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (3 - i) (5 - 2 * i),
            ((6 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      (Nat.choose 5 2 : ℝ) * (lam ^ 3 / (Nat.factorial 3 : ℝ)) +
        (Nat.choose 5 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) +
        (Nat.choose 5 4 : ℝ) * (lam ^ 5 / (Nat.factorial 5 : ℝ)) +
        (Nat.choose 5 5 : ℝ) * (lam ^ 6 / (Nat.factorial 6 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 2 3, (Nat.choose 3 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) +
        (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((Nat.choose 5 2 : ℝ) * (lam ^ 3 / (Nat.factorial 3 : ℝ)) +
        (Nat.choose 5 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) +
        (Nat.choose 5 4 : ℝ) * (lam ^ 5 / (Nat.factorial 5 : ℝ)) +
        (Nat.choose 5 5 : ℝ) * (lam ^ 6 / (Nat.factorial 6 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 2 3, (Nat.choose 3 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) +
        (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      10 * lam ^ 3 / (Nat.factorial 3 : ℝ) + 10 * lam ^ 4 / (Nat.factorial 4 : ℝ) +
        5 * lam ^ 5 / (Nat.factorial 5 : ℝ) + lam ^ 6 / (Nat.factorial 6 : ℝ) -
        lam * (3 * lam ^ 2 / (Nat.factorial 2 : ℝ) + lam ^ 3 / (Nat.factorial 3 : ℝ)) + 0 ∧
    10 * lam ^ 3 / (Nat.factorial 3 : ℝ) + 10 * lam ^ 4 / (Nat.factorial 4 : ℝ) +
        5 * lam ^ 5 / (Nat.factorial 5 : ℝ) + lam ^ 6 / (Nat.factorial 6 : ℝ) -
        lam * (3 * lam ^ 2 / (Nat.factorial 2 : ℝ) + lam ^ 3 / (Nat.factorial 3 : ℝ)) + 0 =
      lam ^ 3 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 3 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 6 / ((Nat.factorial 6 : ℝ) * (Nat.factorial 0 : ℝ)) ∧
    lam ^ 3 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 3 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 6 / ((Nat.factorial 6 : ℝ) * (Nat.factorial 0 : ℝ)) = k2ClosedSum 6 lam := by
  refine ⟨rfl, maneSum_two_block_eq 6 2 2 (by omega) (by omega) (by omega) rfl lam,
    ?_, ?_, ?_, ?_⟩
  · rw [sum_Icc_four, sum_Icc_two]; simp [add_assoc]
  · rw [sum_Icc_two, validation_case6_inner_two_eq_zero]
    norm_num [Nat.choose, Nat.factorial]; ring
  · norm_num [Nat.factorial]; ring
  · rw [k2ClosedSum_six]; simp; ring

/-- In Case $n = 7$ ($r = 3$), the $i = 2$ inner sum over `j ∈ Finset.Icc 2 2` vanishes because
`Nat.choose 2 (j + 1) = 0`. -/
theorem validation_case7_inner_two_eq_zero (lam : ℝ) :
    ∑ j ∈ Finset.Icc 2 2, (Nat.choose 2 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) = 0 :=
  sum_Icc_choose_eq_zero (fun j hj => by rw [Finset.mem_Icc] at hj; omega) lam

/-- In Case $n = 7$ ($r = 3$), the $i = 3$ inner sum over `j ∈ Finset.Icc 1 2` vanishes because
`Nat.choose 0 (j + 2) = 0`. -/
theorem validation_case7_inner_three_eq_zero (lam : ℝ) :
    ∑ j ∈ Finset.Icc 1 2, (Nat.choose 0 (j + 2) : ℝ) * (lam ^ j / (j.factorial : ℝ)) = 0 :=
  sum_Icc_choose_eq_zero (fun j hj => by rw [Finset.mem_Icc] at hj; omega) lam

/-- Case $n = 7$ ($r = 3$) validation of Mane's combinatorial sum for $k = 2$. -/
theorem validation_case7 (lam : ℝ) :
    (7 - 1) / 2 = 3 ∧
    maneSum 2 7 lam =
      (∑ j ∈ Finset.Icc 4 7, (Nat.choose 6 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (4 - i) (6 - 2 * i),
            ((7 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((∑ j ∈ Finset.Icc 4 7, (Nat.choose 6 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (4 - i) (6 - 2 * i),
            ((7 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      (Nat.choose 6 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) +
        (Nat.choose 6 4 : ℝ) * (lam ^ 5 / (Nat.factorial 5 : ℝ)) +
        (Nat.choose 6 5 : ℝ) * (lam ^ 6 / (Nat.factorial 6 : ℝ)) +
        (Nat.choose 6 6 : ℝ) * (lam ^ 7 / (Nat.factorial 7 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 3 4, (Nat.choose 4 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) +
        (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 2 2, (Nat.choose 2 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) -
        (lam ^ 3 / (Nat.factorial 3 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 2, (Nat.choose 0 (j + 2) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((Nat.choose 6 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) +
        (Nat.choose 6 4 : ℝ) * (lam ^ 5 / (Nat.factorial 5 : ℝ)) +
        (Nat.choose 6 5 : ℝ) * (lam ^ 6 / (Nat.factorial 6 : ℝ)) +
        (Nat.choose 6 6 : ℝ) * (lam ^ 7 / (Nat.factorial 7 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 3 4, (Nat.choose 4 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) +
        (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 2 2, (Nat.choose 2 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) -
        (lam ^ 3 / (Nat.factorial 3 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 2, (Nat.choose 0 (j + 2) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      20 * lam ^ 4 / (Nat.factorial 4 : ℝ) + 15 * lam ^ 5 / (Nat.factorial 5 : ℝ) +
        6 * lam ^ 6 / (Nat.factorial 6 : ℝ) + lam ^ 7 / (Nat.factorial 7 : ℝ) -
        lam * (4 * lam ^ 3 / (Nat.factorial 3 : ℝ) + lam ^ 4 / (Nat.factorial 4 : ℝ)) + 0 - 0 ∧
    20 * lam ^ 4 / (Nat.factorial 4 : ℝ) + 15 * lam ^ 5 / (Nat.factorial 5 : ℝ) +
        6 * lam ^ 6 / (Nat.factorial 6 : ℝ) + lam ^ 7 / (Nat.factorial 7 : ℝ) -
        lam * (4 * lam ^ 3 / (Nat.factorial 3 : ℝ) + lam ^ 4 / (Nat.factorial 4 : ℝ)) + 0 - 0 =
      lam ^ 4 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 3 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 3 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 6 / ((Nat.factorial 5 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 7 / ((Nat.factorial 7 : ℝ) * (Nat.factorial 0 : ℝ)) ∧
    lam ^ 4 / ((Nat.factorial 1 : ℝ) * (Nat.factorial 3 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 3 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 6 / ((Nat.factorial 5 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 7 / ((Nat.factorial 7 : ℝ) * (Nat.factorial 0 : ℝ)) = k2ClosedSum 7 lam := by
  refine ⟨rfl, maneSum_two_block_eq 7 3 1 (by omega) (by omega) (by omega) rfl lam,
    ?_, ?_, ?_, ?_⟩
  · rw [sum_Icc_four, sum_Icc_three]; simp [add_assoc]
  · rw [sum_Icc_two, validation_case7_inner_two_eq_zero, validation_case7_inner_three_eq_zero]
    norm_num [Nat.choose, Nat.factorial]; ring
  · norm_num [Nat.factorial]; ring
  · rw [k2ClosedSum_seven]; simp; ring

/-- In Case $n = 8$ ($r = 3$), the $i = 2$ subtracted term equals `lam ^ 4 / (2! * 2!)`. -/
theorem validation_case8_inner_two_eq (lam : ℝ) :
    (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
      ∑ j ∈ Finset.Icc 2 3, (Nat.choose 3 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) =
      lam ^ 4 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 2 : ℝ)) := by
  rw [sum_Icc_two]; norm_num [Nat.choose, Nat.factorial]; ring

/-- In Case $n = 8$ ($r = 3$), the $i = 3$ inner sum over `j ∈ Finset.Icc 1 1` vanishes because
`Nat.choose 1 (j + 2) = 0`. -/
theorem validation_case8_inner_three_eq_zero (lam : ℝ) :
    ∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 (j + 2) : ℝ) * (lam ^ j / (j.factorial : ℝ)) = 0 :=
  sum_Icc_choose_eq_zero (fun j hj => by rw [Finset.mem_Icc] at hj; omega) lam

/-- Case $n = 8$ ($r = 3$) validation of Mane's combinatorial sum for $k = 2$. -/
theorem validation_case8 (lam : ℝ) :
    (8 - 1) / 2 = 3 ∧
    maneSum 2 8 lam =
      (∑ j ∈ Finset.Icc 4 8, (Nat.choose 7 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (4 - i) (7 - 2 * i),
            ((8 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((∑ j ∈ Finset.Icc 4 8, (Nat.choose 7 (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (4 - i) (7 - 2 * i),
            ((8 - 2 * i - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      (Nat.choose 7 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) +
        (Nat.choose 7 4 : ℝ) * (lam ^ 5 / (Nat.factorial 5 : ℝ)) +
        (Nat.choose 7 5 : ℝ) * (lam ^ 6 / (Nat.factorial 6 : ℝ)) +
        (Nat.choose 7 6 : ℝ) * (lam ^ 7 / (Nat.factorial 7 : ℝ)) +
        (Nat.choose 7 7 : ℝ) * (lam ^ 8 / (Nat.factorial 8 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 3 5, (Nat.choose 5 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) +
        (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 2 3, (Nat.choose 3 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) -
        (lam ^ 3 / (Nat.factorial 3 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 (j + 2) : ℝ) * (lam ^ j / (j.factorial : ℝ)) ∧
    ((Nat.choose 7 3 : ℝ) * (lam ^ 4 / (Nat.factorial 4 : ℝ)) +
        (Nat.choose 7 4 : ℝ) * (lam ^ 5 / (Nat.factorial 5 : ℝ)) +
        (Nat.choose 7 5 : ℝ) * (lam ^ 6 / (Nat.factorial 6 : ℝ)) +
        (Nat.choose 7 6 : ℝ) * (lam ^ 7 / (Nat.factorial 7 : ℝ)) +
        (Nat.choose 7 7 : ℝ) * (lam ^ 8 / (Nat.factorial 8 : ℝ)) -
        lam * ∑ j ∈ Finset.Icc 3 5, (Nat.choose 5 j : ℝ) * (lam ^ j / (j.factorial : ℝ)) +
        (lam ^ 2 / (Nat.factorial 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 2 3, (Nat.choose 3 (j + 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) -
        (lam ^ 3 / (Nat.factorial 3 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 (j + 2) : ℝ) * (lam ^ j / (j.factorial : ℝ))) =
      35 * lam ^ 4 / (Nat.factorial 4 : ℝ) + 35 * lam ^ 5 / (Nat.factorial 5 : ℝ) +
        21 * lam ^ 6 / (Nat.factorial 6 : ℝ) + 7 * lam ^ 7 / (Nat.factorial 7 : ℝ) +
        lam ^ 8 / (Nat.factorial 8 : ℝ) -
        lam * (10 * lam ^ 3 / (Nat.factorial 3 : ℝ) + 5 * lam ^ 4 / (Nat.factorial 4 : ℝ) +
          lam ^ 5 / (Nat.factorial 5 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 2 : ℝ)) - 0 ∧
    35 * lam ^ 4 / (Nat.factorial 4 : ℝ) + 35 * lam ^ 5 / (Nat.factorial 5 : ℝ) +
        21 * lam ^ 6 / (Nat.factorial 6 : ℝ) + 7 * lam ^ 7 / (Nat.factorial 7 : ℝ) +
        lam ^ 8 / (Nat.factorial 8 : ℝ) -
        lam * (10 * lam ^ 3 / (Nat.factorial 3 : ℝ) + 5 * lam ^ 4 / (Nat.factorial 4 : ℝ) +
          lam ^ 5 / (Nat.factorial 5 : ℝ)) +
        lam ^ 4 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 2 : ℝ)) - 0 =
      lam ^ 4 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 4 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ)) +
        lam ^ 6 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 7 / ((Nat.factorial 6 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 8 / ((Nat.factorial 8 : ℝ) * (Nat.factorial 0 : ℝ)) ∧
    lam ^ 4 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 4 : ℝ)) +
        lam ^ 5 / ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ)) +
        lam ^ 6 / ((Nat.factorial 4 : ℝ) * (Nat.factorial 2 : ℝ)) +
        lam ^ 7 / ((Nat.factorial 6 : ℝ) * (Nat.factorial 1 : ℝ)) +
        lam ^ 8 / ((Nat.factorial 8 : ℝ) * (Nat.factorial 0 : ℝ)) = k2ClosedSum 8 lam := by
  refine ⟨rfl, maneSum_two_block_eq 8 3 2 (by omega) (by omega) (by omega) rfl lam,
    ?_, ?_, ?_, ?_⟩
  · rw [sum_Icc_five, sum_Icc_three]; simp [add_assoc]; ring
  · rw [sum_Icc_three, validation_case8_inner_two_eq, validation_case8_inner_three_eq_zero]
    norm_num [Nat.choose, Nat.factorial]; ring
  · norm_num [Nat.factorial]; ring
  · rw [k2ClosedSum_eight]; simp; ring

/-! ### Order-Two PMF Consistency Checks -/

/-- For any positive rate `r > 0`, every point mass `kwonPhilippouPmf 2 r n` is positive. -/
theorem kwonPhilippouPmf_two_pos {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    0 < kwonPhilippouPmf 2 r n := by
  rw [kwonPhilippouPmf_two_eq_exp_mul_k2ClosedSum, ← k2ClosedPoly_eval,
    k2ClosedPoly_eq_poissonOrderKPoly]
  exact mul_pos (Real.exp_pos _)
    (kwonPhilippouPoly_eval_pos_of_pos (by omega) (NNReal.coe_pos.mpr hr))

/-- Explicit PMF values for order `2` at `n = 0` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_zero (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {0} = Real.exp (-2 * (r : ℝ)) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_zero, mul_one]

/-- Explicit PMF values for order `2` at `n = 1` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_one (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {1} = Real.exp (-2 * (r : ℝ)) * (r : ℝ) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_one]

/-- Explicit PMF values for order `2` at `n = 2` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_two (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {2} =
      Real.exp (-2 * (r : ℝ)) * (1 / 2 * (r : ℝ) ^ 2 + (r : ℝ)) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_two]

/-- Explicit PMF values for order `2` at `n = 3` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_three (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {3} =
      Real.exp (-2 * (r : ℝ)) * (1 / 6 * (r : ℝ) ^ 3 + (r : ℝ) ^ 2) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_three]

/-- Explicit PMF values for order `2` at `n = 4` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_four (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {4} =
      Real.exp (-2 * (r : ℝ)) *
        (1 / 24 * (r : ℝ) ^ 4 + 1 / 2 * (r : ℝ) ^ 3 + 1 / 2 * (r : ℝ) ^ 2) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_four]

/-- Explicit PMF values for order `2` at `n = 5` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_five (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {5} =
      Real.exp (-2 * (r : ℝ)) *
        (1 / 120 * (r : ℝ) ^ 5 + 1 / 6 * (r : ℝ) ^ 4 + 1 / 2 * (r : ℝ) ^ 3) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_five]

/-- Explicit PMF values for order `2` at `n = 6` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_six (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {6} =
      Real.exp (-2 * (r : ℝ)) *
        (1 / 720 * (r : ℝ) ^ 6 + 1 / 24 * (r : ℝ) ^ 5 + 1 / 4 * (r : ℝ) ^ 4 +
          1 / 6 * (r : ℝ) ^ 3) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_six]

/-- Explicit PMF values for order `2` at `n = 7` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_seven (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {7} =
      Real.exp (-2 * (r : ℝ)) *
        (1 / 5040 * (r : ℝ) ^ 7 + 1 / 120 * (r : ℝ) ^ 6 + 1 / 12 * (r : ℝ) ^ 5 +
          1 / 6 * (r : ℝ) ^ 4) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_seven]

/-- Explicit PMF values for order `2` at `n = 8` and general rate `r : ℝ≥0`. -/
theorem poissonOrderKMeasure_two_eval_eight (r : ℝ≥0) :
    (ProbabilityTheory.poissonOrderKMeasure 2 r).real {8} =
      Real.exp (-2 * (r : ℝ)) *
        (1 / 40320 * (r : ℝ) ^ 8 + 1 / 720 * (r : ℝ) ^ 7 + 1 / 48 * (r : ℝ) ^ 6 +
          1 / 12 * (r : ℝ) ^ 5 + 1 / 24 * (r : ℝ) ^ 4) := by
  rw [poissonOrderKMeasure_two_real_singleton, k2ClosedSum_eval_eight]

/-- Consistency checks for `ProbabilityTheory.poissonOrderKMeasure 2 1` at `n = 0, ..., 8`,
verifying both Mane's evaluated sum and the exact rational coefficients at unit rate. -/
theorem poissonOrderKMeasure_two_unit_rate_checks :
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {0} = Real.exp (-2) ∧
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {1} = Real.exp (-2) ∧
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {2} = Real.exp (-2) * (3 / 2) ∧
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {3} = Real.exp (-2) * (7 / 6) ∧
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {4} = Real.exp (-2) * (25 / 24) ∧
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {5} = Real.exp (-2) * (27 / 40) ∧
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {6} = Real.exp (-2) * (331 / 720) ∧
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {7} = Real.exp (-2) * (1303 / 5040) ∧
    (ProbabilityTheory.poissonOrderKMeasure 2 1).real {8} = Real.exp (-2) * (1979 / 13440) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [poissonOrderKMeasure_two_eval_zero]; norm_num
  · rw [poissonOrderKMeasure_two_eval_one]; norm_num
  · rw [poissonOrderKMeasure_two_eval_two]; norm_num
  · rw [poissonOrderKMeasure_two_eval_three]; norm_num
  · rw [poissonOrderKMeasure_two_eval_four]; norm_num
  · rw [poissonOrderKMeasure_two_eval_five]; norm_num
  · rw [poissonOrderKMeasure_two_eval_six]; norm_num
  · rw [poissonOrderKMeasure_two_eval_seven]; norm_num
  · rw [poissonOrderKMeasure_two_eval_eight]; norm_num

end Papers.arxiv_2310_08615
