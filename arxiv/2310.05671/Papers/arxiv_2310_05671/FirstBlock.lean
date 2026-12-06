module

/- Source paper attribution (adapted work):
Authors/Creators: S. R. Mane.
Title: Convexity and monotonicity of the probability mass function of the Poisson distribution of
order k.
Source: arXiv:2310.05671 (staged preprint dated 2023-10-09), https://arxiv.org/abs/2310.05671.
Copyright: Copyright © 2023 S. R. Mane (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied. -/

public import PaperLib.Probability.Distributions.PoissonOrder.Combinatorics
public import Papers.arxiv_2310_05671.Defs

/-!
# Order-Two Validations and First-Block Absolute Monotonicity ($1 \le n \le k$)

Formalizes the order-$2$ combinatorial validations and the first-block ($n \in [1, k]$) finite-
difference positivity and strict monotonicity results for the Poisson distribution of order $k$
from S. R. Mane's preprint *Convexity and monotonicity of the probability mass function of the
Poisson distribution of order $k$* (`CC23_8.tex`,
arXiv:2310.05671, dated 2023-10-09).

## Main declarations

- **Kostadinova–Minkova specializations and order-$2$ closed forms**:
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_eq_kostadinovaMinkova`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_eq_kostadinovaMinkova`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_eq_sum_of_le`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_eq_sum_of_le`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_eq_sum`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_two_eq_sum`.
- **Explicit low-order validations ($k = 2$, $1 \le n \le 8$)**:
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_one`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_two`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_three`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_four`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_five`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_six`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_seven`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_eight`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_eq_kostadinovaMinkova_le_eight`,
  `Papers.arxiv_2310_05671.poissonOrderPoly_two_eq_kostadinovaMinkova_le_eight`.
- **First-block backward finite differences ($1 \le n \le k$)**:
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_one_firstBlock`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_two_firstBlock`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_firstBlock_eq_sum`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_firstBlock_pos`,
  `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_zero_firstBlock_pos`,
  `Papers.arxiv_2310_05671.fwdDiff_iter_poissonOrderScaledPMF_firstBlock_pos`.
- **Unscaled PMF first-block finite differences and strict monotonicity**:
  `Papers.arxiv_2310_05671.fwdDiff_iter_poissonOrderPMF_eq_exp_mul_backwardDiff`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_backwardDiff_eq_exp_mul_backwardDiff`,
  `Papers.arxiv_2310_05671.fwdDiff_iter_poissonOrderPMF_firstBlock_pos`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_backwardDiff_firstBlock_pos`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_one_eq_self`,
  `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictMonoOn_firstBlock`,
  `Papers.arxiv_2310_05671.poissonOrderPMF_strictMonoOn_firstBlock`.

## Source correspondence

- `CC23_8.tex` (arXiv:2310.05671, dated 2023-10-09):
  - Section 2.2 and eqs. (2.4a)–(2.4h) (`CC23_8.tex:255-425`):
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_eq_sum`,
    `Papers.arxiv_2310_05671.poissonOrderPMF_two_eq_sum`,
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_one` through
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_validation_eight`,
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_two_eq_kostadinovaMinkova_le_eight`,
    `Papers.arxiv_2310_05671.poissonOrderPoly_two_eq_kostadinovaMinkova_le_eight`.
  - Section 3 and eq. (3.1) (`CC23_8.tex:431-458`):
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_one_eq_self`,
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_strictMonoOn_firstBlock`,
    `Papers.arxiv_2310_05671.poissonOrderPMF_strictMonoOn_firstBlock`,
    `Papers.arxiv_2310_05671.poissonOrderScaledPMF_eq_sum_of_le`,
    `Papers.arxiv_2310_05671.poissonOrderPMF_eq_sum_of_le`,
    `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_one_firstBlock`,
    `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_two_firstBlock`.
  - Proposition 3.1 and eq. (3.7) (`CC23_8.tex:499-507`):
    `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_firstBlock_eq_sum`,
    `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_firstBlock_pos`,
    `Papers.arxiv_2310_05671.poissonOrderBackwardDiff_zero_firstBlock_pos`,
    `Papers.arxiv_2310_05671.fwdDiff_iter_poissonOrderScaledPMF_firstBlock_pos`.
  - Remark 3.3 (`CC23_8.tex:549-553`):
    `Papers.arxiv_2310_05671.fwdDiff_iter_poissonOrderPMF_eq_exp_mul_backwardDiff`,
    `Papers.arxiv_2310_05671.poissonOrderPMF_backwardDiff_eq_exp_mul_backwardDiff`,
    `Papers.arxiv_2310_05671.fwdDiff_iter_poissonOrderPMF_firstBlock_pos`,
    `Papers.arxiv_2310_05671.poissonOrderPMF_backwardDiff_firstBlock_pos`.

## Formalization Notes

- In `CC23_8.tex` (arXiv:2310.05671, dated 2023-10-09):
  - Eq. (3.2) (`CC23_8.tex:446`) and the induction display in Proposition 3.1
    (`CC23_8.tex:514`) write `(-1)^{j-1}` in place of `(-1)^j`; the proofs and
    eqs. (3.3a)–(3.3b) use the alternating factor `(-1)^j`, matching
    `Papers.arxiv_2310_05671.poissonOrderBackwardDiff`.
  - Remark 3.3 (`CC23_8.tex:549-553`) informally describes positivity of finite differences
    of orders `m = 1, ..., k - 1` on `{p_1, ..., p_k}` as "absolute monotonicity," noting
    that this differs from standard absolute monotonicity of real functions on an interval.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat NNReal

namespace Papers.arxiv_2310_05671

/-! ### Kostadinova–Minkova formulas and order-$2$ closed forms -/

/-- Kostadinova–Minkova alternating sum expansion for the scaled PMF `poissonOrderScaledPMF k r n`
when `1 ≤ k` and `1 ≤ n`. -/
theorem poissonOrderScaledPMF_eq_kostadinovaMinkova {k : ℕ} (hk : 1 ≤ k) (r : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    poissonOrderScaledPMF k r n =
      (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
        ∑ i ∈ Finset.Icc 1 (n / (k + 1)),
          (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
            ∑ j ∈ Finset.range (n - i * (k + 1) + 1),
              ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j := by
  rw [poissonOrderScaledPMF_def, poissonOrderPoly_eq_kostadinovaMinkova hk hn]
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Kostadinova–Minkova alternating sum expansion for the PMF `poissonOrderPMF k r n` when `1 ≤ k`
and `1 ≤ n`. -/
theorem poissonOrderPMF_eq_kostadinovaMinkova {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) {n : ℕ}
    (hn : 1 ≤ n) :
    poissonOrderPMF k r n =
      Real.exp (-(k : ℝ) * r) *
        ((∑ j ∈ Finset.Icc 1 n,
            ((n - 1).choose (j - 1) : ℝ) * ((r : ℝ) ^ j / (j ! : ℝ))) -
          ∑ i ∈ Finset.Icc 1 (n / (k + 1)),
            (-1 : ℝ) ^ (i - 1) * ((r : ℝ) ^ i / (i ! : ℝ)) *
              ∑ j ∈ Finset.range (n - i * (k + 1) + 1),
                ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) *
                  ((r : ℝ) ^ j / (j ! : ℝ))) := by
  rw [poissonOrderPMF_def, poissonOrderMeasure_real_singleton_eq_kostadinovaMinkova hk r hn]

/-- First-block (`1 ≤ n ≤ k`) binomial expansion for `poissonOrderScaledPMF k r n` when
`1 ≤ k`. -/
theorem poissonOrderScaledPMF_eq_sum_of_le {k : ℕ} (hk : 1 ≤ k) (r : ℝ) {n : ℕ}
    (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    poissonOrderScaledPMF k r n =
      ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * r ^ j / (j ! : ℝ) := by
  rw [poissonOrderScaledPMF_def, poissonOrderPoly_eq_sum_of_le hk hn1 hnk]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- First-block (`1 ≤ n ≤ k`) binomial expansion for `poissonOrderPMF k r n` when `1 ≤ k`. -/
theorem poissonOrderPMF_eq_sum_of_le {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) {n : ℕ}
    (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    poissonOrderPMF k r n =
      Real.exp (-(k : ℝ) * r) *
        ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * ((r : ℝ) ^ j / (j ! : ℝ)) := by
  rw [poissonOrderPMF_def, poissonOrderMeasure_real_singleton_eq_sum_of_le hk r hn1 hnk]

/-- Closed-form single-sum expansion of `poissonOrderScaledPMF 2 r n` for all `n : ℕ`. -/
theorem poissonOrderScaledPMF_two_eq_sum (r : ℝ) (n : ℕ) :
    poissonOrderScaledPMF 2 r n =
      ∑ j ∈ Finset.range (n / 2 + 1), r ^ (n - j) / (((n - 2 * j)! * j ! : ℕ) : ℝ) := by
  rw [poissonOrderScaledPMF_def, poissonOrderPoly_two_eq_sum]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Closed-form single-sum expansion of `poissonOrderPMF 2 r n` for all `n : ℕ`. -/
theorem poissonOrderPMF_two_eq_sum (r : ℝ≥0) (n : ℕ) :
    poissonOrderPMF 2 r n =
      Real.exp (-2 * (r : ℝ)) *
        ∑ j ∈ Finset.range (n / 2 + 1), (r : ℝ) ^ (n - j) / (((n - 2 * j)! * j ! : ℕ) : ℝ) := by
  rw [poissonOrderPMF_def, poissonOrderMeasure_two_real_singleton_eq_sum]

/-! ### Explicit order-$2$ validations (`1 ≤ n ≤ 8`) -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range n, f (j + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
    (fun a ha b hb hab ↦ by
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
      have hj' := Finset.mem_range.mp hj
      omega⟩, by omega⟩)
    (fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      rw [Nat.sub_add_cancel hj'.1])

/-- Explicit validation at `k = 2, n = 1` comparing the closed-form sum and the
Kostadinova–Minkova specialization against `poissonOrderScaledPMF 2 r 1`. -/
theorem poissonOrderScaledPMF_two_validation_one (r : ℝ) :
    (∑ j ∈ Finset.range (1 / 2 + 1), r ^ (1 - j) / (((1 - 2 * j)! * j ! : ℕ) : ℝ)) =
        poissonOrderScaledPMF 2 r 1 ∧
      ((∑ j ∈ Finset.Icc 1 1, ((1 - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
          ∑ i ∈ Finset.Icc 1 (1 / (2 + 1)),
            (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
              ∑ j ∈ Finset.range (1 - i * (2 + 1) + 1),
                ((1 - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j) =
        poissonOrderScaledPMF 2 r 1 := by
  rw [poissonOrderScaledPMF_two_one]
  simp only [Nat.reduceAdd, Nat.reduceDiv, sum_Icc_one_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]

/-- Explicit validation at `k = 2, n = 2` comparing the closed-form sum and the
Kostadinova–Minkova specialization against `poissonOrderScaledPMF 2 r 2`. -/
theorem poissonOrderScaledPMF_two_validation_two (r : ℝ) :
    (∑ j ∈ Finset.range (2 / 2 + 1), r ^ (2 - j) / (((2 - 2 * j)! * j ! : ℕ) : ℝ)) =
        poissonOrderScaledPMF 2 r 2 ∧
      ((∑ j ∈ Finset.Icc 1 2, ((2 - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
          ∑ i ∈ Finset.Icc 1 (2 / (2 + 1)),
            (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
              ∑ j ∈ Finset.range (2 - i * (2 + 1) + 1),
                ((2 - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j) =
        poissonOrderScaledPMF 2 r 2 := by
  rw [poissonOrderScaledPMF_two_two]
  simp only [Nat.reduceAdd, Nat.reduceDiv, sum_Icc_one_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Explicit validation at `k = 2, n = 3` comparing the closed-form sum and the
Kostadinova–Minkova specialization against `poissonOrderScaledPMF 2 r 3`. -/
theorem poissonOrderScaledPMF_two_validation_three (r : ℝ) :
    (∑ j ∈ Finset.range (3 / 2 + 1), r ^ (3 - j) / (((3 - 2 * j)! * j ! : ℕ) : ℝ)) =
        poissonOrderScaledPMF 2 r 3 ∧
      ((∑ j ∈ Finset.Icc 1 3, ((3 - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
          ∑ i ∈ Finset.Icc 1 (3 / (2 + 1)),
            (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
              ∑ j ∈ Finset.range (3 - i * (2 + 1) + 1),
                ((3 - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j) =
        poissonOrderScaledPMF 2 r 3 := by
  rw [poissonOrderScaledPMF_two_three]
  simp only [Nat.reduceAdd, Nat.reduceDiv, sum_Icc_one_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Explicit validation at `k = 2, n = 4` comparing the closed-form sum and the
Kostadinova–Minkova specialization against `poissonOrderScaledPMF 2 r 4`. -/
theorem poissonOrderScaledPMF_two_validation_four (r : ℝ) :
    (∑ j ∈ Finset.range (4 / 2 + 1), r ^ (4 - j) / (((4 - 2 * j)! * j ! : ℕ) : ℝ)) =
        poissonOrderScaledPMF 2 r 4 ∧
      ((∑ j ∈ Finset.Icc 1 4, ((4 - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
          ∑ i ∈ Finset.Icc 1 (4 / (2 + 1)),
            (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
              ∑ j ∈ Finset.range (4 - i * (2 + 1) + 1),
                ((4 - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j) =
        poissonOrderScaledPMF 2 r 4 := by
  rw [poissonOrderScaledPMF_two_four]
  simp only [Nat.reduceAdd, Nat.reduceDiv, sum_Icc_one_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Explicit validation at `k = 2, n = 5` comparing the closed-form sum and the
Kostadinova–Minkova specialization against `poissonOrderScaledPMF 2 r 5`. -/
theorem poissonOrderScaledPMF_two_validation_five (r : ℝ) :
    (∑ j ∈ Finset.range (5 / 2 + 1), r ^ (5 - j) / (((5 - 2 * j)! * j ! : ℕ) : ℝ)) =
        poissonOrderScaledPMF 2 r 5 ∧
      ((∑ j ∈ Finset.Icc 1 5, ((5 - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
          ∑ i ∈ Finset.Icc 1 (5 / (2 + 1)),
            (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
              ∑ j ∈ Finset.range (5 - i * (2 + 1) + 1),
                ((5 - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j) =
        poissonOrderScaledPMF 2 r 5 := by
  rw [poissonOrderScaledPMF_two_five]
  simp only [Nat.reduceAdd, Nat.reduceDiv, sum_Icc_one_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Explicit validation at `k = 2, n = 6` comparing the closed-form sum and the
Kostadinova–Minkova specialization against `poissonOrderScaledPMF 2 r 6`. -/
theorem poissonOrderScaledPMF_two_validation_six (r : ℝ) :
    (∑ j ∈ Finset.range (6 / 2 + 1), r ^ (6 - j) / (((6 - 2 * j)! * j ! : ℕ) : ℝ)) =
        poissonOrderScaledPMF 2 r 6 ∧
      ((∑ j ∈ Finset.Icc 1 6, ((6 - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
          ∑ i ∈ Finset.Icc 1 (6 / (2 + 1)),
            (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
              ∑ j ∈ Finset.range (6 - i * (2 + 1) + 1),
                ((6 - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j) =
        poissonOrderScaledPMF 2 r 6 := by
  rw [poissonOrderScaledPMF_two_six]
  simp only [Nat.reduceAdd, Nat.reduceDiv, sum_Icc_one_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Explicit validation at `k = 2, n = 7` comparing the closed-form sum and the
Kostadinova–Minkova specialization against `poissonOrderScaledPMF 2 r 7`. -/
theorem poissonOrderScaledPMF_two_validation_seven (r : ℝ) :
    (∑ j ∈ Finset.range (7 / 2 + 1), r ^ (7 - j) / (((7 - 2 * j)! * j ! : ℕ) : ℝ)) =
        poissonOrderScaledPMF 2 r 7 ∧
      ((∑ j ∈ Finset.Icc 1 7, ((7 - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
          ∑ i ∈ Finset.Icc 1 (7 / (2 + 1)),
            (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
              ∑ j ∈ Finset.range (7 - i * (2 + 1) + 1),
                ((7 - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j) =
        poissonOrderScaledPMF 2 r 7 := by
  rw [poissonOrderScaledPMF_two_seven]
  simp only [Nat.reduceAdd, Nat.reduceDiv, sum_Icc_one_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Explicit validation at `k = 2, n = 8` comparing the closed-form sum and the
Kostadinova–Minkova specialization against `poissonOrderScaledPMF 2 r 8`. -/
theorem poissonOrderScaledPMF_two_validation_eight (r : ℝ) :
    (∑ j ∈ Finset.range (8 / 2 + 1), r ^ (8 - j) / (((8 - 2 * j)! * j ! : ℕ) : ℝ)) =
        poissonOrderScaledPMF 2 r 8 ∧
      ((∑ j ∈ Finset.Icc 1 8, ((8 - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
          ∑ i ∈ Finset.Icc 1 (8 / (2 + 1)),
            (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
              ∑ j ∈ Finset.range (8 - i * (2 + 1) + 1),
                ((8 - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j) =
        poissonOrderScaledPMF 2 r 8 := by
  rw [poissonOrderScaledPMF_two_eight]
  simp only [Nat.reduceAdd, Nat.reduceDiv, sum_Icc_one_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Unified order-$2$ validation for `1 ≤ n ≤ 8` showing direct equality between the closed-form
sum and the Kostadinova–Minkova specialization at `r : ℝ`. -/
theorem poissonOrderScaledPMF_two_eq_kostadinovaMinkova_le_eight (r : ℝ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    (∑ j ∈ Finset.range (n / 2 + 1), r ^ (n - j) / (((n - 2 * j)! * j ! : ℕ) : ℝ)) =
      (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
        ∑ i ∈ Finset.Icc 1 (n / (2 + 1)),
          (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
            ∑ j ∈ Finset.range (n - i * (2 + 1) + 1),
              ((n - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · omega
  · exact (poissonOrderScaledPMF_two_validation_one r).1.trans
      (poissonOrderScaledPMF_two_validation_one r).2.symm
  · exact (poissonOrderScaledPMF_two_validation_two r).1.trans
      (poissonOrderScaledPMF_two_validation_two r).2.symm
  · exact (poissonOrderScaledPMF_two_validation_three r).1.trans
      (poissonOrderScaledPMF_two_validation_three r).2.symm
  · exact (poissonOrderScaledPMF_two_validation_four r).1.trans
      (poissonOrderScaledPMF_two_validation_four r).2.symm
  · exact (poissonOrderScaledPMF_two_validation_five r).1.trans
      (poissonOrderScaledPMF_two_validation_five r).2.symm
  · exact (poissonOrderScaledPMF_two_validation_six r).1.trans
      (poissonOrderScaledPMF_two_validation_six r).2.symm
  · exact (poissonOrderScaledPMF_two_validation_seven r).1.trans
      (poissonOrderScaledPMF_two_validation_seven r).2.symm
  · exact (poissonOrderScaledPMF_two_validation_eight r).1.trans
      (poissonOrderScaledPMF_two_validation_eight r).2.symm
  · omega

/-- Polynomial-level order-$2$ validation for `1 ≤ n ≤ 8` comparing the closed-form polynomial
against the Kostadinova–Minkova specialization. -/
theorem poissonOrderPoly_two_eq_kostadinovaMinkova_le_eight {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    (∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((((n - 2 * j)! * j ! : ℕ) : ℝ)⁻¹) * Polynomial.X ^ (n - j)) =
      (∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ)) * Polynomial.X ^ j) -
      ∑ i ∈ Finset.Icc 1 (n / (2 + 1)),
        Polynomial.C ((-1 : ℝ) ^ (i - 1) / (i ! : ℝ)) * Polynomial.X ^ i *
          ∑ j ∈ Finset.range (n - i * (2 + 1) + 1),
            Polynomial.C (((n - i * (2 + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ)) *
              Polynomial.X ^ j := by
  refine Polynomial.funext fun r ↦ ?_
  have h := poissonOrderScaledPMF_two_eq_kostadinovaMinkova_le_eight r hn1 hn8
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  convert h using 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### First-block backward finite differences (`1 ≤ n ≤ k`) -/

private lemma backwardDiff_firstBlock_step {k : ℕ} (r : ℝ) {m n : ℕ} (hmn : m + 2 ≤ n)
    (hnk : n ≤ k)
    (hm_eq : ∀ n' : ℕ, m + 1 ≤ n' → n' ≤ k →
      poissonOrderBackwardDiff k r m n' =
        ∑ j ∈ Finset.Icc (m + 1) n',
          ((n' - m - 1).choose (j - m - 1) : ℝ) * r ^ j / (j ! : ℝ)) :
    poissonOrderBackwardDiff k r (m + 1) n =
      ∑ j ∈ Finset.Icc (m + 2) n,
        ((n - (m + 1) - 1).choose (j - (m + 1) - 1) : ℝ) * r ^ j / (j ! : ℝ) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [poissonOrderBackwardDiff_succ k r m (by omega : 1 ≤ n' + 1), Nat.add_sub_cancel,
    hm_eq (n' + 1) (by omega) hnk, hm_eq n' (by omega) (by omega)]
  have htop :
      ∑ j ∈ Finset.Icc (m + 1) (n' + 1),
          ((n' + 1 - m - 1).choose (j - m - 1) : ℝ) * r ^ j / (j ! : ℝ) =
        (∑ j ∈ Finset.Icc (m + 1) n',
            ((n' - m).choose (j - m - 1) : ℝ) * r ^ j / (j ! : ℝ)) +
          r ^ (n' + 1) / ((n' + 1)! : ℝ) := by
    rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ n' + 1),
      show n' + 1 - m - 1 = n' - m by omega, Nat.choose_self, Nat.cast_one, one_mul]
  rw [htop, add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hIco :
      ∑ j ∈ Finset.Icc (m + 1) n',
          (((n' - m).choose (j - m - 1) : ℝ) * r ^ j / (j ! : ℝ) -
            ((n' - m - 1).choose (j - m - 1) : ℝ) * r ^ j / (j ! : ℝ)) =
        ∑ j ∈ Finset.Icc (m + 2) n',
          ((n' - m - 1).choose (j - m - 2) : ℝ) * r ^ j / (j ! : ℝ) := by
    change ∑ j ∈ Finset.Ico (m + 1) (n' + 1), _ = ∑ j ∈ Finset.Ico (m + 2) (n' + 1), _
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m + 1 < n' + 1)]
    have hbot :
        ((n' - m).choose (m + 1 - m - 1) : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) -
          ((n' - m - 1).choose (m + 1 - m - 1) : ℝ) * r ^ (m + 1) / ((m + 1)! : ℝ) = 0 := by
      simp
    rw [hbot, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Ico.mp hj
    have hchoose_nat :
        (n' - m).choose (j - m - 1) =
          (n' - m - 1).choose (j - m - 2) + (n' - m - 1).choose (j - m - 1) := by
      have h := Nat.choose_succ_succ (n' - m - 1) (j - m - 2)
      rwa [show (n' - m - 1).succ = n' - m by omega,
        show (j - m - 2).succ = j - m - 1 by omega] at h
    rw [hchoose_nat, Nat.cast_add]
    ring
  rw [hIco]
  have hcomb :
      (∑ j ∈ Finset.Icc (m + 2) n',
          ((n' - m - 1).choose (j - m - 2) : ℝ) * r ^ j / (j ! : ℝ)) +
        r ^ (n' + 1) / ((n' + 1)! : ℝ) =
      ∑ j ∈ Finset.Icc (m + 2) (n' + 1),
        ((n' - m - 1).choose (j - m - 2) : ℝ) * r ^ j / (j ! : ℝ) := by
    rw [Finset.sum_Icc_succ_top (by omega : m + 2 ≤ n' + 1),
      show n' + 1 - m - 2 = n' - m - 1 by omega, Nat.choose_self, Nat.cast_one, one_mul]
  rw [hcomb]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show n' + 1 - (m + 1) - 1 = n' - m - 1 by omega,
    show j - (m + 1) - 1 = j - m - 2 by omega]

/-- Explicit first-block formula for the first backward finite difference `Δ_1(n)` when `2 ≤ k`
and `2 ≤ n ≤ k`. -/
theorem poissonOrderBackwardDiff_one_firstBlock {k : ℕ} (hk : 2 ≤ k) (r : ℝ) {n : ℕ}
    (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    poissonOrderBackwardDiff k r 1 n =
      ∑ j ∈ Finset.Icc 2 n, ((n - 2).choose (j - 2) : ℝ) * r ^ j / (j ! : ℝ) := by
  have h := backwardDiff_firstBlock_step r (m := 0) hn2 hnk fun n' hn' hnk' ↦ by
    simpa only [zero_add, Nat.sub_zero, poissonOrderBackwardDiff_zero] using
      poissonOrderScaledPMF_eq_sum_of_le (by omega : 1 ≤ k) r hn' hnk'
  simpa only [zero_add, Nat.sub_sub] using h

/-- Explicit first-block formula for the second backward finite difference `Δ_2(n)` when `2 ≤ k`
and `3 ≤ n ≤ k`. -/
theorem poissonOrderBackwardDiff_two_firstBlock {k : ℕ} (hk : 2 ≤ k) (r : ℝ) {n : ℕ}
    (hn3 : 3 ≤ n) (hnk : n ≤ k) :
    poissonOrderBackwardDiff k r 2 n =
      ∑ j ∈ Finset.Icc 3 n, ((n - 3).choose (j - 3) : ℝ) * r ^ j / (j ! : ℝ) := by
  have h := backwardDiff_firstBlock_step r (m := 1) hn3 hnk fun n' hn' hnk' ↦ by
    simpa only [Nat.reduceAdd, Nat.sub_sub] using
      poissonOrderBackwardDiff_one_firstBlock hk r hn' hnk'
  simpa only [Nat.reduceAdd, Nat.sub_sub] using h

/-- Explicit first-block formula for the `m`-th backward finite difference `Δ_m(n)` when
`2 ≤ k`, `1 ≤ m ≤ k - 1`, and `m + 1 ≤ n ≤ k`. -/
theorem poissonOrderBackwardDiff_firstBlock_eq_sum {k : ℕ} (hk : 2 ≤ k) (r : ℝ) {m n : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) (hmn : m + 1 ≤ n) (hnk : n ≤ k) :
    poissonOrderBackwardDiff k r m n =
      ∑ j ∈ Finset.Icc (m + 1) n, ((n - m - 1).choose (j - m - 1) : ℝ) * r ^ j / (j ! : ℝ) := by
  induction m, hm1 using Nat.le_induction generalizing n with
  | base =>
    simpa only [Nat.reduceAdd, Nat.sub_sub] using
      poissonOrderBackwardDiff_one_firstBlock hk r hmn hnk
  | succ m _ ih =>
    have hstep := backwardDiff_firstBlock_step r hmn hnk
      fun n' hn' hnk' ↦ ih (by omega) hn' hnk'
    simpa only [Nat.add_assoc] using hstep

/-- Strict positivity of the `m`-th backward finite difference `Δ_m(n)` in the first block when
`2 ≤ k`, `0 < r`, `1 ≤ m ≤ k - 1`, and `m + 1 ≤ n ≤ k`. -/
theorem poissonOrderBackwardDiff_firstBlock_pos {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    {m n : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) (hmn : m + 1 ≤ n) (hnk : n ≤ k) :
    0 < poissonOrderBackwardDiff k r m n := by
  rw [poissonOrderBackwardDiff_firstBlock_eq_sum hk r hm1 hmk hmn hnk]
  have hn_mem : n ∈ Finset.Icc (m + 1) n := Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩
  have hn_pos : 0 < ((n - m - 1).choose (n - m - 1) : ℝ) * r ^ n / (n ! : ℝ) := by
    rw [Nat.choose_self, Nat.cast_one, one_mul]
    positivity
  exact hn_pos.trans_le (Finset.single_le_sum
    (f := fun j : ℕ ↦ ((n - m - 1).choose (j - m - 1) : ℝ) * r ^ j / (j ! : ℝ))
    (fun j _ ↦ by positivity) hn_mem)

/-- Strict positivity of the order-`0` backward finite difference `Δ_0(n)` in the first block when
`2 ≤ k`, `0 < r`, and `1 ≤ n ≤ k`. -/
theorem poissonOrderBackwardDiff_zero_firstBlock_pos {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    0 < poissonOrderBackwardDiff k r 0 n := by
  rw [poissonOrderBackwardDiff_zero,
    poissonOrderScaledPMF_eq_sum_of_le (by omega : 1 ≤ k) r hn1 hnk]
  refine lt_of_lt_of_le (by rw [Nat.choose_self]; positivity)
    (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩))

/-- Iterated forward-difference form of first-block strict positivity for `poissonOrderScaledPMF`
when `2 ≤ k`, `0 < r`, `1 ≤ m ≤ k - 1`, and `m + 1 ≤ n ≤ k`. -/
theorem fwdDiff_iter_poissonOrderScaledPMF_firstBlock_pos {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr : 0 < r) {m n : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) (hmn : m + 1 ≤ n) (hnk : n ≤ k) :
    0 < (fwdDiff (1 : ℕ))^[m] (poissonOrderScaledPMF k r) (n - m) := by
  rw [← poissonOrderBackwardDiff_eq_iterate_fwdDiff k r (by omega : m ≤ n)]
  exact poissonOrderBackwardDiff_firstBlock_pos hk hr hm1 hmk hmn hnk

/-! ### Unscaled PMF finite differences and strict monotonicity on `Set.Icc 1 k` -/

/-- Backward finite-difference sum of the unscaled PMF `poissonOrderPMF k r` expressed as
`exp (-k * r) * poissonOrderBackwardDiff k (r : ℝ) m n`. -/
theorem poissonOrderPMF_backwardDiff_eq_exp_mul_backwardDiff (k : ℕ) (r : ℝ≥0) (m n : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * poissonOrderPMF k r (n - j)) =
      Real.exp (-(k : ℝ) * r) * poissonOrderBackwardDiff k (r : ℝ) m n := by
  simp_rw [poissonOrderPMF_eq_exp_neg_mul_scaledPMF]
  rw [poissonOrderBackwardDiff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Iterated forward difference `(fwdDiff 1)^[m]` of the unscaled PMF `poissonOrderPMF k r`
expressed as `exp (-k * r) * poissonOrderBackwardDiff k (r : ℝ) m n` when `m ≤ n`. -/
theorem fwdDiff_iter_poissonOrderPMF_eq_exp_mul_backwardDiff (k : ℕ) (r : ℝ≥0) {m n : ℕ}
    (hmn : m ≤ n) :
    (fwdDiff (1 : ℕ))^[m] (poissonOrderPMF k r) (n - m) =
      Real.exp (-(k : ℝ) * r) * poissonOrderBackwardDiff k (r : ℝ) m n := by
  rw [fwdDiff_iter_eq_sum_shift, ← poissonOrderPMF_backwardDiff_eq_exp_mul_backwardDiff]
  refine Finset.sum_bij (fun j _ ↦ m - j)
    (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_range.mp hj; omega))
    (fun a ha b hb hab ↦ by
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      omega)
    (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have hj' := Finset.mem_range.mp hj; omega), by
      have hj' := Finset.mem_range.mp hj
      omega⟩)
    (fun j hj ↦ by
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.choose_symm hj_le, smul_eq_mul, mul_one,
        show n - m + j = n - (m - j) by omega, zsmul_eq_mul]
      push_cast
      ring)

/-- Iterated forward-difference positivity in the first block for the unscaled PMF
`poissonOrderPMF k r` when `2 ≤ k`, `0 < r`, `1 ≤ m ≤ k - 1`, and `m + 1 ≤ n ≤ k`. -/
theorem fwdDiff_iter_poissonOrderPMF_firstBlock_pos {k : ℕ} (hk : 2 ≤ k) {r : ℝ≥0} (hr : 0 < r)
    {m n : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) (hmn : m + 1 ≤ n) (hnk : n ≤ k) :
    0 < (fwdDiff (1 : ℕ))^[m] (poissonOrderPMF k r) (n - m) := by
  rw [fwdDiff_iter_poissonOrderPMF_eq_exp_mul_backwardDiff k r (by omega : m ≤ n)]
  exact mul_pos (Real.exp_pos _)
    (poissonOrderBackwardDiff_firstBlock_pos hk (NNReal.coe_pos.mpr hr) hm1 hmk hmn hnk)

/-- Backward finite-difference positivity in the first block for the unscaled PMF
`poissonOrderPMF k r` when `2 ≤ k`, `0 < r`, `1 ≤ m ≤ k - 1`, and `m + 1 ≤ n ≤ k`. -/
theorem poissonOrderPMF_backwardDiff_firstBlock_pos {k : ℕ} (hk : 2 ≤ k) {r : ℝ≥0} (hr : 0 < r)
    {m n : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) (hmn : m + 1 ≤ n) (hnk : n ≤ k) :
    0 < ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * poissonOrderPMF k r (n - j) := by
  rw [poissonOrderPMF_backwardDiff_eq_exp_mul_backwardDiff]
  exact mul_pos (Real.exp_pos _)
    (poissonOrderBackwardDiff_firstBlock_pos hk (NNReal.coe_pos.mpr hr) hm1 hmk hmn hnk)

/-- First scaled PMF value `h_k(1; r) = r` for every order `1 ≤ k`. -/
theorem poissonOrderScaledPMF_one_eq_self {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    poissonOrderScaledPMF k r 1 = r := by
  have h := mul_poissonOrderScaledPMF_succ k r 0
  simp only [Nat.reduceAdd, Nat.cast_one, one_mul, min_eq_right hk, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, poissonOrderScaledPMF_zero, mul_one] at h
  exact h

/-- Strict monotonicity of the scaled PMF `n ↦ poissonOrderScaledPMF k r n` on `Set.Icc 1 k` when
`2 ≤ k` and `0 < r`. -/
theorem poissonOrderScaledPMF_strictMonoOn_firstBlock {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (poissonOrderScaledPMF k r) (Set.Icc 1 k) := by
  have hstep : ∀ n : ℕ, 2 ≤ n → n ≤ k →
      poissonOrderScaledPMF k r (n - 1) < poissonOrderScaledPMF k r n := by
    intro n hn2 hnk
    have hpos := poissonOrderBackwardDiff_firstBlock_pos hk hr (m := 1) (n := n)
      le_rfl (by omega) hn2 hnk
    rw [poissonOrderBackwardDiff_one k r (by omega : 1 ≤ n)] at hpos
    exact sub_pos.mp hpos
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha.1
  have hbk : b ≤ k := hb.2
  induction b, hab using Nat.le_induction with
  | base =>
    simpa only [Nat.add_sub_cancel] using hstep (a + 1) (by omega) hbk
  | succ m hm ih =>
    exact (ih ⟨ha1.trans (Nat.le_of_lt hm), by omega⟩ (by omega)).trans
      (by simpa only [Nat.add_sub_cancel] using hstep (m + 1) (by omega) hbk)

/-- Strict monotonicity of the PMF `n ↦ poissonOrderPMF k r n` on `Set.Icc 1 k` when `2 ≤ k` and
`0 < r`. -/
theorem poissonOrderPMF_strictMonoOn_firstBlock {k : ℕ} (hk : 2 ≤ k) {r : ℝ≥0} (hr : 0 < r) :
    StrictMonoOn (poissonOrderPMF k r) (Set.Icc 1 k) := by
  intro a ha b hb hab
  rw [poissonOrderPMF_eq_exp_neg_mul_scaledPMF, poissonOrderPMF_eq_exp_neg_mul_scaledPMF]
  exact mul_lt_mul_of_pos_left
    (poissonOrderScaledPMF_strictMonoOn_firstBlock hk (NNReal.coe_pos.mpr hr) ha hb hab)
    (Real.exp_pos _)

end Papers.arxiv_2310_05671
