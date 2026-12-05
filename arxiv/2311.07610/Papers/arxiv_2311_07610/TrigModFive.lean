module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak,
   and Taras Goy, "Fibonacci sums modulo 5", arXiv:2311.07610 (v1),
   https://arxiv.org/abs/2311.07610. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Trigonometric and Chebyshev Evaluations Modulo 5

Lean 4 formalization (under standard Lean axioms) of the modulo-5 trigonometric and Chebyshev
evaluation lemmas from Kunle Adegoke, Robert Frontczak, and Taras Goy, *Fibonacci sums modulo 5*
(`arXiv:2311.07610v1`), expressed in terms of `Real.goldenRatio` ($\alpha = (1 + \sqrt{5}) / 2$) and
`Real.goldenConj` ($\beta = (1 - \sqrt{5}) / 2$).

## Main declarations

- **Special trigonometric values and non-vanishing guards**:
  - `Papers.arxiv_2311_07610.cos_pi_div_five_eq_goldenRatio_div_two`
  - `Papers.arxiv_2311_07610.cos_two_mul_pi_div_five_eq_neg_goldenConj_div_two`
  - `Papers.arxiv_2311_07610.cos_three_mul_pi_div_five_eq_goldenConj_div_two`
  - `Papers.arxiv_2311_07610.cos_four_mul_pi_div_five_eq_neg_goldenRatio_div_two`
  - `Papers.arxiv_2311_07610.sin_pi_div_ten_eq_neg_goldenConj_div_two`
  - `Papers.arxiv_2311_07610.sin_pi_div_five_pos`,
    `Papers.arxiv_2311_07610.sin_pi_div_five_ne_zero`
  - `Papers.arxiv_2311_07610.sin_three_mul_pi_div_five_pos`,
    `Papers.arxiv_2311_07610.sin_three_mul_pi_div_five_ne_zero`
- **Periodic cosine evaluations modulo 5**:
  - `Papers.arxiv_2311_07610.cos_intCast_mul_pi_div_five`
  - `Papers.arxiv_2311_07610.cos_two_mul_intCast_mul_pi_div_five`
- **Periodic sine quotient evaluations modulo 5**:
  - `Papers.arxiv_2311_07610.sin_intCast_mul_pi_div_five_div_sin`
  - `Papers.arxiv_2311_07610.sin_three_mul_intCast_mul_pi_div_five_div_sin`
  - `Papers.arxiv_2311_07610.sin_two_mul_add_one_mul_pi_div_five_div_sin`
- **Chebyshev polynomial evaluations at $-\alpha / 2$ and $-\beta / 2$**:
  - `Papers.arxiv_2311_07610.T_real_eval_neg_goldenRatio_div_two`
  - `Papers.arxiv_2311_07610.T_real_eval_neg_goldenConj_div_two`

## Source correspondence

- `arXiv:2311.07610v1`:
  - Section 2, Lemma 2 proof special values and Section 4, Theorem 11 proof identity
    $\sin(\pi / 10) = -\beta / 2$, together with positivity/non-vanishing guards:
    `Papers.arxiv_2311_07610.cos_pi_div_five_eq_goldenRatio_div_two`,
    `Papers.arxiv_2311_07610.cos_two_mul_pi_div_five_eq_neg_goldenConj_div_two`,
    `Papers.arxiv_2311_07610.cos_three_mul_pi_div_five_eq_goldenConj_div_two`,
    `Papers.arxiv_2311_07610.cos_four_mul_pi_div_five_eq_neg_goldenRatio_div_two`,
    `Papers.arxiv_2311_07610.sin_pi_div_ten_eq_neg_goldenConj_div_two`,
    `Papers.arxiv_2311_07610.sin_pi_div_five_pos`,
    `Papers.arxiv_2311_07610.sin_pi_div_five_ne_zero`,
    `Papers.arxiv_2311_07610.sin_three_mul_pi_div_five_pos`,
    `Papers.arxiv_2311_07610.sin_three_mul_pi_div_five_ne_zero`.
  - Section 2, Lemma 2:
    `Papers.arxiv_2311_07610.cos_intCast_mul_pi_div_five`,
    `Papers.arxiv_2311_07610.cos_two_mul_intCast_mul_pi_div_five`.
  - Section 2, Lemma 3:
    `Papers.arxiv_2311_07610.sin_intCast_mul_pi_div_five_div_sin`,
    `Papers.arxiv_2311_07610.sin_three_mul_intCast_mul_pi_div_five_div_sin`.
  - Section 4, Lemma 7:
    `Papers.arxiv_2311_07610.T_real_eval_neg_goldenRatio_div_two`,
    `Papers.arxiv_2311_07610.T_real_eval_neg_goldenConj_div_two`.
  - Section 4, Lemma 10:
    `Papers.arxiv_2311_07610.sin_two_mul_add_one_mul_pi_div_five_div_sin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_07610

section
open Real

private lemma neg_one_zpow_two_mul_add (k m : ℤ) :
    (-1 : ℝ) ^ (2 * k + m) = (-1 : ℝ) ^ m := by
  rw [zpow_add₀ (by norm_num), zpow_mul]
  norm_num

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  simpa using neg_one_zpow_two_mul_add k 0

private lemma neg_one_zpow_add_one (m : ℤ) : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by
  rw [zpow_add₀ (by norm_num), zpow_one, mul_neg_one]

private lemma intCast_mul_pi_div_five_eq (n : ℤ) :
    (n : ℝ) * Real.pi / 5 =
      ((n % 5 : ℤ) : ℝ) * Real.pi / 5 + ((n / 5 : ℤ) : ℝ) * Real.pi := by
  have hdecomp : (n : ℝ) = 5 * ((n / 5 : ℤ) : ℝ) + ((n % 5 : ℤ) : ℝ) := by
    exact_mod_cast (show n = 5 * (n / 5) + n % 5 by omega)
  rw [hdecomp]
  ring

/-- The cosine of $\pi / 5$ equals half the golden ratio $\varphi / 2$. -/
theorem cos_pi_div_five_eq_goldenRatio_div_two :
    Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
  rw [cos_pi_div_five]
  ring

/-- The cosine of $2\pi / 5$ equals $-\psi / 2$, where $\psi$ is the golden ratio conjugate. -/
theorem cos_two_mul_pi_div_five_eq_neg_goldenConj_div_two :
    Real.cos (2 * Real.pi / 5) = -Real.goldenConj / 2 := by
  have harg : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [harg, cos_two_mul, cos_pi_div_five_eq_goldenRatio_div_two]
  have hsq : (Real.goldenRatio / 2) ^ 2 = (Real.goldenRatio + 1) / 4 := by
    linear_combination (1 / 4 : ℝ) * goldenRatio_sq
  linarith [hsq, goldenRatio_add_goldenConj]

/-- The cosine of $3\pi / 5$ equals half the golden ratio conjugate $\psi / 2$. -/
theorem cos_three_mul_pi_div_five_eq_goldenConj_div_two :
    Real.cos (3 * Real.pi / 5) = Real.goldenConj / 2 := by
  have harg : 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 := by ring
  rw [harg, cos_pi_sub, cos_two_mul_pi_div_five_eq_neg_goldenConj_div_two]
  ring

/-- The cosine of $4\pi / 5$ equals $-\varphi / 2$, where $\varphi$ is the golden ratio. -/
theorem cos_four_mul_pi_div_five_eq_neg_goldenRatio_div_two :
    Real.cos (4 * Real.pi / 5) = -Real.goldenRatio / 2 := by
  have harg : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [harg, cos_pi_sub, cos_pi_div_five_eq_goldenRatio_div_two]
  ring

/-- The sine of $\pi / 10$ equals $-\psi / 2$, where $\psi$ is the golden ratio conjugate. -/
theorem sin_pi_div_ten_eq_neg_goldenConj_div_two :
    Real.sin (Real.pi / 10) = -Real.goldenConj / 2 := by
  have harg : Real.pi / 10 = Real.pi / 2 - 2 * Real.pi / 5 := by ring
  rw [harg, sin_pi_div_two_sub, cos_two_mul_pi_div_five_eq_neg_goldenConj_div_two]

/-- The sine of $\pi / 5$ is strictly positive. -/
theorem sin_pi_div_five_pos : 0 < Real.sin (Real.pi / 5) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

/-- The sine of $\pi / 5$ is nonzero. -/
theorem sin_pi_div_five_ne_zero : Real.sin (Real.pi / 5) ≠ 0 :=
  sin_pi_div_five_pos.ne'

/-- The sine of $3\pi / 5$ is strictly positive. -/
theorem sin_three_mul_pi_div_five_pos : 0 < Real.sin (3 * Real.pi / 5) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

/-- The sine of $3\pi / 5$ is nonzero. -/
theorem sin_three_mul_pi_div_five_ne_zero : Real.sin (3 * Real.pi / 5) ≠ 0 :=
  sin_three_mul_pi_div_five_pos.ne'

/-- Closed-form evaluation of $\cos(n\pi / 5)$ for any integer $n$ according to $n \bmod 5$,
in terms of the golden ratio and its conjugate. -/
theorem cos_intCast_mul_pi_div_five (n : ℤ) :
    Real.cos ((n : ℝ) * Real.pi / 5) =
      if n % 5 = 0 then (-1 : ℝ) ^ n
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n - 1) * Real.goldenRatio / 2
      else (-1 : ℝ) ^ (n - 1) * Real.goldenConj / 2 := by
  rw [intCast_mul_pi_div_five_eq, cos_add_int_mul_pi]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
  · have hpow : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n / 5) := by
      conv_lhs => rw [show n = 2 * (2 * (n / 5)) + n / 5 by omega]
      exact neg_one_zpow_two_mul_add _ _
    rw [hr0, hpow]
    simp
  · have hpow : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (n / 5) := by
      rw [show n - 1 = 2 * (2 * (n / 5)) + n / 5 by omega, neg_one_zpow_two_mul_add]
    rw [hr1, hpow]
    norm_num
    ring
  · have hpow : (-1 : ℝ) ^ (n - 1) = -(-1 : ℝ) ^ (n / 5) := by
      rw [show n - 1 = 2 * (2 * (n / 5)) + (n / 5 + 1) by omega, neg_one_zpow_two_mul_add,
        neg_one_zpow_add_one]
    rw [hr2, hpow]
    norm_num
    rw [cos_two_mul_pi_div_five_eq_neg_goldenConj_div_two]
    ring
  · have hpow : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (n / 5) := by
      rw [show n - 1 = 2 * (2 * (n / 5) + 1) + n / 5 by omega, neg_one_zpow_two_mul_add]
    rw [hr3, hpow]
    norm_num
    rw [cos_three_mul_pi_div_five_eq_goldenConj_div_two]
    ring
  · have hpow : (-1 : ℝ) ^ (n - 1) = -(-1 : ℝ) ^ (n / 5) := by
      rw [show n - 1 = 2 * (2 * (n / 5) + 1) + (n / 5 + 1) by omega, neg_one_zpow_two_mul_add,
        neg_one_zpow_add_one]
    rw [hr4, hpow]
    norm_num
    rw [cos_four_mul_pi_div_five_eq_neg_goldenRatio_div_two]
    ring

/-- Closed-form evaluation of $\cos(2n\pi / 5)$ for any integer $n$ according to $n \bmod 5$,
in terms of the golden ratio and its conjugate. -/
theorem cos_two_mul_intCast_mul_pi_div_five (n : ℤ) :
    Real.cos (2 * (n : ℝ) * Real.pi / 5) =
      if n % 5 = 0 then 1
      else if n % 5 = 1 ∨ n % 5 = 4 then -Real.goldenConj / 2
      else -Real.goldenRatio / 2 := by
  have harg : 2 * (n : ℝ) * Real.pi / 5 = ((2 * n : ℤ) : ℝ) * Real.pi / 5 := by
    push_cast
    ring
  have hpow0 : (-1 : ℝ) ^ (2 * n) = 1 := neg_one_zpow_two_mul n
  have hpow1 : (-1 : ℝ) ^ (2 * n - 1) = -1 := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, neg_one_zpow_two_mul_add, zpow_one]
  rw [harg, cos_intCast_mul_pi_div_five, hpow0, hpow1]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
  · have h2n : (2 * n) % 5 = 0 := by omega
    rw [hr0, h2n]
    norm_num
  · have h2n : (2 * n) % 5 = 2 := by omega
    rw [hr1, h2n]
    norm_num
  · have h2n : (2 * n) % 5 = 4 := by omega
    rw [hr2, h2n]
    norm_num
  · have h2n : (2 * n) % 5 = 1 := by omega
    rw [hr3, h2n]
    norm_num
  · have h2n : (2 * n) % 5 = 3 := by omega
    rw [hr4, h2n]
    norm_num

private lemma sin_two_mul_pi_div_five_div_sin :
    Real.sin (2 * Real.pi / 5) / Real.sin (Real.pi / 5) = Real.goldenRatio := by
  have harg : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [harg, sin_two_mul, cos_pi_div_five_eq_goldenRatio_div_two]
  have hmul : 2 * Real.sin (Real.pi / 5) * (Real.goldenRatio / 2) =
      Real.goldenRatio * Real.sin (Real.pi / 5) := by ring
  rw [hmul, mul_div_cancel_right₀ _ sin_pi_div_five_ne_zero]

private lemma sin_six_mul_pi_div_five_div_sin :
    Real.sin (6 * Real.pi / 5) / Real.sin (3 * Real.pi / 5) = Real.goldenConj := by
  have harg : 6 * Real.pi / 5 = 2 * (3 * Real.pi / 5) := by ring
  rw [harg, sin_two_mul, cos_three_mul_pi_div_five_eq_goldenConj_div_two]
  have hmul : 2 * Real.sin (3 * Real.pi / 5) * (Real.goldenConj / 2) =
      Real.goldenConj * Real.sin (3 * Real.pi / 5) := by ring
  rw [hmul, mul_div_cancel_right₀ _ sin_three_mul_pi_div_five_ne_zero]

/-- Closed-form evaluation of $\sin(n\pi / 5) / \sin(\pi / 5)$ for any integer $n$ according to
$n \bmod 5$, involving $(-1)^{\lfloor n / 5 \rfloor}$ and the golden ratio. -/
theorem sin_intCast_mul_pi_div_five_div_sin (n : ℤ) :
    Real.sin ((n : ℝ) * Real.pi / 5) / Real.sin (Real.pi / 5) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5)
      else (-1 : ℝ) ^ (n / 5) * Real.goldenRatio := by
  rw [intCast_mul_pi_div_five_eq, sin_add_int_mul_pi, mul_div_assoc]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
  · rw [hr0]
    simp
  · rw [hr1]
    norm_num [sin_pi_div_five_ne_zero]
  · rw [hr2]
    norm_num [sin_two_mul_pi_div_five_div_sin]
  · have h3 : Real.sin (3 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
      rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, sin_pi_sub]
    rw [hr3]
    norm_num [h3, sin_two_mul_pi_div_five_div_sin]
  · have h4 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
      rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, sin_pi_sub]
    rw [hr4]
    norm_num [h4, sin_pi_div_five_ne_zero]

/-- Closed-form evaluation of $\sin(3n\pi / 5) / \sin(3\pi / 5)$ for any integer $n$ according to
$n \bmod 5$, involving $(-1)^{\lfloor n / 5 \rfloor}$ and the golden ratio conjugate. -/
theorem sin_three_mul_intCast_mul_pi_div_five_div_sin (n : ℤ) :
    Real.sin (3 * (n : ℝ) * Real.pi / 5) / Real.sin (3 * Real.pi / 5) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5)
      else (-1 : ℝ) ^ (n / 5) * Real.goldenConj := by
  have harg : 3 * (n : ℝ) * Real.pi / 5 =
      ((3 * (n % 5) : ℤ) : ℝ) * Real.pi / 5 + ((3 * (n / 5) : ℤ) : ℝ) * Real.pi := by
    have h := intCast_mul_pi_div_five_eq n
    push_cast
    linear_combination 3 * h
  have hpow : (-1 : ℝ) ^ (3 * (n / 5)) = (-1 : ℝ) ^ (n / 5) := by
    rw [show 3 * (n / 5) = 2 * (n / 5) + n / 5 by omega, neg_one_zpow_two_mul_add]
  rw [harg, sin_add_int_mul_pi, hpow, mul_div_assoc]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
  · rw [hr0]
    simp
  · rw [hr1]
    norm_num [sin_three_mul_pi_div_five_ne_zero]
  · rw [hr2]
    norm_num [sin_six_mul_pi_div_five_div_sin]
  · have h9 : Real.sin (9 * Real.pi / 5) = Real.sin (6 * Real.pi / 5) := by
      rw [show 9 * Real.pi / 5 = (Real.pi - 6 * Real.pi / 5) + 2 * Real.pi by ring,
        sin_add_two_pi, sin_pi_sub]
    rw [hr3]
    norm_num [h9, sin_six_mul_pi_div_five_div_sin]
  · have h12 : Real.sin (12 * Real.pi / 5) = Real.sin (3 * Real.pi / 5) := by
      rw [show 12 * Real.pi / 5 = (Real.pi - 3 * Real.pi / 5) + 2 * Real.pi by ring,
        sin_add_two_pi, sin_pi_sub]
    rw [hr4]
    norm_num [h12, sin_three_mul_pi_div_five_ne_zero]

/-- Closed-form evaluation of $\sin((2n + 1)\pi / 5) / \sin(\pi / 5)$ for any integer $n$
according to $n \bmod 5$, in terms of the golden ratio. -/
theorem sin_two_mul_add_one_mul_pi_div_five_div_sin (n : ℤ) :
    Real.sin (((2 * n + 1 : ℤ) : ℝ) * Real.pi / 5) / Real.sin (Real.pi / 5) =
      if n % 5 = 0 then 1
      else if n % 5 = 1 then Real.goldenRatio
      else if n % 5 = 2 then 0
      else if n % 5 = 3 then -Real.goldenRatio
      else -1 := by
  have harg : ((2 * n + 1 : ℤ) : ℝ) * Real.pi / 5 =
      ((2 * (n % 5) + 1 : ℤ) : ℝ) * Real.pi / 5 + ((n / 5 : ℤ) : ℝ) * (2 * Real.pi) := by
    have h := intCast_mul_pi_div_five_eq n
    push_cast
    linear_combination 2 * h
  rw [harg, sin_add_int_mul_two_pi, sin_intCast_mul_pi_div_five_div_sin]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr <;>
    · rw [hr]
      norm_num

end

section
open Polynomial.Chebyshev

/-- Evaluation of the $n$-th Chebyshev polynomial of the first kind $T_n$ at $-\varphi / 2$
according to $n \bmod 5$, where $\varphi$ is the golden ratio and $\psi$ is its conjugate. -/
theorem T_real_eval_neg_goldenRatio_div_two (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval (-Real.goldenRatio / 2) =
      if n % 5 = 0 then 1
      else if n % 5 = 1 ∨ n % 5 = 4 then -Real.goldenRatio / 2
      else -Real.goldenConj / 2 := by
  have heval : (Polynomial.Chebyshev.T ℝ n).eval (-Real.goldenRatio / 2) =
      Real.cos (2 * ((2 * (n : ℤ) : ℤ) : ℝ) * Real.pi / 5) := by
    rw [← cos_four_mul_pi_div_five_eq_neg_goldenRatio_div_two, T_real_cos]
    congr 1
    push_cast
    ring
  rw [heval, cos_two_mul_intCast_mul_pi_div_five]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
  · have hm : (2 * (n : ℤ)) % 5 = 0 := by omega
    rw [hr0, hm]
    norm_num
  · have hm : (2 * (n : ℤ)) % 5 = 2 := by omega
    rw [hr1, hm]
    norm_num
  · have hm : (2 * (n : ℤ)) % 5 = 4 := by omega
    rw [hr2, hm]
    norm_num
  · have hm : (2 * (n : ℤ)) % 5 = 1 := by omega
    rw [hr3, hm]
    norm_num
  · have hm : (2 * (n : ℤ)) % 5 = 3 := by omega
    rw [hr4, hm]
    norm_num

/-- Evaluation of the $n$-th Chebyshev polynomial of the first kind $T_n$ at $-\psi / 2$
according to $n \bmod 5$, where $\psi$ is the golden ratio conjugate and $\varphi$ is the golden
ratio. -/
theorem T_real_eval_neg_goldenConj_div_two (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval (-Real.goldenConj / 2) =
      if n % 5 = 0 then 1
      else if n % 5 = 1 ∨ n % 5 = 4 then -Real.goldenConj / 2
      else -Real.goldenRatio / 2 := by
  have heval : (Polynomial.Chebyshev.T ℝ n).eval (-Real.goldenConj / 2) =
      Real.cos (2 * ((n : ℤ) : ℝ) * Real.pi / 5) := by
    rw [← cos_two_mul_pi_div_five_eq_neg_goldenConj_div_two, T_real_cos]
    congr 1
    ring
  rw [heval, cos_two_mul_intCast_mul_pi_div_five]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
  · have hm : (n : ℤ) % 5 = 0 := by omega
    rw [hr0, hm]
    norm_num
  · have hm : (n : ℤ) % 5 = 1 := by omega
    rw [hr1, hm]
    norm_num
  · have hm : (n : ℤ) % 5 = 2 := by omega
    rw [hr2, hm]
    norm_num
  · have hm : (n : ℤ) % 5 = 3 := by omega
    rw [hr3, hm]
    norm_num
  · have hm : (n : ℤ) % 5 = 4 := by omega
    rw [hr4, hm]
    norm_num

end

end Papers.arxiv_2311_07610
