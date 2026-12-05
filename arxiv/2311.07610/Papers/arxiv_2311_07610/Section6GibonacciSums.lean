module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak,
   and Taras Goy, "Fibonacci sums modulo 5", arXiv:2311.07610 (v1),
   https://arxiv.org/abs/2311.07610. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_07610.LucasGibonacci

import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2311_07610.GibonacciModFive
import Papers.arxiv_2311_07610.Section2Sums
import Papers.arxiv_2311_07610.Section3WaringSums
import Papers.arxiv_2311_07610.Section4ChebyshevSums

/-!
# Generalized Fibonacci (Gibonacci) Binomial Sums Modulo 5

Lean 4 formalization (under standard Lean axioms) of the concluding modulo-5 generalized Fibonacci
(`gibonacci`) binomial summation identities from Section 6 (lines 937–962) of Kunle Adegoke,
Robert Frontczak, and Taras Goy, *Fibonacci sums modulo 5* (`arXiv:2311.07610v1`).

For any initial values `a` and `b`, the integer-indexed gibonacci sequence
`gibonacci a b n = Int.fib (n - 1) • a + Int.fib n • b` satisfies `G_0 = a`, `G_1 = b`, and
`G_{n + 2} = G_n + G_{n + 1}` for all `n : ℤ`. Combining the Fibonacci binomial identities from
Sections 2, 3, and 4 with `Papers.arxiv_2311_07610.sum_smul_gibonacci_add` and
`Papers.arxiv_2311_07610.sum_zsmul_gibonacci_add` yields the three modulo-5 gibonacci summation
families:
- in literal fractional form over any vector space `M` over a characteristic-zero field `K` (as
  well as in scalar ring form over `K` itself), for all three families; and
- in division-free exact integer form over any additive abelian group `M` (as well as over `ℤ`) for
  the first two families (whose scaled binomial weights are integers) and for twice the third
  family.

## Main declarations

- **Fractional module- and field-valued gibonacci sums (`[Field K] [CharZero K]`)**:
  - `Papers.arxiv_2311_07610.mul_smul_sum_div_choose_gibonacci_eq`
  - `Papers.arxiv_2311_07610.mul_sum_div_choose_gibonacci_eq`
  - `Papers.arxiv_2311_07610.mul_smul_sum_waring_div_choose_gibonacci_eq`
  - `Papers.arxiv_2311_07610.mul_sum_waring_div_choose_gibonacci_eq`
  - `Papers.arxiv_2311_07610.mul_smul_sum_choose_add_gibonacci_even_eq`
  - `Papers.arxiv_2311_07610.mul_sum_choose_add_gibonacci_even_eq`
- **Division-free integer-weighted gibonacci sums over arbitrary additive abelian groups**:
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_zsmul_gibonacci_eq`
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_gibonacci_eq`
  - `Papers.arxiv_2311_07610.sum_waring_choose_div_zsmul_gibonacci_eq`
  - `Papers.arxiv_2311_07610.sum_waring_choose_div_gibonacci_eq`
  - `Papers.arxiv_2311_07610.two_smul_chebyshev_zsmul_gibonacci_even_eq`

## Source correspondence

- `arXiv:2311.07610v1`, Section 6 (Concluding comments, lines 937–962):
  - First gibonacci binomial sum modulo 5 (generalizing `\label{th1}`, lines 941–947):
    `Papers.arxiv_2311_07610.mul_smul_sum_div_choose_gibonacci_eq`,
    `Papers.arxiv_2311_07610.mul_sum_div_choose_gibonacci_eq`,
    `Papers.arxiv_2311_07610.sum_mul_choose_div_zsmul_gibonacci_eq`,
    `Papers.arxiv_2311_07610.sum_mul_choose_div_gibonacci_eq`.
  - Waring gibonacci binomial sum modulo 5 (generalizing `\label{th7}`, lines 948–953):
    `Papers.arxiv_2311_07610.mul_smul_sum_waring_div_choose_gibonacci_eq`,
    `Papers.arxiv_2311_07610.mul_sum_waring_div_choose_gibonacci_eq`,
    `Papers.arxiv_2311_07610.sum_waring_choose_div_zsmul_gibonacci_eq`,
    `Papers.arxiv_2311_07610.sum_waring_choose_div_gibonacci_eq`.
  - Chebyshev even-subscript gibonacci binomial sum modulo 5 (generalizing `\label{th11}`,
    lines 957–961):
    `Papers.arxiv_2311_07610.mul_smul_sum_choose_add_gibonacci_even_eq`,
    `Papers.arxiv_2311_07610.mul_sum_choose_add_gibonacci_even_eq`,
    `Papers.arxiv_2311_07610.two_smul_chebyshev_zsmul_gibonacci_even_eq`.

## Formalization Notes

None for the displayed gibonacci summation identities on lines 940–962 (the swapped initial pairs
`(1, 0)` vs `(0, 1)` and `(1, 2)` vs `(2, 1)` in the introductory prose on lines 938–939 are
documented and evaluated in `GibonacciModFive.lean`).
-/

public section

namespace Papers.arxiv_2311_07610

section AbelianGroupSums

variable {M : Type*} [AddCommGroup M]

/-- In any additive abelian group `M`, modulo-5 evaluation of the division-free integer-weighted
first gibonacci binomial sum
$\sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^{k-1} \frac{n}{k}\binom{n-k-1}{k-1} G_{n-2k+t}(a, b)$
for $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_mul_choose_div_zsmul_gibonacci_eq {n : ℕ} (hn : 1 ≤ n) (a b : M) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        ((-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ)) •
          gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        gibonacci a b ((n : ℤ) + t) - ((-1 : ℤ) ^ n * 2) • gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        gibonacci a b ((n : ℤ) + t) + (-1 : ℤ) ^ n • gibonacci a b (t + 1)
      else
        gibonacci a b ((n : ℤ) + t) - (-1 : ℤ) ^ n • gibonacci a b (t - 1) := by
  rw [sum_zsmul_gibonacci_add (s := Finset.Icc 1 (n / 2))
    (c := fun k ↦ (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ))
    (idx := fun k ↦ (n : ℤ) - 2 * (k : ℤ)) a b t]
  have hf1 := sum_mul_choose_div_fib_eq hn (t - 1)
  have hf2 := sum_mul_choose_div_fib_eq hn t
  simp only [mul_assoc] at hf1 hf2 ⊢
  rw [hf1, hf2]
  split_ifs with h0 h14
  · rw [gibonacci_def a b ((n : ℤ) + t), gibonacci_def a b t,
      show (n : ℤ) + t - 1 = (n : ℤ) + (t - 1) by omega]
    simp only [sub_smul, smul_add, mul_smul]
    abel
  · rw [gibonacci_def a b ((n : ℤ) + t), gibonacci_def a b (t + 1),
      show (n : ℤ) + t - 1 = (n : ℤ) + (t - 1) by omega,
      show t - 1 + 1 = t by omega, show t + 1 - 1 = t by omega]
    simp only [add_smul, smul_add, mul_smul]
    abel
  · rw [gibonacci_def a b ((n : ℤ) + t), gibonacci_def a b (t - 1),
      show (n : ℤ) + t - 1 = (n : ℤ) + (t - 1) by omega]
    simp only [sub_smul, smul_add, mul_smul]
    abel

/-- Integer specialization of the first modulo-5 gibonacci binomial sum for `a, b : ℤ`, `1 ≤ n`,
and `t : ℤ`. -/
theorem sum_mul_choose_div_gibonacci_eq {n : ℕ} (hn : 1 ≤ n) (a b : ℤ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        gibonacci a b ((n : ℤ) + t) - (-1 : ℤ) ^ n * 2 * gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        gibonacci a b ((n : ℤ) + t) + (-1 : ℤ) ^ n * gibonacci a b (t + 1)
      else
        gibonacci a b ((n : ℤ) + t) - (-1 : ℤ) ^ n * gibonacci a b (t - 1) := by
  simpa only [smul_eq_mul] using sum_mul_choose_div_zsmul_gibonacci_eq hn a b t

/-- In any additive abelian group `M`, modulo-5 evaluation of the division-free integer-weighted
Waring gibonacci binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k}\binom{n-k}{k} G_{n-2k+t}(a, b)$
for $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_waring_choose_div_zsmul_gibonacci_eq {n : ℕ} (hn : 1 ≤ n) (a b : M) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        ((-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ)) •
          gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        (2 : ℤ) • gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        -gibonacci a b (t + 1)
      else
        gibonacci a b (t - 1) := by
  rw [sum_zsmul_gibonacci_add (s := Finset.Icc 0 (n / 2))
    (c := fun k ↦ (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ))
    (idx := fun k ↦ (n : ℤ) - 2 * (k : ℤ)) a b t]
  have hf1 := sum_waring_choose_div_fib_eq hn (t - 1)
  have hf2 := sum_waring_choose_div_fib_eq hn t
  simp only [mul_assoc] at hf1 hf2 ⊢
  rw [hf1, hf2]
  split_ifs with h0 h14
  · rw [gibonacci_def a b t, smul_add, mul_smul, mul_smul]
  · rw [gibonacci_def a b (t + 1), show t - 1 + 1 = t by omega,
      show t + 1 - 1 = t by omega, neg_add, neg_smul, neg_smul]
  · rw [gibonacci_def a b (t - 1)]

/-- Integer specialization of the modulo-5 Waring gibonacci binomial sum for `a, b : ℤ`, `1 ≤ n`,
and `t : ℤ`. -/
theorem sum_waring_choose_div_gibonacci_eq {n : ℕ} (hn : 1 ≤ n) (a b : ℤ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ) *
          gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        2 * gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        -gibonacci a b (t + 1)
      else
        gibonacci a b (t - 1) := by
  simpa only [smul_eq_mul] using sum_waring_choose_div_zsmul_gibonacci_eq hn a b t

/-- In any additive abelian group `M`, modulo-5 evaluation of the cleared-denominator Chebyshev
gibonacci binomial sum
$\sum_{k=0}^n (-1)^{n-k} (\binom{n+k}{n-k} + \binom{n+k-1}{2k}) G_{2k+t}(a, b)$
(representing $2 n \sum_{k=0}^n \frac{(-1)^{n-k}}{n+k}\binom{n+k}{n-k} G_{2k+t}(a, b)$ without
division by $2$) for $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem two_smul_chebyshev_zsmul_gibonacci_even_eq {n : ℕ} (hn : 1 ≤ n) (a b : M) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n,
        ((-1 : ℤ) ^ (n - k) * (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : ℤ)) •
          gibonacci a b (2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        (2 : ℤ) • gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        gibonacci a b (t - 1)
      else
        -gibonacci a b (t + 1) := by
  have hfib_int : ∀ s : ℤ,
      ∑ k ∈ Finset.Icc 0 n,
          ((-1 : ℤ) ^ (n - k) * (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : ℤ)) *
            Int.fib (2 * (k : ℤ) + s) =
        if n % 5 = 0 then 2 * Int.fib s
        else if n % 5 = 1 ∨ n % 5 = 4 then Int.fib (s - 1)
        else -Int.fib (s + 1) := by
    intro s
    apply Int.cast_injective (α := ℚ)
    have hq := congr_arg ((2 : ℚ) * ·) (sum_choose_add_fib_even_eq (K := ℚ) hn s)
    rw [Finset.mul_sum] at hq
    have hlhs :
        ((∑ k ∈ Finset.Icc 0 n,
            ((-1 : ℤ) ^ (n - k) *
              (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : ℤ)) *
              Int.fib (2 * (k : ℤ) + s) : ℤ) : ℚ) =
          ∑ k ∈ Finset.Icc 0 n,
            (2 : ℚ) * ((-1 : ℚ) ^ (n - k) * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
              ((n + k).choose (n - k) : ℚ) * (Int.fib (2 * (k : ℤ) + s) : ℚ)) := by
      push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
      have h2 := two_mul_cast_div_add_mul_choose_add (K := ℚ) hn hkn
      push_cast at h2
      linear_combination -((-1 : ℚ) ^ (n - k) * (Int.fib (2 * (k : ℤ) + s) : ℚ)) * h2
    rw [hlhs, hq]
    split_ifs <;> push_cast <;> ring
  rw [sum_zsmul_gibonacci_add (s := Finset.Icc 0 n)
    (c := fun k ↦
      (-1 : ℤ) ^ (n - k) * (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : ℤ))
    (idx := fun k ↦ 2 * (k : ℤ)) a b t, hfib_int (t - 1), hfib_int t]
  split_ifs with h0 h14
  · rw [gibonacci_def a b t, smul_add, mul_smul, mul_smul]
  · rw [gibonacci_def a b (t - 1)]
  · rw [gibonacci_def a b (t + 1), show t - 1 + 1 = t by omega,
      show t + 1 - 1 = t by omega, neg_add, neg_smul, neg_smul]

end AbelianGroupSums

section CharZeroFieldSums

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- Over any vector space `M` over a characteristic-zero field `K`, modulo-5 evaluation of the
first gibonacci binomial sum
$n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k}\binom{n-k-1}{k-1} G_{n-2k+t}(a, b)$
for $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem mul_smul_sum_div_choose_gibonacci_eq {n : ℕ} (hn : 1 ≤ n) (a b : M) (t : ℤ) :
    (n : K) •
        ∑ k ∈ Finset.Icc 1 (n / 2),
          ((-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K)) •
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        gibonacci a b ((n : ℤ) + t) - ((-1 : K) ^ n * 2) • gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        gibonacci a b ((n : ℤ) + t) + (-1 : K) ^ n • gibonacci a b (t + 1)
      else
        gibonacci a b ((n : ℤ) + t) - (-1 : K) ^ n • gibonacci a b (t - 1) := by
  rw [Finset.smul_sum]
  have hcongr :
      ∑ k ∈ Finset.Icc 1 (n / 2),
          (n : K) • (((-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K)) •
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t)) =
        ∑ k ∈ Finset.Icc 1 (n / 2),
          ((n : K) * ((-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K))) •
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) :=
    Finset.sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm
  rw [hcongr, sum_smul_gibonacci_add (R := K) (s := Finset.Icc 1 (n / 2))
    (c := fun k ↦ (n : K) * ((-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K)))
    (idx := fun k ↦ (n : ℤ) - 2 * (k : ℤ)) a b t]
  have hf1 := mul_sum_div_choose_fib_eq (K := K) hn (t - 1)
  have hf2 := mul_sum_div_choose_fib_eq (K := K) hn t
  rw [Finset.mul_sum] at hf1 hf2
  simp only [mul_assoc] at hf1 hf2 ⊢
  rw [hf1, hf2]
  split_ifs with h0 h14
  · rw [gibonacci_smul_eq (R := K) a b ((n : ℤ) + t), gibonacci_smul_eq (R := K) a b t,
      show (n : ℤ) + t - 1 = (n : ℤ) + (t - 1) by omega]
    simp only [sub_smul, smul_add, mul_smul]
    abel
  · rw [gibonacci_smul_eq (R := K) a b ((n : ℤ) + t),
      gibonacci_smul_eq (R := K) a b (t + 1),
      show (n : ℤ) + t - 1 = (n : ℤ) + (t - 1) by omega,
      show t - 1 + 1 = t by omega, show t + 1 - 1 = t by omega]
    simp only [add_smul, smul_add, mul_smul]
    abel
  · rw [gibonacci_smul_eq (R := K) a b ((n : ℤ) + t),
      gibonacci_smul_eq (R := K) a b (t - 1),
      show (n : ℤ) + t - 1 = (n : ℤ) + (t - 1) by omega]
    simp only [sub_smul, smul_add, mul_smul]
    abel

/-- Scalar characteristic-zero field specialization of the first modulo-5 gibonacci binomial sum:
$n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k}\binom{n-k-1}{k-1} G_{n-2k+t}(a, b)$
for $a, b \in K$, $n \ge 1$, and $t \in \mathbb{Z}$. -/
theorem mul_sum_div_choose_gibonacci_eq {n : ℕ} (hn : 1 ≤ n) (a b : K) (t : ℤ) :
    (n : K) *
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        gibonacci a b ((n : ℤ) + t) - (-1 : K) ^ n * 2 * gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        gibonacci a b ((n : ℤ) + t) + (-1 : K) ^ n * gibonacci a b (t + 1)
      else
        gibonacci a b ((n : ℤ) + t) - (-1 : K) ^ n * gibonacci a b (t - 1) := by
  simpa only [smul_eq_mul] using mul_smul_sum_div_choose_gibonacci_eq (K := K) hn a b t

/-- Over any vector space `M` over a characteristic-zero field `K`, modulo-5 evaluation of the
Waring gibonacci binomial sum
$n \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{(-1)^{n-k}}{n-k}\binom{n-k}{k} G_{n-2k+t}(a, b)$
for $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem mul_smul_sum_waring_div_choose_gibonacci_eq {n : ℕ} (hn : 1 ≤ n) (a b : M) (t : ℤ) :
    (n : K) •
        ∑ k ∈ Finset.Icc 0 (n / 2),
          ((-1 : K) ^ (n - k) / ((n : K) - (k : K)) * ((n - k).choose k : K)) •
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        (2 : K) • gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        -gibonacci a b (t + 1)
      else
        gibonacci a b (t - 1) := by
  rw [Finset.smul_sum]
  have hcongr :
      ∑ k ∈ Finset.Icc 0 (n / 2),
          (n : K) • (((-1 : K) ^ (n - k) / ((n : K) - (k : K)) * ((n - k).choose k : K)) •
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t)) =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          ((-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K)) •
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_smul]
    congr 1
    ring
  rw [hcongr, sum_smul_gibonacci_add (R := K) (s := Finset.Icc 0 (n / 2))
    (c := fun k ↦ (-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K))
    (idx := fun k ↦ (n : ℤ) - 2 * (k : ℤ)) a b t]
  rw [sum_waring_div_choose_fib_eq (K := K) hn (t - 1),
    sum_waring_div_choose_fib_eq (K := K) hn t]
  split_ifs with h0 h14
  · rw [gibonacci_smul_eq (R := K) a b t, smul_add, mul_smul, mul_smul]
  · rw [gibonacci_smul_eq (R := K) a b (t + 1), show t - 1 + 1 = t by omega,
      show t + 1 - 1 = t by omega, neg_add, neg_smul, neg_smul]
  · rw [gibonacci_smul_eq (R := K) a b (t - 1)]

/-- Scalar characteristic-zero field specialization of the modulo-5 Waring gibonacci binomial sum:
$n \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{(-1)^{n-k}}{n-k}\binom{n-k}{k} G_{n-2k+t}(a, b)$
for $a, b \in K$, $n \ge 1$, and $t \in \mathbb{Z}$. -/
theorem mul_sum_waring_div_choose_gibonacci_eq {n : ℕ} (hn : 1 ≤ n) (a b : K) (t : ℤ) :
    (n : K) *
        ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : K) ^ (n - k) / ((n : K) - (k : K)) * ((n - k).choose k : K) *
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        2 * gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        -gibonacci a b (t + 1)
      else
        gibonacci a b (t - 1) := by
  simpa only [smul_eq_mul] using mul_smul_sum_waring_div_choose_gibonacci_eq (K := K) hn a b t

/-- Over any vector space `M` over a characteristic-zero field `K`, modulo-5 evaluation of the
Chebyshev even-subscript gibonacci binomial sum
$n \sum_{k=0}^n \frac{(-1)^{n-k}}{n+k}\binom{n+k}{n-k} G_{2k+t}(a, b)$
for $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem mul_smul_sum_choose_add_gibonacci_even_eq {n : ℕ} (hn : 1 ≤ n) (a b : M) (t : ℤ) :
    (n : K) •
        ∑ k ∈ Finset.Icc 0 n,
          ((-1 : K) ^ (n - k) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K)) •
            gibonacci a b (2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        (2 : K)⁻¹ • gibonacci a b (t - 1)
      else
        -((2 : K)⁻¹ • gibonacci a b (t + 1)) := by
  rw [Finset.smul_sum]
  have hcongr :
      ∑ k ∈ Finset.Icc 0 n,
          (n : K) • (((-1 : K) ^ (n - k) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K)) •
            gibonacci a b (2 * (k : ℤ) + t)) =
        ∑ k ∈ Finset.Icc 0 n,
          ((-1 : K) ^ (n - k) * ((n : K) / ((n : K) + (k : K))) * ((n + k).choose (n - k) : K)) •
            gibonacci a b (2 * (k : ℤ) + t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_smul]
    congr 1
    ring
  rw [hcongr, sum_smul_gibonacci_add (R := K) (s := Finset.Icc 0 n)
    (c := fun k ↦ (-1 : K) ^ (n - k) * ((n : K) / ((n : K) + (k : K))) *
      ((n + k).choose (n - k) : K))
    (idx := fun k ↦ 2 * (k : ℤ)) a b t]
  rw [sum_choose_add_fib_even_eq (K := K) hn (t - 1),
    sum_choose_add_fib_even_eq (K := K) hn t]
  split_ifs with h0 h14
  · rw [gibonacci_smul_eq (R := K) a b t]
  · rw [gibonacci_smul_eq (R := K) a b (t - 1), smul_add, ← mul_smul, ← mul_smul]
    congr 2 <;> ring
  · rw [gibonacci_smul_eq (R := K) a b (t + 1), show t - 1 + 1 = t by omega,
      show t + 1 - 1 = t by omega, smul_add, neg_add, ← neg_smul, ← neg_smul, ← mul_smul,
      ← mul_smul]
    congr 2 <;> ring

/-- Scalar characteristic-zero field specialization of the modulo-5 Chebyshev even-subscript
gibonacci binomial sum:
$n \sum_{k=0}^n \frac{(-1)^{n-k}}{n+k}\binom{n+k}{n-k} G_{2k+t}(a, b)$
for $a, b \in K$, $n \ge 1$, and $t \in \mathbb{Z}$. -/
theorem mul_sum_choose_add_gibonacci_even_eq {n : ℕ} (hn : 1 ≤ n) (a b : K) (t : ℤ) :
    (n : K) *
        ∑ k ∈ Finset.Icc 0 n,
          (-1 : K) ^ (n - k) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K) *
            gibonacci a b (2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        gibonacci a b t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        gibonacci a b (t - 1) / 2
      else
        -gibonacci a b (t + 1) / 2 := by
  have h := mul_smul_sum_choose_add_gibonacci_even_eq (K := K) hn a b t
  simpa only [smul_eq_mul, inv_mul_eq_div, neg_div] using h

end CharZeroFieldSums

end Papers.arxiv_2311_07610
