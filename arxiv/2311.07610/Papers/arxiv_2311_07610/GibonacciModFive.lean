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

/-!
# Gibonacci Linearity Transfer and Binomial Divisibility Infrastructure

Lean 4 formalization (under standard Lean axioms) of the binomial-coefficient divisibility
identities and generalized Fibonacci (`gibonacci`) linearity-transfer infrastructure underlying
the concluding modulo-5 gibonacci sum identities in Kunle Adegoke, Robert Frontczak, and Taras Goy,
*Fibonacci sums modulo 5* (`arXiv:2311.07610v1`).

For any additive abelian group `M` and initial values `a, b : M`, the integer-indexed gibonacci
sequence `gibonacci a b n = Int.fib (n - 1) • a + Int.fib n • b` satisfies `G_0 = a`,
`G_1 = b`, and `G_{n + 2} = G_n + G_{n + 1}` for all `n : ℤ`. This module proves:
1. Exact natural-number divisibility, quotient, and characteristic-zero field identities showing
   that the scaled binomial weights `(n / k) * C(n - k - 1, k - 1)` and
   `(n / (n - k)) * C(n - k, k)` (for `1 ≤ k` and `2 * k ≤ n`) both equal the integer
   `C(n - k, k) + C(n - k - 1, k - 1)`, while `2 * (n / (n + k)) * C(n + k, n - k)` (for `1 ≤ n`
   and `k ≤ n`) equals the integer `C(n + k, n - k) + C(n + k - 1, 2 * k)` (matching
   `C(n + k, n - k) + C(n + k - 1, n - k - 1)` whenever `k + 1 ≤ n` and `1` at `k = n`).
2. Module and ring specializations of `gibonacci`
   (`Papers.arxiv_2311_07610.gibonacci_zero_one_ring`,
   `Papers.arxiv_2311_07610.gibonacci_two_one_ring`), closed-form evaluations and non-equality
   witnesses for the swapped initial pairs `(1, 0)` and `(1, 2)`, finite-sum linearity transfer
   lemmas over arbitrary additive abelian groups, modules, and rings, and cleared-integer sum
   reductions for all three modulo-5 gibonacci summation families.

## Main declarations

- **Binomial-coefficient divisibility and characteristic-zero field identities**:
  - `Papers.arxiv_2311_07610.sub_mul_choose_add_choose_pred`,
    `Papers.arxiv_2311_07610.mul_choose_add_choose_pred`
  - `Papers.arxiv_2311_07610.dvd_mul_choose_sub_sub_one`,
    `Papers.arxiv_2311_07610.mul_choose_sub_sub_one_div`
  - `Papers.arxiv_2311_07610.sub_dvd_mul_choose_sub`,
    `Papers.arxiv_2311_07610.mul_choose_sub_div_sub`
  - `Papers.arxiv_2311_07610.add_mul_choose_add_choose_pred`,
    `Papers.arxiv_2311_07610.add_mul_choose_add_choose_two_mul`
  - `Papers.arxiv_2311_07610.add_dvd_two_mul_mul_choose_add`,
    `Papers.arxiv_2311_07610.two_mul_mul_choose_add_div_add`
  - `Papers.arxiv_2311_07610.cast_div_mul_choose_sub_sub_one`,
    `Papers.arxiv_2311_07610.cast_div_sub_mul_choose_sub`,
    `Papers.arxiv_2311_07610.cast_div_mul_choose_sub_sub_one_eq`
  - `Papers.arxiv_2311_07610.two_mul_cast_div_add_mul_choose_add`,
    `Papers.arxiv_2311_07610.two_mul_cast_div_add_mul_choose_add_of_lt`
- **Gibonacci specializations, prose-swap evaluations, and finite-sum linearity transfer**:
  - `Papers.arxiv_2311_07610.gibonacci_smul_eq`,
    `Papers.arxiv_2311_07610.gibonacci_zero_one_ring`,
    `Papers.arxiv_2311_07610.gibonacci_two_one_ring`
  - `Papers.arxiv_2311_07610.gibonacci_one_zero`, `Papers.arxiv_2311_07610.gibonacci_one_two`,
    `Papers.arxiv_2311_07610.gibonacci_one_zero_ne_fib`,
    `Papers.arxiv_2311_07610.gibonacci_one_two_ne_lucas`
  - `Papers.arxiv_2311_07610.sum_zsmul_gibonacci_add`,
    `Papers.arxiv_2311_07610.sum_smul_gibonacci_add`,
    `Papers.arxiv_2311_07610.sum_mul_gibonacci_add`
  - `Papers.arxiv_2311_07610.gibonacci_first_sum_smul_eq_zsmul`,
    `Papers.arxiv_2311_07610.gibonacci_waring_sum_smul_eq_zsmul`,
    `Papers.arxiv_2311_07610.gibonacci_two_smul_chebyshev_sum_smul_eq_zsmul`,
    `Papers.arxiv_2311_07610.gibonacci_waring_sum_eq_sub_first_sum`

## Source correspondence

- `arXiv:2311.07610v1`, Section 6 (Concluding comments, lines 937–962):
  - Recurrence setup $G_0 = a$, $G_1 = b$, $G_n = G_{n - 1} + G_{n - 2}$ and specializations to
    Fibonacci and Lucas sequences (lines 938–939):
    `Papers.arxiv_2311_07610.gibonacci_smul_eq`,
    `Papers.arxiv_2311_07610.gibonacci_zero_one_ring`,
    `Papers.arxiv_2311_07610.gibonacci_two_one_ring`,
    `Papers.arxiv_2311_07610.gibonacci_one_zero`,
    `Papers.arxiv_2311_07610.gibonacci_one_two`,
    `Papers.arxiv_2311_07610.gibonacci_one_zero_ne_fib`,
    `Papers.arxiv_2311_07610.gibonacci_one_two_ne_lucas`.
  - Integrality of binomial weights and linear-combination reduction from `Int.fib` to
    `gibonacci` for the three modulo-5 gibonacci summation families (lines 940–962):
    `Papers.arxiv_2311_07610.sub_mul_choose_add_choose_pred`,
    `Papers.arxiv_2311_07610.mul_choose_add_choose_pred`,
    `Papers.arxiv_2311_07610.dvd_mul_choose_sub_sub_one`,
    `Papers.arxiv_2311_07610.mul_choose_sub_sub_one_div`,
    `Papers.arxiv_2311_07610.sub_dvd_mul_choose_sub`,
    `Papers.arxiv_2311_07610.mul_choose_sub_div_sub`,
    `Papers.arxiv_2311_07610.add_mul_choose_add_choose_pred`,
    `Papers.arxiv_2311_07610.add_mul_choose_add_choose_two_mul`,
    `Papers.arxiv_2311_07610.add_dvd_two_mul_mul_choose_add`,
    `Papers.arxiv_2311_07610.two_mul_mul_choose_add_div_add`,
    `Papers.arxiv_2311_07610.cast_div_mul_choose_sub_sub_one`,
    `Papers.arxiv_2311_07610.cast_div_sub_mul_choose_sub`,
    `Papers.arxiv_2311_07610.cast_div_mul_choose_sub_sub_one_eq`,
    `Papers.arxiv_2311_07610.two_mul_cast_div_add_mul_choose_add`,
    `Papers.arxiv_2311_07610.two_mul_cast_div_add_mul_choose_add_of_lt`,
    `Papers.arxiv_2311_07610.sum_zsmul_gibonacci_add`,
    `Papers.arxiv_2311_07610.sum_smul_gibonacci_add`,
    `Papers.arxiv_2311_07610.sum_mul_gibonacci_add`,
    `Papers.arxiv_2311_07610.gibonacci_first_sum_smul_eq_zsmul`,
    `Papers.arxiv_2311_07610.gibonacci_waring_sum_smul_eq_zsmul`,
    `Papers.arxiv_2311_07610.gibonacci_two_smul_chebyshev_sum_smul_eq_zsmul`,
    `Papers.arxiv_2311_07610.gibonacci_waring_sum_eq_sub_first_sum`.

## Formalization Notes

- In Section 6 (lines 938–939 of `arXiv:2311.07610v1`), after defining $G_n$ with initial values
  $G_0 = a$ and $G_1 = b$, the prose remark swaps the initial pairs for the Fibonacci and Lucas
  specializations, writing $(a, b) = (1, 0)$ for $F_n$ and $(a, b) = (1, 2)$ for $L_n$. Since
  $F_0 = 0, F_1 = 1$ and $L_0 = 2, L_1 = 1$, $F_n$ corresponds to $(a, b) = (0, 1)$
  (`gibonacci_zero_one`, `Papers.arxiv_2311_07610.gibonacci_zero_one_ring`) and $L_n$
  corresponds to $(a, b) = (2, 1)$ (`gibonacci_two_one`,
  `Papers.arxiv_2311_07610.gibonacci_two_one_ring`), whereas $G_n(1, 0) = F_{n - 1}$
  (`Papers.arxiv_2311_07610.gibonacci_one_zero`,
  `Papers.arxiv_2311_07610.gibonacci_one_zero_ne_fib`) and $G_n(1, 2) = F_{n + 2}$
  (`Papers.arxiv_2311_07610.gibonacci_one_two`,
  `Papers.arxiv_2311_07610.gibonacci_one_two_ne_lucas`). All three displayed modulo-5 gibonacci
  identities on lines 940–962 hold as stated for arbitrary $a$ and $b$.
-/

public section

namespace Papers.arxiv_2311_07610

/-! ### Exact binomial-coefficient divisibility and characteristic-zero field identities -/

private lemma sub_mul_choose_sub_sub_one {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (n - k) * (n - k - 1).choose (k - 1) = (n - k).choose k * k := by
  have h := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
  rwa [show n - k - 1 + 1 = n - k by omega, show k - 1 + 1 = k by omega] at h

/-- For `1 ≤ k` and `2 * k ≤ n`, multiplying the companion Lucas binomial weight
`C(n - k, k) + C(n - k - 1, k - 1)` by `n - k` yields `n * C(n - k, k)`. -/
theorem sub_mul_choose_add_choose_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (n - k) * ((n - k).choose k + (n - k - 1).choose (k - 1)) = n * (n - k).choose k := by
  have h := sub_mul_choose_sub_sub_one hk hkn
  calc
    (n - k) * ((n - k).choose k + (n - k - 1).choose (k - 1))
      = (n - k) * (n - k).choose k + (n - k) * (n - k - 1).choose (k - 1) := mul_add _ _ _
    _ = (n - k) * (n - k).choose k + (n - k).choose k * k := by rw [h]
    _ = (n - k + k) * (n - k).choose k := by ring
    _ = n * (n - k).choose k := by rw [show n - k + k = n by omega]

/-- For `1 ≤ k` and `2 * k ≤ n`, multiplying `C(n - k, k) + C(n - k - 1, k - 1)` by `k` yields
`n * C(n - k - 1, k - 1)`. -/
theorem mul_choose_add_choose_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    k * ((n - k).choose k + (n - k - 1).choose (k - 1)) = n * (n - k - 1).choose (k - 1) := by
  have h := sub_mul_choose_sub_sub_one hk hkn
  calc
    k * ((n - k).choose k + (n - k - 1).choose (k - 1))
      = (n - k).choose k * k + k * (n - k - 1).choose (k - 1) := by ring
    _ = (n - k) * (n - k - 1).choose (k - 1) + k * (n - k - 1).choose (k - 1) := by rw [← h]
    _ = (n - k + k) * (n - k - 1).choose (k - 1) := by ring
    _ = n * (n - k - 1).choose (k - 1) := by rw [show n - k + k = n by omega]

/-- For `1 ≤ k` and `2 * k ≤ n`, `k` divides `n * C(n - k - 1, k - 1)`. -/
theorem dvd_mul_choose_sub_sub_one {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    k ∣ n * (n - k - 1).choose (k - 1) :=
  ⟨(n - k).choose k + (n - k - 1).choose (k - 1), (mul_choose_add_choose_pred hk hkn).symm⟩

/-- Exact natural quotient `(n * C(n - k - 1, k - 1)) / k = C(n - k, k) + C(n - k - 1, k - 1)`
for `1 ≤ k` and `2 * k ≤ n`. -/
theorem mul_choose_sub_sub_one_div {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n * (n - k - 1).choose (k - 1) / k = (n - k).choose k + (n - k - 1).choose (k - 1) := by
  rw [← mul_choose_add_choose_pred hk hkn, Nat.mul_div_right _ (by omega)]

/-- For `2 * k ≤ n`, `n - k` divides `n * C(n - k, k)`. -/
theorem sub_dvd_mul_choose_sub {n k : ℕ} (hkn : 2 * k ≤ n) :
    n - k ∣ n * (n - k).choose k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · exact ⟨(n - k).choose k + (n - k - 1).choose (k - 1),
      (sub_mul_choose_add_choose_pred hk hkn).symm⟩

/-- Exact natural quotient `(n * C(n - k, k)) / (n - k) = C(n - k, k) + C(n - k - 1, k - 1)` for
`1 ≤ k` and `2 * k ≤ n`. -/
theorem mul_choose_sub_div_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n * (n - k).choose k / (n - k) = (n - k).choose k + (n - k - 1).choose (k - 1) := by
  rw [← sub_mul_choose_add_choose_pred hk hkn, Nat.mul_div_right _ (by omega)]

/-- For `k + 1 ≤ n`, multiplying `C(n + k, n - k) + C(n + k - 1, n - k - 1)` by `n + k` yields
`2 * n * C(n + k, n - k)`. -/
theorem add_mul_choose_add_choose_pred {n k : ℕ} (hkn : k + 1 ≤ n) :
    (n + k) * ((n + k).choose (n - k) + (n + k - 1).choose (n - k - 1)) =
      2 * n * (n + k).choose (n - k) := by
  have h := Nat.add_one_mul_choose_eq (n + k - 1) (n - k - 1)
  rw [show n + k - 1 + 1 = n + k by omega, show n - k - 1 + 1 = n - k by omega] at h
  calc
    (n + k) * ((n + k).choose (n - k) + (n + k - 1).choose (n - k - 1))
      = (n + k) * (n + k).choose (n - k) + (n + k) * (n + k - 1).choose (n - k - 1) := mul_add _ _ _
    _ = (n + k) * (n + k).choose (n - k) + (n + k).choose (n - k) * (n - k) := by rw [h]
    _ = (n + k + (n - k)) * (n + k).choose (n - k) := by ring
    _ = 2 * n * (n + k).choose (n - k) := by rw [show n + k + (n - k) = 2 * n by omega]

/-- Uniformly across all `1 ≤ n` and `k ≤ n` (including `k = n` without subtraction underflow),
multiplying `C(n + k, n - k) + C(n + k - 1, 2 * k)` by `n + k` yields
`2 * n * C(n + k, n - k)`. -/
theorem add_mul_choose_add_choose_two_mul {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (n + k) * ((n + k).choose (n - k) + (n + k - 1).choose (2 * k)) =
      2 * n * (n + k).choose (n - k) := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have hzero : (k + k - 1).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [Nat.sub_self, Nat.choose_zero_right, hzero]
    ring
  · have hsymm : (n + k - 1).choose (2 * k) = (n + k - 1).choose (n - k - 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hsymm]
    exact add_mul_choose_add_choose_pred hlt

/-- For `1 ≤ n` and `k ≤ n`, `n + k` divides `2 * n * C(n + k, n - k)`. -/
theorem add_dvd_two_mul_mul_choose_add {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    n + k ∣ 2 * n * (n + k).choose (n - k) :=
  ⟨(n + k).choose (n - k) + (n + k - 1).choose (2 * k),
    (add_mul_choose_add_choose_two_mul hn hkn).symm⟩

/-- Exact natural quotient
`(2 * n * C(n + k, n - k)) / (n + k) = C(n + k, n - k) + C(n + k - 1, 2 * k)` for `1 ≤ n` and
`k ≤ n`. -/
theorem two_mul_mul_choose_add_div_add {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    2 * n * (n + k).choose (n - k) / (n + k) =
      (n + k).choose (n - k) + (n + k - 1).choose (2 * k) := by
  rw [← add_mul_choose_add_choose_two_mul hn hkn, Nat.mul_div_right _ (by omega)]

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- In any characteristic-zero field `K`, `(n / k) * C(n - k - 1, k - 1)` equals the cast of the
natural number `C(n - k, k) + C(n - k - 1, k - 1)` whenever `1 ≤ k` and `2 * k ≤ n`. -/
theorem cast_div_mul_choose_sub_sub_one {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (n : K) / (k : K) * ((n - k - 1).choose (k - 1) : K) =
      (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : K) := by
  have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat :
      (k : K) * (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : K) =
        (n : K) * ((n - k - 1).choose (k - 1) : K) := by
    exact_mod_cast mul_choose_add_choose_pred hk hkn
  rw [div_mul_eq_mul_div, div_eq_iff hk0, mul_comm _ (k : K), hnat]

/-- In any characteristic-zero field `K`, `(n / (n - k)) * C(n - k, k)` equals the cast of the
natural number `C(n - k, k) + C(n - k - 1, k - 1)` whenever `1 ≤ k` and `2 * k ≤ n`. -/
theorem cast_div_sub_mul_choose_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (n : K) / ((n : K) - (k : K)) * ((n - k).choose k : K) =
      (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : K) := by
  have hsub : (n : K) - (k : K) = ((n - k : ℕ) : K) := (Nat.cast_sub (by omega)).symm
  have hnk0 : ((n - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat :
      ((n - k : ℕ) : K) * (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : K) =
        (n : K) * ((n - k).choose k : K) := by
    exact_mod_cast sub_mul_choose_add_choose_pred hk hkn
  rw [hsub, div_mul_eq_mul_div, div_eq_iff hnk0, mul_comm _ ((n - k : ℕ) : K), hnat]

/-- In any characteristic-zero field `K`, the two scaled binomial weights
`(n / k) * C(n - k - 1, k - 1)` and `(n / (n - k)) * C(n - k, k)` coincide for `1 ≤ k` and
`2 * k ≤ n`. -/
theorem cast_div_mul_choose_sub_sub_one_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (n : K) / (k : K) * ((n - k - 1).choose (k - 1) : K) =
      (n : K) / ((n : K) - (k : K)) * ((n - k).choose k : K) :=
  (cast_div_mul_choose_sub_sub_one hk hkn).trans (cast_div_sub_mul_choose_sub hk hkn).symm

/-- In any characteristic-zero field `K`, `2 * ((n / (n + k)) * C(n + k, n - k))` equals the cast
of the natural number `C(n + k, n - k) + C(n + k - 1, 2 * k)` across all `1 ≤ n` and `k ≤ n`. -/
theorem two_mul_cast_div_add_mul_choose_add {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    2 * ((n : K) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K)) =
      (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : K) := by
  have hadd : (n : K) + (k : K) = ((n + k : ℕ) : K) := (Nat.cast_add n k).symm
  have hnk0 : ((n + k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat :
      ((n + k : ℕ) : K) * (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : K) =
        2 * (n : K) * ((n + k).choose (n - k) : K) := by
    exact_mod_cast add_mul_choose_add_choose_two_mul hn hkn
  have hdiv :
      2 * ((n : K) / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K)) =
        2 * (n : K) * ((n + k).choose (n - k) : K) / ((n + k : ℕ) : K) := by
    ring
  rw [hadd, hdiv, div_eq_iff hnk0, mul_comm _ ((n + k : ℕ) : K), hnat]

/-- In any characteristic-zero field `K`, `2 * ((n / (n + k)) * C(n + k, n - k))` equals the cast
of `C(n + k, n - k) + C(n + k - 1, n - k - 1)` whenever `k + 1 ≤ n`. -/
theorem two_mul_cast_div_add_mul_choose_add_of_lt {n k : ℕ} (hkn : k + 1 ≤ n) :
    2 * ((n : K) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K)) =
      (((n + k).choose (n - k) + (n + k - 1).choose (n - k - 1) : ℕ) : K) := by
  have hsymm : (n + k - 1).choose (2 * k) = (n + k - 1).choose (n - k - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [two_mul_cast_div_add_mul_choose_add (by omega) (by omega), hsymm]

end CharZeroField

/-! ### Gibonacci specializations, prose-swap evaluations, and finite-sum linearity transfer -/

/-- Over any `R`-module `M`, `gibonacci a b n` expands as
`(Int.fib (n - 1) : R) • a + (Int.fib n : R) • b`. -/
theorem gibonacci_smul_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (a b : M) (n : ℤ) :
    gibonacci a b n = (Int.fib (n - 1) : R) • a + (Int.fib n : R) • b := by
  rw [gibonacci_def, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

/-- In any ring `R`, the gibonacci sequence with initial values `(0, 1)` equals `(Int.fib n : R)`.
-/
theorem gibonacci_zero_one_ring {R : Type*} [Ring R] (n : ℤ) :
    gibonacci (0 : R) 1 n = (Int.fib n : R) := by
  rw [gibonacci_ring_eq, mul_zero, mul_one, zero_add]

/-- In any ring `R`, the gibonacci sequence with initial values `(2, 1)` equals
`(Int.lucas n : R)`. -/
theorem gibonacci_two_one_ring {R : Type*} [Ring R] (n : ℤ) :
    gibonacci (2 : R) 1 n = (Int.lucas n : R) := by
  have h := map_gibonacci (Int.castRingHom R) (2 : ℤ) 1 n
  rw [gibonacci_two_one] at h
  simpa using h.symm

/-- With initial values `(1, 0)`, `gibonacci (1 : ℤ) 0 n` equals the shifted Fibonacci number
`Int.fib (n - 1)` for all `n : ℤ`. -/
theorem gibonacci_one_zero (n : ℤ) : gibonacci (1 : ℤ) 0 n = Int.fib (n - 1) := by
  rw [gibonacci_def, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- With initial values `(1, 2)`, `gibonacci (1 : ℤ) 2 n` equals the shifted Fibonacci number
`Int.fib (n + 2)` for all `n : ℤ`. -/
theorem gibonacci_one_two (n : ℤ) : gibonacci (1 : ℤ) 2 n = Int.fib (n + 2) := by
  rw [gibonacci_def, smul_eq_mul, smul_eq_mul]
  have h1 : Int.fib (n + 1) = Int.fib (n - 1) + Int.fib n := by
    simpa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] using
      Int.fib_add_two (n - 1)
  have h2 := Int.fib_add_two n
  omega

/-- Discrepancy witness for swapped initial values `(1, 0)`: `gibonacci (1 : ℤ) 0 ≠ Int.fib`. -/
theorem gibonacci_one_zero_ne_fib : gibonacci (1 : ℤ) 0 ≠ Int.fib := by
  intro h
  have h0 : gibonacci (1 : ℤ) 0 0 = Int.fib 0 := congrFun h 0
  simp at h0

/-- Discrepancy witness for swapped initial values `(1, 2)`:
`gibonacci (1 : ℤ) 2 ≠ Int.lucas`. -/
theorem gibonacci_one_two_ne_lucas : gibonacci (1 : ℤ) 2 ≠ Int.lucas := by
  intro h
  have h0 : gibonacci (1 : ℤ) 2 0 = Int.lucas 0 := congrFun h 0
  simp at h0

/-- In any additive abelian group `M`, any `ℤ`-weighted finite sum of shifted gibonacci terms
decomposes into the corresponding `Int.fib` sums at `t - 1` and `t` acting on `a` and `b`. -/
theorem sum_zsmul_gibonacci_add {ι M : Type*} [AddCommGroup M] (s : Finset ι) (c : ι → ℤ)
    (idx : ι → ℤ) (a b : M) (t : ℤ) :
    ∑ i ∈ s, c i • gibonacci a b (idx i + t) =
      (∑ i ∈ s, c i * Int.fib (idx i + (t - 1))) • a +
        (∑ i ∈ s, c i * Int.fib (idx i + t)) • b := by
  simp_rw [gibonacci_def, smul_add, ← mul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    add_sub_assoc]

/-- Over any `R`-module `M`, any `R`-weighted finite sum of shifted gibonacci terms decomposes
into the corresponding `(Int.fib · : R)` sums at `t - 1` and `t` acting on `a` and `b`. -/
theorem sum_smul_gibonacci_add {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (c : ι → R) (idx : ι → ℤ) (a b : M) (t : ℤ) :
    ∑ i ∈ s, c i • gibonacci a b (idx i + t) =
      (∑ i ∈ s, c i * (Int.fib (idx i + (t - 1)) : R)) • a +
        (∑ i ∈ s, c i * (Int.fib (idx i + t) : R)) • b := by
  simp_rw [gibonacci_smul_eq (R := R), smul_add, ← mul_smul, Finset.sum_add_distrib,
    ← Finset.sum_smul, add_sub_assoc]

/-- In any ring `R`, any left-multiplied finite sum of shifted gibonacci terms decomposes into the
corresponding `(Int.fib · : R)` sums at `t - 1` and `t` multiplying `a` and `b`. -/
theorem sum_mul_gibonacci_add {ι R : Type*} [Ring R] (s : Finset ι) (c : ι → R) (idx : ι → ℤ)
    (a b : R) (t : ℤ) :
    ∑ i ∈ s, c i * gibonacci a b (idx i + t) =
      (∑ i ∈ s, c i * (Int.fib (idx i + (t - 1)) : R)) * a +
        (∑ i ∈ s, c i * (Int.fib (idx i + t) : R)) * b := by
  simpa only [smul_eq_mul] using sum_smul_gibonacci_add s c idx a b t

section CharZeroModuleSums

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- Over any vector space `M` over a characteristic-zero field `K`, the first gibonacci binomial
sum `(n : K) • ∑_{k = 1}^{⌊n / 2⌋} ((-1)^{k - 1} / k * C(n - k - 1, k - 1)) • G_{n - 2k + t}`
coincides with the division-free integer-weighted sum using `C(n - k, k) + C(n - k - 1, k - 1)`. -/
theorem gibonacci_first_sum_smul_eq_zsmul (n : ℕ) (a b : M) (t : ℤ) :
    (n : K) •
        ∑ k ∈ Finset.Icc 1 (n / 2),
          ((-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K)) •
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        ((-1 : ℤ) ^ (k - 1) * (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : ℤ)) •
          gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hkn : 2 * k ≤ n := by omega
  have hcoeff :
      (n : K) * ((-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K)) =
        (((-1 : ℤ) ^ (k - 1) *
            (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : ℤ) : ℤ) : K) := by
    calc
      (n : K) * ((-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K))
        = (-1 : K) ^ (k - 1) *
            ((n : K) / (k : K) * ((n - k - 1).choose (k - 1) : K)) := by ring
      _ = (-1 : K) ^ (k - 1) *
            (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : K) := by
          rw [cast_div_mul_choose_sub_sub_one hk1 hkn]
      _ = (((-1 : ℤ) ^ (k - 1) *
            (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : ℤ) : ℤ) : K) := by
          push_cast
          ring
  rw [← mul_smul, hcoeff, Int.cast_smul_eq_zsmul]

/-- Over any vector space `M` over a characteristic-zero field `K` and `1 ≤ n`, the Waring
gibonacci binomial sum
`(n : K) • ∑_{k = 0}^{⌊n / 2⌋} ((-1)^{n - k} / (n - k) * C(n - k, k)) • G_{n - 2k + t}` reduces to
`(-1)^n • G_{n + t}` minus `(-1)^n` times the division-free integer-weighted first sum. -/
theorem gibonacci_waring_sum_smul_eq_zsmul {n : ℕ} (hn : 1 ≤ n) (a b : M) (t : ℤ) :
    (n : K) •
        ∑ k ∈ Finset.Icc 0 (n / 2),
          ((-1 : K) ^ (n - k) / ((n : K) - (k : K)) * ((n - k).choose k : K)) •
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      (-1 : ℤ) ^ n • gibonacci a b ((n : ℤ) + t) -
        (-1 : ℤ) ^ n •
          ∑ k ∈ Finset.Icc 1 (n / 2),
            ((-1 : ℤ) ^ (k - 1) * (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : ℤ)) •
              gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) := by
  have hsplit : Finset.Icc 0 (n / 2) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 (n / 2) := by simp
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsplit, Finset.sum_insert hnotmem, smul_add]
  have hterm0 :
      (n : K) •
          (((-1 : K) ^ (n - 0) / ((n : K) - ((0 : ℕ) : K)) * ((n - 0).choose 0 : K)) •
            gibonacci a b ((n : ℤ) - 2 * ((0 : ℕ) : ℤ) + t)) =
        (-1 : ℤ) ^ n • gibonacci a b ((n : ℤ) + t) := by
    have hc0 :
        (n : K) * ((-1 : K) ^ (n - 0) / ((n : K) - ((0 : ℕ) : K)) * ((n - 0).choose 0 : K)) =
          (((-1 : ℤ) ^ n : ℤ) : K) := by
      simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      exact mul_div_cancel₀ _ hn0
    rw [← mul_smul, hc0, Int.cast_smul_eq_zsmul]
    simp
  have hrest :
      (n : K) •
          ∑ k ∈ Finset.Icc 1 (n / 2),
            ((-1 : K) ^ (n - k) / ((n : K) - (k : K)) * ((n - k).choose k : K)) •
              gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
        -((-1 : ℤ) ^ n •
            ∑ k ∈ Finset.Icc 1 (n / 2),
              ((-1 : ℤ) ^ (k - 1) * (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : ℤ)) •
                gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t)) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hkn : 2 * k ≤ n := by omega
    have hsign : (-1 : K) ^ (n - k) = -((-1 : K) ^ n * (-1 : K) ^ (k - 1)) := by
      have hsq : (-1 : K) ^ (k - 1) * (-1 : K) ^ (k - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      have hn_eq : (-1 : K) ^ n = (-1 : K) ^ (n - k) * (-1 : K) ^ (k - 1) * (-1 : K) := by
        conv_lhs => rw [show n = (n - k) + (k - 1) + 1 by omega]
        rw [pow_add, pow_add, pow_one]
      calc
        (-1 : K) ^ (n - k)
          = (-1 : K) ^ (n - k) * ((-1 : K) ^ (k - 1) * (-1 : K) ^ (k - 1)) := by
            rw [hsq, mul_one]
        _ = -(((-1 : K) ^ (n - k) * (-1 : K) ^ (k - 1) * (-1 : K)) * (-1 : K) ^ (k - 1)) := by
            ring
        _ = -((-1 : K) ^ n * (-1 : K) ^ (k - 1)) := by rw [hn_eq]
    have hcoeff :
        (n : K) * ((-1 : K) ^ (n - k) / ((n : K) - (k : K)) * ((n - k).choose k : K)) =
          -(((-1 : ℤ) ^ n * ((-1 : ℤ) ^ (k - 1) *
              (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : ℤ)) : ℤ) : K) := by
      calc
        (n : K) * ((-1 : K) ^ (n - k) / ((n : K) - (k : K)) * ((n - k).choose k : K))
          = (-1 : K) ^ (n - k) *
              ((n : K) / ((n : K) - (k : K)) * ((n - k).choose k : K)) := by ring
        _ = -((-1 : K) ^ n * (-1 : K) ^ (k - 1)) *
              (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : K) := by
            rw [hsign, cast_div_sub_mul_choose_sub hk1 hkn]
        _ = -(((-1 : ℤ) ^ n * ((-1 : ℤ) ^ (k - 1) *
              (((n - k).choose k + (n - k - 1).choose (k - 1) : ℕ) : ℤ)) : ℤ) : K) := by
            push_cast
            ring
    rw [← mul_smul, hcoeff, neg_smul, Int.cast_smul_eq_zsmul, mul_smul]
  rw [hterm0, hrest, sub_eq_add_neg]

/-- Over any vector space `M` over a characteristic-zero field `K` and `1 ≤ n`, twice the
Chebyshev gibonacci binomial sum
`2 • ((n : K) • ∑_{k = 0}^n ((-1)^{n - k} / (n + k) * C(n + k, n - k)) • G_{2k + t})` coincides
with the division-free integer-weighted sum using `C(n + k, n - k) + C(n + k - 1, 2 * k)`. -/
theorem gibonacci_two_smul_chebyshev_sum_smul_eq_zsmul {n : ℕ} (hn : 1 ≤ n) (a b : M) (t : ℤ) :
    (2 : ℤ) •
        ((n : K) •
          ∑ k ∈ Finset.Icc 0 n,
            ((-1 : K) ^ (n - k) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K)) •
              gibonacci a b (2 * (k : ℤ) + t)) =
      ∑ k ∈ Finset.Icc 0 n,
        ((-1 : ℤ) ^ (n - k) * (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : ℤ)) •
          gibonacci a b (2 * (k : ℤ) + t) := by
  rw [← Int.cast_smul_eq_zsmul K, Int.cast_two, ← mul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
  have hcoeff :
      (2 : K) * (n : K) *
          ((-1 : K) ^ (n - k) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K)) =
        (((-1 : ℤ) ^ (n - k) *
            (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : ℤ) : ℤ) : K) := by
    calc
      (2 : K) * (n : K) *
          ((-1 : K) ^ (n - k) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K))
        = (-1 : K) ^ (n - k) *
            (2 * ((n : K) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K))) := by ring
      _ = (-1 : K) ^ (n - k) *
            (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : K) := by
          rw [two_mul_cast_div_add_mul_choose_add hn hkn]
      _ = (((-1 : ℤ) ^ (n - k) *
            (((n + k).choose (n - k) + (n + k - 1).choose (2 * k) : ℕ) : ℤ) : ℤ) : K) := by
          push_cast
          ring
  rw [← mul_smul, hcoeff, Int.cast_smul_eq_zsmul]

end CharZeroModuleSums

/-- In any characteristic-zero field `K` and `1 ≤ n`, the Waring gibonacci sum
`(n : K) * ∑_{k = 0}^{⌊n / 2⌋} (-1)^{n - k} / (n - k) * C(n - k, k) * G_{n - 2k + t}` equals
`(-1)^n * G_{n + t}` minus `(-1)^n` times the first gibonacci sum
`(n : K) * ∑_{k = 1}^{⌊n / 2⌋} (-1)^{k - 1} / k * C(n - k - 1, k - 1) * G_{n - 2k + t}`. -/
theorem gibonacci_waring_sum_eq_sub_first_sum {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (a b : K) (t : ℤ) :
    (n : K) *
        ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : K) ^ (n - k) / ((n : K) - (k : K)) * ((n - k).choose k : K) *
            gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t) =
      (-1 : K) ^ n * gibonacci a b ((n : ℤ) + t) -
        (-1 : K) ^ n *
          ((n : K) *
            ∑ k ∈ Finset.Icc 1 (n / 2),
              (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
                gibonacci a b ((n : ℤ) - 2 * (k : ℤ) + t)) := by
  have hw := gibonacci_waring_sum_smul_eq_zsmul (K := K) hn a b t
  have hf := gibonacci_first_sum_smul_eq_zsmul (K := K) n a b t
  rw [← hf] at hw
  simpa only [smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hw

/-! ### Concrete rational benchmark evaluations on a non-Fibonacci, non-Lucas gibonacci sequence -/

/-- Non-trivial benchmark check of the three modulo-5 gibonacci sum identities over `ℚ` on the
gibonacci sequence `G_n(3, 7)` across residue classes `n = 5` (`0 mod 5`), `n = 4` (`4 mod 5`),
and `n = 3` (`3 mod 5`) at shift `t = 1`. -/
example :
    let G : ℤ → ℚ := gibonacci (3 : ℚ) 7
    (5 : ℚ) * (∑ k ∈ Finset.Icc (1 : ℕ) (5 / 2),
        (-1 : ℚ) ^ (k - 1) / (k : ℚ) * ((5 - k - 1).choose (k - 1) : ℚ) *
          G ((5 : ℤ) - 2 * (k : ℤ) + 1)) =
      G 6 - (-1 : ℚ) ^ 5 * 2 * G 1 ∧
    (4 : ℚ) * (∑ k ∈ Finset.Icc (0 : ℕ) (4 / 2),
        (-1 : ℚ) ^ (4 - k) / ((4 : ℚ) - (k : ℚ)) * ((4 - k).choose k : ℚ) *
          G ((4 : ℤ) - 2 * (k : ℤ) + 1)) =
      -G 2 ∧
    (3 : ℚ) * (∑ k ∈ Finset.Icc (0 : ℕ) 3,
        (-1 : ℚ) ^ (3 - k) / ((3 : ℚ) + (k : ℚ)) * ((3 + k).choose (3 - k) : ℚ) *
          G (2 * (k : ℤ) + 1)) =
      -G 2 / 2 := by
  have hf :
      Int.fib 0 = 0 ∧ Int.fib 1 = 1 ∧ Int.fib 2 = 1 ∧ Int.fib 3 = 2 ∧
        Int.fib 4 = 3 ∧ Int.fib 5 = 5 ∧ Int.fib 6 = 8 ∧ Int.fib 7 = 13 := by
    decide
  rcases hf with ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  norm_num [gibonacci_ring_eq, Finset.sum_Icc_succ_top, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7,
    Nat.choose]

end Papers.arxiv_2311_07610
