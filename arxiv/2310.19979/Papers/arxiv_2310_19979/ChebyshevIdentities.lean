module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev Polynomial Identities and Unimodular Reductions

Inhomogeneous second-order linear recurrences, product-to-sum identities, and `SL₂(R)` column
reductions for Lickorish's Chebyshev polynomials of the second kind `Polynomial.Chebyshev.S`
(`S_0 = 1`, `S_1 = X`, `S_{n+2} = X * S_{n+1} - S_n`) and first kind `Polynomial.Chebyshev.C`
(`C_0 = 2`, `C_1 = X`, `C_{n+2} = X * C_{n+1} - C_n`).

## Main declarations

- `Papers.arxiv_2310_19979.chebS`: evaluation `(Polynomial.Chebyshev.S R n).eval z`.
- `Papers.arxiv_2310_19979.chebC`: evaluation `(Polynomial.Chebyshev.C R n).eval z`.
- `Papers.arxiv_2310_19979.linear_recurrence_eq_chebS_sum`: closed form for second-order
  inhomogeneous recurrences `P (n + 2) = z * P (n + 1) - P n + c (n + 2)` in terms of `chebS`.
- `Papers.arxiv_2310_19979.chebS_mul_chebC`, `Papers.arxiv_2310_19979.chebS_mul_chebS_nat`,
  `Papers.arxiv_2310_19979.chebS_mul_self_add_pred`,
  `Papers.arxiv_2310_19979.chebS_mul_self_add_succ`,
  `Papers.arxiv_2310_19979.chebS_two_mul`,
  `Papers.arxiv_2310_19979.chebS_two_mul_add_one`: product-to-sum and double-index identities.
- `Papers.arxiv_2310_19979.chebS_pair_sl2_reduce`,
  `Papers.arxiv_2310_19979.chebS_consecutive_sum_pair_sl2_reduce`: unimodular `SL₂(R)` column
  reductions for `(S_k(z), S_{k-1}(z))` and `(S_k(z) + S_{k-1}(z), S_{k-1}(z) + S_{k-2}(z))`.

## Source correspondence

- `ArXiv-Cheb-Fib.tex` (`arXiv:2310.19979`):
  - `\label{chebdef}`: `chebS`, `chebS_zero`, `chebS_one`, `chebS_neg_one`, `chebS_add_two`.
  - `\label{recursion}`: `linear_recurrence_eq_chebS_sum`.
  - `\label{chebident}` (1)–(5): `chebC_mul_chebC`, `chebS_mul_chebC`, `chebS_mul_chebS_nat`,
    `chebS_mul_self_add_pred`, `chebS_mul_self_add_succ`.
  - `\label{sumtoprod}`: `sum_range_chebS_even`, `sum_range_chebS_odd` (Corollary 3.11 states
    `\sum_{j=0}^{n-2} S_j = S_k(S_k + S_{k-1})` for `n = 2k`; the index is shifted by one and
    should be `S_{k-1}(S_{k-1} + S_{k-2})`, as used on line 923 and recorded in
    `sum_range_chebS_even` and `sum_range_chebS_even_counterexample`).
  - `\label{2kstuff}` (1)–(2): `chebS_two_mul`, `chebS_two_mul_add_one`.
  - `\label{Lemma 25.2}` (1)–(2): `chebS_pair_sl2_reduce`, `chebS_consecutive_sum_pair_sl2_reduce`.
-/

@[expose] public section

namespace Papers.arxiv_2310_19979

open Polynomial Polynomial.Chebyshev Finset Matrix

section CommRing

variable {R : Type*} [CommRing R] (z : R)

/-- Lickorish's `n`-th Chebyshev polynomial of the second kind evaluated at `z : R`, defined via
Mathlib's `Polynomial.Chebyshev.S R n` (`S_0(z) = 1`, `S_1(z) = z`,
`S_{n+2}(z) = z * S_{n+1}(z) - S_n(z)`). -/
noncomputable def chebS (n : ℤ) : R :=
  (Polynomial.Chebyshev.S R n).eval z

/-- Definitional unfolding of `chebS`. -/
theorem chebS_def (n : ℤ) : chebS z n = (Polynomial.Chebyshev.S R n).eval z := rfl

/-- Lickorish's `n`-th rescaled Chebyshev polynomial of the first kind evaluated at `z : R`,
defined via Mathlib's `Polynomial.Chebyshev.C R n` (`C_0(z) = 2`, `C_1(z) = z`,
`C_{n+2}(z) = z * C_{n+1}(z) - C_n(z)`). -/
noncomputable def chebC (n : ℤ) : R :=
  (Polynomial.Chebyshev.C R n).eval z

/-- Definitional unfolding of `chebC`. -/
theorem chebC_def (n : ℤ) : chebC z n = (Polynomial.Chebyshev.C R n).eval z := rfl

@[simp]
theorem chebS_zero : chebS z 0 = 1 := by
  simp [chebS]

@[simp]
theorem chebS_one : chebS z 1 = z := by
  simp [chebS]

@[simp]
theorem chebS_neg_one : chebS z (-1) = 0 := by
  simp [chebS]

@[simp]
theorem chebS_neg_two : chebS z (-2) = -1 := by
  simp [chebS]

@[simp]
theorem chebS_add_two (n : ℤ) : chebS z (n + 2) = z * chebS z (n + 1) - chebS z n := by
  simp [chebS, S_add_two]

theorem chebS_add_one (n : ℤ) : chebS z (n + 1) = z * chebS z n - chebS z (n - 1) := by
  have h := chebS_add_two z (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, show n - 1 + 1 = n by ring] at h
  exact h

theorem chebS_sub_one (n : ℤ) : chebS z (n - 1) = z * chebS z n - chebS z (n + 1) := by
  have h := chebS_add_one z n
  linear_combination h

theorem chebS_sub_two (n : ℤ) : chebS z (n - 2) = z * chebS z (n - 1) - chebS z n := by
  have h := chebS_add_two z (n - 2)
  rw [show n - 2 + 2 = n by ring, show n - 2 + 1 = n - 1 by ring] at h
  linear_combination h

theorem chebS_eq (n : ℤ) : chebS z n = z * chebS z (n - 1) - chebS z (n - 2) := by
  have h := chebS_add_two z (n - 2)
  rw [show n - 2 + 2 = n by ring, show n - 2 + 1 = n - 1 by ring] at h
  exact h

@[simp]
theorem chebC_zero : chebC z 0 = 2 := by
  simp [chebC]

@[simp]
theorem chebC_one : chebC z 1 = z := by
  simp [chebC]

@[simp]
theorem chebC_neg (n : ℤ) : chebC z (-n) = chebC z n := by
  simp [chebC]

@[simp]
theorem chebC_add_two (n : ℤ) : chebC z (n + 2) = z * chebC z (n + 1) - chebC z n := by
  simp [chebC, C_add_two]

theorem chebC_sub_one (n : ℤ) : chebC z (n - 1) = z * chebC z n - chebC z (n + 1) := by
  have h := chebC_add_two z (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, show n - 1 + 1 = n by ring] at h
  linear_combination h

theorem chebC_eq_chebS_sub_chebS (n : ℤ) : chebC z n = chebS z n - chebS z (n - 2) := by
  have h := congr_arg (fun p : R[X] ↦ p.eval z) (C_eq_S_sub_X_mul_S R n)
  have hs := chebS_eq z n
  simp only [chebC_def, chebS_def, eval_sub, eval_mul, eval_ofNat, eval_X] at h hs ⊢
  linear_combination h + hs

theorem chebS_sq_add_chebS_sq (n : ℤ) :
    chebS z n ^ 2 + chebS z (n + 1) ^ 2 - z * chebS z n * chebS z (n + 1) = 1 := by
  have h := congr_arg (fun p : R[X] ↦ p.eval z) (S_sq_add_S_sq R n)
  simpa [chebS_def] using h

/-! ### Inhomogeneous Second-Order Linear Recurrences -/

/-- Closed-form solution for an inhomogeneous second-order recurrence
`P (n + 2) = z * P (n + 1) - P n + c (n + 2)` in terms of Chebyshev polynomials `chebS`. -/
theorem linear_recurrence_eq_chebS_sum {P c : ℕ → R}
    (hrec : ∀ n : ℕ, P (n + 2) = z * P (n + 1) - P n + c (n + 2)) (n : ℕ) :
    P n = chebS z ((n : ℤ) - 1) * P 1 - chebS z ((n : ℤ) - 2) * P 0 +
      ∑ j ∈ range (n - 1), chebS z j * c (n - j) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    simp only [Nat.sub_self, range_zero, sum_empty, add_zero]
    rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num]
    simp
  | more m ih0 ih1 =>
    have hstep := hrec m
    rw [ih1, ih0] at hstep
    have hS1 : chebS z ((m + 2 : ℕ) - 1 : ℤ) =
        z * chebS z ((m + 1 : ℕ) - 1 : ℤ) - chebS z ((m : ℕ) - 1 : ℤ) := by
      have := chebS_add_two z ((m : ℤ) - 1)
      convert this using 2 <;> push_cast <;> ring
    have hS0 : chebS z ((m + 2 : ℕ) - 2 : ℤ) =
        z * chebS z ((m + 1 : ℕ) - 2 : ℤ) - chebS z ((m : ℕ) - 2 : ℤ) := by
      have := chebS_add_two z ((m : ℤ) - 2)
      convert this using 2 <;> push_cast <;> ring
    have hsum_m1 : (m + 1) - 1 = m := by omega
    have hsum_m2 : (m + 2) - 1 = m + 1 := by omega
    rw [hsum_m2, sum_range_succ']
    simp only [Nat.cast_zero, chebS_zero, one_mul, Nat.sub_zero]
    rw [hsum_m1] at hstep
    have htail : ∑ k ∈ range m, chebS z (↑(k + 1)) * c (m + 2 - (k + 1)) =
        z * ∑ j ∈ range m, chebS z j * c (m + 1 - j) -
          ∑ j ∈ range (m - 1), chebS z j * c (m - j) := by
      cases m with
      | zero => simp
      | succ r =>
        rw [Nat.add_sub_cancel, sum_range_succ', sum_range_succ']
        have hidx : ∀ k ∈ range r,
            chebS z (↑(k + 1 + 1)) * c (r + 1 + 2 - (k + 1 + 1)) =
              z * (chebS z (↑(k + 1)) * c (r + 1 + 1 - (k + 1))) -
                chebS z ↑k * c (r + 1 - k) := by
          intro k _
          have hk : chebS z (↑(k + 1 + 1)) = z * chebS z (↑(k + 1)) - chebS z ↑k := by
            have := chebS_add_two z (k : ℤ)
            convert this using 2 <;> push_cast <;> ring
          have hc1 : r + 1 + 2 - (k + 1 + 1) = r + 1 - k := by omega
          have hc2 : r + 1 + 1 - (k + 1) = r + 1 - k := by omega
          rw [hk, hc1, hc2]
          ring
        rw [sum_congr rfl hidx, sum_sub_distrib, ← mul_sum]
        have h1 : chebS z (↑(1 : ℕ)) * c (r + 1 + 2 - 1) =
            z * (chebS z 0 * c (r + 1 + 1)) := by
          have : r + 1 + 2 - 1 = r + 1 + 1 := by omega
          rw [this, Nat.cast_one, chebS_one, chebS_zero]
          ring
        rw [h1]
        simp only [Nat.sub_zero]
        ring
    rw [hstep, htail, hS1, hS0]
    ring

/-! ### Product-to-Sum Identities -/

/-- Product of two `chebC` values (`T_m T_n = T_{m+n} + T_{m-n}` in the paper's notation). -/
theorem chebC_mul_chebC (m n : ℤ) : chebC z m * chebC z n = chebC z (m + n) + chebC z (m - n) := by
  have h := congr_arg (fun p : R[X] ↦ p.eval z) (C_mul_C R m n)
  simpa [chebC_def] using h

/-- Product of `chebS` and `chebC` (`S_m T_n = S_{m+n} + S_{m-n}` in the paper's notation). -/
theorem chebS_mul_chebC (m n : ℤ) : chebS z m * chebC z n = chebS z (m + n) + chebS z (m - n) := by
  induction n using Polynomial.Chebyshev.induct with
  | zero =>
    simp only [chebC_zero, add_zero, sub_zero]
    ring
  | one =>
    rw [chebC_one, chebS_add_one z m]
    ring
  | add_two k ih1 ih2 =>
    have hc := chebC_add_two z k
    have hp := chebS_add_two z (m + k)
    have hm := chebS_sub_two z (m - k)
    have hp' : chebS z (m + (↑k + 2)) =
        z * chebS z (m + (↑k + 1)) - chebS z (m + ↑k) := by
      convert hp using 2 <;> ring
    have hm' : chebS z (m - (↑k + 2)) =
        z * chebS z (m - (↑k + 1)) - chebS z (m - ↑k) := by
      convert hm using 2 <;> ring
    linear_combination chebS z m * hc + z * ih1 - ih2 - hp' - hm'
  | neg_add_one k ih1 ih2 =>
    have hc := chebC_sub_one z (-k : ℤ)
    have hp := chebS_sub_one z (m - k)
    have hm := chebS_add_one z (m + k)
    have hp' : chebS z (m + (-↑k - 1)) =
        z * chebS z (m + -↑k) - chebS z (m + (-↑k + 1)) := by
      convert hp using 2 <;> ring
    have hm' : chebS z (m - (-↑k - 1)) =
        z * chebS z (m - -↑k) - chebS z (m - (-↑k + 1)) := by
      convert hm using 2 <;> ring
    linear_combination chebS z m * hc + z * ih1 - ih2 - hp' - hm'

/-- Product-to-sum expansion for `chebS z m * chebS z n` (`m : ℤ`, `n : ℕ`). -/
theorem chebS_mul_chebS_nat (m : ℤ) (n : ℕ) :
    chebS z m * chebS z n = ∑ j ∈ range (n + 1), chebS z (m + n - 2 * j) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [sum_range_succ, sum_range_one]
    have h1 := chebS_add_one z m
    simp only [Nat.cast_one, chebS_one, Nat.cast_zero, mul_zero, sub_zero]
    rw [h1]
    ring
  | more k ih0 _ =>
    have hrec : chebS z ↑(k + 2) = chebC z ↑(k + 2) + chebS z ↑k := by
      rw [chebC_eq_chebS_sub_chebS]
      have : (↑(k + 2) : ℤ) - 2 = k := by push_cast; ring
      rw [this]
      ring
    rw [hrec, mul_add, chebS_mul_chebC, ih0]
    rw [sum_range_succ' (n := k + 2), sum_range_succ (n := k + 1)]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    have hshift : ∑ x ∈ range (k + 1), chebS z (m + ↑(k + 2) - 2 * ↑(x + 1)) =
        ∑ x ∈ range (k + 1), chebS z (m + ↑k - 2 * ↑x) := by
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; push_cast; ring
    have hm : m - ↑(k + 2) = m + ↑(k + 2) - 2 * ↑(k + 2) := by
      push_cast; ring
    simp only [hshift, hm]
    ring

private theorem chebS_sq_sub_chebS_sq_nat (k : ℕ) :
    chebS z (↑k + 1) * chebS z (↑k + 1) - chebS z ↑k * chebS z ↑k = chebS z (2 * (k : ℤ) + 2) := by
  have h1 : chebS z (↑k + 1) * chebS z (↑k + 1) =
      ∑ j ∈ range (k + 1 + 1), chebS z ((↑k + 1) + (↑k + 1) - 2 * ↑j) := by
    simpa [Nat.cast_add, Nat.cast_one] using chebS_mul_chebS_nat z (↑k + 1) (k + 1)
  rw [h1, chebS_mul_chebS_nat z k k, sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  have hshift : ∑ x ∈ range (k + 1), chebS z ((↑k + 1) + (↑k + 1) - 2 * ↑(x + 1)) =
      ∑ x ∈ range (k + 1), chebS z (↑k + ↑k - 2 * ↑x) := by
    refine sum_congr rfl fun x _ ↦ ?_
    congr 1; push_cast; ring
  rw [hshift]
  have htop : (↑k : ℤ) + 1 + ((↑k : ℤ) + 1) = 2 * (k : ℤ) + 2 := by ring
  rw [htop]
  ring

private theorem chebS_mul_pred_sub_nat (k : ℕ) :
    chebS z (↑k + 1) * chebS z ↑k - chebS z ↑k * chebS z ((k : ℤ) - 1) =
      chebS z (2 * (k : ℤ) + 1) := by
  have h1 : chebS z (↑k + 1) * chebS z ↑k =
      ∑ j ∈ range (k + 1), chebS z ((↑k + 1) + ↑k - 2 * ↑j) := by
    simpa [Nat.cast_add, Nat.cast_one] using chebS_mul_chebS_nat z (↑k + 1) k
  rw [h1]
  cases k with
  | zero =>
    simp
  | succ r =>
    have h2 : chebS z ↑(r + 1) * chebS z (↑(r + 1) - 1) =
        ∑ j ∈ range (r + 1), chebS z (↑(r + 1) + ↑r - 2 * ↑j) := by
      have := chebS_mul_chebS_nat z (↑(r + 1)) r
      convert this using 2
      push_cast; ring
    rw [h2, sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    have hshift : ∑ x ∈ range (r + 1), chebS z ((↑(r + 1) + 1) + ↑(r + 1) - 2 * ↑(x + 1)) =
        ∑ x ∈ range (r + 1), chebS z (↑(r + 1) + ↑r - 2 * ↑x) := by
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; push_cast; ring
    rw [hshift]
    have htop : (↑(r + 1) : ℤ) + 1 + ↑(r + 1) = 2 * (↑(r + 1) : ℤ) + 1 := by ring
    rw [htop]
    ring

/-- Sum of the first `2 * n + 1` values `chebS z 0 + ... + chebS z (2 * n)`. -/
theorem chebS_mul_self_add_pred (n : ℕ) :
    chebS z n * (chebS z n + chebS z (n - 1)) = ∑ i ∈ range (2 * n + 1), chebS z i := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : ∑ i ∈ range (2 * (k + 1) + 1), chebS z i =
        (∑ i ∈ range (2 * k + 1), chebS z i) + chebS z (2 * k + 1) + chebS z (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hsplit, ← ih, ← chebS_sq_sub_chebS_sq_nat z k, ← chebS_mul_pred_sub_nat z k]
    push_cast
    ring

/-- Sum of the first `2 * n + 2` values `chebS z 0 + ... + chebS z (2 * n + 1)`. -/
theorem chebS_mul_self_add_succ (n : ℕ) :
    chebS z n * (chebS z n + chebS z (n + 1)) = ∑ i ∈ range (2 * n + 2), chebS z i := by
  have hprev := chebS_mul_self_add_pred z (n + 1)
  have h1 : (↑(n + 1) : ℤ) - 1 = n := by push_cast; ring
  have h2 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
  have h3 : (↑(n + 1) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  have h4 : (↑(2 * n + 2) : ℤ) = 2 * (n : ℤ) + 2 := by push_cast; ring
  rw [h1, h2, h3, sum_range_succ, h4] at hprev
  have hsq := chebS_sq_sub_chebS_sq_nat z n
  linear_combination hprev - hsq

/-- Sum of `chebS z j` for `0 ≤ j < n - 1` when `n = 2 * k` (`k : ℕ`). -/
theorem sum_range_chebS_even (k : ℕ) :
    ∑ j ∈ range (2 * k - 1), chebS z j = chebS z (k - 1) * (chebS z (k - 1) + chebS z (k - 2)) := by
  cases k with
  | zero =>
    simp
  | succ m =>
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h2 : ((m + 1 : ℕ) : ℤ) - 1 = m := by push_cast; ring
    have h3 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; ring
    rw [h1, h2, h3, ← chebS_mul_self_add_pred]

/-- Counterexample at `k = 1` (`n = 2`) to the unshifted formula `S_k(S_k + S_{k-1})` in
Corollary 3.11. -/
theorem sum_range_chebS_even_counterexample :
    (∑ j ∈ range (2 * 1 - 1), chebS (3 : ℤ) j) ≠
      chebS (3 : ℤ) 1 * (chebS (3 : ℤ) 1 + chebS (3 : ℤ) 0) := by
  simp

/-- Sum of `chebS z j` for `0 ≤ j < n - 1` when `n = 2 * k + 1` (`k : ℕ`). -/
theorem sum_range_chebS_odd (k : ℕ) :
    ∑ j ∈ range ((2 * k + 1) - 1), chebS z j =
      chebS z (k - 1) * (chebS z (k - 1) + chebS z k) := by
  cases k with
  | zero =>
    simp
  | succ m =>
    have h1 : 2 * (m + 1) + 1 - 1 = 2 * m + 2 := by omega
    have h2 : ((m + 1 : ℕ) : ℤ) - 1 = m := by push_cast; ring
    have h3 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [h1, h2, h3, ← chebS_mul_self_add_succ]

/-- Double-index identity `S_{2k}(z) = (S_k(z) - S_{k-1}(z)) * (S_k(z) + S_{k-1}(z))`. -/
theorem chebS_two_mul (k : ℤ) :
    chebS z (2 * k) = (chebS z k - chebS z (k - 1)) * (chebS z k + chebS z (k - 1)) := by
  suffices hnat : ∀ m : ℕ,
      chebS z (2 * (m : ℤ)) = (chebS z m - chebS z (m - 1)) * (chebS z m + chebS z (m - 1)) by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · exact hnat m
    · have hneg1 : chebS z (2 * -(m : ℤ)) = -chebS z (2 * (m : ℤ) - 2) := by
        have := congr_arg (fun p : R[X] ↦ p.eval z) (S_neg R (2 * (m : ℤ)))
        simpa [chebS_def, mul_neg] using this
      have hneg2 : chebS z (-(m : ℤ)) = -chebS z ((m : ℤ) - 2) := by
        have := congr_arg (fun p : R[X] ↦ p.eval z) (S_neg R (m : ℤ))
        simpa [chebS_def] using this
      have hneg3 : chebS z (-(m : ℤ) - 1) = -chebS z ((m : ℤ) - 1) := by
        have := congr_arg (fun p : R[X] ↦ p.eval z) (S_neg_sub_one R (m : ℤ))
        simpa [chebS_def] using this
      cases m with
      | zero => simp
      | succ r =>
        have hm := hnat r
        rw [hneg1, hneg2, hneg3]
        push_cast
        rw [show (r : ℤ) + 1 - 2 = (r : ℤ) - 1 by ring,
          show (r : ℤ) + 1 - 1 = r by ring,
          show 2 * ((r : ℤ) + 1) - 2 = 2 * (r : ℤ) by ring, hm]
        ring
  intro m
  cases m with
  | zero =>
    simp
  | succ r =>
    have hsq := chebS_sq_sub_chebS_sq_nat z r
    push_cast
    rw [show (r : ℤ) + 1 - 1 = r by ring, show 2 * ((r : ℤ) + 1) = 2 * (r : ℤ) + 2 by ring]
    linear_combination -1 * hsq

/-- Odd double-index identity `S_{2k+1}(z) = S_k(z) * (S_{k+1}(z) - S_{k-1}(z))`. -/
theorem chebS_two_mul_add_one (k : ℤ) :
    chebS z (2 * k + 1) = chebS z k * (chebS z (k + 1) - chebS z (k - 1)) := by
  have hc := chebS_mul_chebC z k (k + 1)
  rw [chebC_eq_chebS_sub_chebS z (k + 1), show k + 1 - 2 = k - 1 by ring,
    show k + (k + 1) = 2 * k + 1 by ring, show k - (k + 1) = -1 by ring,
    chebS_neg_one, add_zero] at hc
  exact hc.symm

/-! ### Unimodular `SL₂(R)` Column Reductions -/

/-- Step matrix in `SL₂(R)` reducing `(a, b)` via `(a, b) ↦ (b, z * b - a)`. -/
def chebStepSL2 : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, -1; 1, z], by simp [Matrix.det_fin_two]⟩

@[simp]
theorem chebStepSL2_apply :
    (chebStepSL2 z : Matrix (Fin 2) (Fin 2) R) = !![0, -1; 1, z] := rfl

private theorem vecMul_chebStepSL2 (a b : R) :
    ![a, b] ᵥ* ((chebStepSL2 z : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      ![b, z * b - a] := by
  ext i
  fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, chebStepSL2_apply]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, chebStepSL2_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply]
    ring

/-- Unimodular `SL₂(R)` column reduction of `(S_k(z), S_{k-1}(z))` to `(1, 0)`. -/
theorem chebS_pair_sl2_reduce (k : ℕ) :
    ![chebS z k, chebS z (k - 1)] ᵥ*
      ((chebStepSL2 z ^ k : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      ![1, 0] := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, chebS_zero, chebS_neg_one, pow_zero,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  | succ m ih =>
    rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul, ← Matrix.vecMul_vecMul]
    have hstep : ![chebS z ↑(m + 1), chebS z (↑(m + 1) - 1)] ᵥ*
        ((chebStepSL2 z : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        ![chebS z m, chebS z (m - 1)] := by
      push_cast
      rw [show (m : ℤ) + 1 - 1 = m by ring, vecMul_chebStepSL2, chebS_add_one]
      ring_nf
    rw [hstep, ih]

/-- Unimodular `SL₂(R)` column reduction of `(S_k(z) + S_{k-1}(z), S_{k-1}(z) + S_{k-2}(z))` to
`(S_1(z) + S_0(z), S_0(z) + S_{-1}(z)) = (z + 1, 1)` in `k - 1` steps (`1 ≤ k`). -/
theorem chebS_consecutive_sum_pair_sl2_reduce {k : ℕ} (hk : 1 ≤ k) :
    ![chebS z k + chebS z (k - 1), chebS z (k - 1) + chebS z (k - 2)] ᵥ*
      ((chebStepSL2 z ^ (k - 1) : Matrix.SpecialLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) = ![z + 1, 1] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction r with
  | zero =>
    simp only [add_zero, Nat.cast_one, chebS_one, sub_self, chebS_zero,
      show (1 : ℤ) - 2 = -1 by ring, chebS_neg_one, pow_zero,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  | succ m ih =>
    rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul, ← Matrix.vecMul_vecMul]
    have hstep : ![chebS z ↑(1 + (m + 1)) + chebS z (↑(1 + (m + 1)) - 1),
          chebS z (↑(1 + (m + 1)) - 1) + chebS z (↑(1 + (m + 1)) - 2)] ᵥ*
        ((chebStepSL2 z : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        ![chebS z ↑(1 + m) + chebS z (↑(1 + m) - 1),
          chebS z (↑(1 + m) - 1) + chebS z (↑(1 + m) - 2)] := by
      push_cast
      rw [show 1 + ((m : ℤ) + 1) = (m : ℤ) + 2 by ring,
        show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring,
        show (m : ℤ) + 2 - 2 = (m : ℤ) by ring,
        show 1 + (m : ℤ) = (m : ℤ) + 1 by ring,
        show (m : ℤ) + 1 - 1 = (m : ℤ) by ring,
        show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring,
        vecMul_chebStepSL2, chebS_add_two z (m : ℤ), chebS_add_one z (m : ℤ)]
      ext i
      fin_cases i
      · simp
      · simp; ring
    rw [hstep, ih]

end CommRing

end Papers.arxiv_2310_19979
