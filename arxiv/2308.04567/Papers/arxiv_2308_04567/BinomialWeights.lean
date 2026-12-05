module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Binomial Fibonacci sums from Chebyshev polynomials", arXiv:2308.04567,
   https://arxiv.org/abs/2308.04567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04567.Prelims

/-!
# Binomial-Coefficient Weighted Fibonacci and Lucas Sums

Formalization of Section 4 (*Some binomial-coefficient weighted Fibonacci and Lucas sums*) of
Adegoke, Frontczak, and Goy (arXiv:2308.04567), inside `namespace Papers.arxiv_2308_04567`.

All identities are proved directly from `Papers.arxiv_2308_04567.Prelims` via the shifted
Chebyshev identity for `(-4)^k C(n+k, n-k) x^(2k)` (`sum_neg_four_pow_choose_eq_chebU`),
homogenized Binet polynomial identities, and bilateral Binet evaluations.

## Main declarations

* `Papers.arxiv_2308_04567.sum_neg_four_pow_choose_eq_chebU`,
  `Papers.arxiv_2308_04567.sum_neg_four_pow_choose_eq_chebU_complex`: evaluation of
  `∑_{k=0}^n (-4)^k C(n+k, n-k) x^(2k)` as `(-1)^n U_{2n}(x)` over any characteristic-zero
  field and over `ℂ`.
* `Papers.arxiv_2308_04567.sum_choose_lucas_sq_eq_fib_div`,
  `Papers.arxiv_2308_04567.sum_choose_five_mul_fib_sq_eq_lucas_div`: binomial-weighted sums
  with `L_p^(2k)` and `5^k F_p^(2k)` evaluating to `F_{(2n+1)p} / F_p` and `L_{(2n+1)p} / L_p`.
* `Papers.arxiv_2308_04567.sum_choose_fib_mixed_lucas`,
  `Papers.arxiv_2308_04567.sum_choose_fib_mixed_fib`,
  `Papers.arxiv_2308_04567.sum_choose_lucas_mixed_fib`,
  `Papers.arxiv_2308_04567.sum_choose_lucas_mixed_lucas`: four general mixed Fibonacci–Lucas
  sums with quadratic denominators.
* `Papers.arxiv_2308_04567.sum_neg_one_pow_choose_lucas_three_mul_add`,
  `Papers.arxiv_2308_04567.sum_neg_one_pow_choose_fib_three_mul_add`, and their `t = 0`, `t = -1`
  specializations; `Papers.arxiv_2308_04567.sum_neg_two_pow_choose_lucas_five_mul_add`,
  `Papers.arxiv_2308_04567.sum_neg_two_pow_choose_fib_five_mul_add`: step-`3` and step-`5`
  alternating and weighted binomial Fibonacci/Lucas sums.
* `Papers.arxiv_2308_04567.sum_neg_one_pow_choose_two_mul_lucas_div_sqrt_five_fib`,
  `Papers.arxiv_2308_04567.sum_choose_fib_add_mul_fib_sub_div`: rational/radical-weighted
  binomial sums derived from the `U_{2n}` identity.

## Source correspondence

From Section 4 (`main.tex`, lines 968–1066, arXiv:2308.04567):
* Theorem 22 (lines 973–979): `sum_choose_lucas_sq_eq_fib_div` (requires `p ≠ 0`),
  `sum_choose_five_mul_fib_sq_eq_lucas_div`.
* Theorem 23 (`\label{thm.kihhjta}`, lines 986–998): `sum_choose_fib_mixed_lucas`,
  `sum_choose_fib_mixed_fib`, `sum_choose_lucas_mixed_fib`, `sum_choose_lucas_mixed_lucas`.
* Example 9 (lines 999–1030): `sum_neg_one_pow_choose_lucas_three_mul_add`,
  `sum_neg_one_pow_choose_fib_three_mul_add`, and `t = 0`, `t = -1` specializations.
* Example 10 (lines 1031–1037): `sum_neg_two_pow_choose_lucas_five_mul_add`,
  `sum_neg_two_pow_choose_fib_five_mul_add`.
* Lemma 7 (`\label{lem.x6c6bl9}`, lines 1041–1046):
  `sum_neg_four_pow_choose_eq_chebU`, `sum_neg_four_pow_choose_eq_chebU_complex`.
* Theorem 24 (lines 1048–1056): `sum_neg_one_pow_choose_two_mul_lucas_div_sqrt_five_fib`.
* Theorem 25 (lines 1058–1066): `sum_choose_fib_add_mul_fib_sub_div`.

## Formalization Notes

Two discrepancies in Section 4 of `arXiv:2308.04567` are repaired here:
1. Theorem 23: in the second identity (line 991), the first term has a `+`
   sign (`+ F_p^{2n} F_{t-qn}`) rather than `-`; in the fourth identity (line 996), the leading
   factor is `L_{p+q}^{2n}` rather than `L_{p+q}^{2n+1}`.
2. Theorem 24 (line 1051): the summand denominator is `√5 F_{2p}` rather than `√5 F_p`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev

/-! ### Shifted Chebyshev-II identity and homogenized algebraic bridges -/

/-- Over any characteristic-zero field `R`, for all `n : ℕ` and `x : R`,
`∑ k ∈ range (n + 1), (-4)^k * C(n + k, n - k) * x^(2 * k) = (-1)^n * U_{2n}(x)`. -/
theorem sum_neg_four_pow_choose_eq_chebU {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1),
        (-4 : R) ^ k * ((n + k).choose (n - k) : R) * x ^ (2 * k) =
      (-1 : R) ^ n * (U R (2 * n)).eval x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hT := (sum_four_pow_chebT hn x).2; have hU := (sum_four_pow_chebU n x).2
    have hU_range :
        ∑ k ∈ Finset.range (n + 1),
            (-4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
              ((n + k).choose (n - k) : R) * x ^ (2 * k) =
          (-1 : R) ^ n * x * (U R (2 * n - 1 : ℤ)).eval x := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n + 1)]
      have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext k; simp
      simpa [hIco] using hU
    have hrel := congrArg (Polynomial.eval x) (U_eq_X_mul_U_add_T R (2 * (n : ℤ) - 1))
    simp only [sub_add_cancel, eval_add, eval_mul, eval_X] at hrel
    have hsum :
        ∑ k ∈ Finset.range (n + 1), (-4 : R) ^ k * ((n + k).choose (n - k) : R) * x ^ (2 * k) =
          (∑ k ∈ Finset.range (n + 1), (-4 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
            ((n + k).choose (n - k) : R) * x ^ (2 * k)) +
          ∑ k ∈ Finset.range (n + 1), (-4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
            ((n + k).choose (n - k) : R) * x ^ (2 * k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnk : (n : R) + (k : R) ≠ 0 := by exact_mod_cast (by omega : n + k ≠ 0)
      have h1 : ((n : R) / ((n : R) + (k : R))) + ((k : R) / ((n : R) + (k : R))) = 1 := by
        rw [← add_div, div_self hnk]
      linear_combination (-4 : R) ^ k * ((n + k).choose (n - k) : R) * x ^ (2 * k) * (-h1)
    rw [hsum, hT, hU_range]; linear_combination (-1 : R) ^ n * (-hrel)

/-- Specialization of the shifted Chebyshev-II identity to `ℂ`. -/
theorem sum_neg_four_pow_choose_eq_chebU_complex (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
        (-4 : ℂ) ^ k * ((n + k).choose (n - k) : ℂ) * x ^ (2 * k) =
      (-1 : ℂ) ^ n * (U ℂ (2 * n)).eval x :=
  sum_neg_four_pow_choose_eq_chebU n x

private lemma poly_sub_mul_sum_choose (n : ℕ) :
    (Polynomial.X - 1 : ℚ[X]) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ[X]) ^ (n - k) * Polynomial.C ((n + k).choose (n - k) : ℚ) *
            Polynomial.X ^ (n - k) * (Polynomial.X + 1) ^ (2 * k) =
      Polynomial.X ^ (2 * n + 1) - 1 := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f : ℕ → ℚ := fun m ↦ (((m + 2 : ℕ) : ℚ) ^ 2)
  have hfinj : Function.Injective f := by
    intro a b hab
    have hpos : ∀ m : ℕ, (0 : ℚ) ≤ ((m + 2 : ℕ) : ℚ) := fun m ↦ by positivity
    have hsq : ((a + 2 : ℕ) : ℚ) = ((b + 2 : ℕ) : ℚ) := by nlinarith [hab, hpos a, hpos b]
    exact Nat.succ.inj (Nat.succ.inj (by exact_mod_cast hsq))
  refine (Set.infinite_range_of_injective hfinj).mono ?_
  rintro _ ⟨m, rfl⟩
  let y : ℚ := ((m + 2 : ℕ) : ℚ)
  have hy0 : y ≠ 0 := by positivity
  let x : ℚ := (y + y⁻¹) / 2; let s : ℚ := (y - y⁻¹) / 2
  have hs : s ^ 2 = x ^ 2 - 1 := by dsimp [x, s]; field_simp [hy0]; ring
  have hU_binet := two_mul_chebU_eval_of_sq hs (2 * n)
  rw [show x + s = y by dsimp [x, s]; ring, show x - s = y⁻¹ by dsimp [x, s]; ring,
    show 2 * s = y - y⁻¹ by dsimp [s]; ring,
    show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; rfl] at hU_binet
  have hcheb := sum_neg_four_pow_choose_eq_chebU n x
  have h4x : -4 * x ^ 2 = -(y ^ 2 + 1) ^ 2 / y ^ 2 := by dsimp [x]; field_simp [hy0]; ring
  have hLHS :
      (y ^ 2 - 1) * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ) *
            (y ^ 2) ^ (n - k) * (y ^ 2 + 1) ^ (2 * k) =
        (-1 : ℚ) ^ n * (y - y⁻¹) * (y ^ 2) ^ n * y *
          ∑ k ∈ Finset.range (n + 1),
            (-4 : ℚ) ^ k * ((n + k).choose (n - k) : ℚ) * x ^ (2 * k) := by
    have hy1 : (y - y⁻¹) * y = y ^ 2 - 1 := by field_simp [hy0]
    rw [show (-1 : ℚ) ^ n * (y - y⁻¹) * (y ^ 2) ^ n * y *
          ∑ k ∈ Finset.range (n + 1), (-4 : ℚ) ^ k * ((n + k).choose (n - k) : ℚ) * x ^ (2 * k) =
        ((y - y⁻¹) * y) * (((-1 : ℚ) ^ n * (y ^ 2) ^ n) *
          ∑ k ∈ Finset.range (n + 1),
            (-4 : ℚ) ^ k * ((n + k).choose (n - k) : ℚ) * x ^ (2 * k)) by ring, hy1]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit_pow : (y ^ 2) ^ n = (y ^ 2) ^ (n - k) * (y ^ 2) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have hsplit_sign : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have hk_term : (-1 : ℚ) ^ k * (y ^ 2) ^ k * ((-4 : ℚ) ^ k * x ^ (2 * k)) =
        (y ^ 2 + 1) ^ (2 * k) := by
      rw [pow_mul x 2 k, show (-4 : ℚ) ^ k * (x ^ 2) ^ k = (-4 * x ^ 2) ^ k by rw [← mul_pow],
        h4x, div_pow, show (-1 : ℚ) ^ k * (y ^ 2) ^ k * ((-(y ^ 2 + 1) ^ 2) ^ k / (y ^ 2) ^ k) =
          (-1 : ℚ) ^ k * (-(y ^ 2 + 1) ^ 2) ^ k by
            field_simp [pow_ne_zero k (pow_ne_zero 2 hy0)],
        ← mul_pow, show (-1 : ℚ) * -(y ^ 2 + 1) ^ 2 = (y ^ 2 + 1) ^ 2 by ring, pow_mul]
    rw [← hk_term, hsplit_pow, hsplit_sign]; ring
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_add, f]
  change (y ^ 2 - 1) * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ) *
        (y ^ 2) ^ (n - k) * (y ^ 2 + 1) ^ (2 * k) = (y ^ 2) ^ (2 * n + 1) - 1
  rw [hLHS, hcheb]
  have hsq1 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by rw [← mul_pow]; simp
  rw [show (-1 : ℚ) ^ n * (y - y⁻¹) * (y ^ 2) ^ n * y *
      ((-1 : ℚ) ^ n * (U ℚ (2 * (n : ℤ))).eval x) =
      ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((y ^ 2) ^ n * y *
        ((y - y⁻¹) * (U ℚ (2 * (n : ℤ))).eval x)) by ring,
    hsq1, one_mul, hU_binet, inv_pow]
  field_simp [hy0]; ring

private lemma mul_sum_choose_sub {R : Type*} [Field R] [CharZero R] (n : ℕ) (u v : R) :
    (u - v) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ (n - k) * ((n + k).choose (n - k) : R) * (u * v) ^ (n - k) *
            (u + v) ^ (2 * k) =
      u ^ (2 * n + 1) - v ^ (2 * n + 1) := by
  by_cases hv : v = 0
  · subst hv; rw [sub_zero, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [pow_succ']
    · intro k hk; simp [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne']
  · have hmap := congrArg (Polynomial.eval (u / v) ∘ Polynomial.map (algebraMap ℚ R))
      (poly_sub_mul_sum_choose n)
    simp only [Function.comp_apply, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_C, Polynomial.map_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_add, eq_ratCast] at hmap
    have hscale := congrArg (· * v ^ (2 * n + 1)) hmap
    have hLHS_eq :
        ((u / v - 1) * ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * (((n + k).choose (n - k) : ℚ) : R) * (u / v) ^ (n - k) *
              (u / v + 1) ^ (2 * k)) * v ^ (2 * n + 1) =
          (u - v) * ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * ((n + k).choose (n - k) : R) * (u * v) ^ (n - k) *
              (u + v) ^ (2 * k) := by
      rw [pow_succ' v (2 * n), show ((u / v - 1) * ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ (n - k) * (((n + k).choose (n - k) : ℚ) : R) * (u / v) ^ (n - k) *
            (u / v + 1) ^ (2 * k)) * (v * v ^ (2 * n)) =
          ((u / v - 1) * v) * (v ^ (2 * n) * ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * (((n + k).choose (n - k) : ℚ) : R) * (u / v) ^ (n - k) *
              (u / v + 1) ^ (2 * k)) by ring,
        show (u / v - 1) * v = u - v by field_simp [hv]]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hv2n : v ^ (2 * n) = v ^ (2 * (n - k)) * v ^ (2 * k) := by
        rw [← pow_add, show 2 * (n - k) + 2 * k = 2 * n by omega]
      have h1 : v ^ (2 * (n - k)) * (u / v) ^ (n - k) = (u * v) ^ (n - k) := by
        rw [div_pow, show 2 * (n - k) = (n - k) + (n - k) by ring, pow_add, mul_pow]
        field_simp [pow_ne_zero (n - k) hv]
      have h2 : v ^ (2 * k) * (u / v + 1) ^ (2 * k) = (u + v) ^ (2 * k) := by
        rw [← mul_pow, show v * (u / v + 1) = u + v by field_simp [hv]]
      rw [hv2n, Rat.cast_natCast]
      linear_combination (-1 : R) ^ (n - k) * ((n + k).choose (n - k) : R) *
        ((v ^ (2 * k) * (u / v + 1) ^ (2 * k)) * h1 + (u * v) ^ (n - k) * h2)
    have hRHS_eq : ((u / v) ^ (2 * n + 1) - 1) * v ^ (2 * n + 1) =
        u ^ (2 * n + 1) - v ^ (2 * n + 1) := by
      rw [sub_mul, one_mul, div_pow]; field_simp [pow_ne_zero (2 * n + 1) hv]
    rw [hLHS_eq, hRHS_eq] at hscale; exact hscale

private lemma mul_sum_choose_add {R : Type*} [Field R] [CharZero R] (n : ℕ) (u v : R) :
    (u + v) *
        ∑ k ∈ Finset.range (n + 1),
          ((n + k).choose (n - k) : R) * (u * v) ^ (n - k) * (u - v) ^ (2 * k) =
      u ^ (2 * n + 1) + v ^ (2 * n + 1) := by
  have h := mul_sum_choose_sub n u (-v)
  rw [sub_neg_eq_add, ← sub_eq_add_neg,
    show (-v) ^ (2 * n + 1) = -v ^ (2 * n + 1) by
      rw [neg_pow, Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul],
    sub_neg_eq_add] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (-1 : R) ^ (n - k) * (u * -v) ^ (n - k) = (u * v) ^ (n - k) := by
    rw [mul_neg, ← mul_pow, show (-1 : R) * -(u * v) = u * v by ring]
  linear_combination -(((n + k).choose (n - k) : R) * (u - v) ^ (2 * k)) * hterm

private lemma sum_neg_one_pow_choose_add_inv_sq {R : Type*} [Field R] [CharZero R]
    (n : ℕ) {r : R} (hr : r ≠ 0) (hr1 : r - r⁻¹ ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * ((n + k).choose (n - k) : R) * (r + r⁻¹) ^ (2 * k) =
      (r ^ (2 * n + 1) - (r⁻¹) ^ (2 * n + 1)) / (r - r⁻¹) := by
  have h := mul_sum_choose_sub n r r⁻¹
  simp only [mul_inv_cancel₀ hr, one_pow, mul_one] at h
  exact eq_div_of_mul_eq hr1 (by rw [mul_comm]; exact h)

private lemma sum_choose_sub_inv_sq {R : Type*} [Field R] [CharZero R]
    (n : ℕ) {r : R} (hr : r ≠ 0) (hr1 : r + r⁻¹ ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        ((n + k).choose (n - k) : R) * (r - r⁻¹) ^ (2 * k) =
      (r ^ (2 * n + 1) + (r⁻¹) ^ (2 * n + 1)) / (r + r⁻¹) := by
  have h := mul_sum_choose_add n r r⁻¹
  simp only [mul_inv_cancel₀ hr, one_pow, mul_one] at h
  exact eq_div_of_mul_eq hr1 (by rw [mul_comm]; exact h)

private lemma neg_one_pow_natAbs_eq_zpow {R : Type*} [Field R] (q : ℤ) :
    (-1 : R) ^ q.natAbs = (-1 : R) ^ q := by
  obtain ⟨k, rfl | rfl⟩ := q.eq_nat_or_neg
  · simp
  · rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast]
    rcases k.even_or_odd with hk | hk <;> simp [hk.neg_one_pow]

private lemma rat_cast_eq_of_real {R : Type*} [Field R]
    {a b : ℚ} (h : (a : ℝ) = (b : ℝ)) : (a : R) = (b : R) :=
  congrArg (Rat.cast (K := R)) (Rat.cast_injective h)

/-! ### Lucas- and Fibonacci-weighted binomial sums (Theorem 22) -/

private lemma alpha_zpow_add_inv (p : ℤ) :
    alpha ^ p + (alpha ^ p)⁻¹ = if Even p then (Int.lucas p : ℝ) else √5 * (Int.fib p : ℝ) := by
  rw [← zpow_neg, alpha_zpow_neg]
  split_ifs with hp
  · rw [neg_one_zpow_even hp, one_mul, real_lucas_eq]
  · rw [neg_one_zpow_odd (Int.not_even_iff_odd.mp hp), neg_one_mul, ← sub_eq_add_neg,
      alpha_zpow_sub_beta_zpow]

private lemma alpha_zpow_sub_inv (p : ℤ) :
    alpha ^ p - (alpha ^ p)⁻¹ = if Even p then √5 * (Int.fib p : ℝ) else (Int.lucas p : ℝ) := by
  rw [← zpow_neg, alpha_zpow_neg]
  split_ifs with hp
  · rw [neg_one_zpow_even hp, one_mul, alpha_zpow_sub_beta_zpow]
  · rw [neg_one_zpow_odd (Int.not_even_iff_odd.mp hp), neg_one_mul, sub_neg_eq_add, real_lucas_eq]

private lemma sum_choose_lucas_sq_eq_fib_div_real (n : ℕ) {p : ℤ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ ((p - 1) * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.lucas p : ℝ) ^ (2 * k) =
      (Int.fib ((2 * (n : ℤ) + 1) * p) : ℝ) / (Int.fib p : ℝ) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hfp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have har : alpha ^ p ≠ 0 := zpow_ne_zero p alpha_ne_zero
  have hinv : (alpha ^ p)⁻¹ = (-1 : ℝ) ^ p * beta ^ p := by rw [← zpow_neg, alpha_zpow_neg]
  have hmul_pow : (2 * (n : ℤ) + 1) * p = p * ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hapow : (alpha ^ p) ^ (2 * n + 1) = alpha ^ ((2 * (n : ℤ) + 1) * p) := by
    rw [← zpow_natCast, ← zpow_mul, hmul_pow]
  have hbpow : (beta ^ p) ^ (2 * n + 1) = beta ^ ((2 * (n : ℤ) + 1) * p) := by
    rw [← zpow_natCast, ← zpow_mul, hmul_pow]
  have hadd := alpha_zpow_add_inv p; have hsub := alpha_zpow_sub_inv p
  rcases Int.even_or_odd p with hp_ev | hp_odd
  · simp only [hp_ev, ↓reduceIte] at hadd hsub
    have hres := sum_neg_one_pow_choose_add_inv_sq n har (by rw [hsub]; exact mul_ne_zero hs5 hfp)
    rw [hadd, hsub, hapow,
      show ((alpha ^ p)⁻¹) ^ (2 * n + 1) = beta ^ ((2 * (n : ℤ) + 1) * p) by
        rw [hinv, neg_one_zpow_even hp_ev, one_mul, hbpow],
      alpha_zpow_sub_beta_zpow, show √5 * (Int.fib ((2 * (n : ℤ) + 1) * p) : ℝ) /
        (√5 * (Int.fib p : ℝ)) = (Int.fib ((2 * (n : ℤ) + 1) * p) : ℝ) / (Int.fib p : ℝ) by
          field_simp [hs5, hfp]] at hres
    rw [← hres]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [zpow_mul, neg_one_zpow_odd (hp_ev.sub_odd odd_one),
      show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast]
  · simp only [Int.not_even_iff_odd.mpr hp_odd, ↓reduceIte] at hadd hsub
    have hres := sum_choose_sub_inv_sq n har (by rw [hadd]; exact mul_ne_zero hs5 hfp)
    rw [hsub, hadd, hapow,
      show ((alpha ^ p)⁻¹) ^ (2 * n + 1) = -beta ^ ((2 * (n : ℤ) + 1) * p) by
        rw [hinv, neg_one_zpow_odd hp_odd, neg_one_mul, neg_pow, Odd.neg_one_pow ⟨n, rfl⟩,
          neg_one_mul, hbpow],
      ← sub_eq_add_neg, alpha_zpow_sub_beta_zpow, show √5 * (Int.fib ((2 * (n : ℤ) + 1) * p) : ℝ) /
        (√5 * (Int.fib p : ℝ)) = (Int.fib ((2 * (n : ℤ) + 1) * p) : ℝ) / (Int.fib p : ℝ) by
          field_simp [hs5, hfp]] at hres
    rw [← hres]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_mul, neg_one_zpow_even (hp_odd.sub_odd odd_one), one_zpow, one_mul]

/-- Binomial-weighted Lucas-square sum evaluating to `F_{(2n+1)p} / F_p` for `p ≠ 0`. -/
theorem sum_choose_lucas_sq_eq_fib_div {R : Type*} [Field R] [CharZero R]
    (n : ℕ) {p : ℤ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ ((p - 1) * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
          (Int.lucas p : R) ^ (2 * k) =
      (Int.fib ((2 * (n : ℤ) + 1) * p) : R) / (Int.fib p : R) := by
  have hq :
      ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ ((p - 1) * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
            (Int.lucas p : ℚ) ^ (2 * k) : ℚ) : ℝ) =
        (((Int.fib ((2 * (n : ℤ) + 1) * p) : ℚ) / (Int.fib p : ℚ) : ℚ) : ℝ) := by
    push_cast; exact sum_choose_lucas_sq_eq_fib_div_real n hp
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zpow, Rat.cast_pow, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_natCast, Rat.cast_neg, Rat.cast_one] using
      rat_cast_eq_of_real (R := R) hq

private lemma sum_choose_five_mul_fib_sq_eq_lucas_div_real (n : ℕ) (p : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (p * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          (5 : ℝ) ^ k * (Int.fib p : ℝ) ^ (2 * k) =
      (Int.lucas ((2 * (n : ℤ) + 1) * p) : ℝ) / (Int.lucas p : ℝ) := by
  have hlp : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have har : alpha ^ p ≠ 0 := zpow_ne_zero p alpha_ne_zero
  have hinv : (alpha ^ p)⁻¹ = (-1 : ℝ) ^ p * beta ^ p := by rw [← zpow_neg, alpha_zpow_neg]
  have hmul_pow : (2 * (n : ℤ) + 1) * p = p * ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hapow : (alpha ^ p) ^ (2 * n + 1) = alpha ^ ((2 * (n : ℤ) + 1) * p) := by
    rw [← zpow_natCast, ← zpow_mul, hmul_pow]
  have hbpow : (beta ^ p) ^ (2 * n + 1) = beta ^ ((2 * (n : ℤ) + 1) * p) := by
    rw [← zpow_natCast, ← zpow_mul, hmul_pow]
  have h5_sq : ∀ k : ℕ, (√5 * (Int.fib p : ℝ)) ^ (2 * k) =
      (5 : ℝ) ^ k * (Int.fib p : ℝ) ^ (2 * k) := fun k ↦ by
    rw [mul_pow, pow_mul (√5) 2 k, Real.sq_sqrt (by norm_num)]
  have hadd := alpha_zpow_add_inv p; have hsub := alpha_zpow_sub_inv p
  rcases Int.even_or_odd p with hp_ev | hp_odd
  · simp only [hp_ev, ↓reduceIte] at hadd hsub
    have hres := sum_choose_sub_inv_sq n har (by rw [hadd]; exact hlp)
    rw [hsub, hadd, hapow,
      show ((alpha ^ p)⁻¹) ^ (2 * n + 1) = beta ^ ((2 * (n : ℤ) + 1) * p) by
        rw [hinv, neg_one_zpow_even hp_ev, one_mul, hbpow], ← real_lucas_eq] at hres
    rw [← hres]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_mul, neg_one_zpow_even hp_ev, one_zpow, one_mul, h5_sq k]; ring
  · simp only [Int.not_even_iff_odd.mpr hp_odd, ↓reduceIte] at hadd hsub
    have hres := sum_neg_one_pow_choose_add_inv_sq n har (by rw [hsub]; exact hlp)
    rw [hadd, hsub, hapow,
      show ((alpha ^ p)⁻¹) ^ (2 * n + 1) = -beta ^ ((2 * (n : ℤ) + 1) * p) by
        rw [hinv, neg_one_zpow_odd hp_odd, neg_one_mul, neg_pow, Odd.neg_one_pow ⟨n, rfl⟩,
          neg_one_mul, hbpow], sub_neg_eq_add, ← real_lucas_eq] at hres
    rw [← hres]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [zpow_mul, neg_one_zpow_odd hp_odd,
      show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast, h5_sq k]; ring

/-- Binomial-weighted `5^k F_p^(2k)` sum evaluating to `L_{(2n+1)p} / L_p` for all `p : ℤ`. -/
theorem sum_choose_five_mul_fib_sq_eq_lucas_div {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (p : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (p * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
          (5 : R) ^ k * (Int.fib p : R) ^ (2 * k) =
      (Int.lucas ((2 * (n : ℤ) + 1) * p) : R) / (Int.lucas p : R) := by
  have hq :
      ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (p * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
            (5 : ℚ) ^ k * (Int.fib p : ℚ) ^ (2 * k) : ℚ) : ℝ) =
        (((Int.lucas ((2 * (n : ℤ) + 1) * p) : ℚ) / (Int.lucas p : ℚ) : ℚ) : ℝ) := by
    push_cast; exact sum_choose_five_mul_fib_sq_eq_lucas_div_real n p
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zpow, Rat.cast_pow, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_natCast, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] using
      rat_cast_eq_of_real (R := R) hq

/-! ### General mixed Fibonacci–Lucas sums with quadratic denominators (Theorem 23) -/

private lemma fib_lucas_weighted_sum_root
    (n : ℕ) (p q t : ℤ) {z z' c : ℝ} (A : ℤ → ℝ)
    (hz0 : z ≠ 0) (hzz' : z * z' = -1)
    (hluc : z ^ q + z' ^ q = (Int.lucas q : ℝ))
    (hsub : A (p + q) - A p * z' ^ q = c * (Int.fib q : ℝ) * z ^ p) :
    let d : ℝ := A (p + q) ^ 2 + A p * A (p + q) * (Int.lucas q : ℝ) + (-1 : ℝ) ^ q * A p ^ 2
    2 * d * (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          A p ^ (n - k) * A (p + q) ^ (n - k) * (c * (Int.fib q : ℝ)) ^ (2 * k) *
          z ^ ((2 * p + q) * k + t)) =
      (d + c * (Int.fib q : ℝ) * (A (p + q) * z ^ p + A p * z ^ (p + q))) *
          A (p + q) ^ (2 * n) * z ^ (t + q * n) +
        (d - c * (Int.fib q : ℝ) * (A (p + q) * z ^ p + A p * z ^ (p + q))) *
          A p ^ (2 * n) * z ^ (t - q * n) := by
  intro d
  have hzz'_pow : ∀ m : ℤ, z ^ m * z' ^ m = (-1 : ℝ) ^ m := fun m ↦ by
    rw [← mul_zpow, hzz']
  have hneg1 : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_zpow]; simp
  have hsq1 : ((-1 : ℝ) ^ q) ^ 2 = 1 := by rw [pow_two, hneg1]
  let u : ℝ := A (p + q) * z ^ q
  let v : ℝ := (-1 : ℝ) ^ q * A p
  let S : ℝ := ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
      A p ^ (n - k) * A (p + q) ^ (n - k) * (c * (Int.fib q : ℝ)) ^ (2 * k) *
      z ^ ((2 * p + q) * k + t)
  change 2 * d * S = _
  have hbase := mul_sum_choose_add n u v
  have humv : u - v = c * (Int.fib q : ℝ) * z ^ (p + q) := by
    dsimp [u, v]
    rw [← hzz'_pow q, show A (p + q) * z ^ q - z ^ q * z' ^ q * A p =
      z ^ q * (A (p + q) - A p * z' ^ q) by ring, hsub,
      show z ^ q * (c * (Int.fib q : ℝ) * z ^ p) = c * (Int.fib q : ℝ) * (z ^ p * z ^ q) by ring,
      ← zpow_add₀ hz0]
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1),
          ((n + k).choose (n - k) : ℝ) * (u * v) ^ (n - k) * (u - v) ^ (2 * k) =
        z ^ (q * n - t) * S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have huv : u * v = (-1 : ℝ) ^ q * A p * A (p + q) * z ^ q := by dsimp [u, v]; ring
    rw [huv, humv, mul_pow, mul_pow, mul_pow, mul_pow,
      show ((-1 : ℝ) ^ q) ^ (n - k) = (-1 : ℝ) ^ (q * ((n : ℤ) - k)) by
        rw [show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, ← zpow_natCast, ← zpow_mul],
      ← zpow_natCast (z ^ q) (n - k), ← zpow_mul,
      ← zpow_natCast (z ^ (p + q)) (2 * k), ← zpow_mul]
    have hpow_z :
        z ^ (q * ((n - k : ℕ) : ℤ)) * z ^ ((p + q) * ((2 * k : ℕ) : ℤ)) =
          z ^ (q * n - t) * z ^ ((2 * p + q) * k + t) := by
      rw [← zpow_add₀ hz0, ← zpow_add₀ hz0]
      congr 1
      have hk_int : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      rw [hk_int]; push_cast; ring
    rw [show ((n + k).choose (n - k) : ℝ) *
        ((-1 : ℝ) ^ (q * ((n : ℤ) - k)) * A p ^ (n - k) * A (p + q) ^ (n - k) *
          z ^ (q * ((n - k : ℕ) : ℤ))) *
        ((c * (Int.fib q : ℝ)) ^ (2 * k) * z ^ ((p + q) * ((2 * k : ℕ) : ℤ))) =
      ((n + k).choose (n - k) : ℝ) * (-1 : ℝ) ^ (q * ((n : ℤ) - k)) *
        A p ^ (n - k) * A (p + q) ^ (n - k) * (c * (Int.fib q : ℝ)) ^ (2 * k) *
        (z ^ (q * ((n - k : ℕ) : ℤ)) * z ^ ((p + q) * ((2 * k : ℕ) : ℤ))) by ring, hpow_z]
    ring
  have hnorm : (u + v) * (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p) = (-1 : ℝ) ^ q * d := by
    dsimp [u, v, d]
    calc
      (A (p + q) * z ^ q + (-1 : ℝ) ^ q * A p) * (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p)
        = A (p + q) ^ 2 * (z ^ q * z' ^ q) +
            (-1 : ℝ) ^ q * A p * A (p + q) * (z ^ q + z' ^ q) +
            ((-1 : ℝ) ^ q) ^ 2 * A p ^ 2 := by ring
      _ = (-1 : ℝ) ^ q * (A (p + q) ^ 2 + A p * A (p + q) * (Int.lucas q : ℝ)) +
            A p ^ 2 := by rw [hzz'_pow q, hluc, hsq1]; ring
      _ = (-1 : ℝ) ^ q * (A (p + q) ^ 2 + A p * A (p + q) * (Int.lucas q : ℝ) +
            (-1 : ℝ) ^ q * A p ^ 2) := by
          rw [mul_add, mul_add, ← mul_assoc ((-1 : ℝ) ^ q) ((-1 : ℝ) ^ q), hneg1, one_mul]; ring
  have hz_cancel : z ^ (q * n - t) * z ^ (t - q * n) = 1 := by
    rw [← zpow_add₀ hz0, show (q * n - t) + (t - q * n) = 0 by ring, zpow_zero]
  have hscale := congrArg (· * (2 * (-1 : ℝ) ^ q * (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p) *
      z ^ (t - q * n))) hbase
  rw [hsum_eq, show ((u + v) * (z ^ (q * n - t) * S)) *
      (2 * (-1 : ℝ) ^ q * (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p) * z ^ (t - q * n)) =
    2 * ((-1 : ℝ) ^ q * ((u + v) * (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p))) *
      (z ^ (q * n - t) * z ^ (t - q * n)) * S by ring,
    hnorm, hz_cancel, mul_one, ← mul_assoc ((-1 : ℝ) ^ q), ← mul_assoc 2, hneg1, mul_one] at hscale
  have hcf_exp : c * (Int.fib q : ℝ) * (A (p + q) * z ^ p + A p * z ^ (p + q)) =
      A (p + q) ^ 2 + A p * A (p + q) * (z ^ q - z' ^ q) - (-1 : ℝ) ^ q * A p ^ 2 := by
    rw [show c * (Int.fib q : ℝ) * (A (p + q) * z ^ p + A p * z ^ (p + q)) =
      (A (p + q) - A p * z' ^ q) * (A (p + q) + A p * z ^ q) by
        rw [hsub, zpow_add₀ hz0]; ring, ← hzz'_pow q]; ring
  have hd_add : d + c * (Int.fib q : ℝ) * (A (p + q) * z ^ p + A p * z ^ (p + q)) =
      2 * A (p + q) * (A (p + q) + A p * z ^ q) := by dsimp [d]; rw [hcf_exp, ← hluc]; ring
  have hd_sub : d - c * (Int.fib q : ℝ) * (A (p + q) * z ^ p + A p * z ^ (p + q)) =
      2 * A p * (A p * (-1 : ℝ) ^ q + A (p + q) * z' ^ q) := by
    dsimp [d]; rw [hcf_exp, ← hluc]; ring
  have hupow : u ^ (2 * n + 1) = A (p + q) ^ (2 * n + 1) * z ^ (q * (2 * n + 1)) := by
    dsimp [u]; rw [mul_pow, ← zpow_natCast (z ^ q), ← zpow_mul]; push_cast; ring_nf
  have hvpow : v ^ (2 * n + 1) = (-1 : ℝ) ^ q * A p ^ (2 * n + 1) := by
    dsimp [v]
    rw [mul_pow, ← zpow_natCast ((-1 : ℝ) ^ q), ← zpow_mul,
      show q * ((2 * n + 1 : ℕ) : ℤ) = q + 2 * (q * n) by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      mul_one]
  have hconj_z : (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p) * (-1 : ℝ) ^ q * z ^ q =
      A (p + q) + A p * z ^ q := by
    calc
      (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p) * (-1 : ℝ) ^ q * z ^ q
        = A (p + q) * (-1 : ℝ) ^ q * (z ^ q * z' ^ q) +
            ((-1 : ℝ) ^ q) ^ 2 * A p * z ^ q := by ring
      _ = A (p + q) * ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) + 1 * A p * z ^ q := by
          rw [hzz'_pow q, hsq1]; ring
      _ = A (p + q) + A p * z ^ q := by rw [hneg1]; ring
  have hz_p1 : z ^ (q * (2 * n + 1)) * z ^ (t - q * n) = z ^ q * z ^ (t + q * n) := by
    rw [← zpow_add₀ hz0, ← zpow_add₀ hz0]; congr 1; ring
  rw [hscale, hupow, hvpow, hd_add, hd_sub]
  calc
    (A (p + q) ^ (2 * n + 1) * z ^ (q * (2 * n + 1)) + (-1 : ℝ) ^ q * A p ^ (2 * n + 1)) *
        (2 * (-1 : ℝ) ^ q * (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p) * z ^ (t - q * n))
      = 2 * A (p + q) * ((A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p) * (-1 : ℝ) ^ q * z ^ q) *
          A (p + q) ^ (2 * n) * z ^ (t + q * n) +
        2 * ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) * A p * (A p * (-1 : ℝ) ^ q + A (p + q) * z' ^ q) *
          A p ^ (2 * n) * z ^ (t - q * n) := by
        rw [pow_succ _ (2 * n), pow_succ _ (2 * n)]
        linear_combination A (p + q) ^ (2 * n + 1) * 2 * (-1 : ℝ) ^ q *
          (A (p + q) * z' ^ q + (-1 : ℝ) ^ q * A p) * hz_p1
    _ = _ := by rw [hconj_z, hneg1]; ring

private lemma fib_shift_sub_root (p q : ℤ) {z z' : ℝ} (hz0 : z ≠ 0) (hz'0 : z' ≠ 0)
    (hfib : ∀ m : ℤ, (Int.fib m : ℝ) = (z ^ m - z' ^ m) / (z - z')) :
    (Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * z' ^ q = (Int.fib q : ℝ) * z ^ p := by
  have hz_ne : z - z' ≠ 0 := by
    intro h; have h0 := hfib 1; rw [h, div_zero] at h0; norm_num at h0
  rw [hfib (p + q), hfib p, hfib q, zpow_add₀ hz0, zpow_add₀ hz'0]; field_simp [hz_ne]; ring

private lemma lucas_shift_sub_root (p q : ℤ) {z z' : ℝ} (hz0 : z ≠ 0) (hz'0 : z' ≠ 0)
    (hluc : ∀ m : ℤ, (Int.lucas m : ℝ) = z ^ m + z' ^ m)
    (hfib : ∀ m : ℤ, (Int.fib m : ℝ) = (z ^ m - z' ^ m) / (z - z')) :
    (Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * z' ^ q = (z - z') * (Int.fib q : ℝ) * z ^ p := by
  have hz_ne : z - z' ≠ 0 := by
    intro h; have h0 := hfib 1; rw [h, div_zero] at h0; norm_num at h0
  rw [hluc (p + q), hluc p, hfib q, zpow_add₀ hz0, zpow_add₀ hz'0]; field_simp [hz_ne]; ring

private lemma real_fib_eq_symm (m : ℤ) :
    (Int.fib m : ℝ) = (beta ^ m - alpha ^ m) / (beta - alpha) := by
  rw [real_fib_eq, show beta - alpha = -(alpha - beta) by ring,
    show beta ^ m - alpha ^ m = -(alpha ^ m - beta ^ m) by ring, neg_div_neg_eq, alpha_sub_beta]

private lemma real_lucas_eq_symm (m : ℤ) : (Int.lucas m : ℝ) = beta ^ m + alpha ^ m := by
  rw [real_lucas_eq, add_comm]

private lemma alpha_add_beta_shift (a b : ℤ) :
    alpha ^ a * alpha ^ b + beta ^ a * beta ^ b = (Int.lucas (a + b) : ℝ) := by
  rw [← zpow_add₀ alpha_ne_zero, ← zpow_add₀ beta_ne_zero, real_lucas_eq]

private lemma alpha_sub_beta_shift (a b : ℤ) :
    alpha ^ a * alpha ^ b - beta ^ a * beta ^ b = √5 * (Int.fib (a + b) : ℝ) := by
  rw [← zpow_add₀ alpha_ne_zero, ← zpow_add₀ beta_ne_zero, alpha_zpow_sub_beta_zpow]

private lemma fib_quad_denom_real_ne_zero {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    (Int.fib (p + q) : ℝ) ^ 2 + (Int.fib p : ℝ) * (Int.fib (p + q) : ℝ) * (Int.lucas q : ℝ) +
        (-1 : ℝ) ^ q * (Int.fib p : ℝ) ^ 2 ≠ 0 := by
  have hne : Int.fib (p + q) ^ 2 + Int.fib p * Int.fib (p + q) * Int.lucas q +
      (-1 : ℤ) ^ q.natAbs * Int.fib p ^ 2 ≠ 0 :=
    mt (fib_quad_denom_eq_zero_iff p q).mp (not_and_or.mpr hpq)
  have hcast : ((Int.fib (p + q) ^ 2 + Int.fib p * Int.fib (p + q) * Int.lucas q +
      (-1 : ℤ) ^ q.natAbs * Int.fib p ^ 2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
  push_cast at hcast; simpa [neg_one_pow_natAbs_eq_zpow] using hcast

private lemma lucas_quad_denom_real_ne_zero (p q : ℤ) :
    (Int.lucas (p + q) : ℝ) ^ 2 +
        (Int.lucas p : ℝ) * (Int.lucas (p + q) : ℝ) * (Int.lucas q : ℝ) +
        (-1 : ℝ) ^ q * (Int.lucas p : ℝ) ^ 2 ≠ 0 := by
  have hcast : ((Int.lucas (p + q) ^ 2 + Int.lucas p * Int.lucas (p + q) * Int.lucas q +
      (-1 : ℤ) ^ q.natAbs * Int.lucas p ^ 2 : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (lucas_quad_denom_ne_zero p q)
  push_cast at hcast; simpa [neg_one_pow_natAbs_eq_zpow] using hcast

private lemma sum_choose_fib_mixed_aux (n : ℕ) (p q t : ℤ) :
    let d : ℝ := (Int.fib (p + q) : ℝ) ^ 2 +
      (Int.fib p : ℝ) * (Int.fib (p + q) : ℝ) * (Int.lucas q : ℝ) +
      (-1 : ℝ) ^ q * (Int.fib p : ℝ) ^ 2
    2 * d * (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.fib p : ℝ) ^ (n - k) * (Int.fib (p + q) : ℝ) ^ (n - k) *
          (Int.fib q : ℝ) ^ (2 * k) * (Int.lucas ((2 * p + q) * k + t) : ℝ)) =
      d * ((Int.fib (p + q) : ℝ) ^ (2 * n) * (Int.lucas (t + q * n) : ℝ) +
          (Int.fib p : ℝ) ^ (2 * n) * (Int.lucas (t - q * n) : ℝ)) +
        (Int.fib q : ℝ) *
          ((Int.fib (p + q) : ℝ) ^ (2 * n) *
              ((Int.fib (p + q) : ℝ) * (Int.lucas (p + t + q * n) : ℝ) +
                (Int.fib p : ℝ) * (Int.lucas (q + p + t + q * n) : ℝ)) -
            (Int.fib p : ℝ) ^ (2 * n) *
              ((Int.fib (p + q) : ℝ) * (Int.lucas (p + t - q * n) : ℝ) +
                (Int.fib p : ℝ) * (Int.lucas (q + p + t - q * n) : ℝ))) ∧
    2 * d * (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.fib p : ℝ) ^ (n - k) * (Int.fib (p + q) : ℝ) ^ (n - k) *
          (Int.fib q : ℝ) ^ (2 * k) * (Int.fib ((2 * p + q) * k + t) : ℝ)) =
      d * ((Int.fib (p + q) : ℝ) ^ (2 * n) * (Int.fib (t + q * n) : ℝ) +
          (Int.fib p : ℝ) ^ (2 * n) * (Int.fib (t - q * n) : ℝ)) +
        (Int.fib q : ℝ) *
          ((Int.fib (p + q) : ℝ) ^ (2 * n) *
              ((Int.fib (p + q) : ℝ) * (Int.fib (p + t + q * n) : ℝ) +
                (Int.fib p : ℝ) * (Int.fib (q + p + t + q * n) : ℝ)) -
            (Int.fib p : ℝ) ^ (2 * n) *
              ((Int.fib (p + q) : ℝ) * (Int.fib (t + p - q * n) : ℝ) +
                (Int.fib p : ℝ) * (Int.fib (q + p + t - q * n) : ℝ))) := by
  intro d
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hα := fib_lucas_weighted_sum_root n p q t (c := 1) (fun m ↦ (Int.fib m : ℝ))
    alpha_ne_zero alpha_mul_beta (real_lucas_eq q).symm
    (by simpa only [one_mul] using (fib_shift_sub_root p q alpha_ne_zero beta_ne_zero
      fun m ↦ by rw [alpha_sub_beta]; exact real_fib_eq m))
  have hβ := fib_lucas_weighted_sum_root n p q t (c := 1) (fun m ↦ (Int.fib m : ℝ))
    beta_ne_zero beta_mul_alpha (real_lucas_eq_symm q).symm
    (by simpa only [one_mul] using (fib_shift_sub_root p q beta_ne_zero alpha_ne_zero
      real_fib_eq_symm))
  dsimp only at hα hβ
  refine ⟨?_, ?_⟩
  · have hadd := congrArg₂ (· + ·) hα hβ
    simp only [← mul_add, ← Finset.sum_add_distrib, one_mul] at hadd
    have hL_sum :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
              (Int.fib p : ℝ) ^ (n - k) * (Int.fib (p + q) : ℝ) ^ (n - k) *
              (Int.fib q : ℝ) ^ (2 * k) *
              (alpha ^ ((2 * p + q) * k + t) + beta ^ ((2 * p + q) * k + t)) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
              (Int.fib p : ℝ) ^ (n - k) * (Int.fib (p + q) : ℝ) ^ (n - k) *
              (Int.fib q : ℝ) ^ (2 * k) * (Int.lucas ((2 * p + q) * k + t) : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [real_lucas_eq]
    rw [hL_sum] at hadd
    rw [hadd, show p + t + q * (n : ℤ) = p + (t + q * n) by ring,
      show q + p + t + q * (n : ℤ) = (p + q) + (t + q * n) by ring,
      show p + t - q * (n : ℤ) = p + (t - q * n) by ring,
      show q + p + t - q * (n : ℤ) = (p + q) + (t - q * n) by ring,
      ← alpha_add_beta_shift p (t + q * n), ← alpha_add_beta_shift (p + q) (t + q * n),
      ← alpha_add_beta_shift p (t - q * n), ← alpha_add_beta_shift (p + q) (t - q * n),
      real_lucas_eq (t + q * n), real_lucas_eq (t - q * n)]
    ring
  · have hsub_eq := congrArg₂ (· - ·) hα hβ
    simp only [← mul_sub, ← Finset.sum_sub_distrib, one_mul] at hsub_eq
    have hL_sum :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
              (Int.fib p : ℝ) ^ (n - k) * (Int.fib (p + q) : ℝ) ^ (n - k) *
              (Int.fib q : ℝ) ^ (2 * k) *
              (alpha ^ ((2 * p + q) * k + t) - beta ^ ((2 * p + q) * k + t)) =
          √5 * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
              (Int.fib p : ℝ) ^ (n - k) * (Int.fib (p + q) : ℝ) ^ (n - k) *
              (Int.fib q : ℝ) ^ (2 * k) * (Int.fib ((2 * p + q) * k + t) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [alpha_zpow_sub_beta_zpow]; ring
    rw [hL_sum] at hsub_eq; apply mul_left_cancel₀ hs5
    rw [show √5 * (2 * d * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.fib p : ℝ) ^ (n - k) * (Int.fib (p + q) : ℝ) ^ (n - k) *
          (Int.fib q : ℝ) ^ (2 * k) * (Int.fib ((2 * p + q) * k + t) : ℝ)) =
        2 * d * (√5 * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
            (Int.fib p : ℝ) ^ (n - k) * (Int.fib (p + q) : ℝ) ^ (n - k) *
            (Int.fib q : ℝ) ^ (2 * k) * (Int.fib ((2 * p + q) * k + t) : ℝ)) by ring, hsub_eq,
      show p + t + q * (n : ℤ) = p + (t + q * n) by ring,
      show q + p + t + q * (n : ℤ) = (p + q) + (t + q * n) by ring,
      show t + p - q * (n : ℤ) = p + (t - q * n) by ring,
      show q + p + t - q * (n : ℤ) = (p + q) + (t - q * n) by ring]
    let s := alpha_sub_beta_shift
    have e1 := alpha_zpow_sub_beta_zpow (t + q * n); have e2 := alpha_zpow_sub_beta_zpow (t - q * n)
    have e3 := s p (t + q * n); have e4 := s (p + q) (t + q * n)
    have e5 := s p (t - q * n); have e6 := s (p + q) (t - q * n)
    linear_combination (d * (Int.fib (p + q) : ℝ) ^ (2 * n)) * e1 +
      (d * (Int.fib p : ℝ) ^ (2 * n)) * e2 +
      ((Int.fib q : ℝ) * (Int.fib (p + q) : ℝ) ^ (2 * n) * (Int.fib (p + q) : ℝ)) * e3 +
      ((Int.fib q : ℝ) * (Int.fib (p + q) : ℝ) ^ (2 * n) * (Int.fib p : ℝ)) * e4 +
      ((Int.fib q : ℝ) * (Int.fib p : ℝ) ^ (2 * n) * (Int.fib (p + q) : ℝ)) * (-e5) +
      ((Int.fib q : ℝ) * (Int.fib p : ℝ) ^ (2 * n) * (Int.fib p : ℝ)) * (-e6)

private lemma sum_choose_lucas_mixed_aux (n : ℕ) (p q t : ℤ) :
    let d : ℝ := (Int.lucas (p + q) : ℝ) ^ 2 +
      (Int.lucas p : ℝ) * (Int.lucas (p + q) : ℝ) * (Int.lucas q : ℝ) +
      (-1 : ℝ) ^ q * (Int.lucas p : ℝ) ^ 2
    2 * d * (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
          (Int.fib q : ℝ) ^ (2 * k) * (5 : ℝ) ^ k * (Int.fib ((2 * p + q) * k + t) : ℝ)) =
      d * ((Int.lucas (p + q) : ℝ) ^ (2 * n) * (Int.fib (t + q * n) : ℝ) +
          (Int.lucas p : ℝ) ^ (2 * n) * (Int.fib (t - q * n) : ℝ)) +
        (Int.fib q : ℝ) *
          ((Int.lucas (p + q) : ℝ) ^ (2 * n) *
              ((Int.lucas (p + q) : ℝ) * (Int.lucas (p + t + q * n) : ℝ) +
                (Int.lucas p : ℝ) * (Int.lucas (q + p + t + q * n) : ℝ)) -
            (Int.lucas p : ℝ) ^ (2 * n) *
              ((Int.lucas (p + q) : ℝ) * (Int.lucas (p + t - q * n) : ℝ) +
                (Int.lucas p : ℝ) * (Int.lucas (q + p + t - q * n) : ℝ))) ∧
    2 * d * (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
          (Int.fib q : ℝ) ^ (2 * k) * (5 : ℝ) ^ k * (Int.lucas ((2 * p + q) * k + t) : ℝ)) =
      d * ((Int.lucas (p + q) : ℝ) ^ (2 * n) * (Int.lucas (t + q * n) : ℝ) +
          (Int.lucas p : ℝ) ^ (2 * n) * (Int.lucas (t - q * n) : ℝ)) +
        5 * (Int.fib q : ℝ) *
          ((Int.lucas (p + q) : ℝ) ^ (2 * n) *
              ((Int.lucas (p + q) : ℝ) * (Int.fib (p + t + q * n) : ℝ) +
                (Int.lucas p : ℝ) * (Int.fib (q + p + t + q * n) : ℝ)) -
            (Int.lucas p : ℝ) ^ (2 * n) *
              ((Int.lucas (p + q) : ℝ) * (Int.fib (p + t - q * n) : ℝ) +
                (Int.lucas p : ℝ) * (Int.fib (q + p + t - q * n) : ℝ))) := by
  intro d
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hs5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα := fib_lucas_weighted_sum_root n p q t (fun m ↦ (Int.lucas m : ℝ))
    alpha_ne_zero alpha_mul_beta (real_lucas_eq q).symm
    (lucas_shift_sub_root p q alpha_ne_zero beta_ne_zero
      real_lucas_eq (fun m ↦ by rw [alpha_sub_beta]; exact real_fib_eq m) |>.trans
      (by rw [alpha_sub_beta]))
  have hβ := fib_lucas_weighted_sum_root n p q t (fun m ↦ (Int.lucas m : ℝ))
    beta_ne_zero beta_mul_alpha (real_lucas_eq_symm q).symm
    (lucas_shift_sub_root p q beta_ne_zero alpha_ne_zero
      real_lucas_eq_symm real_fib_eq_symm |>.trans
      (by rw [show beta - alpha = -√5 by rw [← alpha_sub_beta]; ring]))
  dsimp only at hα hβ
  have hα_simp : ∀ k : ℕ,
      (√5 * (Int.fib q : ℝ)) ^ (2 * k) = (Int.fib q : ℝ) ^ (2 * k) * (5 : ℝ) ^ k := fun k ↦ by
    rw [mul_pow, pow_mul (√5) 2 k, hs5_sq, mul_comm]
  have hβ_simp : ∀ k : ℕ,
      ((-√5) * (Int.fib q : ℝ)) ^ (2 * k) = (Int.fib q : ℝ) ^ (2 * k) * (5 : ℝ) ^ k := fun k ↦ by
    rw [mul_pow, pow_mul (-√5) 2 k, neg_sq, hs5_sq, mul_comm]
  refine ⟨?_, ?_⟩
  · have hsub_eq := congrArg₂ (· - ·) hα hβ
    simp only [← mul_sub, ← Finset.sum_sub_distrib] at hsub_eq
    have hL_sum :
        ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
                (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
                (√5 * (Int.fib q : ℝ)) ^ (2 * k) * alpha ^ ((2 * p + q) * k + t) -
              (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
                (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
                (-√5 * (Int.fib q : ℝ)) ^ (2 * k) * beta ^ ((2 * p + q) * k + t)) =
          √5 * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
              (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
              (Int.fib q : ℝ) ^ (2 * k) * (5 : ℝ) ^ k * (Int.fib ((2 * p + q) * k + t) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hα_simp k, hβ_simp k, ← mul_sub, alpha_zpow_sub_beta_zpow]; ring
    rw [hL_sum] at hsub_eq; apply mul_left_cancel₀ hs5
    rw [show √5 * (2 * d * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
          (Int.fib q : ℝ) ^ (2 * k) * (5 : ℝ) ^ k * (Int.fib ((2 * p + q) * k + t) : ℝ)) =
        2 * d * (√5 * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
            (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
            (Int.fib q : ℝ) ^ (2 * k) * (5 : ℝ) ^ k * (Int.fib ((2 * p + q) * k + t) : ℝ)) by
          ring, hsub_eq,
      show p + t + q * (n : ℤ) = p + (t + q * n) by ring,
      show q + p + t + q * (n : ℤ) = (p + q) + (t + q * n) by ring,
      show p + t - q * (n : ℤ) = p + (t - q * n) by ring,
      show q + p + t - q * (n : ℤ) = (p + q) + (t - q * n) by ring]
    let g := alpha_add_beta_shift
    have e1 := alpha_zpow_sub_beta_zpow (t + q * n); have e2 := alpha_zpow_sub_beta_zpow (t - q * n)
    have e3 := g p (t + q * n); have e4 := g (p + q) (t + q * n)
    have e5 := g p (t - q * n); have e6 := g (p + q) (t - q * n)
    linear_combination (d * (Int.lucas (p + q) : ℝ) ^ (2 * n)) * e1 +
      (d * (Int.lucas p : ℝ) ^ (2 * n)) * e2 +
      (√5 * (Int.fib q : ℝ) * (Int.lucas (p + q) : ℝ) ^ (2 * n) * (Int.lucas (p + q) : ℝ)) * e3 +
      (√5 * (Int.fib q : ℝ) * (Int.lucas (p + q) : ℝ) ^ (2 * n) * (Int.lucas p : ℝ)) * e4 +
      (√5 * (Int.fib q : ℝ) * (Int.lucas p : ℝ) ^ (2 * n) * (Int.lucas (p + q) : ℝ)) * (-e5) +
      (√5 * (Int.fib q : ℝ) * (Int.lucas p : ℝ) ^ (2 * n) * (Int.lucas p : ℝ)) * (-e6)
  · have hadd := congrArg₂ (· + ·) hα hβ
    simp only [← mul_add, ← Finset.sum_add_distrib] at hadd
    have hL_sum :
        ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
                (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
                (√5 * (Int.fib q : ℝ)) ^ (2 * k) * alpha ^ ((2 * p + q) * k + t) +
              (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
                (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
                (-√5 * (Int.fib q : ℝ)) ^ (2 * k) * beta ^ ((2 * p + q) * k + t)) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℝ) *
              (Int.lucas p : ℝ) ^ (n - k) * (Int.lucas (p + q) : ℝ) ^ (n - k) *
              (Int.fib q : ℝ) ^ (2 * k) * (5 : ℝ) ^ k * (Int.lucas ((2 * p + q) * k + t) : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hα_simp k, hβ_simp k, show ∀ a b c : ℝ, a * b + a * c = a * (b + c) from fun _ _ _ ↦ by
          ring, ← real_lucas_eq]; ring
    rw [hL_sum] at hadd
    rw [hadd, show p + t + q * (n : ℤ) = p + (t + q * n) by ring,
      show q + p + t + q * (n : ℤ) = (p + q) + (t + q * n) by ring,
      show p + t - q * (n : ℤ) = p + (t - q * n) by ring,
      show q + p + t - q * (n : ℤ) = (p + q) + (t - q * n) by ring,
      real_lucas_eq (t + q * n), real_lucas_eq (t - q * n)]
    let s := alpha_sub_beta_shift
    have e3 := s p (t + q * n); have e4 := s (p + q) (t + q * n)
    have e5 := s p (t - q * n); have e6 := s (p + q) (t - q * n)
    linear_combination (√5 * (Int.fib q : ℝ) * (Int.lucas (p + q) : ℝ) ^ (2 * n) *
        (Int.lucas (p + q) : ℝ)) * e3 +
      (√5 * (Int.fib q : ℝ) * (Int.lucas (p + q) : ℝ) ^ (2 * n) * (Int.lucas p : ℝ)) * e4 +
      (√5 * (Int.fib q : ℝ) * (Int.lucas p : ℝ) ^ (2 * n) * (Int.lucas (p + q) : ℝ)) * (-e5) +
      (√5 * (Int.fib q : ℝ) * (Int.lucas p : ℝ) ^ (2 * n) * (Int.lucas p : ℝ)) * (-e6) +
      ((Int.fib q : ℝ) * (Int.lucas (p + q) : ℝ) ^ (2 * n) *
          ((Int.lucas (p + q) : ℝ) * (Int.fib (p + (t + q * n)) : ℝ) +
            (Int.lucas p : ℝ) * (Int.fib (p + q + (t + q * n)) : ℝ)) -
        (Int.fib q : ℝ) * (Int.lucas p : ℝ) ^ (2 * n) *
          ((Int.lucas (p + q) : ℝ) * (Int.fib (p + (t - q * n)) : ℝ) +
            (Int.lucas p : ℝ) * (Int.fib (p + q + (t - q * n)) : ℝ))) * hs5_sq

private lemma split_frac_of_mul_two_denom {R : Type*} [Field R] [CharZero R] {d S a b : R}
    (hd : d ≠ 0) (h : 2 * d * S = d * a + b) :
    S = a / 2 + b / (2 * d) := by
  have h2d : 2 * d ≠ 0 := mul_ne_zero two_ne_zero hd
  have hdiv : S = (d * a + b) / (2 * d) := eq_div_of_mul_eq h2d (by rw [mul_comm]; exact h)
  rw [hdiv, add_div]; congr 1; field_simp [hd]

/-- First general mixed Fibonacci–Lucas binomial identity (`L_{(2p+q)k + t}` with `F`-weights),
valid for all `n : ℕ` and `p, q, t : ℤ` with `p ≠ 0 ∨ q ≠ 0`. -/
theorem sum_choose_fib_mixed_lucas {R : Type*} [Field R] [CharZero R]
    (n : ℕ) {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (t : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
          (Int.fib p : R) ^ (n - k) * (Int.fib (p + q) : R) ^ (n - k) *
          (Int.fib q : R) ^ (2 * k) * (Int.lucas ((2 * p + q) * k + t) : R) =
      ((Int.fib (p + q) : R) ^ (2 * n) * (Int.lucas (t + q * n) : R) +
          (Int.fib p : R) ^ (2 * n) * (Int.lucas (t - q * n) : R)) / 2 +
        (Int.fib q : R) *
          ((Int.fib (p + q) : R) ^ (2 * n) *
              ((Int.fib (p + q) : R) * (Int.lucas (p + t + q * n) : R) +
                (Int.fib p : R) * (Int.lucas (q + p + t + q * n) : R)) -
            (Int.fib p : R) ^ (2 * n) *
              ((Int.fib (p + q) : R) * (Int.lucas (p + t - q * n) : R) +
                (Int.fib p : R) * (Int.lucas (q + p + t - q * n) : R))) /
          (2 * ((Int.fib (p + q) : R) ^ 2 +
            (Int.fib p : R) * (Int.fib (p + q) : R) * (Int.lucas q : R) +
            (-1 : R) ^ q * (Int.fib p : R) ^ 2)) := by
  have hreal := split_frac_of_mul_two_denom (fib_quad_denom_real_ne_zero hpq)
    (sum_choose_fib_mixed_aux n p q t).1
  have hq :
      ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
            (Int.fib p : ℚ) ^ (n - k) * (Int.fib (p + q) : ℚ) ^ (n - k) *
            (Int.fib q : ℚ) ^ (2 * k) * (Int.lucas ((2 * p + q) * k + t) : ℚ) : ℚ) : ℝ) =
        ((((Int.fib (p + q) : ℚ) ^ (2 * n) * (Int.lucas (t + q * n) : ℚ) +
            (Int.fib p : ℚ) ^ (2 * n) * (Int.lucas (t - q * n) : ℚ)) / 2 +
          (Int.fib q : ℚ) *
            ((Int.fib (p + q) : ℚ) ^ (2 * n) *
                ((Int.fib (p + q) : ℚ) * (Int.lucas (p + t + q * n) : ℚ) +
                  (Int.fib p : ℚ) * (Int.lucas (q + p + t + q * n) : ℚ)) -
              (Int.fib p : ℚ) ^ (2 * n) *
                ((Int.fib (p + q) : ℚ) * (Int.lucas (p + t - q * n) : ℚ) +
                  (Int.fib p : ℚ) * (Int.lucas (q + p + t - q * n) : ℚ))) /
            (2 * ((Int.fib (p + q) : ℚ) ^ 2 +
              (Int.fib p : ℚ) * (Int.fib (p + q) : ℚ) * (Int.lucas q : ℚ) +
              (-1 : ℚ) ^ q * (Int.fib p : ℚ) ^ 2)) : ℚ) : ℝ) := by
    push_cast; exact hreal
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_zpow, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_neg,
    Rat.cast_one, Rat.cast_ofNat] using rat_cast_eq_of_real (R := R) hq

/-- Second general mixed Fibonacci–Lucas binomial identity (`F_{(2p+q)k + t}` with `F`-weights,
with the `+` sign on `F_p^(2n) F_{t-qn}` repaired), valid for all `n : ℕ` and `p, q, t : ℤ`
with `p ≠ 0 ∨ q ≠ 0`. -/
theorem sum_choose_fib_mixed_fib {R : Type*} [Field R] [CharZero R]
    (n : ℕ) {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (t : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
          (Int.fib p : R) ^ (n - k) * (Int.fib (p + q) : R) ^ (n - k) *
          (Int.fib q : R) ^ (2 * k) * (Int.fib ((2 * p + q) * k + t) : R) =
      ((Int.fib (p + q) : R) ^ (2 * n) * (Int.fib (t + q * n) : R) +
          (Int.fib p : R) ^ (2 * n) * (Int.fib (t - q * n) : R)) / 2 +
        (Int.fib q : R) *
          ((Int.fib (p + q) : R) ^ (2 * n) *
              ((Int.fib (p + q) : R) * (Int.fib (p + t + q * n) : R) +
                (Int.fib p : R) * (Int.fib (q + p + t + q * n) : R)) -
            (Int.fib p : R) ^ (2 * n) *
              ((Int.fib (p + q) : R) * (Int.fib (t + p - q * n) : R) +
                (Int.fib p : R) * (Int.fib (q + p + t - q * n) : R))) /
          (2 * ((Int.fib (p + q) : R) ^ 2 +
            (Int.fib p : R) * (Int.fib (p + q) : R) * (Int.lucas q : R) +
            (-1 : R) ^ q * (Int.fib p : R) ^ 2)) := by
  have hreal := split_frac_of_mul_two_denom (fib_quad_denom_real_ne_zero hpq)
    (sum_choose_fib_mixed_aux n p q t).2
  have hq :
      ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
            (Int.fib p : ℚ) ^ (n - k) * (Int.fib (p + q) : ℚ) ^ (n - k) *
            (Int.fib q : ℚ) ^ (2 * k) * (Int.fib ((2 * p + q) * k + t) : ℚ) : ℚ) : ℝ) =
        ((((Int.fib (p + q) : ℚ) ^ (2 * n) * (Int.fib (t + q * n) : ℚ) +
            (Int.fib p : ℚ) ^ (2 * n) * (Int.fib (t - q * n) : ℚ)) / 2 +
          (Int.fib q : ℚ) *
            ((Int.fib (p + q) : ℚ) ^ (2 * n) *
                ((Int.fib (p + q) : ℚ) * (Int.fib (p + t + q * n) : ℚ) +
                  (Int.fib p : ℚ) * (Int.fib (q + p + t + q * n) : ℚ)) -
              (Int.fib p : ℚ) ^ (2 * n) *
                ((Int.fib (p + q) : ℚ) * (Int.fib (t + p - q * n) : ℚ) +
                  (Int.fib p : ℚ) * (Int.fib (q + p + t - q * n) : ℚ))) /
            (2 * ((Int.fib (p + q) : ℚ) ^ 2 +
              (Int.fib p : ℚ) * (Int.fib (p + q) : ℚ) * (Int.lucas q : ℚ) +
              (-1 : ℚ) ^ q * (Int.fib p : ℚ) ^ 2)) : ℚ) : ℝ) := by
    push_cast; exact hreal
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_zpow, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_neg,
    Rat.cast_one, Rat.cast_ofNat] using rat_cast_eq_of_real (R := R) hq

/-- Third general mixed Fibonacci–Lucas binomial identity (`5^k F_{(2p+q)k + t}` with `L`-weights),
valid unconditionally for all `n : ℕ` and `p, q, t : ℤ`. -/
theorem sum_choose_lucas_mixed_fib {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (p q t : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
          (Int.lucas p : R) ^ (n - k) * (Int.lucas (p + q) : R) ^ (n - k) *
          (Int.fib q : R) ^ (2 * k) * (5 : R) ^ k * (Int.fib ((2 * p + q) * k + t) : R) =
      ((Int.lucas (p + q) : R) ^ (2 * n) * (Int.fib (t + q * n) : R) +
          (Int.lucas p : R) ^ (2 * n) * (Int.fib (t - q * n) : R)) / 2 +
        (Int.fib q : R) *
          ((Int.lucas (p + q) : R) ^ (2 * n) *
              ((Int.lucas (p + q) : R) * (Int.lucas (p + t + q * n) : R) +
                (Int.lucas p : R) * (Int.lucas (q + p + t + q * n) : R)) -
            (Int.lucas p : R) ^ (2 * n) *
              ((Int.lucas (p + q) : R) * (Int.lucas (p + t - q * n) : R) +
                (Int.lucas p : R) * (Int.lucas (q + p + t - q * n) : R))) /
          (2 * ((Int.lucas (p + q) : R) ^ 2 +
            (Int.lucas p : R) * (Int.lucas (p + q) : R) * (Int.lucas q : R) +
            (-1 : R) ^ q * (Int.lucas p : R) ^ 2)) := by
  have hreal := split_frac_of_mul_two_denom (lucas_quad_denom_real_ne_zero p q)
    (sum_choose_lucas_mixed_aux n p q t).1
  have hq :
      ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
            (Int.lucas p : ℚ) ^ (n - k) * (Int.lucas (p + q) : ℚ) ^ (n - k) *
            (Int.fib q : ℚ) ^ (2 * k) * (5 : ℚ) ^ k * (Int.fib ((2 * p + q) * k + t) : ℚ) :
            ℚ) : ℝ) =
        ((((Int.lucas (p + q) : ℚ) ^ (2 * n) * (Int.fib (t + q * n) : ℚ) +
            (Int.lucas p : ℚ) ^ (2 * n) * (Int.fib (t - q * n) : ℚ)) / 2 +
          (Int.fib q : ℚ) *
            ((Int.lucas (p + q) : ℚ) ^ (2 * n) *
                ((Int.lucas (p + q) : ℚ) * (Int.lucas (p + t + q * n) : ℚ) +
                  (Int.lucas p : ℚ) * (Int.lucas (q + p + t + q * n) : ℚ)) -
              (Int.lucas p : ℚ) ^ (2 * n) *
                ((Int.lucas (p + q) : ℚ) * (Int.lucas (p + t - q * n) : ℚ) +
                  (Int.lucas p : ℚ) * (Int.lucas (q + p + t - q * n) : ℚ))) /
            (2 * ((Int.lucas (p + q) : ℚ) ^ 2 +
              (Int.lucas p : ℚ) * (Int.lucas (p + q) : ℚ) * (Int.lucas q : ℚ) +
              (-1 : ℚ) ^ q * (Int.lucas p : ℚ) ^ 2)) : ℚ) : ℝ) := by
    push_cast; exact hreal
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_zpow, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_neg,
    Rat.cast_one, Rat.cast_ofNat] using rat_cast_eq_of_real (R := R) hq

/-- Fourth general mixed Fibonacci–Lucas binomial identity (`5^k L_{(2p+q)k + t}` with `L`-weights,
with the repaired exponent `L_{p+q}^(2n)`), valid unconditionally for all `n : ℕ` and
`p, q, t : ℤ`. -/
theorem sum_choose_lucas_mixed_lucas {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (p q t : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
          (Int.lucas p : R) ^ (n - k) * (Int.lucas (p + q) : R) ^ (n - k) *
          (Int.fib q : R) ^ (2 * k) * (5 : R) ^ k * (Int.lucas ((2 * p + q) * k + t) : R) =
      ((Int.lucas (p + q) : R) ^ (2 * n) * (Int.lucas (t + q * n) : R) +
          (Int.lucas p : R) ^ (2 * n) * (Int.lucas (t - q * n) : R)) / 2 +
        5 * (Int.fib q : R) *
          ((Int.lucas (p + q) : R) ^ (2 * n) *
              ((Int.lucas (p + q) : R) * (Int.fib (p + t + q * n) : R) +
                (Int.lucas p : R) * (Int.fib (q + p + t + q * n) : R)) -
            (Int.lucas p : R) ^ (2 * n) *
              ((Int.lucas (p + q) : R) * (Int.fib (p + t - q * n) : R) +
                (Int.lucas p : R) * (Int.fib (q + p + t - q * n) : R))) /
          (2 * ((Int.lucas (p + q) : R) ^ 2 +
            (Int.lucas p : R) * (Int.lucas (p + q) : R) * (Int.lucas q : R) +
            (-1 : R) ^ q * (Int.lucas p : R) ^ 2)) := by
  have hreal := split_frac_of_mul_two_denom (lucas_quad_denom_real_ne_zero p q)
    (sum_choose_lucas_mixed_aux n p q t).2
  have hq :
      ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (q * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
            (Int.lucas p : ℚ) ^ (n - k) * (Int.lucas (p + q) : ℚ) ^ (n - k) *
            (Int.fib q : ℚ) ^ (2 * k) * (5 : ℚ) ^ k * (Int.lucas ((2 * p + q) * k + t) : ℚ) :
            ℚ) : ℝ) =
        ((((Int.lucas (p + q) : ℚ) ^ (2 * n) * (Int.lucas (t + q * n) : ℚ) +
            (Int.lucas p : ℚ) ^ (2 * n) * (Int.lucas (t - q * n) : ℚ)) / 2 +
          5 * (Int.fib q : ℚ) *
            ((Int.lucas (p + q) : ℚ) ^ (2 * n) *
                ((Int.lucas (p + q) : ℚ) * (Int.fib (p + t + q * n) : ℚ) +
                  (Int.lucas p : ℚ) * (Int.fib (q + p + t + q * n) : ℚ)) -
              (Int.lucas p : ℚ) ^ (2 * n) *
                ((Int.lucas (p + q) : ℚ) * (Int.fib (p + t - q * n) : ℚ) +
                  (Int.lucas p : ℚ) * (Int.fib (q + p + t - q * n) : ℚ))) /
            (2 * ((Int.lucas (p + q) : ℚ) ^ 2 +
              (Int.lucas p : ℚ) * (Int.lucas (p + q) : ℚ) * (Int.lucas q : ℚ) +
              (-1 : ℚ) ^ q * (Int.lucas p : ℚ) ^ 2)) : ℚ) : ℝ) := by
    push_cast; exact hreal
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_zpow, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_neg,
    Rat.cast_one, Rat.cast_ofNat] using rat_cast_eq_of_real (R := R) hq

/-! ### Step-3 and step-5 binomial Fibonacci and Lucas sums (Examples 9 and 10) -/

private lemma lucas_step_add (m : ℤ) : Int.lucas m + Int.lucas (m + 1) = Int.lucas (m + 2) :=
  (Int.lucas_add_two m).symm

private lemma fib_step_add (m : ℤ) : Int.fib m + Int.fib (m + 1) = Int.fib (m + 2) :=
  (Int.fib_add_two m).symm

private lemma lucas_three_sum_id (m : ℤ) :
    Int.lucas m + Int.lucas (m + 3) = 2 * Int.lucas (m + 2) ∧
      Int.lucas (m + 3) - Int.lucas m = 2 * Int.lucas (m + 1) := by
  have h1 := lucas_step_add m; have h2 := lucas_step_add (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring] at h2; omega

private lemma fib_three_sum_id (m : ℤ) :
    Int.fib m + Int.fib (m + 3) = 2 * Int.fib (m + 2) ∧
      Int.fib (m + 3) - Int.fib m = 2 * Int.fib (m + 1) := by
  have h1 := fib_step_add m; have h2 := fib_step_add (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring] at h2; omega

/-- Alternating binomial sum of `L_{3k + t}` for all `n : ℕ` and `t : ℤ`. -/
theorem sum_neg_one_pow_choose_lucas_three_mul_add (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.lucas (3 * (k : ℤ) + t) =
      if Odd n then Int.lucas (t + n) + Int.lucas (t + 1) * Int.lucas n
      else Int.lucas (t + n) + 5 * Int.fib (t + 1) * Int.fib n := by
  have h := sum_choose_fib_mixed_lucas (R := ℚ) n (p := 1) (q := 1) (Or.inl one_ne_zero) t
  have hL' : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (1 * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
        (Int.fib 1 : ℚ) ^ (n - k) * (Int.fib (1 + 1) : ℚ) ^ (n - k) *
        (Int.fib 1 : ℚ) ^ (2 * k) * (Int.lucas ((2 * 1 + 1) * k + t) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ) *
          (Int.lucas (3 * (k : ℤ) + t) : ℚ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [one_mul, show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast,
      show (1 : ℤ) + 1 = 2 by rfl, Int.fib_one, Int.fib_two, show (2 : ℤ) * 1 + 1 = 3 by rfl]
    simp
  rw [hL', show (1 : ℤ) + 1 = 2 by rfl, Int.fib_one, Int.fib_two, Int.lucas_one] at h
  have hl_add := lucas_step_add (t + n + 1)
  have hl_sub := lucas_step_add (t - n + 1)
  rw [show t + n + 1 + 1 = t + n + 2 by ring, show t + n + 1 + 2 = t + n + 3 by ring] at hl_add
  rw [show t - n + 1 + 1 = t - n + 2 by ring, show t - n + 1 + 2 = t - n + 3 by ring] at hl_sub
  have ha := congrArg (Int.cast (R := ℚ)) (lucas_three_sum_id (t + n)).1
  have hs := congrArg (Int.cast (R := ℚ)) (lucas_three_sum_id (t - n)).2
  have hl_add_q := congrArg (Int.cast (R := ℚ)) hl_add
  have hl_sub_q := congrArg (Int.cast (R := ℚ)) hl_sub
  push_cast at ha hs hl_add_q hl_sub_q h
  rw [show 1 + t + 1 * (n : ℤ) = t + n + 1 by ring, show 2 + t + 1 * (n : ℤ) = t + n + 2 by ring,
    show 1 + t - 1 * (n : ℤ) = t - n + 1 by ring, show 2 + t - 1 * (n : ℤ) = t - n + 2 by ring,
    show t + 1 * (n : ℤ) = t + n by ring, show t - 1 * (n : ℤ) = t - n by ring] at h
  simp only [one_pow, one_mul, mul_one] at h
  have hZ : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.lucas (3 * (k : ℤ) + t) =
      Int.lucas (t + n + 2) - Int.lucas (t - n + 1) := by
    apply Int.cast_injective (α := ℚ); push_cast; rw [h, hl_add_q, hl_sub_q]
    linear_combination (ha - hs) / 2
  rw [hZ]
  have hsplit := lucas_step_add (t + n)
  rw [show t + n + 1 = t + 1 + n by ring] at hsplit
  have hadd := Int.two_mul_lucas_add (t + 1) n
  have hsub := Int.two_mul_lucas_sub (t + 1) n
  rw [show t + 1 - (n : ℤ) = t - n + 1 by ring, Int.natAbs_natCast] at hsub
  split_ifs with hn
  · rw [hn.neg_one_pow, mul_neg_one] at hsub; omega
  · rw [(Nat.not_odd_iff_even.mp hn).neg_one_pow, mul_one] at hsub; omega

/-- Alternating binomial sum of `F_{3k + t}` for all `n : ℕ` and `t : ℤ`. -/
theorem sum_neg_one_pow_choose_fib_three_mul_add (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.fib (3 * (k : ℤ) + t) =
      if Odd n then Int.fib (t + n) + Int.fib (t + 1) * Int.lucas n
      else Int.fib (t + n) + Int.lucas (t + 1) * Int.fib n := by
  have h := sum_choose_fib_mixed_fib (R := ℚ) n (p := 1) (q := 1) (Or.inl one_ne_zero) t
  have hL' : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (1 * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
        (Int.fib 1 : ℚ) ^ (n - k) * (Int.fib (1 + 1) : ℚ) ^ (n - k) *
        (Int.fib 1 : ℚ) ^ (2 * k) * (Int.fib ((2 * 1 + 1) * k + t) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ) *
          (Int.fib (3 * (k : ℤ) + t) : ℚ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [one_mul, show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast,
      show (1 : ℤ) + 1 = 2 by rfl, Int.fib_one, Int.fib_two, show (2 : ℤ) * 1 + 1 = 3 by rfl]
    simp
  rw [hL', show (1 : ℤ) + 1 = 2 by rfl, Int.fib_one, Int.fib_two, Int.lucas_one] at h
  have hf_add := fib_step_add (t + n + 1)
  have hf_sub := fib_step_add (t - n + 1)
  rw [show t + n + 1 + 1 = t + n + 2 by ring, show t + n + 1 + 2 = t + n + 3 by ring] at hf_add
  rw [show t - n + 1 + 1 = t - n + 2 by ring, show t - n + 1 + 2 = t - n + 3 by ring] at hf_sub
  have ha := congrArg (Int.cast (R := ℚ)) (fib_three_sum_id (t + n)).1
  have hs := congrArg (Int.cast (R := ℚ)) (fib_three_sum_id (t - n)).2
  have hf_add_q := congrArg (Int.cast (R := ℚ)) hf_add
  have hf_sub_q := congrArg (Int.cast (R := ℚ)) hf_sub
  push_cast at ha hs hf_add_q hf_sub_q h
  rw [show 1 + t + 1 * (n : ℤ) = t + n + 1 by ring, show 2 + t + 1 * (n : ℤ) = t + n + 2 by ring,
    show t + 1 - 1 * (n : ℤ) = t - n + 1 by ring, show 2 + t - 1 * (n : ℤ) = t - n + 2 by ring,
    show t + 1 * (n : ℤ) = t + n by ring, show t - 1 * (n : ℤ) = t - n by ring] at h
  simp only [one_pow, one_mul, mul_one] at h
  have hZ : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.fib (3 * (k : ℤ) + t) =
      Int.fib (t + n + 2) - Int.fib (t - n + 1) := by
    apply Int.cast_injective (α := ℚ); push_cast; rw [h, hf_add_q, hf_sub_q]
    linear_combination (ha - hs) / 2
  rw [hZ]
  have hsplit := fib_step_add (t + n)
  rw [show t + n + 1 = t + 1 + n by ring] at hsplit
  have hadd := Int.two_mul_fib_add (t + 1) n
  have hsub := Int.two_mul_fib_sub (t + 1) n
  rw [show t + 1 - (n : ℤ) = t - n + 1 by ring, Int.natAbs_natCast] at hsub
  split_ifs with hn
  · rw [hn.neg_one_pow, mul_neg_one] at hsub; omega
  · rw [(Nat.not_odd_iff_even.mp hn).neg_one_pow, mul_one] at hsub; omega

/-- Specialization at `t = 0` of the alternating binomial sum of `L_{3k}`. -/
theorem sum_neg_one_pow_choose_lucas_three_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.lucas (3 * (k : ℤ)) =
      if Odd n then 2 * Int.lucas n else 2 * Int.lucas (n + 1) := by
  have h := sum_neg_one_pow_choose_lucas_three_mul_add n 0
  simp only [add_zero, zero_add, Int.lucas_one, Int.fib_one, one_mul] at h
  rw [h]
  have hl : Int.lucas n + 5 * Int.fib n = 2 * Int.lucas ((n : ℤ) + 1) := by
    have h1 := Int.two_mul_lucas_add n 1; rw [Int.fib_one, Int.lucas_one] at h1; omega
  split_ifs with hn
  · ring
  · exact hl

/-- Specialization at `t = 0` of the alternating binomial sum of `F_{3k}`. -/
theorem sum_neg_one_pow_choose_fib_three_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.fib (3 * (k : ℤ)) =
      if Odd n then 2 * Int.fib (n + 1) else 2 * Int.fib n := by
  have h := sum_neg_one_pow_choose_fib_three_mul_add n 0
  simp only [add_zero, zero_add, Int.lucas_one, Int.fib_one, one_mul] at h
  rw [h]; split_ifs with hn
  · exact (Int.two_mul_fib_add_one n).symm
  · ring

/-- Specialization at `t = -1` of the alternating binomial sum of `L_{3k - 1}`. -/
theorem sum_neg_one_pow_choose_lucas_three_mul_sub_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.lucas (3 * (k : ℤ) - 1) =
      if Odd n then Int.lucas ((n : ℤ) + 2) else Int.lucas ((n : ℤ) - 1) := by
  have h := sum_neg_one_pow_choose_lucas_three_mul_add n (-1)
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.lucas (3 * (k : ℤ) - 1) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.lucas (3 * (k : ℤ) + -1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [sub_eq_add_neg]
  rw [hsum_eq, h, show -1 + (n : ℤ) = (n : ℤ) - 1 by ring, show (-1 : ℤ) + 1 = 0 by ring,
    Int.lucas_zero, Int.fib_zero]
  split_ifs with hn
  · have h1 := lucas_step_add (n : ℤ); have h2 := lucas_step_add ((n : ℤ) - 1)
    rw [show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by ring, show (n : ℤ) - 1 + 1 = n by ring] at h2
    omega
  · simp

/-- Specialization at `t = -1` of the alternating binomial sum of `F_{3k - 1}`. -/
theorem sum_neg_one_pow_choose_fib_three_mul_sub_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.fib (3 * (k : ℤ) - 1) =
      if Odd n then Int.fib ((n : ℤ) - 1) else Int.fib ((n : ℤ) + 2) := by
  have h := sum_neg_one_pow_choose_fib_three_mul_add n (-1)
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.fib (3 * (k : ℤ) - 1) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.fib (3 * (k : ℤ) + -1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [sub_eq_add_neg]
  rw [hsum_eq, h, show -1 + (n : ℤ) = (n : ℤ) - 1 by ring, show (-1 : ℤ) + 1 = 0 by ring,
    Int.lucas_zero, Int.fib_zero]
  split_ifs with hn
  · simp
  · have h1 := fib_step_add (n : ℤ); have h2 := fib_step_add ((n : ℤ) - 1)
    rw [show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by ring, show (n : ℤ) - 1 + 1 = n by ring] at h2
    omega

private lemma fib_two_add_one_eq : Int.fib (2 + 1 : ℤ) = 2 := by
  simpa using Int.fib_add_two 1

private lemma lucas_five_sum_id (m : ℤ) :
    5 * Int.lucas m + 2 * Int.lucas (m + 2) + Int.lucas (m + 3) = 20 * Int.fib (m + 1) ∧
      5 * Int.lucas m - 2 * Int.lucas (m + 2) - Int.lucas (m + 3) = -(10 * Int.fib m) := by
  have hm0 := Int.lucas_eq_fib_sub_one_add_fib_add_one m
  have hm2 := Int.lucas_eq_fib_sub_one_add_fib_add_one (m + 2)
  have hm3 := Int.lucas_eq_fib_sub_one_add_fib_add_one (m + 3)
  have hf0 := Int.fib_add_two (m - 1); have hf1 := Int.fib_add_two m
  have hf2 := Int.fib_add_two (m + 1); have hf3 := Int.fib_add_two (m + 2)
  rw [show m - 1 + 2 = m + 1 by ring, show m - 1 + 1 = m by ring] at hf0
  rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at hf2
  rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at hf3
  rw [show m + 2 - 1 = m + 1 by ring, show m + 2 + 1 = m + 3 by ring] at hm2
  rw [show m + 3 - 1 = m + 2 by ring, show m + 3 + 1 = m + 4 by ring] at hm3
  omega

/-- Binomial sum of `(-2)^(n - k) C(n + k, n - k) L_{5k + t}` for all `n : ℕ` and `t : ℤ`. -/
theorem sum_neg_two_pow_choose_lucas_five_mul_add (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-2 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) * Int.lucas (5 * (k : ℤ) + t) =
      2 ^ (2 * n + 1) * Int.fib (t + n + 1) - Int.fib (t - n) := by
  have h := sum_choose_fib_mixed_lucas (R := ℚ) n (p := 2) (q := 1) (Or.inl (by decide)) t
  have hL' : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (1 * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
        (Int.fib 2 : ℚ) ^ (n - k) * (Int.fib (2 + 1) : ℚ) ^ (n - k) *
        (Int.fib 1 : ℚ) ^ (2 * k) * (Int.lucas ((2 * 2 + 1) * k + t) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (-2 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ) *
          (Int.lucas (5 * (k : ℤ) + t) : ℚ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [one_mul, show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast,
      fib_two_add_one_eq, Int.fib_two, Int.fib_one, show (2 : ℤ) * 2 + 1 = 5 by rfl,
      show (-2 : ℚ) ^ (n - k) = (-1 : ℚ) ^ (n - k) * (2 : ℚ) ^ (n - k) by rw [← mul_pow]; ring]
    simp only [Int.cast_one, one_pow, mul_one, Int.cast_ofNat]; ring
  rw [hL', fib_two_add_one_eq, Int.fib_two, Int.fib_one, Int.lucas_one] at h
  have ha := congrArg (Int.cast (R := ℚ)) (lucas_five_sum_id (t + n)).1
  have hs := congrArg (Int.cast (R := ℚ)) (lucas_five_sum_id (t - n)).2
  push_cast at ha hs h
  have h4n : (2 : ℚ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have h2p1 : (2 : ℚ) ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ', h4n]
  have hq :
      ∑ k ∈ Finset.range (n + 1),
          (-2 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ) *
            (Int.lucas (5 * (k : ℤ) + t) : ℚ) =
        (2 : ℚ) ^ (2 * n + 1) * (Int.fib (t + n + 1) : ℚ) - (Int.fib (t - n) : ℚ) := by
    rw [h, show 2 + t + 1 * (n : ℤ) = t + n + 2 by ring,
      show 3 + t + 1 * (n : ℤ) = t + n + 3 by ring,
      show 2 + t - 1 * (n : ℤ) = t - n + 2 by ring,
      show 3 + t - 1 * (n : ℤ) = t - n + 3 by ring,
      show t + 1 * (n : ℤ) = t + n by ring, show t - 1 * (n : ℤ) = t - n by ring, h2p1, h4n]
    rw [show t + (n : ℤ) + 1 = t + n + 1 by ring] at ha
    linear_combination (4 ^ n * ha + hs) / 10
  apply Int.cast_injective (α := ℚ); push_cast; exact hq

/-- Binomial sum of `(-2)^(n - k) C(n + k, n - k) F_{5k + t}` over any characteristic-zero
field `R` for all `n : ℕ` and `t : ℤ`. -/
theorem sum_neg_two_pow_choose_fib_five_mul_add {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
        (-2 : R) ^ (n - k) * ((n + k).choose (n - k) : R) * (Int.fib (5 * (k : ℤ) + t) : R) =
      ((2 : R) ^ (2 * n + 1) * (Int.lucas (t + n + 1) : R) - (Int.lucas (t - n) : R)) / 5 := by
  have h := sum_choose_fib_mixed_fib (R := ℚ) n (p := 2) (q := 1) (Or.inl (by decide)) t
  have hL' : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (1 * ((n : ℤ) - k)) * ((n + k).choose (n - k) : ℚ) *
        (Int.fib 2 : ℚ) ^ (n - k) * (Int.fib (2 + 1) : ℚ) ^ (n - k) *
        (Int.fib 1 : ℚ) ^ (2 * k) * (Int.fib ((2 * 2 + 1) * k + t) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (-2 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ) * (Int.fib (5 * (k : ℤ) + t) : ℚ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [one_mul, show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast,
      fib_two_add_one_eq, Int.fib_two, Int.fib_one, show (2 : ℤ) * 2 + 1 = 5 by rfl,
      show (-2 : ℚ) ^ (n - k) = (-1 : ℚ) ^ (n - k) * (2 : ℚ) ^ (n - k) by rw [← mul_pow]; ring]
    simp only [Int.cast_one, one_pow, mul_one, Int.cast_ofNat]; ring
  rw [hL', fib_two_add_one_eq, Int.fib_two, Int.fib_one, Int.lucas_one] at h
  have hF_luc1 : ∀ m : ℤ, 5 * Int.fib m + 2 * Int.fib (m + 2) + Int.fib (m + 3) =
      4 * Int.lucas (m + 1) := fun m ↦ by
    have hm1 := Int.lucas_eq_fib_sub_one_add_fib_add_one (m + 1)
    have hf0 := Int.fib_add_two m; have hf1 := Int.fib_add_two (m + 1)
    rw [show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring] at hm1
    rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at hf1; omega
  have hF_luc2 : ∀ m : ℤ, 5 * Int.fib m - 2 * Int.fib (m + 2) - Int.fib (m + 3) =
      -(2 * Int.lucas m) := fun m ↦ by
    have hm0 := Int.lucas_eq_two_mul_fib_add_one_sub_fib m
    have hf0 := Int.fib_add_two m; have hf1 := Int.fib_add_two (m + 1)
    rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at hf1; omega
  have ha := congrArg (Int.cast (R := ℚ)) (hF_luc1 (t + n))
  have hs := congrArg (Int.cast (R := ℚ)) (hF_luc2 (t - n))
  push_cast at ha hs h
  have h4n : (2 : ℚ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have h2p1 : (2 : ℚ) ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ', h4n]
  have hq :
      ∑ k ∈ Finset.range (n + 1),
          (-2 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ) *
            (Int.fib (5 * (k : ℤ) + t) : ℚ) =
        ((2 : ℚ) ^ (2 * n + 1) * (Int.lucas (t + n + 1) : ℚ) - (Int.lucas (t - n) : ℚ)) / 5 := by
    rw [h, show 2 + t + 1 * (n : ℤ) = t + n + 2 by ring,
      show 3 + t + 1 * (n : ℤ) = t + n + 3 by ring,
      show t + 2 - 1 * (n : ℤ) = t - n + 2 by ring,
      show 3 + t - 1 * (n : ℤ) = t - n + 3 by ring,
      show t + 1 * (n : ℤ) = t + n by ring, show t - 1 * (n : ℤ) = t - n by ring, h2p1, h4n]
    rw [show t + (n : ℤ) + 1 = t + n + 1 by ring] at ha
    linear_combination (4 ^ n * ha + hs) / 10
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_pow,
    Rat.cast_intCast, Rat.cast_natCast, Rat.cast_neg, Rat.cast_ofNat] using
      congrArg (Rat.cast (K := R)) hq

/-! ### Rational and radical-weighted sums (Theorems 24 and 25) -/

/-- Binomial sum of `(-1)^k C(n + k, n - k) (2 L_{2p} / (√5 F_{2p}))^(2k)` (repaired denominator
`F_{2p}`), valid for all `n : ℕ` and nonzero `p : ℤ`. -/
theorem sum_neg_one_pow_choose_two_mul_lucas_div_sqrt_five_fib (n : ℕ) {p : ℤ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((n + k).choose (n - k) : ℝ) *
          (2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) =
      (-1 : ℝ) ^ ((n : ℤ) - p) *
        ((Int.lucas p : ℝ) ^ (4 * n + 2) - 5 ^ (2 * n + 1) * (Int.fib p : ℝ) ^ (4 * n + 2)) /
        (4 * 5 ^ n * (Int.fib (2 * p) : ℝ) ^ (2 * n)) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hs5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have hlp : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hf2p : (Int.fib (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (mul_ne_zero two_ne_zero hp))
  have hf2p_eq : (Int.fib (2 * p) : ℝ) = (Int.fib p : ℝ) * (Int.lucas p : ℝ) := by
    exact_mod_cast Int.fib_two_mul_eq_fib_mul_lucas p
  have hl2p_eq : 2 * (Int.lucas (2 * p) : ℝ) =
      5 * (Int.fib p : ℝ) ^ 2 + (Int.lucas p : ℝ) ^ 2 := by
    exact_mod_cast Int.two_mul_lucas_two_mul p
  have hnorm_eq : (Int.lucas p : ℝ) ^ 2 - 5 * (Int.fib p : ℝ) ^ 2 = 4 * (-1 : ℝ) ^ p := by
    have h := congrArg (Int.cast (R := ℝ)) (Int.lucas_sq_sub_five_mul_fib_sq p)
    push_cast at h; simpa [neg_one_pow_natAbs_eq_zpow] using h
  let r : ℝ := (Int.lucas p : ℝ) / (√5 * (Int.fib p : ℝ))
  have hr0 : r ≠ 0 := div_ne_zero hlp (mul_ne_zero hs5 hfp)
  have hr_add : r + r⁻¹ = 2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ)) := by
    dsimp [r]; rw [inv_div, hl2p_eq, hf2p_eq]; field_simp [hs5, hfp, hlp]; rw [hs5_sq]; ring
  have hr_sub : r - r⁻¹ = 4 * (-1 : ℝ) ^ p / (√5 * (Int.fib (2 * p) : ℝ)) := by
    dsimp [r]; rw [inv_div, hf2p_eq, ← hnorm_eq]; field_simp [hs5, hfp, hlp]; rw [hs5_sq]; ring
  have hr_sub_ne : r - r⁻¹ ≠ 0 := by
    rw [hr_sub]
    exact div_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero p (by norm_num)))
      (mul_ne_zero hs5 hf2p)
  have hres := sum_neg_one_pow_choose_add_inv_sq n hr0 hr_sub_ne
  rw [hr_add, hr_sub] at hres
  have hscale := congrArg ((-1 : ℝ) ^ n * ·) hres
  have hLHS :
      (-1 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * ((n + k).choose (n - k) : ℝ) *
            (2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((n + k).choose (n - k) : ℝ) *
            (2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
      have hsplit : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [hsplit]; have hsq : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) = 1 := by
        rw [← mul_pow]; simp
      linear_combination hsq * (-1 : ℝ) ^ k
    linear_combination ((n + k).choose (n - k) : ℝ) *
      (2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) * hsign
  rw [hLHS] at hscale; rw [hscale]
  have hs5_pow : √5 ^ (2 * n + 1) = 5 ^ n * √5 := by
    rw [pow_succ, pow_mul (√5) 2 n, hs5_sq]
  have h5_2n1 : (5 : ℝ) ^ (2 * n + 1) = (√5) ^ (4 * n + 2) := by
    rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, pow_mul, hs5_sq]
  have hsign_np : (-1 : ℝ) ^ ((n : ℤ) - p) = (-1 : ℝ) ^ n / (-1 : ℝ) ^ p := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, div_eq_mul_inv]
  have h4n2 : ∀ a : ℝ, a ^ (4 * n + 2) = (a ^ (2 * n + 1)) ^ 2 := fun a ↦ by
    rw [← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by ring]
  dsimp [r]
  rw [inv_div, div_pow, div_pow, mul_pow, hs5_pow, h5_2n1, hsign_np, h4n2, h4n2, h4n2]
  field_simp [hs5, hfp, hlp, hf2p]
  rw [hf2p_eq, hs5_pow, mul_pow, pow_succ (Int.fib p : ℝ) (2 * n),
    pow_succ (Int.lucas p : ℝ) (2 * n)]
  ring

private lemma fib_add_mul_fib_sub (p q : ℤ) :
    Int.fib (p + q) * Int.fib (p - q) =
      Int.fib p ^ 2 - (-1 : ℤ) ^ (p - q).natAbs * Int.fib q ^ 2 := by
  apply Int.cast_injective (α := ℝ); push_cast
  rw [neg_one_pow_natAbs_eq_zpow, real_fib_eq, real_fib_eq, real_fib_eq, real_fib_eq]
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hmul : alpha ^ (p - q) * beta ^ (p - q) = (-1 : ℝ) ^ (p - q) := by
    rw [← mul_zpow, alpha_mul_beta]
  have h1 : alpha ^ (p + q) * alpha ^ (p - q) = alpha ^ (2 * p) := by
    rw [← zpow_add₀ alpha_ne_zero]; congr 1; ring
  have h2 : beta ^ (p + q) * beta ^ (p - q) = beta ^ (2 * p) := by
    rw [← zpow_add₀ beta_ne_zero]; congr 1; ring
  have h3 : alpha ^ (p + q) * beta ^ (p - q) = (-1 : ℝ) ^ (p - q) * alpha ^ (2 * q) := by
    rw [show p + q = (p - q) + 2 * q by ring, zpow_add₀ alpha_ne_zero, mul_assoc,
      mul_comm (alpha ^ (2 * q)), ← mul_assoc, hmul]
  have h4 : beta ^ (p + q) * alpha ^ (p - q) = (-1 : ℝ) ^ (p - q) * beta ^ (2 * q) := by
    rw [show p + q = (p - q) + 2 * q by ring, zpow_add₀ beta_ne_zero, mul_assoc,
      mul_comm (beta ^ (2 * q)), ← mul_assoc, mul_comm (beta ^ (p - q)), hmul]
  have h5 : (alpha ^ p) ^ 2 = alpha ^ (2 * p) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have h6 : (beta ^ p) ^ 2 = beta ^ (2 * p) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have h7 : (alpha ^ q) ^ 2 = alpha ^ (2 * q) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have h8 : (beta ^ q) ^ 2 = beta ^ (2 * q) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have h9 : alpha ^ p * beta ^ p = (-1 : ℝ) ^ p := by rw [← mul_zpow, alpha_mul_beta]
  have h10 : alpha ^ q * beta ^ q = (-1 : ℝ) ^ q := by rw [← mul_zpow, alpha_mul_beta]
  have h11 : (-1 : ℝ) ^ p = (-1 : ℝ) ^ (p - q) * (-1 : ℝ) ^ q := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have hnum : (alpha ^ (p + q) - beta ^ (p + q)) * (alpha ^ (p - q) - beta ^ (p - q)) =
      (alpha ^ p - beta ^ p) ^ 2 - (-1 : ℝ) ^ (p - q) * (alpha ^ q - beta ^ q) ^ 2 := by
    calc
      (alpha ^ (p + q) - beta ^ (p + q)) * (alpha ^ (p - q) - beta ^ (p - q))
        = alpha ^ (p + q) * alpha ^ (p - q) + beta ^ (p + q) * beta ^ (p - q) -
            alpha ^ (p + q) * beta ^ (p - q) - beta ^ (p + q) * alpha ^ (p - q) := by ring
      _ = alpha ^ (2 * p) + beta ^ (2 * p) -
            (-1 : ℝ) ^ (p - q) * (alpha ^ (2 * q) + beta ^ (2 * q)) := by
          rw [h1, h2, h3, h4]; ring
      _ = (alpha ^ p - beta ^ p) ^ 2 - (-1 : ℝ) ^ (p - q) * (alpha ^ q - beta ^ q) ^ 2 := by
          rw [sub_sq, sub_sq, h5, h6, h7, h8, mul_assoc 2 (alpha ^ p), h9,
            mul_assoc 2 (alpha ^ q), h10, h11]; ring
  field_simp [hs5]; exact hnum

/-- Binomial sum of `(-1)^((p - q)(n - k)) C(n + k, n - k) (F_{p+q} F_{p-q} / (F_p F_q))^(2k)`,
valid for all `n : ℕ` and nonzero `p, q : ℤ` satisfying `F_p^2 + (-1)^(p - q) F_q^2 ≠ 0`. -/
theorem sum_choose_fib_add_mul_fib_sub_div {R : Type*} [Field R] [CharZero R]
    (n : ℕ) {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hden : Int.fib p ^ 2 + (-1 : ℤ) ^ (p - q).natAbs * Int.fib q ^ 2 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ ((p - q) * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
          ((Int.fib (p + q) : R) * (Int.fib (p - q) : R) /
            ((Int.fib p : R) * (Int.fib q : R))) ^ (2 * k) =
      ((Int.fib p : R) ^ (4 * n + 2) + (-1 : R) ^ (p - q) * (Int.fib q : R) ^ (4 * n + 2)) /
        ((Int.fib q : R) ^ (2 * n) * (Int.fib p : R) ^ (2 * n) *
          ((Int.fib p : R) ^ 2 + (-1 : R) ^ (p - q) * (Int.fib q : R) ^ 2)) := by
  have hfp : (Int.fib p : R) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have hfq : (Int.fib q : R) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hq)
  set fp : R := (Int.fib p : R); set fq : R := (Int.fib q : R); let r : R := fp / fq
  have hr0 : r ≠ 0 := div_ne_zero hfp hfq
  have hprod : (Int.fib (p + q) : R) * (Int.fib (p - q) : R) =
      fp ^ 2 - (-1 : R) ^ (p - q) * fq ^ 2 := by
    have h := congrArg (Int.cast (R := R)) (fib_add_mul_fib_sub p q)
    push_cast at h; simpa [neg_one_pow_natAbs_eq_zpow, fp, fq] using h
  have hden_R : fp ^ 2 + (-1 : R) ^ (p - q) * fq ^ 2 ≠ 0 := by
    have h := Int.cast_ne_zero (α := R) |>.mpr hden
    push_cast at h; simpa [neg_one_pow_natAbs_eq_zpow, fp, fq] using h
  have h4n2 : ∀ a : R, a ^ (4 * n + 2) = (a ^ (2 * n + 1)) ^ 2 := fun a ↦ by
    rw [← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by ring]
  have h2n1 : ∀ a : R, a ^ (2 * n + 1) = a ^ (2 * n) * a := fun a ↦ pow_succ a (2 * n)
  rcases Int.even_or_odd (p - q) with hpq_ev | hpq_odd
  · have hm1 : (-1 : R) ^ (p - q) = 1 := neg_one_zpow_even hpq_ev
    have harg : (Int.fib (p + q) : R) * (Int.fib (p - q) : R) / (fp * fq) = r - r⁻¹ := by
      dsimp [r]; rw [hprod, hm1, one_mul, inv_div]; field_simp [hfp, hfq]
    have hadd_ne : r + r⁻¹ ≠ 0 := by
      dsimp [r]; rw [inv_div, show fp / fq + fq / fp = (fp ^ 2 + fq ^ 2) / (fp * fq) by
        field_simp [hfp, hfq]]
      rw [hm1, one_mul] at hden_R; exact div_ne_zero hden_R (mul_ne_zero hfp hfq)
    have hres := sum_choose_sub_inv_sq n hr0 hadd_ne
    rw [← harg] at hres
    have hLHS :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ ((p - q) * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
              ((Int.fib (p + q) : R) * (Int.fib (p - q) : R) / (fp * fq)) ^ (2 * k) =
          ∑ k ∈ Finset.range (n + 1),
            ((n + k).choose (n - k) : R) *
              ((Int.fib (p + q) : R) * (Int.fib (p - q) : R) / (fp * fq)) ^ (2 * k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [zpow_mul, hm1, one_zpow, one_mul]
    rw [hLHS, hres, hm1, one_mul]; dsimp [r]
    rw [inv_div, div_pow, div_pow, h4n2 fp, h4n2 fq, h2n1 fp, h2n1 fq]
    rw [hm1, one_mul] at hden_R; field_simp [hfp, hfq, hden_R]
  · have hm1 : (-1 : R) ^ (p - q) = -1 := neg_one_zpow_odd hpq_odd
    have harg : (Int.fib (p + q) : R) * (Int.fib (p - q) : R) / (fp * fq) = r + r⁻¹ := by
      dsimp [r]; rw [hprod, hm1, neg_one_mul, sub_neg_eq_add, inv_div]; field_simp [hfp, hfq]
    have hsub_ne : r - r⁻¹ ≠ 0 := by
      dsimp [r]; rw [inv_div, show fp / fq - fq / fp = (fp ^ 2 - fq ^ 2) / (fp * fq) by
        field_simp [hfp, hfq]]
      rw [hm1, neg_one_mul, ← sub_eq_add_neg] at hden_R
      exact div_ne_zero hden_R (mul_ne_zero hfp hfq)
    have hres := sum_neg_one_pow_choose_add_inv_sq n hr0 hsub_ne
    rw [← harg] at hres
    have hLHS :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ ((p - q) * ((n : ℤ) - k)) * ((n + k).choose (n - k) : R) *
              ((Int.fib (p + q) : R) * (Int.fib (p - q) : R) / (fp * fq)) ^ (2 * k) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * ((n + k).choose (n - k) : R) *
              ((Int.fib (p + q) : R) * (Int.fib (p - q) : R) / (fp * fq)) ^ (2 * k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [zpow_mul, hm1, show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hLHS, hres]; simp only [hm1, neg_one_mul, ← sub_eq_add_neg]; dsimp [r]
    rw [inv_div, div_pow, div_pow, h4n2 fp, h4n2 fq, h2n1 fp, h2n1 fq]
    rw [hm1, neg_one_mul, ← sub_eq_add_neg] at hden_R
    field_simp [hfp, hfq, hden_R]

end Papers.arxiv_2308_04567
