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
# Binomial Fibonacci and Lucas Sums from Identities Involving $U_n(x)$

Formalization of the first half of Section 3 of Adegoke, Frontczak, and Goy (`arXiv:2308.04567`,
lines 697--776), inside `namespace Papers.arxiv_2308_04567`. Lemma 5 through Theorem 21 are
formalized in `ChebyshevUSums.lean`.

## Main declarations

* `Papers.arxiv_2308_04567.sum_neg_two_pow_waring_chebU_sub`,
  `Papers.arxiv_2308_04567.sum_neg_two_pow_waring_chebU_add`,
  `Papers.arxiv_2308_04567.sum_four_pow_sub_one_chebU`,
  `Papers.arxiv_2308_04567.sum_neg_four_pow_mul_sq_chebU`:
  derivative-derived Chebyshev-II binomial identities (`\label{main_id5}`, `main_id6`).
* `Papers.arxiv_2308_04567.sum_waring_ratio_eq_half_fib_two_mul`,
  `Papers.arxiv_2308_04567.sum_neg_five_pow_waring_ratio_eq_half_fib_two_mul`,
  `Papers.arxiv_2308_04567.sum_neg_one_pow_waring_lucas_three_mul`,
  `Papers.arxiv_2308_04567.chebU_eval_sqrt_five_div_two`,
  `Papers.arxiv_2308_04567.sum_neg_two_pow_waring_chebT_comp_chebU`,
  `Papers.arxiv_2308_04567.chebU_eval_chebT_eq_div`:
  specialization and composition identities for `U_n`.
* `Papers.arxiv_2308_04567.chebU_eval_lucas_div_two_of_even`,
  `Papers.arxiv_2308_04567.chebU_eval_I_mul_lucas_div_two_of_odd`,
  `Papers.arxiv_2308_04567.chebU_eval_sqrt_five_fib_div_two_of_odd`,
  `Papers.arxiv_2308_04567.chebU_eval_I_mul_sqrt_five_fib_div_two_of_even`,
  `Papers.arxiv_2308_04567.sum_waring_lucas_pow_eq_fib_two_mul_div`,
  `Papers.arxiv_2308_04567.sum_waring_five_pow_fib_eq_fib_two_mul_div`:
  Lemma 4 and Theorem 15.

## Source correspondence

* Section 3 (first half) of `main.tex` (lines 697--776):
  * `\label{main_id5}`, and unnumbered displays (lines 700--737).
  * Lemma 4 (`\label{Lem.hspwn3b}`, lines 739--756) and Theorem 15 (`\label{thm.nl0qyn5}`,
    lines 759--776).

## Formalization Notes

* Equation `\label{main_id5}` (line 701), lower sign: the source wrote `+ U_{n-1}(x)` instead of
  `(-1)^n U_{n-1}(x)` (fails at `n = 1`); formalized with the corrected `(-1)^n` factor.
* Lemma 4 (`\label{Lem.hspwn3b}`, line 749): the `p` and `n` odd case of `U_n(√5 F_p / 2)` wrote
  `F_p F_{p(n+1)} F_p / L_p` instead of `√5 F_{p(n+1)} / L_p`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev

/-! ### Private algebraic and sign helpers -/

private lemma rat_eq_of_real_eq {a b : ℚ} (h : (a : ℝ) = (b : ℝ)) : a = b :=
  Rat.cast_injective h

private lemma field_eq_of_rat_eq {R : Type*} [Field R] [CharZero R] {a b : ℚ} (h : a = b) :
    (algebraMap ℚ R) a = (algebraMap ℚ R) b :=
  congrArg (algebraMap ℚ R) h

private lemma neg_one_pow_mul_zpow_sub {R : Type*} [Field R] (n k : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ ((n : ℤ) - (k : ℤ)) = (-1 : R) ^ k := by
  rw [← zpow_natCast (-1 : R) n, ← zpow_add₀ (by norm_num : (-1 : R) ≠ 0),
    show (n : ℤ) + ((n : ℤ) - (k : ℤ)) = 2 * n - k by ring,
    zpow_sub₀ (by norm_num), zpow_mul, show (-1 : R) ^ (2 : ℤ) = 1 by norm_num,
    one_zpow, one_div, zpow_natCast, ← inv_pow, show (-1 : R)⁻¹ = -1 by norm_num]

private lemma neg_one_zpow_mul_parity {R : Type*} [Field R] {a b : ℤ} :
    (-1 : R) ^ (a * b) = if Even a then 1 else (-1 : R) ^ b := by
  split_ifs with ha
  · exact neg_one_zpow_even (ha.mul_right b)
  · rcases Int.even_or_odd b with hb | hb
    · rw [neg_one_zpow_even (hb.mul_left a), neg_one_zpow_even hb]
    · rw [neg_one_zpow_odd ((Int.not_even_iff_odd.mp ha).mul hb), neg_one_zpow_odd hb]

private lemma eval_U_complex_of_real (m : ℤ) (r : ℝ) :
    (U ℂ m).eval (r : ℂ) = (((U ℝ m).eval r : ℝ) : ℂ) := by
  rw [← map_U Complex.ofRealHom m, Polynomial.eval_map]
  simp [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]

/-! ### Derivative Chebyshev-II identities and specializations -/

/-- Upper-sign Chebyshev-II binomial identity with `(1 - x)^{k-1}` weights over any
characteristic-zero field `R` and `n : ℕ`. -/
theorem sum_neg_two_pow_waring_chebU_sub {R : Type*} [Field R] [CharZero R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.Icc 1 n,
        (-2 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 - x) ^ (k - 1) =
      -(U R (n - 1 : ℤ)).eval x :=
  (sum_neg_two_pow_waring_chebU n x).1

/-- Lower-sign Chebyshev-II binomial identity with `(1 + x)^{k-1}` weights (corrected phase
`(-1)^n` replacing `+1`, which fails at `n = 1`) over any characteristic-zero field `R` and
`n : ℕ`. -/
theorem sum_neg_two_pow_waring_chebU_add {R : Type*} [Field R] [CharZero R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.Icc 1 n,
        (-2 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 + x) ^ (k - 1) =
      (-1 : R) ^ n * (U R (n - 1 : ℤ)).eval x :=
  (sum_neg_two_pow_waring_chebU n x).2

/-- Quadratic `4^k (x^2 - 1)^{k-1}` Chebyshev-II binomial identity over any characteristic-zero
field `R` for `x ≠ 0` and `n : ℕ`. -/
theorem sum_four_pow_sub_one_chebU {R : Type*} [Field R] [CharZero R] (n : ℕ) {x : R}
    (hx : x ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (x ^ 2 - 1) ^ (k - 1) =
      (U R (2 * n - 1 : ℤ)).eval x / x := by
  have h := (sum_four_pow_chebU n x).1
  rw [eq_div_iff hx, Finset.sum_mul]
  exact h

/-- Quadratic `(-4)^k x^{2k}` Chebyshev-II binomial identity over any characteristic-zero field
`R` and `n : ℕ`. -/
theorem sum_neg_four_pow_mul_sq_chebU {R : Type*} [Field R] [CharZero R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.Icc 1 n,
        (-4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * x ^ (2 * k) =
      (-1 : R) ^ n * x * (U R (2 * n - 1 : ℤ)).eval x :=
  (sum_four_pow_chebU n x).2

/-- Evaluation of `U_n(√5 / 2)` for all `n : ℕ`: `L_{n+1}` for `n` even and `√5 F_{n+1}` for
`n` odd. -/
theorem chebU_eval_sqrt_five_div_two (n : ℕ) :
    (U ℝ n).eval (√5 / 2) =
      if Even n then (Int.lucas (n + 1 : ℕ) : ℝ)
      else √5 * (Int.fib (n + 1 : ℕ) : ℝ) := by
  have hs : (1 / 2 : ℝ) ^ 2 = (√5 / 2) ^ 2 - 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h := two_mul_chebU_eval_of_sq hs n
  have hp : √5 / 2 + 1 / 2 = alpha := by rw [alpha_def]; ring
  have hm : √5 / 2 - 1 / 2 = -beta := by rw [beta_def]; ring
  rw [hp, hm, show 2 * (1 / 2 : ℝ) * (U ℝ n).eval (√5 / 2) = (U ℝ n).eval (√5 / 2) by ring] at h
  rw [h, neg_pow]
  have hL : (Int.lucas (n + 1 : ℕ) : ℝ) = alpha ^ (n + 1) + beta ^ (n + 1) := by
    have hr := real_lucas_eq (n + 1 : ℕ)
    push_cast [zpow_natCast] at hr ⊢
    exact hr
  have hF : √5 * (Int.fib (n + 1 : ℕ) : ℝ) = alpha ^ (n + 1) - beta ^ (n + 1) := by
    have hr := alpha_zpow_sub_beta_zpow (n + 1 : ℕ)
    push_cast [zpow_natCast] at hr ⊢
    exact hr.symm
  split_ifs with hn
  · have hn1 : Odd (n + 1) := hn.add_one
    rw [hn1.neg_one_pow, hL]
    ring
  · have hn1 : Even (n + 1) := (Nat.not_even_iff_odd.mp hn).add_one
    rw [hn1.neg_one_pow, hF]
    ring

private lemma scale_neg_two_pow {R : Type*} [Field R] (n : ℕ) (y : R) :
    ∑ k ∈ Finset.Icc 1 n, (-2 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * y ^ (k - 1) =
      (-2 : R) * ∑ k ∈ Finset.Icc 1 n, (-2 * y) ^ (k - 1) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
  simp only [Nat.add_sub_cancel, pow_succ, mul_pow]; ring

private lemma chebU_eval_three_div_two (n : ℕ) :
    (U ℝ (n - 1 : ℤ)).eval (3 / 2) = (Int.fib (2 * n : ℕ) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hs : (√5 / 2 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 - 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hbin := two_mul_chebU_eval_of_sq hs (n - 1)
    have hp : 3 / 2 + √5 / 2 = alpha ^ 2 := by rw [alpha_sq, alpha_def]; ring
    have hm : 3 / 2 - √5 / 2 = beta ^ 2 := by rw [beta_sq, beta_def]; ring
    rw [hp, hm, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), ← pow_mul, ← pow_mul,
      ← zpow_natCast alpha (2 * n), ← zpow_natCast beta (2 * n), alpha_zpow_sub_beta_zpow,
      show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hbin
    have hs5 : (√5 : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hs5; push_cast at hbin ⊢; linarith

/-- Unweighted `k / (n + k) * C(n + k, n - k)` sum equals `F_{2n} / 2` over any
characteristic-zero field `R`. -/
theorem sum_waring_ratio_eq_half_fib_two_mul {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) =
      (Int.fib (2 * n : ℕ) : R) / 2 := by
  have hQ : ∑ k ∈ Finset.Icc 1 n,
      ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) =
      (Int.fib (2 * n : ℕ) : ℚ) / 2 := by
    apply rat_eq_of_real_eq; push_cast
    have hU := sum_neg_two_pow_waring_chebU_sub n (3 / 2 : ℝ)
    rw [chebU_eval_three_div_two n, scale_neg_two_pow n,
      show (-2 : ℝ) * (1 - 3 / 2 : ℝ) = 1 by norm_num] at hU
    simp only [one_pow, one_mul] at hU
    push_cast at hU ⊢; linarith
  simpa [map_sum] using field_eq_of_rat_eq (R := R) hQ

/-- Alternating `(-5)^{k-1}` weighted `k / (n + k) * C(n + k, n - k)` sum equals
`(-1)^{n-1} F_{2n} / 2` over any characteristic-zero field `R`. -/
theorem sum_neg_five_pow_waring_ratio_eq_half_fib_two_mul {R : Type*} [Field R] [CharZero R]
    (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-5 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) =
      (-1 : R) ^ (n - 1) / 2 * (Int.fib (2 * n : ℕ) : R) := by
  have hQ : ∑ k ∈ Finset.Icc 1 n,
      (-5 : ℚ) ^ (k - 1) * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
        ((n + k).choose (n - k) : ℚ) =
      (-1 : ℚ) ^ (n - 1) / 2 * (Int.fib (2 * n : ℕ) : ℚ) := by
    apply rat_eq_of_real_eq; push_cast
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hU := sum_neg_two_pow_waring_chebU_add n (3 / 2 : ℝ)
      rw [chebU_eval_three_div_two n, scale_neg_two_pow n,
        show (-2 : ℝ) * (1 + 3 / 2 : ℝ) = -5 by norm_num,
        show (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          ring] at hU
      have hU' := hU; simp only [Nat.cast_mul, Nat.cast_ofNat] at hU' ⊢; linarith
  simpa [map_sum] using field_eq_of_rat_eq (R := R) hQ

/-- Alternating sum with `L_{3(k - 1)}` equals `(1 - (-1)^n) / 2 * L_n` over any
characteristic-zero field `R`. -/
theorem sum_neg_one_pow_waring_lucas_three_mul {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (Int.lucas (3 * (k - 1) : ℕ) : R) =
      ((1 - (-1 : R) ^ n) / 2) * (Int.lucas n : R) := by
  have hQ : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
        ((n + k).choose (n - k) : ℚ) * (Int.lucas (3 * (k - 1) : ℕ) : ℚ) =
      ((1 - (-1 : ℚ) ^ n) / 2) * (Int.lucas n : ℚ) := by
    apply rat_eq_of_real_eq
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have h1 := sum_neg_two_pow_waring_chebU_sub n (√5 / 2)
      have h2 := sum_neg_two_pow_waring_chebU_add n (√5 / 2)
      have ha3 : 1 + √5 / 2 = alpha ^ 3 / 2 := by
        have ha : alpha ^ 3 = 2 * alpha + 1 := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, alpha_sq]; ring_nf; rw [alpha_sq]; ring
        rw [ha, alpha_def]; ring
      have hb3 : 1 - √5 / 2 = beta ^ 3 / 2 := by
        have hb : beta ^ 3 = 2 * beta + 1 := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, beta_sq]; ring_nf; rw [beta_sq]; ring
        rw [hb, beta_def]; ring
      rw [scale_neg_two_pow n, hb3,
        show (-2 : ℝ) * (beta ^ 3 / 2) = -beta ^ 3 by ring] at h1
      rw [scale_neg_two_pow n, ha3,
        show (-2 : ℝ) * (alpha ^ 3 / 2) = -alpha ^ 3 by ring] at h2
      have hcomb := congrArg₂ (· + ·) h2 h1
      rw [← mul_add, ← Finset.sum_add_distrib] at hcomb
      have hL_sum : ∑ k ∈ Finset.Icc 1 n,
          ((-alpha ^ 3) ^ (k - 1) * (↑k / (↑n + ↑k)) * ↑((n + k).choose (n - k)) +
           (-beta ^ 3) ^ (k - 1) * (↑k / (↑n + ↑k)) * ↑((n + k).choose (n - k))) =
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
            ((n + k).choose (n - k) : ℝ) * (Int.lucas (3 * (k - 1) : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hL := real_lucas_eq (3 * (k - 1) : ℕ)
        simp only [zpow_natCast] at hL
        rw [neg_eq_neg_one_mul (alpha ^ 3), neg_eq_neg_one_mul (beta ^ 3), mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, hL]; ring
      have hU := chebU_eval_sqrt_five_div_two (n - 1)
      rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hU
      rw [hL_sum, hU] at hcomb
      rcases n.even_or_odd with hn_ev | hn_odd
      · have hn1 : ¬ Even (n - 1) := by
          obtain ⟨r, rfl⟩ := hn_ev; rw [Nat.not_even_iff_odd]; exact ⟨r - 1, by omega⟩
        simp only [hn1, ↓reduceIte, hn_ev.neg_one_pow] at hcomb
        push_cast at hcomb ⊢; rw [hn_ev.neg_one_pow]; linarith
      · have hn1 : Even (n - 1) := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r, by omega⟩
        simp only [hn1, ↓reduceIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)] at hcomb
        push_cast at hcomb ⊢; rw [hn_odd.neg_one_pow] at hcomb ⊢; linarith
  simpa [map_sum] using field_eq_of_rat_eq (R := R) hQ

/-- Composition evaluation `U_{m-1}(T_n(x)) = U_{mn-1}(x) / U_{n-1}(x)` over any field `R`,
provided `U_{n-1}(x) ≠ 0`. -/
theorem chebU_eval_chebT_eq_div {R : Type*} [Field R] (m n : ℕ) {x : R}
    (hx : (U R ((n : ℤ) - 1)).eval x ≠ 0) :
    (U R ((m : ℤ) - 1)).eval ((T R n).eval x) =
      (U R ((m : ℤ) * (n : ℤ) - 1)).eval x / (U R ((n : ℤ) - 1)).eval x := by
  rw [eq_div_iff hx, chebU_mul_sub_one_eq_comp]

/-- Composition binomial identities combining Chebyshev-II binomial weights with `U_{n-1}(T_m(x))`
over any characteristic-zero field `R`, assuming `U_{m-1}(x) ≠ 0`. -/
theorem sum_neg_two_pow_waring_chebT_comp_chebU {R : Type*} [Field R] [CharZero R]
    (n m : ℕ) {x : R} (hx : (U R ((m : ℤ) - 1)).eval x ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (-2 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 - (T R m).eval x) ^ (k - 1) =
      (U R ((n : ℤ) * (m : ℤ) - 1)).eval x / (2 * (U R ((m : ℤ) - 1)).eval x) ∧
    ∑ k ∈ Finset.Icc 1 n,
        (-2 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 + (T R m).eval x) ^ (k - 1) =
      (-1 : R) ^ (n - 1) *
        ((U R ((n : ℤ) * (m : ℤ) - 1)).eval x / (2 * (U R ((m : ℤ) - 1)).eval x)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have h := sum_neg_two_pow_waring_chebU n ((T R m).eval x)
    have hcomp := chebU_eval_chebT_eq_div n m hx
    have hmul : ∀ y : R, (-2 : R) * ∑ k ∈ Finset.Icc 1 n,
        (-2 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
          y ^ (k - 1) =
        ∑ k ∈ Finset.Icc 1 n, (-2 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * y ^ (k - 1) := fun y ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    have h2 : (-2 : R) ≠ 0 := by norm_num
    refine ⟨mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_⟩
    · rw [hmul, h.1, hcomp]; field_simp [hx]
    · rw [hmul, h.2, hcomp, show (-1 : R) ^ n = -((-1 : R) ^ (n - 1)) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring]
      field_simp [hx]

/-! ### Fibonacci and Lucas specializations of `U_n` and `(-4)^k` Waring sums -/

private lemma lucas_sq_sub_five_fib_sq_of_even {p : ℤ} (hp : Even p) :
    Int.lucas p ^ 2 - 5 * Int.fib p ^ 2 = 4 := by
  have h := Int.lucas_sq_sub_five_mul_fib_sq p
  rw [(Int.natAbs_even.mpr hp).neg_one_pow] at h; linarith

private lemma lucas_sq_sub_five_fib_sq_of_odd {p : ℤ} (hp : Odd p) :
    Int.lucas p ^ 2 - 5 * Int.fib p ^ 2 = -4 := by
  have h := Int.lucas_sq_sub_five_mul_fib_sq p
  rw [(Nat.not_even_iff_odd.mp (by rwa [Int.natAbs_even, Int.not_even_iff_odd])).neg_one_pow] at h
  linarith

private lemma complexAlpha_zpow_eq (p : ℤ) :
    ((Int.lucas p : ℂ) + (√5 : ℂ) * (Int.fib p : ℂ)) / 2 = complexAlpha ^ p := by
  have hr := congrArg ((↑) : ℝ → ℂ) (alpha_zpow_eq_half_lucas_add_fib p)
  push_cast at hr; rw [complexAlpha_def]; linear_combination -hr / 2

private lemma complexBeta_zpow_eq (p : ℤ) :
    ((Int.lucas p : ℂ) - (√5 : ℂ) * (Int.fib p : ℂ)) / 2 = complexBeta ^ p := by
  have hr := congrArg ((↑) : ℝ → ℂ) (beta_zpow_eq_half_lucas_sub_fib p)
  push_cast at hr; rw [complexBeta_def]; linear_combination -hr / 2

/-- Evaluation `U_n(L_p / 2) = F_{p(n+1)} / F_p` for even `p ≠ 0` and all `n : ℕ`. -/
theorem chebU_eval_lucas_div_two_of_even {p : ℤ} (hp : Even p) (hp0 : p ≠ 0) (n : ℕ) :
    (U ℝ n).eval ((Int.lucas p : ℝ) / 2) =
      (Int.fib (p * (n + 1 : ℕ)) : ℝ) / (Int.fib p : ℝ) := by
  have hs : (√5 * (Int.fib p : ℝ) / 2) ^ 2 = ((Int.lucas p : ℝ) / 2) ^ 2 - 1 := by
    have hnorm := congrArg (Int.cast (R := ℝ)) (lucas_sq_sub_five_fib_sq_of_even hp)
    push_cast at hnorm; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow]; linarith
  have h := two_mul_chebU_eval_of_sq hs n
  have had : (Int.lucas p : ℝ) / 2 + √5 * (Int.fib p : ℝ) / 2 = alpha ^ p := by
    linarith [alpha_zpow_eq_half_lucas_add_fib p]
  have hsb : (Int.lucas p : ℝ) / 2 - √5 * (Int.fib p : ℝ) / 2 = beta ^ p := by
    linarith [beta_zpow_eq_half_lucas_sub_fib p]
  rw [had, hsb, ← zpow_natCast (alpha ^ p), ← zpow_natCast (beta ^ p), ← zpow_mul, ← zpow_mul] at h
  have hfib := alpha_zpow_sub_beta_zpow (p * (n + 1 : ℕ))
  have hfp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp0)
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  push_cast at h hfib ⊢; rw [eq_div_iff hfp]; apply mul_left_cancel₀ hs5; linarith

/-- Evaluation `U_n(i L_p / 2) = i^n F_{p(n+1)} / F_p` for odd `p` and all `n : ℕ`. -/
theorem chebU_eval_I_mul_lucas_div_two_of_odd {p : ℤ} (hp : Odd p) (n : ℕ) :
    (U ℂ n).eval (Complex.I * (Int.lucas p : ℂ) / 2) =
      Complex.I ^ n * (Int.fib (p * (n + 1 : ℕ)) : ℂ) / (Int.fib p : ℂ) := by
  have hp0 : p ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℤ)) hp
  have hs : (Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2) ^ 2 =
      (Complex.I * (Int.lucas p : ℂ) / 2) ^ 2 - 1 := by
    have hnorm := congrArg (Int.cast (R := ℂ)) (lucas_sq_sub_five_fib_sq_of_odd hp)
    push_cast at hnorm
    have hsq5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [div_pow, mul_pow, mul_pow, Complex.I_sq, hsq5, div_pow, mul_pow, Complex.I_sq]
    linear_combination hnorm / 4
  have h := two_mul_chebU_eval_of_sq hs n
  have had : Complex.I * (Int.lucas p : ℂ) / 2 + Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2 =
      Complex.I * complexAlpha ^ p := by rw [← complexAlpha_zpow_eq p]; ring
  have hsb : Complex.I * (Int.lucas p : ℂ) / 2 - Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2 =
      Complex.I * complexBeta ^ p := by rw [← complexBeta_zpow_eq p]; ring
  rw [had, hsb, mul_pow, mul_pow, ← zpow_natCast (complexAlpha ^ p),
    ← zpow_natCast (complexBeta ^ p), ← zpow_mul, ← zpow_mul] at h
  have hfib := complexAlpha_zpow_sub_complexBeta_zpow (p * (n + 1 : ℕ))
  have hfp : (Int.fib p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp0)
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  rw [eq_div_iff hfp]; apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hs5)
  have h_lhs : Complex.I * (√5 : ℂ) *
      ((U ℂ n).eval (Complex.I * (Int.lucas p : ℂ) / 2) * (Int.fib p : ℂ)) =
      2 * (Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2) *
        (U ℂ n).eval (Complex.I * (Int.lucas p : ℂ) / 2) := by ring
  rw [h_lhs, h, ← mul_sub]; push_cast at hfib ⊢; rw [hfib, pow_succ Complex.I n]; ring

/-- Evaluation (odd `p`, repaired odd-`n` numerator replacing `F_p F_{p(n+1)} F_p`):
`U_n(√5 F_p / 2)` equals `L_{p(n+1)} / L_p` for even `n` and `√5 F_{p(n+1)} / L_p` for odd `n`. -/
theorem chebU_eval_sqrt_five_fib_div_two_of_odd {p : ℤ} (hp : Odd p) (n : ℕ) :
    (U ℝ n).eval (√5 * (Int.fib p : ℝ) / 2) =
      if Even n then (Int.lucas (p * (n + 1 : ℕ)) : ℝ) / (Int.lucas p : ℝ)
      else √5 * (Int.fib (p * (n + 1 : ℕ)) : ℝ) / (Int.lucas p : ℝ) := by
  have hs : ((Int.lucas p : ℝ) / 2) ^ 2 = (√5 * (Int.fib p : ℝ) / 2) ^ 2 - 1 := by
    have hnorm := congrArg (Int.cast (R := ℝ)) (lucas_sq_sub_five_fib_sq_of_odd hp)
    push_cast at hnorm; rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have h := two_mul_chebU_eval_of_sq hs n
  have had : √5 * (Int.fib p : ℝ) / 2 + (Int.lucas p : ℝ) / 2 = alpha ^ p := by
    linarith [alpha_zpow_eq_half_lucas_add_fib p]
  have hsb : √5 * (Int.fib p : ℝ) / 2 - (Int.lucas p : ℝ) / 2 = -(beta ^ p) := by
    linarith [beta_zpow_eq_half_lucas_sub_fib p]
  rw [had, hsb, neg_pow, ← zpow_natCast (alpha ^ p), ← zpow_natCast (beta ^ p),
    ← zpow_mul, ← zpow_mul] at h
  have hLp : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hL := real_lucas_eq (p * (n + 1 : ℕ))
  have hF := alpha_zpow_sub_beta_zpow (p * (n + 1 : ℕ))
  push_cast at h hL hF ⊢
  split_ifs with hn
  · rw [hn.add_one.neg_one_pow] at h; rw [eq_div_iff hLp]; linarith
  · rw [(Nat.not_even_iff_odd.mp hn).add_one.neg_one_pow] at h; rw [eq_div_iff hLp]; linarith

/-- Evaluation `U_n(i √5 F_p / 2)`: equals `i^n L_{p(n+1)} / L_p` for even `n` and
`i^n √5 F_{p(n+1)} / L_p` for odd `n` when `p` is even. -/
theorem chebU_eval_I_mul_sqrt_five_fib_div_two_of_even {p : ℤ} (hp : Even p) (n : ℕ) :
    (U ℂ n).eval (Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2) =
      if Even n then Complex.I ^ n * (Int.lucas (p * (n + 1 : ℕ)) : ℂ) / (Int.lucas p : ℂ)
      else Complex.I ^ n * (√5 : ℂ) * (Int.fib (p * (n + 1 : ℕ)) : ℂ) / (Int.lucas p : ℂ) := by
  have hs : (Complex.I * (Int.lucas p : ℂ) / 2) ^ 2 =
      (Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2) ^ 2 - 1 := by
    have hnorm := congrArg (Int.cast (R := ℂ)) (lucas_sq_sub_five_fib_sq_of_even hp)
    push_cast at hnorm
    have hsq5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [div_pow, mul_pow, Complex.I_sq, div_pow, mul_pow, mul_pow, Complex.I_sq, hsq5]
    linear_combination -hnorm / 4
  have h := two_mul_chebU_eval_of_sq hs n
  have had : Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2 + Complex.I * (Int.lucas p : ℂ) / 2 =
      Complex.I * complexAlpha ^ p := by rw [← complexAlpha_zpow_eq p]; ring
  have hsb : Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2 - Complex.I * (Int.lucas p : ℂ) / 2 =
      -(Complex.I * complexBeta ^ p) := by rw [← complexBeta_zpow_eq p]; ring
  rw [had, hsb, neg_pow, mul_pow, mul_pow, ← zpow_natCast (complexAlpha ^ p),
    ← zpow_natCast (complexBeta ^ p), ← zpow_mul, ← zpow_mul] at h
  have hLp : (Int.lucas p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hL := complex_lucas_eq (p * (n + 1 : ℕ))
  have hF := complexAlpha_zpow_sub_complexBeta_zpow (p * (n + 1 : ℕ))
  push_cast at h hL hF ⊢
  have h_lhs : Complex.I * ((U ℂ n).eval (Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2) *
      (Int.lucas p : ℂ)) =
      2 * (Complex.I * (Int.lucas p : ℂ) / 2) *
        (U ℂ n).eval (Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2) := by ring
  split_ifs with hn
  · rw [hn.add_one.neg_one_pow] at h; rw [eq_div_iff hLp]
    apply mul_left_cancel₀ Complex.I_ne_zero; rw [h_lhs, h, pow_succ Complex.I n, hL]; ring
  · rw [(Nat.not_even_iff_odd.mp hn).add_one.neg_one_pow] at h; rw [eq_div_iff hLp]
    apply mul_left_cancel₀ Complex.I_ne_zero; rw [h_lhs, h, pow_succ Complex.I n]
    linear_combination (Complex.I * Complex.I ^ n) * hF

private lemma thm15_reduce {n : ℕ} {e : ℤ} {c v x rhs : ℂ} (hc : c ≠ 0) (hv : v ≠ 0)
    (hx : (-4 : ℂ) * x ^ 2 = (-1 : ℂ) ^ e * c * v ^ 2)
    (hrhs : (-1 : ℂ) ^ n * x * (U ℂ (2 * n - 1 : ℤ)).eval x =
      (-1 : ℂ) ^ (e * n) * c * v * rhs) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (e * ((n : ℤ) - (k : ℤ))) *
        ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
        c ^ (k - 1) * v ^ (2 * k - 1) = rhs := by
  have h7 := sum_neg_four_pow_mul_sq_chebU n x
  rw [hrhs] at h7
  have ha : (-1 : ℂ) ^ (e * n) * c * v ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) hc) hv
  refine mul_left_cancel₀ ha ?_
  rw [Finset.mul_sum, ← h7]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
  simp only [Nat.add_sub_cancel]
  have hsign : (-1 : ℂ) ^ (e * (n : ℤ)) * (-1 : ℂ) ^ (e * ((n : ℤ) - ↑(j + 1))) =
      ((-1 : ℂ) ^ e) ^ (j + 1) := by
    rw [neg_one_zpow_mul_parity, neg_one_zpow_mul_parity]
    split_ifs with he
    · simp [neg_one_zpow_even he]
    · rw [zpow_natCast, neg_one_pow_mul_zpow_sub (R := ℂ) n (j + 1),
        neg_one_zpow_odd (Int.not_even_iff_odd.mp he)]
  have hcv : c * c ^ j = c ^ (j + 1) := (pow_succ' c j).symm
  have hvv : v * v ^ (2 * (j + 1) - 1) = (v ^ 2) ^ (j + 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), pow_mul]
  rw [show (-1 : ℂ) ^ (e * (n : ℤ)) * c * v * ((-1 : ℂ) ^ (e * ((n : ℤ) - ↑(j + 1))) *
      (↑(j + 1) / (↑n + ↑(j + 1))) * ↑((n + (j + 1)).choose (n - (j + 1))) *
      c ^ j * v ^ (2 * (j + 1) - 1)) =
      ((-1 : ℂ) ^ (e * (n : ℤ)) * (-1 : ℂ) ^ (e * ((n : ℤ) - ↑(j + 1)))) *
      (c * c ^ j) * (v * v ^ (2 * (j + 1) - 1)) *
      (↑(j + 1) / (↑n + ↑(j + 1)) * ↑((n + (j + 1)).choose (n - (j + 1)))) by ring,
    hsign, hcv, hvv, ← mul_pow, ← mul_pow, ← hx, mul_pow, ← pow_mul]; ring

private lemma thm15_I_pow {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℂ) ^ n * Complex.I * Complex.I ^ (2 * n - 1) = 1 := by
  rw [mul_assoc, ← pow_succ' Complex.I (2 * n - 1), Nat.sub_add_cancel (by omega),
    pow_mul, Complex.I_sq, ← mul_pow]; norm_num

/-- Alternating Lucas-power binomial sum: for `1 ≤ n` and `p ≠ 0`,
`∑_{k=1}^n (-1)^{(p-1)(n-k)} (k / (n+k)) C(n+k, n-k) L_p^{2k-1} = F_{2np} / (2 F_p)` over any
characteristic-zero field `R`. -/
theorem sum_waring_lucas_pow_eq_fib_two_mul_div {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) {p : ℤ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ ((p - 1) * ((n : ℤ) - (k : ℤ))) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        (Int.lucas p : R) ^ (2 * k - 1) =
      (Int.fib (2 * (n : ℤ) * p) : R) / (2 * (Int.fib p : R)) := by
  have hQ : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ ((p - 1) * ((n : ℤ) - (k : ℤ))) *
        ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) *
        (Int.lucas p : ℚ) ^ (2 * k - 1) =
      (Int.fib (2 * (n : ℤ) * p) : ℚ) / (2 * (Int.fib p : ℚ)) := by
    apply Rat.cast_injective (α := ℂ); push_cast
    have hLp : (Int.lucas p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
    have hn_eq : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
    have hnp : p * ((2 * n - 1 : ℕ) + 1 : ℕ) = 2 * (n : ℤ) * p := by
      rw [Nat.sub_add_cancel (by omega)]; push_cast; ring
    rcases Int.even_or_odd p with hp_ev | hp_od
    · have hpo : Odd (p - 1) := hp_ev.sub_odd odd_one
      have hU := chebU_eval_lucas_div_two_of_even hp_ev hp (2 * n - 1)
      simpa using thm15_reduce (c := 1) (v := (Int.lucas p : ℂ))
        (x := (((Int.lucas p : ℝ) / 2 : ℝ) : ℂ)) one_ne_zero hLp
        (by rw [neg_one_zpow_odd hpo]; push_cast; ring) (by
          rw [eval_U_complex_of_real, ← hn_eq, hU, hnp, neg_one_zpow_mul_parity]
          simp only [Int.not_even_iff_odd.mpr hpo, ↓reduceIte, zpow_natCast]; push_cast; ring)
    · have hpe : Even (p - 1) := hp_od.sub_odd odd_one
      have hU := chebU_eval_I_mul_lucas_div_two_of_odd hp_od (2 * n - 1)
      rw [hn_eq, hnp] at hU
      simpa using thm15_reduce (c := 1) (v := (Int.lucas p : ℂ))
        (x := Complex.I * (Int.lucas p : ℂ) / 2) one_ne_zero hLp
        (by rw [neg_one_zpow_even hpe, div_pow, mul_pow, Complex.I_sq]; ring) (by
          rw [hU, neg_one_zpow_even (hpe.mul_right n)]
          linear_combination ((Int.lucas p : ℂ) * (Int.fib (2 * (n : ℤ) * p) : ℂ) /
            (2 * (Int.fib p : ℂ))) * thm15_I_pow hn)
  simpa [map_sum] using field_eq_of_rat_eq (R := R) hQ

/-- Alternating Fibonacci-power binomial sum: for `1 ≤ n` and all `p : ℤ`,
`∑_{k=1}^n (-1)^{p(n-k)} (k / (n+k)) C(n+k, n-k) 5^{k-1} F_p^{2k-1} = F_{2np} / (2 L_p)` over
any characteristic-zero field `R`. -/
theorem sum_waring_five_pow_fib_eq_fib_two_mul_div {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (p : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (p * ((n : ℤ) - (k : ℤ))) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        (5 : R) ^ (k - 1) * (Int.fib p : R) ^ (2 * k - 1) =
      (Int.fib (2 * (n : ℤ) * p) : R) / (2 * (Int.lucas p : R)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [mul_zero, Int.fib_zero, Int.cast_zero, zero_div, Int.lucas_zero, Int.cast_ofNat]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
  · have hQ : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (p * ((n : ℤ) - (k : ℤ))) *
          ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) *
          (5 : ℚ) ^ (k - 1) * (Int.fib p : ℚ) ^ (2 * k - 1) =
        (Int.fib (2 * (n : ℤ) * p) : ℚ) / (2 * (Int.lucas p : ℚ)) := by
      apply Rat.cast_injective (α := ℂ); push_cast
      have hfp : (Int.fib p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp0)
      have hsq5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      have hn_eq : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
      have hnp : p * ((2 * n - 1 : ℕ) + 1 : ℕ) = 2 * (n : ℤ) * p := by
        rw [Nat.sub_add_cancel (by omega)]; push_cast; ring
      have hod2 : ¬ Even (2 * n - 1) := by rw [Nat.not_even_iff_odd]; exact ⟨n - 1, by omega⟩
      rcases Int.even_or_odd p with hp_ev | hp_od
      · have hU := chebU_eval_I_mul_sqrt_five_fib_div_two_of_even hp_ev (2 * n - 1)
        simp only [hod2, ↓reduceIte, hn_eq, hnp] at hU
        refine thm15_reduce (c := 5) (v := (Int.fib p : ℂ))
          (x := Complex.I * (√5 : ℂ) * (Int.fib p : ℂ) / 2) (by norm_num) hfp
          (by rw [neg_one_zpow_even hp_ev, div_pow, mul_pow, mul_pow, Complex.I_sq, hsq5]; ring) ?_
        rw [hU, neg_one_zpow_even (hp_ev.mul_right n)]
        linear_combination (5 * (Int.fib p : ℂ) * (Int.fib (2 * (n : ℤ) * p) : ℂ) /
          (2 * (Int.lucas p : ℂ))) * thm15_I_pow hn +
          ((-1 : ℂ) ^ n * Complex.I * Complex.I ^ (2 * n - 1) * (Int.fib p : ℂ) *
            (Int.fib (2 * (n : ℤ) * p) : ℂ) / (2 * (Int.lucas p : ℂ))) * hsq5
      · have hU := chebU_eval_sqrt_five_fib_div_two_of_odd hp_od (2 * n - 1)
        simp only [hod2, ↓reduceIte] at hU
        refine thm15_reduce (c := 5) (v := (Int.fib p : ℂ))
          (x := ((√5 * (Int.fib p : ℝ) / 2 : ℝ) : ℂ)) (by norm_num) hfp
          (by rw [neg_one_zpow_odd hp_od]; push_cast; rw [div_pow, mul_pow, hsq5]; ring) ?_
        rw [eval_U_complex_of_real, ← hn_eq, hU, hnp, neg_one_zpow_mul_parity]
        simp only [Int.not_even_iff_odd.mpr hp_od, ↓reduceIte, zpow_natCast]; push_cast
        linear_combination ((-1 : ℂ) ^ n * (Int.fib p : ℂ) *
          (Int.fib (2 * (n : ℤ) * p) : ℂ) / (2 * (Int.lucas p : ℂ))) * hsq5
    simpa [map_sum] using field_eq_of_rat_eq (R := R) hQ

end Papers.arxiv_2308_04567
