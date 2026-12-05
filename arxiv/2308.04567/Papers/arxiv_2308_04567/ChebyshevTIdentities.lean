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
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Binomial Fibonacci and Lucas Sums from Identities Involving $T_n(x)$

Formalization of Section 2 of Adegoke, Frontczak, and Goy (`arXiv:2308.04567`), deriving binomial
Fibonacci and Lucas sum identities of Girard--Waring weight $\frac{n}{n+k}\binom{n+k}{n-k}$ from
shifted Chebyshev polynomial identities involving $T_n(x)$.

## Main declarations

* `thm1_main_id1`, `thm1_main_id2`, `eq_main_id3`, `eq_main_id4`: shifted and quadratic Chebyshev
  binomial expansions over `ℂ`.
* `example1_eval_zero`, `example1_eval_neg_one`, `example2_lucas`, `example2_fib`,
  `example2_integrality`: basic evaluations at `0`, `-1`, and `α, β`.
* `thm2_chebT_add_of_odd`, `thm2_chebT_sub_of_odd`, `thm2_chebU_add_of_odd`,
  `thm2_chebU_sub_of_odd`, `thm2_chebT_add_of_even`, `thm2_chebT_sub_of_even`,
  `thm2_chebU_add_of_even`, `thm2_chebU_sub_of_even`, `thm2_integrality`: closed-form integer
  expressions and integrality for `T_n(α^s) ± T_n(β^s)` and `U_n(α^s) ± U_n(β^s)`.
* `example3_two`, `example3_three`, `example3_unit`, `example3_four`.
* `lem1_chebT_lucas_half`, `lem1_chebT_sqrt5_fib_half`, `lem1_specializations`,
  `thm3_lucas_and_fib`, `thm4_odd_odd_odd`, `thm4_odd_even`, `thm4_even`,
  `example4_alpha_chains`, `example4_lucas_sums`: Chebyshev evaluations and quadratic/shifted sums.
* `eq_h51c7s8`, `lem2_odd`, `lem2_even`, `eq_wry7jin`, `eq_410_and_414`, `thm5_all`,
  `remark1_all`: hyperbolic `cosh (n * artanh ...)` identities and quadratic Fibonacci/Lucas sums.

## Source correspondence

* Section 2 (first half) of `main.tex` (lines 178--444):
  * `\label{thm1}` (`thm1_main_id1`, `thm1_main_id2`), `\label{main_id3}` (`eq_main_id3`),
    `\label{main_id4}` (`eq_main_id4`), Examples 1--2 (`example1_*`, `example2_*`).
  * Theorem 2 (`thm2_*`), Example 3 (`example3_*`), `\label{lem.v25emwx}` (`lem1_*`),
    `\label{thm_xxx}` (`thm3_lucas_and_fib`), Theorem 4 (`thm4_*`), `\label{ex.lhwdd75}`
    (`example4_*`).
  * Lemma 2 (`eq_h51c7s8`, `lem2_odd`, `lem2_even`), `\label{eq.wry7jin}` (`eq_wry7jin`),
    unnumbered displays lines 410--415 (`eq_410_and_414`), Theorem 5 (`thm5_all`),
    Remark 1 (`remark1_all`).
  * Remainder of Section 2 (Theorem 6 through Example 8) is formalized in `ChebyshevTSums.lean`.

## Formalization Notes

* Example 3, lines 295--296: the second Chebyshev argument is `-√5 * β / 2` (not `√5 * β / 2`),
  since `1 - (-√5 * β / 2) = -β / 2`. Lines 297--298: the RHS is `T_n(α^3) ± T_n(β^3)`
  (not `T_n(2α) ± T_n(2β)`).
* Lemma 2 (`eq.qefdypb`, `eq.y8mmtsi`) requires `0 < p` because for odd `n` and `p < 0`,
  `L_p < 0` (odd `p`) and `F_p < 0` (even `p`) make the LHS negative while `cosh(...) > 0`.
* Lines 414--415: `625^k` is corrected to `625^n` and the summand factor is
  `(4^k + (-1)^k * L_{2p}^{2k}) / ((2n + k) * F_{2p}^{2k})`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev Finset

/-! ### Shared helpers for Binet, Waring, and Chebyshev evaluations -/

private lemma neg_one_zpow_nat (R : Type*) [DivisionRing R] (k : ℕ) :
    (-1 : R) ^ (k : ℤ) = (-1 : R) ^ k := by
  simp

/-- Splits `(-1) ^ (n - k)` into `(-1) ^ n * (-1) ^ k` over a field. -/
lemma neg_one_zpow_sub (R : Type*) [Field R] (n k : ℕ) :
    (-1 : R) ^ ((n : ℤ) - (k : ℤ)) = (-1 : R) ^ n * (-1 : R) ^ k := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : R) ≠ 0), zpow_neg, neg_one_zpow_nat,
    neg_one_zpow_nat, ← inv_pow, show (-1 : R)⁻¹ = -1 by norm_num]

/-- Evaluates `T_n` at `(w + w⁻¹) / 2` as `(w^n + w⁻¹^n) / 2` for `w ≠ 0`. -/
lemma chebT_eval_half_add_inv {R : Type*} [Field R] [CharZero R]
    {w : R} (hw : w ≠ 0) (n : ℕ) :
    (T R n).eval ((w + w⁻¹) / 2) = (w ^ n + w⁻¹ ^ n) / 2 := by
  have hs : ((w - w⁻¹) / 2) ^ 2 = ((w + w⁻¹) / 2) ^ 2 - 1 := by field_simp [hw]; ring
  have h := two_mul_chebT_eval_of_sq hs n
  rw [show (w + w⁻¹) / 2 + (w - w⁻¹) / 2 = w by ring,
    show (w + w⁻¹) / 2 - (w - w⁻¹) / 2 = w⁻¹ by ring] at h
  have h2 : (2 : R) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h2; rw [h]; field_simp [h2]

/-- Waring linear-shift identity with `(-4)^k z^k` evaluating to `(-1)^n T_n(2z - 1)`. -/
lemma sum_neg_four_pow_chebT_linear {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (z : R) :
    ∑ k ∈ range (n + 1),
        (-4 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * z ^ k =
      (-1 : R) ^ n * (T R n).eval (2 * z - 1) := by
  rw [← (sum_neg_two_pow_waring_chebT hn (2 * z - 1)).2]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show 1 + (2 * z - 1) = 2 * z by ring, mul_pow,
    show (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        ((2 : R) ^ k * z ^ k) =
      ((-2 : R) * 2) ^ k * ((n : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * z ^ k by rw [mul_pow]; ring]
  norm_num

/-- Waring evaluation helper for `y = -2 * (1 - x)`. -/
lemma waring_sum_one_sub {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) (h : y = -2 * (1 - x)) :
    ∑ k ∈ range (n + 1),
        ((n : ℝ) / ((n : ℝ) + (k : ℝ))) * ((n + k).choose (n - k) : ℝ) * y ^ k =
      (T ℝ n).eval x := by
  rw [← (sum_neg_two_pow_waring_chebT (R := ℝ) hn x).1]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [h, mul_pow]; ring

/-- Waring evaluation helper for `y = -2 * (1 + x)`. -/
lemma waring_sum_one_add {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) (h : y = -2 * (1 + x)) :
    ∑ k ∈ range (n + 1),
        ((n : ℝ) / ((n : ℝ) + (k : ℝ))) * ((n + k).choose (n - k) : ℝ) * y ^ k =
      (-1 : ℝ) ^ n * (T ℝ n).eval x := by
  rw [← (sum_neg_two_pow_waring_chebT (R := ℝ) hn x).2]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [h, mul_pow]; ring

/-- Combines conjugate Binet-weighted sums into Lucas and Fibonacci sums. -/
lemma waring_binet_lucas_fib {n : ℕ} (w : ℕ → ℝ) (u : ℝ) (p t : ℤ) {S_A S_B : ℝ}
    (hA : ∑ k ∈ range (n + 1), w k * (u * alpha ^ p) ^ k = S_A)
    (hB : ∑ k ∈ range (n + 1), w k * (u * beta ^ p) ^ k = S_B) :
    ∑ k ∈ range (n + 1), w k * u ^ k * (Int.lucas (p * (k : ℤ) + t) : ℝ) =
        alpha ^ t * S_A + beta ^ t * S_B ∧
      ∑ k ∈ range (n + 1), w k * u ^ k * (Int.fib (p * (k : ℤ) + t) : ℝ) =
        (alpha ^ t * S_A - beta ^ t * S_B) / √5 := by
  have hsumA : ∑ k ∈ range (n + 1), w k * u ^ k * alpha ^ (p * (k : ℤ) + t) = alpha ^ t * S_A := by
    rw [← hA, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← zpow_natCast (alpha ^ p) k, ← zpow_mul alpha p k,
      zpow_add₀ alpha_ne_zero (p * (k : ℤ)) t]; ring
  have hsumB : ∑ k ∈ range (n + 1), w k * u ^ k * beta ^ (p * (k : ℤ) + t) = beta ^ t * S_B := by
    rw [← hB, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← zpow_natCast (beta ^ p) k, ← zpow_mul beta p k,
      zpow_add₀ beta_ne_zero (p * (k : ℤ)) t]; ring
  refine ⟨?_, ?_⟩
  · rw [show ∑ k ∈ range (n + 1), w k * u ^ k * (Int.lucas (p * (k : ℤ) + t) : ℝ) =
        ∑ k ∈ range (n + 1), (w k * u ^ k * alpha ^ (p * (k : ℤ) + t) +
          w k * u ^ k * beta ^ (p * (k : ℤ) + t)) from
        sum_congr rfl fun k _ ↦ by rw [real_lucas_eq]; ring, sum_add_distrib, hsumA, hsumB]
  · rw [show ∑ k ∈ range (n + 1), w k * u ^ k * (Int.fib (p * (k : ℤ) + t) : ℝ) =
        (∑ k ∈ range (n + 1), w k * u ^ k * alpha ^ (p * (k : ℤ) + t) -
          ∑ k ∈ range (n + 1), w k * u ^ k * beta ^ (p * (k : ℤ) + t)) / √5 from by
        rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
        exact sum_congr rfl fun k _ ↦ by rw [real_fib_eq, div_eq_mul_inv]; ring, hsumA, hsumB]

private lemma fib_pos_of_pos {p : ℤ} (hp : 0 < p) : (0 : ℝ) < (Int.fib p : ℝ) := by
  rw [Int.fib_of_nonneg hp.le]; exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < p.toNat)

/-- Positivity of `Int.lucas p` for `0 ≤ p`. -/
lemma lucas_pos_of_nonneg {p : ℤ} (hp : 0 ≤ p) : (0 : ℝ) < (Int.lucas p : ℝ) := by
  rw [Int.lucas_of_nonneg hp]
  have h1 : 1 ≤ Nat.lucas p.toNat := Nat.one_le_lucas p.toNat
  exact_mod_cast (by omega : 0 < Nat.lucas p.toNat)

private lemma one_le_fib_of_pos {p : ℤ} (hp : 0 < p) : (1 : ℝ) ≤ (Int.fib p : ℝ) := by
  rw [Int.fib_of_nonneg hp.le]; exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < p.toNat)

/-- Lower bound `3 ≤ (Int.lucas p : ℝ)` for positive even `p`. -/
lemma three_le_lucas_of_pos_even {p : ℤ} (hp : 0 < p) (hpe : Even p) :
    (3 : ℝ) ≤ (Int.lucas p : ℝ) := by
  have hp2 : 2 ≤ p := by obtain ⟨m, rfl⟩ := hpe; omega
  rw [Int.lucas_of_nonneg (by omega)]
  have hmono : ∀ m : ℕ, 2 ≤ m → 3 ≤ Nat.lucas m := by
    intro m hm2
    induction m using Nat.twoStepInduction with
    | zero => omega
    | one => omega
    | more k ih0 ih1 =>
      rcases le_or_gt 2 k with hk | hk
      · rw [Nat.lucas_add_two]; have := ih0 hk; omega
      · interval_cases k
        · simp
        · rw [show (1 + 2 : ℕ) = 1 + 1 + 1 by rfl, Nat.lucas_add_two]; simp [Nat.lucas_one]
  exact_mod_cast hmono p.toNat (by omega)

private lemma alpha_zpow_sq_sub_one (s : ℤ) :
    (alpha ^ s) ^ 2 - 1 =
      (if Even s then √5 * (Int.fib s : ℝ) else (Int.lucas s : ℝ)) * alpha ^ s := by
  have hneg := alpha_zpow_neg s
  have h1 : (1 : ℝ) = alpha ^ s * alpha ^ (-s) := by
    rw [← zpow_add₀ alpha_ne_zero, add_neg_cancel, zpow_zero]
  conv_lhs => rw [h1, hneg]
  split_ifs with hs
  · rw [neg_one_zpow_even hs, one_mul, ← alpha_zpow_sub_beta_zpow s]
    ring
  · have hodd : Odd s := Int.not_even_iff_odd.mp hs
    rw [neg_one_zpow_odd hodd, real_lucas_eq s]
    ring

private lemma beta_zpow_sq_sub_one (s : ℤ) :
    (beta ^ s) ^ 2 - 1 =
      (if Even s then -√5 * (Int.fib s : ℝ) else (Int.lucas s : ℝ)) * beta ^ s := by
  have hneg := beta_zpow_neg s
  have h1 : (1 : ℝ) = beta ^ s * beta ^ (-s) := by
    rw [← zpow_add₀ beta_ne_zero, add_neg_cancel, zpow_zero]
  conv_lhs => rw [h1, hneg]
  split_ifs with hs
  · rw [neg_one_zpow_even hs, one_mul, mul_comm (beta ^ s) (alpha ^ s),
      show (beta ^ s) ^ 2 - alpha ^ s * beta ^ s = -(alpha ^ s - beta ^ s) * beta ^ s by ring,
      alpha_zpow_sub_beta_zpow s]
    ring
  · have hodd : Odd s := Int.not_even_iff_odd.mp hs
    rw [neg_one_zpow_odd hodd, real_lucas_eq s]
    ring

private lemma alpha_zpow_eval_term (s : ℤ) (n k : ℕ) (hk : k ≤ n / 2) :
    ((alpha ^ s) ^ 2 - 1) ^ k * (alpha ^ s) ^ (n - 2 * k) =
      (if Even s then √5 * (Int.fib s : ℝ) else (Int.lucas s : ℝ)) ^ k *
        alpha ^ (s * ((n : ℤ) - (k : ℤ))) := by
  rw [alpha_zpow_sq_sub_one, mul_pow, ← zpow_natCast (alpha ^ s) k,
    ← zpow_natCast (alpha ^ s) (n - 2 * k), ← zpow_mul alpha s (k : ℤ),
    ← zpow_mul alpha s ((n - 2 * k : ℕ) : ℤ), mul_assoc, ← zpow_add₀ alpha_ne_zero, ← mul_add]
  congr 3
  omega

private lemma beta_zpow_eval_term (s : ℤ) (n k : ℕ) (hk : k ≤ n / 2) :
    ((beta ^ s) ^ 2 - 1) ^ k * (beta ^ s) ^ (n - 2 * k) =
      (if Even s then -√5 * (Int.fib s : ℝ) else (Int.lucas s : ℝ)) ^ k *
        beta ^ (s * ((n : ℤ) - (k : ℤ))) := by
  rw [beta_zpow_sq_sub_one, mul_pow, ← zpow_natCast (beta ^ s) k,
    ← zpow_natCast (beta ^ s) (n - 2 * k), ← zpow_mul beta s (k : ℤ),
    ← zpow_mul beta s ((n - 2 * k : ℕ) : ℤ), mul_assoc, ← zpow_add₀ beta_ne_zero, ← mul_add]
  congr 3
  omega

/-! ### Shifted Chebyshev expansions of the first kind and initial evaluations -/

/-- Shifted Girard--Waring Chebyshev expansion for `(1 ∓ x)^k`: for `1 ≤ n` and `x : ℂ`,
`∑ k ∈ range (n + 1), (-2)^k * (n / (n + k)) * C(n + k, n - k) * (1 ∓ x)^k = (±1)^n * T_n(x)`. -/
theorem thm1_main_id1 {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-2 : ℂ) ^ k * ((n : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * (1 - x) ^ k = (T ℂ n).eval x ∧
    ∑ k ∈ range (n + 1),
        (-2 : ℂ) ^ k * ((n : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * (1 + x) ^ k = (-1 : ℂ) ^ n * (T ℂ n).eval x :=
  sum_neg_two_pow_waring_chebT hn x

/-- Nested shifted Girard--Waring Chebyshev expansion: for `1 ≤ n`, `m : ℕ`, and `x : ℂ`,
substituting `T_m(x)` into `1 ∓ T_m(x)` yields `(±1)^n * T_{n * m}(x)`. -/
theorem thm1_main_id2 {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-2 : ℂ) ^ k * ((n : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * (1 - (T ℂ m).eval x) ^ k =
        (T ℂ (n * m : ℕ)).eval x ∧
    ∑ k ∈ range (n + 1),
        (-2 : ℂ) ^ k * ((n : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * (1 + (T ℂ m).eval x) ^ k =
        (-1 : ℂ) ^ n * (T ℂ (n * m : ℕ)).eval x := by
  simpa [Int.cast_mul, Int.cast_natCast] using sum_neg_two_pow_waring_chebT_comp hn (m : ℤ) x

/-- Quadratic Chebyshev expansion in `(x^2 - 1)^k`: for `1 ≤ n` and `x : ℂ`,
`∑ k ∈ range (n + 1), 4^k * (n / (n + k)) * C(n + k, n - k) * (x^2 - 1)^k = T_{2n}(x)`. -/
theorem eq_main_id3 {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (4 : ℂ) ^ k * ((n : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * (x ^ 2 - 1) ^ k = (T ℂ (2 * n)).eval x :=
  (sum_four_pow_chebT hn x).1

/-- Quadratic Chebyshev expansion in `x^(2k)`: for `1 ≤ n` and `x : ℂ`,
`∑ k ∈ range (n + 1), (-4)^k * (n / (n + k)) * C(n + k, n - k) * x^(2k) = (-1)^n * T_{2n}(x)`. -/
theorem eq_main_id4 {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-4 : ℂ) ^ k * ((n : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * x ^ (2 * k) = (-1 : ℂ) ^ n * (T ℂ (2 * n)).eval x :=
  (sum_four_pow_chebT hn x).2

/-- Scalar evaluation at `x = 0`: for `1 ≤ n` over any characteristic-zero field `R`,
`∑ k ∈ range (n + 1), (-2)^k * (n / (n + k)) * C(n + k, n - k)` equals `0` for odd `n` and
`(-1)^(n/2)` for even `n`. -/
theorem example1_eval_zero {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) =
      if Even n then (-1 : R) ^ (n / 2) else 0 := by
  have h := (sum_neg_two_pow_waring_chebT (R := R) hn 0).1
  simp only [sub_zero, one_pow, mul_one] at h
  rw [h]
  rcases n.even_or_odd with hev | hodd
  · simp only [hev, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hev
    rw [show ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring, T_eval_two_mul_zero,
      show (m + m) / 2 = m by omega, Int.cast_negOnePow, neg_one_zpow_nat]
  · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hodd
    have hodd_z : Odd ((2 * m + 1 : ℕ) : ℤ) := ⟨m, by push_cast; ring⟩
    exact T_eval_zero_of_odd R hodd_z

/-- Scalar evaluation at `x = -1`: for `1 ≤ n` over any characteristic-zero field `R`,
`∑ k ∈ range (n + 1), (-4)^k * (n / (n + k)) * C(n + k, n - k) = (-1)^n`. -/
theorem example1_eval_neg_one {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (-4 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) = (-1 : R) ^ n := by
  have h := (sum_neg_two_pow_waring_chebT (R := R) hn 1).2
  have hsum : ∑ k ∈ range (n + 1), (-4 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) =
      ∑ k ∈ range (n + 1), (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * (1 + (1 : R)) ^ k := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show (1 + (1 : R)) = 2 by norm_num,
      show (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
          (2 : R) ^ k =
        ((-2 : R) * 2) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) by rw [mul_pow]; ring]
    norm_num
  rw [hsum, h, T_eval_one, mul_one]

/-- Lucas evaluation weighted by `(-2)^k`: for `1 ≤ n`,
`∑ k ∈ range (n + 1), (-2)^k * (n / (n + k)) * C(n + k, n - k) * L_k = T_n(α) + T_n(β)`. -/
theorem example2_lucas {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
          ((n + k).choose (n - k) : ℝ) * (Int.lucas k : ℝ) =
      (T ℝ n).eval alpha + (T ℝ n).eval beta := by
  have hA := waring_sum_one_sub hn beta (-2 * alpha) (by linarith [alpha_add_beta])
  have hB := waring_sum_one_sub hn alpha (-2 * beta) (by linarith [alpha_add_beta])
  have h := (waring_binet_lucas_fib (fun k ↦ ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
    ((n + k).choose (n - k) : ℝ)) (-2) 1 0
    (by simpa [zpow_one, mul_assoc] using hA)
    (by simpa [zpow_one, mul_assoc] using hB)).1
  have hnorm : ∀ k : ℕ, (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas k : ℝ) =
      ((n : ℝ) / ((n : ℝ) + (k : ℝ))) * ((n + k).choose (n - k) : ℝ) * (-2 : ℝ) ^ k *
        (Int.lucas (1 * (k : ℤ) + 0) : ℝ) := fun k ↦ by
    simp only [one_mul, add_zero]
    ring
  rw [sum_congr rfl fun k _ ↦ hnorm k, h]
  simp [add_comm]

/-- Fibonacci evaluation weighted by `(-2)^k`: for `1 ≤ n`,
`∑ k ∈ range (n + 1), (-2)^k * (n / (n + k)) * C(n + k, n - k) * F_k = -(T_n(α) - T_n(β)) / √5`. -/
theorem example2_fib {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
          ((n + k).choose (n - k) : ℝ) * (Int.fib k : ℝ) =
      -(((T ℝ n).eval alpha - (T ℝ n).eval beta) / √5) := by
  have hA := waring_sum_one_sub hn beta (-2 * alpha) (by linarith [alpha_add_beta])
  have hB := waring_sum_one_sub hn alpha (-2 * beta) (by linarith [alpha_add_beta])
  have h := (waring_binet_lucas_fib (fun k ↦ ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
    ((n + k).choose (n - k) : ℝ)) (-2) 1 0
    (by simpa [zpow_one, mul_assoc] using hA)
    (by simpa [zpow_one, mul_assoc] using hB)).2
  have hnorm : ∀ k : ℕ, (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib k : ℝ) =
      ((n : ℝ) / ((n : ℝ) + (k : ℝ))) * ((n + k).choose (n - k) : ℝ) * (-2 : ℝ) ^ k *
        (Int.fib (1 * (k : ℤ) + 0) : ℝ) := fun k ↦ by
    simp only [one_mul, add_zero]
    ring
  rw [sum_congr rfl fun k _ ↦ hnorm k, h]
  simp only [zpow_zero, one_mul]
  ring

/-! ### Theorem 2: Explicit integer formulas and integrality of `T_n(α^s) ± T_n(β^s)` and `U_n` -/

private lemma sum_choose_binet_odd {n : ℕ} (c : ℕ → ℝ) {s : ℤ} (hs : Odd s) :
    (∑ k ∈ range (n / 2 + 1), c k * ((alpha ^ s) ^ 2 - 1) ^ k * (alpha ^ s) ^ (n - 2 * k)) +
        (∑ k ∈ range (n / 2 + 1), c k * ((beta ^ s) ^ 2 - 1) ^ k * (beta ^ s) ^ (n - 2 * k)) =
      ∑ k ∈ range (n / 2 + 1),
        c k * (Int.lucas s : ℝ) ^ k * (Int.lucas (s * ((n : ℤ) - (k : ℤ))) : ℝ) ∧
    ((∑ k ∈ range (n / 2 + 1), c k * ((alpha ^ s) ^ 2 - 1) ^ k * (alpha ^ s) ^ (n - 2 * k)) -
        (∑ k ∈ range (n / 2 + 1),
          c k * ((beta ^ s) ^ 2 - 1) ^ k * (beta ^ s) ^ (n - 2 * k))) / √5 =
      ∑ k ∈ range (n / 2 + 1),
        c k * (Int.lucas s : ℝ) ^ k * (Int.fib (s * ((n : ℤ) - (k : ℤ))) : ℝ) := by
  have hnot : ¬ Even s := Int.not_even_iff_odd.mpr hs
  have hA : ∑ k ∈ range (n / 2 + 1), c k * ((alpha ^ s) ^ 2 - 1) ^ k * (alpha ^ s) ^ (n - 2 * k) =
      ∑ k ∈ range (n / 2 + 1), c k * (Int.lucas s : ℝ) ^ k * alpha ^ (s * ((n : ℤ) - (k : ℤ))) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_assoc, alpha_zpow_eval_term s n k hk_le]
    simp only [hnot, ↓reduceIte]
    ring
  have hB : ∑ k ∈ range (n / 2 + 1), c k * ((beta ^ s) ^ 2 - 1) ^ k * (beta ^ s) ^ (n - 2 * k) =
      ∑ k ∈ range (n / 2 + 1), c k * (Int.lucas s : ℝ) ^ k * beta ^ (s * ((n : ℤ) - (k : ℤ))) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_assoc, beta_zpow_eval_term s n k hk_le]
    simp only [hnot, ↓reduceIte]
    ring
  refine ⟨?_, ?_⟩
  · rw [hA, hB, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [real_lucas_eq (s * ((n : ℤ) - (k : ℤ)))]
    ring
  · rw [hA, hB, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [real_fib_eq (s * ((n : ℤ) - (k : ℤ))), div_eq_mul_inv]
    ring

private lemma sum_range_pair_split (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, n / 2 < k → f k = 0) :
    ∑ k ∈ range (n / 2 + 1), f k =
      ∑ k ∈ range (n / 4 + 1), (f (2 * k) + f (2 * k + 1)) := by
  have h2 : ∑ k ∈ range (n / 4 + 1), (f (2 * k) + f (2 * k + 1)) =
      ∑ j ∈ range (2 * (n / 4 + 1)), f j := by
    induction (n / 4 + 1) with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, sum_range_succ _ m, ih, sum_range_succ _ (2 * m + 1),
        sum_range_succ _ (2 * m)]
      ring
  rw [h2]
  have hlt : n / 2 + 1 ≤ 2 * (n / 4 + 1) := by omega
  refine sum_subset (range_mono hlt) fun j hj hjn ↦ ?_
  rw [mem_range, not_lt] at hjn
  exact hf j hjn

private lemma sum_choose_binet_even {n : ℕ} (c : ℕ → ℝ) (hc : ∀ k, n / 2 < k → c k = 0)
    {s : ℤ} (hs : Even s) :
    (∑ k ∈ range (n / 2 + 1), c k * ((alpha ^ s) ^ 2 - 1) ^ k * (alpha ^ s) ^ (n - 2 * k)) +
        (∑ k ∈ range (n / 2 + 1), c k * ((beta ^ s) ^ 2 - 1) ^ k * (beta ^ s) ^ (n - 2 * k)) =
      ∑ k ∈ range (n / 4 + 1), (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) *
        (c (2 * k) * (Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ))) : ℝ) +
          5 * c (2 * k + 1) * (Int.fib s : ℝ) *
            (Int.fib (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) : ℝ)) ∧
    ((∑ k ∈ range (n / 2 + 1), c k * ((alpha ^ s) ^ 2 - 1) ^ k * (alpha ^ s) ^ (n - 2 * k)) -
        (∑ k ∈ range (n / 2 + 1),
          c k * ((beta ^ s) ^ 2 - 1) ^ k * (beta ^ s) ^ (n - 2 * k))) / √5 =
      ∑ k ∈ range (n / 4 + 1), (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) *
        (c (2 * k) * (Int.fib (s * ((n : ℤ) - 2 * (k : ℤ))) : ℝ) +
          c (2 * k + 1) * (Int.fib s : ℝ) *
            (Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) : ℝ)) := by
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfA : ∀ k, n / 2 < k →
      c k * ((alpha ^ s) ^ 2 - 1) ^ k * (alpha ^ s) ^ (n - 2 * k) = 0 := fun k hk ↦ by
    simp [hc k hk]
  have hfB : ∀ k, n / 2 < k →
      c k * ((beta ^ s) ^ 2 - 1) ^ k * (beta ^ s) ^ (n - 2 * k) = 0 := fun k hk ↦ by
    simp [hc k hk]
  have hsplitA := sum_range_pair_split n _ hfA
  have hsplitB := sum_range_pair_split n _ hfB
  have termA_even (k : ℕ) (hk : 2 * k ≤ n / 2) :
      c (2 * k) * ((alpha ^ s) ^ 2 - 1) ^ (2 * k) * (alpha ^ s) ^ (n - 2 * (2 * k)) =
        (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) * c (2 * k) *
          alpha ^ (s * ((n : ℤ) - 2 * (k : ℤ))) := by
    rw [mul_assoc, alpha_zpow_eval_term s n (2 * k) hk]
    simp only [hs, ↓reduceIte, mul_pow, pow_mul, hs5, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have termB_even (k : ℕ) (hk : 2 * k ≤ n / 2) :
      c (2 * k) * ((beta ^ s) ^ 2 - 1) ^ (2 * k) * (beta ^ s) ^ (n - 2 * (2 * k)) =
        (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) * c (2 * k) *
          beta ^ (s * ((n : ℤ) - 2 * (k : ℤ))) := by
    rw [mul_assoc, beta_zpow_eval_term s n (2 * k) hk]
    simp only [hs, ↓reduceIte, mul_pow, pow_mul,
      show (-√5 : ℝ) ^ 2 = 5 by rw [neg_sq, hs5], Nat.cast_mul, Nat.cast_ofNat]
    ring
  have termA_odd (k : ℕ) (hk : 2 * k + 1 ≤ n / 2) :
      c (2 * k + 1) * ((alpha ^ s) ^ 2 - 1) ^ (2 * k + 1) *
          (alpha ^ s) ^ (n - 2 * (2 * k + 1)) =
        (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) * (√5 * c (2 * k + 1) * (Int.fib s : ℝ)) *
          alpha ^ (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) := by
    rw [mul_assoc, alpha_zpow_eval_term s n (2 * k + 1) hk]
    simp only [hs, ↓reduceIte]
    rw [mul_pow, pow_succ √5 (2 * k), pow_mul √5 2 k, hs5, pow_succ (Int.fib s : ℝ) (2 * k)]
    push_cast
    rw [show (n : ℤ) - (2 * (k : ℤ) + 1) = (n : ℤ) - 2 * (k : ℤ) - 1 by ring]
    ring
  have termB_odd (k : ℕ) (hk : 2 * k + 1 ≤ n / 2) :
      c (2 * k + 1) * ((beta ^ s) ^ 2 - 1) ^ (2 * k + 1) *
          (beta ^ s) ^ (n - 2 * (2 * k + 1)) =
        -(5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) * (√5 * c (2 * k + 1) * (Int.fib s : ℝ)) *
          beta ^ (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) := by
    rw [mul_assoc, beta_zpow_eval_term s n (2 * k + 1) hk]
    simp only [hs, ↓reduceIte]
    rw [mul_pow, pow_succ (-√5) (2 * k), pow_mul (-√5) 2 k,
      show (-√5 : ℝ) ^ 2 = 5 by rw [neg_sq, hs5], pow_succ (Int.fib s : ℝ) (2 * k)]
    push_cast
    rw [show (n : ℤ) - (2 * (k : ℤ) + 1) = (n : ℤ) - 2 * (k : ℤ) - 1 by ring]
    ring
  have hs5_ne : (√5 : ℝ) ≠ 0 := by positivity
  have hcomb (k : ℕ) :
      (c (2 * k) * ((alpha ^ s) ^ 2 - 1) ^ (2 * k) * (alpha ^ s) ^ (n - 2 * (2 * k)) +
        c (2 * k + 1) * ((alpha ^ s) ^ 2 - 1) ^ (2 * k + 1) *
          (alpha ^ s) ^ (n - 2 * (2 * k + 1))) +
      (c (2 * k) * ((beta ^ s) ^ 2 - 1) ^ (2 * k) * (beta ^ s) ^ (n - 2 * (2 * k)) +
        c (2 * k + 1) * ((beta ^ s) ^ 2 - 1) ^ (2 * k + 1) *
          (beta ^ s) ^ (n - 2 * (2 * k + 1))) =
        (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) *
          (c (2 * k) * (Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ))) : ℝ) +
            5 * c (2 * k + 1) * (Int.fib s : ℝ) *
              (Int.fib (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) : ℝ)) ∧
      ((c (2 * k) * ((alpha ^ s) ^ 2 - 1) ^ (2 * k) * (alpha ^ s) ^ (n - 2 * (2 * k)) +
        c (2 * k + 1) * ((alpha ^ s) ^ 2 - 1) ^ (2 * k + 1) *
          (alpha ^ s) ^ (n - 2 * (2 * k + 1))) -
      (c (2 * k) * ((beta ^ s) ^ 2 - 1) ^ (2 * k) * (beta ^ s) ^ (n - 2 * (2 * k)) +
        c (2 * k + 1) * ((beta ^ s) ^ 2 - 1) ^ (2 * k + 1) *
          (beta ^ s) ^ (n - 2 * (2 * k + 1)))) / √5 =
        (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) *
          (c (2 * k) * (Int.fib (s * ((n : ℤ) - 2 * (k : ℤ))) : ℝ) +
            c (2 * k + 1) * (Int.fib s : ℝ) *
              (Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) : ℝ)) := by
    by_cases h2k : 2 * k ≤ n / 2
    · rw [termA_even k h2k, termB_even k h2k]
      by_cases h2k1 : 2 * k + 1 ≤ n / 2
      · rw [termA_odd k h2k1, termB_odd k h2k1,
          real_lucas_eq (s * ((n : ℤ) - 2 * (k : ℤ))),
          real_fib_eq (s * ((n : ℤ) - 2 * (k : ℤ) - 1)),
          real_fib_eq (s * ((n : ℤ) - 2 * (k : ℤ))),
          real_lucas_eq (s * ((n : ℤ) - 2 * (k : ℤ) - 1))]
        constructor
        · field_simp [hs5_ne]
          ring_nf
          rw [hs5]
          ring
        · field_simp [hs5_ne]
          ring
      · have h01 := hc (2 * k + 1) (by omega)
        rw [h01]
        simp only [zero_mul, add_zero, mul_zero]
        rw [real_lucas_eq (s * ((n : ℤ) - 2 * (k : ℤ))),
          real_fib_eq (s * ((n : ℤ) - 2 * (k : ℤ)))]
        constructor <;> field_simp [hs5_ne]
    · have h00 := hc (2 * k) (by omega)
      have h01 := hc (2 * k + 1) (by omega)
      rw [h00, h01]
      simp
  rw [hsplitA, hsplitB]
  refine ⟨?_, ?_⟩
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ (hcomb k).1
  · rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun k _ ↦ by rw [← div_eq_mul_inv]; exact (hcomb k).2

/-- Sum evaluation for `T_n(α^s) + T_n(β^s)` when `s : ℤ` is odd and `n : ℕ`:
`T_n(α^s) + T_n(β^s) = ∑ k ∈ range (n / 2 + 1), C(n, 2k) * L_s^k * L_{s(n-k)}`. -/
theorem thm2_chebT_add_of_odd {s : ℤ} (hs : Odd s) (n : ℕ) :
    (T ℝ n).eval (alpha ^ s) + (T ℝ n).eval (beta ^ s) =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℝ) * (Int.lucas s : ℝ) ^ k *
          (Int.lucas (s * ((n : ℤ) - (k : ℤ))) : ℝ) := by
  rw [chebT_eq_sum_choose, chebT_eq_sum_choose]
  exact (sum_choose_binet_odd (fun k ↦ (n.choose (2 * k) : ℝ)) hs).1

/-- Difference evaluation for `(T_n(α^s) - T_n(β^s)) / √5` when `s : ℤ` is odd and `n : ℕ`:
`(T_n(α^s) - T_n(β^s)) / √5 = ∑ k ∈ range (n / 2 + 1), C(n, 2k) * L_s^k * F_{s(n-k)}`. -/
theorem thm2_chebT_sub_of_odd {s : ℤ} (hs : Odd s) (n : ℕ) :
    ((T ℝ n).eval (alpha ^ s) - (T ℝ n).eval (beta ^ s)) / √5 =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℝ) * (Int.lucas s : ℝ) ^ k *
          (Int.fib (s * ((n : ℤ) - (k : ℤ))) : ℝ) := by
  rw [chebT_eq_sum_choose, chebT_eq_sum_choose]
  exact (sum_choose_binet_odd (fun k ↦ (n.choose (2 * k) : ℝ)) hs).2

/-- Sum evaluation for `U_n(α^s) + U_n(β^s)` when `s : ℤ` is odd and `n : ℕ`:
`U_n(α^s) + U_n(β^s) = ∑ k ∈ range (n / 2 + 1), C(n + 1, 2k + 1) * L_s^k * L_{s(n-k)}`. -/
theorem thm2_chebU_add_of_odd {s : ℤ} (hs : Odd s) (n : ℕ) :
    (U ℝ n).eval (alpha ^ s) + (U ℝ n).eval (beta ^ s) =
      ∑ k ∈ range (n / 2 + 1),
        ((n + 1).choose (2 * k + 1) : ℝ) * (Int.lucas s : ℝ) ^ k *
          (Int.lucas (s * ((n : ℤ) - (k : ℤ))) : ℝ) := by
  rw [chebU_eq_sum_choose, chebU_eq_sum_choose]
  exact (sum_choose_binet_odd (fun k ↦ ((n + 1).choose (2 * k + 1) : ℝ)) hs).1

/-- Difference evaluation for `(U_n(α^s) - U_n(β^s)) / √5` when `s : ℤ` is odd and `n : ℕ`:
`(U_n(α^s) - U_n(β^s)) / √5 = ∑ k ∈ range (n / 2 + 1), C(n + 1, 2k + 1) * L_s^k * F_{s(n-k)}`. -/
theorem thm2_chebU_sub_of_odd {s : ℤ} (hs : Odd s) (n : ℕ) :
    ((U ℝ n).eval (alpha ^ s) - (U ℝ n).eval (beta ^ s)) / √5 =
      ∑ k ∈ range (n / 2 + 1),
        ((n + 1).choose (2 * k + 1) : ℝ) * (Int.lucas s : ℝ) ^ k *
          (Int.fib (s * ((n : ℤ) - (k : ℤ))) : ℝ) := by
  rw [chebU_eq_sum_choose, chebU_eq_sum_choose]
  exact (sum_choose_binet_odd (fun k ↦ ((n + 1).choose (2 * k + 1) : ℝ)) hs).2

/-- Closed-form integer sum for `T_n(α^s) + T_n(β^s)` when `s : ℤ` is even and `n : ℕ`. -/
theorem thm2_chebT_add_of_even {s : ℤ} (hs : Even s) (n : ℕ) :
    (T ℝ n).eval (alpha ^ s) + (T ℝ n).eval (beta ^ s) =
      ∑ k ∈ range (n / 4 + 1), (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) *
        ((n.choose (4 * k) : ℝ) * (Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ))) : ℝ) +
          5 * (n.choose (4 * k + 2) : ℝ) * (Int.fib s : ℝ) *
            (Int.fib (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) : ℝ)) := by
  rw [chebT_eq_sum_choose, chebT_eq_sum_choose]
  have hc : ∀ k, n / 2 < k → (n.choose (2 * k) : ℝ) = 0 := fun k hk ↦ by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  simpa [show ∀ k, 2 * (2 * k) = 4 * k by intro k; ring,
    show ∀ k, 2 * (2 * k + 1) = 4 * k + 2 by intro k; ring, mul_add, mul_assoc] using
    (sum_choose_binet_even (fun k ↦ (n.choose (2 * k) : ℝ)) hc hs).1

/-- Closed-form integer sum for `(T_n(α^s) - T_n(β^s)) / √5` when `s : ℤ` is even and `n : ℕ`. -/
theorem thm2_chebT_sub_of_even {s : ℤ} (hs : Even s) (n : ℕ) :
    ((T ℝ n).eval (alpha ^ s) - (T ℝ n).eval (beta ^ s)) / √5 =
      ∑ k ∈ range (n / 4 + 1), (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) *
        ((n.choose (4 * k) : ℝ) * (Int.fib (s * ((n : ℤ) - 2 * (k : ℤ))) : ℝ) +
          (n.choose (4 * k + 2) : ℝ) * (Int.fib s : ℝ) *
            (Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) : ℝ)) := by
  rw [chebT_eq_sum_choose, chebT_eq_sum_choose]
  have hc : ∀ k, n / 2 < k → (n.choose (2 * k) : ℝ) = 0 := fun k hk ↦ by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  simpa [show ∀ k, 2 * (2 * k) = 4 * k by intro k; ring,
    show ∀ k, 2 * (2 * k + 1) = 4 * k + 2 by intro k; ring, mul_add, mul_assoc] using
    (sum_choose_binet_even (fun k ↦ (n.choose (2 * k) : ℝ)) hc hs).2

/-- Closed-form integer sum for `U_n(α^s) + U_n(β^s)` when `s : ℤ` is even and `n : ℕ`. -/
theorem thm2_chebU_add_of_even {s : ℤ} (hs : Even s) (n : ℕ) :
    (U ℝ n).eval (alpha ^ s) + (U ℝ n).eval (beta ^ s) =
      ∑ k ∈ range (n / 4 + 1), (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) *
        (((n + 1).choose (4 * k + 1) : ℝ) * (Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ))) : ℝ) +
          5 * ((n + 1).choose (4 * k + 3) : ℝ) * (Int.fib s : ℝ) *
            (Int.fib (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) : ℝ)) := by
  rw [chebU_eq_sum_choose, chebU_eq_sum_choose]
  have hc : ∀ k, n / 2 < k → ((n + 1).choose (2 * k + 1) : ℝ) = 0 := fun k hk ↦ by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have h := (sum_choose_binet_even (fun k ↦ ((n + 1).choose (2 * k + 1) : ℝ)) hc hs).1
  rw [h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (2 * k) + 1 = 4 * k + 1 by omega, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]

/-- Closed-form integer sum for `(U_n(α^s) - U_n(β^s)) / √5` when `s : ℤ` is even and `n : ℕ`. -/
theorem thm2_chebU_sub_of_even {s : ℤ} (hs : Even s) (n : ℕ) :
    ((U ℝ n).eval (alpha ^ s) - (U ℝ n).eval (beta ^ s)) / √5 =
      ∑ k ∈ range (n / 4 + 1), (5 : ℝ) ^ k * (Int.fib s : ℝ) ^ (2 * k) *
        (((n + 1).choose (4 * k + 1) : ℝ) * (Int.fib (s * ((n : ℤ) - 2 * (k : ℤ))) : ℝ) +
          ((n + 1).choose (4 * k + 3) : ℝ) * (Int.fib s : ℝ) *
            (Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ) - 1)) : ℝ)) := by
  rw [chebU_eq_sum_choose, chebU_eq_sum_choose]
  have hc : ∀ k, n / 2 < k → ((n + 1).choose (2 * k + 1) : ℝ) = 0 := fun k hk ↦ by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have h := (sum_choose_binet_even (fun k ↦ ((n + 1).choose (2 * k + 1) : ℝ)) hc hs).2
  rw [h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (2 * k) + 1 = 4 * k + 1 by omega, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]

/-- Integrality of symmetric and antisymmetric Chebyshev golden-power combinations: for every
`s : ℤ` and `n : ℕ`, `T_n(α^s) ± T_n(β^s)` (divided by `√5` for `-`) and `U_n(α^s) ± U_n(β^s)`
(divided by `√5` for `-`) are integers. -/
theorem thm2_integrality (s : ℤ) (n : ℕ) :
    (∃ z : ℤ, (T ℝ n).eval (alpha ^ s) + (T ℝ n).eval (beta ^ s) = z) ∧
    (∃ z : ℤ, ((T ℝ n).eval (alpha ^ s) - (T ℝ n).eval (beta ^ s)) / √5 = z) ∧
    (∃ z : ℤ, (U ℝ n).eval (alpha ^ s) + (U ℝ n).eval (beta ^ s) = z) ∧
    (∃ z : ℤ, ((U ℝ n).eval (alpha ^ s) - (U ℝ n).eval (beta ^ s)) / √5 = z) := by
  have hcast_sum : ∀ {m : ℕ} (f : ℕ → ℤ), ∃ z : ℤ, ∑ k ∈ range m, (f k : ℝ) = (z : ℝ) :=
    fun {m} f ↦ ⟨∑ k ∈ range m, f k, by push_cast; rfl⟩
  rcases Int.even_or_odd s with hs | hs
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [thm2_chebT_add_of_even hs n]
      exact_mod_cast hcast_sum (fun k ↦ (5 : ℤ) ^ k * Int.fib s ^ (2 * k) *
        ((n.choose (4 * k) : ℤ) * Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ))) +
          5 * (n.choose (4 * k + 2) : ℤ) * Int.fib s * Int.fib (s * ((n : ℤ) - 2 * (k : ℤ) - 1))))
    · rw [thm2_chebT_sub_of_even hs n]
      exact_mod_cast hcast_sum (fun k ↦ (5 : ℤ) ^ k * Int.fib s ^ (2 * k) *
        ((n.choose (4 * k) : ℤ) * Int.fib (s * ((n : ℤ) - 2 * (k : ℤ))) +
          (n.choose (4 * k + 2) : ℤ) * Int.fib s * Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ) - 1))))
    · rw [thm2_chebU_add_of_even hs n]
      exact_mod_cast hcast_sum (fun k ↦ (5 : ℤ) ^ k * Int.fib s ^ (2 * k) *
        (((n + 1).choose (4 * k + 1) : ℤ) * Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ))) +
          5 * ((n + 1).choose (4 * k + 3) : ℤ) * Int.fib s *
            Int.fib (s * ((n : ℤ) - 2 * (k : ℤ) - 1))))
    · rw [thm2_chebU_sub_of_even hs n]
      exact_mod_cast hcast_sum (fun k ↦ (5 : ℤ) ^ k * Int.fib s ^ (2 * k) *
        (((n + 1).choose (4 * k + 1) : ℤ) * Int.fib (s * ((n : ℤ) - 2 * (k : ℤ))) +
          ((n + 1).choose (4 * k + 3) : ℤ) * Int.fib s *
            Int.lucas (s * ((n : ℤ) - 2 * (k : ℤ) - 1))))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [thm2_chebT_add_of_odd hs n]
      exact_mod_cast hcast_sum (fun k ↦
        (n.choose (2 * k) : ℤ) * Int.lucas s ^ k * Int.lucas (s * ((n : ℤ) - (k : ℤ))))
    · rw [thm2_chebT_sub_of_odd hs n]
      exact_mod_cast hcast_sum (fun k ↦
        (n.choose (2 * k) : ℤ) * Int.lucas s ^ k * Int.fib (s * ((n : ℤ) - (k : ℤ))))
    · rw [thm2_chebU_add_of_odd hs n]
      exact_mod_cast hcast_sum (fun k ↦
        ((n + 1).choose (2 * k + 1) : ℤ) * Int.lucas s ^ k * Int.lucas (s * ((n : ℤ) - (k : ℤ))))
    · rw [thm2_chebU_sub_of_odd hs n]
      exact_mod_cast hcast_sum (fun k ↦
        ((n + 1).choose (2 * k + 1) : ℤ) * Int.lucas s ^ k * Int.fib (s * ((n : ℤ) - (k : ℤ))))

/-- Integrality of `T_n(α) + T_n(β)` and `(T_n(α) - T_n(β)) / √5` (case `s = 1`). -/
theorem example2_integrality (n : ℕ) :
    (∃ z : ℤ, (T ℝ n).eval alpha + (T ℝ n).eval beta = z) ∧
    (∃ z : ℤ, ((T ℝ n).eval alpha - (T ℝ n).eval beta) / √5 = z) := by
  have h := thm2_integrality 1 n
  simp only [zpow_one] at h
  exact ⟨h.1, h.2.1⟩

/-- Binet norm identity `(L_p)^2 - 5 (F_p)^2 = 4` for even `p : ℤ`. -/
lemma lucas_sq_sub_five_fib_sq_even {p : ℤ} (hp : Even p) :
    (Int.lucas p : ℝ) ^ 2 - 5 * (Int.fib p : ℝ) ^ 2 = 4 := by
  have h := congrArg (Int.cast (R := ℝ)) (Int.lucas_sq_sub_five_mul_fib_sq p)
  push_cast at h
  have h1 : (-1 : ℝ) ^ p.natAbs = 1 := by
    obtain ⟨r, rfl | rfl⟩ := p.eq_nat_or_neg <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
    · exact ((by simpa using hp : Even r).neg_one_pow : (-1 : ℝ) ^ r = 1)
    · exact ((by simpa using hp : Even r).neg_one_pow : (-1 : ℝ) ^ r = 1)
  linarith

/-- Binet norm identity `(L_p)^2 - 5 (F_p)^2 = -4` for odd `p : ℤ`. -/
lemma lucas_sq_sub_five_fib_sq_odd {p : ℤ} (hp : Odd p) :
    (Int.lucas p : ℝ) ^ 2 - 5 * (Int.fib p : ℝ) ^ 2 = -4 := by
  have h := congrArg (Int.cast (R := ℝ)) (Int.lucas_sq_sub_five_mul_fib_sq p)
  push_cast at h
  have h1 : (-1 : ℝ) ^ p.natAbs = -1 := by
    obtain ⟨r, rfl | rfl⟩ := p.eq_nat_or_neg <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
    · exact ((by simpa using hp : Odd r).neg_one_pow : (-1 : ℝ) ^ r = -1)
    · exact ((by simpa using hp : Odd r).neg_one_pow : (-1 : ℝ) ^ r = -1)
  linarith

/-! ### Additional Chebyshev-weighted evaluations at golden-ratio powers -/

private lemma example3_binet_pair {n : ℕ} (u : ℝ) (p : ℤ) {S_A S_B : ℝ}
    (hA : ∑ k ∈ range (n + 1),
        ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) * (u * alpha ^ p) ^ k = S_A)
    (hB : ∑ k ∈ range (n + 1),
        ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) * (u * beta ^ p) ^ k = S_B) :
    (∑ k ∈ range (n + 1), u ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (p * (k : ℤ)) : ℝ) = S_A + S_B) ∧
    (∑ k ∈ range (n + 1), u ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (p * (k : ℤ)) : ℝ) = (S_A - S_B) / √5) := by
  have h := waring_binet_lucas_fib (fun k ↦ ((n : ℝ) / ((n : ℝ) + k)) *
    ((n + k).choose (n - k) : ℝ)) u p 0 hA hB
  simp only [add_zero, zpow_zero, one_mul] at h
  refine ⟨?_, ?_⟩ <;> [rw [← h.1]; rw [← h.2]] <;>
    exact sum_congr rfl fun k _ ↦ by ring

/-- Lucas and Fibonacci sums for `L_{2k}` and `F_{2k}` weighted by `(-2)^k`. -/
theorem example3_two {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (2 * k) : ℝ) =
      (-1 : ℝ) ^ n * ((T ℝ n).eval alpha + (T ℝ n).eval beta)) ∧
    (√5 * ∑ k ∈ range (n + 1), (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (2 * k) : ℝ) =
      (-1 : ℝ) ^ n * ((T ℝ n).eval alpha - (T ℝ n).eval beta)) := by
  have hA := waring_sum_one_add hn alpha (-2 * alpha ^ (2 : ℤ)) (by
    rw [zpow_two, ← sq, alpha_sq]; ring)
  have hB := waring_sum_one_add hn beta (-2 * beta ^ (2 : ℤ)) (by
    rw [zpow_two, ← sq, beta_sq]; ring)
  have h := example3_binet_pair (-2) 2 hA hB
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  refine ⟨by rw [h.1]; ring, ?_⟩
  rw [h.2]; field_simp [hs5]

/-- Lucas and Fibonacci sums for `L_{3k}` and `F_{3k}` weighted by `(-2)^k`. -/
theorem example3_three {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (3 * k) : ℝ) =
      (-1 : ℝ) ^ n * ((T ℝ n).eval (2 * alpha) + (T ℝ n).eval (2 * beta))) ∧
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (3 * k) : ℝ) =
      ((-1 : ℝ) ^ n / √5) * ((T ℝ n).eval (2 * alpha) - (T ℝ n).eval (2 * beta))) := by
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : (√5 : ℝ) ^ 3 = 5 * √5 := by rw [pow_succ, hs5]
  have hA := waring_sum_one_add hn (2 * alpha) (-2 * alpha ^ (3 : ℤ)) (by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, alpha_def]; ring_nf
    rw [hs5_3, hs5]; ring)
  have hB := waring_sum_one_add hn (2 * beta) (-2 * beta ^ (3 : ℤ)) (by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, beta_def]; ring_nf
    rw [hs5_3, hs5]; ring)
  have h := example3_binet_pair (-2) 3 hA hB
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

/-- Unit-weight sums for `L_k` and `F_k`, evaluating to `T_n(√5 α / 2) ± T_n(-√5 β / 2)`. -/
theorem example3_unit {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        (Int.lucas k : ℝ) =
      (T ℝ n).eval (√5 * alpha / 2) + (T ℝ n).eval (-√5 * beta / 2)) ∧
    (∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        (Int.fib k : ℝ) =
      ((T ℝ n).eval (√5 * alpha / 2) - (T ℝ n).eval (-√5 * beta / 2)) / √5) := by
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hA := waring_sum_one_sub hn (√5 * alpha / 2) (1 * alpha ^ (1 : ℤ)) (by
    rw [zpow_one, alpha_def]; ring_nf; rw [hs5]; ring)
  have hB := waring_sum_one_sub hn (-√5 * beta / 2) (1 * beta ^ (1 : ℤ)) (by
    rw [zpow_one, beta_def]; ring_nf; rw [hs5]; ring)
  simpa using example3_binet_pair 1 1 hA hB

/-- Sums for `L_k` and `F_k` weighted by `4^k`, evaluating to `T_n(α^3) ± T_n(β^3)`. -/
theorem example3_four {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), (4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas k : ℝ) =
      (T ℝ n).eval (alpha ^ 3) + (T ℝ n).eval (beta ^ 3)) ∧
    (∑ k ∈ range (n + 1), (4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib k : ℝ) =
      ((T ℝ n).eval (alpha ^ 3) - (T ℝ n).eval (beta ^ 3)) / √5) := by
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : (√5 : ℝ) ^ 3 = 5 * √5 := by rw [pow_succ, hs5]
  have hA := waring_sum_one_sub hn (alpha ^ 3) (4 * alpha ^ (1 : ℤ)) (by
    rw [zpow_one, alpha_def]; ring_nf; rw [hs5_3, hs5]; ring)
  have hB := waring_sum_one_sub hn (beta ^ 3) (4 * beta ^ (1 : ℤ)) (by
    rw [zpow_one, beta_def]; ring_nf; rw [hs5_3, hs5]; ring)
  simpa using example3_binet_pair 4 1 hA hB

/-! ### Chebyshev evaluations at Fibonacci/Lucas points and quadratic binomial sums -/

/-- Evaluation of `T_n` at `L_p / 2` for even `p : ℤ`: `T_n(L_p / 2) = L_{p * n} / 2`. -/
theorem lem1_chebT_lucas_half {p : ℤ} (hp : Even p) (n : ℕ) :
    (T ℝ n).eval ((Int.lucas p : ℝ) / 2) = (Int.lucas (p * n) : ℝ) / 2 := by
  have hs : (√5 * (Int.fib p : ℝ) / 2) ^ 2 = ((Int.lucas p : ℝ) / 2) ^ 2 - 1 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [lucas_sq_sub_five_fib_sq_even hp]
  have h := two_mul_chebT_eval_of_sq hs n
  have ha : (Int.lucas p : ℝ) / 2 + √5 * (Int.fib p : ℝ) / 2 = alpha ^ p := by
    linarith [alpha_zpow_eq_half_lucas_add_fib p]
  have hb : (Int.lucas p : ℝ) / 2 - √5 * (Int.fib p : ℝ) / 2 = beta ^ p := by
    linarith [beta_zpow_eq_half_lucas_sub_fib p]
  rw [ha, hb, ← zpow_natCast (alpha ^ p) n, ← zpow_natCast (beta ^ p) n, ← zpow_mul, ← zpow_mul,
    ← real_lucas_eq (p * (n : ℤ))] at h
  linarith

/-- Evaluation of `T_n` at `√5 * F_p / 2` for odd `p : ℤ`, yielding `L_{p*n}/2` for even `n`
and `√5 F_{p*n}/2` for odd `n`. -/
theorem lem1_chebT_sqrt5_fib_half {p : ℤ} (hp : Odd p) (n : ℕ) :
    (T ℝ n).eval (√5 * (Int.fib p : ℝ) / 2) =
      if Even n then (Int.lucas (p * n) : ℝ) / 2 else √5 * (Int.fib (p * n) : ℝ) / 2 := by
  have hs : ((Int.lucas p : ℝ) / 2) ^ 2 = (√5 * (Int.fib p : ℝ) / 2) ^ 2 - 1 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [lucas_sq_sub_five_fib_sq_odd hp]
  have h := two_mul_chebT_eval_of_sq hs n
  have ha : √5 * (Int.fib p : ℝ) / 2 + (Int.lucas p : ℝ) / 2 = alpha ^ p := by
    linarith [alpha_zpow_eq_half_lucas_add_fib p]
  have hb : √5 * (Int.fib p : ℝ) / 2 - (Int.lucas p : ℝ) / 2 = -(beta ^ p) := by
    linarith [beta_zpow_eq_half_lucas_sub_fib p]
  rw [ha, hb, neg_pow, ← zpow_natCast (alpha ^ p) n, ← zpow_natCast (beta ^ p) n,
    ← zpow_mul, ← zpow_mul] at h
  rcases n.even_or_odd with hev | hodd
  · simp only [hev, ↓reduceIte, hev.neg_one_pow, one_mul] at h ⊢
    rw [← real_lucas_eq (p * (n : ℤ))] at h; linarith
  · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte, hodd.neg_one_pow] at h ⊢
    rw [show alpha ^ (p * (n : ℤ)) + -1 * beta ^ (p * (n : ℤ)) =
      alpha ^ (p * (n : ℤ)) - beta ^ (p * (n : ℤ)) by ring, alpha_zpow_sub_beta_zpow] at h
    linarith

/-- Chebyshev evaluations at `3 / 2`, `√5 / 2`, and `√5` in terms of `L_{2n}`, `L_n/F_n`, and
`L_{3n}/F_{3n}`. -/
theorem lem1_specializations (n : ℕ) :
    ((T ℝ n).eval (3 / 2) = (Int.lucas (2 * n) : ℝ) / 2) ∧
    ((T ℝ n).eval (√5 / 2) =
      if Even n then (Int.lucas n : ℝ) / 2 else √5 * (Int.fib n : ℝ) / 2) ∧
    ((T ℝ n).eval √5 =
      if Even n then (Int.lucas (3 * n) : ℝ) / 2 else √5 * (Int.fib (3 * n) : ℝ) / 2) :=
  ⟨by simpa using lem1_chebT_lucas_half (by decide : Even (2 : ℤ)) n,
   by simpa using lem1_chebT_sqrt5_fib_half (by decide : Odd (1 : ℤ)) n,
   by have hf3 : (Int.fib 3 : ℝ) = 2 := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, Int.fib_natCast]
        norm_num [Nat.fib_add_two]
      simpa [hf3] using lem1_chebT_sqrt5_fib_half (by decide : Odd (3 : ℤ)) n⟩

/-- Quadratic binomial sums weighted by `L_p^{2k}` and `5^k F_p^{2k}`, both evaluating to
`L_{2pn} / 2`. -/
theorem thm3_lucas_and_fib {n : ℕ} (hn : 1 ≤ n) (p : ℤ) :
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((p - 1) * ((n : ℤ) - k)) * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.lucas p : ℝ) ^ (2 * k) =
      (Int.lucas (2 * p * n) : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ (p * ((n : ℤ) - k)) * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (5 : ℝ) ^ k * (Int.fib p : ℝ) ^ (2 * k) =
      (Int.lucas (2 * p * n) : ℝ) / 2) := by
  have hT := sum_neg_two_pow_waring_chebT (R := ℝ) hn ((Int.lucas (2 * p) : ℝ) / 2)
  have hL : (T ℝ n).eval ((Int.lucas (2 * p) : ℝ) / 2) = (Int.lucas (2 * p * n) : ℝ) / 2 :=
    lem1_chebT_lucas_half ⟨p, by ring⟩ n
  have hsub := congrArg (Int.cast (R := ℝ)) (int_lucas_two_mul_sub_two p)
  have hadd := congrArg (Int.cast (R := ℝ)) (int_lucas_two_mul_add_two p)
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  rw [hL] at hT
  rcases Int.even_or_odd p with hpe | hpo
  · simp only [hpe, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_pow] at hsub hadd
    refine ⟨?_, ?_⟩
    · have hm := congrArg ((-1 : ℝ) ^ n * ·) hT.2
      rw [← mul_assoc, h1n, one_mul, mul_sum] at hm
      rw [← hm]; refine sum_congr rfl fun k _ ↦ ?_
      rw [zpow_mul, neg_one_zpow_odd (hpe.sub_odd odd_one), neg_one_zpow_sub]
      have hsq : -2 * (1 + (Int.lucas (2 * p) : ℝ) / 2) = -(Int.lucas p : ℝ) ^ 2 := by linarith
      rw [show (-1 : ℝ) ^ n * ((-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (1 + (Int.lucas (2 * p) : ℝ) / 2) ^ k) =
        (-1 : ℝ) ^ n * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (-2 * (1 + (Int.lucas (2 * p) : ℝ) / 2)) ^ k by rw [mul_pow]; ring, hsq,
        neg_pow ((Int.lucas p : ℝ) ^ 2) k, pow_mul]; ring
    · rw [← hT.1]; refine sum_congr rfl fun k _ ↦ ?_
      rw [zpow_mul, neg_one_zpow_even hpe, one_zpow, one_mul]
      have hsq : -2 * (1 - (Int.lucas (2 * p) : ℝ) / 2) = 5 * (Int.fib p : ℝ) ^ 2 := by linarith
      rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (1 - (Int.lucas (2 * p) : ℝ) / 2) ^ k =
        ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (-2 * (1 - (Int.lucas (2 * p) : ℝ) / 2)) ^ k by rw [mul_pow]; ring, hsq, mul_pow,
        pow_mul]; ring
  · have hnot : ¬ Even p := Int.not_even_iff_odd.mpr hpo
    simp only [hnot, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_pow] at hsub hadd
    refine ⟨?_, ?_⟩
    · rw [← hT.1]; refine sum_congr rfl fun k _ ↦ ?_
      rw [zpow_mul, neg_one_zpow_even (hpo.sub_odd odd_one), one_zpow, one_mul]
      have hsq : -2 * (1 - (Int.lucas (2 * p) : ℝ) / 2) = (Int.lucas p : ℝ) ^ 2 := by linarith
      rw [show (-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (1 - (Int.lucas (2 * p) : ℝ) / 2) ^ k =
        ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (-2 * (1 - (Int.lucas (2 * p) : ℝ) / 2)) ^ k by rw [mul_pow]; ring, hsq, pow_mul]
    · have hm := congrArg ((-1 : ℝ) ^ n * ·) hT.2
      rw [← mul_assoc, h1n, one_mul, mul_sum] at hm
      rw [← hm]; refine sum_congr rfl fun k _ ↦ ?_
      rw [zpow_mul, neg_one_zpow_odd hpo, neg_one_zpow_sub]
      have hsq : -2 * (1 + (Int.lucas (2 * p) : ℝ) / 2) = -(5 * (Int.fib p : ℝ) ^ 2) := by linarith
      rw [show (-1 : ℝ) ^ n * ((-2 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (1 + (Int.lucas (2 * p) : ℝ) / 2) ^ k) =
        (-1 : ℝ) ^ n * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (-2 * (1 + (Int.lucas (2 * p) : ℝ) / 2)) ^ k by rw [mul_pow]; ring, hsq,
        neg_pow (5 * (Int.fib p : ℝ) ^ 2) k, mul_pow, pow_mul]; ring

private lemma thm4_aux {n : ℕ} (hn : 1 ≤ n) (m : ℤ) (x : ℝ) :
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (2 + 2 * (T ℝ m).eval x) ^ k = (T ℝ ((n : ℤ) * m)).eval x) ∧
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (2 - 2 * (T ℝ m).eval x) ^ k = (-1 : ℝ) ^ n * (T ℝ ((n : ℤ) * m)).eval x) := by
  have h := sum_neg_two_pow_waring_chebT_comp (R := ℝ) hn m x
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  refine ⟨?_, ?_⟩
  · have hm := congrArg ((-1 : ℝ) ^ n * ·) h.2
    rw [← mul_assoc, h1n, one_mul, mul_sum] at hm
    rw [← hm]; refine sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub, show 2 + 2 * (T ℝ m).eval x = 2 * (1 + (T ℝ m).eval x) by ring,
      mul_pow, show (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; ring]; ring
  · rw [← h.1, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub, show 2 - 2 * (T ℝ m).eval x = 2 * (1 - (T ℝ m).eval x) by ring,
      mul_pow, show (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; ring]; ring

private lemma chebT_sqrt5_fib_half_z {p : ℤ} (hp : Odd p) (m : ℤ) :
    (T ℝ m).eval (√5 * (Int.fib p : ℝ) / 2) =
      if Even m then (Int.lucas (p * m) : ℝ) / 2 else √5 * (Int.fib (p * m) : ℝ) / 2 := by
  obtain ⟨r, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using lem1_chebT_sqrt5_fib_half hp r
  · have h1 := lem1_chebT_sqrt5_fib_half hp r
    rw [T_neg, h1]
    rcases Int.even_or_odd (r : ℤ) with hev | hodd
    · have hr : Even r := by simpa using hev
      have hnev : Even (-(r : ℤ)) := hev.neg
      simp only [hr, hnev, ↓reduceIte]
      rw [show p * -(r : ℤ) = -(p * r) by ring, Int.lucas_neg_of_even (Even.mul_left hev p)]
    · have hr : ¬ Even r := Nat.not_even_iff_odd.mpr (by simpa using hodd)
      have hn : ¬ Even (-(r : ℤ)) := Int.not_even_iff_odd.mpr hodd.neg
      have hno : ¬ Even (p * (r : ℤ)) := Int.not_even_iff_odd.mpr (hp.mul hodd)
      simp only [hr, hn, ↓reduceIte]
      rw [show p * -(r : ℤ) = -(p * r) by ring, Int.fib_neg]
      simp [hno]

private lemma chebT_lucas_half_z {p : ℤ} (hp : Even p) (m : ℤ) :
    (T ℝ m).eval ((Int.lucas p : ℝ) / 2) = (Int.lucas (p * m) : ℝ) / 2 := by
  obtain ⟨r, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact lem1_chebT_lucas_half hp r
  · rw [T_neg, lem1_chebT_lucas_half hp r, show p * -(r : ℤ) = -(p * r) by ring,
      Int.lucas_neg_of_even (hp.mul_right r)]

/-- Nested Chebyshev evaluation in the odd-`n`, odd-`p`, odd-`m` case, yielding
`±(√5 / 2) * F_{p * m * n}`. -/
theorem thm4_odd_odd_odd {n : ℕ} (hn : 1 ≤ n) (hn_odd : Odd n) {p m : ℤ}
    (hp : Odd p) (hm : Odd m) :
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (2 + √5 * (Int.fib (p * m) : ℝ)) ^ k = √5 / 2 * (Int.fib (p * m * n) : ℝ)) ∧
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (2 - √5 * (Int.fib (p * m) : ℝ)) ^ k = -(√5 / 2) * (Int.fib (p * m * n) : ℝ)) := by
  have h := thm4_aux hn m (√5 * (Int.fib p : ℝ) / 2)
  have hm_n : ¬ Even m := Int.not_even_iff_odd.mpr hm
  have hno_z : Odd (n : ℤ) := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r, by push_cast; ring⟩
  have hnm_n : ¬ Even ((n : ℤ) * m) := Int.not_even_iff_odd.mpr (hno_z.mul hm)
  rw [chebT_sqrt5_fib_half_z hp m, chebT_sqrt5_fib_half_z hp ((n : ℤ) * m)] at h
  simp only [hm_n, hnm_n, ↓reduceIte] at h
  rw [show 2 * (√5 * (Int.fib (p * m) : ℝ) / 2) = √5 * (Int.fib (p * m) : ℝ) by ring,
    hn_odd.neg_one_pow, show p * ((n : ℤ) * m) = p * m * n by ring] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

/-- Nested Chebyshev evaluation in the odd-`p`, even-`m` case, yielding
`L_{p * m * n} / 2` and `(-1)^n / 2 * L_{p * m * n}`. -/
theorem thm4_odd_even {n : ℕ} (hn : 1 ≤ n) {p m : ℤ} (hp : Odd p) (hm : Even m) :
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (2 + (Int.lucas (p * m) : ℝ)) ^ k = (Int.lucas (p * m * n) : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (2 - (Int.lucas (p * m) : ℝ)) ^ k =
      (-1 : ℝ) ^ n / 2 * (Int.lucas (p * m * n) : ℝ)) := by
  have h := thm4_aux hn m (√5 * (Int.fib p : ℝ) / 2)
  rw [chebT_sqrt5_fib_half_z hp m, chebT_sqrt5_fib_half_z hp ((n : ℤ) * m)] at h
  simp only [hm, hm.mul_left (n : ℤ), ↓reduceIte] at h
  rw [show 2 * ((Int.lucas (p * m) : ℝ) / 2) = (Int.lucas (p * m) : ℝ) by ring,
    show p * ((n : ℤ) * m) = p * m * n by ring] at h
  exact ⟨h.1, by rw [h.2]; ring⟩

/-- Nested Chebyshev evaluation in the even-`p` case, yielding
`L_{p * m * n} / 2` and `(-1)^n / 2 * L_{p * m * n}`. -/
theorem thm4_even {n : ℕ} (hn : 1 ≤ n) {p : ℤ} (hp : Even p) (m : ℤ) :
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (2 + (Int.lucas (p * m) : ℝ)) ^ k = (Int.lucas (p * m * n) : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (2 - (Int.lucas (p * m) : ℝ)) ^ k =
      (-1 : ℝ) ^ n / 2 * (Int.lucas (p * m * n) : ℝ)) := by
  have h := thm4_aux hn m ((Int.lucas p : ℝ) / 2)
  rw [chebT_lucas_half_z hp m, chebT_lucas_half_z hp ((n : ℤ) * m)] at h
  rw [show 2 * ((Int.lucas (p * m) : ℝ) / 2) = (Int.lucas (p * m) : ℝ) by ring,
    show p * ((n : ℤ) * m) = p * m * n by ring] at h
  exact ⟨h.1, by rw [h.2]; ring⟩

/-- Golden-ratio power chains (`α^{±3k}` and `4^k α^{±k}`) for odd `n : ℕ`, evaluating to
`√5 F_n / 2` and `√5 F_{3n} / 2`. -/
theorem example4_alpha_chains {n : ℕ} (hn_odd : Odd n) :
    (∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        alpha ^ (-3 * (k : ℤ)) = √5 * (Int.fib n : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (k + 1) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * alpha ^ (3 * k) = √5 * (Int.fib n : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        (4 : ℝ) ^ k * alpha ^ (-(k : ℤ)) = √5 * (Int.fib (3 * n) : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (k + 1) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (4 : ℝ) ^ k * alpha ^ k =
      √5 * (Int.fib (3 * n) : ℝ) / 2) := by
  have hn : 1 ≤ n := by obtain ⟨m, rfl⟩ := hn_odd; omega
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : (√5 : ℝ) ^ 3 = 5 * √5 := by rw [pow_succ, hs5]
  have h1 := thm4_odd_odd_odd hn hn_odd (by decide : Odd (1 : ℤ)) (by decide : Odd (1 : ℤ))
  have h3 := thm4_odd_odd_odd hn hn_odd (by decide : Odd (3 : ℤ)) (by decide : Odd (1 : ℤ))
  have ha3 : 2 + √5 = alpha ^ (3 : ℕ) := by
    rw [alpha_def]; ring_nf; rw [hs5_3, hs5]; ring
  have hma3 : 2 - √5 = -alpha ^ (-3 : ℤ) := by
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, alpha_zpow_neg, neg_one_zpow_odd (by decide),
      zpow_natCast, show -(-1 * beta ^ 3) = beta ^ 3 by ring, pow_three, beta_def]
    ring_nf; rw [hs5_3, hs5]; ring
  have h4a : 2 + √5 * 2 = 4 * alpha := by rw [alpha_def]; ring
  have hm4a : 2 - √5 * 2 = -(4 * alpha ^ (-1 : ℤ)) := by
    rw [zpow_neg_one, alpha_inv, beta_def]; ring
  have hf3 : Int.fib 3 = 2 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, Int.fib_natCast]; decide
  simp only [one_mul, Int.fib_one, Int.cast_one, mul_one] at h1
  simp only [mul_one, hf3, Int.cast_ofNat] at h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg Neg.neg h1.2
    rw [← sum_neg_distrib] at h
    rw [show √5 * (Int.fib n : ℝ) / 2 = -(-(√5 / 2) * (Int.fib n : ℝ)) by ring, ← h]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hma3, neg_pow (alpha ^ (-3 : ℤ)) k, ← zpow_natCast (alpha ^ (-3 : ℤ)) k, ← zpow_mul,
      neg_one_zpow_sub, hn_odd.neg_one_pow]; ring_nf
    rw [show (-1 : ℝ) ^ (k * 2) = 1 by rw [mul_comm, pow_mul, neg_one_sq, one_pow], mul_one]
  · rw [show √5 * (Int.fib n : ℝ) / 2 = √5 / 2 * (Int.fib n : ℝ) by ring, ← h1.1]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [ha3, ← pow_mul, neg_one_zpow_sub, hn_odd.neg_one_pow, pow_succ]; ring
  · have h := congrArg Neg.neg h3.2
    rw [← sum_neg_distrib] at h
    rw [show √5 * (Int.fib (3 * n) : ℝ) / 2 = -(-(√5 / 2) * (Int.fib (3 * n) : ℝ)) by ring, ← h]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hm4a, neg_pow (4 * alpha ^ (-1 : ℤ)) k, mul_pow, ← zpow_natCast (alpha ^ (-1 : ℤ)) k,
      ← zpow_mul, neg_one_zpow_sub, hn_odd.neg_one_pow]; ring_nf
    rw [show (-1 : ℝ) ^ (k * 2) = 1 by rw [mul_comm, pow_mul, neg_one_sq, one_pow], mul_one]
  · rw [show √5 * (Int.fib (3 * n) : ℝ) / 2 = √5 / 2 * (Int.fib (3 * n) : ℝ) by ring, ← h3.1]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [h4a, mul_pow, neg_one_zpow_sub, hn_odd.neg_one_pow, pow_succ]; ring

/-- Rational Lucas evaluations of Girard--Waring weights (`1`, `(-1)^(n-k) 5^k`, `5^k`, and
`(-1)^(n-k) 9^k`) giving `L_{2n}/2` and `L_{4n}/2`. -/
theorem example4_lucas_sums {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) =
      (Int.lucas (2 * n) : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (5 : ℝ) ^ k = (Int.lucas (2 * n) : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1), ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        (5 : ℝ) ^ k = (Int.lucas (4 * n) : ℝ) / 2) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (9 : ℝ) ^ k = (Int.lucas (4 * n) : ℝ) / 2) := by
  have h1 := thm3_lucas_and_fib hn 1
  have h2 := thm3_lucas_and_fib hn 2
  norm_num [Int.lucas_one, Int.fib_one, Int.lucas_two, Int.fib_two,
    show (2 : ℤ) * 2 = 4 by rfl] at h1 h2
  refine ⟨by simpa using h1.1, by simpa using h1.2, ?_, ?_⟩
  · rw [← h2.2]; refine sum_congr rfl fun k _ ↦ ?_
    rw [show (2 : ℤ) * ((n : ℤ) - k) = 2 * ((n : ℤ) - k) by ring, zpow_mul, zpow_two]
    norm_num
  · rw [← h2.1]; refine sum_congr rfl fun k _ ↦ ?_
    rw [show (3 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k by rw [pow_mul]; norm_num]

/-! ### Hyperbolic evaluations and quadratic Fibonacci/Lucas ratio sums -/

/-- Closed-form evaluation of `T_n(√5 F_p / L_p)` for all odd `p : ℤ` and `n : ℕ`. -/
theorem eq_h51c7s8 {p : ℤ} (hp : Odd p) (n : ℕ) :
    (T ℝ n).eval (√5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ)) =
      ((√5 * (Int.fib p : ℝ) - 2) ^ n + (√5 * (Int.fib p : ℝ) + 2) ^ n) /
        (2 * (Int.lucas p : ℝ) ^ n) := by
  have hL : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hs : (2 / (Int.lucas p : ℝ)) ^ 2 = (√5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ)) ^ 2 - 1 := by
    field_simp [hL]; rw [Real.sq_sqrt (by norm_num)]
    linarith [lucas_sq_sub_five_fib_sq_odd hp]
  have h := two_mul_chebT_eval_of_sq hs n
  rw [show √5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ) + 2 / (Int.lucas p : ℝ) =
      (√5 * (Int.fib p : ℝ) + 2) / (Int.lucas p : ℝ) by ring,
    show √5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ) - 2 / (Int.lucas p : ℝ) =
      (√5 * (Int.fib p : ℝ) - 2) / (Int.lucas p : ℝ) by ring, div_pow, div_pow] at h
  have hLn : (Int.lucas p : ℝ) ^ n ≠ 0 := pow_ne_zero n hL
  field_simp [hLn] at h ⊢; linarith

/-- Hyperbolic evaluation `T_n(√5 F_p / L_p) = cosh(n artanh(2 / (√5 F_p)))` for odd `0 < p`. -/
theorem lem2_odd {p : ℤ} (hp_pos : 0 < p) (hp_odd : Odd p) (n : ℕ) :
    (T ℝ n).eval (√5 * (Int.fib p : ℝ) / (Int.lucas p : ℝ)) =
      Real.cosh (n * Real.artanh (2 / (√5 * (Int.fib p : ℝ)))) := by
  have hFp : (1 : ℝ) ≤ (Int.fib p : ℝ) := one_le_fib_of_pos hp_pos
  have hLp : (0 : ℝ) < (Int.lucas p : ℝ) := lucas_pos_of_nonneg hp_pos.le
  have h2 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5 : (2 : ℝ) < √5 * (Int.fib p : ℝ) := by nlinarith
  have hc := real_sub_pow_add_add_pow_eq_cosh (by positivity : 0 < √5 * (Int.fib p : ℝ))
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact h5) n
  have hrad : √((√5 * (Int.fib p : ℝ)) ^ 2 - 2 ^ 2) = (Int.lucas p : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num),
      show 5 * (Int.fib p : ℝ) ^ 2 - 2 ^ 2 = (Int.lucas p : ℝ) ^ 2 by
        linarith [lucas_sq_sub_five_fib_sq_odd hp_odd], Real.sqrt_sq hLp.le]
  rw [hrad] at hc
  rw [eq_h51c7s8 hp_odd n, hc]
  field_simp [pow_ne_zero n hLp.ne']

/-- Hyperbolic evaluation `T_n(L_p / (√5 F_p)) = cosh(n artanh(2 / L_p))` for even `0 < p`. -/
theorem lem2_even {p : ℤ} (hp_pos : 0 < p) (hp_even : Even p) (n : ℕ) :
    (T ℝ n).eval ((Int.lucas p : ℝ) / (√5 * (Int.fib p : ℝ))) =
      Real.cosh (n * Real.artanh (2 / (Int.lucas p : ℝ))) := by
  have hFp : (0 : ℝ) < (Int.fib p : ℝ) := fib_pos_of_pos hp_pos
  have hLp3 : (3 : ℝ) ≤ (Int.lucas p : ℝ) := three_le_lucas_of_pos_even hp_pos hp_even
  have hc := real_sub_pow_add_add_pow_eq_cosh (by linarith : 0 < (Int.lucas p : ℝ))
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) n
  have hden : √5 * (Int.fib p : ℝ) ≠ 0 := by positivity
  have hs : (2 / (√5 * (Int.fib p : ℝ))) ^ 2 =
      ((Int.lucas p : ℝ) / (√5 * (Int.fib p : ℝ))) ^ 2 - 1 := by
    field_simp [hden]; rw [Real.sq_sqrt (by norm_num)]
    linarith [lucas_sq_sub_five_fib_sq_even hp_even]
  have hT := two_mul_chebT_eval_of_sq hs n
  have hrad : √((Int.lucas p : ℝ) ^ 2 - 2 ^ 2) = √5 * (Int.fib p : ℝ) := by
    rw [show (Int.lucas p : ℝ) ^ 2 - 2 ^ 2 = (√5 * (Int.fib p : ℝ)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith [lucas_sq_sub_five_fib_sq_even hp_even],
      Real.sqrt_sq (by positivity)]
  rw [hrad] at hc
  rw [show (Int.lucas p : ℝ) / (√5 * (Int.fib p : ℝ)) + 2 / (√5 * (Int.fib p : ℝ)) =
      ((Int.lucas p : ℝ) + 2) / (√5 * (Int.fib p : ℝ)) by ring,
    show (Int.lucas p : ℝ) / (√5 * (Int.fib p : ℝ)) - 2 / (√5 * (Int.fib p : ℝ)) =
      ((Int.lucas p : ℝ) - 2) / (√5 * (Int.fib p : ℝ)) by ring, div_pow, div_pow] at hT
  have hdn : (√5 * (Int.fib p : ℝ)) ^ n ≠ 0 := pow_ne_zero n hden
  field_simp [hdn] at hT
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  apply mul_left_cancel₀ hdn
  linarith [hc, hT]

private lemma wry7jin_sq_sub_one {p : ℤ} (hp : p ≠ 0) :
    ((Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ 2 - 1 =
      4 / (5 * (Int.fib (2 * p) : ℝ) ^ 2) := by
  have hF2p : (Int.fib (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (by omega))
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp [hF2p]
  linarith [lucas_sq_sub_five_fib_sq_even (⟨p, by ring⟩ : Even (2 * p))]

/-- Evaluation of `T_n(L_{2p} / (√5 F_{2p}))` as `((5 F_p^2)^n + L_p^{2n}) / (2 (√5 F_{2p})^n)` for
any `p ≠ 0` and `n : ℕ`. -/
theorem eq_wry7jin {p : ℤ} (hp : p ≠ 0) (n : ℕ) :
    (T ℝ n).eval ((Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) =
      ((5 * (Int.fib p : ℝ) ^ 2) ^ n + ((Int.lucas p : ℝ) ^ 2) ^ n) /
        (2 * (√5 * (Int.fib (2 * p) : ℝ)) ^ n) := by
  have hF2p : (Int.fib (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (by omega))
  have hden : √5 * (Int.fib (2 * p) : ℝ) ≠ 0 := by positivity
  have hs : (2 / (√5 * (Int.fib (2 * p) : ℝ))) ^ 2 =
      ((Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ 2 - 1 := by
    rw [wry7jin_sq_sub_one hp, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hT := two_mul_chebT_eval_of_sq hs n
  have hsub := congrArg (Int.cast (R := ℝ)) (int_lucas_two_mul_sub_two p)
  have hadd := congrArg (Int.cast (R := ℝ)) (int_lucas_two_mul_add_two p)
  rw [show (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ)) +
        2 / (√5 * (Int.fib (2 * p) : ℝ)) =
      ((Int.lucas (2 * p) : ℝ) + 2) / (√5 * (Int.fib (2 * p) : ℝ)) by ring,
    show (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ)) -
        2 / (√5 * (Int.fib (2 * p) : ℝ)) =
      ((Int.lucas (2 * p) : ℝ) - 2) / (√5 * (Int.fib (2 * p) : ℝ)) by ring] at hT
  have hsum : ((Int.lucas (2 * p) : ℝ) + 2) ^ n + ((Int.lucas (2 * p) : ℝ) - 2) ^ n =
      (5 * (Int.fib p : ℝ) ^ 2) ^ n + ((Int.lucas p : ℝ) ^ 2) ^ n := by
    rcases Int.even_or_odd p with hpe | hpo
    · simp only [hpe, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_pow] at hsub hadd
      rw [show (Int.lucas (2 * p) : ℝ) + 2 = (Int.lucas p : ℝ) ^ 2 by linarith,
        show (Int.lucas (2 * p) : ℝ) - 2 = 5 * (Int.fib p : ℝ) ^ 2 by linarith, add_comm]
    · have hnot : ¬ Even p := Int.not_even_iff_odd.mpr hpo
      simp only [hnot, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_pow] at hsub hadd
      rw [show (Int.lucas (2 * p) : ℝ) + 2 = 5 * (Int.fib p : ℝ) ^ 2 by linarith,
        show (Int.lucas (2 * p) : ℝ) - 2 = (Int.lucas p : ℝ) ^ 2 by linarith]
  have hdn : (√5 * (Int.fib (2 * p) : ℝ)) ^ n ≠ 0 := pow_ne_zero n hden
  rw [div_pow, div_pow, ← add_div, hsum] at hT
  field_simp [hdn] at hT ⊢; linarith

private lemma wry7jin_four_pow {p : ℤ} (hp : p ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ range (m + 1),
        (16 / 5 : ℝ) ^ k * ((m : ℝ) / ((m : ℝ) + k)) * ((m + k).choose (m - k) : ℝ) /
          (Int.fib (2 * p) : ℝ) ^ (2 * k) =
      ((5 * (Int.fib p : ℝ) ^ 2) ^ (2 * m) + ((Int.lucas p : ℝ) ^ 2) ^ (2 * m)) /
        (2 * (5 : ℝ) ^ m * (Int.fib (2 * p) : ℝ) ^ (2 * m))) ∧
    (∑ k ∈ range (m + 1),
        (-4 / 5 : ℝ) ^ k * ((m : ℝ) / ((m : ℝ) + k)) * ((m + k).choose (m - k) : ℝ) *
          ((Int.lucas (2 * p) : ℝ) / (Int.fib (2 * p) : ℝ)) ^ (2 * k) =
      (-1 : ℝ) ^ m *
        (((5 * (Int.fib p : ℝ) ^ 2) ^ (2 * m) + ((Int.lucas p : ℝ) ^ 2) ^ (2 * m)) /
          (2 * (5 : ℝ) ^ m * (Int.fib (2 * p) : ℝ) ^ (2 * m)))) := by
  have hF2p : (Int.fib (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (by omega))
  set x := (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))
  have h4 := sum_four_pow_chebT (R := ℝ) hm x
  have hwry := eq_wry7jin hp (2 * m)
  push_cast at hwry
  rw [show (√5 * (Int.fib (2 * p) : ℝ)) ^ (2 * m) =
      (5 : ℝ) ^ m * (Int.fib (2 * p) : ℝ) ^ (2 * m) by
    rw [mul_pow, pow_mul (√5 : ℝ) 2 m, Real.sq_sqrt (by norm_num)], ← mul_assoc 2] at hwry
  rw [hwry] at h4
  refine ⟨?_, ?_⟩
  · rw [← h4.1]; refine sum_congr rfl fun k _ ↦ ?_
    rw [wry7jin_sq_sub_one hp, div_pow, div_pow, mul_pow,
      show (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    field_simp [hF2p]; ring
  · rw [← h4.2]; refine sum_congr rfl fun k _ ↦ ?_
    simp only [x]
    rw [div_pow, div_pow, div_pow, mul_pow, pow_mul (√5 : ℝ) 2 k, Real.sq_sqrt (by norm_num)]
    field_simp [hF2p]

/-- Vanishing and closed-form ratio sums for `(4^k ∓ (-1)^k L_{2p}^{2k}) / ((2n + k) F_{2p}^{2k})`
for `p ≠ 0` and `1 ≤ n`. -/
theorem eq_410_and_414 {p : ℤ} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (2 * n + 1),
        (4 / 5 : ℝ) ^ k * ((2 * n + k).choose (2 * n - k) : ℝ) *
          (((4 : ℝ) ^ k - (-1 : ℝ) ^ k * (Int.lucas (2 * p) : ℝ) ^ (2 * k)) /
            (((2 * n : ℝ) + k) * (Int.fib (2 * p) : ℝ) ^ (2 * k))) = 0) ∧
    (∑ k ∈ range (2 * n + 1),
        (4 / 5 : ℝ) ^ k * ((2 * n + k).choose (2 * n - k) : ℝ) *
          (((4 : ℝ) ^ k + (-1 : ℝ) ^ k * (Int.lucas (2 * p) : ℝ) ^ (2 * k)) /
            (((2 * n : ℝ) + k) * (Int.fib (2 * p) : ℝ) ^ (2 * k))) =
      ((625 : ℝ) ^ n * (Int.fib p : ℝ) ^ (8 * n) + (Int.lucas p : ℝ) ^ (8 * n)) /
        (2 * (n : ℝ) * (25 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (4 * n))) := by
  have h := wry7jin_four_pow hp (by omega : 1 ≤ 2 * n)
  have h2n : (2 * n : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have hF2p : (Int.fib (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (by omega))
  rw [Even.neg_one_pow ⟨n, by ring⟩, one_mul] at h
  have hterm : ∀ k : ℕ,
      (16 / 5 : ℝ) ^ k * (2 * (n : ℝ) / (2 * (n : ℝ) + k)) * ((2 * n + k).choose (2 * n - k) : ℝ) /
          (Int.fib (2 * p) : ℝ) ^ (2 * k) =
        (2 * (n : ℝ)) * ((4 / 5 : ℝ) ^ k * ((2 * n + k).choose (2 * n - k) : ℝ) *
          ((4 : ℝ) ^ k / ((2 * (n : ℝ) + k) * (Int.fib (2 * p) : ℝ) ^ (2 * k)))) ∧
      (-4 / 5 : ℝ) ^ k * (2 * (n : ℝ) / (2 * (n : ℝ) + k)) *
          ((2 * n + k).choose (2 * n - k) : ℝ) *
          ((Int.lucas (2 * p) : ℝ) / (Int.fib (2 * p) : ℝ)) ^ (2 * k) =
        (2 * (n : ℝ)) * ((4 / 5 : ℝ) ^ k * ((2 * n + k).choose (2 * n - k) : ℝ) *
          (((-1 : ℝ) ^ k * (Int.lucas (2 * p) : ℝ) ^ (2 * k)) /
            ((2 * (n : ℝ) + k) * (Int.fib (2 * p) : ℝ) ^ (2 * k)))) := fun k ↦ by
    rw [show (16 / 5 : ℝ) ^ k = (4 / 5 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; norm_num,
      show (-4 / 5 : ℝ) ^ k = (4 / 5 : ℝ) ^ k * (-1 : ℝ) ^ k by rw [← mul_pow]; ring]
    constructor <;> · simp only [div_pow]; field_simp [h2n, hF2p]
  push_cast at h
  refine ⟨?_, ?_⟩
  · have hd := congrArg (· * (2 * n : ℝ)⁻¹) (sub_eq_zero.mpr (h.1.trans h.2.symm))
    rw [zero_mul, ← sum_sub_distrib, sum_mul] at hd
    rw [← hd]; refine sum_congr rfl fun k _ ↦ ?_
    rw [(hterm k).1, (hterm k).2]; field_simp [h2n]
  · have ha := congrArg (· * (2 * n : ℝ)⁻¹) (congrArg₂ (· + ·) h.1 h.2)
    rw [← sum_add_distrib, sum_mul] at ha
    have hpows : (5 * (Int.fib p : ℝ) ^ 2) ^ (2 * (2 * n)) +
          ((Int.lucas p : ℝ) ^ 2) ^ (2 * (2 * n)) =
        (625 : ℝ) ^ n * (Int.fib p : ℝ) ^ (8 * n) + (Int.lucas p : ℝ) ^ (8 * n) := by
      rw [mul_pow, show (5 : ℝ) ^ (2 * (2 * n)) = (625 : ℝ) ^ n by
        rw [show 2 * (2 * n) = 4 * n by ring, pow_mul]; norm_num,
        ← pow_mul, ← pow_mul, show 2 * (2 * (2 * n)) = 8 * n by ring]
    rw [hpows, show (5 : ℝ) ^ (2 * n) = (25 : ℝ) ^ n by rw [pow_mul]; norm_num,
      show (Int.fib (2 * p) : ℝ) ^ (2 * (2 * n)) = (Int.fib (2 * p) : ℝ) ^ (4 * n) by
        congr 1; ring] at ha
    rw [show ((625 : ℝ) ^ n * (Int.fib p : ℝ) ^ (8 * n) + (Int.lucas p : ℝ) ^ (8 * n)) /
          (2 * (n : ℝ) * (25 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (4 * n)) =
        (((625 : ℝ) ^ n * (Int.fib p : ℝ) ^ (8 * n) + (Int.lucas p : ℝ) ^ (8 * n)) /
            (2 * (25 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (4 * n)) +
          ((625 : ℝ) ^ n * (Int.fib p : ℝ) ^ (8 * n) + (Int.lucas p : ℝ) ^ (8 * n)) /
            (2 * (25 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (4 * n))) * (2 * (n : ℝ))⁻¹ by
      field_simp [h2n, hF2p]; ring, ← ha]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(hterm k).1, (hterm k).2]; field_simp [h2n]

/-- Alternating and non-alternating quadratic Fibonacci/Lucas ratio sums in `F_{2p}` and
`L_{2p}` plus their `(16/5)^k` and `(-1)^{n-k} (36/5)^k` specializations at `p = 1`. -/
theorem thm5_all {p : ℤ} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1),
        (16 / 5 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.fib (2 * p) : ℝ) ^ (2 * (n - k)) =
      ((25 : ℝ) ^ n * (Int.fib p : ℝ) ^ (4 * n) + (Int.lucas p : ℝ) ^ (4 * n)) /
        (2 * (5 : ℝ) ^ n)) ∧
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * (4 / 5 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) *
          ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * (n - k)) =
      ((25 : ℝ) ^ n * (Int.fib p : ℝ) ^ (4 * n) + (Int.lucas p : ℝ) ^ (4 * n)) /
        (2 * (5 : ℝ) ^ n * (Int.lucas (2 * p) : ℝ) ^ (2 * n))) ∧
    (∑ k ∈ range (n + 1),
        (16 / 5 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) =
      ((25 : ℝ) ^ n + 1) / (2 * (5 : ℝ) ^ n)) ∧
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * (36 / 5 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) =
      ((25 : ℝ) ^ n + 1) / (2 * (5 : ℝ) ^ n)) := by
  have h := wry7jin_four_pow hp hn
  have hF2p : (Int.fib (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (by omega))
  have hL2p : (Int.lucas (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.lucas_ne_zero (2 * p))
  have hpow : (5 * (Int.fib p : ℝ) ^ 2) ^ (2 * n) + ((Int.lucas p : ℝ) ^ 2) ^ (2 * n) =
      (25 : ℝ) ^ n * (Int.fib p : ℝ) ^ (4 * n) + (Int.lucas p : ℝ) ^ (4 * n) := by
    rw [mul_pow, show (5 : ℝ) ^ (2 * n) = (25 : ℝ) ^ n by rw [pow_mul]; norm_num,
      ← pow_mul, ← pow_mul, show 2 * (2 * n) = 4 * n by ring]
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  have hf1 : Int.fib 1 = 1 := rfl
  have hl1 : Int.lucas 1 = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Int.lucas_natCast, Nat.lucas_one]
  have hf2 : Int.fib 2 = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.fib_natCast]; decide
  have hl2 : Int.lucas 2 = 3 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.lucas_natCast]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := congrArg (· * (Int.fib (2 * p) : ℝ) ^ (2 * n)) h.1
    rw [sum_mul, hpow] at hm
    rw [show ((25 : ℝ) ^ n * (Int.fib p : ℝ) ^ (4 * n) + (Int.lucas p : ℝ) ^ (4 * n)) /
          (2 * (5 : ℝ) ^ n) =
        ((25 : ℝ) ^ n * (Int.fib p : ℝ) ^ (4 * n) + (Int.lucas p : ℝ) ^ (4 * n)) /
          (2 * (5 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (2 * n)) *
          (Int.fib (2 * p) : ℝ) ^ (2 * n) by field_simp [hF2p], ← hm]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show 2 * n = 2 * (n - k) + 2 * k by omega, pow_add]; field_simp [hF2p]
  · have hm := congrArg (· * ((-1 : ℝ) ^ n *
      ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * n))) h.2
    rw [sum_mul, hpow] at hm
    have h1nsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [sq]; exact h1n
    have hR : ((25 : ℝ) ^ n * (Int.fib p : ℝ) ^ (4 * n) + (Int.lucas p : ℝ) ^ (4 * n)) /
          (2 * (5 : ℝ) ^ n * (Int.lucas (2 * p) : ℝ) ^ (2 * n)) =
        (-1 : ℝ) ^ n * (((25 : ℝ) ^ n * (Int.fib p : ℝ) ^ (4 * n) + (Int.lucas p : ℝ) ^ (4 * n)) /
          (2 * (5 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (2 * n))) *
          ((-1 : ℝ) ^ n * ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * n)) := by
      rw [div_pow]; field_simp [hF2p, hL2p]; rw [h1nsq, mul_one]
    rw [hR, ← hm]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hcancel : (Int.lucas (2 * p) : ℝ) / (Int.fib (2 * p) : ℝ) *
        ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) = 1 := by field_simp [hF2p, hL2p]
    rw [neg_one_zpow_sub, show (-4 / 5 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 / 5 : ℝ) ^ k by
        rw [← mul_pow]; ring, show 2 * n = 2 * (n - k) + 2 * k by omega, pow_add]
    calc
      (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * (4 / 5 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) *
          ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * (n - k))
        = (-1 : ℝ) ^ k * (4 / 5 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
            ((n + k).choose (n - k) : ℝ) *
            ((Int.lucas (2 * p) : ℝ) / (Int.fib (2 * p) : ℝ) *
              ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ))) ^ (2 * k) *
            ((-1 : ℝ) ^ n *
              ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * (n - k))) := by
              rw [hcancel, one_pow]; ring
      _ = _ := by rw [mul_pow]; ring
  · have h16 := (wry7jin_four_pow (p := 1) (by omega) hn).1
    simp only [show (2 : ℤ) * 1 = 2 by rfl, hf2, hf1, hl1, Int.cast_one, one_pow, mul_one,
      div_one] at h16
    rwa [show (5 : ℝ) ^ (2 * n) = (25 : ℝ) ^ n by rw [pow_mul]; norm_num] at h16
  · have h36 := congrArg (· * (-1 : ℝ) ^ n) (wry7jin_four_pow (p := 1) (by omega) hn).2
    rw [sum_mul] at h36
    simp only [show (2 : ℤ) * 1 = 2 by rfl, hf2, hl2, hf1, hl1, Int.cast_one, Int.cast_ofNat,
      one_pow, mul_one, div_one] at h36
    rw [mul_assoc ((-1 : ℝ) ^ n), mul_comm _ ((-1 : ℝ) ^ n), ← mul_assoc, h1n, one_mul,
      show (5 : ℝ) ^ (2 * n) = (25 : ℝ) ^ n by rw [pow_mul]; norm_num] at h36
    rw [← h36]; refine sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub, show (3 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k by rw [pow_mul]; norm_num,
      show (-4 / 5 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 / 5 : ℝ) ^ k by rw [← mul_pow]; ring,
      show (36 / 5 : ℝ) = (4 / 5 : ℝ) * 9 by norm_num, mul_pow]; ring

/-- Alternative direct-Chebyshev-expansion expressions for the quadratic Fibonacci/Lucas ratio
sums above. -/
theorem remark1_all {p : ℤ} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1),
        (5 / 16 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.fib (2 * p) : ℝ) ^ (2 * (n - k)) =
      ∑ k ∈ range (n + 1),
        ((2 * n).choose (2 * k) : ℝ) * ((Int.lucas (2 * p) : ℝ) ^ (2 * (n - k)) /
          (4 : ℝ) ^ (2 * n - k))) ∧
    (∑ k ∈ range (n + 1),
        (-1 : ℝ) ^ ((n : ℤ) - k) * (5 / 4 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) *
          ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * (n - k)) =
      ∑ k ∈ range (n + 1),
        ((2 * n).choose (2 * k) : ℝ) * ((4 : ℝ) ^ ((k : ℤ) - (n : ℤ)) /
          (Int.lucas (2 * p) : ℝ) ^ (2 * k))) := by
  have hF2p : (Int.fib (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (by omega))
  have hL2p : (Int.lucas (2 * p) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.lucas_ne_zero (2 * p))
  set x := (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))
  have h4 := sum_four_pow_chebT (R := ℝ) hn x
  have hT_exp := chebT_eq_sum_choose (R := ℝ) (2 * n) x
  rw [show (2 * n) / 2 = n by omega,
    show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; rfl] at hT_exp
  have hT_form : (T ℝ (2 * (n : ℤ))).eval x =
      (∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℝ) * (4 : ℝ) ^ k *
        (Int.lucas (2 * p) : ℝ) ^ (2 * (n - k))) *
        ((5 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (2 * n))⁻¹ := by
    rw [hT_exp, sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hp5 : (5 : ℝ) ^ n = (5 : ℝ) ^ k * (5 : ℝ) ^ (n - k) := by
      rw [← pow_add, show k + (n - k) = n by omega]
    have hpF : (Int.fib (2 * p) : ℝ) ^ (2 * n) =
        (Int.fib (2 * p) : ℝ) ^ (2 * k) * (Int.fib (2 * p) : ℝ) ^ (2 * (n - k)) := by
      rw [← pow_add, show 2 * k + 2 * (n - k) = 2 * n by omega]
    rw [wry7jin_sq_sub_one hp, show 2 * n - 2 * k = 2 * (n - k) by omega, div_pow, div_pow,
      mul_pow, mul_pow, pow_mul (√5 : ℝ) 2 (n - k), Real.sq_sqrt (by norm_num), hp5, hpF]
    field_simp [hF2p]; ring
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  refine ⟨?_, ?_⟩
  · have hm := congrArg (· * ((5 / 16 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (2 * n))) h4.1
    rw [sum_mul, hT_form, mul_assoc] at hm
    rw [show ∑ k ∈ range (n + 1), (5 / 16 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (Int.fib (2 * p) : ℝ) ^ (2 * (n - k)) =
        ∑ k ∈ range (n + 1), (4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * (x ^ 2 - 1) ^ k *
          ((5 / 16 : ℝ) ^ n * (Int.fib (2 * p) : ℝ) ^ (2 * n)) from sum_congr rfl fun k hk ↦ by
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [wry7jin_sq_sub_one hp,
          show (5 / 16 : ℝ) ^ n = (5 / 16 : ℝ) ^ (n - k) * (5 / 16 : ℝ) ^ k by
            rw [← pow_add, show (n - k) + k = n by omega],
          show (Int.fib (2 * p) : ℝ) ^ (2 * n) = (Int.fib (2 * p) : ℝ) ^ (2 * (n - k)) *
            (Int.fib (2 * p) : ℝ) ^ (2 * k) by
            rw [← pow_add, show 2 * (n - k) + 2 * k = 2 * n by omega],
          show (5 / 16 : ℝ) ^ k = (5 : ℝ) ^ k / ((4 : ℝ) ^ k * (4 : ℝ) ^ k) by
            rw [div_pow, show (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; norm_num]]
        simp only [div_pow, mul_pow]; field_simp [hF2p]; rw [← pow_mul]
    , hm, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [div_pow, show (16 : ℝ) ^ n = (4 : ℝ) ^ (2 * n) by rw [pow_mul]; norm_num,
      show (4 : ℝ) ^ (2 * n) = (4 : ℝ) ^ (2 * n - k) * (4 : ℝ) ^ k by
        rw [← pow_add, show (2 * n - k) + k = 2 * n by omega]]
    field_simp [hF2p]
  · have h42 := congrArg ((-1 : ℝ) ^ n * ·) h4.2
    rw [← mul_assoc, h1n, one_mul, mul_sum] at h42
    have hm := congrArg (· * ((5 / 4 : ℝ) ^ n *
        ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * n))) h42
    rw [sum_mul, hT_form, mul_assoc] at hm
    rw [show ∑ k ∈ range (n + 1), (-1 : ℝ) ^ ((n : ℤ) - k) * (5 / 4 : ℝ) ^ (n - k) *
          ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * (n - k)) =
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ n * ((-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) * x ^ (2 * k)) *
          ((5 / 4 : ℝ) ^ n *
            ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * n)) from
        sum_congr rfl fun k hk ↦ by
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          simp only [x]
          rw [neg_one_zpow_sub, show (5 / 4 : ℝ) ^ n = (5 / 4 : ℝ) ^ (n - k) * (5 / 4 : ℝ) ^ k by
              rw [← pow_add, show (n - k) + k = n by omega],
            show ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * n) =
              ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * (n - k)) *
                ((Int.fib (2 * p) : ℝ) / (Int.lucas (2 * p) : ℝ)) ^ (2 * k) by
              rw [← pow_add, show 2 * (n - k) + 2 * k = 2 * n by omega],
            show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; ring,
            show (5 / 4 : ℝ) ^ k = (5 : ℝ) ^ k / (4 : ℝ) ^ k by rw [div_pow]]
          simp only [div_pow, mul_pow]
          rw [pow_mul (√5 : ℝ) 2 k, Real.sq_sqrt (by norm_num)]
          field_simp [hF2p, hL2p],
      hm, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [div_pow, div_pow, show (Int.lucas (2 * p) : ℝ) ^ (2 * n) =
        (Int.lucas (2 * p) : ℝ) ^ (2 * (n - k)) * (Int.lucas (2 * p) : ℝ) ^ (2 * k) by
        rw [← pow_add, show 2 * (n - k) + 2 * k = 2 * n by omega],
      show (4 : ℝ) ^ ((k : ℤ) - (n : ℤ)) = (4 : ℝ) ^ k / (4 : ℝ) ^ n by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast,
          div_eq_mul_inv]]
    field_simp [hF2p, hL2p]

end Papers.arxiv_2308_04567
