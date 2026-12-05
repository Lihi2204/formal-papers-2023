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

import Papers.arxiv_2311_07610.ChebyshevTrigSums
import Papers.arxiv_2311_07610.TrigModFive
import Papers.arxiv_2311_07610.WaringTrig

/-!
# Chebyshev Binomial Fibonacci and Lucas Summation Identities Modulo 5

Lean 4 formalization (under standard Lean axioms) of the finite Chebyshev-polynomial binomial
Fibonacci and Lucas summation identities modulo 5 from the first half of Section 4 (lines 492–748)
of Kunle Adegoke, Robert Frontczak, and Taras Goy, *Fibonacci sums modulo 5* (`arXiv:2311.07610v1`).

## Main declarations

- **Binomial-coefficient integrality identities**:
  - `Papers.arxiv_2311_07610.add_mul_choose_two_mul_sub_one`
  - `Papers.arxiv_2311_07610.two_mul_cast_div_add_mul_choose_sub`
- **Golden-ratio and golden-conjugate Chebyshev evaluations**:
  - `Papers.arxiv_2311_07610.sum_choose_sqrt_five_pow_goldenRatio_sub_goldenConj`
  - `Papers.arxiv_2311_07610.sum_choose_add_goldenConj_even_zpow`
  - `Papers.arxiv_2311_07610.two_mul_sum_mul_div_add_choose_lucas_odd_add_eq`
  - `Papers.arxiv_2311_07610.two_mul_sqrt_five_mul_sum_mul_div_add_choose_fib_odd_add_eq`
- **Chebyshev binomial Fibonacci and Lucas sums modulo 5**:
  - `Papers.arxiv_2311_07610.sum_odd_fib_sub_sum_even_lucas_eq`
  - `Papers.arxiv_2311_07610.sum_odd_lucas_sub_sum_even_fib_eq`
  - `Papers.arxiv_2311_07610.sum_odd_lucas_eq_sum_even_fib_of_mod_five`
  - `Papers.arxiv_2311_07610.sum_choose_add_lucas_even_eq`
  - `Papers.arxiv_2311_07610.sum_choose_add_fib_even_eq`
  - `Papers.arxiv_2311_07610.sum_neg_one_pow_div_add_choose_fib_even_eq_zero`
  - `Papers.arxiv_2311_07610.sum_mul_div_add_choose_lucas_even_eq`
  - `Papers.arxiv_2311_07610.sum_mul_div_add_choose_fib_even_eq`
  - `Papers.arxiv_2311_07610.sum_neg_one_pow_mul_div_add_choose_fib_even_sub_eq_zero`
  - `Papers.arxiv_2311_07610.sum_mul_div_add_choose_fib_even_sub_eq_zero_of_mod_five`
  - `Papers.arxiv_2311_07610.sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_zero`
  - `Papers.arxiv_2311_07610.sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_zero`
  - `Papers.arxiv_2311_07610.sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_one_or_four`
  - `Papers.arxiv_2311_07610.sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_one_or_four`
  - `Papers.arxiv_2311_07610.sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_two_or_three`
  - `Papers.arxiv_2311_07610.sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_two_or_three`
  - `Papers.arxiv_2311_07610.sum_neg_one_pow_choose_add_lucas_eq`
  - `Papers.arxiv_2311_07610.sum_neg_one_pow_choose_add_fib_eq`

## Source correspondence

- `arXiv:2311.07610v1`, Section 4 (lines 492–748):
  - Parity-split $5^k$-weighted Chebyshev sums (`\label{eq.dfjg0d9}`,
    lines 492–526) and proof intermediate identity (lines 518–522):
    `Papers.arxiv_2311_07610.sum_choose_sqrt_five_pow_goldenRatio_sub_goldenConj`,
    `Papers.arxiv_2311_07610.sum_odd_fib_sub_sum_even_lucas_eq`,
    `Papers.arxiv_2311_07610.sum_odd_lucas_sub_sum_even_fib_eq`.
  - Shift-specialization corollary equating odd-indexed Lucas and even-indexed Fibonacci $5^k$
    sums (lines 529–544):
    `Papers.arxiv_2311_07610.sum_odd_lucas_eq_sum_even_fib_of_mod_five`.
  - First-kind Chebyshev even-subscript sums (`\label{th11}`, lines 545–570) and proof
    intermediate $\beta^{2k + t}$ sum (lines 562–568):
    `Papers.arxiv_2311_07610.sum_choose_add_goldenConj_even_zpow`,
    `Papers.arxiv_2311_07610.sum_choose_add_lucas_even_eq`,
    `Papers.arxiv_2311_07610.sum_choose_add_fib_even_eq`.
  - Vanishing Fibonacci shift specialization (lines 573–586):
    `Papers.arxiv_2311_07610.sum_neg_one_pow_div_add_choose_fib_even_eq_zero`.
  - Second-kind Chebyshev $k / (n + k)$-weighted sums (`\label{xyz123}`, lines 602–619, where
    line 603 has a minor prose typo writing "and $n$ is any integer" for the shift parameter $t$
    appearing in the displayed formulas), binomial integrality helper, and half-angle cosine
    remark identities (lines 620–649):
    `Papers.arxiv_2311_07610.add_mul_choose_two_mul_sub_one`,
    `Papers.arxiv_2311_07610.two_mul_cast_div_add_mul_choose_sub`,
    `Papers.arxiv_2311_07610.sum_mul_div_add_choose_lucas_even_eq`,
    `Papers.arxiv_2311_07610.sum_mul_div_add_choose_fib_even_eq`,
    `Papers.arxiv_2311_07610.two_mul_sum_mul_div_add_choose_lucas_odd_add_eq`,
    `Papers.arxiv_2311_07610.two_mul_sqrt_five_mul_sum_mul_div_add_choose_fib_odd_add_eq`.
  - Vanishing specialization (lines 652–664, where the displayed piecewise definition of $\delta$
    on lines 659–661 omits $n \equiv 0 \pmod{5}$ since the sum vanishes identically for every
    shift in that residue class) and six-identity comparison corollary across modulo-5 residue
    classes (lines 665–694):
    `Papers.arxiv_2311_07610.sum_neg_one_pow_mul_div_add_choose_fib_even_sub_eq_zero`,
    `Papers.arxiv_2311_07610.sum_mul_div_add_choose_fib_even_sub_eq_zero_of_mod_five`,
    `Papers.arxiv_2311_07610.sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_zero`,
    `Papers.arxiv_2311_07610.sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_zero`,
    `Papers.arxiv_2311_07610.sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_one_or_four`,
    `Papers.arxiv_2311_07610.sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_one_or_four`,
    `Papers.arxiv_2311_07610.sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_two_or_three`,
    `Papers.arxiv_2311_07610.sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_two_or_three`.
  - Unweighted $\binom{n + k}{n - k}$ even-subscript Lucas and Fibonacci sums over $\mathbb{Z}$
    (lines 723–748):
    `Papers.arxiv_2311_07610.sum_neg_one_pow_choose_add_lucas_eq`,
    `Papers.arxiv_2311_07610.sum_neg_one_pow_choose_add_fib_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_07610

/-- For `1 ≤ k ≤ n`, multiplying `C(n + k - 1, 2 * k - 1)` by `n + k` yields
`2 * k * C(n + k, n - k)`. -/
theorem add_mul_choose_two_mul_sub_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n + k) * (n + k - 1).choose (2 * k - 1) = 2 * k * (n + k).choose (n - k) := by
  have h := Nat.add_one_mul_choose_eq (n + k - 1) (2 * k - 1)
  rw [show n + k - 1 + 1 = n + k by omega, show 2 * k - 1 + 1 = 2 * k by omega,
    Nat.choose_symm_of_eq_add (by omega : n + k = 2 * k + (n - k))] at h
  linarith

/-- In any characteristic-zero field `K`, `2 * ((k / (n + k)) * C(n + k, n - k))` equals the cast
of the natural number `C(n + k - 1, 2 * k - 1)` whenever `1 ≤ k ≤ n`. -/
theorem two_mul_cast_div_add_mul_choose_sub {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 * ((k : K) / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K)) =
      ((n + k - 1).choose (2 * k - 1) : K) := by
  have hnk0 : ((n + k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : ((n + k : ℕ) : K) * ((n + k - 1).choose (2 * k - 1) : K) =
      2 * (k : K) * ((n + k).choose (n - k) : K) := by
    exact_mod_cast add_mul_choose_two_mul_sub_one hk hkn
  rw [← Nat.cast_add, show 2 * ((k : K) / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K)) =
      2 * (k : K) * ((n + k).choose (n - k) : K) / ((n + k : ℕ) : K) by ring,
    div_eq_iff hnk0, mul_comm _ ((n + k : ℕ) : K), hnat]


private lemma int_emod_five_eq_zero_of_sq_emod_five_eq_zero {x : ℤ} (h : (x * x) % 5 = 0) :
    x % 5 = 0 := by
  have hr : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr <;> (rw [Int.mul_emod, hr] at h; omega)

private lemma int_sq_ne_five_mul_sq {x y : ℤ} (hy : y ≠ 0) (hgcd : Int.gcd x y = 1) :
    x ^ 2 ≠ 5 * y ^ 2 := by
  intro hsq
  obtain ⟨x', rfl⟩ : 5 ∣ x := Int.dvd_of_emod_eq_zero
    (int_emod_five_eq_zero_of_sq_emod_five_eq_zero (by rw [← sq, hsq]; omega))
  have hy2 : y ^ 2 = 5 * x' ^ 2 := by linarith
  obtain ⟨y', rfl⟩ : 5 ∣ y := Int.dvd_of_emod_eq_zero
    (int_emod_five_eq_zero_of_sq_emod_five_eq_zero (by rw [← sq, hy2]; omega))
  have hdvd : (5 : ℕ) ∣ Int.gcd (5 * x') (5 * y') := by
    refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_mul]; exact dvd_mul_right 5 _)
  rw [hgcd] at hdvd; omega

private lemma ratCast_sq_ne_five (q : ℚ) : (q : ℝ) ^ 2 ≠ 5 := by
  intro hsq
  have hq : q ^ 2 = 5 := Rat.cast_injective (by push_cast; exact hsq)
  have hsq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 5 := by rwa [q.num_div_den]
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz))] at hsq'
  exact int_sq_ne_five_mul_sq (Nat.cast_ne_zero.mpr q.den_nz) q.reduced (by exact_mod_cast hsq')

private lemma eq_zero_of_ratCast_add_mul_sqrt_five_eq_zero {a b : ℚ}
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 5 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h; exact ⟨h, rfl⟩
  · exfalso
    have hsqrt : Real.sqrt 5 = ((-a / b : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (Rat.cast_ne_zero.mpr hb)]; linarith
    exact ratCast_sq_ne_five (-a / b) (by rw [← hsqrt, Real.sq_sqrt (by norm_num)])

private lemma ratCast_eq_of_real_eq {K : Type*} [Field K] {q₁ q₂ : ℚ}
    (h : (q₁ : ℝ) = (q₂ : ℝ)) : (q₁ : K) = (q₂ : K) :=
  congrArg (Rat.cast : ℚ → K) (Rat.cast_injective h)

private lemma field_mod_five_three_of_real_eq {K : Type*} [Field K] (n : ℕ)
    (q a b c : ℚ)
    (h : (q : ℝ) = if n % 5 = 0 then (a : ℝ) else if n % 5 = 1 ∨ n % 5 = 4 then (b : ℝ)
      else (c : ℝ)) :
    (q : K) = if n % 5 = 0 then (a : K) else if n % 5 = 1 ∨ n % 5 = 4 then (b : K)
      else (c : K) := by
  by_cases h0 : n % 5 = 0
  · simp only [h0, ↓reduceIte] at h ⊢; exact ratCast_eq_of_real_eq h
  · by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;>
      (simp only [h0, h14, ↓reduceIte] at h ⊢; exact ratCast_eq_of_real_eq h)

private lemma field_lucas_fib_of_sum_goldenRatio_eq {K ι : Type*} [Field K] [CharZero K]
    (s : Finset ι) (w : ι → ℚ) (idx : ι → ℤ) (d : ℚ) (m : ℤ)
    (h : ∑ k ∈ s, (w k : ℝ) * Real.goldenRatio ^ idx k = (d : ℝ) * Real.goldenRatio ^ m) :
    (∑ k ∈ s, (w k : K) * (Int.lucas (idx k) : K) = (d : K) * (Int.lucas m : K)) ∧
      (∑ k ∈ s, (w k : K) * (Int.fib (idx k) : K) = (d : K) * (Int.fib m : K)) := by
  have hlhs : 2 * ∑ k ∈ s, (w k : ℝ) * Real.goldenRatio ^ idx k =
      ((∑ k ∈ s, w k * (Int.lucas (idx k) : ℚ) : ℚ) : ℝ) +
        ((∑ k ∈ s, w k * (Int.fib (idx k) : ℚ) : ℚ) : ℝ) * Real.sqrt 5 := by
    rw [Rat.cast_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_intCast]
    linear_combination (w k : ℝ) * two_mul_goldenRatio_zpow (idx k)
  have hrhs : 2 * ∑ k ∈ s, (w k : ℝ) * Real.goldenRatio ^ idx k =
      ((d * (Int.lucas m : ℚ) : ℚ) : ℝ) + ((d * (Int.fib m : ℚ) : ℚ) : ℝ) * Real.sqrt 5 := by
    rw [h, Rat.cast_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_intCast]
    linear_combination (d : ℝ) * two_mul_goldenRatio_zpow m
  obtain ⟨hL, hF⟩ := eq_zero_of_ratCast_add_mul_sqrt_five_eq_zero
    (a := ∑ k ∈ s, w k * (Int.lucas (idx k) : ℚ) - d * (Int.lucas m : ℚ))
    (b := ∑ k ∈ s, w k * (Int.fib (idx k) : ℚ) - d * (Int.fib m : ℚ))
    (by rw [Rat.cast_sub, Rat.cast_sub]; linarith [hlhs, hrhs])
  exact ⟨by simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using
      congrArg (Rat.cast : ℚ → K) (sub_eq_zero.mp hL),
    by simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using
      congrArg (Rat.cast : ℚ → K) (sub_eq_zero.mp hF)⟩

private lemma field_lucas_fib_of_sum_goldenConj_eq {K ι : Type*} [Field K] [CharZero K]
    (s : Finset ι) (w : ι → ℚ) (idx : ι → ℤ) (d : ℚ) (m : ℤ)
    (h : ∑ k ∈ s, (w k : ℝ) * Real.goldenConj ^ idx k = (d : ℝ) * Real.goldenConj ^ m) :
    (∑ k ∈ s, (w k : K) * (Int.lucas (idx k) : K) = (d : K) * (Int.lucas m : K)) ∧
      (∑ k ∈ s, (w k : K) * (Int.fib (idx k) : K) = (d : K) * (Int.fib m : K)) := by
  have hlhs : 2 * ∑ k ∈ s, (w k : ℝ) * Real.goldenConj ^ idx k =
      ((∑ k ∈ s, w k * (Int.lucas (idx k) : ℚ) : ℚ) : ℝ) -
        ((∑ k ∈ s, w k * (Int.fib (idx k) : ℚ) : ℚ) : ℝ) * Real.sqrt 5 := by
    rw [Rat.cast_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_intCast]
    linear_combination (w k : ℝ) * two_mul_goldenConj_zpow (idx k)
  have hrhs : 2 * ∑ k ∈ s, (w k : ℝ) * Real.goldenConj ^ idx k =
      ((d * (Int.lucas m : ℚ) : ℚ) : ℝ) - ((d * (Int.fib m : ℚ) : ℚ) : ℝ) * Real.sqrt 5 := by
    rw [h, Rat.cast_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_intCast]
    linear_combination (d : ℝ) * two_mul_goldenConj_zpow m
  obtain ⟨hL, hF⟩ := eq_zero_of_ratCast_add_mul_sqrt_five_eq_zero
    (a := ∑ k ∈ s, w k * (Int.lucas (idx k) : ℚ) - d * (Int.lucas m : ℚ))
    (b := d * (Int.fib m : ℚ) - ∑ k ∈ s, w k * (Int.fib (idx k) : ℚ))
    (by rw [Rat.cast_sub, Rat.cast_sub]; linarith [hlhs, hrhs])
  exact ⟨by simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using
      congrArg (Rat.cast : ℚ → K) (sub_eq_zero.mp hL),
    by simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using
      congrArg (Rat.cast : ℚ → K) (sub_eq_zero.mp hF).symm⟩

private lemma field_lucas_fib_mod_five_three_of_goldenConj {K ι : Type*} [Field K] [CharZero K]
    (n : ℕ) (s : Finset ι) (w : ι → ℚ) (idx : ι → ℤ) (d₀ d₁ d₂ : ℚ) (m₀ m₁ m₂ : ℤ)
    (h : ∑ k ∈ s, (w k : ℝ) * Real.goldenConj ^ idx k =
      if n % 5 = 0 then (d₀ : ℝ) * Real.goldenConj ^ m₀
      else if n % 5 = 1 ∨ n % 5 = 4 then (d₁ : ℝ) * Real.goldenConj ^ m₁
      else (d₂ : ℝ) * Real.goldenConj ^ m₂) :
    (∑ k ∈ s, (w k : K) * (Int.lucas (idx k) : K) =
      if n % 5 = 0 then (d₀ : K) * (Int.lucas m₀ : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (d₁ : K) * (Int.lucas m₁ : K)
      else (d₂ : K) * (Int.lucas m₂ : K)) ∧
    (∑ k ∈ s, (w k : K) * (Int.fib (idx k) : K) =
      if n % 5 = 0 then (d₀ : K) * (Int.fib m₀ : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (d₁ : K) * (Int.fib m₁ : K)
      else (d₂ : K) * (Int.fib m₂ : K)) := by
  by_cases h0 : n % 5 = 0
  · simp only [h0, ↓reduceIte] at h ⊢; exact field_lucas_fib_of_sum_goldenConj_eq s w idx d₀ m₀ h
  · by_cases h14 : n % 5 = 1 ∨ n % 5 = 4
    · simp only [h0, h14, ↓reduceIte] at h ⊢
      exact field_lucas_fib_of_sum_goldenConj_eq s w idx d₁ m₁ h
    · simp only [h0, h14, ↓reduceIte] at h ⊢
      exact field_lucas_fib_of_sum_goldenConj_eq s w idx d₂ m₂ h

private lemma sum_Icc_zero_eq_sum_even_add_sum_odd {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 0 n, f k =
      (∑ j ∈ Finset.Icc 0 (n / 2), f (2 * j)) +
        ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), f (2 * j - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (m + 1)) f, ih]
    rcases Nat.even_or_odd (m + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [show (m + 1 + 1) / 2 = (m + 1) / 2 by omega, show (m + 1) / 2 = m / 2 + 1 by omega,
        Finset.sum_Icc_succ_top (Nat.zero_le (m / 2 + 1)), show 2 * (m / 2 + 1) = m + 1 by omega]
      abel
    · rw [show (m + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ (m + 1) / 2 + 1),
        show 2 * ((m + 1) / 2 + 1) - 1 = m + 1 by omega, show (m + 1) / 2 = m / 2 by omega]
      abel

private lemma range_succ_eq_Icc_zero (n : ℕ) : Finset.range (n + 1) = Finset.Icc 0 n := by
  ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega


private lemma neg_two_mul_one_sub_neg_goldenRatio_div_two :
    (-2 : ℝ) * (1 - -Real.goldenRatio / 2) = -Real.sqrt 5 * Real.goldenRatio := by
  have h5 : 2 * Real.goldenRatio - 1 = Real.sqrt 5 := by
    linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sub_goldenConj]
  calc
    (-2 : ℝ) * (1 - -Real.goldenRatio / 2) = -(Real.goldenRatio + 2) := by ring
    _ = -(2 * Real.goldenRatio ^ 2 - Real.goldenRatio) := by rw [Real.goldenRatio_sq]; ring
    _ = -((2 * Real.goldenRatio - 1) * Real.goldenRatio) := by ring
    _ = -Real.sqrt 5 * Real.goldenRatio := by rw [h5]; ring

private lemma neg_two_mul_one_sub_neg_goldenConj_div_two :
    (-2 : ℝ) * (1 - -Real.goldenConj / 2) = Real.sqrt 5 * Real.goldenConj := by
  have h5 : 1 - 2 * Real.goldenConj = Real.sqrt 5 := by
    linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sub_goldenConj]
  calc
    (-2 : ℝ) * (1 - -Real.goldenConj / 2) = -(Real.goldenConj + 2) := by ring
    _ = -(2 * Real.goldenConj ^ 2 - Real.goldenConj) := by rw [Real.goldenConj_sq]; ring
    _ = (1 - 2 * Real.goldenConj) * Real.goldenConj := by ring
    _ = Real.sqrt 5 * Real.goldenConj := by rw [h5]

private lemma neg_goldenConj_mul_goldenRatio_zpow (t : ℤ) :
    -Real.goldenConj * Real.goldenRatio ^ t = Real.goldenRatio ^ (t - 1) := by
  rw [← Real.inv_goldenRatio, zpow_sub_one₀ Real.goldenRatio_ne_zero, mul_comm]

private lemma neg_goldenRatio_mul_goldenConj_zpow (t : ℤ) :
    -Real.goldenRatio * Real.goldenConj ^ t = Real.goldenConj ^ (t - 1) := by
  rw [← Real.inv_goldenConj, zpow_sub_one₀ Real.goldenConj_ne_zero, mul_comm]

private lemma goldenRatio_mul_goldenRatio_zpow (t : ℤ) :
    Real.goldenRatio * Real.goldenRatio ^ t = Real.goldenRatio ^ (t + 1) := by
  rw [zpow_add_one₀ Real.goldenRatio_ne_zero, mul_comm]

private lemma goldenConj_mul_goldenConj_zpow (t : ℤ) :
    Real.goldenConj * Real.goldenConj ^ t = Real.goldenConj ^ (t + 1) := by
  rw [zpow_add_one₀ Real.goldenConj_ne_zero, mul_comm]

private lemma goldenConj_pow_four_sub_three_mul_sq :
    Real.goldenConj ^ 4 - 3 * Real.goldenConj ^ 2 = -1 := by
  calc
    Real.goldenConj ^ 4 - 3 * Real.goldenConj ^ 2
      = (Real.goldenConj ^ 2) ^ 2 - 3 * Real.goldenConj ^ 2 := by ring
    _ = (Real.goldenConj + 1) ^ 2 - 3 * (Real.goldenConj + 1) := by rw [Real.goldenConj_sq]
    _ = Real.goldenConj ^ 2 - Real.goldenConj - 2 := by ring
    _ = -1 := by rw [Real.goldenConj_sq]; ring

private lemma goldenConj_zpow_sub_three_add_three_mul (t : ℤ) :
    -Real.goldenConj ^ (t - 3) + 3 * Real.goldenConj ^ (t - 1) = Real.goldenConj ^ (t + 1) := by
  have h4 : 3 * Real.goldenConj ^ 2 - 1 = Real.goldenConj ^ 4 := by
    linarith [goldenConj_pow_four_sub_three_mul_sq]
  have hp1 : Real.goldenConj ^ (t - 1) = Real.goldenConj ^ (t - 3) * Real.goldenConj ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; omega
  have hp2 : Real.goldenConj ^ (t + 1) = Real.goldenConj ^ (t - 3) * Real.goldenConj ^ 4 := by
    rw [← zpow_natCast, ← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; omega
  calc
    -Real.goldenConj ^ (t - 3) + 3 * Real.goldenConj ^ (t - 1)
      = Real.goldenConj ^ (t - 3) * (3 * Real.goldenConj ^ 2 - 1) := by rw [hp1]; ring
    _ = Real.goldenConj ^ (t + 1) := by rw [h4, hp2]

private lemma goldenConj_zpow_add_four_sub_three_mul (t : ℤ) :
    Real.goldenConj ^ (t + 4) - 3 * Real.goldenConj ^ (t + 2) = -Real.goldenConj ^ t := by
  have hp4 : Real.goldenConj ^ (t + 4) = Real.goldenConj ^ t * Real.goldenConj ^ 4 := by
    rw [← zpow_natCast, ← zpow_add₀ Real.goldenConj_ne_zero]; congr 1
  have hp2 : Real.goldenConj ^ (t + 2) = Real.goldenConj ^ t * Real.goldenConj ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ Real.goldenConj_ne_zero]; congr 1
  calc
    Real.goldenConj ^ (t + 4) - 3 * Real.goldenConj ^ (t + 2)
      = Real.goldenConj ^ t * (Real.goldenConj ^ 4 - 3 * Real.goldenConj ^ 2) := by
          rw [hp4, hp2]; ring
    _ = -Real.goldenConj ^ t := by rw [goldenConj_pow_four_sub_three_mul_sq]; ring

/-- Weighted Chebyshev binomial sum of $(\sqrt{5})^k \bigl((-1)^{k + 1} l \varphi^{k + t} -
\psi^{k + t}\bigr)$ for any positive integer $n$, integer $t$, and real parameter $l$, evaluated
according to $n \bmod 5$. -/
theorem sum_choose_sqrt_five_pow_goldenRatio_sub_goldenConj {n : ℕ} (hn : 1 ≤ n) (t : ℤ)
    (l : ℝ) :
    ∑ k ∈ Finset.Icc 0 n, (n : ℝ) / ((n : ℝ) + (k : ℝ)) * ((n + k).choose (n - k) : ℝ) *
        Real.sqrt 5 ^ k *
        ((-1 : ℝ) ^ (k + 1) * l * Real.goldenRatio ^ ((k : ℤ) + t) -
          Real.goldenConj ^ ((k : ℤ) + t)) =
      if n % 5 = 0 then -(l * Real.goldenRatio ^ t + Real.goldenConj ^ t)
      else if n % 5 = 1 ∨ n % 5 = 4 then
        (l * Real.goldenRatio ^ (t + 1) + Real.goldenConj ^ (t + 1)) / 2
      else -(l * Real.goldenRatio ^ (t - 1) + Real.goldenConj ^ (t - 1)) / 2 := by
  have hα := mul_sum_choose_one_sub_pow_eq_T_eval hn (-Real.goldenRatio / 2)
  have hβ := mul_sum_choose_one_sub_pow_eq_T_eval hn (-Real.goldenConj / 2)
  rw [T_real_eval_neg_goldenRatio_div_two, range_succ_eq_Icc_zero,
    Finset.mul_sum] at hα
  rw [T_real_eval_neg_goldenConj_div_two, range_succ_eq_Icc_zero,
    Finset.mul_sum] at hβ
  have hcomb := congrArg₂ (· - ·)
    (congrArg (-(l * Real.goldenRatio ^ t) * ·) hα) (congrArg (Real.goldenConj ^ t * ·) hβ)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at hcomb
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hcomb.trans ?_)
  · have hpα : (-2 : ℝ) ^ k * (1 - -Real.goldenRatio / 2) ^ k =
        (-1 : ℝ) ^ k * Real.sqrt 5 ^ k * Real.goldenRatio ^ k := by
      rw [← mul_pow, neg_two_mul_one_sub_neg_goldenRatio_div_two,
        show -Real.sqrt 5 * Real.goldenRatio = (-1 : ℝ) * Real.sqrt 5 * Real.goldenRatio by ring,
        mul_pow, mul_pow]
    have hpβ : (-2 : ℝ) ^ k * (1 - -Real.goldenConj / 2) ^ k =
        Real.sqrt 5 ^ k * Real.goldenConj ^ k := by
      rw [← mul_pow, neg_two_mul_one_sub_neg_goldenConj_div_two, mul_pow]
    have ht1 : (n : ℝ) * ((-2 : ℝ) ^ k / ((n + k : ℕ) : ℝ) *
        ((n + k).choose (n - k) : ℝ) * (1 - -Real.goldenRatio / 2) ^ k) =
        (n : ℝ) / ((n : ℝ) + (k : ℝ)) * ((n + k).choose (n - k) : ℝ) *
          ((-2 : ℝ) ^ k * (1 - -Real.goldenRatio / 2) ^ k) := by rw [Nat.cast_add]; ring
    have ht2 : (n : ℝ) * ((-2 : ℝ) ^ k / ((n + k : ℕ) : ℝ) *
        ((n + k).choose (n - k) : ℝ) * (1 - -Real.goldenConj / 2) ^ k) =
        (n : ℝ) / ((n : ℝ) + (k : ℝ)) * ((n + k).choose (n - k) : ℝ) *
          ((-2 : ℝ) ^ k * (1 - -Real.goldenConj / 2) ^ k) := by rw [Nat.cast_add]; ring
    rw [ht1, ht2, hpα, hpβ, zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast,
      zpow_add₀ Real.goldenConj_ne_zero, zpow_natCast, pow_succ (-1 : ℝ)]; ring
  · by_cases h0 : n % 5 = 0
    · simp only [h0, ↓reduceIte]; ring
    · by_cases h14 : n % 5 = 1 ∨ n % 5 = 4
      · simp only [h0, h14, ↓reduceIte]
        rw [← goldenRatio_mul_goldenRatio_zpow, ← goldenConj_mul_goldenConj_zpow]; ring
      · simp only [h0, h14, ↓reduceIte]
        rw [← neg_goldenConj_mul_goldenRatio_zpow, ← neg_goldenRatio_mul_goldenConj_zpow]; ring

/-- First-kind Chebyshev binomial sum of $\psi^{2k + t}$ for any positive integer $n$ and integer
$t$, evaluated according to $n \bmod 5$, where $\psi$ is the golden ratio conjugate. -/
theorem sum_choose_add_goldenConj_even_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n, (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * Real.goldenConj ^ (2 * (k : ℤ) + t) =
      if n % 5 = 0 then Real.goldenConj ^ t
      else if n % 5 = 1 ∨ n % 5 = 4 then Real.goldenConj ^ (t - 1) / 2
      else -Real.goldenConj ^ (t + 1) / 2 := by
  have htrig := congrArg (((-1 : ℝ) ^ n * Real.goldenConj ^ t) * ·)
    (real_mul_sum_choose_sin_half_even_pow_eq_cos_mul hn (Real.pi / 5))
  rw [show Real.pi / 5 / 2 = Real.pi / 10 by ring, sin_pi_div_ten_eq_neg_goldenConj_div_two,
    range_succ_eq_Icc_zero, Finset.mul_sum, Finset.mul_sum,
    show (n : ℝ) * (Real.pi / 5) = ((n : ℤ) : ℝ) * Real.pi / 5 by
      rw [Int.cast_natCast, mul_div_assoc]] at htrig
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (htrig.trans ?_)
  · have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (n - k) := by
      rw [show (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkn], mul_assoc, ← mul_pow]; norm_num
    have hpow : (4 : ℝ) ^ k * (-Real.goldenConj / 2) ^ (2 * k) = Real.goldenConj ^ (2 * k) := by
      rw [pow_mul (-Real.goldenConj / 2), ← mul_pow,
        show (4 : ℝ) * (-Real.goldenConj / 2) ^ 2 = Real.goldenConj ^ 2 by ring, ← pow_mul]
    have hzpow : Real.goldenConj ^ (2 * (k : ℤ) + t) =
        Real.goldenConj ^ (2 * k) * Real.goldenConj ^ t := by
      rw [zpow_add₀ Real.goldenConj_ne_zero,
        show (2 * (k : ℤ) : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    have ht : (-1 : ℝ) ^ n * Real.goldenConj ^ t *
        ((n : ℝ) * ((-1 : ℝ) ^ k * (4 : ℝ) ^ k / ((n + k : ℕ) : ℝ) *
          ((n + k).choose (n - k) : ℝ) * (-Real.goldenConj / 2) ^ (2 * k))) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) * ((n : ℝ) / ((n : ℝ) + (k : ℝ))) *
          ((n + k).choose (n - k) : ℝ) * ((4 : ℝ) ^ k * (-Real.goldenConj / 2) ^ (2 * k)) *
          Real.goldenConj ^ t := by rw [Nat.cast_add]; ring
    rw [ht, hsign, hpow, hzpow]; ring
  · rw [cos_intCast_mul_pi_div_five]
    have hsign0 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n : ℤ) = 1 := by
      rw [zpow_natCast, ← mul_pow]; norm_num
    have hsign1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ ((n : ℤ) - 1) = -1 := by
      rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← pow_add,
        show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    by_cases h0 : n % 5 = 0
    · have hz0 : (n : ℤ) % 5 = 0 := by omega
      simp only [h0, hz0, ↓reduceIte]; rw [mul_right_comm ((-1 : ℝ) ^ n), hsign0, one_mul]
    · have hz0 : (n : ℤ) % 5 ≠ 0 := by omega
      by_cases h14 : n % 5 = 1 ∨ n % 5 = 4
      · have hz14 : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
        simp only [h0, hz0, h14, hz14, ↓reduceIte]
        calc
          (-1 : ℝ) ^ n * Real.goldenConj ^ t * ((-1 : ℝ) ^ ((n : ℤ) - 1) * Real.goldenRatio / 2)
            = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ ((n : ℤ) - 1)) *
                (Real.goldenRatio * Real.goldenConj ^ t) / 2 := by ring
          _ = (-Real.goldenRatio * Real.goldenConj ^ t) / 2 := by rw [hsign1]; ring
          _ = Real.goldenConj ^ (t - 1) / 2 := by rw [neg_goldenRatio_mul_goldenConj_zpow]
      · have hz14 : ¬((n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4) := by omega
        simp only [h0, hz0, h14, hz14, ↓reduceIte]
        calc
          (-1 : ℝ) ^ n * Real.goldenConj ^ t * ((-1 : ℝ) ^ ((n : ℤ) - 1) * Real.goldenConj / 2)
            = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ ((n : ℤ) - 1)) *
                (Real.goldenConj * Real.goldenConj ^ t) / 2 := by ring
          _ = -(Real.goldenConj * Real.goldenConj ^ t) / 2 := by rw [hsign1]; ring
          _ = -Real.goldenConj ^ (t + 1) / 2 := by rw [goldenConj_mul_goldenConj_zpow]


/-! ### Parity-split $5^k$-weighted Chebyshev Fibonacci and Lucas sums -/

private def oddFibSubEvenLucas {K : Type*} [Field K] (n : ℕ) (t : ℤ) : K :=
  (∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (n : K) / ((n : K) + 2 * (k : K) - 1) *
      ((n + 2 * k - 1).choose (n + 1 - 2 * k) : K) * (5 : K) ^ k *
      (Int.fib (2 * (k : ℤ) + t - 1) : K)) -
    ∑ k ∈ Finset.Icc 0 (n / 2), (n : K) / ((n : K) + 2 * (k : K)) *
      ((n + 2 * k).choose (n - 2 * k) : K) * (5 : K) ^ k * (Int.lucas (2 * (k : ℤ) + t) : K)

private def oddLucasSubEvenFib {K : Type*} [Field K] (n : ℕ) (t : ℤ) : K :=
  (∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (n : K) / ((n : K) + 2 * (k : K) - 1) *
      ((n + 2 * k - 1).choose (n + 1 - 2 * k) : K) * (5 : K) ^ (k - 1) *
      (Int.lucas (2 * (k : ℤ) + t - 1) : K)) -
    ∑ k ∈ Finset.Icc 0 (n / 2), (n : K) / ((n : K) + 2 * (k : K)) *
      ((n + 2 * k).choose (n - 2 * k) : K) * (5 : K) ^ k * (Int.fib (2 * (k : ℤ) + t) : K)

private lemma oddFibSubEvenLucas_real {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    oddFibSubEvenLucas (K := ℝ) n t =
      if n % 5 = 0 then -(Int.lucas t : ℝ)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.lucas (t + 1) : ℝ) / 2
      else -(Int.lucas (t - 1) : ℝ) / 2 := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hmain := sum_choose_sqrt_five_pow_goldenRatio_sub_goldenConj hn t 1
  rw [sum_Icc_zero_eq_sum_even_add_sum_odd] at hmain
  simp only [one_mul, mul_one, ← coe_lucas_eq] at hmain
  rw [← hmain, oddFibSubEvenLucas]
  have heven : (∑ j ∈ Finset.Icc 0 (n / 2), (n : ℝ) / ((n : ℝ) + ((2 * j : ℕ) : ℝ)) *
        ((n + 2 * j).choose (n - 2 * j) : ℝ) * Real.sqrt 5 ^ (2 * j) *
        ((-1 : ℝ) ^ (2 * j + 1) * Real.goldenRatio ^ (((2 * j : ℕ) : ℤ) + t) -
          Real.goldenConj ^ (((2 * j : ℕ) : ℤ) + t))) =
      -(∑ j ∈ Finset.Icc 0 (n / 2), (n : ℝ) / ((n : ℝ) + 2 * (j : ℝ)) *
          ((n + 2 * j).choose (n - 2 * j) : ℝ) * (5 : ℝ) ^ j *
          (Int.lucas (2 * (j : ℤ) + t) : ℝ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_mul, hsq5, pow_succ (-1 : ℝ), pow_mul (-1 : ℝ),
      show (((2 * j : ℕ) : ℤ) + t) = 2 * (j : ℤ) + t by push_cast; ring,
      coe_lucas_eq, Nat.cast_mul, Nat.cast_ofNat]
    norm_num; ring
  have hodd : (∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (n : ℝ) / ((n : ℝ) + ((2 * j - 1 : ℕ) : ℝ)) *
        ((n + (2 * j - 1)).choose (n - (2 * j - 1)) : ℝ) * Real.sqrt 5 ^ (2 * j - 1) *
        ((-1 : ℝ) ^ (2 * j - 1 + 1) * Real.goldenRatio ^ (((2 * j - 1 : ℕ) : ℤ) + t) -
          Real.goldenConj ^ (((2 * j - 1 : ℕ) : ℤ) + t))) =
      ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (n : ℝ) / ((n : ℝ) + 2 * (j : ℝ) - 1) *
        ((n + 2 * j - 1).choose (n + 1 - 2 * j) : ℝ) * (5 : ℝ) ^ j *
        (Int.fib (2 * (j : ℤ) + t - 1) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    have hcast : (n : ℝ) + ((2 * j - 1 : ℕ) : ℝ) = (n : ℝ) + 2 * (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    have hs : (-1 : ℝ) ^ (2 * j - 1 + 1) = 1 := by
      rw [show 2 * j - 1 + 1 = 2 * j by omega, pow_mul]; norm_num
    have hp : Real.sqrt 5 ^ (2 * j - 1) * Real.sqrt 5 = (5 : ℝ) ^ j := by
      rw [← pow_succ, show 2 * j - 1 + 1 = 2 * j by omega, pow_mul, hsq5]
    have hfib : Real.goldenRatio ^ (2 * (j : ℤ) + t - 1) -
        Real.goldenConj ^ (2 * (j : ℤ) + t - 1) =
        Real.sqrt 5 * (Int.fib (2 * (j : ℤ) + t - 1) : ℝ) := by
      rw [Real.coe_intFib_eq, mul_div_cancel₀ _ h5]
    rw [hcast, show n + (2 * j - 1) = n + 2 * j - 1 by omega,
      show n - (2 * j - 1) = n + 1 - 2 * j by omega, hs, one_mul,
      show (((2 * j - 1 : ℕ) : ℤ) + t) = 2 * (j : ℤ) + t - 1 by omega, hfib]
    linear_combination ((n : ℝ) / ((n : ℝ) + 2 * (j : ℝ) - 1) *
      ((n + 2 * j - 1).choose (n + 1 - 2 * j) : ℝ) * (Int.fib (2 * (j : ℤ) + t - 1) : ℝ)) * hp
  rw [heven, hodd]; ring

private lemma oddLucasSubEvenFib_real {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    oddLucasSubEvenFib (K := ℝ) n t =
      if n % 5 = 0 then -(Int.fib t : ℝ)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (t + 1) : ℝ) / 2
      else -(Int.fib (t - 1) : ℝ) / 2 := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hf : ∀ r : ℤ, Real.goldenRatio ^ r - Real.goldenConj ^ r =
      Real.sqrt 5 * (Int.fib r : ℝ) := fun r ↦ by rw [Real.coe_intFib_eq, mul_div_cancel₀ _ h5]
  have hmain := sum_choose_sqrt_five_pow_goldenRatio_sub_goldenConj hn t (-1)
  rw [sum_Icc_zero_eq_sum_even_add_sum_odd] at hmain
  have heven : (∑ j ∈ Finset.Icc 0 (n / 2), (n : ℝ) / ((n : ℝ) + ((2 * j : ℕ) : ℝ)) *
        ((n + 2 * j).choose (n - 2 * j) : ℝ) * Real.sqrt 5 ^ (2 * j) *
        ((-1 : ℝ) ^ (2 * j + 1) * (-1) * Real.goldenRatio ^ (((2 * j : ℕ) : ℤ) + t) -
          Real.goldenConj ^ (((2 * j : ℕ) : ℤ) + t))) =
      Real.sqrt 5 * ∑ j ∈ Finset.Icc 0 (n / 2), (n : ℝ) / ((n : ℝ) + 2 * (j : ℝ)) *
        ((n + 2 * j).choose (n - 2 * j) : ℝ) * (5 : ℝ) ^ j * (Int.fib (2 * (j : ℤ) + t) : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : (-1 : ℝ) ^ (2 * j + 1) * (-1) = 1 := by rw [pow_succ, pow_mul]; norm_num
    rw [pow_mul, hsq5, hs, one_mul,
      show (((2 * j : ℕ) : ℤ) + t) = 2 * (j : ℤ) + t by push_cast; ring,
      hf (2 * (j : ℤ) + t), Nat.cast_mul, Nat.cast_ofNat]; ring
  have hodd : (∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (n : ℝ) / ((n : ℝ) + ((2 * j - 1 : ℕ) : ℝ)) *
        ((n + (2 * j - 1)).choose (n - (2 * j - 1)) : ℝ) * Real.sqrt 5 ^ (2 * j - 1) *
        ((-1 : ℝ) ^ (2 * j - 1 + 1) * (-1) * Real.goldenRatio ^ (((2 * j - 1 : ℕ) : ℤ) + t) -
          Real.goldenConj ^ (((2 * j - 1 : ℕ) : ℤ) + t))) =
      -(Real.sqrt 5 * ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (n : ℝ) / ((n : ℝ) + 2 * (j : ℝ) - 1) *
          ((n + 2 * j - 1).choose (n + 1 - 2 * j) : ℝ) * (5 : ℝ) ^ (j - 1) *
          (Int.lucas (2 * (j : ℤ) + t - 1) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    have hcast : (n : ℝ) + ((2 * j - 1 : ℕ) : ℝ) = (n : ℝ) + 2 * (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    have hs : (-1 : ℝ) ^ (2 * j - 1 + 1) * (-1) = -1 := by
      rw [show 2 * j - 1 + 1 = 2 * j by omega, pow_mul]; norm_num
    have hp : Real.sqrt 5 ^ (2 * j - 1) = (5 : ℝ) ^ (j - 1) * Real.sqrt 5 := by
      rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, pow_succ, pow_mul, hsq5]
    rw [hcast, show n + (2 * j - 1) = n + 2 * j - 1 by omega,
      show n - (2 * j - 1) = n + 1 - 2 * j by omega, hs,
      show (((2 * j - 1 : ℕ) : ℤ) + t) = 2 * (j : ℤ) + t - 1 by omega, hp,
      show (-1 : ℝ) * Real.goldenRatio ^ (2 * (j : ℤ) + t - 1) -
          Real.goldenConj ^ (2 * (j : ℤ) + t - 1) =
        -(Real.goldenRatio ^ (2 * (j : ℤ) + t - 1) +
          Real.goldenConj ^ (2 * (j : ℤ) + t - 1)) by ring, ← coe_lucas_eq]; ring
  have hrhs : (if n % 5 = 0 then -((-1) * Real.goldenRatio ^ t + Real.goldenConj ^ t)
        else if n % 5 = 1 ∨ n % 5 = 4 then
          ((-1) * Real.goldenRatio ^ (t + 1) + Real.goldenConj ^ (t + 1)) / 2
        else -((-1) * Real.goldenRatio ^ (t - 1) + Real.goldenConj ^ (t - 1)) / 2) =
      -(Real.sqrt 5 * if n % 5 = 0 then -(Int.fib t : ℝ)
        else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (t + 1) : ℝ) / 2
        else -(Int.fib (t - 1) : ℝ) / 2) := by
    by_cases h0 : n % 5 = 0
    · simp only [h0, ↓reduceIte]; linarith [hf t]
    · by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;>
        (simp only [h0, h14, ↓reduceIte]; linarith [hf (t + 1), hf (t - 1)])
  rw [heven, hodd, hrhs] at hmain; rw [oddLucasSubEvenFib]
  exact mul_left_cancel₀ h5 (by linarith)

/-- Closed-form modulo-5 evaluation of the difference between the odd-indexed $5^k$-weighted
Chebyshev Fibonacci binomial sum and the even-indexed $5^k$-weighted Chebyshev Lucas binomial sum
over any field of characteristic zero, for every integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_odd_fib_sub_sum_even_lucas_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (n : K) / ((n : K) + 2 * (k : K) - 1) *
        ((n + 2 * k - 1).choose (n + 1 - 2 * k) : K) * (5 : K) ^ k *
        (Int.fib (2 * (k : ℤ) + t - 1) : K)) -
      (∑ k ∈ Finset.Icc 0 (n / 2), (n : K) / ((n : K) + 2 * (k : K)) *
        ((n + 2 * k).choose (n - 2 * k) : K) * (5 : K) ^ k * (Int.lucas (2 * (k : ℤ) + t) : K)) =
      if n % 5 = 0 then -(Int.lucas t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.lucas (t + 1) : K) / 2
      else -(Int.lucas (t - 1) : K) / 2 := by
  have hK := field_mod_five_three_of_real_eq (K := K) n (oddFibSubEvenLucas (K := ℚ) n t)
    (-(Int.lucas t : ℚ)) ((Int.lucas (t + 1) : ℚ) / 2) (-(Int.lucas (t - 1) : ℚ) / 2) (by
      have hR : ((oddFibSubEvenLucas (K := ℚ) n t : ℚ) : ℝ) = oddFibSubEvenLucas (K := ℝ) n t := by
        dsimp [oddFibSubEvenLucas]; push_cast; rfl
      rw [hR, oddFibSubEvenLucas_real hn t]; push_cast; split_ifs <;> rfl)
  dsimp [oddFibSubEvenLucas] at hK; push_cast at hK; exact hK

/-- Closed-form modulo-5 evaluation of the difference between the odd-indexed $5^{k - 1}$-weighted
Chebyshev Lucas binomial sum and the even-indexed $5^k$-weighted Chebyshev Fibonacci binomial sum
over any field of characteristic zero, for every integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_odd_lucas_sub_sum_even_fib_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (n : K) / ((n : K) + 2 * (k : K) - 1) *
        ((n + 2 * k - 1).choose (n + 1 - 2 * k) : K) * (5 : K) ^ (k - 1) *
        (Int.lucas (2 * (k : ℤ) + t - 1) : K)) -
      (∑ k ∈ Finset.Icc 0 (n / 2), (n : K) / ((n : K) + 2 * (k : K)) *
        ((n + 2 * k).choose (n - 2 * k) : K) * (5 : K) ^ k * (Int.fib (2 * (k : ℤ) + t) : K)) =
      if n % 5 = 0 then -(Int.fib t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (t + 1) : K) / 2
      else -(Int.fib (t - 1) : K) / 2 := by
  have hK := field_mod_five_three_of_real_eq (K := K) n (oddLucasSubEvenFib (K := ℚ) n t)
    (-(Int.fib t : ℚ)) ((Int.fib (t + 1) : ℚ) / 2) (-(Int.fib (t - 1) : ℚ) / 2) (by
      have hR : ((oddLucasSubEvenFib (K := ℚ) n t : ℚ) : ℝ) = oddLucasSubEvenFib (K := ℝ) n t := by
        dsimp [oddLucasSubEvenFib]; push_cast; rfl
      rw [hR, oddLucasSubEvenFib_real hn t]; push_cast; split_ifs <;> rfl)
  dsimp [oddLucasSubEvenFib] at hK; push_cast at hK; exact hK

/-- For any positive integer $n$ and characteristic-zero field $K$, choosing the shift
$\delta \in \{0, -1, 1\}$ according to $n \bmod 5$ equates the odd-indexed $5^k$-weighted Lucas
sum with the even-indexed $5^{k + 1}$-weighted Fibonacci sum. -/
theorem sum_odd_lucas_eq_sum_even_fib_of_mod_five {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    let δ : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then -1 else 1
    ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (n : K) / ((n : K) + 2 * (k : K) - 1) *
        ((n + 2 * k - 1).choose (n + 1 - 2 * k) : K) * (5 : K) ^ k *
        (Int.lucas (2 * (k : ℤ) + δ - 1) : K) =
      ∑ k ∈ Finset.Icc 0 (n / 2), (n : K) / ((n : K) + 2 * (k : K)) *
        ((n + 2 * k).choose (n - 2 * k) : K) * (5 : K) ^ (k + 1) *
        (Int.fib (2 * (k : ℤ) + δ) : K) := by
  intro δ
  have hsub := sum_odd_lucas_sub_sum_even_fib_eq (K := K) hn δ
  have hrhs : (if n % 5 = 0 then -(Int.fib δ : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (δ + 1) : K) / 2
      else -(Int.fib (δ - 1) : K) / 2) = 0 := by
    dsimp [δ]; by_cases h0 : n % 5 = 0; · simp [h0]
    by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;> simp [h0, h14]
  rw [hrhs, sub_eq_zero] at hsub
  have hscale := congrArg ((5 : K) * ·) hsub
  rw [Finset.mul_sum, Finset.mul_sum] at hscale
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (hscale.trans
    (Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring))
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hp : (5 : K) * (5 : K) ^ (k - 1) = (5 : K) ^ k := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  linear_combination -((n : K) / ((n : K) + 2 * (k : K) - 1) *
    ((n + 2 * k - 1).choose (n + 1 - 2 * k) : K) * (Int.lucas (2 * (k : ℤ) + δ - 1) : K)) * hp

/-! ### First-kind Chebyshev even-subscript Lucas and Fibonacci sums -/

private lemma sum_choose_add_lucas_and_fib {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ Finset.Icc 0 n, (-1 : K) ^ (n - k) * ((n : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.lucas (2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then (Int.lucas t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.lucas (t - 1) : K) / 2
      else -(Int.lucas (t + 1) : K) / 2) ∧
    (∑ k ∈ Finset.Icc 0 n, (-1 : K) ^ (n - k) * ((n : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then (Int.fib t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (t - 1) : K) / 2
      else -(Int.fib (t + 1) : K) / 2) := by
  let w : ℕ → ℚ := fun k ↦
    (-1 : ℚ) ^ (n - k) * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ)
  have hreal : ∑ k ∈ Finset.Icc 0 n, (w k : ℝ) * Real.goldenConj ^ (2 * (k : ℤ) + t) =
      if n % 5 = 0 then ((1 : ℚ) : ℝ) * Real.goldenConj ^ t
      else if n % 5 = 1 ∨ n % 5 = 4 then ((1 / 2 : ℚ) : ℝ) * Real.goldenConj ^ (t - 1)
      else ((-1 / 2 : ℚ) : ℝ) * Real.goldenConj ^ (t + 1) := by
    simp only [w, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_add]
    rw [sum_choose_add_goldenConj_even_zpow hn t]; push_cast
    by_cases h0 : n % 5 = 0; · simp [h0]
    by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;> (simp only [h0, h14, ↓reduceIte]; ring)
  obtain ⟨hL, hF⟩ := field_lucas_fib_mod_five_three_of_goldenConj (K := K) n (Finset.Icc 0 n) w
    (fun k ↦ 2 * (k : ℤ) + t) 1 (1 / 2) (-1 / 2) t (t - 1) (t + 1) hreal
  simp only [w, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_add] at hL hF
  refine ⟨hL.trans ?_, hF.trans ?_⟩ <;>
    (push_cast; by_cases h0 : n % 5 = 0; · simp [h0]
     by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;> (simp only [h0, h14, ↓reduceIte]; ring))

/-- Closed-form modulo-5 evaluation of the first-kind Chebyshev Lucas binomial sum
$\sum_{k = 0}^n (-1)^{n - k} \frac{n}{n + k} \binom{n + k}{n - k} L_{2k + t}$ over any field of
characteristic zero, for every integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_choose_add_lucas_even_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n, (-1 : K) ^ (n - k) * ((n : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.lucas (2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then (Int.lucas t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.lucas (t - 1) : K) / 2
      else -(Int.lucas (t + 1) : K) / 2 :=
  (sum_choose_add_lucas_and_fib hn t).1

/-- Closed-form modulo-5 evaluation of the first-kind Chebyshev Fibonacci binomial sum
$\sum_{k = 0}^n (-1)^{n - k} \frac{n}{n + k} \binom{n + k}{n - k} F_{2k + t}$ over any field of
characteristic zero, for every integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_choose_add_fib_even_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n, (-1 : K) ^ (n - k) * ((n : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then (Int.fib t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (t - 1) : K) / 2
      else -(Int.fib (t + 1) : K) / 2 :=
  (sum_choose_add_lucas_and_fib hn t).2

/-- Vanishing specialization of the first-kind Chebyshev Fibonacci binomial sum over any field of
characteristic zero for $n \ge 1$ when the shift $\delta \in \{0, 1, -1\}$ is chosen according to
$n \bmod 5$. -/
theorem sum_neg_one_pow_div_add_choose_fib_even_eq_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    let δ : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1
    ∑ k ∈ Finset.Icc 0 n, (-1 : K) ^ k / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K) *
      (Int.fib (2 * (k : ℤ) + δ) : K) = 0 := by
  intro δ
  have hfib := sum_choose_add_fib_even_eq (K := K) hn δ
  have hrhs : (if n % 5 = 0 then (Int.fib δ : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (δ - 1) : K) / 2
      else -(Int.fib (δ + 1) : K) / 2) = 0 := by
    dsimp [δ]; by_cases h0 : n % 5 = 0; · simp [h0]
    by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;> simp [h0, h14]
  rw [hrhs] at hfib
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale := congrArg (((-1 : K) ^ n / (n : K)) * ·) hfib
  rw [mul_zero, Finset.mul_sum] at hscale
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans hscale
  obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
  have hsign : (-1 : K) ^ n * (-1 : K) ^ (n - k) = (-1 : K) ^ k := by
    rw [show (-1 : K) ^ n = (-1 : K) ^ (n - k) * (-1 : K) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkn], mul_right_comm, ← mul_pow]; norm_num
  calc
    (-1 : K) ^ k / ((n : K) + (k : K)) * ((n + k).choose (n - k) : K) *
        (Int.fib (2 * (k : ℤ) + δ) : K)
      = ((-1 : K) ^ n * (-1 : K) ^ (n - k)) * ((1 / (n : K)) * (n : K)) /
          ((n : K) + (k : K)) * ((n + k).choose (n - k) : K) *
          (Int.fib (2 * (k : ℤ) + δ) : K) := by rw [hsign, one_div_mul_cancel hn0, mul_one]
    _ = (-1 : K) ^ n / (n : K) * ((-1 : K) ^ (n - k) * ((n : K) / ((n : K) + (k : K))) *
          ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) + δ) : K)) := by ring

/-! ### Second-kind Chebyshev $k / (n + k)$-weighted sums, remark identities, and corollaries -/

private lemma sum_mul_div_add_choose_goldenConj_even_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * Real.goldenConj ^ (2 * (k : ℤ) + t) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5) * Real.goldenConj ^ (t + 2) / 2
      else (-1 : ℝ) ^ (n / 5 + 1) * Real.goldenConj ^ (t + 1) / 2 := by
  have htrig := congrArg ((Real.goldenConj ^ (t + 2) / 4) * ·)
    (real_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul_div_sin hn sin_pi_div_five_ne_zero)
  rw [show Real.pi / 5 / 2 = Real.pi / 10 by ring, sin_pi_div_ten_eq_neg_goldenConj_div_two,
    Finset.mul_sum, mul_div_assoc 2,
    show (n : ℝ) * (Real.pi / 5) = ((n : ℤ) : ℝ) * Real.pi / 5 by
      rw [Int.cast_natCast, mul_div_assoc]] at htrig
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (htrig.trans ?_)
  · obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    have hpow : (4 : ℝ) ^ k * (-Real.goldenConj / 2) ^ (2 * k - 2) =
        4 * Real.goldenConj ^ (2 * k - 2) := by
      rw [show (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega],
        show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul (-Real.goldenConj / 2), mul_assoc (4 : ℝ),
        ← mul_pow, show (4 : ℝ) * (-Real.goldenConj / 2) ^ 2 = Real.goldenConj ^ 2 by ring,
        ← pow_mul]
    have hzpow : Real.goldenConj ^ (2 * (k : ℤ) + t) =
        Real.goldenConj ^ (2 * k - 2) * Real.goldenConj ^ (t + 2) := by
      rw [← zpow_natCast, ← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; omega
    have ht : (Real.goldenConj ^ (t + 2) / 4) *
        ((-1 : ℝ) ^ (k - 1) * (4 : ℝ) ^ k * (k : ℝ) / ((n + k : ℕ) : ℝ) *
          ((n + k).choose (n - k) : ℝ) * (-Real.goldenConj / 2) ^ (2 * k - 2)) =
        (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) * ((n + k).choose (n - k) : ℝ) *
          ((4 : ℝ) ^ k * (-Real.goldenConj / 2) ^ (2 * k - 2)) *
          (Real.goldenConj ^ (t + 2) / 4) := by rw [Nat.cast_add]; ring
    rw [ht, hpow, hzpow]; ring
  · rw [sin_intCast_mul_pi_div_five_div_sin,
      show (n : ℤ) / 5 = ((n / 5 : ℕ) : ℤ) by omega, zpow_natCast]
    by_cases h0 : n % 5 = 0
    · have hz0 : (n : ℤ) % 5 = 0 := by omega
      simp [h0, hz0]
    · have hz0 : (n : ℤ) % 5 ≠ 0 := by omega
      by_cases h14 : n % 5 = 1 ∨ n % 5 = 4
      · have hz14 : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
        simp only [h0, hz0, h14, hz14, ↓reduceIte]; ring
      · have hz14 : ¬((n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4) := by omega
        simp only [h0, hz0, h14, hz14, ↓reduceIte, pow_succ]
        have hαβ : Real.goldenRatio * Real.goldenConj ^ (t + 2) = -Real.goldenConj ^ (t + 1) := by
          have h := neg_goldenRatio_mul_goldenConj_zpow (t + 2)
          rw [show t + 2 - 1 = t + 1 by omega] at h; linarith
        calc
          Real.goldenConj ^ (t + 2) / 4 * (2 * ((-1 : ℝ) ^ (n / 5) * Real.goldenRatio))
            = (-1 : ℝ) ^ (n / 5) * (Real.goldenRatio * Real.goldenConj ^ (t + 2)) / 2 := by ring
          _ = (-1 : ℝ) ^ (n / 5) * -1 * Real.goldenConj ^ (t + 1) / 2 := by rw [hαβ]; ring

private lemma sum_mul_div_add_lucas_and_fib {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k - 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.lucas (2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : K) ^ (n / 5) * (Int.lucas (t + 2) : K) / 2
      else (-1 : K) ^ (n / 5 + 1) * (Int.lucas (t + 1) : K) / 2) ∧
    (∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k - 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : K) ^ (n / 5) * (Int.fib (t + 2) : K) / 2
      else (-1 : K) ^ (n / 5 + 1) * (Int.fib (t + 1) : K) / 2) := by
  let w : ℕ → ℚ := fun k ↦
    (-1 : ℚ) ^ (k - 1) * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ)
  have hreal : ∑ k ∈ Finset.Icc 1 n, (w k : ℝ) * Real.goldenConj ^ (2 * (k : ℤ) + t) =
      if n % 5 = 0 then ((0 : ℚ) : ℝ) * Real.goldenConj ^ 0
      else if n % 5 = 1 ∨ n % 5 = 4 then
        (((-1 : ℚ) ^ (n / 5) / 2 : ℚ) : ℝ) * Real.goldenConj ^ (t + 2)
      else (((-1 : ℚ) ^ (n / 5 + 1) / 2 : ℚ) : ℝ) * Real.goldenConj ^ (t + 1) := by
    simp only [w, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_add]
    rw [sum_mul_div_add_choose_goldenConj_even_zpow hn t]; push_cast
    by_cases h0 : n % 5 = 0; · simp [h0]
    by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;> (simp only [h0, h14, ↓reduceIte]; ring)
  obtain ⟨hL, hF⟩ := field_lucas_fib_mod_five_three_of_goldenConj (K := K) n (Finset.Icc 1 n) w
    (fun k ↦ 2 * (k : ℤ) + t) 0 ((-1) ^ (n / 5) / 2) ((-1) ^ (n / 5 + 1) / 2) 0 (t + 2) (t + 1)
    hreal
  simp only [w, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_add] at hL hF
  refine ⟨hL.trans ?_, hF.trans ?_⟩ <;>
    (push_cast; by_cases h0 : n % 5 = 0; · simp [h0]
     by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;> (simp only [h0, h14, ↓reduceIte]; ring))

/-- Closed-form modulo-5 evaluation of the second-kind Chebyshev Lucas binomial sum
$\sum_{k = 1}^n (-1)^{k - 1} \frac{k}{n + k} \binom{n + k}{n - k} L_{2k + t}$ over any field of
characteristic zero, for every integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_mul_div_add_choose_lucas_even_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k - 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.lucas (2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : K) ^ (n / 5) * (Int.lucas (t + 2) : K) / 2
      else (-1 : K) ^ (n / 5 + 1) * (Int.lucas (t + 1) : K) / 2 :=
  (sum_mul_div_add_lucas_and_fib hn t).1

/-- Closed-form modulo-5 evaluation of the second-kind Chebyshev Fibonacci binomial sum
$\sum_{k = 1}^n (-1)^{k - 1} \frac{k}{n + k} \binom{n + k}{n - k} F_{2k + t}$ over any field of
characteristic zero, for every integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_mul_div_add_choose_fib_even_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k - 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : K) ^ (n / 5) * (Int.fib (t + 2) : K) / 2
      else (-1 : K) ^ (n / 5 + 1) * (Int.fib (t + 1) : K) / 2 :=
  (sum_mul_div_add_lucas_and_fib hn t).2


/-- Real golden-ratio and golden-conjugate expansion of
$2 \sum_{k = 1}^n (-1)^{k - 1} \frac{k}{n + k} \binom{n + k}{n - k} L_{2k - 1 + t}$ according to
$n \bmod 5$, corresponding to the half-angle cosine derivation at $2\pi / 5$ and $6\pi / 5$. -/
theorem two_mul_sum_mul_div_add_choose_lucas_odd_add_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (2 * (k : ℤ) - 1 + t) : ℝ) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5) *
        (Real.goldenRatio ^ (t + 1) - Real.goldenConj ^ (t - 3) + 3 * Real.goldenConj ^ (t - 1))
      else (-1 : ℝ) ^ (n / 5) *
        (-Real.goldenRatio ^ t + Real.goldenConj ^ (t + 4) - 3 * Real.goldenConj ^ (t + 2)) := by
  have hsum : (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (2 * (k : ℤ) - 1 + t) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (2 * (k : ℤ) + (t - 1)) : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [show 2 * (k : ℤ) - 1 + t = 2 * (k : ℤ) + (t - 1) by omega]
  rw [hsum, sum_mul_div_add_choose_lucas_even_eq (K := ℝ) hn (t - 1),
    show t - 1 + 2 = t + 1 by omega, show t - 1 + 1 = t by omega]
  by_cases h0 : n % 5 = 0; · simp [h0]
  by_cases h14 : n % 5 = 1 ∨ n % 5 = 4
  · simp only [h0, h14, ↓reduceIte, coe_lucas_eq]
    rw [← goldenConj_zpow_sub_three_add_three_mul]; ring
  · simp only [h0, h14, ↓reduceIte, coe_lucas_eq, pow_succ]
    rw [add_sub_assoc, goldenConj_zpow_add_four_sub_three_mul]; ring

/-- Real golden-ratio and golden-conjugate expansion of
$2\sqrt{5} \sum_{k = 1}^n (-1)^{k - 1} \frac{k}{n + k} \binom{n + k}{n - k} F_{2k - 1 + t}$
according to $n \bmod 5$, corresponding to the half-angle cosine derivation at $2\pi / 5$ and
$6\pi / 5$. -/
theorem two_mul_sqrt_five_mul_sum_mul_div_add_choose_fib_odd_add_eq {n : ℕ} (hn : 1 ≤ n)
    (t : ℤ) :
    2 * Real.sqrt 5 * ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (2 * (k : ℤ) - 1 + t) : ℝ) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5) *
        (Real.goldenRatio ^ (t + 1) + Real.goldenConj ^ (t - 3) - 3 * Real.goldenConj ^ (t - 1))
      else (-1 : ℝ) ^ (n / 5) *
        (-Real.goldenRatio ^ t - Real.goldenConj ^ (t + 4) + 3 * Real.goldenConj ^ (t + 2)) := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsum : (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (2 * (k : ℤ) - 1 + t) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (2 * (k : ℤ) + (t - 1)) : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [show 2 * (k : ℤ) - 1 + t = 2 * (k : ℤ) + (t - 1) by omega]
  rw [hsum, sum_mul_div_add_choose_fib_even_eq (K := ℝ) hn (t - 1),
    show t - 1 + 2 = t + 1 by omega, show t - 1 + 1 = t by omega]
  by_cases h0 : n % 5 = 0; · simp [h0]
  by_cases h14 : n % 5 = 1 ∨ n % 5 = 4
  · simp only [h0, h14, ↓reduceIte, Real.coe_intFib_eq]
    have hdiv : 2 * Real.sqrt 5 * ((-1 : ℝ) ^ (n / 5) *
        ((Real.goldenRatio ^ (t + 1) - Real.goldenConj ^ (t + 1)) / Real.sqrt 5) / 2) =
        (-1 : ℝ) ^ (n / 5) * (Real.goldenRatio ^ (t + 1) - Real.goldenConj ^ (t + 1)) := by
      field_simp [h5]
    rw [hdiv, ← goldenConj_zpow_sub_three_add_three_mul]; ring
  · simp only [h0, h14, ↓reduceIte, Real.coe_intFib_eq, pow_succ]
    have hdiv : 2 * Real.sqrt 5 * ((-1 : ℝ) ^ (n / 5) * -1 *
        ((Real.goldenRatio ^ t - Real.goldenConj ^ t) / Real.sqrt 5) / 2) =
        (-1 : ℝ) ^ (n / 5) * (-Real.goldenRatio ^ t - (-Real.goldenConj ^ t)) := by
      field_simp [h5]; ring
    rw [hdiv, ← goldenConj_zpow_add_four_sub_three_mul]; ring


/-- Vanishing specialization of the second-kind Chebyshev Fibonacci binomial sum over any field of
characteristic zero for $n \ge 1$, with $\delta = 2$ when $n \equiv 1, 4 \pmod{5}$ and
$\delta = 1$ otherwise. -/
theorem sum_neg_one_pow_mul_div_add_choose_fib_even_sub_eq_zero {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    let δ : ℤ := if n % 5 = 1 ∨ n % 5 = 4 then 2 else 1
    ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ k * ((k : K) / ((n : K) + (k : K))) *
      ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) - δ) : K) = 0 := by
  intro δ
  have hfib := sum_mul_div_add_choose_fib_even_eq (K := K) hn (-δ)
  have hrhs : (if n % 5 = 0 then (0 : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : K) ^ (n / 5) * (Int.fib (-δ + 2) : K) / 2
      else (-1 : K) ^ (n / 5 + 1) * (Int.fib (-δ + 1) : K) / 2) = 0 := by
    dsimp [δ]; by_cases h0 : n % 5 = 0; · simp [h0]
    by_cases h14 : n % 5 = 1 ∨ n % 5 = 4 <;> simp [h0, h14]
  rw [hrhs] at hfib
  have hneg := congrArg Neg.neg hfib
  rw [neg_zero, ← Finset.sum_neg_distrib] at hneg
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans hneg
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hs : (-1 : K) ^ k = -(-1 : K) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [hs, sub_eq_add_neg]; ring

/-- When $n \equiv 0 \pmod{5}$, the shifted second-kind Chebyshev Fibonacci binomial sum
$\sum_{k = 1}^n (-1)^k \frac{k}{n + k} \binom{n + k}{n - k} F_{2k - \delta}$ vanishes for every
integer shift $\delta \in \mathbb{Z}$. -/
theorem sum_mul_div_add_choose_fib_even_sub_eq_zero_of_mod_five
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (hmod : n % 5 = 0) (δ : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ k * ((k : K) / ((n : K) + (k : K))) *
      ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) - δ) : K) = 0 := by
  have hfib := sum_mul_div_add_choose_fib_even_eq (K := K) hn (-δ)
  rw [ite_eq_left hmod] at hfib
  have hneg := congrArg Neg.neg hfib
  rw [neg_zero, ← Finset.sum_neg_distrib] at hneg
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans hneg
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hs : (-1 : K) ^ k = -(-1 : K) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [hs, sub_eq_add_neg]; ring

private lemma sum_choose_sub_goldenRatio_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) *
        Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5) * Real.goldenRatio ^ (t + 1)
      else (-1 : ℝ) ^ (n / 5) * Real.goldenRatio ^ (t + 2) := by
  have htrig := congrArg (Real.goldenRatio ^ (t + 1) * ·)
    (sum_cos_eq_sin_mul_div_sin hn sin_pi_div_five_ne_zero)
  rw [cos_pi_div_five_eq_goldenRatio_div_two, range_succ_eq_Icc_zero, Finset.mul_sum,
    show Real.sin ((n : ℝ) * (Real.pi / 5)) / Real.sin (Real.pi / 5) =
      Real.sin (((n : ℤ) : ℝ) * Real.pi / 5) / Real.sin (Real.pi / 5) by
        rw [Int.cast_natCast, mul_div_assoc]] at htrig
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (htrig.trans ?_)
  · obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    have hpow : (2 : ℝ) ^ (n - 2 * k - 1) * (Real.goldenRatio / 2) ^ (n - 2 * k - 1) =
        Real.goldenRatio ^ (n - 2 * k - 1) := by
      rw [← mul_pow, show (2 : ℝ) * (Real.goldenRatio / 2) = Real.goldenRatio by ring]
    have hzpow : Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
        Real.goldenRatio ^ (n - 2 * k - 1) * Real.goldenRatio ^ (t + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; omega
    have ht : Real.goldenRatio ^ (t + 1) *
        ((-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k - 1) *
          (Real.goldenRatio / 2) ^ (n - 2 * k - 1)) =
        (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) *
          ((2 : ℝ) ^ (n - 2 * k - 1) * (Real.goldenRatio / 2) ^ (n - 2 * k - 1)) *
          Real.goldenRatio ^ (t + 1) := by ring
    rw [ht, hpow, hzpow]; ring
  · rw [sin_intCast_mul_pi_div_five_div_sin,
      show (n : ℤ) / 5 = ((n / 5 : ℕ) : ℤ) by omega, zpow_natCast]
    by_cases h0 : n % 5 = 0; · have hz0 : (n : ℤ) % 5 = 0 := by omega
                               simp [h0, hz0]
    have hz0 : (n : ℤ) % 5 ≠ 0 := by omega
    by_cases h14 : n % 5 = 1 ∨ n % 5 = 4
    · have hz14 : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
      simp only [h0, hz0, h14, hz14, ↓reduceIte]; ring
    · have hz14 : ¬((n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4) := by omega
      simp only [h0, hz0, h14, hz14, ↓reduceIte]
      calc
        Real.goldenRatio ^ (t + 1) * ((-1 : ℝ) ^ (n / 5) * Real.goldenRatio)
          = (-1 : ℝ) ^ (n / 5) * (Real.goldenRatio * Real.goldenRatio ^ (t + 1)) := by ring
        _ = (-1 : ℝ) ^ (n / 5) * Real.goldenRatio ^ (t + 2) := by
            rw [goldenRatio_mul_goldenRatio_zpow, show t + 1 + 1 = t + 2 by omega]

private lemma sum_choose_sub_branch {K : Type*} [Field K] [CharZero K] (n : ℕ) (t : ℤ)
    (d : ℚ) (m : ℤ)
    (h : ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : ℝ) ^ k * ((n - k - 1).choose k : ℝ) *
        Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) = (d : ℝ) * Real.goldenRatio ^ m) :
    (∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : K) ^ k * ((n - k - 1).choose k : K) *
        (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : K) = (d : K) * (Int.lucas m : K)) ∧
    (∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : K) ^ k * ((n - k - 1).choose k : K) *
        (Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : K) = (d : K) * (Int.fib m : K)) := by
  let w : ℕ → ℚ := fun k ↦ (-1 : ℚ) ^ k * ((n - k - 1).choose k : ℚ)
  obtain ⟨hL, hF⟩ := field_lucas_fib_of_sum_goldenRatio_eq (K := K)
    (Finset.Icc 0 ((n - 1) / 2)) w (fun k ↦ (n : ℤ) - 2 * (k : ℤ) + t) d m (by simpa [w] using h)
  exact ⟨by simpa [w] using hL, by simpa [w] using hF⟩

private lemma sum_Icc_one_sign_shift_add_one {K : Type*} [Field K] (n : ℕ) (g : ℤ → K) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k + 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * g (2 * (k : ℤ) - 1 + t) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k - 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * g (2 * (k : ℤ) + (t - 1)) := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hs : (-1 : K) ^ (k + 1) = (-1 : K) ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num
  rw [hs, show 2 * (k : ℤ) - 1 + t = 2 * (k : ℤ) + (t - 1) by omega]

private lemma sum_Icc_one_sign_shift_self {K : Type*} [Field K] (n : ℕ) (g : ℤ → K) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ k * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * g (2 * (k : ℤ) + 1 + t) =
      -(∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k - 1) * ((k : K) / ((n : K) + (k : K))) *
          ((n + k).choose (n - k) : K) * g (2 * (k : ℤ) + (t + 1))) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hs : (-1 : K) ^ k = -(-1 : K) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [hs, show 2 * (k : ℤ) + 1 + t = 2 * (k : ℤ) + (t + 1) by omega]; ring

/-- For $n \ge 1$ with $n \equiv 0 \pmod{5}$ and any $t \in \mathbb{Z}$, the alternating binomial
Lucas sum $\sum_{k = 0}^{\lfloor (n - 1) / 2 \rfloor} (-1)^k \binom{n - k - 1}{k} L_{n - 2k + t}$
equals $2 \sum_{k = 1}^n (-1)^{k - 1} \frac{k}{n + k} \binom{n + k}{n - k} L_{2k + t}$ over any
characteristic-zero field. -/
theorem sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (h5 : n % 5 = 0) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : K) ^ k * ((n - k - 1).choose k : K) *
        (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      2 * ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k - 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.lucas (2 * (k : ℤ) + t) : K) := by
  have hlhs := (sum_choose_sub_branch (K := K) n t 0 0
    (by simpa [h5] using sum_choose_sub_goldenRatio_zpow hn t)).1
  rw [hlhs, sum_mul_div_add_choose_lucas_even_eq hn t, h5]; simp

/-- For $n \ge 1$ with $n \equiv 0 \pmod{5}$ and any $t \in \mathbb{Z}$, the alternating binomial
Fibonacci sum
$\sum_{k = 0}^{\lfloor (n - 1) / 2 \rfloor} (-1)^k \binom{n - k - 1}{k} F_{n - 2k + t}$ equals
$2 \sum_{k = 1}^n (-1)^{k - 1} \frac{k}{n + k} \binom{n + k}{n - k} F_{2k + t}$ over any
characteristic-zero field. -/
theorem sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (h5 : n % 5 = 0) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : K) ^ k * ((n - k - 1).choose k : K) *
        (Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      2 * ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k - 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) + t) : K) := by
  have hlhs := (sum_choose_sub_branch (K := K) n t 0 0
    (by simpa [h5] using sum_choose_sub_goldenRatio_zpow hn t)).2
  rw [hlhs, sum_mul_div_add_choose_fib_even_eq hn t, h5]; simp

/-- For $n \ge 1$ with $n \equiv 1$ or $4 \pmod{5}$ and any $t \in \mathbb{Z}$, the alternating
binomial Lucas sum
$\sum_{k = 0}^{\lfloor (n - 1) / 2 \rfloor} (-1)^k \binom{n - k - 1}{k} L_{n - 2k + t}$ equals
$2 \sum_{k = 1}^n (-1)^{k + 1} \frac{k}{n + k} \binom{n + k}{n - k} L_{2k - 1 + t}$ over any
characteristic-zero field. -/
theorem sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_one_or_four {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 1 ≤ n) (h5 : n % 5 = 1 ∨ n % 5 = 4) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : K) ^ k * ((n - k - 1).choose k : K) *
        (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      2 * ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k + 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.lucas (2 * (k : ℤ) - 1 + t) : K) := by
  have hne0 : n % 5 ≠ 0 := by omega
  have hlhs := (sum_choose_sub_branch (K := K) n t ((-1 : ℚ) ^ (n / 5)) (t + 1)
    (by simpa [hne0, h5] using sum_choose_sub_goldenRatio_zpow hn t)).1
  rw [hlhs, sum_Icc_one_sign_shift_add_one n (fun r ↦ (Int.lucas r : K)) t,
    sum_mul_div_add_choose_lucas_even_eq hn (t - 1), show t - 1 + 2 = t + 1 by omega]
  simp only [hne0, h5, ↓reduceIte]; push_cast; ring

/-- For $n \ge 1$ with $n \equiv 1$ or $4 \pmod{5}$ and any $t \in \mathbb{Z}$, the alternating
binomial Fibonacci sum
$\sum_{k = 0}^{\lfloor (n - 1) / 2 \rfloor} (-1)^k \binom{n - k - 1}{k} F_{n - 2k + t}$ equals
$2 \sum_{k = 1}^n (-1)^{k + 1} \frac{k}{n + k} \binom{n + k}{n - k} F_{2k - 1 + t}$ over any
characteristic-zero field. -/
theorem sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_one_or_four {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 1 ≤ n) (h5 : n % 5 = 1 ∨ n % 5 = 4) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : K) ^ k * ((n - k - 1).choose k : K) *
        (Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      2 * ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ (k + 1) * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) - 1 + t) : K) := by
  have hne0 : n % 5 ≠ 0 := by omega
  have hlhs := (sum_choose_sub_branch (K := K) n t ((-1 : ℚ) ^ (n / 5)) (t + 1)
    (by simpa [hne0, h5] using sum_choose_sub_goldenRatio_zpow hn t)).2
  rw [hlhs, sum_Icc_one_sign_shift_add_one n (fun r ↦ (Int.fib r : K)) t,
    sum_mul_div_add_choose_fib_even_eq hn (t - 1), show t - 1 + 2 = t + 1 by omega]
  simp only [hne0, h5, ↓reduceIte]; push_cast; ring

/-- For $n \ge 1$ with $n \equiv 2$ or $3 \pmod{5}$ and any $t \in \mathbb{Z}$, the alternating
binomial Lucas sum
$\sum_{k = 0}^{\lfloor (n - 1) / 2 \rfloor} (-1)^k \binom{n - k - 1}{k} L_{n - 2k + t}$ equals
$2 \sum_{k = 1}^n (-1)^k \frac{k}{n + k} \binom{n + k}{n - k} L_{2k + 1 + t}$ over any
characteristic-zero field. -/
theorem sum_choose_lucas_eq_two_mul_sum_of_mod_five_eq_two_or_three {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 1 ≤ n) (h5 : n % 5 = 2 ∨ n % 5 = 3) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : K) ^ k * ((n - k - 1).choose k : K) *
        (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      2 * ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ k * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.lucas (2 * (k : ℤ) + 1 + t) : K) := by
  have hne0 : n % 5 ≠ 0 := by omega
  have hne14 : ¬(n % 5 = 1 ∨ n % 5 = 4) := by omega
  have hlhs := (sum_choose_sub_branch (K := K) n t ((-1 : ℚ) ^ (n / 5)) (t + 2)
    (by simpa [hne0, hne14] using sum_choose_sub_goldenRatio_zpow hn t)).1
  rw [hlhs, sum_Icc_one_sign_shift_self n (fun r ↦ (Int.lucas r : K)) t,
    sum_mul_div_add_choose_lucas_even_eq hn (t + 1), show t + 1 + 1 = t + 2 by omega]
  simp only [hne0, hne14, ↓reduceIte, pow_succ]; push_cast; ring

/-- For $n \ge 1$ with $n \equiv 2$ or $3 \pmod{5}$ and any $t \in \mathbb{Z}$, the alternating
binomial Fibonacci sum
$\sum_{k = 0}^{\lfloor (n - 1) / 2 \rfloor} (-1)^k \binom{n - k - 1}{k} F_{n - 2k + t}$ equals
$2 \sum_{k = 1}^n (-1)^k \frac{k}{n + k} \binom{n + k}{n - k} F_{2k + 1 + t}$ over any
characteristic-zero field. -/
theorem sum_choose_fib_eq_two_mul_sum_of_mod_five_eq_two_or_three {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 1 ≤ n) (h5 : n % 5 = 2 ∨ n % 5 = 3) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 ((n - 1) / 2), (-1 : K) ^ k * ((n - k - 1).choose k : K) *
        (Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      2 * ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ k * ((k : K) / ((n : K) + (k : K))) *
        ((n + k).choose (n - k) : K) * (Int.fib (2 * (k : ℤ) + 1 + t) : K) := by
  have hne0 : n % 5 ≠ 0 := by omega
  have hne14 : ¬(n % 5 = 1 ∨ n % 5 = 4) := by omega
  have hlhs := (sum_choose_sub_branch (K := K) n t ((-1 : ℚ) ^ (n / 5)) (t + 2)
    (by simpa [hne0, hne14] using sum_choose_sub_goldenRatio_zpow hn t)).2
  rw [hlhs, sum_Icc_one_sign_shift_self n (fun r ↦ (Int.fib r : K)) t,
    sum_mul_div_add_choose_fib_even_eq hn (t + 1), show t + 1 + 1 = t + 2 by omega]
  simp only [hne0, hne14, ↓reduceIte, pow_succ]; push_cast; ring

/-! ### Unweighted $\binom{n + k}{n - k}$ even-subscript sums over $\mathbb{Z}$ -/

private lemma sum_neg_one_pow_choose_add_goldenRatio_even_zpow (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n, (-1 : ℝ) ^ (n - k) * ((n + k).choose (n - k) : ℝ) *
        Real.goldenRatio ^ (2 * (k : ℤ) + t) =
      if n % 5 = 0 then Real.goldenRatio ^ t
      else if n % 5 = 1 then Real.goldenRatio ^ (t + 1)
      else if n % 5 = 2 then 0
      else if n % 5 = 3 then -Real.goldenRatio ^ (t + 1)
      else -Real.goldenRatio ^ t := by
  have htrig := congrArg (Real.goldenRatio ^ t * ·)
    (real_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul_div_sin n
      sin_pi_div_five_ne_zero)
  rw [cos_pi_div_five_eq_goldenRatio_div_two, range_succ_eq_Icc_zero, Finset.mul_sum,
    show Real.sin ((2 * (n : ℝ) + 1) * (Real.pi / 5)) / Real.sin (Real.pi / 5) =
      Real.sin (((2 * (n : ℤ) + 1 : ℤ) : ℝ) * Real.pi / 5) / Real.sin (Real.pi / 5) by
        congr 2; push_cast; ring] at htrig
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (htrig.trans ?_)
  · have hpow : (4 : ℝ) ^ k * (Real.goldenRatio / 2) ^ (2 * k) = Real.goldenRatio ^ (2 * k) := by
      rw [pow_mul (Real.goldenRatio / 2), ← mul_pow,
        show (4 : ℝ) * (Real.goldenRatio / 2) ^ 2 = Real.goldenRatio ^ 2 by ring, ← pow_mul]
    have hzpow : Real.goldenRatio ^ (2 * (k : ℤ) + t) =
        Real.goldenRatio ^ (2 * k) * Real.goldenRatio ^ t := by
      rw [zpow_add₀ Real.goldenRatio_ne_zero,
        show (2 * (k : ℤ) : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    have ht : Real.goldenRatio ^ t *
        ((-1 : ℝ) ^ (n - k) * (4 : ℝ) ^ k * ((n + k).choose (n - k) : ℝ) *
          (Real.goldenRatio / 2) ^ (2 * k)) =
        (-1 : ℝ) ^ (n - k) * ((n + k).choose (n - k) : ℝ) *
          ((4 : ℝ) ^ k * (Real.goldenRatio / 2) ^ (2 * k)) * Real.goldenRatio ^ t := by ring
    rw [ht, hpow, hzpow]; ring
  · rw [sin_two_mul_add_one_mul_pi_div_five_div_sin]
    split_ifs
    all_goals try omega
    · exact mul_one _
    · rw [mul_comm, goldenRatio_mul_goldenRatio_zpow]
    · exact mul_zero _
    · rw [mul_neg, mul_comm, goldenRatio_mul_goldenRatio_zpow]
    · rw [mul_neg, mul_one]

private lemma sum_neg_one_pow_choose_add_int_branch (n : ℕ) (t d m : ℤ)
    (h : ∑ k ∈ Finset.Icc 0 n, (-1 : ℝ) ^ (n - k) * ((n + k).choose (n - k) : ℝ) *
        Real.goldenRatio ^ (2 * (k : ℤ) + t) = (d : ℝ) * Real.goldenRatio ^ m) :
    (∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) *
        Int.lucas (2 * (k : ℤ) + t) = d * Int.lucas m) ∧
    (∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) *
        Int.fib (2 * (k : ℤ) + t) = d * Int.fib m) := by
  let w : ℕ → ℚ := fun k ↦ (-1 : ℚ) ^ (n - k) * ((n + k).choose (n - k) : ℚ)
  obtain ⟨hL, hF⟩ := field_lucas_fib_of_sum_goldenRatio_eq (K := ℚ) (Finset.Icc 0 n) w
    (fun k ↦ 2 * (k : ℤ) + t) (d : ℚ) m (by simpa [w] using h)
  exact ⟨Int.cast_injective (α := ℚ) (by simpa [w] using hL),
    Int.cast_injective (α := ℚ) (by simpa [w] using hF)⟩

private lemma sum_neg_one_pow_choose_add_lucas_and_fib (n : ℕ) (t : ℤ) :
    (∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) *
        Int.lucas (2 * (k : ℤ) + t) =
      if n % 5 = 0 then Int.lucas t else if n % 5 = 1 then Int.lucas (t + 1)
      else if n % 5 = 2 then 0 else if n % 5 = 3 then -Int.lucas (t + 1) else -Int.lucas t) ∧
    (∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) *
        Int.fib (2 * (k : ℤ) + t) =
      if n % 5 = 0 then Int.fib t else if n % 5 = 1 then Int.fib (t + 1)
      else if n % 5 = 2 then 0 else if n % 5 = 3 then -Int.fib (t + 1) else -Int.fib t) := by
  have hreal := sum_neg_one_pow_choose_add_goldenRatio_even_zpow n t
  split_ifs with h0 h1 h2 h3
  · simp only [h0, ↓reduceIte] at hreal
    simpa using sum_neg_one_pow_choose_add_int_branch n t 1 t (by simpa using hreal)
  · simp only [h1, ↓reduceIte] at hreal
    simpa using sum_neg_one_pow_choose_add_int_branch n t 1 (t + 1) (by simpa using hreal)
  · simp only [h2, ↓reduceIte] at hreal
    simpa using sum_neg_one_pow_choose_add_int_branch n t 0 0 (by simp [hreal])
  · simp only [h3, ↓reduceIte] at hreal
    simpa using sum_neg_one_pow_choose_add_int_branch n t (-1) (t + 1) (by simpa using hreal)
  · simp only [h0, h1, h2, h3, ↓reduceIte] at hreal
    simpa using sum_neg_one_pow_choose_add_int_branch n t (-1) t (by simpa using hreal)

/-- Closed-form modulo-5 evaluation of the alternating binomial Lucas sum
$\sum_{k = 0}^n (-1)^{n - k} \binom{n + k}{n - k} L_{2k + t}$ over $\mathbb{Z}$, valid for every
nonnegative integer $n$ and every integer $t$. -/
theorem sum_neg_one_pow_choose_add_lucas_eq (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) *
        Int.lucas (2 * (k : ℤ) + t) =
      if n % 5 = 0 then Int.lucas t
      else if n % 5 = 1 then Int.lucas (t + 1)
      else if n % 5 = 2 then 0
      else if n % 5 = 3 then -Int.lucas (t + 1)
      else -Int.lucas t :=
  (sum_neg_one_pow_choose_add_lucas_and_fib n t).1

/-- Closed-form modulo-5 evaluation of the alternating binomial Fibonacci sum
$\sum_{k = 0}^n (-1)^{n - k} \binom{n + k}{n - k} F_{2k + t}$ over $\mathbb{Z}$, valid for every
nonnegative integer $n$ and every integer $t$. -/
theorem sum_neg_one_pow_choose_add_fib_eq (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ (n - k) * ((n + k).choose (n - k) : ℤ) *
        Int.fib (2 * (k : ℤ) + t) =
      if n % 5 = 0 then Int.fib t
      else if n % 5 = 1 then Int.fib (t + 1)
      else if n % 5 = 2 then 0
      else if n % 5 = 3 then -Int.fib (t + 1)
      else -Int.fib t :=
  (sum_neg_one_pow_choose_add_lucas_and_fib n t).2

end Papers.arxiv_2311_07610
