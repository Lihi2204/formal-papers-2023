module

/- Source paper attribution (adapted work):
   Adapted from: Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery,
   and Joshua Zelinsky, "On 2-Near Perfect Numbers", arXiv:2310.01305 (v3),
   https://arxiv.org/abs/2310.01305v3. Copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.NearPerfect

/-!
# Classification of $2$-Near Perfect Numbers of the Form $2^k p$

This module formalizes Section 1 (introductory definitions and Pollack–Shevelev's three infinite
families of $1$-near-perfect numbers) and Section 2 (classification of $2$-near-perfect numbers of
the form $2^k p$ for a prime $p$) of Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery,
and Joshua Zelinsky, *On 2-Near Perfect Numbers* (`arXiv:2310.01305v3`), in Lean with standard
axioms.

## Main declarations

- **Section 1 background predicates and bridges**:
  - Multiply-perfect numbers: `IsMultiplyPerfectWith`, `isMultiplyPerfectWith_def`,
    `isMultiplyPerfectWith_iff`, `IsMultiplyPerfect`, `isMultiplyPerfect_def`,
    `isMultiplyPerfect_iff`, `isMultiplyPerfect_iff_exists`,
    `Perfect.isMultiplyPerfectWith_two`, `isMultiplyPerfectWith_two_iff_perfect`,
    `Perfect.isMultiplyPerfect`, `isMultiplyPerfectWith_three_one_hundred_twenty`,
    `isMultiplyPerfect_one_hundred_twenty`, `not_isMultiplyPerfect_twelve`.
  - Quasiperfect numbers: `IsQuasiperfect`, `isQuasiperfect_def`,
    `isQuasiperfect_iff`, `isQuasiperfect_iff_isKNearPerfectWith_one`,
    `IsQuasiperfect.isKNearPerfect_one`.
  - Pollack–Shevelev $1$-near-perfect families: `pollack_shevelev_family_one`,
    `pollack_shevelev_family_two`, `pollack_shevelev_family_three`, and witness
    `isKNearPerfectWith_one_four_twelve`.
  - Prime-power $\sigma_1$ closed form in $\mathbb{N}$:
    `sigma_one_prime_pow_mul_pred`, `pred_dvd_pow_succ_sub_one_of_prime`,
    `sigma_one_prime_pow_eq_div_nat`, `sigma_one_two_pow_mul_odd_prime` (together with
    `ArithmeticFunction.isMultiplicative_sigma`, `ArithmeticFunction.sigma_one_apply_prime_pow`,
    and `Nat.sigma_one_prime_pow_eq_div_rat`).
- **Section 2 — $2$-near-perfect numbers of the form $2^k p$**:
  - Divisor-sum equation and parity: `IsTwoNearPerfectWith.ne_two_of_two_pow_mul`,
    `IsTwoNearPerfectWith.one_le_exp_of_two_pow_mul_prime`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_add_eq`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_eq_sub`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_int_eq`,
    `isTwoNearPerfectWith_two_pow_mul_odd_prime_iff_add_eq`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_even_iff_even`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_odd_iff_odd`.
  - Main classification, exact rational fraction forms, converse constructors, and equivalence:
    `isTwoNearPerfectWith_two_pow_mul_prime_classification`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_cases`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_case_three_eq_rat`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_case_four_eq_rat`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_mersenne`,
    `isTwoNearPerfectWith_two_pow_mul_mersenne`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_case_two`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_case_two_sub`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_case_three`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_case_three_div`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_case_three_rat`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_case_four`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_case_four_div`,
    `isTwoNearPerfectWith_two_pow_mul_prime_of_case_four_rat`,
    `isTwoNearPerfectWith_two_pow_mul_prime_iff`,
    `isTwoNearPerfect_two_pow_mul_prime_iff`.
  - Concrete intended-domain witnesses across all four families ($n = 12, 56, 40, 48, 352, 96$):
    `isTwoNearPerfectWith_two_sq_mul_three`,
    `isTwoNearPerfectWith_one_seven_fifty_six`, `isTwoNearPerfect_fifty_six`,
    `isTwoNearPerfectWith_two_eight_forty`, `isTwoNearPerfect_forty`,
    `isTwoNearPerfectWith_four_twenty_four_forty_eight`,
    `isTwoNearPerfectWith_sixteen_twelve_forty_eight`, `isTwoNearPerfect_forty_eight`,
    `isTwoNearPerfectWith_eight_forty_four_three_hundred_fifty_two`,
    `isTwoNearPerfect_three_hundred_fifty_two`,
    `isTwoNearPerfectWith_twelve_forty_eight_ninety_six`,
    `isTwoNearPerfect_ninety_six`.

## Source correspondence

- `arXiv:2310.01305v3`, Section 1 (Introduction):
  - Multiply-perfect and quasiperfect definitions and bridges (`main.tex:56, 62`):
    `IsMultiplyPerfectWith`, `IsMultiplyPerfect`, `isMultiplyPerfect_iff_exists`,
    `isMultiplyPerfectWith_two_iff_perfect`,
    `isMultiplyPerfectWith_three_one_hundred_twenty`,
    `IsQuasiperfect`, `isQuasiperfect_iff_isKNearPerfectWith_one` (alongside
    `Nat.IsKNearPerfectWith`, `Nat.IsKNearPerfect`, `Nat.isKNearPerfect_zero_iff_perfect`,
    `Nat.not_isKNearPerfect_seventy`, and `Nat.WeirdNumbersEvenConjecture` in
    `PaperLib.NumberTheory.ArithmeticFunction.NearPerfect`).
  - Pollack–Shevelev families (1)–(3) of $1$-near-perfect numbers (`main.tex:65–71`):
    `pollack_shevelev_family_one`, `pollack_shevelev_family_two`,
    `pollack_shevelev_family_three`, `isKNearPerfectWith_one_four_twelve`.
  - Lemma 3 (`main.tex:96–102`): `ArithmeticFunction.isMultiplicative_sigma`,
    `Nat.Coprime.sigma_one_mul`, `ArithmeticFunction.sigma_one_apply_prime_pow`,
    `Nat.sigma_one_prime_pow_eq_div_rat`, `sigma_one_prime_pow_mul_pred`,
    `pred_dvd_pow_succ_sub_one_of_prime`, `sigma_one_prime_pow_eq_div_nat`.
- `arXiv:2310.01305v3`, Section 2 (Proof of Theorem 1):
  - Equation (3) and divisor parity (`main.tex:123–126`):
    `IsTwoNearPerfectWith.two_pow_mul_prime_add_eq`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_eq_sub`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_int_eq`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_even_iff_even`.
  - Theorem 1 (`main.tex:83–90`):
    `isTwoNearPerfectWith_two_pow_mul_prime_classification`,
    `IsTwoNearPerfectWith.two_pow_mul_prime_cases`,
    `isTwoNearPerfectWith_two_pow_mul_prime_iff`,
    `isTwoNearPerfect_two_pow_mul_prime_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_01305

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ### Section 1: Multiply-Perfect and Quasiperfect Numbers -/

section BackgroundPredicates

/-- A natural number `n` is `m`-multiply-perfect if `0 < n` and `σ 1 n = m * n`. -/
@[expose] def IsMultiplyPerfectWith (m n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = m * n
deriving Decidable

theorem isMultiplyPerfectWith_def (m n : ℕ) :
    IsMultiplyPerfectWith m n = (0 < n ∧ σ 1 n = m * n) := rfl

@[grind =]
theorem isMultiplyPerfectWith_iff {m n : ℕ} :
    IsMultiplyPerfectWith m n ↔ 0 < n ∧ σ 1 n = m * n := Iff.rfl

/-- Positivity of an `m`-multiply-perfect number. -/
theorem IsMultiplyPerfectWith.pos {m n : ℕ} (h : IsMultiplyPerfectWith m n) : 0 < n := h.1

/-- Divisor-sum equation `σ 1 n = m * n` for an `m`-multiply-perfect number. -/
theorem IsMultiplyPerfectWith.sigma_one_eq {m n : ℕ} (h : IsMultiplyPerfectWith m n) :
    σ 1 n = m * n := h.2

/-- A natural number `n` is multiply-perfect if `0 < n` and `n ∣ σ 1 n`. -/
@[expose] def IsMultiplyPerfect (n : ℕ) : Prop :=
  0 < n ∧ n ∣ σ 1 n
deriving Decidable

theorem isMultiplyPerfect_def (n : ℕ) :
    IsMultiplyPerfect n = (0 < n ∧ n ∣ σ 1 n) := rfl

@[grind =]
theorem isMultiplyPerfect_iff {n : ℕ} :
    IsMultiplyPerfect n ↔ 0 < n ∧ n ∣ σ 1 n := Iff.rfl

/-- Positivity of a multiply-perfect number. -/
theorem IsMultiplyPerfect.pos {n : ℕ} (h : IsMultiplyPerfect n) : 0 < n := h.1

/-- Divisibility `n ∣ σ 1 n` for a multiply-perfect number. -/
theorem IsMultiplyPerfect.dvd_sigma_one {n : ℕ} (h : IsMultiplyPerfect n) : n ∣ σ 1 n := h.2

/-- A natural number `n` is multiply-perfect if and only if `IsMultiplyPerfectWith m n` holds for
some multiplier `m : ℕ`. -/
theorem isMultiplyPerfect_iff_exists {n : ℕ} :
    IsMultiplyPerfect n ↔ ∃ m : ℕ, IsMultiplyPerfectWith m n := by
  refine ⟨fun ⟨hpos, m, hm⟩ ↦ ⟨m, hpos, by rw [hm, mul_comm]⟩,
    fun ⟨m, hpos, hm⟩ ↦ ⟨hpos, m, by rw [hm, mul_comm]⟩⟩

/-- Every perfect number is `2`-multiply-perfect. -/
theorem Perfect.isMultiplyPerfectWith_two {n : ℕ} (h : n.Perfect) :
    IsMultiplyPerfectWith 2 n :=
  ⟨h.2, h.sigma_one_eq_two_mul⟩

/-- A natural number is `2`-multiply-perfect if and only if it is perfect. -/
theorem isMultiplyPerfectWith_two_iff_perfect {n : ℕ} :
    IsMultiplyPerfectWith 2 n ↔ n.Perfect := by
  refine ⟨fun ⟨hpos, hσ⟩ ↦ ?_, Perfect.isMultiplyPerfectWith_two⟩
  rw [ArithmeticFunction.sigma_one_apply] at hσ
  exact (perfect_iff_sum_divisors_eq_two_mul hpos).mpr hσ

/-- Every perfect number is multiply-perfect. -/
theorem Perfect.isMultiplyPerfect {n : ℕ} (h : n.Perfect) : IsMultiplyPerfect n :=
  isMultiplyPerfect_iff_exists.mpr ⟨2, Perfect.isMultiplyPerfectWith_two h⟩

/-- The number `120` is `3`-multiply-perfect (`σ 1 120 = 360 = 3 * 120`). -/
theorem isMultiplyPerfectWith_three_one_hundred_twenty : IsMultiplyPerfectWith 3 120 := by
  rw [isMultiplyPerfectWith_iff, ArithmeticFunction.sigma_one_apply]
  decide

/-- The number `120` is multiply-perfect. -/
theorem isMultiplyPerfect_one_hundred_twenty : IsMultiplyPerfect 120 :=
  isMultiplyPerfect_iff_exists.mpr ⟨3, isMultiplyPerfectWith_three_one_hundred_twenty⟩

/-- The `1`-near-perfect number `12` is not multiply-perfect (`σ 1 12 = 28`). -/
theorem not_isMultiplyPerfect_twelve : ¬ IsMultiplyPerfect 12 := by
  rw [isMultiplyPerfect_iff, ArithmeticFunction.sigma_one_apply]
  decide

/-- A natural number `n` is quasiperfect if `0 < n` and `σ 1 n = 2 * n + 1`. -/
@[expose] def IsQuasiperfect (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * n + 1
deriving Decidable

theorem isQuasiperfect_def (n : ℕ) :
    IsQuasiperfect n = (0 < n ∧ σ 1 n = 2 * n + 1) := rfl

@[grind =]
theorem isQuasiperfect_iff {n : ℕ} :
    IsQuasiperfect n ↔ 0 < n ∧ σ 1 n = 2 * n + 1 := Iff.rfl

/-- Positivity of a quasiperfect number. -/
theorem IsQuasiperfect.pos {n : ℕ} (h : IsQuasiperfect n) : 0 < n := h.1

/-- Divisor-sum equation `σ 1 n = 2 * n + 1` for a quasiperfect number. -/
theorem IsQuasiperfect.sigma_one_eq {n : ℕ} (h : IsQuasiperfect n) : σ 1 n = 2 * n + 1 := h.2

/-- A natural number is quasiperfect if and only if it is `1`-near-perfect with omitted divisor
`{1}`. -/
theorem isQuasiperfect_iff_isKNearPerfectWith_one {n : ℕ} :
    IsQuasiperfect n ↔ IsKNearPerfectWith 1 {1} n := by
  rw [isQuasiperfect_iff, isKNearPerfectWith_iff]
  refine ⟨fun ⟨hpos, hσ⟩ ↦ ⟨hpos, singleton_subset_iff.mpr (one_mem_divisors.mpr hpos.ne'),
    card_singleton 1, by rw [sum_singleton, hσ]⟩,
    fun ⟨hpos, _, _, hσ⟩ ↦ ⟨hpos, by rwa [sum_singleton] at hσ⟩⟩

/-- Every quasiperfect number is `1`-near-perfect. -/
theorem IsQuasiperfect.isKNearPerfect_one {n : ℕ} (h : IsQuasiperfect n) :
    IsKNearPerfect 1 n :=
  isKNearPerfect_iff.mpr ⟨{1}, isQuasiperfect_iff_isKNearPerfectWith_one.mp h⟩

end BackgroundPredicates

/-! ### Section 1: Pollack–Shevelev Families of $1$-Near-Perfect Numbers and $\sigma_1$ Formula -/

section PollackShevelevAndSigma

private lemma isKNearPerfectWith_one_two_pow_mul_odd_prime_pow {m e d q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : d ∈ (2 ^ m * q ^ e).divisors)
    (hσ : (2 ^ (m + 1) - 1) * ∑ i ∈ range (e + 1), q ^ i = 2 * (2 ^ m * q ^ e) + d) :
    IsKNearPerfectWith 1 {d} (2 ^ m * q ^ e) := by
  rw [isKNearPerfectWith_iff]
  refine ⟨mul_pos (pow_pos (by decide) m) (pow_pos hq.pos e),
    singleton_subset_iff.mpr hd, card_singleton d, ?_⟩
  rw [sigma_one_two_pow_mul_odd_prime_pow hq hq2 m e, sum_singleton, hσ]

private lemma mersenne_prime_ge_two_and_ne_two {p : ℕ} (hp : (2 ^ p - 1).Prime) :
    2 ≤ p ∧ 2 ^ p - 1 ≠ 2 ∧ 2 ^ p = (2 ^ p - 1) + 1 := by
  have hp2 : 2 ≤ p := by
    by_contra hlt
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> exact absurd hp (by decide)
  have h4 : 4 ≤ 2 ^ p :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp2
  exact ⟨hp2, by omega, by omega⟩

/-- Pollack–Shevelev's first family of `1`-near-perfect numbers: if `1 ≤ k`, `k < t`, and
`2 ^ t - 2 ^ k - 1` is prime, then `2 ^ (t - 1) * (2 ^ t - 2 ^ k - 1)` is `1`-near-perfect with
omitted divisor `{2 ^ k}`. -/
theorem pollack_shevelev_family_one {k t : ℕ} (hk : 1 ≤ k) (hkt : k < t)
    (hp : (2 ^ t - 2 ^ k - 1).Prime) :
    IsKNearPerfectWith 1 {2 ^ k} (2 ^ (t - 1) * (2 ^ t - 2 ^ k - 1)) := by
  set q := 2 ^ t - 2 ^ k - 1
  have hq_ge : 2 ≤ q := hp.two_le
  obtain ⟨u, hu⟩ : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
  obtain ⟨v, hv⟩ : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hqt : 2 ^ t = q + 2 ^ k + 1 := by omega
  have hq2 : q ≠ 2 := by omega
  have hd : 2 ^ k ∈ (2 ^ (t - 1) * q ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨k, by omega, 0, by omega, by simp⟩
  have h2t : 2 * 2 ^ (t - 1) = 2 ^ t := by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ t by omega), pow_succ']
  simpa only [pow_one] using isKNearPerfectWith_one_two_pow_mul_odd_prime_pow hp hq2 hd (by
    rw [Nat.sub_add_cancel (show 1 ≤ t by omega), sum_range_succ, sum_range_one, pow_zero, pow_one,
      ← mul_assoc, h2t, hqt]
    have : q + 2 ^ k + 1 - 1 = q + 2 ^ k := by omega
    rw [this]
    ring)

/-- Concrete `1`-near-perfect witness `n = 12` with omitted divisor `{4}`, recovered as the
`k = 2, t = 3` member of `pollack_shevelev_family_one`. -/
theorem isKNearPerfectWith_one_four_twelve : IsKNearPerfectWith 1 {4} 12 := by
  simpa using pollack_shevelev_family_one (k := 2) (t := 3) (by decide) (by decide) (by decide)

/-- Pollack–Shevelev's second family of `1`-near-perfect numbers: if `2 ^ p - 1` is a Mersenne
prime, then `2 ^ (2 * p - 1) * (2 ^ p - 1)` is `1`-near-perfect with omitted divisor
`{2 ^ p * (2 ^ p - 1)}`. -/
theorem pollack_shevelev_family_two {p : ℕ} (hp : (2 ^ p - 1).Prime) :
    IsKNearPerfectWith 1 {2 ^ p * (2 ^ p - 1)} (2 ^ (2 * p - 1) * (2 ^ p - 1)) := by
  obtain ⟨hp2, hq2, hqp⟩ := mersenne_prime_ge_two_and_ne_two hp
  set q := 2 ^ p - 1
  have hd : 2 ^ p * q ∈ (2 ^ (2 * p - 1) * q ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨p, by omega, 1, le_rfl, by simp⟩
  have h2p : 2 * 2 ^ (2 * p - 1) = 2 ^ (2 * p) := by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * p by omega), pow_succ']
  have hsq : 2 ^ (2 * p) = (q + 1) ^ 2 := by rw [mul_comm, pow_mul, hqp]
  simpa only [pow_one] using isKNearPerfectWith_one_two_pow_mul_odd_prime_pow hp hq2 hd (by
    rw [Nat.sub_add_cancel (show 1 ≤ 2 * p by omega), sum_range_succ, sum_range_one, pow_zero,
      pow_one, ← mul_assoc, h2p, hsq, hqp]
    have : (q + 1) ^ 2 - 1 = q ^ 2 + 2 * q := by
      have : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      omega
    rw [this]
    ring)

/-- Pollack–Shevelev's third family of `1`-near-perfect numbers: if `2 ^ p - 1` is a Mersenne
prime, then `2 ^ (p - 1) * (2 ^ p - 1) ^ 2` is `1`-near-perfect with omitted divisor
`{2 ^ p - 1}`. -/
theorem pollack_shevelev_family_three {p : ℕ} (hp : (2 ^ p - 1).Prime) :
    IsKNearPerfectWith 1 {2 ^ p - 1} (2 ^ (p - 1) * (2 ^ p - 1) ^ 2) := by
  obtain ⟨hp2, hq2, hqp⟩ := mersenne_prime_ge_two_and_ne_two hp
  set q := 2 ^ p - 1
  have hd : q ∈ (2 ^ (p - 1) * q ^ 2).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨0, by omega, 1, by decide, by simp⟩
  have h2p : 2 * 2 ^ (p - 1) = 2 ^ p := by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ']
  exact isKNearPerfectWith_one_two_pow_mul_odd_prime_pow hp hq2 hd (by
    rw [Nat.sub_add_cancel (show 1 ≤ p by omega), show 2 ^ p - 1 = q from rfl,
      sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one, ← mul_assoc, h2p, hqp]
    ring)

/-- Multiplicative closed form `σ 1 (p ^ k) * (p - 1) = p ^ (k + 1) - 1` for any prime `p` and
exponent `k : ℕ`. -/
theorem sigma_one_prime_pow_mul_pred {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) * (p - 1) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  zify [hp.one_lt.le, one_le_pow₀ hp.one_lt.le]
  exact geom_sum_mul (p : ℤ) (k + 1)

/-- For every prime `p` and exponent `k : ℕ`, `p - 1` divides `p ^ (k + 1) - 1`. -/
theorem pred_dvd_pow_succ_sub_one_of_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) ∣ (p ^ (k + 1) - 1) :=
  ⟨σ 1 (p ^ k), by rw [mul_comm, sigma_one_prime_pow_mul_pred hp k]⟩

/-- Exact natural-number quotient formula `σ 1 (p ^ k) = (p ^ (k + 1) - 1) / (p - 1)` for any
prime `p` and exponent `k : ℕ`. -/
theorem sigma_one_prime_pow_eq_div_nat {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) = (p ^ (k + 1) - 1) / (p - 1) := by
  rw [← sigma_one_prime_pow_mul_pred hp k, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- Closed form `σ 1 (2 ^ k * p) = (2 ^ (k + 1) - 1) * (p + 1)` for any odd prime `p`. -/
theorem sigma_one_two_pow_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    σ 1 (2 ^ k * p) = (2 ^ (k + 1) - 1) * (p + 1) := by
  have h := sigma_one_two_pow_mul_odd_prime_pow hp hp2 k 1
  rw [pow_one, sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm 1 p] at h
  exact h

end PollackShevelevAndSigma

/-! ### Section 2: Classification of $2$-Near-Perfect Numbers of the Form $2^k p$ -/

section TwoPowMulPrime

variable {n k p d₁ d₂ : ℕ}

/-- If `2 ^ k * p` is `2`-near-perfect with omitted divisors `d₁` and `d₂`, then `p ≠ 2`. -/
theorem IsTwoNearPerfectWith.ne_two_of_two_pow_mul
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)) : p ≠ 2 :=
  IsTwoNearPerfect.ne_two_of_two_pow_mul_pow (k := k) (p := p) (m := 1) ⟨d₁, d₂, by simpa using h⟩

/-- If `2 ^ k * p` is `2`-near-perfect with omitted divisors `d₁` and `d₂` for a prime `p`, then
`1 ≤ k`. -/
theorem IsTwoNearPerfectWith.one_le_exp_of_two_pow_mul_prime (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)) : 1 ≤ k := by
  have h1 : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 1) := by simpa using h
  exact h1.one_le_two_exp hp

/-- Additive divisor-sum identity `p + d₁ + d₂ + 1 = 2 ^ (k + 1)` for a `2`-near-perfect number
`2 ^ k * p` with `p` prime. -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_add_eq (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)) :
    p + d₁ + d₂ + 1 = 2 ^ (k + 1) := by
  have hp2 : p ≠ 2 := IsTwoNearPerfectWith.ne_two_of_two_pow_mul h
  have h1 : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 1) := by simpa using h
  have heq := h1.two_pow_mul_odd_prime_pow_equiv_eq hp hp2
  have hlt := h1.prime_lt_two_pow_succ hp hp2
  rw [sum_range_one, pow_zero, mul_one] at heq
  omega

/-- Natural-number subtraction form `p = 2 ^ (k + 1) - 1 - d₁ - d₂` for a `2`-near-perfect number
`2 ^ k * p` with `p` prime. -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_eq_sub (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)) :
    p = 2 ^ (k + 1) - 1 - d₁ - d₂ := by
  have := IsTwoNearPerfectWith.two_pow_mul_prime_add_eq hp h
  omega

/-- Integer divisor-sum equation `(p : ℤ) = 2 ^ (k + 1) - 1 - d₁ - d₂` for a `2`-near-perfect
number `2 ^ k * p` with `p` prime. -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_int_eq (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)) :
    (p : ℤ) = (2 : ℤ) ^ (k + 1) - 1 - (d₁ : ℤ) - (d₂ : ℤ) := by
  have heq : ((p + d₁ + d₂ + 1 : ℕ) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) :=
    congr_arg Nat.cast (IsTwoNearPerfectWith.two_pow_mul_prime_add_eq hp h)
  push_cast at heq
  linarith

/-- For an odd prime `p`, `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)` holds if and only if `d₁` and
`d₂` are distinct divisors of `2 ^ k * p` satisfying `p + d₁ + d₂ + 1 = 2 ^ (k + 1)`. -/
theorem isTwoNearPerfectWith_two_pow_mul_odd_prime_iff_add_eq (hp : p.Prime) (hp2 : p ≠ 2) :
    IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p) ↔
      d₁ ∈ (2 ^ k * p).divisors ∧ d₂ ∈ (2 ^ k * p).divisors ∧ d₁ ≠ d₂ ∧
        p + d₁ + d₂ + 1 = 2 ^ (k + 1) := by
  refine ⟨fun h ↦ ⟨h.left_mem_divisors, h.right_mem_divisors, h.ne,
    IsTwoNearPerfectWith.two_pow_mul_prime_add_eq hp h⟩, fun ⟨hd₁, hd₂, hne, heq⟩ ↦ ?_⟩
  have h1 : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 1) := by
    rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq hp hp2]
    refine ⟨by simpa using hd₁, by simpa using hd₂, hne, ?_⟩
    rw [sum_range_one, pow_zero, mul_one]
    omega
  simpa using h1

/-- If `2 ^ k * p` is `2`-near-perfect with omitted divisors `d₁` and `d₂` for a prime `p`, then
`d₁` and `d₂` have the same parity (`Even d₁ ↔ Even d₂`). -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_even_iff_even (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)) : Even d₁ ↔ Even d₂ := by
  have h1 : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 1) := by simpa using h
  exact h1.even_iff_even_of_odd hp (IsTwoNearPerfectWith.ne_two_of_two_pow_mul h) odd_one

/-- Odd-parity form of `IsTwoNearPerfectWith.two_pow_mul_prime_even_iff_even`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_odd_iff_odd (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)) : Odd d₁ ↔ Odd d₂ := by
  have h1 : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 1) := by simpa using h
  exact h1.odd_iff_odd_of_odd hp (IsTwoNearPerfectWith.ne_two_of_two_pow_mul h) odd_one

private lemma odd_divisor_two_pow_mul_prime {d : ℕ} (hp : p.Prime)
    (hd : d ∈ (2 ^ k * p).divisors) (hodd : ¬ Even d) : d = 1 ∨ d = p := by
  have hd1 : d ∈ (2 ^ k * p ^ 1).divisors := by simpa using hd
  obtain ⟨a, _, b, hb, rfl⟩ := (mem_divisors_two_pow_mul_prime_pow hp).mp hd1
  have ha0 : a = 0 := by
    by_contra ha
    exact hodd (even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 ha) _))
  subst ha0
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp

private lemma even_divisor_two_pow_mul_odd_prime {d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : d ∈ (2 ^ k * p).divisors) (heven : Even d) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ k ∧ (d = 2 ^ a ∨ d = 2 ^ a * p) := by
  have hd1 : d ∈ (2 ^ k * p ^ 1).divisors := by simpa using hd
  obtain ⟨a, hak, b, hb, rfl⟩ := (mem_divisors_two_pow_mul_prime_pow hp).mp hd1
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    subst h0
    have h2dvd : 2 ∣ p ^ b := by simpa using even_iff_two_dvd.mp heven
    exact hp2 ((prime_dvd_prime_iff_eq prime_two hp).mp (prime_two.dvd_of_dvd_pow h2dvd)).symm
  refine ⟨a, ha1, hak, ?_⟩
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- Classification of `2`-near-perfect numbers of the form `n = 2 ^ k * p` (`p` prime, `0 < k`)
with omitted divisors `d₁` and `d₂`, up to unordered-pair symmetry of `{d₁, d₂}`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_classification {n d₁ d₂ k p : ℕ}
    (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p) (hp : p.Prime) (hk : 0 < k) :
    (p = 2 ^ k - 1 ∧ ({d₁, d₂} : Finset ℕ) = {1, p}) ∨
      (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ p + 2 ^ a + 2 ^ b + 1 = 2 ^ (k + 1) ∧
        p = 2 ^ (k + 1) - 2 ^ a - 2 ^ b - 1 ∧ ({d₁, d₂} : Finset ℕ) = {2 ^ a, 2 ^ b}) ∨
      (∃ a b : ℕ, 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ k ∧
        p * (1 + 2 ^ b) + 2 ^ a + 1 = 2 ^ (k + 1) ∧
        (1 + 2 ^ b) ∣ (2 ^ (k + 1) - 2 ^ a - 1) ∧
        p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ b) ∧
        ({d₁, d₂} : Finset ℕ) = {2 ^ a, 2 ^ b * p}) ∨
      (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ p * (1 + 2 ^ a + 2 ^ b) = 2 ^ (k + 1) - 1 ∧
        (1 + 2 ^ a + 2 ^ b) ∣ (2 ^ (k + 1) - 1) ∧
        p = (2 ^ (k + 1) - 1) / (1 + 2 ^ a + 2 ^ b) ∧
        ({d₁, d₂} : Finset ℕ) = {2 ^ a * p, 2 ^ b * p}) := by
  subst hn
  have hp2 : p ≠ 2 := IsTwoNearPerfectWith.ne_two_of_two_pow_mul h
  have heq : p + d₁ + d₂ + 1 = 2 ^ (k + 1) :=
    IsTwoNearPerfectWith.two_pow_mul_prime_add_eq hp h
  have hpar : Even d₁ ↔ Even d₂ := IsTwoNearPerfectWith.two_pow_mul_prime_even_iff_even hp h
  have h2k_gt : 1 < 2 ^ k := Nat.one_lt_two_pow hk.ne'
  by_cases he₁ : Even d₁
  · have he₂ : Even d₂ := hpar.mp he₁
    obtain ⟨u, hu1, huk, rfl | rfl⟩ :=
        even_divisor_two_pow_mul_odd_prime hp hp2 h.left_mem_divisors he₁ <;>
      obtain ⟨v, hv1, hvk, rfl | rfl⟩ :=
        even_divisor_two_pow_mul_odd_prime hp hp2 h.right_mem_divisors he₂
    · right; left
      have huv : u ≠ v := fun e ↦ h.ne (e ▸ rfl)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨u, v, hu1, hlt, hvk, heq, by omega, rfl⟩
      · exact ⟨v, u, hv1, hgt, huk, by omega, by omega, pair_comm _ _⟩
    · right; right; left
      have hmul : p * (1 + 2 ^ v) + 2 ^ u + 1 = 2 ^ (k + 1) := by rw [← heq]; ring
      have hsub : p * (1 + 2 ^ v) = 2 ^ (k + 1) - 2 ^ u - 1 := by omega
      exact ⟨u, v, hu1, huk, hv1, hvk, hmul, ⟨p, by rw [← hsub, mul_comm]⟩,
        by rw [← hsub, Nat.mul_div_cancel _ (by positivity)], rfl⟩
    · right; right; left
      have hmul : p * (1 + 2 ^ u) + 2 ^ v + 1 = 2 ^ (k + 1) := by rw [← heq]; ring
      have hsub : p * (1 + 2 ^ u) = 2 ^ (k + 1) - 2 ^ v - 1 := by omega
      exact ⟨v, u, hv1, hvk, hu1, huk, hmul, ⟨p, by rw [← hsub, mul_comm]⟩,
        by rw [← hsub, Nat.mul_div_cancel _ (by positivity)], pair_comm _ _⟩
    · right; right; right
      have huv : u ≠ v := fun e ↦ h.ne (e ▸ rfl)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hmul : p * (1 + 2 ^ u + 2 ^ v) + 1 = 2 ^ (k + 1) := by rw [← heq]; ring
        have hsub : p * (1 + 2 ^ u + 2 ^ v) = 2 ^ (k + 1) - 1 := by omega
        exact ⟨u, v, hu1, hlt, hvk, hsub, ⟨p, by rw [← hsub, mul_comm]⟩,
          by rw [← hsub, Nat.mul_div_cancel _ (by positivity)], rfl⟩
      · have hmul : p * (1 + 2 ^ v + 2 ^ u) + 1 = 2 ^ (k + 1) := by rw [← heq]; ring
        have hsub : p * (1 + 2 ^ v + 2 ^ u) = 2 ^ (k + 1) - 1 := by omega
        exact ⟨v, u, hv1, hgt, huk, hsub, ⟨p, by rw [← hsub, mul_comm]⟩,
          by rw [← hsub, Nat.mul_div_cancel _ (by positivity)], pair_comm _ _⟩
  · left
    have he₂ : ¬ Even d₂ := fun hd₂ ↦ he₁ (hpar.mpr hd₂)
    have hd₁_cases := odd_divisor_two_pow_mul_prime hp h.left_mem_divisors he₁
    have hd₂_cases := odd_divisor_two_pow_mul_prime hp h.right_mem_divisors he₂
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ'
    rcases hd₁_cases with rfl | rfl <;> rcases hd₂_cases with rfl | rfl
    · exact absurd rfl h.ne
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, pair_comm _ _⟩
    · exact absurd rfl h.ne

/-- Generalized four-case classification of `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)` for any prime
`p` (deriving `0 < k` automatically from `h`). -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_cases (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)) :
    (p = 2 ^ k - 1 ∧ ({d₁, d₂} : Finset ℕ) = {1, p}) ∨
      (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ p + 2 ^ a + 2 ^ b + 1 = 2 ^ (k + 1) ∧
        p = 2 ^ (k + 1) - 2 ^ a - 2 ^ b - 1 ∧ ({d₁, d₂} : Finset ℕ) = {2 ^ a, 2 ^ b}) ∨
      (∃ a b : ℕ, 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ k ∧
        p * (1 + 2 ^ b) + 2 ^ a + 1 = 2 ^ (k + 1) ∧
        (1 + 2 ^ b) ∣ (2 ^ (k + 1) - 2 ^ a - 1) ∧
        p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ b) ∧
        ({d₁, d₂} : Finset ℕ) = {2 ^ a, 2 ^ b * p}) ∨
      (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ p * (1 + 2 ^ a + 2 ^ b) = 2 ^ (k + 1) - 1 ∧
        (1 + 2 ^ a + 2 ^ b) ∣ (2 ^ (k + 1) - 1) ∧
        p = (2 ^ (k + 1) - 1) / (1 + 2 ^ a + 2 ^ b) ∧
        ({d₁, d₂} : Finset ℕ) = {2 ^ a * p, 2 ^ b * p}) :=
  isTwoNearPerfectWith_two_pow_mul_prime_classification h rfl hp
    (IsTwoNearPerfectWith.one_le_exp_of_two_pow_mul_prime hp h)

/-- Exact rational quotient formula `(p : ℚ) = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ b)` for a
`2`-near-perfect number `2 ^ k * p` (`p` prime) with omitted divisors `2 ^ a` and `2 ^ b * p`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_case_three_eq_rat {a b : ℕ} (hp : p.Prime)
    (h : IsTwoNearPerfectWith (2 ^ a) (2 ^ b * p) (2 ^ k * p)) :
    (p : ℚ) = ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ b) := by
  have heq : ((p + 2 ^ a + 2 ^ b * p + 1 : ℕ) : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) :=
    congr_arg Nat.cast (IsTwoNearPerfectWith.two_pow_mul_prime_add_eq hp h)
  push_cast at heq
  rw [eq_div_iff (by positivity)]
  linarith

/-- Exact rational quotient formula `(p : ℚ) = (2 ^ (k + 1) - 1) / (1 + 2 ^ a + 2 ^ b)` for a
`2`-near-perfect number `2 ^ k * p` (`p` prime) with omitted divisors `2 ^ a * p` and
`2 ^ b * p`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_prime_case_four_eq_rat {a b : ℕ} (hp : p.Prime)
    (h : IsTwoNearPerfectWith (2 ^ a * p) (2 ^ b * p) (2 ^ k * p)) :
    (p : ℚ) = ((2 : ℚ) ^ (k + 1) - 1) / (1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b) := by
  have heq : ((p + 2 ^ a * p + 2 ^ b * p + 1 : ℕ) : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) :=
    congr_arg Nat.cast (IsTwoNearPerfectWith.two_pow_mul_prime_add_eq hp h)
  push_cast at heq
  rw [eq_div_iff (by positivity)]
  linarith

/-! ### Converse Constructors and Exact Equivalence for `2 ^ k * p` -/

private lemma two_mul_add_one_ne_two_pow_succ (x k : ℕ) : 2 * x + 1 ≠ 2 ^ (k + 1) := by
  rw [pow_succ']
  omega

private lemma isTwoNearPerfectWith_of_pair_eq {u v : ℕ} (h : IsTwoNearPerfectWith u v n)
    (hpair : ({d₁, d₂} : Finset ℕ) = {u, v}) : IsTwoNearPerfectWith d₁ d₂ n := by
  rcases pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

/-- First family constructor: if `p = 2 ^ k - 1` is prime, then `2 ^ k * p` is `2`-near-perfect
with omitted divisors `1` and `p`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_mersenne (hp : p.Prime)
    (hp_eq : p = 2 ^ k - 1) : IsTwoNearPerfectWith 1 p (2 ^ k * p) := by
  obtain ⟨hk2, hp2, hpk⟩ := mersenne_prime_ge_two_and_ne_two (hp_eq ▸ hp)
  rw [← hp_eq] at hp2 hpk
  rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_iff_add_eq hp hp2]
  have hd1 : 1 ∈ (2 ^ k * p ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨0, by omega, 0, by omega, by simp⟩
  have hdp : p ∈ (2 ^ k * p ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨0, by omega, 1, le_rfl, by simp⟩
  refine ⟨by simpa using hd1, by simpa using hdp, hp.one_lt.ne, ?_⟩
  rw [pow_succ', hpk]
  omega

/-- Mersenne specialization of the first family: for every Mersenne prime `2 ^ k - 1`, the number
`2 ^ k * (2 ^ k - 1)` is `2`-near-perfect with omitted divisors `1` and `2 ^ k - 1`. -/
theorem isTwoNearPerfectWith_two_pow_mul_mersenne (hp : (2 ^ k - 1).Prime) :
    IsTwoNearPerfectWith 1 (2 ^ k - 1) (2 ^ k * (2 ^ k - 1)) :=
  isTwoNearPerfectWith_two_pow_mul_prime_of_mersenne hp rfl

/-- Second family constructor (additive form): if `p` is prime, `1 ≤ a < b ≤ k`, and
`p + 2 ^ a + 2 ^ b + 1 = 2 ^ (k + 1)`, then `2 ^ k * p` is `2`-near-perfect with omitted divisors
`2 ^ a` and `2 ^ b`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_case_two {a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hab : a < b) (hbk : b ≤ k) (heq : p + 2 ^ a + 2 ^ b + 1 = 2 ^ (k + 1)) :
    IsTwoNearPerfectWith (2 ^ a) (2 ^ b) (2 ^ k * p) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨u, hu⟩ : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    obtain ⟨v, hv⟩ : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    exact two_mul_add_one_ne_two_pow_succ (1 + u + v) k (by omega)
  rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_iff_add_eq hp hp2]
  have hda : 2 ^ a ∈ (2 ^ k * p ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨a, by omega, 0, by omega, by simp⟩
  have hdb : 2 ^ b ∈ (2 ^ k * p ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨b, hbk, 0, by omega, by simp⟩
  exact ⟨by simpa using hda, by simpa using hdb,
    (Nat.pow_lt_pow_right (by decide) hab).ne, heq⟩

/-- Second family constructor (subtraction form): if `p = 2 ^ (k + 1) - 2 ^ a - 2 ^ b - 1` is prime
with `1 ≤ a < b ≤ k`, then `2 ^ k * p` is `2`-near-perfect with omitted divisors `2 ^ a` and
`2 ^ b`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_case_two_sub {a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hab : a < b) (hbk : b ≤ k) (hp_eq : p = 2 ^ (k + 1) - 2 ^ a - 2 ^ b - 1) :
    IsTwoNearPerfectWith (2 ^ a) (2 ^ b) (2 ^ k * p) :=
  isTwoNearPerfectWith_two_pow_mul_prime_of_case_two hp ha hab hbk
    (by have := hp.two_le; omega)

/-- Third family constructor (multiplicative form): if `p` is prime, `1 ≤ a ≤ k`, `b ≤ k`, and
`p * (1 + 2 ^ b) + 2 ^ a + 1 = 2 ^ (k + 1)`, then `2 ^ k * p` is `2`-near-perfect with omitted
divisors `2 ^ a` and `2 ^ b * p`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_case_three {a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hak : a ≤ k) (hbk : b ≤ k)
    (heq : p * (1 + 2 ^ b) + 2 ^ a + 1 = 2 ^ (k + 1)) :
    IsTwoNearPerfectWith (2 ^ a) (2 ^ b * p) (2 ^ k * p) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨u, hu⟩ : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact two_mul_add_one_ne_two_pow_succ ((1 + 2 ^ b) + u) k (by omega)
  rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_iff_add_eq hp hp2]
  have hda : 2 ^ a ∈ (2 ^ k * p ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨a, hak, 0, by omega, by simp⟩
  have hdb : 2 ^ b * p ∈ (2 ^ k * p ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨b, hbk, 1, le_rfl, by simp⟩
  have hne : 2 ^ a ≠ 2 ^ b * p := fun e ↦ by
    have hpow : 2 ^ a * p ^ 0 = 2 ^ b * p ^ 1 := by simpa using e
    exact absurd ((two_pow_mul_odd_prime_pow_inj_iff hp hp2).mp hpow).2 (by decide)
  exact ⟨by simpa using hda, by simpa using hdb, hne, by rw [← heq]; ring⟩

/-- Third family constructor (exact natural-number quotient form): if `p` is prime, `1 ≤ a ≤ k`,
`b ≤ k`, `(1 + 2 ^ b) ∣ (2 ^ (k + 1) - 2 ^ a - 1)`, and
`p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ b)`, then `2 ^ k * p` is `2`-near-perfect with omitted
divisors `2 ^ a` and `2 ^ b * p`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_case_three_div {a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hak : a ≤ k) (hbk : b ≤ k)
    (hdvd : (1 + 2 ^ b) ∣ (2 ^ (k + 1) - 2 ^ a - 1))
    (hp_eq : p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ b)) :
    IsTwoNearPerfectWith (2 ^ a) (2 ^ b * p) (2 ^ k * p) := by
  have hmul : p * (1 + 2 ^ b) = 2 ^ (k + 1) - 2 ^ a - 1 := by
    rw [hp_eq, Nat.div_mul_cancel hdvd]
  have hp_ge : 2 ≤ 2 ^ (k + 1) - 2 ^ a - 1 :=
    hmul ▸ calc 2 = 2 * 1 := by norm_num
      _ ≤ p * (1 + 2 ^ b) := Nat.mul_le_mul hp.two_le (Nat.le_add_right 1 (2 ^ b))
  refine isTwoNearPerfectWith_two_pow_mul_prime_of_case_three hp ha hak hbk ?_
  rw [hmul]
  omega

/-- Third family constructor (rational quotient form): if `p` is prime, `1 ≤ a ≤ k`, `b ≤ k`,
and `(p : ℚ) = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ b)`, then `2 ^ k * p` is `2`-near-perfect with
omitted divisors `2 ^ a` and `2 ^ b * p`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_case_three_rat {a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hak : a ≤ k) (hbk : b ≤ k)
    (hrat : (p : ℚ) = ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ b)) :
    IsTwoNearPerfectWith (2 ^ a) (2 ^ b * p) (2 ^ k * p) := by
  rw [eq_div_iff (by positivity)] at hrat
  have hcast : ((p * (1 + 2 ^ b) + 2 ^ a + 1 : ℕ) : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) := by
    push_cast; linarith
  exact isTwoNearPerfectWith_two_pow_mul_prime_of_case_three hp ha hak hbk
    (Nat.cast_injective hcast)

/-- Fourth family constructor (multiplicative form): if `p` is prime, `a < b ≤ k`, and
`p * (1 + 2 ^ a + 2 ^ b) = 2 ^ (k + 1) - 1`, then `2 ^ k * p` is `2`-near-perfect with omitted
divisors `2 ^ a * p` and `2 ^ b * p`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_case_four {a b : ℕ} (hp : p.Prime)
    (hab : a < b) (hbk : b ≤ k)
    (heq : p * (1 + 2 ^ a + 2 ^ b) = 2 ^ (k + 1) - 1) :
    IsTwoNearPerfectWith (2 ^ a * p) (2 ^ b * p) (2 ^ k * p) := by
  have h1 : 1 ≤ 2 ^ (k + 1) := one_le_pow₀ (by decide)
  have hadd : p * (1 + 2 ^ a + 2 ^ b) + 1 = 2 ^ (k + 1) := by omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact two_mul_add_one_ne_two_pow_succ (1 + 2 ^ a + 2 ^ b) k hadd
  rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_iff_add_eq hp hp2]
  have hda : 2 ^ a * p ∈ (2 ^ k * p ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨a, by omega, 1, le_rfl, by simp⟩
  have hdb : 2 ^ b * p ∈ (2 ^ k * p ^ 1).divisors :=
    (mem_divisors_two_pow_mul_prime_pow hp).mpr ⟨b, hbk, 1, le_rfl, by simp⟩
  have hne : 2 ^ a * p ≠ 2 ^ b * p :=
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hab) hp.pos).ne
  exact ⟨by simpa using hda, by simpa using hdb, hne, by rw [← hadd]; ring⟩

/-- Fourth family constructor (exact natural-number quotient form): if `p` is prime,
`a < b ≤ k`, `(1 + 2 ^ a + 2 ^ b) ∣ (2 ^ (k + 1) - 1)`, and
`p = (2 ^ (k + 1) - 1) / (1 + 2 ^ a + 2 ^ b)`, then `2 ^ k * p` is `2`-near-perfect with omitted
divisors `2 ^ a * p` and `2 ^ b * p`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_case_four_div {a b : ℕ} (hp : p.Prime)
    (hab : a < b) (hbk : b ≤ k)
    (hdvd : (1 + 2 ^ a + 2 ^ b) ∣ (2 ^ (k + 1) - 1))
    (hp_eq : p = (2 ^ (k + 1) - 1) / (1 + 2 ^ a + 2 ^ b)) :
    IsTwoNearPerfectWith (2 ^ a * p) (2 ^ b * p) (2 ^ k * p) :=
  isTwoNearPerfectWith_two_pow_mul_prime_of_case_four hp hab hbk
    (by rw [hp_eq, Nat.div_mul_cancel hdvd])

/-- Fourth family constructor (rational quotient form): if `p` is prime, `a < b ≤ k`, and
`(p : ℚ) = (2 ^ (k + 1) - 1) / (1 + 2 ^ a + 2 ^ b)`, then `2 ^ k * p` is `2`-near-perfect with
omitted divisors `2 ^ a * p` and `2 ^ b * p`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_of_case_four_rat {a b : ℕ} (hp : p.Prime)
    (hab : a < b) (hbk : b ≤ k)
    (hrat : (p : ℚ) = ((2 : ℚ) ^ (k + 1) - 1) / (1 + (2 : ℚ) ^ a + (2 : ℚ) ^ b)) :
    IsTwoNearPerfectWith (2 ^ a * p) (2 ^ b * p) (2 ^ k * p) := by
  rw [eq_div_iff (by positivity)] at hrat
  have hcast : ((p * (1 + 2 ^ a + 2 ^ b) + 1 : ℕ) : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) := by
    push_cast; linarith
  have hadd : p * (1 + 2 ^ a + 2 ^ b) + 1 = 2 ^ (k + 1) := Nat.cast_injective hcast
  exact isTwoNearPerfectWith_two_pow_mul_prime_of_case_four hp hab hbk (by omega)

/-- Complete characterization of `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p)` for any prime `p` via the
four disjoint divisor-type families up to `{d₁, d₂}` symmetry. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_iff (hp : p.Prime) :
    IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p) ↔
      (p = 2 ^ k - 1 ∧ ({d₁, d₂} : Finset ℕ) = {1, p}) ∨
        (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ p + 2 ^ a + 2 ^ b + 1 = 2 ^ (k + 1) ∧
          p = 2 ^ (k + 1) - 2 ^ a - 2 ^ b - 1 ∧ ({d₁, d₂} : Finset ℕ) = {2 ^ a, 2 ^ b}) ∨
        (∃ a b : ℕ, 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ k ∧
          p * (1 + 2 ^ b) + 2 ^ a + 1 = 2 ^ (k + 1) ∧
          (1 + 2 ^ b) ∣ (2 ^ (k + 1) - 2 ^ a - 1) ∧
          p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ b) ∧
          ({d₁, d₂} : Finset ℕ) = {2 ^ a, 2 ^ b * p}) ∨
        (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ p * (1 + 2 ^ a + 2 ^ b) = 2 ^ (k + 1) - 1 ∧
          (1 + 2 ^ a + 2 ^ b) ∣ (2 ^ (k + 1) - 1) ∧
          p = (2 ^ (k + 1) - 1) / (1 + 2 ^ a + 2 ^ b) ∧
          ({d₁, d₂} : Finset ℕ) = {2 ^ a * p, 2 ^ b * p}) := by
  refine ⟨fun h ↦ IsTwoNearPerfectWith.two_pow_mul_prime_cases hp h, ?_⟩
  rintro (⟨hp_eq, hpair⟩ | ⟨a, b, ha, hab, hbk, heq, -, hpair⟩ |
    ⟨a, b, ha, hak, -, hbk, heq, -, -, hpair⟩ | ⟨a, b, -, hab, hbk, heq, -, -, hpair⟩)
  · exact isTwoNearPerfectWith_of_pair_eq
      (isTwoNearPerfectWith_two_pow_mul_prime_of_mersenne hp hp_eq) hpair
  · exact isTwoNearPerfectWith_of_pair_eq
      (isTwoNearPerfectWith_two_pow_mul_prime_of_case_two hp ha hab hbk heq) hpair
  · exact isTwoNearPerfectWith_of_pair_eq
      (isTwoNearPerfectWith_two_pow_mul_prime_of_case_three hp ha hak hbk heq) hpair
  · exact isTwoNearPerfectWith_of_pair_eq
      (isTwoNearPerfectWith_two_pow_mul_prime_of_case_four hp hab hbk heq) hpair

/-- Witness-free characterization of when `2 ^ k * p` (`p` prime) is `2`-near-perfect. -/
theorem isTwoNearPerfect_two_pow_mul_prime_iff (hp : p.Prime) :
    IsTwoNearPerfect (2 ^ k * p) ↔
      p = 2 ^ k - 1 ∨
        (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ p + 2 ^ a + 2 ^ b + 1 = 2 ^ (k + 1)) ∨
        (∃ a b : ℕ, 1 ≤ a ∧ a ≤ k ∧ 1 ≤ b ∧ b ≤ k ∧
          p * (1 + 2 ^ b) + 2 ^ a + 1 = 2 ^ (k + 1)) ∨
        (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ p * (1 + 2 ^ a + 2 ^ b) = 2 ^ (k + 1) - 1) := by
  rw [isTwoNearPerfect_iff]
  refine ⟨fun ⟨d₁, d₂, h⟩ ↦ ?_, ?_⟩
  · rcases IsTwoNearPerfectWith.two_pow_mul_prime_cases hp h with
      ⟨hp_eq, -⟩ | ⟨a, b, ha, hab, hbk, heq, -⟩ |
      ⟨a, b, ha, hak, hb, hbk, heq, -⟩ | ⟨a, b, ha, hab, hbk, heq, -⟩
    · exact Or.inl hp_eq
    · exact Or.inr (Or.inl ⟨a, b, ha, hab, hbk, heq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, ha, hak, hb, hbk, heq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, ha, hab, hbk, heq⟩))
  · rintro (hp_eq | ⟨a, b, ha, hab, hbk, heq⟩ | ⟨a, b, ha, hak, -, hbk, heq⟩ |
      ⟨a, b, -, hab, hbk, heq⟩)
    · exact ⟨1, p, isTwoNearPerfectWith_two_pow_mul_prime_of_mersenne hp hp_eq⟩
    · exact ⟨2 ^ a, 2 ^ b, isTwoNearPerfectWith_two_pow_mul_prime_of_case_two hp ha hab hbk heq⟩
    · exact ⟨2 ^ a, 2 ^ b * p,
        isTwoNearPerfectWith_two_pow_mul_prime_of_case_three hp ha hak hbk heq⟩
    · exact ⟨2 ^ a * p, 2 ^ b * p,
        isTwoNearPerfectWith_two_pow_mul_prime_of_case_four hp hab hbk heq⟩

end TwoPowMulPrime

/-! ### Concrete Intended-Domain Witnesses Across All Four Families -/

section ConcreteWitnesses

/-- Family 1 witness (`k = 2, p = 3`): `2 ^ 2 * 3 = 12` is `2`-near-perfect with omitted divisors
`1` and `3`. -/
theorem isTwoNearPerfectWith_two_sq_mul_three : IsTwoNearPerfectWith 1 3 (2 ^ 2 * 3) :=
  isTwoNearPerfectWith_two_pow_mul_prime_of_mersenne (k := 2) (p := 3) (by decide) (by decide)

/-- Family 1 witness (`k = 3, p = 7`): `56 = 2 ^ 3 * 7` is `2`-near-perfect with omitted divisors
`1` and `7`. -/
theorem isTwoNearPerfectWith_one_seven_fifty_six : IsTwoNearPerfectWith 1 7 56 := by
  simpa using isTwoNearPerfectWith_two_pow_mul_prime_of_mersenne (k := 3) (p := 7)
    (by decide) (by decide)

/-- The number `56` is `2`-near-perfect. -/
theorem isTwoNearPerfect_fifty_six : IsTwoNearPerfect 56 :=
  ⟨1, 7, isTwoNearPerfectWith_one_seven_fifty_six⟩

/-- Family 2 witness (`k = 3, p = 5, a = 1, b = 3`): `40 = 2 ^ 3 * 5` is `2`-near-perfect with
omitted divisors `2` and `8`. -/
theorem isTwoNearPerfectWith_two_eight_forty : IsTwoNearPerfectWith 2 8 40 := by
  simpa using isTwoNearPerfectWith_two_pow_mul_prime_of_case_two_sub
    (k := 3) (p := 5) (a := 1) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The number `40` is `2`-near-perfect. -/
theorem isTwoNearPerfect_forty : IsTwoNearPerfect 40 :=
  ⟨2, 8, isTwoNearPerfectWith_two_eight_forty⟩

/-- Family 3 witness (`k = 4, p = 3, a = 2, b = 3`): `48 = 2 ^ 4 * 3` is `2`-near-perfect with
omitted divisors `4` and `24`. -/
theorem isTwoNearPerfectWith_four_twenty_four_forty_eight : IsTwoNearPerfectWith 4 24 48 := by
  simpa using isTwoNearPerfectWith_two_pow_mul_prime_of_case_three_div
    (k := 4) (p := 3) (a := 2) (b := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Second Family 3 witness on `48` (`k = 4, p = 3, a = 4, b = 2`): `48 = 2 ^ 4 * 3` is also
`2`-near-perfect with omitted divisors `16` and `12`. -/
theorem isTwoNearPerfectWith_sixteen_twelve_forty_eight : IsTwoNearPerfectWith 16 12 48 := by
  simpa using isTwoNearPerfectWith_two_pow_mul_prime_of_case_three_div
    (k := 4) (p := 3) (a := 4) (b := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The number `48` is `2`-near-perfect. -/
theorem isTwoNearPerfect_forty_eight : IsTwoNearPerfect 48 :=
  ⟨4, 24, isTwoNearPerfectWith_four_twenty_four_forty_eight⟩

/-- Family 3 witness (`k = 5, p = 11, a = 3, b = 2`): `352 = 2 ^ 5 * 11` is `2`-near-perfect with
omitted divisors `8` and `44`. -/
theorem isTwoNearPerfectWith_eight_forty_four_three_hundred_fifty_two :
    IsTwoNearPerfectWith 8 44 352 := by
  simpa using isTwoNearPerfectWith_two_pow_mul_prime_of_case_three_div
    (k := 5) (p := 11) (a := 3) (b := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The number `352` is `2`-near-perfect. -/
theorem isTwoNearPerfect_three_hundred_fifty_two : IsTwoNearPerfect 352 :=
  ⟨8, 44, isTwoNearPerfectWith_eight_forty_four_three_hundred_fifty_two⟩

/-- Family 4 witness (`k = 5, p = 3, a = 2, b = 4`): `96 = 2 ^ 5 * 3` is `2`-near-perfect with
omitted divisors `12` and `48`. -/
theorem isTwoNearPerfectWith_twelve_forty_eight_ninety_six : IsTwoNearPerfectWith 12 48 96 := by
  simpa using isTwoNearPerfectWith_two_pow_mul_prime_of_case_four_div
    (k := 5) (p := 3) (a := 2) (b := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The number `96` is `2`-near-perfect. -/
theorem isTwoNearPerfect_ninety_six : IsTwoNearPerfect 96 :=
  ⟨12, 48, isTwoNearPerfectWith_twelve_forty_eight_ninety_six⟩

end ConcreteWitnesses

end Papers.arxiv_2310_01305
