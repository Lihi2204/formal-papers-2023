module

/- Source paper attribution (adapted work):
   Adapted from: Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery,
   and Joshua Zelinsky, "On 2-Near Perfect Numbers", arXiv:2310.01305 (v1),
   https://arxiv.org/abs/2310.01305v1. Copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2310_01305.PowerOfTwoPrimeSqLemmas

/-!
# Classification of $2$-Near-Perfect Numbers of the Form $2^k p^2$ and Open Conjectures

Formalization under standard Lean axioms of the remaining Section 3 divisibility lemmas, Case 3
($n = 36$), Case 5 ($n = 200$), the complete classification of $2$-near-perfect numbers of the form
$2^k p^2$ ($n \in \{18, 36, 200\}$), and the Section 5 finiteness conjectures for $2^k p^m$
($m \ge 2$) from Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery, and Joshua Zelinsky,
*On 2-Near Perfect Numbers* (`arXiv:2310.01305v1`).

## Main declarations

- **Divisibility lemmas for the $j = 2$ Case 3 equation**:
  `Nat.dvd_two_pow_sub_one_case3_j2_int`, `Nat.succ_dvd_two_pow_add_two_case3_j2_int`,
  `Nat.dvd_two_pow_sub_one_case3_j2`, `Nat.succ_dvd_two_pow_add_two_case3_j2`,
  `Nat.dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2`,
  `Nat.dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2_pos`.
- **Case 3 ($n = 36$) classification**:
  `Nat.isTwoNearPerfectWith_one_eighteen_36`, `Nat.isTwoNearPerfect_36_prime_sq`,
  `Nat.eq_thirty_six_of_isTwoNearPerfectWith_ordered_one_two_pow_mul_prime_sq`,
  `Nat.eq_thirty_six_of_isTwoNearPerfectWith_one_two_pow_mul_prime_sq`,
  `Nat.eq_thirty_six_of_isTwoNearPerfectWith_of_typeI_of_typeIII`,
  `Nat.eq_thirty_six_of_isTwoNearPerfectWith_of_typeIII_of_typeI`.
- **Case 5 ($n = 200$) classification**:
  `Nat.isTwoNearPerfectWith_twenty_five_forty_two_hundred`, `Nat.isTwoNearPerfect_two_hundred`,
  `Nat.eq_two_hundred_of_isTwoNearPerfectWith_odd_prime_of_typeII_of_typeIII`,
  `Nat.eq_two_hundred_of_isTwoNearPerfectWith_of_typeII_of_typeIII`,
  `Nat.eq_two_hundred_of_isTwoNearPerfectWith_of_typeIII_of_typeII`.
- **Complete classification of $2$-near-perfect numbers of the form $2^k p^2$**:
  `Nat.isTwoNearPerfectWith_two_pow_mul_prime_sq_iff`,
  `Nat.isTwoNearPerfectWith_two_pow_mul_prime_sq_mem`,
  `Nat.isTwoNearPerfect_two_pow_mul_prime_sq_iff`.
- **Finiteness conjectures for $2^k p^m$ ($m \ge 2$) and unconditional consequences**:
  `Nat.TwoPowPrimePowTwoNearPerfectFiniteConjecture`,
  `Nat.twoPowPrimePowTwoNearPerfectFiniteConjecture_iff_triples`,
  `Nat.TwoPowPrimePowTwoNearPerfectFiniteAt`,
  `Nat.FixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture`,
  `Nat.TwoPowPrimePowTwoNearPerfectFiniteConjecture.fixedExp`,
  `Nat.setOf_isTwoNearPerfect_two_pow_mul_prime_pow_zero`,
  `Nat.twoPowPrimePowTwoNearPerfectFiniteAt_zero`,
  `Nat.setOf_isTwoNearPerfect_two_pow_mul_prime_sq`,
  `Nat.twoPowPrimePowTwoNearPerfectFiniteAt_two`.

## Source correspondence

`main.tex`:
- Theorem 2 (`\label{Second main result power of 2 times square of a prime}`, lines 92–93 & 700):
  `Nat.isTwoNearPerfectWith_two_pow_mul_prime_sq_mem`,
  `Nat.isTwoNearPerfect_two_pow_mul_prime_sq_iff`,
  `Nat.isTwoNearPerfectWith_two_pow_mul_prime_sq_iff`.
- Lemma 10 (`\label{p divides Case III lemma}`, lines 354–361):
  `Nat.dvd_two_pow_sub_one_case3_j2_int`, `Nat.dvd_two_pow_sub_one_case3_j2`,
  `Nat.dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2`,
  `Nat.dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2_pos`.
- Lemma 11 (`\label{p+1 divides Case III lemma}`, lines 364–378):
  `Nat.succ_dvd_two_pow_add_two_case3_j2_int`, `Nat.succ_dvd_two_pow_add_two_case3_j2`,
  `Nat.dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2`,
  `Nat.dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2_pos`.
- Proposition 12 (`\label{Case III p=2 equation}`, lines 381–419):
  `Nat.isTwoNearPerfectWith_one_eighteen_36`, `Nat.isTwoNearPerfect_36_prime_sq`,
  `Nat.eq_thirty_six_of_isTwoNearPerfectWith_ordered_one_two_pow_mul_prime_sq`,
  `Nat.eq_thirty_six_of_isTwoNearPerfectWith_one_two_pow_mul_prime_sq`,
  `Nat.eq_thirty_six_of_isTwoNearPerfectWith_of_typeI_of_typeIII`,
  `Nat.eq_thirty_six_of_isTwoNearPerfectWith_of_typeIII_of_typeI`.
- Proposition 13 (`\label{V-1}`, lines 421–610 & 698):
  `Nat.isTwoNearPerfectWith_twenty_five_forty_two_hundred`, `Nat.isTwoNearPerfect_two_hundred`,
  `Nat.eq_two_hundred_of_isTwoNearPerfectWith_odd_prime_of_typeII_of_typeIII`,
  `Nat.eq_two_hundred_of_isTwoNearPerfectWith_of_typeII_of_typeIII`,
  `Nat.eq_two_hundred_of_isTwoNearPerfectWith_of_typeIII_of_typeII`.
- Section 5, Conjectures 18 and 19 (lines 836–847):
  `Nat.TwoPowPrimePowTwoNearPerfectFiniteConjecture`,
  `Nat.twoPowPrimePowTwoNearPerfectFiniteConjecture_iff_triples`,
  `Nat.TwoPowPrimePowTwoNearPerfectFiniteAt`,
  `Nat.FixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture`,
  `Nat.TwoPowPrimePowTwoNearPerfectFiniteConjecture.fixedExp`,
  `Nat.twoPowPrimePowTwoNearPerfectFiniteAt_zero`,
  `Nat.setOf_isTwoNearPerfect_two_pow_mul_prime_sq`,
  `Nat.twoPowPrimePowTwoNearPerfectFiniteAt_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Nat

open Finset

section ArithmeticHelpers

private theorem not_isSquare_int_of_sq_lt_lt {x D : ℤ} (hx : 0 ≤ x) (h1 : x ^ 2 < D)
    (h2 : D < (x + 1) ^ 2) : ¬ IsSquare D := by
  rintro ⟨r, rfl⟩
  have habs : |r| * |r| = r * r := abs_mul_abs_self r
  have hlo : x < |r| := by nlinarith [abs_nonneg r]
  have hhi : |r| < x + 1 := by nlinarith [abs_nonneg r]
  omega

private theorem isCoprime_odd_two_int {p : ℤ} (hp : Odd p) : IsCoprime p 2 := by
  obtain ⟨m, rfl⟩ := hp
  exact ⟨1, -m, by ring⟩

private theorem not_isSquare_int_of_emod_four {D : ℤ} (h : D % 4 = 2 ∨ D % 4 = 3) :
    ¬ IsSquare D := by
  rintro ⟨r, rfl⟩
  rcases Int.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (m + m) * (m + m) = 4 * (m * m) := by ring
    omega
  · have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
    omega

private theorem two_pow_dvd_of_sq_dvd_sq {m : ℕ} {S : ℤ} (h : ((2 : ℤ) ^ m) ^ 2 ∣ S ^ 2) :
    (2 : ℤ) ^ m ∣ S := by
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
    have hm_dvd : ((2 : ℤ) ^ m) ^ 2 ∣ S ^ 2 := by
      refine dvd_trans ⟨4, ?_⟩ h
      ring
    obtain ⟨q, rfl⟩ := ih hm_dvd
    have h4 : (4 : ℤ) ∣ q ^ 2 := by
      have hne : ((2 : ℤ) ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero m (by decide))
      rw [show ((2 : ℤ) ^ (m + 1)) ^ 2 = ((2 : ℤ) ^ m) ^ 2 * 4 by ring, mul_pow] at h
      exact (mul_dvd_mul_iff_left hne).mp h
    rcases Int.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t, by ring⟩
    · exfalso
      obtain ⟨u, hu⟩ := h4
      have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
      omega

private theorem two_pow_ne_of_between {n : ℕ} (a : ℕ) (c : ℤ)
    (hlo : (2 : ℤ) ^ a < c) (hhi : c < (2 : ℤ) ^ (a + 1)) : (2 : ℤ) ^ n ≠ c := by
  by_cases hn : n ≤ a
  · exact (lt_of_le_of_lt (pow_le_pow_right₀ (by decide) hn) hlo).ne
  · exact (lt_of_lt_of_le hhi (pow_le_pow_right₀ (by decide) (by omega))).ne'

end ArithmeticHelpers

section Case3J2Lemmas

/-- Over `ℤ`, if `p` is odd and
`(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1`, then
`p ∣ 2 ^ k - 1`. -/
theorem dvd_two_pow_sub_one_case3_j2_int {b k : ℕ} {p : ℤ} (hp : Odd p)
    (heq : ((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) =
      (2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p ^ 2 + 1) :
    p ∣ (2 : ℤ) ^ k - 1 := by
  have hdvd2 : p ∣ 2 * ((2 : ℤ) ^ k - 1) :=
    ⟨((2 : ℤ) ^ b + 1) * p + 1 - (2 : ℤ) ^ (k + 1), by
      calc 2 * ((2 : ℤ) ^ k - 1)
          = (((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) -
              ((2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p ^ 2 + 1)) +
              p * (((2 : ℤ) ^ b + 1) * p + 1 - (2 : ℤ) ^ (k + 1)) := by ring
        _ = p * (((2 : ℤ) ^ b + 1) * p + 1 - (2 : ℤ) ^ (k + 1)) := by rw [heq]; ring⟩
  exact (isCoprime_odd_two_int hp).dvd_of_dvd_mul_left hdvd2

/-- Over `ℤ`, if `(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1`,
then `(p + 1) ∣ 2 ^ b + 2`. -/
theorem succ_dvd_two_pow_add_two_case3_j2_int {b k : ℕ} {p : ℤ}
    (heq : ((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) =
      (2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p ^ 2 + 1) :
    (p + 1) ∣ (2 : ℤ) ^ b + 2 := by
  refine ⟨(2 : ℤ) ^ (k + 1) - ((2 : ℤ) ^ b + 1) * p + (2 : ℤ) ^ b, ?_⟩
  calc (2 : ℤ) ^ b + 2
      = (p + 1) * ((2 : ℤ) ^ (k + 1) - ((2 : ℤ) ^ b + 1) * p + (2 : ℤ) ^ b) -
          (((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) -
            ((2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p ^ 2 + 1)) := by ring
    _ = (p + 1) * ((2 : ℤ) ^ (k + 1) - ((2 : ℤ) ^ b + 1) * p + (2 : ℤ) ^ b) := by
          rw [heq]; ring

/-- Over `ℕ`, if `p` is odd and
`(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1`, then
`p ∣ 2 ^ k - 1`. -/
theorem dvd_two_pow_sub_one_case3_j2 {b k p : ℕ} (hp : Odd p)
    (heq : (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1) :
    p ∣ 2 ^ k - 1 := by
  have hodd_z : Odd (p : ℤ) := by
    obtain ⟨m, rfl⟩ := hp; exact ⟨(m : ℤ), by push_cast; ring⟩
  have heq_z : ((2 : ℤ) ^ (k + 1) - 1) * ((p : ℤ) ^ 2 + (p : ℤ) + 1) =
      (2 : ℤ) ^ (k + 1) * (p : ℤ) ^ 2 + (2 : ℤ) ^ b * (p : ℤ) ^ 2 + 1 := by
    zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at heq; exact heq
  have hdvd_z := dvd_two_pow_sub_one_case3_j2_int hodd_z heq_z
  have hdvd_cast : (p : ℤ) ∣ ((2 ^ k - 1 : ℕ) : ℤ) := by
    rwa [Nat.cast_sub (one_le_pow₀ (show 1 ≤ 2 by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  exact Int.ofNat_dvd.mp hdvd_cast

/-- Over `ℕ`, if `(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1`,
then `(p + 1) ∣ 2 ^ b + 2`. -/
theorem succ_dvd_two_pow_add_two_case3_j2 {b k p : ℕ}
    (heq : (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1) :
    (p + 1) ∣ 2 ^ b + 2 := by
  have heq_z : ((2 : ℤ) ^ (k + 1) - 1) * ((p : ℤ) ^ 2 + (p : ℤ) + 1) =
      (2 : ℤ) ^ (k + 1) * (p : ℤ) ^ 2 + (2 : ℤ) ^ b * (p : ℤ) ^ 2 + 1 := by
    zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at heq; exact heq
  have hdvd_z := succ_dvd_two_pow_add_two_case3_j2_int heq_z
  have hdvd_cast : ((p + 1 : ℕ) : ℤ) ∣ ((2 ^ b + 2 : ℕ) : ℤ) := by simpa using hdvd_z
  exact Int.ofNat_dvd.mp hdvd_cast

/-- Combined divisibility constraints over `ℕ` for all `b k : ℕ` when `Odd p` and
`(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1`:
`p ∣ 2 ^ k - 1` and `(p + 1) ∣ 2 ^ b + 2`. -/
theorem dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2 {b k p : ℕ} (hp : Odd p)
    (heq : (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1) :
    p ∣ 2 ^ k - 1 ∧ (p + 1) ∣ 2 ^ b + 2 :=
  ⟨dvd_two_pow_sub_one_case3_j2 hp heq, succ_dvd_two_pow_add_two_case3_j2 heq⟩

/-- Positive-integer formulation: for `1 ≤ k`, `1 ≤ b`, and `Odd p`, if
`(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1`, then
`p ∣ 2 ^ k - 1` and `(p + 1) ∣ 2 ^ b + 2` (with `1 ≤ 2 ^ k - 1` and `4 ≤ 2 ^ b + 2`). -/
theorem dvd_two_pow_sub_one_and_succ_dvd_two_pow_add_two_case3_j2_pos {b k p : ℕ}
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hp : Odd p)
    (heq : (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1) :
    p ∣ 2 ^ k - 1 ∧ (p + 1) ∣ 2 ^ b + 2 := by
  have hk_pow : 4 ≤ 2 ^ (k + 1) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hb_pow : 2 ≤ 2 ^ b :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hp_pos : 1 ≤ p := by obtain ⟨m, rfl⟩ := hp; omega
  have hrew : 2 ^ (k + 1) * (p + 1) = (2 ^ b + 1) * p ^ 2 + p + 2 := by
    have h1 : (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) + (p ^ 2 + p + 1) =
        2 ^ (k + 1) * (p ^ 2 + p + 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  have hdvd_p : p ∣ 2 * (2 ^ k - 1) := by
    have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hle : 2 ^ (k + 1) ≤ (2 ^ b + 1) * p + 1 := by nlinarith
    refine ⟨(2 ^ b + 1) * p + 1 - 2 ^ (k + 1), ?_⟩
    zify [show 1 ≤ 2 ^ k by omega, hle]
    zify at hrew hstep
    nlinarith
  have hcop_p2 : p.Coprime 2 := by
    rw [Nat.coprime_two_right]; exact hp
  refine ⟨hcop_p2.dvd_of_dvd_mul_left hdvd_p, ?_⟩
  have hcop_succ : (p + 1).Coprime p := by simp
  have hdvd1 : (p + 1) ∣ p * ((2 ^ b + 1) * p - 1) := by
    refine ⟨2 ^ (k + 1) - 2, ?_⟩
    have hle1 : 1 ≤ (2 ^ b + 1) * p := by nlinarith
    zify [hle1, show 2 ≤ 2 ^ (k + 1) by omega]
    zify at hrew
    nlinarith
  have hdvd2 := hcop_succ.dvd_of_dvd_mul_left hdvd1
  have hdvd3 : (p + 1) ∣ ((2 ^ b + 1) * p - 1) + (p + 1) := dvd_add hdvd2 (dvd_refl _)
  rwa [show (2 ^ b + 1) * p - 1 + (p + 1) = (2 ^ b + 2) * p by
    have hle1 : 1 ≤ (2 ^ b + 1) * p := by nlinarith
    zify [hle1]; ring, hcop_succ.dvd_mul_right] at hdvd3

end Case3J2Lemmas

section Case3Proposition12

/-- `36 = 2 ^ 2 * 3 ^ 2` is `2`-near-perfect with omitted divisors `1` and `18`. -/
theorem isTwoNearPerfectWith_one_eighteen_36 : IsTwoNearPerfectWith 1 18 36 := by
  rw [isTwoNearPerfectWith_iff, ArithmeticFunction.sigma_one_apply]; decide

/-- `36` is `2`-near-perfect. -/
theorem isTwoNearPerfect_36_prime_sq : IsTwoNearPerfect 36 :=
  ⟨1, 18, isTwoNearPerfectWith_one_eighteen_36⟩

/-- Ordered Case 3 ($j = 2$) classification: if `2 ^ k * p ^ 2` (`p` prime) is `2`-near-perfect
with omitted divisors `1` and `2 ^ b * p ^ 2`, then `k = 2`, `p = 3`, and `b = 1`. -/
theorem eq_thirty_six_of_isTwoNearPerfectWith_ordered_one_two_pow_mul_prime_sq {b k p : ℕ}
    (hp : p.Prime) (h : IsTwoNearPerfectWith 1 (2 ^ b * p ^ 2) (2 ^ k * p ^ 2)) :
    2 ^ k * p ^ 2 = 36 ∧ k = 2 ∧ p = 3 ∧ b = 1 := by
  have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨1, 2 ^ b * p ^ 2, h⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have heven₂ : Even (2 ^ b * p ^ 2) :=
    (h.odd_iff_even_of_even hp hp2 (by decide)).mp odd_one
  have hb1 : 1 ≤ b := by
    rcases b with _ | b
    · exfalso
      exact Nat.not_even_iff_odd.mpr (by simpa using hp_odd.pow) heven₂
    · omega
  obtain ⟨a, ha, j, _, heq_div⟩ := (mem_divisors_two_pow_mul_prime_pow hp).mp h.right_mem_divisors
  have hbk : b ≤ k :=
    (two_pow_mul_odd_prime_pow_left_inj hp hp2 heq_div) ▸ ha
  have hbasic := h.two_pow_mul_odd_prime_pow_basic_eq hp hp2
  have hsum : ∑ i ∈ range (2 + 1), p ^ i = p ^ 2 + p + 1 := by
    simp [sum_range_succ]; ring
  rw [hsum] at hbasic
  have hbasic_comm :
      (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p ^ 2 + 1 := by
    linarith
  have hdvd_succ : (p + 1) ∣ 2 ^ b + 2 := succ_dvd_two_pow_add_two_case3_j2 hbasic_comm
  obtain ⟨z_nat, hz_nat⟩ := hdvd_succ
  set z : ℤ := (z_nat : ℤ)
  have hz_eq : z * ((p : ℤ) + 1) = (2 : ℤ) ^ b + 2 := by
    have hz_cast : ((2 ^ b + 2 : ℕ) : ℤ) = (((p + 1) * z_nat : ℕ) : ℤ) := by
      exact_mod_cast hz_nat
    push_cast at hz_cast
    linarith
  have hz_pos : 1 ≤ z := by
    have : (0 : ℤ) < (2 : ℤ) ^ b + 2 := by positivity
    have : (0 : ℤ) < (p : ℤ) + 1 := by positivity
    nlinarith
  have heq_z : (2 : ℤ) ^ (k + 1) * ((p : ℤ) + 1) =
      ((2 : ℤ) ^ b + 1) * (p : ℤ) ^ 2 + (p : ℤ) + 2 := by
    zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at hbasic_comm
    linarith
  by_cases hb_eq1 : b = 1
  · subst hb_eq1
    norm_num at hz_eq
    have hp_eq3 : p = 3 := by nlinarith
    subst hp_eq3
    norm_num at heq_z
    have hk_pow : (2 : ℤ) ^ (k + 1) = 8 := by linarith
    have hk2 : k = 2 := by
      by_cases hle : k ≤ 1
      · have := pow_le_pow_right₀ (a := (2 : ℤ)) (by decide) (show k + 1 ≤ 2 by omega)
        norm_num at this; omega
      · by_cases hge : 3 ≤ k
        · have := le_trans (by decide : (16 : ℤ) ≤ (2 : ℤ) ^ 4)
            (pow_le_pow_right₀ (by decide) (show 4 ≤ k + 1 by omega))
          omega
        · omega
    subst hk2
    exact ⟨by norm_num, rfl, rfl, rfl⟩
  · exfalso
    have hb2 : 2 ≤ b := by omega
    have hz_odd : Odd z := by
      rcases Int.even_or_odd z with ⟨w, hw⟩ | hodd
      · exfalso
        obtain ⟨m, rfl⟩ := hp_odd
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
        have h4 : (2 : ℤ) ^ (c + 2) + 2 = 4 * (2 : ℤ) ^ c + 2 := by ring
        have hw' : z * ((↑(2 * m + 1) : ℤ) + 1) = 4 * (w * ((m : ℤ) + 1)) := by
          rw [hw]; push_cast; ring
        omega
      · exact hodd
    have hdvd_2b : (2 : ℤ) ^ b ∣ (p : ℤ) ^ 2 + (p : ℤ) + 2 := by
      obtain ⟨d, hd⟩ : ∃ d, k + 1 = b + d := ⟨k + 1 - b, by omega⟩
      refine ⟨(2 : ℤ) ^ d * ((p : ℤ) + 1) - (p : ℤ) ^ 2, ?_⟩
      rw [hd, pow_add] at heq_z
      linarith
    have hdvd_2pz : (2 : ℤ) ^ b ∣ 2 * ((p : ℤ) + z) := by
      obtain ⟨q, hq⟩ := hdvd_2b
      refine ⟨z * q - (p : ℤ), ?_⟩
      calc 2 * ((p : ℤ) + z)
          = z * ((p : ℤ) ^ 2 + (p : ℤ) + 2) - (p : ℤ) * (z * ((p : ℤ) + 1) - 2) := by ring
        _ = z * ((2 : ℤ) ^ b * q) - (p : ℤ) * (2 : ℤ) ^ b := by
              rw [hq, show z * ((p : ℤ) + 1) - 2 = (2 : ℤ) ^ b by linarith]
        _ = (2 : ℤ) ^ b * (z * q - (p : ℤ)) := by ring
    have h2b_le : (2 : ℤ) ^ b ≤ 2 * ((p : ℤ) + z) :=
      Int.le_of_dvd (by omega) hdvd_2pz
    have hz_ineq : z * ((p : ℤ) - 1) ≤ 2 * (p : ℤ) + 2 := by linarith
    have hz_lt5 : z < 5 := by nlinarith
    obtain ⟨t, ht⟩ := hz_odd
    have hz_cases : z = 1 ∨ z = 3 := by omega
    rcases hz_cases with hz1 | hz3
    · rw [hz1] at hz_eq hdvd_2pz
      have hdvd4 : ((p : ℤ) - 1) ∣ 4 := by
        obtain ⟨u, hu⟩ := hdvd_2pz
        rw [show (2 : ℤ) ^ b = (p : ℤ) - 1 by linarith] at hu
        exact ⟨u - 2, by nlinarith⟩
      have hp_le5 : (p : ℤ) - 1 ≤ 4 := Int.le_of_dvd (by norm_num) hdvd4
      obtain ⟨m, hm⟩ := hp_odd
      have hp_35 : p = 3 ∨ p = 5 := by omega
      rcases hp_35 with rfl | rfl
      · have : (4 : ℤ) ≤ (2 : ℤ) ^ b :=
          le_trans (by decide : (4 : ℤ) ≤ (2 : ℤ) ^ 2) (pow_le_pow_right₀ (by decide) hb2)
        norm_num at hz_eq; omega
      · have hb_eq2 : b = 2 := by
          norm_num at hz_eq
          by_cases hgt : 3 ≤ b
          · have := le_trans (by decide : (8 : ℤ) ≤ (2 : ℤ) ^ 3)
              (pow_le_pow_right₀ (by decide) hgt)
            omega
          · omega
        subst hb_eq2
        norm_num at heq_z
        exact two_pow_ne_of_between 4 22 (by decide) (by decide) (by linarith)
    · rw [hz3] at hz_eq hz_ineq
      obtain ⟨m, hm⟩ := hp_odd
      have hp_35 : p = 3 ∨ p = 5 := by omega
      rcases hp_35 with rfl | rfl
      · norm_num at hz_eq
        exact two_pow_ne_of_between (n := b) 3 10 (by decide) (by decide) (by linarith)
      · have hb_eq4 : b = 4 := by
          norm_num at hz_eq
          by_cases hle : b ≤ 3
          · have := pow_le_pow_right₀ (a := (2 : ℤ)) (by decide) hle
            norm_num at this; omega
          · by_cases hge : 5 ≤ b
            · have := le_trans (by decide : (32 : ℤ) ≤ (2 : ℤ) ^ 5)
                (pow_le_pow_right₀ (by decide) hge)
              omega
            · omega
        subst hb_eq4
        norm_num at heq_z
        exact two_pow_ne_of_between 6 72 (by decide) (by decide) (by linarith)

/-- Unordered Case 3 ($j = 2$) classification: if `n = 2 ^ k * p ^ 2` (`p` prime) is
`2`-near-perfect with `{d₁, d₂} = {1, 2 ^ b * p ^ 2}`, then `n = 36`, `k = 2`, `p = 3`, `b = 1`,
and `{d₁, d₂} = {1, 18}`. -/
theorem eq_thirty_six_of_isTwoNearPerfectWith_one_two_pow_mul_prime_sq {n b k p d₁ d₂ : ℕ}
    (hp : p.Prime) (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p ^ 2)
    (hpair : ({d₁, d₂} : Finset ℕ) = {1, 2 ^ b * p ^ 2}) :
    n = 36 ∧ k = 2 ∧ p = 3 ∧ b = 1 ∧ ({d₁, d₂} : Finset ℕ) = {1, 18} := by
  subst hn
  rcases pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hn36, rfl, rfl, rfl⟩ :=
      eq_thirty_six_of_isTwoNearPerfectWith_ordered_one_two_pow_mul_prime_sq hp h
    exact ⟨hn36, rfl, rfl, rfl, by norm_num⟩
  · obtain ⟨hn36, rfl, rfl, rfl⟩ :=
      eq_thirty_six_of_isTwoNearPerfectWith_ordered_one_two_pow_mul_prime_sq hp h.symm
    exact ⟨hn36, rfl, rfl, rfl, pair_eq_pair_iff.mpr (Or.inr ⟨by norm_num, rfl⟩)⟩

/-- Complete Case 3 classification: if `2 ^ k * p ^ 2` (`p` prime) is `2`-near-perfect with
`d₁` of Type I and `d₂` of Type III, then `2 ^ k * p ^ 2 = 36`, `k = 2`, `p = 3`, `d₁ = 1`,
and `d₂ = 18`. -/
theorem eq_thirty_six_of_isTwoNearPerfectWith_of_typeI_of_typeIII {p k d₁ d₂ : ℕ} (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2))
    (hd₁ : IsTwoPowPrimeSqTypeI k d₁) (hd₂ : IsTwoPowPrimeSqTypeIII k p d₂) :
    2 ^ k * p ^ 2 = 36 ∧ k = 2 ∧ p = 3 ∧ d₁ = 1 ∧ d₂ = 18 := by
  obtain ⟨b, _, _, rfl | rfl⟩ := isTwoPowPrimeSqTypeIII_iff.mp hd₂
  · exact absurd h (not_isTwoNearPerfectWith_of_typeI_two_pow_mul_prime hp hd₁)
  · have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, 2 ^ b * p ^ 2, h⟩
    have hodd₁ : Odd d₁ := (h.symm.even_iff_odd_of_even hp hp2 (by decide)).mp hd₂.even
    have hd₁_eq : d₁ = 1 := hd₁.eq_one_of_odd hodd₁
    subst hd₁_eq
    obtain ⟨hn36, rfl, rfl, rfl⟩ :=
      eq_thirty_six_of_isTwoNearPerfectWith_ordered_one_two_pow_mul_prime_sq hp h
    exact ⟨hn36, rfl, rfl, rfl, by norm_num⟩

/-- Symmetric Case 3 classification: if `2 ^ k * p ^ 2` (`p` prime) is `2`-near-perfect with
`d₁` of Type III and `d₂` of Type I, then `2 ^ k * p ^ 2 = 36`, `k = 2`, `p = 3`, `d₁ = 18`,
and `d₂ = 1`. -/
theorem eq_thirty_six_of_isTwoNearPerfectWith_of_typeIII_of_typeI {p k d₁ d₂ : ℕ} (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2))
    (hd₁ : IsTwoPowPrimeSqTypeIII k p d₁) (hd₂ : IsTwoPowPrimeSqTypeI k d₂) :
    2 ^ k * p ^ 2 = 36 ∧ k = 2 ∧ p = 3 ∧ d₁ = 18 ∧ d₂ = 1 := by
  obtain ⟨hn36, hk, hp3, hd₂_eq, hd₁_eq⟩ :=
    eq_thirty_six_of_isTwoNearPerfectWith_of_typeI_of_typeIII hp h.symm hd₂ hd₁
  exact ⟨hn36, hk, hp3, hd₁_eq, hd₂_eq⟩

end Case3Proposition12

section Case5Proposition13

/-- `200 = 2 ^ 3 * 5 ^ 2` is `2`-near-perfect with omitted divisors `25` and `40`. -/
theorem isTwoNearPerfectWith_twenty_five_forty_two_hundred : IsTwoNearPerfectWith 25 40 200 := by
  rw [isTwoNearPerfectWith_iff, ArithmeticFunction.sigma_one_apply]; decide

/-- `200` is `2`-near-perfect. -/
theorem isTwoNearPerfect_two_hundred : IsTwoNearPerfect 200 :=
  ⟨25, 40, isTwoNearPerfectWith_twenty_five_forty_two_hundred⟩

private theorem case5_subcase1_impossible {b k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (h : IsTwoNearPerfectWith p (2 ^ b * p) (2 ^ k * p ^ 2)) : False := by
  have hfund := h.two_pow_mul_odd_prime_sq_fundamental_int_eq hp hp2
  push_cast at hfund
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  set X : ℤ := (2 : ℤ) ^ k - (2 : ℤ) ^ b' with hX_def
  have h2b_le_2k : 2 * (2 : ℤ) ^ b' ≤ (2 : ℤ) ^ k := by
    have := pow_le_pow_right₀ (a := (2 : ℤ)) (by decide) hbk
    rwa [_root_.pow_succ'] at this
  have h2b'_pos : (1 : ℤ) ≤ (2 : ℤ) ^ b' := one_le_pow₀ (by decide)
  have hX_nonneg : 0 ≤ X := by linarith
  have hsq : IsSquare (X ^ 2 + (2 : ℤ) ^ (b' + 1)) := by
    refine ⟨(p : ℤ) - (X - 1), ?_⟩
    have hk1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    have hb_step : (2 : ℤ) ^ (b' + 1) = 2 * (2 : ℤ) ^ b' := by ring
    nlinarith
  apply not_isSquare_int_of_sq_lt_lt hX_nonneg _ _ hsq
  · have : (0 : ℤ) < (2 : ℤ) ^ (b' + 1) := pow_pos (by decide) _
    linarith
  · have hb_step : (2 : ℤ) ^ (b' + 1) = 2 * (2 : ℤ) ^ b' := by ring
    nlinarith

private theorem case5_subcase2_impossible {b k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (h : IsTwoNearPerfectWith p (2 ^ b * p ^ 2) (2 ^ k * p ^ 2)) : False := by
  have hfund := h.two_pow_mul_odd_prime_sq_fundamental_int_eq hp hp2
  push_cast at hfund
  set S : ℤ := ((2 : ℤ) ^ b + 1) * (p : ℤ) - ((2 : ℤ) ^ k - 1) with hS_def
  have hS_sq : S ^ 2 = (2 : ℤ) ^ b * ((2 : ℤ) ^ (2 * k - b) + (2 : ℤ) ^ (k + 1) - 1) := by
    have h2kb : ((2 : ℤ) ^ k) ^ 2 = (2 : ℤ) ^ b * (2 : ℤ) ^ (2 * k - b) := by
      rw [← pow_add, show b + (2 * k - b) = 2 * k by omega, ← pow_mul]; ring_nf
    have hk1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    have hp_eq : ((2 : ℤ) ^ b + 1) * (p : ℤ) ^ 2 =
        ((2 : ℤ) ^ (k + 1) - 2) * (p : ℤ) + ((2 : ℤ) ^ (k + 1) - 1) := by linarith
    calc S ^ 2
        = ((2 : ℤ) ^ b + 1) * (((2 : ℤ) ^ b + 1) * (p : ℤ) ^ 2) -
            2 * ((2 : ℤ) ^ b + 1) * ((2 : ℤ) ^ k - 1) * (p : ℤ) +
            ((2 : ℤ) ^ k - 1) ^ 2 := by rw [hS_def]; ring
      _ = ((2 : ℤ) ^ b + 1) * (((2 : ℤ) ^ (k + 1) - 2) * (p : ℤ) + ((2 : ℤ) ^ (k + 1) - 1)) -
            2 * ((2 : ℤ) ^ b + 1) * ((2 : ℤ) ^ k - 1) * (p : ℤ) +
            ((2 : ℤ) ^ k - 1) ^ 2 := by rw [hp_eq]
      _ = ((2 : ℤ) ^ k) ^ 2 + (2 : ℤ) ^ b * (2 * (2 : ℤ) ^ k - 1) := by rw [hk1]; ring
      _ = (2 : ℤ) ^ b * ((2 : ℤ) ^ (2 * k - b) + (2 : ℤ) ^ (k + 1) - 1) := by
            rw [h2kb, hk1]; ring
  rcases Nat.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have h2m_sq : (2 : ℤ) ^ (m + m) = ((2 : ℤ) ^ m) ^ 2 := by rw [pow_add]; ring
    have hdvd_S : (2 : ℤ) ^ m ∣ S := by
      apply two_pow_dvd_of_sq_dvd_sq
      refine ⟨(2 : ℤ) ^ (2 * k - (m + m)) + (2 : ℤ) ^ (k + 1) - 1, ?_⟩
      rw [hS_sq, h2m_sq]
    obtain ⟨q, hq⟩ := hdvd_S
    have hne : ((2 : ℤ) ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero m (by decide))
    have hq_sq : q ^ 2 = (2 : ℤ) ^ (2 * k - (m + m)) + (2 : ℤ) ^ (k + 1) - 1 := by
      apply mul_left_cancel₀ hne
      calc ((2 : ℤ) ^ m) ^ 2 * q ^ 2 = S ^ 2 := by rw [hq]; ring
        _ = ((2 : ℤ) ^ m) ^ 2 * ((2 : ℤ) ^ (2 * k - (m + m)) + (2 : ℤ) ^ (k + 1) - 1) := by
              rw [hS_sq, h2m_sq]
    obtain ⟨u, hu⟩ : ∃ u, 2 * k - (m + m) = u + 2 := ⟨2 * k - (m + m) - 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, k + 1 = v + 2 := ⟨k - 1, by omega⟩
    apply not_isSquare_int_of_emod_four (D := q ^ 2) _ ⟨q, by ring⟩
    right
    rw [hq_sq, hu, hv]
    have h1 : (2 : ℤ) ^ (u + 2) = 4 * (2 : ℤ) ^ u := by ring
    have h2 : (2 : ℤ) ^ (v + 2) = 4 * (2 : ℤ) ^ v := by ring
    omega
  · have h2m1_sq : (2 : ℤ) ^ (2 * m + 1) = ((2 : ℤ) ^ m) ^ 2 * 2 := by
      rw [show 2 * m + 1 = (m + m) + 1 by omega, pow_add, pow_add]; ring
    have hdvd_S : (2 : ℤ) ^ m ∣ S := by
      apply two_pow_dvd_of_sq_dvd_sq
      refine ⟨2 * ((2 : ℤ) ^ (2 * k - (2 * m + 1)) + (2 : ℤ) ^ (k + 1) - 1), ?_⟩
      rw [hS_sq, h2m1_sq]; ring
    obtain ⟨q, hq⟩ := hdvd_S
    have hne : ((2 : ℤ) ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero m (by decide))
    have hq_sq : q ^ 2 = 2 * ((2 : ℤ) ^ (2 * k - (2 * m + 1)) + (2 : ℤ) ^ (k + 1) - 1) := by
      apply mul_left_cancel₀ hne
      calc ((2 : ℤ) ^ m) ^ 2 * q ^ 2 = S ^ 2 := by rw [hq]; ring
        _ = ((2 : ℤ) ^ m) ^ 2 *
              (2 * ((2 : ℤ) ^ (2 * k - (2 * m + 1)) + (2 : ℤ) ^ (k + 1) - 1)) := by
              rw [hS_sq, h2m1_sq]; ring
    obtain ⟨u, hu⟩ : ∃ u, 2 * k - (2 * m + 1) = u + 1 := ⟨2 * k - (2 * m + 1) - 1, by omega⟩
    apply not_isSquare_int_of_emod_four (D := q ^ 2) _ ⟨q, by ring⟩
    left
    rw [hq_sq, hu]
    have h1 : (2 : ℤ) ^ (u + 1) = 2 * (2 : ℤ) ^ u := by ring
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    omega

private theorem case5_subcase3_eq {b k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (h : IsTwoNearPerfectWith (p ^ 2) (2 ^ b * p) (2 ^ k * p ^ 2)) :
    k = 3 ∧ p = 5 ∧ b = 3 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hfund := h.two_pow_mul_odd_prime_sq_fundamental_int_eq hp hp2
  push_cast at hfund
  by_cases hb_eq1 : b = 1
  · exfalso
    subst hb_eq1
    norm_num at hfund
    have hfac : ((p : ℤ) + 1) * (2 * (p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1)) = 0 := by nlinarith
    have hp1_ne : (p : ℤ) + 1 ≠ 0 := by positivity
    have hzero := (_root_.mul_eq_zero.mp hfac).resolve_left hp1_ne
    have hk_even : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    omega
  · have hb2 : 2 ≤ b := by omega
    set x : ℤ := (2 : ℤ) ^ (k + 1) with hx_def
    set D : ℤ :=
      x ^ 2 - 2 * x * ((2 : ℤ) ^ b - 3) + (2 : ℤ) ^ (2 * b) + 2 * (2 : ℤ) ^ b - 7 with hD_def
    set s : ℤ := 4 * (p : ℤ) - (x - (2 : ℤ) ^ b - 1) with hs_def
    set r : ℤ := |s|
    have hr_nonneg : 0 ≤ r := abs_nonneg s
    have h2b_sq : ((2 : ℤ) ^ b) ^ 2 = (2 : ℤ) ^ (2 * b) := by
      rw [← pow_mul]; ring_nf
    have hr_sq : r ^ 2 = D := by
      have : r * r = s * s := abs_mul_abs_self s
      nlinarith
    have h2b_ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ b :=
      le_trans (by decide : (4 : ℤ) ≤ (2 : ℤ) ^ 2) (pow_le_pow_right₀ (by decide) hb2)
    have h2b_lt_x : (2 : ℤ) ^ b < x :=
      pow_lt_pow_right₀ (by decide) (by omega)
    have hr_gt3 : x - (2 : ℤ) ^ b + 3 < r := by
      have hsq_lt : (x - (2 : ℤ) ^ b + 3) ^ 2 < r ^ 2 := by nlinarith
      nlinarith
    have hr_ne4 : r ≠ x - (2 : ℤ) ^ b + 4 := by
      intro heq_r
      obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have hs_odd : Odd s :=
        ⟨2 * (p : ℤ) - (2 : ℤ) ^ k + (2 : ℤ) ^ c, by rw [hs_def, hx_def, hc]; ring⟩
      have heven_r2 : Even ((x - (2 : ℤ) ^ b + 4) ^ 2) :=
        ⟨2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ c + 2) ^ 2, by rw [hx_def, hc]; ring⟩
      rw [← heq_r] at heven_r2
      have hs_sq_odd : Odd (r ^ 2) := by
        rw [sq_abs]; exact hs_odd.pow
      exact Int.not_even_iff_odd.mpr hs_sq_odd heven_r2
    have hr_ge5 : x - (2 : ℤ) ^ b + 5 ≤ r := by omega
    have hD_ge5 : (x - (2 : ℤ) ^ b + 5) ^ 2 ≤ D := by nlinarith
    have hx_bound : x + 8 ≤ 3 * (2 : ℤ) ^ b := by nlinarith
    have hbk_eq : b = k := by
      by_contra hne
      have hlt : b + 2 ≤ k + 1 := by omega
      have h4 : 4 * (2 : ℤ) ^ b ≤ x := by
        have := pow_le_pow_right₀ (a := (2 : ℤ)) (by decide) hlt
        rw [hx_def]
        have hrew : (2 : ℤ) ^ (b + 2) = 4 * (2 : ℤ) ^ b := by ring
        linarith
      linarith
    subst hbk_eq
    have hp2_eq : (2 : ℤ) ^ b * ((p : ℤ) + 2) = 2 * (p : ℤ) ^ 2 + (p : ℤ) + 1 := by
      have hx : x = 2 * (2 : ℤ) ^ b := by rw [hx_def]; ring
      calc (2 : ℤ) ^ b * ((p : ℤ) + 2)
          = (-(p : ℤ) ^ 2 + (2 * (2 : ℤ) ^ b - 1) * (p : ℤ) + (2 * (2 : ℤ) ^ b - 1)) -
              ((p : ℤ) ^ 2 + (2 : ℤ) ^ b * (p : ℤ)) +
              (2 * (p : ℤ) ^ 2 + (p : ℤ) + 1) := by ring
        _ = 2 * (p : ℤ) ^ 2 + (p : ℤ) + 1 := by rw [← hx, ← hfund]; ring
    have hdvd7 : ((p : ℤ) + 2) ∣ 7 :=
      ⟨(2 : ℤ) ^ b - (2 * (p : ℤ) - 3), by
        calc (7 : ℤ)
            = (2 * (p : ℤ) ^ 2 + (p : ℤ) + 1) - (2 * (p : ℤ) - 3) * ((p : ℤ) + 2) := by ring
          _ = ((p : ℤ) + 2) * ((2 : ℤ) ^ b - (2 * (p : ℤ) - 3)) := by rw [← hp2_eq]; ring⟩
    have hp_le5 : (p : ℤ) + 2 ≤ 7 := Int.le_of_dvd (by norm_num) hdvd7
    obtain ⟨m, hm⟩ := hp_odd
    have hp_35 : p = 3 ∨ p = 5 := by omega
    rcases hp_35 with rfl | rfl
    · exfalso
      obtain ⟨u, hu⟩ := hdvd7
      omega
    · norm_num at hp2_eq
      have hb_pow8 : (2 : ℤ) ^ b = 8 := by linarith
      have hb_eq3 : b = 3 := by
        by_cases hle : b ≤ 2
        · have := pow_le_pow_right₀ (a := (2 : ℤ)) (by decide) hle
          norm_num at this; omega
        · by_cases hge : 4 ≤ b
          · have := le_trans (by decide : (16 : ℤ) ≤ (2 : ℤ) ^ 4)
              (pow_le_pow_right₀ (by decide) hge)
            omega
          · omega
      exact ⟨hb_eq3, rfl, hb_eq3⟩

private theorem case5_subcase4_impossible {b k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (h : IsTwoNearPerfectWith (p ^ 2) (2 ^ b * p ^ 2) (2 ^ k * p ^ 2)) : False := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hfund := h.two_pow_mul_odd_prime_sq_fundamental_int_eq hp hp2
  push_cast at hfund
  have heq : (2 : ℤ) ^ (k + 1) * ((p : ℤ) + 1) =
      ((2 : ℤ) ^ b + 2) * (p : ℤ) ^ 2 + (p : ℤ) + 1 := by linarith
  set z : ℤ := (2 : ℤ) ^ (k + 1) - 1 - ((2 : ℤ) ^ b + 2) * ((p : ℤ) - 1) with hz_def
  have hz_eq : z * ((p : ℤ) + 1) = (2 : ℤ) ^ b + 2 := by
    calc z * ((p : ℤ) + 1)
        = (2 : ℤ) ^ (k + 1) * ((p : ℤ) + 1) - ((p : ℤ) + 1) -
            ((2 : ℤ) ^ b + 2) * ((p : ℤ) ^ 2 - 1) := by rw [hz_def]; ring
      _ = (2 : ℤ) ^ b + 2 := by rw [heq]; ring
  have hz_pos : 1 ≤ z := by
    have : (0 : ℤ) < (2 : ℤ) ^ b + 2 := by positivity
    have : (0 : ℤ) < (p : ℤ) + 1 := by positivity
    nlinarith
  by_cases hb_eq1 : b = 1
  · subst hb_eq1
    norm_num at hz_eq
    have hp_eq3 : p = 3 := by nlinarith
    subst hp_eq3
    norm_num at heq
    exact two_pow_ne_of_between 3 10 (by decide) (by decide) (by linarith)
  · have hb2 : 2 ≤ b := by omega
    have hz_odd : Odd z := by
      rcases Int.even_or_odd z with ⟨w, hw⟩ | hodd
      · exfalso
        obtain ⟨m, rfl⟩ := hp_odd
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
        have h4 : (2 : ℤ) ^ (c + 2) + 2 = 4 * (2 : ℤ) ^ c + 2 := by ring
        have hw' : z * ((↑(2 * m + 1) : ℤ) + 1) = 4 * (w * ((m : ℤ) + 1)) := by
          rw [hw]; push_cast; ring
        omega
      · exact hodd
    have hdvd_2b : (2 : ℤ) ^ b ∣ 2 * (p : ℤ) ^ 2 + (p : ℤ) + 1 := by
      obtain ⟨d, hd⟩ : ∃ d, k + 1 = b + d := ⟨k + 1 - b, by omega⟩
      refine ⟨(2 : ℤ) ^ d * ((p : ℤ) + 1) - (p : ℤ) ^ 2, ?_⟩
      rw [hd, pow_add] at heq
      linarith
    by_cases hp_small : p ≤ 5
    · obtain ⟨m, hm⟩ := hp_odd
      have hp_35 : p = 3 ∨ p = 5 := by omega
      rcases hp_35 with rfl | rfl
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
        have : (2 : ℤ) ^ (c + 2) + 2 = 4 * (2 : ℤ) ^ c + 2 := by ring
        omega
      · norm_num at hdvd_2b hz_eq heq
        have hb_le3 : b ≤ 3 := by
          by_contra hgt
          obtain ⟨c, rfl⟩ : ∃ c, b = c + 4 := ⟨b - 4, by omega⟩
          have h16 : (16 : ℤ) ∣ 56 :=
            dvd_trans ⟨(2 : ℤ) ^ c, by ring⟩ hdvd_2b
          norm_num at h16
        have hb_23 : b = 2 ∨ b = 3 := by omega
        rcases hb_23 with rfl | rfl
        · norm_num at heq
          exact two_pow_ne_of_between 4 26 (by decide) (by decide) (by linarith)
        · norm_num at hz_eq
          omega
    · have hp7 : 7 ≤ p := by
        have hp6 : p ≠ 6 := fun e ↦ absurd (e ▸ hp) (by decide)
        omega
      have hdvd_lin : (z * (p : ℤ) + z - 2) ∣ 4 * (z + 2 * (p : ℤ) - 1) := by
        obtain ⟨q, hq⟩ := hdvd_2b
        have hzb : z * (p : ℤ) + z - 2 = (2 : ℤ) ^ b := by linarith
        refine ⟨2 * z * q - (4 * (p : ℤ) - 2), ?_⟩
        calc 4 * (z + 2 * (p : ℤ) - 1)
            = 2 * z * (2 * (p : ℤ) ^ 2 + (p : ℤ) + 1) -
                (4 * (p : ℤ) - 2) * (z * (p : ℤ) + z - 2) := by ring
          _ = 2 * z * ((2 : ℤ) ^ b * q) - (4 * (p : ℤ) - 2) * (2 : ℤ) ^ b := by rw [hq, hzb]
          _ = (z * (p : ℤ) + z - 2) * (2 * z * q - (4 * (p : ℤ) - 2)) := by rw [hzb]; ring
      obtain ⟨m, hm_eq⟩ := hdvd_lin
      have hden_pos : 0 < z * (p : ℤ) + z - 2 := by nlinarith
      have hnum_pos : 0 < 4 * (z + 2 * (p : ℤ) - 1) := by linarith
      have hm_pos : 1 ≤ m := by nlinarith
      by_cases hm1 : m = 1
      · rw [hm1, mul_one] at hm_eq
        have h22 : (z - 8) * ((p : ℤ) - 3) = 22 := by linarith
        have hz_lo : 9 ≤ z := by nlinarith
        have hz_hi : z ≤ 13 := by nlinarith
        obtain ⟨t, ht⟩ := hz_odd
        have hz_cases : z = 9 ∨ z = 11 ∨ z = 13 := by omega
        rcases hz_cases with hz9 | hz11 | hz13
        · rw [hz9] at h22
          have hp25 : p = 25 := by omega
          exact absurd (hp25 ▸ hp) (by decide)
        · rw [hz11] at h22; omega
        · rw [hz13] at h22; omega
      · have hm2 : 2 ≤ m := by omega
        have hz_ineq : z * ((p : ℤ) - 1) ≤ 4 * (p : ℤ) := by nlinarith
        have hz_lt5 : z < 5 := by nlinarith
        obtain ⟨t, ht⟩ := hz_odd
        have hz_13 : z = 1 ∨ z = 3 := by omega
        rcases hz_13 with hz1 | hz3
        · rw [hz1] at hm_eq
          have hdvd8 : ((p : ℤ) - 1) ∣ 8 := ⟨m - 8, by linarith⟩
          have hp_le9 : (p : ℤ) - 1 ≤ 8 := Int.le_of_dvd (by norm_num) hdvd8
          obtain ⟨u, hu⟩ := hp_odd
          have hp_79 : p = 7 ∨ p = 9 := by omega
          rcases hp_79 with rfl | rfl
          · obtain ⟨w, hw⟩ := hdvd8; omega
          · exact absurd hp (by decide)
        · rw [hz3] at hm_eq
          have hdvd16 : (3 * (p : ℤ) + 1) ∣ 16 := ⟨3 * m - 8, by linarith⟩
          have hle16 := Int.le_of_dvd (by norm_num) hdvd16
          omega

/-- Case 5 classification (with explicit odd-prime hypothesis): if `n = 2 ^ k * p ^ 2` with `p`
an odd prime is `2`-near-perfect with `d₁` of Type II and `d₂` of Type III, then `n = 200`,
`k = 3`, `p = 5`, `d₁ = 25`, and `d₂ = 40`. -/
theorem eq_two_hundred_of_isTwoNearPerfectWith_odd_prime_of_typeII_of_typeIII {n k p d₁ d₂ : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p ^ 2)
    (hd₁ : IsTwoPowPrimeSqTypeII p d₁) (hd₂ : IsTwoPowPrimeSqTypeIII k p d₂) :
    n = 200 ∧ k = 3 ∧ p = 5 ∧ d₁ = 25 ∧ d₂ = 40 := by
  subst hn
  obtain ⟨b, hb1, hbk, hd₂_cases⟩ := isTwoPowPrimeSqTypeIII_iff.mp hd₂
  rcases isTwoPowPrimeSqTypeII_iff.mp hd₁ with hd₁_eq | hd₁_eq <;>
    rcases hd₂_cases with hd₂_eq | hd₂_eq
  · subst hd₁_eq hd₂_eq
    exact False.elim (case5_subcase1_impossible hp hp2 hb1 hbk h)
  · subst hd₁_eq hd₂_eq
    exact False.elim (case5_subcase2_impossible hp hp2 hb1 hbk h)
  · subst hd₁_eq hd₂_eq
    obtain ⟨rfl, rfl, rfl⟩ := case5_subcase3_eq hp hp2 hb1 hbk h
    exact ⟨by norm_num, rfl, rfl, by norm_num, by norm_num⟩
  · subst hd₁_eq hd₂_eq
    exact False.elim (case5_subcase4_impossible hp hp2 hb1 hbk h)

/-- Case 5 classification: if `n = 2 ^ k * p ^ 2` (`p` prime) is `2`-near-perfect with `d₁` of
Type II and `d₂` of Type III, then `n = 200`, `k = 3`, `p = 5`, `d₁ = 25`, and `d₂ = 40`. -/
theorem eq_two_hundred_of_isTwoNearPerfectWith_of_typeII_of_typeIII {n k p d₁ d₂ : ℕ}
    (hp : p.Prime) (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p ^ 2)
    (hd₁ : IsTwoPowPrimeSqTypeII p d₁) (hd₂ : IsTwoPowPrimeSqTypeIII k p d₂) :
    n = 200 ∧ k = 3 ∧ p = 5 ∧ d₁ = 25 ∧ d₂ = 40 :=
  eq_two_hundred_of_isTwoNearPerfectWith_odd_prime_of_typeII_of_typeIII hp
    (IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, d₂, hn ▸ h⟩) h hn hd₁ hd₂

/-- Symmetric Case 5 classification: if `n = 2 ^ k * p ^ 2` (`p` prime) is `2`-near-perfect with
`d₁` of Type III and `d₂` of Type II, then `n = 200`, `k = 3`, `p = 5`, `d₁ = 40`, and
`d₂ = 25`. -/
theorem eq_two_hundred_of_isTwoNearPerfectWith_of_typeIII_of_typeII {n k p d₁ d₂ : ℕ}
    (hp : p.Prime) (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p ^ 2)
    (hd₁ : IsTwoPowPrimeSqTypeIII k p d₁) (hd₂ : IsTwoPowPrimeSqTypeII p d₂) :
    n = 200 ∧ k = 3 ∧ p = 5 ∧ d₁ = 40 ∧ d₂ = 25 := by
  obtain ⟨hn200, hk, hp5, hd₂_eq, hd₁_eq⟩ :=
    eq_two_hundred_of_isTwoNearPerfectWith_of_typeII_of_typeIII hp h.symm hn hd₂ hd₁
  exact ⟨hn200, hk, hp5, hd₁_eq, hd₂_eq⟩

end Case5Proposition13

section MainClassification

/-- Full witness-pair classification of `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)` for a prime
`p`: the only solutions are `(k, p, {d₁, d₂}) = (1, 3, {1, 2})` ($n = 18$),
`(2, 3, {1, 18})` ($n = 36$), and `(3, 5, {25, 40})` ($n = 200$). -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_sq_iff {d₁ d₂ k p : ℕ} (hp : p.Prime) :
    IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2) ↔
      (k = 1 ∧ p = 3 ∧ ({d₁, d₂} : Finset ℕ) = {1, 2}) ∨
        (k = 2 ∧ p = 3 ∧ ({d₁, d₂} : Finset ℕ) = {1, 18}) ∨
        (k = 3 ∧ p = 5 ∧ ({d₁, d₂} : Finset ℕ) = {25, 40}) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ht₁ := divisor_types_of_mem_divisors_two_pow_mul_prime_sq hp h.left_mem_divisors
    have ht₂ := divisor_types_of_mem_divisors_two_pow_mul_prime_sq hp h.right_mem_divisors
    rcases ht₁ with hI₁ | hII₁ | hIII₁ <;> rcases ht₂ with hI₂ | hII₂ | hIII₂
    · obtain ⟨_, rfl, rfl, hpair⟩ :=
        eq_eighteen_of_isTwoNearPerfectWith_of_typeI_of_typeI hp h rfl hI₁ hI₂
      exact Or.inl ⟨rfl, rfl, hpair⟩
    · exact False.elim (not_isTwoNearPerfectWith_of_typeI_of_typeII hp hI₁ hII₂ h)
    · obtain ⟨_, rfl, rfl, rfl, rfl⟩ :=
        eq_thirty_six_of_isTwoNearPerfectWith_of_typeI_of_typeIII hp h hI₁ hIII₂
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact False.elim (not_isTwoNearPerfectWith_of_typeII_of_typeI hp hII₁ hI₂ h)
    · exact False.elim (not_isTwoNearPerfectWith_of_typeII_of_typeII hp hII₁ hII₂ h)
    · obtain ⟨_, rfl, rfl, rfl, rfl⟩ :=
        eq_two_hundred_of_isTwoNearPerfectWith_of_typeII_of_typeIII hp h rfl hII₁ hIII₂
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · obtain ⟨_, rfl, rfl, rfl, rfl⟩ :=
        eq_thirty_six_of_isTwoNearPerfectWith_of_typeIII_of_typeI hp h hIII₁ hI₂
      exact Or.inr (Or.inl ⟨rfl, rfl, pair_eq_pair_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩)
    · obtain ⟨_, rfl, rfl, rfl, rfl⟩ :=
        eq_two_hundred_of_isTwoNearPerfectWith_of_typeIII_of_typeII hp h rfl hIII₁ hII₂
      exact Or.inr (Or.inr ⟨rfl, rfl, pair_eq_pair_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩)
    · exact False.elim (not_isTwoNearPerfectWith_of_typeIII_of_typeIII hp hIII₁ hIII₂ h)
  · rcases h with ⟨rfl, rfl, hpair⟩ | ⟨rfl, rfl, hpair⟩ | ⟨rfl, rfl, hpair⟩
    · rcases pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isTwoNearPerfectWith_one_two_eighteen
      · exact isTwoNearPerfectWith_one_two_eighteen.symm
    · rcases pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isTwoNearPerfectWith_one_eighteen_36
      · exact isTwoNearPerfectWith_one_eighteen_36.symm
    · rcases pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isTwoNearPerfectWith_twenty_five_forty_two_hundred
      · exact isTwoNearPerfectWith_twenty_five_forty_two_hundred.symm

/-- Any `2`-near-perfect number of the form `n = 2 ^ k * p ^ 2` with `p` prime belongs to
`{18, 36, 200}`. -/
theorem isTwoNearPerfectWith_two_pow_mul_prime_sq_mem {n d₁ d₂ k p : ℕ}
    (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p ^ 2) (hp : p.Prime) :
    n ∈ ({18, 36, 200} : Finset ℕ) := by
  subst hn
  rcases (isTwoNearPerfectWith_two_pow_mul_prime_sq_iff hp).mp h with
    ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide

/-- For any prime `p` and `k : ℕ`, `2 ^ k * p ^ 2` is `2`-near-perfect if and only if
`2 ^ k * p ^ 2 ∈ {18, 36, 200}`. -/
theorem isTwoNearPerfect_two_pow_mul_prime_sq_iff {k p : ℕ} (hp : p.Prime) :
    IsTwoNearPerfect (2 ^ k * p ^ 2) ↔ 2 ^ k * p ^ 2 ∈ ({18, 36, 200} : Finset ℕ) := by
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨d₁, d₂, hw⟩ := isTwoNearPerfect_iff.mp h
    exact isTwoNearPerfectWith_two_pow_mul_prime_sq_mem hw rfl hp
  · simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h18 | h36 | h200
    · rw [h18]; exact isTwoNearPerfect_eighteen
    · rw [h36]; exact isTwoNearPerfect_36_prime_sq
    · rw [h200]; exact isTwoNearPerfect_two_hundred

end MainClassification

section OpenConjectures

/-- Conjecture that there are only finitely many `2`-near-perfect numbers of the form
`2 ^ k * p ^ m` with `p` prime and `2 ≤ m`. -/
def TwoPowPrimePowTwoNearPerfectFiniteConjecture : Prop :=
  {n : ℕ | IsTwoNearPerfect n ∧ ∃ k p m : ℕ, p.Prime ∧ 2 ≤ m ∧ n = 2 ^ k * p ^ m}.Finite

theorem twoPowPrimePowTwoNearPerfectFiniteConjecture_def :
    TwoPowPrimePowTwoNearPerfectFiniteConjecture =
      {n : ℕ | IsTwoNearPerfect n ∧
        ∃ k p m : ℕ, p.Prime ∧ 2 ≤ m ∧ n = 2 ^ k * p ^ m}.Finite := rfl

@[simp, grind =] theorem twoPowPrimePowTwoNearPerfectFiniteConjecture_iff :
    TwoPowPrimePowTwoNearPerfectFiniteConjecture ↔
      {n : ℕ | IsTwoNearPerfect n ∧
        ∃ k p m : ℕ, p.Prime ∧ 2 ≤ m ∧ n = 2 ^ k * p ^ m}.Finite := Iff.rfl

/-- Equivalence between `TwoPowPrimePowTwoNearPerfectFiniteConjecture` and finiteness of the set
of parameter triples `(k, p, m)` with `p` prime, `2 ≤ m`, and `2 ^ k * p ^ m` `2`-near-perfect. -/
theorem twoPowPrimePowTwoNearPerfectFiniteConjecture_iff_triples :
    TwoPowPrimePowTwoNearPerfectFiniteConjecture ↔
      {(k, p, m) : ℕ × ℕ × ℕ |
        p.Prime ∧ 2 ≤ m ∧ IsTwoNearPerfect (2 ^ k * p ^ m)}.Finite := by
  rw [twoPowPrimePowTwoNearPerfectFiniteConjecture_iff]
  set S : Set ℕ :=
    {n : ℕ | IsTwoNearPerfect n ∧ ∃ k p m : ℕ, p.Prime ∧ 2 ≤ m ∧ n = 2 ^ k * p ^ m}
  set T : Set (ℕ × ℕ × ℕ) :=
    {(k, p, m) : ℕ × ℕ × ℕ | p.Prime ∧ 2 ≤ m ∧ IsTwoNearPerfect (2 ^ k * p ^ m)}
  set f : ℕ × ℕ × ℕ → ℕ := fun t ↦ 2 ^ t.1 * t.2.1 ^ t.2.2
  refine ⟨fun hS ↦ ?_, fun hT ↦ ?_⟩
  · refine Set.Finite.of_injOn (f := f) (t := S) ?_ ?_ hS
    · rintro ⟨k, p, m⟩ ⟨hp, hm, h2⟩
      exact ⟨h2, k, p, m, hp, hm, rfl⟩
    · rintro ⟨k₁, p₁, m₁⟩ ⟨hp₁, hm₁, h2₁⟩ ⟨k₂, p₂, m₂⟩ ⟨hp₂, _, _⟩ heq
      dsimp [f] at heq
      have hp₁_ne2 : p₁ ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow h2₁
      have hp₁_dvd_lhs : p₁ ∣ 2 ^ k₁ * p₁ ^ m₁ :=
        dvd_mul_of_dvd_right (dvd_pow_self p₁ (by omega)) _
      have hp₁_dvd_rhs : p₁ ∣ 2 ^ k₂ * p₂ ^ m₂ := heq ▸ hp₁_dvd_lhs
      have hcop : p₁.Coprime (2 ^ k₂) :=
        (hp₁.coprime_iff_not_dvd.mpr fun hd ↦
          hp₁_ne2 ((prime_dvd_prime_iff_eq hp₁ prime_two).mp hd)).pow_right k₂
      have hp_eq : p₁ = p₂ :=
        (prime_dvd_prime_iff_eq hp₁ hp₂).mp
          (hp₁.dvd_of_dvd_pow (hcop.dvd_of_dvd_mul_left hp₁_dvd_rhs))
      subst hp_eq
      obtain ⟨rfl, rfl⟩ := (two_pow_mul_odd_prime_pow_inj_iff hp₁ hp₁_ne2).mp heq
      rfl
  · refine (hT.image f).subset ?_
    rintro n ⟨h2, k, p, m, hp, hm, rfl⟩
    exact ⟨(k, p, m), ⟨hp, hm, h2⟩, rfl⟩

/-- Finiteness predicate at a fixed exponent `m`: there are only finitely many `2`-near-perfect
numbers of the form `2 ^ k * p ^ m` with `p` prime. -/
def TwoPowPrimePowTwoNearPerfectFiniteAt (m : ℕ) : Prop :=
  {n : ℕ | IsTwoNearPerfect n ∧ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k * p ^ m}.Finite

theorem twoPowPrimePowTwoNearPerfectFiniteAt_def (m : ℕ) :
    TwoPowPrimePowTwoNearPerfectFiniteAt m =
      {n : ℕ | IsTwoNearPerfect n ∧ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k * p ^ m}.Finite := rfl

@[simp, grind =] theorem twoPowPrimePowTwoNearPerfectFiniteAt_iff {m : ℕ} :
    TwoPowPrimePowTwoNearPerfectFiniteAt m ↔
      {n : ℕ | IsTwoNearPerfect n ∧ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k * p ^ m}.Finite := Iff.rfl

/-- Conjecture that for every fixed `m ≥ 2`, there are only finitely many `2`-near-perfect numbers
of the form `2 ^ k * p ^ m` with `p` prime. -/
def FixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m → TwoPowPrimePowTwoNearPerfectFiniteAt m

theorem fixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture_def :
    FixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture =
      (∀ m : ℕ, 2 ≤ m → TwoPowPrimePowTwoNearPerfectFiniteAt m) := rfl

@[simp, grind =] theorem fixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture_iff :
    FixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture ↔
      ∀ m : ℕ, 2 ≤ m → TwoPowPrimePowTwoNearPerfectFiniteAt m := Iff.rfl

/-- Unconditional implication: finiteness over all `m ≥ 2` jointly implies finiteness for every
fixed `m ≥ 2`. -/
theorem TwoPowPrimePowTwoNearPerfectFiniteConjecture.fixedExp
    (h : TwoPowPrimePowTwoNearPerfectFiniteConjecture) :
    FixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture := by
  rw [fixedExpTwoPowPrimePowTwoNearPerfectFiniteConjecture_iff]
  intro m hm
  rw [twoPowPrimePowTwoNearPerfectFiniteAt_iff]
  exact (twoPowPrimePowTwoNearPerfectFiniteConjecture_iff.mp h).subset
    fun n ⟨h2, k, p, hp, hn⟩ ↦ ⟨h2, k, p, m, hp, hm, hn⟩

/-- At exponent `m = 0`, there are no `2`-near-perfect numbers of the form `2 ^ k * p ^ 0`. -/
theorem setOf_isTwoNearPerfect_two_pow_mul_prime_pow_zero :
    {n : ℕ | IsTwoNearPerfect n ∧ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k * p ^ 0} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro h2 ⟨k, p, _, rfl⟩
  rw [pow_zero, mul_one] at h2
  exact not_isTwoNearPerfect_two_pow k h2

/-- Unconditional finiteness at exponent `m = 0`. -/
theorem twoPowPrimePowTwoNearPerfectFiniteAt_zero : TwoPowPrimePowTwoNearPerfectFiniteAt 0 := by
  rw [twoPowPrimePowTwoNearPerfectFiniteAt_iff,
    setOf_isTwoNearPerfect_two_pow_mul_prime_pow_zero]
  exact Set.finite_empty

/-- Exact determination of the `m = 2` slice: the set of `2`-near-perfect numbers of the form
`2 ^ k * p ^ 2` with `p` prime equals `{18, 36, 200}`. -/
theorem setOf_isTwoNearPerfect_two_pow_mul_prime_sq :
    {n : ℕ | IsTwoNearPerfect n ∧ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k * p ^ 2} =
      ({18, 36, 200} : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h2, k, p, hp, hn⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · subst hn
    have hfin := (isTwoNearPerfect_two_pow_mul_prime_sq_iff hp).mp h2
    simpa using hfin
  · rcases hmem with rfl | rfl | rfl
    · exact ⟨isTwoNearPerfect_eighteen, 1, 3, prime_three, by norm_num⟩
    · exact ⟨isTwoNearPerfect_36_prime_sq, 2, 3, prime_three, by norm_num⟩
    · exact ⟨isTwoNearPerfect_two_hundred, 3, 5, by decide, by norm_num⟩

/-- Unconditional finiteness at exponent `m = 2`. -/
theorem twoPowPrimePowTwoNearPerfectFiniteAt_two : TwoPowPrimePowTwoNearPerfectFiniteAt 2 := by
  rw [twoPowPrimePowTwoNearPerfectFiniteAt_iff, setOf_isTwoNearPerfect_two_pow_mul_prime_sq]
  exact Set.toFinite _

end OpenConjectures

end Nat
