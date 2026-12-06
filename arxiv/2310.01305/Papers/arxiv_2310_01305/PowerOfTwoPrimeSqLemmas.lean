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

public import PaperLib.NumberTheory.ArithmeticFunction.NearPerfect

/-!
# Lemmas and Early Divisor-Type Cases for $2$-Near-Perfect Numbers of the Form $2^k p^2$

Formalization under standard Lean axioms of the preparatory lemmas, divisor-type taxonomy, and
Cases 1, 2, 4, 6 (together with the complete $j = 1$ elimination in Case 3) from Section 3 of
Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery, and Joshua Zelinsky,
*On 2-Near Perfect Numbers* (`arXiv:2310.01305v1`).

## Main declarations

- **Discriminant sandwich for Case 1**:
  `two_pow_prime_sq_case1_discriminant_int_eq_one`,
  `two_pow_prime_sq_case1_discriminant_eq_one`.
- **Divisibility constraints and non-existence for the $j = 1$ Case 3 equation**:
  `dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_int`,
  `dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_of_odd`,
  `dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two`,
  `two_le_and_le_pred_iff_two_le_and_succ_le`,
  `two_pow_prime_sq_case3_j1_int_ne_of_succ_le`,
  `two_pow_prime_sq_case3_j1_int_ne`,
  `two_pow_prime_sq_case3_j1_ne_of_succ_le`,
  `two_pow_prime_sq_case3_j1_ne`,
  `two_pow_prime_sq_case3_j1_ne_of_le`,
  `not_isTwoNearPerfectWith_one_two_pow_mul_prime_of_two_pow_mul_prime_sq`,
  `not_isTwoNearPerfectWith_two_pow_mul_prime_one_of_two_pow_mul_prime_sq`.
- **Fundamental equation and opposite parity for $n = 2^k p^2$**:
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_int_eq`,
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_add_sq_eq`,
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_opposite_parity`,
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_and_parity`.
- **Divisor types I, II, III of $2^k p^2$ and parity eliminations (Cases 4 and 6)**:
  `IsTwoPowPrimeSqTypeI`, `IsTwoPowPrimeSqTypeII`, `IsTwoPowPrimeSqTypeIII`,
  `mem_divisors_two_pow_mul_prime_sq_iff_types`,
  `divisor_types_of_mem_divisors_two_pow_mul_prime_sq`,
  `not_isTwoNearPerfectWith_of_typeII_of_typeII`,
  `not_isTwoNearPerfectWith_of_typeIII_of_typeIII`.
- **Case 1 ($n = 18$), Case 2 non-existence, and Type I vs $2^b p$ elimination**:
  `isTwoNearPerfectWith_one_two_eighteen`, `isTwoNearPerfect_eighteen`,
  `eq_eighteen_of_isTwoNearPerfectWith_odd_prime_of_typeI_of_typeI`,
  `eq_eighteen_of_isTwoNearPerfectWith_of_typeI_of_typeI`,
  `not_isTwoNearPerfectWith_of_typeI_of_typeII`,
  `not_isTwoNearPerfectWith_of_typeII_of_typeI`,
  `not_isTwoNearPerfectWith_of_typeI_two_pow_mul_prime`,
  `not_isTwoNearPerfectWith_two_pow_mul_prime_of_typeI`.

## Source correspondence

`main.tex` (Section 3, lines 171–325):
- Lemma 4 (`main.tex:177–207`):
  `two_pow_prime_sq_case1_discriminant_int_eq_one`,
  `two_pow_prime_sq_case1_discriminant_eq_one`.
- Lemma 5 (`main.tex:211–221`):
  `dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_int`,
  `dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_of_odd`,
  `dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two`.
- Lemma 6 (`main.tex:223–230`) and $j = 1$ Case 3 completion:
  `two_le_and_le_pred_iff_two_le_and_succ_le`,
  `two_pow_prime_sq_case3_j1_int_ne_of_succ_le`, `two_pow_prime_sq_case3_j1_int_ne`,
  `two_pow_prime_sq_case3_j1_ne_of_succ_le`, `two_pow_prime_sq_case3_j1_ne`,
  `two_pow_prime_sq_case3_j1_ne_of_le`,
  `not_isTwoNearPerfectWith_one_two_pow_mul_prime_of_two_pow_mul_prime_sq`,
  `not_isTwoNearPerfectWith_two_pow_mul_prime_one_of_two_pow_mul_prime_sq`.
- Lemma 7 (`main.tex:234–243`):
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_int_eq`,
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_add_sq_eq`,
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_opposite_parity`,
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_and_parity`.
- Divisor types I, II, III and Cases 4 & 6 (`main.tex:246–265`):
  `IsTwoPowPrimeSqTypeI`, `IsTwoPowPrimeSqTypeII`, `IsTwoPowPrimeSqTypeIII`,
  `mem_divisors_two_pow_mul_prime_sq_iff_types`,
  `divisor_types_of_mem_divisors_two_pow_mul_prime_sq`,
  `not_isTwoNearPerfectWith_of_typeII_of_typeII`,
  `not_isTwoNearPerfectWith_of_typeIII_of_typeIII`.
- Proposition 8 (`main.tex:267–283`, Case 1):
  `isTwoNearPerfectWith_one_two_eighteen`, `isTwoNearPerfect_eighteen`,
  `eq_eighteen_of_isTwoNearPerfectWith_odd_prime_of_typeI_of_typeI`,
  `eq_eighteen_of_isTwoNearPerfectWith_of_typeI_of_typeI`.
- Proposition 9 (`main.tex:285–324`, Case 2):
  `not_isTwoNearPerfectWith_of_typeI_of_typeII`,
  `not_isTwoNearPerfectWith_of_typeII_of_typeI`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_01305

open Nat Finset

section SquareSandwichHelpers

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

end SquareSandwichHelpers

section DiscriminantLemma

/-- If `a ≤ k` and `(2 : ℤ) ^ (2 * k + 2) + (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (a + 2) - 7` is a square
in `ℤ`, then `k = 1` and `a = 1`. -/
theorem two_pow_prime_sq_case1_discriminant_int_eq_one {a k : ℕ} (hak : a ≤ k)
    (hD : IsSquare ((2 : ℤ) ^ (2 * k + 2) + (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (a + 2) - 7)) :
    k = 1 ∧ a = 1 := by
  set D : ℤ := (2 : ℤ) ^ (2 * k + 2) + (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (a + 2) - 7 with hD_def
  have h2k_sq : ((2 : ℤ) ^ (k + 1)) ^ 2 = (2 : ℤ) ^ (2 * k + 2) := by
    rw [← pow_mul]; ring_nf
  have h2a_pos : (0 : ℤ) < (2 : ℤ) ^ (a + 2) := pow_pos (by decide) _
  have h2k1_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := pow_nonneg (by decide) _
  obtain hlt | heq_ak := hak.lt_or_eq
  · exfalso
    by_cases hk2 : 2 ≤ k
    · apply not_isSquare_int_of_sq_lt_lt h2k1_nonneg _ _ hD
      · have ha_le : (2 : ℤ) ^ (a + 2) ≤ (2 : ℤ) ^ (k + 1) :=
          pow_le_pow_right₀ (by decide) (by omega)
        have hk_ge : (8 : ℤ) ≤ (2 : ℤ) ^ (k + 1) :=
          le_trans (by decide : (8 : ℤ) ≤ (2 : ℤ) ^ 3)
            (pow_le_pow_right₀ (by decide) (by omega))
        have hstep : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
        linarith
      · have hstep : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
        nlinarith
    · have hk1 : k = 1 := by omega
      have ha0 : a = 0 := by omega
      subst hk1 ha0
      exact not_isSquare_int_of_sq_lt_lt (x := 3) (by decide) (by decide) (by decide) hD
  · rw [heq_ak] at hD_def
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨r, hr⟩ := hD
      have : (0 : ℤ) ≤ r * r := mul_self_nonneg r
      norm_num [hD_def] at hr
      omega
    · by_cases hk1 : k = 1
      · exact ⟨hk1, heq_ak.trans hk1⟩
      · exfalso
        have hk2 : 2 ≤ k := by omega
        have hx : (0 : ℤ) ≤ (2 : ℤ) ^ (k + 1) - 1 := by
          have : (1 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := one_le_pow₀ (by decide)
          linarith
        apply not_isSquare_int_of_sq_lt_lt hx _ _ hD
        · have hk_ge : (16 : ℤ) ≤ (2 : ℤ) ^ (k + 2) :=
            le_trans (by decide : (16 : ℤ) ≤ (2 : ℤ) ^ 4)
              (pow_le_pow_right₀ (by decide) (by omega))
          have hstep : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
          nlinarith
        · rw [sub_add_cancel]
          linarith

/-- For positive natural numbers `a` and `k` with `a ≤ k`, if
`2 ^ (2 * k + 2) + 2 ^ (k + 2) - 2 ^ (a + 2) - 7` is a perfect square in `ℕ`, then `k = 1` and
`a = 1`. -/
theorem two_pow_prime_sq_case1_discriminant_eq_one {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hak : a ≤ k) (hD : IsSquare (2 ^ (2 * k + 2) + 2 ^ (k + 2) - 2 ^ (a + 2) - 7)) :
    k = 1 ∧ a = 1 := by
  obtain ⟨r, hr⟩ := hD
  have ha_le : 2 ^ (a + 2) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk_ge : 16 ≤ 2 ^ (2 * k + 2) :=
    le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
  have ha_ge : 8 ≤ 2 ^ (a + 2) :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  refine two_pow_prime_sq_case1_discriminant_int_eq_one hak ⟨(r : ℤ), ?_⟩
  zify [show 2 ^ (a + 2) ≤ 2 ^ (2 * k + 2) + 2 ^ (k + 2) by omega,
    show 7 ≤ 2 ^ (2 * k + 2) + 2 ^ (k + 2) - 2 ^ (a + 2) by omega] at hr
  exact hr

end DiscriminantLemma

section Case3J1Lemmas

/-- For `b k : ℕ` and an odd integer `p`, if
`(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1` in `ℤ`,
then `p ∣ 2 ^ k - 1` and `(p + 1) ∣ 2 ^ b - 2`. -/
theorem dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_int {b k : ℕ} {p : ℤ} (hp : Odd p)
    (heq : ((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) =
      (2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p + 1) :
    p ∣ (2 : ℤ) ^ k - 1 ∧ (p + 1) ∣ (2 : ℤ) ^ b - 2 := by
  have hdvd2 : p ∣ 2 * ((2 : ℤ) ^ k - 1) :=
    ⟨(2 : ℤ) ^ b + p + 1 - (2 : ℤ) ^ (k + 1), by
      calc 2 * ((2 : ℤ) ^ k - 1)
          = (((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) -
              ((2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p + 1)) +
              p * ((2 : ℤ) ^ b + p + 1 - (2 : ℤ) ^ (k + 1)) := by ring
        _ = p * ((2 : ℤ) ^ b + p + 1 - (2 : ℤ) ^ (k + 1)) := by rw [heq]; ring⟩
  refine ⟨(isCoprime_odd_two_int hp).dvd_of_dvd_mul_left hdvd2, ?_⟩
  refine ⟨p + (2 : ℤ) ^ b - (2 : ℤ) ^ (k + 1), ?_⟩
  calc (2 : ℤ) ^ b - 2
      = (((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) -
          ((2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p + 1)) +
          (p + 1) * (p + (2 : ℤ) ^ b - (2 : ℤ) ^ (k + 1)) := by ring
    _ = (p + 1) * (p + (2 : ℤ) ^ b - (2 : ℤ) ^ (k + 1)) := by rw [heq]; ring

/-- For `b k p : ℕ` with `Odd p`, if
`(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1`, then
`p ∣ 2 ^ k - 1` in `ℕ` and `((p : ℤ) + 1) ∣ (2 : ℤ) ^ b - 2` in `ℤ`. -/
theorem dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_of_odd {b k p : ℕ} (hp : Odd p)
    (heq : (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1) :
    p ∣ 2 ^ k - 1 ∧ ((p : ℤ) + 1) ∣ (2 : ℤ) ^ b - 2 := by
  have hodd_z : Odd (p : ℤ) := by
    obtain ⟨m, rfl⟩ := hp; exact ⟨(m : ℤ), by push_cast; ring⟩
  have heq_z : ((2 : ℤ) ^ (k + 1) - 1) * ((p : ℤ) ^ 2 + (p : ℤ) + 1) =
      (2 : ℤ) ^ (k + 1) * (p : ℤ) ^ 2 + (2 : ℤ) ^ b * (p : ℤ) + 1 := by
    zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at heq; exact heq
  obtain ⟨h1, h2⟩ := dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_int hodd_z heq_z
  refine ⟨?_, h2⟩
  have h1' : (p : ℤ) ∣ ((2 ^ k - 1 : ℕ) : ℤ) := by
    rwa [Nat.cast_sub (one_le_pow₀ (show 1 ≤ 2 by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  exact Int.ofNat_dvd.mp h1'

/-- For `1 ≤ b` and an odd natural number `p`, if
`(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1`, then
`p ∣ 2 ^ k - 1` and `(p + 1) ∣ 2 ^ b - 2` in `ℕ`. -/
theorem dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two {b k p : ℕ} (hb : 1 ≤ b) (hp : Odd p)
    (heq : (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1) :
    p ∣ 2 ^ k - 1 ∧ (p + 1) ∣ 2 ^ b - 2 := by
  obtain ⟨h1, h2⟩ := dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_of_odd hp heq
  refine ⟨h1, ?_⟩
  have h2b : 2 ≤ 2 ^ b :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have h2' : ((p + 1 : ℕ) : ℤ) ∣ ((2 ^ b - 2 : ℕ) : ℤ) := by
    simpa [Nat.cast_sub h2b] using h2
  exact Int.ofNat_dvd.mp h2'

/-- For natural numbers `b` and `k`, `2 ≤ b ∧ b ≤ k - 1` is equivalent to `2 ≤ b ∧ b + 1 ≤ k`
(since `2 ≤ b ≤ k - 1` forces `1 ≤ k`, ruling out subtraction truncation). -/
theorem two_le_and_le_pred_iff_two_le_and_succ_le {b k : ℕ} :
    (2 ≤ b ∧ b ≤ k - 1) ↔ (2 ≤ b ∧ b + 1 ≤ k) := by omega

/-- Over `ℤ`, `(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1` has
no odd integer solution `p` when `2 ≤ b` and `b + 1 ≤ k`. -/
theorem two_pow_prime_sq_case3_j1_int_ne_of_succ_le {b k : ℕ} {p : ℤ} (hp : Odd p)
    (hb : 2 ≤ b) (hbk : b + 1 ≤ k) :
    ((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) ≠
      (2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p + 1 := by
  intro heq
  have h2b_ge : (4 : ℤ) ≤ (2 : ℤ) ^ b :=
    le_trans (by decide : (4 : ℤ) ≤ (2 : ℤ) ^ 2) (pow_le_pow_right₀ (by decide) hb)
  have h2bk : 2 * (2 : ℤ) ^ b ≤ (2 : ℤ) ^ k := by
    have := pow_le_pow_right₀ (a := (2 : ℤ)) (by decide) hbk
    rwa [_root_.pow_succ'] at this
  have hstep : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
  by_cases hp1 : 1 ≤ p
  · obtain ⟨hdvd_p, _⟩ := dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_int hp heq
    set x : ℤ := p + (2 : ℤ) ^ b - (2 : ℤ) ^ (k + 1) with hx_def
    have hx_eq : (p + 1) * x = (2 : ℤ) ^ b - 2 := by nlinarith
    have hx_pos : 1 ≤ x := by nlinarith
    have hp_le : p ≤ (2 : ℤ) ^ k - 1 := Int.le_of_dvd (by linarith) hdvd_p
    linarith
  · by_cases hpm1 : p = -1
    · subst hpm1; linarith
    · obtain ⟨m, hm⟩ := hp
      have hp_le : p ≤ -3 := by omega
      nlinarith

/-- Over `ℤ`, `(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1` has
no odd integer solution `p` when `2 ≤ b` and `b ≤ k - 1`. -/
theorem two_pow_prime_sq_case3_j1_int_ne {b k : ℕ} {p : ℤ} (hp : Odd p)
    (hb : 2 ≤ b) (hbk : b ≤ k - 1) :
    ((2 : ℤ) ^ (k + 1) - 1) * (p ^ 2 + p + 1) ≠
      (2 : ℤ) ^ (k + 1) * p ^ 2 + (2 : ℤ) ^ b * p + 1 :=
  two_pow_prime_sq_case3_j1_int_ne_of_succ_le hp hb
    ((two_le_and_le_pred_iff_two_le_and_succ_le.mp ⟨hb, hbk⟩).2)

/-- Over `ℕ`, `(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1` has
no odd natural-number solution `p` when `2 ≤ b` and `b + 1 ≤ k`. -/
theorem two_pow_prime_sq_case3_j1_ne_of_succ_le {b k p : ℕ} (hp : Odd p)
    (hb : 2 ≤ b) (hbk : b + 1 ≤ k) :
    (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) ≠ 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1 := by
  intro heq
  have hodd_z : Odd (p : ℤ) := by
    obtain ⟨m, rfl⟩ := hp; exact ⟨(m : ℤ), by push_cast; ring⟩
  apply two_pow_prime_sq_case3_j1_int_ne_of_succ_le hodd_z hb hbk
  zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at heq
  exact heq

/-- Over `ℕ`, `(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1` has
no odd natural-number solution `p` when `2 ≤ b` and `b ≤ k - 1`. -/
theorem two_pow_prime_sq_case3_j1_ne {b k p : ℕ} (hp : Odd p)
    (hb : 2 ≤ b) (hbk : b ≤ k - 1) :
    (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) ≠ 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1 :=
  two_pow_prime_sq_case3_j1_ne_of_succ_le hp hb
    ((two_le_and_le_pred_iff_two_le_and_succ_le.mp ⟨hb, hbk⟩).2)

/-- Over `ℕ`, `(2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) = 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1` has
no odd natural-number solution `p` for any `b ≤ k` (covering the boundary cases `b = 0`, `b = 1`,
and `b = k` alongside `2 ≤ b ≤ k - 1`). -/
theorem two_pow_prime_sq_case3_j1_ne_of_le {b k p : ℕ} (hp : Odd p) (hbk : b ≤ k) :
    (2 ^ (k + 1) - 1) * (p ^ 2 + p + 1) ≠ 2 ^ (k + 1) * p ^ 2 + 2 ^ b * p + 1 := by
  intro heq
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨_, h2⟩ := dvd_two_pow_sub_one_and_succ_dvd_two_pow_sub_two_of_odd hp heq
    norm_num at h2
    have hp_pos : 1 ≤ p := by obtain ⟨m, rfl⟩ := hp; omega
    have hle := Int.le_of_dvd (by norm_num) h2
    omega
  · by_cases hb1 : b = 1
    · subst hb1
      have heq_z : ((2 : ℤ) ^ (k + 1) - 1) * ((p : ℤ) ^ 2 + (p : ℤ) + 1) =
          (2 : ℤ) ^ (k + 1) * (p : ℤ) ^ 2 + 2 * (p : ℤ) + 1 := by
        zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at heq; simpa using heq
      have hfac : ((p : ℤ) + 1) * ((p : ℤ) + 2 - (2 : ℤ) ^ (k + 1)) = 0 := by nlinarith
      have hp1_ne : (p : ℤ) + 1 ≠ 0 := by positivity
      have hp_eq : (p : ℤ) = 2 * ((2 : ℤ) ^ k - 1) := by
        have hzero := (_root_.mul_eq_zero.mp hfac).resolve_left hp1_ne
        have hstep : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
        linarith
      obtain ⟨m, rfl⟩ := hp
      push_cast at hp_eq
      omega
    · obtain hlt | heq_bk := hbk.lt_or_eq
      · exact two_pow_prime_sq_case3_j1_ne_of_succ_le hp (by omega) hlt heq
      · rw [← heq_bk] at heq
        have heq_z : ((2 : ℤ) ^ (b + 1) - 1) * ((p : ℤ) ^ 2 + (p : ℤ) + 1) =
            (2 : ℤ) ^ (b + 1) * (p : ℤ) ^ 2 + (2 : ℤ) ^ b * (p : ℤ) + 1 := by
          zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at heq; exact heq
        have hp2_sq : ((p : ℤ) + 2) * ((2 : ℤ) ^ b - 1) = (p : ℤ) ^ 2 := by
          have hstep : (2 : ℤ) ^ (b + 1) = 2 * (2 : ℤ) ^ b := by ring
          nlinarith
        have hdvd4 : ((p : ℤ) + 2) ∣ 4 :=
          ⟨(2 : ℤ) ^ b + 1 - (p : ℤ), by nlinarith⟩
        have hodd_p2 : Odd ((p : ℤ) + 2) := by
          obtain ⟨m, rfl⟩ := hp; exact ⟨(m : ℤ) + 1, by push_cast; ring⟩
        have hcop4 : IsCoprime ((p : ℤ) + 2) (2 ^ 2 : ℤ) :=
          (isCoprime_odd_two_int hodd_p2).pow_right
        have hdvd1 : ((p : ℤ) + 2) ∣ 1 :=
          hcop4.dvd_of_dvd_mul_right (by simpa using hdvd4)
        have hle := Int.le_of_dvd (by norm_num) hdvd1
        omega

/-- For any prime `p` and exponents `b k : ℕ`, `2 ^ k * p ^ 2` is never `2`-near-perfect with
omitted divisors `1` and `2 ^ b * p`. -/
theorem not_isTwoNearPerfectWith_one_two_pow_mul_prime_of_two_pow_mul_prime_sq {b k p : ℕ}
    (hp : p.Prime) : ¬ IsTwoNearPerfectWith 1 (2 ^ b * p) (2 ^ k * p ^ 2) := by
  intro h
  have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨1, 2 ^ b * p, h⟩
  obtain ⟨a, ha, j, _, heq_div⟩ := (mem_divisors_two_pow_mul_prime_pow hp).mp h.right_mem_divisors
  have hb_eq : b = a :=
    two_pow_mul_odd_prime_pow_left_inj hp hp2
      (show 2 ^ b * p ^ 1 = 2 ^ a * p ^ j by simpa using heq_div)
  have hbasic := h.two_pow_mul_odd_prime_pow_basic_eq hp hp2
  have hsum : ∑ i ∈ range (2 + 1), p ^ i = p ^ 2 + p + 1 := by
    simp [sum_range_succ]; ring
  rw [hsum] at hbasic
  exact two_pow_prime_sq_case3_j1_ne_of_le (hp.odd_of_ne_two hp2) (hb_eq ▸ ha)
    (by linarith)

/-- Symmetric form: for any prime `p` and exponents `b k : ℕ`, `2 ^ k * p ^ 2` is never
`2`-near-perfect with omitted divisors `2 ^ b * p` and `1`. -/
theorem not_isTwoNearPerfectWith_two_pow_mul_prime_one_of_two_pow_mul_prime_sq {b k p : ℕ}
    (hp : p.Prime) : ¬ IsTwoNearPerfectWith (2 ^ b * p) 1 (2 ^ k * p ^ 2) :=
  fun h ↦ not_isTwoNearPerfectWith_one_two_pow_mul_prime_of_two_pow_mul_prime_sq hp h.symm

end Case3J1Lemmas

section FundamentalEquationAndParity

variable {p k d₁ d₂ : ℕ}

/-- Natural-number additive fundamental equation for `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)`
with `p` an odd prime: `d₁ + d₂ + p ^ 2 = (2 ^ (k + 1) - 1) * (p + 1)`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_add_sq_eq (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)) :
    d₁ + d₂ + p ^ 2 = (2 ^ (k + 1) - 1) * (p + 1) := by
  have hpred := h.two_pow_mul_odd_prime_pow_pred_geom_eq hp hp2
  have hsum : ∑ i ∈ range 2, p ^ i = p + 1 := by simp [sum_range_succ, add_comm]
  rw [hsum] at hpred
  omega

/-- Integer fundamental equation for `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)` with `p` an
odd prime: `d₁ + d₂ = -p ^ 2 + (2 ^ (k + 1) - 1) * p + (2 ^ (k + 1) - 1)`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_int_eq (hp : p.Prime)
    (hp2 : p ≠ 2) (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)) :
    (d₁ : ℤ) + (d₂ : ℤ) =
      -(p : ℤ) ^ 2 + ((2 : ℤ) ^ (k + 1) - 1) * (p : ℤ) + ((2 : ℤ) ^ (k + 1) - 1) := by
  have hadd := IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_add_sq_eq hp hp2 h
  zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at hadd
  linarith

/-- For an odd prime `p`, the two omitted divisors in `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)`
have opposite parity. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_opposite_parity (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)) :
    (Even d₁ ↔ Odd d₂) ∧ (Odd d₁ ↔ Even d₂) :=
  ⟨h.even_iff_odd_of_even hp hp2 (by decide), h.odd_iff_even_of_even hp hp2 (by decide)⟩

/-- Combined fundamental equation and opposite-parity law for `2`-near-perfect numbers of the
form `2 ^ k * p ^ 2` with `p` an odd prime. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_and_parity (hp : p.Prime)
    (hp2 : p ≠ 2) (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2)) :
    (d₁ : ℤ) + (d₂ : ℤ) =
      -(p : ℤ) ^ 2 + ((2 : ℤ) ^ (k + 1) - 1) * (p : ℤ) + ((2 : ℤ) ^ (k + 1) - 1) ∧
      (Even d₁ ↔ Odd d₂) ∧ (Odd d₁ ↔ Even d₂) :=
  ⟨IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_int_eq hp hp2 h,
    IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_opposite_parity hp hp2 h⟩

end FundamentalEquationAndParity

section DivisorTypesAndParityCases

/-- Type I divisor of `2 ^ k * p ^ 2`: a power of `2` with exponent at most `k`, i.e., `d = 2 ^ a`
for some `a ≤ k`. -/
@[expose] def IsTwoPowPrimeSqTypeI (k d : ℕ) : Prop :=
  ∃ a ≤ k, d = 2 ^ a

theorem isTwoPowPrimeSqTypeI_def (k d : ℕ) :
    IsTwoPowPrimeSqTypeI k d = (∃ a ≤ k, d = 2 ^ a) := rfl

@[grind =] theorem isTwoPowPrimeSqTypeI_iff {k d : ℕ} :
    IsTwoPowPrimeSqTypeI k d ↔ ∃ a ≤ k, d = 2 ^ a := Iff.rfl

/-- Type II divisor of `2 ^ k * p ^ 2`: `d = p` or `d = p ^ 2`. -/
@[expose] def IsTwoPowPrimeSqTypeII (p d : ℕ) : Prop :=
  d = p ∨ d = p ^ 2

theorem isTwoPowPrimeSqTypeII_def (p d : ℕ) :
    IsTwoPowPrimeSqTypeII p d = (d = p ∨ d = p ^ 2) := rfl

@[simp, grind =] theorem isTwoPowPrimeSqTypeII_iff {p d : ℕ} :
    IsTwoPowPrimeSqTypeII p d ↔ d = p ∨ d = p ^ 2 := Iff.rfl

/-- Type III divisor of `2 ^ k * p ^ 2`: `d = 2 ^ b * p` or `d = 2 ^ b * p ^ 2` for some
`1 ≤ b ≤ k`. -/
@[expose] def IsTwoPowPrimeSqTypeIII (k p d : ℕ) : Prop :=
  ∃ b, 1 ≤ b ∧ b ≤ k ∧ (d = 2 ^ b * p ∨ d = 2 ^ b * p ^ 2)

theorem isTwoPowPrimeSqTypeIII_def (k p d : ℕ) :
    IsTwoPowPrimeSqTypeIII k p d =
      (∃ b, 1 ≤ b ∧ b ≤ k ∧ (d = 2 ^ b * p ∨ d = 2 ^ b * p ^ 2)) := rfl

@[grind =] theorem isTwoPowPrimeSqTypeIII_iff {k p d : ℕ} :
    IsTwoPowPrimeSqTypeIII k p d ↔
      ∃ b, 1 ≤ b ∧ b ≤ k ∧ (d = 2 ^ b * p ∨ d = 2 ^ b * p ^ 2) := Iff.rfl

/-- An odd Type I divisor `2 ^ a` must equal `1`. -/
theorem IsTwoPowPrimeSqTypeI.eq_one_of_odd {k d : ℕ} (hd : IsTwoPowPrimeSqTypeI k d)
    (hodd : Odd d) : d = 1 := by
  obtain ⟨a, _, rfl⟩ := hd
  rcases a with _ | a
  · rfl
  · exfalso
    exact Nat.not_even_iff_odd.mpr hodd ⟨2 ^ a, by rw [pow_succ']; ring⟩

/-- An even Type I divisor has the form `2 ^ a` with `1 ≤ a ≤ k`. -/
theorem IsTwoPowPrimeSqTypeI.exists_one_le_of_even {k d : ℕ} (hd : IsTwoPowPrimeSqTypeI k d)
    (heven : Even d) : ∃ a, 1 ≤ a ∧ a ≤ k ∧ d = 2 ^ a := by
  obtain ⟨a, hak, rfl⟩ := hd
  rcases a with _ | a
  · simp at heven
  · exact ⟨a + 1, by omega, hak, rfl⟩

/-- Every Type II divisor `p` or `p ^ 2` for an odd prime `p` is odd. -/
theorem IsTwoPowPrimeSqTypeII.odd {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : IsTwoPowPrimeSqTypeII p d) : Odd d := by
  have hp_odd := hp.odd_of_ne_two hp2
  rcases hd with rfl | rfl
  · exact hp_odd
  · exact hp_odd.pow

/-- Every Type III divisor `2 ^ b * p ^ j` (`1 ≤ b`) is even. -/
theorem IsTwoPowPrimeSqTypeIII.even {k p d : ℕ} (hd : IsTwoPowPrimeSqTypeIII k p d) : Even d := by
  obtain ⟨b, hb1, _, hform⟩ := hd
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rcases hform with rfl | rfl
  · exact ⟨2 ^ c * p, by rw [pow_succ']; ring⟩
  · exact ⟨2 ^ c * p ^ 2, by rw [pow_succ']; ring⟩

/-- Equivalence characterizing the divisors of `2 ^ k * p ^ 2` for a prime `p` as the union of
Type I, Type II, and Type III divisors. -/
theorem mem_divisors_two_pow_mul_prime_sq_iff_types {k p d : ℕ} (hp : p.Prime) :
    d ∈ (2 ^ k * p ^ 2).divisors ↔
      IsTwoPowPrimeSqTypeI k d ∨ IsTwoPowPrimeSqTypeII p d ∨ IsTwoPowPrimeSqTypeIII k p d := by
  rw [mem_divisors_two_pow_mul_prime_pow hp]
  refine ⟨fun ⟨a, hak, j, hj, hd⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hd
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact Or.inl ⟨a, hak, by simp⟩
    · rcases a with _ | a
      · exact Or.inr (Or.inl (Or.inl (by simp)))
      · exact Or.inr (Or.inr ⟨a + 1, by omega, hak, Or.inl (by simp)⟩)
    · rcases a with _ | a
      · exact Or.inr (Or.inl (Or.inr (by simp)))
      · exact Or.inr (Or.inr ⟨a + 1, by omega, hak, Or.inr rfl⟩)
  · rcases h with ⟨a, hak, rfl⟩ | (rfl | rfl) | ⟨b, _, hbk, rfl | rfl⟩
    · exact ⟨a, hak, 0, by decide, by simp⟩
    · exact ⟨0, Nat.zero_le k, 1, by decide, by simp⟩
    · exact ⟨0, Nat.zero_le k, 2, le_rfl, by simp⟩
    · exact ⟨b, hbk, 1, by decide, by simp⟩
    · exact ⟨b, hbk, 2, le_rfl, rfl⟩

/-- Exhaustive classification of the divisors of `2 ^ k * p ^ 2` for a prime `p` into
Type I, Type II, and Type III. -/
theorem divisor_types_of_mem_divisors_two_pow_mul_prime_sq {k p d : ℕ} (hp : p.Prime)
    (hd : d ∈ (2 ^ k * p ^ 2).divisors) :
    IsTwoPowPrimeSqTypeI k d ∨ IsTwoPowPrimeSqTypeII p d ∨ IsTwoPowPrimeSqTypeIII k p d :=
  (mem_divisors_two_pow_mul_prime_sq_iff_types hp).mp hd

/-- Case 4 elimination: no number `2 ^ k * p ^ 2` with `p` prime is `2`-near-perfect when both
omitted divisors have Type II (`p` or `p ^ 2`), since both divisors are odd. -/
theorem not_isTwoNearPerfectWith_of_typeII_of_typeII {p k d₁ d₂ : ℕ} (hp : p.Prime)
    (hd₁ : IsTwoPowPrimeSqTypeII p d₁) (hd₂ : IsTwoPowPrimeSqTypeII p d₂) :
    ¬ IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2) := by
  intro h
  have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, d₂, h⟩
  have heven₂ : Even d₂ :=
    (h.odd_iff_even_of_even hp hp2 (by decide)).mp (hd₁.odd hp hp2)
  exact Nat.not_even_iff_odd.mpr (hd₂.odd hp hp2) heven₂

/-- Case 6 elimination: no number `2 ^ k * p ^ 2` with `p` prime is `2`-near-perfect when both
omitted divisors have Type III (`2 ^ b * p ^ j` with `1 ≤ b ≤ k`), since both divisors are even. -/
theorem not_isTwoNearPerfectWith_of_typeIII_of_typeIII {p k d₁ d₂ : ℕ} (hp : p.Prime)
    (hd₁ : IsTwoPowPrimeSqTypeIII k p d₁) (hd₂ : IsTwoPowPrimeSqTypeIII k p d₂) :
    ¬ IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2) := by
  intro h
  have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, d₂, h⟩
  have hodd₂ : Odd d₂ :=
    (h.even_iff_odd_of_even hp hp2 (by decide)).mp hd₁.even
  exact Nat.not_even_iff_odd.mpr hodd₂ hd₂.even

end DivisorTypesAndParityCases

section Case1Proposition8

/-- `18 = 2 ^ 1 * 3 ^ 2` is `2`-near-perfect with omitted divisors `1` and `2`. -/
theorem isTwoNearPerfectWith_one_two_eighteen : IsTwoNearPerfectWith 1 2 18 := by
  rw [isTwoNearPerfectWith_iff, ArithmeticFunction.sigma_one_apply]
  decide

/-- `18` is `2`-near-perfect. -/
theorem isTwoNearPerfect_eighteen : IsTwoNearPerfect 18 :=
  ⟨1, 2, isTwoNearPerfectWith_one_two_eighteen⟩

private theorem case1_ordered_aux {k p d₁ d₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2))
    (hd₁ : IsTwoPowPrimeSqTypeI k d₁) (hd₂ : IsTwoPowPrimeSqTypeI k d₂)
    (hodd₁ : Odd d₁) (heven₂ : Even d₂) :
    k = 1 ∧ p = 3 ∧ d₁ = 1 ∧ d₂ = 2 := by
  have hd₁_eq : d₁ = 1 := hd₁.eq_one_of_odd hodd₁
  obtain ⟨a, _, hak, hd₂_eq⟩ := hd₂.exists_one_le_of_even heven₂
  subst hd₁_eq hd₂_eq
  have hfund := IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_int_eq hp hp2 h
  push_cast at hfund
  have hsq : IsSquare ((2 : ℤ) ^ (2 * k + 2) + (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (a + 2) - 7) := by
    refine ⟨2 * (p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1), ?_⟩
    have h2k : (2 : ℤ) ^ (2 * k + 2) = ((2 : ℤ) ^ (k + 1)) ^ 2 := by
      rw [← pow_mul]; ring_nf
    have hk2 : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
    have ha2 : (2 : ℤ) ^ (a + 2) = 4 * (2 : ℤ) ^ a := by ring
    nlinarith
  obtain ⟨rfl, rfl⟩ := two_pow_prime_sq_case1_discriminant_int_eq_one hak hsq
  have hp_pos : 0 < p := hp.pos
  have hp3 : p = 3 := by
    norm_num at hfund
    have : ((p : ℤ) - 3) * (p : ℤ) = 0 := by linarith
    rcases _root_.mul_eq_zero.mp this with hp_eq | hp0
    · omega
    · omega
  exact ⟨rfl, hp3, rfl, rfl⟩

/-- Case 1 classification (with explicit odd-prime hypothesis): if `n = 2 ^ k * p ^ 2` with `p`
an odd prime is `2`-near-perfect with omitted divisors `d₁` and `d₂` both of Type I, then
`n = 18`, `k = 1`, `p = 3`, and `{d₁, d₂} = {1, 2}`. -/
theorem eq_eighteen_of_isTwoNearPerfectWith_odd_prime_of_typeI_of_typeI {n k p d₁ d₂ : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p ^ 2)
    (hd₁ : IsTwoPowPrimeSqTypeI k d₁) (hd₂ : IsTwoPowPrimeSqTypeI k d₂) :
    n = 18 ∧ k = 1 ∧ p = 3 ∧ ({d₁, d₂} : Finset ℕ) = {1, 2} := by
  subst hn
  obtain ⟨heo, hoe⟩ := IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_opposite_parity hp hp2 h
  rcases Nat.even_or_odd d₁ with heven₁ | hodd₁
  · obtain ⟨rfl, rfl, hd₂_eq, hd₁_eq⟩ :=
      case1_ordered_aux hp hp2 h.symm hd₂ hd₁ (heo.mp heven₁) heven₁
    exact ⟨by norm_num, rfl, rfl, pair_eq_pair_iff.mpr (Or.inr ⟨hd₁_eq, hd₂_eq⟩)⟩
  · obtain ⟨rfl, rfl, hd₁_eq, hd₂_eq⟩ :=
      case1_ordered_aux hp hp2 h hd₁ hd₂ hodd₁ (hoe.mp hodd₁)
    exact ⟨by norm_num, rfl, rfl, pair_eq_pair_iff.mpr (Or.inl ⟨hd₁_eq, hd₂_eq⟩)⟩

/-- Case 1 classification: if `n = 2 ^ k * p ^ 2` with `p` prime is `2`-near-perfect with omitted
divisors `d₁` and `d₂` both of Type I, then `n = 18`, `k = 1`, `p = 3`, and `{d₁, d₂} = {1, 2}`. -/
theorem eq_eighteen_of_isTwoNearPerfectWith_of_typeI_of_typeI {n k p d₁ d₂ : ℕ}
    (hp : p.Prime) (h : IsTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p ^ 2)
    (hd₁ : IsTwoPowPrimeSqTypeI k d₁) (hd₂ : IsTwoPowPrimeSqTypeI k d₂) :
    n = 18 ∧ k = 1 ∧ p = 3 ∧ ({d₁, d₂} : Finset ℕ) = {1, 2} :=
  eq_eighteen_of_isTwoNearPerfectWith_odd_prime_of_typeI_of_typeI hp
    (IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, d₂, hn ▸ h⟩) h hn hd₁ hd₂

end Case1Proposition8

section Case2Proposition9

/-- Case 2 elimination: no number `2 ^ k * p ^ 2` with `p` prime is `2`-near-perfect with omitted
divisors `d₁` of Type I and `d₂` of Type II. -/
theorem not_isTwoNearPerfectWith_of_typeI_of_typeII {p k d₁ d₂ : ℕ} (hp : p.Prime)
    (hd₁ : IsTwoPowPrimeSqTypeI k d₁) (hd₂ : IsTwoPowPrimeSqTypeII p d₂) :
    ¬ IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2) := by
  intro h
  have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, d₂, h⟩
  have hk1 : 1 ≤ k := h.one_le_two_exp hp
  have heven₁ : Even d₁ :=
    (h.symm.odd_iff_even_of_even hp hp2 (by decide)).mp (hd₂.odd hp hp2)
  obtain ⟨a, ha1, hak, rfl⟩ := hd₁.exists_one_le_of_even heven₁
  have hfund := IsTwoNearPerfectWith.two_pow_mul_odd_prime_sq_fundamental_int_eq hp hp2 h
  rcases hd₂ with hd₂_eq | hd₂_eq
  · rw [hd₂_eq] at hfund
    push_cast at hfund
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    have hdiff_even : ∃ t : ℤ, (p : ℤ) - ((2 : ℤ) ^ (c + 1) - 1) = 2 * t :=
      ⟨(m : ℤ) + 1 - (2 : ℤ) ^ c, by rw [hm]; push_cast; ring⟩
    obtain ⟨t, ht⟩ := hdiff_even
    set u : ℤ := |t|
    have hu_nonneg : 0 ≤ u := abs_nonneg t
    have hsq_eq : (2 * u) ^ 2 = (2 : ℤ) ^ (2 * (c + 1)) - (2 : ℤ) ^ a := by
      have ht_sq : (2 * u) ^ 2 = ((p : ℤ) - ((2 : ℤ) ^ (c + 1) - 1)) ^ 2 := by
        have : u * u = t * t := abs_mul_abs_self t
        rw [ht]; nlinarith
      have h2k : (2 : ℤ) ^ (2 * (c + 1)) = ((2 : ℤ) ^ (c + 1)) ^ 2 := by
        rw [← pow_mul]; ring_nf
      have hstep : (2 : ℤ) ^ (c + 1 + 1) = 2 * (2 : ℤ) ^ (c + 1) := by ring
      nlinarith
    have h2a_pos : (0 : ℤ) < (2 : ℤ) ^ a := pow_pos (by decide) a
    have h2k_sq : ((2 : ℤ) ^ (c + 1)) ^ 2 = (2 : ℤ) ^ (2 * (c + 1)) := by
      rw [← pow_mul]; ring_nf
    have h2u_lt : 2 * u < (2 : ℤ) ^ (c + 1) := by
      have h2k_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (c + 1) := pow_nonneg (by decide) _
      nlinarith
    have h2u_le : 2 * u ≤ (2 : ℤ) ^ (c + 1) - 2 := by
      have : (2 : ℤ) ^ (c + 1) = 2 * (2 : ℤ) ^ c := by ring
      omega
    have hsq_le : (2 * u) ^ 2 ≤ ((2 : ℤ) ^ (c + 1) - 2) ^ 2 := by nlinarith
    have ha_le : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ (c + 1) := pow_le_pow_right₀ (by decide) hak
    have hk_ge : (2 : ℤ) ≤ (2 : ℤ) ^ (c + 1) :=
      le_trans (by decide : (2 : ℤ) ≤ (2 : ℤ) ^ 1) (pow_le_pow_right₀ (by decide) hk1)
    nlinarith
  · rw [hd₂_eq] at hfund
    push_cast at hfund
    set D : ℤ := (2 : ℤ) ^ (2 * k + 2) + 6 * (2 : ℤ) ^ (k + 1) - 8 * (2 : ℤ) ^ a - 7 with hD_def
    set s : ℤ := 4 * (p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1) with hs_def
    set r : ℤ := |s|
    have hr_nonneg : 0 ≤ r := abs_nonneg s
    have h2k_sq : ((2 : ℤ) ^ (k + 1)) ^ 2 = (2 : ℤ) ^ (2 * k + 2) := by
      rw [← pow_mul]; ring_nf
    have hr_sq : r ^ 2 = D := by
      have : r * r = s * s := abs_mul_abs_self s
      nlinarith
    have h2a_pos : (0 : ℤ) < (2 : ℤ) ^ a := pow_pos (by decide) a
    have hr_lt3 : r < (2 : ℤ) ^ (k + 1) + 3 := by
      have : r ^ 2 < ((2 : ℤ) ^ (k + 1) + 3) ^ 2 := by nlinarith
      have hnn : (0 : ℤ) ≤ (2 : ℤ) ^ (k + 1) + 3 := by positivity
      nlinarith
    have hr_ne2 : r ≠ (2 : ℤ) ^ (k + 1) + 2 := by
      intro heq_r
      have hs_odd : Odd s := ⟨2 * (p : ℤ) - (2 : ℤ) ^ k, by rw [hs_def]; ring⟩
      have heven_r2 : Even (((2 : ℤ) ^ (k + 1) + 2) ^ 2) :=
        ⟨2 * ((2 : ℤ) ^ k + 1) ^ 2, by ring⟩
      rw [← heq_r] at heven_r2
      have hs_sq_odd : Odd (r ^ 2) := by
        have : r ^ 2 = s ^ 2 := sq_abs s
        rw [this]; exact hs_odd.pow
      exact Int.not_even_iff_odd.mpr hs_sq_odd heven_r2
    have hr_le1 : r ≤ (2 : ℤ) ^ (k + 1) + 1 := by omega
    have hD_le1 : D ≤ ((2 : ℤ) ^ (k + 1) + 1) ^ 2 := by nlinarith
    have hstep : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    have hdiff_le : (2 : ℤ) ^ k - (2 : ℤ) ^ a ≤ 1 := by nlinarith
    obtain hlt | heq_ak := hak.lt_or_eq
    · have h2a_ge : (2 : ℤ) ≤ (2 : ℤ) ^ a :=
        le_trans (by decide : (2 : ℤ) ≤ (2 : ℤ) ^ 1) (pow_le_pow_right₀ (by decide) ha1)
      have h2k_ge : 2 * (2 : ℤ) ^ a ≤ (2 : ℤ) ^ k := by
        have := pow_le_pow_right₀ (a := (2 : ℤ)) (by decide) hlt
        rwa [_root_.pow_succ'] at this
      linarith
    · rw [heq_ak] at hD_def
      apply not_isSquare_int_of_sq_lt_lt (x := (2 : ℤ) ^ (k + 1)) (D := D)
        (pow_nonneg (by decide) _) _ _ ⟨r, by rw [← sq]; exact hr_sq.symm⟩
      · have hk_ge : (2 : ℤ) ≤ (2 : ℤ) ^ k :=
          le_trans (by decide : (2 : ℤ) ≤ (2 : ℤ) ^ 1) (pow_le_pow_right₀ (by decide) hk1)
        linarith
      · nlinarith

/-- Symmetric Case 2 elimination: no number `2 ^ k * p ^ 2` with `p` prime is `2`-near-perfect
with omitted divisors `d₁` of Type II and `d₂` of Type I. -/
theorem not_isTwoNearPerfectWith_of_typeII_of_typeI {p k d₁ d₂ : ℕ} (hp : p.Prime)
    (hd₁ : IsTwoPowPrimeSqTypeII p d₁) (hd₂ : IsTwoPowPrimeSqTypeI k d₂) :
    ¬ IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ 2) :=
  fun h ↦ not_isTwoNearPerfectWith_of_typeI_of_typeII hp hd₂ hd₁ h.symm

/-- For any prime `p` and `b k d₁ : ℕ`, if `d₁` has Type I (`d₁ = 2 ^ a` with `a ≤ k`), then
`2 ^ k * p ^ 2` is not `2`-near-perfect with omitted divisors `d₁` and `2 ^ b * p`. -/
theorem not_isTwoNearPerfectWith_of_typeI_two_pow_mul_prime {b k p d₁ : ℕ} (hp : p.Prime)
    (hd₁ : IsTwoPowPrimeSqTypeI k d₁) :
    ¬ IsTwoNearPerfectWith d₁ (2 ^ b * p) (2 ^ k * p ^ 2) := by
  rcases b with _ | b
  · simpa using not_isTwoNearPerfectWith_of_typeI_of_typeII hp hd₁ (Or.inl rfl)
  · intro h
    have hp2 : p ≠ 2 := IsTwoNearPerfect.ne_two_of_two_pow_mul_pow ⟨d₁, 2 ^ (b + 1) * p, h⟩
    have heven₂ : Even (2 ^ (b + 1) * p) := ⟨2 ^ b * p, by rw [pow_succ']; ring⟩
    have hodd₁ : Odd d₁ := (h.symm.even_iff_odd_of_even hp hp2 (by decide)).mp heven₂
    have hd₁_eq : d₁ = 1 := hd₁.eq_one_of_odd hodd₁
    subst hd₁_eq
    exact not_isTwoNearPerfectWith_one_two_pow_mul_prime_of_two_pow_mul_prime_sq hp h

/-- Symmetric form: for any prime `p` and `b k d₂ : ℕ`, if `d₂` has Type I, then `2 ^ k * p ^ 2`
is not `2`-near-perfect with omitted divisors `2 ^ b * p` and `d₂`. -/
theorem not_isTwoNearPerfectWith_two_pow_mul_prime_of_typeI {b k p d₂ : ℕ} (hp : p.Prime)
    (hd₂ : IsTwoPowPrimeSqTypeI k d₂) :
    ¬ IsTwoNearPerfectWith (2 ^ b * p) d₂ (2 ^ k * p ^ 2) :=
  fun h ↦ not_isTwoNearPerfectWith_of_typeI_two_pow_mul_prime hp hd₂ h.symm

end Case2Proposition9

end Papers.arxiv_2310_01305
