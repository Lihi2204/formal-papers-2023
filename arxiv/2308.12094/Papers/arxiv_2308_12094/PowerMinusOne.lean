module

public import PaperLib.NumberTheory.ExponentialEquation.RepunitDivisibility
public import Mathlib.Data.Nat.ModEq

import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Prime-Power Factorizations of $X^\ell - 1$

This module formalizes the prime-power decomposition results for $X^\ell - 1$ from Section 2 of
M. Le and G. Soydan, *On the Ternary Purely Exponential Diophantine Equation
$(ak)^x + (bk)^y = ((a + b)k)^z$ with Prime Powers $a$ and $b$* (`arXiv:2308.12094v1`, *Journal
of Integer Sequences*, 2023), together with compiling counterexamples for the two statement
discrepancies in Section 2 of `arXiv:2308.12094v1` (see `README.md#formalization-notes`). All
proofs in this module use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_12094.nagellLjunggren_four_counterexample`: concrete counterexample
  $(X, Y, m, n) = (7, 20, 4, 2)$ satisfying $(7^4 - 1)/(7 - 1) = 20^2$ at even exponent $m = 4$.
- `Papers.arxiv_2308_12094.pow_two_sub_one_two_pow_six_prime_counterexample`: concrete
  counterexample $(p, X, \ell, m, n) = (17, 33, 2, 6, 1)$ refuting the sign $p = 2^{m - 2} - \zeta$
  in the printed $m \ge 6$ branch for $X^\ell - 1 = 2^m p^n$.
- `Papers.arxiv_2308_12094.pow_sub_one_eq_two_pow_mul_prime_pow`: complete classification of
  positive integer solutions to $X^\ell - 1 = 2^m p^n$ ($X, \ell > 1$, odd prime $p$) with the
  repaired relation $p = 2^{m - 2} + \zeta$.
- `Papers.arxiv_2308_12094.pow_sub_one_eq_prime_pow_mul_prime_pow`: six-way classification of
  positive integer solutions to $X^\ell - 1 = p^m q^n$ ($X, \ell > 1$, odd primes $p, q$).
- `Papers.arxiv_2308_12094.pow_sub_one_two_pow_six_prime_witness`,
  `Papers.arxiv_2308_12094.pow_sub_one_two_pow_odd_witness`,
  `Papers.arxiv_2308_12094.pow_sub_one_two_prime_pow_four_witness`,
  `Papers.arxiv_2308_12094.pow_sub_one_two_prime_pow_six_witness`: concrete positive witnesses for
  the prime-power decomposition branches.

## Source correspondence

- `main.tex` (`arXiv:2308.12094v1`):
  - Section 2, Lemma 4 (lines 130–136):
    `Papers.arxiv_2308_12094.nagellLjunggren_four_counterexample`.
  - Section 2, Lemma 10 (Eq. (10), lines 189–205):
    `Papers.arxiv_2308_12094.pow_two_sub_one_two_pow_six_prime_counterexample`,
    `Papers.arxiv_2308_12094.pow_sub_one_eq_two_pow_mul_prime_pow`,
    `Papers.arxiv_2308_12094.pow_sub_one_two_pow_six_prime_witness`,
    `Papers.arxiv_2308_12094.pow_sub_one_two_pow_odd_witness`.
  - Section 2, Lemma 11 (lines 232–264):
    `Papers.arxiv_2308_12094.pow_sub_one_eq_prime_pow_mul_prime_pow`,
    `Papers.arxiv_2308_12094.pow_sub_one_two_prime_pow_four_witness`,
    `Papers.arxiv_2308_12094.pow_sub_one_two_prime_pow_six_witness`.
-/

public section

namespace Papers.arxiv_2308_12094

section Counterexamples

/-- At $(X, Y, m, n) = (7, 20, 4, 2)$, the Nagell–Ljunggren equation $(X^m - 1)/(X - 1) = Y^n$
holds with $1 < X$, $1 < Y$, $2 < m$, $1 < n$, and $2 \mid n$, giving an even-exponent solution
distinct from $(3, 11, 5, 2)$. -/
theorem nagellLjunggren_four_counterexample :
    1 < 7 ∧ 1 < 20 ∧ 2 < 4 ∧ 1 < 2 ∧ 2 ∣ 2 ∧
      (7 ^ 4 - 1) / (7 - 1) = 20 ^ 2 ∧ (7, 20, 4, 2) ≠ (3, 11, 5, 2) := by
  decide

/-- The tuple $(p, X, l, m, n) = (17, 33, 2, 6, 1)$ satisfies $1 < X$, $1 < l$, $0 < m$, $0 < n$,
$p$ an odd prime, and $X^l - 1 = 2^m p^n$, while refuting the classification disjunction when the
$m \ge 6$ branch is written with the subtracted sign $p = 2^{m - 2} - \zeta$ for
$\zeta \in \{1, -1\}$. -/
theorem pow_two_sub_one_two_pow_six_prime_counterexample :
    1 < 33 ∧ 1 < 2 ∧ 0 < 6 ∧ 0 < 1 ∧ Nat.Prime 17 ∧ Odd 17 ∧
      33 ^ 2 - 1 = 2 ^ 6 * 17 ^ 1 ∧
      ¬ ((17 = 3 ∧ 33 = 5 ∧ 2 = 2 ∧ 6 = 3 ∧ 1 = 1) ∨
        (17 = 3 ∧ 33 = 7 ∧ 2 = 2 ∧ 6 = 4 ∧ 1 = 1) ∨
        (17 = 5 ∧ 33 = 9 ∧ 2 = 2 ∧ 6 = 4 ∧ 1 = 1) ∨
        (17 = 5 ∧ 33 = 3 ∧ 2 = 4 ∧ 6 = 4 ∧ 1 = 1) ∨
        (17 = 3 ∧ 33 = 17 ∧ 2 = 2 ∧ 6 = 5 ∧ 1 = 2) ∨
        (17 = 7 ∧ 33 = 15 ∧ 2 = 2 ∧ 6 = 5 ∧ 1 = 1) ∨
        (2 = 2 ∧ 6 ≤ 6 ∧ 1 = 1 ∧ ∃ ζ : ℤ, (ζ = 1 ∨ ζ = -1) ∧
          (33 : ℤ) = 2 ^ (6 - 1) + ζ ∧ (17 : ℤ) = 2 ^ (6 - 2) - ζ) ∨
        (Nat.Prime 2 ∧ Odd 2 ∧ 33 - 1 = 2 ^ 6 ∧ (33 ^ 2 - 1) / (33 - 1) = 17 ^ 1 ∧
          17 ≡ 1 [MOD 2 * 2])) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro (h | h | h | h | h | h | ⟨_, _, _, ζ, rfl | rfl, hX, hp⟩ | ⟨_, hodd, _⟩)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · norm_num at hp
  · norm_num at hX
  · exact (by decide : ¬ Odd 2) hodd

end Counterexamples

section Helpers

private lemma pow_dvd_of_padicValNat_eq {X l p c : ℕ} (hX : 1 < X) (hl : 1 < l) (hp : p.Prime)
    (hp_odd : Odd p) (hmod : X ≡ 1 [MOD p]) (heq : (X ^ l - 1) / (X - 1) = p ^ c) : False := by
  have hval := Nat.padicValNat_pow_sub_one_div_of_modEq_one hX hl.pos hp hp_odd hmod
  rw [heq] at hval
  have : Fact p.Prime := ⟨hp⟩
  have hpc_dvd_l : p ^ c ∣ l := by
    rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow, Nat.padicValNat_def] at hval
    rw [hval]
    exact pow_multiplicity_dvd p l
  have hle : (X ^ l - 1) / (X - 1) ≤ l := heq ▸ Nat.le_of_dvd hl.pos hpc_dvd_l
  have hlt := Nat.lt_pow_sub_one_div hX hl
  omega

private lemma pow_sub_one_even_split {Y p m n : ℕ} (hY : 3 ≤ Y) (hY_odd : Odd Y)
    (hn : 0 < n) (hp : p.Prime) (hp_odd : Odd p)
    (heq : Y ^ 2 - 1 = 2 ^ m * p ^ n) :
    3 ≤ m ∧ ∃ ζ : ℤ, (ζ = 1 ∨ ζ = -1) ∧
      (Y : ℤ) - ζ = 2 ^ (m - 1) ∧ (Y : ℤ) + ζ = 2 * (p : ℤ) ^ n := by
  have hY2_eq : (Y - 1) * (Y + 1) = 2 ^ m * p ^ n := by
    have hmul : (Y - 1) * (Y + 1) = Y ^ 2 - 1 := by
      zify [show 1 ≤ Y by omega, show 1 ≤ Y ^ 2 by nlinarith]
      ring
    rw [hmul, heq]
  have hgcd2 : Nat.gcd (Y - 1) (Y + 1) = 2 := by
    have h2_sub : 2 ∣ Y - 1 := by obtain ⟨k, rfl⟩ := hY_odd; exact ⟨k, by omega⟩
    have h2_add : 2 ∣ Y + 1 := by obtain ⟨k, rfl⟩ := hY_odd; exact ⟨k + 1, by omega⟩
    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd h2_sub h2_add)
    have hd_sub := Nat.gcd_dvd_left (Y - 1) (Y + 1)
    have hd_add := Nat.gcd_dvd_right (Y - 1) (Y + 1)
    have hd2 : Nat.gcd (Y - 1) (Y + 1) ∣ (Y + 1) - (Y - 1) := Nat.dvd_sub hd_add hd_sub
    rwa [show (Y + 1) - (Y - 1) = 2 by omega] at hd2
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
  have extract_pair :
      ∀ {A B : ℕ}, A * B = 2 ^ m * p ^ n → Nat.gcd A B = 2 → 4 ∣ A → 2 ∣ B → ¬ 4 ∣ B →
        2 < B → 3 ≤ m ∧ A = 2 ^ (m - 1) ∧ B = 2 * p ^ n := by
    intro A B hAB hgcd h4A h2B hnot4B hB_gt2
    obtain ⟨a, ha⟩ := h2B
    have h2A : 2 ∣ A := dvd_trans (by decide : 2 ∣ 4) h4A
    obtain ⟨a0, ha0⟩ := h2A
    have hcop_ab : a0.Coprime a := by
      rw [ha0, ha, Nat.gcd_mul_left] at hgcd
      exact Nat.mul_left_cancel (by decide : 0 < 2) (by simpa using hgcd)
    have h2a0 : 2 ∣ a0 := by obtain ⟨k, hk⟩ := h4A; exact ⟨k, by omega⟩
    have hnot2a : ¬ 2 ∣ a := fun ⟨k, hk⟩ ↦ hnot4B ⟨k, by omega⟩
    have hmul_ab : 4 * (a0 * a) = 2 ^ m * p ^ n := by
      calc
        4 * (a0 * a) = (2 * a0) * (2 * a) := by ring
        _ = A * B := by rw [← ha0, ← ha]
        _ = 2 ^ m * p ^ n := hAB
    have hm3 : 3 ≤ m := by
      have h8_dvd : 8 ∣ 2 ^ m * p ^ n := by
        rw [← hmul_ab]
        obtain ⟨k, rfl⟩ := h2a0
        exact ⟨k * a, by ring⟩
      have h8_dvd_pow : 2 ^ 3 ∣ 2 ^ m :=
        ((Nat.coprime_two_left.mpr (hp_odd.pow)).pow_left 3).dvd_of_dvd_mul_right h8_dvd
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h8_dvd_pow
    have h2m_split : 2 ^ m = 4 * 2 ^ (m - 2) := by
      rw [show 4 = 2 ^ 2 by decide, ← pow_add, show 2 + (m - 2) = m by omega]
    have hred : a0 * a = 2 ^ (m - 2) * p ^ n := by
      apply Nat.mul_left_cancel (by decide : 0 < 4)
      rw [hmul_ab, h2m_split, mul_assoc]
    have ha_gt1 : 1 < a := by omega
    have hp_dvd_a : p ∣ a := by
      obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd ha_gt1.ne'
      have hq_ne2 : q ≠ 2 := fun h2 ↦ hnot2a (h2 ▸ hqa)
      have hq_dvd_rhs : q ∣ 2 ^ (m - 2) * p ^ n := hred ▸ dvd_mul_of_dvd_right hqa a0
      have hcop_q_2 : Nat.Coprime q (2 ^ (m - 2)) :=
        ((Nat.coprime_primes hq Nat.prime_two).mpr hq_ne2).pow_right (m - 2)
      have hq_dvd_pn : q ∣ p ^ n := hcop_q_2.dvd_of_dvd_mul_left hq_dvd_rhs
      have hqp : q = p :=
        ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_dvd_pn)).resolve_left hq.ne_one
      exact hqp ▸ hqa
    have hp_not_dvd_a0 : ¬ p ∣ a0 := fun hpa0 ↦
      hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hpa0 hp_dvd_a)
    have hpn_dvd_a : p ^ n ∣ a :=
      ((hp.coprime_iff_not_dvd.mpr hp_not_dvd_a0).pow_left n).dvd_of_dvd_mul_left
        (hred.symm ▸ dvd_mul_left _ _)
    have ha_odd : Odd a := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hnot2a ⟨k, by omega⟩
    have ha_dvd_pn : a ∣ p ^ n :=
      ((Nat.coprime_two_right.mpr ha_odd).pow_right (m - 2)).dvd_of_dvd_mul_left
        (hred ▸ dvd_mul_left _ _)
    have ha_eq : a = p ^ n := Nat.dvd_antisymm ha_dvd_pn hpn_dvd_a
    have ha0_eq : a0 = 2 ^ (m - 2) := by
      rw [ha_eq] at hred
      exact Nat.mul_right_cancel (Nat.pow_pos hp.pos) hred
    have h2m1_split : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [← _root_.pow_succ', show m - 2 + 1 = m - 1 by omega]
    exact ⟨hm3, by rw [ha0, ha0_eq, h2m1_split], by rw [ha, ha_eq]⟩
  have hY_mod4 : Y % 4 = 1 ∨ Y % 4 = 3 := by obtain ⟨k, rfl⟩ := hY_odd; omega
  rcases hY_mod4 with h1 | h3
  · have hB_gt2 : 2 < Y + 1 := by omega
    obtain ⟨hm3, hA, hB⟩ := extract_pair hY2_eq hgcd2 (by omega) (by omega) (by omega) hB_gt2
    refine ⟨hm3, 1, Or.inl rfl, ?_, ?_⟩
    · zify [show 1 ≤ Y by omega] at hA; exact hA
    · exact_mod_cast hB
  · have hB_gt2 : 2 < Y - 1 := by
      by_contra hle
      have hY3 : Y = 3 := by omega
      subst hY3
      have h8 : 2 ^ m * p ^ n = 8 := by simpa using heq.symm
      have hp8 : p ∣ 8 := h8 ▸ dvd_mul_of_dvd_right (dvd_pow_self p hn.ne') _
      have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using hp8)
      exact hp_ne2 (((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one)
    have hmul_comm : (Y + 1) * (Y - 1) = 2 ^ m * p ^ n := by rw [mul_comm, hY2_eq]
    have hgcd_comm : Nat.gcd (Y + 1) (Y - 1) = 2 := by rw [Nat.gcd_comm, hgcd2]
    obtain ⟨hm3, hA, hB⟩ := extract_pair hmul_comm hgcd_comm (by omega) (by omega) (by omega) hB_gt2
    refine ⟨hm3, -1, Or.inr rfl, ?_, ?_⟩
    · have : (Y : ℤ) - (-1) = ((Y + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact_mod_cast hA
    · have : (Y : ℤ) + (-1) = ((Y - 1 : ℕ) : ℤ) := by
        zify [show 1 ≤ Y by omega]; ring
      rw [this]; exact_mod_cast hB

private lemma pow_sub_one_two_pow_small_m {X k p m n : ℕ} (hX : 1 < X) (hk : 0 < k)
    (hm3 : 3 ≤ m) (hm5 : m ≤ 5) (hn : 0 < n) (hp : p.Prime) (hp_odd : Odd p)
    {ζ : ℤ} (hζ : ζ = 1 ∨ ζ = -1)
    (h1 : (X : ℤ) ^ k - ζ = 2 ^ (m - 1))
    (h2 : (X : ℤ) ^ k + ζ = 2 * (p : ℤ) ^ n) :
    (p = 3 ∧ X = 5 ∧ 2 * k = 2 ∧ m = 3 ∧ n = 1) ∨
    (p = 3 ∧ X = 7 ∧ 2 * k = 2 ∧ m = 4 ∧ n = 1) ∨
    (p = 5 ∧ X = 9 ∧ 2 * k = 2 ∧ m = 4 ∧ n = 1) ∨
    (p = 5 ∧ X = 3 ∧ 2 * k = 4 ∧ m = 4 ∧ n = 1) ∨
    (p = 3 ∧ X = 17 ∧ 2 * k = 2 ∧ m = 5 ∧ n = 2) ∨
    (p = 7 ∧ X = 15 ∧ 2 * k = 2 ∧ m = 5 ∧ n = 1) := by
  have hk_le : k ≤ 4 := by
    by_contra! hk5
    have h32 : (32 : ℤ) ≤ (X : ℤ) ^ k := by
      have h2k : 2 ^ 5 ≤ X ^ k :=
        le_trans (Nat.pow_le_pow_right (by decide) hk5) (Nat.pow_le_pow_left hX k)
      exact_mod_cast h2k
    have hpow2 : (2 : ℤ) ^ (m - 1) ≤ 16 := by
      have : 2 ^ (m - 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    omega
  have hn_le : n ≤ 2 := by
    by_contra! hn3
    have h3p : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨t, ht⟩ := hp_odd
      omega
    have h27 : (27 : ℤ) ≤ (p : ℤ) ^ n := by
      have h3n : 3 ^ 3 ≤ p ^ n :=
        le_trans (Nat.pow_le_pow_right (by decide) hn3) (Nat.pow_le_pow_left h3p n)
      exact_mod_cast h3n
    have hpow2 : (2 : ℤ) ^ (m - 1) ≤ 16 := by
      have : 2 ^ (m - 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    rcases hζ with rfl | rfl <;> omega
  have h3p : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hp_odd
    omega
  have hp_sq : 9 ≤ p ^ 2 := by nlinarith
  have h8 : ∀ a : ℕ, 2 ≤ a → 8 ≤ a ^ 3 := fun a ha ↦
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left ha 3)
  have h16 : ∀ a : ℕ, 2 ≤ a → 16 ≤ a ^ 4 := fun a ha ↦
    le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left ha 4)
  interval_cases m <;> rcases hζ with rfl | rfl <;> norm_num at h1 h2
  · have hpn : p ^ n = 3 := by exact_mod_cast (by omega : (p : ℤ) ^ n = 3)
    have hn1 : n = 1 := by interval_cases n <;> simp_all
    subst hn1; simp only [pow_one] at hpn
    have hXk : X ^ k = 5 := by exact_mod_cast (by omega : (X : ℤ) ^ k = 5)
    have hk1 : k = 1 := by
      interval_cases k
      · rfl
      · have hle : X ≤ 2 := by nlinarith
        interval_cases X; simp at hXk
      · have := h8 X hX; omega
      · have := h16 X hX; omega
    subst hk1; simp only [pow_one] at hXk; exact Or.inl ⟨hpn, hXk, rfl, rfl, rfl⟩
  · have hpn : p ^ n = 1 := by exact_mod_cast (by omega : (p : ℤ) ^ n = 1)
    have hgt : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.one_lt
    omega
  · have hpn : p ^ n = 5 := by exact_mod_cast (by omega : (p : ℤ) ^ n = 5)
    have hn1 : n = 1 := by interval_cases n <;> simp_all
    subst hn1; simp only [pow_one] at hpn
    have hXk : X ^ k = 9 := by exact_mod_cast (by omega : (X : ℤ) ^ k = 9)
    interval_cases k
    · exact Or.inr (Or.inr (Or.inl ⟨hpn, by simpa using hXk, rfl, rfl, rfl⟩))
    · have hX3 : X = 3 := by nlinarith
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpn, hX3, rfl, rfl, rfl⟩)))
    · have hX_le : X ≤ 2 := by
        by_contra! h3
        have : 27 ≤ X ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left h3 3)
        omega
      interval_cases X; simp at hXk
    · have := h16 X hX; omega
  · have hpn : p ^ n = 3 := by exact_mod_cast (by omega : (p : ℤ) ^ n = 3)
    have hn1 : n = 1 := by interval_cases n <;> simp_all
    subst hn1; simp only [pow_one] at hpn
    have hXk : X ^ k = 7 := by exact_mod_cast (by omega : (X : ℤ) ^ k = 7)
    have hk1 : k = 1 := by
      interval_cases k
      · rfl
      · have hle : X ≤ 2 := by nlinarith
        interval_cases X; simp at hXk
      · have := h8 X hX; omega
      · have := h16 X hX; omega
    subst hk1; exact Or.inr (Or.inl ⟨hpn, by simpa using hXk, rfl, rfl, rfl⟩)
  · have hpn : p ^ n = 9 := by exact_mod_cast (by omega : (p : ℤ) ^ n = 9)
    have hp_n : p = 3 ∧ n = 2 := by
      interval_cases n
      · simp only [pow_one] at hpn; subst hpn; exact absurd hp (by decide)
      · exact ⟨by nlinarith, rfl⟩
    have hXk : X ^ k = 17 := by exact_mod_cast (by omega : (X : ℤ) ^ k = 17)
    have hk1 : k = 1 := by
      interval_cases k
      · rfl
      · have hle : X ≤ 4 := by nlinarith
        interval_cases X <;> simp at hXk
      · have hX_le : X ≤ 2 := by
          by_contra! h3
          have : 27 ≤ X ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left h3 3)
          omega
        interval_cases X; simp at hXk
      · have hX_le : X ≤ 2 := by
          by_contra! h3
          have : 81 ≤ X ^ 4 := le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_left h3 4)
          omega
        interval_cases X; simp at hXk
    subst hk1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp_n.1, by simpa using hXk, rfl, rfl, hp_n.2⟩))))
  · have hpn : p ^ n = 7 := by exact_mod_cast (by omega : (p : ℤ) ^ n = 7)
    have hn1 : n = 1 := by interval_cases n <;> simp_all
    subst hn1; simp only [pow_one] at hpn
    have hXk : X ^ k = 15 := by exact_mod_cast (by omega : (X : ℤ) ^ k = 15)
    have hk1 : k = 1 := by
      interval_cases k
      · rfl
      · have hle : X ≤ 3 := by nlinarith
        interval_cases X <;> simp at hXk
      · have hX_le : X ≤ 2 := by
          by_contra! h3
          have : 27 ≤ X ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left h3 3)
          omega
        interval_cases X; simp at hXk
      · have := h16 X hX; omega
    subst hk1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hpn, by simpa using hXk, rfl, rfl, rfl⟩))))

private lemma odd_two_prime_power_step {X l p q m n : ℕ} (hX : 2 < X) (hl : 1 < l) (hl_odd : Odd l)
    (hm : 0 < m) (hn : 0 < n) (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hq_odd : Odd q)
    (hpq : p ≠ q) (hX1 : X ≡ 1 [MOD q]) (hf0 : ¬ p ∣ X - 1)
    (heq : X ^ l - 1 = p ^ m * q ^ n) :
    (l = q ∧ 1 < n ∧ X - 1 = q ^ (n - 1) ∧ (X ^ q - 1) / (X - 1) = p ^ m * q ∧
      p ≡ 1 [MOD 2 * q]) ∨
    (l.Prime ∧ Odd l ∧ X - 1 = q ^ n ∧ (X ^ l - 1) / (X - 1) = p ^ m ∧
      p ≡ 1 [MOD 2 * l]) := by
  have hdiv_eq : (X - 1) * ((X ^ l - 1) / (X - 1)) = p ^ m * q ^ n := by
    rw [Nat.mul_pow_sub_one_div (by omega) l, heq]
  have hX1_dvd : X - 1 ∣ p ^ m * q ^ n := ⟨_, hdiv_eq.symm⟩
  have hX1_eq : X - 1 = q ^ padicValNat q (X - 1) := by
    have hX1_ne : X - 1 ≠ 0 := by omega
    have hpf : (X - 1).primeFactors ⊆ {q} := by
      intro r hr
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ p ^ m * q ^ n := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hX1_dvd
      rcases hr_p.dvd_mul.mp hr_dvd with hrp | hrq
      · exfalso
        have hr_eq_p : r = p :=
          ((Nat.dvd_prime hp).mp (hr_p.dvd_of_dvd_pow hrp)).resolve_left hr_p.ne_one
        exact hf0 (hr_eq_p ▸ Nat.dvd_of_mem_primeFactors hr)
      · have hr_eq_q : r = q :=
          ((Nat.dvd_prime hq).mp (hr_p.dvd_of_dvd_pow hrq)).resolve_left hr_p.ne_one
        simp [hr_eq_q]
    have hprod := Nat.prod_factorization_pow_eq_self hX1_ne
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    have hq_mem : q ∈ (X - 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, ((Nat.modEq_iff_dvd' (by omega)).mp hX1.symm), hX1_ne⟩
    have hpf_eq : (X - 1).primeFactors = {q} := by
      ext r
      exact ⟨fun hr ↦ hpf hr, fun hr ↦ (Finset.mem_singleton.mp hr) ▸ hq_mem⟩
    rw [hpf_eq, Finset.prod_singleton, Nat.factorization_def _ hq, ← Nat.padicValNat_def] at hprod
    exact hprod.symm
  set g := padicValNat q (X - 1)
  have hg_pos : 0 < g := by
    by_contra hg0
    have : g = 0 := by omega
    rw [this, pow_zero] at hX1_eq
    omega
  have hg_le : g ≤ n := by
    have hqg_dvd : q ^ g ∣ p ^ m * q ^ n := hX1_eq ▸ hX1_dvd
    have hcop_qg_pm : Nat.Coprime (q ^ g) (p ^ m) :=
      ((Nat.coprime_primes hq hp).mpr hpq.symm).pow g m
    have hqg_dvd_qn : q ^ g ∣ q ^ n := hcop_qg_pm.dvd_of_dvd_mul_left hqg_dvd
    exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hqg_dvd_qn
  by_cases hgn : g = n
  · subst hgn
    have hrep_eq : (X ^ l - 1) / (X - 1) = p ^ m := by
      nth_rw 1 [hX1_eq] at hdiv_eq
      rw [mul_comm (q ^ g)] at hdiv_eq
      exact Nat.mul_right_cancel (Nat.pow_pos hq.pos) hdiv_eq
    obtain ⟨hl_p, hl_odd', hmod⟩ :=
      Nat.prime_and_modEq_of_pow_sub_one_div_eq_prime_pow (by omega) hl hl_odd hp hp_odd hm hrep_eq
    exact Or.inr ⟨hl_p, hl_odd', hX1_eq, hrep_eq, hmod⟩
  · have hg_lt : g < n := lt_of_le_of_ne hg_le hgn
    have hrep_eq : (X ^ l - 1) / (X - 1) = p ^ m * q ^ (n - g) := by
      have hqn : q ^ n = q ^ g * q ^ (n - g) := by rw [← pow_add, Nat.add_sub_cancel' hg_le]
      nth_rw 1 [hX1_eq] at hdiv_eq
      rw [hqn, ← mul_assoc, mul_comm (p ^ m) (q ^ g), mul_assoc] at hdiv_eq
      exact Nat.mul_left_cancel (Nat.pow_pos hq.pos) hdiv_eq
    have hval_rep : padicValNat q ((X ^ l - 1) / (X - 1)) = n - g := by
      have : Fact q.Prime := ⟨hq⟩
      have hcop_q_pm : Nat.Coprime q (p ^ m) :=
        ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right m
      rw [Nat.padicValNat_def, hrep_eq,
        Nat.multiplicity_mul (pow_ne_zero m hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        multiplicity_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop_q_pm), zero_add,
        Nat.multiplicity_prime_pow]
    have hval_l := Nat.padicValNat_pow_sub_one_div_of_modEq_one (by omega) hl.pos hq hq_odd hX1
    rw [hval_rep] at hval_l
    have hq_dvd_l : q ∣ l := by
      have : Fact q.Prime := ⟨hq⟩
      have hpow_dvd : q ^ (n - g) ∣ l := by
        rw [Nat.padicValNat_def] at hval_l
        rw [hval_l]
        exact pow_multiplicity_dvd q l
      exact dvd_trans (dvd_pow_self q (by omega)) hpow_dvd
    set a := l / q
    have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd_l) hq.pos
    have hl_eq : l = a * q := (Nat.div_mul_cancel hq_dvd_l).symm
    have ha1 : a = 1 := by
      by_contra ha_ne
      have ha_gt : 1 < a := by omega
      have hXa_gt : 1 < X ^ a := Nat.one_lt_pow ha_pos.ne' (by omega)
      have hXa_mod : X ^ a ≡ 1 [MOD q] := by simpa using hX1.pow a
      have hfac := Nat.pow_sub_one_div_mul_eq (by omega : 1 < X) ha_pos q
      rw [← hl_eq, hrep_eq] at hfac
      set Ra := (X ^ a - 1) / (X - 1)
      set Rq := ((X ^ a) ^ q - 1) / (X ^ a - 1)
      have hRq_exact := Nat.exactDvd_pow_sub_one_div_of_modEq_one hXa_gt hq hq_odd hXa_mod
      have hRq_lt := Nat.lt_pow_sub_one_div hXa_gt hq.one_lt
      have hp_dvd_Rq : p ∣ Rq := by
        by_contra hp_not
        have hRq_dvd : Rq ∣ p ^ m * q ^ (n - g) := ⟨Ra, by rw [hfac, mul_comm]⟩
        have hRq_dvd_q : Rq ∣ q ^ (n - g) :=
          ((hp.coprime_iff_not_dvd.mpr hp_not).symm.pow_right m).dvd_of_dvd_mul_left hRq_dvd
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp hRq_dvd_q
        have hj_le1 : j ≤ 1 := by
          by_contra! hj2
          exact hRq_exact.2 (by change q ^ 2 ∣ Rq; rw [hj]; exact Nat.pow_dvd_pow q hj2)
        have hRq_le_q : Rq ≤ q :=
          hj ▸ (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hj_le1)
        omega
      by_cases hp_dvd_Ra : p ∣ Ra
      · have hXa_p : X ^ a ≡ 1 [MOD p] := by
          have hdvd_p : p ∣ X ^ a - 1 := by
            rw [← Nat.mul_pow_sub_one_div (by omega) a]
            exact dvd_mul_of_dvd_right hp_dvd_Ra _
          exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow a X (by omega))).mpr hdvd_p).symm
        have hRq_mod := Nat.pow_sub_one_div_modEq_of_modEq_one hXa_gt hXa_p q
        have hp_dvd_q : p ∣ q :=
          Nat.modEq_zero_iff_dvd.mp (hRq_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_dvd_Rq))
        exact hpq (((Nat.dvd_prime hq).mp hp_dvd_q).resolve_left hp.ne_one)
      · have hRa_dvd : Ra ∣ p ^ m * q ^ (n - g) := ⟨Rq, hfac⟩
        have hRa_dvd_q : Ra ∣ q ^ (n - g) :=
          ((hp.coprime_iff_not_dvd.mpr hp_dvd_Ra).symm.pow_right m).dvd_of_dvd_mul_left hRa_dvd
        obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hq).mp hRa_dvd_q
        exfalso
        exact pow_dvd_of_padicValNat_eq (by omega) ha_gt hq hq_odd hX1 hc
    have hl_q : l = q := by rw [hl_eq, ha1, one_mul]
    rw [hl_q] at hval_l hrep_eq
    have hval_qq : padicValNat q q = 1 := by
      have : Fact q.Prime := ⟨hq⟩
      rw [Nat.padicValNat_def, Nat.multiplicity_self hq.one_lt]
    rw [hval_qq] at hval_l
    have hn_gt : 1 < n := by omega
    have hng1 : n - g = 1 := hval_l
    have hg_eq : g = n - 1 := by omega
    rw [hg_eq] at hX1_eq
    rw [hng1, pow_one] at hrep_eq
    have hp_dvd_quot : p ∣ (X ^ q - 1) / (q * (X - 1)) := by
      rw [mul_comm, ← Nat.div_div_eq_div_mul, hrep_eq, Nat.mul_div_cancel _ hq.pos]
      exact dvd_pow_self p hm.ne'
    have hmod_p := Nat.modEq_one_two_mul_of_prime_dvd_pow_sub_one_div_div (by omega) hq hq_odd
      hX1 hp hp_dvd_quot
    exact Or.inl ⟨hl_q, hn_gt, hX1_eq, hrep_eq, hmod_p⟩

private lemma coprime_even_pow_sub_one_split {X k : ℕ} (hX : 1 < X) (hk : 0 < k)
    (hX_even : 2 ∣ X) :
    Nat.Coprime (X ^ k - 1) (X ^ k + 1) := by
  have hY_even : 2 ∣ X ^ k := dvd_pow hX_even hk.ne'
  have hY_ge2 : 2 ≤ X ^ k := Nat.le_of_dvd (Nat.pow_pos (by omega)) hY_even
  have hdvd2 : Nat.gcd (X ^ k - 1) (X ^ k + 1) ∣ 2 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (X ^ k - 1) (X ^ k + 1))
      (Nat.gcd_dvd_left (X ^ k - 1) (X ^ k + 1))
    rwa [show (X ^ k + 1) - (X ^ k - 1) = 2 by omega] at h
  have hodd_sub : Odd (X ^ k - 1) := by obtain ⟨t, ht⟩ := hY_even; exact ⟨t - 1, by omega⟩
  have hg_odd : Odd (Nat.gcd (X ^ k - 1) (X ^ k + 1)) :=
    hodd_sub.of_dvd_nat (Nat.gcd_dvd_left _ _)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
  · exact h1
  · exact absurd (h2 ▸ even_two) (Nat.not_even_iff_odd.mpr hg_odd)

private lemma eq_two_of_pow_sub_one_eq_one {X k : ℕ} (hX : 1 < X) (hk : 0 < k)
    (hsub : X ^ k - 1 = 1) : X = 2 ∧ k = 1 := by
  have hXk2 : X ^ k = 2 := by omega
  have hX2 : X = 2 := by
    have : X ≤ X ^ k := Nat.le_self_pow hk.ne' X
    omega
  subst hX2
  have hk1 : k = 1 := by
    by_contra hk_ne
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨rfl, hk1⟩

private lemma dvd_exp_of_prime_dvd_both {X l p q m n : ℕ} (hX : 2 < X) (hl : 1 < l)
    (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hq_odd : Odd q) (hpq : p ≠ q)
    (hp_X1 : p ∣ X - 1) (hq_X1 : q ∣ X - 1)
    (hdiv_eq : (X - 1) * ((X ^ l - 1) / (X - 1)) = p ^ m * q ^ n) :
    p ∣ l := by
  have hXp : X ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hp_X1).symm
  have hXq : X ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (by omega)).mpr hq_X1).symm
  have hrep_dvd : (X ^ l - 1) / (X - 1) ∣ p ^ m * q ^ n :=
    ⟨X - 1, by rw [← hdiv_eq, mul_comm]⟩
  have : Fact p.Prime := ⟨hp⟩
  have hfp_lt : padicValNat p (X - 1) < m := by
    by_contra hge
    have hpm_dvd : p ^ m ∣ X - 1 := by
      have hle : m ≤ multiplicity p (X - 1) := by simpa [Nat.padicValNat_def] using hge
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mpr hle
    have hnot_p_rep : ¬ p ∣ (X ^ l - 1) / (X - 1) := by
      intro hp_rep
      have hle_m : m + 1 ≤ multiplicity p (p ^ m * q ^ n) := by
        rw [← hdiv_eq]
        have h1 : p ^ m * p ∣ (X - 1) * ((X ^ l - 1) / (X - 1)) := Nat.mul_dvd_mul hpm_dvd hp_rep
        rw [← pow_succ] at h1
        exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one
          (mul_ne_zero (by omega) (Nat.pow_sub_one_div_pos (by omega) hl.pos).ne')).mp h1
      have hcop_q_p : Nat.Coprime (q ^ n) p := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left n
      have hmul_val : multiplicity p (p ^ m * q ^ n) = m := by
        rw [Nat.multiplicity_mul (pow_ne_zero m hp.ne_zero) (pow_ne_zero n hq.ne_zero),
          Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd
            (hp.coprime_iff_not_dvd.mp hcop_q_p.symm), add_zero]
      omega
    have hrep_dvd_qn : (X ^ l - 1) / (X - 1) ∣ q ^ n :=
      ((hp.coprime_iff_not_dvd.mpr hnot_p_rep).symm.pow_right m).dvd_of_dvd_mul_left hrep_dvd
    obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hq).mp hrep_dvd_qn
    exact pow_dvd_of_padicValNat_eq (by omega) hl hq hq_odd hXq hc
  have hm_val : multiplicity p (p ^ m * q ^ n) = m := by
    have hcop_q_p : Nat.Coprime (q ^ n) p := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left n
    rw [Nat.multiplicity_mul (pow_ne_zero m hp.ne_zero) (pow_ne_zero n hq.ne_zero),
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd
        (hp.coprime_iff_not_dvd.mp hcop_q_p.symm), add_zero]
  have hsum : multiplicity p (X - 1) + multiplicity p ((X ^ l - 1) / (X - 1)) = m := by
    rw [← Nat.multiplicity_mul (by omega) (Nat.pow_sub_one_div_pos (by omega) hl.pos).ne',
      hdiv_eq, hm_val]
  have hpos : 0 < multiplicity p ((X ^ l - 1) / (X - 1)) := by
    rw [Nat.padicValNat_def] at hfp_lt
    omega
  have hp_dvd_rep : p ^ 1 ∣ (X ^ l - 1) / (X - 1) :=
    (Nat.pow_dvd_iff_le_multiplicity hp.ne_one
      (Nat.pow_sub_one_div_pos (by omega) hl.pos).ne').mpr hpos
  have hvp := Nat.padicValNat_pow_sub_one_div_of_modEq_one (by omega) hl.pos hp hp_odd hXp
  have h1 : 1 ≤ multiplicity p l := by
    rw [← Nat.padicValNat_def, ← hvp, Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one
      (Nat.pow_sub_one_div_pos (by omega) hl.pos).ne').mp hp_dvd_rep
  simpa only [pow_one] using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hl.ne_zero).mpr h1

end Helpers

section MainLemmas

/-- Classification of natural numbers $X > 1$, $l > 1$, $m > 0$, $n > 0$, and odd primes $p$
satisfying $X^l - 1 = 2^m p^n$: either $(p, X, l, m, n)$ is one of the six sporadic tuples
$(3, 5, 2, 3, 1)$, $(3, 7, 2, 4, 1)$, $(5, 9, 2, 4, 1)$, $(5, 3, 4, 4, 1)$, $(3, 17, 2, 5, 2)$,
or $(7, 15, 2, 5, 1)$; or $l = 2$, $6 \le m$, $n = 1$, and there exists $\zeta \in \{1, -1\}$ with
$X = 2^{m - 1} + \zeta$ and $p = 2^{m - 2} + \zeta$; or $l$ is an odd prime with $X - 1 = 2^m$,
$(X^l - 1)/(X - 1) = p^n$, and $p \equiv 1 \pmod{2l}$. -/
theorem pow_sub_one_eq_two_pow_mul_prime_pow {X l p m n : ℕ} (hX : 1 < X) (hl : 1 < l) (hm : 0 < m)
    (hn : 0 < n) (hp : p.Prime) (hp_odd : Odd p) (heq : X ^ l - 1 = 2 ^ m * p ^ n) :
    (p = 3 ∧ X = 5 ∧ l = 2 ∧ m = 3 ∧ n = 1) ∨
    (p = 3 ∧ X = 7 ∧ l = 2 ∧ m = 4 ∧ n = 1) ∨
    (p = 5 ∧ X = 9 ∧ l = 2 ∧ m = 4 ∧ n = 1) ∨
    (p = 5 ∧ X = 3 ∧ l = 4 ∧ m = 4 ∧ n = 1) ∨
    (p = 3 ∧ X = 17 ∧ l = 2 ∧ m = 5 ∧ n = 2) ∨
    (p = 7 ∧ X = 15 ∧ l = 2 ∧ m = 5 ∧ n = 1) ∨
    (l = 2 ∧ 6 ≤ m ∧ n = 1 ∧ ∃ ζ : ℤ, (ζ = 1 ∨ ζ = -1) ∧
      (X : ℤ) = 2 ^ (m - 1) + ζ ∧ (p : ℤ) = 2 ^ (m - 2) + ζ) ∨
    (l.Prime ∧ Odd l ∧ X - 1 = 2 ^ m ∧ (X ^ l - 1) / (X - 1) = p ^ n ∧
      p ≡ 1 [MOD 2 * l]) := by
  by_cases hl_even : 2 ∣ l
  · obtain ⟨k, rfl⟩ := hl_even
    have hk_pos : 0 < k := by omega
    have hY_gt : 1 < X ^ k := Nat.one_lt_pow hk_pos.ne' hX
    have hY_odd : Odd (X ^ k) := by
      by_contra hnot
      have hev : Even (X ^ k) := Nat.not_odd_iff_even.mp hnot
      have hev_sq : Even ((X ^ k) ^ 2) := hev.pow_of_ne_zero (by decide)
      have hsq_eq : (X ^ k) ^ 2 = 2 ^ m * p ^ n + 1 := by
        have hpow : (X ^ k) ^ 2 = X ^ (2 * k) := by rw [← pow_mul, mul_comm]
        have h1 : 1 ≤ X ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
        rw [hpow]
        omega
      have hodd_rhs : Odd (2 ^ m * p ^ n + 1) :=
        Even.add_one ((even_two.pow_of_ne_zero hm.ne').mul_right _)
      exact Nat.not_even_iff_odd.mpr hodd_rhs (hsq_eq ▸ hev_sq)
    have hY_ge3 : 3 ≤ X ^ k := by obtain ⟨t, ht⟩ := hY_odd; omega
    have hsq_eq : (X ^ k) ^ 2 - 1 = 2 ^ m * p ^ n := by
      rw [← pow_mul, mul_comm k 2]
      exact heq
    obtain ⟨hm3, ζ, hζ, hsub, hadd⟩ :=
      pow_sub_one_even_split hY_ge3 hY_odd hn hp hp_odd hsq_eq
    by_cases hm5 : m ≤ 5
    · have hsmall := pow_sub_one_two_pow_small_m hX hk_pos hm3 hm5 hn hp hp_odd hζ hsub hadd
      rcases hsmall with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · have hm6 : 6 ≤ m := by omega
      have hk1 : k = 1 := by
        by_contra hk_ne
        have hk2 : 2 ≤ k := by omega
        have habs : ((2 : ℤ) ^ (m - 1) - (X : ℤ) ^ k).natAbs = 1 := by
          rw [← hsub]
          rcases hζ with rfl | rfl <;> simp
        obtain ⟨hm_eq, _, _⟩ := (Nat.abs_two_pow_sub_pow_eq_one_iff hX hk2).mp habs
        omega
      subst hk1
      rw [pow_one] at hsub hadd
      have hn1 : n = 1 := by
        by_contra hn_ne
        have hn2 : 2 ≤ n := by omega
        have hpn_eq : (2 : ℤ) ^ (m - 2) - (p : ℤ) ^ n = -ζ := by
          have h2m1 : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
            rw [← _root_.pow_succ', show m - 2 + 1 = m - 1 by omega]
          linarith
        have habs : ((2 : ℤ) ^ (m - 2) - (p : ℤ) ^ n).natAbs = 1 := by
          rw [hpn_eq]
          rcases hζ with rfl | rfl <;> decide
        obtain ⟨hm_eq, _, _⟩ := (Nat.abs_two_pow_sub_pow_eq_one_iff hp.two_le hn2).mp habs
        omega
      subst hn1
      rw [pow_one] at hadd
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, hm6, rfl, ζ, hζ, ?_, ?_⟩))))))
      · linarith
      · have h2m1 : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
          rw [← _root_.pow_succ', show m - 2 + 1 = m - 1 by omega]
        linarith
  · have hl_odd : Odd l := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hl_even)
    have hdiv_eq : (X - 1) * ((X ^ l - 1) / (X - 1)) = 2 ^ m * p ^ n := by
      rw [Nat.mul_pow_sub_one_div hX l, heq]
    have hrep_odd : Odd ((X ^ l - 1) / (X - 1)) := Nat.odd_pow_sub_one_div_of_odd hX hl_odd
    have hrep_cop2 : Nat.Coprime ((X ^ l - 1) / (X - 1)) (2 ^ m) :=
      (Nat.coprime_two_right.mpr hrep_odd).pow_right m
    have hrep_dvd_pn : (X ^ l - 1) / (X - 1) ∣ p ^ n :=
      hrep_cop2.dvd_of_dvd_mul_left ⟨X - 1, by rw [← hdiv_eq, mul_comm]⟩
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hrep_dvd_pn
    have hrep_gt1 : 1 < (X ^ l - 1) / (X - 1) := Nat.one_lt_pow_sub_one_div hX hl
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · simp at hk_eq; omega
      · exact hkp
    have hkn : k = n := by
      by_contra hne
      have hk_lt : k < n := lt_of_le_of_ne hk_le hne
      have hX1_eq : X - 1 = 2 ^ m * p ^ (n - k) := by
        have hpn : p ^ n = p ^ k * p ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk_le]
        rw [hk_eq, hpn, ← mul_assoc, mul_comm (X - 1) (p ^ k), mul_comm (2 ^ m) (p ^ k), mul_assoc]
          at hdiv_eq
        exact Nat.mul_left_cancel (Nat.pow_pos hp.pos) hdiv_eq
      have hp_dvd_X1 : p ∣ X - 1 := by
        rw [hX1_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      have hX1_mod : X ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hp_dvd_X1).symm
      exact pow_dvd_of_padicValNat_eq hX hl hp hp_odd hX1_mod hk_eq
    subst hkn
    have hX1_eq : X - 1 = 2 ^ m := by
      rw [hk_eq] at hdiv_eq
      exact Nat.mul_right_cancel (Nat.pow_pos hp.pos) hdiv_eq
    obtain ⟨hl_p, hl_odd', hmod⟩ :=
      Nat.prime_and_modEq_of_pow_sub_one_div_eq_prime_pow hX hl hl_odd hp hp_odd hn hk_eq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨hl_p, hl_odd', hX1_eq, hk_eq, hmod⟩))))))

/-- Classification of natural numbers $X > 1$, $l > 1$, $m > 0$, $n > 0$, and odd primes $p, q$
satisfying $X^l - 1 = p^m q^n$: either $2 \mid l$ and $X^{l/2} + \zeta = p^m$,
$X^{l/2} - \zeta = q^n$ for some $\zeta \in \{1, -1\}$; or $2 \nmid l$ and $X = 2$ with
$2^l - 1 = p^m q^n$; or $l = p$, $1 < m$, $X - 1 = p^{m - 1}$, $(X^p - 1)/(X - 1) = p q^n$, and
$q \equiv 1 \pmod{2p}$; or $l = q$, $1 < n$, $X - 1 = q^{n - 1}$, $(X^q - 1)/(X - 1) = p^m q$,
and $p \equiv 1 \pmod{2q}$; or $l$ is an odd prime with either $X - 1 = p^m$,
$(X^l - 1)/(X - 1) = q^n$, $q \equiv 1 \pmod{2l}$ or $X - 1 = q^n$, $(X^l - 1)/(X - 1) = p^m$,
$p \equiv 1 \pmod{2l}$. -/
theorem pow_sub_one_eq_prime_pow_mul_prime_pow {X l p q m n : ℕ} (hX : 1 < X) (hl : 1 < l)
    (hm : 0 < m) (hn : 0 < n) (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hq_odd : Odd q)
    (heq : X ^ l - 1 = p ^ m * q ^ n) :
    (2 ∣ l ∧ ∃ ζ : ℤ, (ζ = 1 ∨ ζ = -1) ∧
      (X : ℤ) ^ (l / 2) + ζ = p ^ m ∧ (X : ℤ) ^ (l / 2) - ζ = q ^ n) ∨
    (¬ 2 ∣ l ∧ X = 2 ∧ 2 ^ l - 1 = p ^ m * q ^ n) ∨
    (l = p ∧ 1 < m ∧ X - 1 = p ^ (m - 1) ∧ (X ^ p - 1) / (X - 1) = p * q ^ n ∧
      q ≡ 1 [MOD 2 * p]) ∨
    (l = q ∧ 1 < n ∧ X - 1 = q ^ (n - 1) ∧ (X ^ q - 1) / (X - 1) = p ^ m * q ∧
      p ≡ 1 [MOD 2 * q]) ∨
    (l.Prime ∧ Odd l ∧ X - 1 = p ^ m ∧ (X ^ l - 1) / (X - 1) = q ^ n ∧
      q ≡ 1 [MOD 2 * l]) ∨
    (l.Prime ∧ Odd l ∧ X - 1 = q ^ n ∧ (X ^ l - 1) / (X - 1) = p ^ m ∧
      p ≡ 1 [MOD 2 * l]) := by
  have hX_even : 2 ∣ X := by
    by_contra hodd
    have hX_odd : Odd X := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hodd)
    have hXl_odd : Odd (X ^ l) := hX_odd.pow
    have hev_sub : Even (X ^ l - 1) := by obtain ⟨t, ht⟩ := hXl_odd; exact ⟨t, by omega⟩
    have hodd_rhs : Odd (p ^ m * q ^ n) := (hp_odd.pow).mul (hq_odd.pow)
    exact Nat.not_even_iff_odd.mpr hodd_rhs (heq ▸ hev_sub)
  by_cases hpq : p = q
  · subst hpq
    have heq' : X ^ l - 1 = p ^ (m + n) := by rw [heq, pow_add]
    by_cases hl_even : 2 ∣ l
    · exfalso
      obtain ⟨k, rfl⟩ := hl_even
      have hk_pos : 0 < k := by omega
      have hY_even : 2 ∣ X ^ k := dvd_pow hX_even hk_pos.ne'
      have hY_ge2 : 2 ≤ X ^ k := Nat.le_of_dvd (Nat.pow_pos (by omega)) hY_even
      have hmul : (X ^ k - 1) * (X ^ k + 1) = p ^ (m + n) := by
        have h1 : (X ^ k - 1) * (X ^ k + 1) = (X ^ k) ^ 2 - 1 := by
          zify [show 1 ≤ X ^ k by omega, show 1 ≤ (X ^ k) ^ 2 by nlinarith]
          ring
        rw [h1, ← pow_mul, mul_comm k 2, heq']
      have hcop := coprime_even_pow_sub_one_split hX hk_pos hX_even
      have hsub_eq1 : X ^ k - 1 = 1 := by
        have hd1 : X ^ k - 1 ∣ p ^ (m + n) := ⟨X ^ k + 1, hmul.symm⟩
        have hd2 : X ^ k + 1 ∣ p ^ (m + n) := ⟨X ^ k - 1, by rw [mul_comm, ← hmul]⟩
        obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hd1
        obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hd2
        rcases Nat.eq_zero_or_pos a with rfl | ha_pos
        · simpa only [pow_zero] using ha
        · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
          · simp at hb; omega
          · exfalso
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
              (ha ▸ dvd_pow_self p ha_pos.ne') (hb ▸ dvd_pow_self p hb_pos.ne'))
      obtain ⟨rfl, rfl⟩ := eq_two_of_pow_sub_one_eq_one hX hk_pos hsub_eq1
      norm_num at heq'
      have h3p : 3 ≤ p := by
        have := hp.two_le
        obtain ⟨t, ht⟩ := hp_odd
        omega
      have hmn2 : 2 ≤ m + n := by omega
      have h9 : 9 ≤ p ^ (m + n) :=
        le_trans (by decide : 9 ≤ 3 ^ 2)
          (le_trans (Nat.pow_le_pow_right (by decide) hmn2) (Nat.pow_le_pow_left h3p (m + n)))
      omega
    · by_cases hX2 : X = 2
      · subst hX2
        exact Or.inr (Or.inl ⟨hl_even, rfl, heq⟩)
      · exfalso
        have hX_gt2 : 2 < X := by omega
        have hdiv_eq : (X - 1) * ((X ^ l - 1) / (X - 1)) = p ^ (m + n) := by
          rw [Nat.mul_pow_sub_one_div hX l, heq']
        have hX1_dvd : X - 1 ∣ p ^ (m + n) := ⟨_, hdiv_eq.symm⟩
        have hrep_dvd : (X ^ l - 1) / (X - 1) ∣ p ^ (m + n) := ⟨_, by rw [← hdiv_eq, mul_comm]⟩
        obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hX1_dvd
        obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hrep_dvd
        have ha_pos : 0 < a := by
          rcases Nat.eq_zero_or_pos a with rfl | hap
          · simp at ha; omega
          · exact hap
        have hp_dvd_X1 : p ∣ X - 1 := ha ▸ dvd_pow_self p ha_pos.ne'
        have hX1_mod : X ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hp_dvd_X1).symm
        exact pow_dvd_of_padicValNat_eq hX hl hp hp_odd hX1_mod hb
  · by_cases hl_even : 2 ∣ l
    · obtain ⟨k, hk_eq⟩ := hl_even
      have hk_pos : 0 < k := by omega
      have hY_even : 2 ∣ X ^ k := dvd_pow hX_even hk_pos.ne'
      have hY_ge2 : 2 ≤ X ^ k := Nat.le_of_dvd (Nat.pow_pos (by omega)) hY_even
      have hmul : (X ^ k - 1) * (X ^ k + 1) = p ^ m * q ^ n := by
        have h1 : (X ^ k - 1) * (X ^ k + 1) = (X ^ k) ^ 2 - 1 := by
          zify [show 1 ≤ X ^ k by omega, show 1 ≤ (X ^ k) ^ 2 by nlinarith]
          ring
        rw [h1, ← pow_mul, mul_comm k 2, ← hk_eq, heq]
      have hcop := coprime_even_pow_sub_one_split hX hk_pos hX_even
      have hsub_gt1 : 1 < X ^ k - 1 := by
        by_contra hle
        have hsub1 : X ^ k - 1 = 1 := by omega
        obtain ⟨rfl, rfl⟩ := eq_two_of_pow_sub_one_eq_one hX hk_pos hsub1
        have hl2 : l = 2 := by omega
        subst hl2
        norm_num at heq
        have h3p : 3 ≤ p := by
          have := hp.two_le
          obtain ⟨t, ht⟩ := hp_odd
          omega
        have h3q : 3 ≤ q := by
          have := hq.two_le
          obtain ⟨t, ht⟩ := hq_odd
          omega
        have hp_ge : 3 ≤ p ^ m := le_trans h3p (Nat.le_self_pow hm.ne' p)
        have hq_ge : 3 ≤ q ^ n := le_trans h3q (Nat.le_self_pow hn.ne' q)
        have h9 : 9 ≤ p ^ m * q ^ n := by nlinarith
        omega
      have hk_div : l / 2 = k := by omega
      have hpm_or : p ^ m ∣ X ^ k - 1 ∨ p ^ m ∣ X ^ k + 1 := by
        have hp_dvd : p ∣ (X ^ k - 1) * (X ^ k + 1) :=
          hmul.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p hm.ne') _
        rcases hp.dvd_mul.mp hp_dvd with hp_sub | hp_add
        · left
          have hp_not_add : ¬ p ∣ X ^ k + 1 := fun h ↦
            hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_sub h)
          exact ((hp.coprime_iff_not_dvd.mpr hp_not_add).pow_left m).dvd_of_dvd_mul_right
            ⟨q ^ n, hmul⟩
        · right
          have hp_not_sub : ¬ p ∣ X ^ k - 1 := fun h ↦
            hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hp_add)
          exact ((hp.coprime_iff_not_dvd.mpr hp_not_sub).pow_left m).dvd_of_dvd_mul_left
            ⟨q ^ n, hmul⟩
      rcases hpm_or with hpm_sub | hpm_add
      · have hq_not_sub : ¬ q ∣ X ^ k - 1 := by
          intro hq_sub
          have hqn_not : ¬ q ^ n ∣ X ^ k - 1 := by
            intro hqn
            have hcop_pq : Nat.Coprime (p ^ m) (q ^ n) :=
              ((Nat.coprime_primes hp hq).mpr hpq).pow m n
            have hmul_dvd := hcop_pq.mul_dvd_of_dvd_of_dvd hpm_sub hqn
            have hle := Nat.le_of_dvd (by omega) hmul_dvd
            have hlt : X ^ k - 1 < p ^ m * q ^ n := by
              rw [← hmul]
              exact lt_mul_of_one_lt_right (by omega) (by omega)
            omega
          have hqm : q ∣ (X ^ k - 1) * (X ^ k + 1) :=
            hmul.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self q hn.ne') _
          have hq_add : q ∣ X ^ k + 1 := (hq.dvd_mul.mp hqm).resolve_left fun hs ↦ by
            have hq_not_add : ¬ q ∣ X ^ k + 1 := fun ha ↦
              hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hs ha)
            exact hqn_not (((hq.coprime_iff_not_dvd.mpr hq_not_add).pow_left n).dvd_of_dvd_mul_right
              ⟨p ^ m, by rw [hmul, mul_comm]⟩)
          exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_sub hq_add)
        have hqn_add : q ^ n ∣ X ^ k + 1 :=
          ((hq.coprime_iff_not_dvd.mpr hq_not_sub).pow_left n).dvd_of_dvd_mul_left
            ⟨p ^ m, by rw [hmul, mul_comm]⟩
        have hsub_dvd_pm : X ^ k - 1 ∣ p ^ m :=
          ((Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr hq_not_sub)).pow_right
            n).dvd_of_dvd_mul_right ⟨X ^ k + 1, hmul.symm⟩
        have hsub_eq : X ^ k - 1 = p ^ m := Nat.dvd_antisymm hsub_dvd_pm hpm_sub
        have hadd_eq : X ^ k + 1 = q ^ n := by
          rw [hsub_eq] at hmul
          exact Nat.mul_left_cancel (Nat.pow_pos hp.pos) hmul
        refine Or.inl ⟨⟨k, hk_eq⟩, -1, Or.inr rfl, ?_, ?_⟩
        · rw [hk_div]
          have hcast : ((X ^ k - 1 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) := congrArg Nat.cast hsub_eq
          push_cast [Nat.cast_sub (by omega : 1 ≤ X ^ k)] at hcast
          linear_combination hcast
        · rw [hk_div]
          have hcast : ((X ^ k + 1 : ℕ) : ℤ) = ((q ^ n : ℕ) : ℤ) := congrArg Nat.cast hadd_eq
          push_cast at hcast
          linear_combination hcast
      · have hq_not_add : ¬ q ∣ X ^ k + 1 := by
          intro hq_add
          have hqn_not : ¬ q ^ n ∣ X ^ k + 1 := by
            intro hqn
            have hcop_pq : Nat.Coprime (p ^ m) (q ^ n) :=
              ((Nat.coprime_primes hp hq).mpr hpq).pow m n
            have hmul_dvd := hcop_pq.mul_dvd_of_dvd_of_dvd hpm_add hqn
            have hle := Nat.le_of_dvd (by omega) hmul_dvd
            have hlt : X ^ k + 1 < p ^ m * q ^ n := by
              rw [← hmul]
              exact lt_mul_of_one_lt_left (by omega) hsub_gt1
            omega
          have hqm : q ∣ (X ^ k - 1) * (X ^ k + 1) :=
            hmul.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self q hn.ne') _
          have hq_sub : q ∣ X ^ k - 1 := (hq.dvd_mul.mp hqm).resolve_right fun ha ↦ by
            have hq_not_sub : ¬ q ∣ X ^ k - 1 := fun hs ↦
              hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hs ha)
            exact hqn_not (((hq.coprime_iff_not_dvd.mpr hq_not_sub).pow_left n).dvd_of_dvd_mul_left
              ⟨p ^ m, by rw [hmul, mul_comm]⟩)
          exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_sub hq_add)
        have hqn_sub : q ^ n ∣ X ^ k - 1 :=
          ((hq.coprime_iff_not_dvd.mpr hq_not_add).pow_left n).dvd_of_dvd_mul_right
            ⟨p ^ m, by rw [hmul, mul_comm]⟩
        have hadd_dvd_pm : X ^ k + 1 ∣ p ^ m :=
          ((Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr hq_not_add)).pow_right
            n).dvd_of_dvd_mul_right ⟨X ^ k - 1, by rw [← hmul, mul_comm]⟩
        have hadd_eq : X ^ k + 1 = p ^ m := Nat.dvd_antisymm hadd_dvd_pm hpm_add
        have hsub_eq : X ^ k - 1 = q ^ n := by
          rw [mul_comm (X ^ k - 1), hadd_eq] at hmul
          exact Nat.mul_left_cancel (Nat.pow_pos hp.pos) hmul
        refine Or.inl ⟨⟨k, hk_eq⟩, 1, Or.inl rfl, ?_, ?_⟩
        · rw [hk_div]
          exact_mod_cast hadd_eq
        · rw [hk_div]
          have hcast : ((X ^ k - 1 : ℕ) : ℤ) = ((q ^ n : ℕ) : ℤ) := congrArg Nat.cast hsub_eq
          push_cast [Nat.cast_sub (by omega : 1 ≤ X ^ k)] at hcast
          linear_combination hcast
    · have hl_odd : Odd l := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hl_even)
      by_cases hX2 : X = 2
      · subst hX2
        exact Or.inr (Or.inl ⟨hl_even, rfl, heq⟩)
      · have hX_gt2 : 2 < X := by omega
        have hdiv_eq : (X - 1) * ((X ^ l - 1) / (X - 1)) = p ^ m * q ^ n := by
          rw [Nat.mul_pow_sub_one_div hX l, heq]
        have hX1_gt1 : 1 < X - 1 := by omega
        by_cases hp_X1 : p ∣ X - 1
        · by_cases hq_X1 : q ∣ X - 1
          · exfalso
            have hXp : X ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hp_X1).symm
            have hXq : X ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (by omega)).mpr hq_X1).symm
            have hp_dvd_l := dvd_exp_of_prime_dvd_both hX_gt2 hl hp hp_odd hq hq_odd hpq
              hp_X1 hq_X1 hdiv_eq
            have hq_dvd_l := dvd_exp_of_prime_dvd_both hX_gt2 hl hq hq_odd hp hp_odd (Ne.symm hpq)
              hq_X1 hp_X1 (by rw [mul_comm (p ^ m)] at hdiv_eq; exact hdiv_eq)
            have hpq_dvd_l : p * q ∣ l := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd
              hp_dvd_l hq_dvd_l
            have hfac_pq := Nat.pow_sub_one_div_mul_eq hX (mul_pos hp.pos hq.pos) (l / (p * q))
            rw [Nat.mul_div_cancel' hpq_dvd_l] at hfac_pq
            have hrep_dvd : (X ^ l - 1) / (X - 1) ∣ p ^ m * q ^ n :=
              ⟨X - 1, by rw [← hdiv_eq, mul_comm]⟩
            have hRp_q_dvd : (X ^ (p * q) - 1) / (X - 1) ∣ p ^ m * q ^ n :=
              dvd_trans ⟨_, hfac_pq⟩ hrep_dvd
            have hfac_split := Nat.pow_sub_one_div_mul_eq hX hp.pos q
            have hRp_dvd : (X ^ p - 1) / (X - 1) ∣ p ^ m * q ^ n :=
              dvd_trans ⟨_, hfac_split⟩ hRp_q_dvd
            have hRp_val_p : padicValNat p ((X ^ p - 1) / (X - 1)) = 1 := by
              have h := Nat.padicValNat_pow_sub_one_div_of_modEq_one hX hp.pos hp hp_odd hXp
              have : Fact p.Prime := ⟨hp⟩
              simpa [Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt] using h
            have hRp_gt_p : p < (X ^ p - 1) / (X - 1) := Nat.lt_pow_sub_one_div hX hp.one_lt
            have hq_dvd_Rp : q ∣ (X ^ p - 1) / (X - 1) := by
              by_contra hq_not
              have hRp_dvd_pm : (X ^ p - 1) / (X - 1) ∣ p ^ m :=
                ((Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr hq_not)).pow_right
                  n).dvd_of_dvd_mul_right hRp_dvd
              obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hp).mp hRp_dvd_pm
              rw [hc] at hRp_val_p
              have : Fact p.Prime := ⟨hp⟩
              rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow] at hRp_val_p
              subst hRp_val_p
              rw [pow_one] at hc
              omega
            have hRp_mod_q := Nat.pow_sub_one_div_modEq_of_modEq_one hX hXq p
            have hq_dvd_p : q ∣ p :=
              Nat.modEq_zero_iff_dvd.mp
                (hRp_mod_q.symm.trans (Nat.modEq_zero_iff_dvd.mpr hq_dvd_Rp))
            exact hpq (((Nat.dvd_prime hp).mp hq_dvd_p).resolve_left hq.ne_one).symm
          · have hXp : X ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hp_X1).symm
            rcases odd_two_prime_power_step hX_gt2 hl hl_odd hn hm hq hq_odd hp hp_odd (Ne.symm hpq)
                hXp hq_X1 (by rw [mul_comm]; exact heq) with
              ⟨rfl, hm_gt, hX1_eq, hrep_eq, hmod_q⟩ |
              ⟨hl_p, hl_odd', hX1_eq, hrep_eq, hmod_q⟩
            · exact Or.inr (Or.inr (Or.inl
                ⟨rfl, hm_gt, hX1_eq, by rw [mul_comm] at hrep_eq; exact hrep_eq, hmod_q⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨hl_p, hl_odd', hX1_eq, hrep_eq, hmod_q⟩))))
        · have hq_X1 : q ∣ X - 1 := by
            obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd hX1_gt1.ne'
            have hr_dvd_rhs : r ∣ p ^ m * q ^ n := dvd_trans hr_dvd ⟨_, hdiv_eq.symm⟩
            rcases hr.dvd_mul.mp hr_dvd_rhs with hrp | hrq
            · exfalso
              have hr_eq : r = p :=
                ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow hrp)).resolve_left hr.ne_one
              exact hp_X1 (hr_eq ▸ hr_dvd)
            · have hr_eq : r = q :=
                ((Nat.dvd_prime hq).mp (hr.dvd_of_dvd_pow hrq)).resolve_left hr.ne_one
              exact hr_eq ▸ hr_dvd
          have hXq : X ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (by omega)).mpr hq_X1).symm
          rcases odd_two_prime_power_step hX_gt2 hl hl_odd hm hn hp hp_odd hq hq_odd hpq
              hXq hp_X1 heq with
            ⟨rfl, hn_gt, hX1_eq, hrep_eq, hmod_p⟩ |
            ⟨hl_p, hl_odd', hX1_eq, hrep_eq, hmod_p⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hn_gt, hX1_eq, hrep_eq, hmod_p⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨hl_p, hl_odd', hX1_eq, hrep_eq, hmod_p⟩))))

end MainLemmas

section Witnesses

/-- Concrete solution to $X^l - 1 = 2^m p^n$ at $(p, X, l, m, n) = (17, 33, 2, 6, 1)$ with
$\zeta = 1$: $33^2 - 1 = 2^6 \cdot 17^1$, $17$ is an odd prime, $33 = 2^{6 - 1} + 1$, and
$17 = 2^{6 - 2} + 1$. -/
theorem pow_sub_one_two_pow_six_prime_witness :
    33 ^ 2 - 1 = 2 ^ 6 * 17 ^ 1 ∧ Nat.Prime 17 ∧ Odd 17 ∧
      (33 : ℤ) = 2 ^ (6 - 1) + 1 ∧ (17 : ℤ) = 2 ^ (6 - 2) + 1 := by
  decide

/-- Concrete odd-prime-exponent solution to $X^l - 1 = 2^m p^n$ at
$(p, X, l, m, n) = (13, 3, 3, 1, 1)$: $3^3 - 1 = 2^1 \cdot 13^1$ with $3$ an odd prime,
$3 - 1 = 2^1$, $(3^3 - 1)/(3 - 1) = 13^1$, and $13 \equiv 1 \pmod{2 \cdot 3}$. -/
theorem pow_sub_one_two_pow_odd_witness :
    3 ^ 3 - 1 = 2 ^ 1 * 13 ^ 1 ∧ Nat.Prime 3 ∧ Odd 3 ∧
      3 - 1 = 2 ^ 1 ∧ (3 ^ 3 - 1) / (3 - 1) = 13 ^ 1 ∧ 13 ≡ 1 [MOD 2 * 3] := by
  decide

/-- Concrete even-exponent solution to $X^l - 1 = p^m q^n$ at $(X, l, p, q, m, n) =
(2, 4, 3, 5, 1, 1)$ with $\zeta = -1$: $2^4 - 1 = 3^1 \cdot 5^1$ for primes $3$ and $5$, with
$2^{4/2} + (-1) = 3^1$ and $2^{4/2} - (-1) = 5^1$. -/
theorem pow_sub_one_two_prime_pow_four_witness :
    2 ^ 4 - 1 = 3 ^ 1 * 5 ^ 1 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧
      (2 : ℤ) ^ (4 / 2) + (-1 : ℤ) = 3 ^ 1 ∧ (2 : ℤ) ^ (4 / 2) - (-1 : ℤ) = 5 ^ 1 := by
  decide

/-- Concrete even-exponent solution to $X^l - 1 = p^m q^n$ at $(X, l, p, q, m, n) =
(2, 6, 3, 7, 2, 1)$ with $\zeta = 1$: $2^6 - 1 = 3^2 \cdot 7^1$ for primes $3$ and $7$, with
$2^{6/2} + 1 = 3^2$ and $2^{6/2} - 1 = 7^1$. -/
theorem pow_sub_one_two_prime_pow_six_witness :
    2 ^ 6 - 1 = 3 ^ 2 * 7 ^ 1 ∧ Nat.Prime 3 ∧ Nat.Prime 7 ∧
      (2 : ℤ) ^ (6 / 2) + (1 : ℤ) = 3 ^ 2 ∧ (2 : ℤ) ^ (6 / 2) - (1 : ℤ) = 7 ^ 1 := by
  decide

end Witnesses

end Papers.arxiv_2308_12094

end
