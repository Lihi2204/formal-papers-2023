module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proof of a conjecture of
   Krawchuk and Rampersad", arXiv:2301.11473v1, https://arxiv.org/abs/2301.11473v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_11473.Defs
public import «Papers».arxiv_2301_11473.ExceptionalSets

import «Papers».arxiv_2301_11473.AutomataInvariant
import «Papers».arxiv_2301_11473.ClosedForms
import Mathlib.Tactic

/-!
# Lower Bound Recurrence Proofs on `cRec`

This module proves Lemma 6 (i)–(iii) and the inequality corollaries of Lemma 6 (iv)–(vii) on the
computable recurrence `cRec`, establishes the simultaneous lower-bound induction
(`lower_bound_sim_cRec`) matching Section 4 of Shallit's paper, and derives the full lower bound
`cRec_ge_four_thirds_sub_four` together with the `setB` equality characterization
`cRec_setB_eq_iff`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.11473».cRec_setA_ge`, `cRec_setB_ge`, `cRec_setD_eq`, `cRec_setJ_eq`
* `Papers.«arxiv-2301.11473».cRec_four_setJ_add_three_ge`, `cRec_two_setJ_add_three_ge`,
  `cRec_two_setJ_sub_five_ge`
* `Papers.«arxiv-2301.11473».lower_bound_sim_cRec`
* `Papers.«arxiv-2301.11473».cRec_ge_four_thirds_sub_four`, `cRec_setB_eq_iff`

## Source correspondence

Corresponds to Section 4 (`kraw4.tex:470-707`, Lemma 6 and the proof of Theorem 5) on `cRec` in
`kraw4.tex` (`arXiv:2301.11473`).

## Source notes

In `kraw4.tex`, several proof-level slips are repaired transparently here while keeping every
theorem statement exact:
* In Case 1b (`kraw4.tex:582`), `i = n / 2 ∉ J` may lie in `B` with even exponent
  (`i = 2 ^ (2a) + 1`), where `cRec i = (4 / 3) * i - 8 / 3 < (4 / 3) * i - 2`; using
  `a₀ i = 4` still gives `cRec n = 2 * cRec i + 4 ≥ (4 / 3) * n - 2`.
* In Case 2c (`kraw4.tex:618-621`), `(n + 3) / 4 ∈ J` corresponds to `4 * J - 3` rather than
  `4 * J + 3`; the required bound is proved directly from `cRec_eq1`, `cRec_setJ`, and
  `cRec_setJ_sub_one`.
* In Case 3a (`kraw4.tex:664`), the unrounded sum yields `(4 / 3) * n + 5` rather than
  `(4 / 3) * n + 6`; reducing `i = (n - 3) / 4` modulo `3` and using integrality of `cRec` closes
  the remaining `1 / 3` gap.
* In Case 3d (`kraw4.tex:682`), `(n + 3) / 2 ∈ J` forces `n = 2 ^ (2k) - 1 ∈ A` (rather than `B`).
-/

public section

namespace Papers.arxiv_2301_11473

/-! ### Arithmetic, parity, and automaton helper lemmas -/

private lemma neg_one_pow_two_mul (k : ℕ) : (-1 : ℚ) ^ (2 * k) = 1 := by
  rw [pow_mul]
  norm_num

private lemma neg_one_pow_two_mul_add_one (k : ℕ) : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul]
  norm_num

private lemma setA_odd {n : ℕ} (hn : n ∈ setA) : n % 2 = 1 := by
  rcases mem_setA_iff.mp hn with ⟨k, hk, rfl⟩
  have hpow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hpos := Nat.two_pow_pos k
  omega

private lemma setB_odd {n : ℕ} (hn : n ∈ setB) : n % 2 = 1 := by
  rcases mem_setB_iff.mp hn with ⟨k, hk, rfl⟩
  have hpow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  omega

private lemma two_mul_not_mem_setA (m : ℕ) : 2 * m ∉ setA := fun h ↦ by
  have := setA_odd h
  omega

private lemma two_mul_not_mem_setB (m : ℕ) : 2 * m ∉ setB := fun h ↦ by
  have := setB_odd h
  omega

private lemma two_mul_mem_setJ_iff {m : ℕ} : 2 * m ∈ setJ ↔ m ∈ setJ := by
  rw [mem_setJ_iff, mem_setJ_iff]
  constructor
  · rintro ⟨a, b, ha, h⟩
    rcases b with _ | b
    · have h2 : 2 ∣ 2 ^ (2 * a + 1) := dvd_pow_self 2 (by omega)
      simp only [pow_zero, mul_one] at h
      omega
    · have h2b : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
      rw [h2b, show (2 ^ (2 * a + 1) + 1) * (2 * 2 ^ b) =
          2 * ((2 ^ (2 * a + 1) + 1) * 2 ^ b) by ring] at h
      exact ⟨a, b, ha, by omega⟩
  · rintro ⟨a, b, ha, rfl⟩
    refine ⟨a, b + 1, ha, ?_⟩
    rw [pow_succ']
    ring

private lemma st0_two_pow : ∀ {k : ℕ}, 2 ≤ k → st0 (2 ^ k) = 4
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := st0_two_pow (k := k + 2) (by omega)
    rw [pow_succ', st0_two_mul, ih]
    decide

private lemma a₀_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) : a₀ (2 ^ k + 1) = 4 := by
  rw [a₀_eq_out0]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · decide
  · have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow, st0_two_mul_add_one, st0_two_pow (by omega)]
    decide

private lemma a₁_ge_two_of_ne_zero {m : ℕ} (hm : 2 ≤ m) (h0 : a₁ m ≠ 0) : 2 ≤ a₁ m := by
  have hnn : 0 ≤ a₁ m := a₁_nonneg hm
  have hout : ∀ s : Fin 10, 0 ≤ out1 s → out1 s = 0 ∨ 2 ≤ out1 s := by decide
  rw [a₁_eq_out1] at hnn h0 ⊢
  rcases hout (st1 m) hnn with heq | hge
  · exact absurd heq h0
  · exact hge

private lemma three_mul_two_pow_ne_setJ {a b k : ℕ} (ha : 1 ≤ a) :
    (2 ^ (2 * a + 1) + 1) * 2 ^ b ≠ 3 * 2 ^ k := by
  intro heq
  have hodd : (2 ^ (2 * a + 1) + 1) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (2 * a + 1) := dvd_pow_self 2 (by omega)
    omega
  have hge9 : 9 ≤ 2 ^ (2 * a + 1) + 1 := by
    have h3 : 2 ^ 3 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h3
  rcases lt_trichotomy b k with hbk | rfl | hkb
  · have hpow : 2 ^ k = 2 ^ (k - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel hbk.le]
    rw [hpow, ← mul_assoc] at heq
    have hcancel : 2 ^ (2 * a + 1) + 1 = 3 * 2 ^ (k - b) :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) heq
    have h2 : 2 ∣ 2 ^ (k - b) := dvd_pow_self 2 (by omega)
    omega
  · have hcancel : 2 ^ (2 * a + 1) + 1 = 3 :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) heq
    omega
  · have hpow : 2 ^ b = 2 ^ (b - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkb.le]
    rw [hpow, ← mul_assoc] at heq
    have hcancel : (2 ^ (2 * a + 1) + 1) * 2 ^ (b - k) = 3 :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) heq
    have hpow2 : 2 ^ (b - k) = 2 * 2 ^ (b - k - 1) := by
      conv_lhs => rw [show b - k = (b - k - 1) + 1 by omega, pow_succ']
    rw [hpow2, show (2 ^ (2 * a + 1) + 1) * (2 * 2 ^ (b - k - 1)) =
        2 * ((2 ^ (2 * a + 1) + 1) * 2 ^ (b - k - 1)) by ring] at hcancel
    omega

/-! ### Lemma 6 (i)–(iii) and inequality corollaries on `cRec` -/

/-- Lower bound on `cRec` for `n ∈ setA`: `cRec n ≥ (4 / 3) * n - 2`. -/
theorem cRec_setA_ge {n : ℕ} (hn : n ∈ setA) : (4 / 3 : ℚ) * n - 2 ≤ cRec n := by
  rcases mem_setA_iff.mp hn with ⟨k, hk, rfl⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [show cRec (2 ^ 1 - 1) = 2 by decide]
    norm_num
  · have hcf := cRec_two_pow_sub_one hk2
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hcast : ((2 ^ k - 1 : ℕ) : ℚ) = (2 : ℚ) ^ k - 1 := by
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    rw [hcf, hcast]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [neg_one_pow_two_mul]
      linarith
    · rw [neg_one_pow_two_mul_add_one]
      linarith

/-- Lower bound on `cRec` for `n ∈ setB`: `cRec n ≥ (4 / 3) * n - 4`. -/
theorem cRec_setB_ge {n : ℕ} (hn : n ∈ setB) : (4 / 3 : ℚ) * n - 4 ≤ cRec n := by
  rcases mem_setB_iff.mp hn with ⟨k, hk, rfl⟩
  rw [cRec_two_pow_add_one hk]
  push_cast
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [neg_one_pow_two_mul]
    linarith
  · rw [neg_one_pow_two_mul_add_one]
    linarith

/-- Exact recurrence on `setD`: `cRec n = 2 * cRec ((n + 3) / 4) + cRec ((n + 1) / 2)`. -/
theorem cRec_setD_eq {n : ℕ} (hn : n ∈ setD) :
    cRec n = 2 * cRec ((n + 3) / 4) + cRec ((n + 1) / 2) := by
  rcases mem_setD_iff.mp hn with ⟨k, rfl⟩
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have heq := cRec_eq1 (3 * 2 ^ k - 1)
  have ha : a₁ (3 * 2 ^ k - 1) = 0 := (a₁_eq_zero_iff (3 * 2 ^ k - 1)).mpr ⟨k, rfl⟩
  have hn4 : 4 * (3 * 2 ^ k - 1) + 1 = 12 * 2 ^ k - 3 := by omega
  have hd4 : (12 * 2 ^ k - 3 + 3) / 4 = 3 * 2 ^ k - 1 + 1 := by omega
  have hd2 : (12 * 2 ^ k - 3 + 1) / 2 = 2 * (3 * 2 ^ k - 1) + 1 := by omega
  rw [hn4, ha, add_zero] at heq
  rw [hd4, hd2]
  exact_mod_cast heq

/-- Exact closed form on `setJ`: `cRec n = (4 / 3) * n - 4` for all `n ∈ setJ`. -/
theorem cRec_setJ_eq {n : ℕ} (hn : n ∈ setJ) : (cRec n : ℚ) = (4 / 3 : ℚ) * n - 4 := by
  rcases mem_setJ_iff.mp hn with ⟨i, j, hi, rfl⟩
  rw [cRec_setJ hi]
  push_cast
  rw [pow_add, pow_succ]
  ring

/-- Inequality corollary on `4 * setJ + 3` for `(i, j) ≠ (1, 0)`:
`cRec n ≥ (4 * n + 16) / 3`. -/
theorem cRec_four_setJ_add_three_ge {i j : ℕ} (hi : 1 ≤ i) (hij : (i, j) ≠ (1, 0)) :
    (4 * (((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3 : ℕ) : ℚ) + 16) / 3 ≤
      cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3) := by
  rw [cRec_four_setJ_add_three hi]
  push_cast
  have h2i : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * i) := by
    have h4 : 4 ≤ 2 ^ (2 * i) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * i)
    exact_mod_cast h4
  have hpow : (2 : ℚ) ^ (2 * i + j) = (2 : ℚ) ^ (2 * i) * (2 : ℚ) ^ j := pow_add _ _ _
  have hsplit : ((2 : ℚ) ^ (2 * i + 1) + 1) * (2 : ℚ) ^ (j + 2) + 3 =
      8 * (2 : ℚ) ^ (2 * i) * (2 : ℚ) ^ j + 4 * (2 : ℚ) ^ j + 3 := by
    rw [pow_succ, pow_add]
    ring
  rw [hpow, hsplit]
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [neg_one_pow_two_mul]
    rcases eq_or_ne m 0 with rfl | hm
    · have hi2 : 2 ≤ i := by
        by_contra hlt
        apply hij
        ext <;> omega
      have h16 : (16 : ℚ) ≤ (2 : ℚ) ^ (2 * i) := by
        have h : 16 ≤ 2 ^ (2 * i) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ 2 * i)
        exact_mod_cast h
      simp only [mul_zero, pow_zero]
      linarith
    · have hj4 : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * m) := by
        have h : 4 ≤ 2 ^ (2 * m) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * m)
        exact_mod_cast h
      nlinarith
  · rw [neg_one_pow_two_mul_add_one]
    have hj2 : (2 : ℚ) ≤ (2 : ℚ) ^ (2 * m + 1) := by
      have h : 2 ≤ 2 ^ (2 * m + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ 2 * m + 1)
      exact_mod_cast h
    nlinarith

/-- Inequality corollary on `2 * setJ + 3` for `1 ≤ j` and `n ≠ 39`:
`cRec n ≥ (4 * n + 16) / 3`. -/
theorem cRec_two_setJ_add_three_ge {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h39 : (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 3 ≠ 39) :
    (4 * (((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 3 : ℕ) : ℚ) + 16) / 3 ≤
      cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have him : (i, m) ≠ (1, 0) := by
    rintro h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    exact h39 (by decide)
  simpa only [add_assoc] using cRec_four_setJ_add_three_ge (i := i) (j := m) hi him

/-- Inequality corollary on `2 * setJ - 5` for `2 ≤ j`:
`cRec n ≥ (4 * n + 16) / 3`. -/
theorem cRec_two_setJ_sub_five_ge {i j : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) :
    (4 * (((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) - 5 : ℕ) : ℚ) + 16) / 3 ≤
      cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) - 5) := by
  have hge5 : 5 ≤ (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) := by
    have h1 : 8 ≤ 2 ^ (2 * i + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ 2 * i + 1)
    have h2 : 8 ≤ 2 ^ (j + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ j + 1)
    nlinarith
  have hcast : (((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) - 5 : ℕ) : ℚ) =
      ((2 : ℚ) ^ (2 * i + 1) + 1) * (2 : ℚ) ^ (j + 1) - 5 := by
    rw [Nat.cast_sub hge5]
    push_cast
    rfl
  rw [cRec_two_setJ_sub_five hi hj, hcast]
  have h2i : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * i) := by
    have h4 : 4 ≤ 2 ^ (2 * i) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * i)
    exact_mod_cast h4
  have hpow : (2 : ℚ) ^ (2 * i + j) = (2 : ℚ) ^ (2 * i) * (2 : ℚ) ^ j := pow_add _ _ _
  have hsplit : ((2 : ℚ) ^ (2 * i + 1) + 1) * (2 : ℚ) ^ (j + 1) - 5 =
      4 * (2 : ℚ) ^ (2 * i) * (2 : ℚ) ^ j + 2 * (2 : ℚ) ^ j - 5 := by
    rw [pow_succ, pow_succ]
    ring
  rw [hpow, hsplit]
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [neg_one_pow_two_mul]
    have hj4 : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * m) := by
      have h : 4 ≤ 2 ^ (2 * m) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * m)
      exact_mod_cast h
    nlinarith
  · rw [neg_one_pow_two_mul_add_one]
    have hj8 : (8 : ℚ) ≤ (2 : ℚ) ^ (2 * m + 1) := by
      have h : 8 ≤ 2 ^ (2 * m + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ 2 * m + 1)
      exact_mod_cast h
    nlinarith

private lemma cRec_four_setJ_sub_three_ge {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (4 * (((2 ^ (2 * a + 1) + 1) * 2 ^ (b + 2) - 3 : ℕ) : ℚ) + 16) / 3 ≤
      cRec ((2 ^ (2 * a + 1) + 1) * 2 ^ (b + 2) - 3) := by
  let m : ℕ := (2 ^ (2 * a + 1) + 1) * 2 ^ b - 1
  have hpos_b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hpow_a : 8 ≤ 2 ^ (2 * a + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ 2 * a + 1)
  have hm1 : 1 ≤ (2 ^ (2 * a + 1) + 1) * 2 ^ b := by nlinarith
  have hm2 : 2 ≤ m := by
    have : 2 ≤ 2 ^ b := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb
    have hm3 : 3 ≤ (2 ^ (2 * a + 1) + 1) * 2 ^ b := by nlinarith
    dsimp [m]
    omega
  have hm_ne0 : a₁ m ≠ 0 := by
    rw [ne_eq, a₁_eq_zero_iff]
    rintro ⟨k, hk⟩
    exact three_mul_two_pow_ne_setJ ha (by omega : (2 ^ (2 * a + 1) + 1) * 2 ^ b = 3 * 2 ^ k)
  have ha1 : (2 : ℚ) ≤ (a₁ m : ℚ) := by
    exact_mod_cast a₁_ge_two_of_ne_zero hm2 hm_ne0
  have h2b2 : 2 ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; ring
  have h2b1 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
  have hn4 : 4 * m + 1 = (2 ^ (2 * a + 1) + 1) * 2 ^ (b + 2) - 3 := by
    dsimp [m]
    rw [h2b2, show (2 ^ (2 * a + 1) + 1) * (4 * 2 ^ b) =
        4 * ((2 ^ (2 * a + 1) + 1) * 2 ^ b) by ring]
    omega
  have hm_add : m + 1 = (2 ^ (2 * a + 1) + 1) * 2 ^ b := by
    dsimp [m]
    omega
  have h2m_add : 2 * m + 1 = (2 ^ (2 * a + 1) + 1) * 2 ^ (b + 1) - 1 := by
    dsimp [m]
    rw [h2b1, show (2 ^ (2 * a + 1) + 1) * (2 * 2 ^ b) =
        2 * ((2 ^ (2 * a + 1) + 1) * 2 ^ b) by ring]
    omega
  have hrec : (cRec ((2 ^ (2 * a + 1) + 1) * 2 ^ (b + 2) - 3) : ℚ) =
      2 * (cRec ((2 ^ (2 * a + 1) + 1) * 2 ^ b) : ℚ) +
        (cRec ((2 ^ (2 * a + 1) + 1) * 2 ^ (b + 1) - 1) : ℚ) + (a₁ m : ℚ) := by
    have heq := cRec_eq1 m
    rw [hn4, hm_add, h2m_add] at heq
    exact_mod_cast heq
  have hge3 : 3 ≤ (2 ^ (2 * a + 1) + 1) * 2 ^ (b + 2) := by
    have : 4 ≤ 2 ^ (b + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ b + 2)
    nlinarith
  have hcast : (((2 ^ (2 * a + 1) + 1) * 2 ^ (b + 2) - 3 : ℕ) : ℚ) =
      ((2 : ℚ) ^ (2 * a + 1) + 1) * (2 : ℚ) ^ (b + 2) - 3 := by
    rw [Nat.cast_sub hge3]
    push_cast
    rfl
  rw [hrec, cRec_setJ (i := a) (j := b) ha, cRec_setJ_sub_one (i := a) (j := b + 1) ha, hcast]
  have h2a : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * a) := by
    have h4 : 4 ≤ 2 ^ (2 * a) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * a)
    exact_mod_cast h4
  have hpow1 : (2 : ℚ) ^ (2 * a + b) = (2 : ℚ) ^ (2 * a) * (2 : ℚ) ^ b := pow_add _ _ _
  have hpow2 : (2 : ℚ) ^ (2 * a + (b + 1)) = 2 * ((2 : ℚ) ^ (2 * a) * (2 : ℚ) ^ b) := by
    rw [show 2 * a + (b + 1) = (2 * a + b) + 1 by omega, pow_succ, hpow1]
    ring
  have hsplit : ((2 : ℚ) ^ (2 * a + 1) + 1) * (2 : ℚ) ^ (b + 2) - 3 =
      8 * (2 : ℚ) ^ (2 * a) * (2 : ℚ) ^ b + 4 * (2 : ℚ) ^ b - 3 := by
    rw [pow_succ, pow_add]
    ring
  rw [hpow1, hpow2, hsplit, pow_succ (2 : ℚ) b, pow_succ (-1 : ℚ) b]
  rcases Nat.even_or_odd' b with ⟨r, rfl | rfl⟩
  · rw [neg_one_pow_two_mul]
    have hb4 : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * r) := by
      have h : 4 ≤ 2 ^ (2 * r) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * r)
      exact_mod_cast h
    nlinarith
  · rw [neg_one_pow_two_mul_add_one]
    have hb2 : (2 : ℚ) ≤ (2 : ℚ) ^ (2 * r + 1) := by
      have h : 2 ≤ 2 ^ (2 * r + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ 2 * r + 1)
      exact_mod_cast h
    nlinarith

/-! ### Simultaneous lower bound induction on `cRec` -/

private abbrev SimProp (n : ℕ) : Prop :=
  ((4 / 3 : ℚ) * n - 4 ≤ cRec n) ∧
    (n % 2 = 0 → n ∉ setJ → (4 / 3 : ℚ) * n - 2 ≤ cRec n) ∧
    (n % 2 = 1 → 47 ≤ n → n ∉ setA → n ∉ setB → (4 * (n : ℚ) + 16) / 3 ≤ cRec n)

private def baseCheck (n : ℕ) : Bool :=
  decide (4 * n ≤ 3 * cRec n + 12) &&
    (!(decide (n % 2 = 0) && !isInJB n) || decide (4 * n ≤ 3 * cRec n + 6)) &&
    (!(decide (n % 2 = 1) && decide (47 ≤ n) && !isInAB n && !isInBB n) ||
      decide (4 * n + 16 ≤ 3 * cRec n))

private lemma baseCheck_chunk1 : (List.range 64).all baseCheck = true := by
  decide

private lemma baseCheck_chunk2 : (List.range 64).all (fun k ↦ baseCheck (k + 64)) = true := by
  decide

private lemma baseCheck_chunk3 : (List.range 63).all (fun k ↦ baseCheck (k + 128)) = true := by
  decide

private lemma baseCheck_lt_191 {n : ℕ} (hn : n < 191) : baseCheck n = true := by
  rcases lt_or_ge n 64 with h1 | h1
  · exact List.all_eq_true.mp baseCheck_chunk1 n (List.mem_range.mpr h1)
  · rcases lt_or_ge n 128 with h2 | h2
    · have hmem : n - 64 ∈ List.range 64 := List.mem_range.mpr (by omega)
      simpa [show n - 64 + 64 = n by omega] using
        List.all_eq_true.mp baseCheck_chunk2 (n - 64) hmem
    · have hmem : n - 128 ∈ List.range 63 := List.mem_range.mpr (by omega)
      simpa [show n - 128 + 128 = n by omega] using
        List.all_eq_true.mp baseCheck_chunk3 (n - 128) hmem

private lemma sim_base {n : ℕ} (hn : n < 191) : SimProp n := by
  have hb := baseCheck_lt_191 hn
  simp only [baseCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.not_eq_false', isInAB_eq_true_iff, isInBB_eq_true_iff, isInJB_eq_true_iff] at hb
  rcases hb with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨?_, fun hev hnJ ↦ ?_, fun hodd h47 hnA hnB ↦ ?_⟩
  · have hq : (4 : ℚ) * n ≤ 3 * (cRec n : ℚ) + 12 := by exact_mod_cast h1
    linarith
  · have hle : 4 * n ≤ 3 * cRec n + 6 := by
      rcases h2 with hnot | hle
      · exfalso
        rcases hnot with hne | hnJ'
        · exact hne hev
        · exact hnJ hnJ'
      · exact hle
    have hq : (4 : ℚ) * n ≤ 3 * (cRec n : ℚ) + 6 := by exact_mod_cast hle
    linarith
  · have hle : 4 * n + 16 ≤ 3 * cRec n := by
      rcases h3 with ((hnot | hnA') | hnB') | hle
      · exfalso
        rcases hnot with hne | hlt
        · exact hne hodd
        · exact hlt h47
      · exact absurd hnA' hnA
      · exact absurd hnB' hnB
      · exact hle
    have hq : (4 : ℚ) * n + 16 ≤ 3 * (cRec n : ℚ) := by exact_mod_cast hle
    linarith

private lemma sim_case1 {n : ℕ} (hn : 191 ≤ n) (heven : n % 2 = 0)
    (ih : ∀ m < n, SimProp m) : SimProp n := by
  by_cases hnJ : n ∈ setJ
  · refine ⟨?_, fun _ hnot ↦ absurd hnJ hnot, fun hodd _ _ _ ↦ by omega⟩
    rw [cRec_setJ_eq hnJ]
  · have hsecond : (4 / 3 : ℚ) * n - 2 ≤ cRec n := by
      let i := n / 2
      have hni : n = 2 * i := by omega
      have hi_lt : i < n := by omega
      have hi96 : 96 ≤ i := by omega
      have hiJ : i ∉ setJ := fun h ↦ hnJ (by rw [hni]; exact two_mul_mem_setJ_iff.mpr h)
      have hrec : (cRec n : ℚ) = 2 * (cRec i : ℚ) + (a₀ i : ℚ) := by
        have h := cRec_eq0 i
        rw [← hni] at h
        exact_mod_cast h
      by_cases hiB : i ∈ setB
      · rcases mem_setB_iff.mp hiB with ⟨k, hk, hik⟩
        have hkeven : k % 2 = 0 := by
          by_contra hko
          have hkodd : 2 * (k / 2) + 1 = k := by omega
          have ha : 1 ≤ k / 2 := by omega
          have : i ∈ setJ := mem_setJ_iff.mpr ⟨k / 2, 0, ha, by rw [hik, hkodd]; simp⟩
          exact hiJ this
        have hcB : (cRec i : ℚ) = (4 / 3 : ℚ) * i - 8 / 3 := by
          rw [hik, cRec_two_pow_add_one hk]
          rcases Nat.even_or_odd' k with ⟨m, hkm | hkm⟩
          · rw [hkm, neg_one_pow_two_mul]
            push_cast
            ring
          · omega
        have ha0 : a₀ i = 4 := by
          rw [hik]
          exact a₀_two_pow_add_one hk
        rw [hrec, hcB, ha0, hni]
        push_cast
        linarith
      · have hc_half : (4 / 3 : ℚ) * i - 2 ≤ cRec i := by
          rcases Nat.mod_two_eq_zero_or_one i with hie | hio
          · exact (ih i hi_lt).2.1 hie hiJ
          · by_cases hiA : i ∈ setA
            · exact cRec_setA_ge hiA
            · have h3 := (ih i hi_lt).2.2 hio (by omega) hiA hiB
              linarith
        have ha0 : (2 : ℚ) ≤ (a₀ i : ℚ) := by
          exact_mod_cast a₀_ge_two (by omega : 3 ≤ i)
        rw [hrec, hni]
        push_cast
        linarith
    exact ⟨by linarith, fun _ _ ↦ hsecond, fun hodd _ _ _ ↦ by omega⟩

private lemma sim_case2 {n : ℕ} (hn : 191 ≤ n) (hmod : n % 4 = 1)
    (ih : ∀ m < n, SimProp m) : SimProp n := by
  by_cases hnA : n ∈ setA
  · refine ⟨?_, fun hev _ ↦ by omega, fun _ _ hnot _ ↦ absurd hnA hnot⟩
    have := cRec_setA_ge hnA
    linarith
  by_cases hnB : n ∈ setB
  · refine ⟨cRec_setB_ge hnB, fun hev _ ↦ by omega, fun _ _ _ hnot ↦ absurd hnB hnot⟩
  have hthird : (4 * (n : ℚ) + 16) / 3 ≤ cRec n := by
    let i := n / 4
    have hni : n = 4 * i + 1 := by omega
    have hi48 : 48 ≤ i := by omega
    by_cases hnD : n ∈ setD
    · rcases mem_setD_iff.mp hnD with ⟨k, rfl⟩
      rw [cRec_twelve_mul_two_pow_sub_three k]
      have hpow : 17 ≤ 2 ^ k := by omega
      have hq : (17 : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast hpow
      have hsub : ((12 * 2 ^ k - 3 : ℕ) : ℚ) = 12 * (2 : ℚ) ^ k - 3 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [hsub]
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [neg_one_pow_two_mul]
        linarith
      · rw [neg_one_pow_two_mul_add_one]
        linarith
    by_cases hi1J : i + 1 ∈ setJ
    · rcases mem_setJ_iff.mp hi1J with ⟨a, b, ha, hia⟩
      rcases eq_or_ne b 0 with rfl | hb0
      · exfalso
        apply hnB
        refine mem_setB_iff.mpr ⟨2 * a + 3, by omega, ?_⟩
        simp only [pow_zero, mul_one] at hia
        rw [pow_add]
        omega
      · have h2b : 2 ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; ring
        have hn_eq : n = (2 ^ (2 * a + 1) + 1) * 2 ^ (b + 2) - 3 := by
          rw [h2b, show (2 ^ (2 * a + 1) + 1) * (4 * 2 ^ b) =
              4 * ((2 ^ (2 * a + 1) + 1) * 2 ^ b) by ring, ← hia]
          omega
        rw [hn_eq]
        exact cRec_four_setJ_sub_three_ge ha (by omega : 1 ≤ b)
    by_cases hi1A : i + 1 ∈ setA
    · rcases mem_setA_iff.mp hi1A with ⟨k, hk, hia⟩
      have hn_eq : n = 2 ^ (k + 2) - 7 := by
        rw [pow_add]
        omega
      have hk8 : 8 ≤ k + 2 := by
        by_contra hlt
        have hle7 : k + 2 ≤ 7 := by omega
        have hpow : 2 ^ (k + 2) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hle7
        have : 2 ^ 7 = 128 := by decide
        omega
      rw [hn_eq, cRec_two_pow_sub_seven (by omega : 5 ≤ k + 2)]
      have h256 : (256 : ℚ) ≤ (2 : ℚ) ^ (k + 2) := by
        have hpow : 256 ≤ 2 ^ (k + 2) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk8
        exact_mod_cast hpow
      have hcast : ((2 ^ (k + 2) - 7 : ℕ) : ℚ) = (2 : ℚ) ^ (k + 2) - 7 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [hcast]
      rcases Nat.even_or_odd' (k + 2) with ⟨m, hm | hm⟩ <;> rw [hm] at h256 ⊢
      · rw [neg_one_pow_two_mul] at *; linarith
      · rw [neg_one_pow_two_mul_add_one] at *; linarith
    by_cases hi1B : i + 1 ∈ setB
    · exfalso
      rcases mem_setB_iff.mp hi1B with ⟨k, hk, hia⟩
      apply hnB
      refine mem_setB_iff.mpr ⟨k + 2, by omega, ?_⟩
      rw [pow_add]
      omega
    by_cases h2i1A : 2 * i + 1 ∈ setA
    · rcases mem_setA_iff.mp h2i1A with ⟨k, hk, hia⟩
      have hn_eq : n = 2 ^ (k + 1) - 3 := by
        rw [pow_succ']
        omega
      have hk8 : 8 ≤ k + 1 := by
        by_contra hlt
        have hle7 : k + 1 ≤ 7 := by omega
        have hpow : 2 ^ (k + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hle7
        have : 2 ^ 7 = 128 := by decide
        omega
      rw [hn_eq, cRec_two_pow_sub_three (by omega : 5 ≤ k + 1)]
      have h256 : (256 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
        have hpow : 256 ≤ 2 ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk8
        exact_mod_cast hpow
      have hcast : ((2 ^ (k + 1) - 3 : ℕ) : ℚ) = (2 : ℚ) ^ (k + 1) - 3 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [hcast]
      rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩ <;> rw [hm] at h256 ⊢
      · rw [neg_one_pow_two_mul] at *; linarith
      · rw [neg_one_pow_two_mul_add_one] at *; linarith
    by_cases h2i1B : 2 * i + 1 ∈ setB
    · exfalso
      rcases mem_setB_iff.mp h2i1B with ⟨k, hk, hia⟩
      apply hnB
      refine mem_setB_iff.mpr ⟨k + 1, by omega, ?_⟩
      rw [pow_succ']
      omega
    · have hc1 : (4 / 3 : ℚ) * ((i + 1 : ℕ) : ℚ) - 2 ≤ cRec (i + 1) := by
        rcases Nat.mod_two_eq_zero_or_one (i + 1) with hev | hodd
        · exact (ih (i + 1) (by omega)).2.1 hev hi1J
        · have h3 := (ih (i + 1) (by omega)).2.2 hodd (by omega) hi1A hi1B
          linarith
      have hc2 : (4 * ((2 * i + 1 : ℕ) : ℚ) + 16) / 3 ≤ cRec (2 * i + 1) :=
        (ih (2 * i + 1) (by omega)).2.2 (by omega) (by omega) h2i1A h2i1B
      have ha1_ne0 : a₁ i ≠ 0 := by
        rw [ne_eq, a₁_eq_zero_iff]
        rintro ⟨k, hk⟩
        apply hnD
        refine mem_setD_iff.mpr ⟨k, ?_⟩
        have := Nat.two_pow_pos k
        omega
      have ha1 : (2 : ℚ) ≤ (a₁ i : ℚ) := by
        exact_mod_cast a₁_ge_two_of_ne_zero (by omega : 2 ≤ i) ha1_ne0
      have hrec : (cRec n : ℚ) =
          2 * (cRec (i + 1) : ℚ) + (cRec (2 * i + 1) : ℚ) + (a₁ i : ℚ) := by
        have h := cRec_eq1 i
        rw [← hni] at h
        exact_mod_cast h
      rw [hrec, hni]
      push_cast at hc1 hc2 ⊢
      linarith
  exact ⟨by linarith, fun hev _ ↦ by omega, fun _ _ _ _ ↦ hthird⟩

private lemma sim_case3 {n : ℕ} (hn : 191 ≤ n) (hmod : n % 4 = 3)
    (ih : ∀ m < n, SimProp m) : SimProp n := by
  by_cases hnA : n ∈ setA
  · refine ⟨?_, fun hev _ ↦ by omega, fun _ _ hnot _ ↦ absurd hnA hnot⟩
    have := cRec_setA_ge hnA
    linarith
  by_cases hnB : n ∈ setB
  · refine ⟨cRec_setB_ge hnB, fun hev _ ↦ by omega, fun _ _ _ hnot ↦ absurd hnB hnot⟩
  have hthird : (4 * (n : ℚ) + 16) / 3 ≤ cRec n := by
    let i := n / 4
    have hni : n = 4 * i + 3 := by omega
    have hi47 : 47 ≤ i := by omega
    by_cases h2iJ : 2 * i ∈ setJ
    · rcases mem_setJ_iff.mp h2iJ with ⟨a, b, ha, h2i⟩
      rcases eq_or_ne b 0 with rfl | hb0
      · have h2 : 2 ∣ 2 ^ (2 * a + 1) := dvd_pow_self 2 (by omega)
        simp only [pow_zero, mul_one] at h2i
        omega
      · have h2b : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
        have hn_eq : n = (2 ^ (2 * a + 1) + 1) * 2 ^ (b + 1) + 3 := by
          rw [h2b, show (2 ^ (2 * a + 1) + 1) * (2 * 2 ^ b) =
              2 * ((2 ^ (2 * a + 1) + 1) * 2 ^ b) by ring, ← h2i]
          omega
        have hne39 : (2 ^ (2 * a + 1) + 1) * 2 ^ (b + 1) + 3 ≠ 39 := by omega
        rw [hn_eq]
        exact cRec_two_setJ_add_three_ge ha (by omega : 1 ≤ b) hne39
    by_cases h2iAB : 2 * i ∈ setA ∨ 2 * i ∈ setB
    · exfalso
      rcases h2iAB with hA | hB
      · exact two_mul_not_mem_setA i hA
      · exact two_mul_not_mem_setB i hB
    by_cases h2i3J : 2 * i + 3 ∈ setJ
    · exfalso
      rcases mem_setJ_iff.mp h2i3J with ⟨a, b, ha, h2i3⟩
      rcases eq_or_ne b 0 with rfl | hb0
      · apply hnA
        refine mem_setA_iff.mpr ⟨2 * a + 2, by omega, ?_⟩
        simp only [pow_zero, mul_one] at h2i3
        rw [pow_succ']
        omega
      · have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
        rw [h2b, show (2 ^ (2 * a + 1) + 1) * (2 * 2 ^ (b - 1)) =
            2 * ((2 ^ (2 * a + 1) + 1) * 2 ^ (b - 1)) by ring] at h2i3
        omega
    by_cases h2i3A : 2 * i + 3 ∈ setA
    · rcases mem_setA_iff.mp h2i3A with ⟨k, hk, h2i3⟩
      have hn_eq : n = 2 ^ (k + 1) - 5 := by
        rw [pow_succ']
        omega
      have hk8 : 8 ≤ k + 1 := by
        by_contra hlt
        have hle7 : k + 1 ≤ 7 := by omega
        have hpow : 2 ^ (k + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hle7
        have : 2 ^ 7 = 128 := by decide
        omega
      rw [hn_eq, cRec_two_pow_sub_five (by omega : 5 ≤ k + 1)]
      have h256 : (256 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
        have hpow : 256 ≤ 2 ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk8
        exact_mod_cast hpow
      have hcast : ((2 ^ (k + 1) - 5 : ℕ) : ℚ) = (2 : ℚ) ^ (k + 1) - 5 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [hcast]
      rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩ <;> rw [hm] at h256 ⊢
      · rw [neg_one_pow_two_mul] at *; linarith
      · rw [neg_one_pow_two_mul_add_one] at *; linarith
    by_cases h2i3B : 2 * i + 3 ∈ setB
    · exfalso
      rcases mem_setB_iff.mp h2i3B with ⟨k, hk, h2i3⟩
      apply hnA
      refine mem_setA_iff.mpr ⟨k + 1, by omega, ?_⟩
      rw [pow_succ']
      omega
    by_cases h2i4J : 2 * i + 4 ∈ setJ
    · rcases mem_setJ_iff.mp h2i4J with ⟨a, b, ha, h2i4⟩
      rcases eq_or_ne b 0 with rfl | hb0
      · have h2 : 2 ∣ 2 ^ (2 * a + 1) := dvd_pow_self 2 (by omega)
        simp only [pow_zero, mul_one] at h2i4
        omega
      · rcases eq_or_ne b 1 with rfl | hb1
        · exfalso
          apply hnA
          refine mem_setA_iff.mpr ⟨2 * a + 3, by omega, ?_⟩
          simp only [pow_one] at h2i4
          rw [pow_add]
          omega
        · have h2b : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
          have hn_eq : n = (2 ^ (2 * a + 1) + 1) * 2 ^ (b + 1) - 5 := by
            rw [h2b, show (2 ^ (2 * a + 1) + 1) * (2 * 2 ^ b) =
                2 * ((2 ^ (2 * a + 1) + 1) * 2 ^ b) by ring, ← h2i4]
            omega
          rw [hn_eq]
          exact cRec_two_setJ_sub_five_ge ha (by omega : 2 ≤ b)
    by_cases h2i4AB : 2 * i + 4 ∈ setA ∨ 2 * i + 4 ∈ setB
    · exfalso
      rcases h2i4AB with hA | hB
      · exact two_mul_not_mem_setA (i + 2) (by simpa [mul_add] using hA)
      · exact two_mul_not_mem_setB (i + 2) (by simpa [mul_add] using hB)
    · have h1q := (ih (2 * i) (by omega)).2.1 (by omega) h2iJ
      have h2q := (ih (2 * i + 3) (by omega)).2.2 (by omega) (by omega) h2i3A h2i3B
      have h3q := (ih (2 * i + 4) (by omega)).2.1 (by omega) h2i4J
      have h1z : 4 * (2 * i) ≤ 3 * cRec (2 * i) + 6 := by
        have h : (4 : ℚ) * ((2 * i : ℕ) : ℚ) ≤ 3 * (cRec (2 * i) : ℚ) + 6 := by linarith
        exact_mod_cast h
      have h2z : 4 * (2 * i + 3) + 16 ≤ 3 * cRec (2 * i + 3) := by
        have h : (4 : ℚ) * ((2 * i + 3 : ℕ) : ℚ) + 16 ≤ 3 * (cRec (2 * i + 3) : ℚ) := by linarith
        exact_mod_cast h
      have h3z : 4 * (2 * i + 4) ≤ 3 * cRec (2 * i + 4) + 6 := by
        have h : (4 : ℚ) * ((2 * i + 4 : ℕ) : ℚ) ≤ 3 * (cRec (2 * i + 4) : ℚ) + 6 := by linarith
        exact_mod_cast h
      have hrec : (cRec n : ℚ) =
          (1 / 2) * (cRec (2 * i) : ℚ) + (cRec (2 * i + 3) : ℚ) +
            (1 / 2) * (cRec (2 * i + 4) : ℚ) + a₃ i := by
        rw [hni]
        exact cRec_eq3 i
      have ha3 : (-1 : ℚ) ≤ a₃ i := a₃_ge_neg_one (by omega : 1 ≤ i)
      let m := i / 3
      have hmod3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hmod3 with hm0 | hm1 | hm2
      · have hi_eq : i = 3 * m := by omega
        have hb1 : (8 : ℚ) * (m : ℚ) - 2 ≤ (cRec (2 * i) : ℚ) := by
          exact_mod_cast (by omega : (8 : ℤ) * m - 2 ≤ cRec (2 * i))
        have hb2 : (8 : ℚ) * (m : ℚ) + 10 ≤ (cRec (2 * i + 3) : ℚ) := by
          exact_mod_cast (by omega : 8 * m + 10 ≤ cRec (2 * i + 3))
        have hb3 : (8 : ℚ) * (m : ℚ) + 4 ≤ (cRec (2 * i + 4) : ℚ) := by
          exact_mod_cast (by omega : 8 * m + 4 ≤ cRec (2 * i + 4))
        rw [hi_eq] at hb1 hb2 hb3 ha3
        rw [hni, hi_eq] at hrec ⊢
        push_cast
        linarith
      · have hi_eq : i = 3 * m + 1 := by omega
        have hb1 : (8 : ℚ) * (m : ℚ) + 1 ≤ (cRec (2 * i) : ℚ) := by
          exact_mod_cast (by omega : 8 * m + 1 ≤ cRec (2 * i))
        have hb2 : (8 : ℚ) * (m : ℚ) + 12 ≤ (cRec (2 * i + 3) : ℚ) := by
          exact_mod_cast (by omega : 8 * m + 12 ≤ cRec (2 * i + 3))
        have hb3 : (8 : ℚ) * (m : ℚ) + 6 ≤ (cRec (2 * i + 4) : ℚ) := by
          exact_mod_cast (by omega : 8 * m + 6 ≤ cRec (2 * i + 4))
        have hlt_q : ((16 * m + 14 : ℕ) : ℚ) < (cRec n : ℚ) := by
          push_cast
          linarith
        have hlt_nat : 16 * m + 14 < cRec n := by exact_mod_cast hlt_q
        have hle_q : ((16 * m + 15 : ℕ) : ℚ) ≤ (cRec n : ℚ) := by
          exact_mod_cast (by omega : 16 * m + 15 ≤ cRec n)
        rw [hni, hi_eq] at hle_q ⊢
        push_cast at hle_q ⊢
        linarith
      · have hi_eq : i = 3 * m + 2 := by omega
        have hb1 : (8 : ℚ) * (m : ℚ) + 4 ≤ (cRec (2 * i) : ℚ) := by
          exact_mod_cast (by omega : 8 * m + 4 ≤ cRec (2 * i))
        have hb2 : (8 : ℚ) * (m : ℚ) + 15 ≤ (cRec (2 * i + 3) : ℚ) := by
          exact_mod_cast (by omega : 8 * m + 15 ≤ cRec (2 * i + 3))
        have hb3 : (8 : ℚ) * (m : ℚ) + 9 ≤ (cRec (2 * i + 4) : ℚ) := by
          exact_mod_cast (by omega : 8 * m + 9 ≤ cRec (2 * i + 4))
        rw [hi_eq] at hb1 hb2 hb3 ha3
        rw [hni, hi_eq] at hrec ⊢
        push_cast
        linarith
  exact ⟨by linarith, fun hev _ ↦ by omega, fun _ _ _ _ ↦ hthird⟩

/-- Simultaneous lower-bound induction on `cRec` covering all `n : ℕ`. -/
theorem lower_bound_sim_cRec (n : ℕ) :
    ((4 / 3 : ℚ) * n - 4 ≤ cRec n) ∧
      (n % 2 = 0 → n ∉ setJ → (4 / 3 : ℚ) * n - 2 ≤ cRec n) ∧
      (n % 2 = 1 → 47 ≤ n → n ∉ setA → n ∉ setB → (4 * (n : ℚ) + 16) / 3 ≤ cRec n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 191 with hn | hn
    · exact sim_base hn
    · rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · exact sim_case1 hn hev ih
      · have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases hmod4 with h1 | h3
        · exact sim_case2 hn h1 ih
        · exact sim_case3 hn h3 ih

/-- Global lower bound `cRec n ≥ (4 / 3) * n - 4` for all `n : ℕ`. -/
theorem cRec_ge_four_thirds_sub_four (n : ℕ) : (4 / 3 : ℚ) * n - 4 ≤ cRec n :=
  (lower_bound_sim_cRec n).1

/-- Equality characterization on `setB`: `cRec n = (4 / 3) * n - 4` if and only if `n ∈ setJ`. -/
theorem cRec_setB_eq_iff {n : ℕ} (hn : n ∈ setB) :
    (cRec n : ℚ) = (4 / 3 : ℚ) * n - 4 ↔ n ∈ setJ := by
  constructor
  · intro heq
    rcases mem_setB_iff.mp hn with ⟨k, hk, rfl⟩
    rw [cRec_two_pow_add_one hk] at heq
    push_cast at heq
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [neg_one_pow_two_mul] at heq
      linarith
    · exact mem_setJ_iff.mpr ⟨m, 0, by omega, by simp⟩
  · exact cRec_setJ_eq

end Papers.arxiv_2301_11473
