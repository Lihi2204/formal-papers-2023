module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hùng Việt Chu, "A Threshold for the Best Two-term Underapproximation by Egyptian Fractions",
arXiv:2306.12564 (v2), https://arxiv.org/abs/2306.12564v2. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2306_12564.TwoTermUpsilonThree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Counterexamples for $\Upsilon(p, q) \ge 4$ and Main Threshold Theorem (`arXiv:2306.12564v2`)

This module formalizes Section 3 and Appendix 6.2 of Hùng Việt Chu,
*"A Threshold for the Best Two-term Underapproximation by Egyptian Fractions"*
(`arXiv:2306.12564v2`), proving that for every integer $k \ge 4$ there exists $v \ge 1$
satisfying the threshold inequality `\eqref{s5}` (`fthm`), constructing explicit rational
numbers $(k + 1) / ((k + 1) k v - k)$ with $\Upsilon(p, q) = k$ for which the greedy algorithm
fails to give the best two-term underapproximation, and assembling all three parts of
Theorem `\ref{mk0}`.
Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- Threshold floor inequality and modular residue cases:
  `Papers.arxiv_2306_12564.fthmIneq`, `Papers.arxiv_2306_12564.fthmIneq_iff`,
  `Papers.arxiv_2306_12564.fthm_mod_zero`,
  `Papers.arxiv_2306_12564.cls1`, `Papers.arxiv_2306_12564.fthm_mod_one`,
  `Papers.arxiv_2306_12564.cls2`, `Papers.arxiv_2306_12564.fthm_mod_two`,
  `Papers.arxiv_2306_12564.cll5`, `Papers.arxiv_2306_12564.fthm3`,
  `Papers.arxiv_2306_12564.fthm_mod_three`, `Papers.arxiv_2306_12564.fthm`.
- Counterexample construction for $\Upsilon(p, q) = k \ge 4$ and complete two-term threshold:
  `Papers.arxiv_2306_12564.exists_upsilon_eq_not_isBest_two`,
  `Papers.arxiv_2306_12564.mk0`.

## Source correspondence

- `Egyptian_v3.tex` (`arXiv:2306.12564v2`):
  - Section 3, Inequality `\eqref{s5}` and Theorem `\ref{fthm}`:
    `Papers.arxiv_2306_12564.fthmIneq`, `Papers.arxiv_2306_12564.fthmIneq_iff`,
    `Papers.arxiv_2306_12564.fthm`.
  - Section 3.1 ($k \equiv 0 \pmod 4$): `Papers.arxiv_2306_12564.fthm_mod_zero`.
  - Section 3.2, Claim `\ref{cls1}` and $k \equiv 1 \pmod 4$:
    `Papers.arxiv_2306_12564.cls1`, `Papers.arxiv_2306_12564.fthm_mod_one`.
  - Section 3.3, Table 1, Claim `\ref{cls2}`, and $k \equiv 2 \pmod 4$:
    `Papers.arxiv_2306_12564.cls2`, `Papers.arxiv_2306_12564.fthm_mod_two`.
  - Section 3.4 / Appendix 6.2, Table 2, Claim `\ref{cll5}`, and Theorem `\ref{fthm3}`:
    `Papers.arxiv_2306_12564.cll5`, `Papers.arxiv_2306_12564.fthm3`,
    `Papers.arxiv_2306_12564.fthm_mod_three`.
  - Section 1 & Section 3, Theorem `\ref{mk0}`:
    `Papers.arxiv_2306_12564.exists_upsilon_eq_not_isBest_two`,
    `Papers.arxiv_2306_12564.mk0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12564

/-! ### 1. Threshold Floor Inequality and Integer Reduction -/

/-- The Diophantine floor inequality for parameters `(k, v)` comparing
`⌊k(kv + 1)((k + 1)v - 1) / (2k + 1)⌋ + 1` against
`(k(kv + 1)((k + 1)v - 1) + k + 1 / v) / (2k + 1 + 1 / (kv²))`. -/
def fthmIneq (k v : ℕ) : Prop :=
  ((Nat.floor (((k * (k * v + 1) * ((k + 1) * v - 1) : ℕ) : ℝ) / (2 * k + 1)) + 1 : ℕ) : ℝ) <
    (((k * (k * v + 1) * ((k + 1) * v - 1) + k : ℕ) : ℝ) + 1 / (v : ℝ)) /
      ((2 * k + 1 : ℝ) + 1 / ((k * v ^ 2 : ℕ) : ℝ))

/-- Definitional characterization of `Papers.arxiv_2306_12564.fthmIneq`. -/
@[simp, grind =]
theorem fthmIneq_iff (k v : ℕ) :
    fthmIneq k v ↔
      ((Nat.floor (((k * (k * v + 1) * ((k + 1) * v - 1) : ℕ) : ℝ) / (2 * k + 1)) + 1 : ℕ) : ℝ) <
        (((k * (k * v + 1) * ((k + 1) * v - 1) + k : ℕ) : ℝ) + 1 / (v : ℝ)) /
          ((2 * k + 1 : ℝ) + 1 / ((k * v ^ 2 : ℕ) : ℝ)) :=
  Iff.rfl

private lemma nat_floor_div_nat' (A B : ℕ) (hB : 0 < B) :
    Nat.floor ((A : ℝ) / (B : ℝ)) = A / B := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hB_pos]
    exact_mod_cast Nat.div_mul_le_self A B
  · rw [div_lt_iff₀ hB_pos]
    have hlt : A < (A / B + 1) * B := by
      have hdm := Nat.div_add_mod A B
      have hml := Nat.mod_lt A hB
      nlinarith
    exact_mod_cast hlt

private lemma fthmIneq_of_int_lt {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v)
    (hlt : ((((k * (k * v + 1) * ((k + 1) * v - 1)) / (2 * k + 1) + 1) *
        ((2 * k + 1) * k * v ^ 2 + 1) : ℕ) : ℤ) <
      ((k * v * ((k * (k * v + 1) * ((k + 1) * v - 1) + k) * v + 1) : ℕ) : ℤ)) :
    fthmIneq k v := by
  rw [fthmIneq_iff]
  set X := k * (k * v + 1) * ((k + 1) * v - 1)
  have hB_pos : 0 < 2 * k + 1 := by omega
  have hfl : Nat.floor ((X : ℝ) / (2 * (k : ℝ) + 1)) = X / (2 * k + 1) := by
    rw [show (2 * (k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl]
    exact nat_floor_div_nat' X (2 * k + 1) hB_pos
  rw [hfl]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  have hrhs_eq : (((X + k : ℕ) : ℝ) + 1 / (v : ℝ)) /
      ((2 * (k : ℝ) + 1) + 1 / ((k * v ^ 2 : ℕ) : ℝ)) =
      ((k * v * ((X + k) * v + 1) : ℕ) : ℝ) /
        (((2 * k + 1) * k * v ^ 2 + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    field_simp
  rw [hrhs_eq, lt_div_iff₀ (by positivity)]
  have hlt_nat : (X / (2 * k + 1) + 1) * ((2 * k + 1) * k * v ^ 2 + 1) <
      k * v * ((X + k) * v + 1) := by omega
  have hlt_r : (((X / (2 * k + 1) + 1) * ((2 * k + 1) * k * v ^ 2 + 1) : ℕ) : ℝ) <
      ((k * v * ((X + k) * v + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_nat
  simpa only [Nat.cast_mul] using hlt_r

/-! ### 2. Residue Case $k \equiv 0 \pmod 4$ -/

/-- For every positive integer `j`, the pair `(k, v) = (4 * j, 1)` satisfies
`fthmIneq (4 * j) 1`. -/
theorem fthm_mod_zero {j : ℕ} (hj : 1 ≤ j) : fthmIneq (4 * j) 1 := by
  refine fthmIneq_of_int_lt (by omega) le_rfl ?_
  have hX_eq : 4 * j * (4 * j * 1 + 1) * ((4 * j + 1) * 1 - 1) =
      (8 * j + 1) * (8 * j ^ 2 + j - 1) + (7 * j + 1) := by
    rw [show (4 * j + 1) * 1 - 1 = 4 * j by omega]
    zify [show 1 ≤ 8 * j ^ 2 + j by nlinarith]
    ring
  have hdiv : (4 * j * (4 * j * 1 + 1) * ((4 * j + 1) * 1 - 1)) / (2 * (4 * j) + 1) =
      8 * j ^ 2 + j - 1 := by
    rw [show 2 * (4 * j) + 1 = 8 * j + 1 by ring, hX_eq,
      Nat.mul_add_div (by omega : 0 < 8 * j + 1),
      Nat.div_eq_of_lt (by omega : 7 * j + 1 < 8 * j + 1), add_zero]
  rw [hdiv, show 8 * j ^ 2 + j - 1 + 1 = 8 * j ^ 2 + j by omega]
  have hid : (((4 * j * 1 *
        ((4 * j * (4 * j * 1 + 1) * ((4 * j + 1) * 1 - 1) + 4 * j) * 1 + 1) : ℕ) : ℤ) -
      (((8 * j ^ 2 + j) * ((2 * (4 * j) + 1) * (4 * j) * 1 ^ 2 + 1) : ℕ) : ℤ)) =
      4 * (j : ℤ) ^ 2 + 3 * j := by
    have h1 : (4 * j + 1) * 1 - 1 = 4 * j := by omega
    rw [h1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hj_z : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hpos : (0 : ℤ) < 4 * (j : ℤ) ^ 2 + 3 * j := by nlinarith
  linarith

/-! ### 3. Residue Case $k \equiv 1 \pmod 4$ -/

private lemma exists_tri_interval {j : ℕ} (hj : 1 ≤ j) :
    ∃ s : ℕ, 1 ≤ s ∧ s * (s + 1) ≤ 2 * j ∧ 2 * j ≤ s ^ 2 + 3 * s := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact ⟨1, le_rfl, by norm_num, by norm_num⟩
    · obtain ⟨s, hs1, hlo, hhi⟩ := ih hj_pos
      by_cases hfit : 2 * (j + 1) ≤ s ^ 2 + 3 * s
      · exact ⟨s, hs1, by omega, hfit⟩
      · have heven : Even (s ^ 2 + 3 * s) := by
          rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨2 * m ^ 2 + 3 * m, by ring⟩
          · exact ⟨2 * m ^ 2 + 5 * m + 2, by ring⟩
        obtain ⟨t, ht⟩ := heven
        have heq : 2 * j = s ^ 2 + 3 * s := by omega
        exact ⟨s + 1, by omega, by nlinarith, by nlinarith⟩

private lemma two_dvd_pred_mul_pred (s : ℕ) : 2 ∣ (s - 2) * (s - 1) := by
  rcases s with _ | _ | s
  · simp
  · simp
  · rw [show s + 2 - 2 = s by omega, show s + 2 - 1 = s + 1 by omega]
    rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma two_dvd_five_sq_add_27 (s : ℕ) : 2 ∣ 5 * s ^ 2 + 27 * s := by
  rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨10 * m ^ 2 + 27 * m, by ring⟩
  · exact ⟨10 * m ^ 2 + 37 * m + 16, by ring⟩

private lemma cls1_div_decomp {j s : ℕ} (hj : 1 ≤ j) (hs : 1 ≤ s) (hlo : s * (s + 1) ≤ 2 * j) :
    let X := (4 * j + 1) * ((4 * j + 1) * (2 * s + 5) + 1) * ((4 * j + 2) * (2 * s + 5) - 1)
    let Q := 32 * j ^ 2 * s ^ 2 + 160 * j ^ 2 * s + 200 * j ^ 2 +
      20 * j * s ^ 2 + 100 * j * s + 125 * j + (5 * s ^ 2 + 27 * s) / 2 + 17
    let rem := 5 * j + 2 + 3 * s + ((s - 2) * (s - 1)) / 2
    X = (8 * j + 3) * Q + rem ∧ 0 < rem ∧ rem < 8 * j + 3 := by
  intro X Q rem
  have h2Q : 2 * Q = 64 * j ^ 2 * s ^ 2 + 320 * j ^ 2 * s + 400 * j ^ 2 +
      40 * j * s ^ 2 + 200 * j * s + 250 * j + (5 * s ^ 2 + 27 * s) + 34 := by
    obtain ⟨u, hu⟩ := two_dvd_five_sq_add_27 s
    dsimp [Q]
    rw [hu, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    ring
  have h2rem : 2 * rem = 10 * j + 4 + 6 * s + (s - 2) * (s - 1) := by
    obtain ⟨u, hu⟩ := two_dvd_pred_mul_pred s
    dsimp [rem]
    rw [hu, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    ring
  have hsub_z : (((s - 2) * (s - 1) : ℕ) : ℤ) = ((s : ℤ) - 2) * ((s : ℤ) - 1) := by
    rcases s with _ | _ | s
    · omega
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring
  have h2X_z : 2 * (X : ℤ) = 2 * ((8 * (j : ℤ) + 3) * Q + rem) := by
    have hQ_z : 2 * (Q : ℤ) = 64 * (j : ℤ) ^ 2 * s ^ 2 + 320 * (j : ℤ) ^ 2 * s +
        400 * (j : ℤ) ^ 2 + 40 * (j : ℤ) * s ^ 2 + 200 * (j : ℤ) * s + 250 * (j : ℤ) +
        (5 * (s : ℤ) ^ 2 + 27 * s) + 34 := by exact_mod_cast h2Q
    have hrem_z : 2 * (rem : ℤ) =
        10 * (j : ℤ) + 4 + 6 * s + ((s : ℤ) - 2) * ((s : ℤ) - 1) := by
      have : 2 * (rem : ℤ) =
          10 * (j : ℤ) + 4 + 6 * s + (((s - 2) * (s - 1) : ℕ) : ℤ) := by
        exact_mod_cast h2rem
      rw [hsub_z] at this; exact this
    rw [show 2 * ((8 * (j : ℤ) + 3) * Q + rem) =
        (8 * (j : ℤ) + 3) * (2 * (Q : ℤ)) + 2 * (rem : ℤ) by ring, hQ_z, hrem_z]
    dsimp [X]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ (4 * j + 2) * (2 * s + 5))]
    push_cast
    ring
  have hX_z : (X : ℤ) = (((8 * j + 3) * Q + rem : ℕ) : ℤ) := by push_cast; linarith
  refine ⟨by exact_mod_cast hX_z, by dsimp [rem]; omega, ?_⟩
  have h2rem_z : 2 * (rem : ℤ) = 10 * (j : ℤ) + (s : ℤ) ^ 2 + 3 * s + 6 := by
    have : 2 * (rem : ℤ) = 10 * (j : ℤ) + 4 + 6 * s + (((s - 2) * (s - 1) : ℕ) : ℤ) := by
      exact_mod_cast h2rem
    rw [hsub_z] at this; linarith
  have hlo_z : (s : ℤ) * (s + 1) ≤ 2 * (j : ℤ) := by exact_mod_cast hlo
  have hs_z : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hj_z : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hlt_z : 2 * (rem : ℤ) < 2 * (8 * (j : ℤ) + 3) := by nlinarith
  omega

/-- For integers `j ≥ 1` and `s ≥ 1` with `s * (s + 1) ≤ 2 * j`, the quotient
`x = (4j + 1)((4j + 1)(2s + 5) + 1)((4j + 2)(2s + 5) - 1) / (8j + 3)` has fractional part
`x - ⌊x⌋ = (5j + 2 + 3s + (s - 2)(s - 1) / 2) / (8j + 3)`. -/
theorem cls1 {j s : ℕ} (hj : 1 ≤ j) (hs : 1 ≤ s) (hlo : s * (s + 1) ≤ 2 * j) :
    let x : ℝ := (((4 * j + 1) * ((4 * j + 1) * (2 * s + 5) + 1) *
      ((4 * j + 2) * (2 * s + 5) - 1) : ℕ) : ℝ) / (8 * j + 3 : ℝ)
    x - (Nat.floor x : ℝ) =
      ((5 * j + 2 + 3 * s + ((s - 2) * (s - 1)) / 2 : ℕ) : ℝ) / (8 * j + 3 : ℝ) := by
  intro x
  obtain ⟨hdecomp, _, hrem_lt⟩ := cls1_div_decomp hj hs hlo
  set X := (4 * j + 1) * ((4 * j + 1) * (2 * s + 5) + 1) * ((4 * j + 2) * (2 * s + 5) - 1)
  set Q := 32 * j ^ 2 * s ^ 2 + 160 * j ^ 2 * s + 200 * j ^ 2 +
    20 * j * s ^ 2 + 100 * j * s + 125 * j + (5 * s ^ 2 + 27 * s) / 2 + 17
  have hx_eq : x = (X : ℝ) / ((8 * j + 3 : ℕ) : ℝ) := by
    dsimp [x, X]; push_cast; rfl
  have hfl : Nat.floor x = Q := by
    rw [hx_eq, nat_floor_div_nat' X (8 * j + 3) (by omega), hdecomp,
      Nat.mul_add_div (by omega : 0 < 8 * j + 3), Nat.div_eq_of_lt hrem_lt, add_zero]
  rw [hfl, hx_eq, hdecomp]
  have hden_ne : ((8 * j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hden_ne ⊢
  field_simp
  ring

/-- For every integer `j ≥ 1`, there exists `v ≥ 1` such that `fthmIneq (4 * j + 1) v` holds. -/
theorem fthm_mod_one {j : ℕ} (hj : 1 ≤ j) : ∃ v : ℕ, 1 ≤ v ∧ fthmIneq (4 * j + 1) v := by
  obtain ⟨s, hs1, hlo, hhi⟩ := exists_tri_interval hj
  refine ⟨2 * s + 5, by omega, fthmIneq_of_int_lt (by omega) (by omega) ?_⟩
  obtain ⟨hdecomp, _, hrem_lt⟩ := cls1_div_decomp hj hs1 hlo
  set X := (4 * j + 1) * ((4 * j + 1) * (2 * s + 5) + 1) * ((4 * j + 2) * (2 * s + 5) - 1)
  set Q := 32 * j ^ 2 * s ^ 2 + 160 * j ^ 2 * s + 200 * j ^ 2 +
    20 * j * s ^ 2 + 100 * j * s + 125 * j + (5 * s ^ 2 + 27 * s) / 2 + 17
  have hdiv : X / (2 * (4 * j + 1) + 1) = Q := by
    rw [show 2 * (4 * j + 1) + 1 = 8 * j + 3 by ring, hdecomp,
      Nat.mul_add_div (by omega : 0 < 8 * j + 3), Nat.div_eq_of_lt hrem_lt, add_zero]
  change ((((X / (2 * (4 * j + 1) + 1) + 1) *
      ((2 * (4 * j + 1) + 1) * (4 * j + 1) * (2 * s + 5) ^ 2 + 1) : ℕ) : ℤ) <
    (((4 * j + 1) * (2 * s + 5) * ((X + (4 * j + 1)) * (2 * s + 5) + 1) : ℕ) : ℤ))
  rw [hdiv]
  have h2Q_nat : 2 * Q = 64 * j ^ 2 * s ^ 2 + 320 * j ^ 2 * s + 400 * j ^ 2 +
      40 * j * s ^ 2 + 200 * j * s + 250 * j + (5 * s ^ 2 + 27 * s) + 34 := by
    obtain ⟨u, hu⟩ := two_dvd_five_sq_add_27 s
    dsimp [Q]
    rw [hu, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    ring
  have h2Q : 2 * (Q : ℤ) = 64 * (j : ℤ) ^ 2 * s ^ 2 + 320 * (j : ℤ) ^ 2 * s +
      400 * (j : ℤ) ^ 2 + 40 * (j : ℤ) * s ^ 2 + 200 * (j : ℤ) * s + 250 * (j : ℤ) +
      (5 * (s : ℤ) ^ 2 + 27 * s) + 34 := by exact_mod_cast h2Q_nat
  have hid : 2 * ((((4 * j + 1) * (2 * s + 5) * ((X + (4 * j + 1)) * (2 * s + 5) + 1) : ℕ) : ℤ) -
      (((Q + 1) * ((2 * (4 * j + 1) + 1) * (4 * j + 1) * (2 * s + 5) ^ 2 + 1) : ℕ) : ℤ)) =
      -4 * ((8 * (s : ℤ) ^ 2 + 40 * s + 50) * (j : ℤ) ^ 2 -
        (4 * (s : ℤ) ^ 4 + 32 * s ^ 3 + 85 * s ^ 2 + 79 * s + 10) * (j : ℤ) -
        ((s : ℤ) ^ 4 + 8 * s ^ 3 + 22 * s ^ 2 + 23 * s + 6)) := by
    dsimp [X]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ (4 * j + 2) * (2 * s + 5))]
    push_cast
    rw [show 2 * ((((4 * (j : ℤ) + 1) * (2 * s + 5) *
          (((4 * j + 1) * ((4 * j + 1) * (2 * s + 5) + 1) *
            ((4 * j + 2) * (2 * s + 5) - 1) + (4 * j + 1)) * (2 * s + 5) + 1)) -
        ((Q + 1) * ((2 * (4 * j + 1) + 1) * (4 * j + 1) * (2 * s + 5) ^ 2 + 1)))) =
      2 * ((4 * (j : ℤ) + 1) * (2 * s + 5) *
          (((4 * j + 1) * ((4 * j + 1) * (2 * s + 5) + 1) *
            ((4 * j + 2) * (2 * s + 5) - 1) + (4 * j + 1)) * (2 * s + 5) + 1)) -
        (2 * (Q : ℤ) + 2) * ((2 * (4 * j + 1) + 1) * (4 * j + 1) * (2 * s + 5) ^ 2 + 1) by ring,
      h2Q]
    ring
  have hj_z : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hs_z : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  have hhi_z : 2 * (j : ℤ) ≤ (s : ℤ) ^ 2 + 3 * s := by exact_mod_cast hhi
  have hlin : (8 * (s : ℤ) ^ 2 + 40 * s + 50) * (j : ℤ) -
      (4 * (s : ℤ) ^ 4 + 32 * s ^ 3 + 85 * s ^ 2 + 79 * s + 10) ≤ -4 * s - 10 := by
    nlinarith
  have hquad : (8 * (s : ℤ) ^ 2 + 40 * s + 50) * (j : ℤ) ^ 2 -
      (4 * (s : ℤ) ^ 4 + 32 * s ^ 3 + 85 * s ^ 2 + 79 * s + 10) * (j : ℤ) -
      ((s : ℤ) ^ 4 + 8 * s ^ 3 + 22 * s ^ 2 + 23 * s + 6) < 0 := by
    have h1 : ((8 * (s : ℤ) ^ 2 + 40 * s + 50) * (j : ℤ) -
        (4 * (s : ℤ) ^ 4 + 32 * s ^ 3 + 85 * s ^ 2 + 79 * s + 10)) * (j : ℤ) ≤ 0 := by
      nlinarith
    have h2 : (0 : ℤ) < (s : ℤ) ^ 4 + 8 * s ^ 3 + 22 * s ^ 2 + 23 * s + 6 := by positivity
    linarith
  linarith

/-! ### 4. Residue Case $k \equiv 2 \pmod 4$ -/

private def table1V (j : ℕ) : ℕ :=
  match j with
  | 1 => 8 | 2 => 11 | 3 => 12 | 4 => 12 | 5 => 12 | 6 => 15
  | _ => 16

private lemma table1_check :
    ∀ j ∈ Finset.Icc 1 11,
      let k := 4 * j + 2
      let v := table1V j
      let X := k * (k * v + 1) * ((k + 1) * v - 1)
      (X / (2 * k + 1) + 1) * ((2 * k + 1) * k * v ^ 2 + 1) <
        k * v * ((X + k) * v + 1) := by
  decide

private lemma exists_mod2_interval {j : ℕ} (hj : 12 ≤ j) :
    ∃ s : ℕ, 12 + s * (s + 7) ≤ j ∧ j ≤ s ^ 2 + 9 * s + 19 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 12 := ⟨j - 12, by omega⟩
  clear hj
  induction d with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ d ih =>
    obtain ⟨s, hlo, hhi⟩ := ih
    by_cases hfit : d + 1 + 12 ≤ s ^ 2 + 9 * s + 19
    · exact ⟨s, by omega, hfit⟩
    · exact ⟨s + 1, by nlinarith, by nlinarith⟩

private lemma cls2_div_decomp {j s : ℕ} (hlo : 12 + s * (s + 7) ≤ j) :
    let X := (4 * j + 2) * ((4 * j + 2) * (4 * s + 20) + 1) * ((4 * j + 3) * (4 * s + 20) - 1)
    let Q := 959 + 3600 * j + 3200 * j ^ 2 + 382 * s + 1440 * j * s +
      1280 * j ^ 2 * s + 38 * s ^ 2 + 144 * j * s ^ 2 + 128 * j ^ 2 * s ^ 2
    let rem := 2 * s ^ 2 + 18 * s + 4 * j + 43
    X = (8 * j + 5) * Q + rem ∧ 0 < rem ∧ rem < 8 * j + 5 := by
  intro X Q rem
  refine ⟨?_, by dsimp [rem]; omega, by dsimp [rem]; nlinarith⟩
  have h_z : (X : ℤ) = (((8 * j + 5) * Q + rem : ℕ) : ℤ) := by
    dsimp [X, Q, rem]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ (4 * j + 3) * (4 * s + 20))]
    push_cast
    ring
  exact_mod_cast h_z

/-- For integers `j` and `s` with `12 + s * (s + 7) ≤ j`, the quotient
`x = (4j + 2)((4j + 2)(4s + 20) + 1)((4j + 3)(4s + 20) - 1) / (8j + 5)` has fractional part
`x - ⌊x⌋ = (2s² + 18s + 4j + 43) / (8j + 5)`. -/
theorem cls2 {j s : ℕ} (hlo : 12 + s * (s + 7) ≤ j) :
    let x : ℝ := (((4 * j + 2) * ((4 * j + 2) * (4 * s + 20) + 1) *
      ((4 * j + 3) * (4 * s + 20) - 1) : ℕ) : ℝ) / (8 * j + 5 : ℝ)
    x - (Nat.floor x : ℝ) =
      ((2 * s ^ 2 + 18 * s + 4 * j + 43 : ℕ) : ℝ) / (8 * j + 5 : ℝ) := by
  intro x
  obtain ⟨hdecomp, _, hrem_lt⟩ := cls2_div_decomp hlo
  set X := (4 * j + 2) * ((4 * j + 2) * (4 * s + 20) + 1) * ((4 * j + 3) * (4 * s + 20) - 1)
  set Q := 959 + 3600 * j + 3200 * j ^ 2 + 382 * s + 1440 * j * s +
    1280 * j ^ 2 * s + 38 * s ^ 2 + 144 * j * s ^ 2 + 128 * j ^ 2 * s ^ 2
  have hx_eq : x = (X : ℝ) / ((8 * j + 5 : ℕ) : ℝ) := by dsimp [x, X]; push_cast; rfl
  have hfl : Nat.floor x = Q := by
    rw [hx_eq, nat_floor_div_nat' X (8 * j + 5) (by omega), hdecomp,
      Nat.mul_add_div (by omega : 0 < 8 * j + 5), Nat.div_eq_of_lt hrem_lt, add_zero]
  rw [hfl, hx_eq, hdecomp]
  have hden_ne : ((8 * j + 5 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hden_ne ⊢
  field_simp
  ring

/-- For every integer `j ≥ 1`, there exists `v ≥ 1` such that `fthmIneq (4 * j + 2) v` holds. -/
theorem fthm_mod_two {j : ℕ} (hj : 1 ≤ j) : ∃ v : ℕ, 1 ≤ v ∧ fthmIneq (4 * j + 2) v := by
  by_cases hj11 : j ≤ 11
  · refine ⟨table1V j, ?_, fthmIneq_of_int_lt (by omega) ?_ ?_⟩
    · interval_cases j <;> decide
    · interval_cases j <;> decide
    · exact_mod_cast table1_check j (Finset.mem_Icc.mpr ⟨hj, hj11⟩)
  · obtain ⟨s, hlo, hhi⟩ := exists_mod2_interval (by omega : 12 ≤ j)
    refine ⟨4 * s + 20, by omega, fthmIneq_of_int_lt (by omega) (by omega) ?_⟩
    obtain ⟨hdecomp, _, hrem_lt⟩ := cls2_div_decomp hlo
    set X := (4 * j + 2) * ((4 * j + 2) * (4 * s + 20) + 1) * ((4 * j + 3) * (4 * s + 20) - 1)
    set Q := 959 + 3600 * j + 3200 * j ^ 2 + 382 * s + 1440 * j * s +
      1280 * j ^ 2 * s + 38 * s ^ 2 + 144 * j * s ^ 2 + 128 * j ^ 2 * s ^ 2
    have hdiv : X / (2 * (4 * j + 2) + 1) = Q := by
      rw [show 2 * (4 * j + 2) + 1 = 8 * j + 5 by ring, hdecomp,
        Nat.mul_add_div (by omega : 0 < 8 * j + 5), Nat.div_eq_of_lt hrem_lt, add_zero]
    change ((((X / (2 * (4 * j + 2) + 1) + 1) *
        ((2 * (4 * j + 2) + 1) * (4 * j + 2) * (4 * s + 20) ^ 2 + 1) : ℕ) : ℤ) <
      (((4 * j + 2) * (4 * s + 20) * ((X + (4 * j + 2)) * (4 * s + 20) + 1) : ℕ) : ℤ))
    rw [hdiv]
    have hid : (((4 * j + 2) * (4 * s + 20) * ((X + (4 * j + 2)) * (4 * s + 20) + 1) : ℕ) : ℤ) -
        (((Q + 1) * ((2 * (4 * j + 2) + 1) * (4 * j + 2) * (4 * s + 20) ^ 2 + 1) : ℕ) : ℤ) =
        -(2 * (s : ℤ) + 10) * ((64 * (s : ℤ) + 320) * (j : ℤ) ^ 2 -
          (64 * (s : ℤ) ^ 3 + 896 * s ^ 2 + 4088 * s + 6048) * (j : ℤ) -
          (32 * (s : ℤ) ^ 3 + 448 * s ^ 2 + 2061 * s + 3108)) := by
      dsimp [X, Q]
      rw [Nat.cast_sub (by nlinarith : 1 ≤ (4 * j + 3) * (4 * s + 20))]
      push_cast
      ring
    have hj_z : (12 : ℤ) ≤ j := by exact_mod_cast (show 12 ≤ j by omega)
    have hs_z : (0 : ℤ) ≤ s := Int.natCast_nonneg s
    have hhi_z : (j : ℤ) ≤ (s : ℤ) ^ 2 + 9 * s + 19 := by exact_mod_cast hhi
    have hlin : (64 * (s : ℤ) + 320) * (j : ℤ) -
        (64 * (s : ℤ) ^ 3 + 896 * s ^ 2 + 4088 * s + 6048) ≤ 8 * s + 32 := by
      nlinarith
    have hquad : (64 * (s : ℤ) + 320) * (j : ℤ) ^ 2 -
        (64 * (s : ℤ) ^ 3 + 896 * s ^ 2 + 4088 * s + 6048) * (j : ℤ) -
        (32 * (s : ℤ) ^ 3 + 448 * s ^ 2 + 2061 * s + 3108) < 0 := by
      have h1 : ((64 * (s : ℤ) + 320) * (j : ℤ) -
          (64 * (s : ℤ) ^ 3 + 896 * s ^ 2 + 4088 * s + 6048)) * (j : ℤ) ≤
          (8 * s + 32) * ((s : ℤ) ^ 2 + 9 * s + 19) := by nlinarith
      nlinarith
    have hpos_diff : (0 : ℤ) < -(2 * (s : ℤ) + 10) * ((64 * (s : ℤ) + 320) * (j : ℤ) ^ 2 -
        (64 * (s : ℤ) ^ 3 + 896 * s ^ 2 + 4088 * s + 6048) * (j : ℤ) -
        (32 * (s : ℤ) ^ 3 + 448 * s ^ 2 + 2061 * s + 3108)) := by nlinarith
    linarith

/-! ### 5. Residue Case $k \equiv 3 \pmod 4$ -/

private def table2V (j : ℕ) : ℕ :=
  match j with
  | 1 => 8 | 2 => 13 | _ => 12

private lemma table2_check :
    ∀ j ∈ Finset.Icc 1 5,
      let k := 4 * j + 3
      let v := table2V j
      let X := k * (k * v + 1) * ((k + 1) * v - 1)
      (X / (2 * k + 1) + 1) * ((2 * k + 1) * k * v ^ 2 + 1) <
        k * v * ((X + k) * v + 1) := by
  decide

private lemma exists_mod3_interval {j : ℕ} (hj : 6 ≤ j) :
    ∃ s : ℕ, 2 ≤ s ∧ s * (s + 1) ≤ j ∧ j ≤ s ^ 2 + 3 * s + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 6 := ⟨j - 6, by omega⟩
  clear hj
  induction d with
  | zero => exact ⟨2, le_rfl, by norm_num, by norm_num⟩
  | succ d ih =>
    obtain ⟨s, hs2, hlo, hhi⟩ := ih
    by_cases hfit : d + 1 + 6 ≤ s ^ 2 + 3 * s + 1
    · exact ⟨s, hs2, by omega, hfit⟩
    · exact ⟨s + 1, by omega, by nlinarith, by nlinarith⟩

private lemma cll5_div_decomp {j s : ℕ} (hs : 2 ≤ s) (hlo : s * (s + 1) ≤ j) :
    let X := (4 * j + 3) * ((4 * j + 3) * (4 * s + 8) + 1) * ((4 * j + 4) * (4 * s + 8) - 1)
    let Q := 331 + 832 * j + 512 * j ^ 2 + 330 * s + 832 * j * s +
      512 * j ^ 2 * s + 82 * s ^ 2 + 208 * j * s ^ 2 + 128 * j ^ 2 * s ^ 2
    let rem := 2 * s ^ 2 + 6 * s + 4 * j + 8
    X = (8 * j + 7) * Q + rem ∧ 0 < rem ∧ rem < 8 * j + 7 := by
  intro X Q rem
  refine ⟨?_, by dsimp [rem]; omega, by dsimp [rem]; nlinarith⟩
  have h_z : (X : ℤ) = (((8 * j + 7) * Q + rem : ℕ) : ℤ) := by
    dsimp [X, Q, rem]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ (4 * j + 4) * (4 * s + 8))]
    push_cast
    ring
  exact_mod_cast h_z

/-- For integers `s ≥ 2` and `j ≥ s * (s + 1)`, the quotient
`x = (4j + 3)((4j + 3)(4s + 8) + 1)((4j + 4)(4s + 8) - 1) / (8j + 7)` has fractional part
`x - ⌊x⌋ = (2s² + 6s + 4j + 8) / (8j + 7)`. -/
theorem cll5 {j s : ℕ} (hs : 2 ≤ s) (hlo : s * (s + 1) ≤ j) :
    let x : ℝ := (((4 * j + 3) * ((4 * j + 3) * (4 * s + 8) + 1) *
      ((4 * j + 4) * (4 * s + 8) - 1) : ℕ) : ℝ) / (8 * j + 7 : ℝ)
    x - (Nat.floor x : ℝ) =
      ((2 * s ^ 2 + 6 * s + 4 * j + 8 : ℕ) : ℝ) / (8 * j + 7 : ℝ) := by
  intro x
  obtain ⟨hdecomp, _, hrem_lt⟩ := cll5_div_decomp hs hlo
  set X := (4 * j + 3) * ((4 * j + 3) * (4 * s + 8) + 1) * ((4 * j + 4) * (4 * s + 8) - 1)
  set Q := 331 + 832 * j + 512 * j ^ 2 + 330 * s + 832 * j * s +
    512 * j ^ 2 * s + 82 * s ^ 2 + 208 * j * s ^ 2 + 128 * j ^ 2 * s ^ 2
  have hx_eq : x = (X : ℝ) / ((8 * j + 7 : ℕ) : ℝ) := by dsimp [x, X]; push_cast; rfl
  have hfl : Nat.floor x = Q := by
    rw [hx_eq, nat_floor_div_nat' X (8 * j + 7) (by omega), hdecomp,
      Nat.mul_add_div (by omega : 0 < 8 * j + 7), Nat.div_eq_of_lt hrem_lt, add_zero]
  rw [hfl, hx_eq, hdecomp]
  have hden_ne : ((8 * j + 7 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hden_ne ⊢
  field_simp
  ring

/-- For integers `j ≥ 6` and `s ≥ 2` satisfying `s * (s + 1) ≤ j ≤ (s + 1) * (s + 2) - 1`,
the pair `(4 * j + 3, 4 * s + 8)` satisfies `fthmIneq (4 * j + 3) (4 * s + 8)`. -/
theorem fthm3 {j s : ℕ} (hj : 6 ≤ j) (hs : 2 ≤ s) (hlo : s * (s + 1) ≤ j)
    (hhi : j ≤ (s + 1) * (s + 2) - 1) :
    fthmIneq (4 * j + 3) (4 * s + 8) := by
  refine fthmIneq_of_int_lt (by omega) (by omega) ?_
  obtain ⟨hdecomp, _, hrem_lt⟩ := cll5_div_decomp hs hlo
  set X := (4 * j + 3) * ((4 * j + 3) * (4 * s + 8) + 1) * ((4 * j + 4) * (4 * s + 8) - 1)
  set Q := 331 + 832 * j + 512 * j ^ 2 + 330 * s + 832 * j * s +
    512 * j ^ 2 * s + 82 * s ^ 2 + 208 * j * s ^ 2 + 128 * j ^ 2 * s ^ 2
  have hdiv : X / (2 * (4 * j + 3) + 1) = Q := by
    rw [show 2 * (4 * j + 3) + 1 = 8 * j + 7 by ring, hdecomp,
      Nat.mul_add_div (by omega : 0 < 8 * j + 7), Nat.div_eq_of_lt hrem_lt, add_zero]
  change ((((X / (2 * (4 * j + 3) + 1) + 1) *
      ((2 * (4 * j + 3) + 1) * (4 * j + 3) * (4 * s + 8) ^ 2 + 1) : ℕ) : ℤ) <
    (((4 * j + 3) * (4 * s + 8) * ((X + (4 * j + 3)) * (4 * s + 8) + 1) : ℕ) : ℤ))
  rw [hdiv]
  have hid : (((4 * j + 3) * (4 * s + 8) * ((X + (4 * j + 3)) * (4 * s + 8) + 1) : ℕ) : ℤ) -
      (((Q + 1) * ((2 * (4 * j + 3) + 1) * (4 * j + 3) * (4 * s + 8) ^ 2 + 1) : ℕ) : ℤ) =
      -(2 * (s : ℤ) + 4) * (64 * ((s : ℤ) + 2) * (j : ℤ) ^ 2 -
        8 * (8 * (s : ℤ) ^ 3 + 40 * s ^ 2 + 51 * s + 7) * (j : ℤ) -
        (48 * (s : ℤ) ^ 3 + 240 * s ^ 2 + 343 * s + 115)) := by
    dsimp [X, Q]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ (4 * j + 4) * (4 * s + 8))]
    push_cast
    ring
  have hj_z : (6 : ℤ) ≤ j := by exact_mod_cast hj
  have hs_z : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have hhi_z : (j : ℤ) ≤ (s : ℤ) ^ 2 + 3 * s + 1 := by
    have hmul_z : (((s + 1) * (s + 2) - 1 : ℕ) : ℤ) = (s : ℤ) ^ 2 + 3 * s + 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ (s + 1) * (s + 2))]
      push_cast; ring
    have : (j : ℤ) ≤ (((s + 1) * (s + 2) - 1 : ℕ) : ℤ) := by exact_mod_cast hhi
    linarith
  have hlin : 64 * ((s : ℤ) + 2) * (j : ℤ) -
      8 * (8 * (s : ℤ) ^ 3 + 40 * s ^ 2 + 51 * s + 7) ≤ 40 * s + 72 := by
    nlinarith
  have hquad : 64 * ((s : ℤ) + 2) * (j : ℤ) ^ 2 -
      8 * (8 * (s : ℤ) ^ 3 + 40 * s ^ 2 + 51 * s + 7) * (j : ℤ) -
      (48 * (s : ℤ) ^ 3 + 240 * s ^ 2 + 343 * s + 115) < 0 := by
    have h1 : (64 * ((s : ℤ) + 2) * (j : ℤ) -
        8 * (8 * (s : ℤ) ^ 3 + 40 * s ^ 2 + 51 * s + 7)) * (j : ℤ) ≤
        (40 * s + 72) * ((s : ℤ) ^ 2 + 3 * s + 1) := by nlinarith
    nlinarith
  have hpos_diff : (0 : ℤ) < -(2 * (s : ℤ) + 4) * (64 * ((s : ℤ) + 2) * (j : ℤ) ^ 2 -
      8 * (8 * (s : ℤ) ^ 3 + 40 * s ^ 2 + 51 * s + 7) * (j : ℤ) -
      (48 * (s : ℤ) ^ 3 + 240 * s ^ 2 + 343 * s + 115)) := by nlinarith
  linarith

/-- For every integer `j ≥ 1`, there exists `v ≥ 1` such that `fthmIneq (4 * j + 3) v` holds. -/
theorem fthm_mod_three {j : ℕ} (hj : 1 ≤ j) : ∃ v : ℕ, 1 ≤ v ∧ fthmIneq (4 * j + 3) v := by
  by_cases hj5 : j ≤ 5
  · refine ⟨table2V j, ?_, fthmIneq_of_int_lt (by omega) ?_ ?_⟩
    · interval_cases j <;> decide
    · interval_cases j <;> decide
    · exact_mod_cast table2_check j (Finset.mem_Icc.mpr ⟨hj, hj5⟩)
  · obtain ⟨s, hs2, hlo, hhi⟩ := exists_mod3_interval (by omega : 6 ≤ j)
    have hhi' : j ≤ (s + 1) * (s + 2) - 1 := by
      have hmul_z : (((s + 1) * (s + 2) - 1 : ℕ) : ℤ) = ((s ^ 2 + 3 * s + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by nlinarith : 1 ≤ (s + 1) * (s + 2))]
        push_cast; ring
      have hmul_eq : (s + 1) * (s + 2) - 1 = s ^ 2 + 3 * s + 1 := by exact_mod_cast hmul_z
      rwa [hmul_eq]
    exact ⟨4 * s + 8, by omega, fthm3 (by omega) hs2 hlo hhi'⟩

/-! ### 6. Counterexample Family for $\Upsilon(p, q) \ge 4$ and Main Threshold Theorem -/

/-- For every integer `k ≥ 4`, there exists a positive integer `v` satisfying `fthmIneq k v`. -/
theorem fthm {k : ℕ} (hk : 4 ≤ k) : ∃ v : ℕ, 1 ≤ v ∧ fthmIneq k v := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  rcases hmod with h0 | h1 | h2 | h3
  · have hj : 1 ≤ k / 4 := by omega
    rw [show k = 4 * (k / 4) by omega]
    exact ⟨1, le_rfl, fthm_mod_zero hj⟩
  · have hj : 1 ≤ k / 4 := by omega
    rw [show k = 4 * (k / 4) + 1 by omega]
    exact fthm_mod_one hj
  · have hj : 1 ≤ k / 4 := by omega
    rw [show k = 4 * (k / 4) + 2 by omega]
    exact fthm_mod_two hj
  · have hj : 1 ≤ k / 4 := by omega
    rw [show k = 4 * (k / 4) + 3 by omega]
    exact fthm_mod_three hj

/-- For every integer `k ≥ 4`, there exist positive integers `p < q` with `upsilon p q = k`
such that the greedy algorithm does not give the best two-term Egyptian underapproximation of
`p / q`. -/
theorem exists_upsilon_eq_not_isBest_two {k : ℕ} (hk : 4 ≤ k) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ upsilon p q = k ∧
      ¬ Real.IsBestEgyptianUnderapprox ((p : ℝ) / q) 2 := by
  obtain ⟨v, hv1, hfineq⟩ := fthm hk
  let p := k + 1
  let q := (k + 1) * k * v - k
  have hle_kv : k ≤ (k + 1) * k * v :=
    calc k = 1 * k * 1 := by ring
      _ ≤ (k + 1) * k * v := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hv1
  have hq_add : q + k = (k + 1) * (k * v) := by
    dsimp [q]; rw [Nat.sub_add_cancel hle_kv, mul_assoc]
  have hpq : p < q := by
    have hkv4 : 4 ≤ k * v := by nlinarith
    have hmul4 : (k + 1) * 4 ≤ q + k := by rw [hq_add]; exact Nat.mul_le_mul_left _ hkv4
    dsimp [p]; omega
  have hu : upsilon p q = k :=
    upsilon_eq_of_dvd (by omega) (by omega) ⟨k * v, hq_add⟩
  refine ⟨p, q, by omega, hpq, hu, ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have ha₀ : Real.egyptianGreedy ((p : ℝ) / q) 0 = k * v := by
    rw [egyptianGreedy_zero_of_upsilon (by omega) hpq.le, hu, hq_add]
    exact Nat.mul_div_cancel_left _ (by omega)
  have hkv_ge5 : 5 ≤ (k + 1) * v := by nlinarith
  have hsub_pos : 0 < (k + 1) * v - 1 := by omega
  have hq_z : (q : ℤ) = ((k : ℤ) + 1) * k * v - k := by
    dsimp [q]; zify [hle_kv]
  have hq_r : (q : ℝ) = ((k : ℝ) + 1) * k * v - k := by exact_mod_cast hq_z
  have hsub_r : (((k + 1) * v - 1 : ℕ) : ℝ) = ((k : ℝ) + 1) * v - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ (k + 1) * v)]; push_cast; rfl
  have hp_r : (p : ℝ) = (k : ℝ) + 1 := by dsimp [p]; push_cast; rfl
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : ((k : ℝ) + 1) * v - 1 ≠ 0 := by
    rw [← hsub_r]; exact Nat.cast_ne_zero.mpr hsub_pos.ne'
  have hrem1 : Real.egyptianGreedyRem ((p : ℝ) / q) 1 =
      1 / ((k * v * ((k + 1) * v - 1) : ℕ) : ℝ) := by
    rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero, ha₀]
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    push_cast
    rw [hp_r, hq_r, hsub_r]
    field_simp
    ring
  have ha₁ : Real.egyptianGreedy ((p : ℝ) / q) 1 = k * v * ((k + 1) * v - 1) + 1 := by
    rw [Real.egyptianGreedy_def, hrem1]
    exact Real.egyptianGreedyStep_one_div_nat
      (Nat.mul_pos (Nat.mul_pos (by omega) hv1) hsub_pos)
  let x₁ := k * v + 1
  have hx₁_r : (x₁ : ℝ) = (k : ℝ) * v + 1 := by dsimp [x₁]; push_cast; rfl
  have hrem_x₁ : (p : ℝ) / q - 1 / (x₁ : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) / ((k * (k * v + 1) * ((k + 1) * v - 1) : ℕ) : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hx₁_ne : (x₁ : ℝ) ≠ 0 := by positivity
    push_cast
    rw [hp_r, hq_r, hx₁_r, hsub_r]
    field_simp
    ring
  let x₂ := Real.egyptianGreedyStep ((p : ℝ) / q - 1 / (x₁ : ℝ))
  have hx₂_eq : x₂ =
      Nat.floor (((k * (k * v + 1) * ((k + 1) * v - 1) : ℕ) : ℝ) / (2 * k + 1)) + 1 := by
    dsimp [x₂]
    rw [Real.egyptianGreedyStep_def, hrem_x₁, one_div_div]
    push_cast; rfl
  have hx₂_pos : 0 < x₂ := Real.egyptianGreedyStep_pos _
  have hrem_x₁_pos : 0 < (p : ℝ) / q - 1 / (x₁ : ℝ) := by
    rw [hrem_x₁]
    exact div_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) hsub_pos))
  have hsum_lt_pq : 1 / (x₁ : ℝ) + 1 / (x₂ : ℝ) < (p : ℝ) / q := by
    have := Real.one_div_egyptianGreedyStep_lt hrem_x₁_pos
    dsimp [x₂]
    linarith
  have hsum_gt_greedy :
      1 / (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) +
        1 / (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) <
      1 / (x₁ : ℝ) + 1 / (x₂ : ℝ) := by
    set S : ℕ := (k + 1) * v - 1
    set A : ℝ := (2 * (k : ℝ) + 1) + 1 / ((k * v ^ 2 : ℕ) : ℝ)
    set B : ℝ := ((k * (k * v + 1) * S + k : ℕ) : ℝ) + 1 / (v : ℝ)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hAB_eq : A / B =
        ((2 * (k : ℝ) + 1) * k * (v : ℝ) ^ 2 + 1) /
          ((k : ℝ) * v * ((((k : ℝ) * (k * v + 1) * S + k) * v) + 1)) := by
      dsimp [A, B]
      push_cast
      field_simp
    have hdiff_id : 1 / (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) +
        1 / (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) - 1 / (x₁ : ℝ) = A / B := by
      rw [ha₀, ha₁, hAB_eq]
      dsimp [x₁]
      push_cast
      field_simp
      dsimp [S]
      rw [hsub_r]
      ring
    have hx₂_r_pos : (0 : ℝ) < x₂ := Nat.cast_pos.mpr hx₂_pos
    have hfineq' : (x₂ : ℝ) < B / A := by
      rw [hx₂_eq]; exact (fthmIneq_iff k v).mp hfineq
    have hinv_lt : A / B < 1 / (x₂ : ℝ) := by
      have h1 := one_div_lt_one_div_of_lt hx₂_r_pos hfineq'
      rwa [one_div_div] at h1
    linarith
  intro hbest
  let y : Fin 2 → ℕ := ![x₁, x₂]
  have hy_pos : ∀ i, 0 < y i :=
    Fin.forall_fin_two.mpr ⟨by dsimp [y, x₁]; positivity, hx₂_pos⟩
  have hy_sum : ∑ i : Fin 2, 1 / (y i : ℝ) = 1 / (x₁ : ℝ) + 1 / (x₂ : ℝ) := by
    rw [Fin.sum_univ_two]; norm_num [y]
  have hg_sum : ∑ i : Fin 2, 1 / (Real.egyptianGreedy ((p : ℝ) / q) i : ℝ) =
      1 / (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) +
        1 / (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) := by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  have hle := ((Real.isBestEgyptianUnderapprox_iff _ _).mp hbest).2 y hy_pos
    (by rw [hy_sum]; exact hsum_lt_pq)
  rw [hy_sum, hg_sum] at hle
  linarith

/-! ### 7. Complete Threshold Classification for Two-Term Underapproximations -/

/-- Complete threshold classification for two-term greedy Egyptian underapproximations of
rational numbers `p / q ∈ (0, 1)`:
1. For positive integers `p < q` with `upsilon p q ≤ 3` and `p / q ≠ 10 / 17`, the greedy
   algorithm gives the unique best two-term Egyptian underapproximation of `p / q`.
2. For `p / q = 10 / 17`, the greedy algorithm gives a best two-term underapproximation
   `1 / 2 + 1 / 12`, and among ordered positive pairs `1 ≤ x₀ ≤ x₁` there is a unique equal
   underapproximation, namely `(x₀, x₁) = (3, 4)` (`1 / 3 + 1 / 4 = 1 / 2 + 1 / 12`).
3. For every integer `k ≥ 4`, there exist positive integers `p < q` with `upsilon p q = k` for
   which the greedy algorithm does not give the best two-term underapproximation. -/
theorem mk0 :
    (∀ p q : ℕ, 0 < p → p < q → upsilon p q ≤ 3 → (p : ℝ) / q ≠ 10 / 17 →
      Real.IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) 2) ∧
    (Real.IsBestEgyptianUnderapprox (10 / 17) 2 ∧
      ¬ Real.IsUniqueBestEgyptianUnderapprox (10 / 17) 2 ∧
      Real.egyptianGreedy (10 / 17) 0 = 2 ∧
      Real.egyptianGreedy (10 / 17) 1 = 12 ∧
      ∀ x₀ x₁ : ℕ, 0 < x₀ → x₀ ≤ x₁ →
        (1 / (x₀ : ℝ) + 1 / (x₁ : ℝ) =
            1 / (Real.egyptianGreedy (10 / 17) 0 : ℝ) +
              1 / (Real.egyptianGreedy (10 / 17) 1 : ℝ) ↔
          (x₀ = 2 ∧ x₁ = 12) ∨ (x₀ = 3 ∧ x₁ = 4))) ∧
    (∀ k : ℕ, 4 ≤ k → ∃ p q : ℕ, 0 < p ∧ p < q ∧ upsilon p q = k ∧
      ¬ Real.IsBestEgyptianUnderapprox ((p : ℝ) / q) 2) := by
  refine ⟨fun p q hp hpq hu hne ↦ isUniqueBest_two_of_upsilon_le_three hp hpq hu hne,
    ⟨isBest_ten_seventeenths_two,
      not_isUniqueBest_ten_seventeenths_two,
      egyptianGreedy_ten_seventeenths_zero,
      egyptianGreedy_ten_seventeenths_one,
      fun x₀ x₁ hx₀ hx₀₁ ↦ ten_seventeenths_two_term_eq_iff hx₀ hx₀₁⟩,
    fun k hk ↦ exists_upsilon_eq_not_isBest_two hk⟩

end Papers.arxiv_2306_12564
