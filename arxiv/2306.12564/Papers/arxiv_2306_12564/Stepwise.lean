module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hùng Việt Chu, "A Threshold for the Best Two-term Underapproximation by Egyptian Fractions",
arXiv:2306.12564 (v2), https://arxiv.org/abs/2306.12564v2. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2306_12564.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Data.Nat.Factorial.Basic

/-!
# Stepwise Underapproximation by the Greedy Egyptian Algorithm (`arXiv:2306.12564v2`)

This module formalizes Section 4 of Hùng Việt Chu,
*"A Threshold for the Best Two-term Underapproximation by Egyptian Fractions"*
(`arXiv:2306.12564v2`), comparing the greedy step fraction `1 / a_m` against the optimal
numerator-`N` underapproximation `N / b_m` of the `m`-th greedy remainder `e_m`. Every declaration
in this module is proved under standard Lean axioms.

## Main declarations

- Four-way stepwise optimality equivalence:
  `Papers.arxiv_2306_12564.mk`, `Papers.arxiv_2306_12564.mk_tfae`.
- Cubic-growth sufficient condition for permanent numerator-`N` agreement:
  `Papers.arxiv_2306_12564.cor_cube_growth`.
- Unit-fraction initial step and quadratic recurrence:
  `Papers.arxiv_2306_12564.egyptianGreedy_one_div_nat_zero_and_succ`.
- Finite unit-fraction reduction for rational seeds and eventual strict domination:
  `Papers.arxiv_2306_12564.mk2`,
  `Papers.arxiv_2306_12564.cor_rational_eventually_lt`.
- Characterization, nonemptiness, and irrationality of the full-agreement set $\Gamma_N$:
  `Papers.arxiv_2306_12564.gammaSet_subset_Ioc`,
  `Papers.arxiv_2306_12564.gammaSet_nonempty`,
  `Papers.arxiv_2306_12564.cor_gammaSet_iff`,
  `Papers.arxiv_2306_12564.gammaSet_eq`,
  `Papers.arxiv_2306_12564.irrational_of_mem_gammaSet`,
  `Papers.arxiv_2306_12564.exists_mem_gammaSet_irrational`.
- Upper bound $\Delta(p / q) \le \Upsilon_0(p, q)$, sharpness, and strict-inequality example:
  `Papers.arxiv_2306_12564.minIntInvStep_le_upsilonNonneg`,
  `Papers.arxiv_2306_12564.mk3`,
  `Papers.arxiv_2306_12564.example_seven_fifty_fourths`.

## Source correspondence

- `Egyptian_v3.tex` (`arXiv:2306.12564v2`):
  - Section 1 / Section 4, Theorem `\ref{mk}`:
    `Papers.arxiv_2306_12564.mk`, `Papers.arxiv_2306_12564.mk_tfae`.
  - Section 4, Corollary after Theorem `\ref{mk}`:
    `Papers.arxiv_2306_12564.cor_cube_growth`.
  - Section 4, Cited Theorem `\ref{mk6}` and Remark `\ref{onr}`:
    `Real.egyptianGreedy_div_add_one_zero`,
    `Real.egyptianGreedy_div_add_one_eq_prod_add_one`,
    `Real.egyptianGreedyStep_one_div_nat`, `Real.egyptianGreedy_one_div_nat_succ`,
    `Papers.arxiv_2306_12564.egyptianGreedy_one_div_nat_zero_and_succ`.
  - Section 1 / Section 4, Proposition `\ref{mk2}`: `Papers.arxiv_2306_12564.mk2`.
  - Section 1, First Corollary after Proposition `\ref{mk2}`:
    `Papers.arxiv_2306_12564.cor_rational_eventually_lt`.
  - Abstract & Section 1, Second Corollary after Proposition `\ref{mk2}`:
    `Papers.arxiv_2306_12564.gammaSet_subset_Ioc`,
    `Papers.arxiv_2306_12564.gammaSet_nonempty`,
    `Papers.arxiv_2306_12564.cor_gammaSet_iff`,
    `Papers.arxiv_2306_12564.gammaSet_eq`,
    `Papers.arxiv_2306_12564.irrational_of_mem_gammaSet`,
    `Papers.arxiv_2306_12564.exists_mem_gammaSet_irrational`.
  - Section 4, Bound $\Delta(\theta) \le \ell$ and Proposition `\ref{mk3}`:
    `Papers.arxiv_2306_12564.minIntInvStep_le_upsilonNonneg`,
    `Papers.arxiv_2306_12564.mk3`.
  - Section 4, Example at `7 / 54`: `Papers.arxiv_2306_12564.example_seven_fifty_fourths`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12564

/-! ### 1. Stepwise Comparison Characterization and Cubic Growth -/

private lemma mk_one_imp_two {N : ℕ} (hN : 0 < N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (m : ℕ)
    (hi : N * (Real.egyptianGreedy θ m) ^ 2 - Real.egyptianGreedy θ m + 1 ≤
      Real.egyptianGreedy θ (m + 1)) :
    1 / (Real.egyptianGreedy θ m : ℝ) =
      (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ) := by
  set a : ℕ := Real.egyptianGreedy θ m
  set a' : ℕ := Real.egyptianGreedy θ (m + 1)
  set e : ℝ := Real.egyptianGreedyRem θ m
  set b : ℕ := bestNumDenom N e
  have he0 : 0 < e := Real.egyptianGreedyRem_pos h0 h1 m
  have ha2 : 2 ≤ a := Real.two_le_egyptianGreedy h0 h1 m
  have ha'2 : 2 ≤ a' := Real.two_le_egyptianGreedy h0 h1 (m + 1)
  have hle : 1 / (a : ℝ) ≤ (N : ℝ) / (b : ℝ) := by
    simpa [a, b, e, Real.egyptianGreedy_def] using le_div_bestNumDenom hN he0
  refine le_antisymm hle ?_
  by_contra! hlt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (bestNumDenom_pos N e)
  have hb_lt_Na : b < N * a := by
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have heq : 1 / (a : ℝ) = (N : ℝ) / ((N : ℝ) * (a : ℝ)) := by field_simp
    rw [heq] at hlt
    have h2' : (b : ℝ) < (N : ℝ) * (a : ℝ) :=
      (div_lt_div_iff_of_pos_left hN_pos (mul_pos hN_pos ha_pos) hb_pos).mp hlt
    exact_mod_cast h2'
  have hNa_ge2 : 2 ≤ N * a := by nlinarith
  have hNa_sub_pos : (0 : ℝ) < (N : ℝ) * (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) * (a : ℝ) := by exact_mod_cast hNa_ge2
    linarith
  have hb_le_sub : (b : ℝ) ≤ (N : ℝ) * (a : ℝ) - 1 := by
    have : b ≤ N * a - 1 := by omega
    have hcast : (b : ℝ) ≤ ((N * a - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one] at hcast
    exact hcast
  have hchain1 : (N : ℝ) / ((N : ℝ) * (a : ℝ) - 1) ≤ (N : ℝ) / (b : ℝ) :=
    div_le_div_of_nonneg_left hN_pos.le hb_pos hb_le_sub
  have hchain2 : (N : ℝ) / (b : ℝ) < e := div_bestNumDenom_lt N he0
  have hrem_succ : e = 1 / (a : ℝ) + Real.egyptianGreedyRem θ (m + 1) := by
    have hrec := Real.egyptianGreedyRem_succ θ m
    dsimp only [e, a]
    linarith
  have hrem_ub : Real.egyptianGreedyRem θ (m + 1) ≤ 1 / ((a' : ℝ) - 1) :=
    Real.egyptianGreedyRem_le_one_div_sub_one h0 h1 (m + 1)
  have ha'_sub_pos : (0 : ℝ) < (a' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ a' := by exact_mod_cast ha'2
    linarith
  have hstrict : (N : ℝ) / ((N : ℝ) * (a : ℝ) - 1) < 1 / (a : ℝ) + 1 / ((a' : ℝ) - 1) := by
    linarith
  have hclear : (N : ℝ) * (a : ℝ) * ((a' : ℝ) - 1) <
      ((N : ℝ) * (a : ℝ) - 1) * ((a' : ℝ) - 1) + (a : ℝ) * ((N : ℝ) * (a : ℝ) - 1) := by
    have hmul := mul_lt_mul_of_pos_right hstrict
      (mul_pos hNa_sub_pos (mul_pos ha_pos ha'_sub_pos))
    have hNa_ne : (N : ℝ) * (a : ℝ) - 1 ≠ 0 := hNa_sub_pos.ne'
    have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
    have ha'_ne : (a' : ℝ) - 1 ≠ 0 := ha'_sub_pos.ne'
    have h_lhs : (N : ℝ) / ((N : ℝ) * (a : ℝ) - 1) *
        (((N : ℝ) * (a : ℝ) - 1) * ((a : ℝ) * ((a' : ℝ) - 1))) =
        (N : ℝ) * (a : ℝ) * ((a' : ℝ) - 1) := by field_simp
    have h_rhs : (1 / (a : ℝ) + 1 / ((a' : ℝ) - 1)) *
        (((N : ℝ) * (a : ℝ) - 1) * ((a : ℝ) * ((a' : ℝ) - 1))) =
        ((N : ℝ) * (a : ℝ) - 1) * ((a' : ℝ) - 1) + (a : ℝ) * ((N : ℝ) * (a : ℝ) - 1) := by
      field_simp
    linarith
  have ha'_lt_real : (a' : ℝ) < (N : ℝ) * (a : ℝ) ^ 2 - (a : ℝ) + 1 := by nlinarith
  have ha_le_sq : a ≤ N * a ^ 2 := by nlinarith
  have hi_real : (N : ℝ) * (a : ℝ) ^ 2 - (a : ℝ) + 1 ≤ (a' : ℝ) := by
    have hcast : ((N * a ^ 2 - a + 1 : ℕ) : ℝ) ≤ (a' : ℝ) := Nat.cast_le.mpr hi
    rw [Nat.cast_add, Nat.cast_sub ha_le_sq, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  linarith

private lemma mk_two_imp_three {N : ℕ} (hN : 0 < N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (m : ℕ)
    (hii : 1 / (Real.egyptianGreedy θ m : ℝ) =
      (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ)) :
    (N : ℝ) ≤ phi (Real.egyptianGreedyRem θ m) := by
  set a : ℕ := Real.egyptianGreedy θ m
  set e : ℝ := Real.egyptianGreedyRem θ m
  set b : ℕ := bestNumDenom N e
  have he0 : 0 < e := Real.egyptianGreedyRem_pos h0 h1 m
  have he1 : e ≤ 1 := Real.egyptianGreedyRem_le_one h0 h1 m
  have ha2 : 2 ≤ a := Real.two_le_egyptianGreedy h0 h1 m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (bestNumDenom_pos N e)
  have hb_eq : b = N * a := by
    have h1' : (N : ℝ) / ((N : ℝ) * (a : ℝ)) = (N : ℝ) / (b : ℝ) := by
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have heq : 1 / (a : ℝ) = (N : ℝ) / ((N : ℝ) * (a : ℝ)) := by field_simp
      rw [← heq]
      exact hii
    have h2' : (N : ℝ) * (a : ℝ) = (b : ℝ) := by
      rw [div_eq_div_iff (mul_pos hN_pos ha_pos).ne' hb_pos.ne'] at h1'
      exact mul_left_cancel₀ hN_pos.ne' h1'.symm
    exact_mod_cast h2'.symm
  have he_le_N : e ≤ (N : ℝ) := he1.trans (by exact_mod_cast hN)
  have he_ub : e ≤ (N : ℝ) / ((N : ℝ) * (a : ℝ) - 1) := by
    have hsub := le_div_bestNumDenom_sub_one hN he0 he_le_N
    have hb_cast : (b : ℝ) = (N : ℝ) * (a : ℝ) := by exact_mod_cast hb_eq
    simpa [b, hb_cast] using hsub
  have hNa_sub_pos : (0 : ℝ) < (N : ℝ) * (a : ℝ) - 1 := by
    have : 2 ≤ N * a := by nlinarith
    have : (2 : ℝ) ≤ (N : ℝ) * (a : ℝ) := by exact_mod_cast this
    linarith
  have hinv_ge : ((N : ℝ) * (a : ℝ) - 1) / (N : ℝ) ≤ 1 / e := by
    rw [div_le_div_iff₀ hN_pos he0, one_mul]
    have hmul := mul_le_mul_of_nonneg_right he_ub hNa_sub_pos.le
    have hNa_ne : (N : ℝ) * (a : ℝ) - 1 ≠ 0 := hNa_sub_pos.ne'
    have h_rhs : (N : ℝ) / ((N : ℝ) * (a : ℝ) - 1) * ((N : ℝ) * (a : ℝ) - 1) = (N : ℝ) := by
      field_simp
    linarith
  have hlt_e : 1 / (a : ℝ) < e := Real.one_div_egyptianGreedy_lt_rem h0 h1 m
  have hdenom_pos : 0 < (a : ℝ) - 1 / e := by
    have : 1 / e < (a : ℝ) := (one_div_lt ha_pos he0).mp hlt_e
    linarith
  have hdenom_le : (a : ℝ) - 1 / e ≤ 1 / (N : ℝ) := by
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hsplit : ((N : ℝ) * (a : ℝ) - 1) / (N : ℝ) = (a : ℝ) - 1 / (N : ℝ) := by field_simp
    linarith
  rw [phi_def, ← Real.egyptianGreedy_def, le_div_iff₀ hdenom_pos]
  have hmul := mul_le_mul_of_nonneg_left hdenom_le hN_pos.le
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h_rhs : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
  linarith

private lemma mk_three_imp_four {N : ℕ} (hN : 0 < N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (m : ℕ)
    (hiii : (N : ℝ) ≤ phi (Real.egyptianGreedyRem θ m)) :
    Real.egyptianGreedyRem θ m ≤ (N : ℝ) / ((N : ℝ) * (Real.egyptianGreedy θ m : ℝ) - 1) := by
  set a : ℕ := Real.egyptianGreedy θ m
  set e : ℝ := Real.egyptianGreedyRem θ m
  have he0 : 0 < e := Real.egyptianGreedyRem_pos h0 h1 m
  have ha2 : 2 ≤ a := Real.two_le_egyptianGreedy h0 h1 m
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hlt_e : 1 / (a : ℝ) < e := Real.one_div_egyptianGreedy_lt_rem h0 h1 m
  have hdenom_pos : 0 < (a : ℝ) - 1 / e := by
    have : 1 / e < (a : ℝ) := (one_div_lt ha_pos he0).mp hlt_e
    linarith
  rw [phi_def, ← Real.egyptianGreedy_def, le_div_iff₀ hdenom_pos] at hiii
  have hNa_sub_pos : (0 : ℝ) < (N : ℝ) * (a : ℝ) - 1 := by
    have : 2 ≤ N * a := by nlinarith
    have : (2 : ℝ) ≤ (N : ℝ) * (a : ℝ) := by exact_mod_cast this
    linarith
  rw [le_div_iff₀ hNa_sub_pos]
  have he_ne : e ≠ 0 := he0.ne'
  have h1' : (N : ℝ) * (a : ℝ) - 1 ≤ (N : ℝ) / e := by
    have hmul : (N : ℝ) * ((a : ℝ) - 1 / e) = (N : ℝ) * (a : ℝ) - (N : ℝ) / e := by ring
    linarith
  have hmul2 := mul_le_mul_of_nonneg_right h1' he0.le
  have h_rhs : (N : ℝ) / e * e = (N : ℝ) := by field_simp
  linarith

private lemma mk_four_imp_one {N : ℕ} (hN : 0 < N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (m : ℕ)
    (hiv : Real.egyptianGreedyRem θ m ≤
      (N : ℝ) / ((N : ℝ) * (Real.egyptianGreedy θ m : ℝ) - 1)) :
    N * (Real.egyptianGreedy θ m) ^ 2 - Real.egyptianGreedy θ m + 1 ≤
      Real.egyptianGreedy θ (m + 1) := by
  set a : ℕ := Real.egyptianGreedy θ m
  set a' : ℕ := Real.egyptianGreedy θ (m + 1)
  have ha2 : 2 ≤ a := Real.two_le_egyptianGreedy h0 h1 m
  have ha'2 : 2 ≤ a' := Real.two_le_egyptianGreedy h0 h1 (m + 1)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have ha'_pos : (0 : ℝ) < a' := Nat.cast_pos.mpr (by omega)
  have hrem_succ : Real.egyptianGreedyRem θ m =
      1 / (a : ℝ) + Real.egyptianGreedyRem θ (m + 1) := by
    have hrec := Real.egyptianGreedyRem_succ θ m
    dsimp only [a]
    linarith
  have hrem_gt : 1 / (a' : ℝ) < Real.egyptianGreedyRem θ (m + 1) :=
    Real.one_div_egyptianGreedy_lt_rem h0 h1 (m + 1)
  have hstrict : 1 / (a : ℝ) + 1 / (a' : ℝ) < (N : ℝ) / ((N : ℝ) * (a : ℝ) - 1) := by
    linarith
  have hNa_sub_pos : (0 : ℝ) < (N : ℝ) * (a : ℝ) - 1 := by
    have : 2 ≤ N * a := by nlinarith
    have : (2 : ℝ) ≤ (N : ℝ) * (a : ℝ) := by exact_mod_cast this
    linarith
  have hsub : 1 / (a' : ℝ) < 1 / ((a : ℝ) * ((N : ℝ) * (a : ℝ) - 1)) := by
    have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
    have hNa_ne : (N : ℝ) * (a : ℝ) - 1 ≠ 0 := hNa_sub_pos.ne'
    have hid : (N : ℝ) / ((N : ℝ) * (a : ℝ) - 1) - 1 / (a : ℝ) =
        1 / ((a : ℝ) * ((N : ℝ) * (a : ℝ) - 1)) := by field_simp; ring
    linarith
  have hdenom_pos : 0 < (a : ℝ) * ((N : ℝ) * (a : ℝ) - 1) := mul_pos ha_pos hNa_sub_pos
  have hlt_real : (a : ℝ) * ((N : ℝ) * (a : ℝ) - 1) < (a' : ℝ) :=
    (one_div_lt_one_div ha'_pos hdenom_pos).mp hsub
  have ha_le_sq : a ≤ N * a ^ 2 := by nlinarith
  have hcast : ((N * a ^ 2 - a : ℕ) : ℝ) < (a' : ℝ) := by
    rw [Nat.cast_sub ha_le_sq, Nat.cast_mul, Nat.cast_pow]
    linarith
  have hlt_nat : N * a ^ 2 - a < a' := Nat.cast_lt.mp hcast
  omega

/-- Four-way characterization of stepwise equality `1 / a_m = N / b_m` between the `m`-th greedy
Egyptian fraction and the best numerator-`N` underapproximation of the `m`-th greedy remainder for
`0 < N` and `θ ∈ (0, 1]`. -/
theorem mk {N : ℕ} (hN : 0 < N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (m : ℕ) :
    ((N * (Real.egyptianGreedy θ m) ^ 2 - Real.egyptianGreedy θ m + 1 ≤
        Real.egyptianGreedy θ (m + 1)) ↔
      1 / (Real.egyptianGreedy θ m : ℝ) =
        (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ)) ∧
    ((1 / (Real.egyptianGreedy θ m : ℝ) =
        (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ)) ↔
      (N : ℝ) ≤ phi (Real.egyptianGreedyRem θ m)) ∧
    ((N : ℝ) ≤ phi (Real.egyptianGreedyRem θ m) ↔
      Real.egyptianGreedyRem θ m ≤
        (N : ℝ) / ((N : ℝ) * (Real.egyptianGreedy θ m : ℝ) - 1)) := by
  have h12 := mk_one_imp_two hN h0 h1 m
  have h23 := mk_two_imp_three hN h0 h1 m
  have h34 := mk_three_imp_four hN h0 h1 m
  have h41 := mk_four_imp_one hN h0 h1 m
  exact ⟨⟨h12, fun h ↦ h41 (h34 (h23 h))⟩, ⟨h23, fun h ↦ h12 (h41 (h34 h))⟩,
    ⟨h34, fun h ↦ h23 (h12 (h41 h))⟩⟩

/-- Four-way `List.TFAE` equivalence characterizing stepwise equality `1 / a_m = N / b_m` between
the `m`-th greedy Egyptian fraction and the best numerator-`N` underapproximation of the `m`-th
greedy remainder for `0 < N` and `θ ∈ (0, 1]`. -/
theorem mk_tfae {N : ℕ} (hN : 0 < N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (m : ℕ) :
    List.TFAE
      [N * (Real.egyptianGreedy θ m) ^ 2 - Real.egyptianGreedy θ m + 1 ≤
          Real.egyptianGreedy θ (m + 1),
        1 / (Real.egyptianGreedy θ m : ℝ) =
          (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ),
        (N : ℝ) ≤ phi (Real.egyptianGreedyRem θ m),
        Real.egyptianGreedyRem θ m ≤
          (N : ℝ) / ((N : ℝ) * (Real.egyptianGreedy θ m : ℝ) - 1)] := by
  tfae_have 1 → 2 := mk_one_imp_two hN h0 h1 m
  tfae_have 2 → 3 := mk_two_imp_three hN h0 h1 m
  tfae_have 3 → 4 := mk_three_imp_four hN h0 h1 m
  tfae_have 4 → 1 := mk_four_imp_one hN h0 h1 m
  tfae_finish

/-- If `c : ℕ → ℕ` satisfies `2 ≤ c 0` and the cubic growth bound `c_n^3 - c_n + 1 ≤ c_{n+1}` for
all `n`, and `mN` is the smallest index with `N ≤ c mN` (`0 < N`), then `mN + 1 ≤ N` and
`θ = ∑' n, 1 / c_n` satisfies `1 / a_m = N / b_m` for all `m ≥ mN`. -/
theorem cor_cube_growth {c : ℕ → ℕ} (hc0 : 2 ≤ c 0)
    (hc_step : ∀ n, (c n) ^ 3 - c n + 1 ≤ c (n + 1)) {N : ℕ} (hN : 0 < N) :
    let mN := sInf {m : ℕ | N ≤ c m}
    let θ := ∑' n : ℕ, 1 / (c n : ℝ)
    mN + 1 ≤ N ∧ ∀ m ≥ mN,
      1 / (Real.egyptianGreedy θ m : ℝ) =
        (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ) := by
  intro mN θ
  have hsq_step : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1) := fun n ↦ by
    have hsq_le : (c n) ^ 2 ≤ (c n) ^ 3 := by
      rcases Nat.eq_zero_or_pos (c n) with hz | hpos
      · simp [hz]
      · exact Nat.pow_le_pow_right hpos (by omega)
    have hst := hc_step n
    omega
  have h0 : 0 < θ := Real.tsum_one_div_pos_of_sq_sub_add_one_le hc0 hsq_step
  have h1 : θ ≤ 1 := Real.tsum_one_div_le_one_of_sq_sub_add_one_le hc0 hsq_step
  have hgreedy : Real.egyptianGreedy θ = c :=
    Real.egyptianGreedy_tsum_eq_of_sq_sub_add_one_le hc0 hsq_step
  have hN_mem : N - 1 ∈ {m : ℕ | N ≤ c m} := by
    have hlin := Real.add_two_le_egyptianGreedy h0 h1 (N - 1)
    rw [hgreedy] at hlin
    change N ≤ c (N - 1)
    omega
  have hmN_le : mN + 1 ≤ N := by
    have hle : mN ≤ N - 1 := Nat.sInf_le hN_mem
    omega
  have hmN_spec : N ≤ c mN := Nat.sInf_mem ⟨N - 1, hN_mem⟩
  refine ⟨hmN_le, fun m hm ↦ ?_⟩
  have hmono : Monotone c := by
    rw [← hgreedy]
    exact (Real.strictMono_egyptianGreedy h0 h1).monotone
  have hN_le_cm : N ≤ c m := hmN_spec.trans (hmono hm)
  have hstep_m : N * (Real.egyptianGreedy θ m) ^ 2 - Real.egyptianGreedy θ m + 1 ≤
      Real.egyptianGreedy θ (m + 1) := by
    rw [hgreedy]
    have hmul : N * (c m) ^ 2 ≤ (c m) ^ 3 := by
      have : N * (c m) ^ 2 ≤ c m * (c m) ^ 2 := Nat.mul_le_mul_right ((c m) ^ 2) hN_le_cm
      linarith [show c m * (c m) ^ 2 = (c m) ^ 3 by ring]
    have hst := hc_step m
    omega
  exact (mk hN h0 h1 m).1.mp hstep_m

/-! ### 2. Finite Unit-Fraction Reduction and Rational/Irrational Corollaries -/

/-- For any positive integer `q`, the greedy Egyptian denominators of the unit fraction `1 / q`
satisfy `a_0 = q + 1` and the quadratic recurrence `a_{n + 1} = a_n^2 - a_n + 1` for all `n`. -/
theorem egyptianGreedy_one_div_nat_zero_and_succ {q : ℕ} (hq : 0 < q) :
    Real.egyptianGreedy (1 / (q : ℝ)) 0 = q + 1 ∧
      ∀ n : ℕ, Real.egyptianGreedy (1 / (q : ℝ)) (n + 1) =
        (Real.egyptianGreedy (1 / (q : ℝ)) n) ^ 2 - Real.egyptianGreedy (1 / (q : ℝ)) n + 1 :=
  ⟨by rw [Real.egyptianGreedy_zero, Real.egyptianGreedyStep_one_div_nat hq],
    Real.egyptianGreedy_one_div_nat_succ hq⟩

private lemma exists_unit_rem_of_le {θ : ℝ} {m n K : ℕ} (hK : 0 < K)
    (hm : Real.egyptianGreedyRem θ m = 1 / (K : ℝ)) (hmn : m ≤ n) :
    ∃ K' : ℕ, 0 < K' ∧ Real.egyptianGreedyRem θ n = 1 / (K' : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [Real.egyptianGreedyRem_add, hm, Real.egyptianGreedyRem_one_div_nat hK d]
  refine ⟨K * ∏ i ∈ Finset.range d, Real.egyptianGreedy (1 / (K : ℝ)) i, ?_, ?_⟩
  · exact Nat.mul_pos hK (Finset.prod_pos fun i _ ↦ Real.egyptianGreedy_pos _ i)
  · simp only [Nat.cast_mul, Nat.cast_prod]

private lemma mk2_unit_rem :
    ∀ ℓ p q : ℕ, 0 < p → p ≤ q → Nat.Coprime p q → upsilonNonneg p q = ℓ →
      ∃ K : ℕ, 0 < K ∧ Real.egyptianGreedyRem ((p : ℝ) / q) ℓ = 1 / (K : ℝ) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro p q hp hpq hcop hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · have hp_dvd_q : p ∣ q := by
        simpa using ((upsilonNonneg_eq_iff hp).mp hℓ).1
      have hp1 : p = 1 := Nat.Coprime.eq_one_of_dvd hcop hp_dvd_q
      subst hp1
      exact ⟨q, by omega, by simp⟩
    · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
      have hspec := (upsilonNonneg_eq_iff hp).mp hℓ
      have hlt_p : k + 1 < p := by
        rw [← hℓ]
        exact upsilonNonneg_lt hp q
      have hu_eq : upsilon p q = k + 1 :=
        upsilon_eq_of_dvd (Nat.succ_pos k) (by omega) hspec.1
      set a0 : ℕ := (q + (k + 1)) / p
      have ha0_eq : Real.egyptianGreedy ((p : ℝ) / q) 0 = a0 := by
        rw [egyptianGreedy_zero_of_upsilon hp hpq, hu_eq]
      have hpa0 : p * a0 = q + (k + 1) := Nat.mul_div_cancel' hspec.1
      have ha0_ge2 : 2 ≤ a0 := by
        have : p < p * a0 := by omega
        nlinarith
      have hq_pos : 0 < q := by omega
      have hrem1 : Real.egyptianGreedyRem ((p : ℝ) / q) 1 =
          ((k + 1 : ℕ) : ℝ) / ((q * a0 : ℕ) : ℝ) := by
        rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero, ha0_eq]
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        have ha0_ne : (a0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpa0_real : (p : ℝ) * (a0 : ℝ) = (q : ℝ) + ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast hpa0
        rw [Nat.cast_mul]
        field_simp
        linarith
      set g : ℕ := Nat.gcd (k + 1) (q * a0)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos k)
      set u : ℕ := (k + 1) / g
      set v : ℕ := (q * a0) / g
      have hg_dvd_k : g ∣ k + 1 := Nat.gcd_dvd_left (k + 1) (q * a0)
      have hg_dvd_qa : g ∣ q * a0 := Nat.gcd_dvd_right (k + 1) (q * a0)
      have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hg_dvd_k) hg_pos
      have hu_le : u ≤ k + 1 := Nat.div_le_self (k + 1) g
      have huv_le : u ≤ v := by
        have h1' : k + 1 ≤ q * a0 := by nlinarith
        exact Nat.div_le_div_right h1'
      have huv_cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
      have hrem1_uv : Real.egyptianGreedyRem ((p : ℝ) / q) 1 = (u : ℝ) / (v : ℝ) := by
        rw [hrem1]
        have hgu : g * u = k + 1 := Nat.mul_div_cancel' hg_dvd_k
        have hgv : g * v = q * a0 := Nat.mul_div_cancel' hg_dvd_qa
        have hgu_real : ((k + 1 : ℕ) : ℝ) = (g : ℝ) * (u : ℝ) := by exact_mod_cast hgu.symm
        have hgv_real : ((q * a0 : ℕ) : ℝ) = (g : ℝ) * (v : ℝ) := by exact_mod_cast hgv.symm
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        rw [hgu_real, hgv_real]
        field_simp
      set j : ℕ := upsilonNonneg u v
      have hj_lt : j < k + 1 := lt_of_lt_of_le (upsilonNonneg_lt hu_pos v) hu_le
      obtain ⟨K, hK, hrem_j⟩ := ih j hj_lt u v hu_pos huv_le huv_cop rfl
      have hrem_j1 : Real.egyptianGreedyRem ((p : ℝ) / q) (j + 1) = 1 / (K : ℝ) := by
        rw [show j + 1 = 1 + j by omega, Real.egyptianGreedyRem_add, hrem1_uv]
        exact hrem_j
      exact exists_unit_rem_of_le hK hrem_j1 (by omega)

/-- For any reduced rational `p / q ∈ (0, 1]` with `ℓ = upsilonNonneg p q`, the `ℓ`-th greedy
remainder of `p / q` is a unit fraction `1 / K` (`0 < K`), and consequently the greedy
denominators satisfy the exact quadratic recurrence `a_{n + 1} = a_n^2 - a_n + 1` for all
`n ≥ ℓ`. -/
theorem mk2 {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hcop : Nat.Coprime p q) :
    let ℓ := upsilonNonneg p q
    (∃ K : ℕ, 0 < K ∧ Real.egyptianGreedyRem ((p : ℝ) / q) ℓ = 1 / (K : ℝ)) ∧
      ∀ n ≥ ℓ, Real.egyptianGreedy ((p : ℝ) / q) (n + 1) =
        (Real.egyptianGreedy ((p : ℝ) / q) n) ^ 2 - Real.egyptianGreedy ((p : ℝ) / q) n + 1 := by
  intro ℓ
  obtain ⟨K, hK, hrem⟩ := mk2_unit_rem ℓ p q hp hpq hcop rfl
  refine ⟨⟨K, hK, hrem⟩, fun n hn ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = ℓ + r := ⟨n - ℓ, by omega⟩
  calc Real.egyptianGreedy ((p : ℝ) / q) (ℓ + r + 1)
      = Real.egyptianGreedy ((p : ℝ) / q) (ℓ + (r + 1)) := by
        rw [show ℓ + r + 1 = ℓ + (r + 1) by omega]
    _ = Real.egyptianGreedy (Real.egyptianGreedyRem ((p : ℝ) / q) ℓ) (r + 1) :=
        Real.egyptianGreedy_add _ ℓ (r + 1)
    _ = Real.egyptianGreedy (1 / (K : ℝ)) (r + 1) := by rw [hrem]
    _ = (Real.egyptianGreedy (1 / (K : ℝ)) r) ^ 2 - Real.egyptianGreedy (1 / (K : ℝ)) r + 1 :=
        (egyptianGreedy_one_div_nat_zero_and_succ hK).2 r
    _ = (Real.egyptianGreedy ((p : ℝ) / q) (ℓ + r)) ^ 2 -
          Real.egyptianGreedy ((p : ℝ) / q) (ℓ + r) + 1 := by
        rw [← hrem, ← Real.egyptianGreedy_add]

/-- For `2 ≤ N` and any rational `θ ∈ (0, 1]`, the greedy fraction `1 / a_m` is eventually
strictly dominated by `N / b_m`. -/
theorem cor_rational_eventually_lt {N : ℕ} (hN : 2 ≤ N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hrat : ∃ r : ℚ, (r : ℝ) = θ) :
    ∃ M : ℕ, ∀ m ≥ M,
      1 / (Real.egyptianGreedy θ m : ℝ) <
        (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ) := by
  obtain ⟨r, rfl⟩ := hrat
  have hr_pos : 0 < r := Rat.cast_pos.mp h0
  set p : ℕ := r.num.natAbs
  set q : ℕ := r.den
  have hp_pos : 0 < p := Int.natAbs_pos.mpr (Rat.num_pos.mpr hr_pos).ne'
  have hnum_cast : (p : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le
  have hcop : Nat.Coprime p q := r.reduced
  have hθ_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def]
    have : ((r.num : ℤ) : ℝ) = (p : ℝ) := by exact_mod_cast hnum_cast.symm
    rw [this]
  have hpq : p ≤ q := by
    have hdiv_le : (p : ℝ) / (q : ℝ) ≤ 1 := hθ_eq ▸ h1
    have hcast_le : (p : ℝ) ≤ (q : ℝ) := (div_le_one (Nat.cast_pos.mpr r.pos)).mp hdiv_le
    exact Nat.cast_le.mp hcast_le
  refine ⟨upsilonNonneg p q, fun m hm ↦ ?_⟩
  have hrec : Real.egyptianGreedy (r : ℝ) (m + 1) =
      (Real.egyptianGreedy (r : ℝ) m) ^ 2 - Real.egyptianGreedy (r : ℝ) m + 1 := by
    rw [hθ_eq]
    exact (mk2 hp_pos hpq hcop).2 m hm
  have hle : 1 / (Real.egyptianGreedy (r : ℝ) m : ℝ) ≤
      (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem (r : ℝ) m) : ℝ) := by
    rw [Real.egyptianGreedy_def]
    exact le_div_bestNumDenom (by omega) (Real.egyptianGreedyRem_pos h0 h1 m)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hstep := (mk (by omega : 0 < N) h0 h1 m).1.mpr heq
  rw [hrec] at hstep
  set a : ℕ := Real.egyptianGreedy (r : ℝ) m
  have ha2 : 2 ≤ a := Real.two_le_egyptianGreedy h0 h1 m
  have ha_le_sq : a ≤ a ^ 2 := by nlinarith
  have ha_le_Nsq : a ≤ N * a ^ 2 := by nlinarith
  have hNsq : N * a ^ 2 ≤ a ^ 2 := by omega
  nlinarith

/-- For `1 ≤ N`, every element of `gammaSet N` belongs to `(0, 1]`. -/
theorem gammaSet_subset_Ioc {N : ℕ} (hN : 1 ≤ N) :
    gammaSet N ⊆ Set.Ioc (0 : ℝ) 1 := by
  intro θ hθ
  rw [mem_gammaSet_iff] at hθ
  obtain ⟨c, hc0, hc_step, rfl⟩ := hθ
  have hsq_step : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1) := fun n ↦ by
    have hmul : (c n) ^ 2 ≤ N * (c n) ^ 2 := Nat.le_mul_of_pos_left ((c n) ^ 2) hN
    have hst := hc_step n
    omega
  exact ⟨Real.tsum_one_div_pos_of_sq_sub_add_one_le hc0 hsq_step,
    Real.tsum_one_div_le_one_of_sq_sub_add_one_le hc0 hsq_step⟩

/-- For every `N : ℕ`, the set `gammaSet N` is nonempty, witnessed by the sequence defined
recursively by `c 0 = 2` and `c (n + 1) = N * (c n) ^ 2 - c n + 1`. -/
theorem gammaSet_nonempty (N : ℕ) : (gammaSet N).Nonempty := by
  let c : ℕ → ℕ := @Nat.rec (fun _ ↦ ℕ) 2 (fun _ x ↦ N * x ^ 2 - x + 1)
  refine ⟨∑' n : ℕ, 1 / (Nat.cast (c n) : ℝ), ?_⟩
  rw [mem_gammaSet_iff]
  exact ⟨c, le_rfl, fun _ ↦ le_rfl, rfl⟩

/-- For `2 ≤ N`, a number `θ ∈ (0, 1]` satisfies `1 / a_m = N / b_m` for every `m` if and only if
`θ ∈ gammaSet N`. -/
theorem cor_gammaSet_iff {N : ℕ} (hN : 2 ≤ N) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ m : ℕ, 1 / (Real.egyptianGreedy θ m : ℝ) =
      (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ)) ↔
      θ ∈ gammaSet N := by
  obtain ⟨h0, h1⟩ := hθ
  rw [mem_gammaSet_iff]
  refine ⟨fun hall ↦ ?_, fun hmem m ↦ ?_⟩
  · refine ⟨Real.egyptianGreedy θ, Real.two_le_egyptianGreedy h0 h1 0, fun n ↦ ?_, ?_⟩
    · exact (mk (by omega : 0 < N) h0 h1 n).1.mpr (hall n)
    · exact (Real.tsum_one_div_egyptianGreedy h0 h1).symm
  · obtain ⟨c, hc0, hc_step, rfl⟩ := hmem
    have hsq_step : ∀ n, (c n) ^ 2 - c n + 1 ≤ c (n + 1) := fun n ↦ by
      have hmul : (c n) ^ 2 ≤ N * (c n) ^ 2 := by nlinarith
      have hst := hc_step n
      omega
    have hgreedy : Real.egyptianGreedy (∑' n : ℕ, 1 / (c n : ℝ)) = c :=
      Real.egyptianGreedy_tsum_eq_of_sq_sub_add_one_le hc0 hsq_step
    have hstep_m : N * (Real.egyptianGreedy (∑' n : ℕ, 1 / (c n : ℝ)) m) ^ 2 -
        Real.egyptianGreedy (∑' n : ℕ, 1 / (c n : ℝ)) m + 1 ≤
        Real.egyptianGreedy (∑' n : ℕ, 1 / (c n : ℝ)) (m + 1) := by
      rw [hgreedy]
      exact hc_step m
    exact (mk (by omega : 0 < N) h0 h1 m).1.mp hstep_m

/-- For `2 ≤ N`, the set of all `θ ∈ (0, 1]` satisfying `1 / a_m = N / b_m` at every step `m`
coincides with `gammaSet N`. -/
theorem gammaSet_eq {N : ℕ} (hN : 2 ≤ N) :
    {θ ∈ Set.Ioc (0 : ℝ) 1 | ∀ m : ℕ,
      1 / (Real.egyptianGreedy θ m : ℝ) =
        (N : ℝ) / (bestNumDenom N (Real.egyptianGreedyRem θ m) : ℝ)} =
      gammaSet N := by
  ext θ
  refine ⟨fun ⟨hθ, hall⟩ ↦ (cor_gammaSet_iff hN hθ).mp hall, fun hmem ↦ ?_⟩
  have hθ : θ ∈ Set.Ioc (0 : ℝ) 1 := gammaSet_subset_Ioc (by omega) hmem
  exact ⟨hθ, (cor_gammaSet_iff hN hθ).mpr hmem⟩

/-- Every element of `gammaSet N` (`2 ≤ N`) is irrational. -/
theorem irrational_of_mem_gammaSet {N : ℕ} (hN : 2 ≤ N) {θ : ℝ} (hθ : θ ∈ gammaSet N) :
    Irrational θ := by
  obtain ⟨h0, h1⟩ := gammaSet_subset_Ioc (by omega) hθ
  rintro ⟨r, hr⟩
  obtain ⟨M, hM⟩ := cor_rational_eventually_lt hN h0 h1 ⟨r, hr⟩
  have hall := (cor_gammaSet_iff hN ⟨h0, h1⟩).mpr hθ M
  exact lt_irrefl _ (hall.symm.trans_lt (hM M le_rfl))

/-- For every `N ≥ 2`, there exists an irrational number in `gammaSet N` (hence an irrational
`θ ∈ (0, 1]` satisfying `1 / a_m = N / b_m` at every step `m`). -/
theorem exists_mem_gammaSet_irrational {N : ℕ} (hN : 2 ≤ N) :
    ∃ θ ∈ gammaSet N, Irrational θ := by
  obtain ⟨θ, hθ⟩ := gammaSet_nonempty N
  exact ⟨θ, hθ, irrational_of_mem_gammaSet hN hθ⟩

/-! ### 3. Sharpness of the Unit-Fraction Step Bound and Example -/

/-- For any coprime positive integers `p ≤ q`, the first unit-fraction remainder index
`minIntInvStep (p / q)` is at most `upsilonNonneg p q`. -/
theorem minIntInvStep_le_upsilonNonneg {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hcop : Nat.Coprime p q) :
    minIntInvStep ((p : ℝ) / q) ≤ upsilonNonneg p q := by
  obtain ⟨K, hK, hrem⟩ := (mk2 hp hpq hcop).1
  exact minIntInvStep_le hK hrem

private lemma coprime_factorial_family (ℓ k : ℕ) :
    Nat.Coprime (ℓ + 1) ((ℓ + 1).factorial * k + 1) := by
  refine Nat.coprime_of_dvd fun d hd_prime hd1 hd2 ↦ ?_
  have hd_fac : d ∣ (ℓ + 1).factorial * k :=
    hd1.trans (dvd_mul_of_dvd_left (Nat.dvd_factorial (Nat.succ_pos ℓ) le_rfl) k)
  exact hd_prime.not_dvd_one ((Nat.dvd_add_right hd_fac).mp hd2)

private lemma le_factorial_family (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ℓ + 1 ≤ (ℓ + 1).factorial * k + 1 := by
  have hfac : ℓ + 1 ≤ (ℓ + 1).factorial := Nat.self_le_factorial (ℓ + 1)
  have hmul : (ℓ + 1).factorial ≤ (ℓ + 1).factorial * k :=
    Nat.le_mul_of_pos_right (ℓ + 1).factorial hk
  omega

private lemma upsilonNonneg_factorial_family (ℓ k : ℕ) :
    upsilonNonneg (ℓ + 1) ((ℓ + 1).factorial * k + 1) = ℓ := by
  have hp : 0 < ℓ + 1 := Nat.succ_pos ℓ
  have hdvd_fac : ℓ + 1 ∣ (ℓ + 1).factorial * k :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial hp le_rfl) k
  refine (upsilonNonneg_eq_iff hp).mpr ⟨?_, fun j hj ↦ ?_⟩
  · have hadd : (ℓ + 1).factorial * k + 1 + ℓ = (ℓ + 1).factorial * k + (ℓ + 1) := by omega
    rw [hadd]
    exact dvd_add hdvd_fac (dvd_refl (ℓ + 1))
  · have hdvd_1j : ℓ + 1 ∣ 1 + j := by
      have hadd : (ℓ + 1).factorial * k + 1 + j = (ℓ + 1).factorial * k + (1 + j) := by omega
      rw [hadd] at hj
      exact (Nat.dvd_add_right hdvd_fac).mp hj
    have hle : ℓ + 1 ≤ 1 + j := Nat.le_of_dvd (by omega : 0 < 1 + j) hdvd_1j
    omega

private lemma rem_one_factorial_family (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    Real.egyptianGreedyRem (((ℓ + 1 : ℕ) : ℝ) / (((ℓ + 1).factorial * k + 1 : ℕ) : ℝ)) 1 =
      ((ℓ : ℕ) : ℝ) /
        (((ℓ.factorial * (k * ((ℓ + 1).factorial * k + 1) + (ℓ + 1) * k) + 1 : ℕ)) : ℝ) := by
  set p : ℕ := ℓ + 1
  set q : ℕ := (ℓ + 1).factorial * k + 1
  have hp : 0 < p := Nat.succ_pos ℓ
  have hpq : p ≤ q := le_factorial_family ℓ hk
  have hu_nonneg : upsilonNonneg p q = ℓ := upsilonNonneg_factorial_family ℓ k
  have hu : upsilon p q = ℓ :=
    upsilon_eq_of_dvd hℓ (by omega) (((upsilonNonneg_eq_iff hp).mp hu_nonneg).1)
  have hfac_succ : (ℓ + 1).factorial = (ℓ + 1) * ℓ.factorial := Nat.factorial_succ ℓ
  have ha0 : Real.egyptianGreedy ((p : ℝ) / q) 0 = ℓ.factorial * k + 1 := by
    rw [egyptianGreedy_zero_of_upsilon hp hpq, hu]
    have hnum : q + ℓ = p * (ℓ.factorial * k + 1) := by
      dsimp only [p, q]; rw [hfac_succ]; ring
    rw [hnum, Nat.mul_div_cancel_left _ hp]
  rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero, ha0]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have ha0_pos : (0 : ℝ) < ((ℓ.factorial * k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set q' : ℕ := ℓ.factorial * (k * ((ℓ + 1).factorial * k + 1) + (ℓ + 1) * k) + 1
  have hprod_eq : (q : ℝ) * ((ℓ.factorial * k + 1 : ℕ) : ℝ) = (q' : ℝ) := by
    exact_mod_cast (show q * (ℓ.factorial * k + 1) = q' by
      dsimp only [q, q']; rw [hfac_succ]; ring)
  have hnum_eq : ((p : ℕ) : ℝ) * ((ℓ.factorial * k + 1 : ℕ) : ℝ) - (q : ℝ) = (ℓ : ℝ) := by
    have hcast : ((p : ℕ) : ℝ) * ((ℓ.factorial * k + 1 : ℕ) : ℝ) = (q : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast (show p * (ℓ.factorial * k + 1) = q + ℓ by
        dsimp only [p, q]; rw [hfac_succ]; ring)
    linarith
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have ha0_ne : ((ℓ.factorial * k + 1 : ℕ) : ℝ) ≠ 0 := ha0_pos.ne'
  calc ((p : ℕ) : ℝ) / (q : ℝ) - 1 / ((ℓ.factorial * k + 1 : ℕ) : ℝ)
      = (((p : ℕ) : ℝ) * ((ℓ.factorial * k + 1 : ℕ) : ℝ) - (q : ℝ)) /
          ((q : ℝ) * ((ℓ.factorial * k + 1 : ℕ) : ℝ)) := by field_simp
    _ = (ℓ : ℝ) / (q' : ℝ) := by rw [hnum_eq, hprod_eq]

private lemma not_unit_fraction_factorial_family (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) :
    ¬ ∃ K : ℕ, 0 < K ∧
      ((ℓ + 1 : ℕ) : ℝ) / (((ℓ + 1).factorial * k + 1 : ℕ) : ℝ) = 1 / (K : ℝ) := by
  rintro ⟨K, hK, heq⟩
  have hq_ne : (((ℓ + 1).factorial * k + 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hcross_real : ((ℓ + 1 : ℕ) : ℝ) * (K : ℝ) =
      (((ℓ + 1).factorial * k + 1 : ℕ) : ℝ) := by
    rwa [div_eq_div_iff hq_ne hK_ne, one_mul] at heq
  have hcross : (ℓ + 1) * K = (ℓ + 1).factorial * k + 1 := by exact_mod_cast hcross_real
  have hdvd1 : ℓ + 1 ∣ (ℓ + 1) * K := dvd_mul_right (ℓ + 1) K
  have hdvd2 : ℓ + 1 ∣ (ℓ + 1).factorial * k :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial (Nat.succ_pos ℓ) le_rfl) k
  rw [hcross] at hdvd1
  have hle : ℓ + 1 ≤ 1 := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right hdvd2).mp hdvd1)
  omega

private lemma minIntInvStep_factorial_family :
    ∀ m k : ℕ, 1 ≤ k →
      minIntInvStep (((m + 2 : ℕ) : ℝ) / (((m + 2).factorial * k + 1 : ℕ) : ℝ)) = m + 1 := by
  intro m
  induction m with
  | zero =>
    intro k hk
    set θ : ℝ := ((2 : ℕ) : ℝ) / (((2 : ℕ).factorial * k + 1 : ℕ) : ℝ)
    have hu : upsilonNonneg 2 ((2 : ℕ).factorial * k + 1) = 1 :=
      upsilonNonneg_factorial_family 1 k
    have hpq : 2 ≤ (2 : ℕ).factorial * k + 1 := le_factorial_family 1 hk
    have hcop : Nat.Coprime 2 ((2 : ℕ).factorial * k + 1) := coprime_factorial_family 1 k
    obtain ⟨K, hK, hrem⟩ := (mk2 (by omega : 0 < 2) hpq hcop).1
    rw [hu] at hrem
    have hle : minIntInvStep θ ≤ 1 := hu ▸ minIntInvStep_le_upsilonNonneg (by omega) hpq hcop
    have hnot : ¬ ∃ K' : ℕ, 0 < K' ∧ θ = 1 / (K' : ℝ) :=
      not_unit_fraction_factorial_family 1 k le_rfl
    have hne : minIntInvStep θ ≠ 0 := by
      intro hz
      obtain ⟨K', hK', hrem0⟩ := minIntInvStep_spec ⟨1, K, hK, hrem⟩
      rw [hz, Real.egyptianGreedyRem_zero] at hrem0
      exact hnot ⟨K', hK', hrem0⟩
    omega
  | succ m ih =>
    intro k hk
    set θ : ℝ := ((m + 3 : ℕ) : ℝ) / (((m + 3).factorial * k + 1 : ℕ) : ℝ)
    have hnot : ¬ ∃ K : ℕ, 0 < K ∧ θ = 1 / (K : ℝ) :=
      not_unit_fraction_factorial_family (m + 2) k (by omega)
    have hu : upsilonNonneg (m + 3) ((m + 3).factorial * k + 1) = m + 2 :=
      upsilonNonneg_factorial_family (m + 2) k
    have hpq : m + 3 ≤ (m + 3).factorial * k + 1 := le_factorial_family (m + 2) hk
    have hcop : Nat.Coprime (m + 3) ((m + 3).factorial * k + 1) :=
      coprime_factorial_family (m + 2) k
    obtain ⟨K, hK, hrem⟩ := (mk2 (by omega : 0 < m + 3) hpq hcop).1
    rw [hu] at hrem
    have hex : ∃ n K' : ℕ, 0 < K' ∧ Real.egyptianGreedyRem θ n = 1 / (K' : ℝ) :=
      ⟨m + 2, K, hK, hrem⟩
    rw [minIntInvStep_succ_of_not hnot hex,
      rem_one_factorial_family (m + 2) k (by omega) hk]
    have hk' : 1 ≤ k * ((m + 3).factorial * k + 1) + (m + 3) * k := by nlinarith
    rw [ih _ hk']

/-- Sharpness of the unit-fraction step bound: for every `ℓ : ℕ`, there exist coprime positive
integers `p ≤ q` with `upsilonNonneg p q = ℓ` and `minIntInvStep (p / q) = ℓ`. -/
theorem mk3 :
    ∀ ℓ : ℕ, ∃ p q : ℕ, 0 < p ∧ p ≤ q ∧ Nat.Coprime p q ∧
      upsilonNonneg p q = ℓ ∧ minIntInvStep ((p : ℝ) / q) = ℓ := by
  intro ℓ
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · refine ⟨1, 1, Nat.one_pos, le_rfl, Nat.coprime_one_left 1, ?_, ?_⟩
    · simp [upsilonNonneg_def, upsilon_def]
    · have hle : minIntInvStep (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ≤ 0 :=
        minIntInvStep_le (K := 1) Nat.one_pos (by simp)
      omega
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    exact ⟨m + 2, (m + 2).factorial * 1 + 1, by omega, le_factorial_family (m + 1) le_rfl,
      coprime_factorial_family (m + 1) 1, upsilonNonneg_factorial_family (m + 1) 1,
      minIntInvStep_factorial_family m 1 le_rfl⟩

/-- At `p / q = 7 / 54`, one has `upsilonNonneg 7 54 = 2`, whereas the first greedy remainder is
already a unit fraction `7 / 54 - 1 / 8 = 1 / 216`, so `minIntInvStep (7 / 54) = 1`. -/
theorem example_seven_fifty_fourths :
    upsilonNonneg 7 54 = 2 ∧
      Real.egyptianGreedyRem (7 / 54) 1 = 1 / 216 ∧
      minIntInvStep (7 / 54) = 1 := by
  have hu_nonneg : upsilonNonneg 7 54 = 2 := by
    rw [upsilonNonneg_def, upsilon_def]
  have ha0 : Real.egyptianGreedy (7 / 54) 0 = 8 := by
    rw [Real.egyptianGreedy_zero]
    exact (Real.egyptianGreedyStep_eq_iff (by norm_num) (by omega)).mpr ⟨by norm_num, by norm_num⟩
  have hrem1 : Real.egyptianGreedyRem (7 / 54) 1 = 1 / 216 := by
    rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero, ha0]
    norm_num
  have hle1 : minIntInvStep (7 / 54) ≤ 1 :=
    minIntInvStep_le (K := 216) (by omega) (by simpa using hrem1)
  have hne0 : minIntInvStep (7 / 54) ≠ 0 := by
    intro hz
    have hex : ∃ n K : ℕ, 0 < K ∧ Real.egyptianGreedyRem (7 / 54) n = 1 / (K : ℝ) :=
      ⟨1, 216, by omega, by simpa using hrem1⟩
    obtain ⟨K, hK, hrem0⟩ := minIntInvStep_spec hex
    rw [hz, Real.egyptianGreedyRem_zero] at hrem0
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hcross_real : (7 : ℝ) * (K : ℝ) = 54 := by
      rw [div_eq_div_iff (by norm_num) hK_ne, one_mul] at hrem0
      exact hrem0
    have hcross : 7 * K = 54 := by exact_mod_cast hcross_real
    omega
  exact ⟨hu_nonneg, hrem1, by omega⟩

end Papers.arxiv_2306_12564
