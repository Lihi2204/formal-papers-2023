module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_04820.BinarySets
public import Papers.arxiv_2310_04820.CayleyBCH

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Note Counterexamples

This module formalizes verified counterexamples on the genuine carriers (`bchGraph`,
`GaloisField 2 m`, `bchCarrySum`) demonstrating the two mathematical formalization notes in
`main.tex` (`arXiv:2310.04820v1`):

1. **Section 3 triangle-freeness condition (`main.tex` L601–603 & L608)**:
   The source lemma states `(x + 1) ^ n + 1 = x ^ n + 1` in place of
   `(x + 1) ^ n = x ^ n + 1`. Both directions fail on generalized BCH Cayley graphs satisfying
   all standing hypotheses (`1 < n ≤ 2 ^ m - 1`, `Odd n`, `(bchGraph n m).Connected`):
   - `erratum_triangleFree_forward_counterexample`: at `n = 3, m = 4`, `bchGraph 3 4` is
     connected and triangle-free, yet `GaloisField 2 4` contains a nontrivial cube root of unity
     `x ∉ {0, 1}` satisfying `(x + 1) ^ 3 + 1 = x ^ 3 + 1`.
   - `erratum_triangleFree_converse_counterexample`: at `n = 5, m = 6`, `bchGraph 5 6` is
     connected and not triangle-free, yet `z ↦ z ^ 5` is injective on `GaloisField 2 6`, so no
     `x` satisfies `(x + 1) ^ 5 + 1 = x ^ 5 + 1`.

2. **Section 4 general exponential bound (`main.tex` L739–741 & L757)**:
   The source theorem claims `N_m^{(r)} ≤ (15 / 16) ^ (m / (r + 1)) * 4 ^ m` for all
   `r ≥ 1, m ≥ 1`, reversing `(15 / 16) ^ ⌊m / (r + 1)⌋ ≤ (15 / 16) ^ (m / (r + 1))` when
   `(r + 1) ∤ m`:
   - `erratum_general_nm_bound_counterexample`: at `r = 1, m = 1`, `bchCarrySum 1 1 = 4`,
     strictly exceeding `(15 / 16) ^ (1 / 2) * 4`.
   - `erratum_general_nm_bound_counterexample_all`: for all `1 ≤ r` and `1 ≤ m ≤ r`,
     `bchCarrySum r m = 4 ^ m`, strictly exceeding `(15 / 16) ^ (m / (r + 1)) * 4 ^ m`.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.04820v1`):
- Section 3 Lemma & Proof (L601–603, L608): `erratum_triangleFree_forward_counterexample`,
  `erratum_triangleFree_converse_counterexample`.
- Section 4 Theorem & Proof (L739–741, L757): `erratum_general_nm_bound_counterexample`,
  `erratum_general_nm_bound_counterexample_all`.
-/

public section

namespace Papers.arxiv_2310_04820

open scoped Papers.arxiv_2310_04820

private theorem galoisField_units_card' {m : ℕ} (hm : 1 ≤ m) [DecidableEq (GaloisField 2 m)] :
    Fintype.card (GaloisField 2 m)ˣ = 2 ^ m - 1 := by
  rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]

/-! ### 1. Section 3 Triangle-Freeness Equivalence Counterexamples -/

/-- Counterexample to the source Section 3 lemma (`main.tex` L601–603 & L608) at `n = 3, m = 4`:
all standing hypotheses hold and `bchGraph 3 4` is triangle-free, yet `GaloisField 2 4` admits
`x ∉ {0, 1}` satisfying the stated equation `(x + 1) ^ 3 + 1 = x ^ 3 + 1`. -/
theorem erratum_triangleFree_forward_counterexample :
    1 < 3 ∧ 3 ≤ 2 ^ 4 - 1 ∧ Odd 3 ∧
      (bchGraph 3 4).Connected ∧ (bchGraph 3 4).CliqueFree 3 ∧
      ∃ x : GaloisField 2 4, x ≠ 0 ∧ x ≠ 1 ∧ (x + 1) ^ 3 + 1 = x ^ 3 + 1 := by
  classical
  refine ⟨by decide, by decide, ⟨1, rfl⟩,
    bchGraph_three_connected (by decide), bchGraph_three_cliqueFree 4, ?_⟩
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  have hord : orderOf α = 15 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card,
      galoisField_units_card' (m := 4) (by decide)]
    decide
  let u : (GaloisField 2 4)ˣ := α ^ 5
  let x : GaloisField 2 4 := (u : GaloisField 2 4)
  have hx0 : x ≠ 0 := u.ne_zero
  have hx1 : x ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    have hdvd : 15 ∣ 5 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (by simpa [u] using hu1)
    omega
  have hu3 : u ^ 3 = 1 := by
    calc u ^ 3 = (α ^ 5) ^ 3 := rfl
      _ = α ^ 15 := by rw [← pow_mul]
      _ = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hx3 : x ^ 3 = 1 := by
    simpa [x] using congrArg Units.val hu3
  have hfactor : (x - 1) * (x ^ 2 + x + 1) = 0 := by
    calc (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by ring
      _ = 0 := by rw [hx3, sub_self]
  have hquad : x ^ 2 + x + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hx1)
  have h2zero : (2 : GaloisField 2 4) = 0 := CharTwo.two_eq_zero
  have hxadd : x + 1 = x ^ 2 := by
    calc x + 1 = (x ^ 2 + x + 1) + x ^ 2 - (2 : GaloisField 2 4) * x ^ 2 := by ring
      _ = 0 + x ^ 2 - 0 * x ^ 2 := by rw [hquad, h2zero]
      _ = x ^ 2 := by ring
  refine ⟨x, hx0, hx1, ?_⟩
  rw [hxadd]
  calc (x ^ 2) ^ 3 + 1 = (x ^ 3) ^ 2 + 1 := by ring
    _ = 1 ^ 2 + 1 := by rw [hx3]
    _ = x ^ 3 + 1 := by rw [hx3, one_pow]

/-- Counterexample to the converse direction of the source Section 3 lemma
(`main.tex` L601–603 & L608) at `n = 5, m = 6`: all standing hypotheses hold and `bchGraph 5 6`
contains a triangle, yet `(x + 1) ^ 5 + 1 = x ^ 5 + 1` has no solution `x ∉ {0, 1}` in
`GaloisField 2 6` because `z ↦ z ^ 5` is injective on `GaloisField 2 6`. -/
theorem erratum_triangleFree_converse_counterexample :
    1 < 5 ∧ 5 ≤ 2 ^ 6 - 1 ∧ Odd 5 ∧
      (bchGraph 5 6).Connected ∧ ¬ (bchGraph 5 6).CliqueFree 3 ∧
      ¬ ∃ x : GaloisField 2 6, x ≠ 0 ∧ x ≠ 1 ∧ (x + 1) ^ 5 + 1 = x ^ 5 + 1 := by
  classical
  have hconn : (bchGraph 5 6).Connected := by
    simpa using bchGraph_connected_two_pow_add_one (r := 2) (m := 6) (by decide) (by decide)
  have hnotcf : ¬ (bchGraph 5 6).CliqueFree 3 := by
    have hiff :=
      bchGraph_two_pow_add_one_cliqueFree_iff (r := 2) (m := 6) (by decide) (by decide)
    rw [show (2 : ℕ) ^ 2 + 1 = 5 by decide, show Nat.gcd 2 6 = 2 by decide] at hiff
    intro hcf
    exact (by decide : 2 ≠ 1) (hiff.mp hcf)
  refine ⟨by decide, by decide, ⟨2, rfl⟩, hconn, hnotcf, ?_⟩
  rintro ⟨x, _, _, hpow⟩
  have hpow5 : (x + 1) ^ 5 = x ^ 5 := add_right_cancel hpow
  have hinv : ∀ z : GaloisField 2 6, (z ^ 5) ^ 38 = z := by
    intro z
    by_cases hz : z = 0
    · subst hz; norm_num
    · let u : (GaloisField 2 6)ˣ := Units.mk0 z hz
      have hu63 : u ^ 63 = 1 := by
        rw [show (63 : ℕ) = 2 ^ 6 - 1 by decide, ← galoisField_units_card' (m := 6) (by decide)]
        exact pow_card_eq_one
      have hz63 : z ^ 63 = 1 := by
        simpa [u] using congrArg Units.val hu63
      calc (z ^ 5) ^ 38 = z ^ (5 * 38) := (pow_mul z 5 38).symm
        _ = z ^ (63 * 3 + 1) := by norm_num
        _ = (z ^ 63) ^ 3 * z := by rw [pow_add, pow_mul, pow_one]
        _ = z := by rw [hz63, one_pow, one_mul]
  have hxeq : x + 1 = x := by
    calc x + 1 = ((x + 1) ^ 5) ^ 38 := (hinv (x + 1)).symm
      _ = (x ^ 5) ^ 38 := by rw [hpow5]
      _ = x := hinv x
  have h10 : (1 : GaloisField 2 6) = 0 := by
    simpa using congrArg (· - x) hxeq
  exact one_ne_zero h10

/-- Explicit refutation of the source Section 3 equivalence at `n = 3, m = 4`. -/
theorem not_source_triangleFree_iff_three_four :
    ¬ (¬ (bchGraph 3 4).CliqueFree 3 ↔
      ∃ x : GaloisField 2 4, x ≠ 0 ∧ x ≠ 1 ∧ (x + 1) ^ 3 + 1 = x ^ 3 + 1) := by
  have h := erratum_triangleFree_forward_counterexample
  intro hiff
  exact (hiff.mpr h.2.2.2.2.2) h.2.2.2.2.1

/-- Explicit refutation of the source Section 3 equivalence at `n = 5, m = 6`. -/
theorem not_source_triangleFree_iff_five_six :
    ¬ (¬ (bchGraph 5 6).CliqueFree 3 ↔
      ∃ x : GaloisField 2 6, x ≠ 0 ∧ x ≠ 1 ∧ (x + 1) ^ 5 + 1 = x ^ 5 + 1) := by
  have h := erratum_triangleFree_converse_counterexample
  intro hiff
  exact h.2.2.2.2.2 (hiff.mp h.2.2.2.2.1)

/-! ### 2. Section 4 Exponential Bound Counterexamples -/

/-- General family of counterexamples to the source Section 4 theorem
(`main.tex` L739–741 & L757): for all `1 ≤ r` and `1 ≤ m ≤ r`, `bchCarrySum r m = 4 ^ m` while
`(15 / 16) ^ (m / (r + 1)) * 4 ^ m < 4 ^ m`. -/
theorem erratum_general_nm_bound_counterexample_all {r m : ℕ} (hr : 1 ≤ r)
    (hm : 1 ≤ m) (hmr : m ≤ r) :
    ((bchCarrySum r m : ℕ) : ℝ) = (4 : ℝ) ^ m ∧
      (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ m <
        ((bchCarrySum r m : ℕ) : ℝ) := by
  have hsum : ((bchCarrySum r m : ℕ) : ℝ) = (4 : ℝ) ^ m := by
    rw [bchCarrySum_eq_four_pow_of_le hmr]
    push_cast
    rfl
  have hexp_pos : (0 : ℝ) < (m : ℝ) / ((r + 1 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.succ_le_succ hr))
    exact div_pos hm_pos hr_pos
  have hrpow_lt : (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  refine ⟨hsum, ?_⟩
  rw [hsum]
  exact mul_lt_of_lt_one_left hpow_pos hrpow_lt

/-- Minimal counterexample to the source Section 4 bound (`main.tex` L739–741 & L757) at
`r = 1, m = 1`: `bchCarrySum 1 1 = 4 > (15 / 16) ^ (1 / 2) * 4`. -/
theorem erratum_general_nm_bound_counterexample :
    ((bchCarrySum 1 1 : ℕ) : ℝ) = 4 ∧
      (15 / 16 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ (1 : ℕ) <
        ((bchCarrySum 1 1 : ℕ) : ℝ) := by
  simpa using erratum_general_nm_bound_counterexample_all (r := 1) (m := 1) le_rfl le_rfl le_rfl

/-- Explicit refutation of the source Section 4 inequality for general `r ≥ 1, m ≥ 1`. -/
theorem not_source_general_nm_bound :
    ¬ (∀ r m : ℕ, 1 ≤ r → 1 ≤ m →
      ((bchCarrySum r m : ℕ) : ℝ) ≤
        (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ m) := by
  intro h
  have h11 := h 1 1 le_rfl le_rfl
  rw [Nat.cast_one] at h11
  exact erratum_general_nm_bound_counterexample.2.not_ge h11

end Papers.arxiv_2310_04820
