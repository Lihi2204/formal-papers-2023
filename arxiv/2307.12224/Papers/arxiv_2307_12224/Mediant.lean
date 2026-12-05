module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew T. Walter, Ankit Kumar, Panagiotis
   Manolios, "Calculational Proofs in ACL2s", arXiv:2307.12224v1,
   https://arxiv.org/abs/2307.12224v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# EWD-1297 Mediant Theorems and Generalization

This module formalizes Dijkstra's EWD-1297 mediant problem and its rational generalization
from Section 2.2 of Walter, Kumar, and Manolios, *Calculational Proofs in ACL2s*
(`arXiv:2307.12224`, `main.tex:561-780`, Figures `fig:ewd1297`, Listings `lst:hpc-ewd1297`,
`lst:ewd-1297-gen`, `lst:ewd-1297-gen-full`, and `lst:ewd-1297-thm`).

The generalized statements are proved over any linearly ordered field `K` (and instantiated
for `ℚ` and positive integers `ℤ`), following the exact calculational chains of Section 2.2.
We also formalize the ACL2s guard-obligation counterexample (`main.tex:645-652`) and the
opposite-sign sharpness counterexample showing that `0 < b * d` is necessary.

## Main results

* `Papers.«arxiv-2307.12224».pos_mul_imp_denoms_ne_zero`: `0 < b * d` implies
  `b ≠ 0`, `d ≠ 0`, and `b + d ≠ 0` (`main.tex:660-663`).
* `Papers.«arxiv-2307.12224».multiply_lt_fractions`: `a / b < c / d ↔ a * d < c * b`
  when `0 < b * d` (`main.tex:603, 694`).
* `Papers.«arxiv-2307.12224».ewd_1297_5`: `Conjecture EWD-1297-5` (`main.tex:673-701`).
* `Papers.«arxiv-2307.12224».ewd_1297_6`: `Conjecture EWD-1297-6` (`main.tex:703-731`).
* `Papers.«arxiv-2307.12224».ewd_1297_gen2`: `Conjecture EWD-1297-gen2` and Listing
  `lst:ewd-1297-thm` (`main.tex:739-777`).
* `Papers.«arxiv-2307.12224».ewd_1297_1_pos`, `ewd_1297_2_pos`, `ewd_1297_pos`:
  Dijkstra's original positive-integer mediant theorems (`lst:hpc-ewd1297`, `main.tex:593-631`).
* `Papers.«arxiv-2307.12224».ewd_1297_guard_counterexample` and
  `ewd_1297_opposite_sign_counterexample`: guard-obligation and sharpness counterexamples.
-/

public section

namespace Papers.arxiv_2307_12224

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- When `0 < b * d`, the product `b * (b + d)` is strictly positive. -/
theorem pos_mul_imp_left_mul_pos {b d : K} (hbd : 0 < b * d) : 0 < b * (b + d) := by
  have hb2 : 0 ≤ b * b := mul_self_nonneg b
  have h : b * (b + d) = b * b + b * d := mul_add b b d
  linarith

/-- When `0 < b * d`, the product `(b + d) * d` is strictly positive. -/
theorem pos_mul_imp_right_mul_pos {b d : K} (hbd : 0 < b * d) : 0 < (b + d) * d := by
  have hd2 : 0 ≤ d * d := mul_self_nonneg d
  have h : (b + d) * d = b * d + d * d := add_mul b d d
  linarith

/-- The single hypothesis `0 < b * d` automatically implies all three denominator guard
obligations `b ≠ 0`, `d ≠ 0`, and `b + d ≠ 0` (`main.tex:653-663`). -/
theorem pos_mul_imp_denoms_ne_zero {b d : K} (hbd : 0 < b * d) :
    b ≠ 0 ∧ d ≠ 0 ∧ b + d ≠ 0 := by
  have hbd_ne : b * d ≠ 0 := ne_of_gt hbd
  have hb : b ≠ 0 := left_ne_zero_of_mul hbd_ne
  have hd : d ≠ 0 := right_ne_zero_of_mul hbd_ne
  have hsum_mul : b * (b + d) ≠ 0 := ne_of_gt (pos_mul_imp_left_mul_pos hbd)
  exact ⟨hb, hd, right_ne_zero_of_mul hsum_mul⟩

/-- Helper lemma `multiply-<-fractions` (`main.tex:603, 694`): whenever `0 < b * d`,
comparing fractions `a / b < c / d` is equivalent to `a * d < c * b`. -/
theorem multiply_lt_fractions (a b c d : K) (hbd : 0 < b * d) :
    a / b < c / d ↔ a * d < c * b := by
  obtain ⟨hb, hd, _⟩ := pos_mul_imp_denoms_ne_zero hbd
  have h1 : a / b * (b * d) = a * d := by
    field_simp [hb, hd]
  have h2 : c / d * (b * d) = c * b := by
    field_simp [hb, hd]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hbd
    rwa [h1, h2] at hmul
  · intro h
    rw [← h1, ← h2] at h
    exact lt_of_mul_lt_mul_right h (le_of_lt hbd)

/-- Generalized `Conjecture EWD-1297-5` (`lst:ewd-1297-gen`, `main.tex:673-701`),
following the exact 3-step calculational proof. -/
theorem ewd_1297_5 (a b c d : K) (hbd : 0 < b * d) :
    (a / b < (a + c) / (b + d)) ↔ (a / b < c / d) := by
  have hleft : 0 < b * (b + d) := pos_mul_imp_left_mul_pos hbd
  calc
    (a / b < (a + c) / (b + d))
        ↔ (a * (b + d) < (a + c) * b) := multiply_lt_fractions a b (a + c) (b + d) hleft
    _ ↔ (a * d < c * b) := by
        constructor <;> intro h <;> linarith
    _ ↔ (a / b < c / d) := (multiply_lt_fractions a b c d hbd).symm

/-- Generalized `Conjecture EWD-1297-6` (`lst:ewd-1297-gen`, `main.tex:703-731`),
following the exact 3-step calculational proof. -/
theorem ewd_1297_6 (a b c d : K) (hbd : 0 < b * d) :
    ((a + c) / (b + d) < c / d) ↔ (a / b < c / d) := by
  have hright : 0 < (b + d) * d := pos_mul_imp_right_mul_pos hbd
  calc
    ((a + c) / (b + d) < c / d)
        ↔ ((a + c) * d < c * (b + d)) := multiply_lt_fractions (a + c) (b + d) c d hright
    _ ↔ (a * d < c * b) := by
        constructor <;> intro h <;> linarith
    _ ↔ (a / b < c / d) := (multiply_lt_fractions a b c d hbd).symm

/-- Complete generalized theorem `Conjecture EWD-1297-gen2` (`lst:ewd-1297-gen-full`,
`main.tex:739-766`) and ACL2s property (`lst:ewd-1297-thm`, `main.tex:771-777`):
if `0 < b * d` and `a / b < c / d`, then the mediant `(a + c) / (b + d)` lies strictly
between `a / b` and `c / d`. -/
theorem ewd_1297_gen2 (a b c d : K) (hbd : 0 < b * d) (hlt : a / b < c / d) :
    a / b < (a + c) / (b + d) ∧ (a + c) / (b + d) < c / d :=
  ⟨(ewd_1297_5 a b c d hbd).mpr hlt, (ewd_1297_6 a b c d hbd).mpr hlt⟩

end OrderedField

section RationalAndPositiveInt

/-- Rational specialization of `Conjecture EWD-1297-gen2` (`lst:ewd-1297-gen-full`,
`lst:ewd-1297-thm`, `main.tex:739-777`). -/
theorem ewd_1297_gen2_rat (a b c d : ℚ) (hbd : 0 < b * d) (hlt : a / b < c / d) :
    a / b < (a + c) / (b + d) ∧ (a + c) / (b + d) < c / d :=
  ewd_1297_gen2 a b c d hbd hlt

/-- Original Dijkstra EWD-1297 part 1 (`lst:hpc-ewd1297`, `main.tex:593-610`) for
positive integers `a, b, c, d : ℕ+`. -/
theorem ewd_1297_1_pos (a b c d : ℕ+) :
    ((a : ℚ) / b < ((a : ℚ) + c) / ((b : ℚ) + d)) ↔ ((a : ℚ) / b < (c : ℚ) / d) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast b.pos
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast d.pos
  exact ewd_1297_5 (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) (mul_pos hb' hd')

/-- Original Dijkstra EWD-1297 part 2 (`EWD-1297-2`, `main.tex:628`) for positive
integers `a, b, c, d : ℕ+`. -/
theorem ewd_1297_2_pos (a b c d : ℕ+) :
    (((a : ℚ) + c) / ((b : ℚ) + d) < (c : ℚ) / d) ↔ ((a : ℚ) / b < (c : ℚ) / d) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast b.pos
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast d.pos
  exact ewd_1297_6 (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) (mul_pos hb' hd')

/-- Complete original Dijkstra EWD-1297 theorem (`main.tex:562-567, 630-631`) for
positive integers `a, b, c, d : ℕ+`. -/
theorem ewd_1297_pos (a b c d : ℕ+) (hlt : (a : ℚ) / b < (c : ℚ) / d) :
    (a : ℚ) / b < ((a : ℚ) + c) / ((b : ℚ) + d) ∧
      ((a : ℚ) + c) / ((b : ℚ) + d) < (c : ℚ) / d := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast b.pos
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast d.pos
  exact ewd_1297_gen2 (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) (mul_pos hb' hd') hlt

/-- ACL2s counterexample from `main.tex:645-652` showing that replacing `posp` by
`rationalp` alone fails the denominator guard obligation `b + d ≠ 0`. -/
theorem ewd_1297_guard_counterexample :
    ∃ a b c d : ℚ, a = -1 / 2 ∧ b = 0 ∧ c = 12 / 7 ∧ d = 0 ∧ b + d = 0 :=
  ⟨-1 / 2, 0, 12 / 7, 0, rfl, rfl, rfl, rfl, by norm_num⟩

/-- Sharpness counterexample (`main.tex:653-663`): even when all three denominators
`b`, `d`, `b + d` are nonzero and `a / b < c / d`, omitting `0 < b * d` falsifies the
mediant inequality. -/
theorem ewd_1297_opposite_sign_counterexample :
    ∃ a b c d : ℚ, b ≠ 0 ∧ d ≠ 0 ∧ b + d ≠ 0 ∧ a / b < c / d ∧
      ¬(a / b < (a + c) / (b + d) ∧ (a + c) / (b + d) < c / d) := by
  refine ⟨1, -1, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Non-degenerate witness with negative denominators (`b = -2`, `d = -3`, so `0 < b * d`)
confirming that `ewd_1297_gen2_rat` strictly generalizes positive-integer EWD-1297. -/
theorem ewd_1297_neg_denom_witness :
    (0 : ℚ) < (-2) * (-3) ∧ (3 : ℚ) / (-2) < (1 : ℚ) / (-3) ∧
      (3 : ℚ) / (-2) < (3 + 1 : ℚ) / ((-2) + (-3)) ∧
      (3 + 1 : ℚ) / ((-2) + (-3)) < (1 : ℚ) / (-3) := by
  norm_num

end RationalAndPositiveInt

end Papers.arxiv_2307_12224
