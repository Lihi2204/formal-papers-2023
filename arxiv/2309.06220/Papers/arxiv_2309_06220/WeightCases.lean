module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2309_06220.Weights

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Minimal Weight Reduction, Duality, Valuation Tables, and Case Transitions

Formalization of the 12 minimal weights, 8-case reduction under weight duality, $6 \times 6$
valuation lower-bound tables, 5-column termination grouping, and operation weight-shift transitions
from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2 Jacobians*
(`arXiv:2309.06220`, Sections 4 and 5).

## Main declarations

- **The 12 minimal weights and case reduction** (`minimalcaselist`):
  - `Papers.«arxiv-2309.06220».minimalWeights12`
  - `Papers.«arxiv-2309.06220».exists_minimalWeights12_weightDominates`,
    `Papers.«arxiv-2309.06220».exists_perm_minimalWeights12_weightDominates`
- **Duality and canonical valuation tables** (`rem:dual-wts`, `sec:proof`):
  - `Papers.«arxiv-2309.06220».caseWeights8`,
    `Papers.«arxiv-2309.06220».minimalWeights12_eq_or_weightEquiv_neg_caseWeights8`
  - `Papers.«arxiv-2309.06220».caseTable`, `Papers.«arxiv-2309.06220».weightBound_caseWeights8`,
    `Papers.«arxiv-2309.06220».caseColumn`, `Papers.«arxiv-2309.06220».caseTransition_column_lt`

## Source correspondence

`main.tex` (`arXiv:2309.06220`):
- Section 4 (`\label{sec:weights}`, lines 565–651):
  - `\label{minimalcaselist}` (lines 565–635): `minimalWeights12`, the 8 case-split lemmas,
    `exists_minimalWeights12_weightDominates`, `exists_perm_minimalWeights12_weightDominates`.
  - `\label{rem:dual-wts}` (lines 641–651): `caseWeights8`, `weightEquiv_neg_ordered`,
    `minimalWeights12_eq_or_weightEquiv_neg_caseWeights8`, plus the 4 dual-pair and 4 self-dual
    lemmas.
- Section 5 (`\label{sec:proof}`, lines 690–931):
  - Table of 8 valuation lower-bound matrices (lines 703–778): `caseTable`,
    `weightBound_caseWeights8`, `caseTable_symm`, `caseTable_nonneg`.
  - Column grouping (lines 787–795): `caseColumn`, `caseColumn_le_four`, `caseColumn_eq_zero_iff`.
  - Case transitions for Operations 1–3 (lines 800–929): `case2_op1_shift`, `case3_op2_shift`,
    `case4_op1_shift`, `case4_op3_shift`, `case4_op2_shift`, `case5_op1_shift`,
    `case5_op3_shift`, `case6_op1_shift`, `case6_op3_shift`, `case6_op3_dominates`,
    `case7_op2_shift`, `case7_op3_shift`, `case7_diag11p1_shift`, `case7_op1_shift`,
    `case8_op2_shift`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06220

/-! ### 1. The 12 Minimal Weights and Case-Split Reduction -/

/-- The 12 minimal weights from the finite reduction lemma. -/
def minimalWeights12 : Fin 12 → (Fin 4 → ℤ) :=
  ![ ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 1, 1], ![0, 0, 1, 1],
     ![0, 0, 1, 2], ![0, 1, 2, 2], ![0, 1, 1, 2], ![0, 1, 1, 3],
     ![0, 2, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 2, 3, 4] ]

/-- Definitional equation for `minimalWeights12`. -/
theorem minimalWeights12_def :
    minimalWeights12 =
      ![ ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 1, 1], ![0, 0, 1, 1],
         ![0, 0, 1, 2], ![0, 1, 2, 2], ![0, 1, 1, 2], ![0, 1, 1, 3],
         ![0, 2, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 2, 3, 4] ] :=
  rfl

private lemma weightDominates_of_entries {w w' : Fin 4 → ℤ}
    (h : ∀ i j : Fin 6,
      max (1 + w' 0 + w' 1 + w' 2 + w' 3 - (w' (pairIdx i).1 + w' (pairIdx i).2) -
          (w' (pairIdx j).1 + w' (pairIdx j).2)) 0 ≤
        max (1 + w 0 + w 1 + w 2 + w 3 - (w (pairIdx i).1 + w (pairIdx i).2) -
          (w (pairIdx j).1 + w (pairIdx j).2)) 0) :
    WeightDominates w w' := by
  intro i j
  have hsum : ∀ u : Fin 4 → ℤ,
      1 + (∑ a : Fin 4, u a) = 1 + u 0 + u 1 + u 2 + u 3 := fun u ↦ by
    rw [Fin.sum_univ_four]; omega
  simpa only [weightBound_def, weightExp_def, pairWeight_def, hsum] using h i j

/-- Case $0 = a = b = c$: weight `![0, a, b, c]` dominates `minimalWeights12 0 = (0,0,0,0)`. -/
theorem weightDominates_minimal_zero_zero_zero {a b c : ℤ}
    (ha : 0 = a) (hab : a = b) (hbc : b = c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 0) := by
  subst ha hab hbc
  exact WeightDominates.refl _

/-- Case $0 = a = b < c$: weight `![0, a, b, c]` dominates `minimalWeights12 1 = (0,0,0,1)`. -/
theorem weightDominates_minimal_zero_zero_lt {a b c : ℤ}
    (ha : 0 = a) (hab : a = b) (hbc : b < c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 1) := by
  subst ha hab
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Case $0 = a < b = c$: weight `![0, a, b, c]` dominates `minimalWeights12 3 = (0,0,1,1)`. -/
theorem weightDominates_minimal_zero_lt_eq {a b c : ℤ}
    (ha : 0 = a) (hab : a < b) (hbc : b = c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 3) := by
  subst ha hbc
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Case $0 = a < b < c$: weight `![0, a, b, c]` dominates `minimalWeights12 4 = (0,0,1,2)`. -/
theorem weightDominates_minimal_zero_lt_lt {a b c : ℤ}
    (ha : 0 = a) (hab : a < b) (hbc : b < c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 4) := by
  subst ha
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Case $0 < a = b = c$: weight `![0, a, b, c]` dominates `minimalWeights12 2 = (0,1,1,1)`. -/
theorem weightDominates_minimal_pos_eq_eq {a b c : ℤ}
    (ha : 0 < a) (hab : a = b) (hbc : b = c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 2) := by
  subst hab hbc
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Subcase $0 < a = b$ and $a + b < c$: `![0, a, b, c]` dominates
`minimalWeights12 7 = (0,1,1,3)`. -/
theorem weightDominates_minimal_pos_eq_lt_of_add_lt {a b c : ℤ}
    (ha : 0 < a) (hab : a = b) (hsum : a + b < c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 7) := by
  subst hab
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Subcase $0 < a = b$ and $a + b = c$: `![0, a, b, c]` dominates
`minimalWeights12 6 = (0,1,1,2)`. -/
theorem weightDominates_minimal_pos_eq_lt_of_add_eq {a b c : ℤ}
    (ha : 0 < a) (hab : a = b) (hsum : a + b = c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 6) := by
  subst hab hsum
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Subcase $a = b < c$ and $c < a + b$: `![0, a, b, c]` dominates
`minimalWeights12 8 = (0,2,2,3)`. -/
theorem weightDominates_minimal_pos_eq_lt_of_lt_add {a b c : ℤ}
    (hab : a = b) (hbc : b < c) (hsum : c < a + b) :
    WeightDominates ![0, a, b, c] (minimalWeights12 8) := by
  subst hab
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Case $0 < a = b < c$: `![0, a, b, c]` dominates `(0,1,1,3)`, `(0,1,1,2)`, or `(0,2,2,3)`
according as $a + b < c$, $a + b = c$, or $a + b > c$. -/
theorem weightDominates_minimal_pos_eq_lt {a b c : ℤ}
    (ha : 0 < a) (hab : a = b) (hbc : b < c) :
    (a + b < c ∧ WeightDominates ![0, a, b, c] (minimalWeights12 7)) ∨
    (a + b = c ∧ WeightDominates ![0, a, b, c] (minimalWeights12 6)) ∨
    (c < a + b ∧ WeightDominates ![0, a, b, c] (minimalWeights12 8)) := by
  rcases lt_trichotomy (a + b) c with hlt | heq | hgt
  · exact Or.inl ⟨hlt, weightDominates_minimal_pos_eq_lt_of_add_lt ha hab hlt⟩
  · exact Or.inr (Or.inl ⟨heq, weightDominates_minimal_pos_eq_lt_of_add_eq ha hab heq⟩)
  · exact Or.inr (Or.inr ⟨hgt, weightDominates_minimal_pos_eq_lt_of_lt_add hab hbc hgt⟩)

/-- Case $0 < a < b = c$: weight `![0, a, b, c]` dominates `minimalWeights12 5 = (0,1,2,2)`. -/
theorem weightDominates_minimal_pos_lt_eq {a b c : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b = c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 5) := by
  subst hbc
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Subcase $0 < a < b$ and $a + b < c$: `![0, a, b, c]` dominates
`minimalWeights12 10 = (0,1,2,4)`. -/
theorem weightDominates_minimal_pos_lt_lt_of_add_lt {a b c : ℤ}
    (ha : 0 < a) (hab : a < b) (hsum : a + b < c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 10) := by
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Subcase $0 < a < b$ and $a + b = c$: `![0, a, b, c]` dominates
`minimalWeights12 9 = (0,1,2,3)`. -/
theorem weightDominates_minimal_pos_lt_lt_of_add_eq {a b c : ℤ}
    (ha : 0 < a) (hab : a < b) (hsum : a + b = c) :
    WeightDominates ![0, a, b, c] (minimalWeights12 9) := by
  subst hsum
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Subcase $a < b < c$ and $c < a + b$: `![0, a, b, c]` dominates
`minimalWeights12 11 = (0,2,3,4)`. -/
theorem weightDominates_minimal_pos_lt_lt_of_lt_add {a b c : ℤ}
    (hab : a < b) (hbc : b < c) (hsum : c < a + b) :
    WeightDominates ![0, a, b, c] (minimalWeights12 11) := by
  refine weightDominates_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [minimalWeights12] <;> omega

/-- Case $0 < a < b < c$: `![0, a, b, c]` dominates `(0,1,2,4)`, `(0,1,2,3)`, or `(0,2,3,4)`
according as $a + b < c$, $a + b = c$, or $a + b > c$. -/
theorem weightDominates_minimal_pos_lt_lt {a b c : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (a + b < c ∧ WeightDominates ![0, a, b, c] (minimalWeights12 10)) ∨
    (a + b = c ∧ WeightDominates ![0, a, b, c] (minimalWeights12 9)) ∨
    (c < a + b ∧ WeightDominates ![0, a, b, c] (minimalWeights12 11)) := by
  rcases lt_trichotomy (a + b) c with hlt | heq | hgt
  · exact Or.inl ⟨hlt, weightDominates_minimal_pos_lt_lt_of_add_lt ha hab hlt⟩
  · exact Or.inr (Or.inl ⟨heq, weightDominates_minimal_pos_lt_lt_of_add_eq ha hab heq⟩)
  · exact Or.inr (Or.inr ⟨hgt, weightDominates_minimal_pos_lt_lt_of_lt_add hab hbc hgt⟩)

/-- Every nondecreasing nonnegative weight `![0, a, b, c]` dominates one of the 12 minimal
weights in `minimalWeights12`. -/
theorem exists_minimalWeights12_weightDominates {a b c : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ idx : Fin 12, WeightDominates ![0, a, b, c] (minimalWeights12 idx) := by
  rcases lt_or_eq_of_le ha with ha_lt | ha_eq
  · rcases lt_or_eq_of_le hab with hab_lt | hab_eq
    · rcases lt_or_eq_of_le hbc with hbc_lt | hbc_eq
      · rcases weightDominates_minimal_pos_lt_lt ha_lt hab_lt hbc_lt with
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact ⟨10, h⟩
        · exact ⟨9, h⟩
        · exact ⟨11, h⟩
      · exact ⟨5, weightDominates_minimal_pos_lt_eq ha_lt hab_lt hbc_eq⟩
    · rcases lt_or_eq_of_le hbc with hbc_lt | hbc_eq
      · rcases weightDominates_minimal_pos_eq_lt ha_lt hab_eq hbc_lt with
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact ⟨7, h⟩
        · exact ⟨6, h⟩
        · exact ⟨8, h⟩
      · exact ⟨2, weightDominates_minimal_pos_eq_eq ha_lt hab_eq hbc_eq⟩
  · rcases lt_or_eq_of_le hab with hab_lt | hab_eq
    · rcases lt_or_eq_of_le hbc with hbc_lt | hbc_eq
      · exact ⟨4, weightDominates_minimal_zero_lt_lt ha_eq hab_lt hbc_lt⟩
      · exact ⟨3, weightDominates_minimal_zero_lt_eq ha_eq hab_lt hbc_eq⟩
    · rcases lt_or_eq_of_le hbc with hbc_lt | hbc_eq
      · exact ⟨1, weightDominates_minimal_zero_zero_lt ha_eq hab_eq hbc_lt⟩
      · exact ⟨0, weightDominates_minimal_zero_zero_zero ha_eq hab_eq hbc_eq⟩

/-- Every integer weight `w : Fin 4 → ℤ` has a permutation `w ∘ σ` dominating one of the 12
minimal weights in `minimalWeights12`. -/
theorem exists_perm_minimalWeights12_weightDominates (w : Fin 4 → ℤ) :
    ∃ (σ : Equiv.Perm (Fin 4)) (idx : Fin 12), WeightDominates (w ∘ σ) (minimalWeights12 idx) := by
  let σ := Tuple.sort w
  have hmono : Monotone (w ∘ σ) := Tuple.monotone_sort w
  let a := w (σ 1) - w (σ 0)
  let b := w (σ 2) - w (σ 0)
  let c := w (σ 3) - w (σ 0)
  have h01 : w (σ 0) ≤ w (σ 1) := hmono (by decide : (0 : Fin 4) ≤ 1)
  have h12 : w (σ 1) ≤ w (σ 2) := hmono (by decide : (1 : Fin 4) ≤ 2)
  have h23 : w (σ 2) ≤ w (σ 3) := hmono (by decide : (2 : Fin 4) ≤ 3)
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hbc : b ≤ c := by dsimp [b, c]; omega
  rcases exists_minimalWeights12_weightDominates ha hab hbc with ⟨idx, hdom⟩
  refine ⟨σ, idx, ?_⟩
  have hshift : (fun k ↦ (w ∘ σ) k + (-w (σ 0))) = ![0, a, b, c] := by
    ext k
    fin_cases k <;> simp [a, b, c] <;> omega
  rwa [← weightDominates_add_const_left (w ∘ σ) (minimalWeights12 idx) (-w (σ 0)), hshift]

/-! ### 2. Weight Duality and the 8 Canonical Case Weights -/

/-- The 8 canonical case weights (Cases 1–8):
`(0,0,0,0), (0,0,0,1), (0,0,1,1), (0,1,1,2), (0,0,1,2), (0,1,1,3), (0,1,2,3), (0,1,2,4)`. -/
def caseWeights8 : Fin 8 → (Fin 4 → ℤ) :=
  ![ ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 2],
     ![0, 0, 1, 2], ![0, 1, 1, 3], ![0, 1, 2, 3], ![0, 1, 2, 4] ]

/-- Definitional equation for `caseWeights8`. -/
theorem caseWeights8_def :
    caseWeights8 =
      ![ ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 2],
         ![0, 0, 1, 2], ![0, 1, 1, 3], ![0, 1, 2, 3], ![0, 1, 2, 4] ] :=
  rfl

/-- General duality equivalence: `-![0, a, b, c]` is equivalent to `![0, c - b, c - a, c]`. -/
theorem weightEquiv_neg_ordered (a b c : ℤ) :
    WeightEquiv (-![0, a, b, c]) ![0, c - b, c - a, c] := by
  refine ⟨Fin.revPerm, c, fun i ↦ ?_⟩
  fin_cases i <;> simp <;> omega

/-- Self-duality of weights of the form `![0, a, b, a + b]`. -/
theorem weightEquiv_neg_selfDual (a b : ℤ) :
    WeightEquiv (-![0, a, b, a + b]) ![0, a, b, a + b] := by
  have h := weightEquiv_neg_ordered a b (a + b)
  convert h using 2
  ext i
  fin_cases i <;> simp

/-- Self-dual Case 1 weight `(0,0,0,0)`. -/
theorem caseWeights8_zero_selfDual : WeightEquiv (-caseWeights8 0) (minimalWeights12 0) :=
  weightEquiv_neg_selfDual 0 0

/-- Self-dual Case 3 weight `(0,0,1,1)`. -/
theorem caseWeights8_two_selfDual : WeightEquiv (-caseWeights8 2) (minimalWeights12 3) :=
  weightEquiv_neg_selfDual 0 1

/-- Self-dual Case 4 weight `(0,1,1,2)`. -/
theorem caseWeights8_three_selfDual : WeightEquiv (-caseWeights8 3) (minimalWeights12 6) :=
  weightEquiv_neg_selfDual 1 1

/-- Self-dual Case 7 weight `(0,1,2,3)`. -/
theorem caseWeights8_six_selfDual : WeightEquiv (-caseWeights8 6) (minimalWeights12 9) :=
  weightEquiv_neg_selfDual 1 2

/-- Dual pair `(0,0,0,1) ↔ (0,1,1,1)`. -/
theorem caseWeights8_one_dual : WeightEquiv (-caseWeights8 1) (minimalWeights12 2) :=
  weightEquiv_neg_ordered 0 0 1

/-- Dual pair `(0,0,1,2) ↔ (0,1,2,2)`. -/
theorem caseWeights8_four_dual : WeightEquiv (-caseWeights8 4) (minimalWeights12 5) :=
  weightEquiv_neg_ordered 0 1 2

/-- Dual pair `(0,1,1,3) ↔ (0,2,2,3)`. -/
theorem caseWeights8_five_dual : WeightEquiv (-caseWeights8 5) (minimalWeights12 8) :=
  weightEquiv_neg_ordered 1 1 3

/-- Dual pair `(0,1,2,4) ↔ (0,2,3,4)`. -/
theorem caseWeights8_seven_dual : WeightEquiv (-caseWeights8 7) (minimalWeights12 11) :=
  weightEquiv_neg_ordered 1 2 4

/-- Each of the 12 minimal weights equals one of the 8 canonical case weights or is equivalent
to the negation of one of them. -/
theorem minimalWeights12_eq_or_weightEquiv_neg_caseWeights8 (idx : Fin 12) :
    ∃ c : Fin 8,
      minimalWeights12 idx = caseWeights8 c ∨
        WeightEquiv (-caseWeights8 c) (minimalWeights12 idx) := by
  fin_cases idx
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨1, Or.inr caseWeights8_one_dual⟩
  · exact ⟨2, Or.inl rfl⟩
  · exact ⟨4, Or.inl rfl⟩
  · exact ⟨4, Or.inr caseWeights8_four_dual⟩
  · exact ⟨3, Or.inl rfl⟩
  · exact ⟨5, Or.inl rfl⟩
  · exact ⟨5, Or.inr caseWeights8_five_dual⟩
  · exact ⟨6, Or.inl rfl⟩
  · exact ⟨7, Or.inl rfl⟩
  · exact ⟨7, Or.inr caseWeights8_seven_dual⟩

/-! ### 3. The 8 Valuation Tables, Column Grouping, and Case Transitions -/

/-- The 8 canonical $6 \times 6$ valuation lower-bound matrices for Cases 1–8. -/
def caseTable (c : Fin 8) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of <| match c with
  | 0 =>
    ![ ![1, 1, 1, 1, 1, 1],
       ![1, 1, 1, 1, 1, 1],
       ![1, 1, 1, 1, 1, 1],
       ![1, 1, 1, 1, 1, 1],
       ![1, 1, 1, 1, 1, 1],
       ![1, 1, 1, 1, 1, 1] ]
  | 1 =>
    ![ ![2, 2, 2, 1, 1, 1],
       ![2, 2, 2, 1, 1, 1],
       ![2, 2, 2, 1, 1, 1],
       ![1, 1, 1, 0, 0, 0],
       ![1, 1, 1, 0, 0, 0],
       ![1, 1, 1, 0, 0, 0] ]
  | 2 =>
    ![ ![3, 2, 2, 2, 2, 1],
       ![2, 1, 1, 1, 1, 0],
       ![2, 1, 1, 1, 1, 0],
       ![2, 1, 1, 1, 1, 0],
       ![2, 1, 1, 1, 1, 0],
       ![1, 0, 0, 0, 0, 0] ]
  | 3 =>
    ![ ![3, 3, 2, 2, 1, 1],
       ![3, 3, 2, 2, 1, 1],
       ![2, 2, 1, 1, 0, 0],
       ![2, 2, 1, 1, 0, 0],
       ![1, 1, 0, 0, 0, 0],
       ![1, 1, 0, 0, 0, 0] ]
  | 4 =>
    ![ ![4, 3, 3, 2, 2, 1],
       ![3, 2, 2, 1, 1, 0],
       ![3, 2, 2, 1, 1, 0],
       ![2, 1, 1, 0, 0, 0],
       ![2, 1, 1, 0, 0, 0],
       ![1, 0, 0, 0, 0, 0] ]
  | 5 =>
    ![ ![4, 4, 3, 2, 1, 1],
       ![4, 4, 3, 2, 1, 1],
       ![3, 3, 2, 1, 0, 0],
       ![2, 2, 1, 0, 0, 0],
       ![1, 1, 0, 0, 0, 0],
       ![1, 1, 0, 0, 0, 0] ]
  | 6 =>
    ![ ![5, 4, 3, 3, 2, 1],
       ![4, 3, 2, 2, 1, 0],
       ![3, 2, 1, 1, 0, 0],
       ![3, 2, 1, 1, 0, 0],
       ![2, 1, 0, 0, 0, 0],
       ![1, 0, 0, 0, 0, 0] ]
  | 7 =>
    ![ ![6, 5, 4, 3, 2, 1],
       ![5, 4, 3, 2, 1, 0],
       ![4, 3, 2, 1, 0, 0],
       ![3, 2, 1, 0, 0, 0],
       ![2, 1, 0, 0, 0, 0],
       ![1, 0, 0, 0, 0, 0] ]

/-- The weight-to-table formula agrees entrywise with `caseTable` across all 8 cases. -/
@[simp, grind =] theorem weightBound_caseWeights8 (c : Fin 8) (i j : Fin 6) :
    weightBound (caseWeights8 c) i j = caseTable c i j := by
  have hcheck : ∀ c : Fin 8, ∀ i j : Fin 6,
      max (1 + caseWeights8 c 0 + caseWeights8 c 1 + caseWeights8 c 2 + caseWeights8 c 3 -
          (caseWeights8 c (pairIdx i).1 + caseWeights8 c (pairIdx i).2) -
          (caseWeights8 c (pairIdx j).1 + caseWeights8 c (pairIdx j).2)) 0 =
        caseTable c i j := by
    intro c'
    fin_cases c' <;> exact fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hsum : 1 + (∑ a : Fin 4, caseWeights8 c a) =
      1 + caseWeights8 c 0 + caseWeights8 c 1 + caseWeights8 c 2 + caseWeights8 c 3 := by
    rw [Fin.sum_univ_four]; omega
  simpa only [weightBound_def, weightExp_def, pairWeight_def, hsum] using hcheck c i j

/-- Each `caseTable` matrix is symmetric. -/
theorem caseTable_symm (c : Fin 8) (i j : Fin 6) : caseTable c i j = caseTable c j i := by
  rw [← weightBound_caseWeights8, weightBound_symm, weightBound_caseWeights8]

/-- Every entry of `caseTable` is nonnegative. -/
theorem caseTable_nonneg (c : Fin 8) (i j : Fin 6) : 0 ≤ caseTable c i j := by
  rw [← weightBound_caseWeights8]
  exact weightBound_nonneg _ _ _

/-- The 5-column grouping of the 8 cases: Case 1 in column 0, Cases 2–3 in column 1,
Case 4 in column 2, Cases 5–6 in column 3, and Cases 7–8 in column 4. -/
def caseColumn : Fin 8 → Fin 5 :=
  ![0, 1, 1, 2, 3, 3, 4, 4]

/-- Definitional equation for `caseColumn`. -/
theorem caseColumn_def : caseColumn = ![0, 1, 1, 2, 3, 3, 4, 4] :=
  rfl

@[simp, grind =] theorem caseColumn_zero : caseColumn 0 = 0 := rfl
@[simp, grind =] theorem caseColumn_one : caseColumn 1 = 1 := rfl
@[simp, grind =] theorem caseColumn_two : caseColumn 2 = 1 := rfl
@[simp, grind =] theorem caseColumn_three : caseColumn 3 = 2 := rfl
@[simp, grind =] theorem caseColumn_four : caseColumn 4 = 3 := rfl
@[simp, grind =] theorem caseColumn_five : caseColumn 5 = 3 := rfl
@[simp, grind =] theorem caseColumn_six : caseColumn 6 = 4 := rfl
@[simp, grind =] theorem caseColumn_seven : caseColumn 7 = 4 := rfl

/-- Every case belongs to column at most `4`. -/
theorem caseColumn_le_four (c : Fin 8) : caseColumn c ≤ 4 := by
  fin_cases c <;> decide

/-- Column `0` characterizes Case 1. -/
theorem caseColumn_eq_zero_iff (c : Fin 8) : caseColumn c = 0 ↔ c = 0 := by
  fin_cases c <;> decide

/-- Case 2 + Operation 1 shifts `(0,0,0,1)` to Case 1 `(0,0,0,0)`. -/
theorem case2_op1_shift : caseWeights8 1 - ![0, 0, 0, 1] = caseWeights8 0 := by
  ext i; fin_cases i <;> decide

/-- Case 3 + Operation 2 shifts `(0,0,1,1)` to Case 1 `(0,0,0,0)`. -/
theorem case3_op2_shift : caseWeights8 2 - ![0, 0, 1, 1] = caseWeights8 0 := by
  ext i; fin_cases i <;> decide

/-- Case 4 + Operation 1 shifts `(0,1,1,2)` to `(0,1,1,1)`, equivalent to dual Case 2. -/
theorem case4_op1_shift : WeightEquiv (caseWeights8 3 - ![0, 0, 0, 1]) (-caseWeights8 1) := by
  refine ⟨Equiv.swap 0 3, -1, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- Case 4 + Operation 3 shifts `(0,1,1,2)` to Case 2 `(0,0,0,1)`. -/
theorem case4_op3_shift : caseWeights8 3 - ![0, 1, 1, 1] = caseWeights8 1 := by
  ext i; fin_cases i <;> decide

/-- Case 4 + Operation 2 shifts `(0,1,1,2)` to `(0,1,0,1)`, equivalent to Case 3 `(0,0,1,1)`. -/
theorem case4_op2_shift : WeightEquiv (caseWeights8 3 - ![0, 0, 1, 1]) (caseWeights8 2) := by
  refine ⟨Equiv.swap 1 2, 0, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- Case 5 + Operation 1 shifts `(0,0,1,2)` to Case 3 `(0,0,1,1)`. -/
theorem case5_op1_shift : caseWeights8 4 - ![0, 0, 0, 1] = caseWeights8 2 := by
  ext i; fin_cases i <;> decide

/-- Case 5 + Operation 3 shifts `(0,0,1,2)` to `(0,-1,0,1)`, equivalent to Case 4 `(0,1,1,2)`. -/
theorem case5_op3_shift : WeightEquiv (caseWeights8 4 - ![0, 1, 1, 1]) (caseWeights8 3) := by
  refine ⟨Equiv.swap 0 1, 1, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- Case 6 + Operation 1 shifts `(0,1,1,3)` to Case 4 `(0,1,1,2)`. -/
theorem case6_op1_shift : caseWeights8 5 - ![0, 0, 0, 1] = caseWeights8 3 := by
  ext i; fin_cases i <;> decide

/-- Case 6 + Operation 3 shifts `(0,1,1,3)` to `(0,0,0,2)`. -/
theorem case6_op3_shift : caseWeights8 5 - ![0, 1, 1, 1] = ![0, 0, 0, 2] := by
  ext i; fin_cases i <;> decide

/-- The shifted weight `(0,0,0,2)` from Case 6 + Operation 3 dominates Case 2 `(0,0,0,1)`. -/
theorem case6_op3_dominates :
    WeightDominates (caseWeights8 5 - ![0, 1, 1, 1]) (caseWeights8 1) := by
  rw [case6_op3_shift]
  exact weightDominates_minimal_zero_zero_lt rfl rfl (by decide)

/-- Case 7 + Operation 2 shifts `(0,1,2,3)` to Case 4 `(0,1,1,2)`. -/
theorem case7_op2_shift : caseWeights8 6 - ![0, 0, 1, 1] = caseWeights8 3 := by
  ext i; fin_cases i <;> decide

/-- Case 7 + Operation 3 shifts `(0,1,2,3)` to Case 5 `(0,0,1,2)`. -/
theorem case7_op3_shift : caseWeights8 6 - ![0, 1, 1, 1] = caseWeights8 4 := by
  ext i; fin_cases i <;> decide

/-- Case 7 + $\mathrm{Diag}(1, 1, \pi, 1)$ shifts `(0,1,2,3)` to Case 6 `(0,1,1,3)`. -/
theorem case7_diag11p1_shift : caseWeights8 6 - ![0, 0, 1, 0] = caseWeights8 5 := by
  ext i; fin_cases i <;> decide

/-- Case 7 + Operation 1 shifts `(0,1,2,3)` to `(0,1,2,2)`, equivalent to dual Case 5. -/
theorem case7_op1_shift : WeightEquiv (caseWeights8 6 - ![0, 0, 0, 1]) (-caseWeights8 4) := by
  refine ⟨Fin.revPerm, -2, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- Case 8 + Operation 2 shifts `(0,1,2,4)` to Case 6 `(0,1,1,3)`. -/
theorem case8_op2_shift : caseWeights8 7 - ![0, 0, 1, 1] = caseWeights8 5 := by
  ext i; fin_cases i <;> decide

/-- Every operation transition from a nonzero case moves strictly to the left in `caseColumn`. -/
theorem caseTransition_column_lt :
    caseColumn 0 < caseColumn 1 ∧
    caseColumn 0 < caseColumn 2 ∧
    caseColumn 1 < caseColumn 3 ∧
    caseColumn 2 < caseColumn 3 ∧
    caseColumn 2 < caseColumn 4 ∧
    caseColumn 3 < caseColumn 4 ∧
    caseColumn 3 < caseColumn 5 ∧
    caseColumn 1 < caseColumn 5 ∧
    caseColumn 3 < caseColumn 6 ∧
    caseColumn 4 < caseColumn 6 ∧
    caseColumn 5 < caseColumn 6 ∧
    caseColumn 5 < caseColumn 7 := by
  decide

end Papers.arxiv_2309_06220
