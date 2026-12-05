module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. S. Rakhimov, "Complete classification of
   two-dimensional associative and diassociative algebras over any basic field",
   arXiv:2307.09927v1, https://arxiv.org/abs/2307.09927v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Papers.arxiv_2307_09927.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normal-Form Representatives and Associative Filter for Characteristic 2

This module defines the 14 canonical normal-form families `A1_2`..`A12_2` from
`Theorem \ref{Char2}` (`main.tex`, lines 351–467), their
parameter-domain predicates and rational orbit map, the `Char2Tag` classification predicate, and
the associative filter lemmas used in `Theorem \ref{char2Asso}` (lines 721–862).
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra

section Representatives

variable {F : Type*} [Field F]

/-- Family `A_{1,2}(\alpha_1, \alpha_2, \alpha_4, \beta_1)` from `Theorem \ref{Char2}`. -/
def A1_2 (a₁ a₂ a₄ b₁ : F) : StructMatrix F :=
  ⟨a₁, a₂, 1 + a₂, a₄, b₁, a₁, 1 + a₁, a₂⟩

/-- Definitional expansion of `A1_2`. -/
theorem A1_2_def (a₁ a₂ a₄ b₁ : F) :
    A1_2 a₁ a₂ a₄ b₁ = ⟨a₁, a₂, 1 + a₂, a₄, b₁, a₁, 1 + a₁, a₂⟩ := by rfl

/-- Family `A_{2,2}(\alpha_1, \alpha_4, \beta_2)` (`\alpha_4 \neq 0`, or bullet
`A_{2,2}(\alpha_1, 0, 1)`) from `Theorem \ref{Char2}`. -/
def A2_2 (a₁ a₄ b₂ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, a₄, 1, b₂, 1 + a₁, 0⟩

/-- Definitional expansion of `A2_2`. -/
theorem A2_2_def (a₁ a₄ b₂ : F) :
    A2_2 a₁ a₄ b₂ = ⟨a₁, 0, 0, a₄, 1, b₂, 1 + a₁, 0⟩ := by rfl

/-- Family `A_{3,2}(\alpha_1, \alpha_4, \beta_2)` from `Theorem \ref{Char2}`. -/
def A3_2 (a₁ a₄ b₂ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, a₄, 0, b₂, 1 + a₁, 0⟩

/-- Definitional expansion of `A3_2`. -/
theorem A3_2_def (a₁ a₄ b₂ : F) :
    A3_2 a₁ a₄ b₂ = ⟨a₁, 0, 0, a₄, 0, b₂, 1 + a₁, 0⟩ := by rfl

/-- Family `A_{4,2}(\alpha_1, \beta_1, \beta_2)` from `Theorem \ref{Char2}`. -/
def A4_2 (a₁ b₁ b₂ : F) : StructMatrix F :=
  ⟨a₁, 1, 1, 0, b₁, b₂, 1 + a₁, 1⟩

/-- Definitional expansion of `A4_2`. -/
theorem A4_2_def (a₁ b₁ b₂ : F) :
    A4_2 a₁ b₁ b₂ = ⟨a₁, 1, 1, 0, b₁, b₂, 1 + a₁, 1⟩ := by rfl

/-- Family `A_{5,2}(\alpha_1, \alpha_4)` (`\alpha_4 \neq 0`, or bullet `A_{5,2}(1, 0)`) from
`Theorem \ref{Char2}`. -/
def A5_2 (a₁ a₄ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, a₄, 1, 1 + a₁, a₁, 0⟩

/-- Definitional expansion of `A5_2`. -/
theorem A5_2_def (a₁ a₄ : F) :
    A5_2 a₁ a₄ = ⟨a₁, 0, 0, a₄, 1, 1 + a₁, a₁, 0⟩ := by rfl

/-- Explicit entries of `A_{5,2}(1, 0)` over a characteristic-2 field. -/
theorem A5_2_one_zero [CharP F 2] :
    (A5_2 1 0 : StructMatrix F) = ⟨1, 0, 0, 0, 1, 0, 1, 0⟩ := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [A5_2_def]
  have h11 : (1 + 1 : F) = 0 := by linear_combination h2
  rw [h11]

/-- Family `A_{6,2}(\alpha_1, \alpha_4)` from `Theorem \ref{Char2}`. -/
def A6_2 (a₁ a₄ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, a₄, 0, 1 + a₁, a₁, 0⟩

/-- Definitional expansion of `A6_2`. -/
theorem A6_2_def (a₁ a₄ : F) :
    A6_2 a₁ a₄ = ⟨a₁, 0, 0, a₄, 0, 1 + a₁, a₁, 0⟩ := by rfl

/-- Family `A_{7,2}(\alpha_1, \beta_1)` from `Theorem \ref{Char2}`. -/
def A7_2 (a₁ b₁ : F) : StructMatrix F :=
  ⟨a₁, 1, 1, 0, b₁, 1 + a₁, a₁, 1⟩

/-- Definitional expansion of `A7_2`. -/
theorem A7_2_def (a₁ b₁ : F) :
    A7_2 a₁ b₁ = ⟨a₁, 1, 1, 0, b₁, 1 + a₁, a₁, 1⟩ := by rfl

/-- Family `A_{8,2}(\beta_1)` from `Theorem \ref{Char2}`. -/
def A8_2 (b₁ : F) : StructMatrix F :=
  ⟨0, 1, 1, 1, b₁, 0, 0, 1⟩

/-- Definitional expansion of `A8_2`. -/
theorem A8_2_def (b₁ : F) :
    A8_2 b₁ = ⟨0, 1, 1, 1, b₁, 0, 0, 1⟩ := by rfl

/-- Non-root parameter condition for `A_{8,2}(\beta_1)`. -/
def A8_2Cond (b₁ : F) : Prop :=
  ∀ t : F, (b₁ * t ^ 3 + t + 1) * (b₁ * t ^ 2 + b₁ * t + 1) ≠ 0

/-- Equivalence characterizing `A8_2Cond`. -/
theorem a8_2Cond_iff (b₁ : F) :
    A8_2Cond b₁ ↔ ∀ t : F, (b₁ * t ^ 3 + t + 1) * (b₁ * t ^ 2 + b₁ * t + 1) ≠ 0 := by
  rfl

/-- Rational orbit parameter `\beta_1'(t)` for `A_{8,2}(\beta_1)`. -/
def a8_2Transform (b₁ t : F) : F :=
  (b₁ ^ 2 * t ^ 3 + b₁ * t + b₁) ^ 2 / (b₁ * t ^ 2 + b₁ * t + 1) ^ 3

/-- Definitional expansion of `a8_2Transform`. -/
theorem a8_2Transform_def (b₁ t : F) :
    a8_2Transform b₁ t =
      (b₁ ^ 2 * t ^ 3 + b₁ * t + b₁) ^ 2 / (b₁ * t ^ 2 + b₁ * t + 1) ^ 3 := by
  rfl

/-- Family `A_{9,2}(\beta_1)` from `Theorem \ref{Char2}`. -/
def A9_2 (b₁ : F) : StructMatrix F :=
  ⟨0, 0, 0, 1, b₁, 0, 0, 0⟩

/-- Definitional expansion of `A9_2`. -/
theorem A9_2_def (b₁ : F) :
    A9_2 b₁ = ⟨0, 0, 0, 1, b₁, 0, 0, 0⟩ := by rfl

/-- Non-root parameter condition `\forall t, \beta_1 + t^3 \neq 0` for `A_{9,2}(\beta_1)`. -/
def A9_2Cond (b₁ : F) : Prop :=
  ∀ t : F, b₁ + t ^ 3 ≠ 0

/-- Equivalence characterizing `A9_2Cond`. -/
theorem a9_2Cond_iff (b₁ : F) :
    A9_2Cond b₁ ↔ ∀ t : F, b₁ + t ^ 3 ≠ 0 := by
  rfl

/-- Family `A_{10,2}(\beta_1)` from `Theorem \ref{Char2}`. -/
def A10_2 (b₁ : F) : StructMatrix F :=
  ⟨1, 1, 1, 0, b₁, 1, 1, 1⟩

/-- Definitional expansion of `A10_2`. -/
theorem A10_2_def (b₁ : F) :
    A10_2 b₁ = ⟨1, 1, 1, 0, b₁, 1, 1, 1⟩ := by rfl

/-- Family `A_{11,2}(\beta_1)` from `Theorem \ref{Char2}`. -/
def A11_2 (b₁ : F) : StructMatrix F :=
  ⟨0, 1, 1, 0, b₁, 0, 0, 1⟩

/-- Definitional expansion of `A11_2`. -/
theorem A11_2_def (b₁ : F) :
    A11_2 b₁ = ⟨0, 1, 1, 0, b₁, 0, 0, 1⟩ := by rfl

/-- Normal form `A_{12,2}` from `Theorem \ref{Char2}`. -/
def A12_2 : StructMatrix F :=
  ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

/-- Definitional expansion of `A12_2`. -/
theorem A12_2_def :
    (A12_2 : StructMatrix F) = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by rfl

/-- Index of the 14 normal-form classes in `Theorem \ref{Char2}`. -/
inductive Char2Tag
  | a1 | a2 | a2_01 | a3 | a4 | a5 | a5_10 | a6 | a7 | a8 | a9 | a10 | a11 | a12
  deriving DecidableEq

/-- Membership of `B : StructMatrix F` in the `t`-th class of `Theorem \ref{Char2}` together
with its stated parameter domain constraints. -/
def InChar2Family (t : Char2Tag) (B : StructMatrix F) : Prop :=
  match t with
  | .a1 => ∃ a₁ a₂ a₄ b₁, B = A1_2 a₁ a₂ a₄ b₁
  | .a2 => ∃ a₁ a₄ b₂, a₄ ≠ 0 ∧ B = A2_2 a₁ a₄ b₂
  | .a2_01 => ∃ a₁, B = A2_2 a₁ 0 1
  | .a3 => ∃ a₁ a₄ b₂, B = A3_2 a₁ a₄ b₂
  | .a4 => ∃ a₁ b₁ b₂, B = A4_2 a₁ b₁ b₂
  | .a5 => ∃ a₁ a₄, a₄ ≠ 0 ∧ B = A5_2 a₁ a₄
  | .a5_10 => B = A5_2 1 0
  | .a6 => ∃ a₁ a₄, B = A6_2 a₁ a₄
  | .a7 => ∃ a₁ b₁, B = A7_2 a₁ b₁
  | .a8 => ∃ b₁, A8_2Cond b₁ ∧ B = A8_2 b₁
  | .a9 => ∃ b₁, A9_2Cond b₁ ∧ B = A9_2 b₁
  | .a10 => ∃ b₁, B = A10_2 b₁
  | .a11 => ∃ b₁, B = A11_2 b₁
  | .a12 => B = A12_2

@[simp] theorem inChar2Family_a1 (B : StructMatrix F) :
    InChar2Family .a1 B ↔ ∃ a₁ a₂ a₄ b₁, B = A1_2 a₁ a₂ a₄ b₁ := by rfl
@[simp] theorem inChar2Family_a2 (B : StructMatrix F) :
    InChar2Family .a2 B ↔ ∃ a₁ a₄ b₂, a₄ ≠ 0 ∧ B = A2_2 a₁ a₄ b₂ := by rfl
@[simp] theorem inChar2Family_a2_01 (B : StructMatrix F) :
    InChar2Family .a2_01 B ↔ ∃ a₁, B = A2_2 a₁ 0 1 := by rfl
@[simp] theorem inChar2Family_a3 (B : StructMatrix F) :
    InChar2Family .a3 B ↔ ∃ a₁ a₄ b₂, B = A3_2 a₁ a₄ b₂ := by rfl
@[simp] theorem inChar2Family_a4 (B : StructMatrix F) :
    InChar2Family .a4 B ↔ ∃ a₁ b₁ b₂, B = A4_2 a₁ b₁ b₂ := by rfl
@[simp] theorem inChar2Family_a5 (B : StructMatrix F) :
    InChar2Family .a5 B ↔ ∃ a₁ a₄, a₄ ≠ 0 ∧ B = A5_2 a₁ a₄ := by rfl
@[simp] theorem inChar2Family_a5_10 (B : StructMatrix F) :
    InChar2Family .a5_10 B ↔ B = A5_2 1 0 := by rfl
@[simp] theorem inChar2Family_a6 (B : StructMatrix F) :
    InChar2Family .a6 B ↔ ∃ a₁ a₄, B = A6_2 a₁ a₄ := by rfl
@[simp] theorem inChar2Family_a7 (B : StructMatrix F) :
    InChar2Family .a7 B ↔ ∃ a₁ b₁, B = A7_2 a₁ b₁ := by rfl
@[simp] theorem inChar2Family_a8 (B : StructMatrix F) :
    InChar2Family .a8 B ↔ ∃ b₁, A8_2Cond b₁ ∧ B = A8_2 b₁ := by rfl
@[simp] theorem inChar2Family_a9 (B : StructMatrix F) :
    InChar2Family .a9 B ↔ ∃ b₁, A9_2Cond b₁ ∧ B = A9_2 b₁ := by rfl
@[simp] theorem inChar2Family_a10 (B : StructMatrix F) :
    InChar2Family .a10 B ↔ ∃ b₁, B = A10_2 b₁ := by rfl
@[simp] theorem inChar2Family_a11 (B : StructMatrix F) :
    InChar2Family .a11 B ↔ ∃ b₁, B = A11_2 b₁ := by rfl
@[simp] theorem inChar2Family_a12 (B : StructMatrix F) :
    InChar2Family .a12 B ↔ B = A12_2 := by rfl

/-- Predicate expressing that `B : StructMatrix F` is one of the 14 normal forms of
`Theorem \ref{Char2}` satisfying its stated domain constraints. -/
def IsChar2NormalForm (B : StructMatrix F) : Prop :=
  (∃ a₁ a₂ a₄ b₁, B = A1_2 a₁ a₂ a₄ b₁) ∨
  (∃ a₁ a₄ b₂, a₄ ≠ 0 ∧ B = A2_2 a₁ a₄ b₂) ∨
  (∃ a₁, B = A2_2 a₁ 0 1) ∨
  (∃ a₁ a₄ b₂, B = A3_2 a₁ a₄ b₂) ∨
  (∃ a₁ b₁ b₂, B = A4_2 a₁ b₁ b₂) ∨
  (∃ a₁ a₄, a₄ ≠ 0 ∧ B = A5_2 a₁ a₄) ∨
  (B = A5_2 1 0) ∨
  (∃ a₁ a₄, B = A6_2 a₁ a₄) ∨
  (∃ a₁ b₁, B = A7_2 a₁ b₁) ∨
  (∃ b₁, A8_2Cond b₁ ∧ B = A8_2 b₁) ∨
  (∃ b₁, A9_2Cond b₁ ∧ B = A9_2 b₁) ∨
  (∃ b₁, B = A10_2 b₁) ∨
  (∃ b₁, B = A11_2 b₁) ∨
  (B = A12_2)

/-- Equivalence expanding `IsChar2NormalForm B` via `Char2Tag`. -/
theorem isChar2NormalForm_iff (B : StructMatrix F) :
    IsChar2NormalForm B ↔ ∃ t : Char2Tag, InChar2Family t B := by
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨.a1, h⟩
    · exact ⟨.a2, h⟩
    · exact ⟨.a2_01, h⟩
    · exact ⟨.a3, h⟩
    · exact ⟨.a4, h⟩
    · exact ⟨.a5, h⟩
    · exact ⟨.a5_10, h⟩
    · exact ⟨.a6, h⟩
    · exact ⟨.a7, h⟩
    · exact ⟨.a8, h⟩
    · exact ⟨.a9, h⟩
    · exact ⟨.a10, h⟩
    · exact ⟨.a11, h⟩
    · exact ⟨.a12, h⟩
  · rintro ⟨t, ht⟩
    cases t
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ht)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ht))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ht)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht))))))))))))

end Representatives

section AssociativeFilter

variable {F : Type*} [Field F] [CharP F 2]

private theorem two_eq_zero : (2 : F) = 0 := by
  simpa using CharP.cast_eq_zero F 2

omit [CharP F 2] in
theorem not_isAssocMSC_A1_2 (a₁ a₂ a₄ b₁ : F) :
    ¬ IsAssocMSC (A1_2 a₁ a₂ a₄ b₁) := by
  intro h
  rw [A1_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, h3, _, _, _, h7, h8, _⟩
  dsimp only at h3 h7 h8
  have ha4 : a₄ = 0 := by linear_combination -h8
  have ha2 : a₂ = 0 := by linear_combination -h3
  rw [ha4, ha2] at h7
  have h1 : (1 : F) = 0 := by linear_combination -h7
  exact one_ne_zero h1

omit [CharP F 2] in
theorem not_isAssocMSC_A2_2_ne (a₁ a₄ b₂ : F) (ha₄ : a₄ ≠ 0) :
    ¬ IsAssocMSC (A2_2 a₁ a₄ b₂) := by
  intro h
  rw [A2_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, h2, _⟩
  dsimp only at h2
  apply ha₄
  linear_combination -h2

omit [CharP F 2] in
theorem not_isAssocMSC_A2_2_01 (a₁ : F) :
    ¬ IsAssocMSC (A2_2 a₁ 0 1) := by
  intro h
  rw [A2_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩
  dsimp only at h9 h10
  have ha1 : a₁ = 0 := by linear_combination -h9
  have h1 : (1 : F) = 0 := by linear_combination h10 + ha1
  exact one_ne_zero h1

theorem isAssocMSC_A3_2_iff (a₁ a₄ b₂ : F) :
    IsAssocMSC (A3_2 a₁ a₄ b₂) ↔ a₁ = 1 ∧ a₄ = 0 ∧ (b₂ = 0 ∨ b₂ = 1) := by
  have h2 := two_eq_zero (F := F)
  have h11' : (1 + 1 : F) = 0 := by linear_combination h2
  rw [A3_2_def, isAssocMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨_, _, _, _, _, _, h7, _, _, h10, h11, _⟩
    have ha4 : a₄ = 0 := by linear_combination -h7
    have ha1 : a₁ = 1 := by linear_combination h11 - h2
    subst ha1
    have hb2_eq : b₂ * (b₂ - 1) = 0 := by linear_combination h10
    rcases mul_eq_zero.mp hb2_eq with hb2 | hb2
    · exact ⟨rfl, ha4, Or.inl hb2⟩
    · exact ⟨rfl, ha4, Or.inr (sub_eq_zero.mp hb2)⟩
  · rintro ⟨rfl, rfl, rfl | rfl⟩ <;> simp only [h11'] <;>
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring, by ring⟩

theorem isAssocMSC_A4_2_iff (a₁ b₁ b₂ : F) :
    IsAssocMSC (A4_2 a₁ b₁ b₂) ↔ a₁ = 1 ∧ b₂ = 0 := by
  have h2 := two_eq_zero (F := F)
  have h11' : (1 + 1 : F) = 0 := by linear_combination h2
  rw [A4_2_def, isAssocMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨_, h2', h3, _⟩
    have hb2 : b₂ = 0 := by linear_combination h2'
    have ha1 : a₁ = 1 := by linear_combination -h3 + hb2 - h2
    exact ⟨ha1, hb2⟩
  · rintro ⟨rfl, rfl⟩
    simp only [h11']
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring⟩

omit [CharP F 2] in
theorem not_isAssocMSC_A5_2_ne (a₁ a₄ : F) (ha₄ : a₄ ≠ 0) :
    ¬ IsAssocMSC (A5_2 a₁ a₄) := by
  intro h
  rw [A5_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, h2, _⟩
  dsimp only at h2
  apply ha₄
  linear_combination -h2

omit [CharP F 2] in
theorem not_isAssocMSC_A5_2_10 :
    ¬ IsAssocMSC (A5_2 (1 : F) 0) := by
  intro h
  rw [A5_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, h9, _⟩
  dsimp only at h9
  have h1 : (1 : F) = 0 := by linear_combination h9
  exact one_ne_zero h1

theorem isAssocMSC_A6_2_iff (a₁ a₄ : F) :
    IsAssocMSC (A6_2 a₁ a₄) ↔ a₁ = 1 ∧ a₄ = 0 := by
  have h2 := two_eq_zero (F := F)
  have h11' : (1 + 1 : F) = 0 := by linear_combination h2
  rw [A6_2_def, isAssocMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨_, _, _, _, _, h6, _, _, _, h10, _⟩
    have ha4 : a₄ = 0 := by linear_combination h6
    have ha1 : a₁ = 1 := by linear_combination h10 - h2
    exact ⟨ha1, ha4⟩
  · rintro ⟨rfl, rfl⟩
    simp only [h11']
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring⟩

omit [CharP F 2] in
theorem not_isAssocMSC_A7_2 (a₁ b₁ : F) :
    ¬ IsAssocMSC (A7_2 a₁ b₁) := by
  intro h
  rw [A7_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, h2, _, _, h5, _⟩
  dsimp only at h2 h5
  have h1 : (1 : F) = 0 := by linear_combination h2 - h5
  exact one_ne_zero h1

theorem not_isAssocMSC_A8_2 (b₁ : F) (hc : A8_2Cond b₁) :
    ¬ IsAssocMSC (A8_2 b₁) := by
  intro h
  rw [A8_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, _, h5, _⟩
  dsimp only at h5
  have hb1 : b₁ = 0 := by linear_combination -h5
  apply hc 1
  rw [hb1]
  have h2 := two_eq_zero (F := F)
  have hz : (0 * (1 : F) ^ 3 + 1 + 1) = 0 := by linear_combination h2
  rw [hz, zero_mul]

omit [CharP F 2] in
theorem not_isAssocMSC_A9_2 (b₁ : F) (hc : A9_2Cond b₁) :
    ¬ IsAssocMSC (A9_2 b₁) := by
  intro h
  rw [A9_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, h2, _⟩
  dsimp only at h2
  apply hc 0
  linear_combination -h2

omit [CharP F 2] in
theorem not_isAssocMSC_A10_2 (b₁ : F) :
    ¬ IsAssocMSC (A10_2 b₁) := by
  intro h
  rw [A10_2_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, h2, _⟩
  dsimp only at h2
  have h1 : (1 : F) = 0 := by linear_combination h2
  exact one_ne_zero h1

omit [CharP F 2] in
theorem isAssocMSC_A11_2 (b₁ : F) :
    IsAssocMSC (A11_2 b₁) := by
  rw [A11_2_def, isAssocMSC_iff_poly]
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring⟩

omit [CharP F 2] in
theorem isAssocMSC_A12_2 :
    IsAssocMSC (A12_2 : StructMatrix F) := by
  rw [A12_2_def, isAssocMSC_iff_poly]
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring⟩

end AssociativeFilter

end Papers.arxiv_2307_09927
