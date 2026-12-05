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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normal-Form Representatives and Associative Filter for Characteristic Not 2, 3

This module defines the 13 canonical normal-form families `A1_0`..`A13_0` from
`Theorem \ref{Char0}` (`main.tex`, lines 262–350), their
parameter-domain predicates and rational orbit map, the `Char0Tag` classification predicate, and
the associative filter lemmas used in `Theorem \ref{char0Asso}` (lines 591–718).
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra

section Representatives

variable {F : Type*} [Field F]

/-- Family `A_1(\alpha_1, \alpha_2, \alpha_4, \beta_1)` from `Theorem \ref{Char0}`. -/
def A1_0 (a₁ a₂ a₄ b₁ : F) : StructMatrix F :=
  ⟨a₁, a₂, 1 + a₂, a₄, b₁, -a₁, 1 - a₁, -a₂⟩

/-- Definitional expansion of `A1_0`. -/
theorem A1_0_def (a₁ a₂ a₄ b₁ : F) :
    A1_0 a₁ a₂ a₄ b₁ = ⟨a₁, a₂, 1 + a₂, a₄, b₁, -a₁, 1 - a₁, -a₂⟩ := by rfl

/-- Family `A_2(\alpha_1, \alpha_4, \beta_2)` (`\alpha_4 \neq 0`) from `Theorem \ref{Char0}`. -/
def A2_0 (a₁ a₄ b₂ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, a₄, 1, b₂, 1 - a₁, 0⟩

/-- Definitional expansion of `A2_0`. -/
theorem A2_0_def (a₁ a₄ b₂ : F) :
    A2_0 a₁ a₄ b₂ = ⟨a₁, 0, 0, a₄, 1, b₂, 1 - a₁, 0⟩ := by rfl

/-- Family `A_3(\alpha_1, \alpha_4, \beta_2)` from `Theorem \ref{Char0}`. -/
def A3_0 (a₁ a₄ b₂ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, a₄, 0, b₂, 1 - a₁, 0⟩

/-- Definitional expansion of `A3_0`. -/
theorem A3_0_def (a₁ a₄ b₂ : F) :
    A3_0 a₁ a₄ b₂ = ⟨a₁, 0, 0, a₄, 0, b₂, 1 - a₁, 0⟩ := by rfl

/-- Family `A_4(\beta_1, \beta_2)` from `Theorem \ref{Char0}`. -/
def A4_0 (b₁ b₂ : F) : StructMatrix F :=
  ⟨0, 1, 1, 0, b₁, b₂, 1, -1⟩

/-- Definitional expansion of `A4_0`. -/
theorem A4_0_def (b₁ b₂ : F) :
    A4_0 b₁ b₂ = ⟨0, 1, 1, 0, b₁, b₂, 1, -1⟩ := by rfl

/-- Family `A_5(\alpha_1)` from `Theorem \ref{Char0}`. -/
def A5_0 (a₁ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, 0, 1, 2 * a₁ - 1, 1 - a₁, 0⟩

/-- Definitional expansion of `A5_0`. -/
theorem A5_0_def (a₁ : F) :
    A5_0 a₁ = ⟨a₁, 0, 0, 0, 1, 2 * a₁ - 1, 1 - a₁, 0⟩ := by rfl

/-- Family `A_6(\alpha_1, \alpha_4)` (`\alpha_4 \neq 0`) from `Theorem \ref{Char0}`. -/
def A6_0 (a₁ a₄ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, a₄, 1, 1 - a₁, -a₁, 0⟩

/-- Definitional expansion of `A6_0`. -/
theorem A6_0_def (a₁ a₄ : F) :
    A6_0 a₁ a₄ = ⟨a₁, 0, 0, a₄, 1, 1 - a₁, -a₁, 0⟩ := by rfl

/-- Family `A_7(\alpha_1, \alpha_4)` from `Theorem \ref{Char0}`. -/
def A7_0 (a₁ a₄ : F) : StructMatrix F :=
  ⟨a₁, 0, 0, a₄, 0, 1 - a₁, -a₁, 0⟩

/-- Definitional expansion of `A7_0`. -/
theorem A7_0_def (a₁ a₄ : F) :
    A7_0 a₁ a₄ = ⟨a₁, 0, 0, a₄, 0, 1 - a₁, -a₁, 0⟩ := by rfl

/-- Family `A_8(\beta_1)` from `Theorem \ref{Char0}`. -/
def A8_0 (b₁ : F) : StructMatrix F :=
  ⟨0, 1, 1, 0, b₁, 1, 0, -1⟩

/-- Definitional expansion of `A8_0`. -/
theorem A8_0_def (b₁ : F) :
    A8_0 b₁ = ⟨0, 1, 1, 0, b₁, 1, 0, -1⟩ := by rfl

/-- Normal form `A_9` from `Theorem \ref{Char0}`. -/
def A9_0 : StructMatrix F :=
  ⟨(1 / 3 : F), 0, 0, 0, 1, (2 / 3 : F), (-1 / 3 : F), 0⟩

/-- Definitional expansion of `A9_0`. -/
theorem A9_0_def :
    (A9_0 : StructMatrix F) =
      ⟨(1 / 3 : F), 0, 0, 0, 1, (2 / 3 : F), (-1 / 3 : F), 0⟩ := by rfl

/-- Family `A_{10}(\beta_1)` from `Theorem \ref{Char0}`. -/
def A10_0 (b₁ : F) : StructMatrix F :=
  ⟨0, 1, 1, 1, b₁, 0, 0, -1⟩

/-- Definitional expansion of `A10_0`. -/
theorem A10_0_def (b₁ : F) :
    A10_0 b₁ = ⟨0, 1, 1, 1, b₁, 0, 0, -1⟩ := by rfl

/-- Non-root polynomial condition for `A_{10}(\beta_1)` in `Theorem \ref{Char0}`. -/
def A10_0Cond (b₁ : F) : Prop :=
  ∀ t : F,
    (b₁ * t ^ 3 - 3 * t - 1) * (b₁ * t ^ 2 + b₁ * t + 1) *
      (b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2) ≠ 0

/-- Equivalence characterizing `A10_0Cond`. -/
theorem a10_0Cond_iff (b₁ : F) :
    A10_0Cond b₁ ↔
      ∀ t : F,
        (b₁ * t ^ 3 - 3 * t - 1) * (b₁ * t ^ 2 + b₁ * t + 1) *
          (b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2) ≠ 0 := by
  rfl

/-- Rational orbit parameter `\beta_1'(t)` for `A_{10}(\beta_1)`. -/
def a10_0Transform (b₁ t : F) : F :=
  (b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2) ^ 2 /
    (b₁ * t ^ 2 + b₁ * t + 1) ^ 3

/-- Definitional expansion of `a10_0Transform`. -/
theorem a10_0Transform_def (b₁ t : F) :
    a10_0Transform b₁ t =
      (b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2) ^ 2 /
        (b₁ * t ^ 2 + b₁ * t + 1) ^ 3 := by
  rfl

/-- Family `A_{11}(\beta_1)` from `Theorem \ref{Char0}`. -/
def A11_0 (b₁ : F) : StructMatrix F :=
  ⟨0, 0, 0, 1, b₁, 0, 0, 0⟩

/-- Definitional expansion of `A11_0`. -/
theorem A11_0_def (b₁ : F) :
    A11_0 b₁ = ⟨0, 0, 0, 1, b₁, 0, 0, 0⟩ := by rfl

/-- Domain condition `\beta_1 \neq 0` and `\forall t, \beta_1 - t^3 \neq 0` for `A_{11}`. -/
def A11_0Cond (b₁ : F) : Prop :=
  b₁ ≠ 0 ∧ ∀ t : F, b₁ - t ^ 3 ≠ 0

/-- Equivalence characterizing `A11_0Cond`. -/
theorem a11_0Cond_iff (b₁ : F) :
    A11_0Cond b₁ ↔ b₁ ≠ 0 ∧ ∀ t : F, b₁ - t ^ 3 ≠ 0 := by
  rfl

/-- Family `A_{12}(\beta_1)` from `Theorem \ref{Char0}`. -/
def A12_0 (b₁ : F) : StructMatrix F :=
  ⟨0, 1, 1, 0, b₁, 0, 0, -1⟩

/-- Definitional expansion of `A12_0`. -/
theorem A12_0_def (b₁ : F) :
    A12_0 b₁ = ⟨0, 1, 1, 0, b₁, 0, 0, -1⟩ := by rfl

/-- Normal form `A_{13}` from `Theorem \ref{Char0}`. -/
def A13_0 : StructMatrix F :=
  ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

/-- Definitional expansion of `A13_0`. -/
theorem A13_0_def :
    (A13_0 : StructMatrix F) = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by rfl

/-- Index of the 13 normal-form families in `Theorem \ref{Char0}`. -/
inductive Char0Tag
  | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12 | a13
  deriving DecidableEq

/-- Membership of `B : StructMatrix F` in the `t`-th family of `Theorem \ref{Char0}` together
with its stated parameter domain constraints. -/
def InChar0Family (t : Char0Tag) (B : StructMatrix F) : Prop :=
  match t with
  | .a1 => ∃ a₁ a₂ a₄ b₁, B = A1_0 a₁ a₂ a₄ b₁
  | .a2 => ∃ a₁ a₄ b₂, a₄ ≠ 0 ∧ B = A2_0 a₁ a₄ b₂
  | .a3 => ∃ a₁ a₄ b₂, B = A3_0 a₁ a₄ b₂
  | .a4 => ∃ b₁ b₂, B = A4_0 b₁ b₂
  | .a5 => ∃ a₁, B = A5_0 a₁
  | .a6 => ∃ a₁ a₄, a₄ ≠ 0 ∧ B = A6_0 a₁ a₄
  | .a7 => ∃ a₁ a₄, B = A7_0 a₁ a₄
  | .a8 => ∃ b₁, B = A8_0 b₁
  | .a9 => B = A9_0
  | .a10 => ∃ b₁, A10_0Cond b₁ ∧ B = A10_0 b₁
  | .a11 => ∃ b₁, A11_0Cond b₁ ∧ B = A11_0 b₁
  | .a12 => ∃ b₁, B = A12_0 b₁
  | .a13 => B = A13_0

@[simp] theorem inChar0Family_a1 (B : StructMatrix F) :
    InChar0Family .a1 B ↔ ∃ a₁ a₂ a₄ b₁, B = A1_0 a₁ a₂ a₄ b₁ := by rfl
@[simp] theorem inChar0Family_a2 (B : StructMatrix F) :
    InChar0Family .a2 B ↔ ∃ a₁ a₄ b₂, a₄ ≠ 0 ∧ B = A2_0 a₁ a₄ b₂ := by rfl
@[simp] theorem inChar0Family_a3 (B : StructMatrix F) :
    InChar0Family .a3 B ↔ ∃ a₁ a₄ b₂, B = A3_0 a₁ a₄ b₂ := by rfl
@[simp] theorem inChar0Family_a4 (B : StructMatrix F) :
    InChar0Family .a4 B ↔ ∃ b₁ b₂, B = A4_0 b₁ b₂ := by rfl
@[simp] theorem inChar0Family_a5 (B : StructMatrix F) :
    InChar0Family .a5 B ↔ ∃ a₁, B = A5_0 a₁ := by rfl
@[simp] theorem inChar0Family_a6 (B : StructMatrix F) :
    InChar0Family .a6 B ↔ ∃ a₁ a₄, a₄ ≠ 0 ∧ B = A6_0 a₁ a₄ := by rfl
@[simp] theorem inChar0Family_a7 (B : StructMatrix F) :
    InChar0Family .a7 B ↔ ∃ a₁ a₄, B = A7_0 a₁ a₄ := by rfl
@[simp] theorem inChar0Family_a8 (B : StructMatrix F) :
    InChar0Family .a8 B ↔ ∃ b₁, B = A8_0 b₁ := by rfl
@[simp] theorem inChar0Family_a9 (B : StructMatrix F) :
    InChar0Family .a9 B ↔ B = A9_0 := by rfl
@[simp] theorem inChar0Family_a10 (B : StructMatrix F) :
    InChar0Family .a10 B ↔ ∃ b₁, A10_0Cond b₁ ∧ B = A10_0 b₁ := by rfl
@[simp] theorem inChar0Family_a11 (B : StructMatrix F) :
    InChar0Family .a11 B ↔ ∃ b₁, A11_0Cond b₁ ∧ B = A11_0 b₁ := by rfl
@[simp] theorem inChar0Family_a12 (B : StructMatrix F) :
    InChar0Family .a12 B ↔ ∃ b₁, B = A12_0 b₁ := by rfl
@[simp] theorem inChar0Family_a13 (B : StructMatrix F) :
    InChar0Family .a13 B ↔ B = A13_0 := by rfl

/-- Predicate expressing that `B : StructMatrix F` is one of the 13 normal forms of
`Theorem \ref{Char0}` satisfying its stated domain constraints. -/
def IsChar0NormalForm (B : StructMatrix F) : Prop :=
  (∃ a₁ a₂ a₄ b₁, B = A1_0 a₁ a₂ a₄ b₁) ∨
  (∃ a₁ a₄ b₂, a₄ ≠ 0 ∧ B = A2_0 a₁ a₄ b₂) ∨
  (∃ a₁ a₄ b₂, B = A3_0 a₁ a₄ b₂) ∨
  (∃ b₁ b₂, B = A4_0 b₁ b₂) ∨
  (∃ a₁, B = A5_0 a₁) ∨
  (∃ a₁ a₄, a₄ ≠ 0 ∧ B = A6_0 a₁ a₄) ∨
  (∃ a₁ a₄, B = A7_0 a₁ a₄) ∨
  (∃ b₁, B = A8_0 b₁) ∨
  (B = A9_0) ∨
  (∃ b₁, A10_0Cond b₁ ∧ B = A10_0 b₁) ∨
  (∃ b₁, A11_0Cond b₁ ∧ B = A11_0 b₁) ∨
  (∃ b₁, B = A12_0 b₁) ∨
  (B = A13_0)

/-- Equivalence expanding `IsChar0NormalForm B` via `Char0Tag`. -/
theorem isChar0NormalForm_iff (B : StructMatrix F) :
    IsChar0NormalForm B ↔ ∃ t : Char0Tag, InChar0Family t B := by
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨.a1, h⟩
    · exact ⟨.a2, h⟩
    · exact ⟨.a3, h⟩
    · exact ⟨.a4, h⟩
    · exact ⟨.a5, h⟩
    · exact ⟨.a6, h⟩
    · exact ⟨.a7, h⟩
    · exact ⟨.a8, h⟩
    · exact ⟨.a9, h⟩
    · exact ⟨.a10, h⟩
    · exact ⟨.a11, h⟩
    · exact ⟨.a12, h⟩
    · exact ⟨.a13, h⟩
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
        (Or.inr (Or.inr (Or.inr (Or.inr ht)))))))))))

end Representatives

section AssociativeFilter

variable {F : Type*} [Field F]

theorem not_isAssocMSC_A1_0 [NeZero (2 : F)] (a₁ a₂ a₄ b₁ : F) :
    ¬ IsAssocMSC (A1_0 a₁ a₂ a₄ b₁) := by
  intro h
  rw [A1_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨h1, _, _, _, _, _, _, _, _, h10, h11, _⟩
  dsimp only at h1 h10 h11
  have hb1 : b₁ = 0 := by linear_combination -h1
  have h2a : 2 * (a₁ * a₁) = 0 := by linear_combination h10 - 2 * a₂ * hb1
  have ha1 : a₁ = 0 := by
    rcases mul_eq_zero.mp h2a with h2 | hsq
    · exact absurd h2 (NeZero.ne (2 : F))
    · exact mul_self_eq_zero.mp hsq
  rw [hb1, ha1] at h11
  have hzero : (1 : F) = 0 := by linear_combination h11
  exact one_ne_zero hzero

theorem not_isAssocMSC_A2_0 (a₁ a₄ b₂ : F) (ha₄ : a₄ ≠ 0) :
    ¬ IsAssocMSC (A2_0 a₁ a₄ b₂) := by
  intro h
  rw [A2_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, h2, _⟩
  dsimp only at h2
  apply ha₄
  linear_combination -h2

theorem isAssocMSC_A3_0_iff [NeZero (2 : F)] (a₁ a₄ b₂ : F) :
    IsAssocMSC (A3_0 a₁ a₄ b₂) ↔
      (a₁ = 1 ∧ a₄ = 0 ∧ b₂ = 0) ∨ (a₁ = 1 ∧ a₄ = 0 ∧ b₂ = 1) ∨
        (a₁ = (2⁻¹ : F) ∧ a₄ = 0 ∧ b₂ = 0) ∨ (a₁ = (2⁻¹ : F) ∧ b₂ = (2⁻¹ : F)) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  rw [A3_0_def, isAssocMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨_, _, _, h4, _, _, h7, _, _, h10, h11, _⟩
    have ha1_eq : (a₁ - 1) * (2 * a₁ - 1) = 0 := by linear_combination h11
    have hb2_eq : b₂ * (b₂ - a₁) = 0 := by linear_combination h10
    rcases mul_eq_zero.mp ha1_eq with ha1 | ha1
    · have ha1' : a₁ = 1 := sub_eq_zero.mp ha1
      subst ha1'
      have ha4 : a₄ = 0 := by linear_combination h7
      rcases mul_eq_zero.mp hb2_eq with hb2 | hb2
      · exact Or.inl ⟨rfl, ha4, hb2⟩
      · exact Or.inr (Or.inl ⟨rfl, ha4, sub_eq_zero.mp hb2⟩)
    · have ha1' : a₁ = 2⁻¹ := by
        apply mul_left_cancel₀ h2
        linear_combination ha1 - h2inv
      subst ha1'
      rcases mul_eq_zero.mp hb2_eq with hb2 | hb2
      · subst hb2
        have ha4 : a₄ = 0 := by linear_combination 2 * h4 - a₄ * h2inv
        exact Or.inr (Or.inr (Or.inl ⟨rfl, ha4, rfl⟩))
      · have hb2' : b₂ = 2⁻¹ := sub_eq_zero.mp hb2
        exact Or.inr (Or.inr (Or.inr ⟨rfl, hb2'⟩))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring, by ring⟩
    · refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring, by ring⟩
    · refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, ?_, by ring⟩
      linear_combination -(1 - (2⁻¹ : F)) * h2inv
    · refine ⟨by ring, by ring, by ring, by ring, by ring, ?_, ?_, by ring,
        by ring, by ring, ?_, by ring⟩
      · linear_combination a₄ * h2inv
      · linear_combination a₄ * h2inv
      · linear_combination -(1 - (2⁻¹ : F)) * h2inv

theorem not_isAssocMSC_A4_0 [NeZero (2 : F)] (b₁ b₂ : F) :
    ¬ IsAssocMSC (A4_0 b₁ b₂) := by
  intro h
  rw [A4_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, h4, _⟩
  dsimp only at h4
  apply NeZero.ne (2 : F)
  linear_combination -h4

theorem not_isAssocMSC_A5_0 (a₁ : F) :
    ¬ IsAssocMSC (A5_0 a₁) := by
  intro h
  rw [A5_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩
  dsimp only at h9 h10
  have h1 : 3 * a₁ - 2 = 0 := by linear_combination h9
  have hprod : (2 * a₁ - 1) * (a₁ - 1) = 0 := by linear_combination h10
  rcases mul_eq_zero.mp hprod with hlin | hlin
  · have hneg1 : (1 : F) = 0 := by linear_combination -2 * h1 + 3 * hlin
    exact one_ne_zero hneg1
  · have hneg1 : (1 : F) = 0 := by linear_combination h1 - 3 * hlin
    exact one_ne_zero hneg1

theorem not_isAssocMSC_A6_0 (a₁ a₄ : F) (ha₄ : a₄ ≠ 0) :
    ¬ IsAssocMSC (A6_0 a₁ a₄) := by
  intro h
  rw [A6_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, h2, _⟩
  dsimp only at h2
  apply ha₄
  linear_combination -h2

theorem not_isAssocMSC_A7_0 [NeZero (2 : F)] (a₁ a₄ : F) :
    ¬ IsAssocMSC (A7_0 a₁ a₄) := by
  intro h
  rw [A7_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h10, h11, _⟩
  dsimp only at h10 h11
  have h2a : 2 * (a₁ * a₁) = 0 := by linear_combination h11
  have ha1 : a₁ = 0 := by
    rcases mul_eq_zero.mp h2a with h2 | hsq
    · exact absurd h2 (NeZero.ne (2 : F))
    · exact mul_self_eq_zero.mp hsq
  have h1 : (1 : F) = 0 := by linear_combination h10 + (3 - 2 * a₁) * ha1
  exact one_ne_zero h1

theorem not_isAssocMSC_A8_0 [NeZero (2 : F)] (b₁ : F) :
    ¬ IsAssocMSC (A8_0 b₁) := by
  intro h
  rw [A8_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, h4, _⟩
  dsimp only at h4
  apply NeZero.ne (2 : F)
  linear_combination -h4

theorem not_isAssocMSC_A9_0 [NeZero (3 : F)] :
    ¬ IsAssocMSC (A9_0 : StructMatrix F) := by
  intro h
  rw [A9_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, h9, _⟩
  dsimp only at h9
  have h3 : (3 : F) ≠ 0 := NeZero.ne (3 : F)
  have h23 : (2 / 3 - (-1 / 3 : F)) = 1 := by field_simp [h3]; ring
  have h1 : (1 : F) = 0 := by linear_combination h9 - h23
  exact one_ne_zero h1

theorem not_isAssocMSC_A10_0 [NeZero (2 : F)] (b₁ : F) :
    ¬ IsAssocMSC (A10_0 b₁) := by
  intro h
  rw [A10_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, _, _, _, h7, _⟩
  dsimp only at h7
  apply NeZero.ne (2 : F)
  linear_combination -h7

theorem not_isAssocMSC_A11_0 (b₁ : F) (hb₁ : b₁ ≠ 0) :
    ¬ IsAssocMSC (A11_0 b₁) := by
  intro h
  rw [A11_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, h2, _⟩
  dsimp only at h2
  apply hb₁
  linear_combination -h2

theorem not_isAssocMSC_A12_0 [NeZero (2 : F)] (b₁ : F) :
    ¬ IsAssocMSC (A12_0 b₁) := by
  intro h
  rw [A12_0_def, isAssocMSC_iff_poly] at h
  rcases h with ⟨_, _, _, h4, _⟩
  dsimp only at h4
  apply NeZero.ne (2 : F)
  linear_combination -h4

theorem isAssocMSC_A13_0 : IsAssocMSC (A13_0 : StructMatrix F) := by
  rw [A13_0_def, isAssocMSC_iff_poly]
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring⟩

end AssociativeFilter

end Papers.arxiv_2307_09927
