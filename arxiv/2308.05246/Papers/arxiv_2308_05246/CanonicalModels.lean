module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2308_05246.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Canonical Algebra Models, Subgroups, Orbit Representatives, and `GF(4)`

Canonical structure-constants matrices, characteristic helpers, automorphism subgroup predicates,
bilinear-form orbit families, and the finite field `GF4` for `arXiv:2308.05246`.

## Main declarations

- Canonical structure-constants matrices (`algA3_100` through `algA13_3`) and entry API lemmas.
- Subgroup predicates `isInG1`–`isInG8`, `isInAutA4_2`, `isInAutA11_2`.
- Canonical bilinear-form orbit types `G1Form`, `G6ZeroForm`, `G2Form`, `G3Form`, `G4Form`,
  `G6Form`, `G7Form`, `G8Form`, `A42Form` with `.toMatrix`, `.SameOrbit`, and determinant lemmas.
- Explicit finite field carrier `GF4` with generator `gf4Root`.

## Source correspondence

- `main.tex` Sections 2–3 (`Char0`, `Char2`, `Char3`, `AutChar0`,
  `AutChar2`, `AutChar3`, `G₁`–`G₈`, `L1`–`L3`).
-/

public section

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Canonical associative structure matrices and characteristic helpers -/

section CanonicalMatrices

/-- Canonical structure matrix `A_3(1, 0, 0)`. -/
def algA3_100 (F : Type*) [Zero F] [One F] : StructMatrix F := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
/-- Canonical structure matrix `A_3(1, 0, 1)`. -/
def algA3_101 (F : Type*) [Zero F] [One F] : StructMatrix F := ⟨1, 0, 0, 0, 0, 1, 0, 0⟩
/-- Canonical structure matrix `A_3(1/2, 0, 0)` (in `Char ≠ 2`). -/
def algA3_half00 (F : Type*) [Field F] : StructMatrix F := ⟨2⁻¹, 0, 0, 0, 0, 0, 2⁻¹, 0⟩
/-- Canonical structure matrix `A_3(1/2, α₄, 1/2)` (in `Char ≠ 2`). -/
def algA3_half_a4_half {F : Type*} [Field F] (α₄ : F) : StructMatrix F :=
  ⟨2⁻¹, 0, 0, α₄, 0, 2⁻¹, 2⁻¹, 0⟩
/-- Canonical structure matrix `A_{13}` (`e₁^2 = e₂`). -/
def algA13 (F : Type*) [Zero F] [One F] : StructMatrix F := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
/-- Canonical characteristic-2 structure matrix `A_{3,2}(1, 0, 0)`. -/
abbrev algA3_2_100 (F : Type*) [Zero F] [One F] : StructMatrix F := algA3_100 F
/-- Canonical characteristic-2 structure matrix `A_{3,2}(1, 0, 1)`. -/
abbrev algA3_2_101 (F : Type*) [Zero F] [One F] : StructMatrix F := algA3_101 F
/-- Canonical characteristic-2 structure matrix `A_{4,2}(1, β₁, 0)`. -/
def algA4_2 {F : Type*} [Zero F] [One F] (β₁ : F) : StructMatrix F := ⟨1, 1, 1, 0, β₁, 0, 0, 1⟩
/-- Canonical characteristic-2 structure matrix `A_{6,2}(1, 0)`. -/
def algA6_2 (F : Type*) [Zero F] [One F] : StructMatrix F := ⟨1, 0, 0, 0, 0, 0, 1, 0⟩
/-- Canonical characteristic-2 structure matrix `A_{11,2}(β₁)`. -/
def algA11_2 {F : Type*} [Zero F] [One F] (β₁ : F) : StructMatrix F := ⟨0, 1, 1, 0, β₁, 0, 0, 1⟩
/-- Canonical characteristic-2 structure matrix `A_{12,2}`. -/
abbrev algA12_2 (F : Type*) [Zero F] [One F] : StructMatrix F := algA13 F
/-- Canonical characteristic-3 structure matrix `A_{3,3}(1, 0, 0)`. -/
abbrev algA3_3_100 (F : Type*) [Zero F] [One F] : StructMatrix F := algA3_100 F
/-- Canonical characteristic-3 structure matrix `A_{3,3}(1, 0, 1)`. -/
abbrev algA3_3_101 (F : Type*) [Zero F] [One F] : StructMatrix F := algA3_101 F
/-- Canonical characteristic-3 structure matrix `A_{3,3}(2, 0, 0)`. -/
def algA3_3_200 (F : Type*) [Field F] : StructMatrix F := ⟨2, 0, 0, 0, 0, 0, 2, 0⟩
/-- Canonical characteristic-3 structure matrix `A_{3,3}(2, α₄, 2)`. -/
def algA3_3_2a42 {F : Type*} [Field F] (α₄ : F) : StructMatrix F := ⟨2, 0, 0, α₄, 0, 2, 2, 0⟩
/-- Canonical characteristic-3 structure matrix `A_{13,3}`. -/
abbrev algA13_3 (F : Type*) [Zero F] [One F] : StructMatrix F := algA13 F

theorem algA3_100_def (F : Type*) [Zero F] [One F] :
    algA3_100 F = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := by rfl
theorem algA3_101_def (F : Type*) [Zero F] [One F] :
    algA3_101 F = ⟨1, 0, 0, 0, 0, 1, 0, 0⟩ := by rfl
theorem algA3_half00_def (F : Type*) [Field F] :
    algA3_half00 F = ⟨2⁻¹, 0, 0, 0, 0, 0, 2⁻¹, 0⟩ := by rfl
theorem algA3_half_a4_half_def {F : Type*} [Field F] (α₄ : F) :
    algA3_half_a4_half α₄ = ⟨2⁻¹, 0, 0, α₄, 0, 2⁻¹, 2⁻¹, 0⟩ := by rfl
theorem algA13_def (F : Type*) [Zero F] [One F] :
    algA13 F = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by rfl
theorem algA4_2_def {F : Type*} [Zero F] [One F] (β₁ : F) :
    algA4_2 β₁ = ⟨1, 1, 1, 0, β₁, 0, 0, 1⟩ := by rfl
theorem algA6_2_def (F : Type*) [Zero F] [One F] :
    algA6_2 F = ⟨1, 0, 0, 0, 0, 0, 1, 0⟩ := by rfl
theorem algA11_2_def {F : Type*} [Zero F] [One F] (β₁ : F) :
    algA11_2 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, 1⟩ := by rfl
theorem algA3_3_200_def (F : Type*) [Field F] :
    algA3_3_200 F = ⟨2, 0, 0, 0, 0, 0, 2, 0⟩ := by rfl
theorem algA3_3_2a42_def {F : Type*} [Field F] (α₄ : F) :
    algA3_3_2a42 α₄ = ⟨2, 0, 0, α₄, 0, 2, 2, 0⟩ := by rfl

section EntrySimp
variable {F : Type*}
@[simp] theorem algA3_100_entries [Zero F] [One F] :
    (algA3_100 F).α₁ = 1 ∧ (algA3_100 F).α₂ = 0 ∧ (algA3_100 F).α₃ = 0 ∧
      (algA3_100 F).α₄ = 0 ∧ (algA3_100 F).β₁ = 0 ∧ (algA3_100 F).β₂ = 0 ∧
      (algA3_100 F).β₃ = 0 ∧ (algA3_100 F).β₄ = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA3_101_entries [Zero F] [One F] :
    (algA3_101 F).α₁ = 1 ∧ (algA3_101 F).α₂ = 0 ∧ (algA3_101 F).α₃ = 0 ∧
      (algA3_101 F).α₄ = 0 ∧ (algA3_101 F).β₁ = 0 ∧ (algA3_101 F).β₂ = 1 ∧
      (algA3_101 F).β₃ = 0 ∧ (algA3_101 F).β₄ = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA3_half00_entries [Field F] :
    (algA3_half00 F).α₁ = 2⁻¹ ∧ (algA3_half00 F).α₂ = 0 ∧ (algA3_half00 F).α₃ = 0 ∧
      (algA3_half00 F).α₄ = 0 ∧ (algA3_half00 F).β₁ = 0 ∧ (algA3_half00 F).β₂ = 0 ∧
      (algA3_half00 F).β₃ = 2⁻¹ ∧ (algA3_half00 F).β₄ = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA3_half_a4_half_entries [Field F] (α₄ : F) :
    (algA3_half_a4_half α₄).α₁ = 2⁻¹ ∧ (algA3_half_a4_half α₄).α₂ = 0 ∧
      (algA3_half_a4_half α₄).α₃ = 0 ∧ (algA3_half_a4_half α₄).α₄ = α₄ ∧
      (algA3_half_a4_half α₄).β₁ = 0 ∧ (algA3_half_a4_half α₄).β₂ = 2⁻¹ ∧
      (algA3_half_a4_half α₄).β₃ = 2⁻¹ ∧ (algA3_half_a4_half α₄).β₄ = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA13_entries [Zero F] [One F] :
    (algA13 F).α₁ = 0 ∧ (algA13 F).α₂ = 0 ∧ (algA13 F).α₃ = 0 ∧ (algA13 F).α₄ = 0 ∧
      (algA13 F).β₁ = 1 ∧ (algA13 F).β₂ = 0 ∧ (algA13 F).β₃ = 0 ∧ (algA13 F).β₄ = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA4_2_entries [Zero F] [One F] (β₁ : F) :
    (algA4_2 β₁).α₁ = 1 ∧ (algA4_2 β₁).α₂ = 1 ∧ (algA4_2 β₁).α₃ = 1 ∧ (algA4_2 β₁).α₄ = 0 ∧
      (algA4_2 β₁).β₁ = β₁ ∧ (algA4_2 β₁).β₂ = 0 ∧ (algA4_2 β₁).β₃ = 0 ∧
      (algA4_2 β₁).β₄ = 1 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA6_2_entries [Zero F] [One F] :
    (algA6_2 F).α₁ = 1 ∧ (algA6_2 F).α₂ = 0 ∧ (algA6_2 F).α₃ = 0 ∧ (algA6_2 F).α₄ = 0 ∧
      (algA6_2 F).β₁ = 0 ∧ (algA6_2 F).β₂ = 0 ∧ (algA6_2 F).β₃ = 1 ∧ (algA6_2 F).β₄ = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA11_2_entries [Zero F] [One F] (β₁ : F) :
    (algA11_2 β₁).α₁ = 0 ∧ (algA11_2 β₁).α₂ = 1 ∧ (algA11_2 β₁).α₃ = 1 ∧
      (algA11_2 β₁).α₄ = 0 ∧ (algA11_2 β₁).β₁ = β₁ ∧ (algA11_2 β₁).β₂ = 0 ∧
      (algA11_2 β₁).β₃ = 0 ∧ (algA11_2 β₁).β₄ = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA3_3_200_entries [Field F] :
    (algA3_3_200 F).α₁ = 2 ∧ (algA3_3_200 F).α₂ = 0 ∧ (algA3_3_200 F).α₃ = 0 ∧
      (algA3_3_200 F).α₄ = 0 ∧ (algA3_3_200 F).β₁ = 0 ∧ (algA3_3_200 F).β₂ = 0 ∧
      (algA3_3_200 F).β₃ = 2 ∧ (algA3_3_200 F).β₄ = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem algA3_3_2a42_entries [Field F] (α₄ : F) :
    (algA3_3_2a42 α₄).α₁ = 2 ∧ (algA3_3_2a42 α₄).α₂ = 0 ∧ (algA3_3_2a42 α₄).α₃ = 0 ∧
      (algA3_3_2a42 α₄).α₄ = α₄ ∧ (algA3_3_2a42 α₄).β₁ = 0 ∧ (algA3_3_2a42 α₄).β₂ = 2 ∧
      (algA3_3_2a42 α₄).β₃ = 2 ∧ (algA3_3_2a42 α₄).β₄ = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end EntrySimp

section CharLemmas
variable {F : Type*} [Field F]
theorem two_ne_zero_of_three_eq_zero (h3 : (3 : F) = 0) : (2 : F) ≠ 0 := fun h2 ↦
  one_ne_zero (show (1 : F) = 0 by linear_combination h3 - h2)
theorem two_inv_eq_two_of_three_eq_zero (h3 : (3 : F) = 0) : (2⁻¹ : F) = 2 := by
  have h2 := two_ne_zero_of_three_eq_zero h3
  apply mul_left_cancel₀ h2; rw [mul_inv_cancel₀ h2]; linear_combination -h3
theorem algA3_3_200_eq_algA3_half00 (h3 : (3 : F) = 0) : algA3_3_200 F = algA3_half00 F := by
  rw [algA3_3_200_def, algA3_half00_def, two_inv_eq_two_of_three_eq_zero h3]
theorem algA3_3_2a42_eq_algA3_half_a4_half (h3 : (3 : F) = 0) (α₄ : F) :
    algA3_3_2a42 α₄ = algA3_half_a4_half α₄ := by
  rw [algA3_3_2a42_def, algA3_half_a4_half_def, two_inv_eq_two_of_three_eq_zero h3]
theorem charP_two_iff_two_eq_zero : CharP F 2 ↔ (2 : F) = 0 :=
  ⟨fun h ↦ @CharTwo.two_eq_zero F _ h, fun h ↦ CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h⟩
theorem three_eq_zero_of_charP_three [CharP F 3] : (3 : F) = 0 := by
  exact_mod_cast CharP.cast_eq_zero F 3
theorem two_ne_zero_three_ne_zero_of_charZero [CharZero F] : (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 :=
  ⟨two_ne_zero, by norm_num⟩
theorem two_ne_zero_three_ne_zero_of_charP {p : ℕ} [CharP F p] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 := by
  have h0 := CharP.char_is_prime_or_zero F p
  refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hd := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
    rcases h0 with hp | rfl
    · exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
    · simp at hd
  · have hd := (CharP.cast_eq_zero_iff F p 3).mp (by simpa using h3)
    rcases h0 with hp | rfl
    · have := hp.two_le; have := Nat.le_of_dvd (by decide) hd; omega
    · simp at hd
end CharLemmas

end CanonicalMatrices

/-! ### Subgroup predicates `G₁`–`G₈` and exact `A₄,₂` / `A₁₁,₂` stabilizers -/

section Subgroups

variable {R : Type*} [CommRing R]

/-- Membership predicate for `G₁ = {[[1, 0], [0, t]] : t ≠ 0}`. -/
def isInG1 (g : GL (Fin 2) R) : Prop := g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0
/-- Membership predicate for `G₂ = {[[1, 0], [s, t]] : t ≠ 0}`. -/
def isInG2 (g : GL (Fin 2) R) : Prop := g 0 0 = 1 ∧ g 0 1 = 0
/-- Membership predicate for `G₃ = {[[1, 0], [s, 1]] : s ∈ R}`. -/
def isInG3 (g : GL (Fin 2) R) : Prop := g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 = 1
/-- Membership predicate for `G₄ = {[[p, 0], [s, p^2]] : p ≠ 0}`. -/
def isInG4 (g : GL (Fin 2) R) : Prop := g 0 1 = 0 ∧ g 1 1 = (g 0 0) ^ 2
/-- Membership predicate for `G₅ = {[[p, 0], [s, 2 * p^2]] : p ≠ 0}`. -/
def isInG5 (g : GL (Fin 2) R) : Prop := g 0 1 = 0 ∧ g 1 1 = 2 * (g 0 0) ^ 2
/-- Membership predicate for `G_{6, β₁} = {[[p, 0], [β₁ * (p - 1), 1]] : p ≠ 0}`. -/
def isInG6 (β₁ : R) (g : GL (Fin 2) R) : Prop := g 0 1 = 0 ∧ g 1 0 = β₁ * (g 0 0 - 1) ∧ g 1 1 = 1
/-- Membership predicate for `G₇ = {[[1, 0], [1 + 2 * t, t]] : t ≠ 0}`. -/
def isInG7 (g : GL (Fin 2) R) : Prop := g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 1 + 2 * g 1 1
/-- Membership predicate for `G₈ = {[[1, 0], [0, ±1]]}`. -/
def isInG8 (g : GL (Fin 2) R) : Prop := g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 ∧ (g 1 1 = 1 ∨ g 1 1 = -1)
/-- Exact automorphism subgroup of `A_{4,2}(1, β₁, 0)` in `Char = 2`:
`{[[1, 0], [s, 1]] : s^2 = s}`. -/
def isInAutA4_2 (g : GL (Fin 2) R) : Prop :=
  g 0 0 = 1 ∧ g 0 1 = 0 ∧ (g 1 0) ^ 2 = g 1 0 ∧ g 1 1 = 1
/-- Exact automorphism subgroup of `A_{11,2}(β₁)` in `Char = 2`:
`{[[p, 0], [s, 1]] : p ≠ 0, s^2 = β₁ * (p - 1)^2}`. -/
def isInAutA11_2 (β₁ : R) (g : GL (Fin 2) R) : Prop :=
  g 0 1 = 0 ∧ (g 1 0) ^ 2 = β₁ * (g 0 0 - 1) ^ 2 ∧ g 1 1 = 1

theorem isInG1_def (g : GL (Fin 2) R) : isInG1 g = (g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0) := by rfl
theorem isInG2_def (g : GL (Fin 2) R) : isInG2 g = (g 0 0 = 1 ∧ g 0 1 = 0) := by rfl
theorem isInG3_def (g : GL (Fin 2) R) : isInG3 g = (g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 = 1) := by rfl
theorem isInG4_def (g : GL (Fin 2) R) : isInG4 g = (g 0 1 = 0 ∧ g 1 1 = (g 0 0) ^ 2) := by rfl
theorem isInG5_def (g : GL (Fin 2) R) : isInG5 g = (g 0 1 = 0 ∧ g 1 1 = 2 * (g 0 0) ^ 2) := by
  rfl
theorem isInG6_def (β₁ : R) (g : GL (Fin 2) R) :
    isInG6 β₁ g = (g 0 1 = 0 ∧ g 1 0 = β₁ * (g 0 0 - 1) ∧ g 1 1 = 1) := by rfl
theorem isInG7_def (g : GL (Fin 2) R) :
    isInG7 g = (g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 1 + 2 * g 1 1) := by rfl
theorem isInG8_def (g : GL (Fin 2) R) :
    isInG8 g = (g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 ∧ (g 1 1 = 1 ∨ g 1 1 = -1)) := by rfl
theorem isInAutA4_2_def (g : GL (Fin 2) R) :
    isInAutA4_2 g = (g 0 0 = 1 ∧ g 0 1 = 0 ∧ (g 1 0) ^ 2 = g 1 0 ∧ g 1 1 = 1) := by rfl
theorem isInAutA11_2_def (β₁ : R) (g : GL (Fin 2) R) :
    isInAutA11_2 β₁ g = (g 0 1 = 0 ∧ (g 1 0) ^ 2 = β₁ * (g 0 0 - 1) ^ 2 ∧ g 1 1 = 1) := by rfl

@[simp, grind =] theorem isInG1_iff (g : GL (Fin 2) R) :
    isInG1 g ↔ g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by rfl
@[simp, grind =] theorem isInG2_iff (g : GL (Fin 2) R) :
    isInG2 g ↔ g 0 0 = 1 ∧ g 0 1 = 0 := by rfl
@[simp, grind =] theorem isInG3_iff (g : GL (Fin 2) R) :
    isInG3 g ↔ g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 = 1 := by rfl
@[simp, grind =] theorem isInG4_iff (g : GL (Fin 2) R) :
    isInG4 g ↔ g 0 1 = 0 ∧ g 1 1 = (g 0 0) ^ 2 := by rfl
@[simp, grind =] theorem isInG5_iff (g : GL (Fin 2) R) :
    isInG5 g ↔ g 0 1 = 0 ∧ g 1 1 = 2 * (g 0 0) ^ 2 := by rfl
@[simp, grind =] theorem isInG6_iff (β₁ : R) (g : GL (Fin 2) R) :
    isInG6 β₁ g ↔ g 0 1 = 0 ∧ g 1 0 = β₁ * (g 0 0 - 1) ∧ g 1 1 = 1 := by rfl
@[simp, grind =] theorem isInG7_iff (g : GL (Fin 2) R) :
    isInG7 g ↔ g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 1 + 2 * g 1 1 := by rfl
@[simp, grind =] theorem isInG8_iff (g : GL (Fin 2) R) :
    isInG8 g ↔ g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 ∧ (g 1 1 = 1 ∨ g 1 1 = -1) := by rfl
@[simp, grind =] theorem isInAutA4_2_iff (g : GL (Fin 2) R) :
    isInAutA4_2 g ↔ g 0 0 = 1 ∧ g 0 1 = 0 ∧ (g 1 0) ^ 2 = g 1 0 ∧ g 1 1 = 1 := by rfl
@[simp, grind =] theorem isInAutA11_2_iff (β₁ : R) (g : GL (Fin 2) R) :
    isInAutA11_2 β₁ g ↔ g 0 1 = 0 ∧ (g 1 0) ^ 2 = β₁ * (g 0 0 - 1) ^ 2 ∧ g 1 1 = 1 := by rfl

end Subgroups

/-! ### Canonical bilinear-form orbit representatives -/

section CanonicalFormsDefs

/-- Canonical `G₁`-orbit representatives for invertible `2 × 2` matrices. -/
inductive G1Form (R : Type*) [CommRing R]
  | type1 (a c d : R) (hdet : a * d - c ≠ 0)
  | type2 (a d : R) (had : a * d ≠ 0)
  | type3 (a d : R) (had : a * d ≠ 0)
/-- Canonical `G₆,₀`-orbit representatives (`[[p, 0], [0, 1]]`). -/
abbrev G6ZeroForm (R : Type*) [CommRing R] := G1Form R
/-- Canonical `G₂`-orbit representatives for invertible `2 × 2` matrices. -/
inductive G2Form (R : Type*) [CommRing R]
  | type1 (a d : R) (had : a * d ≠ 0)
  | type2 (a d : R) (had : a * d ≠ 0)
  | type3 (c : R) (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0)
  | type4 (a : R)
/-- Canonical `G₃`-orbit representatives for invertible `2 × 2` matrices. -/
inductive G3Form (R : Type*) [CommRing R]
  | type1 (a c d : R) (had : a * d ≠ 0)
  | type2 (b c : R) (hbc : b * c ≠ 0) (hsum : b + c ≠ 0)
  | type3 (a b : R) (hb : b ≠ 0)
/-- Canonical `G₄`-orbit representatives (`G3Form` up to `p ≠ 0`). -/
abbrev G4Form (R : Type*) [CommRing R] := G3Form R
/-- Canonical `G₆,β₁`-orbit representatives (`β₁ ≠ 0`, `char = 2`). -/
inductive G6Form {R : Type*} [CommRing R] (β₁ : R)
  | type1 (a c d : R) (had : a * d ≠ 0)
  | type2 (a d : R) (had : a * d ≠ 0)
  | type3 (a d : R) (hdet : a * d - β₁ ^ 2 * d ^ 2 ≠ 0)
  | type4 (a c : R) (hc : c ≠ 0)
/-- Canonical `G₇`-orbit representatives (`char = 3`). -/
inductive G7Form (R : Type*) [CommRing R]
  | type1 (a c d : R) (had : a * d ≠ 0)
  | type2 (a d : R) (had : a * d ≠ 0)
  | type3 (a d : R) (hdet : d * (a - d) ≠ 0)
  | type4 (a c : R) (hc : c ≠ 0)
/-- Canonical `G₈`-orbit representatives (`[[1, 0], [0, ±1]]`). -/
structure G8Form (R : Type*) [CommRing R] where
  /-- `(0,0)` entry. -/ a : R
  /-- `(0,1)` entry. -/ b : R
  /-- `(1,0)` entry. -/ c : R
  /-- `(1,1)` entry. -/ d : R
  /-- Invertibility condition. -/ hdet : a * d - b * c ≠ 0
/-- Canonical `Aut(A₄,₂)`-orbit representatives (`[[1, 0], [0/1, 1]]`, `char = 2`). -/
abbrev A42Form (R : Type*) [CommRing R] := G8Form R

section MatricesAndOrbitRels
variable {R : Type*} [CommRing R]

/-- Underlying `2 × 2` matrix of a `G1Form`. -/
def G1Form.toMatrix : G1Form R → Matrix (Fin 2) (Fin 2) R
  | .type1 a c d _ => mat2 a 1 c d | .type2 a d _ => mat2 a 0 1 d | .type3 a d _ => mat2 a 0 0 d
/-- Exact `G₁`-orbit equivalence on `G1Form`. -/
def G1Form.SameOrbit : G1Form R → G1Form R → Prop
  | .type1 a c d _, .type1 a' c' d' _ => a' = a ∧ c' = c ∧ d' = d
  | .type2 a d _, .type2 a' d' _ => a' = a ∧ d' = d
  | .type3 a d _, .type3 a' d' _ => a' = a ∧ ∃ t : R, t ≠ 0 ∧ d' = t ^ 2 * d
  | _, _ => False
/-- Exact `G₆,₀`-orbit equivalence on `G6ZeroForm`. -/
def G6ZeroForm.SameOrbit : G6ZeroForm R → G6ZeroForm R → Prop
  | .type1 a c d _, .type1 a' c' d' _ => a' = a ∧ c' = c ∧ d' = d
  | .type2 a d _, .type2 a' d' _ => a' = a ∧ d' = d
  | .type3 a d _, .type3 a' d' _ => d' = d ∧ ∃ p : R, p ≠ 0 ∧ a' = p ^ 2 * a
  | _, _ => False
/-- Underlying `2 × 2` matrix of a `G2Form`. -/
def G2Form.toMatrix : G2Form R → Matrix (Fin 2) (Fin 2) R
  | .type1 a d _ => mat2 a 0 1 d | .type2 a d _ => mat2 a 0 0 d
  | .type3 c _ _ => mat2 0 1 c 0 | .type4 a => mat2 a 1 (-1) 0
/-- Exact `G₂`-orbit equivalence on `G2Form`. -/
def G2Form.SameOrbit : G2Form R → G2Form R → Prop
  | .type1 a d _, .type1 a' d' _ => a' = a ∧ d' = d
  | .type2 a d _, .type2 a' d' _ => a' = a ∧ ∃ t : R, t ≠ 0 ∧ d' = t ^ 2 * d
  | .type3 c _ _, .type3 c' _ _ => c' = c | .type4 a, .type4 a' => a' = a | _, _ => False
/-- Underlying `2 × 2` matrix of a `G3Form`. -/
def G3Form.toMatrix : G3Form R → Matrix (Fin 2) (Fin 2) R
  | .type1 a c d _ => mat2 a 0 c d | .type2 b c _ _ => mat2 0 b c 0
  | .type3 a b _ => mat2 a b (-b) 0
/-- Exact `G₃`-orbit equivalence on `G3Form`. -/
def G3Form.SameOrbit (r₁ r₂ : G3Form R) : Prop := r₁.toMatrix = r₂.toMatrix
/-- Exact `G₄`-orbit equivalence on `G4Form`. -/
def G4Form.SameOrbit : G4Form R → G4Form R → Prop
  | .type1 a c d _, .type1 a' c' d' _ =>
      ∃ p : R, p ≠ 0 ∧ a' = p ^ 2 * a ∧ c' = p ^ 3 * c ∧ d' = p ^ 4 * d
  | .type2 b c _ _, .type2 b' c' _ _ => ∃ p : R, p ≠ 0 ∧ b' = p ^ 3 * b ∧ c' = p ^ 3 * c
  | .type3 a b _, .type3 a' b' _ => ∃ p : R, p ≠ 0 ∧ a' = p ^ 2 * a ∧ b' = p ^ 3 * b
  | _, _ => False
/-- Underlying `2 × 2` matrix of a `G6Form`. -/
def G6Form.toMatrix {β₁ : R} : G6Form β₁ → Matrix (Fin 2) (Fin 2) R
  | .type1 a c d _ => mat2 a 0 c d | .type2 a d _ => mat2 a (-β₁ * d) 0 d
  | .type3 a d _ => mat2 a (-β₁ * d) (-β₁ * d) d | .type4 a c _ => mat2 a 1 c 0
/-- Exact `G₆,β₁`-orbit equivalence on `G6Form β₁`. -/
def G6Form.SameOrbit {β₁ : R} : G6Form β₁ → G6Form β₁ → Prop
  | .type1 a c d _, .type1 a' c' d' _ => a' = a ∧ c' = c ∧ d' = d
  | .type2 a d _, .type2 a' d' _ => a' = a ∧ d' = d
  | .type3 a d _, .type3 a' d' _ =>
      d' = d ∧ ∃ p : R, p ≠ 0 ∧ a' = a * p ^ 2 - β₁ ^ 2 * d * (p - 1) ^ 2
  | .type4 a c _, .type4 a' c' _ => a' = a ∧ c' = c | _, _ => False
/-- Underlying `2 × 2` matrix of a `G7Form`. -/
def G7Form.toMatrix : G7Form R → Matrix (Fin 2) (Fin 2) R
  | .type1 a c d _ => mat2 a 0 c d | .type2 a d _ => mat2 a (-d) 0 d
  | .type3 a d _ => mat2 a (-d) (-d) d | .type4 a c _ => mat2 a 1 c 0
/-- Exact `G₇`-orbit equivalence on `G7Form`. -/
def G7Form.SameOrbit : G7Form R → G7Form R → Prop
  | .type1 a c d _, .type1 a' c' d' _ => a' = a ∧ c' = c ∧ d' = d
  | .type2 a d _, .type2 a' d' _ => a' = a ∧ d' = d
  | .type3 a d _, .type3 a' d' _ => ∃ t : R, t ≠ 0 ∧ a' = a - d + t ^ 2 * d ∧ d' = t ^ 2 * d
  | .type4 a c _, .type4 a' c' _ => a' = a ∧ c' = c | _, _ => False
/-- Underlying `2 × 2` matrix of a `G8Form`. -/
def G8Form.toMatrix (r : G8Form R) : Matrix (Fin 2) (Fin 2) R := mat2 r.a r.b r.c r.d
/-- Exact `G₈`-orbit equivalence on `G8Form`. -/
def G8Form.SameOrbit (r₁ r₂ : G8Form R) : Prop :=
  (r₂.a = r₁.a ∧ r₂.b = r₁.b ∧ r₂.c = r₁.c ∧ r₂.d = r₁.d) ∨
  (r₂.a = r₁.a ∧ r₂.b = -r₁.b ∧ r₂.c = -r₁.c ∧ r₂.d = r₁.d)
/-- Exact `Aut(A₄,₂)`-orbit equivalence on `A42Form` in characteristic `2`. -/
def A42Form.SameOrbit (r₁ r₂ : A42Form R) : Prop :=
  (r₂.a = r₁.a ∧ r₂.b = r₁.b ∧ r₂.c = r₁.c ∧ r₂.d = r₁.d) ∨
  (r₂.a = r₁.a + r₁.b + r₁.c + r₁.d ∧ r₂.b = r₁.b + r₁.d ∧
    r₂.c = r₁.c + r₁.d ∧ r₂.d = r₁.d)

@[simp] theorem G1Form.toMatrix_type1 (a c d : R) (h : a * d - c ≠ 0) :
    (G1Form.type1 a c d h).toMatrix = mat2 a 1 c d := by rfl
@[simp] theorem G1Form.toMatrix_type2 (a d : R) (h : a * d ≠ 0) :
    (G1Form.type2 a d h).toMatrix = mat2 a 0 1 d := by rfl
@[simp] theorem G1Form.toMatrix_type3 (a d : R) (h : a * d ≠ 0) :
    (G1Form.type3 a d h).toMatrix = mat2 a 0 0 d := by rfl
@[simp] theorem G2Form.toMatrix_type1 (a d : R) (h : a * d ≠ 0) :
    (G2Form.type1 a d h).toMatrix = mat2 a 0 1 d := by rfl
@[simp] theorem G2Form.toMatrix_type2 (a d : R) (h : a * d ≠ 0) :
    (G2Form.type2 a d h).toMatrix = mat2 a 0 0 d := by rfl
@[simp] theorem G2Form.toMatrix_type3 (c : R) (h0 : c ≠ 0) (h1 : c + 1 ≠ 0) :
    (G2Form.type3 c h0 h1).toMatrix = mat2 0 1 c 0 := by rfl
@[simp] theorem G2Form.toMatrix_type4 (a : R) :
    (G2Form.type4 a).toMatrix = mat2 a 1 (-1) 0 := by rfl
@[simp] theorem G3Form.toMatrix_type1 (a c d : R) (h : a * d ≠ 0) :
    (G3Form.type1 a c d h).toMatrix = mat2 a 0 c d := by rfl
@[simp] theorem G3Form.toMatrix_type2 (b c : R) (h1 : b * c ≠ 0) (h2 : b + c ≠ 0) :
    (G3Form.type2 b c h1 h2).toMatrix = mat2 0 b c 0 := by rfl
@[simp] theorem G3Form.toMatrix_type3 (a b : R) (h : b ≠ 0) :
    (G3Form.type3 a b h).toMatrix = mat2 a b (-b) 0 := by rfl
@[simp] theorem G6Form.toMatrix_type1 {β₁ : R} (a c d : R) (h : a * d ≠ 0) :
    (G6Form.type1 (β₁ := β₁) a c d h).toMatrix = mat2 a 0 c d := by rfl
@[simp] theorem G6Form.toMatrix_type2 {β₁ : R} (a d : R) (h : a * d ≠ 0) :
    (G6Form.type2 (β₁ := β₁) a d h).toMatrix = mat2 a (-β₁ * d) 0 d := by rfl
@[simp] theorem G6Form.toMatrix_type3 {β₁ : R} (a d : R) (h : a * d - β₁ ^ 2 * d ^ 2 ≠ 0) :
    (G6Form.type3 (β₁ := β₁) a d h).toMatrix = mat2 a (-β₁ * d) (-β₁ * d) d := by rfl
@[simp] theorem G6Form.toMatrix_type4 {β₁ : R} (a c : R) (h : c ≠ 0) :
    (G6Form.type4 (β₁ := β₁) a c h).toMatrix = mat2 a 1 c 0 := by rfl
@[simp] theorem G7Form.toMatrix_type1 (a c d : R) (h : a * d ≠ 0) :
    (G7Form.type1 a c d h).toMatrix = mat2 a 0 c d := by rfl
@[simp] theorem G7Form.toMatrix_type2 (a d : R) (h : a * d ≠ 0) :
    (G7Form.type2 a d h).toMatrix = mat2 a (-d) 0 d := by rfl
@[simp] theorem G7Form.toMatrix_type3 (a d : R) (h : d * (a - d) ≠ 0) :
    (G7Form.type3 a d h).toMatrix = mat2 a (-d) (-d) d := by rfl
@[simp] theorem G7Form.toMatrix_type4 (a c : R) (h : c ≠ 0) :
    (G7Form.type4 a c h).toMatrix = mat2 a 1 c 0 := by rfl
@[simp] theorem G8Form.toMatrix_eq (r : G8Form R) :
    r.toMatrix = mat2 r.a r.b r.c r.d := by rfl

theorem G1Form.sameOrbit_def (r₁ r₂ : G1Form R) :
    r₁.SameOrbit r₂ = match r₁, r₂ with
      | .type1 a c d _, .type1 a' c' d' _ => a' = a ∧ c' = c ∧ d' = d
      | .type2 a d _, .type2 a' d' _ => a' = a ∧ d' = d
      | .type3 a d _, .type3 a' d' _ => a' = a ∧ ∃ t : R, t ≠ 0 ∧ d' = t ^ 2 * d
      | _, _ => False := by cases r₁ <;> cases r₂ <;> rfl
theorem G6ZeroForm.sameOrbit_def (r₁ r₂ : G6ZeroForm R) :
    G6ZeroForm.SameOrbit r₁ r₂ = match r₁, r₂ with
      | .type1 a c d _, .type1 a' c' d' _ => a' = a ∧ c' = c ∧ d' = d
      | .type2 a d _, .type2 a' d' _ => a' = a ∧ d' = d
      | .type3 a d _, .type3 a' d' _ => d' = d ∧ ∃ p : R, p ≠ 0 ∧ a' = p ^ 2 * a
      | _, _ => False := by cases r₁ <;> cases r₂ <;> rfl
theorem G2Form.sameOrbit_def (r₁ r₂ : G2Form R) :
    r₁.SameOrbit r₂ = match r₁, r₂ with
      | .type1 a d _, .type1 a' d' _ => a' = a ∧ d' = d
      | .type2 a d _, .type2 a' d' _ => a' = a ∧ ∃ t : R, t ≠ 0 ∧ d' = t ^ 2 * d
      | .type3 c _ _, .type3 c' _ _ => c' = c | .type4 a, .type4 a' => a' = a | _, _ => False := by
  cases r₁ <;> cases r₂ <;> rfl
theorem G3Form.sameOrbit_def (r₁ r₂ : G3Form R) :
    r₁.SameOrbit r₂ = (r₁.toMatrix = r₂.toMatrix) := by rfl
theorem G4Form.sameOrbit_def (r₁ r₂ : G4Form R) :
    G4Form.SameOrbit r₁ r₂ = match r₁, r₂ with
      | .type1 a c d _, .type1 a' c' d' _ =>
          ∃ p : R, p ≠ 0 ∧ a' = p ^ 2 * a ∧ c' = p ^ 3 * c ∧ d' = p ^ 4 * d
      | .type2 b c _ _, .type2 b' c' _ _ => ∃ p : R, p ≠ 0 ∧ b' = p ^ 3 * b ∧ c' = p ^ 3 * c
      | .type3 a b _, .type3 a' b' _ => ∃ p : R, p ≠ 0 ∧ a' = p ^ 2 * a ∧ b' = p ^ 3 * b
      | _, _ => False := by cases r₁ <;> cases r₂ <;> rfl
theorem G6Form.sameOrbit_def {β₁ : R} (r₁ r₂ : G6Form β₁) :
    r₁.SameOrbit r₂ = match r₁, r₂ with
      | .type1 a c d _, .type1 a' c' d' _ => a' = a ∧ c' = c ∧ d' = d
      | .type2 a d _, .type2 a' d' _ => a' = a ∧ d' = d
      | .type3 a d _, .type3 a' d' _ =>
          d' = d ∧ ∃ p : R, p ≠ 0 ∧ a' = a * p ^ 2 - β₁ ^ 2 * d * (p - 1) ^ 2
      | .type4 a c _, .type4 a' c' _ => a' = a ∧ c' = c | _, _ => False := by
  cases r₁ <;> cases r₂ <;> rfl
theorem G7Form.sameOrbit_def (r₁ r₂ : G7Form R) :
    r₁.SameOrbit r₂ = match r₁, r₂ with
      | .type1 a c d _, .type1 a' c' d' _ => a' = a ∧ c' = c ∧ d' = d
      | .type2 a d _, .type2 a' d' _ => a' = a ∧ d' = d
      | .type3 a d _, .type3 a' d' _ => ∃ t : R, t ≠ 0 ∧ a' = a - d + t ^ 2 * d ∧ d' = t ^ 2 * d
      | .type4 a c _, .type4 a' c' _ => a' = a ∧ c' = c | _, _ => False := by
  cases r₁ <;> cases r₂ <;> rfl
theorem G8Form.sameOrbit_def (r₁ r₂ : G8Form R) :
    r₁.SameOrbit r₂ = ((r₂.a = r₁.a ∧ r₂.b = r₁.b ∧ r₂.c = r₁.c ∧ r₂.d = r₁.d) ∨
      (r₂.a = r₁.a ∧ r₂.b = -r₁.b ∧ r₂.c = -r₁.c ∧ r₂.d = r₁.d)) := by rfl
theorem A42Form.sameOrbit_def (r₁ r₂ : A42Form R) :
    A42Form.SameOrbit r₁ r₂ = ((r₂.a = r₁.a ∧ r₂.b = r₁.b ∧ r₂.c = r₁.c ∧ r₂.d = r₁.d) ∨
      (r₂.a = r₁.a + r₁.b + r₁.c + r₁.d ∧ r₂.b = r₁.b + r₁.d ∧
        r₂.c = r₁.c + r₁.d ∧ r₂.d = r₁.d)) := by rfl

end MatricesAndOrbitRels

section DetNonzero
variable {F : Type*} [Field F]

theorem G1Form.toMatrix_det_ne_zero (r : G1Form F) : r.toMatrix.det ≠ 0 := by
  cases r with
  | type1 _ _ _ h => simpa [mat2_det] using h
  | type2 _ _ h => simpa [mat2_det] using h
  | type3 _ _ h => simpa [mat2_det] using h
theorem G2Form.toMatrix_det_ne_zero (r : G2Form F) : r.toMatrix.det ≠ 0 := by
  cases r with
  | type1 _ _ h => simpa [mat2_det] using h
  | type2 _ _ h => simpa [mat2_det] using h
  | type3 _ h _ => simpa [mat2_det] using h
  | type4 _ => rw [G2Form.toMatrix_type4, mat2_det]; simp
theorem G3Form.toMatrix_det_ne_zero (r : G3Form F) : r.toMatrix.det ≠ 0 := by
  cases r with
  | type1 _ _ _ h => simpa [mat2_det] using h
  | type2 _ _ h _ => simpa [mat2_det] using h
  | type3 _ _ h => rw [G3Form.toMatrix_type3, mat2_det]; simpa [mul_ne_zero] using mul_ne_zero h h
theorem G6Form.toMatrix_det_ne_zero {β₁ : F} (r : G6Form β₁) : r.toMatrix.det ≠ 0 := by
  cases r with
  | type1 _ _ _ h => simpa [mat2_det] using h
  | type2 _ _ h => simpa [mat2_det] using h
  | type3 _ _ h => rw [G6Form.toMatrix_type3, mat2_det]; intro hz; apply h; linear_combination hz
  | type4 _ _ h => simp [mat2_det, h]
theorem G7Form.toMatrix_det_ne_zero (r : G7Form F) : r.toMatrix.det ≠ 0 := by
  cases r with
  | type1 _ _ _ h => simpa [mat2_det] using h
  | type2 _ _ h => simpa [mat2_det] using h
  | type3 _ _ h => rw [G7Form.toMatrix_type3, mat2_det]; intro hz; apply h; linear_combination hz
  | type4 _ _ h => simp [mat2_det, h]
theorem G8Form.toMatrix_det_ne_zero (r : G8Form F) : r.toMatrix.det ≠ 0 := by
  simpa [mat2_det] using r.hdet

end DetNonzero

end CanonicalFormsDefs

/-! ### `GF(4)` finite field carrier for characteristic-2 counterexamples -/

section GF4Carrier

/-- The irreducible quadratic polynomial `X^2 + X + 1` over `ZMod 2`. -/
noncomputable def gf4Poly : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1

private theorem gf4Poly_natDegree : gf4Poly.natDegree = 2 := by
  have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree := by simp
  simpa [gf4Poly, add_assoc] using Polynomial.natDegree_add_eq_left_of_natDegree_lt h1

instance instFactIrreducibleGf4Poly : Fact (Irreducible gf4Poly) :=
  ⟨Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (Finset.mem_Icc.mpr ⟨by rw [gf4Poly_natDegree]; omega, by rw [gf4Poly_natDegree]; omega⟩)
    fun x ↦ by
      rw [Polynomial.IsRoot]
      simp only [gf4Poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      fin_cases x <;> decide⟩

/-- The finite field `GF(4) = (ZMod 2)[X] / (X^2 + X + 1)`. -/
abbrev GF4 : Type := AdjoinRoot gf4Poly

/-- Canonical generator `t` of `GF4` satisfying `t^2 + t + 1 = 0`. -/
noncomputable def gf4Root : GF4 := AdjoinRoot.root gf4Poly

theorem gf4_two_eq_zero : (2 : GF4) = 0 := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  change ((2 : ℕ) : GF4) = 0; rw [← map_natCast (AdjoinRoot.of gf4Poly), h2, map_zero]

theorem gf4Root_sq : gf4Root ^ 2 + gf4Root + 1 = 0 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of gf4Poly) gf4Root gf4Poly = 0 :=
    AdjoinRoot.eval₂_root gf4Poly
  conv_lhs at h => arg 3; dsimp only [gf4Poly]
  simpa [add_assoc] using h

theorem gf4Root_ne_zero : gf4Root ≠ 0 := fun h ↦
  one_ne_zero (by simpa [h] using gf4Root_sq : (1 : GF4) = 0)
theorem gf4Root_ne_one : gf4Root ≠ 1 := fun h ↦
  one_ne_zero (show (1 : GF4) = 0 by
    linear_combination gf4Root_sq - (gf4Root + 2) * h - gf4_two_eq_zero)
theorem gf4Root_sq_ne : gf4Root ^ 2 ≠ gf4Root := fun h ↦
  one_ne_zero (show (1 : GF4) = 0 by
    linear_combination gf4Root_sq - h - gf4Root * gf4_two_eq_zero)

end GF4Carrier

end Papers.arxiv_2308_05246
