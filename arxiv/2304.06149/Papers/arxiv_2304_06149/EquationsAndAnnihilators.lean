module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Generalized
   inverses, ideals, and projectors in rings", arXiv:2304.06149,
   https://arxiv.org/abs/2304.06149v4, DOI: https://doi.org/10.2298/FIL2419715M. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CoreInverse.Basic
public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator

import Mathlib.Tactic.TFAE

/-!
# Generalized Inverse Equations, Ideal Annihilators, and Star Orthogonality

This module formalizes Sections 1 and 2.1–2.2 of Morillas (*Generalized inverses, ideals, and
projectors in rings*, `arXiv:2304.06149v4`):

- **Section 1 (Equations `(1)`–`(9)`, `(1^k)`, `(^k 1)`)**: generalized inverse predicates
  `IsOuterInverse`, `IsOneFiveInverse`, `IsEq6Inverse`–`IsEq9Inverse`, `IsLeftPowOneInverse`,
  `IsRightPowOneInverse`, `IsThreeSixInverse`, `IsFourEightInverse`, `IsOneThreeSixInverse`,
  `IsOneFourEightInverse`, `IsOneThreeSevenInverse`, and `IsOneFourNineInverse`, together with
  inclusions `a{6,7} ⊆ a{1,2}` and `a{8,9} ⊆ a{1,2}` and equivalences with
  `StarRing.IsCoreInverseOf` and `StarRing.IsDualCoreInverseOf`.
- **Section 2.1 (Basic ideal and annihilator identities)**: equalities for `{1}`-, `{2}`-, and
  Drazin inverses.
- **Section 2.2 (Ideals, annihilators, multiplication maps, and orthogonality)**: set annihilators
  `Ring.leftAnnihilator` and `Ring.rightAnnihilator`, range/kernel formulas for
  `AddMonoidHom.mulLeft` and `AddMonoidHom.mulRight`, the invertibility characterization
  (`isUnit_tfae`), idempotent ideal comparison (`isIdempotentElem_eq_iff`), regular
  ideal/annihilator duality, star duality, and element/subset right and left orthogonality
  (`RightOrtho`, `LeftOrtho`, `SetRightOrtho`, `SetLeftOrtho`).

## Main declarations

- `IsOuterInverse`, `IsOneFiveInverse`, `IsEq6Inverse`, `IsEq7Inverse`, `IsEq8Inverse`,
  `IsEq9Inverse`, `IsLeftPowOneInverse`, `IsRightPowOneInverse`, `IsThreeSixInverse`,
  `IsFourEightInverse`, `IsOneThreeSixInverse`, `IsOneFourEightInverse`,
  `IsOneThreeSevenInverse`, `IsOneFourNineInverse`.
- `isInnerInverse_ideal_annihilator_eqs`, `IsOuterInverse.ideal_annihilator_eqs`,
  `isDrazinInverseOf_ideal_annihilator_eqs`, `IsDrazinInvertible.ideal_annihilator_eqs`.
- `Ring.leftAnnihilator`, `Ring.rightAnnihilator`, `isUnit_tfae`, `isIdempotentElem_eq_iff`,
  `span_right_le_iff_leftAnnihilator_le`, `span_left_le_iff_rightAnnihilator_le`,
  `isVonNeumannRegularElem_of_rightAnnihilator_le_of_span_left_le`,
  `span_left_le_iff_isVonNeumannRegularElem_of_rightAnnihilator_eq`,
  `RightOrtho`, `LeftOrtho`, `SetRightOrtho`, `SetLeftOrtho`,
  `setRightOrtho_span_right_rightAnnihilator_star`,
  `setLeftOrtho_span_left_leftAnnihilator_star`.

## Source correspondence

- `main.tex` (`arXiv:2304.06149v4`, Sections 1, 2.1, 2.2):
  - Section 1 Definition 1.1 & Section 2.1 (`main.tex:107–361`): `IsOuterInverse`,
    `IsOneFiveInverse`, `IsEq6Inverse`–`IsEq9Inverse`, `IsLeftPowOneInverse`,
    `IsRightPowOneInverse`, `isLeftPowOneInverse_iff_isRightPowOneInverse_of_commute`,
    `IsThreeSixInverse`, `IsFourEightInverse`, `IsOneThreeSixInverse`,
    `IsOneFourEightInverse`, `IsOneThreeSevenInverse`, `IsOneFourNineInverse`,
    `isSemigroupInverse_of_isEq6_of_isEq7`, `isSemigroupInverse_of_isEq8_of_isEq9`,
    `isCoreInverseOf_iff_isOneThreeSevenInverse_isEq6`,
    `isDualCoreInverseOf_iff_isOneFourNineInverse_isEq8`.
  - Section 2.1 items (1)–(3) (`main.tex:363–377`): `isInnerInverse_ideal_annihilator_eqs`,
    `IsOuterInverse.ideal_annihilator_eqs`, `isDrazinInverseOf_ideal_annihilator_eqs`,
    `IsDrazinInvertible.ideal_annihilator_eqs`.
  - Section 2.2 (`main.tex:382–528`): `Ring.leftAnnihilator`, `Ring.rightAnnihilator`,
    `isUnit_tfae`, `isIdempotentElem_span_eq_annihilator_one_sub` &
    `isIdempotentElem_span_right_le_iff_leftAnnihilator_le` &
    `isIdempotentElem_span_left_le_iff_rightAnnihilator_le` & `isIdempotentElem_eq_iff` &
    `isIdempotentElem_eq_iff_left`,
    `span_right_le_iff_leftAnnihilator_le` & `span_left_le_iff_rightAnnihilator_le`,
    `isVonNeumannRegularElem_of_rightAnnihilator_le_of_span_left_le` &
    `isVonNeumannRegularElem_of_leftAnnihilator_le_of_span_right_le`,
    `span_left_le_iff_isVonNeumannRegularElem_of_rightAnnihilator_eq` &
    `span_right_le_iff_isVonNeumannRegularElem_of_leftAnnihilator_eq`, `RightOrtho`,
    `LeftOrtho`, `SetRightOrtho`, `SetLeftOrtho`,
    `setRightOrtho_span_right_rightAnnihilator_star`,
    `setLeftOrtho_span_left_leftAnnihilator_star`.

## Formalization Notes

- Section 1 display-numbering swap (`main.tex:124–131`): display `(3)` prints $(xa)^* = xa$ and
  display `(4)` prints $(ax)^* = ax$, whereas the rest of the paper follows the standard
  Penrose convention `(3)` $(ax)^* = ax$ and `(4)` $(xa)^* = xa$.
- Section 2.1 item (2) (`main.tex:367`) prints $a^{(1)} \in a\{2\}$ in place of
  $a^{(2)} \in a\{2\}$ while using $a^{(2)}$ in all four displayed equalities.

-/

public section

namespace Papers.arxiv_2304_06149

/-! ### Section 1: Equations (1)–(9), (1^k), (^k 1) and generalized inverse predicates -/

section EquationsAndInverses

variable {R : Type*}

/-- Equation `(2)`: `x` is an outer inverse (`{2}`-inverse) of `a`, i.e., `x * a * x = x`. -/
def IsOuterInverse [Mul R] (a x : R) : Prop :=
  IsInnerInverse x a

/-- Definitional unfolding of `IsOuterInverse`. -/
theorem isOuterInverse_def [Mul R] (a x : R) :
    IsOuterInverse a x = IsInnerInverse x a := (rfl)

@[simp, grind =]
theorem isOuterInverse_iff [Mul R] {a x : R} :
    IsOuterInverse a x ↔ x * a * x = x :=
  isInnerInverse_iff

/-- Equation projection `x * a * x = x` for `IsOuterInverse`. -/
lemma IsOuterInverse.eq [Mul R] {a x : R} (h : IsOuterInverse a x) :
    x * a * x = x :=
  h

/-- Equivalence between `IsSemigroupInverse a x` and being both a `{1}`- and `{2}`-inverse. -/
theorem isSemigroupInverse_iff_inner_outer [Semigroup R] {a x : R} :
    IsSemigroupInverse a x ↔ IsInnerInverse a x ∧ IsOuterInverse a x := by
  rw [isSemigroupInverse_iff, isInnerInverse_iff, isOuterInverse_iff]

/-- `{1,5}`-inverse of `a`: `a * x * a = a` and `a * x = x * a`. -/
def IsOneFiveInverse [Mul R] (a x : R) : Prop :=
  IsInnerInverse a x ∧ Commute a x

/-- Definitional unfolding of `IsOneFiveInverse`. -/
theorem isOneFiveInverse_def [Mul R] (a x : R) :
    IsOneFiveInverse a x = (IsInnerInverse a x ∧ Commute a x) := (rfl)

@[simp, grind =]
theorem isOneFiveInverse_iff [Mul R] {a x : R} :
    IsOneFiveInverse a x ↔ a * x * a = a ∧ a * x = x * a := by
  rw [isOneFiveInverse_def, isInnerInverse_iff, Commute, SemiconjBy]

/-- Inner-inverse projection for `IsOneFiveInverse`. -/
lemma IsOneFiveInverse.isInnerInverse [Mul R] {a x : R} (h : IsOneFiveInverse a x) :
    IsInnerInverse a x :=
  h.1

/-- Commutation projection for `IsOneFiveInverse`. -/
lemma IsOneFiveInverse.commute [Mul R] {a x : R} (h : IsOneFiveInverse a x) :
    Commute a x :=
  h.2

/-- Equation `(6)`: `x * a ^ 2 = a`. -/
def IsEq6Inverse [Monoid R] (a x : R) : Prop :=
  x * a ^ 2 = a

/-- Definitional unfolding of `IsEq6Inverse`. -/
theorem isEq6Inverse_def [Monoid R] (a x : R) :
    IsEq6Inverse a x = (x * a ^ 2 = a) := (rfl)

@[simp, grind =]
theorem isEq6Inverse_iff [Monoid R] {a x : R} :
    IsEq6Inverse a x ↔ x * a ^ 2 = a := Iff.rfl

/-- Equation `(7)`: `a * x ^ 2 = x`. -/
def IsEq7Inverse [Monoid R] (a x : R) : Prop :=
  a * x ^ 2 = x

/-- Definitional unfolding of `IsEq7Inverse`. -/
theorem isEq7Inverse_def [Monoid R] (a x : R) :
    IsEq7Inverse a x = (a * x ^ 2 = x) := (rfl)

@[simp, grind =]
theorem isEq7Inverse_iff [Monoid R] {a x : R} :
    IsEq7Inverse a x ↔ a * x ^ 2 = x := Iff.rfl

/-- Equation `(8)`: `a ^ 2 * x = a`. -/
def IsEq8Inverse [Monoid R] (a x : R) : Prop :=
  a ^ 2 * x = a

/-- Definitional unfolding of `IsEq8Inverse`. -/
theorem isEq8Inverse_def [Monoid R] (a x : R) :
    IsEq8Inverse a x = (a ^ 2 * x = a) := (rfl)

@[simp, grind =]
theorem isEq8Inverse_iff [Monoid R] {a x : R} :
    IsEq8Inverse a x ↔ a ^ 2 * x = a := Iff.rfl

/-- Equation `(9)`: `x ^ 2 * a = x`. -/
def IsEq9Inverse [Monoid R] (a x : R) : Prop :=
  x ^ 2 * a = x

/-- Definitional unfolding of `IsEq9Inverse`. -/
theorem isEq9Inverse_def [Monoid R] (a x : R) :
    IsEq9Inverse a x = (x ^ 2 * a = x) := (rfl)

@[simp, grind =]
theorem isEq9Inverse_iff [Monoid R] {a x : R} :
    IsEq9Inverse a x ↔ x ^ 2 * a = x := Iff.rfl

/-- Equation `(1^k)`: `1 ≤ k` and `x * a ^ (k + 1) = a ^ k`. -/
def IsLeftPowOneInverse [Monoid R] (a x : R) (k : ℕ) : Prop :=
  1 ≤ k ∧ x * a ^ (k + 1) = a ^ k

/-- Definitional unfolding of `IsLeftPowOneInverse`. -/
theorem isLeftPowOneInverse_def [Monoid R] (a x : R) (k : ℕ) :
    IsLeftPowOneInverse a x k = (1 ≤ k ∧ x * a ^ (k + 1) = a ^ k) := (rfl)

@[simp, grind =]
theorem isLeftPowOneInverse_iff [Monoid R] {a x : R} {k : ℕ} :
    IsLeftPowOneInverse a x k ↔ 1 ≤ k ∧ x * a ^ (k + 1) = a ^ k := Iff.rfl

/-- Positive index projection `1 ≤ k` for `IsLeftPowOneInverse`. -/
lemma IsLeftPowOneInverse.one_le [Monoid R] {a x : R} {k : ℕ}
    (h : IsLeftPowOneInverse a x k) : 1 ≤ k :=
  h.1

/-- Equation projection `x * a ^ (k + 1) = a ^ k` for `IsLeftPowOneInverse`. -/
lemma IsLeftPowOneInverse.eq [Monoid R] {a x : R} {k : ℕ}
    (h : IsLeftPowOneInverse a x k) : x * a ^ (k + 1) = a ^ k :=
  h.2

/-- Equation `(^k 1)`: `1 ≤ k` and `a ^ (k + 1) * x = a ^ k`. -/
def IsRightPowOneInverse [Monoid R] (a x : R) (k : ℕ) : Prop :=
  1 ≤ k ∧ a ^ (k + 1) * x = a ^ k

/-- Definitional unfolding of `IsRightPowOneInverse`. -/
theorem isRightPowOneInverse_def [Monoid R] (a x : R) (k : ℕ) :
    IsRightPowOneInverse a x k = (1 ≤ k ∧ a ^ (k + 1) * x = a ^ k) := (rfl)

@[simp, grind =]
theorem isRightPowOneInverse_iff [Monoid R] {a x : R} {k : ℕ} :
    IsRightPowOneInverse a x k ↔ 1 ≤ k ∧ a ^ (k + 1) * x = a ^ k := Iff.rfl

/-- Positive index projection `1 ≤ k` for `IsRightPowOneInverse`. -/
lemma IsRightPowOneInverse.one_le [Monoid R] {a x : R} {k : ℕ}
    (h : IsRightPowOneInverse a x k) : 1 ≤ k :=
  h.1

/-- Equation projection `a ^ (k + 1) * x = a ^ k` for `IsRightPowOneInverse`. -/
lemma IsRightPowOneInverse.eq [Monoid R] {a x : R} {k : ℕ}
    (h : IsRightPowOneInverse a x k) : a ^ (k + 1) * x = a ^ k :=
  h.2

/-- `{3,6}`-inverse of `a`: `star (a * x) = a * x` and `x * a ^ 2 = a`. -/
def IsThreeSixInverse [Monoid R] [Star R] (a x : R) : Prop :=
  IsSelfAdjoint (a * x) ∧ IsEq6Inverse a x

/-- Definitional unfolding of `IsThreeSixInverse`. -/
theorem isThreeSixInverse_def [Monoid R] [Star R] (a x : R) :
    IsThreeSixInverse a x = (IsSelfAdjoint (a * x) ∧ IsEq6Inverse a x) := (rfl)

@[simp, grind =]
theorem isThreeSixInverse_iff [Monoid R] [Star R] {a x : R} :
    IsThreeSixInverse a x ↔ star (a * x) = a * x ∧ x * a ^ 2 = a := by
  rw [isThreeSixInverse_def, isSelfAdjoint_iff, isEq6Inverse_iff]

/-- `{4,8}`-inverse of `a`: `star (x * a) = x * a` and `a ^ 2 * x = a`. -/
def IsFourEightInverse [Monoid R] [Star R] (a x : R) : Prop :=
  IsSelfAdjoint (x * a) ∧ IsEq8Inverse a x

/-- Definitional unfolding of `IsFourEightInverse`. -/
theorem isFourEightInverse_def [Monoid R] [Star R] (a x : R) :
    IsFourEightInverse a x = (IsSelfAdjoint (x * a) ∧ IsEq8Inverse a x) := (rfl)

@[simp, grind =]
theorem isFourEightInverse_iff [Monoid R] [Star R] {a x : R} :
    IsFourEightInverse a x ↔ star (x * a) = x * a ∧ a ^ 2 * x = a := by
  rw [isFourEightInverse_def, isSelfAdjoint_iff, isEq8Inverse_iff]

/-- `{1,3,6}`-inverse of `a`: `{1,3}`-inverse satisfying `x * a ^ 2 = a`. -/
def IsOneThreeSixInverse [Monoid R] [Star R] (a x : R) : Prop :=
  StarRing.IsOneThreeInverse a x ∧ IsEq6Inverse a x

/-- Definitional unfolding of `IsOneThreeSixInverse`. -/
theorem isOneThreeSixInverse_def [Monoid R] [Star R] (a x : R) :
    IsOneThreeSixInverse a x = (StarRing.IsOneThreeInverse a x ∧ IsEq6Inverse a x) := (rfl)

@[simp, grind =]
theorem isOneThreeSixInverse_iff [Monoid R] [Star R] {a x : R} :
    IsOneThreeSixInverse a x ↔ a * x * a = a ∧ star (a * x) = a * x ∧ x * a ^ 2 = a := by
  rw [isOneThreeSixInverse_def, StarRing.isOneThreeInverse_iff, isEq6Inverse_iff, and_assoc]

/-- `{1,3}`-inverse projection for `IsOneThreeSixInverse`. -/
lemma IsOneThreeSixInverse.isOneThreeInverse [Monoid R] [Star R] {a x : R}
    (h : IsOneThreeSixInverse a x) : StarRing.IsOneThreeInverse a x :=
  (isOneThreeSixInverse_iff.mp h).1 |> fun h1 ↦
    StarRing.isOneThreeInverse_iff.mpr ⟨h1, (isOneThreeSixInverse_iff.mp h).2.1⟩

/-- `{1,4,8}`-inverse of `a`: `{1,4}`-inverse satisfying `a ^ 2 * x = a`. -/
def IsOneFourEightInverse [Monoid R] [Star R] (a x : R) : Prop :=
  StarRing.IsOneFourInverse a x ∧ IsEq8Inverse a x

/-- Definitional unfolding of `IsOneFourEightInverse`. -/
theorem isOneFourEightInverse_def [Monoid R] [Star R] (a x : R) :
    IsOneFourEightInverse a x = (StarRing.IsOneFourInverse a x ∧ IsEq8Inverse a x) := (rfl)

@[simp, grind =]
theorem isOneFourEightInverse_iff [Monoid R] [Star R] {a x : R} :
    IsOneFourEightInverse a x ↔ a * x * a = a ∧ star (x * a) = x * a ∧ a ^ 2 * x = a := by
  rw [isOneFourEightInverse_def, StarRing.isOneFourInverse_iff, isEq8Inverse_iff, and_assoc]

/-- `{1,4}`-inverse projection for `IsOneFourEightInverse`. -/
lemma IsOneFourEightInverse.isOneFourInverse [Monoid R] [Star R] {a x : R}
    (h : IsOneFourEightInverse a x) : StarRing.IsOneFourInverse a x :=
  StarRing.isOneFourInverse_iff.mpr
    ⟨(isOneFourEightInverse_iff.mp h).1, (isOneFourEightInverse_iff.mp h).2.1⟩

/-- `{1,3,7}`-inverse of `a` (right core inverse): `{1,3}`-inverse satisfying
`a * x ^ 2 = x`. -/
def IsOneThreeSevenInverse [Monoid R] [Star R] (a x : R) : Prop :=
  StarRing.IsOneThreeInverse a x ∧ IsEq7Inverse a x

/-- Definitional unfolding of `IsOneThreeSevenInverse`. -/
theorem isOneThreeSevenInverse_def [Monoid R] [Star R] (a x : R) :
    IsOneThreeSevenInverse a x = (StarRing.IsOneThreeInverse a x ∧ IsEq7Inverse a x) := (rfl)

@[simp, grind =]
theorem isOneThreeSevenInverse_iff [Monoid R] [Star R] {a x : R} :
    IsOneThreeSevenInverse a x ↔ a * x * a = a ∧ star (a * x) = a * x ∧ a * x ^ 2 = x := by
  rw [isOneThreeSevenInverse_def, StarRing.isOneThreeInverse_iff, isEq7Inverse_iff, and_assoc]

/-- `{1,3}`-inverse projection for `IsOneThreeSevenInverse`. -/
lemma IsOneThreeSevenInverse.isOneThreeInverse [Monoid R] [Star R] {a x : R}
    (h : IsOneThreeSevenInverse a x) : StarRing.IsOneThreeInverse a x :=
  StarRing.isOneThreeInverse_iff.mpr
    ⟨(isOneThreeSevenInverse_iff.mp h).1, (isOneThreeSevenInverse_iff.mp h).2.1⟩

/-- `{1,4,9}`-inverse of `a` (left dual core inverse): `{1,4}`-inverse with `x ^ 2 * a = x`. -/
def IsOneFourNineInverse [Monoid R] [Star R] (a x : R) : Prop :=
  StarRing.IsOneFourInverse a x ∧ IsEq9Inverse a x

/-- Definitional unfolding of `IsOneFourNineInverse`. -/
theorem isOneFourNineInverse_def [Monoid R] [Star R] (a x : R) :
    IsOneFourNineInverse a x = (StarRing.IsOneFourInverse a x ∧ IsEq9Inverse a x) := (rfl)

@[simp, grind =]
theorem isOneFourNineInverse_iff [Monoid R] [Star R] {a x : R} :
    IsOneFourNineInverse a x ↔ a * x * a = a ∧ star (x * a) = x * a ∧ x ^ 2 * a = x := by
  rw [isOneFourNineInverse_def, StarRing.isOneFourInverse_iff, isEq9Inverse_iff, and_assoc]

/-- `{1,4}`-inverse projection for `IsOneFourNineInverse`. -/
lemma IsOneFourNineInverse.isOneFourInverse [Monoid R] [Star R] {a x : R}
    (h : IsOneFourNineInverse a x) : StarRing.IsOneFourInverse a x :=
  StarRing.isOneFourInverse_iff.mpr
    ⟨(isOneFourNineInverse_iff.mp h).1, (isOneFourNineInverse_iff.mp h).2.1⟩

/-- Inclusion `a{6,7} ⊆ a{1,2}` in any monoid (`main.tex:351`). -/
theorem isSemigroupInverse_of_isEq6_of_isEq7 [Monoid R] {a x : R}
    (h6 : IsEq6Inverse a x) (h7 : IsEq7Inverse a x) : IsSemigroupInverse a x := by
  rw [isEq6Inverse_iff] at h6
  rw [isEq7Inverse_iff] at h7
  refine isSemigroupInverse_iff.mpr ⟨?_, ?_⟩
  · calc a * x * a = a * x * (x * a ^ 2) := by rw [h6]
      _ = (a * x ^ 2) * a ^ 2 := by simp only [sq, mul_assoc]
      _ = x * a ^ 2 := by rw [h7]
      _ = a := h6
  · calc x * a * x = x * a * (a * x ^ 2) := by rw [h7]
      _ = (x * a ^ 2) * x ^ 2 := by simp only [sq, mul_assoc]
      _ = a * x ^ 2 := by rw [h6]
      _ = x := h7

/-- Inclusion `a{8,9} ⊆ a{1,2}` in any monoid (`main.tex:352–353`). -/
theorem isSemigroupInverse_of_isEq8_of_isEq9 [Monoid R] {a x : R}
    (h8 : IsEq8Inverse a x) (h9 : IsEq9Inverse a x) : IsSemigroupInverse a x := by
  rw [isEq8Inverse_iff] at h8
  rw [isEq9Inverse_iff] at h9
  refine isSemigroupInverse_iff.mpr ⟨?_, ?_⟩
  · calc a * x * a = (a ^ 2 * x) * x * a := by rw [h8]
      _ = a ^ 2 * (x ^ 2 * a) := by simp only [sq, mul_assoc]
      _ = a ^ 2 * x := by rw [h9]
      _ = a := h8
  · calc x * a * x = (x ^ 2 * a) * a * x := by rw [h9]
      _ = x ^ 2 * (a ^ 2 * x) := by simp only [sq, mul_assoc]
      _ = x ^ 2 * a := by rw [h8]
      _ = x := h9

/-- Equivalence between `StarRing.IsCoreInverseOf a x` and `{1,2,3,6,7}` equations. -/
theorem isCoreInverseOf_iff_isOneThreeSevenInverse_isEq6 [Monoid R] [StarMul R] {a x : R} :
    StarRing.IsCoreInverseOf a x ↔ IsOneThreeSevenInverse a x ∧ IsEq6Inverse a x := by
  rw [StarRing.isCoreInverseOf_iff, isOneThreeSevenInverse_iff, isEq6Inverse_iff]
  refine ⟨fun ⟨h1, _, h3, h6, h7⟩ ↦ ⟨⟨h1, h3, h7⟩, h6⟩, fun ⟨⟨_, h3, h7⟩, h6⟩ ↦ ?_⟩
  have h12 := isSemigroupInverse_of_isEq6_of_isEq7 (isEq6Inverse_iff.mpr h6)
    (isEq7Inverse_iff.mpr h7)
  rw [isSemigroupInverse_iff] at h12
  exact ⟨h12.1, h12.2, h3, h6, h7⟩

/-- Equivalence between `StarRing.IsDualCoreInverseOf a x` and `{1,2,4,8,9}` equations. -/
theorem isDualCoreInverseOf_iff_isOneFourNineInverse_isEq8 [Monoid R] [StarMul R] {a x : R} :
    StarRing.IsDualCoreInverseOf a x ↔ IsOneFourNineInverse a x ∧ IsEq8Inverse a x := by
  rw [StarRing.isDualCoreInverseOf_iff, isOneFourNineInverse_iff, isEq8Inverse_iff]
  refine ⟨fun ⟨h1, _, h4, h8, h9⟩ ↦ ⟨⟨h1, h4, h9⟩, h8⟩, fun ⟨⟨_, h4, h9⟩, h8⟩ ↦ ?_⟩
  have h12 := isSemigroupInverse_of_isEq8_of_isEq9 (isEq8Inverse_iff.mpr h8)
    (isEq9Inverse_iff.mpr h9)
  rw [isSemigroupInverse_iff] at h12
  exact ⟨h12.1, h12.2, h4, h8, h9⟩

/-- When `x` commutes with `a` (`x ∈ a{5}`), `(1^k)` is equivalent to `(^k 1)`
(`main.tex:313–314`). -/
theorem isLeftPowOneInverse_iff_isRightPowOneInverse_of_commute [Monoid R] {a x : R}
    (hcomm : Commute a x) (k : ℕ) :
    IsLeftPowOneInverse a x k ↔ IsRightPowOneInverse a x k := by
  rw [isLeftPowOneInverse_iff, isRightPowOneInverse_iff, (hcomm.pow_left (k + 1)).eq]

end EquationsAndInverses

/-! ### Section 2.1: Well-known ideal and annihilator equalities -/

section BasicIdealEqualities

variable {R : Type*} [Ring R]

/-- Section 2.1(1): for an inner inverse `x` of `a`, `a * x * R = a * R`, `rann(x * a) = rann(a)`,
`lann(a * x) = lann(a)`, and `R * x * a = R * a`. -/
theorem isInnerInverse_ideal_annihilator_eqs {a x : R} (hx : IsInnerInverse a x) :
    Submodule.span Rᵐᵒᵖ ({a * x} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
      Ring.elemRightAnnihilator (x * a) = Ring.elemRightAnnihilator a ∧
      Ring.elemLeftAnnihilator (a * x) = Ring.elemLeftAnnihilator a ∧
      Submodule.span R ({x * a} : Set R) = Submodule.span R ({a} : Set R) :=
  ⟨hx.span_right_eq_span_mul_right.symm, Ring.rightAnnihilator_mul_of_isInnerInverse hx,
    Ring.leftAnnihilator_mul_of_isInnerInverse hx, hx.span_left_eq_span_mul_left.symm⟩

/-- Section 2.1(2): for an outer inverse `x` of `a`, `rann(a * x) = rann(x)`,
`x * a * R = x * R`, `R * a * x = R * x`, and `lann(x * a) = lann(x)`. -/
theorem IsOuterInverse.ideal_annihilator_eqs {a x : R} (hx : IsOuterInverse a x) :
    Ring.elemRightAnnihilator (a * x) = Ring.elemRightAnnihilator x ∧
      Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({x} : Set R) ∧
      Submodule.span R ({a * x} : Set R) = Submodule.span R ({x} : Set R) ∧
      Ring.elemLeftAnnihilator (x * a) = Ring.elemLeftAnnihilator x := by
  have hx' : IsInnerInverse x a := by rwa [← isOuterInverse_def]
  have h := isInnerInverse_ideal_annihilator_eqs hx'
  exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Section 2.1(3): for a Drazin inverse `x` of `a` of index `k ≤ l`, all four principal and
annihilator ideal chains agree on `a * x`, `x * a`, `x`, and `a ^ l`. -/
theorem isDrazinInverseOf_ideal_annihilator_eqs {a x : R} {k l : ℕ}
    (hx : IsDrazinInverseOf a x k) (hkl : k ≤ l) :
    Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a * x} : Set R) ∧
      Submodule.span Rᵐᵒᵖ ({a * x} : Set R) = Submodule.span Rᵐᵒᵖ ({x} : Set R) ∧
      Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R) ∧
      Ring.elemRightAnnihilator (a * x) = Ring.elemRightAnnihilator (x * a) ∧
      Ring.elemRightAnnihilator (x * a) = Ring.elemRightAnnihilator x ∧
      Ring.elemRightAnnihilator x = Ring.elemRightAnnihilator (a ^ l) ∧
      Submodule.span R ({a * x} : Set R) = Submodule.span R ({x * a} : Set R) ∧
      Submodule.span R ({x * a} : Set R) = Submodule.span R ({x} : Set R) ∧
      Submodule.span R ({x} : Set R) = Submodule.span R ({a ^ l} : Set R) ∧
      Ring.elemLeftAnnihilator (a * x) = Ring.elemLeftAnnihilator (x * a) ∧
      Ring.elemLeftAnnihilator (x * a) = Ring.elemLeftAnnihilator x ∧
      Ring.elemLeftAnnihilator x = Ring.elemLeftAnnihilator (a ^ l) := by
  have hcomm : a * x = x * a := hx.commute.eq
  have hxax : IsOuterInverse a x := isOuterInverse_iff.mpr hx.mul_self
  have hpow : a ^ (l + 1) * x = a ^ l := hx.pow_succ_mul_eq_pow hkl
  have hm := hxax.ideal_annihilator_eqs
  have hright_x_al :
      Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R) := by
    refine le_antisymm ?_ ?_
    · exact span_singleton_right_le_iff.mpr
        ⟨x ^ (l + 1), by simpa only [← hcomm] using
          (eq_pow_mul_pow_succ_of_commute_of_mul_self hx.commute hx.mul_self l)⟩
    · refine span_singleton_right_le_iff.mpr ⟨a ^ (l + 1), ?_⟩
      calc a ^ l = a ^ (l + 1) * x := hpow.symm
        _ = x * a ^ (l + 1) := (hx.commute.pow_left (l + 1)).eq
  have hleft_x_al :
      Submodule.span R ({x} : Set R) = Submodule.span R ({a ^ l} : Set R) := by
    refine le_antisymm ?_ ?_
    · exact span_singleton_left_le_iff.mpr
        ⟨x ^ (l + 1), eq_pow_succ_mul_pow_of_commute_of_mul_self hx.commute hx.mul_self l⟩
    · exact span_singleton_left_le_iff.mpr ⟨a ^ (l + 1), hpow.symm⟩
  have hrann_x_al : Ring.elemRightAnnihilator x = Ring.elemRightAnnihilator (a ^ l) :=
    rightAnnihilator_eq_of_span_left_eq hleft_x_al
  have hlann_x_al : Ring.elemLeftAnnihilator x = Ring.elemLeftAnnihilator (a ^ l) :=
    leftAnnihilator_eq_of_span_right_eq hright_x_al
  refine ⟨by rw [hcomm], ?_, hright_x_al, by rw [hcomm], ?_, hrann_x_al, by rw [hcomm],
    ?_, hleft_x_al, by rw [hcomm], hm.2.2.2, hlann_x_al⟩
  · rw [hcomm]; exact hm.2.1
  · rw [← hcomm]; exact hm.1
  · rw [← hcomm]; exact hm.2.2.1

/-- Section 2.1(3) (`main.tex:370–376`) in canonical `drazinInverse` / `posDrazinIndex` form:
for a Drazin invertible element `a` with positive Drazin index `posDrazinIndex a ≤ l`, all four
principal and annihilator ideal chains agree on `a * drazinInverse a`, `drazinInverse a * a`,
`drazinInverse a`, and `a ^ l`. -/
theorem IsDrazinInvertible.ideal_annihilator_eqs {a : R} (ha : IsDrazinInvertible a) {l : ℕ}
    (hl : posDrazinIndex a ≤ l) :
    Submodule.span Rᵐᵒᵖ ({drazinInverse a * a} : Set R) =
        Submodule.span Rᵐᵒᵖ ({a * drazinInverse a} : Set R) ∧
      Submodule.span Rᵐᵒᵖ ({a * drazinInverse a} : Set R) =
        Submodule.span Rᵐᵒᵖ ({drazinInverse a} : Set R) ∧
      Submodule.span Rᵐᵒᵖ ({drazinInverse a} : Set R) =
        Submodule.span Rᵐᵒᵖ ({a ^ l} : Set R) ∧
      Ring.elemRightAnnihilator (a * drazinInverse a) =
        Ring.elemRightAnnihilator (drazinInverse a * a) ∧
      Ring.elemRightAnnihilator (drazinInverse a * a) =
        Ring.elemRightAnnihilator (drazinInverse a) ∧
      Ring.elemRightAnnihilator (drazinInverse a) =
        Ring.elemRightAnnihilator (a ^ l) ∧
      Submodule.span R ({a * drazinInverse a} : Set R) =
        Submodule.span R ({drazinInverse a * a} : Set R) ∧
      Submodule.span R ({drazinInverse a * a} : Set R) =
        Submodule.span R ({drazinInverse a} : Set R) ∧
      Submodule.span R ({drazinInverse a} : Set R) =
        Submodule.span R ({a ^ l} : Set R) ∧
      Ring.elemLeftAnnihilator (a * drazinInverse a) =
        Ring.elemLeftAnnihilator (drazinInverse a * a) ∧
      Ring.elemLeftAnnihilator (drazinInverse a * a) =
        Ring.elemLeftAnnihilator (drazinInverse a) ∧
      Ring.elemLeftAnnihilator (drazinInverse a) =
        Ring.elemLeftAnnihilator (a ^ l) :=
  isDrazinInverseOf_ideal_annihilator_eqs ha.isDrazinInverseOf_posDrazinIndex hl

end BasicIdealEqualities

/-! ### Section 2.2: Set annihilators, multiplication maps, orthogonality, Lemmas 2.2–2.9 -/

section SetAnnihilatorsAndMulMaps

variable {R : Type*} [Ring R]

/-- `Ring.leftAnnihilator {a}` equals `Ring.elemLeftAnnihilator a`. -/
@[simp]
theorem leftAnnihilator_singleton (a : R) :
    Ring.leftAnnihilator ({a} : Set R) = Ring.elemLeftAnnihilator a := by
  ext r
  rw [Ring.mem_leftAnnihilator, Ring.mem_leftAnnihilator_iff]
  exact ⟨fun h ↦ h a rfl, fun h s hs ↦ by rw [Set.mem_singleton_iff.mp hs, h]⟩

/-- `Ring.rightAnnihilator {a}` equals `Ring.elemRightAnnihilator a`. -/
@[simp]
theorem rightAnnihilator_singleton (a : R) :
    Ring.rightAnnihilator ({a} : Set R) = Ring.elemRightAnnihilator a := by
  ext r
  rw [Ring.mem_rightAnnihilator, Ring.mem_rightAnnihilator_iff]
  exact ⟨fun h ↦ h a rfl, fun h s hs ↦ by rw [Set.mem_singleton_iff.mp hs, h]⟩

/-- Left annihilator of a principal right ideal `a * R` equals `Ring.elemLeftAnnihilator a`. -/
theorem leftAnnihilator_span_singleton_right (a : R) :
    Ring.leftAnnihilator (Submodule.span Rᵐᵒᵖ ({a} : Set R) : Set R) =
      Ring.elemLeftAnnihilator a := by
  ext r
  rw [Ring.mem_leftAnnihilator, Ring.mem_leftAnnihilator_iff]
  refine ⟨fun h ↦ h a (Submodule.subset_span rfl), fun h s hs ↦ ?_⟩
  obtain ⟨t, rfl⟩ := mem_span_singleton_right_iff.mp hs
  rw [← mul_assoc, h, zero_mul]

/-- Right annihilator of a principal left ideal `R * a` equals `Ring.elemRightAnnihilator a`. -/
theorem rightAnnihilator_span_singleton_left (a : R) :
    Ring.rightAnnihilator (Submodule.span R ({a} : Set R) : Set R) =
      Ring.elemRightAnnihilator a := by
  ext r
  rw [Ring.mem_rightAnnihilator, Ring.mem_rightAnnihilator_iff]
  refine ⟨fun h ↦ h a (Submodule.subset_span rfl), fun h s hs ↦ ?_⟩
  obtain ⟨t, rfl⟩ := mem_span_singleton_left_iff.mp hs
  rw [mul_assoc, h, mul_zero]

/-- Range of $\varphi_a(x) = a x$ equals the principal right ideal $a R$ as an `AddSubgroup R`. -/
@[scoped simp]
theorem range_mulLeft_eq_span_right (a : R) :
    (AddMonoidHom.mulLeft a).range = (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup := by
  ext y
  rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, mem_span_singleton_right_iff]
  exact exists_congr fun r ↦ by simp

/-- Kernel of $\varphi_a(x) = a x$ equals $\mathrm{rann}(a)$ as an `AddSubgroup R`. -/
@[scoped simp]
theorem ker_mulLeft_eq_rightAnnihilator (a : R) :
    (AddMonoidHom.mulLeft a).ker = (Ring.elemRightAnnihilator a).toAddSubgroup := by
  ext y
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Ring.mem_rightAnnihilator_iff]
  rfl

/-- Range of ${}_a\varphi(x) = x a$ equals the principal left ideal $R a$ as an `AddSubgroup R`. -/
@[scoped simp]
theorem range_mulRight_eq_span_left (a : R) :
    (AddMonoidHom.mulRight a).range = (Submodule.span R ({a} : Set R)).toAddSubgroup := by
  ext y
  rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, mem_span_singleton_left_iff]
  exact exists_congr fun r ↦ by simp

/-- Kernel of ${}_a\varphi(x) = x a$ equals $\mathrm{lann}(a)$ as an `AddSubgroup R`. -/
@[scoped simp]
theorem ker_mulRight_eq_leftAnnihilator (a : R) :
    (AddMonoidHom.mulRight a).ker = (Ring.elemLeftAnnihilator a).toAddSubgroup := by
  ext y
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Ring.mem_leftAnnihilator_iff]
  rfl

/-- Section 2.2 (`L invertible`): `a` is a unit iff `a * R = ⊤ ∧ rann(a) = ⊥` iff
`R * a = ⊤ ∧ lann(a) = ⊥`. -/
theorem isUnit_tfae (a : R) :
    List.TFAE
      [IsUnit a,
       Submodule.span Rᵐᵒᵖ ({a} : Set R) = ⊤ ∧ Ring.elemRightAnnihilator a = ⊥,
       Submodule.span R ({a} : Set R) = ⊤ ∧ Ring.elemLeftAnnihilator a = ⊥] := by
  tfae_have 1 → 2
  | ⟨u, hu⟩ => by
    subst hu
    exact ⟨eq_top_iff.mpr fun r _ ↦ mem_span_singleton_right_iff.mpr
      ⟨(↑u⁻¹ : R) * r, by simp [← mul_assoc]⟩, Ring.rightAnnihilator_coe_unit u⟩
  tfae_have 2 → 1
  | ⟨hR, hker⟩ => by
    obtain ⟨b, hb⟩ := mem_span_singleton_right_iff.mp (hR ▸ Submodule.mem_top : (1 : R) ∈ _)
    refine ⟨⟨a, b, hb, ?_⟩, rfl⟩
    have hmem : b * a - 1 ∈ Ring.elemRightAnnihilator a := by
      rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, ← mul_assoc, hb, one_mul, sub_self]
    rw [hker, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem
  tfae_have 1 → 3
  | ⟨u, hu⟩ => by
    subst hu
    exact ⟨eq_top_iff.mpr fun r _ ↦ mem_span_singleton_left_iff.mpr
      ⟨r * (↑u⁻¹ : R), by simp [mul_assoc]⟩, Ring.leftAnnihilator_coe_unit u⟩
  tfae_have 3 → 1
  | ⟨hL, hker⟩ => by
    obtain ⟨b, hb⟩ := mem_span_singleton_left_iff.mp (hL ▸ Submodule.mem_top : (1 : R) ∈ _)
    refine ⟨⟨a, b, ?_, hb⟩, rfl⟩
    have hmem : a * b - 1 ∈ Ring.elemLeftAnnihilator a := by
      rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, mul_assoc, hb, mul_one, sub_self]
    rw [hker, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem
  tfae_finish

/-- Section 2.2 (`L igualdad idempotentes`(1)): for an idempotent `p`,
`p * R = rann(1 - p)` and `R * p = lann(1 - p)`. -/
theorem isIdempotentElem_span_eq_annihilator_one_sub {p : R} (hp : IsIdempotentElem p) :
    Submodule.span Rᵐᵒᵖ ({p} : Set R) = Ring.elemRightAnnihilator (1 - p) ∧
      Submodule.span R ({p} : Set R) = Ring.elemLeftAnnihilator (1 - p) :=
  ⟨hp.rightAnnihilator_one_sub_eq_span.symm, hp.leftAnnihilator_one_sub_eq_span.symm⟩

/-- Section 2.2 (`L igualdad idempotentes`(2) right): for idempotent `q` and any `p`,
`p * R ≤ q * R ↔ lann(q) ≤ lann(p)`. -/
theorem isIdempotentElem_span_right_le_iff_leftAnnihilator_le {p q : R}
    (hq : IsIdempotentElem q) :
    Submodule.span Rᵐᵒᵖ ({p} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({q} : Set R) ↔
      Ring.elemLeftAnnihilator q ≤ Ring.elemLeftAnnihilator p := by
  refine ⟨leftAnnihilator_anti_of_span_right_le, fun h ↦ ?_⟩
  have h1q : 1 - q ∈ Ring.elemLeftAnnihilator q := by
    rw [hq.leftAnnihilator_eq_span_one_sub]; exact Submodule.subset_span rfl
  have h1qp := Ring.mem_leftAnnihilator_iff.mp (h h1q)
  rw [sub_mul, one_mul, sub_eq_zero] at h1qp
  exact span_singleton_right_le_iff.mpr ⟨p, h1qp⟩

/-- Section 2.2 (`L igualdad idempotentes`(2) left): for idempotent `q` and any `p`,
`R * p ≤ R * q ↔ rann(q) ≤ rann(p)`. -/
theorem isIdempotentElem_span_left_le_iff_rightAnnihilator_le {p q : R}
    (hq : IsIdempotentElem q) :
    Submodule.span R ({p} : Set R) ≤ Submodule.span R ({q} : Set R) ↔
      Ring.elemRightAnnihilator q ≤ Ring.elemRightAnnihilator p := by
  refine ⟨rightAnnihilator_anti_of_span_left_le, fun h ↦ ?_⟩
  have h1q : 1 - q ∈ Ring.elemRightAnnihilator q := by
    rw [hq.rightAnnihilator_eq_span_one_sub]; exact Submodule.subset_span rfl
  have hq1p := Ring.mem_rightAnnihilator_iff.mp (h h1q)
  rw [mul_sub, mul_one, sub_eq_zero] at hq1p
  exact span_singleton_left_le_iff.mpr ⟨p, hq1p⟩

/-- Section 2.2 (`L igualdad idempotentes`(3)): two idempotents `p, q` are equal iff
`q * R ≤ p * R ∧ rann(q) ≤ rann(p)`. -/
theorem isIdempotentElem_eq_iff {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    q = p ↔
      Submodule.span Rᵐᵒᵖ ({q} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({p} : Set R) ∧
        Ring.elemRightAnnihilator q ≤ Ring.elemRightAnnihilator p := by
  refine ⟨fun h ↦ by subst h; exact ⟨le_rfl, le_rfl⟩, fun ⟨hspan, hann⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := span_singleton_right_le_iff.mp hspan
  have hpq : p * q = q := by
    calc p * q = p * (p * r) := by rw [hr]
      _ = (p * p) * r := (mul_assoc p p r).symm
      _ = p * r := by rw [hp.eq]
      _ = q := hr.symm
  have h1q : 1 - q ∈ Ring.elemRightAnnihilator q := by
    rw [hq.rightAnnihilator_eq_span_one_sub]; exact Submodule.subset_span rfl
  have hp1q := Ring.mem_rightAnnihilator_iff.mp (hann h1q)
  rw [mul_sub, mul_one, sub_eq_zero] at hp1q
  exact hpq.symm.trans hp1q.symm

/-- Left-ideal/annihilator counterpart of `isIdempotentElem_eq_iff`: two idempotents `p, q` are
equal iff `R * q ≤ R * p ∧ lann(q) ≤ lann(p)`. -/
theorem isIdempotentElem_eq_iff_left {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    q = p ↔
      Submodule.span R ({q} : Set R) ≤ Submodule.span R ({p} : Set R) ∧
        Ring.elemLeftAnnihilator q ≤ Ring.elemLeftAnnihilator p := by
  refine ⟨fun h ↦ by subst h; exact ⟨le_rfl, le_rfl⟩, fun ⟨hspan, hann⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := span_singleton_left_le_iff.mp hspan
  have hqp : q * p = q := by
    calc q * p = (r * p) * p := by rw [hr]
      _ = r * (p * p) := mul_assoc r p p
      _ = r * p := by rw [hp.eq]
      _ = q := hr.symm
  have h1q : 1 - q ∈ Ring.elemLeftAnnihilator q := by
    rw [hq.leftAnnihilator_eq_span_one_sub]; exact Submodule.subset_span rfl
  have h1qp := Ring.mem_leftAnnihilator_iff.mp (hann h1q)
  rw [sub_mul, one_mul, sub_eq_zero] at h1qp
  exact hqp.symm.trans h1qp.symm

/-- Section 2.2 (`L L 2.5 RDD (2014b)` (1)): `a * R ≤ b * R` implies `lann(b) ≤ lann(a)`. -/
theorem elemLeftAnnihilator_le_of_span_right_le {a b : R}
    (h : Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    Ring.elemLeftAnnihilator b ≤ Ring.elemLeftAnnihilator a :=
  leftAnnihilator_anti_of_span_right_le h

/-- Section 2.2 (`L L 2.5 RDD (2014b)` (1)–(2)): regular principal-right-ideal / left-annihilator
inclusion equivalence. -/
theorem span_right_le_iff_leftAnnihilator_le {a b : R} (hb : IsVonNeumannRegularElem b) :
    Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({b} : Set R) ↔
      Ring.elemLeftAnnihilator b ≤ Ring.elemLeftAnnihilator a :=
  hb.span_right_le_iff_leftAnnihilator_le

/-- Section 2.2 (`L L 2.5 RDD (2014b)` (3)): `R * a ≤ R * b` implies `rann(b) ≤ rann(a)`. -/
theorem elemRightAnnihilator_le_of_span_left_le {a b : R}
    (h : Submodule.span R ({a} : Set R) ≤ Submodule.span R ({b} : Set R)) :
    Ring.elemRightAnnihilator b ≤ Ring.elemRightAnnihilator a :=
  rightAnnihilator_anti_of_span_left_le h

/-- Section 2.2 (`L L 2.5 RDD (2014b)` (3)–(4)): regular principal-left-ideal / right-annihilator
inclusion equivalence. -/
theorem span_left_le_iff_rightAnnihilator_le {a b : R} (hb : IsVonNeumannRegularElem b) :
    Submodule.span R ({a} : Set R) ≤ Submodule.span R ({b} : Set R) ↔
      Ring.elemRightAnnihilator b ≤ Ring.elemRightAnnihilator a :=
  hb.span_left_le_iff_rightAnnihilator_le

/-- Section 2.2 (`L a1novac aR subset bR b1novac`(1)): if `b` is regular, `rann(b) ≤ rann(a)`,
and `R * b ≤ R * a`, then `a` is regular. -/
theorem isVonNeumannRegularElem_of_rightAnnihilator_le_of_span_left_le {a b : R}
    (hb : IsVonNeumannRegularElem b)
    (hann : Ring.elemRightAnnihilator b ≤ Ring.elemRightAnnihilator a)
    (hspan : Submodule.span R ({b} : Set R) ≤ Submodule.span R ({a} : Set R)) :
    IsVonNeumannRegularElem a := by
  obtain ⟨x, hx⟩ := hb
  have hmem : 1 - x * b ∈ Ring.elemRightAnnihilator b := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, ← mul_assoc, hx.eq, sub_self]
  have ha : a * (1 - x * b) = 0 := Ring.mem_rightAnnihilator_iff.mp (hann hmem)
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at ha
  obtain ⟨r, hr⟩ := span_singleton_left_le_iff.mp hspan
  refine ⟨x * r, isInnerInverse_iff.mpr ?_⟩
  calc a * (x * r) * a = a * x * (r * a) := by simp only [mul_assoc]
    _ = a * x * b := by rw [← hr]
    _ = a := ha.symm

/-- Section 2.2 (`L a1novac aR subset bR b1novac`(2)): if `b` is regular, `lann(b) ≤ lann(a)`,
and `b * R ≤ a * R`, then `a` is regular. -/
theorem isVonNeumannRegularElem_of_leftAnnihilator_le_of_span_right_le {a b : R}
    (hb : IsVonNeumannRegularElem b)
    (hann : Ring.elemLeftAnnihilator b ≤ Ring.elemLeftAnnihilator a)
    (hspan : Submodule.span Rᵐᵒᵖ ({b} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a} : Set R)) :
    IsVonNeumannRegularElem a := by
  obtain ⟨x, hx⟩ := hb
  have hmem : 1 - b * x ∈ Ring.elemLeftAnnihilator b := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hx.eq, sub_self]
  have ha : (1 - b * x) * a = 0 := Ring.mem_leftAnnihilator_iff.mp (hann hmem)
  rw [sub_mul, one_mul, mul_assoc, sub_eq_zero] at ha
  obtain ⟨r, hr⟩ := span_singleton_right_le_iff.mp hspan
  refine ⟨r * x, isInnerInverse_iff.mpr ?_⟩
  calc a * (r * x) * a = (a * r) * (x * a) := by simp only [mul_assoc]
    _ = b * (x * a) := by rw [← hr]
    _ = a := ha.symm

/-- Section 2.2 (`L a1neqemptyset`(1)): when `b` is regular and `rann(a) = rann(b)`,
`R * b ≤ R * a ↔ IsVonNeumannRegularElem a`. -/
theorem span_left_le_iff_isVonNeumannRegularElem_of_rightAnnihilator_eq {a b : R}
    (hb : IsVonNeumannRegularElem b)
    (hann : Ring.elemRightAnnihilator a = Ring.elemRightAnnihilator b) :
    Submodule.span R ({b} : Set R) ≤ Submodule.span R ({a} : Set R) ↔
      IsVonNeumannRegularElem a :=
  ⟨fun hspan ↦ isVonNeumannRegularElem_of_rightAnnihilator_le_of_span_left_le hb hann.ge hspan,
    fun ha ↦ ha.span_left_le_of_rightAnnihilator_le hann.le⟩

/-- Section 2.2 (`L a1neqemptyset`(2)): when `b` is regular and `lann(a) = lann(b)`,
`b * R ≤ a * R ↔ IsVonNeumannRegularElem a`. -/
theorem span_right_le_iff_isVonNeumannRegularElem_of_leftAnnihilator_eq {a b : R}
    (hb : IsVonNeumannRegularElem b)
    (hann : Ring.elemLeftAnnihilator a = Ring.elemLeftAnnihilator b) :
    Submodule.span Rᵐᵒᵖ ({b} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a} : Set R) ↔
      IsVonNeumannRegularElem a :=
  ⟨fun hspan ↦ isVonNeumannRegularElem_of_leftAnnihilator_le_of_span_right_le hb hann.ge hspan,
    fun ha ↦ ha.span_right_le_of_leftAnnihilator_le hann.le⟩

/-- Star duality for principal ideals (`main.tex:479–481`):
`a * R ≤ b * R ↔ R * star a ≤ R * star b`. -/
theorem span_right_le_iff_span_left_star_le [StarRing R] {a b : R} :
    Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({b} : Set R) ↔
      Submodule.span R ({star a} : Set R) ≤ Submodule.span R ({star b} : Set R) := by
  rw [span_singleton_right_le_iff, span_singleton_left_le_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨star r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨star r, ?_⟩⟩
  · simpa only [star_mul] using congrArg star hr
  · simpa only [star_mul, star_star] using congrArg star hr

/-- Star duality for annihilator ideals (`main.tex:481–483`):
`rann(a) ≤ rann(b) ↔ lann(star a) ≤ lann(star b)`. -/
theorem rightAnnihilator_le_iff_leftAnnihilator_star_le [StarRing R] {a b : R} :
    Ring.elemRightAnnihilator a ≤ Ring.elemRightAnnihilator b ↔
      Ring.elemLeftAnnihilator (star a) ≤ Ring.elemLeftAnnihilator (star b) := by
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · rw [Ring.mem_leftAnnihilator_iff] at hr ⊢
    have har : a * star r = 0 := by
      simpa only [star_mul, star_star, star_zero] using congrArg star hr
    have hbr := Ring.mem_rightAnnihilator_iff.mp (h har)
    simpa only [star_mul, star_star, star_zero] using congrArg star hbr
  · rw [Ring.mem_rightAnnihilator_iff] at hr ⊢
    have hsar : star r * star a = 0 := by
      simpa only [star_mul, star_zero] using congrArg star hr
    have hsbr := Ring.mem_leftAnnihilator_iff.mp (h hsar)
    simpa only [star_mul, star_star, star_zero] using congrArg star hsbr

/-- Star duality for principal left ideals: `R * a ≤ R * b ↔ star a * R ≤ star b * R`. -/
theorem span_left_le_iff_span_right_star_le [StarRing R] {a b : R} :
    Submodule.span R ({a} : Set R) ≤ Submodule.span R ({b} : Set R) ↔
      Submodule.span Rᵐᵒᵖ ({star a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({star b} : Set R) := by
  simpa only [star_star] using
    (span_right_le_iff_span_left_star_le (a := star a) (b := star b)).symm

/-- Star duality for left annihilators: `lann(a) ≤ lann(b) ↔ rann(star a) ≤ rann(star b)`. -/
theorem leftAnnihilator_le_iff_rightAnnihilator_star_le [StarRing R] {a b : R} :
    Ring.elemLeftAnnihilator a ≤ Ring.elemLeftAnnihilator b ↔
      Ring.elemRightAnnihilator (star a) ≤ Ring.elemRightAnnihilator (star b) := by
  simpa only [star_star] using
    (rightAnnihilator_le_iff_leftAnnihilator_star_le (a := star a) (b := star b)).symm

end SetAnnihilatorsAndMulMaps

section StarOrthogonality

variable {R : Type*}

private lemma star_zero_of_semigroupWithZero [SemigroupWithZero R] [StarMul R] :
    star (0 : R) = 0 := by
  calc star (0 : R) = star (0 * star 0) := by rw [zero_mul]
    _ = star (star 0) * star 0 := star_mul 0 (star 0)
    _ = 0 * star 0 := by rw [star_star]
    _ = 0 := zero_mul (star 0)

/-- Section 2.2 (`Def 2.7`): right orthogonality $a \perp_r b$, meaning $a^* b = 0$. -/
def RightOrtho [Mul R] [Zero R] [Star R] (a b : R) : Prop :=
  star a * b = 0

/-- Definitional unfolding of `RightOrtho`. -/
theorem rightOrtho_def [Mul R] [Zero R] [Star R] (a b : R) :
    RightOrtho a b = (star a * b = 0) := (rfl)

@[simp, grind =]
theorem rightOrtho_iff [Mul R] [Zero R] [Star R] {a b : R} :
    RightOrtho a b ↔ star a * b = 0 := Iff.rfl

/-- Right orthogonality is symmetric in a `StarSemigroup` with zero. -/
theorem RightOrtho.symm [SemigroupWithZero R] [StarMul R] {a b : R} (h : RightOrtho a b) :
    RightOrtho b a := by
  have hst := congrArg star (rightOrtho_iff.mp h)
  rw [star_mul, star_star, star_zero_of_semigroupWithZero] at hst
  exact rightOrtho_iff.mpr hst

/-- Section 2.2 (`Def 2.7`): left orthogonality $a \perp_l b$, meaning $a b^* = 0$. -/
def LeftOrtho [Mul R] [Zero R] [Star R] (a b : R) : Prop :=
  a * star b = 0

/-- Definitional unfolding of `LeftOrtho`. -/
theorem leftOrtho_def [Mul R] [Zero R] [Star R] (a b : R) :
    LeftOrtho a b = (a * star b = 0) := (rfl)

@[simp, grind =]
theorem leftOrtho_iff [Mul R] [Zero R] [Star R] {a b : R} :
    LeftOrtho a b ↔ a * star b = 0 := Iff.rfl

/-- Left orthogonality is symmetric in a `StarSemigroup` with zero. -/
theorem LeftOrtho.symm [SemigroupWithZero R] [StarMul R] {a b : R} (h : LeftOrtho a b) :
    LeftOrtho b a := by
  have hst := congrArg star (leftOrtho_iff.mp h)
  rw [star_mul, star_star, star_zero_of_semigroupWithZero] at hst
  exact leftOrtho_iff.mpr hst

/-- Subset right orthogonality $S \perp_r T$: every pair $(s, t) \in S \times T$ satisfies
$s^* t = 0$. -/
def SetRightOrtho [Mul R] [Zero R] [Star R] (S T : Set R) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, RightOrtho s t

/-- Definitional unfolding of `SetRightOrtho`. -/
theorem setRightOrtho_def [Mul R] [Zero R] [Star R] (S T : Set R) :
    SetRightOrtho S T = ∀ s ∈ S, ∀ t ∈ T, RightOrtho s t := (rfl)

@[simp, grind =]
theorem setRightOrtho_iff [Mul R] [Zero R] [Star R] {S T : Set R} :
    SetRightOrtho S T ↔ ∀ s ∈ S, ∀ t ∈ T, star s * t = 0 := Iff.rfl

/-- Subset right orthogonality is symmetric in a `StarSemigroup` with zero. -/
theorem SetRightOrtho.symm [SemigroupWithZero R] [StarMul R] {S T : Set R}
    (h : SetRightOrtho S T) : SetRightOrtho T S :=
  fun t ht s hs ↦ (h s hs t ht).symm

/-- Subset left orthogonality $S \perp_l T$: every pair $(s, t) \in S \times T$ satisfies
$s t^* = 0$. -/
def SetLeftOrtho [Mul R] [Zero R] [Star R] (S T : Set R) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, LeftOrtho s t

/-- Definitional unfolding of `SetLeftOrtho`. -/
theorem setLeftOrtho_def [Mul R] [Zero R] [Star R] (S T : Set R) :
    SetLeftOrtho S T = ∀ s ∈ S, ∀ t ∈ T, LeftOrtho s t := (rfl)

@[simp, grind =]
theorem setLeftOrtho_iff [Mul R] [Zero R] [Star R] {S T : Set R} :
    SetLeftOrtho S T ↔ ∀ s ∈ S, ∀ t ∈ T, s * star t = 0 := Iff.rfl

/-- Subset left orthogonality is symmetric in a `StarSemigroup` with zero. -/
theorem SetLeftOrtho.symm [SemigroupWithZero R] [StarMul R] {S T : Set R}
    (h : SetLeftOrtho S T) : SetLeftOrtho T S :=
  fun t ht s hs ↦ (h s hs t ht).symm

variable [Ring R] [StarRing R]

/-- Section 2.2 (`L aR a0 ortogonales`(1)): $a \mathcal{R} \perp_r \mathrm{rann}(a^*)$. -/
theorem setRightOrtho_span_right_rightAnnihilator_star (a : R) :
    SetRightOrtho (Submodule.span Rᵐᵒᵖ ({a} : Set R) : Set R)
      (Ring.elemRightAnnihilator (star a) : Set R) := by
  intro x hx y hy
  obtain ⟨r, rfl⟩ := mem_span_singleton_right_iff.mp hx
  rw [SetLike.mem_coe, Ring.mem_rightAnnihilator_iff] at hy
  rw [rightOrtho_iff, star_mul, mul_assoc, hy, mul_zero]

/-- Section 2.2 (`L aR a0 ortogonales`(2)): if $a^* = a$, then
$a \mathcal{R} \perp_r \mathrm{rann}(a)$. -/
theorem IsSelfAdjoint.setRightOrtho_span_right_rightAnnihilator {a : R} (ha : IsSelfAdjoint a) :
    SetRightOrtho (Submodule.span Rᵐᵒᵖ ({a} : Set R) : Set R)
      (Ring.elemRightAnnihilator a : Set R) := by
  simpa only [ha.star_eq] using setRightOrtho_span_right_rightAnnihilator_star a

/-- Section 2.2 (`L aR a0 ortogonales`(3)): if $a^2 = a$ and
$a \mathcal{R} \perp_r \mathrm{rann}(a)$, then $a$ is self-adjoint. -/
theorem IsIdempotentElem.isSelfAdjoint_of_setRightOrtho {a : R} (ha : IsIdempotentElem a)
    (h : SetRightOrtho (Submodule.span Rᵐᵒᵖ ({a} : Set R) : Set R)
      (Ring.elemRightAnnihilator a : Set R)) :
    IsSelfAdjoint a := by
  have ha_mem : a ∈ (Submodule.span Rᵐᵒᵖ ({a} : Set R) : Set R) := Submodule.subset_span rfl
  have h1a : 1 - a ∈ (Ring.elemRightAnnihilator a : Set R) := by
    rw [SetLike.mem_coe, ha.rightAnnihilator_eq_span_one_sub]
    exact Submodule.subset_span rfl
  have horth : star a * (1 - a) = 0 := h a ha_mem (1 - a) h1a
  rw [mul_sub, mul_one, sub_eq_zero] at horth
  have hst := congrArg star horth
  rw [star_mul, star_star] at hst
  exact horth.trans hst.symm

/-- Section 2.2 (`L aR a0 ortogonales b`(1)):
$\mathcal{R} a \perp_l \mathrm{lann}(a^*)$. -/
theorem setLeftOrtho_span_left_leftAnnihilator_star (a : R) :
    SetLeftOrtho (Submodule.span R ({a} : Set R) : Set R)
      (Ring.elemLeftAnnihilator (star a) : Set R) := by
  intro x hx y hy
  obtain ⟨r, rfl⟩ := mem_span_singleton_left_iff.mp hx
  rw [SetLike.mem_coe, Ring.mem_leftAnnihilator_iff] at hy
  rw [leftOrtho_iff, mul_assoc]
  have hy' : a * star y = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hy
  rw [hy', mul_zero]

/-- Section 2.2 (`L aR a0 ortogonales b`(2)): if $a^* = a$, then
$\mathcal{R} a \perp_l \mathrm{lann}(a)$. -/
theorem IsSelfAdjoint.setLeftOrtho_span_left_leftAnnihilator {a : R} (ha : IsSelfAdjoint a) :
    SetLeftOrtho (Submodule.span R ({a} : Set R) : Set R)
      (Ring.elemLeftAnnihilator a : Set R) := by
  simpa only [ha.star_eq] using setLeftOrtho_span_left_leftAnnihilator_star a

/-- Section 2.2 (`L aR a0 ortogonales b`(3)): if $a^2 = a$ and
$\mathcal{R} a \perp_l \mathrm{lann}(a)$, then $a$ is self-adjoint. -/
theorem IsIdempotentElem.isSelfAdjoint_of_setLeftOrtho {a : R} (ha : IsIdempotentElem a)
    (h : SetLeftOrtho (Submodule.span R ({a} : Set R) : Set R)
      (Ring.elemLeftAnnihilator a : Set R)) :
    IsSelfAdjoint a := by
  have ha_mem : a ∈ (Submodule.span R ({a} : Set R) : Set R) := Submodule.subset_span rfl
  have h1a : 1 - a ∈ (Ring.elemLeftAnnihilator a : Set R) := by
    rw [SetLike.mem_coe, ha.leftAnnihilator_eq_span_one_sub]
    exact Submodule.subset_span rfl
  have horth : a * star (1 - a) = 0 := h a ha_mem (1 - a) h1a
  rw [star_sub, star_one, mul_sub, mul_one, sub_eq_zero] at horth
  have hst := congrArg star horth
  rw [star_mul, star_star] at hst
  exact hst.trans horth.symm

end StarOrthogonality

end Papers.arxiv_2304_06149
