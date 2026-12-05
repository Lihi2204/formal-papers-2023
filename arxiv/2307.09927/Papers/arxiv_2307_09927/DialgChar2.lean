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
public import Papers.arxiv_2307_09927.AssocClassification
public import Papers.arxiv_2307_09927.Automorphisms
public import Papers.arxiv_2307_09927.Defs
public import Papers.arxiv_2307_09927.DialgDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Associative Dialgebras in Characteristic Two

This module formalizes Section 4.2 (`\ref{char2Dias}`,
`main.tex`, lines 1661–1778) over an arbitrary field `F` of
characteristic 2, unconditionally under standard Lean axioms.

## Main declarations

- `D2_0`..`D2_9`: structure-constant pairs `(A, B) : StructMatrix F × StructMatrix F` representing
  the normal forms of two-dimensional associative dialgebras in characteristic 2, including the
  omitted zero-left class `D2_0 = (StructMatrix.zero F, As2_1)` and the full parametric family
  `D2_6 β₁ = (As2_4 β₁, As2_4 β₁)`.
- `isDiasMSC_As2_1_iff`..`isDiasMSC_As2_6_iff`: exact characterizations of all right-product
  matrices `B` making `(A, B)` diassociative for each of the six characteristic-2 associative
  normal forms `As2_1`..`As2_6`.
- `d2_3_equiv_zero`: explicit orbit reduction collapsing the entire printed parametric family
  `D2_3 β₁` to the single representative `D2_3 0` via the non-trivial automorphism
  `lowerTriGL 1 β₁ 1` of `As2_3`.
- `d2_1_equiv_iff`, `d2_2_equiv_iff`, `d2_6_equiv_iff`: exact intra-family isomorphism criteria.
- `SharpD2Tag`, `InSharpD2Family`, `sharpD2_tag_unique`: ten pairwise disjoint sharp normal-form
  families covering all non-trivial two-dimensional diassociative algebras in characteristic 2.
- `char2Dias_sharp_classification`, `char2Dias_sharp_classification_left_ne_zero`: complete
  coordinate-free classification over any field of characteristic 2.
- `InPaperChar2DiasList`, `disproof_char2Dias_missing_D4_2_nz`,
  `disproof_char2Dias_D6_2_nonunique`, `disproof_char2Dias_D11_2_nonunique`,
  `disproof_char2Dias_missing_zero_left`: explicit finite-field disproofs (over `GF4` and
  `ZMod 2`) of the literal printed statement of `\ref{char2Dias}` (`main.tex:1736–1778`).
- `witness_char2Dias`: non-vacuity witness on `D2_8` over `ZMod 2`.
-/

public section

namespace Papers.arxiv_2307_09927

open Matrix TwoDimAlgebra TwoDimAlgebra.StructMatrix

section Representatives

variable {F : Type*} [Field F]

/-- Zero-left normal form `(StructMatrix.zero F, As2_1)` for two-dimensional diassociative
algebras. -/
def D2_0 : StructMatrix F × StructMatrix F := (StructMatrix.zero F, As2_1)

/-- First non-zero-left normal-form family over `As2_1`, indexed by `δ₁ : F`. -/
def D2_1 (δ₁ : F) : StructMatrix F × StructMatrix F := (As2_1, ⟨0, 0, 0, 0, δ₁, 0, 0, 0⟩)

/-- Second normal-form family over `As2_2 β₁`, indexed by `β₁ : F`. -/
def D2_2 (β₁ : F) : StructMatrix F × StructMatrix F := (As2_2 β₁, As2_2 β₁)

/-- Third printed normal-form family over `As2_3`, indexed by `β₁ : F` (all members are isomorphic
to `D2_3 0` in characteristic 2). -/
def D2_3 (β₁ : F) : StructMatrix F × StructMatrix F := (As2_3, ⟨1, 0, 0, 0, β₁, 0, 0, 0⟩)

/-- Fourth normal form over `As2_3` with right product `⟨1, 0, 0, 0, 0, 1, 0, 0⟩`. -/
def D2_4 : StructMatrix F × StructMatrix F := (As2_3, ⟨1, 0, 0, 0, 0, 1, 0, 0⟩)

/-- Fifth normal form `(As2_3, As2_3)`. -/
def D2_5 : StructMatrix F × StructMatrix F := (As2_3, As2_3)

/-- Sixth normal-form family `(As2_4 β₁, As2_4 β₁)`, indexed by `β₁ : F`. -/
def D2_6 (β₁ : F) : StructMatrix F × StructMatrix F := (As2_4 β₁, As2_4 β₁)

/-- Seventh normal form `(As2_5, As2_5)`. -/
def D2_7 : StructMatrix F × StructMatrix F := (As2_5, As2_5)

/-- Eighth normal form `(As2_5, As2_6)`. -/
def D2_8 : StructMatrix F × StructMatrix F := (As2_5, As2_6)

/-- Ninth normal form `(As2_6, As2_6)`. -/
def D2_9 : StructMatrix F × StructMatrix F := (As2_6, As2_6)

theorem D2_0_def :
    (D2_0 : StructMatrix F × StructMatrix F) = (StructMatrix.zero F, As2_1) := by rfl
theorem D2_1_def (δ₁ : F) : D2_1 δ₁ = (As2_1, ⟨0, 0, 0, 0, δ₁, 0, 0, 0⟩) := by rfl
theorem D2_2_def (β₁ : F) : D2_2 β₁ = (As2_2 β₁, As2_2 β₁) := by rfl
theorem D2_3_def (β₁ : F) : D2_3 β₁ = (As2_3, ⟨1, 0, 0, 0, β₁, 0, 0, 0⟩) := by rfl
theorem D2_4_def :
    (D2_4 : StructMatrix F × StructMatrix F) = (As2_3, ⟨1, 0, 0, 0, 0, 1, 0, 0⟩) := by rfl
theorem D2_5_def : (D2_5 : StructMatrix F × StructMatrix F) = (As2_3, As2_3) := by rfl
theorem D2_6_def (β₁ : F) : D2_6 β₁ = (As2_4 β₁, As2_4 β₁) := by rfl
theorem D2_7_def : (D2_7 : StructMatrix F × StructMatrix F) = (As2_5, As2_5) := by rfl
theorem D2_8_def : (D2_8 : StructMatrix F × StructMatrix F) = (As2_5, As2_6) := by rfl
theorem D2_9_def : (D2_9 : StructMatrix F × StructMatrix F) = (As2_6, As2_6) := by rfl

@[simp] theorem D2_0_fst :
    (D2_0 : StructMatrix F × StructMatrix F).1 = StructMatrix.zero F := by rfl
@[simp] theorem D2_0_snd : (D2_0 : StructMatrix F × StructMatrix F).2 = As2_1 := by rfl
@[simp] theorem D2_1_fst (δ₁ : F) : (D2_1 δ₁).1 = As2_1 := by rfl
@[simp] theorem D2_1_snd (δ₁ : F) : (D2_1 δ₁).2 = ⟨0, 0, 0, 0, δ₁, 0, 0, 0⟩ := by rfl
@[simp] theorem D2_2_fst (β₁ : F) : (D2_2 β₁).1 = As2_2 β₁ := by rfl
@[simp] theorem D2_2_snd (β₁ : F) : (D2_2 β₁).2 = As2_2 β₁ := by rfl
@[simp] theorem D2_3_fst (β₁ : F) : (D2_3 β₁).1 = As2_3 := by rfl
@[simp] theorem D2_3_snd (β₁ : F) : (D2_3 β₁).2 = ⟨1, 0, 0, 0, β₁, 0, 0, 0⟩ := by rfl
@[simp] theorem D2_4_fst : (D2_4 : StructMatrix F × StructMatrix F).1 = As2_3 := by rfl
@[simp] theorem D2_4_snd :
    (D2_4 : StructMatrix F × StructMatrix F).2 = ⟨1, 0, 0, 0, 0, 1, 0, 0⟩ := by rfl
@[simp] theorem D2_5_fst : (D2_5 : StructMatrix F × StructMatrix F).1 = As2_3 := by rfl
@[simp] theorem D2_5_snd : (D2_5 : StructMatrix F × StructMatrix F).2 = As2_3 := by rfl
@[simp] theorem D2_6_fst (β₁ : F) : (D2_6 β₁).1 = As2_4 β₁ := by rfl
@[simp] theorem D2_6_snd (β₁ : F) : (D2_6 β₁).2 = As2_4 β₁ := by rfl
@[simp] theorem D2_7_fst : (D2_7 : StructMatrix F × StructMatrix F).1 = As2_5 := by rfl
@[simp] theorem D2_7_snd : (D2_7 : StructMatrix F × StructMatrix F).2 = As2_5 := by rfl
@[simp] theorem D2_8_fst : (D2_8 : StructMatrix F × StructMatrix F).1 = As2_5 := by rfl
@[simp] theorem D2_8_snd : (D2_8 : StructMatrix F × StructMatrix F).2 = As2_6 := by rfl
@[simp] theorem D2_9_fst : (D2_9 : StructMatrix F × StructMatrix F).1 = As2_6 := by rfl
@[simp] theorem D2_9_snd : (D2_9 : StructMatrix F × StructMatrix F).2 = As2_6 := by rfl

end Representatives

section DiassociativityChar2

variable {F : Type*} [Field F]

private theorem eq_of_left_id_dashv {A B : StructMatrix F}
    (h : IsDiasMSC A B)
    (hlid : ∀ y : Dialg2 A B, DialgebraRing.dashv (Dialg2.basis A B 1) y = y) :
    B = A := by
  have heq : ∀ y z : Dialg2 A B, DialgebraRing.vdash y z = DialgebraRing.dashv y z := fun y z ↦ by
    calc DialgebraRing.vdash y z
      _ = DialgebraRing.dashv (Dialg2.basis A B 1) (DialgebraRing.vdash y z) := (hlid _).symm
      _ = DialgebraRing.dashv (Dialg2.basis A B 1) (DialgebraRing.dashv y z) := (h.2.1 _ y z).symm
      _ = DialgebraRing.dashv y z := hlid _
  have h00 := heq (Dialg2.e₁ A B) (Dialg2.e₁ A B)
  have h01 := heq (Dialg2.e₁ A B) (Dialg2.e₂ A B)
  have h10 := heq (Dialg2.e₂ A B) (Dialg2.e₁ A B)
  have h11 := heq (Dialg2.e₂ A B) (Dialg2.e₂ A B)
  refine StructMatrix.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using congrArg Dialg2.fst h00
  · simpa using congrArg Dialg2.fst h01
  · simpa using congrArg Dialg2.fst h10
  · simpa using congrArg Dialg2.fst h11
  · simpa using congrArg Dialg2.snd h00
  · simpa using congrArg Dialg2.snd h01
  · simpa using congrArg Dialg2.snd h10
  · simpa using congrArg Dialg2.snd h11

/-- Characterization of right products `B` making `(As2_1, B)` diassociative over a field of
characteristic 2. -/
theorem isDiasMSC_As2_1_iff [CharP F 2] (B : StructMatrix F) :
    IsDiasMSC As2_1 B ↔ ∃ δ₁ : F, B = ⟨0, 0, 0, 0, δ₁, 0, 0, 0⟩ := by
  have hAssoc : IsAssocMSC (As2_1 : StructMatrix F) :=
    isAssocMSC_inAs2Family (t := .as1) ((inAs2Family_as1 _).mpr rfl)
  rw [isDiasMSC_iff_of_assoc hAssoc, As2_1_eq_structMatrix]
  constructor
  · rintro ⟨h2, h3, h4, _⟩
    rcases h2 with ⟨_, _, _, _, _, _, _, _, e9, e10, e11, e12, _, _, _, _⟩
    rcases h3 with ⟨_, _, _, _, _, _, _, _, f9, _, f11, _⟩
    rcases h4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, g13, _, _, _⟩
    dsimp only at e9 e10 e11 e12 f9 f11 g13
    have hc1 : B.α₁ = 0 := by linear_combination -e9
    have hc2 : B.α₂ = 0 := by linear_combination -e10
    have hc3 : B.α₃ = 0 := by linear_combination -e11
    have hc4 : B.α₄ = 0 := by linear_combination -e12
    rw [hc1] at f9
    rw [hc3] at f11 g13
    have hd2 : B.β₂ = 0 := by linear_combination -f9
    have hd4 : B.β₄ = 0 := by linear_combination -f11
    have hd3 : B.β₃ = 0 := mul_self_eq_zero.mp (by linear_combination -g13)
    exact ⟨B.β₁, StructMatrix.ext hc1 hc2 hc3 hc4 rfl hd2 hd3 hd4⟩
  · rintro ⟨δ₁, rfl⟩
    refine ⟨(isDiasAx2_iff _ _).mpr fun x y z ↦ by ext <;> simp,
      (isDiasAx3_iff _ _).mpr fun x y z ↦ by ext <;> simp,
      (isDiasAx4_iff _ _).mpr fun x y z ↦ by ext <;> simp,
      (isAssocMSC_iff_poly _).mpr ?_⟩
    (repeat' apply And.intro) <;> ring

/-- Characterization of right products `B` making `(As2_2 β₁, B)` diassociative over a field of
characteristic 2. -/
theorem isDiasMSC_As2_2_iff [CharP F 2] (β₁ : F) (B : StructMatrix F) :
    IsDiasMSC (As2_2 β₁) B ↔ B = As2_2 β₁ := by
  constructor
  · intro h
    refine eq_of_left_id_dashv h fun y ↦ ?_
    rw [Dialg2.basis_one]
    ext <;> simp [As2_2_eq_structMatrix]
  · rintro rfl
    rw [isDiasMSC_self_iff]
    exact isAssocMSC_inAs2Family (t := .as2) ((inAs2Family_as2 _).mpr ⟨β₁, rfl⟩)

/-- Characterization of right products `B` making `(As2_3, B)` diassociative over a field of
characteristic 2. -/
theorem isDiasMSC_As2_3_iff [CharP F 2] (B : StructMatrix F) :
    IsDiasMSC As2_3 B ↔
      (∃ β₁ : F, B = ⟨1, 0, 0, 0, β₁, 0, 0, 0⟩) ∨ B = ⟨1, 0, 0, 0, 0, 1, 0, 0⟩ ∨ B = As2_3 := by
  have hAssoc : IsAssocMSC (As2_3 : StructMatrix F) :=
    isAssocMSC_inAs2Family (t := .as3) ((inAs2Family_as3 _).mpr rfl)
  rw [isDiasMSC_iff_of_assoc hAssoc, As2_3_eq_structMatrix]
  constructor
  · rintro ⟨h2, _, h4, h5⟩
    rw [isAssocMSC_iff_poly] at h5
    rcases h2 with ⟨e1, e2, e3, e4, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h4 with ⟨_, _, _, _, _, _, _, _, g9, _, g11, _, g13, _, _, g16⟩
    rcases h5 with ⟨_, _, _, _, _, _, _, _, k9, k10, _, _⟩
    dsimp only at e1 e2 e3 e4 g9 g11 g13 g16
    have hc1 : B.α₁ = 1 := by linear_combination -e1
    have hc2 : B.α₂ = 0 := by linear_combination -e2
    have hc3 : B.α₃ = 0 := by linear_combination -e3
    have hc4 : B.α₄ = 0 := by linear_combination -e4
    rw [hc1] at g9 k10
    rw [hc2] at g11 k10
    rw [hc3] at g13
    rw [hc4] at g16
    have hd4 : B.β₄ = 0 := mul_self_eq_zero.mp (by linear_combination -g16)
    have hd3_fac : B.β₃ * (1 - B.β₃) = 0 := by linear_combination g13
    rcases mul_eq_zero.mp hd3_fac with hd3 | hd3_one
    · rw [hd4] at k10
      have hd2_fac : B.β₂ * (1 - B.β₂) = 0 := by linear_combination -k10
      rcases mul_eq_zero.mp hd2_fac with hd2 | hd2_one
      · exact Or.inl ⟨B.β₁, StructMatrix.ext hc1 hc2 hc3 hc4 rfl hd2 hd3 hd4⟩
      · have hd2 : B.β₂ = 1 := (sub_eq_zero.mp hd2_one).symm
        rw [hd2, hd3] at k9
        have hd1 : B.β₁ = 0 := by linear_combination k9
        exact Or.inr (Or.inl (StructMatrix.ext hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4))
    · have hd3 : B.β₃ = 1 := (sub_eq_zero.mp hd3_one).symm
      rw [hd3] at g9 g11
      have hd1 : B.β₁ = 0 := by linear_combination -g9
      have hd2 : B.β₂ = 0 := by linear_combination -g11
      exact Or.inr (Or.inr (StructMatrix.ext hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4))
  · rintro (⟨β₁, rfl⟩ | rfl | rfl)
    · refine ⟨(isDiasAx2_iff _ _).mpr fun x y z ↦ by ext <;> simp,
        (isDiasAx3_iff _ _).mpr fun x y z ↦ by ext <;> simp <;> ring,
        (isDiasAx4_iff _ _).mpr fun x y z ↦ by ext <;> simp,
        (isAssocMSC_iff_poly _).mpr ?_⟩
      (repeat' apply And.intro) <;> ring
    · refine ⟨(isDiasAx2_iff _ _).mpr fun x y z ↦ by ext <;> simp,
        (isDiasAx3_iff _ _).mpr fun x y z ↦ by ext <;> simp <;> ring,
        (isDiasAx4_iff _ _).mpr fun x y z ↦ by ext <;> simp,
        (isAssocMSC_iff_poly _).mpr ?_⟩
      (repeat' apply And.intro) <;> ring
    · rw [← As2_3_eq_structMatrix, ← isDiasMSC_iff_of_assoc hAssoc, isDiasMSC_self_iff]
      exact hAssoc

/-- Characterization of right products `B` making `(As2_4 β₁, B)` diassociative over a field of
characteristic 2. -/
theorem isDiasMSC_As2_4_iff [CharP F 2] (β₁ : F) (B : StructMatrix F) :
    IsDiasMSC (As2_4 β₁) B ↔ B = As2_4 β₁ := by
  constructor
  · intro h
    refine eq_of_left_id_dashv h fun y ↦ ?_
    rw [Dialg2.basis_one]
    ext <;> simp [As2_4_eq_structMatrix]
  · rintro rfl
    rw [isDiasMSC_self_iff]
    exact isAssocMSC_inAs2Family (t := .as4) ((inAs2Family_as4 _).mpr ⟨β₁, rfl⟩)

/-- Characterization of right products `B` making `(As2_5, B)` diassociative over a field of
characteristic 2. -/
theorem isDiasMSC_As2_5_iff [CharP F 2] (B : StructMatrix F) :
    IsDiasMSC As2_5 B ↔ B = As2_5 ∨ B = As2_6 := by
  have hAssoc : IsAssocMSC (As2_5 : StructMatrix F) :=
    isAssocMSC_inAs2Family (t := .as5) ((inAs2Family_as5 _).mpr rfl)
  rw [isDiasMSC_iff_of_assoc hAssoc, As2_5_eq_structMatrix, As2_6_eq_structMatrix]
  constructor
  · rintro ⟨h2, h3, h4, h5⟩
    rw [isAssocMSC_iff_poly] at h5
    rcases h2 with ⟨e1, e2, e3, e4, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h3 with ⟨_, _, _, _, _, _, _, _, f9, _, f11, _⟩
    rcases h4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, g16⟩
    rcases h5 with ⟨_, _, _, _, _, _, _, _, _, k10, _, _⟩
    dsimp only at e1 e2 e3 e4 f9 f11 g16
    have hc1 : B.α₁ = 1 := by linear_combination -e1
    have hc2 : B.α₂ = 0 := by linear_combination -e2
    have hc3 : B.α₃ = 0 := by linear_combination -e3
    have hc4 : B.α₄ = 0 := by linear_combination -e4
    have hd1 : B.β₁ = 0 := by linear_combination -f9
    have hd3 : B.β₃ = 0 := by linear_combination -f11
    rw [hc4] at g16
    rw [hc1, hc2, hd1] at k10
    have hd4 : B.β₄ = 0 := mul_self_eq_zero.mp (by linear_combination -g16)
    have hd2_fac : B.β₂ * (1 - B.β₂) = 0 := by linear_combination -k10
    rcases mul_eq_zero.mp hd2_fac with hd2 | hd2_one
    · exact Or.inl (StructMatrix.ext hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4)
    · have hd2 : B.β₂ = 1 := (sub_eq_zero.mp hd2_one).symm
      exact Or.inr (StructMatrix.ext hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4)
  · rintro (rfl | rfl)
    · rw [← As2_5_eq_structMatrix, ← isDiasMSC_iff_of_assoc hAssoc, isDiasMSC_self_iff]
      exact hAssoc
    · refine ⟨(isDiasAx2_iff _ _).mpr fun x y z ↦ by ext <;> simp,
        (isDiasAx3_iff _ _).mpr fun x y z ↦ by ext <;> simp; ring,
        (isDiasAx4_iff _ _).mpr fun x y z ↦ by ext <;> simp,
        (isAssocMSC_iff_poly _).mpr ?_⟩
      (repeat' apply And.intro) <;> ring

/-- Characterization of right products `B` making `(As2_6, B)` diassociative over a field of
characteristic 2. -/
theorem isDiasMSC_As2_6_iff [CharP F 2] (B : StructMatrix F) :
    IsDiasMSC As2_6 B ↔ B = As2_6 := by
  have hAssoc : IsAssocMSC (As2_6 : StructMatrix F) :=
    isAssocMSC_inAs2Family (t := .as6) ((inAs2Family_as6 _).mpr rfl)
  constructor
  · intro h
    have h2 : IsDiasAx2 As2_6 B := ((isDiasMSC_iff_of_assoc hAssoc).mp h).1
    rw [As2_6_eq_structMatrix] at h2 ⊢
    rcases h2 with ⟨e1, e2, e3, e4, _, _, _, _, e9, e10, e11, e12, _, _, _, _⟩
    dsimp only at e1 e2 e3 e4 e9 e10 e11 e12
    have hc1 : B.α₁ = 1 := by linear_combination -e1
    have hc2 : B.α₂ = 0 := by linear_combination -e2
    have hc3 : B.α₃ = 0 := by linear_combination -e3
    have hc4 : B.α₄ = 0 := by linear_combination -e4
    have hd1 : B.β₁ = 0 := by linear_combination -e9
    have hd2 : B.β₂ = 1 := by linear_combination -e10
    have hd3 : B.β₃ = 0 := by linear_combination -e11
    have hd4 : B.β₄ = 0 := by linear_combination -e12
    exact StructMatrix.ext hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4
  · rintro rfl
    rw [isDiasMSC_self_iff]
    exact hAssoc

end DiassociativityChar2

section OrbitAndDisjointness

variable {F : Type*} [Field F]

/-- Over any field of characteristic 2, every member of the parametric family `D2_3 β₁` is
isomorphic to `D2_3 0`, via the automorphism `lowerTriGL 1 β₁ 1` of `As2_3`. -/
theorem d2_3_equiv_zero [CharP F 2] (β₁ : F) :
    Nonempty (DialgebraEquiv F
      (Dialg2 (D2_3 β₁).1 (D2_3 β₁).2) (Dialg2 (D2_3 (0 : F)).1 (D2_3 (0 : F)).2)) := by
  rw [dialg2_equiv_iff_exists_changeBasis]
  let g : GL (Fin 2) F := lowerTriGL (1 : F) β₁ 1 one_ne_zero one_ne_zero
  refine ⟨g, ?_, ?_⟩
  · simp only [D2_3_fst]
    have hg : g ∈ stabilizerMSC (A6_2 (1 : F) 0) :=
      (mem_stabilizerMSC_As2_3 g).mpr ⟨lowerTriGL_00 .., lowerTriGL_01 ..⟩
    rw [As2_3_def]
    exact (mem_stabilizerMSC_iff _ g).mp hg
  · simp only [D2_3_snd]
    rw [changeBasis_eq_iff]
    simp only [g, lowerTriGL_00, lowerTriGL_01, lowerTriGL_10, lowerTriGL_11]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Intra-family isomorphism criterion for `D2_1`: distinct parameters `δ₁ ≠ δ₁'` yield
non-isomorphic dialgebras. -/
theorem d2_1_equiv_iff (δ₁ δ₁' : F) :
    Nonempty (DialgebraEquiv F
      (Dialg2 (D2_1 δ₁).1 (D2_1 δ₁).2) (Dialg2 (D2_1 δ₁').1 (D2_1 δ₁').2)) ↔ δ₁ = δ₁' := by
  rw [dialg2_equiv_iff_exists_changeBasis]
  simp only [D2_1_fst, D2_1_snd]
  constructor
  · rintro ⟨g, hA, hB⟩
    have hg : g ∈ stabilizerMSC (A12_2 : StructMatrix F) := by
      rw [← As2_1_def]; exact (mem_stabilizerMSC_iff As2_1 g).mpr hA
    obtain ⟨hy, ht⟩ := (mem_stabilizerMSC_A12_2 g).mp hg
    have hx_ne : g 0 0 ≠ 0 := by
      have hdet := gl_det_ne_zero g
      rw [hy, zero_mul, sub_zero] at hdet
      exact (mul_ne_zero_iff.mp hdet).1
    have h5 := ((changeBasis_eq_iff g _ _).mp hB).2.2.2.2.1
    dsimp only at h5
    simp only [mul_zero, zero_mul, add_zero, zero_add, ht] at h5
    have hsq_ne : g 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
    have hdiff : g 0 0 ^ 2 * (δ₁' - δ₁) = 0 := by linear_combination h5
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsq_ne)).symm
  · rintro rfl
    exact ⟨1, changeBasis_one _, changeBasis_one _⟩

/-- Intra-family isomorphism criterion for `D2_2` in characteristic 2: `D2_2 β₁` and `D2_2 β₁'`
are isomorphic if and only if `β₁' = b ^ 2 * (β₁ + a ^ 2)` for some `a, b ∈ F` with `b ≠ 0`. -/
theorem d2_2_equiv_iff [CharP F 2] (β₁ β₁' : F) :
    Nonempty (DialgebraEquiv F
      (Dialg2 (D2_2 β₁).1 (D2_2 β₁).2) (Dialg2 (D2_2 β₁').1 (D2_2 β₁').2)) ↔
      ∃ a b : F, b ≠ 0 ∧ β₁' = b ^ 2 * (β₁ + a ^ 2) := by
  rw [dialg2_equiv_iff_exists_changeBasis]
  simp only [D2_2_fst, D2_2_snd, and_self]
  exact as2_2_equiv_iff β₁ β₁'

/-- Intra-family isomorphism criterion for `D2_6` in characteristic 2: `D2_6 β₁` and `D2_6 β₁'`
are isomorphic if and only if `β₁' = β₁ + a + a ^ 2` for some `a ∈ F`. -/
theorem d2_6_equiv_iff [CharP F 2] (β₁ β₁' : F) :
    Nonempty (DialgebraEquiv F
      (Dialg2 (D2_6 β₁).1 (D2_6 β₁).2) (Dialg2 (D2_6 β₁').1 (D2_6 β₁').2)) ↔
      ∃ a : F, β₁' = β₁ + a + a ^ 2 := by
  rw [dialg2_equiv_iff_exists_changeBasis]
  simp only [D2_6_fst, D2_6_snd, and_self]
  exact as2_4_equiv_iff β₁ β₁'

/-- Family tags for the ten sharp normal-form classes of non-trivial two-dimensional diassociative
algebras in characteristic 2. -/
inductive SharpD2Tag
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9
  deriving DecidableEq

/-- Membership of a structure-constant pair `P : StructMatrix F × StructMatrix F` in the `t`-th
sharp normal-form family in characteristic 2. -/
def InSharpD2Family (t : SharpD2Tag) (P : StructMatrix F × StructMatrix F) : Prop :=
  match t with
  | .d0 => P = D2_0
  | .d1 => ∃ δ₁ : F, P = D2_1 δ₁
  | .d2 => ∃ β₁ : F, P = D2_2 β₁
  | .d3 => P = D2_3 0
  | .d4 => P = D2_4
  | .d5 => P = D2_5
  | .d6 => ∃ β₁ : F, P = D2_6 β₁
  | .d7 => P = D2_7
  | .d8 => P = D2_8
  | .d9 => P = D2_9

@[simp] theorem inSharpD2Family_d0 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d0 P ↔ P = D2_0 := by rfl
@[simp] theorem inSharpD2Family_d1 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d1 P ↔ ∃ δ₁ : F, P = D2_1 δ₁ := by rfl
@[simp] theorem inSharpD2Family_d2 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d2 P ↔ ∃ β₁ : F, P = D2_2 β₁ := by rfl
@[simp] theorem inSharpD2Family_d3 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d3 P ↔ P = D2_3 0 := by rfl
@[simp] theorem inSharpD2Family_d4 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d4 P ↔ P = D2_4 := by rfl
@[simp] theorem inSharpD2Family_d5 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d5 P ↔ P = D2_5 := by rfl
@[simp] theorem inSharpD2Family_d6 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d6 P ↔ ∃ β₁ : F, P = D2_6 β₁ := by rfl
@[simp] theorem inSharpD2Family_d7 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d7 P ↔ P = D2_7 := by rfl
@[simp] theorem inSharpD2Family_d8 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d8 P ↔ P = D2_8 := by rfl
@[simp] theorem inSharpD2Family_d9 (P : StructMatrix F × StructMatrix F) :
    InSharpD2Family .d9 P ↔ P = D2_9 := by rfl

/-- Every representative in `InSharpD2Family t P` is diassociative in characteristic 2. -/
theorem isDiasMSC_inSharpD2Family [CharP F 2] {t : SharpD2Tag}
    {P : StructMatrix F × StructMatrix F} (h : InSharpD2Family t P) : IsDiasMSC P.1 P.2 := by
  cases t
  · rw [inSharpD2Family_d0] at h; rw [h, D2_0_fst, D2_0_snd, As2_1_eq_structMatrix]
    exact isDiasMSC_zero_left_canonical
  · rcases (inSharpD2Family_d1 P).mp h with ⟨δ₁, rfl⟩
    exact (isDiasMSC_As2_1_iff _).mpr ⟨δ₁, rfl⟩
  · rcases (inSharpD2Family_d2 P).mp h with ⟨β₁, rfl⟩
    exact (isDiasMSC_As2_2_iff β₁ _).mpr rfl
  · rw [inSharpD2Family_d3] at h; rw [h]
    exact (isDiasMSC_As2_3_iff _).mpr (Or.inl ⟨0, rfl⟩)
  · rw [inSharpD2Family_d4] at h; rw [h]
    exact (isDiasMSC_As2_3_iff _).mpr (Or.inr (Or.inl rfl))
  · rw [inSharpD2Family_d5] at h; rw [h]
    exact (isDiasMSC_As2_3_iff _).mpr (Or.inr (Or.inr rfl))
  · rcases (inSharpD2Family_d6 P).mp h with ⟨β₁, rfl⟩
    exact (isDiasMSC_As2_4_iff β₁ _).mpr rfl
  · rw [inSharpD2Family_d7] at h; rw [h]
    exact (isDiasMSC_As2_5_iff _).mpr (Or.inl rfl)
  · rw [inSharpD2Family_d8] at h; rw [h]
    exact (isDiasMSC_As2_5_iff _).mpr (Or.inr rfl)
  · rw [inSharpD2Family_d9] at h; rw [h]
    exact (isDiasMSC_As2_6_iff _).mpr rfl

private def sharpD2LeftTag : SharpD2Tag → As2Tag
  | .d0 => .as1
  | .d1 => .as1
  | .d2 => .as2
  | .d3 => .as3
  | .d4 => .as3
  | .d5 => .as3
  | .d6 => .as4
  | .d7 => .as5
  | .d8 => .as5
  | .d9 => .as6

private def sharpD2RightTag : SharpD2Tag → As2Tag
  | .d0 => .as1
  | .d1 => .as1
  | .d2 => .as2
  | .d3 => .as5
  | .d4 => .as6
  | .d5 => .as3
  | .d6 => .as4
  | .d7 => .as5
  | .d8 => .as6
  | .d9 => .as6

private theorem inAs2Family_left_of_inSharpD2Family {t : SharpD2Tag} (ht : t ≠ .d0)
    {P : StructMatrix F × StructMatrix F} (h : InSharpD2Family t P) :
    InAs2Family (sharpD2LeftTag t) P.1 := by
  cases t
  · exact absurd rfl ht
  · rcases (inSharpD2Family_d1 P).mp h with ⟨δ₁, rfl⟩
    exact (inAs2Family_as1 _).mpr rfl
  · rcases (inSharpD2Family_d2 P).mp h with ⟨β₁, rfl⟩
    exact (inAs2Family_as2 _).mpr ⟨β₁, rfl⟩
  · rw [inSharpD2Family_d3] at h; rw [h]; exact (inAs2Family_as3 _).mpr rfl
  · rw [inSharpD2Family_d4] at h; rw [h]; exact (inAs2Family_as3 _).mpr rfl
  · rw [inSharpD2Family_d5] at h; rw [h]; exact (inAs2Family_as3 _).mpr rfl
  · rcases (inSharpD2Family_d6 P).mp h with ⟨β₁, rfl⟩
    exact (inAs2Family_as4 _).mpr ⟨β₁, rfl⟩
  · rw [inSharpD2Family_d7] at h; rw [h]; exact (inAs2Family_as5 _).mpr rfl
  · rw [inSharpD2Family_d8] at h; rw [h]; exact (inAs2Family_as5 _).mpr rfl
  · rw [inSharpD2Family_d9] at h; rw [h]; exact (inAs2Family_as6 _).mpr rfl

private theorem inAs2Family_right_of_inSharpD2Family [CharP F 2] {t : SharpD2Tag} (ht : t ≠ .d1)
    {P : StructMatrix F × StructMatrix F} (h : InSharpD2Family t P) :
    InAs2Family (sharpD2RightTag t) P.2 := by
  cases t
  · rw [inSharpD2Family_d0] at h; rw [h]; exact (inAs2Family_as1 _).mpr rfl
  · exact absurd rfl ht
  · rcases (inSharpD2Family_d2 P).mp h with ⟨β₁, rfl⟩
    exact (inAs2Family_as2 _).mpr ⟨β₁, rfl⟩
  · rw [inSharpD2Family_d3] at h; rw [h, D2_3_snd]
    exact (inAs2Family_as5 _).mpr As2_5_eq_structMatrix.symm
  · rw [inSharpD2Family_d4] at h; rw [h, D2_4_snd]
    exact (inAs2Family_as6 _).mpr As2_6_eq_structMatrix.symm
  · rw [inSharpD2Family_d5] at h; rw [h]; exact (inAs2Family_as3 _).mpr rfl
  · rcases (inSharpD2Family_d6 P).mp h with ⟨β₁, rfl⟩
    exact (inAs2Family_as4 _).mpr ⟨β₁, rfl⟩
  · rw [inSharpD2Family_d7] at h; rw [h]; exact (inAs2Family_as5 _).mpr rfl
  · rw [inSharpD2Family_d8] at h; rw [h]; exact (inAs2Family_as6 _).mpr rfl
  · rw [inSharpD2Family_d9] at h; rw [h]; exact (inAs2Family_as6 _).mpr rfl

/-- Pairwise disjointness across all ten sharp normal-form families `SharpD2Tag` in
characteristic 2. -/
theorem sharpD2_tag_unique [CharP F 2] {t₁ t₂ : SharpD2Tag}
    {P₁ P₂ : StructMatrix F × StructMatrix F}
    (h₁ : InSharpD2Family t₁ P₁) (h₂ : InSharpD2Family t₂ P₂)
    (heq : Nonempty (DialgebraEquiv F (Dialg2 P₁.1 P₁.2) (Dialg2 P₂.1 P₂.2))) :
    t₁ = t₂ := by
  by_cases h10 : t₁ = .d0
  · subst h10
    rw [inSharpD2Family_d0] at h₁; subst h₁
    by_contra h20
    have hne : P₂.1 ≠ StructMatrix.zero F :=
      ne_zero_of_inAs2Family (inAs2Family_left_of_inSharpD2Family (Ne.symm h20) h₂)
    exact not_dialgEquiv_zero_left hne heq
  · by_cases h20 : t₂ = .d0
    · subst h20
      rw [inSharpD2Family_d0] at h₂; subst h₂
      have hne : P₁.1 ≠ StructMatrix.zero F :=
        ne_zero_of_inAs2Family (inAs2Family_left_of_inSharpD2Family h10 h₁)
      exact absurd (heq.elim fun e ↦ ⟨e.symm⟩) (not_dialgEquiv_zero_left hne)
    · obtain ⟨g, hg1, hg2⟩ := (dialg2_equiv_iff_exists_changeBasis P₁.1 P₁.2 P₂.1 P₂.2).mp heq
      have hL : sharpD2LeftTag t₁ = sharpD2LeftTag t₂ :=
        as2_tag_unique (inAs2Family_left_of_inSharpD2Family h10 h₁)
          (inAs2Family_left_of_inSharpD2Family h20 h₂) hg1
      by_cases h11 : t₁ = .d1
      · subst h11
        cases t₂ <;> first | rfl | exact absurd rfl h20 | exact absurd hL (by decide)
      · by_cases h21 : t₂ = .d1
        · subst h21
          cases t₁ <;> first | rfl | exact absurd rfl h10 | exact absurd hL (by decide)
        · have hR : sharpD2RightTag t₁ = sharpD2RightTag t₂ :=
            as2_tag_unique (inAs2Family_right_of_inSharpD2Family h11 h₁)
              (inAs2Family_right_of_inSharpD2Family h21 h₂) hg2
          cases t₁ <;> cases t₂ <;> simp only [sharpD2LeftTag, sharpD2RightTag] at hL hR
          all_goals first
            | rfl | exact absurd rfl h10 | exact absurd rfl h20
            | exact absurd rfl h11 | exact absurd rfl h21
            | exact absurd hL (by decide) | exact absurd hR (by decide)

end OrbitAndDisjointness

section Classification

variable {F : Type*} [Field F]

private theorem isDiasMSC_of_diassociativeRing_equiv {V : Type*}
    [DiassociativeRing V] [DialgebraModule F V] {A B : StructMatrix F}
    (e : DialgebraEquiv F V (Dialg2 A B)) : IsDiasMSC A B := by
  have surj (P : Dialg2 A B → Dialg2 A B → Dialg2 A B → Prop)
      (h : ∀ a b c : V, P (e a) (e b) (e c)) (x y z : Dialg2 A B) : P x y z := by
    obtain ⟨a, rfl⟩ := EquivLike.surjective e x
    obtain ⟨b, rfl⟩ := EquivLike.surjective e y
    obtain ⟨c, rfl⟩ := EquivLike.surjective e z
    exact h a b c
  refine ⟨surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_,
    surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_⟩
  · simp only [← e.map_dashv, DiassociativeRing.dashv_assoc]
  · simp only [← e.map_dashv, ← e.map_vdash, DiassociativeRing.dashv_dashv_eq_dashv_vdash']
  · simp only [← e.map_dashv, ← e.map_vdash, DiassociativeRing.vdash_dashv]
  · simp only [← e.map_dashv, ← e.map_vdash, DiassociativeRing.vdash_vdash_eq_dashv_vdash']
  · simp only [← e.map_vdash, DiassociativeRing.vdash_assoc]

private theorem structMatrix_ne_zero_of_exists_dialg_mul_ne_zero {V : Type*}
    [DialgebraRing V] [DialgebraModule F V] {A B : StructMatrix F}
    (e : DialgebraEquiv F V (Dialg2 A B))
    (hnt : ∃ x y : V, DialgebraRing.dashv x y ≠ 0 ∨ DialgebraRing.vdash x y ≠ 0) :
    A ≠ StructMatrix.zero F ∨ B ≠ StructMatrix.zero F := by
  rw [← dialg2_exists_mul_ne_zero_iff]
  rcases hnt with ⟨x, y, hxy | hxy⟩
  · refine ⟨e x, e y, Or.inl fun h0 ↦ hxy (EquivLike.injective e ?_)⟩
    rw [e.map_dashv, h0, map_zero]
  · refine ⟨e x, e y, Or.inr fun h0 ↦ hxy (EquivLike.injective e ?_)⟩
    rw [e.map_vdash, h0, map_zero]

private theorem changeBasis_zero (g : GL (Fin 2) F) :
    (StructMatrix.zero F).changeBasis g = StructMatrix.zero F := by
  obtain ⟨h01, h02, h03, h04, h05, h06, h07, h08⟩ :=
    (structMatrix_eq_zero_iff (StructMatrix.zero F)).mp rfl
  rw [structMatrix_eq_zero_iff, changeBasis_α₁, changeBasis_α₂, changeBasis_α₃,
    changeBasis_α₄, changeBasis_β₁, changeBasis_β₂, changeBasis_β₃, changeBasis_β₄]
  simp [h01, h02, h03, h04, h05, h06, h07, h08]

private theorem char2Dias_matrix_exists [CharP F 2] {A B : StructMatrix F}
    (hnt : A ≠ StructMatrix.zero F ∨ B ≠ StructMatrix.zero F) (hd : IsDiasMSC A B) :
    ∃ t : SharpD2Tag, ∃ P : StructMatrix F × StructMatrix F, InSharpD2Family t P ∧
      Nonempty (DialgebraEquiv F (Dialg2 A B) (Dialg2 P.1 P.2)) := by
  by_cases hA : A = StructMatrix.zero F
  · subst hA
    have hB : B ≠ StructMatrix.zero F := hnt.resolve_left (not_not.mpr rfl)
    obtain ⟨g, hgB⟩ := isDiasMSC_zero_left_normalForm hB hd
    refine ⟨.d0, D2_0, (inSharpD2Family_d0 _).mpr rfl,
      (dialg2_equiv_iff_exists_changeBasis _ _ _ _).mpr ⟨g, ?_, ?_⟩⟩
    · rw [D2_0_fst]; exact changeBasis_zero g
    · rw [D2_0_snd, As2_1_eq_structMatrix]; exact hgB
  · obtain ⟨A', hAnf, g, hgA⟩ := char2Asso_exists hA (isDiasMSC_to_isAssocMSC_left hd)
    obtain ⟨B', hB'eq⟩ : ∃ B' : StructMatrix F, B.changeBasis g = B' := ⟨B.changeBasis g, rfl⟩
    have hAB' : Nonempty (DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B')) :=
      (dialg2_equiv_iff_exists_changeBasis A B A' B').mpr ⟨g, hgA, hB'eq⟩
    have hd' : IsDiasMSC A' B' := by
      rw [← hgA, ← hB'eq]; exact (isDiasMSC_changeBasis_iff g A B).mpr hd
    obtain ⟨ta, hta⟩ := (isAs2NormalForm_iff A').mp hAnf
    cases ta
    · rw [inAs2Family_as1] at hta; subst hta
      obtain ⟨δ₁, rfl⟩ := (isDiasMSC_As2_1_iff B').mp hd'
      exact ⟨.d1, D2_1 δ₁, (inSharpD2Family_d1 _).mpr ⟨δ₁, rfl⟩,
        by simpa only [D2_1_fst, D2_1_snd]⟩
    · rcases (inAs2Family_as2 A').mp hta with ⟨β₁, rfl⟩
      have hB' : B' = As2_2 β₁ := (isDiasMSC_As2_2_iff β₁ B').mp hd'
      subst hB'
      exact ⟨.d2, D2_2 β₁, (inSharpD2Family_d2 _).mpr ⟨β₁, rfl⟩,
        by simpa only [D2_2_fst, D2_2_snd]⟩
    · rw [inAs2Family_as3] at hta; subst hta
      rcases (isDiasMSC_As2_3_iff B').mp hd' with ⟨β₁, rfl⟩ | rfl | rfl
      · rcases hAB' with ⟨e1⟩
        rcases d2_3_equiv_zero (F := F) β₁ with ⟨e2⟩
        exact ⟨.d3, D2_3 (0 : F), (inSharpD2Family_d3 _).mpr rfl, ⟨e1.trans e2⟩⟩
      · exact ⟨.d4, D2_4, (inSharpD2Family_d4 _).mpr rfl, by simpa only [D2_4_fst, D2_4_snd]⟩
      · exact ⟨.d5, D2_5, (inSharpD2Family_d5 _).mpr rfl, by simpa only [D2_5_fst, D2_5_snd]⟩
    · rcases (inAs2Family_as4 A').mp hta with ⟨β₁, rfl⟩
      have hB' : B' = As2_4 β₁ := (isDiasMSC_As2_4_iff β₁ B').mp hd'
      subst hB'
      exact ⟨.d6, D2_6 β₁, (inSharpD2Family_d6 _).mpr ⟨β₁, rfl⟩,
        by simpa only [D2_6_fst, D2_6_snd]⟩
    · rw [inAs2Family_as5] at hta; subst hta
      rcases (isDiasMSC_As2_5_iff B').mp hd' with rfl | rfl
      · exact ⟨.d7, D2_7, (inSharpD2Family_d7 _).mpr rfl, by simpa only [D2_7_fst, D2_7_snd]⟩
      · exact ⟨.d8, D2_8, (inSharpD2Family_d8 _).mpr rfl, by simpa only [D2_8_fst, D2_8_snd]⟩
    · rw [inAs2Family_as6] at hta; subst hta
      have hB' : B' = As2_6 := (isDiasMSC_As2_6_iff B').mp hd'
      subst hB'
      exact ⟨.d9, D2_9, (inSharpD2Family_d9 _).mpr rfl, by simpa only [D2_9_fst, D2_9_snd]⟩

/-- Complete sharp classification of non-trivial two-dimensional associative dialgebras over an
arbitrary field `F` of characteristic 2: every such dialgebra is isomorphic to `Dialg2 P.1 P.2`
for a unique family tag `t : SharpD2Tag`. -/
theorem char2Dias_sharp_classification [CharP F 2]
    (V : Type*) [DiassociativeRing V] [DialgebraModule F V]
    (hdim : Module.finrank F V = 2)
    (hnt : ∃ x y : V, DialgebraRing.dashv x y ≠ 0 ∨ DialgebraRing.vdash x y ≠ 0) :
    ∃! t : SharpD2Tag, ∃ P : StructMatrix F × StructMatrix F, InSharpD2Family t P ∧
      Nonempty (DialgebraEquiv F V (Dialg2 P.1 P.2)) := by
  obtain ⟨A, B, ⟨eVAB⟩⟩ := exists_dialg2_equiv (F := F) V hdim
  obtain ⟨t, P, hP, ⟨eABP⟩⟩ := char2Dias_matrix_exists
    (structMatrix_ne_zero_of_exists_dialg_mul_ne_zero eVAB hnt)
    (isDiasMSC_of_diassociativeRing_equiv eVAB)
  refine ⟨t, ⟨P, hP, ⟨eVAB.trans eABP⟩⟩, ?_⟩
  rintro t' ⟨P', hP', ⟨eVP'⟩⟩
  exact (sharpD2_tag_unique hP hP' ⟨(eVAB.trans eABP).symm.trans eVP'⟩).symm

/-- Sharp classification of two-dimensional associative dialgebras with non-zero left product
over an arbitrary field `F` of characteristic 2: the unique tag `t : SharpD2Tag` satisfies
`t ≠ .d0`. -/
theorem char2Dias_sharp_classification_left_ne_zero [CharP F 2]
    (V : Type*) [DiassociativeRing V] [DialgebraModule F V]
    (hdim : Module.finrank F V = 2)
    (hnt : ∃ x y : V, DialgebraRing.dashv x y ≠ 0) :
    ∃! t : SharpD2Tag, t ≠ .d0 ∧ ∃ P : StructMatrix F × StructMatrix F, InSharpD2Family t P ∧
      Nonempty (DialgebraEquiv F V (Dialg2 P.1 P.2)) := by
  have hnt' : ∃ x y : V, DialgebraRing.dashv x y ≠ 0 ∨ DialgebraRing.vdash x y ≠ 0 :=
    hnt.imp fun _ ⟨y, h⟩ ↦ ⟨y, Or.inl h⟩
  obtain ⟨t, ⟨P, hP, ⟨e⟩⟩, huniq⟩ := char2Dias_sharp_classification (F := F) V hdim hnt'
  have ht0 : t ≠ .d0 := by
    rintro rfl
    rw [inSharpD2Family_d0] at hP; subst hP
    obtain ⟨h01, h02, h03, h04, h05, h06, h07, h08⟩ :=
      (structMatrix_eq_zero_iff (StructMatrix.zero F)).mp rfl
    rcases hnt with ⟨x, y, hxy⟩
    apply hxy
    apply EquivLike.injective e
    rw [e.map_dashv, map_zero]
    ext <;> simp [h01, h02, h03, h04, h05, h06, h07, h08]
  refine ⟨t, ⟨ht0, P, hP, ⟨e⟩⟩, ?_⟩
  rintro t' ⟨_, h'⟩
  exact huniq t' h'

end Classification

section DisproofsAndWitnesses

local instance instFactPrimeTwoDialgChar2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Membership of `P : StructMatrix F × StructMatrix F` in the literal nine-class list printed for
characteristic-2 diassociative algebras (`D2_1 δ₁`, `D2_2 β₁`, `D2_3 β₁`, `D2_4`, `D2_5`,
`D2_6 0`, `D2_7`, `D2_8`, `D2_9`). -/
def InPaperChar2DiasList {F : Type*} [Field F] (P : StructMatrix F × StructMatrix F) : Prop :=
  (∃ δ₁ : F, P = D2_1 δ₁) ∨ (∃ β₁ : F, P = D2_2 β₁) ∨ (∃ β₁ : F, P = D2_3 β₁) ∨
  P = D2_4 ∨ P = D2_5 ∨ P = D2_6 0 ∨ P = D2_7 ∨ P = D2_8 ∨ P = D2_9

@[simp] theorem inPaperChar2DiasList_iff {F : Type*} [Field F]
    (P : StructMatrix F × StructMatrix F) :
    InPaperChar2DiasList P ↔
      (∃ δ₁ : F, P = D2_1 δ₁) ∨ (∃ β₁ : F, P = D2_2 β₁) ∨ (∃ β₁ : F, P = D2_3 β₁) ∨
      P = D2_4 ∨ P = D2_5 ∨ P = D2_6 0 ∨ P = D2_7 ∨ P = D2_8 ∨ P = D2_9 := by rfl

private theorem gf4_two_eq_zero : (2 : GF4) = 0 := by
  simpa using CharP.cast_eq_zero GF4 2

private theorem gf4_alpha_add_one_ne_zero : GF4.alpha + 1 ≠ 0 := fun h ↦
  GF4.alpha_ne_one (by linear_combination h - gf4_two_eq_zero)

private theorem gf4_mem_four (a : GF4) :
    a = 0 ∨ a = 1 ∨ a = GF4.alpha ∨ a = GF4.alpha + 1 := by
  let e : ZMod 2 × ZMod 2 ≃ GF4 :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.c0, x.c1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let : Fintype GF4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) e
  have hcard : Fintype.card GF4 = 4 := by
    rw [← Fintype.card_congr e]
    decide
  let s : Finset GF4 := {0, 1, GF4.alpha, GF4.alpha + 1}
  have hs : s.card = 4 := by
    have h01 : (0 : GF4) ≠ 1 := zero_ne_one
    have h0a : (0 : GF4) ≠ GF4.alpha := GF4.alpha_ne_zero.symm
    have h0a1 : (0 : GF4) ≠ GF4.alpha + 1 := gf4_alpha_add_one_ne_zero.symm
    have h1a : (1 : GF4) ≠ GF4.alpha := GF4.alpha_ne_one.symm
    have h1a1 : (1 : GF4) ≠ GF4.alpha + 1 := fun h ↦ GF4.alpha_ne_zero (by linear_combination -h)
    have haa1 : GF4.alpha ≠ GF4.alpha + 1 := fun h ↦ one_ne_zero (by linear_combination -h)
    simp [s, h01, h0a, h0a1, h1a, h1a1, haa1]
  have huniv : s = Finset.univ := Finset.eq_univ_of_card s (hs.trans hcard.symm)
  have hmem : a ∈ s := by rw [huniv]; exact Finset.mem_univ a
  simpa [s] using hmem

private theorem gf4_alpha_ne_add_sq (a : GF4) : (0 : GF4) ≠ GF4.alpha + a + a ^ 2 := by
  rcases gf4_mem_four a with rfl | rfl | rfl | rfl
  · intro h; exact GF4.alpha_ne_zero (by linear_combination -h)
  · intro h; exact GF4.alpha_ne_zero (by linear_combination -h - gf4_two_eq_zero)
  · intro h
    exact gf4_alpha_add_one_ne_zero
      (by linear_combination -h - GF4.alpha_sq - GF4.alpha * gf4_two_eq_zero)
  · intro h
    exact gf4_alpha_add_one_ne_zero
      (by linear_combination -h - GF4.alpha_sq - (2 * GF4.alpha + 1) * gf4_two_eq_zero)

/-- Disproof of completeness of the printed characteristic-2 diassociative list: over `GF4`,
`D2_6 GF4.alpha` has non-zero left product and is diassociative, yet is not isomorphic to any
dialgebra in `InPaperChar2DiasList` (because the printed list hardcodes `β₁ = 0` in `D2_6`). -/
theorem disproof_char2Dias_missing_D4_2_nz :
    let P : StructMatrix GF4 × StructMatrix GF4 := D2_6 GF4.alpha
    P.1 ≠ StructMatrix.zero GF4 ∧ IsDiasMSC P.1 P.2 ∧
      ∀ Q : StructMatrix GF4 × StructMatrix GF4, InPaperChar2DiasList Q →
        ¬ Nonempty (DialgebraEquiv GF4 (Dialg2 P.1 P.2) (Dialg2 Q.1 Q.2)) := by
  dsimp only
  have hP1 : InAs2Family .as4 (As2_4 GF4.alpha) := (inAs2Family_as4 _).mpr ⟨GF4.alpha, rfl⟩
  refine ⟨ne_zero_of_inAs2Family hP1, (isDiasMSC_As2_4_iff GF4.alpha _).mpr rfl, ?_⟩
  intro Q hQ heq
  obtain ⟨g, hg1, _⟩ := (dialg2_equiv_iff_exists_changeBasis _ _ _ _).mp heq
  simp only [D2_6_fst] at hg1
  rcases (inPaperChar2DiasList_iff Q).mp hQ with
    ⟨δ₁, rfl⟩ | ⟨β₁, rfl⟩ | ⟨β₁, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (as2_tag_unique hP1 ((inAs2Family_as1 _).mpr rfl) hg1) (by decide)
  · exact absurd (as2_tag_unique hP1 ((inAs2Family_as2 _).mpr ⟨β₁, rfl⟩) hg1) (by decide)
  · exact absurd (as2_tag_unique hP1 ((inAs2Family_as3 _).mpr rfl) hg1) (by decide)
  · exact absurd (as2_tag_unique hP1 ((inAs2Family_as3 _).mpr rfl) hg1) (by decide)
  · exact absurd (as2_tag_unique hP1 ((inAs2Family_as3 _).mpr rfl) hg1) (by decide)
  · simp only [D2_6_fst] at hg1
    obtain ⟨a, ha⟩ := (as2_4_equiv_iff GF4.alpha 0).mp ⟨g, hg1⟩
    exact gf4_alpha_ne_add_sq a ha
  · exact absurd (as2_tag_unique hP1 ((inAs2Family_as5 _).mpr rfl) hg1) (by decide)
  · exact absurd (as2_tag_unique hP1 ((inAs2Family_as5 _).mpr rfl) hg1) (by decide)
  · exact absurd (as2_tag_unique hP1 ((inAs2Family_as6 _).mpr rfl) hg1) (by decide)

/-- Disproof of uniqueness for the printed family `D2_3 β₁`: over `ZMod 2`, `D2_3 0` and `D2_3 1`
are distinct diassociative structure-constant pairs representing isomorphic dialgebras. -/
theorem disproof_char2Dias_D6_2_nonunique :
    IsDiasMSC (D2_3 (0 : ZMod 2)).1 (D2_3 (0 : ZMod 2)).2 ∧
    IsDiasMSC (D2_3 (1 : ZMod 2)).1 (D2_3 (1 : ZMod 2)).2 ∧
    (D2_3 (0 : ZMod 2)) ≠ D2_3 (1 : ZMod 2) ∧
    Nonempty (DialgebraEquiv (ZMod 2)
      (Dialg2 (D2_3 (0 : ZMod 2)).1 (D2_3 (0 : ZMod 2)).2)
      (Dialg2 (D2_3 (1 : ZMod 2)).1 (D2_3 (1 : ZMod 2)).2)) := by
  refine ⟨(isDiasMSC_As2_3_iff _).mpr (Or.inl ⟨0, rfl⟩),
    (isDiasMSC_As2_3_iff _).mpr (Or.inl ⟨1, rfl⟩), ?_, ?_⟩
  · intro h
    have h10 : (D2_3 (0 : ZMod 2)).2.β₁ = (D2_3 (1 : ZMod 2)).2.β₁ :=
      congrArg (fun p : StructMatrix (ZMod 2) × StructMatrix (ZMod 2) ↦ p.2.β₁) h
    simp only [D2_3_snd] at h10
    exact zero_ne_one h10
  · rcases d2_3_equiv_zero (F := ZMod 2) 1 with ⟨e⟩
    exact ⟨e.symm⟩

/-- Disproof of parameter uniqueness for the printed family `D2_2 β₁`: over `ZMod 2`, `D2_2 0` and
`D2_2 1` are distinct diassociative structure-constant pairs representing isomorphic dialgebras. -/
theorem disproof_char2Dias_D11_2_nonunique :
    IsDiasMSC (D2_2 (0 : ZMod 2)).1 (D2_2 (0 : ZMod 2)).2 ∧
    IsDiasMSC (D2_2 (1 : ZMod 2)).1 (D2_2 (1 : ZMod 2)).2 ∧
    (D2_2 (0 : ZMod 2)) ≠ D2_2 (1 : ZMod 2) ∧
    Nonempty (DialgebraEquiv (ZMod 2)
      (Dialg2 (D2_2 (0 : ZMod 2)).1 (D2_2 (0 : ZMod 2)).2)
      (Dialg2 (D2_2 (1 : ZMod 2)).1 (D2_2 (1 : ZMod 2)).2)) := by
  refine ⟨(isDiasMSC_As2_2_iff 0 _).mpr rfl, (isDiasMSC_As2_2_iff 1 _).mpr rfl, ?_, ?_⟩
  · intro h
    have h10 : (D2_2 (0 : ZMod 2)).1.β₁ = (D2_2 (1 : ZMod 2)).1.β₁ :=
      congrArg (fun p : StructMatrix (ZMod 2) × StructMatrix (ZMod 2) ↦ p.1.β₁) h
    simp only [D2_2_fst, As2_2_eq_structMatrix] at h10
    exact zero_ne_one h10
  · rw [d2_2_equiv_iff]
    exact ⟨1, 1, one_ne_zero, by decide⟩

/-- Disproof of completeness for zero-left dialgebras: over `ZMod 2`, `D2_0` is a non-trivial
diassociative algebra that is not isomorphic to any dialgebra in `InPaperChar2DiasList`. -/
theorem disproof_char2Dias_missing_zero_left :
    let P : StructMatrix (ZMod 2) × StructMatrix (ZMod 2) := D2_0
    (P.1 ≠ StructMatrix.zero (ZMod 2) ∨ P.2 ≠ StructMatrix.zero (ZMod 2)) ∧ IsDiasMSC P.1 P.2 ∧
      ∀ Q : StructMatrix (ZMod 2) × StructMatrix (ZMod 2), InPaperChar2DiasList Q →
        ¬ Nonempty (DialgebraEquiv (ZMod 2) (Dialg2 P.1 P.2) (Dialg2 Q.1 Q.2)) := by
  dsimp only
  refine ⟨Or.inr (ne_zero_of_inAs2Family ((inAs2Family_as1 _).mpr rfl)),
    isDiasMSC_inSharpD2Family ((inSharpD2Family_d0 _).mpr rfl), ?_⟩
  intro Q hQ
  have hQ1 : Q.1 ≠ StructMatrix.zero (ZMod 2) := by
    rcases (inPaperChar2DiasList_iff Q).mp hQ with
      ⟨δ₁, rfl⟩ | ⟨β₁, rfl⟩ | ⟨β₁, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_zero_of_inAs2Family ((inAs2Family_as1 _).mpr rfl)
    · exact ne_zero_of_inAs2Family ((inAs2Family_as2 _).mpr ⟨β₁, rfl⟩)
    · exact ne_zero_of_inAs2Family ((inAs2Family_as3 _).mpr rfl)
    · exact ne_zero_of_inAs2Family ((inAs2Family_as3 _).mpr rfl)
    · exact ne_zero_of_inAs2Family ((inAs2Family_as3 _).mpr rfl)
    · exact ne_zero_of_inAs2Family ((inAs2Family_as4 _).mpr ⟨0, rfl⟩)
    · exact ne_zero_of_inAs2Family ((inAs2Family_as5 _).mpr rfl)
    · exact ne_zero_of_inAs2Family ((inAs2Family_as5 _).mpr rfl)
    · exact ne_zero_of_inAs2Family ((inAs2Family_as6 _).mpr rfl)
  exact not_dialgEquiv_zero_left hQ1

/-- Non-vacuity witness for the characteristic-2 diassociative classification: over `ZMod 2`,
`Dialg2 D2_8.1 D2_8.2` is a two-dimensional diassociative algebra with non-zero left product
whose two dialgebra products are distinct. -/
theorem witness_char2Dias :
    let P : StructMatrix (ZMod 2) × StructMatrix (ZMod 2) := D2_8
    IsDiasMSC P.1 P.2 ∧
    Module.finrank (ZMod 2) (Dialg2 P.1 P.2) = 2 ∧
    (∃ x y : Dialg2 P.1 P.2, DialgebraRing.dashv x y ≠ 0) ∧
    (∃ x y : Dialg2 P.1 P.2, DialgebraRing.dashv x y ≠ DialgebraRing.vdash x y) := by
  dsimp only
  refine ⟨isDiasMSC_inSharpD2Family ((inSharpD2Family_d8 _).mpr rfl),
    Dialg2.finrank_dialg2 _ _, ?_, ?_⟩
  · refine ⟨Dialg2.basis D2_8.1 D2_8.2 0, Dialg2.basis D2_8.1 D2_8.2 0, fun h ↦ ?_⟩
    have h0 := congrArg Dialg2.fst h
    simp only [Dialg2.basis_zero, Dialg2.dashv_fst, Dialg2.e₁_fst, Dialg2.e₁_snd,
      Dialg2.zero_fst, D2_8_fst, As2_5_eq_structMatrix] at h0
    simp at h0
  · refine ⟨Dialg2.basis D2_8.1 D2_8.2 0, Dialg2.basis D2_8.1 D2_8.2 1, fun h ↦ ?_⟩
    have h1 := congrArg Dialg2.snd h
    simp only [Dialg2.basis_zero, Dialg2.basis_one, Dialg2.dashv_snd, Dialg2.vdash_snd,
      Dialg2.e₁_fst, Dialg2.e₁_snd, Dialg2.e₂_fst, Dialg2.e₂_snd, D2_8_fst, D2_8_snd,
      As2_5_eq_structMatrix, As2_6_eq_structMatrix] at h1
    simp at h1

end DisproofsAndWitnesses

end Papers.arxiv_2307_09927
