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

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Diassociative Algebras in Characteristic 3

This module formalizes Section 4.3 (`\ref{char3Dias}`, `main.tex`,
lines 1781–1915) unconditionally under standard Lean axioms over any field `F` of characteristic 3.

## Main declarations

- **Normal-form representatives**: `D3_0`, `D3_1`, `D3_2`, `D3_3`, `D3_4`, `D3_5`, `D3_6`, `D3_7`,
  `D3_8`, and the paper normal-form predicate `IsPaperD3NormalForm`.
- **Diassociativity characterizations**: `isDiasMSC_As3_1_iff`, `isDiasMSC_As3_2_iff`,
  `isDiasMSC_As3_3_iff`, `isDiasMSC_As3_4_iff`, `isDiasMSC_As3_5_iff`.
- **Orbit reduction and disjointness**: `d3_5_equiv_zero`, `d3_1_equiv_iff`, `d3_8_equiv_iff`,
  `SharpD3Tag`, `InSharpD3Family`, `isDiasMSC_inSharpD3Family`, and `sharpD3_tag_unique`.
- **Headline classifications**: `char3Dias_exists_paper_of_left_ne_zero`,
  `char3Dias_sharp_classification`, and `char3Dias_sharp_classification_left_ne_zero`.
- **Disproofs and witnesses**: `disproof_char3Dias_D3_5_nonunique`,
  `disproof_char3Dias_missing_zero_left`, and `witness_char3Dias`.

## Source correspondence and formalization notes

- `main.tex` (`arXiv:2307.09927v1`), Section 4.3 (lines 1781–1915),
  `Theorem \ref{char3Dias}` (lines 1873–1915).
- Two discrepancies in the literal printed statement of `Theorem \ref{char3Dias}` are refuted and
  resolved:
  1. Using the true automorphism group `mem_stabilizerMSC_As3_4`, the entire family `D3_5(δ₁)`
     collapses to a single isomorphism class represented by `D3_5(0)` (`d3_5_equiv_zero`,
     `disproof_char3Dias_D3_5_nonunique`), while `D3_5(0)`, `D3_6`, and `D3_7` remain pairwise
     non-isomorphic (`sharpD3_tag_unique`).
  2. The non-trivial zero-left dialgebra `D3_0 = (StructMatrix.zero F, As3_1)` is omitted from the
     printed list `D3_1`..`D3_8` (`disproof_char3Dias_missing_zero_left`); adding `D3_0` yields the
     complete, sharp 9-tag classification `char3Dias_sharp_classification`.
-/

public section

namespace Papers.arxiv_2307_09927

open Matrix TwoDimAlgebra TwoDimAlgebra.StructMatrix

section PrivateHelpers

variable {F : Type*} [Field F]

private theorem char3_three_eq_zero [CharP F 3] : (3 : F) = 0 := by
  simpa using CharP.cast_eq_zero F 3

private theorem char3_two_ne_zero [CharP F 3] : (2 : F) ≠ 0 := by
  intro h
  exact one_ne_zero (by linear_combination char3_three_eq_zero (F := F) - h : (1 : F) = 0)

omit [Field F] in
private theorem structMatrix_eq_iff (B : StructMatrix F) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : F) :
    B = ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄⟩ ↔
      B.α₁ = a₁ ∧ B.α₂ = a₂ ∧ B.α₃ = a₃ ∧ B.α₄ = a₄ ∧
      B.β₁ = b₁ ∧ B.β₂ = b₂ ∧ B.β₃ = b₃ ∧ B.β₄ = b₄ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact StructMatrix.ext h1 h2 h3 h4 h5 h6 h7 h8

private theorem gl2_diag_ne_zero_of_01_zero (g : GL (Fin 2) F) (hy : g 0 1 = 0) :
    g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  have hdet := gl_det_ne_zero g
  rw [hy, zero_mul, sub_zero] at hdet
  exact mul_ne_zero_iff.mp hdet

private theorem changeBasis_zero (g : GL (Fin 2) F) :
    (StructMatrix.zero F).changeBasis g = StructMatrix.zero F := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    (structMatrix_eq_zero_iff (StructMatrix.zero F)).mp rfl
  rw [structMatrix_eq_zero_iff, changeBasis_α₁, changeBasis_α₂, changeBasis_α₃,
    changeBasis_α₄, changeBasis_β₁, changeBasis_β₂, changeBasis_β₃, changeBasis_β₄]
  simp [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem eq_zero_of_changeBasis_eq_zero {g : GL (Fin 2) F} {A : StructMatrix F}
    (h : A.changeBasis g = StructMatrix.zero F) : A = StructMatrix.zero F := by
  have hinv : A = (A.changeBasis g).changeBasis g⁻¹ := by
    rw [changeBasis_mul, mul_inv_cancel, changeBasis_one]
  rw [hinv, h, changeBasis_zero]

private theorem changeBasis_lower_inv_β₂_β₃ {g : GL (Fin 2) F} {B B' : StructMatrix F}
    (hg00 : g 0 0 = 1) (hg01 : g 0 1 = 0)
    (hBβ₄ : B.β₄ = 0) (hB'α₂ : B'.α₂ = 0) (hB'α₃ : B'.α₃ = 0)
    (h : B.changeBasis g = B') :
    B'.β₂ = B.β₂ ∧ B'.β₃ = B.β₃ := by
  have ht : g 1 1 ≠ 0 := (gl2_diag_ne_zero_of_01_zero g hg01).2
  obtain ⟨_, _, _, _, _, h6, h7, _⟩ := (changeBasis_eq_iff g B B').mp h
  rw [hg00, hg01, hBβ₄, hB'α₂] at h6
  rw [hg00, hg01, hBβ₄, hB'α₃] at h7
  exact ⟨mul_left_cancel₀ ht (by linear_combination h6),
    mul_left_cancel₀ ht (by linear_combination h7)⟩

private theorem isDiasMSC_of_diassociativeRing_equiv {V : Type*} [DiassociativeRing V]
    [DialgebraModule F V] {A B : StructMatrix F} (e : DialgebraEquiv F V (Dialg2 A B)) :
    IsDiasMSC A B := by
  have surj (P : Dialg2 A B → Dialg2 A B → Dialg2 A B → Prop)
      (h : ∀ a b c, P (e a) (e b) (e c)) (x y z : Dialg2 A B) : P x y z := by
    obtain ⟨a, rfl⟩ := EquivLike.surjective e x
    obtain ⟨b, rfl⟩ := EquivLike.surjective e y
    obtain ⟨c, rfl⟩ := EquivLike.surjective e z
    exact h a b c
  refine ⟨surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_,
    surj _ fun a b c ↦ ?_, surj _ fun a b c ↦ ?_⟩
  · rw [← e.map_dashv, ← e.map_dashv, ← e.map_dashv, ← e.map_dashv,
      DiassociativeRing.dashv_assoc]
  · rw [← e.map_dashv, ← e.map_vdash, ← e.map_dashv, ← e.map_dashv,
      DiassociativeRing.dashv_dashv_eq_dashv_vdash']
  · rw [← e.map_vdash, ← e.map_dashv, ← e.map_dashv, ← e.map_vdash,
      DiassociativeRing.vdash_dashv]
  · rw [← e.map_vdash, ← e.map_dashv, ← e.map_vdash, ← e.map_vdash,
      DiassociativeRing.vdash_vdash_eq_dashv_vdash']
  · rw [← e.map_vdash, ← e.map_vdash, ← e.map_vdash, ← e.map_vdash,
      DiassociativeRing.vdash_assoc]

private theorem structMatrix_or_ne_zero_of_dialgEquiv {V : Type*} [DialgebraRing V]
    [DialgebraModule F V] {A B : StructMatrix F} (e : DialgebraEquiv F V (Dialg2 A B))
    (hnt : ∃ x y : V, DialgebraRing.dashv x y ≠ 0 ∨ DialgebraRing.vdash x y ≠ 0) :
    A ≠ StructMatrix.zero F ∨ B ≠ StructMatrix.zero F := by
  rw [← dialg2_exists_mul_ne_zero_iff]
  rcases hnt with ⟨x, y, hxy | hxy⟩
  · refine ⟨e x, e y, Or.inl fun h0 ↦ hxy (EquivLike.injective e ?_)⟩
    rw [e.map_dashv, h0, map_zero]
  · refine ⟨e x, e y, Or.inr fun h0 ↦ hxy (EquivLike.injective e ?_)⟩
    rw [e.map_vdash, h0, map_zero]

private theorem structMatrix_left_ne_zero_of_dialgEquiv {V : Type*} [DialgebraRing V]
    [DialgebraModule F V] {A B : StructMatrix F} (e : DialgebraEquiv F V (Dialg2 A B))
    (hnt : ∃ x y : V, DialgebraRing.dashv x y ≠ 0) : A ≠ StructMatrix.zero F := by
  intro hA
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (structMatrix_eq_zero_iff A).mp hA
  rcases hnt with ⟨x, y, hxy⟩
  apply hxy
  apply EquivLike.injective e
  rw [e.map_dashv, map_zero]
  ext <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

end PrivateHelpers

section Representatives

variable {F : Type*} [Field F]

/-- Zero-left diassociative normal form `(StructMatrix.zero F, As3_1)` over a field of
characteristic 3. -/
def D3_0 : StructMatrix F × StructMatrix F := (StructMatrix.zero F, As3_1)

/-- First characteristic-3 diassociative family `(As3_1, [[0, 0, 0, 0], [δ₁, 0, 0, 0]])`. -/
def D3_1 (δ₁ : F) : StructMatrix F × StructMatrix F := (As3_1, ⟨0, 0, 0, 0, δ₁, 0, 0, 0⟩)

/-- Second characteristic-3 diassociative representative `(As3_2, As3_2)`. -/
def D3_2 : StructMatrix F × StructMatrix F := (As3_2, As3_2)

/-- Third characteristic-3 diassociative representative `(As3_2, As3_3)`. -/
def D3_3 : StructMatrix F × StructMatrix F := (As3_2, As3_3)

/-- Fourth characteristic-3 diassociative representative `(As3_3, As3_3)`. -/
def D3_4 : StructMatrix F × StructMatrix F := (As3_3, As3_3)

/-- Fifth characteristic-3 diassociative family `(As3_4, [[2, 0, 0, 0], [δ₁, 0, 0, 0]])`. -/
def D3_5 (δ₁ : F) : StructMatrix F × StructMatrix F := (As3_4, ⟨2, 0, 0, 0, δ₁, 0, 0, 0⟩)

/-- Sixth characteristic-3 diassociative representative `(As3_4, [[2, 0, 0, 0], [0, 2, 0, 0]])`. -/
def D3_6 : StructMatrix F × StructMatrix F := (As3_4, ⟨2, 0, 0, 0, 0, 2, 0, 0⟩)

/-- Seventh characteristic-3 diassociative representative `(As3_4, As3_4)`. -/
def D3_7 : StructMatrix F × StructMatrix F := (As3_4, As3_4)

/-- Eighth characteristic-3 diassociative family `(As3_5 α₄, As3_5 α₄)`. -/
def D3_8 (α₄ : F) : StructMatrix F × StructMatrix F := (As3_5 α₄, As3_5 α₄)

theorem D3_0_def : (D3_0 : StructMatrix F × StructMatrix F) = (StructMatrix.zero F, As3_1) := by
  rfl
theorem D3_1_def (δ₁ : F) :
    (D3_1 δ₁ : StructMatrix F × StructMatrix F) = (As3_1, ⟨0, 0, 0, 0, δ₁, 0, 0, 0⟩) := by rfl
theorem D3_2_def : (D3_2 : StructMatrix F × StructMatrix F) = (As3_2, As3_2) := by rfl
theorem D3_3_def : (D3_3 : StructMatrix F × StructMatrix F) = (As3_2, As3_3) := by rfl
theorem D3_4_def : (D3_4 : StructMatrix F × StructMatrix F) = (As3_3, As3_3) := by rfl
theorem D3_5_def (δ₁ : F) :
    (D3_5 δ₁ : StructMatrix F × StructMatrix F) = (As3_4, ⟨2, 0, 0, 0, δ₁, 0, 0, 0⟩) := by rfl
theorem D3_6_def :
    (D3_6 : StructMatrix F × StructMatrix F) = (As3_4, ⟨2, 0, 0, 0, 0, 2, 0, 0⟩) := by rfl
theorem D3_7_def : (D3_7 : StructMatrix F × StructMatrix F) = (As3_4, As3_4) := by rfl
theorem D3_8_def (α₄ : F) :
    (D3_8 α₄ : StructMatrix F × StructMatrix F) = (As3_5 α₄, As3_5 α₄) := by rfl

@[simp] theorem D3_0_fst : (D3_0 : StructMatrix F × StructMatrix F).1 = StructMatrix.zero F := by
  rfl
@[simp] theorem D3_0_snd : (D3_0 : StructMatrix F × StructMatrix F).2 = As3_1 := by rfl
@[simp] theorem D3_1_fst (δ₁ : F) : (D3_1 δ₁).1 = As3_1 := by rfl
@[simp] theorem D3_1_snd (δ₁ : F) : (D3_1 δ₁).2 = ⟨0, 0, 0, 0, δ₁, 0, 0, 0⟩ := by rfl
@[simp] theorem D3_2_fst : (D3_2 : StructMatrix F × StructMatrix F).1 = As3_2 := by rfl
@[simp] theorem D3_2_snd : (D3_2 : StructMatrix F × StructMatrix F).2 = As3_2 := by rfl
@[simp] theorem D3_3_fst : (D3_3 : StructMatrix F × StructMatrix F).1 = As3_2 := by rfl
@[simp] theorem D3_3_snd : (D3_3 : StructMatrix F × StructMatrix F).2 = As3_3 := by rfl
@[simp] theorem D3_4_fst : (D3_4 : StructMatrix F × StructMatrix F).1 = As3_3 := by rfl
@[simp] theorem D3_4_snd : (D3_4 : StructMatrix F × StructMatrix F).2 = As3_3 := by rfl
@[simp] theorem D3_5_fst (δ₁ : F) : (D3_5 δ₁).1 = As3_4 := by rfl
@[simp] theorem D3_5_snd (δ₁ : F) : (D3_5 δ₁).2 = ⟨2, 0, 0, 0, δ₁, 0, 0, 0⟩ := by rfl
@[simp] theorem D3_6_fst : (D3_6 : StructMatrix F × StructMatrix F).1 = As3_4 := by rfl
@[simp] theorem D3_6_snd : (D3_6 : StructMatrix F × StructMatrix F).2 = ⟨2, 0, 0, 0, 0, 2, 0, 0⟩ :=
  by rfl
@[simp] theorem D3_7_fst : (D3_7 : StructMatrix F × StructMatrix F).1 = As3_4 := by rfl
@[simp] theorem D3_7_snd : (D3_7 : StructMatrix F × StructMatrix F).2 = As3_4 := by rfl
@[simp] theorem D3_8_fst (α₄ : F) : (D3_8 α₄).1 = As3_5 α₄ := by rfl
@[simp] theorem D3_8_snd (α₄ : F) : (D3_8 α₄).2 = As3_5 α₄ := by rfl

/-- Predicate stating that `P : StructMatrix F × StructMatrix F` lies in one of the eight
characteristic-3 diassociative normal-form families `D3_1`..`D3_8`. -/
def IsPaperD3NormalForm (P : StructMatrix F × StructMatrix F) : Prop :=
  (∃ δ₁, P = D3_1 δ₁) ∨ P = D3_2 ∨ P = D3_3 ∨ P = D3_4 ∨
    (∃ δ₁, P = D3_5 δ₁) ∨ P = D3_6 ∨ P = D3_7 ∨ (∃ α₄, P = D3_8 α₄)

theorem isPaperD3NormalForm_iff (P : StructMatrix F × StructMatrix F) :
    IsPaperD3NormalForm P ↔
      (∃ δ₁, P = D3_1 δ₁) ∨ P = D3_2 ∨ P = D3_3 ∨ P = D3_4 ∨
        (∃ δ₁, P = D3_5 δ₁) ∨ P = D3_6 ∨ P = D3_7 ∨ (∃ α₄, P = D3_8 α₄) := by
  rfl

end Representatives

section DiassociativityCharacterizations

variable {F : Type*} [Field F]

/-- Characterization of all diassociative right products `B` paired with left product `As3_1`. -/
theorem isDiasMSC_As3_1_iff [CharP F 3] (B : StructMatrix F) :
    IsDiasMSC As3_1 B ↔ ∃ δ₁ : F, B = ⟨0, 0, 0, 0, δ₁, 0, 0, 0⟩ := by
  have hA : IsAssocMSC (As3_1 : StructMatrix F) :=
    isAssocMSC_inAs3Family ((inAs3Family_as1 _).mpr rfl)
  constructor
  · intro h
    obtain ⟨h2, h3, h4, _⟩ := (isDiasMSC_iff_of_assoc hA).mp h
    rcases h2 with ⟨_, _, _, _, _, _, _, _, e2_9, e2_10, e2_11, e2_12, _, _, _, _⟩
    rcases h3 with ⟨_, _, _, _, _, _, _, _, e3_9, _, e3_11, _⟩
    rcases h4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, e4_13, _, _, _⟩
    rw [As3_1_eq_structMatrix] at e2_9 e2_10 e2_11 e2_12 e3_9 e3_11 e4_13
    have hg1 : B.α₁ = 0 := by linear_combination -e2_9
    have hg2 : B.α₂ = 0 := by linear_combination -e2_10
    have hg3 : B.α₃ = 0 := by linear_combination -e2_11
    have hg4 : B.α₄ = 0 := by linear_combination -e2_12
    have hd2 : B.β₂ = 0 := by linear_combination -e3_9 + hg1
    have hd4 : B.β₄ = 0 := by linear_combination -e3_11 + hg3
    have hd3 : B.β₃ = 0 := mul_self_eq_zero.mp (by linear_combination -e4_13 - B.β₁ * hg3)
    exact ⟨B.β₁, (structMatrix_eq_iff B _ _ _ _ _ _ _ _).mpr ⟨hg1, hg2, hg3, hg4, rfl, hd2, hd3,
      hd4⟩⟩
  · rintro ⟨δ₁, rfl⟩
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
      (ext <;> simp [As3_1_eq_structMatrix])

/-- Characterization of all diassociative right products `B` paired with left product `As3_2`. -/
theorem isDiasMSC_As3_2_iff [CharP F 3] (B : StructMatrix F) :
    IsDiasMSC As3_2 B ↔ B = As3_2 ∨ B = As3_3 := by
  have hA : IsAssocMSC (As3_2 : StructMatrix F) :=
    isAssocMSC_inAs3Family ((inAs3Family_as2 _).mpr rfl)
  constructor
  · intro h
    obtain ⟨h2, h3, h4, h5⟩ := (isDiasMSC_iff_of_assoc hA).mp h
    rw [isAssocMSC_iff_poly] at h5
    rcases h2 with ⟨e2_1, e2_2, e2_3, e2_4, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h3 with ⟨_, _, _, _, _, _, _, _, e3_9, _, e3_11, _⟩
    rcases h4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e4_16⟩
    rcases h5 with ⟨_, _, _, _, _, _, _, _, _, e5_10, _, _⟩
    rw [As3_2_eq_structMatrix] at e2_1 e2_2 e2_3 e2_4 e3_9 e3_11 e4_16
    have hg1 : B.α₁ = 1 := by linear_combination -e2_1
    have hg2 : B.α₂ = 0 := by linear_combination -e2_2
    have hg3 : B.α₃ = 0 := by linear_combination -e2_3
    have hg4 : B.α₄ = 0 := by linear_combination -e2_4
    have hd1 : B.β₁ = 0 := by linear_combination -e3_9
    have hd3 : B.β₃ = 0 := by linear_combination -e3_11
    have hd4 : B.β₄ = 0 := mul_self_eq_zero.mp (by linear_combination -e4_16 - B.β₂ * hg4)
    have hd2_eq : B.β₂ * (1 - B.β₂) = 0 := by
      linear_combination -e5_10 + (hg2 - hd4) * B.β₁ - B.β₂ * hg1
    rcases mul_eq_zero.mp hd2_eq with hd2 | hd2'
    · left
      rw [As3_2_eq_structMatrix]
      exact (structMatrix_eq_iff B _ _ _ _ _ _ _ _).mpr ⟨hg1, hg2, hg3, hg4, hd1, hd2, hd3, hd4⟩
    · right
      rw [As3_3_eq_structMatrix]
      have hd2 : B.β₂ = 1 := by linear_combination -hd2'
      exact (structMatrix_eq_iff B _ _ _ _ _ _ _ _).mpr ⟨hg1, hg2, hg3, hg4, hd1, hd2, hd3, hd4⟩
  · rintro (rfl | rfl) <;>
      (refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
        (ext <;> simp [As3_2_eq_structMatrix, As3_3_eq_structMatrix] <;> ring))

/-- Characterization of all diassociative right products `B` paired with left product `As3_3`:
since `e₁` is a left identity for `As3_3`, the second diassociativity axiom forces `B = As3_3`. -/
theorem isDiasMSC_As3_3_iff [CharP F 3] (B : StructMatrix F) :
    IsDiasMSC As3_3 B ↔ B = As3_3 := by
  constructor
  · intro h
    let u : Dialg2 (As3_3 : StructMatrix F) B := Dialg2.e₁ As3_3 B
    have hu_left (w : Dialg2 (As3_3 : StructMatrix F) B) : DialgebraRing.dashv u w = w := by
      ext <;> simp [u, As3_3_eq_structMatrix]
    have heq (x y : Dialg2 (As3_3 : StructMatrix F) B) :
        DialgebraRing.dashv x y = DialgebraRing.vdash x y := by
      rw [← hu_left (DialgebraRing.dashv x y), ← hu_left (DialgebraRing.vdash x y)]
      exact h.2.1 u x y
    have h11 := heq (Dialg2.e₁ As3_3 B) (Dialg2.e₁ As3_3 B)
    have h12 := heq (Dialg2.e₁ As3_3 B) (Dialg2.e₂ As3_3 B)
    have h21 := heq (Dialg2.e₂ As3_3 B) (Dialg2.e₁ As3_3 B)
    have h22 := heq (Dialg2.e₂ As3_3 B) (Dialg2.e₂ As3_3 B)
    exact StructMatrix.ext
      (by simpa using (congrArg Dialg2.fst h11).symm)
      (by simpa using (congrArg Dialg2.fst h12).symm)
      (by simpa using (congrArg Dialg2.fst h21).symm)
      (by simpa using (congrArg Dialg2.fst h22).symm)
      (by simpa using (congrArg Dialg2.snd h11).symm)
      (by simpa using (congrArg Dialg2.snd h12).symm)
      (by simpa using (congrArg Dialg2.snd h21).symm)
      (by simpa using (congrArg Dialg2.snd h22).symm)
  · rintro rfl
    exact (isDiasMSC_self_iff As3_3).mpr (isAssocMSC_inAs3Family ((inAs3Family_as3 _).mpr rfl))

/-- Characterization of all diassociative right products `B` paired with left product `As3_4`
over a field of characteristic 3. -/
theorem isDiasMSC_As3_4_iff [CharP F 3] (B : StructMatrix F) :
    IsDiasMSC As3_4 B ↔
      (∃ δ₁ : F, B = ⟨2, 0, 0, 0, δ₁, 0, 0, 0⟩) ∨ B = ⟨2, 0, 0, 0, 0, 2, 0, 0⟩ ∨ B = As3_4 := by
  have h2 : (2 : F) ≠ 0 := char3_two_ne_zero
  have hA : IsAssocMSC (As3_4 : StructMatrix F) :=
    isAssocMSC_inAs3Family ((inAs3Family_as4 _).mpr rfl)
  constructor
  · intro h
    obtain ⟨h2a, _, h4, h5⟩ := (isDiasMSC_iff_of_assoc hA).mp h
    rw [isAssocMSC_iff_poly] at h5
    rcases h2a with ⟨e2_1, e2_2, e2_3, e2_4, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h4 with ⟨_, _, _, _, _, _, _, _, e4_9, _, e4_11, _, e4_13, _, _, e4_16⟩
    rcases h5 with ⟨_, _, _, _, _, _, _, _, e5_9, e5_10, _, _⟩
    rw [As3_4_eq_structMatrix] at e2_1 e2_2 e2_3 e2_4 e4_9 e4_11 e4_13 e4_16
    have hg1 : B.α₁ = 2 := mul_left_cancel₀ h2 (by linear_combination -e2_1)
    have hg2 : B.α₂ = 0 := mul_left_cancel₀ h2 (by linear_combination -e2_2)
    have hg3 : B.α₃ = 0 := mul_left_cancel₀ h2 (by linear_combination -e2_3)
    have hg4 : B.α₄ = 0 := mul_left_cancel₀ h2 (by linear_combination -e2_4)
    have hd4 : B.β₄ = 0 := mul_self_eq_zero.mp (by linear_combination -e4_16 - B.β₂ * hg4)
    have hd3_d1 : B.β₃ * B.β₁ = 0 := by linear_combination -e4_9 - B.β₁ * hg1
    have hd3_d2 : B.β₃ * B.β₂ = 0 := by linear_combination -e4_11 - B.β₁ * hg2
    have hd3_fac : B.β₃ * (2 - B.β₃) = 0 := by linear_combination e4_13 + B.β₁ * hg3
    have hd2_fac : B.β₂ * (2 - B.β₂) = 0 := by
      linear_combination -e5_10 + (hg2 - hd4) * B.β₁ - B.β₂ * hg1
    rcases mul_eq_zero.mp hd3_fac with hd3 | hd3'
    · rcases mul_eq_zero.mp hd2_fac with hd2 | hd2'
      · left
        exact ⟨B.β₁, (structMatrix_eq_iff B _ _ _ _ _ _ _ _).mpr ⟨hg1, hg2, hg3, hg4, rfl, hd2, hd3,
          hd4⟩⟩
      · right; left
        have hd2 : B.β₂ = 2 := by linear_combination -hd2'
        have hd1 : B.β₁ = 0 :=
          (mul_eq_zero.mp (by linear_combination e5_9 - B.β₁ * hd2 + B.β₁ * hd3 :
            B.β₁ * 2 = 0)).resolve_right h2
        exact (structMatrix_eq_iff B _ _ _ _ _ _ _ _).mpr ⟨hg1, hg2, hg3, hg4, hd1, hd2, hd3, hd4⟩
    · right; right
      rw [As3_4_eq_structMatrix]
      have hd3 : B.β₃ = 2 := by linear_combination -hd3'
      have hd1 : B.β₁ = 0 :=
        (mul_eq_zero.mp (by linear_combination hd3_d1 - B.β₁ * hd3 :
          2 * B.β₁ = 0)).resolve_left h2
      have hd2 : B.β₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination hd3_d2 - B.β₂ * hd3 :
          2 * B.β₂ = 0)).resolve_left h2
      exact (structMatrix_eq_iff B _ _ _ _ _ _ _ _).mpr ⟨hg1, hg2, hg3, hg4, hd1, hd2, hd3, hd4⟩
  · rintro (⟨δ₁, rfl⟩ | rfl | rfl) <;>
      (refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
        (ext <;> simp only [Dialg2.dashv_fst, Dialg2.dashv_snd, Dialg2.vdash_fst, Dialg2.vdash_snd,
          As3_4_eq_structMatrix] <;> ring))

/-- Characterization of all diassociative right products `B` paired with left product `As3_5 α₄`
over a field of characteristic 3: since `2 • e₁` is a left identity for `As3_5 α₄`, the second
diassociativity axiom forces `B = As3_5 α₄`. -/
theorem isDiasMSC_As3_5_iff [CharP F 3] (α₄ : F) (B : StructMatrix F) :
    IsDiasMSC (As3_5 α₄) B ↔ B = As3_5 α₄ := by
  have h3 : (3 : F) = 0 := char3_three_eq_zero
  constructor
  · intro h
    let u : Dialg2 (As3_5 α₄) B := (2 : F) • Dialg2.e₁ (As3_5 α₄) B
    have hu_left (w : Dialg2 (As3_5 α₄) B) : DialgebraRing.dashv u w = w := by
      ext
      · simp only [Dialg2.dashv_fst, u, Dialg2.smul_fst, Dialg2.smul_snd, Dialg2.e₁_fst,
          Dialg2.e₁_snd, As3_5_eq_structMatrix]
        linear_combination w.fst * h3
      · simp only [Dialg2.dashv_snd, u, Dialg2.smul_fst, Dialg2.smul_snd, Dialg2.e₁_fst,
          Dialg2.e₁_snd, As3_5_eq_structMatrix]
        linear_combination w.snd * h3
    have heq (x y : Dialg2 (As3_5 α₄) B) :
        DialgebraRing.dashv x y = DialgebraRing.vdash x y := by
      rw [← hu_left (DialgebraRing.dashv x y), ← hu_left (DialgebraRing.vdash x y)]
      exact h.2.1 u x y
    have h11 := heq (Dialg2.e₁ (As3_5 α₄) B) (Dialg2.e₁ (As3_5 α₄) B)
    have h12 := heq (Dialg2.e₁ (As3_5 α₄) B) (Dialg2.e₂ (As3_5 α₄) B)
    have h21 := heq (Dialg2.e₂ (As3_5 α₄) B) (Dialg2.e₁ (As3_5 α₄) B)
    have h22 := heq (Dialg2.e₂ (As3_5 α₄) B) (Dialg2.e₂ (As3_5 α₄) B)
    exact StructMatrix.ext
      (by simpa using (congrArg Dialg2.fst h11).symm)
      (by simpa using (congrArg Dialg2.fst h12).symm)
      (by simpa using (congrArg Dialg2.fst h21).symm)
      (by simpa using (congrArg Dialg2.fst h22).symm)
      (by simpa using (congrArg Dialg2.snd h11).symm)
      (by simpa using (congrArg Dialg2.snd h12).symm)
      (by simpa using (congrArg Dialg2.snd h21).symm)
      (by simpa using (congrArg Dialg2.snd h22).symm)
  · rintro rfl
    exact (isDiasMSC_self_iff (As3_5 α₄)).mpr
      (isAssocMSC_inAs3Family ((inAs3Family_as5 _).mpr ⟨α₄, rfl⟩))

end DiassociativityCharacterizations

section OrbitReductionAndDisjointness

variable {F : Type*} [Field F]

/-- Over a field of characteristic 3, every algebra `D3_5(δ₁)` is isomorphic to `D3_5(0)` via the
automorphism `lowerTriGL 1 (-δ₁) 1 ∈ stabilizerMSC As3_4`. -/
theorem d3_5_equiv_zero [CharP F 3] (δ₁ : F) :
    Nonempty (DialgebraEquiv F (Dialg2 (D3_5 δ₁).1 (D3_5 δ₁).2)
      (Dialg2 (D3_5 (0 : F)).1 (D3_5 (0 : F)).2)) := by
  have h3 : (3 : F) = 0 := char3_three_eq_zero
  let g : GL (Fin 2) F := lowerTriGL 1 (-δ₁) 1 one_ne_zero one_ne_zero
  rw [dialg2_equiv_iff_exists_changeBasis]
  refine ⟨g, ?_, ?_⟩
  · change As3_4.changeBasis g = As3_4
    rw [As3_4_def, ← mem_stabilizerMSC_iff, mem_stabilizerMSC_As3_4]
    exact ⟨lowerTriGL_00 .., lowerTriGL_01 ..⟩
  · rw [changeBasis_eq_iff]
    simp only [g, D3_5_snd, lowerTriGL_00, lowerTriGL_01, lowerTriGL_10, lowerTriGL_11]
    refine ⟨by ring, by ring, by ring, by ring, ?_, by ring, by ring, by ring⟩
    linear_combination -δ₁ * h3

/-- Intra-family isomorphism criterion for `D3_1`: `D3_1(δ₁)` and `D3_1(δ₁')` are isomorphic if and
only if `δ₁ = δ₁'`. -/
theorem d3_1_equiv_iff (δ₁ δ₁' : F) :
    Nonempty (DialgebraEquiv F (Dialg2 (D3_1 δ₁).1 (D3_1 δ₁).2)
      (Dialg2 (D3_1 δ₁').1 (D3_1 δ₁').2)) ↔ δ₁ = δ₁' := by
  rw [dialg2_equiv_iff_exists_changeBasis]
  constructor
  · rintro ⟨g, hg1, hg2⟩
    have hstab : g ∈ stabilizerMSC (A13_3 : StructMatrix F) := by
      simpa [D3_1_fst, As3_1_def, mem_stabilizerMSC_iff] using hg1
    obtain ⟨hy, ht⟩ := (mem_stabilizerMSC_A13_3 g).mp hstab
    have hx : g 0 0 ≠ 0 := (gl2_diag_ne_zero_of_01_zero g hy).1
    obtain ⟨_, _, _, _, h5, _, _, _⟩ := (changeBasis_eq_iff g (D3_1 δ₁).2 (D3_1 δ₁').2).mp hg2
    simp only [D3_1_snd] at h5
    rw [ht] at h5
    exact (mul_left_cancel₀ (pow_ne_zero 2 hx) (by linear_combination h5)).symm
  · rintro rfl
    exact ⟨1, changeBasis_one _, changeBasis_one _⟩

/-- Intra-family isomorphism criterion for `D3_8`: `D3_8(α₄)` and `D3_8(α₄')` are isomorphic if and
only if `α₄' = a ^ 2 * α₄` for some `a ≠ 0`. -/
theorem d3_8_equiv_iff (α₄ α₄' : F) :
    Nonempty (DialgebraEquiv F (Dialg2 (D3_8 α₄).1 (D3_8 α₄).2)
      (Dialg2 (D3_8 α₄').1 (D3_8 α₄').2)) ↔ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄ := by
  rw [dialg2_equiv_iff_exists_changeBasis]
  simp only [D3_8_fst, D3_8_snd, and_self]
  exact as3_5_equiv_iff α₄ α₄'

/-- Sharp family tags for the nine pairwise disjoint characteristic-3 diassociative classes. -/
inductive SharpD3Tag
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8
  deriving DecidableEq

/-- Membership of `P : StructMatrix F × StructMatrix F` in the `t`-th sharp characteristic-3
diassociative normal-form family. -/
def InSharpD3Family (t : SharpD3Tag) (P : StructMatrix F × StructMatrix F) : Prop :=
  match t with
  | .d0 => P = D3_0
  | .d1 => ∃ δ₁, P = D3_1 δ₁
  | .d2 => P = D3_2
  | .d3 => P = D3_3
  | .d4 => P = D3_4
  | .d5 => P = D3_5 0
  | .d6 => P = D3_6
  | .d7 => P = D3_7
  | .d8 => ∃ α₄, P = D3_8 α₄

@[simp] theorem inSharpD3Family_d0 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d0 P ↔ P = D3_0 := by rfl
@[simp] theorem inSharpD3Family_d1 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d1 P ↔ ∃ δ₁, P = D3_1 δ₁ := by rfl
@[simp] theorem inSharpD3Family_d2 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d2 P ↔ P = D3_2 := by rfl
@[simp] theorem inSharpD3Family_d3 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d3 P ↔ P = D3_3 := by rfl
@[simp] theorem inSharpD3Family_d4 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d4 P ↔ P = D3_4 := by rfl
@[simp] theorem inSharpD3Family_d5 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d5 P ↔ P = D3_5 0 := by rfl
@[simp] theorem inSharpD3Family_d6 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d6 P ↔ P = D3_6 := by rfl
@[simp] theorem inSharpD3Family_d7 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d7 P ↔ P = D3_7 := by rfl
@[simp] theorem inSharpD3Family_d8 (P : StructMatrix F × StructMatrix F) :
    InSharpD3Family .d8 P ↔ ∃ α₄, P = D3_8 α₄ := by rfl

/-- Every representative in `InSharpD3Family t P` is diassociative over a field of
characteristic 3. -/
theorem isDiasMSC_inSharpD3Family [CharP F 3] {t : SharpD3Tag}
    {P : StructMatrix F × StructMatrix F} (h : InSharpD3Family t P) : IsDiasMSC P.1 P.2 := by
  cases t
  · rw [inSharpD3Family_d0] at h; subst h
    simpa [D3_0_fst, D3_0_snd, As3_1_eq_structMatrix] using isDiasMSC_zero_left_canonical (F := F)
  · rcases (inSharpD3Family_d1 P).mp h with ⟨δ₁, rfl⟩
    exact (isDiasMSC_As3_1_iff _).mpr ⟨δ₁, rfl⟩
  · rw [inSharpD3Family_d2] at h; subst h
    exact (isDiasMSC_As3_2_iff _).mpr (Or.inl rfl)
  · rw [inSharpD3Family_d3] at h; subst h
    exact (isDiasMSC_As3_2_iff _).mpr (Or.inr rfl)
  · rw [inSharpD3Family_d4] at h; subst h
    exact (isDiasMSC_As3_3_iff _).mpr rfl
  · rw [inSharpD3Family_d5] at h; subst h
    exact (isDiasMSC_As3_4_iff _).mpr (Or.inl ⟨0, rfl⟩)
  · rw [inSharpD3Family_d6] at h; subst h
    exact (isDiasMSC_As3_4_iff _).mpr (Or.inr (Or.inl rfl))
  · rw [inSharpD3Family_d7] at h; subst h
    exact (isDiasMSC_As3_4_iff _).mpr (Or.inr (Or.inr rfl))
  · rcases (inSharpD3Family_d8 P).mp h with ⟨α₄, rfl⟩
    exact (isDiasMSC_As3_5_iff α₄ _).mpr rfl

private def sharpD3ToAs3Tag : SharpD3Tag → As3Tag
  | .d0 => .as1 | .d1 => .as1 | .d2 => .as2 | .d3 => .as2 | .d4 => .as3
  | .d5 => .as4 | .d6 => .as4 | .d7 => .as4 | .d8 => .as5

private theorem inAs3Family_fst_of_inSharpD3Family {t : SharpD3Tag} (ht : t ≠ .d0)
    {P : StructMatrix F × StructMatrix F} (h : InSharpD3Family t P) :
    InAs3Family (sharpD3ToAs3Tag t) P.1 := by
  cases t
  · exact absurd rfl ht
  · rcases (inSharpD3Family_d1 P).mp h with ⟨δ₁, rfl⟩; exact (inAs3Family_as1 _).mpr rfl
  · rw [inSharpD3Family_d2] at h; subst h; exact (inAs3Family_as2 _).mpr rfl
  · rw [inSharpD3Family_d3] at h; subst h; exact (inAs3Family_as2 _).mpr rfl
  · rw [inSharpD3Family_d4] at h; subst h; exact (inAs3Family_as3 _).mpr rfl
  · rw [inSharpD3Family_d5] at h; subst h; exact (inAs3Family_as4 _).mpr rfl
  · rw [inSharpD3Family_d6] at h; subst h; exact (inAs3Family_as4 _).mpr rfl
  · rw [inSharpD3Family_d7] at h; subst h; exact (inAs3Family_as4 _).mpr rfl
  · rcases (inSharpD3Family_d8 P).mp h with ⟨α₄, rfl⟩; exact (inAs3Family_as5 _).mpr ⟨α₄, rfl⟩

private theorem as3_4_snd_ne [CharP F 3] {B₁ B₂ : StructMatrix F} {g : GL (Fin 2) F}
    (hg1 : As3_4.changeBasis g = As3_4) (hg2 : B₁.changeBasis g = B₂)
    (hB₁β₄ : B₁.β₄ = 0) (hB₂α₂ : B₂.α₂ = 0) (hB₂α₃ : B₂.α₃ = 0)
    (hne : B₂.β₂ ≠ B₁.β₂ ∨ B₂.β₃ ≠ B₁.β₃) : False := by
  have hstab : g ∈ stabilizerMSC (A3_3 (2 : F) 0 0) := by
    simpa [As3_4_def, mem_stabilizerMSC_iff] using hg1
  obtain ⟨hx, hy⟩ := (mem_stabilizerMSC_As3_4 g).mp hstab
  obtain ⟨hβ₂, hβ₃⟩ := changeBasis_lower_inv_β₂_β₃ hx hy hB₁β₄ hB₂α₂ hB₂α₃ hg2
  exact hne.elim (· hβ₂) (· hβ₃)

/-- Pairwise disjointness of the nine sharp characteristic-3 diassociative families, using the
true automorphism group `mem_stabilizerMSC_As3_4` to separate `D3_5(0)`, `D3_6`, and `D3_7`. -/
theorem sharpD3_tag_unique [CharP F 3] {t₁ t₂ : SharpD3Tag}
    {P₁ P₂ : StructMatrix F × StructMatrix F}
    (h₁ : InSharpD3Family t₁ P₁) (h₂ : InSharpD3Family t₂ P₂)
    (he : Nonempty (DialgebraEquiv F (Dialg2 P₁.1 P₁.2) (Dialg2 P₂.1 P₂.2))) : t₁ = t₂ := by
  obtain ⟨g, hg1, hg2⟩ := (dialg2_equiv_iff_exists_changeBasis P₁.1 P₁.2 P₂.1 P₂.2).mp he
  by_cases ht₁ : t₁ = .d0
  · subst ht₁; rw [inSharpD3Family_d0] at h₁; subst h₁
    by_contra ht₂
    have hP₂ : P₂.1 ≠ StructMatrix.zero F := ne_zero_of_inAs3Family
      (inAs3Family_fst_of_inSharpD3Family (fun h ↦ ht₂ h.symm) h₂)
    rw [D3_0_fst, changeBasis_zero] at hg1
    exact hP₂ hg1.symm
  · by_cases ht₂ : t₂ = .d0
    · subst ht₂; rw [inSharpD3Family_d0] at h₂; subst h₂
      have hP₁ : P₁.1 ≠ StructMatrix.zero F :=
        ne_zero_of_inAs3Family (inAs3Family_fst_of_inSharpD3Family ht₁ h₁)
      rw [D3_0_fst] at hg1
      exact absurd (eq_zero_of_changeBasis_eq_zero hg1) hP₁
    · have has := as3_tag_unique (inAs3Family_fst_of_inSharpD3Family ht₁ h₁)
        (inAs3Family_fst_of_inSharpD3Family ht₂ h₂) hg1
      have h20 : (2 : F) ≠ 0 := char3_two_ne_zero
      cases t₁ <;> cases t₂
      all_goals try first
        | rfl
        | exact absurd rfl ht₁
        | exact absurd rfl ht₂
        | exact absurd has (by decide)
      · rw [inSharpD3Family_d2] at h₁; rw [inSharpD3Family_d3] at h₂; subst h₁ h₂
        have hstab : g ∈ stabilizerMSC (A3_3 (1 : F) 0 0) := by
          simpa [D3_2_fst, D3_3_fst, As3_2_def, mem_stabilizerMSC_iff] using hg1
        obtain ⟨hx, hy, _⟩ := (mem_stabilizerMSC_As3_2 g).mp hstab
        obtain ⟨hβ₂, _⟩ := changeBasis_lower_inv_β₂_β₃ hx hy
          (by simp [D3_2_snd, As3_2_eq_structMatrix])
          (by simp [D3_3_snd, As3_3_eq_structMatrix])
          (by simp [D3_3_snd, As3_3_eq_structMatrix]) hg2
        simp [D3_2_snd, D3_3_snd, As3_2_eq_structMatrix, As3_3_eq_structMatrix] at hβ₂
      · rw [inSharpD3Family_d3] at h₁; rw [inSharpD3Family_d2] at h₂; subst h₁ h₂
        have hstab : g ∈ stabilizerMSC (A3_3 (1 : F) 0 0) := by
          simpa [D3_2_fst, D3_3_fst, As3_2_def, mem_stabilizerMSC_iff] using hg1
        obtain ⟨hx, hy, _⟩ := (mem_stabilizerMSC_As3_2 g).mp hstab
        obtain ⟨hβ₂, _⟩ := changeBasis_lower_inv_β₂_β₃ hx hy
          (by simp [D3_3_snd, As3_3_eq_structMatrix])
          (by simp [D3_2_snd, As3_2_eq_structMatrix])
          (by simp [D3_2_snd, As3_2_eq_structMatrix]) hg2
        simp [D3_2_snd, D3_3_snd, As3_2_eq_structMatrix, As3_3_eq_structMatrix] at hβ₂
      · rw [inSharpD3Family_d5] at h₁; rw [inSharpD3Family_d6] at h₂; subst h₁ h₂
        exact False.elim (as3_4_snd_ne hg1 hg2 (by simp) (by simp) (by simp)
          (Or.inl (by simp [h20])))
      · rw [inSharpD3Family_d5] at h₁; rw [inSharpD3Family_d7] at h₂; subst h₁ h₂
        exact False.elim (as3_4_snd_ne hg1 hg2 (by simp) (by simp [As3_4_eq_structMatrix])
          (by simp [As3_4_eq_structMatrix]) (Or.inr (by simp [As3_4_eq_structMatrix, h20])))
      · rw [inSharpD3Family_d6] at h₁; rw [inSharpD3Family_d5] at h₂; subst h₁ h₂
        exact False.elim (as3_4_snd_ne hg1 hg2 (by simp) (by simp) (by simp)
          (Or.inl (by simp [h20.symm])))
      · rw [inSharpD3Family_d6] at h₁; rw [inSharpD3Family_d7] at h₂; subst h₁ h₂
        exact False.elim (as3_4_snd_ne hg1 hg2 (by simp) (by simp [As3_4_eq_structMatrix])
          (by simp [As3_4_eq_structMatrix]) (Or.inl (by simp [As3_4_eq_structMatrix, h20.symm])))
      · rw [inSharpD3Family_d7] at h₁; rw [inSharpD3Family_d5] at h₂; subst h₁ h₂
        exact False.elim (as3_4_snd_ne hg1 hg2 (by simp [As3_4_eq_structMatrix]) (by simp) (by simp)
          (Or.inr (by simp [As3_4_eq_structMatrix, h20.symm])))
      · rw [inSharpD3Family_d7] at h₁; rw [inSharpD3Family_d6] at h₂; subst h₁ h₂
        exact False.elim (as3_4_snd_ne hg1 hg2 (by simp [As3_4_eq_structMatrix]) (by simp) (by simp)
          (Or.inl (by simp [As3_4_eq_structMatrix, h20])))

end OrbitReductionAndDisjointness

section HeadlineClassifications

variable {F : Type*} [Field F]

/-- Every characteristic-3 diassociative coordinate algebra `Dialg2 A B` with non-zero left product
`A ≠ StructMatrix.zero F` is isomorphic to one of the eight normal-form families `D3_1`..`D3_8`. -/
theorem char3Dias_exists_paper_of_left_ne_zero [CharP F 3] {A B : StructMatrix F}
    (hA : A ≠ StructMatrix.zero F) (hd : IsDiasMSC A B) :
    ∃ P : StructMatrix F × StructMatrix F, IsPaperD3NormalForm P ∧
      Nonempty (DialgebraEquiv F (Dialg2 A B) (Dialg2 P.1 P.2)) := by
  obtain ⟨A', hA'nf, g, hg⟩ := char3Asso_exists hA (isDiasMSC_to_isAssocMSC_left hd)
  let B' : StructMatrix F := B.changeBasis g
  have hd' : IsDiasMSC A' B' := hg ▸ (isDiasMSC_changeBasis_iff g A B).mpr hd
  have he : Nonempty (DialgebraEquiv F (Dialg2 A B) (Dialg2 A' B')) :=
    (dialg2_equiv_iff_exists_changeBasis A B A' B').mpr ⟨g, hg, rfl⟩
  obtain ⟨t, ht⟩ := (isAs3NormalForm_iff A').mp hA'nf
  cases t
  · rw [inAs3Family_as1] at ht; subst ht
    obtain ⟨δ₁, hB'⟩ := (isDiasMSC_As3_1_iff B').mp hd'
    rw [hB'] at he
    exact ⟨D3_1 δ₁, Or.inl ⟨δ₁, rfl⟩, he⟩
  · rw [inAs3Family_as2] at ht; subst ht
    rcases (isDiasMSC_As3_2_iff B').mp hd' with hB' | hB'
    · rw [hB'] at he; exact ⟨D3_2, Or.inr (Or.inl rfl), he⟩
    · rw [hB'] at he; exact ⟨D3_3, Or.inr (Or.inr (Or.inl rfl)), he⟩
  · rw [inAs3Family_as3] at ht; subst ht
    have hB' := (isDiasMSC_As3_3_iff B').mp hd'
    rw [hB'] at he
    exact ⟨D3_4, Or.inr (Or.inr (Or.inr (Or.inl rfl))), he⟩
  · rw [inAs3Family_as4] at ht; subst ht
    rcases (isDiasMSC_As3_4_iff B').mp hd' with ⟨δ₁, hB'⟩ | hB' | hB'
    · rw [hB'] at he
      exact ⟨D3_5 δ₁, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨δ₁, rfl⟩)))), he⟩
    · rw [hB'] at he
      exact ⟨D3_6, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), he⟩
    · rw [hB'] at he
      exact ⟨D3_7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), he⟩
  · rcases (inAs3Family_as5 A').mp ht with ⟨α₄, rfl⟩
    have hB' := (isDiasMSC_As3_5_iff α₄ B').mp hd'
    rw [hB'] at he
    exact ⟨D3_8 α₄, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨α₄, rfl⟩)))))), he⟩

private theorem char3Dias_exists_sharp_of_left_ne_zero [CharP F 3] {A B : StructMatrix F}
    (hA : A ≠ StructMatrix.zero F) (hd : IsDiasMSC A B) :
    ∃ t : SharpD3Tag, t ≠ .d0 ∧ ∃ P : StructMatrix F × StructMatrix F, InSharpD3Family t P ∧
      Nonempty (DialgebraEquiv F (Dialg2 A B) (Dialg2 P.1 P.2)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := char3Dias_exists_paper_of_left_ne_zero hA hd
  rcases (isPaperD3NormalForm_iff P).mp hP with
    ⟨δ₁, rfl⟩ | rfl | rfl | rfl | ⟨δ₁, rfl⟩ | rfl | rfl | ⟨α₄, rfl⟩
  · exact ⟨.d1, by decide, D3_1 δ₁, ⟨δ₁, rfl⟩, ⟨e⟩⟩
  · exact ⟨.d2, by decide, D3_2, rfl, ⟨e⟩⟩
  · exact ⟨.d3, by decide, D3_3, rfl, ⟨e⟩⟩
  · exact ⟨.d4, by decide, D3_4, rfl, ⟨e⟩⟩
  · obtain ⟨e0⟩ := d3_5_equiv_zero δ₁
    exact ⟨.d5, by decide, D3_5 0, rfl, ⟨e.trans e0⟩⟩
  · exact ⟨.d6, by decide, D3_6, rfl, ⟨e⟩⟩
  · exact ⟨.d7, by decide, D3_7, rfl, ⟨e⟩⟩
  · exact ⟨.d8, by decide, D3_8 α₄, ⟨α₄, rfl⟩, ⟨e⟩⟩

/-- Complete sharp classification of non-trivial two-dimensional diassociative algebras over any
field `F` of characteristic 3: every such dialgebra is isomorphic to `Dialg2 P.1 P.2` for a
unique sharp family tag `t : SharpD3Tag` among `D3_0`, `D3_1(δ₁)`, `D3_2`, `D3_3`, `D3_4`,
`D3_5(0)`, `D3_6`, `D3_7`, and `D3_8(α₄)`. -/
theorem char3Dias_sharp_classification [CharP F 3]
    (V : Type*) [DiassociativeRing V] [DialgebraModule F V]
    (hdim : Module.finrank F V = 2)
    (hnt : ∃ x y : V, DialgebraRing.dashv x y ≠ 0 ∨ DialgebraRing.vdash x y ≠ 0) :
    ∃! t : SharpD3Tag, ∃ P : StructMatrix F × StructMatrix F, InSharpD3Family t P ∧
      Nonempty (DialgebraEquiv F V (Dialg2 P.1 P.2)) := by
  obtain ⟨A, B, ⟨eV⟩⟩ := exists_dialg2_equiv (F := F) V hdim
  have hd : IsDiasMSC A B := isDiasMSC_of_diassociativeRing_equiv eV
  have hAB : A ≠ StructMatrix.zero F ∨ B ≠ StructMatrix.zero F :=
    structMatrix_or_ne_zero_of_dialgEquiv eV hnt
  have hex : ∃ t : SharpD3Tag, ∃ P : StructMatrix F × StructMatrix F, InSharpD3Family t P ∧
      Nonempty (DialgebraEquiv F V (Dialg2 P.1 P.2)) := by
    by_cases hA : A = StructMatrix.zero F
    · subst hA
      have hB : B ≠ StructMatrix.zero F := hAB.resolve_left (not_not.mpr rfl)
      obtain ⟨g, hgB⟩ := isDiasMSC_zero_left_normalForm hB hd
      obtain ⟨e0⟩ :=
        (dialg2_equiv_iff_exists_changeBasis (StructMatrix.zero F) B D3_0.1 D3_0.2).mpr
          ⟨g, changeBasis_zero g, by simpa [D3_0_snd, As3_1_eq_structMatrix] using hgB⟩
      exact ⟨.d0, D3_0, rfl, ⟨eV.trans e0⟩⟩
    · obtain ⟨t, _, P, hP, ⟨eP⟩⟩ := char3Dias_exists_sharp_of_left_ne_zero hA hd
      exact ⟨t, P, hP, ⟨eV.trans eP⟩⟩
  obtain ⟨t, P, hP, ⟨eVP⟩⟩ := hex
  refine ⟨t, ⟨P, hP, ⟨eVP⟩⟩, ?_⟩
  rintro t' ⟨P', hP', ⟨eVP'⟩⟩
  exact (sharpD3_tag_unique hP hP' ⟨eVP.symm.trans eVP'⟩).symm

/-- Sharp classification of two-dimensional diassociative algebras with non-zero left product
over any field `F` of characteristic 3: every such dialgebra realizes a unique tag
`t : SharpD3Tag` with `t ≠ .d0`. -/
theorem char3Dias_sharp_classification_left_ne_zero [CharP F 3]
    (V : Type*) [DiassociativeRing V] [DialgebraModule F V]
    (hdim : Module.finrank F V = 2)
    (hnt : ∃ x y : V, DialgebraRing.dashv x y ≠ 0) :
    ∃! t : SharpD3Tag, t ≠ .d0 ∧ ∃ P : StructMatrix F × StructMatrix F, InSharpD3Family t P ∧
      Nonempty (DialgebraEquiv F V (Dialg2 P.1 P.2)) := by
  obtain ⟨A, B, ⟨eV⟩⟩ := exists_dialg2_equiv (F := F) V hdim
  have hd : IsDiasMSC A B := isDiasMSC_of_diassociativeRing_equiv eV
  have hA : A ≠ StructMatrix.zero F := structMatrix_left_ne_zero_of_dialgEquiv eV hnt
  obtain ⟨t, ht0, P, hP, ⟨eP⟩⟩ := char3Dias_exists_sharp_of_left_ne_zero hA hd
  refine ⟨t, ⟨ht0, P, hP, ⟨eV.trans eP⟩⟩, ?_⟩
  rintro t' ⟨_, P', hP', ⟨eVP'⟩⟩
  exact (sharpD3_tag_unique hP hP' ⟨(eV.trans eP).symm.trans eVP'⟩).symm

end HeadlineClassifications

section DisproofsAndWitnesses

local instance instFactPrimeThreeDialgChar3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Disproof of the uniqueness claim for the family `D3_5(δ₁)` over any field `F` of
characteristic 3: `D3_5(0)` and `D3_5(1)` have distinct structure-constant matrices yet define
isomorphic diassociative algebras. -/
theorem disproof_char3Dias_D3_5_nonunique (F : Type*) [Field F] [CharP F 3] :
    IsDiasMSC (D3_5 (0 : F)).1 (D3_5 (0 : F)).2 ∧
    IsDiasMSC (D3_5 (1 : F)).1 (D3_5 (1 : F)).2 ∧
    (D3_5 (0 : F)) ≠ D3_5 (1 : F) ∧
    Nonempty (DialgebraEquiv F
      (Dialg2 (D3_5 (0 : F)).1 (D3_5 (0 : F)).2)
      (Dialg2 (D3_5 (1 : F)).1 (D3_5 (1 : F)).2)) := by
  refine ⟨(isDiasMSC_As3_4_iff _).mpr (Or.inl ⟨0, rfl⟩),
    (isDiasMSC_As3_4_iff _).mpr (Or.inl ⟨1, rfl⟩), ?_,
    (d3_5_equiv_zero (1 : F)).map DialgebraEquiv.symm⟩
  intro h
  have hβ₁ : (D3_5 (0 : F)).2.β₁ = (D3_5 (1 : F)).2.β₁ := congrArg (fun P ↦ P.2.β₁) h
  simp only [D3_5_snd] at hβ₁
  exact zero_ne_one hβ₁

/-- Disproof of the completeness of the eight-family list `D3_1`..`D3_8` over `ZMod 3`:
`D3_0 = (StructMatrix.zero (ZMod 3), As3_1)` defines a non-trivial two-dimensional diassociative
algebra that is not isomorphic to any algebra in `IsPaperD3NormalForm`. -/
theorem disproof_char3Dias_missing_zero_left :
    let P₀ : StructMatrix (ZMod 3) × StructMatrix (ZMod 3) := D3_0
    IsDiasMSC P₀.1 P₀.2 ∧
    (∃ x y : Dialg2 P₀.1 P₀.2,
      DialgebraRing.dashv x y ≠ 0 ∨ DialgebraRing.vdash x y ≠ 0) ∧
    ∀ P : StructMatrix (ZMod 3) × StructMatrix (ZMod 3), IsPaperD3NormalForm P →
      ¬ Nonempty (DialgebraEquiv (ZMod 3) (Dialg2 P₀.1 P₀.2) (Dialg2 P.1 P.2)) := by
  dsimp only
  refine ⟨isDiasMSC_inSharpD3Family (t := .d0) rfl, ?_, ?_⟩
  · rw [dialg2_exists_mul_ne_zero_iff]
    exact Or.inr (ne_zero_of_inAs3Family ((inAs3Family_as1 _).mpr rfl))
  · intro P hP
    have hP1 : P.1 ≠ StructMatrix.zero (ZMod 3) := by
      rcases (isPaperD3NormalForm_iff P).mp hP with
        ⟨δ₁, rfl⟩ | rfl | rfl | rfl | ⟨δ₁, rfl⟩ | rfl | rfl | ⟨α₄, rfl⟩
      · exact ne_zero_of_inAs3Family ((inAs3Family_as1 _).mpr rfl)
      · exact ne_zero_of_inAs3Family ((inAs3Family_as2 _).mpr rfl)
      · exact ne_zero_of_inAs3Family ((inAs3Family_as2 _).mpr rfl)
      · exact ne_zero_of_inAs3Family ((inAs3Family_as3 _).mpr rfl)
      · exact ne_zero_of_inAs3Family ((inAs3Family_as4 _).mpr rfl)
      · exact ne_zero_of_inAs3Family ((inAs3Family_as4 _).mpr rfl)
      · exact ne_zero_of_inAs3Family ((inAs3Family_as4 _).mpr rfl)
      · exact ne_zero_of_inAs3Family ((inAs3Family_as5 _).mpr ⟨α₄, rfl⟩)
    change ¬ Nonempty (DialgebraEquiv (ZMod 3)
      (Dialg2 (StructMatrix.zero (ZMod 3)) D3_0.2) (Dialg2 P.1 P.2))
    exact not_dialgEquiv_zero_left hP1

/-- Non-vacuity witness for the sharp characteristic-3 diassociative classification over `ZMod 3`:
`Dialg2 D3_3.1 D3_3.2` is a genuine two-dimensional diassociative algebra with distinct non-zero
left and right products realizing the sharp class `.d3`. -/
theorem witness_char3Dias :
    let P : StructMatrix (ZMod 3) × StructMatrix (ZMod 3) := D3_3
    let V := Dialg2 P.1 P.2
    IsDiasMSC P.1 P.2 ∧
    Module.finrank (ZMod 3) V = 2 ∧
    (∃ x y : V, DialgebraRing.dashv x y ≠ 0) ∧
    (∃ x y : V, DialgebraRing.dashv x y ≠ DialgebraRing.vdash x y) ∧
    (∀ t : SharpD3Tag, ∀ Q : StructMatrix (ZMod 3) × StructMatrix (ZMod 3), InSharpD3Family t Q →
      Nonempty (DialgebraEquiv (ZMod 3) V (Dialg2 Q.1 Q.2)) → t = .d3) := by
  dsimp only
  refine ⟨isDiasMSC_inSharpD3Family (t := .d3) rfl, Dialg2.finrank_dialg2 D3_3.1 D3_3.2,
    ?_, ?_, ?_⟩
  · refine ⟨Dialg2.e₁ D3_3.1 D3_3.2, Dialg2.e₁ D3_3.1 D3_3.2, fun h0 ↦ ?_⟩
    have hc := congrArg Dialg2.fst h0
    simp [D3_3_fst, As3_2_eq_structMatrix] at hc
  · refine ⟨Dialg2.e₁ D3_3.1 D3_3.2, Dialg2.e₂ D3_3.1 D3_3.2, fun heq ↦ ?_⟩
    have hc := congrArg Dialg2.snd heq
    simp [D3_3_fst, D3_3_snd, As3_2_eq_structMatrix, As3_3_eq_structMatrix] at hc
  · intro t Q hQ he
    exact (sharpD3_tag_unique (t₁ := .d3) rfl hQ he).symm

end DisproofsAndWitnesses

end Papers.arxiv_2307_09927
