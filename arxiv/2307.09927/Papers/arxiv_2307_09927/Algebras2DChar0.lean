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

public import Papers.arxiv_2307_09927.Algebras2DChar0Reps
public import Papers.arxiv_2307_09927.Algebras2DChar0Unique
public import Papers.arxiv_2307_09927.Defs
public import Papers.arxiv_2307_09927.TraceInvariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras in Characteristic Not 2, 3

This module formalizes `Theorem \ref{Char0}` (`main.tex`,
lines 262–350) over any field `F` with `[NeZero (2 : F)] [NeZero (3 : F)]`, unconditionally under
standard Lean axioms: existence of canonical normal forms (`char0_exists_normalForm`), exact
intra-family `GL (Fin 2) F` orbit equivalences (`char0_orbit_A1`..`char0_orbit_A13`), and
unique classification (`char0_classification`).
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section Existence

variable {F : Type*} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_ne_zero_iff (g : GL (Fin 2) F) (M : StructMatrix F) :
    M.changeBasis g ≠ StructMatrix.zero F ↔ M ≠ StructMatrix.zero F := by
  rw [← structMatrix_isNonZeroMul_iff_ne_zero, ← structMatrix_isNonZeroMul_iff_ne_zero]
  exact (NonAssocAlgebra.isNonZeroMul_congr (M.changeBasisAlgEquiv g)).symm

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem exists_normalForm_traceDet_ne_zero {A : StructMatrix F} (hdet : A.traceDet ≠ 0) :
    ∃ B : StructMatrix F, IsChar0NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  obtain ⟨g, hr1, hr2, hl1, hl2⟩ := exists_rightTrace_1_0_leftTrace_0_1 hdet
  set B := A.changeBasis g
  rw [rightTrace₁_def] at hr1
  rw [rightTrace₂_def] at hr2
  rw [leftTrace₁_def] at hl1
  rw [leftTrace₂_def] at hl2
  have hB : B = A1_0 B.α₁ B.α₂ B.α₄ B.β₁ := by
    rw [A1_0_def]
    ext <;> dsimp only
    · linear_combination hl2 - hr2
    · linear_combination hl1
    · linear_combination hr1
    · linear_combination hr2
  refine ⟨B, ?_, g, rfl⟩
  rw [isChar0NormalForm_iff]
  exact ⟨.a1, (inChar0Family_a1 B).mpr ⟨B.α₁, B.α₂, B.α₄, B.β₁, hB⟩⟩

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem exists_normalForm_rank1R_reduced (a₁ a₄ b₁ b₂ : F) :
    ∃ B : StructMatrix F, IsChar0NormalForm B ∧
      ∃ h : GL (Fin 2) F,
        (⟨a₁, 0, 0, a₄, b₁, b₂, 1 - a₁, 0⟩ : StructMatrix F).changeBasis h = B := by
  by_cases ha₄ : a₄ ≠ 0
  · by_cases hb₁ : b₁ = 0
    · subst hb₁
      refine ⟨A3_0 a₁ a₄ b₂, ?_, 1, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a3, (inChar0Family_a3 _).mpr ⟨a₁, a₄, b₂, rfl⟩⟩
      · rw [changeBasis_one, A3_0_def]
    · refine ⟨A2_0 a₁ (b₁ ^ 2 * a₄) b₂, ?_, gLower 0 b₁ hb₁, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a2, (inChar0Family_a2 _).mpr
          ⟨a₁, b₁ ^ 2 * a₄, b₂, mul_ne_zero (pow_ne_zero 2 hb₁) ha₄, rfl⟩⟩
      · rw [changeBasis_gLower, A2_0_def]
        ext <;> dsimp only <;> simp [hb₁]
  · have ha₄0 : a₄ = 0 := not_ne_iff.mp ha₄
    subst ha₄0
    by_cases hlin : b₂ + 1 - 2 * a₁ ≠ 0
    · set c := -b₁ / (b₂ + 1 - 2 * a₁)
      refine ⟨A3_0 a₁ 0 b₂, ?_, gLower c 1 one_ne_zero, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a3, (inChar0Family_a3 _).mpr ⟨a₁, 0, b₂, rfl⟩⟩
      · rw [changeBasis_gLower, A3_0_def]
        have hnum : b₁ + c * (b₂ + (1 - a₁)) - c * a₁ = 0 := by
          dsimp [c]
          field_simp [hlin]
          ring
        ext <;> dsimp only <;> simp [hnum]
    · have hb₂ : b₂ = 2 * a₁ - 1 := by
        have h0 := not_ne_iff.mp hlin
        linear_combination h0
      subst hb₂
      by_cases hb₁ : b₁ = 0
      · subst hb₁
        refine ⟨A3_0 a₁ 0 (2 * a₁ - 1), ?_, 1, ?_⟩
        · rw [isChar0NormalForm_iff]
          exact ⟨.a3, (inChar0Family_a3 _).mpr ⟨a₁, 0, 2 * a₁ - 1, rfl⟩⟩
        · rw [changeBasis_one, A3_0_def]
      · refine ⟨A5_0 a₁, ?_, gLower 0 b₁ hb₁, ?_⟩
        · rw [isChar0NormalForm_iff]
          exact ⟨.a5, (inChar0Family_a5 _).mpr ⟨a₁, rfl⟩⟩
        · rw [changeBasis_gLower, A5_0_def]
          ext <;> dsimp only <;> simp [hb₁]

omit [NeZero (3 : F)] in
private theorem exists_normalForm_rightTrace_ne_zero {A : StructMatrix F}
    (hdet : A.traceDet = 0) (hr : ¬ (A.rightTrace₁ = 0 ∧ A.rightTrace₂ = 0)) :
    ∃ B : StructMatrix F, IsChar0NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  let v : Fin 2 → F := ![A.rightTrace₁, A.rightTrace₂]
  have hv : v ≠ 0 := fun h ↦ hr ⟨congrFun h 0, congrFun h 1⟩
  obtain ⟨g₁, hr0, hr1⟩ := exists_gl_covec_eq_e0 hv
  set A₁ := A.changeBasis g₁
  have hR1 : A₁.rightTrace₁ = 1 := by
    rw [rightTrace₁_changeBasis]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hr0
    linear_combination hr0
  have hR2 : A₁.rightTrace₂ = 0 := by
    rw [rightTrace₂_changeBasis]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hr1
    linear_combination hr1
  have hdet₁ : A₁.traceDet = 0 := (A.traceDet_eq_zero_iff_of_changeBasis g₁).mpr hdet
  have hL2 : A₁.leftTrace₂ = 0 := by
    rw [traceDet_def, hR1, hR2] at hdet₁
    linear_combination -hdet₁
  rw [rightTrace₁_def] at hR1
  rw [rightTrace₂_def] at hR2
  rw [leftTrace₂_def] at hL2
  set a₁ := A₁.α₁
  set a₄ := A₁.α₄
  set b₁ := A₁.β₁
  set b₂ := A₁.β₂
  set b₄ := A₁.β₄
  have hA₁ : A₁ = ⟨a₁, -b₄, -b₄, a₄, b₁, b₂, 1 - a₁, b₄⟩ := by
    ext <;> dsimp only
    · linear_combination hR2
    · linear_combination hL2
    · linear_combination hR1
  by_cases ha₄ : a₄ ≠ 0
  · set c := b₄ / a₄
    set g₂ := gLower c 1 one_ne_zero
    have hred : A₁.changeBasis g₂ = ⟨a₁ + c * (-2 * b₄) + c ^ 2 * a₄, 0, 0, a₄,
        b₁ + c * (b₂ + 1 - a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * a₄),
        b₂ + c * b₄ - c * (-b₄ + c * a₄),
        1 - (a₁ + c * (-2 * b₄) + c ^ 2 * a₄), 0⟩ := by
      rw [hA₁, changeBasis_gLower]
      have h01 : (1 : F) * (-b₄ + c * a₄) = 0 := by dsimp [c]; field_simp [ha₄]; ring
      have h13 : (1 : F) * (b₄ - c * a₄) = 0 := by dsimp [c]; field_simp [ha₄]; ring
      ext <;> dsimp only <;> try simp only [h01, h13]
      all_goals ring
    obtain ⟨B, hB, g₃, hg₃⟩ := exists_normalForm_rank1R_reduced
      (a₁ + c * (-2 * b₄) + c ^ 2 * a₄) a₄
      (b₁ + c * (b₂ + 1 - a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * a₄))
      (b₂ + c * b₄ - c * (-b₄ + c * a₄))
    refine ⟨B, hB, g₁ * g₂ * g₃, ?_⟩
    rw [← changeBasis_mul, ← changeBasis_mul, hred, hg₃]
  · have ha₄0 : a₄ = 0 := not_ne_iff.mp ha₄
    rw [ha₄0] at hA₁
    by_cases hb₄ : b₄ ≠ 0
    · have h2 : (2 : F) ≠ 0 := NeZero.ne 2
      set c := a₁ / (2 * b₄)
      set d := -b₄⁻¹
      have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb₄)
      set g₂ := gLower c d hd
      set b₁' := (b₁ + c * (b₂ + 1 - a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * 0)) / d
      set b₂' := b₂ + c * b₄ - c * (-b₄ + c * 0)
      refine ⟨A4_0 b₁' b₂', ?_, g₁ * g₂, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a4, (inChar0Family_a4 _).mpr ⟨b₁', b₂', rfl⟩⟩
      · rw [← changeBasis_mul]
        change A₁.changeBasis g₂ = A4_0 b₁' b₂'
        rw [hA₁, changeBasis_gLower, A4_0_def]
        ext <;> dsimp only [b₁', b₂', c, d] <;>
          first | (field_simp [h2, hb₄]; done) | (field_simp [h2, hb₄]; ring)
    · have hb₄0 : b₄ = 0 := not_ne_iff.mp hb₄
      rw [hb₄0, neg_zero] at hA₁
      obtain ⟨B, hB, g₂, hg₂⟩ := exists_normalForm_rank1R_reduced a₁ 0 b₁ b₂
      refine ⟨B, hB, g₁ * g₂, ?_⟩
      rw [← changeBasis_mul]
      change A₁.changeBasis g₂ = B
      rw [hA₁, hg₂]

omit [NeZero (2 : F)] in
private theorem exists_normalForm_rank1L_reduced (a₁ a₄ b₁ : F) :
    ∃ B : StructMatrix F, IsChar0NormalForm B ∧
      ∃ h : GL (Fin 2) F,
        (⟨a₁, 0, 0, a₄, b₁, 1 - a₁, -a₁, 0⟩ : StructMatrix F).changeBasis h = B := by
  by_cases ha₄ : a₄ ≠ 0
  · by_cases hb₁ : b₁ = 0
    · subst hb₁
      refine ⟨A7_0 a₁ a₄, ?_, 1, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a7, (inChar0Family_a7 _).mpr ⟨a₁, a₄, rfl⟩⟩
      · rw [changeBasis_one, A7_0_def]
    · refine ⟨A6_0 a₁ (b₁ ^ 2 * a₄), ?_, gLower 0 b₁ hb₁, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a6, (inChar0Family_a6 _).mpr
          ⟨a₁, b₁ ^ 2 * a₄, mul_ne_zero (pow_ne_zero 2 hb₁) ha₄, rfl⟩⟩
      · rw [changeBasis_gLower, A6_0_def]
        ext <;> dsimp only <;> simp [hb₁]
  · have ha₄0 : a₄ = 0 := not_ne_iff.mp ha₄
    subst ha₄0
    by_cases hlin : 1 - 3 * a₁ ≠ 0
    · set c := -b₁ / (1 - 3 * a₁)
      refine ⟨A7_0 a₁ 0, ?_, gLower c 1 one_ne_zero, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a7, (inChar0Family_a7 _).mpr ⟨a₁, 0, rfl⟩⟩
      · rw [changeBasis_gLower, A7_0_def]
        have hnum : b₁ + c * (1 - a₁ + -a₁) - c * a₁ = 0 := by
          dsimp [c]
          field_simp [hlin]
          ring
        ext <;> dsimp only <;> simp [hnum]
    · have h3 : (3 : F) ≠ 0 := NeZero.ne 3
      have ha₁ : a₁ = 1 / 3 := by
        have h0 := not_ne_iff.mp hlin
        field_simp [h3]
        linear_combination -h0
      subst ha₁
      by_cases hb₁ : b₁ = 0
      · subst hb₁
        refine ⟨A7_0 (1 / 3) 0, ?_, 1, ?_⟩
        · rw [isChar0NormalForm_iff]
          exact ⟨.a7, (inChar0Family_a7 _).mpr ⟨1 / 3, 0, rfl⟩⟩
        · rw [changeBasis_one, A7_0_def]
      · refine ⟨A9_0, ?_, gLower 0 b₁ hb₁, ?_⟩
        · rw [isChar0NormalForm_iff]
          exact ⟨.a9, (inChar0Family_a9 _).mpr rfl⟩
        · rw [changeBasis_gLower, A9_0_def]
          ext <;> dsimp only <;>
            first | (field_simp [h3, hb₁]; done) | (field_simp [h3, hb₁]; ring)

private theorem exists_normalForm_rightTrace_zero_leftTrace_ne_zero {A : StructMatrix F}
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0)
    (hl : ¬ (A.leftTrace₁ = 0 ∧ A.leftTrace₂ = 0)) :
    ∃ B : StructMatrix F, IsChar0NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  let v : Fin 2 → F := ![A.leftTrace₁, A.leftTrace₂]
  have hv : v ≠ 0 := fun h ↦ hl ⟨congrFun h 0, congrFun h 1⟩
  obtain ⟨g₁, hl0, hl1⟩ := exists_gl_covec_eq_e0 hv
  set A₁ := A.changeBasis g₁
  have hR1 : A₁.rightTrace₁ = 0 := by rw [rightTrace₁_changeBasis, hr1, hr2]; ring
  have hR2 : A₁.rightTrace₂ = 0 := by rw [rightTrace₂_changeBasis, hr1, hr2]; ring
  have hL1 : A₁.leftTrace₁ = 1 := by
    rw [leftTrace₁_changeBasis]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hl0
    linear_combination hl0
  have hL2 : A₁.leftTrace₂ = 0 := by
    rw [leftTrace₂_changeBasis]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hl1
    linear_combination hl1
  rw [rightTrace₁_def] at hR1
  rw [rightTrace₂_def] at hR2
  rw [leftTrace₁_def] at hL1
  rw [leftTrace₂_def] at hL2
  set a₁ := A₁.α₁
  set a₄ := A₁.α₄
  set b₁ := A₁.β₁
  set b₄ := A₁.β₄
  have hA₁ : A₁ = ⟨a₁, -b₄, -b₄, a₄, b₁, 1 - a₁, -a₁, b₄⟩ := by
    ext <;> dsimp only
    · linear_combination hR2
    · linear_combination hL2
    · linear_combination hL1
    · linear_combination hR1
  by_cases ha₄ : a₄ ≠ 0
  · set c := b₄ / a₄
    set g₂ := gLower c 1 one_ne_zero
    have hred : A₁.changeBasis g₂ = ⟨a₁ + c * (-2 * b₄) + c ^ 2 * a₄, 0, 0, a₄,
        b₁ + c * (1 - 2 * a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * a₄),
        1 - (a₁ + c * (-2 * b₄) + c ^ 2 * a₄),
        -(a₁ + c * (-2 * b₄) + c ^ 2 * a₄), 0⟩ := by
      rw [hA₁, changeBasis_gLower]
      have h01 : (1 : F) * (-b₄ + c * a₄) = 0 := by dsimp [c]; field_simp [ha₄]; ring
      have h13 : (1 : F) * (b₄ - c * a₄) = 0 := by dsimp [c]; field_simp [ha₄]; ring
      ext <;> dsimp only <;> try simp only [h01, h13]
      all_goals ring
    obtain ⟨B, hB, g₃, hg₃⟩ := exists_normalForm_rank1L_reduced
      (a₁ + c * (-2 * b₄) + c ^ 2 * a₄) a₄
      (b₁ + c * (1 - 2 * a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * a₄))
    refine ⟨B, hB, g₁ * g₂ * g₃, ?_⟩
    rw [← changeBasis_mul, ← changeBasis_mul, hred, hg₃]
  · have ha₄0 : a₄ = 0 := not_ne_iff.mp ha₄
    rw [ha₄0] at hA₁
    by_cases hb₄ : b₄ ≠ 0
    · have h2 : (2 : F) ≠ 0 := NeZero.ne 2
      set c := a₁ / (2 * b₄)
      set d := -b₄⁻¹
      have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb₄)
      set g₂ := gLower c d hd
      set b₁' := (b₁ + c * (1 - 2 * a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * 0)) / d
      refine ⟨A8_0 b₁', ?_, g₁ * g₂, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a8, (inChar0Family_a8 _).mpr ⟨b₁', rfl⟩⟩
      · rw [← changeBasis_mul]
        change A₁.changeBasis g₂ = A8_0 b₁'
        rw [hA₁, changeBasis_gLower, A8_0_def]
        ext <;> dsimp only [b₁', c, d] <;>
          first | (field_simp [h2, hb₄]; done) | (field_simp [h2, hb₄]; ring)
    · have hb₄0 : b₄ = 0 := not_ne_iff.mp hb₄
      rw [hb₄0, neg_zero] at hA₁
      obtain ⟨B, hB, g₂, hg₂⟩ := exists_normalForm_rank1L_reduced a₁ 0 b₁
      refine ⟨B, hB, g₁ * g₂, ?_⟩
      rw [← changeBasis_mul]
      change A₁.changeBasis g₂ = B
      rw [hA₁, hg₂]

private theorem exists_normalForm_traceless_with_root {A : StructMatrix F}
    (hA : A ≠ StructMatrix.zero F)
    (hl1 : A.leftTrace₁ = 0) (hl2 : A.leftTrace₂ = 0)
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0)
    (hroot : ¬ NoNontrivDetV2 A) :
    ∃ B : StructMatrix F, IsChar0NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have h3 : (3 : F) ≠ 0 := NeZero.ne 3
  rw [noNontrivDetV2_iff] at hroot
  push Not at hroot
  rcases hroot with ⟨x, y, hxy, hdet0⟩
  obtain ⟨g₁, hg10, hg11⟩ := exists_gl_col0_eq hxy
  set A₁ := A.changeBasis g₁
  obtain ⟨hl1₁, hl2₁, hr1₁, hr2₁⟩ :=
    (A.traces_eq_zero_iff_of_changeBasis g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
  have hA₁_ne : A₁ ≠ StructMatrix.zero F := (changeBasis_ne_zero_iff g₁ A).mpr hA
  have hdetA₁ : detV2 A₁ 1 0 = 0 := by
    have hmul := detV2_changeBasis g₁ A 1 0
    have hdetg1 := gl_det_ne_zero g₁
    rw [hg10, hg11] at hdetg1
    rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, hg10, hg11, hdet0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hdetg1
  have hb₁0 : A₁.β₁ = 0 := by
    rw [detV2_eq_of_tr_zero hl1₁ hl2₁ hr1₁ hr2₁ 1 0] at hdetA₁
    linear_combination hdetA₁
  obtain ⟨hβ₂, hα₃, hβ₃, hα₂⟩ := traceless_entries hl1₁ hl2₁ hr1₁ hr2₁
  set a₁ := A₁.α₁
  set b₄ := A₁.β₄
  set a₄ := A₁.α₄
  have hA₁ : A₁ = ⟨a₁, -b₄, -b₄, a₄, 0, -a₁, -a₁, b₄⟩ :=
    StructMatrix.ext rfl hα₂ hα₃ rfl hb₁0 hβ₂ hβ₃ rfl
  have reduce_from_w (a₁' b₄' : F) (hb₄' : b₄' ≠ 0) :
      ∃ B : StructMatrix F, IsChar0NormalForm B ∧
        ∃ h : GL (Fin 2) F,
          (⟨a₁', -b₄', -b₄', 0, 0, -a₁', -a₁', b₄'⟩ : StructMatrix F).changeBasis h = B := by
    set d := -b₄'⁻¹
    have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb₄')
    set c := a₁' / (2 * b₄')
    set b₁' := (0 + c * (-a₁' + -a₁') + c ^ 2 * b₄' - c * (a₁' + c * (-2 * b₄') + c ^ 2 * 0)) / d
    refine ⟨A12_0 b₁', ?_, gLower c d hd, ?_⟩
    · rw [isChar0NormalForm_iff]
      exact ⟨.a12, (inChar0Family_a12 _).mpr ⟨b₁', rfl⟩⟩
    · rw [changeBasis_gLower, A12_0_def]
      ext <;> dsimp only [b₁', c, d] <;>
        first | (field_simp [h2, hb₄']; done) | (field_simp [h2, hb₄']; ring)
  by_cases ha₄ : a₄ = 0
  · rw [ha₄] at hA₁
    by_cases hb₄ : b₄ = 0
    · rw [hb₄, neg_zero] at hA₁
      have ha₁ : a₁ ≠ 0 := by
        intro ha₁0
        apply hA₁_ne
        rw [structMatrix_eq_zero_iff, hA₁, ha₁0, neg_zero]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      set g₂ := gl2Mk (0 : F) (-a₁⁻¹) (1 : F) 0
        (by rw [zero_mul, mul_one, zero_sub, neg_neg]; exact inv_ne_zero ha₁)
      refine ⟨A12_0 0, ?_, g₁ * g₂, ?_⟩
      · rw [isChar0NormalForm_iff]
        exact ⟨.a12, (inChar0Family_a12 _).mpr ⟨0, rfl⟩⟩
      · rw [← changeBasis_mul]
        change A₁.changeBasis g₂ = A12_0 0
        rw [hA₁, A12_0_def, changeBasis_eq_iff]
        simp only [g₂, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | (field_simp [ha₁]; done) | (field_simp [ha₁]; ring)
    · obtain ⟨B, hB, g₂, hg₂⟩ := reduce_from_w a₁ b₄ hb₄
      refine ⟨B, hB, g₁ * g₂, ?_⟩
      rw [← changeBasis_mul]
      change A₁.changeBasis g₂ = B
      rw [hA₁, hg₂]
  · by_cases hb₄ : b₄ ≠ 0
    · by_cases ha₁ : a₁ = 0
      · set c := a₄ / (3 * b₄)
        set g₂ := gl2Mk (1 : F) c 0 1 (by rw [mul_one, mul_zero, sub_zero]; exact one_ne_zero)
        have hA₂_eq : A₁.changeBasis g₂ = ⟨0, -b₄, -b₄, 0, 0, 0, 0, b₄⟩ := by
          rw [hA₁, ha₁, neg_zero, changeBasis_eq_iff]
          simp only [g₂, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, c]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first | (field_simp [h3, hb₄]; done) | (field_simp [h3, hb₄]; ring)
        obtain ⟨B, hB, g₃, hg₃⟩ := reduce_from_w 0 b₄ hb₄
        refine ⟨B, hB, g₁ * g₂ * g₃, ?_⟩
        have hneg0 : (-0 : F) = 0 := neg_zero
        rw [hneg0] at hg₃
        rw [← changeBasis_mul, ← changeBasis_mul, hA₂_eq, hg₃]
      · set c := b₄ / (2 * a₁)
        set g₂ := gl2Mk (1 : F) c 0 1 (by rw [mul_one, mul_zero, sub_zero]; exact one_ne_zero)
        set a₄' := 3 * c ^ 2 * a₁ - 3 * c * b₄ + a₄
        have hA₂_eq : A₁.changeBasis g₂ = ⟨a₁, 0, 0, a₄', 0, -a₁, -a₁, 0⟩ := by
          rw [hA₁, changeBasis_eq_iff]
          simp only [g₂, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, c, a₄']
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first | (field_simp [h2, ha₁]; done) | (field_simp [h2, ha₁]; ring)
        set g₃ := gl2Mk (0 : F) (-a₁⁻¹) (1 : F) 0
          (by rw [zero_mul, mul_one, zero_sub, neg_neg]; exact inv_ne_zero ha₁)
        set b₁' := -a₄' * a₁
        refine ⟨A12_0 b₁', ?_, g₁ * g₂ * g₃, ?_⟩
        · rw [isChar0NormalForm_iff]
          exact ⟨.a12, (inChar0Family_a12 _).mpr ⟨b₁', rfl⟩⟩
        · rw [← changeBasis_mul, ← changeBasis_mul, hA₂_eq, A12_0_def, changeBasis_eq_iff]
          simp only [g₃, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, b₁']
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first | (field_simp [ha₁]; done) | (field_simp [ha₁]; ring)
    · have hb₄0 : b₄ = 0 := not_ne_iff.mp hb₄
      rw [hb₄0, neg_zero] at hA₁
      by_cases ha₁ : a₁ = 0
      · rw [ha₁, neg_zero] at hA₁
        set g₂ := gl2Mk (0 : F) a₄ (1 : F) 0
          (by rw [zero_mul, mul_one, zero_sub]; exact neg_ne_zero.mpr ha₄)
        refine ⟨A13_0, ?_, g₁ * g₂, ?_⟩
        · rw [isChar0NormalForm_iff]
          exact ⟨.a13, (inChar0Family_a13 _).mpr rfl⟩
        · rw [← changeBasis_mul]
          change A₁.changeBasis g₂ = A13_0
          rw [hA₁, A13_0_def, changeBasis_eq_iff]
          simp only [g₂, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
          refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      · set g₂ := gl2Mk (0 : F) (-a₁⁻¹) (1 : F) 0
          (by rw [zero_mul, mul_one, zero_sub, neg_neg]; exact inv_ne_zero ha₁)
        set b₁' := -a₄ * a₁
        refine ⟨A12_0 b₁', ?_, g₁ * g₂, ?_⟩
        · rw [isChar0NormalForm_iff]
          exact ⟨.a12, (inChar0Family_a12 _).mpr ⟨b₁', rfl⟩⟩
        · rw [← changeBasis_mul]
          change A₁.changeBasis g₂ = A12_0 b₁'
          rw [hA₁, A12_0_def, changeBasis_eq_iff]
          simp only [g₂, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, b₁']
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first | (field_simp [ha₁]; done) | (field_simp [ha₁]; ring)

private theorem exists_normalForm_traceless {A : StructMatrix F}
    (hA : A ≠ StructMatrix.zero F)
    (hl1 : A.leftTrace₁ = 0) (hl2 : A.leftTrace₂ = 0)
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0) :
    ∃ B : StructMatrix F, IsChar0NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  by_cases hdet : NoNontrivDetV2 A
  · by_cases hq : NoNontrivQForm A
    · have hdet10 : detV2 A 1 0 ≠ 0 := (noNontrivDetV2_iff A).mp hdet 1 0 (Or.inl one_ne_zero)
      have hq10 : qForm A 1 0 ≠ 0 := (noNontrivQForm_iff A).mp hq 1 0 (Or.inl one_ne_zero)
      let v : A.Alg := ⟨1, 0⟩
      have hred := changeBasis_of_basis_v_vsq hl1 hl2 hr1 hr2 v hdet10
      dsimp only [v] at hred
      set q := qForm A 1 0
      set w : A.Alg := v * v
      have hdet' : (1 : F) * w.snd - w.fst * 0 ≠ 0 := by
        have hdv := detV2_eq_alg A v
        rw [mul_comm w.fst 0]
        change v.fst * (v * v).snd - v.snd * (v * v).fst ≠ 0
        rw [← hdv]
        exact hdet10
      set g₁ := gl2Mk (1 : F) w.fst 0 w.snd hdet'
      set a₄ := (A.changeBasis g₁).α₄
      have hred' : A.changeBasis g₁ = ⟨0, q, q, a₄, 1, 0, 0, -q⟩ := by
        simpa [g₁, w, v, q, a₄] using hred
      have ha₄ : a₄ ≠ 0 := by
        have hno : NoNontrivDetV2 (A.changeBasis g₁) := (noNontrivDetV2_changeBasis g₁ A).mpr hdet
        have h01 := (noNontrivDetV2_iff _).mp hno 0 1 (Or.inr one_ne_zero)
        rw [hred', detV2_def] at h01
        dsimp only at h01
        intro ha₄0
        rw [ha₄0] at h01
        apply h01
        ring
      have hscale := changeBasis_scale_A10_form q a₄ hq10 ha₄
      set d1 : F := a₄ / q ^ 2
      set d2 : F := q⁻¹
      have hd : d1 * d2 - 0 * 0 ≠ 0 := by
        rw [mul_zero, sub_zero, mul_ne_zero_iff]
        exact ⟨div_ne_zero ha₄ (pow_ne_zero 2 hq10), inv_ne_zero hq10⟩
      set g₂ := gl2Mk d1 0 0 d2 hd
      set b₁ := a₄ ^ 2 / q ^ 3
      have hB_eq : A.changeBasis (g₁ * g₂) = A10_0 b₁ := by
        rw [← changeBasis_mul, hred', A10_0_def]
        exact hscale
      have hcond : A10_0Cond b₁ := by
        rw [a10_0Cond_iff]
        intro t
        have hdet_g : NoNontrivDetV2 (A10_0 b₁) := by
          rw [← hB_eq]
          exact (noNontrivDetV2_changeBasis (g₁ * g₂) A).mpr hdet
        have hq_g : NoNontrivQForm (A10_0 b₁) := by
          rw [← hB_eq]
          exact (noNontrivQForm_changeBasis hl1 hl2 hr1 hr2 (g₁ * g₂)).mpr hq
        have hf1 : b₁ * t ^ 3 - 3 * t - 1 ≠ 0 := by
          have h := (noNontrivDetV2_iff _).mp hdet_g t 1 (Or.inr one_ne_zero)
          rw [A10_0_def, detV2_def] at h
          dsimp only at h
          have heq : t * (b₁ * t ^ 2 + (0 + 0) * t * 1 + (-1) * 1 ^ 2) -
              1 * (0 * t ^ 2 + (1 + 1) * t * 1 + 1 * 1 ^ 2) = b₁ * t ^ 3 - 3 * t - 1 := by ring
          rwa [heq] at h
        have hf2 : b₁ * t ^ 2 + b₁ * t + 1 ≠ 0 := by
          have h := (noNontrivQForm_iff _).mp hq_g t 1 (Or.inr one_ne_zero)
          rw [A10_0_def, qForm_def] at h
          dsimp only at h
          have heq : (0 ^ 2 - b₁ * (-1)) * t ^ 2 + (1 * b₁ - 0 * (-1)) * t * 1 +
              ((-1) ^ 2 - 0 * 1) * 1 ^ 2 = b₁ * t ^ 2 + b₁ * t + 1 := by ring
          rwa [heq] at h
        have hf3 : b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2 ≠ 0 := by
          have h := (noNontrivDetV2_iff _).mp hdet_g (2 * t + 1) (b₁ * t ^ 2 - 1) (by
            by_cases h2t : 2 * t + 1 ≠ 0
            · exact Or.inl h2t
            · right
              have h2t0 : 2 * t + 1 = 0 := not_ne_iff.mp h2t
              intro hbt0
              apply hf1
              calc b₁ * t ^ 3 - 3 * t - 1
                  = (b₁ * t ^ 2 - 1) * t + (2 * t + 1) * (-1) := by ring
                _ = 0 := by rw [hbt0, h2t0]; ring)
          rw [A10_0_def, detV2_def] at h
          dsimp only at h
          have hfac : (2 * t + 1) * (b₁ * (2 * t + 1) ^ 2 +
              (0 + 0) * (2 * t + 1) * (b₁ * t ^ 2 - 1) + (-1) * (b₁ * t ^ 2 - 1) ^ 2) -
              (b₁ * t ^ 2 - 1) * (0 * (2 * t + 1) ^ 2 +
                (1 + 1) * (2 * t + 1) * (b₁ * t ^ 2 - 1) + 1 * (b₁ * t ^ 2 - 1) ^ 2) =
              -(b₁ * t ^ 3 - 3 * t - 1) *
                (b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2) := by ring
          rw [hfac] at h
          intro h3
          apply h
          rw [h3, mul_zero]
        exact mul_ne_zero (mul_ne_zero hf1 hf2) hf3
      refine ⟨A10_0 b₁, ?_, g₁ * g₂, hB_eq⟩
      rw [isChar0NormalForm_iff]
      exact ⟨.a10, (inChar0Family_a10 _).mpr ⟨b₁, hcond, rfl⟩⟩
    · rw [noNontrivQForm_iff] at hq
      push Not at hq
      rcases hq with ⟨x, y, hxy, hq0⟩
      have hdetxy : detV2 A x y ≠ 0 := (noNontrivDetV2_iff A).mp hdet x y hxy
      let v : A.Alg := ⟨x, y⟩
      have hred := changeBasis_of_basis_v_vsq hl1 hl2 hr1 hr2 v hdetxy
      dsimp only [v] at hred
      set w : A.Alg := v * v
      have hdet' : x * w.snd - w.fst * y ≠ 0 := by
        have hdv := detV2_eq_alg A v
        rw [mul_comm w.fst y]
        change v.fst * (v * v).snd - v.snd * (v * v).fst ≠ 0
        rw [← hdv]
        exact hdetxy
      set g₁ := gl2Mk x w.fst y w.snd hdet'
      set a₄ := (A.changeBasis g₁).α₄
      have hred' : A.changeBasis g₁ = ⟨0, 0, 0, a₄, 1, 0, 0, 0⟩ := by
        have hq0' : qForm A x y = 0 := hq0
        calc A.changeBasis g₁
            = ⟨0, qForm A x y, qForm A x y, a₄, 1, 0, 0, -qForm A x y⟩ := hred
          _ = ⟨0, 0, 0, a₄, 1, 0, 0, 0⟩ := by rw [hq0', neg_zero]
      have ha₄ : a₄ ≠ 0 := by
        have hno : NoNontrivDetV2 (A.changeBasis g₁) := (noNontrivDetV2_changeBasis g₁ A).mpr hdet
        have h01 := (noNontrivDetV2_iff _).mp hno 0 1 (Or.inr one_ne_zero)
        rw [hred', detV2_def] at h01
        dsimp only at h01
        intro ha₄0
        rw [ha₄0] at h01
        apply h01
        ring
      have hscale := changeBasis_scale_A11_form a₄ ha₄
      have hd : a₄ * (1 : F) - 0 * 0 ≠ 0 := by simpa using ha₄
      set g₂ := gl2Mk a₄ 0 0 1 hd
      set b₁ := a₄ ^ 2
      have hB_eq : A.changeBasis (g₁ * g₂) = A11_0 b₁ := by
        rw [← changeBasis_mul, hred', A11_0_def]
        exact hscale
      have hcond : A11_0Cond b₁ := by
        rw [a11_0Cond_iff]
        refine ⟨pow_ne_zero 2 ha₄, fun t ↦ ?_⟩
        have hdet_g : NoNontrivDetV2 (A11_0 b₁) := by
          rw [← hB_eq]
          exact (noNontrivDetV2_changeBasis (g₁ * g₂) A).mpr hdet
        have h := (noNontrivDetV2_iff _).mp hdet_g 1 t (Or.inl one_ne_zero)
        rw [A11_0_def, detV2_def] at h
        dsimp only at h
        have heq : 1 * (b₁ * 1 ^ 2 + (0 + 0) * 1 * t + 0 * t ^ 2) -
            t * (0 * 1 ^ 2 + (0 + 0) * 1 * t + 1 * t ^ 2) = b₁ - t ^ 3 := by ring
        rwa [heq] at h
      refine ⟨A11_0 b₁, ?_, g₁ * g₂, hB_eq⟩
      rw [isChar0NormalForm_iff]
      exact ⟨.a11, (inChar0Family_a11 _).mpr ⟨b₁, hcond, rfl⟩⟩
  · exact exists_normalForm_traceless_with_root hA hl1 hl2 hr1 hr2 hdet

/-- Every nontrivial structure-constant matrix `A : StructMatrix F` over a field `F` with
`char F ≠ 2, 3` is `GL (Fin 2) F`-equivalent to a normal form in `Theorem \ref{Char0}`. -/
theorem char0_exists_normalForm {A : StructMatrix F} (hA : A ≠ StructMatrix.zero F) :
    ∃ B : StructMatrix F, IsChar0NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  by_cases hdet : A.traceDet ≠ 0
  · exact exists_normalForm_traceDet_ne_zero hdet
  · have hdet0 : A.traceDet = 0 := not_ne_iff.mp hdet
    by_cases hr : A.rightTrace₁ = 0 ∧ A.rightTrace₂ = 0
    · by_cases hl : A.leftTrace₁ = 0 ∧ A.leftTrace₂ = 0
      · exact exists_normalForm_traceless hA hl.1 hl.2 hr.1 hr.2
      · exact exists_normalForm_rightTrace_zero_leftTrace_ne_zero hr.1 hr.2 hl
    · exact exists_normalForm_rightTrace_ne_zero hdet0 hr

end Existence

section IntraFamilyOrbitsRank0

variable {F : Type*} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]

omit [NeZero (2 : F)] in
private theorem a10_0Cond_ne_zero' {b₁ : F} (hb₁ : A10_0Cond b₁) : b₁ ≠ 0 := by
  rintro rfl
  have h3 : (3 : F) ≠ 0 := NeZero.ne 3
  rw [a10_0Cond_iff] at hb₁
  have ht := hb₁ (-3⁻¹)
  have hz : (0 : F) * (-3⁻¹ : F) ^ 3 - 3 * (-3⁻¹) - 1 = 0 := by field_simp [h3]; ring
  rw [hz, zero_mul, zero_mul] at ht
  exact ht rfl

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem traces_A10_0' (b₁ : F) :
    (A10_0 b₁).leftTrace₁ = 0 ∧ (A10_0 b₁).leftTrace₂ = 0 ∧
      (A10_0 b₁).rightTrace₁ = 0 ∧ (A10_0 b₁).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A10_0_def]
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

omit [NeZero (2 : F)] in
private theorem char0_orbit_A10_fwd (b₁ b₁' : F) (hb₁ : A10_0Cond b₁)
    (g : GL (Fin 2) F) (hg : (A10_0 b₁).changeBasis g = A10_0 b₁') :
    b₁' = b₁ ∨ ∃ t : F, b₁' = a10_0Transform b₁ t := by
  have hb₁_ne : b₁ ≠ 0 := a10_0Cond_ne_zero' hb₁
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A10_0' b₁
  set x := g 0 0
  set u := g 0 1
  set y := g 1 0
  set v := g 1 1
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hall
    have hdet := gl_det_ne_zero g
    change x * v - u * y ≠ 0 at hdet
    rw [hall.1, hall.2] at hdet
    exact hdet (by ring)
  have hq_lhs : qForm (A10_0 b₁') 1 0 = b₁' := by
    rw [A10_0_def, qForm_def]; dsimp only; ring
  have hq_val : qForm (A10_0 b₁) x y = b₁' := by
    have hqcb := qForm_changeBasis hl1 hl2 hr1 hr2 g 1 0
    rw [hg, hq_lhs] at hqcb
    simpa [x, y] using hqcb.symm
  have hq_poly : qForm (A10_0 b₁) x y = b₁ * x ^ 2 + b₁ * x * y + y ^ 2 := by
    rw [A10_0_def, qForm_def]; dsimp only; ring
  have hq' : b₁' = b₁ * x ^ 2 + b₁ * x * y + y ^ 2 := hq_val.symm.trans hq_poly
  have hb₁'_ne : b₁' ≠ 0 := by
    intro h0
    have hq0 : b₁ * x ^ 2 + b₁ * x * y + y ^ 2 = 0 := by rw [← hq', h0]
    by_cases hy_eq : y = 0
    · rw [hy_eq, mul_zero, add_zero, zero_pow (by norm_num), add_zero] at hq0
      rcases mul_eq_zero.mp hq0 with hb0 | hx0
      · exact hb₁_ne hb0
      · have hx0' : x = 0 := mul_self_eq_zero.mp (by linear_combination hx0)
        exact hxy.elim (fun h ↦ h hx0') (fun h ↦ h hy_eq)
    · rw [a10_0Cond_iff] at hb₁
      have hne := right_ne_zero_of_mul (left_ne_zero_of_mul (hb₁ (x / y)))
      apply hne
      calc b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1
          = (b₁ * x ^ 2 + b₁ * x * y + y ^ 2) / y ^ 2 := by rw [div_pow]; field_simp [hy_eq]
        _ = 0 := by rw [hq0, zero_div]
  obtain ⟨e1, _, _, e4, e5, _, _, e8⟩ := (changeBasis_eq_iff g (A10_0 b₁) (A10_0 b₁')).mp hg
  rw [A10_0_def, A10_0_def] at e1 e4 e5 e8
  dsimp only at e1 e4 e5 e8
  have hcol1_0 : u = b₁'⁻¹ * (2 * x * y + y ^ 2) := by
    field_simp [hb₁'_ne]
    linear_combination e1
  have hcol1_1 : v = b₁'⁻¹ * (b₁ * x ^ 2 - y ^ 2) := by
    field_simp [hb₁'_ne]
    linear_combination e5
  have h22_0 : 2 * u * v + v ^ 2 = x - u := by linear_combination -e4
  rw [hcol1_0, hcol1_1] at h22_0
  have h22_poly : b₁' ^ 2 * x - b₁' * (2 * x * y + y ^ 2) -
      (b₁ * x ^ 2 - y ^ 2) * (4 * x * y + b₁ * x ^ 2 + y ^ 2) = 0 := by
    have hstep := congrArg (fun z ↦ b₁' ^ 2 * z) h22_0
    field_simp [hb₁'_ne] at hstep
    linear_combination -hstep
  by_cases hy0 : y = 0
  · rw [hq', hy0] at h22_poly
    have hx_ne : x ≠ 0 := hxy.resolve_right (fun h ↦ h hy0)
    have hfact : b₁ ^ 2 * x ^ 4 * (x - 1) = 0 := by linear_combination h22_poly
    have hx1 : x = 1 := by
      rcases mul_eq_zero.mp hfact with hbx | hx1
      · exact absurd hbx (mul_ne_zero (pow_ne_zero 2 hb₁_ne) (pow_ne_zero 4 hx_ne))
      · exact sub_eq_zero.mp hx1
    left
    rw [hq', hy0, hx1]
    ring
  · right
    refine ⟨x / y, ?_⟩
    have h22_1 : b₁ * u ^ 2 - v ^ 2 = y - v := by linear_combination -e8
    rw [hcol1_0, hcol1_1] at h22_1
    have h22_poly1 : b₁' ^ 2 * y - b₁' * (b₁ * x ^ 2 - y ^ 2) -
        (b₁ * (2 * x * y + y ^ 2) ^ 2 - (b₁ * x ^ 2 - y ^ 2) ^ 2) = 0 := by
      have hstep := congrArg (fun z ↦ b₁' ^ 2 * z) h22_1
      field_simp [hb₁'_ne] at hstep
      linear_combination -hstep
    have hfact1 : y * ((b₁ * x ^ 2 + b₁ * x * y + y ^ 2) ^ 2 -
        (b₁ ^ 2 * x ^ 3 + 6 * b₁ * x ^ 2 * y + 3 * b₁ * x * y ^ 2 + (b₁ - 2) * y ^ 3)) = 0 := by
      have hpoly_alg :
          y * ((b₁ * x ^ 2 + b₁ * x * y + y ^ 2) ^ 2 -
            (b₁ ^ 2 * x ^ 3 + 6 * b₁ * x ^ 2 * y + 3 * b₁ * x * y ^ 2 + (b₁ - 2) * y ^ 3)) =
          ((b₁ * x ^ 2 + b₁ * x * y + y ^ 2) ^ 2 * y -
            (b₁ * x ^ 2 + b₁ * x * y + y ^ 2) * (b₁ * x ^ 2 - y ^ 2) -
            (b₁ * (2 * x * y + y ^ 2) ^ 2 - (b₁ * x ^ 2 - y ^ 2) ^ 2)) := by ring
      rw [hpoly_alg, ← hq', h22_poly1]
    have hqn : (b₁ * x ^ 2 + b₁ * x * y + y ^ 2) ^ 2 =
        b₁ ^ 2 * x ^ 3 + 6 * b₁ * x ^ 2 * y + 3 * b₁ * x * y ^ 2 + (b₁ - 2) * y ^ 3 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfact1).resolve_left hy0)
    have hden_ne : b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1 ≠ 0 := by
      rw [a10_0Cond_iff] at hb₁
      exact right_ne_zero_of_mul (left_ne_zero_of_mul (hb₁ (x / y)))
    have hnum_eq : b₁' ^ 2 = y ^ 3 * (b₁ ^ 2 * (x / y) ^ 3 + 6 * b₁ * (x / y) ^ 2 +
        3 * b₁ * (x / y) + b₁ - 2) := by
      have hsub : b₁ ^ 2 * x ^ 3 + 6 * b₁ * x ^ 2 * y + 3 * b₁ * x * y ^ 2 + (b₁ - 2) * y ^ 3 =
          y ^ 3 * (b₁ ^ 2 * (x / y) ^ 3 + 6 * b₁ * (x / y) ^ 2 +
            3 * b₁ * (x / y) + b₁ - 2) := by
        rw [div_pow, div_pow]
        field_simp [hy0]
        ring
      rw [hq', hqn, hsub]
    have hden_eq : b₁' = y ^ 2 * (b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1) := by
      rw [hq', div_pow]
      field_simp [hy0]
    rw [a10_0Transform_def]
    have hden3 : (b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1) ^ 3 ≠ 0 := pow_ne_zero 3 hden_ne
    rw [eq_div_iff hden3]
    have hpow6 : (y : F) ^ 6 ≠ 0 := pow_ne_zero 6 hy0
    apply mul_right_cancel₀ hpow6
    have hL1 : b₁' * (b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1) ^ 3 * y ^ 6 = b₁' ^ 4 := by
      calc b₁' * (b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1) ^ 3 * y ^ 6
          = b₁' * (y ^ 2 * (b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1)) ^ 3 := by ring
        _ = b₁' * b₁' ^ 3 := by rw [← hden_eq]
        _ = b₁' ^ 4 := by ring
    have hR1 : (b₁ ^ 2 * (x / y) ^ 3 + 6 * b₁ * (x / y) ^ 2 + 3 * b₁ * (x / y) + b₁ - 2) ^ 2 *
        y ^ 6 = b₁' ^ 4 := by
      calc (b₁ ^ 2 * (x / y) ^ 3 + 6 * b₁ * (x / y) ^ 2 + 3 * b₁ * (x / y) + b₁ - 2) ^ 2 *
            y ^ 6
          = (y ^ 3 * (b₁ ^ 2 * (x / y) ^ 3 + 6 * b₁ * (x / y) ^ 2 +
              3 * b₁ * (x / y) + b₁ - 2)) ^ 2 := by ring
        _ = (b₁' ^ 2) ^ 2 := by rw [← hnum_eq]
        _ = b₁' ^ 4 := by ring
    rw [hL1, hR1]

omit [NeZero (2 : F)] in
private theorem char0_orbit_A10_bwd (b₁ t : F) (hb₁ : A10_0Cond b₁) :
    ∃ g : GL (Fin 2) F, (A10_0 b₁).changeBasis g = A10_0 (a10_0Transform b₁ t) := by
  have _hb₁_ne : b₁ ≠ 0 := a10_0Cond_ne_zero' hb₁
  rw [a10_0Cond_iff] at hb₁
  have ht := hb₁ t
  have hf1 : b₁ * t ^ 3 - 3 * t - 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
  have hf2 : b₁ * t ^ 2 + b₁ * t + 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
  have hf3 : b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2 ≠ 0 :=
    right_ne_zero_of_mul ht
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A10_0' b₁
  let v : (A10_0 b₁).Alg := ⟨t, 1⟩
  have hdetv : detV2 (A10_0 b₁) v.fst v.snd ≠ 0 := by
    dsimp only [v]
    rw [A10_0_def, detV2_def]
    dsimp only
    have heq : t * (b₁ * t ^ 2 + (0 + 0) * t * 1 + (-1) * 1 ^ 2) -
        1 * (0 * t ^ 2 + (1 + 1) * t * 1 + 1 * 1 ^ 2) = b₁ * t ^ 3 - 3 * t - 1 := by ring
    rwa [heq]
  have hred := changeBasis_of_basis_v_vsq hl1 hl2 hr1 hr2 v hdetv
  dsimp only [v] at hred
  set q := qForm (A10_0 b₁) t 1
  have hq_eq : q = b₁ * t ^ 2 + b₁ * t + 1 := by
    dsimp [q]
    rw [A10_0_def, qForm_def]
    dsimp only
    ring
  have hq_ne : q ≠ 0 := hq_eq.symm ▸ hf2
  set w : (A10_0 b₁).Alg := v * v
  have hdet' : t * w.snd - w.fst * 1 ≠ 0 := by
    have hdv := detV2_eq_alg (A10_0 b₁) v
    rw [mul_comm w.fst 1]
    change v.fst * (v * v).snd - v.snd * (v * v).fst ≠ 0
    rw [← hdv]
    exact hdetv
  set g₁ := gl2Mk t w.fst 1 w.snd hdet'
  set a₄ := ((A10_0 b₁).changeBasis g₁).α₄
  have hred' : (A10_0 b₁).changeBasis g₁ = ⟨0, q, q, a₄, 1, 0, 0, -q⟩ := by
    simpa [g₁, w, v, q, a₄] using hred
  have ha₄_eq : a₄ = b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2 := by
    have hdet2 := detV2_changeBasis g₁ (A10_0 b₁) 0 1
    obtain ⟨hl1₁, hl2₁, hr1₁, hr2₁⟩ :=
      ((A10_0 b₁).traces_eq_zero_iff_of_changeBasis g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
    have hA00 : ((A10_0 b₁).changeBasis g₁).α₁ = 0 := congrArg StructMatrix.α₁ hred'
    have hA10 : ((A10_0 b₁).changeBasis g₁).β₁ = 1 := congrArg StructMatrix.β₁ hred'
    have hLHS : detV2 ((A10_0 b₁).changeBasis g₁) 0 1 = -a₄ := by
      rw [detV2_eq_of_tr_zero hl1₁ hl2₁ hr1₁ hr2₁ 0 1, hA00, hA10]
      ring
    have hα₁ : (A10_0 b₁).α₁ = 0 := congrArg StructMatrix.α₁ (A10_0_def b₁)
    have hα₂ : (A10_0 b₁).α₂ = 1 := congrArg StructMatrix.α₂ (A10_0_def b₁)
    have hα₃ : (A10_0 b₁).α₃ = 1 := congrArg StructMatrix.α₃ (A10_0_def b₁)
    have hα₄ : (A10_0 b₁).α₄ = 1 := congrArg StructMatrix.α₄ (A10_0_def b₁)
    have hβ₁ : (A10_0 b₁).β₁ = b₁ := congrArg StructMatrix.β₁ (A10_0_def b₁)
    have hβ₂ : (A10_0 b₁).β₂ = 0 := congrArg StructMatrix.β₂ (A10_0_def b₁)
    have hβ₃ : (A10_0 b₁).β₃ = 0 := congrArg StructMatrix.β₃ (A10_0_def b₁)
    have hβ₄ : (A10_0 b₁).β₄ = -1 := congrArg StructMatrix.β₄ (A10_0_def b₁)
    have hw0 : w.fst = 2 * t + 1 := by
      change (v * v).fst = 2 * t + 1
      rw [mul_fst, hα₁, hα₂, hα₃, hα₄]
      dsimp only [v]
      ring
    have hw1 : w.snd = b₁ * t ^ 2 - 1 := by
      change (v * v).snd = b₁ * t ^ 2 - 1
      rw [mul_snd, hβ₁, hβ₂, hβ₃, hβ₄]
      dsimp only [v]
      ring
    have hdetg1 : g₁ 0 0 * g₁ 1 1 - g₁ 0 1 * g₁ 1 0 = b₁ * t ^ 3 - 3 * t - 1 := by
      simp only [g₁, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1, hw0, hw1]
      ring
    have hg0 : g₁ 0 0 * 0 + g₁ 0 1 * 1 = 2 * t + 1 := by
      simp only [g₁, gl2Mk_0_0, gl2Mk_0_1, hw0]
      ring
    have hg1 : g₁ 1 0 * 0 + g₁ 1 1 * 1 = b₁ * t ^ 2 - 1 := by
      simp only [g₁, gl2Mk_1_0, gl2Mk_1_1, hw1]
      ring
    rw [hLHS, hdetg1, hg0, hg1, A10_0_def, detV2_def] at hdet2
    dsimp only at hdet2
    have hpoly : (-a₄) * (b₁ * t ^ 3 - 3 * t - 1) =
        -(b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2) *
          (b₁ * t ^ 3 - 3 * t - 1) := by
      linear_combination hdet2
    have ha4_neg : -a₄ = -(b₁ ^ 2 * t ^ 3 + 6 * b₁ * t ^ 2 + 3 * b₁ * t + b₁ - 2) :=
      mul_right_cancel₀ hf1 hpoly
    linear_combination -ha4_neg
  have ha₄_ne : a₄ ≠ 0 := by rw [ha₄_eq]; exact hf3
  have hscale := changeBasis_scale_A10_form q a₄ hq_ne ha₄_ne
  set d1 : F := a₄ / q ^ 2
  set d2 : F := q⁻¹
  have hd : d1 * d2 - 0 * 0 ≠ 0 := by
    rw [mul_zero, sub_zero, mul_ne_zero_iff]
    exact ⟨div_ne_zero ha₄_ne (pow_ne_zero 2 hq_ne), inv_ne_zero hq_ne⟩
  set g₂ := gl2Mk d1 0 0 d2 hd
  refine ⟨g₁ * g₂, ?_⟩
  rw [← changeBasis_mul, hred', hscale, A10_0_def, a10_0Transform_def, hq_eq, ha₄_eq]

omit [NeZero (2 : F)] in
/-- Exact `GL (Fin 2) F` orbit equivalence within family `A_{10}` (`Theorem \ref{Char0}`). -/
theorem char0_orbit_A10 (b₁ b₁' : F) (hb₁ : A10_0Cond b₁) :
    (∃ g : GL (Fin 2) F, (A10_0 b₁).changeBasis g = A10_0 b₁') ↔
      b₁' = b₁ ∨ ∃ t : F, b₁' = a10_0Transform b₁ t := by
  constructor
  · rintro ⟨g, hg⟩
    exact char0_orbit_A10_fwd b₁ b₁' hb₁ g hg
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨1, changeBasis_one _⟩
    · exact char0_orbit_A10_bwd b₁ t hb₁

omit [NeZero (2 : F)] [NeZero (3 : F)] in
/-- Exact `GL (Fin 2) F` orbit equivalence within family `A_{11}` (`Theorem \ref{Char0}`). -/
theorem char0_orbit_A11 (b₁ b₁' : F) (hb₁ : A11_0Cond b₁) :
    (∃ g : GL (Fin 2) F, (A11_0 b₁).changeBasis g = A11_0 b₁') ↔
      ∃ a : F, a ≠ 0 ∧ (b₁' = a ^ 3 * b₁ ∨ b₁' = a ^ 3 * b₁⁻¹) := by
  rw [a11_0Cond_iff] at hb₁
  rcases hb₁ with ⟨hb₁_ne, _⟩
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨e1, e2, _, e4, e5, e6, _, e8⟩ := (changeBasis_eq_iff g (A11_0 b₁) (A11_0 b₁')).mp hg
    rw [A11_0_def, A11_0_def] at e1 e2 e4 e5 e6 e8
    dsimp only at e1 e2 e4 e5 e6 e8
    set x := g 0 0
    set u := g 0 1
    set y := g 1 0
    set v := g 1 1
    have hdet : x * v - u * y ≠ 0 := gl_det_ne_zero g
    have he1 : u * b₁' = y ^ 2 := by linear_combination e1
    have he2 : y * v = 0 := by linear_combination -e2
    have he4 : x = v ^ 2 := by linear_combination e4
    have he5 : v * b₁' = b₁ * x ^ 2 := by linear_combination e5
    have he6 : b₁ * x * u = 0 := by linear_combination -e6
    have he8 : y = b₁ * u ^ 2 := by linear_combination e8
    rcases mul_eq_zero.mp he2 with hy0 | hv0
    · have hu0 : u = 0 := by
        have hbu2 : b₁ * u ^ 2 = 0 := by linear_combination -he8 + hy0
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hbu2).resolve_left hb₁_ne)
      have hv_ne : v ≠ 0 := by
        intro hv
        rw [hv, mul_zero, hu0, zero_mul, sub_zero] at hdet
        exact hdet rfl
      refine ⟨v, hv_ne, Or.inl ?_⟩
      have hmul : v * b₁' = v * (v ^ 3 * b₁) := by
        calc v * b₁' = b₁ * x ^ 2 := he5
          _ = b₁ * (v ^ 2) ^ 2 := by rw [he4]
          _ = v * (v ^ 3 * b₁) := by ring
      exact mul_left_cancel₀ hv_ne hmul
    · have hx0 : x = 0 := by rw [he4, hv0]; ring
      have hu_ne : u ≠ 0 := by
        intro hu
        rw [hx0, zero_mul, hu, zero_mul, sub_zero] at hdet
        exact hdet rfl
      refine ⟨b₁ * u, mul_ne_zero hb₁_ne hu_ne, Or.inr ?_⟩
      have hmul : u * b₁' = u * ((b₁ * u) ^ 3 * b₁⁻¹) := by
        calc u * b₁' = y ^ 2 := he1
          _ = (b₁ * u ^ 2) ^ 2 := by rw [he8]
          _ = u * ((b₁ * u) ^ 3 * b₁⁻¹) := by field_simp [hb₁_ne]
      exact mul_left_cancel₀ hu_ne hmul
  · rintro ⟨a, ha, rfl | rfl⟩
    · refine ⟨gl2Mk (a ^ 2) 0 0 a
        (by rw [mul_zero, sub_zero]; exact mul_ne_zero (pow_ne_zero 2 ha) ha), ?_⟩
      rw [A11_0_def, A11_0_def, changeBasis_eq_iff]
      simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · have hdet' : (0 : F) * 0 - (a * b₁⁻¹) * (a ^ 2 * b₁⁻¹) ≠ 0 := by
        rw [zero_mul, zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha (inv_ne_zero hb₁_ne))
          (mul_ne_zero (pow_ne_zero 2 ha) (inv_ne_zero hb₁_ne)))
      refine ⟨gl2Mk 0 (a * b₁⁻¹) (a ^ 2 * b₁⁻¹) 0 hdet', ?_⟩
      rw [A11_0_def, A11_0_def, changeBasis_eq_iff]
      simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | (field_simp [ha, hb₁_ne]; done) | (field_simp [ha, hb₁_ne]; ring)

omit [NeZero (3 : F)] in
/-- Exact `GL (Fin 2) F` orbit equivalence within family `A_{12}` (`Theorem \ref{Char0}`). -/
theorem char0_orbit_A12 (b₁ b₁' : F) :
    (∃ g : GL (Fin 2) F, (A12_0 b₁).changeBasis g = A12_0 b₁') ↔
      ∃ a : F, a ≠ 0 ∧ b₁' = a ^ 2 * b₁ := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨_, e2, _, e4, e5, e6, _, e8⟩ := (changeBasis_eq_iff g (A12_0 b₁) (A12_0 b₁')).mp hg
    rw [A12_0_def, A12_0_def] at e2 e4 e5 e6 e8
    dsimp only at e2 e4 e5 e6 e8
    set x := g 0 0
    set u := g 0 1
    set y := g 1 0
    set v := g 1 1
    have hdet : x * v - u * y ≠ 0 := gl_det_ne_zero g
    have huv0 : u * (2 * v + 1) = 0 := by linear_combination -e4
    rcases mul_eq_zero.mp huv0 with hu0 | hv21
    · rw [hu0] at e8
      have hvv : v * (v - 1) = 0 := by linear_combination e8
      have hv1 : v = 1 := by
        rcases mul_eq_zero.mp hvv with hv0 | hv1'
        · exfalso
          rw [hu0, hv0] at hdet
          exact hdet (by ring)
        · exact sub_eq_zero.mp hv1'
      rw [hu0, hv1] at e6
      have hy0 : y = 0 := by
        have h2y : 2 * y = 0 := by linear_combination e6
        exact (mul_eq_zero.mp h2y).resolve_left h2
      have hx_ne : x ≠ 0 := by
        rw [hu0, hv1, hy0] at hdet
        simpa using hdet
      rw [hv1, hy0] at e5
      refine ⟨x, hx_ne, ?_⟩
      linear_combination e5
    · have h2v : 2 * v = -1 := eq_neg_of_add_eq_zero_left hv21
      have hc1' : b₁ * u * u - v * v + v = 0 := by linear_combination -e8
      have hbu : 4 * b₁ * u * u = 3 := by
        calc 4 * b₁ * u * u
            = 4 * (b₁ * u * u - v * v + v) + (2 * v + 1) * (2 * v - 3) + 3 := by ring
          _ = 3 := by rw [hc1', hv21]; ring
      have hd1' : b₁ * x * u - y * v = y := by linear_combination -e6
      have hbxu : 2 * b₁ * x * u = y := by
        calc 2 * b₁ * x * u = 2 * (b₁ * x * u - y * v) + y * (2 * v) := by ring
          _ = 2 * y + y * (-1) := by rw [hd1', h2v]
          _ = y := by ring
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hy0 : y = 0 := by rw [← hbxu, hx0, mul_zero, zero_mul]
        rw [hx0, hy0] at hdet
        exact hdet (by ring)
      have hb1'_eq : -b₁' = -((2 * x) ^ 2 * b₁) := by
        calc -b₁' = b₁' * (2 * v) := by rw [h2v]; ring
          _ = 2 * (b₁' * v) := by ring
          _ = 2 * (b₁ * x * x - y * y) := by linear_combination 2 * e5
          _ = 2 * (b₁ * x * x - (2 * b₁ * x * u) * (2 * b₁ * x * u)) := by rw [hbxu]
          _ = 2 * b₁ * x ^ 2 * (1 - 4 * b₁ * u * u) := by ring
          _ = 2 * b₁ * x ^ 2 * (1 - 3) := by rw [hbu]
          _ = -((2 * x) ^ 2 * b₁) := by ring
      refine ⟨2 * x, mul_ne_zero h2 hx_ne, ?_⟩
      linear_combination -hb1'_eq
  · rintro ⟨a, ha, rfl⟩
    refine ⟨gl2Mk a 0 0 (1 : F) (by rw [mul_one, mul_zero, sub_zero]; exact ha), ?_⟩
    rw [A12_0_def, A12_0_def, changeBasis_eq_iff]
    simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end IntraFamilyOrbitsRank0

section Classification

variable {F : Type*} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]

/-- `Theorem \ref{Char0}` (`main.tex`, lines 262–350):
Every non-trivial two-dimensional algebra `V` over a field `F` with `char F ≠ 2, 3` is isomorphic
(`≃ₙₐ[F]`) to `B.Alg` for a unique family index `t : Char0Tag` of the 13 normal forms
`A1_0`..`A13_0` (together with its stated domain constraints). -/
theorem char0_classification (V : Type*) [NonUnitalNonAssocRing V] [Module F V]
    [IsScalarTower F V V] [SMulCommClass F V V]
    (hdim : Module.finrank F V = 2) (hnt : ∃ x y : V, x * y ≠ 0) :
    ∃! t : Char0Tag, ∃ B : StructMatrix F, InChar0Family t B ∧ Nonempty (V ≃ₙₐ[F] B.Alg) := by
  obtain ⟨A, ⟨eVA⟩⟩ := TwoDimAlgebra.exists_algEquiv_structMatrix (F := F) (A := V) hdim
  have hA : A ≠ StructMatrix.zero F := by
    rw [← structMatrix_isNonZeroMul_iff_ne_zero]
    exact (NonAssocAlgebra.isNonZeroMul_congr eVA).mp ((NonAssocAlgebra.isNonZeroMul_iff V).mpr hnt)
  obtain ⟨B, hB, g, hg⟩ := char0_exists_normalForm hA
  rw [isChar0NormalForm_iff] at hB
  rcases hB with ⟨t, ht⟩
  have heAB : Nonempty (A.Alg ≃ₙₐ[F] B.Alg) :=
    (A.nonempty_algEquiv_iff_exists_changeBasis B).mpr ⟨g, hg⟩
  rcases heAB with ⟨eAB⟩
  refine ⟨t, ⟨B, ht, ⟨eVA.trans eAB⟩⟩, ?_⟩
  rintro t' ⟨B', ht', ⟨eVB'⟩⟩
  have heBB' : Nonempty (B.Alg ≃ₙₐ[F] B'.Alg) :=
    ⟨(eVA.trans eAB).symm.trans eVB'⟩
  obtain ⟨g', hg'⟩ := (B.nonempty_algEquiv_iff_exists_changeBasis B').mp heBB'
  exact (char0_tag_unique ht ht' hg').symm

end Classification

end Papers.arxiv_2307_09927
