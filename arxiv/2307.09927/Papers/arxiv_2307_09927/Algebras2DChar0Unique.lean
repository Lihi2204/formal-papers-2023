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
public import Papers.arxiv_2307_09927.Defs
public import Papers.arxiv_2307_09927.TraceInvariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniqueness and Intra-Family Orbits in Characteristic Not 2, 3

This module establishes pairwise disjointness (`char0_tag_unique`) across the 13 normal-form
families of `Theorem \ref{Char0}` (`main.tex`, lines 262–350) and
exact `GL (Fin 2) F` orbit equivalences (`char0_orbit_A1`..`char0_orbit_A13`) over any field `F`
with `[NeZero (2 : F)] [NeZero (3 : F)]`, unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section InvariantHelpers

variable {F : Type*} [Field F]

private theorem rightTrace₁_A1_0 (a₁ a₂ a₄ b₁ : F) : (A1_0 a₁ a₂ a₄ b₁).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A1_0_def]; dsimp only; ring

private theorem rightTrace₂_A1_0 (a₁ a₂ a₄ b₁ : F) : (A1_0 a₁ a₂ a₄ b₁).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A1_0_def]; dsimp only; ring

private theorem leftTrace₁_A1_0 (a₁ a₂ a₄ b₁ : F) : (A1_0 a₁ a₂ a₄ b₁).leftTrace₁ = 0 := by
  rw [leftTrace₁_def, A1_0_def]; dsimp only; ring

private theorem leftTrace₂_A1_0 (a₁ a₂ a₄ b₁ : F) : (A1_0 a₁ a₂ a₄ b₁).leftTrace₂ = 1 := by
  rw [leftTrace₂_def, A1_0_def]; dsimp only; ring

private theorem traceDet_A1_0 (a₁ a₂ a₄ b₁ : F) : (A1_0 a₁ a₂ a₄ b₁).traceDet = -1 := by
  rw [traceDet_def, leftTrace₁_A1_0, leftTrace₂_A1_0, rightTrace₁_A1_0, rightTrace₂_A1_0]
  ring

private theorem rightTrace₁_A2_0 (a₁ a₄ b₂ : F) : (A2_0 a₁ a₄ b₂).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A2_0_def]; dsimp only; ring

private theorem rightTrace₂_A2_0 (a₁ a₄ b₂ : F) : (A2_0 a₁ a₄ b₂).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A2_0_def]; dsimp only; ring

private theorem rightTrace₁_A3_0 (a₁ a₄ b₂ : F) : (A3_0 a₁ a₄ b₂).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A3_0_def]; dsimp only; ring

private theorem rightTrace₂_A3_0 (a₁ a₄ b₂ : F) : (A3_0 a₁ a₄ b₂).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A3_0_def]; dsimp only; ring

private theorem rightTrace₁_A4_0 (b₁ b₂ : F) : (A4_0 b₁ b₂).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A4_0_def]; dsimp only; ring

private theorem rightTrace₂_A4_0 (b₁ b₂ : F) : (A4_0 b₁ b₂).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A4_0_def]; dsimp only; ring

private theorem rightTrace₁_A5_0 (a₁ : F) : (A5_0 a₁).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A5_0_def]; dsimp only; ring

private theorem rightTrace₂_A5_0 (a₁ : F) : (A5_0 a₁).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A5_0_def]; dsimp only; ring

private theorem traceDet_A2_0 (a₁ a₄ b₂ : F) : (A2_0 a₁ a₄ b₂).traceDet = 0 := by
  rw [traceDet_def, leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A2_0_def]
  dsimp only; ring

private theorem traceDet_A3_0 (a₁ a₄ b₂ : F) : (A3_0 a₁ a₄ b₂).traceDet = 0 := by
  rw [traceDet_def, leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A3_0_def]
  dsimp only; ring

private theorem traceDet_A4_0 (b₁ b₂ : F) : (A4_0 b₁ b₂).traceDet = 0 := by
  rw [traceDet_def, leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A4_0_def]
  dsimp only; ring

private theorem traceDet_A5_0 (a₁ : F) : (A5_0 a₁).traceDet = 0 := by
  rw [traceDet_def, leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A5_0_def]
  dsimp only; ring

private theorem rightTrace_A6_0 (a₁ a₄ : F) :
    (A6_0 a₁ a₄).rightTrace₁ = 0 ∧ (A6_0 a₁ a₄).rightTrace₂ = 0 := by
  rw [rightTrace₁_def, rightTrace₂_def, A6_0_def]; dsimp only; exact ⟨by ring, by ring⟩

private theorem leftTrace₁_A6_0 (a₁ a₄ : F) : (A6_0 a₁ a₄).leftTrace₁ = 1 := by
  rw [leftTrace₁_def, A6_0_def]; dsimp only; ring

private theorem leftTrace₂_A6_0 (a₁ a₄ : F) : (A6_0 a₁ a₄).leftTrace₂ = 0 := by
  rw [leftTrace₂_def, A6_0_def]; dsimp only; ring

private theorem rightTrace_A7_0 (a₁ a₄ : F) :
    (A7_0 a₁ a₄).rightTrace₁ = 0 ∧ (A7_0 a₁ a₄).rightTrace₂ = 0 := by
  rw [rightTrace₁_def, rightTrace₂_def, A7_0_def]; dsimp only; exact ⟨by ring, by ring⟩

private theorem leftTrace₁_A7_0 (a₁ a₄ : F) : (A7_0 a₁ a₄).leftTrace₁ = 1 := by
  rw [leftTrace₁_def, A7_0_def]; dsimp only; ring

private theorem leftTrace₂_A7_0 (a₁ a₄ : F) : (A7_0 a₁ a₄).leftTrace₂ = 0 := by
  rw [leftTrace₂_def, A7_0_def]; dsimp only; ring

private theorem rightTrace_A8_0 (b₁ : F) :
    (A8_0 b₁).rightTrace₁ = 0 ∧ (A8_0 b₁).rightTrace₂ = 0 := by
  rw [rightTrace₁_def, rightTrace₂_def, A8_0_def]; dsimp only; exact ⟨by ring, by ring⟩

private theorem leftTrace₁_A8_0 (b₁ : F) : (A8_0 b₁).leftTrace₁ = 1 := by
  rw [leftTrace₁_def, A8_0_def]; dsimp only; ring

private theorem leftTrace₂_A8_0 (b₁ : F) : (A8_0 b₁).leftTrace₂ = 0 := by
  rw [leftTrace₂_def, A8_0_def]; dsimp only; ring

private theorem rightTrace_A9_0 :
    (A9_0 : StructMatrix F).rightTrace₁ = 0 ∧ (A9_0 : StructMatrix F).rightTrace₂ = 0 := by
  rw [rightTrace₁_def, rightTrace₂_def, A9_0_def]; dsimp only; exact ⟨by ring, by ring⟩

private theorem leftTrace₁_A9_0 [NeZero (3 : F)] : (A9_0 : StructMatrix F).leftTrace₁ = 1 := by
  have h3 : (3 : F) ≠ 0 := NeZero.ne 3
  rw [leftTrace₁_def, A9_0_def]; dsimp only; field_simp [h3]; ring

private theorem leftTrace₂_A9_0 : (A9_0 : StructMatrix F).leftTrace₂ = 0 := by
  rw [leftTrace₂_def, A9_0_def]; dsimp only; ring

private theorem traces_A10_0 (b₁ : F) :
    (A10_0 b₁).leftTrace₁ = 0 ∧ (A10_0 b₁).leftTrace₂ = 0 ∧
      (A10_0 b₁).rightTrace₁ = 0 ∧ (A10_0 b₁).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A10_0_def]
  dsimp only; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem traces_A11_0 (b₁ : F) :
    (A11_0 b₁).leftTrace₁ = 0 ∧ (A11_0 b₁).leftTrace₂ = 0 ∧
      (A11_0 b₁).rightTrace₁ = 0 ∧ (A11_0 b₁).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A11_0_def]
  dsimp only; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem traces_A12_0 (b₁ : F) :
    (A12_0 b₁).leftTrace₁ = 0 ∧ (A12_0 b₁).leftTrace₂ = 0 ∧
      (A12_0 b₁).rightTrace₁ = 0 ∧ (A12_0 b₁).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A12_0_def]
  dsimp only; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem traces_A13_0 :
    (A13_0 : StructMatrix F).leftTrace₁ = 0 ∧ (A13_0 : StructMatrix F).leftTrace₂ = 0 ∧
      (A13_0 : StructMatrix F).rightTrace₁ = 0 ∧ (A13_0 : StructMatrix F).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A13_0_def]
  dsimp only; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem traceDet_eq_zero_of_rightTrace_eq_zero {M : StructMatrix F}
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) : M.traceDet = 0 := by
  rw [traceDet_def, hr1, hr2]
  ring

private theorem rightTrace_eq_zero_iff_of_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    ((M.changeBasis g).rightTrace₁ = 0 ∧ (M.changeBasis g).rightTrace₂ = 0) ↔
      (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [rightTrace₁_changeBasis] at h1
    rw [rightTrace₂_changeBasis] at h2
    have hdet := gl_det_ne_zero g
    constructor
    · have hlin : M.rightTrace₁ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by
        linear_combination g 1 1 * h1 - g 1 0 * h2
      exact (mul_eq_zero.mp hlin).resolve_right hdet
    · have hlin : M.rightTrace₂ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by
        linear_combination -g 0 1 * h1 + g 0 0 * h2
      exact (mul_eq_zero.mp hlin).resolve_right hdet
  · rintro ⟨h1, h2⟩
    rw [rightTrace₁_changeBasis, rightTrace₂_changeBasis, h1, h2]
    exact ⟨by ring, by ring⟩

private theorem leftTrace_eq_zero_iff_of_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    ((M.changeBasis g).leftTrace₁ = 0 ∧ (M.changeBasis g).leftTrace₂ = 0) ↔
      (M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [leftTrace₁_changeBasis] at h1
    rw [leftTrace₂_changeBasis] at h2
    have hdet := gl_det_ne_zero g
    constructor
    · have hlin : M.leftTrace₁ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by
        linear_combination g 1 1 * h1 - g 1 0 * h2
      exact (mul_eq_zero.mp hlin).resolve_right hdet
    · have hlin : M.leftTrace₂ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by
        linear_combination -g 0 1 * h1 + g 0 0 * h2
      exact (mul_eq_zero.mp hlin).resolve_right hdet
  · rintro ⟨h1, h2⟩
    rw [leftTrace₁_changeBasis, leftTrace₂_changeBasis, h1, h2]
    exact ⟨by ring, by ring⟩

private theorem gl_eq_gLower_of_rightTrace_1_0 {M N : StructMatrix F} {g : GL (Fin 2) F}
    (hr1M : M.rightTrace₁ = 1) (hr2M : M.rightTrace₂ = 0)
    (hr1N : N.rightTrace₁ = 1) (hr2N : N.rightTrace₂ = 0)
    (hg : M.changeBasis g = N) :
    ∃ hd : g 1 1 ≠ 0, g = gLower (g 1 0) (g 1 1) hd := by
  have h0 := M.rightTrace₁_changeBasis g
  have h1 := M.rightTrace₂_changeBasis g
  rw [hg, hr1N, hr1M, hr2M] at h0
  rw [hg, hr2N, hr1M, hr2M] at h1
  simp only [mul_one, mul_zero, add_zero] at h0 h1
  exact gl_eq_gLower g h0.symm h1.symm

private theorem gl_eq_gLower_of_leftTrace_1_0 {M N : StructMatrix F} {g : GL (Fin 2) F}
    (hl1M : M.leftTrace₁ = 1) (hl2M : M.leftTrace₂ = 0)
    (hl1N : N.leftTrace₁ = 1) (hl2N : N.leftTrace₂ = 0)
    (hg : M.changeBasis g = N) :
    ∃ hd : g 1 1 ≠ 0, g = gLower (g 1 0) (g 1 1) hd := by
  have h0 := M.leftTrace₁_changeBasis g
  have h1 := M.leftTrace₂_changeBasis g
  rw [hg, hl1N, hl1M, hl2M] at h0
  rw [hg, hl2N, hl1M, hl2M] at h1
  simp only [mul_one, mul_zero, add_zero] at h0 h1
  exact gl_eq_gLower g h0.symm h1.symm

private theorem detV2_A10_0 (b₁ x y : F) :
    detV2 (A10_0 b₁) x y = b₁ * x ^ 3 - 3 * x * y ^ 2 - y ^ 3 := by
  rw [A10_0_def, detV2_def]
  dsimp only
  ring

private theorem qForm_A10_0 (b₁ x y : F) :
    qForm (A10_0 b₁) x y = b₁ * x ^ 2 + b₁ * x * y + y ^ 2 := by
  rw [A10_0_def, qForm_def]
  dsimp only
  ring

private theorem a10_0Cond_ne_zero [NeZero (3 : F)] {b₁ : F} (hb₁ : A10_0Cond b₁) :
    b₁ ≠ 0 := by
  rintro rfl
  have h3 : (3 : F) ≠ 0 := NeZero.ne 3
  rw [a10_0Cond_iff] at hb₁
  have ht := hb₁ (-3⁻¹)
  have hz : (0 : F) * (-3⁻¹ : F) ^ 3 - 3 * (-3⁻¹) - 1 = 0 := by
    field_simp [h3]
    ring
  rw [hz, zero_mul, zero_mul] at ht
  exact ht rfl

private theorem noNontrivDetV2_A10_0 [NeZero (3 : F)] {b₁ : F} (hb₁ : A10_0Cond b₁) :
    NoNontrivDetV2 (A10_0 b₁) := by
  have hb₁_ne : b₁ ≠ 0 := a10_0Cond_ne_zero hb₁
  rw [a10_0Cond_iff] at hb₁
  rw [noNontrivDetV2_iff]
  intro x y hxy
  rw [detV2_A10_0]
  by_cases hy : y ≠ 0
  · have hfac : b₁ * x ^ 3 - 3 * x * y ^ 2 - y ^ 3 =
        y ^ 3 * (b₁ * (x / y) ^ 3 - 3 * (x / y) - 1) := by
      field_simp [hy]
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 3 hy)
      (left_ne_zero_of_mul (left_ne_zero_of_mul (hb₁ (x / y))))
  · have hy0 : y = 0 := not_ne_iff.mp hy
    subst hy0
    have hx : x ≠ 0 := hxy.resolve_right (fun h ↦ h rfl)
    have hfac : b₁ * x ^ 3 - 3 * x * (0 : F) ^ 2 - (0 : F) ^ 3 = b₁ * x ^ 3 := by ring
    rw [hfac]
    exact mul_ne_zero hb₁_ne (pow_ne_zero 3 hx)

private theorem noNontrivQForm_A10_0 [NeZero (3 : F)] {b₁ : F} (hb₁ : A10_0Cond b₁) :
    NoNontrivQForm (A10_0 b₁) := by
  have hb₁_ne : b₁ ≠ 0 := a10_0Cond_ne_zero hb₁
  rw [a10_0Cond_iff] at hb₁
  rw [noNontrivQForm_iff]
  intro x y hxy
  rw [qForm_A10_0]
  by_cases hy : y ≠ 0
  · have hfac : b₁ * x ^ 2 + b₁ * x * y + y ^ 2 =
        y ^ 2 * (b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1) := by
      field_simp [hy]
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 hy)
      (right_ne_zero_of_mul (left_ne_zero_of_mul (hb₁ (x / y))))
  · have hy0 : y = 0 := not_ne_iff.mp hy
    subst hy0
    have hx : x ≠ 0 := hxy.resolve_right (fun h ↦ h rfl)
    have hfac : b₁ * x ^ 2 + b₁ * x * (0 : F) + (0 : F) ^ 2 = b₁ * x ^ 2 := by ring
    rw [hfac]
    exact mul_ne_zero hb₁_ne (pow_ne_zero 2 hx)

private theorem not_noNontrivQForm_A11_0 (b₁ : F) : ¬ NoNontrivQForm (A11_0 b₁) := by
  rw [noNontrivQForm_iff]
  intro h
  have h10 := h 1 0 (Or.inl one_ne_zero)
  rw [A11_0_def, qForm_def] at h10
  dsimp only at h10
  apply h10
  ring

private theorem not_noNontrivDetV2_A12_0 (b₁ : F) : ¬ NoNontrivDetV2 (A12_0 b₁) := by
  rw [noNontrivDetV2_iff]
  intro h
  have h01 := h 0 1 (Or.inr one_ne_zero)
  rw [A12_0_def, detV2_def] at h01
  dsimp only at h01
  apply h01
  ring

private theorem not_noNontrivDetV2_A13_0 : ¬ NoNontrivDetV2 (A13_0 : StructMatrix F) := by
  rw [noNontrivDetV2_iff]
  intro h
  have h01 := h 0 1 (Or.inr one_ne_zero)
  rw [A13_0_def, detV2_def] at h01
  dsimp only at h01
  apply h01
  ring

private theorem not_hasAnnihilator_A12_0 (b₁ : F) : ¬ HasAnnihilator (A12_0 b₁) := by
  rw [hasAnnihilator_iff]
  rintro ⟨v, hv, hall⟩
  have hve2 := hall (A12_0 b₁).e₂
  have hα₂ : (A12_0 b₁).α₂ = 1 := congrArg StructMatrix.α₂ (A12_0_def b₁)
  have hα₄ : (A12_0 b₁).α₄ = 0 := congrArg StructMatrix.α₄ (A12_0_def b₁)
  have hβ₂ : (A12_0 b₁).β₂ = 0 := congrArg StructMatrix.β₂ (A12_0_def b₁)
  have hβ₄ : (A12_0 b₁).β₄ = -1 := congrArg StructMatrix.β₄ (A12_0_def b₁)
  have hv0 : v.fst = 0 := by
    have c0 := congrArg Alg.fst hve2
    rw [mul_fst, e₂_fst, e₂_snd, zero_fst, hα₂, hα₄] at c0
    linear_combination c0
  have hv1 : v.snd = 0 := by
    have c1 := congrArg Alg.snd hve2
    rw [mul_snd, e₂_fst, e₂_snd, zero_snd, hβ₂, hβ₄] at c1
    linear_combination -c1
  apply hv
  ext
  · exact hv0
  · exact hv1

private theorem hasAnnihilator_A13_0 : HasAnnihilator (A13_0 : StructMatrix F) := by
  rw [hasAnnihilator_iff]
  refine ⟨(A13_0 : StructMatrix F).e₂, ?_, fun w ↦ ?_⟩
  · intro h0
    have h1 := congrArg Alg.snd h0
    rw [e₂_snd, zero_snd] at h1
    exact one_ne_zero h1
  · have hα₃ : (A13_0 : StructMatrix F).α₃ = 0 := congrArg StructMatrix.α₃ A13_0_def
    have hα₄ : (A13_0 : StructMatrix F).α₄ = 0 := congrArg StructMatrix.α₄ A13_0_def
    have hβ₃ : (A13_0 : StructMatrix F).β₃ = 0 := congrArg StructMatrix.β₃ A13_0_def
    have hβ₄ : (A13_0 : StructMatrix F).β₄ = 0 := congrArg StructMatrix.β₄ A13_0_def
    ext
    · rw [mul_fst, e₂_fst, e₂_snd, zero_fst, hα₃, hα₄]; ring
    · rw [mul_snd, e₂_fst, e₂_snd, zero_snd, hβ₃, hβ₄]; ring

private theorem noNontrivDetV2_A11_0 {b₁ : F} (hb₁ : A11_0Cond b₁) :
    NoNontrivDetV2 (A11_0 b₁) := by
  rw [a11_0Cond_iff] at hb₁
  rw [noNontrivDetV2_iff]
  intro x y hxy hzero
  rw [A11_0_def, detV2_def] at hzero
  dsimp only at hzero
  by_cases hy : y ≠ 0
  · have hfac : x * (b₁ * x ^ 2 + (0 + 0) * x * y + 0 * y ^ 2) -
        y * (0 * x ^ 2 + (0 + 0) * x * y + 1 * y ^ 2) = y ^ 3 * (b₁ * (x / y) ^ 3 - 1) := by
      field_simp [hy]
      ring
    rw [hfac] at hzero
    have h1 : b₁ * (x / y) ^ 3 - 1 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 3 hy)
    by_cases hx : x = 0
    · subst hx
      rw [zero_div] at h1
      have hneg1 : (-1 : F) = 0 := by linear_combination h1
      exact one_ne_zero (neg_eq_zero.mp hneg1)
    · have hroot : b₁ - (y / x) ^ 3 = 0 := by
        have hstep : (b₁ * (x / y) ^ 3 - 1) * (y / x) ^ 3 = b₁ - (y / x) ^ 3 := by
          field_simp [hy, hx]
        rw [← hstep, h1, zero_mul]
      exact hb₁.2 (y / x) hroot
  · have hy0 : y = 0 := not_ne_iff.mp hy
    subst hy0
    have hx : x ≠ 0 := hxy.resolve_right (fun h ↦ h rfl)
    have hfac : x * (b₁ * x ^ 2 + (0 + 0) * x * 0 + 0 * 0 ^ 2) -
        0 * (0 * x ^ 2 + (0 + 0) * x * 0 + 1 * 0 ^ 2) = b₁ * x ^ 3 := by ring
    rw [hfac] at hzero
    rcases mul_eq_zero.mp hzero with hb0 | hx0
    · exact hb₁.1 hb0
    · exact pow_ne_zero 3 hx hx0

end InvariantHelpers

section StratumDisjointness

variable {F : Type*} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]

private def char0Stratum (t : Char0Tag) : Fin 4 :=
  match t with
  | .a1 => 0
  | .a2 | .a3 | .a4 | .a5 => 1
  | .a6 | .a7 | .a8 | .a9 => 2
  | .a10 | .a11 | .a12 | .a13 => 3

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

omit [NeZero (2 : F)] in
private theorem char0Stratum_eq_of_changeBasis {t₁ t₂ : Char0Tag} {B₁ B₂ : StructMatrix F}
    (ht₁ : InChar0Family t₁ B₁) (ht₂ : InChar0Family t₂ B₂)
    {g : GL (Fin 2) F} (hg : B₁.changeBasis g = B₂) :
    char0Stratum t₁ = char0Stratum t₂ := by
  have hdet_iff : B₂.traceDet ≠ 0 ↔ B₁.traceDet ≠ 0 :=
    hg ▸ B₁.traceDet_ne_zero_iff_of_changeBasis g
  have hR_iff : (B₂.rightTrace₁ = 0 ∧ B₂.rightTrace₂ = 0) ↔
      (B₁.rightTrace₁ = 0 ∧ B₁.rightTrace₂ = 0) :=
    hg ▸ rightTrace_eq_zero_iff_of_changeBasis g B₁
  have hL_iff : (B₂.leftTrace₁ = 0 ∧ B₂.leftTrace₂ = 0) ↔
      (B₁.leftTrace₁ = 0 ∧ B₁.leftTrace₂ = 0) :=
    hg ▸ leftTrace_eq_zero_iff_of_changeBasis g B₁
  have props (t : Char0Tag) (B : StructMatrix F) (ht : InChar0Family t B) :
      (char0Stratum t = 0 → B.traceDet ≠ 0) ∧
      (char0Stratum t = 1 → B.traceDet = 0 ∧ ¬ (B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0)) ∧
      (char0Stratum t = 2 →
        (B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0) ∧ ¬ (B.leftTrace₁ = 0 ∧ B.leftTrace₂ = 0)) ∧
      (char0Stratum t = 3 →
        (B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0) ∧ (B.leftTrace₁ = 0 ∧ B.leftTrace₂ = 0)) := by
    cases t
    · rw [inChar0Family_a1] at ht
      rcases ht with ⟨a₁, a₂, a₄, b₁, rfl⟩
      refine ⟨fun _ ↦ by rw [traceDet_A1_0]; exact neg_ne_zero.mpr one_ne_zero,
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a2] at ht
      rcases ht with ⟨a₁, a₄, b₂, _, rfl⟩
      refine ⟨fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨traceDet_A2_0 a₁ a₄ b₂, fun h ↦ one_ne_zero (rightTrace₁_A2_0 a₁ a₄ b₂ ▸ h.1)⟩,
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a3] at ht
      rcases ht with ⟨a₁, a₄, b₂, rfl⟩
      refine ⟨fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨traceDet_A3_0 a₁ a₄ b₂, fun h ↦ one_ne_zero (rightTrace₁_A3_0 a₁ a₄ b₂ ▸ h.1)⟩,
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a4] at ht
      rcases ht with ⟨b₁, b₂, rfl⟩
      refine ⟨fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨traceDet_A4_0 b₁ b₂, fun h ↦ one_ne_zero (rightTrace₁_A4_0 b₁ b₂ ▸ h.1)⟩,
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a5] at ht
      rcases ht with ⟨a₁, rfl⟩
      refine ⟨fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨traceDet_A5_0 a₁, fun h ↦ one_ne_zero (rightTrace₁_A5_0 a₁ ▸ h.1)⟩,
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a6] at ht
      rcases ht with ⟨a₁, a₄, _, rfl⟩
      refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨rightTrace_A6_0 a₁ a₄, fun h ↦ one_ne_zero (leftTrace₁_A6_0 a₁ a₄ ▸ h.1)⟩,
        fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a7] at ht
      rcases ht with ⟨a₁, a₄, rfl⟩
      refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨rightTrace_A7_0 a₁ a₄, fun h ↦ one_ne_zero (leftTrace₁_A7_0 a₁ a₄ ▸ h.1)⟩,
        fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a8] at ht
      rcases ht with ⟨b₁, rfl⟩
      refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨rightTrace_A8_0 b₁, fun h ↦ one_ne_zero (leftTrace₁_A8_0 b₁ ▸ h.1)⟩,
        fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a9] at ht
      rw [ht]
      refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨rightTrace_A9_0, fun h ↦ one_ne_zero (leftTrace₁_A9_0 (F := F) ▸ h.1)⟩,
        fun h ↦ absurd h (by decide)⟩
    · rw [inChar0Family_a10] at ht
      rcases ht with ⟨b₁, _, rfl⟩
      obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A10_0 b₁
      refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun _ ↦ ⟨⟨hr1, hr2⟩, ⟨hl1, hl2⟩⟩⟩
    · rw [inChar0Family_a11] at ht
      rcases ht with ⟨b₁, _, rfl⟩
      obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A11_0 b₁
      refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun _ ↦ ⟨⟨hr1, hr2⟩, ⟨hl1, hl2⟩⟩⟩
    · rw [inChar0Family_a12] at ht
      rcases ht with ⟨b₁, rfl⟩
      obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A12_0 b₁
      refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun _ ↦ ⟨⟨hr1, hr2⟩, ⟨hl1, hl2⟩⟩⟩
    · rw [inChar0Family_a13] at ht
      rw [ht]
      obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A13_0 (F := F)
      refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun _ ↦ ⟨⟨hr1, hr2⟩, ⟨hl1, hl2⟩⟩⟩
  rcases props t₁ B₁ ht₁ with ⟨p10, p11, p12, p13⟩
  rcases props t₂ B₂ ht₂ with ⟨p20, p21, p22, p23⟩
  rcases fin4_cases (char0Stratum t₁) with h1 | h1 | h1 | h1 <;>
    rcases fin4_cases (char0Stratum t₂) with h2 | h2 | h2 | h2
  · exact h1.trans h2.symm
  · exact absurd (p21 h2).1 (hdet_iff.mpr (p10 h1))
  · exact absurd (traceDet_eq_zero_of_rightTrace_eq_zero (p22 h2).1.1 (p22 h2).1.2)
      (hdet_iff.mpr (p10 h1))
  · exact absurd (traceDet_eq_zero_of_rightTrace_eq_zero (p23 h2).1.1 (p23 h2).1.2)
      (hdet_iff.mpr (p10 h1))
  · exact absurd (p11 h1).1 (hdet_iff.mp (p20 h2))
  · exact h1.trans h2.symm
  · exact absurd (hR_iff.mp (p22 h2).1) (p11 h1).2
  · exact absurd (hR_iff.mp (p23 h2).1) (p11 h1).2
  · exact absurd (traceDet_eq_zero_of_rightTrace_eq_zero (p12 h1).1.1 (p12 h1).1.2)
      (hdet_iff.mp (p20 h2))
  · exact absurd (hR_iff.mpr (p12 h1).1) (p21 h2).2
  · exact h1.trans h2.symm
  · exact absurd (hL_iff.mp (p23 h2).2) (p12 h1).2
  · exact absurd (traceDet_eq_zero_of_rightTrace_eq_zero (p13 h1).1.1 (p13 h1).1.2)
      (hdet_iff.mp (p20 h2))
  · exact absurd (hR_iff.mpr (p13 h1).1) (p21 h2).2
  · exact absurd (hL_iff.mpr (p13 h1).2) (p22 h2).2
  · exact h1.trans h2.symm

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_gLower_A2_0 (a₁ a₄ b₂ c d : F) (hd : d ≠ 0) :
    (A2_0 a₁ a₄ b₂).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (c * a₄), d * (c * a₄), d ^ 2 * a₄,
        (1 + c * (b₂ + 1 - a₁) - c * (a₁ + c ^ 2 * a₄)) / d,
        b₂ - c * (c * a₄), 1 - a₁ - c * (c * a₄), -d * (c * a₄)⟩ := by
  rw [A2_0_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_gLower_A3_0 (a₁ a₄ b₂ c d : F) (hd : d ≠ 0) :
    (A3_0 a₁ a₄ b₂).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (c * a₄), d * (c * a₄), d ^ 2 * a₄,
        (c * (b₂ + 1 - a₁) - c * (a₁ + c ^ 2 * a₄)) / d,
        b₂ - c * (c * a₄), 1 - a₁ - c * (c * a₄), -d * (c * a₄)⟩ := by
  rw [A3_0_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_gLower_A4_0 (b₁ b₂ c d : F) (hd : d ≠ 0) :
    (A4_0 b₁ b₂).changeBasis (gLower c d hd) =
      ⟨2 * c, d, d, 0, (b₁ + c * (b₂ + 1) - c ^ 2 - c * (2 * c)) / d,
        b₂ - c - c, 1 - c - c, -d⟩ := by
  rw [A4_0_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_gLower_A5_0 (a₁ c d : F) (hd : d ≠ 0) :
    (A5_0 a₁).changeBasis (gLower c d hd) =
      ⟨a₁, 0, 0, 0, 1 / d, 2 * a₁ - 1, 1 - a₁, 0⟩ := by
  rw [A5_0_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_gLower_A6_0 (a₁ a₄ c d : F) (hd : d ≠ 0) :
    (A6_0 a₁ a₄).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (c * a₄), d * (c * a₄), d ^ 2 * a₄,
        (1 + c * (1 - 2 * a₁) - c * (a₁ + c ^ 2 * a₄)) / d,
        1 - a₁ - c * (c * a₄), -a₁ - c * (c * a₄), -d * (c * a₄)⟩ := by
  rw [A6_0_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_gLower_A7_0 (a₁ a₄ c d : F) (hd : d ≠ 0) :
    (A7_0 a₁ a₄).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (c * a₄), d * (c * a₄), d ^ 2 * a₄,
        (c * (1 - 2 * a₁) - c * (a₁ + c ^ 2 * a₄)) / d,
        1 - a₁ - c * (c * a₄), -a₁ - c * (c * a₄), -d * (c * a₄)⟩ := by
  rw [A7_0_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_gLower_A8_0 (b₁ c d : F) (hd : d ≠ 0) :
    (A8_0 b₁).changeBasis (gLower c d hd) =
      ⟨2 * c, d, d, 0, (b₁ + c - c ^ 2 - c * (2 * c)) / d,
        1 - c - c, -c - c, -d⟩ := by
  rw [A8_0_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem changeBasis_gLower_A9_0 (c d : F) (hd : d ≠ 0) :
    (A9_0 : StructMatrix F).changeBasis (gLower c d hd) =
      ⟨(1 / 3 : F), 0, 0, 0, 1 / d, (2 / 3 : F), (-1 / 3 : F), 0⟩ := by
  rw [A9_0_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

omit [NeZero (2 : F)] [NeZero (3 : F)] in
private theorem stratum1_unique {t₁ t₂ : Char0Tag} {B₁ B₂ : StructMatrix F}
    (hs1 : char0Stratum t₁ = 1) (hs2 : char0Stratum t₂ = 1)
    (ht₁ : InChar0Family t₁ B₁) (ht₂ : InChar0Family t₂ B₂)
    {g : GL (Fin 2) F} (hg : B₁.changeBasis g = B₂) : t₁ = t₂ := by
  have hR1 : B₁.rightTrace₁ = 1 ∧ B₁.rightTrace₂ = 0 := by
    cases t₁
    all_goals try exact absurd hs1 (by decide)
    · rw [inChar0Family_a2] at ht₁; rcases ht₁ with ⟨a₁, a₄, b₂, _, rfl⟩
      exact ⟨rightTrace₁_A2_0 a₁ a₄ b₂, rightTrace₂_A2_0 a₁ a₄ b₂⟩
    · rw [inChar0Family_a3] at ht₁; rcases ht₁ with ⟨a₁, a₄, b₂, rfl⟩
      exact ⟨rightTrace₁_A3_0 a₁ a₄ b₂, rightTrace₂_A3_0 a₁ a₄ b₂⟩
    · rw [inChar0Family_a4] at ht₁; rcases ht₁ with ⟨b₁, b₂, rfl⟩
      exact ⟨rightTrace₁_A4_0 b₁ b₂, rightTrace₂_A4_0 b₁ b₂⟩
    · rw [inChar0Family_a5] at ht₁; rcases ht₁ with ⟨a₁, rfl⟩
      exact ⟨rightTrace₁_A5_0 a₁, rightTrace₂_A5_0 a₁⟩
  have hR2 : B₂.rightTrace₁ = 1 ∧ B₂.rightTrace₂ = 0 := by
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a2] at ht₂; rcases ht₂ with ⟨a₁, a₄, b₂, _, rfl⟩
      exact ⟨rightTrace₁_A2_0 a₁ a₄ b₂, rightTrace₂_A2_0 a₁ a₄ b₂⟩
    · rw [inChar0Family_a3] at ht₂; rcases ht₂ with ⟨a₁, a₄, b₂, rfl⟩
      exact ⟨rightTrace₁_A3_0 a₁ a₄ b₂, rightTrace₂_A3_0 a₁ a₄ b₂⟩
    · rw [inChar0Family_a4] at ht₂; rcases ht₂ with ⟨b₁, b₂, rfl⟩
      exact ⟨rightTrace₁_A4_0 b₁ b₂, rightTrace₂_A4_0 b₁ b₂⟩
    · rw [inChar0Family_a5] at ht₂; rcases ht₂ with ⟨a₁, rfl⟩
      exact ⟨rightTrace₁_A5_0 a₁, rightTrace₂_A5_0 a₁⟩
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0 hR1.1 hR1.2 hR2.1 hR2.2 hg
  set c := g 1 0
  set d := g 1 1
  have hg' : B₁.changeBasis (gLower c d hd) = B₂ := hg_eq ▸ hg
  cases t₁
  all_goals try exact absurd hs1 (by decide)
  · rw [inChar0Family_a2] at ht₁
    rcases ht₁ with ⟨a₁, a₄, b₂, ha₄, rfl⟩
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rfl
    · rw [inChar0Family_a3] at ht₂
      rcases ht₂ with ⟨a₁', a₄', b₂', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      have h10 := congrArg StructMatrix.β₁ hg'
      rw [changeBasis_gLower_A2_0, A3_0_def] at h01 h10
      dsimp only at h01 h10
      have hc : c = 0 := by
        rcases mul_eq_zero.mp h01 with hd0 | hca
        · exact absurd hd0 hd
        · exact (mul_eq_zero.mp hca).resolve_right ha₄
      rw [hc] at h10
      have h1d : (1 : F) / d = 0 := by
        calc (1 : F) / d = (1 + 0 * (b₂ + 1 - a₁) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
          _ = 0 := h10
      rcases div_eq_zero_iff.mp h1d with h1 | hd0
      · exact absurd h1 one_ne_zero
      · exact absurd hd0 hd
    · rw [inChar0Family_a4] at ht₂
      rcases ht₂ with ⟨b₁', b₂', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A2_0, A4_0_def] at h03
      dsimp only at h03
      exact absurd h03 (mul_ne_zero (pow_ne_zero 2 hd) ha₄)
    · rw [inChar0Family_a5] at ht₂
      rcases ht₂ with ⟨a₁', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A2_0, A5_0_def] at h03
      dsimp only at h03
      exact absurd h03 (mul_ne_zero (pow_ne_zero 2 hd) ha₄)
  · rw [inChar0Family_a3] at ht₁
    rcases ht₁ with ⟨a₁, a₄, b₂, rfl⟩
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a2] at ht₂
      rcases ht₂ with ⟨a₁', a₄', b₂', ha₄', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A3_0, A2_0_def] at h03
      dsimp only at h03
      have ha₄ : a₄ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h03
        exact ha₄' h03.symm
      have h01 := congrArg StructMatrix.α₂ hg'
      rw [changeBasis_gLower_A3_0, A2_0_def] at h01
      dsimp only at h01
      have hc : c = 0 := by
        rcases mul_eq_zero.mp h01 with hd0 | hca
        · exact absurd hd0 hd
        · exact (mul_eq_zero.mp hca).resolve_right ha₄
      have h10 := congrArg StructMatrix.β₁ hg'
      rw [changeBasis_gLower_A3_0, A2_0_def, hc] at h10
      dsimp only at h10
      have h0 : (0 : F) = 1 := by
        calc (0 : F) = (0 * (b₂ + 1 - a₁) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
          _ = 1 := h10
      exact absurd h0 zero_ne_one
    · rfl
    · rw [inChar0Family_a4] at ht₂
      rcases ht₂ with ⟨b₁', b₂', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A3_0, A4_0_def] at h01 h03
      dsimp only at h01 h03
      have ha₄ : a₄ = 0 := (mul_eq_zero.mp h03).resolve_left (pow_ne_zero 2 hd)
      rw [ha₄, mul_zero, mul_zero] at h01
      exact absurd h01 zero_ne_one
    · rw [inChar0Family_a5] at ht₂
      rcases ht₂ with ⟨a₁', rfl⟩
      have h00 := congrArg StructMatrix.α₁ hg'
      have h03 := congrArg StructMatrix.α₄ hg'
      have h10 := congrArg StructMatrix.β₁ hg'
      have h11 := congrArg StructMatrix.β₂ hg'
      rw [changeBasis_gLower_A3_0, A5_0_def] at h00 h03 h10 h11
      dsimp only at h00 h03 h10 h11
      have ha₄ : a₄ = 0 := (mul_eq_zero.mp h03).resolve_left (pow_ne_zero 2 hd)
      rw [ha₄] at h00 h10 h11
      have ha₁ : a₁ = a₁' := by linear_combination h00
      have hb₂ : b₂ = 2 * a₁' - 1 := by linear_combination h11
      rw [ha₁, hb₂] at h10
      have hzero : (0 : F) = 1 := by
        calc (0 : F) = (c * ((2 * a₁' - 1) + 1 - a₁') - c * (a₁' + c ^ 2 * 0)) / d := by ring
          _ = 1 := h10
      exact absurd hzero zero_ne_one
  · rw [inChar0Family_a4] at ht₁
    rcases ht₁ with ⟨b₁, b₂, rfl⟩
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a2] at ht₂
      rcases ht₂ with ⟨a₁', a₄', b₂', ha₄', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A4_0, A2_0_def] at h03
      dsimp only at h03
      exact absurd h03.symm ha₄'
    · rw [inChar0Family_a3] at ht₂
      rcases ht₂ with ⟨a₁', a₄', b₂', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      rw [changeBasis_gLower_A4_0, A3_0_def] at h01
      dsimp only at h01
      exact absurd h01 hd
    · rfl
    · rw [inChar0Family_a5] at ht₂
      rcases ht₂ with ⟨a₁', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      rw [changeBasis_gLower_A4_0, A5_0_def] at h01
      dsimp only at h01
      exact absurd h01 hd
  · rw [inChar0Family_a5] at ht₁
    rcases ht₁ with ⟨a₁, rfl⟩
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a2] at ht₂
      rcases ht₂ with ⟨a₁', a₄', b₂', ha₄', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A5_0, A2_0_def] at h03
      dsimp only at h03
      exact absurd h03.symm ha₄'
    · rw [inChar0Family_a3] at ht₂
      rcases ht₂ with ⟨a₁', a₄', b₂', rfl⟩
      have h10 := congrArg StructMatrix.β₁ hg'
      rw [changeBasis_gLower_A5_0, A3_0_def] at h10
      dsimp only at h10
      rcases div_eq_zero_iff.mp h10 with h1 | hd0
      · exact absurd h1 one_ne_zero
      · exact absurd hd0 hd
    · rw [inChar0Family_a4] at ht₂
      rcases ht₂ with ⟨b₁', b₂', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      rw [changeBasis_gLower_A5_0, A4_0_def] at h01
      dsimp only at h01
      exact absurd h01 zero_ne_one
    · rfl

omit [NeZero (2 : F)] in
private theorem stratum2_unique {t₁ t₂ : Char0Tag} {B₁ B₂ : StructMatrix F}
    (hs1 : char0Stratum t₁ = 2) (hs2 : char0Stratum t₂ = 2)
    (ht₁ : InChar0Family t₁ B₁) (ht₂ : InChar0Family t₂ B₂)
    {g : GL (Fin 2) F} (hg : B₁.changeBasis g = B₂) : t₁ = t₂ := by
  have h3 : (3 : F) ≠ 0 := NeZero.ne 3
  have hL1 : B₁.leftTrace₁ = 1 ∧ B₁.leftTrace₂ = 0 := by
    cases t₁
    all_goals try exact absurd hs1 (by decide)
    · rw [inChar0Family_a6] at ht₁; rcases ht₁ with ⟨a₁, a₄, _, rfl⟩
      exact ⟨leftTrace₁_A6_0 a₁ a₄, leftTrace₂_A6_0 a₁ a₄⟩
    · rw [inChar0Family_a7] at ht₁; rcases ht₁ with ⟨a₁, a₄, rfl⟩
      exact ⟨leftTrace₁_A7_0 a₁ a₄, leftTrace₂_A7_0 a₁ a₄⟩
    · rw [inChar0Family_a8] at ht₁; rcases ht₁ with ⟨b₁, rfl⟩
      exact ⟨leftTrace₁_A8_0 b₁, leftTrace₂_A8_0 b₁⟩
    · rw [inChar0Family_a9] at ht₁; rw [ht₁]
      exact ⟨leftTrace₁_A9_0, leftTrace₂_A9_0⟩
  have hL2 : B₂.leftTrace₁ = 1 ∧ B₂.leftTrace₂ = 0 := by
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a6] at ht₂; rcases ht₂ with ⟨a₁, a₄, _, rfl⟩
      exact ⟨leftTrace₁_A6_0 a₁ a₄, leftTrace₂_A6_0 a₁ a₄⟩
    · rw [inChar0Family_a7] at ht₂; rcases ht₂ with ⟨a₁, a₄, rfl⟩
      exact ⟨leftTrace₁_A7_0 a₁ a₄, leftTrace₂_A7_0 a₁ a₄⟩
    · rw [inChar0Family_a8] at ht₂; rcases ht₂ with ⟨b₁, rfl⟩
      exact ⟨leftTrace₁_A8_0 b₁, leftTrace₂_A8_0 b₁⟩
    · rw [inChar0Family_a9] at ht₂; rw [ht₂]
      exact ⟨leftTrace₁_A9_0, leftTrace₂_A9_0⟩
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0 hL1.1 hL1.2 hL2.1 hL2.2 hg
  set c := g 1 0
  set d := g 1 1
  have hg' : B₁.changeBasis (gLower c d hd) = B₂ := hg_eq ▸ hg
  cases t₁
  all_goals try exact absurd hs1 (by decide)
  · rw [inChar0Family_a6] at ht₁
    rcases ht₁ with ⟨a₁, a₄, ha₄, rfl⟩
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rfl
    · rw [inChar0Family_a7] at ht₂
      rcases ht₂ with ⟨a₁', a₄', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      have h10 := congrArg StructMatrix.β₁ hg'
      rw [changeBasis_gLower_A6_0, A7_0_def] at h01 h10
      dsimp only at h01 h10
      have hc : c = 0 := by
        rcases mul_eq_zero.mp h01 with hd0 | hca
        · exact absurd hd0 hd
        · exact (mul_eq_zero.mp hca).resolve_right ha₄
      rw [hc] at h10
      have h1d : (1 : F) / d = 0 := by
        calc (1 : F) / d = (1 + 0 * (1 - 2 * a₁) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
          _ = 0 := h10
      rcases div_eq_zero_iff.mp h1d with h1 | hd0
      · exact absurd h1 one_ne_zero
      · exact absurd hd0 hd
    · rw [inChar0Family_a8] at ht₂
      rcases ht₂ with ⟨b₁', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A6_0, A8_0_def] at h03
      dsimp only at h03
      exact absurd h03 (mul_ne_zero (pow_ne_zero 2 hd) ha₄)
    · rw [inChar0Family_a9] at ht₂
      rw [ht₂] at hg'
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A6_0, A9_0_def] at h03
      dsimp only at h03
      exact absurd h03 (mul_ne_zero (pow_ne_zero 2 hd) ha₄)
  · rw [inChar0Family_a7] at ht₁
    rcases ht₁ with ⟨a₁, a₄, rfl⟩
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a6] at ht₂
      rcases ht₂ with ⟨a₁', a₄', ha₄', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      have h01 := congrArg StructMatrix.α₂ hg'
      have h10 := congrArg StructMatrix.β₁ hg'
      rw [changeBasis_gLower_A7_0, A6_0_def] at h01 h03 h10
      dsimp only at h01 h03 h10
      have ha₄ : a₄ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h03
        exact ha₄' h03.symm
      have hc : c = 0 := by
        rcases mul_eq_zero.mp h01 with hd0 | hca
        · exact absurd hd0 hd
        · exact (mul_eq_zero.mp hca).resolve_right ha₄
      rw [hc] at h10
      have h0 : (0 : F) = 1 := by
        calc (0 : F) = (0 * (1 - 2 * a₁) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
          _ = 1 := h10
      exact absurd h0 zero_ne_one
    · rfl
    · rw [inChar0Family_a8] at ht₂
      rcases ht₂ with ⟨b₁', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A7_0, A8_0_def] at h01 h03
      dsimp only at h01 h03
      have ha₄ : a₄ = 0 := (mul_eq_zero.mp h03).resolve_left (pow_ne_zero 2 hd)
      rw [ha₄, mul_zero, mul_zero] at h01
      exact absurd h01 zero_ne_one
    · rw [inChar0Family_a9] at ht₂
      rw [ht₂] at hg'
      have h10 := congrArg StructMatrix.β₁ hg'
      rw [changeBasis_gLower_A7_0, A9_0_def] at h10
      dsimp only at h10
      have h0 : (0 : F) = 1 := by
        have h03 := congrArg StructMatrix.α₄ hg'
        rw [changeBasis_gLower_A7_0, A9_0_def] at h03
        dsimp only at h03
        have ha₄ : a₄ = 0 := (mul_eq_zero.mp h03).resolve_left (pow_ne_zero 2 hd)
        have h00 := congrArg StructMatrix.α₁ hg'
        rw [changeBasis_gLower_A7_0, A9_0_def, ha₄] at h00
        dsimp only at h00
        have ha₁ : a₁ = 1 / 3 := by linear_combination h00
        rw [ha₄, ha₁] at h10
        have hnum : (c * (1 - 2 * (1 / 3 : F)) - c * ((1 / 3 : F) + c ^ 2 * 0)) = 0 := by
          field_simp [h3]
          ring
        calc (0 : F) = (c * (1 - 2 * (1 / 3 : F)) - c * ((1 / 3 : F) + c ^ 2 * 0)) / d := by
              rw [hnum, zero_div]
          _ = 1 := h10
      exact absurd h0 zero_ne_one
  · rw [inChar0Family_a8] at ht₁
    rcases ht₁ with ⟨b₁, rfl⟩
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a6] at ht₂
      rcases ht₂ with ⟨a₁', a₄', ha₄', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A8_0, A6_0_def] at h03
      dsimp only at h03
      exact absurd h03.symm ha₄'
    · rw [inChar0Family_a7] at ht₂
      rcases ht₂ with ⟨a₁', a₄', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      rw [changeBasis_gLower_A8_0, A7_0_def] at h01
      dsimp only at h01
      exact absurd h01 hd
    · rfl
    · rw [inChar0Family_a9] at ht₂
      rw [ht₂] at hg'
      have h01 := congrArg StructMatrix.α₂ hg'
      rw [changeBasis_gLower_A8_0, A9_0_def] at h01
      dsimp only at h01
      exact absurd h01 hd
  · rw [inChar0Family_a9] at ht₁
    rw [ht₁] at hg'
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a6] at ht₂
      rcases ht₂ with ⟨a₁', a₄', ha₄', rfl⟩
      have h03 := congrArg StructMatrix.α₄ hg'
      rw [changeBasis_gLower_A9_0, A6_0_def] at h03
      dsimp only at h03
      exact absurd h03.symm ha₄'
    · rw [inChar0Family_a7] at ht₂
      rcases ht₂ with ⟨a₁', a₄', rfl⟩
      have h10 := congrArg StructMatrix.β₁ hg'
      rw [changeBasis_gLower_A9_0, A7_0_def] at h10
      dsimp only at h10
      rcases div_eq_zero_iff.mp h10 with h1 | hd0
      · exact absurd h1 one_ne_zero
      · exact absurd hd0 hd
    · rw [inChar0Family_a8] at ht₂
      rcases ht₂ with ⟨b₁', rfl⟩
      have h01 := congrArg StructMatrix.α₂ hg'
      rw [changeBasis_gLower_A9_0, A8_0_def] at h01
      dsimp only at h01
      exact absurd h01 zero_ne_one
    · rfl

omit [NeZero (2 : F)] in
private theorem stratum3_unique {t₁ t₂ : Char0Tag} {B₁ B₂ : StructMatrix F}
    (hs1 : char0Stratum t₁ = 3) (hs2 : char0Stratum t₂ = 3)
    (ht₁ : InChar0Family t₁ B₁) (ht₂ : InChar0Family t₂ B₂)
    {g : GL (Fin 2) F} (hg : B₁.changeBasis g = B₂) : t₁ = t₂ := by
  have hdet_iff : NoNontrivDetV2 B₂ ↔ NoNontrivDetV2 B₁ := hg ▸ noNontrivDetV2_changeBasis g B₁
  have hann_iff : HasAnnihilator B₂ ↔ HasAnnihilator B₁ := hg ▸ hasAnnihilator_changeBasis g B₁
  cases t₁
  all_goals try exact absurd hs1 (by decide)
  · rw [inChar0Family_a10] at ht₁
    rcases ht₁ with ⟨b₁, hb₁, rfl⟩
    obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A10_0 b₁
    have hq_iff : NoNontrivQForm B₂ ↔ NoNontrivQForm (A10_0 b₁) :=
      hg ▸ noNontrivQForm_changeBasis hl1 hl2 hr1 hr2 g
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rfl
    · rw [inChar0Family_a11] at ht₂
      rcases ht₂ with ⟨b₁', _, rfl⟩
      exact absurd (hq_iff.mpr (noNontrivQForm_A10_0 hb₁)) (not_noNontrivQForm_A11_0 b₁')
    · rw [inChar0Family_a12] at ht₂
      rcases ht₂ with ⟨b₁', rfl⟩
      exact absurd (hdet_iff.mpr (noNontrivDetV2_A10_0 hb₁)) (not_noNontrivDetV2_A12_0 b₁')
    · rw [inChar0Family_a13] at ht₂
      rw [ht₂] at hdet_iff
      exact absurd (hdet_iff.mpr (noNontrivDetV2_A10_0 hb₁)) not_noNontrivDetV2_A13_0
  · rw [inChar0Family_a11] at ht₁
    rcases ht₁ with ⟨b₁, hb₁, rfl⟩
    obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A11_0 b₁
    have hq_iff : NoNontrivQForm B₂ ↔ NoNontrivQForm (A11_0 b₁) :=
      hg ▸ noNontrivQForm_changeBasis hl1 hl2 hr1 hr2 g
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a10] at ht₂
      rcases ht₂ with ⟨b₁', hb₁', rfl⟩
      exact absurd (hq_iff.mp (noNontrivQForm_A10_0 hb₁')) (not_noNontrivQForm_A11_0 b₁)
    · rfl
    · rw [inChar0Family_a12] at ht₂
      rcases ht₂ with ⟨b₁', rfl⟩
      exact absurd (hdet_iff.mpr (noNontrivDetV2_A11_0 hb₁)) (not_noNontrivDetV2_A12_0 b₁')
    · rw [inChar0Family_a13] at ht₂
      rw [ht₂] at hdet_iff
      exact absurd (hdet_iff.mpr (noNontrivDetV2_A11_0 hb₁)) not_noNontrivDetV2_A13_0
  · rw [inChar0Family_a12] at ht₁
    rcases ht₁ with ⟨b₁, rfl⟩
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a10] at ht₂
      rcases ht₂ with ⟨b₁', hb₁', rfl⟩
      exact absurd (hdet_iff.mp (noNontrivDetV2_A10_0 hb₁')) (not_noNontrivDetV2_A12_0 b₁)
    · rw [inChar0Family_a11] at ht₂
      rcases ht₂ with ⟨b₁', hb₁', rfl⟩
      exact absurd (hdet_iff.mp (noNontrivDetV2_A11_0 hb₁')) (not_noNontrivDetV2_A12_0 b₁)
    · rfl
    · rw [inChar0Family_a13] at ht₂
      rw [ht₂] at hann_iff
      exact absurd (hann_iff.mp hasAnnihilator_A13_0) (not_hasAnnihilator_A12_0 b₁)
  · rw [inChar0Family_a13] at ht₁
    rw [ht₁] at hdet_iff hann_iff
    cases t₂
    all_goals try exact absurd hs2 (by decide)
    · rw [inChar0Family_a10] at ht₂
      rcases ht₂ with ⟨b₁', hb₁', rfl⟩
      exact absurd (hdet_iff.mp (noNontrivDetV2_A10_0 hb₁')) not_noNontrivDetV2_A13_0
    · rw [inChar0Family_a11] at ht₂
      rcases ht₂ with ⟨b₁', hb₁', rfl⟩
      exact absurd (hdet_iff.mp (noNontrivDetV2_A11_0 hb₁')) not_noNontrivDetV2_A13_0
    · rw [inChar0Family_a12] at ht₂
      rcases ht₂ with ⟨b₁', rfl⟩
      exact absurd (hann_iff.mpr hasAnnihilator_A13_0) (not_hasAnnihilator_A12_0 b₁')
    · rfl

omit [NeZero (2 : F)] in
/-- Any two isomorphic representatives in `Theorem \ref{Char0}` belong to the same family
index `Char0Tag`. -/
theorem char0_tag_unique {t₁ t₂ : Char0Tag} {B₁ B₂ : StructMatrix F}
    (ht₁ : InChar0Family t₁ B₁) (ht₂ : InChar0Family t₂ B₂)
    {g : GL (Fin 2) F} (hg : B₁.changeBasis g = B₂) : t₁ = t₂ := by
  have hst : char0Stratum t₁ = char0Stratum t₂ := char0Stratum_eq_of_changeBasis ht₁ ht₂ hg
  rcases fin4_cases (char0Stratum t₁) with hs1 | hs1 | hs1 | hs1
  · have hs2 : char0Stratum t₂ = 0 := hst.symm.trans hs1
    cases t₁ <;> cases t₂ <;> simp only [char0Stratum] at hs1 hs2 <;>
      first | rfl | exact absurd hs1 (by decide) | exact absurd hs2 (by decide)
  · have hs2 : char0Stratum t₂ = 1 := hst.symm.trans hs1
    exact stratum1_unique hs1 hs2 ht₁ ht₂ hg
  · have hs2 : char0Stratum t₂ = 2 := hst.symm.trans hs1
    exact stratum2_unique hs1 hs2 ht₁ ht₂ hg
  · have hs2 : char0Stratum t₂ = 3 := hst.symm.trans hs1
    exact stratum3_unique hs1 hs2 ht₁ ht₂ hg

end StratumDisjointness

section IntraFamilyOrbits

variable {F : Type*} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem char0_orbit_A1 (a₁ a₂ a₄ b₁ a₁' a₂' a₄' b₁' : F) :
    (∃ g : GL (Fin 2) F, (A1_0 a₁ a₂ a₄ b₁).changeBasis g = A1_0 a₁' a₂' a₄' b₁') ↔
      a₁' = a₁ ∧ a₂' = a₂ ∧ a₄' = a₄ ∧ b₁' = b₁ := by
  constructor
  · rintro ⟨g, hg⟩
    have hg1 : g = 1 :=
      gl_eq_one_of_rightTrace_1_0_leftTrace_0_1
        (rightTrace₁_A1_0 a₁ a₂ a₄ b₁) (rightTrace₂_A1_0 a₁ a₂ a₄ b₁)
        (leftTrace₁_A1_0 a₁ a₂ a₄ b₁) (leftTrace₂_A1_0 a₁ a₂ a₄ b₁)
        (rightTrace₁_A1_0 a₁' a₂' a₄' b₁') (rightTrace₂_A1_0 a₁' a₂' a₄' b₁')
        (leftTrace₁_A1_0 a₁' a₂' a₄' b₁') (leftTrace₂_A1_0 a₁' a₂' a₄' b₁') hg
    subst hg1
    rw [changeBasis_one, A1_0_def, A1_0_def] at hg
    have h00 : a₁ = a₁' := congrArg StructMatrix.α₁ hg
    have h01 : a₂ = a₂' := congrArg StructMatrix.α₂ hg
    have h03 : a₄ = a₄' := congrArg StructMatrix.α₄ hg
    have h10 : b₁ = b₁' := congrArg StructMatrix.β₁ hg
    exact ⟨h00.symm, h01.symm, h03.symm, h10.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨1, changeBasis_one _⟩

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem char0_orbit_A2 (a₁ a₄ b₂ a₁' a₄' b₂' : F) (ha₄ : a₄ ≠ 0) :
    (∃ g : GL (Fin 2) F, (A2_0 a₁ a₄ b₂).changeBasis g = A2_0 a₁' a₄' b₂') ↔
      a₁' = a₁ ∧ a₄' = a₄ ∧ b₂' = b₂ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
      (rightTrace₁_A2_0 a₁ a₄ b₂) (rightTrace₂_A2_0 a₁ a₄ b₂)
      (rightTrace₁_A2_0 a₁' a₄' b₂') (rightTrace₂_A2_0 a₁' a₄' b₂') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A2_0 a₁ a₄ b₂).changeBasis (gLower c d hd) = A2_0 a₁' a₄' b₂' := hg_eq ▸ hg
    have h01 := congrArg StructMatrix.α₂ hg'
    rw [changeBasis_gLower_A2_0, A2_0_def] at h01
    dsimp only at h01
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h01 with hd0 | hca
      · exact absurd hd0 hd
      · exact (mul_eq_zero.mp hca).resolve_right ha₄
    have h10 := congrArg StructMatrix.β₁ hg'
    rw [changeBasis_gLower_A2_0, A2_0_def, hc] at h10
    dsimp only at h10
    have hd1 : d = 1 := by
      have h1d : (1 : F) / d = 1 := by
        calc (1 : F) / d = (1 + 0 * (b₂ + 1 - a₁) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
          _ = 1 := h10
      exact ((div_eq_one_iff_eq hd).mp h1d).symm
    have hg1 : gLower c d hd = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hd1]
    rw [hg1, changeBasis_one, A2_0_def, A2_0_def] at hg'
    have h00 : a₁ = a₁' := congrArg StructMatrix.α₁ hg'
    have h03 : a₄ = a₄' := congrArg StructMatrix.α₄ hg'
    have h11 : b₂ = b₂' := congrArg StructMatrix.β₂ hg'
    exact ⟨h00.symm, h03.symm, h11.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨1, changeBasis_one _⟩

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem char0_orbit_A3 (a₁ a₄ b₂ a₁' a₄' b₂' : F) :
    (∃ g : GL (Fin 2) F, (A3_0 a₁ a₄ b₂).changeBasis g = A3_0 a₁' a₄' b₂') ↔
      a₁' = a₁ ∧ b₂' = b₂ ∧ ∃ a : F, a ≠ 0 ∧ a₄' = a ^ 2 * a₄ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
      (rightTrace₁_A3_0 a₁ a₄ b₂) (rightTrace₂_A3_0 a₁ a₄ b₂)
      (rightTrace₁_A3_0 a₁' a₄' b₂') (rightTrace₂_A3_0 a₁' a₄' b₂') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A3_0 a₁ a₄ b₂).changeBasis (gLower c d hd) = A3_0 a₁' a₄' b₂' := hg_eq ▸ hg
    have h01 := congrArg StructMatrix.α₂ hg'
    have h00 := congrArg StructMatrix.α₁ hg'
    have h03 := congrArg StructMatrix.α₄ hg'
    have h11 := congrArg StructMatrix.β₂ hg'
    rw [changeBasis_gLower_A3_0, A3_0_def] at h00 h01 h03 h11
    dsimp only at h00 h01 h03 h11
    have hca : c * a₄ = 0 := (mul_eq_zero.mp h01).resolve_left hd
    have hc2a : c ^ 2 * a₄ = 0 := by rw [sq, mul_assoc, hca, mul_zero]
    rw [hc2a, add_zero] at h00
    rw [hca, mul_zero, sub_zero] at h11
    exact ⟨h00.symm, h11.symm, d, hd, h03.symm⟩
  · rintro ⟨rfl, rfl, a, ha, rfl⟩
    refine ⟨gLower 0 a ha, ?_⟩
    rw [changeBasis_gLower_A3_0, A3_0_def]
    ext <;> dsimp only <;> ring

omit [NeZero (3 : F)] in
theorem char0_orbit_A4 (b₁ b₂ b₁' b₂' : F) :
    (∃ g : GL (Fin 2) F, (A4_0 b₁ b₂).changeBasis g = A4_0 b₁' b₂') ↔
      b₁' = b₁ ∧ b₂' = b₂ := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
      (rightTrace₁_A4_0 b₁ b₂) (rightTrace₂_A4_0 b₁ b₂)
      (rightTrace₁_A4_0 b₁' b₂') (rightTrace₂_A4_0 b₁' b₂') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A4_0 b₁ b₂).changeBasis (gLower c d hd) = A4_0 b₁' b₂' := hg_eq ▸ hg
    have h00 := congrArg StructMatrix.α₁ hg'
    have h01 := congrArg StructMatrix.α₂ hg'
    rw [changeBasis_gLower_A4_0, A4_0_def] at h00 h01
    dsimp only at h00 h01
    have hc : c = 0 := (mul_eq_zero.mp h00).resolve_left h2
    have hg1 : gLower c d hd = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, h01]
    rw [hg1, changeBasis_one, A4_0_def, A4_0_def] at hg'
    have hb1 : b₁ = b₁' := congrArg StructMatrix.β₁ hg'
    have hb2 : b₂ = b₂' := congrArg StructMatrix.β₂ hg'
    exact ⟨hb1.symm, hb2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, changeBasis_one _⟩

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem char0_orbit_A5 (a₁ a₁' : F) :
    (∃ g : GL (Fin 2) F, (A5_0 a₁).changeBasis g = A5_0 a₁') ↔ a₁' = a₁ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
      (rightTrace₁_A5_0 a₁) (rightTrace₂_A5_0 a₁)
      (rightTrace₁_A5_0 a₁') (rightTrace₂_A5_0 a₁') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A5_0 a₁).changeBasis (gLower c d hd) = A5_0 a₁' := hg_eq ▸ hg
    have h00 := congrArg StructMatrix.α₁ hg'
    rw [changeBasis_gLower_A5_0, A5_0_def] at h00
    dsimp only at h00
    exact h00.symm
  · rintro rfl
    exact ⟨1, changeBasis_one _⟩

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem char0_orbit_A6 (a₁ a₄ a₁' a₄' : F) (ha₄ : a₄ ≠ 0) :
    (∃ g : GL (Fin 2) F, (A6_0 a₁ a₄).changeBasis g = A6_0 a₁' a₄') ↔
      a₁' = a₁ ∧ a₄' = a₄ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
      (leftTrace₁_A6_0 a₁ a₄) (leftTrace₂_A6_0 a₁ a₄)
      (leftTrace₁_A6_0 a₁' a₄') (leftTrace₂_A6_0 a₁' a₄') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A6_0 a₁ a₄).changeBasis (gLower c d hd) = A6_0 a₁' a₄' := hg_eq ▸ hg
    have h01 := congrArg StructMatrix.α₂ hg'
    rw [changeBasis_gLower_A6_0, A6_0_def] at h01
    dsimp only at h01
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h01 with hd0 | hca
      · exact absurd hd0 hd
      · exact (mul_eq_zero.mp hca).resolve_right ha₄
    have h10 := congrArg StructMatrix.β₁ hg'
    rw [changeBasis_gLower_A6_0, A6_0_def, hc] at h10
    dsimp only at h10
    have hd1 : d = 1 := by
      have h1d : (1 : F) / d = 1 := by
        calc (1 : F) / d = (1 + 0 * (1 - 2 * a₁) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
          _ = 1 := h10
      exact ((div_eq_one_iff_eq hd).mp h1d).symm
    have hg1 : gLower c d hd = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hd1]
    rw [hg1, changeBasis_one, A6_0_def, A6_0_def] at hg'
    have h00 : a₁ = a₁' := congrArg StructMatrix.α₁ hg'
    have h03 : a₄ = a₄' := congrArg StructMatrix.α₄ hg'
    exact ⟨h00.symm, h03.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, changeBasis_one _⟩

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem char0_orbit_A7 (a₁ a₄ a₁' a₄' : F) :
    (∃ g : GL (Fin 2) F, (A7_0 a₁ a₄).changeBasis g = A7_0 a₁' a₄') ↔
      a₁' = a₁ ∧ ∃ a : F, a ≠ 0 ∧ a₄' = a ^ 2 * a₄ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
      (leftTrace₁_A7_0 a₁ a₄) (leftTrace₂_A7_0 a₁ a₄)
      (leftTrace₁_A7_0 a₁' a₄') (leftTrace₂_A7_0 a₁' a₄') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A7_0 a₁ a₄).changeBasis (gLower c d hd) = A7_0 a₁' a₄' := hg_eq ▸ hg
    have h01 := congrArg StructMatrix.α₂ hg'
    have h00 := congrArg StructMatrix.α₁ hg'
    have h03 := congrArg StructMatrix.α₄ hg'
    rw [changeBasis_gLower_A7_0, A7_0_def] at h00 h01 h03
    dsimp only at h00 h01 h03
    have hca : c * a₄ = 0 := (mul_eq_zero.mp h01).resolve_left hd
    have hc2a : c ^ 2 * a₄ = 0 := by rw [sq, mul_assoc, hca, mul_zero]
    rw [hc2a, add_zero] at h00
    exact ⟨h00.symm, d, hd, h03.symm⟩
  · rintro ⟨rfl, a, ha, rfl⟩
    refine ⟨gLower 0 a ha, ?_⟩
    rw [changeBasis_gLower_A7_0, A7_0_def]
    ext <;> dsimp only <;> ring

omit [NeZero (3 : F)] in
theorem char0_orbit_A8 (b₁ b₁' : F) :
    (∃ g : GL (Fin 2) F, (A8_0 b₁).changeBasis g = A8_0 b₁') ↔ b₁' = b₁ := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
      (leftTrace₁_A8_0 b₁) (leftTrace₂_A8_0 b₁)
      (leftTrace₁_A8_0 b₁') (leftTrace₂_A8_0 b₁') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A8_0 b₁).changeBasis (gLower c d hd) = A8_0 b₁' := hg_eq ▸ hg
    have h00 := congrArg StructMatrix.α₁ hg'
    have h01 := congrArg StructMatrix.α₂ hg'
    rw [changeBasis_gLower_A8_0, A8_0_def] at h00 h01
    dsimp only at h00 h01
    have hc : c = 0 := (mul_eq_zero.mp h00).resolve_left h2
    have hg1 : gLower c d hd = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, h01]
    rw [hg1, changeBasis_one, A8_0_def, A8_0_def] at hg'
    have hb1 : b₁ = b₁' := congrArg StructMatrix.β₁ hg'
    exact hb1.symm
  · rintro rfl
    exact ⟨1, changeBasis_one _⟩

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem char0_orbit_A9 :
    ∃ g : GL (Fin 2) F, (A9_0 : StructMatrix F).changeBasis g = A9_0 :=
  ⟨1, changeBasis_one _⟩

omit [NeZero (2 : F)] [NeZero (3 : F)] in
theorem char0_orbit_A13 :
    ∃ g : GL (Fin 2) F, (A13_0 : StructMatrix F).changeBasis g = A13_0 :=
  ⟨1, changeBasis_one _⟩

end IntraFamilyOrbits

end Papers.arxiv_2307_09927
