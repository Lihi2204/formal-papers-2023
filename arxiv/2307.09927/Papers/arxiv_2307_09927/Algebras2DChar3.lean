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
public import Papers.arxiv_2307_09927.Algebras2DChar3Reps
public import Papers.arxiv_2307_09927.Algebras2DChar3Unique
public import Papers.arxiv_2307_09927.Defs
public import Papers.arxiv_2307_09927.TraceInvariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras in Characteristic 3

This module completes the formalization of `Theorem \ref{Char3}`
(`main.tex`, lines 471–556) over any field `F` with `[CharP F 3]`,
unconditionally under standard Lean axioms.

## Main declarations

- `char3_orbit_A1`..`char3_orbit_A5`, `char3_orbit_A9`..`char3_orbit_A11`: exact `GL (Fin 2) F`
  intra-family orbit criteria (completing `char3_orbit_A6`..`char3_orbit_A8`, `char3_orbit_A12`,
  `char3_orbit_A13` from `Algebras2DChar3Unique`).
- `char3_exists_normalForm`: every nonzero `A : StructMatrix F` is `GL (Fin 2) F`-equivalent to a
  normal form satisfying `IsChar3NormalForm`.
- `char3_classification`: every non-trivial two-dimensional `F`-algebra in characteristic 3 lies
  in a unique family `t : Char3Tag` of `Theorem \ref{Char3}`.
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section LocalHelpers

variable {F : Type*} [Field F]

private theorem changeBasis_ne_zero_iff (g : GL (Fin 2) F) (M : StructMatrix F) :
    M.changeBasis g ≠ StructMatrix.zero F ↔ M ≠ StructMatrix.zero F := by
  rw [← structMatrix_isNonZeroMul_iff_ne_zero, ← structMatrix_isNonZeroMul_iff_ne_zero]
  exact (NonAssocAlgebra.isNonZeroMul_congr (M.changeBasisAlgEquiv g)).symm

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

private theorem rightTrace₁_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A1_3_def]; dsimp only; ring

private theorem rightTrace₂_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A1_3_def]; dsimp only; ring

private theorem leftTrace₁_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).leftTrace₁ = 0 := by
  rw [leftTrace₁_def, A1_3_def]; dsimp only; ring

private theorem leftTrace₂_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).leftTrace₂ = 1 := by
  rw [leftTrace₂_def, A1_3_def]; dsimp only; ring

private theorem rightTrace₁_A2_3 (a₁ a₄ b₂ : F) : (A2_3 a₁ a₄ b₂).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A2_3_def]; dsimp only; ring

private theorem rightTrace₂_A2_3 (a₁ a₄ b₂ : F) : (A2_3 a₁ a₄ b₂).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A2_3_def]; dsimp only; ring

private theorem rightTrace₁_A3_3 (a₁ a₄ b₂ : F) : (A3_3 a₁ a₄ b₂).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A3_3_def]; dsimp only; ring

private theorem rightTrace₂_A3_3 (a₁ a₄ b₂ : F) : (A3_3 a₁ a₄ b₂).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A3_3_def]; dsimp only; ring

private theorem rightTrace₁_A4_3 (b₁ b₂ : F) : (A4_3 b₁ b₂).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A4_3_def]; dsimp only; ring

private theorem rightTrace₂_A4_3 (b₁ b₂ : F) : (A4_3 b₁ b₂).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A4_3_def]; dsimp only; ring

private theorem rightTrace₁_A5_3 (a₁ : F) : (A5_3 a₁).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A5_3_def]; dsimp only; ring

private theorem rightTrace₂_A5_3 (a₁ : F) : (A5_3 a₁).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A5_3_def]; dsimp only; ring

private theorem traces_A9_3 (b₁ : F) :
    (A9_3 b₁).leftTrace₁ = 0 ∧ (A9_3 b₁).leftTrace₂ = 0 ∧
      (A9_3 b₁).rightTrace₁ = 0 ∧ (A9_3 b₁).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A9_3_def]
  dsimp only; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem traces_A10_3 (b₁ : F) :
    (A10_3 b₁).leftTrace₁ = 0 ∧ (A10_3 b₁).leftTrace₂ = 0 ∧
      (A10_3 b₁).rightTrace₁ = 0 ∧ (A10_3 b₁).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A10_3_def]
  dsimp only; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem traces_A11_3 (b₁ : F) :
    (A11_3 b₁).leftTrace₁ = 0 ∧ (A11_3 b₁).leftTrace₂ = 0 ∧
      (A11_3 b₁).rightTrace₁ = 0 ∧ (A11_3 b₁).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A11_3_def]
  dsimp only; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem changeBasis_gLower_A2_3 (a₁ a₄ b₂ c d : F) (hd : d ≠ 0) :
    (A2_3 a₁ a₄ b₂).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (c * a₄), d * (c * a₄), d ^ 2 * a₄,
        (1 + c * (b₂ + (1 - a₁)) - c * (a₁ + c ^ 2 * a₄)) / d,
        b₂ - c * (c * a₄), 1 - a₁ - c * (c * a₄), -d * (c * a₄)⟩ := by
  rw [A2_3_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

private theorem changeBasis_gLower_A3_3 (a₁ a₄ b₂ c d : F) (hd : d ≠ 0) :
    (A3_3 a₁ a₄ b₂).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (c * a₄), d * (c * a₄), d ^ 2 * a₄,
        (c * (b₂ + (1 - a₁)) - c * (a₁ + c ^ 2 * a₄)) / d,
        b₂ - c * (c * a₄), 1 - a₁ - c * (c * a₄), -d * (c * a₄)⟩ := by
  rw [A3_3_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

private theorem changeBasis_gLower_A4_3 (b₁ b₂ c d : F) (hd : d ≠ 0) :
    (A4_3 b₁ b₂).changeBasis (gLower c d hd) =
      ⟨2 * c, d, d, 0, (b₁ + c * (b₂ + 1) - c ^ 2 - c * (2 * c)) / d,
        b₂ - 2 * c, 1 - 2 * c, -d⟩ := by
  rw [A4_3_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

private theorem changeBasis_gLower_A5_3 (a₁ c d : F) (hd : d ≠ 0) :
    (A5_3 a₁).changeBasis (gLower c d hd) =
      ⟨a₁, 0, 0, 0, 1 / d, 2 * a₁ - 1, 1 - a₁, 0⟩ := by
  rw [A5_3_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

private theorem qForm_A9_3 (b₁ x y : F) :
    qForm (A9_3 b₁) x y = b₁ * x ^ 2 + b₁ * x * y + y ^ 2 := by
  rw [qForm_def, A9_3_def]; dsimp only; ring

private theorem qForm_A10_3 (b₁ x y : F) : qForm (A10_3 b₁) x y = b₁ * x * y := by
  rw [qForm_def, A10_3_def]; dsimp only; ring

private theorem a9_3Cond_factors {b₁ : F} (hb₁ : A9_3Cond b₁) (t : F) :
    (b₁ - t ^ 3 ≠ 0) ∧ (b₁ * t ^ 2 + b₁ * t + 1 ≠ 0) ∧ (b₁ ^ 2 * t ^ 3 + b₁ - 2 ≠ 0) := by
  have ht := (a9_3Cond_iff b₁).mp hb₁ t
  exact ⟨fun h ↦ ht (by rw [h, zero_mul, zero_mul]),
    fun h ↦ ht (by rw [h, mul_zero, zero_mul]), fun h ↦ ht (by rw [h, mul_zero])⟩

private theorem noNontrivQForm_A9 {b₁ : F} (hb₁ : A9_3Cond b₁) : NoNontrivQForm (A9_3 b₁) := by
  rw [noNontrivQForm_iff]; intro x y hxy hzero
  rw [qForm_A9_3] at hzero
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    have hb0 : b₁ ≠ 0 := by simpa using (a9_3Cond_factors hb₁ 0).1
    exact mul_ne_zero hb0 (pow_ne_zero 2 hx) (by linear_combination hzero)
  · apply (a9_3Cond_factors hb₁ (x / y)).2.1
    have h1 : y ^ 2 * (b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1) =
        b₁ * x ^ 2 + b₁ * x * y + y ^ 2 := by field_simp [hy]
    exact (mul_eq_zero.mp (h1.trans hzero)).resolve_left (pow_ne_zero 2 hy)

end LocalHelpers

section RemainingOrbits

variable {F : Type*} [Field F] [CharP F 3]

private theorem three_eq_zero : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3

private theorem two_ne_zero : (2 : F) ≠ 0 := by
  intro h; have h3 := three_eq_zero (F := F)
  exact one_ne_zero (by linear_combination h3 - h : (1 : F) = 0)

private theorem detV2_char3_of_tr_zero {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) (x y : F) :
    detV2 M x y = M.β₁ * x ^ 3 - M.α₄ * y ^ 3 := by
  rw [detV2_eq_of_tr_zero hl1 hl2 hr1 hr2]; have h3 := three_eq_zero (F := F)
  linear_combination (-M.α₁ * x ^ 2 * y + M.β₄ * x * y ^ 2) * h3

private theorem detV2_A9_3 (b₁ x y : F) : detV2 (A9_3 b₁) x y = b₁ * x ^ 3 - y ^ 3 := by
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A9_3 b₁
  rw [detV2_char3_of_tr_zero hl1 hl2 hr1 hr2, A9_3_def]
  dsimp only; ring

private theorem detV2_A10_3 (b₁ x y : F) : detV2 (A10_3 b₁) x y = b₁ * x ^ 3 - y ^ 3 := by
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A10_3 b₁
  rw [detV2_char3_of_tr_zero hl1 hl2 hr1 hr2, A10_3_def]
  dsimp only; ring

private theorem detV2_A11_3 (b₁ x y : F) : detV2 (A11_3 b₁) x y = b₁ * x ^ 3 := by
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A11_3 b₁
  rw [detV2_char3_of_tr_zero hl1 hl2 hr1 hr2, A11_3_def]
  dsimp only; ring

private theorem a9_cube_identity (b₁ p r : F) :
    b₁ * (2 * p * r + r ^ 2) ^ 3 - (b₁ * p ^ 2 - r ^ 2) ^ 3 =
      -(b₁ * p ^ 3 - r ^ 3) * (b₁ ^ 2 * p ^ 3 + (b₁ - 2) * r ^ 3) := by
  have h3 := three_eq_zero (F := F)
  linear_combination
    (b₁ ^ 2 * p ^ 4 * r ^ 2 + 2 * b₁ * p ^ 3 * r ^ 3 + 3 * b₁ * p ^ 2 * r ^ 4 +
      2 * b₁ * p * r ^ 5 + r ^ 6) * h3

omit [CharP F 3] in
/-- Intra-family orbit criterion (parameter rigidity) for `A_{1,3}`. -/
theorem char3_orbit_A1 {a₁ a₂ a₄ b₁ a₁' a₂' a₄' b₁' : F} :
    (∃ g : GL (Fin 2) F, (A1_3 a₁ a₂ a₄ b₁).changeBasis g = A1_3 a₁' a₂' a₄' b₁') ↔
      a₁' = a₁ ∧ a₂' = a₂ ∧ a₄' = a₄ ∧ b₁' = b₁ := by
  constructor
  · rintro ⟨g, hg⟩
    have hg1 : g = 1 :=
      gl_eq_one_of_rightTrace_1_0_leftTrace_0_1
        (rightTrace₁_A1_3 a₁ a₂ a₄ b₁) (rightTrace₂_A1_3 a₁ a₂ a₄ b₁)
        (leftTrace₁_A1_3 a₁ a₂ a₄ b₁) (leftTrace₂_A1_3 a₁ a₂ a₄ b₁)
        (rightTrace₁_A1_3 a₁' a₂' a₄' b₁') (rightTrace₂_A1_3 a₁' a₂' a₄' b₁')
        (leftTrace₁_A1_3 a₁' a₂' a₄' b₁') (leftTrace₂_A1_3 a₁' a₂' a₄' b₁') hg
    subst hg1
    rw [changeBasis_one, A1_3_def, A1_3_def] at hg
    have h00 : a₁ = a₁' := congrArg StructMatrix.α₁ hg
    have h01 : a₂ = a₂' := congrArg StructMatrix.α₂ hg
    have h03 : a₄ = a₄' := congrArg StructMatrix.α₄ hg
    have h10 : b₁ = b₁' := congrArg StructMatrix.β₁ hg
    exact ⟨h00.symm, h01.symm, h03.symm, h10.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨1, changeBasis_one _⟩

omit [CharP F 3] in
/-- Intra-family orbit criterion (parameter rigidity) for `A_{2,3}` (`\alpha_4 \neq 0`). -/
theorem char3_orbit_A2 {a₁ a₄ b₂ a₁' a₄' b₂' : F} (ha₄ : a₄ ≠ 0) :
    (∃ g : GL (Fin 2) F, (A2_3 a₁ a₄ b₂).changeBasis g = A2_3 a₁' a₄' b₂') ↔
      a₁' = a₁ ∧ a₄' = a₄ ∧ b₂' = b₂ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
      (rightTrace₁_A2_3 a₁ a₄ b₂) (rightTrace₂_A2_3 a₁ a₄ b₂)
      (rightTrace₁_A2_3 a₁' a₄' b₂') (rightTrace₂_A2_3 a₁' a₄' b₂') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A2_3 a₁ a₄ b₂).changeBasis (gLower c d hd) = A2_3 a₁' a₄' b₂' := hg_eq ▸ hg
    have h01 := congrArg StructMatrix.α₂ hg'
    rw [changeBasis_gLower_A2_3, A2_3_def] at h01
    dsimp only at h01
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h01 with hd0 | hca
      · exact absurd hd0 hd
      · exact (mul_eq_zero.mp hca).resolve_right ha₄
    have h10 := congrArg StructMatrix.β₁ hg'
    rw [changeBasis_gLower_A2_3, A2_3_def, hc] at h10
    dsimp only at h10
    have hd1 : d = 1 := by
      have h1d : (1 : F) / d = 1 := by
        calc (1 : F) / d = (1 + 0 * (b₂ + (1 - a₁)) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
          _ = 1 := h10
      exact ((div_eq_one_iff_eq hd).mp h1d).symm
    have hg1 : gLower c d hd = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hd1]
    rw [hg1, changeBasis_one, A2_3_def, A2_3_def] at hg'
    have h00 : a₁ = a₁' := congrArg StructMatrix.α₁ hg'
    have h03 : a₄ = a₄' := congrArg StructMatrix.α₄ hg'
    have h11 : b₂ = b₂' := congrArg StructMatrix.β₂ hg'
    exact ⟨h00.symm, h03.symm, h11.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨1, changeBasis_one _⟩

omit [CharP F 3] in
/-- Intra-family orbit criterion for `A_{3,3}` (`\alpha_4' = a^2 \alpha_4`, `a \neq 0`). -/
theorem char3_orbit_A3 {a₁ a₄ b₂ a₁' a₄' b₂' : F} :
    (∃ g : GL (Fin 2) F, (A3_3 a₁ a₄ b₂).changeBasis g = A3_3 a₁' a₄' b₂') ↔
      a₁' = a₁ ∧ b₂' = b₂ ∧ ∃ a : F, a ≠ 0 ∧ a₄' = a ^ 2 * a₄ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
      (rightTrace₁_A3_3 a₁ a₄ b₂) (rightTrace₂_A3_3 a₁ a₄ b₂)
      (rightTrace₁_A3_3 a₁' a₄' b₂') (rightTrace₂_A3_3 a₁' a₄' b₂') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A3_3 a₁ a₄ b₂).changeBasis (gLower c d hd) = A3_3 a₁' a₄' b₂' := hg_eq ▸ hg
    have h01 := congrArg StructMatrix.α₂ hg'
    have h00 := congrArg StructMatrix.α₁ hg'
    have h03 := congrArg StructMatrix.α₄ hg'
    have h11 := congrArg StructMatrix.β₂ hg'
    rw [changeBasis_gLower_A3_3, A3_3_def] at h00 h01 h03 h11
    dsimp only at h00 h01 h03 h11
    have hca : c * a₄ = 0 := (mul_eq_zero.mp h01).resolve_left hd
    have hc2a : c ^ 2 * a₄ = 0 := by rw [sq, mul_assoc, hca, mul_zero]
    rw [hc2a, add_zero] at h00
    rw [hca, mul_zero, sub_zero] at h11
    exact ⟨h00.symm, h11.symm, d, hd, h03.symm⟩
  · rintro ⟨rfl, rfl, a, ha, rfl⟩
    refine ⟨gLower 0 a ha, ?_⟩
    rw [changeBasis_gLower_A3_3, A3_3_def]
    ext <;> dsimp only <;> ring

/-- Intra-family orbit criterion (parameter rigidity) for `A_{4,3}`. -/
theorem char3_orbit_A4 {b₁ b₂ b₁' b₂' : F} :
    (∃ g : GL (Fin 2) F, (A4_3 b₁ b₂).changeBasis g = A4_3 b₁' b₂') ↔ b₁' = b₁ ∧ b₂' = b₂ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
      (rightTrace₁_A4_3 b₁ b₂) (rightTrace₂_A4_3 b₁ b₂)
      (rightTrace₁_A4_3 b₁' b₂') (rightTrace₂_A4_3 b₁' b₂') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A4_3 b₁ b₂).changeBasis (gLower c d hd) = A4_3 b₁' b₂' := hg_eq ▸ hg
    have h00 := congrArg StructMatrix.α₁ hg'
    have h01 := congrArg StructMatrix.α₂ hg'
    rw [changeBasis_gLower_A4_3, A4_3_def] at h00 h01
    dsimp only at h00 h01
    have hc : c = 0 := (mul_eq_zero.mp h00).resolve_left two_ne_zero
    have hg1 : gLower c d hd = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, h01]
    rw [hg1, changeBasis_one, A4_3_def, A4_3_def] at hg'
    have hb1 : b₁ = b₁' := congrArg StructMatrix.β₁ hg'
    have hb2 : b₂ = b₂' := congrArg StructMatrix.β₂ hg'
    exact ⟨hb1.symm, hb2.symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨1, changeBasis_one _⟩

omit [CharP F 3] in
/-- Intra-family orbit criterion (parameter rigidity) for `A_{5,3}`. -/
theorem char3_orbit_A5 {a₁ a₁' : F} :
    (∃ g : GL (Fin 2) F, (A5_3 a₁).changeBasis g = A5_3 a₁') ↔ a₁' = a₁ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
      (rightTrace₁_A5_3 a₁) (rightTrace₂_A5_3 a₁)
      (rightTrace₁_A5_3 a₁') (rightTrace₂_A5_3 a₁') hg
    have hg' : (A5_3 a₁).changeBasis (gLower (g 1 0) (g 1 1) hd) = A5_3 a₁' := hg_eq ▸ hg
    have h00 := congrArg StructMatrix.α₁ hg'
    rw [changeBasis_gLower_A5_3, A5_3_def] at h00
    dsimp only at h00
    exact h00.symm
  · rintro rfl; exact ⟨1, changeBasis_one _⟩

private theorem char3_orbit_A9_mp {b₁ b₁' : F} (hb₁ : A9_3Cond b₁) {g : GL (Fin 2) F}
    (hg : (A9_3 b₁).changeBasis g = A9_3 b₁') :
    b₁' = b₁ ∨ ∃ t : F, b₁' = a9_3Transform b₁ t := by
  have hb₁_ne : b₁ ≠ 0 := by simpa using (a9_3Cond_factors hb₁ 0).1
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := gl_det_ne_zero g
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A9_3 b₁
  obtain ⟨e1, _, _, _, e5, _⟩ := (changeBasis_eq_iff g (A9_3 b₁) (A9_3 b₁')).mp hg
  rw [A9_3_def, A9_3_def] at e1 e5
  dsimp only at e1 e5
  have hq_form := qForm_changeBasis hl1 hl2 hr1 hr2 g 1 0
  have hdv10 := detV2_changeBasis g (A9_3 b₁) 1 0
  have hdv01 := detV2_changeBasis g (A9_3 b₁) 0 1
  set p := g 0 0
  set q := g 0 1
  set r := g 1 0
  set s := g 1 1
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_contra! hall
    exact hdet (by rw [hall.1, hall.2]; ring)
  have hb1'_eq : b₁' = b₁ * p ^ 2 + b₁ * p * r + r ^ 2 := by
    rw [hg, qForm_A9_3, qForm_A9_3] at hq_form
    linear_combination hq_form
  have hb1'_ne : b₁' ≠ 0 := by
    rw [hb1'_eq]
    have hq := (noNontrivQForm_iff _).mp (noNontrivQForm_A9 hb₁) p r hpr
    rwa [qForm_A9_3] at hq
  have hq_eq : q * b₁' = 2 * p * r + r ^ 2 := by linear_combination e1
  have hs_eq : s * b₁' = b₁ * p ^ 2 - r ^ 2 := by linear_combination e5
  have hdet10 : b₁' * (p * s - q * r) = b₁ * p ^ 3 - r ^ 3 := by
    rw [hg, detV2_A9_3, detV2_A9_3] at hdv10
    linear_combination hdv10
  have hdet01 : -(p * s - q * r) = b₁ * q ^ 3 - s ^ 3 := by
    rw [hg, detV2_A9_3, detV2_A9_3] at hdv01
    linear_combination hdv01
  have hb1'_sq : b₁' ^ 2 = b₁ ^ 2 * p ^ 3 + (b₁ - 2) * r ^ 3 := by
    have hmul :
        (b₁ * p ^ 3 - r ^ 3) * (b₁' ^ 2 - (b₁ ^ 2 * p ^ 3 + (b₁ - 2) * r ^ 3)) = 0 := by
      linear_combination -b₁' ^ 2 * hdet10 - b₁' ^ 3 * hdet01 -
        b₁ * (q ^ 2 * b₁' ^ 2 + q * b₁' * (2 * p * r + r ^ 2) + (2 * p * r + r ^ 2) ^ 2) * hq_eq +
        (s ^ 2 * b₁' ^ 2 + s * b₁' * (b₁ * p ^ 2 - r ^ 2) + (b₁ * p ^ 2 - r ^ 2) ^ 2) * hs_eq -
        a9_cube_identity b₁ p r
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
      (by rw [← hdet10]; exact mul_ne_zero hb1'_ne hdet))
  by_cases hr : r = 0
  · left
    have hp : p ≠ 0 := hpr.resolve_right (not_not.mpr hr)
    rw [hr] at hb1'_eq hb1'_sq
    have heq1 : b₁' = b₁ * p ^ 2 := by linear_combination hb1'_eq
    have heq2 : b₁' ^ 2 = b₁ ^ 2 * p ^ 3 := by linear_combination hb1'_sq
    have hp1 : b₁ ^ 2 * p ^ 3 * (p - 1) = 0 := by
      linear_combination heq2 - (b₁' + b₁ * p ^ 2) * heq1
    have hp_eq : p = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hp1).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hb₁_ne) (pow_ne_zero 3 hp)))
    rw [heq1, hp_eq]; ring
  · right; refine ⟨p / r, ?_⟩
    set t := p / r; have hp_tr : p = t * r := (div_mul_cancel₀ p hr).symm
    set Q := b₁ * t ^ 2 + b₁ * t + 1; set P := b₁ ^ 2 * t ^ 3 + b₁ - 2
    have hb1'_Q : b₁' = r ^ 2 * Q := by rw [hb1'_eq, hp_tr]; ring
    have hb1'_P : b₁' ^ 2 = r ^ 3 * P := by rw [hb1'_sq, hp_tr]; ring
    rw [a9_3Transform_def]
    apply eq_div_of_mul_eq (pow_ne_zero 3 (a9_3Cond_factors hb₁ t).2.1)
    have h6 : r ^ 6 * (b₁' * Q ^ 3 - P ^ 2) = 0 := by
      have h1 : b₁' ^ 4 = r ^ 6 * P ^ 2 := by
        calc b₁' ^ 4 = (b₁' ^ 2) ^ 2 := by ring
          _ = (r ^ 3 * P) ^ 2 := by rw [hb1'_P]
          _ = r ^ 6 * P ^ 2 := by ring
      have h2 : b₁' ^ 4 = b₁' * (r ^ 6 * Q ^ 3) := by
        calc b₁' ^ 4 = b₁' * b₁' ^ 3 := by ring
          _ = b₁' * (r ^ 2 * Q) ^ 3 := by rw [hb1'_Q]
          _ = b₁' * (r ^ 6 * Q ^ 3) := by ring
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left (pow_ne_zero 6 hr))

private theorem char3_orbit_A9_mpr {b₁ : F} (hb₁ : A9_3Cond b₁) (t : F) :
    ∃ g : GL (Fin 2) F, (A9_3 b₁).changeBasis g = A9_3 (a9_3Transform b₁ t) := by
  set Q := b₁ * t ^ 2 + b₁ * t + 1
  set P := b₁ ^ 2 * t ^ 3 + b₁ - 2
  have hQ : Q ≠ 0 := (a9_3Cond_factors hb₁ t).2.1
  have hP : P ≠ 0 := (a9_3Cond_factors hb₁ t).2.2
  have hbt3 : b₁ * t ^ 3 - 1 ≠ 0 := by
    by_cases ht : t = 0
    · subst ht; simp
    · intro h0; apply (a9_3Cond_factors hb₁ t⁻¹).1
      have h1 : t ^ 3 * (b₁ - t⁻¹ ^ 3) = b₁ * t ^ 3 - 1 := by field_simp [ht]
      exact (mul_eq_zero.mp (h1.trans h0)).resolve_left (pow_ne_zero 3 ht)
  set p := t * P / Q ^ 2
  set q := (2 * t + 1) / Q
  set r := P / Q ^ 2
  set s := (b₁ * t ^ 2 - 1) / Q
  have h3 := three_eq_zero (F := F)
  have hdet_eq : p * s - q * r = P * (b₁ * t ^ 3 - 1) / Q ^ 3 := by
    dsimp only [p, q, r, s]
    field_simp [hQ]
    linear_combination -t * h3
  have hdet : p * s - q * r ≠ 0 := by
    rw [hdet_eq]
    exact div_ne_zero (mul_ne_zero hP hbt3) (pow_ne_zero 3 hQ)
  have ha9 : a9_3Transform b₁ t = P ^ 2 / Q ^ 3 := a9_3Transform_def b₁ t
  refine ⟨gl2Mk p q r s hdet, ?_⟩
  rw [A9_3_def, A9_3_def, ha9, changeBasis_eq_iff]
  simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [p, q, r, s] <;> field_simp [hQ]
  · ring
  · dsimp only [Q]; ring
  · dsimp only [Q]; ring
  · dsimp only [P, Q]; linear_combination (-2 * b₁ * t ^ 3 - b₁ * t ^ 2) * h3
  · ring
  · dsimp only [Q]; ring
  · dsimp only [Q]; ring
  · dsimp only [P, Q]; linear_combination (-2 * b₁ * t ^ 2 - b₁ * t) * h3

/-- Intra-family orbit criterion for `A_{9,3}` via the rational map `a9_3Transform`. -/
theorem char3_orbit_A9 {b₁ b₁' : F} (hb₁ : A9_3Cond b₁) :
    (∃ g : GL (Fin 2) F, (A9_3 b₁).changeBasis g = A9_3 b₁') ↔
      b₁' = b₁ ∨ ∃ t : F, b₁' = a9_3Transform b₁ t :=
  ⟨fun ⟨_, hg⟩ ↦ char3_orbit_A9_mp hb₁ hg,
    by rintro (rfl | ⟨t, rfl⟩); exacts [⟨1, changeBasis_one _⟩, char3_orbit_A9_mpr hb₁ t]⟩

omit [CharP F 3] in
/-- Intra-family orbit criterion for `A_{10,3}` (`\beta_1' = a^3 \beta_1^{\pm 1}`, `a \neq 0`). -/
theorem char3_orbit_A10 {b₁ b₁' : F} (hb₁ : A10_3Cond b₁) :
    (∃ g : GL (Fin 2) F, (A10_3 b₁).changeBasis g = A10_3 b₁') ↔
      ∃ a : F, a ≠ 0 ∧ (b₁' = a ^ 3 * b₁ ∨ b₁' = a ^ 3 * b₁⁻¹) := by
  have hb₁_ne : b₁ ≠ 0 := ((a10_3Cond_iff b₁).mp hb₁).1
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A10_3 b₁
    obtain ⟨e1, _, _, e4, e5, _, _, e8⟩ := (changeBasis_eq_iff g (A10_3 b₁) (A10_3 b₁')).mp hg
    rw [A10_3_def, A10_3_def] at e1 e4 e5 e8
    dsimp only at e1 e4 e5 e8
    have hq10 := qForm_changeBasis hl1 hl2 hr1 hr2 g 1 0
    have hq01 := qForm_changeBasis hl1 hl2 hr1 hr2 g 0 1
    set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
    have hdet : p * s - q * r ≠ 0 := gl_det_ne_zero g
    have hpr : p * r = 0 := by
      rw [hg, qForm_A10_3, qForm_A10_3] at hq10
      exact (mul_eq_zero.mp (by linear_combination -hq10)).resolve_left hb₁_ne
    have hqs : q * s = 0 := by
      rw [hg, qForm_A10_3, qForm_A10_3] at hq01
      exact (mul_eq_zero.mp (by linear_combination -hq01)).resolve_left hb₁_ne
    rcases mul_eq_zero.mp hpr with hp0 | hr0
    · have hq_ne : q ≠ 0 := fun hq0 ↦ hdet (by rw [hp0, hq0]; ring)
      have hs0 : s = 0 := (mul_eq_zero.mp hqs).resolve_left hq_ne
      rw [hp0] at e1; rw [hs0] at e8
      have hqb1' : q * b₁' = r ^ 2 := by linear_combination e1
      have hr_eq : r = b₁ * q ^ 2 := by linear_combination e8
      refine ⟨q * b₁, mul_ne_zero hq_ne hb₁_ne, Or.inr ?_⟩
      apply mul_left_cancel₀ hq_ne; rw [hqb1', hr_eq]; field_simp [hb₁_ne]
    · have hs_ne : s ≠ 0 := fun hs0 ↦ hdet (by rw [hs0, hr0]; ring)
      have hq0 : q = 0 := (mul_eq_zero.mp hqs).resolve_right hs_ne
      rw [hr0] at e5; rw [hq0] at e4
      have hsb1' : s * b₁' = b₁ * p ^ 2 := by linear_combination e5
      have hp_eq : p = s ^ 2 := by linear_combination e4
      refine ⟨s, hs_ne, Or.inl ?_⟩
      apply mul_left_cancel₀ hs_ne; rw [hsb1', hp_eq]; ring
  · rintro ⟨a, ha, rfl | rfl⟩
    · refine ⟨gl2Mk (a ^ 2) 0 0 a
        (by rw [mul_zero, sub_zero]; exact mul_ne_zero (pow_ne_zero 2 ha) ha), ?_⟩
      rw [A10_3_def, A10_3_def, changeBasis_eq_iff]
      simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · have hdet : (0 : F) * 0 - (a / b₁) * (a ^ 2 / b₁) ≠ 0 := by
        rw [zero_mul, zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero ha hb₁_ne)
          (div_ne_zero (pow_ne_zero 2 ha) hb₁_ne))
      refine ⟨gl2Mk 0 (a / b₁) (a ^ 2 / b₁) 0 hdet, ?_⟩
      rw [A10_3_def, A10_3_def, changeBasis_eq_iff]
      simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | (field_simp [ha, hb₁_ne]; done) | (field_simp [ha, hb₁_ne]; ring)

/-- Intra-family orbit criterion for `A_{11,3}` (`\beta_1' = a^2 \beta_1`, `a \neq 0`). -/
theorem char3_orbit_A11 {b₁ b₁' : F} :
    (∃ g : GL (Fin 2) F, (A11_3 b₁).changeBasis g = A11_3 b₁') ↔
      ∃ a : F, a ≠ 0 ∧ b₁' = a ^ 2 * b₁ := by
  constructor
  · rintro ⟨g, hg⟩
    by_cases hb₁ : b₁ = 0
    · subst hb₁
      have hdv := detV2_changeBasis g (A11_3 0) 1 0
      rw [hg, detV2_A11_3, detV2_A11_3] at hdv
      have hb₁' : b₁' = 0 := (mul_eq_zero.mp (by linear_combination hdv)).resolve_right
        (gl_det_ne_zero g)
      exact ⟨1, one_ne_zero, by simp [hb₁']⟩
    · obtain ⟨e1, e2, _, e4, e5, e6, _, e8⟩ := (changeBasis_eq_iff g (A11_3 b₁) (A11_3 b₁')).mp hg
      rw [A11_3_def, A11_3_def] at e1 e2 e4 e5 e6 e8
      dsimp only at e1 e2 e4 e5 e6 e8
      have hdv01 := detV2_changeBasis g (A11_3 b₁) 0 1
      set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
      have hdet : p * s - q * r ≠ 0 := gl_det_ne_zero g
      have hq0 : q = 0 := by
        rw [hg, detV2_A11_3, detV2_A11_3] at hdv01
        by_contra hne
        exact pow_ne_zero 3 hne ((mul_eq_zero.mp (by linear_combination -hdv01)).resolve_left hb₁)
      have hp_ne : p ≠ 0 := fun hp0 ↦ hdet (by rw [hp0, hq0]; ring)
      have hs_ne : s ≠ 0 := fun hs0 ↦ hdet (by rw [hs0, hq0]; ring)
      rw [hq0] at e6 e8
      have hs1 : s = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination e8)).resolve_left hs_ne)
      have hr0 : r = 0 := by
        have h : 2 * r = 0 := by rw [hs1] at e6; linear_combination e6
        exact (mul_eq_zero.mp h).resolve_left two_ne_zero
      rw [hs1, hr0] at e5
      exact ⟨p, hp_ne, by linear_combination e5⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨gl2Mk a 0 0 1 (by simpa using ha), ?_⟩
    rw [A11_3_def, A11_3_def, changeBasis_eq_iff]
    simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end RemainingOrbits

section ExistenceAndClassification

variable {F : Type*} [Field F] [CharP F 3]

omit [CharP F 3] in
private theorem exists_normalForm_traceDet_ne_zero {A : StructMatrix F} (hdet : A.traceDet ≠ 0) :
    ∃ B : StructMatrix F, IsChar3NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  obtain ⟨g, hr1, hr2, hl1, hl2⟩ := exists_rightTrace_1_0_leftTrace_0_1 hdet
  set B := A.changeBasis g
  rw [rightTrace₁_def] at hr1
  rw [rightTrace₂_def] at hr2
  rw [leftTrace₁_def] at hl1
  rw [leftTrace₂_def] at hl2
  have hB : B = A1_3 B.α₁ B.α₂ B.α₄ B.β₁ := by
    rw [A1_3_def]
    ext <;> dsimp only
    · linear_combination hl2 - hr2
    · linear_combination hl1
    · linear_combination hr1
    · linear_combination hr2
  refine ⟨B, ?_, g, rfl⟩
  rw [isChar3NormalForm_iff]
  exact ⟨.a1, (inChar3Family_a1 B).mpr ⟨B.α₁, B.α₂, B.α₄, B.β₁, hB⟩⟩

omit [CharP F 3] in
private theorem exists_normalForm_rank1L_reduced (a₁ a₄ b₁ b₂ : F) :
    ∃ B : StructMatrix F, IsChar3NormalForm B ∧
      ∃ h : GL (Fin 2) F,
        (⟨a₁, 0, 0, a₄, b₁, b₂, 1 - a₁, 0⟩ : StructMatrix F).changeBasis h = B := by
  by_cases ha₄ : a₄ ≠ 0
  · by_cases hb₁ : b₁ = 0
    · subst hb₁
      refine ⟨A3_3 a₁ a₄ b₂, ?_, 1, ?_⟩
      · rw [isChar3NormalForm_iff]
        exact ⟨.a3, (inChar3Family_a3 _).mpr ⟨a₁, a₄, b₂, rfl⟩⟩
      · rw [changeBasis_one, A3_3_def]
    · refine ⟨A2_3 a₁ (b₁ ^ 2 * a₄) b₂, ?_, gLower 0 b₁ hb₁, ?_⟩
      · rw [isChar3NormalForm_iff]
        exact ⟨.a2, (inChar3Family_a2 _).mpr
          ⟨a₁, b₁ ^ 2 * a₄, b₂, mul_ne_zero (pow_ne_zero 2 hb₁) ha₄, rfl⟩⟩
      · rw [changeBasis_gLower, A2_3_def]
        ext <;> dsimp only <;> simp [hb₁]
  · have ha₄0 : a₄ = 0 := not_ne_iff.mp ha₄
    subst ha₄0
    by_cases hlin : b₂ + 1 - 2 * a₁ ≠ 0
    · set c := -b₁ / (b₂ + 1 - 2 * a₁)
      refine ⟨A3_3 a₁ 0 b₂, ?_, gLower c 1 one_ne_zero, ?_⟩
      · rw [isChar3NormalForm_iff]
        exact ⟨.a3, (inChar3Family_a3 _).mpr ⟨a₁, 0, b₂, rfl⟩⟩
      · rw [changeBasis_gLower, A3_3_def]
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
        refine ⟨A3_3 a₁ 0 (2 * a₁ - 1), ?_, 1, ?_⟩
        · rw [isChar3NormalForm_iff]
          exact ⟨.a3, (inChar3Family_a3 _).mpr ⟨a₁, 0, 2 * a₁ - 1, rfl⟩⟩
        · rw [changeBasis_one, A3_3_def]
      · refine ⟨A5_3 a₁, ?_, gLower 0 b₁ hb₁, ?_⟩
        · rw [isChar3NormalForm_iff]
          exact ⟨.a5, (inChar3Family_a5 _).mpr ⟨a₁, rfl⟩⟩
        · rw [changeBasis_gLower, A5_3_def]
          ext <;> dsimp only <;> simp [hb₁]

private theorem exists_normalForm_rightTrace_ne_zero {A : StructMatrix F}
    (hdet : A.traceDet = 0) (hr : ¬ (A.rightTrace₁ = 0 ∧ A.rightTrace₂ = 0)) :
    ∃ B : StructMatrix F, IsChar3NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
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
  set a₁ := A₁.α₁; set a₄ := A₁.α₄; set b₁ := A₁.β₁; set b₂ := A₁.β₂; set b₄ := A₁.β₄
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
    obtain ⟨B, hB, g₃, hg₃⟩ := exists_normalForm_rank1L_reduced
      (a₁ + c * (-2 * b₄) + c ^ 2 * a₄) a₄
      (b₁ + c * (b₂ + 1 - a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * a₄))
      (b₂ + c * b₄ - c * (-b₄ + c * a₄))
    refine ⟨B, hB, g₁ * g₂ * g₃, ?_⟩
    rw [← changeBasis_mul, ← changeBasis_mul, hred, hg₃]
  · have ha₄0 : a₄ = 0 := not_ne_iff.mp ha₄
    rw [ha₄0] at hA₁
    by_cases hb₄ : b₄ ≠ 0
    · have h2 : (2 : F) ≠ 0 := two_ne_zero
      set c := a₁ / (2 * b₄)
      set d := -b₄⁻¹
      have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb₄)
      set g₂ := gLower c d hd
      set b₁' := (b₁ + c * (b₂ + 1 - a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * 0)) / d
      set b₂' := b₂ + c * b₄ - c * (-b₄ + c * 0)
      refine ⟨A4_3 b₁' b₂', ?_, g₁ * g₂, ?_⟩
      · rw [isChar3NormalForm_iff]
        exact ⟨.a4, (inChar3Family_a4 _).mpr ⟨b₁', b₂', rfl⟩⟩
      · rw [← changeBasis_mul]
        change A₁.changeBasis g₂ = A4_3 b₁' b₂'
        rw [hA₁, changeBasis_gLower, A4_3_def]
        ext <;> dsimp only [b₁', b₂', c, d] <;>
          first | (field_simp [h2, hb₄]; done) | (field_simp [h2, hb₄]; ring)
    · have hb₄0 : b₄ = 0 := not_ne_iff.mp hb₄
      rw [hb₄0, neg_zero] at hA₁
      obtain ⟨B, hB, g₂, hg₂⟩ := exists_normalForm_rank1L_reduced a₁ 0 b₁ b₂
      refine ⟨B, hB, g₁ * g₂, ?_⟩
      rw [← changeBasis_mul]
      change A₁.changeBasis g₂ = B
      rw [hA₁, hg₂]

private theorem exists_normalForm_rank1R_reduced (a₁ a₄ b₁ : F) :
    ∃ B : StructMatrix F, IsChar3NormalForm B ∧
      ∃ h : GL (Fin 2) F,
        (⟨a₁, 0, 0, a₄, b₁, 1 - a₁, -a₁, 0⟩ : StructMatrix F).changeBasis h = B := by
  by_cases ha₄ : a₄ ≠ 0
  · by_cases hb₁ : b₁ = 0
    · subst hb₁
      refine ⟨A7_3 a₁ a₄, ?_, 1, ?_⟩
      · rw [isChar3NormalForm_iff]
        exact ⟨.a7, (inChar3Family_a7 _).mpr ⟨a₁, a₄, rfl⟩⟩
      · rw [changeBasis_one, A7_3_def]
    · refine ⟨A6_3 a₁ (b₁ ^ 2 * a₄), ?_, gLower 0 b₁ hb₁, ?_⟩
      · rw [isChar3NormalForm_iff]
        exact ⟨.a6, (inChar3Family_a6 _).mpr
          ⟨a₁, b₁ ^ 2 * a₄, mul_ne_zero (pow_ne_zero 2 hb₁) ha₄, rfl⟩⟩
      · rw [changeBasis_gLower, A6_3_def]
        ext <;> dsimp only <;> simp [hb₁]
  · have ha₄0 : a₄ = 0 := not_ne_iff.mp ha₄
    subst ha₄0
    have h3 := three_eq_zero (F := F)
    refine ⟨A7_3 a₁ 0, ?_, gLower (-b₁) 1 one_ne_zero, ?_⟩
    · rw [isChar3NormalForm_iff]
      exact ⟨.a7, (inChar3Family_a7 _).mpr ⟨a₁, 0, rfl⟩⟩
    · rw [changeBasis_gLower, A7_3_def]
      ext <;> dsimp only
      · ring
      · ring
      · ring
      · ring
      · rw [div_one]; linear_combination a₁ * b₁ * h3
      · ring
      · ring
      · ring

private theorem exists_normalForm_rightTrace_zero_leftTrace_ne_zero {A : StructMatrix F}
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0)
    (hl : ¬ (A.leftTrace₁ = 0 ∧ A.leftTrace₂ = 0)) :
    ∃ B : StructMatrix F, IsChar3NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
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
  set a₁ := A₁.α₁; set a₄ := A₁.α₄; set b₁ := A₁.β₁; set b₄ := A₁.β₄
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
    obtain ⟨B, hB, g₃, hg₃⟩ := exists_normalForm_rank1R_reduced
      (a₁ + c * (-2 * b₄) + c ^ 2 * a₄) a₄
      (b₁ + c * (1 - 2 * a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * a₄))
    refine ⟨B, hB, g₁ * g₂ * g₃, ?_⟩
    rw [← changeBasis_mul, ← changeBasis_mul, hred, hg₃]
  · have ha₄0 : a₄ = 0 := not_ne_iff.mp ha₄
    rw [ha₄0] at hA₁
    by_cases hb₄ : b₄ ≠ 0
    · have h2 : (2 : F) ≠ 0 := two_ne_zero
      set c := a₁ / (2 * b₄)
      set d := -b₄⁻¹
      have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb₄)
      set g₂ := gLower c d hd
      set b₁' := (b₁ + c * (1 - 2 * a₁) + c ^ 2 * b₄ - c * (a₁ + c * (-2 * b₄) + c ^ 2 * 0)) / d
      refine ⟨A8_3 b₁', ?_, g₁ * g₂, ?_⟩
      · rw [isChar3NormalForm_iff]
        exact ⟨.a8, (inChar3Family_a8 _).mpr ⟨b₁', rfl⟩⟩
      · rw [← changeBasis_mul]
        change A₁.changeBasis g₂ = A8_3 b₁'
        rw [hA₁, changeBasis_gLower, A8_3_def]
        ext <;> dsimp only [b₁', c, d] <;>
          first | (field_simp [h2, hb₄]; done) | (field_simp [h2, hb₄]; ring)
    · have hb₄0 : b₄ = 0 := not_ne_iff.mp hb₄
      rw [hb₄0, neg_zero] at hA₁
      obtain ⟨B, hB, g₂, hg₂⟩ := exists_normalForm_rank1R_reduced a₁ 0 b₁
      refine ⟨B, hB, g₁ * g₂, ?_⟩
      rw [← changeBasis_mul]
      change A₁.changeBasis g₂ = B
      rw [hA₁, hg₂]

private theorem char3_cube_diff_factor (b₁ t : F) :
    b₁ * (1 - t) ^ 3 - (b₁ * t ^ 2 - 1) ^ 3 =
      -(b₁ * t ^ 3 - 1) * (b₁ ^ 2 * t ^ 3 + b₁ - 2) := by
  have h3 := three_eq_zero (F := F)
  linear_combination (b₁ * t ^ 2 - b₁ * t + b₁ ^ 2 * t ^ 4 - b₁ * t ^ 2 + 1 - b₁ * t ^ 3) * h3

private theorem exists_basis_v_vsq_a4_ne_zero {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (hDet : NoNontrivDetV2 M) (v : M.Alg) (hxy : v.fst ≠ 0 ∨ v.snd ≠ 0) :
    ∃ g : GL (Fin 2) F, ∃ a₄' : F, a₄' ≠ 0 ∧
      M.changeBasis g = ⟨0, qForm M v.fst v.snd, qForm M v.fst v.snd, a₄',
        1, 0, 0, -qForm M v.fst v.snd⟩ := by
  have hv_det : detV2 M v.fst v.snd ≠ 0 := (noNontrivDetV2_iff _).mp hDet v.fst v.snd hxy
  set w := v * v
  have hdet' : v.fst * w.snd - w.fst * v.snd ≠ 0 := by
    rw [mul_comm w.fst v.snd]
    change v.fst * (v * v).snd - v.snd * (v * v).fst ≠ 0
    rw [← detV2_eq_alg]
    exact hv_det
  set g := gl2Mk v.fst w.fst v.snd w.snd hdet'
  refine ⟨g, (M.changeBasis g).α₄, ?_, changeBasis_of_basis_v_vsq hl1 hl2 hr1 hr2 v hv_det⟩
  have hno : NoNontrivDetV2 (M.changeBasis g) := (noNontrivDetV2_changeBasis g M).mpr hDet
  have h01 := (noNontrivDetV2_iff _).mp hno 0 1 (Or.inr one_ne_zero)
  obtain ⟨hl1g, hl2g, hr1g, hr2g⟩ :=
    (M.traces_eq_zero_iff_of_changeBasis g).mpr ⟨hl1, hl2, hr1, hr2⟩
  rw [detV2_char3_of_tr_zero hl1g hl2g hr1g hr2g] at h01
  intro ha₄0
  rw [ha₄0] at h01
  apply h01
  ring

private theorem exists_normalForm_rank0_noDetV2 {A : StructMatrix F}
    (hl1 : A.leftTrace₁ = 0) (hl2 : A.leftTrace₂ = 0)
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0)
    (hDet : NoNontrivDetV2 A) :
    ∃ B : StructMatrix F, IsChar3NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  by_cases hQ : NoNontrivQForm A
  · let v : A.Alg := ⟨1, 0⟩
    obtain ⟨g₁, a₄', ha₄', hB1⟩ :=
      exists_basis_v_vsq_a4_ne_zero hl1 hl2 hr1 hr2 hDet v (Or.inl one_ne_zero)
    set q := qForm A v.fst v.snd
    have hq : q ≠ 0 := (noNontrivQForm_iff _).mp hQ 1 0 (Or.inl one_ne_zero)
    have hd : (a₄' / q ^ 2) * q⁻¹ - (0 : F) * 0 ≠ 0 := by
      rw [mul_zero, sub_zero]
      exact mul_ne_zero (div_ne_zero ha₄' (pow_ne_zero 2 hq)) (inv_ne_zero hq)
    set g₂ := gl2Mk (a₄' / q ^ 2) 0 0 q⁻¹ hd
    set b₁' := a₄' ^ 2 / q ^ 3
    have hact : A.changeBasis (g₁ * g₂) = A9_3 b₁' := by
      rw [← changeBasis_mul, hB1, changeBasis_scale_A10_form q a₄' hq ha₄', A9_3_def]
    have hDet2 : NoNontrivDetV2 (A9_3 b₁') := by
      rw [← hact, noNontrivDetV2_changeBasis]; exact hDet
    have hQ2 : NoNontrivQForm (A9_3 b₁') := by
      rw [← hact, noNontrivQForm_changeBasis hl1 hl2 hr1 hr2]; exact hQ
    have hCond : A9_3Cond b₁' := by
      rw [a9_3Cond_iff]; intro t
      have hf1 : b₁' - t ^ 3 ≠ 0 := by
        have h := (noNontrivDetV2_iff _).mp hDet2 1 t (Or.inl one_ne_zero)
        rw [detV2_A9_3] at h; simpa using h
      have hf2 : b₁' * t ^ 2 + b₁' * t + 1 ≠ 0 := by
        have h := (noNontrivQForm_iff _).mp hQ2 t 1 (Or.inr one_ne_zero)
        rw [qForm_A9_3] at h; simpa using h
      have hf3 : b₁' ^ 2 * t ^ 3 + b₁' - 2 ≠ 0 := by
        intro h0
        have hne : 1 - t ≠ 0 ∨ b₁' * t ^ 2 - 1 ≠ 0 := by
          by_contra! hall
          have ht1 : t = 1 := by linear_combination -hall.1
          have hb1 : b₁' = 1 := by rw [ht1] at hall; linear_combination hall.2
          have h := (noNontrivDetV2_iff _).mp hDet2 1 1 (Or.inl one_ne_zero)
          rw [detV2_A9_3, hb1] at h; exact h (by ring)
        have hdv := (noNontrivDetV2_iff _).mp hDet2 (1 - t) (b₁' * t ^ 2 - 1) hne
        rw [detV2_A9_3, char3_cube_diff_factor, h0, mul_zero] at hdv; exact hdv rfl
      exact mul_ne_zero (mul_ne_zero hf1 hf2) hf3
    exact ⟨A9_3 b₁', (isChar3NormalForm_iff _).mpr ⟨.a9, (inChar3Family_a9 _).mpr ⟨_, hCond, rfl⟩⟩,
      g₁ * g₂, hact⟩
  · rw [noNontrivQForm_iff] at hQ; push Not at hQ; rcases hQ with ⟨x, y, hxy, hq0⟩
    let v : A.Alg := ⟨x, y⟩
    obtain ⟨g₁, a₄', ha₄', hB1⟩ := exists_basis_v_vsq_a4_ne_zero hl1 hl2 hr1 hr2 hDet v hxy
    have hB1' : A.changeBasis g₁ = ⟨0, 0, 0, a₄', 1, 0, 0, 0⟩ := by
      have hq' : qForm A v.fst v.snd = 0 := hq0
      simpa [hq'] using hB1
    have hd : a₄' * (1 : F) - 0 * 0 ≠ 0 := by simpa using ha₄'
    set g₂ := gl2Mk a₄' 0 0 1 hd
    have hact : A.changeBasis (g₁ * g₂) = A10_3 (a₄' ^ 2) := by
      rw [← changeBasis_mul, hB1', changeBasis_scale_A11_form a₄' ha₄', A10_3_def]
    have hDet2 : NoNontrivDetV2 (A10_3 (a₄' ^ 2)) := by
      rw [← hact, noNontrivDetV2_changeBasis]; exact hDet
    have hCond : A10_3Cond (a₄' ^ 2) := by
      rw [a10_3Cond_iff]; refine ⟨pow_ne_zero 2 ha₄', fun t ↦ ?_⟩
      have h := (noNontrivDetV2_iff _).mp hDet2 1 t (Or.inl one_ne_zero)
      rw [detV2_A10_3] at h; simpa using h
    exact ⟨A10_3 (a₄' ^ 2),
      (isChar3NormalForm_iff _).mpr ⟨.a10, (inChar3Family_a10 _).mpr ⟨_, hCond, rfl⟩⟩,
      g₁ * g₂, hact⟩

private theorem exists_normalForm_rank0_hasDetV2 {A : StructMatrix F}
    (hA : A ≠ StructMatrix.zero F)
    (hl1 : A.leftTrace₁ = 0) (hl2 : A.leftTrace₂ = 0)
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0)
    (hDet : ¬ NoNontrivDetV2 A) :
    ∃ B : StructMatrix F, IsChar3NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  rw [noNontrivDetV2_iff] at hDet; push Not at hDet; rcases hDet with ⟨x, y, hxy, hdet0⟩
  obtain ⟨g₀, hg00, hg10⟩ := exists_gl_col0_eq hxy
  set B := A.changeBasis g₀
  obtain ⟨hl1B, hl2B, hr1B, hr2B⟩ :=
    (A.traces_eq_zero_iff_of_changeBasis g₀).mpr ⟨hl1, hl2, hr1, hr2⟩
  have hBne : B ≠ StructMatrix.zero F := (changeBasis_ne_zero_iff g₀ A).mpr hA
  have hB10 : B.β₁ = 0 := by
    have h := detV2_changeBasis g₀ A 1 0
    have hdetg₀ := gl_det_ne_zero g₀
    rw [hg00, hg10] at hdetg₀
    rw [detV2_char3_of_tr_zero hl1B hl2B hr1B hr2B, hg00, hg10] at h
    exact (mul_eq_zero.mp (by simpa [hdet0] using h)).resolve_right hdetg₀
  obtain ⟨hβ₂, hα₃, hβ₃, hα₂⟩ := traceless_entries hl1B hl2B hr1B hr2B
  set a₁ := B.α₁; set a₄ := B.α₄; set b₄ := B.β₄
  have hB_eq : B = ⟨a₁, -b₄, -b₄, a₄, 0, -a₁, -a₁, b₄⟩ :=
    StructMatrix.ext rfl hα₂ hα₃ rfl hB10 hβ₂ hβ₃ rfl
  have h3 := three_eq_zero (F := F)
  by_cases ha₄ : a₄ = 0
  · by_cases hb₄ : b₄ ≠ 0
    · set c := a₁ / (2 * b₄); set d := -b₄⁻¹
      have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb₄)
      refine ⟨A11_3 0, (isChar3NormalForm_iff _).mpr ⟨.a11, (inChar3Family_a11 _).mpr ⟨0, rfl⟩⟩,
        g₀ * gLower c d hd, ?_⟩
      rw [← changeBasis_mul]; change B.changeBasis (gLower c d hd) = A11_3 0
      rw [hB_eq, ha₄, changeBasis_gLower, A11_3_def]
      have hnum : (0 + c * (-a₁ + -a₁) + c ^ 2 * b₄ -
          c * (a₁ + c * (-b₄ + -b₄) + c ^ 2 * 0)) / d = 0 := by
        apply div_eq_zero_iff.mpr; left; linear_combination (-c * a₁ + c ^ 2 * b₄) * h3
      ext <;> dsimp only [c, d] <;> try rw [hnum]
      all_goals first | (field_simp [two_ne_zero (F := F), hb₄]; done) |
        (field_simp [two_ne_zero (F := F), hb₄]; ring)
    · push Not at hb₄
      have ha₁ : a₁ ≠ 0 := by
        intro ha₁; apply hBne
        rw [structMatrix_eq_zero_iff, hB_eq, ha₄, hb₄, ha₁, neg_zero]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hdet1 : (0 : F) * 0 - (-a₁⁻¹) * 1 ≠ 0 := by simpa using inv_ne_zero ha₁
      set g₁ := gl2Mk (0 : F) (-a₁⁻¹) 1 0 hdet1
      refine ⟨A11_3 0, (isChar3NormalForm_iff _).mpr ⟨.a11, (inChar3Family_a11 _).mpr ⟨0, rfl⟩⟩,
        g₀ * g₁, ?_⟩
      rw [← changeBasis_mul]; change B.changeBasis g₁ = A11_3 0
      rw [hB_eq, ha₄, hb₄, A11_3_def, changeBasis_eq_iff]
      simp only [g₁, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | (field_simp [ha₁]; done) | (field_simp [ha₁]; ring)
  · have hdet_swap : (0 : F) * 0 - 1 * 1 ≠ 0 := by simp
    set g_swap := gl2Mk (0 : F) 1 1 0 hdet_swap
    have hB1 : B.changeBasis g_swap = ⟨b₄, -a₁, -a₁, 0, a₄, -b₄, -b₄, a₁⟩ := by
      rw [hB_eq, changeBasis_eq_iff]
      simp only [g_swap, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    by_cases ha₁ : a₁ ≠ 0
    · set c := b₄ / (2 * a₁); set d := -a₁⁻¹
      have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha₁)
      refine ⟨A11_3 (-a₄ * a₁),
        (isChar3NormalForm_iff _).mpr ⟨.a11, (inChar3Family_a11 _).mpr ⟨_, rfl⟩⟩,
        g₀ * (g_swap * gLower c d hd), ?_⟩
      rw [← changeBasis_mul, ← changeBasis_mul]
      change (B.changeBasis g_swap).changeBasis (gLower c d hd) = A11_3 (-a₄ * a₁)
      rw [hB1, changeBasis_gLower, A11_3_def]
      have hnum : a₄ + c * (-b₄ + -b₄) + c ^ 2 * a₁ - c * (b₄ + c * (-a₁ + -a₁) + c ^ 2 * 0) =
          a₄ := by linear_combination (-c * b₄ + c ^ 2 * a₁) * h3
      ext <;> dsimp only [c, d]
      · field_simp [two_ne_zero (F := F), ha₁]; ring
      · field_simp [two_ne_zero (F := F), ha₁]; ring
      · field_simp [two_ne_zero (F := F), ha₁]; ring
      · ring
      · rw [hnum]; field_simp [ha₁]
      · field_simp [two_ne_zero (F := F), ha₁]; ring
      · field_simp [two_ne_zero (F := F), ha₁]; ring
      · field_simp [ha₁]; ring
    · push Not at ha₁
      by_cases hb₄ : b₄ ≠ 0
      · have hdet2 : b₄⁻¹ * (a₄ / b₄ ^ 2) - (0 : F) * 0 ≠ 0 := by
          simpa using mul_ne_zero (inv_ne_zero hb₄) (div_ne_zero ha₄ (pow_ne_zero 2 hb₄))
        set g₂ := gl2Mk b₄⁻¹ 0 0 (a₄ / b₄ ^ 2) hdet2
        refine ⟨A12_3, (isChar3NormalForm_iff _).mpr ⟨.a12, (inChar3Family_a12 _).mpr rfl⟩,
          g₀ * (g_swap * g₂), ?_⟩
        rw [← changeBasis_mul, ← changeBasis_mul]
        change (B.changeBasis g_swap).changeBasis g₂ = A12_3
        rw [hB1, ha₁, A12_3_def, changeBasis_eq_iff]
        simp only [g₂, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | (field_simp [hb₄, ha₄]; done) | (field_simp [hb₄, ha₄]; ring)
      · push Not at hb₄
        refine ⟨A13_3, (isChar3NormalForm_iff _).mpr ⟨.a13, (inChar3Family_a13 _).mpr rfl⟩,
          g₀ * (g_swap * gLower 0 a₄ ha₄), ?_⟩
        rw [← changeBasis_mul, ← changeBasis_mul]
        change (B.changeBasis g_swap).changeBasis (gLower 0 a₄ ha₄) = A13_3
        rw [hB1, ha₁, hb₄, changeBasis_gLower, A13_3_def]
        ext <;> dsimp only <;> field_simp [ha₄] <;> ring

/-- Every nonzero `A : StructMatrix F` over a field `F` of characteristic 3 is
`GL (Fin 2) F`-equivalent to a canonical normal form of `Theorem \ref{Char3}`. -/
theorem char3_exists_normalForm (A : StructMatrix F) (hA : A ≠ StructMatrix.zero F) :
    ∃ B : StructMatrix F, IsChar3NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  by_cases hdet : A.traceDet ≠ 0
  · exact exists_normalForm_traceDet_ne_zero hdet
  · have hdet0 : A.traceDet = 0 := not_ne_iff.mp hdet
    by_cases hr : A.rightTrace₁ = 0 ∧ A.rightTrace₂ = 0
    · by_cases hl : A.leftTrace₁ = 0 ∧ A.leftTrace₂ = 0
      · by_cases hDet : NoNontrivDetV2 A
        · exact exists_normalForm_rank0_noDetV2 hl.1 hl.2 hr.1 hr.2 hDet
        · exact exists_normalForm_rank0_hasDetV2 hA hl.1 hl.2 hr.1 hr.2 hDet
      · exact exists_normalForm_rightTrace_zero_leftTrace_ne_zero hr.1 hr.2 hl
    · exact exists_normalForm_rightTrace_ne_zero hdet0 hr

/-- Coordinate-free classification (`Theorem \ref{Char3}`, `main.tex:471–556`): every non-trivial
two-dimensional `F`-algebra over a field `F` of characteristic 3 is isomorphic to an algebra from
a unique normal-form family `t : Char3Tag`. -/
theorem char3_classification (V : Type*) [NonUnitalNonAssocRing V] [Module F V]
    [IsScalarTower F V V] [SMulCommClass F V V]
    (hdim : Module.finrank F V = 2) (hnt : ∃ x y : V, x * y ≠ 0) :
    ∃! t : Char3Tag, ∃ B : StructMatrix F, InChar3Family t B ∧ Nonempty (V ≃ₙₐ[F] B.Alg) := by
  obtain ⟨A, ⟨eVA⟩⟩ := TwoDimAlgebra.exists_algEquiv_structMatrix (F := F) (A := V) hdim
  have hA : A ≠ StructMatrix.zero F := by
    rw [← structMatrix_isNonZeroMul_iff_ne_zero]
    exact (NonAssocAlgebra.isNonZeroMul_congr eVA).mp ((NonAssocAlgebra.isNonZeroMul_iff V).mpr hnt)
  obtain ⟨B, hB, g, hg⟩ := char3_exists_normalForm A hA
  obtain ⟨t, ht⟩ := (isChar3NormalForm_iff B).mp hB
  obtain ⟨eAB⟩ := (A.nonempty_algEquiv_iff_exists_changeBasis B).mpr ⟨g, hg⟩
  refine ⟨t, ⟨B, ht, ⟨eVA.trans eAB⟩⟩, ?_⟩
  rintro t' ⟨B', ht', ⟨eVB'⟩⟩
  obtain ⟨g', hg'⟩ :=
    (B.nonempty_algEquiv_iff_exists_changeBasis B').mp ⟨(eVA.trans eAB).symm.trans eVB'⟩
  exact (char3_tag_unique ht ht' hg').symm

end ExistenceAndClassification

end Papers.arxiv_2307_09927
