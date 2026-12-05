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
public import Papers.arxiv_2307_09927.Defs
public import Papers.arxiv_2307_09927.TraceInvariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniqueness and Trace-Stratum Orbits for Characteristic 3

This module establishes pairwise disjointness across the 13 normal-form families of
`Theorem \ref{Char3}` (`main.tex`, lines 471–556) and exact
`GL (Fin 2) F` orbit equivalence criteria for `A6_3`..`A8_3`, `A12_3`, and `A13_3` over any
field `F` with `[CharP F 3]`, unconditionally under standard Lean axioms.

## Main declarations

- `char3_orbit_A6`..`char3_orbit_A8`, `char3_orbit_A12`, `char3_orbit_A13`: exact intra-family
  orbit criteria and parameter rigidity for `Theorem \ref{Char3}`.
- `char3_tag_unique`: pairwise disjointness of `InChar3Family t` across `t : Char3Tag`.
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section GeneralHelpers

variable {F : Type*} [Field F]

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

private theorem changeBasis_symm {M N : StructMatrix F} {g : GL (Fin 2) F}
    (hg : M.changeBasis g = N) : N.changeBasis g⁻¹ = M := by
  rw [← hg, changeBasis_mul, mul_inv_cancel, changeBasis_one]

private def DetV2Zero (M : StructMatrix F) : Prop :=
  ∀ x y : F, detV2 M x y = 0

private theorem detV2Zero_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    DetV2Zero (M.changeBasis g) ↔ DetV2Zero M := by
  have fwd (h : GL (Fin 2) F) (N : StructMatrix F) (hn : DetV2Zero N) :
      DetV2Zero (N.changeBasis h) := by
    intro x y
    have hmul := detV2_changeBasis h N x y
    rw [hn] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (gl_det_ne_zero h)
  constructor
  · intro hg
    have h1 := fwd g⁻¹ (M.changeBasis g) hg
    rwa [changeBasis_mul, mul_inv_cancel, changeBasis_one] at h1
  · exact fwd g M

private theorem rightTrace₁_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).rightTrace₁ = 1 := by
  rw [rightTrace₁_def, A1_3_def]; dsimp only; ring

private theorem rightTrace₂_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).rightTrace₂ = 0 := by
  rw [rightTrace₂_def, A1_3_def]; dsimp only; ring

private theorem leftTrace₁_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).leftTrace₁ = 0 := by
  rw [leftTrace₁_def, A1_3_def]; dsimp only; ring

private theorem leftTrace₂_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).leftTrace₂ = 1 := by
  rw [leftTrace₂_def, A1_3_def]; dsimp only; ring

private theorem traceDet_A1_3 (a₁ a₂ a₄ b₁ : F) : (A1_3 a₁ a₂ a₄ b₁).traceDet = -1 := by
  rw [traceDet_def, leftTrace₁_A1_3, leftTrace₂_A1_3, rightTrace₁_A1_3, rightTrace₂_A1_3]
  ring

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

private theorem traceDet_A2_3 (a₁ a₄ b₂ : F) : (A2_3 a₁ a₄ b₂).traceDet = 0 := by
  rw [traceDet_def, leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A2_3_def]
  dsimp only; ring

private theorem traceDet_A3_3 (a₁ a₄ b₂ : F) : (A3_3 a₁ a₄ b₂).traceDet = 0 := by
  rw [traceDet_def, leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A3_3_def]
  dsimp only; ring

private theorem traceDet_A4_3 (b₁ b₂ : F) : (A4_3 b₁ b₂).traceDet = 0 := by
  rw [traceDet_def, leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A4_3_def]
  dsimp only; ring

private theorem traceDet_A5_3 (a₁ : F) : (A5_3 a₁).traceDet = 0 := by
  rw [traceDet_def, leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A5_3_def]
  dsimp only; ring

private theorem rightTrace_A6_3 (a₁ a₄ : F) :
    (A6_3 a₁ a₄).rightTrace₁ = 0 ∧ (A6_3 a₁ a₄).rightTrace₂ = 0 := by
  rw [rightTrace₁_def, rightTrace₂_def, A6_3_def]; dsimp only; exact ⟨by ring, by ring⟩

private theorem leftTrace₁_A6_3 (a₁ a₄ : F) : (A6_3 a₁ a₄).leftTrace₁ = 1 := by
  rw [leftTrace₁_def, A6_3_def]; dsimp only; ring

private theorem leftTrace₂_A6_3 (a₁ a₄ : F) : (A6_3 a₁ a₄).leftTrace₂ = 0 := by
  rw [leftTrace₂_def, A6_3_def]; dsimp only; ring

private theorem rightTrace_A7_3 (a₁ a₄ : F) :
    (A7_3 a₁ a₄).rightTrace₁ = 0 ∧ (A7_3 a₁ a₄).rightTrace₂ = 0 := by
  rw [rightTrace₁_def, rightTrace₂_def, A7_3_def]; dsimp only; exact ⟨by ring, by ring⟩

private theorem leftTrace₁_A7_3 (a₁ a₄ : F) : (A7_3 a₁ a₄).leftTrace₁ = 1 := by
  rw [leftTrace₁_def, A7_3_def]; dsimp only; ring

private theorem leftTrace₂_A7_3 (a₁ a₄ : F) : (A7_3 a₁ a₄).leftTrace₂ = 0 := by
  rw [leftTrace₂_def, A7_3_def]; dsimp only; ring

private theorem rightTrace_A8_3 (b₁ : F) :
    (A8_3 b₁).rightTrace₁ = 0 ∧ (A8_3 b₁).rightTrace₂ = 0 := by
  rw [rightTrace₁_def, rightTrace₂_def, A8_3_def]; dsimp only; exact ⟨by ring, by ring⟩

private theorem leftTrace₁_A8_3 (b₁ : F) : (A8_3 b₁).leftTrace₁ = 1 := by
  rw [leftTrace₁_def, A8_3_def]; dsimp only; ring

private theorem leftTrace₂_A8_3 (b₁ : F) : (A8_3 b₁).leftTrace₂ = 0 := by
  rw [leftTrace₂_def, A8_3_def]; dsimp only; ring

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

private theorem traces_A12_3 :
    (A12_3 : StructMatrix F).leftTrace₁ = 0 ∧ (A12_3 : StructMatrix F).leftTrace₂ = 0 ∧
      (A12_3 : StructMatrix F).rightTrace₁ = 0 ∧ (A12_3 : StructMatrix F).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A12_3_def]
  dsimp only; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem traces_A13_3 :
    (A13_3 : StructMatrix F).leftTrace₁ = 0 ∧ (A13_3 : StructMatrix F).leftTrace₂ = 0 ∧
      (A13_3 : StructMatrix F).rightTrace₁ = 0 ∧ (A13_3 : StructMatrix F).rightTrace₂ = 0 := by
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, A13_3_def]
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

private theorem changeBasis_gLower_A6_3 (a₁ a₄ c d : F) (hd : d ≠ 0) :
    (A6_3 a₁ a₄).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (c * a₄), d * (c * a₄), d ^ 2 * a₄,
        (1 + c * (1 - a₁ + -a₁) - c * (a₁ + c ^ 2 * a₄)) / d,
        1 - a₁ - c * (c * a₄), -a₁ - c * (c * a₄), -d * (c * a₄)⟩ := by
  rw [A6_3_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

private theorem changeBasis_gLower_A7_3 (a₁ a₄ c d : F) (hd : d ≠ 0) :
    (A7_3 a₁ a₄).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (c * a₄), d * (c * a₄), d ^ 2 * a₄,
        (c * (1 - a₁ + -a₁) - c * (a₁ + c ^ 2 * a₄)) / d,
        1 - a₁ - c * (c * a₄), -a₁ - c * (c * a₄), -d * (c * a₄)⟩ := by
  rw [A7_3_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

private theorem changeBasis_gLower_A8_3 (b₁ c d : F) (hd : d ≠ 0) :
    (A8_3 b₁).changeBasis (gLower c d hd) =
      ⟨2 * c, d, d, 0, (b₁ + c - c ^ 2 - c * (2 * c)) / d, 1 - 2 * c, -2 * c, -d⟩ := by
  rw [A8_3_def, changeBasis_gLower]
  ext <;> dsimp only <;> ring

private theorem a9_3Cond_factors {b₁ : F} (hb₁ : A9_3Cond b₁) (t : F) :
    (b₁ - t ^ 3 ≠ 0) ∧ (b₁ * t ^ 2 + b₁ * t + 1 ≠ 0) ∧ (b₁ ^ 2 * t ^ 3 + b₁ - 2 ≠ 0) := by
  have ht := (a9_3Cond_iff b₁).mp hb₁ t
  exact ⟨fun h ↦ ht (by rw [h, zero_mul, zero_mul]),
    fun h ↦ ht (by rw [h, mul_zero, zero_mul]), fun h ↦ ht (by rw [h, mul_zero])⟩

private theorem qForm_A9_3 (b₁ x y : F) :
    qForm (A9_3 b₁) x y = b₁ * x ^ 2 + b₁ * x * y + y ^ 2 := by
  rw [qForm_def, A9_3_def]; dsimp only; ring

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

private theorem not_noNontrivQForm_A10 (b₁ : F) : ¬ NoNontrivQForm (A10_3 b₁) := by
  rw [noNontrivQForm_iff]; intro h
  have h10 := h 1 0 (Or.inl one_ne_zero)
  rw [qForm_def, A10_3_def] at h10
  dsimp only at h10
  apply h10
  ring

private theorem not_hasAnnihilator_A11 (b₁ : F) : ¬ HasAnnihilator (A11_3 b₁) := by
  rw [hasAnnihilator_iff]; rintro ⟨v, hv, hall⟩
  have hve2 := hall (A11_3 b₁).e₂
  have hα₂ : (A11_3 b₁).α₂ = 1 := congrArg StructMatrix.α₂ (A11_3_def b₁)
  have hα₄ : (A11_3 b₁).α₄ = 0 := congrArg StructMatrix.α₄ (A11_3_def b₁)
  have hβ₂ : (A11_3 b₁).β₂ = 0 := congrArg StructMatrix.β₂ (A11_3_def b₁)
  have hβ₄ : (A11_3 b₁).β₄ = -1 := congrArg StructMatrix.β₄ (A11_3_def b₁)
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

private theorem not_hasAnnihilator_A12 : ¬ HasAnnihilator (A12_3 : StructMatrix F) := by
  rw [hasAnnihilator_iff]; rintro ⟨v, hv, hall⟩
  have hve1 := hall (A12_3 : StructMatrix F).e₁
  have hα₁ : (A12_3 : StructMatrix F).α₁ = 1 := congrArg StructMatrix.α₁ A12_3_def
  have hα₃ : (A12_3 : StructMatrix F).α₃ = 0 := congrArg StructMatrix.α₃ A12_3_def
  have hβ₁ : (A12_3 : StructMatrix F).β₁ = 1 := congrArg StructMatrix.β₁ A12_3_def
  have hβ₃ : (A12_3 : StructMatrix F).β₃ = -1 := congrArg StructMatrix.β₃ A12_3_def
  have hv0 : v.fst = 0 := by
    have c0 := congrArg Alg.fst hve1
    rw [mul_fst, e₁_fst, e₁_snd, zero_fst, hα₁, hα₃] at c0
    linear_combination c0
  have hv1 : v.snd = 0 := by
    have c1 := congrArg Alg.snd hve1
    rw [mul_snd, e₁_fst, e₁_snd, zero_snd, hβ₁, hβ₃, hv0] at c1
    linear_combination -c1
  apply hv
  ext
  · exact hv0
  · exact hv1

private theorem hasAnnihilator_A13 : HasAnnihilator (A13_3 : StructMatrix F) := by
  rw [hasAnnihilator_iff]
  refine ⟨(A13_3 : StructMatrix F).e₂, ?_, fun w ↦ ?_⟩
  · intro h0
    have h1 := congrArg Alg.snd h0
    rw [e₂_snd, zero_snd] at h1
    exact one_ne_zero h1
  · have hα₃ : (A13_3 : StructMatrix F).α₃ = 0 := congrArg StructMatrix.α₃ A13_3_def
    have hα₄ : (A13_3 : StructMatrix F).α₄ = 0 := congrArg StructMatrix.α₄ A13_3_def
    have hβ₃ : (A13_3 : StructMatrix F).β₃ = 0 := congrArg StructMatrix.β₃ A13_3_def
    have hβ₄ : (A13_3 : StructMatrix F).β₄ = 0 := congrArg StructMatrix.β₄ A13_3_def
    ext
    · rw [mul_fst, e₂_fst, e₂_snd, zero_fst, hα₃, hα₄]; ring
    · rw [mul_snd, e₂_fst, e₂_snd, zero_snd, hβ₃, hβ₄]; ring

private theorem not_changeBasis_A2_A3 {a₁ a₄ b₂ a₁' a₄' b₂' : F} (ha₄ : a₄ ≠ 0)
    (g : GL (Fin 2) F) (hg : (A2_3 a₁ a₄ b₂).changeBasis g = A3_3 a₁' a₄' b₂') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
    (rightTrace₁_A2_3 a₁ a₄ b₂) (rightTrace₂_A2_3 a₁ a₄ b₂)
    (rightTrace₁_A3_3 a₁' a₄' b₂') (rightTrace₂_A3_3 a₁' a₄' b₂') hg
  set c := g 1 0
  set d := g 1 1
  have hg' : (A2_3 a₁ a₄ b₂).changeBasis (gLower c d hd) = A3_3 a₁' a₄' b₂' := hg_eq ▸ hg
  have h01 := congrArg StructMatrix.α₂ hg'
  have h10 := congrArg StructMatrix.β₁ hg'
  rw [changeBasis_gLower_A2_3, A3_3_def] at h01 h10
  dsimp only at h01 h10
  have hc : c = 0 := by
    rcases mul_eq_zero.mp h01 with hd0 | hca
    · exact absurd hd0 hd
    · exact (mul_eq_zero.mp hca).resolve_right ha₄
  rw [hc] at h10
  have h1d : (1 : F) / d = 0 := by
    calc (1 : F) / d = (1 + 0 * (b₂ + (1 - a₁)) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
      _ = 0 := h10
  exact div_ne_zero one_ne_zero hd h1d

private theorem not_changeBasis_A2_A4 {a₁ a₄ b₂ b₁' b₂' : F} (ha₄ : a₄ ≠ 0)
    (g : GL (Fin 2) F) (hg : (A2_3 a₁ a₄ b₂).changeBasis g = A4_3 b₁' b₂') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
    (rightTrace₁_A2_3 a₁ a₄ b₂) (rightTrace₂_A2_3 a₁ a₄ b₂)
    (rightTrace₁_A4_3 b₁' b₂') (rightTrace₂_A4_3 b₁' b₂') hg
  have hg' : (A2_3 a₁ a₄ b₂).changeBasis (gLower (g 1 0) (g 1 1) hd) = A4_3 b₁' b₂' := hg_eq ▸ hg
  have h03 := congrArg StructMatrix.α₄ hg'
  rw [changeBasis_gLower_A2_3, A4_3_def] at h03
  dsimp only at h03
  exact mul_ne_zero (pow_ne_zero 2 hd) ha₄ h03

private theorem not_changeBasis_A2_A5 {a₁ a₄ b₂ a₁' : F} (ha₄ : a₄ ≠ 0)
    (g : GL (Fin 2) F) (hg : (A2_3 a₁ a₄ b₂).changeBasis g = A5_3 a₁') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
    (rightTrace₁_A2_3 a₁ a₄ b₂) (rightTrace₂_A2_3 a₁ a₄ b₂)
    (rightTrace₁_A5_3 a₁') (rightTrace₂_A5_3 a₁') hg
  have hg' : (A2_3 a₁ a₄ b₂).changeBasis (gLower (g 1 0) (g 1 1) hd) = A5_3 a₁' := hg_eq ▸ hg
  have h03 := congrArg StructMatrix.α₄ hg'
  rw [changeBasis_gLower_A2_3, A5_3_def] at h03
  dsimp only at h03
  exact mul_ne_zero (pow_ne_zero 2 hd) ha₄ h03

private theorem not_changeBasis_A3_A4 {a₁ a₄ b₂ b₁' b₂' : F}
    (g : GL (Fin 2) F) (hg : (A3_3 a₁ a₄ b₂).changeBasis g = A4_3 b₁' b₂') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
    (rightTrace₁_A3_3 a₁ a₄ b₂) (rightTrace₂_A3_3 a₁ a₄ b₂)
    (rightTrace₁_A4_3 b₁' b₂') (rightTrace₂_A4_3 b₁' b₂') hg
  have hg' : (A3_3 a₁ a₄ b₂).changeBasis (gLower (g 1 0) (g 1 1) hd) = A4_3 b₁' b₂' := hg_eq ▸ hg
  have h03 := congrArg StructMatrix.α₄ hg'
  have h01 := congrArg StructMatrix.α₂ hg'
  rw [changeBasis_gLower_A3_3, A4_3_def] at h03 h01
  dsimp only at h03 h01
  have ha₄ : a₄ = 0 := (mul_eq_zero.mp h03).resolve_left (pow_ne_zero 2 hd)
  subst ha₄
  exact one_ne_zero (by linear_combination -h01)

private theorem not_changeBasis_A3_A5 {a₁ a₄ b₂ a₁' : F}
    (g : GL (Fin 2) F) (hg : (A3_3 a₁ a₄ b₂).changeBasis g = A5_3 a₁') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
    (rightTrace₁_A3_3 a₁ a₄ b₂) (rightTrace₂_A3_3 a₁ a₄ b₂)
    (rightTrace₁_A5_3 a₁') (rightTrace₂_A5_3 a₁') hg
  set c := g 1 0
  set d := g 1 1
  have hg' : (A3_3 a₁ a₄ b₂).changeBasis (gLower c d hd) = A5_3 a₁' := hg_eq ▸ hg
  have h00 := congrArg StructMatrix.α₁ hg'
  have h03 := congrArg StructMatrix.α₄ hg'
  have h10 := congrArg StructMatrix.β₁ hg'
  have h11 := congrArg StructMatrix.β₂ hg'
  rw [changeBasis_gLower_A3_3, A5_3_def] at h00 h03 h10 h11
  dsimp only at h00 h03 h10 h11
  have ha₄ : a₄ = 0 := (mul_eq_zero.mp h03).resolve_left (pow_ne_zero 2 hd)
  subst ha₄
  have ha1 : a₁ = a₁' := by linear_combination h00
  have hb2 : b₂ = 2 * a₁' - 1 := by linear_combination h11
  rw [ha1, hb2] at h10
  have hnum : c * (2 * a₁' - 1 + (1 - a₁')) - c * (a₁' + c ^ 2 * 0) = 0 := by ring
  rw [hnum, zero_div] at h10
  exact one_ne_zero h10.symm

private theorem not_changeBasis_A4_A5 {b₁ b₂ a₁' : F}
    (g : GL (Fin 2) F) (hg : (A4_3 b₁ b₂).changeBasis g = A5_3 a₁') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_rightTrace_1_0
    (rightTrace₁_A4_3 b₁ b₂) (rightTrace₂_A4_3 b₁ b₂)
    (rightTrace₁_A5_3 a₁') (rightTrace₂_A5_3 a₁') hg
  have hg' : (A4_3 b₁ b₂).changeBasis (gLower (g 1 0) (g 1 1) hd) = A5_3 a₁' := hg_eq ▸ hg
  have h01 := congrArg StructMatrix.α₂ hg'
  rw [changeBasis_gLower_A4_3, A5_3_def] at h01
  dsimp only at h01
  exact hd h01

private theorem not_changeBasis_A6_A7 {a₁ a₄ a₁' a₄' : F} (ha₄ : a₄ ≠ 0)
    (g : GL (Fin 2) F) (hg : (A6_3 a₁ a₄).changeBasis g = A7_3 a₁' a₄') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
    (leftTrace₁_A6_3 a₁ a₄) (leftTrace₂_A6_3 a₁ a₄)
    (leftTrace₁_A7_3 a₁' a₄') (leftTrace₂_A7_3 a₁' a₄') hg
  set c := g 1 0
  set d := g 1 1
  have hg' : (A6_3 a₁ a₄).changeBasis (gLower c d hd) = A7_3 a₁' a₄' := hg_eq ▸ hg
  have h01 := congrArg StructMatrix.α₂ hg'
  have h10 := congrArg StructMatrix.β₁ hg'
  rw [changeBasis_gLower_A6_3, A7_3_def] at h01 h10
  dsimp only at h01 h10
  have hc : c = 0 := by
    rcases mul_eq_zero.mp h01 with hd0 | hca
    · exact absurd hd0 hd
    · exact (mul_eq_zero.mp hca).resolve_right ha₄
  rw [hc] at h10
  have h1d : (1 : F) / d = 0 := by
    calc (1 : F) / d = (1 + 0 * (1 - a₁ + -a₁) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
      _ = 0 := h10
  exact div_ne_zero one_ne_zero hd h1d

private theorem not_changeBasis_A6_A8 {a₁ a₄ b₁' : F} (ha₄ : a₄ ≠ 0)
    (g : GL (Fin 2) F) (hg : (A6_3 a₁ a₄).changeBasis g = A8_3 b₁') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
    (leftTrace₁_A6_3 a₁ a₄) (leftTrace₂_A6_3 a₁ a₄)
    (leftTrace₁_A8_3 b₁') (leftTrace₂_A8_3 b₁') hg
  have hg' : (A6_3 a₁ a₄).changeBasis (gLower (g 1 0) (g 1 1) hd) = A8_3 b₁' := hg_eq ▸ hg
  have h03 := congrArg StructMatrix.α₄ hg'
  rw [changeBasis_gLower_A6_3, A8_3_def] at h03
  dsimp only at h03
  exact mul_ne_zero (pow_ne_zero 2 hd) ha₄ h03

private theorem not_changeBasis_A7_A8 {a₁ a₄ b₁' : F}
    (g : GL (Fin 2) F) (hg : (A7_3 a₁ a₄).changeBasis g = A8_3 b₁') : False := by
  obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
    (leftTrace₁_A7_3 a₁ a₄) (leftTrace₂_A7_3 a₁ a₄)
    (leftTrace₁_A8_3 b₁') (leftTrace₂_A8_3 b₁') hg
  have hg' : (A7_3 a₁ a₄).changeBasis (gLower (g 1 0) (g 1 1) hd) = A8_3 b₁' := hg_eq ▸ hg
  have h03 := congrArg StructMatrix.α₄ hg'
  have h01 := congrArg StructMatrix.α₂ hg'
  rw [changeBasis_gLower_A7_3, A8_3_def] at h03 h01
  dsimp only at h03 h01
  have ha₄ : a₄ = 0 := (mul_eq_zero.mp h03).resolve_left (pow_ne_zero 2 hd)
  subst ha₄
  exact one_ne_zero (by linear_combination -h01)

private theorem traceDet_ne_zero_of_family {t : Char3Tag} {B : StructMatrix F}
    (h : InChar3Family t B) : B.traceDet ≠ 0 ↔ t = .a1 := by
  cases t <;> simp only [inChar3Family_a1, inChar3Family_a2, inChar3Family_a3, inChar3Family_a4,
    inChar3Family_a5, inChar3Family_a6, inChar3Family_a7, inChar3Family_a8, inChar3Family_a9,
    inChar3Family_a10, inChar3Family_a11, inChar3Family_a12, inChar3Family_a13] at h
  · rcases h with ⟨a₁, a₂, a₄, b₁, rfl⟩; simp [traceDet_A1_3]
  · rcases h with ⟨_, _, _, _, rfl⟩; simp [traceDet_A2_3]
  · rcases h with ⟨_, _, _, rfl⟩; simp [traceDet_A3_3]
  · rcases h with ⟨_, _, rfl⟩; simp [traceDet_A4_3]
  · rcases h with ⟨_, rfl⟩; simp [traceDet_A5_3]
  · rcases h with ⟨a₁, a₄, _, rfl⟩
    obtain ⟨hr1, hr2⟩ := rightTrace_A6_3 a₁ a₄
    simp [traceDet_eq_zero_of_rightTrace_eq_zero hr1 hr2]
  · rcases h with ⟨a₁, a₄, rfl⟩
    obtain ⟨hr1, hr2⟩ := rightTrace_A7_3 a₁ a₄
    simp [traceDet_eq_zero_of_rightTrace_eq_zero hr1 hr2]
  · rcases h with ⟨b₁, rfl⟩
    obtain ⟨hr1, hr2⟩ := rightTrace_A8_3 b₁
    simp [traceDet_eq_zero_of_rightTrace_eq_zero hr1 hr2]
  · rcases h with ⟨b₁, _, rfl⟩
    obtain ⟨_, _, hr1, hr2⟩ := traces_A9_3 b₁
    simp [traceDet_eq_zero_of_rightTrace_eq_zero hr1 hr2]
  · rcases h with ⟨b₁, _, rfl⟩
    obtain ⟨_, _, hr1, hr2⟩ := traces_A10_3 b₁
    simp [traceDet_eq_zero_of_rightTrace_eq_zero hr1 hr2]
  · rcases h with ⟨b₁, rfl⟩
    obtain ⟨_, _, hr1, hr2⟩ := traces_A11_3 b₁
    simp [traceDet_eq_zero_of_rightTrace_eq_zero hr1 hr2]
  · subst h
    obtain ⟨_, _, hr1, hr2⟩ := traces_A12_3 (F := F)
    simp [traceDet_eq_zero_of_rightTrace_eq_zero hr1 hr2]
  · subst h
    obtain ⟨_, _, hr1, hr2⟩ := traces_A13_3 (F := F)
    simp [traceDet_eq_zero_of_rightTrace_eq_zero hr1 hr2]

private theorem rightTrace_eq_zero_of_family {t : Char3Tag} {B : StructMatrix F}
    (h : InChar3Family t B) :
    (B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0) ↔
      t = .a6 ∨ t = .a7 ∨ t = .a8 ∨ t = .a9 ∨ t = .a10 ∨ t = .a11 ∨ t = .a12 ∨ t = .a13 := by
  cases t <;> simp only [inChar3Family_a1, inChar3Family_a2, inChar3Family_a3, inChar3Family_a4,
    inChar3Family_a5, inChar3Family_a6, inChar3Family_a7, inChar3Family_a8, inChar3Family_a9,
    inChar3Family_a10, inChar3Family_a11, inChar3Family_a12, inChar3Family_a13] at h
  · rcases h with ⟨_, _, _, _, rfl⟩; simp [rightTrace₁_A1_3]
  · rcases h with ⟨_, _, _, _, rfl⟩; simp [rightTrace₁_A2_3]
  · rcases h with ⟨_, _, _, rfl⟩; simp [rightTrace₁_A3_3]
  · rcases h with ⟨_, _, rfl⟩; simp [rightTrace₁_A4_3]
  · rcases h with ⟨_, rfl⟩; simp [rightTrace₁_A5_3]
  · rcases h with ⟨_, _, _, rfl⟩; simp [rightTrace_A6_3]
  · rcases h with ⟨_, _, rfl⟩; simp [rightTrace_A7_3]
  · rcases h with ⟨_, rfl⟩; simp [rightTrace_A8_3]
  · rcases h with ⟨b₁, _, rfl⟩; obtain ⟨_, _, hr1, hr2⟩ := traces_A9_3 b₁; simp [hr1, hr2]
  · rcases h with ⟨b₁, _, rfl⟩; obtain ⟨_, _, hr1, hr2⟩ := traces_A10_3 b₁; simp [hr1, hr2]
  · rcases h with ⟨b₁, rfl⟩; obtain ⟨_, _, hr1, hr2⟩ := traces_A11_3 b₁; simp [hr1, hr2]
  · subst h; obtain ⟨_, _, hr1, hr2⟩ := traces_A12_3 (F := F); simp [hr1, hr2]
  · subst h; obtain ⟨_, _, hr1, hr2⟩ := traces_A13_3 (F := F); simp [hr1, hr2]

private theorem leftTrace_eq_zero_of_rightTrace_zero_family {t : Char3Tag} {B : StructMatrix F}
    (h : InChar3Family t B) (hR : B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0) :
    (B.leftTrace₁ = 0 ∧ B.leftTrace₂ = 0) ↔
      t = .a9 ∨ t = .a10 ∨ t = .a11 ∨ t = .a12 ∨ t = .a13 := by
  have ht := (rightTrace_eq_zero_of_family h).mp hR
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [inChar3Family_a6] at h; rcases h with ⟨_, _, _, rfl⟩; simp [leftTrace₁_A6_3]
  · rw [inChar3Family_a7] at h; rcases h with ⟨_, _, rfl⟩; simp [leftTrace₁_A7_3]
  · rw [inChar3Family_a8] at h; rcases h with ⟨_, rfl⟩; simp [leftTrace₁_A8_3]
  · rw [inChar3Family_a9] at h; rcases h with ⟨b₁, _, rfl⟩
    obtain ⟨hl1, hl2, _, _⟩ := traces_A9_3 b₁; simp [hl1, hl2]
  · rw [inChar3Family_a10] at h; rcases h with ⟨b₁, _, rfl⟩
    obtain ⟨hl1, hl2, _, _⟩ := traces_A10_3 b₁; simp [hl1, hl2]
  · rw [inChar3Family_a11] at h; rcases h with ⟨b₁, rfl⟩
    obtain ⟨hl1, hl2, _, _⟩ := traces_A11_3 b₁; simp [hl1, hl2]
  · rw [inChar3Family_a12] at h; subst h
    obtain ⟨hl1, hl2, _, _⟩ := traces_A12_3 (F := F); simp [hl1, hl2]
  · rw [inChar3Family_a13] at h; subst h
    obtain ⟨hl1, hl2, _, _⟩ := traces_A13_3 (F := F); simp [hl1, hl2]

end GeneralHelpers

section Char3Invariants

variable {F : Type*} [Field F] [CharP F 3]

private theorem three_eq_zero : (3 : F) = 0 := by
  simpa using CharP.cast_eq_zero F 3

private theorem two_ne_zero : (2 : F) ≠ 0 := by
  intro h
  have h3 := three_eq_zero (F := F)
  exact one_ne_zero (by linear_combination h3 - h : (1 : F) = 0)

private theorem detV2_char3_of_tr_zero {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) (x y : F) :
    detV2 M x y = M.β₁ * x ^ 3 - M.α₄ * y ^ 3 := by
  rw [detV2_eq_of_tr_zero hl1 hl2 hr1 hr2]
  have h3 := three_eq_zero (F := F)
  linear_combination (-M.α₁ * x ^ 2 * y + M.β₄ * x * y ^ 2) * h3

private theorem noNontrivDetV2_A9 {b₁ : F} (hb₁ : A9_3Cond b₁) : NoNontrivDetV2 (A9_3 b₁) := by
  rw [noNontrivDetV2_iff]; intro x y hxy hzero
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A9_3 b₁
  rw [detV2_char3_of_tr_zero hl1 hl2 hr1 hr2, A9_3_def] at hzero
  dsimp only at hzero
  by_cases hx : x = 0
  · subst hx
    exact pow_ne_zero 3 (hxy.resolve_left (not_not.mpr rfl)) (by linear_combination -hzero)
  · apply (a9_3Cond_factors hb₁ (y / x)).1
    have h1 : x ^ 3 * (b₁ - (y / x) ^ 3) = b₁ * x ^ 3 - 1 * y ^ 3 := by field_simp [hx]
    exact (mul_eq_zero.mp (h1.trans hzero)).resolve_left (pow_ne_zero 3 hx)

private theorem noNontrivDetV2_A10 {b₁ : F} (hb₁ : A10_3Cond b₁) : NoNontrivDetV2 (A10_3 b₁) := by
  rw [noNontrivDetV2_iff]; intro x y hxy hzero
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A10_3 b₁
  rw [detV2_char3_of_tr_zero hl1 hl2 hr1 hr2, A10_3_def] at hzero
  dsimp only at hzero
  by_cases hx : x = 0
  · subst hx
    exact pow_ne_zero 3 (hxy.resolve_left (not_not.mpr rfl)) (by linear_combination -hzero)
  · apply ((a10_3Cond_iff b₁).mp hb₁).2 (y / x)
    have h1 : x ^ 3 * (b₁ - (y / x) ^ 3) = b₁ * x ^ 3 - 1 * y ^ 3 := by field_simp [hx]
    exact (mul_eq_zero.mp (h1.trans hzero)).resolve_left (pow_ne_zero 3 hx)

private theorem detV2_A11 (b₁ x y : F) : detV2 (A11_3 b₁) x y = b₁ * x ^ 3 := by
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A11_3 b₁
  rw [detV2_char3_of_tr_zero hl1 hl2 hr1 hr2, A11_3_def]
  dsimp only; ring

private theorem not_noNontrivDetV2_A11 (b₁ : F) : ¬ NoNontrivDetV2 (A11_3 b₁) := by
  rw [noNontrivDetV2_iff]; intro h; exact h 0 1 (Or.inr one_ne_zero) (by rw [detV2_A11]; ring)

private theorem not_hasRootSqZero_A11 {b₁ : F} (hb₁ : b₁ ≠ 0) : ¬ HasRootSqZero (A11_3 b₁) := by
  rw [hasRootSqZero_iff]; rintro ⟨v, hv, hdet, hsq⟩
  rw [detV2_A11] at hdet
  have hv0 : v.fst = 0 := by
    by_contra hne; exact pow_ne_zero 3 hne ((mul_eq_zero.mp hdet).resolve_left hb₁)
  have hβ₄ : (A11_3 b₁).β₄ = -1 := congrArg StructMatrix.β₄ (A11_3_def b₁)
  have hsq1 : (v * v).snd = 0 := by
    have h := congrArg Alg.snd hsq
    rwa [zero_snd] at h
  rw [mul_snd, hv0, hβ₄] at hsq1
  have hv1 : v.snd = 0 := mul_self_eq_zero.mp (by linear_combination -hsq1)
  apply hv
  ext
  · exact hv0
  · exact hv1

private theorem detV2_A12 (x y : F) : detV2 (A12_3 : StructMatrix F) x y = x ^ 3 := by
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A12_3 (F := F)
  rw [detV2_char3_of_tr_zero hl1 hl2 hr1 hr2, A12_3_def]
  dsimp only; ring

private theorem not_noNontrivDetV2_A12 : ¬ NoNontrivDetV2 (A12_3 : StructMatrix F) := by
  rw [noNontrivDetV2_iff]; intro h; exact h 0 1 (Or.inr one_ne_zero) (by rw [detV2_A12]; ring)

private theorem hasRootSqZero_A12 : HasRootSqZero (A12_3 : StructMatrix F) := by
  rw [hasRootSqZero_iff]
  refine ⟨(A12_3 : StructMatrix F).e₂, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg Alg.snd h0
    rw [e₂_snd, zero_snd] at h1
    exact one_ne_zero h1
  · rw [detV2_A12, e₂_fst]; ring
  · have hα₄ : (A12_3 : StructMatrix F).α₄ = 0 := congrArg StructMatrix.α₄ A12_3_def
    have hβ₄ : (A12_3 : StructMatrix F).β₄ = 0 := congrArg StructMatrix.β₄ A12_3_def
    ext
    · rw [mul_fst, e₂_fst, e₂_snd, zero_fst, hα₄]; ring
    · rw [mul_snd, e₂_fst, e₂_snd, zero_snd, hβ₄]; ring

private theorem not_noNontrivDetV2_A13 : ¬ NoNontrivDetV2 (A13_3 : StructMatrix F) := by
  rw [noNontrivDetV2_iff]; intro h
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A13_3 (F := F)
  apply h 0 1 (Or.inr one_ne_zero)
  rw [detV2_char3_of_tr_zero hl1 hl2 hr1 hr2, A13_3_def]
  dsimp only; ring

private theorem not_changeBasis_A11_A12 {b₁ : F} (g : GL (Fin 2) F)
    (hg : (A11_3 b₁).changeBasis g = A12_3) : False := by
  by_cases hb₁ : b₁ = 0
  · subst hb₁
    have hz : DetV2Zero (A12_3 : StructMatrix F) := by
      rw [← hg, detV2Zero_changeBasis]; intro x y; rw [detV2_A11]; ring
    have h1 := hz 1 0; rw [detV2_A12] at h1; exact one_ne_zero (by linear_combination h1)
  · have hr : HasRootSqZero (A11_3 b₁) := by
      rw [← hasRootSqZero_changeBasis g, hg]; exact hasRootSqZero_A12
    exact not_hasRootSqZero_A11 hb₁ hr

end Char3Invariants

section TraceStratumOrbits

variable {F : Type*} [Field F] [CharP F 3]

omit [CharP F 3] in
/-- Intra-family orbit criterion (parameter rigidity) for `A_{6,3}` (`\alpha_4 \neq 0`). -/
theorem char3_orbit_A6 {a₁ a₄ a₁' a₄' : F} (ha₄ : a₄ ≠ 0) :
    (∃ g : GL (Fin 2) F, (A6_3 a₁ a₄).changeBasis g = A6_3 a₁' a₄') ↔
      a₁' = a₁ ∧ a₄' = a₄ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
      (leftTrace₁_A6_3 a₁ a₄) (leftTrace₂_A6_3 a₁ a₄)
      (leftTrace₁_A6_3 a₁' a₄') (leftTrace₂_A6_3 a₁' a₄') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A6_3 a₁ a₄).changeBasis (gLower c d hd) = A6_3 a₁' a₄' := hg_eq ▸ hg
    have h01 := congrArg StructMatrix.α₂ hg'
    rw [changeBasis_gLower_A6_3, A6_3_def] at h01
    dsimp only at h01
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h01 with hd0 | hca
      · exact absurd hd0 hd
      · exact (mul_eq_zero.mp hca).resolve_right ha₄
    have h10 := congrArg StructMatrix.β₁ hg'
    rw [changeBasis_gLower_A6_3, A6_3_def, hc] at h10
    dsimp only at h10
    have hd1 : d = 1 := by
      have h1d : (1 : F) / d = 1 := by
        calc (1 : F) / d = (1 + 0 * (1 - a₁ + -a₁) - 0 * (a₁ + 0 ^ 2 * a₄)) / d := by ring
          _ = 1 := h10
      exact ((div_eq_one_iff_eq hd).mp h1d).symm
    have hg1 : gLower c d hd = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hd1]
    rw [hg1, changeBasis_one, A6_3_def, A6_3_def] at hg'
    have h00 : a₁ = a₁' := congrArg StructMatrix.α₁ hg'
    have h03 : a₄ = a₄' := congrArg StructMatrix.α₄ hg'
    exact ⟨h00.symm, h03.symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨1, changeBasis_one _⟩

omit [CharP F 3] in
/-- Intra-family orbit criterion for `A_{7,3}` (`\alpha_4' = a^2 \alpha_4`, `a \neq 0`). -/
theorem char3_orbit_A7 {a₁ a₄ a₁' a₄' : F} :
    (∃ g : GL (Fin 2) F, (A7_3 a₁ a₄).changeBasis g = A7_3 a₁' a₄') ↔
      a₁' = a₁ ∧ ∃ a : F, a ≠ 0 ∧ a₄' = a ^ 2 * a₄ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
      (leftTrace₁_A7_3 a₁ a₄) (leftTrace₂_A7_3 a₁ a₄)
      (leftTrace₁_A7_3 a₁' a₄') (leftTrace₂_A7_3 a₁' a₄') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A7_3 a₁ a₄).changeBasis (gLower c d hd) = A7_3 a₁' a₄' := hg_eq ▸ hg
    have h01 := congrArg StructMatrix.α₂ hg'
    have h00 := congrArg StructMatrix.α₁ hg'
    have h03 := congrArg StructMatrix.α₄ hg'
    rw [changeBasis_gLower_A7_3, A7_3_def] at h00 h01 h03
    dsimp only at h00 h01 h03
    have hca : c * a₄ = 0 := (mul_eq_zero.mp h01).resolve_left hd
    have hc2a : c ^ 2 * a₄ = 0 := by rw [sq, mul_assoc, hca, mul_zero]
    rw [hc2a, add_zero] at h00
    exact ⟨h00.symm, d, hd, h03.symm⟩
  · rintro ⟨rfl, a, ha, rfl⟩
    refine ⟨gLower 0 a ha, ?_⟩
    rw [changeBasis_gLower_A7_3, A7_3_def]
    ext <;> dsimp only <;> ring

/-- Intra-family orbit criterion (parameter rigidity) for `A_{8,3}`. -/
theorem char3_orbit_A8 {b₁ b₁' : F} :
    (∃ g : GL (Fin 2) F, (A8_3 b₁).changeBasis g = A8_3 b₁') ↔ b₁' = b₁ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hd, hg_eq⟩ := gl_eq_gLower_of_leftTrace_1_0
      (leftTrace₁_A8_3 b₁) (leftTrace₂_A8_3 b₁)
      (leftTrace₁_A8_3 b₁') (leftTrace₂_A8_3 b₁') hg
    set c := g 1 0
    set d := g 1 1
    have hg' : (A8_3 b₁).changeBasis (gLower c d hd) = A8_3 b₁' := hg_eq ▸ hg
    have h00 := congrArg StructMatrix.α₁ hg'
    have h01 := congrArg StructMatrix.α₂ hg'
    rw [changeBasis_gLower_A8_3, A8_3_def] at h00 h01
    dsimp only at h00 h01
    have hc : c = 0 := (mul_eq_zero.mp h00).resolve_left two_ne_zero
    have hg1 : gLower c d hd = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, h01]
    rw [hg1, changeBasis_one, A8_3_def, A8_3_def] at hg'
    exact (congrArg StructMatrix.β₁ hg').symm
  · rintro rfl; exact ⟨1, changeBasis_one _⟩

omit [CharP F 3] in
/-- Parameter-free rigidity of `A_{12,3}` in `Theorem \ref{Char3}`. -/
theorem char3_orbit_A12 {B₁ B₂ : StructMatrix F}
    (h₁ : InChar3Family .a12 B₁) (h₂ : InChar3Family .a12 B₂) :
    B₁ = B₂ ∧ ∃ g : GL (Fin 2) F, B₁.changeBasis g = B₂ := by
  rw [inChar3Family_a12] at h₁ h₂; subst h₁; subst h₂; exact ⟨rfl, 1, changeBasis_one _⟩

omit [CharP F 3] in
/-- Parameter-free rigidity of `A_{13,3}` in `Theorem \ref{Char3}`. -/
theorem char3_orbit_A13 {B₁ B₂ : StructMatrix F}
    (h₁ : InChar3Family .a13 B₁) (h₂ : InChar3Family .a13 B₂) :
    B₁ = B₂ ∧ ∃ g : GL (Fin 2) F, B₁.changeBasis g = B₂ := by
  rw [inChar3Family_a13] at h₁ h₂; subst h₁; subst h₂; exact ⟨rfl, 1, changeBasis_one _⟩

end TraceStratumOrbits

section Disjointness

variable {F : Type*} [Field F] [CharP F 3]

omit [CharP F 3] in
private theorem char3_tag_unique_rank1L {t₁ t₂ : Char3Tag} {B₁ B₂ : StructMatrix F}
    {g : GL (Fin 2) F} (h₁ : InChar3Family t₁ B₁) (h₂ : InChar3Family t₂ B₂)
    (hg : B₁.changeBasis g = B₂)
    (ht₁ : t₁ = .a2 ∨ t₁ = .a3 ∨ t₁ = .a4 ∨ t₁ = .a5)
    (ht₂ : t₂ = .a2 ∨ t₂ = .a3 ∨ t₂ = .a4 ∨ t₂ = .a5) : t₁ = t₂ := by
  rcases ht₁ with rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl <;> try rfl
  · rw [inChar3Family_a2] at h₁; rw [inChar3Family_a3] at h₂
    rcases h₁ with ⟨_, _, _, ha, rfl⟩; rcases h₂ with ⟨_, _, _, rfl⟩
    exact absurd hg (not_changeBasis_A2_A3 ha g)
  · rw [inChar3Family_a2] at h₁; rw [inChar3Family_a4] at h₂
    rcases h₁ with ⟨_, _, _, ha, rfl⟩; rcases h₂ with ⟨_, _, rfl⟩
    exact absurd hg (not_changeBasis_A2_A4 ha g)
  · rw [inChar3Family_a2] at h₁; rw [inChar3Family_a5] at h₂
    rcases h₁ with ⟨_, _, _, ha, rfl⟩; rcases h₂ with ⟨_, rfl⟩
    exact absurd hg (not_changeBasis_A2_A5 ha g)
  · rw [inChar3Family_a3] at h₁; rw [inChar3Family_a2] at h₂
    rcases h₁ with ⟨_, _, _, rfl⟩; rcases h₂ with ⟨_, _, _, ha, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A2_A3 ha g⁻¹)
  · rw [inChar3Family_a3] at h₁; rw [inChar3Family_a4] at h₂
    rcases h₁ with ⟨_, _, _, rfl⟩; rcases h₂ with ⟨_, _, rfl⟩
    exact absurd hg (not_changeBasis_A3_A4 g)
  · rw [inChar3Family_a3] at h₁; rw [inChar3Family_a5] at h₂
    rcases h₁ with ⟨_, _, _, rfl⟩; rcases h₂ with ⟨_, rfl⟩
    exact absurd hg (not_changeBasis_A3_A5 g)
  · rw [inChar3Family_a4] at h₁; rw [inChar3Family_a2] at h₂
    rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, _, ha, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A2_A4 ha g⁻¹)
  · rw [inChar3Family_a4] at h₁; rw [inChar3Family_a3] at h₂
    rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, _, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A3_A4 g⁻¹)
  · rw [inChar3Family_a4] at h₁; rw [inChar3Family_a5] at h₂
    rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, rfl⟩
    exact absurd hg (not_changeBasis_A4_A5 g)
  · rw [inChar3Family_a5] at h₁; rw [inChar3Family_a2] at h₂
    rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, _, _, ha, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A2_A5 ha g⁻¹)
  · rw [inChar3Family_a5] at h₁; rw [inChar3Family_a3] at h₂
    rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, _, _, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A3_A5 g⁻¹)
  · rw [inChar3Family_a5] at h₁; rw [inChar3Family_a4] at h₂
    rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, _, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A4_A5 g⁻¹)

omit [CharP F 3] in
private theorem char3_tag_unique_rank1R {t₁ t₂ : Char3Tag} {B₁ B₂ : StructMatrix F}
    {g : GL (Fin 2) F} (h₁ : InChar3Family t₁ B₁) (h₂ : InChar3Family t₂ B₂)
    (hg : B₁.changeBasis g = B₂)
    (ht₁ : t₁ = .a6 ∨ t₁ = .a7 ∨ t₁ = .a8) (ht₂ : t₂ = .a6 ∨ t₂ = .a7 ∨ t₂ = .a8) :
    t₁ = t₂ := by
  rcases ht₁ with rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl <;> try rfl
  · rw [inChar3Family_a6] at h₁; rw [inChar3Family_a7] at h₂
    rcases h₁ with ⟨_, _, ha, rfl⟩; rcases h₂ with ⟨_, _, rfl⟩
    exact absurd hg (not_changeBasis_A6_A7 ha g)
  · rw [inChar3Family_a6] at h₁; rw [inChar3Family_a8] at h₂
    rcases h₁ with ⟨_, _, ha, rfl⟩; rcases h₂ with ⟨_, rfl⟩
    exact absurd hg (not_changeBasis_A6_A8 ha g)
  · rw [inChar3Family_a7] at h₁; rw [inChar3Family_a6] at h₂
    rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, ha, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A6_A7 ha g⁻¹)
  · rw [inChar3Family_a7] at h₁; rw [inChar3Family_a8] at h₂
    rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, rfl⟩
    exact absurd hg (not_changeBasis_A7_A8 g)
  · rw [inChar3Family_a8] at h₁; rw [inChar3Family_a6] at h₂
    rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, _, ha, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A6_A8 ha g⁻¹)
  · rw [inChar3Family_a8] at h₁; rw [inChar3Family_a7] at h₂
    rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, _, rfl⟩
    exact absurd (changeBasis_symm hg) (not_changeBasis_A7_A8 g⁻¹)

private theorem rank0_noDetV2_iff {t : Char3Tag} {B : StructMatrix F} (h : InChar3Family t B)
    (ht : t = .a9 ∨ t = .a10 ∨ t = .a11 ∨ t = .a12 ∨ t = .a13) :
    NoNontrivDetV2 B ↔ t = .a9 ∨ t = .a10 := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [inChar3Family_a9] at h; rcases h with ⟨_, hb, rfl⟩; simp [noNontrivDetV2_A9 hb]
  · rw [inChar3Family_a10] at h; rcases h with ⟨_, hb, rfl⟩; simp [noNontrivDetV2_A10 hb]
  · rw [inChar3Family_a11] at h; rcases h with ⟨b, rfl⟩; simp [not_noNontrivDetV2_A11 b]
  · rw [inChar3Family_a12] at h; subst h; simp [not_noNontrivDetV2_A12]
  · rw [inChar3Family_a13] at h; subst h; simp [not_noNontrivDetV2_A13]

private theorem char3_tag_unique_rank0 {t₁ t₂ : Char3Tag} {B₁ B₂ : StructMatrix F}
    {g : GL (Fin 2) F} (h₁ : InChar3Family t₁ B₁) (h₂ : InChar3Family t₂ B₂)
    (hg : B₁.changeBasis g = B₂)
    (ht₁ : t₁ = .a9 ∨ t₁ = .a10 ∨ t₁ = .a11 ∨ t₁ = .a12 ∨ t₁ = .a13)
    (ht₂ : t₂ = .a9 ∨ t₂ = .a10 ∨ t₂ = .a11 ∨ t₂ = .a12 ∨ t₂ = .a13) : t₁ = t₂ := by
  have hDet : NoNontrivDetV2 B₁ ↔ NoNontrivDetV2 B₂ := by
    rw [← hg, noNontrivDetV2_changeBasis]
  by_cases hd₁ : NoNontrivDetV2 B₁
  · have hd₂ : NoNontrivDetV2 B₂ := hDet.mp hd₁
    rcases (rank0_noDetV2_iff h₁ ht₁).mp hd₁ with rfl | rfl <;>
      rcases (rank0_noDetV2_iff h₂ ht₂).mp hd₂ with rfl | rfl <;> try rfl
    · rw [inChar3Family_a9] at h₁; rw [inChar3Family_a10] at h₂
      rcases h₁ with ⟨b₁, hb₁, rfl⟩; rcases h₂ with ⟨b₂, _, rfl⟩
      obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A9_3 b₁
      have hQ := (noNontrivQForm_changeBasis hl1 hl2 hr1 hr2 g).mpr (noNontrivQForm_A9 hb₁)
      rw [hg] at hQ; exact absurd hQ (not_noNontrivQForm_A10 b₂)
    · rw [inChar3Family_a10] at h₁; rw [inChar3Family_a9] at h₂
      rcases h₁ with ⟨b₁, _, rfl⟩; rcases h₂ with ⟨_, hb₂, rfl⟩
      obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_A10_3 b₁
      have hQ := (noNontrivQForm_changeBasis hl1 hl2 hr1 hr2 g).mp
        (by rw [hg]; exact noNontrivQForm_A9 hb₂)
      exact absurd hQ (not_noNontrivQForm_A10 b₁)
  · have hd₂ : ¬ NoNontrivDetV2 B₂ := fun h ↦ hd₁ (hDet.mpr h)
    have hAnn : HasAnnihilator B₁ ↔ HasAnnihilator B₂ := by
      rw [← hg, hasAnnihilator_changeBasis]
    have h1' : t₁ = .a11 ∨ t₁ = .a12 ∨ t₁ = .a13 := by
      rcases ht₁ with rfl | rfl | rfl | rfl | rfl
      · exact absurd ((rank0_noDetV2_iff h₁ (by simp)).mpr (Or.inl rfl)) hd₁
      · exact absurd ((rank0_noDetV2_iff h₁ (by simp)).mpr (Or.inr rfl)) hd₁
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h2' : t₂ = .a11 ∨ t₂ = .a12 ∨ t₂ = .a13 := by
      rcases ht₂ with rfl | rfl | rfl | rfl | rfl
      · exact absurd ((rank0_noDetV2_iff h₂ (by simp)).mpr (Or.inl rfl)) hd₂
      · exact absurd ((rank0_noDetV2_iff h₂ (by simp)).mpr (Or.inr rfl)) hd₂
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl <;> try rfl
    · rw [inChar3Family_a11] at h₁; rw [inChar3Family_a12] at h₂
      rcases h₁ with ⟨_, rfl⟩; subst h₂; exact absurd hg (not_changeBasis_A11_A12 g)
    · rw [inChar3Family_a11] at h₁; rw [inChar3Family_a13] at h₂
      rcases h₁ with ⟨b₁, rfl⟩; subst h₂
      exact absurd (hAnn.mpr hasAnnihilator_A13) (not_hasAnnihilator_A11 b₁)
    · rw [inChar3Family_a12] at h₁; rw [inChar3Family_a11] at h₂
      subst h₁; rcases h₂ with ⟨_, rfl⟩
      exact absurd (changeBasis_symm hg) (not_changeBasis_A11_A12 g⁻¹)
    · rw [inChar3Family_a12] at h₁; rw [inChar3Family_a13] at h₂
      subst h₁; subst h₂; exact absurd (hAnn.mpr hasAnnihilator_A13) not_hasAnnihilator_A12
    · rw [inChar3Family_a13] at h₁; rw [inChar3Family_a11] at h₂
      subst h₁; rcases h₂ with ⟨b₂, rfl⟩
      exact absurd (hAnn.mp hasAnnihilator_A13) (not_hasAnnihilator_A11 b₂)
    · rw [inChar3Family_a13] at h₁; rw [inChar3Family_a12] at h₂
      subst h₁; subst h₂; exact absurd (hAnn.mp hasAnnihilator_A13) not_hasAnnihilator_A12

omit [CharP F 3] in
private theorem tag_rank1L_of {t : Char3Tag} {B : StructMatrix F} (h : InChar3Family t B)
    (hdet : ¬ B.traceDet ≠ 0) (hR : ¬ (B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0)) :
    t = .a2 ∨ t = .a3 ∨ t = .a4 ∨ t = .a5 := by
  cases t
  · exact absurd ((traceDet_ne_zero_of_family h).mpr rfl) hdet
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  all_goals exact absurd ((rightTrace_eq_zero_of_family h).mpr (by simp)) hR

omit [CharP F 3] in
private theorem tag_rank1R_of {t : Char3Tag} {B : StructMatrix F} (h : InChar3Family t B)
    (hR : B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0)
    (hL : ¬ (B.leftTrace₁ = 0 ∧ B.leftTrace₂ = 0)) :
    t = .a6 ∨ t = .a7 ∨ t = .a8 := by
  have hA := (rightTrace_eq_zero_of_family h).mp hR
  have hB : ¬ (t = .a9 ∨ t = .a10 ∨ t = .a11 ∨ t = .a12 ∨ t = .a13) :=
    fun h' ↦ hL ((leftTrace_eq_zero_of_rightTrace_zero_family h hR).mpr h')
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- Pairwise disjointness across the 13 normal-form families of `Theorem \ref{Char3}`: if
`B₁` lies in family `t₁`, `B₂` lies in family `t₂`, and `B₁.changeBasis g = B₂`, then
`t₁ = t₂`. -/
theorem char3_tag_unique {t₁ t₂ : Char3Tag} {B₁ B₂ : StructMatrix F} {g : GL (Fin 2) F}
    (h₁ : InChar3Family t₁ B₁) (h₂ : InChar3Family t₂ B₂) (hg : B₁.changeBasis g = B₂) :
    t₁ = t₂ := by
  by_cases hdet₁ : B₁.traceDet ≠ 0
  · have hdet₂ : B₂.traceDet ≠ 0 := by
      rw [← hg, traceDet_ne_zero_iff_of_changeBasis]; exact hdet₁
    rw [(traceDet_ne_zero_of_family h₁).mp hdet₁, (traceDet_ne_zero_of_family h₂).mp hdet₂]
  · have hdet₂ : ¬ B₂.traceDet ≠ 0 := by
      rw [← hg, traceDet_ne_zero_iff_of_changeBasis]; exact hdet₁
    by_cases hR₁ : B₁.rightTrace₁ = 0 ∧ B₁.rightTrace₂ = 0
    · have hR₂ : B₂.rightTrace₁ = 0 ∧ B₂.rightTrace₂ = 0 := by
        rw [← hg, rightTrace_eq_zero_iff_of_changeBasis]; exact hR₁
      by_cases hL₁ : B₁.leftTrace₁ = 0 ∧ B₁.leftTrace₂ = 0
      · have hL₂ : B₂.leftTrace₁ = 0 ∧ B₂.leftTrace₂ = 0 := by
          rw [← hg, leftTrace_eq_zero_iff_of_changeBasis]; exact hL₁
        exact char3_tag_unique_rank0 h₁ h₂ hg
          ((leftTrace_eq_zero_of_rightTrace_zero_family h₁ hR₁).mp hL₁)
          ((leftTrace_eq_zero_of_rightTrace_zero_family h₂ hR₂).mp hL₂)
      · have hL₂ : ¬ (B₂.leftTrace₁ = 0 ∧ B₂.leftTrace₂ = 0) := by
          rw [← hg, leftTrace_eq_zero_iff_of_changeBasis]; exact hL₁
        exact char3_tag_unique_rank1R h₁ h₂ hg
          (tag_rank1R_of h₁ hR₁ hL₁) (tag_rank1R_of h₂ hR₂ hL₂)
    · have hR₂ : ¬ (B₂.rightTrace₁ = 0 ∧ B₂.rightTrace₂ = 0) := by
        rw [← hg, rightTrace_eq_zero_iff_of_changeBasis]; exact hR₁
      exact char3_tag_unique_rank1L h₁ h₂ hg
        (tag_rank1L_of h₁ hdet₁ hR₁) (tag_rank1L_of h₂ hdet₂ hR₂)

end Disjointness

end Papers.arxiv_2307_09927
