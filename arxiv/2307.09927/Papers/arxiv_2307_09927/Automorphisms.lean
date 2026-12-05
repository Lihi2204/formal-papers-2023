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
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2307_09927.Algebras2DChar0Reps
public import Papers.arxiv_2307_09927.Algebras2DChar2Reps
public import Papers.arxiv_2307_09927.Algebras2DChar3Reps
public import Papers.arxiv_2307_09927.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automorphism Groups of Two-Dimensional Associative Algebras (Section 3)

This module formalizes Section 3 (`Automorphism groups`,
`main.tex`, lines 1072–1330):

1. The 8-equation polynomial characterization `mem_stabilizerMSC_iff_poly` of
   `g ∈ stabilizerMSC A` (`(\ref{SEAut3})`, lines 1078–1089), fixing the sign typo
   `+\alpha_1 x` (line 1080) to `-\alpha_1 x`, together with `disproof_seAut3_printed_sign`.
   The group isomorphism `(A.Alg ≃ₙₐ[F] A.Alg) ≃* stabilizerMSC A` is provided by
   `algAutMulEquiv` in `Defs.lean`, and `algAut_iff_stabilizerMSC` transports stabilizer
   descriptions to algebra automorphisms.
2. Sharp characterizations `g ∈ stabilizerMSC A ↔ ...` for all 16 associative normal-form
   families across characteristic not 2 or 3 (Section 3.1, lines 1091–1165), characteristic 2
   (Section 3.2, lines 1168–1237), and characteristic 3 (Section 3.3, lines 1240–1321).
3. Explicit finite-field disproofs (under standard Lean axioms) of all 10 erroneous printed
   `Aut(...)` formulas in Sections 3.2 and 3.3 (`main.tex`: lines 1187, 1197, 1214, 1216, 1251,
   1262, 1272, 1283, 1314, 1320), together with the four-element field `GF4` and non-vacuity
   witnesses across all three characteristic regimes.
-/

public section

namespace Papers.arxiv_2307_09927

open Matrix TwoDimAlgebra

section Helpers

variable {F : Type*} [Field F]

private theorem gl2_diag_ne_zero_of_zero (g : GL (Fin 2) F) (hy : g 0 1 = 0) :
    g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  have hdet := gl_det_ne_zero g
  rw [hy, zero_mul, sub_zero] at hdet
  exact mul_ne_zero_iff.mp hdet

private theorem gl2_x_eq_one_of_sq (g : GL (Fin 2) F) (hy : g 0 1 = 0)
    (hx : g 0 0 * (g 0 0 - 1) = 0) : g 0 0 = 1 :=
  sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (gl2_diag_ne_zero_of_zero g hy).1)

/-- Lower-triangular invertible `2 × 2` matrix `[[x, 0], [z, t]]` in `GL (Fin 2) F` for
nonzero `x` and `t`. -/
def lowerTriGL (x z t : F) (hx : x ≠ 0) (ht : t ≠ 0) : GL (Fin 2) F :=
  TwoDimAlgebra.gl2Mk x 0 z t (by simp [hx, ht])

@[simp] theorem lowerTriGL_00 (x z t : F) (hx : x ≠ 0) (ht : t ≠ 0) :
    (lowerTriGL x z t hx ht) 0 0 = x :=
  TwoDimAlgebra.gl2Mk_0_0 x 0 z t _

@[simp] theorem lowerTriGL_01 (x z t : F) (hx : x ≠ 0) (ht : t ≠ 0) :
    (lowerTriGL x z t hx ht) 0 1 = 0 :=
  TwoDimAlgebra.gl2Mk_0_1 x 0 z t _

@[simp] theorem lowerTriGL_10 (x z t : F) (hx : x ≠ 0) (ht : t ≠ 0) :
    (lowerTriGL x z t hx ht) 1 0 = z :=
  TwoDimAlgebra.gl2Mk_1_0 x 0 z t _

@[simp] theorem lowerTriGL_11 (x z t : F) (hx : x ≠ 0) (ht : t ≠ 0) :
    (lowerTriGL x z t hx ht) 1 1 = t :=
  TwoDimAlgebra.gl2Mk_1_1 x 0 z t _

end Helpers

section PolynomialSystem

variable {F : Type*} [Field F]

/-- Polynomial system `(\ref{SEAut3})` (`main.tex:1078–1089`, with the sharp `-\alpha_1 x` term in
the first equation) characterizing `g ∈ stabilizerMSC A` (equivalently, `A.Alg ≃ₙₐ[F] A.Alg`
via `algAutMulEquiv`). -/
theorem mem_stabilizerMSC_iff_poly (A : StructMatrix F) (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC A ↔
      let α₁ := A.α₁; let α₂ := A.α₂; let α₃ := A.α₃; let α₄ := A.α₄
      let β₁ := A.β₁; let β₂ := A.β₂; let β₃ := A.β₃; let β₄ := A.β₄
      let x := g 0 0; let y := g 0 1; let z := g 1 0; let t := g 1 1
      α₁ * x ^ 2 + ((α₂ + α₃) * z - α₁) * x + α₄ * z ^ 2 - β₁ * y = 0 ∧
      (α₁ * y + α₂ * (t - 1)) * x + (α₃ * z - β₂) * y + α₄ * t * z = 0 ∧
      (α₁ * y + α₃ * (t - 1)) * x + (α₂ * z - β₃) * y + α₄ * t * z = 0 ∧
      α₁ * y ^ 2 + ((α₂ + α₃) * t - β₄) * y + α₄ * (t ^ 2 - x) = 0 ∧
      β₄ * z ^ 2 + ((β₂ + β₃) * x - α₁) * z + β₁ * (x ^ 2 - t) = 0 ∧
      (β₄ * z + β₂ * (x - 1)) * t + (β₃ * y - α₂) * z + β₁ * x * y = 0 ∧
      (β₄ * z + β₃ * (x - 1)) * t + (β₂ * y - α₃) * z + β₁ * x * y = 0 ∧
      β₄ * t ^ 2 + ((β₂ + β₃) * y - β₄) * t + β₁ * y ^ 2 - α₄ * z = 0 := by
  dsimp only
  rw [mem_stabilizerMSC_iff, changeBasis_eq_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h2
    · linear_combination -h3
    · linear_combination -h4
    · linear_combination -h5
    · linear_combination -h6
    · linear_combination -h7
    · linear_combination -h8
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -e1
    · linear_combination -e2
    · linear_combination -e3
    · linear_combination -e4
    · linear_combination -e5
    · linear_combination -e6
    · linear_combination -e7
    · linear_combination -e8

/-- Disproof of the literal printed sign `+\alpha_1 x` in the first equation of `(\ref{SEAut3})`
(`main.tex:1080`): over `ℚ`, `g = 1` lies in `stabilizerMSC (A3_0 1 0 0)`, yet the printed
left-hand side evaluates to `2 ≠ 0`. -/
theorem disproof_seAut3_printed_sign :
    let A : StructMatrix ℚ := A3_0 1 0 0
    let g : GL (Fin 2) ℚ := 1
    g ∈ stabilizerMSC A ∧
    A.α₁ * g 0 0 ^ 2 + ((A.α₂ + A.α₃) * g 1 0 + A.α₁) * g 0 0 +
      A.α₄ * g 1 0 ^ 2 - A.β₁ * g 0 1 = 2 ∧
    A.α₁ * g 0 0 ^ 2 + ((A.α₂ + A.α₃) * g 1 0 + A.α₁) * g 0 0 +
      A.α₄ * g 1 0 ^ 2 - A.β₁ * g 0 1 ≠ 0 := by
  dsimp only
  have hval :
      (A3_0 (1 : ℚ) 0 0).α₁ * (1 : GL (Fin 2) ℚ) 0 0 ^ 2 +
        (((A3_0 (1 : ℚ) 0 0).α₂ + (A3_0 (1 : ℚ) 0 0).α₃) * (1 : GL (Fin 2) ℚ) 1 0 +
          (A3_0 (1 : ℚ) 0 0).α₁) * (1 : GL (Fin 2) ℚ) 0 0 +
        (A3_0 (1 : ℚ) 0 0).α₄ * (1 : GL (Fin 2) ℚ) 1 0 ^ 2 -
        (A3_0 (1 : ℚ) 0 0).β₁ * (1 : GL (Fin 2) ℚ) 0 1 = 2 := by
    rw [A3_0_def]
    simp only [Units.val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  exact ⟨one_mem _, hval, by rw [hval]; norm_num⟩

/-- Every algebra automorphism of `A.Alg` maps via `algAutMulEquiv A` to an element of
`stabilizerMSC A`, establishing the bijection between `A.Alg ≃ₙₐ[F] A.Alg` and the matrix
groups characterized below. -/
theorem algAut_iff_stabilizerMSC (A : StructMatrix F) (P : GL (Fin 2) F → Prop)
    (hP : ∀ g : GL (Fin 2) F, g ∈ stabilizerMSC A ↔ P g) (e : A.Alg ≃ₙₐ[F] A.Alg) :
    P (algAutMulEquiv A e).1 :=
  (hP _).mp (algAutMulEquiv A e).2

end PolynomialSystem

section CharNot23

variable {F : Type*} [Field F]

/-- Automorphism group of `As_{13}^1 = A13_0` (`main.tex:1098–1101`). -/
theorem mem_stabilizerMSC_A13_0 (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A13_0 : StructMatrix F) ↔ g 0 1 = 0 ∧ g 1 1 = g 0 0 ^ 2 := by
  rw [A13_0_def, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨e1, _, _, _, e5, _, _, _⟩
    exact ⟨by linear_combination -e1, by linear_combination -e5⟩
  · rintro ⟨hy, ht⟩
    rw [hy, ht]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Automorphism group of `As_3^2 = A3_0 1 0 0` (`main.tex:1111–1114`). -/
theorem mem_stabilizerMSC_As0_2 (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_0 (1 : F) 0 0) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by
  rw [A3_0_def, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨e1, _, _, e4, e5, _, _, _⟩
    have hy : g 0 1 = 0 := mul_self_eq_zero.mp (by linear_combination e4)
    exact ⟨gl2_x_eq_one_of_sq g hy (by linear_combination e1), hy, by linear_combination -e5⟩
  · rintro ⟨hx, hy, hz⟩; rw [hx, hy, hz]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Automorphism group of `As_3^3 = A3_0 1 0 1` (`main.tex:1121–1124`). -/
theorem mem_stabilizerMSC_As0_3 (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_0 (1 : F) 0 1) ↔ g 0 0 = 1 ∧ g 0 1 = 0 := by
  rw [A3_0_def, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨e1, _, _, e4, _, _, _, _⟩
    have hy : g 0 1 = 0 := mul_self_eq_zero.mp (by linear_combination e4)
    exact ⟨gl2_x_eq_one_of_sq g hy (by linear_combination e1), hy⟩
  · rintro ⟨hx, hy⟩; rw [hx, hy]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Automorphism group of `As_3^4 = A3_0 2⁻¹ 0 0` (`main.tex:1135–1138`) for `char F ≠ 2`. -/
theorem mem_stabilizerMSC_As0_4 [NeZero (2 : F)] (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_0 (2⁻¹ : F) 0 0) ↔ g 0 0 = 1 ∧ g 0 1 = 0 := by
  have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : F))
  rw [A3_0_def, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨e1, _, _, e4, _, _, _, _⟩
    have hy : g 0 1 = 0 :=
      mul_self_eq_zero.mp (by linear_combination 2 * e4 - g 0 1 ^ 2 * h2inv)
    exact ⟨gl2_x_eq_one_of_sq g hy
      (by linear_combination 2 * e1 - (g 0 0 ^ 2 - g 0 0) * h2inv), hy⟩
  · rintro ⟨hx, hy⟩; rw [hx, hy]
    refine ⟨by ring, by ring, by ring, by ring, ?_, by ring, by ring, by ring⟩
    linear_combination -g 1 0 * h2inv

/-- Automorphism group of `As_3^5(0) = A3_0 2⁻¹ 0 2⁻¹` (`main.tex:1157–1160`) for `char F ≠ 2`. -/
theorem mem_stabilizerMSC_As0_5_zero [NeZero (2 : F)] (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_0 (2⁻¹ : F) 0 (2⁻¹ : F)) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by
  have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : F))
  rw [A3_0_def, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨e1, _, _, e4, e5, _, _, _⟩
    have hy : g 0 1 = 0 :=
      mul_self_eq_zero.mp (by linear_combination 2 * e4 - g 0 1 ^ 2 * h2inv)
    have hx : g 0 0 = 1 :=
      gl2_x_eq_one_of_sq g hy (by linear_combination 2 * e1 - (g 0 0 ^ 2 - g 0 0) * h2inv)
    rw [hx] at e5
    exact ⟨hx, hy, by linear_combination 2 * e5 + g 1 0 * h2inv⟩
  · rintro ⟨hx, hy, hz⟩; rw [hx, hy, hz]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Automorphism group of `As_3^5(\alpha_4) = A3_0 2⁻¹ a₄ 2⁻¹` (`a₄ ≠ 0`, `main.tex:1161–1164`,
correcting the misprinted `0` for `\alpha_4` in line 1162) for `char F ≠ 2`. -/
theorem mem_stabilizerMSC_As0_5_nz [NeZero (2 : F)] {a₄ : F} (ha₄ : a₄ ≠ 0) (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_0 (2⁻¹ : F) a₄ (2⁻¹ : F)) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 ∧ (g 1 1 = 1 ∨ g 1 1 = -1) := by
  have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : F))
  rw [A3_0_def, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨e1, _, _, e4, e5, e6, _, e8⟩
    have hxz : (2 * g 0 0 - 1) * g 1 0 = 0 := by linear_combination 2 * e5 + g 1 0 * h2inv
    have hz : g 1 0 = 0 := by
      rcases mul_eq_zero.mp hxz with h2x | hz
      · exfalso; apply gl_det_ne_zero g
        linear_combination g 1 1 * h2x - 2 * e6 +
          ((g 0 0 - 1) * g 1 1 - g 0 1 * g 1 0) * h2inv
      · exact hz
    rw [hz] at e1 e8
    have hy : g 0 1 = 0 := by
      rcases mul_eq_zero.mp (by linear_combination e8 : g 0 1 * g 1 1 = 0) with hy | ht
      · exact hy
      · exfalso; apply gl_det_ne_zero g; rw [ht, hz]; ring
    have hx : g 0 0 = 1 :=
      gl2_x_eq_one_of_sq g hy (by linear_combination 2 * e1 - (g 0 0 ^ 2 - g 0 0) * h2inv)
    rw [hx, hy] at e4
    have ht_fac : (g 1 1 - 1) * (g 1 1 + 1) = 0 :=
      (mul_eq_zero.mp (by linear_combination e4 : a₄ * ((g 1 1 - 1) * (g 1 1 + 1)) =
        0)).resolve_left ha₄
    exact ⟨hx, hy, hz, (mul_eq_zero.mp ht_fac).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left⟩
  · rintro ⟨hx, hy, hz, ht | ht⟩ <;> rw [hx, hy, hz, ht] <;>
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end CharNot23

section Char2

variable {F : Type*} [Field F]

/-- Automorphism group of `As_{12,2}^1 = A12_2` (`main.tex:1175`). -/
theorem mem_stabilizerMSC_A12_2 (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A12_2 : StructMatrix F) ↔ g 0 1 = 0 ∧ g 1 1 = g 0 0 ^ 2 := by
  have h : (A12_2 : StructMatrix F) = A13_0 := by rw [A12_2_def, A13_0_def]
  rw [h]; exact mem_stabilizerMSC_A13_0 g

/-- Sharp automorphism group of `As_{11,2}^2(\beta_1) = A11_2 b₁` over a field of
characteristic 2 (fixing the erroneous printed formula `z = \beta_1 (x - 1)` in
`main.tex:1187`). -/
theorem mem_stabilizerMSC_A11_2 [CharP F 2] (b₁ : F) (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A11_2 b₁) ↔
      g 0 1 = 0 ∧ g 1 1 = 1 ∧ g 1 0 ^ 2 = b₁ * (g 0 0 ^ 2 + 1) := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [A11_2_def, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨_, e2, _, e4, e5, _, _, _⟩
    have hy : g 0 1 = 0 := by linear_combination -e4 + g 1 1 * g 0 1 * h2
    rw [hy] at e2
    have ht : g 1 1 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination e2 : g 0 0 * (g 1 1 - 1) = 0)).resolve_left
        (gl2_diag_ne_zero_of_zero g hy).1)
    rw [ht] at e5
    exact ⟨hy, ht, by linear_combination e5 - b₁ * g 0 0 ^ 2 * h2⟩
  · rintro ⟨hy, ht, hz2⟩; rw [hy, ht]
    refine ⟨?_, by ring, by ring, by ring, ?_, by ring, by ring, by ring⟩
    · linear_combination g 1 0 * g 0 0 * h2
    · linear_combination hz2 + b₁ * g 0 0 ^ 2 * h2

/-- Sharp automorphism group of `As_{6,2}^3 = A6_2 1 0` over a field of characteristic 2
(fixing the erroneous printed singleton `{I}` in `main.tex:1197`). -/
theorem mem_stabilizerMSC_As2_3 [CharP F 2] (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A6_2 (1 : F) 0) ↔ g 0 0 = 1 ∧ g 0 1 = 0 := by
  have h11 : (1 + 1 : F) = 0 := by
    linear_combination (by simpa using CharP.cast_eq_zero F 2 : (2 : F) = 0)
  rw [A6_2_def, h11, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨e1, _, _, e4, _, _, _, _⟩
    have hy : g 0 1 = 0 := mul_self_eq_zero.mp (by linear_combination e4)
    exact ⟨gl2_x_eq_one_of_sq g hy (by linear_combination e1), hy⟩
  · rintro ⟨hx, hy⟩; rw [hx, hy]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Sharp automorphism group of `As_{4,2}^4(\beta_1) = A4_2 1 b₁ 0` over a field of
characteristic 2 (fixing the erroneous printed formulas in `main.tex:1214` and `main.tex:1216`). -/
theorem mem_stabilizerMSC_As2_4 [CharP F 2] (b₁ : F) (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A4_2 (1 : F) b₁ 0) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 = 1 ∧ (g 1 0 = 0 ∨ g 1 0 = 1) := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have h11 : (1 + 1 : F) = 0 := by linear_combination h2
  rw [A4_2_def, h11, mem_stabilizerMSC_iff_poly]
  dsimp only
  constructor
  · rintro ⟨e1, e2, _, e4, e5, _, _, _⟩
    have hy_eq : g 0 1 * (g 0 1 - 1) = 0 := by linear_combination e4 - g 1 1 * g 0 1 * h2
    have hy : g 0 1 = 0 := by
      rcases mul_eq_zero.mp hy_eq with hy0 | hy1
      · exact hy0
      · exfalso
        have hy_one : g 0 1 = 1 := sub_eq_zero.mp hy1
        rw [hy_one] at e2; apply gl_det_ne_zero g; rw [hy_one]
        linear_combination e2 - g 1 0 * h2
    rw [hy] at e1 e2
    have hx : g 0 0 = 1 :=
      gl2_x_eq_one_of_sq g hy (by linear_combination e1 - g 1 0 * g 0 0 * h2)
    rw [hx] at e2 e5
    have ht : g 1 1 = 1 := by linear_combination e2
    rw [ht] at e5
    have hz : g 1 0 = 0 ∨ g 1 0 = 1 :=
      (mul_eq_zero.mp (by linear_combination e5 : g 1 0 * (g 1 0 - 1) =
        0)).imp id sub_eq_zero.mp
    exact ⟨hx, hy, ht, hz⟩
  · rintro ⟨hx, hy, ht, hz | hz⟩ <;> rw [hx, hy, ht, hz]
    · refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · refine ⟨by linear_combination h2, by ring, by ring, by ring,
        by ring, by ring, by ring, by ring⟩

/-- Automorphism group of `As_{3,2}^5 = A3_2 1 0 0` (`main.tex:1228`) in characteristic 2. -/
theorem mem_stabilizerMSC_As2_5 [CharP F 2] (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_2 (1 : F) 0 0) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by
  have h11 : (1 + 1 : F) = 0 := by
    linear_combination (by simpa using CharP.cast_eq_zero F 2 : (2 : F) = 0)
  have h : (A3_2 (1 : F) 0 0) = A3_0 (1 : F) 0 0 := by rw [A3_2_def, A3_0_def, h11, sub_self]
  rw [h]; exact mem_stabilizerMSC_As0_2 g

/-- Automorphism group of `As_{3,2}^6 = A3_2 1 0 1` (`main.tex:1236`) in characteristic 2. -/
theorem mem_stabilizerMSC_As2_6 [CharP F 2] (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_2 (1 : F) 0 1) ↔ g 0 0 = 1 ∧ g 0 1 = 0 := by
  have h11 : (1 + 1 : F) = 0 := by
    linear_combination (by simpa using CharP.cast_eq_zero F 2 : (2 : F) = 0)
  have h : (A3_2 (1 : F) 0 1) = A3_0 (1 : F) 0 1 := by rw [A3_2_def, A3_0_def, h11, sub_self]
  rw [h]; exact mem_stabilizerMSC_As0_3 g

end Char2

section Char3

variable {F : Type*} [Field F]

private theorem two_ne_zero_of_char3 [CharP F 3] : (2 : F) ≠ 0 := by
  intro h
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have h1 : (1 : F) = 0 := by linear_combination h3 - h
  exact one_ne_zero h1

private theorem two_inv_eq_two_of_char3 [CharP F 3] : (2⁻¹ : F) = 2 := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have h22 : (2 : F) * 2 = 1 := by linear_combination h3
  apply mul_left_cancel₀ (two_ne_zero_of_char3 (F := F))
  rw [mul_inv_cancel₀ (two_ne_zero_of_char3 (F := F)), h22]

/-- Sharp automorphism group of `As_{13,3}^1 = A13_3` (fixing the erroneous `t = 2 x^2` printed
in `main.tex:1251`). -/
theorem mem_stabilizerMSC_A13_3 (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A13_3 : StructMatrix F) ↔ g 0 1 = 0 ∧ g 1 1 = g 0 0 ^ 2 := by
  have h : (A13_3 : StructMatrix F) = A13_0 := by rw [A13_3_def, A13_0_def]
  rw [h]
  exact mem_stabilizerMSC_A13_0 g

/-- Sharp automorphism group of `As_{3,3}^2 = A3_3 1 0 0` (fixing the arbitrary `z` printed in
`main.tex:1262`). -/
theorem mem_stabilizerMSC_As3_2 (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_3 (1 : F) 0 0) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by
  have h : (A3_3 (1 : F) 0 0) = A3_0 (1 : F) 0 0 := by rw [A3_3_def, A3_0_def]
  rw [h]
  exact mem_stabilizerMSC_As0_2 g

/-- Sharp automorphism group of `As_{3,3}^3 = A3_3 1 0 1` (fixing the forced `z = 0` printed in
`main.tex:1272`). -/
theorem mem_stabilizerMSC_As3_3 (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_3 (1 : F) 0 1) ↔ g 0 0 = 1 ∧ g 0 1 = 0 := by
  have h : (A3_3 (1 : F) 0 1) = A3_0 (1 : F) 0 1 := by rw [A3_3_def, A3_0_def]
  rw [h]
  exact mem_stabilizerMSC_As0_3 g

/-- Sharp automorphism group of `As_{3,3}^4 = A3_3 2 0 0` in characteristic 3 (fixing the
erroneous `z = 1 + 2t` printed in `main.tex:1283`). -/
theorem mem_stabilizerMSC_As3_4 [CharP F 3] (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_3 (2 : F) 0 0) ↔ g 0 0 = 1 ∧ g 0 1 = 0 := by
  have : NeZero (2 : F) := ⟨two_ne_zero_of_char3⟩
  have h : (A3_3 (2 : F) 0 0) = A3_0 (2⁻¹ : F) 0 0 := by
    rw [A3_3_def, A3_0_def, two_inv_eq_two_of_char3]
  rw [h]
  exact mem_stabilizerMSC_As0_4 g

/-- Sharp automorphism group of `As_{3,3}^5(0) = A3_3 2 0 2` in characteristic 3 (fixing the
erroneous singleton `{I}` printed in `main.tex:1314`). -/
theorem mem_stabilizerMSC_As3_5_zero [CharP F 3] (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_3 (2 : F) 0 2) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by
  have : NeZero (2 : F) := ⟨two_ne_zero_of_char3⟩
  have h : (A3_3 (2 : F) 0 2) = A3_0 (2⁻¹ : F) 0 (2⁻¹ : F) := by
    rw [A3_3_def, A3_0_def, two_inv_eq_two_of_char3]
  rw [h]
  exact mem_stabilizerMSC_As0_5_zero g

/-- Sharp automorphism group of `As_{3,3}^5(\alpha_4) = A3_3 2 a₄ 2` (`a₄ ≠ 0`) in
characteristic 3 (fixing the erroneous `z` free and `t = 1` printed in `main.tex:1320`). -/
theorem mem_stabilizerMSC_As3_5_nz [CharP F 3] {a₄ : F} (ha₄ : a₄ ≠ 0) (g : GL (Fin 2) F) :
    g ∈ stabilizerMSC (A3_3 (2 : F) a₄ 2) ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 ∧ (g 1 1 = 1 ∨ g 1 1 = 2) := by
  have : NeZero (2 : F) := ⟨two_ne_zero_of_char3⟩
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have hneg1 : (-1 : F) = 2 := by linear_combination -h3
  have h : (A3_3 (2 : F) a₄ 2) = A3_0 (2⁻¹ : F) a₄ (2⁻¹ : F) := by
    rw [A3_3_def, A3_0_def, two_inv_eq_two_of_char3]
  rw [h, mem_stabilizerMSC_As0_5_nz ha₄ g, hneg1]

end Char3

section GF4Field

/-- The four-element field $\mathbb{F}_4 = \mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$,
represented by coordinate pairs `(c0, c1) : ZMod 2 × ZMod 2` encoding `c0 + c1 * α`. -/
@[ext] structure GF4 where
  /-- Constant-term coordinate in `ZMod 2`. -/
  c0 : ZMod 2
  /-- Coefficient of `α` in `ZMod 2`. -/
  c1 : ZMod 2
  deriving DecidableEq

namespace GF4

/-- The generator `α` of `GF4` satisfying `α ^ 2 = α + 1`. -/
@[expose] def alpha : GF4 := ⟨0, 1⟩

instance instField : Field GF4 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
  neg x := x
  sub x y := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
  mul x y := ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1⟩
  inv x := ⟨x.c0 + x.c1, x.c1⟩
  nsmul n x := ⟨(n : ZMod 2) * x.c0, (n : ZMod 2) * x.c1⟩
  zsmul n x := ⟨(n : ZMod 2) * x.c0, (n : ZMod 2) * x.c1⟩
  natCast n := ⟨(n : ZMod 2), 0⟩
  intCast n := ⟨(n : ZMod 2), 0⟩
  qsmul := _
  nnqsmul := _
  nsmul_zero := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  nsmul_succ n x := by
    ext
    · change ((n + 1 : ℕ) : ZMod 2) * x.c0 = (n : ZMod 2) * x.c0 + x.c0; push_cast; ring
    · change ((n + 1 : ℕ) : ZMod 2) * x.c1 = (n : ZMod 2) * x.c1 + x.c1; push_cast; ring
  zsmul_zero' := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  zsmul_succ' n x := by
    ext
    · change (((n + 1 : ℕ) : ℤ) : ZMod 2) * x.c0 = ((n : ℤ) : ZMod 2) * x.c0 + x.c0
      push_cast; ring
    · change (((n + 1 : ℕ) : ℤ) : ZMod 2) * x.c1 = ((n : ℤ) : ZMod 2) * x.c1 + x.c1
      push_cast; ring
  zsmul_neg' n x := by
    have h : ∀ a : ZMod 2, -a = a := by decide
    ext
    · change (Int.negSucc n : ZMod 2) * x.c0 = (((n + 1 : ℕ) : ℤ) : ZMod 2) * x.c0
      rw [Int.cast_negSucc, Int.cast_natCast, h]
    · change (Int.negSucc n : ZMod 2) * x.c1 = (((n + 1 : ℕ) : ℤ) : ZMod 2) * x.c1
      rw [Int.cast_negSucc, Int.cast_natCast, h]
  add_assoc := by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      fin_cases c0 <;> fin_cases c1 <;> rfl
  zero_add := by rintro ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> rfl
  add_zero := by rintro ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> rfl
  add_comm := by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> rfl
  neg_add_cancel := by rintro ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> rfl
  mul_assoc := by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      fin_cases c0 <;> fin_cases c1 <;> rfl
  one_mul := by rintro ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> rfl
  mul_one := by rintro ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> rfl
  mul_comm := by
    rintro ⟨a0, a1⟩ ⟨b0,
      b1⟩; fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> rfl
  left_distrib := by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      fin_cases c0 <;> fin_cases c1 <;> rfl
  right_distrib := by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      fin_cases c0 <;> fin_cases c1 <;> rfl
  zero_mul := by rintro ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> rfl
  mul_zero := by rintro ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> rfl
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
  mul_inv_cancel := by
    rintro ⟨a0, a1⟩ h; fin_cases a0 <;> fin_cases a1 <;> first | exact absurd rfl h | rfl
  inv_zero := rfl
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ZMod 2) = (n : ZMod 2) + 1; push_cast; rfl
    · rfl
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    ext
    · change (Int.negSucc n : ZMod 2) = ((n + 1 : ℕ) : ZMod 2)
      rw [Int.cast_negSucc]
      exact (by decide : ∀ x : ZMod 2, -x = x) _
    · rfl

instance instCharP : CharP GF4 2 := by
  refine ⟨fun n ↦ ?_⟩
  constructor
  · intro h
    have h0 : (n : ZMod 2) = 0 := congrArg GF4.c0 h
    exact (ZMod.natCast_eq_zero_iff n 2).mp h0
  · intro hd
    ext
    · change (n : ZMod 2) = 0
      exact (ZMod.natCast_eq_zero_iff n 2).mpr hd
    · rfl

@[simp] theorem alpha_ne_zero : alpha ≠ 0 := by decide
@[simp] theorem alpha_ne_one : alpha ≠ 1 := by decide
@[simp] theorem alpha_sq : alpha ^ 2 = alpha + 1 := by decide

end GF4

end GF4Field

section DisproofsAndWitnesses

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem gl2_ne_one_of_10 {F : Type*} [Field F] {g : GL (Fin 2) F} (h : g 1 0 ≠ 0) :
    g ≠ 1 := fun heq ↦ h (by
  have hv : (g : Matrix (Fin 2) (Fin 2) F) = 1 := congrArg Units.val heq
  simpa [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] using congrFun (congrFun hv 1) 0)

private theorem gl2_ne_one_of_11 {F : Type*} [Field F] {g : GL (Fin 2) F} (h : g 1 1 ≠ 1) :
    g ≠ 1 := fun heq ↦ h (by
  have hv : (g : Matrix (Fin 2) (Fin 2) F) = 1 := congrArg Units.val heq
  simpa [Matrix.one_apply_eq] using congrFun (congrFun hv 1) 1)

private theorem exists_alg_aut_ne_refl {F : Type*} [Field F] {A : StructMatrix F}
    {g : GL (Fin 2) F} (hg : g ∈ stabilizerMSC A) (hne : g ≠ 1) :
    ∃ e : A.Alg ≃ₙₐ[F] A.Alg, e ≠ NonUnitalAlgEquiv.refl F _ := by
  refine ⟨(algAutMulEquiv A).symm ⟨g, hg⟩, fun h ↦ hne ?_⟩
  have h1 : algAutMulEquiv A ((algAutMulEquiv A).symm ⟨g, hg⟩) = 1 := by
    rw [h]; exact map_one _
  exact congrArg Subtype.val (by simpa using h1 : (⟨g, hg⟩ : stabilizerMSC A) = 1)

/-- Disproof of the printed formula for `Aut(As_{11,2}^2)` (`main.tex:1187`): over `GF4`, with
`b₁ = α`, the matrix `[[α, 0], [b₁ * (α - 1), 1]]` from the printed formula is not an
automorphism, whereas `[[α, 0], [α, 1]]` is an automorphism outside the printed set. -/
theorem disproof_char2_aut_As11_2 :
    ∃ (b₁ : GF4) (g₁ g₂ : GL (Fin 2) GF4),
      (g₁ 0 1 = 0 ∧ g₁ 1 1 = 1 ∧ g₁ 1 0 = b₁ * (g₁ 0 0 - 1) ∧
        g₁ ∉ stabilizerMSC (A11_2 b₁)) ∧
      (g₂ ∈ stabilizerMSC (A11_2 b₁) ∧ g₂ 1 0 ≠ b₁ * (g₂ 0 0 - 1)) := by
  let g₁ := lowerTriGL GF4.alpha (GF4.alpha * (GF4.alpha - 1)) 1 GF4.alpha_ne_zero one_ne_zero
  let g₂ := lowerTriGL GF4.alpha GF4.alpha 1 GF4.alpha_ne_zero one_ne_zero
  refine ⟨GF4.alpha, g₁, g₂, ⟨lowerTriGL_01 .., lowerTriGL_11 .., ?_, ?_⟩, ?_, ?_⟩
  · simp only [g₁, lowerTriGL_00, lowerTriGL_10]
  · rw [mem_stabilizerMSC_A11_2]
    rintro ⟨_, _, h⟩
    simp only [g₁, lowerTriGL_00, lowerTriGL_10] at h
    exact (by decide : (GF4.alpha * (GF4.alpha - 1)) ^ 2 ≠ GF4.alpha * (GF4.alpha ^ 2 + 1)) h
  · rw [mem_stabilizerMSC_A11_2]
    refine ⟨lowerTriGL_01 .., lowerTriGL_11 .., ?_⟩
    simp only [g₂, lowerTriGL_00, lowerTriGL_10]
    decide
  · simp only [g₂, lowerTriGL_00, lowerTriGL_10]
    decide

/-- Disproof of the printed formula `Aut(As_{6,2}^3) = {I}` (`main.tex:1197`): over `ZMod 2`,
`[[1, 0], [1, 1]]` is a non-identity automorphism of `A6_2 1 0`. -/
theorem disproof_char2_aut_As6_2 :
    ∃ g : GL (Fin 2) (ZMod 2), g ∈ stabilizerMSC (A6_2 (1 : ZMod 2) 0) ∧ g ≠ 1 := by
  refine ⟨lowerTriGL (1 : ZMod 2) 1 1 one_ne_zero one_ne_zero, ?_,
    gl2_ne_one_of_10 (by rw [lowerTriGL_10]; exact one_ne_zero)⟩
  rw [mem_stabilizerMSC_As2_3]
  exact ⟨lowerTriGL_00 .., lowerTriGL_01 ..⟩

/-- Disproof of the printed formula for `Aut(As_{4,2}^4(0))` (`main.tex:1214`): over `GF4`,
neither `[[α, 0], [0, 1]]` nor `[[1, 0], [α, 1]]` is an automorphism of `A4_2 1 0 0`. -/
theorem disproof_char2_aut_As4_2_zero :
    (∃ g : GL (Fin 2) GF4,
      g 0 1 = 0 ∧ g 1 1 = 1 ∧ g 1 0 = 0 ∧
      g ∉ stabilizerMSC (A4_2 (1 : GF4) 0 0)) ∧
    (∃ g : GL (Fin 2) GF4,
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 = 1 ∧
      g ∉ stabilizerMSC (A4_2 (1 : GF4) 0 0)) := by
  constructor
  · refine ⟨lowerTriGL GF4.alpha 0 1 GF4.alpha_ne_zero one_ne_zero,
      lowerTriGL_01 .., lowerTriGL_11 .., lowerTriGL_10 .., ?_⟩
    rw [mem_stabilizerMSC_As2_4]
    rintro ⟨hx, _⟩
    rw [lowerTriGL_00] at hx
    exact GF4.alpha_ne_one hx
  · refine ⟨lowerTriGL 1 GF4.alpha 1 one_ne_zero one_ne_zero,
      lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_11 .., ?_⟩
    rw [mem_stabilizerMSC_As2_4]
    rintro ⟨_, _, _, hz | hz⟩ <;> rw [lowerTriGL_10] at hz
    · exact GF4.alpha_ne_zero hz
    · exact GF4.alpha_ne_one hz

/-- Disproof of the printed formula for `Aut(As_{4,2}^4(\beta_1))` (`\beta_1 \neq 0`,
`main.tex:1216`): over `GF4`, with `b₁ = 1 ≠ 0`, `[[1, 0], [α, 1]]` is not an automorphism of
`A4_2 1 1 0`. -/
theorem disproof_char2_aut_As4_2_nz :
    ∃ (b₁ : GF4) (g : GL (Fin 2) GF4),
      b₁ ≠ 0 ∧ g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 = 1 ∧
      g ∉ stabilizerMSC (A4_2 (1 : GF4) b₁ 0) := by
  refine ⟨1, lowerTriGL 1 GF4.alpha 1 one_ne_zero one_ne_zero, one_ne_zero,
    lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_11 .., ?_⟩
  rw [mem_stabilizerMSC_As2_4]
  rintro ⟨_, _, _, hz | hz⟩ <;> rw [lowerTriGL_10] at hz
  · exact GF4.alpha_ne_zero hz
  · exact GF4.alpha_ne_one hz

/-- Disproof of the printed formula `Aut(As_{13,3}^1) = {[[x, 0], [z, 2x^2]]}` (`main.tex:1251`):
over `ZMod 3`, `[[1, 0], [0, 2]]` is not an automorphism of `A13_3`. -/
theorem disproof_char3_aut_As13_3 :
    ∃ g : GL (Fin 2) (ZMod 3),
      g 0 1 = 0 ∧ g 1 1 = 2 * g 0 0 ^ 2 ∧
      g ∉ stabilizerMSC (A13_3 : StructMatrix (ZMod 3)) := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  refine ⟨lowerTriGL (1 : ZMod 3) 0 2 one_ne_zero h2, lowerTriGL_01 .., ?_, ?_⟩
  · simp only [lowerTriGL_00, lowerTriGL_11]; decide
  · rw [mem_stabilizerMSC_A13_3]
    rintro ⟨_, ht⟩; rw [lowerTriGL_00, lowerTriGL_11] at ht
    exact (by decide : (2 : ZMod 3) ≠ 1 ^ 2) ht

/-- Disproof of the printed formula `Aut(As_{3,3}^2) = {[[1, 0], [z, t]] | t ≠ 0}`
(`main.tex:1262`): over `ZMod 3`, `[[1, 0], [1, 1]]` is not an automorphism of `A3_3 1 0 0`. -/
theorem disproof_char3_aut_As3_3_2 :
    ∃ g : GL (Fin 2) (ZMod 3),
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g ∉ stabilizerMSC (A3_3 (1 : ZMod 3) 0 0) := by
  refine ⟨lowerTriGL (1 : ZMod 3) 1 1 one_ne_zero one_ne_zero,
    lowerTriGL_00 .., lowerTriGL_01 .., ?_⟩
  rw [mem_stabilizerMSC_As3_2]
  rintro ⟨_, _, hz⟩
  rw [lowerTriGL_10] at hz
  exact one_ne_zero hz

/-- Disproof of the printed formula `Aut(As_{3,3}^3) = {[[1, 0], [0, t]] | t ≠ 0}`
(`main.tex:1272`): over `ZMod 3`, `[[1, 0], [1, 1]]` is an automorphism of `A3_3 1 0 1` with
nonzero `(1, 0)` entry. -/
theorem disproof_char3_aut_As3_3_3 :
    ∃ g : GL (Fin 2) (ZMod 3),
      g ∈ stabilizerMSC (A3_3 (1 : ZMod 3) 0 1) ∧ g 1 0 ≠ 0 := by
  refine ⟨lowerTriGL (1 : ZMod 3) 1 1 one_ne_zero one_ne_zero, ?_,
    by rw [lowerTriGL_10]; exact one_ne_zero⟩
  rw [mem_stabilizerMSC_As3_3]
  exact ⟨lowerTriGL_00 .., lowerTriGL_01 ..⟩

/-- Disproof of the printed formula `Aut(As_{3,3}^4) = {[[1, 0], [1 + 2t, t]] | t ≠ 0}`
(`main.tex:1283`): over `ZMod 3`, `[[1, 0], [0, 2]]` is an automorphism of `A3_3 2 0 0` while
`0 ≠ 1 + 2 * 2`. -/
theorem disproof_char3_aut_As3_3_4 :
    ∃ g : GL (Fin 2) (ZMod 3),
      g ∈ stabilizerMSC (A3_3 (2 : ZMod 3) 0 0) ∧ g 1 0 ≠ 1 + 2 * g 1 1 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  refine ⟨lowerTriGL (1 : ZMod 3) 0 2 one_ne_zero h2, ?_, ?_⟩
  · rw [mem_stabilizerMSC_As3_4]; exact ⟨lowerTriGL_00 .., lowerTriGL_01 ..⟩
  · simp only [lowerTriGL_10, lowerTriGL_11]; decide

/-- Disproof of the printed formula `Aut(As_{3,3}^{4,1}(0)) = {I}` (`main.tex:1314`): over
`ZMod 3`, `[[1, 0], [0, 2]]` is a non-identity automorphism of `A3_3 2 0 2`. -/
theorem disproof_char3_aut_As3_3_5_zero :
    ∃ g : GL (Fin 2) (ZMod 3),
      g ∈ stabilizerMSC (A3_3 (2 : ZMod 3) 0 2) ∧ g ≠ 1 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  refine ⟨lowerTriGL (1 : ZMod 3) 0 2 one_ne_zero h2, ?_,
    gl2_ne_one_of_11 (by rw [lowerTriGL_11]; decide)⟩
  rw [mem_stabilizerMSC_As3_5_zero]
  exact ⟨lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_10 ..⟩

/-- Disproof of the printed formula `Aut(As_{3,3}^{4,2}(\alpha_4)) = {[[1, 0], [z, 1]]}`
(`main.tex:1320`): over `ZMod 3`, with `a₄ = 1 ≠ 0`, `[[1, 0], [1, 1]]` is not an automorphism of
`A3_3 2 1 2`, whereas `[[1, 0], [0, 2]]` is an automorphism with `(1, 1)` entry `2 ≠ 1`. -/
theorem disproof_char3_aut_As3_3_5_nz :
    ∃ (a₄ : ZMod 3) (g₁ g₂ : GL (Fin 2) (ZMod 3)),
      a₄ ≠ 0 ∧
      (g₁ 0 0 = 1 ∧ g₁ 0 1 = 0 ∧ g₁ 1 1 = 1 ∧
        g₁ ∉ stabilizerMSC (A3_3 (2 : ZMod 3) a₄ 2)) ∧
      (g₂ ∈ stabilizerMSC (A3_3 (2 : ZMod 3) a₄ 2) ∧ g₂ 1 1 ≠ 1) := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  let g₁ := lowerTriGL (1 : ZMod 3) 1 1 one_ne_zero one_ne_zero
  let g₂ := lowerTriGL (1 : ZMod 3) 0 2 one_ne_zero h2
  refine ⟨1, g₁, g₂, one_ne_zero,
    ⟨lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_11 .., ?_⟩, ?_, ?_⟩
  · rw [mem_stabilizerMSC_As3_5_nz one_ne_zero]
    rintro ⟨_, _, hz, _⟩
    rw [lowerTriGL_10] at hz
    exact one_ne_zero hz
  · rw [mem_stabilizerMSC_As3_5_nz one_ne_zero]
    exact ⟨lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_10 .., Or.inr (lowerTriGL_11 ..)⟩
  · simp only [g₂, lowerTriGL_11]; decide

/-- Non-vacuity witness for Section 3.1 over `ℚ`: `As_3^5(1)` admits a non-trivial algebra
automorphism in `(A3_0 2⁻¹ 1 2⁻¹).Alg ≃ₙₐ[ℚ] (A3_0 2⁻¹ 1 2⁻¹).Alg` (corresponding to
`[[1, 0], [0, -1]]`) while excluding `[[1, 0], [0, 2]]`, which is an automorphism of `As_3^5(0)`. -/
theorem witness_section3_char0 :
    (∃ e : (A3_0 (2⁻¹ : ℚ) 1 2⁻¹).Alg ≃ₙₐ[ℚ] (A3_0 (2⁻¹ : ℚ) 1 2⁻¹).Alg,
      e ≠ NonUnitalAlgEquiv.refl ℚ _) ∧
    (∃ g : GL (Fin 2) ℚ,
      g ∈ stabilizerMSC (A3_0 (2⁻¹ : ℚ) 0 2⁻¹) ∧
      g ∉ stabilizerMSC (A3_0 (2⁻¹ : ℚ) 1 2⁻¹)) := by
  have hneg1 : (-1 : ℚ) ≠ 0 := by norm_num
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  refine ⟨exists_alg_aut_ne_refl
      ((mem_stabilizerMSC_As0_5_nz one_ne_zero
        (lowerTriGL (1 : ℚ) 0 (-1) one_ne_zero hneg1)).mpr
        ⟨lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_10 .., Or.inr (lowerTriGL_11 ..)⟩)
      (gl2_ne_one_of_11 (by rw [lowerTriGL_11]; norm_num)),
    ⟨lowerTriGL (1 : ℚ) 0 2 one_ne_zero h2, ?_, ?_⟩⟩
  · rw [mem_stabilizerMSC_As0_5_zero]
    exact ⟨lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_10 ..⟩
  · rw [mem_stabilizerMSC_As0_5_nz one_ne_zero]
    rintro ⟨_, _, _, ht | ht⟩ <;> (rw [lowerTriGL_11] at ht; norm_num at ht)

/-- Non-vacuity witness for Section 3.2 over `GF4` (characteristic 2): `As_{4,2}^4(1)` admits a
non-trivial involution in `(A4_2 1 1 0).Alg ≃ₙₐ[GF4] (A4_2 1 1 0).Alg`. -/
theorem witness_section3_char2 :
    ∃ e : (A4_2 (1 : GF4) 1 0).Alg ≃ₙₐ[GF4] (A4_2 (1 : GF4) 1 0).Alg,
      e ≠ NonUnitalAlgEquiv.refl GF4 _ :=
  exists_alg_aut_ne_refl
    ((mem_stabilizerMSC_As2_4 (1 : GF4)
      (lowerTriGL (1 : GF4) 1 1 one_ne_zero one_ne_zero)).mpr
      ⟨lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_11 .., Or.inr (lowerTriGL_10 ..)⟩)
    (gl2_ne_one_of_10 (by rw [lowerTriGL_10]; exact one_ne_zero))

/-- Non-vacuity witness for Section 3.3 over `ZMod 3` (characteristic 3): `As_{3,3}^5(1)` admits a
non-trivial algebra automorphism in `(A3_3 2 1 2).Alg ≃ₙₐ[ZMod 3] (A3_3 2 1 2).Alg`. -/
theorem witness_section3_char3 :
    ∃ e : (A3_3 (2 : ZMod 3) 1 2).Alg ≃ₙₐ[ZMod 3] (A3_3 (2 : ZMod 3) 1 2).Alg,
      e ≠ NonUnitalAlgEquiv.refl (ZMod 3) _ :=
  exists_alg_aut_ne_refl
    ((mem_stabilizerMSC_As3_5_nz one_ne_zero
      (lowerTriGL (1 : ZMod 3) 0 2 one_ne_zero (by decide))).mpr
      ⟨lowerTriGL_00 .., lowerTriGL_01 .., lowerTriGL_10 .., Or.inr (lowerTriGL_11 ..)⟩)
    (gl2_ne_one_of_11 (by rw [lowerTriGL_11]; decide))

end DisproofsAndWitnesses

end Papers.arxiv_2307_09927
