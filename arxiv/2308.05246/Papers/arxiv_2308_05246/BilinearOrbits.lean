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
public import Papers.arxiv_2308_05246.Defs
public import Papers.arxiv_2308_05246.CanonicalModels

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Congruence Orbits of Invertible `2 × 2` Matrices under Automorphism Subgroups

Complete congruence-orbit classifications `(g, S) ↦ gᵀ S g` of invertible `2 × 2` bilinear-form
matrices over an arbitrary field `F` under `G₁`–`G₈`, `G_{6,0}`, and `Aut(A_{4,2})`, proved under
standard Lean axioms for `arXiv:2308.05246`.

## Main declarations

- `bilinOrbitEquiv_isInG5_iff`, `g6_zero_erratum_zmod2`.
- `exists_bilinOrbitEquiv_g1`, `bilinOrbitEquiv_g1_iff`, `exists_bilinOrbitEquiv_g2`,
  `bilinOrbitEquiv_g2_iff`, `exists_bilinOrbitEquiv_g3`, `bilinOrbitEquiv_g3_iff`,
  `exists_bilinOrbitEquiv_g4`, `bilinOrbitEquiv_g4_iff`, `exists_bilinOrbitEquiv_g5`,
  `bilinOrbitEquiv_g5_iff`, `exists_bilinOrbitEquiv_g6_zero`, `bilinOrbitEquiv_g6_zero_iff`,
  `exists_bilinOrbitEquiv_g6`, `bilinOrbitEquiv_g6_iff`, `exists_bilinOrbitEquiv_g7`,
  `bilinOrbitEquiv_g7_iff`, `exists_bilinOrbitEquiv_g8`, `bilinOrbitEquiv_g8_iff`,
  `exists_bilinOrbitEquiv_a42`, `bilinOrbitEquiv_a42_iff`.

## Source correspondence and errata

- `main.tex` Section 3: congruence orbits under `G₁`–`G₈`.
- At `β₁ = 0`, the four-family `G_{6,β₁}` list misses `[[0, 1], [1, 1]]` over `ZMod 2` and
  overlaps at `[[1, 0], [0, 1]]` (`g6_zero_erratum_zmod2`); `G6ZeroForm` handles `β₁ = 0`.
-/

public section

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section GroupOrbitTheorems

variable {F : Type*} [Field F]

private theorem congMat_gl2Mk_lower (g00 g10 g11 : F) (hg : g00 * g11 - 0 * g10 ≠ 0)
    (a b c d : F) :
    congMat (gl2Mk g00 0 g10 g11 hg).1 (mat2 a b c d) =
      mat2 (g00 ^ 2 * a + g00 * g10 * (b + c) + g10 ^ 2 * d) (g00 * g11 * b + g10 * g11 * d)
        (g00 * g11 * c + g10 * g11 * d) (g11 ^ 2 * d) := by
  rw [congMat_gl_lower (gl2Mk g00 0 g10 g11 hg) rfl]; simp

private theorem lower_diag_prod_ne_zero {a b c d : F} (hS : a * d - b * c ≠ 0)
    {g00 g10 g11 : F} (hg00 : g00 ≠ 0) (hg11 : g11 ≠ 0)
    (hz : g00 * g11 * b + g10 * g11 * d = 0 ∨ g00 * g11 * c + g10 * g11 * d = 0) :
    (g00 ^ 2 * a + g00 * g10 * (b + c) + g10 ^ 2 * d) * (g11 ^ 2 * d) ≠ 0 := by
  let g := gl2Mk g00 0 g10 g11 (by simpa using mul_ne_zero hg00 hg11)
  have hdet := (det_congMat_ne_zero_iff g (mat2 a b c d)).mpr (by rwa [mat2_det])
  rw [congMat_gl2Mk_lower, mat2_det] at hdet; rcases hz with h | h <;> simpa [h] using hdet

private theorem isInG5_gl2Neg_iff (h3 : (3 : F) = 0) (g : GL (Fin 2) F) :
    isInG5 (gl2Neg g) ↔ isInG4 g := by
  simp only [isInG5_iff, isInG4_iff, gl2Neg_0_1, gl2Neg_1_1, gl2Neg_0_0, neg_eq_zero, neg_sq]
  constructor <;> rintro ⟨h01, h11⟩ <;> exact ⟨h01, by linear_combination -h11 - g 0 0 ^ 2 * h3⟩

/-- In characteristic `3`, congruence orbits under `G₅` and `G₄` coincide via `g ↦ -g`. -/
theorem bilinOrbitEquiv_isInG5_iff (h3 : (3 : F) = 0) (S T : Matrix (Fin 2) (Fin 2) F) :
    BilinOrbitEquiv isInG5 S T ↔ BilinOrbitEquiv isInG4 S T := by
  have hnn (g : GL (Fin 2) F) : gl2Neg (gl2Neg g) = g :=
    Units.ext <| by rw [gl2Neg_val, gl2Neg_val, neg_neg]
  simp only [bilinOrbitEquiv_iff]; constructor
  · rintro ⟨g, hg, rfl⟩
    have h := (isInG5_gl2Neg_iff h3 (gl2Neg g)).mp; rw [hnn] at h
    exact ⟨gl2Neg g, h hg, by simp⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨gl2Neg g, (isInG5_gl2Neg_iff h3 g).mpr hg, by simp⟩

/-- Every invertible `2 × 2` matrix over `F` is `G₁`-congruent to a `G1Form` representative. -/
theorem exists_bilinOrbitEquiv_g1 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G1Form F, BilinOrbitEquiv isInG1 S r.toMatrix := by
  rw [← mat2_eta S] at hS ⊢; generalize S 0 0 = a, S 0 1 = b, S 1 0 = c, S 1 1 = d at hS ⊢
  rw [mat2_det] at hS; simp only [bilinOrbitEquiv_iff, isInG1_iff]
  by_cases hb : b ≠ 0
  · let g := gl2Mk 1 0 0 b⁻¹ (by simp [hb])
    have hgdet := (det_congMat_ne_zero_iff g (mat2 a b c d)).mpr (by rwa [mat2_det])
    rw [congMat_gl2Mk_lower, mat2_det] at hgdet
    have hdet' : a * (b⁻¹ ^ 2 * d) - b⁻¹ * c ≠ 0 := by
      simpa [inv_mul_cancel₀ hb, mul_comm] using hgdet
    refine ⟨.type1 a (b⁻¹ * c) (b⁻¹ ^ 2 * d) hdet', g, ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [congMat_gl2Mk_lower]; simp [inv_mul_cancel₀ hb, mul_comm]
  · push Not at hb; have had : a * d ≠ 0 := by simpa [hb] using hS
    by_cases hc : c ≠ 0
    · have had' : a * (c⁻¹ ^ 2 * d) ≠ 0 := mul_ne_zero (left_ne_zero_of_mul had)
        (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hc)) (right_ne_zero_of_mul had))
      refine ⟨.type2 a (c⁻¹ ^ 2 * d) had', gl2Mk 1 0 0 c⁻¹ (by simp [hc]), ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [congMat_gl2Mk_lower]; simp [hb, inv_mul_cancel₀ hc, mul_comm]
    · push Not at hc; exact ⟨.type3 a d had, 1, ⟨rfl, rfl, rfl⟩, by simp [hb, hc]⟩

/-- Exact `G₁`-congruence orbit characterization on `G1Form`. -/
theorem bilinOrbitEquiv_g1_iff (r₁ r₂ : G1Form F) :
    BilinOrbitEquiv isInG1 r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  simp only [bilinOrbitEquiv_iff, isInG1_iff]; rw [G1Form.sameOrbit_def]; constructor
  · rintro ⟨g, ⟨ha, hb, hc⟩, heq⟩
    have ht := (gl2_lower_entries_ne_zero hb).2
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨h00, h01, h10, h11⟩
    cases r₁ <;> cases r₂ <;> dsimp only <;>
      simp only [G1Form.toMatrix_type1, G1Form.toMatrix_type2, G1Form.toMatrix_type3,
        mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, ha, hc, one_pow, one_mul, mul_one, zero_mul,
        add_zero, zero_add, mul_zero] at h00 h01 h10 h11 ⊢
    all_goals try exact absurd h01 one_ne_zero
    all_goals try exact absurd h01.symm ht
    all_goals try exact absurd h10 one_ne_zero
    all_goals try exact absurd h10.symm ht
    · have ht1 : g 1 1 = 1 := h01.symm
      exact ⟨by rw [h00]; ring, by rw [h10, ht1, one_mul], by rw [h11, ht1]; ring⟩
    · have ht1 : g 1 1 = 1 := h10.symm; exact ⟨by rw [h00]; ring, by rw [h11, ht1]; ring⟩
    · exact ⟨by rw [h00]; ring, g 1 1, ht, h11⟩
  · intro h; cases r₁ <;> cases r₂ <;> dsimp only at h
    · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨1, ⟨rfl, rfl, rfl⟩, by simp⟩
    · rcases h with ⟨rfl, rfl⟩; exact ⟨1, ⟨rfl, rfl, rfl⟩, by simp⟩
    · rcases h with ⟨rfl, t, ht, rfl⟩
      exact ⟨gl2Mk 1 0 0 t (by simpa using ht), ⟨rfl, rfl, rfl⟩, by simp [congMat_gl2Mk_lower]⟩

/-- Every invertible `2 × 2` matrix over `F` is `G₂`-congruent to a `G2Form` representative. -/
theorem exists_bilinOrbitEquiv_g2 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G2Form F, BilinOrbitEquiv isInG2 S r.toMatrix := by
  rw [← mat2_eta S] at hS ⊢; generalize S 0 0 = a, S 0 1 = b, S 1 0 = c, S 1 1 = d at hS ⊢
  rw [mat2_det] at hS; simp only [bilinOrbitEquiv_iff, isInG2_iff]
  by_cases hd : d ≠ 0
  · let s := -b * d⁻¹; have hbd : b + s * d = 0 := by simp [s, mul_assoc, inv_mul_cancel₀ hd]
    by_cases hbc : c = b
    · have h01 : 1 * 1 * b + s * 1 * d = 0 := by linear_combination hbd
      have h00d := lower_diag_prod_ne_zero hS one_ne_zero one_ne_zero (Or.inl h01)
      refine ⟨.type2 _ d (by simpa using h00d), gl2Mk 1 0 s 1 (by simp), ⟨rfl, rfl⟩, ?_⟩
      rw [congMat_gl2Mk_lower]; simp [hbc, hbd]
    · have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc
      let t := (c - b)⁻¹; have ht : t ≠ 0 := inv_ne_zero hcb
      have h01 : 1 * t * b + s * t * d = 0 := by linear_combination t * hbd
      have h10 : 1 * t * c + s * t * d = 1 := by
        calc 1 * t * c + s * t * d = t * (c - b + (b + s * d)) := by ring
          _ = 1 := by rw [hbd, add_zero]; exact inv_mul_cancel₀ hcb
      have h00d := lower_diag_prod_ne_zero hS one_ne_zero ht (Or.inl h01)
      refine ⟨.type1 _ (t ^ 2 * d) h00d, gl2Mk 1 0 s t (by simpa using ht), ⟨rfl, rfl⟩, ?_⟩
      rw [congMat_gl2Mk_lower, G2Form.toMatrix_type1, mat2_eq_iff]
      exact ⟨rfl, h01.symm, h10.symm, rfl⟩
  · push Not at hd; have hbc0 : b * c ≠ 0 := by simpa [hd] using hS
    have hb0 := left_ne_zero_of_mul hbc0
    by_cases hbc : b + c ≠ 0
    · have hc1 : b⁻¹ * c + 1 ≠ 0 := by
        rw [show b⁻¹ * c + 1 = b⁻¹ * (b + c) by rw [mul_add, inv_mul_cancel₀ hb0, add_comm]]
        exact mul_ne_zero (inv_ne_zero hb0) hbc
      refine ⟨.type3 (b⁻¹ * c) (mul_ne_zero (inv_ne_zero hb0) (right_ne_zero_of_mul hbc0)) hc1,
        gl2Mk 1 0 (-a * (b + c)⁻¹) b⁻¹ (by simp [hb0]), ⟨rfl, rfl⟩, ?_⟩
      have h00 : 1 ^ 2 * a + 1 * (-a * (b + c)⁻¹) * (b + c) + (-a * (b + c)⁻¹) ^ 2 * d = 0 := by
        rw [hd, mul_zero, add_zero, one_pow, one_mul, one_mul, mul_assoc, inv_mul_cancel₀ hbc]
        ring
      rw [congMat_gl2Mk_lower, G2Form.toMatrix_type3, mat2_eq_iff]
      exact ⟨h00.symm, by simp [hd, inv_mul_cancel₀ hb0], by simp [hd], by simp [hd]⟩
    · push Not at hbc
      refine ⟨.type4 a, gl2Mk 1 0 0 b⁻¹ (by simp [hb0]), ⟨rfl, rfl⟩, ?_⟩
      rw [congMat_gl2Mk_lower]
      simp [hd, show c = -b by linear_combination hbc, inv_mul_cancel₀ hb0]

private theorem g2_tag {g : GL (Fin 2) F} (ha : g 0 0 = 1) (hb : g 0 1 = 0)
    {S T : Matrix (Fin 2) (Fin 2) F} (heq : T = congMat g.1 S) :
    T 1 1 = g 1 1 ^ 2 * S 1 1 ∧ T 0 1 - T 1 0 = g 1 1 * (S 0 1 - S 1 0) := by
  rw [congMat_gl_lower_iff hb] at heq
  exact ⟨heq.2.2.2, by linear_combination heq.2.1 - heq.2.2.1 + (S 0 1 - S 1 0) * g 1 1 * ha⟩

/-- Exact `G₂`-congruence orbit characterization on `G2Form`. -/
theorem bilinOrbitEquiv_g2_iff (r₁ r₂ : G2Form F) :
    BilinOrbitEquiv isInG2 r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  simp only [bilinOrbitEquiv_iff, isInG2_iff]; rw [G2Form.sameOrbit_def]; constructor
  · rintro ⟨g, ⟨ha, hb⟩, heq⟩
    have ht := (gl2_lower_entries_ne_zero hb).2; have ht2 := pow_ne_zero 2 ht
    obtain ⟨t11, tsub⟩ := g2_tag ha hb heq
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨h00, h01, h10, h11⟩
    cases r₁ <;> cases r₂ <;> dsimp only <;>
      simp only [G2Form.toMatrix_type1, G2Form.toMatrix_type2, G2Form.toMatrix_type3,
        G2Form.toMatrix_type4, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, ha, one_pow, one_mul,
        mul_zero, zero_add, add_zero, zero_sub, sub_self,
        add_neg_cancel] at t11 tsub h00 h01 h10 h11 ⊢
    all_goals try exact absurd t11.symm (mul_ne_zero ht2 (right_ne_zero_of_mul ‹_›))
    all_goals try exact absurd t11 (right_ne_zero_of_mul ‹_›)
    · rename_i a₁ d₁ had₁ _ _ _
      have hs : g 1 0 = 0 := (mul_eq_zero.mp (by linear_combination -h01)).resolve_left
        (mul_ne_zero ht (right_ne_zero_of_mul had₁))
      have ht1 : g 1 1 = 1 := by simpa [hs] using h10.symm
      exact ⟨by simpa [hs] using h00, by simpa [ht1] using h11⟩
    · exact absurd (by linear_combination tsub : g 1 1 = 0) ht
    · exact absurd (by linear_combination -tsub : (1 : F) = 0) one_ne_zero
    · rename_i a₁ d₁ had₁ _ _ _
      have hs : g 1 0 = 0 := (mul_eq_zero.mp (by linear_combination -h01)).resolve_left
        (mul_ne_zero ht (right_ne_zero_of_mul had₁))
      exact ⟨by simpa [hs] using h00, g 1 1, ht, h11⟩
    · have ht1 : g 1 1 = 1 := by simpa using h01.symm
      simpa [ht1] using h10
    · rename_i c₁ _ hc1 _
      exact absurd (by linear_combination -h10 + c₁ * h01 : c₁ + 1 = 0) hc1
    · rename_i _ c₂ _ hc2
      exact absurd (by linear_combination h10 + h01 : c₂ + 1 = 0) hc2
    · exact h00
  · intro h; cases r₁ <;> cases r₂ <;> dsimp only at h
    · rcases h with ⟨rfl, rfl⟩; exact ⟨1, ⟨rfl, rfl⟩, by simp⟩
    · rcases h with ⟨rfl, t, ht, rfl⟩
      exact ⟨gl2Mk 1 0 0 t (by simpa using ht), ⟨rfl, rfl⟩, by simp [congMat_gl2Mk_lower]⟩
    · subst h; exact ⟨1, ⟨rfl, rfl⟩, by simp⟩
    · subst h; exact ⟨1, ⟨rfl, rfl⟩, by simp⟩

/-- Every invertible `2 × 2` matrix over `F` is `G₃`-congruent to a `G3Form` representative. -/
theorem exists_bilinOrbitEquiv_g3 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G3Form F, BilinOrbitEquiv isInG3 S r.toMatrix := by
  rw [← mat2_eta S] at hS ⊢; generalize S 0 0 = a, S 0 1 = b, S 1 0 = c, S 1 1 = d at hS ⊢
  rw [mat2_det] at hS; simp only [bilinOrbitEquiv_iff, isInG3_iff]
  by_cases hd : d ≠ 0
  · let s := -b * d⁻¹
    have h01 : 1 * 1 * b + s * 1 * d = 0 := by simp [s, mul_assoc, inv_mul_cancel₀ hd]
    have h00d := lower_diag_prod_ne_zero hS one_ne_zero one_ne_zero (Or.inl h01)
    refine ⟨.type1 (a + s * (b + c) + s ^ 2 * d) (c + s * d) d (by simpa using h00d),
      gl2Mk 1 0 s 1 (by simp), ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [congMat_gl2Mk_lower, G3Form.toMatrix_type1, mat2_eq_iff]
    exact ⟨by ring, h01.symm, by ring, by ring⟩
  · push Not at hd; have hbc0 : b * c ≠ 0 := by simpa [hd] using hS
    by_cases hsum : b + c ≠ 0
    · refine ⟨.type2 b c hbc0 hsum, gl2Mk 1 0 (-a * (b + c)⁻¹) 1 (by simp), ⟨rfl, rfl, rfl⟩, ?_⟩
      have h00 : 1 ^ 2 * a + 1 * (-a * (b + c)⁻¹) * (b + c) + (-a * (b + c)⁻¹) ^ 2 * d = 0 := by
        rw [hd, mul_zero, add_zero, one_pow, one_mul, one_mul, mul_assoc, inv_mul_cancel₀ hsum]
        ring
      rw [congMat_gl2Mk_lower, G3Form.toMatrix_type2, mat2_eq_iff]
      exact ⟨h00.symm, by simp [hd], by simp [hd], by simp [hd]⟩
    · push Not at hsum
      exact ⟨.type3 a b (left_ne_zero_of_mul hbc0), 1, ⟨rfl, rfl, rfl⟩,
        by simp [hd, show c = -b by linear_combination hsum]⟩

/-- Exact `G₃`-congruence orbit characterization on `G3Form`. -/
theorem bilinOrbitEquiv_g3_iff (r₁ r₂ : G3Form F) :
    BilinOrbitEquiv isInG3 r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  simp only [bilinOrbitEquiv_iff, isInG3_iff]; rw [G3Form.sameOrbit_def]; constructor
  · rintro ⟨g, ⟨ha, hb, hd⟩, heq⟩
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨h00, h01, h10, h11⟩
    cases r₁ <;> cases r₂ <;>
      simp only [G3Form.toMatrix_type1, G3Form.toMatrix_type2, G3Form.toMatrix_type3,
        mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, ha, hd, one_pow, one_mul, mul_one, mul_zero,
        zero_add, add_zero, add_neg_cancel, mat2_eq_iff] at h00 h01 h10 h11 ⊢
    all_goals try exact absurd h11.symm (right_ne_zero_of_mul ‹_›)
    all_goals try exact absurd h11 (right_ne_zero_of_mul ‹_›)
    · rename_i a₁ c₁ d₁ had₁ _ _ _ _
      have hs : g 1 0 = 0 := (mul_eq_zero.mp h01.symm).resolve_right (right_ne_zero_of_mul had₁)
      simp [hs] at h00 h10; exact ⟨h00.symm, trivial, h10.symm, h11.symm⟩
    · exact ⟨trivial, h01.symm, h10.symm, trivial⟩
    · rename_i b₁ c₁ _ hsum₁ _ _ _
      exact absurd (by linear_combination -(h01 + h10) : b₁ + c₁ = 0) hsum₁
    · rename_i _ _ _ b₂ c₂ _ hsum₂
      exact absurd (by linear_combination h01 + h10 : b₂ + c₂ = 0) hsum₂
    · exact ⟨by simpa using h00.symm, h01.symm, by linear_combination -h10, trivial⟩
  · intro h; exact ⟨1, ⟨rfl, rfl, rfl⟩, by simp [h]⟩

/-- Every invertible `2 × 2` matrix over `F` is `G₄`-congruent to a `G4Form` representative. -/
theorem exists_bilinOrbitEquiv_g4 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G4Form F, BilinOrbitEquiv isInG4 S r.toMatrix := by
  obtain ⟨r, h⟩ := exists_bilinOrbitEquiv_g3 hS
  rcases (bilinOrbitEquiv_iff _ _ _).mp h with ⟨g, hg, heq⟩
  rcases (isInG3_iff g).mp hg with ⟨ha, hb, hd⟩
  exact ⟨r, (bilinOrbitEquiv_iff _ _ _).mpr ⟨g, (isInG4_iff g).mpr ⟨hb, by simp [ha, hd]⟩, heq⟩⟩

/-- Exact `G₄`-congruence orbit characterization on `G4Form`. -/
theorem bilinOrbitEquiv_g4_iff (r₁ r₂ : G4Form F) :
    BilinOrbitEquiv isInG4 r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  simp only [bilinOrbitEquiv_iff, isInG4_iff]; rw [G4Form.sameOrbit_def]; constructor
  · rintro ⟨g, ⟨hb, hd⟩, heq⟩
    have hp := (gl2_lower_entries_ne_zero hb).1; have hp4 := pow_ne_zero 2 (pow_ne_zero 2 hp)
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨h00, h01, h10, h11⟩
    cases r₁ <;> cases r₂ <;> dsimp only <;>
      simp only [G3Form.toMatrix_type1, G3Form.toMatrix_type2, G3Form.toMatrix_type3,
        mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, hd, mul_zero, zero_add, add_zero,
        add_neg_cancel] at h00 h01 h10 h11 ⊢
    all_goals try exact absurd h11.symm (mul_ne_zero hp4 (right_ne_zero_of_mul ‹_›))
    all_goals try exact absurd h11 (right_ne_zero_of_mul ‹_›)
    · rename_i a₁ c₁ d₁ had₁ _ _ _ _
      have hs : g 1 0 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h01.symm).resolve_right
        (right_ne_zero_of_mul had₁))).resolve_right (pow_ne_zero 2 hp)
      exact ⟨g 0 0, hp, by rw [h00, hs]; ring, by rw [h10, hs]; ring, by rw [h11]; ring⟩
    · exact ⟨g 0 0, hp, by rw [h01]; ring, by rw [h10]; ring⟩
    · rename_i b₁ c₁ _ hsum₁ _ _ _
      have hsum' : g 0 0 ^ 3 * (b₁ + c₁) = 0 := by linear_combination -(h01 + h10)
      exact absurd ((mul_eq_zero.mp hsum').resolve_left (pow_ne_zero 3 hp)) hsum₁
    · rename_i _ _ _ b₂ c₂ _ hsum₂
      exact absurd (by linear_combination h01 + h10 : b₂ + c₂ = 0) hsum₂
    · exact ⟨g 0 0, hp, h00, by rw [h01]; ring⟩
  · intro h
    let mkG4 (p : F) (hp : p ≠ 0) : GL (Fin 2) F :=
      gl2Mk p 0 0 (p ^ 2) (by simpa using mul_ne_zero hp (pow_ne_zero 2 hp))
    cases r₁ <;> cases r₂ <;> dsimp only at h <;> rcases h with ⟨p, hp, hrest⟩
    · rcases hrest with ⟨rfl, rfl, rfl⟩; refine ⟨mkG4 p hp, ⟨rfl, rfl⟩, ?_⟩
      simp only [mkG4, G3Form.toMatrix_type1, congMat_gl2Mk_lower, mat2_eq_iff]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · rcases hrest with ⟨rfl, rfl⟩; refine ⟨mkG4 p hp, ⟨rfl, rfl⟩, ?_⟩
      simp only [mkG4, G3Form.toMatrix_type2, congMat_gl2Mk_lower, mat2_eq_iff]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · rcases hrest with ⟨rfl, rfl⟩; refine ⟨mkG4 p hp, ⟨rfl, rfl⟩, ?_⟩
      simp only [mkG4, G3Form.toMatrix_type3, congMat_gl2Mk_lower, mat2_eq_iff]
      exact ⟨by ring, by ring, by ring, by ring⟩

/-- In characteristic `3`, every invertible `2 × 2` matrix over `F` is `G₅`-congruent to a
`G4Form` representative. -/
theorem exists_bilinOrbitEquiv_g5 (h3 : (3 : F) = 0) {S : Matrix (Fin 2) (Fin 2) F}
    (hS : S.det ≠ 0) :
    ∃ r : G4Form F, BilinOrbitEquiv isInG5 S r.toMatrix := by
  simpa only [bilinOrbitEquiv_isInG5_iff h3] using exists_bilinOrbitEquiv_g4 hS

/-- In characteristic `3`, exact `G₅`-congruence orbit characterization on `G4Form`. -/
theorem bilinOrbitEquiv_g5_iff (h3 : (3 : F) = 0) (r₁ r₂ : G4Form F) :
    BilinOrbitEquiv isInG5 r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  rw [bilinOrbitEquiv_isInG5_iff h3, bilinOrbitEquiv_g4_iff]

/-- Every invertible `2 × 2` matrix over `F` is `G_{6,0}`-congruent to a `G6ZeroForm`. -/
theorem exists_bilinOrbitEquiv_g6_zero {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G6ZeroForm F, BilinOrbitEquiv (isInG6 0) S r.toMatrix := by
  rw [← mat2_eta S] at hS ⊢; generalize S 0 0 = a, S 0 1 = b, S 1 0 = c, S 1 1 = d at hS ⊢
  rw [mat2_det] at hS; simp only [bilinOrbitEquiv_iff, isInG6_iff, zero_mul]
  by_cases hb : b ≠ 0
  · let g := gl2Mk b⁻¹ 0 0 1 (by simp [hb])
    have hgdet : (congMat g.1 (mat2 a b c d)).det ≠ 0 :=
      (det_congMat_ne_zero_iff g (mat2 a b c d)).mpr (by rwa [mat2_det])
    rw [congMat_gl2Mk_lower, mat2_det] at hgdet
    have hdet' : b⁻¹ ^ 2 * a * d - b⁻¹ * c ≠ 0 := by simpa [inv_mul_cancel₀ hb] using hgdet
    refine ⟨.type1 (b⁻¹ ^ 2 * a) (b⁻¹ * c) d hdet', g, ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [congMat_gl2Mk_lower]; simp [inv_mul_cancel₀ hb]
  · push Not at hb; have had : a * d ≠ 0 := by simpa [hb] using hS
    by_cases hc : c ≠ 0
    · have had' : c⁻¹ ^ 2 * a * d ≠ 0 := mul_ne_zero
        (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hc)) (left_ne_zero_of_mul had))
        (right_ne_zero_of_mul had)
      refine ⟨.type2 (c⁻¹ ^ 2 * a) d had', gl2Mk c⁻¹ 0 0 1 (by simp [hc]), ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [congMat_gl2Mk_lower]; simp [hb, inv_mul_cancel₀ hc]
    · push Not at hc; exact ⟨.type3 a d had, 1, ⟨rfl, rfl, rfl⟩, by simp [hb, hc]⟩

/-- Exact `G_{6,0}`-congruence orbit characterization on `G6ZeroForm`. -/
theorem bilinOrbitEquiv_g6_zero_iff (r₁ r₂ : G6ZeroForm F) :
    BilinOrbitEquiv (isInG6 0) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  simp only [bilinOrbitEquiv_iff, isInG6_iff, zero_mul]; rw [G6ZeroForm.sameOrbit_def]
  constructor
  · rintro ⟨g, ⟨hb, hc, hd⟩, heq⟩
    have hp := (gl2_lower_entries_ne_zero hb).1
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨h00, h01, h10, h11⟩
    cases r₁ <;> cases r₂ <;> dsimp only <;>
      simp only [G1Form.toMatrix_type1, G1Form.toMatrix_type2, G1Form.toMatrix_type3,
        mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, hc, hd, one_pow, one_mul, mul_one, zero_mul,
        add_zero, zero_add, mul_zero] at h00 h01 h10 h11 ⊢
    all_goals try exact absurd h01 one_ne_zero
    all_goals try exact absurd h01.symm hp
    all_goals try exact absurd h10 one_ne_zero
    all_goals try exact absurd h10.symm hp
    · have hp1 : g 0 0 = 1 := h01.symm
      exact ⟨by rw [h00, hp1]; ring, by rw [h10, hp1, one_mul], h11⟩
    · have hp1 : g 0 0 = 1 := h10.symm
      exact ⟨by rw [h00, hp1]; ring, h11⟩
    · exact ⟨h11, g 0 0, hp, by rw [h00]; ring⟩
  · intro h; cases r₁ <;> cases r₂ <;> dsimp only at h
    · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨1, ⟨rfl, rfl, rfl⟩, by simp⟩
    · rcases h with ⟨rfl, rfl⟩; exact ⟨1, ⟨rfl, rfl, rfl⟩, by simp⟩
    · rcases h with ⟨rfl, p, hp, rfl⟩
      exact ⟨gl2Mk p 0 0 1 (by simpa using hp), ⟨rfl, rfl, rfl⟩, by simp [congMat_gl2Mk_lower]⟩

/-- For `β₁ ≠ 0`, every invertible `2 × 2` matrix over `F` is `G_{6,β₁}`-congruent to a
`G6Form β₁` representative. -/
theorem exists_bilinOrbitEquiv_g6 {β₁ : F} (hβ : β₁ ≠ 0)
    {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G6Form β₁, BilinOrbitEquiv (isInG6 β₁) S r.toMatrix := by
  rw [← mat2_eta S] at hS ⊢; generalize S 0 0 = a, S 0 1 = b, S 1 0 = c, S 1 1 = d at hS ⊢
  rw [mat2_det] at hS; simp only [bilinOrbitEquiv_iff, isInG6_iff]
  by_cases hd : d = 0
  · have hbc : b * c ≠ 0 := by simpa [hd] using hS
    have hb := left_ne_zero_of_mul hbc
    refine ⟨.type4 (b⁻¹ ^ 2 * a + b⁻¹ * (β₁ * (b⁻¹ - 1)) * (b + c)) (b⁻¹ * c)
        (mul_ne_zero (inv_ne_zero hb) (right_ne_zero_of_mul hbc)),
      gl2Mk b⁻¹ 0 (β₁ * (b⁻¹ - 1)) 1 (by simp [hb]), ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [congMat_gl2Mk_lower, G6Form.toMatrix_type4, mat2_eq_iff]
    exact ⟨by simp [hd], by simp [hd, inv_mul_cancel₀ hb], by simp [hd], by simp [hd]⟩
  · by_cases hbd : b + β₁ * d ≠ 0
    · let p := β₁ * d * (b + β₁ * d)⁻¹
      have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero hβ hd) (inv_ne_zero hbd)
      have hp_eq : p * (b + β₁ * d) = β₁ * d := by simp [p, mul_assoc, inv_mul_cancel₀ hbd]
      have h01 : p * 1 * b + β₁ * (p - 1) * 1 * d = 0 := by linear_combination hp_eq
      have had' := lower_diag_prod_ne_zero hS hp one_ne_zero (Or.inl h01)
      refine ⟨.type1 (p ^ 2 * a + p * (β₁ * (p - 1)) * (b + c) + (β₁ * (p - 1)) ^ 2 * d)
          (p * c + β₁ * (p - 1) * d) d (by simpa using had'),
        gl2Mk p 0 (β₁ * (p - 1)) 1 (by simp [hp]), ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [congMat_gl2Mk_lower, G6Form.toMatrix_type1, mat2_eq_iff]
      exact ⟨rfl, h01.symm, by ring, by ring⟩
    · push Not at hbd; have hb_eq : b = -β₁ * d := by linear_combination hbd
      by_cases hcd : c + β₁ * d ≠ 0
      · let p := β₁ * d * (c + β₁ * d)⁻¹
        have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero hβ hd) (inv_ne_zero hcd)
        have hp_eq : p * (c + β₁ * d) = β₁ * d := by simp [p, mul_assoc, inv_mul_cancel₀ hcd]
        have h01 : p * 1 * b + β₁ * (p - 1) * 1 * d = -β₁ * d := by linear_combination p * hbd
        have h10 : p * 1 * c + β₁ * (p - 1) * 1 * d = 0 := by linear_combination hp_eq
        have had' := lower_diag_prod_ne_zero hS hp one_ne_zero (Or.inr h10)
        refine ⟨.type2 (p ^ 2 * a + p * (β₁ * (p - 1)) * (b + c) + (β₁ * (p - 1)) ^ 2 * d) d
            (by simpa using had'),
          gl2Mk p 0 (β₁ * (p - 1)) 1 (by simp [hp]), ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [congMat_gl2Mk_lower, G6Form.toMatrix_type2, mat2_eq_iff]
        exact ⟨rfl, h01.symm, h10.symm, by ring⟩
      · push Not at hcd; have hc_eq : c = -β₁ * d := by linear_combination hcd
        have hdet' : a * d - β₁ ^ 2 * d ^ 2 ≠ 0 := fun hz ↦
          hS (by rw [hb_eq, hc_eq]; linear_combination hz)
        exact ⟨.type3 a d hdet', 1, ⟨rfl, by simp, rfl⟩, by simp [hb_eq, hc_eq]⟩

private theorem g6_tag {β₁ : F} {g : GL (Fin 2) F}
    (hb : g 0 1 = 0) (hc : g 1 0 = β₁ * (g 0 0 - 1)) (hd : g 1 1 = 1)
    {S T : Matrix (Fin 2) (Fin 2) F} (heq : T = congMat g.1 S) :
    T 1 1 = S 1 1 ∧ T 0 1 + β₁ * T 1 1 = g 0 0 * (S 0 1 + β₁ * S 1 1) ∧
      T 1 0 + β₁ * T 1 1 = g 0 0 * (S 1 0 + β₁ * S 1 1) := by
  rw [congMat_gl_lower_iff hb] at heq
  exact ⟨by simpa [hd] using heq.2.2.2, by rw [heq.2.1, heq.2.2.2, hc, hd]; ring,
    by rw [heq.2.2.1, heq.2.2.2, hc, hd]; ring⟩

/-- In characteristic `2` (`β₁ ≠ 0`), exact `G_{6,β₁}`-congruence orbit characterization. -/
theorem bilinOrbitEquiv_g6_iff (h2 : (2 : F) = 0) {β₁ : F} (hβ : β₁ ≠ 0)
    (r₁ r₂ : G6Form β₁) :
    BilinOrbitEquiv (isInG6 β₁) r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  have hneg (x : F) : -x = x := by linear_combination -x * h2
  have h2x (x : F) : x + x = 0 := by linear_combination x * h2
  have hd_t3 {a d : F} (h : a * d - β₁ ^ 2 * d ^ 2 ≠ 0) : d ≠ 0 := fun hd0 ↦ h (by simp [hd0])
  simp only [bilinOrbitEquiv_iff, isInG6_iff]; rw [G6Form.sameOrbit_def]; constructor
  · rintro ⟨g, ⟨hb, hc, hd⟩, heq⟩
    have hp := (gl2_lower_entries_ne_zero hb).1
    have hβp {x y : F} (h : x * y ≠ 0) := mul_ne_zero hp (mul_ne_zero hβ (right_ne_zero_of_mul h))
    obtain ⟨t11, t01, t10⟩ := g6_tag hb hc hd heq
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨h00, h01, h10, h11⟩
    cases r₁ <;> cases r₂ <;> dsimp only <;>
      simp only [G6Form.toMatrix_type1, G6Form.toMatrix_type2, G6Form.toMatrix_type3,
        G6Form.toMatrix_type4, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, hc, hd, hneg, h2x,
        mul_one, one_mul, one_pow, mul_zero, zero_add, add_zero] at t11 t01 t10 h00 h01 h10 h11 ⊢
    all_goals try exact absurd t11.symm (right_ne_zero_of_mul ‹_›)
    all_goals try exact absurd t11 (right_ne_zero_of_mul ‹_›)
    all_goals try exact absurd t11.symm (hd_t3 ‹_›)
    all_goals try exact absurd t11 (hd_t3 ‹_›)
    all_goals try exact absurd t01.symm (hβp ‹_›)
    all_goals try exact absurd t01 (mul_ne_zero hβ (right_ne_zero_of_mul ‹_›))
    all_goals try exact absurd t10.symm (hβp ‹_›)
    all_goals try exact absurd t10 (mul_ne_zero hβ (right_ne_zero_of_mul ‹_›))
    · rename_i a₁ c₁ d₁ had₁ _ _ _ _
      have hp1 : g 0 0 = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp
        (by linear_combination -h01 : β₁ * d₁ * (g 0 0 - 1) = 0)).resolve_left
        (mul_ne_zero hβ (right_ne_zero_of_mul had₁))
      exact ⟨by rw [h00, hp1]; ring, by rw [h10, hp1]; ring, h11⟩
    · rename_i a₁ d₁ had₁ _ _ _
      have hp1 : g 0 0 = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp
        (by linear_combination -h10 : β₁ * d₁ * (g 0 0 - 1) = 0)).resolve_left
        (mul_ne_zero hβ (right_ne_zero_of_mul had₁))
      exact ⟨by rw [h00, hp1]; ring, h11⟩
    · rename_i a₁ d₁ _ _ _ _
      exact ⟨h11, g 0 0, hp, by linear_combination h00 + β₁ ^ 2 * d₁ * (g 0 0 - 1) ^ 2 * h2⟩
    · have hp1 : g 0 0 = 1 := h01.symm
      exact ⟨by rw [h00, hp1]; ring, by rw [h10, hp1]; ring⟩
  · intro h; cases r₁ <;> cases r₂ <;> dsimp only at h
    · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨1, ⟨rfl, by simp, rfl⟩, by simp⟩
    · rcases h with ⟨rfl, rfl⟩; exact ⟨1, ⟨rfl, by simp, rfl⟩, by simp⟩
    · rcases h with ⟨rfl, p, hp, rfl⟩; rename_i a d _ _
      refine ⟨gl2Mk p 0 (β₁ * (p - 1)) 1 (by simpa using hp), ⟨rfl, rfl, rfl⟩, ?_⟩
      simp only [G6Form.toMatrix_type3, congMat_gl2Mk_lower, mat2_eq_iff]
      exact ⟨by linear_combination β₁ ^ 2 * d * (p - 1) * h2, by ring, by ring, by ring⟩
    · rcases h with ⟨rfl, rfl⟩; exact ⟨1, ⟨rfl, by simp, rfl⟩, by simp⟩

/-- In characteristic `3`, every invertible `2 × 2` matrix over `F` is `G₇`-congruent to a
`G7Form` representative. -/
theorem exists_bilinOrbitEquiv_g7 (h3 : (3 : F) = 0) {S : Matrix (Fin 2) (Fin 2) F}
    (hS : S.det ≠ 0) :
    ∃ r : G7Form F, BilinOrbitEquiv isInG7 S r.toMatrix := by
  rw [← mat2_eta S] at hS ⊢; generalize S 0 0 = a, S 0 1 = b, S 1 0 = c, S 1 1 = d at hS ⊢
  rw [mat2_det] at hS; simp only [bilinOrbitEquiv_iff, isInG7_iff]
  by_cases hd : d = 0
  · have hbc : b * c ≠ 0 := by simpa [hd] using hS
    have hb := left_ne_zero_of_mul hbc
    refine ⟨.type4 (a + (1 + 2 * b⁻¹) * (b + c)) (b⁻¹ * c)
        (mul_ne_zero (inv_ne_zero hb) (right_ne_zero_of_mul hbc)),
      gl2Mk 1 0 (1 + 2 * b⁻¹) b⁻¹ (by simp [hb]), ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [congMat_gl2Mk_lower, G7Form.toMatrix_type4, mat2_eq_iff]
    exact ⟨by simp [hd], by simp [hd, inv_mul_cancel₀ hb], by simp [hd], by simp [hd]⟩
  · by_cases hbd : b + d ≠ 0
    · let t := (b + d) * d⁻¹; have ht : t ≠ 0 := mul_ne_zero hbd (inv_ne_zero hd)
      have htd : t * d = b + d := by simp [t, mul_assoc, inv_mul_cancel₀ hd]
      have h01 : 1 * t * b + (1 + 2 * t) * t * d = 0 := by
        linear_combination -t * htd + t ^ 2 * d * h3
      have had' := lower_diag_prod_ne_zero hS one_ne_zero ht (Or.inl h01)
      refine ⟨.type1 (a + (1 + 2 * t) * (b + c) + (1 + 2 * t) ^ 2 * d)
          (t * c + (1 + 2 * t) * t * d) (t ^ 2 * d) (by simpa using had'),
        gl2Mk 1 0 (1 + 2 * t) t (by simpa using ht), ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [congMat_gl2Mk_lower, G7Form.toMatrix_type1, mat2_eq_iff]
      exact ⟨by ring, h01.symm, by ring, rfl⟩
    · push Not at hbd; have hb_eq : b = -d := by linear_combination hbd
      by_cases hcd : c + d ≠ 0
      · let t := (c + d) * d⁻¹; have ht : t ≠ 0 := mul_ne_zero hcd (inv_ne_zero hd)
        have htd : t * d = c + d := by simp [t, mul_assoc, inv_mul_cancel₀ hd]
        have h01 : 1 * t * b + (1 + 2 * t) * t * d = -(t ^ 2 * d) := by
          linear_combination t * hbd + t ^ 2 * d * h3
        have h10 : 1 * t * c + (1 + 2 * t) * t * d = 0 := by
          linear_combination -t * htd + t ^ 2 * d * h3
        have had' := lower_diag_prod_ne_zero hS one_ne_zero ht (Or.inr h10)
        refine ⟨.type2 (a + (1 + 2 * t) * (b + c) + (1 + 2 * t) ^ 2 * d) (t ^ 2 * d)
            (by simpa using had'),
          gl2Mk 1 0 (1 + 2 * t) t (by simpa using ht), ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [congMat_gl2Mk_lower, G7Form.toMatrix_type2, mat2_eq_iff]
        exact ⟨by ring, h01.symm, h10.symm, rfl⟩
      · push Not at hcd; have hc_eq : c = -d := by linear_combination hcd
        have hdet' : d * (a - d) ≠ 0 := fun hz ↦ hS (by rw [hb_eq, hc_eq]; linear_combination hz)
        have h1_mem : (0 : F) = 1 + 2 * 1 := by linear_combination -h3
        exact ⟨.type3 a d hdet', 1, ⟨rfl, rfl, h1_mem⟩, by simp [hb_eq, hc_eq]⟩

private theorem g7_tag (h3 : (3 : F) = 0) {g : GL (Fin 2) F}
    (ha : g 0 0 = 1) (hb : g 0 1 = 0) (hc : g 1 0 = 1 + 2 * g 1 1)
    {S T : Matrix (Fin 2) (Fin 2) F} (heq : T = congMat g.1 S) :
    T 1 1 = g 1 1 ^ 2 * S 1 1 ∧ T 0 1 + T 1 1 = g 1 1 * (S 0 1 + S 1 1) ∧
      T 1 0 + T 1 1 = g 1 1 * (S 1 0 + S 1 1) := by
  rw [congMat_gl_lower_iff hb, ha, hc] at heq
  exact ⟨heq.2.2.2, by linear_combination heq.2.1 + heq.2.2.2 + g 1 1 ^ 2 * S 1 1 * h3,
    by linear_combination heq.2.2.1 + heq.2.2.2 + g 1 1 ^ 2 * S 1 1 * h3⟩

/-- In characteristic `3`, exact `G₇`-congruence orbit characterization on `G7Form`. -/
theorem bilinOrbitEquiv_g7_iff (h3 : (3 : F) = 0) (r₁ r₂ : G7Form F) :
    BilinOrbitEquiv isInG7 r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  have h1_mem : (0 : F) = 1 + 2 * 1 := by linear_combination -h3
  simp only [bilinOrbitEquiv_iff, isInG7_iff]; rw [G7Form.sameOrbit_def]; constructor
  · rintro ⟨g, ⟨ha, hb, hc⟩, heq⟩
    have ht := (gl2_lower_entries_ne_zero hb).2; have ht2 := pow_ne_zero 2 ht
    obtain ⟨t11, t01, t10⟩ := g7_tag h3 ha hb hc heq
    rw [congMat_gl_lower_iff hb] at heq; rcases heq with ⟨h00, h01, h10, h11⟩
    cases r₁ <;> cases r₂ <;> dsimp only <;>
      simp only [G7Form.toMatrix_type1, G7Form.toMatrix_type2, G7Form.toMatrix_type3,
        G7Form.toMatrix_type4, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, ha, one_pow,
        one_mul, mul_one, mul_zero, zero_add, add_zero,
        neg_add_cancel] at t11 t01 t10 h00 h01 h10 h11 ⊢
    all_goals try exact absurd t11.symm (mul_ne_zero ht2 (right_ne_zero_of_mul ‹_›))
    all_goals try exact absurd t11 (right_ne_zero_of_mul ‹_›)
    all_goals try exact absurd t11.symm (mul_ne_zero ht2 (left_ne_zero_of_mul ‹_›))
    all_goals try exact absurd t11 (left_ne_zero_of_mul ‹_›)
    all_goals try exact absurd t01.symm (mul_ne_zero ht (right_ne_zero_of_mul ‹_›))
    all_goals try exact absurd t01 (right_ne_zero_of_mul ‹_›)
    all_goals try exact absurd t10.symm (mul_ne_zero ht (right_ne_zero_of_mul ‹_›))
    all_goals try exact absurd t10 (right_ne_zero_of_mul ‹_›)
    · rename_i a₁ c₁ d₁ had₁ _ _ _ _
      have ht1 : g 1 1 = 1 := mul_left_cancel₀ (mul_ne_zero ht (right_ne_zero_of_mul had₁))
        (by linear_combination -t11 + t01 : g 1 1 * d₁ * g 1 1 = g 1 1 * d₁ * 1)
      have hc0 : g 1 0 = 0 := by rw [hc, ht1]; linear_combination h3
      exact ⟨by rw [h00, hc0]; ring, by rw [h10, ht1, hc0]; ring, by rw [h11, ht1]; ring⟩
    · rename_i a₁ d₁ had₁ _ _ _
      have ht1 : g 1 1 = 1 := mul_left_cancel₀ (mul_ne_zero ht (right_ne_zero_of_mul had₁))
        (by linear_combination -t11 + t10 : g 1 1 * d₁ * g 1 1 = g 1 1 * d₁ * 1)
      have hc0 : g 1 0 = 0 := by rw [hc, ht1]; linear_combination h3
      exact ⟨by rw [h00, hc0]; ring, by rw [h11, ht1]; ring⟩
    · rename_i a₁ d₁ _ _ _ _
      refine ⟨g 1 1, ht, ?_, h11⟩
      rw [hc] at h00; linear_combination h00 + g 1 1 ^ 2 * d₁ * h3
    · have ht1 : g 1 1 = 1 := h01.symm
      have hc0 : g 1 0 = 0 := by rw [hc, ht1]; linear_combination h3
      exact ⟨by rw [h00, hc0]; ring, by rw [h10, ht1, one_mul]⟩
  · intro h; cases r₁ <;> cases r₂ <;> dsimp only at h
    · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨1, ⟨rfl, rfl, h1_mem⟩, by simp⟩
    · rcases h with ⟨rfl, rfl⟩; exact ⟨1, ⟨rfl, rfl, h1_mem⟩, by simp⟩
    · rcases h with ⟨t, ht, rfl, rfl⟩; rename_i a d _ _
      refine ⟨gl2Mk 1 0 (1 + 2 * t) t (by simpa using ht), ⟨rfl, rfl, rfl⟩, ?_⟩
      simp only [G7Form.toMatrix_type3, congMat_gl2Mk_lower, mat2_eq_iff]
      exact ⟨by linear_combination -(t ^ 2 * d) * h3, by linear_combination -(t ^ 2 * d) * h3,
        by linear_combination -(t ^ 2 * d) * h3, trivial⟩
    · rcases h with ⟨rfl, rfl⟩; exact ⟨1, ⟨rfl, rfl, h1_mem⟩, by simp⟩

/-! ### Orbits under `G₈` and `Aut(A_{4,2})` -/

/-- Every invertible `2 × 2` matrix over `F` is `G₈`-congruent to a `G8Form` representative. -/
theorem exists_bilinOrbitEquiv_g8 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : G8Form F, BilinOrbitEquiv isInG8 S r.toMatrix :=
  ⟨⟨S 0 0, S 0 1, S 1 0, S 1 1, by rwa [← mat2_eta S, mat2_det] at hS⟩,
    (bilinOrbitEquiv_iff _ _ _).mpr ⟨1, (isInG8_iff 1).mpr ⟨rfl, rfl, rfl, Or.inl rfl⟩,
      by simp [mat2_eta]⟩⟩

/-- Exact `G₈`-congruence orbit characterization on `G8Form`. -/
theorem bilinOrbitEquiv_g8_iff (r₁ r₂ : G8Form F) :
    BilinOrbitEquiv isInG8 r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  simp only [bilinOrbitEquiv_iff, isInG8_iff, G8Form.toMatrix_eq]; rw [G8Form.sameOrbit_def]
  constructor
  · rintro ⟨g, ⟨ha, hb, hc, hd | hd⟩, heq⟩ <;> rw [congMat_gl_lower_iff hb] at heq <;>
      simp only [mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, ha, hc, hd] at heq
    · exact Or.inl ⟨by linear_combination heq.1, by linear_combination heq.2.1,
        by linear_combination heq.2.2.1, by linear_combination heq.2.2.2⟩
    · exact Or.inr ⟨by linear_combination heq.1, by linear_combination heq.2.1,
        by linear_combination heq.2.2.1, by linear_combination heq.2.2.2⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨1, ⟨rfl, rfl, rfl, Or.inl rfl⟩, by simp [h1, h2, h3, h4]⟩
    · exact ⟨gl2Mk 1 0 0 (-1) (by simp), ⟨rfl, rfl, rfl, Or.inr rfl⟩,
        by simp [congMat_gl2Mk_lower, h1, h2, h3, h4]⟩

/-- Every invertible `2 × 2` matrix over `F` is `Aut(A_{4,2})`-congruent to an `A42Form`. -/
theorem exists_bilinOrbitEquiv_a42 {S : Matrix (Fin 2) (Fin 2) F} (hS : S.det ≠ 0) :
    ∃ r : A42Form F, BilinOrbitEquiv isInAutA4_2 S r.toMatrix :=
  ⟨⟨S 0 0, S 0 1, S 1 0, S 1 1, by rwa [← mat2_eta S, mat2_det] at hS⟩,
    (bilinOrbitEquiv_iff _ _ _).mpr ⟨1, (isInAutA4_2_iff 1).mpr ⟨rfl, rfl, by simp, rfl⟩,
      by simp [mat2_eta]⟩⟩

/-- Exact `Aut(A_{4,2})`-congruence orbit characterization on `A42Form`. -/
theorem bilinOrbitEquiv_a42_iff (r₁ r₂ : A42Form F) :
    BilinOrbitEquiv isInAutA4_2 r₁.toMatrix r₂.toMatrix ↔ r₁.SameOrbit r₂ := by
  simp only [bilinOrbitEquiv_iff, isInAutA4_2_iff, G8Form.toMatrix_eq]; rw [A42Form.sameOrbit_def]
  constructor
  · rintro ⟨g, ⟨ha, hb, hsq, hd⟩, heq⟩
    have hc01 : g 1 0 = 0 ∨ g 1 0 = 1 :=
      (mul_eq_zero.mp (show g 1 0 * (g 1 0 - 1) = 0 by linear_combination hsq)).imp id
        sub_eq_zero.mp
    rcases hc01 with hc | hc <;> rw [congMat_gl_lower_iff hb] at heq <;>
      simp only [mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, ha, hc, hd] at heq
    · exact Or.inl ⟨by linear_combination heq.1, by linear_combination heq.2.1,
        by linear_combination heq.2.2.1, by linear_combination heq.2.2.2⟩
    · exact Or.inr ⟨by linear_combination heq.1, by linear_combination heq.2.1,
        by linear_combination heq.2.2.1, by linear_combination heq.2.2.2⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨1, ⟨rfl, rfl, by simp, rfl⟩, by simp [h1, h2, h3, h4]⟩
    · refine ⟨gl2Mk 1 0 1 1 (by simp), ⟨rfl, rfl, by simp, rfl⟩, ?_⟩
      rw [congMat_gl2Mk_lower, mat2_eq_iff]
      exact ⟨by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring, by rw [h4]; ring⟩

end GroupOrbitTheorems

section ErratumCounterexample

/-- Over `ZMod 2`, `[[0, 1], [1, 1]]` is invertible yet outside every `G_{6,0}`-congruence orbit
of `G6Form (0 : ZMod 2)`, while `G6Form.type1 1 0 1` and `G6Form.type2 1 1` coincide. -/
theorem g6_zero_erratum_zmod2 :
    let S : Matrix (Fin 2) (Fin 2) (ZMod 2) := mat2 0 1 1 1
    S.det ≠ 0 ∧ (∀ r : G6Form (0 : ZMod 2), ¬ BilinOrbitEquiv (isInG6 0) S r.toMatrix) ∧
      (G6Form.type1 (1 : ZMod 2) 0 1 one_ne_zero : G6Form (0 : ZMod 2)).toMatrix =
        (G6Form.type2 (1 : ZMod 2) 1 one_ne_zero : G6Form (0 : ZMod 2)).toMatrix := by
  refine ⟨by rw [mat2_det]; decide, fun r h ↦ ?_, by simp⟩
  rcases (bilinOrbitEquiv_iff _ _ _).mp h with ⟨g, hg, heq⟩
  rcases (isInG6_iff 0 g).mp hg with ⟨hb, hc, hd⟩
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hp1 : g 0 0 = 1 := (hz (g 0 0)).resolve_left (gl2_lower_entries_ne_zero hb).1
  rw [zero_mul] at hc; rw [congMat_gl_lower g hb] at heq
  simp only [hp1, hc, hd, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, one_pow, one_mul, zero_mul,
    add_zero, mul_one] at heq
  cases r <;> simp only [G6Form.toMatrix_type1, G6Form.toMatrix_type2, G6Form.toMatrix_type3,
      G6Form.toMatrix_type4, neg_zero, zero_mul, mat2_eq_iff] at heq <;>
    first | exact zero_ne_one heq.2.1 | exact zero_ne_one heq.2.2.2

end ErratumCounterexample

end Papers.arxiv_2308_05246
