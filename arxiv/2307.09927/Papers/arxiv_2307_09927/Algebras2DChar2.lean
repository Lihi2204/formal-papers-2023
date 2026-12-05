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

public import Papers.arxiv_2307_09927.Algebras2DChar2Reps
public import Papers.arxiv_2307_09927.Algebras2DChar2Unique
public import Papers.arxiv_2307_09927.Defs
public import Papers.arxiv_2307_09927.TraceInvariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras in Characteristic 2

This module proves `Theorem \ref{Char2}` (`main.tex`,
lines 351–467) over any field `F` with `[CharP F 2]`, unconditionally under standard Lean axioms.

## Main declarations

- `char2_exists_normalForm`: every nonzero `A : StructMatrix F` in characteristic 2 is
  `GL (Fin 2) F`-equivalent to a normal form satisfying `IsChar2NormalForm`.
- `char2_A1_2_equiv_iff`..`char2_A7_2_equiv_iff`: intra-family isomorphism criteria and rigidity
  theorems for `A1_2`..`A7_2`.
- `char2_classification`: every nontrivial two-dimensional `F`-algebra in characteristic 2 is
  isomorphic to a normal form in a unique `Char2Tag` class of `Theorem \ref{Char2}`.
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section Char2Helpers

private theorem structMatrix_inj' {F : Type*}
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ a₁' a₂' a₃' a₄' b₁' b₂' b₃' b₄' : F}
    (h : (⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄⟩ : StructMatrix F) =
      ⟨a₁', a₂', a₃', a₄', b₁', b₂', b₃', b₄'⟩) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ a₃ = a₃' ∧ a₄ = a₄' ∧
      b₁ = b₁' ∧ b₂ = b₂' ∧ b₃ = b₃' ∧ b₄ = b₄' := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {F : Type*} [Field F] [CharP F 2]

private theorem two_eq_zero' : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
private theorem neg_eq_self' (x : F) : -x = x := by
  have h2 := two_eq_zero' (F := F); linear_combination -x * h2

omit [CharP F 2] in
private theorem changeBasis_comp {g₁ g₂ : GL (Fin 2) F} {A B C : StructMatrix F}
    (h₁ : A.changeBasis g₁ = B) (h₂ : B.changeBasis g₂ = C) :
    A.changeBasis (g₁ * g₂) = C := by
  rw [← changeBasis_mul, h₁, h₂]

private theorem changeBasis_gLower_sym' (c d : F) (hd : d ≠ 0) (a₁ a₄ b₁ b₂ b₃ b₄ : F) :
    (⟨a₁, b₄, b₄, a₄, b₁, b₂, b₃, b₄⟩ : StructMatrix F).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (b₄ + c * a₄), d * (b₄ + c * a₄), d ^ 2 * a₄,
        (b₁ + c * (b₂ + b₃ - a₁) + c ^ 2 * b₄ + c ^ 3 * a₄) / d,
        b₂ + c ^ 2 * a₄, b₃ + c ^ 2 * a₄, d * (b₄ + c * a₄)⟩ := by
  have h2 := two_eq_zero' (F := F)
  rw [changeBasis_gLower]
  ext
  · linear_combination (c * b₄) * h2
  · rfl
  · rfl
  · rfl
  · field_simp [hd]; linear_combination -(c ^ 2 * b₄ + c ^ 3 * a₄) * h2
  · linear_combination -(c ^ 2 * a₄) * h2
  · linear_combination -(c ^ 2 * a₄) * h2
  · linear_combination -(d * c * a₄) * h2

private theorem char2_exists_rank2 {A : StructMatrix F} (hdet : A.traceDet ≠ 0) :
    ∃ B : StructMatrix F, IsChar2NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  have h2 := two_eq_zero' (F := F)
  obtain ⟨g, hr1, hr2, hl1, hl2⟩ := exists_rightTrace_1_0_leftTrace_0_1 hdet
  let B := A.changeBasis g
  rw [rightTrace₁_def] at hr1
  rw [rightTrace₂_def] at hr2
  rw [leftTrace₁_def] at hl1
  rw [leftTrace₂_def] at hl2
  have hβ₃ : B.β₃ = 1 + B.α₁ := by linear_combination hr1 - B.α₁ * h2
  have hβ₄ : B.β₄ = B.α₂ := by linear_combination hr2 - B.α₂ * h2
  have hβ₂ : B.β₂ = B.α₁ := by linear_combination hl1 - B.α₁ * h2
  have hα₃ : B.α₃ = 1 + B.α₂ := by linear_combination hl2 - hβ₄ - B.α₂ * h2
  have hBA : B = A1_2 B.α₁ B.α₂ B.α₄ B.β₁ := by
    rw [A1_2_def]
    exact StructMatrix.ext rfl rfl hα₃ rfl rfl hβ₂ hβ₃ hβ₄
  exact ⟨B, (isChar2NormalForm_iff B).mpr
    ⟨.a1, (inChar2Family_a1 B).mpr ⟨B.α₁, B.α₂, B.α₄, B.β₁, hBA⟩⟩, g, rfl⟩

private theorem rank1L_nf (a₁ a₄ b₁ b₂ b₄ : F) :
    ∃ B : StructMatrix F, IsChar2NormalForm B ∧
      ∃ g : GL (Fin 2) F,
        (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).changeBasis g = B := by
  have h2 := two_eq_zero' (F := F)
  by_cases ha₄ : a₄ ≠ 0
  · let c := b₄ / a₄; let num := b₁ + c * (1 + b₂) + c ^ 2 * b₄ + c ^ 3 * a₄
    have hzero : b₄ + c * a₄ = 0 := by
      rw [div_mul_cancel₀ b₄ ha₄]; linear_combination b₄ * h2
    by_cases hnum : num = 0
    · refine ⟨A3_2 (a₁ + c ^ 2 * a₄) a₄ (b₂ + c ^ 2 * a₄),
        (isChar2NormalForm_iff _).mpr ⟨.a3, (inChar2Family_a3 _).mpr ⟨_, _, _, rfl⟩⟩,
        gLower c 1 one_ne_zero, ?_⟩
      rw [changeBasis_gLower_sym', hzero, mul_zero, one_pow, one_mul, div_one, A3_2_def]
      have hsub : b₁ + c * (b₂ + (1 + a₁) - a₁) + c ^ 2 * b₄ + c ^ 3 * a₄ = 0 := by
        linear_combination hnum
      rw [hsub]; ext <;> ring
    · refine ⟨A2_2 (a₁ + c ^ 2 * a₄) (num ^ 2 * a₄) (b₂ + c ^ 2 * a₄),
        (isChar2NormalForm_iff _).mpr ⟨.a2, (inChar2Family_a2 _).mpr
          ⟨_, _, _, mul_ne_zero (pow_ne_zero 2 hnum) ha₄, rfl⟩⟩,
        gLower c num hnum, ?_⟩
      rw [changeBasis_gLower_sym', hzero, mul_zero, A2_2_def]
      have hnum' : b₁ + c * (b₂ + (1 + a₁) - a₁) + c ^ 2 * b₄ + c ^ 3 * a₄ = num := by
        dsimp [num]; ring
      rw [hnum', div_self hnum]; ext <;> ring
  · obtain rfl : a₄ = 0 := not_ne_iff.mp ha₄
    by_cases hb₄ : b₄ ≠ 0
    · refine ⟨A4_2 a₁ (b₁ * b₄) b₂,
        (isChar2NormalForm_iff _).mpr ⟨.a4, (inChar2Family_a4 _).mpr ⟨_, _, _, rfl⟩⟩,
        gLower 0 b₄⁻¹ (inv_ne_zero hb₄), ?_⟩
      rw [changeBasis_gLower_sym', A4_2_def]; ext <;> simp [inv_mul_cancel₀ hb₄]
    · obtain rfl : b₄ = 0 := not_ne_iff.mp hb₄
      by_cases hb₂ : b₂ ≠ 1
      · have h1b₂ : 1 + b₂ ≠ 0 := fun h0 ↦ hb₂ (by linear_combination h0 - h2)
        refine ⟨A3_2 a₁ 0 b₂,
          (isChar2NormalForm_iff _).mpr ⟨.a3, (inChar2Family_a3 _).mpr ⟨_, _, _, rfl⟩⟩,
          gLower (b₁ / (1 + b₂)) 1 one_ne_zero, ?_⟩
        rw [changeBasis_gLower_sym', A3_2_def]
        have hnum : b₁ + b₁ / (1 + b₂) * (b₂ + (1 + a₁) - a₁) = 0 := by
          have hd := div_mul_cancel₀ b₁ h1b₂
          linear_combination b₁ * h2 + hd
        ext <;> simp [hnum]
      · obtain rfl : b₂ = 1 := not_ne_iff.mp hb₂
        by_cases hb₁ : b₁ = 0
        · subst hb₁
          refine ⟨A3_2 a₁ 0 1,
            (isChar2NormalForm_iff _).mpr ⟨.a3, (inChar2Family_a3 _).mpr ⟨_, _, _, rfl⟩⟩, 1, ?_⟩
          rw [changeBasis_one, A3_2_def]
        · refine ⟨A2_2 a₁ 0 1,
            (isChar2NormalForm_iff _).mpr ⟨.a2_01, (inChar2Family_a2_01 _).mpr ⟨_, rfl⟩⟩,
            gLower 0 b₁ hb₁, ?_⟩
          rw [changeBasis_gLower_sym', A2_2_def]; ext <;> simp [div_self hb₁]

private theorem char2_exists_rank1L {A : StructMatrix F} (hdet : A.traceDet = 0)
    (hr : ¬ (A.rightTrace₁ = 0 ∧ A.rightTrace₂ = 0)) :
    ∃ B : StructMatrix F, IsChar2NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  have h2 := two_eq_zero' (F := F)
  have hv : (![A.rightTrace₁, A.rightTrace₂] : Fin 2 → F) ≠ 0 := fun h0 ↦
    hr ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩
  obtain ⟨g₁, hg₁0, hg₁1⟩ := exists_gl_covec_eq_e0 hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg₁0 hg₁1
  let A₁ := A.changeBasis g₁
  have hRA₁1 : A₁.rightTrace₁ = 1 := by rw [rightTrace₁_changeBasis]; linear_combination hg₁0
  have hRA₁2 : A₁.rightTrace₂ = 0 := by rw [rightTrace₂_changeBasis]; linear_combination hg₁1
  have hdetA₁ : A₁.traceDet = 0 := (A.traceDet_eq_zero_iff_of_changeBasis g₁).mpr hdet
  have hLA₁2 : A₁.leftTrace₂ = 0 := by
    rw [traceDet_def, hRA₁1, hRA₁2] at hdetA₁; linear_combination -hdetA₁
  rw [rightTrace₁_def] at hRA₁1
  rw [rightTrace₂_def] at hRA₁2
  rw [leftTrace₂_def] at hLA₁2
  have hβ₃ : A₁.β₃ = 1 + A₁.α₁ := by linear_combination hRA₁1 - A₁.α₁ * h2
  have hα₂ : A₁.α₂ = A₁.β₄ := by linear_combination hRA₁2 - A₁.β₄ * h2
  have hα₃ : A₁.α₃ = A₁.β₄ := by linear_combination hLA₁2 - A₁.β₄ * h2
  have hA₁ : A₁ = ⟨A₁.α₁, A₁.β₄, A₁.β₄, A₁.α₄, A₁.β₁, A₁.β₂, 1 + A₁.α₁, A₁.β₄⟩ :=
    StructMatrix.ext rfl hα₂ hα₃ rfl rfl rfl hβ₃ rfl
  obtain ⟨B, hBnf, g₂, hg₂⟩ := rank1L_nf A₁.α₁ A₁.α₄ A₁.β₁ A₁.β₂ A₁.β₄
  rw [← hA₁] at hg₂
  exact ⟨B, hBnf, g₁ * g₂, changeBasis_comp (B := A₁) rfl hg₂⟩

private theorem rank1R_nf (a₁ a₄ b₁ b₄ : F) :
    ∃ B : StructMatrix F, IsChar2NormalForm B ∧
      ∃ g : GL (Fin 2) F,
        (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).changeBasis g = B := by
  have h2 := two_eq_zero' (F := F)
  by_cases ha₄ : a₄ ≠ 0
  · let c := b₄ / a₄; let num := b₁ + c * (1 + a₁) + c ^ 2 * b₄ + c ^ 3 * a₄
    have hzero : b₄ + c * a₄ = 0 := by rw [div_mul_cancel₀ b₄ ha₄]; linear_combination b₄ * h2
    by_cases hnum : num = 0
    · refine ⟨A6_2 (a₁ + c ^ 2 * a₄) a₄,
        (isChar2NormalForm_iff _).mpr ⟨.a6, (inChar2Family_a6 _).mpr ⟨_, _, rfl⟩⟩,
        gLower c 1 one_ne_zero, ?_⟩
      rw [changeBasis_gLower_sym', hzero, mul_zero, one_pow, one_mul, div_one, A6_2_def]
      have hsub : b₁ + c * (1 + a₁ + a₁ - a₁) + c ^ 2 * b₄ + c ^ 3 * a₄ = 0 := by
        linear_combination hnum
      rw [hsub]; ext <;> ring
    · refine ⟨A5_2 (a₁ + c ^ 2 * a₄) (num ^ 2 * a₄),
        (isChar2NormalForm_iff _).mpr
          ⟨.a5, (inChar2Family_a5 _).mpr ⟨_, _, mul_ne_zero (pow_ne_zero 2 hnum) ha₄, rfl⟩⟩,
        gLower c num hnum, ?_⟩
      rw [changeBasis_gLower_sym', hzero, mul_zero, A5_2_def]
      have hnum' : b₁ + c * (1 + a₁ + a₁ - a₁) + c ^ 2 * b₄ + c ^ 3 * a₄ = num := by
        dsimp [num]; ring
      rw [hnum', div_self hnum]; ext <;> ring
  · obtain rfl : a₄ = 0 := not_ne_iff.mp ha₄
    by_cases hb₄ : b₄ ≠ 0
    · refine ⟨A7_2 a₁ (b₁ * b₄),
        (isChar2NormalForm_iff _).mpr ⟨.a7, (inChar2Family_a7 _).mpr ⟨_, _, rfl⟩⟩,
        gLower 0 b₄⁻¹ (inv_ne_zero hb₄), ?_⟩
      rw [changeBasis_gLower_sym', A7_2_def]; ext <;> simp [inv_mul_cancel₀ hb₄]
    · obtain rfl : b₄ = 0 := not_ne_iff.mp hb₄
      by_cases ha₁ : a₁ ≠ 1
      · have h1a₁ : 1 + a₁ ≠ 0 := fun h0 ↦ ha₁ (by linear_combination h0 - h2)
        refine ⟨A6_2 a₁ 0,
          (isChar2NormalForm_iff _).mpr ⟨.a6, (inChar2Family_a6 _).mpr ⟨_, _, rfl⟩⟩,
          gLower (b₁ / (1 + a₁)) 1 one_ne_zero, ?_⟩
        rw [changeBasis_gLower_sym', A6_2_def]
        have hnum : b₁ + b₁ / (1 + a₁) * (1 + a₁) = 0 := by
          have hd := div_mul_cancel₀ b₁ h1a₁
          linear_combination b₁ * h2 + hd
        ext <;> simp [hnum]
      · obtain rfl : a₁ = 1 := not_ne_iff.mp ha₁
        by_cases hb₁ : b₁ = 0
        · subst hb₁
          refine ⟨A6_2 (1 : F) 0,
            (isChar2NormalForm_iff _).mpr ⟨.a6, (inChar2Family_a6 _).mpr ⟨(1 : F), (0 : F), rfl⟩⟩,
            1, ?_⟩
          rw [changeBasis_one, A6_2_def]
        · refine ⟨A5_2 (1 : F) 0,
            (isChar2NormalForm_iff _).mpr ⟨.a5_10, (inChar2Family_a5_10 _).mpr rfl⟩,
            gLower 0 b₁ hb₁, ?_⟩
          rw [changeBasis_gLower_sym', A5_2_def]
          have h11' : (1 + 1 : F) = 0 := by linear_combination h2
          ext <;> simp [div_self hb₁, h11']

private theorem char2_exists_rank1R {A : StructMatrix F}
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0)
    (hl : ¬ (A.leftTrace₁ = 0 ∧ A.leftTrace₂ = 0)) :
    ∃ B : StructMatrix F, IsChar2NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  have h2 := two_eq_zero' (F := F)
  have hv : (![A.leftTrace₁, A.leftTrace₂] : Fin 2 → F) ≠ 0 := fun h0 ↦
    hl ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩
  obtain ⟨g₁, hg₁0, hg₁1⟩ := exists_gl_covec_eq_e0 hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg₁0 hg₁1
  let A₁ := A.changeBasis g₁
  have hRA₁1 : A₁.rightTrace₁ = 0 := by rw [rightTrace₁_changeBasis, hr1, hr2]; simp
  have hRA₁2 : A₁.rightTrace₂ = 0 := by rw [rightTrace₂_changeBasis, hr1, hr2]; simp
  have hLA₁1 : A₁.leftTrace₁ = 1 := by rw [leftTrace₁_changeBasis]; linear_combination hg₁0
  have hLA₁2 : A₁.leftTrace₂ = 0 := by rw [leftTrace₂_changeBasis]; linear_combination hg₁1
  rw [rightTrace₁_def] at hRA₁1
  rw [rightTrace₂_def] at hRA₁2
  rw [leftTrace₁_def] at hLA₁1
  rw [leftTrace₂_def] at hLA₁2
  have hβ₃ : A₁.β₃ = A₁.α₁ := by linear_combination hRA₁1 - A₁.α₁ * h2
  have hα₂ : A₁.α₂ = A₁.β₄ := by linear_combination hRA₁2 - A₁.β₄ * h2
  have hβ₂ : A₁.β₂ = 1 + A₁.α₁ := by linear_combination hLA₁1 - A₁.α₁ * h2
  have hα₃ : A₁.α₃ = A₁.β₄ := by linear_combination hLA₁2 - A₁.β₄ * h2
  have hA₁ : A₁ = ⟨A₁.α₁, A₁.β₄, A₁.β₄, A₁.α₄, A₁.β₁, 1 + A₁.α₁, A₁.α₁, A₁.β₄⟩ :=
    StructMatrix.ext rfl hα₂ hα₃ rfl rfl hβ₂ hβ₃ rfl
  obtain ⟨B, hBnf, g₂, hg₂⟩ := rank1R_nf A₁.α₁ A₁.α₄ A₁.β₁ A₁.β₄
  rw [← hA₁] at hg₂
  exact ⟨B, hBnf, g₁ * g₂, changeBasis_comp (B := A₁) rfl hg₂⟩

omit [CharP F 2] in
private theorem exists_idempotent_of_detV2_zero {A : StructMatrix F} (v : A.Alg) (hv : v ≠ 0)
    (hdet : detV2 A v.fst v.snd = 0) (hvsq : v * v ≠ 0) : ∃ u : A.Alg, u ≠ 0 ∧ u * u = u := by
  have hdet_eq : v.fst * (v * v).snd - v.snd * (v * v).fst = 0 := by
    rw [← detV2_eq_alg]; exact hdet
  have exists_scale : ∃ r : F, v * v = r • v := by
    by_cases hv0 : v.fst ≠ 0
    · refine ⟨(v * v).fst / v.fst, ?_⟩
      ext
      · rw [smul_fst]; exact (div_mul_cancel₀ _ hv0).symm
      · rw [smul_snd]; apply mul_left_cancel₀ hv0
        calc v.fst * (v * v).snd = v.snd * (v * v).fst := sub_eq_zero.mp hdet_eq
          _ = v.fst * ((v * v).fst / v.fst * v.snd) := by field_simp [hv0]
    · have hv0' : v.fst = 0 := not_ne_iff.mp hv0
      have hv1 : v.snd ≠ 0 := fun h1 ↦ hv (by ext <;> simp [hv0', h1])
      refine ⟨(v * v).snd / v.snd, ?_⟩
      ext
      · rw [smul_fst, hv0', mul_zero]; apply mul_left_cancel₀ hv1
        rw [mul_zero]; linear_combination -hdet_eq + (v * v).snd * hv0'
      · rw [smul_snd]; exact (div_mul_cancel₀ _ hv1).symm
  rcases exists_scale with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := fun hr0 ↦ hvsq (by rw [hr, hr0, zero_smul])
  refine ⟨r⁻¹ • v, smul_ne_zero (inv_ne_zero hr_ne) hv, ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hr, smul_smul, mul_assoc, inv_mul_cancel₀ hr_ne,
    mul_one]

private theorem char2_exists_rank0_idemp {A : StructMatrix F}
    (hl1 : A.leftTrace₁ = 0) (hl2 : A.leftTrace₂ = 0)
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0)
    (u : A.Alg) (hu : u ≠ 0) (huu : u * u = u) :
    ∃ B : StructMatrix F, IsChar2NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  have hex : ∃ g₁ : GL (Fin 2) F, g₁ 0 1 = u.fst ∧ g₁ 1 1 = u.snd := by
    by_cases hu1 : u.snd ≠ 0
    · exact ⟨gl2Mk 1 u.fst 0 u.snd (by simpa using hu1), gl2Mk_0_1 .., gl2Mk_1_1 ..⟩
    · have hu1' : u.snd = 0 := not_ne_iff.mp hu1
      have hu0 : u.fst ≠ 0 := fun h0 ↦ hu (by ext <;> simp [h0, hu1'])
      exact ⟨gl2Mk 0 u.fst 1 u.snd (by simpa using hu0), gl2Mk_0_1 .., gl2Mk_1_1 ..⟩
  rcases hex with ⟨g₁, hg10, hg11⟩
  let A₁ := A.changeBasis g₁
  let e := (A.changeBasisAlgEquiv g₁).symm
  have he2 : e A₁.e₂ = u := by
    ext
    · rw [A.changeBasisAlgEquiv_symm_apply_fst g₁ A₁.e₂, e₂_fst, e₂_snd, mul_zero, mul_one,
        zero_add]
      exact hg10
    · rw [A.changeBasisAlgEquiv_symm_apply_snd g₁ A₁.e₂, e₂_fst, e₂_snd, mul_zero, mul_one,
        zero_add]
      exact hg11
  have hsq : A₁.e₂ * A₁.e₂ = A₁.e₂ :=
    EquivLike.injective e (by rw [map_mul, he2]; exact huu)
  have hA₁α₄ : A₁.α₄ = 0 := by simpa [e₂_mul_e₂] using congrArg Alg.fst hsq
  have hA₁β₄ : A₁.β₄ = 1 := by simpa [e₂_mul_e₂] using congrArg Alg.snd hsq
  obtain ⟨hl1', hl2', hr1', hr2'⟩ :=
    (A.traces_eq_zero_iff_of_changeBasis g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
  obtain ⟨hβ₂, hα₃, hβ₃, hα₂⟩ := traceless_entries hl1' hl2' hr1' hr2'
  rw [neg_eq_self'] at hβ₂ hα₃ hβ₃ hα₂
  let a₁ := A₁.α₁; let b₁ := A₁.β₁
  have hA₁ : A₁ = ⟨a₁, 1, 1, 0, b₁, a₁, a₁, 1⟩ :=
    StructMatrix.ext rfl (hα₂.trans hA₁β₄) (hα₃.trans hA₁β₄) hA₁α₄ rfl hβ₂ hβ₃ hA₁β₄
  by_cases ha₁ : a₁ = 0
  · rw [ha₁, ← A11_2_def] at hA₁
    exact ⟨A11_2 b₁, (isChar2NormalForm_iff _).mpr ⟨.a11, (inChar2Family_a11 _).mpr ⟨b₁, rfl⟩⟩,
      g₁, hA₁⟩
  · let g₂ := gl2Mk a₁⁻¹ 0 0 1 (by simpa using inv_ne_zero ha₁)
    let B := A10_2 (b₁ / a₁ ^ 2)
    refine ⟨B, (isChar2NormalForm_iff B).mpr ⟨.a10, (inChar2Family_a10 B).mpr ⟨_, rfl⟩⟩,
      g₁ * g₂, ?_⟩
    refine changeBasis_comp (B := A₁) rfl ?_
    rw [hA₁]; dsimp [B]; rw [A10_2_def, changeBasis_eq_iff]
    simp only [g₂, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [ha₁]; ring)

private theorem char2_exists_rank0 {A : StructMatrix F}
    (hl1 : A.leftTrace₁ = 0) (hl2 : A.leftTrace₂ = 0)
    (hr1 : A.rightTrace₁ = 0) (hr2 : A.rightTrace₂ = 0)
    (hA : A ≠ StructMatrix.zero F) :
    ∃ B : StructMatrix F, IsChar2NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  have h2 := two_eq_zero' (F := F)
  by_cases hDet : NoNontrivDetV2 A
  · by_cases hQ : NoNontrivQForm A
    · let v : A.Alg := A.e₁
      have hdet : detV2 A v.fst v.snd ≠ 0 := (noNontrivDetV2_iff A).mp hDet 1 0 (Or.inl one_ne_zero)
      let q := qForm A v.fst v.snd; let w := v * v
      have hdet' : v.fst * w.snd - w.fst * v.snd ≠ 0 := by
        rw [mul_comm w.fst v.snd, ← detV2_eq_alg]; exact hdet
      let g₁ := gl2Mk v.fst w.fst v.snd w.snd hdet'; let A₁ := A.changeBasis g₁
      have hA₁ : A₁ = ⟨0, q, q, A₁.α₄, 1, 0, 0, -q⟩ :=
        changeBasis_of_basis_v_vsq hl1 hl2 hr1 hr2 v hdet
      let a₄ := A₁.α₄
      have ha₄ : a₄ ≠ 0 := fun ha0 ↦ by
        have hd := (noNontrivDetV2_iff A₁).mp ((noNontrivDetV2_changeBasis g₁ A).mpr hDet)
          0 1 (Or.inr one_ne_zero)
        change A₁.α₄ = 0 at ha0
        rw [hA₁, detV2_def] at hd; dsimp only at hd; rw [ha0] at hd; apply hd; ring
      have hq : q ≠ 0 := fun hqz ↦ by
        have hq0 := (noNontrivQForm_iff A₁).mp
          ((noNontrivQForm_changeBasis hl1 hl2 hr1 hr2 g₁).mpr hQ) 1 0 (Or.inl one_ne_zero)
        rw [hA₁, qForm_def] at hq0; dsimp only at hq0; rw [hqz] at hq0; apply hq0; ring
      have hsc := changeBasis_scale_A10_form q a₄ hq ha₄; rw [← hA₁] at hsc
      have hd : (a₄ / q ^ 2) * q⁻¹ - 0 * 0 ≠ 0 := by
        rw [mul_zero, sub_zero]
        exact mul_ne_zero (div_ne_zero ha₄ (pow_ne_zero 2 hq)) (inv_ne_zero hq)
      let g₂ := gl2Mk (a₄ / q ^ 2) 0 0 q⁻¹ hd; let b₁' := a₄ ^ 2 / q ^ 3; let B := A8_2 b₁'
      have hB_eq : A.changeBasis (g₁ * g₂) = B := by
        refine changeBasis_comp (B := A₁) rfl ?_; rwa [neg_eq_self', ← A8_2_def] at hsc
      have hDetB : NoNontrivDetV2 B := by rw [← hB_eq, noNontrivDetV2_changeBasis]; exact hDet
      have hQB : NoNontrivQForm B := by
        rw [← hB_eq, noNontrivQForm_changeBasis hl1 hl2 hr1 hr2]; exact hQ
      have hCond : A8_2Cond b₁' := by
        rw [a8_2Cond_iff]; intro t; apply mul_ne_zero
        · have hd := (noNontrivDetV2_iff B).mp hDetB t 1 (Or.inr one_ne_zero)
          dsimp [B] at hd; rw [A8_2_def, detV2_def] at hd; dsimp only at hd
          have heq : b₁' * t ^ 3 + t + 1 =
              t * (b₁' * t ^ 2 + (0 + 0) * t * 1 + 1 * 1 ^ 2) -
                1 * (0 * t ^ 2 + (1 + 1) * t * 1 + 1 * 1 ^ 2) := by linear_combination (t + 1) * h2
          rwa [heq]
        · have hqt := (noNontrivQForm_iff B).mp hQB t 1 (Or.inr one_ne_zero)
          dsimp [B] at hqt; rw [A8_2_def, qForm_def] at hqt; dsimp only at hqt
          have heq : b₁' * t ^ 2 + b₁' * t + 1 =
              (0 ^ 2 - b₁' * 1) * t ^ 2 + (1 * b₁' - 0 * 1) * t * 1 + (1 ^ 2 - 0 * 1) * 1 ^ 2 := by
            linear_combination (b₁' * t ^ 2) * h2
          rwa [heq]
      exact ⟨B, (isChar2NormalForm_iff B).mpr ⟨.a8, (inChar2Family_a8 B).mpr ⟨b₁', hCond, rfl⟩⟩,
        g₁ * g₂, hB_eq⟩
    · rw [noNontrivQForm_iff] at hQ; push Not at hQ; rcases hQ with ⟨x, y, hxy, hq0⟩
      let v : A.Alg := ⟨x, y⟩
      have hdet : detV2 A v.fst v.snd ≠ 0 := (noNontrivDetV2_iff A).mp hDet x y hxy
      let q := qForm A v.fst v.snd; let w := v * v
      have hdet' : v.fst * w.snd - w.fst * v.snd ≠ 0 := by
        rw [mul_comm w.fst v.snd, ← detV2_eq_alg]; exact hdet
      let g₁ := gl2Mk v.fst w.fst v.snd w.snd hdet'; let A₁ := A.changeBasis g₁
      have hA₁ : A₁ = ⟨0, 0, 0, A₁.α₄, 1, 0, 0, 0⟩ := by
        have hraw : A₁ = ⟨0, q, q, A₁.α₄, 1, 0, 0, -q⟩ :=
          changeBasis_of_basis_v_vsq hl1 hl2 hr1 hr2 v hdet
        have hqz : q = 0 := hq0; rwa [hqz, neg_zero] at hraw
      let a₄ := A₁.α₄
      have ha₄ : a₄ ≠ 0 := fun ha0 ↦ by
        have hd := (noNontrivDetV2_iff A₁).mp ((noNontrivDetV2_changeBasis g₁ A).mpr hDet)
          0 1 (Or.inr one_ne_zero)
        change A₁.α₄ = 0 at ha0
        rw [hA₁, detV2_def] at hd; dsimp only at hd; rw [ha0] at hd; apply hd; ring
      have hsc := changeBasis_scale_A11_form a₄ ha₄; rw [← hA₁] at hsc
      let g₂ := gl2Mk a₄ 0 0 1 (by simpa using ha₄)
      let b₁' := a₄ ^ 2; let B := A9_2 b₁'
      have hB_eq : A.changeBasis (g₁ * g₂) = B := by
        refine changeBasis_comp (B := A₁) rfl ?_; rwa [← A9_2_def] at hsc
      have hDetB : NoNontrivDetV2 B := by rw [← hB_eq, noNontrivDetV2_changeBasis]; exact hDet
      have hCond : A9_2Cond b₁' := by
        rw [a9_2Cond_iff]; intro t
        have hd := (noNontrivDetV2_iff B).mp hDetB 1 t (Or.inl one_ne_zero)
        dsimp [B] at hd; rw [A9_2_def, detV2_def] at hd; dsimp only at hd
        have heq : b₁' + t ^ 3 =
            1 * (b₁' * 1 ^ 2 + (0 + 0) * 1 * t + 0 * t ^ 2) -
              t * (0 * 1 ^ 2 + (0 + 0) * 1 * t + 1 * t ^ 2) := by linear_combination t ^ 3 * h2
        rwa [heq]
      exact ⟨B, (isChar2NormalForm_iff B).mpr ⟨.a9, (inChar2Family_a9 B).mpr ⟨b₁', hCond, rfl⟩⟩,
        g₁ * g₂, hB_eq⟩
  · by_cases hSqNe : ∃ v : A.Alg, v ≠ 0 ∧ detV2 A v.fst v.snd = 0 ∧ v * v ≠ 0
    · rcases hSqNe with ⟨v, hv, hdet, hvsq⟩
      obtain ⟨u, hu, huu⟩ := exists_idempotent_of_detV2_zero v hv hdet hvsq
      exact char2_exists_rank0_idemp hl1 hl2 hr1 hr2 u hu huu
    · rw [noNontrivDetV2_iff] at hDet; push Not at hDet; rcases hDet with ⟨x₀, y₀, hxy₀, hdet₀⟩
      let v₀ : A.Alg := ⟨x₀, y₀⟩
      have hv₀ : v₀ ≠ 0 := fun h0 ↦
        hxy₀.elim (fun h ↦ h (congrArg Alg.fst h0)) (fun h ↦ h (congrArg Alg.snd h0))
      obtain ⟨g₁, hg10, hg11⟩ := exists_gl_col0_eq hxy₀
      let A₁ := A.changeBasis g₁; let e := (A.changeBasisAlgEquiv g₁).symm
      have he0 : e A₁.e₁ = v₀ := by
        ext
        · rw [A.changeBasisAlgEquiv_symm_apply_fst g₁ A₁.e₁, e₁_fst, e₁_snd, mul_one, mul_zero,
            add_zero]
          exact hg10
        · rw [A.changeBasisAlgEquiv_symm_apply_snd g₁ A₁.e₁, e₁_fst, e₁_snd, mul_one, mul_zero,
            add_zero]
          exact hg11
      have hsq0 : A₁.e₁ * A₁.e₁ = 0 := by
        have hv0sq : v₀ * v₀ = 0 := by by_contra h; exact hSqNe ⟨v₀, hv₀, hdet₀, h⟩
        exact EquivLike.injective e (by rw [map_mul, he0, map_zero]; exact hv0sq)
      have hA₁α₁ : A₁.α₁ = 0 := by simpa [e₁_mul_e₁] using congrArg Alg.fst hsq0
      have hA₁β₁ : A₁.β₁ = 0 := by simpa [e₁_mul_e₁] using congrArg Alg.snd hsq0
      obtain ⟨hl1', hl2', hr1', hr2'⟩ :=
        (A.traces_eq_zero_iff_of_changeBasis g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
      obtain ⟨hβ₂, hα₃, hβ₃, hα₂⟩ := traceless_entries hl1' hl2' hr1' hr2'
      rw [neg_eq_self'] at hβ₂ hα₃ hβ₃ hα₂
      let a₄ := A₁.α₄; let b₄ := A₁.β₄
      have hb₄ : b₄ = 0 := by
        by_contra hb4_ne; let w : A₁.Alg := ⟨a₄, b₄⟩
        have hew_ne : e w ≠ 0 :=
          fun h0 ↦ hb4_ne (congrArg Alg.snd (e.injective (h0.trans (map_zero e).symm)))
        have hw_det : detV2 A₁ w.fst w.snd = 0 := by
          rw [detV2_eq_of_tr_zero hl1' hl2' hr1' hr2', hA₁α₁, hA₁β₁]
          change 0 * a₄ ^ 3 - 3 * 0 * a₄ ^ 2 * b₄ + 3 * b₄ * a₄ * b₄ ^ 2 - a₄ * b₄ ^ 3 = 0
          linear_combination a₄ * b₄ ^ 3 * h2
        have hdet_ew : detV2 A (e w).fst (e w).snd = 0 := by
          rw [A.changeBasisAlgEquiv_symm_apply_fst g₁ w, A.changeBasisAlgEquiv_symm_apply_snd g₁ w,
            ← detV2_changeBasis g₁ A w.fst w.snd, hw_det, zero_mul]
        have hw_sq : w * w = 0 := by
          have hewsq : e w * e w = 0 := by by_contra h; exact hSqNe ⟨e w, hew_ne, hdet_ew, h⟩
          exact e.injective (by simpa using hewsq)
        have hw1 := congrArg Alg.snd hw_sq
        rw [mul_snd, hA₁β₁, hβ₂, hβ₃, hA₁α₁, zero_snd] at hw1
        have hb3 : b₄ ^ 3 = 0 := by
          change 0 * (a₄ * a₄) + 0 * (a₄ * b₄) + 0 * (b₄ * a₄) + b₄ * (b₄ * b₄) = 0 at hw1
          linear_combination hw1
        exact hb4_ne (eq_zero_of_pow_eq_zero (n := 3) hb3)
      have hb₄' : A₁.β₄ = 0 := hb₄
      have hA₁ : A₁ = ⟨0, 0, 0, a₄, 0, 0, 0, 0⟩ :=
        StructMatrix.ext hA₁α₁ (hα₂.trans hb₄') (hα₃.trans hb₄') rfl
          hA₁β₁ (hβ₂.trans hA₁α₁) (hβ₃.trans hA₁α₁) hb₄'
      have ha₄ : a₄ ≠ 0 := fun ha4_0 ↦ hA <| by
        rw [← not_ne_iff, ← structMatrix_isNonZeroMul_iff_ne_zero,
          NonAssocAlgebra.isNonZeroMul_congr (A.changeBasisAlgEquiv g₁)]
        change ¬ NonAssocAlgebra.IsNonZeroMul A₁.Alg
        rw [structMatrix_isNonZeroMul_iff_ne_zero, not_not, hA₁, ha4_0, structMatrix_eq_zero_iff]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      let g₂ := gl2Mk 0 a₄ 1 0 (by simp [ha₄])
      refine ⟨A12_2, (isChar2NormalForm_iff A12_2).mpr ⟨.a12, (inChar2Family_a12 A12_2).mpr rfl⟩,
        g₁ * g₂, ?_⟩
      refine changeBasis_comp (B := A₁) rfl ?_
      rw [hA₁, A12_2_def, changeBasis_eq_iff]
      simp only [g₂, gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end Char2Helpers

section IntraFamilyRank1And2

variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
private theorem gl_eq_gLower_rank1L {A B : StructMatrix F} {g : GL (Fin 2) F}
    (hA : A.rightTrace₁ = 1 ∧ A.rightTrace₂ = 0)
    (hB : B.rightTrace₁ = 1 ∧ B.rightTrace₂ = 0) (hg : A.changeBasis g = B) :
    ∃ hd : g 1 1 ≠ 0, g = gLower (g 1 0) (g 1 1) hd := by
  have h1 := A.rightTrace₁_changeBasis g
  have h2 := A.rightTrace₂_changeBasis g
  rw [hg, hB.1, hA.1, hA.2] at h1
  rw [hg, hB.2, hA.1, hA.2] at h2
  simp only [mul_one, mul_zero, add_zero] at h1 h2
  exact gl_eq_gLower g h1.symm h2.symm

omit [CharP F 2] in
private theorem gl_eq_gLower_rank1R {A B : StructMatrix F} {g : GL (Fin 2) F}
    (hA : A.leftTrace₁ = 1 ∧ A.leftTrace₂ = 0)
    (hB : B.leftTrace₁ = 1 ∧ B.leftTrace₂ = 0) (hg : A.changeBasis g = B) :
    ∃ hd : g 1 1 ≠ 0, g = gLower (g 1 0) (g 1 1) hd := by
  have h1 := A.leftTrace₁_changeBasis g
  have h2 := A.leftTrace₂_changeBasis g
  rw [hg, hB.1, hA.1, hA.2] at h1
  rw [hg, hB.2, hA.1, hA.2] at h2
  simp only [mul_one, mul_zero, add_zero] at h1 h2
  exact gl_eq_gLower g h1.symm h2.symm

private theorem rightTrace_rank1L (a₁ a₄ b₁ b₂ b₄ : F) :
    (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).rightTrace₁ = 1 ∧
      (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).rightTrace₂ = 0 := by
  have h2 := two_eq_zero' (F := F)
  rw [rightTrace₁_def, rightTrace₂_def]
  exact ⟨by linear_combination a₁ * h2, by linear_combination b₄ * h2⟩

private theorem leftTrace_rank1R (a₁ a₄ b₁ b₄ : F) :
    (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).leftTrace₁ = 1 ∧
      (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).leftTrace₂ = 0 := by
  have h2 := two_eq_zero' (F := F)
  rw [leftTrace₁_def, leftTrace₂_def]
  exact ⟨by linear_combination a₁ * h2, by linear_combination b₄ * h2⟩

/-- Rigidity of `A_{1,2}` in characteristic 2. -/
theorem char2_A1_2_equiv_iff (a₁ a₂ a₄ b₁ a₁' a₂' a₄' b₁' : F) :
    (∃ g : GL (Fin 2) F, (A1_2 a₁ a₂ a₄ b₁).changeBasis g = A1_2 a₁' a₂' a₄' b₁') ↔
      a₁' = a₁ ∧ a₂' = a₂ ∧ a₄' = a₄ ∧ b₁' = b₁ := by
  have h2 := two_eq_zero' (F := F)
  have htr (x₁ x₂ x₄ y₁ : F) :
      (A1_2 x₁ x₂ x₄ y₁).rightTrace₁ = 1 ∧ (A1_2 x₁ x₂ x₄ y₁).rightTrace₂ = 0 ∧
        (A1_2 x₁ x₂ x₄ y₁).leftTrace₁ = 0 ∧ (A1_2 x₁ x₂ x₄ y₁).leftTrace₂ = 1 := by
    rw [A1_2_def, rightTrace₁_def, rightTrace₂_def, leftTrace₁_def, leftTrace₂_def]
    exact ⟨by linear_combination x₁ * h2, by linear_combination x₂ * h2,
      by linear_combination x₁ * h2, by linear_combination x₂ * h2⟩
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hr1, hr2, hl1, hl2⟩ := htr a₁ a₂ a₄ b₁
    obtain ⟨hr1', hr2', hl1', hl2'⟩ := htr a₁' a₂' a₄' b₁'
    have hg1 := gl_eq_one_of_rightTrace_1_0_leftTrace_0_1 hr1 hr2 hl1 hl2 hr1' hr2' hl1' hl2' hg
    rw [hg1, changeBasis_one, A1_2_def, A1_2_def] at hg
    obtain ⟨e1, e2, _, e4, eb1, _, _, _⟩ := structMatrix_inj' hg
    exact ⟨e1.symm, e2.symm, e4.symm, eb1.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨1, changeBasis_one _⟩

/-- Rigidity of `A_{2,2}(a₁, a₄, b₂)` with `a₄ ≠ 0` in characteristic 2. -/
theorem char2_A2_2_equiv_iff {a₁ a₄ b₂ a₁' a₄' b₂' : F} (ha₄ : a₄ ≠ 0) :
    (∃ g : GL (Fin 2) F, (A2_2 a₁ a₄ b₂).changeBasis g = A2_2 a₁' a₄' b₂') ↔
      a₁' = a₁ ∧ a₄' = a₄ ∧ b₂' = b₂ := by
  constructor
  · rintro ⟨g, hg⟩; rw [A2_2_def, A2_2_def] at hg
    obtain ⟨hd, hgl⟩ :=
      gl_eq_gLower_rank1L (rightTrace_rank1L a₁ a₄ 1 b₂ 0) (rightTrace_rank1L a₁' a₄' 1 b₂' 0) hg
    rw [hgl, changeBasis_gLower_sym'] at hg
    obtain ⟨ea1, ea2, _, ea4, eb1, eb2, _, _⟩ := structMatrix_inj' hg
    have hc : g 1 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa using ea2)).resolve_left hd)).resolve_right ha₄
    have hd1 : g 1 1 = 1 := by
      rw [hc] at eb1; have heb1 : 1 / g 1 1 = 1 := by simpa using eb1
      exact ((div_eq_one_iff_eq hd).mp heb1).symm
    rw [hc] at ea1 eb2; rw [hd1] at ea4
    exact ⟨by linear_combination ea1.symm, by linear_combination ea4.symm,
      by linear_combination eb2.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨1, changeBasis_one _⟩

/-- Rigidity of `A_{2,2}(a₁, 0, 1)` in characteristic 2. -/
theorem char2_A2_2_01_equiv_iff (a₁ a₁' : F) :
    (∃ g : GL (Fin 2) F, (A2_2 a₁ 0 1).changeBasis g = A2_2 a₁' 0 1) ↔ a₁' = a₁ := by
  constructor
  · rintro ⟨g, hg⟩; rw [A2_2_def, A2_2_def] at hg
    obtain ⟨_, hgl⟩ :=
      gl_eq_gLower_rank1L (rightTrace_rank1L a₁ 0 1 1 0) (rightTrace_rank1L a₁' 0 1 1 0) hg
    rw [hgl, changeBasis_gLower_sym'] at hg; obtain ⟨ea1, _, _⟩ := structMatrix_inj' hg
    exact by linear_combination ea1.symm
  · rintro rfl; exact ⟨1, changeBasis_one _⟩

/-- Intra-family isomorphism criterion for `A_{3,2}` in characteristic 2. -/
theorem char2_A3_2_equiv_iff (a₁ a₄ b₂ a₁' a₄' b₂' : F) :
    (∃ g : GL (Fin 2) F, (A3_2 a₁ a₄ b₂).changeBasis g = A3_2 a₁' a₄' b₂') ↔
      a₁' = a₁ ∧ b₂' = b₂ ∧ ∃ a : F, a ≠ 0 ∧ a₄' = a ^ 2 * a₄ := by
  constructor
  · rintro ⟨g, hg⟩; rw [A3_2_def, A3_2_def] at hg
    obtain ⟨hd, hgl⟩ :=
      gl_eq_gLower_rank1L (rightTrace_rank1L a₁ a₄ 0 b₂ 0) (rightTrace_rank1L a₁' a₄' 0 b₂' 0) hg
    rw [hgl, changeBasis_gLower_sym'] at hg
    obtain ⟨ea1, ea2, _, ea4, _, eb2, _, _⟩ := structMatrix_inj' hg
    have hca : g 1 0 * a₄ = 0 := (mul_eq_zero.mp (by simpa using ea2)).resolve_left hd
    have hc2a : g 1 0 ^ 2 * a₄ = 0 := by rw [pow_two, mul_assoc, hca, mul_zero]
    rw [hc2a, add_zero] at ea1 eb2; exact ⟨ea1.symm, eb2.symm, g 1 1, hd, ea4.symm⟩
  · rintro ⟨rfl, rfl, a, ha, rfl⟩
    refine ⟨gLower 0 a ha, ?_⟩; rw [A3_2_def, A3_2_def, changeBasis_gLower_sym']; ext <;> simp

/-- Intra-family isomorphism criterion for `A_{4,2}` in characteristic 2. -/
theorem char2_A4_2_equiv_iff (a₁ b₁ b₂ a₁' b₁' b₂' : F) :
    (∃ g : GL (Fin 2) F, (A4_2 a₁ b₁ b₂).changeBasis g = A4_2 a₁' b₁' b₂') ↔
      a₁' = a₁ ∧ b₂' = b₂ ∧ ∃ a : F, b₁' = b₁ + (1 + b₂) * a + a ^ 2 := by
  constructor
  · rintro ⟨g, hg⟩; rw [A4_2_def, A4_2_def] at hg
    obtain ⟨hd, hgl⟩ :=
      gl_eq_gLower_rank1L (rightTrace_rank1L a₁ 0 b₁ b₂ 1) (rightTrace_rank1L a₁' 0 b₁' b₂' 1) hg
    rw [hgl, changeBasis_gLower_sym'] at hg
    obtain ⟨ea1, ea2, _, _, eb1, eb2, _, _⟩ := structMatrix_inj' hg
    have hd1 : g 1 1 = 1 := by linear_combination ea2
    rw [hd1, div_one] at eb1
    exact ⟨by linear_combination ea1.symm, by linear_combination eb2.symm, g 1 0,
      by linear_combination eb1.symm⟩
  · rintro ⟨rfl, rfl, a, rfl⟩
    refine ⟨gLower a 1 one_ne_zero, ?_⟩; rw [A4_2_def, A4_2_def, changeBasis_gLower_sym']
    ext <;> ring

/-- Rigidity of `A_{5,2}(a₁, a₄)` with `a₄ ≠ 0` in characteristic 2. -/
theorem char2_A5_2_equiv_iff {a₁ a₄ a₁' a₄' : F} (ha₄ : a₄ ≠ 0) :
    (∃ g : GL (Fin 2) F, (A5_2 a₁ a₄).changeBasis g = A5_2 a₁' a₄') ↔ a₁' = a₁ ∧ a₄' = a₄ := by
  constructor
  · rintro ⟨g, hg⟩; rw [A5_2_def, A5_2_def] at hg
    obtain ⟨hd, hgl⟩ :=
      gl_eq_gLower_rank1R (leftTrace_rank1R a₁ a₄ 1 0) (leftTrace_rank1R a₁' a₄' 1 0) hg
    rw [hgl, changeBasis_gLower_sym'] at hg
    obtain ⟨ea1, ea2, _, ea4, eb1, _, _, _⟩ := structMatrix_inj' hg
    have hc : g 1 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa using ea2)).resolve_left hd)).resolve_right ha₄
    have hd1 : g 1 1 = 1 := by
      rw [hc] at eb1; have heb1 : 1 / g 1 1 = 1 := by simpa using eb1
      exact ((div_eq_one_iff_eq hd).mp heb1).symm
    rw [hc] at ea1; rw [hd1] at ea4
    exact ⟨by linear_combination ea1.symm, by linear_combination ea4.symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨1, changeBasis_one _⟩

omit [CharP F 2] in
/-- Rigidity of `A_{5,2}(1, 0)` in characteristic 2. -/
theorem char2_A5_2_10_equiv_iff :
    (∃ g : GL (Fin 2) F, (A5_2 (1 : F) 0).changeBasis g = A5_2 (1 : F) 0) ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, changeBasis_one _⟩⟩

/-- Intra-family isomorphism criterion for `A_{6,2}` in characteristic 2. -/
theorem char2_A6_2_equiv_iff (a₁ a₄ a₁' a₄' : F) :
    (∃ g : GL (Fin 2) F, (A6_2 a₁ a₄).changeBasis g = A6_2 a₁' a₄') ↔
      a₁' = a₁ ∧ ∃ a : F, a ≠ 0 ∧ a₄' = a ^ 2 * a₄ := by
  constructor
  · rintro ⟨g, hg⟩; rw [A6_2_def, A6_2_def] at hg
    obtain ⟨hd, hgl⟩ :=
      gl_eq_gLower_rank1R (leftTrace_rank1R a₁ a₄ 0 0) (leftTrace_rank1R a₁' a₄' 0 0) hg
    rw [hgl, changeBasis_gLower_sym'] at hg
    obtain ⟨ea1, ea2, _, ea4, _, _, _, _⟩ := structMatrix_inj' hg
    have hca : g 1 0 * a₄ = 0 := (mul_eq_zero.mp (by simpa using ea2)).resolve_left hd
    have hc2a : g 1 0 ^ 2 * a₄ = 0 := by rw [pow_two, mul_assoc, hca, mul_zero]
    rw [hc2a, add_zero] at ea1; exact ⟨ea1.symm, g 1 1, hd, ea4.symm⟩
  · rintro ⟨rfl, a, ha, rfl⟩
    refine ⟨gLower 0 a ha, ?_⟩; rw [A6_2_def, A6_2_def, changeBasis_gLower_sym']; ext <;> simp

/-- Intra-family isomorphism criterion for `A_{7,2}` in characteristic 2. -/
theorem char2_A7_2_equiv_iff (a₁ b₁ a₁' b₁' : F) :
    (∃ g : GL (Fin 2) F, (A7_2 a₁ b₁).changeBasis g = A7_2 a₁' b₁') ↔
      a₁' = a₁ ∧ ∃ a : F, b₁' = b₁ + a * a₁ + a + a ^ 2 := by
  constructor
  · rintro ⟨g, hg⟩; rw [A7_2_def, A7_2_def] at hg
    obtain ⟨hd, hgl⟩ :=
      gl_eq_gLower_rank1R (leftTrace_rank1R a₁ 0 b₁ 1) (leftTrace_rank1R a₁' 0 b₁' 1) hg
    rw [hgl, changeBasis_gLower_sym'] at hg
    obtain ⟨ea1, ea2, _, _, eb1, _, _, _⟩ := structMatrix_inj' hg
    have hd1 : g 1 1 = 1 := by linear_combination ea2
    rw [hd1, div_one] at eb1
    exact ⟨by linear_combination ea1.symm, g 1 0, by linear_combination eb1.symm⟩
  · rintro ⟨rfl, a, rfl⟩
    refine ⟨gLower a 1 one_ne_zero, ?_⟩; rw [A7_2_def, A7_2_def, changeBasis_gLower_sym']
    ext <;> ring

end IntraFamilyRank1And2

section MainTheorems

variable {F : Type*} [Field F] [CharP F 2]

/-- Every nonzero structure-constant matrix `A : StructMatrix F` over a field of characteristic 2
is `GL (Fin 2) F`-equivalent to one of the 14 canonical normal forms of `Theorem \ref{Char2}`
(`main.tex`, lines 351–467). -/
theorem char2_exists_normalForm (A : StructMatrix F) (hA : A ≠ StructMatrix.zero F) :
    ∃ B : StructMatrix F, IsChar2NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  by_cases hdet : A.traceDet ≠ 0
  · exact char2_exists_rank2 hdet
  · have hdet0 : A.traceDet = 0 := not_ne_iff.mp hdet
    by_cases hR : ¬ (A.rightTrace₁ = 0 ∧ A.rightTrace₂ = 0)
    · exact char2_exists_rank1L hdet0 hR
    · obtain ⟨hr1, hr2⟩ := not_not.mp hR
      by_cases hL : ¬ (A.leftTrace₁ = 0 ∧ A.leftTrace₂ = 0)
      · exact char2_exists_rank1R hr1 hr2 hL
      · obtain ⟨hl1, hl2⟩ := not_not.mp hL
        exact char2_exists_rank0 hl1 hl2 hr1 hr2 hA

/-- Complete classification (`Theorem \ref{Char2}`, lines 351–467) on abstract two-dimensional
non-trivial `F`-algebras over any field `F` with `[CharP F 2]`. -/
theorem char2_classification (V : Type*) [NonUnitalNonAssocRing V] [Module F V]
    [IsScalarTower F V V] [SMulCommClass F V V]
    (hdim : Module.finrank F V = 2) (hMul : ∃ x y : V, x * y ≠ 0) :
    ∃! t : Char2Tag, ∃ B : StructMatrix F, InChar2Family t B ∧ Nonempty (V ≃ₙₐ[F] B.Alg) := by
  obtain ⟨A, ⟨eA⟩⟩ := exists_algEquiv_structMatrix (F := F) (A := V) hdim
  have hA : A ≠ StructMatrix.zero F := by
    rw [← structMatrix_isNonZeroMul_iff_ne_zero, ← NonAssocAlgebra.isNonZeroMul_congr eA]
    exact (NonAssocAlgebra.isNonZeroMul_iff V).mpr hMul
  obtain ⟨B, hBnf, g, hg⟩ := char2_exists_normalForm A hA
  obtain ⟨t, ht⟩ := (isChar2NormalForm_iff B).mp hBnf
  obtain ⟨eB⟩ := (nonempty_algEquiv_iff_exists_changeBasis A B).mpr ⟨g, hg⟩
  refine ⟨t, ⟨B, ht, ⟨eA.trans eB⟩⟩, ?_⟩
  rintro t' ⟨B', ht', ⟨e'⟩⟩
  have hAB : Nonempty (B'.Alg ≃ₙₐ[F] B.Alg) := ⟨e'.symm.trans (eA.trans eB)⟩
  obtain ⟨k, hk⟩ := (nonempty_algEquiv_iff_exists_changeBasis B' B).mp hAB
  exact char2_tag_unique ht' ht hk

end MainTheorems
end Papers.arxiv_2307_09927
