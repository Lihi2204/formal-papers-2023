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
public import Papers.arxiv_2307_09927.Defs
public import Papers.arxiv_2307_09927.TraceInvariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rank-Zero Orbit Equivalence and Class Disjointness in Characteristic 2

This module proves the exact `GL (Fin 2) F` orbit equivalences for the traceless families
`A8_2`..`A12_2` and the global pairwise disjointness theorem `char2_tag_unique` across all 14
classes of `Theorem \ref{Char2}` (`main.tex`, lines 351–467)
over any field `F` with `[CharP F 2]`, unconditionally under standard Lean axioms.

## Main declarations

- `a8_2Cond_of_changeBasis`: invariance of `A8_2Cond` under `changeBasis`.
- `char2_A8_2_equiv_iff`..`char2_A12_2_equiv_iff`: exact intra-family isomorphism criteria and
  rigidity theorems for the traceless families `A8_2`..`A12_2`.
- `char2_tag_unique`: pairwise disjointness across the 14 `Char2Tag` families under `changeBasis`.
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section Char2Basic

private theorem structMatrix_inj {F : Type*}
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ a₁' a₂' a₃' a₄' b₁' b₂' b₃' b₄' : F}
    (h : (⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄⟩ : StructMatrix F) =
      ⟨a₁', a₂', a₃', a₄', b₁', b₂', b₃', b₄'⟩) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ a₃ = a₃' ∧ a₄ = a₄' ∧
      b₁ = b₁' ∧ b₂ = b₂' ∧ b₃ = b₃' ∧ b₄ = b₄' := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {F : Type*} [Field F]

private theorem changeBasis_inv_eq {g : GL (Fin 2) F} {M N : StructMatrix F}
    (h : M.changeBasis g = N) : N.changeBasis g⁻¹ = M := by
  rw [← h, changeBasis_mul, mul_inv_cancel, changeBasis_one]

private theorem rightTraces_eq_zero_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    ((M.changeBasis g).rightTrace₁ = 0 ∧ (M.changeBasis g).rightTrace₂ = 0) ↔
      (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) := by
  have fwd (h : GL (Fin 2) F) (N : StructMatrix F)
      (hN : N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0) :
      (N.changeBasis h).rightTrace₁ = 0 ∧ (N.changeBasis h).rightTrace₂ = 0 := by
    rw [rightTrace₁_changeBasis, rightTrace₂_changeBasis, hN.1, hN.2]
    simp
  constructor
  · intro hg
    have h1 := fwd g⁻¹ (M.changeBasis g) hg
    rwa [changeBasis_mul, mul_inv_cancel, changeBasis_one] at h1
  · exact fwd g M

private theorem leftTraces_eq_zero_changeBasis (g : GL (Fin 2) F) (M : StructMatrix F) :
    ((M.changeBasis g).leftTrace₁ = 0 ∧ (M.changeBasis g).leftTrace₂ = 0) ↔
      (M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0) := by
  have fwd (h : GL (Fin 2) F) (N : StructMatrix F)
      (hN : N.leftTrace₁ = 0 ∧ N.leftTrace₂ = 0) :
      (N.changeBasis h).leftTrace₁ = 0 ∧ (N.changeBasis h).leftTrace₂ = 0 := by
    rw [leftTrace₁_changeBasis, leftTrace₂_changeBasis, hN.1, hN.2]
    simp
  constructor
  · intro hg
    have h1 := fwd g⁻¹ (M.changeBasis g) hg
    rwa [changeBasis_mul, mul_inv_cancel, changeBasis_one] at h1
  · exact fwd g M

private theorem gl_eq_gLower_of_rightTrace {M N : StructMatrix F} {g : GL (Fin 2) F}
    (hM1 : M.rightTrace₁ = 1) (hM2 : M.rightTrace₂ = 0)
    (hN1 : N.rightTrace₁ = 1) (hN2 : N.rightTrace₂ = 0) (hg : M.changeBasis g = N) :
    ∃ hd : g 1 1 ≠ 0, g = gLower (g 1 0) (g 1 1) hd := by
  have h1 := M.rightTrace₁_changeBasis g
  have h2 := M.rightTrace₂_changeBasis g
  rw [hg, hN1, hM1, hM2] at h1
  rw [hg, hN2, hM1, hM2] at h2
  simp only [mul_one, mul_zero, add_zero] at h1 h2
  exact gl_eq_gLower g h1.symm h2.symm

private theorem gl_eq_gLower_of_leftTrace {M N : StructMatrix F} {g : GL (Fin 2) F}
    (hM1 : M.leftTrace₁ = 1) (hM2 : M.leftTrace₂ = 0)
    (hN1 : N.leftTrace₁ = 1) (hN2 : N.leftTrace₂ = 0) (hg : M.changeBasis g = N) :
    ∃ hd : g 1 1 ≠ 0, g = gLower (g 1 0) (g 1 1) hd := by
  have h1 := M.leftTrace₁_changeBasis g
  have h2 := M.leftTrace₂_changeBasis g
  rw [hg, hN1, hM1, hM2] at h1
  rw [hg, hN2, hM1, hM2] at h2
  simp only [mul_one, mul_zero, add_zero] at h1 h2
  exact gl_eq_gLower g h1.symm h2.symm

private theorem not_noNontrivDetV2_of_α₄_zero {B : StructMatrix F} (hα₄ : B.α₄ = 0) :
    ¬ NoNontrivDetV2 B := by
  intro h
  have hdet := (noNontrivDetV2_iff B).mp h 0 1 (Or.inr one_ne_zero)
  rw [detV2_def, hα₄] at hdet
  apply hdet
  ring

section CharP2
variable [CharP F 2]

private theorem two_eq_zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
private theorem sub_eq_add_char2 (x y : F) : x - y = x + y := by
  have h2 := two_eq_zero (F := F); linear_combination -y * h2

private theorem rightTrace_eq_1_0_of_rank1L (a₁ a₄ b₁ b₂ b₄ : F) :
    (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).rightTrace₁ = 1 ∧
      (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).rightTrace₂ = 0 := by
  have h2 := two_eq_zero (F := F)
  rw [rightTrace₁_def, rightTrace₂_def]
  exact ⟨by linear_combination a₁ * h2, by linear_combination b₄ * h2⟩

private theorem leftTrace_eq_1_0_of_rank1R (a₁ a₄ b₁ b₄ : F) :
    (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).leftTrace₁ = 1 ∧
      (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).leftTrace₂ = 0 := by
  have h2 := two_eq_zero (F := F)
  rw [leftTrace₁_def, leftTrace₂_def]
  exact ⟨by linear_combination a₁ * h2, by linear_combination b₄ * h2⟩

private theorem traces_eq_zero_of_traceless (a₁ b₁ b₄ a₄ : F) :
    let M : StructMatrix F := ⟨a₁, b₄, b₄, a₄, b₁, a₁, a₁, b₄⟩
    M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0 ∧ M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0 := by
  have h2 := two_eq_zero (F := F)
  dsimp only
  rw [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def]
  exact ⟨by linear_combination a₁ * h2, by linear_combination b₄ * h2,
    by linear_combination a₁ * h2, by linear_combination b₄ * h2⟩

private theorem changeBasis_gLower_sym (c d : F) (hd : d ≠ 0) (a₁ a₄ b₁ b₂ b₃ b₄ : F) :
    (⟨a₁, b₄, b₄, a₄, b₁, b₂, b₃, b₄⟩ : StructMatrix F).changeBasis (gLower c d hd) =
      ⟨a₁ + c ^ 2 * a₄, d * (b₄ + c * a₄), d * (b₄ + c * a₄), d ^ 2 * a₄,
        (b₁ + c * (b₂ + b₃ - a₁) + c ^ 2 * b₄ + c ^ 3 * a₄) / d,
        b₂ + c ^ 2 * a₄, b₃ + c ^ 2 * a₄, d * (b₄ + c * a₄)⟩ := by
  have h2 := two_eq_zero (F := F)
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

end CharP2
end Char2Basic

section RankZeroOrbit
variable {F : Type*} [Field F] [CharP F 2]

private theorem a8_2_b1_ne_zero {b₁ : F} (hb₁ : A8_2Cond b₁) : b₁ ≠ 0 := by
  have h := (a8_2Cond_iff b₁).mp hb₁ 1; have h2 := two_eq_zero (F := F)
  intro hb0; apply h; rw [hb0]; linear_combination h2

private theorem noNontrivDetV2_A8_2 {b₁ : F} (hb₁ : A8_2Cond b₁) : NoNontrivDetV2 (A8_2 b₁) := by
  have h2 := two_eq_zero (F := F); have hb0 := a8_2_b1_ne_zero hb₁
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (0 : F) b₁ 1 1
  rw [← A8_2_def] at hl1 hl2 hr1 hr2
  rw [noNontrivDetV2_iff]; intro x y hxy hdet
  rw [detV2_eq_of_tr_zero hl1 hl2 hr1 hr2, A8_2_def] at hdet
  dsimp only at hdet
  have hval : b₁ * x ^ 3 + x * y ^ 2 + y ^ 3 = 0 := by
    linear_combination hdet + (y ^ 3 - x * y ^ 2) * h2
  by_cases hy : y = 0
  · subst hy
    have hx := eq_zero_of_pow_eq_zero (n := 3)
      ((mul_eq_zero.mp (by linear_combination hval : b₁ * x ^ 3 = 0)).resolve_left hb0)
    rcases hxy with h | h <;> [exact h hx; exact h rfl]
  · apply (a8_2Cond_iff b₁).mp hb₁ (x / y)
    have hfac : b₁ * (x / y) ^ 3 + (x / y) + 1 = 0 := by field_simp [hy]; linear_combination hval
    rw [hfac, zero_mul]

private theorem noNontrivQForm_A8_2 {b₁ : F} (hb₁ : A8_2Cond b₁) : NoNontrivQForm (A8_2 b₁) := by
  have h2 := two_eq_zero (F := F); have hb0 := a8_2_b1_ne_zero hb₁
  rw [noNontrivQForm_iff]; intro x y hxy hq
  rw [qForm_def, A8_2_def] at hq
  dsimp only at hq
  have hval : b₁ * x ^ 2 + b₁ * x * y + y ^ 2 = 0 := by
    linear_combination -hq + (b₁ * x * y + y ^ 2) * h2
  by_cases hy : y = 0
  · subst hy
    have hx := eq_zero_of_pow_eq_zero (n := 2)
      ((mul_eq_zero.mp (by linear_combination hval : b₁ * x ^ 2 = 0)).resolve_left hb0)
    rcases hxy with h | h <;> [exact h hx; exact h rfl]
  · apply (a8_2Cond_iff b₁).mp hb₁ (x / y)
    have hfac : b₁ * (x / y) ^ 2 + b₁ * (x / y) + 1 = 0 := by
      field_simp [hy]; linear_combination hval
    rw [hfac, mul_zero]

/-- If `(A8_2 b₁).changeBasis g = A8_2 b₁'` and `A8_2Cond b₁`, then `A8_2Cond b₁'`. -/
theorem a8_2Cond_of_changeBasis {b₁ b₁' : F} {g : GL (Fin 2) F}
    (hb₁ : A8_2Cond b₁) (hg : (A8_2 b₁).changeBasis g = A8_2 b₁') : A8_2Cond b₁' := by
  have h2 := two_eq_zero (F := F)
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (0 : F) b₁ 1 1
  obtain ⟨hl1', hl2', hr1', hr2'⟩ := traces_eq_zero_of_traceless (0 : F) b₁' 1 1
  rw [← A8_2_def] at hl1 hl2 hr1 hr2 hl1' hl2' hr1' hr2'
  have hD : NoNontrivDetV2 (A8_2 b₁') := by
    rw [← hg, noNontrivDetV2_changeBasis]; exact noNontrivDetV2_A8_2 hb₁
  have hQ : NoNontrivQForm (A8_2 b₁') := by
    rw [← hg, noNontrivQForm_changeBasis hl1 hl2 hr1 hr2]; exact noNontrivQForm_A8_2 hb₁
  rw [a8_2Cond_iff]; intro t; apply mul_ne_zero
  · have hd := (noNontrivDetV2_iff (A8_2 b₁')).mp hD t 1 (Or.inr one_ne_zero)
    rw [detV2_eq_of_tr_zero hl1' hl2' hr1' hr2', A8_2_def] at hd
    dsimp only at hd
    have heq : b₁' * t ^ 3 + t + 1 =
        b₁' * t ^ 3 - 3 * 0 * t ^ 2 * 1 + 3 * 1 * t * 1 ^ 2 - 1 * 1 ^ 3 := by
      linear_combination (1 - t) * h2
    rwa [heq]
  · have hq := (noNontrivQForm_iff (A8_2 b₁')).mp hQ t 1 (Or.inr one_ne_zero)
    rw [qForm_def, A8_2_def] at hq
    dsimp only at hq
    have heq : b₁' * t ^ 2 + b₁' * t + 1 =
        (0 ^ 2 - b₁' * 1) * t ^ 2 + (1 * b₁' - 0 * 1) * t * 1 + (1 ^ 2 - 0 * 1) * 1 ^ 2 := by
      linear_combination (b₁' * t ^ 2) * h2
    rwa [heq]

/-- Intra-family isomorphism criterion for `A_{8,2}` under `A8_2Cond b₁`. -/
theorem char2_A8_2_equiv_iff {b₁ b₁' : F} (hb₁ : A8_2Cond b₁) :
    (∃ g : GL (Fin 2) F, (A8_2 b₁).changeBasis g = A8_2 b₁') ↔
      b₁' = b₁ ∨ ∃ t : F, b₁' = a8_2Transform b₁ t := by
  have h2 := two_eq_zero (F := F); have hb0 := a8_2_b1_ne_zero hb₁
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (0 : F) b₁ 1 1
  rw [← A8_2_def] at hl1 hl2 hr1 hr2
  constructor
  · rintro ⟨g, hg⟩
    have hq := qForm_changeBasis hl1 hl2 hr1 hr2 g 1 0
    rw [hg] at hq
    simp only [qForm_def, A8_2_def, mul_one, mul_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, zero_sub, add_zero, neg_mul] at hq
    have hb1'eq : b₁' = b₁ * g 0 0 ^ 2 + b₁ * g 0 0 * g 1 0 + g 1 0 ^ 2 := by
      linear_combination -hq + (-b₁ * g 0 0 * g 1 0 - g 1 0 ^ 2) * h2
    obtain ⟨e000, _, _, e011, e100, _, _, e111⟩ := (changeBasis_eq_iff g (A8_2 b₁) (A8_2 b₁')).mp hg
    rw [A8_2_def, A8_2_def] at e000 e011 e100 e111
    dsimp only at e000 e011 e100 e111
    have hyb : g 0 1 * b₁' = g 1 0 ^ 2 := by linear_combination e000 + g 0 0 * g 1 0 * h2
    have hwb : g 1 1 * b₁' = b₁ * g 0 0 ^ 2 + g 1 0 ^ 2 := by linear_combination e100
    have hsq : (g 1 1 * b₁') ^ 2 = (b₁ * g 0 0 ^ 2 + g 1 0 ^ 2) ^ 2 := congrArg (· ^ 2) hwb
    have hxyw : b₁' ^ 2 * g 0 0 + b₁' * g 1 0 ^ 2 = b₁ ^ 2 * g 0 0 ^ 4 + g 1 0 ^ 4 := by
      have h1 : g 0 0 + g 0 1 = g 1 1 ^ 2 := by
        linear_combination e011 + g 0 1 * g 1 1 * h2
      linear_combination b₁' ^ 2 * h1 - b₁' * hyb + hsq + (b₁ * g 0 0 ^ 2 * g 1 0 ^ 2) * h2
    have hzw : b₁' ^ 2 * g 1 0 + b₁' * (b₁ * g 0 0 ^ 2 + g 1 0 ^ 2) =
        b₁ ^ 2 * g 0 0 ^ 4 + b₁ * g 1 0 ^ 4 + g 1 0 ^ 4 := by
      have h1 : g 1 0 + g 1 1 = b₁ * g 0 1 ^ 2 + g 1 1 ^ 2 := by linear_combination e111
      have hy2 : (g 0 1 * b₁') ^ 2 = (g 1 0 ^ 2) ^ 2 := congrArg (· ^ 2) hyb
      linear_combination b₁' ^ 2 * h1 - b₁' * hwb + b₁ * hy2 + hsq +
        (b₁ * g 0 0 ^ 2 * g 1 0 ^ 2) * h2
    by_cases hz : g 1 0 = 0
    · left; rw [hz] at hxyw hb1'eq
      have hx_ne : g 0 0 ≠ 0 := fun hx0 ↦ by
        have hdet := gl_det_ne_zero g; rw [hx0, hz] at hdet; simp at hdet
      have hx4 : b₁ ^ 2 * g 0 0 ^ 4 * (g 0 0 - 1) = 0 := by
        have hsub : b₁' ^ 2 * g 0 0 = b₁ ^ 2 * g 0 0 ^ 4 := by linear_combination hxyw
        rw [hb1'eq] at hsub; linear_combination hsub
      have hx1 : g 0 0 = 1 := by
        rcases mul_eq_zero.mp hx4 with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact absurd (eq_zero_of_pow_eq_zero (n := 2) h') hb0
          · exact absurd (eq_zero_of_pow_eq_zero (n := 4) h') hx_ne
        · exact sub_eq_zero.mp h
      rw [hb1'eq, hx1]; ring
    · right; refine ⟨g 0 0 / g 1 0, ?_⟩
      set t := g 0 0 / g 1 0; have hxt : g 0 0 = t * g 1 0 := (div_mul_cancel₀ _ hz).symm
      set D := b₁ * t ^ 2 + b₁ * t + 1; set N := b₁ ^ 2 * t ^ 3 + b₁ * t + b₁
      have hD_ne : D ≠ 0 := (mul_ne_zero_iff.mp ((a8_2Cond_iff b₁).mp hb₁ t)).2
      have hb1'_t : b₁' = g 1 0 ^ 2 * D := by rw [hb1'eq, hxt]; dsimp [D]; ring
      have hz_eq : g 1 0 = N / D ^ 2 := by
        have hpoly : g 1 0 ^ 4 * (g 1 0 * D ^ 2 - N) = 0 := by
          have hz' := hzw; rw [hxt, hb1'_t] at hz'; dsimp only [D, N] at hz' ⊢
          linear_combination hz' - (g 1 0 ^ 4 * (b₁ ^ 2 * t ^ 3 + b₁ * t ^ 2 + b₁ * t)) * h2
        exact eq_div_of_mul_eq (pow_ne_zero 2 hD_ne)
          (sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 4 hz)))
      rw [a8_2Transform_def, hb1'_t, hz_eq]; dsimp only [D, N]; field_simp [hD_ne]
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨1, changeBasis_one _⟩
    · set D := b₁ * t ^ 2 + b₁ * t + 1
      set P := b₁ * t ^ 3 + t + 1
      set N := b₁ ^ 2 * t ^ 3 + b₁ * t + b₁
      have hP_ne : P ≠ 0 := (mul_ne_zero_iff.mp ((a8_2Cond_iff b₁).mp hb₁ t)).1
      have hD_ne : D ≠ 0 := (mul_ne_zero_iff.mp ((a8_2Cond_iff b₁).mp hb₁ t)).2
      have hN_ne : N ≠ 0 := by
        rw [show N = b₁ * P by dsimp [N, P]; ring]; exact mul_ne_zero hb0 hP_ne
      have hdet : (t * N / D ^ 2) * ((b₁ * t ^ 2 + 1) / D) - (1 / D) * (N / D ^ 2) ≠ 0 := by
        have hnum : t * N * (b₁ * t ^ 2 + 1) - N = N * P := by dsimp [P]; linear_combination -N * h2
        have hdet_eq : (t * N / D ^ 2) * ((b₁ * t ^ 2 + 1) / D) - (1 / D) * (N / D ^ 2) =
            N * P / D ^ 3 := by
          rw [div_mul_div_comm, div_mul_div_comm, one_mul, show D ^ 2 * D = D ^ 3 by ring,
            show D * D ^ 2 = D ^ 3 by ring, ← sub_div, hnum]
        rw [hdet_eq]; exact div_ne_zero (mul_ne_zero hN_ne hP_ne) (pow_ne_zero 3 hD_ne)
      have htr' : a8_2Transform b₁ t = N ^ 2 / D ^ 3 := by rw [a8_2Transform_def]
      refine ⟨gl2Mk (t * N / D ^ 2) (1 / D) (N / D ^ 2) ((b₁ * t ^ 2 + 1) / D) hdet, ?_⟩
      rw [A8_2_def, A8_2_def, htr', changeBasis_eq_iff]
      simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp [hD_ne] <;> dsimp only [D, N] <;> rw [← sub_eq_zero] <;> ring_nf <;> simp [h2]

omit [CharP F 2] in
private theorem a9_2_b1_ne_zero {b₁ : F} (hb₁ : A9_2Cond b₁) : b₁ ≠ 0 := by
  simpa using (a9_2Cond_iff b₁).mp hb₁ 0

private theorem noNontrivDetV2_A9_2 {b₁ : F} (hb₁ : A9_2Cond b₁) : NoNontrivDetV2 (A9_2 b₁) := by
  obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (0 : F) b₁ 0 1
  rw [← A9_2_def] at hl1 hl2 hr1 hr2
  rw [noNontrivDetV2_iff]; intro x y hxy hdet
  rw [detV2_eq_of_tr_zero hl1 hl2 hr1 hr2, A9_2_def] at hdet
  dsimp only at hdet
  have hval : b₁ * x ^ 3 - y ^ 3 = 0 := by linear_combination hdet
  by_cases hx : x = 0
  · subst hx; have hy := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination -hval : y ^ 3 = 0)
    rcases hxy with h | h <;> [exact h rfl; exact h hy]
  · apply (a9_2Cond_iff b₁).mp hb₁ (y / x)
    rw [sub_eq_add_char2] at hval; field_simp [hx]; linear_combination hval

omit [CharP F 2] in
private theorem not_noNontrivQForm_A9_2 (b₁ : F) : ¬ NoNontrivQForm (A9_2 b₁) := by
  intro h; have hq := (noNontrivQForm_iff (A9_2 b₁)).mp h 1 0 (Or.inl one_ne_zero)
  rw [qForm_def, A9_2_def] at hq; dsimp only at hq; apply hq; ring

omit [CharP F 2] in
/-- Intra-family isomorphism criterion for `A_{9,2}` under `A9_2Cond b₁`. -/
theorem char2_A9_2_equiv_iff {b₁ b₁' : F} (hb₁ : A9_2Cond b₁) :
    (∃ g : GL (Fin 2) F, (A9_2 b₁).changeBasis g = A9_2 b₁') ↔
      ∃ a : F, a ≠ 0 ∧ (b₁' = a ^ 3 * b₁ ∨ b₁' = a ^ 3 * b₁⁻¹) := by
  have hb0 := a9_2_b1_ne_zero hb₁
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨e000, e001, _, e011, e100, e101, _, e111⟩ :=
      (changeBasis_eq_iff g (A9_2 b₁) (A9_2 b₁')).mp hg
    rw [A9_2_def, A9_2_def] at e000 e001 e011 e100 e101 e111
    dsimp only at e000 e001 e011 e100 e101 e111
    have hzw : g 1 0 * g 1 1 = 0 := by linear_combination -e001
    have hxy0 : b₁ * (g 0 0 * g 0 1) = 0 := by linear_combination -e101
    have hxy := (mul_eq_zero.mp hxy0).resolve_left hb0
    have hdet := gl_det_ne_zero g
    rcases mul_eq_zero.mp hzw with hz0 | hw0
    · have hy0 : g 0 1 = 0 :=
        (mul_eq_zero.mp hxy).resolve_left (fun hx0 ↦ by simp [hx0, hz0] at hdet)
      have hw_ne : g 1 1 ≠ 0 := fun h ↦ by simp [h, hz0] at hdet
      have hx_eq : g 0 0 = g 1 1 ^ 2 := by linear_combination e011
      refine ⟨g 1 1, hw_ne, Or.inl ?_⟩
      apply mul_left_cancel₀ hw_ne; rw [hx_eq] at e100; linear_combination e100
    · have hx0 : g 0 0 = 0 :=
        (mul_eq_zero.mp hxy).resolve_right (fun hy0 ↦ by simp [hy0, hw0] at hdet)
      have hy_ne : g 0 1 ≠ 0 := fun h ↦ by simp [h, hw0] at hdet
      have hz_eq : g 1 0 = b₁ * g 0 1 ^ 2 := by linear_combination e111
      refine ⟨b₁ * g 0 1, mul_ne_zero hb0 hy_ne, Or.inr ?_⟩
      apply mul_left_cancel₀ hy_ne; rw [hz_eq] at e000
      have hpow : (b₁ * g 0 1) ^ 3 * b₁⁻¹ = b₁ ^ 2 * g 0 1 ^ 3 := by field_simp [hb0]
      rw [hpow]; linear_combination e000
  · rintro ⟨a, ha, rfl | rfl⟩
    · refine ⟨gl2Mk (a ^ 2) 0 0 a (by simpa using pow_ne_zero 3 ha), ?_⟩
      rw [A9_2_def, A9_2_def, changeBasis_eq_iff]
      simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · have hdet : (0 : F) * 0 - (a / b₁) * (a ^ 2 / b₁) ≠ 0 := by
        rw [zero_mul, zero_sub, neg_ne_zero]
        exact mul_ne_zero (div_ne_zero ha hb0) (div_ne_zero (pow_ne_zero 2 ha) hb0)
      refine ⟨gl2Mk 0 (a / b₁) (a ^ 2 / b₁) 0 hdet, ?_⟩
      rw [A9_2_def, A9_2_def, changeBasis_eq_iff]
      simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hb0]; ring)

omit [CharP F 2] in
private theorem not_hasTwoSidedUnit_A10_2 (b₁ : F) : ¬ HasTwoSidedUnit (A10_2 b₁) := by
  rw [hasTwoSidedUnit_iff]; rintro ⟨u, _, hunit⟩
  have c20 := congrArg Alg.fst (hunit (A10_2 b₁).e₂).1
  have c21 := congrArg Alg.snd (hunit (A10_2 b₁).e₂).1
  have c11 := congrArg Alg.snd (hunit (A10_2 b₁).e₁).1
  simp only [mul_fst, mul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd, A10_2_def] at c20 c21 c11
  have hu0 : u.fst = 0 := by linear_combination c20
  have hu1 : u.snd = 1 := by linear_combination c21 - hu0
  exact one_ne_zero (by linear_combination c11 - b₁ * hu0 - hu1)

omit [CharP F 2] in
private theorem not_hasAnnihilator_A10_2 (b₁ : F) : ¬ HasAnnihilator (A10_2 b₁) := by
  rw [hasAnnihilator_iff]; rintro ⟨v, hv, hall⟩
  have hv2 := hall (A10_2 b₁).e₂
  have c0 := congrArg Alg.fst hv2
  have c1 := congrArg Alg.snd hv2
  simp only [mul_fst, mul_snd, e₂_fst, e₂_snd, zero_fst, zero_snd, A10_2_def] at c0 c1
  have hv0 : v.fst = 0 := by linear_combination c0
  have hv1 : v.snd = 0 := by linear_combination c1 - hv0
  exact hv (by ext <;> [exact hv0; exact hv1])

/-- Intra-family isomorphism criterion for `A_{10,2}`: `b₁' = b₁ + a + a^2`. -/
theorem char2_A10_2_equiv_iff (b₁ b₁' : F) :
    (∃ g : GL (Fin 2) F, (A10_2 b₁).changeBasis g = A10_2 b₁') ↔ ∃ a : F, b₁' = b₁ + a + a ^ 2 := by
  have h2 := two_eq_zero (F := F)
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨e000, _, _, e011, e100, e101, _, e111⟩ :=
      (changeBasis_eq_iff g (A10_2 b₁) (A10_2 b₁')).mp hg
    rw [A10_2_def, A10_2_def] at e000 e011 e100 e101 e111
    dsimp only at e000 e011 e100 e101 e111
    have hy_sq : g 0 1 * (g 0 1 - 1) = 0 := by
      linear_combination -e011 - g 0 1 * g 1 1 * h2
    rcases mul_eq_zero.mp hy_sq with hy0 | hy1
    · have hw1 : g 1 1 = 1 := by
        have hw_sq : g 1 1 * (g 1 1 - 1) = 0 := by rw [hy0] at e111; linear_combination -e111
        rcases mul_eq_zero.mp hw_sq with hw0 | hw1
        · exfalso; have hdet := gl_det_ne_zero g; simp [hy0, hw0] at hdet
        · exact sub_eq_zero.mp hw1
      have hx1 : g 0 0 = 1 := by rw [hy0, hw1] at e101; linear_combination -e101
      rw [hw1, hx1] at e100; exact ⟨g 1 0, by linear_combination e100⟩
    · have hy1' : g 0 1 = 1 := sub_eq_zero.mp hy1
      rw [hy1'] at e111 e000; refine ⟨g 1 1 + g 0 0, ?_⟩
      linear_combination e000 + e111 + (-g 0 0 - g 1 1 * g 0 0 + g 0 0 * g 1 0) * h2
  · rintro ⟨a, rfl⟩
    refine ⟨gLower a 1 one_ne_zero, ?_⟩
    rw [A10_2_def, A10_2_def, changeBasis_gLower_sym]
    ext <;> ring

omit [CharP F 2] in
private theorem hasTwoSidedUnit_A11_2 (b₁ : F) : HasTwoSidedUnit (A11_2 b₁) := by
  rw [hasTwoSidedUnit_iff]
  refine ⟨(A11_2 b₁).e₂,
    fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg Alg.snd h0), fun w ↦ ?_⟩
  constructor <;> ext <;> simp [mul_fst, mul_snd, A11_2_def]

omit [CharP F 2] in
private theorem not_hasAnnihilator_A11_2 (b₁ : F) : ¬ HasAnnihilator (A11_2 b₁) := by
  rw [hasAnnihilator_iff]; rintro ⟨v, hv, hall⟩
  have hv2 := hall (A11_2 b₁).e₂
  have c0 := congrArg Alg.fst hv2
  have c1 := congrArg Alg.snd hv2
  simp only [mul_fst, mul_snd, e₂_fst, e₂_snd, zero_fst, zero_snd, A11_2_def] at c0 c1
  exact hv (by
    ext
    · rw [zero_fst]; linear_combination c0
    · rw [zero_snd]; linear_combination c1)

/-- Intra-family isomorphism criterion for `A_{11,2}`: `∃ a b, b ≠ 0 ∧ b₁' = b^2 * (b₁ + a^2)`. -/
theorem char2_A11_2_equiv_iff (b₁ b₁' : F) :
    (∃ g : GL (Fin 2) F, (A11_2 b₁).changeBasis g = A11_2 b₁') ↔
      ∃ a b : F, b ≠ 0 ∧ b₁' = b ^ 2 * (b₁ + a ^ 2) := by
  have h2 := two_eq_zero (F := F)
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨_, _, _, e011, e100, _, _, e111⟩ :=
      (changeBasis_eq_iff g (A11_2 b₁) (A11_2 b₁')).mp hg
    rw [A11_2_def, A11_2_def] at e011 e100 e111
    dsimp only at e011 e100 e111
    have hy0 : g 0 1 = 0 := by linear_combination e011 + g 0 1 * g 1 1 * h2
    have hw1 : g 1 1 = 1 := by
      have hw_sq : g 1 1 * (g 1 1 - 1) = 0 := by rw [hy0] at e111; linear_combination -e111
      rcases mul_eq_zero.mp hw_sq with hw0 | hw1
      · exfalso; have hdet := gl_det_ne_zero g; simp [hy0, hw0] at hdet
      · exact sub_eq_zero.mp hw1
    have hx_ne : g 0 0 ≠ 0 := fun hx0 ↦ by
      have hdet := gl_det_ne_zero g; simp [hx0, hy0] at hdet
    rw [hw1] at e100; refine ⟨g 1 0 / g 0 0, g 0 0, hx_ne, ?_⟩
    field_simp [hx_ne]; linear_combination e100
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨gl2Mk b 0 (b * a) 1 (by simpa using hb), ?_⟩
    rw [A11_2_def, A11_2_def, changeBasis_eq_iff]
    simp only [gl2Mk_0_0, gl2Mk_0_1, gl2Mk_1_0, gl2Mk_1_1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -(b ^ 2 * a) * h2
    all_goals ring

omit [CharP F 2] in
private theorem not_hasTwoSidedUnit_A12_2 : ¬ HasTwoSidedUnit (A12_2 : StructMatrix F) := by
  rw [hasTwoSidedUnit_iff]; rintro ⟨u, _, hunit⟩
  have c21 := congrArg Alg.snd (hunit (A12_2 : StructMatrix F).e₂).1
  simp only [mul_snd, e₂_fst, e₂_snd, A12_2_def] at c21
  exact zero_ne_one (by linear_combination c21)

omit [CharP F 2] in
private theorem hasAnnihilator_A12_2 : HasAnnihilator (A12_2 : StructMatrix F) := by
  rw [hasAnnihilator_iff]
  refine ⟨(A12_2 : StructMatrix F).e₂,
    fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg Alg.snd h0), fun w ↦ ?_⟩
  ext <;> simp [mul_fst, mul_snd, A12_2_def]

omit [CharP F 2] in
/-- Automorphism characterization for `A_{12,2}`. -/
theorem char2_A12_2_aut_iff (g : GL (Fin 2) F) :
    (A12_2 : StructMatrix F).changeBasis g = A12_2 ↔ g 0 1 = 0 ∧ g 1 1 = g 0 0 ^ 2 := by
  constructor
  · intro hg
    obtain ⟨e000, _, _, _, e100, _, _, _⟩ :=
      (changeBasis_eq_iff g (A12_2 : StructMatrix F) A12_2).mp hg
    rw [A12_2_def] at e000 e100
    dsimp only at e000 e100
    exact ⟨by linear_combination e000, by linear_combination e100⟩
  · rintro ⟨h01, h11⟩
    rw [A12_2_def, changeBasis_eq_iff]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h01, h11, sq]

omit [CharP F 2] in
/-- Intra-family equivalence (rigidity) for `A_{12,2}`. -/
theorem char2_A12_2_equiv_iff :
    (∃ g : GL (Fin 2) F, (A12_2 : StructMatrix F).changeBasis g = A12_2) ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, changeBasis_one _⟩⟩

omit [CharP F 2] in
/-- Unique representative in `.a12`. -/
theorem char2_A12_2_unique {B₁ B₂ : StructMatrix F}
    (h₁ : InChar2Family .a12 B₁) (h₂ : InChar2Family .a12 B₂) : B₁ = B₂ := by
  rw [inChar2Family_a12] at h₁ h₂; exact h₁.trans h₂.symm

end RankZeroOrbit

section TagUniqueness

variable {F : Type*} [Field F] [CharP F 2]

private def char2Bucket : Char2Tag → Fin 8
  | .a1 => 0 | .a2 | .a2_01 | .a3 | .a4 => 1 | .a5 | .a5_10 | .a6 | .a7 => 2
  | .a8 => 3 | .a9 => 4 | .a10 => 5 | .a11 => 6 | .a12 => 7

private noncomputable def mscBucket (B : StructMatrix F) : Fin 8 := by
  classical exact
    if B.traceDet ≠ 0 then 0
    else if ¬ (B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0) then 1
    else if ¬ (B.leftTrace₁ = 0 ∧ B.leftTrace₂ = 0) then 2
    else if NoNontrivDetV2 B then (if NoNontrivQForm B then 3 else 4)
    else if HasTwoSidedUnit B then 6 else if HasAnnihilator B then 7 else 5

omit [CharP F 2] in
private theorem mscBucket_changeBasis (g : GL (Fin 2) F) (B : StructMatrix F) :
    mscBucket (B.changeBasis g) = mscBucket B := by
  classical
  simp only [mscBucket, traceDet_ne_zero_iff_of_changeBasis]
  by_cases hdet : B.traceDet ≠ 0
  · simp [hdet]
  · simp only [hdet, ↓reduceIte, rightTraces_eq_zero_changeBasis]
    by_cases hR : B.rightTrace₁ = 0 ∧ B.rightTrace₂ = 0
    · simp only [hR.1, hR.2, and_self, not_true_eq_false, ↓reduceIte,
        leftTraces_eq_zero_changeBasis]
      by_cases hL : B.leftTrace₁ = 0 ∧ B.leftTrace₂ = 0
      · simp only [hL.1, hL.2, and_self, not_true_eq_false, ↓reduceIte,
          noNontrivDetV2_changeBasis, noNontrivQForm_changeBasis hL.1 hL.2 hR.1 hR.2 g,
          hasTwoSidedUnit_changeBasis, hasAnnihilator_changeBasis]
      · simp [hL]
    · simp [hR]

omit [CharP F 2] in
private theorem traceDet_zero_of_rightTrace_zero {B : StructMatrix F}
    (hr1 : B.rightTrace₁ = 0) (hr2 : B.rightTrace₂ = 0) : B.traceDet = 0 := by
  rw [traceDet_def, hr1, hr2]; simp

private theorem mscBucket_eq_char2Bucket {t : Char2Tag} {B : StructMatrix F}
    (h : InChar2Family t B) : mscBucket B = char2Bucket t := by
  classical
  have h2 := two_eq_zero (F := F)
  have hB1 (a₁ a₄ b₁ b₂ b₄ : F) :
      mscBucket (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F) = 1 := by
    obtain ⟨hr1, hr2⟩ := rightTrace_eq_1_0_of_rank1L a₁ a₄ b₁ b₂ b₄
    have hl2 : (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).leftTrace₂ = 0 := by
      rw [leftTrace₂_def]; linear_combination b₄ * h2
    have hdet : (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).traceDet = 0 := by
      rw [traceDet_def, hr2, hl2]; simp
    have hrne : ¬ ((⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).rightTrace₁ = 0 ∧
        (⟨a₁, b₄, b₄, a₄, b₁, b₂, 1 + a₁, b₄⟩ : StructMatrix F).rightTrace₂ = 0) :=
      fun h0 ↦ one_ne_zero (hr1.symm.trans h0.1)
    simp [mscBucket, hdet, hrne]
  have hB2 (a₁ a₄ b₁ b₄ : F) :
      mscBucket (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F) = 2 := by
    have hr1 : (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).rightTrace₁ = 0 := by
      rw [rightTrace₁_def]; linear_combination a₁ * h2
    have hr2 : (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).rightTrace₂ = 0 := by
      rw [rightTrace₂_def]; linear_combination b₄ * h2
    obtain ⟨hl1, _⟩ := leftTrace_eq_1_0_of_rank1R a₁ a₄ b₁ b₄
    have hlne : ¬ ((⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).leftTrace₁ = 0 ∧
        (⟨a₁, b₄, b₄, a₄, b₁, 1 + a₁, a₁, b₄⟩ : StructMatrix F).leftTrace₂ = 0) :=
      fun h0 ↦ one_ne_zero (hl1.symm.trans h0.1)
    simp [mscBucket, traceDet_zero_of_rightTrace_zero hr1 hr2, hr1, hr2, hlne]
  cases t
  · rcases (inChar2Family_a1 B).mp h with ⟨a₁, a₂, a₄, b₁, rfl⟩
    have hr1 : (A1_2 a₁ a₂ a₄ b₁).rightTrace₁ = 1 := by
      rw [A1_2_def, rightTrace₁_def]; linear_combination a₁ * h2
    have hr2 : (A1_2 a₁ a₂ a₄ b₁).rightTrace₂ = 0 := by
      rw [A1_2_def, rightTrace₂_def]; linear_combination a₂ * h2
    have hl1 : (A1_2 a₁ a₂ a₄ b₁).leftTrace₁ = 0 := by
      rw [A1_2_def, leftTrace₁_def]; linear_combination a₁ * h2
    have hl2 : (A1_2 a₁ a₂ a₄ b₁).leftTrace₂ = 1 := by
      rw [A1_2_def, leftTrace₂_def]; linear_combination a₂ * h2
    simp [mscBucket, char2Bucket,
      show (A1_2 a₁ a₂ a₄ b₁).traceDet ≠ 0 by rw [traceDet_def, hr1, hr2, hl1, hl2]; simp]
  · rcases (inChar2Family_a2 B).mp h with ⟨a₁, a₄, b₂, _, rfl⟩; rw [A2_2_def]; exact hB1 ..
  · rcases (inChar2Family_a2_01 B).mp h with ⟨a₁, rfl⟩; rw [A2_2_def]; exact hB1 ..
  · rcases (inChar2Family_a3 B).mp h with ⟨a₁, a₄, b₂, rfl⟩; rw [A3_2_def]; exact hB1 ..
  · rcases (inChar2Family_a4 B).mp h with ⟨a₁, b₁, b₂, rfl⟩; rw [A4_2_def]; exact hB1 ..
  · rcases (inChar2Family_a5 B).mp h with ⟨a₁, a₄, _, rfl⟩; rw [A5_2_def]; exact hB2 ..
  · rw [inChar2Family_a5_10] at h; rw [h, A5_2_def]; exact hB2 ..
  · rcases (inChar2Family_a6 B).mp h with ⟨a₁, a₄, rfl⟩; rw [A6_2_def]; exact hB2 ..
  · rcases (inChar2Family_a7 B).mp h with ⟨a₁, b₁, rfl⟩; rw [A7_2_def]; exact hB2 ..
  · rcases (inChar2Family_a8 B).mp h with ⟨b₁, hb₁, rfl⟩
    obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (0 : F) b₁ 1 1
    rw [← A8_2_def] at hl1 hl2 hr1 hr2
    simp [mscBucket, char2Bucket, traceDet_zero_of_rightTrace_zero hr1 hr2, hr1, hr2, hl1, hl2,
      noNontrivDetV2_A8_2 hb₁, noNontrivQForm_A8_2 hb₁]
  · rcases (inChar2Family_a9 B).mp h with ⟨b₁, hb₁, rfl⟩
    obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (0 : F) b₁ 0 1
    rw [← A9_2_def] at hl1 hl2 hr1 hr2
    simp [mscBucket, char2Bucket, traceDet_zero_of_rightTrace_zero hr1 hr2, hr1, hr2, hl1, hl2,
      noNontrivDetV2_A9_2 hb₁, not_noNontrivQForm_A9_2 b₁]
  · rcases (inChar2Family_a10 B).mp h with ⟨b₁, rfl⟩
    obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (1 : F) b₁ 1 0
    rw [← A10_2_def] at hl1 hl2 hr1 hr2
    have hdet := not_noNontrivDetV2_of_α₄_zero (B := A10_2 b₁) (by rw [A10_2_def])
    simp [mscBucket, char2Bucket, traceDet_zero_of_rightTrace_zero hr1 hr2, hr1, hr2, hl1, hl2,
      hdet, not_hasTwoSidedUnit_A10_2 b₁, not_hasAnnihilator_A10_2 b₁]
  · rcases (inChar2Family_a11 B).mp h with ⟨b₁, rfl⟩
    obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (0 : F) b₁ 1 0
    rw [← A11_2_def] at hl1 hl2 hr1 hr2
    have hdet := not_noNontrivDetV2_of_α₄_zero (B := A11_2 b₁) (by rw [A11_2_def])
    simp [mscBucket, char2Bucket, traceDet_zero_of_rightTrace_zero hr1 hr2, hr1, hr2, hl1, hl2,
      hdet, hasTwoSidedUnit_A11_2 b₁]
  · rw [inChar2Family_a12] at h; rw [h]
    obtain ⟨hl1, hl2, hr1, hr2⟩ := traces_eq_zero_of_traceless (0 : F) 1 0 0
    rw [← A12_2_def] at hl1 hl2 hr1 hr2
    have hdet := not_noNontrivDetV2_of_α₄_zero (B := (A12_2 : StructMatrix F)) (by rw [A12_2_def])
    simp [mscBucket, char2Bucket, traceDet_zero_of_rightTrace_zero hr1 hr2, hr1, hr2, hl1, hl2,
      hdet, not_hasTwoSidedUnit_A12_2, hasAnnihilator_A12_2]

private inductive R1Tier | nz | z1 | z0 | b4 deriving DecidableEq, Repr

private def r1TierOf : Char2Tag → Option (Bool × R1Tier)
  | .a2 => some (false, .nz) | .a2_01 => some (false, .z1)
  | .a3 => some (false, .z0) | .a4 => some (false, .b4)
  | .a5 => some (true, .nz)  | .a5_10 => some (true, .z1)
  | .a6 => some (true, .z0)  | .a7 => some (true, .b4) | _ => none

private def r1TierLt : R1Tier → R1Tier → Bool
  | .nz, .z1 | .nz, .z0 | .nz, .b4 | .z1, .z0 | .z1, .b4 | .z0, .b4 => true | _, _ => false

private theorem r1_form {t : Char2Tag} {B : StructMatrix F} {isR : Bool} {r : R1Tier}
    (hB : InChar2Family t B) (ht : r1TierOf t = some (isR, r)) :
    ∃ a₁ a₄ b₁ b₂ b₃ b₄ : F, B = ⟨a₁, b₄, b₄, a₄, b₁, b₂, b₃, b₄⟩ ∧
      (if isR then B.leftTrace₁ = 1 ∧ B.leftTrace₂ = 0
        else B.rightTrace₁ = 1 ∧ B.rightTrace₂ = 0) ∧
      (r = .nz → a₄ ≠ 0 ∧ b₄ = 0 ∧ b₁ = 1) ∧
      (r = .z1 → a₄ = 0 ∧ b₄ = 0 ∧ b₁ = 1 ∧ b₂ + b₃ - a₁ = 0) ∧
      (r = .z0 → b₄ = 0 ∧ b₁ = 0) ∧ (r = .b4 → a₄ = 0 ∧ b₄ = 1) := by
  have h2 := two_eq_zero (F := F)
  cases t <;> simp only [r1TierOf, Option.some.injEq, Prod.mk.injEq] at ht <;>
    rcases ht with ⟨rfl, rfl⟩
  · rcases (inChar2Family_a2 B).mp hB with ⟨a₁, a₄, b₂, ha₄, rfl⟩
    exact ⟨a₁, a₄, 1, b₂, 1 + a₁, 0, A2_2_def _ _ _,
      by rw [A2_2_def]; exact rightTrace_eq_1_0_of_rank1L ..,
      fun _ ↦ ⟨ha₄, rfl, rfl⟩, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
  · rcases (inChar2Family_a2_01 B).mp hB with ⟨a₁, rfl⟩
    exact ⟨a₁, 0, 1, 1, 1 + a₁, 0, A2_2_def _ _ _,
      by rw [A2_2_def]; exact rightTrace_eq_1_0_of_rank1L ..,
      by rintro ⟨⟩, fun _ ↦ ⟨rfl, rfl, rfl, by linear_combination h2⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
  · rcases (inChar2Family_a3 B).mp hB with ⟨a₁, a₄, b₂, rfl⟩
    exact ⟨a₁, a₄, 0, b₂, 1 + a₁, 0, A3_2_def _ _ _,
      by rw [A3_2_def]; exact rightTrace_eq_1_0_of_rank1L ..,
      by rintro ⟨⟩, by rintro ⟨⟩, fun _ ↦ ⟨rfl, rfl⟩, by rintro ⟨⟩⟩
  · rcases (inChar2Family_a4 B).mp hB with ⟨a₁, b₁, b₂, rfl⟩
    exact ⟨a₁, 0, b₁, b₂, 1 + a₁, 1, A4_2_def _ _ _,
      by rw [A4_2_def]; exact rightTrace_eq_1_0_of_rank1L ..,
      by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  · rcases (inChar2Family_a5 B).mp hB with ⟨a₁, a₄, ha₄, rfl⟩
    exact ⟨a₁, a₄, 1, 1 + a₁, a₁, 0, A5_2_def _ _,
      by rw [A5_2_def]; exact leftTrace_eq_1_0_of_rank1R ..,
      fun _ ↦ ⟨ha₄, rfl, rfl⟩, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
  · rw [inChar2Family_a5_10] at hB; rw [hB]
    exact ⟨1, 0, 1, 1 + 1, 1, 0, A5_2_def _ _,
      by rw [A5_2_def]; exact leftTrace_eq_1_0_of_rank1R 1 0 1 0,
      by rintro ⟨⟩, fun _ ↦ ⟨rfl, rfl, rfl, by linear_combination h2⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
  · rcases (inChar2Family_a6 B).mp hB with ⟨a₁, a₄, rfl⟩
    exact ⟨a₁, a₄, 0, 1 + a₁, a₁, 0, A6_2_def _ _,
      by rw [A6_2_def]; exact leftTrace_eq_1_0_of_rank1R ..,
      by rintro ⟨⟩, by rintro ⟨⟩, fun _ ↦ ⟨rfl, rfl⟩, by rintro ⟨⟩⟩
  · rcases (inChar2Family_a7 B).mp hB with ⟨a₁, b₁, rfl⟩
    exact ⟨a₁, 0, b₁, 1 + a₁, a₁, 1, A7_2_def _ _,
      by rw [A7_2_def]; exact leftTrace_eq_1_0_of_rank1R ..,
      by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩, fun _ ↦ ⟨rfl, rfl⟩⟩

private theorem rank1_asym {s₁ s₂ : Char2Tag} {M₁ M₂ : StructMatrix F} {k : GL (Fin 2) F}
    {isR : Bool} {r₁ r₂ : R1Tier} (hm₁ : InChar2Family s₁ M₁) (hm₂ : InChar2Family s₂ M₂)
    (hk : M₁.changeBasis k = M₂) (hs₁ : r1TierOf s₁ = some (isR, r₁))
    (hs₂ : r1TierOf s₂ = some (isR, r₂)) (hlt : r1TierLt r₁ r₂ = true) : False := by
  obtain ⟨a₁, a₄, b₁, b₂, b₃, b₄, rfl, pT, pnz, pz1, pz0, _⟩ := r1_form hm₁ hs₁
  obtain ⟨a₁', a₄', b₁', b₂', b₃', b₄', rfl, qT, _, qz1, qz0, qb4⟩ := r1_form hm₂ hs₂
  obtain ⟨hd, hgl⟩ := match isR, pT, qT with
    | false, hA, hB => gl_eq_gLower_of_rightTrace hA.1 hA.2 hB.1 hB.2 hk
    | true, hA, hB => gl_eq_gLower_of_leftTrace hA.1 hA.2 hB.1 hB.2 hk
  rw [hgl, changeBasis_gLower_sym] at hk
  obtain ⟨_, ha₂', _, ha₄', hb₁', _, _, _⟩ := structMatrix_inj hk
  cases r₁ <;> cases r₂ <;> simp [r1TierLt] at hlt
  · rcases pnz rfl with ⟨ha₄, rfl, rfl⟩; rcases qz1 rfl with ⟨rfl, _⟩
    exact mul_ne_zero (pow_ne_zero 2 hd) ha₄ (by linear_combination ha₄')
  · rcases pnz rfl with ⟨ha₄, rfl, rfl⟩; rcases qz0 rfl with ⟨rfl, rfl⟩
    have hc : k 1 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by simpa using ha₂')).resolve_left hd)).resolve_right ha₄
    exact one_div_ne_zero hd (by rw [hc] at hb₁'; linear_combination hb₁')
  · rcases pnz rfl with ⟨ha₄, _⟩; rcases qb4 rfl with ⟨rfl, _⟩
    exact mul_ne_zero (pow_ne_zero 2 hd) ha₄ (by linear_combination ha₄')
  · rcases pz1 rfl with ⟨rfl, rfl, rfl, hzero⟩; rcases qz0 rfl with ⟨rfl, rfl⟩
    exact one_div_ne_zero hd (by rw [hzero] at hb₁'; linear_combination hb₁')
  · rcases pz1 rfl with ⟨rfl, rfl, _⟩; rcases qb4 rfl with ⟨rfl, rfl⟩
    exact zero_ne_one (by linear_combination ha₂')
  · rcases pz0 rfl with ⟨rfl, _⟩; rcases qb4 rfl with ⟨rfl, rfl⟩
    have ha40 : a₄ = 0 := (mul_eq_zero.mp ha₄').resolve_left (pow_ne_zero 2 hd)
    rw [ha40] at ha₂'; exact zero_ne_one (by linear_combination ha₂')

/-- Pairwise disjointness of the 14 normal-form classes in `Theorem \ref{Char2}` under
`changeBasis`. -/
theorem char2_tag_unique {t₁ t₂ : Char2Tag} {B₁ B₂ : StructMatrix F} {g : GL (Fin 2) F}
    (h₁ : InChar2Family t₁ B₁) (h₂ : InChar2Family t₂ B₂) (hg : B₁.changeBasis g = B₂) :
    t₁ = t₂ := by
  have hbk : char2Bucket t₁ = char2Bucket t₂ := by
    rw [← mscBucket_eq_char2Bucket h₁, ← mscBucket_eq_char2Bucket h₂, ← hg, mscBucket_changeBasis]
  by_contra hne
  cases t₁ <;> cases t₂ <;> simp [char2Bucket] at hbk <;> first
    | exact hne rfl
    | exact rank1_asym h₁ h₂ hg rfl rfl (by decide)
    | exact rank1_asym h₂ h₁ (changeBasis_inv_eq hg) rfl rfl (by decide)

end TagUniqueness

end Papers.arxiv_2307_09927
