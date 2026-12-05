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
public import Papers.arxiv_2308_05246.AssocAut
public import Papers.arxiv_2308_05246.AssocProperties
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs
public import Papers.arxiv_2308_05246.MatrixForms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frobenius Form Equations, Canonical Solutions, and Pair Equivalences

Exact characterizations of `form2Cond` on all canonical two-dimensional associative algebras,
determinant-zero inconsistency lemmas, positive `IsFrobeniusPair` constructions, normal-form
reductions, within-family `AlgPairCong` / `FrobeniusPairEquiv` criteria, and cross-family
disjointness for `arXiv:2308.05246`, proved under standard Lean axioms (`main.tex` Section 4).
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section Form2Characterizations
variable {F : Type*} [Field F]

/-- On `A_3(1, 0, 0)`, `form2Cond` holds iff `S` is diagonal. -/
theorem form2Cond_algA3_100_iff (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond (algA3_100 F) S ↔ S 0 1 = 0 ∧ S 1 0 = 0 := by
  rw [form2Cond_iff]; simp only [algA3_100_entries, one_mul, zero_mul, add_zero]
  exact ⟨fun ⟨_, _, h3, _, h5, _, _, _⟩ ↦ ⟨h5, h3.symm⟩, fun ⟨h01, h10⟩ ↦ by simp [h01, h10]⟩
/-- Any matrix satisfying `form2Cond (algA3_100 F)` equals `mat2 (S 0 0) 0 0 (S 1 1)`. -/
theorem form2Cond_algA3_100_eq_mat2 {S : Matrix (Fin 2) (Fin 2) F}
    (h : form2Cond (algA3_100 F) S) : S = mat2 (S 0 0) 0 0 (S 1 1) := by
  obtain ⟨h01, h10⟩ := (form2Cond_algA3_100_iff S).mp h; conv_lhs => rw [← mat2_eta S, h01, h10]
/-- Every solution of `form2Cond` on `A_3(1, 0, 1)` has zero determinant. -/
theorem form2Cond_algA3_101_det_eq_zero (S : Matrix (Fin 2) (Fin 2) F)
    (h : form2Cond (algA3_101 F) S) : S.det = 0 := by
  rw [form2Cond_iff] at h
  simp only [algA3_101_entries, one_mul, zero_mul, add_zero, zero_add] at h
  rcases h with ⟨-, h10, -, -, -, h11, -, -⟩; rw [← mat2_eta S, mat2_det, h10, h11]; ring
/-- `A_3(1, 0, 1)` admits no Frobenius bilinear form. -/
theorem not_exists_isFrobeniusPair_algA3_101 :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) F, IsFrobeniusPair (bilinOfMatrix (algA3_101 F) S) := by
  rintro ⟨S, hS⟩; rw [isFrobeniusPair_structMatrix_iff] at hS
  exact hS.2.1 (form2Cond_algA3_101_det_eq_zero S hS.2.2)
/-- In characteristic `≠ 2`, every solution of `form2Cond` on `A_3(1/2, 0, 0)` is singular. -/
theorem form2Cond_algA3_half00_det_eq_zero (h2 : (2 : F) ≠ 0) (S : Matrix (Fin 2) (Fin 2) F)
    (h : form2Cond (algA3_half00 F) S) : S.det = 0 := by
  have hi : (2⁻¹ : F) ≠ 0 := inv_ne_zero h2
  rw [form2Cond_iff] at h; simp only [algA3_half00_entries, zero_mul, add_zero, zero_add] at h
  rcases h with ⟨-, h2', -, -, -, -, h7, -⟩
  rw [← mat2_eta S, mat2_det, (mul_eq_zero.mp h2'.symm).resolve_left hi,
    (mul_eq_zero.mp h7).resolve_left hi]; ring
/-- In characteristic `≠ 2`, `A_3(1/2, 0, 0)` admits no Frobenius bilinear form. -/
theorem not_exists_isFrobeniusPair_algA3_half00 (h2 : (2 : F) ≠ 0) :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) F, IsFrobeniusPair (bilinOfMatrix (algA3_half00 F) S) := by
  rintro ⟨S, hS⟩; rw [isFrobeniusPair_structMatrix_iff] at hS
  exact hS.2.1 (form2Cond_algA3_half00_det_eq_zero h2 S hS.2.2)
/-- In characteristic `3`, every solution of `form2Cond` on `A_{3,3}(2, 0, 0)` is singular. -/
theorem form2Cond_algA3_3_200_det_eq_zero (h3 : (3 : F) = 0) (S : Matrix (Fin 2) (Fin 2) F)
    (h : form2Cond (algA3_3_200 F) S) : S.det = 0 :=
  form2Cond_algA3_half00_det_eq_zero (two_ne_zero_of_three_eq_zero h3) S
    (algA3_3_200_eq_algA3_half00 h3 ▸ h)
/-- In characteristic `3`, `A_{3,3}(2, 0, 0)` admits no Frobenius bilinear form. -/
theorem not_exists_isFrobeniusPair_algA3_3_200 (h3 : (3 : F) = 0) :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) F, IsFrobeniusPair (bilinOfMatrix (algA3_3_200 F) S) := by
  rw [algA3_3_200_eq_algA3_half00 h3]
  exact not_exists_isFrobeniusPair_algA3_half00 (two_ne_zero_of_three_eq_zero h3)
/-- If `2 ≠ 0`, `form2Cond (algA3_half_a4_half α₄) S ↔ S 1 0 = S 0 1 ∧ S 1 1 = 2 * α₄ * S 0 0`. -/
theorem form2Cond_algA3_half_a4_half_iff (h2 : (2 : F) ≠ 0) (α₄ : F)
    (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond (algA3_half_a4_half α₄) S ↔ S 1 0 = S 0 1 ∧ S 1 1 = 2 * α₄ * S 0 0 := by
  have hi : (2⁻¹ : F) ≠ 0 := inv_ne_zero h2; have h2i : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  rw [form2Cond_iff]; simp only [algA3_half_a4_half_entries, zero_mul, add_zero, zero_add]
  refine ⟨fun ⟨_, h2', _, h4, _, _, _, _⟩ ↦
    ⟨mul_left_cancel₀ hi h2', by linear_combination -2 * h4 - S 1 1 * h2i⟩,
    fun ⟨h10, h11⟩ ↦ ⟨trivial, by rw [h10], trivial, ?_, trivial, ?_, trivial, by rw [h10]⟩⟩
  · rw [h11]; linear_combination -(α₄ * S 0 0) * h2i
  · rw [h11]; linear_combination (α₄ * S 0 0) * h2i
/-- Matrix and determinant of any solution of `form2Cond` on `A_3(1/2, α₄, 1/2)`. -/
theorem form2Cond_algA3_half_a4_half_eq_mat2 (h2 : (2 : F) ≠ 0) {α₄ : F}
    {S : Matrix (Fin 2) (Fin 2) F} (h : form2Cond (algA3_half_a4_half α₄) S) :
    S = mat2 (S 0 0) (S 0 1) (S 0 1) (2 * α₄ * S 0 0) ∧
      S.det = 2 * α₄ * (S 0 0) ^ 2 - (S 0 1) ^ 2 := by
  obtain ⟨h10, h11⟩ := (form2Cond_algA3_half_a4_half_iff h2 α₄ S).mp h
  have hS : S = mat2 (S 0 0) (S 0 1) (S 0 1) (2 * α₄ * S 0 0) := by
    conv_lhs => rw [← mat2_eta S, h10, h11]
  exact ⟨hS, by (conv_lhs => rw [hS]); rw [mat2_det]; ring⟩
/-- For `3 = 0`, `form2Cond (algA3_3_2a42 α₄) S ↔ S 1 0 = S 0 1 ∧ S 1 1 = 2 * α₄ * S 0 0`. -/
theorem form2Cond_algA3_3_2a42_iff (h3 : (3 : F) = 0) (α₄ : F) (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond (algA3_3_2a42 α₄) S ↔ S 1 0 = S 0 1 ∧ S 1 1 = 2 * α₄ * S 0 0 := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact form2Cond_algA3_half_a4_half_iff (two_ne_zero_of_three_eq_zero h3) α₄ S
/-- On `A_{13}` (`A_{12,2}`), `form2Cond` holds iff `S 1 0 = S 0 1` and `S 1 1 = 0`. -/
theorem form2Cond_algA13_iff (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond (algA13 F) S ↔ S 1 0 = S 0 1 ∧ S 1 1 = 0 := by
  rw [form2Cond_iff]; simp only [algA13_entries, one_mul, zero_mul, add_zero, zero_add]
  exact ⟨fun ⟨h1, _, h3, _, _, _, _, _⟩ ↦ ⟨h1, h3.symm⟩, fun ⟨h10, h11⟩ ↦ by simp [h10, h11]⟩
/-- Matrix and determinant of any solution of `form2Cond` on `A_{13}`. -/
theorem form2Cond_algA13_eq_mat2 {S : Matrix (Fin 2) (Fin 2) F} (h : form2Cond (algA13 F) S) :
    S = mat2 (S 0 0) (S 0 1) (S 0 1) 0 ∧ S.det = -(S 0 1) ^ 2 := by
  obtain ⟨h10, h11⟩ := (form2Cond_algA13_iff S).mp h
  have hS : S = mat2 (S 0 0) (S 0 1) (S 0 1) 0 := by conv_lhs => rw [← mat2_eta S, h10, h11]
  exact ⟨hS, by (conv_lhs => rw [hS]); rw [mat2_det]; ring⟩
/-- Every solution of `form2Cond` on `A_{6,2}(1, 0)` is singular. -/
theorem form2Cond_algA6_2_det_eq_zero (S : Matrix (Fin 2) (Fin 2) F)
    (h : form2Cond (algA6_2 F) S) : S.det = 0 := by
  rw [form2Cond_iff] at h; simp only [algA6_2_entries, one_mul, zero_mul, add_zero, zero_add] at h
  rcases h with ⟨-, h2, -, -, -, -, h7, -⟩; rw [← mat2_eta S, mat2_det, h2.symm, h7]; ring
/-- `A_{6,2}(1, 0)` admits no Frobenius bilinear form. -/
theorem not_exists_isFrobeniusPair_algA6_2 :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) F, IsFrobeniusPair (bilinOfMatrix (algA6_2 F) S) := by
  rintro ⟨S, hS⟩; rw [isFrobeniusPair_structMatrix_iff] at hS
  exact hS.2.1 (form2Cond_algA6_2_det_eq_zero S hS.2.2)
/-- `form2Cond (algA4_2 β₁) S` holds iff `S 1 0 = S 0 1` and `S 0 0 = S 0 1 + β₁ * S 1 1`. -/
theorem form2Cond_algA4_2_iff (β₁ : F) (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond (algA4_2 β₁) S ↔ S 1 0 = S 0 1 ∧ S 0 0 = S 0 1 + β₁ * S 1 1 := by
  rw [form2Cond_iff]; simp only [algA4_2_entries, one_mul, zero_mul, add_zero, zero_add]
  exact ⟨fun ⟨_, _, _, _, h5, _, h7, _⟩ ↦ ⟨h7.symm, h5.symm⟩, fun ⟨h10, h00⟩ ↦ by simp [h10, h00]⟩
/-- Explicit matrix form of any solution of `form2Cond` on `A_{4,2}(1, β₁, 0)`. -/
theorem form2Cond_algA4_2_eq_mat2 {β₁ : F} {S : Matrix (Fin 2) (Fin 2) F}
    (h : form2Cond (algA4_2 β₁) S) : S = mat2 (S 0 1 + β₁ * S 1 1) (S 0 1) (S 0 1) (S 1 1) := by
  obtain ⟨h10, h00⟩ := (form2Cond_algA4_2_iff β₁ S).mp h; conv_lhs => rw [← mat2_eta S, h10, h00]
/-- On `A_{11,2}(β₁)`, `form2Cond` holds iff `S 1 0 = S 0 1` and `S 0 0 = β₁ * S 1 1`. -/
theorem form2Cond_algA11_2_iff (β₁ : F) (S : Matrix (Fin 2) (Fin 2) F) :
    form2Cond (algA11_2 β₁) S ↔ S 1 0 = S 0 1 ∧ S 0 0 = β₁ * S 1 1 := by
  rw [form2Cond_iff]; simp only [algA11_2_entries, one_mul, zero_mul, add_zero, zero_add]
  exact ⟨fun ⟨_, _, h3, _, _, _, h7, _⟩ ↦ ⟨h7.symm, h3⟩, fun ⟨h10, h00⟩ ↦ by simp [h10, h00]⟩
/-- Explicit matrix form of any solution of `form2Cond` on `A_{11,2}(β₁)`. -/
theorem form2Cond_algA11_2_eq_mat2 {β₁ : F} {S : Matrix (Fin 2) (Fin 2) F}
    (h : form2Cond (algA11_2 β₁) S) : S = mat2 (β₁ * S 1 1) (S 0 1) (S 0 1) (S 1 1) := by
  obtain ⟨h10, h00⟩ := (form2Cond_algA11_2_iff β₁ S).mp h; conv_lhs => rw [← mat2_eta S, h10, h00]

end Form2Characterizations

section PositiveFrobeniusPairs
variable {F : Type*} [Field F]

private theorem isFrob_iff {M : StructMatrix F} (h : IsAssocStruct M)
    (S : Matrix (Fin 2) (Fin 2) F) :
    IsFrobeniusPair (bilinOfMatrix M S) ↔ S.det ≠ 0 ∧ form2Cond M S :=
  isFrobeniusPair_structMatrix_iff_of_assoc M ((isAssocStruct_iff M).mp h) S
/-- `(A_3(1, 0, 0), mat2 a 0 0 d)` is a Frobenius pair whenever `a * d ≠ 0`. -/
theorem isFrobeniusPair_algA3_100 {a d : F} (had : a * d ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA3_100 F) (mat2 a 0 0 d)) := by
  rw [isFrob_iff isAssocStruct_algA3_100, mat2_det, form2Cond_algA3_100_iff]; simp [had]
/-- Alias of `isFrobeniusPair_algA3_100` for `A_{3,2}(1, 0, 0)`. -/
theorem isFrobeniusPair_algA3_2_100 {a d : F} (had : a * d ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA3_2_100 F) (mat2 a 0 0 d)) :=
  isFrobeniusPair_algA3_100 had
/-- In characteristic `≠ 2`, `(A_3(1/2, 0, 1/2), mat2 a b b 0)` is Frobenius for `b ≠ 0`. -/
theorem isFrobeniusPair_algA3_half_0_half_antidiag (h2 : (2 : F) ≠ 0) (a : F) {b : F}
    (hb : b ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a b b 0)) := by
  rw [isFrob_iff (isAssocStruct_algA3_half_a4_half 0), mat2_det,
    form2Cond_algA3_half_a4_half_iff h2 0]; simp [mul_ne_zero hb hb]
/-- In characteristic `≠ 2`, `(A_3(1/2, 0, 1/2), mat2 a 1 1 0)` is a Frobenius pair. -/
theorem isFrobeniusPair_algA3_half_0_half (h2 : (2 : F) ≠ 0) (a : F) :
    IsFrobeniusPair (bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0)) :=
  isFrobeniusPair_algA3_half_0_half_antidiag h2 a one_ne_zero
/-- `(A_3(1/2, α₄, 1/2), mat2 a b b (2 * α₄ * a))` is Frobenius when `2 ≠ 0` and `det ≠ 0`. -/
theorem isFrobeniusPair_algA3_half_a4_half (h2 : (2 : F) ≠ 0) {α₄ a b : F}
    (hdet : 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a))) := by
  rw [isFrob_iff (isAssocStruct_algA3_half_a4_half α₄), mat2_det,
    form2Cond_algA3_half_a4_half_iff h2 α₄]
  exact ⟨by convert hdet using 1; ring, by simp, by simp⟩
/-- In characteristic `3`, `(A_{3,3}(2, 0, 2), mat2 a b b 0)` is Frobenius for `b ≠ 0`. -/
theorem isFrobeniusPair_algA3_3_2_0_2 (h3 : (3 : F) = 0) (a : F) {b : F} (hb : b ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a b b 0)) := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact isFrobeniusPair_algA3_half_0_half_antidiag (two_ne_zero_of_three_eq_zero h3) a hb
/-- `(A_{3,3}(2, α₄, 2), mat2 a b b (2 * α₄ * a))` is Frobenius when `3 = 0` and `det ≠ 0`. -/
theorem isFrobeniusPair_algA3_3_2a42 (h3 : (3 : F) = 0) {α₄ a b : F}
    (hdet : 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a))) := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact isFrobeniusPair_algA3_half_a4_half (two_ne_zero_of_three_eq_zero h3) hdet
/-- `(A_{12,2}, mat2 a b b 0)` (and `A_{13}`) is a Frobenius pair whenever `b ≠ 0`. -/
theorem isFrobeniusPair_algA12_2 (a : F) {b : F} (hb : b ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA12_2 F) (mat2 a b b 0)) := by
  rw [isFrob_iff isAssocStruct_algA13, mat2_det, form2Cond_algA13_iff]; simp [mul_ne_zero hb hb]
/-- `(A_{13}, mat2 0 b b 0)` is a Frobenius pair whenever `b ≠ 0`. -/
theorem isFrobeniusPair_algA13 {b : F} (hb : b ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA13 F) (mat2 0 b b 0)) :=
  isFrobeniusPair_algA12_2 0 hb
/-- `(A_{4,2}(1, β₁, 0), mat2 (β₁ * d) 0 0 d)` is a Frobenius pair whenever `β₁ * d ≠ 0`. -/
theorem isFrobeniusPair_algA4_2_diag {β₁ d : F} (hβd : β₁ * d ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d)) := by
  rw [isFrob_iff (isAssocStruct_algA4_2 β₁), mat2_det, form2Cond_algA4_2_iff]
  simp [mul_ne_zero hβd (right_ne_zero_of_mul hβd)]
/-- `(A_{4,2}(1, β₁, 0), mat2 b b b 0)` is a Frobenius pair whenever `b ≠ 0`. -/
theorem isFrobeniusPair_algA4_2_antidiag (β₁ : F) {b : F} (hb : b ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA4_2 β₁) (mat2 b b b 0)) := by
  rw [isFrob_iff (isAssocStruct_algA4_2 β₁), mat2_det, form2Cond_algA4_2_iff]; simp [hb]
/-- `(A_{11,2}(β₁), mat2 (β₁ * d) 0 0 d)` is a Frobenius pair whenever `β₁ ≠ 0` and `d ≠ 0`. -/
theorem isFrobeniusPair_algA11_2_diag {β₁ d : F} (hβ : β₁ ≠ 0) (hd : d ≠ 0) :
    IsFrobeniusPair (bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d)) := by
  rw [isFrob_iff (isAssocStruct_algA11_2 β₁), mat2_det, form2Cond_algA11_2_iff]; simp [hβ, hd]
/-- `(A_{11,2}(β₁), mat2 0 1 1 0)` is a Frobenius pair for every `β₁`. -/
theorem isFrobeniusPair_algA11_2_antidiag (β₁ : F) :
    IsFrobeniusPair (bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0)) := by
  rw [isFrob_iff (isAssocStruct_algA11_2 β₁), mat2_det, form2Cond_algA11_2_iff]; simp

end PositiveFrobeniusPairs

section Reductions
variable {F : Type*} [Field F]

private theorem changeBasis_fix_unit {M N : StructMatrix F} {g : GL (Fin 2) F}
    (hcb : M.changeBasis g = N) {x y : F} (huM : IsTwoSidedUnit (M.mkVec x y))
    (huN : IsTwoSidedUnit (N.mkVec x y)) :
    g 0 0 * x + g 0 1 * y = x ∧ g 1 0 * x + g 1 1 * y = y := by
  have hu : IsTwoSidedUnit ((M.changeBasis g).mkVec x y) := hcb.symm ▸ huN
  have heq := eq_of_isTwoSidedUnit
    ((isTwoSidedUnit_map_iff (M.changeBasisAlgEquiv g).symm _).mpr hu) huM
  exact ⟨by simpa using congrArg Alg.fst heq, by simpa using congrArg Alg.snd heq⟩
/-- Basis changes between `algA3_half_a4_half α₄` and `algA3_half_a4_half α'₄` when `2 ≠ 0`. -/
theorem changeBasis_algA3_half_a4_half_eq_iff (h2 : (2 : F) ≠ 0) (α₄ α'₄ : F) (g : GL (Fin 2) F) :
    (algA3_half_a4_half α₄).changeBasis g = algA3_half_a4_half α'₄ ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 ∧ α'₄ = (g 1 1) ^ 2 * α₄ := by
  constructor
  · intro hcb
    obtain ⟨h0, h1⟩ := changeBasis_fix_unit hcb (isTwoSidedUnit_algA3_half_a4_half h2 α₄)
      (isTwoSidedUnit_algA3_half_a4_half h2 α'₄)
    have ha : g 0 0 = 1 := mul_right_cancel₀ h2 (by linear_combination h0)
    have hc : g 1 0 = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_right h2
    have hd0 : g 1 1 ≠ 0 := by
      simpa [Matrix.det_fin_two, ha, hc] using Matrix.GeneralLinearGroup.det_ne_zero g
    have hg : g = gl2Mk 1 (g 0 1) 0 (g 1 1) (by simp [hd0]) := gl2_eq_mk_entries ha rfl hc rfl
    have hb4 := congrArg StructMatrix.β₄ hcb; rw [hg, changeBasis_gl2Mk_β₄] at hb4
    simp only [algA3_half_a4_half_entries] at hb4
    have hb : g 0 1 = 0 := by
      linear_combination hb4 - g 0 1 * inv_mul_cancel₀ h2 - 2⁻¹ * 2 * g 0 1 * mul_inv_cancel₀ hd0
    have ha4 := congrArg StructMatrix.α₄ hcb; rw [hg, changeBasis_gl2Mk_α₄] at ha4
    simp only [algA3_half_a4_half_entries, hb, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      one_mul] at ha4
    exact ⟨ha, hb, hc, by linear_combination -ha4 + (g 1 1) ^ 2 * α₄ * mul_inv_cancel₀ hd0⟩
  · rintro ⟨ha, hb, hc, rfl⟩
    have hd0 : g 1 1 ≠ 0 := (gl2_lower_entries_ne_zero hb).2
    rw [show g = gl2Mk 1 0 0 (g 1 1) (by simp [hd0]) from gl2_eq_mk_entries ha hb hc rfl]
    ext <;> · simp only [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
        changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
        changeBasis_gl2Mk_β₄, algA3_half_a4_half_entries, gl2Mk_1_1]; field_simp [hd0]; ring
/-- When `2 ≠ 0` and `b ≠ 0`, `(algA3_half_a4_half 0, mat2 a b b 0)` reduces to `mat2 a 1 1 0`. -/
theorem algPairOrbit_algA3_half_0_half_reduce (h2 : (2 : F) ≠ 0) (a : F) {b : F} (hb : b ≠ 0) :
    AlgPairOrbit (algA3_half_a4_half (0 : F)) (mat2 a b b 0) (mat2 a 1 1 0) := by
  let g := gl2Mk 1 0 0 b⁻¹ (by simp [hb]); rw [algPairOrbit_iff]
  refine ⟨g, (mem_autSubgroup_iff _ g).mp
    ((mem_autSubgroup_algA3_half_0_half_iff h2 g).mpr (by simp [g, isInG1_iff])), ?_⟩
  rw [congMat_gl_lower_iff (by simp [g])]; simp [g, inv_mul_cancel₀ hb]
/-- When `2 ≠ 0` and `b ≠ 0`, `(algA13 F, mat2 a b b 0)` reduces under `G₄` to `mat2 0 b b 0`. -/
theorem algPairOrbit_algA13_kill_diag (h2 : (2 : F) ≠ 0) (a : F) {b : F} (hb : b ≠ 0) :
    AlgPairOrbit (algA13 F) (mat2 a b b 0) (mat2 0 b b 0) := by
  have h2b : 2 * b ≠ 0 := mul_ne_zero h2 hb
  let g := gl2Mk 1 0 (-a * (2 * b)⁻¹) 1 (by simp); rw [algPairOrbit_iff]
  refine ⟨g, (mem_autSubgroup_iff _ g).mp
    ((mem_autSubgroup_algA13_iff g).mpr (by simp [g, isInG4_iff])), ?_⟩
  rw [congMat_gl_lower_iff (by simp [g])]; refine ⟨?_, by simp [g], by simp [g], by simp [g]⟩
  simp only [g, gl2Mk_0_0, gl2Mk_1_0, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, mul_zero, add_zero]
  linear_combination a * mul_inv_cancel₀ h2b
/-- If `2 = 0`, any `g ∈ Aut(algA13 F)` scales `(mat2 a b b 0) 0 0` by `g 0 0 ^ 2`. -/
theorem congMat_algA13_char2_0_0 (h2 : (2 : F) = 0) {g : GL (Fin 2) F}
    (hg : g ∈ autSubgroup (algA13 F)) (a b : F) :
    congMat g.1 (mat2 a b b 0) 0 0 = g 0 0 ^ 2 * a := by
  have hb0 : g 0 1 = 0 := ((isInG4_iff g).mp ((mem_autSubgroup_algA13_iff g).mp hg)).1
  rw [congMat_gl_lower g hb0, mat2_0_0]
  simp only [mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, mul_zero, add_zero]
  linear_combination (g 0 0 * g 1 0 * b) * h2
/-- Basis changes between `algA4_2 β₁` and `algA4_2 β'₁` in characteristic `2`. -/
theorem changeBasis_algA4_2_eq_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) (g : GL (Fin 2) F) :
    (algA4_2 β₁).changeBasis g = algA4_2 β'₁ ↔
      g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 = 1 ∧ β'₁ = β₁ + g 1 0 + (g 1 0) ^ 2 := by
  constructor
  · intro hcb
    obtain ⟨hb, hd⟩ := changeBasis_fix_unit hcb (isTwoSidedUnit_algA4_2 β₁)
      (isTwoSidedUnit_algA4_2 β'₁)
    simp only [mul_zero, mul_one, zero_add] at hb hd
    have ha0 : g 0 0 ≠ 0 := (gl2_lower_entries_ne_zero hb).1
    have hg : g = gl2Mk (g 0 0) 0 (g 1 0) 1 (by simp [ha0]) := gl2_eq_mk_entries rfl hb rfl hd
    have ha1 := congrArg StructMatrix.α₁ hcb; rw [hg, changeBasis_gl2Mk_α₁] at ha1
    simp only [algA4_2_entries, one_mul, mul_one, zero_mul, add_zero, sub_zero] at ha1
    have ha : g 0 0 = 1 := by
      linear_combination ha1 - g 0 0 * mul_inv_cancel₀ ha0 - (g 0 0 * g 1 0 * (g 0 0)⁻¹) * h2
    have hb1 := congrArg StructMatrix.β₁ hcb; rw [hg, changeBasis_gl2Mk_β₁] at hb1
    simp only [algA4_2_entries, ha, one_mul, mul_one, zero_mul, add_zero, sub_zero,
      inv_one] at hb1
    exact ⟨ha, hb, hd, by linear_combination -hb1 - (g 1 0 + (g 1 0) ^ 2) * h2⟩
  · rintro ⟨ha, hb, hd, rfl⟩; let r := g 1 0
    rw [show g = gl2Mk 1 0 r 1 (by simp) from gl2_eq_mk_entries ha hb rfl hd]; ext
    all_goals simp only [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
      changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
      changeBasis_gl2Mk_β₄, algA4_2_entries, gl2Mk_1_0, zero_mul, sub_zero, inv_one, mul_one]
    all_goals first | (ring; done) | linear_combination r * h2 |
      linear_combination -(r + r ^ 2) * h2
/-- When `2 = 0` and `d ≠ 0`, `(algA4_2 β₁, mat2 (b + β₁ * d) b b d)` reduces to diagonal form. -/
theorem algPairCong_algA4_2_kill_offdiag (h2 : (2 : F) = 0) (β₁ b : F) {d : F} (hd : d ≠ 0) :
    let r := b * d⁻¹; let β'₁ := β₁ + r + r ^ 2
    AlgPairCong (algA4_2 β₁) (mat2 (b + β₁ * d) b b d) (algA4_2 β'₁) (mat2 (β'₁ * d) 0 0 d) := by
  intro r β'₁; rw [algPairCong_iff]; let g := gl2Mk 1 0 r 1 (by simp)
  have hrd : b * d⁻¹ * d = b := inv_mul_cancel_right₀ hd b
  refine ⟨g, (changeBasis_algA4_2_eq_iff h2 β₁ β'₁ g).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [congMat_gl_lower_iff (by simp [g])]
  simp only [g, gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, β'₁, r]
  exact ⟨by linear_combination hrd - (b * d⁻¹ * b) * h2, by linear_combination -hrd - b * h2,
    by linear_combination -hrd - b * h2, by ring⟩
/-- Dichotomy for Frobenius forms on `algA4_2 β₁` in characteristic `2`. -/
theorem algPairCong_algA4_2_frob_cases (h2 : (2 : F) = 0) (β₁ : F) {S : Matrix (Fin 2) (Fin 2) F}
    (hf : form2Cond (algA4_2 β₁) S) (hdet : S.det ≠ 0) :
    (∃ β'₁ d : F, β'₁ * d ≠ 0 ∧
      AlgPairCong (algA4_2 β₁) S (algA4_2 β'₁) (mat2 (β'₁ * d) 0 0 d)) ∨
    (∃ b : F, b ≠ 0 ∧ S = mat2 b b b 0) := by
  have hS := form2Cond_algA4_2_eq_mat2 hf
  by_cases hd : S 1 1 = 0
  · right; rw [hd, mul_zero, add_zero] at hS
    exact ⟨S 0 1, fun hb ↦ hdet (by rw [hS, hb, mat2_det]; ring), hS⟩
  · left; let β'₁ := β₁ + S 0 1 * (S 1 1)⁻¹ + (S 0 1 * (S 1 1)⁻¹) ^ 2
    have hcong := algPairCong_algA4_2_kill_offdiag h2 β₁ (S 0 1) hd
    dsimp only at hcong; rw [← hS, algPairCong_iff] at hcong; rcases hcong with ⟨g, hcb, hmat⟩
    have hdet' : (mat2 (β'₁ * S 1 1) 0 0 (S 1 1)).det ≠ 0 := by
      rw [hmat]; exact (det_congMat_ne_zero_iff g S).mpr hdet
    rw [mat2_det, mul_zero, sub_zero] at hdet'
    exact ⟨β'₁, S 1 1, left_ne_zero_of_mul hdet', (algPairCong_iff _ _ _ _).mpr ⟨g, hcb, hmat⟩⟩
/-- Basis changes between `algA11_2 β₁` and `algA11_2 β'₁` in characteristic `2`. -/
theorem changeBasis_algA11_2_eq_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) (g : GL (Fin 2) F) :
    (algA11_2 β₁).changeBasis g = algA11_2 β'₁ ↔
      g 0 1 = 0 ∧ g 1 1 = 1 ∧ β'₁ = (g 0 0) ^ 2 * β₁ + (g 1 0) ^ 2 := by
  constructor
  · intro hcb
    obtain ⟨hb, hd⟩ := changeBasis_fix_unit hcb (isTwoSidedUnit_algA11_2 β₁)
      (isTwoSidedUnit_algA11_2 β'₁)
    simp only [mul_zero, mul_one, zero_add] at hb hd
    have hq0 : g 0 0 ≠ 0 := (gl2_lower_entries_ne_zero hb).1
    have hg : g = gl2Mk (g 0 0) 0 (g 1 0) 1 (by simp [hq0]) := gl2_eq_mk_entries rfl hb rfl hd
    have hb1 := congrArg StructMatrix.β₁ hcb; rw [hg, changeBasis_gl2Mk_β₁] at hb1
    simp only [algA11_2_entries, one_mul, mul_one, zero_mul, add_zero, zero_add, sub_zero] at hb1
    refine ⟨hb, hd, by linear_combination -hb1 - (g 0 0 * (g 1 0) ^ 2 * (g 0 0)⁻¹) * h2 +
      ((g 0 0) ^ 2 * β₁ + (g 1 0) ^ 2) * mul_inv_cancel₀ hq0⟩
  · rintro ⟨hb, hd, rfl⟩; let q := g 0 0; let r := g 1 0
    have hq0 : q ≠ 0 := (gl2_lower_entries_ne_zero hb).1
    rw [show g = gl2Mk q 0 r 1 (by simp [hq0]) from gl2_eq_mk_entries rfl hb rfl hd]; ext
    all_goals simp only [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
      changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
      changeBasis_gl2Mk_β₄, algA11_2_entries, gl2Mk_0_0, gl2Mk_1_0]
    all_goals field_simp [hq0]
    all_goals first | (ring; done) | linear_combination q * r * h2 |
      linear_combination -(q * r ^ 2) * h2
/-- When `2 = 0` and `d ≠ 0`, `(algA11_2 β₁, mat2 (β₁ * d) b b d)` reduces to diagonal form. -/
theorem algPairCong_algA11_2_kill_offdiag (h2 : (2 : F) = 0) (β₁ b : F) {d : F} (hd : d ≠ 0) :
    let β'₁ := β₁ + (b * d⁻¹) ^ 2
    AlgPairCong (algA11_2 β₁) (mat2 (β₁ * d) b b d) (algA11_2 β'₁) (mat2 (β'₁ * d) 0 0 d) := by
  intro β'₁; rw [algPairCong_iff]; let g := gl2Mk 1 0 (b * d⁻¹) 1 (by simp)
  have hrd : b * d⁻¹ * d = b := inv_mul_cancel_right₀ hd b
  refine ⟨g, (changeBasis_algA11_2_eq_iff h2 β₁ β'₁ g).mpr ⟨rfl, rfl, by simp [g, β'₁]⟩, ?_⟩
  rw [congMat_gl_lower_iff (by simp [g])]
  simp only [g, gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, β'₁]
  exact ⟨by linear_combination -(b * d⁻¹ * b) * h2, by linear_combination -hrd - b * h2,
    by linear_combination -hrd - b * h2, by ring⟩
/-- When `2 = 0` and `b ≠ 0`, `(algA11_2 β₁, mat2 0 b b 0)` reduces to `mat2 0 1 1 0`. -/
theorem algPairCong_algA11_2_scale_antidiag (h2 : (2 : F) = 0) (β₁ : F) {b : F} (hb : b ≠ 0) :
    AlgPairCong (algA11_2 β₁) (mat2 0 b b 0) (algA11_2 (b⁻¹ ^ 2 * β₁)) (mat2 0 1 1 0) := by
  rw [algPairCong_iff]; let g := gl2Mk b⁻¹ 0 0 1 (by simp [hb])
  refine ⟨g, (changeBasis_algA11_2_eq_iff h2 β₁ _ g).mpr ⟨rfl, rfl, by simp [g]⟩, ?_⟩
  rw [congMat_gl_lower_iff (by simp [g])]; simp [g, inv_mul_cancel₀ hb]
/-- Dichotomy for Frobenius forms on `algA11_2 β₁` in characteristic `2`. -/
theorem algPairCong_algA11_2_frob_cases (h2 : (2 : F) = 0) (β₁ : F) {S : Matrix (Fin 2) (Fin 2) F}
    (hf : form2Cond (algA11_2 β₁) S) (hdet : S.det ≠ 0) :
    (∃ β'₁ d : F, β'₁ ≠ 0 ∧ d ≠ 0 ∧
      AlgPairCong (algA11_2 β₁) S (algA11_2 β'₁) (mat2 (β'₁ * d) 0 0 d)) ∨
    (∃ β'₁ : F, AlgPairCong (algA11_2 β₁) S (algA11_2 β'₁) (mat2 0 1 1 0)) := by
  have hS := form2Cond_algA11_2_eq_mat2 hf
  by_cases hd : S 1 1 = 0
  · right; rw [hd, mul_zero] at hS
    have hb : S 0 1 ≠ 0 := fun hb0 ↦ hdet (by rw [hS, hb0, mat2_det]; ring)
    have hcong := algPairCong_algA11_2_scale_antidiag h2 β₁ hb
    rw [← hS] at hcong; exact ⟨(S 0 1)⁻¹ ^ 2 * β₁, hcong⟩
  · left; let β'₁ := β₁ + (S 0 1 * (S 1 1)⁻¹) ^ 2
    have hcong := algPairCong_algA11_2_kill_offdiag h2 β₁ (S 0 1) hd
    dsimp only at hcong; rw [← hS, algPairCong_iff] at hcong; rcases hcong with ⟨g, hcb, hmat⟩
    have hdet' : (mat2 (β'₁ * S 1 1) 0 0 (S 1 1)).det ≠ 0 := by
      rw [hmat]; exact (det_congMat_ne_zero_iff g S).mpr hdet
    rw [mat2_det, mul_zero, sub_zero] at hdet'
    exact ⟨β'₁, S 1 1, left_ne_zero_of_mul (left_ne_zero_of_mul hdet'), hd,
      (algPairCong_iff _ _ _ _).mpr ⟨g, hcb, hmat⟩⟩

end Reductions

section EquivalencesAndDisjointness
variable {F : Type*} [Field F]

/-- Non-isomorphic underlying algebras cannot carry isomorphic bilinear-form pairs. -/
theorem not_pairEquiv_of_not_algEquiv {M N : StructMatrix F}
    (h : ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg)) (S T : Matrix (Fin 2) (Fin 2) F) :
    ¬ Nonempty (bilinOfMatrix M S ≃ₚ[F] bilinOfMatrix N T) := fun ⟨e⟩ ↦ h ⟨e.toNonUnitalAlgEquiv⟩
/-- Non-isomorphic underlying algebras cannot satisfy `AlgPairCong`. -/
theorem not_algPairCong_of_not_algEquiv {M N : StructMatrix F}
    (h : ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg)) (S T : Matrix (Fin 2) (Fin 2) F) :
    ¬ AlgPairCong M S N T := by
  rw [algPairCong_iff_nonempty_pairEquiv]; exact not_pairEquiv_of_not_algEquiv h S T
/-- Exact `AlgPairCong` criterion on `(algA3_100 F, mat2 a 0 0 d)`. -/
theorem algPairCong_algA3_100_iff (a d a' d' : F) :
    AlgPairCong (algA3_100 F) (mat2 a 0 0 d) (algA3_100 F) (mat2 a' 0 0 d') ↔
      a' = a ∧ ∃ t : F, t ≠ 0 ∧ d' = t ^ 2 * d := by
  rw [← algPairOrbit_def, algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA3_100_iff,
    bilinOrbitEquiv_iff]; constructor
  · rintro ⟨g, hg, hmat⟩; obtain ⟨t, ht, rfl⟩ := (isInG1_iff_exists g).mp hg
    rw [congMat_gl_lower_iff (by simp)] at hmat
    exact ⟨by simpa using hmat.1, t, ht, by simpa using hmat.2.2.2⟩
  · rintro ⟨rfl, t, ht, rfl⟩; refine ⟨gl2Mk 1 0 0 t (by simpa using ht), by simp [isInG1_iff], ?_⟩
    rw [congMat_gl_lower_iff (by simp)]; simp
/-- Exact `AlgPairCong` criterion on `(algA3_half_a4_half 0, mat2 a 1 1 0)` when `2 ≠ 0`. -/
theorem algPairCong_algA3_half_0_half_iff (h2 : (2 : F) ≠ 0) (a a' : F) :
    AlgPairCong (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0)
      (algA3_half_a4_half (0 : F)) (mat2 a' 1 1 0) ↔ a' = a := by
  rw [← algPairOrbit_def,
    algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_half_0_half_iff h2),
    bilinOrbitEquiv_iff]; constructor
  · rintro ⟨g, hg, hmat⟩; obtain ⟨t, _, rfl⟩ := (isInG1_iff_exists g).mp hg
    rw [congMat_gl_lower_iff (by simp)] at hmat; simpa using hmat.1
  · rintro rfl; exact ⟨1, by simp [isInG1_iff], by simp⟩
/-- Exact `AlgPairCong` criterion on `(algA3_half_a4_half 0, mat2 a b b 0)` for `b, b' ≠ 0`. -/
theorem algPairCong_algA3_half_0_half_antidiag_iff (h2 : (2 : F) ≠ 0) (a a' : F) {b b' : F}
    (hb : b ≠ 0) (hb' : b' ≠ 0) :
    AlgPairCong (algA3_half_a4_half (0 : F)) (mat2 a b b 0)
      (algA3_half_a4_half (0 : F)) (mat2 a' b' b' 0) ↔ a' = a := by
  have h1 := algPairOrbit_algA3_half_0_half_reduce h2 a hb
  have h2' := algPairOrbit_algA3_half_0_half_reduce h2 a' hb'; rw [algPairOrbit_def] at h1 h2'
  exact ⟨fun h ↦ (algPairCong_algA3_half_0_half_iff h2 a a').mp
    (algPairCong_trans (algPairCong_symm h1) (algPairCong_trans h h2')),
    fun h ↦ algPairCong_trans h1 (algPairCong_trans
      ((algPairCong_algA3_half_0_half_iff h2 a a').mpr h) (algPairCong_symm h2'))⟩
/-- Fixed-`α₄` `AlgPairOrbit` criterion on `algA3_half_a4_half α₄` when `2 ≠ 0` and `α₄ ≠ 0`. -/
theorem algPairOrbit_algA3_half_a4_half_frob_iff (h2 : (2 : F) ≠ 0) {α₄ : F} (hα : α₄ ≠ 0)
    (a b a' b' : F) :
    AlgPairOrbit (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a))
      (mat2 a' b' b' (2 * α₄ * a')) ↔ a' = a ∧ (b' = b ∨ b' = -b) := by
  rw [algPairOrbit_iff_of_autSubgroup (mem_autSubgroup_algA3_half_a4_half_iff h2 hα),
    bilinOrbitEquiv_iff]; constructor
  · rintro ⟨g, hg, hmat⟩; obtain ⟨t, ht, rfl⟩ := (isInG8_iff_exists g).mp hg
    rw [congMat_gl_lower_iff (by simp)] at hmat; rcases ht with rfl | rfl
    · exact ⟨by simpa using hmat.1, Or.inl (by simpa using hmat.2.1)⟩
    · exact ⟨by simpa using hmat.1, Or.inr (by simpa using hmat.2.1)⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨1, by simp [isInG8_iff], by simp⟩
    · refine ⟨gl2Mk 1 0 0 (-1) (by simp), by simp [isInG8_iff], ?_⟩
      rw [congMat_gl_lower_iff (by simp)]; simp
/-- Cross-parameter `AlgPairCong` criterion across all `algA3_half_a4_half` Frobenius forms. -/
theorem algPairCong_algA3_half_a4_half_iff (h2 : (2 : F) ≠ 0) (α₄ α'₄ a b a' b' : F) :
    AlgPairCong (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a))
      (algA3_half_a4_half α'₄) (mat2 a' b' b' (2 * α'₄ * a')) ↔
      a' = a ∧ ∃ r : F, r ≠ 0 ∧ α'₄ = r ^ 2 * α₄ ∧ b' = r * b := by
  rw [algPairCong_iff]; constructor
  · rintro ⟨g, hcb, hmat⟩
    obtain ⟨ha, hb, hc, hα'⟩ := (changeBasis_algA3_half_a4_half_eq_iff h2 α₄ α'₄ g).mp hcb
    have hr : g 1 1 ≠ 0 := (gl2_lower_entries_ne_zero hb).2; rw [congMat_gl_lower_iff hb] at hmat
    simp only [ha, hc, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, one_pow,
      zero_pow (by decide : 2 ≠ 0), one_mul, mul_zero, zero_mul, add_zero] at hmat
    exact ⟨hmat.1, g 1 1, hr, hα', hmat.2.1⟩
  · rintro ⟨rfl, r, hr, rfl, rfl⟩; let g := gl2Mk 1 0 0 r (by simp [hr])
    refine ⟨g, (changeBasis_algA3_half_a4_half_eq_iff h2 α₄ _ g).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [congMat_gl_lower_iff (by simp [g])]; simp [g]; ring
/-- Cross-parameter `AlgPairCong` criterion for `algA3_3_2a42` in characteristic `3`. -/
theorem algPairCong_algA3_3_2a42_iff (h3 : (3 : F) = 0) (α₄ α'₄ a b a' b' : F) :
    AlgPairCong (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a))
      (algA3_3_2a42 α'₄) (mat2 a' b' b' (2 * α'₄ * a')) ↔
      a' = a ∧ ∃ r : F, r ≠ 0 ∧ α'₄ = r ^ 2 * α₄ ∧ b' = r * b := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3, algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact algPairCong_algA3_half_a4_half_iff (two_ne_zero_of_three_eq_zero h3) α₄ α'₄ a b a' b'
/-- Exact `AlgPairCong` criterion on `(algA13 F, mat2 0 b b 0)`. -/
theorem algPairCong_algA13_iff (b b' : F) :
    AlgPairCong (algA13 F) (mat2 0 b b 0) (algA13 F) (mat2 0 b' b' 0) ↔
      ∃ p : F, p ≠ 0 ∧ b' = p ^ 3 * b := by
  rw [← algPairOrbit_def, algPairOrbit_iff_of_autSubgroup mem_autSubgroup_algA13_iff,
    bilinOrbitEquiv_iff]; constructor
  · rintro ⟨g, hg, hmat⟩; obtain ⟨p, s, hp, rfl⟩ := (isInG4_iff_exists g).mp hg
    rw [congMat_gl_lower_iff (by simp)] at hmat; have h01 := hmat.2.1
    simp only [gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_1, mat2_1_1, mul_zero, add_zero] at h01
    exact ⟨p, hp, by linear_combination h01⟩
  · rintro ⟨p, hp, rfl⟩; refine ⟨gl2Mk p 0 0 (p ^ 2) (by simp [hp]), by simp [isInG4_iff], ?_⟩
    rw [congMat_gl_lower_iff (by simp)]; simp [← pow_succ']
/-- Diagonal `(algA4_2 β₁, mat2 (β₁ * d) 0 0 d)` (`d ≠ 0`) pairs force `β'₁ = β₁ ∧ d' = d`. -/
theorem algPairCong_algA4_2_diag_iff (h2 : (2 : F) = 0) {β₁ β'₁ d d' : F} (hd : d ≠ 0) :
    AlgPairCong (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d)
      (algA4_2 β'₁) (mat2 (β'₁ * d') 0 0 d') ↔ β'₁ = β₁ ∧ d' = d := by
  rw [algPairCong_iff]; constructor
  · rintro ⟨g, hcb, hmat⟩
    obtain ⟨ha, hb, h11, hβ'⟩ := (changeBasis_algA4_2_eq_iff h2 β₁ β'₁ g).mp hcb
    rw [congMat_gl_lower_iff hb] at hmat
    simp only [ha, h11, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1, one_pow, one_mul, mul_one,
      mul_zero, zero_add] at hmat
    have hr : g 1 0 = 0 := (mul_eq_zero.mp hmat.2.1.symm).resolve_right hd
    exact ⟨by simp [hβ', hr], hmat.2.2.2⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨1, changeBasis_one _, by simp⟩
/-- `AlgPairCong` criterion on antidiagonal `(algA4_2 β₁, mat2 b b b 0)` pairs when `2 = 0`. -/
theorem algPairCong_algA4_2_antidiag_iff (h2 : (2 : F) = 0) (β₁ β'₁ b b' : F) :
    AlgPairCong (algA4_2 β₁) (mat2 b b b 0) (algA4_2 β'₁) (mat2 b' b' b' 0) ↔
      b' = b ∧ ∃ r : F, β'₁ = β₁ + r + r ^ 2 := by
  rw [algPairCong_iff]; constructor
  · rintro ⟨g, hcb, hmat⟩
    obtain ⟨ha, hb0, h11, hβ'⟩ := (changeBasis_algA4_2_eq_iff h2 β₁ β'₁ g).mp hcb
    rw [congMat_gl_lower_iff hb0] at hmat; have h01 := hmat.2.1
    simp only [ha, h11, mat2_0_1, mat2_1_1, mul_zero, add_zero, one_mul] at h01
    exact ⟨h01, g 1 0, hβ'⟩
  · rintro ⟨hb', r, hβ'⟩; rw [hb', hβ']; let g := gl2Mk 1 0 r 1 (by simp)
    refine ⟨g, (changeBasis_algA4_2_eq_iff h2 β₁ _ g).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [congMat_gl_lower_iff (by simp [g])]; simp [g, ← two_mul, h2]
/-- Diagonal and antidiagonal forms on `algA4_2` are never congruent when `d ≠ 0`. -/
theorem not_algPairCong_algA4_2_diag_antidiag (h2 : (2 : F) = 0) (β₁ β'₁ a b' : F) {d : F}
    (hd : d ≠ 0) : ¬ AlgPairCong (algA4_2 β₁) (mat2 a 0 0 d) (algA4_2 β'₁) (mat2 b' b' b' 0) := by
  rw [algPairCong_iff]; rintro ⟨g, hcb, hmat⟩
  obtain ⟨-, hb0, h11, -⟩ := (changeBasis_algA4_2_eq_iff h2 β₁ β'₁ g).mp hcb
  rw [congMat_gl_lower_iff hb0] at hmat; simp only [h11, mat2_1_1, one_pow, one_mul] at hmat
  exact hd hmat.2.2.2.symm
/-- `AlgPairCong` criterion on diagonal `(algA11_2 β₁, mat2 (β₁ * d) 0 0 d)` pairs (`2 = 0`). -/
theorem algPairCong_algA11_2_diag_iff (h2 : (2 : F) = 0) {β₁ β'₁ d d' : F} (hd : d ≠ 0) :
    AlgPairCong (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d)
      (algA11_2 β'₁) (mat2 (β'₁ * d') 0 0 d') ↔
      d' = d ∧ ∃ q : F, q ≠ 0 ∧ β'₁ = q ^ 2 * β₁ := by
  rw [algPairCong_iff]; constructor
  · rintro ⟨g, hcb, hmat⟩
    obtain ⟨hb0, h11, hβ'⟩ := (changeBasis_algA11_2_eq_iff h2 β₁ β'₁ g).mp hcb
    have hq0 : g 0 0 ≠ 0 := (gl2_lower_entries_ne_zero hb0).1
    rw [congMat_gl_lower_iff hb0] at hmat
    simp only [h11, mat2_0_1, mat2_1_1, one_pow, one_mul, mul_one, mul_zero, zero_add] at hmat
    have hr : g 1 0 = 0 := (mul_eq_zero.mp hmat.2.1.symm).resolve_right hd
    exact ⟨hmat.2.2.2, g 0 0, hq0, by simp [hβ', hr]⟩
  · rintro ⟨rfl, q, hq, rfl⟩; let g := gl2Mk q 0 0 1 (by simp [hq])
    refine ⟨g, (changeBasis_algA11_2_eq_iff h2 β₁ _ g).mpr ⟨rfl, rfl, by simp [g]⟩, ?_⟩
    rw [congMat_gl_lower_iff (by simp [g])]; simp [g]; ring
/-- Antidiagonal `(algA11_2 β₁, mat2 0 1 1 0)` pairs have `AlgPairCong` iff `β'₁ = β₁ + r ^ 2`. -/
theorem algPairCong_algA11_2_antidiag_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) :
    AlgPairCong (algA11_2 β₁) (mat2 0 1 1 0) (algA11_2 β'₁) (mat2 0 1 1 0) ↔
      ∃ r : F, β'₁ = β₁ + r ^ 2 := by
  rw [algPairCong_iff]; constructor
  · rintro ⟨g, hcb, hmat⟩
    obtain ⟨hb0, h11, hβ'⟩ := (changeBasis_algA11_2_eq_iff h2 β₁ β'₁ g).mp hcb
    rw [congMat_gl_lower_iff hb0] at hmat; have h01 := hmat.2.1
    simp only [h11, mat2_0_1, mat2_1_1, mul_one, mul_zero, add_zero] at h01
    exact ⟨g 1 0, by simp [hβ', h01.symm]⟩
  · rintro ⟨r, rfl⟩; let g := gl2Mk 1 0 r 1 (by simp)
    refine ⟨g, (changeBasis_algA11_2_eq_iff h2 β₁ _ g).mpr ⟨rfl, rfl, by simp [g]⟩, ?_⟩
    rw [congMat_gl_lower_iff (by simp [g])]; simp [g, one_add_one_eq_two, h2]
/-- Diagonal and antidiagonal forms on `algA11_2` are never congruent when `d ≠ 0`. -/
theorem not_algPairCong_algA11_2_diag_antidiag (h2 : (2 : F) = 0) (β₁ β'₁ a : F) {d : F}
    (hd : d ≠ 0) : ¬ AlgPairCong (algA11_2 β₁) (mat2 a 0 0 d) (algA11_2 β'₁) (mat2 0 1 1 0) := by
  rw [algPairCong_iff]; rintro ⟨g, hcb, hmat⟩
  obtain ⟨hb0, h11, -⟩ := (changeBasis_algA11_2_eq_iff h2 β₁ β'₁ g).mp hcb
  rw [congMat_gl_lower_iff hb0] at hmat; simp only [h11, mat2_1_1, one_pow, one_mul] at hmat
  exact hd hmat.2.2.2.symm
/-- `AlgPairCong` criterion on `(algA12_2 F, mat2 a b b 0)` pairs in characteristic `2`. -/
theorem algPairCong_algA12_2_iff (h2 : (2 : F) = 0) (a b a' b' : F) :
    AlgPairCong (algA12_2 F) (mat2 a b b 0) (algA12_2 F) (mat2 a' b' b' 0) ↔
      ∃ p : F, p ≠ 0 ∧ a' = p ^ 2 * a ∧ b' = p ^ 3 * b := by
  rw [algPairCong_iff]; constructor
  · rintro ⟨g, hg, hmat⟩
    have hg' : g ∈ autSubgroup (algA13 F) := (mem_autSubgroup_iff _ g).mpr hg
    have h00 := congMat_algA13_char2_0_0 h2 hg' a b
    obtain ⟨p, s, hp, rfl⟩ := (isInG4_iff_exists g).mp ((mem_autSubgroup_algA13_iff g).mp hg')
    have ha' := congrFun (congrFun hmat 0) 0; rw [mat2_0_0, h00, gl2Mk_0_0] at ha'
    rw [congMat_gl_lower_iff (by simp)] at hmat; have h01 := hmat.2.1
    simp only [gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_1, mat2_1_1, mul_zero, add_zero] at h01
    exact ⟨p, hp, ha', by linear_combination h01⟩
  · rintro ⟨p, hp, rfl, rfl⟩; let g := gl2Mk p 0 0 (p ^ 2) (by simp [hp])
    refine ⟨g, (mem_autSubgroup_iff _ g).mp
      ((mem_autSubgroup_algA13_iff g).mpr (by simp [g, isInG4_iff])), ?_⟩
    rw [congMat_gl_lower_iff (by simp [g])]; simp [g, ← pow_succ']
/-- Pairwise non-congruence across the four canonical Frobenius families when `2 ≠ 0`. -/
theorem pairwise_disjoint_frob_charNe2 (h2 : (2 : F) ≠ 0) {α₄ : F} (hα : α₄ ≠ 0)
    (S₁ S₂ S₃ S₄ : Matrix (Fin 2) (Fin 2) F) :
    ¬ AlgPairCong (algA3_100 F) S₁ (algA3_half_a4_half 0) S₂ ∧
    ¬ AlgPairCong (algA3_100 F) S₁ (algA3_half_a4_half α₄) S₃ ∧
    ¬ AlgPairCong (algA3_100 F) S₁ (algA13 F) S₄ ∧
    ¬ AlgPairCong (algA3_half_a4_half 0) S₂ (algA3_half_a4_half α₄) S₃ ∧
    ¬ AlgPairCong (algA3_half_a4_half 0) S₂ (algA13 F) S₄ ∧
    ¬ AlgPairCong (algA3_half_a4_half α₄) S₃ (algA13 F) S₄ := by
  let na := @not_algPairCong_of_not_algEquiv F _
  have hd0 := pairwise_disjoint_charNe2 h2 0; have hdα := pairwise_disjoint_charNe2 h2 α₄
  have h0α : ¬ Nonempty
      ((algA3_half_a4_half (0 : F)).Alg ≃ₙₐ[F] (algA3_half_a4_half α₄).Alg) := by
    rw [algEquiv_algA3_half_a4_half_iff h2 0 α₄]; rintro ⟨_, -, hr⟩; exact hα (by simpa using hr)
  exact ⟨na hd0.2.2.1 S₁ S₂, na hdα.2.2.1 S₁ S₃, na hd0.2.2.2.1 S₁ S₄, na h0α S₂ S₃,
    na hd0.2.2.2.2.2.2.2.2.2 S₂ S₄, na hdα.2.2.2.2.2.2.2.2.2 S₃ S₄⟩
/-- Pairwise non-congruence across the canonical Frobenius families in characteristic `3`. -/
theorem pairwise_disjoint_frob_char3 (h3 : (3 : F) = 0) {α₄ : F} (hα : α₄ ≠ 0)
    (S₁ S₂ S₃ S₄ : Matrix (Fin 2) (Fin 2) F) :
    ¬ AlgPairCong (algA3_3_100 F) S₁ (algA3_3_2a42 0) S₂ ∧
    ¬ AlgPairCong (algA3_3_100 F) S₁ (algA3_3_2a42 α₄) S₃ ∧
    ¬ AlgPairCong (algA3_3_100 F) S₁ (algA13_3 F) S₄ ∧
    ¬ AlgPairCong (algA3_3_2a42 0) S₂ (algA3_3_2a42 α₄) S₃ ∧
    ¬ AlgPairCong (algA3_3_2a42 0) S₂ (algA13_3 F) S₄ ∧
    ¬ AlgPairCong (algA3_3_2a42 α₄) S₃ (algA13_3 F) S₄ := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3 0, algA3_3_2a42_eq_algA3_half_a4_half h3 α₄]
  exact pairwise_disjoint_frob_charNe2 (two_ne_zero_of_three_eq_zero h3) hα S₁ S₂ S₃ S₄
/-- Pairwise non-congruence across all six canonical Frobenius families in characteristic `2`. -/
theorem pairwise_disjoint_frob_char2 (h2 : (2 : F) = 0) (β₁ β'₁ γ₁ γ'₁ b d₁ : F)
    {d : F} (hd : d ≠ 0) (hd₁ : d₁ ≠ 0) (S₁ S₆ : Matrix (Fin 2) (Fin 2) F) :
    let S₂ := mat2 (β₁ * d) 0 0 d; let S₃ := mat2 b b b 0
    let S₄ := mat2 (γ₁ * d₁) 0 0 d₁; let S₅ := mat2 (0 : F) 1 1 0
    ¬ AlgPairCong (algA3_2_100 F) S₁ (algA4_2 β₁) S₂ ∧
    ¬ AlgPairCong (algA3_2_100 F) S₁ (algA4_2 β'₁) S₃ ∧
    ¬ AlgPairCong (algA3_2_100 F) S₁ (algA11_2 γ₁) S₄ ∧
    ¬ AlgPairCong (algA3_2_100 F) S₁ (algA11_2 γ'₁) S₅ ∧
    ¬ AlgPairCong (algA3_2_100 F) S₁ (algA12_2 F) S₆ ∧
    ¬ AlgPairCong (algA4_2 β₁) S₂ (algA4_2 β'₁) S₃ ∧
    ¬ AlgPairCong (algA4_2 β₁) S₂ (algA11_2 γ₁) S₄ ∧
    ¬ AlgPairCong (algA4_2 β₁) S₂ (algA11_2 γ'₁) S₅ ∧
    ¬ AlgPairCong (algA4_2 β₁) S₂ (algA12_2 F) S₆ ∧
    ¬ AlgPairCong (algA4_2 β'₁) S₃ (algA11_2 γ₁) S₄ ∧
    ¬ AlgPairCong (algA4_2 β'₁) S₃ (algA11_2 γ'₁) S₅ ∧
    ¬ AlgPairCong (algA4_2 β'₁) S₃ (algA12_2 F) S₆ ∧
    ¬ AlgPairCong (algA11_2 γ₁) S₄ (algA11_2 γ'₁) S₅ ∧
    ¬ AlgPairCong (algA11_2 γ₁) S₄ (algA12_2 F) S₆ ∧
    ¬ AlgPairCong (algA11_2 γ'₁) S₅ (algA12_2 F) S₆ := by
  intro S₂ S₃ S₄ S₅; let na := @not_algPairCong_of_not_algEquiv F _
  have h1 := pairwise_disjoint_char2 h2 β₁ γ₁; have h2' := pairwise_disjoint_char2 h2 β₁ γ'₁
  have h3 := pairwise_disjoint_char2 h2 β'₁ γ₁; have h4 := pairwise_disjoint_char2 h2 β'₁ γ'₁
  exact ⟨na h1.2.1 S₁ S₂, na h3.2.1 S₁ S₃, na h1.2.2.2.1 S₁ S₄, na h2'.2.2.2.1 S₁ S₅,
    na h1.2.2.2.2.1 S₁ S₆, not_algPairCong_algA4_2_diag_antidiag h2 β₁ β'₁ (β₁ * d) b hd,
    na h1.2.2.2.2.2.2.2.2.2.2.1 S₂ S₄, na h2'.2.2.2.2.2.2.2.2.2.2.1 S₂ S₅,
    na h1.2.2.2.2.2.2.2.2.2.2.2.1 S₂ S₆, na h3.2.2.2.2.2.2.2.2.2.2.1 S₃ S₄,
    na h4.2.2.2.2.2.2.2.2.2.2.1 S₃ S₅, na h3.2.2.2.2.2.2.2.2.2.2.2.1 S₃ S₆,
    not_algPairCong_algA11_2_diag_antidiag h2 γ₁ γ'₁ (γ₁ * d₁) hd₁,
    na h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 S₄ S₆, na h2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2 S₅ S₆⟩

end EquivalencesAndDisjointness

end Papers.arxiv_2308_05246
