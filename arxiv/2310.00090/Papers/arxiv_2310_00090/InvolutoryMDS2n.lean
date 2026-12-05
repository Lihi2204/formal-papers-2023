module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanta Samanta, "On the Counting of
   Involutory MDS Matrices", arXiv:2310.00090 (v4), https://arxiv.org/abs/2310.00090, DOI:
   https://doi.org/10.1007/s12095-024-00756-5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00090.Defs
public import Papers.arxiv_2310_00090.SubmatrixCharacterization

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# General Block Form and Counting of 2n × 2n Involutory MDS Matrices

This module formalizes Section 4 (`\label{Sec:general_2n_MDS}`) of Susanta Samanta,
*On the Counting of Involutory MDS Matrices* (`arXiv:2310.00090v4`), under standard Lean axioms:

* **Lemma 5** (`involutory_mds_block_form`, `\label{Lemma_structure_Inv_MDS}`): every `2n × 2n`
  involutory MDS matrix `M = [[A₁, A₂], [A₃, A₄]]` over a field of characteristic `2` has
  nonsingular blocks `A₃` and `I_n + A₁`, satisfies `A₂ = (I_n + A₁^2) A₃⁻¹` and
  `A₄ = A₃ A₁ A₃⁻¹`, and factors as `M = D * H * D⁻¹` where
  `H = [[A₁, I_n + A₁], [I_n + A₁, A₁]]` is involutory and `D = diag(I_n, A₃ (I_n + A₁)⁻¹)`.
* **Lemma 6** (`card_mds2`, `\label{Lemma_2_MDS_Counting}`): the number of `2 × 2` MDS matrices
  over a finite field `F` of cardinality `2^r` (`r ≥ 1`) is `(2^r - 1)^3 * (2^r - 2)`.
* **Lemma 7** (`card_involutory_mds2`, `\label{Lemma_Inv_2_MDS_Counting}`): the number of `2 × 2`
  involutory MDS matrices over `F` is `(2^r - 1) * (2^r - 2)`.
* **Proposition 2** (`card_involutory_mds4_le`, `\label{Prop_4_MDS_Counting}`): the number of
  `4 × 4` involutory MDS matrices over `F` is at most
  `2^r * (2^r - 1)^3 * (2^r - 2)^2 * (2^r - 3) * (2^r - 4)`.

## Main declarations

* `Papers.arxiv_2310_00090.involutory_mds_block_form`: Lemma 5
  (`\label{Lemma_structure_Inv_MDS}`).
* `Papers.arxiv_2310_00090.card_mds2`: Lemma 6 (`\label{Lemma_2_MDS_Counting}`).
* `Papers.arxiv_2310_00090.card_involutory_mds2`: Lemma 7 (`\label{Lemma_Inv_2_MDS_Counting}`).
* `Papers.arxiv_2310_00090.card_involutory_mds4_le`: Proposition 2 (`\label{Prop_4_MDS_Counting}`).

## Source correspondence

* `IMDS.tex` (`arXiv:2310.00090v4`), Section 4
  (`\label{Sec:general_2n_MDS}`): Lemma 5, Lemma 6, Lemma 7, and Proposition 2.
-/

@[expose] public section

open Matrix TauCeti
open scoped Matrix

namespace Papers.arxiv_2310_00090

/-! ### Characteristic-2 and block-matrix helpers -/

section BlockHelpers

private lemma matrix_add_self_eq_zero {R : Type*} [Ring R] [CharP R 2] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) : M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (M i j)

private lemma matrix_eq_of_add_eq_zero {R : Type*} [Ring R] [CharP R 2] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) R} (h : A + B = 0) : A = B := by
  have h1 : A + B + B = 0 + B := congrArg (· + B) h
  rwa [add_assoc, matrix_add_self_eq_zero, add_zero, zero_add] at h1

private lemma one_add_sq_charTwo {R : Type*} [Ring R] [CharP R 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : (1 + A) ^ 2 = 1 + A ^ 2 := by
  have h : (1 + A) ^ 2 = 1 + (A + A) + A ^ 2 := by
    noncomm_ring
  rw [h, matrix_add_self_eq_zero, add_zero]

private lemma isUnit_of_sq_isUnit {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (h : IsUnit (A ^ 2)) : IsUnit A := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [Matrix.det_pow] at h
  exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp h

private lemma fromBlocks_one_eq {R : Type*} [Zero R] [One R] {n : ℕ} :
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 1 =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private lemma isInvolutory_submatrix_finSumFinEquiv_iff {R : Type*} [Semiring R] {n : ℕ}
    (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    IsInvolutory (B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) ↔ B * B = 1 := by
  rw [isInvolutory_def]
  constructor
  · intro h
    have h' : (B * B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
      rw [Matrix.submatrix_mul (he₂ := finSumFinEquiv.symm.bijective), h]
      ext i j
      simp [Matrix.one_apply]
    exact Matrix.submatrix_injective finSumFinEquiv.symm.surjective
      finSumFinEquiv.symm.surjective h'
  · intro h
    rw [← Matrix.submatrix_mul (he₂ := finSumFinEquiv.symm.bijective), h]
    ext i j
    simp [Matrix.one_apply]

private lemma isUnit_toBlocks₁₂_of_isMDS {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F}
    (hmds : IsMDSMatrix (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) :
    IsUnit M.toBlocks₁₂ := by
  let M' := M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let r : Fin (m + 1) → Fin ((m + 1) + (m + 1)) := fun i ↦ finSumFinEquiv (Sum.inl i)
  let c : Fin (m + 1) → Fin ((m + 1) + (m + 1)) := fun j ↦ finSumFinEquiv (Sum.inr j)
  have hr : Function.Injective r := finSumFinEquiv.injective.comp Sum.inl_injective
  have hc : Function.Injective c := finSumFinEquiv.injective.comp Sum.inr_injective
  have hunit := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega) M').mp hmds
    (m + 1) (by omega) (by omega) r c hr hc
  have heq : M'.submatrix r c = M.toBlocks₁₂ := by
    ext i j
    simp only [M', Matrix.submatrix_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  rwa [heq] at hunit

private lemma isUnit_toBlocks₂₁_of_isMDS {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F}
    (hmds : IsMDSMatrix (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) :
    IsUnit M.toBlocks₂₁ := by
  let M' := M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let r : Fin (m + 1) → Fin ((m + 1) + (m + 1)) := fun i ↦ finSumFinEquiv (Sum.inr i)
  let c : Fin (m + 1) → Fin ((m + 1) + (m + 1)) := fun j ↦ finSumFinEquiv (Sum.inl j)
  have hr : Function.Injective r := finSumFinEquiv.injective.comp Sum.inr_injective
  have hc : Function.Injective c := finSumFinEquiv.injective.comp Sum.inl_injective
  have hunit := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega) M').mp hmds
    (m + 1) (by omega) (by omega) r c hr hc
  have heq : M'.submatrix r c = M.toBlocks₂₁ := by
    ext i j
    simp only [M', Matrix.submatrix_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  rwa [heq] at hunit

/-- Classical decidability of `IsMDSMatrix` for finite-field counting. -/
noncomputable scoped instance instDecidableIsMDSMatrix {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Decidable (IsMDSMatrix M) :=
  Classical.dec _

instance instDecidableIsInvolutory {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Decidable (IsInvolutory M) :=
  decidable_of_iff (M * M = 1) (isInvolutory_def M).symm

end BlockHelpers

/-! ### General block structure of `2n × 2n` involutory MDS matrices (Lemma 5) -/

section Lemma6

/-- **Lemma 5** (`\label{Lemma_structure_Inv_MDS}`): Over a field of characteristic `2`, any
`2n × 2n` involutory MDS matrix `M = [[A₁, A₂], [A₃, A₄]]` satisfies:
(a) `A₃`, `1 + A₁`, and `D = diag(1, A₃ * (1 + A₁)⁻¹)` are nonsingular, and
    `H = [[A₁, 1 + A₁], [1 + A₁, A₁]]` is involutory;
(b) `A₂ = (1 + A₁ ^ 2) * A₃⁻¹` and `A₄ = A₃ * A₁ * A₃⁻¹`;
(c) `M = D * H * D⁻¹`. -/
theorem involutory_mds_block_form {F : Type*} [Field F] [DecidableEq F] [CharP F 2] {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)
    (hinv : IsInvolutory (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm))
    (hmds : IsMDSMatrix (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) :
    let A₁ := M.toBlocks₁₁
    let A₃ := M.toBlocks₂₁
    let H := Matrix.fromBlocks A₁ (1 + A₁) (1 + A₁) A₁
    let D := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) F) 0 0 (A₃ * (1 + A₁)⁻¹)
    (IsUnit A₃ ∧ IsUnit (1 + A₁) ∧ IsUnit D ∧
      IsInvolutory (H.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) ∧
    (M.toBlocks₁₂ = (1 + A₁ ^ 2) * A₃⁻¹ ∧ M.toBlocks₂₂ = A₃ * A₁ * A₃⁻¹) ∧
    M = D * H * D⁻¹ := by
  cases n with
  | zero =>
    exact False.elim (not_isMDSMatrix_zero _ hmds)
  | succ m =>
    dsimp only
    set A₁ := M.toBlocks₁₁
    set A₂ := M.toBlocks₁₂
    set A₃ := M.toBlocks₂₁
    set A₄ := M.toBlocks₂₂
    set H := Matrix.fromBlocks A₁ (1 + A₁) (1 + A₁) A₁
    set D := Matrix.fromBlocks (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 0 (A₃ * (1 + A₁)⁻¹)
    have hA₂_unit : IsUnit A₂ := isUnit_toBlocks₁₂_of_isMDS hmds
    have hA₃_unit : IsUnit A₃ := isUnit_toBlocks₂₁_of_isMDS hmds
    have hA₃_det : IsUnit A₃.det := (Matrix.isUnit_iff_isUnit_det A₃).mp hA₃_unit
    have hA₃_mul_inv : A₃ * A₃⁻¹ = 1 := Matrix.mul_nonsing_inv A₃ hA₃_det
    have hA₃_inv_mul : A₃⁻¹ * A₃ = 1 := Matrix.nonsing_inv_mul A₃ hA₃_det
    have hMM : M * M = 1 := (isInvolutory_submatrix_finSumFinEquiv_iff M).mp hinv
    have hblocks : Matrix.fromBlocks A₁ A₂ A₃ A₄ * Matrix.fromBlocks A₁ A₂ A₃ A₄ =
        Matrix.fromBlocks (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 0 1 := by
      rw [Matrix.fromBlocks_toBlocks, fromBlocks_one_eq]
      exact hMM
    rw [Matrix.fromBlocks_multiply] at hblocks
    have h11 : A₁ * A₁ + A₂ * A₃ = 1 := by
      ext i j
      have h := congrFun (congrFun hblocks (Sum.inl i)) (Sum.inl j)
      simpa using h
    have h21 : A₃ * A₁ + A₄ * A₃ = 0 := by
      ext i j
      have h := congrFun (congrFun hblocks (Sum.inr i)) (Sum.inl j)
      simpa using h
    have hA₂A₃ : A₂ * A₃ = 1 + A₁ ^ 2 := by
      have hsub : A₁ ^ 2 + (A₁ * A₁ + A₂ * A₃) = A₁ ^ 2 + 1 :=
        congrArg (A₁ ^ 2 + ·) h11
      rw [← sq, ← add_assoc, matrix_add_self_eq_zero, zero_add, add_comm (A₁ ^ 2) 1] at hsub
      exact hsub
    have hA₂_eq : A₂ = (1 + A₁ ^ 2) * A₃⁻¹ := by
      calc A₂ = A₂ * (A₃ * A₃⁻¹) := by rw [hA₃_mul_inv, Matrix.mul_one]
        _ = (A₂ * A₃) * A₃⁻¹ := by rw [Matrix.mul_assoc]
        _ = (1 + A₁ ^ 2) * A₃⁻¹ := by rw [hA₂A₃]
    have hA₄A₃ : A₄ * A₃ = A₃ * A₁ := (matrix_eq_of_add_eq_zero h21).symm
    have hA₄_eq : A₄ = A₃ * A₁ * A₃⁻¹ := by
      calc A₄ = A₄ * (A₃ * A₃⁻¹) := by rw [hA₃_mul_inv, Matrix.mul_one]
        _ = (A₄ * A₃) * A₃⁻¹ := by rw [Matrix.mul_assoc]
        _ = A₃ * A₁ * A₃⁻¹ := by rw [hA₄A₃]
    have h1A₁_sq_unit : IsUnit ((1 + A₁) ^ 2) := by
      rw [one_add_sq_charTwo, ← hA₂A₃]
      exact hA₂_unit.mul hA₃_unit
    have h1A₁_unit : IsUnit (1 + A₁) := isUnit_of_sq_isUnit h1A₁_sq_unit
    have h1A₁_det : IsUnit (1 + A₁).det := (Matrix.isUnit_iff_isUnit_det (1 + A₁)).mp h1A₁_unit
    have h1A₁_mul_inv : (1 + A₁) * (1 + A₁)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + A₁) h1A₁_det
    have h1A₁_inv_mul : (1 + A₁)⁻¹ * (1 + A₁) = 1 := Matrix.nonsing_inv_mul (1 + A₁) h1A₁_det
    set D' := Matrix.fromBlocks (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) 0 0 ((1 + A₁) * A₃⁻¹)
    have hDD' : D * D' = 1 := by
      dsimp only [D, D']
      rw [Matrix.fromBlocks_multiply, ← fromBlocks_one_eq]
      congr 1
      · simp
      · simp
      · simp
      · simp only [zero_mul, zero_add]
        calc (A₃ * (1 + A₁)⁻¹) * ((1 + A₁) * A₃⁻¹)
            = A₃ * ((1 + A₁)⁻¹ * (1 + A₁)) * A₃⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [h1A₁_inv_mul, Matrix.mul_one, hA₃_mul_inv]
    have hD'D : D' * D = 1 := by
      dsimp only [D, D']
      rw [Matrix.fromBlocks_multiply, ← fromBlocks_one_eq]
      congr 1
      · simp
      · simp
      · simp
      · simp only [zero_mul, zero_add]
        calc ((1 + A₁) * A₃⁻¹) * (A₃ * (1 + A₁)⁻¹)
            = (1 + A₁) * (A₃⁻¹ * A₃) * (1 + A₁)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hA₃_inv_mul, Matrix.mul_one, h1A₁_mul_inv]
    have hD_unit : IsUnit D := ⟨⟨D, D', hDD', hD'D⟩, rfl⟩
    have hD_inv : D⁻¹ = D' := Matrix.inv_eq_right_inv hDD'
    have hH_inv : IsInvolutory (H.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by
      rw [isInvolutory_submatrix_finSumFinEquiv_iff]
      dsimp only [H]
      rw [Matrix.fromBlocks_multiply, ← fromBlocks_one_eq]
      have hd1 : A₁ * A₁ + (1 + A₁) * (1 + A₁) = 1 := by
        rw [← sq, ← sq, one_add_sq_charTwo,
          add_comm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (A₁ ^ 2),
          ← add_assoc, matrix_add_self_eq_zero, zero_add]
      have hd2 : (1 + A₁) * (1 + A₁) + A₁ * A₁ = 1 := by
        rw [add_comm ((1 + A₁) * (1 + A₁)) (A₁ * A₁), hd1]
      have hoff : A₁ * (1 + A₁) + (1 + A₁) * A₁ = 0 := by
        have hcomm : A₁ * (1 + A₁) = (1 + A₁) * A₁ := by
          rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul]
        rw [hcomm, matrix_add_self_eq_zero]
      have hoff' : (1 + A₁) * A₁ + A₁ * (1 + A₁) = 0 := by
        rw [add_comm ((1 + A₁) * A₁) (A₁ * (1 + A₁)), hoff]
      rw [hd1, hoff, hoff', hd2]
    have hcomm_inv : (1 + A₁)⁻¹ * A₁ * (1 + A₁) = A₁ := by
      have hcomm : A₁ * (1 + A₁) = (1 + A₁) * A₁ := by
        rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul]
      calc (1 + A₁)⁻¹ * A₁ * (1 + A₁) = (1 + A₁)⁻¹ * (A₁ * (1 + A₁)) := by rw [Matrix.mul_assoc]
        _ = (1 + A₁)⁻¹ * ((1 + A₁) * A₁) := by rw [hcomm]
        _ = ((1 + A₁)⁻¹ * (1 + A₁)) * A₁ := by rw [← Matrix.mul_assoc]
        _ = A₁ := by rw [h1A₁_inv_mul, Matrix.one_mul]
    have hM_eq : M = D * H * D⁻¹ := by
      rw [hD_inv]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
      change Matrix.fromBlocks A₁ A₂ A₃ A₄ = D * H * D'
      rw [hA₂_eq, hA₄_eq]
      dsimp only [D, H, D']
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · simp only [Matrix.one_mul, zero_mul, mul_zero, add_zero, zero_add]
        rw [← Matrix.mul_assoc, ← sq, one_add_sq_charTwo]
      · simp only [zero_mul, mul_zero, zero_add, add_zero, Matrix.mul_one]
        rw [Matrix.mul_assoc, h1A₁_inv_mul, Matrix.mul_one]
      · simp only [zero_mul, mul_zero, zero_add]
        symm
        calc A₃ * (1 + A₁)⁻¹ * A₁ * ((1 + A₁) * A₃⁻¹)
            = A₃ * ((1 + A₁)⁻¹ * A₁ * (1 + A₁)) * A₃⁻¹ := by simp only [Matrix.mul_assoc]
          _ = A₃ * A₁ * A₃⁻¹ := by rw [hcomm_inv]
    exact ⟨⟨hA₃_unit, h1A₁_unit, hD_unit, hH_inv⟩, ⟨hA₂_eq, hA₄_eq⟩, hM_eq⟩

end Lemma6

/-! ### Exact count of `2 × 2` MDS matrices over `𝔽_{2^r}` (Lemma 6) -/

section Lemma7

private lemma isMDSMatrix_fin_two_iff {F : Type*} [Field F] [DecidableEq F]
    (M : Matrix (Fin 2) (Fin 2) F) :
    IsMDSMatrix M ↔
      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧ M 1 1 ≠ (M 0 0)⁻¹ * M 0 1 * M 1 0 := by
  rw [isMDSMatrix_iff_forall_submatrix_isUnit (by omega)]
  constructor
  · intro h
    have h1 : ∀ i j : Fin 2, M i j ≠ 0 := by
      intro i j
      have hu := h 1 le_rfl (by omega) (fun _ ↦ i) (fun _ ↦ j)
        (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one] at hu
      exact hu
    have h2 : IsUnit M := by
      have hu := h 2 (by omega) le_rfl id id Function.injective_id Function.injective_id
      simpa using hu
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two] at h2
    refine ⟨h1 0 0, h1 0 1, h1 1 0, h1 1 1, ?_⟩
    intro hd
    apply h2
    rw [hd, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (h1 0 0), one_mul, sub_self]
  · rintro ⟨h00, h01, h10, h11, hdet⟩ g hg1 hg2 r c hr hc
    have hcases : g = 1 ∨ g = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
      obtain ⟨i0, hi0⟩ : ∃ i0, r 0 = i0 := ⟨r 0, rfl⟩
      obtain ⟨j0, hj0⟩ : ∃ j0, c 0 = j0 := ⟨c 0, rfl⟩
      fin_cases i0 <;> fin_cases j0 <;> simp_all
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      have hdet0 : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
        intro h0
        apply hdet
        have hmul : M 0 0 * M 1 1 = M 0 1 * M 1 0 := sub_eq_zero.mp h0
        calc M 1 1 = (M 0 0)⁻¹ * (M 0 0 * M 1 1) := by
              rw [← mul_assoc, inv_mul_cancel₀ h00, one_mul]
          _ = (M 0 0)⁻¹ * M 0 1 * M 1 0 := by rw [hmul, mul_assoc]
      have hr01 : r 0 ≠ r 1 := fun h ↦ absurd (hr h) (by decide)
      have hc01 : c 0 ≠ c 1 := fun h ↦ absurd (hc h) (by decide)
      obtain ⟨i0, hi0⟩ : ∃ i0, r 0 = i0 := ⟨r 0, rfl⟩
      obtain ⟨i1, hi1⟩ : ∃ i1, r 1 = i1 := ⟨r 1, rfl⟩
      obtain ⟨j0, hj0⟩ : ∃ j0, c 0 = j0 := ⟨c 0, rfl⟩
      obtain ⟨j1, hj1⟩ : ∃ j1, c 1 = j1 := ⟨c 1, rfl⟩
      fin_cases i0 <;> fin_cases i1 <;> fin_cases j0 <;> fin_cases j1 <;>
        simp only [hi0, hi1, hj0, hj1, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.submatrix_apply] at *
      all_goals try contradiction
      · exact hdet0
      · intro h
        apply hdet0
        linear_combination -h
      · intro h
        apply hdet0
        linear_combination -h
      · intro h
        apply hdet0
        linear_combination h

/-- **Lemma 6** (`\label{Lemma_2_MDS_Counting}`): Over a finite field `F` of cardinality `2 ^ r`
(`r ≥ 1`), the number of `2 × 2` MDS matrices is `(2 ^ r - 1) ^ 3 * (2 ^ r - 2)`. -/
theorem card_mds2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {M : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix M} =
      (2 ^ r - 1) ^ 3 * (2 ^ r - 2) := by
  classical
  have h2r : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  let NonZero := {x : F // x ≠ 0}
  let DSet (p : NonZero × NonZero × NonZero) :=
    {d : F // d ∉ ({0, p.1.1⁻¹ * p.2.1.1 * p.2.2.1} : Finset F)}
  let e : {M : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix M} ≃
      Σ p : NonZero × NonZero × NonZero, DSet p :=
    { toFun := fun ⟨M, hM⟩ ↦
        have h := (isMDSMatrix_fin_two_iff M).mp hM
        ⟨(⟨M 0 0, h.1⟩, ⟨M 0 1, h.2.1⟩, ⟨M 1 0, h.2.2.1⟩),
          ⟨M 1 1, by simp [h.2.2.2.1, h.2.2.2.2]⟩⟩
      invFun := fun ⟨(a, b, c), d⟩ ↦
        ⟨!![a.1, b.1; c.1, d.1], by
          rw [isMDSMatrix_fin_two_iff]
          have hd := d.2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
          exact ⟨a.2, b.2, c.2, hd.1, hd.2⟩⟩
      left_inv := fun ⟨M, _⟩ ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hcard_nz : Fintype.card NonZero = 2 ^ r - 1 := by
    have h0 : Fintype.card {x : F // x ∉ ({0} : Finset F)} = Fintype.card F - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton]
    have heq : NonZero ≃ {x : F // x ∉ ({0} : Finset F)} :=
      Equiv.subtypeEquivRight fun x ↦ by simp
    rw [Fintype.card_congr heq, h0, hr]
  have hcard_d : ∀ p : NonZero × NonZero × NonZero, Fintype.card (DSet p) = 2 ^ r - 2 := by
    rintro ⟨a, b, c⟩
    have hbad : a.1⁻¹ * b.1 * c.1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero a.2) b.2) c.2
    have hpair : ({0, a.1⁻¹ * b.1 * c.1} : Finset F).card = 2 :=
      Finset.card_pair hbad.symm
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hpair, hr]
  simp_rw [hcard_d]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, hcard_nz,
    smul_eq_mul]
  ring

end Lemma7

/-! ### Exact count of `2 × 2` involutory MDS matrices over `𝔽_{2^r}` (Lemma 7) -/

section Lemma8

private lemma diag_inv_fin_two {F : Type*} [Field F] {d₀ d₁ : F}
    (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    (Matrix.diagonal ![d₀, d₁])⁻¹ = Matrix.diagonal ![d₀⁻¹, d₁⁻¹] := by
  classical
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_inv_cancel₀ hd₀, mul_inv_cancel₀ hd₁]

private lemma conj_diagonal_ffHadamard_fin_two {F : Type*} [Field F]
    (d₀ d₁ α β : F) :
    Matrix.diagonal ![d₀, d₁] * ffHadamard (m := 1) ![α, β] * Matrix.diagonal ![d₀⁻¹, d₁⁻¹] =
      !![d₀ * α * d₀⁻¹, d₀ * β * d₁⁻¹; d₁ * β * d₀⁻¹, d₁ * α * d₁⁻¹] := by
  classical
  have h10 : ffHadamard (m := 1) ![α, β] 1 0 = β := rfl
  have h11 : ffHadamard (m := 1) ![α, β] 1 1 = α := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, h10, h11]

private lemma ffHadamard_fin_two_isInvolutory_mds {F : Type*} [Field F] [DecidableEq F] [CharP F 2]
    {α : F} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    IsInvolutory (ffHadamard (m := 1) ![α, 1 + α]) ∧
      IsMDSMatrix (ffHadamard (m := 1) ![α, 1 + α]) := by
  have h1α : 1 + α ≠ 0 := by
    intro h
    apply hα1
    have h' : 1 + (1 + α) = 1 + 0 := congrArg (1 + ·) h
    rwa [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at h'
  constructor
  · rw [ffHadamard_isInvolutory_iff]
    change ∑ i : Fin 2, (![α, 1 + α] : Fin 2 → F) i = 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_comm 1 α, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [isMDSMatrix_fin_two_iff]
    have h00 : ffHadamard (m := 1) ![α, 1 + α] 0 0 = α := rfl
    have h01 : ffHadamard (m := 1) ![α, 1 + α] 0 1 = 1 + α := rfl
    have h10 : ffHadamard (m := 1) ![α, 1 + α] 1 0 = 1 + α := rfl
    have h11 : ffHadamard (m := 1) ![α, 1 + α] 1 1 = α := rfl
    rw [h00, h01, h10, h11]
    refine ⟨hα0, h1α, h1α, hα0, ?_⟩
    intro h
    have hmul : α * α = (1 + α) * (1 + α) := by
      calc α * α = α * (α⁻¹ * (1 + α) * (1 + α)) := by nth_rw 2 [h]
        _ = (α * α⁻¹) * (1 + α) * (1 + α) := by ring
        _ = (1 + α) * (1 + α) := by rw [mul_inv_cancel₀ hα0, one_mul]
    rw [← sq, ← sq, CharTwo.add_sq, one_pow] at hmul
    have h0 : (0 : F) = 1 := by
      have h' : α ^ 2 + α ^ 2 = α ^ 2 + (1 + α ^ 2) := congrArg (α ^ 2 + ·) hmul
      rwa [CharTwo.add_self_eq_zero, add_comm (1 : F) (α ^ 2), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add] at h'
    exact one_ne_zero h0.symm

/-- **Lemma 7** (`\label{Lemma_Inv_2_MDS_Counting}`): Over a finite field `F` of cardinality `2 ^ r`
(`r ≥ 1`), the number of `2 × 2` involutory MDS matrices is `(2 ^ r - 1) * (2 ^ r - 2)`. -/
theorem card_involutory_mds2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {r : ℕ}
    (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {M : Matrix (Fin 2) (Fin 2) F // IsInvolutory M ∧ IsMDSMatrix M} =
      (2 ^ r - 1) * (2 ^ r - 2) := by
  classical
  have h2r : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  let Param := {p : F × F // p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0}
  let mkMat : Param → Matrix (Fin 2) (Fin 2) F := fun ⟨(α, β), _⟩ ↦
    Matrix.diagonal ![1, (1 + α) * β⁻¹] * ffHadamard (m := 1) ![α, 1 + α] *
      (Matrix.diagonal ![1, (1 + α) * β⁻¹])⁻¹
  have hd_ne : ∀ p : Param, ∀ i : Fin 2, (![1, (1 + p.1.1) * p.1.2⁻¹] : Fin 2 → F) i ≠ 0 := by
    rintro ⟨⟨α, β⟩, _, hα1, hβ0⟩ i
    have h1α : 1 + α ≠ 0 := by
      intro h
      apply hα1
      have h' : 1 + (1 + α) = 1 + 0 := congrArg (1 + ·) h
      rwa [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at h'
    fin_cases i
    · exact one_ne_zero
    · exact mul_ne_zero h1α (inv_ne_zero hβ0)
  have hmkMat_eq : ∀ (α β : F) (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hβ0 : β ≠ 0),
      mkMat ⟨(α, β), hα0, hα1, hβ0⟩ =
        !![α, β; (1 + α) * (1 + α) * β⁻¹, α] := by
    intro α β _ hα1 hβ0
    have h1α : 1 + α ≠ 0 := by
      intro h
      apply hα1
      have h' : 1 + (1 + α) = 1 + 0 := congrArg (1 + ·) h
      rwa [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at h'
    have hd1 : (1 + α) * β⁻¹ ≠ 0 := mul_ne_zero h1α (inv_ne_zero hβ0)
    dsimp only [mkMat]
    rw [diag_inv_fin_two one_ne_zero hd1, conj_diagonal_ffHadamard_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp only [one_mul, inv_one, mul_one, _root_.mul_inv_rev, inv_inv, Fin.zero_eta,
        Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_zero]
      calc (1 + α) * (β * (1 + α)⁻¹) = ((1 + α) * (1 + α)⁻¹) * β := by ring
        _ = β := by rw [mul_inv_cancel₀ h1α, one_mul]
    · simp only [one_mul, inv_one, mul_one, Fin.mk_one, Fin.isValue, Fin.zero_eta,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero]
      ring
    · simp only [one_mul, inv_one, mul_one, _root_.mul_inv_rev, inv_inv, Fin.mk_one,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      calc (1 + α) * β⁻¹ * α * (β * (1 + α)⁻¹)
          = ((1 + α) * (1 + α)⁻¹) * (β⁻¹ * β) * α := by ring
        _ = α := by rw [mul_inv_cancel₀ h1α, inv_mul_cancel₀ hβ0, mul_one, one_mul]
  let e : Param ≃ {M : Matrix (Fin 2) (Fin 2) F // IsInvolutory M ∧ IsMDSMatrix M} :=
    { toFun := fun p ↦
        ⟨mkMat p,
          (isInvolutory_mds_conj_diagonal_iff (hd_ne p)
            (ffHadamard (m := 1) ![p.1.1, 1 + p.1.1])).mpr
            (ffHadamard_fin_two_isInvolutory_mds p.2.1 p.2.2.1)⟩
      invFun := fun ⟨M, hinv, hmds⟩ ↦
        let M' : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F :=
          M.submatrix finSumFinEquiv finSumFinEquiv
        have hM' : M'.submatrix finSumFinEquiv.symm finSumFinEquiv.symm = M := by
          ext i j; simp [M']
        have hblk := involutory_mds_block_form M' (by rwa [hM']) (by rwa [hM'])
        have hM00 : M 0 0 ≠ 0 := ((isMDSMatrix_fin_two_iff M).mp hmds).1
        have hM01 : M 0 1 ≠ 0 := ((isMDSMatrix_fin_two_iff M).mp hmds).2.1
        have h1M00 : 1 + M 0 0 ≠ 0 := by
          have hu := hblk.1.2.1
          rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one] at hu
          exact hu
        have hα1 : M 0 0 ≠ 1 := by
          intro h
          apply h1M00
          rw [h, CharTwo.add_self_eq_zero]
        ⟨(M 0 0, M 0 1), hM00, hα1, hM01⟩
      left_inv := fun p ↦ by
        rcases p with ⟨⟨α, β⟩, hα0, hα1, hβ0⟩
        apply Subtype.ext
        change (mkMat ⟨(α, β), hα0, hα1, hβ0⟩ 0 0, mkMat ⟨(α, β), hα0, hα1, hβ0⟩ 0 1) = (α, β)
        rw [hmkMat_eq α β hα0 hα1 hβ0]
        rfl
      right_inv := fun ⟨M, hinv, hmds⟩ ↦ by
        let M' : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F :=
          M.submatrix finSumFinEquiv finSumFinEquiv
        have hM' : M'.submatrix finSumFinEquiv.symm finSumFinEquiv.symm = M := by
          ext i j; simp [M']
        have hblk := involutory_mds_block_form M' (by rwa [hM']) (by rwa [hM'])
        have hM00 : M 0 0 ≠ 0 := ((isMDSMatrix_fin_two_iff M).mp hmds).1
        have hM01 : M 0 1 ≠ 0 := ((isMDSMatrix_fin_two_iff M).mp hmds).2.1
        have hM10 : M 1 0 ≠ 0 := ((isMDSMatrix_fin_two_iff M).mp hmds).2.2.1
        have h1M00 : 1 + M 0 0 ≠ 0 := by
          have hu := hblk.1.2.1
          rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one] at hu
          exact hu
        have hα1 : M 0 0 ≠ 1 := by
          intro h
          apply h1M00
          rw [h, CharTwo.add_self_eq_zero]
        have h01_eq : M 0 1 = (1 + M 0 0 ^ 2) * (M 1 0)⁻¹ := by
          have h := congrFun (congrFun hblk.2.1.1 0) 0
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply_eq, sq,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Matrix.smul_apply,
            Ring.inverse_eq_inv', smul_eq_mul, mul_one] at h
          rw [← sq] at h
          exact h
        have h11_eq : M 1 1 = M 0 0 := by
          have h := congrFun (congrFun hblk.2.1.2 0) 0
          simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one,
            Matrix.smul_apply, Matrix.one_apply_eq, Ring.inverse_eq_inv', smul_eq_mul,
            mul_one] at h
          calc M 1 1 = M 1 0 * M 0 0 * (M 1 0)⁻¹ := h
            _ = (M 1 0 * (M 1 0)⁻¹) * M 0 0 := by ring
            _ = M 0 0 := by rw [mul_inv_cancel₀ hM10, one_mul]
        have hsq : 1 + M 0 0 ^ 2 = (1 + M 0 0) * (1 + M 0 0) := by
          rw [← sq, CharTwo.add_sq, one_pow]
        apply Subtype.ext
        dsimp only
        rw [hmkMat_eq (M 0 0) (M 0 1) hM00 hα1 hM01]
        ext i j
        fin_cases i <;> fin_cases j
        · simp
        · simp
        · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
          rw [h01_eq, hsq]
          calc (1 + M 0 0) * (1 + M 0 0) * ((1 + M 0 0) * (1 + M 0 0) * (M 1 0)⁻¹)⁻¹
              = (((1 + M 0 0) * (1 + M 0 0)) *
                  ((1 + M 0 0) * (1 + M 0 0))⁻¹) * M 1 0 := by
                rw [mul_inv, inv_inv]
                ring
            _ = M 1 0 := by rw [mul_inv_cancel₀ (mul_ne_zero h1M00 h1M00), one_mul]
        · simp [h11_eq] }
  rw [← Fintype.card_congr e]
  let ASet := {α : F // α ∉ ({0, 1} : Finset F)}
  let BSet := {β : F // β ∉ ({0} : Finset F)}
  let eParam : Param ≃ ASet × BSet :=
    { toFun := fun ⟨(α, β), hα0, hα1, hβ0⟩ ↦
        (⟨α, by simp [hα0, hα1]⟩, ⟨β, by simp [hβ0]⟩)
      invFun := fun ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ ↦
        have hα' : α ≠ 0 ∧ α ≠ 1 := by simpa using hα
        have hβ' : β ≠ 0 := by simpa using hβ
        ⟨(α, β), hα'.1, hα'.2, hβ'⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hA : Fintype.card ASet = 2 ^ r - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair zero_ne_one, hr]
  have hB : Fintype.card BSet = 2 ^ r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, hr]
  rw [Fintype.card_congr eParam, Fintype.card_prod, hA, hB, mul_comm]

end Lemma8

/-! ### Upper bound for `4 × 4` involutory MDS matrices over `𝔽_{2^r}` (Proposition 2) -/

section Theorem4

private lemma submatrix_two_of_isMDS4 {F : Type*} [Field F] [DecidableEq F]
    {M : Matrix (Fin 4) (Fin 4) F} (hmds : IsMDSMatrix M)
    {r₀ r₁ c₀ c₁ : Fin 4} (hr : r₀ ≠ r₁) (hc : c₀ ≠ c₁) :
    M r₀ c₀ * M r₁ c₁ - M r₀ c₁ * M r₁ c₀ ≠ 0 := by
  have hr_inj : Function.Injective ![r₀, r₁] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hc_inj : Function.Injective ![c₀, c₁] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hu := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega) M).mp hmds
    2 (by omega) (by omega) ![r₀, r₁] ![c₀, c₁] hr_inj hc_inj
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two] at hu
  simpa using hu

private lemma entry_ne_zero_of_isMDS4 {F : Type*} [Field F] [DecidableEq F]
    {M : Matrix (Fin 4) (Fin 4) F} (hmds : IsMDSMatrix M) (i j : Fin 4) :
    M i j ≠ 0 := by
  have hu := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega) M).mp hmds
    1 le_rfl (by omega) (fun _ ↦ i) (fun _ ↦ j)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one] at hu
  exact hu

private lemma isMDSMatrix_toBlocks₁₁_four {F : Type*} [Field F] [DecidableEq F]
    {M : Matrix (Fin 4) (Fin 4) F} (hmds : IsMDSMatrix M) :
    IsMDSMatrix
      (M.submatrix (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).toBlocks₁₁ := by
  rw [isMDSMatrix_fin_two_iff]
  have h00 := entry_ne_zero_of_isMDS4 hmds 0 0
  have h01 := entry_ne_zero_of_isMDS4 hmds 0 1
  have h10 := entry_ne_zero_of_isMDS4 hmds 1 0
  have h11 := entry_ne_zero_of_isMDS4 hmds 1 1
  have hd := submatrix_two_of_isMDS4 hmds
    (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 1)
  refine ⟨h00, h01, h10, h11, ?_⟩
  intro h
  change M 1 1 = (M 0 0)⁻¹ * M 0 1 * M 1 0 at h
  apply hd
  have h' : M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
    calc M 0 0 * M 1 1 = M 0 0 * ((M 0 0)⁻¹ * M 0 1 * M 1 0) := by rw [h]
      _ = (M 0 0 * (M 0 0)⁻¹) * M 0 1 * M 1 0 := by ring
      _ = M 0 1 * M 1 0 := by rw [mul_inv_cancel₀ h00, one_mul]
  exact sub_eq_zero.mpr h'

private lemma isMDSMatrix_toBlocks₂₁_four {F : Type*} [Field F] [DecidableEq F]
    {M : Matrix (Fin 4) (Fin 4) F} (hmds : IsMDSMatrix M) :
    IsMDSMatrix
      (M.submatrix (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).toBlocks₂₁ := by
  rw [isMDSMatrix_fin_two_iff]
  have h20 := entry_ne_zero_of_isMDS4 hmds 2 0
  have h21 := entry_ne_zero_of_isMDS4 hmds 2 1
  have h30 := entry_ne_zero_of_isMDS4 hmds 3 0
  have h31 := entry_ne_zero_of_isMDS4 hmds 3 1
  have hd := submatrix_two_of_isMDS4 hmds
    (by decide : (2 : Fin 4) ≠ 3) (by decide : (0 : Fin 4) ≠ 1)
  refine ⟨h20, h21, h30, h31, ?_⟩
  intro h
  change M 3 1 = (M 2 0)⁻¹ * M 2 1 * M 3 0 at h
  apply hd
  have h' : M 2 0 * M 3 1 = M 2 1 * M 3 0 := by
    calc M 2 0 * M 3 1 = M 2 0 * ((M 2 0)⁻¹ * M 2 1 * M 3 0) := by rw [h]
      _ = (M 2 0 * (M 2 0)⁻¹) * M 2 1 * M 3 0 := by ring
      _ = M 2 1 * M 3 0 := by rw [mul_inv_cancel₀ h20, one_mul]
  exact sub_eq_zero.mpr h'

private lemma card_mds2_non_involutory {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r : ℕ} (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {A₁ : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix A₁ ∧ ¬ IsInvolutory A₁} =
      2 ^ r * (2 ^ r - 1) * (2 ^ r - 2) ^ 2 := by
  classical
  have hsum := Fintype.card_subtype_or_disjoint
    (p := fun A : Matrix (Fin 2) (Fin 2) F ↦ IsMDSMatrix A ∧ IsInvolutory A)
    (q := fun A : Matrix (Fin 2) (Fin 2) F ↦ IsMDSMatrix A ∧ ¬ IsInvolutory A)
    (Pi.disjoint_iff.mpr fun _ ↦ Prop.disjoint_iff.mpr fun ⟨⟨_, hi⟩, ⟨_, hni⟩⟩ ↦ hni hi)
  have huniv : {A : Matrix (Fin 2) (Fin 2) F //
      (IsMDSMatrix A ∧ IsInvolutory A) ∨ (IsMDSMatrix A ∧ ¬ IsInvolutory A)} ≃
      {A : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix A} :=
    Equiv.subtypeEquivRight fun A ↦ by
      by_cases h : IsInvolutory A <;> simp [h]
  have hinv_swap : {A : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix A ∧ IsInvolutory A} ≃
      {A : Matrix (Fin 2) (Fin 2) F // IsInvolutory A ∧ IsMDSMatrix A} :=
    Equiv.subtypeEquivRight fun _ ↦ and_comm
  rw [Fintype.card_congr huniv, Fintype.card_congr hinv_swap,
    card_mds2 hr hr1, card_involutory_mds2 hr hr1] at hsum
  set q := 2 ^ r
  have hle2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hle1 : 1 ≤ q := by omega
  have hsub : Fintype.card {A₁ : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix A₁ ∧ ¬ IsInvolutory A₁} =
      (q - 1) ^ 3 * (q - 2) - (q - 1) * (q - 2) := by omega
  have hle_sub : (q - 1) * (q - 2) ≤ (q - 1) ^ 3 * (q - 2) := by
    have h1 : 1 ≤ (q - 1) ^ 2 := one_le_pow₀ (by omega)
    calc (q - 1) * (q - 2) = 1 * ((q - 1) * (q - 2)) := by ring
      _ ≤ (q - 1) ^ 2 * ((q - 1) * (q - 2)) := Nat.mul_le_mul_right _ h1
      _ = (q - 1) ^ 3 * (q - 2) := by ring
  rw [hsub]
  zify [hle_sub, hle2, hle1]
  ring

private lemma card_validA₃_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (hr : Fintype.card F = 2 ^ r)
    (A₁ : Matrix (Fin 2) (Fin 2) F) (hA₁ : IsMDSMatrix A₁) :
    Fintype.card {A₃ : Matrix (Fin 2) (Fin 2) F //
      IsMDSMatrix A₃ ∧ ∀ i k : Fin 2, A₁ k 0 * A₃ i 1 - A₁ k 1 * A₃ i 0 ≠ 0} ≤
      (2 ^ r - 1) ^ 2 * (2 ^ r - 3) * (2 ^ r - 4) := by
  classical
  have hA₁_cond := (isMDSMatrix_fin_two_iff A₁).mp hA₁
  have hA₁_det : A₁ 0 0 * A₁ 1 1 - A₁ 0 1 * A₁ 1 0 ≠ 0 := by
    intro h
    apply hA₁_cond.2.2.2.2
    have hmul : A₁ 0 0 * A₁ 1 1 = A₁ 0 1 * A₁ 1 0 := sub_eq_zero.mp h
    calc A₁ 1 1 = (A₁ 0 0)⁻¹ * (A₁ 0 0 * A₁ 1 1) := by
          rw [← mul_assoc, inv_mul_cancel₀ hA₁_cond.1, one_mul]
      _ = (A₁ 0 0)⁻¹ * A₁ 0 1 * A₁ 1 0 := by rw [hmul, mul_assoc]
  let Row0 := Σ x₀ : {x : F // x ≠ 0},
    {y₀ : F // y₀ ∉ ({0, x₀.1 * (A₁ 0 0)⁻¹ * A₁ 0 1, x₀.1 * (A₁ 1 0)⁻¹ * A₁ 1 1} : Finset F)}
  let Row1 (r₀ : Row0) := Σ x₁ : {x : F // x ≠ 0},
    {y₁ : F // y₁ ∉ ({0, x₁.1 * (A₁ 0 0)⁻¹ * A₁ 0 1, x₁.1 * (A₁ 1 0)⁻¹ * A₁ 1 1,
      x₁.1 * r₀.1.1⁻¹ * r₀.2.1} : Finset F)}
  let f : {A₃ : Matrix (Fin 2) (Fin 2) F //
      IsMDSMatrix A₃ ∧ ∀ i k : Fin 2, A₁ k 0 * A₃ i 1 - A₁ k 1 * A₃ i 0 ≠ 0} →
      Σ r₀ : Row0, Row1 r₀ := fun ⟨A₃, hA₃, hind⟩ ↦
    have hA₃_cond := (isMDSMatrix_fin_two_iff A₃).mp hA₃
    have hy₀ : A₃ 0 1 ∉
        ({0, A₃ 0 0 * (A₁ 0 0)⁻¹ * A₁ 0 1, A₃ 0 0 * (A₁ 1 0)⁻¹ * A₁ 1 1} : Finset F) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hA₃_cond.2.1, ?_, ?_⟩
      · intro h
        apply hind 0 0
        rw [h]
        have : A₁ 0 0 * (A₃ 0 0 * (A₁ 0 0)⁻¹ * A₁ 0 1) = A₁ 0 1 * A₃ 0 0 := by
          calc A₁ 0 0 * (A₃ 0 0 * (A₁ 0 0)⁻¹ * A₁ 0 1)
              = (A₁ 0 0 * (A₁ 0 0)⁻¹) * A₁ 0 1 * A₃ 0 0 := by ring
            _ = A₁ 0 1 * A₃ 0 0 := by rw [mul_inv_cancel₀ hA₁_cond.1, one_mul]
        rw [this, sub_self]
      · intro h
        apply hind 0 1
        rw [h]
        have : A₁ 1 0 * (A₃ 0 0 * (A₁ 1 0)⁻¹ * A₁ 1 1) = A₁ 1 1 * A₃ 0 0 := by
          calc A₁ 1 0 * (A₃ 0 0 * (A₁ 1 0)⁻¹ * A₁ 1 1)
              = (A₁ 1 0 * (A₁ 1 0)⁻¹) * A₁ 1 1 * A₃ 0 0 := by ring
            _ = A₁ 1 1 * A₃ 0 0 := by rw [mul_inv_cancel₀ hA₁_cond.2.2.1, one_mul]
        rw [this, sub_self]
    let r₀ : Row0 := ⟨⟨A₃ 0 0, hA₃_cond.1⟩, ⟨A₃ 0 1, hy₀⟩⟩
    have hy₁ : A₃ 1 1 ∉
        ({0, A₃ 1 0 * (A₁ 0 0)⁻¹ * A₁ 0 1, A₃ 1 0 * (A₁ 1 0)⁻¹ * A₁ 1 1,
          A₃ 1 0 * (A₃ 0 0)⁻¹ * A₃ 0 1} : Finset F) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hA₃_cond.2.2.2.1, ?_, ?_, ?_⟩
      · intro h
        apply hind 1 0
        rw [h]
        have : A₁ 0 0 * (A₃ 1 0 * (A₁ 0 0)⁻¹ * A₁ 0 1) = A₁ 0 1 * A₃ 1 0 := by
          calc A₁ 0 0 * (A₃ 1 0 * (A₁ 0 0)⁻¹ * A₁ 0 1)
              = (A₁ 0 0 * (A₁ 0 0)⁻¹) * A₁ 0 1 * A₃ 1 0 := by ring
            _ = A₁ 0 1 * A₃ 1 0 := by rw [mul_inv_cancel₀ hA₁_cond.1, one_mul]
        rw [this, sub_self]
      · intro h
        apply hind 1 1
        rw [h]
        have : A₁ 1 0 * (A₃ 1 0 * (A₁ 1 0)⁻¹ * A₁ 1 1) = A₁ 1 1 * A₃ 1 0 := by
          calc A₁ 1 0 * (A₃ 1 0 * (A₁ 1 0)⁻¹ * A₁ 1 1)
              = (A₁ 1 0 * (A₁ 1 0)⁻¹) * A₁ 1 1 * A₃ 1 0 := by ring
            _ = A₁ 1 1 * A₃ 1 0 := by rw [mul_inv_cancel₀ hA₁_cond.2.2.1, one_mul]
        rw [this, sub_self]
      · intro h
        apply hA₃_cond.2.2.2.2
        rw [h]
        ring
    ⟨r₀, ⟨⟨A₃ 1 0, hA₃_cond.2.2.1⟩, ⟨A₃ 1 1, hy₁⟩⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨A, _⟩ ⟨B, _⟩ h
    have h00 : A 0 0 = B 0 0 := congrArg (fun z ↦ z.1.1.1) h
    have h01 : A 0 1 = B 0 1 := congrArg (fun z ↦ z.1.2.1) h
    have h10 : A 1 0 = B 1 0 := congrArg (fun z ↦ z.2.1.1) h
    have h11 : A 1 1 = B 1 1 := congrArg (fun z ↦ z.2.2.1) h
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  have hcard_nz : Fintype.card {x : F // x ≠ 0} = 2 ^ r - 1 := by
    have heq : {x : F // x ≠ 0} ≃ {x : F // x ∉ ({0} : Finset F)} :=
      Equiv.subtypeEquivRight fun x ↦ by simp
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_singleton, hr]
  have h_distinct_slopes : (A₁ 0 0)⁻¹ * A₁ 0 1 ≠ (A₁ 1 0)⁻¹ * A₁ 1 1 := by
    intro h
    apply hA₁_det
    have hmul : A₁ 0 0 * A₁ 1 1 = A₁ 0 1 * A₁ 1 0 := by
      calc A₁ 0 0 * A₁ 1 1
          = (A₁ 0 0 * A₁ 1 0) * ((A₁ 1 0)⁻¹ * A₁ 1 1) := by
              calc A₁ 0 0 * A₁ 1 1
                  = A₁ 0 0 * ((A₁ 1 0 * (A₁ 1 0)⁻¹) * A₁ 1 1) := by
                      rw [mul_inv_cancel₀ hA₁_cond.2.2.1, one_mul]
                _ = (A₁ 0 0 * A₁ 1 0) * ((A₁ 1 0)⁻¹ * A₁ 1 1) := by ring
        _ = (A₁ 0 0 * A₁ 1 0) * ((A₁ 0 0)⁻¹ * A₁ 0 1) := by rw [← h]
        _ = (A₁ 0 0 * (A₁ 0 0)⁻¹) * A₁ 0 1 * A₁ 1 0 := by ring
        _ = A₁ 0 1 * A₁ 1 0 := by rw [mul_inv_cancel₀ hA₁_cond.1, one_mul]
    rw [hmul, sub_self]
  have hcard_row0 : Fintype.card Row0 = (2 ^ r - 1) * (2 ^ r - 3) := by
    rw [Fintype.card_sigma]
    have hfiber : ∀ x₀ : {x : F // x ≠ 0},
        Fintype.card
          {y₀ : F //
            y₀ ∉ ({0, x₀.1 * (A₁ 0 0)⁻¹ * A₁ 0 1, x₀.1 * (A₁ 1 0)⁻¹ * A₁ 1 1} : Finset F)} =
          2 ^ r - 3 := by
      intro x₀
      have hn1 : x₀.1 * (A₁ 0 0)⁻¹ * A₁ 0 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero x₀.2 (inv_ne_zero hA₁_cond.1)) hA₁_cond.2.1
      have hn2 : x₀.1 * (A₁ 1 0)⁻¹ * A₁ 1 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero x₀.2 (inv_ne_zero hA₁_cond.2.2.1)) hA₁_cond.2.2.2.1
      have hne12 : x₀.1 * (A₁ 0 0)⁻¹ * A₁ 0 1 ≠ x₀.1 * (A₁ 1 0)⁻¹ * A₁ 1 1 := by
        intro h
        apply h_distinct_slopes
        calc (A₁ 0 0)⁻¹ * A₁ 0 1
            = (x₀.1⁻¹ * x₀.1) * ((A₁ 0 0)⁻¹ * A₁ 0 1) := by rw [inv_mul_cancel₀ x₀.2, one_mul]
          _ = x₀.1⁻¹ * (x₀.1 * (A₁ 0 0)⁻¹ * A₁ 0 1) := by ring
          _ = x₀.1⁻¹ * (x₀.1 * (A₁ 1 0)⁻¹ * A₁ 1 1) := by rw [h]
          _ = (x₀.1⁻¹ * x₀.1) * ((A₁ 1 0)⁻¹ * A₁ 1 1) := by ring
          _ = (A₁ 1 0)⁻¹ * A₁ 1 1 := by rw [inv_mul_cancel₀ x₀.2, one_mul]
      have hset :
          ({0, x₀.1 * (A₁ 0 0)⁻¹ * A₁ 0 1, x₀.1 * (A₁ 1 0)⁻¹ * A₁ 1 1} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
        simp [hn1.symm, hn2.symm]
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hset, hr]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, hcard_nz, smul_eq_mul]
  have hcard_row1 : ∀ r₀ : Row0, Fintype.card (Row1 r₀) = (2 ^ r - 1) * (2 ^ r - 4) := by
    rintro ⟨x₀, y₀⟩
    have hy₀_mem := y₀.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy₀_mem
    rw [Fintype.card_sigma]
    have hfiber : ∀ x₁ : {x : F // x ≠ 0},
        Fintype.card
          {y₁ : F // y₁ ∉ ({0, x₁.1 * (A₁ 0 0)⁻¹ * A₁ 0 1, x₁.1 * (A₁ 1 0)⁻¹ * A₁ 1 1,
            x₁.1 * x₀.1⁻¹ * y₀.1} : Finset F)} = 2 ^ r - 4 := by
      intro x₁
      have hn1 : x₁.1 * (A₁ 0 0)⁻¹ * A₁ 0 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero x₁.2 (inv_ne_zero hA₁_cond.1)) hA₁_cond.2.1
      have hn2 : x₁.1 * (A₁ 1 0)⁻¹ * A₁ 1 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero x₁.2 (inv_ne_zero hA₁_cond.2.2.1)) hA₁_cond.2.2.2.1
      have hn3 : x₁.1 * x₀.1⁻¹ * y₀.1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero x₁.2 (inv_ne_zero x₀.2)) hy₀_mem.1
      have hne12 : x₁.1 * (A₁ 0 0)⁻¹ * A₁ 0 1 ≠ x₁.1 * (A₁ 1 0)⁻¹ * A₁ 1 1 := by
        intro h
        apply h_distinct_slopes
        calc (A₁ 0 0)⁻¹ * A₁ 0 1
            = (x₁.1⁻¹ * x₁.1) * ((A₁ 0 0)⁻¹ * A₁ 0 1) := by rw [inv_mul_cancel₀ x₁.2, one_mul]
          _ = x₁.1⁻¹ * (x₁.1 * (A₁ 0 0)⁻¹ * A₁ 0 1) := by ring
          _ = x₁.1⁻¹ * (x₁.1 * (A₁ 1 0)⁻¹ * A₁ 1 1) := by rw [h]
          _ = (x₁.1⁻¹ * x₁.1) * ((A₁ 1 0)⁻¹ * A₁ 1 1) := by ring
          _ = (A₁ 1 0)⁻¹ * A₁ 1 1 := by rw [inv_mul_cancel₀ x₁.2, one_mul]
      have hne13 : x₁.1 * (A₁ 0 0)⁻¹ * A₁ 0 1 ≠ x₁.1 * x₀.1⁻¹ * y₀.1 := by
        intro h
        apply hy₀_mem.2.1
        calc y₀.1 = (x₀.1 * x₀.1⁻¹) * (x₁.1⁻¹ * x₁.1) * y₀.1 := by
              rw [mul_inv_cancel₀ x₀.2, inv_mul_cancel₀ x₁.2, one_mul, one_mul]
          _ = x₀.1 * x₁.1⁻¹ * (x₁.1 * x₀.1⁻¹ * y₀.1) := by ring
          _ = x₀.1 * x₁.1⁻¹ * (x₁.1 * (A₁ 0 0)⁻¹ * A₁ 0 1) := by rw [← h]
          _ = (x₁.1⁻¹ * x₁.1) * (x₀.1 * (A₁ 0 0)⁻¹ * A₁ 0 1) := by ring
          _ = x₀.1 * (A₁ 0 0)⁻¹ * A₁ 0 1 := by rw [inv_mul_cancel₀ x₁.2, one_mul]
      have hne23 : x₁.1 * (A₁ 1 0)⁻¹ * A₁ 1 1 ≠ x₁.1 * x₀.1⁻¹ * y₀.1 := by
        intro h
        apply hy₀_mem.2.2
        calc y₀.1 = (x₀.1 * x₀.1⁻¹) * (x₁.1⁻¹ * x₁.1) * y₀.1 := by
              rw [mul_inv_cancel₀ x₀.2, inv_mul_cancel₀ x₁.2, one_mul, one_mul]
          _ = x₀.1 * x₁.1⁻¹ * (x₁.1 * x₀.1⁻¹ * y₀.1) := by ring
          _ = x₀.1 * x₁.1⁻¹ * (x₁.1 * (A₁ 1 0)⁻¹ * A₁ 1 1) := by rw [← h]
          _ = (x₁.1⁻¹ * x₁.1) * (x₀.1 * (A₁ 1 0)⁻¹ * A₁ 1 1) := by ring
          _ = x₀.1 * (A₁ 1 0)⁻¹ * A₁ 1 1 := by rw [inv_mul_cancel₀ x₁.2, one_mul]
      have hset : ({0, x₁.1 * (A₁ 0 0)⁻¹ * A₁ 0 1, x₁.1 * (A₁ 1 0)⁻¹ * A₁ 1 1,
          x₁.1 * x₀.1⁻¹ * y₀.1} : Finset F).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne23]
        · simp [hne12, hne13]
        · simp [hn1.symm, hn2.symm, hn3.symm]
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hset, hr]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, hcard_nz, smul_eq_mul]
  calc Fintype.card {A₃ : Matrix (Fin 2) (Fin 2) F //
        IsMDSMatrix A₃ ∧ ∀ i k : Fin 2, A₁ k 0 * A₃ i 1 - A₁ k 1 * A₃ i 0 ≠ 0}
      ≤ Fintype.card (Σ r₀ : Row0, Row1 r₀) := Fintype.card_le_of_injective f hf_inj
    _ = (2 ^ r - 1) ^ 2 * (2 ^ r - 3) * (2 ^ r - 4) := by
        rw [Fintype.card_sigma]
        simp_rw [hcard_row1]
        rw [Finset.sum_const, Finset.card_univ, hcard_row0, smul_eq_mul]
        ring

/-- **Proposition 2** (`\label{Prop_4_MDS_Counting}`): Over a finite field `F` of cardinality
`2 ^ r` (`r ≥ 1`), the number of `4 × 4` involutory MDS matrices is at most
`2 ^ r * (2 ^ r - 1) ^ 3 * (2 ^ r - 2) ^ 2 * (2 ^ r - 3) * (2 ^ r - 4)`. -/
theorem card_involutory_mds4_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r : ℕ} (hr : Fintype.card F = 2 ^ r) (hr1 : 1 ≤ r) :
    Fintype.card {M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ IsMDSMatrix M} ≤
      2 ^ r * (2 ^ r - 1) ^ 3 * (2 ^ r - 2) ^ 2 * (2 ^ r - 3) * (2 ^ r - 4) := by
  classical
  let e22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let ValidA₁ := {A₁ : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix A₁ ∧ ¬ IsInvolutory A₁}
  let ValidA₃ (A₁ : ValidA₁) := {A₃ : Matrix (Fin 2) (Fin 2) F //
    IsMDSMatrix A₃ ∧ ∀ i k : Fin 2, A₁.1 k 0 * A₃ i 1 - A₁.1 k 1 * A₃ i 0 ≠ 0}
  let proj : {M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ IsMDSMatrix M} →
      Σ A₁ : ValidA₁, ValidA₃ A₁ := fun ⟨M, hinv, hmds⟩ ↦
    let M' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F := M.submatrix e22 e22
    have hM' : M'.submatrix e22.symm e22.symm = M := by
      ext i j; simp [M']
    have hblk := involutory_mds_block_form M' (by rwa [hM']) (by rwa [hM'])
    have hA₁_mds : IsMDSMatrix M'.toBlocks₁₁ := isMDSMatrix_toBlocks₁₁_four hmds
    have hA₁_ninv : ¬ IsInvolutory M'.toBlocks₁₁ := by
      intro hi
      rw [isInvolutory_iff_sq_eq_one] at hi
      have h12 : M'.toBlocks₁₂ = 0 := by
        rw [hblk.2.1.1, hi, matrix_add_self_eq_zero, Matrix.zero_mul]
      have h02 : M 0 2 = 0 := by
        have h := congrFun (congrFun h12 0) 0
        simp only [M', e22, Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.zero_apply] at h
        exact h
      exact entry_ne_zero_of_isMDS4 hmds 0 2 h02
    have hA₃_mds : IsMDSMatrix M'.toBlocks₂₁ := isMDSMatrix_toBlocks₂₁_four hmds
    have hind : ∀ i k : Fin 2,
        M'.toBlocks₁₁ k 0 * M'.toBlocks₂₁ i 1 - M'.toBlocks₁₁ k 1 * M'.toBlocks₂₁ i 0 ≠ 0 := by
      intro i k
      have hk : (k.castAdd 2 : Fin 4) ≠ (i.natAdd 2 : Fin 4) := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
        omega
      exact submatrix_two_of_isMDS4 hmds hk (by decide : (0 : Fin 4) ≠ 1)
    ⟨⟨M'.toBlocks₁₁, hA₁_mds, hA₁_ninv⟩, ⟨M'.toBlocks₂₁, hA₃_mds, hind⟩⟩
  have hproj_inj : Function.Injective proj := by
    rintro ⟨M₁, hinv₁, hmds₁⟩ ⟨M₂, hinv₂, hmds₂⟩ h
    let M₁' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F := M₁.submatrix e22 e22
    let M₂' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F := M₂.submatrix e22 e22
    have hM₁' : M₁'.submatrix e22.symm e22.symm = M₁ := by
      ext i j; simp [M₁']
    have hM₂' : M₂'.submatrix e22.symm e22.symm = M₂ := by
      ext i j; simp [M₂']
    have hblk₁ := involutory_mds_block_form M₁' (by rwa [hM₁']) (by rwa [hM₁'])
    have hblk₂ := involutory_mds_block_form M₂' (by rwa [hM₂']) (by rwa [hM₂'])
    have hA₁_eq : M₁'.toBlocks₁₁ = M₂'.toBlocks₁₁ := congrArg (fun z ↦ z.1.1) h
    have hA₃_eq : M₁'.toBlocks₂₁ = M₂'.toBlocks₂₁ := congrArg (fun z ↦ z.2.1) h
    have hA₂_eq : M₁'.toBlocks₁₂ = M₂'.toBlocks₁₂ := by
      rw [hblk₁.2.1.1, hblk₂.2.1.1, hA₁_eq, hA₃_eq]
    have hA₄_eq : M₁'.toBlocks₂₂ = M₂'.toBlocks₂₂ := by
      rw [hblk₁.2.1.2, hblk₂.2.1.2, hA₁_eq, hA₃_eq]
    have hM'_eq : M₁' = M₂' := by
      rw [← Matrix.fromBlocks_toBlocks M₁', ← Matrix.fromBlocks_toBlocks M₂',
        hA₁_eq, hA₂_eq, hA₃_eq, hA₄_eq]
    apply Subtype.ext
    dsimp only
    rw [← hM₁', ← hM₂', hM'_eq]
  calc Fintype.card {M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ IsMDSMatrix M}
      ≤ Fintype.card (Σ A₁ : ValidA₁, ValidA₃ A₁) := Fintype.card_le_of_injective proj hproj_inj
    _ = ∑ A₁ : ValidA₁, Fintype.card (ValidA₃ A₁) := Fintype.card_sigma
    _ ≤ ∑ _ : ValidA₁, (2 ^ r - 1) ^ 2 * (2 ^ r - 3) * (2 ^ r - 4) :=
        Finset.sum_le_sum fun A₁ _ ↦ card_validA₃_le hr A₁.1 A₁.2.1
    _ = (2 ^ r * (2 ^ r - 1) * (2 ^ r - 2) ^ 2) *
          ((2 ^ r - 1) ^ 2 * (2 ^ r - 3) * (2 ^ r - 4)) := by
        rw [Finset.sum_const, Finset.card_univ, card_mds2_non_involutory hr hr1, smul_eq_mul]
    _ = 2 ^ r * (2 ^ r - 1) ^ 3 * (2 ^ r - 2) ^ 2 * (2 ^ r - 3) * (2 ^ r - 4) := by ring

end Theorem4

end Papers.arxiv_2310_00090
