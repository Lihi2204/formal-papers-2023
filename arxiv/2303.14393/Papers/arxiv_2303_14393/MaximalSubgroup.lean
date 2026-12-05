module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Lucas Callo, George Chen, Yasiru
   Jayasooriya, Leo Li, Jingni Liao, William Liu, Michael Sun, Haibing Wang, "Eigenvalue-less
   matrices from SL$_3(\mathbb{F}_7)$ to PSL$_3(\mathbb{F}_7)$", arXiv:2303.14393 (v1),
   https://arxiv.org/abs/2303.14393. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Atoms
public import Papers.arxiv_2303_14393.Defs
public import Papers.arxiv_2303_14393.GroupSizes

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Maximal Block Upper Triangular Subgroup of `SL(3, ZMod 7)`

This module formalizes the block upper triangular subgroup of `SL(3, ZMod 7)`, its cardinality
and eigenvector characterization, the double-coset maximality criterion, explicit generation of
`SL(3, ZMod 7)` by three matrices `X`, `Y`, `Z`, and the proof that the block upper triangular
subgroup is maximal (`IsCoatom`) in `SL(3, ZMod 7)`, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.14393».blockUpperTriangular`: the subgroup of matrices in `SL(3, ZMod 7)`
  with `(1, 0)` and `(2, 0)` entries equal to `0`.
- `Papers.«arxiv-2303.14393».natCard_blockUpperTriangular_formula` and
  `natCard_blockUpperTriangular`:
  `|blockUpperTriangular| = (7^2 - 1)(7^2 - 7)7^2 = 2^5 * 3^2 * 7^3`.
- `Papers.«arxiv-2303.14393».e1_eigenvector_of_mem_blockUpperTriangular` and
  `not_hasNoEigenvalue_iff_exists_conj_mem_blockUpperTriangular`: matrices with an eigenvalue in
  `ZMod 7` are precisely the conjugates of elements of `blockUpperTriangular`.
- `Papers.«arxiv-2303.14393».isCoatom_of_closure_eq_top_of_mul_mem`: double-coset criterion for a
  proper subgroup to be maximal.
- `Papers.«arxiv-2303.14393».genX`, `genY`, `genZ`, and `closure_genXYZ_eq_top`: three explicit
  generators of `SL(3, ZMod 7)`.
- `Papers.«arxiv-2303.14393».isCoatom_blockUpperTriangular`: `blockUpperTriangular` is a maximal
  subgroup of `SL(3, ZMod 7)`.

## Source correspondence

- `main.tex` (arXiv:2303.14393v1), Section 5 (lines 747–763) and
  Section 7.12 (lines 2052–2506).
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix
open scoped MatrixGroups

/-! ### The block upper triangular subgroup and its size -/

private lemma blockUpperTriangular_det_split (M : SL(3, ZMod 7))
    (h10 : M.1 1 0 = 0) (h20 : M.1 2 0 = 0) :
    M.1 0 0 * (M.1 1 1 * M.1 2 2 - M.1 1 2 * M.1 2 1) = 1 := by
  have h := M.2
  rw [Matrix.det_fin_three, h10, h20] at h
  linear_combination h

/-- The subgroup of block upper triangular matrices in `SL(3, ZMod 7)` stabilizing the line
spanned by `e₁ = ![1, 0, 0]`. -/
def blockUpperTriangular : Subgroup SL(3, ZMod 7) where
  carrier := { M | M.1 1 0 = 0 ∧ M.1 2 0 = 0 }
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    simp [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_three, hA.1, hA.2, hB.1, hB.2]
  inv_mem' {M} hM := by
    have h00 : M.1 0 0 ≠ 0 :=
      left_ne_zero_of_mul_eq_one (blockUpperTriangular_det_split M hM.1 hM.2)
    have h1 : (M⁻¹ * M).1 1 0 = 0 := by simp
    have h2 : (M⁻¹ * M).1 2 0 = 0 := by simp
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
      hM.1, hM.2, mul_zero, add_zero] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_right h00, (mul_eq_zero.mp h2).resolve_right h00⟩

lemma blockUpperTriangular_def :
    (blockUpperTriangular : Set SL(3, ZMod 7)) = { M | M.1 1 0 = 0 ∧ M.1 2 0 = 0 } := by rfl

@[simp]
lemma mem_blockUpperTriangular_iff {M : SL(3, ZMod 7)} :
    M ∈ blockUpperTriangular ↔ M.1 1 0 = 0 ∧ M.1 2 0 = 0 := by rfl

private def blockUpperTriangularEquiv :
    blockUpperTriangular ≃ (ZMod 7 × ZMod 7) × GL (Fin 2) (ZMod 7) where
  toFun M :=
    ((M.1.1 0 1, M.1.1 0 2),
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        !![M.1.1 1 1, M.1.1 1 2; M.1.1 2 1, M.1.1 2 2] (by
          have hM := mem_blockUpperTriangular_iff.mp M.2
          rw [Matrix.det_fin_two_of]
          exact right_ne_zero_of_mul_eq_one (blockUpperTriangular_det_split M.1 hM.1 hM.2)))
  invFun p :=
    let B : Matrix (Fin 2) (Fin 2) (ZMod 7) := p.2
    let d : ZMod 7 := B.det
    have hd1 : d *
        ((p.2⁻¹ : GL (Fin 2) (ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7)).det = 1 := by
      dsimp [d, B]
      rw [← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]
    have hd : d ≠ 0 := left_ne_zero_of_mul_eq_one hd1
    ⟨⟨mat3 d⁻¹ p.1.1 p.1.2 0 (B 0 0) (B 0 1) 0 (B 1 0) (B 1 1), by
      rw [det_mat3]
      have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = d := by
        dsimp [d]; rw [Matrix.det_fin_two B]
      calc d⁻¹ * B 0 0 * B 1 1 - d⁻¹ * B 0 1 * B 1 0 -
            p.1.1 * 0 * B 1 1 + p.1.1 * B 0 1 * 0 +
            p.1.2 * 0 * B 1 0 - p.1.2 * B 0 0 * 0
          = d⁻¹ * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by ring
        _ = d⁻¹ * d := by rw [hdet]
        _ = 1 := inv_mul_cancel₀ hd⟩,
      mem_blockUpperTriangular_iff.mpr ⟨mat3_10 _ _ _ _ _ _ _ _ _, mat3_20 _ _ _ _ _ _ _ _ _⟩⟩
  left_inv M := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    have hM := mem_blockUpperTriangular_iff.mp M.2
    have hsplit := blockUpperTriangular_det_split M.1 hM.1 hM.2
    have hdinv : (M.1.1 1 1 * M.1.1 2 2 - M.1.1 1 2 * M.1.1 2 1)⁻¹ = M.1.1 0 0 :=
      inv_eq_of_mul_eq_one_left hsplit
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.det_fin_two_of, hdinv, hM.1, hM.2]
  right_inv p := by
    refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> (dsimp only; simp)

/-- Formula for the order of `blockUpperTriangular`. -/
theorem natCard_blockUpperTriangular_formula :
    Nat.card blockUpperTriangular = (7 ^ 2 - 1) * (7 ^ 2 - 7) * 7 ^ 2 := by
  rw [Nat.card_congr blockUpperTriangularEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    natCard_GL2F7]
  ring

/-- Prime factorization of the order of `blockUpperTriangular`. -/
theorem natCard_blockUpperTriangular :
    Nat.card blockUpperTriangular = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  rw [natCard_blockUpperTriangular_formula]
  norm_num

/-! ### Eigenvector characterization -/

/-- For every matrix `M ∈ blockUpperTriangular`, `![1, 0, 0]` is an eigenvector with eigenvalue
`M.1 0 0`. -/
theorem e1_eigenvector_of_mem_blockUpperTriangular {M : SL(3, ZMod 7)}
    (hM : M ∈ blockUpperTriangular) :
    M.1 *ᵥ (![1, 0, 0] : Fin 3 → ZMod 7) = (M.1 0 0) • ![1, 0, 0] := by
  rw [mem_blockUpperTriangular_iff] at hM
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM.1, hM.2]

/-- Every matrix in `blockUpperTriangular` has an eigenvalue in `ZMod 7`. -/
theorem not_hasNoEigenvalue_of_mem_blockUpperTriangular {M : SL(3, ZMod 7)}
    (hM : M ∈ blockUpperTriangular) : ¬ HasNoEigenvalue M := by
  rw [hasNoEigenvalue_iff_no_eigenvector]
  push Not
  refine ⟨M.1 0 0, ![1, 0, 0], ?_, e1_eigenvector_of_mem_blockUpperTriangular hM⟩
  intro h
  exact (by decide : (1 : ZMod 7) ≠ 0) (congrFun h 0)

/-- A matrix `M ∈ SL(3, ZMod 7)` has an eigenvalue in `ZMod 7` iff some conjugate of `M` lies in
`blockUpperTriangular`. -/
theorem not_hasNoEigenvalue_iff_exists_conj_mem_blockUpperTriangular (M : SL(3, ZMod 7)) :
    ¬ HasNoEigenvalue M ↔ ∃ g : SL(3, ZMod 7), g * M * g⁻¹ ∈ blockUpperTriangular := by
  constructor
  · intro h
    rw [hasNoEigenvalue_iff_no_eigenvector] at h
    push Not at h
    obtain ⟨μ, v, hv0, hveq⟩ := h
    obtain ⟨hcol, hhcol⟩ := exists_SL_first_col (n := 3) (by omega) v hv0
    refine ⟨hcol⁻¹, ?_⟩
    have hmulv : hcol.1 *ᵥ (![1, 0, 0] : Fin 3 → ZMod 7) = v := by
      funext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← congrFun hhcol i]
    have hconj : (hcol⁻¹ * M * hcol).1 *ᵥ (![1, 0, 0] : Fin 3 → ZMod 7) = μ • ![1, 0, 0] := by
      calc (hcol⁻¹ * M * hcol).1 *ᵥ ![1, 0, 0]
          = (hcol⁻¹ * M).1 *ᵥ (hcol.1 *ᵥ ![1, 0, 0]) := by
              rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
        _ = hcol⁻¹.1 *ᵥ (M.1 *ᵥ v) := by
              rw [hmulv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
        _ = μ • (hcol⁻¹.1 *ᵥ (hcol.1 *ᵥ ![1, 0, 0])) := by
              rw [hveq, Matrix.mulVec_smul, hmulv]
        _ = μ • ((hcol⁻¹ * hcol).1 *ᵥ ![1, 0, 0]) := by
              congr 1; symm; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
        _ = μ • ![1, 0, 0] := by simp
    rw [mem_blockUpperTriangular_iff, inv_inv]
    constructor
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hconj 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hconj 2
  · rintro ⟨g, hg⟩
    rw [hasNoEigenvalue_iff_no_eigenvector]
    push Not
    refine ⟨(g * M * g⁻¹).1 0 0, g⁻¹.1 *ᵥ ![1, 0, 0], ?_, ?_⟩
    · intro hv0
      have he1 : (![1, 0, 0] : Fin 3 → ZMod 7) = 0 := by
        calc (![1, 0, 0] : Fin 3 → ZMod 7)
            = (g * g⁻¹).1 *ᵥ ![1, 0, 0] := by simp
          _ = g.1 *ᵥ (g⁻¹.1 *ᵥ ![1, 0, 0]) := by
              rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      exact (by decide : (1 : ZMod 7) ≠ 0) (congrFun he1 0)
    · have heig := e1_eigenvector_of_mem_blockUpperTriangular hg
      calc M.1 *ᵥ (g⁻¹.1 *ᵥ ![1, 0, 0])
          = (M * g⁻¹).1 *ᵥ ![1, 0, 0] := by
              symm; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
        _ = (g⁻¹ * (g * M * g⁻¹)).1 *ᵥ ![1, 0, 0] := by group
        _ = g⁻¹.1 *ᵥ ((g * M * g⁻¹).1 *ᵥ ![1, 0, 0]) := by
              rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
        _ = g⁻¹.1 *ᵥ ((g * M * g⁻¹).1 0 0 • ![1, 0, 0]) := by rw [heig]
        _ = (g * M * g⁻¹).1 0 0 • (g⁻¹.1 *ᵥ ![1, 0, 0]) := by rw [Matrix.mulVec_smul]

/-! ### Double-coset criterion for maximal subgroups -/

/-- A proper subgroup `H` of `G` is maximal (`IsCoatom`) if every double coset `H * M * H` for
`M ∉ H` meets a generating set `A` of `G`. -/
theorem isCoatom_of_closure_eq_top_of_mul_mem {G : Type*} [Group G] (H : Subgroup G)
    (hH : H ≠ ⊤) (A : Set G) (hA : Subgroup.closure A = ⊤)
    (hcos : ∀ M ∉ H, ∀ a ∈ A, ∃ b ∈ H, ∃ c ∈ H, b * M * c = a) : IsCoatom H := by
  rw [SetLike.isCoatom_iff]
  refine ⟨hH, fun K M hHK hMH hMK ↦ ?_⟩
  rw [eq_top_iff, ← hA, Subgroup.closure_le]
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := hcos M hMH a ha
  exact K.mul_mem (K.mul_mem (hHK hb) hMK) (hHK hc)

/-! ### Explicit generators of `SL(3, ZMod 7)` -/

/-- Explicit generator `X` of `SL(3, ZMod 7)` lying in `blockUpperTriangular`. -/
def genX : SL(3, ZMod 7) :=
  ⟨mat3 1 0 1 0 (-1) (-1) 0 1 0, by rw [det_mat3]; decide⟩

/-- Explicit permutation generator `Y` of `SL(3, ZMod 7)`. -/
def genY : SL(3, ZMod 7) :=
  ⟨mat3 0 1 0 0 0 1 1 0 0, by rw [det_mat3]; decide⟩

/-- Explicit generator `Z` of `SL(3, ZMod 7)`. -/
def genZ : SL(3, ZMod 7) :=
  ⟨mat3 0 1 0 1 0 0 (-1) (-1) (-1), by rw [det_mat3]; decide⟩

@[simp]
lemma coe_genX :
    (genX : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 1 0 1 0 (-1) (-1) 0 1 0 := by rfl

@[simp]
lemma coe_genY :
    (genY : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 1 0 0 0 1 1 0 0 := by rfl

@[simp]
lemma coe_genZ :
    (genZ : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 1 0 1 0 0 (-1) (-1) (-1) := by rfl

/-- The generator `genX` lies in `blockUpperTriangular`. -/
theorem genX_mem_blockUpperTriangular : genX ∈ blockUpperTriangular := by
  rw [mem_blockUpperTriangular_iff, coe_genX]
  simp

/-- The generator `genY` does not lie in `blockUpperTriangular`. -/
theorem genY_notMem_blockUpperTriangular : genY ∉ blockUpperTriangular := by
  rw [mem_blockUpperTriangular_iff, coe_genY]
  simp only [mat3_10, mat3_20]
  decide

/-- `blockUpperTriangular` is a proper subgroup of `SL(3, ZMod 7)`. -/
theorem blockUpperTriangular_ne_top : blockUpperTriangular ≠ ⊤ := by
  intro h
  exact genY_notMem_blockUpperTriangular (h ▸ Subgroup.mem_top genY)

private lemma mat3_mul (a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ i₁ a₂ b₂ c₂ d₂ e₂ f₂ g₂ h₂ i₂ : ZMod 7) :
    mat3 a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ i₁ * mat3 a₂ b₂ c₂ d₂ e₂ f₂ g₂ h₂ i₂ =
      mat3
        (a₁ * a₂ + b₁ * d₂ + c₁ * g₂) (a₁ * b₂ + b₁ * e₂ + c₁ * h₂) (a₁ * c₂ + b₁ * f₂ + c₁ * i₂)
        (d₁ * a₂ + e₁ * d₂ + f₁ * g₂) (d₁ * b₂ + e₁ * e₂ + f₁ * h₂) (d₁ * c₂ + e₁ * f₂ + f₁ * i₂)
        (g₁ * a₂ + h₁ * d₂ + i₁ * g₂) (g₁ * b₂ + h₁ * e₂ + i₁ * h₂)
        (g₁ * c₂ + h₁ * f₂ + i₁ * i₂) := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl_val_mul (A B : SL(3, ZMod 7)) : (A * B).1 = A.1 * B.1 := rfl

private lemma genX_val : genX.1 = mat3 1 0 1 0 (-1) (-1) 0 1 0 := by rfl

private lemma genY_val : genY.1 = mat3 0 1 0 0 0 1 1 0 0 := by rfl

private lemma genZ_val : genZ.1 = mat3 0 1 0 1 0 0 (-1) (-1) (-1) := by rfl

private def genXInv : SL(3, ZMod 7) :=
  ⟨mat3 1 1 1 0 0 1 0 (-1) (-1), by rw [det_mat3]; decide⟩

private def genYInv : SL(3, ZMod 7) :=
  ⟨mat3 0 0 1 1 0 0 0 1 0, by rw [det_mat3]; decide⟩

private lemma genXInv_val : genXInv.1 = mat3 1 1 1 0 0 1 0 (-1) (-1) := by rfl

private lemma genYInv_val : genYInv.1 = mat3 0 0 1 1 0 0 0 1 0 := by rfl

private lemma genX_inv_eq : genX⁻¹ = genXInv := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change (genXInv * genX).1 = (1 : Matrix (Fin 3) (Fin 3) (ZMod 7))
  simp only [sl_val_mul, genXInv_val, genX_val, mat3_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma genY_inv_eq : genY⁻¹ = genYInv := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change (genYInv * genY).1 = (1 : Matrix (Fin 3) (Fin 3) (ZMod 7))
  simp only [sl_val_mul, genYInv_val, genY_val, mat3_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private abbrev slT (i j : Fin 3) (hij : i ≠ j) (c : ZMod 7) : SL(3, ZMod 7) :=
  Matrix.SpecialLinearGroup.transvection (i := i) (j := j) hij c

private lemma slT_val {i j : Fin 3} (hij : i ≠ j) (c : ZMod 7) :
    (slT i j hij c).1 = Matrix.transvection i j c := rfl

private lemma slT_one_eq_of_mat3 {i j : Fin 3} (hij : i ≠ j) {M : SL(3, ZMod 7)}
    (hM : M.1 = mat3 1 (if i = 0 ∧ j = 1 then 1 else 0) (if i = 0 ∧ j = 2 then 1 else 0)
      (if i = 1 ∧ j = 0 then 1 else 0) 1 (if i = 1 ∧ j = 2 then 1 else 0)
      (if i = 2 ∧ j = 0 then 1 else 0) (if i = 2 ∧ j = 1 then 1 else 0) 1) :
    slT i j hij 1 = M := by
  apply Subtype.ext
  rw [slT_val, hM]
  fin_cases i <;> fin_cases j
  any_goals exact absurd rfl hij
  all_goals (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.transvection])

private lemma transvection_02_eq :
    slT 0 2 (by decide) 1 = genY * genZ * genX⁻¹ * genY⁻¹ * genX⁻¹ :=
  slT_one_eq_of_mat3 (by decide) <| by
    simp only [genX_inv_eq, genY_inv_eq, sl_val_mul, genY_val, genZ_val, genXInv_val,
      genYInv_val, mat3_mul]
    congr 1

private lemma transvection_10_eq :
    slT 1 0 (by decide) 1 = genZ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY :=
  slT_one_eq_of_mat3 (by decide) <| by
    simp only [genX_inv_eq, genY_inv_eq, sl_val_mul, genY_val, genZ_val, genXInv_val,
      genYInv_val, mat3_mul]
    congr 1

private lemma transvection_01_eq :
    slT 0 1 (by decide) 1 = genX⁻¹ * genY * genZ * genX⁻¹ * genY⁻¹ :=
  slT_one_eq_of_mat3 (by decide) <| by
    simp only [genX_inv_eq, genY_inv_eq, sl_val_mul, genY_val, genZ_val, genXInv_val,
      genYInv_val, mat3_mul]
    congr 1

private lemma transvection_12_eq :
    slT 1 2 (by decide) 1 = genY⁻¹ * genX⁻¹ * genY * genZ * genX⁻¹ :=
  slT_one_eq_of_mat3 (by decide) <| by
    simp only [genX_inv_eq, genY_inv_eq, sl_val_mul, genY_val, genZ_val, genXInv_val,
      genYInv_val, mat3_mul]
    congr 1

private lemma transvection_20_eq :
    slT 2 0 (by decide) 1 = genY * genX⁻¹ * genY * genZ * genX⁻¹ * genY :=
  slT_one_eq_of_mat3 (by decide) <| by
    simp only [genX_inv_eq, sl_val_mul, genY_val, genZ_val, genXInv_val, mat3_mul]
    congr 1

private lemma transvection_21_eq :
    slT 2 1 (by decide) 1 = genY⁻¹ * genZ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹ :=
  slT_one_eq_of_mat3 (by decide) <| by
    simp only [genX_inv_eq, genY_inv_eq, sl_val_mul, genZ_val, genXInv_val,
      genYInv_val, mat3_mul]
    congr 1

/-- The matrices `genX`, `genY`, `genZ` generate `SL(3, ZMod 7)`. -/
theorem closure_genXYZ_eq_top :
    Subgroup.closure ({genX, genY, genZ} : Set SL(3, ZMod 7)) = ⊤ := by
  set S := Subgroup.closure ({genX, genY, genZ} : Set SL(3, ZMod 7))
  have hx : genX ∈ S := Subgroup.subset_closure (by simp)
  have hy : genY ∈ S := Subgroup.subset_closure (by simp)
  have hz : genZ ∈ S := Subgroup.subset_closure (by simp)
  have h1 : ∀ {i j : Fin 3} (hij : i ≠ j),
      Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 7) ∈ S := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [show Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 7) =
          slT 0 1 (by decide) 1 from rfl, transvection_01_eq]
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hx) hy) hz) (S.inv_mem hx))
        (S.inv_mem hy)
    · rw [show Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 7) =
          slT 0 2 (by decide) 1 from rfl, transvection_02_eq]
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem hy hz) (S.inv_mem hx)) (S.inv_mem hy))
        (S.inv_mem hx)
    · rw [show Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 7) =
          slT 1 0 (by decide) 1 from rfl, transvection_10_eq]
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem hz (S.inv_mem hx)) (S.inv_mem hy))
        (S.inv_mem hx)) hy
    · exact absurd rfl hij
    · rw [show Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 7) =
          slT 1 2 (by decide) 1 from rfl, transvection_12_eq]
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hy) (S.inv_mem hx)) hy) hz)
        (S.inv_mem hx)
    · rw [show Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 7) =
          slT 2 0 (by decide) 1 from rfl, transvection_20_eq]
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem hy (S.inv_mem hx)) hy) hz)
        (S.inv_mem hx)) hy
    · rw [show Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 7) =
          slT 2 1 (by decide) 1 from rfl, transvection_21_eq]
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hy) hz)
        (S.inv_mem hx)) (S.inv_mem hy)) (S.inv_mem hx)) (S.inv_mem hy)
    · exact absurd rfl hij
  rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field
    (ι := Fin 3) (K := ZMod 7), Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  have hpow : t.toSpecialLinearGroup =
      Matrix.SpecialLinearGroup.transvection t.hij (1 : ZMod 7) ^ t.c.val := by
    rw [Matrix.SpecialLinearGroup.transvection_pow, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val, Matrix.TransvectionStruct.toSpecialLinearGroup_def]
  rw [hpow]
  exact S.pow_mem (h1 t.hij) t.c.val

/-! ### Maximality of `blockUpperTriangular` -/

private def HReach (A B : SL(3, ZMod 7)) : Prop :=
  ∃ L ∈ blockUpperTriangular, ∃ R ∈ blockUpperTriangular, L * A * R = B

private lemma HReach.refl (A : SL(3, ZMod 7)) : HReach A A :=
  ⟨1, blockUpperTriangular.one_mem, 1, blockUpperTriangular.one_mem, by simp⟩

private lemma HReach.trans {A B C : SL(3, ZMod 7)} (h1 : HReach A B) (h2 : HReach B C) :
    HReach A C := by
  obtain ⟨L₁, hL₁, R₁, hR₁, rfl⟩ := h1
  obtain ⟨L₂, hL₂, R₂, hR₂, rfl⟩ := h2
  exact ⟨L₂ * L₁, blockUpperTriangular.mul_mem hL₂ hL₁,
    R₁ * R₂, blockUpperTriangular.mul_mem hR₁ hR₂, by group⟩

private lemma HReach.left {L A : SL(3, ZMod 7)} (hL : L ∈ blockUpperTriangular) :
    HReach A (L * A) :=
  ⟨L, hL, 1, blockUpperTriangular.one_mem, by simp⟩

private lemma HReach.right {A R : SL(3, ZMod 7)} (hR : R ∈ blockUpperTriangular) :
    HReach A (A * R) :=
  ⟨1, blockUpperTriangular.one_mem, R, hR, by simp⟩

private lemma slT_mem_H {i j : Fin 3} (hij : i ≠ j) (hj : j ≠ 0 ∨ i = 0) (c : ZMod 7) :
    slT i j hij c ∈ blockUpperTriangular := by
  rw [mem_blockUpperTriangular_iff, slT, Matrix.SpecialLinearGroup.transvection_coe]
  rcases hj with hj0 | rfl
  · simp [hj0]
  · simp

private lemma slT_mul_apply {i j : Fin 3} (hij : i ≠ j) (c : ZMod 7)
    (M : SL(3, ZMod 7)) (r s : Fin 3) :
    (slT i j hij c * M).1 r s = if r = i then M.1 i s + c * M.1 j s else M.1 r s := by
  change (Matrix.transvection i j c * M.1) r s = _
  split_ifs with hri
  · subst hri; exact Matrix.transvection_mul_apply_same _ _ s c M.1
  · exact Matrix.transvection_mul_apply_of_ne _ _ r s hri c M.1

private lemma mul_slT_apply {i j : Fin 3} (hij : i ≠ j) (c : ZMod 7)
    (M : SL(3, ZMod 7)) (r s : Fin 3) :
    (M * slT i j hij c).1 r s = if s = j then M.1 r j + c * M.1 r i else M.1 r s := by
  change (M.1 * Matrix.transvection i j c) r s = _
  split_ifs with hsj
  · subst hsj; exact Matrix.mul_transvection_apply_same _ _ r c M.1
  · exact Matrix.mul_transvection_apply_of_ne _ _ r s hsj c M.1

private def hDiag (a e i : ZMod 7) (hd : a * e * i = 1) : SL(3, ZMod 7) :=
  ⟨mat3 a 0 0 0 e 0 0 0 i, by rw [det_mat3]; simpa using hd⟩

private lemma hDiag_mem {a e i : ZMod 7} (hd : a * e * i = 1) :
    hDiag a e i hd ∈ blockUpperTriangular := by
  rw [mem_blockUpperTriangular_iff]
  simp [hDiag]

private lemma hDiag_mul_apply {a e i : ZMod 7} (hd : a * e * i = 1)
    (M : SL(3, ZMod 7)) (r s : Fin 3) :
    (hDiag a e i hd * M).1 r s = ![a, e, i] r * M.1 r s := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> simp [hDiag]

private lemma mul_hDiag_apply {a e i : ZMod 7} (hd : a * e * i = 1)
    (M : SL(3, ZMod 7)) (r s : Fin 3) :
    (M * hDiag a e i hd).1 r s = M.1 r s * ![a, e, i] s := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases s <;> simp [hDiag]

private lemma exists_H_mul_H_eq_genY (A : SL(3, ZMod 7)) (hA : A ∉ blockUpperTriangular) :
    HReach A genY := by
  rw [mem_blockUpperTriangular_iff, not_and_or] at hA
  -- Step 1: ensure (2, 0) entry is nonzero
  have hB : ∃ B : SL(3, ZMod 7), HReach A B ∧ B.1 2 0 ≠ 0 := by
    by_cases hg : A.1 2 0 = 0
    · have hd : A.1 1 0 ≠ 0 := hA.resolve_right (not_not.mpr hg)
      refine ⟨slT 2 1 (by decide) 1 * A,
        HReach.left (slT_mem_H _ (Or.inl (by decide)) 1), ?_⟩
      simpa [slT_mul_apply, hg] using hd
    · exact ⟨A, HReach.refl A, hg⟩
  obtain ⟨B, hAB, hB20⟩ := hB
  -- Step 2: clear (0, 0), (1, 0) and normalize (2, 0) to 1
  set C₁ := slT 0 2 (by decide) (-(B.1 0 0) / B.1 2 0) * B
  set C₂ := slT 1 2 (by decide) (-(B.1 1 0) / B.1 2 0) * C₁
  set C := hDiag 1 (B.1 2 0) (B.1 2 0)⁻¹ (by field_simp [hB20]) * C₂
  have hBC : HReach B C :=
    (HReach.left (slT_mem_H _ (Or.inl (by decide)) _)).trans
      ((HReach.left (slT_mem_H _ (Or.inl (by decide)) _)).trans
        (HReach.left (hDiag_mem _)))
  have hC00 : C.1 0 0 = 0 := by
    simp [C, C₂, C₁, hDiag_mul_apply, slT_mul_apply, -mul_eq_zero]; field_simp [hB20]; ring
  have hC10 : C.1 1 0 = 0 := by
    simp [C, C₂, C₁, hDiag_mul_apply, slT_mul_apply, -mul_eq_zero]; field_simp [hB20]; ring
  have hC20 : C.1 2 0 = 1 := by
    simp [C, C₂, C₁, hDiag_mul_apply, slT_mul_apply, inv_mul_cancel₀ hB20]
  -- Step 3: clear (2, 1) and (2, 2) by right multiplication
  set D₁ := C * slT 0 1 (by decide) (-(C.1 2 1))
  set D := D₁ * slT 0 2 (by decide) (-(C.1 2 2))
  have hCD : HReach C D :=
    (HReach.right (slT_mem_H _ (Or.inl (by decide)) _)).trans
      (HReach.right (slT_mem_H _ (Or.inl (by decide)) _))
  have hD00 : D.1 0 0 = 0 := by simp [D, D₁, mul_slT_apply, hC00]
  have hD10 : D.1 1 0 = 0 := by simp [D, D₁, mul_slT_apply, hC10]
  have hD20 : D.1 2 0 = 1 := by simp [D, D₁, mul_slT_apply, hC20]
  have hD21 : D.1 2 1 = 0 := by simp [D, D₁, mul_slT_apply, hC20]
  have hD22 : D.1 2 2 = 0 := by simp [D, D₁, mul_slT_apply, hC20]
  have hDdet : D.1 0 1 * D.1 1 2 - D.1 0 2 * D.1 1 1 = 1 := by
    have hd := D.2
    rw [Matrix.det_fin_three, hD00, hD10, hD20, hD21, hD22] at hd
    linear_combination hd
  -- Step 4: ensure (0, 1) entry is nonzero (either directly or by adding row 1 to row 0)
  have hF : ∃ F : SL(3, ZMod 7), HReach D F ∧
      F.1 0 0 = 0 ∧ F.1 1 0 = 0 ∧ F.1 2 0 = 1 ∧ F.1 2 1 = 0 ∧ F.1 2 2 = 0 ∧ F.1 0 1 ≠ 0 := by
    by_cases hb : D.1 0 1 = 0
    · have he : D.1 1 1 ≠ 0 := by
        intro he0
        rw [hb, he0, zero_mul, mul_zero, sub_self] at hDdet
        exact zero_ne_one hDdet
      refine ⟨slT 0 1 (by decide) 1 * D,
        HReach.left (slT_mem_H _ (Or.inl (by decide)) 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [slT_mul_apply, hD00, hD10, hD20, hD21, hD22, hb, he]
    · exact ⟨D, HReach.refl D, hD00, hD10, hD20, hD21, hD22, hb⟩
  obtain ⟨F, hDF, hF00, hF10, hF20, hF21, hF22, hF01⟩ := hF
  have hFdet : F.1 0 1 * F.1 1 2 - F.1 0 2 * F.1 1 1 = 1 := by
    have hd := F.2
    rw [Matrix.det_fin_three, hF00, hF10, hF20, hF21, hF22] at hd
    linear_combination hd
  -- Step 5: sequential column operations in H (splitting main.tex:2258 into two det-1 steps)
  set G₁ := F * slT 1 2 (by decide) (-(F.1 0 2) / F.1 0 1)
  set G := G₁ * slT 2 1 (by decide) (-(F.1 0 1 * F.1 1 1))
  have hFG : HReach F G :=
    (HReach.right (slT_mem_H _ (Or.inl (by decide)) _)).trans
      (HReach.right (slT_mem_H _ (Or.inl (by decide)) _))
  have hG₁02 : G₁.1 0 2 = 0 := by
    simp only [G₁, mul_slT_apply, ↓reduceIte]; field_simp [hF01]; ring
  have hG₁12 : G₁.1 1 2 = (F.1 0 1)⁻¹ := by
    simp only [G₁, mul_slT_apply, ↓reduceIte]
    field_simp [hF01]; linear_combination hFdet
  have hG₁21 : G₁.1 2 1 = 0 := by simp [G₁, mul_slT_apply, hF21]
  have hG₁22 : G₁.1 2 2 = 0 := by simp [G₁, mul_slT_apply, hF21, hF22]
  have hG01 : G.1 0 1 = F.1 0 1 := by
    simp [G, mul_slT_apply, hG₁02, show G₁.1 0 1 = F.1 0 1 by simp [G₁, mul_slT_apply]]
  have hG02 : G.1 0 2 = 0 := by simp [G, mul_slT_apply, hG₁02]
  have hG11 : G.1 1 1 = 0 := by
    simp only [G, mul_slT_apply, ↓reduceIte, hG₁12,
      show G₁.1 1 1 = F.1 1 1 by simp [G₁, mul_slT_apply]]
    field_simp [hF01]; ring
  have hG12 : G.1 1 2 = (F.1 0 1)⁻¹ := by simp [G, mul_slT_apply, hG₁12]
  -- Step 6: scale columns 1 and 2 to reach genY
  set Y' := G * hDiag 1 (F.1 0 1)⁻¹ (F.1 0 1) (by field_simp [hF01])
  have hGY : HReach G Y' := HReach.right (hDiag_mem _)
  have hY'eq : Y' = genY := by
    apply Subtype.ext
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Y', mul_hDiag_apply, hG01, hG02, hG11, hG12,
        show G.1 0 0 = 0 by simp [G, G₁, mul_slT_apply, hF00],
        show G.1 1 0 = 0 by simp [G, G₁, mul_slT_apply, hF10],
        show G.1 2 0 = 1 by simp [G, G₁, mul_slT_apply, hF20],
        show G.1 2 1 = 0 by simp [G, mul_slT_apply, hG₁21, hG₁22],
        show G.1 2 2 = 0 by simp [G, mul_slT_apply, hG₁22],
        mul_inv_cancel₀ hF01, inv_mul_cancel₀ hF01]
  exact hY'eq ▸ hAB.trans (hBC.trans (hCD.trans (hDF.trans (hFG.trans hGY))))

private lemma exists_H_mul_H_eq_genZ (A : SL(3, ZMod 7)) (hA : A ∉ blockUpperTriangular) :
    HReach A genZ := by
  rw [mem_blockUpperTriangular_iff, not_and_or] at hA
  -- Step 1: clear (0, 0) entry while keeping (1, 0) ≠ 0 or (2, 0) ≠ 0
  have hB : ∃ B : SL(3, ZMod 7), HReach A B ∧ B.1 0 0 = 0 ∧ (B.1 1 0 ≠ 0 ∨ B.1 2 0 ≠ 0) := by
    by_cases hd : A.1 1 0 = 0
    · have hg : A.1 2 0 ≠ 0 := hA.resolve_left (not_not.mpr hd)
      refine ⟨slT 0 2 (by decide) (-(A.1 0 0) / A.1 2 0) * A,
        HReach.left (slT_mem_H _ (Or.inl (by decide)) _), ?_, Or.inr ?_⟩
      · simp [slT_mul_apply]; field_simp [hg]; ring
      · simpa [slT_mul_apply] using hg
    · refine ⟨slT 0 1 (by decide) (-(A.1 0 0) / A.1 1 0) * A,
        HReach.left (slT_mem_H _ (Or.inl (by decide)) _), ?_, Or.inl ?_⟩
      · simp [slT_mul_apply]; field_simp [hd]; ring
      · simpa [slT_mul_apply] using hd
  obtain ⟨B, hAB, hB00, hBnz⟩ := hB
  -- Step 2: ensure (1, 0) entry is nonzero
  have hC : ∃ C : SL(3, ZMod 7), HReach B C ∧ C.1 0 0 = 0 ∧ C.1 1 0 ≠ 0 := by
    by_cases hd : B.1 1 0 = 0
    · have hg : B.1 2 0 ≠ 0 := hBnz.resolve_left (not_not.mpr hd)
      refine ⟨slT 1 2 (by decide) 1 * B,
        HReach.left (slT_mem_H _ (Or.inl (by decide)) _), ?_, ?_⟩
      · simp [slT_mul_apply, hB00]
      · simpa [slT_mul_apply, hd] using hg
    · exact ⟨B, HReach.refl B, hB00, hd⟩
  obtain ⟨C, hBC, hC00, hC10⟩ := hC
  -- Step 3: clear (1, 1) and (1, 2) using (1, 0)
  set D₁ := C * slT 0 1 (by decide) (-(C.1 1 1) / C.1 1 0)
  set D := D₁ * slT 0 2 (by decide) (-(C.1 1 2) / C.1 1 0)
  have hCD : HReach C D :=
    (HReach.right (slT_mem_H _ (Or.inl (by decide)) _)).trans
      (HReach.right (slT_mem_H _ (Or.inl (by decide)) _))
  have hD00 : D.1 0 0 = 0 := by simp [D, D₁, mul_slT_apply, hC00]
  have hD10 : D.1 1 0 = C.1 1 0 := by simp [D, D₁, mul_slT_apply]
  have hD11 : D.1 1 1 = 0 := by
    simp [D, D₁, mul_slT_apply]; field_simp [hC10]; ring
  have hD12 : D.1 1 2 = 0 := by
    simp [D, D₁, mul_slT_apply]; field_simp [hC10]; ring
  have hDtop : D.1 0 1 ≠ 0 ∨ D.1 0 2 ≠ 0 := by
    by_contra h
    push Not at h
    have hd := D.2
    rw [Matrix.det_fin_three, hD00, h.1, h.2] at hd
    exact one_ne_zero (by linear_combination hd.symm)
  -- Step 4: ensure (0, 1) entry is nonzero
  have hE : ∃ E : SL(3, ZMod 7), HReach D E ∧
      E.1 0 0 = 0 ∧ E.1 1 0 = C.1 1 0 ∧ E.1 1 1 = 0 ∧ E.1 1 2 = 0 ∧ E.1 0 1 ≠ 0 := by
    by_cases hb : D.1 0 1 = 0
    · have hc : D.1 0 2 ≠ 0 := hDtop.resolve_left (not_not.mpr hb)
      refine ⟨D * slT 2 1 (by decide) 1,
        HReach.right (slT_mem_H _ (Or.inl (by decide)) _), ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [mul_slT_apply, hD00, hD10, hD11, hD12, hb, hc]
    · exact ⟨D, HReach.refl D, hD00, hD10, hD11, hD12, hb⟩
  obtain ⟨E, hDE, hE00, hE10, hE11, hE12, hE01⟩ := hE
  -- Step 5: clear (0, 2) using (0, 1)
  set F := E * slT 1 2 (by decide) (-(E.1 0 2) / E.1 0 1)
  have hEF : HReach E F := HReach.right (slT_mem_H _ (Or.inl (by decide)) _)
  have hF00 : F.1 0 0 = 0 := by simp [F, mul_slT_apply, hE00]
  have hF01 : F.1 0 1 = E.1 0 1 := by simp [F, mul_slT_apply]
  have hF02 : F.1 0 2 = 0 := by
    simp [F, mul_slT_apply]; field_simp [hE01]; ring
  have hF10 : F.1 1 0 = C.1 1 0 := by simp [F, mul_slT_apply, hE10]
  have hF11 : F.1 1 1 = 0 := by simp [F, mul_slT_apply, hE11]
  have hF12 : F.1 1 2 = 0 := by simp [F, mul_slT_apply, hE11, hE12]
  have hFdet : -(F.1 0 1 * C.1 1 0 * F.1 2 2) = 1 := by
    have hd := F.2
    rw [Matrix.det_fin_three, hF00, hF02, hF10, hF11, hF12] at hd
    linear_combination hd
  have hF22 : F.1 2 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at hFdet
    exact zero_ne_one hFdet
  -- Step 6: equalize the bottom row to F.1 2 2
  set G₁ := slT 2 1 (by decide) ((F.1 2 2 - F.1 2 0) / C.1 1 0) * F
  set G := G₁ * slT 2 1 (by decide) ((F.1 2 2 - F.1 2 1) / F.1 2 2)
  have hFG : HReach F G :=
    (HReach.left (slT_mem_H _ (Or.inl (by decide)) _)).trans
      (HReach.right (slT_mem_H _ (Or.inl (by decide)) _))
  have hG20 : G.1 2 0 = F.1 2 2 := by
    simp [G, G₁, mul_slT_apply, slT_mul_apply, hF10]
    field_simp [hC10]; ring
  have hG21 : G.1 2 1 = F.1 2 2 := by
    have hG₁21 : G₁.1 2 1 = F.1 2 1 := by simp [G₁, slT_mul_apply, hF11]
    have hG₁22 : G₁.1 2 2 = F.1 2 2 := by simp [G₁, slT_mul_apply, hF12]
    simp only [G, mul_slT_apply, ↓reduceIte, hG₁21, hG₁22]
    field_simp [hF22]; ring
  -- Step 7: diagonal scaling to genZ
  set Z' := hDiag (-(F.1 2 2 * C.1 1 0)) (C.1 1 0)⁻¹ (-(F.1 2 2)⁻¹)
    (by field_simp [hC10, hF22]) * G
  have hGZ : HReach G Z' := HReach.left (hDiag_mem _)
  have hZ'eq : Z' = genZ := by
    apply Subtype.ext
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Z', hDiag_mul_apply, hG20, hG21,
        show G.1 0 0 = 0 by simp [G, G₁, mul_slT_apply, slT_mul_apply, hF00],
        show G.1 0 1 = F.1 0 1 by simp [G, G₁, mul_slT_apply, slT_mul_apply, hF02],
        show G.1 0 2 = 0 by simp [G, G₁, mul_slT_apply, slT_mul_apply, hF02],
        show G.1 1 0 = C.1 1 0 by simp [G, G₁, mul_slT_apply, slT_mul_apply, hF10],
        show G.1 1 1 = 0 by simp [G, G₁, mul_slT_apply, slT_mul_apply, hF11, hF12],
        show G.1 1 2 = 0 by simp [G, G₁, mul_slT_apply, slT_mul_apply, hF12],
        show G.1 2 2 = F.1 2 2 by simp [G, G₁, mul_slT_apply, slT_mul_apply, hF12],
        inv_mul_cancel₀ hC10, inv_mul_cancel₀ hF22,
        show -(F.1 2 2 * C.1 1 0 * F.1 0 1) = 1 by linear_combination hFdet]
  exact hZ'eq ▸ hAB.trans (hBC.trans (hCD.trans (hDE.trans (hEF.trans (hFG.trans hGZ)))))

/-- The block upper triangular subgroup `blockUpperTriangular` is a maximal subgroup (`IsCoatom`)
of `SL(3, ZMod 7)`. -/
theorem isCoatom_blockUpperTriangular : IsCoatom blockUpperTriangular := by
  have hgen : Subgroup.closure ({genY, genZ, genX * genY} : Set SL(3, ZMod 7)) = ⊤ := by
    rw [eq_top_iff, ← closure_genXYZ_eq_top, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · have hxy : genX * genY ∈ Subgroup.closure ({genY, genZ, genX * genY} : Set SL(3, ZMod 7)) :=
        Subgroup.subset_closure (by simp)
      have hy : genY ∈ Subgroup.closure ({genY, genZ, genX * genY} : Set SL(3, ZMod 7)) :=
        Subgroup.subset_closure (by simp)
      simpa [mul_assoc] using Subgroup.mul_mem _ hxy (Subgroup.inv_mem _ hy)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  refine isCoatom_of_closure_eq_top_of_mul_mem blockUpperTriangular
    blockUpperTriangular_ne_top {genY, genZ, genX * genY} hgen ?_
  intro A hA a ha
  rcases ha with rfl | rfl | rfl
  · exact exists_H_mul_H_eq_genY A hA
  · exact exists_H_mul_H_eq_genZ A hA
  · obtain ⟨B, hB, C, hC, hBC⟩ := exists_H_mul_H_eq_genY A hA
    exact ⟨genX * B, blockUpperTriangular.mul_mem genX_mem_blockUpperTriangular hB,
      C, hC, by rw [mul_assoc, mul_assoc, ← hBC]; group⟩

end Papers.arxiv_2303_14393
