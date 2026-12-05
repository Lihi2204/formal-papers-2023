module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v1), https://arxiv.org/abs/2310.08271v1, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08271.Defs
public import Papers.arxiv_2310_08271.GeneralizedRDP
public import Papers.arxiv_2310_08271.SquareBlockRank

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# MDS Conditions for V-ETBR, V-ESIP, and Generalized RDP Binary Array Codes

This module formalizes Section IV.B and the generalized RDP corollary
(`\label{theorem:01}`, Remark 4) of Yu, Han, Yuan, and Zhang (`arXiv:2310.08271v1`,
lines 329–343 and 742–833), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Theorem 2**: MDS conditions for V-ETBR$(n, r, m = p\tau, H)$ from
  ETBR$(n, r, m, H)$ MDS over $\mathbb{R}_{p,\tau}$ together with either single-entry $\gcd$
  conditions (`2)`) or all-one first row and pairwise/single $\gcd$ conditions (`2')`).
* **Theorem 3**: MDS conditions for V-ESIP$(n, r, m = p\tau, H')$ when row
  `0` of $H$ is all ones, via block elimination of the $\widehat{I}_r$ identity columns and
  reduction to $2 \times 2$ minors over $\mathbb{R}_{p,\tau}$.
* **Remark 4 & Theorem 1**: Generalized RDP MDS implication from shortened
  IP MDS codes via Theorem 3 at $\tau = 1$ and Lemma 1 (`vesipCode_grdp_eq_genRDPCode`).
* **Theorem 4**: MDS conditions for V-ESIP$(n, r, m = p\tau, H')$ when the
  last column of $H$ is $(1, 0, \dots, 0)^{\mathrm{T}}$ (so $[H \mid \widehat{I}_r]$ ends in
  $I_r$).

## Main declarations

* `Papers.arxiv_2310_08271.isMDSArrayCode_vetbrCode_of_conds`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_vetbrCode_of_gcd`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_vetbrCode_of_row_zero_one`
* `Papers.arxiv_2310_08271.isMDSArrayCode_vesipCode_of_row_zero_one`
* `Papers.arxiv_2310_08271.isMDSArrayCode_genRDPCode_of_shortenedIPCode`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_genRDPCode_of_shortenedIPCode_of_prime`
* `Papers.arxiv_2310_08271.isMDSArrayCode_vesipCode_of_last_col_unit`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v1`, lines 329–345,
  742–833): `\label{theorem:01}`, `\label{theorem:3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Polynomial
open scoped Matrix

/-! ### Common block-lower-triangular and row-rank helpers -/

private lemma vecMulLinear_one_injective (n : ℕ) :
    Function.Injective (1 : Matrix (Fin n) (Fin n) (ZMod 2)).vecMulLinear := by
  intro x y h
  simpa only [Matrix.vecMulLinear_apply, Matrix.vecMul_one] using h

private lemma isUnit_det_of_blockLowerTriangular {R : Type*} [CommRing R] {r ℓ : ℕ}
    {ι : Type*} [DecidableEq ι]
    (M : Matrix (Fin r) (Fin r) R) (eRow eCol : Fin ℓ ⊕ ι ≃ Fin r)
    (hUR : ∀ (a : Fin ℓ) (s : ι), M (eRow (Sum.inl a)) (eCol (Sum.inr s)) = 0)
    (hLR : ∀ (t s : ι), M (eRow (Sum.inr t)) (eCol (Sum.inr s)) = if t = s then 1 else 0) :
    IsUnit M.det ↔
      IsUnit (Matrix.of fun a b ↦ M (eRow (Sum.inl a)) (eCol (Sum.inl b))).det := by
  have _ : Finite ι := Finite.of_injective (fun s ↦ eRow (Sum.inr s))
    (eRow.injective.comp Sum.inr_injective)
  let _ : Fintype ι := Fintype.ofFinite ι
  let V : Matrix (Fin ℓ) (Fin ℓ) R :=
    Matrix.of fun a b ↦ M (eRow (Sum.inl a)) (eCol (Sum.inl b))
  let C : Matrix ι (Fin ℓ) R :=
    Matrix.of fun t b ↦ M (eRow (Sum.inr t)) (eCol (Sum.inl b))
  have hsub : M.submatrix eRow eCol = Matrix.fromBlocks V 0 C 1 := by
    ext (a | t) (b | s)
    · simp [V]
    · simp [hUR a s]
    · simp [C]
    · simp [hLR t s, Matrix.one_apply]
  let σ : Equiv.Perm (Fin ℓ ⊕ ι) := eCol.trans eRow.symm
  have hperm : M.submatrix eRow eCol = (M.submatrix eRow eRow).submatrix id σ := by
    ext i j
    simp [σ]
  have hdet_sub : (M.submatrix eRow eCol).det = (Equiv.Perm.sign σ : R) * M.det := by
    rw [hperm, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  have hdet_blk : (M.submatrix eRow eCol).det = V.det := by
    rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hsign : IsUnit ((Equiv.Perm.sign σ : ℤ) : R) :=
    (Units.isUnit (Equiv.Perm.sign σ)).map (Int.castRingHom R)
  calc
    IsUnit M.det ↔ IsUnit ((Equiv.Perm.sign σ : R) * M.det) := (hsign.mul_left_iff).symm
    _ ↔ IsUnit (M.submatrix eRow eCol).det := by rw [hdet_sub]
    _ ↔ IsUnit V.det := by rw [hdet_blk]

private lemma injective_blockTruncCirculant_of_blockLowerTriangular {m τ r ℓ : ℕ}
    (M : Matrix (Fin r) (Fin r) (TauCeti.BinaryCyclicRing m))
    (eRow eCol : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r)
    (hUR : ∀ (a : Fin ℓ) (s : Fin (r - ℓ)), M (eRow (Sum.inl a)) (eCol (Sum.inr s)) = 0)
    (hLR : ∀ (t s : Fin (r - ℓ)),
      M (eRow (Sum.inr t)) (eCol (Sum.inr s)) = if t = s then 1 else 0)
    (hV : Function.Injective
      (blockTruncCirculant ℓ ℓ m τ
        (Matrix.of fun a b ↦ M (eRow (Sum.inl a)) (eCol (Sum.inl b)))).mulVecLin) :
    Function.Injective (blockTruncCirculant r r m τ M).mulVecLin := by
  let V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing m) :=
    Matrix.of fun a b ↦ M (eRow (Sum.inl a)) (eCol (Sum.inl b))
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [Matrix.mulVecLin_apply] at hz
  let x : Fin ℓ × Fin (m - τ) → ZMod 2 := fun p ↦ z (eCol (Sum.inl p.1), p.2)
  have hx_mul : blockTruncCirculant ℓ ℓ m τ V *ᵥ x = 0 := by
    ext ⟨a, u⟩
    have hrow := congrFun hz (eRow (Sum.inl a), u)
    rw [Pi.zero_apply] at hrow ⊢
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hrow ⊢
    have heqv := (Fintype.sum_equiv eCol
      (fun j' : Fin ℓ ⊕ Fin (r - ℓ) ↦ ∑ v : Fin (m - τ),
        blockTruncCirculant r r m τ M (eRow (Sum.inl a), u) (eCol j', v) * z (eCol j', v))
      (fun j : Fin r ↦ ∑ v : Fin (m - τ),
        blockTruncCirculant r r m τ M (eRow (Sum.inl a), u) (j, v) * z (j, v))
      (fun _ ↦ rfl)).symm
    rw [heqv, Fintype.sum_sum_type] at hrow
    have hright0 : (∑ s : Fin (r - ℓ), ∑ v : Fin (m - τ),
        blockTruncCirculant r r m τ M (eRow (Sum.inl a), u) (eCol (Sum.inr s), v) *
          z (eCol (Sum.inr s), v)) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [blockTruncCirculant_apply, hUR a s, map_zero, Matrix.zero_apply, zero_mul]
    rw [hright0, add_zero] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [V, x, blockTruncCirculant_apply]
  have hx0 : x = 0 := by
    apply hV
    rw [Matrix.mulVecLin_apply, hx_mul, map_zero]
  have hz_left : ∀ (b : Fin ℓ) (v : Fin (m - τ)), z (eCol (Sum.inl b), v) = 0 := fun b v ↦
    congrFun hx0 (b, v)
  have hz_right : ∀ (t : Fin (r - ℓ)) (u : Fin (m - τ)), z (eCol (Sum.inr t), u) = 0 := by
    intro t u
    have hrow := congrFun hz (eRow (Sum.inr t), u)
    rw [Pi.zero_apply] at hrow
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hrow
    have heqv := (Fintype.sum_equiv eCol
      (fun j' : Fin ℓ ⊕ Fin (r - ℓ) ↦ ∑ v : Fin (m - τ),
        blockTruncCirculant r r m τ M (eRow (Sum.inr t), u) (eCol j', v) * z (eCol j', v))
      (fun j : Fin r ↦ ∑ v : Fin (m - τ),
        blockTruncCirculant r r m τ M (eRow (Sum.inr t), u) (j, v) * z (j, v))
      (fun _ ↦ rfl)).symm
    rw [heqv, Fintype.sum_sum_type] at hrow
    have hleft0 : (∑ b : Fin ℓ, ∑ v : Fin (m - τ),
        blockTruncCirculant r r m τ M (eRow (Sum.inr t), u) (eCol (Sum.inl b), v) *
          z (eCol (Sum.inl b), v)) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hz_left b v, mul_zero]
    rw [hleft0, zero_add] at hrow
    rw [Finset.sum_eq_single t] at hrow
    · rw [Finset.sum_eq_single u] at hrow
      · rw [blockTruncCirculant_apply, hLR t t, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          truncCirculant_diag_one, Matrix.one_apply_eq, one_mul] at hrow
        exact hrow
      · intro v _ hv
        rw [blockTruncCirculant_apply, hLR t t, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          truncCirculant_diag_one, Matrix.one_apply_ne hv.symm, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ u) hmem
    · intro s _ hs
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [blockTruncCirculant_apply, hLR t s, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hs),
        map_zero, Matrix.zero_apply, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ t) hmem
  ext ⟨j, v⟩
  rw [Pi.zero_apply, ← eCol.apply_symm_apply j]
  cases h : eCol.symm j with
  | inl b => exact hz_left b v
  | inr t => exact hz_right t v

private lemma exists_blockLowerTriangular_equiv {r N : ℕ}
    (colBasisRow : Fin N → Option (Fin r))
    (hcol_inj : ∀ j₁ j₂ i₀, colBasisRow j₁ = some i₀ → colBasisRow j₂ = some i₀ → j₁ = j₂)
    (f : Fin r ↪ Fin N) :
    ∃ (ℓ : ℕ) (_ : ℓ ≤ r) (eRow eCol : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r),
      (∀ b : Fin ℓ, (colBasisRow (f (eCol (Sum.inl b)))).isNone = true) ∧
      (∀ s : Fin (r - ℓ), colBasisRow (f (eCol (Sum.inr s))) = some (eRow (Sum.inr s))) := by
  let S_L : Finset (Fin r) := Finset.univ.filter fun t ↦ (colBasisRow (f t)).isNone
  let S_R : Finset (Fin r) := Finset.univ.filter fun t ↦ (colBasisRow (f t)).isSome
  let ℓ : ℕ := S_L.card
  have hℓ : ℓ ≤ r := by
    calc
      ℓ = S_L.card := rfl
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ S_L
      _ = r := Fintype.card_fin r
  have hdisj_col : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]
    intro t htL htR
    rw [Finset.mem_filter] at htL htR
    cases hopt : colBasisRow (f t) <;> simp [hopt] at htL htR
  have hunion_col : S_L ∪ S_R = Finset.univ := by
    ext t
    dsimp only [S_L, S_R]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases colBasisRow (f t) <;> simp
  have hSR_card : S_R.card = r - ℓ := by
    have hsum := Finset.card_union_of_disjoint hdisj_col
    rw [hunion_col, Finset.card_univ, Fintype.card_fin] at hsum
    have hL : S_L.card = ℓ := rfl
    omega
  let eLCol : Fin ℓ ≃ S_L := (S_L.equivFinOfCardEq rfl).symm
  let eRCol : Fin (r - ℓ) ≃ S_R := (S_R.equivFinOfCardEq hSR_card).symm
  let toCol : Fin ℓ ⊕ Fin (r - ℓ) → Fin r :=
    Sum.elim (fun b ↦ (eLCol b).1) (fun s ↦ (eRCol s).1)
  have htoCol_inj : Function.Injective toCol := by
    rintro (b₁ | s₁) (b₂ | s₂) h
    · exact congrArg Sum.inl (eLCol.injective (Subtype.ext h))
    · exfalso
      dsimp only [toCol, Sum.elim] at h
      have hb : (eLCol b₁).1 ∈ S_L := (eLCol b₁).2
      have hs : (eRCol s₂).1 ∈ S_R := (eRCol s₂).2
      rw [h] at hb
      exact (Finset.disjoint_left.mp hdisj_col) hb hs
    · exfalso
      dsimp only [toCol, Sum.elim] at h
      have hs : (eRCol s₁).1 ∈ S_R := (eRCol s₁).2
      have hb : (eLCol b₂).1 ∈ S_L := (eLCol b₂).2
      rw [← h] at hb
      exact (Finset.disjoint_left.mp hdisj_col) hb hs
    · exact congrArg Sum.inr (eRCol.injective (Subtype.ext h))
  have htoCol_bij : Function.Bijective toCol := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨htoCol_inj, ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  let eCol : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r := Equiv.ofBijective toCol htoCol_bij
  let rightRow : Fin (r - ℓ) → Fin r := fun s ↦
    (colBasisRow (f (eRCol s).1)).get (Finset.mem_filter.mp (eRCol s).2).2
  have hrightRow_eq : ∀ s : Fin (r - ℓ),
      colBasisRow (f (eCol (Sum.inr s))) = some (rightRow s) := fun s ↦ by
    change colBasisRow (f (eRCol s).1) = some (rightRow s)
    exact (Option.some_get (Finset.mem_filter.mp (eRCol s).2).2).symm
  have hrightRow_inj : Function.Injective rightRow := by
    intro s₁ s₂ hs
    have h1 := hrightRow_eq s₁
    have h2 := hrightRow_eq s₂
    rw [hs] at h1
    have hf_eq := hcol_inj _ _ _ h1 h2
    exact eRCol.injective (Subtype.ext (f.injective hf_eq))
  let R_rows : Finset (Fin r) := Finset.univ.image rightRow
  have hR_rows_card : R_rows.card = r - ℓ := by
    rw [Finset.card_image_of_injective _ hrightRow_inj, Finset.card_univ, Fintype.card_fin]
  let L_rows : Finset (Fin r) := Finset.univ \ R_rows
  have hL_rows_card : L_rows.card = ℓ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR_rows_card]
    omega
  let eLRow : Fin ℓ ≃ L_rows := (L_rows.equivFinOfCardEq hL_rows_card).symm
  let toRow : Fin ℓ ⊕ Fin (r - ℓ) → Fin r :=
    Sum.elim (fun a ↦ (eLRow a).1) rightRow
  have htoRow_inj : Function.Injective toRow := by
    rintro (a₁ | s₁) (a₂ | s₂) h
    · exact congrArg Sum.inl (eLRow.injective (Subtype.ext h))
    · exfalso
      dsimp only [toRow, Sum.elim] at h
      have ha : (eLRow a₁).1 ∈ L_rows := (eLRow a₁).2
      have hs : rightRow s₂ ∈ R_rows := Finset.mem_image_of_mem _ (Finset.mem_univ s₂)
      rw [h] at ha
      exact (Finset.mem_sdiff.mp ha).2 hs
    · exfalso
      dsimp only [toRow, Sum.elim] at h
      have hs : rightRow s₁ ∈ R_rows := Finset.mem_image_of_mem _ (Finset.mem_univ s₁)
      have ha : (eLRow a₂).1 ∈ L_rows := (eLRow a₂).2
      rw [← h] at ha
      exact (Finset.mem_sdiff.mp ha).2 hs
    · exact congrArg Sum.inr (hrightRow_inj h)
  have htoRow_bij : Function.Bijective toRow := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨htoRow_inj, ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  let eRow : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r := Equiv.ofBijective toRow htoRow_bij
  refine ⟨ℓ, hℓ, eRow, eCol, ?_, ?_⟩
  · intro b
    exact (Finset.mem_filter.mp (eLCol b).2).2
  · intro s
    exact hrightRow_eq s

private lemma esip_submatrix_blockReduce {p τ r n ℓ : ℕ}
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)))
    (colBasisRow : Fin (n + r - 1) → Option (Fin r))
    (hbasis : ∀ j i₀, colBasisRow j = some i₀ → ∀ i : Fin r,
      esipMatrix H i j = if i = i₀ then 1 else 0)
    (f : Fin r ↪ Fin (n + r - 1))
    (eRow eCol : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r)
    (hR : ∀ s : Fin (r - ℓ), colBasisRow (f (eCol (Sum.inr s))) = some (eRow (Sum.inr s)))
    (hdet : IsUnit (((esipMatrix H).map (modBaseRingHom p τ)).submatrix id f).det)
    (hinj :
      IsUnit ((Matrix.of fun a b ↦ ((esipMatrix H).submatrix id f)
        (eRow (Sum.inl a)) (eCol (Sum.inl b))).map (modBaseRingHom p τ)).det →
      Function.Injective (blockTruncCirculant ℓ ℓ (p * τ) τ
        (Matrix.of fun a b ↦ ((esipMatrix H).submatrix id f)
          (eRow (Sum.inl a)) (eCol (Sum.inl b)))).mulVecLin) :
    Function.Injective
      (blockTruncCirculant r r (p * τ) τ ((esipMatrix H).submatrix id f)).mulVecLin := by
  have hbasis_mod : ∀ j i₀, colBasisRow j = some i₀ → ∀ i : Fin r,
      (esipMatrix H).map (modBaseRingHom p τ) i j = if i = i₀ then 1 else 0 := by
    intro j i₀ hj i
    rw [Matrix.map_apply, hbasis j i₀ hj i]
    split_ifs <;> simp only [map_one, map_zero]
  have hUR_esip : ∀ (a : Fin ℓ) (s : Fin (r - ℓ)),
      ((esipMatrix H).submatrix id f) (eRow (Sum.inl a)) (eCol (Sum.inr s)) = 0 := by
    intro a s
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hbasis _ _ (hR s)]
    have hne : eRow (Sum.inl a) ≠ eRow (Sum.inr s) := fun h ↦ by
      have h' := eRow.injective h
      cases h'
    simp [hne]
  have hLR_esip : ∀ (t s : Fin (r - ℓ)),
      ((esipMatrix H).submatrix id f) (eRow (Sum.inr t)) (eCol (Sum.inr s)) =
        if t = s then 1 else 0 := by
    intro t s
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hbasis _ _ (hR s)]
    simp [eRow.injective.eq_iff]
  have hUR_mod : ∀ (a : Fin ℓ) (s : Fin (r - ℓ)),
      (((esipMatrix H).map (modBaseRingHom p τ)).submatrix id f)
        (eRow (Sum.inl a)) (eCol (Sum.inr s)) = 0 := by
    intro a s
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hbasis_mod _ _ (hR s)]
    have hne : eRow (Sum.inl a) ≠ eRow (Sum.inr s) := fun h ↦ by
      have h' := eRow.injective h
      cases h'
    simp [hne]
  have hLR_mod : ∀ (t s : Fin (r - ℓ)),
      (((esipMatrix H).map (modBaseRingHom p τ)).submatrix id f)
        (eRow (Sum.inr t)) (eCol (Sum.inr s)) = if t = s then 1 else 0 := by
    intro t s
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hbasis_mod _ _ (hR s)]
    simp [eRow.injective.eq_iff]
  have hVmod :
      (Matrix.of fun a b ↦ ((esipMatrix H).submatrix id f)
          (eRow (Sum.inl a)) (eCol (Sum.inl b))).map (modBaseRingHom p τ) =
        Matrix.of fun a b ↦
          (((esipMatrix H).map (modBaseRingHom p τ)).submatrix id f)
            (eRow (Sum.inl a)) (eCol (Sum.inl b)) := by
    ext a b
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
  have hV_unit :
      IsUnit ((Matrix.of fun a b ↦ ((esipMatrix H).submatrix id f)
        (eRow (Sum.inl a)) (eCol (Sum.inl b))).map (modBaseRingHom p τ)).det := by
    rw [hVmod]
    exact (isUnit_det_of_blockLowerTriangular
      (((esipMatrix H).map (modBaseRingHom p τ)).submatrix id f)
      eRow eCol hUR_mod hLR_mod).mp hdet
  exact injective_blockTruncCirculant_of_blockLowerTriangular
    ((esipMatrix H).submatrix id f) eRow eCol hUR_esip hLR_esip (hinj hV_unit)

/-! ### Theorem 2: V-ETBR binary MDS array code conditions -/

/-- **Theorem 2**: V-ETBR$(n, r, m = p\tau, H)$ ($2 \le r < n$) is a
binary $(n, n - r)$ MDS array code if ETBR$(n, r, m, H)$ is MDS over $\mathbb{R}_{p,\tau}$ and
either:
`2)` $\gcd(h_{i,j}, x^{p\tau} + 1) = x^\tau + 1$ for all $0 \le i < r, 0 \le j < n$, or
`2')` row `0` of $H$ is all ones and for every $1 \le i < r$ and $j \ne k$, either
$\gcd(h_{i,j}, x^{p\tau} + 1) = x^\tau + 1$ or $\gcd(h_{i,j} + h_{i,k}, x^{p\tau} + 1) =
x^\tau + 1$. -/
theorem isMDSArrayCode_vetbrCode_of_conds {p τ r n : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hr : 2 ≤ r) (hrn : r < n)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)))
    (hMDS : IsMDSRingCode (etbrCode p τ r n H) (n - r))
    (hcond :
      (∀ (i : Fin r) (j : Fin n),
        gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j)) (X ^ (p * τ) + 1) =
          X ^ τ + 1) ∨
      ((∀ j : Fin n, H ⟨0, by omega⟩ j = 1) ∧
        ∀ i : Fin r, 1 ≤ i.1 → ∀ j k : Fin n, j ≠ k →
          gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j)) (X ^ (p * τ) + 1) =
              X ^ τ + 1 ∨
            gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j + H i k))
                (X ^ (p * τ) + 1) =
              X ^ τ + 1)) :
    TauCeti.IsMDSArrayCode (vetbrCode (p * τ) τ r n H) (n - r) := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩
  rw [vetbrCode_def, isMDSArrayCode_blockTruncCirculant_iff (Nat.le_of_lt hrn)]
  rw [etbrCode_def, isMDSRingCode_ringCheckedCode_iff_isUnit_det hp hτ (Nat.le_of_lt hrn)] at hMDS
  intro f
  let V : Matrix (Fin r) (Fin r) (TauCeti.BinaryCyclicRing (p * τ)) := H.submatrix id f
  have hV_unit : IsUnit (V.map (modBaseRingHom p τ)).det := by
    have hmap : V.map (modBaseRingHom p τ) = (H.map (modBaseRingHom p τ)).submatrix id f := by
      ext i j
      simp [V]
    rw [hmap]
    exact hMDS f
  rcases hcond with h2 | ⟨h0, h2'⟩
  · have hrow : ∀ i : Fin r, Function.Injective (rowBlockTrunc τ V i r le_rfl).vecMulLinear := by
      intro i
      refine vecMul_rowBlockTrunc_injective_of_col τ V i le_rfl ⟨0, by omega⟩ ?_
      exact truncCirculant_fullRowRank_of_gcd hp hτ _ (h2 i (f ⟨0, by omega⟩))
    have hdiv : ∀ i j : Fin r, (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (V i j) := by
      intro i j
      rw [← h2 i (f j)]
      exact GCDMonoid.gcd_dvd_left _ _
    exact blockTruncCirculant_injective_of_conds hp hτ hr V hV_unit hrow (Or.inl hdiv)
  · have hrow : ∀ i : Fin r, Function.Injective (rowBlockTrunc τ V i r le_rfl).vecMulLinear := by
      intro i
      by_cases hi0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        refine vecMul_rowBlockTrunc_injective_of_col τ V i le_rfl ⟨0, by omega⟩ ?_
        have hV0 : V i ⟨0, by omega⟩ = 1 := by
          simp [V, hi, h0]
        rw [hV0, truncCirculant_diag_one]
        exact vecMulLinear_one_injective (p * τ - τ)
      · have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr hi0
        let k₀ : Fin r := ⟨0, by omega⟩
        let k₁ : Fin r := ⟨1, by omega⟩
        have hne : f k₀ ≠ f k₁ := fun h ↦ by
          have hk : k₀ = k₁ := f.injective h
          have hv := congrArg Fin.val hk
          simp [k₀, k₁] at hv
        rcases h2' i hi1 (f k₀) (f k₁) hne with hgcd1 | hgcd2
        · exact vecMul_rowBlockTrunc_injective_of_col τ V i le_rfl k₀
            (truncCirculant_fullRowRank_of_gcd hp hτ _ hgcd1)
        · exact vecMul_rowBlockTrunc_injective_of_col_pair τ V i le_rfl k₀ k₁
            (truncCirculant_pair_fullRowRank_of_gcd hp hτ _ _ hgcd2)
    have hV0 : ∀ j : Fin r, V ⟨0, by omega⟩ j = 1 := fun j ↦ h0 (f j)
    have hdiv : ∀ i : Fin r, 1 ≤ i.1 → ∀ j k : Fin r,
        (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (V i j + V i k) := by
      intro i hi j k
      by_cases hjk : j = k
      · subst hjk
        simp [V, TauCeti.binaryCyclicRing_add_self]
      · have hne : f j ≠ f k := fun h ↦ hjk (f.injective h)
        rcases h2' i hi (f j) (f k) hne with hj1 | hjk2
        · rcases h2' i hi (f k) (f j) hne.symm with hk1 | hkj2
          · have hdj : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (H i (f j)) := by
              rw [← hj1]
              exact GCDMonoid.gcd_dvd_left _ _
            have hdk : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (H i (f k)) := by
              rw [← hk1]
              exact GCDMonoid.gcd_dvd_left _ _
            change (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (H i (f j) + H i (f k))
            rw [map_add]
            exact dvd_add hdj hdk
          · change (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (H i (f j) + H i (f k))
            rw [add_comm (H i (f j)) (H i (f k)), ← hkj2]
            exact GCDMonoid.gcd_dvd_left _ _
        · change (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (H i (f j) + H i (f k))
          rw [← hjk2]
          exact GCDMonoid.gcd_dvd_left _ _
    exact blockTruncCirculant_injective_of_conds hp hτ hr V hV_unit hrow (Or.inr ⟨hV0, hdiv⟩)

/-- **Theorem 2, condition 2)**: V-ETBR$(n, r, m = p\tau, H)$ is a
binary $(n, n - r)$ MDS array code if ETBR$(n, r, m, H)$ is MDS over $\mathbb{R}_{p,\tau}$ and
$\gcd(h_{i,j}, x^{p\tau} + 1) = x^\tau + 1$ for all $i, j$. -/
theorem isMDSArrayCode_vetbrCode_of_gcd {p τ r n : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hr : 2 ≤ r) (hrn : r < n)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)))
    (hMDS : IsMDSRingCode (etbrCode p τ r n H) (n - r))
    (hgcd : ∀ (i : Fin r) (j : Fin n),
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j)) (X ^ (p * τ) + 1) =
        X ^ τ + 1) :
    TauCeti.IsMDSArrayCode (vetbrCode (p * τ) τ r n H) (n - r) :=
  isMDSArrayCode_vetbrCode_of_conds hp hτ hr hrn H hMDS (Or.inl hgcd)

/-- **Theorem 2, condition 2')**: V-ETBR$(n, r, m = p\tau, H)$ with
all-one first row is a binary $(n, n - r)$ MDS array code if ETBR$(n, r, m, H)$ is MDS over
$\mathbb{R}_{p,\tau}$ and for all $1 \le i < r$ and $j \ne k$, either
$\gcd(h_{i,j}, x^{p\tau} + 1) = x^\tau + 1$ or $\gcd(h_{i,j} + h_{i,k}, x^{p\tau} + 1) =
x^\tau + 1$. -/
theorem isMDSArrayCode_vetbrCode_of_row_zero_one {p τ r n : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hr : 2 ≤ r) (hrn : r < n)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)))
    (h0 : ∀ j : Fin n, H ⟨0, by omega⟩ j = 1)
    (hMDS : IsMDSRingCode (etbrCode p τ r n H) (n - r))
    (h2' : ∀ i : Fin r, 1 ≤ i.1 → ∀ j k : Fin n, j ≠ k →
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j)) (X ^ (p * τ) + 1) =
          X ^ τ + 1 ∨
        gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j + H i k))
            (X ^ (p * τ) + 1) =
          X ^ τ + 1) :
    TauCeti.IsMDSArrayCode (vetbrCode (p * τ) τ r n H) (n - r) :=
  isMDSArrayCode_vetbrCode_of_conds hp hτ hr hrn H hMDS (Or.inr ⟨h0, h2'⟩)

/-! ### Theorem 3: V-ESIP MDS conditions with all-one first row -/

private lemma gcd_esip_pair_eq_of_isMDSRingCode {p τ r n : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)))
    (h0 : ∀ j : Fin n, H ⟨0, by omega⟩ j = 1)
    (hMDS : IsMDSRingCode (esipCode p τ r n H) (n - 1))
    (hdiv : ∀ i : Fin r, 1 ≤ i.1 → ∀ j k : Fin n, j < k →
      (X ^ τ + 1 : (ZMod 2)[X]) ∣
        @auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j + H i k))
    {i : Fin r} (hi : 1 ≤ i.1) {j k : Fin n} (hjk : j ≠ k) :
    gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j + H i k))
        (X ^ (p * τ) + 1) =
      X ^ τ + 1 := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩
  wlog hlt : j < k generalizing j k
  · have hkj : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
    rw [add_comm (H i j) (H i k)]
    exact this hjk.symm hkj
  have hsub_n : n + r - 1 - r = n - 1 := by omega
  rw [← hsub_n, esipCode_def,
    isMDSRingCode_ringCheckedCode_iff_isUnit_det hp hτ (by omega : r ≤ n + r - 1)] at hMDS
  let gFun : Fin r → Fin (n + r - 1) := fun t ↦
    if t.1 = 0 then ⟨j.1, by omega⟩
    else if t.1 = i.1 then ⟨k.1, by omega⟩
    else ⟨n + (t.1 - 1), by omega⟩
  have hgFun_inj : Function.Injective gFun := by
    intro t₁ t₂ ht
    have hi0 : i.1 ≠ 0 := by omega
    dsimp only [gFun] at ht
    by_cases h10 : t₁.1 = 0 <;> by_cases h20 : t₂.1 = 0
    · exact Fin.ext (h10.trans h20.symm)
    · by_cases h2i : t₂.1 = i.1
      · simp only [h10, ↓reduceIte, h2i, hi0] at ht
        exact absurd (Fin.ext (by simpa using congrArg Fin.val ht)) hjk
      · simp only [h10, ↓reduceIte, h20, h2i] at ht
        have hv := congrArg Fin.val ht
        dsimp only at hv
        omega
    · by_cases h1i : t₁.1 = i.1
      · simp only [h20, ↓reduceIte, h1i, hi0] at ht
        exact absurd (Fin.ext (by simpa using (congrArg Fin.val ht).symm)) hjk
      · simp only [h10, ↓reduceIte, h20, h1i] at ht
        have hv := congrArg Fin.val ht
        dsimp only at hv
        omega
    · by_cases h1i : t₁.1 = i.1 <;> by_cases h2i : t₂.1 = i.1
      · exact Fin.ext (h1i.trans h2i.symm)
      · simp only [↓reduceIte, h20, h1i, hi0, h2i] at ht
        have hv := congrArg Fin.val ht
        dsimp only at hv
        omega
      · simp only [h10, ↓reduceIte, h1i, h2i, hi0] at ht
        have hv := congrArg Fin.val ht
        dsimp only at hv
        omega
      · simp only [h10, ↓reduceIte, h20, h1i, h2i] at ht
        have hv := congrArg Fin.val ht
        dsimp only at hv
        exact Fin.ext (by omega)
  let g : Fin r ↪ Fin (n + r - 1) := ⟨gFun, hgFun_inj⟩
  let Rest := {t : Fin r // t.1 ≠ 0 ∧ t.1 ≠ i.1}
  let toRow : Fin 2 ⊕ Rest → Fin r := fun x ↦ match x with
    | Sum.inl ⟨0, _⟩ => ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩ => i
    | Sum.inr t => t.1
  let invRow : Fin r → Fin 2 ⊕ Rest := fun x ↦
    if hx0 : x.1 = 0 then Sum.inl ⟨0, by omega⟩
    else if hxi : x.1 = i.1 then Sum.inl ⟨1, by omega⟩
    else Sum.inr ⟨x, hx0, hxi⟩
  have hleft_inv : Function.LeftInverse invRow toRow := by
    rintro (a | t)
    · fin_cases a
      · simp [toRow, invRow]
      · have hi0 : i.1 ≠ 0 := by omega
        simp [toRow, invRow, hi0]
    · simp [toRow, invRow, t.2.1, t.2.2]
  have hright_inv : Function.RightInverse invRow toRow := by
    intro x
    dsimp only [invRow]
    split_ifs with hx0 hxi
    · exact Fin.ext hx0.symm
    · exact Fin.ext hxi.symm
    · rfl
  let eRow : Fin 2 ⊕ Rest ≃ Fin r := ⟨toRow, invRow, hleft_inv, hright_inv⟩
  let M : Matrix (Fin r) (Fin r) (BasePolyRing p τ) :=
    ((esipMatrix H).map (modBaseRingHom p τ)).submatrix id g
  have hg_zero : g ⟨0, by omega⟩ = ⟨j.1, by omega⟩ := by simp [g, gFun]
  have hg_i : g i = ⟨k.1, by omega⟩ := by
    have hi0 : i.1 ≠ 0 := by omega
    simp [g, gFun, hi0]
  have hg_right : ∀ s : Rest, g s.1 = ⟨n + (s.1.1 - 1), by omega⟩ := fun s ↦ by
    simp [g, gFun, s.2.1, s.2.2]
  have hUR : ∀ (a : Fin 2) (s : Rest), M (eRow (Sum.inl a)) (eRow (Sum.inr s)) = 0 := by
    intro a s
    have hgs : (g s.1).1 = n + (s.1.1 - 1) := congrArg Fin.val (hg_right s)
    have hnot : ¬ (g s.1).1 < n := by omega
    have hne : (eRow (Sum.inl a)).1 ≠ (g s.1).1 - n + 1 := by
      have hs1 := s.2.1
      have hs2 := s.2.2
      fin_cases a
      · change 0 ≠ (g s.1).1 - n + 1
        omega
      · change i.1 ≠ (g s.1).1 - n + 1
        omega
    have hM_eq : M (eRow (Sum.inl a)) (eRow (Sum.inr s)) =
        modBaseRingHom p τ (esipMatrix H (eRow (Sum.inl a)) (g s.1)) := rfl
    rw [hM_eq, esipMatrix_def, appendTailIdentity_apply_right _ _ hnot,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), map_zero]
  have hLR : ∀ (t s : Rest),
      M (eRow (Sum.inr t)) (eRow (Sum.inr s)) = if t = s then 1 else 0 := by
    intro t s
    have hgs : (g s.1).1 = n + (s.1.1 - 1) := congrArg Fin.val (hg_right s)
    have hnot : ¬ (g s.1).1 < n := by omega
    have heq : (t.1.1 = (g s.1).1 - n + 1) ↔ t = s := by
      have ht1 := t.2.1
      have hs1 := s.2.1
      constructor
      · intro h
        exact Subtype.ext (Fin.ext (by omega))
      · intro h
        rw [h]
        omega
    have hM_eq : M (eRow (Sum.inr t)) (eRow (Sum.inr s)) =
        modBaseRingHom p τ (esipMatrix H t.1 (g s.1)) := rfl
    rw [hM_eq, esipMatrix_def, appendTailIdentity_apply_right _ _ hnot]
    simp only [heq]
    split_ifs <;> simp only [map_one, map_zero]
  have hunit_V : IsUnit (Matrix.of fun a b : Fin 2 ↦
      M (eRow (Sum.inl a)) (eRow (Sum.inl b))).det :=
    (isUnit_det_of_blockLowerTriangular M eRow eRow hUR hLR).mp (hMDS g)
  let V₂ : Matrix (Fin 2) (Fin 2) (BasePolyRing p τ) :=
    Matrix.of fun a b : Fin 2 ↦ M (eRow (Sum.inl a)) (eRow (Sum.inl b))
  have hV₂00 : V₂ 0 0 = 1 := by
    have hM_eq : V₂ 0 0 = modBaseRingHom p τ (esipMatrix H ⟨0, by omega⟩ (g ⟨0, by omega⟩)) := rfl
    rw [hM_eq, hg_zero, esipMatrix_def, appendTailIdentity_apply_left _ _ j.2]
    change modBaseRingHom p τ (H ⟨0, by omega⟩ j) = 1
    rw [h0 j, map_one]
  have hV₂01 : V₂ 0 1 = 1 := by
    have hM_eq : V₂ 0 1 = modBaseRingHom p τ (esipMatrix H ⟨0, by omega⟩ (g i)) := rfl
    rw [hM_eq, hg_i, esipMatrix_def, appendTailIdentity_apply_left _ _ k.2]
    change modBaseRingHom p τ (H ⟨0, by omega⟩ k) = 1
    rw [h0 k, map_one]
  have hV₂10 : V₂ 1 0 = modBaseRingHom p τ (H i j) := by
    have hM_eq : V₂ 1 0 = modBaseRingHom p τ (esipMatrix H i (g ⟨0, by omega⟩)) := rfl
    rw [hM_eq, hg_zero, esipMatrix_def, appendTailIdentity_apply_left _ _ j.2]
  have hV₂11 : V₂ 1 1 = modBaseRingHom p τ (H i k) := by
    have hM_eq : V₂ 1 1 = modBaseRingHom p τ (esipMatrix H i (g i)) := rfl
    rw [hM_eq, hg_i, esipMatrix_def, appendTailIdentity_apply_left _ _ k.2]
  have hdet_V₂ : V₂.det = modBaseRingHom p τ (H i j + H i k) := by
    rw [Matrix.det_fin_two, hV₂00, hV₂01, hV₂10, hV₂11, one_mul, one_mul, sub_eq_add_neg,
      basePolyRing_neg_eq, add_comm, map_add]
  have hunit_sum : IsUnit (modBaseRingHom p τ (H i j + H i k)) := by
    rwa [← hdet_V₂]
  have hdvd_sum : (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (H i j + H i k) :=
    hdiv i hi j k hlt
  have hcop_full : IsCoprime (auxToPoly (p * τ) (H i j + H i k)) (allOneStepPoly p τ) := by
    rw [modBaseRingHom_eq_mk_auxToPoly, isUnit_basePolyMk_iff_isCoprime] at hunit_sum
    exact hunit_sum
  have hd_ne : (X ^ τ + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h0_poly
    have h1 := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff τ) h0_poly
    rw [coeff_add, coeff_X_pow_self, coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hτ.ne'), add_zero, coeff_zero] at h1
    exact one_ne_zero h1
  have hmul_div :
      (X ^ τ + 1 : (ZMod 2)[X]) * (auxToPoly (p * τ) (H i j + H i k) / (X ^ τ + 1)) =
        auxToPoly (p * τ) (H i j + H i k) :=
    EuclideanDomain.mul_div_cancel' hd_ne hdvd_sum
  have hcop_quot :
      IsCoprime (auxToPoly (p * τ) (H i j + H i k) / (X ^ τ + 1)) (allOneStepPoly p τ) := by
    rw [← hmul_div, IsCoprime.mul_left_iff] at hcop_full
    exact hcop_full.2
  exact (gcd_X_pow_add_one_eq_iff hτ (auxToPoly (p * τ) (H i j + H i k))).mp
    ⟨hdvd_sum, hcop_quot⟩

/-- **Theorem 3**: when row `0` of $H$ consists of all ones,
V-ESIP$(n, r, m = p\tau, H')$ ($n \ge 2, r \ge 2$) is a binary $(n + r - 1, n - 1)$ MDS array code
if:
1) ESIP$(n, r, m, H')$ is MDS over $\mathbb{R}_{p,\tau}$, and
2) $(x^\tau + 1) \mid (h_{i,j} + h_{i,k})$ for all $1 \le i < r$ and $0 \le j < k < n$. -/
theorem isMDSArrayCode_vesipCode_of_row_zero_one {p τ r n : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)))
    (h0 : ∀ j : Fin n, H ⟨0, by omega⟩ j = 1)
    (hMDS : IsMDSRingCode (esipCode p τ r n H) (n - 1))
    (hdiv : ∀ i : Fin r, 1 ≤ i.1 → ∀ j k : Fin n, j < k →
      (X ^ τ + 1 : (ZMod 2)[X]) ∣
        @auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j + H i k)) :
    TauCeti.IsMDSArrayCode (vesipCode (p * τ) τ r n H) (n - 1) := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩
  have hrN : r ≤ n + r - 1 := by omega
  have hsubN : n + r - 1 - r = n - 1 := by omega
  rw [vesipCode_def, ← hsubN, isMDSArrayCode_blockTruncCirculant_iff hrN]
  have hMDS_det : ∀ f : Fin r ↪ Fin (n + r - 1),
      IsUnit (((esipMatrix H).map (modBaseRingHom p τ)).submatrix id f).det := by
    have hmds' := hMDS
    rw [← hsubN, esipCode_def, isMDSRingCode_ringCheckedCode_iff_isUnit_det hp hτ hrN] at hmds'
    exact hmds'
  intro f
  let colTailRow : Fin (n + r - 1) → Option (Fin r) := fun j ↦
    if hj : j.1 < n then none else some ⟨(j.1 - n) + 1, by omega⟩
  have hcol_inj : ∀ j₁ j₂ i₀, colTailRow j₁ = some i₀ → colTailRow j₂ = some i₀ → j₁ = j₂ := by
    intro j₁ j₂ i₀ h1 h2
    by_cases hj1 : j₁.1 < n <;> by_cases hj2 : j₂.1 < n <;>
      simp only [colTailRow, hj1, hj2, ↓reduceDIte, Option.some.injEq] at h1 h2
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd h2 (by simp)
    · have hv := congrArg Fin.val (h1.trans h2.symm)
      dsimp only at hv
      exact Fin.ext (by omega)
  have hbasis_esip : ∀ j i₀, colTailRow j = some i₀ → ∀ i : Fin r,
      esipMatrix H i j = if i = i₀ then 1 else 0 := by
    intro j i₀ hj i
    by_cases hjn : j.1 < n
    · simp only [colTailRow, hjn, ↓reduceDIte] at hj
      exact absurd hj (by simp)
    · simp only [colTailRow, hjn, ↓reduceDIte, Option.some.injEq] at hj
      rw [esipMatrix_def, appendTailIdentity_apply_right _ _ hjn]
      have heq : (i.1 = j.1 - n + 1) ↔ i = i₀ := by
        rw [← hj]
        simp [Fin.ext_iff]
      simp [heq]
  obtain ⟨ℓ, hℓ, eRow₀, eCol, hL_none, hR_some⟩ :=
    exists_blockLowerTriangular_equiv colTailRow hcol_inj f
  have hzero_not_R : ∀ s : Fin (r - ℓ), eRow₀ (Sum.inr s) ≠ ⟨0, by omega⟩ := by
    intro s hs
    have hsome := hR_some s
    rw [hs] at hsome
    by_cases hjn : (f (eCol (Sum.inr s))).1 < n
    · simp only [colTailRow, hjn, ↓reduceDIte] at hsome
      exact absurd hsome (by simp)
    · simp only [colTailRow, hjn, ↓reduceDIte, Option.some.injEq] at hsome
      have hv := congrArg Fin.val hsome
      dsimp only at hv
      omega
  have ha0_exists : ∃ a₀ : Fin ℓ, eRow₀ (Sum.inl a₀) = ⟨0, by omega⟩ := by
    cases h : eRow₀.symm ⟨0, by omega⟩ with
    | inl a₀ =>
      refine ⟨a₀, ?_⟩
      rw [← h, eRow₀.apply_symm_apply]
    | inr s =>
      exfalso
      apply hzero_not_R s
      rw [← h, eRow₀.apply_symm_apply]
  obtain ⟨a₀, ha₀⟩ := ha0_exists
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ by subst h; exact a₀.elim0
  let eRow : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r :=
    ((Equiv.swap ⟨0, hℓ_pos⟩ a₀).sumCongr (Equiv.refl _)).trans eRow₀
  have heRow_zero : eRow (Sum.inl ⟨0, hℓ_pos⟩) = ⟨0, by omega⟩ := by
    simp [eRow, ha₀]
  have heRow_inr : ∀ s : Fin (r - ℓ), eRow (Sum.inr s) = eRow₀ (Sum.inr s) := fun s ↦ rfl
  have hR_some' : ∀ s : Fin (r - ℓ),
      colTailRow (f (eCol (Sum.inr s))) = some (eRow (Sum.inr s)) := fun s ↦ by
    rw [heRow_inr s]
    exact hR_some s
  let colIdx : Fin ℓ → Fin n := fun b ↦
    ⟨(f (eCol (Sum.inl b))).1, by
      have hnone := hL_none b
      dsimp only [colTailRow] at hnone
      split_ifs at hnone with hlt
      · exact hlt
      · simp at hnone⟩
  have hcolIdx_inj : Function.Injective colIdx := fun b₁ b₂ h ↦ by
    have hval := congrArg Fin.val h
    dsimp only [colIdx] at hval
    have hfeq := f.injective (Fin.ext hval)
    have heeq := eCol.injective hfeq
    exact Sum.inl.inj heeq
  let V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing (p * τ)) :=
    Matrix.of fun a b ↦ ((esipMatrix H).submatrix id f) (eRow (Sum.inl a)) (eCol (Sum.inl b))
  have hV_eq : ∀ a b : Fin ℓ, V a b = H (eRow (Sum.inl a)) (colIdx b) := fun a b ↦ by
    have hlt : (f (eCol (Sum.inl b))).1 < n := (colIdx b).2
    simp only [V, Matrix.of_apply, Matrix.submatrix_apply, id_eq, esipMatrix_def,
      appendTailIdentity_apply_left _ _ hlt]
    rfl
  refine esip_submatrix_blockReduce H colTailRow hbasis_esip f eRow eCol hR_some'
    (hMDS_det f) fun hV_unit ↦ ?_
  by_cases hℓ1 : ℓ = 1
  · clear hV_unit
    subst hℓ1
    refine blockTruncCirculant_one_injective (p * τ) τ V ?_
    refine vecMul_rowBlockTrunc_injective_of_col τ V 0 le_rfl 0 ?_
    have hV00 : V 0 0 = 1 := by
      rw [hV_eq 0 0, show (0 : Fin 1) = ⟨0, hℓ_pos⟩ from rfl, heRow_zero, h0]
    rw [hV00, truncCirculant_diag_one]
    exact vecMulLinear_one_injective (p * τ - τ)
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hrow : ∀ a : Fin ℓ, Function.Injective (rowBlockTrunc τ V a ℓ le_rfl).vecMulLinear := by
      intro a
      by_cases ha0' : a.1 = 0
      · have ha : a = ⟨0, hℓ_pos⟩ := Fin.ext ha0'
        refine vecMul_rowBlockTrunc_injective_of_col τ V a le_rfl ⟨0, hℓ_pos⟩ ?_
        rw [hV_eq, ha, heRow_zero, h0, truncCirculant_diag_one]
        exact vecMulLinear_one_injective (p * τ - τ)
      · have ha_ne : eRow (Sum.inl a) ≠ ⟨0, by omega⟩ := by
          rw [← heRow_zero]
          intro h
          have heq := Sum.inl.inj (eRow.injective h)
          exact ha0' (congrArg Fin.val heq)
        have ha_pos : 1 ≤ (eRow (Sum.inl a)).1 :=
          Nat.one_le_iff_ne_zero.mpr (fun h ↦ ha_ne (Fin.ext h))
        let b₀ : Fin ℓ := ⟨0, by omega⟩
        let b₁ : Fin ℓ := ⟨1, by omega⟩
        have hcol_ne : colIdx b₀ ≠ colIdx b₁ := fun h ↦ by
          have hb := hcolIdx_inj h
          have hv := congrArg Fin.val hb
          simp [b₀, b₁] at hv
        have hgcd_pair := gcd_esip_pair_eq_of_isMDSRingCode hp hτ hr hn H h0 hMDS hdiv
          ha_pos hcol_ne
        rw [← hV_eq a b₀, ← hV_eq a b₁] at hgcd_pair
        exact vecMul_rowBlockTrunc_injective_of_col_pair τ V a le_rfl b₀ b₁
          (truncCirculant_pair_fullRowRank_of_gcd hp hτ _ _ hgcd_pair)
    have hV0 : ∀ b : Fin ℓ, V ⟨0, by omega⟩ b = 1 := fun b ↦ by
      rw [hV_eq, show (⟨0, by omega⟩ : Fin ℓ) = ⟨0, hℓ_pos⟩ from rfl, heRow_zero, h0]
    have hV_div : ∀ a : Fin ℓ, 1 ≤ a.1 → ∀ b₁ b₂ : Fin ℓ,
        (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (V a b₁ + V a b₂) := by
      intro a ha b₁ b₂
      have ha_ne : eRow (Sum.inl a) ≠ ⟨0, by omega⟩ := by
        rw [← heRow_zero]
        intro h
        have heq := Sum.inl.inj (eRow.injective h)
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      have ha_pos : 1 ≤ (eRow (Sum.inl a)).1 :=
        Nat.one_le_iff_ne_zero.mpr (fun h ↦ ha_ne (Fin.ext h))
      rw [hV_eq, hV_eq]
      rcases lt_trichotomy (colIdx b₁) (colIdx b₂) with hlt | heq | hgt
      · exact hdiv (eRow (Sum.inl a)) ha_pos (colIdx b₁) (colIdx b₂) hlt
      · rw [heq, TauCeti.binaryCyclicRing_add_self, map_zero]
        exact dvd_zero _
      · rw [add_comm (H (eRow (Sum.inl a)) (colIdx b₁)) (H (eRow (Sum.inl a)) (colIdx b₂))]
        exact hdiv (eRow (Sum.inl a)) ha_pos (colIdx b₂) (colIdx b₁) hgt
    exact blockTruncCirculant_injective_of_conds hp hτ hℓ2 V hV_unit hrow
      (Or.inr ⟨hV0, hV_div⟩)

/-! ### Remark 4 & Theorem 1: Generalized RDP MDS theorem -/

private lemma isMDSArrayCode_vesipCode_grdp_eq_of_eq {m p r : ℕ} (hm : m = p) :
    TauCeti.IsMDSArrayCode
        (vesipCode m 1 r p
          (Matrix.of fun (i : Fin r) (j : Fin p) ↦
            (TauCeti.binaryCyclicGen m ^ (p - j.1)) ^ i.1))
        (p - 1) ↔
      TauCeti.IsMDSArrayCode (vesipCode p 1 r p (grdpHMatrix p r)) (p - 1) := by
  subst hm
  have hmat :
      (Matrix.of fun (i : Fin r) (j : Fin m) ↦
          (TauCeti.binaryCyclicGen m ^ (m - j.1)) ^ i.1) =
        grdpHMatrix m r := by
    ext i j
    simp [grdpHMatrix_apply]
  rw [hmat]

/-- **Remark 4 & Theorem 1**: for all $p \ge 2$ and $r \ge 2$, if the
shortened IP code $\mathrm{SIP}(p + r - 1, r)$ is a binary $(p + r - 1, p - 1)$ MDS array code,
then the generalized RDP code $\mathrm{RDP}(p + r - 1, r)$ is also a binary
$(p + r - 1, p - 1)$ MDS array code. -/
theorem isMDSArrayCode_genRDPCode_of_shortenedIPCode {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r)
    (hsip : TauCeti.IsMDSArrayCode (shortenedIPCode p r (by omega)) (p - 1)) :
    TauCeti.IsMDSArrayCode (genRDPCode p r (by omega) (by omega)) (p - 1) := by
  let _ : NeZero (p * 1) := ⟨by omega⟩
  let H₁ : Matrix (Fin r) (Fin p) (TauCeti.BinaryCyclicRing (p * 1)) :=
    Matrix.of fun i j ↦ (TauCeti.binaryCyclicGen (p * 1) ^ (p - j.1)) ^ i.1
  have hMDS : IsMDSRingCode (esipCode p 1 r p H₁) (p - 1) :=
    (isMDSRingCode_esip_grdp_iff_shortenedIP (by omega) (by omega)).mpr hsip
  have h0 : ∀ j : Fin p, H₁ ⟨0, by omega⟩ j = 1 := fun j ↦ by
    simp [H₁]
  have haux_pow : ∀ (i : Fin r) (j : Fin p),
      auxToPoly (p * 1) (H₁ i j) = X ^ (((p - j.1) * i.1) % p) := by
    intro i j
    let s : Fin (p * 1) := ⟨((p - j.1) * i.1) % p, by
      rw [mul_one]
      exact Nat.mod_lt _ (by omega)⟩
    have hpow : H₁ i j = TauCeti.binaryCyclicGen (p * 1) ^ s.1 := by
      have hp1 : TauCeti.binaryCyclicGen (p * 1) ^ p = 1 :=
        (congrArg (TauCeti.binaryCyclicGen (p * 1) ^ ·) (mul_one p).symm).trans
          (TauCeti.binaryCyclicGen_pow_self (p * 1))
      simp only [H₁, Matrix.of_apply, ← pow_mul]
      calc
        TauCeti.binaryCyclicGen (p * 1) ^ ((p - j.1) * i.1)
            = TauCeti.binaryCyclicGen (p * 1) ^
                (p * ((p - j.1) * i.1 / p) + ((p - j.1) * i.1 % p)) := by
              rw [Nat.div_add_mod]
        _ = (TauCeti.binaryCyclicGen (p * 1) ^ p) ^ ((p - j.1) * i.1 / p) *
              TauCeti.binaryCyclicGen (p * 1) ^ s.1 := by
              rw [pow_add, pow_mul (TauCeti.binaryCyclicGen (p * 1)) p _]
        _ = TauCeti.binaryCyclicGen (p * 1) ^ s.1 := by
              rw [hp1, one_pow, one_mul]
    rw [hpow, auxToPoly_apply, TauCeti.binaryCyclicRingEquivFin_gen_pow (p * 1) s]
    rw [Finset.sum_eq_single s]
    · simp only [Pi.single_eq_same, ← Polynomial.X_pow_eq_monomial]
      rfl
    · intro k _ hk
      simp [hk.symm]
    · intro hmem
      exact absurd (Finset.mem_univ s) hmem
  have hdiv : ∀ i : Fin r, 1 ≤ i.1 → ∀ j k : Fin p, j < k →
      (X ^ 1 + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * 1) (H₁ i j + H₁ i k) := by
    intro i _ j k _
    rw [map_add, haux_pow i j, haux_pow i k]
    have hX : (X ^ 1 + 1 : (ZMod 2)[X]) = X - C 1 := by
      rw [pow_one, C_1, sub_eq_add_neg, CharTwo.neg_eq]
    rw [hX, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_add, eval_pow, eval_pow, eval_X,
      one_pow, one_pow, CharTwo.add_self_eq_zero]
  have hvesip : TauCeti.IsMDSArrayCode (vesipCode (p * 1) 1 r p H₁) (p - 1) :=
    isMDSArrayCode_vesipCode_of_row_zero_one (by omega) Nat.one_pos hr hp H₁ h0 hMDS hdiv
  have hvesip' : TauCeti.IsMDSArrayCode (vesipCode p 1 r p (grdpHMatrix p r)) (p - 1) :=
    (isMDSArrayCode_vesipCode_grdp_eq_of_eq (mul_one p)).mp hvesip
  rwa [vesipCode_grdp_eq_genRDPCode hp hr] at hvesip'

/-- Prime-parameter specialization of **Theorem 1**: for any prime $p$ and
$r \ge 2$, if $\mathrm{SIP}(p + r - 1, r)$ is MDS, then generalized $\mathrm{RDP}(p + r - 1, r)$
is MDS. -/
theorem isMDSArrayCode_genRDPCode_of_shortenedIPCode_of_prime {p r : ℕ}
    (hp : Nat.Prime p) (hr : 2 ≤ r)
    (hsip : TauCeti.IsMDSArrayCode (shortenedIPCode p r hp.pos) (p - 1)) :
    TauCeti.IsMDSArrayCode (genRDPCode p r hp.pos (by omega)) (p - 1) :=
  isMDSArrayCode_genRDPCode_of_shortenedIPCode hp.two_le hr hsip

/-! ### Theorem 4: V-ESIP MDS conditions with $[H_I \mid I_r]$ form -/

/-- **Theorem 4**: when the last column of $H$ is
$(1, 0, \dots, 0)^{\mathrm{T}}$ (so the rightmost $r$ columns of $H' = [H \mid \widehat{I}_r]$
form $I_r$), V-ESIP$(n, r, m = p\tau, H')$ ($n \ge 2$) is a binary $(n + r - 1, n - 1)$ MDS array
code if:
1) ESIP$(n, r, m, H')$ is MDS over $\mathbb{R}_{p,\tau}$, and
2) $\gcd(h_{i,j}, x^{p\tau} + 1) = x^\tau + 1$ for all $0 \le i < r$ and $0 \le j < n - 1$. -/
theorem isMDSArrayCode_vesipCode_of_last_col_unit {p τ r n : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) (hn : 2 ≤ n)
    (H : Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)))
    (hlast : ∀ i : Fin r, H i ⟨n - 1, by omega⟩ = if i.1 = 0 then 1 else 0)
    (hMDS : IsMDSRingCode (esipCode p τ r n H) (n - 1))
    (hgcd : ∀ i : Fin r, ∀ j : Fin n, j.1 < n - 1 →
      gcd (@auxToPoly (p * τ) ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩ (H i j)) (X ^ (p * τ) + 1) =
        X ^ τ + 1) :
    TauCeti.IsMDSArrayCode (vesipCode (p * τ) τ r n H) (n - 1) := by
  let _ : NeZero (p * τ) := ⟨Nat.mul_ne_zero hp.ne' hτ.ne'⟩
  have hrN : r ≤ n + r - 1 := by omega
  have hsubN : n + r - 1 - r = n - 1 := by omega
  rw [vesipCode_def, ← hsubN, isMDSArrayCode_blockTruncCirculant_iff hrN]
  have hMDS_det : ∀ f : Fin r ↪ Fin (n + r - 1),
      IsUnit (((esipMatrix H).map (modBaseRingHom p τ)).submatrix id f).det := by
    have hmds' := hMDS
    rw [← hsubN, esipCode_def, isMDSRingCode_ringCheckedCode_iff_isUnit_det hp hτ hrN] at hmds'
    exact hmds'
  intro f
  let colBasisRow : Fin (n + r - 1) → Option (Fin r) := fun j ↦
    if hj : j.1 < n - 1 then none else some ⟨j.1 - (n - 1), by omega⟩
  have hcol_inj : ∀ j₁ j₂ i₀, colBasisRow j₁ = some i₀ → colBasisRow j₂ = some i₀ → j₁ = j₂ := by
    intro j₁ j₂ i₀ h1 h2
    by_cases hj1 : j₁.1 < n - 1 <;> by_cases hj2 : j₂.1 < n - 1 <;>
      simp only [colBasisRow, hj1, hj2, ↓reduceDIte, Option.some.injEq] at h1 h2
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd h2 (by simp)
    · have hv := congrArg Fin.val (h1.trans h2.symm)
      dsimp only at hv
      exact Fin.ext (by omega)
  have hbasis_esip : ∀ j i₀, colBasisRow j = some i₀ → ∀ i : Fin r,
      esipMatrix H i j = if i = i₀ then 1 else 0 := by
    intro j i₀ hj i
    by_cases hjn : j.1 < n - 1
    · simp only [colBasisRow, hjn, ↓reduceDIte] at hj
      exact absurd hj (by simp)
    · simp only [colBasisRow, hjn, ↓reduceDIte, Option.some.injEq] at hj
      by_cases hj_lt : j.1 < n
      · have hj_eq : j.1 = n - 1 := by omega
        have hcol_eq : (⟨j.1, hj_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hj_eq
        rw [esipMatrix_def, appendTailIdentity_apply_left _ _ hj_lt, hcol_eq, hlast i]
        have hi0 : i₀.1 = 0 := by
          rw [← hj]
          dsimp only
          omega
        have heq : i.1 = 0 ↔ i = i₀ := by
          rw [← hi0, Fin.ext_iff]
        simp [heq]
      · rw [esipMatrix_def, appendTailIdentity_apply_right _ _ hj_lt]
        have hi0 : i₀.1 = j.1 - n + 1 := by
          rw [← hj]
          dsimp only
          omega
        have heq : (i.1 = j.1 - n + 1) ↔ i = i₀ := by
          rw [← hi0, Fin.ext_iff]
        simp [heq]
  obtain ⟨ℓ, hℓ, eRow, eCol, hL_none, hR_some⟩ :=
    exists_blockLowerTriangular_equiv colBasisRow hcol_inj f
  let colIdx : Fin ℓ → Fin n := fun b ↦
    ⟨(f (eCol (Sum.inl b))).1, by
      have hnone := hL_none b
      dsimp only [colBasisRow] at hnone
      split_ifs at hnone with hlt
      · omega
      · simp at hnone⟩
  have hcolIdx_lt : ∀ b : Fin ℓ, (colIdx b).1 < n - 1 := fun b ↦ by
    have hnone := hL_none b
    dsimp only [colBasisRow] at hnone
    split_ifs at hnone with hlt
    · exact hlt
    · simp at hnone
  let V : Matrix (Fin ℓ) (Fin ℓ) (TauCeti.BinaryCyclicRing (p * τ)) :=
    Matrix.of fun a b ↦ ((esipMatrix H).submatrix id f) (eRow (Sum.inl a)) (eCol (Sum.inl b))
  have hV_eq : ∀ a b : Fin ℓ, V a b = H (eRow (Sum.inl a)) (colIdx b) := fun a b ↦ by
    have hlt : (f (eCol (Sum.inl b))).1 < n := by
      have := hcolIdx_lt b
      dsimp only [colIdx] at this
      omega
    simp only [V, Matrix.of_apply, Matrix.submatrix_apply, id_eq, esipMatrix_def,
      appendTailIdentity_apply_left _ _ hlt]
    rfl
  refine esip_submatrix_blockReduce H colBasisRow hbasis_esip f eRow eCol hR_some
    (hMDS_det f) fun hV_unit ↦ ?_
  rcases Nat.lt_trichotomy ℓ 1 with hℓ0 | hℓ1 | hℓ2
  · clear hV_unit
    have hℓz : ℓ = 0 := by omega
    subst hℓz
    intro x y _
    ext ⟨i, _⟩
    exact i.elim0
  · clear hV_unit
    subst hℓ1
    refine blockTruncCirculant_one_injective (p * τ) τ V ?_
    refine vecMul_rowBlockTrunc_injective_of_col τ V 0 le_rfl 0 ?_
    rw [hV_eq 0 0]
    exact truncCirculant_fullRowRank_of_gcd hp hτ _ (hgcd _ (colIdx 0) (hcolIdx_lt 0))
  · have hℓ_ge : 2 ≤ ℓ := hℓ2
    have hrow : ∀ a : Fin ℓ, Function.Injective (rowBlockTrunc τ V a ℓ le_rfl).vecMulLinear := by
      intro a
      refine vecMul_rowBlockTrunc_injective_of_col τ V a le_rfl ⟨0, by omega⟩ ?_
      rw [hV_eq]
      exact truncCirculant_fullRowRank_of_gcd hp hτ _
        (hgcd _ (colIdx ⟨0, by omega⟩) (hcolIdx_lt ⟨0, by omega⟩))
    have hdiv_V : ∀ a b : Fin ℓ,
        (X ^ τ + 1 : (ZMod 2)[X]) ∣ auxToPoly (p * τ) (V a b) := by
      intro a b
      rw [hV_eq, ← hgcd (eRow (Sum.inl a)) (colIdx b) (hcolIdx_lt b)]
      exact GCDMonoid.gcd_dvd_left _ _
    exact blockTruncCirculant_injective_of_conds hp hτ hℓ_ge V hV_unit hrow (Or.inl hdiv_V)

end Papers.arxiv_2310_08271
