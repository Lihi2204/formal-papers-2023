module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v2), https://arxiv.org/abs/2310.08271v2, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08271.Defs
public import Papers.arxiv_2310_08271.MinIrredFactors

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2310_08271.MDSConditions

/-!
# Construction 1 (`cons:1`): Cauchy-Matrix V-ESIP MDS Array Codes and Tail-Identity Minor Reduction

This module formalizes Construction 1 (`\label{cons:1}`, `main_arxiv.tex:856-874`) of Yu, Han,
Yuan, and Zhang (`arXiv:2310.08271v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with the shared block-lower-triangular minor reduction for
`[H | \widehat{I}_r]` (`appendTailIdentity H`) used in both `r = 3` V-ESIP and Construction 3:

* `isUnit_det_appendTailIdentity_submatrix`: reduces invertibility of any $r \times r$ column minor
  of `appendTailIdentity H` over a commutative ring `R` to order-preserving square minors of `H`
  whose first chosen row is row `0`.
* `cauchyInvLift`, `cauchyESIPMatrixWith`, `cauchyESIPMatrix`: lifts inverses in
  $\mathbb{R}_{p,\tau}$ back to $\mathbb{R} = \mathbb{F}_2[x]/\langle x^{p\tau} + 1\rangle$ and
  constructs the Cauchy parity-check matrix $H$ with last column $(1, 0, \dots, 0)^{\mathrm{T}}$.
* `isMDSRingCode_cauchyESIP`, `isMDSArrayCode_vesipCode_cauchy` (and `_of_witness` variants):
  proves that `V-ESIP(n, r ≥ 2, m = pτ, [H_I | I_r])` is a binary `(n + r - 1, n - 1)` MDS
  array code whenever $a_0, \dots, a_{r-1}$ and $b_0, \dots, b_{n-2}$ have degree $< \lambda$ and
  are pairwise distinct between the two sets.

## Main declarations

* `Papers.arxiv_2310_08271.isUnit_det_appendTailIdentity_submatrix`
* `Papers.arxiv_2310_08271.cauchyInvLift`,
  `Papers.arxiv_2310_08271.cauchyESIPMatrixWith`,
  `Papers.arxiv_2310_08271.cauchyESIPMatrix`
* `Papers.arxiv_2310_08271.isMDSRingCode_cauchyESIP_of_witness`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_vesipCode_cauchy_of_witness`,
  `Papers.arxiv_2310_08271.isMDSRingCode_cauchyESIP`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_vesipCode_cauchy`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v2`, lines 854–874):
  `\label{cons:1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Polynomial
open scoped Matrix

/-! ### Shared block-reduction helper for `[H | \widehat{I}_r]` (`appendTailIdentity`) -/

private lemma isUnit_det_of_blockLowerTriangular_aux {R : Type*} [CommRing R] {r ℓ : ℕ}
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
    ext i j; simp [σ]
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

/-- Every $r \times r$ column minor of `[H | \widehat{I}_r]` (`appendTailIdentity H`) is a unit in
a commutative ring `R` whenever every order-preserving $\ell \times \ell$ submatrix of `H`
(`1 ≤ ℓ ≤ r`) whose top chosen row is row `0` has unit determinant. -/
theorem isUnit_det_appendTailIdentity_submatrix {R : Type*} [CommRing R] {r n : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) (H : Matrix (Fin r) (Fin n) R)
    (hminor : ∀ (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ), ℓ ≤ r →
      ∀ (rowEmb : Fin ℓ ↪o Fin r) (colEmb : Fin ℓ ↪ Fin n),
        rowEmb ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ1⟩ =
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩ →
          IsUnit (Matrix.of fun a b ↦ H (rowEmb a) (colEmb b)).det)
    (f : Fin r ↪ Fin (n + r - 1)) :
    IsUnit ((appendTailIdentity H).submatrix id f).det := by
  classical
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
      dsimp only at hv; exact Fin.ext (by omega)
  let S_L : Finset (Fin r) := Finset.univ.filter fun t ↦ (colTailRow (f t)).isNone
  let S_R : Finset (Fin r) := Finset.univ.filter fun t ↦ (colTailRow (f t)).isSome
  let ℓ : ℕ := S_L.card
  have hdisj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]; intro t htL htR; rw [Finset.mem_filter] at htL htR
    cases hopt : colTailRow (f t) <;> simp [hopt] at htL htR
  have hunion : S_L ∪ S_R = Finset.univ := by
    ext t; dsimp only [S_L, S_R]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases colTailRow (f t) <;> simp
  have hℓ_le : ℓ ≤ r := (Finset.card_le_univ S_L).trans_eq (Fintype.card_fin r)
  have hSR_card : S_R.card = r - ℓ := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    have hL : S_L.card = ℓ := rfl; omega
  let eLCol : Fin ℓ ≃ S_L := (S_L.equivFinOfCardEq rfl).symm
  let eRCol : Fin (r - ℓ) ≃ S_R := (S_R.equivFinOfCardEq hSR_card).symm
  let toCol : Fin ℓ ⊕ Fin (r - ℓ) → Fin r :=
    Sum.elim (fun b ↦ (eLCol b).1) (fun s ↦ (eRCol s).1)
  have htoCol_inj : Function.Injective toCol := by
    rintro (b₁ | s₁) (b₂ | s₂) h
    · exact congrArg Sum.inl (eLCol.injective (Subtype.ext h))
    · have h' : (eLCol b₁).1 = (eRCol s₂).1 := h
      exfalso; exact (Finset.disjoint_left.mp hdisj) (eLCol b₁).2 (h' ▸ (eRCol s₂).2)
    · have h' : (eRCol s₁).1 = (eLCol b₂).1 := h
      exfalso; exact (Finset.disjoint_left.mp hdisj) (h' ▸ (eLCol b₂).2) (eRCol s₁).2
    · exact congrArg Sum.inr (eRCol.injective (Subtype.ext h))
  let eCol : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r :=
    Equiv.ofBijective toCol ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoCol_inj, by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega⟩)
  let rightRow : Fin (r - ℓ) → Fin r := fun s ↦
    (colTailRow (f (eRCol s).1)).get (Finset.mem_filter.mp (eRCol s).2).2
  have hrightRow_eq : ∀ s : Fin (r - ℓ),
      colTailRow (f (eCol (Sum.inr s))) = some (rightRow s) := fun s ↦
    (Option.some_get (Finset.mem_filter.mp (eRCol s).2).2).symm
  have hrightRow_inj : Function.Injective rightRow := fun s₁ s₂ hs ↦ by
    have h1 := hrightRow_eq s₁; have h2 := hrightRow_eq s₂; rw [hs] at h1
    exact eRCol.injective (Subtype.ext (f.injective (hcol_inj _ _ _ h1 h2)))
  let R_rows : Finset (Fin r) := Finset.univ.image rightRow
  have hR_rows_card : R_rows.card = r - ℓ := by
    rw [Finset.card_image_of_injective _ hrightRow_inj, Finset.card_univ, Fintype.card_fin]
  let L_rows : Finset (Fin r) := Finset.univ \ R_rows
  have hL_rows_card : L_rows.card = ℓ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR_rows_card]
    omega
  have h0_mem : (⟨0, hr⟩ : Fin r) ∈ L_rows := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
      L_rows, R_rows]
    intro s hs
    have hsome := hrightRow_eq s
    rw [hs] at hsome
    by_cases hjn : (f (eCol (Sum.inr s))).1 < n
    · simp [colTailRow, hjn] at hsome
    · simp only [colTailRow, hjn, ↓reduceDIte, Option.some.injEq] at hsome
      have hv := congrArg Fin.val hsome; dsimp only at hv; omega
  have hℓ_pos : 1 ≤ ℓ := by
    rw [← hL_rows_card, Finset.one_le_card]; exact ⟨⟨0, hr⟩, h0_mem⟩
  let rowEmb : Fin ℓ ↪o Fin r := L_rows.orderEmbOfFin hL_rows_card
  have hrowEmb_zero : rowEmb ⟨0, hℓ_pos⟩ = ⟨0, hr⟩ := by
    have hmem : (⟨0, hr⟩ : Fin r) ∈ Set.range rowEmb := by
      rw [Finset.range_orderEmbOfFin]; exact h0_mem
    obtain ⟨a₀, ha₀⟩ := hmem
    have h0a : (⟨0, hℓ_pos⟩ : Fin ℓ) ≤ a₀ := Fin.mk_le_mk.mpr (Nat.zero_le a₀.1)
    have hr0 : (⟨0, hr⟩ : Fin r) ≤ rowEmb ⟨0, hℓ_pos⟩ :=
      Fin.mk_le_mk.mpr (Nat.zero_le (rowEmb ⟨0, hℓ_pos⟩).1)
    exact le_antisymm ((rowEmb.monotone h0a).trans_eq ha₀) hr0
  let eLRow : Fin ℓ ≃ L_rows := (L_rows.orderIsoOfFin hL_rows_card).toEquiv
  let toRow : Fin ℓ ⊕ Fin (r - ℓ) → Fin r := Sum.elim (fun a ↦ (eLRow a).1) rightRow
  have htoRow_inj : Function.Injective toRow := by
    rintro (a₁ | s₁) (a₂ | s₂) h
    · exact congrArg Sum.inl (eLRow.injective (Subtype.ext h))
    · have h' : (eLRow a₁).1 = rightRow s₂ := h
      exfalso; exact (Finset.mem_sdiff.mp (eLRow a₁).2).2
        (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s₂))
    · have h' : (eLRow a₂).1 = rightRow s₁ := h.symm
      exfalso; exact (Finset.mem_sdiff.mp (eLRow a₂).2).2
        (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s₁))
    · exact congrArg Sum.inr (hrightRow_inj h)
  let eRow : Fin ℓ ⊕ Fin (r - ℓ) ≃ Fin r :=
    Equiv.ofBijective toRow ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoRow_inj, by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega⟩)
  have hbasis : ∀ j i₀, colTailRow j = some i₀ → ∀ i : Fin r,
      appendTailIdentity H i j = if i = i₀ then 1 else 0 := by
    intro j i₀ hj i
    by_cases hjn : j.1 < n
    · simp [colTailRow, hjn] at hj
    · simp only [colTailRow, hjn, ↓reduceDIte, Option.some.injEq] at hj
      rw [appendTailIdentity_apply_right _ _ hjn]
      have heq : (i.1 = j.1 - n + 1) ↔ i = i₀ := by rw [← hj]; simp [Fin.ext_iff]
      simp [heq]
  have hUR : ∀ (a : Fin ℓ) (s : Fin (r - ℓ)),
      ((appendTailIdentity H).submatrix id f) (eRow (Sum.inl a)) (eCol (Sum.inr s)) = 0 :=
    fun a s ↦ by
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hbasis _ _ (hrightRow_eq s)]
    have hne : eRow (Sum.inl a) ≠ rightRow s := fun h ↦ by
      have h' := eRow.injective (h.trans (show rightRow s = eRow (Sum.inr s) from rfl))
      cases h'
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hLR : ∀ (t s : Fin (r - ℓ)),
      ((appendTailIdentity H).submatrix id f) (eRow (Sum.inr t)) (eCol (Sum.inr s)) =
        if t = s then 1 else 0 := fun t s ↦ by
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hbasis _ _ (hrightRow_eq s)]
    have heq : eRow (Sum.inr t) = rightRow s ↔ t = s :=
      ⟨fun h ↦ hrightRow_inj h, fun h ↦ by subst h; rfl⟩
    simp [heq]
  rw [isUnit_det_of_blockLowerTriangular_aux _ eRow eCol hUR hLR]
  let colEmbFun : Fin ℓ → Fin n := fun b ↦
    ⟨(f (eCol (Sum.inl b))).1, by
      have hnone := (Finset.mem_filter.mp (eLCol b).2).2
      dsimp only [colTailRow] at hnone
      split_ifs at hnone with hlt
      · exact hlt
      · simp at hnone⟩
  let colEmb : Fin ℓ ↪ Fin n := ⟨colEmbFun, fun b₁ b₂ h ↦ by
    have hv := congrArg Fin.val h
    exact Sum.inl.inj (eCol.injective (f.injective (Fin.ext hv)))⟩
  have hmat_eq :
      (Matrix.of fun a b ↦
        ((appendTailIdentity H).submatrix id f) (eRow (Sum.inl a)) (eCol (Sum.inl b))) =
        Matrix.of fun a b ↦ H (rowEmb a) (colEmb b) := by
    ext a b
    have hlt : (f (eCol (Sum.inl b))).1 < n := (colEmb b).2
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq,
      appendTailIdentity_apply_left _ _ hlt]
    rfl
  rw [hmat_eq]
  exact hminor ℓ hℓ_pos hℓ_le rowEmb colEmb hrowEmb_zero

/-! ### Construction 1: Cauchy-matrix V-ESIP MDS array codes -/

/-- Canonical ring-inverse lift from $\mathbb{R}$ to $\mathbb{R}$ via $\mathbb{R}_{p,\tau}$:
lifts `Ring.inverse (modBaseRingHom p τ x)` back to a representative in
`TauCeti.BinaryCyclicRing (p * τ)`. -/
noncomputable def cauchyInvLift (p τ : ℕ) (x : TauCeti.BinaryCyclicRing (p * τ)) :
    TauCeti.BinaryCyclicRing (p * τ) :=
  Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
    (Classical.choose (Ideal.Quotient.mk_surjective (Ring.inverse (modBaseRingHom p τ x))))

/-- Defining formula for `cauchyInvLift`. -/
theorem cauchyInvLift_def (p τ : ℕ) (x : TauCeti.BinaryCyclicRing (p * τ)) :
    cauchyInvLift p τ x =
      Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X]))
        (Classical.choose (Ideal.Quotient.mk_surjective (Ring.inverse (modBaseRingHom p τ x)))) :=
  by rfl

@[simp]
theorem modBaseRingHom_cauchyInvLift (p τ : ℕ) (x : TauCeti.BinaryCyclicRing (p * τ)) :
    modBaseRingHom p τ (cauchyInvLift p τ x) = Ring.inverse (modBaseRingHom p τ x) := by
  rw [cauchyInvLift_def, modBaseRingHom_mk, basePolyMk_def]
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective _)

theorem modBaseRingHom_cauchyInvLift_mul {p τ : ℕ} {x : TauCeti.BinaryCyclicRing (p * τ)}
    (hx : IsUnit (modBaseRingHom p τ x)) :
    modBaseRingHom p τ (cauchyInvLift p τ x * x) = 1 := by
  rw [map_mul, modBaseRingHom_cauchyInvLift]
  exact Ring.inverse_mul_cancel _ hx

/-- General Cauchy-type $r \times n$ parity-check matrix $H$ over $\mathbb{R}$
built from a supplied witness family `g : Fin r → Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ)`
and tail column `(1, 0, ..., 0)^T` so `esipMatrix H = [H_I | I_r]`. -/
noncomputable def cauchyESIPMatrixWith (p τ r n : ℕ)
    (g : Fin r → Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ)) :
    Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)) :=
  Matrix.of fun i j ↦
    if hj : j.1 < n - 1 then
      Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X])) (X ^ τ + 1) *
        g i ⟨j.1, hj⟩
    else if i.1 = 0 then 1 else 0

@[simp, grind =]
theorem cauchyESIPMatrixWith_apply_left (p τ r n : ℕ)
    (g : Fin r → Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ))
    (i : Fin r) {j : Fin n} (hj : j.1 < n - 1) :
    cauchyESIPMatrixWith p τ r n g i j =
      Ideal.Quotient.mk (Ideal.span ({X ^ (p * τ) + 1} : Set (ZMod 2)[X])) (X ^ τ + 1) *
        g i ⟨j.1, hj⟩ := by
  simp [cauchyESIPMatrixWith, hj]

@[simp, grind =]
theorem cauchyESIPMatrixWith_apply_last (p τ r n : ℕ)
    (g : Fin r → Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ))
    (i : Fin r) {j : Fin n} (hj : ¬ j.1 < n - 1) :
    cauchyESIPMatrixWith p τ r n g i j = if i.1 = 0 then 1 else 0 := by
  simp [cauchyESIPMatrixWith, hj]

/-- Canonical $r \times n$ matrix $H$ for **Construction 1** constructed from
`a : Fin r → R` and `b : Fin (n - 1) → R` using `cauchyInvLift p τ (a i + b j)`. -/
noncomputable def cauchyESIPMatrix (p τ r n : ℕ)
    (a : Fin r → TauCeti.BinaryCyclicRing (p * τ))
    (b : Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ)) :
    Matrix (Fin r) (Fin n) (TauCeti.BinaryCyclicRing (p * τ)) :=
  cauchyESIPMatrixWith p τ r n fun i j ↦ cauchyInvLift p τ (a i + b j)

/-- Defining formula for `cauchyESIPMatrix`. -/
theorem cauchyESIPMatrix_def (p τ r n : ℕ)
    (a : Fin r → TauCeti.BinaryCyclicRing (p * τ))
    (b : Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ)) :
    cauchyESIPMatrix p τ r n a b =
      cauchyESIPMatrixWith p τ r n fun i j ↦ cauchyInvLift p τ (a i + b j) := by rfl

private theorem isUnit_modBaseRingHom_add_of_degree_lt {p s : ℕ} (hp : 0 < p)
    {u v : TauCeti.BinaryCyclicRing (p * 2 ^ s)} (hne : u ≠ v)
    (hu : (@auxToPoly (p * 2 ^ s)
        ⟨Nat.mul_ne_zero hp.ne' (Nat.two_pow_pos s).ne'⟩ u).degree <
      (minIrredDeg p : WithBot ℕ))
    (hv : (@auxToPoly (p * 2 ^ s)
        ⟨Nat.mul_ne_zero hp.ne' (Nat.two_pow_pos s).ne'⟩ v).degree <
      (minIrredDeg p : WithBot ℕ)) :
    IsUnit (modBaseRingHom p (2 ^ s) (u + v)) := by
  let _ : NeZero (p * 2 ^ s) := ⟨Nat.mul_ne_zero hp.ne' (Nat.two_pow_pos s).ne'⟩
  rw [modBaseRingHom_eq_mk_auxToPoly, map_add]
  have hnz : auxToPoly (p * 2 ^ s) u + auxToPoly (p * 2 ^ s) v ≠ 0 := by
    intro h0
    have heq : auxToPoly (p * 2 ^ s) u = auxToPoly (p * 2 ^ s) v :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, CharTwo.neg_eq] using h0)
    exact hne (auxToPoly_injective (p * 2 ^ s) heq)
  exact isUnit_basePolyMk_of_degree_lt_minIrredDeg hnz
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt hu hv))

/-- Witness-form **Construction 1** over $\mathbb{R}_{p,\tau}$: for any
witnesses `g i j` inverting `a i + b j` modulo $f_{p,\tau}(x)$, the Cauchy ESIP code is MDS over
$\mathbb{R}_{p,\tau}$. -/
theorem isMDSRingCode_cauchyESIP_of_witness {p τ s r n : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (a : Fin r → TauCeti.BinaryCyclicRing (p * τ))
    (b : Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ))
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_deg : ∀ i, (@auxToPoly (p * τ)
        ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩ (a i)).degree <
      (minIrredDeg p : WithBot ℕ))
    (hb_deg : ∀ j, (@auxToPoly (p * τ)
        ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩ (b j)).degree <
      (minIrredDeg p : WithBot ℕ))
    (g : Fin r → Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ))
    (hg : ∀ i j, modBaseRingHom p τ (g i j * (a i + b j)) = 1) :
    IsMDSRingCode (esipCode p τ r n (cauchyESIPMatrixWith p τ r n g)) (n - 1) := by
  subst hτ
  have hτ_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hsub : n + r - 1 - r = n - 1 := by omega
  rw [esipCode_def, ← hsub,
    isMDSRingCode_ringCheckedCode_iff_isUnit_det (by omega) hτ_pos (by omega)]
  intro f
  let e : Fin ((n - 1) + r) ≃ Fin (n + r - 1) := finCongr (by omega)
  let M : Matrix (Fin r) (Fin ((n - 1) + r)) (BasePolyRing p (2 ^ s)) :=
    ((esipMatrix (cauchyESIPMatrixWith p (2 ^ s) r n g)).map (modBaseRingHom p (2 ^ s))).submatrix
      id e
  let colRow : Fin ((n - 1) + r) → Option (Fin r) := fun j ↦
    if hj : j.1 < n - 1 then none else some ⟨j.1 - (n - 1), by omega⟩
  have hcol_none : ∀ j : Fin ((n - 1) + r), j.1 < n - 1 ↔ (colRow j).isNone = true := fun j ↦ by
    dsimp only [colRow]; split_ifs <;> simp [*]
  have hcol_inj : ∀ j₁ j₂ i₀, colRow j₁ = some i₀ → colRow j₂ = some i₀ → j₁ = j₂ := by
    intro j₁ j₂ i₀ h1 h2
    by_cases hj1 : j₁.1 < n - 1 <;> by_cases hj2 : j₂.1 < n - 1 <;>
      simp only [colRow, hj1, hj2, ↓reduceDIte, Option.some.injEq] at h1 h2
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact absurd h2 (by simp)
    · have hv := congrArg Fin.val (h1.trans h2.symm); dsimp only at hv; exact Fin.ext (by omega)
  have hbasis : ∀ j i₀, colRow j = some i₀ → ∀ i : Fin r, M i j = if i = i₀ then 1 else 0 := by
    intro j i₀ hj i
    by_cases hj_left : j.1 < n - 1
    · simp [colRow, hj_left] at hj
    · simp only [colRow, hj_left, ↓reduceDIte, Option.some.injEq] at hj
      dsimp only [M, Matrix.submatrix_apply, id_eq, Matrix.map_apply]
      have hej : (e j).1 = j.1 := rfl
      by_cases hjn : j.1 < n
      · have hj_eq : j.1 = n - 1 := by omega
        have hi0 : i₀.1 = 0 := by rw [← hj]; dsimp only; omega
        rw [esipMatrix_def, appendTailIdentity_apply_left _ _ (by rw [hej]; exact hjn),
          cauchyESIPMatrixWith_apply_last (hj := by rw [hej, hj_eq]; omega)]
        have heq : i.1 = 0 ↔ i = i₀ := by rw [← hi0, Fin.ext_iff]
        simp [heq]
      · have hi0 : i₀.1 = j.1 - n + 1 := by rw [← hj]; dsimp only; omega
        rw [esipMatrix_def, appendTailIdentity_apply_right _ _ (by rw [hej]; exact hjn)]
        have heq : (i.1 = (e j).1 - n + 1) ↔ i = i₀ := by rw [hej, ← hi0, Fin.ext_iff]
        simp [heq]
  have hminor : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r →
      ∀ (rowEmb : Fin ℓ ↪ Fin r) (colEmb : Fin ℓ ↪ Fin (n - 1)),
        IsUnit (Matrix.of fun u v ↦ M (rowEmb u) ⟨(colEmb v).1, by omega⟩).det := by
    intro ℓ _ _ rowEmb colEmb
    let c : BasePolyRing p (2 ^ s) := basePolyMk p (2 ^ s) (X ^ (2 ^ s) + 1)
    let C : Matrix (Fin ℓ) (Fin ℓ) (BasePolyRing p (2 ^ s)) :=
      cauchyRingMatrix fun u v ↦ modBaseRingHom p (2 ^ s) (g (rowEmb u) (colEmb v))
    have hmat_eq :
        (Matrix.of fun u v ↦ M (rowEmb u) ⟨(colEmb v).1, by omega⟩) = c • C := by
      ext u v
      have hcolv : (colEmb v).1 < n - 1 := (colEmb v).2
      have hlt1 : (e ⟨(colEmb v).1, by omega⟩).1 < n := by
        change (colEmb v).1 < n; omega
      have hlt2 : (e ⟨(colEmb v).1, by omega⟩).1 < n - 1 := by
        change (colEmb v).1 < n - 1; exact hcolv
      simp only [Matrix.of_apply, M, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        esipMatrix_def, appendTailIdentity_apply_left _ _ hlt1, Matrix.smul_apply, smul_eq_mul, C,
        cauchyRingMatrix_apply]
      rw [cauchyESIPMatrixWith_apply_left _ _ _ _ _ _ hlt2, map_mul, modBaseRingHom_mk]
      rfl
    rw [hmat_eq, Matrix.det_smul, Fintype.card_fin]
    refine IsUnit.mul ((isUnit_basePolyMk_X_pow_add_one hp_odd (2 ^ s)).pow ℓ) ?_
    refine isUnit_det_cauchyRingMatrix
      (fun u ↦ modBaseRingHom p (2 ^ s) (a (rowEmb u)))
      (fun v ↦ modBaseRingHom p (2 ^ s) (b (colEmb v)))
      (fun u v ↦ modBaseRingHom p (2 ^ s) (g (rowEmb u) (colEmb v)))
      (fun u v ↦ by rw [← map_add, ← map_mul]; exact hg (rowEmb u) (colEmb v))
      (fun u₁ u₂ hu ↦ ?_)
      (fun v₁ v₂ hv ↦ ?_)
    · rw [sub_eq_add_neg, basePolyRing_neg_eq, ← map_add]
      exact isUnit_modBaseRingHom_add_of_degree_lt (by omega)
        (fun h ↦ hu.ne (rowEmb.injective (ha_inj h)))
        (ha_deg (rowEmb u₁)) (ha_deg (rowEmb u₂))
    · rw [sub_eq_add_neg, basePolyRing_neg_eq, ← map_add]
      exact isUnit_modBaseRingHom_add_of_degree_lt (by omega)
        (fun h ↦ hv.ne (colEmb.injective (hb_inj h)))
        (hb_deg (colEmb v₁)) (hb_deg (colEmb v₂))
  have hf_eq : ((esipMatrix (cauchyESIPMatrixWith p (2 ^ s) r n g)).map
      (modBaseRingHom p (2 ^ s))).submatrix id f =
      M.submatrix id (f.trans e.symm.toEmbedding) := by
    ext i t
    simp [M]
  rw [hf_eq]
  exact isUnit_det_appendIdentity_submatrix M colRow hcol_none hcol_inj hbasis hminor
    (f.trans e.symm.toEmbedding)

/-- Witness-form **Construction 1**: `V-ESIP(n, r ≥ 2, m = pτ, [H_I | I_r])`
is a binary `(n + r - 1, n - 1)` MDS array code. -/
theorem isMDSArrayCode_vesipCode_cauchy_of_witness {p τ s r n : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (a : Fin r → TauCeti.BinaryCyclicRing (p * τ))
    (b : Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ))
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_deg : ∀ i, (@auxToPoly (p * τ)
        ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩ (a i)).degree <
      (minIrredDeg p : WithBot ℕ))
    (hb_deg : ∀ j, (@auxToPoly (p * τ)
        ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩ (b j)).degree <
      (minIrredDeg p : WithBot ℕ))
    (g : Fin r → Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ))
    (hg : ∀ i j, modBaseRingHom p τ (g i j * (a i + b j)) = 1) :
    TauCeti.IsMDSArrayCode (vesipCode (p * τ) τ r n (cauchyESIPMatrixWith p τ r n g)) (n - 1) := by
  have hτ_pos : 0 < τ := by rw [hτ]; exact Nat.two_pow_pos s
  refine isMDSArrayCode_vesipCode_of_last_col_unit (by omega) hτ_pos hn _ ?_ ?_ ?_
  · intro i
    rw [cauchyESIPMatrixWith_apply_last (hj := by dsimp only; omega)]
  · exact isMDSRingCode_cauchyESIP_of_witness hp1 hp_odd hτ hr hn a b ha_inj hb_inj
      ha_deg hb_deg g hg
  · intro i j hj
    rw [cauchyESIPMatrixWith_apply_left (hj := hj)]
    refine gcd_auxToPoly_mul_shift_eq_of_isUnit hp_odd hτ_pos ?_
    have hmul : modBaseRingHom p τ (g i ⟨j.1, hj⟩) * modBaseRingHom p τ (a i + b ⟨j.1, hj⟩) = 1 :=
      by rw [← map_mul]; exact hg i ⟨j.1, hj⟩
    exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

/-- **Construction 1** over $\mathbb{R}_{p,\tau}$: `ESIP(n, r ≥ 2, m = pτ,
[H_I | I_r])` with canonical inverse lifts `cauchyInvLift` is an `(n + r - 1, n - 1)` MDS code
over $\mathbb{R}_{p,\tau}$. -/
theorem isMDSRingCode_cauchyESIP {p τ s r n : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (a : Fin r → TauCeti.BinaryCyclicRing (p * τ))
    (b : Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ))
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_deg : ∀ i, (@auxToPoly (p * τ)
        ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩ (a i)).degree <
      (minIrredDeg p : WithBot ℕ))
    (hb_deg : ∀ j, (@auxToPoly (p * τ)
        ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩ (b j)).degree <
      (minIrredDeg p : WithBot ℕ))
    (hab_ne : ∀ i j, a i ≠ b j) :
    IsMDSRingCode (esipCode p τ r n (cauchyESIPMatrix p τ r n a b)) (n - 1) := by
  subst hτ
  refine isMDSRingCode_cauchyESIP_of_witness hp1 hp_odd rfl hr hn a b ha_inj hb_inj
    ha_deg hb_deg _ fun i j ↦ modBaseRingHom_cauchyInvLift_mul ?_
  exact isUnit_modBaseRingHom_add_of_degree_lt (by omega) (hab_ne i j) (ha_deg i) (hb_deg j)

/-- **Construction 1** (`\label{cons:1}`, `main_arxiv.tex:856-874`): if $\{a_0, \dots, a_{r-1}\}$
and $\{b_0, \dots, b_{n-2}\}$ are sets of elements of $\mathbb{R}$ of degree $< \lambda$ with
$a_i \ne b_j$ for all $i, j$, then `V-ESIP(n, r ≥ 2, m = pτ, [H_I | I_r])` is a binary
`(n + r - 1, n - 1)` MDS array code. -/
theorem isMDSArrayCode_vesipCode_cauchy {p τ s r n : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (a : Fin r → TauCeti.BinaryCyclicRing (p * τ))
    (b : Fin (n - 1) → TauCeti.BinaryCyclicRing (p * τ))
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_deg : ∀ i, (@auxToPoly (p * τ)
        ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩ (a i)).degree <
      (minIrredDeg p : WithBot ℕ))
    (hb_deg : ∀ j, (@auxToPoly (p * τ)
        ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩ (b j)).degree <
      (minIrredDeg p : WithBot ℕ))
    (hab_ne : ∀ i j, a i ≠ b j) :
    TauCeti.IsMDSArrayCode (vesipCode (p * τ) τ r n (cauchyESIPMatrix p τ r n a b)) (n - 1) := by
  subst hτ
  refine isMDSArrayCode_vesipCode_cauchy_of_witness hp1 hp_odd rfl hr hn a b ha_inj hb_inj
    ha_deg hb_deg _ fun i j ↦ modBaseRingHom_cauchyInvLift_mul ?_
  exact isUnit_modBaseRingHom_add_of_degree_lt (by omega) (hab_ne i j) (ha_deg i) (hb_deg j)

end Papers.arxiv_2310_08271
