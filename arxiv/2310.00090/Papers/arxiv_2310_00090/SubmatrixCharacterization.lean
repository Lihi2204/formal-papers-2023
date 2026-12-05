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
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Submatrix Characterizations and Invariance Properties of MDS and Near-MDS Matrices

This module formalizes the coding-theoretic characterizations and structural invariance results
from Section 2 and Section 3 of Susanta Samanta, *On the Counting of Involutory MDS Matrices*
(`arXiv:2310.00090v4`):

* **Theorem 1** (`isMDS_fromCols_one_iff_forall_submatrix_isUnit`, citing MacWilliams–Sloane):
  a `[n, k]` linear code with systematic generator matrix `[I_k | M]` (`k ≥ 1`) is MDS if and only
  if every `g × g` square submatrix of `M` (`1 ≤ g ≤ min k (n - k)`) is nonsingular.
* **Fact 1** (`isMDSMatrix_iff_forall_submatrix_isUnit`): a square matrix `M` of order `n ≥ 1`
  is an MDS matrix if and only if every square submatrix of `M` is nonsingular.
* **Lemma 1** (`isNMDSMatrix_iff_forall_submatrix`, `\label{Lemma_nMDS_charac}`): a non-MDS
  square matrix `M` of order `n ≥ 2` is Near-MDS if and only if for every `1 ≤ g ≤ n - 1`, every
  `g × (g + 1)` and `(g + 1) × g` submatrix of `M` contains at least one nonsingular `g × g`
  submatrix.
* **Lemma 2** (`isMDSMatrix_diagonal_mul_diagonal_iff`, `isNMDSMatrix_diagonal_mul_diagonal_iff`,
  `\label{Lemma_DMD_MDS}`): invariance of `IsMDSMatrix` and `IsNMDSMatrix` under multiplication
  `D₁ * M * D₂` by nonsingular diagonal matrices `D₁, D₂`.
* **Corollary 1** (`isInvolutory_mds_conj_diagonal_iff`, `isInvolutory_nmds_conj_diagonal_iff`,
  `\label{Corollary_DMD_MDS}`): invariance of the involutory MDS and involutory NMDS properties
  under conjugation `D * M * D⁻¹` by a nonsingular diagonal matrix `D`.
* **Lemma 3** (`isMDSMatrix_permMatrix_mul_permMatrix_iff`,
  `isNMDSMatrix_permMatrix_mul_permMatrix_iff`, `\label{Lemma_PMQ_MDS}`): invariance of
  `IsMDSMatrix` and `IsNMDSMatrix` under `P * M * Q` for permutation matrices `P, Q`.
* **Proposition 1** (`ffHadamard_injective_of_isMDSMatrix`): in any Finite Field Hadamard MDS matrix
  `ffHadamard a` of order `2^m` (`m ≥ 1`), all entries `a i` of the first row are pairwise
  distinct.

## Main declarations

* `Papers.arxiv_2310_00090.isMDS_fromCols_one_iff_forall_submatrix_isUnit`: Theorem 1.
* `Papers.arxiv_2310_00090.isMDSMatrix_iff_forall_submatrix_isUnit`: Fact 1.
* `Papers.arxiv_2310_00090.isNMDSMatrix_iff_forall_submatrix`: Lemma 1.
* `Papers.arxiv_2310_00090.isMDSMatrix_diagonal_mul_diagonal_iff`,
  `Papers.arxiv_2310_00090.isNMDSMatrix_diagonal_mul_diagonal_iff`: Lemma 2.
* `Papers.arxiv_2310_00090.isInvolutory_mds_conj_diagonal_iff`,
  `Papers.arxiv_2310_00090.isInvolutory_nmds_conj_diagonal_iff`: Corollary 1.
* `Papers.arxiv_2310_00090.isMDSMatrix_permMatrix_mul_permMatrix_iff`,
  `Papers.arxiv_2310_00090.isNMDSMatrix_permMatrix_mul_permMatrix_iff`: Lemma 3.
* `Papers.arxiv_2310_00090.ffHadamard_injective_of_isMDSMatrix`: Proposition 1.

## Source correspondence

* `IMDS.tex` (`arXiv:2310.00090v4`):
  * Section 2 (`\label{Sec:Definition}`): Theorem 1, Fact 1, Lemma 1 (`\label{Lemma_nMDS_charac}`),
    Lemma 2 (`\label{Lemma_DMD_MDS}`), Corollary 1 (`\label{Corollary_DMD_MDS}`),
    Lemma 3 (`\label{Lemma_PMQ_MDS}`).
  * Section 3 (`\label{Sec:4Hadamard_MDS}`): Proposition 1 (pairwise distinctness of first-row
    entries).
-/

@[expose] public section

open Matrix TauCeti
open scoped Matrix

namespace Papers.arxiv_2310_00090

/-! ### Column linear independence of `[I_k | M]` via submatrices of `M` -/

section FieldHelpers

variable {F : Type*} [Field F]

private lemma checkedBy_eq_euclideanDual_generatedBy {ρ ι : Type*} [Fintype ι] [Fintype ρ]
    (H : Matrix ρ ι F) : H.checkedBy = H.generatedBy.euclideanDual := by
  ext x
  rw [Submodule.mem_euclideanDual, Matrix.mem_checkedBy_iff]
  simp only [Matrix.mem_generatedBy_iff, forall_exists_index, forall_apply_eq_imp_iff]
  simp_rw [← Matrix.dotProduct_mulVec, dotProduct_comm _ (H *ᵥ x)]
  exact dotProduct_eq_zero_iff.symm

private lemma finrank_fromCols_one {k m : ℕ} (M : Matrix (Fin k) (Fin m) F) :
    Module.finrank F (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M).generatedBy = k := by
  classical
  rw [Matrix.finrank_generatedBy, (Matrix.linearIndependent_row_one_fromCols M).rank_matrix,
    Fintype.card_fin]

private lemma fromCols_one_generatedBy_ne_bot {k m : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin m) F) :
    (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M).generatedBy ≠ ⊥ := by
  intro h
  have hdim := finrank_fromCols_one M
  rw [h, finrank_bot] at hdim
  omega

private lemma fromCols_one_euclideanDual_ne_bot {k m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin k) (Fin m) F) :
    (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M).generatedBy.euclideanDual ≠ ⊥ := by
  intro h
  have hsum := Submodule.finrank_add_finrank_euclideanDual
    (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M).generatedBy
  rw [finrank_fromCols_one M, h, finrank_bot, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hsum
  omega

private lemma linearIndepOn_fromCols_one_iff {k m : ℕ} (M : Matrix (Fin k) (Fin m) F)
    (s : Set (Fin k ⊕ Fin m)) :
    LinearIndepOn F (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M).col s ↔
      LinearIndependent F
        (M.submatrix (Subtype.val : ↥({i : Fin k | Sum.inl i ∈ s}ᶜ) → Fin k)
          (Subtype.val : ↥({j : Fin m | Sum.inr j ∈ s}) → Fin m)).col := by
  classical
  let s₁ : Set (Fin k) := {i : Fin k | Sum.inl i ∈ s}
  let s₂ : Set (Fin m) := {j : Fin m | Sum.inr j ∈ s}
  let r : Set (Fin k) := s₁ᶜ
  let SubM := M.submatrix (Subtype.val : r → Fin k) (Subtype.val : s₂ → Fin m)
  let G := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M
  rw [linearIndepOn_iff', Fintype.linearIndependent_iff]
  constructor
  · intro hG d hd i₂
    let g : Fin k ⊕ Fin m → F := fun x ↦ match x with
      | Sum.inl i => if i ∈ s₁ then -(∑ j : s₂, d j * M i j.1) else 0
      | Sum.inr j => if hj : j ∈ s₂ then d ⟨j, hj⟩ else 0
    have hg_sum : ∑ y ∈ s.toFinset, g y • G.col y = 0 := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsplit : ∑ y ∈ s.toFinset, g y * G.col y x =
          (∑ i ∈ s₁.toFinset, g (Sum.inl i) * G.col (Sum.inl i) x) +
            (∑ j ∈ s₂.toFinset, g (Sum.inr j) * G.col (Sum.inr j) x) := by
        have hunion : s.toFinset = s₁.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            s₂.toFinset.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (i | j) <;> simp [s₁, s₂]
        have hdisj : Disjoint (s₁.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩)
            (s₂.toFinset.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases Finset.mem_map.mp hy1 with ⟨i, _, rfl⟩
          rcases Finset.mem_map.mp hy2 with ⟨j, _, h⟩
          cases h
        rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
        rfl
      rw [hsplit]
      have hright : ∑ j ∈ s₂.toFinset, g (Sum.inr j) * G.col (Sum.inr j) x =
          ∑ j : s₂, d j * M x j.1 := by
        rw [Finset.sum_subtype s₂.toFinset (fun _ ↦ Set.mem_toFinset)
          (fun j ↦ g (Sum.inr j) * G.col (Sum.inr j) x)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [g, j.2, G]
      rw [hright]
      by_cases hx1 : x ∈ s₁
      · have hleft : ∑ i ∈ s₁.toFinset, g (Sum.inl i) * G.col (Sum.inl i) x =
            -(∑ j : s₂, d j * M x j.1) := by
          rw [Finset.sum_eq_single x]
          · simp [g, hx1, G]
          · intro i _ hix
            simp [G, hix.symm]
          · intro hxnot
            exact False.elim (hxnot (Set.mem_toFinset.mpr hx1))
        rw [hleft, neg_add_cancel]
      · have hleft : ∑ i ∈ s₁.toFinset, g (Sum.inl i) * G.col (Sum.inl i) x = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hix : i ≠ x := fun h ↦ hx1 (h ▸ Set.mem_toFinset.mp hi)
          simp [G, hix.symm]
        have hrow := congrFun hd ⟨x, hx1⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.submatrix_apply,
          smul_eq_mul, Pi.zero_apply] at hrow
        rw [hleft, zero_add, hrow]
    have hg0 := hG s.toFinset g (by intro y hy; exact Set.mem_toFinset.mp hy) hg_sum
      (Sum.inr i₂.1) (Set.mem_toFinset.mpr i₂.2)
    simpa [g, i₂.2] using hg0
  · intro hSub t g ht hg_sum x hxt
    let d : s₂ → F := fun j ↦ if Sum.inr j.1 ∈ t then g (Sum.inr j.1) else 0
    have hd0 : ∀ j : s₂, d j = 0 := by
      refine hSub d ?_
      ext ⟨x₀, hxr⟩
      have h0 := congrFun hg_sum x₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      have hsplit : ∑ y ∈ t, g y * G.col y x₀ =
          (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Sum.inl i ∈ t),
            g (Sum.inl i) * G.col (Sum.inl i) x₀) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t),
            g (Sum.inr j) * G.col (Sum.inr j) x₀) := by
        have hunion : t =
            (Finset.univ.filter (fun i : Fin k ↦ Sum.inl i ∈ t)).map
              ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t)).map
              ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (i | j) <;> simp
        have hdisj : Disjoint
            ((Finset.univ.filter (fun i : Fin k ↦ Sum.inl i ∈ t)).map
              ⟨Sum.inl, Sum.inl_injective⟩)
            ((Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t)).map
              ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases Finset.mem_map.mp hy1 with ⟨i, _, rfl⟩
          rcases Finset.mem_map.mp hy2 with ⟨j, _, h⟩
          cases h
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
        rfl
      rw [hsplit] at h0
      have hleft : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Sum.inl i ∈ t),
          g (Sum.inl i) * G.col (Sum.inl i) x₀ = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hit : Sum.inl i ∈ t := (Finset.mem_filter.mp hi).2
        have his₁ : i ∈ s₁ := ht hit
        have hix : i ≠ x₀ := fun h ↦ hxr (h ▸ his₁)
        simp [G, hix.symm]
      rw [hleft, zero_add] at h0
      have hright_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t),
          g (Sum.inr j) * G.col (Sum.inr j) x₀ =
          ∑ j : s₂, d j * SubM.col j ⟨x₀, hxr⟩ := by
        have hsub_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t),
            g (Sum.inr j) * G.col (Sum.inr j) x₀ =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ∈ s₂),
              (if Sum.inr j ∈ t then g (Sum.inr j) else 0) * G.col (Sum.inr j) x₀ := by
          have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t),
              g (Sum.inr j) * G.col (Sum.inr j) x₀ =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t),
                (if Sum.inr j ∈ t then g (Sum.inr j) else 0) * G.col (Sum.inr j) x₀ := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjt : Sum.inr j ∈ t := (Finset.mem_filter.mp hj).2
            simp [hjt]
          rw [hcongr]
          apply Finset.sum_subset
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ht hj
          · intro j _ hjnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjnot
            simp [hjnot]
        rw [hsub_sum, Finset.sum_subtype (Finset.univ.filter (fun j : Fin m ↦ j ∈ s₂))
          (p := (· ∈ s₂)) (fun j ↦ by simp)
          (fun j ↦ (if Sum.inr j ∈ t then g (Sum.inr j) else 0) * G.col (Sum.inr j) x₀)]
        rfl
      rw [hright_eq] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.submatrix_apply,
        smul_eq_mul, Pi.zero_apply]
      exact h0
    cases x with
    | inr j =>
      have hj : j ∈ s₂ := ht hxt
      simpa [d, hxt] using hd0 ⟨j, hj⟩
    | inl i =>
      have hi : i ∈ s₁ := ht hxt
      have h0 := congrFun hg_sum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      have hsplit : ∑ y ∈ t, g y * G.col y i =
          (∑ i' ∈ Finset.univ.filter (fun i' : Fin k ↦ Sum.inl i' ∈ t),
            g (Sum.inl i') * G.col (Sum.inl i') i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t),
            g (Sum.inr j) * G.col (Sum.inr j) i) := by
        have hunion : t =
            (Finset.univ.filter (fun i' : Fin k ↦ Sum.inl i' ∈ t)).map
              ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t)).map
              ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (i' | j) <;> simp
        have hdisj : Disjoint
            ((Finset.univ.filter (fun i' : Fin k ↦ Sum.inl i' ∈ t)).map
              ⟨Sum.inl, Sum.inl_injective⟩)
            ((Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t)).map
              ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases Finset.mem_map.mp hy1 with ⟨i', _, rfl⟩
          rcases Finset.mem_map.mp hy2 with ⟨j, _, h⟩
          cases h
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
        rfl
      rw [hsplit] at h0
      have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ t),
          g (Sum.inr j) * G.col (Sum.inr j) i = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjt : Sum.inr j ∈ t := (Finset.mem_filter.mp hj).2
        have hjs₂ : j ∈ s₂ := ht hjt
        have hgj : g (Sum.inr j) = 0 := by simpa [d, hjt] using hd0 ⟨j, hjs₂⟩
        rw [hgj, zero_mul]
      have hleft : ∑ i' ∈ Finset.univ.filter (fun i' : Fin k ↦ Sum.inl i' ∈ t),
          g (Sum.inl i') * G.col (Sum.inl i') i = g (Sum.inl i) := by
        rw [Finset.sum_eq_single i]
        · simp [G]
        · intro i' _ hne
          simp [G, hne.symm]
        · intro hinot
          exact False.elim (hinot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩))
      rw [hleft, hright, add_zero] at h0
      exact h0

private lemma ncard_sum_split {k m : ℕ} (s : Set (Fin k ⊕ Fin m)) :
    s.ncard = {i : Fin k | Sum.inl i ∈ s}.ncard + {j : Fin m | Sum.inr j ∈ s}.ncard := by
  have hunion : s = (Sum.inl '' {i : Fin k | Sum.inl i ∈ s}) ∪
      (Sum.inr '' {j : Fin m | Sum.inr j ∈ s}) := by
    ext (i | j) <;> simp
  have hdisj : Disjoint (Sum.inl '' {i : Fin k | Sum.inl i ∈ s})
      (Sum.inr '' {j : Fin m | Sum.inr j ∈ s}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
    cases h
  conv_lhs => rw [hunion]
  rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma linearIndependent_col_iff_isUnit {g : ℕ} (A : Matrix (Fin g) (Fin g) F) :
    LinearIndependent F A.col ↔ IsUnit A := by
  classical
  exact Matrix.linearIndependent_col_iff_isUnit

private lemma isUnit_submatrix_equiv_iff {p q g : ℕ} (M : Matrix (Fin p) (Fin q) F)
    {r₁ : Fin g → Fin p} {c₁ : Fin g → Fin q} {r₂ : Fin g → Fin p} {c₂ : Fin g → Fin q}
    (er : Fin g ≃ Fin g) (ec : Fin g ≃ Fin g)
    (hr : r₁ = r₂ ∘ er) (hc : c₁ = c₂ ∘ ec) :
    IsUnit (M.submatrix r₁ c₁) ↔ IsUnit (M.submatrix r₂ c₂) := by
  rw [← linearIndependent_col_iff_isUnit, ← linearIndependent_col_iff_isUnit]
  have hsub : (M.submatrix r₁ c₁).col =
      (LinearEquiv.funCongrLeft F F er) ∘ ((M.submatrix r₂ c₂).col ∘ ec) := by
    ext j i
    subst hr hc
    rfl
  rw [hsub]
  let eL := LinearEquiv.funCongrLeft F F er
  exact (LinearMap.linearIndependent_iff eL.toLinearMap (LinearEquiv.ker eL)).trans
    (linearIndependent_equiv ec)

private lemma linearIndependent_col_rect_iff_exists_submatrix_isUnit {p g : ℕ}
    (B : Matrix (Fin p) (Fin g) F) :
    LinearIndependent F B.col ↔
      ∃ r : Fin g → Fin p, Function.Injective r ∧ IsUnit (B.submatrix r id) := by
  classical
  constructor
  · intro hli
    have hrank : B.rank = g := by
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
      change Module.finrank F (Submodule.span F (Set.range B.col)) = g
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    obtain ⟨s, hs_li, hs_gen⟩ := Matrix.exists_linearIndependent_generatedBy_submatrix B
    have hscard : Fintype.card s = g := by
      rw [← finrank_span_eq_card hs_li, ← Matrix.generatedBy_eq_span_rows,
        hs_gen, Matrix.finrank_generatedBy, hrank]
    let e : Fin g ≃ s := (Fintype.equivFinOfCardEq hscard).symm
    refine ⟨fun i ↦ (e i).1, Subtype.val_injective.comp e.injective, ?_⟩
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    have hrows : (B.submatrix (fun i : Fin g ↦ (e i).1) id).row =
        (B.submatrix (Subtype.val : s → Fin p) id).row ∘ e := by
      ext i j
      rfl
    rw [hrows]
    exact hs_li.comp e e.injective
  · rintro ⟨r, _, hunit⟩
    rw [← linearIndependent_col_iff_isUnit] at hunit
    exact hunit.of_comp (LinearMap.funLeft F F r)

private lemma isUnit_neg_transpose_iff {g : ℕ} (A : Matrix (Fin g) (Fin g) F) :
    IsUnit (-Aᵀ) ↔ IsUnit A := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, Matrix.det_neg, Matrix.det_transpose]
  simp [neg_eq_zero]

private lemma linearIndepOn_submatrix_col_equiv_iff {ι κ κ' : Type*}
    (A : Matrix ι κ F) (e : κ' ≃ κ) (s : Set κ') :
    LinearIndepOn F (A.submatrix id e).col s ↔ LinearIndepOn F A.col (e '' s) := by
  classical
  rw [linearIndepOn_iff', linearIndepOn_iff']
  constructor
  · intro h t g hts hsum y hyt
    let t' : Finset κ' := t.map e.symm.toEmbedding
    have ht' : (t' : Set κ') ⊆ s := by
      rintro x hx
      rcases Finset.mem_map.mp hx with ⟨z, hzt, rfl⟩
      rcases hts hzt with ⟨w, hws, rfl⟩
      simpa using hws
    have hsum' : ∑ x ∈ t', (g ∘ e) x • (A.submatrix id e).col x = 0 := by
      ext a
      have ha := congrFun hsum a
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.submatrix_apply, id_eq,
        smul_eq_mul, Pi.zero_apply, t', Finset.sum_map, Equiv.coe_toEmbedding,
        Function.comp_apply, Equiv.apply_symm_apply] at ha ⊢
      exact ha
    have h0 := h t' (g ∘ e) ht' hsum' (e.symm y) (Finset.mem_map.mpr ⟨y, hyt, rfl⟩)
    simpa using h0
  · intro h t' g ht' hsum x hxt'
    let t : Finset κ := t'.map e.toEmbedding
    have ht : (t : Set κ) ⊆ e '' s := by
      rintro y hy
      rcases Finset.mem_map.mp hy with ⟨z, hzt', rfl⟩
      exact ⟨z, ht' hzt', rfl⟩
    have hsum' : ∑ y ∈ t, (g ∘ e.symm) y • A.col y = 0 := by
      ext a
      have ha := congrFun hsum a
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.submatrix_apply, id_eq,
        smul_eq_mul, Pi.zero_apply, t, Finset.sum_map, Equiv.coe_toEmbedding,
        Function.comp_apply, Equiv.symm_apply_apply] at ha ⊢
      exact ha
    have h0 := h t (g ∘ e.symm) ht hsum' (e x) (Finset.mem_map.mpr ⟨x, hxt', rfl⟩)
    simpa using h0

end FieldHelpers

section Characterizations

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Theorem 1** (MacWilliams–Sloane, p. 321): For `k ≥ 1`, a `[k + m, k]` linear code with
systematic generator matrix `[I_k | M]` is MDS (`TauCeti.IsMDS`) if and only if every `g × g`
square submatrix of `M` (`1 ≤ g ≤ min k m`) is nonsingular (`IsUnit`). -/
theorem isMDS_fromCols_one_iff_forall_submatrix_isUnit {k m : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin m) F) :
    TauCeti.IsMDS (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M).generatedBy ↔
      ∀ (g : ℕ), 1 ≤ g → g ≤ min k m →
        ∀ (r : Fin g → Fin k) (c : Fin g → Fin m),
          Function.Injective r → Function.Injective c → IsUnit (M.submatrix r c) := by
  let G := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) M
  have hne : G.generatedBy ≠ ⊥ := fromCols_one_generatedBy_ne_bot hk M
  have hgen : G.generatedBy.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hrow : LinearIndependent F G.row := Matrix.linearIndependent_row_one_fromCols M
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne hgen hrow,
    finrank_fromCols_one M]
  constructor
  · intro hMDS g hg1 hgmin r c hr hc
    have hgk : g ≤ k := le_trans hgmin (min_le_left _ _)
    let rSet : Set (Fin k) := Set.range r
    let s₁ : Set (Fin k) := rSetᶜ
    let s₂ : Set (Fin m) := Set.range c
    let s : Set (Fin k ⊕ Fin m) := (Sum.inl '' s₁) ∪ (Sum.inr '' s₂)
    have hrcard : rSet.ncard = g := by
      rw [Set.ncard_range_of_injective hr]
      simp
    have hs₁card : s₁.ncard = k - g := by
      have hsum := Set.ncard_add_ncard_compl rSet
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin, hrcard] at hsum
      have : s₁.ncard + g = k := by simpa [s₁, add_comm] using hsum
      omega
    have hs₂card : s₂.ncard = g := by
      rw [Set.ncard_range_of_injective hc]
      simp
    have hscard : s.ncard = k := by
      have hdisj : Disjoint (Sum.inl '' s₁) (Sum.inr '' s₂) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
        cases h
      rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective, hs₁card, hs₂card]
      omega
    have hli := hMDS s hscard
    rw [linearIndepOn_fromCols_one_iff] at hli
    let er : Fin g ≃ ↥({i : Fin k | Sum.inl i ∈ s}ᶜ) :=
      (Equiv.ofInjective r hr).trans (Equiv.subtypeEquivRight fun x ↦ by simp [s, s₁, rSet])
    let ec : Fin g ≃ ↥({j : Fin m | Sum.inr j ∈ s}) :=
      (Equiv.ofInjective c hc).trans (Equiv.subtypeEquivRight fun x ↦ by simp [s, s₂])
    have hli_rc : LinearIndependent F (M.submatrix r c).col := by
      have hsub : (M.submatrix r c).col =
          (LinearEquiv.funCongrLeft F F er) ∘
            ((M.submatrix (Subtype.val : ↥({i : Fin k | Sum.inl i ∈ s}ᶜ) → Fin k)
              (Subtype.val : ↥({j : Fin m | Sum.inr j ∈ s}) → Fin m)).col ∘ ec) := by
        ext j i
        rfl
      rw [hsub]
      let eL := LinearEquiv.funCongrLeft F F er
      exact (LinearMap.linearIndependent_iff eL.toLinearMap (LinearEquiv.ker eL)).mpr
        (hli.comp ec ec.injective)
    exact (linearIndependent_col_iff_isUnit _).mp hli_rc
  · intro hSub s hscard
    rw [linearIndepOn_fromCols_one_iff]
    let s₁ : Set (Fin k) := {i : Fin k | Sum.inl i ∈ s}
    let s₂ : Set (Fin m) := {j : Fin m | Sum.inr j ∈ s}
    have hsplit : s.ncard = s₁.ncard + s₂.ncard := ncard_sum_split s
    have hs₁_le : s₁.ncard ≤ k := by simpa using Set.ncard_le_ncard (Set.subset_univ s₁)
    have hs₂_le : s₂.ncard ≤ m := by simpa using Set.ncard_le_ncard (Set.subset_univ s₂)
    let g := s₂.ncard
    have hcomp_card : s₁ᶜ.ncard = g := by
      have hsum := Set.ncard_add_ncard_compl s₁
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
      omega
    by_cases hg0 : g = 0
    · have hs₂0 : s₂.ncard = 0 := hg0
      have hemp : IsEmpty s₂ := Set.isEmpty_coe_sort.mpr (by rw [← Set.ncard_eq_zero]; exact hs₂0)
      exact linearIndependent_empty_type
    · have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg0
      have hgmin : g ≤ min k m := le_min (by omega) hs₂_le
      classical
      let er : Fin g ≃ ↥(s₁ᶜ) := (Fintype.equivFinOfCardEq (by
        rw [Set.fintypeCard_eq_ncard, hcomp_card])).symm
      let ec : Fin g ≃ s₂ := (Fintype.equivFinOfCardEq (by
        rw [Set.fintypeCard_eq_ncard])).symm
      have hu := hSub g hg1 hgmin (fun i ↦ (er i).1) (fun j ↦ (ec j).1)
        (Subtype.val_injective.comp er.injective) (Subtype.val_injective.comp ec.injective)
      have hli_e : LinearIndependent F
          (M.submatrix (fun i ↦ (er i).1) (fun j ↦ (ec j).1)).col :=
        (linearIndependent_col_iff_isUnit _).mpr hu
      have hsub : (M.submatrix (fun i ↦ (er i).1) (fun j ↦ (ec j).1)).col =
          (LinearEquiv.funCongrLeft F F er) ∘
            ((M.submatrix (Subtype.val : ↥(s₁ᶜ) → Fin k)
              (Subtype.val : s₂ → Fin m)).col ∘ ec) := by
        ext j i
        rfl
      rw [hsub] at hli_e
      let eL := LinearEquiv.funCongrLeft F F er
      exact (linearIndependent_equiv ec).mp
        ((LinearMap.linearIndependent_iff eL.toLinearMap (LinearEquiv.ker eL)).mp hli_e)

/-- **Fact 1**: A square matrix `M` of order `n ≥ 1` is an MDS matrix if and only if every `g × g`
square submatrix of `M` (`1 ≤ g ≤ n`) is nonsingular. -/
theorem isMDSMatrix_iff_forall_submatrix_isUnit {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) F) :
    IsMDSMatrix M ↔
      ∀ (g : ℕ), 1 ≤ g → g ≤ n →
        ∀ (r c : Fin g → Fin n),
          Function.Injective r → Function.Injective c → IsUnit (M.submatrix r c) := by
  rw [isMDSMatrix_def, isMDS_fromCols_one_iff_forall_submatrix_isUnit hn M, min_self]

/-- **Lemma 1** (`\label{Lemma_nMDS_charac}`, Li–Wang 2017 / Viswanath–Sundar Rajan 2006):
A non-MDS square matrix `M` of order `n ≥ 2` is a Near-MDS matrix if and only if for every
`1 ≤ g ≤ n - 1`, every `(g + 1) × g` and `g × (g + 1)` submatrix of `M` contains at least one
nonsingular `g × g` submatrix. -/
theorem isNMDSMatrix_iff_forall_submatrix {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) F) :
    IsNMDSMatrix M ↔
      ¬ IsMDSMatrix M ∧
        (∀ (g : ℕ), 1 ≤ g → g ≤ n - 1 →
          ∀ (r : Fin (g + 1) → Fin n) (c : Fin g → Fin n),
            Function.Injective r → Function.Injective c →
            ∃ r' : Fin g → Fin (g + 1), Function.Injective r' ∧
              IsUnit ((M.submatrix r c).submatrix r' id)) ∧
        (∀ (g : ℕ), 1 ≤ g → g ≤ n - 1 →
          ∀ (r : Fin g → Fin n) (c : Fin (g + 1) → Fin n),
            Function.Injective r → Function.Injective c →
            ∃ c' : Fin g → Fin (g + 1), Function.Injective c' ∧
              IsUnit ((M.submatrix r c).submatrix id c')) := by
  classical
  let G := Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) M
  let H := Matrix.fromCols (-Mᵀ) (1 : Matrix (Fin n) (Fin n) F)
  have hC_ne : G.generatedBy ≠ ⊥ := fromCols_one_generatedBy_ne_bot (by omega) M
  have hCdual_ne : G.generatedBy.euclideanDual ≠ ⊥ :=
    fromCols_one_euclideanDual_ne_bot (by omega) M
  have hdimC : Module.finrank F G.generatedBy = n := finrank_fromCols_one M
  have hdimDual : Module.finrank F G.generatedBy.euclideanDual = n := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual G.generatedBy
    rw [hdimC] at hsum
    simp only [Fintype.card_sum, Fintype.card_fin] at hsum
    omega
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    ring
  have hG_pcm : LinearCode.IsParityCheckMatrix G.generatedBy.euclideanDual G := by
    rw [LinearCode.isParityCheckMatrix_def]
    exact checkedBy_eq_euclideanDual_generatedBy G
  have hH_pcm : LinearCode.IsParityCheckMatrix G.generatedBy H := by
    rw [LinearCode.isParityCheckMatrix_def]
    exact (Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one M).symm
  have hd_dual_iff : n ≤ (G.generatedBy.euclideanDual : Set (Fin n ⊕ Fin n → F)).hammingMinDist ↔
      ∀ (g : ℕ), 1 ≤ g → g ≤ n - 1 →
        ∀ (r : Fin (g + 1) → Fin n) (c : Fin g → Fin n),
          Function.Injective r → Function.Injective c →
          ∃ r' : Fin g → Fin (g + 1), Function.Injective r' ∧
            IsUnit ((M.submatrix r c).submatrix r' id) := by
    rw [LinearCode.le_hammingMinDist_iff_linearIndepOn_col hCdual_ne hG_pcm (by omega)]
    constructor
    · intro hG g hg1 hg r c hr hc
      let rSet : Set (Fin n) := Set.range r
      let s₁ : Set (Fin n) := rSetᶜ
      let s₂ : Set (Fin n) := Set.range c
      let s : Set (Fin n ⊕ Fin n) := (Sum.inl '' s₁) ∪ (Sum.inr '' s₂)
      have hrcard : rSet.ncard = g + 1 := by
        rw [Set.ncard_range_of_injective hr]
        simp
      have hs₁card : s₁.ncard = n - (g + 1) := by
        have hsum := Set.ncard_add_ncard_compl rSet
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin, hrcard] at hsum
        have : s₁.ncard + (g + 1) = n := by simpa [s₁, add_comm] using hsum
        omega
      have hs₂card : s₂.ncard = g := by
        rw [Set.ncard_range_of_injective hc]
        simp
      have hscard : s.ncard < n := by
        have hdisj : Disjoint (Sum.inl '' s₁) (Sum.inr '' s₂) := by
          rw [Set.disjoint_left]
          rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
          cases h
        rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_image_of_injective _ Sum.inr_injective, hs₁card, hs₂card]
        omega
      have hli := hG s hscard
      rw [linearIndepOn_fromCols_one_iff] at hli
      let er : Fin (g + 1) ≃ ↥({i : Fin n | Sum.inl i ∈ s}ᶜ) :=
        (Equiv.ofInjective r hr).trans (Equiv.subtypeEquivRight fun x ↦ by simp [s, s₁, rSet])
      let ec : Fin g ≃ ↥({j : Fin n | Sum.inr j ∈ s}) :=
        (Equiv.ofInjective c hc).trans (Equiv.subtypeEquivRight fun x ↦ by simp [s, s₂])
      have hli' : LinearIndependent F (M.submatrix r c).col := by
        have hsub : M.submatrix r c =
            (M.submatrix (Subtype.val : ↥({i : Fin n | Sum.inl i ∈ s}ᶜ) → Fin n)
              (Subtype.val : ↥({j : Fin n | Sum.inr j ∈ s}) → Fin n)).submatrix er ec := by
          ext i j; rfl
        rw [hsub, Fintype.linearIndependent_iff] at *
        intro d hd i
        have h0 := hli (fun j ↦ d (ec.symm j)) (by
          ext a
          have ha := congrFun hd (er.symm a)
          rw [← Equiv.sum_comp ec]
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.submatrix_apply,
            smul_eq_mul, Pi.zero_apply] at ha ⊢
          simpa using ha) (ec i)
        simpa using h0
      exact (linearIndependent_col_rect_iff_exists_submatrix_isUnit (M.submatrix r c)).mp hli'
    · intro hSub s hscard
      rw [linearIndepOn_fromCols_one_iff]
      let s₁ : Set (Fin n) := {i : Fin n | Sum.inl i ∈ s}
      let s₂ : Set (Fin n) := {j : Fin n | Sum.inr j ∈ s}
      have hsplit : s.ncard = s₁.ncard + s₂.ncard := ncard_sum_split s
      have hs₁_le : s₁.ncard ≤ n := by simpa using Set.ncard_le_ncard (Set.subset_univ s₁)
      let g := s₂.ncard
      have hcomp_card : s₁ᶜ.ncard = n - s₁.ncard := by
        have hsum := Set.ncard_add_ncard_compl s₁
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
        omega
      by_cases hg0 : g = 0
      · have hs₂0 : s₂.ncard = 0 := hg0
        have hemp : IsEmpty s₂ := Set.isEmpty_coe_sort.mpr (by rw [← Set.ncard_eq_zero]; exact hs₂0)
        exact linearIndependent_empty_type
      · have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg0
        have hg_le : g ≤ n - 1 := by omega
        have hli_full : LinearIndependent F
            (M.submatrix (Subtype.val : ↥(s₁ᶜ) → Fin n) (Subtype.val : s₂ → Fin n)).col := by
          obtain ⟨t', ht'_sub, ht'_card⟩ := Set.exists_subset_card_eq
            (s := s₁ᶜ) (n := g + 1) (by omega)
          let er : Fin (g + 1) ≃ t' := (Fintype.equivFinOfCardEq (by
            rw [Set.fintypeCard_eq_ncard, ht'_card])).symm
          let ec : Fin g ≃ s₂ := (Fintype.equivFinOfCardEq (by
            rw [Set.fintypeCard_eq_ncard])).symm
          obtain ⟨r', hr', hu⟩ := hSub g hg1 hg_le (fun i ↦ (er i).1) (fun j ↦ (ec j).1)
            (Subtype.val_injective.comp er.injective) (Subtype.val_injective.comp ec.injective)
          have hli' : LinearIndependent F
              (M.submatrix (fun i ↦ (er i).1) (fun j ↦ (ec j).1)).col :=
            (linearIndependent_col_rect_iff_exists_submatrix_isUnit _).mpr ⟨r', hr', hu⟩
          rw [Fintype.linearIndependent_iff] at hli' ⊢
          intro d hd i
          have h0 := hli' (fun j ↦ d (ec j)) (by
            ext a
            have ha := congrFun hd ⟨(er a).1, ht'_sub (er a).2⟩
            rw [← Equiv.sum_comp ec] at ha
            simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.submatrix_apply,
              smul_eq_mul, Pi.zero_apply] at ha ⊢
            exact ha) (ec.symm i)
          simpa using h0
        exact hli_full
  have hd_C_iff : n ≤ (G.generatedBy : Set (Fin n ⊕ Fin n → F)).hammingMinDist ↔
      ∀ (g : ℕ), 1 ≤ g → g ≤ n - 1 →
        ∀ (r : Fin g → Fin n) (c : Fin (g + 1) → Fin n),
          Function.Injective r → Function.Injective c →
          ∃ c' : Fin g → Fin (g + 1), Function.Injective c' ∧
            IsUnit ((M.submatrix r c).submatrix id c') := by
    rw [LinearCode.le_hammingMinDist_iff_linearIndepOn_col hC_ne hH_pcm (by omega)]
    let swapE : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := Equiv.sumComm (Fin n) (Fin n)
    have hH_eq : H = (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) (-Mᵀ)).submatrix id swapE := by
      ext i (j | j) <;> rfl
    have hswap_invol : ∀ u : Set (Fin n ⊕ Fin n), swapE '' (swapE '' u) = u := by
      intro u
      ext (i | j) <;> simp [swapE]
    constructor
    · intro hH g hg1 hg r c hr hc
      let cSet : Set (Fin n) := Set.range c
      let s₁ : Set (Fin n) := cSetᶜ
      let s₂ : Set (Fin n) := Set.range r
      let t : Set (Fin n ⊕ Fin n) := (Sum.inl '' s₁) ∪ (Sum.inr '' s₂)
      have hccard : cSet.ncard = g + 1 := by
        rw [Set.ncard_range_of_injective hc]
        simp
      have hs₁card : s₁.ncard = n - (g + 1) := by
        have hsum := Set.ncard_add_ncard_compl cSet
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin, hccard] at hsum
        have : s₁.ncard + (g + 1) = n := by simpa [s₁, add_comm] using hsum
        omega
      have hs₂card : s₂.ncard = g := by
        rw [Set.ncard_range_of_injective hr]
        simp
      have htcard : t.ncard < n := by
        have hdisj : Disjoint (Sum.inl '' s₁) (Sum.inr '' s₂) := by
          rw [Set.disjoint_left]
          rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
          cases h
        rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_image_of_injective _ Sum.inr_injective, hs₁card, hs₂card]
        omega
      have hscard : (swapE '' t).ncard < n := by
        rw [Set.ncard_image_of_injective _ swapE.injective]
        exact htcard
      have hli := hH (swapE '' t) hscard
      rw [hH_eq, linearIndepOn_submatrix_col_equiv_iff, hswap_invol,
        linearIndepOn_fromCols_one_iff] at hli
      let ec : Fin (g + 1) ≃ ↥({i : Fin n | Sum.inl i ∈ t}ᶜ) :=
        (Equiv.ofInjective c hc).trans (Equiv.subtypeEquivRight fun x ↦ by simp [t, s₁, cSet])
      let er : Fin g ≃ ↥({j : Fin n | Sum.inr j ∈ t}) :=
        (Equiv.ofInjective r hr).trans (Equiv.subtypeEquivRight fun x ↦ by simp [t, s₂])
      have hli' : LinearIndependent F (-(M.submatrix r c)ᵀ).col := by
        have hsub : -(M.submatrix r c)ᵀ =
            ((-Mᵀ).submatrix (Subtype.val : ↥({i : Fin n | Sum.inl i ∈ t}ᶜ) → Fin n)
              (Subtype.val : ↥({j : Fin n | Sum.inr j ∈ t}) → Fin n)).submatrix ec er := by
          ext i j; rfl
        rw [hsub, Fintype.linearIndependent_iff] at *
        intro d hd i
        have h0 := hli (fun j ↦ d (er.symm j)) (by
          ext a
          have ha := congrFun hd (ec.symm a)
          rw [← Equiv.sum_comp er]
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.submatrix_apply,
            smul_eq_mul, Pi.zero_apply] at ha ⊢
          simpa using ha) (er i)
        simpa using h0
      obtain ⟨c', hc', hu⟩ :=
        (linearIndependent_col_rect_iff_exists_submatrix_isUnit (-(M.submatrix r c)ᵀ)).mp hli'
      refine ⟨c', hc', ?_⟩
      have htr : (-((M.submatrix r c).submatrix id c')ᵀ) =
          (-(M.submatrix r c)ᵀ).submatrix c' id := by
        ext i j; rfl
      rw [← isUnit_neg_transpose_iff, htr]
      exact hu
    · intro hSub s hscard
      let t : Set (Fin n ⊕ Fin n) := swapE ⁻¹' s
      have hs_eq : s = swapE '' t := (Set.image_preimage_eq s swapE.surjective).symm
      have htcard : t.ncard < n := by
        rw [hs_eq, Set.ncard_image_of_injective _ swapE.injective] at hscard
        exact hscard
      rw [hs_eq, hH_eq, linearIndepOn_submatrix_col_equiv_iff, hswap_invol,
        linearIndepOn_fromCols_one_iff]
      let s₁ : Set (Fin n) := {i : Fin n | Sum.inl i ∈ t}
      let s₂ : Set (Fin n) := {j : Fin n | Sum.inr j ∈ t}
      have hsplit : t.ncard = s₁.ncard + s₂.ncard := ncard_sum_split t
      have hs₁_le : s₁.ncard ≤ n := by simpa using Set.ncard_le_ncard (Set.subset_univ s₁)
      let g := s₂.ncard
      have hcomp_card : s₁ᶜ.ncard = n - s₁.ncard := by
        have hsum := Set.ncard_add_ncard_compl s₁
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
        omega
      by_cases hg0 : g = 0
      · have hs₂0 : s₂.ncard = 0 := hg0
        have hemp : IsEmpty s₂ := Set.isEmpty_coe_sort.mpr (by rw [← Set.ncard_eq_zero]; exact hs₂0)
        exact linearIndependent_empty_type
      · have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg0
        have hg_le : g ≤ n - 1 := by omega
        obtain ⟨t', ht'_sub, ht'_card⟩ := Set.exists_subset_card_eq
          (s := s₁ᶜ) (n := g + 1) (by omega)
        let ec : Fin (g + 1) ≃ t' := (Fintype.equivFinOfCardEq (by
          rw [Set.fintypeCard_eq_ncard, ht'_card])).symm
        let er : Fin g ≃ s₂ := (Fintype.equivFinOfCardEq (by
          rw [Set.fintypeCard_eq_ncard])).symm
        obtain ⟨c', hc', hu⟩ := hSub g hg1 hg_le (fun i ↦ (er i).1) (fun j ↦ (ec j).1)
          (Subtype.val_injective.comp er.injective) (Subtype.val_injective.comp ec.injective)
        have htr : (-((M.submatrix (fun i ↦ (er i).1) (fun j ↦ (ec j).1)).submatrix id c')ᵀ) =
            (((-Mᵀ).submatrix (fun j ↦ (ec j).1) (fun i ↦ (er i).1)).submatrix c' id) := by
          ext i j; rfl
        have hu' :
            IsUnit (((-Mᵀ).submatrix (fun j ↦ (ec j).1) (fun i ↦ (er i).1)).submatrix c' id) := by
          rw [← htr, isUnit_neg_transpose_iff]
          exact hu
        have hli' : LinearIndependent F
            ((-Mᵀ).submatrix (fun j ↦ (ec j).1) (fun i ↦ (er i).1)).col :=
          (linearIndependent_col_rect_iff_exists_submatrix_isUnit _).mpr ⟨c', hc', hu'⟩
        rw [Fintype.linearIndependent_iff] at hli' ⊢
        intro d hd i
        have h0 := hli' (fun j ↦ d (er j)) (by
          ext a
          have ha := congrFun hd ⟨(ec a).1, ht'_sub (ec a).2⟩
          rw [← Equiv.sum_comp er] at ha
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.submatrix_apply,
            smul_eq_mul, Pi.zero_apply] at ha ⊢
          exact ha) (er.symm i)
        simpa using h0
  rw [isNMDSMatrix_def, isNMDS_def, isMDSMatrix_def]
  change IsNMDS G.generatedBy ↔ ¬ TauCeti.IsMDS G.generatedBy ∧ _
  constructor
  · intro ⟨_, _, hdC, hdDual⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hMDS
      have h1 := hMDS.hammingMinDist_eq
      rw [hdimC, hcard] at h1 hdC
      omega
    · rw [← hd_dual_iff]
      omega
    · rw [← hd_C_iff]
      omega
  · rintro ⟨hnotMDS, h1, h2⟩
    refine ⟨hC_ne, hCdual_ne, ?_, ?_⟩
    · have hle : (G.generatedBy : Set (Fin n ⊕ Fin n → F)).hammingMinDist ≤ n := by
        have hub := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC_ne
        rw [hdimC, hcard] at hub
        by_contra hgt
        apply hnotMDS
        rw [TauCeti.isMDS_def]
        refine ⟨hC_ne, ?_⟩
        rw [hdimC, hcard]
        omega
      have hge : n ≤ (G.generatedBy : Set (Fin n ⊕ Fin n → F)).hammingMinDist := hd_C_iff.mpr h2
      rw [hdimC, hcard]
      omega
    · have hC_top : G.generatedBy ≠ ⊤ := by
        intro htop
        have hdim_top := hdimC
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hdim_top
        omega
      have hnotMDS_dual : ¬ TauCeti.IsMDS G.generatedBy.euclideanDual := by
        rwa [← TauCeti.isMDS_iff_isMDS_euclideanDual hC_ne hC_top]
      have hle : (G.generatedBy.euclideanDual : Set (Fin n ⊕ Fin n → F)).hammingMinDist ≤ n := by
        have hub := TauCeti.finrank_add_hammingMinDist_le_card_add_one hCdual_ne
        rw [hdimDual, hcard] at hub
        by_contra hgt
        apply hnotMDS_dual
        rw [TauCeti.isMDS_def]
        refine ⟨hCdual_ne, ?_⟩
        rw [hdimDual, hcard]
        omega
      have hge : n ≤ (G.generatedBy.euclideanDual : Set (Fin n ⊕ Fin n → F)).hammingMinDist :=
        hd_dual_iff.mpr h1
      rw [hdimC]
      omega

end Characterizations

/-! ### Diagonal and permutation invariance (`Lemma_DMD_MDS`, `Corollary_DMD_MDS`) -/

section InvarianceHelpers

variable {F : Type*} [Field F]

private lemma submatrix_diagonal_mul_diagonal {n g : ℕ} (d₁ d₂ : Fin n → F)
    (M : Matrix (Fin n) (Fin n) F) (r c : Fin g → Fin n) :
    (Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix r c =
      Matrix.diagonal (d₁ ∘ r) * M.submatrix r c * Matrix.diagonal (d₂ ∘ c) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma isUnit_submatrix_diagonal_mul_diagonal_iff {n g : ℕ} {d₁ d₂ : Fin n → F}
    (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0)
    (M : Matrix (Fin n) (Fin n) F) (r c : Fin g → Fin n) :
    IsUnit ((Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix r c) ↔
      IsUnit (M.submatrix r c) := by
  classical
  rw [submatrix_diagonal_mul_diagonal, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  have h1 : (∏ i, d₁ (r i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd₁ (r i)
  have h2 : (∏ j, d₂ (c j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd₂ (c j)
  simp [h1, h2]

private lemma inv_diagonal_field {n : ℕ} {d : Fin n → F} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hd]
  · simp [hij]

private lemma isInvolutory_conj_diagonal_iff {n : ℕ} {d : Fin n → F} (hd : ∀ i, d i ≠ 0)
    (M : Matrix (Fin n) (Fin n) F) :
    IsInvolutory (Matrix.diagonal d * M * (Matrix.diagonal d)⁻¹) ↔ IsInvolutory M := by
  classical
  have hinv := inv_diagonal_field hd
  have hmul : Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hd]
    · simp [hij]
  have hmul' : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hd]
    · simp [hij]
  rw [hinv, isInvolutory_def, isInvolutory_def]
  constructor
  · intro h
    have h1 : Matrix.diagonal (fun i ↦ (d i)⁻¹) *
        ((Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹)) *
          (Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹))) *
        Matrix.diagonal d =
        Matrix.diagonal (fun i ↦ (d i)⁻¹) * 1 * Matrix.diagonal d := by
      rw [h]
    have hL : Matrix.diagonal (fun i ↦ (d i)⁻¹) *
        ((Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹)) *
          (Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹))) *
        Matrix.diagonal d = M * M := by
      calc Matrix.diagonal (fun i ↦ (d i)⁻¹) *
            ((Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹)) *
              (Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹))) *
            Matrix.diagonal d
          = (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * M *
              (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * M *
              (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) := by
            simp only [Matrix.mul_assoc]
        _ = M * M := by simp [hmul]
    have hR : Matrix.diagonal (fun i ↦ (d i)⁻¹) * (1 : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal d = 1 := by
      rw [Matrix.mul_one, hmul]
    rw [hL, hR] at h1
    exact h1
  · intro h
    calc (Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹)) *
          (Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹))
        = Matrix.diagonal d * M * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * M *
            Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * (M * M) * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
          simp [hmul, Matrix.mul_assoc]
      _ = 1 := by rw [h, Matrix.mul_one, hmul']

private lemma submatrix_permMatrix_mul_permMatrix {n g : ℕ} (σ τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) F) (r c : Fin g → Fin n) :
    (σ.permMatrix F * M * τ.permMatrix F).submatrix r c =
      M.submatrix (σ ∘ r) (τ.symm ∘ c) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Equiv.Perm.permMatrix,
    Function.comp_apply]
  rw [Finset.sum_eq_single (τ.symm (c j))]
  · simp
  · intro x _ hx
    have hne : τ x ≠ c j := fun h ↦ hx ((τ.symm_apply_eq (x := c j) (y := x)).mpr h.symm).symm
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

end InvarianceHelpers

section Invariance

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Lemma 2 (`\label{Lemma_DMD_MDS}`, MDS part)**: Multiplying `M` on the left and right by
nonsingular diagonal matrices `diagonal d₁` and `diagonal d₂` preserves `IsMDSMatrix`. -/
theorem isMDSMatrix_diagonal_mul_diagonal_iff {n : ℕ} {d₁ d₂ : Fin n → F}
    (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) (M : Matrix (Fin n) (Fin n) F) :
    IsMDSMatrix (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) ↔ IsMDSMatrix M := by
  cases n with
  | zero => simp
  | succ m =>
    rw [isMDSMatrix_iff_forall_submatrix_isUnit (by omega),
      isMDSMatrix_iff_forall_submatrix_isUnit (by omega)]
    refine forall₃_congr fun g _ _ ↦ forall₄_congr fun r c _ _ ↦ ?_
    exact isUnit_submatrix_diagonal_mul_diagonal_iff hd₁ hd₂ M r c

private lemma isNMDSMatrix_fin_one_iff (A : Matrix (Fin 1) (Fin 1) F) :
    IsNMDSMatrix A ↔ A 0 0 = 0 := by
  rw [isNMDSMatrix_def, isNMDS_def]
  let G := Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) F) A
  let H := Matrix.fromCols (-Aᵀ) (1 : Matrix (Fin 1) (Fin 1) F)
  have h1 : G.generatedBy ≠ ⊥ := fromCols_one_generatedBy_ne_bot le_rfl A
  have h2 : G.generatedBy.euclideanDual ≠ ⊥ := fromCols_one_euclideanDual_ne_bot le_rfl A
  have hdim : Module.finrank F G.generatedBy = 1 := finrank_fromCols_one A
  have hcard : Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by simp
  have hG_pcm : LinearCode.IsParityCheckMatrix G.generatedBy.euclideanDual G := by
    rw [LinearCode.isParityCheckMatrix_def]
    exact checkedBy_eq_euclideanDual_generatedBy G
  have hH_pcm : LinearCode.IsParityCheckMatrix G.generatedBy H := by
    rw [LinearCode.isParityCheckMatrix_def]
    exact (Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one A).symm
  rw [and_iff_right h1, and_iff_right h2, hdim, hcard]
  by_cases hA : A 0 0 = 0
  · simp only [hA, iff_true]
    set dC := (G.generatedBy : Set (Fin 1 ⊕ Fin 1 → F)).hammingMinDist
    set dDual := (G.generatedBy.euclideanDual : Set (Fin 1 ⊕ Fin 1 → F)).hammingMinDist
    have hge1 : 1 ≤ dC := by
      rw [LinearCode.le_hammingMinDist_iff_linearIndepOn_col h1 hH_pcm le_rfl]
      intro s hs
      have hemp : s = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hle1 : ({x} : Set (Fin 1 ⊕ Fin 1)).ncard ≤ s.ncard :=
          Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hx)
        rw [Set.ncard_singleton] at hle1
        omega
      rw [hemp]
      exact linearIndepOn_empty _ _
    have hnot2 : ¬ 2 ≤ dC := by
      rw [LinearCode.two_le_hammingMinDist_iff_col_ne_zero h1 hH_pcm]
      push Not
      refine ⟨Sum.inl 0, ?_⟩
      ext i
      fin_cases i
      simp [H, hA]
    have hge1_dual : 1 ≤ dDual := by
      rw [LinearCode.le_hammingMinDist_iff_linearIndepOn_col h2 hG_pcm le_rfl]
      intro s hs
      have hemp : s = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hle1 : ({x} : Set (Fin 1 ⊕ Fin 1)).ncard ≤ s.ncard :=
          Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hx)
        rw [Set.ncard_singleton] at hle1
        omega
      rw [hemp]
      exact linearIndepOn_empty _ _
    have hnot2_dual : ¬ 2 ≤ dDual := by
      rw [LinearCode.two_le_hammingMinDist_iff_col_ne_zero h2 hG_pcm]
      push Not
      refine ⟨Sum.inr 0, ?_⟩
      ext i
      fin_cases i
      simp [G, hA]
    exact ⟨by omega, by omega⟩
  · simp only [hA, iff_false]
    intro ⟨hdC, _⟩
    have hMDS : IsMDSMatrix A := by
      rw [isMDSMatrix_iff_forall_submatrix_isUnit le_rfl]
      intro g hg1 hg r c _ _
      have hg_eq : g = 1 := by omega
      subst hg_eq
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
      have hr0 : r 0 = 0 := Subsingleton.elim _ _
      have hc0 : c 0 = 0 := Subsingleton.elim _ _
      simpa [hr0, hc0] using hA
    have h1' := hMDS.hammingMinDist_eq
    rw [hdim, hcard] at h1'
    omega

/-- **Lemma 2 (`\label{Lemma_DMD_MDS}`, NMDS part)**: Multiplying `M` on the left and right by
nonsingular diagonal matrices `diagonal d₁` and `diagonal d₂` preserves `IsNMDSMatrix`. -/
theorem isNMDSMatrix_diagonal_mul_diagonal_iff {n : ℕ} {d₁ d₂ : Fin n → F}
    (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) (M : Matrix (Fin n) (Fin n) F) :
    IsNMDSMatrix (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) ↔ IsNMDSMatrix M := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    simp
  · rw [isNMDSMatrix_fin_one_iff, isNMDSMatrix_fin_one_iff]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, hd₁ 0, hd₂ 0]
  · rw [isNMDSMatrix_iff_forall_submatrix (by omega),
      isNMDSMatrix_iff_forall_submatrix (by omega),
      isMDSMatrix_diagonal_mul_diagonal_iff hd₁ hd₂]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · refine forall₃_congr fun g _ _ ↦ forall₄_congr fun r c _ _ ↦ ?_
      refine exists_congr fun r' ↦ and_congr Iff.rfl ?_
      have hsub : ((Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix r c).submatrix r' id =
          (Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix (r ∘ r') c := by
        ext i j; rfl
      have hsub' : (M.submatrix r c).submatrix r' id = M.submatrix (r ∘ r') c := by
        ext i j; rfl
      rw [hsub, hsub']
      exact isUnit_submatrix_diagonal_mul_diagonal_iff hd₁ hd₂ M (r ∘ r') c
    · refine forall₃_congr fun g _ _ ↦ forall₄_congr fun r c _ _ ↦ ?_
      refine exists_congr fun c' ↦ and_congr Iff.rfl ?_
      have hsub : ((Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix r c).submatrix id c' =
          (Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix r (c ∘ c') := by
        ext i j; rfl
      have hsub' : (M.submatrix r c).submatrix id c' = M.submatrix r (c ∘ c') := by
        ext i j; rfl
      rw [hsub, hsub']
      exact isUnit_submatrix_diagonal_mul_diagonal_iff hd₁ hd₂ M r (c ∘ c')

/-- **Corollary 1 (`\label{Corollary_DMD_MDS}`, involutory MDS part)**: For any nonsingular diagonal
matrix `D = diagonal d`, `D * M * D⁻¹` is an involutory MDS matrix if and only if `M` is an
involutory MDS matrix. -/
theorem isInvolutory_mds_conj_diagonal_iff {n : ℕ} {d : Fin n → F} (hd : ∀ i, d i ≠ 0)
    (M : Matrix (Fin n) (Fin n) F) :
    (IsInvolutory (Matrix.diagonal d * M * (Matrix.diagonal d)⁻¹) ∧
        IsMDSMatrix (Matrix.diagonal d * M * (Matrix.diagonal d)⁻¹)) ↔
      (IsInvolutory M ∧ IsMDSMatrix M) := by
  refine and_congr (isInvolutory_conj_diagonal_iff hd M) ?_
  rw [inv_diagonal_field hd]
  exact isMDSMatrix_diagonal_mul_diagonal_iff hd (fun i ↦ inv_ne_zero (hd i)) M

/-- **Corollary 1 (`\label{Corollary_DMD_MDS}`, involutory NMDS part)**: For any nonsingular
diagonal matrix `D = diagonal d`, `D * M * D⁻¹` is an involutory NMDS matrix if and only if `M` is
an involutory NMDS matrix. -/
theorem isInvolutory_nmds_conj_diagonal_iff {n : ℕ} {d : Fin n → F} (hd : ∀ i, d i ≠ 0)
    (M : Matrix (Fin n) (Fin n) F) :
    (IsInvolutory (Matrix.diagonal d * M * (Matrix.diagonal d)⁻¹) ∧
        IsNMDSMatrix (Matrix.diagonal d * M * (Matrix.diagonal d)⁻¹)) ↔
      (IsInvolutory M ∧ IsNMDSMatrix M) := by
  refine and_congr (isInvolutory_conj_diagonal_iff hd M) ?_
  rw [inv_diagonal_field hd]
  exact isNMDSMatrix_diagonal_mul_diagonal_iff hd (fun i ↦ inv_ne_zero (hd i)) M

/-- **Lemma 3 (`\label{Lemma_PMQ_MDS}`, MDS part)**: Multiplying `M` on the left and right by
permutation matrices `σ.permMatrix F` and `τ.permMatrix F` preserves `IsMDSMatrix`. -/
theorem isMDSMatrix_permMatrix_mul_permMatrix_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) F) :
    IsMDSMatrix (σ.permMatrix F * M * τ.permMatrix F) ↔ IsMDSMatrix M := by
  cases n with
  | zero => simp
  | succ m =>
    rw [isMDSMatrix_iff_forall_submatrix_isUnit (by omega),
      isMDSMatrix_iff_forall_submatrix_isUnit (by omega)]
    constructor
    · intro h g hg1 hg r c hr hc
      have h' := h g hg1 hg (σ.symm ∘ r) (τ ∘ c)
        (σ.symm.injective.comp hr) (τ.injective.comp hc)
      rw [submatrix_permMatrix_mul_permMatrix] at h'
      have hr' : σ ∘ (σ.symm ∘ r) = r := by ext i; simp
      have hc' : τ.symm ∘ (τ ∘ c) = c := by ext j; simp
      rwa [hr', hc'] at h'
    · intro h g hg1 hg r c hr hc
      rw [submatrix_permMatrix_mul_permMatrix]
      exact h g hg1 hg (σ ∘ r) (τ.symm ∘ c) (σ.injective.comp hr) (τ.symm.injective.comp hc)

/-- **Lemma 3 (`\label{Lemma_PMQ_MDS}`, NMDS part)**: Multiplying `M` on the left and right by
permutation matrices `σ.permMatrix F` and `τ.permMatrix F` preserves `IsNMDSMatrix`. -/
theorem isNMDSMatrix_permMatrix_mul_permMatrix_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) F) :
    IsNMDSMatrix (σ.permMatrix F * M * τ.permMatrix F) ↔ IsNMDSMatrix M := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    simp
  · have hσ : σ = 1 := Subsingleton.elim _ _
    have hτ : τ = 1 := Subsingleton.elim _ _
    subst hσ hτ
    simp
  · rw [isNMDSMatrix_iff_forall_submatrix (by omega),
      isNMDSMatrix_iff_forall_submatrix (by omega),
      isMDSMatrix_permMatrix_mul_permMatrix_iff σ τ]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · constructor
      · intro h g hg1 hg r c hr hc
        obtain ⟨r', hr', hu⟩ := h g hg1 hg (σ.symm ∘ r) (τ ∘ c)
          (σ.symm.injective.comp hr) (τ.injective.comp hc)
        refine ⟨r', hr', ?_⟩
        have hsub : ((σ.permMatrix F * M * τ.permMatrix F).submatrix (σ.symm ∘ r) (τ ∘ c)).submatrix
            r' id = (M.submatrix r c).submatrix r' id := by
          ext i j
          have h1 := congrFun (congrFun (submatrix_permMatrix_mul_permMatrix σ τ M
            ((σ.symm ∘ r) ∘ r') (τ ∘ c)) i) j
          simpa using h1
        rwa [hsub] at hu
      · intro h g hg1 hg r c hr hc
        obtain ⟨r', hr', hu⟩ := h g hg1 hg (σ ∘ r) (τ.symm ∘ c)
          (σ.injective.comp hr) (τ.symm.injective.comp hc)
        refine ⟨r', hr', ?_⟩
        have hsub : ((σ.permMatrix F * M * τ.permMatrix F).submatrix r c).submatrix r' id =
            (M.submatrix (σ ∘ r) (τ.symm ∘ c)).submatrix r' id := by
          ext i j
          have h1 := congrFun (congrFun (submatrix_permMatrix_mul_permMatrix σ τ M
            (r ∘ r') c) i) j
          simpa using h1
        rwa [hsub]
    · constructor
      · intro h g hg1 hg r c hr hc
        obtain ⟨c', hc', hu⟩ := h g hg1 hg (σ.symm ∘ r) (τ ∘ c)
          (σ.symm.injective.comp hr) (τ.injective.comp hc)
        refine ⟨c', hc', ?_⟩
        have hsub : ((σ.permMatrix F * M * τ.permMatrix F).submatrix (σ.symm ∘ r) (τ ∘ c)).submatrix
            id c' = (M.submatrix r c).submatrix id c' := by
          ext i j
          have h1 := congrFun (congrFun (submatrix_permMatrix_mul_permMatrix σ τ M
            (σ.symm ∘ r) ((τ ∘ c) ∘ c')) i) j
          simpa using h1
        rwa [hsub] at hu
      · intro h g hg1 hg r c hr hc
        obtain ⟨c', hc', hu⟩ := h g hg1 hg (σ ∘ r) (τ.symm ∘ c)
          (σ.injective.comp hr) (τ.symm.injective.comp hc)
        refine ⟨c', hc', ?_⟩
        have hsub : ((σ.permMatrix F * M * τ.permMatrix F).submatrix r c).submatrix id c' =
            (M.submatrix (σ ∘ r) (τ.symm ∘ c)).submatrix id c' := by
          ext i j
          have h1 := congrFun (congrFun (submatrix_permMatrix_mul_permMatrix σ τ M
            r (c ∘ c')) i) j
          simpa using h1
        rwa [hsub]

/-- **Proposition 1**: In a Finite Field Hadamard MDS matrix `ffHadamard a` of order `2^m`
(`m ≥ 1`), all entries of the first row `a` are pairwise distinct (`Function.Injective a`). -/
theorem ffHadamard_injective_of_isMDSMatrix {m : ℕ} (hm : 1 ≤ m) {a : Fin (2 ^ m) → F}
    (hMDS : IsMDSMatrix (ffHadamard a)) :
    Function.Injective a := by
  intro i j haij
  by_contra hij
  have h2le : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  let k : Fin (2 ^ m) := ⟨i.1 ^^^ j.1, xor_lt_two_pow m i.1 j.1 i.2 j.2⟩
  have hk0 : k ≠ 0 := by
    intro hk
    have hval : i.1 ^^^ j.1 = 0 := congrArg Fin.val hk
    have heq : i.1 = j.1 := by
      apply Nat.eq_of_testBit_eq
      intro t
      have ht : (i.1 ^^^ j.1).testBit t = (0 : ℕ).testBit t := congrArg (·.testBit t) hval
      rw [Nat.testBit_xor, Nat.zero_testBit] at ht
      cases hi : i.1.testBit t <;> cases hj : j.1.testBit t <;> simp_all
    exact hij (Fin.ext heq)
  let r : Fin 2 → Fin (2 ^ m) := ![0, k]
  let c : Fin 2 → Fin (2 ^ m) := ![i, j]
  have hr : Function.Injective r := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact False.elim (hk0 hxy.symm)
    · exact False.elim (hk0 hxy)
    · rfl
  have hc : Function.Injective c := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact False.elim (hij hxy)
    · exact False.elim (hij hxy.symm)
    · rfl
  have hunit := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega) (ffHadamard a)).mp hMDS
    2 (by omega) h2le r c hr hc
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two] at hunit
  have h00 : (ffHadamard a).submatrix r c 0 0 = a i := by simp [r, c]
  have h01 : (ffHadamard a).submatrix r c 0 1 = a j := by simp [r, c]
  have h10 : (ffHadamard a).submatrix r c 1 0 = a j := by
    simp only [Matrix.submatrix_apply, r, c, Matrix.cons_val_one, Matrix.cons_val_zero,
      ffHadamard_apply_xor]
    congr 1
    ext
    change (i.1 ^^^ j.1) ^^^ i.1 = j.1
    rw [Nat.xor_comm i.1 j.1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h11 : (ffHadamard a).submatrix r c 1 1 = a i := by
    simp only [Matrix.submatrix_apply, r, c, Matrix.cons_val_one, ffHadamard_apply_xor]
    congr 1
    ext
    change (i.1 ^^^ j.1) ^^^ j.1 = i.1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [h00, h01, h10, h11, haij, sub_self] at hunit
  exact hunit rfl

end Invariance

end Papers.arxiv_2310_00090
