module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cervantes, Mike Krebs, "Chromatic
   numbers of Cayley graphs of abelian groups: A matrix method", arXiv:2303.06262,
   https://arxiv.org/abs/2303.06262, DOI: https://doi.org/10.1016/j.laa.2023.07.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06262.Defs
public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Isomorphisms of Standardized Abelian Cayley Graphs and Matrix Equivalence

This module formalizes Section 2.1 (`\label{lemma-isomorphisms}` and the remark following it) of
Cervantes and Krebs (*Chromatic numbers of Cayley graphs of abelian groups: A matrix method*,
`arXiv:2303.06262`), establishing subgroup invariance and graph isomorphisms under elementary
column and row operations on Heuberger matrices, together with their characterizations via right
multiplication by unimodular matrices `GL (Fin r) ℤ` and left multiplication by signed permutation
matrices `SignedPerm m`.

## Main declarations

- `Papers.arxiv_2303_06262.isoOfSubgroupEq`,
  `Papers.arxiv_2303_06262.heubergerGraph_heq_of_subgroup_eq`:
  canonical equality and identity-on-cosets isomorphism from `heubergerSubgroup` equality.
- `Papers.arxiv_2303_06262.heubergerSubgroup_permuteCols`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_permuteCols`,
  `Papers.arxiv_2303_06262.heubergerSubgroup_swapCols`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_swapCols`:
  invariance under column permutations (`\label{lemma-isomorphisms}`, item 1).
- `Papers.arxiv_2303_06262.negCol`,
  `Papers.arxiv_2303_06262.heubergerSubgroup_negCol`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_negCol`:
  invariance under negating a column (`\label{lemma-isomorphisms}`, item 2).
- `Papers.arxiv_2303_06262.heubergerSubgroup_addCol`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_addCol`:
  invariance under adding an integer multiple of one column to another
  (`\label{lemma-isomorphisms}`, item 3).
- `Papers.arxiv_2303_06262.heubergerSubgroup_deleteCol`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_deleteCol`,
  `Papers.arxiv_2303_06262.heubergerSubgroup_deleteCol_zero`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_deleteCol_zero`,
  `Papers.arxiv_2303_06262.appendZeroCol`,
  `Papers.arxiv_2303_06262.heubergerSubgroup_appendZeroCol`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_appendZeroCol`:
  invariance under deleting a column in the `ℤ`-span of the remaining columns or deleting/appending
  a zero column (`\label{lemma-isomorphisms}`, item 4).
- `Papers.arxiv_2303_06262.heubergerGraph_iso_permuteRows`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_swapRows`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_scaleRow_neg_one`:
  graph isomorphisms under permuting rows and negating a row (`\label{lemma-isomorphisms}`,
  items 5–6).
- `Papers.arxiv_2303_06262.ColElemStep`, `Papers.arxiv_2303_06262.ColElemReach`,
  `Papers.arxiv_2303_06262.colElemReach_iff_exists_mul_GL`,
  `Papers.arxiv_2303_06262.heubergerSubgroup_mul_GL`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_mul_GL`:
  equivalence of finite compositions of column operations (1)–(3) with right multiplication by
  `U : GL (Fin r) ℤ`.
- `Papers.arxiv_2303_06262.signedPermMatrix`,
  `Papers.arxiv_2303_06262.RowElemStep`, `Papers.arxiv_2303_06262.RowElemReach`,
  `Papers.arxiv_2303_06262.rowElemReach_iff_exists_signedPerm_mul`,
  `Papers.arxiv_2303_06262.heubergerGraphIsoSignedPermMul`,
  `Papers.arxiv_2303_06262.heubergerGraph_iso_signedPerm_mul`:
  equivalence of finite compositions of row operations (5)–(6) with left multiplication by a
  signed permutation matrix.

## Source correspondence

- `main.tex` (arXiv:2303.06262, lines 423–446):
  - `\label{lemma-isomorphisms}` (items 1–6) and explanatory remark (lines 443–444).
  - Unimodular right-multiplication and signed-permutation left-multiplication remark (line 445).
-/

public section

namespace Papers.arxiv_2303_06262

open Matrix

section ColumnOperations

/-- Equality of Heuberger subgroups implies heterogeneous equality of the corresponding standardized
abelian Cayley graphs. -/
theorem heubergerGraph_heq_of_subgroup_eq {m r r' : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {M' : Matrix (Fin m) (Fin r') ℤ} (h : heubergerSubgroup M = heubergerSubgroup M') :
    HEq (heubergerGraph M) (heubergerGraph M') := by
  rw [heubergerGraph_def, heubergerGraph_def]
  have hcongr : ∀ H₁ H₂ : AddSubgroup (Fin m → ℤ), H₁ = H₂ → HEq (sacg H₁) (sacg H₂) := by
    rintro H _ rfl
    exact HEq.rfl
  exact hcongr (heubergerSubgroup M) (heubergerSubgroup M') h

/-- Canonical graph isomorphism `(heubergerGraph M).Iso (heubergerGraph M')` induced by equality of
column-generated subgroups `heubergerSubgroup M = heubergerSubgroup M'`. -/
def isoOfSubgroupEq {m r r' : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {M' : Matrix (Fin m) (Fin r') ℤ} (h : heubergerSubgroup M = heubergerSubgroup M') :
    (heubergerGraph M).Iso (heubergerGraph M') where
  toEquiv := (QuotientAddGroup.quotientAddEquivOfEq h).toEquiv
  map_rel_iff' := by
    intro x y
    rw [heubergerGraph_adj, heubergerGraph_adj]
    let e := QuotientAddGroup.quotientAddEquivOfEq h
    change -(e x) + e y ∈ sacgGenSet (heubergerSubgroup M') ↔
      -x + y ∈ sacgGenSet (heubergerSubgroup M)
    have hdiff : -(e x) + e y = e (-x + y) := by simp [map_add, map_neg]
    rw [hdiff, mem_sacgGenSet_iff, mem_sacgGenSet_iff]
    simp only [← e.injective.eq_iff, map_neg, e, QuotientAddGroup.quotientAddEquivOfEq_mk]

/-- Evaluation of `isoOfSubgroupEq` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem isoOfSubgroupEq_apply_mk {m r r' : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {M' : Matrix (Fin m) (Fin r') ℤ} (h : heubergerSubgroup M = heubergerSubgroup M')
    (v : Fin m → ℤ) :
    isoOfSubgroupEq h (QuotientAddGroup.mk v) = QuotientAddGroup.mk v := by
  exact QuotientAddGroup.quotientAddEquivOfEq_mk h v

/-- Evaluation of `(isoOfSubgroupEq h).symm` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem isoOfSubgroupEq_symm_apply_mk {m r r' : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {M' : Matrix (Fin m) (Fin r') ℤ} (h : heubergerSubgroup M = heubergerSubgroup M')
    (v : Fin m → ℤ) :
    (isoOfSubgroupEq h).symm (QuotientAddGroup.mk v) = QuotientAddGroup.mk v := by
  change (QuotientAddGroup.quotientAddEquivOfEq h).symm (QuotientAddGroup.mk v) =
    QuotientAddGroup.mk v
  exact (QuotientAddGroup.quotientAddEquivOfEq h).symm_apply_eq.mpr
    (QuotientAddGroup.quotientAddEquivOfEq_mk h v).symm

/-- Permuting the columns of `M` leaves `heubergerSubgroup` unchanged
(`\label{lemma-isomorphisms}`, item 1). -/
theorem heubergerSubgroup_permuteCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin r)) :
    heubergerSubgroup (M.submatrix id σ) = heubergerSubgroup M := by
  rw [heubergerSubgroup_def, heubergerSubgroup_def]
  congr 1
  ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨σ j, ?_⟩
    ext i
    simp
  · rintro ⟨j, rfl⟩
    refine ⟨σ.symm j, ?_⟩
    ext i
    simp

/-- Permuting the columns of `M` yields a canonical graph isomorphism preserving cosets
(`\label{lemma-isomorphisms}`, item 1). -/
def heubergerGraph_iso_permuteCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin r)) :
    (heubergerGraph M).Iso (heubergerGraph (M.submatrix id σ)) :=
  isoOfSubgroupEq (heubergerSubgroup_permuteCols M σ).symm

/-- Evaluation of `heubergerGraph_iso_permuteCols` on a coset. -/
@[simp] theorem heubergerGraph_iso_permuteCols_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin r)) (v : Fin m → ℤ) :
    heubergerGraph_iso_permuteCols M σ (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk (heubergerSubgroup_permuteCols M σ).symm v

/-- Swapping two columns of `M` leaves `heubergerSubgroup` unchanged. -/
theorem heubergerSubgroup_swapCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j₁ j₂ : Fin r) :
    heubergerSubgroup (M.swapCols j₁ j₂) = heubergerSubgroup M := by
  rw [swapCols_def]
  exact heubergerSubgroup_permuteCols M (Equiv.swap j₁ j₂)

/-- Swapping two columns of `M` yields a canonical graph isomorphism preserving cosets. -/
def heubergerGraph_iso_swapCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j₁ j₂ : Fin r) :
    (heubergerGraph M).Iso (heubergerGraph (M.swapCols j₁ j₂)) :=
  isoOfSubgroupEq (heubergerSubgroup_swapCols M j₁ j₂).symm

/-- Evaluation of `heubergerGraph_iso_swapCols` on a coset. -/
@[simp] theorem heubergerGraph_iso_swapCols_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (j₁ j₂ : Fin r) (v : Fin m → ℤ) :
    heubergerGraph_iso_swapCols M j₁ j₂ (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk (heubergerSubgroup_swapCols M j₁ j₂).symm v

/-- Negating column `j` of an integer matrix `M`. -/
def negCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) : Matrix (Fin m) (Fin r) ℤ :=
  M.updateCol j fun i ↦ -M i j

/-- Definitional unfolding of `negCol`. -/
theorem negCol_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    negCol M j = M.updateCol j (fun i ↦ -M i j) := by rfl

/-- Entrywise evaluation of `negCol`. -/
@[simp] theorem negCol_apply {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) (i : Fin m)
    (k : Fin r) : negCol M j i k = if k = j then -M i j else M i k := by
  simp [negCol_def, Matrix.updateCol_apply]

/-- Evaluation of `negCol` in the negated column `j`. -/
theorem negCol_apply_same {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) (i : Fin m) :
    negCol M j i j = -M i j := by simp

/-- Evaluation of `negCol` in any column `k ≠ j`. -/
theorem negCol_apply_ne {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) {j k : Fin r} (hk : k ≠ j)
    (i : Fin m) : negCol M j i k = M i k := by simp [hk]

/-- Negating the `j`-th column twice returns `M`. -/
@[simp] theorem negCol_negCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    negCol (negCol M j) j = M := by
  ext i k
  by_cases hk : k = j <;> simp [hk]

/-- The `j`-th column of `negCol M j` is `-heubergerCol M j`. -/
theorem heubergerCol_negCol_same {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    heubergerCol (negCol M j) j = -heubergerCol M j := by
  ext i
  simp

/-- Columns `k ≠ j` of `negCol M j` agree with those of `M`. -/
theorem heubergerCol_negCol_ne {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) {j k : Fin r}
    (hk : k ≠ j) : heubergerCol (negCol M j) k = heubergerCol M k := by
  ext i
  simp [hk]

/-- `negCol M j` equals right multiplication by the diagonal reflection matrix updating entry `j`
to `-1`. -/
theorem negCol_eq_mul_diagonal {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    negCol M j = M * Matrix.diagonal (Function.update (1 : Fin r → ℤ) j (-1)) := by
  ext i k
  by_cases hk : k = j <;> simp [Matrix.mul_diagonal, hk]

/-- Multiplying a column of `M` by `-1` leaves `heubergerSubgroup` unchanged
(`\label{lemma-isomorphisms}`, item 2). -/
theorem heubergerSubgroup_negCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    heubergerSubgroup (negCol M j) = heubergerSubgroup M := by
  refine le_antisymm ?_ ?_ <;> rw [heubergerSubgroup_def, AddSubgroup.closure_le] <;>
    rintro _ ⟨k, rfl⟩
  · by_cases hk : k = j
    · subst hk
      rw [heubergerCol_negCol_same]
      exact AddSubgroup.neg_mem _ (heubergerCol_mem_heubergerSubgroup M k)
    · rw [heubergerCol_negCol_ne M hk]
      exact heubergerCol_mem_heubergerSubgroup M k
  · by_cases hk : k = j
    · subst hk
      have hcol : heubergerCol M k = -heubergerCol (negCol M k) k := by
        rw [heubergerCol_negCol_same, neg_neg]
      rw [hcol]
      exact AddSubgroup.neg_mem _ (heubergerCol_mem_heubergerSubgroup (negCol M k) k)
    · rw [← heubergerCol_negCol_ne M hk]
      exact heubergerCol_mem_heubergerSubgroup (negCol M j) k

/-- Multiplying a column of `M` by `-1` yields a canonical graph isomorphism preserving cosets
(`\label{lemma-isomorphisms}`, item 2). -/
def heubergerGraph_iso_negCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    (heubergerGraph M).Iso (heubergerGraph (negCol M j)) :=
  isoOfSubgroupEq (heubergerSubgroup_negCol M j).symm

/-- Evaluation of `heubergerGraph_iso_negCol` on a coset. -/
@[simp] theorem heubergerGraph_iso_negCol_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (j : Fin r) (v : Fin m → ℤ) :
    heubergerGraph_iso_negCol M j (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk (heubergerSubgroup_negCol M j).symm v

/-- The `j`-th column of `M.addCol a i j` is `heubergerCol M j + a • heubergerCol M i`. -/
theorem heubergerCol_addCol_same {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) (i j : Fin r) :
    heubergerCol (M.addCol a i j) j = heubergerCol M j + a • heubergerCol M i := by
  ext row
  simp

/-- Columns `k ≠ j` of `M.addCol a i j` agree with those of `M`. -/
theorem heubergerCol_addCol_ne {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) {i j k : Fin r}
    (hk : k ≠ j) : heubergerCol (M.addCol a i j) k = heubergerCol M k := by
  ext row
  simp [hk]

/-- `M.addCol a i j` equals right multiplication by `1 + Matrix.single i j a`. -/
theorem addCol_eq_mul_transvection {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ)
    (i j : Fin r) : M.addCol a i j = M * (1 + Matrix.single i j a) := by
  ext row col
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.addCol_apply]
  by_cases hcol : col = j
  · subst hcol
    simp [Matrix.mul_apply, Matrix.single, mul_comm]
  · simp [Matrix.mul_apply, Matrix.single, hcol, Ne.symm hcol]

/-- Replacing column `j` with `y_j + a * y_i` (`i ≠ j`) leaves `heubergerSubgroup` unchanged
(`\label{lemma-isomorphisms}`, item 3). -/
theorem heubergerSubgroup_addCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) {i j : Fin r}
    (hij : i ≠ j) : heubergerSubgroup (M.addCol a i j) = heubergerSubgroup M := by
  refine le_antisymm ?_ ?_ <;> rw [heubergerSubgroup_def, AddSubgroup.closure_le] <;>
    rintro _ ⟨k, rfl⟩
  · by_cases hk : k = j
    · subst hk
      rw [heubergerCol_addCol_same]
      exact AddSubgroup.add_mem _ (heubergerCol_mem_heubergerSubgroup M k)
        (AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup M i) a)
    · rw [heubergerCol_addCol_ne M a hk]
      exact heubergerCol_mem_heubergerSubgroup M k
  · by_cases hk : k = j
    · subst hk
      have hcol : heubergerCol M k =
          heubergerCol (M.addCol a i k) k - a • heubergerCol (M.addCol a i k) i := by
        rw [heubergerCol_addCol_same, heubergerCol_addCol_ne M a hij, add_sub_cancel_right]
      rw [hcol]
      exact AddSubgroup.sub_mem _ (heubergerCol_mem_heubergerSubgroup (M.addCol a i k) k)
        (AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup (M.addCol a i k) i) a)
    · rw [← heubergerCol_addCol_ne M a hk]
      exact heubergerCol_mem_heubergerSubgroup (M.addCol a i j) k

/-- Replacing column `j` with `y_j + a * y_i` (`i ≠ j`) yields a canonical graph isomorphism
preserving cosets (`\label{lemma-isomorphisms}`, item 3). -/
def heubergerGraph_iso_addCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) {i j : Fin r}
    (hij : i ≠ j) : (heubergerGraph M).Iso (heubergerGraph (M.addCol a i j)) :=
  isoOfSubgroupEq (heubergerSubgroup_addCol M a hij).symm

/-- Evaluation of `heubergerGraph_iso_addCol` on a coset. -/
@[simp] theorem heubergerGraph_iso_addCol_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (a : ℤ) {i j : Fin r} (hij : i ≠ j) (v : Fin m → ℤ) :
    heubergerGraph_iso_addCol M a hij (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk (heubergerSubgroup_addCol M a hij).symm v

/-- Membership in `heubergerSubgroup M` coincides with membership in the `ℤ`-span of the columns
of `M`. -/
theorem mem_heubergerSubgroup_iff_mem_span {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (v : Fin m → ℤ) :
    v ∈ heubergerSubgroup M ↔ v ∈ Submodule.span ℤ (Set.range (heubergerCol M)) := by
  rw [heubergerSubgroup_def, ← AddSubgroup.toIntSubmodule_closure]
  rfl

/-- Deleting column `j₀` when it lies in the `ℤ`-span of the remaining columns leaves
`heubergerSubgroup` unchanged (`\label{lemma-isomorphisms}`, item 4). -/
theorem heubergerSubgroup_deleteCol {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1))
    (hj₀ : heubergerCol M j₀ ∈ heubergerSubgroup (M.submatrix id j₀.succAbove)) :
    heubergerSubgroup (M.submatrix id j₀.succAbove) = heubergerSubgroup M := by
  refine le_antisymm ?_ ?_ <;> rw [heubergerSubgroup_def, AddSubgroup.closure_le] <;>
    rintro _ ⟨k, rfl⟩
  · have hcol : heubergerCol (M.submatrix id j₀.succAbove) k =
        heubergerCol M (j₀.succAbove k) := by
      ext i
      simp
    rw [hcol]
    exact heubergerCol_mem_heubergerSubgroup M (j₀.succAbove k)
  · by_cases hk : k = j₀
    · subst hk
      exact hj₀
    · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      have hcol : heubergerCol M (j₀.succAbove k') =
          heubergerCol (M.submatrix id j₀.succAbove) k' := by
        ext i
        simp
      rw [hcol]
      exact heubergerCol_mem_heubergerSubgroup (M.submatrix id j₀.succAbove) k'

/-- Deleting a column in the `ℤ`-span of the remaining columns yields a canonical graph isomorphism
preserving cosets (`\label{lemma-isomorphisms}`, item 4). -/
def heubergerGraph_iso_deleteCol {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1))
    (hj₀ : heubergerCol M j₀ ∈ heubergerSubgroup (M.submatrix id j₀.succAbove)) :
    (heubergerGraph M).Iso (heubergerGraph (M.submatrix id j₀.succAbove)) :=
  isoOfSubgroupEq (heubergerSubgroup_deleteCol M j₀ hj₀).symm

/-- Evaluation of `heubergerGraph_iso_deleteCol` on a coset. -/
@[simp] theorem heubergerGraph_iso_deleteCol_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin (r + 1)) ℤ) (j₀ : Fin (r + 1))
    (hj₀ : heubergerCol M j₀ ∈ heubergerSubgroup (M.submatrix id j₀.succAbove))
    (v : Fin m → ℤ) :
    heubergerGraph_iso_deleteCol M j₀ hj₀ (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk (heubergerSubgroup_deleteCol M j₀ hj₀).symm v

/-- Deleting an all-zero column leaves `heubergerSubgroup` unchanged
(`\label{lemma-isomorphisms}`, item 4, special case). -/
theorem heubergerSubgroup_deleteCol_zero {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1)) (hj₀ : heubergerCol M j₀ = 0) :
    heubergerSubgroup (M.submatrix id j₀.succAbove) = heubergerSubgroup M :=
  heubergerSubgroup_deleteCol M j₀ (hj₀ ▸ zero_mem _)

/-- Deleting an all-zero column yields a canonical graph isomorphism preserving cosets
(`\label{lemma-isomorphisms}`, item 4, special case). -/
def heubergerGraph_iso_deleteCol_zero {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1)) (hj₀ : heubergerCol M j₀ = 0) :
    (heubergerGraph M).Iso (heubergerGraph (M.submatrix id j₀.succAbove)) :=
  isoOfSubgroupEq (heubergerSubgroup_deleteCol_zero M j₀ hj₀).symm

/-- Evaluation of `heubergerGraph_iso_deleteCol_zero` on a coset. -/
@[simp] theorem heubergerGraph_iso_deleteCol_zero_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin (r + 1)) ℤ) (j₀ : Fin (r + 1)) (hj₀ : heubergerCol M j₀ = 0)
    (v : Fin m → ℤ) :
    heubergerGraph_iso_deleteCol_zero M j₀ hj₀ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk (heubergerSubgroup_deleteCol_zero M j₀ hj₀).symm v

/-- Append an all-zero column on the right of `M`. -/
def appendZeroCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Matrix (Fin m) (Fin (r + 1)) ℤ :=
  Matrix.of fun i ↦ Fin.snoc (M i) 0

/-- Definitional unfolding of `appendZeroCol`. -/
theorem appendZeroCol_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    appendZeroCol M = Matrix.of (fun i ↦ Fin.snoc (M i) 0) := by rfl

/-- Entry of `appendZeroCol M` in the original columns `j.castSucc`. -/
@[simp] theorem appendZeroCol_castSucc {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m)
    (j : Fin r) : appendZeroCol M i j.castSucc = M i j := by
  simp [appendZeroCol_def]

/-- Entry of `appendZeroCol M` in the appended last column `Fin.last r`. -/
@[simp] theorem appendZeroCol_last {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) :
    appendZeroCol M i (Fin.last r) = 0 := by
  simp [appendZeroCol_def]

/-- Deleting the appended last column of `appendZeroCol M` via `Fin.castSucc` recovers `M`. -/
@[simp] theorem appendZeroCol_submatrix_castSucc {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    (appendZeroCol M).submatrix id Fin.castSucc = M := by
  ext i j
  simp

/-- Deleting the appended last column of `appendZeroCol M` recovers `M`. -/
theorem appendZeroCol_deleteCol_last {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    (appendZeroCol M).submatrix id (Fin.last r).succAbove = M := by
  rw [Fin.succAbove_last, appendZeroCol_submatrix_castSucc]

/-- Appending an all-zero column leaves `heubergerSubgroup` unchanged. -/
theorem heubergerSubgroup_appendZeroCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    heubergerSubgroup (appendZeroCol M) = heubergerSubgroup M := by
  have hcol : heubergerCol (appendZeroCol M) (Fin.last r) = 0 := by
    ext i
    simp
  have hdel := heubergerSubgroup_deleteCol_zero (appendZeroCol M) (Fin.last r) hcol
  simpa only [appendZeroCol_deleteCol_last] using hdel.symm

/-- Appending an all-zero column yields a canonical graph isomorphism preserving cosets. -/
def heubergerGraph_iso_appendZeroCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    (heubergerGraph M).Iso (heubergerGraph (appendZeroCol M)) :=
  isoOfSubgroupEq (heubergerSubgroup_appendZeroCol M).symm

/-- Evaluation of `heubergerGraph_iso_appendZeroCol` on a coset. -/
@[simp] theorem heubergerGraph_iso_appendZeroCol_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (v : Fin m → ℤ) :
    heubergerGraph_iso_appendZeroCol M (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk (heubergerSubgroup_appendZeroCol M).symm v

end ColumnOperations

section RowOperations

private lemma heubergerSubgroup_map_of_mulVec {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) (hmul : ∀ c : Fin r → ℤ, e (M *ᵥ c) = M' *ᵥ c) :
    AddSubgroup.map e.toAddMonoidHom (heubergerSubgroup M) = heubergerSubgroup M' := by
  ext v
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, mem_heubergerSubgroup_iff]
  constructor
  · rintro ⟨u, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, (hmul c).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨M *ᵥ c, ⟨c, rfl⟩, hmul c⟩

private def quotientAddCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (G' : AddSubgroup G) (H' : AddSubgroup H) (e : G ≃+ H)
    (he : AddSubgroup.map e.toAddMonoidHom G' = H') : (G ⧸ G') ≃+ (H ⧸ H') :=
  let fwd : (G ⧸ G') →+ (H ⧸ H') :=
    QuotientAddGroup.map G' H' e.toAddMonoidHom fun x hx ↦ by
      rw [AddSubgroup.mem_comap, ← he]
      exact AddSubgroup.mem_map_of_mem _ hx
  let bwd : (H ⧸ H') →+ (G ⧸ G') :=
    QuotientAddGroup.map H' G' e.symm.toAddMonoidHom fun y hy ↦ by
      rw [AddSubgroup.mem_comap]
      obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp (he ▸ hy)
      simpa using hx
  { toFun := fwd
    invFun := bwd
    left_inv x := QuotientAddGroup.induction_on x fun v ↦ by
      dsimp only [fwd, bwd]
      rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk]
      simp
    right_inv y := QuotientAddGroup.induction_on y fun v ↦ by
      dsimp only [fwd, bwd]
      rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk]
      simp
    map_add' := fwd.map_add }

private lemma quotientAddCongr_apply_mk {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (G' : AddSubgroup G) (H' : AddSubgroup H) (e : G ≃+ H)
    (he : AddSubgroup.map e.toAddMonoidHom G' = H') (v : G) :
    quotientAddCongr G' H' e he (QuotientAddGroup.mk v) = QuotientAddGroup.mk (e v) := by
  have hle : G' ≤ AddSubgroup.comap e.toAddMonoidHom H' := fun x hx ↦ by
    rw [AddSubgroup.mem_comap, ← he]
    exact AddSubgroup.mem_map_of_mem _ hx
  change QuotientAddGroup.map G' H' e.toAddMonoidHom hle (QuotientAddGroup.mk v) =
    QuotientAddGroup.mk (e v)
  exact QuotientAddGroup.map_mk G' H' e.toAddMonoidHom hle v

private def isoOfAddEquiv {m r r' : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {M' : Matrix (Fin m) (Fin r') ℤ} (e : (Fin m → ℤ) ≃+ (Fin m → ℤ))
    (hsub : AddSubgroup.map e.toAddMonoidHom (heubergerSubgroup M) = heubergerSubgroup M')
    (hgen : e '' symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)) =
      symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ))) :
    (heubergerGraph M).Iso (heubergerGraph M') :=
  let q : sacgGroup M ≃+ sacgGroup M' :=
    quotientAddCongr (heubergerSubgroup M) (heubergerSubgroup M') e hsub
  { toEquiv := q.toEquiv
    map_rel_iff' := by
      intro x y
      rw [heubergerGraph_adj, heubergerGraph_adj]
      have himg : q '' sacgGenSet (heubergerSubgroup M) =
          sacgGenSet (heubergerSubgroup M') := by
        rw [sacgGenSet_eq_image, sacgGenSet_eq_image, ← Set.image_comp]
        have hcomp : ((q : sacgGroup M → sacgGroup M') ∘ QuotientAddGroup.mk) =
            (QuotientAddGroup.mk ∘ (e : (Fin m → ℤ) → (Fin m → ℤ))) := by
          ext v
          exact quotientAddCongr_apply_mk (heubergerSubgroup M) (heubergerSubgroup M') e hsub v
        rw [hcomp, Set.image_comp, hgen]
      change -(q x) + q y ∈ sacgGenSet (heubergerSubgroup M') ↔
        -x + y ∈ sacgGenSet (heubergerSubgroup M)
      rw [← himg, ← map_neg, ← map_add, q.injective.mem_set_image] }

private lemma isoOfAddEquiv_apply_mk {m r r' : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {M' : Matrix (Fin m) (Fin r') ℤ} (e : (Fin m → ℤ) ≃+ (Fin m → ℤ))
    (hsub : AddSubgroup.map e.toAddMonoidHom (heubergerSubgroup M) = heubergerSubgroup M')
    (hgen : e '' symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)) =
      symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ))) (v : Fin m → ℤ) :
    isoOfAddEquiv e hsub hgen (QuotientAddGroup.mk v) = QuotientAddGroup.mk (e v) := by
  exact quotientAddCongr_apply_mk (heubergerSubgroup M) (heubergerSubgroup M') e hsub v

private def permuteVecAddEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Fin m → ℤ) ≃+ (Fin m → ℤ) where
  toFun v := v ∘ σ
  invFun v := v ∘ σ.symm
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl

private lemma permuteVec_symmGenSet {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permuteVecAddEquiv σ '' symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)) =
      symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)) := by
  have hsingle : ∀ (τ : Equiv.Perm (Fin m)) (k : Fin m),
      (fun i ↦ (Pi.single k (1 : ℤ) : Fin m → ℤ) (τ i)) = Pi.single (τ.symm k) (1 : ℤ) := by
    intro τ k
    ext i
    simp [Pi.single_apply, eq_comm, Equiv.eq_symm_apply]
  ext w
  simp only [Set.mem_image, mem_symmGenSet_iff]
  constructor
  · rintro ⟨v, ⟨k, rfl | rfl⟩, rfl⟩
    · exact ⟨σ.symm k, Or.inl (hsingle σ k)⟩
    · refine ⟨σ.symm k, Or.inr ?_⟩
      change (fun i ↦ -(Pi.single k (1 : ℤ) : Fin m → ℤ) (σ i)) = -Pi.single (σ.symm k) (1 : ℤ)
      ext i
      simpa using congrFun (hsingle σ k) i
  · rintro ⟨k, rfl | rfl⟩
    · refine ⟨Pi.single (σ k) (1 : ℤ), ⟨σ k, Or.inl rfl⟩, ?_⟩
      change (fun i ↦ (Pi.single (σ k) (1 : ℤ) : Fin m → ℤ) (σ i)) = Pi.single k (1 : ℤ)
      rw [hsingle σ (σ k), Equiv.symm_apply_apply]
    · refine ⟨-Pi.single (σ k) (1 : ℤ), ⟨σ k, Or.inr rfl⟩, ?_⟩
      change (fun i ↦ -(Pi.single (σ k) (1 : ℤ) : Fin m → ℤ) (σ i)) = -Pi.single k (1 : ℤ)
      ext i
      simpa using congrFun (hsingle σ (σ k)) i

/-- Permuting the rows of `M` by `σ` induces a graph isomorphism `heubergerGraph M ≃g
heubergerGraph (M.submatrix σ id)` (`\label{lemma-isomorphisms}`, item 5). -/
def heubergerGraph_iso_permuteRows {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin m)) :
    (heubergerGraph M).Iso (heubergerGraph (M.submatrix σ id)) :=
  isoOfAddEquiv (permuteVecAddEquiv σ)
    (heubergerSubgroup_map_of_mulVec (permuteVecAddEquiv σ) fun c ↦ by
      ext i
      simp [permuteVecAddEquiv, Matrix.mulVec, dotProduct])
    (permuteVec_symmGenSet σ)

/-- Evaluation of `heubergerGraph_iso_permuteRows` on a coset. -/
@[simp] theorem heubergerGraph_iso_permuteRows_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin m)) (v : Fin m → ℤ) :
    heubergerGraph_iso_permuteRows M σ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (v ∘ σ) :=
  isoOfAddEquiv_apply_mk (permuteVecAddEquiv σ) _ _ v

/-- Swapping two rows of `M` induces a graph isomorphism. -/
def heubergerGraph_iso_swapRows {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i₁ i₂ : Fin m) :
    (heubergerGraph M).Iso (heubergerGraph (M.swapRows i₁ i₂)) :=
  (heubergerGraph_iso_permuteRows M (Equiv.swap i₁ i₂)).trans
    (isoOfSubgroupEq (by rw [swapRows_def]))

/-- Evaluation of `heubergerGraph_iso_swapRows` on a coset. -/
@[simp] theorem heubergerGraph_iso_swapRows_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (i₁ i₂ : Fin m) (v : Fin m → ℤ) :
    heubergerGraph_iso_swapRows M i₁ i₂ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (v ∘ Equiv.swap i₁ i₂) := by
  change isoOfSubgroupEq (by rw [swapRows_def])
    (heubergerGraph_iso_permuteRows M (Equiv.swap i₁ i₂) (QuotientAddGroup.mk v)) =
    QuotientAddGroup.mk (v ∘ Equiv.swap i₁ i₂)
  rw [heubergerGraph_iso_permuteRows_apply_mk, isoOfSubgroupEq_apply_mk]

private def negCoordAddEquiv {m : ℕ} (i₀ : Fin m) : (Fin m → ℤ) ≃+ (Fin m → ℤ) where
  toFun v i := if i = i₀ then -v i else v i
  invFun v i := if i = i₀ then -v i else v i
  left_inv v := by
    ext i
    by_cases hi : i = i₀ <;> simp [hi]
  right_inv v := by
    ext i
    by_cases hi : i = i₀ <;> simp [hi]
  map_add' u v := by
    ext i
    by_cases hi : i = i₀ <;> simp [hi, add_comm]

private lemma negCoord_symmGenSet {m : ℕ} (i₀ : Fin m) :
    negCoordAddEquiv i₀ '' symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)) =
      symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)) := by
  have hmem : ∀ w ∈ symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)),
      negCoordAddEquiv i₀ w ∈ symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)) := by
    rintro w hw
    rw [mem_symmGenSet_iff] at hw ⊢
    rcases hw with ⟨k, rfl | rfl⟩
    · by_cases hk : k = i₀
      · subst hk
        refine ⟨k, Or.inr ?_⟩
        ext i
        by_cases hi : i = k <;> simp [negCoordAddEquiv, hi]
      · refine ⟨k, Or.inl ?_⟩
        ext i
        by_cases hi : i = i₀ <;> simp [negCoordAddEquiv, hi, hk]
    · by_cases hk : k = i₀
      · subst hk
        refine ⟨k, Or.inl ?_⟩
        ext i
        by_cases hi : i = k <;> simp [negCoordAddEquiv, hi]
      · refine ⟨k, Or.inr ?_⟩
        ext i
        by_cases hi : i = i₀ <;> simp [negCoordAddEquiv, hi, hk]
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hmem u hu
  · intro hw
    refine ⟨negCoordAddEquiv i₀ w, hmem w hw, ?_⟩
    exact (negCoordAddEquiv i₀).left_inv w

/-- Multiplying row `i₀` of `M` by `-1` induces a graph isomorphism `heubergerGraph M ≃g
heubergerGraph (M.scaleRow (-1 : ℤˣ) i₀)` (`\label{lemma-isomorphisms}`, item 6). -/
def heubergerGraph_iso_scaleRow_neg_one {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i₀ : Fin m) :
    (heubergerGraph M).Iso (heubergerGraph (M.scaleRow (-1 : ℤˣ) i₀)) :=
  isoOfAddEquiv (negCoordAddEquiv i₀)
    (heubergerSubgroup_map_of_mulVec (negCoordAddEquiv i₀) fun c ↦ by
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp [negCoordAddEquiv, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      · simp [negCoordAddEquiv, Matrix.mulVec, dotProduct, hi])
    (negCoord_symmGenSet i₀)

/-- Evaluation of `heubergerGraph_iso_scaleRow_neg_one` on a coset. -/
@[simp] theorem heubergerGraph_iso_scaleRow_neg_one_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (i₀ : Fin m) (v : Fin m → ℤ) :
    heubergerGraph_iso_scaleRow_neg_one M i₀ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (fun i ↦ if i = i₀ then -v i else v i) :=
  isoOfAddEquiv_apply_mk (negCoordAddEquiv i₀) _ _ v

end RowOperations

section MatrixCharacterization

/-- Single elementary column operation of types (1)–(3) in `\label{lemma-isomorphisms}` on an
`m × r` integer matrix. -/
inductive ColElemStep {m r : ℕ} : Matrix (Fin m) (Fin r) ℤ → Matrix (Fin m) (Fin r) ℤ → Prop
  | permuteCols (M : Matrix (Fin m) (Fin r) ℤ) (σ : Equiv.Perm (Fin r)) :
      ColElemStep M (M.submatrix id σ)
  | negCol (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
      ColElemStep M (Papers.arxiv_2303_06262.negCol M j)
  | addCol (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) {i j : Fin r} (hij : i ≠ j) :
      ColElemStep M (M.addCol a i j)

/-- Swapping two columns is a single `ColElemStep`. -/
theorem ColElemStep.swapCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j₁ j₂ : Fin r) :
    ColElemStep M (M.swapCols j₁ j₂) := by
  rw [Matrix.swapCols_def]
  exact ColElemStep.permuteCols M (Equiv.swap j₁ j₂)

/-- Every `ColElemStep` is reversible. -/
theorem ColElemStep.symm {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ} (h : ColElemStep M M') :
    ColElemStep M' M := by
  cases h with
  | permuteCols σ =>
    have hback : (M.submatrix id σ).submatrix id σ.symm = M := by
      ext i j
      simp
    have h' := ColElemStep.permuteCols (M.submatrix id σ) σ.symm
    rwa [hback] at h'
  | negCol j =>
    have hback :
        Papers.arxiv_2303_06262.negCol (Papers.arxiv_2303_06262.negCol M j) j = M :=
      negCol_negCol M j
    have h' := ColElemStep.negCol (Papers.arxiv_2303_06262.negCol M j) j
    rwa [hback] at h'
  | addCol a hij =>
    rename_i i j
    have hback : (M.addCol a i j).addCol (-a) i j = M := by
      ext row col
      by_cases hcol : col = j
      · subst hcol
        simp [hij]
      · simp [hcol]
    have h' := ColElemStep.addCol (M.addCol a i j) (-a) hij
    rwa [hback] at h'

/-- Finite compositions of column operations (1)–(3). -/
def ColElemReach {m r : ℕ} : Matrix (Fin m) (Fin r) ℤ → Matrix (Fin m) (Fin r) ℤ → Prop :=
  Relation.ReflTransGen ColElemStep

/-- Definitional unfolding of `ColElemReach`. -/
theorem colElemReach_def {m r : ℕ} (M M' : Matrix (Fin m) (Fin r) ℤ) :
    ColElemReach M M' ↔ Relation.ReflTransGen ColElemStep M M' := Iff.rfl

/-- Reflexivity of `ColElemReach`. -/
theorem ColElemReach.refl {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : ColElemReach M M :=
  Relation.ReflTransGen.refl

/-- A single column operation yields `ColElemReach`. -/
theorem ColElemStep.colElemReach {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : ColElemStep M M') : ColElemReach M M' :=
  Relation.ReflTransGen.single h

/-- Transitivity of `ColElemReach`. -/
theorem ColElemReach.trans {m r : ℕ} {M₁ M₂ M₃ : Matrix (Fin m) (Fin r) ℤ}
    (h₁ : ColElemReach M₁ M₂) (h₂ : ColElemReach M₂ M₃) : ColElemReach M₁ M₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Symmetry of `ColElemReach`. -/
theorem ColElemReach.symm {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : ColElemReach M M') : ColElemReach M' M := by
  induction h with
  | refl => exact ColElemReach.refl M
  | tail _ hstep ih => exact hstep.symm.colElemReach.trans ih

/-- Every `ColElemStep` preserves `heubergerSubgroup`. -/
theorem ColElemStep.heubergerSubgroup_eq {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : ColElemStep M M') : heubergerSubgroup M' = heubergerSubgroup M := by
  cases h with
  | permuteCols σ => exact heubergerSubgroup_permuteCols M σ
  | negCol j => exact heubergerSubgroup_negCol M j
  | addCol a hij => exact heubergerSubgroup_addCol M a hij

/-- Any finite composition of column operations (1)–(3) preserves `heubergerSubgroup`. -/
theorem ColElemReach.heubergerSubgroup_eq {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : ColElemReach M M') : heubergerSubgroup M' = heubergerSubgroup M := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.heubergerSubgroup_eq.trans ih

/-- Canonical graph isomorphism induced by `ColElemReach`. -/
def heubergerGraph_iso_of_colElemReach {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : ColElemReach M M') : (heubergerGraph M).Iso (heubergerGraph M') :=
  isoOfSubgroupEq h.heubergerSubgroup_eq.symm

/-- Evaluation of `heubergerGraph_iso_of_colElemReach` on a coset. -/
@[simp] theorem heubergerGraph_iso_of_colElemReach_apply_mk {m r : ℕ}
    {M M' : Matrix (Fin m) (Fin r) ℤ} (h : ColElemReach M M') (v : Fin m → ℤ) :
    heubergerGraph_iso_of_colElemReach h (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk h.heubergerSubgroup_eq.symm v

private lemma submatrix_perm_eq_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin r)) :
    M.submatrix id σ = M * σ⁻¹.permMatrix ℤ := by
  ext i j
  change M i (σ j) = (M i ᵥ* σ⁻¹.permMatrix ℤ) j
  rw [Matrix.vecMul_permMatrix]
  simp [Equiv.Perm.inv_def]

private lemma det_diagonal_update_neg_one {r : ℕ} (j₀ : Fin r) :
    (Matrix.diagonal (Function.update (1 : Fin r → ℤ) j₀ (-1))).det = -1 := by
  rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ j₀)]
  simp

private lemma colElemStep_exists_mul_GL {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : ColElemStep M M') :
    ∃ U : GL (Fin r) ℤ, M' = M * (U : Matrix (Fin r) (Fin r) ℤ) := by
  cases h with
  | permuteCols σ =>
    have hdet : IsUnit (σ⁻¹.permMatrix ℤ).det := by
      rw [Matrix.det_permutation]
      exact Units.isUnit (Equiv.Perm.sign σ⁻¹)
    refine ⟨Matrix.GeneralLinearGroup.mk'' (σ⁻¹.permMatrix ℤ) hdet, ?_⟩
    exact submatrix_perm_eq_mul M σ
  | negCol j =>
    let D : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal (Function.update (1 : Fin r → ℤ) j (-1))
    have hdet : IsUnit D.det := by
      rw [det_diagonal_update_neg_one j]
      exact isUnit_iff_exists_inv.mpr ⟨-1, rfl⟩
    refine ⟨Matrix.GeneralLinearGroup.mk'' D hdet, ?_⟩
    exact negCol_eq_mul_diagonal M j
  | addCol a hij =>
    rename_i i j
    let t : Matrix.TransvectionStruct (Fin r) ℤ := ⟨i, j, hij, a⟩
    refine ⟨(t.toSpecialLinearGroup : GL (Fin r) ℤ), ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.TransvectionStruct.toSpecialLinearGroup_coe, Matrix.TransvectionStruct.toMatrix_mk,
      addCol_eq_mul_transvection]
    rfl

private lemma colElemReach_mul_sl {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (V : Matrix.SpecialLinearGroup (Fin r) ℤ) :
    ColElemReach A (A * (V : Matrix (Fin r) (Fin r) ℤ)) := by
  obtain ⟨T, hT⟩ := Matrix.SpecialLinearGroup.exists_list_transvec_prod V
  rw [hT]
  clear hT V
  induction T generalizing A with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    exact ColElemReach.refl A
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.TransvectionStruct.toSpecialLinearGroup_coe, ← Matrix.mul_assoc]
    have hstep : ColElemStep A (A * t.toMatrix) := by
      have hmul : A * t.toMatrix = A.addCol t.c t.i t.j := by
        rw [Matrix.TransvectionStruct.toMatrix_mk, addCol_eq_mul_transvection]
        rfl
      rw [hmul]
      exact ColElemStep.addCol A t.c t.hij
    exact Relation.ReflTransGen.head hstep (ih (A * t.toMatrix))

/-- **Matrix-multiplication characterization of column operations (1)–(3)** (`main.tex:445`):
`M'` is obtained from `M` by a finite sequence of operations (1)–(3) if and only if
`M' = M * U` for some unimodular matrix `U : GL (Fin r) ℤ`. -/
theorem colElemReach_iff_exists_mul_GL {m r : ℕ} (M M' : Matrix (Fin m) (Fin r) ℤ) :
    ColElemReach M M' ↔ ∃ U : GL (Fin r) ℤ, M' = M * (U : Matrix (Fin r) (Fin r) ℤ) := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨1, by simp⟩
    | tail _ hstep ih =>
      obtain ⟨U₁, hU₁⟩ := ih
      obtain ⟨U₂, hU₂⟩ := colElemStep_exists_mul_GL hstep
      refine ⟨U₁ * U₂, ?_⟩
      rw [hU₂, hU₁, Matrix.mul_assoc, Matrix.GeneralLinearGroup.coe_mul]
  · rintro ⟨U, rfl⟩
    have hunit := Int.units_eq_one_or (Matrix.GeneralLinearGroup.det U)
    rcases hunit with hpos | hneg
    · have hdet : (U : Matrix (Fin r) (Fin r) ℤ).det = 1 := by
        simpa using congrArg Units.val hpos
      exact colElemReach_mul_sl M ⟨(U : Matrix (Fin r) (Fin r) ℤ), hdet⟩
    · have hdet : (U : Matrix (Fin r) (Fin r) ℤ).det = -1 := by
        simpa using congrArg Units.val hneg
      have hr : 0 < r := by
        by_contra hr0
        have hempty : r = 0 := by omega
        subst hempty
        have h1 : (U : Matrix (Fin 0) (Fin 0) ℤ).det = 1 := Matrix.det_isEmpty
        omega
      let j₀ : Fin r := ⟨0, hr⟩
      let D : Matrix (Fin r) (Fin r) ℤ :=
        Matrix.diagonal (Function.update (1 : Fin r → ℤ) j₀ (-1))
      have hDD : D * D = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one with k
        by_cases hk : k = j₀ <;> simp [hk]
      have hDdet : D.det = -1 := det_diagonal_update_neg_one j₀
      have hdetV : (D * (U : Matrix (Fin r) (Fin r) ℤ)).det = 1 := by
        rw [Matrix.det_mul, hDdet, hdet]
        norm_num
      let V : Matrix.SpecialLinearGroup (Fin r) ℤ := ⟨D * (U : Matrix (Fin r) (Fin r) ℤ), hdetV⟩
      have hsplit : M * (U : Matrix (Fin r) (Fin r) ℤ) =
          (negCol M j₀) * (V : Matrix (Fin r) (Fin r) ℤ) := by
        change M * (U : Matrix (Fin r) (Fin r) ℤ) =
          negCol M j₀ * (D * (U : Matrix (Fin r) (Fin r) ℤ))
        rw [negCol_eq_mul_diagonal]
        change M * (U : Matrix (Fin r) (Fin r) ℤ) =
          (M * D) * (D * (U : Matrix (Fin r) (Fin r) ℤ))
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc D D, hDD, Matrix.one_mul]
      rw [hsplit]
      exact Relation.ReflTransGen.head (ColElemStep.negCol M j₀)
        (colElemReach_mul_sl (negCol M j₀) V)

/-- Multiplying `M` on the right by any unimodular matrix `U : GL (Fin r) ℤ` preserves
`heubergerSubgroup`. -/
theorem heubergerSubgroup_mul_GL {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (U : GL (Fin r) ℤ) :
    heubergerSubgroup (M * (U : Matrix (Fin r) (Fin r) ℤ)) = heubergerSubgroup M :=
  ((colElemReach_iff_exists_mul_GL M (M * (U : Matrix (Fin r) (Fin r) ℤ))).mpr
    ⟨U, rfl⟩).heubergerSubgroup_eq

/-- Multiplying `M` on the right by any unimodular matrix `U : GL (Fin r) ℤ` yields a canonical
graph isomorphism preserving cosets. -/
def heubergerGraph_iso_mul_GL {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (U : GL (Fin r) ℤ) :
    (heubergerGraph M).Iso (heubergerGraph (M * (U : Matrix (Fin r) (Fin r) ℤ))) :=
  isoOfSubgroupEq (heubergerSubgroup_mul_GL M U).symm

/-- Evaluation of `heubergerGraph_iso_mul_GL` on a coset. -/
@[simp] theorem heubergerGraph_iso_mul_GL_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (U : GL (Fin r) ℤ) (v : Fin m → ℤ) :
    heubergerGraph_iso_mul_GL M U (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  isoOfSubgroupEq_apply_mk (heubergerSubgroup_mul_GL M U).symm v

/-- The `m × m` integer signed permutation matrix associated to `p : SignedPerm m`, satisfying
`(signedPermMatrix p * M) i j = (if p.sign i then -1 else 1) * M (p.perm i) j`. -/
def signedPermMatrix {m : ℕ} (p : SignedPerm m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if j = p.perm i then (if p.sign i then -1 else 1) else 0

/-- Definitional unfolding of `signedPermMatrix`. -/
theorem signedPermMatrix_def {m : ℕ} (p : SignedPerm m) :
    signedPermMatrix p =
      Matrix.of fun i j ↦ if j = p.perm i then (if p.sign i then -1 else 1) else 0 := by rfl

/-- Entrywise evaluation of `signedPermMatrix`. -/
@[simp] theorem signedPermMatrix_apply {m : ℕ} (p : SignedPerm m) (i j : Fin m) :
    signedPermMatrix p i j = if j = p.perm i then (if p.sign i then -1 else 1) else 0 := by rfl

/-- The signed permutation matrix of `1 : SignedPerm m` is the identity matrix. -/
@[simp] theorem signedPermMatrix_one (m : ℕ) :
    signedPermMatrix (1 : SignedPerm m) = 1 := by
  ext i j
  by_cases hij : j = i
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

/-- Multiplicativity (contravariant) of `signedPermMatrix`:
`signedPermMatrix (p * q) = signedPermMatrix q * signedPermMatrix p`. -/
theorem signedPermMatrix_mul {m : ℕ} (p q : SignedPerm m) :
    signedPermMatrix (p * q) = signedPermMatrix q * signedPermMatrix p := by
  ext i k
  rw [signedPermMatrix_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (q.perm i)]
  · simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, SignedPerm.mul_sign]
    by_cases hqk : k = p.perm (q.perm i)
    · subst hqk
      by_cases hp : p.sign (q.perm i) = true <;> by_cases hq : q.sign i = true <;>
        simp [hp, hq]
    · simp [hqk]
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ (q.perm i)) hmem

/-- Left inverse property for `signedPermMatrix`. -/
@[simp] theorem signedPermMatrix_inv_mul {m : ℕ} (p : SignedPerm m) :
    signedPermMatrix p⁻¹ * signedPermMatrix p = 1 := by
  rw [← signedPermMatrix_mul, mul_inv_cancel, signedPermMatrix_one]

/-- Right inverse property for `signedPermMatrix`. -/
@[simp] theorem signedPermMatrix_mul_inv {m : ℕ} (p : SignedPerm m) :
    signedPermMatrix p * signedPermMatrix p⁻¹ = 1 := by
  rw [← signedPermMatrix_mul, inv_mul_cancel, signedPermMatrix_one]

/-- Every `signedPermMatrix p` is invertible over `ℤ`. -/
theorem isUnit_signedPermMatrix {m : ℕ} (p : SignedPerm m) :
    IsUnit (signedPermMatrix p) :=
  isUnit_iff_exists_inv.mpr ⟨signedPermMatrix p⁻¹, signedPermMatrix_mul_inv p⟩

/-- Action of `signedPermMatrix p` on column vectors. -/
theorem signedPermMatrix_mulVec {m : ℕ} (p : SignedPerm m) (v : Fin m → ℤ) (i : Fin m) :
    (signedPermMatrix p *ᵥ v) i = (if p.sign i then -1 else 1) * v (p.perm i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (p.perm i)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ (p.perm i)) hmem

/-- Left multiplication by `signedPermMatrix p` permutes and signs rows of `M`. -/
theorem signedPermMatrix_mul_apply {m r : ℕ} (p : SignedPerm m)
    (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) (j : Fin r) :
    (signedPermMatrix p * M) i j = (if p.sign i then -1 else 1) * M (p.perm i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.perm i)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ (p.perm i)) hmem

/-- Single elementary row operation of types (5)–(6) in `\label{lemma-isomorphisms}` on an
`m × r` integer matrix. -/
inductive RowElemStep {m r : ℕ} : Matrix (Fin m) (Fin r) ℤ → Matrix (Fin m) (Fin r) ℤ → Prop
  | permuteRows (M : Matrix (Fin m) (Fin r) ℤ) (σ : Equiv.Perm (Fin m)) :
      RowElemStep M (M.submatrix σ id)
  | negRow (M : Matrix (Fin m) (Fin r) ℤ) (i₀ : Fin m) :
      RowElemStep M (M.scaleRow (-1 : ℤˣ) i₀)

/-- Swapping two rows is a single `RowElemStep`. -/
theorem RowElemStep.swapRows {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i₁ i₂ : Fin m) :
    RowElemStep M (M.swapRows i₁ i₂) := by
  rw [Matrix.swapRows_def]
  exact RowElemStep.permuteRows M (Equiv.swap i₁ i₂)

/-- Every `RowElemStep` is reversible. -/
theorem RowElemStep.symm {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ} (h : RowElemStep M M') :
    RowElemStep M' M := by
  cases h with
  | permuteRows σ =>
    have hback : (M.submatrix σ id).submatrix σ.symm id = M := by
      ext i j
      simp
    have h' := RowElemStep.permuteRows (M.submatrix σ id) σ.symm
    rwa [hback] at h'
  | negRow i₀ =>
    have hback : (M.scaleRow (-1 : ℤˣ) i₀).scaleRow (-1 : ℤˣ) i₀ = M := by
      ext i j
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [hi]
    have h' := RowElemStep.negRow (M.scaleRow (-1 : ℤˣ) i₀) i₀
    rwa [hback] at h'

/-- Finite compositions of row operations (5)–(6). -/
def RowElemReach {m r : ℕ} : Matrix (Fin m) (Fin r) ℤ → Matrix (Fin m) (Fin r) ℤ → Prop :=
  Relation.ReflTransGen RowElemStep

/-- Definitional unfolding of `RowElemReach`. -/
theorem rowElemReach_def {m r : ℕ} (M M' : Matrix (Fin m) (Fin r) ℤ) :
    RowElemReach M M' ↔ Relation.ReflTransGen RowElemStep M M' := Iff.rfl

/-- Reflexivity of `RowElemReach`. -/
theorem RowElemReach.refl {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : RowElemReach M M :=
  Relation.ReflTransGen.refl

/-- A single row operation yields `RowElemReach`. -/
theorem RowElemStep.rowElemReach {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : RowElemStep M M') : RowElemReach M M' :=
  Relation.ReflTransGen.single h

/-- Transitivity of `RowElemReach`. -/
theorem RowElemReach.trans {m r : ℕ} {M₁ M₂ M₃ : Matrix (Fin m) (Fin r) ℤ}
    (h₁ : RowElemReach M₁ M₂) (h₂ : RowElemReach M₂ M₃) : RowElemReach M₁ M₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Symmetry of `RowElemReach`. -/
theorem RowElemReach.symm {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : RowElemReach M M') : RowElemReach M' M := by
  induction h with
  | refl => exact RowElemReach.refl M
  | tail _ hstep ih => exact hstep.symm.rowElemReach.trans ih

private lemma rowElemStep_exists_signedPerm {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : RowElemStep M M') : ∃ p : SignedPerm m, M' = signedPermMatrix p * M := by
  cases h with
  | permuteRows σ =>
    refine ⟨⟨σ, fun _ ↦ false⟩, ?_⟩
    ext i j
    simp [signedPermMatrix_mul_apply]
  | negRow i₀ =>
    refine ⟨⟨1, fun i ↦ decide (i = i₀)⟩, ?_⟩
    ext i j
    by_cases hi : i = i₀
    · subst hi
      simp [signedPermMatrix_mul_apply]
    · simp [signedPermMatrix_mul_apply, hi]

private lemma rowElemReach_prefix_neg {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (s : Fin m → Bool) :
    ∀ k ≤ m, ∃ M' : Matrix (Fin m) (Fin r) ℤ,
      RowElemReach M M' ∧
        ∀ i j, M' i j = (if i.val < k ∧ s i = true then -1 else 1) * M i j := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨M, RowElemReach.refl M, fun i j ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨M₀, hreach₀, hM₀⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin m := ⟨k, hk⟩
    by_cases hs : s i₀ = true
    · refine ⟨M₀.scaleRow (-1 : ℤˣ) i₀,
        hreach₀.trans (RowElemStep.negRow M₀ i₀).rowElemReach, fun i j ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi
        have hklt : k < k + 1 := Nat.lt_succ_self k
        simp [hM₀ i₀ j, hs, hklt, i₀]
      · have hne_val : i.val ≠ k := fun h ↦ hi (Fin.ext h)
        have hlt_iff : i.val < k + 1 ↔ i.val < k := by omega
        simp [hi, hM₀ i j, hlt_iff]
    · refine ⟨M₀, hreach₀, fun i j ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi
        simp [hM₀ i₀ j, hs, i₀]
      · have hne_val : i.val ≠ k := fun h ↦ hi (Fin.ext h)
        have hlt_iff : i.val < k + 1 ↔ i.val < k := by omega
        simp [hM₀ i j, hlt_iff]

/-- **Matrix-multiplication characterization of row operations (5)–(6)** (`main.tex:445`):
`M'` is obtained from `M` by a finite sequence of operations (5)–(6) if and only if
`M' = signedPermMatrix p * M` for some signed permutation `p : SignedPerm m`. -/
theorem rowElemReach_iff_exists_signedPerm_mul {m r : ℕ} (M M' : Matrix (Fin m) (Fin r) ℤ) :
    RowElemReach M M' ↔ ∃ p : SignedPerm m, M' = signedPermMatrix p * M := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨1, by simp⟩
    | tail _ hstep ih =>
      obtain ⟨p₁, hp₁⟩ := ih
      obtain ⟨p₂, hp₂⟩ := rowElemStep_exists_signedPerm hstep
      refine ⟨p₁ * p₂, ?_⟩
      rw [hp₂, hp₁, ← Matrix.mul_assoc, ← signedPermMatrix_mul]
  · rintro ⟨p, rfl⟩
    let M₁ : Matrix (Fin m) (Fin r) ℤ := M.submatrix p.perm id
    have h1 : RowElemReach M M₁ := (RowElemStep.permuteRows M p.perm).rowElemReach
    obtain ⟨M₂, h2, hM₂⟩ := rowElemReach_prefix_neg M₁ p.sign m le_rfl
    have heq : M₂ = signedPermMatrix p * M := by
      ext i j
      rw [hM₂ i j, signedPermMatrix_mul_apply]
      simp [M₁, i.isLt]
    rw [← heq]
    exact h1.trans h2

private def signedPermVecAddEquiv {m : ℕ} (p : SignedPerm m) :
    (Fin m → ℤ) ≃+ (Fin m → ℤ) where
  toFun v := signedPermMatrix p *ᵥ v
  invFun v := signedPermMatrix p⁻¹ *ᵥ v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, signedPermMatrix_inv_mul, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, signedPermMatrix_mul_inv, Matrix.one_mulVec]
  map_add' u v := Matrix.mulVec_add (signedPermMatrix p) u v

private lemma signedPermVec_mem_symmGenSet {m : ℕ} (p : SignedPerm m) {v : Fin m → ℤ}
    (hv : v ∈ symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ))) :
    signedPermMatrix p *ᵥ v ∈ symmGenSet (fun k : Fin m ↦ Pi.single k (1 : ℤ)) := by
  have hsingle : ∀ k : Fin m,
      signedPermMatrix p *ᵥ Pi.single k (1 : ℤ) =
        if p.sign (p.perm.symm k) then -Pi.single (p.perm.symm k) (1 : ℤ)
        else Pi.single (p.perm.symm k) (1 : ℤ) := by
    intro k
    ext i
    rw [signedPermMatrix_mulVec]
    by_cases hi : i = p.perm.symm k
    · subst hi
      by_cases hs : p.sign (p.perm.symm k) = true <;> simp [hs]
    · have hne : p.perm i ≠ k := fun h ↦ hi ((Equiv.eq_symm_apply p.perm).mpr h)
      by_cases hs : p.sign (p.perm.symm k) = true <;> simp [hs, hi, hne]
  rw [mem_symmGenSet_iff] at hv ⊢
  rcases hv with ⟨k, rfl | rfl⟩
  · refine ⟨p.perm.symm k, ?_⟩
    rw [hsingle k]
    by_cases hs : p.sign (p.perm.symm k) = true <;> simp [hs]
  · refine ⟨p.perm.symm k, ?_⟩
    rw [Matrix.mulVec_neg, hsingle k]
    by_cases hs : p.sign (p.perm.symm k) = true <;> simp [hs]

/-- Explicit graph isomorphism `(heubergerGraph M).Iso (heubergerGraph (signedPermMatrix p * M))`
induced by left multiplication by a signed permutation matrix. -/
def heubergerGraphIsoSignedPermMul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (p : SignedPerm m) :
    (heubergerGraph M).Iso (heubergerGraph (signedPermMatrix p * M)) :=
  isoOfAddEquiv (signedPermVecAddEquiv p)
    (heubergerSubgroup_map_of_mulVec (signedPermVecAddEquiv p) fun c ↦ by
      simp [signedPermVecAddEquiv, Matrix.mulVec_mulVec])
    (by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact signedPermVec_mem_symmGenSet p hu
      · intro hw
        refine ⟨signedPermMatrix p⁻¹ *ᵥ w, signedPermVec_mem_symmGenSet p⁻¹ hw, ?_⟩
        exact (signedPermVecAddEquiv p).right_inv w)

/-- Evaluation of `heubergerGraphIsoSignedPermMul` on a coset. -/
@[simp] theorem heubergerGraphIsoSignedPermMul_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (p : SignedPerm m) (v : Fin m → ℤ) :
    heubergerGraphIsoSignedPermMul M p (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (signedPermMatrix p *ᵥ v) :=
  isoOfAddEquiv_apply_mk (signedPermVecAddEquiv p) _ _ v

/-- Left multiplication by a signed permutation matrix yields an isomorphic standardized abelian
Cayley graph. -/
theorem heubergerGraph_iso_signedPerm_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (p : SignedPerm m) :
    Nonempty ((heubergerGraph M).Iso (heubergerGraph (signedPermMatrix p * M))) :=
  ⟨heubergerGraphIsoSignedPermMul M p⟩

/-- Any finite composition of row operations (5)–(6) yields an isomorphic standardized abelian
Cayley graph. -/
theorem heubergerGraph_iso_of_rowElemReach {m r : ℕ} {M M' : Matrix (Fin m) (Fin r) ℤ}
    (h : RowElemReach M M') : Nonempty ((heubergerGraph M).Iso (heubergerGraph M')) := by
  obtain ⟨p, rfl⟩ := (rowElemReach_iff_exists_signedPerm_mul M M').mp h
  exact heubergerGraph_iso_signedPerm_mul M p

end MatrixCharacterization

end Papers.arxiv_2303_06262
