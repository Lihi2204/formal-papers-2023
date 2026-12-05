module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Skyler Ruiter, Seth Wolfgang, Marc Tunnell,
   Timothy Triche, Erin Carrier, Zachary DeBruine, "Value-Compressed Sparse Column (VCSC):
   Sparse Matrix Storage for Redundant Data", arXiv:2309.04355,
   https://arxiv.org/abs/2309.04355, DOI: https://doi.org/10.1109/BigData62323.2024.10825091.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2309_04355.IVCSC

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Compressed Matrix Operations: Iteration, Scalar Multiplication, SpMV, and SpMM

This module formalizes the core computational operations on CSC, VCSC, and IVCSC sparse matrices
from `arXiv:2309.04355` (Sections 3.1–3.2 and 4.3, `main.tex:197, 242-243, 292, 499-507`):

1. **Full nonzero iterators** (`CSCMatrix.nonzeroEntries`, `VCSCMatrix.nonzeroEntries`,
   `IVCSCMatrix.nonzeroEntries`) proving that each compressed traversal visits every nonzero entry
   of the matrix exactly once, and that VCSC and IVCSC traversals are exact permutations of CSC
   traversal (capturing non-sequential row order).
2. **VCSC scalar multiplication** (`VCSCMatrix.scale`) operating strictly on the `values` array
   while leaving `counts` and `indices` untouched (`main.tex:504`), performing only
   `∑ j, colNUniq A j ≤ matrixNnz A` scalar multiplications.
3. **Compressed SpMV** (`VCSCMatrix.mulVec`, `IVCSCMatrix.mulVec`) directly scattering
   `v * x j` across each unique-value row block (`main.tex:292, 506`), proved equal to
   `M.toMatrix *ᵥ x`.
4. **Compressed SpMM** (`VCSCMatrix.mulMatrix`, `IVCSCMatrix.mulMatrix`), proved equal to
   `M.toMatrix * B`.

All results are proved strictly under standard Lean axioms.

## Main definitions

* `CSCMatrix.nonzeroEntries`, `VCSCMatrix.nonzeroEntries`, `IVCSCMatrix.nonzeroEntries`
* `VCSCColumn.scale`, `VCSCMatrix.scale`
* `VCSCMatrix.mulVec`, `IVCSCMatrix.mulVec`
* `VCSCMatrix.mulMatrix`, `IVCSCMatrix.mulMatrix`

## Main results

* `VCSCMatrix.nonzeroEntries_perm_csc`, `IVCSCMatrix.nonzeroEntries_perm_csc`
* `VCSCMatrix.toMatrix_scale`, `VCSCMatrix.scale_mulCount_le_nnz`
* `VCSCMatrix.mulVec_eq`, `IVCSCMatrix.mulVec_eq`
* `VCSCMatrix.mulMatrix_eq`, `IVCSCMatrix.mulMatrix_eq`
-/

public section

namespace Papers.arxiv_2309_04355

/-! ### Full nonzero iterators and traversal equivalence (`main.tex:197, 242, 501`) -/

/-- Full nonzero iterator for a `CSCMatrix`, yielding `(row, col, val)` triplets in column-major
sorted-row order. -/
public def CSCMatrix.nonzeroEntries {m n : ℕ} {α : Type*} [Zero α] (M : CSCMatrix m n α) :
    List (Fin m × Fin n × α) :=
  (List.finRange n).flatMap (fun j ↦ (M.colEntries j).map (fun p ↦ (p.1, j, p.2)))

/-- Full nonzero iterator for a `VCSCMatrix`, traversing column by column and value-block by
value-block (`main.tex:197, 501`). -/
public def VCSCMatrix.nonzeroEntries {m n : ℕ} {α : Type*} [Zero α] (M : VCSCMatrix m n α) :
    List (Fin m × Fin n × α) :=
  (List.finRange n).flatMap (fun j ↦ (M.cols j).pairs.map (fun p ↦ (p.1, j, p.2)))

/-- Full nonzero iterator for an `IVCSCMatrix`, decoding positive-delta sections per column
(`main.tex:242-243, 501`). -/
public def IVCSCMatrix.nonzeroEntries {m n : ℕ} {α : Type*} [Zero α] (M : IVCSCMatrix m n α) :
    List (Fin m × Fin n × α) :=
  (List.finRange n).flatMap (fun j ↦ (M.cols j).pairs.map (fun p ↦ (p.1, j, p.2)))

private theorem nodup_flatMap_colEntries {m n : ℕ} {α : Type*} (f : Fin n → List (Fin m × α))
    (hf : ∀ j, ((f j).map Prod.fst).Nodup) :
    ((List.finRange n).flatMap (fun j ↦ (f j).map (fun p ↦ (p.1, j, p.2)))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro j _
    have hnodup : (f j).Nodup := List.Nodup.of_map Prod.fst (hf j)
    refine hnodup.map ?_
    intro p₁ p₂ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2
  · refine (List.nodup_finRange n).imp_of_mem (fun {j₁ j₂} _ _ hne ↦ ?_)
    intro e he₁ he₂
    simp only [List.mem_map] at he₁ he₂
    rcases he₁ with ⟨p₁, -, rfl⟩
    rcases he₂ with ⟨p₂, -, heq⟩
    simp only [Prod.mk.injEq] at heq
    exact hne heq.2.1.symm

/-- `CSCMatrix.nonzeroEntries` visits every entry at most once. -/
public theorem CSCMatrix.nonzeroEntries_nodup {m n : ℕ} {α : Type*} [Zero α]
    (M : CSCMatrix m n α) :
    M.nonzeroEntries.Nodup :=
  nodup_flatMap_colEntries M.colEntries
    (fun j ↦ (M.colEntries_fst_pairwise j).imp (fun h ↦ ne_of_lt h))

/-- `VCSCMatrix.nonzeroEntries` visits every entry at most once. -/
public theorem VCSCMatrix.nonzeroEntries_nodup {m n : ℕ} {α : Type*} [Zero α]
    (M : VCSCMatrix m n α) :
    M.nonzeroEntries.Nodup :=
  nodup_flatMap_colEntries (fun j ↦ (M.cols j).pairs) (fun j ↦ (M.cols j).pairs_fst_nodup)

/-- `IVCSCMatrix.nonzeroEntries` visits every entry at most once. -/
public theorem IVCSCMatrix.nonzeroEntries_nodup {m n : ℕ} {α : Type*} [Zero α]
    (M : IVCSCMatrix m n α) :
    M.nonzeroEntries.Nodup :=
  nodup_flatMap_colEntries (fun j ↦ (M.cols j).pairs) (fun j ↦ (M.cols j).pairs_fst_nodup)

/-- Membership characterization for `CSCMatrix.nonzeroEntries`. -/
public theorem CSCMatrix.mem_nonzeroEntries_iff {m n : ℕ} {α : Type*} [Zero α]
    (M : CSCMatrix m n α) {i : Fin m} {j : Fin n} {v : α} :
    (i, j, v) ∈ M.nonzeroEntries ↔ M.toMatrix i j = v ∧ v ≠ 0 := by
  unfold CSCMatrix.nonzeroEntries
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨r, val⟩, hmem, rfl, rfl, rfl⟩
    have hv := M.colEntries_val_ne_zero c hmem
    exact ⟨(M.toMatrix_eq_iff_mem hv).mpr hmem, hv⟩
  · rintro ⟨heq, hv⟩
    exact ⟨j, (i, v), (M.toMatrix_eq_iff_mem hv).mp heq, rfl, rfl, rfl⟩

/-- Membership characterization for `VCSCMatrix.nonzeroEntries`. -/
public theorem VCSCMatrix.mem_nonzeroEntries_iff {m n : ℕ} {α : Type*} [Zero α]
    (M : VCSCMatrix m n α) {i : Fin m} {j : Fin n} {v : α} :
    (i, j, v) ∈ M.nonzeroEntries ↔ M.toMatrix i j = v ∧ v ≠ 0 := by
  unfold VCSCMatrix.nonzeroEntries
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨r, val⟩, hmem, rfl, rfl, rfl⟩
    have hv := (M.cols c).pairs_val_ne_zero hmem
    exact ⟨(M.toMatrix_eq_iff_mem hv).mpr hmem, hv⟩
  · rintro ⟨heq, hv⟩
    exact ⟨j, (i, v), (M.toMatrix_eq_iff_mem hv).mp heq, rfl, rfl, rfl⟩

/-- Membership characterization for `IVCSCMatrix.nonzeroEntries`. -/
public theorem IVCSCMatrix.mem_nonzeroEntries_iff {m n : ℕ} {α : Type*} [Zero α]
    (M : IVCSCMatrix m n α) {i : Fin m} {j : Fin n} {v : α} :
    (i, j, v) ∈ M.nonzeroEntries ↔ M.toMatrix i j = v ∧ v ≠ 0 := by
  unfold IVCSCMatrix.nonzeroEntries
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨r, val⟩, hmem, rfl, rfl, rfl⟩
    have hv := (M.cols c).pairs_val_ne_zero hmem
    exact ⟨(M.toMatrix_eq_iff_mem hv).mpr hmem, hv⟩
  · rintro ⟨heq, hv⟩
    exact ⟨j, (i, v), (M.toMatrix_eq_iff_mem hv).mp heq, rfl, rfl, rfl⟩

/-- `VCSCMatrix.nonzeroEntries` is a permutation of `CSCMatrix.nonzeroEntries` whenever both
represent the same matrix (`main.tex:197`: non-sequential row order, same nonzero entries). -/
public theorem VCSCMatrix.nonzeroEntries_perm_csc {m n : ℕ} {α : Type*} [Zero α]
    (V : VCSCMatrix m n α) (C : CSCMatrix m n α) (heq : V.toMatrix = C.toMatrix) :
    V.nonzeroEntries.Perm C.nonzeroEntries := by
  rw [List.perm_ext_iff_of_nodup V.nonzeroEntries_nodup C.nonzeroEntries_nodup]
  rintro ⟨i, j, v⟩
  rw [V.mem_nonzeroEntries_iff, C.mem_nonzeroEntries_iff, heq]

/-- `IVCSCMatrix.nonzeroEntries` is a permutation of `CSCMatrix.nonzeroEntries` whenever both
represent the same matrix (`main.tex:242-243`). -/
public theorem IVCSCMatrix.nonzeroEntries_perm_csc {m n : ℕ} {α : Type*} [Zero α]
    (I : IVCSCMatrix m n α) (C : CSCMatrix m n α) (heq : I.toMatrix = C.toMatrix) :
    I.nonzeroEntries.Perm C.nonzeroEntries := by
  rw [List.perm_ext_iff_of_nodup I.nonzeroEntries_nodup C.nonzeroEntries_nodup]
  rintro ⟨i, j, v⟩
  rw [I.mem_nonzeroEntries_iff, C.mem_nonzeroEntries_iff, heq]

/-- `VCSCMatrix.nonzeroEntries` visits exactly `matrixNnz M.toMatrix` entries. -/
public theorem VCSCMatrix.nonzeroEntries_length {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : VCSCMatrix m n α) :
    M.nonzeroEntries.length = matrixNnz M.toMatrix := by
  have hperm := M.nonzeroEntries_perm_csc (CSCMatrix.ofMatrix M.toMatrix)
    (CSCMatrix.toMatrix_ofMatrix M.toMatrix).symm
  rw [hperm.length_eq]
  unfold CSCMatrix.nonzeroEntries
  rw [List.length_flatMap]
  have hsum : ((List.finRange n).map (fun j ↦
      (((CSCMatrix.ofMatrix M.toMatrix).colEntries j).map (fun p ↦ (p.1, j, p.2))).length)).sum =
      ∑ j : Fin n, colNnz M.toMatrix j := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [List.length_map, CSCMatrix.colEntries_length_eq_colNnz, CSCMatrix.toMatrix_ofMatrix]
  rw [matrixNnz_eq_sum]
  exact hsum

/-- `IVCSCMatrix.nonzeroEntries` visits exactly `matrixNnz M.toMatrix` entries. -/
public theorem IVCSCMatrix.nonzeroEntries_length {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : IVCSCMatrix m n α) :
    M.nonzeroEntries.length = matrixNnz M.toMatrix := by
  have hperm := M.nonzeroEntries_perm_csc (CSCMatrix.ofMatrix M.toMatrix)
    (CSCMatrix.toMatrix_ofMatrix M.toMatrix).symm
  rw [hperm.length_eq]
  have hvcsc := (VCSCMatrix.ofMatrix M.toMatrix).nonzeroEntries_perm_csc
    (CSCMatrix.ofMatrix M.toMatrix)
    (by rw [VCSCMatrix.toMatrix_ofMatrix, CSCMatrix.toMatrix_ofMatrix])
  rw [← hvcsc.length_eq, VCSCMatrix.nonzeroEntries_length, VCSCMatrix.toMatrix_ofMatrix]

/-! ### VCSC scalar multiplication on unique values only (`main.tex:504`) -/

/-- Empty `VCSCColumn` representing the zero column. -/
public def VCSCColumn.empty (m : ℕ) (α : Type*) [Zero α] : VCSCColumn m α where
  values := []
  counts := []
  indices := []
  values_nodup := List.nodup_nil
  values_nonzero := by intro v hv; simp at hv
  counts_length := rfl
  counts_pos := by intro c hc; simp at hc
  indices_length := rfl
  indices_nodup := List.nodup_nil
  blocks_sorted := by intro k hk; simp at hk

/-- VCSC column scalar multiplication (`main.tex:504`): for `c ≠ 0` in a left-cancellative
`MulZeroClass` semiring, scales only the `values` array while leaving `counts` and `indices`
unchanged. -/
public def VCSCColumn.scale {m : ℕ} {α : Type*} [Semiring α] [IsLeftCancelMulZero α]
    [DecidableEq α] (c : α) (col : VCSCColumn m α) : VCSCColumn m α :=
  if hc : c = 0 then
    VCSCColumn.empty m α
  else
    { values := col.values.map (c * ·)
      counts := col.counts
      indices := col.indices
      values_nodup := col.values_nodup.map (fun _ _ h ↦ mul_left_cancel₀ hc h)
      values_nonzero := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        intro h0
        have hu0 : u = 0 := mul_left_cancel₀ hc (by simpa using h0)
        exact col.values_nonzero u hu hu0
      counts_length := by simp [col.counts_length]
      counts_pos := col.counts_pos
      indices_length := col.indices_length
      indices_nodup := col.indices_nodup
      blocks_sorted := by
        intro k hk
        have hk' : k < col.values.length := by simpa using hk
        exact col.blocks_sorted k hk' }

/-- VCSC matrix scalar multiplication (`main.tex:504`): loops only over the unique values of each
column. -/
public def VCSCMatrix.scale {m n : ℕ} {α : Type*} [Semiring α] [IsLeftCancelMulZero α]
    [DecidableEq α] (c : α) (M : VCSCMatrix m n α) : VCSCMatrix m n α where
  cols j := (M.cols j).scale c

/-- For `c ≠ 0`, `VCSCColumn.scale` leaves `counts` untouched. -/
public theorem VCSCColumn.scale_counts_eq {m : ℕ} {α : Type*} [Semiring α] [IsLeftCancelMulZero α]
    [DecidableEq α] {c : α} (hc : c ≠ 0) (col : VCSCColumn m α) :
    (col.scale c).counts = col.counts := by
  simp [VCSCColumn.scale, hc]

/-- For `c ≠ 0`, `VCSCColumn.scale` leaves `indices` untouched. -/
public theorem VCSCColumn.scale_indices_eq {m : ℕ} {α : Type*} [Semiring α]
    [IsLeftCancelMulZero α] [DecidableEq α] {c : α} (hc : c ≠ 0) (col : VCSCColumn m α) :
    (col.scale c).indices = col.indices := by
  simp [VCSCColumn.scale, hc]

/-- For `c ≠ 0`, `VCSCMatrix.scale` preserves byte size identically. -/
public theorem VCSCMatrix.scale_byteSize_eq {m n : ℕ} {α : Type*} [Semiring α]
    [IsLeftCancelMulZero α] [DecidableEq α] {c : α} (hc : c ≠ 0) (valSize idxSize : ℕ)
    (M : VCSCMatrix m n α) :
    (M.scale c).byteSize valSize idxSize = M.byteSize valSize idxSize := by
  rw [VCSCMatrix.byteSize_eq_sum, VCSCMatrix.byteSize_eq_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [VCSCColumn.byteSize_eq, VCSCColumn.byteSize_eq]
  simp [VCSCMatrix.scale, VCSCColumn.scale, hc]

/-- Correctness of VCSC column scalar multiplication (`main.tex:504`). -/
public theorem VCSCColumn.toCol_scale {m : ℕ} {α : Type*} [Semiring α] [IsLeftCancelMulZero α]
    [DecidableEq α] (c : α) (col : VCSCColumn m α) :
    (col.scale c).toCol = fun i ↦ c * col.toCol i := by
  funext i
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul]
    by_contra hne
    have hmem := ((col.scale 0).toCol_eq_iff_mem hne).mp rfl
    rw [(col.scale 0).mem_pairs_iff] at hmem
    rcases hmem with ⟨k, hk, -⟩
    simp [VCSCColumn.scale, VCSCColumn.empty] at hk
  · have hblk : ∀ (k : ℕ) (hk₁ : k < (col.scale c).values.length) (hk₂ : k < col.values.length),
        (col.scale c).blockIndices k hk₁ = col.blockIndices k hk₂ := fun k hk₁ hk₂ ↦
      VCSCColumn.blockIndices_eq_of_counts_indices (col.scale c) col
        (col.scale_counts_eq hc) (col.scale_indices_eq hc) k hk₁ hk₂
    have hpairs : ∀ (r : Fin m) (w : α),
        (r, w) ∈ (col.scale c).pairs ↔ ∃ u, (r, u) ∈ col.pairs ∧ c * u = w := by
      intro r w
      rw [(col.scale c).mem_pairs_iff]
      constructor
      · rintro ⟨k, hk, hvk, hrk⟩
        have hk' : k < col.values.length := by simpa [VCSCColumn.scale, hc] using hk
        have hrk' : r ∈ col.blockIndices k hk' := by rwa [hblk k hk hk'] at hrk
        have hvk' : c * col.values[k]'hk' = w := by simpa [VCSCColumn.scale, hc] using hvk
        exact ⟨col.values[k]'hk', col.mem_pairs_iff.mpr ⟨k, hk', rfl, hrk'⟩, hvk'⟩
      · rintro ⟨u, hu, rfl⟩
        rcases col.mem_pairs_iff.mp hu with ⟨k, hk, rfl, hrk⟩
        have hk₁ : k < (col.scale c).values.length := by simpa [VCSCColumn.scale, hc] using hk
        refine ⟨k, hk₁, by simp [VCSCColumn.scale, hc], ?_⟩
        rwa [hblk k hk₁ hk]
    by_cases h0 : col.toCol i = 0
    · rw [h0, mul_zero]
      by_contra hne
      have hmem := ((col.scale c).toCol_eq_iff_mem hne).mp rfl
      rcases (hpairs i _).mp hmem with ⟨u, hu, -⟩
      have hu_nz : u ≠ 0 := col.pairs_val_ne_zero hu
      have hcol : col.toCol i = u := (col.toCol_eq_iff_mem hu_nz).mpr hu
      exact hu_nz (hcol.symm.trans h0)
    · have hcw_nz : c * col.toCol i ≠ 0 := by
        intro hzero
        exact h0 (mul_left_cancel₀ hc (by simpa using hzero))
      exact ((col.scale c).toCol_eq_iff_mem hcw_nz).mpr
        ((hpairs i _).mpr ⟨col.toCol i, (col.toCol_eq_iff_mem h0).mp rfl, rfl⟩)

/-- Correctness of VCSC matrix scalar multiplication (`main.tex:504`):
`(M.scale c).toMatrix = c • M.toMatrix`. -/
public theorem VCSCMatrix.toMatrix_scale {m n : ℕ} {α : Type*} [Semiring α] [IsLeftCancelMulZero α]
    [DecidableEq α] (c : α) (M : VCSCMatrix m n α) :
    (M.scale c).toMatrix = c • M.toMatrix := by
  ext i j
  rw [VCSCMatrix.toMatrix_apply, Matrix.smul_apply, smul_eq_mul, VCSCMatrix.toMatrix_apply]
  exact congrFun ((M.cols j).toCol_scale c) i

/-- Work-bound for VCSC scalar multiplication (`main.tex:504`): scaling visits only
`∑ j, (M.cols j).values.length = ∑ j, colNUniq M.toMatrix j ≤ matrixNnz M.toMatrix` unique values.
-/
public theorem VCSCMatrix.scale_mulCount_le_nnz {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : VCSCMatrix m n α) :
    ∑ j : Fin n, (M.cols j).values.length ≤ matrixNnz M.toMatrix := by
  rw [matrixNnz_eq_sum]
  calc
    ∑ j : Fin n, (M.cols j).values.length = ∑ j : Fin n, colNUniq M.toMatrix j :=
      Finset.sum_congr rfl (fun j _ ↦ M.col_values_length_eq_colNUniq j)
    _ ≤ ∑ j : Fin n, colNnz M.toMatrix j :=
      Finset.sum_le_sum (fun j _ ↦ colNUniq_le_colNnz M.toMatrix j)

/-! ### Compressed SpMV and SpMM (`main.tex:292, 506`) -/

/-- Scatters a value `val` by adding it to each row coordinate listed in `rows`. -/
public def scatterRows {m : ℕ} {α : Type*} [Add α] (rows : List (Fin m)) (val : α)
    (y : Fin m → α) : Fin m → α :=
  rows.foldl (fun acc r ↦ Function.update acc r (acc r + val)) y

private theorem scatterRows_apply_of_nodup {m : ℕ} {α : Type*} [AddCommMonoid α]
    {rows : List (Fin m)} (hnodup : rows.Nodup) (val : α) (y : Fin m → α) (i : Fin m) :
    scatterRows rows val y i = y i + if i ∈ rows then val else 0 := by
  unfold scatterRows
  induction rows generalizing y with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.foldl_cons, ih hnodup.2]
    by_cases hir : i = r
    · subst hir
      have hnot : i ∉ rs := hnodup.1
      simp [hnot]
    · simp [hir]

/-- Column-level VCSC SpMV accumulation: for each unique value `v` in `col`, computes `v * xj` once
and scatters it across `v`'s row-index block. -/
public def VCSCColumn.accumMulVec {m : ℕ} {α : Type*} [Semiring α] (col : VCSCColumn m α)
    (xj : α) (y : Fin m → α) : Fin m → α :=
  (List.finRange col.values.length).foldl
    (fun acc k ↦ scatterRows (col.blockIndices k.val k.isLt) ((col.values[k.val]'k.isLt) * xj) acc)
    y

/-- Sparse Matrix-Vector multiplication (`SpMV`) directly on a `VCSCMatrix` (`main.tex:292, 506`).
-/
public def VCSCMatrix.mulVec {m n : ℕ} {α : Type*} [Semiring α] (M : VCSCMatrix m n α)
    (x : Fin n → α) : Fin m → α :=
  (List.finRange n).foldl (fun acc j ↦ (M.cols j).accumMulVec (x j) acc) 0

private theorem foldl_scatter_disjoint {m : ℕ} {α : Type*} [AddCommMonoid α]
    (blocks : List (List (Fin m) × α)) (hdisj : (blocks.flatMap Prod.fst).Nodup)
    (y : Fin m → α) (i : Fin m) :
    blocks.foldl (fun acc b ↦ scatterRows b.1 b.2 acc) y i =
      y i + (blocks.map (fun b ↦ if i ∈ b.1 then b.2 else 0)).sum := by
  induction blocks generalizing y with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hdisj
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih hdisj.2.1, scatterRows_apply_of_nodup hdisj.1, add_assoc]

private theorem sum_if_unique_mem {β α : Type*} [AddCommMonoid α] (l : List β) (p : β → Prop)
    [DecidablePred p] (f : β → α) (huniq : ∀ a ∈ l, ∀ b ∈ l, p a → p b → a = b)
    (hnodup : l.Nodup) :
    ∀ a ∈ l, p a → (l.map (fun x ↦ if p x then f x else 0)).sum = f a := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    intro a ha hpa
    simp only [List.mem_cons] at ha
    simp only [List.map_cons, List.sum_cons]
    rcases ha with rfl | ha
    · have hrest : (xs.map (fun y ↦ if p y then f y else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        split_ifs with hpy
        · exfalso
          have heq : a = y := huniq a List.mem_cons_self y (List.mem_cons_of_mem a hy) hpa hpy
          exact hnodup.1 (heq ▸ hy)
        · rfl
      simp [hpa, hrest]
    · have hnpx : ¬ p x := by
        intro hpx
        have heq : x = a := huniq x List.mem_cons_self a (List.mem_cons_of_mem x ha) hpx hpa
        exact hnodup.1 (heq ▸ ha)
      have huniq' : ∀ u ∈ xs, ∀ v ∈ xs, p u → p v → u = v :=
        fun u hu v hv ↦ huniq u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv)
      simp [hnpx, ih huniq' hnodup.2 a ha hpa]

private theorem sum_if_none_mem {β α : Type*} [AddCommMonoid α] (l : List β) (p : β → Prop)
    [DecidablePred p] (f : β → α) (hnone : ∀ x ∈ l, ¬ p x) :
    (l.map (fun x ↦ if p x then f x else 0)).sum = 0 := by
  apply List.sum_eq_zero
  intro z hz
  rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
  simp [hnone x hx]

/-- Column-level VCSC SpMV accumulation adds `col.toCol i * xj` to `y i`. -/
public theorem VCSCColumn.accumMulVec_apply {m : ℕ} {α : Type*} [Semiring α]
    (col : VCSCColumn m α) (xj : α) (y : Fin m → α) (i : Fin m) :
    col.accumMulVec xj y i = y i + col.toCol i * xj := by
  classical
  unfold VCSCColumn.accumMulVec
  let blocks : List (List (Fin m) × α) :=
    (List.finRange col.values.length).map
      (fun k ↦ (col.blockIndices k.val k.isLt, (col.values[k.val]'k.isLt) * xj))
  have hfold : (List.finRange col.values.length).foldl
      (fun acc k ↦ scatterRows (col.blockIndices k.val k.isLt)
        ((col.values[k.val]'k.isLt) * xj) acc) y =
      blocks.foldl (fun acc b ↦ scatterRows b.1 b.2 acc) y := by
    simp [blocks, List.foldl_map]
  have hdisj : (blocks.flatMap Prod.fst).Nodup := by
    have hflat : blocks.flatMap Prod.fst = col.indices := by
      simp only [blocks, List.flatMap_map]
      exact col.flatMap_blockIndices
    rw [hflat]
    exact col.indices_nodup
  rw [hfold, foldl_scatter_disjoint blocks hdisj y i]
  congr 1
  rw [show blocks.map (fun b ↦ if i ∈ b.1 then b.2 else 0) =
      (List.finRange col.values.length).map
        (fun k ↦ if i ∈ col.blockIndices k.val k.isLt then
          (col.values[k.val]'k.isLt) * xj else 0) by
    simp [blocks, List.map_map, Function.comp_def]]
  by_cases h0 : col.toCol i = 0
  · rw [h0, zero_mul]
    apply sum_if_none_mem
    intro k _ hi
    have hpair : (i, col.values[k.val]'k.isLt) ∈ col.pairs :=
      col.mem_pairs_iff.mpr ⟨k.val, k.isLt, rfl, hi⟩
    have hv_nz : col.values[k.val]'k.isLt ≠ 0 := col.values_nonzero _ (List.getElem_mem k.isLt)
    have hval := (col.toCol_eq_iff_mem hv_nz).mpr hpair
    exact hv_nz (hval.symm.trans h0)
  · have hpair := (col.toCol_eq_iff_mem h0).mp rfl
    rcases col.mem_pairs_iff.mp hpair with ⟨k₀, hk₀, hvk₀, hik₀⟩
    have huniq : ∀ k₁ ∈ List.finRange col.values.length, ∀ k₂ ∈ List.finRange col.values.length,
        i ∈ col.blockIndices k₁.val k₁.isLt → i ∈ col.blockIndices k₂.val k₂.isLt → k₁ = k₂ := by
      intro k₁ _ k₂ _ hi₁ hi₂
      have hp₁ : (i, col.values[k₁.val]'k₁.isLt) ∈ col.pairs :=
        col.mem_pairs_iff.mpr ⟨k₁.val, k₁.isLt, rfl, hi₁⟩
      have hp₂ : (i, col.values[k₂.val]'k₂.isLt) ∈ col.pairs :=
        col.mem_pairs_iff.mpr ⟨k₂.val, k₂.isLt, rfl, hi₂⟩
      have hv₁ := (col.toCol_eq_iff_mem (col.values_nonzero _ (List.getElem_mem k₁.isLt))).mpr hp₁
      have hv₂ := (col.toCol_eq_iff_mem (col.values_nonzero _ (List.getElem_mem k₂.isLt))).mpr hp₂
      have hval_eq : col.values[k₁.val]'k₁.isLt = col.values[k₂.val]'k₂.isLt := hv₁.symm.trans hv₂
      have hk_eq : k₁.val = k₂.val := (List.Nodup.getElem_inj_iff col.values_nodup).mp hval_eq
      exact Fin.ext hk_eq
    have hsum := sum_if_unique_mem (List.finRange col.values.length)
      (fun k ↦ i ∈ col.blockIndices k.val k.isLt)
      (fun k ↦ (col.values[k.val]'k.isLt) * xj) huniq (List.nodup_finRange _)
      ⟨k₀, hk₀⟩ (List.mem_finRange _) hik₀
    rw [hsum, hvk₀]

private theorem foldl_finRange_add {m n : ℕ} {α : Type*} [AddCommMonoid α]
    (step : Fin n → (Fin m → α) → (Fin m → α)) (term : Fin m → Fin n → α)
    (hstep : ∀ j y i, step j y i = y i + term i j) (y : Fin m → α) (i : Fin m) :
    (List.finRange n).foldl (fun acc j ↦ step j acc) y i = y i + ∑ j : Fin n, term i j := by
  have haux : ∀ (l : List (Fin n)) (acc : Fin m → α),
      l.foldl (fun a j ↦ step j a) acc i = acc i + (l.map (fun j ↦ term i j)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hstep, add_assoc]
  rw [haux (List.finRange n) y, ← Fin.sum_univ_def]

/-- **SpMV correctness for VCSC** (`main.tex:292, 506`): compressed VCSC matrix-vector
multiplication agrees identically with dense matrix-vector multiplication `M.toMatrix.mulVec x`. -/
public theorem VCSCMatrix.mulVec_eq {m n : ℕ} {α : Type*} [Semiring α] (M : VCSCMatrix m n α)
    (x : Fin n → α) :
    M.mulVec x = M.toMatrix.mulVec x := by
  funext i
  unfold VCSCMatrix.mulVec
  rw [foldl_finRange_add (fun j acc ↦ (M.cols j).accumMulVec (x j) acc)
    (fun r j ↦ M.toMatrix r j * x j)
    (fun j y r ↦ by rw [VCSCMatrix.toMatrix_apply]; exact (M.cols j).accumMulVec_apply (x j) y r)]
  simp [Matrix.mulVec, dotProduct]

/-- Column-level IVCSC SpMV accumulation: iterates over compressed positive-delta sections,
decoding each section's rows on the fly and scattering `s.value * xj`. -/
public def IVCSCColumn.accumMulVec {m : ℕ} {α : Type*} [Semiring α] (col : IVCSCColumn m α)
    (xj : α) (y : Fin m → α) : Fin m → α :=
  col.sections.foldl (fun acc s ↦ scatterRows s.decodedRows (s.value * xj) acc) y

/-- Sparse Matrix-Vector multiplication (`SpMV`) directly on an `IVCSCMatrix` (`main.tex:292, 506`).
-/
public def IVCSCMatrix.mulVec {m n : ℕ} {α : Type*} [Semiring α] (M : IVCSCMatrix m n α)
    (x : Fin n → α) : Fin m → α :=
  (List.finRange n).foldl (fun acc j ↦ (M.cols j).accumMulVec (x j) acc) 0

/-- Column-level IVCSC SpMV accumulation adds `col.toCol i * xj` to `y i`. -/
public theorem IVCSCColumn.accumMulVec_apply {m : ℕ} {α : Type*} [Semiring α]
    (col : IVCSCColumn m α) (xj : α) (y : Fin m → α) (i : Fin m) :
    col.accumMulVec xj y i = y i + col.toCol i * xj := by
  classical
  unfold IVCSCColumn.accumMulVec
  let blocks : List (List (Fin m) × α) :=
    col.sections.map (fun s ↦ (s.decodedRows, s.value * xj))
  have hfold : col.sections.foldl (fun acc s ↦ scatterRows s.decodedRows (s.value * xj) acc) y =
      blocks.foldl (fun acc b ↦ scatterRows b.1 b.2 acc) y := by
    simp [blocks, List.foldl_map]
  have hdisj : (blocks.flatMap Prod.fst).Nodup := by
    have hflat : blocks.flatMap Prod.fst = col.sections.flatMap IVCSCSection.decodedRows := by
      simp [blocks, List.flatMap_map]
    rw [hflat]
    exact col.rows_nodup
  rw [hfold, foldl_scatter_disjoint blocks hdisj y i]
  congr 1
  rw [show blocks.map (fun b ↦ if i ∈ b.1 then b.2 else 0) =
      col.sections.map (fun s ↦ if i ∈ s.decodedRows then s.value * xj else 0) by
    simp [blocks, List.map_map, Function.comp_def]]
  have hsec_nodup : col.sections.Nodup := List.Nodup.of_map IVCSCSection.value col.values_nodup
  by_cases h0 : col.toCol i = 0
  · rw [h0, zero_mul]
    apply sum_if_none_mem
    intro s hs hi
    have hpair : (i, s.value) ∈ col.pairs := col.mem_pairs_iff.mpr ⟨s, hs, rfl, hi⟩
    have hval := (col.toCol_eq_iff_mem s.value_ne_zero).mpr hpair
    exact s.value_ne_zero (hval.symm.trans h0)
  · have hpair := (col.toCol_eq_iff_mem h0).mp rfl
    rcases col.mem_pairs_iff.mp hpair with ⟨s₀, hs₀, hval₀, hr⟩
    have huniq : ∀ s₁ ∈ col.sections, ∀ s₂ ∈ col.sections,
        i ∈ s₁.decodedRows → i ∈ s₂.decodedRows → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ hi₁ hi₂
      have hp₁ : (i, s₁.value) ∈ col.pairs := col.mem_pairs_iff.mpr ⟨s₁, hs₁, rfl, hi₁⟩
      have hp₂ : (i, s₂.value) ∈ col.pairs := col.mem_pairs_iff.mpr ⟨s₂, hs₂, rfl, hi₂⟩
      have hv₁ := (col.toCol_eq_iff_mem s₁.value_ne_zero).mpr hp₁
      have hv₂ := (col.toCol_eq_iff_mem s₂.value_ne_zero).mpr hp₂
      rcases List.mem_iff_getElem.mp hs₁ with ⟨k₁, hk₁, rfl⟩
      rcases List.mem_iff_getElem.mp hs₂ with ⟨k₂, hk₂, rfl⟩
      have hmap_eq : (col.sections.map IVCSCSection.value)[k₁]'(by simpa using hk₁) =
          (col.sections.map IVCSCSection.value)[k₂]'(by simpa using hk₂) := by
        simpa using hv₁.symm.trans hv₂
      have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff col.values_nodup).mp hmap_eq
      subst hk_eq
      rfl
    have hsum := sum_if_unique_mem col.sections (fun s ↦ i ∈ s.decodedRows)
      (fun s ↦ s.value * xj) huniq hsec_nodup s₀ hs₀ hr
    rw [hsum, hval₀]

/-- **SpMV correctness for IVCSC** (`main.tex:292, 506`): compressed IVCSC matrix-vector
multiplication agrees identically with `M.toMatrix.mulVec x`. -/
public theorem IVCSCMatrix.mulVec_eq {m n : ℕ} {α : Type*} [Semiring α] (M : IVCSCMatrix m n α)
    (x : Fin n → α) :
    M.mulVec x = M.toMatrix.mulVec x := by
  funext i
  unfold IVCSCMatrix.mulVec
  rw [foldl_finRange_add (fun j acc ↦ (M.cols j).accumMulVec (x j) acc)
    (fun r j ↦ M.toMatrix r j * x j)
    (fun j y r ↦ by rw [IVCSCMatrix.toMatrix_apply]; exact (M.cols j).accumMulVec_apply (x j) y r)]
  simp [Matrix.mulVec, dotProduct]

/-- Sparse Matrix-Matrix multiplication (`SpMM`) directly on a `VCSCMatrix` (`main.tex:292, 506`).
-/
public def VCSCMatrix.mulMatrix {m n p : ℕ} {α : Type*} [Semiring α] (M : VCSCMatrix m n α)
    (B : Matrix (Fin n) (Fin p) α) : Matrix (Fin m) (Fin p) α :=
  Matrix.of (fun i k ↦ M.mulVec (fun j ↦ B j k) i)

/-- Sparse Matrix-Matrix multiplication (`SpMM`) directly on an `IVCSCMatrix` (`main.tex:292, 506`).
-/
public def IVCSCMatrix.mulMatrix {m n p : ℕ} {α : Type*} [Semiring α] (M : IVCSCMatrix m n α)
    (B : Matrix (Fin n) (Fin p) α) : Matrix (Fin m) (Fin p) α :=
  Matrix.of (fun i k ↦ M.mulVec (fun j ↦ B j k) i)

/-- **SpMM correctness for VCSC** (`main.tex:292, 506`): `M.mulMatrix B = M.toMatrix * B`. -/
public theorem VCSCMatrix.mulMatrix_eq {m n p : ℕ} {α : Type*} [Semiring α] (M : VCSCMatrix m n α)
    (B : Matrix (Fin n) (Fin p) α) :
    M.mulMatrix B = M.toMatrix * B := by
  ext i k
  unfold VCSCMatrix.mulMatrix
  simp only [Matrix.of_apply, M.mulVec_eq]
  rfl

/-- **SpMM correctness for IVCSC** (`main.tex:292, 506`): `M.mulMatrix B = M.toMatrix * B`. -/
public theorem IVCSCMatrix.mulMatrix_eq {m n p : ℕ} {α : Type*} [Semiring α]
    (M : IVCSCMatrix m n α) (B : Matrix (Fin n) (Fin p) α) :
    M.mulMatrix B = M.toMatrix * B := by
  ext i k
  unfold IVCSCMatrix.mulMatrix
  simp only [Matrix.of_apply, M.mulVec_eq]
  rfl

end Papers.arxiv_2309_04355

end
