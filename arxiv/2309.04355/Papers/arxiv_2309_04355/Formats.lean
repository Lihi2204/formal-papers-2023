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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Ring

/-!
# Sparse Matrix Statistics and COO, CSC, and VCSC Storage Formats

This module formalizes the matrix sparsity/uniqueness statistics and the COO, CSC, and
Value-Compressed Sparse Column (VCSC) formats from `arXiv:2309.04355` (Section 1,
`main.tex:119-121`; Section 3.1, `main.tex:187-228`), together with lossless round-trip
conversions and exact byte-size theorems matching Equations (1) and (2) (`eq:cscmem`, `eq:vcscmem`).

All results are proved strictly under standard Lean axioms.

## Main definitions

* `colSupport`, `colNnz`, `matrixNnz`, `colUniqueVals`, `colNUniq`, `colValRows`, `nonemptyCols`
* `COOMatrix` — Coordinate triplet format (`main.tex:120`)
* `CSCMatrix` — Compressed Sparse Column format (`main.tex:121, 204-209`)
* `VCSCColumn`, `VCSCMatrix` — Value-Compressed Sparse Column format (`main.tex:187-228`)

## Main results

* `COOMatrix.toMatrix_ofMatrix` — lossless round-trip for COO.
* `CSCMatrix.toMatrix_ofMatrix`, `CSCMatrix.toMatrix_ofCOO` — lossless round-trip for CSC.
* `CSCMatrix.byteSize_eq_formula` — exact CSC byte size matching Equation (1) (`eq:cscmem`).
* `VCSCMatrix.toMatrix_ofMatrix`, `VCSCMatrix.toMatrix_ofCOO`, `VCSCMatrix.toMatrix_ofCSC` —
  lossless round-trip for VCSC.
* `VCSCMatrix.byteSize_eq_formula` — exact VCSC byte size matching Equation (2) (`eq:vcscmem`).
-/

public section

namespace Papers.arxiv_2309_04355

/-! ### Matrix sparsity and per-column value uniqueness statistics -/

section Stats

variable {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]

/-- Set of row indices with nonzero entries in column `j` of `A`. -/
public def colSupport (A : Matrix (Fin m) (Fin n) α) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ A i j ≠ 0)

/-- Number of nonzero entries (`nnz_i`) in column `j` of `A`. -/
public def colNnz (A : Matrix (Fin m) (Fin n) α) (j : Fin n) : ℕ :=
  (colSupport A j).card

/-- Total number of nonzero entries (`nnz`) in `A`. -/
public def matrixNnz (A : Matrix (Fin m) (Fin n) α) : ℕ :=
  ∑ j : Fin n, colNnz A j

/-- Set of distinct nonzero values occurring in column `j` of `A`. -/
public def colUniqueVals (A : Matrix (Fin m) (Fin n) α) (j : Fin n) : Finset α :=
  (colSupport A j).image (fun i ↦ A i j)

/-- Number of unique nonzero values (`nUniq_i`) in column `j` of `A`. -/
public def colNUniq (A : Matrix (Fin m) (Fin n) α) (j : Fin n) : ℕ :=
  (colUniqueVals A j).card

/-- Set of row indices in column `j` where `A` attains the nonzero value `v`. -/
public def colValRows (A : Matrix (Fin m) (Fin n) α) (j : Fin n) (v : α) : Finset (Fin m) :=
  (colSupport A j).filter (fun i ↦ A i j = v)

/-- Set of columns of `A` containing at least one nonzero entry. -/
public def nonemptyCols (A : Matrix (Fin m) (Fin n) α) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ 0 < colNnz A j)

/-- `colNnz A j` equals the cardinality of `colSupport A j`. -/
public theorem colNnz_eq_card (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    colNnz A j = (colSupport A j).card := by rfl

/-- `colNUniq A j` equals the cardinality of `colUniqueVals A j`. -/
public theorem colNUniq_eq_card (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    colNUniq A j = (colUniqueVals A j).card := by rfl

/-- `matrixNnz A` equals the sum of `colNnz A j` over all columns. -/
public theorem matrixNnz_eq_sum (A : Matrix (Fin m) (Fin n) α) :
    matrixNnz A = ∑ j : Fin n, colNnz A j := by rfl

/-- Membership characterization for `colSupport`. -/
public theorem mem_colSupport {A : Matrix (Fin m) (Fin n) α} {j : Fin n} {i : Fin m} :
    i ∈ colSupport A j ↔ A i j ≠ 0 := by
  simp [colSupport]

/-- Membership characterization for `colUniqueVals`. -/
public theorem mem_colUniqueVals {A : Matrix (Fin m) (Fin n) α} {j : Fin n} {v : α} :
    v ∈ colUniqueVals A j ↔ ∃ i : Fin m, A i j = v ∧ v ≠ 0 := by
  simp only [colUniqueVals, Finset.mem_image, mem_colSupport]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, rfl, hi⟩
  · rintro ⟨i, rfl, hv⟩
    exact ⟨i, hv, rfl⟩

/-- Every element of `colUniqueVals A j` is nonzero. -/
public theorem ne_zero_of_mem_colUniqueVals {A : Matrix (Fin m) (Fin n) α} {j : Fin n} {v : α}
    (hv : v ∈ colUniqueVals A j) : v ≠ 0 :=
  ((mem_colUniqueVals.mp hv).choose_spec).2

/-- Membership characterization for `colValRows`. -/
public theorem mem_colValRows {A : Matrix (Fin m) (Fin n) α} {j : Fin n} {v : α} {i : Fin m} :
    i ∈ colValRows A j v ↔ A i j = v ∧ v ≠ 0 := by
  simp only [colValRows, Finset.mem_filter, mem_colSupport]
  constructor
  · rintro ⟨hne, rfl⟩
    exact ⟨rfl, hne⟩
  · rintro ⟨rfl, hne⟩
    exact ⟨hne, rfl⟩

/-- Membership characterization for `nonemptyCols`. -/
public theorem mem_nonemptyCols {A : Matrix (Fin m) (Fin n) α} {j : Fin n} :
    j ∈ nonemptyCols A ↔ 0 < colNnz A j := by
  simp [nonemptyCols]

/-- The number of unique nonzero values in a column never exceeds its number of nonzeros. -/
public theorem colNUniq_le_colNnz (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    colNUniq A j ≤ colNnz A j :=
  Finset.card_image_le

/-- A column has zero unique nonzero values iff it has zero nonzero entries. -/
public theorem colNUniq_eq_zero_iff (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    colNUniq A j = 0 ↔ colNnz A j = 0 := by
  simp [colNUniq, colNnz, colUniqueVals]

/-- A column has at least one unique nonzero value iff it has at least one nonzero entry. -/
public theorem colNUniq_pos_iff (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    0 < colNUniq A j ↔ 0 < colNnz A j := by
  have h := colNUniq_eq_zero_iff A j
  omega

/-- Each column has at most `m` nonzero entries. -/
public theorem colNnz_le_rows (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    colNnz A j ≤ m := by
  simpa [colNnz] using (Finset.card_le_univ (colSupport A j))

/-- Total nonzeros never exceed `m * n`. -/
public theorem matrixNnz_le_size (A : Matrix (Fin m) (Fin n) α) :
    matrixNnz A ≤ m * n := by
  calc
    matrixNnz A = ∑ j : Fin n, colNnz A j := rfl
    _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum (fun j _ ↦ colNnz_le_rows A j)
    _ = n * m := by simp
    _ = m * n := Nat.mul_comm n m

/-- Every unique value occurring in column `j` has at least one row occurrence. -/
public theorem colValRows_card_pos {A : Matrix (Fin m) (Fin n) α} {j : Fin n} {v : α}
    (hv : v ∈ colUniqueVals A j) : 0 < (colValRows A j v).card := by
  rcases mem_colUniqueVals.mp hv with ⟨i, hi, hne⟩
  exact Finset.card_pos.mpr ⟨i, mem_colValRows.mpr ⟨hi, hne⟩⟩

/-- Partitioning column `j`'s nonzero entries by unique value preserves the total count `nnz_j`. -/
public theorem sum_colValRows_card (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    ∑ v ∈ colUniqueVals A j, (colValRows A j v).card = colNnz A j := by
  classical
  have hpart : (colUniqueVals A j).biUnion (colValRows A j) = colSupport A j := by
    ext i
    simp only [Finset.mem_biUnion, mem_colUniqueVals, mem_colValRows, mem_colSupport]
    constructor
    · rintro ⟨v, -, rfl, hv⟩; exact hv
    · intro hi; exact ⟨A i j, ⟨i, rfl, hi⟩, rfl, hi⟩
  have hdisj : Set.PairwiseDisjoint (colUniqueVals A j : Set α) (colValRows A j) := by
    intro v₁ _ v₂ _ hne
    change Disjoint (colValRows A j v₁) (colValRows A j v₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (mem_colValRows.mp hi₁).1
    have h2 := (mem_colValRows.mp hi₂).1
    exact hne (h1.symm.trans h2)
  rw [← Finset.card_biUnion hdisj, hpart]
  rfl

/-- `matrixNnz A` equals the cardinality of the set of nonzero `(row, col)` coordinates. -/
public theorem matrixNnz_eq_card_filter (A : Matrix (Fin m) (Fin n) α) :
    matrixNnz A = (Finset.univ.filter (fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0)).card := by
  classical
  unfold matrixNnz colNnz colSupport
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.2 (heq_of_eq h.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩

/-- A matrix has at least one nonempty column iff it is not the zero matrix. -/
public theorem nonemptyCols_nonempty_iff (A : Matrix (Fin m) (Fin n) α) :
    (nonemptyCols A).Nonempty ↔ A ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩ h0
    rw [mem_nonemptyCols] at hj
    subst h0
    simp [colNnz, colSupport] at hj
  · intro hne
    by_contra hemp
    apply hne
    ext i j
    by_contra hij
    have hj : j ∈ nonemptyCols A := by
      rw [mem_nonemptyCols]
      exact Finset.card_pos.mpr ⟨i, mem_colSupport.mpr hij⟩
    exact hemp ⟨j, hj⟩

/-- Total nonzero count equals the sum over nonempty columns only. -/
public theorem matrixNnz_eq_sum_nonemptyCols (A : Matrix (Fin m) (Fin n) α) :
    matrixNnz A = ∑ j ∈ nonemptyCols A, colNnz A j := by
  unfold matrixNnz
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ hj
  rw [mem_nonemptyCols] at hj
  omega

/-- Total unique-value count across columns equals the sum over nonempty columns only. -/
public theorem sum_colNUniq_eq_sum_nonemptyCols (A : Matrix (Fin m) (Fin n) α) :
    ∑ j : Fin n, colNUniq A j = ∑ j ∈ nonemptyCols A, colNUniq A j := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ hj
  rw [mem_nonemptyCols] at hj
  have h0 : colNnz A j = 0 := by omega
  exact (colNUniq_eq_zero_iff A j).mpr h0

end Stats

/-! ### Internal list lookup helpers for lossless format decoding -/

private theorem find?_pair_of_mem {β γ : Type*} [DecidableEq β] {l : List (β × γ)} {b : β} {c : γ}
    (hnodup : (l.map Prod.fst).Nodup) (hmem : (b, c) ∈ l) :
    l.find? (fun p ↦ decide (p.1 = b)) = some (b, c) := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp
    · have hne : hd.1 ≠ b := by
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨(b, c), hmem, rfl⟩
      simp [hne, ih hnodup.2 hmem]

private theorem lookup_pair_eq_iff_mem {β γ : Type*} [DecidableEq β] [Zero γ]
    {l : List (β × γ)} (hnodup : (l.map Prod.fst).Nodup) {b : β} {v : γ} (hv : v ≠ 0) :
    ((l.find? (fun p ↦ decide (p.1 = b))).elim 0 Prod.snd) = v ↔ (b, v) ∈ l := by
  constructor
  · intro heq
    cases hfind : l.find? (fun p ↦ decide (p.1 = b)) with
    | none =>
      rw [hfind] at heq
      exact absurd heq.symm hv
    | some p =>
      rw [hfind] at heq
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      cases p with
      | mk r val =>
        simp only [Option.elim_some] at heq
        simp only at hpred
        subst hpred; subst heq
        exact hmem
  · intro hmem
    rw [find?_pair_of_mem hnodup hmem]
    rfl

private theorem nodup_finRange_filter (m : ℕ) (p : Fin m → Bool) :
    ((List.finRange m).filter p).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange m).filter p

/-! ### Coordinate (COO) sparse matrix format -/

/-- Coordinate (COO) sparse matrix format (`main.tex:120`): stores a duplicate-free list of
`(row, col, value)` triplets for nonzero entries. -/
@[ext]
public structure COOMatrix (m n : ℕ) (α : Type*) [Zero α] where
  /-- Stored `(row, col, value)` triplets. -/
  entries : List (Fin m × Fin n × α)
  /-- Every stored entry has a nonzero value. -/
  nonzero : ∀ e ∈ entries, e.2.2 ≠ 0
  /-- No `(row, col)` coordinate appears more than once. -/
  nodupPos : (entries.map (fun e ↦ (e.1, e.2.1))).Nodup

/-- Decodes a `COOMatrix` into its dense `Matrix (Fin m) (Fin n) α`. -/
public def COOMatrix.toMatrix {m n : ℕ} {α : Type*} [Zero α] (C : COOMatrix m n α) :
    Matrix (Fin m) (Fin n) α :=
  Matrix.of (fun i j ↦
    match C.entries.find? (fun e ↦ decide (e.1 = i ∧ e.2.1 = j)) with
    | some e => e.2.2
    | none => 0)

private theorem find?_triplet_of_mem {m n : ℕ} {α : Type*} {l : List (Fin m × Fin n × α)}
    (hnodup : (l.map (fun e ↦ (e.1, e.2.1))).Nodup)
    {i : Fin m} {j : Fin n} {v : α} (hmem : (i, j, v) ∈ l) :
    l.find? (fun e ↦ decide (e.1 = i ∧ e.2.1 = j)) = some (i, j, v) := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp
    · have hne : ¬ (hd.1 = i ∧ hd.2.1 = j) := by
        rintro ⟨h1, h2⟩
        apply hnodup.1
        rw [h1, h2]
        exact List.mem_map.mpr ⟨(i, j, v), hmem, rfl⟩
      simp only [List.find?_cons, decide_eq_false_iff_not.mpr hne]
      exact ih hnodup.2 hmem

/-- Entry evaluation of `COOMatrix.toMatrix` at a stored triplet. -/
public theorem COOMatrix.toMatrix_of_mem {m n : ℕ} {α : Type*} [Zero α] (C : COOMatrix m n α)
    {i : Fin m} {j : Fin n} {v : α} (hmem : (i, j, v) ∈ C.entries) :
    C.toMatrix i j = v := by
  unfold COOMatrix.toMatrix
  simp only [Matrix.of_apply, find?_triplet_of_mem C.nodupPos hmem]

/-- Entry characterization for `COOMatrix.toMatrix`: a nonzero value `v` appears at `(i, j)` iff
`(i, j, v) ∈ C.entries`. -/
public theorem COOMatrix.toMatrix_eq_iff_mem {m n : ℕ} {α : Type*} [Zero α] (C : COOMatrix m n α)
    {i : Fin m} {j : Fin n} {v : α} (hv : v ≠ 0) :
    C.toMatrix i j = v ↔ (i, j, v) ∈ C.entries := by
  constructor
  · intro heq
    unfold COOMatrix.toMatrix at heq
    simp only [Matrix.of_apply] at heq
    cases hfind : C.entries.find? (fun e ↦ decide (e.1 = i ∧ e.2.1 = j)) with
    | none =>
      rw [hfind] at heq
      exact absurd heq.symm hv
    | some e =>
      rw [hfind] at heq
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      cases e with
      | mk r rest =>
        cases rest with
        | mk c val =>
          simp only at hpred heq
          rcases hpred with ⟨rfl, rfl⟩
          subst heq
          exact hmem
  · exact C.toMatrix_of_mem

/-- The number of stored COO triplets equals `matrixNnz C.toMatrix`. -/
public theorem COOMatrix.entries_length_eq_nnz {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : COOMatrix m n α) :
    C.entries.length = matrixNnz C.toMatrix := by
  rw [matrixNnz_eq_card_filter]
  have hnodup : (C.entries.map (fun e ↦ (e.1, e.2.1))).Nodup := C.nodupPos
  rw [← List.length_map (f := fun e : Fin m × Fin n × α ↦ (e.1, e.2.1))]
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext ⟨i, j⟩
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r, c, v⟩, hmem, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    rw [C.toMatrix_of_mem hmem]
    exact C.nonzero _ hmem
  · intro hne
    have hmem := (C.toMatrix_eq_iff_mem hne).mp rfl
    exact ⟨(i, j, C.toMatrix i j), hmem, rfl⟩

/-- Constructs a `COOMatrix` from a dense matrix `A` in column-major order. -/
public def COOMatrix.ofMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : COOMatrix m n α where
  entries := (List.finRange n).flatMap (fun j ↦
    ((List.finRange m).filter (fun i ↦ decide (A i j ≠ 0))).map (fun i ↦ (i, j, A i j)))
  nonzero := by
    intro e he
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and] at he
    rcases he with ⟨j, i, hne, rfl⟩
    exact hne
  nodupPos := by
    have hmap : ((List.finRange n).flatMap (fun j ↦
        ((List.finRange m).filter (fun i ↦ decide (A i j ≠ 0))).map
          (fun i ↦ (i, j, A i j)))).map (fun e ↦ (e.1, e.2.1)) =
        (List.finRange n).flatMap (fun j ↦
          ((List.finRange m).filter (fun i ↦ decide (A i j ≠ 0))).map (fun i ↦ (i, j))) := by
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro j _
      exact ((List.nodup_finRange m).filter _).map (fun a b h ↦ by simpa using h)
    · refine (List.nodup_finRange n).imp_of_mem (fun {j₁ j₂} _ _ hne ↦ ?_)
      intro p hp₁ hp₂
      simp only [List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨i₁, -, rfl⟩
      rcases hp₂ with ⟨i₂, -, heq⟩
      exact hne (Prod.mk.inj heq).2.symm

/-- Lossless round-trip: `COOMatrix.toMatrix (COOMatrix.ofMatrix A) = A`. -/
public theorem COOMatrix.toMatrix_ofMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) :
    (COOMatrix.ofMatrix A).toMatrix = A := by
  ext i j
  by_cases h : A i j = 0
  · rw [h]
    by_contra hne
    have hmem := ((COOMatrix.ofMatrix A).toMatrix_eq_iff_mem hne).mp rfl
    simp only [COOMatrix.ofMatrix, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq, true_and] at hmem
    rcases hmem with ⟨c, r, hne', heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, -⟩
    exact hne' h
  · refine (COOMatrix.ofMatrix A).toMatrix_of_mem ?_
    simp only [COOMatrix.ofMatrix, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, i, h, rfl⟩

/-! ### Compressed Sparse Column (CSC) format and Equation (1) -/

/-- Compressed Sparse Column (CSC) format (`main.tex:121, 204-209`): stores concatenated nonzero
`values`, corresponding `rowIndices` (sorted strictly increasing within each column), and
`n + 1` column pointer offsets `colPtrs`. -/
@[ext]
public structure CSCMatrix (m n : ℕ) (α : Type*) [Zero α] where
  /-- Concatenated nonzero entry values in column-major order. -/
  values : List α
  /-- Row index for each stored nonzero entry. -/
  rowIndices : List (Fin m)
  /-- Column pointer offsets of length `n + 1`. -/
  colPtrs : List ℕ
  /-- `values` and `rowIndices` have equal length (`nnz`). -/
  values_length : values.length = rowIndices.length
  /-- `colPtrs` has length `n + 1`. -/
  colPtrs_length : colPtrs.length = n + 1
  /-- The initial column pointer is `0`. -/
  colPtrs_head : colPtrs[0]'(by omega) = 0
  /-- The final column pointer equals `values.length`. -/
  colPtrs_last : colPtrs[n]'(by omega) = values.length
  /-- Column pointers are nondecreasing. -/
  colPtrs_mono : colPtrs.Pairwise (· ≤ ·)
  /-- Every stored value is nonzero. -/
  values_nonzero : ∀ v ∈ values, v ≠ 0
  /-- Row indices in each column slice are strictly increasing. -/
  col_rows_sorted : ∀ j : Fin n,
    ((rowIndices.drop (colPtrs[j.val]'(by omega))).take
      (colPtrs[j.val + 1]'(by omega) - colPtrs[j.val]'(by omega))).Pairwise (· < ·)

/-- Start offset of column `j` in a `CSCMatrix`. -/
public def CSCMatrix.colStart {m n : ℕ} {α : Type*} [Zero α] (M : CSCMatrix m n α)
    (j : Fin n) : ℕ :=
  M.colPtrs[j.val]'(by have := M.colPtrs_length; omega)

/-- End offset (exclusive) of column `j` in a `CSCMatrix`. -/
public def CSCMatrix.colEnd {m n : ℕ} {α : Type*} [Zero α] (M : CSCMatrix m n α)
    (j : Fin n) : ℕ :=
  M.colPtrs[j.val + 1]'(by have := M.colPtrs_length; omega)

private theorem csc_colPtrs_getElem_le {m n : ℕ} {α : Type*} [Zero α] (M : CSCMatrix m n α)
    {a b : ℕ} (hab : a ≤ b) (hb : b < M.colPtrs.length) :
    M.colPtrs[a]'(by omega) ≤ M.colPtrs[b]'hb := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp M.colPtrs_mono) a b (by omega) hb hlt

/-- `M.colStart j ≤ M.colEnd j`. -/
public theorem CSCMatrix.colStart_le_colEnd {m n : ℕ} {α : Type*} [Zero α]
    (M : CSCMatrix m n α) (j : Fin n) :
    M.colStart j ≤ M.colEnd j :=
  csc_colPtrs_getElem_le M (Nat.le_succ _) (by have := M.colPtrs_length; omega)

/-- `M.colEnd j ≤ M.values.length`. -/
public theorem CSCMatrix.colEnd_le_values_length {m n : ℕ} {α : Type*} [Zero α]
    (M : CSCMatrix m n α) (j : Fin n) :
    M.colEnd j ≤ M.values.length := by
  have hle := csc_colPtrs_getElem_le M (Nat.succ_le_of_lt j.isLt)
    (by have := M.colPtrs_length; omega)
  rwa [M.colPtrs_last] at hle

/-- Slice of `(row, value)` pairs belonging to column `j` in `M`. -/
public def CSCMatrix.colEntries {m n : ℕ} {α : Type*} [Zero α] (M : CSCMatrix m n α)
    (j : Fin n) : List (Fin m × α) :=
  ((M.rowIndices.zip M.values).drop (M.colStart j)).take (M.colEnd j - M.colStart j)

/-- Row indices in `M.colEntries j` are strictly increasing (hence duplicate-free). -/
public theorem CSCMatrix.colEntries_fst_pairwise {m n : ℕ} {α : Type*} [Zero α]
    (M : CSCMatrix m n α) (j : Fin n) :
    ((M.colEntries j).map Prod.fst).Pairwise (· < ·) := by
  have hzip : (M.rowIndices.zip M.values).map Prod.fst = M.rowIndices :=
    List.map_fst_zip (by have := M.values_length; omega)
  have hmap : (M.colEntries j).map Prod.fst =
      (M.rowIndices.drop (M.colStart j)).take (M.colEnd j - M.colStart j) := by
    unfold CSCMatrix.colEntries
    rw [List.map_take, List.map_drop, hzip]
  rw [hmap]
  exact M.col_rows_sorted j

/-- Length of `M.colEntries j` equals `M.colEnd j - M.colStart j`. -/
public theorem CSCMatrix.colEntries_length {m n : ℕ} {α : Type*} [Zero α]
    (M : CSCMatrix m n α) (j : Fin n) :
    (M.colEntries j).length = M.colEnd j - M.colStart j := by
  unfold CSCMatrix.colEntries
  have hlen : (M.rowIndices.zip M.values).length = M.values.length := by
    rw [List.length_zip, M.values_length, min_self]
  have hend := M.colEnd_le_values_length j
  have hst := M.colStart_le_colEnd j
  simp only [List.length_take, List.length_drop, hlen]
  omega

/-- Decodes a `CSCMatrix` into its dense `Matrix (Fin m) (Fin n) α`. -/
public def CSCMatrix.toMatrix {m n : ℕ} {α : Type*} [Zero α] (M : CSCMatrix m n α) :
    Matrix (Fin m) (Fin n) α :=
  Matrix.of (fun i j ↦ ((M.colEntries j).find? (fun p ↦ decide (p.1 = i))).elim 0 Prod.snd)

/-- Entry characterization for `CSCMatrix.toMatrix`. -/
public theorem CSCMatrix.toMatrix_eq_iff_mem {m n : ℕ} {α : Type*} [Zero α]
    (M : CSCMatrix m n α) {i : Fin m} {j : Fin n} {v : α} (hv : v ≠ 0) :
    M.toMatrix i j = v ↔ (i, v) ∈ M.colEntries j := by
  unfold CSCMatrix.toMatrix
  simp only [Matrix.of_apply]
  exact lookup_pair_eq_iff_mem ((M.colEntries_fst_pairwise j).imp (fun h ↦ ne_of_lt h)) (b := i) hv

/-- Every value stored in `M.colEntries j` is nonzero. -/
public theorem CSCMatrix.colEntries_val_ne_zero {m n : ℕ} {α : Type*} [Zero α]
    (M : CSCMatrix m n α) (j : Fin n) {p : Fin m × α} (hp : p ∈ M.colEntries j) :
    p.2 ≠ 0 := by
  unfold CSCMatrix.colEntries at hp
  have h1 : p ∈ M.rowIndices.zip M.values :=
    List.mem_of_mem_drop (List.mem_of_mem_take hp)
  exact M.values_nonzero p.2 (List.of_mem_zip h1).2

/-- The length of column `j`'s CSC slice equals `colNnz M.toMatrix j`. -/
public theorem CSCMatrix.colEntries_length_eq_colNnz {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (M : CSCMatrix m n α) (j : Fin n) :
    (M.colEntries j).length = colNnz M.toMatrix j := by
  have hnodup : ((M.colEntries j).map Prod.fst).Nodup :=
    (M.colEntries_fst_pairwise j).imp (fun h ↦ ne_of_lt h)
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnodup]
  unfold colNnz
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_map, mem_colSupport]
  constructor
  · rintro ⟨⟨r, v⟩, hmem, rfl⟩
    have hv := M.colEntries_val_ne_zero j hmem
    rw [(M.toMatrix_eq_iff_mem hv).mpr hmem]
    exact hv
  · intro hne
    have hmem := (M.toMatrix_eq_iff_mem hne).mp rfl
    exact ⟨(i, M.toMatrix i j), hmem, rfl⟩

private theorem sum_fin_colPtrs_diff {m n : ℕ} {α : Type*} [Zero α] (M : CSCMatrix m n α) :
    ∑ j : Fin n, (M.colEnd j - M.colStart j) = M.values.length := by
  have htel : ∀ k (hk : k ≤ n),
      ∑ j : Fin k, (M.colPtrs[j.val + 1]'(by have := M.colPtrs_length; omega) -
        M.colPtrs[j.val]'(by have := M.colPtrs_length; omega)) =
        M.colPtrs[k]'(by have := M.colPtrs_length; omega) := by
    intro k hk
    induction k with
    | zero =>
      simp [M.colPtrs_head]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (Nat.le_of_succ_le hk)
      have hle : M.colPtrs[k]'(by have := M.colPtrs_length; omega) ≤
          M.colPtrs[k + 1]'(by have := M.colPtrs_length; omega) :=
        csc_colPtrs_getElem_le M (Nat.le_succ k) (by have := M.colPtrs_length; omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hih]
      omega
  simpa [CSCMatrix.colStart, CSCMatrix.colEnd, M.colPtrs_last] using htel n le_rfl

/-- Total number of stored values in a `CSCMatrix` equals `matrixNnz M.toMatrix`. -/
public theorem CSCMatrix.values_length_eq_nnz {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : CSCMatrix m n α) :
    M.values.length = matrixNnz M.toMatrix := by
  unfold matrixNnz
  rw [← sum_fin_colPtrs_diff M]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [← M.colEntries_length j, M.colEntries_length_eq_colNnz j]

/-- Byte size of a `CSCMatrix` given value byte size `valSize` and index byte size `idxSize`
(`eq:cscmem`, `main.tex:204-209`). -/
public def CSCMatrix.byteSize {m n : ℕ} {α : Type*} [Zero α] (valSize idxSize : ℕ)
    (M : CSCMatrix m n α) : ℕ :=
  valSize * M.values.length + idxSize * M.rowIndices.length + idxSize * M.colPtrs.length

/-- **Equation (1) (`eq:cscmem`, `main.tex:204-209`)**: the byte size of any valid `CSCMatrix`
equals `valSize * nnz + idxSize * nnz + idxSize * (ncol + 1)`. -/
public theorem CSCMatrix.byteSize_eq_formula {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize idxSize : ℕ) (M : CSCMatrix m n α) :
    M.byteSize valSize idxSize =
      valSize * matrixNnz M.toMatrix + idxSize * matrixNnz M.toMatrix + idxSize * (n + 1) := by
  unfold CSCMatrix.byteSize
  rw [← M.values_length, M.values_length_eq_nnz, M.colPtrs_length]

private def prefixSums (cs : List ℕ) : List ℕ :=
  (List.range (cs.length + 1)).map (fun k ↦ (cs.take k).sum)

private theorem prefixSums_length (cs : List ℕ) : (prefixSums cs).length = cs.length + 1 := by
  simp [prefixSums]

private theorem prefixSums_getElem (cs : List ℕ) (k : ℕ) (hk : k < (prefixSums cs).length) :
    (prefixSums cs)[k]'hk = (cs.take k).sum := by
  simp [prefixSums]

private theorem list_sum_take_mono (cs : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (cs.take a).sum ≤ (cs.take b).sum := by
  induction cs generalizing a b with
  | nil => simp
  | cons c cs ih =>
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ hab)) c

private theorem list_take_succ_sum (cs : List ℕ) {k : ℕ} (hk : k < cs.length) :
    (cs.take (k + 1)).sum = (cs.take k).sum + cs[k] := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih (Nat.lt_of_succ_lt_succ hk), Nat.add_assoc]

private theorem flatMap_drop_take {β γ : Type*} (l : List β) (f : β → List γ) {k : ℕ}
    (hk : k < l.length) :
    ((l.flatMap f).drop ((l.map (fun x ↦ (f x).length)).take k).sum).take (f (l[k]'hk)).length =
      f (l[k]'hk) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.sum_nil, List.drop_zero, List.getElem_cons_zero,
        List.flatMap_cons]
      rw [List.take_append_of_le_length le_rfl, List.take_length]
    | succ k =>
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatMap_cons,
        List.getElem_cons_succ]
      rw [List.drop_append]
      have hdrop_nil : (f x).drop ((f x).length +
          ((xs.map (fun y ↦ (f y).length)).take k).sum) = [] :=
        List.drop_eq_nil_of_le (Nat.le_add_right _ _)
      rw [hdrop_nil, List.nil_append, Nat.add_sub_cancel_left]
      exact ih (Nat.lt_of_succ_lt_succ hk)

/-- Constructs a `CSCMatrix` from a dense matrix `A`. -/
public def CSCMatrix.ofMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : CSCMatrix m n α :=
  let colRows : Fin n → List (Fin m) := fun j ↦
    (List.finRange m).filter (fun i ↦ decide (A i j ≠ 0))
  let colLens : List ℕ := (List.finRange n).map (fun j ↦ (colRows j).length)
  { values := (List.finRange n).flatMap (fun j ↦ (colRows j).map (fun i ↦ A i j))
    rowIndices := (List.finRange n).flatMap colRows
    colPtrs := prefixSums colLens
    values_length := by
      simp [List.length_flatMap]
    colPtrs_length := by
      simp [prefixSums_length, colLens]
    colPtrs_head := by
      simp [prefixSums]
    colPtrs_last := by
      have hlen : colLens.length = n := by simp [colLens]
      rw [prefixSums_getElem]
      have htake : colLens.take n = colLens := List.take_of_length_le (le_of_eq hlen)
      rw [htake]
      simp [colLens, List.length_flatMap]
    colPtrs_mono := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [prefixSums_getElem, prefixSums_getElem]
      exact list_sum_take_mono colLens (Nat.le_of_lt hab)
    values_nonzero := by
      intro v hv
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hv
      rcases hv with ⟨j, i, hi, rfl⟩
      simp only [colRows, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hi
      exact hi
    col_rows_sorted := by
      intro j
      have hlen : colLens.length = n := by simp [colLens]
      have h1 : (prefixSums colLens)[j.val]'(by rw [prefixSums_length, hlen]; omega) =
          (colLens.take j.val).sum := prefixSums_getElem colLens j.val _
      have h2 : (prefixSums colLens)[j.val + 1]'(by rw [prefixSums_length, hlen]; omega) =
          (colLens.take (j.val + 1)).sum := prefixSums_getElem colLens (j.val + 1) _
      have hdiff : (colLens.take (j.val + 1)).sum - (colLens.take j.val).sum =
          (colRows j).length := by
        rw [list_take_succ_sum colLens (by rw [hlen]; exact j.isLt)]
        have hjget : colLens[j.val]'(by rw [hlen]; exact j.isLt) = (colRows j).length := by
          simp [colLens]
        rw [hjget, Nat.add_sub_cancel_left]
      rw [h1, h2, hdiff]
      have hslice := flatMap_drop_take (List.finRange n) colRows
        (k := j.val) (by simp)
      have hfin : (List.finRange n)[j.val]'(by simp) = j := by simp
      rw [hfin] at hslice
      have hcolLens : (List.finRange n).map (fun x ↦ (colRows x).length) = colLens := rfl
      rw [hcolLens] at hslice
      rw [hslice]
      exact nodup_finRange_filter m _ }

/-- Lossless round-trip: `CSCMatrix.toMatrix (CSCMatrix.ofMatrix A) = A`. -/
public theorem CSCMatrix.toMatrix_ofMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) :
    (CSCMatrix.ofMatrix A).toMatrix = A := by
  let colRows : Fin n → List (Fin m) := fun j ↦
    (List.finRange m).filter (fun i ↦ decide (A i j ≠ 0))
  let colLens : List ℕ := (List.finRange n).map (fun j ↦ (colRows j).length)
  have hcolEntries : ∀ j : Fin n,
      (CSCMatrix.ofMatrix A).colEntries j = (colRows j).map (fun i ↦ (i, A i j)) := by
    intro j
    have hzip : ((List.finRange n).flatMap colRows).zip
        ((List.finRange n).flatMap (fun c ↦ (colRows c).map (fun i ↦ A i c))) =
        (List.finRange n).flatMap (fun c ↦ (colRows c).map (fun i ↦ (i, A i c))) := by
      have haux : ∀ l : List (Fin n),
          (l.flatMap colRows).zip (l.flatMap (fun c ↦ (colRows c).map (fun i ↦ A i c))) =
            l.flatMap (fun c ↦ (colRows c).map (fun i ↦ (i, A i c))) := by
        intro l
        induction l with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.flatMap_cons]
          rw [List.zip_append (by simp), ih]
          congr 1
          induction colRows c with
          | nil => rfl
          | cons r rs ihr => simp [ihr]
      exact haux (List.finRange n)
    unfold CSCMatrix.colEntries CSCMatrix.colStart CSCMatrix.colEnd
    dsimp only [CSCMatrix.ofMatrix]
    rw [hzip]
    have hlen : colLens.length = n := by simp [colLens]
    change (((List.finRange n).flatMap (fun c ↦ (colRows c).map (fun i ↦ (i, A i c)))).drop
      ((prefixSums colLens)[j.val]'(by rw [prefixSums_length, hlen]; omega))).take
      ((prefixSums colLens)[j.val + 1]'(by rw [prefixSums_length, hlen]; omega) -
        (prefixSums colLens)[j.val]'(by rw [prefixSums_length, hlen]; omega)) =
      (colRows j).map (fun i ↦ (i, A i j))
    rw [prefixSums_getElem colLens j.val _, prefixSums_getElem colLens (j.val + 1) _]
    have hdiff : (colLens.take (j.val + 1)).sum - (colLens.take j.val).sum =
        ((colRows j).map (fun i ↦ (i, A i j))).length := by
      rw [list_take_succ_sum colLens (by rw [hlen]; exact j.isLt)]
      have hjget : colLens[j.val]'(by rw [hlen]; exact j.isLt) = (colRows j).length := by
        simp [colLens]
      rw [hjget, List.length_map, Nat.add_sub_cancel_left]
    rw [hdiff]
    have hslice := flatMap_drop_take (List.finRange n)
      (fun c ↦ (colRows c).map (fun i ↦ (i, A i c))) (k := j.val) (by simp)
    have hfin : (List.finRange n)[j.val]'(by simp) = j := by simp
    rw [hfin] at hslice
    have hmap : (List.finRange n).map (fun c ↦ ((colRows c).map (fun i ↦ (i, A i c))).length) =
        colLens := by
      simp [colLens]
    rw [hmap] at hslice
    exact hslice
  ext i j
  by_cases h : A i j = 0
  · rw [h]
    by_contra hne
    have hmem := ((CSCMatrix.ofMatrix A).toMatrix_eq_iff_mem hne).mp rfl
    rw [hcolEntries j] at hmem
    simp only [colRows, List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
      true_and, Prod.mk.injEq] at hmem
    rcases hmem with ⟨r, hr, rfl, -⟩
    exact hr h
  · refine ((CSCMatrix.ofMatrix A).toMatrix_eq_iff_mem h).mpr ?_
    rw [hcolEntries j]
    simp only [colRows, List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
      true_and]
    exact ⟨i, h, rfl⟩

/-- Constructs a `CSCMatrix` from a `COOMatrix`. -/
public def CSCMatrix.ofCOO {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : COOMatrix m n α) : CSCMatrix m n α :=
  CSCMatrix.ofMatrix C.toMatrix

/-- Lossless conversion from COO to CSC. -/
public theorem CSCMatrix.toMatrix_ofCOO {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : COOMatrix m n α) :
    (CSCMatrix.ofCOO C).toMatrix = C.toMatrix :=
  CSCMatrix.toMatrix_ofMatrix C.toMatrix

/-! ### Value-Compressed Sparse Column (VCSC) format and Equation (2) -/

/-- Expands parallel `values`, `counts`, and `indices` arrays into a flat list of `(row, value)`
pairs by pairing each value `v` with its slice of `c` consecutive row indices. -/
public def expandVCSCBlocks {m : ℕ} {α : Type*} :
    List α → List ℕ → List (Fin m) → List (Fin m × α)
  | [], _, _ => []
  | _, [], _ => []
  | v :: vs, c :: cs, idxs =>
      (idxs.take c).map (fun r ↦ (r, v)) ++ expandVCSCBlocks vs cs (idxs.drop c)

@[simp]
public theorem expandVCSCBlocks_nil_left {m : ℕ} {α : Type*} (cs : List ℕ) (idxs : List (Fin m)) :
    expandVCSCBlocks ([] : List α) cs idxs = [] := by rfl

@[simp]
public theorem expandVCSCBlocks_cons {m : ℕ} {α : Type*} (v : α) (vs : List α) (c : ℕ)
    (cs : List ℕ) (idxs : List (Fin m)) :
    expandVCSCBlocks (v :: vs) (c :: cs) idxs =
      (idxs.take c).map (fun r ↦ (r, v)) ++ expandVCSCBlocks vs cs (idxs.drop c) := by rfl

/-- Projecting the row indices of `expandVCSCBlocks` recovers the exact `indices` array. -/
public theorem expandVCSCBlocks_map_fst {m : ℕ} {α : Type*} :
    ∀ (vs : List α) (cs : List ℕ) (idxs : List (Fin m)),
      cs.length = vs.length → idxs.length = cs.sum →
      (expandVCSCBlocks vs cs idxs).map Prod.fst = idxs
  | [], [], idxs, _, hlen => by
      simp only [List.sum_nil] at hlen
      cases idxs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | [], _ :: _, _, hcl, _ => by simp at hcl
  | _ :: _, [], _, hcl, _ => by simp at hcl
  | v :: vs, c :: cs, idxs, hcl, hlen => by
      simp only [expandVCSCBlocks_cons, List.map_append, List.map_map]
      have hleft : List.map (Prod.fst ∘ fun r ↦ (r, v)) (idxs.take c) = idxs.take c := by
        simp [Function.comp_def]
      rw [hleft]
      have hdrop_len : (idxs.drop c).length = cs.sum := by
        simp only [List.length_drop, List.sum_cons] at hlen ⊢
        omega
      rw [expandVCSCBlocks_map_fst vs cs (idxs.drop c) (by simpa using hcl) hdrop_len]
      exact List.take_append_drop c idxs

/-- Membership characterization for `expandVCSCBlocks`. -/
public theorem mem_expandVCSCBlocks_iff {m : ℕ} {α : Type*} :
    ∀ {vs : List α} {cs : List ℕ} {idxs : List (Fin m)}
      (hcl : cs.length = vs.length) (_hlen : idxs.length = cs.sum)
      {r : Fin m} {v : α},
        (r, v) ∈ expandVCSCBlocks vs cs idxs ↔
          ∃ (k : ℕ) (hk : k < vs.length),
            vs[k]'hk = v ∧
            r ∈ (idxs.drop (cs.take k).sum).take (cs[k]'(by omega))
  | [], [], idxs, _, hlen, r, v => by
      simp only [List.sum_nil] at hlen
      simp
  | [], _ :: _, _, hcl, _, _, _ => by simp at hcl
  | _ :: _, [], _, hcl, _, _, _ => by simp at hcl
  | v₀ :: vs, c₀ :: cs, idxs, hcl, hlen, r, v => by
      have hcl' : cs.length = vs.length := by simpa using hcl
      have hdrop_len : (idxs.drop c₀).length = cs.sum := by
        simp only [List.length_drop, List.sum_cons] at hlen ⊢
        omega
      rw [expandVCSCBlocks_cons, List.mem_append, List.mem_map,
        mem_expandVCSCBlocks_iff hcl' hdrop_len]
      constructor
      · rintro (⟨r', hr', heq⟩ | ⟨k, hk, hvk, hrk⟩)
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨0, Nat.zero_lt_succ _, by simp, by simpa using hr'⟩
        · refine ⟨k + 1, Nat.succ_lt_succ hk, by simpa using hvk, ?_⟩
          simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
          rw [List.drop_drop] at hrk
          exact hrk
      · rintro ⟨k, hk, hvk, hrk⟩
        cases k with
        | zero =>
          left
          simp only [List.getElem_cons_zero] at hvk
          simp only [List.take_zero, List.sum_nil, List.drop_zero, List.getElem_cons_zero] at hrk
          exact ⟨r, hrk, Prod.ext rfl hvk⟩
        | succ k =>
          right
          refine ⟨k, Nat.lt_of_succ_lt_succ hk, by simpa using hvk, ?_⟩
          simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at hrk
          rw [List.drop_drop]
          exact hrk

/-- Single column of a Value-Compressed Sparse Column (VCSC) matrix (`main.tex:187-195`): stores
three arrays (`values`, `counts`, `indices`) with unique nonzero values, positive occurrence counts,
and row indices grouped by value and sorted strictly increasing within each value block. -/
@[ext]
public structure VCSCColumn (m : ℕ) (α : Type*) [Zero α] where
  /-- Unique nonzero values in the column. -/
  values : List α
  /-- Number of occurrences of each unique value. -/
  counts : List ℕ
  /-- Row indices ordered first by value block, then strictly increasing within each block. -/
  indices : List (Fin m)
  /-- Unique values are pairwise distinct. -/
  values_nodup : values.Nodup
  /-- Every stored value is nonzero. -/
  values_nonzero : ∀ v ∈ values, v ≠ 0
  /-- One count per unique value. -/
  counts_length : counts.length = values.length
  /-- Every unique value occurs at least once. -/
  counts_pos : ∀ c ∈ counts, 0 < c
  /-- Total stored row indices equals the sum of counts (`nnz_i`). -/
  indices_length : indices.length = counts.sum
  /-- Row indices are pairwise distinct across the entire column. -/
  indices_nodup : indices.Nodup
  /-- Within each value block `k`, row indices are sorted in strictly increasing order. -/
  blocks_sorted : ∀ (k : ℕ) (hk : k < values.length),
    ((indices.drop (counts.take k).sum).take (counts[k]'(by omega))).Pairwise (· < ·)

/-- Value-Compressed Sparse Column (VCSC) sparse matrix (`main.tex:187-228`). -/
@[ext]
public structure VCSCMatrix (m n : ℕ) (α : Type*) [Zero α] where
  /-- Per-column VCSC storage. -/
  cols : Fin n → VCSCColumn m α

/-- Row-index block for the `k`-th unique value in `col`. -/
public def VCSCColumn.blockIndices {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α)
    (k : ℕ) (hk : k < col.values.length) : List (Fin m) :=
  (col.indices.drop (col.counts.take k).sum).take
    (col.counts[k]'(by have := col.counts_length; omega))

/-- The `k`-th value block of `col` has length `col.counts[k]`. -/
public theorem VCSCColumn.blockIndices_length {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α)
    (k : ℕ) (hk : k < col.values.length) :
    (col.blockIndices k hk).length = col.counts[k]'(by have := col.counts_length; omega) := by
  unfold VCSCColumn.blockIndices
  rw [List.length_take, List.length_drop, col.indices_length]
  have hk' : k < col.counts.length := by rw [col.counts_length]; exact hk
  have hle : (col.counts.take k).sum + col.counts[k]'hk' ≤ col.counts.sum := by
    rw [← list_take_succ_sum col.counts hk']
    have htake : (col.counts.take (k + 1)).sum ≤ (col.counts.take col.counts.length).sum :=
      list_sum_take_mono col.counts (Nat.succ_le_of_lt hk')
    simpa [List.take_length] using htake
  omega

/-- The `k`-th value block of `col` is nonempty (`0 < counts[k]`). -/
public theorem VCSCColumn.blockIndices_ne_nil {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α)
    (k : ℕ) (hk : k < col.values.length) :
    col.blockIndices k hk ≠ [] := by
  intro h
  have hlen := col.blockIndices_length k hk
  rw [h, List.length_nil] at hlen
  have hk' : k < col.counts.length := by rw [col.counts_length]; exact hk
  have hpos := col.counts_pos (col.counts[k]'hk') (List.getElem_mem hk')
  omega

/-- Two `VCSCColumn`s with identical `counts` and `indices` have identical row-index blocks. -/
public theorem VCSCColumn.blockIndices_eq_of_counts_indices {m : ℕ} {α : Type*} [Zero α]
    (col₁ col₂ : VCSCColumn m α) (hc : col₁.counts = col₂.counts)
    (hi : col₁.indices = col₂.indices) (k : ℕ)
    (hk₁ : k < col₁.values.length) (hk₂ : k < col₂.values.length) :
    col₁.blockIndices k hk₁ = col₂.blockIndices k hk₂ := by
  unfold VCSCColumn.blockIndices
  simp [hc, hi]

/-- The `k`-th value block of `col` is strictly increasing. -/
public theorem VCSCColumn.blockIndices_pairwise {m : ℕ} {α : Type*} [Zero α]
    (col : VCSCColumn m α) (k : ℕ) (hk : k < col.values.length) :
    (col.blockIndices k hk).Pairwise (· < ·) :=
  col.blocks_sorted k hk

private theorem flatMap_finRange_blocks {m : ℕ} :
    ∀ (n : ℕ) (cs : List ℕ) (idxs : List (Fin m))
      (hcl : cs.length = n), idxs.length = cs.sum →
      (List.finRange n).flatMap (fun k ↦
        (idxs.drop (cs.take k.val).sum).take (cs[k.val]'(by omega))) = idxs
  | 0, [], idxs, _, hil => by
      simp only [List.sum_nil] at hil
      cases idxs with
      | nil => rfl
      | cons _ _ => simp at hil
  | 0, _ :: _, _, hcl, _ => by simp at hcl
  | _ + 1, [], _, hcl, _ => by simp at hcl
  | n + 1, c :: cs, idxs, hcl, hil => by
      have hcl' : cs.length = n := by simpa using hcl
      have hil' : (idxs.drop c).length = cs.sum := by
        simp only [List.length_drop, List.sum_cons] at hil ⊢
        omega
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp only [Fin.val_zero, List.take_zero, List.sum_nil, List.drop_zero,
        List.getElem_cons_zero]
      have hstep : (fun k : Fin n ↦
          (idxs.drop ((c :: cs).take (Fin.succ k).val).sum).take
            ((c :: cs)[(Fin.succ k).val]'(by omega))) =
          (fun k : Fin n ↦
            ((idxs.drop c).drop (cs.take k.val).sum).take
              (cs[k.val]'(by omega))) := by
        funext k
        simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons,
          List.getElem_cons_succ, List.drop_drop]
      change idxs.take c ++ (List.finRange n).flatMap (fun k : Fin n ↦
          (idxs.drop ((c :: cs).take (Fin.succ k).val).sum).take
            ((c :: cs)[(Fin.succ k).val]'(by omega))) = idxs
      rw [hstep, flatMap_finRange_blocks n cs (idxs.drop c) hcl' hil', List.take_append_drop]

/-- Concatenating all value blocks of `col` in order recovers `col.indices`. -/
public theorem VCSCColumn.flatMap_blockIndices {m : ℕ} {α : Type*} [Zero α]
    (col : VCSCColumn m α) :
    (List.finRange col.values.length).flatMap (fun k ↦ col.blockIndices k.val k.isLt) =
      col.indices :=
  flatMap_finRange_blocks col.values.length col.counts col.indices
    col.counts_length col.indices_length

/-- Flat `(row, value)` entry list of a `VCSCColumn`. -/
public def VCSCColumn.pairs {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α) :
    List (Fin m × α) :=
  expandVCSCBlocks col.values col.counts col.indices

/-- Membership characterization for `col.pairs` via `col.blockIndices`. -/
public theorem VCSCColumn.mem_pairs_iff {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α)
    {r : Fin m} {v : α} :
    (r, v) ∈ col.pairs ↔
      ∃ (k : ℕ) (hk : k < col.values.length),
        col.values[k]'hk = v ∧ r ∈ col.blockIndices k hk :=
  mem_expandVCSCBlocks_iff col.counts_length col.indices_length

/-- Projecting the row coordinates of `col.pairs` recovers `col.indices`. -/
public theorem VCSCColumn.pairs_map_fst {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α) :
    col.pairs.map Prod.fst = col.indices :=
  expandVCSCBlocks_map_fst col.values col.counts col.indices col.counts_length col.indices_length

/-- Row indices in `col.pairs` are duplicate-free. -/
public theorem VCSCColumn.pairs_fst_nodup {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α) :
    (col.pairs.map Prod.fst).Nodup := by
  rw [col.pairs_map_fst]
  exact col.indices_nodup

/-- Length of `col.pairs` equals `col.indices.length`. -/
public theorem VCSCColumn.pairs_length {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α) :
    col.pairs.length = col.indices.length := by
  rw [← List.length_map (f := Prod.fst), col.pairs_map_fst]

/-- Every value in `col.pairs` is nonzero. -/
public theorem VCSCColumn.pairs_val_ne_zero {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α)
    {p : Fin m × α} (hp : p ∈ col.pairs) : p.2 ≠ 0 := by
  cases p with
  | mk r v =>
    rcases (mem_expandVCSCBlocks_iff col.counts_length col.indices_length).mp hp with
      ⟨k, hk, hvk, -⟩
    rw [← hvk]
    exact col.values_nonzero _ (List.getElem_mem hk)

/-- Decodes a `VCSCColumn` into a column vector `Fin m → α`. -/
public def VCSCColumn.toCol {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α) (i : Fin m) : α :=
  (col.pairs.find? (fun p ↦ decide (p.1 = i))).elim 0 Prod.snd

/-- Decodes a `VCSCMatrix` into its dense `Matrix (Fin m) (Fin n) α`. -/
public def VCSCMatrix.toMatrix {m n : ℕ} {α : Type*} [Zero α] (M : VCSCMatrix m n α) :
    Matrix (Fin m) (Fin n) α :=
  Matrix.of (fun i j ↦ (M.cols j).toCol i)

/-- Pointwise evaluation of `VCSCMatrix.toMatrix`. -/
public theorem VCSCMatrix.toMatrix_apply {m n : ℕ} {α : Type*} [Zero α] (M : VCSCMatrix m n α)
    (i : Fin m) (j : Fin n) :
    M.toMatrix i j = (M.cols j).toCol i := by rfl

/-- Entry characterization for `VCSCColumn.toCol`. -/
public theorem VCSCColumn.toCol_eq_iff_mem {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α)
    {i : Fin m} {v : α} (hv : v ≠ 0) :
    col.toCol i = v ↔ (i, v) ∈ col.pairs := by
  unfold VCSCColumn.toCol
  exact lookup_pair_eq_iff_mem col.pairs_fst_nodup (b := i) hv

/-- Entry characterization for `VCSCMatrix.toMatrix`. -/
public theorem VCSCMatrix.toMatrix_eq_iff_mem {m n : ℕ} {α : Type*} [Zero α]
    (M : VCSCMatrix m n α) {i : Fin m} {j : Fin n} {v : α} (hv : v ≠ 0) :
    M.toMatrix i j = v ↔ (i, v) ∈ (M.cols j).pairs :=
  (M.cols j).toCol_eq_iff_mem hv

/-- The `k`-th value block of `M.cols j` has cardinality equal to `colValRows M.toMatrix j v`. -/
public theorem VCSCMatrix.blockIndices_length_eq_colValRows {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (M : VCSCMatrix m n α) (j : Fin n) (k : ℕ) (hk : k < (M.cols j).values.length) :
    ((M.cols j).blockIndices k hk).length =
      (colValRows M.toMatrix j ((M.cols j).values[k]'hk)).card := by
  have hnodup : ((M.cols j).blockIndices k hk).Nodup :=
    ((M.cols j).blocks_sorted k hk).imp (fun h ↦ ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  have hv : (M.cols j).values[k]'hk ≠ 0 :=
    (M.cols j).values_nonzero _ (List.getElem_mem hk)
  simp only [List.mem_toFinset, mem_colValRows, M.toMatrix_eq_iff_mem hv]
  constructor
  · intro hi
    refine ⟨?_, hv⟩
    exact (mem_expandVCSCBlocks_iff (M.cols j).counts_length (M.cols j).indices_length).mpr
      ⟨k, hk, rfl, hi⟩
  · rintro ⟨hmem, -⟩
    rcases (mem_expandVCSCBlocks_iff (M.cols j).counts_length (M.cols j).indices_length).mp hmem
      with ⟨k', hk', hvk', hi'⟩
    have hkk : k' = k := (List.Nodup.getElem_inj_iff (M.cols j).values_nodup).mp hvk'
    subst hkk
    exact hi'

/-- The number of unique values stored in column `j` of a `VCSCMatrix` equals `colNUniq`. -/
public theorem VCSCMatrix.col_values_length_eq_colNUniq {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (M : VCSCMatrix m n α) (j : Fin n) :
    (M.cols j).values.length = colNUniq M.toMatrix j := by
  rw [← List.toFinset_card_of_nodup (M.cols j).values_nodup]
  unfold colNUniq
  congr 1
  ext v
  simp only [List.mem_toFinset, mem_colUniqueVals]
  constructor
  · intro hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    have hne_nil := (M.cols j).blockIndices_ne_nil k hk
    rcases List.exists_mem_of_ne_nil _ hne_nil with ⟨i, hi⟩
    have hnz : (M.cols j).values[k]'hk ≠ 0 := (M.cols j).values_nonzero _ (List.getElem_mem hk)
    have hpair : (i, (M.cols j).values[k]'hk) ∈ (M.cols j).pairs :=
      (mem_expandVCSCBlocks_iff (M.cols j).counts_length (M.cols j).indices_length).mpr
        ⟨k, hk, rfl, hi⟩
    exact ⟨i, (M.toMatrix_eq_iff_mem hnz).mpr hpair, hnz⟩
  · rintro ⟨i, hi, hnz⟩
    have hpair := (M.toMatrix_eq_iff_mem hnz).mp hi
    rcases (mem_expandVCSCBlocks_iff (M.cols j).counts_length (M.cols j).indices_length).mp hpair
      with ⟨k, hk, rfl, -⟩
    exact List.getElem_mem hk

/-- The number of row indices stored in column `j` of a `VCSCMatrix` equals `colNnz`. -/
public theorem VCSCMatrix.col_indices_length_eq_colNnz {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (M : VCSCMatrix m n α) (j : Fin n) :
    (M.cols j).indices.length = colNnz M.toMatrix j := by
  rw [← List.toFinset_card_of_nodup (M.cols j).indices_nodup]
  unfold colNnz
  congr 1
  ext i
  simp only [List.mem_toFinset, mem_colSupport]
  constructor
  · intro hi
    rw [← (M.cols j).pairs_map_fst, List.mem_map] at hi
    rcases hi with ⟨⟨r, v⟩, hpair, rfl⟩
    have hv := (M.cols j).pairs_val_ne_zero hpair
    rw [(M.toMatrix_eq_iff_mem hv).mpr hpair]
    exact hv
  · intro hne
    have hpair := (M.toMatrix_eq_iff_mem hne).mp rfl
    rw [← (M.cols j).pairs_map_fst]
    exact List.mem_map.mpr ⟨(i, M.toMatrix i j), hpair, rfl⟩

/-- Byte size of a single `VCSCColumn` (`eq:vcscmem`, `main.tex:222-227`). -/
public def VCSCColumn.byteSize {m : ℕ} {α : Type*} [Zero α] (valSize idxSize : ℕ)
    (col : VCSCColumn m α) : ℕ :=
  valSize * col.values.length + idxSize * col.counts.length +
    idxSize * col.indices.length + idxSize

/-- Formula for `VCSCColumn.byteSize`. -/
public theorem VCSCColumn.byteSize_eq {m : ℕ} {α : Type*} [Zero α] (valSize idxSize : ℕ)
    (col : VCSCColumn m α) :
    col.byteSize valSize idxSize =
      valSize * col.values.length + idxSize * col.counts.length +
        idxSize * col.indices.length + idxSize := by rfl

/-- Total byte size of a `VCSCMatrix` (`eq:vcscmem`, `main.tex:222-227`). -/
public def VCSCMatrix.byteSize {m n : ℕ} {α : Type*} [Zero α] (valSize idxSize : ℕ)
    (M : VCSCMatrix m n α) : ℕ :=
  ∑ j : Fin n, (M.cols j).byteSize valSize idxSize

/-- Formula for `VCSCMatrix.byteSize` as a sum over columns. -/
public theorem VCSCMatrix.byteSize_eq_sum {m n : ℕ} {α : Type*} [Zero α] (valSize idxSize : ℕ)
    (M : VCSCMatrix m n α) :
    M.byteSize valSize idxSize = ∑ j : Fin n, (M.cols j).byteSize valSize idxSize := by rfl

/-- **Equation (2) (`eq:vcscmem`, `main.tex:222-227`)**: the byte size of any valid `VCSCMatrix`
equals `∑_i (valSize * nUniq_i + idxSize * nUniq_i + idxSize * nnz_i + idxSize)`. -/
public theorem VCSCMatrix.byteSize_eq_formula {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize idxSize : ℕ) (M : VCSCMatrix m n α) :
    M.byteSize valSize idxSize =
      ∑ j : Fin n,
        (valSize * colNUniq M.toMatrix j + idxSize * colNUniq M.toMatrix j +
          idxSize * colNnz M.toMatrix j + idxSize) := by
  unfold VCSCMatrix.byteSize VCSCColumn.byteSize
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [(M.cols j).counts_length, M.col_values_length_eq_colNUniq j, M.col_indices_length_eq_colNnz j]

/-- Constructs a `VCSCColumn` from a column vector `f : Fin m → α`. -/
public def VCSCColumn.ofCol {m : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (f : Fin m → α) : VCSCColumn m α :=
  let vals : List α :=
    ((List.finRange m).filterMap (fun i ↦ if f i = 0 then none else some (f i))).dedup
  let rowsOf : α → List (Fin m) := fun v ↦ (List.finRange m).filter (fun i ↦ decide (f i = v))
  { values := vals
    counts := vals.map (fun v ↦ (rowsOf v).length)
    indices := vals.flatMap rowsOf
    values_nodup := List.nodup_dedup _
    values_nonzero := by
      intro v hv
      rw [List.mem_dedup, List.mem_filterMap] at hv
      rcases hv with ⟨i, -, hi⟩
      split_ifs at hi with h0
      simp only [Option.some.injEq] at hi
      rwa [← hi]
    counts_length := by simp
    counts_pos := by
      intro c hc
      rw [List.mem_map] at hc
      rcases hc with ⟨v, hv, rfl⟩
      rw [List.mem_dedup, List.mem_filterMap] at hv
      rcases hv with ⟨i, -, hi⟩
      split_ifs at hi with h0
      simp only [Option.some.injEq] at hi
      have hi_mem : i ∈ rowsOf v := by
        simp [rowsOf, hi]
      exact List.length_pos_of_mem hi_mem
    indices_length := by
      rw [List.length_flatMap]
    indices_nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro v _
        exact (List.nodup_finRange m).filter _
      · refine (List.nodup_dedup _).imp_of_mem (fun {v₁ v₂} _ _ hne ↦ ?_)
        intro i hi₁ hi₂
        simp only [rowsOf, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
          true_and] at hi₁ hi₂
        exact hne (hi₁.symm.trans hi₂)
    blocks_sorted := by
      intro k hk
      have hget : (vals.map (fun v ↦ (rowsOf v).length))[k]'(by simpa using hk) =
          (rowsOf (vals[k]'hk)).length := by simp
      rw [hget]
      rw [flatMap_drop_take vals rowsOf hk]
      exact nodup_finRange_filter m _ }

private theorem ofCol_block {m : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (f : Fin m → α) (k : ℕ) (hk : k < (VCSCColumn.ofCol f).values.length) :
    ((VCSCColumn.ofCol f).indices.drop ((VCSCColumn.ofCol f).counts.take k).sum).take
      ((VCSCColumn.ofCol f).counts[k]'(by have := (VCSCColumn.ofCol f).counts_length; omega)) =
      (List.finRange m).filter (fun i ↦ decide (f i = (VCSCColumn.ofCol f).values[k]'hk)) := by
  let vals : List α :=
    ((List.finRange m).filterMap (fun i ↦ if f i = 0 then none else some (f i))).dedup
  let rowsOf : α → List (Fin m) := fun v ↦ (List.finRange m).filter (fun i ↦ decide (f i = v))
  have hk' : k < vals.length := hk
  change ((vals.flatMap rowsOf).drop ((vals.map (fun v ↦ (rowsOf v).length)).take k).sum).take
    ((vals.map (fun v ↦ (rowsOf v).length))[k]'(by simpa using hk')) = rowsOf (vals[k]'hk')
  have hget : (vals.map (fun v ↦ (rowsOf v).length))[k]'(by simpa using hk') =
      (rowsOf (vals[k]'hk')).length := by simp
  rw [hget]
  exact flatMap_drop_take vals rowsOf hk'

/-- Lossless round-trip on a single column: `(VCSCColumn.ofCol f).toCol = f`. -/
public theorem VCSCColumn.toCol_ofCol {m : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (f : Fin m → α) :
    (VCSCColumn.ofCol f).toCol = f := by
  funext i
  by_cases h0 : f i = 0
  · rw [h0]
    by_contra hne
    have hpair := ((VCSCColumn.ofCol f).toCol_eq_iff_mem hne).mp rfl
    rcases (mem_expandVCSCBlocks_iff (VCSCColumn.ofCol f).counts_length
        (VCSCColumn.ofCol f).indices_length).mp hpair with ⟨k, hk, hvk, hi⟩
    rw [ofCol_block f k hk] at hi
    simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hi
    exact hne (hvk.symm.trans (hi.symm.trans h0))
  · refine ((VCSCColumn.ofCol f).toCol_eq_iff_mem h0).mpr ?_
    have hv_mem : f i ∈ (VCSCColumn.ofCol f).values := by
      dsimp only [VCSCColumn.ofCol]
      rw [List.mem_dedup, List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, by simp [h0]⟩
    rcases List.mem_iff_getElem.mp hv_mem with ⟨k, hk, hvk⟩
    refine (mem_expandVCSCBlocks_iff (VCSCColumn.ofCol f).counts_length
      (VCSCColumn.ofCol f).indices_length).mpr ⟨k, hk, hvk, ?_⟩
    rw [ofCol_block f k hk, hvk]
    simp

/-- Constructs a `VCSCMatrix` from a dense matrix `A`. -/
public def VCSCMatrix.ofMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : VCSCMatrix m n α where
  cols j := VCSCColumn.ofCol (fun i ↦ A i j)

/-- Lossless round-trip: `VCSCMatrix.toMatrix (VCSCMatrix.ofMatrix A) = A`. -/
public theorem VCSCMatrix.toMatrix_ofMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) :
    (VCSCMatrix.ofMatrix A).toMatrix = A := by
  ext i j
  exact congrFun (VCSCColumn.toCol_ofCol (fun r ↦ A r j)) i

/-- Constructs a `VCSCMatrix` from a `COOMatrix` (`main.tex:499`). -/
public def VCSCMatrix.ofCOO {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : COOMatrix m n α) : VCSCMatrix m n α :=
  VCSCMatrix.ofMatrix C.toMatrix

/-- Lossless conversion from COO to VCSC. -/
public theorem VCSCMatrix.toMatrix_ofCOO {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : COOMatrix m n α) :
    (VCSCMatrix.ofCOO C).toMatrix = C.toMatrix :=
  VCSCMatrix.toMatrix_ofMatrix C.toMatrix

/-- Constructs a `VCSCMatrix` from a `CSCMatrix`. -/
public def VCSCMatrix.ofCSC {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : CSCMatrix m n α) : VCSCMatrix m n α :=
  VCSCMatrix.ofMatrix M.toMatrix

/-- Lossless conversion from CSC to VCSC. -/
public theorem VCSCMatrix.toMatrix_ofCSC {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : CSCMatrix m n α) :
    (VCSCMatrix.ofCSC M).toMatrix = M.toMatrix :=
  VCSCMatrix.toMatrix_ofMatrix M.toMatrix

end Papers.arxiv_2309_04355

end
