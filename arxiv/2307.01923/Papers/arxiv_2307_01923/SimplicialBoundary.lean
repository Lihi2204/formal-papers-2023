module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape.Diagram
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# Simplicial Boundary Matrices, Binary Low Index, and Standard Reduction

This module formalizes filtered abstract simplicial complexes, the `ZMod 2` simplicial boundary
matrix with leading empty-simplex index, binary vectors and the `low` pivot index (both partial
`Option` and total `n - 1`-extended on the zero vector), standard column reduction, persistence
diagrams on `AlgebraicTopology.PersistenceDiagram`, and the concrete four-vertex square filtration
witness. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_01923

open AlgebraicTopology PaperLib.AlgebraicTopology

/-! ### Filtered simplicial complex ordering and boundary matrix -/

section FilteredComplex

/-- A total filtration ordering of the nonempty faces of `K` together with the empty simplex at
index zero, respecting strict face inclusion and strictly increasing filtration weights. -/
structure FilteredSimplexOrdering (V : Type*) [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) where
  /-- Filtration weight assigned to each simplex. -/
  weight : Finset V → ℝ
  /-- Faces receive weights no larger than their cofaces on `K`. -/
  faceMonotone : K.IsFaceMonotone weight
  /-- Positivity of the matrix dimension, accounting for the leading empty simplex. -/
  nPos : 0 < n
  /-- Indexing of the empty simplex at `0` and all faces of `K` at positive indices. -/
  simplex : Fin n → Finset V
  /-- Index `0` corresponds to the empty simplex. -/
  simplex_zero : simplex ⟨0, nPos⟩ = ∅
  /-- Every positive index maps to a face in `K`. -/
  simplex_mem : ∀ i : Fin n, i.val ≠ 0 → simplex i ∈ K
  /-- Distinct indices correspond to distinct simplices. -/
  simplex_inj : Function.Injective simplex
  /-- Every face of `K` appears at some index. -/
  simplex_surj : ∀ σ ∈ K, ∃ i : Fin n, simplex i = σ
  /-- Strictly smaller filtration weight on faces of `K` forces strictly earlier index. -/
  weight_mono : ∀ {i j : Fin n}, i.val ≠ 0 → j.val ≠ 0 →
    weight (simplex i) < weight (simplex j) → i < j
  /-- Strict face inclusion forces strictly earlier index. -/
  face_lt : ∀ {i j : Fin n}, simplex i ⊂ simplex j → i < j

namespace FilteredSimplexOrdering

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- The dimension `n` of a `FilteredSimplexOrdering` is nonzero. -/
theorem n_ne_zero (F : FilteredSimplexOrdering V K n) : n ≠ 0 := F.nPos.ne'

/-- A simplex in `F` is empty if and only if its index is `0`. -/
theorem simplex_eq_empty_iff (F : FilteredSimplexOrdering V K n) (i : Fin n) :
    F.simplex i = ∅ ↔ i = ⟨0, F.nPos⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ F.simplex_zero⟩
  by_contra hne
  have hne' : (F.simplex i).Nonempty :=
    (K.isRelLowerSet_faces (F.simplex_mem i fun hv ↦ hne (Fin.ext hv))).1
  rw [h] at hne'
  exact Finset.not_nonempty_empty hne'

/-- Any simplex in `F` of positive cardinality belongs to `K`. -/
theorem simplex_mem_of_card_pos (F : FilteredSimplexOrdering V K n) (i : Fin n)
    (hc : 0 < (F.simplex i).card) : F.simplex i ∈ K := by
  refine F.simplex_mem i fun hv ↦ ?_
  have hi : i = ⟨0, F.nPos⟩ := Fin.ext hv
  rw [hi, F.simplex_zero, Finset.card_empty] at hc
  exact Nat.lt_irrefl 0 hc

end FilteredSimplexOrdering

/-- Binary boundary matrix over `ZMod 2` of a filtered simplicial ordering `F`, where row `0` and
column `0` index the empty simplex so that vertices have boundary `∅`. -/
def boundaryMatrix {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    if F.simplex i ⊂ F.simplex j ∧ (F.simplex i).card + 1 = (F.simplex j).card then 1 else 0

/-- Definitional unfolding of `boundaryMatrix`. -/
theorem boundaryMatrix_def {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {n : ℕ} (F : FilteredSimplexOrdering V K n) :
    boundaryMatrix F = Matrix.of fun i j ↦
      if F.simplex i ⊂ F.simplex j ∧ (F.simplex i).card + 1 = (F.simplex j).card
      then (1 : ZMod 2) else 0 := by rfl

/-- Entry evaluation of `boundaryMatrix`. -/
@[simp] theorem boundaryMatrix_apply {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (i j : Fin n) :
    boundaryMatrix F i j =
      if F.simplex i ⊂ F.simplex j ∧ (F.simplex i).card + 1 = (F.simplex j).card
      then 1 else 0 := by rfl

/-- Column `0` (corresponding to `∅`) of `boundaryMatrix F` is zero. -/
theorem boundaryMatrix_col_zero {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (i : Fin n) :
    boundaryMatrix F i ⟨0, F.nPos⟩ = 0 := by simp [F.simplex_zero]

/-- Any vertex column of `boundaryMatrix F` has `1` solely in row `0`. -/
theorem boundaryMatrix_vertex_col {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) {j : Fin n} (hj : (F.simplex j).card = 1) (i : Fin n) :
    boundaryMatrix F i j = if i = ⟨0, F.nPos⟩ then 1 else 0 := by
  rw [boundaryMatrix_apply]
  by_cases hi : i = ⟨0, F.nPos⟩
  · subst hi
    have hsub : ∅ ⊂ F.simplex j :=
      Finset.empty_ssubset.mpr (Finset.card_pos.mp (hj ▸ Nat.zero_lt_one))
    simp [F.simplex_zero, hj, hsub]
  · have hc : (F.simplex i).card ≠ 0 := by
      rw [ne_eq, Finset.card_eq_zero]; exact mt (F.simplex_eq_empty_iff i).mp hi
    simp [hi, hj, hc]

/-- Bridge connecting `boundaryMatrix F` to `PreAbstractSimplicialComplex.zmodTwoBoundaryCell` on
matching simplices `τ : K.Simplex k` and `σ : K.Simplex (k + 1)`. -/
theorem boundaryMatrix_eq_zmodTwoBoundaryCell {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) {k : ℕ} {i j : Fin n}
    (τ : K.Simplex k) (σ : K.Simplex (k + 1))
    (hτ : F.simplex i = τ.1) (hσ : F.simplex j = σ.1) :
    boundaryMatrix F i j = K.zmodTwoBoundaryCell σ τ := by
  rw [boundaryMatrix_apply, hτ, hσ]
  by_cases hsub : τ.1 ⊆ σ.1
  · have hssub : τ.1 ⊂ σ.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
      have hcard := congrArg Finset.card heq; rw [τ.card_eq, σ.card_eq] at hcard; omega⟩
    have hcard : τ.1.card + 1 = σ.1.card := by rw [τ.card_eq, σ.card_eq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hssub, hcard⟩ h,
      K.zmodTwoBoundaryCell_apply_of_subset hsub]
  · have hnot : ¬ (τ.1 ⊂ σ.1 ∧ τ.1.card + 1 = σ.1.card) := fun ⟨h, _⟩ ↦ hsub h.subset
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      K.zmodTwoBoundaryCell_apply_of_not_subset hsub]

/-- Card-indexed variant of `boundaryMatrix_eq_zmodTwoBoundaryCell`. -/
theorem boundaryMatrix_eq_zmodTwoBoundaryCell_of_card {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) {k : ℕ} {i j : Fin n}
    (hi : (F.simplex i).card = k + 1) (hj : (F.simplex j).card = k + 2) :
    boundaryMatrix F i j =
      K.zmodTwoBoundaryCell
        ⟨F.simplex j, F.simplex_mem_of_card_pos j (by omega), hj⟩
        ⟨F.simplex i, F.simplex_mem_of_card_pos i (by omega), hi⟩ :=
  boundaryMatrix_eq_zmodTwoBoundaryCell F _ _ rfl rfl

/-- Every nonzero entry of `boundaryMatrix F` lies strictly above the main diagonal. -/
theorem boundaryMatrix_strictlyUpper {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) {i j : Fin n} (h : boundaryMatrix F i j = 1) :
    i < j := by
  rw [boundaryMatrix_apply] at h
  by_contra hle
  have hcond : F.simplex i ⊂ F.simplex j ∧ (F.simplex i).card + 1 = (F.simplex j).card := by
    by_contra hc; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hc] at h; exact zero_ne_one h
  exact hle (F.face_lt hcond.1)

/-- Entries of `boundaryMatrix F` on or below the diagonal are zero. -/
theorem boundaryMatrix_eq_zero_of_le {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) {i j : Fin n} (hle : j ≤ i) :
    boundaryMatrix F i j = 0 := by
  rw [boundaryMatrix_apply]
  exact ite_eq_right_iff.mpr fun ⟨hsub, _⟩ ↦ absurd (F.face_lt hsub) (not_lt_of_ge hle)

/-- The last row of `boundaryMatrix F` is identically zero (for dimension `m + 1`). -/
theorem boundaryMatrix_last_row {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {m : ℕ}
    (F : FilteredSimplexOrdering V K (m + 1)) (j : Fin (m + 1)) :
    boundaryMatrix F (Fin.last m) j = 0 :=
  boundaryMatrix_eq_zero_of_le F (Fin.le_last j)

/-- The last row of `boundaryMatrix F` is identically zero for any `n` with `F.nPos`. -/
theorem boundaryMatrix_last_row_eq_zero {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (j : Fin n) :
    boundaryMatrix F ⟨n - 1, Nat.sub_lt F.nPos Nat.zero_lt_one⟩ j = 0 :=
  boundaryMatrix_eq_zero_of_le F (Nat.le_sub_one_of_lt j.isLt)

end FilteredComplex

/-! ### Binary vectors and `low` pivot index -/

section BinaryLow

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · left; exact (ZMod.natCast_zmod_val x).symm.trans (by rw [h]; rfl)
  · right; exact (ZMod.natCast_zmod_val x).symm.trans (by rw [h]; rfl)

/-- Column vector `i ↦ M i j` of a square matrix. -/
def colVec {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α) (j : Fin n) : Fin n → α :=
  fun i ↦ M i j

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α) (j : Fin n) :
    colVec M j = fun i ↦ M i j := by rfl

/-- Entry evaluation of `colVec`. -/
@[simp] theorem colVec_apply {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α)
    (j i : Fin n) : colVec M j i = M i j := by rfl

/-- `colVec M j` coincides with `M.col j`. -/
theorem colVec_eq_col {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α) (j : Fin n) :
    colVec M j = M.col j := by rfl

/-- Canonical embedding of a binary vector over `ZMod 2` into `Fin n → ℝ` with entries `0` or
`1`. -/
def zmodTwoToRealVec {n : ℕ} (v : Fin n → ZMod 2) : Fin n → ℝ :=
  fun i ↦ ((v i).val : ℝ)

/-- Definitional unfolding of `zmodTwoToRealVec`. -/
theorem zmodTwoToRealVec_def {n : ℕ} (v : Fin n → ZMod 2) :
    zmodTwoToRealVec v = fun i ↦ ((v i).val : ℝ) := by rfl

/-- Entry evaluation of `zmodTwoToRealVec`. -/
@[simp] theorem zmodTwoToRealVec_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    zmodTwoToRealVec v i = ((v i).val : ℝ) := by rfl

private lemma zmodTwo_val_zero : ((0 : ZMod 2).val : ℝ) = 0 := by norm_num
private lemma zmodTwo_val_one : ((1 : ZMod 2).val : ℝ) = 1 := by
  have h : (1 : ZMod 2).val = 1 := rfl; rw [h]; norm_num

/-- An entry of `zmodTwoToRealVec v` vanishes iff the original `ZMod 2` entry vanishes. -/
theorem zmodTwoToRealVec_eq_zero_iff {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    zmodTwoToRealVec v i = 0 ↔ v i = 0 := by
  rw [zmodTwoToRealVec_apply]
  rcases zmodTwo_eq_zero_or_one (v i) with h | h <;> rw [h]
  · rw [zmodTwo_val_zero]; exact iff_of_true rfl rfl
  · rw [zmodTwo_val_one]; norm_num

/-- An entry of `zmodTwoToRealVec v` equals `1` iff the original `ZMod 2` entry equals `1`. -/
theorem zmodTwoToRealVec_eq_one_iff {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    zmodTwoToRealVec v i = 1 ↔ v i = 1 := by
  rw [zmodTwoToRealVec_apply]
  rcases zmodTwo_eq_zero_or_one (v i) with h | h <;> rw [h]
  · rw [zmodTwo_val_zero]; norm_num
  · rw [zmodTwo_val_one]; exact iff_of_true rfl rfl

/-- `zmodTwoToRealVec` is injective. -/
theorem zmodTwoToRealVec_injective {n : ℕ} :
    Function.Injective (zmodTwoToRealVec (n := n)) := by
  intro u v huv; ext i
  have hi := congrFun huv i; rw [zmodTwoToRealVec_apply, zmodTwoToRealVec_apply] at hi
  rcases zmodTwo_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmodTwo_eq_zero_or_one (v i) with hv | hv <;> rw [hu, hv] at hi ⊢ <;>
    simp only [zmodTwo_val_zero, zmodTwo_val_one] at hi <;> norm_num at hi

/-- Predicate asserting that every coordinate of a real vector belongs to `{0, 1}`. -/
def IsBinaryVec {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, v i = 0 ∨ v i = 1

/-- Definitional unfolding of `IsBinaryVec`. -/
theorem isBinaryVec_def {n : ℕ} (v : Fin n → ℝ) :
    IsBinaryVec v ↔ ∀ i : Fin n, v i = 0 ∨ v i = 1 := by rfl

/-- Characterization of `IsBinaryVec`. -/
@[simp] theorem isBinaryVec_iff {n : ℕ} (v : Fin n → ℝ) :
    IsBinaryVec v ↔ ∀ i : Fin n, v i = 0 ∨ v i = 1 := by rfl

/-- Every vector in the image of `zmodTwoToRealVec` is binary. -/
theorem isBinaryVec_zmodTwoToRealVec {n : ℕ} (v : Fin n → ZMod 2) :
    IsBinaryVec (zmodTwoToRealVec v) := fun i ↦ by
  rw [zmodTwoToRealVec_apply]
  rcases zmodTwo_eq_zero_or_one (v i) with h | h
  · left; rw [h, zmodTwo_val_zero]
  · right; rw [h, zmodTwo_val_one]

/-- Partial lowest-index function on `ZMod 2` vectors: returns `some k` for the largest index
`k` with `v k = 1`, and `none` when `v = 0`. -/
def lowOption {n : ℕ} (v : Fin n → ZMod 2) : Option (Fin n) :=
  if hs : (Finset.univ.filter fun i ↦ v i = 1).Nonempty then
    some ((Finset.univ.filter fun i ↦ v i = 1).max' hs)
  else none

/-- Definitional unfolding of `lowOption`. -/
theorem lowOption_def {n : ℕ} (v : Fin n → ZMod 2) :
    lowOption v =
      if hs : (Finset.univ.filter fun i ↦ v i = 1).Nonempty then
        some ((Finset.univ.filter fun i ↦ v i = 1).max' hs)
      else none := by rfl

/-- `lowOption v = none` holds if and only if `v = 0`. -/
theorem lowOption_eq_none_iff {n : ℕ} (v : Fin n → ZMod 2) :
    lowOption v = none ↔ v = 0 := by
  rw [lowOption_def]
  constructor
  · intro h; ext i; by_contra hne
    have hv1 : v i = 1 := (zmodTwo_eq_zero_or_one (v i)).resolve_left hne
    have hs : (Finset.univ.filter fun j ↦ v j = 1).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv1⟩⟩
    split_ifs at h
  · rintro rfl; split_ifs with hs
    · obtain ⟨i, hi⟩ := hs; exact absurd (Finset.mem_filter.mp hi).2 zero_ne_one
    · rfl

/-- `lowOption 0 = none`. -/
@[simp] theorem lowOption_zero {n : ℕ} : lowOption (0 : Fin n → ZMod 2) = none :=
  (lowOption_eq_none_iff 0).mpr rfl

/-- Characterization of `lowOption v = some k`. -/
theorem lowOption_eq_some_iff {n : ℕ} (v : Fin n → ZMod 2) (k : Fin n) :
    lowOption v = some k ↔ v k = 1 ∧ ∀ j : Fin n, k < j → v j = 0 := by
  rw [lowOption_def]
  constructor
  · intro h; split_ifs at h with hs
    · have hmax : (Finset.univ.filter fun i : Fin n ↦ v i = 1).max' hs = k := Option.some.inj h
      have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2
      rw [hmax] at hm
      refine ⟨hm, fun j hkj ↦ ?_⟩
      by_contra hj
      have hj1 : v j = 1 := (zmodTwo_eq_zero_or_one (v j)).resolve_left hj
      exact absurd hkj (not_lt_of_ge (hmax ▸
        Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩)))
  · rintro ⟨hk, hgt⟩; split_ifs with hs
    · congr 1; apply le_antisymm
      · by_contra hnot
        have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2
        rw [hgt _ (lt_of_not_ge hnot)] at hm; exact zero_ne_one hm
      · exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    · exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩ hs

/-- Every nonzero `ZMod 2` vector has a `some` pivot in `lowOption`. -/
theorem lowOption_eq_some_of_ne_zero {n : ℕ} {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    ∃ k : Fin n, lowOption v = some k := by
  cases h : lowOption v with
  | none => exact absurd ((lowOption_eq_none_iff v).mp h) hv
  | some k => exact ⟨k, rfl⟩

/-- Adding two `ZMod 2` vectors with equal `lowOption` strictly decreases the pivot when the sum
is nonzero. -/
theorem lowOption_add_lt_of_eq {n : ℕ} {u v : Fin n → ZMod 2} {k l : Fin n}
    (hu : lowOption u = some k) (hv : lowOption v = some k)
    (huv : lowOption (u + v) = some l) : l < k := by
  obtain ⟨huk, hugt⟩ := (lowOption_eq_some_iff u k).mp hu
  obtain ⟨hvk, hvgt⟩ := (lowOption_eq_some_iff v k).mp hv
  obtain ⟨huvl, _⟩ := (lowOption_eq_some_iff (u + v) l).mp huv
  by_contra hnot
  rcases eq_or_lt_of_le (le_of_not_gt hnot) with rfl | hlt
  · simp only [Pi.add_apply, huk, hvk] at huvl
    have : (1 + 1 : ZMod 2) = 0 := by decide
    rw [this] at huvl; exact zero_ne_one huvl
  · simp only [Pi.add_apply, hugt l hlt, hvgt l hlt, add_zero] at huvl; exact zero_ne_one huvl

/-- Total `low` function on `ZMod 2` vectors, extending `lowOption` by assigning `n - 1` to the
zero vector. -/
def lowZMod {n : ℕ} [NeZero n] (v : Fin n → ZMod 2) : Fin n :=
  match lowOption v with
  | some k => k
  | none => ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩

/-- Definitional unfolding of `lowZMod`. -/
theorem lowZMod_def {n : ℕ} [NeZero n] (v : Fin n → ZMod 2) :
    lowZMod v = match lowOption v with
      | some k => k
      | none => ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ := by rfl

/-- When `v ≠ 0`, `lowOption v = some (lowZMod v)`. -/
theorem lowOption_eq_some_lowZMod {n : ℕ} [NeZero n] {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    lowOption v = some (lowZMod v) := by
  obtain ⟨k, hk⟩ := lowOption_eq_some_of_ne_zero hv; rw [lowZMod_def, hk]

/-- Characterization of `lowZMod v = k` via the unique highest `1` coordinate. -/
theorem lowZMod_eq_of_ne_zero {n : ℕ} [NeZero n] {v : Fin n → ZMod 2} {k : Fin n}
    (hk : v k = 1) (hgt : ∀ j : Fin n, k < j → v j = 0) : lowZMod v = k := by
  rw [lowZMod_def, (lowOption_eq_some_iff v k).mpr ⟨hk, hgt⟩]

/-- A nonzero vector `v` takes value `1` at `lowZMod v`. -/
theorem apply_lowZMod_eq_one {n : ℕ} [NeZero n] {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    v (lowZMod v) = 1 :=
  ((lowOption_eq_some_iff v (lowZMod v)).mp (lowOption_eq_some_lowZMod hv)).1

/-- All coordinates strictly above `lowZMod v` vanish when `v ≠ 0`. -/
theorem eq_zero_of_lowZMod_lt {n : ℕ} [NeZero n] {v : Fin n → ZMod 2} (hv : v ≠ 0)
    {k : Fin n} (hk : lowZMod v < k) : v k = 0 :=
  ((lowOption_eq_some_iff v (lowZMod v)).mp (lowOption_eq_some_lowZMod hv)).2 k hk

/-- `lowZMod 0` equals the last index `n - 1`. -/
theorem lowZMod_zero {n : ℕ} [NeZero n] :
    lowZMod (0 : Fin n → ZMod 2) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ := by
  rw [lowZMod_def, lowOption_zero]

/-- `lowZMod 0 = Fin.last m` for dimension `m + 1`. -/
@[simp] theorem lowZMod_zero_succ {m : ℕ} :
    lowZMod (0 : Fin (m + 1) → ZMod 2) = Fin.last m := by rw [lowZMod_zero]; rfl

/-- Natural-number value of `lowZMod 0` is `n - 1`. -/
@[simp] theorem val_lowZMod_zero {n : ℕ} [NeZero n] :
    (lowZMod (0 : Fin n → ZMod 2)).val = n - 1 := by rw [lowZMod_zero]

/-- Adding two nonzero vectors with equal `lowZMod` strictly lowers `lowZMod` whenever the sum is
nonzero. -/
theorem lowZMod_add_lt {n : ℕ} [NeZero n] {u v : Fin n → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (heq : lowZMod u = lowZMod v) (huv : u + v ≠ 0) :
    lowZMod (u + v) < lowZMod u :=
  lowOption_add_lt_of_eq (lowOption_eq_some_lowZMod hu)
    (heq ▸ lowOption_eq_some_lowZMod hv) (lowOption_eq_some_lowZMod huv)

/-- Any nonzero vector with vanishing final coordinate satisfies `lowZMod v < Fin.last m`. -/
theorem lowZMod_lt_last_of_last_eq_zero {m : ℕ} {v : Fin (m + 1) → ZMod 2}
    (hv : v ≠ 0) (hlast : v (Fin.last m) = 0) : lowZMod v < Fin.last m := by
  refine lt_of_le_of_ne (Fin.le_last _) fun heq ↦ ?_
  have hone := apply_lowZMod_eq_one hv; rw [heq, hlast] at hone; exact zero_ne_one hone

/-- Total `low` function on real vectors: largest index `i` with `v i = 1`, or `n - 1` if no
entry equals `1`. -/
noncomputable def lowReal {n : ℕ} [NeZero n] (v : Fin n → ℝ) : Fin n := by
  classical
  exact if hs : (Finset.univ.filter fun i ↦ v i = 1).Nonempty then
    (Finset.univ.filter fun i ↦ v i = 1).max' hs
  else ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩

/-- Definitional unfolding of `lowReal`. -/
theorem lowReal_def {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    lowReal v =
      if hs : (@Finset.filter (Fin n) (fun i ↦ v i = 1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).Nonempty then
        (@Finset.filter (Fin n) (fun i ↦ v i = 1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).max' hs
      else ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ := by
  classical
  rw [lowReal]

/-- Characterization of `lowReal v = k` when `k` is the largest index with `v k = 1`. -/
theorem lowReal_eq_of_eq_one {n : ℕ} [NeZero n] {v : Fin n → ℝ} {k : Fin n}
    (hk : v k = 1) (hgt : ∀ j : Fin n, k < j → v j ≠ 1) : lowReal v = k := by
  classical
  rw [lowReal_def]
  split_ifs with hs
  · apply le_antisymm
    · by_contra hnot
      exact hgt _ (lt_of_not_ge hnot) (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2
    · exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  · exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩ hs

/-- If some coordinate of `v` equals `1`, then `v (lowReal v) = 1`. -/
theorem lowReal_apply_eq_one {n : ℕ} [NeZero n] {v : Fin n → ℝ} (h : ∃ i : Fin n, v i = 1) :
    v (lowReal v) = 1 := by
  classical
  obtain ⟨i, hi⟩ := h; rw [lowReal_def]; split_ifs with hs
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2
  · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ hs

/-- No entry strictly above `lowReal v` equals `1`. -/
theorem ne_one_of_lowReal_lt {n : ℕ} [NeZero n] {v : Fin n → ℝ} {k : Fin n}
    (hk : lowReal v < k) : v k ≠ 1 := by
  classical
  rw [lowReal_def] at hk; split_ifs at hk with hs
  · intro hk1
    have hmem : k ∈ Finset.univ.filter fun j : Fin n ↦ v j = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1⟩
    exact absurd hk (not_lt_of_ge (Finset.le_max' _ k hmem))
  · exact absurd hk (not_lt_of_ge (Nat.le_sub_one_of_lt k.isLt))

/-- Compatibility of `lowReal` and `lowZMod` along `zmodTwoToRealVec`. -/
@[simp] theorem lowReal_zmodTwoToRealVec {n : ℕ} [NeZero n] (v : Fin n → ZMod 2) :
    lowReal (zmodTwoToRealVec v) = lowZMod v := by
  by_cases hv : v = 0
  · subst hv
    classical
    rw [lowReal_def, lowZMod_zero]; split_ifs with hs
    · obtain ⟨i, hi⟩ := hs
      exact absurd ((zmodTwoToRealVec_eq_one_iff 0 i).mp (Finset.mem_filter.mp hi).2) zero_ne_one
    · rfl
  · apply lowReal_eq_of_eq_one
    · exact (zmodTwoToRealVec_eq_one_iff v (lowZMod v)).mpr (apply_lowZMod_eq_one hv)
    · intro j hj h1
      have hj1 := (zmodTwoToRealVec_eq_one_iff v j).mp h1
      rw [eq_zero_of_lowZMod_lt hv hj] at hj1; exact zero_ne_one hj1

end BinaryLow

/-! ### Standard persistence reduction and persistence diagrams -/

section Reduction

private def lowMeasure {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  match lowOption v with | none => 0 | some k => k.val + 1

private lemma lowMeasure_add_lt {n : ℕ} {u v : Fin n → ZMod 2} {k : Fin n}
    (hu : lowOption u = some k) (hv : lowOption v = some k) :
    lowMeasure (u + v) < lowMeasure u := by
  simp only [lowMeasure, hu]
  cases huv : lowOption (u + v) with
  | none => exact Nat.succ_pos k.val
  | some l => exact Nat.succ_lt_succ (lowOption_add_lt_of_eq hu hv huv)

/-- Single-column reduction loop: repeatedly adds a preceding column `prev j₀` (`j₀ < j`)
sharing the same `lowOption` until either `col = 0` or no earlier column has the same pivot. -/
def reduceCol {n : ℕ} (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  if hsome : (lowOption col).isSome then
    let k := (lowOption col).get hsome
    let s := Finset.univ.filter fun j₀ ↦ j₀ < j ∧ lowOption (prev j₀) = some k
    if hs : s.Nonempty then reduceCol prev j (col + prev (s.min' hs)) else col
  else col
termination_by lowMeasure col
decreasing_by
  exact lowMeasure_add_lt (Option.some_get hsome).symm
    (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2.2

/-- Definitional unfolding of `reduceCol`. -/
theorem reduceCol_def {n : ℕ} (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) :
    reduceCol prev j col =
      if hsome : (lowOption col).isSome then
        let k := (lowOption col).get hsome
        let s := Finset.univ.filter fun j₀ ↦ j₀ < j ∧ lowOption (prev j₀) = some k
        if hs : s.Nonempty then reduceCol prev j (col + prev (s.min' hs)) else col
      else col := by conv_lhs => rw [reduceCol]

/-- `reduceCol` leaves the zero column unchanged. -/
theorem reduceCol_of_lowOption_none {n : ℕ} (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    {col : Fin n → ZMod 2} (h : lowOption col = none) : reduceCol prev j col = col := by
  rw [reduceCol_def]; simp [h]

/-- `reduceCol` leaves `col` unchanged when no earlier column shares its `lowOption`. -/
theorem reduceCol_of_no_match {n : ℕ} (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    {col : Fin n → ZMod 2} {k : Fin n} (hlow : lowOption col = some k)
    (hnone : ∀ j₀ : Fin n, j₀ < j → lowOption (prev j₀) ≠ some k) :
    reduceCol prev j col = col := by
  rw [reduceCol_def]
  have hsome : (lowOption col).isSome := by rw [hlow]; rfl
  split_ifs
  dsimp only
  have hk : ∀ h1, (lowOption col).get h1 = k := fun h1 ↦
    Option.some.inj ((Option.some_get h1).trans hlow)
  split_ifs with hs
  · obtain ⟨j₀, hj₀⟩ := hs
    exact absurd (Finset.mem_filter.mp hj₀).2.2
      ((hk _).symm ▸ hnone j₀ (Finset.mem_filter.mp hj₀).2.1)
  · rfl

/-- If the output of `reduceCol` is nonzero with pivot `k`, no preceding column has pivot `k`. -/
theorem reduceCol_lowOption_distinct {n : ℕ} (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) {k : Fin n} (hk : lowOption (reduceCol prev j col) = some k) :
    ∀ j₀ : Fin n, j₀ < j → lowOption (prev j₀) ≠ some k := by
  fun_induction reduceCol prev j col with
  | case1 col hsome _ _ _ ih => exact ih hk
  | case2 col hsome k' _ hs =>
    have hk' : k' = k := Option.some.inj ((Option.some_get hsome).trans hk)
    exact fun j₀ hj₀ hprev ↦
      hs ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀, hk'.symm ▸ hprev⟩⟩
  | case3 col hsome =>
    rw [Option.not_isSome_iff_eq_none.mp hsome] at hk; exact absurd hk (by simp)

/-- If `col` and all preceding columns vanish in row `i`, then `reduceCol` vanishes in row `i`. -/
theorem reduceCol_row_zero {n : ℕ} (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) (i : Fin n) (hcol : col i = 0)
    (hprev : ∀ j₀ : Fin n, j₀ < j → prev j₀ i = 0) : reduceCol prev j col i = 0 := by
  fun_induction reduceCol prev j col with
  | case1 col hsome _ _ hs ih =>
    apply ih
    have hj₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2.1
    simp only [Pi.add_apply, hcol, hprev _ hj₀, add_zero]
  | case2 => exact hcol
  | case3 => exact hcol

/-- The output of `reduceCol` equals `col` plus a `ZMod 2`-linear combination of preceding
columns `prev j₀` (`j₀ < j`). -/
theorem reduceCol_eq_add_sum {n : ℕ} (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) :
    ∃ c : Fin n → ZMod 2, (∀ j₀ : Fin n, j ≤ j₀ → c j₀ = 0) ∧
      reduceCol prev j col = col + ∑ j₀ : Fin n, c j₀ • prev j₀ := by
  fun_induction reduceCol prev j col with
  | case1 col hsome k s hs ih =>
    obtain ⟨c, hc_supp, hc_eq⟩ := ih
    let j₁ := s.min' hs
    have hj₁ : j₁ < j := (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2.1
    refine ⟨fun x ↦ c x + if x = j₁ then 1 else 0, fun x hx ↦ ?_, ?_⟩
    · simp [hc_supp x hx, show x ≠ j₁ from fun h ↦ absurd (h ▸ hj₁) (not_lt_of_ge hx)]
    · rw [hc_eq]
      have hsum : (∑ x : Fin n, (c x + if x = j₁ then (1 : ZMod 2) else 0) • prev x) =
          (∑ x : Fin n, c x • prev x) + prev j₁ := by
        simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ]; simp
      rw [hsum, add_assoc, add_comm (prev j₁)]
  | case2 => exact ⟨0, fun _ _ ↦ rfl, by simp⟩
  | case3 => exact ⟨0, fun _ _ ↦ rfl, by simp⟩

/-- When the preceding columns `< j` have pairwise distinct nonzero `lowOption`, any matching
column `j₀ < j` triggers a deterministic reduction step `col ↦ col + prev j₀`. -/
theorem reduceCol_eq_reduceCol_add {n : ℕ} (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) {k : Fin n} (hlow : lowOption col = some k)
    {j₀ : Fin n} (hj₀ : j₀ < j) (hprev : lowOption (prev j₀) = some k)
    (huniq : ∀ i₁ i₂ : Fin n, i₁ < i₂ → i₂ < j →
      prev i₁ ≠ 0 → prev i₂ ≠ 0 → lowOption (prev i₁) ≠ lowOption (prev i₂)) :
    reduceCol prev j col = reduceCol prev j (col + prev j₀) := by
  rw [reduceCol_def]
  have hsome : (lowOption col).isSome := by rw [hlow]; rfl
  split_ifs
  dsimp only
  have hk : ∀ h1, (lowOption col).get h1 = k := fun h1 ↦
    Option.some.inj ((Option.some_get h1).trans hlow)
  have hseq : (Finset.univ.filter fun i ↦ i < j ∧ lowOption (prev i) = some k) = {j₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hi, hpi⟩ ↦ ?_, fun h ↦ h ▸ ⟨hj₀, hprev⟩⟩
    have hi_ne : prev i ≠ 0 := fun h0 ↦ by
      rw [h0, lowOption_zero] at hpi; exact absurd hpi (by simp)
    have hj₀_ne : prev j₀ ≠ 0 := fun h0 ↦ by
      rw [h0, lowOption_zero] at hprev; exact absurd hprev (by simp)
    rcases lt_trichotomy i j₀ with hlt | rfl | hgt
    · exact absurd (hpi.trans hprev.symm) (huniq i j₀ hlt hj₀ hi_ne hj₀_ne)
    · rfl
    · exact absurd (hprev.trans hpi.symm) (huniq j₀ i hgt hi hj₀_ne hi_ne)
  split_ifs with hs
  · have hmem : (Finset.univ.filter fun i ↦ i < j ∧
        lowOption (prev i) = some ((lowOption col).get _)).min' hs ∈ ({j₀} : Finset (Fin n)) := by
      have hm := Finset.min'_mem _ hs
      simpa only [hk _, hseq] using hm
    rw [Finset.mem_singleton.mp hmem]
  · exact absurd ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀, (hk _).symm ▸ hprev⟩⟩ hs

/-- Replace column `j` of a square matrix with `v`. -/
def updateCol {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α)
    (j : Fin n) (v : Fin n → α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i c ↦ if c = j then v i else M i c

/-- Definitional unfolding of `updateCol`. -/
theorem updateCol_def {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α)
    (j : Fin n) (v : Fin n → α) :
    updateCol M j v = Matrix.of fun i c ↦ if c = j then v i else M i c := by rfl

/-- Entry evaluation of `updateCol`. -/
@[simp] theorem updateCol_apply {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α)
    (j : Fin n) (v : Fin n → α) (i c : Fin n) :
    updateCol M j v i c = if c = j then v i else M i c := by rfl

/-- Column evaluation of `updateCol` at the updated index `j`. -/
@[simp] theorem updateCol_col_self {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α)
    (j : Fin n) (v : Fin n → α) : (updateCol M j v).col j = v := by ext i; simp

/-- Column evaluation of `updateCol` at any index `c ≠ j`. -/
@[simp] theorem updateCol_col_of_ne {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α)
    (j : Fin n) (v : Fin n → α) {c : Fin n} (hc : c ≠ j) :
    (updateCol M j v).col c = M.col c := by ext i; simp [hc]

/-- Single-column reduction step at column `j`. -/
def reduceStep {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (j : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  updateCol M j (reduceCol M.col j (M.col j))

/-- Definitional unfolding of `reduceStep`. -/
theorem reduceStep_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (j : Fin n) :
    reduceStep M j = updateCol M j (reduceCol M.col j (M.col j)) := by rfl

/-- Entry evaluation of `reduceStep`. -/
@[simp] theorem reduceStep_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (j i c : Fin n) :
    reduceStep M j i c = if c = j then reduceCol M.col j (M.col j) i else M i c := by rfl

/-- Iterative prefix reduction of columns `0, ..., k - 1`. -/
def reduceAux {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ℕ → Matrix (Fin n) (Fin n) (ZMod 2)
  | 0 => B
  | k + 1 => let M := reduceAux B k; if hk : k < n then reduceStep M ⟨k, hk⟩ else M

/-- Definitional unfolding of `reduceAux`. -/
theorem reduceAux_def {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (k : ℕ) :
    reduceAux B k = match k with
      | 0 => B
      | m + 1 => let M := reduceAux B m; if hm : m < n then reduceStep M ⟨m, hm⟩ else M := by
  cases k <;> rfl

/-- Columns at index `j ≥ k` remain unchanged after `k` steps of `reduceAux`. -/
theorem reduceAux_col_of_le {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : ℕ) {j : Fin n} (hle : k ≤ j.val) : (reduceAux B k).col j = B.col j := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hlt : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hle.trans j.isLt.le)
    have hne : j ≠ ⟨m, hlt⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [reduceAux_def]; dsimp only; split_ifs
    rw [reduceStep_def, updateCol_col_of_ne _ _ _ hne, ih (Nat.le_of_succ_le hle)]

/-- Columns with `j.val < k` remain unchanged at step `k + 1`. -/
theorem reduceAux_col_succ_of_lt {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : ℕ) {j : Fin n} (hlt : j.val < k) :
    (reduceAux B (k + 1)).col j = (reduceAux B k).col j := by
  rw [reduceAux_def]; dsimp only; split_ifs with hk
  · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [reduceStep_def, updateCol_col_of_ne _ _ _ hne]
  · rfl

/-- At step `k + 1` with `k < n`, column `k` reduces against columns `0, ..., k - 1`. -/
theorem reduceAux_col_succ_self {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    {k : ℕ} (hk : k < n) :
    (reduceAux B (k + 1)).col ⟨k, hk⟩ =
      reduceCol (reduceAux B k).col ⟨k, hk⟩ (B.col ⟨k, hk⟩) := by
  rw [reduceAux_def]; dsimp only; split_ifs
  rw [reduceStep_def, updateCol_col_self, reduceAux_col_of_le B k le_rfl]

/-- Standard left-to-right column reduction of a binary matrix over `ZMod 2`. -/
def reduce {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) := reduceAux B n

/-- Definitional unfolding of `reduce`. -/
theorem reduce_def {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    reduce B = reduceAux B n := by rfl

/-- Predicate asserting that a `ZMod 2` matrix is reduced: distinct nonzero columns have
distinct `lowOption` values. -/
def IsReduced {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ j₁ j₂ : Fin n, j₁ < j₂ → R.col j₁ ≠ 0 → R.col j₂ ≠ 0 →
    lowOption (R.col j₁) ≠ lowOption (R.col j₂)

/-- Definitional unfolding of `IsReduced`. -/
theorem isReduced_def {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsReduced R ↔ ∀ j₁ j₂ : Fin n, j₁ < j₂ → R.col j₁ ≠ 0 → R.col j₂ ≠ 0 →
      lowOption (R.col j₁) ≠ lowOption (R.col j₂) := by rfl

/-- Characterization of `IsReduced`. -/
@[simp] theorem isReduced_iff {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsReduced R ↔ ∀ j₁ j₂ : Fin n, j₁ < j₂ → R.col j₁ ≠ 0 → R.col j₂ ≠ 0 →
      lowOption (R.col j₁) ≠ lowOption (R.col j₂) := by rfl

private lemma reduceAux_reduced_prefix {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (k : ℕ) :
    ∀ j₁ j₂ : Fin n, j₁ < j₂ → j₂.val < k →
      (reduceAux B k).col j₁ ≠ 0 → (reduceAux B k).col j₂ ≠ 0 →
      lowOption ((reduceAux B k).col j₁) ≠ lowOption ((reduceAux B k).col j₂) := by
  induction k with
  | zero => intro _ _ _ hj₂; exact absurd hj₂ (Nat.not_lt_zero _)
  | succ m ih =>
    intro j₁ j₂ hj₁₂ hj₂ hne₁ hne₂
    by_cases hm : m < n
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₂) with hj₂_lt | hj₂_eq
      · rw [reduceAux_col_succ_of_lt B m (lt_trans hj₁₂ hj₂_lt),
          reduceAux_col_succ_of_lt B m hj₂_lt] at *
        exact ih j₁ j₂ hj₁₂ hj₂_lt hne₁ hne₂
      · have hj₂_fin : j₂ = ⟨m, hm⟩ := Fin.ext hj₂_eq
        subst hj₂_fin
        rw [reduceAux_col_succ_of_lt B m hj₁₂] at hne₁ ⊢
        rw [reduceAux_col_succ_self B hm] at hne₂ ⊢
        obtain ⟨l, hl⟩ := lowOption_eq_some_of_ne_zero hne₂
        intro hsame; rw [hl] at hsame
        exact reduceCol_lowOption_distinct _ ⟨m, hm⟩ (B.col ⟨m, hm⟩) hl j₁ hj₁₂ hsame
    · rw [reduceAux_def] at hne₁ hne₂ ⊢; dsimp only at hne₁ hne₂ ⊢
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hm] at hne₁ hne₂ ⊢
      exact ih j₁ j₂ hj₁₂ (lt_of_lt_of_le j₂.isLt (not_lt.mp hm)) hne₁ hne₂

/-- `reduce B` is always reduced. -/
theorem isReduced_reduce {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) : IsReduced (reduce B) :=
  fun j₁ j₂ hj₁₂ hne₁ hne₂ ↦ reduceAux_reduced_prefix B n j₁ j₂ hj₁₂ j₂.isLt hne₁ hne₂

/-- If row `i` of `B` is zero, then row `i` of `reduce B` is zero. -/
theorem reduce_row_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n)
    (hB : ∀ j : Fin n, B i j = 0) : ∀ j : Fin n, (reduce B) i j = 0 := by
  have haux : ∀ k : ℕ, ∀ j : Fin n, (reduceAux B k) i j = 0 := fun k ↦ by
    induction k with
    | zero => exact hB
    | succ m ih =>
      intro j; rw [reduceAux_def]; dsimp only; split_ifs with hm
      · rw [reduceStep_apply]; split_ifs
        · exact reduceCol_row_zero _ ⟨m, hm⟩ _ i (ih ⟨m, hm⟩) fun j₀ _ ↦ ih j₀
        · exact ih j
      · exact ih j
  exact haux n

/-- If the last row of `B` is zero, then the last row of `reduce B` is zero. -/
theorem reduce_last_row_zero {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2))
    (hB : ∀ j : Fin (m + 1), B (Fin.last m) j = 0) :
    ∀ j : Fin (m + 1), (reduce B) (Fin.last m) j = 0 := reduce_row_zero B (Fin.last m) hB

/-- Every nonzero column of `reduce B` (when the last row of `B` vanishes) has `lowZMod` strictly
less than `Fin.last m`. -/
theorem lowZMod_reduce_lt_last {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2))
    (hB : ∀ j : Fin (m + 1), B (Fin.last m) j = 0) {j : Fin (m + 1)}
    (hj : (reduce B).col j ≠ 0) : lowZMod ((reduce B).col j) < Fin.last m :=
  lowZMod_lt_last_of_last_eq_zero hj (reduce_last_row_zero B hB j)

/-- In a reduced matrix with vanishing last row, `lowZMod` of any earlier column cannot equal
`lowZMod` of a later nonzero column, even when the earlier column is zero. -/
theorem lowZMod_ne_of_isReduced_of_last_row_zero {m : ℕ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)}
    (hR : IsReduced R) (hlast : ∀ c : Fin (m + 1), R (Fin.last m) c = 0)
    {j₁ j₂ : Fin (m + 1)} (hj₁₂ : j₁ < j₂) (hj₂ : R.col j₂ ≠ 0) :
    lowZMod (R.col j₁) ≠ lowZMod (R.col j₂) := by
  by_cases hj₁ : R.col j₁ = 0
  · rw [hj₁, lowZMod_zero_succ]; exact ne_of_gt (lowZMod_lt_last_of_last_eq_zero hj₂ (hlast j₂))
  · intro heq
    exact hR j₁ j₂ hj₁₂ hj₁ hj₂ ((lowOption_eq_some_lowZMod hj₁).trans
      ((congrArg some heq).trans (lowOption_eq_some_lowZMod hj₂).symm))

/-- Strict upper-triangularity is preserved by `reduce`. -/
theorem reduce_strictlyUpper {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hB : ∀ i j : Fin n, B i j = 1 → i < j) :
    ∀ i j : Fin n, (reduce B) i j = 1 → i < j := by
  have hB0 : ∀ i j : Fin n, j ≤ i → B i j = 0 := fun i j hle ↦
    (zmodTwo_eq_zero_or_one (B i j)).resolve_right fun h1 ↦ absurd (hB i j h1) (not_lt_of_ge hle)
  have haux : ∀ k : ℕ, ∀ i j : Fin n, j ≤ i → (reduceAux B k) i j = 0 := fun k ↦ by
    induction k with
    | zero => exact hB0
    | succ m ih =>
      intro i j hle; rw [reduceAux_def]; dsimp only; split_ifs with hm
      · rw [reduceStep_apply]; split_ifs with hj
        · subst hj; exact reduceCol_row_zero _ ⟨m, hm⟩ _ i (ih i ⟨m, hm⟩ hle)
            fun j₀ hj₀ ↦ ih i j₀ (le_trans (le_of_lt hj₀) hle)
        · exact ih i j hle
      · exact ih i j hle
  intro i j h1; by_contra hnot
  rw [reduce_def, haux n i j (le_of_not_gt hnot)] at h1; exact zero_ne_one h1

/-- Each reduced column `j` equals `B.col j` plus a `ZMod 2`-linear combination of strictly
earlier columns `B.col i` (`i < j`). -/
theorem reduce_col_left_combo {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (j : Fin n) :
    ∃ c : Fin n → ZMod 2, (∀ i : Fin n, j ≤ i → c i = 0) ∧
      (reduce B).col j = B.col j + ∑ i : Fin n, c i • B.col i := by
  have haux : ∀ k : ℕ, ∀ ccol : Fin n,
      ∃ c : Fin n → ZMod 2, (∀ i : Fin n, ccol ≤ i → c i = 0) ∧
        (reduceAux B k).col ccol = B.col ccol + ∑ i : Fin n, c i • B.col i := fun k ↦ by
    induction k with
    | zero => intro ccol; exact ⟨0, fun _ _ ↦ rfl, by simp [reduceAux_def]⟩
    | succ m ih =>
      intro ccol; by_cases hm : m < n
      · by_cases hccol : ccol = ⟨m, hm⟩
        · subst hccol; rw [reduceAux_col_succ_self B hm]
          have h_ih := ih
          choose c hc_supp hc_eq using h_ih
          obtain ⟨a, ha_supp, ha_eq⟩ :=
            reduceCol_eq_add_sum (reduceAux B m).col ⟨m, hm⟩ (B.col ⟨m, hm⟩)
          refine ⟨fun i ↦ a i + ∑ j₀ : Fin n, a j₀ * c j₀ i, fun i hi ↦ ?_, ?_⟩
          · dsimp only
            have h0 : (∑ j₀ : Fin n, a j₀ * c j₀ i) = 0 := Finset.sum_eq_zero fun j₀ _ ↦ by
              by_cases hj₀ : j₀ < ⟨m, hm⟩
              · rw [hc_supp j₀ i (le_trans (le_of_lt hj₀) hi), mul_zero]
              · rw [ha_supp j₀ (le_of_not_gt hj₀), zero_mul]
            rw [ha_supp i hi, h0, add_zero]
          · rw [ha_eq]; congr 1
            have hsplit : (∑ j₀ : Fin n, a j₀ • (reduceAux B m).col j₀) =
                (∑ j₀ : Fin n, a j₀ • B.col j₀) +
                  ∑ j₀ : Fin n, ∑ i : Fin n, (a j₀ * c j₀ i) • B.col i := by
              calc (∑ j₀ : Fin n, a j₀ • (reduceAux B m).col j₀)
                  = ∑ j₀ : Fin n, a j₀ • (B.col j₀ + ∑ i : Fin n, c j₀ i • B.col i) :=
                    Finset.sum_congr rfl fun j₀ _ ↦ by rw [hc_eq j₀]
                _ = (∑ j₀ : Fin n, a j₀ • B.col j₀) +
                      ∑ j₀ : Fin n, a j₀ • ∑ i : Fin n, c j₀ i • B.col i := by
                    simp_rw [smul_add, Finset.sum_add_distrib]
                _ = (∑ j₀ : Fin n, a j₀ • B.col j₀) +
                      ∑ j₀ : Fin n, ∑ i : Fin n, (a j₀ * c j₀ i) • B.col i := by
                    congr 1; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
                    rw [Finset.smul_sum]
                    exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
            rw [hsplit, Finset.sum_comm]
            simp_rw [add_smul, Finset.sum_add_distrib, Finset.sum_smul]
        · rw [reduceAux_def]; dsimp only; split_ifs
          rw [reduceStep_def, updateCol_col_of_ne _ _ _ hccol]; exact ih ccol
      · rw [reduceAux_def]; dsimp only; split_ifs; exact ih ccol
  exact haux n j

/-- List of persistence pairs `(i, j)` extracted from the nonzero columns of `reduce B` where
`lowOption ((reduce B).col j) = some i`. -/
def persistencePairs {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun j ↦
    match lowOption ((reduce B).col j) with | some i => some (i, j) | none => none

/-- Definitional unfolding of `persistencePairs`. -/
theorem persistencePairs_def {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    persistencePairs B = (List.finRange n).filterMap fun j ↦
      match lowOption ((reduce B).col j) with | some i => some (i, j) | none => none := by rfl

/-- Membership characterization for `persistencePairs`. -/
@[simp] theorem mem_persistencePairs_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (i j : Fin n) :
    (i, j) ∈ persistencePairs B ↔ lowOption ((reduce B).col j) = some i := by
  rw [persistencePairs_def, List.mem_filterMap]
  constructor
  · rintro ⟨j', _, h⟩
    cases hlow : lowOption ((reduce B).col j') with
    | none => rw [hlow] at h; exact absurd h (by simp)
    | some i' => rw [hlow] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact hlow
  · intro h; exact ⟨j, List.mem_finRange j, by rw [h]⟩

/-- Every persistence pair `(i, j)` of `boundaryMatrix F` satisfies `i < j`. -/
theorem lt_of_mem_persistencePairs_boundaryMatrix {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) {i j : Fin n}
    (h : (i, j) ∈ persistencePairs (boundaryMatrix F)) : i < j := by
  rw [mem_persistencePairs_iff] at h
  have h1 := ((lowOption_eq_some_iff ((reduce (boundaryMatrix F)).col j) i).mp h).1
  exact reduce_strictlyUpper (boundaryMatrix F) (fun _ _ ↦ boundaryMatrix_strictlyUpper F) i j h1

/-- Total off-diagonal persistence diagram (`H_k` over all dimensions `k ≥ 0`) associated to a
filtered simplicial ordering `F`. -/
noncomputable def toPersistenceDiagram {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) : PersistenceDiagram := by
  classical
  let pts : List (ℝ × ℝ) :=
    ((persistencePairs (boundaryMatrix F)).filterMap fun p ↦
      if p.1.val ≠ 0 then some (F.weight (F.simplex p.1), F.weight (F.simplex p.2)) else none
    ).filter fun q : ℝ × ℝ ↦ q.1 < q.2
  exact PersistenceDiagram.ofList pts fun q hq ↦ of_decide_eq_true (List.mem_filter.mp hq).2

/-- Definitional unfolding of `toPersistenceDiagram`. -/
theorem toPersistenceDiagram_def {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) :
    (toPersistenceDiagram F).points = Multiset.ofList
      (((persistencePairs (boundaryMatrix F)).filterMap fun p ↦
        if p.1.val ≠ 0 then some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
        else none).filter fun q : ℝ × ℝ ↦ @decide (q.1 < q.2) (Classical.propDecidable _)) := by
  classical
  rw [toPersistenceDiagram, PersistenceDiagram.ofList_points]

/-- Degree-`k` persistence diagram `dgm_k` associated to a filtered simplicial ordering `F`,
retaining pairs `(i, j)` where `F.simplex i` is a `k`-simplex (`(F.simplex i).card = k + 1`) and
`F.weight (F.simplex i) < F.weight (F.simplex j)`. -/
noncomputable def toPersistenceDiagramDim {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (k : ℕ) : PersistenceDiagram := by
  classical
  let pts : List (ℝ × ℝ) :=
    ((persistencePairs (boundaryMatrix F)).filterMap fun p ↦
      if (F.simplex p.1).card = k + 1 then
        some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
      else none
    ).filter fun q : ℝ × ℝ ↦ q.1 < q.2
  exact PersistenceDiagram.ofList pts fun q hq ↦ of_decide_eq_true (List.mem_filter.mp hq).2

/-- Definitional unfolding of `toPersistenceDiagramDim`. -/
theorem toPersistenceDiagramDim_def {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (k : ℕ) :
    (toPersistenceDiagramDim F k).points = Multiset.ofList
      (((persistencePairs (boundaryMatrix F)).filterMap fun p ↦
        if (F.simplex p.1).card = k + 1 then
          some (F.weight (F.simplex p.1), F.weight (F.simplex p.2))
        else none).filter fun q : ℝ × ℝ ↦ @decide (q.1 < q.2) (Classical.propDecidable _)) := by
  classical
  rw [toPersistenceDiagramDim, PersistenceDiagram.ofList_points]

/-- Membership characterization for `toPersistenceDiagram`. -/
theorem mem_toPersistenceDiagram_iff {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (q : ℝ × ℝ) :
    q ∈ toPersistenceDiagram F ↔
      q.1 < q.2 ∧ ∃ i j : Fin n, i.val ≠ 0 ∧ (i, j) ∈ persistencePairs (boundaryMatrix F) ∧
        q = (F.weight (F.simplex i), F.weight (F.simplex j)) := by
  classical
  rw [PersistenceDiagram.mem_iff, toPersistenceDiagram_def, Multiset.mem_coe, List.mem_filter,
    List.mem_filterMap]
  simp only [decide_eq_true_eq, and_comm]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨i, j⟩, hp, hif⟩
    by_cases hi : i.val ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hif
      exact ⟨i, j, hi, hp, (Option.some.inj hif).symm⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi] at hif; exact absurd hif (by simp)
  · rintro ⟨i, j, hi, hp, hq⟩
    exact ⟨(i, j), hp, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hq]⟩

/-- Membership characterization for `toPersistenceDiagramDim`. -/
theorem mem_toPersistenceDiagramDim_iff {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (F : FilteredSimplexOrdering V K n) (k : ℕ) (q : ℝ × ℝ) :
    q ∈ toPersistenceDiagramDim F k ↔
      q.1 < q.2 ∧ ∃ i j : Fin n, (F.simplex i).card = k + 1 ∧
        (i, j) ∈ persistencePairs (boundaryMatrix F) ∧
        q = (F.weight (F.simplex i), F.weight (F.simplex j)) := by
  classical
  rw [PersistenceDiagram.mem_iff, toPersistenceDiagramDim_def, Multiset.mem_coe, List.mem_filter,
    List.mem_filterMap]
  simp only [decide_eq_true_eq, and_comm]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨i, j⟩, hp, hif⟩
    by_cases hc : (F.simplex i).card = k + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h] at hif
      exact ⟨i, j, hc, hp, (Option.some.inj hif).symm⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc] at hif; exact absurd hif (by simp)
  · rintro ⟨i, j, hc, hp, hq⟩
    exact ⟨(i, j), hp, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hq]⟩

end Reduction

/-! ### Concrete grounding example: four-vertex square filtration -/

section SquareFiltration

/-- Ordered simplex list `[∅, a, b, c, ab, ac, bc, d, cd, bd, bcd, abc]` on vertices
`0 = a`, `1 = b`, `2 = c`, `3 = d`. -/
def squareSimplex : Fin 12 → Finset (Fin 4) :=
  ![∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {3}, {2, 3}, {1, 3}, {1, 2, 3}, {0, 1, 2}]

/-- Definitional unfolding of `squareSimplex`. -/
theorem squareSimplex_def (i : Fin 12) :
    squareSimplex i =
      ![∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2},
        {3}, {2, 3}, {1, 3}, {1, 2, 3}, {0, 1, 2}] i := by
  rfl

/-- Finite set of all eleven nonempty faces of the square complex. -/
def squareFaces : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {3}, {2, 3}, {1, 3}, {1, 2, 3}, {0, 1, 2}}

/-- Definitional unfolding of `squareFaces`. -/
theorem squareFaces_def :
    squareFaces =
      {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {3}, {2, 3}, {1, 3}, {1, 2, 3}, {0, 1, 2}} := by rfl

/-- `squareFaces` is closed under nonempty subsets and contains only nonempty finsets. -/
theorem squareFaces_isRelLowerSet :
    IsRelLowerSet (squareFaces : Set (Finset (Fin 4))) Finset.Nonempty := by
  intro σ hσ; change σ ∈ squareFaces at hσ
  have h1 : ∀ s ∈ squareFaces, s.Nonempty := by rw [squareFaces_def]; decide
  have h2 : ∀ s ∈ squareFaces, ∀ τ : Finset (Fin 4), τ ⊆ s → τ.Nonempty → τ ∈ squareFaces := by
    rw [squareFaces_def]; decide
  exact ⟨h1 σ hσ, fun τ hτσ hτ ↦ h2 σ hσ τ hτσ hτ⟩

/-- Abstract simplicial precomplex of the four-vertex, five-edge, two-triangle square complex. -/
def squareComplex : PreAbstractSimplicialComplex (Fin 4) where
  faces := (squareFaces : Set (Finset (Fin 4)))
  isRelLowerSet_faces := squareFaces_isRelLowerSet

/-- Definitional unfolding of `squareComplex`. -/
theorem squareComplex_def :
    squareComplex =
      { faces := (squareFaces : Set (Finset (Fin 4)))
        isRelLowerSet_faces := squareFaces_isRelLowerSet } := by rfl

/-- Face membership characterization for `squareComplex`. -/
@[simp] theorem mem_squareComplex_iff (σ : Finset (Fin 4)) :
    σ ∈ squareComplex ↔ σ ∈ squareFaces := by rfl

/-- Index `0` of `squareSimplex` is `∅`. -/
theorem squareSimplex_zero : squareSimplex 0 = ∅ := by rw [squareSimplex_def]; rfl

/-- Every positive index in `squareSimplex` is a face of `squareComplex`. -/
theorem squareSimplex_mem (i : Fin 12) (hi : i.val ≠ 0) :
    squareSimplex i ∈ squareComplex := by
  rw [mem_squareComplex_iff, squareFaces_def, squareSimplex_def]; revert i hi; decide

/-- `squareSimplex` is injective. -/
theorem squareSimplex_inj : Function.Injective squareSimplex := by
  intro i j hij; simp only [squareSimplex_def] at hij; revert i j hij; decide

/-- Every face of `squareComplex` is hit by `squareSimplex`. -/
theorem squareSimplex_surj (σ : Finset (Fin 4)) (hσ : σ ∈ squareComplex) :
    ∃ i : Fin 12, squareSimplex i = σ := by
  rw [mem_squareComplex_iff, squareFaces_def] at hσ; simp only [squareSimplex_def]
  revert σ hσ; decide

/-- Strict face inclusion in `squareSimplex` implies strictly earlier index. -/
theorem squareSimplex_face_lt {i j : Fin 12} (h : squareSimplex i ⊂ squareSimplex j) : i < j := by
  simp only [squareSimplex_def] at h; revert i j h; decide

/-- Real-valued filtration weight on `Finset (Fin 4)` assigning `(i : ℝ) - 1` to `squareSimplex i`
so that `∅ ↦ -1`, `a ↦ 0`, ..., `abc ↦ 10`. -/
def squareWeight (σ : Finset (Fin 4)) : ℝ :=
  match (List.finRange 12).find? (fun i ↦ squareSimplex i = σ) with
  | some i => (i.val : ℝ) - 1 | none => 11

/-- Definitional unfolding of `squareWeight`. -/
theorem squareWeight_def (σ : Finset (Fin 4)) :
    squareWeight σ = match (List.finRange 12).find? (fun i ↦ squareSimplex i = σ) with
      | some i => (i.val : ℝ) - 1 | none => 11 := by rfl

/-- Evaluation of `squareWeight` on `squareSimplex i`. -/
@[simp] theorem squareWeight_squareSimplex (i : Fin 12) :
    squareWeight (squareSimplex i) = (i.val : ℝ) - 1 := by
  have hfind : (List.finRange 12).find? (fun k ↦ squareSimplex k = squareSimplex i) = some i := by
    simp only [squareSimplex_def]; revert i; decide
  rw [squareWeight_def, hfind]

/-- `squareWeight` is face-monotone on `squareComplex`. -/
theorem squareWeight_faceMonotone : squareComplex.IsFaceMonotone squareWeight := by
  intro σ τ hσ hτne hτσ
  have hτ : τ ∈ squareComplex := (squareComplex.isRelLowerSet_faces hσ).2 hτσ hτne
  obtain ⟨j, rfl⟩ := squareSimplex_surj σ hσ; obtain ⟨i, rfl⟩ := squareSimplex_surj τ hτ
  rw [squareWeight_squareSimplex, squareWeight_squareSimplex]
  by_cases heq : squareSimplex i = squareSimplex j
  · rw [squareSimplex_inj heq]
  · linarith [show (i.val : ℝ) < (j.val : ℝ) from Nat.cast_lt.mpr
      (squareSimplex_face_lt (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩))]

/-- `squareWeight` monotonicity on positive indices. -/
theorem squareWeight_mono {i j : Fin 12} (_ : i.val ≠ 0) (_ : j.val ≠ 0)
    (hlt : squareWeight (squareSimplex i) < squareWeight (squareSimplex j)) : i < j := by
  rw [squareWeight_squareSimplex, squareWeight_squareSimplex] at hlt
  exact Fin.lt_def.mpr (Nat.cast_lt (α := ℝ).mp (by linarith))

/-- Filtered simplicial ordering of the twelve-element square filtration. -/
def squareOrdering : FilteredSimplexOrdering (Fin 4) squareComplex 12 where
  weight := squareWeight
  faceMonotone := squareWeight_faceMonotone
  nPos := by decide
  simplex := squareSimplex
  simplex_zero := squareSimplex_zero
  simplex_mem := squareSimplex_mem
  simplex_inj := squareSimplex_inj
  simplex_surj := squareSimplex_surj
  weight_mono := squareWeight_mono
  face_lt := squareSimplex_face_lt

/-- Definitional unfolding of `squareOrdering`. -/
theorem squareOrdering_def :
    squareOrdering =
      { weight := squareWeight, faceMonotone := squareWeight_faceMonotone, nPos := by decide,
        simplex := squareSimplex, simplex_zero := squareSimplex_zero,
        simplex_mem := squareSimplex_mem, simplex_inj := squareSimplex_inj,
        simplex_surj := squareSimplex_surj, weight_mono := squareWeight_mono,
        face_lt := squareSimplex_face_lt } := by rfl

/-- Evaluation of `squareOrdering.simplex`. -/
@[simp] theorem squareOrdering_simplex (i : Fin 12) :
    squareOrdering.simplex i = squareSimplex i := by rfl

/-- Evaluation of `squareOrdering.weight`. -/
@[simp] theorem squareOrdering_weight (σ : Finset (Fin 4)) :
    squareOrdering.weight σ = squareWeight σ := by rfl

private def squareBoundaryMat : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j ↦ match j with
    | 1 | 2 | 3 | 7 => if i = 0 then 1 else 0
    | 4 => if i = 1 ∨ i = 2 then 1 else 0 | 5 => if i = 1 ∨ i = 3 then 1 else 0
    | 6 => if i = 2 ∨ i = 3 then 1 else 0 | 8 => if i = 3 ∨ i = 7 then 1 else 0
    | 9 => if i = 2 ∨ i = 7 then 1 else 0
    | 10 => if i = 6 ∨ i = 8 ∨ i = 9 then 1 else 0
    | 11 => if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0 | _ => 0

private lemma squareBoundaryMat_apply (i j : Fin 12) :
    squareBoundaryMat i j = match j with
      | 1 | 2 | 3 | 7 => if i = 0 then 1 else 0
      | 4 => if i = 1 ∨ i = 2 then 1 else 0 | 5 => if i = 1 ∨ i = 3 then 1 else 0
      | 6 => if i = 2 ∨ i = 3 then 1 else 0 | 8 => if i = 3 ∨ i = 7 then 1 else 0
      | 9 => if i = 2 ∨ i = 7 then 1 else 0
      | 10 => if i = 6 ∨ i = 8 ∨ i = 9 then 1 else 0
      | 11 => if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0 | _ => 0 := by rfl

/-- Expected reduced binary boundary matrix of the square filtration. -/
def squareReducedExpected : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j ↦ match j with
    | 1 => if i = 0 then 1 else 0 | 4 => if i = 1 ∨ i = 2 then 1 else 0
    | 5 => if i = 1 ∨ i = 3 then 1 else 0 | 8 => if i = 3 ∨ i = 7 then 1 else 0
    | 10 => if i = 6 ∨ i = 8 ∨ i = 9 then 1 else 0
    | 11 => if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0 | _ => 0

/-- Definitional unfolding of `squareReducedExpected`. -/
theorem squareReducedExpected_def :
    squareReducedExpected = Matrix.of fun i j ↦ match j with
      | 1 => if i = 0 then 1 else 0 | 4 => if i = 1 ∨ i = 2 then 1 else 0
      | 5 => if i = 1 ∨ i = 3 then 1 else 0 | 8 => if i = 3 ∨ i = 7 then 1 else 0
      | 10 => if i = 6 ∨ i = 8 ∨ i = 9 then 1 else 0
      | 11 => if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0 | _ => 0 := by rfl

/-- Entry evaluation of `squareReducedExpected`. -/
@[simp] theorem squareReducedExpected_apply (i j : Fin 12) :
    squareReducedExpected i j = match j with
      | 1 => if i = 0 then 1 else 0 | 4 => if i = 1 ∨ i = 2 then 1 else 0
      | 5 => if i = 1 ∨ i = 3 then 1 else 0 | 8 => if i = 3 ∨ i = 7 then 1 else 0
      | 10 => if i = 6 ∨ i = 8 ∨ i = 9 then 1 else 0
      | 11 => if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0 | _ => 0 := by rfl

private lemma boundaryMatrix_squareOrdering_eq :
    boundaryMatrix squareOrdering = squareBoundaryMat := by
  ext i j
  rw [boundaryMatrix_apply, squareOrdering_simplex, squareOrdering_simplex,
    squareSimplex_def i, squareSimplex_def j, squareBoundaryMat_apply]
  revert i j; decide

private lemma lowOption_squareReduced_col (j : Fin 12) :
    lowOption (squareReducedExpected.col j) = match j with
      | 1 => some 0 | 4 => some 2 | 5 => some 3
      | 8 => some 7 | 10 => some 9 | 11 => some 6 | _ => none := by
  fin_cases j
  · exact (lowOption_eq_none_iff _).mpr (by ext i; simp)
  · exact (lowOption_eq_some_iff _ 0).mpr ⟨by simp, fun i hi ↦ by
      simp only [Matrix.col_apply, squareReducedExpected_apply]; revert i hi; decide⟩
  · exact (lowOption_eq_none_iff _).mpr (by ext i; simp)
  · exact (lowOption_eq_none_iff _).mpr (by ext i; simp)
  · exact (lowOption_eq_some_iff _ 2).mpr ⟨by simp, fun i hi ↦ by
      simp only [Matrix.col_apply, squareReducedExpected_apply]; revert i hi; decide⟩
  · exact (lowOption_eq_some_iff _ 3).mpr ⟨by simp, fun i hi ↦ by
      simp only [Matrix.col_apply, squareReducedExpected_apply]; revert i hi; decide⟩
  · exact (lowOption_eq_none_iff _).mpr (by ext i; simp)
  · exact (lowOption_eq_none_iff _).mpr (by ext i; simp)
  · exact (lowOption_eq_some_iff _ 7).mpr ⟨by simp, fun i hi ↦ by
      simp only [Matrix.col_apply, squareReducedExpected_apply]; revert i hi; decide⟩
  · exact (lowOption_eq_none_iff _).mpr (by ext i; simp)
  · exact (lowOption_eq_some_iff _ 9).mpr ⟨by simp, fun i hi ↦ by
      simp only [Matrix.col_apply, squareReducedExpected_apply]; revert i hi; decide⟩
  · exact (lowOption_eq_some_iff _ 6).mpr ⟨by simp, fun i hi ↦ by
      simp only [Matrix.col_apply, squareReducedExpected_apply]; revert i hi; decide⟩

private lemma squareCol_low {k₀ : Fin 12} (v : Fin 12 → ZMod 2)
    (hv1 : v k₀ = 1) (hv0 : ∀ i : Fin 12, k₀ < i → v i = 0) :
    lowOption v = some k₀ := (lowOption_eq_some_iff v k₀).mpr ⟨hv1, hv0⟩

private lemma squareBoundaryMat_col_low (j₀ k₀ : Fin 12)
    (h : squareBoundaryMat k₀ j₀ = 1 ∧ ∀ i : Fin 12, k₀ < i → squareBoundaryMat i j₀ = 0) :
    lowOption (squareBoundaryMat.col j₀) = some k₀ :=
  (lowOption_eq_some_iff _ k₀).mpr h

private lemma reduceStep_square_col (j : Fin 12)
    (hprev : ∀ j₀ : Fin 12, j₀ < j →
      (reduceAux squareBoundaryMat j.val).col j₀ = squareReducedExpected.col j₀) :
    reduceCol (reduceAux squareBoundaryMat j.val).col j (squareBoundaryMat.col j) =
      squareReducedExpected.col j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
    clear hprev; revert j; decide
  have huniq : ∀ i₁ i₂ : Fin 12, i₁ < i₂ → i₂ < j →
      (reduceAux squareBoundaryMat j.val).col i₁ ≠ 0 →
      (reduceAux squareBoundaryMat j.val).col i₂ ≠ 0 →
      lowOption ((reduceAux squareBoundaryMat j.val).col i₁) ≠
        lowOption ((reduceAux squareBoundaryMat j.val).col i₂) :=
    fun i₁ i₂ h₁₂ h₂ hi₁ hi₂ ↦
      reduceAux_reduced_prefix squareBoundaryMat j.val i₁ i₂ h₁₂ h₂ hi₁ hi₂
  have hno : ∀ k₀ : Fin 12,
      (∀ j₀ : Fin 12, j₀ < j → lowOption (squareReducedExpected.col j₀) ≠ some k₀) →
      ∀ j₀ : Fin 12, j₀ < j →
        lowOption ((reduceAux squareBoundaryMat j.val).col j₀) ≠ some k₀ :=
    fun k₀ h j₀ hj₀ ↦ (hprev j₀ hj₀).symm ▸ h j₀ hj₀
  have hadd : ∀ col k₀ (j₀ : Fin 12),
      lowOption col = some k₀ → j₀ < j →
      lowOption (squareReducedExpected.col j₀) = some k₀ →
      reduceCol (reduceAux squareBoundaryMat j.val).col j col =
        reduceCol (reduceAux squareBoundaryMat j.val).col j
          (col + squareReducedExpected.col j₀) := fun col k₀ j₀ hlow hj₀ hred ↦ by
    rw [← hprev j₀ hj₀]
    exact reduceCol_eq_reduceCol_add _ j col hlow hj₀ ((hprev j₀ hj₀).symm ▸ hred) huniq
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reduceCol_of_lowOption_none _ _ ((lowOption_eq_none_iff _).mpr
      (by ext i; simp only [Matrix.col_apply, Pi.zero_apply, squareBoundaryMat_apply]))]
    ext i; simp only [Matrix.col_apply, squareBoundaryMat_apply, squareReducedExpected_apply]
  · rw [reduceCol_of_no_match _ _
        (squareBoundaryMat_col_low 1 0 (by simp only [squareBoundaryMat_apply]; decide))
      (hno 0 fun j₀ hj₀ ↦ by rw [lowOption_squareReduced_col]; revert j₀ hj₀; decide)]
    ext i; simp only [Matrix.col_apply, squareBoundaryMat_apply, squareReducedExpected_apply]
  · rw [hadd _ 0 1
        (squareBoundaryMat_col_low 2 0 (by simp only [squareBoundaryMat_apply]; decide))
      (by decide) (lowOption_squareReduced_col 1),
      show squareBoundaryMat.col 2 + squareReducedExpected.col 1 = 0 by
        ext i; simp only [Matrix.col_apply, Pi.add_apply, Pi.zero_apply, squareBoundaryMat_apply,
          squareReducedExpected_apply]; revert i; decide,
      reduceCol_of_lowOption_none _ _ lowOption_zero]
    ext i; simp
  · rw [hadd _ 0 1
        (squareBoundaryMat_col_low 3 0 (by simp only [squareBoundaryMat_apply]; decide))
      (by decide) (lowOption_squareReduced_col 1),
      show squareBoundaryMat.col 3 + squareReducedExpected.col 1 = 0 by
        ext i; simp only [Matrix.col_apply, Pi.add_apply, Pi.zero_apply, squareBoundaryMat_apply,
          squareReducedExpected_apply]; revert i; decide,
      reduceCol_of_lowOption_none _ _ lowOption_zero]
    ext i; simp
  · rw [reduceCol_of_no_match _ _
        (squareBoundaryMat_col_low 4 2 (by simp only [squareBoundaryMat_apply]; decide))
      (hno 2 fun j₀ hj₀ ↦ by rw [lowOption_squareReduced_col]; revert j₀ hj₀; decide)]
    ext i; simp only [Matrix.col_apply, squareBoundaryMat_apply, squareReducedExpected_apply]
  · rw [reduceCol_of_no_match _ _
        (squareBoundaryMat_col_low 5 3 (by simp only [squareBoundaryMat_apply]; decide))
      (hno 3 fun j₀ hj₀ ↦ by rw [lowOption_squareReduced_col]; revert j₀ hj₀; decide)]
    ext i; simp only [Matrix.col_apply, squareBoundaryMat_apply, squareReducedExpected_apply]
  · rw [hadd _ 3 5
        (squareBoundaryMat_col_low 6 3 (by simp only [squareBoundaryMat_apply]; decide))
      (by decide) (lowOption_squareReduced_col 5),
      hadd _ 2 4 (squareCol_low _
        (by simp only [Matrix.col_apply, Pi.add_apply, squareBoundaryMat_apply,
          squareReducedExpected_apply]; decide)
        (fun i hi ↦ by
          simp only [Matrix.col_apply, Pi.add_apply, squareBoundaryMat_apply,
            squareReducedExpected_apply]
          revert i hi; decide))
      (by decide) (lowOption_squareReduced_col 4),
      show (squareBoundaryMat.col 6 + squareReducedExpected.col 5) +
        squareReducedExpected.col 4 = 0 by
        ext i; simp only [Matrix.col_apply, Pi.add_apply, Pi.zero_apply, squareBoundaryMat_apply,
          squareReducedExpected_apply]; revert i; decide,
      reduceCol_of_lowOption_none _ _ lowOption_zero]
    ext i; simp
  · rw [hadd _ 0 1
        (squareBoundaryMat_col_low 7 0 (by simp only [squareBoundaryMat_apply]; decide))
      (by decide) (lowOption_squareReduced_col 1),
      show squareBoundaryMat.col 7 + squareReducedExpected.col 1 = 0 by
        ext i; simp only [Matrix.col_apply, Pi.add_apply, Pi.zero_apply, squareBoundaryMat_apply,
          squareReducedExpected_apply]; revert i; decide,
      reduceCol_of_lowOption_none _ _ lowOption_zero]
    ext i; simp
  · rw [reduceCol_of_no_match _ _
        (squareBoundaryMat_col_low 8 7 (by simp only [squareBoundaryMat_apply]; decide))
      (hno 7 fun j₀ hj₀ ↦ by rw [lowOption_squareReduced_col]; revert j₀ hj₀; decide)]
    ext i; simp only [Matrix.col_apply, squareBoundaryMat_apply, squareReducedExpected_apply]
  · rw [hadd _ 7 8
        (squareBoundaryMat_col_low 9 7 (by simp only [squareBoundaryMat_apply]; decide))
      (by decide) (lowOption_squareReduced_col 8),
      hadd _ 3 5 (squareCol_low _
        (by simp only [Matrix.col_apply, Pi.add_apply, squareBoundaryMat_apply,
          squareReducedExpected_apply]; decide)
        (fun i hi ↦ by
          simp only [Matrix.col_apply, Pi.add_apply, squareBoundaryMat_apply,
            squareReducedExpected_apply]
          revert i hi; decide))
      (by decide) (lowOption_squareReduced_col 5),
      hadd _ 2 4 (squareCol_low _
        (by simp only [Matrix.col_apply, Pi.add_apply, squareBoundaryMat_apply,
          squareReducedExpected_apply]; decide)
        (fun i hi ↦ by
          simp only [Matrix.col_apply, Pi.add_apply, squareBoundaryMat_apply,
            squareReducedExpected_apply]
          revert i hi; decide))
      (by decide) (lowOption_squareReduced_col 4),
      show ((squareBoundaryMat.col 9 + squareReducedExpected.col 8) +
        squareReducedExpected.col 5) + squareReducedExpected.col 4 = 0 by
        ext i; simp only [Matrix.col_apply, Pi.add_apply, Pi.zero_apply, squareBoundaryMat_apply,
          squareReducedExpected_apply]; revert i; decide,
      reduceCol_of_lowOption_none _ _ lowOption_zero]
    ext i; simp
  · rw [reduceCol_of_no_match _ _
        (squareBoundaryMat_col_low 10 9 (by simp only [squareBoundaryMat_apply]; decide))
      (hno 9 fun j₀ hj₀ ↦ by rw [lowOption_squareReduced_col]; revert j₀ hj₀; decide)]
    ext i; simp only [Matrix.col_apply, squareBoundaryMat_apply, squareReducedExpected_apply]
  · rw [reduceCol_of_no_match _ _
        (squareBoundaryMat_col_low 11 6 (by simp only [squareBoundaryMat_apply]; decide))
      (hno 6 fun j₀ hj₀ ↦ by rw [lowOption_squareReduced_col]; revert j₀ hj₀; decide)]
    ext i; simp only [Matrix.col_apply, squareBoundaryMat_apply, squareReducedExpected_apply]

private lemma reduceAux_squareBoundary_eq (k : ℕ) (hk : k ≤ 12) :
    ∀ j : Fin 12, (reduceAux squareBoundaryMat k).col j =
      if j.val < k then squareReducedExpected.col j else squareBoundaryMat.col j := by
  induction k with
  | zero => intro j; simp [reduceAux_def]
  | succ m ih =>
    intro j
    have hm : m < 12 := hk
    have ihm := ih (Nat.le_of_lt hm)
    rcases Nat.lt_trichotomy j.val m with hj | hj | hj
    · rw [reduceAux_col_succ_of_lt squareBoundaryMat m hj, ihm j]
      simp [hj, Nat.lt_succ_of_lt hj]
    · have hj_fin : (⟨m, hm⟩ : Fin 12) = j := Fin.ext hj.symm
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hj ▸ Nat.lt_succ_self m) hn]
      have hself := reduceAux_col_succ_self squareBoundaryMat hm
      rw [hj_fin] at hself
      rw [hself, ← hj]
      rw [← hj] at ihm
      exact reduceStep_square_col j fun j₀ hj₀ ↦ by
        rw [ihm j₀, ite_eq_left_iff.mpr fun hn ↦ absurd (Fin.lt_def.mp hj₀) hn]
    · rw [reduceAux_col_of_le squareBoundaryMat (m + 1) (Nat.succ_le_of_lt hj),
        ite_eq_right_iff.mpr fun hn ↦ absurd hn (Nat.not_lt_of_ge (Nat.succ_le_of_lt hj))]

/-- Standard reduction of `boundaryMatrix squareOrdering` equals `squareReducedExpected`. -/
theorem reduce_boundaryMatrix_squareOrdering :
    reduce (boundaryMatrix squareOrdering) = squareReducedExpected := by
  rw [boundaryMatrix_squareOrdering_eq, reduce_def]
  ext i j
  have hcol := reduceAux_squareBoundary_eq 12 le_rfl j
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd j.isLt hn] at hcol
  exact congrFun hcol i

/-- Persistence index pairs of `boundaryMatrix squareOrdering`:
`(0, 1), (2, 4), (3, 5), (7, 8), (9, 10), (6, 11)`. -/
theorem persistencePairs_boundaryMatrix_squareOrdering :
    persistencePairs (boundaryMatrix squareOrdering) =
      [(0, 1), (2, 4), (3, 5), (7, 8), (9, 10), (6, 11)] := by
  rw [persistencePairs_def, reduce_boundaryMatrix_squareOrdering]
  have hrange : List.finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  rw [hrange]
  simp only [List.filterMap_cons, List.filterMap_nil, lowOption_squareReduced_col]

/-- Degree-`0` persistence diagram of `squareOrdering`: `{(1, 3), (2, 4), (6, 7)}`. -/
theorem toPersistenceDiagramDim_squareOrdering_zero :
    toPersistenceDiagramDim squareOrdering 0 =
      PersistenceDiagram.ofList [(1, 3), (2, 4), (6, 7)] (by norm_num) := by
  classical
  apply PersistenceDiagram.ext
  rw [toPersistenceDiagramDim_def, persistencePairs_boundaryMatrix_squareOrdering,
    PersistenceDiagram.ofList_points]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil, squareOrdering_simplex,
    squareOrdering_weight, squareWeight_squareSimplex]
  norm_num [squareSimplex_def]

/-- Degree-`1` persistence diagram of `squareOrdering`: `{(5, 10), (8, 9)}`. -/
theorem toPersistenceDiagramDim_squareOrdering_one :
    toPersistenceDiagramDim squareOrdering 1 =
      PersistenceDiagram.ofList [(5, 10), (8, 9)] (by norm_num) := by
  classical
  apply PersistenceDiagram.ext
  rw [toPersistenceDiagramDim_def, persistencePairs_boundaryMatrix_squareOrdering,
    PersistenceDiagram.ofList_points]
  have hlist :
      ((([(0, 1), (2, 4), (3, 5), (7, 8), (9, 10), (6, 11)] : List (Fin 12 × Fin 12)).filterMap
        fun p ↦ if (squareOrdering.simplex p.1).card = 1 + 1 then
          some (squareOrdering.weight (squareOrdering.simplex p.1),
            squareOrdering.weight (squareOrdering.simplex p.2))
        else none).filter fun q : ℝ × ℝ ↦ q.1 < q.2) =
      [(8, 9), (5, 10)] := by
    simp only [List.filterMap_cons, List.filterMap_nil, squareOrdering_simplex,
      squareOrdering_weight, squareWeight_squareSimplex]
    norm_num [squareSimplex_def]
  rw [hlist, Multiset.coe_eq_coe]
  exact List.Perm.swap _ _ _

/-- Total off-diagonal persistence diagram of `squareOrdering` over all dimensions `k ≥ 0`:
`{(1, 3), (2, 4), (6, 7), (5, 10), (8, 9)}`. -/
theorem toPersistenceDiagram_squareOrdering :
    toPersistenceDiagram squareOrdering =
      PersistenceDiagram.ofList [(1, 3), (2, 4), (6, 7), (5, 10), (8, 9)] (by norm_num) := by
  classical
  apply PersistenceDiagram.ext
  rw [toPersistenceDiagram_def, persistencePairs_boundaryMatrix_squareOrdering,
    PersistenceDiagram.ofList_points]
  have hlist :
      ((([(0, 1), (2, 4), (3, 5), (7, 8), (9, 10), (6, 11)] : List (Fin 12 × Fin 12)).filterMap
        fun p ↦ if p.1.val ≠ 0 then
          some (squareOrdering.weight (squareOrdering.simplex p.1),
            squareOrdering.weight (squareOrdering.simplex p.2))
        else none).filter fun q : ℝ × ℝ ↦ q.1 < q.2) =
      [(1, 3), (2, 4), (6, 7), (8, 9), (5, 10)] := by
    simp only [List.filterMap_cons, List.filterMap_nil, squareOrdering_simplex,
      squareOrdering_weight, squareWeight_squareSimplex]
    norm_num
  rw [hlist, Multiset.coe_eq_coe]
  exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))

end SquareFiltration

end Papers.arxiv_2307_01923

end
