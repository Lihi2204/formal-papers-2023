module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.AbelianClassification
public import PaperLib.LinearAlgebra.FiniteDimensional.QBinomComposition
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.AbelianClifford

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Ring

/-!
# Restriction of Bilinear Projective Representations (`arXiv:2311.11049`, §4, Index `p`)

This module formalizes the prime-field matrix-rank counting function `Z(p, m, n, r)`, the
classification of index-`p` subgroups of `AbelianPProd p r s` into Forms `(X)` and `(Y)`,
rank-preserving and rank-increasing matrix extension counts over `ZMod p`, and Theorem
`\label{indexp}` of Sumana Hatui, *On Projective representations of direct product of groups*
(`arXiv:2311.11049`, Section 4). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11049.Z`, `Papers.arxiv_2311_11049.Z_eq_natCard_rank`,
  `Papers.arxiv_2311_11049.sum_Z_eq_pow`.
* `Papers.arxiv_2311_11049.skipFin`, `Papers.arxiv_2311_11049.natCard_matrix_row_ext_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_row_ext_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_col_ext_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_col_ext_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_succAbove_row_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_succAbove_row_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_succAbove_col_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_succAbove_col_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_skipRow_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_skipRow_rank_add_one`,
  `Papers.arxiv_2311_11049.natCard_matrix_skipCol_rank_eq`,
  `Papers.arxiv_2311_11049.natCard_matrix_skipCol_rank_add_one`.
* `Papers.arxiv_2311_11049.natCard_sigmaFiber_const`,
  `Papers.arxiv_2311_11049.natCard_submatrix_rank_fiber`,
  `Papers.arxiv_2311_11049.submatrixRankEquiv`.
* `Papers.arxiv_2311_11049.formXSubgroup`, `Papers.arxiv_2311_11049.formYSubgroup`,
  `Papers.arxiv_2311_11049.index_formXSubgroup`,
  `Papers.arxiv_2311_11049.index_formYSubgroup`,
  `Papers.arxiv_2311_11049.index_p_subgroup_classification`.
* `Papers.arxiv_2311_11049.index_skewPairingRadical_of_coord`,
  `Papers.arxiv_2311_11049.index_skewPairingRadical_formXSubgroup`,
  `Papers.arxiv_2311_11049.index_skewPairingRadical_formYSubgroup`,
  `Papers.arxiv_2311_11049.RestrictsIrreducible`,
  `Papers.arxiv_2311_11049.RestrictsDistinctIrreps`,
  `Papers.arxiv_2311_11049.indexp_formX_irreducible`,
  `Papers.arxiv_2311_11049.indexp_formX_split`,
  `Papers.arxiv_2311_11049.indexp_formY_irreducible`,
  `Papers.arxiv_2311_11049.indexp_formY_split`,
  `Papers.arxiv_2311_11049.indexp`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 4 (`lines 827–830`): `Z(p, m, n, r)` formula.
  - Section 4 (`lines 842–847`): Forms `(X)` and `(Y)` index-`p` subgroups.
  - Section 4 (`lines 850–1026`): Theorem `\label{indexp}`, `(1)(i)–(ii)` and `(2)(i)–(ii)`.

## Formalization Notes

None in Section 4 lines 826–1026 (in the prose of line 842, the exceptional case
`t = 1, r_1 = 1` where `H = {1} × G₂ ≤ G₂` is also isomorphic to Form `(X)` at `i = 0`, and in
`(2)(ii)` the dimension `dim ρ = p^{n+1}` matches `(1)(ii)` and `dim ρ_i = p^n`).
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep groupCohomology
open scoped Matrix

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-! ### 1. Matrix Rank Counting Function `Z(p, m, n, r)` -/

section ZFunction

/-- The number `Z(p, m, n, r)` of `m × n` matrices of rank `r` over `ZMod p` (when `r ≤ m`),
defined by the weighted composition formula (`Proj_Abelian.tex`, line 829). -/
def Z (p m n r : ℕ) : ℕ :=
  (∏ j ∈ Finset.range r, (p ^ n - p ^ j)) *
    ∑ j ∈ qBinomWComp r (m - r), p ^ (∑ i : Fin r, (i.1 + 1) * j i)

/-- Definitional unfolding of `Z`. -/
theorem Z_def (p m n r : ℕ) :
    Z p m n r =
      (∏ j ∈ Finset.range r, (p ^ n - p ^ j)) *
        ∑ j ∈ qBinomWComp r (m - r), p ^ (∑ i : Fin r, (i.1 + 1) * j i) := by
  rfl

/-- At rank `0`, `Z p m n 0 = 1`. -/
@[simp] theorem Z_zero_rank (p m n : ℕ) : Z p m n 0 = 1 := by
  simp [Z_def, qBinomWComp_zero_left]

/-- Identification of `Z p m n r` with `Matrix.rankCount p m n r` when `r ≤ m`. -/
theorem Z_eq_rankCount (p m n r : ℕ) (hrm : r ≤ m) :
    Z p m n r = Matrix.rankCount p m n r := by
  rw [Z_def, Matrix.rankCount_eq_prod_mul_sum_wComp p m n r hrm]

/-- For prime `p` and `r ≤ m`, `Z p m n r` equals the number of `m × n` matrices over `ZMod p`
of rank `r`. -/
theorem Z_eq_natCard_rank (p : ℕ) [Fact p.Prime] (m n r : ℕ) (hr : r ≤ m) :
    Z p m n r = Nat.card { X : Matrix (Fin m) (Fin n) (ZMod p) // X.rank = r } := by
  rw [Z_def, Matrix.natCard_fin_rank_zmod_eq_prod_mul_sum_wComp p m n r hr]

/-- Partitioning `m × n` matrices over `ZMod p` by rank gives
`∑ r ∈ Finset.range (min m n + 1), Z p m n r = p ^ (m * n)`. -/
theorem sum_Z_eq_pow (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    ∑ r ∈ Finset.range (min m n + 1), Z p m n r = p ^ (m * n) := by
  have hsum :
      ∑ r ∈ Finset.range (min m n + 1), Z p m n r =
        ∑ r ∈ Finset.range (min m n + 1), Matrix.rankCount (Fintype.card (ZMod p)) m n r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (min_le_left m n)
    rw [Z_eq_rankCount p m n r hrm, ZMod.card]
  rw [hsum, Matrix.sum_rankCount_eq_pow (F := ZMod p) m n, ZMod.card]

end ZFunction

/-! ### 2. Index Skipping and Matrix Rank-Extension Counting over `ZMod p` -/

section MatrixRankExtension

/-- Canonical order-preserving embedding `Fin (n - 1) ↪ Fin n` skipping `i : Fin n` (when
`1 ≤ n`). -/
def skipFin {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : Fin (n - 1) ↪ Fin n where
  toFun k := Fin.cast (by omega) ((i.cast (by omega)).succAbove k)
  inj' a b hab := by
    apply Fin.succAbove_right_injective (p := i.cast (by omega))
    exact Fin.ext (by simpa using congrArg Fin.val hab)

/-- Definitional unfolding of `skipFin`. -/
theorem skipFin_apply {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (k : Fin (n - 1)) :
    skipFin hn i k = Fin.cast (by omega) ((i.cast (by omega)).succAbove k) := by
  rfl

/-- `skipFin hn i` never takes the value `i`. -/
theorem skipFin_ne {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (k : Fin (n - 1)) :
    skipFin hn i k ≠ i := by
  intro h
  rw [skipFin_apply] at h
  have h' : (i.cast (by omega : n = n - 1 + 1)).succAbove k = i.cast (by omega) :=
    Fin.ext (by simpa using congrArg Fin.val h)
  exact Fin.succAbove_ne (i.cast (by omega)) k h'

/-- Every element `x ≠ i` in `Fin n` lies in the range of `skipFin hn i`. -/
theorem exists_skipFin_eq {n : ℕ} (hn : 1 ≤ n) {i x : Fin n} (hx : x ≠ i) :
    ∃ k : Fin (n - 1), skipFin hn i k = x := by
  have hx' : x.cast (by omega : n = n - 1 + 1) ≠ i.cast (by omega) :=
    fun h ↦ hx (Fin.ext (by simpa using congrArg Fin.val h))
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx'
  exact ⟨k, by rw [skipFin_apply]; exact Fin.ext (by simpa using congrArg Fin.val hk)⟩

/-- Splitting a finite sum over `Fin n` at `i : Fin n` using `skipFin hn i`. -/
theorem sum_fin_eq_add_sum_skipFin {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (i : Fin n) (f : Fin n → M) :
    (∑ k : Fin n, f k) = f i + ∑ k' : Fin (n - 1), f (skipFin hn i k') := by
  have h1 : (∑ k : Fin n, f k) = ∑ k : Fin (n - 1 + 1), f (k.cast (by omega)) :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun k ↦ by simp
  rw [h1, Fin.sum_univ_succAbove (fun k : Fin (n - 1 + 1) ↦ f (k.cast (by omega)))
    (i.cast (by omega))]
  rfl

/-- When `n = m + 1`, `skipFin` reduces to `Fin.succAbove`. -/
theorem skipFin_succ {m : ℕ} (hn : 1 ≤ m + 1) (i : Fin (m + 1)) (k : Fin m) :
    skipFin hn i k = i.succAbove k := by
  rfl

private theorem span_rows_eq_sup {F : Type*} [Field F] {m n : ℕ} (i : Fin (m + 1))
    (C : Matrix (Fin (m + 1)) (Fin n) F) :
    Submodule.span F (Set.range C.row) =
      (F ∙ C.row i) ⊔ Submodule.span F (Set.range (C.submatrix i.succAbove id).row) := by
  have hrange :
      Set.range C.row = insert (C.row i) (Set.range (C.submatrix i.succAbove id).row) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k = i
      · left; subst hk; rfl
      · right; obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk; exact ⟨a, rfl⟩
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨i.succAbove a, rfl⟩
  rw [hrange, Submodule.span_insert]

private theorem finrank_span_singleton_sup_eq_add_one {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {v : V} {W : Submodule F V} (hv : v ∉ W) :
    Module.finrank F ↥((F ∙ v) ⊔ W) = Module.finrank F W + 1 := by
  have hne0 : v ≠ 0 := fun h0 ↦ hv (h0.symm ▸ W.zero_mem)
  have hinf : (F ∙ v) ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; exact hv (by simpa [hc] using W.smul_mem c⁻¹ hx2)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v) W
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne0] at hmod
  omega

/-- Over a field `F`, appending row `i` preserves matrix rank iff the `i`-th row lies in the row
space of the remaining `m × n` submatrix `C.submatrix i.succAbove id`. -/
theorem matrix_rank_succAbove_row_iff {F : Type*} [Field F] {m n : ℕ} (i : Fin (m + 1))
    (C : Matrix (Fin (m + 1)) (Fin n) F) :
    C.rank = (C.submatrix i.succAbove id).rank ↔
      C.row i ∈ Submodule.span F (Set.range (C.submatrix i.succAbove id).row) := by
  set B := C.submatrix i.succAbove id
  set W := Submodule.span F (Set.range B.row)
  have hCr : C.rank = Module.finrank F (Submodule.span F (Set.range C.row)) :=
    Matrix.rank_eq_finrank_span_row C
  have hBr : B.rank = Module.finrank F W := Matrix.rank_eq_finrank_span_row B
  have hspan : Submodule.span F (Set.range C.row) = (F ∙ C.row i) ⊔ W :=
    span_rows_eq_sup i C
  constructor
  · intro heq
    by_contra hnot
    have hdim := finrank_span_singleton_sup_eq_add_one hnot
    rw [← hspan, ← hCr, ← hBr] at hdim
    omega
  · intro hmem
    have hsup : (F ∙ C.row i) ⊔ W = W :=
      sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    rw [hCr, hBr, hspan, hsup]

/-- Over a field `F`, appending row `i` increases matrix rank by `1` iff the `i`-th row lies
outside the row space of `C.submatrix i.succAbove id`. -/
theorem matrix_rank_succAbove_row_add_one_iff {F : Type*} [Field F] {m n : ℕ} (i : Fin (m + 1))
    (C : Matrix (Fin (m + 1)) (Fin n) F) :
    C.rank = (C.submatrix i.succAbove id).rank + 1 ↔
      C.row i ∉ Submodule.span F (Set.range (C.submatrix i.succAbove id).row) := by
  set B := C.submatrix i.succAbove id
  set W := Submodule.span F (Set.range B.row)
  have hCr : C.rank = Module.finrank F (Submodule.span F (Set.range C.row)) :=
    Matrix.rank_eq_finrank_span_row C
  have hBr : B.rank = Module.finrank F W := Matrix.rank_eq_finrank_span_row B
  have hspan : Submodule.span F (Set.range C.row) = (F ∙ C.row i) ⊔ W :=
    span_rows_eq_sup i C
  constructor
  · intro heq hmem
    have heq' := (matrix_rank_succAbove_row_iff i C).mpr hmem
    change C.rank = B.rank at heq'
    omega
  · intro hnot
    have hdim := finrank_span_singleton_sup_eq_add_one hnot
    rw [← hspan, ← hCr, ← hBr] at hdim
    exact hdim

/-- Deleting one row changes the rank by at most `1`: `C.rank` is either `B.rank` or `B.rank + 1`.
-/
theorem matrix_rank_eq_or_add_one_of_succAbove_row {F : Type*} [Field F] {m n : ℕ}
    (i : Fin (m + 1)) (C : Matrix (Fin (m + 1)) (Fin n) F) :
    C.rank = (C.submatrix i.succAbove id).rank ∨
      C.rank = (C.submatrix i.succAbove id).rank + 1 := by
  by_cases h : C.row i ∈ Submodule.span F (Set.range (C.submatrix i.succAbove id).row)
  · exact Or.inl ((matrix_rank_succAbove_row_iff i C).mpr h)
  · exact Or.inr ((matrix_rank_succAbove_row_add_one_iff i C).mpr h)

private def rowFiberEquiv {F : Type*} {m n : ℕ} (i : Fin (m + 1))
    (B : Matrix (Fin m) (Fin n) F) :
    { C : Matrix (Fin (m + 1)) (Fin n) F // C.submatrix i.succAbove id = B } ≃ (Fin n → F) where
  toFun C := C.1.row i
  invFun v := ⟨Matrix.of (Fin.insertNth i v B.row), by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n → F) i v B.row a]
    rfl⟩
  left_inv C := by
    apply Subtype.ext
    ext k b
    dsimp only
    by_cases hk : k = i
    · subst hk
      rw [Matrix.of_apply,
        Fin.insertNth_apply_same (α := fun _ ↦ Fin n → F) k (C.1.row k) B.row]
      rfl
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [Matrix.of_apply,
        Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n → F) i (C.1.row i) B.row a]
      exact (congrFun (congrFun C.2 a) b).symm
  right_inv v := by
    ext b
    change Matrix.of (Fin.insertNth i v B.row) i b = v b
    rw [Matrix.of_apply, Fin.insertNth_apply_same (α := fun _ ↦ Fin n → F) i v B.row]

private def rowExtEquiv {F : Type*} {m n : ℕ} (i : Fin (m + 1)) (B : Matrix (Fin m) (Fin n) F)
    {P : Matrix (Fin (m + 1)) (Fin n) F → Prop} {Q : (Fin n → F) → Prop}
    (hiff : ∀ C : Matrix (Fin (m + 1)) (Fin n) F,
      C.submatrix i.succAbove id = B → (P C ↔ Q (C.row i))) :
    { C : Matrix (Fin (m + 1)) (Fin n) F // C.submatrix i.succAbove id = B ∧ P C } ≃
      { v : Fin n → F // Q v } where
  toFun C := ⟨C.1.row i, (hiff C.1 C.2.1).mp C.2.2⟩
  invFun v := ⟨((rowFiberEquiv i B).symm v.1).1, ((rowFiberEquiv i B).symm v.1).2,
    (hiff _ ((rowFiberEquiv i B).symm v.1).2).mpr (by
      have hrow : ((rowFiberEquiv i B).symm v.1).1.row i = v.1 :=
        (rowFiberEquiv i B).right_inv v.1
      rw [hrow]; exact v.2)⟩
  left_inv C := by
    apply Subtype.ext
    change ((rowFiberEquiv i B).symm ((rowFiberEquiv i B) ⟨C.1, C.2.1⟩)).1 = C.1
    exact congrArg Subtype.val ((rowFiberEquiv i B).symm_apply_apply ⟨C.1, C.2.1⟩)
  right_inv v := Subtype.ext ((rowFiberEquiv i B).apply_symm_apply v.1)

private theorem natCard_span_row_eq (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (ZMod p)) :
    Nat.card ↥(Submodule.span (ZMod p) (Set.range B.row)) = p ^ B.rank := by
  let W := Submodule.span (ZMod p) (Set.range B.row)
  let b := Module.finBasis (ZMod p) W
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  have hdim : Module.finrank (ZMod p) W = B.rank := (Matrix.rank_eq_finrank_span_row B).symm
  rw [hdim]

/-- Number of row-extensions `C` of `B : Matrix (Fin m) (Fin n) (ZMod p)` at row `i` that
preserve rank `B.rank`: exactly `p ^ B.rank`. -/
theorem natCard_matrix_row_ext_rank_eq (p : ℕ) [Fact p.Prime] {m n : ℕ} (i : Fin (m + 1))
    (B : Matrix (Fin m) (Fin n) (ZMod p)) :
    Nat.card { C : Matrix (Fin (m + 1)) (Fin n) (ZMod p) //
      C.submatrix i.succAbove id = B ∧ C.rank = B.rank } = p ^ B.rank := by
  classical
  let W := Submodule.span (ZMod p) (Set.range B.row)
  rw [Nat.card_congr (rowExtEquiv i B (P := fun C ↦ C.rank = B.rank) (Q := fun v ↦ v ∈ W)
    fun C hC ↦ by
      have h := matrix_rank_succAbove_row_iff i C
      rwa [hC] at h), natCard_span_row_eq p B]

/-- Number of row-extensions `C` of `B : Matrix (Fin m) (Fin n) (ZMod p)` at row `i` that
increase rank to `B.rank + 1`: `p ^ n - p ^ B.rank`. -/
theorem natCard_matrix_row_ext_rank_add_one (p : ℕ) [Fact p.Prime] {m n : ℕ} (i : Fin (m + 1))
    (B : Matrix (Fin m) (Fin n) (ZMod p)) :
    Nat.card { C : Matrix (Fin (m + 1)) (Fin n) (ZMod p) //
      C.submatrix i.succAbove id = B ∧ C.rank = B.rank + 1 } = p ^ n - p ^ B.rank := by
  classical
  let W := Submodule.span (ZMod p) (Set.range B.row)
  rw [Nat.card_congr (rowExtEquiv i B (P := fun C ↦ C.rank = B.rank + 1) (Q := fun v ↦ v ∉ W)
    fun C hC ↦ by
      have h := matrix_rank_succAbove_row_add_one_iff i C
      rwa [hC] at h),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun v : Fin n → ZMod p ↦ v ∈ W),
    Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ← Nat.card_eq_fintype_card, natCard_span_row_eq p B]

/-- Factored form `p ^ B.rank * (p ^ (n - B.rank) - 1)` for rank-increasing row extensions. -/
theorem natCard_matrix_row_ext_rank_add_one_eq_mul (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (i : Fin (m + 1)) (B : Matrix (Fin m) (Fin n) (ZMod p)) :
    Nat.card { C : Matrix (Fin (m + 1)) (Fin n) (ZMod p) //
      C.submatrix i.succAbove id = B ∧ C.rank = B.rank + 1 } =
      p ^ B.rank * (p ^ (n - B.rank) - 1) := by
  rw [natCard_matrix_row_ext_rank_add_one p i B]
  have hle : B.rank ≤ n := by simpa [Fintype.card_fin] using B.rank_le_width
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hle]

private def transposeColSubmatrixEquiv {F : Type*} [Field F] {m n : ℕ} (j : Fin (n + 1))
    (B : Matrix (Fin m) (Fin n) F) (k : ℕ) :
    { C : Matrix (Fin m) (Fin (n + 1)) F // C.submatrix id j.succAbove = B ∧ C.rank = k } ≃
      { D : Matrix (Fin (n + 1)) (Fin m) F // D.submatrix j.succAbove id = Bᵀ ∧ D.rank = k } where
  toFun C := ⟨C.1ᵀ, by
    refine ⟨?_, by rw [Matrix.rank_transpose, C.2.2]⟩
    calc C.1ᵀ.submatrix j.succAbove id = (C.1.submatrix id j.succAbove)ᵀ := rfl
      _ = Bᵀ := congrArg Matrix.transpose C.2.1⟩
  invFun D := ⟨D.1ᵀ, by
    refine ⟨?_, by rw [Matrix.rank_transpose, D.2.2]⟩
    calc D.1ᵀ.submatrix id j.succAbove = (D.1.submatrix j.succAbove id)ᵀ := rfl
      _ = Bᵀᵀ := congrArg Matrix.transpose D.2.1
      _ = B := Matrix.transpose_transpose B⟩
  left_inv C := Subtype.ext (Matrix.transpose_transpose C.1)
  right_inv D := Subtype.ext (Matrix.transpose_transpose D.1)

/-- Number of column-extensions `C` of `B : Matrix (Fin m) (Fin n) (ZMod p)` at column `j` that
preserve rank `B.rank`: exactly `p ^ B.rank`. -/
theorem natCard_matrix_col_ext_rank_eq (p : ℕ) [Fact p.Prime] {m n : ℕ} (j : Fin (n + 1))
    (B : Matrix (Fin m) (Fin n) (ZMod p)) :
    Nat.card { C : Matrix (Fin m) (Fin (n + 1)) (ZMod p) //
      C.submatrix id j.succAbove = B ∧ C.rank = B.rank } = p ^ B.rank := by
  rw [Nat.card_congr (transposeColSubmatrixEquiv j B B.rank)]
  simpa only [Matrix.rank_transpose] using natCard_matrix_row_ext_rank_eq p j Bᵀ

/-- Number of column-extensions `C` of `B : Matrix (Fin m) (Fin n) (ZMod p)` at column `j` that
increase rank to `B.rank + 1`: `p ^ m - p ^ B.rank`. -/
theorem natCard_matrix_col_ext_rank_add_one (p : ℕ) [Fact p.Prime] {m n : ℕ} (j : Fin (n + 1))
    (B : Matrix (Fin m) (Fin n) (ZMod p)) :
    Nat.card { C : Matrix (Fin m) (Fin (n + 1)) (ZMod p) //
      C.submatrix id j.succAbove = B ∧ C.rank = B.rank + 1 } = p ^ m - p ^ B.rank := by
  rw [Nat.card_congr (transposeColSubmatrixEquiv j B (B.rank + 1))]
  simpa only [Matrix.rank_transpose] using natCard_matrix_row_ext_rank_add_one p j Bᵀ

/-- Factored form `p ^ B.rank * (p ^ (m - B.rank) - 1)` for rank-increasing column extensions. -/
theorem natCard_matrix_col_ext_rank_add_one_eq_mul (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (j : Fin (n + 1)) (B : Matrix (Fin m) (Fin n) (ZMod p)) :
    Nat.card { C : Matrix (Fin m) (Fin (n + 1)) (ZMod p) //
      C.submatrix id j.succAbove = B ∧ C.rank = B.rank + 1 } =
      p ^ B.rank * (p ^ (m - B.rank) - 1) := by
  rw [natCard_matrix_col_ext_rank_add_one p j B]
  have hle : B.rank ≤ m := by
    rw [← Matrix.rank_transpose B]
    simpa [Fintype.card_fin] using Bᵀ.rank_le_width
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hle]

/-- Cardinality of a finite type `T` fibering over `S` with constant fiber size `c`. -/
theorem natCard_sigmaFiber_const {T S : Type*} [Finite T] [Finite S] (proj : T → S)
    (c : ℕ) (hf : ∀ b : S, Nat.card { x : T // proj x = b } = c) :
    Nat.card T = c * Nat.card S := by
  classical
  let _ := Fintype.ofFinite S
  have hsig := Nat.card_congr (Equiv.sigmaFiberEquiv proj)
  rw [Nat.card_sigma] at hsig
  calc Nat.card T = ∑ b : S, Nat.card { x : T // proj x = b } := hsig.symm
    _ = ∑ _b : S, c := Finset.sum_congr rfl fun b _ ↦ hf b
    _ = Nat.card S * c := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    _ = c * Nat.card S := mul_comm _ _

/-- Product formula for `Nat.card` of matrices with prescribed submatrix rank `r` and total
rank `k`, given constant fiber cardinality `c` over submatrices of rank `r`. -/
theorem natCard_submatrix_rank_fiber {M₁ M₂ : Type*} [Finite M₁] [Finite M₂]
    (sub : M₁ → M₂) (rk₁ : M₁ → ℕ) (rk₂ : M₂ → ℕ) (r k : ℕ) (c : ℕ)
    (hfib : ∀ B : M₂, rk₂ B = r → Nat.card { C : M₁ // sub C = B ∧ rk₁ C = k } = c) :
    Nat.card { C : M₁ // rk₂ (sub C) = r ∧ rk₁ C = k } =
      c * Nat.card { B : M₂ // rk₂ B = r } := by
  refine natCard_sigmaFiber_const (fun C ↦ ⟨sub C.1, C.2.1⟩) c fun B ↦ ?_
  let e : { C : { C : M₁ // rk₂ (sub C) = r ∧ rk₁ C = k } // ⟨sub C.1, C.2.1⟩ = B } ≃
      { C : M₁ // sub C = B.1 ∧ rk₁ C = k } :=
    { toFun C := ⟨C.1.1, congrArg Subtype.val C.2, C.1.2.2⟩
      invFun C := ⟨⟨C.1, by rw [C.2.1, B.2], C.2.2⟩, Subtype.ext C.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, hfib B.1 B.2]

/-- Count of `(m + 1) × n` matrices over `ZMod p` whose `i`-th-row-deleted submatrix has rank `r`
and total rank is `r` (when `r ≤ m`): `p ^ r * Z p m n r`. -/
theorem natCard_matrix_succAbove_row_rank_eq (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (i : Fin (m + 1)) (r : ℕ) (hrm : r ≤ m) :
    Nat.card { C : Matrix (Fin (m + 1)) (Fin n) (ZMod p) //
      (C.submatrix i.succAbove id).rank = r ∧ C.rank = r } = p ^ r * Z p m n r := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin (m + 1)) (Fin n) (ZMod p) ↦
      C.submatrix i.succAbove id) Matrix.rank Matrix.rank r r (p ^ r)
      fun B hB ↦ by rw [← hB]; exact natCard_matrix_row_ext_rank_eq p i B,
    ← Z_eq_natCard_rank p m n r hrm]

/-- Count of `(m + 1) × n` matrices over `ZMod p` whose `i`-th-row-deleted submatrix has rank `r`
and total rank is `r + 1` (when `r ≤ m`): `p ^ r * (p ^ (n - r) - 1) * Z p m n r`. -/
theorem natCard_matrix_succAbove_row_rank_add_one (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (i : Fin (m + 1)) (r : ℕ) (hrm : r ≤ m) :
    Nat.card { C : Matrix (Fin (m + 1)) (Fin n) (ZMod p) //
      (C.submatrix i.succAbove id).rank = r ∧ C.rank = r + 1 } =
      p ^ r * (p ^ (n - r) - 1) * Z p m n r := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin (m + 1)) (Fin n) (ZMod p) ↦
      C.submatrix i.succAbove id) Matrix.rank Matrix.rank r (r + 1) (p ^ r * (p ^ (n - r) - 1))
      fun B hB ↦ by rw [← hB]; exact natCard_matrix_row_ext_rank_add_one_eq_mul p i B,
    ← Z_eq_natCard_rank p m n r hrm]

/-- Count of `m × (n + 1)` matrices over `ZMod p` whose `j`-th-column-deleted submatrix has rank
`r` and total rank is `r` (when `r ≤ m`): `p ^ r * Z p m n r`. -/
theorem natCard_matrix_succAbove_col_rank_eq (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (j : Fin (n + 1)) (r : ℕ) (hrm : r ≤ m) :
    Nat.card { C : Matrix (Fin m) (Fin (n + 1)) (ZMod p) //
      (C.submatrix id j.succAbove).rank = r ∧ C.rank = r } = p ^ r * Z p m n r := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin m) (Fin (n + 1)) (ZMod p) ↦
      C.submatrix id j.succAbove) Matrix.rank Matrix.rank r r (p ^ r)
      fun B hB ↦ by rw [← hB]; exact natCard_matrix_col_ext_rank_eq p j B,
    ← Z_eq_natCard_rank p m n r hrm]

/-- Count of `m × (n + 1)` matrices over `ZMod p` whose `j`-th-column-deleted submatrix has rank
`r` and total rank is `r + 1` (when `r ≤ m`): `p ^ r * (p ^ (m - r) - 1) * Z p m n r`. -/
theorem natCard_matrix_succAbove_col_rank_add_one (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (j : Fin (n + 1)) (r : ℕ) (hrm : r ≤ m) :
    Nat.card { C : Matrix (Fin m) (Fin (n + 1)) (ZMod p) //
      (C.submatrix id j.succAbove).rank = r ∧ C.rank = r + 1 } =
      p ^ r * (p ^ (m - r) - 1) * Z p m n r := by
  rw [natCard_submatrix_rank_fiber (fun C : Matrix (Fin m) (Fin (n + 1)) (ZMod p) ↦
      C.submatrix id j.succAbove) Matrix.rank Matrix.rank r (r + 1) (p ^ r * (p ^ (m - r) - 1))
      fun B hB ↦ by rw [← hB]; exact natCard_matrix_col_ext_rank_add_one_eq_mul p j B,
    ← Z_eq_natCard_rank p m n r hrm]

/-- Reindexing equivalence preserving submatrix rank `r` and total matrix rank `k`. -/
def submatrixRankEquiv {F : Type*} [Field F] {m₁ m₂ n₁ n₂ a b : Type*}
    [Fintype b] [Fintype n₁] [Fintype n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (f₁ : a → m₁) (g₁ : b → n₁) (f₂ : a → m₂) (g₂ : b → n₂)
    (hf : ∀ x, e₁.symm (f₂ x) = f₁ x) (hg : ∀ y, e₂.symm (g₂ y) = g₁ y) (r k : ℕ) :
    { C : Matrix m₁ n₁ F // (C.submatrix f₁ g₁).rank = r ∧ C.rank = k } ≃
      { D : Matrix m₂ n₂ F // (D.submatrix f₂ g₂).rank = r ∧ D.rank = k } where
  toFun C := ⟨C.1.submatrix e₁.symm e₂.symm, by
    have hsub : (C.1.submatrix e₁.symm e₂.symm).submatrix f₂ g₂ = C.1.submatrix f₁ g₁ := by
      ext x y; simp [hf, hg]
    exact ⟨hsub ▸ C.2.1, (Matrix.rank_submatrix C.1 e₁.symm e₂.symm).trans C.2.2⟩⟩
  invFun D := ⟨D.1.submatrix e₁ e₂, by
    have hsub : (D.1.submatrix e₁ e₂).submatrix f₁ g₁ = D.1.submatrix f₂ g₂ := by
      ext x y; simp [← hf, ← hg]
    exact ⟨hsub ▸ D.2.1, (Matrix.rank_submatrix D.1 e₁ e₂).trans D.2.2⟩⟩
  left_inv C := Subtype.ext (by ext x y; simp)
  right_inv D := Subtype.ext (by ext x y; simp)

/-- `skipFin`-indexed version of `natCard_matrix_succAbove_row_rank_eq` for `1 ≤ t`. -/
theorem natCard_matrix_skipRow_rank_eq (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 1 ≤ t)
    (i : Fin t) (r : ℕ) (hr : r ≤ t - 1) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
      (C.submatrix (skipFin ht i) id).rank = r ∧ C.rank = r } = p ^ r * Z p (t - 1) s r := by
  let eT : Fin t ≃ Fin (t - 1 + 1) := finCongr (by omega)
  rw [Nat.card_congr (submatrixRankEquiv eT (Equiv.refl (Fin s)) (skipFin ht i) id
    (eT i).succAbove id (fun x ↦ Fin.ext (by simp [eT, skipFin_apply])) (fun _ ↦ rfl) r r)]
  exact natCard_matrix_succAbove_row_rank_eq p (eT i) r hr

/-- `skipFin`-indexed version of `natCard_matrix_succAbove_row_rank_add_one` for `1 ≤ t`. -/
theorem natCard_matrix_skipRow_rank_add_one (p : ℕ) [Fact p.Prime] {t s : ℕ} (ht : 1 ≤ t)
    (i : Fin t) (r : ℕ) (hrt : r ≤ t - 1) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
      (C.submatrix (skipFin ht i) id).rank = r ∧ C.rank = r + 1 } =
      p ^ r * (p ^ (s - r) - 1) * Z p (t - 1) s r := by
  let eT : Fin t ≃ Fin (t - 1 + 1) := finCongr (by omega)
  rw [Nat.card_congr (submatrixRankEquiv eT (Equiv.refl (Fin s)) (skipFin ht i) id
    (eT i).succAbove id (fun x ↦ Fin.ext (by simp [eT, skipFin_apply])) (fun _ ↦ rfl) r (r + 1))]
  exact natCard_matrix_succAbove_row_rank_add_one p (eT i) r hrt

/-- `skipFin`-indexed version of `natCard_matrix_succAbove_col_rank_eq` for `1 ≤ s`. -/
theorem natCard_matrix_skipCol_rank_eq (p : ℕ) [Fact p.Prime] {t s : ℕ} (hs : 1 ≤ s)
    (j : Fin s) (r : ℕ) (hrt : r ≤ t) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
      (C.submatrix id (skipFin hs j)).rank = r ∧ C.rank = r } = p ^ r * Z p t (s - 1) r := by
  let eS : Fin s ≃ Fin (s - 1 + 1) := finCongr (by omega)
  rw [Nat.card_congr (submatrixRankEquiv (Equiv.refl (Fin t)) eS id (skipFin hs j)
    id (eS j).succAbove (fun _ ↦ rfl) (fun y ↦ Fin.ext (by simp [eS, skipFin_apply])) r r)]
  exact natCard_matrix_succAbove_col_rank_eq p (eS j) r hrt

/-- `skipFin`-indexed version of `natCard_matrix_succAbove_col_rank_add_one` for `1 ≤ s`. -/
theorem natCard_matrix_skipCol_rank_add_one (p : ℕ) [Fact p.Prime] {t s : ℕ} (hs : 1 ≤ s)
    (j : Fin s) (r : ℕ) (hrt : r ≤ t) :
    Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) //
      (C.submatrix id (skipFin hs j)).rank = r ∧ C.rank = r + 1 } =
      p ^ r * (p ^ (t - r) - 1) * Z p t (s - 1) r := by
  let eS : Fin s ≃ Fin (s - 1 + 1) := finCongr (by omega)
  rw [Nat.card_congr (submatrixRankEquiv (Equiv.refl (Fin t)) eS id (skipFin hs j)
    id (eS j).succAbove (fun _ ↦ rfl) (fun y ↦ Fin.ext (by simp [eS, skipFin_apply])) r (r + 1))]
  exact natCard_matrix_succAbove_col_rank_add_one p (eS j) r hrt

end MatrixRankExtension

/-! ### 3. Forms `(X)` and `(Y)` Subgroups and Index-`p` Classification -/

section IndexPSubgroups

/-- Form `(X)` index-`p` subgroup `⟨x_i^p⟩ × ∏_{k ≠ i} ⟨x_k⟩ × G₂` (`Proj_Abelian.tex`, line 844),
consisting of pairs `(a, b)` whose `i`-th `G₁`-coordinate vanishes modulo `p`. -/
def formXSubgroup (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (i : Fin t) :
    Subgroup (AbelianPProd p r s) where
  carrier := {g | castToZModP p (hr i) (g.1 i).toAdd = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have ha' : castToZModP p (hr i) (a.1 i).toAdd = 0 := ha
    have hb' : castToZModP p (hr i) (b.1 i).toAdd = 0 := hb
    change castToZModP p (hr i) ((a * b).1 i).toAdd = 0
    rw [Prod.fst_mul, Pi.mul_apply, toAdd_mul, map_add, ha', hb', add_zero]
  inv_mem' {a} ha := by
    have ha' : castToZModP p (hr i) (a.1 i).toAdd = 0 := ha
    change castToZModP p (hr i) ((a⁻¹).1 i).toAdd = 0
    rw [Prod.fst_inv, Pi.inv_apply, toAdd_inv, map_neg, ha', neg_zero]

/-- Set-theoretic unfolding of `formXSubgroup`. -/
theorem coe_formXSubgroup (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (i : Fin t) :
    (formXSubgroup (s := s) p hr i : Set (AbelianPProd p r s)) =
      {g | castToZModP p (hr i) (g.1 i).toAdd = 0} := by rfl

/-- Membership characterization for `formXSubgroup`. -/
@[simp] theorem mem_formXSubgroup_iff (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
    (i : Fin t) {g : AbelianPProd p r s} :
    g ∈ formXSubgroup p hr i ↔ castToZModP p (hr i) (g.1 i).toAdd = 0 := by rfl

/-- Cyclic-power characterization of the `i`-th coordinate in `formXSubgroup` (`⟨x_i^p⟩`). -/
theorem mem_formXSubgroup_iff_zpowers (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (i : Fin t) {g : AbelianPProd p r s} :
    g ∈ formXSubgroup p hr i ↔ g.1 i ∈ Subgroup.zpowers ((xGen p r i ^ p) i) := by
  rw [mem_formXSubgroup_iff]
  constructor
  · intro hi
    have hval : ((g.1 i).toAdd.val : ZMod p) = 0 := by
      rwa [← ZMod.natCast_zmod_val (g.1 i).toAdd, castToZModP_natCast] at hi
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (g.1 i).toAdd.val p).mp hval
    refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), Multiplicative.toAdd.injective ?_⟩
    rw [← ofAdd_toAdd ((xGen p r i ^ p) i), ← ofAdd_zsmul, toAdd_ofAdd]
    calc (k : ℤ) • ((xGen p r i ^ p) i).toAdd
        = (k : ZMod (p ^ r i)) * (p : ZMod (p ^ r i)) := by
            simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, toAdd_ofAdd,
              zsmul_eq_mul, Int.cast_natCast, nsmul_eq_mul, mul_one]
      _ = ((p * k : ℕ) : ZMod (p ^ r i)) := by push_cast; ring
      _ = (g.1 i).toAdd := by rw [← hk, ZMod.natCast_zmod_val]
  · intro hz; obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hz; rw [← hz]
    simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, ← ofAdd_zsmul, toAdd_ofAdd,
      nsmul_eq_mul, mul_one, zsmul_eq_mul, map_mul, map_intCast, map_natCast,
      ZMod.natCast_self, mul_zero]

/-- Form `(Y)` index-`p` subgroup `G₁ × ∏_{l ≠ j} ⟨y_l⟩` (`Proj_Abelian.tex`, line 846),
consisting of pairs `(a, b)` whose `j`-th `G₂`-coordinate is trivial. -/
def formYSubgroup (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (s : ℕ) (j : Fin s) :
    Subgroup (AbelianPProd p r s) where
  carrier := {g | (g.2 j).toAdd = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have ha' : (a.2 j).toAdd = 0 := ha
    have hb' : (b.2 j).toAdd = 0 := hb
    change ((a * b).2 j).toAdd = 0
    rw [Prod.snd_mul, Pi.mul_apply, toAdd_mul, ha', hb', add_zero]
  inv_mem' {a} ha := by
    have ha' : (a.2 j).toAdd = 0 := ha
    change ((a⁻¹).2 j).toAdd = 0
    rw [Prod.snd_inv, Pi.inv_apply, toAdd_inv, ha', neg_zero]

/-- Set-theoretic unfolding of `formYSubgroup`. -/
theorem coe_formYSubgroup (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (s : ℕ) (j : Fin s) :
    (formYSubgroup p r s j : Set (AbelianPProd p r s)) = {g | (g.2 j).toAdd = 0} := by rfl

/-- Membership characterization for `formYSubgroup`. -/
@[simp] theorem mem_formYSubgroup_iff (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (s : ℕ) (j : Fin s)
    {g : AbelianPProd p r s} :
    g ∈ formYSubgroup p r s j ↔ (g.2 j).toAdd = 0 := by rfl

/-- Every Form `(X)` subgroup has index `p` in `AbelianPProd p r s`. -/
theorem index_formXSubgroup (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
    (i : Fin t) :
    (formXSubgroup (s := s) p hr i).index = p := by
  let φ : AbelianPProd p r s →* Multiplicative (ZMod p) :=
    { toFun g := Multiplicative.ofAdd (castToZModP p (hr i) (g.1 i).toAdd)
      map_one' := by simp
      map_mul' a b := by simp [← ofAdd_add] }
  have hker : φ.ker = formXSubgroup (s := s) p hr i := by ext g; simp [φ, MonoidHom.mem_ker]
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(xGen p r i ^ c.toAdd.val, 1), Multiplicative.toAdd.injective (by
      simp [φ, xGen_apply, ← ofAdd_nsmul])⟩
  rw [← hker, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Every Form `(Y)` subgroup has index `p` in `AbelianPProd p r s`. -/
theorem index_formYSubgroup (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ) (s : ℕ) (j : Fin s) :
    (formYSubgroup p r s j).index = p := by
  let φ : AbelianPProd p r s →* Multiplicative (ZMod p) :=
    { toFun g := Multiplicative.ofAdd (g.2 j).toAdd
      map_one' := by simp
      map_mul' a b := by rw [Prod.snd_mul, Pi.mul_apply, toAdd_mul, ofAdd_add] }
  have hker : φ.ker = formYSubgroup p r s j := by ext g; simp [φ, MonoidHom.mem_ker]
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(1, yGen p s j ^ c.toAdd.val), Multiplicative.toAdd.injective (by
      simp [φ, yGen_apply, ← ofAdd_nsmul])⟩
  rw [← hker, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private theorem castToZModP_castHom_eq (p : ℕ) [NeZero p] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≤ n) (x : ZMod (p ^ n)) :
    castToZModP p hm (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) x) =
      castToZModP p hn x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (NeZero.ne p)⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, castToZModP_natCast, castToZModP_natCast]

private theorem toAdd_finset_prod_zmod {ι : Type*} (p : ℕ) (u : Finset ι)
    (f : ι → Multiplicative (ZMod p)) :
    (∏ i ∈ u, f i).toAdd = ∑ i ∈ u, (f i).toAdd := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, toAdd_mul, ih]

/-- **Classification of index-`p` subgroups** (`Proj_Abelian.tex`, lines 842–847): every subgroup
`H ≤ AbelianPProd p r s` of prime index `p` is group-isomorphic to either `formXSubgroup p hr i`
for some `i : Fin t` or `formYSubgroup p r s j` for some `j : Fin s`. -/
theorem index_p_subgroup_classification (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s)) (hH : H.index = p) :
    (∃ i : Fin t, Nonempty (↥H ≃* ↥(formXSubgroup (s := s) p hr i))) ∨
      (∃ j : Fin s, Nonempty (↥H ≃* ↥(formYSubgroup p r s j))) := by
  classical
  have hcardQ : Nat.card (AbelianPProd p r s ⧸ H) = p := H.index_eq_card.symm.trans hH
  obtain ⟨q₀, hq₀⟩ := (isCyclic_of_prime_card hcardQ).exists_generator
  let eQ : Multiplicative (ZMod p) ≃* (AbelianPProd p r s ⧸ H) :=
    zmodMulEquivOfGenerator hq₀ hcardQ
  let π : AbelianPProd p r s →* Multiplicative (ZMod p) :=
    eQ.symm.toMonoidHom.comp (QuotientGroup.mk' H)
  have hker : π.ker = H := by ext g; simp [π]
  have hsurj : Function.Surjective π := eQ.symm.surjective.comp (QuotientGroup.mk'_surjective H)
  let a : Fin t → ZMod p := fun k ↦ (π (xGen p r k, 1)).toAdd
  let b : Fin s → ZMod p := fun l ↦ (π (1, yGen p s l)).toAdd
  have hπ_eval (x : G₁ p r) (y : G₂ p s) :
      (π (x, y)).toAdd =
        (∑ k : Fin t, castToZModP p (hr k) (x k).toAdd * a k) +
          ∑ l : Fin s, (y l).toAdd * b l := by
    have hx_prod : (x, (1 : G₂ p s)) =
        ∏ k : Fin t, (xGen p r k, (1 : G₂ p s)) ^ (x k).toAdd.val := by
      refine Prod.ext ?_ ?_
      · change x = MonoidHom.fst (G₁ p r) (G₂ p s) _
        rw [map_prod]; exact (prod_xGen_pow p r x).symm
      · change (1 : G₂ p s) = MonoidHom.snd (G₁ p r) (G₂ p s) _
        rw [map_prod]; simp
    have hy_prod : ((1 : G₁ p r), y) =
        ∏ l : Fin s, ((1 : G₁ p r), yGen p s l) ^ (y l).toAdd.val := by
      refine Prod.ext ?_ ?_
      · change (1 : G₁ p r) = MonoidHom.fst (G₁ p r) (G₂ p s) _
        rw [map_prod]; simp
      · change y = MonoidHom.snd (G₁ p r) (G₂ p s) _
        rw [map_prod]; exact (prod_yGen_pow p s y).symm
    have hxπ : π (x, (1 : G₂ p s)) = ∏ k : Fin t, π (xGen p r k, 1) ^ (x k).toAdd.val := by
      rw [hx_prod, map_prod]; exact Finset.prod_congr rfl fun k _ ↦ map_pow π _ _
    have hyπ : π ((1 : G₁ p r), y) = ∏ l : Fin s, π (1, yGen p s l) ^ (y l).toAdd.val := by
      rw [hy_prod, map_prod]; exact Finset.prod_congr rfl fun l _ ↦ map_pow π _ _
    have hxy : (x, y) = (x, (1 : G₂ p s)) * ((1 : G₁ p r), y) := by ext <;> simp
    rw [hxy, map_mul, toAdd_mul, hxπ, hyπ, toAdd_finset_prod_zmod, toAdd_finset_prod_zmod]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
    · rw [toAdd_pow, nsmul_eq_mul, ← castToZModP_natCast p (hr k), ZMod.natCast_zmod_val]
    · rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  by_cases hb : ∃ j : Fin s, b j ≠ 0
  · obtain ⟨j, hbj⟩ := hb
    right; refine ⟨j, ⟨?_⟩⟩
    let ψ : AbelianPProd p r s →* AbelianPProd p r s :=
      { toFun g := (g.1, fun l ↦ if l = j then 1 else g.2 l)
        map_one' := by ext <;> simp
        map_mul' g₁ g₂ := by ext <;> simp; split_ifs <;> simp }
    have hmemY (g : AbelianPProd p r s) : ψ g ∈ formYSubgroup p r s j := by
      rw [mem_formYSubgroup_iff]; simp [ψ]
    let φ : ↥H →* ↥(formYSubgroup p r s j) :=
      { toFun g := ⟨ψ g.1, hmemY g.1⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' g₁ g₂ := Subtype.ext (map_mul ψ g₁.1 g₂.1) }
    refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
    · rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
      have hψ := congrArg Subtype.val heq
      have hx : x₁ = x₂ := congrArg Prod.fst hψ
      have hy_ne (l : Fin s) (hl : l ≠ j) : y₁ l = y₂ l := by
        simpa [φ, ψ, hl] using congrFun (congrArg Prod.snd hψ) l
      have hπ_eq : (π (x₁, y₁)).toAdd = (π (x₂, y₂)).toAdd := by
        have hm₁ : (x₁, y₁) ∈ π.ker := hker ▸ h₁
        have hm₂ : (x₂, y₂) ∈ π.ker := hker ▸ h₂
        rw [MonoidHom.mem_ker] at hm₁ hm₂; rw [hm₁, hm₂]
      rw [hπ_eval, hπ_eval, hx] at hπ_eq
      have hyj : y₁ j = y₂ j := by
        have hsum_eq := add_left_cancel hπ_eq
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hsum_eq
        have htail :
            (∑ l ∈ Finset.univ.erase j, (y₁ l).toAdd * b l) =
              ∑ l ∈ Finset.univ.erase j, (y₂ l).toAdd * b l :=
          Finset.sum_congr rfl fun l hl ↦ by rw [hy_ne l (Finset.mem_erase.mp hl).1]
        rw [htail] at hsum_eq
        exact Multiplicative.toAdd.injective (mul_right_cancel₀ hbj (add_right_cancel hsum_eq))
      refine Subtype.ext (Prod.ext hx (funext fun l ↦ ?_))
      by_cases hl : l = j
      · subst hl; exact hyj
      · exact hy_ne l hl
    · rintro ⟨⟨x, y'⟩, hy'⟩
      rw [mem_formYSubgroup_iff] at hy'
      let c : ZMod p := -(b j)⁻¹ * (π (x, y')).toAdd
      let y : G₂ p s := y' * yGen p s j ^ c.val
      have hy_mem : (x, y) ∈ H := by
        rw [← hker, MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective; rw [toAdd_one]
        have hmul : (x, y) = (x, y') * ((1 : G₁ p r), yGen p s j) ^ c.val := by ext <;> simp [y]
        rw [hmul, map_mul, toAdd_mul, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
        calc (π (x, y')).toAdd + c * b j
            = (π (x, y')).toAdd - ((b j)⁻¹ * b j) * (π (x, y')).toAdd := by
                dsimp only [c]; ring
          _ = 0 := by rw [inv_mul_cancel₀ hbj, one_mul, sub_self]
      refine ⟨⟨(x, y), hy_mem⟩, Subtype.ext (Prod.ext rfl (funext fun l ↦ ?_))⟩
      change (if l = j then (1 : Multiplicative (ZMod p)) else y l) = y' l
      split_ifs with hl
      · subst hl; exact Multiplicative.toAdd.injective hy'.symm
      · simp [y, yGen_apply, hl]
  · push Not at hb
    have ha : ∃ k : Fin t, a k ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨⟨x, y⟩, hxy⟩ := hsurj (Multiplicative.ofAdd 1)
      have h1 : (π (x, y)).toAdd = 1 := by rw [hxy]; rfl
      rw [hπ_eval] at h1
      simp only [h0, hb, mul_zero, Finset.sum_const_zero, add_zero] at h1
      exact one_ne_zero h1.symm
    let S : Finset (Fin t) := Finset.univ.filter fun k ↦ a k ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨k, hk⟩ := ha; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image S r hS
    have hai : a i ≠ 0 := (Finset.mem_filter.mp hiS).2
    have hmin' (k : Fin t) (hk : a k ≠ 0) : r i ≤ r k :=
      hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    left; refine ⟨i, ⟨?_⟩⟩
    let T_i : (∀ k : Fin t, ZMod (p ^ r k)) →+ ZMod (p ^ r i) :=
      { toFun v := ∑ k' : Fin t, if hk' : a k' ≠ 0 then
          ((a k').val : ZMod (p ^ r i)) *
            ZMod.castHom (pow_dvd_pow p (hmin' k' hk')) (ZMod (p ^ r i)) (v k') else 0
        map_zero' := by simp
        map_add' u v := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          split_ifs with hk'
          · rw [Pi.add_apply, map_add, mul_add]
          · simp }
    let T₁ : (∀ k : Fin t, ZMod (p ^ r k)) →+ (∀ k : Fin t, ZMod (p ^ r k)) :=
      { toFun v k := if hk : k = i then hk.symm ▸ T_i v else v k
        map_zero' := by
          ext k; by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        map_add' u v := by
          ext k; by_cases hk : k = i
          · subst hk; simp [map_add]
          · simp [hk] }
    have hT₁_cast (v : ∀ k : Fin t, ZMod (p ^ r k)) :
        castToZModP p (hr i) (T₁ v i) = ∑ k : Fin t, castToZModP p (hr k) (v k) * a k := by
      have hTi : T₁ v i = T_i v := by simp [T₁]
      rw [hTi]
      simp only [T_i, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [map_mul, castToZModP_natCast, ZMod.natCast_zmod_val,
          castToZModP_castHom_eq p (hr i) (hr k) (hmin' k hk) (v k), mul_comm]
      · push Not at hk; simp [hk]
    have hT₁_inj : Function.Injective T₁ := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hvk (k : Fin t) (hk : k ≠ i) : v k = 0 := by simpa [T₁, hk] using congrFun hv k
      have hTi0 : T_i v = 0 := by simpa [T₁] using congrFun hv i
      have hvi_eq : ((a i).val : ZMod (p ^ r i)) *
          ZMod.castHom (pow_dvd_pow p (hmin' i hai)) (ZMod (p ^ r i)) (v i) = 0 := by
        dsimp only [T_i, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hTi0
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by
              split_ifs
              · rw [hvk k hk, map_zero, mul_zero]
              · rfl)
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at hTi0
        simpa [hai] using hTi0
      have hcast_id :
          ZMod.castHom (pow_dvd_pow p (hmin' i hai)) (ZMod (p ^ r i)) (v i) = v i := by
        have : NeZero (p ^ r i) := ⟨pow_ne_zero (r i) (NeZero.ne p)⟩
        rw [← ZMod.natCast_zmod_val (v i), map_natCast, ZMod.natCast_zmod_val]
      rw [hcast_id] at hvi_eq
      have hcop : Nat.Coprime (a i).val (p ^ r i) := by
        have hp_lt := ZMod.val_lt (a i)
        have hai_pos : 0 < (a i).val :=
          Nat.pos_of_ne_zero fun h0 ↦ hai ((ZMod.val_eq_zero _).mp h0)
        have hndvd : ¬ p ∣ (a i).val := fun hd ↦ by have := Nat.le_of_dvd hai_pos hd; omega
        exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hndvd).symm.pow_right (r i)
      have hvi : v i = 0 :=
        ((ZMod.isUnit_iff_coprime (a i).val (p ^ r i)).mpr hcop).mul_right_eq_zero.mp hvi_eq
      ext k; by_cases hk : k = i
      · subst hk; exact hvi
      · exact hvk k hk
    have (k : Fin t) : NeZero (p ^ r k) := ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
    let eT₁ : (∀ k : Fin t, ZMod (p ^ r k)) ≃+ (∀ k : Fin t, ZMod (p ^ r k)) :=
      AddEquiv.ofBijective T₁ (Finite.injective_iff_bijective.mp hT₁_inj)
    let eG : AbelianPProd p r s ≃* AbelianPProd p r s :=
      { toFun g := (fun k ↦ Multiplicative.ofAdd (eT₁ (fun k' ↦ (g.1 k').toAdd) k), g.2)
        invFun g := (fun k ↦ Multiplicative.ofAdd (eT₁.symm (fun k' ↦ (g.1 k').toAdd) k), g.2)
        left_inv g := by ext k <;> simp [eT₁.symm_apply_apply]
        right_inv g := by ext k <;> simp [eT₁.apply_symm_apply]
        map_mul' g₁ g₂ := by
          ext k
          · change Multiplicative.ofAdd (eT₁ (fun k' ↦ ((g₁.1 * g₂.1) k').toAdd) k) =
              Multiplicative.ofAdd (eT₁ (fun k' ↦ (g₁.1 k').toAdd) k) *
              Multiplicative.ofAdd (eT₁ (fun k' ↦ (g₂.1 k').toAdd) k)
            rw [← ofAdd_add, ← Pi.add_apply, ← map_add]; rfl
          · rfl }
    have hmem_iff (g : AbelianPProd p r s) : g ∈ H ↔ eG g ∈ formXSubgroup (s := s) p hr i := by
      rcases g with ⟨x, y⟩
      rw [← hker, MonoidHom.mem_ker, mem_formXSubgroup_iff]
      change π (x, y) = 1 ↔ _
      rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_one, hπ_eval]
      simp only [hb, mul_zero, Finset.sum_const_zero, add_zero]
      have hcast : castToZModP p (hr i) (((eG (x, y)).1 i).toAdd) =
          ∑ k : Fin t, castToZModP p (hr k) (x k).toAdd * a k := by
        simpa [eG, eT₁] using hT₁_cast (fun k' ↦ (x k').toAdd)
      rw [hcast]
    have hMapEq : Subgroup.map eG.toMonoidHom H = formXSubgroup (s := s) p hr i := by
      ext g; rw [Subgroup.mem_map]
      exact ⟨fun ⟨g', hg', heq⟩ ↦ heq ▸ (hmem_iff g').mp hg',
        fun hg ↦ ⟨eG.symm g, (hmem_iff (eG.symm g)).mpr (by simpa using hg), by simp⟩⟩
    exact (eG.subgroupMap H).trans (MulEquiv.subgroupCongr hMapEq)

end IndexPSubgroups

/-! ### 4. Radical Indices on Forms `(X)` and `(Y)` and Theorem `\label{indexp}` -/

section RadicalIndexForms

/-- Bilinear expansion of `dotProduct (Sum.elim u' v') (skewBlockMatrix C *ᵥ Sum.elim u v)`. -/
theorem dotProduct_skewBlockMatrix_mulVec_gen {p m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ZMod p)) (u u' : Fin m → ZMod p) (v v' : Fin n → ZMod p) :
    dotProduct (Sum.elim u' v') (skewBlockMatrix C *ᵥ Sum.elim u v) =
      (∑ k : Fin m, ∑ l : Fin n, u' k * C k l * v l) -
        ∑ k : Fin m, ∑ l : Fin n, u k * C k l * v' l := by
  rw [dotProduct, Fintype.sum_sum_type]
  have hL : (∑ k : Fin m, Sum.elim u' v' (Sum.inl k) *
      (skewBlockMatrix C *ᵥ Sum.elim u v) (Sum.inl k)) =
      ∑ k : Fin m, ∑ l : Fin n, u' k * C k l * v l := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Sum.elim_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      skewBlockMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
      skewBlockMatrix_inl_inr, Sum.elim_inr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hR : (∑ l : Fin n, Sum.elim u' v' (Sum.inr l) *
      (skewBlockMatrix C *ᵥ Sum.elim u v) (Sum.inr l)) =
      -∑ k : Fin m, ∑ l : Fin n, u k * C k l * v' l := by
    have hR' : (∑ l : Fin n, Sum.elim u' v' (Sum.inr l) *
        (skewBlockMatrix C *ᵥ Sum.elim u v) (Sum.inr l)) =
        ∑ l : Fin n, -(∑ k : Fin m, u k * C k l * v' l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        skewBlockMatrix_inr_inl, skewBlockMatrix_inr_inr, zero_mul, Finset.sum_const_zero,
        add_zero, Sum.elim_inl, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_neg, neg_inj]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hR', Finset.sum_neg_distrib, Finset.sum_comm]
  rw [hL, hR, sub_eq_add_neg]

/-- Radical index of `bilinearCocycleOfMatrix p hr C` restricted to `H` via a surjective
coordinate homomorphism `coord : ↥H →* Multiplicative (Fin m ⊕ Fin n → ZMod p)` realizing
the restricted skew-pairing by `skewBlockMatrix C'`. -/
theorem index_skewPairingRadical_of_coord (p : ℕ) [Fact p.Prime] {t s m n : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s))
    (C : Matrix (Fin t) (Fin s) (ZMod p)) (C' : Matrix (Fin m) (Fin n) (ZMod p))
    (coord : ↥H →* Multiplicative (Fin m ⊕ Fin n → ZMod p)) (hsurj : Function.Surjective coord)
    (hskew : ∀ g g' : ↥H,
      skewPairing (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y) g g' =
        zmodUnitHom p (Multiplicative.ofAdd
          (dotProduct (coord g').toAdd (skewBlockMatrix C' *ᵥ (coord g).toAdd)))) :
    (skewPairingRadical (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y)).index =
      p ^ (2 * C'.rank) := by
  have hrad (g : ↥H) :
      g ∈ skewPairingRadical (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y) ↔
        skewBlockMatrix C' *ᵥ (coord g).toAdd = 0 := by
    rw [mem_skewPairingRadical]
    have h1 : (∀ x : ↥H,
        skewPairing (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y) x g = 1) ↔
        (∀ x : ↥H, dotProduct (coord x).toAdd (skewBlockMatrix C' *ᵥ (coord g).toAdd) = 0) := by
      refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
      · have hx := h x
        rw [skewPairing_swap, inv_eq_one, hskew g x, zmodUnitHom_eq_one_iff, ofAdd_eq_one] at hx
        exact hx
      · rw [skewPairing_swap, inv_eq_one, hskew g x, zmodUnitHom_eq_one_iff, ofAdd_eq_one]
        exact h x
    rw [h1]
    constructor
    · intro h; ext j
      obtain ⟨x, hx⟩ := hsurj (Multiplicative.ofAdd (Pi.single j 1))
      have hdot := h x; rwa [hx, toAdd_ofAdd, single_dotProduct, one_mul] at hdot
    · intro h x; rw [h, dotProduct_zero]
  let Φ : ↥H →* Multiplicative (Fin m ⊕ Fin n → ZMod p) :=
    { toFun g := Multiplicative.ofAdd (skewBlockMatrix C' *ᵥ (coord g).toAdd)
      map_one' := by simp
      map_mul' g₁ g₂ := by rw [map_mul, toAdd_mul, Matrix.mulVec_add, ofAdd_add] }
  have hkerΦ : Φ.ker = skewPairingRadical (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y) := by
    ext g; rw [MonoidHom.mem_ker, hrad g]
    change Multiplicative.ofAdd (skewBlockMatrix C' *ᵥ (coord g).toAdd) = 1 ↔ _; rw [ofAdd_eq_one]
  have hrange : Φ.range ≃* Multiplicative (LinearMap.range (skewBlockMatrix C').mulVecLin) :=
    { toFun x := Multiplicative.ofAdd ⟨x.1.toAdd, by
        obtain ⟨g, hg⟩ := x.2; refine ⟨(coord g).toAdd, ?_⟩
        change skewBlockMatrix C' *ᵥ (coord g).toAdd = x.1.toAdd; rw [← hg]; rfl⟩
      invFun y := ⟨Multiplicative.ofAdd y.toAdd.1, by
        obtain ⟨v, hv⟩ := y.toAdd.2; obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd v)
        refine ⟨g, Multiplicative.toAdd.injective ?_⟩
        change skewBlockMatrix C' *ᵥ (coord g).toAdd = y.toAdd.1; rw [hg, toAdd_ofAdd]; exact hv⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Multiplicative.toAdd.injective (Subtype.ext (by simp))
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (Subtype.ext (by simp [toAdd_mul])) }
  rw [← hkerΦ, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv,
    Nat.card_congr hrange.toEquiv, Nat.card_congr Multiplicative.toAdd]
  let V := LinearMap.range (skewBlockMatrix C').mulVecLin
  let b := Module.finBasis (ZMod p) V
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  have hdim : Module.finrank (ZMod p) V = (skewBlockMatrix C').rank := rfl
  rw [hdim, rank_skewBlockMatrix]

/-- Coordinate evaluation at `f k₀` of a product of `xGen` generators along an embedding `f`. -/
theorem prod_xGen_embed_apply {p t m : ℕ} {r : Fin t → ℕ} (f : Fin m ↪ Fin t)
    (c : Fin m → ZMod p) (k₀ : Fin m) :
    (∏ k' : Fin m, xGen p r (f k') ^ (c k').val) (f k₀) =
      Multiplicative.ofAdd ((c k₀).val : ZMod (p ^ r (f k₀))) := by
  simp only [Finset.prod_apply, Pi.pow_apply]
  rw [Finset.prod_eq_single k₀ (fun k' _ hk' ↦ by simp [xGen_apply, f.injective.ne hk'.symm])
    (fun hk₀ ↦ (hk₀ (Finset.mem_univ k₀)).elim)]
  simp [xGen_apply, ← ofAdd_nsmul]

/-- Coordinate evaluation at `g l₀` of a product of `yGen` generators along an embedding `g`. -/
theorem prod_yGen_embed_apply {p s n : ℕ} (g : Fin n ↪ Fin s) (c : Fin n → ZMod p)
    (l₀ : Fin n) :
    (∏ l' : Fin n, yGen p s (g l') ^ (c l').val) (g l₀) =
      Multiplicative.ofAdd ((c l₀).val : ZMod p) := by
  simp only [Finset.prod_apply, Pi.pow_apply]
  rw [Finset.prod_eq_single l₀ (fun l' _ hl' ↦ by simp [yGen_apply, g.injective.ne hl'.symm])
    (fun hl₀ ↦ (hl₀ (Finset.mem_univ l₀)).elim)]
  simp [yGen_apply, ← ofAdd_nsmul]

/-- Radical index of `bilinearCocycleOfMatrix p hr C` restricted to Form `(X)`
`formXSubgroup p hr i` equals `p ^ (2 * (C.submatrix (skipFin ht i) id).rank)`. -/
theorem index_skewPairingRadical_formXSubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (i : Fin t)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (skewPairingRadical
      (fun x y : formXSubgroup (s := s) p hr i ↦
        bilinearCocycleOfMatrix p hr C x y)).index =
      p ^ (2 * (C.submatrix (skipFin ht i) id).rank) := by
  let H := formXSubgroup (s := s) p hr i
  let C' : Matrix (Fin (t - 1)) (Fin s) (ZMod p) := C.submatrix (skipFin ht i) id
  let coordX : ↥H →* Multiplicative (Fin (t - 1) ⊕ Fin s → ZMod p) :=
    { toFun g := Multiplicative.ofAdd (Sum.elim
        (fun k' ↦ castToZModP p (hr (skipFin ht i k')) (g.1.1 (skipFin ht i k')).toAdd)
        (fun l ↦ (g.1.2 l).toAdd))
      map_one' := by apply Multiplicative.toAdd.injective; ext x; rcases x with k' | l <;> simp
      map_mul' g₁ g₂ := by
        rw [← ofAdd_add]; apply Multiplicative.toAdd.injective; ext x
        rcases x with k' | l <;> simp }
  refine index_skewPairingRadical_of_coord p hr H C C' coordX ?_ ?_
  · intro w
    let v := w.toAdd
    let a : G₁ p r := ∏ k' : Fin (t - 1), xGen p r (skipFin ht i k') ^ (v (Sum.inl k')).val
    let b : G₂ p s := ∏ l : Fin s, yGen p s l ^ (v (Sum.inr l)).val
    have ha_mem : (a, b) ∈ H := by
      rw [mem_formXSubgroup_iff]
      have hai : a i = 1 := by
        simp only [a, Finset.prod_apply, Pi.pow_apply]
        exact Finset.prod_eq_one fun k' _ ↦ by simp [xGen_apply, (skipFin_ne ht i k').symm]
      change castToZModP p (hr i) (a i).toAdd = 0; rw [hai, toAdd_one, map_zero]
    refine ⟨⟨(a, b), ha_mem⟩, Multiplicative.toAdd.injective ?_⟩
    ext x; rcases x with k₀ | l₀
    · simp only [coordX, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Sum.elim_inl]
      dsimp only [a]
      rw [prod_xGen_embed_apply (skipFin ht i) (fun k' ↦ v (Sum.inl k')) k₀,
        toAdd_ofAdd, castToZModP_natCast, ZMod.natCast_zmod_val]
    · simp only [coordX, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Sum.elim_inr]
      have hb_l : b l₀ = Multiplicative.ofAdd ((v (Sum.inr l₀)).val : ZMod p) :=
        prod_yGen_embed_apply (Function.Embedding.refl (Fin s)) (fun l ↦ v (Sum.inr l)) l₀
      rw [hb_l, toAdd_ofAdd, ZMod.natCast_zmod_val]
  · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, ha'b'⟩
    have ha_i : castToZModP p (hr i) (a i).toAdd = 0 := (mem_formXSubgroup_iff p hr i).mp hab
    have ha'_i : castToZModP p (hr i) (a' i).toAdd = 0 := (mem_formXSubgroup_iff p hr i).mp ha'b'
    have hsp : skewPairing (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y)
        ⟨(a, b), hab⟩ ⟨(a', b'), ha'b'⟩ =
        skewPairing (bilinearCocycleOfMatrix p hr C) (a, b) (a', b') := by
      rw [skewPairing_def, skewPairing_def]
    rw [hsp, skewPairing_bilinearCocycleOfMatrix]; congr 2
    dsimp only [coordX, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [dotProduct_skewBlockMatrix_mulVec_gen]
    have hsum1 :
        (∑ k : Fin t, ∑ l : Fin s, castToZModP p (hr k) (a' k).toAdd * C k l * (b l).toAdd) =
          ∑ k' : Fin (t - 1), ∑ l : Fin s,
            castToZModP p (hr (skipFin ht i k')) (a' (skipFin ht i k')).toAdd * C' k' l *
              (b l).toAdd := by
      rw [sum_fin_eq_add_sum_skipFin ht i]
      simp only [ha'_i, zero_mul, Finset.sum_const_zero, zero_add]; rfl
    have hsum2 :
        (∑ k : Fin t, ∑ l : Fin s, castToZModP p (hr k) (a k).toAdd * C k l * (b' l).toAdd) =
          ∑ k' : Fin (t - 1), ∑ l : Fin s,
            castToZModP p (hr (skipFin ht i k')) (a (skipFin ht i k')).toAdd * C' k' l *
              (b' l).toAdd := by
      rw [sum_fin_eq_add_sum_skipFin ht i]
      simp only [ha_i, zero_mul, Finset.sum_const_zero, zero_add]; rfl
    rw [hsum1, hsum2]

/-- Radical index of `bilinearCocycleOfMatrix p hr C` restricted to Form `(Y)`
`formYSubgroup p r s j` equals `p ^ (2 * (C.submatrix id (skipFin hs j)).rank)`. -/
theorem index_skewPairingRadical_formYSubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (hs : 1 ≤ s) (j : Fin s)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (skewPairingRadical
      (fun x y : formYSubgroup p r s j ↦
        bilinearCocycleOfMatrix p hr C x y)).index =
      p ^ (2 * (C.submatrix id (skipFin hs j)).rank) := by
  let H := formYSubgroup p r s j
  let C' : Matrix (Fin t) (Fin (s - 1)) (ZMod p) := C.submatrix id (skipFin hs j)
  let coordY : ↥H →* Multiplicative (Fin t ⊕ Fin (s - 1) → ZMod p) :=
    { toFun g := Multiplicative.ofAdd (Sum.elim
        (fun k ↦ castToZModP p (hr k) (g.1.1 k).toAdd)
        (fun l' ↦ (g.1.2 (skipFin hs j l')).toAdd))
      map_one' := by apply Multiplicative.toAdd.injective; ext x; rcases x with k | l' <;> simp
      map_mul' g₁ g₂ := by
        rw [← ofAdd_add]; apply Multiplicative.toAdd.injective; ext x
        rcases x with k | l' <;> simp }
  refine index_skewPairingRadical_of_coord p hr H C C' coordY ?_ ?_
  · intro w
    let v := w.toAdd
    let a : G₁ p r := ∏ k : Fin t, xGen p r k ^ (v (Sum.inl k)).val
    let b : G₂ p s := ∏ l' : Fin (s - 1), yGen p s (skipFin hs j l') ^ (v (Sum.inr l')).val
    have hb_mem : (a, b) ∈ H := by
      rw [mem_formYSubgroup_iff]
      have hbj : b j = 1 := by
        simp only [b, Finset.prod_apply, Pi.pow_apply]
        exact Finset.prod_eq_one fun l' _ ↦ by simp [yGen_apply, (skipFin_ne hs j l').symm]
      change (b j).toAdd = 0; rw [hbj, toAdd_one]
    refine ⟨⟨(a, b), hb_mem⟩, Multiplicative.toAdd.injective ?_⟩
    ext x; rcases x with k₀ | l₀
    · simp only [coordY, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Sum.elim_inl]
      have ha_k : a k₀ =
          Multiplicative.ofAdd ((v (Sum.inl k₀)).val : ZMod (p ^ r k₀)) :=
        prod_xGen_embed_apply (Function.Embedding.refl (Fin t)) (fun k ↦ v (Sum.inl k)) k₀
      rw [ha_k, toAdd_ofAdd, castToZModP_natCast, ZMod.natCast_zmod_val]
    · simp only [coordY, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Sum.elim_inr]
      dsimp only [b]
      rw [prod_yGen_embed_apply (skipFin hs j) (fun l' ↦ v (Sum.inr l')) l₀,
        toAdd_ofAdd, ZMod.natCast_zmod_val]
  · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, ha'b'⟩
    have hb_j : (b j).toAdd = 0 := (mem_formYSubgroup_iff p r s j).mp hab
    have hb'_j : (b' j).toAdd = 0 := (mem_formYSubgroup_iff p r s j).mp ha'b'
    have hsp : skewPairing (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y)
        ⟨(a, b), hab⟩ ⟨(a', b'), ha'b'⟩ =
        skewPairing (bilinearCocycleOfMatrix p hr C) (a, b) (a', b') := by
      rw [skewPairing_def, skewPairing_def]
    rw [hsp, skewPairing_bilinearCocycleOfMatrix]; congr 2
    dsimp only [coordY, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [dotProduct_skewBlockMatrix_mulVec_gen]
    have hsum1 :
        (∑ k : Fin t, ∑ l : Fin s, castToZModP p (hr k) (a' k).toAdd * C k l * (b l).toAdd) =
          ∑ k : Fin t, ∑ l' : Fin (s - 1),
            castToZModP p (hr k) (a' k).toAdd * C' k l' * (b (skipFin hs j l')).toAdd := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_fin_eq_add_sum_skipFin hs j]; simp only [hb_j, mul_zero, zero_add]; rfl
    have hsum2 :
        (∑ k : Fin t, ∑ l : Fin s, castToZModP p (hr k) (a k).toAdd * C k l * (b' l).toAdd) =
          ∑ k : Fin t, ∑ l' : Fin (s - 1),
            castToZModP p (hr k) (a k).toAdd * C' k l' * (b' (skipFin hs j l')).toAdd := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_fin_eq_add_sum_skipFin hs j]; simp only [hb'_j, mul_zero, zero_add]; rfl
    rw [hsum1, hsum2]

/-- Equality of cohomology classes implies equality of `skewPairing`. -/
theorem skewPairing_eq_of_class_eq {G : Type} [CommGroup G]
    (α₁ α₂ : G → G → ℂˣ) [IsFactorSet α₁] [IsFactorSet α₂]
    (h : (IsFactorSet.toFactorSet α₁
        (trivialMulDistribMulAction_smul (G := G) (M := ℂˣ))).cohomologyClass =
      (IsFactorSet.toFactorSet α₂
        (trivialMulDistribMulAction_smul (G := G) (M := ℂˣ))).cohomologyClass) :
    skewPairing α₁ = skewPairing α₂ := by
  have hsp := FactorSet.skewPairing_eq_of_cohomologyClass_eq h
  have h1 : Function.curry ⇑(IsFactorSet.toFactorSet α₁
      (trivialMulDistribMulAction_smul (G := G) (M := ℂˣ))) = α₁ :=
    funext fun x ↦ funext fun y ↦ by rw [Function.curry_apply, IsFactorSet.toFactorSet_apply]
  have h2 : Function.curry ⇑(IsFactorSet.toFactorSet α₂
      (trivialMulDistribMulAction_smul (G := G) (M := ℂˣ))) = α₂ :=
    funext fun x ↦ funext fun y ↦ by rw [Function.curry_apply, IsFactorSet.toFactorSet_apply]
  rw [h1, h2] at hsp
  exact hsp

/-- Equality of cohomology classes on `G` implies equality of restricted `skewPairingRadical`
on any subgroup `H ≤ G`. -/
theorem skewPairingRadical_subtype_eq_of_class_eq {G : Type} [CommGroup G]
    (H : Subgroup G) (α₁ α₂ : G → G → ℂˣ) [IsFactorSet α₁] [IsFactorSet α₂]
    (h : (IsFactorSet.toFactorSet α₁
        (trivialMulDistribMulAction_smul (G := G) (M := ℂˣ))).cohomologyClass =
      (IsFactorSet.toFactorSet α₂
        (trivialMulDistribMulAction_smul (G := G) (M := ℂˣ))).cohomologyClass) :
    skewPairingRadical (fun x y : H ↦ α₁ x y) = skewPairingRadical (fun x y : H ↦ α₂ x y) := by
  have hsp := skewPairing_eq_of_class_eq α₁ α₂ h
  ext x
  simp only [mem_skewPairingRadical]
  have h1 (y : H) : skewPairing (fun a b : H ↦ α₁ a b) y x = skewPairing α₁ y.1 x.1 := by
    rw [skewPairing_def, skewPairing_def]
  have h2 (y : H) : skewPairing (fun a b : H ↦ α₂ a b) y x = skewPairing α₂ y.1 x.1 := by
    rw [skewPairing_def, skewPairing_def]
  exact ⟨fun hx y ↦ by rw [h2, ← hsp, ← h1]; exact hx y,
    fun hx y ↦ by rw [h1, hsp, ← h2]; exact hx y⟩

/-- The canonical matrix cocycle `bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv
p hr c)` represents the cohomology class `(c : schurMultiplier ℂ (AbelianPProd p r s))`. -/
theorem cohomologyClass_bilinearCocycleOfMatrix (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
    (IsFactorSet.toFactorSet
        (bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c))
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (c : schurMultiplier ℂ (AbelianPProd p r s)) := by
  have hs :=
    coe_schurMultiplierBilinearMatrixEquiv_symm p hr (schurMultiplierBilinearMatrixEquiv p hr c)
  rw [AddEquiv.symm_apply_apply] at hs
  exact hs.symm

/-- A bilinear cohomology class `c` on `AbelianPProd p r s` has irreducible restriction of
degree `d` to `H` if for every representative factor set `α` of `c` and every irreducible
`α`-projective representation `ρ` of `G` on `V`, `ρ|_H` is irreducible and
`Module.finrank ℂ V = d`. -/
def RestrictsIrreducible (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (H : Subgroup (AbelianPProd p r s)) (d : ℕ)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) : Prop :=
  ∀ {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α],
    (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
        (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (c : schurMultiplier ℂ (AbelianPProd p r s)) →
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
      IsProjectiveRep ρ α → IsIrreducibleProjectiveRep ρ →
      IsIrreducibleProjectiveRep (fun h : H ↦ ρ h) ∧ Module.finrank ℂ V = d

/-- Definitional unfolding of `RestrictsIrreducible`. -/
theorem restrictsIrreducible_def (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (H : Subgroup (AbelianPProd p r s)) (d : ℕ)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
    RestrictsIrreducible p H d c ↔
      ∀ {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α],
        (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
            (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
          (c : schurMultiplier ℂ (AbelianPProd p r s)) →
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
          IsProjectiveRep ρ α → IsIrreducibleProjectiveRep ρ →
          IsIrreducibleProjectiveRep (fun h : H ↦ ρ h) ∧ Module.finrank ℂ V = d :=
  Iff.rfl

/-- A bilinear cohomology class `c` on `AbelianPProd p r s` splits on `H` into `k` pairwise
inequivalent irreducible constituents with `G`-degree `d` if for every representative factor
set `α` of `c` and every irreducible `α`-projective representation `ρ` of `G` on `V`,
`Module.finrank ℂ V = d` and `ρ|_H` is linearly projectively equivalent to the direct sum of
`k` pairwise inequivalent irreducible `α|_{H×H}`-representations on a common space `W`. -/
def RestrictsDistinctIrreps (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (H : Subgroup (AbelianPProd p r s)) (d k : ℕ)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) : Prop :=
  ∀ {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α],
    (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
        (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (c : schurMultiplier ℂ (AbelianPProd p r s)) →
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
      IsProjectiveRep ρ α → IsIrreducibleProjectiveRep ρ →
      Module.finrank ℂ V = d ∧
        ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
          (ρ_i : Fin k → H → W ≃ₗ[ℂ] W),
          (∀ j, IsProjectiveRep (ρ_i j) (fun x y : H ↦ α x y) ∧
            IsIrreducibleProjectiveRep (ρ_i j)) ∧
          (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ IsLinearlyProjectiveEquiv (ρ_i j₁) (ρ_i j₂)) ∧
          IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
            (fun h : H ↦ LinearEquiv.piCongrRight fun j : Fin k ↦ ρ_i j h)

/-- Definitional unfolding of `RestrictsDistinctIrreps`. -/
theorem restrictsDistinctIrreps_def (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (H : Subgroup (AbelianPProd p r s)) (d k : ℕ)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
    RestrictsDistinctIrreps p H d k c ↔
      ∀ {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α],
        (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
            (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
          (c : schurMultiplier ℂ (AbelianPProd p r s)) →
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
          IsProjectiveRep ρ α → IsIrreducibleProjectiveRep ρ →
          Module.finrank ℂ V = d ∧
            ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
              (ρ_i : Fin k → H → W ≃ₗ[ℂ] W),
              (∀ j, IsProjectiveRep (ρ_i j) (fun x y : H ↦ α x y) ∧
                IsIrreducibleProjectiveRep (ρ_i j)) ∧
              (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ IsLinearlyProjectiveEquiv (ρ_i j₁) (ρ_i j₂)) ∧
              IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
                (fun h : H ↦ LinearEquiv.piCongrRight fun j : Fin k ↦ ρ_i j h) :=
  Iff.rfl

/-- Rank characterization of `RestrictsIrreducible p H (p ^ n) c` given the radical index
`p ^ (2 * rH)` on `H`. -/
theorem irred_restriction_iff_rank (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s))
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) {rH n : ℕ}
    (hrH : (skewPairingRadical
      (fun x y : H ↦
        bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y)).index =
      p ^ (2 * rH)) :
    RestrictsIrreducible p H (p ^ n) c ↔
      (rH = n ∧ (schurMultiplierBilinearMatrixEquiv p hr c).rank = n) := by
  let C := schurMultiplierBilinearMatrixEquiv p hr c
  let α₀ := bilinearCocycleOfMatrix p hr C
  have hclass₀ := cohomologyClass_bilinearCocycleOfMatrix p hr c
  have (k : Fin t) : NeZero (p ^ r k) := ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  have hchar : (Nat.card (AbelianPProd p r s) : ℂ) ≠ 0 := natCard_AbelianPProd_cast_ne_zero p r s
  have hp_lt : 1 < p := Nat.Prime.one_lt Fact.out
  constructor
  · intro hall
    obtain ⟨d, ρ₀, hρ₀, hirr₀⟩ := exists_isIrreducibleProjectiveRep_finite α₀ hchar
    obtain ⟨hirrH, hdim⟩ := hall hclass₀ hρ₀ hirr₀
    have hidx_eq : (skewPairingRadical α₀).index =
        (skewPairingRadical (fun x y : H ↦ α₀ x y)).index :=
      (abelian_restriction_isIrreducible_iff H hchar hρ₀ hirr₀).mp hirrH
    rw [index_skewPairingRadical_bilinearCocycleOfMatrix p hr C, hrH] at hidx_eq
    have hrk : 2 * C.rank = 2 * rH := Nat.pow_right_injective hp_lt hidx_eq
    rw [finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr C hρ₀ hirr₀] at hdim
    have hCn : C.rank = n := Nat.pow_right_injective hp_lt hdim
    exact ⟨by omega, hCn⟩
  · rintro ⟨rfl, hCn⟩ α _ hα V _ _ ρ hρ hirr
    have _ : Module.Finite ℂ V := module_finite_of_isIrreducibleProjectiveRep hρ hirr
    have hradG : skewPairingRadical α = skewPairingRadical α₀ := by
      ext g
      simp only [mem_skewPairingRadical, skewPairing_eq_of_class_eq α α₀ (hα.trans hclass₀.symm)]
    have hradH := skewPairingRadical_subtype_eq_of_class_eq H α α₀ (hα.trans hclass₀.symm)
    have hidxG : (skewPairingRadical α).index = p ^ (2 * rH) := by
      rw [hradG, index_skewPairingRadical_bilinearCocycleOfMatrix, hCn]
    have hidxH : (skewPairingRadical (fun x y : H ↦ α x y)).index = p ^ (2 * rH) := by
      rw [hradH, hrH]
    refine ⟨(abelian_restriction_isIrreducible_iff H hchar hρ hirr).mpr
      (hidxG.trans hidxH.symm), ?_⟩
    have hsq := finrank_sq_eq_index_skewPairingRadical hρ hirr
    have hidxG' : (let _ := hρ.isFactorSet; skewPairingRadical α).index = p ^ (2 * rH) := by
      convert hidxG
    rw [hidxG', mul_comm 2 rH, pow_mul] at hsq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

/-- Rank characterization of `RestrictsDistinctIrreps p H (p ^ (n + 1)) p c` for an index-`p`
subgroup `H` with radical index `p ^ (2 * rH)`. -/
theorem primeSplit_restriction_iff_rank_of_prime_index (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s)) (hH : H.index = p)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) {rH n : ℕ}
    (hrH : (skewPairingRadical
      (fun x y : H ↦
        bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y)).index =
      p ^ (2 * rH)) :
    RestrictsDistinctIrreps p H (p ^ (n + 1)) p c ↔
      (rH = n ∧ (schurMultiplierBilinearMatrixEquiv p hr c).rank = n + 1) := by
  let C := schurMultiplierBilinearMatrixEquiv p hr c
  let α₀ := bilinearCocycleOfMatrix p hr C
  have hclass₀ := cohomologyClass_bilinearCocycleOfMatrix p hr c
  have (k : Fin t) : NeZero (p ^ r k) := ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  have hchar : (Nat.card (AbelianPProd p r s) : ℂ) ≠ 0 := natCard_AbelianPProd_cast_ne_zero p r s
  have hp_lt : 1 < p := Nat.Prime.one_lt Fact.out
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  constructor
  · intro hall
    obtain ⟨d, ρ₀, hρ₀, hirr₀⟩ := exists_isIrreducibleProjectiveRep_finite α₀ hchar
    obtain ⟨hdim, W, _, _, ρ_i, hρi, _, heqv⟩ := hall hclass₀ hρ₀ hirr₀
    have hfin := finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr C hρ₀ hirr₀
    have hCn : C.rank = n + 1 := Nat.pow_right_injective hp_lt (hfin.symm.trans hdim)
    have hW_fin : Module.Finite ℂ W :=
      module_finite_of_isIrreducibleProjectiveRep (hρi ⟨0, hp_pos⟩).1 (hρi ⟨0, hp_pos⟩).2
    have hW_sq := finrank_sq_eq_index_skewPairingRadical (hρi ⟨0, hp_pos⟩).1 (hρi ⟨0, hp_pos⟩).2
    have hidxH : (let _ := (hρi ⟨0, hp_pos⟩).1.isFactorSet
        skewPairingRadical (fun x y : H ↦ α₀ x y)).index = p ^ (2 * rH) := by convert hrH
    rw [hidxH, mul_comm 2 rH, pow_mul] at hW_sq
    have hW_dim : Module.finrank ℂ W = p ^ rH := Nat.pow_left_injective (by decide : 2 ≠ 0) hW_sq
    obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heqv
    have hdim_sum : Module.finrank ℂ (Fin d → ℂ) = p * Module.finrank ℂ W := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hpow_eq : p ^ (rH + 1) = p ^ (n + 1) := by rw [pow_succ', ← hW_dim, ← hdim_sum, hdim]
    have hrHn : rH = n := by have := Nat.pow_right_injective hp_lt hpow_eq; omega
    exact ⟨hrHn, hCn⟩
  · rintro ⟨rfl, hCn⟩ α _ hα V _ _ ρ hρ hirr
    have _ : Module.Finite ℂ V := module_finite_of_isIrreducibleProjectiveRep hρ hirr
    have hradG : skewPairingRadical α = skewPairingRadical α₀ := by
      ext g
      simp only [mem_skewPairingRadical, skewPairing_eq_of_class_eq α α₀ (hα.trans hclass₀.symm)]
    have hradH := skewPairingRadical_subtype_eq_of_class_eq H α α₀ (hα.trans hclass₀.symm)
    have hidxG : (let _ := hρ.isFactorSet; skewPairingRadical α).index = p ^ (2 * (rH + 1)) := by
      convert (by rw [hradG, index_skewPairingRadical_bilinearCocycleOfMatrix, hCn] :
        (skewPairingRadical α).index = p ^ (2 * (rH + 1)))
    have hsq := finrank_sq_eq_index_skewPairingRadical hρ hirr
    rw [hidxG, mul_comm 2 (rH + 1), pow_mul] at hsq
    refine ⟨Nat.pow_left_injective (by decide : 2 ≠ 0) hsq, ?_⟩
    have hp_prime : Nat.Prime H.index := hH.symm ▸ (Fact.out : Nat.Prime p)
    rcases abelian_restriction_of_prime_index H hchar hρ hirr hp_prime with
      ⟨_, hidx_eq⟩ | ⟨_, W₀, hW₀, g, _, hσ₀, hirr_σ₀, _, _, _, hg_dist, heqv⟩
    · exfalso
      have hidxH : (let _ := hρ.isFactorSet
          skewPairingRadical (fun x y : H ↦ α x y)).index = p ^ (2 * rH) := by
        convert (by rw [hradH, hrH] :
          (skewPairingRadical (fun x y : H ↦ α x y)).index = p ^ (2 * rH))
      rw [hidxG, hidxH] at hidx_eq
      have := Nat.pow_right_injective hp_lt hidx_eq; omega
    · let g' : Fin p → AbelianPProd p r s := fun j ↦ g (j.cast hH.symm)
      refine ⟨W₀, inferInstance, inferInstance,
        fun j ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g' j),
        fun j ↦ ⟨isProjectiveRep_conjProjectiveRep hσ₀ (g' j),
          (isIrreducibleProjectiveRep_conjProjectiveRep_iff α _ (g' j)).mpr hirr_σ₀⟩,
        fun j₁ j₂ hj ↦ hg_dist _ _ (fun heq ↦ hj (Fin.ext (by simpa using congrArg Fin.val heq))),
        heqv.trans (isLinearlyProjectiveEquiv_iff.mpr ⟨{
          toLinearEquiv := {
            toFun f j := f (j.cast hH.symm), map_add' _ _ := rfl, map_smul' _ _ := rfl,
            invFun f j := f (j.cast hH), left_inv _ := rfl, right_inv _ := rfl }
          map_apply' _ _ := rfl }⟩)⟩

/-- Transport `Nat.card` on bilinear cohomology classes to matrices over `ZMod p`. -/
theorem natCard_bilinear_eq_matrix (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (P : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) → Prop)
    (Q : Matrix (Fin t) (Fin s) (ZMod p) → Prop)
    (hiff : ∀ c, P c ↔ Q (schurMultiplierBilinearMatrixEquiv p hr c)) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) // P c } =
      Nat.card { C : Matrix (Fin t) (Fin s) (ZMod p) // Q C } := by
  let eEquiv : { c // P c } ≃ { C // Q C } :=
    { toFun c := ⟨schurMultiplierBilinearMatrixEquiv p hr c.1, (hiff c.1).mp c.2⟩
      invFun C := ⟨(schurMultiplierBilinearMatrixEquiv p hr).symm C.1,
        (hiff _).mpr (by simpa only [AddEquiv.apply_symm_apply] using C.2)⟩
      left_inv c := Subtype.ext ((schurMultiplierBilinearMatrixEquiv p hr).symm_apply_apply c.1)
      right_inv C :=
        Subtype.ext ((schurMultiplierBilinearMatrixEquiv p hr).apply_symm_apply C.1) }
  exact Nat.card_congr eEquiv

/-- **Theorem `\label{indexp}` (1)(i)** (Form `(X)`, irreducible restriction): for `1 ≤ t`,
`i : Fin t`, and `n ≤ min (t - 1) s`, there are `p ^ n * Z p (t - 1) s n` bilinear cohomology
classes `[α]` such that every `ρ ∈ Irr^α(G)` restricts irreducibly to `formXSubgroup p hr i`
with dimension `p ^ n`. -/
theorem indexp_formX_irreducible (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (i : Fin t) {n : ℕ} (hn : n ≤ min (t - 1) s) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsIrreducible p (formXSubgroup (s := s) p hr i) (p ^ n) c } =
      p ^ n * Z p (t - 1) s n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipFin ht i) id).rank = n ∧ C.rank = n)
    fun c ↦ irred_restriction_iff_rank p hr (formXSubgroup (s := s) p hr i) c
      (index_skewPairingRadical_formXSubgroup p hr ht i _)]
  exact natCard_matrix_skipRow_rank_eq p ht i n (hn.trans (min_le_left _ _))

/-- **Theorem `\label{indexp}` (1)(ii)** (Form `(X)`, prime splitting): for `1 ≤ t`,
`i : Fin t`, and `n < min s t`, there are `p ^ n * (p ^ (s - n) - 1) * Z p (t - 1) s n` bilinear
cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` has dimension `p ^ (n + 1)` and `ρ|_H`
splits into `p` pairwise inequivalent irreducible `α|_{H×H}`-representations. -/
theorem indexp_formX_split (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (i : Fin t) {n : ℕ} (hn : n < min s t) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formXSubgroup (s := s) p hr i) (p ^ (n + 1)) p c } =
      p ^ n * (p ^ (s - n) - 1) * Z p (t - 1) s n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipFin ht i) id).rank = n ∧ C.rank = n + 1)
    fun c ↦ primeSplit_restriction_iff_rank_of_prime_index p hr
      (formXSubgroup (s := s) p hr i) (index_formXSubgroup p hr i) c
      (index_skewPairingRadical_formXSubgroup p hr ht i _)]
  have hnt : n ≤ t - 1 := by have := lt_of_lt_of_le hn (min_le_right s t); omega
  exact natCard_matrix_skipRow_rank_add_one p ht i n hnt

/-- **Theorem `\label{indexp}` (2)(i)** (Form `(Y)`, irreducible restriction): for `1 ≤ s`,
`j : Fin s`, and `n ≤ min t (s - 1)`, there are `p ^ n * Z p t (s - 1) n` bilinear cohomology
classes `[α]` such that every `ρ ∈ Irr^α(G)` restricts irreducibly to `formYSubgroup p r s j`
with dimension `p ^ n`. -/
theorem indexp_formY_irreducible (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (hs : 1 ≤ s) (j : Fin s) {n : ℕ} (hn : n ≤ min t (s - 1)) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsIrreducible p (formYSubgroup p r s j) (p ^ n) c } =
      p ^ n * Z p t (s - 1) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix id (skipFin hs j)).rank = n ∧ C.rank = n)
    fun c ↦ irred_restriction_iff_rank p hr (formYSubgroup p r s j) c
      (index_skewPairingRadical_formYSubgroup p hr hs j _)]
  exact natCard_matrix_skipCol_rank_eq p hs j n (hn.trans (min_le_left _ _))

/-- **Theorem `\label{indexp}` (2)(ii)** (Form `(Y)`, prime splitting): for `1 ≤ s`,
`j : Fin s`, and `n < min s t`, there are `p ^ n * (p ^ (t - n) - 1) * Z p t (s - 1) n` bilinear
cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` has dimension `p ^ (n + 1)` and `ρ|_H`
splits into `p` pairwise inequivalent irreducible `α|_{H×H}`-representations. -/
theorem indexp_formY_split (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (hs : 1 ≤ s) (j : Fin s) {n : ℕ} (hn : n < min s t) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formYSubgroup p r s j) (p ^ (n + 1)) p c } =
      p ^ n * (p ^ (t - n) - 1) * Z p t (s - 1) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix id (skipFin hs j)).rank = n ∧ C.rank = n + 1)
    fun c ↦ primeSplit_restriction_iff_rank_of_prime_index p hr
      (formYSubgroup p r s j) (index_formYSubgroup p r s j) c
      (index_skewPairingRadical_formYSubgroup p hr hs j _)]
  exact natCard_matrix_skipCol_rank_add_one p hs j n (lt_of_lt_of_le hn (min_le_right s t)).le

/-- **Theorem `\label{indexp}`** (`Proj_Abelian.tex`, lines 850–1026): combined statement of
`(1)(i)–(ii)` (Form `(X)`) and `(2)(i)–(ii)` (Form `(Y)`). -/
theorem indexp (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
    (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (∀ (i : Fin t),
      let H := formXSubgroup (s := s) p hr i
      (∀ n ≤ min (t - 1) s,
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsIrreducible p H (p ^ n) c } = p ^ n * Z p (t - 1) s n) ∧
      (∀ n < min s t,
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 1)) p c } =
          p ^ n * (p ^ (s - n) - 1) * Z p (t - 1) s n)) ∧
    (∀ (j : Fin s),
      let H := formYSubgroup p r s j
      (∀ n ≤ min t (s - 1),
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsIrreducible p H (p ^ n) c } = p ^ n * Z p t (s - 1) n) ∧
      (∀ n < min s t,
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 1)) p c } =
          p ^ n * (p ^ (t - n) - 1) * Z p t (s - 1) n)) :=
  ⟨fun i ↦ ⟨fun _ hn ↦ indexp_formX_irreducible p hr ht i hn,
      fun _ hn ↦ indexp_formX_split p hr ht i hn⟩,
   fun j ↦ ⟨fun _ hn ↦ indexp_formY_irreducible p hr hs j hn,
      fun _ hn ↦ indexp_formY_split p hr hs j hn⟩⟩

end RadicalIndexForms

end Papers.arxiv_2311_11049
