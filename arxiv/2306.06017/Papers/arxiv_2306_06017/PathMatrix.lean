module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Elise Dettling, Darren B. Parker, "The
   Lights Out Game on Directed Graphs", arXiv:2306.06017, https://arxiv.org/abs/2306.06017v1, DOI:
   https://doi.org/10.2140/involve.2026.19.33. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2306_06017.RowOperations

/-!
# Directed-Path Digraphs and Fibonacci Row Reduction of Path System Matrices

This module formalizes directed-path digraphs and the tridiagonal path system matrix determinant
theory (including the explicit elementary row-reduction proof to upper-triangular echelon form)
from Section 5 of T. Elise Dettling and Darren B. Parker, *The Lights Out Game
on Directed Graphs* (`arXiv:2306.06017v1`), verified under standard Lean axioms inside
`namespace Papers.arxiv_2306_06017`:

1. **Directed-path digraphs**:
   `IsDirectedPathDigraph` characterizing digraphs whose vertex set admits an enumeration
   `v : Fin n ≃ V` with `(v i, v j)` an arc if and only if `(i : ℕ) + 1 = (j : ℕ)`, together with
   orientation (`IsDirectedPathDigraph.isOriented`), looplessness
   (`IsDirectedPathDigraph.isLoopless`), and isomorphism invariance
   (`isDirectedPathDigraph_iff_of_iso`).
2. **Tridiagonal path system matrices and Laplace recurrence**:
   `pathSystemMatrix` defining the `n × n` tridiagonal matrix `A_n` with `1` on the main diagonal
   except `2` at `(n - 1, n - 1)`, `1` on the superdiagonal, `-1` on the subdiagonal, and `0`
   elsewhere, together with ring-homomorphism transport (`map_pathSystemMatrix`,
   `mapMatrix_pathSystemMatrix`), principal submatrix shift (`submatrix_succ_pathSystemMatrix`),
   and second-order Laplace recurrence (`det_pathSystemMatrix_add_two`).
3. **Explicit row-reduction proof of the Fibonacci determinant**:
   `pathRowReduceStep`, `pathRowReduceAux`, and `pathRowReduce` executing the paper's elementary
   row operations (`scaleRow` by `-1`, `swapRows`, and `addRowMultiple` by `-F_{k+2}`), proving
   determinant invariance (`det_pathRowReduceStep`, `det_pathRowReduce`), intermediate echelon row
   invariants (`pathRowReduceAux_apply_of_lt`, `pathRowReduceAux_apply_pivot`), upper
   triangularity (`isUpperTriangular_pathRowReduce`), diagonal evaluation
   (`pathRowReduce_diag_of_lt`, `pathRowReduce_diag_of_succ_eq`), the Fibonacci determinant
   identities (`det_pathRowReduce_eq_fib`, `det_pathSystemMatrix_eq_fib`, `det_pathSystemMatrix`),
   and modular invertibility over `ZMod k` (`isUnit_pathSystemMatrix_zmod_iff`).

## Main declarations

- `Papers.arxiv_2306_06017.IsDirectedPathDigraph`,
  `Papers.arxiv_2306_06017.IsDirectedPathDigraph.isOriented`,
  `Papers.arxiv_2306_06017.IsDirectedPathDigraph.isLoopless`,
  `Papers.arxiv_2306_06017.isDirectedPathDigraph_iff_of_iso`
- `Papers.arxiv_2306_06017.pathSystemMatrix`,
  `Papers.arxiv_2306_06017.map_pathSystemMatrix`,
  `Papers.arxiv_2306_06017.mapMatrix_pathSystemMatrix`,
  `Papers.arxiv_2306_06017.det_pathSystemMatrix_ring`,
  `Papers.arxiv_2306_06017.submatrix_succ_pathSystemMatrix`,
  `Papers.arxiv_2306_06017.det_pathSystemMatrix_add_two`
- `Papers.arxiv_2306_06017.pathRowReduceStep`, `Papers.arxiv_2306_06017.det_pathRowReduceStep`,
  `Papers.arxiv_2306_06017.pathRowReduceAux`, `Papers.arxiv_2306_06017.pathRowReduce`,
  `Papers.arxiv_2306_06017.det_pathRowReduce`,
  `Papers.arxiv_2306_06017.isUpperTriangular_pathRowReduce`,
  `Papers.arxiv_2306_06017.pathRowReduce_diag_of_lt`,
  `Papers.arxiv_2306_06017.pathRowReduce_diag_of_succ_eq`,
  `Papers.arxiv_2306_06017.det_pathSystemMatrix_eq_fib`,
  `Papers.arxiv_2306_06017.det_pathSystemMatrix`,
  `Papers.arxiv_2306_06017.isUnit_pathSystemMatrix_zmod_iff`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 5, Definition (`line 226`): `IsDirectedPathDigraph`,
    `IsDirectedPathDigraph.isOriented`, `IsDirectedPathDigraph.isLoopless`,
    `isDirectedPathDigraph_iff_of_iso`.
  - Section 5, matrix `A_n` and Lemma 5.1 (`\label{fiblem}`, `lines 232–291`), using
    Proposition 2.2 (`\label{Brownprop}`, `lines 98–106`):
    `pathSystemMatrix`, `pathRowReduceStep`, `det_pathRowReduceStep`, `pathRowReduceAux`,
    `pathRowReduceAux_apply_pivot`, `pathRowReduce`, `det_pathRowReduce`,
    `isUpperTriangular_pathRowReduce`, `det_pathSystemMatrix_eq_fib`, `det_pathSystemMatrix`,
    `isUnit_pathSystemMatrix_zmod_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function Relation
open scoped Matrix

/-! ### 1. Directed-Path Digraphs -/

section DirectedPathDigraph
variable {V W : Type*}

/-- A digraph `D` on `V` is a directed path (`IsDirectedPathDigraph D`) if its vertices admit an
enumeration `v : Fin n ≃ V` such that `(v i, v j)` is an arc of `D` if and only if
`(i : ℕ) + 1 = (j : ℕ)`. -/
def IsDirectedPathDigraph (D : Digraph V) : Prop :=
  ∃ (n : ℕ) (v : Fin n ≃ V), ∀ i j : Fin n, D.Adj (v i) (v j) ↔ (i : ℕ) + 1 = (j : ℕ)

/-- Definitional unfolding of `IsDirectedPathDigraph`. -/
lemma isDirectedPathDigraph_def (D : Digraph V) :
    IsDirectedPathDigraph D =
      ∃ (n : ℕ) (v : Fin n ≃ V),
        ∀ i j : Fin n, D.Adj (v i) (v j) ↔ (i : ℕ) + 1 = (j : ℕ) := by rfl

@[grind =] theorem isDirectedPathDigraph_iff {D : Digraph V} :
    IsDirectedPathDigraph D ↔
      ∃ (n : ℕ) (v : Fin n ≃ V),
        ∀ i j : Fin n, D.Adj (v i) (v j) ↔ (i : ℕ) + 1 = (j : ℕ) := by rfl

/-- Every directed-path digraph is oriented (asymmetric). -/
theorem IsDirectedPathDigraph.isOriented {D : Digraph V} (h : IsDirectedPathDigraph D) :
    D.IsOriented := by
  rw [isOriented_iff]
  obtain ⟨n, v, hv⟩ := isDirectedPathDigraph_iff.mp h
  intro x y hxy hyx
  obtain ⟨i, rfl⟩ := v.surjective x
  obtain ⟨j, rfl⟩ := v.surjective y
  have hij : (i : ℕ) + 1 = (j : ℕ) := (hv i j).mp hxy
  have hji : (j : ℕ) + 1 = (i : ℕ) := (hv j i).mp hyx
  omega

/-- Every directed-path digraph is loopless. -/
theorem IsDirectedPathDigraph.isLoopless {D : Digraph V} (h : IsDirectedPathDigraph D) :
    D.IsLoopless :=
  h.isOriented.isLoopless

private lemma isDirectedPathDigraph_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (h : IsDirectedPathDigraph D) : IsDirectedPathDigraph E := by
  obtain ⟨n, v, hv⟩ := isDirectedPathDigraph_iff.mp h
  refine isDirectedPathDigraph_iff.mpr ⟨n, v.trans φ.toEquiv, fun i j ↦ ?_⟩
  simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  exact φ.map_rel_iff.trans (hv i j)

/-- Digraph isomorphisms preserve and reflect `IsDirectedPathDigraph`. -/
theorem isDirectedPathDigraph_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsDirectedPathDigraph D ↔ IsDirectedPathDigraph E :=
  ⟨isDirectedPathDigraph_of_iso φ, isDirectedPathDigraph_of_iso φ.symm⟩

end DirectedPathDigraph

/-! ### 2. Tridiagonal Path System Matrices -/

section PathSystemMatrix

/-- The `n × n` tridiagonal system matrix `A_n` over a ring `R` associated with a directed-path
minimum feedback arc set in a strongly connected tournament: main-diagonal entries are `1` except
at the bottom-right entry `(n - 1, n - 1)` where the entry is `2`, superdiagonal entries
`(i, i + 1)` are `1`, subdiagonal entries `(i + 1, i)` are `-1`, and all remaining entries are `0`.
-/
def pathSystemMatrix (n : ℕ) (R : Type*) [Ring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = (j : ℕ) then
      if (i : ℕ) + 1 = n then 2 else 1
    else if (i : ℕ) + 1 = (j : ℕ) then 1
    else if (j : ℕ) + 1 = (i : ℕ) then -1
    else 0

/-- Definitional unfolding of `pathSystemMatrix`. -/
lemma pathSystemMatrix_def (n : ℕ) (R : Type*) [Ring R] :
    pathSystemMatrix n R =
      Matrix.of fun i j : Fin n ↦
        if (i : ℕ) = (j : ℕ) then
          if (i : ℕ) + 1 = n then 2 else 1
        else if (i : ℕ) + 1 = (j : ℕ) then 1
        else if (j : ℕ) + 1 = (i : ℕ) then -1
        else 0 := by rfl

@[simp] theorem pathSystemMatrix_apply (n : ℕ) (R : Type*) [Ring R] (i j : Fin n) :
    pathSystemMatrix n R i j =
      if (i : ℕ) = (j : ℕ) then
        if (i : ℕ) + 1 = n then 2 else 1
      else if (i : ℕ) + 1 = (j : ℕ) then 1
      else if (j : ℕ) + 1 = (i : ℕ) then -1
      else 0 := by rfl

/-- Mapping a ring homomorphism entrywise over `pathSystemMatrix n R` yields
`pathSystemMatrix n S`. -/
theorem map_pathSystemMatrix {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) :
    (pathSystemMatrix n R).map f = pathSystemMatrix n S := by
  ext i j
  simp only [Matrix.map_apply, pathSystemMatrix_apply]
  split_ifs
  exacts [map_ofNat f 2, map_one f, map_one f, by rw [map_neg, map_one], map_zero f]

/-- `RingHom.mapMatrix` transports `pathSystemMatrix n R` to `pathSystemMatrix n S`. -/
theorem mapMatrix_pathSystemMatrix {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) :
    f.mapMatrix (pathSystemMatrix n R) = pathSystemMatrix n S :=
  map_pathSystemMatrix f n

/-- Over any commutative ring `R`, `(pathSystemMatrix n R).det` is the integer cast of
`(pathSystemMatrix n ℤ).det`. -/
theorem det_pathSystemMatrix_ring (n : ℕ) (R : Type*) [CommRing R] :
    (pathSystemMatrix n R).det = ((pathSystemMatrix n ℤ).det : R) := by
  rw [← mapMatrix_pathSystemMatrix (Int.castRingHom R) n, ← RingHom.map_det,
    Int.coe_castRingHom]

/-- Deleting row `0` and column `0` of `pathSystemMatrix (n + 1) R` yields `pathSystemMatrix n R`.
-/
@[simp] theorem submatrix_succ_pathSystemMatrix (n : ℕ) (R : Type*) [Ring R] :
    (pathSystemMatrix (n + 1) R).submatrix Fin.succ Fin.succ = pathSystemMatrix n R := by
  ext i j
  simp only [Matrix.submatrix_apply, pathSystemMatrix_apply, Fin.val_succ, add_left_inj]

/-- Second-order Fibonacci recurrence for the determinants of `pathSystemMatrix`:
`(pathSystemMatrix (n + 2) R).det = (pathSystemMatrix (n + 1) R).det + (pathSystemMatrix n R).det`.
-/
theorem det_pathSystemMatrix_add_two (n : ℕ) (R : Type*) [CommRing R] :
    (pathSystemMatrix (n + 2) R).det =
      (pathSystemMatrix (n + 1) R).det + (pathSystemMatrix n R).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hA00 : pathSystemMatrix (n + 2) R 0 0 = 1 := by
    rw [pathSystemMatrix_apply]
    split_ifs with h1 h2
    · exfalso; simp only [Fin.val_zero] at h2; omega
    · rfl
    all_goals exact (h1 rfl).elim
  have hA01 : pathSystemMatrix (n + 2) R 0 (Fin.succ 0) = 1 := by simp
  have htail : (∑ x : Fin n, (-1 : R) ^ (x.succ.succ : ℕ) *
      pathSystemMatrix (n + 2) R 0 x.succ.succ *
        ((pathSystemMatrix (n + 2) R).submatrix Fin.succ x.succ.succ.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hzero : pathSystemMatrix (n + 2) R 0 x.succ.succ = 0 := by
      rw [pathSystemMatrix_apply]
      split_ifs with h1 h2 h3 h4 <;>
        first | rfl | (exfalso; simp only [Fin.val_zero, Fin.val_succ] at *; omega)
    rw [hzero, mul_zero, zero_mul]
  have hsub0 : (pathSystemMatrix (n + 2) R).submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
      pathSystemMatrix (n + 1) R := by ext i j; simp
  let B := (pathSystemMatrix (n + 2) R).submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove
  have hBdet : B.det = -(pathSystemMatrix n R).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hB00 : B 0 0 = -1 := by simp [B]
    have hBtail : (∑ x : Fin n, (-1 : R) ^ (x.succ : ℕ) * B x.succ 0 *
        (B.submatrix x.succ.succAbove Fin.succ).det) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hzero : B x.succ 0 = 0 := by
        change pathSystemMatrix (n + 2) R x.succ.succ ((Fin.succ 0).succAbove 0) = 0
        rw [Fin.succ_succAbove_zero, pathSystemMatrix_apply]
        split_ifs with h1 h2 h3 h4 <;>
          first | rfl | (exfalso; simp only [Fin.val_zero, Fin.val_succ] at *; omega)
      rw [hzero, mul_zero, zero_mul]
    have hBsub : B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = pathSystemMatrix n R := by
      ext i j
      dsimp only [B]
      simp only [Fin.zero_succAbove, Matrix.submatrix_apply, Fin.succ_succAbove_succ]
      change (pathSystemMatrix (n + 2) R).submatrix Fin.succ Fin.succ i.succ j.succ = _
      rw [submatrix_succ_pathSystemMatrix (n + 1) R]
      exact congrFun (congrFun (submatrix_succ_pathSystemMatrix n R) i) j
    rw [hBtail, add_zero, hB00, hBsub]; simp
  rw [htail, add_zero, hA00, hsub0, hA01]
  change (-1 : R) ^ (0 : ℕ) * 1 * (pathSystemMatrix (n + 1) R).det +
      (-1 : R) ^ (Fin.succ (0 : Fin (n + 1)) : ℕ) * 1 * B.det =
    (pathSystemMatrix (n + 1) R).det + (pathSystemMatrix n R).det
  rw [hBdet]
  simp

end PathSystemMatrix

/-! ### 3. Explicit Row-Reduction Proof of the Fibonacci Determinant -/

section PathRowReduction

/-- Single echelon elimination step at row index `k` (`k + 1 < n`) on an `n × n` matrix `M`:
scale row `k + 1` by `-1`, swap rows `k` and `k + 1`, and add `-(Nat.fib (k + 2) : R)` times the
new row `k` to row `k + 1`. -/
noncomputable def pathRowReduceStep {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (hk : k + 1 < n)
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  addRowMultiple
    (swapRows (scaleRow M ⟨k + 1, hk⟩ (-1 : R)) ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)
    ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (-(Nat.fib (k + 2) : R))

/-- Definitional unfolding of `pathRowReduceStep`. -/
lemma pathRowReduceStep_def {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (hk : k + 1 < n)
    (M : Matrix (Fin n) (Fin n) R) :
    pathRowReduceStep k hk M =
      addRowMultiple
        (swapRows (scaleRow M ⟨k + 1, hk⟩ (-1 : R)) ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)
        ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (-(Nat.fib (k + 2) : R)) := by rfl

private lemma pathRowReduceStep_apply_pivot {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (hk : k + 1 < n) (M : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    pathRowReduceStep k hk M ⟨k, Nat.lt_of_succ_lt hk⟩ j = -M ⟨k + 1, hk⟩ j := by
  have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by simp
  rw [pathRowReduceStep_def, addRowMultiple_apply_of_ne _ hne, swapRows_apply_left,
    scaleRow_apply_same, smul_eq_mul]
  ring

private lemma pathRowReduceStep_apply_succ {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (hk : k + 1 < n) (M : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    pathRowReduceStep k hk M ⟨k + 1, hk⟩ j =
      M ⟨k, Nat.lt_of_succ_lt hk⟩ j + (Nat.fib (k + 2) : R) * M ⟨k + 1, hk⟩ j := by
  have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by simp
  rw [pathRowReduceStep_def, addRowMultiple_apply_same, swapRows_apply_right,
    swapRows_apply_left, scaleRow_apply_of_ne _ hne, scaleRow_apply_same, smul_eq_mul,
    smul_eq_mul]
  ring

private lemma pathRowReduceStep_apply_of_ne {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (hk : k + 1 < n) (M : Matrix (Fin n) (Fin n) R) {i : Fin n} (hi₀ : (i : ℕ) ≠ k)
    (hi₁ : (i : ℕ) ≠ k + 1) (j : Fin n) :
    pathRowReduceStep k hk M i j = M i j := by
  have hne₀ : i ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.val_ne_iff.mp hi₀
  have hne₁ : i ≠ ⟨k + 1, hk⟩ := Fin.val_ne_iff.mp hi₁
  rw [pathRowReduceStep_def, addRowMultiple_apply_of_ne _ hne₁,
    swapRows_apply_of_ne _ hne₀ hne₁, scaleRow_apply_of_ne _ hne₁]

/-- Each row-reduction step `pathRowReduceStep` preserves the determinant: scaling by `-1` negates
the determinant, swapping the two rows negates it again, and adding a multiple of row `k` to row
`k + 1` leaves it unchanged. -/
theorem det_pathRowReduceStep {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (hk : k + 1 < n)
    (M : Matrix (Fin n) (Fin n) R) :
    (pathRowReduceStep k hk M).det = M.det := by
  have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by simp
  rw [pathRowReduceStep_def, det_addRowMultiple _ hne.symm, det_swapRows _ hne, det_scaleRow]
  ring

/-- Prefix iteration of `pathRowReduceStep` on `pathSystemMatrix n R` for `0 ≤ t ≤ n - 1` steps. -/
noncomputable def pathRowReduceAux (n : ℕ) (R : Type*) [CommRing R] :
    ∀ t : ℕ, t ≤ n - 1 → Matrix (Fin n) (Fin n) R
  | 0, _ => pathSystemMatrix n R
  | t + 1, ht =>
    pathRowReduceStep t (by omega) (pathRowReduceAux n R t (Nat.le_of_succ_le ht))

@[simp] theorem pathRowReduceAux_zero (n : ℕ) (R : Type*) [CommRing R] (h0 : 0 ≤ n - 1) :
    pathRowReduceAux n R 0 h0 = pathSystemMatrix n R := by rfl

/-- Step unfolding of `pathRowReduceAux` at `t + 1 ≤ n - 1`. -/
theorem pathRowReduceAux_succ (n : ℕ) (R : Type*) [CommRing R] (t : ℕ) (ht : t + 1 ≤ n - 1) :
    pathRowReduceAux n R (t + 1) ht =
      pathRowReduceStep t (by omega) (pathRowReduceAux n R t (Nat.le_of_succ_le ht)) := by rfl

/-- Every stage `pathRowReduceAux n R t ht` has the same determinant as `pathSystemMatrix n R`. -/
theorem det_pathRowReduceAux (n : ℕ) (R : Type*) [CommRing R] (t : ℕ) (ht : t ≤ n - 1) :
    (pathRowReduceAux n R t ht).det = (pathSystemMatrix n R).det := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pathRowReduceAux_succ, det_pathRowReduceStep, ih]

/-- Rows strictly below index `t` (`t < i.1`) are untouched after `t` row-reduction steps. -/
theorem pathRowReduceAux_apply_of_gt (n : ℕ) (R : Type*) [CommRing R] {t : ℕ} (ht : t ≤ n - 1)
    {i : Fin n} (hi : t < (i : ℕ)) (j : Fin n) :
    pathRowReduceAux n R t ht i j = pathSystemMatrix n R i j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pathRowReduceAux_succ,
      pathRowReduceStep_apply_of_ne t _ _ (by omega) (by omega),
      ih (Nat.le_of_succ_le ht) (Nat.lt_of_succ_lt hi)]

/-- Rows strictly above index `t` (`i.1 < t`) equal the negation of row `i.1 + 1` of
`pathSystemMatrix n R`, hence have leading `1` on the diagonal and `0` below the diagonal. -/
theorem pathRowReduceAux_apply_of_lt (n : ℕ) (R : Type*) [CommRing R] {t : ℕ} (ht : t ≤ n - 1)
    {i : Fin n} (hi : (i : ℕ) < t) (j : Fin n) :
    pathRowReduceAux n R t ht i j = -pathSystemMatrix n R ⟨(i : ℕ) + 1, by omega⟩ j := by
  induction t with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [pathRowReduceAux_succ,
        pathRowReduceStep_apply_of_ne t _ _ (by omega) (by omega),
        ih (Nat.le_of_succ_le ht) hlt]
    · have hi_lt : t < n := by omega
      have hi_eq : i = ⟨t, hi_lt⟩ := Fin.ext heq
      have hidx : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) = ⟨t + 1, by omega⟩ :=
        Fin.ext (by simp [heq])
      calc pathRowReduceAux n R (t + 1) ht i j
          = pathRowReduceStep t (by omega)
              (pathRowReduceAux n R t (Nat.le_of_succ_le ht)) ⟨t, hi_lt⟩ j := by
              rw [pathRowReduceAux_succ, ← hi_eq]
        _ = -pathRowReduceAux n R t (Nat.le_of_succ_le ht) ⟨t + 1, by omega⟩ j :=
              pathRowReduceStep_apply_pivot t (by omega) _ j
        _ = -pathSystemMatrix n R ⟨t + 1, by omega⟩ j := by
              rw [pathRowReduceAux_apply_of_gt n R (Nat.le_of_succ_le ht) (Nat.lt_succ_self t)]
        _ = -pathSystemMatrix n R ⟨(i : ℕ) + 1, by omega⟩ j := by rw [hidx]

/-- Intermediate echelon row invariant: after `t` steps with `t + 1 < n`, row `t` of
`pathRowReduceAux n R t ht` has `(Nat.fib (t + 2) : R)` in column `t`, `(Nat.fib (t + 1) : R)` in
column `t + 1`, and `0` in all other columns. -/
theorem pathRowReduceAux_apply_pivot (n : ℕ) (R : Type*) [CommRing R] {t : ℕ} (ht : t ≤ n - 1)
    (htn : t + 1 < n) (j : Fin n) :
    pathRowReduceAux n R t ht ⟨t, by omega⟩ j =
      if (j : ℕ) = t then (Nat.fib (t + 2) : R)
      else if (j : ℕ) = t + 1 then (Nat.fib (t + 1) : R)
      else 0 := by
  induction t with
  | zero =>
    rw [pathRowReduceAux_zero, pathSystemMatrix_apply]
    change (if 0 = (j : ℕ) then if 0 + 1 = n then (2 : R) else 1
      else if 0 + 1 = (j : ℕ) then 1 else if (j : ℕ) + 1 = 0 then -1 else 0) = _
    split_ifs <;> first | contradiction | omega | simp
  | succ t ih =>
    rw [pathRowReduceAux_succ, pathRowReduceStep_apply_succ,
      ih (Nat.le_of_succ_le ht) (by omega),
      pathRowReduceAux_apply_of_gt n R (Nat.le_of_succ_le ht) (Nat.lt_succ_self t),
      pathSystemMatrix_apply]
    have hfib : (Nat.fib (t + 1 + 2) : R) = (Nat.fib (t + 1) : R) + (Nat.fib (t + 2) : R) := by
      rw [show t + 1 + 2 = (t + 1) + 2 from rfl, Nat.fib_add_two]
      push_cast; rfl
    rw [hfib]
    change (if (j : ℕ) = t then (Nat.fib (t + 2) : R)
        else if (j : ℕ) = t + 1 then (Nat.fib (t + 1) : R) else 0) +
      (Nat.fib (t + 2) : R) *
        (if t + 1 = (j : ℕ) then if t + 1 + 1 = n then 2 else 1
          else if t + 1 + 1 = (j : ℕ) then 1
          else if (j : ℕ) + 1 = t + 1 then -1 else 0) = _
    split_ifs <;> first | omega | ring

private lemma pathRowReduceAux_apply_last (n : ℕ) (R : Type*) [CommRing R] {t : ℕ} (ht : t ≤ n - 1)
    (htn : t + 1 = n) (j : Fin n) :
    pathRowReduceAux n R t ht ⟨t, by omega⟩ j =
      if (j : ℕ) = t then (Nat.fib (n + 2) : R) else 0 := by
  have hj_lt := j.isLt
  cases t with
  | zero =>
    subst htn
    rw [pathRowReduceAux_zero, pathSystemMatrix_apply]
    change (if 0 = (j : ℕ) then if 0 + 1 = 1 then (2 : R) else 1
      else if 0 + 1 = (j : ℕ) then 1 else if (j : ℕ) + 1 = 0 then -1 else 0) = _
    split_ifs <;> first | omega | simp [show Nat.fib 3 = 2 from rfl]
  | succ k =>
    rw [pathRowReduceAux_succ, pathRowReduceStep_apply_succ,
      pathRowReduceAux_apply_pivot n R (Nat.le_of_succ_le ht) (by omega),
      pathRowReduceAux_apply_of_gt n R (Nat.le_of_succ_le ht) (Nat.lt_succ_self k),
      pathSystemMatrix_apply]
    have hfib : (Nat.fib (n + 2) : R) =
        (Nat.fib (k + 1) : R) + (Nat.fib (k + 2) : R) * 2 := by
      have hn2 : n + 2 = k + 4 := by omega
      rw [hn2, Nat.fib_add_two (n := k + 2), Nat.fib_add_two (n := k + 1)]
      push_cast; ring
    rw [hfib]
    change (if (j : ℕ) = k then (Nat.fib (k + 2) : R)
        else if (j : ℕ) = k + 1 then (Nat.fib (k + 1) : R) else 0) +
      (Nat.fib (k + 2) : R) *
        (if k + 1 = (j : ℕ) then if k + 1 + 1 = n then 2 else 1
          else if k + 1 + 1 = (j : ℕ) then 1
          else if (j : ℕ) + 1 = k + 1 then -1 else 0) = _
    split_ifs <;> first | omega | ring

/-- Full row-reduced echelon form obtained after `n - 1` applications of `pathRowReduceStep` to
`pathSystemMatrix n R`. -/
noncomputable def pathRowReduce (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  pathRowReduceAux n R (n - 1) le_rfl

/-- Definitional unfolding of `pathRowReduce`. -/
lemma pathRowReduce_def (n : ℕ) (R : Type*) [CommRing R] :
    pathRowReduce n R = pathRowReduceAux n R (n - 1) le_rfl := by rfl

/-- `pathRowReduce n R` has the same determinant as `pathSystemMatrix n R`. -/
theorem det_pathRowReduce (n : ℕ) (R : Type*) [CommRing R] :
    (pathRowReduce n R).det = (pathSystemMatrix n R).det :=
  det_pathRowReduceAux n R (n - 1) le_rfl

/-- `pathRowReduce n R` is upper triangular for every `n : ℕ`. -/
theorem isUpperTriangular_pathRowReduce (n : ℕ) (R : Type*) [CommRing R] :
    (pathRowReduce n R).IsUpperTriangular := by
  intro i j hij
  have hij_val : (j : ℕ) < (i : ℕ) := hij
  have hi_lt := i.isLt
  rw [pathRowReduce_def]
  rcases Nat.lt_or_eq_of_le (show (i : ℕ) ≤ n - 1 by omega) with hlt | heq
  · rw [pathRowReduceAux_apply_of_lt n R le_rfl hlt, pathSystemMatrix_apply]
    change -(if (i : ℕ) + 1 = (j : ℕ) then if (i : ℕ) + 1 + 1 = n then (2 : R) else 1
      else if (i : ℕ) + 1 + 1 = (j : ℕ) then 1
      else if (j : ℕ) + 1 = (i : ℕ) + 1 then -1 else 0) = 0
    split_ifs <;> first | omega | ring
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext heq
    have htn : n - 1 + 1 = n := by omega
    rw [hi_eq, pathRowReduceAux_apply_last n R le_rfl htn]
    split_ifs <;> first | omega | rfl

/-- Diagonal entries strictly before the last row (`(i : ℕ) + 1 < n`) of `pathRowReduce n R` equal
`1`. -/
theorem pathRowReduce_diag_of_lt {n : ℕ} (R : Type*) [CommRing R] {i : Fin n}
    (hi : (i : ℕ) + 1 < n) :
    pathRowReduce n R i i = 1 := by
  rw [pathRowReduce_def, pathRowReduceAux_apply_of_lt n R le_rfl (by omega),
    pathSystemMatrix_apply]
  change -(if (i : ℕ) + 1 = (i : ℕ) then if (i : ℕ) + 1 + 1 = n then (2 : R) else 1
    else if (i : ℕ) + 1 + 1 = (i : ℕ) then 1
    else if (i : ℕ) + 1 = (i : ℕ) + 1 then -1 else 0) = 1
  split_ifs <;> first | omega | ring

/-- At the bottom-right entry (`(i : ℕ) + 1 = n`), `pathRowReduce n R i i` equals
`(Nat.fib (n + 2) : R)`. -/
theorem pathRowReduce_diag_of_succ_eq {n : ℕ} (R : Type*) [CommRing R] {i : Fin n}
    (hi : (i : ℕ) + 1 = n) :
    pathRowReduce n R i i = (Nat.fib (n + 2) : R) := by
  have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
  have htn : n - 1 + 1 = n := by omega
  rw [pathRowReduce_def, hi_eq, pathRowReduceAux_apply_last n R le_rfl htn]
  simp

/-- The determinant of the upper-triangular matrix `pathRowReduce n R` equals
`(Nat.fib (n + 2) : R)`. -/
theorem det_pathRowReduce_eq_fib (n : ℕ) (R : Type*) [CommRing R] :
    (pathRowReduce n R).det = (Nat.fib (n + 2) : R) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_pathRowReduce n R)]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.prod_eq_single (Fin.last m)]
    · exact pathRowReduce_diag_of_succ_eq R (by simp)
    · intro i _ hne
      have hi_lt : (i : ℕ) + 1 < m + 1 := by
        have := i.isLt
        have hval : (i : ℕ) ≠ m := Fin.val_ne_iff.mpr hne
        omega
      exact pathRowReduce_diag_of_lt R hi_lt
    · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Over any commutative ring `R` and for every `n : ℕ`, the determinant of `pathSystemMatrix n R`
equals `(Nat.fib (n + 2) : R)`. -/
theorem det_pathSystemMatrix_eq_fib (n : ℕ) (R : Type*) [CommRing R] :
    (pathSystemMatrix n R).det = (Nat.fib (n + 2) : R) := by
  rw [← det_pathRowReduce n R, det_pathRowReduce_eq_fib n R]

/-- For every `n : ℕ`, the integer determinant `(pathSystemMatrix n ℤ).det` equals the Fibonacci
number `Nat.fib (n + 2)`. -/
theorem det_pathSystemMatrix (n : ℕ) :
    (pathSystemMatrix n ℤ).det = (Nat.fib (n + 2) : ℤ) :=
  det_pathSystemMatrix_eq_fib n ℤ

/-- For all `m, k : ℕ`, the matrix `pathSystemMatrix m (ZMod k)` is invertible if and only if
`Nat.gcd k (Nat.fib (m + 2)) = 1`. -/
theorem isUnit_pathSystemMatrix_zmod_iff (m k : ℕ) :
    IsUnit (pathSystemMatrix m (ZMod k)) ↔ Nat.gcd k (Nat.fib (m + 2)) = 1 := by
  rw [isUnit_matrix_iff_isUnit_det, det_pathSystemMatrix_eq_fib, isUnit_natCast_zmod_iff_gcd_eq_one]

end PathRowReduction

end Papers.arxiv_2306_06017
