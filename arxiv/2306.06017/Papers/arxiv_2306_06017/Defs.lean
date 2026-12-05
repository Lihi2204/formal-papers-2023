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

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.ExpanderMixing

/-!
# Neighborhood Lights Out Games on Directed Graphs: Foundations and Linear Algebra

This module formalizes the foundational definitions and linear-algebraic winnability theory from
Sections 1 and 2 of T. Elise Dettling and Darren B. Parker, *The Lights Out Game on Directed
Graphs* (`arXiv:2306.06017v1`), verified under standard Lean axioms inside
`namespace Papers.arxiv_2306_06017`:

1. **Arc-induced subdigraphs**:
   `arcIncidentVerts` collecting all vertices incident as tail or head to an arc set
   `B : Set (V × V)`, and `arcInduced` restricting a digraph `D` to `B` on `arcIncidentVerts B`.
2. **Neighborhood `k`-lights out game**:
   single-vertex toggling `toggleVertex` on closed out-balls `{w | v = w ∨ D.Adj v w}`, aggregate
   `ZMod k`-weighted toggling `applyToggles`, winnability `IsWinnable`, equivalence with finite
   sequential `List.foldl` single-vertex toggles (`isWinnable_iff_exists_list_foldl` for
   `[NeZero k]`), and universal $k$-winnability `IsAlwaysWinnable` with digraph-isomorphism
   invariance (`isAlwaysWinnable_iff_of_iso`).
3. **Neighborhood matrix, linear-algebraic criteria, and transpose counterexample**:
   `neighborhoodMatrix`, `neighborhoodMatrix_eq_adjMatrix_add_one`, matrix-action identities
   `applyToggles_eq_add_vecMul` and `applyToggles_eq_add_transpose_mulVec`, compiling disproof of
   the un-transposed equation `N *ᵥ x = -b` on the loopless $3$-vertex digraph
   `errataPropTwoOneDigraph` (`errata_prop_two_one_counterexample`,
   `not_forall_isWinnable_iff_exists_mulVec_eq_neg`), sharp transpose and row-vector winnability
   characterizations (`isWinnable_iff_exists_transpose_mulVec_eq_neg`,
   `isWinnable_iff_exists_vecMul_eq_neg`), matrix and determinant unit characterizations of
   `IsAlwaysWinnable` (`isAlwaysWinnable_iff_isUnit_neighborhoodMatrix`,
   `isAlwaysWinnable_iff_isUnit_det_neighborhoodMatrix`) valid for every modulus `k : ℕ`, and the
   natural-cast unit criterion `isUnit_natCast_zmod_iff_gcd_eq_one`.

## Main declarations

- `Papers.arxiv_2306_06017.arcIncidentVerts`, `Papers.arxiv_2306_06017.arcInduced`,
  `Papers.arxiv_2306_06017.arcInduced_adj_of_subset`
- `Papers.arxiv_2306_06017.toggleVertex`, `Papers.arxiv_2306_06017.toggleVertex_comm`,
  `Papers.arxiv_2306_06017.applyToggles`, `Papers.arxiv_2306_06017.applyToggles_add`,
  `Papers.arxiv_2306_06017.applyToggles_neg_cancel`,
  `Papers.arxiv_2306_06017.applyToggles_single_one`
- `Papers.arxiv_2306_06017.IsWinnable`,
  `Papers.arxiv_2306_06017.isWinnable_iff_exists_list_foldl`,
  `Papers.arxiv_2306_06017.IsAlwaysWinnable`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_of_iso`
- `Papers.arxiv_2306_06017.neighborhoodMatrix`,
  `Papers.arxiv_2306_06017.neighborhoodMatrix_eq_adjMatrix_add_one`,
  `Papers.arxiv_2306_06017.applyToggles_eq_add_vecMul`,
  `Papers.arxiv_2306_06017.applyToggles_eq_add_transpose_mulVec`
- `Papers.arxiv_2306_06017.errataPropTwoOneDigraph`,
  `Papers.arxiv_2306_06017.isLoopless_errataPropTwoOneDigraph`,
  `Papers.arxiv_2306_06017.errata_prop_two_one_counterexample`,
  `Papers.arxiv_2306_06017.not_forall_isWinnable_iff_exists_mulVec_eq_neg`
- `Papers.arxiv_2306_06017.isWinnable_iff_exists_transpose_mulVec_eq_neg`,
  `Papers.arxiv_2306_06017.isWinnable_iff_exists_vecMul_eq_neg`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_isUnit_neighborhoodMatrix`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_isUnit_det_neighborhoodMatrix`,
  `Papers.arxiv_2306_06017.isUnit_natCast_zmod_iff_gcd_eq_one`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 1 (`lines 70, 74`): `arcIncidentVerts`, `arcInduced`, `toggleVertex`, `applyToggles`,
    `IsWinnable`, `isWinnable_iff_exists_list_foldl`, `IsAlwaysWinnable`,
    `isAlwaysWinnable_iff_of_iso`.
  - Section 2, Proposition 2.1 (`lines 78–86`): `neighborhoodMatrix`,
    `neighborhoodMatrix_eq_adjMatrix_add_one`, `applyToggles_eq_add_vecMul`,
    `applyToggles_eq_add_transpose_mulVec`, `isWinnable_iff_exists_transpose_mulVec_eq_neg`,
    `isWinnable_iff_exists_vecMul_eq_neg`, `isAlwaysWinnable_iff_isUnit_neighborhoodMatrix`,
    `isAlwaysWinnable_iff_isUnit_det_neighborhoodMatrix`, `isUnit_natCast_zmod_iff_gcd_eq_one`.

## Formalization Notes

1. **Proposition 2.1(1) transpose discrepancy (`Dettling-Parker_arXiv.tex`, lines 78–86,
   `arXiv:2306.06017v1`)**:
   Because `N = [a_{ij}]` has `a_{ij} = 1` when `i = j` or `(v_i, v_j) ∈ A(D)`, the net increment
   `∑_i a_{ij} x_i` at vertex `v_j` equals `(Nᵀ *ᵥ x) j = (x ᵥ* N) j`, rather than `(N *ᵥ x) j`.
   On the loopless $3$-vertex digraph `errataPropTwoOneDigraph` with arcs
   `{(0, 1), (1, 0), (0, 2)}` over `ZMod 2`, `errata_prop_two_one_counterexample` exhibits both a
   non-winnable labeling `b` for which `N *ᵥ x = -b` is solvable and a winnable labeling `b` for
   which `N *ᵥ x = -b` has no solution (`not_forall_isWinnable_iff_exists_mulVec_eq_neg`). The
   repaired characterizations are `isWinnable_iff_exists_transpose_mulVec_eq_neg` and
   `isWinnable_iff_exists_vecMul_eq_neg`. Proposition 2.1(2) holds as written since
   `IsUnit Nᵀ ↔ IsUnit N`.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function
open scoped Matrix

/-! ### Arc-Induced Subdigraphs -/

section ArcInduced
variable {V : Type*}

/-- The set of vertices incident as tail or head to at least one ordered pair in `B`. -/
def arcIncidentVerts (B : Set (V × V)) : Set V :=
  {u : V | ∃ w : V, (u, w) ∈ B ∨ (w, u) ∈ B}

/-- Definitional unfolding of `arcIncidentVerts`. -/
lemma arcIncidentVerts_def (B : Set (V × V)) :
    arcIncidentVerts B = {u : V | ∃ w : V, (u, w) ∈ B ∨ (w, u) ∈ B} := by rfl

@[simp, grind =] theorem mem_arcIncidentVerts_iff {B : Set (V × V)} {u : V} :
    u ∈ arcIncidentVerts B ↔ ∃ w : V, (u, w) ∈ B ∨ (w, u) ∈ B := by rfl

/-- The tail of any pair `(u, w) ∈ B` belongs to `arcIncidentVerts B`. -/
theorem mem_arcIncidentVerts_left {B : Set (V × V)} {u w : V} (h : (u, w) ∈ B) :
    u ∈ arcIncidentVerts B :=
  ⟨w, .inl h⟩

/-- The head of any pair `(u, w) ∈ B` belongs to `arcIncidentVerts B`. -/
theorem mem_arcIncidentVerts_right {B : Set (V × V)} {u w : V} (h : (u, w) ∈ B) :
    w ∈ arcIncidentVerts B :=
  ⟨u, .inr h⟩

/-- The subdigraph of `D` arc-induced by `B : Set (V × V)`, having vertex type `arcIncidentVerts B`
and retaining those arcs of `D` that belong to `B`. -/
def arcInduced (D : Digraph V) (B : Set (V × V)) : Digraph (arcIncidentVerts B) where
  Adj u v := D.Adj u.1 v.1 ∧ (u.1, v.1) ∈ B

/-- Definitional unfolding of `arcInduced`. -/
lemma arcInduced_def (D : Digraph V) (B : Set (V × V)) :
    arcInduced D B = ⟨fun u v ↦ D.Adj u.1 v.1 ∧ (u.1, v.1) ∈ B⟩ := by rfl

@[simp, grind =] theorem arcInduced_adj (D : Digraph V) (B : Set (V × V))
    (u v : arcIncidentVerts B) :
    (arcInduced D B).Adj u v ↔ D.Adj u.1 v.1 ∧ (u.1, v.1) ∈ B := by rfl

/-- When `B ⊆ D.arcSet`, adjacency in `arcInduced D B` is equivalent to membership `(u.1, v.1) ∈ B`.
-/
theorem arcInduced_adj_of_subset {D : Digraph V} {B : Set (V × V)} (hB : B ⊆ D.arcSet)
    (u v : arcIncidentVerts B) :
    (arcInduced D B).Adj u v ↔ (u.1, v.1) ∈ B :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨mem_arcSet_iff.mp (hB h), h⟩⟩

/-- Arc-induced subdigraphs of a loopless digraph are loopless. -/
theorem isLoopless_arcInduced {D : Digraph V} (h : D.IsLoopless) (B : Set (V × V)) :
    (arcInduced D B).IsLoopless :=
  fun u hu ↦ h.not_adj_self u.1 (arcInduced_adj D B u u |>.mp hu).1

/-- Arc-induced subdigraphs of an oriented digraph are oriented. -/
theorem isOriented_arcInduced {D : Digraph V} (h : D.IsOriented) (B : Set (V × V)) :
    (arcInduced D B).IsOriented :=
  fun u v huv hvu ↦ h.not_adj_symm (arcInduced_adj D B u v |>.mp huv).1
    (arcInduced_adj D B v u |>.mp hvu).1

end ArcInduced

/-! ### Neighborhood `k`-Lights Out Game -/

section ToggleVertex
variable {V : Type*}

/-- Toggle vertex `v` once in the neighborhood `k`-lights out game on `D`: increment the `ZMod k`
label at `v` and at every out-neighbor `w` dominated by `v` (`D.Adj v w`) by `1`. -/
noncomputable def toggleVertex (D : Digraph V) {k : ℕ} (v : V) (lam : V → ZMod k) :
    V → ZMod k := by
  classical exact fun w ↦ if v = w ∨ D.Adj v w then lam w + 1 else lam w

/-- Definitional unfolding of `toggleVertex` under decidable equality and adjacency. -/
lemma toggleVertex_def [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ} (v : V)
    (lam : V → ZMod k) :
    toggleVertex D v lam = fun w ↦ if v = w ∨ D.Adj v w then lam w + 1 else lam w := by
  ext w; simp only [toggleVertex]; split_ifs <;> rfl

/-- Pointwise evaluation of `toggleVertex` under decidable equality and adjacency. -/
theorem toggleVertex_apply [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ} (v : V)
    (lam : V → ZMod k) (w : V) :
    toggleVertex D v lam w = if v = w ∨ D.Adj v w then lam w + 1 else lam w := by
  rw [toggleVertex_def]

@[simp] theorem toggleVertex_apply_self (D : Digraph V) {k : ℕ} (v : V) (lam : V → ZMod k) :
    toggleVertex D v lam v = lam v + 1 := by
  classical simp [toggleVertex_apply]

@[simp] theorem toggleVertex_apply_of_adj {D : Digraph V} {k : ℕ} {v w : V} (h : D.Adj v w)
    (lam : V → ZMod k) :
    toggleVertex D v lam w = lam w + 1 := by
  classical simp [toggleVertex_apply, h]

@[simp] theorem toggleVertex_apply_of_not_adj {D : Digraph V} {k : ℕ} {v w : V} (hne : v ≠ w)
    (hadj : ¬ D.Adj v w) (lam : V → ZMod k) :
    toggleVertex D v lam w = lam w := by
  classical simp [toggleVertex_apply, hne, hadj]

/-- Single-vertex toggles at any two vertices commute. -/
theorem toggleVertex_comm (D : Digraph V) {k : ℕ} (u v : V) (lam : V → ZMod k) :
    toggleVertex D u (toggleVertex D v lam) = toggleVertex D v (toggleVertex D u lam) := by
  classical
  ext w
  simp only [toggleVertex_apply]
  split_ifs <;> ring

end ToggleVertex

section ApplyTogglesAndWinnability
variable {V : Type*} [Fintype V]

/-- Apply a `ZMod k`-valued toggle vector `x : V → ZMod k` to a labeling `lam : V → ZMod k` on `D`,
adding `x v` to the label of each vertex `w` whenever `v = w` or `D.Adj v w`. -/
noncomputable def applyToggles (D : Digraph V) {k : ℕ} (x : V → ZMod k) (lam : V → ZMod k) :
    V → ZMod k := by
  classical exact fun w ↦ lam w + ∑ v : V, if v = w ∨ D.Adj v w then x v else 0

/-- Definitional unfolding of `applyToggles` under decidable equality and adjacency. -/
lemma applyToggles_def [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (x : V → ZMod k) (lam : V → ZMod k) :
    applyToggles D x lam = fun w ↦ lam w + ∑ v : V, if v = w ∨ D.Adj v w then x v else 0 := by
  ext w
  simp only [applyToggles]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl

/-- Pointwise evaluation of `applyToggles` under decidable equality and adjacency. -/
theorem applyToggles_apply [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (x : V → ZMod k) (lam : V → ZMod k) (w : V) :
    applyToggles D x lam w = lam w + ∑ v : V, if v = w ∨ D.Adj v w then x v else 0 := by
  rw [applyToggles_def]

@[simp] theorem applyToggles_zero (D : Digraph V) {k : ℕ} (lam : V → ZMod k) :
    applyToggles D 0 lam = lam := by
  classical
  ext w
  simp [applyToggles_apply]

/-- Applying the sum `x + y` of two toggle vectors equals applying `x` followed by `y`. -/
theorem applyToggles_add (D : Digraph V) {k : ℕ} (x y : V → ZMod k) (lam : V → ZMod k) :
    applyToggles D (x + y) lam = applyToggles D y (applyToggles D x lam) := by
  classical
  ext w
  simp only [applyToggles_apply, Pi.add_apply]
  have hsum : (∑ v : V, if v = w ∨ D.Adj v w then x v + y v else 0) =
      (∑ v : V, if v = w ∨ D.Adj v w then x v else 0) +
        ∑ v : V, if v = w ∨ D.Adj v w then y v else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [hsum, add_assoc]

/-- Aggregate toggle actions commute. -/
theorem applyToggles_comm (D : Digraph V) {k : ℕ} (x y : V → ZMod k) (lam : V → ZMod k) :
    applyToggles D x (applyToggles D y lam) = applyToggles D y (applyToggles D x lam) := by
  rw [← applyToggles_add, add_comm, applyToggles_add]

/-- Applying `-x` cancels applying `x`. -/
@[simp] theorem applyToggles_neg_cancel (D : Digraph V) {k : ℕ} (x : V → ZMod k)
    (lam : V → ZMod k) :
    applyToggles D (-x) (applyToggles D x lam) = lam := by
  rw [← applyToggles_add, add_neg_cancel, applyToggles_zero]

/-- Pointwise evaluation of `applyToggles D (Pi.single v c)` at any vertex `w`. -/
theorem applyToggles_single [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (v : V) (c : ZMod k) (lam : V → ZMod k) (w : V) :
    applyToggles D (Pi.single v c) lam w = if v = w ∨ D.Adj v w then lam w + c else lam w := by
  rw [applyToggles_apply]
  have hsum : (∑ u : V, if u = w ∨ D.Adj u w then Pi.single v c u else 0) =
      if v = w ∨ D.Adj v w then c else 0 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv
      simp [Pi.single_eq_of_ne huv]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim
  rw [hsum]
  split_ifs <;> ring

@[simp] theorem applyToggles_single_self [DecidableEq V] (D : Digraph V) {k : ℕ}
    (v : V) (c : ZMod k) (lam : V → ZMod k) :
    applyToggles D (Pi.single v c) lam v = lam v + c := by
  classical simp [applyToggles_single]

theorem applyToggles_single_of_adj [DecidableEq V] {D : Digraph V} {k : ℕ} {v w : V}
    (h : D.Adj v w) (c : ZMod k) (lam : V → ZMod k) :
    applyToggles D (Pi.single v c) lam w = lam w + c := by
  classical simp [applyToggles_single, h]

theorem applyToggles_single_of_not_adj [DecidableEq V] {D : Digraph V} {k : ℕ} {v w : V}
    (hne : v ≠ w) (hadj : ¬ D.Adj v w) (c : ZMod k) (lam : V → ZMod k) :
    applyToggles D (Pi.single v c) lam w = lam w := by
  classical simp [applyToggles_single, hne, hadj]

/-- Applying the unit coordinate vector `Pi.single v 1` agrees with `toggleVertex D v`. -/
theorem applyToggles_single_one [DecidableEq V] (D : Digraph V) {k : ℕ} (v : V)
    (lam : V → ZMod k) :
    applyToggles D (Pi.single v 1) lam = toggleVertex D v lam := by
  classical
  ext w
  rw [applyToggles_single, toggleVertex_apply]

/-- An initial labeling `lam : V → ZMod k` on `D` is `k`-winnable if some toggle vector
`x : V → ZMod k` reduces every vertex label to `0`. -/
def IsWinnable (D : Digraph V) (k : ℕ) (lam : V → ZMod k) : Prop :=
  ∃ x : V → ZMod k, applyToggles D x lam = 0

/-- Definitional unfolding of `IsWinnable`. -/
lemma isWinnable_def (D : Digraph V) (k : ℕ) (lam : V → ZMod k) :
    IsWinnable D k lam = ∃ x : V → ZMod k, applyToggles D x lam = 0 := by rfl

@[grind =] theorem isWinnable_iff {D : Digraph V} {k : ℕ} {lam : V → ZMod k} :
    IsWinnable D k lam ↔ ∃ x : V → ZMod k, applyToggles D x lam = 0 := by rfl

@[simp] theorem isWinnable_zero (D : Digraph V) (k : ℕ) :
    IsWinnable D k 0 :=
  ⟨0, applyToggles_zero D 0⟩

@[simp] theorem isWinnable_applyToggles_iff (D : Digraph V) {k : ℕ} (x : V → ZMod k)
    (lam : V → ZMod k) :
    IsWinnable D k (applyToggles D x lam) ↔ IsWinnable D k lam := by
  rw [isWinnable_iff, isWinnable_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨x + y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨-x + y, ?_⟩⟩
  · rwa [applyToggles_add]
  · rw [applyToggles_add, applyToggles_neg_cancel, hy]

private lemma foldl_replicate_toggleVertex [DecidableEq V] (D : Digraph V) {k : ℕ} (v : V)
    (m : ℕ) (lam : V → ZMod k) :
    (List.replicate m v).foldl (fun l u ↦ toggleVertex D u l) lam =
      applyToggles D (Pi.single v (m : ZMod k)) lam := by
  induction m generalizing lam with
  | zero => simp [Pi.single_zero]
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, ← applyToggles_single_one, ← applyToggles_add,
      ← Pi.single_add, Nat.cast_succ, add_comm]

private lemma exists_list_foldl_finset_sum [DecidableEq V] (D : Digraph V) {k : ℕ} [NeZero k]
    (x : V → ZMod k) (s : Finset V) :
    ∃ moves : List V, ∀ lam : V → ZMod k,
      moves.foldl (fun l u ↦ toggleVertex D u l) lam =
        applyToggles D (∑ v ∈ s, Pi.single v (x v)) lam := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], fun lam ↦ by simp⟩
  | insert v s hvs ih =>
    obtain ⟨ms, hms⟩ := ih
    refine ⟨List.replicate (x v).val v ++ ms, fun lam ↦ ?_⟩
    rw [List.foldl_append, foldl_replicate_toggleVertex, ZMod.natCast_zmod_val, hms,
      ← applyToggles_add, Finset.sum_insert hvs]

/-- Over `ZMod k` for any nonzero modulus `k` (`[NeZero k]`), a labeling `lam` is `k`-winnable via
aggregate toggle vectors if and only if some finite sequence `moves : List V` of single-vertex
toggles drives `lam` to `0`. -/
theorem isWinnable_iff_exists_list_foldl (D : Digraph V) (k : ℕ) [NeZero k]
    (lam : V → ZMod k) :
    IsWinnable D k lam ↔
      ∃ moves : List V, moves.foldl (fun l v ↦ toggleVertex D v l) lam = 0 := by
  classical
  refine ⟨fun hwin ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := isWinnable_iff.mp hwin
    obtain ⟨moves, hmoves⟩ := exists_list_foldl_finset_sum D x Finset.univ
    have hsum : (∑ v : V, Pi.single v (x v)) = x := by
      ext w
      simp
    exact ⟨moves, by rw [hmoves, hsum, hx]⟩
  · rintro ⟨moves, hmoves⟩
    induction moves generalizing lam with
    | nil =>
      simp only [List.foldl_nil] at hmoves
      exact hmoves ▸ isWinnable_zero D k
    | cons v ms ih =>
      simp only [List.foldl_cons] at hmoves
      have hw := ih (toggleVertex D v lam) hmoves
      rwa [← applyToggles_single_one, isWinnable_applyToggles_iff] at hw

/-- A finite digraph `D` is `k`-Always Winnable (`IsAlwaysWinnable D k`) if every initial labeling
`lam : V → ZMod k` is `k`-winnable. -/
def IsAlwaysWinnable (D : Digraph V) (k : ℕ) : Prop :=
  ∀ lam : V → ZMod k, IsWinnable D k lam

/-- Definitional unfolding of `IsAlwaysWinnable`. -/
lemma isAlwaysWinnable_def (D : Digraph V) (k : ℕ) :
    IsAlwaysWinnable D k = ∀ lam : V → ZMod k, IsWinnable D k lam := by rfl

@[simp, grind =] theorem isAlwaysWinnable_iff {D : Digraph V} {k : ℕ} :
    IsAlwaysWinnable D k ↔ ∀ lam : V → ZMod k, IsWinnable D k lam := by rfl

end ApplyTogglesAndWinnability

section IsoInvariance
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Digraph isomorphisms intertwine `applyToggles` via precomposition with `φ.symm`. -/
theorem applyToggles_comp_symm_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    (x lam : V → ZMod k) :
    applyToggles E (x ∘ φ.symm) (lam ∘ φ.symm) = applyToggles D x lam ∘ φ.symm := by
  classical
  ext w
  simp only [Function.comp_apply, applyToggles_apply]
  congr 1
  refine (Fintype.sum_equiv φ.toEquiv
    (fun v ↦ if v = φ.symm w ∨ D.Adj v (φ.symm w) then x v else 0)
    (fun u ↦ if u = w ∨ E.Adj u w then x (φ.symm u) else 0) fun v ↦ ?_).symm
  have heq : (φ v = w) ↔ (v = φ.symm w) :=
    ⟨fun h ↦ by simpa using congrArg φ.symm h, fun h ↦ by simpa using congrArg φ h⟩
  have hadj : E.Adj (φ v) w ↔ D.Adj v (φ.symm w) := by
    conv_lhs => rw [← φ.apply_symm_apply w]
    exact φ.map_rel_iff
  simp [heq, hadj]

/-- Digraph isomorphisms preserve and reflect `k`-winnability of corresponding labelings. -/
theorem isWinnable_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    (lam : W → ZMod k) :
    IsWinnable D k (lam ∘ φ) ↔ IsWinnable E k lam := by
  rw [isWinnable_iff, isWinnable_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ φ.symm, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y ∘ φ, ?_⟩⟩
  · have hlam : (lam ∘ φ) ∘ φ.symm = lam := by ext w; simp
    rw [← hlam, applyToggles_comp_symm_of_iso φ, hx]
    rfl
  · simpa [hy] using applyToggles_comp_symm_of_iso φ.symm y lam

/-- Digraph isomorphisms preserve and reflect `k`-Always Winnability. -/
theorem isAlwaysWinnable_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} :
    IsAlwaysWinnable D k ↔ IsAlwaysWinnable E k := by
  rw [isAlwaysWinnable_iff, isAlwaysWinnable_iff]
  refine ⟨fun h lam ↦ (isWinnable_iff_of_iso φ lam).mp (h (lam ∘ φ)), fun h lam ↦ ?_⟩
  have hlam : (lam ∘ φ.symm) ∘ φ = lam := by ext v; simp
  rw [← hlam]
  exact (isWinnable_iff_of_iso φ (lam ∘ φ.symm)).mpr (h (lam ∘ φ.symm))

end IsoInvariance

/-! ### Neighborhood Matrix, Linear-Algebraic Winnability, and Transpose Counterexample -/

section NeighborhoodMatrix
variable {V : Type*}

/-- The `(0, 1)`-neighborhood matrix of a digraph `D` with entries in `R`: entry `(u, v)` is `1`
if `u = v` or `D.Adj u v`, and `0` otherwise. -/
noncomputable def neighborhoodMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] :
    Matrix V V R := by
  classical exact Matrix.of fun u v ↦ if u = v ∨ D.Adj u v then 1 else 0

/-- Definitional unfolding of `neighborhoodMatrix` under decidable equality and adjacency. -/
lemma neighborhoodMatrix_def [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (R : Type*) [Zero R] [One R] :
    neighborhoodMatrix D R = Matrix.of fun u v ↦ if u = v ∨ D.Adj u v then 1 else 0 := by
  ext u v; simp only [neighborhoodMatrix, Matrix.of_apply]; split_ifs <;> rfl

@[simp] theorem neighborhoodMatrix_apply [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (R : Type*) [Zero R] [One R] (u v : V) :
    neighborhoodMatrix D R u v = if u = v ∨ D.Adj u v then 1 else 0 := by
  rw [neighborhoodMatrix_def, Matrix.of_apply]

theorem neighborhoodMatrix_apply_self (D : Digraph V) (R : Type*) [Zero R] [One R] (v : V) :
    neighborhoodMatrix D R v v = 1 := by
  classical simp

theorem neighborhoodMatrix_apply_of_adj {D : Digraph V} (R : Type*) [Zero R] [One R] {u v : V}
    (h : D.Adj u v) :
    neighborhoodMatrix D R u v = 1 := by
  classical simp [h]

theorem neighborhoodMatrix_apply_of_not_adj {D : Digraph V} (R : Type*) [Zero R] [One R] {u v : V}
    (hne : u ≠ v) (hadj : ¬ D.Adj u v) :
    neighborhoodMatrix D R u v = 0 := by
  classical simp [hne, hadj]

/-- Mapping a `(0, 1)`-preserving function over `neighborhoodMatrix D R` yields
`neighborhoodMatrix D S`. -/
theorem map_neighborhoodMatrix {R S : Type*} [Zero R] [One R] [Zero S] [One S] (D : Digraph V)
    (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    (neighborhoodMatrix D R).map f = neighborhoodMatrix D S := by
  classical
  ext u v
  simp only [Matrix.map_apply, neighborhoodMatrix_apply]
  split_ifs <;> assumption

/-- On a loopless digraph `D`, the neighborhood matrix equals `D.adjMatrix R + 1`. -/
theorem neighborhoodMatrix_eq_adjMatrix_add_one [DecidableEq V] {D : Digraph V}
    (h : D.IsLoopless) (R : Type*) [AddZeroClass R] [One R] :
    neighborhoodMatrix D R = D.adjMatrix R + 1 := by
  classical
  ext u v
  simp only [neighborhoodMatrix_apply, Matrix.add_apply, adjMatrix_apply, Matrix.one_apply]
  rcases eq_or_ne u v with rfl | hne
  · simp [h.not_adj_self u]
  · by_cases hadj : D.Adj u v <;> simp [hne, hadj]

end NeighborhoodMatrix

section LinearAlgebraicWinnability
variable {V : Type*} [Fintype V]

/-- Applying toggles `x` to `lam` adds the row-vector product `x ᵥ* neighborhoodMatrix D (ZMod k)`
to `lam`. -/
theorem applyToggles_eq_add_vecMul (D : Digraph V) {k : ℕ} (x lam : V → ZMod k) :
    applyToggles D x lam = lam + x ᵥ* neighborhoodMatrix D (ZMod k) := by
  classical
  ext w
  simp only [applyToggles_apply, Pi.add_apply, Matrix.vecMul, dotProduct, neighborhoodMatrix_apply]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-- Applying toggles `x` to `lam` adds the transposed matrix-vector product
`(neighborhoodMatrix D (ZMod k))ᵀ *ᵥ x` to `lam`. -/
theorem applyToggles_eq_add_transpose_mulVec (D : Digraph V) {k : ℕ} (x lam : V → ZMod k) :
    applyToggles D x lam = lam + (neighborhoodMatrix D (ZMod k))ᵀ *ᵥ x := by
  rw [applyToggles_eq_add_vecMul, Matrix.mulVec_transpose]

/-- **Repaired winnability criterion (transpose column-vector form)**: an initial labeling
`b : V → ZMod k` on `D` is `k`-winnable if and only if
`(neighborhoodMatrix D (ZMod k))ᵀ *ᵥ x = -b` admits a solution `x : V → ZMod k`. -/
theorem isWinnable_iff_exists_transpose_mulVec_eq_neg (D : Digraph V) (k : ℕ)
    (b : V → ZMod k) :
    IsWinnable D k b ↔ ∃ x : V → ZMod k, (neighborhoodMatrix D (ZMod k))ᵀ *ᵥ x = -b := by
  rw [isWinnable_iff]
  refine exists_congr fun x ↦ ?_
  rw [applyToggles_eq_add_transpose_mulVec, add_comm, add_eq_zero_iff_eq_neg]

/-- **Repaired winnability criterion (row-vector form)**: an initial labeling `b : V → ZMod k` on
`D` is `k`-winnable if and only if `x ᵥ* neighborhoodMatrix D (ZMod k) = -b` admits a solution
`x : V → ZMod k`. -/
theorem isWinnable_iff_exists_vecMul_eq_neg (D : Digraph V) (k : ℕ) (b : V → ZMod k) :
    IsWinnable D k b ↔ ∃ x : V → ZMod k, x ᵥ* neighborhoodMatrix D (ZMod k) = -b := by
  simp only [isWinnable_iff_exists_transpose_mulVec_eq_neg, Matrix.mulVec_transpose]

/-- **Universal winnability criterion (matrix unit form)**: for any finite digraph `D` and any
modulus `k : ℕ` (including `k = 0` and `k = 1`), `D` is `k`-Always Winnable if and only if
`neighborhoodMatrix D (ZMod k)` is a unit in `Matrix V V (ZMod k)`. -/
theorem isAlwaysWinnable_iff_isUnit_neighborhoodMatrix [DecidableEq V] (D : Digraph V) (k : ℕ) :
    IsAlwaysWinnable D k ↔ IsUnit (neighborhoodMatrix D (ZMod k)) := by
  let N : Matrix V V (ZMod k) := neighborhoodMatrix D (ZMod k)
  rw [isAlwaysWinnable_iff]
  refine ⟨fun hAW ↦ ?_, fun hUnit b ↦ ?_⟩
  · have hex : ∀ j : V, ∃ x : V → ZMod k, Nᵀ *ᵥ x = Pi.single j 1 := fun j ↦ by
      simpa using
        (isWinnable_iff_exists_transpose_mulVec_eq_neg D k (-Pi.single j 1)).mp
          (hAW (-Pi.single j 1))
    let B : Matrix V V (ZMod k) := Matrix.of fun i j ↦ Classical.choose (hex j) i
    have hNB : Nᵀ * B = 1 := by
      ext i j
      have hcol : (Nᵀ * B) i j = (Nᵀ *ᵥ Classical.choose (hex j)) i := rfl
      rw [hcol, Classical.choose_spec (hex j), Pi.single_apply, Matrix.one_apply, eq_comm]
    have hdet : N.det * B.det = 1 := by
      rw [← Matrix.det_transpose N, ← Matrix.det_mul, hNB, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det N).mpr (.of_mul_eq_one B.det hdet)
  · have hUnitT : IsUnit Nᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact hUnit
    obtain ⟨u, hu⟩ := hUnitT
    rw [isWinnable_iff_exists_transpose_mulVec_eq_neg]
    refine ⟨(↑u⁻¹ : Matrix V V (ZMod k)) *ᵥ (-b), ?_⟩
    change Nᵀ *ᵥ ((↑u⁻¹ : Matrix V V (ZMod k)) *ᵥ (-b)) = -b
    rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- **Universal winnability criterion (determinant unit form)**: `D` is `k`-Always Winnable if and
only if `(neighborhoodMatrix D (ZMod k)).det` is a unit in `ZMod k`. -/
theorem isAlwaysWinnable_iff_isUnit_det_neighborhoodMatrix [DecidableEq V] (D : Digraph V)
    (k : ℕ) :
    IsAlwaysWinnable D k ↔ IsUnit (neighborhoodMatrix D (ZMod k)).det :=
  (isAlwaysWinnable_iff_isUnit_neighborhoodMatrix D k).trans (Matrix.isUnit_iff_isUnit_det _)

/-- A natural number cast `(n : ZMod k)` is a unit in `ZMod k` if and only if `Nat.gcd k n = 1`
(valid for every modulus `k : ℕ`, including `k = 0` and `k = 1`). -/
theorem isUnit_natCast_zmod_iff_gcd_eq_one (k n : ℕ) :
    IsUnit (n : ZMod k) ↔ Nat.gcd k n = 1 := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]

end LinearAlgebraicWinnability

section ErratumPropTwoOne

/-- The $3$-vertex loopless digraph with arcs `(0, 1)`, `(1, 0)`, and `(0, 2)`, refuting the
un-transposed linear system `N *ᵥ x = -b` over `ZMod 2`. -/
def errataPropTwoOneDigraph : Digraph (Fin 3) :=
  ofArcSet {(0, 1), (1, 0), (0, 2)}

/-- Definitional unfolding of `errataPropTwoOneDigraph`. -/
lemma errataPropTwoOneDigraph_def :
    errataPropTwoOneDigraph = ofArcSet {(0, 1), (1, 0), (0, 2)} := by rfl

@[simp, grind =] theorem errataPropTwoOneDigraph_adj (u v : Fin 3) :
    errataPropTwoOneDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) := by
  simp only [errataPropTwoOneDigraph_def, ofArcSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]

/-- `errataPropTwoOneDigraph` has no self-loops. -/
theorem isLoopless_errataPropTwoOneDigraph : errataPropTwoOneDigraph.IsLoopless := by
  rw [isLoopless_iff]
  intro v
  fin_cases v <;> simp

/-- Bidirectional counterexample on `errataPropTwoOneDigraph` over `ZMod 2`: there exists a
non-winnable labeling `b` for which `N *ᵥ x = -b` has a solution, and there exists a winnable
labeling `b` for which `N *ᵥ x = -b` has no solution. -/
theorem errata_prop_two_one_counterexample :
    (∃ b : Fin 3 → ZMod 2,
        (∃ x, neighborhoodMatrix errataPropTwoOneDigraph (ZMod 2) *ᵥ x = -b) ∧
          ¬ IsWinnable errataPropTwoOneDigraph 2 b) ∧
      (∃ b : Fin 3 → ZMod 2,
        IsWinnable errataPropTwoOneDigraph 2 b ∧
          ¬ ∃ x, neighborhoodMatrix errataPropTwoOneDigraph (ZMod 2) *ᵥ x = -b) := by
  classical
  constructor
  · refine ⟨![1, 0, 1], ⟨![0, 0, 1], ?_⟩, ?_⟩
    · ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [isWinnable_iff]
      rintro ⟨x, hx⟩
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      simp only [applyToggles_apply, Fin.sum_univ_three, Pi.zero_apply] at h0 h1
      norm_num [errataPropTwoOneDigraph_adj] at h0 h1
      have hdiff : (1 + (x 0 + x 1)) - (x 0 + x 1) = (0 : ZMod 2) - 0 :=
        congrArg₂ Sub.sub h0 h1
      ring_nf at hdiff
      exact one_ne_zero hdiff
  · refine ⟨![0, 0, 1], ?_, ?_⟩
    · rw [isWinnable_iff]
      refine ⟨![0, 0, 1], ?_⟩
      ext i
      fin_cases i
      · simp [applyToggles_apply, Fin.sum_univ_three]
      · simp [applyToggles_apply, Fin.sum_univ_three]
      · simp only [Fin.isValue, applyToggles_apply, Fin.sum_univ_three,
          errataPropTwoOneDigraph_adj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Pi.zero_apply]
        decide
    · rintro ⟨x, hx⟩
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      have h2 := congrFun hx 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, neighborhoodMatrix_apply,
        Pi.neg_apply] at h0 h1 h2
      norm_num [errataPropTwoOneDigraph_adj] at h0 h1 h2
      rw [h1, h2, zero_add] at h0
      exact one_ne_zero h0

/-- Disproof of the un-transposed `N *ᵥ x = -b` winnability characterization on loopless digraphs
on `Fin 3` over `ZMod 2`. -/
theorem not_forall_isWinnable_iff_exists_mulVec_eq_neg :
    ¬ ∀ (D : Digraph (Fin 3)), D.IsLoopless → ∀ b : Fin 3 → ZMod 2,
      (IsWinnable D 2 b ↔ ∃ x, neighborhoodMatrix D (ZMod 2) *ᵥ x = -b) := by
  intro h
  obtain ⟨⟨b, hx, hnw⟩, _⟩ := errata_prop_two_one_counterexample
  exact hnw ((h errataPropTwoOneDigraph isLoopless_errataPropTwoOneDigraph b).mpr hx)

end ErratumPropTwoOne

end Papers.arxiv_2306_06017
