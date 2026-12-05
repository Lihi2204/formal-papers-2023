module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agastya Goel, Simon Rubinstein-Salzedo,
   "RSK-complete Cycle Decompositions", arXiv:2301.07216, https://arxiv.org/abs/2301.07216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07216.Defs

import TauCeti.Combinatorics.Young.Schensted.Bumping

/-!
# Displacement Paths and Tail-Monotone Permutations

This module formalizes the second half of Section 2 (`sec:prelim`) of Agastya Goel and Simon
Rubinstein-Salzedo, *RSK-complete Cycle Decompositions* (`arXiv:2301.07216`):

1. **Displacement paths and displaced elements**: the column-index trajectory
   `displacementPath` (`Δ_T(x)`) and bumped-entry sequence `displacedElems` (`Λ_T(x)`) under
   Schensted row insertion, strict monotonicity of `displacedElems`, and the left-shift
   inequality `displacementPath_rowInsert_le_of_lt` when inserting `x' < x` after `x`.
2. **`(n, k)`-tail-monotone permutations**: `IsTailMonotone`, Lemma `Displacement Path Left Shift`
   (`displacementPath_tailMonotone_le`), the `S_5` counterexample
   `isTailMonotone_counterexample_five` showing that `n ≤ σ_{n+k}` is needed in the expansion
   and concatenation results, and the sharp repaired theorems
   `length_displacementPath_tailMonotone_succ` (`Displacement Path Expansion`) and
   `rowLens_ofPartition_rskShape_tailMonotone` (`Descending Sequence Concatenation`).

## Main declarations

* `Papers.arxiv_2301_07216.bumpColIndex`, `Papers.arxiv_2301_07216.displacementPath`,
  `Papers.arxiv_2301_07216.displacedElems`,
  `Papers.arxiv_2301_07216.displacementPath_rowInsert_le_of_lt`,
  `Papers.arxiv_2301_07216.displacementPath_example`.
* `Papers.arxiv_2301_07216.IsTailMonotone`,
  `Papers.arxiv_2301_07216.displacementPath_tailMonotone_le`,
  `Papers.arxiv_2301_07216.isTailMonotone_counterexample_five`,
  `Papers.arxiv_2301_07216.length_displacementPath_tailMonotone_succ`,
  `Papers.arxiv_2301_07216.rowLens_ofPartition_rskShape_tailMonotone`,
  `Papers.arxiv_2301_07216.tailMonotone_example_eight`.

## Source correspondence

Source file: `main.tex` (`arXiv:2301.07216`, `sec:prelim`)

* Displacement paths `Δ_T(x)` and `Λ_T(x)`: `bumpColIndex`, `displacementPath`,
  `displacedElems`, `sortedLT_displacedElems`, `displacementPath_example`.
* `(n, k)`-tail-monotone permutations: `IsTailMonotone`.
* `Displacement Path Left Shift`: `displacementPath_tailMonotone_le`.
* `Displacement Path Expansion` and `Descending Sequence Concatenation`:
  `isTailMonotone_counterexample_five`, `length_displacementPath_tailMonotone_succ`,
  `rowLens_ofPartition_rskShape_tailMonotone`, `tailMonotone_example_eight`.

## Formalization Notes

In `arXiv:2301.07216`, Section 2 (`sec:prelim`), the proof of `Displacement Path Expansion`
asserts that an `(n, k)`-tail-monotone permutation `σ` has at most one `1 ≤ p ≤ n` with
`σ_p > σ_{n+z}`. The definition bounds `#{p ≤ n : σ_p > n} ≤ 1`, which implies
`#{p ≤ n : σ_p > σ_{n+z}} ≤ 1` only when `n ≤ σ_{n+k}`. Without `n ≤ σ_{n+k}`, the cyclic
permutation `σ = (3, 4, 2, 5, 1)` in `S_5` is `(3, 2)`-tail-monotone yet satisfies
`|Δ(σ_5)| = 3 ≠ 2` and `Γ(P(σ)) = [3, 1, 1] ≠ [3, 2] = Γ(P(σ[1, 3])) + [1, 1]`
(`isTailMonotone_counterexample_five`). Adding `n ≤ σ_{n+k}` restores both results.
-/

public section

open scoped List Finset

namespace Papers.arxiv_2301_07216

open List Equiv.Perm YoungDiagram TauCeti

/-! ### Displacement paths and displaced elements -/

section DisplacementPath

variable {α : Type*} [LinearOrder α]

/-- The 0-based column index modified when `x` is inserted into `row` by `TauCeti.rowBump`. -/
def bumpColIndex (x : α) (row : List α) : ℕ := (row.takeWhile (· ≤ x)).length

theorem bumpColIndex_def (x : α) (row : List α) :
    bumpColIndex x row = (row.takeWhile (· ≤ x)).length := by rfl

@[simp, grind =] theorem bumpColIndex_nil (x : α) : bumpColIndex x ([] : List α) = 0 := by rfl

@[simp] theorem bumpColIndex_cons_of_lt {x y : α} (row : List α) (h : x < y) :
    bumpColIndex x (y :: row) = 0 := by simp [bumpColIndex, not_le.mpr h]

@[simp] theorem bumpColIndex_cons_of_le {x y : α} (row : List α) (h : y ≤ x) :
    bumpColIndex x (y :: row) = bumpColIndex x row + 1 := by simp [bumpColIndex, h]

theorem bumpColIndex_lt_length_of_rowBump_eq_some {x y : α} {row : List α}
    (h : (rowBump x row).2 = some y) : bumpColIndex x row < row.length := by
  induction row with
  | nil => simp at h
  | cons z rs ih =>
    rcases lt_or_ge x z with hxz | hxz
    · simp [bumpColIndex_cons_of_lt rs hxz]
    · rw [rowBump_cons_of_le rs hxz] at h
      rw [bumpColIndex_cons_of_le rs hxz, List.length_cons]; exact Nat.succ_lt_succ (ih h)

theorem getElem_bumpColIndex_of_rowBump_eq_some {x y : α} {row : List α}
    (h : (rowBump x row).2 = some y) :
    row[bumpColIndex x row]'(bumpColIndex_lt_length_of_rowBump_eq_some h) = y := by
  induction row with
  | nil => simp at h
  | cons z rs ih =>
    rcases lt_or_ge x z with hxz | hxz
    · rw [rowBump_cons_of_lt rs hxz] at h
      injection h with hzy; subst hzy; simp [bumpColIndex_cons_of_lt rs hxz]
    · rw [rowBump_cons_of_le rs hxz] at h; simp [bumpColIndex_cons_of_le rs hxz, ih h]

/-- Inserting `x' < x` into `(rowBump x row).1` modifies a column weakly left of `bumpColIndex`. -/
theorem bumpColIndex_rowBump_le_of_lt {x' x : α} (hxx' : x' < x) (row : List α) :
    bumpColIndex x' (rowBump x row).1 ≤ bumpColIndex x row := by
  induction row with
  | nil => simp [bumpColIndex_cons_of_lt [] hxx']
  | cons z rs ih =>
    rcases lt_or_ge x z with hxz | hxz
    · rw [rowBump_cons_of_lt rs hxz, bumpColIndex_cons_of_lt rs hxx',
        bumpColIndex_cons_of_lt rs hxz]
    · rw [rowBump_cons_of_le rs hxz, bumpColIndex_cons_of_le rs hxz]
      rcases lt_or_ge x' z with hx'z | hx'z
      · rw [bumpColIndex_cons_of_lt _ hx'z]; exact Nat.zero_le _
      · rw [bumpColIndex_cons_of_le _ hx'z]; exact Nat.succ_le_succ ih

/-- The 1-indexed **displacement path** `Δ_T(x)` of column indices modified during `rowInsert`. -/
def displacementPath (x : α) : List (List α) → List ℕ
  | [] => [1]
  | row :: rows => (bumpColIndex x row + 1) :: (rowBump x row).2.elim [] (displacementPath · rows)

/-- The **displaced-element sequence** `Λ_T(x)` of entries bumped during `rowInsert`. -/
def displacedElems (x : α) : List (List α) → List α
  | [] => []
  | row :: rows => (rowBump x row).2.elim [] fun y ↦ y :: displacedElems y rows

@[simp, grind =] theorem displacementPath_nil (x : α) :
    displacementPath x ([] : List (List α)) = [1] := by rfl

@[simp, grind =] theorem displacedElems_nil (x : α) :
    displacedElems x ([] : List (List α)) = [] := by rfl

@[simp] theorem displacementPath_cons (x : α) (row : List α) (rows : List (List α)) :
    displacementPath x (row :: rows) =
      (bumpColIndex x row + 1) :: (rowBump x row).2.elim [] (displacementPath · rows) := by rfl

@[simp] theorem displacedElems_cons (x : α) (row : List α) (rows : List (List α)) :
    displacedElems x (row :: rows) =
      (rowBump x row).2.elim [] fun y ↦ y :: displacedElems y rows := by rfl

@[simp, grind =] theorem length_displacementPath (x : α) (rows : List (List α)) :
    (displacementPath x rows).length = rowInsertIndex x rows + 1 := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases hb : (rowBump x row).2 with
    | none => simp [hb, rowInsertIndex_cons_of_eq_none rows hb]
    | some y => simp [hb, rowInsertIndex_cons_of_eq_some rows hb, ih y]

@[simp, grind =] theorem length_displacedElems (x : α) (rows : List (List α)) :
    (displacedElems x rows).length = rowInsertIndex x rows := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases hb : (rowBump x row).2 with
    | none => simp [hb, rowInsertIndex_cons_of_eq_none rows hb]
    | some y => simp [hb, rowInsertIndex_cons_of_eq_some rows hb, ih y]

theorem lt_of_mem_displacedElems (x : α) (rows : List (List α)) :
    ∀ b ∈ displacedElems x rows, x < b := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases hb : (rowBump x row).2 with
    | none => simp [hb]
    | some y =>
      simp only [displacedElems_cons, hb, Option.elim_some, List.mem_cons]
      rintro b (rfl | hb')
      · exact lt_of_rowBump_snd_eq_some hb
      · exact (lt_of_rowBump_snd_eq_some hb).trans (ih y b hb')

/-- The sequence `displacedElems x rows` of bumped entries is strictly increasing. -/
theorem sortedLT_displacedElems (x : α) (rows : List (List α)) :
    (displacedElems x rows).SortedLT := by
  induction rows generalizing x with
  | nil => exact List.sortedLT_nil
  | cons row rows ih =>
    cases hb : (rowBump x row).2 with
    | none => simp [hb, List.sortedLT_nil]
    | some y =>
      simp only [displacedElems_cons, hb, Option.elim_some]
      exact List.sortedLT_cons.mpr ⟨lt_of_mem_displacedElems y rows, ih y⟩

theorem lt_length_rows_of_lt_displacedElems {x : α} {rows : List (List α)} {i : ℕ}
    (hi : i < (displacedElems x rows).length) : i < rows.length := by
  rw [length_displacedElems] at hi; exact hi.trans_le (rowInsertIndex_le_length x rows)

theorem lt_length_displacementPath_of_lt_displacedElems {x : α} {rows : List (List α)} {i : ℕ}
    (hi : i < (displacedElems x rows).length) : i < (displacementPath x rows).length := by
  rw [length_displacedElems] at hi; rw [length_displacementPath]; omega

theorem sub_one_displacementPath_lt_length_row (x : α) (rows : List (List α)) {i : ℕ}
    (hi : i < (displacedElems x rows).length) :
    (displacementPath x rows)[i]'(lt_length_displacementPath_of_lt_displacedElems hi) - 1 <
      (rows[i]'(lt_length_rows_of_lt_displacedElems hi)).length := by
  induction rows generalizing x i with
  | nil => simp at hi
  | cons row rows ih =>
    cases hb : (rowBump x row).2 with
    | none => simp [hb] at hi
    | some y =>
      cases i with
      | zero => simpa [hb] using bumpColIndex_lt_length_of_rowBump_eq_some hb
      | succ i => simpa [hb] using ih y (by simpa [hb] using hi)

/-- Each displaced element `(displacedElems x rows)[i]` equals `rows[i][Δ(x)_i - 1]`. -/
theorem getElem_displacedElems (x : α) (rows : List (List α)) {i : ℕ}
    (hi : i < (displacedElems x rows).length) :
    (displacedElems x rows)[i] =
      (rows[i]'(lt_length_rows_of_lt_displacedElems hi))[(displacementPath x rows)[i]'(
        lt_length_displacementPath_of_lt_displacedElems hi) - 1]'(
          sub_one_displacementPath_lt_length_row x rows hi) := by
  induction rows generalizing x i with
  | nil => simp at hi
  | cons row rows ih =>
    cases hb : (rowBump x row).2 with
    | none => simp [hb] at hi
    | some y =>
      cases i with
      | zero => simpa [hb] using (getElem_bumpColIndex_of_rowBump_eq_some hb).symm
      | succ i => simpa [hb] using ih y (by simpa [hb] using hi)

private theorem getElem_zero_displacementPath (x : α) (rows : List (List α))
    (h0 : 0 < (displacementPath x rows).length) :
    (displacementPath x rows)[0] = bumpColIndex x (rows.headD []) + 1 := by cases rows <;> rfl

/-- **Left-shift inequality for displacement paths**: inserting `x` and then `x' < x` into `rows`
produces a displacement path weakly to the left of `Δ(x)` in every row `r < |Δ(x)|`. -/
theorem displacementPath_rowInsert_le_of_lt {x' x : α} (hxx' : x' < x) (rows : List (List α))
    {r : ℕ} (hr : r < (displacementPath x rows).length) :
    (displacementPath x' (rowInsert x rows))[r]'(by
      rw [length_displacementPath] at hr ⊢
      have := rowInsertIndex_lt_of_lt (rows := rows) hxx'; omega) ≤
      (displacementPath x rows)[r] := by
  induction rows generalizing x x' r with
  | nil =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; rw [getElem_zero_displacementPath, getElem_zero_displacementPath, headD_rowInsert]
    exact Nat.add_le_add_right (bumpColIndex_rowBump_le_of_lt hxx' _) 1
  | cons row rows ih =>
    cases r with
    | zero =>
      rw [getElem_zero_displacementPath, getElem_zero_displacementPath, headD_rowInsert]
      exact Nat.add_le_add_right (bumpColIndex_rowBump_le_of_lt hxx' _) 1
    | succ r =>
      cases hb : (rowBump x row).2 with
      | none => simp [hb] at hr
      | some y =>
        obtain ⟨y', hb', hy'x⟩ := exists_rowBump_snd_eq_some_le_of_lt hxx' row
        simpa [rowInsert_cons_of_eq_some rows hb, hb, hb'] using
          ih (hy'x.trans_lt (lt_of_rowBump_snd_eq_some hb)) (by simpa [hb] using hr)

end DisplacementPath

/-- Fold-left characterization of the insertion tableau of `robinsonSchensted`. -/
theorem robinsonSchensted_fst_eq_foldl {α : Type*} [LinearOrder α] (w : List α) :
    (robinsonSchensted w).1 = w.foldl (fun T x ↦ rowInsert x T) [] := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih => rw [robinsonSchensted_append_singleton, List.foldl_concat, ih]

private theorem rowInsert_cons_elim_nat (x : ℕ) (row : List ℕ) (rows : List (List ℕ)) :
    rowInsert x (row :: rows) =
      (rowBump x row).1 :: (rowBump x row).2.elim rows (rowInsert · rows) := by
  cases hb : (rowBump x row).2 with
  | none => exact rowInsert_cons_of_eq_none rows hb
  | some y => exact rowInsert_cons_of_eq_some rows hb

/-- Concrete displacement-path benchmark on `w = [2, 5, 1, 4, 6, 3]`: `Δ(6) = [3]`,
`Δ(3) = [2, 2, 1]`, and `Λ(3) = [4, 5]`. -/
theorem displacementPath_example :
    let w : List ℕ := [2, 5, 1, 4, 6, 3]
    (robinsonSchensted (w.take 4)).1 = [[1, 4], [2, 5]] ∧
      displacementPath 6 (robinsonSchensted (w.take 4)).1 = [3] ∧
      (robinsonSchensted (w.take 5)).1 = [[1, 4, 6], [2, 5]] ∧
      displacementPath 3 (robinsonSchensted (w.take 5)).1 = [2, 2, 1] ∧
      displacedElems 3 (robinsonSchensted (w.take 5)).1 = [4, 5] ∧
      (robinsonSchensted w).1 = [[1, 3, 6], [2, 4], [5]] := by
  intro w
  have ht4 : (robinsonSchensted (w.take 4)).1 = [[1, 4], [2, 5]] := by
    rw [robinsonSchensted_fst_eq_foldl]; simp [w, rowInsert_cons_elim_nat, rowBump_cons]
  have ht5 : (robinsonSchensted (w.take 5)).1 = [[1, 4, 6], [2, 5]] := by
    rw [robinsonSchensted_fst_eq_foldl]; simp [w, rowInsert_cons_elim_nat, rowBump_cons]
  have htw : (robinsonSchensted w).1 = [[1, 3, 6], [2, 4], [5]] := by
    rw [robinsonSchensted_fst_eq_foldl]; simp [w, rowInsert_cons_elim_nat, rowBump_cons]
  refine ⟨ht4, ?_, ht5, ?_, ?_, htw⟩ <;> simp [ht4, ht5, rowBump_cons]

/-! ### `(n, k)`-tail-monotone permutations -/

/-- A permutation `σ : Equiv.Perm (Fin m)` is **`(n, k)`-tail-monotone** if `m = n + k` with
`0 < k`, `(oneLineWord σ).drop n` is strictly decreasing, its first suffix entry equals `m`, and
at most one prefix index `i < n` has value exceeding `n`. -/
def IsTailMonotone {m : ℕ} (n k : ℕ) (σ : Equiv.Perm (Fin m)) : Prop :=
  m = n + k ∧ 0 < k ∧ ((oneLineWord σ).drop n).SortedGT ∧
    (∃ hlt : n < m, (σ ⟨n, hlt⟩).val + 1 = m) ∧
    ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val < n ∧ n < (σ i).val + 1)).card ≤ 1

theorem isTailMonotone_def {m : ℕ} (n k : ℕ) (σ : Equiv.Perm (Fin m)) : IsTailMonotone n k σ =
    (m = n + k ∧ 0 < k ∧ ((oneLineWord σ).drop n).SortedGT ∧
      (∃ hlt : n < m, (σ ⟨n, hlt⟩).val + 1 = m) ∧
      ((Finset.univ : Finset (Fin m)).filter
        (fun i ↦ i.val < n ∧ n < (σ i).val + 1)).card ≤ 1) := by rfl

@[simp, grind =] theorem isTailMonotone_iff {m : ℕ} {n k : ℕ} {σ : Equiv.Perm (Fin m)} :
    IsTailMonotone n k σ ↔ m = n + k ∧ 0 < k ∧ ((oneLineWord σ).drop n).SortedGT ∧
      (∃ hlt : n < m, (σ ⟨n, hlt⟩).val + 1 = m) ∧
      ((Finset.univ : Finset (Fin m)).filter
        (fun i ↦ i.val < n ∧ n < (σ i).val + 1)).card ≤ 1 := by rfl

/-- Count of prefix indices `< n` with 1-indexed entry `> x` in `oneLineWord σ`. -/
theorem card_filter_lt_gt_eq_countP_take {m : ℕ} (σ : Equiv.Perm (Fin m)) (n x : ℕ)
    (hn : n ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val < n ∧ x < (σ i).val + 1)).card =
      ((oneLineWord σ).take n).countP (fun y ↦ decide (x < y)) := by
  have htake_eq : (oneLineWord σ).take n =
      (List.finRange n).map fun i : Fin n ↦ (σ ⟨i.val, i.isLt.trans_le hn⟩).val + 1 :=
    List.ext_getElem (by simp [hn]) fun _ _ _ ↦ by rw [List.getElem_take, getElem_oneLineWord]; simp
  rw [htake_eq, List.countP_map, Function.comp_def, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  refine (Finset.card_nbij (fun i : Fin n ↦ (⟨i.val, i.isLt.trans_le hn⟩ : Fin m))
    (fun i hi ↦ ?_) (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    (fun j hj ↦ ?_)).symm
  · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hi
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, hi⟩)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj.1⟩, Finset.mem_coe.mpr (List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hj.2⟩)), Fin.ext rfl⟩

private theorem take_succ_eq_append_getElem {α : Type*} (w : List α) {i : ℕ} (hi : i < w.length) :
    w.take (i + 1) = w.take i ++ [w[i]] := List.take_add_one (l := w) ▸ by simp [hi]

private theorem tailMonotone_entry_lt {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ) {i j : ℕ} (hij : i < j) (hj : j < k) :
    (oneLineWord σ)[n + j]'(by rw [length_oneLineWord]; have := hσ.1; omega) <
      (oneLineWord σ)[n + i]'(by rw [length_oneLineWord]; have := hσ.1; omega) := by
  have hlen : ((oneLineWord σ).drop n).length = k := by simp [hσ.1]
  simpa [List.getElem_drop] using List.pairwise_iff_getElem.mp hσ.2.2.1.pairwise i j
    (hlen ▸ hij.trans hj) (hlen ▸ hj) hij

/-- Strict growth of displacement-path length across consecutive tail entries. -/
theorem displacementPath_tail_step_lt {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ) {z : ℕ} (hz1 : 1 < z) (hzk : z ≤ k) :
    (displacementPath
      ((oneLineWord σ)[n + z - 2]'(by rw [length_oneLineWord]; have := hσ.1; omega))
      (robinsonSchensted ((oneLineWord σ).take (n + z - 2))).1).length <
    (displacementPath
      ((oneLineWord σ)[n + z - 1]'(by rw [length_oneLineWord]; have := hσ.1; omega))
      (robinsonSchensted ((oneLineWord σ).take (n + z - 1))).1).length := by
  have hm := hσ.1
  have hlt : (oneLineWord σ)[n + z - 1]'(by rw [length_oneLineWord]; omega) <
      (oneLineWord σ)[n + z - 2]'(by rw [length_oneLineWord]; omega) := by
    have := tailMonotone_entry_lt hσ (i := z - 2) (j := z - 1) (by omega) (by omega)
    convert this using 2 <;> omega
  have htake : (oneLineWord σ).take (n + z - 1) =
      (oneLineWord σ).take (n + z - 2) ++
        [(oneLineWord σ)[n + z - 2]'(by rw [length_oneLineWord]; omega)] := by
    rw [show n + z - 1 = (n + z - 2) + 1 by omega]
    exact take_succ_eq_append_getElem (oneLineWord σ) (by rw [length_oneLineWord]; omega)
  rw [htake, robinsonSchensted_append_singleton, length_displacementPath,
    length_displacementPath]
  exact Nat.succ_lt_succ (rowInsertIndex_lt_of_lt hlt)

/-- **Displacement-path left shift for `(n, k)`-tail-monotone permutations**: for every `1 < z ≤ k`
and `r < |Δ(σ_{n+z-1})|`, the next tail entry modifies a column weakly to the left in row `r`. -/
theorem displacementPath_tailMonotone_le {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ) {z r : ℕ} (hz1 : 1 < z) (hzk : z ≤ k)
    (hr : r < (displacementPath
      ((oneLineWord σ)[n + z - 2]'(by rw [length_oneLineWord]; have := hσ.1; omega))
      (robinsonSchensted ((oneLineWord σ).take (n + z - 2))).1).length) :
    (displacementPath
      ((oneLineWord σ)[n + z - 1]'(by rw [length_oneLineWord]; have := hσ.1; omega))
      (robinsonSchensted ((oneLineWord σ).take (n + z - 1))).1)[r]'(
        hr.trans (displacementPath_tail_step_lt hσ hz1 hzk)) ≤
      (displacementPath
        ((oneLineWord σ)[n + z - 2]'(by rw [length_oneLineWord]; have := hσ.1; omega))
        (robinsonSchensted ((oneLineWord σ).take (n + z - 2))).1)[r] := by
  have hm := hσ.1
  have hlt : (oneLineWord σ)[n + z - 1]'(by rw [length_oneLineWord]; omega) <
      (oneLineWord σ)[n + z - 2]'(by rw [length_oneLineWord]; omega) := by
    have := tailMonotone_entry_lt hσ (i := z - 2) (j := z - 1) (by omega) (by omega)
    convert this using 2 <;> omega
  have htake : (oneLineWord σ).take (n + z - 1) =
      (oneLineWord σ).take (n + z - 2) ++
        [(oneLineWord σ)[n + z - 2]'(by rw [length_oneLineWord]; omega)] := by
    rw [show n + z - 1 = (n + z - 2) + 1 by omega]
    exact take_succ_eq_append_getElem (oneLineWord σ) (by rw [length_oneLineWord]; omega)
  simpa only [htake, robinsonSchensted_append_singleton] using
    displacementPath_rowInsert_le_of_lt hlt
      (robinsonSchensted ((oneLineWord σ).take (n + z - 2))).1 hr

/-- **Counterexample in `S_5` to unguarded tail-monotone expansion**: the cyclic permutation `σ`
with 1-indexed one-line word `[3, 4, 2, 5, 1]` is `(3, 2)`-tail-monotone, yet its `z = 2`
displacement path has length `3 ≠ 2` and `Γ(P(σ)) = [3, 1, 1] ≠ [3, 2] = Γ(P(σ[1, 3])) + [1, 1]`. -/
theorem isTailMonotone_counterexample_five :
    ∃ σ : Equiv.Perm (Fin 5),
      oneLineWord σ = [3, 4, 2, 5, 1] ∧ IsCyclicPerm σ ∧ IsTailMonotone 3 2 σ ∧
        (displacementPath 1
          (robinsonSchensted ((oneLineWord σ).take 4)).1).length = 3 ∧
        (ofPartition (rskShape σ)).rowLens = [3, 1, 1] ∧
        (ofPartition (rskShape σ)).rowLens ≠
          addRowLens
            ((robinsonSchensted ((oneLineWord σ).take 3)).1.map List.length) [1, 1] := by
  let σ : Equiv.Perm (Fin 5) := ofOneLineWord [3, 4, 2, 5, 1] (by decide)
  have hw : oneLineWord σ = [3, 4, 2, 5, 1] := oneLineWord_ofOneLineWord _ _
  have hcyc : IsCyclicPerm σ := by
    let v : Equiv.Perm (Fin 5) := ofOneLineWord [1, 3, 2, 4, 5] (by decide)
    refine isCyclicPerm_of_fin_cycle (by decide) (v := v) ?_ (by ext; simp [σ, v])
    intro i hi; rcases i with _ | _ | _ | _ | i
    · ext; simp [σ, v]
    · ext; simp [σ, v]
    · ext; simp [σ, v]
    · ext; simp [σ, v]
    · omega
  have htm : IsTailMonotone 3 2 σ := by
    rw [isTailMonotone_iff, card_filter_lt_gt_eq_countP_take σ 3 3 (by decide), hw]
    exact ⟨rfl, by decide, by decide, ⟨by decide, by simp [σ]⟩, by decide⟩
  have ht3 : (robinsonSchensted ([3, 4, 2] : List ℕ)).1 = [[2, 4], [3]] := by
    rw [robinsonSchensted_fst_eq_foldl]; simp [rowInsert_cons_elim_nat]
  have ht4 : (robinsonSchensted ([3, 4, 2, 5] : List ℕ)).1 = [[2, 4, 5], [3]] := by
    rw [robinsonSchensted_fst_eq_foldl]; simp [rowInsert_cons_elim_nat]
  have ht5 : (robinsonSchensted ([3, 4, 2, 5, 1] : List ℕ)).1 = [[1, 4, 5], [2], [3]] := by
    rw [robinsonSchensted_fst_eq_foldl]
    simp [rowInsert_cons_elim_nat, rowBump_cons]
  have hdisp : (displacementPath 1
      (robinsonSchensted ((oneLineWord σ).take 4)).1).length = 3 := by
    rw [hw, show ([3, 4, 2, 5, 1] : List ℕ).take 4 = [3, 4, 2, 5] from rfl, ht4]
    simp [rowBump_cons]
  have hshape : (ofPartition (rskShape σ)).rowLens = [3, 1, 1] := by
    rw [rowLens_ofPartition_rskShape_eq_oneLineWord, hw, ht5]; rfl
  refine ⟨σ, hw, hcyc, htm, hdisp, hshape, ?_⟩
  rw [hshape, hw, show ([3, 4, 2, 5, 1] : List ℕ).take 3 = [3, 4, 2] from rfl, ht3]; simp

section RepairedTailMonotone

private theorem mem_getD_rowInsert_cases {α : Type*} [LinearOrder α] {x a : α}
    {rows : List (List α)} {r : ℕ} (ha : a ∈ (rowInsert x rows).getD r []) :
    (r = 0 ∧ a = x) ∨ a ∈ rows.getD r [] ∨ (0 < r ∧ a ∈ rows.getD (r - 1) []) := by
  induction rows generalizing x r with
  | nil =>
    cases r with
    | zero =>
      simp only [rowInsert_nil, List.getD_cons_zero, List.mem_singleton] at ha
      exact Or.inl ⟨rfl, ha⟩
    | succ _ => simp [rowInsert_nil] at ha
  | cons row rs ih =>
    cases r with
    | zero =>
      have hp := rowBump_perm x row
      have hmem : a ∈ (rowBump x row).1 := by
        cases hb : (rowBump x row).2 with
        | none => simpa [rowInsert_cons_of_eq_none rs hb] using ha
        | some _ => simpa [rowInsert_cons_of_eq_some rs hb] using ha
      rcases List.mem_cons.mp (hp.mem_iff.mp (List.mem_append_left _ hmem)) with rfl | har
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl har)
    | succ r =>
      cases hb : (rowBump x row).2 with
      | none =>
        rw [rowInsert_cons_of_eq_none rs hb, List.getD_cons_succ] at ha
        exact Or.inr (Or.inl ha)
      | some _ =>
        rw [rowInsert_cons_of_eq_some rs hb, List.getD_cons_succ] at ha
        rcases ih ha with ⟨rfl, rfl⟩ | hcur | ⟨_, hprev⟩
        · exact Or.inr (Or.inr ⟨Nat.succ_pos 0, mem_of_rowBump_snd_eq_some hb⟩)
        · exact Or.inr (Or.inl hcur)
        · refine Or.inr (Or.inr ⟨Nat.succ_pos r, ?_⟩)
          cases r with | zero => omega | succ _ => exact hprev

private theorem max_notMem_tail_row {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ r : ℕ, j ≤ r →
      m ∉ ((robinsonSchensted ((oneLineWord σ).take (n + j))).1).getD r [] := by
  have hm := hσ.1; obtain ⟨hlt_n, hval_n⟩ := hσ.2.2.2.1
  have hwn : (oneLineWord σ)[n]'(by rw [length_oneLineWord]; exact hlt_n) = m := by
    rw [getElem_oneLineWord]; exact hval_n
  intro j hj1; induction j with
  | zero => omega
  | succ j ih =>
    intro hjk r hjr hmem; cases j with
    | zero =>
      have hlt_w : n < (oneLineWord σ).length := by rw [length_oneLineWord]; exact hlt_n
      have htake : (oneLineWord σ).take (n + 1) = (oneLineWord σ).take n ++ [m] := by
        rw [take_succ_eq_append_getElem (oneLineWord σ) hlt_w, hwn]
      rw [htake, robinsonSchensted_append_singleton] at hmem
      have hm_in_t0 : m ∈ (robinsonSchensted ((oneLineWord σ).take n)).1.flatten := by
        rcases mem_getD_rowInsert_cases hmem with ⟨rfl, -⟩ | h1 | ⟨_, h2⟩
        · omega
        · exact List.mem_flatten_of_mem_getD h1
        · exact List.mem_flatten_of_mem_getD h2
      have hm_take := (flatten_robinsonSchensted_fst_perm _).mem_iff.mp hm_in_t0
      have hnodup := (List.take_append_drop n (oneLineWord σ)).symm ▸ nodup_oneLineWord σ
      have h0_lt : 0 < ((oneLineWord σ).drop n).length := by simp [hm]; omega
      have hm_drop : m ∈ (oneLineWord σ).drop n := by
        have hmem0 := List.getElem_mem h0_lt
        rwa [show ((oneLineWord σ).drop n)[0]'h0_lt = m by simp [List.getElem_drop, hwn]] at hmem0
      exact (List.nodup_append.mp hnodup).2.2 m hm_take m hm_drop rfl
    | succ j' =>
      set idx := j' + 1
      have htake : (oneLineWord σ).take (n + (idx + 1)) =
          (oneLineWord σ).take (n + idx) ++
            [(oneLineWord σ)[n + idx]'(by rw [length_oneLineWord]; omega)] := by
        rw [show n + (idx + 1) = (n + idx) + 1 by omega]
        exact take_succ_eq_append_getElem (oneLineWord σ) (by rw [length_oneLineWord]; omega)
      rw [htake, robinsonSchensted_append_singleton] at hmem
      have hlt_m : (oneLineWord σ)[n + idx]'(by rw [length_oneLineWord]; omega) < m :=
        (tailMonotone_entry_lt hσ (i := 0) (j := idx) (Nat.succ_pos j') (by omega)).trans_eq
          (by simpa using hwn)
      rcases mem_getD_rowInsert_cases hmem with ⟨rfl, _⟩ | h1 | ⟨_, h2⟩
      · omega
      · exact ih (Nat.succ_pos j') (by omega) r (by omega) h1
      · exact ih (Nat.succ_pos j') (by omega) (r - 1) (by omega) h2

private theorem rowInsertIndex_tailMonotone_le {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ)
    (hbound : ∀ hlt : n + k - 1 < m, n ≤ (σ ⟨n + k - 1, hlt⟩).val + 1)
    {j : ℕ} (hjk : j < k) :
    rowInsertIndex
      ((oneLineWord σ)[n + j]'(by rw [length_oneLineWord]; have := hσ.1; omega))
      (robinsonSchensted ((oneLineWord σ).take (n + j))).1 ≤ j := by
  have hm := hσ.1; obtain ⟨hlt_n, hval_n⟩ := hσ.2.2.2.1
  have hwn : (oneLineWord σ)[n]'(by rw [length_oneLineWord]; exact hlt_n) = m := by
    rw [getElem_oneLineWord]; exact hval_n
  cases j with
  | zero =>
    simp only [Nat.add_zero, hwn, Nat.le_zero]
    refine rowInsertIndex_of_forall_le fun y hy ↦ ?_
    have hflat : y ∈ (robinsonSchensted ((oneLineWord σ).take n)).1.flatten := by
      cases hrows : (robinsonSchensted ((oneLineWord σ).take n)).1 with
      | nil => simp [hrows] at hy
      | cons r0 _ => exact List.mem_flatten.mpr ⟨r0, List.mem_cons_self, by simpa [hrows] using hy⟩
    exact ((mem_oneLineWord_iff σ).mp
      (List.mem_of_mem_take ((flatten_robinsonSchensted_fst_perm _).mem_iff.mp hflat))).2
  | succ j' =>
    set j := j' + 1; by_contra hnot
    let x := (oneLineWord σ)[n + j]'(by rw [length_oneLineWord]; omega)
    let T := (robinsonSchensted ((oneLineWord σ).take (n + j))).1
    let b := displacedElems x T
    have hblen : j + 1 ≤ b.length := by
      dsimp only [b]; rw [length_displacedElems]; exact Nat.lt_of_not_ge hnot
    have hbj_lt : j < b.length := Nat.lt_of_succ_le hblen
    have hnot_m : m ∉ T.getD j [] := max_notMem_tail_row hσ j (Nat.succ_pos j') hjk.le j le_rfl
    have hbj_mem_row : b[j]'hbj_lt ∈ T.getD j [] := by
      rw [List.getD_eq_getElem _ _ (lt_length_rows_of_lt_displacedElems hbj_lt),
        getElem_displacedElems x T hbj_lt]
      exact List.getElem_mem _
    have hbj_ne_m : b[j]'hbj_lt ≠ m := fun heq ↦ hnot_m (heq ▸ hbj_mem_row)
    have hb_in_take : ∀ y ∈ b, y ∈ (oneLineWord σ).take (n + j) := fun y hy ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; rw [getElem_displacedElems x T hi]
      exact (flatten_robinsonSchensted_fst_perm _).mem_iff.mp
        (List.mem_flatten.mpr ⟨_, List.getElem_mem _, List.getElem_mem _⟩)
    have hbj_lt_m : b[j]'hbj_lt < m := by
      have := ((mem_oneLineWord_iff σ).mp
        (List.mem_of_mem_take (hb_in_take _ (List.getElem_mem hbj_lt)))).2; omega
    have hb_sort : b.SortedLT := sortedLT_displacedElems x T
    have hm_notMem_btake : m ∉ b.take (j + 1) := fun hm_mem ↦ by
      obtain ⟨i, hi, him⟩ := List.getElem_of_mem hm_mem
      rw [List.length_take_of_le hblen] at hi; rw [List.getElem_take] at him
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hilt
      · exact hbj_ne_m him
      · have := List.pairwise_iff_getElem.mp hb_sort.pairwise i j (hilt.trans hbj_lt) hbj_lt hilt
        omega
    let u := b.take (j + 1) ++ [m]
    have hu_nodup : u.Nodup := List.nodup_append.mpr
      ⟨hb_sort.nodup.take, List.nodup_singleton m,
        fun y hy a ha hya ↦ hm_notMem_btake ((List.mem_singleton.mp ha ▸ hya) ▸ hy)⟩
    have hx_lt_m : x < m :=
      (lt_of_mem_displacedElems x T _ (List.getElem_mem hbj_lt)).trans hbj_lt_m
    have hcount_lo : j + 2 ≤ ((oneLineWord σ).take (n + j)).countP (fun y ↦ decide (x < y)) := by
      have hcard : u.toFinset.card ≤ (((oneLineWord σ).take (n + j)).filter
          (fun y ↦ decide (x < y))).length :=
        (Finset.card_le_card fun y hy ↦ by
          rw [List.mem_toFinset] at hy ⊢
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_filter.mpr ⟨hb_in_take y (List.mem_of_mem_take hy),
              decide_eq_true (lt_of_mem_displacedElems x T y (List.mem_of_mem_take hy))⟩
          · rw [List.mem_singleton.mp hy]
            have hn_lt : n < ((oneLineWord σ).take (n + j)).length := by
              rw [List.length_take_of_le (by rw [length_oneLineWord]; omega)]; omega
            have hmem_take := List.getElem_mem hn_lt; rw [List.getElem_take.trans hwn] at hmem_take
            exact List.mem_filter.mpr ⟨hmem_take, decide_eq_true hx_lt_m⟩).trans
        (List.toFinset_card_le _)
      rw [List.toFinset_card_of_nodup hu_nodup, ← List.countP_eq_length_filter] at hcard
      dsimp only [u] at hcard
      rw [List.length_append, List.length_take_of_le hblen, List.length_singleton] at hcard
      exact hcard
    have hnx : n ≤ x := by
      have hlast_ge : n ≤ (oneLineWord σ)[n + k - 1]'(by rw [length_oneLineWord]; omega) := by
        rw [getElem_oneLineWord]; exact hbound (by omega)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with heqk | hlt_k
      · exact hlast_ge.trans_eq (by dsimp only [x]; congr 1; omega)
      · have hgt : (oneLineWord σ)[n + k - 1]'(by rw [length_oneLineWord]; omega) < x := by
          have := tailMonotone_entry_lt hσ (i := j) (j := k - 1) (by omega) (by omega)
          dsimp only [x]; convert this using 2; omega
        omega
    have h1 : ((oneLineWord σ).take n).countP (fun y ↦ decide (x < y)) ≤ 1 :=
      (List.countP_mono_left fun y _ hxy ↦
        decide_eq_true (lt_of_le_of_lt hnx (of_decide_eq_true hxy))).trans
        ((card_filter_lt_gt_eq_countP_take σ n n (by omega)).symm ▸ hσ.2.2.2.2)
    have h2 : (((oneLineWord σ).drop n).take j).countP (fun y ↦ decide (x < y)) ≤ j :=
      List.countP_le_length.trans (List.length_take_le _ _)
    rw [List.take_add, List.countP_append] at hcount_lo; omega

private theorem rowInsertIndex_tailMonotone_eq {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ)
    (hbound : ∀ hlt : n + k - 1 < m, n ≤ (σ ⟨n + k - 1, hlt⟩).val + 1) :
    ∀ (j : ℕ) (hjk : j < k),
      rowInsertIndex
        ((oneLineWord σ)[n + j]'(by rw [length_oneLineWord]; have := hσ.1; omega))
        (robinsonSchensted ((oneLineWord σ).take (n + j))).1 = j := by
  intro j; induction j with
  | zero => exact fun h0k ↦ Nat.le_zero.mp (rowInsertIndex_tailMonotone_le hσ hbound h0k)
  | succ j ih =>
    intro hjk; have hm := hσ.1
    have ih' := ih (Nat.lt_of_succ_lt hjk); have hhi := rowInsertIndex_tailMonotone_le hσ hbound hjk
    have htake : (oneLineWord σ).take (n + (j + 1)) =
        (oneLineWord σ).take (n + j) ++
          [(oneLineWord σ)[n + j]'(by rw [length_oneLineWord]; omega)] := by
      rw [show n + (j + 1) = (n + j) + 1 by omega]
      exact take_succ_eq_append_getElem (oneLineWord σ) (by rw [length_oneLineWord]; omega)
    have hstep := rowInsertIndex_lt_of_lt
      (rows := (robinsonSchensted ((oneLineWord σ).take (n + j))).1)
      (tailMonotone_entry_lt hσ (Nat.lt_succ_self j) hjk)
    rw [ih'] at hstep
    have hlo : j < rowInsertIndex
        ((oneLineWord σ)[n + (j + 1)]'(by rw [length_oneLineWord]; omega))
        (robinsonSchensted ((oneLineWord σ).take (n + (j + 1)))).1 := by
      rw [htake, robinsonSchensted_append_singleton]; exact hstep
    omega

/-- **Repaired displacement-path length formula**: if `IsTailMonotone n k σ` and `n ≤ σ_{n+k}`,
then for every `1 ≤ z ≤ k` the `z`-th tail entry has displacement-path length `z`. -/
theorem length_displacementPath_tailMonotone_eq {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ)
    (hbound : ∀ hlt : n + k - 1 < m, n ≤ (σ ⟨n + k - 1, hlt⟩).val + 1)
    {z : ℕ} (hz1 : 1 ≤ z) (hzk : z ≤ k) :
    (displacementPath
      ((oneLineWord σ)[n + z - 1]'(by rw [length_oneLineWord]; have := hσ.1; omega))
      (robinsonSchensted ((oneLineWord σ).take (n + z - 1))).1).length = z := by
  have heq := rowInsertIndex_tailMonotone_eq hσ hbound (z - 1) (by omega)
  have hidx : n + (z - 1) = n + z - 1 := by omega
  simp only [hidx] at heq; rw [length_displacementPath, heq]; omega

/-- **Repaired displacement-path expansion lemma**: for an `(n, k)`-tail-monotone permutation `σ`
satisfying `n ≤ σ_{n+k}` and every `1 < z ≤ k`, `|Δ(σ_{n+z})| = |Δ(σ_{n+z-1})| + 1`. -/
theorem length_displacementPath_tailMonotone_succ {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ)
    (hbound : ∀ hlt : n + k - 1 < m, n ≤ (σ ⟨n + k - 1, hlt⟩).val + 1)
    {z : ℕ} (hz1 : 1 < z) (hzk : z ≤ k) :
    (displacementPath
      ((oneLineWord σ)[n + z - 1]'(by rw [length_oneLineWord]; have := hσ.1; omega))
      (robinsonSchensted ((oneLineWord σ).take (n + z - 1))).1).length =
      (displacementPath
        ((oneLineWord σ)[n + z - 2]'(by rw [length_oneLineWord]; have := hσ.1; omega))
        (robinsonSchensted ((oneLineWord σ).take (n + z - 2))).1).length + 1 := by
  have h1 := length_displacementPath_tailMonotone_eq hσ hbound (by omega : 1 ≤ z) hzk
  have h2 := length_displacementPath_tailMonotone_eq hσ hbound (z := z - 1) (by omega) (by omega)
  have heq : n + (z - 1) - 1 = n + z - 2 := by omega
  simp only [heq] at h2; omega

private theorem list_eq_of_zero_notMem_of_getD_eq {l₁ l₂ : List ℕ}
    (hz₁ : 0 ∉ l₁) (hz₂ : 0 ∉ l₂) (hget : ∀ i : ℕ, l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hget l₁.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at h
      exact hz₂ (h ▸ List.getElem_mem hlt)
    · have h := hget l₂.length
      rw [List.getD_eq_getElem _ _ hgt, List.getD_eq_default _ _ le_rfl] at h
      exact hz₁ (h.symm ▸ List.getElem_mem hgt)
  exact List.ext_getElem hlen fun i hi₁ hi₂ ↦ by
    rw [← List.getD_eq_getElem _ 0 hi₁, ← List.getD_eq_getElem _ 0 hi₂]; exact hget i

/-- **Descending sequence concatenation theorem (replicate form)**: if `IsTailMonotone n k σ` and
`n ≤ σ_{n+k}`, then `Γ(P(σ)) = Γ(P(σ[1, n])) + (1^k)`. -/
theorem rowLens_ofPartition_rskShape_tailMonotone_replicate {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ)
    (hbound : ∀ hlt : n + k - 1 < m, n ≤ (σ ⟨n + k - 1, hlt⟩).val + 1) :
    (ofPartition (rskShape σ)).rowLens =
      addRowLens ((robinsonSchensted ((oneLineWord σ).take n)).1.map List.length)
        (List.replicate k 1) := by
  have hm := hσ.1
  have hstep : ∀ j : ℕ, j ≤ k → ∀ i : ℕ,
      (((robinsonSchensted ((oneLineWord σ).take (n + j))).1).getD i []).length =
        (((robinsonSchensted ((oneLineWord σ).take n)).1).getD i []).length +
          if i < j then 1 else 0 := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      intro hjk i
      have htake : (oneLineWord σ).take (n + (j + 1)) =
          (oneLineWord σ).take (n + j) ++
            [(oneLineWord σ)[n + j]'(by rw [length_oneLineWord]; omega)] := by
        rw [show n + (j + 1) = (n + j) + 1 by omega]
        exact take_succ_eq_append_getElem (oneLineWord σ) (by rw [length_oneLineWord]; omega)
      rw [htake, robinsonSchensted_append_singleton, length_getD_rowInsert,
        rowInsertIndex_tailMonotone_eq hσ hbound j (Nat.lt_of_succ_le hjk), ih (by omega) i]
      split_ifs <;> omega
  have htake_all : (oneLineWord σ).take (n + k) = oneLineWord σ :=
    List.take_of_length_le (by rw [length_oneLineWord, hm])
  rw [rowLens_ofPartition_rskShape_eq_oneLineWord]
  refine list_eq_of_zero_notMem_of_getD_eq ?_ ?_ fun i ↦ ?_
  · intro hz; obtain ⟨r, hr, hlen0⟩ := List.mem_map.mp hz
    exact (isTableauRows_robinsonSchensted_fst (oneLineWord σ)).nil_notMem
      ((List.length_eq_zero_iff.mp hlen0) ▸ hr)
  · intro hz; obtain ⟨i, hi, hi0⟩ := List.getElem_of_mem hz
    rw [getElem_addRowLens] at hi0
    rw [length_addRowLens, List.length_map, List.length_replicate] at hi
    rcases lt_max_iff.mp hi with hi_t0 | hi_k
    · rw [List.getD_eq_getElem _ _ (by simpa using hi_t0), List.getElem_map] at hi0
      have hlen0 := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right hi0)
      exact (isTableauRows_robinsonSchensted_fst ((oneLineWord σ).take n)).nil_notMem
        (hlen0 ▸ List.getElem_mem hi_t0)
    · rw [List.getD_replicate 1 hi_k] at hi0; omega
  · rw [getD_addRowLens]
    have h1 : ((robinsonSchensted (oneLineWord σ)).1.map List.length).getD i 0 =
        ((robinsonSchensted (oneLineWord σ)).1.getD i []).length :=
      List.getD_map _ [] List.length
    have h2 : ((robinsonSchensted ((oneLineWord σ).take n)).1.map List.length).getD i 0 =
        ((robinsonSchensted ((oneLineWord σ).take n)).1.getD i []).length :=
      List.getD_map _ [] List.length
    have h3 : (List.replicate k 1).getD i 0 = if i < k then 1 else 0 := by
      split_ifs with hik
      · exact List.getD_replicate 1 hik
      · exact List.getD_eq_default _ _ (by simp; omega)
    have hfinal := hstep k le_rfl i
    rw [htake_all] at hfinal; rw [h1, h2, h3, hfinal]

/-- **Descending sequence concatenation theorem**: if `IsTailMonotone n k σ` and `n ≤ σ_{n+k}`,
then `Γ(P(σ)) = Γ(P(σ[1, n])) + Γ(P(σ[n + 1, n + k]))`. -/
theorem rowLens_ofPartition_rskShape_tailMonotone {m n k : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsTailMonotone n k σ)
    (hbound : ∀ hlt : n + k - 1 < m, n ≤ (σ ⟨n + k - 1, hlt⟩).val + 1) :
    (ofPartition (rskShape σ)).rowLens =
      addRowLens ((robinsonSchensted ((oneLineWord σ).take n)).1.map List.length)
        ((robinsonSchensted ((oneLineWord σ).drop n)).1.map List.length) := by
  have hdrop_len : ((oneLineWord σ).drop n).length = k := by
    rw [List.length_drop, length_oneLineWord, hσ.1]; omega
  rw [map_length_robinsonSchensted_fst_of_sortedGT hσ.2.2.1, hdrop_len]
  exact rowLens_ofPartition_rskShape_tailMonotone_replicate hσ hbound

end RepairedTailMonotone

/-- Concrete benchmark on `σ = [4, 1, 2, 7, 3, 8, 6, 5]`: `σ` is `(5, 3)`-tail-monotone with
`σ_8 = 5 ≥ 5`, `P(σ[1, 5]) = [[1, 2, 3], [4, 7]]`, `P(σ) = [[1, 2, 3, 5], [4, 6, 8], [7]]`, and
RSK shape `[4, 3, 1] = [3, 2] + [1, 1, 1]`. -/
theorem tailMonotone_example_eight :
    let σ : Equiv.Perm (Fin 8) := ofOneLineWord [4, 1, 2, 7, 3, 8, 6, 5] (by decide)
    IsTailMonotone 5 3 σ ∧
      (∀ hlt : 5 + 3 - 1 < 8, 5 ≤ (σ ⟨5 + 3 - 1, hlt⟩).val + 1) ∧
      (robinsonSchensted ((oneLineWord σ).take 5)).1 = [[1, 2, 3], [4, 7]] ∧
      (robinsonSchensted (oneLineWord σ)).1 = [[1, 2, 3, 5], [4, 6, 8], [7]] ∧
      (ofPartition (rskShape σ)).rowLens = [4, 3, 1] := by
  intro σ
  have hw : oneLineWord σ = [4, 1, 2, 7, 3, 8, 6, 5] := oneLineWord_ofOneLineWord _ _
  have ht5 : (robinsonSchensted ([4, 1, 2, 7, 3] : List ℕ)).1 = [[1, 2, 3], [4, 7]] := by
    rw [robinsonSchensted_fst_eq_foldl]
    simp [rowInsert_cons_elim_nat, rowBump_cons]
  have ht8 : (robinsonSchensted ([4, 1, 2, 7, 3, 8, 6, 5] : List ℕ)).1 =
      [[1, 2, 3, 5], [4, 6, 8], [7]] := by
    rw [robinsonSchensted_fst_eq_foldl]
    simp [rowInsert_cons_elim_nat, rowBump_cons]
  refine ⟨?_, fun _ ↦ by simp [σ], ?_, ?_, ?_⟩
  · rw [isTailMonotone_iff, card_filter_lt_gt_eq_countP_take σ 5 5 (by decide), hw]
    exact ⟨rfl, by decide, by decide, ⟨by decide, by simp [σ]⟩, by decide⟩
  · rw [hw]; exact ht5
  · rw [hw]; exact ht8
  · rw [rowLens_ofPartition_rskShape_eq_oneLineWord, hw, ht8]; rfl

end Papers.arxiv_2301_07216
