module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arroyuelo, Adrián Gómez-Brandón,
   Gonzalo Navarro, "Evaluating Regular Path Queries on Compressed Adjacency Matrices",
   arXiv:2307.14930, https://arxiv.org/abs/2307.14930. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2307_14930.BooleanMatrix

/-!
# CSR/CSC Dual Sparse Matrix Baseline and Schoor's Multiplication Algorithm

Formalizes Section 5.1 (`main.tex:321-333`) and Appendix B (`main.tex:460`) of Arroyuelo,
Gómez-Brandón, and Navarro (*Evaluating Regular Path Queries on Compressed Adjacency
Matrices*, `arXiv:2307.14930`).

## Main definitions

* `CompressedView`, `CompressedView.IsWellFormed`, `CompressedView.toThreeArrays`:
  strictly sorted sparse adjacency view modeling CSR (row-wise) and CSC (column-wise)
  representations (`main.tex:323`).
* `DualSparseMatrix`, `DualSparseMatrix.IsWellFormed`, `DualSparseMatrix.ofMatrix`,
  `DualSparseMatrix.toMatrix`: dual CSR+CSC Boolean sparse matrix structure (`main.tex:323`).
* `DualSparseMatrix.swapViews`: `O(1)` transposition by exchanging CSR and CSC views
  (`main.tex:325`).
* `mergeSorted`, `mergeSortedSteps`, `mergeViews`, `mergeViewsSteps`, `DualSparseMatrix.add`:
  linear-time sorted-merge Boolean sum (`main.tex:325`).
* `schoorIntersect`, `schoorPairs`: Schoor's sparse multiplication intersecting nonempty
  columns of `A` with nonempty rows of `B` and emitting their Cartesian products
  (`main.tex:325, 460`).
* `DualSparseMatrix.restrictRow`, `DualSparseMatrix.restrictCol`: sparse row/column
  restrictions (`main.tex:332`).

## Main results

* `DualSparseMatrix.toMatrix_ofMatrix`, `DualSparseMatrix.ofMatrix_isWellFormed`:
  exact bijection and well-formedness of the CSR/CSC baseline.
* `DualSparseMatrix.toMatrix_swapViews`, `DualSparseMatrix.swapViews_isWellFormed`:
  `O(1)` view-swap transposition correctness (`main.tex:325`).
* `DualSparseMatrix.toMatrix_add`, `DualSparseMatrix.add_isWellFormed`,
  `mergeViewsSteps_le`: exactness and `O(a + b)` work bound of sorted-merge Boolean sum
  (`main.tex:325`).
* `mem_schoorPairs_iff`, `length_schoorPairs_le`:
  exact correctness and outer-product work bound of Schoor's algorithm
  (`main.tex:325, 460`).
* `DualSparseMatrix.toMatrix_restrictRow`, `DualSparseMatrix.toMatrix_restrictCol`:
  exactness of restricted sparse lookup (`main.tex:332`).
-/

public section

namespace Papers.arxiv_2307_14930

open scoped Matrix

/-! ### Sorted merge and work bounds (`main.tex:325`) -/

section SortedMerge

variable {V : Type*} [LinearOrder V]

/-- Linear-time union merge of two strictly increasing lists (`main.tex:325`). -/
public def mergeSorted : List V → List V → List V
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeSorted xs (y :: ys)
    else if y < x then y :: mergeSorted (x :: xs) ys
    else x :: mergeSorted xs ys

/-- Number of elementary comparison/emit steps performed by `mergeSorted`. -/
public def mergeSortedSteps : List V → List V → ℕ
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys =>
    if x < y then 1 + mergeSortedSteps xs (y :: ys)
    else if y < x then 1 + mergeSortedSteps (x :: xs) ys
    else 1 + mergeSortedSteps xs ys

/-- Exact membership characterization of `mergeSorted`. -/
public theorem mem_mergeSorted_iff (xs ys : List V) (z : V) :
    z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  fun_induction mergeSorted xs ys with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys hlt ih =>
    simp only [List.mem_cons, ih]
    tauto
  | case4 x xs y ys h1 h2 ih =>
    simp only [List.mem_cons, ih]
    tauto
  | case5 x xs y ys h1 h2 ih =>
    have hxy : x = y := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst hxy
    simp only [List.mem_cons, ih]
    tauto

/-- `mergeSorted` preserves strict increasing order (`List.Pairwise (· < ·)`). -/
public theorem pairwise_mergeSorted {xs ys : List V}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (mergeSorted xs ys).Pairwise (· < ·) := by
  fun_induction mergeSorted xs ys with
  | case1 ys => exact hys
  | case2 xs => exact hxs
  | case3 x xs y ys hlt ih =>
    rw [List.pairwise_cons] at hxs ⊢
    refine ⟨?_, ih hxs.2 hys⟩
    intro z hz
    rw [mem_mergeSorted_iff] at hz
    rcases hz with hzx | hzy
    · exact hxs.1 z hzx
    · rw [List.mem_cons] at hzy
      rcases hzy with rfl | hzy'
      · exact hlt
      · exact lt_trans hlt ((List.pairwise_cons.mp hys).1 z hzy')
  | case4 x xs y ys h1 h2 ih =>
    rw [List.pairwise_cons] at hys ⊢
    refine ⟨?_, ih hxs hys.2⟩
    intro z hz
    rw [mem_mergeSorted_iff] at hz
    rcases hz with hzx | hzy
    · rw [List.mem_cons] at hzx
      rcases hzx with rfl | hzx'
      · exact h2
      · exact lt_trans h2 ((List.pairwise_cons.mp hxs).1 z hzx')
    · exact hys.1 z hzy
  | case5 x xs y ys h1 h2 ih =>
    have hxy : x = y := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst hxy
    rw [List.pairwise_cons] at hxs hys ⊢
    refine ⟨?_, ih hxs.2 hys.2⟩
    intro z hz
    rw [mem_mergeSorted_iff] at hz
    exact hz.elim (hxs.1 z) (hys.1 z)

/-- `mergeSorted` preserves nonemptiness whenever either input is nonempty. -/
public theorem mergeSorted_ne_nil_of_left {xs ys : List V} (h : xs ≠ []) :
    mergeSorted xs ys ≠ [] := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs =>
    cases ys with
    | nil => simp [mergeSorted]
    | cons y ys =>
      unfold mergeSorted
      split_ifs <;> simp

/-- Linear work bound `mergeSortedSteps xs ys ≤ xs.length + ys.length` (`main.tex:325`). -/
public theorem mergeSortedSteps_le (xs ys : List V) :
    mergeSortedSteps xs ys ≤ xs.length + ys.length := by
  fun_induction mergeSortedSteps xs ys with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys _ ih => simp only [List.length_cons] at ih ⊢; omega
  | case4 x xs y ys _ _ ih => simp only [List.length_cons] at ih ⊢; omega
  | case5 x xs y ys _ _ ih => simp only [List.length_cons] at ih ⊢; omega

end SortedMerge

/-! ### CSR / CSC views and dual sparse matrix representation (`main.tex:323-325`) -/

/-- A compressed sparse view (CSR for rows or CSC for columns) storing the nonempty primary
indices together with their strictly increasing lists of secondary indices (`main.tex:323`). -/
@[ext]
public structure CompressedView (V : Type*) where
  /-- Association list of `(primaryIndex, nonemptySortedSecondaryIndices)`. -/
  entries : List (V × List V)

/-- Membership test `(i, j)` in a `CompressedView`: `i` has an entry whose secondary list
contains `j`. -/
public def CompressedView.mem {V : Type*} (view : CompressedView V) (i j : V) : Prop :=
  ∃ js : List V, (i, js) ∈ view.entries ∧ j ∈ js

/-- Characterization of `CompressedView.mem`. -/
public theorem CompressedView.mem_iff {V : Type*} (view : CompressedView V) (i j : V) :
    view.mem i j ↔ ∃ js : List V, (i, js) ∈ view.entries ∧ j ∈ js :=
  Iff.rfl

/-- Total number of stored nonzero entries in a `CompressedView`. -/
public def CompressedView.nnzCount {V : Type*} (view : CompressedView V) : ℕ :=
  (view.entries.map fun p ↦ p.2.length).sum

/-- Well-formedness invariant for a `CompressedView`: primary indices are strictly sorted,
and each stored secondary list is nonempty and strictly sorted (`main.tex:323`). -/
public def CompressedView.IsWellFormed {V : Type*} [LinearOrder V]
    (view : CompressedView V) : Prop :=
  (view.entries.map Prod.fst).Pairwise (· < ·) ∧
  ∀ p ∈ view.entries, p.2 ≠ [] ∧ p.2.Pairwise (· < ·)

/-- Characterization of `CompressedView.IsWellFormed`. -/
public theorem CompressedView.isWellFormed_iff {V : Type*} [LinearOrder V]
    (view : CompressedView V) :
    view.IsWellFormed ↔
      (view.entries.map Prod.fst).Pairwise (· < ·) ∧
      ∀ p ∈ view.entries, p.2 ≠ [] ∧ p.2.Pairwise (· < ·) :=
  Iff.rfl

/-- Convert a `CompressedView` to the 3-array CSR/CSC layout `(keys, ptrs, vals)` described
in Section 5.1 (`main.tex:323`). -/
public def CompressedView.toThreeArrays {V : Type*} (view : CompressedView V) :
    List V × List ℕ × List V :=
  let keys := view.entries.map Prod.fst
  let lengths := view.entries.map fun p ↦ p.2.length
  let ptrs := lengths.scanl (· + ·) 0
  let vals := view.entries.flatMap Prod.snd
  (keys, ptrs, vals)

/-- The length of the flat value array in `toThreeArrays` equals `view.nnzCount`. -/
public theorem CompressedView.length_vals_toThreeArrays {V : Type*} (view : CompressedView V) :
    view.toThreeArrays.2.2.length = view.nnzCount := by
  unfold CompressedView.toThreeArrays CompressedView.nnzCount
  simp only [List.length_flatMap]

/-- Lookup the secondary index list for a primary key `i` in a `CompressedView`. -/
public def CompressedView.lookup {V : Type*} [DecidableEq V]
    (view : CompressedView V) (i : V) : List V :=
  match view.entries.find? fun p ↦ decide (p.1 = i) with
  | some p => p.2
  | none => []

private theorem mem_lookup_iff_aux {V : Type*} [LinearOrder V]
    (entries : List (V × List V)) (hkeys : (entries.map Prod.fst).Pairwise (· < ·))
    (i j : V) :
    j ∈ (match entries.find? fun p ↦ decide (p.1 = i) with | some p => p.2 | none => []) ↔
      ∃ js : List V, (i, js) ∈ entries ∧ j ∈ js := by
  induction entries with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, ks⟩
    rw [List.map_cons, List.pairwise_cons] at hkeys
    simp only [List.find?_cons]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true]
      constructor
      · intro hj
        exact ⟨ks, List.mem_cons_self, hj⟩
      · rintro ⟨js, hmem, hj⟩
        rw [List.mem_cons] at hmem
        rcases hmem with hEq | hrest
        · cases hEq
          exact hj
        · exfalso
          have hlt : k < k := hkeys.1 k (List.mem_map.mpr ⟨(k, js), hrest, rfl⟩)
          exact lt_irrefl k hlt
    · simp only [decide_eq_false hki]
      rw [ih hkeys.2]
      constructor
      · rintro ⟨js, hmem, hj⟩
        exact ⟨js, List.mem_cons_of_mem _ hmem, hj⟩
      · rintro ⟨js, hmem, hj⟩
        rw [List.mem_cons] at hmem
        rcases hmem with hEq | hrest
        · cases hEq
          exact absurd rfl hki
        · exact ⟨js, hrest, hj⟩

/-- For a well-formed `CompressedView`, `j ∈ view.lookup i ↔ view.mem i j`. -/
public theorem CompressedView.mem_lookup_iff {V : Type*} [LinearOrder V]
    {view : CompressedView V} (hwf : view.IsWellFormed) (i j : V) :
    j ∈ view.lookup i ↔ view.mem i j :=
  mem_lookup_iff_aux view.entries hwf.1 i j

/-- Linear-time sorted merge of two `CompressedView` entry lists (`main.tex:325`). -/
public def mergeViewEntries {V : Type*} [LinearOrder V] :
    List (V × List V) → List (V × List V) → List (V × List V)
  | [], bs => bs
  | as, [] => as
  | (i, js) :: as, (i', js') :: bs =>
    if i < i' then (i, js) :: mergeViewEntries as ((i', js') :: bs)
    else if i' < i then (i', js') :: mergeViewEntries ((i, js) :: as) bs
    else (i, mergeSorted js js') :: mergeViewEntries as bs

/-- Total elementary merge steps (key comparisons + secondary-list merge steps) of
`mergeViewEntries` (`main.tex:325`). -/
public def mergeViewSteps {V : Type*} [LinearOrder V] :
    List (V × List V) → List (V × List V) → ℕ
  | [], bs => (bs.map fun p ↦ p.2.length).sum
  | as, [] => (as.map fun p ↦ p.2.length).sum
  | (i, js) :: as, (i', js') :: bs =>
    if i < i' then js.length + mergeViewSteps as ((i', js') :: bs)
    else if i' < i then js'.length + mergeViewSteps ((i, js) :: as) bs
    else mergeSortedSteps js js' + mergeViewSteps as bs

/-- Exact membership characterization of `mergeViewEntries`. -/
public theorem mem_mergeViewEntries_iff {V : Type*} [LinearOrder V]
    (as bs : List (V × List V)) (i j : V) :
    (∃ ks, (i, ks) ∈ mergeViewEntries as bs ∧ j ∈ ks) ↔
      (∃ ks, (i, ks) ∈ as ∧ j ∈ ks) ∨ (∃ ks, (i, ks) ∈ bs ∧ j ∈ ks) := by
  fun_induction mergeViewEntries as bs with
  | case1 bs => simp
  | case2 as => simp
  | case3 r js as r' js' bs _ ih =>
    simp only [List.mem_cons, Prod.mk.injEq] at ih ⊢
    constructor
    · rintro ⟨ks, ⟨rfl, rfl⟩ | hmem, hj⟩
      · exact Or.inl ⟨ks, Or.inl ⟨rfl, rfl⟩, hj⟩
      · rcases ih.mp ⟨ks, hmem, hj⟩ with ⟨ks', hm, hj'⟩ | ⟨ks', hm, hj'⟩
        · exact Or.inl ⟨ks', Or.inr hm, hj'⟩
        · exact Or.inr ⟨ks', hm, hj'⟩
    · rintro (⟨ks, ⟨rfl, rfl⟩ | hm, hj⟩ | ⟨ks, hm, hj⟩)
      · exact ⟨ks, Or.inl ⟨rfl, rfl⟩, hj⟩
      · rcases ih.mpr (Or.inl ⟨ks, hm, hj⟩) with ⟨ks', hm', hj'⟩
        exact ⟨ks', Or.inr hm', hj'⟩
      · rcases ih.mpr (Or.inr ⟨ks, hm, hj⟩) with ⟨ks', hm', hj'⟩
        exact ⟨ks', Or.inr hm', hj'⟩
  | case4 r js as r' js' bs _ _ ih =>
    simp only [List.mem_cons, Prod.mk.injEq] at ih ⊢
    constructor
    · rintro ⟨ks, ⟨rfl, rfl⟩ | hmem, hj⟩
      · exact Or.inr ⟨ks, Or.inl ⟨rfl, rfl⟩, hj⟩
      · rcases ih.mp ⟨ks, hmem, hj⟩ with ⟨ks', hm, hj'⟩ | ⟨ks', hm, hj'⟩
        · exact Or.inl ⟨ks', hm, hj'⟩
        · exact Or.inr ⟨ks', Or.inr hm, hj'⟩
    · rintro (⟨ks, hm, hj⟩ | ⟨ks, ⟨rfl, rfl⟩ | hm, hj⟩)
      · rcases ih.mpr (Or.inl ⟨ks, hm, hj⟩) with ⟨ks', hm', hj'⟩
        exact ⟨ks', Or.inr hm', hj'⟩
      · exact ⟨ks, Or.inl ⟨rfl, rfl⟩, hj⟩
      · rcases ih.mpr (Or.inr ⟨ks, hm, hj⟩) with ⟨ks', hm', hj'⟩
        exact ⟨ks', Or.inr hm', hj'⟩
  | case5 r js as r' js' bs h1 h2 ih =>
    have hrr' : r = r' := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst hrr'
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨ks, ⟨rfl, rfl⟩ | hmem, hj⟩
      · rcases (mem_mergeSorted_iff js js' j).mp hj with hja | hjb
        · exact Or.inl ⟨js, Or.inl ⟨rfl, rfl⟩, hja⟩
        · exact Or.inr ⟨js', Or.inl ⟨rfl, rfl⟩, hjb⟩
      · rcases ih.mp ⟨ks, hmem, hj⟩ with ⟨ks', hm, hj'⟩ | ⟨ks', hm, hj'⟩
        · exact Or.inl ⟨ks', Or.inr hm, hj'⟩
        · exact Or.inr ⟨ks', Or.inr hm, hj'⟩
    · rintro (⟨ks, ⟨rfl, rfl⟩ | hm, hj⟩ | ⟨ks, ⟨rfl, rfl⟩ | hm, hj⟩)
      · exact ⟨mergeSorted ks js', Or.inl ⟨rfl, rfl⟩,
          (mem_mergeSorted_iff ks js' j).mpr (Or.inl hj)⟩
      · rcases ih.mpr (Or.inl ⟨ks, hm, hj⟩) with ⟨ks', hm', hj'⟩
        exact ⟨ks', Or.inr hm', hj'⟩
      · exact ⟨mergeSorted js ks, Or.inl ⟨rfl, rfl⟩,
          (mem_mergeSorted_iff js ks j).mpr (Or.inr hj)⟩
      · rcases ih.mpr (Or.inr ⟨ks, hm, hj⟩) with ⟨ks', hm', hj'⟩
        exact ⟨ks', Or.inr hm', hj'⟩

/-- Primary keys of `mergeViewEntries` are the union of primary keys of both inputs. -/
private theorem mem_map_fst_mergeViewEntries {V : Type*} [LinearOrder V]
    (as bs : List (V × List V)) (k : V) :
    k ∈ (mergeViewEntries as bs).map Prod.fst ↔
      k ∈ as.map Prod.fst ∨ k ∈ bs.map Prod.fst := by
  fun_induction mergeViewEntries as bs with
  | case1 bs => simp
  | case2 as => simp
  | case3 r js as r' js' bs _ ih =>
    simp only [List.map_cons, List.mem_cons, ih]
    tauto
  | case4 r js as r' js' bs _ _ ih =>
    simp only [List.map_cons, List.mem_cons, ih]
    tauto
  | case5 r js as r' js' bs h1 h2 ih =>
    have hrr' : r = r' := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst hrr'
    simp only [List.map_cons, List.mem_cons, ih]
    tauto

/-- `mergeViewEntries` preserves well-formedness. -/
public theorem mergeViewEntries_isWellFormed {V : Type*} [LinearOrder V]
    {as bs : List (V × List V)}
    (has : CompressedView.IsWellFormed ⟨as⟩) (hbs : CompressedView.IsWellFormed ⟨bs⟩) :
    CompressedView.IsWellFormed ⟨mergeViewEntries as bs⟩ := by
  fun_induction mergeViewEntries as bs with
  | case1 bs => exact hbs
  | case2 as => exact has
  | case3 r js as r' js' bs hlt ih =>
    rcases has with ⟨hka, hva⟩
    rcases hbs with ⟨hkb, hvb⟩
    rw [List.map_cons, List.pairwise_cons] at hka
    have hrec := ih ⟨hka.2, fun p hp ↦ hva p (List.mem_cons_of_mem _ hp)⟩ ⟨hkb, hvb⟩
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hrec.1⟩
      intro k hk
      rw [mem_map_fst_mergeViewEntries] at hk
      rcases hk with hka' | hkb'
      · exact hka.1 k hka'
      · rw [List.map_cons, List.mem_cons] at hkb'
        rcases hkb' with rfl | hkb''
        · exact hlt
        · rw [List.map_cons, List.pairwise_cons] at hkb
          exact lt_trans hlt (hkb.1 k hkb'')
    · intro p hp
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hva (r, js) List.mem_cons_self
      · exact hrec.2 p hp'
  | case4 r js as r' js' bs h1 h2 ih =>
    rcases has with ⟨hka, hva⟩
    rcases hbs with ⟨hkb, hvb⟩
    rw [List.map_cons, List.pairwise_cons] at hkb
    have hrec := ih ⟨hka, hva⟩ ⟨hkb.2, fun p hp ↦ hvb p (List.mem_cons_of_mem _ hp)⟩
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hrec.1⟩
      intro k hk
      rw [mem_map_fst_mergeViewEntries] at hk
      rcases hk with hka' | hkb'
      · rw [List.map_cons, List.mem_cons] at hka'
        rcases hka' with rfl | hka''
        · exact h2
        · rw [List.map_cons, List.pairwise_cons] at hka
          exact lt_trans h2 (hka.1 k hka'')
      · exact hkb.1 k hkb'
    · intro p hp
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hvb (r', js') List.mem_cons_self
      · exact hrec.2 p hp'
  | case5 r js as r' js' bs h1 h2 ih =>
    have hrr' : r = r' := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst hrr'
    rcases has with ⟨hka, hva⟩
    rcases hbs with ⟨hkb, hvb⟩
    rw [List.map_cons, List.pairwise_cons] at hka hkb
    have hrec := ih ⟨hka.2, fun p hp ↦ hva p (List.mem_cons_of_mem _ hp)⟩
      ⟨hkb.2, fun p hp ↦ hvb p (List.mem_cons_of_mem _ hp)⟩
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hrec.1⟩
      intro k hk
      rw [mem_map_fst_mergeViewEntries] at hk
      exact hk.elim (hka.1 k) (hkb.1 k)
    · intro p hp
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · have ha0 := hva (r, js) List.mem_cons_self
        have hb0 := hvb (r, js') List.mem_cons_self
        exact ⟨mergeSorted_ne_nil_of_left ha0.1, pairwise_mergeSorted ha0.2 hb0.2⟩
      · exact hrec.2 p hp'

/-- Linear `O(a + b)` work bound for merging two CSR/CSC views (Section 5.1, `main.tex:325`):
`mergeViewSteps A B ≤ nnzCount A + nnzCount B`. -/
public theorem mergeViewSteps_le {V : Type*} [LinearOrder V]
    (as bs : List (V × List V)) :
    mergeViewSteps as bs ≤
      (as.map fun p ↦ p.2.length).sum + (bs.map fun p ↦ p.2.length).sum := by
  fun_induction mergeViewSteps as bs with
  | case1 bs => simp
  | case2 as => simp
  | case3 r js as r' js' bs _ ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega
  | case4 r js as r' js' bs _ _ ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega
  | case5 r js as r' js' bs _ _ ih =>
    have hm := mergeSortedSteps_le js js'
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Dual CSR + CSC sparse Boolean matrix baseline (Section 5.1, `main.tex:323`). -/
@[ext]
public structure DualSparseMatrix (V : Type*) where
  /-- Row-wise compressed view (CSR). -/
  rowView : CompressedView V
  /-- Column-wise compressed view (CSC). -/
  colView : CompressedView V

/-- Well-formedness and dual consistency invariant for `DualSparseMatrix` (`main.tex:323`):
both views are well-formed and store the exact same Boolean matrix (`(i, j)` in CSR iff
`(j, i)` in CSC). -/
public def DualSparseMatrix.IsWellFormed {V : Type*} [LinearOrder V]
    (M : DualSparseMatrix V) : Prop :=
  M.rowView.IsWellFormed ∧ M.colView.IsWellFormed ∧
  ∀ i j : V, M.rowView.mem i j ↔ M.colView.mem j i

/-- Characterization of `DualSparseMatrix.IsWellFormed`. -/
public theorem DualSparseMatrix.isWellFormed_iff {V : Type*} [LinearOrder V]
    (M : DualSparseMatrix V) :
    M.IsWellFormed ↔
      M.rowView.IsWellFormed ∧ M.colView.IsWellFormed ∧
      ∀ i j : V, M.rowView.mem i j ↔ M.colView.mem j i :=
  Iff.rfl

/-- Matrix represented by a `DualSparseMatrix` (decided via CSR row lookup). -/
public def DualSparseMatrix.toMatrix {V : Type*} [DecidableEq V]
    (M : DualSparseMatrix V) : BoolMatrix V :=
  Matrix.of fun i j ↦ decide (j ∈ M.rowView.lookup i)

/-- Entrywise characterization of `DualSparseMatrix.toMatrix` for well-formed matrices. -/
public theorem DualSparseMatrix.toMatrix_eq_true_iff {V : Type*} [LinearOrder V]
    {M : DualSparseMatrix V} (hwf : M.IsWellFormed) (i j : V) :
    M.toMatrix i j = true ↔ M.rowView.mem i j := by
  dsimp [DualSparseMatrix.toMatrix]
  rw [decide_eq_true_eq]
  exact CompressedView.mem_lookup_iff hwf.1 i j

/-- Build a `CompressedView` from a binary predicate on a finite linearly ordered type. -/
public def CompressedView.ofPred {V : Type*} [Fintype V] [LinearOrder V]
    (P : V → V → Bool) : CompressedView V :=
  let keys := (Finset.univ.filter fun i : V ↦ ∃ j : V, P i j = true).sort (· ≤ ·)
  ⟨keys.map fun i ↦ (i, (Finset.univ.filter fun j : V ↦ P i j = true).sort (· ≤ ·))⟩

private theorem pairwise_lt_sort {V : Type*} [LinearOrder V] (s : Finset V) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h ↦ lt_of_le_of_ne h.1 h.2

/-- `CompressedView.ofPred` is well-formed. -/
public theorem CompressedView.ofPred_isWellFormed {V : Type*} [Fintype V] [LinearOrder V]
    (P : V → V → Bool) : (CompressedView.ofPred P).IsWellFormed := by
  unfold CompressedView.ofPred CompressedView.IsWellFormed
  constructor
  · simpa only [List.map_map, Function.comp_def, List.map_id'] using
      pairwise_lt_sort (Finset.univ.filter fun i : V ↦ ∃ j : V, P i j = true)
  · intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩
    rw [Finset.mem_sort, Finset.mem_filter] at hi
    rcases hi.2 with ⟨j, hj⟩
    constructor
    · intro hnil
      dsimp only at hnil
      have hmem : j ∈ (Finset.univ.filter fun j : V ↦ P i j = true).sort (· ≤ ·) := by
        rw [Finset.mem_sort, Finset.mem_filter]
        exact ⟨Finset.mem_univ j, hj⟩
      rw [hnil] at hmem
      simp at hmem
    · exact pairwise_lt_sort _

/-- Membership characterization of `CompressedView.ofPred`. -/
public theorem CompressedView.mem_ofPred_iff {V : Type*} [Fintype V] [LinearOrder V]
    (P : V → V → Bool) (i j : V) :
    (CompressedView.ofPred P).mem i j ↔ P i j = true := by
  unfold CompressedView.mem CompressedView.ofPred
  constructor
  · rintro ⟨js, hmem, hj⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨i', _, hEq⟩
    cases hEq
    rw [Finset.mem_sort, Finset.mem_filter] at hj
    exact hj.2
  · intro hP
    refine ⟨(Finset.univ.filter fun j : V ↦ P i j = true).sort (· ≤ ·), ?_, ?_⟩
    · refine List.mem_map.mpr ⟨i, ?_, rfl⟩
      rw [Finset.mem_sort, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, ⟨j, hP⟩⟩
    · rw [Finset.mem_sort, Finset.mem_filter]
      exact ⟨Finset.mem_univ j, hP⟩

/-- Construct the dual CSR/CSC representation of any Boolean matrix (`main.tex:323`). -/
public def DualSparseMatrix.ofMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (A : BoolMatrix V) : DualSparseMatrix V :=
  ⟨CompressedView.ofPred (fun i j ↦ A i j), CompressedView.ofPred (fun j i ↦ A i j)⟩

/-- `DualSparseMatrix.ofMatrix` produces a well-formed dual representation. -/
public theorem DualSparseMatrix.ofMatrix_isWellFormed {V : Type*} [Fintype V] [LinearOrder V]
    (A : BoolMatrix V) : (DualSparseMatrix.ofMatrix A).IsWellFormed := by
  refine ⟨CompressedView.ofPred_isWellFormed _, CompressedView.ofPred_isWellFormed _, ?_⟩
  intro i j
  unfold DualSparseMatrix.ofMatrix
  rw [CompressedView.mem_ofPred_iff, CompressedView.mem_ofPred_iff]

/-- Exact round-trip `toMatrix (ofMatrix A) = A` (`main.tex:323`). -/
public theorem DualSparseMatrix.toMatrix_ofMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (A : BoolMatrix V) : (DualSparseMatrix.ofMatrix A).toMatrix = A := by
  rw [boolMatrix_ext_iff]
  intro i j
  rw [DualSparseMatrix.toMatrix_eq_true_iff (DualSparseMatrix.ofMatrix_isWellFormed A),
    DualSparseMatrix.ofMatrix, CompressedView.mem_ofPred_iff]

/-- `O(1)` transposition by exchanging the CSR and CSC views (Section 5.1, `main.tex:325`). -/
public def DualSparseMatrix.swapViews {V : Type*} (M : DualSparseMatrix V) : DualSparseMatrix V :=
  ⟨M.colView, M.rowView⟩

/-- `swapViews` preserves well-formedness. -/
public theorem DualSparseMatrix.swapViews_isWellFormed {V : Type*} [LinearOrder V]
    {M : DualSparseMatrix V} (hwf : M.IsWellFormed) : M.swapViews.IsWellFormed :=
  ⟨hwf.2.1, hwf.1, fun i j ↦ (hwf.2.2 j i).symm⟩

/-- `O(1)` view-swap transposition computes the exact matrix transpose `Mᵀ`
(Section 5.1, `main.tex:325`). -/
public theorem DualSparseMatrix.toMatrix_swapViews {V : Type*} [LinearOrder V]
    {M : DualSparseMatrix V} (hwf : M.IsWellFormed) :
    M.swapViews.toMatrix = M.toMatrixᵀ := by
  rw [boolMatrix_ext_iff]
  intro i j
  rw [DualSparseMatrix.toMatrix_eq_true_iff (DualSparseMatrix.swapViews_isWellFormed hwf),
    Matrix.transpose_apply, DualSparseMatrix.toMatrix_eq_true_iff hwf]
  exact (hwf.2.2 j i).symm

/-- Sorted-merge Boolean sum on `DualSparseMatrix` (Section 5.1, `main.tex:325`). -/
public def DualSparseMatrix.add {V : Type*} [LinearOrder V]
    (A B : DualSparseMatrix V) : DualSparseMatrix V :=
  ⟨⟨mergeViewEntries A.rowView.entries B.rowView.entries⟩,
   ⟨mergeViewEntries A.colView.entries B.colView.entries⟩⟩

/-- `DualSparseMatrix.add` preserves well-formedness. -/
public theorem DualSparseMatrix.add_isWellFormed {V : Type*} [LinearOrder V]
    {A B : DualSparseMatrix V} (hA : A.IsWellFormed) (hB : B.IsWellFormed) :
    (A.add B).IsWellFormed := by
  refine ⟨mergeViewEntries_isWellFormed hA.1 hB.1, mergeViewEntries_isWellFormed hA.2.1 hB.2.1,
    fun i j ↦ ?_⟩
  unfold CompressedView.mem DualSparseMatrix.add
  rw [mem_mergeViewEntries_iff, mem_mergeViewEntries_iff]
  exact or_congr (hA.2.2 i j) (hB.2.2 i j)

/-- Exactness of sorted-merge Boolean sum on the CSR/CSC baseline (`main.tex:325`). -/
public theorem DualSparseMatrix.toMatrix_add {V : Type*} [LinearOrder V]
    {A B : DualSparseMatrix V} (hA : A.IsWellFormed) (hB : B.IsWellFormed) :
    (A.add B).toMatrix = bAdd A.toMatrix B.toMatrix := by
  rw [boolMatrix_ext_iff]
  intro i j
  rw [DualSparseMatrix.toMatrix_eq_true_iff (DualSparseMatrix.add_isWellFormed hA hB),
    bAdd_eq_true_iff, DualSparseMatrix.toMatrix_eq_true_iff hA,
    DualSparseMatrix.toMatrix_eq_true_iff hB]
  exact mem_mergeViewEntries_iff A.rowView.entries B.rowView.entries i j

/-! ### Schoor's sparse Boolean matrix multiplication (`main.tex:325, 460`) -/

/-- Intersect the sorted nonempty columns of `A` with the sorted nonempty rows of `B`,
emitting the Cartesian product `col_A(k) × row_B(k)` for every shared index `k`
(Section 5.1 `main.tex:325`, Appendix B `main.tex:460`). -/
public def schoorIntersect {V : Type*} [LinearOrder V] :
    List (V × List V) → List (V × List V) → List (V × V)
  | [], _ => []
  | _, [] => []
  | (k, rowsA) :: colsA, (k', colsB) :: rowsB =>
    if k < k' then schoorIntersect colsA ((k', colsB) :: rowsB)
    else if k' < k then schoorIntersect ((k, rowsA) :: colsA) rowsB
    else (rowsA.flatMap fun i ↦ colsB.map fun j ↦ (i, j)) ++ schoorIntersect colsA rowsB

/-- Pairs produced by Schoor's algorithm on dual sparse matrices `A` and `B`
(`main.tex:325, 460`). -/
public def schoorPairs {V : Type*} [LinearOrder V]
    (A B : DualSparseMatrix V) : List (V × V) :=
  schoorIntersect A.colView.entries B.rowView.entries

private theorem mem_schoorIntersect_iff {V : Type*} [LinearOrder V]
    (colsA rowsB : List (V × List V))
    (hA : (colsA.map Prod.fst).Pairwise (· < ·))
    (hB : (rowsB.map Prod.fst).Pairwise (· < ·))
    (i j : V) :
    (i, j) ∈ schoorIntersect colsA rowsB ↔
      ∃ k : V, (∃ rs, (k, rs) ∈ colsA ∧ i ∈ rs) ∧ (∃ cs, (k, cs) ∈ rowsB ∧ j ∈ cs) := by
  fun_induction schoorIntersect colsA rowsB with
  | case1 _ => simp
  | case2 _ => simp
  | case3 k rowsA colsA k' colsB rowsB hlt ih =>
    rw [List.map_cons, List.pairwise_cons] at hA
    rw [ih hA.2 hB]
    constructor
    · rintro ⟨m, ⟨rs, hrs, hi⟩, ⟨cs, hcs, hj⟩⟩
      exact ⟨m, ⟨rs, List.mem_cons_of_mem _ hrs, hi⟩, ⟨cs, hcs, hj⟩⟩
    · rintro ⟨m, ⟨rs, hrs, hi⟩, ⟨cs, hcs, hj⟩⟩
      rw [List.mem_cons] at hrs
      rcases hrs with hEq | hrs'
      · cases hEq
        rw [List.mem_cons] at hcs
        rcases hcs with hEq2 | hcs'
        · cases hEq2
          exact absurd hlt (lt_irrefl k)
        · exfalso
          rw [List.map_cons, List.pairwise_cons] at hB
          have hlt2 : k' < k := hB.1 k (List.mem_map.mpr ⟨(k, cs), hcs', rfl⟩)
          exact lt_asymm hlt hlt2
      · exact ⟨m, ⟨rs, hrs', hi⟩, ⟨cs, hcs, hj⟩⟩
  | case4 k rowsA colsA k' colsB rowsB h1 h2 ih =>
    rw [List.map_cons, List.pairwise_cons] at hB
    rw [ih hA hB.2]
    constructor
    · rintro ⟨m, ⟨rs, hrs, hi⟩, ⟨cs, hcs, hj⟩⟩
      exact ⟨m, ⟨rs, hrs, hi⟩, ⟨cs, List.mem_cons_of_mem _ hcs, hj⟩⟩
    · rintro ⟨m, ⟨rs, hrs, hi⟩, ⟨cs, hcs, hj⟩⟩
      rw [List.mem_cons] at hcs
      rcases hcs with hEq | hcs'
      · cases hEq
        rw [List.mem_cons] at hrs
        rcases hrs with hEq2 | hrs'
        · cases hEq2
          exact absurd h2 (lt_irrefl k)
        · exfalso
          rw [List.map_cons, List.pairwise_cons] at hA
          have hlt2 : k < k' := hA.1 k' (List.mem_map.mpr ⟨(k', rs), hrs', rfl⟩)
          exact lt_asymm h2 hlt2
      · exact ⟨m, ⟨rs, hrs, hi⟩, ⟨cs, hcs', hj⟩⟩
  | case5 k rowsA colsA k' colsB rowsB h1 h2 ih =>
    have hkk' : k = k' := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    subst hkk'
    rw [List.map_cons, List.pairwise_cons] at hA hB
    rw [List.mem_append, ih hA.2 hB.2]
    constructor
    · rintro (hprod | ⟨m, ⟨rs, hrs, hi⟩, ⟨cs, hcs, hj⟩⟩)
      · rw [List.mem_flatMap] at hprod
        rcases hprod with ⟨i', hi', hmap⟩
        rw [List.mem_map] at hmap
        rcases hmap with ⟨j', hj', hpair⟩
        cases hpair
        exact ⟨k, ⟨rowsA, List.mem_cons_self, hi'⟩, ⟨colsB, List.mem_cons_self, hj'⟩⟩
      · exact ⟨m, ⟨rs, List.mem_cons_of_mem _ hrs, hi⟩, ⟨cs, List.mem_cons_of_mem _ hcs, hj⟩⟩
    · rintro ⟨m, ⟨rs, hrs, hi⟩, ⟨cs, hcs, hj⟩⟩
      rw [List.mem_cons] at hrs hcs
      rcases hrs with hEqA | hrs'
      · cases hEqA
        rcases hcs with hEqB | hcs'
        · cases hEqB
          left
          exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩
        · exfalso
          have hlt := hB.1 k (List.mem_map.mpr ⟨(k, cs), hcs', rfl⟩)
          exact lt_irrefl k hlt
      · rcases hcs with hEqB | hcs'
        · cases hEqB
          exfalso
          have hlt := hA.1 k (List.mem_map.mpr ⟨(k, rs), hrs', rfl⟩)
          exact lt_irrefl k hlt
        · exact Or.inr ⟨m, ⟨rs, hrs', hi⟩, ⟨cs, hcs', hj⟩⟩

/-- Exact correctness of Schoor's sparse Boolean matrix multiplication algorithm
(Section 5.1 `main.tex:325`, Appendix B `main.tex:460`):
`(i, j) ∈ schoorPairs A B ↔ (A × B)[i][j] = 1`. -/
public theorem mem_schoorPairs_iff {V : Type*} [Fintype V] [LinearOrder V]
    {A B : DualSparseMatrix V} (hA : A.IsWellFormed) (hB : B.IsWellFormed) (i j : V) :
    (i, j) ∈ schoorPairs A B ↔ bMul A.toMatrix B.toMatrix i j = true := by
  rw [schoorPairs, mem_schoorIntersect_iff A.colView.entries B.rowView.entries hA.2.1.1 hB.1.1,
    bMul_eq_true_iff]
  refine exists_congr fun k ↦ and_congr ?_ ?_
  · rw [DualSparseMatrix.toMatrix_eq_true_iff hA]
    exact (hA.2.2 i k).symm
  · rw [DualSparseMatrix.toMatrix_eq_true_iff hB]
    rfl

/-- Total number of Cartesian-product pairs emitted by `schoorIntersect` is bounded by
`nnzCount A * nnzCount B`. -/
public theorem length_schoorIntersect_le {V : Type*} [LinearOrder V]
    (colsA rowsB : List (V × List V)) :
    (schoorIntersect colsA rowsB).length ≤
      (colsA.map fun p ↦ p.2.length).sum * (rowsB.map fun p ↦ p.2.length).sum := by
  fun_induction schoorIntersect colsA rowsB with
  | case1 _ => simp
  | case2 _ => simp
  | case3 k rowsA colsA k' colsB rowsB _ ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    exact le_trans ih (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  | case4 k rowsA colsA k' colsB rowsB _ _ ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    exact le_trans ih (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  | case5 k rowsA colsA k' colsB rowsB _ _ ih =>
    rw [List.length_append]
    have hprod : (rowsA.flatMap fun i ↦ colsB.map fun j ↦ (i, j)).length =
        rowsA.length * colsB.length := by
      simp [List.length_flatMap]
    rw [hprod]
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have hsub : rowsA.length * colsB.length +
        (colsA.map fun p ↦ p.2.length).sum * (rowsB.map fun p ↦ p.2.length).sum ≤
        (rowsA.length + (colsA.map fun p ↦ p.2.length).sum) *
          (colsB.length + (rowsB.map fun p ↦ p.2.length).sum) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

/-- Total outer-product work of Schoor's algorithm is bounded by `nnzCount A.colView *
nnzCount B.rowView` (`main.tex:460`). -/
public theorem length_schoorPairs_le {V : Type*} [LinearOrder V]
    (A B : DualSparseMatrix V) :
    (schoorPairs A B).length ≤ A.colView.nnzCount * B.rowView.nnzCount :=
  length_schoorIntersect_le A.colView.entries B.rowView.entries

/-! ### Row and column restrictions on the CSR/CSC baseline (`main.tex:332`) -/

/-- Row restriction `⟨r⟩M` on a `DualSparseMatrix` using direct row lookup (`main.tex:332`). -/
public def DualSparseMatrix.restrictRow {V : Type*} [DecidableEq V]
    (r : V) (M : DualSparseMatrix V) : DualSparseMatrix V :=
  let cols := M.rowView.lookup r
  let rView : CompressedView V := if cols.isEmpty then ⟨[]⟩ else ⟨[(r, cols)]⟩
  let cView : CompressedView V := ⟨cols.map fun c ↦ (c, [r])⟩
  ⟨rView, cView⟩

/-- Column restriction `M⟨c⟩` on a `DualSparseMatrix` using direct column lookup
(`main.tex:332`). -/
public def DualSparseMatrix.restrictCol {V : Type*} [DecidableEq V]
    (c : V) (M : DualSparseMatrix V) : DualSparseMatrix V :=
  let rows := M.colView.lookup c
  let rView : CompressedView V := ⟨rows.map fun r ↦ (r, [c])⟩
  let cView : CompressedView V := if rows.isEmpty then ⟨[]⟩ else ⟨[(c, rows)]⟩
  ⟨rView, cView⟩

/-- `DualSparseMatrix.restrictRow` preserves well-formedness. -/
public theorem DualSparseMatrix.restrictRow_isWellFormed {V : Type*} [LinearOrder V]
    (r : V) {M : DualSparseMatrix V} (hwf : M.IsWellFormed) :
    (M.restrictRow r).IsWellFormed := by
  unfold DualSparseMatrix.restrictRow
  set cols := M.rowView.lookup r
  have hcols_pw : cols.Pairwise (· < ·) := by
    unfold cols CompressedView.lookup
    cases hfind : M.rowView.entries.find? fun p ↦ decide (p.1 = r) with
    | none => simp
    | some p =>
      exact (hwf.1.2 p (List.mem_of_find?_eq_some hfind)).2
  have hrView :
      (if cols.isEmpty then (⟨[]⟩ : CompressedView V) else ⟨[(r, cols)]⟩).IsWellFormed := by
    cases hcols : cols with
    | nil =>
      simp only [List.isEmpty_nil, ite_true]
      exact ⟨List.Pairwise.nil, fun _ h ↦ by simp at h⟩
    | cons c cs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      refine ⟨by simp, fun p hp ↦ ?_⟩
      simp only [List.mem_singleton] at hp
      subst hp
      rw [← hcols]
      exact ⟨by rw [hcols]; exact List.cons_ne_nil c cs, hcols_pw⟩
  have hcView : (⟨cols.map fun c ↦ (c, [r])⟩ : CompressedView V).IsWellFormed := by
    refine ⟨?_, ?_⟩
    · simpa only [List.map_map, Function.comp_def, List.map_id'] using hcols_pw
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨c, _, rfl⟩
      simp
  refine ⟨hrView, hcView, fun i j ↦ ?_⟩
  dsimp only
  unfold CompressedView.mem
  cases hcols : cols with
  | nil => simp
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
      List.mem_singleton, Prod.mk.injEq, List.mem_map]
    constructor
    · rintro ⟨js, ⟨rfl, rfl⟩, hj⟩
      exact ⟨[i], ⟨j, hj, rfl, rfl⟩, List.mem_singleton.mpr rfl⟩
    · rintro ⟨rs, ⟨c', hc', rfl, rfl⟩, hi⟩
      rw [List.mem_singleton] at hi
      subst hi
      exact ⟨c :: cs, ⟨rfl, rfl⟩, hc'⟩

/-- Exactness of sparse row restriction `⟨r⟩M` on the CSR/CSC baseline (`main.tex:332`). -/
public theorem DualSparseMatrix.toMatrix_restrictRow {V : Type*} [LinearOrder V]
    (r : V) {M : DualSparseMatrix V} (hwf : M.IsWellFormed) :
    (M.restrictRow r).toMatrix = rowRestrict r M.toMatrix := by
  rw [boolMatrix_ext_iff]
  intro i j
  rw [DualSparseMatrix.toMatrix_eq_true_iff (DualSparseMatrix.restrictRow_isWellFormed r hwf),
    rowRestrict_eq_true_iff, DualSparseMatrix.toMatrix_eq_true_iff hwf]
  unfold DualSparseMatrix.restrictRow CompressedView.mem
  dsimp only
  cases hcols : M.rowView.lookup r with
  | nil =>
    simp only [List.isEmpty_nil, ite_true, List.not_mem_nil, false_and, exists_false,
      false_iff, not_and]
    intro hri hmem
    subst hri
    have hj := (CompressedView.mem_lookup_iff hwf.1 i j).mpr hmem
    rw [hcols] at hj
    simp at hj
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false,
      List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨js, ⟨rfl, rfl⟩, hj⟩
      exact ⟨rfl, (CompressedView.mem_lookup_iff hwf.1 i j).mp (hcols ▸ hj)⟩
    · rintro ⟨rfl, hmem⟩
      exact ⟨c :: cs, ⟨rfl, rfl⟩, hcols ▸ (CompressedView.mem_lookup_iff hwf.1 i j).mpr hmem⟩

/-- `DualSparseMatrix.restrictCol` preserves well-formedness. -/
public theorem DualSparseMatrix.restrictCol_isWellFormed {V : Type*} [LinearOrder V]
    (c : V) {M : DualSparseMatrix V} (hwf : M.IsWellFormed) :
    (M.restrictCol c).IsWellFormed := by
  have hswap := DualSparseMatrix.restrictRow_isWellFormed c
    (DualSparseMatrix.swapViews_isWellFormed hwf)
  have hEq : M.restrictCol c = (M.swapViews.restrictRow c).swapViews := rfl
  rw [hEq]
  exact DualSparseMatrix.swapViews_isWellFormed hswap

/-- Exactness of sparse column restriction `M⟨c⟩` on the CSR/CSC baseline (`main.tex:332`). -/
public theorem DualSparseMatrix.toMatrix_restrictCol {V : Type*} [LinearOrder V]
    (c : V) {M : DualSparseMatrix V} (hwf : M.IsWellFormed) :
    (M.restrictCol c).toMatrix = colRestrict c M.toMatrix := by
  rw [boolMatrix_ext_iff]
  intro i j
  have hEq : M.restrictCol c = (M.swapViews.restrictRow c).swapViews := rfl
  rw [hEq, DualSparseMatrix.toMatrix_swapViews
      (DualSparseMatrix.restrictRow_isWellFormed c (DualSparseMatrix.swapViews_isWellFormed hwf)),
    Matrix.transpose_apply,
    DualSparseMatrix.toMatrix_restrictRow c (DualSparseMatrix.swapViews_isWellFormed hwf),
    rowRestrict_eq_true_iff, DualSparseMatrix.toMatrix_swapViews hwf, Matrix.transpose_apply,
    colRestrict_eq_true_iff, and_comm]

end Papers.arxiv_2307_14930
