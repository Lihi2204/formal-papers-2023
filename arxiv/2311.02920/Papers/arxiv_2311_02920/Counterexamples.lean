module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Cúth, Tomáš Raunig, "Canonical
   embedding of Lipschitz-free $p$-spaces", arXiv:2311.02920, https://arxiv.org/abs/2311.02920,
   DOI: https://doi.org/10.1007/s43037-024-00339-9. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02920.TreeReduction

import Mathlib.Data.Set.Card

/-!
# Finite Counterexamples to the `2^(1/q)` Conjecture and Related Estimates

Explicit finite weighted-tree counterexamples `T_{25, 4}` (`p = q = 1/2`, giving
`amenConst > 4 = 2^(1/q)`) and `T_{100, 16}` (`p = 1/2, q = 1`, giving `amenConst > 2 = 2^(1/q)`),
refuting the literal `|N \ {0}| ≤ n` upper bounds and exact-leaf identity in
`arXiv:2311.02920v1` (`pNorm_arxiv.tex`), working over standard
Lean axioms.

## Main declarations

* `TwoLevelVertex`, `tlRoot`, `tlHub`, `tlBranch`, `tlLeaf`, `twoLevelVertexEquivFin`, `tlParent`,
  `tlTree`, `tlWeight`, `tlSubspace`, `tlCoeff`: two-level weighted tree family `T_{r, s}` and its
  leaf subspace `N = {0} ∪ {leaf_{j, l}}`.
* `four_lt_amenConst_twoLevel_25_4`, `two_lt_amenConst_twoLevel_100_16`: strict lower bounds
  `amenConst (1/2) d N > 4` on `T_{25, 4}` (`q = 1/2, w₀ = 4`) and `amenConst (1/2) d N > 2` on
  `T_{100, 16}` (`q = 1, w₀ = 2`).
* `four_lt_absAmenBounded_half_125_126`, `four_lt_absAmen_half_100`,
  `two_lt_absAmenBounded_half_one_1700_1701`, `two_lt_absAmen_half_one_1600`: finite bounds for
  `absAmenBounded` and `absAmen`.
* `not_absAmenBounded_succ_le_rpow`, `not_iSup_absAmenBounded_succ_eq_rpow`,
  `not_absAmenBounded_le_basso`, `not_absAmenBounded_eq_sup_weightedTrees_exactLeaves`,
  `OpenQuestion1`, `openQuestion1_iff_bddAbove_iSup`, `not_openQuestion1_diag`,
  `not_openQuestion1_one`: formal refutations of `fact:upperEstimateOneMorPoint`,
  `prop:estimateOneMorePoint`, `thm:basso` bullet 1, the literal exact-leaf version of
  `thm:reductionExamples`, and Section 4 Question 1.

## Source correspondence

* `thm:reductionExamples` Part 1 (L635, exact `|leaf(T)| = n`): refuted by
  `not_absAmenBounded_eq_sup_weightedTrees_exactLeaves`.
* `fact:upperEstimateOneMorPoint` "In particular" (L663): refuted by
  `not_absAmenBounded_succ_le_rpow`.
* `prop:estimateOneMorePoint` upper estimate and `sup = 2^(1/q)` (L677, L679): refuted by
  `not_absAmenBounded_succ_le_rpow` and `not_iSup_absAmenBounded_succ_eq_rpow`.
* `thm:basso` bullet 1 (L705): refuted by `not_absAmenBounded_le_basso`.
* Section 4 Question 1 (L797): `OpenQuestion1`, `openQuestion1_iff_bddAbove_iSup`,
  `not_openQuestion1_diag`, `not_openQuestion1_one`.
-/

public section

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set

/-! ### 1. Two-Level Weighted Tree Family `T_{r, s}` -/

section TwoLevelTree

/-- Vertex type of the two-level rooted tree `T_{r, s}` with root, hub, `r` branch nodes, and
`r * s` leaves. -/
abbrev TwoLevelVertex (r s : ℕ) : Type := Unit ⊕ Unit ⊕ Fin r ⊕ (Fin r × Fin s)

/-- Root vertex of `TwoLevelVertex r s`. -/
def tlRoot {r s : ℕ} : TwoLevelVertex r s := Sum.inl ()

/-- Unique child of `tlRoot` (the central hub vertex). -/
def tlHub {r s : ℕ} : TwoLevelVertex r s := Sum.inr (Sum.inl ())

/-- Branch vertex `j` (`j : Fin r`) adjacent to `tlHub`. -/
def tlBranch {r s : ℕ} (j : Fin r) : TwoLevelVertex r s := Sum.inr (Sum.inr (Sum.inl j))

/-- Leaf vertex `(j, l)` (`j : Fin r`, `l : Fin s`) attached to `tlBranch j`. -/
def tlLeaf {r s : ℕ} (j : Fin r) (l : Fin s) : TwoLevelVertex r s :=
  Sum.inr (Sum.inr (Sum.inr (j, l)))

/-- Exhaustive case split for vertices of `TwoLevelVertex r s`. -/
theorem twoLevelVertex_eq_cases {r s : ℕ} (v : TwoLevelVertex r s) :
    v = tlRoot ∨ v = tlHub ∨ (∃ j, v = tlBranch j) ∨ (∃ j l, v = tlLeaf j l) := by
  rcases v with ⟨⟩ | ⟨⟨⟩ | j | ⟨j, l⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, l, rfl⟩))

@[simp]
theorem tlBranch_inj {r s : ℕ} {j₁ j₂ : Fin r} :
    (tlBranch j₁ : TwoLevelVertex r s) = tlBranch j₂ ↔ j₁ = j₂ :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩

@[simp]
theorem tlLeaf_inj {r s : ℕ} {j₁ j₂ : Fin r} {l₁ l₂ : Fin s} :
    (tlLeaf j₁ l₁ : TwoLevelVertex r s) = tlLeaf j₂ l₂ ↔ j₁ = j₂ ∧ l₁ = l₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by cases h1; cases h2; rfl⟩

@[simp]
theorem tlRoot_ne_tlHub {r s : ℕ} : (tlRoot : TwoLevelVertex r s) ≠ tlHub := fun h ↦ by cases h

@[simp]
theorem tlRoot_ne_tlBranch {r s : ℕ} (j : Fin r) : (tlRoot : TwoLevelVertex r s) ≠ tlBranch j :=
  fun h ↦ by cases h

@[simp]
theorem tlRoot_ne_tlLeaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    (tlRoot : TwoLevelVertex r s) ≠ tlLeaf j l := fun h ↦ by cases h

@[simp]
theorem tlHub_ne_tlBranch {r s : ℕ} (j : Fin r) : (tlHub : TwoLevelVertex r s) ≠ tlBranch j :=
  fun h ↦ by cases h

@[simp]
theorem tlHub_ne_tlLeaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    (tlHub : TwoLevelVertex r s) ≠ tlLeaf j l := fun h ↦ by cases h

@[simp]
theorem tlBranch_ne_tlLeaf {r s : ℕ} (j₁ j₂ : Fin r) (l : Fin s) :
    (tlBranch j₁ : TwoLevelVertex r s) ≠ tlLeaf j₂ l := fun h ↦ by cases h

private def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2)).symm

/-- Canonical equivalence from `TwoLevelVertex r s` to `Fin ((1 + r + r * s) + 1)` sending
`tlRoot` to `0`. -/
def twoLevelVertexEquivFin (r s : ℕ) : TwoLevelVertex r s ≃ Fin ((1 + r + r * s) + 1) :=
  ((Equiv.sumCongr unitEquivFinOne
    (Equiv.sumCongr unitEquivFinOne
      (Equiv.sumCongr (Equiv.refl (Fin r)) finProdFinEquiv))).trans
    (Equiv.sumCongr (Equiv.refl (Fin 1))
      ((Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans finSumFinEquiv))).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

@[simp]
theorem twoLevelVertexEquivFin_root (r s : ℕ) : twoLevelVertexEquivFin r s tlRoot = 0 := by
  ext; rfl

theorem card_twoLevelVertex (r s : ℕ) :
    Fintype.card (TwoLevelVertex r s) = (1 + r + r * s) + 1 := by
  rw [Fintype.card_congr (twoLevelVertexEquivFin r s), Fintype.card_fin]

/-- Parent map on `TwoLevelVertex r s`: `tlRoot ↦ tlRoot`, `tlHub ↦ tlRoot`,
`tlBranch j ↦ tlHub`, `tlLeaf j l ↦ tlBranch j`. -/
def tlParent {r s : ℕ} : TwoLevelVertex r s → TwoLevelVertex r s
  | Sum.inl () => tlRoot
  | Sum.inr (Sum.inl ()) => tlRoot
  | Sum.inr (Sum.inr (Sum.inl _)) => tlHub
  | Sum.inr (Sum.inr (Sum.inr (j, _))) => tlBranch j

theorem tlParent_def {r s : ℕ} (v : TwoLevelVertex r s) :
    tlParent v = match v with
      | Sum.inl () => tlRoot
      | Sum.inr (Sum.inl ()) => tlRoot
      | Sum.inr (Sum.inr (Sum.inl _)) => tlHub
      | Sum.inr (Sum.inr (Sum.inr (j, _))) => tlBranch j := by rfl

@[simp] theorem tlParent_root {r s : ℕ} :
    tlParent (tlRoot : TwoLevelVertex r s) = tlRoot := by rfl
@[simp] theorem tlParent_hub {r s : ℕ} :
    tlParent (tlHub : TwoLevelVertex r s) = tlRoot := by rfl
@[simp] theorem tlParent_branch {r s : ℕ} (j : Fin r) :
    tlParent (tlBranch j : TwoLevelVertex r s) = tlHub := by rfl
@[simp] theorem tlParent_leaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    tlParent (tlLeaf j l : TwoLevelVertex r s) = tlBranch j := by rfl

/-- The two-level rooted tree `(T_{r, s}, tlRoot)` on `TwoLevelVertex r s`. -/
def tlTree (r s : ℕ) : RootedTree (TwoLevelVertex r s) tlRoot :=
  ⟨SimpleGraph.graphOfParentMap tlParent,
    SimpleGraph.isTree_graphOfParentMap tlParent_root fun v ↦ ⟨3, by
      rcases v with ⟨⟩ | ⟨⟨⟩ | j | ⟨j, l⟩⟩ <;> rfl⟩⟩

theorem tlTree_def (r s : ℕ) :
    (tlTree r s).1 = SimpleGraph.graphOfParentMap tlParent := by rfl

private lemma tlTree_adj_root_hub {r s : ℕ} : (tlTree r s).1.Adj tlRoot tlHub := by
  rw [tlTree_def, SimpleGraph.graphOfParentMap_adj]
  exact ⟨tlRoot_ne_tlHub, Or.inr tlParent_hub⟩

private lemma tlTree_adj_hub_branch {r s : ℕ} (j : Fin r) :
    (tlTree r s).1.Adj tlHub (tlBranch j) := by
  rw [tlTree_def, SimpleGraph.graphOfParentMap_adj]
  exact ⟨tlHub_ne_tlBranch j, Or.inr (tlParent_branch j)⟩

private lemma tlTree_adj_branch_leaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    (tlTree r s).1.Adj (tlBranch j) (tlLeaf j l) := by
  rw [tlTree_def, SimpleGraph.graphOfParentMap_adj]
  exact ⟨tlBranch_ne_tlLeaf j j l, Or.inr (tlParent_leaf j l)⟩

private lemma tlTree_treePred {r s : ℕ} (v : TwoLevelVertex r s) :
    treePred (tlTree r s).2 tlRoot v = tlParent v := by
  let hT := (tlTree r s).2
  rcases eq_or_ne v tlRoot with rfl | hv
  · rw [treePred_root, tlParent_root]
  · have hroot : hT.rootParent tlRoot v = tlParent v := congrFun (congrArg Subtype.val
      ((SimpleGraph.rootedTreeEquivParentMap tlRoot).right_inv ⟨tlParent, tlParent_root,
        fun w ↦ ⟨3, by rcases w with ⟨⟩ | ⟨⟨⟩ | j | ⟨j, l⟩⟩ <;> rfl⟩⟩)) v
    refine (treePred_eq_iff hT hv).mpr ((hT.isChild_iff_adj_and_dist_eq).mpr
      ⟨by have hadj := (hT.adj_rootParent_of_ne hv).symm; rwa [hroot] at hadj, by
        have hdist := hT.dist_rootParent_add_one hv
        rw [hroot, SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v) (v := tlRoot)] at hdist
        exact hdist.symm⟩)

/-- Edge weight on `T_{r, s}` assigning `w0` to `{tlRoot, tlHub}` and `1` to all other edges. -/
def tlWeight {r s : ℕ} (w0 : ℝ) (e : Sym2 (TwoLevelVertex r s)) : ℝ :=
  if e = s(tlRoot, tlHub) then w0 else 1

theorem tlWeight_def {r s : ℕ} (w0 : ℝ) (e : Sym2 (TwoLevelVertex r s)) :
    tlWeight w0 e = if e = s(tlRoot, tlHub) then w0 else 1 := by rfl

@[simp]
theorem tlWeight_root_hub {r s : ℕ} (w0 : ℝ) :
    tlWeight w0 (s(tlRoot, tlHub) : Sym2 (TwoLevelVertex r s)) = w0 := by
  simp [tlWeight_def]

@[simp]
theorem tlWeight_hub_root {r s : ℕ} (w0 : ℝ) :
    tlWeight w0 (s(tlHub, tlRoot) : Sym2 (TwoLevelVertex r s)) = w0 := by
  rw [Sym2.eq_swap]; exact tlWeight_root_hub w0

@[simp]
theorem tlWeight_hub_branch {r s : ℕ} (w0 : ℝ) (j : Fin r) :
    tlWeight w0 (s(tlHub, tlBranch j) : Sym2 (TwoLevelVertex r s)) = 1 := by
  rw [tlWeight_def, ite_eq_right_iff]; intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact False.elim (tlRoot_ne_tlHub h1.symm)
  · exact False.elim (tlRoot_ne_tlBranch j h2.symm)

@[simp]
theorem tlWeight_branch_hub {r s : ℕ} (w0 : ℝ) (j : Fin r) :
    tlWeight w0 (s(tlBranch j, tlHub) : Sym2 (TwoLevelVertex r s)) = 1 := by
  rw [Sym2.eq_swap]; exact tlWeight_hub_branch w0 j

@[simp]
theorem tlWeight_branch_leaf {r s : ℕ} (w0 : ℝ) (j : Fin r) (l : Fin s) :
    tlWeight w0 (s(tlBranch j, tlLeaf j l) : Sym2 (TwoLevelVertex r s)) = 1 := by
  rw [tlWeight_def, ite_eq_right_iff]; intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact False.elim (tlRoot_ne_tlBranch j h1.symm)
  · exact False.elim (tlHub_ne_tlBranch j h1.symm)

@[simp]
theorem tlWeight_leaf_branch {r s : ℕ} (w0 : ℝ) (j : Fin r) (l : Fin s) :
    tlWeight w0 (s(tlLeaf j l, tlBranch j) : Sym2 (TwoLevelVertex r s)) = 1 := by
  rw [Sym2.eq_swap]; exact tlWeight_branch_leaf w0 j l

theorem tlWeight_pos {r s : ℕ} {w0 : ℝ} (hw0 : 0 < w0) (e : Sym2 (TwoLevelVertex r s)) :
    0 < tlWeight w0 e := by
  rw [tlWeight_def]; split_ifs <;> linarith [zero_lt_one' ℝ]

/-- Leaf-plus-root subspace `N = {tlRoot} ∪ {tlLeaf j l}` of `T_{r, s}`. -/
def tlSubspace (r s : ℕ) : Set (TwoLevelVertex r s) :=
  insert tlRoot (Set.range (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2))

theorem tlSubspace_def (r s : ℕ) :
    tlSubspace r s = insert tlRoot (Set.range (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2)) := by rfl

@[simp]
theorem tlRoot_mem_tlSubspace {r s : ℕ} : (tlRoot : TwoLevelVertex r s) ∈ tlSubspace r s :=
  Set.mem_insert _ _

@[simp]
theorem tlLeaf_mem_tlSubspace {r s : ℕ} (j : Fin r) (l : Fin s) :
    tlLeaf j l ∈ tlSubspace r s :=
  Set.mem_insert_of_mem _ ⟨(j, l), rfl⟩

/-- Unit-leaf test coefficient vector `a` on `T_{r, s}` (`1` on `tlLeaf j l`, `0` elsewhere). -/
def tlCoeff {r s : ℕ} : TwoLevelVertex r s → ℝ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl ()) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

theorem tlCoeff_def {r s : ℕ} (u : TwoLevelVertex r s) :
    tlCoeff u = match u with
      | Sum.inl () => 0
      | Sum.inr (Sum.inl ()) => 0
      | Sum.inr (Sum.inr (Sum.inl _)) => 0
      | Sum.inr (Sum.inr (Sum.inr _)) => 1 := by rfl

@[simp] theorem tlCoeff_root {r s : ℕ} : tlCoeff (tlRoot : TwoLevelVertex r s) = 0 := by rfl
@[simp] theorem tlCoeff_hub {r s : ℕ} : tlCoeff (tlHub : TwoLevelVertex r s) = 0 := by rfl
@[simp] theorem tlCoeff_branch {r s : ℕ} (j : Fin r) :
    tlCoeff (tlBranch j : TwoLevelVertex r s) = 0 := by rfl
@[simp] theorem tlCoeff_leaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    tlCoeff (tlLeaf j l : TwoLevelVertex r s) = 1 := by rfl

private lemma tlCoeff_eq_zero_of_notMem {r s : ℕ} {x : TwoLevelVertex r s}
    (hx : x ∉ tlSubspace r s) : tlCoeff x = 0 := by
  rcases twoLevelVertex_eq_cases x with rfl | rfl | ⟨j, rfl⟩ | ⟨j, l, rfl⟩
  · exact absurd tlRoot_mem_tlSubspace hx
  · rfl
  · rfl
  · exact absurd (tlLeaf_mem_tlSubspace j l) hx

private lemma tlCoeff_eq_one_of_mem_ne {r s : ℕ} {x : TwoLevelVertex r s}
    (hxN : x ∈ tlSubspace r s) (hxo : x ≠ tlRoot) : tlCoeff x = 1 := by
  rcases (Set.mem_insert_iff.mp hxN).resolve_left hxo with ⟨⟨j, l⟩, rfl⟩
  rfl

end TwoLevelTree

/-! ### 2. Exact Geodesic Paths and `q`-Metric Distances in `T_{r, s}` -/

section TreeDistances

private lemma tlDist_rpow_eq_sum {q : ℝ} (hq : q ≠ 0) {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) (x y : V) :
    weightedTreeDist q hT w x y ^ q =
      ((hT.uniquePath x y).edges.map (fun e ↦ w e ^ q)).sum := by
  rw [weightedTreeDist_def]
  have hnn : 0 ≤ ((hT.uniquePath x y).edges.map (fun e ↦ w e ^ q)).sum :=
    List.sum_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
      exact Real.rpow_nonneg (hw e ((hT.uniquePath x y).edges_subset_edgeSet he)) q
  rw [← Real.rpow_mul hnn, one_div_mul_cancel hq, Real.rpow_one]

private def tlWalkRootHub {r s : ℕ} : (tlTree r s).1.Walk tlRoot tlHub :=
  SimpleGraph.Walk.cons tlTree_adj_root_hub SimpleGraph.Walk.nil

private def tlWalkRootBranch {r s : ℕ} (j : Fin r) :
    (tlTree r s).1.Walk tlRoot (tlBranch j) :=
  SimpleGraph.Walk.cons tlTree_adj_root_hub
    (SimpleGraph.Walk.cons (tlTree_adj_hub_branch j) SimpleGraph.Walk.nil)

private def tlWalkRootLeaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    (tlTree r s).1.Walk tlRoot (tlLeaf j l) :=
  SimpleGraph.Walk.cons tlTree_adj_root_hub
    (SimpleGraph.Walk.cons (tlTree_adj_hub_branch j)
      (SimpleGraph.Walk.cons (tlTree_adj_branch_leaf j l) SimpleGraph.Walk.nil))

private lemma tlUniquePath_root_hub {r s : ℕ} :
    (tlTree r s).2.uniquePath tlRoot tlHub = tlWalkRootHub := by
  refine ((tlTree r s).2.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' ?_)).symm
  simp [tlWalkRootHub]

private lemma tlUniquePath_root_branch {r s : ℕ} (j : Fin r) :
    (tlTree r s).2.uniquePath tlRoot (tlBranch j) = tlWalkRootBranch j := by
  refine ((tlTree r s).2.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' ?_)).symm
  simp [tlWalkRootBranch]

private lemma tlUniquePath_root_leaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    (tlTree r s).2.uniquePath tlRoot (tlLeaf j l) = tlWalkRootLeaf j l := by
  refine ((tlTree r s).2.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' ?_)).symm
  simp [tlWalkRootLeaf]

private lemma tlDist_rpow_root_leaf {q w0 : ℝ} (hq : q ≠ 0) (hw0 : 0 < w0) {r s : ℕ}
    (j : Fin r) (l : Fin s) :
    weightedTreeDist q (tlTree r s).2 (tlWeight w0) tlRoot (tlLeaf j l) ^ q = w0 ^ q + 2 := by
  rw [tlDist_rpow_eq_sum hq (tlTree r s).2 (fun e _ ↦ (tlWeight_pos hw0 e).le),
    tlUniquePath_root_leaf]
  simp only [tlWalkRootLeaf, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tlWeight_root_hub,
    tlWeight_hub_branch, tlWeight_branch_leaf, Real.one_rpow]
  ring

private lemma tlDist_rpow_leaf_leaf_same {q w0 : ℝ} (hq : q ≠ 0) (hw0 : 0 < w0) {r s : ℕ}
    (j : Fin r) {l l' : Fin s} (hll' : l ≠ l') :
    weightedTreeDist q (tlTree r s).2 (tlWeight w0) (tlLeaf j l) (tlLeaf j l') ^ q = 2 := by
  let p : (tlTree r s).1.Walk (tlLeaf j l) (tlLeaf j l') :=
    SimpleGraph.Walk.cons (tlTree_adj_branch_leaf j l).symm
      (SimpleGraph.Walk.cons (tlTree_adj_branch_leaf j l') SimpleGraph.Walk.nil)
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simp [p, hll', tlBranch_ne_tlLeaf _ _ _ |>.symm])
  rw [tlDist_rpow_eq_sum hq (tlTree r s).2 (fun e _ ↦ (tlWeight_pos hw0 e).le),
    ← (tlTree r s).2.uniquePath_eq_of_isPath hp]
  simp [p, Real.one_rpow]; norm_num

private lemma tlDist_rpow_leaf_leaf_diff {q w0 : ℝ} (hq : q ≠ 0) (hw0 : 0 < w0) {r s : ℕ}
    {j j' : Fin r} (hjj' : j ≠ j') (l : Fin s) (l' : Fin s) :
    weightedTreeDist q (tlTree r s).2 (tlWeight w0) (tlLeaf j l) (tlLeaf j' l') ^ q = 4 := by
  let p : (tlTree r s).1.Walk (tlLeaf j l) (tlLeaf j' l') :=
    SimpleGraph.Walk.cons (tlTree_adj_branch_leaf j l).symm
      (SimpleGraph.Walk.cons (tlTree_adj_hub_branch j).symm
        (SimpleGraph.Walk.cons (tlTree_adj_hub_branch j')
          (SimpleGraph.Walk.cons (tlTree_adj_branch_leaf j' l') SimpleGraph.Walk.nil)))
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
    exact ⟨⟨(tlBranch_ne_tlLeaf j j l).symm, (tlHub_ne_tlLeaf j l).symm,
      (tlBranch_ne_tlLeaf j' j l).symm, fun h ↦ hjj' (tlLeaf_inj.mp h).1⟩,
      ⟨(tlHub_ne_tlBranch j).symm, fun h ↦ hjj' (tlBranch_inj.mp h), tlBranch_ne_tlLeaf j j' l'⟩,
      ⟨tlHub_ne_tlBranch j', tlHub_ne_tlLeaf j' l'⟩, ⟨tlBranch_ne_tlLeaf j' j' l', not_false⟩⟩)
  rw [tlDist_rpow_eq_sum hq (tlTree r s).2 (fun e _ ↦ (tlWeight_pos hw0 e).le),
    ← (tlTree r s).2.uniquePath_eq_of_isPath hp]
  simp [p, Real.one_rpow]; norm_num

end TreeDistances

/-! ### 3. Upper Bound via the Explicit Tree `T_{r, s}` -/

section UpperBound

private lemma tlSubtreeVertices_hub {r s : ℕ} :
    subtreeVertices (tlTree r s).2 tlRoot tlHub = ({tlRoot}ᶜ : Set (TwoLevelVertex r s)) := by
  ext y; simp only [mem_subtreeVertices_iff, (tlTree r s).2.isAncestor_def,
    Set.mem_compl_iff, Set.mem_singleton_iff]
  rcases twoLevelVertex_eq_cases y with rfl | rfl | ⟨j, rfl⟩ | ⟨j, l, rfl⟩
  · rw [(tlTree r s).2.uniquePath_self]; simp [tlRoot_ne_tlHub.symm]
  · rw [tlUniquePath_root_hub]; simp [tlWalkRootHub, tlRoot_ne_tlHub.symm]
  · rw [tlUniquePath_root_branch]; simp [tlWalkRootBranch, (tlRoot_ne_tlBranch j).symm]
  · rw [tlUniquePath_root_leaf]; simp [tlWalkRootLeaf, (tlRoot_ne_tlLeaf j l).symm]

private lemma tlSubtreeVertices_branch {r s : ℕ} (j : Fin r) :
    subtreeVertices (tlTree r s).2 tlRoot (tlBranch j) =
      insert (tlBranch j) (Set.range (tlLeaf j)) := by
  ext y; simp only [mem_subtreeVertices_iff, (tlTree r s).2.isAncestor_def,
    Set.mem_insert_iff, Set.mem_range]
  rcases twoLevelVertex_eq_cases y with rfl | rfl | ⟨j', rfl⟩ | ⟨j', l', rfl⟩
  · rw [(tlTree r s).2.uniquePath_self]
    simp [(tlRoot_ne_tlBranch j).symm, fun l ↦ (tlRoot_ne_tlLeaf j l).symm]
  · rw [tlUniquePath_root_hub]
    simp [tlWalkRootHub, (tlRoot_ne_tlBranch j).symm, (tlHub_ne_tlBranch j).symm,
      fun l ↦ (tlHub_ne_tlLeaf j l).symm]
  · rw [tlUniquePath_root_branch]
    simp only [tlWalkRootBranch, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, (tlRoot_ne_tlBranch j).symm,
      (tlHub_ne_tlBranch j).symm, false_or, tlBranch_inj]
    constructor
    · rintro rfl; exact Or.inl rfl
    · rintro (h | ⟨l, h⟩)
      · exact h.symm
      · exact False.elim (tlBranch_ne_tlLeaf j' j l h.symm)
  · rw [tlUniquePath_root_leaf]
    simp only [tlWalkRootLeaf, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, (tlRoot_ne_tlBranch j).symm,
      (tlHub_ne_tlBranch j).symm, tlBranch_ne_tlLeaf j j' l', false_or, or_false, tlBranch_inj,
      (tlBranch_ne_tlLeaf j j' l').symm, tlLeaf_inj]
    exact ⟨fun h ↦ ⟨l', h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

private lemma tlSubtreeVertices_leaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    subtreeVertices (tlTree r s).2 tlRoot (tlLeaf j l) = {tlLeaf j l} := by
  ext y; simp only [mem_subtreeVertices_iff, (tlTree r s).2.isAncestor_def, Set.mem_singleton_iff]
  rcases twoLevelVertex_eq_cases y with rfl | rfl | ⟨j', rfl⟩ | ⟨j', l', rfl⟩
  · rw [(tlTree r s).2.uniquePath_self]; simp [(tlRoot_ne_tlLeaf j l).symm]
  · rw [tlUniquePath_root_hub]
    simp [tlWalkRootHub, (tlRoot_ne_tlLeaf j l).symm, (tlHub_ne_tlLeaf j l).symm]
  · rw [tlUniquePath_root_branch]
    simp [tlWalkRootBranch, (tlRoot_ne_tlLeaf j l).symm, (tlHub_ne_tlLeaf j l).symm,
      (tlBranch_ne_tlLeaf j' j l).symm]
  · rw [tlUniquePath_root_leaf]
    simp [tlWalkRootLeaf, (tlRoot_ne_tlLeaf j l).symm, (tlHub_ne_tlLeaf j l).symm,
      (tlBranch_ne_tlLeaf j' j l).symm, eq_comm]

private lemma tlErase_root_eq (r s : ℕ) :
    Finset.univ.erase (tlRoot : TwoLevelVertex r s) =
      ({tlHub} : Finset (TwoLevelVertex r s)) ∪
        ((Finset.univ.image tlBranch) ∪
          Finset.univ.image (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2)) := by
  ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_image, Prod.exists]
  rcases twoLevelVertex_eq_cases x with rfl | rfl | ⟨j, rfl⟩ | ⟨j, l, rfl⟩
  · simp only [ne_eq, not_true_eq_false, false_iff, not_or, not_exists, true_and]
    exact ⟨tlRoot_ne_tlHub, fun j h ↦ tlRoot_ne_tlBranch j h.symm,
      fun j l h ↦ tlRoot_ne_tlLeaf j l h.symm⟩
  · simp [tlRoot_ne_tlHub.symm]
  · simp [(tlRoot_ne_tlBranch j).symm]
  · simp [(tlRoot_ne_tlLeaf j l).symm]

private lemma tlDisjoint_hub_union (r s : ℕ) :
    Disjoint ({tlHub} : Finset (TwoLevelVertex r s))
      ((Finset.univ.image tlBranch) ∪
        Finset.univ.image (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2)) := by
  refine Finset.disjoint_left.mpr fun x hx hbc ↦ ?_
  rw [Finset.mem_singleton.mp hx] at hbc
  rcases Finset.mem_union.mp hbc with hb | hc
  · rcases Finset.mem_image.mp hb with ⟨j, _, h⟩; exact tlHub_ne_tlBranch j h.symm
  · rcases Finset.mem_image.mp hc with ⟨⟨j, l⟩, _, h⟩; exact tlHub_ne_tlLeaf j l h.symm

private lemma tlDisjoint_branch_leaf (r s : ℕ) :
    Disjoint (Finset.univ.image (tlBranch : Fin r → TwoLevelVertex r s))
      (Finset.univ.image (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2)) := by
  refine Finset.disjoint_left.mpr fun x hb hc ↦ ?_
  rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨⟨j', l'⟩, _, h⟩
  exact tlBranch_ne_tlLeaf j j' l' h.symm

private lemma tlSubtreeCoeff_hub {r s : ℕ} :
    subtreeCoeff (tlTree r s).2 tlRoot tlHub tlCoeff = (r * s : ℝ) := by
  have herase : ({tlRoot}ᶜ : Set (TwoLevelVertex r s)) =
      ((Finset.univ.erase tlRoot : Finset (TwoLevelVertex r s)) : Set (TwoLevelVertex r s)) := by
    ext x; simp
  rw [subtreeCoeff_def, tlSubtreeVertices_hub, herase, finsum_mem_coe_finset,
    tlErase_root_eq, Finset.sum_union (tlDisjoint_hub_union r s),
    Finset.sum_union (tlDisjoint_branch_leaf r s)]
  have hA : ∑ x ∈ ({tlHub} : Finset (TwoLevelVertex r s)), tlCoeff x = 0 := by simp
  have hB : ∑ x ∈ Finset.univ.image (tlBranch : Fin r → TwoLevelVertex r s), tlCoeff x = 0 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ tlBranch_inj.mp h)]; simp
  have hC : ∑ x ∈ Finset.univ.image (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2), tlCoeff x =
      (r * s : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by
      rcases tlLeaf_inj.mp h with ⟨h1, h2⟩; exact Prod.ext h1 h2)]
    simp [Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
  rw [hA, hB, hC, zero_add, zero_add]

private lemma tlSubtreeCoeff_branch {r s : ℕ} (j : Fin r) :
    subtreeCoeff (tlTree r s).2 tlRoot (tlBranch j) tlCoeff = (s : ℝ) := by
  rw [subtreeCoeff_def, tlSubtreeVertices_branch]
  have hnot : (tlBranch j : TwoLevelVertex r s) ∉
      Set.range (tlLeaf j : Fin s → TwoLevelVertex r s) := by
    rintro ⟨l, h⟩; exact tlBranch_ne_tlLeaf j j l h.symm
  rw [finsum_mem_insert _ hnot (Set.toFinite _), tlCoeff_branch, zero_add,
    finsum_mem_range (fun a b h ↦ (tlLeaf_inj.mp h).2), finsum_eq_sum_of_fintype]
  simp

private lemma tlSubtreeCoeff_leaf {r s : ℕ} (j : Fin r) (l : Fin s) :
    subtreeCoeff (tlTree r s).2 tlRoot (tlLeaf j l) tlCoeff = 1 := by
  rw [subtreeCoeff_def, tlSubtreeVertices_leaf, finsum_mem_singleton, tlCoeff_leaf]

private lemma tlTreeFunctionalRpow_eq {q w0 : ℝ} (hq : q ≠ 0) (hw0 : 0 < w0) (r s : ℕ) :
    treeFunctionalRpow (1 / 2) (weightedTreeDist q (tlTree r s).2 (tlWeight w0)) tlRoot
        (tlTree r s).2 tlCoeff =
      Real.sqrt ((r * s : ℝ) * w0) + (r : ℝ) * Real.sqrt s + (r * s : ℝ) := by
  let d := weightedTreeDist q (tlTree r s).2 (tlWeight w0)
  rw [treeFunctionalRpow_eq_sum_erase, tlErase_root_eq,
    Finset.sum_union (tlDisjoint_hub_union r s), Finset.sum_union (tlDisjoint_branch_leaf r s)]
  have hA : ∑ x ∈ ({tlHub} : Finset (TwoLevelVertex r s)),
      |subtreeCoeff (tlTree r s).2 tlRoot x tlCoeff *
        d (treePred (tlTree r s).2 tlRoot x) x| ^ (1 / 2 : ℝ) =
      Real.sqrt ((r * s : ℝ) * w0) := by
    rw [Finset.sum_singleton, tlSubtreeCoeff_hub, tlTree_treePred, tlParent_hub]
    have hd_rh : d tlRoot tlHub = w0 := by
      simpa [d] using weightedTreeDist_adj hq (tlTree r s).2 tlTree_adj_root_hub
        (tlWeight_pos hw0 _).le
    rw [hd_rh, abs_of_nonneg (mul_nonneg (by positivity) hw0.le), Real.sqrt_eq_rpow]
  have hB : ∑ x ∈ Finset.univ.image (tlBranch : Fin r → TwoLevelVertex r s),
      |subtreeCoeff (tlTree r s).2 tlRoot x tlCoeff *
        d (treePred (tlTree r s).2 tlRoot x) x| ^ (1 / 2 : ℝ) = (r : ℝ) * Real.sqrt s := by
    rw [Finset.sum_image (fun a _ b _ h ↦ tlBranch_inj.mp h)]
    calc ∑ j : Fin r, |subtreeCoeff (tlTree r s).2 tlRoot (tlBranch j) tlCoeff *
          d (treePred (tlTree r s).2 tlRoot (tlBranch j)) (tlBranch j)| ^ (1 / 2 : ℝ)
        = ∑ _j : Fin r, Real.sqrt s := Finset.sum_congr rfl fun j _ ↦ by
            have hd_hb : d tlHub (tlBranch j) = 1 := by
              simpa [d] using weightedTreeDist_adj hq (tlTree r s).2 (tlTree_adj_hub_branch j)
                (tlWeight_pos hw0 _).le
            rw [tlSubtreeCoeff_branch, tlTree_treePred, tlParent_branch, hd_hb, mul_one,
              abs_of_nonneg (Nat.cast_nonneg s), Real.sqrt_eq_rpow]
      _ = (r : ℝ) * Real.sqrt s := by simp [Finset.card_univ, nsmul_eq_mul]
  have hC : ∑ x ∈ Finset.univ.image (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2),
      |subtreeCoeff (tlTree r s).2 tlRoot x tlCoeff *
        d (treePred (tlTree r s).2 tlRoot x) x| ^ (1 / 2 : ℝ) = (r * s : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by
      rcases tlLeaf_inj.mp h with ⟨h1, h2⟩; exact Prod.ext h1 h2)]
    calc ∑ p : Fin r × Fin s, |subtreeCoeff (tlTree r s).2 tlRoot (tlLeaf p.1 p.2) tlCoeff *
          d (treePred (tlTree r s).2 tlRoot (tlLeaf p.1 p.2)) (tlLeaf p.1 p.2)| ^ (1 / 2 : ℝ)
        = ∑ _p : Fin r × Fin s, (1 : ℝ) := Finset.sum_congr rfl fun ⟨j, l⟩ _ ↦ by
            have hd_bl : d (tlBranch j) (tlLeaf j l) = 1 := by
              simpa [d] using weightedTreeDist_adj hq (tlTree r s).2 (tlTree_adj_branch_leaf j l)
                (tlWeight_pos hw0 _).le
            rw [tlSubtreeCoeff_leaf, tlTree_treePred, tlParent_leaf, hd_bl, mul_one, abs_one,
              Real.one_rpow]
      _ = (r * s : ℝ) := by simp [Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
  rw [hA, hB, hC, add_assoc]

end UpperBound

/-! ### 4. Lower Bound on `N` via Cluster Entry Vertices -/

section LowerBound

private def tlCluster (r s : ℕ) (j : Fin r) : Finset ↥(tlSubspace r s) :=
  Finset.univ.image (fun l : Fin s ↦ ⟨tlLeaf j l, tlLeaf_mem_tlSubspace j l⟩)

private lemma card_tlCluster (r s : ℕ) (j : Fin r) : (tlCluster r s j).card = s := by
  rw [tlCluster, Finset.card_image_of_injective _ fun _ _ h ↦
    (tlLeaf_inj.mp (congrArg Subtype.val h)).2, Finset.card_univ, Fintype.card_fin]

private lemma tlCluster_ne_root {r s : ℕ} {j : Fin r} {u : ↥(tlSubspace r s)}
    (hu : u ∈ tlCluster r s j) : u ≠ ⟨tlRoot, tlRoot_mem_tlSubspace⟩ := by
  rcases Finset.mem_image.mp hu with ⟨l, _, rfl⟩
  intro h; exact tlRoot_ne_tlLeaf j l (congrArg Subtype.val h).symm

private lemma tlCluster_pairwiseDisjoint (r s : ℕ) :
    ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (tlCluster r s) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases Finset.mem_image.mp hu₁ with ⟨l₁, _, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨l₂, _, h₂⟩
  exact hne (tlLeaf_inj.mp (congrArg Subtype.val h₂)).1.symm

private lemma erase_root_eq_biUnion_tlCluster (r s : ℕ) [Fintype ↥(tlSubspace r s)] :
    Finset.univ.erase (⟨tlRoot, tlRoot_mem_tlSubspace⟩ : ↥(tlSubspace r s)) =
      Finset.univ.biUnion (tlCluster r s) := by
  ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
    tlCluster, Finset.mem_image, true_and]
  constructor
  · intro hu
    have hmem : u.1 ∈ Set.range (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2) :=
      (Set.mem_insert_iff.mp u.2).resolve_left fun h ↦ hu (Subtype.ext h)
    rcases hmem with ⟨⟨j, l⟩, hjl⟩
    exact ⟨j, l, Subtype.ext hjl⟩
  · rintro ⟨j, l, rfl⟩ h
    exact tlRoot_ne_tlLeaf j l (congrArg Subtype.val h).symm

private noncomputable def tlEntryFun {r s : ℕ}
    (S : RootedTree ↥(tlSubspace r s) ⟨tlRoot, tlRoot_mem_tlSubspace⟩)
    (j : Fin r) (u : ↥(tlSubspace r s)) : ↥(tlSubspace r s) :=
  let o : ↥(tlSubspace r s) := ⟨tlRoot, tlRoot_mem_tlSubspace⟩
  let _ := Classical.propDecidable
  if _h : u ∈ tlCluster r s j ∧ treePred S.2 o u ∈ tlCluster r s j then
    tlEntryFun S j (treePred S.2 o u)
  else u
termination_by treeRank S.1 ⟨tlRoot, tlRoot_mem_tlSubspace⟩ u
decreasing_by
  have hlt := treeRank_treePred_add_one S.2 (tlCluster_ne_root _h.1)
  omega

private lemma tlEntryFun_mem {r s : ℕ}
    (S : RootedTree ↥(tlSubspace r s) ⟨tlRoot, tlRoot_mem_tlSubspace⟩) (j : Fin r) :
    ∀ u ∈ tlCluster r s j,
      tlEntryFun S j u ∈ tlCluster r s j ∧
        treePred S.2 ⟨tlRoot, tlRoot_mem_tlSubspace⟩ (tlEntryFun S j u) ∉ tlCluster r s j := by
  let o : ↥(tlSubspace r s) := ⟨tlRoot, tlRoot_mem_tlSubspace⟩
  suffices h : ∀ (k : ℕ) (u : ↥(tlSubspace r s)),
      treeRank S.1 o u ≤ k → u ∈ tlCluster r s j →
        tlEntryFun S j u ∈ tlCluster r s j ∧ treePred S.2 o (tlEntryFun S j u) ∉ tlCluster r s j
    from fun u hu ↦ h _ u le_rfl hu
  intro k; induction k with
  | zero =>
    intro u hk hu
    exfalso; exact tlCluster_ne_root hu ((treeRank_eq_zero_iff S.2).mp (Nat.eq_zero_of_le_zero hk))
  | succ k ih =>
    intro u hk hu
    rw [tlEntryFun]
    split_ifs with h
    · have hlt := treeRank_treePred_add_one S.2 (tlCluster_ne_root hu)
      change treeRank S.1 o (treePred S.2 o u) + 1 = treeRank S.1 o u at hlt
      exact ih (treePred S.2 o u) (by omega) h.2
    · exact ⟨hu, fun hp ↦ h ⟨hu, hp⟩⟩

private lemma tlEntryFun_of_notMem {r s : ℕ}
    (S : RootedTree ↥(tlSubspace r s) ⟨tlRoot, tlRoot_mem_tlSubspace⟩) (j : Fin r)
    {u : ↥(tlSubspace r s)}
    (hp : treePred S.2 ⟨tlRoot, tlRoot_mem_tlSubspace⟩ u ∉ tlCluster r s j) :
    tlEntryFun S j u = u := by
  rw [tlEntryFun]; simp [hp]

private lemma mem_subtreeVertices_tlEntryFun {r s : ℕ}
    (S : RootedTree ↥(tlSubspace r s) ⟨tlRoot, tlRoot_mem_tlSubspace⟩) (j : Fin r) :
    ∀ u ∈ tlCluster r s j,
      u ∈ subtreeVertices S.2 ⟨tlRoot, tlRoot_mem_tlSubspace⟩ (tlEntryFun S j u) := by
  let o : ↥(tlSubspace r s) := ⟨tlRoot, tlRoot_mem_tlSubspace⟩
  suffices h : ∀ (k : ℕ) (u : ↥(tlSubspace r s)),
      treeRank S.1 o u ≤ k → u ∈ tlCluster r s j →
        u ∈ subtreeVertices S.2 o (tlEntryFun S j u)
    from fun u hu ↦ h _ u le_rfl hu
  intro k; induction k with
  | zero =>
    intro u hk hu
    exfalso; exact tlCluster_ne_root hu ((treeRank_eq_zero_iff S.2).mp (Nat.eq_zero_of_le_zero hk))
  | succ k ih =>
    intro u hk hu
    rw [tlEntryFun]
    split_ifs with h
    · have hlt := treeRank_treePred_add_one S.2 (tlCluster_ne_root hu)
      change treeRank S.1 o (treePred S.2 o u) + 1 = treeRank S.1 o u at hlt
      have hanc₁ := (mem_subtreeVertices_iff S.2).mp (ih (treePred S.2 o u) (by omega) h.2)
      have hanc₂ := S.2.treeParent_isAncestor (tlCluster_ne_root hu)
      rw [← treePred_def] at hanc₂
      exact (mem_subtreeVertices_iff S.2).mpr (S.2.isAncestor_trans hanc₁ hanc₂)
    · exact self_mem_subtreeVertices S.2 o u

private lemma tlSubtreeCoeff_cluster_eq_ncard {r s : ℕ}
    (S : RootedTree ↥(tlSubspace r s) ⟨tlRoot, tlRoot_mem_tlSubspace⟩)
    {v : ↥(tlSubspace r s)} (hv : v ≠ ⟨tlRoot, tlRoot_mem_tlSubspace⟩) :
    subtreeCoeff S.2 ⟨tlRoot, tlRoot_mem_tlSubspace⟩ v (fun u ↦ tlCoeff u.1) =
      ((subtreeVertices S.2 ⟨tlRoot, tlRoot_mem_tlSubspace⟩ v).ncard : ℝ) := by
  let o : ↥(tlSubspace r s) := ⟨tlRoot, tlRoot_mem_tlSubspace⟩
  rw [subtreeCoeff_def]
  have h1 : ∀ y ∈ subtreeVertices S.2 o v, tlCoeff y.1 = 1 := fun y hy ↦
    tlCoeff_eq_one_of_mem_ne y.2 fun h ↦
      root_notMem_subtreeVertices_of_ne S.2 hv (by
        have hyo : y = o := Subtype.ext h
        rw [hyo] at hy
        exact hy)
  have hfin := Set.toFinite (subtreeVertices S.2 o v)
  rw [finsum_mem_congr rfl h1, ← hfin.coe_toFinset, finsum_mem_coe_finset,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset, hfin.coe_toFinset]

private lemma tlDist_inter_cluster {q w0 : ℝ} (hq : 0 < q) (hw0 : 0 < w0)
    (hw0_eq : w0 ^ q + 2 = 4) {r s : ℕ} {j : Fin r} {u v : ↥(tlSubspace r s)}
    (hu : u ∉ tlCluster r s j) (hv : v ∈ tlCluster r s j) :
    weightedTreeDist q (tlTree r s).2 (tlWeight w0) u.1 v.1 = 4 ^ (1 / q) := by
  rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
  have hpow : weightedTreeDist q (tlTree r s).2 (tlWeight w0) u.1 (tlLeaf j l) ^ q = 4 := by
    rcases (Set.mem_insert_iff.mp u.2) with hroot | ⟨⟨j', l'⟩, hleaf⟩
    · rw [hroot, tlDist_rpow_root_leaf hq.ne' hw0, hw0_eq]
    · have hjj' : j' ≠ j := fun h ↦ hu (Finset.mem_image.mpr
        ⟨l', Finset.mem_univ _, Subtype.ext (hleaf.symm.trans (congrArg (tlLeaf · l') h)).symm⟩)
      rw [← hleaf, tlDist_rpow_leaf_leaf_diff hq.ne' hw0 hjj']
  have hnn : 0 ≤ weightedTreeDist q (tlTree r s).2 (tlWeight w0) u.1 (tlLeaf j l) :=
    weightedTreeDist_nonneg q (tlTree r s).2 (fun e _ ↦ (tlWeight_pos hw0 e).le) _ _
  have hr := congrArg (· ^ (1 / q)) hpow
  rwa [← Real.rpow_mul hnn, mul_one_div_cancel hq.ne', Real.rpow_one] at hr

private lemma tlDist_intra_cluster {q w0 : ℝ} (hq : 0 < q) (hw0 : 0 < w0)
    {r s : ℕ} {j : Fin r} {u v : ↥(tlSubspace r s)}
    (hu : u ∈ tlCluster r s j) (hv : v ∈ tlCluster r s j) (huv : u ≠ v) :
    weightedTreeDist q (tlTree r s).2 (tlWeight w0) u.1 v.1 = 2 ^ (1 / q) := by
  rcases Finset.mem_image.mp hu with ⟨l₁, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨l₂, _, rfl⟩
  have hll : l₁ ≠ l₂ := fun h ↦ huv (Subtype.ext (congrArg (tlLeaf j) h))
  have hpow : weightedTreeDist q (tlTree r s).2 (tlWeight w0) (tlLeaf j l₁) (tlLeaf j l₂) ^ q =
      2 := tlDist_rpow_leaf_leaf_same hq.ne' hw0 j hll
  have hnn : 0 ≤ weightedTreeDist q (tlTree r s).2 (tlWeight w0) (tlLeaf j l₁) (tlLeaf j l₂) :=
    weightedTreeDist_nonneg q (tlTree r s).2 (fun e _ ↦ (tlWeight_pos hw0 e).le) _ _
  have hr := congrArg (· ^ (1 / q)) hpow
  rwa [← Real.rpow_mul hnn, mul_one_div_cancel hq.ne', Real.rpow_one] at hr

private lemma tl_treeFunctionalRpow_ge {r s : ℕ} {w0 q : ℝ} (hw0 : 0 < w0)
    (hq : 0 < q) (hw0_eq : w0 ^ q + 2 = 4) (c : ℝ)
    (hc : ∀ m : ℕ, 1 ≤ m → m ≤ s →
      c * (m : ℝ) ≤ ((m : ℝ) - 1) * 2 ^ (1 / (2 * q)) + 4 ^ (1 / (2 * q)) * Real.sqrt m)
    (S : RootedTree ↥(tlSubspace r s) ⟨tlRoot, tlRoot_mem_tlSubspace⟩) :
    (r : ℝ) * (c * (s : ℝ)) ≤
      treeFunctionalRpow (1 / 2)
        (subDist (weightedTreeDist q (tlTree r s).2 (tlWeight w0)) (tlSubspace r s))
        ⟨tlRoot, tlRoot_mem_tlSubspace⟩ S.2 (fun u ↦ tlCoeff u.1) := by
  classical
  let _ : Fintype ↥(tlSubspace r s) := Fintype.ofFinite _
  let o : ↥(tlSubspace r s) := ⟨tlRoot, tlRoot_mem_tlSubspace⟩
  let d := weightedTreeDist q (tlTree r s).2 (tlWeight w0)
  let term : ↥(tlSubspace r s) → ℝ := fun v ↦
    |subtreeCoeff S.2 o v (fun u ↦ tlCoeff u.1) * subDist d (tlSubspace r s) (treePred S.2 o v) v| ^
      (1 / 2 : ℝ)
  rw [treeFunctionalRpow_eq_sum_erase, erase_root_eq_biUnion_tlCluster,
    Finset.sum_biUnion (fun _ _ _ _ hne ↦
      tlCluster_pairwiseDisjoint r s (Finset.mem_coe.mpr (Finset.mem_univ _))
        (Finset.mem_coe.mpr (Finset.mem_univ _)) hne)]
  have hcluster : ∀ j : Fin r, c * (s : ℝ) ≤ ∑ v ∈ tlCluster r s j, term v := fun j ↦ by
    let Entry := (tlCluster r s j).filter (fun e ↦ treePred S.2 o e ∉ tlCluster r s j)
    let B : ↥(tlSubspace r s) → Finset ↥(tlSubspace r s) :=
      fun e ↦ (tlCluster r s j).filter (fun v ↦ tlEntryFun S j v = e)
    have hmap : ∀ v ∈ tlCluster r s j, tlEntryFun S j v ∈ Entry :=
      fun v hv ↦ Finset.mem_filter.mpr (tlEntryFun_mem S j v hv)
    rw [← Finset.sum_fiberwise_of_maps_to hmap term]
    have hB_le : ∀ e ∈ Entry, c * ((B e).card : ℝ) ≤ ∑ v ∈ B e, term v := fun e he ↦ by
      have he_mem : e ∈ tlCluster r s j := (Finset.mem_filter.mp he).1
      have he_not : treePred S.2 o e ∉ tlCluster r s j := (Finset.mem_filter.mp he).2
      have he_fix : tlEntryFun S j e = e := tlEntryFun_of_notMem S j he_not
      have he_B : e ∈ B e := Finset.mem_filter.mpr ⟨he_mem, he_fix⟩
      have hm1 : 1 ≤ (B e).card := Finset.card_pos.mpr ⟨e, he_B⟩
      have hms : (B e).card ≤ s :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_tlCluster r s j)
      have hsub_B : (B e : Set ↥(tlSubspace r s)) ⊆ subtreeVertices S.2 o e := fun v hv ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv) with ⟨hvC, hve⟩
        exact hve ▸ mem_subtreeVertices_tlEntryFun S j v hvC
      have he_term : 4 ^ (1 / (2 * q)) * Real.sqrt (B e).card ≤ term e := by
        dsimp only [term]
        rw [tlSubtreeCoeff_cluster_eq_ncard S (tlCluster_ne_root he_mem), subDist_apply]
        dsimp only [d]
        rw [tlDist_inter_cluster hq hw0 hw0_eq he_not he_mem]
        have hnc : ((B e).card : ℝ) ≤ ((subtreeVertices S.2 o e).ncard : ℝ) := by
          exact_mod_cast (Set.ncard_coe_finset (B e) ▸
            Set.ncard_le_ncard hsub_B (Set.toFinite _))
        have hpow_eq : (4 : ℝ) ^ (1 / (2 * q)) * Real.sqrt (B e).card =
            (((B e).card : ℝ) * (4 : ℝ) ^ (1 / q)) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
            mul_comm (((B e).card : ℝ) ^ (1 / 2 : ℝ))]
          congr 2; ring
        rw [hpow_eq, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
        exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hnc (by positivity)) (by norm_num)
      have hrest_term : ∀ v ∈ (B e).erase e, (2 : ℝ) ^ (1 / (2 * q)) ≤ term v := fun v hv ↦ by
        have hv_ne : v ≠ e := (Finset.mem_erase.mp hv).1
        have hv_B : v ∈ B e := (Finset.mem_erase.mp hv).2
        have hv_C : v ∈ tlCluster r s j := (Finset.mem_filter.mp hv_B).1
        have hv_ent : tlEntryFun S j v = e := (Finset.mem_filter.mp hv_B).2
        have hp_C : treePred S.2 o v ∈ tlCluster r s j := by
          by_contra hp_not
          exact hv_ne ((tlEntryFun_of_notMem S j hp_not).symm.trans hv_ent)
        have hp_ne : treePred S.2 o v ≠ v := treePred_ne_self S.2 (tlCluster_ne_root hv_C)
        have h1_nc : (1 : ℝ) ≤ ((subtreeVertices S.2 o v).ncard : ℝ) := by
          exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, self_mem_subtreeVertices S.2 o v⟩
        dsimp only [term]
        rw [tlSubtreeCoeff_cluster_eq_ncard S (tlCluster_ne_root hv_C), subDist_apply]
        dsimp only [d]
        rw [tlDist_intra_cluster hq hw0 hp_C hv_C hp_ne]
        have hpow_eq : (2 : ℝ) ^ (1 / (2 * q)) = (1 * (2 : ℝ) ^ (1 / q)) ^ (1 / 2 : ℝ) := by
          rw [one_mul, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hpow_eq, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right h1_nc (by positivity)) (by norm_num)
      have hsum_erase : (((B e).card : ℝ) - 1) * 2 ^ (1 / (2 * q)) ≤
          ∑ v ∈ (B e).erase e, term v := by
        have hcard_er : (((B e).erase e).card : ℝ) = ((B e).card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem he_B, Nat.cast_sub hm1, Nat.cast_one]
        rw [← hcard_er, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hrest_term
      rw [← Finset.add_sum_erase (B e) term he_B]
      exact (hc (B e).card hm1 hms).trans (add_le_add hsum_erase he_term |>.trans_eq (add_comm _ _))
    have hcard_sum : ∑ e ∈ Entry, ((B e).card : ℝ) = (s : ℝ) := by
      have hnat : ∑ e ∈ Entry, (B e).card = (tlCluster r s j).card :=
        Finset.sum_card_fiberwise_eq_card_filter (tlCluster r s j) Entry (tlEntryFun S j) |>.trans
          (congrArg Finset.card
            (by ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hmap v))
      exact_mod_cast hnat.trans (card_tlCluster r s j)
    calc c * (s : ℝ) = c * ∑ e ∈ Entry, ((B e).card : ℝ) := by rw [hcard_sum]
      _ = ∑ e ∈ Entry, c * ((B e).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ Entry, ∑ v ∈ B e, term v := Finset.sum_le_sum hB_le
  exact (Finset.sum_const _ |>.trans (by simp [nsmul_eq_mul])).symm.trans_le
    (Finset.sum_le_sum fun j _ ↦ hcluster j)

private lemma case1_scalar_bound (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    (7 / 2 : ℝ) * (m : ℝ) ≤
      ((m : ℝ) - 1) * (2 : ℝ) ^ (1 / (2 * (1 / 2 : ℝ))) +
        (4 : ℝ) ^ (1 / (2 * (1 / 2 : ℝ))) * Real.sqrt m := by
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm4R : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
  have h2 : (2 : ℝ) ^ (1 / (2 * (1 / 2 : ℝ))) = 2 := by
    rw [show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one]
  have h4 : (4 : ℝ) ^ (1 / (2 * (1 / 2 : ℝ))) = 4 := by
    rw [show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one]
  rw [h2, h4]
  have hsq : ((3 : ℝ) * (m : ℝ) + 4) ^ 2 ≤ (8 * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have hfac : (9 * (m : ℝ) - 4) * ((m : ℝ) - 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hle : (3 : ℝ) * (m : ℝ) + 4 ≤ 8 * Real.sqrt m := by nlinarith [Real.sqrt_nonneg m]
  linarith

private lemma case2_scalar_bound (m : ℕ) (hm1 : 1 ≤ m) (hm16 : m ≤ 16) :
    ((15 * Real.sqrt 2 + 8) / 16) * (m : ℝ) ≤
      ((m : ℝ) - 1) * (2 : ℝ) ^ (1 / (2 * (1 : ℝ))) +
        (4 : ℝ) ^ (1 / (2 * (1 : ℝ))) * Real.sqrt m := by
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm16R : (m : ℝ) ≤ 16 := by exact_mod_cast hm16
  have h2 : (2 : ℝ) ^ (1 / (2 * (1 : ℝ))) = Real.sqrt 2 := by
    rw [show (1 : ℝ) / (2 * (1 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h4 : (4 : ℝ) ^ (1 / (2 * (1 : ℝ))) = 2 := by
    rw [show (1 : ℝ) / (2 * (1 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h2, h4]
  let c : ℝ := (15 * Real.sqrt 2 + 8) / 16
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hid : 256 * (((c - Real.sqrt 2) * (m : ℝ) + Real.sqrt 2) ^ 2 - 4 * (m : ℝ)) =
      ((m : ℝ) - 16) * ((8 - Real.sqrt 2) ^ 2 * (m : ℝ) - 32) := by
    dsimp only [c]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hfac : ((m : ℝ) - 16) * ((8 - Real.sqrt 2) ^ 2 * (m : ℝ) - 32) ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
    have h36 : (36 : ℝ) ≤ (8 - Real.sqrt 2) ^ 2 := by nlinarith
    nlinarith
  have hsq : ((c - Real.sqrt 2) * (m : ℝ) + Real.sqrt 2) ^ 2 ≤ (2 * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; linarith
  have hle : (c - Real.sqrt 2) * (m : ℝ) + Real.sqrt 2 ≤ 2 * Real.sqrt m := by
    nlinarith [Real.sqrt_nonneg m]
  change c * (m : ℝ) ≤ ((m : ℝ) - 1) * Real.sqrt 2 + 2 * Real.sqrt m
  linarith

private lemma rpow_half_sq_eq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_two (x ^ (1 / 2 : ℝ)), ← Real.rpow_mul hx,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]

/-- On `T_{25, 4}` with `q = 1/2` and root-hub edge weight `4`, the leaf-plus-root subspace `N`
has `(1/2)`-amenability constant strictly exceeding `4` (`(350 / 170)^2 = 1225 / 289 > 4`). -/
theorem four_lt_amenConst_twoLevel_25_4 :
    (4 : ℝ) < amenConst (1 / 2)
      (weightedTreeDist (1 / 2) (tlTree 25 4).2 (tlWeight 4)) (tlSubspace 25 4) := by
  let d := weightedTreeDist (1 / 2) (tlTree 25 4).2 (tlWeight 4)
  let N := tlSubspace 25 4
  let o : ↥N := ⟨tlRoot, tlRoot_mem_tlSubspace⟩
  have hw0 : (0 : ℝ) < 4 := by norm_num
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hd : Metric.IsPMetric (1 / 2) d :=
    isPMetric_weightedTreeDist hq (by norm_num) (tlTree 25 4).2 fun e _ ↦ tlWeight_pos hw0 e
  have hw0_eq : (4 : ℝ) ^ (1 / 2 : ℝ) + 2 = 4 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have hNt : Nontrivial ↥N :=
    ⟨⟨o, ⟨tlLeaf 0 0, tlLeaf_mem_tlSubspace 0 0⟩,
      fun h ↦ tlRoot_ne_tlLeaf 0 0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨S, hS⟩ := exists_rootedTree_norm_rpow_eq (hd.restrict N) (fun u ↦ tlCoeff u.1)
  have hlow_rpow : (350 : ℝ) ≤
      ‖deltaSum (1 / 2) (subDist d N) o (fun u ↦ tlCoeff u.1)‖ ^ (1 / 2 : ℝ) := by
    rw [hS]
    refine le_trans ?_ (tl_treeFunctionalRpow_ge hw0 hq hw0_eq (7 / 2)
      case1_scalar_bound S)
    norm_num
  have hup_rpow : ‖deltaSum (1 / 2) d tlRoot tlCoeff‖ ^ (1 / 2 : ℝ) ≤ 170 := by
    refine (norm_rpow_le_treeFunctionalRpow hd (tlTree 25 4).2 tlCoeff).trans ?_
    rw [tlTreeFunctionalRpow_eq hq.ne' hw0 25 4]
    norm_num
    have h400 : Real.sqrt 400 = 20 := by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h400, h4]; norm_num
  have hFS := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) (hd.restrict N)
  have hFM := NormedSpace.LipschitzFreeP.isPBanachSpace (o := tlRoot) hd
  have hlow : (350 : ℝ) ^ 2 ≤ ‖deltaSum (1 / 2) (subDist d N) o (fun u ↦ tlCoeff u.1)‖ := by
    have h2 := pow_le_pow_left₀ (by norm_num) hlow_rpow 2
    rwa [rpow_half_sq_eq (hFS.norm_nonneg _)] at h2
  have hup : ‖deltaSum (1 / 2) d tlRoot tlCoeff‖ ≤ (170 : ℝ) ^ 2 := by
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (hFM.norm_nonneg _) _) hup_rpow 2
    rwa [rpow_half_sq_eq (hFM.norm_nonneg _)] at h2
  have hamen := norm_deltaSum_le_amenConst_mul hd tlRoot_mem_tlSubspace
    (exists_isPAmenableWith_of_finite hd N) (fun _ hx ↦ tlCoeff_eq_zero_of_notMem hx)
    (Set.toFinite _)
  have hmul : amenConst (1 / 2) d N * ‖deltaSum (1 / 2) d tlRoot tlCoeff‖ ≤
      amenConst (1 / 2) d N * (170 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hup (amenConst_nonneg _ _ _)
  nlinarith

/-- On `T_{100, 16}` with `q = 1` and root-hub edge weight `2`, the leaf-plus-root subspace `N`
has `(1/2)`-amenability constant strictly exceeding `2`. -/
theorem two_lt_amenConst_twoLevel_100_16 :
    (2 : ℝ) < amenConst (1 / 2)
      (weightedTreeDist 1 (tlTree 100 16).2 (tlWeight 2)) (tlSubspace 100 16) := by
  let d := weightedTreeDist 1 (tlTree 100 16).2 (tlWeight 2)
  let N := tlSubspace 100 16
  let o : ↥N := ⟨tlRoot, tlRoot_mem_tlSubspace⟩
  have hw0 : (0 : ℝ) < 2 := by norm_num
  have hq : (0 : ℝ) < 1 := by norm_num
  have hdq : Metric.IsPMetric 1 d :=
    isPMetric_weightedTreeDist hq le_rfl (tlTree 100 16).2 fun e _ ↦ tlWeight_pos hw0 e
  have hdp : Metric.IsPMetric (1 / 2) d := hdq.mono (by norm_num) (by norm_num)
  have hw0_eq : (2 : ℝ) ^ (1 : ℝ) + 2 = 4 := by norm_num
  have hNt : Nontrivial ↥N :=
    ⟨⟨o, ⟨tlLeaf 0 0, tlLeaf_mem_tlSubspace 0 0⟩,
      fun h ↦ tlRoot_ne_tlLeaf 0 0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨S, hS⟩ := exists_rootedTree_norm_rpow_eq (hdp.restrict N) (fun u ↦ tlCoeff u.1)
  have hlow_rpow : 1500 * Real.sqrt 2 + 800 ≤
      ‖deltaSum (1 / 2) (subDist d N) o (fun u ↦ tlCoeff u.1)‖ ^ (1 / 2 : ℝ) := by
    rw [hS]
    refine le_trans ?_ (tl_treeFunctionalRpow_ge hw0 hq hw0_eq
      ((15 * Real.sqrt 2 + 8) / 16) case2_scalar_bound S)
    norm_num; ring_nf; rfl
  have hup_rpow : ‖deltaSum (1 / 2) d tlRoot tlCoeff‖ ^ (1 / 2 : ℝ) ≤ 2000 + 40 * Real.sqrt 2 := by
    refine (norm_rpow_le_treeFunctionalRpow hdp (tlTree 100 16).2 tlCoeff).trans ?_
    rw [tlTreeFunctionalRpow_eq hq.ne' hw0 100 16]
    norm_num
    have h3200 : Real.sqrt 3200 = 40 * Real.sqrt 2 := by
      rw [show (3200 : ℝ) = 40 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h3200, h16]; linarith
  have hFS := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) (hdp.restrict N)
  have hFM := NormedSpace.LipschitzFreeP.isPBanachSpace (o := tlRoot) hdp
  have hlow : (1500 * Real.sqrt 2 + 800) ^ 2 ≤
      ‖deltaSum (1 / 2) (subDist d N) o (fun u ↦ tlCoeff u.1)‖ := by
    have h2 := pow_le_pow_left₀ (by positivity) hlow_rpow 2
    rwa [rpow_half_sq_eq (hFS.norm_nonneg _)] at h2
  have hup : ‖deltaSum (1 / 2) d tlRoot tlCoeff‖ ≤ (2000 + 40 * Real.sqrt 2) ^ 2 := by
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (hFM.norm_nonneg _) _) hup_rpow 2
    rwa [rpow_half_sq_eq (hFM.norm_nonneg _)] at h2
  have hstrict : 2 * (2000 + 40 * Real.sqrt 2) ^ 2 < (1500 * Real.sqrt 2 + 800) ^ 2 := by
    have hdiff : Real.sqrt 2 * (2000 + 40 * Real.sqrt 2) < 1500 * Real.sqrt 2 + 800 := by
      have h500 : 500 * Real.sqrt 2 < 720 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsq2_pos : 0 < Real.sqrt 2 * (2000 + 40 * Real.sqrt 2) := by positivity
    have h2pow : (Real.sqrt 2 * (2000 + 40 * Real.sqrt 2)) ^ 2 =
        2 * (2000 + 40 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hamen := norm_deltaSum_le_amenConst_mul hdp tlRoot_mem_tlSubspace
    (exists_isPAmenableWith_of_finite hdp N) (fun _ hx ↦ tlCoeff_eq_zero_of_notMem hx)
    (Set.toFinite _)
  have hmul : amenConst (1 / 2) d N * ‖deltaSum (1 / 2) d tlRoot tlCoeff‖ ≤
      amenConst (1 / 2) d N * (2000 + 40 * Real.sqrt 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hup (amenConst_nonneg _ _ _)
  nlinarith

end LowerBound

/-! ### 5. Transport to `absAmenBounded` / `absAmen` and Literal Source Refutations -/

section Refutations

private lemma bddAbove_absAmenBounded_local {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n k : ℕ) :
    BddAbove {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
      Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) ≤ n ∧
      Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by
  refine ⟨(k + 1 : ℝ) ^ (1 / q), ?_⟩
  rintro r ⟨M, _, d, N, o, hdq, ho, _, hM, rfl⟩
  refine (amenConst_le_rpow_of_finite hp0 hpq hdq ho).2.trans
    (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdq.pos).le)
  have hle_k : (Nᶜ : Set M).ncard ≤ k := by
    refine (Set.ncard_le_ncard
      (show (Nᶜ : Set M) ⊆ ({o}ᶜ : Set M) from fun _ hx h ↦ hx (h ▸ ho))
      (Set.toFinite _)).trans ?_
    rw [← Nat.card_coe_set_eq]; exact hM
  exact_mod_cast (by omega : (Nᶜ : Set M).ncard + 1 ≤ k + 1)

private lemma tl_sdiff_card (r s : ℕ) :
    Nat.card ↥(tlSubspace r s \ {tlRoot}) = r * s := by
  have himg : tlSubspace r s \ {tlRoot} =
      Set.range (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2) := by
    ext x; simp only [tlSubspace_def, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range, Prod.exists]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, ?_⟩
    rintro ⟨j, l, rfl⟩
    exact ⟨Or.inr ⟨j, l, rfl⟩, (tlRoot_ne_tlLeaf j l).symm⟩
  have hinj : Function.Injective (fun p : Fin r × Fin s ↦ tlLeaf p.1 p.2) := fun a b h ↦ by
    rcases tlLeaf_inj.mp h with ⟨h1, h2⟩; exact Prod.ext h1 h2
  rw [Nat.card_coe_set_eq, himg, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma tl_compl_root_card (r s : ℕ) :
    Nat.card ↥({(tlRoot : TwoLevelVertex r s)}ᶜ : Set (TwoLevelVertex r s)) = 1 + r + r * s := by
  rw [Nat.card_coe_set_eq]
  have h := Set.ncard_add_ncard_compl ({(tlRoot : TwoLevelVertex r s)} : Set (TwoLevelVertex r s))
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card, card_twoLevelVertex] at h
  omega

/-- Concrete bound `4 < absAmenBounded (1/2) (1/2) 125 126` from `T_{25, 4}`. -/
theorem four_lt_absAmenBounded_half_125_126 :
    (4 : ℝ) < absAmenBounded (1 / 2) (1 / 2) 125 126 := by
  have hd : Metric.IsPMetric (1 / 2)
      (weightedTreeDist (1 / 2) (tlTree 25 4).2 (tlWeight 4)) :=
    isPMetric_weightedTreeDist (by norm_num) (by norm_num) (tlTree 25 4).2
      fun e _ ↦ tlWeight_pos (by norm_num) e
  refine four_lt_amenConst_twoLevel_25_4.trans_le ?_
  rw [absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded_local (by norm_num) le_rfl 125 126)
    ⟨TwoLevelVertex 25 4, inferInstance, weightedTreeDist (1 / 2) (tlTree 25 4).2 (tlWeight 4),
      tlSubspace 25 4, tlRoot, hd, tlRoot_mem_tlSubspace,
      by rw [tl_sdiff_card]; norm_num, by rw [tl_compl_root_card], rfl⟩

/-- Concrete bound `4 < absAmen (1/2) (1/2) 100` from `T_{25, 4}`. -/
theorem four_lt_absAmen_half_100 : (4 : ℝ) < absAmen (1 / 2) (1 / 2) 100 := by
  have hd : Metric.IsPMetric (1 / 2)
      (weightedTreeDist (1 / 2) (tlTree 25 4).2 (tlWeight 4)) :=
    isPMetric_weightedTreeDist (by norm_num) (by norm_num) (tlTree 25 4).2
      fun e _ ↦ tlWeight_pos (by norm_num) e
  rw [absAmen_eq_absAmenBounded_two_mul_sub_one (by norm_num) le_rfl (by norm_num)
    (by norm_num : 2 ≤ 100)]
  refine four_lt_amenConst_twoLevel_25_4.trans_le ?_
  rw [absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded_local (by norm_num) le_rfl 100 (2 * 100 - 1))
    ⟨TwoLevelVertex 25 4, inferInstance, weightedTreeDist (1 / 2) (tlTree 25 4).2 (tlWeight 4),
      tlSubspace 25 4, tlRoot, hd, tlRoot_mem_tlSubspace,
      by rw [tl_sdiff_card], by rw [tl_compl_root_card]; norm_num, rfl⟩

/-- Concrete bound `2 < absAmenBounded (1/2) 1 1700 1701` from `T_{100, 16}`. -/
theorem two_lt_absAmenBounded_half_one_1700_1701 :
    (2 : ℝ) < absAmenBounded (1 / 2) 1 1700 1701 := by
  have hd : Metric.IsPMetric 1
      (weightedTreeDist 1 (tlTree 100 16).2 (tlWeight 2)) :=
    isPMetric_weightedTreeDist (by norm_num) le_rfl (tlTree 100 16).2
      fun e _ ↦ tlWeight_pos (by norm_num) e
  refine two_lt_amenConst_twoLevel_100_16.trans_le ?_
  rw [absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded_local (by norm_num) (by norm_num) 1700 1701)
    ⟨TwoLevelVertex 100 16, inferInstance, weightedTreeDist 1 (tlTree 100 16).2 (tlWeight 2),
      tlSubspace 100 16, tlRoot, hd, tlRoot_mem_tlSubspace,
      by rw [tl_sdiff_card]; norm_num, by rw [tl_compl_root_card], rfl⟩

/-- Concrete bound `2 < absAmen (1/2) 1 1600` from `T_{100, 16}`. -/
theorem two_lt_absAmen_half_one_1600 : (2 : ℝ) < absAmen (1 / 2) 1 1600 := by
  have hd : Metric.IsPMetric 1
      (weightedTreeDist 1 (tlTree 100 16).2 (tlWeight 2)) :=
    isPMetric_weightedTreeDist (by norm_num) le_rfl (tlTree 100 16).2
      fun e _ ↦ tlWeight_pos (by norm_num) e
  rw [absAmen_eq_absAmenBounded_two_mul_sub_one (by norm_num) (by norm_num) le_rfl
    (by norm_num : 2 ≤ 1600)]
  refine two_lt_amenConst_twoLevel_100_16.trans_le ?_
  rw [absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded_local (by norm_num) (by norm_num) 1600 (2 * 1600 - 1))
    ⟨TwoLevelVertex 100 16, inferInstance, weightedTreeDist 1 (tlTree 100 16).2 (tlWeight 2),
      tlSubspace 100 16, tlRoot, hd, tlRoot_mem_tlSubspace,
      by rw [tl_sdiff_card], by rw [tl_compl_root_card]; norm_num, rfl⟩

/-- Refutation of the "In particular" bound `absamen_p^q(n, n + 1) ≤ 2^(1/q)` in
`fact:upperEstimateOneMorPoint`. -/
theorem not_absAmenBounded_succ_le_rpow :
    ¬ ∀ {p q : ℝ}, 0 < p → p ≤ q → q ≤ 1 → p < 1 → ∀ n : ℕ, 2 ≤ n →
      absAmenBounded p q n (n + 1) ≤ 2 ^ (1 / q) := by
  intro h
  have h125 := h (p := 1 / 2) (q := 1 / 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
    125 (by norm_num)
  have h4 : (2 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 4 := by
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  linarith [four_lt_absAmenBounded_half_125_126]

/-- Refutation of the one-more-point supremum identity `⨆ n, absamen_p^q(n + 2, n + 3) = 2^(1/q)`
in `prop:estimateOneMorePoint`. -/
theorem not_iSup_absAmenBounded_succ_eq_rpow :
    ¬ ∀ {p q : ℝ}, 0 < p → p ≤ q → q ≤ 1 → p < 1 →
      (⨆ n : ℕ, absAmenBounded p q (n + 2) (n + 3)) = 2 ^ (1 / q) := by
  intro h
  have hs := h (p := 1 / 2) (q := 1 / 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h4 : (2 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 4 := by
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h4] at hs
  by_cases hbdd : BddAbove (Set.range fun n : ℕ ↦ absAmenBounded (1 / 2) (1 / 2) (n + 2) (n + 3))
  · have hle := le_ciSup hbdd 123
    linarith [four_lt_absAmenBounded_half_125_126]
  · rw [Real.iSup_of_not_bddAbove hbdd] at hs
    norm_num at hs

/-- Refutation of bullet 1 (`absamen_p^q(n, k) ≤ (k - n + 1)^(1/q)`) of `thm:basso`. -/
theorem not_absAmenBounded_le_basso :
    ¬ ∀ {p q : ℝ}, 0 < p → p ≤ q → q ≤ 1 → p < 1 → ∀ n k : ℕ, 2 ≤ n → n < k →
      absAmenBounded p q n k ≤ ((k - n + 1 : ℕ) : ℝ) ^ (1 / q) := by
  intro h
  have h125 := h (p := 1 / 2) (q := 1 / 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
    125 126 (by norm_num) (by norm_num)
  have h4 : (((126 - 125 + 1 : ℕ) : ℝ)) ^ (1 / (1 / 2 : ℝ)) = 4 := by
    rw [show (126 - 125 + 1 : ℕ) = 2 by norm_num,
      show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  linarith [four_lt_absAmenBounded_half_125_126]

/-- Refutation of the literal exact-leaf (`|leaf(T)| = n`) formulation of Part 1 of
`thm:reductionExamples`. -/
theorem not_absAmenBounded_eq_sup_weightedTrees_exactLeaves :
    ¬ ∀ {p q : ℝ}, 0 < p → p ≤ q → q ≤ 1 → p < 1 → ∀ n k : ℕ, 2 ≤ n → n < k →
      absAmenBounded p q n k =
        sSup (insert (absAmenBounded p q n (k - 1))
          {r : ℝ | ∃ T : WeightedRootedTrees k,
            (treeLeaves T.isTree (0 : Fin (k + 1))).ncard = n ∧
              r = amenConst p (weightedTreeDist q T.isTree T.weight)
                (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0))}) := by
  classical
  intro h
  let P : ℕ → Prop := fun k ↦ 3 ≤ k ∧ (4 : ℝ) < absAmenBounded (1 / 2) (1 / 2) (k - 1) k
  have hP126 : P 126 := ⟨by norm_num, four_lt_absAmenBounded_half_125_126⟩
  let k₀ : ℕ := Nat.find ⟨126, hP126⟩
  have hk₀_spec : P k₀ := Nat.find_spec ⟨126, hP126⟩
  have hk₀_min : ∀ k < k₀, ¬ P k := fun k hk ↦ Nat.find_min ⟨126, hP126⟩ hk
  have hk₀3 : 3 ≤ k₀ := hk₀_spec.1
  have hk₀_gt : (4 : ℝ) < absAmenBounded (1 / 2) (1 / 2) (k₀ - 1) k₀ := hk₀_spec.2
  let n₀ : ℕ := k₀ - 1
  have hn₀2 : 2 ≤ n₀ := by omega
  have hn₀k₀ : n₀ < k₀ := by omega
  have heq := h (p := 1 / 2) (q := 1 / 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
    n₀ k₀ hn₀2 hn₀k₀
  have hS_le : sSup (insert (absAmenBounded (1 / 2) (1 / 2) n₀ (k₀ - 1))
      {r : ℝ | ∃ T : WeightedRootedTrees k₀,
        (treeLeaves T.isTree (0 : Fin (k₀ + 1))).ncard = n₀ ∧
          r = amenConst (1 / 2) (weightedTreeDist (1 / 2) T.isTree T.weight)
            (insert (0 : Fin (k₀ + 1)) (treeLeaves T.isTree 0))}) ≤ 4 := by
    refine Real.sSup_le ?_ (by norm_num)
    rintro r (rfl | ⟨T, hTleaves, rfl⟩)
    · rw [absAmenBounded_def]
      refine Real.sSup_le ?_ (by norm_num)
      rintro r ⟨M, _, d, N, o, hdq, ho, _, hM, rfl⟩
      by_cases hN_univ : N = Set.univ
      · have hNc : (Nᶜ : Set M).ncard = 0 := by simp [hN_univ]
        have hle := (amenConst_le_rpow_of_finite (p := 1 / 2) (q := 1 / 2)
          (by norm_num) le_rfl hdq ho).2
        rw [hNc, Nat.cast_zero, zero_add, Real.one_rpow] at hle
        linarith
      · obtain ⟨z, hz⟩ : ∃ z, z ∉ N := by_contra fun hcon ↦
          hN_univ (Set.eq_univ_iff_forall.mpr fun x ↦ by_contra fun hx ↦ hcon ⟨x, hx⟩)
        have hzo : z ≠ o := fun hzo ↦ hz (hzo ▸ ho)
        have hssub : N \ {o} ⊂ ({o}ᶜ : Set M) :=
          ⟨fun _ hx ↦ hx.2, fun hsub ↦ hz (hsub hzo).1⟩
        have hlt : (N \ {o}).ncard < ({o}ᶜ : Set M).ncard :=
          Set.ncard_lt_ncard hssub (Set.toFinite _)
        have hMc : ({o}ᶜ : Set M).ncard ≤ k₀ - 1 := by
          rw [← Nat.card_coe_set_eq]; exact hM
        have hNs_le : (N \ {o}).ncard ≤ k₀ - 2 := by omega
        by_cases hk₀_eq3 : k₀ = 3
        · have hN2 : N.ncard ≤ 2 := by
            have h1 := Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)
            omega
          exact (amenConst_le_of_isPAmenableWith
            (isPAmenableWith_of_ncard_le_two hdq (Set.toFinite N) hN2)).trans (by norm_num)
        · have hk₀m_min : absAmenBounded (1 / 2) (1 / 2) ((k₀ - 1) - 1) (k₀ - 1) ≤ 4 := by
            have hnot := hk₀_min (k₀ - 1) (by omega)
            dsimp only [P] at hnot
            exact not_lt.mp fun hlt4 ↦ hnot ⟨by omega, hlt4⟩
          refine le_trans ?_ hk₀m_min
          rw [absAmenBounded_def]
          exact le_csSup (bddAbove_absAmenBounded_local (by norm_num) le_rfl ((k₀ - 1) - 1)
            (k₀ - 1)) ⟨M, inferInstance, d, N, o, hdq, ho,
              by rw [Nat.card_coe_set_eq]; omega, hM, rfl⟩
    · have _ : Nontrivial (Fin (k₀ + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
      have h0_not : (0 : Fin (k₀ + 1)) ∉ treeLeaves T.isTree 0 :=
        root_notMem_treeLeaves T.isTree 0
      let NT : Set (Fin (k₀ + 1)) := insert 0 (treeLeaves T.isTree 0)
      have hNT_card : NT.ncard = k₀ := by
        rw [Set.ncard_insert_of_notMem h0_not (Set.toFinite _), hTleaves]
        change (k₀ - 1) + 1 = k₀; omega
      have hNTc_card : (NTᶜ : Set (Fin (k₀ + 1))).ncard = 1 := by
        have hsum := Set.ncard_add_ncard_compl NT
        rw [Nat.card_fin, hNT_card] at hsum; omega
      have hle := (amenConst_le_rpow_of_finite (p := 1 / 2) (q := 1 / 2) (by norm_num) le_rfl
        (N := NT) (o := (0 : Fin (k₀ + 1))) (T.isPMetric (by norm_num) (by norm_num))
        (Set.mem_insert _ _)).2
      rw [hNTc_card, Nat.cast_one] at hle
      have h4 : ((1 : ℝ) + 1) ^ (1 / (1 / 2 : ℝ)) = 4 := by
        rw [show (1 : ℝ) + 1 = 2 by norm_num,
          show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith
  linarith

/-- Section 4 Question 1 (`OpenQuestion1 p q`): whether `absAmen p q n ≤ 2^(1/q)` for all
`n : ℕ`. -/
def OpenQuestion1 (p q : ℝ) : Prop := ∀ n : ℕ, absAmen p q n ≤ 2 ^ (1 / q)

theorem openQuestion1_def (p q : ℝ) :
    OpenQuestion1 p q = (∀ n : ℕ, absAmen p q n ≤ 2 ^ (1 / q)) := by rfl

theorem openQuestion1_iff {p q : ℝ} :
    OpenQuestion1 p q ↔ ∀ n : ℕ, absAmen p q n ≤ 2 ^ (1 / q) := by exact Iff.rfl

/-- Equivalence between `OpenQuestion1 p q` and `BddAbove (Set.range (absAmen p q))` together
with `(⨆ n, absAmen p q n) ≤ 2^(1/q)`. -/
theorem openQuestion1_iff_bddAbove_iSup (p q : ℝ) :
    OpenQuestion1 p q ↔
      BddAbove (Set.range (absAmen p q)) ∧ (⨆ n : ℕ, absAmen p q n) ≤ 2 ^ (1 / q) := by
  rw [openQuestion1_iff]
  refine ⟨fun h ↦ ⟨⟨2 ^ (1 / q), Set.forall_mem_range.mpr h⟩, ciSup_le h⟩,
    fun ⟨hbdd, hsup⟩ n ↦ (le_ciSup hbdd n).trans hsup⟩

/-- Negative answer to Section 4 Question 1 on the diagonal `q = p` (`p = q = 1/2`). -/
theorem not_openQuestion1_diag : ¬ OpenQuestion1 (1 / 2) (1 / 2) := by
  intro h
  have h100 := (openQuestion1_iff.mp h) 100
  have h4 : (2 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 4 := by
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  linarith [four_lt_absAmen_half_100]

/-- Negative answer to Section 4 Question 1 for metric spaces `q = 1` (`p = 1/2, q = 1`). -/
theorem not_openQuestion1_one : ¬ OpenQuestion1 (1 / 2) 1 := by
  intro h
  have h1600 := (openQuestion1_iff.mp h) 1600
  have h2 : (2 : ℝ) ^ (1 / (1 : ℝ)) = 2 := by norm_num
  linarith [two_lt_absAmen_half_one_1600]

end Refutations

end Papers.arxiv_2311_02920
