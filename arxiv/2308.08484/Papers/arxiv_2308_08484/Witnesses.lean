module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08484.NPComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses and Concrete Saddle-Swap Stability

Provides unconditional concrete witnesses on non-degenerate abstract merge trees, verifying joint
satisfiability of all main definitions and theorems in `Papers.arxiv_2308_08484`:

1. **Fig. 6 Horizontal Saddle Swap (`main.tex:1041-1237`)**: two explicit non-isomorphic 6-vertex
   (3-leaf) abstract merge trees `saddleTreeLeft ε` and `saddleTreeRight ε` whose inner saddle edge
   has persistence `ε > 0` while their three feature branches have distinct persistences `5, 7, 9`,
   satisfying `0 < editDist (saddleTreeLeft ε) (saddleTreeRight ε) ≤ 2 * ε`.
2. **Concrete `DeformationILP` Feasibility & Optimality**: explicit feasible binary ILP solution
   achieving `editDist` on the non-isomorphic saddle-swap pair.
3. **Concrete `NodeMergeTree` ↔ `EdgeMergeTree` Roundtrip**: exact weight roundtrip on the
   6-vertex tree `saddleTreeLeft 1`.
4. **Concrete Element-Gadget Distances (`main.tex:662-663`)**: `editDist G_0 G = 1` and
   `editDist G_0 G_1 = 2` on `m = 3` element gadgets.
5. **Concrete X3C Yes- and No-Instances (`main.tex:844-866`)**: non-trivial `k = 2, n = 3` X3C
   instances `x3cYesTriples`/`x3cYesList` (`editDist = 5`, `reduceX3C ∈ MergeTreeEditDecision`) and
   `x3cNoTriples`/`x3cNoList` (`5 < editDist`, `reduceX3C ∉ MergeTreeEditDecision`).
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree Cslib.Complexity

/-! ### Fig. 6 horizontal saddle-swap trees (`main.tex:1041-1237`) -/

/-- Underlying rooted tree of `saddleTreeLeft` on `Fin 6` (`0 = root`, `1 = y`, `2 = z`,
`3 = A`, `4 = B`, `5 = C`, with `A, B` attached to `z` and `C` attached to `y`). -/
def saddleTreeLeftRooted : RootedTree (Fin 6) where
  verts := Finset.univ
  root := 0
  root_mem := Finset.mem_univ _
  parent v := match v with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 2
    | 5 => 1
  parent_root := rfl
  parent_mem _ _ := Finset.mem_univ _
  reaches_root v _ := by
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩

/-- Underlying rooted tree of `saddleTreeRight` on `Fin 6` (`A` attached to `y`, `B, C` attached
to `z`). -/
def saddleTreeRightRooted : RootedTree (Fin 6) where
  verts := Finset.univ
  root := 0
  root_mem := Finset.mem_univ _
  parent v := match v with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 1
    | 4 => 2
    | 5 => 2
  parent_root := rfl
  parent_mem _ _ := Finset.mem_univ _
  reaches_root v _ := by
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨3, rfl⟩

private theorem saddleTreeLeftRooted_children (v : Fin 6) :
    saddleTreeLeftRooted.children v = match v with
      | 0 => {1}
      | 1 => {2, 5}
      | 2 => {3, 4}
      | 3 => ∅
      | 4 => ∅
      | 5 => ∅ := by
  fin_cases v <;> (ext c; rw [RootedTree.mem_children]; fin_cases c <;>
    simp [saddleTreeLeftRooted])

private theorem saddleTreeRightRooted_children (v : Fin 6) :
    saddleTreeRightRooted.children v = match v with
      | 0 => {1}
      | 1 => {2, 3}
      | 2 => {4, 5}
      | 3 => ∅
      | 4 => ∅
      | 5 => ∅ := by
  fin_cases v <;> (ext c; rw [RootedTree.mem_children]; fin_cases c <;>
    simp [saddleTreeRightRooted])

private theorem saddleTreeLeftRooted_deg (v : Fin 6) :
    saddleTreeLeftRooted.deg v = match v with
      | 0 => 1
      | 1 => 2
      | 2 => 2
      | 3 => 0
      | 4 => 0
      | 5 => 0 := by
  rw [RootedTree.deg_eq_card_children, saddleTreeLeftRooted_children]
  fin_cases v <;> decide

private theorem saddleTreeRightRooted_deg (v : Fin 6) :
    saddleTreeRightRooted.deg v = match v with
      | 0 => 1
      | 1 => 2
      | 2 => 2
      | 3 => 0
      | 4 => 0
      | 5 => 0 := by
  rw [RootedTree.deg_eq_card_children, saddleTreeRightRooted_children]
  fin_cases v <;> decide

/-- Left 6-vertex merge tree in Fig. 6 (`main.tex:1041-1135`) with inner saddle persistence `ε > 0`
and distinct leaf feature persistences `5, 7, 9`. -/
def saddleTreeLeft (ε : ℝ) (hε : 0 < ε) : EdgeMergeTree (Fin 6) where
  toRootedTree := saddleTreeLeftRooted
  root_deg := Or.inr (saddleTreeLeftRooted_deg 0)
  inner_deg v _ hne := by
    rw [saddleTreeLeftRooted_deg]
    fin_cases v <;> first | exact absurd rfl hne | decide
  weight v := match v with
    | 0 => 0
    | 1 => 4
    | 2 => ε
    | 3 => 5
    | 4 => 7
    | 5 => 9
  weight_pos v _ hne := by
    fin_cases v
    · exact absurd rfl hne
    · norm_num
    · exact hε
    · norm_num
    · norm_num
    · norm_num

/-- Right 6-vertex merge tree in Fig. 6 (`main.tex:1041-1135`) after swapping the saddle `z` so
that feature `B` moves horizontally from `A`'s subtree to `C`'s subtree. -/
def saddleTreeRight (ε : ℝ) (hε : 0 < ε) : EdgeMergeTree (Fin 6) where
  toRootedTree := saddleTreeRightRooted
  root_deg := Or.inr (saddleTreeRightRooted_deg 0)
  inner_deg v _ hne := by
    rw [saddleTreeRightRooted_deg]
    fin_cases v <;> first | exact absurd rfl hne | decide
  weight v := match v with
    | 0 => 0
    | 1 => 4
    | 2 => ε
    | 3 => 5
    | 4 => 7
    | 5 => 9
  weight_pos v _ hne := by
    fin_cases v
    · exact absurd rfl hne
    · norm_num
    · exact hε
    · norm_num
    · norm_num
    · norm_num

/-- `saddleTreeLeft ε` and `saddleTreeRight ε` are never edge-labeled isomorphic. -/
theorem saddleTreeLeft_not_iso_right (ε : ℝ) (hε : 0 < ε) :
    ¬ Nonempty (EdgeMergeTree.Iso (saddleTreeLeft ε hε) (saddleTreeRight ε hε)) := by
  rintro ⟨e⟩
  have he0 : e.toFun 0 = 0 := e.map_root
  have hmem : ∀ v : Fin 6, v ∈ (saddleTreeLeft ε hε).verts := fun _ ↦ Finset.mem_univ _
  have he1 : e.toFun 1 = 1 := by
    have hpar := e.map_parent 1 (hmem 1)
    have hne0 : e.toFun 1 ≠ 0 := fun h ↦ by
      have := e.injOn (hmem 1) (hmem 0) (h.trans he0.symm)
      exact absurd this (by decide)
    have hp0 : saddleTreeRightRooted.parent (e.toFun 1) = 0 := by
      change (saddleTreeRight ε hε).parent (e.toFun 1) = 0
      rw [← hpar]; exact he0
    generalize hx : e.toFun 1 = x at hne0 hp0
    fin_cases x <;> simp [saddleTreeRightRooted] at hne0 hp0 ⊢
  have h5_ch : e.toFun 5 ∈ (saddleTreeRight ε hε).children 1 := by
    have hpar := e.map_parent 5 (hmem 5)
    have hne0 : e.toFun 5 ≠ 0 := fun h ↦ by
      have := e.injOn (hmem 5) (hmem 0) (h.trans he0.symm)
      exact absurd this (by decide)
    rw [RootedTree.mem_children]
    exact ⟨Finset.mem_univ _, hne0, by rw [← hpar]; exact he1⟩
  have h5_leaf_L : (saddleTreeLeft ε hε).IsLeaf 5 :=
    ⟨Finset.mem_univ _, by change (5 : Fin 6) ≠ 0; decide, saddleTreeLeftRooted_deg 5⟩
  have h5_leaf : (saddleTreeRight ε hε).IsLeaf (e.toFun 5) :=
    (e.map_isLeaf_iff (hmem 5)).mpr h5_leaf_L
  have he5 : e.toFun 5 = 3 := by
    have hpar1 : saddleTreeRightRooted.parent (e.toFun 5) = 1 :=
      (RootedTree.mem_children.mp h5_ch).2.2
    have hdeg0 : saddleTreeRightRooted.deg (e.toFun 5) = 0 := h5_leaf.2.2
    rw [saddleTreeRightRooted_deg] at hdeg0
    generalize hx : e.toFun 5 = x at hpar1 hdeg0
    fin_cases x <;> simp [saddleTreeRightRooted] at hpar1 hdeg0 ⊢
  have h5ne : (5 : Fin 6) ≠ (saddleTreeLeft ε hε).root := by
    change (5 : Fin 6) ≠ 0; decide
  have hw := e.map_weight 5 (hmem 5) h5ne
  rw [he5] at hw
  have h59 : (5 : ℝ) = 9 := hw
  norm_num at h59

/-- **Fig. 6 Horizontal Saddle-Swap Bound (`main.tex:1041-1237`)**: contracting the inner saddle
edge `z` (cost `ε`) and reinserting it with swapped children (cost `ε`) transforms
`saddleTreeLeft ε` into `saddleTreeRight ε`, yielding `0 < δ_E ≤ 2ε` independent of the feature
persistences `5, 7, 9`. -/
theorem witness_saddle_swap_bound (ε : ℝ) (hε : 0 < ε) :
    0 < editDist (saddleTreeLeft ε hε) (saddleTreeRight ε hε) ∧
    editDist (saddleTreeLeft ε hε) (saddleTreeRight ε hε) ≤ 2 * ε := by
  let TL := saddleTreeLeft ε hε
  let TR := saddleTreeRight ε hε
  have hpos : 0 < editDist TL TR := by
    have hnn := editDist_nonneg TL TR
    have hne : editDist TL TR ≠ 0 := fun h ↦
      saddleTreeLeft_not_iso_right ε hε ((editDist_eq_zero_iff_iso TL TR).mp h)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hcanL : TL.CanContract 2 :=
    ⟨Finset.mem_univ _, by change (2 : Fin 6) ≠ 0; decide,
      fun h ↦ absurd (show (1 : Fin 6) = 0 from h) (by decide)⟩
  have hcanR : TR.CanContract 2 :=
    ⟨Finset.mem_univ _, by change (2 : Fin 6) ≠ 0; decide,
      fun h ↦ absurd (show (1 : Fin 6) = 0 from h) (by decide)⟩
  have hnprL : ¬ TL.IsPrunedByContract 2 := fun h ↦ by
    have hd : saddleTreeLeftRooted.deg 2 = 0 := h.1.2.2
    rw [saddleTreeLeftRooted_deg] at hd; exact absurd hd (by decide)
  have hnprR : ¬ TR.IsPrunedByContract 2 := fun h ↦ by
    have hd : saddleTreeRightRooted.deg 2 = 0 := h.1.2.2
    rw [saddleTreeRightRooted_deg] at hd; exact absurd hd (by decide)
  have hiso : EdgeMergeTree.Iso (TL.contract 2 hcanL) (TR.contract 2 hcanR) :=
    { toFun := id
      invFun := id
      map_mem := fun v hv ↦ by
        rw [EdgeMergeTree.contract_verts] at hv
        rw [EdgeMergeTree.contract_verts]
        simp only [hnprL, hnprR, ↓reduceIte] at hv ⊢
        exact hv
      inv_mem := fun v hv ↦ by
        rw [EdgeMergeTree.contract_verts] at hv
        rw [EdgeMergeTree.contract_verts]
        simp only [hnprL, hnprR, ↓reduceIte] at hv ⊢
        exact hv
      left_inv := fun _ _ ↦ rfl
      right_inv := fun _ _ ↦ rfl
      map_root := by
        simp [EdgeMergeTree.contract_root, TL, TR, saddleTreeLeft, saddleTreeRight,
          saddleTreeLeftRooted, saddleTreeRightRooted]
      map_parent := fun v hv ↦ by
        rw [EdgeMergeTree.contract_verts] at hv
        simp only [hnprL, ↓reduceIte, Finset.mem_erase] at hv
        dsimp only [id_eq]
        rw [EdgeMergeTree.contract_parent TL 2 hcanL v, EdgeMergeTree.contract_parent TR 2 hcanR v]
        simp only [hnprL, hnprR, ↓reduceIte]
        fin_cases v
        · rfl
        · rfl
        · exact absurd rfl hv.1
        · rfl
        · rfl
        · rfl
      map_weight := fun v hv _ ↦ by
        rw [EdgeMergeTree.contract_verts] at hv
        simp only [hnprL, ↓reduceIte, Finset.mem_erase] at hv
        dsimp only [id_eq]
        rw [EdgeMergeTree.contract_weight TL 2 hcanL v, EdgeMergeTree.contract_weight TR 2 hcanR v]
        simp only [hnprL, hnprR, ↓reduceIte]
        fin_cases v
        · rfl
        · rfl
        · exact absurd rfl hv.1
        · rfl
        · rfl
        · rfl }
  have hle : editDist TL TR ≤ 2 * ε := by
    have h1 : editDist TL (TL.contract 2 hcanL) ≤ ε :=
      editDist_le_of_editReach (EditReach.single (EditStep.contract TL 2 hcanL))
    have h2 : editDist TR (TR.contract 2 hcanR) ≤ ε :=
      editDist_le_of_editReach (EditReach.single (EditStep.contract TR 2 hcanR))
    have h3 : editDist (TL.contract 2 hcanL) (TR.contract 2 hcanR) = 0 :=
      editDist_eq_zero_of_iso hiso
    have htri1 := editDist_triangle TL (TL.contract 2 hcanL) (TR.contract 2 hcanR)
    have htri2 := editDist_triangle TL (TR.contract 2 hcanR) TR
    rw [editDist_symm (TR.contract 2 hcanR) TR] at htri2
    linarith
  exact ⟨hpos, hle⟩

/-! ### Concrete `DeformationILP` witness on the saddle-swap pair -/

/-- Joint non-vacuity witness for `DeformationILP` and `editDist_eq_sInf_ilpObjective`: on the
non-isomorphic 6-vertex saddle-swap pair with `ε = 1`, there exists an optimal feasible binary
ILP solution whose objective equals `editDist` and satisfies `0 < S.objective ≤ 2`. -/
theorem witness_ilp_optimal_saddle_swap :
    ∃ S : DeformationILP (saddleTreeLeft 1 zero_lt_one) (saddleTreeRight 1 zero_lt_one),
      S.objective = editDist (saddleTreeLeft 1 zero_lt_one) (saddleTreeRight 1 zero_lt_one) ∧
      0 < S.objective ∧ S.objective ≤ 2 := by
  obtain ⟨M, hM⟩ := exists_min_deformationMapping_editDist
    (saddleTreeLeft 1 zero_lt_one) (saddleTreeRight 1 zero_lt_one)
  have ⟨hpos, hle⟩ := witness_saddle_swap_bound 1 zero_lt_one
  refine ⟨DeformationILP.ofMapping M, ?_, ?_, ?_⟩
  · rw [DeformationILP.objective_ofMapping, hM]
  · rw [DeformationILP.objective_ofMapping, hM]; exact hpos
  · rw [DeformationILP.objective_ofMapping, hM]; linarith

/-! ### Concrete `NodeMergeTree` ↔ `EdgeMergeTree` witness -/

/-- Roundtrip witness for `EdgeMergeTree.toNodeMergeTree` and `NodeMergeTree.toEdgeMergeTree` on
the 6-vertex merge tree `saddleTreeLeft 1`. -/
theorem witness_node_edge_roundtrip :
    let T := saddleTreeLeft 1 zero_lt_one
    ∀ c ∈ T.verts, c ≠ T.root →
      (T.toNodeMergeTree (by decide) 0).toEdgeMergeTree.weight c = T.weight c :=
  fun _ hc hne ↦
    EdgeMergeTree.toNodeMergeTree_toEdgeMergeTree (saddleTreeLeft 1 zero_lt_one) (by decide) 0
      hc hne

/-! ### Concrete element-gadget distance witnesses (`main.tex:662-663`) -/

/-- Concrete `m = 3` element-gadget distance witnesses: `δ_E(G_0, G) = 1` and
`δ_E(G_0, G_1) = 2`. -/
theorem witness_elemGadget_distances :
    editDist (elemGadget 3 (by omega) ⟨0, by omega⟩) (baseElemGadget 3 (by omega)) = 1 ∧
    editDist (elemGadget 3 (by omega) ⟨0, by omega⟩)
      (elemGadget 3 (by omega) ⟨1, by omega⟩) = 2 :=
  ⟨editDist_elemGadget_baseElemGadget 3 (by omega) ⟨0, by omega⟩,
    editDist_elemGadget_elemGadget 3 (by omega) (by decide)⟩

/-! ### Concrete non-trivial `k = 2, n = 3` X3C yes- and no-instance witnesses -/

/-- Indexed `k = 2, n = 3` X3C yes-instance `S_0 = {0,1,2}`, `S_1 = {3,4,5}`, `S_2 = {0,3,4}`. -/
def x3cYesTriples : Fin 3 → Fin 3 → Fin (3 * 2)
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 5
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 4

/-- Indexed `k = 2, n = 3` X3C no-instance `S_0 = {0,1,2}`, `S_1 = {0,3,4}`, `S_2 = {1,3,5}`. -/
def x3cNoTriples : Fin 3 → Fin 3 → Fin (3 * 2)
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 4
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 5

/-- Concrete list-encoded `k = 2, n = 3` X3C yes-instance. -/
@[expose] def x3cYesList : List (List ℕ) := [[0, 1, 2], [3, 4, 5], [0, 3, 4]]

/-- Concrete list-encoded `k = 2, n = 3` X3C no-instance. -/
@[expose] def x3cNoList : List (List ℕ) := [[0, 1, 2], [0, 3, 4], [1, 3, 5]]

/-- Concrete `k = 2, n = 3` yes-instance witness: `HasExactCover`, exact distance
`δ_E(T₁, T₂) = 3·3 - 2·2 = 5`, and `reduceX3C x3cYesList ∈ MergeTreeEditDecision`. -/
theorem witness_x3c_yes :
    HasExactCover x3cYesTriples ∧
    editDist (redTree1 2 3 (by omega) (by omega) x3cYesTriples) (redTree2 2 3 (by omega)) = 5 ∧
    reduceX3C x3cYesList ∈ MergeTreeEditDecision := by
  have hcov : HasExactCover x3cYesTriples := by
    refine ⟨{0, 1}, by decide, fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨(0, 0), ⟨by decide, rfl⟩, ?_⟩
      rintro ⟨j, s⟩ ⟨hj, hs⟩; fin_cases j <;> fin_cases s <;> simp_all [x3cYesTriples]
    · refine ⟨(0, 1), ⟨by decide, rfl⟩, ?_⟩
      rintro ⟨j, s⟩ ⟨hj, hs⟩; fin_cases j <;> fin_cases s <;> simp_all [x3cYesTriples]
    · refine ⟨(0, 2), ⟨by decide, rfl⟩, ?_⟩
      rintro ⟨j, s⟩ ⟨hj, hs⟩; fin_cases j <;> fin_cases s <;> simp_all [x3cYesTriples]
    · refine ⟨(1, 0), ⟨by decide, rfl⟩, ?_⟩
      rintro ⟨j, s⟩ ⟨hj, hs⟩; fin_cases j <;> fin_cases s <;> simp_all [x3cYesTriples]
    · refine ⟨(1, 1), ⟨by decide, rfl⟩, ?_⟩
      rintro ⟨j, s⟩ ⟨hj, hs⟩; fin_cases j <;> fin_cases s <;> simp_all [x3cYesTriples]
    · refine ⟨(1, 2), ⟨by decide, rfl⟩, ?_⟩
      rintro ⟨j, s⟩ ⟨hj, hs⟩; fin_cases j <;> fin_cases s <;> simp_all [x3cYesTriples]
  have hdist : editDist (redTree1 2 3 (by omega) (by omega) x3cYesTriples)
      (redTree2 2 3 (by omega)) = 5 := by
    have h := editDist_redTree_eq_of_hasExactCover (k := 2) (n := 3) (by omega) (by omega)
      (by omega) hcov
    norm_num at h
    exact h
  have hmem : reduceX3C x3cYesList ∈ MergeTreeEditDecision := by
    rw [reduceX3C_mem_iff]
    refine ⟨?_, {[0, 1, 2], [3, 4, 5]}, ?_, ?_⟩
    · intro S hS; simp only [x3cYesList, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl <;> decide
    · intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> decide
    · intro u hu
      have hflat : x3cYesList.flatten = [0, 1, 2, 3, 4, 5, 0, 3, 4] := rfl
      rw [hflat] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hcov, hdist, hmem⟩

/-- Concrete `k = 2, n = 3` no-instance witness: `¬ HasExactCover`, strict gap
`5 < δ_E(T₁, T₂)`, and `reduceX3C x3cNoList ∉ MergeTreeEditDecision`. -/
theorem witness_x3c_no :
    ¬ HasExactCover x3cNoTriples ∧
    5 < editDist (redTree1 2 3 (by omega) (by omega) x3cNoTriples) (redTree2 2 3 (by omega)) ∧
    reduceX3C x3cNoList ∉ MergeTreeEditDecision := by
  have hncov : ¬ HasExactCover x3cNoTriples := by
    rintro ⟨I, hIcard, hcov⟩
    obtain ⟨⟨j2, s2⟩, ⟨hj2, hval2⟩, _⟩ := hcov 2
    obtain ⟨⟨j4, s4⟩, ⟨hj4, hval4⟩, _⟩ := hcov 4
    obtain ⟨⟨j5, s5⟩, ⟨hj5, hval5⟩, _⟩ := hcov 5
    have h0 : (0 : Fin 3) ∈ I := by
      have : j2 = 0 := by
        fin_cases j2 <;> fin_cases s2 <;>
          first | rfl | exact absurd hval2 (by decide)
      rwa [← this]
    have h1 : (1 : Fin 3) ∈ I := by
      have : j4 = 1 := by
        fin_cases j4 <;> fin_cases s4 <;>
          first | rfl | exact absurd hval4 (by decide)
      rwa [← this]
    have h2 : (2 : Fin 3) ∈ I := by
      have : j5 = 2 := by
        fin_cases j5 <;> fin_cases s5 <;>
          first | rfl | exact absurd hval5 (by decide)
      rwa [← this]
    have huniv : I = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]; fin_cases x <;> assumption
    rw [huniv] at hIcard
    exact absurd hIcard (by decide)
  have hgt : 5 < editDist (redTree1 2 3 (by omega) (by omega) x3cNoTriples)
      (redTree2 2 3 (by omega)) := by
    have h := editDist_redTree_gt_of_not_hasExactCover (k := 2) (n := 3) (by omega) (by omega)
      (by omega) hncov
    norm_num at h
    exact h
  have hnmem : reduceX3C x3cNoList ∉ MergeTreeEditDecision := by
    rw [reduceX3C_mem_iff]
    rintro ⟨_, D, hDsub, hDcov⟩
    have h2 : [0, 1, 2] ∈ D := by
      have hc := hDcov 2 (by decide)
      obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (2 ∈ ·)).card)
      rw [Finset.mem_filter] at hS
      have hSin := hDsub S hS.1
      simp only [x3cNoList, List.mem_cons, List.not_mem_nil, or_false] at hSin
      rcases hSin with rfl | rfl | rfl
      · exact hS.1
      · exact absurd hS.2 (by decide)
      · exact absurd hS.2 (by decide)
    have h4 : [0, 3, 4] ∈ D := by
      have hc := hDcov 4 (by decide)
      obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (4 ∈ ·)).card)
      rw [Finset.mem_filter] at hS
      have hSin := hDsub S hS.1
      simp only [x3cNoList, List.mem_cons, List.not_mem_nil, or_false] at hSin
      rcases hSin with rfl | rfl | rfl
      · exact absurd hS.2 (by decide)
      · exact hS.1
      · exact absurd hS.2 (by decide)
    have hc0 := hDcov 0 (by decide)
    have hge2 : 2 ≤ (D.filter (0 ∈ ·)).card := by
      have hsub : ({[0, 1, 2], [0, 3, 4]} : Finset (List ℕ)) ⊆ D.filter (0 ∈ ·) := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rw [Finset.mem_filter]
        rcases hS with rfl | rfl
        · exact ⟨h2, by decide⟩
        · exact ⟨h4, by decide⟩
      have hcard := Finset.card_le_card hsub
      have hpair : ({[0, 1, 2], [0, 3, 4]} : Finset (List ℕ)).card = 2 := by decide
      omega
    omega
  exact ⟨hncov, hgt, hnmem⟩

end Papers.arxiv_2308_08484
