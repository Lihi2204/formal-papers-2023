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

public import Papers.arxiv_2308_08484.ILP
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 X3C Reduction Gadgets and Merge Trees

Formalizes the element gadgets `G` and `G_i`, set gadgets `H` and `H_j`, and reduction trees
`T₁` and `T₂` from Section 3 of Wetzels, Anders, and Garth (`arXiv:2308.08484`,
`main.tex:658-854`, Figures 2–4), together with their exact total persistences, children/leaf/depth
API, and exact pairwise element-gadget distances.

## Main definitions

* `ElemGadgetVert`, `baseElemGadget`, `elemGadget`: the standalone base gadget `G` and element
  gadgets `G_i` (`main.tex:659-661`, Fig. 2).
* `HasExactCover`: exact 3-cover predicate on indexed triples `S : Fin n → Fin 3 → Fin (3 * k)`.
* `RedVert`, `redTree1`, `redTree2`: the two reduction merge trees `T₁` and `T₂` encoding an X3C
  instance (`main.tex:838-845`, Figs. 3–4).

## Main results

* `editDist_elemGadget_baseElemGadget`: `editDist G_i G = 1` (`main.tex:662`).
* `editDist_elemGadget_elemGadget`: `editDist G_i G_j = 2` for `i ≠ j` (`main.tex:663`).
* `totalPersistence_redTree1`, `totalPersistence_redTree2`, and
  `totalPersistence_redTree1_sub_redTree2`: exact total persistence formulas
  `‖T₁‖ - ‖T₂‖ = 3n - 2k` (`main.tex:848-854`).
-/

public section

namespace Papers.arxiv_2308_08484

/-! ### Arithmetic helpers -/

/-- `∑ t : Fin m, 2 * (t + 1) = m * (m + 1)`. -/
theorem sum_two_mul_succ (m : ℕ) :
    (∑ t : Fin m, (2 * (t.1 + 1) : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- Splitting edge `i` in half preserves the sum of the `m` base edge lengths:
`(i + 1) + ∑ t, (if t = i then i + 1 else 2 * (t + 1)) = m * (m + 1)`. -/
theorem sum_split_elemWeights (m : ℕ) (i : Fin m) :
    ((i.1 + 1 : ℕ) : ℝ) +
      (∑ t : Fin m, if t = i then ((i.1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ)) =
      (m : ℝ) * ((m : ℝ) + 1) := by
  have hadd : (∑ t : Fin m,
        if t = i then ((i.1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ)) +
      ((i.1 + 1 : ℕ) : ℝ) = ∑ t : Fin m, (2 * (t.1 + 1) : ℝ) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun t : Fin m ↦ (2 * (t.1 + 1) : ℝ))
        (Finset.mem_univ i)]
    have hcongr : ∑ t ∈ Finset.univ.erase i,
          (if t = i then ((i.1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ)) =
        ∑ t ∈ Finset.univ.erase i, (2 * (t.1 + 1) : ℝ) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [(Finset.mem_erase.mp ht).1, ↓reduceIte]
    rw [hcongr]
    simp only [↓reduceIte]
    push_cast
    ring
  rw [sum_two_mul_succ] at hadd
  linarith

/-! ### Standalone element gadgets `G` and `G_i` (`main.tex:659-663`, Fig. 2) -/

/-- Vertex type for the standalone element gadgets `G` and `G_i` over a universe of size `m`. -/
inductive ElemGadgetVert (m : ℕ) where
  /-- Artificial root `pr` (degree 1) above the gadget root. -/
  | topRoot : ElemGadgetVert m
  /-- Root `r` of the gadget (degree `m`). -/
  | gadgetRoot : ElemGadgetVert m
  /-- Main leaf `a_{t+1}` for `t ∈ Fin m`. -/
  | leaf (t : Fin m) : ElemGadgetVert m
  /-- Split internal vertex `b_i` subdividing edge `e_i` (present only in `G_i`). -/
  | splitNode : ElemGadgetVert m
  /-- Unit-weight splitting leaf `c_i` attached to `b_i` (present only in `G_i`). -/
  | splitLeaf : ElemGadgetVert m
  deriving DecidableEq

/-- Underlying rooted tree of `baseElemGadget m`. -/
def baseElemGadgetRooted (m : ℕ) : RootedTree (ElemGadgetVert m) where
  verts := {ElemGadgetVert.topRoot, ElemGadgetVert.gadgetRoot} ∪
    Finset.univ.image ElemGadgetVert.leaf
  root := ElemGadgetVert.topRoot
  root_mem := by simp
  parent v := match v with
    | ElemGadgetVert.topRoot => ElemGadgetVert.topRoot
    | ElemGadgetVert.gadgetRoot => ElemGadgetVert.topRoot
    | ElemGadgetVert.leaf _ => ElemGadgetVert.gadgetRoot
    | ElemGadgetVert.splitNode => ElemGadgetVert.topRoot
    | ElemGadgetVert.splitLeaf => ElemGadgetVert.topRoot
  parent_root := rfl
  parent_mem v hv := by cases v <;> simp at hv ⊢
  reaches_root v hv := by
    cases v with
    | topRoot => exact ⟨0, rfl⟩
    | gadgetRoot => exact ⟨1, rfl⟩
    | leaf _ => exact ⟨2, rfl⟩
    | splitNode => simp at hv
    | splitLeaf => simp at hv

/-- Base element gadget `G` (`main.tex:660`, Fig. 2 left): root edge of weight `1` above `r`,
which has `m` leaf children with edge weights `2, 4, …, 2m`. -/
def baseElemGadget (m : ℕ) (hm : 2 ≤ m) : EdgeMergeTree (ElemGadgetVert m) where
  toRootedTree := baseElemGadgetRooted m
  root_deg := by
    right
    rw [RootedTree.deg_eq_card_children]
    have hch : (baseElemGadgetRooted m).children ElemGadgetVert.topRoot =
        {ElemGadgetVert.gadgetRoot} := by
      ext w; rw [RootedTree.mem_children]
      cases w <;> simp [baseElemGadgetRooted]
    change ((baseElemGadgetRooted m).children ElemGadgetVert.topRoot).card = 1
    rw [hch, Finset.card_singleton]
  inner_deg v hv hvr := by
    rw [RootedTree.deg_eq_card_children]
    cases v with
    | topRoot => exact absurd rfl hvr
    | gadgetRoot =>
      have hch : (baseElemGadgetRooted m).children ElemGadgetVert.gadgetRoot =
          Finset.univ.image ElemGadgetVert.leaf := by
        ext w; rw [RootedTree.mem_children]
        cases w <;> simp [baseElemGadgetRooted]
      rw [hch, Finset.card_image_of_injective _ (fun _ _ h ↦ ElemGadgetVert.leaf.inj h),
        Finset.card_univ, Fintype.card_fin]
      omega
    | leaf t =>
      have hch : (baseElemGadgetRooted m).children (ElemGadgetVert.leaf t) = ∅ := by
        ext w; rw [RootedTree.mem_children]
        cases w <;> simp [baseElemGadgetRooted]
      rw [hch, Finset.card_empty]; omega
    | splitNode => simp [baseElemGadgetRooted] at hv
    | splitLeaf => simp [baseElemGadgetRooted] at hv
  weight v := match v with
    | ElemGadgetVert.topRoot => 0
    | ElemGadgetVert.gadgetRoot => 1
    | ElemGadgetVert.leaf t => (2 * (t.1 + 1) : ℝ)
    | ElemGadgetVert.splitNode => 0
    | ElemGadgetVert.splitLeaf => 0
  weight_pos v hv hvr := by
    cases v with
    | topRoot => exact absurd rfl hvr
    | gadgetRoot => norm_num
    | leaf t => positivity
    | splitNode => simp [baseElemGadgetRooted] at hv
    | splitLeaf => simp [baseElemGadgetRooted] at hv

/-- Underlying rooted tree of `elemGadget m i`. -/
def elemGadgetRooted (m : ℕ) (i : Fin m) : RootedTree (ElemGadgetVert m) where
  verts := {ElemGadgetVert.topRoot, ElemGadgetVert.gadgetRoot,
    ElemGadgetVert.splitNode, ElemGadgetVert.splitLeaf} ∪ Finset.univ.image ElemGadgetVert.leaf
  root := ElemGadgetVert.topRoot
  root_mem := by simp
  parent v := match v with
    | ElemGadgetVert.topRoot => ElemGadgetVert.topRoot
    | ElemGadgetVert.gadgetRoot => ElemGadgetVert.topRoot
    | ElemGadgetVert.splitNode => ElemGadgetVert.gadgetRoot
    | ElemGadgetVert.splitLeaf => ElemGadgetVert.splitNode
    | ElemGadgetVert.leaf t =>
        if t = i then ElemGadgetVert.splitNode else ElemGadgetVert.gadgetRoot
  parent_root := rfl
  parent_mem v hv := by
    cases v with
    | leaf t => by_cases ht : t = i <;> simp [ht]
    | _ => simp at hv ⊢
  reaches_root v _ := by
    cases v with
    | topRoot => exact ⟨0, rfl⟩
    | gadgetRoot => exact ⟨1, rfl⟩
    | splitNode => exact ⟨2, rfl⟩
    | splitLeaf => exact ⟨3, rfl⟩
    | leaf t =>
      by_cases ht : t = i
      · exact ⟨3, by simp [ht]⟩
      · exact ⟨2, by simp [ht]⟩

/-- Element gadget `G_i` (`main.tex:660-661`, Fig. 2 right): derived from `G` by subdividing
edge `e_i` of length `2(i+1)` into two edges of length `i+1` at `splitNode`, and attaching a
unit-length leaf `splitLeaf` to `splitNode`. -/
def elemGadget (m : ℕ) (hm : 2 ≤ m) (i : Fin m) : EdgeMergeTree (ElemGadgetVert m) where
  toRootedTree := elemGadgetRooted m i
  root_deg := by
    right
    rw [RootedTree.deg_eq_card_children]
    have hch : (elemGadgetRooted m i).children ElemGadgetVert.topRoot =
        {ElemGadgetVert.gadgetRoot} := by
      ext w; rw [RootedTree.mem_children]
      cases w with
      | leaf t => by_cases ht : t = i <;> simp [elemGadgetRooted, ht]
      | _ => simp [elemGadgetRooted]
    change ((elemGadgetRooted m i).children ElemGadgetVert.topRoot).card = 1
    rw [hch, Finset.card_singleton]
  inner_deg v _ hvr := by
    rw [RootedTree.deg_eq_card_children]
    cases v with
    | topRoot => exact absurd rfl hvr
    | gadgetRoot =>
      have hch : (elemGadgetRooted m i).children ElemGadgetVert.gadgetRoot =
          insert ElemGadgetVert.splitNode ((Finset.univ.erase i).image ElemGadgetVert.leaf) := by
        ext w; rw [RootedTree.mem_children]
        cases w with
        | leaf t => by_cases ht : t = i <;> simp [elemGadgetRooted, ht]
        | _ => simp [elemGadgetRooted]
      rw [hch, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ ElemGadgetVert.leaf.inj h),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    | splitNode =>
      have hch : (elemGadgetRooted m i).children ElemGadgetVert.splitNode =
          {ElemGadgetVert.splitLeaf, ElemGadgetVert.leaf i} := by
        ext w; rw [RootedTree.mem_children]
        cases w with
        | leaf t => by_cases ht : t = i <;> simp [elemGadgetRooted, ht]
        | _ => simp [elemGadgetRooted]
      rw [hch, Finset.card_pair (by simp)]; omega
    | splitLeaf =>
      have hch : (elemGadgetRooted m i).children ElemGadgetVert.splitLeaf = ∅ := by
        ext w; rw [RootedTree.mem_children]
        cases w with
        | leaf t => by_cases ht : t = i <;> simp [elemGadgetRooted, ht]
        | _ => simp [elemGadgetRooted]
      rw [hch, Finset.card_empty]; omega
    | leaf t =>
      have hch : (elemGadgetRooted m i).children (ElemGadgetVert.leaf t) = ∅ := by
        ext w; rw [RootedTree.mem_children]
        cases w with
        | leaf t' => by_cases ht' : t' = i <;> simp [elemGadgetRooted, ht']
        | _ => simp [elemGadgetRooted]
      rw [hch, Finset.card_empty]; omega
  weight v := match v with
    | ElemGadgetVert.topRoot => 0
    | ElemGadgetVert.gadgetRoot => 1
    | ElemGadgetVert.splitNode => ((i.1 + 1 : ℕ) : ℝ)
    | ElemGadgetVert.splitLeaf => 1
    | ElemGadgetVert.leaf t =>
        if t = i then ((i.1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ)
  weight_pos v _ hvr := by
    cases v with
    | topRoot => exact absurd rfl hvr
    | gadgetRoot => norm_num
    | splitNode => positivity
    | splitLeaf => norm_num
    | leaf t => by_cases ht : t = i <;> simp only [ht, ↓reduceIte] <;> positivity

/-- Total persistence of `baseElemGadget m hm` is `1 + m(m + 1)`. -/
theorem totalPersistence_baseElemGadget (m : ℕ) (hm : 2 ≤ m) :
    (baseElemGadget m hm).totalPersistence = 1 + (m : ℝ) * ((m : ℝ) + 1) := by
  rw [EdgeMergeTree.totalPersistence_eq_sum]
  have her : (baseElemGadget m hm).verts.erase (baseElemGadget m hm).root =
      insert ElemGadgetVert.gadgetRoot (Finset.univ.image ElemGadgetVert.leaf) := by
    ext v; cases v <;> simp [baseElemGadget, baseElemGadgetRooted]
  rw [her, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ ElemGadgetVert.leaf.inj h)]
  change (1 : ℝ) + ∑ t : Fin m, (2 * (t.1 + 1) : ℝ) = 1 + (m : ℝ) * ((m : ℝ) + 1)
  rw [sum_two_mul_succ]

/-- Total persistence of `elemGadget m hm i` is `2 + m(m + 1)`. -/
theorem totalPersistence_elemGadget (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    (elemGadget m hm i).totalPersistence = 2 + (m : ℝ) * ((m : ℝ) + 1) := by
  rw [EdgeMergeTree.totalPersistence_eq_sum]
  have her : (elemGadget m hm i).verts.erase (elemGadget m hm i).root =
      insert ElemGadgetVert.gadgetRoot (insert ElemGadgetVert.splitLeaf
        (insert ElemGadgetVert.splitNode (Finset.univ.image ElemGadgetVert.leaf))) := by
    ext v; cases v <;> simp [elemGadget, elemGadgetRooted]
  rw [her, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ ElemGadgetVert.leaf.inj h)]
  change (1 : ℝ) + ((1 : ℝ) + (((i.1 + 1 : ℕ) : ℝ) +
    ∑ t : Fin m, if t = i then ((i.1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ))) =
    2 + (m : ℝ) * ((m : ℝ) + 1)
  rw [sum_split_elemWeights]
  ring

/-- **Element Gadget Distance to Base (`main.tex:662`)**: `editDist G_i G = 1`. -/
theorem editDist_elemGadget_baseElemGadget (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    editDist (elemGadget m hm i) (baseElemGadget m hm) = 1 := by
  have hge : 1 ≤ editDist (elemGadget m hm i) (baseElemGadget m hm) := by
    have h := abs_totalPersistence_sub_le_editDist (elemGadget m hm i) (baseElemGadget m hm)
    rw [totalPersistence_elemGadget, totalPersistence_baseElemGadget] at h
    have h1 : |(2 + (m : ℝ) * ((m : ℝ) + 1)) - (1 + (m : ℝ) * ((m : ℝ) + 1))| = 1 := by
      have : (2 + (m : ℝ) * ((m : ℝ) + 1)) - (1 + (m : ℝ) * ((m : ℝ) + 1)) = 1 := by ring
      rw [this, abs_one]
    linarith
  have hle : editDist (elemGadget m hm i) (baseElemGadget m hm) ≤ 1 := by
    let T := elemGadget m hm i
    let G := baseElemGadget m hm
    have hleaf : T.IsLeaf ElemGadgetVert.splitLeaf := by
      refine ⟨by simp [T, elemGadget, elemGadgetRooted],
        by simp [T, elemGadget, elemGadgetRooted], ?_⟩
      rw [RootedTree.deg_eq_card_children]
      have hch : T.children ElemGadgetVert.splitLeaf = ∅ := by
        ext w; rw [RootedTree.mem_children]
        cases w with
        | leaf t => by_cases ht : t = i <;> simp [T, elemGadget, elemGadgetRooted, ht]
        | _ => simp [T, elemGadget, elemGadgetRooted]
      rw [hch, Finset.card_empty]
    have hcan : T.CanContract ElemGadgetVert.splitLeaf :=
      ⟨by simp [T, elemGadget, elemGadgetRooted],
       by simp [T, elemGadget, elemGadgetRooted], fun _ ↦ hleaf⟩
    have hpr : T.IsPrunedByContract ElemGadgetVert.splitLeaf := by
      refine ⟨hleaf, by simp [T, elemGadget, elemGadgetRooted], ?_⟩
      rw [RootedTree.deg_eq_card_children]
      have hch : T.children (T.parent ElemGadgetVert.splitLeaf) =
          {ElemGadgetVert.splitLeaf, ElemGadgetVert.leaf i} := by
        ext w; rw [RootedTree.mem_children]
        cases w with
        | leaf t => by_cases ht : t = i <;> simp [T, elemGadget, elemGadgetRooted, ht]
        | _ => simp [T, elemGadget, elemGadgetRooted]
      rw [hch, Finset.card_pair (by simp)]
    let T' := T.contract ElemGadgetVert.splitLeaf hcan
    have hiso : EdgeMergeTree.Iso T' G :=
      { toFun := id
        invFun := id
        map_mem := fun v hv ↦ by
          rw [EdgeMergeTree.contract_verts] at hv
          simp only [hpr, ↓reduceIte, Finset.mem_erase] at hv
          cases v <;> simp [T, G, elemGadget, elemGadgetRooted,
            baseElemGadget, baseElemGadgetRooted] at hv ⊢
        inv_mem := fun v hv ↦ by
          rw [EdgeMergeTree.contract_verts]
          simp only [hpr, ↓reduceIte, Finset.mem_erase]
          cases v <;> simp [T, G, elemGadget, elemGadgetRooted,
            baseElemGadget, baseElemGadgetRooted] at hv ⊢
        left_inv := fun _ _ ↦ rfl
        right_inv := fun _ _ ↦ rfl
        map_root := by
          simp [T', EdgeMergeTree.contract_root, T, G, elemGadget, elemGadgetRooted,
            baseElemGadget, baseElemGadgetRooted]
        map_parent := fun v hv ↦ by
          rw [EdgeMergeTree.contract_verts] at hv
          simp only [hpr, ↓reduceIte, Finset.mem_erase] at hv
          rw [EdgeMergeTree.contract_parent T ElemGadgetVert.splitLeaf hcan v]
          simp only [hpr, ↓reduceIte]
          cases v with
          | topRoot =>
            simp [T, G, elemGadget, elemGadgetRooted, baseElemGadget, baseElemGadgetRooted]
          | gadgetRoot =>
            simp [T, G, elemGadget, elemGadgetRooted, baseElemGadget, baseElemGadgetRooted]
          | splitNode => exact absurd rfl hv.1
          | splitLeaf => exact absurd rfl hv.2.1
          | leaf t =>
            by_cases ht : t = i <;>
              simp [T, G, elemGadget, elemGadgetRooted, baseElemGadget, baseElemGadgetRooted, ht]
        map_weight := fun v hv hvr ↦ by
          rw [EdgeMergeTree.contract_verts] at hv
          simp only [hpr, ↓reduceIte, Finset.mem_erase] at hv
          rw [EdgeMergeTree.contract_root] at hvr
          rw [EdgeMergeTree.contract_weight T ElemGadgetVert.splitLeaf hcan v]
          simp only [hpr, ↓reduceIte]
          cases v with
          | topRoot => exact absurd rfl hvr
          | gadgetRoot =>
            simp [T, G, elemGadget, elemGadgetRooted, baseElemGadget, baseElemGadgetRooted]
          | splitNode => exact absurd rfl hv.1
          | splitLeaf => exact absurd rfl hv.2.1
          | leaf t =>
            by_cases ht : t = i
            · subst ht
              simp only [T, G, elemGadget, elemGadgetRooted, baseElemGadget,
                baseElemGadgetRooted, ↓reduceIte, id_eq]
              push_cast; ring
            · simp [T, G, elemGadget, elemGadgetRooted, baseElemGadget, baseElemGadgetRooted, ht] }
    calc editDist T G = editDist T T' := editDist_congr_right hiso.symm
      _ ≤ T.weight ElemGadgetVert.splitLeaf :=
          editDist_le_of_editReach
            (EditReach.single (EditStep.contract T ElemGadgetVert.splitLeaf hcan))
      _ = 1 := rfl
  exact le_antisymm hle hge

/-- **Distinct Element Gadget Distance (`main.tex:663`)**: for `i ≠ j`, `editDist G_i G_j = 2`. -/
theorem editDist_elemGadget_elemGadget (m : ℕ) (hm : 2 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    editDist (elemGadget m hm i) (elemGadget m hm j) = 2 := by
  let Gi := elemGadget m hm i
  let Gj := elemGadget m hm j
  have hle : editDist Gi Gj ≤ 2 := by
    calc editDist Gi Gj
        ≤ editDist Gi (baseElemGadget m hm) + editDist (baseElemGadget m hm) Gj :=
          editDist_triangle _ _ _
      _ = editDist Gi (baseElemGadget m hm) + editDist Gj (baseElemGadget m hm) := by
          rw [editDist_symm (baseElemGadget m hm) Gj]
      _ = 1 + 1 := by rw [editDist_elemGadget_baseElemGadget, editDist_elemGadget_baseElemGadget]
      _ = 2 := by norm_num
  have hnotIso : ¬ Nonempty (EdgeMergeTree.Iso Gi Gj) := by
    rintro ⟨e⟩
    have hgr : e.toFun ElemGadgetVert.gadgetRoot = ElemGadgetVert.gadgetRoot := by
      have hpar := e.map_parent ElemGadgetVert.gadgetRoot
        (by simp [Gi, elemGadget, elemGadgetRooted])
      have hne : e.toFun ElemGadgetVert.gadgetRoot ≠ Gj.root := by
        intro hr
        rw [← e.map_root] at hr
        have h := e.injOn (by simp [Gi, elemGadget, elemGadgetRooted]) Gi.root_mem hr
        simp [Gi, elemGadget, elemGadgetRooted] at h
      have hpar' : Gj.parent (e.toFun ElemGadgetVert.gadgetRoot) = ElemGadgetVert.topRoot := by
        rw [← hpar]
        change e.toFun Gi.root = ElemGadgetVert.topRoot
        rw [e.map_root]; rfl
      cases hval : e.toFun ElemGadgetVert.gadgetRoot with
      | topRoot => exact absurd hval hne
      | gadgetRoot => rfl
      | splitNode => rw [hval] at hpar'; simp [Gj, elemGadget, elemGadgetRooted] at hpar'
      | splitLeaf => rw [hval] at hpar'; simp [Gj, elemGadget, elemGadgetRooted] at hpar'
      | leaf t =>
        rw [hval] at hpar'
        by_cases ht : t = j <;> simp [Gj, elemGadget, elemGadgetRooted, ht] at hpar'
    have hsn : e.toFun ElemGadgetVert.splitNode = ElemGadgetVert.splitNode := by
      have hnl : ¬ Gi.IsLeaf ElemGadgetVert.splitNode := by
        intro hl
        have hdeg0 := hl.2.2
        rw [RootedTree.deg_eq_card_children] at hdeg0
        have hmem : ElemGadgetVert.splitLeaf ∈ Gi.children ElemGadgetVert.splitNode := by
          rw [RootedTree.mem_children]; simp [Gi, elemGadget, elemGadgetRooted]
        have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      have hnl' : ¬ Gj.IsLeaf (e.toFun ElemGadgetVert.splitNode) := by
        rw [e.toTreeIso.map_isLeaf_iff (by simp [Gi, elemGadget, elemGadgetRooted])]
        exact hnl
      have hpar := e.map_parent ElemGadgetVert.splitNode
        (by simp [Gi, elemGadget, elemGadgetRooted])
      have hpar' : Gj.parent (e.toFun ElemGadgetVert.splitNode) = ElemGadgetVert.gadgetRoot := by
        rw [← hpar]
        change e.toFun ElemGadgetVert.gadgetRoot = ElemGadgetVert.gadgetRoot
        exact hgr
      cases hval : e.toFun ElemGadgetVert.splitNode with
      | topRoot => rw [hval] at hpar'; simp [Gj, elemGadget, elemGadgetRooted] at hpar'
      | gadgetRoot => rw [hval] at hpar'; simp [Gj, elemGadget, elemGadgetRooted] at hpar'
      | splitNode => rfl
      | splitLeaf => rw [hval] at hpar'; simp [Gj, elemGadget, elemGadgetRooted] at hpar'
      | leaf t =>
        rw [hval] at hnl'
        refine absurd ?_ hnl'
        refine ⟨by simp [Gj, elemGadget, elemGadgetRooted],
          by simp [Gj, elemGadget, elemGadgetRooted], ?_⟩
        rw [RootedTree.deg_eq_card_children]
        have hemp : Gj.children (ElemGadgetVert.leaf t) = ∅ := by
          ext w; rw [RootedTree.mem_children]
          cases w with
          | leaf t' => by_cases ht' : t' = j <;> simp [Gj, elemGadget, elemGadgetRooted, ht']
          | _ => simp [Gj, elemGadget, elemGadgetRooted]
        rw [hemp, Finset.card_empty]
    have hw := e.map_weight ElemGadgetVert.splitNode
      (by simp [Gi, elemGadget, elemGadgetRooted])
      (by simp [Gi, elemGadget, elemGadgetRooted])
    rw [hsn] at hw
    change ((j.1 + 1 : ℕ) : ℝ) = ((i.1 + 1 : ℕ) : ℝ) at hw
    have hval : j.1 + 1 = i.1 + 1 := by exact_mod_cast hw
    exact hij (Fin.ext (by omega))
  obtain ⟨M, hM⟩ := exists_min_deformationMapping_editDist Gi Gj
  have hne0 : editDist Gi Gj ≠ 0 := by
    intro h0; exact hnotIso ((editDist_eq_zero_iff_iso Gi Gj).mp h0)
  have hpos : 0 < M.cost := by
    have hnn := editDist_nonneg Gi Gj
    rw [← hM] at hnn hne0
    exact lt_of_le_of_ne hnn (Ne.symm hne0)
  let wNat : Fin m → ElemGadgetVert m → ℕ := fun idx v ↦ match v with
    | ElemGadgetVert.topRoot => 0
    | ElemGadgetVert.gadgetRoot => 1
    | ElemGadgetVert.splitNode => idx.1 + 1
    | ElemGadgetVert.splitLeaf => 1
    | ElemGadgetVert.leaf t => if t = idx then idx.1 + 1 else 2 * (t.1 + 1)
  have hw_nat : ∀ (idx : Fin m) (v : ElemGadgetVert m),
      (elemGadget m hm idx).weight v = ((wNat idx v : ℕ) : ℝ) := by
    intro idx v
    cases v with
    | leaf t => by_cases ht : t = idx <;> simp [elemGadget, wNat, ht]
    | _ => simp [elemGadget, wNat]
  have hsaved_nat : ∃ s : ℕ, M.savedWeight = (s : ℝ) := by
    refine ⟨∑ v ∈ M.K₁.erase Gi.root,
      min (∑ x ∈ Gi.canonicalPathSet M.K₁ v, wNat i x)
        (∑ y ∈ Gj.canonicalPathSet M.K₂ (M.iso.toFun v), wNat j y), ?_⟩
    rw [DeformationMapping.savedWeight_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 : Gi.inducedWeight M.K₁ v =
        ((∑ x ∈ Gi.canonicalPathSet M.K₁ v, wNat i x : ℕ) : ℝ) := by
      rw [EdgeMergeTree.inducedWeight_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ hw_nat i x
    have h2 : Gj.inducedWeight M.K₂ (M.iso.toFun v) =
        ((∑ y ∈ Gj.canonicalPathSet M.K₂ (M.iso.toFun v), wNat j y : ℕ) : ℝ) := by
      rw [EdgeMergeTree.inducedWeight_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun y _ ↦ hw_nat j y
    rw [h1, h2, Nat.cast_min]
  obtain ⟨s, hs⟩ := hsaved_nat
  have hcost := M.cost_eq_totalPersistence_sub_two_savedWeight
  rw [totalPersistence_elemGadget, totalPersistence_elemGadget, hs] at hcost
  let P : ℕ := 2 + m * (m + 1)
  have hP : (2 + (m : ℝ) * ((m : ℝ) + 1)) = (P : ℝ) := by simp [P]
  rw [hP] at hcost
  have hs_lt : s < P := by
    have : (s : ℝ) < (P : ℝ) := by linarith
    exact_mod_cast this
  have hge : 2 ≤ M.cost := by
    have hle1 : (s : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hs_lt
    linarith
  rw [hM] at hge
  exact le_antisymm hle hge

/-! ### Reduction trees `T₁` and `T₂` for Exact Cover by 3-Sets (`main.tex:838-854`) -/

/-- Exact 3-cover predicate for `n` triples over universe `Fin (3 * k)`: there exists a subset
`C` of `k` triples whose union covers every element of `Fin (3 * k)` exactly once. -/
@[expose] def HasExactCover {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k)) : Prop :=
  ∃ C : Finset (Fin n), C.card = k ∧
    ∀ i : Fin (3 * k), ∃! p : Fin n × Fin 3, p.1 ∈ C ∧ S p.1 p.2 = i

/-- Shared vertex type for the Section 3 reduction trees `T₁` and `T₂`. -/
inductive RedVert (k n : ℕ) where
  /-- Artificial root `pr` (degree `1`). -/
  | topRoot : RedVert k n
  /-- Main branch node `r` (degree `n` in `T₁`, degree `n + 2k` in `T₂`). -/
  | mainRoot : RedVert k n
  /-- Root of set gadget `H_j` in `T₁` (`j ∈ Fin n`). -/
  | setRoot (j : Fin n) : RedVert k n
  /-- Root of element gadget `G_{S j s}` inside `H_j` in `T₁`. -/
  | elemRoot (j : Fin n) (s : Fin 3) : RedVert k n
  /-- Base leaf `a_{t+1}` inside `G_{S j s}` of `H_j` in `T₁`. -/
  | elemLeaf (j : Fin n) (s : Fin 3) (t : Fin (3 * k)) : RedVert k n
  /-- Split internal vertex `b_{S j s}` inside `G_{S j s}` of `H_j` in `T₁`. -/
  | elemSplit (j : Fin n) (s : Fin 3) : RedVert k n
  /-- Unit-weight splitting leaf `c_{S j s}` inside `G_{S j s}` of `H_j` in `T₁`. -/
  | elemSplitLeaf (j : Fin n) (s : Fin 3) : RedVert k n
  /-- Root of element gadget `G_i` directly under `mainRoot` in `T₂`. -/
  | t2ElemRoot (i : Fin (3 * k)) : RedVert k n
  /-- Base leaf `a_{t+1}` inside `G_i` in `T₂`. -/
  | t2ElemLeaf (i : Fin (3 * k)) (t : Fin (3 * k)) : RedVert k n
  /-- Split internal vertex `b_i` inside `G_i` in `T₂`. -/
  | t2ElemSplit (i : Fin (3 * k)) : RedVert k n
  /-- Unit-weight splitting leaf `c_i` inside `G_i` in `T₂`. -/
  | t2ElemSplitLeaf (i : Fin (3 * k)) : RedVert k n
  /-- Root of dummy set gadget `H` (`d ∈ Fin (n - k)`) directly under `mainRoot` in `T₂`. -/
  | t2DummyRoot (d : Fin (n - k)) : RedVert k n
  /-- Root of base gadget `G` (`s ∈ Fin 3`) inside dummy `H` (`d`) in `T₂`. -/
  | t2DummyElemRoot (d : Fin (n - k)) (s : Fin 3) : RedVert k n
  /-- Base leaf `a_{t+1}` inside base gadget `G` of dummy `H` in `T₂`. -/
  | t2DummyElemLeaf (d : Fin (n - k)) (s : Fin 3) (t : Fin (3 * k)) : RedVert k n
  deriving DecidableEq

/-- Vertex set of `T₁`. -/
def redTree1Verts (k n : ℕ) : Finset (RedVert k n) :=
  {RedVert.topRoot, RedVert.mainRoot} ∪
  Finset.univ.image RedVert.setRoot ∪
  (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemRoot p.1 p.2) ∪
  (Finset.univ : Finset ((Fin n × Fin 3) × Fin (3 * k))).image
    (fun p ↦ RedVert.elemLeaf p.1.1 p.1.2 p.2) ∪
  (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemSplit p.1 p.2) ∪
  (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemSplitLeaf p.1 p.2)

/-- Membership classification for `redTree1Verts`. -/
@[simp]
theorem mem_redTree1Verts {k n : ℕ} (v : RedVert k n) :
    v ∈ redTree1Verts k n ↔
      v = RedVert.topRoot ∨ v = RedVert.mainRoot ∨
      (∃ j, v = RedVert.setRoot j) ∨
      (∃ j s, v = RedVert.elemRoot j s) ∨
      (∃ j s t, v = RedVert.elemLeaf j s t) ∨
      (∃ j s, v = RedVert.elemSplit j s) ∨
      (∃ j s, v = RedVert.elemSplitLeaf j s) := by
  unfold redTree1Verts
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists]
  cases v <;> simp only [reduceCtorEq, exists_false, or_false, false_or,
    exists_eq, exists_eq', RedVert.setRoot.injEq, RedVert.elemRoot.injEq, RedVert.elemLeaf.injEq,
    RedVert.elemSplit.injEq, RedVert.elemSplitLeaf.injEq, exists_and_left, exists_eq_left,
    exists_eq_left']

/-- Parent function of `T₁`. -/
@[expose] def redTree1Parent {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k)) :
    RedVert k n → RedVert k n
  | RedVert.topRoot => RedVert.topRoot
  | RedVert.mainRoot => RedVert.topRoot
  | RedVert.setRoot _ => RedVert.mainRoot
  | RedVert.elemRoot j _ => RedVert.setRoot j
  | RedVert.elemSplit j s => RedVert.elemRoot j s
  | RedVert.elemSplitLeaf j s => RedVert.elemSplit j s
  | RedVert.elemLeaf j s t =>
      if t = S j s then RedVert.elemSplit j s else RedVert.elemRoot j s
  | _ => RedVert.topRoot

/-- Edge weight function of `T₁`. -/
@[expose] def redTree1Weight {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k)) : RedVert k n → ℝ
  | RedVert.topRoot => 0
  | RedVert.mainRoot => 1
  | RedVert.setRoot _ => 1
  | RedVert.elemRoot _ _ => 1
  | RedVert.elemSplit j s => (((S j s).1 + 1 : ℕ) : ℝ)
  | RedVert.elemSplitLeaf _ _ => 1
  | RedVert.elemLeaf j s t =>
      if t = S j s then (((S j s).1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ)
  | _ => 0

/-- Underlying rooted tree of `redTree1`. -/
def redTree1Rooted (k n : ℕ) (S : Fin n → Fin 3 → Fin (3 * k)) : RootedTree (RedVert k n) where
  verts := redTree1Verts k n
  root := RedVert.topRoot
  root_mem := by simp
  parent := redTree1Parent S
  parent_root := rfl
  parent_mem v hv := by
    cases v with
    | elemLeaf j s t => by_cases ht : t = S j s <;> simp [redTree1Parent, ht]
    | _ => simp [redTree1Parent] at hv ⊢
  reaches_root v hv := by
    cases v with
    | topRoot => exact ⟨0, rfl⟩
    | mainRoot => exact ⟨1, rfl⟩
    | setRoot _ => exact ⟨2, rfl⟩
    | elemRoot _ _ => exact ⟨3, rfl⟩
    | elemSplit _ _ => exact ⟨4, rfl⟩
    | elemSplitLeaf _ _ => exact ⟨5, rfl⟩
    | elemLeaf j s t =>
      by_cases ht : t = S j s
      · exact ⟨5, by simp [redTree1Parent, ht]⟩
      · exact ⟨4, by simp [redTree1Parent, ht]⟩
    | _ => simp at hv

/-- Children of `topRoot` in `redTree1Rooted`. -/
theorem redTree1Rooted_children_topRoot {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1Rooted k n S).children RedVert.topRoot = {RedVert.mainRoot} := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | elemLeaf j s t => by_cases ht : t = S j s <;> simp [redTree1Rooted, redTree1Parent, ht]
  | _ => simp [redTree1Rooted, redTree1Parent]

/-- Children of `mainRoot` in `redTree1Rooted`. -/
theorem redTree1Rooted_children_mainRoot {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1Rooted k n S).children RedVert.mainRoot = Finset.univ.image RedVert.setRoot := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | elemLeaf j s t => by_cases ht : t = S j s <;> simp [redTree1Rooted, redTree1Parent, ht]
  | _ => simp [redTree1Rooted, redTree1Parent]

/-- Children of `setRoot j` in `redTree1Rooted`. -/
theorem redTree1Rooted_children_setRoot {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k)) (j : Fin n) :
    (redTree1Rooted k n S).children (RedVert.setRoot j) =
      Finset.univ.image (RedVert.elemRoot j) := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | elemLeaf j' s' t' => by_cases ht : t' = S j' s' <;> simp [redTree1Rooted, redTree1Parent, ht]
  | elemRoot j' s' => simp [redTree1Rooted, redTree1Parent, eq_comm]
  | _ => simp [redTree1Rooted, redTree1Parent]

/-- Children of `elemRoot j s` in `redTree1Rooted`. -/
theorem redTree1Rooted_children_elemRoot {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k))
    (j : Fin n) (s : Fin 3) :
    (redTree1Rooted k n S).children (RedVert.elemRoot j s) =
      insert (RedVert.elemSplit j s)
        ((Finset.univ.erase (S j s)).image (RedVert.elemLeaf j s)) := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | elemLeaf j' s' t' =>
    by_cases ht : t' = S j' s'
    · simp only [redTree1Rooted, redTree1Parent, ht, ↓reduceIte, mem_redTree1Verts,
        Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        reduceCtorEq, false_or, RedVert.elemLeaf.injEq]
      constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨t, hne, rfl, rfl, rfl⟩; exact absurd rfl hne
    · simp only [redTree1Rooted, redTree1Parent, ht, ↓reduceIte, mem_redTree1Verts,
        Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        reduceCtorEq, false_or, RedVert.elemRoot.injEq, RedVert.elemLeaf.injEq]
      constructor
      · rintro ⟨_, _, rfl, rfl⟩; exact ⟨t', ht, rfl, rfl, rfl⟩
      · rintro ⟨t, _, rfl, rfl, rfl⟩; exact ⟨by simp, by simp, rfl, rfl⟩
  | _ => simp [redTree1Rooted, redTree1Parent]

/-- Children of `elemSplit j s` in `redTree1Rooted`. -/
theorem redTree1Rooted_children_elemSplit {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k))
    (j : Fin n) (s : Fin 3) :
    (redTree1Rooted k n S).children (RedVert.elemSplit j s) =
      {RedVert.elemSplitLeaf j s, RedVert.elemLeaf j s (S j s)} := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | elemLeaf j' s' t' =>
    by_cases ht : t' = S j' s'
    · simp only [redTree1Rooted, redTree1Parent, ht, ↓reduceIte, mem_redTree1Verts,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        RedVert.elemSplit.injEq, RedVert.elemLeaf.injEq]
      constructor
      · rintro ⟨_, _, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, _⟩; exact ⟨by simp, by simp, rfl, rfl⟩
    · simp only [redTree1Rooted, redTree1Parent, ht, ↓reduceIte, mem_redTree1Verts,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        RedVert.elemLeaf.injEq]
      constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨rfl, rfl, h⟩; exact absurd h ht
  | _ => simp [redTree1Rooted, redTree1Parent]

/-- Leaves `elemSplitLeaf` have no children in `redTree1Rooted`. -/
theorem redTree1Rooted_children_elemSplitLeaf {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k))
    (j : Fin n) (s : Fin 3) :
    (redTree1Rooted k n S).children (RedVert.elemSplitLeaf j s) = ∅ := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | elemLeaf j' s' t' => by_cases ht : t' = S j' s' <;> simp [redTree1Rooted, redTree1Parent, ht]
  | _ => simp [redTree1Rooted, redTree1Parent]

/-- Leaves `elemLeaf` have no children in `redTree1Rooted`. -/
theorem redTree1Rooted_children_elemLeaf {k n : ℕ} (S : Fin n → Fin 3 → Fin (3 * k))
    (j : Fin n) (s : Fin 3) (t : Fin (3 * k)) :
    (redTree1Rooted k n S).children (RedVert.elemLeaf j s t) = ∅ := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | elemLeaf j' s' t' => by_cases ht : t' = S j' s' <;> simp [redTree1Rooted, redTree1Parent, ht]
  | _ => simp [redTree1Rooted, redTree1Parent]

/-- Reduction tree `T₁` (`main.tex:844`, Fig. 4 left): root `pr --(1)--> r`, attaching `n` set
gadgets `H_1, …, H_n` via unit edges. -/
def redTree1 (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) (S : Fin n → Fin 3 → Fin (3 * k)) :
    EdgeMergeTree (RedVert k n) where
  toRootedTree := redTree1Rooted k n S
  root_deg := by
    right
    rw [RootedTree.deg_eq_card_children]
    change ((redTree1Rooted k n S).children RedVert.topRoot).card = 1
    rw [redTree1Rooted_children_topRoot, Finset.card_singleton]
  inner_deg v hv hvr := by
    rw [RootedTree.deg_eq_card_children]
    cases v with
    | topRoot => exact absurd rfl hvr
    | mainRoot =>
      rw [redTree1Rooted_children_mainRoot,
        Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.setRoot.inj h),
        Finset.card_univ, Fintype.card_fin]; omega
    | setRoot j =>
      rw [redTree1Rooted_children_setRoot,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.elemRoot.inj h).2),
        Finset.card_univ, Fintype.card_fin]; omega
    | elemRoot j s =>
      rw [redTree1Rooted_children_elemRoot, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.elemLeaf.inj h).2.2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    | elemSplit j s =>
      rw [redTree1Rooted_children_elemSplit, Finset.card_pair (by simp)]; omega
    | elemSplitLeaf j s =>
      rw [redTree1Rooted_children_elemSplitLeaf, Finset.card_empty]; omega
    | elemLeaf j s t =>
      rw [redTree1Rooted_children_elemLeaf, Finset.card_empty]; omega
    | _ => simp [redTree1Rooted] at hv
  weight := redTree1Weight S
  weight_pos v hv hvr := by
    cases v with
    | topRoot => exact absurd rfl hvr
    | mainRoot => norm_num [redTree1Weight]
    | setRoot _ => norm_num [redTree1Weight]
    | elemRoot _ _ => norm_num [redTree1Weight]
    | elemSplit j s => simp only [redTree1Weight]; positivity
    | elemSplitLeaf _ _ => norm_num [redTree1Weight]
    | elemLeaf j s t =>
      simp only [redTree1Weight]
      by_cases ht : t = S j s <;> simp only [ht, ↓reduceIte] <;> positivity
    | _ => simp [redTree1Rooted] at hv

/-- Vertex set of `T₂`. -/
def redTree2Verts (k n : ℕ) : Finset (RedVert k n) :=
  {RedVert.topRoot, RedVert.mainRoot} ∪
  Finset.univ.image RedVert.t2ElemRoot ∪
  (Finset.univ : Finset (Fin (3 * k) × Fin (3 * k))).image
    (fun p ↦ RedVert.t2ElemLeaf p.1 p.2) ∪
  Finset.univ.image RedVert.t2ElemSplit ∪
  Finset.univ.image RedVert.t2ElemSplitLeaf ∪
  Finset.univ.image RedVert.t2DummyRoot ∪
  (Finset.univ : Finset (Fin (n - k) × Fin 3)).image
    (fun p ↦ RedVert.t2DummyElemRoot p.1 p.2) ∪
  (Finset.univ : Finset ((Fin (n - k) × Fin 3) × Fin (3 * k))).image
    (fun p ↦ RedVert.t2DummyElemLeaf p.1.1 p.1.2 p.2)

/-- Membership classification for `redTree2Verts`. -/
@[simp]
theorem mem_redTree2Verts {k n : ℕ} (v : RedVert k n) :
    v ∈ redTree2Verts k n ↔
      v = RedVert.topRoot ∨ v = RedVert.mainRoot ∨
      (∃ i, v = RedVert.t2ElemRoot i) ∨
      (∃ i t, v = RedVert.t2ElemLeaf i t) ∨
      (∃ i, v = RedVert.t2ElemSplit i) ∨
      (∃ i, v = RedVert.t2ElemSplitLeaf i) ∨
      (∃ d, v = RedVert.t2DummyRoot d) ∨
      (∃ d s, v = RedVert.t2DummyElemRoot d s) ∨
      (∃ d s t, v = RedVert.t2DummyElemLeaf d s t) := by
  unfold redTree2Verts
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists]
  cases v <;> simp only [reduceCtorEq, exists_false, or_false, false_or,
    exists_eq, exists_eq', RedVert.t2ElemRoot.injEq, RedVert.t2ElemLeaf.injEq,
    RedVert.t2ElemSplit.injEq, RedVert.t2ElemSplitLeaf.injEq, RedVert.t2DummyRoot.injEq,
    RedVert.t2DummyElemRoot.injEq, RedVert.t2DummyElemLeaf.injEq, exists_and_left,
    exists_eq_left, exists_eq_left']

/-- Parent function of `T₂`. -/
@[expose] def redTree2Parent {k n : ℕ} : RedVert k n → RedVert k n
  | RedVert.topRoot => RedVert.topRoot
  | RedVert.mainRoot => RedVert.topRoot
  | RedVert.t2ElemRoot _ => RedVert.mainRoot
  | RedVert.t2ElemSplit i => RedVert.t2ElemRoot i
  | RedVert.t2ElemSplitLeaf i => RedVert.t2ElemSplit i
  | RedVert.t2ElemLeaf i t =>
      if t = i then RedVert.t2ElemSplit i else RedVert.t2ElemRoot i
  | RedVert.t2DummyRoot _ => RedVert.mainRoot
  | RedVert.t2DummyElemRoot d _ => RedVert.t2DummyRoot d
  | RedVert.t2DummyElemLeaf d s _ => RedVert.t2DummyElemRoot d s
  | _ => RedVert.topRoot

/-- Edge weight function of `T₂`. -/
@[expose] def redTree2Weight {k n : ℕ} : RedVert k n → ℝ
  | RedVert.topRoot => 0
  | RedVert.mainRoot => 1
  | RedVert.t2ElemRoot _ => 1
  | RedVert.t2ElemSplit i => ((i.1 + 1 : ℕ) : ℝ)
  | RedVert.t2ElemSplitLeaf _ => 1
  | RedVert.t2ElemLeaf i t =>
      if t = i then ((i.1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ)
  | RedVert.t2DummyRoot _ => 1
  | RedVert.t2DummyElemRoot _ _ => 1
  | RedVert.t2DummyElemLeaf _ _ t => (2 * (t.1 + 1) : ℝ)
  | _ => 0

/-- Underlying rooted tree of `redTree2`. -/
def redTree2Rooted (k n : ℕ) : RootedTree (RedVert k n) where
  verts := redTree2Verts k n
  root := RedVert.topRoot
  root_mem := by simp
  parent := redTree2Parent
  parent_root := rfl
  parent_mem v hv := by
    cases v with
    | t2ElemLeaf i t => by_cases ht : t = i <;> simp [redTree2Parent, ht]
    | _ => simp [redTree2Parent] at hv ⊢
  reaches_root v hv := by
    cases v with
    | topRoot => exact ⟨0, rfl⟩
    | mainRoot => exact ⟨1, rfl⟩
    | t2ElemRoot _ => exact ⟨2, rfl⟩
    | t2ElemSplit _ => exact ⟨3, rfl⟩
    | t2ElemSplitLeaf _ => exact ⟨4, rfl⟩
    | t2ElemLeaf i t =>
      by_cases ht : t = i
      · exact ⟨4, by simp [redTree2Parent, ht]⟩
      · exact ⟨3, by simp [redTree2Parent, ht]⟩
    | t2DummyRoot _ => exact ⟨2, rfl⟩
    | t2DummyElemRoot _ _ => exact ⟨3, rfl⟩
    | t2DummyElemLeaf _ _ _ => exact ⟨4, rfl⟩
    | _ => simp at hv

/-- Children of `topRoot` in `redTree2Rooted`. -/
theorem redTree2Rooted_children_topRoot (k n : ℕ) :
    (redTree2Rooted k n).children RedVert.topRoot = {RedVert.mainRoot} := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i t => by_cases ht : t = i <;> simp [redTree2Rooted, redTree2Parent, ht]
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Children of `mainRoot` in `redTree2Rooted`. -/
theorem redTree2Rooted_children_mainRoot (k n : ℕ) :
    (redTree2Rooted k n).children RedVert.mainRoot =
      Finset.univ.image RedVert.t2ElemRoot ∪ Finset.univ.image RedVert.t2DummyRoot := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i t => by_cases ht : t = i <;> simp [redTree2Rooted, redTree2Parent, ht]
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Children of `t2ElemRoot i` in `redTree2Rooted`. -/
theorem redTree2Rooted_children_t2ElemRoot (k n : ℕ) (i : Fin (3 * k)) :
    (redTree2Rooted k n).children (RedVert.t2ElemRoot i) =
      insert (RedVert.t2ElemSplit i) ((Finset.univ.erase i).image (RedVert.t2ElemLeaf i)) := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i' t' =>
    by_cases ht : t' = i'
    · simp only [redTree2Rooted, redTree2Parent, ht, ↓reduceIte, mem_redTree2Verts,
        Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        reduceCtorEq, false_or, RedVert.t2ElemLeaf.injEq]
      constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨t, hne, rfl, rfl⟩; exact absurd rfl hne
    · simp only [redTree2Rooted, redTree2Parent, ht, ↓reduceIte, mem_redTree2Verts,
        Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        reduceCtorEq, false_or, RedVert.t2ElemRoot.injEq, RedVert.t2ElemLeaf.injEq]
      constructor
      · rintro ⟨_, _, rfl⟩; exact ⟨t', ht, rfl, rfl⟩
      · rintro ⟨t, _, rfl, rfl⟩; exact ⟨by simp, by simp, rfl⟩
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Children of `t2ElemSplit i` in `redTree2Rooted`. -/
theorem redTree2Rooted_children_t2ElemSplit (k n : ℕ) (i : Fin (3 * k)) :
    (redTree2Rooted k n).children (RedVert.t2ElemSplit i) =
      {RedVert.t2ElemSplitLeaf i, RedVert.t2ElemLeaf i i} := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i' t' =>
    by_cases ht : t' = i'
    · simp only [redTree2Rooted, redTree2Parent, ht, ↓reduceIte, mem_redTree2Verts,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        RedVert.t2ElemSplit.injEq, RedVert.t2ElemLeaf.injEq]
      constructor
      · rintro ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, _⟩; exact ⟨by simp, by simp, rfl⟩
    · simp only [redTree2Rooted, redTree2Parent, ht, ↓reduceIte, mem_redTree2Verts,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        RedVert.t2ElemLeaf.injEq]
      constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨rfl, h⟩; exact absurd h ht
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Leaves `t2ElemSplitLeaf` have no children in `redTree2Rooted`. -/
theorem redTree2Rooted_children_t2ElemSplitLeaf (k n : ℕ) (i : Fin (3 * k)) :
    (redTree2Rooted k n).children (RedVert.t2ElemSplitLeaf i) = ∅ := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i' t' => by_cases ht : t' = i' <;> simp [redTree2Rooted, redTree2Parent, ht]
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Leaves `t2ElemLeaf` have no children in `redTree2Rooted`. -/
theorem redTree2Rooted_children_t2ElemLeaf (k n : ℕ) (i t : Fin (3 * k)) :
    (redTree2Rooted k n).children (RedVert.t2ElemLeaf i t) = ∅ := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i' t' => by_cases ht : t' = i' <;> simp [redTree2Rooted, redTree2Parent, ht]
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Children of `t2DummyRoot d` in `redTree2Rooted`. -/
theorem redTree2Rooted_children_t2DummyRoot (k n : ℕ) (d : Fin (n - k)) :
    (redTree2Rooted k n).children (RedVert.t2DummyRoot d) =
      Finset.univ.image (RedVert.t2DummyElemRoot d) := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i' t' => by_cases ht : t' = i' <;> simp [redTree2Rooted, redTree2Parent, ht]
  | t2DummyElemRoot d' s' => simp [redTree2Rooted, redTree2Parent, eq_comm]
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Children of `t2DummyElemRoot d s` in `redTree2Rooted`. -/
theorem redTree2Rooted_children_t2DummyElemRoot (k n : ℕ) (d : Fin (n - k)) (s : Fin 3) :
    (redTree2Rooted k n).children (RedVert.t2DummyElemRoot d s) =
      Finset.univ.image (RedVert.t2DummyElemLeaf d s) := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i' t' => by_cases ht : t' = i' <;> simp [redTree2Rooted, redTree2Parent, ht]
  | t2DummyElemLeaf d' s' t' => simp [redTree2Rooted, redTree2Parent, eq_comm]
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Leaves `t2DummyElemLeaf` have no children in `redTree2Rooted`. -/
theorem redTree2Rooted_children_t2DummyElemLeaf (k n : ℕ) (d : Fin (n - k)) (s : Fin 3)
    (t : Fin (3 * k)) :
    (redTree2Rooted k n).children (RedVert.t2DummyElemLeaf d s t) = ∅ := by
  ext w; rw [RootedTree.mem_children]
  cases w with
  | t2ElemLeaf i' t' => by_cases ht : t' = i' <;> simp [redTree2Rooted, redTree2Parent, ht]
  | _ => simp [redTree2Rooted, redTree2Parent]

/-- Reduction tree `T₂` (`main.tex:845`, Fig. 4 right): root `pr --(1)--> r`, attaching `3k`
element gadgets `G_1, …, G_{3k}` and `n - k` dummy set gadgets `H` via unit edges. -/
def redTree2 (k n : ℕ) (hk : 1 ≤ k) : EdgeMergeTree (RedVert k n) where
  toRootedTree := redTree2Rooted k n
  root_deg := by
    right
    rw [RootedTree.deg_eq_card_children]
    change ((redTree2Rooted k n).children RedVert.topRoot).card = 1
    rw [redTree2Rooted_children_topRoot, Finset.card_singleton]
  inner_deg v hv hvr := by
    rw [RootedTree.deg_eq_card_children]
    cases v with
    | topRoot => exact absurd rfl hvr
    | mainRoot =>
      have hdisj : Disjoint (Finset.univ.image (RedVert.t2ElemRoot (k := k) (n := n)))
          (Finset.univ.image RedVert.t2DummyRoot) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
      rw [redTree2Rooted_children_mainRoot, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.t2ElemRoot.inj h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.t2DummyRoot.inj h),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    | t2ElemRoot i =>
      rw [redTree2Rooted_children_t2ElemRoot, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.t2ElemLeaf.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    | t2ElemSplit i =>
      rw [redTree2Rooted_children_t2ElemSplit, Finset.card_pair (by simp)]; omega
    | t2ElemSplitLeaf i =>
      rw [redTree2Rooted_children_t2ElemSplitLeaf, Finset.card_empty]; omega
    | t2ElemLeaf i t =>
      rw [redTree2Rooted_children_t2ElemLeaf, Finset.card_empty]; omega
    | t2DummyRoot d =>
      rw [redTree2Rooted_children_t2DummyRoot,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.t2DummyElemRoot.inj h).2),
        Finset.card_univ, Fintype.card_fin]; omega
    | t2DummyElemRoot d s =>
      rw [redTree2Rooted_children_t2DummyElemRoot,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.t2DummyElemLeaf.inj h).2.2),
        Finset.card_univ, Fintype.card_fin]; omega
    | t2DummyElemLeaf d s t =>
      rw [redTree2Rooted_children_t2DummyElemLeaf, Finset.card_empty]; omega
    | _ => simp [redTree2Rooted] at hv
  weight := redTree2Weight
  weight_pos v hv hvr := by
    cases v with
    | topRoot => exact absurd rfl hvr
    | mainRoot => norm_num [redTree2Weight]
    | t2ElemRoot _ => norm_num [redTree2Weight]
    | t2ElemSplit i => simp only [redTree2Weight]; positivity
    | t2ElemSplitLeaf _ => norm_num [redTree2Weight]
    | t2ElemLeaf i t =>
      simp only [redTree2Weight]
      by_cases ht : t = i <;> simp only [ht, ↓reduceIte] <;> positivity
    | t2DummyRoot _ => norm_num [redTree2Weight]
    | t2DummyElemRoot _ _ => norm_num [redTree2Weight]
    | t2DummyElemLeaf _ _ t => simp only [redTree2Weight]; positivity
    | _ => simp [redTree2Rooted] at hv

/-! ### Exact total persistence formulas (`main.tex:848-854`) -/

/-- Exact total persistence of `T₁` (`main.tex:848`):
`‖T₁‖ = 1 + n + 6n + 3n · 3k(3k + 1)`. -/
theorem totalPersistence_redTree1 (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1 k n hk hn S).totalPersistence =
      1 + (n : ℝ) + 6 * (n : ℝ) + 3 * (n : ℝ) * ((3 * k : ℝ) * ((3 * k : ℝ) + 1)) := by
  rw [EdgeMergeTree.totalPersistence_eq_sum]
  let A0 : Finset (RedVert k n) := {RedVert.mainRoot}
  let A1 : Finset (RedVert k n) := Finset.univ.image RedVert.setRoot
  let A2 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemRoot p.1 p.2)
  let A3 : Finset (RedVert k n) :=
    (Finset.univ : Finset ((Fin n × Fin 3) × Fin (3 * k))).image
      (fun p ↦ RedVert.elemLeaf p.1.1 p.1.2 p.2)
  let A4 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemSplit p.1 p.2)
  let A5 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemSplitLeaf p.1 p.2)
  have her : (redTree1 k n hk hn S).verts.erase (redTree1 k n hk hn S).root =
      A0 ∪ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 := by
    ext v
    change v ∈ (redTree1Verts k n).erase RedVert.topRoot ↔ _
    rw [Finset.mem_erase, mem_redTree1Verts]
    simp only [A0, A1, A2, A3, A4, A5, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists]
    cases v <;> simp only [ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_and,
      false_and, exists_false, or_false, false_or, exists_eq, exists_eq', RedVert.setRoot.injEq,
      RedVert.elemRoot.injEq, RedVert.elemLeaf.injEq, RedVert.elemSplit.injEq,
      RedVert.elemSplitLeaf.injEq, exists_and_left, exists_eq_left, exists_eq_left']
  rw [her]
  have hd1 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨_, rfl⟩; cases h1
  have hd2 : Disjoint (A0 ∪ A1) A2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, A2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with h1 | ⟨_, h1⟩ <;> cases h1
  have hd3 : Disjoint (A0 ∪ A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, A2, A3, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, _, rfl⟩
    rcases h1 with (h1 | ⟨_, h1⟩) | ⟨_, _, h1⟩ <;> cases h1
  have hd4 : Disjoint (A0 ∪ A1 ∪ A2 ∪ A3) A4 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, A2, A3, A4, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with ((h1 | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, _, _, h1⟩ <;> cases h1
  have hd5 : Disjoint (A0 ∪ A1 ∪ A2 ∪ A3 ∪ A4) A5 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, A2, A3, A4, A5, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with (((h1 | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, _, _, h1⟩) | ⟨_, _, h1⟩ <;> cases h1
  rw [Finset.sum_union hd5, Finset.sum_union hd4, Finset.sum_union hd3,
    Finset.sum_union hd2, Finset.sum_union hd1]
  have h0 : ∑ v ∈ A0, (redTree1 k n hk hn S).weight v = 1 := by
    simp [A0, redTree1, redTree1Weight]
  have h1 : ∑ v ∈ A1, (redTree1 k n hk hn S).weight v = (n : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ RedVert.setRoot.inj h)]
    simp [redTree1, redTree1Weight]
  have h2 : ∑ v ∈ A2, (redTree1 k n hk hn S).weight v = 3 * (n : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦
      Prod.ext (RedVert.elemRoot.inj h).1 (RedVert.elemRoot.inj h).2)]
    simp [redTree1, redTree1Weight]; ring
  have h5 : ∑ v ∈ A5, (redTree1 k n hk hn S).weight v = 3 * (n : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦
      Prod.ext (RedVert.elemSplitLeaf.inj h).1 (RedVert.elemSplitLeaf.inj h).2)]
    simp [redTree1, redTree1Weight]; ring
  have h34 : ∑ v ∈ A3, (redTree1 k n hk hn S).weight v +
      ∑ v ∈ A4, (redTree1 k n hk hn S).weight v =
      3 * (n : ℝ) * ((3 * k : ℝ) * ((3 * k : ℝ) + 1)) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by
          have hi := RedVert.elemLeaf.inj h
          exact Prod.ext (Prod.ext hi.1 hi.2.1) hi.2.2),
      Finset.sum_image (fun a _ b _ h ↦
        Prod.ext (RedVert.elemSplit.inj h).1 (RedVert.elemSplit.inj h).2)]
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    have hpt : ∀ p : Fin n × Fin 3,
        (∑ t : Fin (3 * k), (redTree1 k n hk hn S).weight (RedVert.elemLeaf p.1 p.2 t)) +
          (redTree1 k n hk hn S).weight (RedVert.elemSplit p.1 p.2) =
          ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) + 1) := by
      intro p
      rw [add_comm]
      exact sum_split_elemWeights (3 * k) (S p.1 p.2)
    rw [Finset.sum_congr rfl fun p _ ↦ hpt p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h0, h1, h2, h5]
  linarith

/-- Exact total persistence of `T₂` (`main.tex:849-852`):
`‖T₂‖ = 1 + n + 2k + 3n + 3n · 3k(3k + 1)` (assuming `k ≤ n`). -/
theorem totalPersistence_redTree2 (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (redTree2 k n hk).totalPersistence =
      1 + (n : ℝ) + 2 * (k : ℝ) + 3 * (n : ℝ) +
        3 * (n : ℝ) * ((3 * k : ℝ) * ((3 * k : ℝ) + 1)) := by
  rw [EdgeMergeTree.totalPersistence_eq_sum]
  let B0 : Finset (RedVert k n) := {RedVert.mainRoot}
  let B1 : Finset (RedVert k n) := Finset.univ.image RedVert.t2ElemRoot
  let B2 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin (3 * k) × Fin (3 * k))).image (fun p ↦ RedVert.t2ElemLeaf p.1 p.2)
  let B3 : Finset (RedVert k n) := Finset.univ.image RedVert.t2ElemSplit
  let B4 : Finset (RedVert k n) := Finset.univ.image RedVert.t2ElemSplitLeaf
  let B5 : Finset (RedVert k n) := Finset.univ.image RedVert.t2DummyRoot
  let B6 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin (n - k) × Fin 3)).image (fun p ↦ RedVert.t2DummyElemRoot p.1 p.2)
  let B7 : Finset (RedVert k n) :=
    (Finset.univ : Finset ((Fin (n - k) × Fin 3) × Fin (3 * k))).image
      (fun p ↦ RedVert.t2DummyElemLeaf p.1.1 p.1.2 p.2)
  have her : (redTree2 k n hk).verts.erase (redTree2 k n hk).root =
      B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 := by
    ext v
    change v ∈ (redTree2Verts k n).erase RedVert.topRoot ↔ _
    rw [Finset.mem_erase, mem_redTree2Verts]
    simp only [B0, B1, B2, B3, B4, B5, B6, B7, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    cases v <;> simp only [ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_and,
      false_and, exists_false, or_false, false_or, exists_eq, exists_eq',
      RedVert.t2ElemRoot.injEq, RedVert.t2ElemLeaf.injEq, RedVert.t2ElemSplit.injEq,
      RedVert.t2ElemSplitLeaf.injEq, RedVert.t2DummyRoot.injEq, RedVert.t2DummyElemRoot.injEq,
      RedVert.t2DummyElemLeaf.injEq, exists_and_left, exists_eq_left, exists_eq_left']
  rw [her]
  have hd1 : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨_, rfl⟩; cases h1
  have hd2 : Disjoint (B0 ∪ B1) B2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with h1 | ⟨_, h1⟩ <;> cases h1
  have hd3 : Disjoint (B0 ∪ B1 ∪ B2) B3 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, rfl⟩
    rcases h1 with (h1 | ⟨_, h1⟩) | ⟨_, _, h1⟩ <;> cases h1
  have hd4 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3) B4 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, B4, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, rfl⟩
    rcases h1 with ((h1 | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, h1⟩ <;> cases h1
  have hd5 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4) B5 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, B4, B5, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, rfl⟩
    rcases h1 with (((h1 | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩ <;> cases h1
  have hd6 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, B4, B5, B6, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with ((((h1 | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩ <;> cases h1
  have hd7 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) B7 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, B4, B5, B6, B7, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, _, rfl⟩
    rcases h1 with (((((h1 | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩) |
      ⟨_, _, h1⟩ <;> cases h1
  rw [Finset.sum_union hd7, Finset.sum_union hd6, Finset.sum_union hd5, Finset.sum_union hd4,
    Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have h0 : ∑ v ∈ B0, (redTree2 k n hk).weight v = 1 := by simp [B0, redTree2, redTree2Weight]
  have h1 : ∑ v ∈ B1, (redTree2 k n hk).weight v = 3 * (k : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ RedVert.t2ElemRoot.inj h)]
    simp [redTree2, redTree2Weight]
  have h4 : ∑ v ∈ B4, (redTree2 k n hk).weight v = 3 * (k : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ RedVert.t2ElemSplitLeaf.inj h)]
    simp [redTree2, redTree2Weight]
  have h5 : ∑ v ∈ B5, (redTree2 k n hk).weight v = ((n - k : ℕ) : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ RedVert.t2DummyRoot.inj h)]
    simp [redTree2, redTree2Weight]
  have h6 : ∑ v ∈ B6, (redTree2 k n hk).weight v = 3 * ((n - k : ℕ) : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦
      Prod.ext (RedVert.t2DummyElemRoot.inj h).1 (RedVert.t2DummyElemRoot.inj h).2)]
    simp [redTree2, redTree2Weight]; ring
  have h23 : ∑ v ∈ B2, (redTree2 k n hk).weight v +
      ∑ v ∈ B3, (redTree2 k n hk).weight v =
      3 * (k : ℝ) * ((3 * k : ℝ) * ((3 * k : ℝ) + 1)) := by
    rw [Finset.sum_image (fun a _ b _ h ↦
          Prod.ext (RedVert.t2ElemLeaf.inj h).1 (RedVert.t2ElemLeaf.inj h).2),
      Finset.sum_image (fun _ _ _ _ h ↦ RedVert.t2ElemSplit.inj h)]
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin (3 * k),
        (∑ t : Fin (3 * k), (redTree2 k n hk).weight (RedVert.t2ElemLeaf i t)) +
          (redTree2 k n hk).weight (RedVert.t2ElemSplit i) =
          ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) + 1) := by
      intro i; rw [add_comm]; exact sum_split_elemWeights (3 * k) i
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h7 : ∑ v ∈ B7, (redTree2 k n hk).weight v =
      3 * ((n - k : ℕ) : ℝ) * ((3 * k : ℝ) * ((3 * k : ℝ) + 1)) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by
      have hi := RedVert.t2DummyElemLeaf.inj h
      exact Prod.ext (Prod.ext hi.1 hi.2.1) hi.2.2)]
    rw [Fintype.sum_prod_type]
    have hpt : ∀ p : Fin (n - k) × Fin 3,
        ∑ t : Fin (3 * k), (redTree2 k n hk).weight (RedVert.t2DummyElemLeaf p.1 p.2 t) =
          ((3 * k : ℕ) : ℝ) * (((3 * k : ℕ) : ℝ) + 1) := by
      intro p; exact sum_two_mul_succ (3 * k)
    rw [Finset.sum_congr rfl fun p _ ↦ hpt p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  rw [h0, h1, h4, h5, h6, h7]
  rw [hsub] at h7 ⊢
  linarith

/-- **Persistence Difference Identity (`main.tex:854`)**: `‖T₁‖ - ‖T₂‖ = 3n - 2k`. -/
theorem totalPersistence_redTree1_sub_redTree2 (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) (hkn : k ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1 k n hk hn S).totalPersistence - (redTree2 k n hk).totalPersistence =
      3 * (n : ℝ) - 2 * (k : ℝ) := by
  rw [totalPersistence_redTree1, totalPersistence_redTree2 k n hk hkn]
  ring

/-! ### Structural API lemmas for `redTree1` and `redTree2` -/

/-- Underlying rooted tree of `redTree1`. -/
@[simp]
theorem redTree1_toRootedTree (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1 k n hk hn S).toRootedTree = redTree1Rooted k n S := by rfl

/-- Vertex set of `redTree1`. -/
theorem redTree1_verts (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1 k n hk hn S).verts = redTree1Verts k n := by rfl

/-- Root of `redTree1`. -/
theorem redTree1_root (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1 k n hk hn S).root = RedVert.topRoot := by rfl

/-- Parent map of `redTree1`. -/
theorem redTree1_parent (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1 k n hk hn S).parent = redTree1Parent S := by rfl

/-- Weight map of `redTree1`. -/
@[simp]
theorem redTree1_weight (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1 k n hk hn S).weight = redTree1Weight S := by rfl

/-- Underlying rooted tree of `redTree2`. -/
@[simp]
theorem redTree2_toRootedTree (k n : ℕ) (hk : 1 ≤ k) :
    (redTree2 k n hk).toRootedTree = redTree2Rooted k n := by rfl

/-- Vertex set of `redTree2`. -/
theorem redTree2_verts (k n : ℕ) (hk : 1 ≤ k) :
    (redTree2 k n hk).verts = redTree2Verts k n := by rfl

/-- Root of `redTree2`. -/
theorem redTree2_root (k n : ℕ) (hk : 1 ≤ k) :
    (redTree2 k n hk).root = RedVert.topRoot := by rfl

/-- Parent map of `redTree2`. -/
theorem redTree2_parent (k n : ℕ) (hk : 1 ≤ k) :
    (redTree2 k n hk).parent = redTree2Parent := by rfl

/-- Weight map of `redTree2`. -/
@[simp]
theorem redTree2_weight (k n : ℕ) (hk : 1 ≤ k) :
    (redTree2 k n hk).weight = redTree2Weight := by rfl

/-- Vertex set of `redTree1Rooted`. -/
@[simp]
theorem redTree1Rooted_verts (k n : ℕ) (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1Rooted k n S).verts = redTree1Verts k n := by rfl

/-- Root of `redTree1Rooted`. -/
@[simp]
theorem redTree1Rooted_root (k n : ℕ) (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1Rooted k n S).root = RedVert.topRoot := by rfl

/-- Parent map of `redTree1Rooted`. -/
@[simp]
theorem redTree1Rooted_parent (k n : ℕ) (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1Rooted k n S).parent = redTree1Parent S := by rfl

/-- Vertex set of `redTree2Rooted`. -/
@[simp]
theorem redTree2Rooted_verts (k n : ℕ) :
    (redTree2Rooted k n).verts = redTree2Verts k n := by rfl

/-- Root of `redTree2Rooted`. -/
@[simp]
theorem redTree2Rooted_root (k n : ℕ) :
    (redTree2Rooted k n).root = RedVert.topRoot := by rfl

/-- Parent map of `redTree2Rooted`. -/
@[simp]
theorem redTree2Rooted_parent (k n : ℕ) :
    (redTree2Rooted k n).parent = redTree2Parent := by rfl

section RedTreeSimpAPI

variable {k n : ℕ} {S : Fin n → Fin 3 → Fin (3 * k)}

/-- `redTree1Parent` on `topRoot`. -/
@[simp] theorem redTree1Parent_topRoot : redTree1Parent S RedVert.topRoot = RedVert.topRoot := rfl
/-- `redTree1Parent` on `mainRoot`. -/
@[simp] theorem redTree1Parent_mainRoot : redTree1Parent S RedVert.mainRoot = RedVert.topRoot := rfl
/-- `redTree1Parent` on `setRoot`. -/
@[simp] theorem redTree1Parent_setRoot (j : Fin n) :
    redTree1Parent S (RedVert.setRoot j) = RedVert.mainRoot := rfl
/-- `redTree1Parent` on `elemRoot`. -/
@[simp] theorem redTree1Parent_elemRoot (j : Fin n) (s : Fin 3) :
    redTree1Parent S (RedVert.elemRoot j s) = RedVert.setRoot j := rfl
/-- `redTree1Parent` on `elemSplit`. -/
@[simp] theorem redTree1Parent_elemSplit (j : Fin n) (s : Fin 3) :
    redTree1Parent S (RedVert.elemSplit j s) = RedVert.elemRoot j s := rfl
/-- `redTree1Parent` on `elemSplitLeaf`. -/
@[simp] theorem redTree1Parent_elemSplitLeaf (j : Fin n) (s : Fin 3) :
    redTree1Parent S (RedVert.elemSplitLeaf j s) = RedVert.elemSplit j s := rfl
/-- `redTree1Parent` on `elemLeaf`. -/
@[simp] theorem redTree1Parent_elemLeaf (j : Fin n) (s : Fin 3) (t : Fin (3 * k)) :
    redTree1Parent S (RedVert.elemLeaf j s t) =
      if t = S j s then RedVert.elemSplit j s else RedVert.elemRoot j s := rfl

/-- `redTree1Weight` on `topRoot`. -/
@[simp] theorem redTree1Weight_topRoot : redTree1Weight S RedVert.topRoot = 0 := rfl
/-- `redTree1Weight` on `mainRoot`. -/
@[simp] theorem redTree1Weight_mainRoot : redTree1Weight S RedVert.mainRoot = 1 := rfl
/-- `redTree1Weight` on `setRoot`. -/
@[simp] theorem redTree1Weight_setRoot (j : Fin n) :
    redTree1Weight S (RedVert.setRoot j) = 1 := rfl
/-- `redTree1Weight` on `elemRoot`. -/
@[simp] theorem redTree1Weight_elemRoot (j : Fin n) (s : Fin 3) :
    redTree1Weight S (RedVert.elemRoot j s) = 1 := rfl
/-- `redTree1Weight` on `elemSplit`. -/
@[simp] theorem redTree1Weight_elemSplit (j : Fin n) (s : Fin 3) :
    redTree1Weight S (RedVert.elemSplit j s) = (((S j s).1 + 1 : ℕ) : ℝ) := rfl
/-- `redTree1Weight` on `elemSplitLeaf`. -/
@[simp] theorem redTree1Weight_elemSplitLeaf (j : Fin n) (s : Fin 3) :
    redTree1Weight S (RedVert.elemSplitLeaf j s) = 1 := rfl
/-- `redTree1Weight` on `elemLeaf`. -/
@[simp] theorem redTree1Weight_elemLeaf (j : Fin n) (s : Fin 3) (t : Fin (3 * k)) :
    redTree1Weight S (RedVert.elemLeaf j s t) =
      if t = S j s then (((S j s).1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ) := rfl

/-- `redTree2Parent` on `topRoot`. -/
@[simp] theorem redTree2Parent_topRoot :
    redTree2Parent (k := k) (n := n) RedVert.topRoot = RedVert.topRoot := rfl
/-- `redTree2Parent` on `mainRoot`. -/
@[simp] theorem redTree2Parent_mainRoot :
    redTree2Parent (k := k) (n := n) RedVert.mainRoot = RedVert.topRoot := rfl
/-- `redTree2Parent` on `t2ElemRoot`. -/
@[simp] theorem redTree2Parent_t2ElemRoot (i : Fin (3 * k)) :
    redTree2Parent (k := k) (n := n) (RedVert.t2ElemRoot i) = RedVert.mainRoot := rfl
/-- `redTree2Parent` on `t2ElemSplit`. -/
@[simp] theorem redTree2Parent_t2ElemSplit (i : Fin (3 * k)) :
    redTree2Parent (k := k) (n := n) (RedVert.t2ElemSplit i) = RedVert.t2ElemRoot i := rfl
/-- `redTree2Parent` on `t2ElemSplitLeaf`. -/
@[simp] theorem redTree2Parent_t2ElemSplitLeaf (i : Fin (3 * k)) :
    redTree2Parent (k := k) (n := n) (RedVert.t2ElemSplitLeaf i) = RedVert.t2ElemSplit i := rfl
/-- `redTree2Parent` on `t2ElemLeaf`. -/
@[simp] theorem redTree2Parent_t2ElemLeaf (i t : Fin (3 * k)) :
    redTree2Parent (k := k) (n := n) (RedVert.t2ElemLeaf i t) =
      if t = i then RedVert.t2ElemSplit i else RedVert.t2ElemRoot i := rfl
/-- `redTree2Parent` on `t2DummyRoot`. -/
@[simp] theorem redTree2Parent_t2DummyRoot (d : Fin (n - k)) :
    redTree2Parent (k := k) (n := n) (RedVert.t2DummyRoot d) = RedVert.mainRoot := rfl
/-- `redTree2Parent` on `t2DummyElemRoot`. -/
@[simp] theorem redTree2Parent_t2DummyElemRoot (d : Fin (n - k)) (s : Fin 3) :
    redTree2Parent (k := k) (n := n) (RedVert.t2DummyElemRoot d s) = RedVert.t2DummyRoot d := rfl
/-- `redTree2Parent` on `t2DummyElemLeaf`. -/
@[simp] theorem redTree2Parent_t2DummyElemLeaf (d : Fin (n - k)) (s : Fin 3) (t : Fin (3 * k)) :
    redTree2Parent (k := k) (n := n) (RedVert.t2DummyElemLeaf d s t) =
      RedVert.t2DummyElemRoot d s := rfl

/-- `redTree2Weight` on `topRoot`. -/
@[simp] theorem redTree2Weight_topRoot :
    redTree2Weight (k := k) (n := n) RedVert.topRoot = 0 := rfl
/-- `redTree2Weight` on `mainRoot`. -/
@[simp] theorem redTree2Weight_mainRoot :
    redTree2Weight (k := k) (n := n) RedVert.mainRoot = 1 := rfl
/-- `redTree2Weight` on `t2ElemRoot`. -/
@[simp] theorem redTree2Weight_t2ElemRoot (i : Fin (3 * k)) :
    redTree2Weight (k := k) (n := n) (RedVert.t2ElemRoot i) = 1 := rfl
/-- `redTree2Weight` on `t2ElemSplit`. -/
@[simp] theorem redTree2Weight_t2ElemSplit (i : Fin (3 * k)) :
    redTree2Weight (k := k) (n := n) (RedVert.t2ElemSplit i) = ((i.1 + 1 : ℕ) : ℝ) := rfl
/-- `redTree2Weight` on `t2ElemSplitLeaf`. -/
@[simp] theorem redTree2Weight_t2ElemSplitLeaf (i : Fin (3 * k)) :
    redTree2Weight (k := k) (n := n) (RedVert.t2ElemSplitLeaf i) = 1 := rfl
/-- `redTree2Weight` on `t2ElemLeaf`. -/
@[simp] theorem redTree2Weight_t2ElemLeaf (i t : Fin (3 * k)) :
    redTree2Weight (k := k) (n := n) (RedVert.t2ElemLeaf i t) =
      if t = i then ((i.1 + 1 : ℕ) : ℝ) else (2 * (t.1 + 1) : ℝ) := rfl
/-- `redTree2Weight` on `t2DummyRoot`. -/
@[simp] theorem redTree2Weight_t2DummyRoot (d : Fin (n - k)) :
    redTree2Weight (k := k) (n := n) (RedVert.t2DummyRoot d) = 1 := rfl
/-- `redTree2Weight` on `t2DummyElemRoot`. -/
@[simp] theorem redTree2Weight_t2DummyElemRoot (d : Fin (n - k)) (s : Fin 3) :
    redTree2Weight (k := k) (n := n) (RedVert.t2DummyElemRoot d s) = 1 := rfl
/-- `redTree2Weight` on `t2DummyElemLeaf`. -/
@[simp] theorem redTree2Weight_t2DummyElemLeaf (d : Fin (n - k)) (s : Fin 3) (t : Fin (3 * k)) :
    redTree2Weight (k := k) (n := n) (RedVert.t2DummyElemLeaf d s t) = (2 * (t.1 + 1) : ℝ) := rfl

end RedTreeSimpAPI

end Papers.arxiv_2308_08484
