module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2305_01356.RealRAM

/-!
# Cost-Tracked Real-RAM AVL Tree Operations

This module equips `Cslib.DataStructure.AVLTree` with explicit Real-RAM operation-counted
wrappers (`RealRAM`) for insertion, deletion, predecessor (`≤`) and successor (`≥`) queries,
and in-order traversal parameterized by an arbitrary cost-tracked comparator
`cmp : α → α → RealRAM Ordering`.

These operations support the dynamic hyperbolic approximate nearest-neighbour data structure and
approximate closest-pair algorithm of Section 5 (`thm:applications`) of
`main.tex` (`arXiv:2305.01356`).

## Main definitions

* `avlInsertOp`, `avlEraseOp`: cost-tracked AVL insertion and deletion matching
  `AVLTree.insert` and `AVLTree.erase`.
* `avlPredLEOp`, `avlSuccGEOp`: cost-tracked greatest-element-`≤ x` and least-element-`≥ x`
  queries in an ordered AVL tree.
* `avlInOrderAuxOp`: linear-time in-order traversal producing a strictly sorted list.

## Main results

* `avlInsertOp_val`, `avlInsertOp_cost_le`, `avlEraseOp_val`, `avlEraseOp_cost_le`:
  exact equivalence with `Cslib.DataStructure.AVLTree` operations and `O(C · height)` cost.
* `avlPredLEOp_spec`, `avlPredLEOp_cost_le`, `avlSuccGEOp_spec`, `avlSuccGEOp_cost_le`:
  predecessor/successor correctness and `O(C · height)` cost.
* `pred_or_succ_mem_of_ordConnected`, `exists_adj_mem_of_ordConnected`:
  order-convexity consequences used to witness cell containment via predecessor/successor or
  adjacent in-order pairs.
-/

public section

open Cslib.DataStructure

namespace Papers.arxiv_2305_01356

/-! ### Shape-only AVL helpers (split-min, glue, in-order traversal) -/

section ShapeOps

variable {α : Type*}

/-- Cost-tracked version of `AVLTree.splitMin`. -/
def avlSplitMinOp (a : α) : AVLTree α → AVLTree α → RealRAM (α × AVLTree α)
  | .nil, r => ⟨(a, r), 1⟩
  | .node b _ ll lr, r =>
    RealRAM.bind (avlSplitMinOp b ll lr) fun res ↦ ⟨(res.1, AVLTree.balance a res.2 r), 10⟩

theorem avlSplitMinOp_val (a : α) (l r : AVLTree α) :
    (avlSplitMinOp a l r).val = AVLTree.splitMin a l r := by
  induction l generalizing a r with
  | nil => rfl
  | node b bh ll lr ihl _ =>
    simp only [avlSplitMinOp, AVLTree.splitMin, RealRAM.bind_val, ihl]

theorem avlSplitMinOp_cost_le (a : α) {l : AVLTree α} (hcl : l.HeightConsistent)
    (r : AVLTree α) : (avlSplitMinOp a l r).cost ≤ 10 * l.cachedHeight + 1 := by
  induction l generalizing a r with
  | nil => simp [avlSplitMinOp]
  | node b bh ll lr ihl _ =>
    obtain ⟨hh, hcll, _⟩ := hcl
    simp only [avlSplitMinOp, RealRAM.bind_cost, AVLTree.cachedHeight_node]
    have := ihl b hcll lr
    omega

/-- Cost-tracked version of `AVLTree.glue`. -/
def avlGlueOp (l : AVLTree α) : AVLTree α → RealRAM (AVLTree α)
  | .nil => ⟨l, 1⟩
  | .node b _ rl rr =>
    RealRAM.bind (avlSplitMinOp b rl rr) fun res ↦ ⟨AVLTree.balance res.1 l res.2, 10⟩

theorem avlGlueOp_val (l r : AVLTree α) :
    (avlGlueOp l r).val = AVLTree.glue l r := by
  cases r with
  | nil => rfl
  | node b _ rl rr => simp only [avlGlueOp, AVLTree.glue, RealRAM.bind_val, avlSplitMinOp_val]

theorem avlGlueOp_cost_le (l : AVLTree α) {r : AVLTree α} (hcr : r.HeightConsistent) :
    (avlGlueOp l r).cost ≤ 10 * r.cachedHeight + 1 := by
  cases r with
  | nil => simp [avlGlueOp]
  | node b rh rl rr =>
    obtain ⟨hh, hcrl, _⟩ := hcr
    simp only [avlGlueOp, RealRAM.bind_cost, AVLTree.cachedHeight_node]
    have := avlSplitMinOp_cost_le b hcrl rr
    omega

/-- Linear-time accumulator-based in-order traversal of an AVL tree. -/
def avlInOrderAuxOp : AVLTree α → List α → RealRAM (List α)
  | .nil, acc => ⟨acc, 1⟩
  | .node a _ l r, acc =>
    RealRAM.bind (avlInOrderAuxOp r acc) fun rList ↦
      RealRAM.tick 1 (avlInOrderAuxOp l (a :: rList))

theorem avlInOrderAuxOp_cost (t : AVLTree α) (acc : List α) :
    (avlInOrderAuxOp t acc).cost = 2 * t.numNodes + 1 := by
  induction t generalizing acc with
  | nil => simp [avlInOrderAuxOp]
  | node a h l r ihl ihr =>
    simp only [avlInOrderAuxOp, RealRAM.bind_cost, RealRAM.tick_cost, AVLTree.numNodes_node,
      ihr, ihl]
    omega

theorem avlInOrderAuxOp_val (t : AVLTree α) (acc : List α) :
    (avlInOrderAuxOp t acc).val = (avlInOrderAuxOp t []).val ++ acc := by
  induction t generalizing acc with
  | nil => simp [avlInOrderAuxOp]
  | node a h l r ihl ihr =>
    simp only [avlInOrderAuxOp, RealRAM.bind_val, RealRAM.tick_val]
    rw [ihr acc, ihl (a :: ((avlInOrderAuxOp r []).val ++ acc)),
      ihl (a :: (avlInOrderAuxOp r []).val)]
    simp [List.append_assoc]

theorem avlInOrderAuxOp_length (t : AVLTree α) :
    (avlInOrderAuxOp t []).val.length = t.numNodes := by
  induction t with
  | nil => simp [avlInOrderAuxOp]
  | node a h l r ihl ihr =>
    simp only [avlInOrderAuxOp, RealRAM.bind_val, RealRAM.tick_val, AVLTree.numNodes_node]
    rw [avlInOrderAuxOp_val l, List.length_append, List.length_cons, ihl, ihr]
    omega

end ShapeOps

/-! ### Order-dependent AVL operations and order-convexity lemmas -/

section OrderedOps

variable {α : Type*} [LinearOrder α]

/-- Cost-tracked AVL insertion using comparator `cmp`. -/
noncomputable def avlInsertOp (cmp : α → α → RealRAM Ordering) (x : α) :
    AVLTree α → RealRAM (AVLTree α)
  | .nil => ⟨AVLTree.mkNode x .nil .nil, 2⟩
  | .node a h l r =>
    RealRAM.bind (cmp x a) fun o ↦
      match o with
      | .lt => RealRAM.bind (avlInsertOp cmp x l) fun l' ↦ ⟨AVLTree.balance a l' r, 10⟩
      | .gt => RealRAM.bind (avlInsertOp cmp x r) fun r' ↦ ⟨AVLTree.balance a l r', 10⟩
      | .eq => ⟨.node a h l r, 1⟩

theorem avlInsertOp_val {cmp : α → α → RealRAM Ordering}
    (hcmp : ∀ u v, (cmp u v).val = compare u v) (x : α) (t : AVLTree α) :
    (avlInsertOp cmp x t).val = AVLTree.insert x t := by
  induction t with
  | nil => rfl
  | node a h l r ihl ihr =>
    simp only [avlInsertOp, AVLTree.insert, RealRAM.bind_val, hcmp]
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [compare_lt_iff_lt.mpr hlt]
      simp only [RealRAM.bind_val, hlt, ↓reduceIte, ihl]
    · rw [compare_eq_iff_eq.mpr rfl]
      simp only [lt_irrefl, ↓reduceIte]
    · rw [compare_gt_iff_gt.mpr hgt]
      simp only [RealRAM.bind_val, not_lt.mpr hgt.le, hgt, ↓reduceIte, ihr]

private theorem avlRecStep_le {C step extra base c0 sub h_sub h : ℕ}
    (hc0 : c0 ≤ C) (hextra : extra ≤ step) (hsub : sub ≤ (C + step) * h_sub + base)
    (h_le : h_sub + 1 ≤ h) :
    c0 + (sub + extra) ≤ (C + step) * h + base := by
  have hmul : (C + step) * (h_sub + 1) ≤ (C + step) * h := Nat.mul_le_mul_left (C + step) h_le
  linarith

private theorem avlLeafStep_le {C step base c0 leaf h : ℕ}
    (hc0 : c0 ≤ C) (hleaf : leaf ≤ base) (hh : 1 ≤ h) :
    c0 + leaf ≤ (C + step) * h + base := by
  have hmul : C + step ≤ (C + step) * h := Nat.le_mul_of_pos_right _ hh
  linarith

omit [LinearOrder α] in
theorem avlInsertOp_cost_le {cmp : α → α → RealRAM Ordering} {C : ℕ}
    (hcost : ∀ u v, (cmp u v).cost ≤ C) (x : α) {t : AVLTree α} (hc : t.HeightConsistent) :
    (avlInsertOp cmp x t).cost ≤ (C + 10) * t.cachedHeight + 2 := by
  induction t with
  | nil => simp [avlInsertOp]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlInsertOp, RealRAM.bind_cost, AVLTree.cachedHeight_node]
    cases (cmp x a).val with
    | lt => exact avlRecStep_le (hcost x a) le_rfl (ihl hcl) (by omega)
    | eq => exact avlLeafStep_le (hcost x a) (Nat.le_succ 1) (by omega)
    | gt => exact avlRecStep_le (hcost x a) le_rfl (ihr hcr) (by omega)

/-- Cost-tracked AVL deletion using comparator `cmp`. -/
noncomputable def avlEraseOp (cmp : α → α → RealRAM Ordering) (x : α) :
    AVLTree α → RealRAM (AVLTree α)
  | .nil => ⟨.nil, 1⟩
  | .node a _ l r =>
    RealRAM.bind (cmp x a) fun o ↦
      match o with
      | .lt => RealRAM.bind (avlEraseOp cmp x l) fun l' ↦ ⟨AVLTree.balance a l' r, 10⟩
      | .gt => RealRAM.bind (avlEraseOp cmp x r) fun r' ↦ ⟨AVLTree.balance a l r', 10⟩
      | .eq => avlGlueOp l r

theorem avlEraseOp_val {cmp : α → α → RealRAM Ordering}
    (hcmp : ∀ u v, (cmp u v).val = compare u v) (x : α) (t : AVLTree α) :
    (avlEraseOp cmp x t).val = AVLTree.erase x t := by
  induction t with
  | nil => rfl
  | node a h l r ihl ihr =>
    simp only [avlEraseOp, AVLTree.erase, RealRAM.bind_val, hcmp]
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [compare_lt_iff_lt.mpr hlt]
      simp only [RealRAM.bind_val, hlt, ↓reduceIte, ihl]
    · rw [compare_eq_iff_eq.mpr rfl]
      simp only [lt_irrefl, ↓reduceIte, avlGlueOp_val]
    · rw [compare_gt_iff_gt.mpr hgt]
      simp only [RealRAM.bind_val, not_lt.mpr hgt.le, hgt, ↓reduceIte, ihr]

omit [LinearOrder α] in
theorem avlEraseOp_cost_le {cmp : α → α → RealRAM Ordering} {C : ℕ}
    (hcost : ∀ u v, (cmp u v).cost ≤ C) (x : α) {t : AVLTree α} (hc : t.HeightConsistent) :
    (avlEraseOp cmp x t).cost ≤ (C + 10) * t.cachedHeight + 1 := by
  induction t with
  | nil => simp [avlEraseOp]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlEraseOp, RealRAM.bind_cost, AVLTree.cachedHeight_node]
    cases (cmp x a).val with
    | lt => exact avlRecStep_le (hcost x a) le_rfl (ihl hcl) (by omega)
    | eq =>
      have hgl : (avlGlueOp l r).cost ≤ (C + 10) * r.cachedHeight + 1 :=
        (avlGlueOp_cost_le l hcr).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
      have hmul : (C + 10) * (r.cachedHeight + 1) ≤ (C + 10) * h :=
        Nat.mul_le_mul_left (C + 10) (by omega)
      have hc0 := hcost x a
      linarith
    | gt => exact avlRecStep_le (hcost x a) le_rfl (ihr hcr) (by omega)

/-- Cost-tracked greatest-element-`≤ x` predecessor query in an AVL tree. -/
noncomputable def avlPredLEOp (cmp : α → α → RealRAM Ordering) (x : α) :
    AVLTree α → RealRAM (Option α)
  | .nil => ⟨none, 1⟩
  | .node a _ l r =>
    RealRAM.bind (cmp x a) fun o ↦
      match o with
      | .lt => RealRAM.tick 1 (avlPredLEOp cmp x l)
      | .eq => ⟨some a, 1⟩
      | .gt => RealRAM.bind (avlPredLEOp cmp x r) fun res ↦ ⟨res.or (some a), 2⟩

omit [LinearOrder α] in
theorem avlPredLEOp_cost_le {cmp : α → α → RealRAM Ordering} {C : ℕ}
    (hcost : ∀ u v, (cmp u v).cost ≤ C) (x : α) {t : AVLTree α} (hc : t.HeightConsistent) :
    (avlPredLEOp cmp x t).cost ≤ (C + 2) * t.cachedHeight + 1 := by
  induction t with
  | nil => simp [avlPredLEOp]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlPredLEOp, RealRAM.bind_cost, AVLTree.cachedHeight_node]
    cases (cmp x a).val with
    | lt =>
      simpa only [RealRAM.tick_cost] using
        avlRecStep_le (hcost x a) (by omega) (ihl hcl) (by omega)
    | eq => exact avlLeafStep_le (hcost x a) le_rfl (by omega)
    | gt => exact avlRecStep_le (hcost x a) le_rfl (ihr hcr) (by omega)

theorem avlPredLEOp_spec {cmp : α → α → RealRAM Ordering}
    (hcmp : ∀ u v, (cmp u v).val = compare u v) (x : α) {t : AVLTree α} (ho : t.Ordered) :
    match (avlPredLEOp cmp x t).val with
    | none => ∀ y ∈ t.elements, x < y
    | some m => m ∈ t.elements ∧ m ≤ x ∧ ∀ y ∈ t.elements, y ≤ x → y ≤ m := by
  induction t with
  | nil => simp [avlPredLEOp]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    simp only [avlPredLEOp, RealRAM.bind_val, hcmp]
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [compare_lt_iff_lt.mpr hlt]
      simp only [RealRAM.tick_val]
      have hl := ihl hol
      cases hres : (avlPredLEOp cmp x l).val with
      | none =>
        rw [hres] at hl
        intro y hy
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact hlt
        · exact hl y hyl
        · exact lt_trans hlt (ha_r y hyr)
      | some m =>
        rw [hres] at hl
        obtain ⟨hm_mem, hm_le, hm_max⟩ := hl
        refine ⟨AVLTree.mem_elements_node.mpr (Or.inr (Or.inl hm_mem)), hm_le, fun y hy hyx ↦ ?_⟩
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact absurd hyx (not_le.mpr hlt)
        · exact hm_max y hyl hyx
        · exact absurd hyx (not_le.mpr (lt_trans hlt (ha_r y hyr)))
    · rw [compare_eq_iff_eq.mpr rfl]
      exact ⟨AVLTree.mem_elements_node.mpr (Or.inl rfl), le_rfl, fun _ _ hyx ↦ hyx⟩
    · rw [compare_gt_iff_gt.mpr hgt]
      simp only [RealRAM.bind_val]
      have hr := ihr hor
      cases hres : (avlPredLEOp cmp x r).val with
      | none =>
        rw [hres] at hr
        simp only [Option.none_or]
        refine ⟨AVLTree.mem_elements_node.mpr (Or.inl rfl), hgt.le, fun y hy hyx ↦ ?_⟩
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact le_rfl
        · exact (hl_a y hyl).le
        · exact absurd hyx (not_le.mpr (hr y hyr))
      | some m =>
        rw [hres] at hr
        simp only [Option.some_or]
        obtain ⟨hm_mem, hm_le, hm_max⟩ := hr
        have ha_lt_m : a < m := ha_r m hm_mem
        refine ⟨AVLTree.mem_elements_node.mpr (Or.inr (Or.inr hm_mem)), hm_le, fun y hy hyx ↦ ?_⟩
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact ha_lt_m.le
        · exact (lt_trans (hl_a y hyl) ha_lt_m).le
        · exact hm_max y hyr hyx

/-- Cost-tracked least-element-`≥ x` successor query in an AVL tree. -/
noncomputable def avlSuccGEOp (cmp : α → α → RealRAM Ordering) (x : α) :
    AVLTree α → RealRAM (Option α)
  | .nil => ⟨none, 1⟩
  | .node a _ l r =>
    RealRAM.bind (cmp x a) fun o ↦
      match o with
      | .gt => RealRAM.tick 1 (avlSuccGEOp cmp x r)
      | .eq => ⟨some a, 1⟩
      | .lt => RealRAM.bind (avlSuccGEOp cmp x l) fun res ↦ ⟨res.or (some a), 2⟩

omit [LinearOrder α] in
theorem avlSuccGEOp_cost_le {cmp : α → α → RealRAM Ordering} {C : ℕ}
    (hcost : ∀ u v, (cmp u v).cost ≤ C) (x : α) {t : AVLTree α} (hc : t.HeightConsistent) :
    (avlSuccGEOp cmp x t).cost ≤ (C + 2) * t.cachedHeight + 1 := by
  induction t with
  | nil => simp [avlSuccGEOp]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlSuccGEOp, RealRAM.bind_cost, AVLTree.cachedHeight_node]
    cases (cmp x a).val with
    | lt => exact avlRecStep_le (hcost x a) le_rfl (ihl hcl) (by omega)
    | eq => exact avlLeafStep_le (hcost x a) le_rfl (by omega)
    | gt =>
      simpa only [RealRAM.tick_cost] using
        avlRecStep_le (hcost x a) (by omega) (ihr hcr) (by omega)

theorem avlSuccGEOp_spec {cmp : α → α → RealRAM Ordering}
    (hcmp : ∀ u v, (cmp u v).val = compare u v) (x : α) {t : AVLTree α} (ho : t.Ordered) :
    match (avlSuccGEOp cmp x t).val with
    | none => ∀ y ∈ t.elements, y < x
    | some m => m ∈ t.elements ∧ x ≤ m ∧ ∀ y ∈ t.elements, x ≤ y → m ≤ y := by
  induction t with
  | nil => simp [avlSuccGEOp]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    simp only [avlSuccGEOp, RealRAM.bind_val, hcmp]
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [compare_lt_iff_lt.mpr hlt]
      simp only [RealRAM.bind_val]
      have hl := ihl hol
      cases hres : (avlSuccGEOp cmp x l).val with
      | none =>
        rw [hres] at hl
        simp only [Option.none_or]
        refine ⟨AVLTree.mem_elements_node.mpr (Or.inl rfl), hlt.le, fun y hy hxy ↦ ?_⟩
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact le_rfl
        · exact absurd hxy (not_le.mpr (hl y hyl))
        · exact (ha_r y hyr).le
      | some m =>
        rw [hres] at hl
        simp only [Option.some_or]
        obtain ⟨hm_mem, hm_ge, hm_min⟩ := hl
        have hm_lt_a : m < a := hl_a m hm_mem
        refine ⟨AVLTree.mem_elements_node.mpr (Or.inr (Or.inl hm_mem)), hm_ge, fun y hy hxy ↦ ?_⟩
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact hm_lt_a.le
        · exact hm_min y hyl hxy
        · exact (lt_trans hm_lt_a (ha_r y hyr)).le
    · rw [compare_eq_iff_eq.mpr rfl]
      exact ⟨AVLTree.mem_elements_node.mpr (Or.inl rfl), le_rfl, fun _ _ hxy ↦ hxy⟩
    · rw [compare_gt_iff_gt.mpr hgt]
      simp only [RealRAM.tick_val]
      have hr := ihr hor
      cases hres : (avlSuccGEOp cmp x r).val with
      | none =>
        rw [hres] at hr
        intro y hy
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact hgt
        · exact lt_trans (hl_a y hyl) hgt
        · exact hr y hyr
      | some m =>
        rw [hres] at hr
        obtain ⟨hm_mem, hm_ge, hm_min⟩ := hr
        refine ⟨AVLTree.mem_elements_node.mpr (Or.inr (Or.inr hm_mem)), hm_ge, fun y hy hxy ↦ ?_⟩
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact absurd hxy (not_le.mpr hgt)
        · exact absurd hxy (not_le.mpr (lt_trans (hl_a y hyl) hgt))
        · exact hm_min y hyr hxy

/-- If an order-convex set `S` contains both `q` and some `a ∈ t.elements`, then either the
predecessor (`≤ q`) or the successor (`≥ q`) of `q` in `t` belongs to `S`. -/
theorem pred_or_succ_mem_of_ordConnected {cmp : α → α → RealRAM Ordering}
    (hcmp : ∀ u v, (cmp u v).val = compare u v) {t : AVLTree α} (ho : t.Ordered)
    {S : Set α} (hS : S.OrdConnected) {q a : α}
    (hq : q ∈ S) (ha : a ∈ S) (ha_mem : a ∈ t.elements) :
    (∃ m, (avlPredLEOp cmp q t).val = some m ∧ m ∈ t.elements ∧ m ∈ S) ∨
    (∃ m, (avlSuccGEOp cmp q t).val = some m ∧ m ∈ t.elements ∧ m ∈ S) := by
  rcases le_or_gt a q with hle | hgt
  · left
    have hpred := avlPredLEOp_spec hcmp q ho
    cases hres : (avlPredLEOp cmp q t).val with
    | none =>
      rw [hres] at hpred
      exact absurd (hpred a ha_mem) (not_lt.mpr hle)
    | some m =>
      rw [hres] at hpred
      obtain ⟨hm_mem, hm_le, hm_max⟩ := hpred
      exact ⟨m, rfl, hm_mem, hS.out ha hq ⟨hm_max a ha_mem hle, hm_le⟩⟩
  · right
    have hsucc := avlSuccGEOp_spec hcmp q ho
    cases hres : (avlSuccGEOp cmp q t).val with
    | none =>
      rw [hres] at hsucc
      exact absurd (hsucc a ha_mem) (not_lt.mpr hgt.le)
    | some m =>
      rw [hres] at hsucc
      obtain ⟨hm_mem, hm_ge, hm_min⟩ := hsucc
      exact ⟨m, rfl, hm_mem, hS.out hq ha ⟨hm_ge, hm_min a ha_mem hgt.le⟩⟩

theorem avlInOrderAuxOp_mem (t : AVLTree α) (x : α) :
    x ∈ (avlInOrderAuxOp t []).val ↔ x ∈ t.elements := by
  induction t with
  | nil => simp [avlInOrderAuxOp]
  | node a h l r ihl ihr =>
    simp only [avlInOrderAuxOp, RealRAM.bind_val, RealRAM.tick_val, AVLTree.mem_elements_node]
    rw [avlInOrderAuxOp_val l, List.mem_append, List.mem_cons, ihl, ihr]
    tauto

theorem avlInOrderAuxOp_pairwise {t : AVLTree α} (ho : t.Ordered) :
    List.Pairwise (· < ·) (avlInOrderAuxOp t []).val := by
  induction t with
  | nil => simp [avlInOrderAuxOp]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    simp only [avlInOrderAuxOp, RealRAM.bind_val, RealRAM.tick_val]
    rw [avlInOrderAuxOp_val l, List.pairwise_append]
    refine ⟨ihl hol, List.pairwise_cons.mpr ⟨fun y hy ↦ ha_r y ((avlInOrderAuxOp_mem r y).mp hy),
      ihr hor⟩, fun x hx y hy ↦ ?_⟩
    have hxa : x < a := hl_a x ((avlInOrderAuxOp_mem l x).mp hx)
    rcases List.mem_cons.mp hy with rfl | hyr
    · exact hxa
    · exact lt_trans hxa (ha_r y ((avlInOrderAuxOp_mem r y).mp hyr))

/-- If a strictly sorted list `L` contains two distinct elements `a, b` of an order-convex set `S`,
then `L` contains two adjacent distinct elements both belonging to `S`. -/
theorem exists_adj_mem_of_ordConnected {L : List α} (hpw : List.Pairwise (· < ·) L)
    {S : Set α} (hS : S.OrdConnected) {a b : α} (haL : a ∈ L) (hbL : b ∈ L)
    (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S) :
    ∃ (k : ℕ) (hk : k + 1 < L.length),
      L[k]'(by omega) ∈ S ∧ L[k + 1] ∈ S ∧ L[k]'(by omega) ≠ L[k + 1] := by
  wlog hlt : a < b generalizing a b
  · exact this hbL haL hab.symm hbS haS (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem haL
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hbL
  have hia_lt_ib : ia < ib := by
    by_contra hge
    have hle : ib ≤ ia := not_lt.mp hge
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (List.pairwise_iff_getElem.mp hpw ib ia hib hia hgt)
  have hk : ia + 1 < L.length := by omega
  have hstep_lt : L[ia] < L[ia + 1] :=
    List.pairwise_iff_getElem.mp hpw ia (ia + 1) hia hk (by omega)
  have hstep_le : L[ia + 1] ≤ L[ib] := by
    rcases eq_or_lt_of_le (show ia + 1 ≤ ib by omega) with heq | hlt'
    · subst heq; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpw (ia + 1) ib hk hib hlt').le
  exact ⟨ia, hk, haS, hS.out haS hbS ⟨hstep_lt.le, hstep_le⟩, ne_of_lt hstep_lt⟩

end OrderedOps

end Papers.arxiv_2305_01356
