module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.PatternAss
public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.Linarith


/-!
# BST Subtree-Rearrangement Model and Treap Representation (Section 3.1)

Formalization of the BST subtree-rearrangement model (`IsBST`, `IsTopSubtree`,
`hangingSubtrees`, `ValidBSTStep`, `IsValidBSTExecution`, `bstOpt`), priority-key Cartesian
trees (`treapAux`, `treapOf`), and grid-snapping preservation of arboral satisfaction.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

private noncomputable def boxPoints (P : Finset Point2) (x y : Point2) : Finset Point2 := by
  classical
  exact P.filter fun z ↦
    min (xCoord x) (xCoord y) ≤ xCoord z ∧ xCoord z ≤ max (xCoord x) (xCoord y) ∧
    min (yCoord x) (yCoord y) ≤ yCoord z ∧ yCoord z ≤ max (yCoord x) (yCoord y)

private theorem boxPoints_card_lt_left {P : Finset Point2} {x y r : Point2}
    (hy : y ∈ P) (hry : r ≠ y)
    (hxmin : min (xCoord x) (xCoord y) ≤ xCoord r) (hxmax : xCoord r ≤ max (xCoord x) (xCoord y))
    (hymin : min (yCoord x) (yCoord y) ≤ yCoord r) (hymax : yCoord r ≤ max (yCoord x) (yCoord y)) :
    (boxPoints P x r).card < (boxPoints P x y).card := by
  classical
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [boxPoints, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1,
      le_trans (le_min (min_le_left _ _) hxmin) hz.2.1,
      le_trans hz.2.2.1 (max_le (le_max_left _ _) hxmax),
      le_trans (le_min (min_le_left _ _) hymin) hz.2.2.2.1,
      le_trans hz.2.2.2.2 (max_le (le_max_left _ _) hymax)⟩
  · have hy_mem := hsub (Finset.mem_filter.mpr
      ⟨hy, min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩)
    simp only [boxPoints, Finset.mem_filter] at hy_mem
    rcases hy_mem with ⟨_, h1, h2, h3, h4⟩
    apply hry (point2_ext ?_ ?_)
    · rcases le_total (xCoord x) (xCoord y) with hle1 | hge1 <;>
        rcases le_total (xCoord x) (xCoord r) with hle2 | hge2
      · rw [min_eq_left hle1] at hxmin; rw [max_eq_right hle1] at hxmax
        rw [min_eq_left hle2] at h1; rw [max_eq_right hle2] at h2; linarith
      · rw [min_eq_left hle1] at hxmin; rw [max_eq_right hle1] at hxmax
        rw [min_eq_right hge2] at h1; rw [max_eq_left hge2] at h2; linarith
      · rw [min_eq_right hge1] at hxmin; rw [max_eq_left hge1] at hxmax
        rw [min_eq_left hle2] at h1; rw [max_eq_right hle2] at h2; linarith
      · rw [min_eq_right hge1] at hxmin; rw [max_eq_left hge1] at hxmax
        rw [min_eq_right hge2] at h1; rw [max_eq_left hge2] at h2; linarith
    · rcases le_total (yCoord x) (yCoord y) with hle1 | hge1 <;>
        rcases le_total (yCoord x) (yCoord r) with hle2 | hge2
      · rw [min_eq_left hle1] at hymin; rw [max_eq_right hle1] at hymax
        rw [min_eq_left hle2] at h3; rw [max_eq_right hle2] at h4; linarith
      · rw [min_eq_left hle1] at hymin; rw [max_eq_right hle1] at hymax
        rw [min_eq_right hge2] at h3; rw [max_eq_left hge2] at h4; linarith
      · rw [min_eq_right hge1] at hymin; rw [max_eq_left hge1] at hymax
        rw [min_eq_left hle2] at h3; rw [max_eq_right hle2] at h4; linarith
      · rw [min_eq_right hge1] at hymin; rw [max_eq_left hge1] at hymax
        rw [min_eq_right hge2] at h3; rw [max_eq_left hge2] at h4; linarith

private theorem boxPoints_card_lt_right {P : Finset Point2} {x y r : Point2}
    (hx : x ∈ P) (hrx : r ≠ x)
    (hxmin : min (xCoord x) (xCoord y) ≤ xCoord r) (hxmax : xCoord r ≤ max (xCoord x) (xCoord y))
    (hymin : min (yCoord x) (yCoord y) ≤ yCoord r) (hymax : yCoord r ≤ max (yCoord x) (yCoord y)) :
    (boxPoints P r y).card < (boxPoints P x y).card := by
  have hsym : ∀ a b : Point2, boxPoints P a b = boxPoints P b a := by
    intro a b; ext z; simp only [boxPoints, Finset.mem_filter, min_comm, max_comm]
  rw [hsym r y, hsym x y]
  exact boxPoints_card_lt_left hx hrx
    (by simpa [min_comm] using hxmin) (by simpa [max_comm] using hxmax)
    (by simpa [min_comm] using hymin) (by simpa [max_comm] using hymax)

/-- The finite set of keys stored in the internal nodes of a binary tree on `Fin n`. -/
def treeKeys {n : ℕ} : BinaryTree (Fin n) → Finset (Fin n)
  | .nil => ∅
  | .node v l r => insert v (treeKeys l ∪ treeKeys r)

@[simp]
theorem treeKeys_nil {n : ℕ} : treeKeys (.nil : BinaryTree (Fin n)) = ∅ := rfl

@[simp]
theorem treeKeys_node {n : ℕ} (v : Fin n) (l r : BinaryTree (Fin n)) :
    treeKeys (.node v l r) = insert v (treeKeys l ∪ treeKeys r) := rfl

/-- Binary search tree invariant on `BinaryTree (Fin n)`: every key in the left subtree is
strictly less than the root key, and every key in the right subtree is strictly greater. -/
def IsBST {n : ℕ} : BinaryTree (Fin n) → Prop
  | .nil => True
  | .node v l r =>
      (∀ u ∈ treeKeys l, u < v) ∧ (∀ w ∈ treeKeys r, v < w) ∧ IsBST l ∧ IsBST r

@[simp]
theorem isBST_nil {n : ℕ} : IsBST (.nil : BinaryTree (Fin n)) ↔ True := Iff.rfl

theorem isBST_node_iff {n : ℕ} (v : Fin n) (l r : BinaryTree (Fin n)) :
    IsBST (.node v l r) ↔
      (∀ u ∈ treeKeys l, u < v) ∧ (∀ w ∈ treeKeys r, v < w) ∧ IsBST l ∧ IsBST r := Iff.rfl

/-- `IsTopSubtree T S` holds when `S` induces a connected root-containing subtree of `T`
(or `S = ∅`). -/
def IsTopSubtree {n : ℕ} : BinaryTree (Fin n) → Finset (Fin n) → Prop
  | .nil, S => S = ∅
  | .node v l r, S =>
      S = ∅ ∨ (v ∈ S ∧ IsTopSubtree l (S ∩ treeKeys l) ∧ IsTopSubtree r (S ∩ treeKeys r))

@[simp]
theorem isTopSubtree_nil {n : ℕ} (S : Finset (Fin n)) :
    IsTopSubtree (.nil : BinaryTree (Fin n)) S ↔ S = ∅ := Iff.rfl

theorem isTopSubtree_node_iff {n : ℕ} (v : Fin n) (l r : BinaryTree (Fin n))
    (S : Finset (Fin n)) :
    IsTopSubtree (.node v l r) S ↔
      S = ∅ ∨ (v ∈ S ∧ IsTopSubtree l (S ∩ treeKeys l) ∧ IsTopSubtree r (S ∩ treeKeys r)) :=
  Iff.rfl

/-- The ordered list of subtrees of `T` hanging directly below the top subtree `S`. -/
def hangingSubtrees {n : ℕ} : BinaryTree (Fin n) → Finset (Fin n) → List (BinaryTree (Fin n))
  | .nil, _ => []
  | .node v l r, S =>
      if v ∈ S then
        hangingSubtrees l (S ∩ treeKeys l) ++ hangingSubtrees r (S ∩ treeKeys r)
      else
        [.node v l r]

@[simp]
theorem hangingSubtrees_nil {n : ℕ} (S : Finset (Fin n)) :
    hangingSubtrees (.nil : BinaryTree (Fin n)) S = [] := rfl

theorem hangingSubtrees_node {n : ℕ} (v : Fin n) (l r : BinaryTree (Fin n))
    (S : Finset (Fin n)) :
    hangingSubtrees (.node v l r) S =
      (if v ∈ S then
        hangingSubtrees l (S ∩ treeKeys l) ++ hangingSubtrees r (S ∩ treeKeys r)
      else
        [.node v l r]) := rfl

/-- One valid step in the BST subtree-rearrangement model (Section 3.1): `T` and `T'` are BSTs on
`Fin n`, `touched` is a connected root-containing subtree of both `T` and `T'` containing the
accessed key `x`, and all hanging subtrees outside `touched` remain unchanged. -/
def ValidBSTStep {n : ℕ} (T T' : BinaryTree (Fin n)) (x : Fin n)
    (touched : Finset (Fin n)) : Prop :=
  IsBST T ∧ IsBST T' ∧ treeKeys T = Finset.univ ∧ treeKeys T' = Finset.univ ∧
  x ∈ touched ∧ IsTopSubtree T touched ∧ IsTopSubtree T' touched ∧
  hangingSubtrees T touched = hangingSubtrees T' touched

/-- A valid BST execution serving `X : Fin m → Fin n` from initial BST `T₀`. -/
def IsValidBSTExecution {n m : ℕ} (X : Fin m → Fin n) (T₀ : BinaryTree (Fin n))
    (trees : Fin (m + 1) → BinaryTree (Fin n))
    (touched : Fin m → Finset (Fin n)) : Prop :=
  trees 0 = T₀ ∧
  ∀ t : Fin m, ValidBSTStep (trees t.castSucc) (trees t.succ) (X t) (touched t)

/-- Offline optimal BST cost `OPT(X)` for serving `X : Fin m → Fin n`: the minimum total number
of touched nodes `∑ t, (touched t).card` over all initial BSTs `T₀` and valid executions. -/
noncomputable def bstOpt (n m : ℕ) (X : Fin m → Fin n) : ℕ :=
  sInf { c : ℕ | ∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (m + 1) → BinaryTree (Fin n))
    (touched : Fin m → Finset (Fin n)),
    IsValidBSTExecution X T₀ trees touched ∧ ∑ t : Fin m, (touched t).card = c }

/-- Root key of a nonempty key set `S` minimizing `prio k * n + k.val`. -/
noncomputable def treapRoot {n : ℕ} (prio : Fin n → ℕ) {S : Finset (Fin n)}
    (hS : S.Nonempty) : Fin n :=
  Classical.choose (Finset.exists_mem_eq_inf' hS (fun k ↦ prio k * n + k.val))

theorem treapRoot_mem {n : ℕ} (prio : Fin n → ℕ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    treapRoot prio hS ∈ S :=
  (Classical.choose_spec (Finset.exists_mem_eq_inf' hS (fun k ↦ prio k * n + k.val))).1

theorem treapRoot_le {n : ℕ} (prio : Fin n → ℕ) {S : Finset (Fin n)} (hS : S.Nonempty)
    {z : Fin n} (hz : z ∈ S) :
    prio (treapRoot prio hS) * n + (treapRoot prio hS).val ≤ prio z * n + z.val :=
  (Classical.choose_spec (Finset.exists_mem_eq_inf' hS (fun k ↦ prio k * n + k.val))).2.symm ▸
    Finset.inf'_le (fun k ↦ prio k * n + k.val) hz

private theorem card_filter_lt_lt {n : ℕ} {S : Finset (Fin n)} {r : Fin n} (hr : r ∈ S) :
    (S.filter fun k ↦ k < r).card < S.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
    lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩

private theorem card_filter_gt_lt {n : ℕ} {S : Finset (Fin n)} {r : Fin n} (hr : r ∈ S) :
    (S.filter fun k ↦ r < k).card < S.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
    lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩

/-- Fuel-bounded recursive builder for a Cartesian tree (treap) on `S`. -/
noncomputable def treapAux {n : ℕ} (prio : Fin n → ℕ) :
    ℕ → Finset (Fin n) → BinaryTree (Fin n)
  | 0, _ => .nil
  | fuel + 1, S =>
    by
      classical
      exact if hS : S.Nonempty then
        let r := treapRoot prio hS
        .node r (treapAux prio fuel (S.filter fun k ↦ k < r))
          (treapAux prio fuel (S.filter fun k ↦ r < k))
      else .nil

/-- Cartesian tree (treap) on key set `S` ordered by priority `prio` (breaking ties by key). -/
@[simp]
theorem treapAux_zero {n : ℕ} (prio : Fin n → ℕ) (S : Finset (Fin n)) :
    treapAux prio 0 S = .nil := rfl

theorem treapAux_succ {n : ℕ} (prio : Fin n → ℕ) (fuel : ℕ) (S : Finset (Fin n)) :
    treapAux prio (fuel + 1) S =
      by
        classical
        exact if hS : S.Nonempty then
          let r := treapRoot prio hS
          .node r (treapAux prio fuel (S.filter fun k ↦ k < r))
            (treapAux prio fuel (S.filter fun k ↦ r < k))
        else .nil := rfl

/-- The unique treap on keys `S` ordered by priority function `prio`. -/
noncomputable def treapOf {n : ℕ} (prio : Fin n → ℕ) (S : Finset (Fin n)) :
    BinaryTree (Fin n) :=
  treapAux prio S.card S

theorem treapOf_def {n : ℕ} (prio : Fin n → ℕ) (S : Finset (Fin n)) :
    treapOf prio S = treapAux prio S.card S := rfl

theorem treeKeys_treapAux {n : ℕ} (prio : Fin n → ℕ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)), S.card ≤ fuel → treeKeys (treapAux prio fuel S) = S
  | 0, S, hfuel => by have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0; rfl
  | fuel + 1, S, hfuel => by
    classical
    simp only [treapAux]
    split_ifs with hS
    · have hr := treapRoot_mem prio hS
      have hL : (S.filter fun k ↦ k < treapRoot prio hS).card ≤ fuel := by
        have := card_filter_lt_lt hr; omega
      have hR : (S.filter fun k ↦ treapRoot prio hS < k).card ≤ fuel := by
        have := card_filter_gt_lt hr; omega
      simp only [treeKeys, treeKeys_treapAux prio fuel _ hL, treeKeys_treapAux prio fuel _ hR]
      ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      refine ⟨?_, fun hk ↦ ?_⟩
      · rintro (rfl | ⟨hk, _⟩ | ⟨hk, _⟩) <;> assumption
      · rcases lt_trichotomy k (treapRoot prio hS) with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hk, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hk, hgt⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS; rfl

theorem isBST_treapAux {n : ℕ} (prio : Fin n → ℕ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)), S.card ≤ fuel → IsBST (treapAux prio fuel S)
  | 0, _, _ => trivial
  | fuel + 1, S, hfuel => by
    classical
    simp only [treapAux]
    split_ifs with hS
    · have hr := treapRoot_mem prio hS
      have hL : (S.filter fun k ↦ k < treapRoot prio hS).card ≤ fuel := by
        have := card_filter_lt_lt hr; omega
      have hR : (S.filter fun k ↦ treapRoot prio hS < k).card ≤ fuel := by
        have := card_filter_gt_lt hr; omega
      simp only [IsBST, treeKeys_treapAux prio fuel _ hL, treeKeys_treapAux prio fuel _ hR,
        Finset.mem_filter]
      exact ⟨fun _ h ↦ h.2, fun _ h ↦ h.2,
        isBST_treapAux prio fuel _ hL, isBST_treapAux prio fuel _ hR⟩
    · trivial

private theorem treapAux_fuel_irrel {n : ℕ} (prio : Fin n → ℕ) :
    ∀ (fuel₁ fuel₂ : ℕ) (S : Finset (Fin n)), S.card ≤ fuel₁ → S.card ≤ fuel₂ →
      treapAux prio fuel₁ S = treapAux prio fuel₂ S
  | 0, _, S, h1, _ => by
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0; cases ‹ℕ› <;> rfl
  | _ + 1, 0, S, _, h2 => by
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0; rfl
  | fuel₁ + 1, fuel₂ + 1, S, h1, h2 => by
    classical
    simp only [treapAux]; split_ifs with hS
    · have hr := treapRoot_mem prio hS
      have hL1 : (S.filter fun k ↦ k < treapRoot prio hS).card ≤ fuel₁ := by
        have := card_filter_lt_lt hr; omega
      have hL2 : (S.filter fun k ↦ k < treapRoot prio hS).card ≤ fuel₂ := by
        have := card_filter_lt_lt hr; omega
      have hR1 : (S.filter fun k ↦ treapRoot prio hS < k).card ≤ fuel₁ := by
        have := card_filter_gt_lt hr; omega
      have hR2 : (S.filter fun k ↦ treapRoot prio hS < k).card ≤ fuel₂ := by
        have := card_filter_gt_lt hr; omega
      rw [treapAux_fuel_irrel prio fuel₁ fuel₂ _ hL1 hL2,
        treapAux_fuel_irrel prio fuel₁ fuel₂ _ hR1 hR2]
    · rfl

private theorem treapAux_eq_of_agree {n : ℕ} {prio₁ prio₂ : Fin n → ℕ} :
    ∀ (fuel : ℕ) (S : Finset (Fin n)), S.card ≤ fuel →
      (∀ k ∈ S, prio₁ k = prio₂ k) → treapAux prio₁ fuel S = treapAux prio₂ fuel S
  | 0, S, hfuel, _ => by have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0; rfl
  | fuel + 1, S, hfuel, hagree => by
    classical
    simp only [treapAux]; split_ifs with hS
    · have hr₁ := treapRoot_mem prio₁ hS; have hr₂ := treapRoot_mem prio₂ hS
      have hle1 := treapRoot_le prio₁ hS hr₂; have hle2 := treapRoot_le prio₂ hS hr₁
      rw [hagree _ hr₁, hagree _ hr₂] at hle1
      have hlt1 := (treapRoot prio₁ hS).isLt; have hlt2 := (treapRoot prio₂ hS).isLt
      have heq_nat : prio₂ (treapRoot prio₁ hS) * n + (treapRoot prio₁ hS).val =
          prio₂ (treapRoot prio₂ hS) * n + (treapRoot prio₂ hS).val := by omega
      have hval_eq : (treapRoot prio₁ hS).val = (treapRoot prio₂ hS).val := by
        have hmod := congrArg (· % n) heq_nat
        simpa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hmod
      have hr_eq : treapRoot prio₁ hS = treapRoot prio₂ hS := Fin.ext hval_eq
      have hL : (S.filter fun k ↦ k < treapRoot prio₁ hS).card ≤ fuel := by
        have := card_filter_lt_lt hr₁; omega
      have hR : (S.filter fun k ↦ treapRoot prio₁ hS < k).card ≤ fuel := by
        have := card_filter_gt_lt hr₁; omega
      rw [treapAux_eq_of_agree fuel _ hL (fun k hk ↦ hagree k (Finset.mem_filter.mp hk).1),
        treapAux_eq_of_agree fuel _ hR (fun k hk ↦ hagree k (Finset.mem_filter.mp hk).1), hr_eq]
    · rfl

/-- `u` is an ancestor of `v` (including `u = v`) in the binary tree `t`. -/
def isAncestorIn {n : ℕ} (u v : Fin n) : BinaryTree (Fin n) → Prop
  | .nil => False
  | .node r l r' =>
      (u = r ∧ v ∈ treeKeys (.node r l r')) ∨ isAncestorIn u v l ∨ isAncestorIn u v r'

@[simp]
theorem isAncestorIn_nil {n : ℕ} (u v : Fin n) : isAncestorIn u v .nil ↔ False := Iff.rfl

theorem isAncestorIn_node_iff {n : ℕ} (u v r : Fin n) (l r' : BinaryTree (Fin n)) :
    isAncestorIn u v (.node r l r') ↔
      (u = r ∧ v ∈ treeKeys (.node r l r')) ∨ isAncestorIn u v l ∨ isAncestorIn u v r' :=
  Iff.rfl

theorem isAncestorIn_mem_treeKeys {n : ℕ} :
    ∀ {T : BinaryTree (Fin n)} (u v : Fin n), isAncestorIn u v T → v ∈ treeKeys T
  | .nil, _, _, h => absurd h id
  | .node _ l r', _, _, h => by
    simp only [isAncestorIn] at h
    rcases h with ⟨_, hv⟩ | hL | hR
    · exact hv
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (isAncestorIn_mem_treeKeys _ _ hL))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (isAncestorIn_mem_treeKeys _ _ hR))

private theorem isAncestorIn_left_mem_treeKeys {n : ℕ} :
    ∀ {T : BinaryTree (Fin n)} {u v : Fin n}, isAncestorIn u v T → u ∈ treeKeys T
  | .nil, _, _, h => absurd h id
  | .node _ l r', _, _, h => by
    simp only [isAncestorIn] at h
    rcases h with ⟨rfl, _⟩ | hL | hR
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (isAncestorIn_left_mem_treeKeys hL))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (isAncestorIn_left_mem_treeKeys hR))

theorem isAncestorIn_self {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) {v : Fin n}, v ∈ treeKeys T → isAncestorIn v v T
  | .nil, _, hv => absurd hv (Finset.notMem_empty _)
  | .node r l r', v, hv => by
    simp only [isAncestorIn]
    by_cases hvr : v = r
    · exact Or.inl ⟨hvr, hv⟩
    · simp only [treeKeys, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hvL | hvR
      · exact absurd rfl hvr
      · exact Or.inr (Or.inl (isAncestorIn_self l hvL))
      · exact Or.inr (Or.inr (isAncestorIn_self r' hvR))

theorem isAncestorIn_trans {n : ℕ} :
    ∀ {T : BinaryTree (Fin n)} {u v w : Fin n},
      IsBST T → isAncestorIn u v T → isAncestorIn v w T → isAncestorIn u w T
  | .nil, _, _, _, _, h1, _ => absurd h1 id
  | .node r l r', u, v, w, hbst, h1, h2 => by
    simp only [isAncestorIn] at h1 h2 ⊢
    rcases h1 with ⟨rfl, _⟩ | h1L | h1R
    · exact Or.inl ⟨rfl, isAncestorIn_mem_treeKeys _ _ h2⟩
    · have hvL := isAncestorIn_mem_treeKeys _ _ h1L
      rcases h2 with ⟨rfl, _⟩ | h2L | h2R
      · exact absurd (hbst.1 v hvL) (lt_irrefl v)
      · exact Or.inr (Or.inl (isAncestorIn_trans hbst.2.2.1 h1L h2L))
      · exact absurd (lt_trans (hbst.1 v hvL) (hbst.2.1 v (isAncestorIn_left_mem_treeKeys h2R)))
          (lt_irrefl v)
    · have hvR := isAncestorIn_mem_treeKeys _ _ h1R
      rcases h2 with ⟨rfl, _⟩ | h2L | h2R
      · exact absurd (hbst.2.1 v hvR) (lt_irrefl v)
      · exact absurd (lt_trans (hbst.1 v (isAncestorIn_left_mem_treeKeys h2L)) (hbst.2.1 v hvR))
          (lt_irrefl v)
      · exact Or.inr (Or.inr (isAncestorIn_trans hbst.2.2.2 h1R h2R))

theorem isAncestorIn_heap {n : ℕ} (prio : Fin n → ℕ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (u v : Fin n), S.card ≤ fuel →
      isAncestorIn u v (treapAux prio fuel S) →
      u ∈ S ∧ v ∈ S ∧ prio u * n + u.val ≤ prio v * n + v.val
  | 0, S, _, _, hfuel, hanc => by
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0
    simp at hanc
  | fuel + 1, S, u, v, hfuel, hanc => by
    classical
    simp only [treapAux] at hanc; split_ifs at hanc with hS
    · have hr := treapRoot_mem prio hS
      have hL : (S.filter fun k ↦ k < treapRoot prio hS).card ≤ fuel := by
        have := card_filter_lt_lt hr; omega
      have hR : (S.filter fun k ↦ treapRoot prio hS < k).card ≤ fuel := by
        have := card_filter_gt_lt hr; omega
      rcases hanc with ⟨rfl, hv⟩ | hancL | hancR
      · have hvS : v ∈ S := by
          simp only [treeKeys, treeKeys_treapAux prio fuel _ hL, treeKeys_treapAux prio fuel _ hR,
            Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with rfl | h | h
          · exact hr
          · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        exact ⟨hr, hvS, treapRoot_le prio hS hvS⟩
      · rcases isAncestorIn_heap prio fuel _ u v hL hancL with ⟨huL, hvL, hle⟩
        exact ⟨(Finset.mem_filter.mp huL).1, (Finset.mem_filter.mp hvL).1, hle⟩
      · rcases isAncestorIn_heap prio fuel _ u v hR hancR with ⟨huR, hvR, hle⟩
        exact ⟨(Finset.mem_filter.mp huR).1, (Finset.mem_filter.mp hvR).1, hle⟩
    · simp [isAncestorIn] at hanc

theorem isAncestorIn_of_interval_min {n : ℕ} (prio : Fin n → ℕ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (u v : Fin n), S.card ≤ fuel → u ∈ S → v ∈ S →
      (∀ z ∈ S, min u v ≤ z → z ≤ max u v → prio u * n + u.val ≤ prio z * n + z.val) →
      isAncestorIn u v (treapAux prio fuel S)
  | 0, S, _, _, hfuel, hu, _, _ => by
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0
    exact absurd hu (Finset.notMem_empty _)
  | fuel + 1, S, u, v, hfuel, hu, hv, hmin => by
    classical
    have hS : S.Nonempty := ⟨u, hu⟩
    simp only [treapAux, hS, ↓reduceDIte, isAncestorIn]
    set r := treapRoot prio hS with hr_def
    have hr : r ∈ S := hr_def ▸ treapRoot_mem prio hS
    have hL : (S.filter fun k ↦ k < r).card ≤ fuel := by have := card_filter_lt_lt hr; omega
    have hR : (S.filter fun k ↦ r < k).card ≤ fuel := by have := card_filter_gt_lt hr; omega
    by_cases hru : r = u
    · left; refine ⟨hru.symm, ?_⟩
      simp only [treeKeys, treeKeys_treapAux prio fuel _ hL,
        treeKeys_treapAux prio fuel _ hR, Finset.mem_insert, Finset.mem_union]
      rcases lt_trichotomy v r with hlt | rfl | hgt
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hv, hlt⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hv, hgt⟩))
    · by_cases hbet : min u v ≤ r ∧ r ≤ max u v
      · exfalso
        have hle1 := hmin r hr hbet.1 hbet.2
        have hle2 : prio r * n + r.val ≤ prio u * n + u.val := hr_def ▸ treapRoot_le prio hS hu
        have hult := u.isLt; have hrlt := r.isLt
        have heq_nat : prio u * n + u.val = prio r * n + r.val := by omega
        have hval_eq : r.val = u.val := by
          have hmod := congrArg (· % n) heq_nat.symm
          simpa [Nat.mod_eq_of_lt hult, Nat.mod_eq_of_lt hrlt] using hmod
        exact hru (Fin.ext hval_eq)
      · right
        have hmin_ne : min u v ≠ r := by
          rcases le_total u v with h1 | h2
          · rw [min_eq_left h1]; exact Ne.symm hru
          · rw [min_eq_right h2]; intro hvr; subst hvr
            rw [min_eq_right h2, max_eq_left h2] at hbet; exact hbet ⟨le_rfl, h2⟩
        rcases lt_or_gt_of_ne hmin_ne with hlt_min | hgt_min
        · have hgt_max : max u v < r := by
            by_contra hle_max; push Not at hle_max; exact hbet ⟨le_of_lt hlt_min, hle_max⟩
          left
          exact isAncestorIn_of_interval_min prio fuel _ u v hL
            (Finset.mem_filter.mpr ⟨hu, lt_of_le_of_lt (le_max_left u v) hgt_max⟩)
            (Finset.mem_filter.mpr ⟨hv, lt_of_le_of_lt (le_max_right u v) hgt_max⟩)
            (fun z hz h1 h2 ↦ hmin z (Finset.mem_filter.mp hz).1 h1 h2)
        · right
          exact isAncestorIn_of_interval_min prio fuel _ u v hR
            (Finset.mem_filter.mpr ⟨hu, lt_of_lt_of_le hgt_min (min_le_left u v)⟩)
            (Finset.mem_filter.mpr ⟨hv, lt_of_lt_of_le hgt_min (min_le_right u v)⟩)
            (fun z hz h1 h2 ↦ hmin z (Finset.mem_filter.mp hz).1 h1 h2)

theorem isTopSubtree_treapAux {n : ℕ} (prio : Fin n → ℕ) :
    ∀ (fuel : ℕ) (S U : Finset (Fin n)), S.card ≤ fuel → U ⊆ S →
      (∀ u v, v ∈ U → isAncestorIn u v (treapAux prio fuel S) → u ∈ U) →
      IsTopSubtree (treapAux prio fuel S) U
  | 0, S, U, hfuel, hUS, _ => by
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0
    have hU0 : U = ∅ := Finset.subset_empty.mp hUS; subst hU0; rfl
  | fuel + 1, S, U, hfuel, hUS, hup => by
    classical
    simp only [treapAux]; split_ifs with hS
    · simp only [IsTopSubtree]
      by_cases hU : U = ∅
      · exact Or.inl hU
      · right
        obtain ⟨v, hvU⟩ := Finset.nonempty_iff_ne_empty.mpr hU
        set r := treapRoot prio hS with hr_def
        have hr : r ∈ S := hr_def ▸ treapRoot_mem prio hS
        have hL : (S.filter fun k ↦ k < r).card ≤ fuel := by have := card_filter_lt_lt hr; omega
        have hR : (S.filter fun k ↦ r < k).card ≤ fuel := by have := card_filter_gt_lt hr; omega
        have hrU : r ∈ U := by
          apply hup r v hvU
          simp only [treapAux, hS, ↓reduceDIte, isAncestorIn]
          left; refine ⟨rfl, ?_⟩
          simp only [treeKeys, ← hr_def, treeKeys_treapAux prio fuel _ hL,
            treeKeys_treapAux prio fuel _ hR, Finset.mem_insert, Finset.mem_union]
          rcases lt_trichotomy v r with hlt | rfl | hgt
          · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hUS hvU, hlt⟩))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hUS hvU, hgt⟩))
        rw [treeKeys_treapAux prio fuel _ hL, treeKeys_treapAux prio fuel _ hR]
        refine ⟨hrU,
          isTopSubtree_treapAux prio fuel _ _ hL Finset.inter_subset_right ?_,
          isTopSubtree_treapAux prio fuel _ _ hR Finset.inter_subset_right ?_⟩
        · intro u w hw hanc
          refine Finset.mem_inter.mpr ⟨hup u w (Finset.mem_inter.mp hw).1 ?_,
            (isAncestorIn_heap prio fuel _ u w hL hanc).1⟩
          simp only [treapAux, hS, ↓reduceDIte, isAncestorIn]; exact Or.inr (Or.inl hanc)
        · intro u w hw hanc
          refine Finset.mem_inter.mpr ⟨hup u w (Finset.mem_inter.mp hw).1 ?_,
            (isAncestorIn_heap prio fuel _ u w hR hanc).1⟩
          simp only [treapAux, hS, ↓reduceDIte, isAncestorIn]; exact Or.inr (Or.inr hanc)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
      have hU0 : U = ∅ := Finset.subset_empty.mp hUS; subst hU0; rfl

private noncomputable def blockPartition {n : ℕ} :
    ℕ → Finset (Fin n) → Finset (Fin n) → List (Finset (Fin n))
  | 0, _, _ => []
  | fuel + 1, S, U =>
    by
      classical
      exact if hU : U.Nonempty then
        let r := U.min' hU
        let L := S.filter fun k ↦ k < r
        (if L.Nonempty then [L] else []) ++
          blockPartition fuel (S.filter fun k ↦ r < k) (U.erase r)
      else if S.Nonempty then [S] else []

private theorem blockPartition_fuel_irrel {n : ℕ} :
    ∀ (fuel₁ fuel₂ : ℕ) (S U : Finset (Fin n)), U.card < fuel₁ → U.card < fuel₂ →
      blockPartition fuel₁ S U = blockPartition fuel₂ S U
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | fuel₁ + 1, fuel₂ + 1, S, U, h1, h2 => by
    classical
    simp only [blockPartition]; split_ifs with hU <;> try rfl
    all_goals
      have hcard := Finset.card_erase_lt_of_mem (Finset.min'_mem U hU)
      rw [blockPartition_fuel_irrel fuel₁ fuel₂ _ _ (by omega) (by omega)]

private theorem blockPartition_split {n : ℕ} :
    ∀ (m fuel : ℕ) (S U : Finset (Fin n)), U.card = m → U.card < fuel → U ⊆ S →
      ∀ r ∈ U, blockPartition fuel S U =
        blockPartition fuel (S.filter fun k ↦ k < r) (U ∩ S.filter fun k ↦ k < r) ++
        blockPartition fuel (S.filter fun k ↦ r < k) (U ∩ S.filter fun k ↦ r < k)
  | 0, _, _, U, hU0, _, _, r, hrU => by
    have : U = ∅ := Finset.card_eq_zero.mp hU0; subst this
    exact absurd hrU (Finset.notMem_empty _)
  | m + 1, 0, _, _, _, hfuel, _, _, _ => by omega
  | m + 1, fuel + 1, S, U, hUcard, hfuel, hUS, r, hrU => by
    classical
    have hU : U.Nonempty := ⟨r, hrU⟩
    let r₀ := U.min' hU
    have hr₀_mem : r₀ ∈ U := Finset.min'_mem U hU
    have hr₀_le : r₀ ≤ r := Finset.min'_le U r hrU
    rcases eq_or_lt_of_le hr₀_le with hr_eq | hr_lt
    · have hr₀_eq : U.min' hU = r := hr_eq
      have hUL : U ∩ S.filter (fun k ↦ k < r) = ∅ := by
        ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty,
          iff_false, not_and]
        exact fun hkU _ hlt ↦ not_lt.mpr (hr₀_eq ▸ Finset.min'_le U k hkU) hlt
      have hUR : U ∩ S.filter (fun k ↦ r < k) = U.erase r := by
        ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hkU, _, hgt⟩ ↦ ⟨ne_of_gt hgt, hkU⟩,
          fun ⟨hkne, hkU⟩ ↦
            ⟨hkU, hUS hkU, lt_of_le_of_ne (hr₀_eq ▸ Finset.min'_le U k hkU) hkne.symm⟩⟩
      have hcard_er_fuel : (U.erase r).card < fuel := by
        rw [Finset.card_erase_of_mem hrU, hUcard]; omega
      rw [hUL, hUR]
      have hL_empty : ¬ (∅ : Finset (Fin n)).Nonempty := Finset.not_nonempty_empty
      conv_lhs => simp only [blockPartition, hU, ↓reduceDIte, hr₀_eq]
      conv_rhs => lhs; simp only [blockPartition, hL_empty, ↓reduceDIte]
      rw [blockPartition_fuel_irrel fuel (fuel + 1) _ _ hcard_er_fuel (by omega)]
    · have hr_er : r ∈ U.erase r₀ := Finset.mem_erase.mpr ⟨ne_of_gt hr_lt, hrU⟩
      have hcard_er : (U.erase r₀).card = m := by
        rw [Finset.card_erase_of_mem hr₀_mem, hUcard]; omega
      have ih_er := blockPartition_split m fuel (S.filter fun k ↦ r₀ < k) (U.erase r₀)
        hcard_er (by omega)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨hUS (Finset.mem_of_mem_erase hk),
          lt_of_le_of_ne (Finset.min'_le U k (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk).symm⟩) r hr_er
      have hleft_U : (U ∩ S.filter fun k ↦ k < r).Nonempty :=
        ⟨r₀, Finset.mem_inter.mpr ⟨hr₀_mem, Finset.mem_filter.mpr ⟨hUS hr₀_mem, hr_lt⟩⟩⟩
      have hmin_left : (U ∩ S.filter fun k ↦ k < r).min' hleft_U = r₀ :=
        le_antisymm (Finset.min'_le _ r₀ (Finset.mem_inter.mpr
          ⟨hr₀_mem, Finset.mem_filter.mpr ⟨hUS hr₀_mem, hr_lt⟩⟩))
          (Finset.min'_le _ _ (Finset.mem_inter.mp (Finset.min'_mem _ hleft_U)).1)
      have hfilt1 :
          (S.filter fun k ↦ k < r).filter (fun k ↦ k < r₀) = S.filter (fun k ↦ k < r₀) := by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, lt_trans h.2 hr_lt⟩, h.2⟩⟩
      have hfilt2 : (S.filter fun k ↦ k < r).filter (fun k ↦ r₀ < k) =
          (S.filter fun k ↦ r₀ < k).filter (fun k ↦ k < r) := by
        ext k; simp only [Finset.mem_filter]; tauto
      have hfilt3 : (U ∩ S.filter fun k ↦ k < r).erase r₀ =
          U.erase r₀ ∩ (S.filter fun k ↦ r₀ < k).filter (fun k ↦ k < r) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨hkne, hkU, hkS, hkr⟩ ↦
          ⟨⟨hkne, hkU⟩, ⟨hkS, lt_of_le_of_ne (Finset.min'_le U k hkU) hkne.symm⟩, hkr⟩,
          fun ⟨⟨hkne, hkU⟩, ⟨hkS, _⟩, hkr⟩ ↦ ⟨hkne, hkU, hkS, hkr⟩⟩
      have hfilt4 :
          (S.filter fun k ↦ r₀ < k).filter (fun k ↦ r < k) = S.filter (fun k ↦ r < k) := by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, lt_trans hr_lt h.2⟩, h.2⟩⟩
      have hfilt5 : U.erase r₀ ∩ (S.filter fun k ↦ r₀ < k).filter (fun k ↦ r < k) =
          U ∩ S.filter (fun k ↦ r < k) := by
        ext k; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun ⟨⟨_, hkU⟩, ⟨hkS, _⟩, hkr⟩ ↦ ⟨hkU, hkS, hkr⟩,
          fun ⟨hkU, hkS, hkr⟩ ↦
            ⟨⟨ne_of_gt (lt_trans hr_lt hkr), hkU⟩, ⟨hkS, lt_trans hr_lt hkr⟩, hkr⟩⟩
      have hcard_left : ((U ∩ S.filter fun k ↦ k < r).erase r₀).card < fuel := by
        have h1 := Finset.card_erase_lt_of_mem (hmin_left ▸ Finset.min'_mem _ hleft_U)
        have h2 := Finset.card_le_card
          (Finset.inter_subset_left (s₁ := U) (s₂ := S.filter fun k ↦ k < r))
        omega
      have hcard_right : (U ∩ S.filter fun k ↦ r < k).card < fuel := by
        have h1 : (U ∩ S.filter fun k ↦ r < k).card < U.card :=
          Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsub ↦
            not_lt.mpr hr₀_le (Finset.mem_filter.mp (Finset.mem_inter.mp (hsub hr₀_mem)).2).2⟩
        omega
      conv_lhs => simp only [blockPartition, hU, ↓reduceDIte]
      rw [ih_er]
      have hbp_left :
          blockPartition (fuel + 1) (S.filter fun k ↦ k < r) (U ∩ S.filter fun k ↦ k < r) =
          (if (S.filter fun k ↦ k < r₀).Nonempty then [S.filter fun k ↦ k < r₀] else []) ++
            blockPartition fuel ((S.filter fun k ↦ r₀ < k).filter fun k ↦ k < r)
              (U.erase r₀ ∩ (S.filter fun k ↦ r₀ < k).filter fun k ↦ k < r) := by
        simp only [blockPartition, hleft_U, ↓reduceDIte, hmin_left, hfilt1, hfilt2, hfilt3]
      rw [hfilt5, hfilt4,
        blockPartition_fuel_irrel fuel (fuel + 1) _ _ hcard_right (by omega)]
      change (if (S.filter fun k ↦ k < r₀).Nonempty then [S.filter fun k ↦ k < r₀] else []) ++
          (blockPartition fuel ((S.filter fun k ↦ r₀ < k).filter fun k ↦ k < r)
            (U.erase r₀ ∩ (S.filter fun k ↦ r₀ < k).filter fun k ↦ k < r) ++
          blockPartition (fuel + 1) (S.filter fun k ↦ r < k) (U ∩ S.filter fun k ↦ r < k)) = _
      rw [← List.append_assoc, ← hbp_left]

theorem hangingSubtrees_treapAux_eq_of_agree {n : ℕ} {prio₁ prio₂ : Fin n → ℕ}
    (S U : Finset (Fin n)) (hUS : U ⊆ S)
    (hup₁ : ∀ u v, v ∈ U → isAncestorIn u v (treapOf prio₁ S) → u ∈ U)
    (hup₂ : ∀ u v, v ∈ U → isAncestorIn u v (treapOf prio₂ S) → u ∈ U)
    (hagree : ∀ k ∈ S, k ∉ U → prio₁ k = prio₂ k) :
    hangingSubtrees (treapOf prio₁ S) U = hangingSubtrees (treapOf prio₂ S) U := by
  have hblocks : ∀ (prio : Fin n → ℕ) (fuel : ℕ) (S' U' : Finset (Fin n)),
      S'.card ≤ fuel → U' ⊆ S' →
      (∀ u v, v ∈ U' → isAncestorIn u v (treapAux prio fuel S') → u ∈ U') →
      hangingSubtrees (treapAux prio fuel S') U' =
        (blockPartition (n + 2) S' U').map (fun I ↦ treapOf prio I) := by
    intro prio fuel
    induction fuel with
    | zero =>
      intro S' U' hfuel hU'S' _
      have h0 : S' = ∅ := Finset.card_eq_zero.mp (by omega); subst h0
      have hU0 : U' = ∅ := Finset.subset_empty.mp hU'S'; subst hU0
      simp [treapAux, blockPartition]
    | succ fuel ih =>
      intro S' U' hfuel hU'S' hup'
      classical
      have hUcard : U'.card < n + 2 := by
        have := Finset.card_le_univ U'; rw [Fintype.card_fin] at this; omega
      simp only [treapAux]; split_ifs with hS'
      · set r := treapRoot prio hS' with hr_def
        have hr : r ∈ S' := hr_def ▸ treapRoot_mem prio hS'
        have hL : (S'.filter fun k ↦ k < r).card ≤ fuel := by have := card_filter_lt_lt hr; omega
        have hR : (S'.filter fun k ↦ r < k).card ≤ fuel := by have := card_filter_gt_lt hr; omega
        simp only [hangingSubtrees]; split_ifs with hrU
        · rw [treeKeys_treapAux prio fuel _ hL, treeKeys_treapAux prio fuel _ hR,
            blockPartition_split U'.card (n + 2) S' U' rfl hUcard hU'S' r hrU, List.map_append]
          congr 1
          · exact ih _ _ hL Finset.inter_subset_right (fun u w hw hanc ↦
              Finset.mem_inter.mpr ⟨hup' u w (Finset.mem_inter.mp hw).1 (by
                simp only [treapAux, hS', ↓reduceDIte, isAncestorIn]; exact Or.inr (Or.inl hanc)),
                (isAncestorIn_heap prio fuel _ u w hL hanc).1⟩)
          · exact ih _ _ hR Finset.inter_subset_right (fun u w hw hanc ↦
              Finset.mem_inter.mpr ⟨hup' u w (Finset.mem_inter.mp hw).1 (by
                simp only [treapAux, hS', ↓reduceDIte, isAncestorIn]; exact Or.inr (Or.inr hanc)),
                (isAncestorIn_heap prio fuel _ u w hR hanc).1⟩)
        · have hU0 : U' = ∅ := by
            by_contra hne; obtain ⟨v, hvU⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            apply hrU; apply hup' r v hvU
            simp only [treapAux, hS', ↓reduceDIte, isAncestorIn]; left; refine ⟨rfl, ?_⟩
            simp only [treeKeys, ← hr_def, treeKeys_treapAux prio fuel _ hL,
              treeKeys_treapAux prio fuel _ hR, Finset.mem_insert, Finset.mem_union]
            rcases lt_trichotomy v r with hlt | rfl | hgt
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hU'S' hvU, hlt⟩))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hU'S' hvU, hgt⟩))
          subst hU0
          have hnot : ¬ (∅ : Finset (Fin n)).Nonempty := Finset.not_nonempty_empty
          simp only [blockPartition, hnot, ↓reduceDIte, hS']
          congr 1; dsimp only [treapOf]
          rw [treapAux_fuel_irrel prio S'.card (fuel + 1) S' le_rfl hfuel]
          simp [treapAux, hS', ← hr_def]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'; subst hS'
        have hU0 : U' = ∅ := Finset.subset_empty.mp hU'S'; subst hU0
        simp [hangingSubtrees, blockPartition]
  have hmem_block : ∀ (k m : ℕ) (S' U' I : Finset (Fin n)), U'.card = k → U'.card < m → U' ⊆ S' →
      I ∈ blockPartition m S' U' → I ⊆ S' \ U' := by
    intro k
    induction k with
    | zero =>
      intro m S' U' I h0 hm _ hI
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have : U' = ∅ := Finset.card_eq_zero.mp h0; subst this
      simp only [blockPartition, Finset.not_nonempty_empty, ↓reduceDIte] at hI
      split_ifs at hI with hS'
      · simp only [List.mem_singleton] at hI; subst hI; simp
      · simp at hI
    | succ k ih =>
      intro m S' U' I hUcard hm hU'S' hI
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      classical
      have hU' : U'.Nonempty := Finset.card_pos.mp (by omega)
      simp only [blockPartition, hU', ↓reduceDIte, List.mem_append] at hI
      rcases hI with hL | hR
      · split_ifs at hL with hLne
        · simp only [List.mem_singleton] at hL; subst hL
          intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxS', hxlt⟩
          exact Finset.mem_sdiff.mpr ⟨hxS', fun hxU' ↦ not_lt.mpr (Finset.min'_le U' x hxU') hxlt⟩
        · simp at hL
      · have hcard_er : (U'.erase (U'.min' hU')).card = k := by
          rw [Finset.card_erase_of_mem (Finset.min'_mem U' hU'), hUcard]; omega
        have hsub_er : U'.erase (U'.min' hU') ⊆ S'.filter fun x ↦ U'.min' hU' < x := fun x hx ↦
          Finset.mem_filter.mpr ⟨hU'S' (Finset.mem_of_mem_erase hx),
            lt_of_le_of_ne (Finset.min'_le U' x (Finset.mem_of_mem_erase hx))
              (Finset.ne_of_mem_erase hx).symm⟩
        have hsub : I ⊆ (S'.filter fun x ↦ U'.min' hU' < x) \ U'.erase (U'.min' hU') :=
          ih m' _ _ I hcard_er (by omega) hsub_er hR
        intro x hx
        rcases Finset.mem_sdiff.mp (hsub hx) with ⟨hx1, hx2⟩
        rcases Finset.mem_filter.mp hx1 with ⟨hxS', hxgt⟩
        exact Finset.mem_sdiff.mpr
          ⟨hxS', fun hxU' ↦ hx2 (Finset.mem_erase.mpr ⟨ne_of_gt hxgt, hxU'⟩)⟩
  dsimp only [treapOf] at hup₁ hup₂ ⊢
  rw [hblocks prio₁ S.card S U le_rfl hUS hup₁, hblocks prio₂ S.card S U le_rfl hUS hup₂]
  refine List.map_congr_left fun I hI ↦ ?_
  have hUlt : U.card < n + 2 := by
    have := Finset.card_le_univ U; rw [Fintype.card_fin] at this; omega
  have hIsub := hmem_block U.card (n + 2) S U I rfl hUlt hUS hI
  exact treapAux_eq_of_agree I.card I le_rfl fun k hk ↦
    hagree k (Finset.mem_sdiff.mp (hIsub hk)).1 (Finset.mem_sdiff.mp (hIsub hk)).2

/-- Snaps a real coordinate `x` down to the largest grid index `i` with `i + 1 ≤ x`. -/
noncomputable def snapCoord (n : ℕ) (hn : 1 ≤ n) (x : ℝ) : Fin n := by
  classical
  let S := Finset.univ.filter fun i : Fin n ↦ (i.val : ℝ) + 1 ≤ x
  exact if hS : S.Nonempty then S.max' hS else ⟨0, hn⟩

theorem snapCoord_mono {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hxy : x ≤ y) :
    snapCoord n hn x ≤ snapCoord n hn y := by
  classical
  simp only [snapCoord]; split_ifs with hx hy hy
  · rcases Finset.mem_filter.mp (Finset.max'_mem _ hx) with ⟨_, h1⟩
    exact Finset.le_max' (Finset.univ.filter fun i : Fin n ↦ (i.val : ℝ) + 1 ≤ y) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans h1 hxy⟩)
  · rcases hx with ⟨i, hi⟩; rcases Finset.mem_filter.mp hi with ⟨_, h1⟩
    exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans h1 hxy⟩⟩ hy
  · exact Nat.zero_le _
  · exact le_rfl

theorem snapCoord_nat_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    snapCoord n hn ((i.val : ℝ) + 1) = i := by
  classical
  have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ (j.val : ℝ) + 1 ≤ (i.val : ℝ) + 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hne : (Finset.univ.filter fun j : Fin n ↦ (j.val : ℝ) + 1 ≤ (i.val : ℝ) + 1).Nonempty :=
    ⟨i, hmem⟩
  simp only [snapCoord, hne, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_max' _ i hmem)
  rcases Finset.mem_filter.mp (Finset.max'_mem _ hne) with ⟨_, h1⟩
  exact Nat.cast_le (α := ℝ).mp (by linarith)

theorem snapCoord_Ico_eq {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {x : ℝ}
    (hlo : (i.val : ℝ) + 1 ≤ x) (hhi : x < (i.val : ℝ) + 2) :
    snapCoord n hn x = i := by
  classical
  have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ (j.val : ℝ) + 1 ≤ x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
  have hne : (Finset.univ.filter fun j : Fin n ↦ (j.val : ℝ) + 1 ≤ x).Nonempty := ⟨i, hmem⟩
  simp only [snapCoord, hne, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_max' _ i hmem)
  rcases Finset.mem_filter.mp (Finset.max'_mem _ hne) with ⟨_, h1⟩
  have hlt : (((Finset.univ.filter fun j : Fin n ↦ (j.val : ℝ) + 1 ≤ x).max' hne).val : ℝ) <
      (i.val : ℝ) + 1 := by linarith
  have hlt_nat :
      ((Finset.univ.filter fun j : Fin n ↦ (j.val : ℝ) + 1 ≤ x).max' hne).val < i.val + 1 :=
    Nat.cast_lt (α := ℝ).mp (by exact_mod_cast hlt)
  exact Fin.le_def.mpr (by omega)

/-- Any map `f : Point2 → Point2` that is monotone in both `x`- and `y`-coordinates preserves
arboral satisfaction under `Finset.image`. -/
theorem isArborallySatisfied_image_mono (f : Point2 → Point2)
    (hfx : ∀ {a b : Point2}, xCoord a ≤ xCoord b → xCoord (f a) ≤ xCoord (f b))
    (hfy : ∀ {a b : Point2}, yCoord a ≤ yCoord b → yCoord (f a) ≤ yCoord (f b))
    {A : Finset Point2} (hsat : IsArborallySatisfied A) :
    IsArborallySatisfied (A.image f) := by
  classical
  suffices h : ∀ (k : ℕ) (p q : Point2), p ∈ A → q ∈ A → (boxPoints A p q).card = k →
      xCoord (f p) ≠ xCoord (f q) → yCoord (f p) ≠ yCoord (f q) →
      ∃ r' ∈ A.image f, r' ≠ f p ∧ r' ≠ f q ∧
        min (xCoord (f p)) (xCoord (f q)) ≤ xCoord r' ∧
        xCoord r' ≤ max (xCoord (f p)) (xCoord (f q)) ∧
        min (yCoord (f p)) (yCoord (f q)) ≤ yCoord r' ∧
        yCoord r' ≤ max (yCoord (f p)) (yCoord (f q)) by
    intro p' hp' q' hq'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    by_cases hx : xCoord (f p) = xCoord (f q)
    · exact Or.inl hx
    · by_cases hy : yCoord (f p) = yCoord (f q)
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (h _ p q hp hq rfl hx hy))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p q hp hq hcard hxne hyne
    rcases hsat p hp q hq with h1 | h2 | ⟨r, hrA, hrp, hrq, hxmin, hxmax, hymin, hymax⟩
    · exact absurd (le_antisymm (hfx (le_of_eq h1)) (hfx (le_of_eq h1.symm))) hxne
    · exact absurd (le_antisymm (hfy (le_of_eq h2)) (hfy (le_of_eq h2.symm))) hyne
    · have hbox_x : min (xCoord (f p)) (xCoord (f q)) ≤ xCoord (f r) ∧
          xCoord (f r) ≤ max (xCoord (f p)) (xCoord (f q)) := by
        rcases le_total (xCoord p) (xCoord q) with hle | hge
        · rw [min_eq_left hle] at hxmin; rw [max_eq_right hle] at hxmax
          rw [min_eq_left (hfx hle), max_eq_right (hfx hle)]
          exact ⟨hfx hxmin, hfx hxmax⟩
        · rw [min_eq_right hge] at hxmin; rw [max_eq_left hge] at hxmax
          rw [min_eq_right (hfx hge), max_eq_left (hfx hge)]
          exact ⟨hfx hxmin, hfx hxmax⟩
      have hbox_y : min (yCoord (f p)) (yCoord (f q)) ≤ yCoord (f r) ∧
          yCoord (f r) ≤ max (yCoord (f p)) (yCoord (f q)) := by
        rcases le_total (yCoord p) (yCoord q) with hle | hge
        · rw [min_eq_left hle] at hymin; rw [max_eq_right hle] at hymax
          rw [min_eq_left (hfy hle), max_eq_right (hfy hle)]
          exact ⟨hfy hymin, hfy hymax⟩
        · rw [min_eq_right hge] at hymin; rw [max_eq_left hge] at hymax
          rw [min_eq_right (hfy hge), max_eq_left (hfy hge)]
          exact ⟨hfy hymin, hfy hymax⟩
      by_cases hrp' : f r = f p
      · have hlt := hcard ▸ boxPoints_card_lt_right hp hrp hxmin hxmax hymin hymax
        simpa [hrp'] using ih _ hlt r q hrA hq rfl (hrp' ▸ hxne) (hrp' ▸ hyne)
      · by_cases hrq' : f r = f q
        · have hlt := hcard ▸ boxPoints_card_lt_left hq hrq hxmin hxmax hymin hymax
          simpa [hrq'] using ih _ hlt p r hp hrA rfl (hrq' ▸ hxne) (hrq' ▸ hyne)
        · exact ⟨f r, Finset.mem_image_of_mem _ hrA, hrp', hrq',
            hbox_x.1, hbox_x.2, hbox_y.1, hbox_y.2⟩

/-- Snaps a planar point `p` coordinatewise onto the `n × n` grid `{1, ..., n}²`. -/
noncomputable def snapPoint (n : ℕ) (hn : 1 ≤ n) (p : Point2) : Point2 :=
  mkPoint2 (((snapCoord n hn (xCoord p)).val : ℝ) + 1)
    (((snapCoord n hn (yCoord p)).val : ℝ) + 1)

theorem snapPoint_def (n : ℕ) (hn : 1 ≤ n) (p : Point2) :
    snapPoint n hn p =
      mkPoint2 (((snapCoord n hn (xCoord p)).val : ℝ) + 1)
        (((snapCoord n hn (yCoord p)).val : ℝ) + 1) := rfl

@[simp]
theorem xCoord_snapPoint (n : ℕ) (hn : 1 ≤ n) (p : Point2) :
    xCoord (snapPoint n hn p) = ((snapCoord n hn (xCoord p)).val : ℝ) + 1 := rfl

@[simp]
theorem yCoord_snapPoint (n : ℕ) (hn : 1 ≤ n) (p : Point2) :
    yCoord (snapPoint n hn p) = ((snapCoord n hn (yCoord p)).val : ℝ) + 1 := rfl

theorem isArborallySatisfied_image_snapPoint {n : ℕ} (hn : 1 ≤ n)
    {A : Finset Point2} (hsat : IsArborallySatisfied A) :
    IsArborallySatisfied (A.image (snapPoint n hn)) :=
  isArborallySatisfied_image_mono (snapPoint n hn)
    (fun h ↦ by simp only [xCoord_snapPoint, add_le_add_iff_right,
      Nat.cast_le]; exact snapCoord_mono hn h)
    (fun h ↦ by simp only [yCoord_snapPoint, add_le_add_iff_right,
      Nat.cast_le]; exact snapCoord_mono hn h)
    hsat

/-- Snaps a planar point `p` onto the rectangular integer grid `{1, ..., m} × {1, ..., n}`. -/
noncomputable def snapPointRect (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (p : Point2) : Point2 :=
  mkPoint2 (((snapCoord m hm (xCoord p)).val : ℝ) + 1)
    (((snapCoord n hn (yCoord p)).val : ℝ) + 1)

theorem snapPointRect_def (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (p : Point2) :
    snapPointRect m n hm hn p =
      mkPoint2 (((snapCoord m hm (xCoord p)).val : ℝ) + 1)
        (((snapCoord n hn (yCoord p)).val : ℝ) + 1) := rfl

@[simp]
theorem xCoord_snapPointRect (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (p : Point2) :
    xCoord (snapPointRect m n hm hn p) = ((snapCoord m hm (xCoord p)).val : ℝ) + 1 := rfl

@[simp]
theorem yCoord_snapPointRect (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (p : Point2) :
    yCoord (snapPointRect m n hm hn p) = ((snapCoord n hn (yCoord p)).val : ℝ) + 1 := rfl

theorem isArborallySatisfied_image_snapPointRect {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Finset Point2} (hsat : IsArborallySatisfied A) :
    IsArborallySatisfied (A.image (snapPointRect m n hm hn)) :=
  isArborallySatisfied_image_mono (snapPointRect m n hm hn)
    (fun h ↦ by
      simp only [xCoord_snapPointRect, add_le_add_iff_right, Nat.cast_le]
      exact snapCoord_mono hm h)
    (fun h ↦ by
      simp only [yCoord_snapPointRect, add_le_add_iff_right, Nat.cast_le]
      exact snapCoord_mono hn h)
    hsat

private theorem fin_add_one_le_iff {n : ℕ} (a b : Fin n) :
    (a.val : ℝ) + 1 ≤ (b.val : ℝ) + 1 ↔ a ≤ b := by
  simp only [add_le_add_iff_right, Nat.cast_le, Fin.le_def]


end Papers.arxiv_2310_04236
