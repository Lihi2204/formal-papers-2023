module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich,
"Crowns in pseudo-random graphs and Hamilton cycles in their squares",
arXiv:2305.08442 (v1), https://arxiv.org/abs/2305.08442.
Original paper copyright (c) 2023 Michael Krivelevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_08442/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FriedmanPippenger
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Complete Binary Tree Growth, Rollback Branches, and Double Brooms

Combinatorial forest/tree-attachment and double-broom infrastructure for Michael Krivelevich,
*Crowns in pseudo-random graphs and Hamilton cycles in their squares* (`arXiv:2305.08442v1`):
non-root binary tree nodes (`PosBinTreeNode`), growing complete binary trees from
selected roots (`growBinaryTrees`) with root-to-leaf paths and branch rollbacks
(`canGrowByLeaves_keepTwoBranches`), double brooms $T_{\ell, t}$
(`doubleBroomGraph`) with leaf-to-leaf spine-covering paths, and Stage 2 binary-tree
depth arithmetic (`stage2TreeDepth`, `sum_binaryTreeDepth_le`).

## Main declarations

* `PosBinTreeNode`, `card_posBinTreeNode`, `PosBinTreeNode.IsParent`, `posBinTreeParent`,
  `posBinTreeChild`, `posBinTreePrefix`.
* `isTree_induce_of_canGrowByLeaves`, `isTree_of_isSuccessiveLeafExtension`.
* `GrowBinaryTreesVert`, `growBinaryTrees`, `growBinaryTreesInl`, `growBinaryTrees_mono`,
  `card_growBinaryTreesVert`, `isSuccessiveLeafExtension_growBinaryTreesInl`,
  `degree_growBinaryTrees_inl`, `degree_growBinaryTrees_inr`,
  `degree_growBinaryTrees_le_three`.
* `treeLeavesAt`, `card_treeLeavesAt`, `disjoint_treeLeavesAt`, `branchFinset`,
  `card_branchFinset`, `rootToLeafWalk`, `length_rootToLeafWalk`, `isPath_rootToLeafWalk`,
  `keepOneBranchFinset`, `keepTwoBranchesFinset`, `card_keepTwoBranchesFinset`,
  `canGrowByLeaves_keepTwoBranches`, `degree_induce_keepTwoBranches_le_three`,
  `degree_induce_keepTwoBranches_inl_of_ne`, `degree_induce_keepTwoBranches_inl_left`,
  `degree_induce_keepTwoBranches_inl_right`, `degree_induce_keepTwoBranches_leaf_left`,
  `degree_induce_keepTwoBranches_leaf_right`.
* `DoubleBroomVert`, `doubleBroomGraph`, `doubleBroomSpineEmb`, `doubleBroomCopyOfBaseCopy`,
  `card_doubleBroomVert`, `card_doubleBroomVert_le`, `degree_doubleBroomGraph_le_three`,
  `isTree_doubleBroomGraph`, `doubleBroomLeftLeaves`, `doubleBroomRightLeaves`,
  `disjoint_doubleBroomLeftLeaves_doubleBroomRightLeaves`,
  `exists_doubleBroom_leaf_to_leaf_path`.
* `stage2TreeDepth`, `le_mul_two_pow_stage2TreeDepth`, `div_two_mul_two_pow_stage2TreeDepth_le`,
  `mul_two_pow_stage2TreeDepth_le`, `sum_binaryTreeDepth_le`,
  `add_two_mul_sum_binaryTreeDepth_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.08442v1`), Section 4, Stages 2–5 (lines 265–309).

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2305_08442

/-! ### 1. Non-Root Nodes of a Complete Binary Tree -/

section PosBinTreeNode

/-- Non-root nodes of a complete binary tree of depth `t`, indexed by level `k : Fin t`
(representing tree depth `k.1 + 1 ∈ {1, …, t}`) and binary address `f : Fin (k.1 + 1) → Bool`. -/
abbrev PosBinTreeNode (t : ℕ) := Σ k : Fin t, (Fin (k.1 + 1) → Bool)

/-- A complete binary tree of depth `t` has exactly `2 ^ (t + 1) - 2` non-root nodes. -/
theorem card_posBinTreeNode (t : ℕ) : Fintype.card (PosBinTreeNode t) = 2 ^ (t + 1) - 2 := by
  rw [Fintype.card_sigma]
  have hterm : ∀ k : Fin t, Fintype.card (Fin (k.1 + 1) → Bool) = 2 ^ (k.1 + 1) := fun _ ↦ by simp
  simp_rw [hterm]; clear hterm
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    have hge : 2 ≤ 2 ^ (m + 1) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ m + 1 by omega)
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

/-- `PosBinTreeNode.IsParent x₁ x₂` holds when `x₂` lies one level below `x₁`
(`x₁.1.1 + 1 = x₂.1.1`) and agrees with `x₁`'s binary address on its first `x₁.1.1 + 1` bits. -/
@[expose] def PosBinTreeNode.IsParent {t : ℕ} (x₁ x₂ : PosBinTreeNode t) : Prop :=
  ∃ h : x₁.1.1 + 1 = x₂.1.1, ∀ i : Fin (x₁.1.1 + 1), x₂.2 ⟨i.1, by omega⟩ = x₁.2 i
theorem PosBinTreeNode.isParent_def {t : ℕ} (x₁ x₂ : PosBinTreeNode t) :
    PosBinTreeNode.IsParent x₁ x₂ =
      (∃ h : x₁.1.1 + 1 = x₂.1.1, ∀ i : Fin (x₁.1.1 + 1), x₂.2 ⟨i.1, by omega⟩ = x₁.2 i) := by rfl
/-- Decidability of the parent relation on `PosBinTreeNode t`. -/
instance instDecidableRelPosBinTreeNodeIsParent (t : ℕ) :
    DecidableRel (@PosBinTreeNode.IsParent t) := fun x₁ x₂ ↦
  if h : x₁.1.1 + 1 = x₂.1.1 then
    decidable_of_iff (∀ i : Fin (x₁.1.1 + 1), x₂.2 ⟨i.1, by omega⟩ = x₁.2 i)
      ⟨fun hf ↦ ⟨h, hf⟩, fun ⟨_, hf⟩ ↦ hf⟩
  else isFalse fun ⟨h', _⟩ ↦ h h'
/-- The parent in `PosBinTreeNode t` of a node `x` at positive index `0 < x.1.1`. -/
@[expose] def posBinTreeParent {t : ℕ} (x : PosBinTreeNode t) (hx : 0 < x.1.1) :
    PosBinTreeNode t :=
  ⟨⟨x.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.1.2⟩,
    fun i ↦ x.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (by dsimp; omega)⟩⟩
theorem posBinTreeParent_def {t : ℕ} (x : PosBinTreeNode t) (hx : 0 < x.1.1) :
    posBinTreeParent x hx =
      ⟨⟨x.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.1.2⟩,
        fun i ↦ x.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (by dsimp; omega)⟩⟩ := by rfl
@[simp] theorem fst_val_posBinTreeParent {t : ℕ} (x : PosBinTreeNode t) (hx : 0 < x.1.1) :
    (posBinTreeParent x hx).1.1 = x.1.1 - 1 := by rfl
/-- The `b`-child (`b : Bool`) in `PosBinTreeNode t` of a node `x` with `x.1.1 + 1 < t`. -/
@[expose] def posBinTreeChild {t : ℕ} (x : PosBinTreeNode t) (hk : x.1.1 + 1 < t) (b : Bool) :
    PosBinTreeNode t :=
  ⟨⟨x.1.1 + 1, hk⟩, @Fin.snoc (x.1.1 + 1) (fun _ ↦ Bool) x.2 b⟩
theorem posBinTreeChild_def {t : ℕ} (x : PosBinTreeNode t) (hk : x.1.1 + 1 < t) (b : Bool) :
    posBinTreeChild x hk b = ⟨⟨x.1.1 + 1, hk⟩, @Fin.snoc (x.1.1 + 1) (fun _ ↦ Bool) x.2 b⟩ := by
  rfl
@[simp] theorem fst_val_posBinTreeChild {t : ℕ} (x : PosBinTreeNode t) (hk : x.1.1 + 1 < t)
    (b : Bool) : (posBinTreeChild x hk b).1.1 = x.1.1 + 1 := by rfl
/-- The ancestor of `x : PosBinTreeNode t` at level index `j ≤ x.1.1`. -/
@[expose] def posBinTreePrefix {t : ℕ} (x : PosBinTreeNode t) (j : ℕ) (hj : j ≤ x.1.1) :
    PosBinTreeNode t :=
  ⟨⟨j, Nat.lt_of_le_of_lt hj x.1.2⟩,
    fun i ↦ x.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (by dsimp; omega)⟩⟩
theorem posBinTreePrefix_def {t : ℕ} (x : PosBinTreeNode t) (j : ℕ) (hj : j ≤ x.1.1) :
    posBinTreePrefix x j hj =
      ⟨⟨j, Nat.lt_of_le_of_lt hj x.1.2⟩,
        fun i ↦ x.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (by dsimp; omega)⟩⟩ := by rfl
@[simp] theorem fst_val_posBinTreePrefix {t : ℕ} (x : PosBinTreeNode t) (j : ℕ) (hj : j ≤ x.1.1) :
    (posBinTreePrefix x j hj).1.1 = j := by rfl
@[simp] theorem posBinTreePrefix_self {t : ℕ} (x : PosBinTreeNode t) :
    posBinTreePrefix x x.1.1 le_rfl = x := by rcases x with ⟨⟨_, _⟩, _⟩; rfl
private lemma sigma_posBinTreeNode_eq {t : ℕ} {x₁ x₂ : PosBinTreeNode t} (hk : x₁.1.1 = x₂.1.1)
    (hf : ∀ i : Fin (x₁.1.1 + 1), x₁.2 i = x₂.2 ⟨i.1, by omega⟩) : x₁ = x₂ := by
  rcases x₁ with ⟨⟨k₁, _⟩, f₁⟩; rcases x₂ with ⟨⟨k₂, _⟩, f₂⟩
  dsimp at hk hf; subst hk; congr; funext i; exact hf i
private lemma isParent_iff_eq_posBinTreeParent {t : ℕ} {x₁ x₂ : PosBinTreeNode t} :
    PosBinTreeNode.IsParent x₁ x₂ ↔ ∃ hx : 0 < x₂.1.1, x₁ = posBinTreeParent x₂ hx := by
  refine ⟨fun ⟨h, hf⟩ ↦ ⟨by omega,
    sigma_posBinTreeNode_eq (by rw [fst_val_posBinTreeParent]; omega) fun i ↦ (hf i).symm⟩, ?_⟩
  rintro ⟨hx, rfl⟩; exact ⟨by rw [fst_val_posBinTreeParent]; omega, fun _ ↦ rfl⟩
private lemma isParent_posBinTreeChild {t : ℕ} (x : PosBinTreeNode t) (hk : x.1.1 + 1 < t)
    (b : Bool) : PosBinTreeNode.IsParent x (posBinTreeChild x hk b) :=
  ⟨rfl, fun i ↦ @Fin.snoc_castSucc (x.1.1 + 1) (fun _ ↦ Bool) b x.2 i⟩
private lemma posBinTreeChild_injective {t : ℕ} (x : PosBinTreeNode t) (hk : x.1.1 + 1 < t) :
    Function.Injective (posBinTreeChild x hk) := fun b₁ b₂ heq ↦ by
  have h2 : @Fin.snoc (x.1.1 + 1) (fun _ ↦ Bool) x.2 b₁ =
      @Fin.snoc (x.1.1 + 1) (fun _ ↦ Bool) x.2 b₂ := by simpa [posBinTreeChild] using heq
  simpa [Fin.snoc_last] using congrFun h2 (Fin.last (x.1.1 + 1))
private lemma isParent_iff_exists_posBinTreeChild {t : ℕ} {x₁ x₂ : PosBinTreeNode t} :
    PosBinTreeNode.IsParent x₁ x₂ ↔
      ∃ (hk : x₁.1.1 + 1 < t) (b : Bool), x₂ = posBinTreeChild x₁ hk b := by
  refine ⟨fun ⟨h, hf⟩ ↦ ?_, ?_⟩
  · have hk : x₁.1.1 + 1 < t := h ▸ x₂.1.2
    refine ⟨hk, x₂.2 ⟨x₁.1.1 + 1, by omega⟩, sigma_posBinTreeNode_eq h.symm fun j ↦ ?_⟩
    rcases (by omega : j.1 < x₁.1.1 + 1 ∨ j.1 = x₁.1.1 + 1) with hjlt | hjeq
    · dsimp only [posBinTreeChild]
      change _ = @Fin.snoc (x₁.1.1 + 1) (fun _ ↦ Bool) x₁.2 _
        (⟨j.1, hjlt⟩ : Fin (x₁.1.1 + 1)).castSucc
      rw [Fin.snoc_castSucc]; exact hf ⟨j.1, hjlt⟩
    · have hl : (⟨j.1, by omega⟩ : Fin (x₁.1.1 + 2)) = Fin.last (x₁.1.1 + 1) := Fin.ext hjeq
      have hj' : j = ⟨x₁.1.1 + 1, by omega⟩ := Fin.ext hjeq
      dsimp only [posBinTreeChild]; rw [hl, Fin.snoc_last, hj']
  · rintro ⟨hk, b, rfl⟩; exact isParent_posBinTreeChild x₁ hk b
end PosBinTreeNode

/-! ### 2. Tree Preservation Under Successive Leaf Growth -/

section TreeLeafGrowth

variable {W W' : Type*}

private noncomputable def attachLeafInduceConsIso {F : SimpleGraph W} {T : Finset W} {u w : W}
    (hu : u ∈ T) (hw : w ∉ T) (hadj : F.Adj u w) (huniq : ∀ x ∈ T, F.Adj x w → x = u) :
    (F.induce (T : Set W)).adjoinLeaf ⟨u, hu⟩ ≃g F.induce (T.cons w hw : Set W) := by
  classical
  refine
    { toFun := fun | none => ⟨w, Finset.mem_cons_self w T⟩
                   | some x => ⟨x.1, Finset.mem_cons_of_mem x.2⟩
      invFun := fun y ↦ if hyw : y.1 = w then none
                        else some ⟨y.1, (Finset.mem_cons.mp y.2).resolve_left hyw⟩
      left_inv := fun | none => by simp
                      | some x => by have hxw : x.1 ≠ w := fun h ↦ hw (h ▸ x.2); simp [hxw]
      right_inv := fun y ↦ by by_cases hyw : y.1 = w <;> (ext; simp [hyw])
      map_rel_iff' := fun {a b} ↦ ?_ }
  cases a with
  | none =>
    cases b with
    | none => simp
    | some y =>
      simp only [attachLeaf_adj_none_some, Subtype.ext_iff, induce_adj]
      exact ⟨fun h ↦ huniq y.1 y.2 h.symm, fun h ↦ h ▸ hadj.symm⟩
  | some x =>
    cases b with
    | none =>
      simp only [attachLeaf_adj_some_none, Subtype.ext_iff, induce_adj]
      exact ⟨fun h ↦ huniq x.1 x.2 h, fun h ↦ h ▸ hadj⟩
    | some _ => exact Iff.rfl

/-- Growing a vertex subset by successive degree-`1` leaf attachments preserves `IsTree` on the
induced subgraph. -/
theorem isTree_induce_of_canGrowByLeaves {F : SimpleGraph W} {S T : Finset W}
    (hgrow : CanGrowByLeaves F S T) (hS : (F.induce (S : Set W)).IsTree) :
    (F.induce (T : Set W)).IsTree := by
  induction hgrow with
  | refl => exact hS
  | @consLeaf T₀ u w _ hu hw hadj huniq ih =>
    exact (attachLeafInduceConsIso hu hw hadj huniq).isTree_iff.mp (isTree_attachLeaf ih ⟨u, hu⟩)

/-- Any finite graph obtained from a finite tree via a successive leaf extension is a tree. -/
theorem isTree_of_isSuccessiveLeafExtension [Fintype W] [Fintype W'] {F : SimpleGraph W}
    {F' : SimpleGraph W'} {ι : F ↪g F'} (hι : IsSuccessiveLeafExtension ι) (hF : F.IsTree) :
    F'.IsTree := by
  rw [isSuccessiveLeafExtension_iff] at hι
  let eMap : F ≃g F'.induce (Finset.univ.map ι.toEmbedding : Set W') :=
    { toFun := fun u ↦ ⟨ι u, Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
      invFun := fun v ↦ (Finset.mem_map.mp v.2).choose
      left_inv := fun u ↦ ι.injective (Finset.mem_map.mp
        (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩)).choose_spec.2
      right_inv := fun v ↦ Subtype.ext (Finset.mem_map.mp v.2).choose_spec.2
      map_rel_iff' := ι.map_rel_iff }
  let eUniv : F' ≃g F'.induce ((Finset.univ : Finset W') : Set W') :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact eUniv.isTree_iff.mpr (isTree_induce_of_canGrowByLeaves hι (eMap.isTree_iff.mp hF))

end TreeLeafGrowth

/-! ### 3. Growing Complete Binary Trees from Selected Roots -/

section GrowBinaryTrees

variable {W : Type*}

/-- Vertex type of `growBinaryTrees F roots t`: original vertices `W` together with
one disjoint copy of `PosBinTreeNode t` rooted at each `r : roots`. -/
abbrev GrowBinaryTreesVert (W : Type*) (roots : Finset W) (t : ℕ) :=
  W ⊕ (roots × PosBinTreeNode t)

/-- Simple graph obtained from `F : SimpleGraph W` by growing pairwise vertex-disjoint complete
binary trees of depth `t` rooted at every vertex of `roots : Finset W`. -/
def growBinaryTrees (F : SimpleGraph W) (roots : Finset W) (t : ℕ) :
    SimpleGraph (GrowBinaryTreesVert W roots t) where
  Adj z₁ z₂ :=
    match z₁, z₂ with
    | .inl u, .inl v => F.Adj u v
    | .inl u, .inr (r, x) => u = r.1 ∧ x.1.1 = 0
    | .inr (r, x), .inl u => u = r.1 ∧ x.1.1 = 0
    | .inr (r₁, x₁), .inr (r₂, x₂) =>
        r₁ = r₂ ∧ (PosBinTreeNode.IsParent x₁ x₂ ∨ PosBinTreeNode.IsParent x₂ x₁)
  symm := ⟨fun z₁ z₂ h ↦ by
    cases z₁ <;> cases z₂
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun z h ↦ by
    cases z with
    | inl u => exact F.loopless.irrefl u h
    | inr _ => rcases h.2 with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega⟩

theorem growBinaryTrees_def (F : SimpleGraph W) (roots : Finset W) (t : ℕ)
    (z₁ z₂ : GrowBinaryTreesVert W roots t) :
    (growBinaryTrees F roots t).Adj z₁ z₂ ↔
      match z₁, z₂ with
      | .inl u, .inl v => F.Adj u v
      | .inl u, .inr (r, x) => u = r.1 ∧ x.1.1 = 0
      | .inr (r, x), .inl u => u = r.1 ∧ x.1.1 = 0
      | .inr (r₁, x₁), .inr (r₂, x₂) =>
          r₁ = r₂ ∧ (PosBinTreeNode.IsParent x₁ x₂ ∨ PosBinTreeNode.IsParent x₂ x₁) := by rfl

/-- Decidability of adjacency in `growBinaryTrees F roots t`. -/
noncomputable instance instDecidableRelGrowBinaryTreesAdj [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (roots : Finset W) (t : ℕ) :
    DecidableRel (growBinaryTrees F roots t).Adj := fun z₁ z₂ ↦
  match z₁, z₂ with
  | .inl u, .inl v => inferInstanceAs (Decidable (F.Adj u v))
  | .inl u, .inr (r, x) => inferInstanceAs (Decidable (u = r.1 ∧ x.1.1 = 0))
  | .inr (r, x), .inl u => inferInstanceAs (Decidable (u = r.1 ∧ x.1.1 = 0))
  | .inr (r₁, x₁), .inr (r₂, x₂) =>
      inferInstanceAs (Decidable
        (r₁ = r₂ ∧ (PosBinTreeNode.IsParent x₁ x₂ ∨ PosBinTreeNode.IsParent x₂ x₁)))

@[simp, grind =] theorem growBinaryTrees_adj_inl_inl (F : SimpleGraph W) (roots : Finset W)
    (t : ℕ) (u v : W) : (growBinaryTrees F roots t).Adj (.inl u) (.inl v) ↔ F.Adj u v := by rfl
@[simp, grind =] theorem growBinaryTrees_adj_inl_inr (F : SimpleGraph W) (roots : Finset W)
    (t : ℕ) (u : W) (r : roots) (x : PosBinTreeNode t) :
    (growBinaryTrees F roots t).Adj (.inl u) (.inr (r, x)) ↔ u = r.1 ∧ x.1.1 = 0 := by rfl
@[simp, grind =] theorem growBinaryTrees_adj_inr_inl (F : SimpleGraph W) (roots : Finset W)
    (t : ℕ) (r : roots) (x : PosBinTreeNode t) (u : W) :
    (growBinaryTrees F roots t).Adj (.inr (r, x)) (.inl u) ↔ u = r.1 ∧ x.1.1 = 0 := by rfl
@[simp, grind =] theorem growBinaryTrees_adj_inr_inr (F : SimpleGraph W) (roots : Finset W)
    (t : ℕ) (r₁ r₂ : roots) (x₁ x₂ : PosBinTreeNode t) :
    (growBinaryTrees F roots t).Adj (.inr (r₁, x₁)) (.inr (r₂, x₂)) ↔
      r₁ = r₂ ∧ (PosBinTreeNode.IsParent x₁ x₂ ∨ PosBinTreeNode.IsParent x₂ x₁) := by rfl
/-- Canonical induced graph embedding `Sum.inl : F ↪g growBinaryTrees F roots t`. -/
def growBinaryTreesInl (F : SimpleGraph W) (roots : Finset W) (t : ℕ) :
    F ↪g growBinaryTrees F roots t where
  toFun := Sum.inl; inj' := Sum.inl_injective; map_rel_iff' := Iff.rfl
theorem growBinaryTreesInl_def (F : SimpleGraph W) (roots : Finset W) (t : ℕ) :
    (growBinaryTreesInl F roots t : W → GrowBinaryTreesVert W roots t) = Sum.inl := by rfl
@[simp, grind =] theorem growBinaryTreesInl_apply (F : SimpleGraph W) (roots : Finset W) (t : ℕ)
    (w : W) : growBinaryTreesInl F roots t w = Sum.inl w := by rfl

/-- Monotonicity of `growBinaryTrees` in the base graph `F`. -/
theorem growBinaryTrees_mono {F₁ F₂ : SimpleGraph W} (h : F₁ ≤ F₂) (roots : Finset W) (t : ℕ) :
    growBinaryTrees F₁ roots t ≤ growBinaryTrees F₂ roots t := by
  intro z₁ z₂ hadj; cases z₁ <;> cases z₂ <;> [exact h hadj; exact hadj; exact hadj; exact hadj]

/-- Exact vertex count of `GrowBinaryTreesVert W roots t`. -/
theorem card_growBinaryTreesVert [Fintype W] (roots : Finset W) (t : ℕ) :
    Fintype.card (GrowBinaryTreesVert W roots t) =
      Fintype.card W + #roots * (2 ^ (t + 1) - 2) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, card_posBinTreeNode]

private lemma canGrowByLeaves_union_indep {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    (A B : Finset α) (hdisj : Disjoint A B) (hindep : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬G.Adj b₁ b₂)
    (huniq : ∀ b ∈ B, ∃! a : α, a ∈ A ∧ G.Adj a b) :
    CanGrowByLeaves G A (A ∪ B) := by
  induction B using Finset.induction with
  | empty => simp [CanGrowByLeaves.refl]
  | @insert b B₀ hbB₀ ih =>
    have hgrow₀ := ih (hdisj.mono_right (Finset.subset_insert b B₀))
      (fun b₁ hb₁ b₂ hb₂ ↦ hindep b₁ (Finset.mem_insert_of_mem hb₁) b₂
        (Finset.mem_insert_of_mem hb₂))
      (fun x hx ↦ huniq x (Finset.mem_insert_of_mem hx))
    have hbAB₀ : b ∉ A ∪ B₀ := Finset.notMem_union.mpr
      ⟨Finset.disjoint_right.mp hdisj (Finset.mem_insert_self b B₀), hbB₀⟩
    obtain ⟨a, ⟨haA, hadj⟩, ha_uniq⟩ := huniq b (Finset.mem_insert_self b B₀)
    rw [Finset.union_insert]
    refine hgrow₀.addLeaf (Finset.mem_union_left B₀ haA) hbAB₀ hadj fun x hx hxb ↦ ?_
    exact (Finset.mem_union.mp hx).elim (fun hxA ↦ ha_uniq x ⟨hxA, hxb⟩) fun hxB₀ ↦
      (hindep x (Finset.mem_insert_of_mem hxB₀) b (Finset.mem_insert_self b B₀) hxb).elim

private theorem canGrowByLeaves_of_parentClosed [Fintype W] (F : SimpleGraph W) (roots : Finset W)
    (t : ℕ) (S : Finset (GrowBinaryTreesVert W roots t)) (hinl : ∀ w : W, Sum.inl w ∈ S)
    (hparent : ∀ (r : roots) (x : PosBinTreeNode t) (hx : 0 < x.1.1),
      Sum.inr (r, x) ∈ S → Sum.inr (r, posBinTreeParent x hx) ∈ S) :
    CanGrowByLeaves (growBinaryTrees F roots t) S Finset.univ := by
  classical
  let layer : ℕ → Finset (GrowBinaryTreesVert W roots t) := fun m ↦
    S ∪ Finset.univ.filter fun z ↦ match z with | .inl _ => True | .inr (_, x) => x.1.1 < m
  have hlayer0 : layer 0 = S := by
    ext z; cases z with | inl w => simp [layer, hinl w] | inr _ => simp [layer]
  have hlayert : layer t = Finset.univ := by
    ext z; cases z with | inl _ => simp [layer] | inr _ => simp [layer]
  suffices ∀ m : ℕ, CanGrowByLeaves (growBinaryTrees F roots t) (layer 0) (layer m) by
    simpa [hlayer0, hlayert] using this t
  intro m; induction m with
  | zero => exact .refl _
  | succ m ih =>
    let B := layer (m + 1) \ layer m
    have hsub : layer m ⊆ layer (m + 1) := fun z hz ↦
      (Finset.mem_union.mp hz).elim (Finset.mem_union_left _) fun hzf ↦
        Finset.mem_union_right _ (by
          cases z with
          | inl _ => simp
          | inr _ => simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzf ⊢; omega)
    have hB_char : ∀ z ∈ B, ∃ (r : roots) (x : PosBinTreeNode t),
        z = .inr (r, x) ∧ x.1.1 = m ∧ z ∉ S := fun z hz ↦ by
      obtain ⟨hz1, hz0⟩ := Finset.mem_sdiff.mp hz
      cases z with
      | inl w => exact (hz0 (Finset.mem_union_left _ (hinl w))).elim
      | inr rx =>
        have hzS : Sum.inr rx ∉ S := fun hS ↦ hz0 (Finset.mem_union_left _ hS)
        have hlt1 : rx.2.1.1 < m + 1 := (Finset.mem_union.mp hz1).elim
          (fun hS ↦ (hzS hS).elim) fun hf ↦ (Finset.mem_filter.mp hf).2
        have hge : ¬ rx.2.1.1 < m := fun hlt ↦
          hz0 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
        exact ⟨rx.1, rx.2, rfl, by omega, hzS⟩
    refine ih.trans (Finset.union_sdiff_of_subset hsub ▸
      canGrowByLeaves_union_indep (growBinaryTrees F roots t) (layer m) B Finset.disjoint_sdiff
        (fun b₁ hb₁ b₂ hb₂ hadj ↦ ?_) (fun b hb ↦ ?_))
    · obtain ⟨_, x₁, rfl, _, -⟩ := hB_char b₁ hb₁
      obtain ⟨_, x₂, rfl, _, -⟩ := hB_char b₂ hb₂
      rcases hadj.2 with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
    · obtain ⟨r, x, rfl, hxm, hxS⟩ := hB_char b hb
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · refine ⟨.inl r.1, ⟨Finset.mem_union_left _ (hinl r.1), rfl, hxm⟩, fun a ⟨ha_mem, hadj⟩ ↦ ?_⟩
        cases a with
        | inl _ => exact congrArg Sum.inl hadj.1
        | inr ry =>
          rcases ry with ⟨r', y⟩
          obtain ⟨hr, hpar0⟩ := hadj
          rcases hpar0 with ⟨hl, _⟩ | hpar
          · omega
          · obtain ⟨hy0, rfl⟩ := isParent_iff_eq_posBinTreeParent.mp hpar
            exact (Finset.mem_union.mp ha_mem).elim
              (fun hyS ↦ (hxS (hr ▸ hparent r' y hy0 hyS)).elim)
              fun hyf ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyf; omega
      · have hxpos : 0 < x.1.1 := hxm ▸ hmpos
        let p := posBinTreeParent x hxpos
        have hp_lt : p.1.1 < m := by simp [p, hxm, hmpos]
        refine ⟨.inr (r, p), ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hp_lt⟩),
          rfl, Or.inl (isParent_iff_eq_posBinTreeParent.mpr ⟨hxpos, rfl⟩)⟩,
          fun a ⟨ha_mem, hadj⟩ ↦ ?_⟩
        cases a with
        | inl _ => have := hadj.2; omega
        | inr ry =>
          rcases ry with ⟨r', y⟩; obtain ⟨hr, hpar0⟩ := hadj; subst hr
          rcases hpar0 with hpar | hpar
          · exact congrArg (fun q ↦ Sum.inr (r', q)) (isParent_iff_eq_posBinTreeParent.mp hpar).2
          · obtain ⟨hy0, rfl⟩ := isParent_iff_eq_posBinTreeParent.mp hpar
            refine (Finset.mem_union.mp ha_mem).elim
              (fun hyS ↦ (hxS (hparent r' y hy0 hyS)).elim) fun hyf ↦ ?_
            have hy_lt : y.1.1 < m := (Finset.mem_filter.mp hyf).2
            obtain ⟨hl, _⟩ := hpar; omega

/-- Growing complete binary trees from `roots : Finset W` is a successive leaf extension of `F`. -/
theorem isSuccessiveLeafExtension_growBinaryTreesInl [Fintype W] (F : SimpleGraph W)
    (roots : Finset W) (t : ℕ) :
    IsSuccessiveLeafExtension (growBinaryTreesInl F roots t) :=
  isSuccessiveLeafExtension_iff.mpr <| canGrowByLeaves_of_parentClosed F roots t _
    (fun w ↦ Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩)
    (fun _ _ _ hmem ↦ by simp [growBinaryTreesInl] at hmem)

/-- Exact degree of a base vertex `Sum.inl w` in `growBinaryTrees F roots t`. -/
@[simp] theorem degree_growBinaryTrees_inl [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (roots : Finset W) (t : ℕ) (w : W) :
    (growBinaryTrees F roots t).degree (Sum.inl w) =
      F.degree w + if w ∈ roots ∧ 1 ≤ t then 2 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let inlSet : Finset (GrowBinaryTreesVert W roots t) :=
    (F.neighborFinset w).map ⟨Sum.inl, Sum.inl_injective⟩
  by_cases h : w ∈ roots ∧ 1 ≤ t
  · rcases h with ⟨hw, ht⟩
    let r : roots := ⟨w, hw⟩
    let childEmb : Bool ↪ GrowBinaryTreesVert W roots t :=
      ⟨fun b ↦ .inr (r, ⟨⟨0, ht⟩, fun _ ↦ b⟩), fun b₁ b₂ heq ↦ by
        have hf : (fun _ : Fin 1 ↦ b₁) = (fun _ : Fin 1 ↦ b₂) := by simpa using heq
        exact congrFun hf 0⟩
    have hset : (growBinaryTrees F roots t).neighborFinset (Sum.inl w) =
        inlSet ∪ Finset.univ.map childEmb := by
      ext z; cases z with
      | inl _ => simp [inlSet, childEmb]
      | inr rx =>
        rcases rx with ⟨r', ⟨⟨k, hk⟩, f⟩⟩
        simp only [mem_neighborFinset, growBinaryTrees_adj_inl_inr, Finset.mem_union, inlSet,
          Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
          Finset.mem_univ, true_and, false_or]
        refine ⟨fun ⟨hwr', hk0⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
        · subst hk0; have hr' : r' = r := Subtype.ext hwr'.symm; subst hr'
          refine ⟨f 0, ?_⟩
          change Sum.inr (r, (⟨⟨0, ht⟩, fun _ ↦ f 0⟩ : PosBinTreeNode t)) =
            Sum.inr (r, (⟨⟨0, hk⟩, f⟩ : PosBinTreeNode t))
          congr 2; exact sigma_posBinTreeNode_eq rfl fun i ↦ by rw [Fin.eq_zero i]
        · obtain ⟨hr', hsig⟩ := Prod.mk.inj (Sum.inr.inj hb)
          exact ⟨congrArg Subtype.val hr',
            (congrArg (fun p : PosBinTreeNode t ↦ p.1.1) hsig).symm⟩
    have hdisj : Disjoint inlSet (Finset.univ.map childEmb) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, -, h2⟩ := Finset.mem_map.mp h2
        simp [childEmb] at h2
    rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]; simp [hw, ht]
  · have hset : (growBinaryTrees F roots t).neighborFinset (Sum.inl w) = inlSet := by
      ext z; cases z with
      | inl _ => simp [inlSet]
      | inr rx =>
        rcases rx with ⟨r, ⟨⟨k, hk⟩, _⟩⟩
        simp only [mem_neighborFinset, growBinaryTrees_adj_inl_inr, inlSet, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
        rintro ⟨rfl, rfl⟩; exact h ⟨r.2, hk⟩
    rw [hset, Finset.card_map]; simp [h]

/-- Exact degree of a binary-tree node `Sum.inr (r, x)` in `growBinaryTrees F roots t`. -/
@[simp] theorem degree_growBinaryTrees_inr [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (roots : Finset W) (t : ℕ) (r : roots) (x : PosBinTreeNode t) :
    (growBinaryTrees F roots t).degree (Sum.inr (r, x)) = if x.1.1 + 1 < t then 3 else 1 := by
  rw [← card_neighborFinset_eq_degree]
  let parVert : GrowBinaryTreesVert W roots t :=
    if hx : 0 < x.1.1 then .inr (r, posBinTreeParent x hx) else .inl r.1
  have hpar_iff : ∀ z : GrowBinaryTreesVert W roots t,
      (match z with
        | .inl u => u = r.1 ∧ x.1.1 = 0
        | .inr (r', y) => r' = r ∧ PosBinTreeNode.IsParent y x) ↔ z = parVert := fun z ↦ by
    by_cases hx : 0 < x.1.1
    · simp only [parVert, hx, ↓reduceDIte]
      cases z with
      | inl _ => dsimp only; simp; omega
      | inr ry =>
        rcases ry with ⟨r', y⟩; dsimp only
        rw [isParent_iff_eq_posBinTreeParent]; simp only [Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨hr, _, hy⟩ ↦ ⟨hr, hy⟩, fun ⟨hr, hy⟩ ↦ ⟨hr, hx, hy⟩⟩
    · have hx0 : x.1.1 = 0 := by omega
      simp only [parVert, hx, ↓reduceDIte]
      cases z with
      | inl _ => dsimp only; simp [hx0]
      | inr ry =>
        rcases ry with ⟨r', y⟩; dsimp only
        rw [isParent_iff_eq_posBinTreeParent]; simp [hx]
  by_cases hk : x.1.1 + 1 < t
  · let childEmb : Bool ↪ GrowBinaryTreesVert W roots t :=
      ⟨fun b ↦ .inr (r, posBinTreeChild x hk b),
        fun _ _ h ↦ posBinTreeChild_injective x hk (Prod.mk.inj (Sum.inr.inj h)).2⟩
    have hset : (growBinaryTrees F roots t).neighborFinset (Sum.inr (r, x)) =
        insert parVert (Finset.univ.map childEmb) := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
      cases z with
      | inl u =>
        simp only [growBinaryTrees_adj_inr_inl, childEmb, Finset.mem_univ, true_and,
          reduceCtorEq, exists_false, or_false]
        exact hpar_iff (.inl u)
      | inr ry =>
        rcases ry with ⟨r', y⟩; have hp := hpar_iff (.inr (r', y))
        simp only [growBinaryTrees_adj_inr_inr, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hr, h⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases h with hc | hpar
          · obtain ⟨hk', b, hy⟩ := isParent_iff_exists_posBinTreeChild.mp hc
            refine Or.inr ⟨b, ?_⟩
            change Sum.inr (r, posBinTreeChild x hk b) = Sum.inr (r', y)
            rw [hr, hy]
          · exact Or.inl (hp.mp ⟨hr.symm, hpar⟩)
        · rcases h with heq | ⟨b, hb⟩
          · obtain ⟨hr, hpar⟩ := hp.mpr heq; exact ⟨hr.symm, Or.inr hpar⟩
          · obtain ⟨hr, hy⟩ := Prod.mk.inj (Sum.inr.inj hb)
            exact ⟨hr, Or.inl (hy ▸ isParent_posBinTreeChild x hk b)⟩
    have hnot : parVert ∉ Finset.univ.map childEmb := by
      rw [Finset.mem_map]; rintro ⟨b, -, hb⟩
      change Sum.inr (r, posBinTreeChild x hk b) = parVert at hb
      by_cases hx : 0 < x.1.1
      · simp only [parVert, hx, ↓reduceDIte] at hb
        have hval := congrArg (fun p : PosBinTreeNode t ↦ p.1.1) (Prod.mk.inj (Sum.inr.inj hb)).2
        rw [fst_val_posBinTreeChild, fst_val_posBinTreeParent] at hval; omega
      · simp [parVert, hx] at hb
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]; simp [hk]
  · have hset : (growBinaryTrees F roots t).neighborFinset (Sum.inr (r, x)) = {parVert} := by
      ext z; rw [mem_neighborFinset, Finset.mem_singleton]
      cases z with
      | inl u => exact hpar_iff (.inl u)
      | inr ry =>
        rcases ry with ⟨r', y⟩; have hp := hpar_iff (.inr (r', y))
        simp only [growBinaryTrees_adj_inr_inr]
        exact ⟨fun ⟨hr, h⟩ ↦ h.elim (fun hc ↦ (hk (isParent_iff_exists_posBinTreeChild.mp
            hc).1).elim) (fun hpar ↦ hp.mp ⟨hr.symm, hpar⟩),
          fun heq ↦ let ⟨hr, hpar⟩ := hp.mpr heq; ⟨hr.symm, Or.inr hpar⟩⟩
    rw [hset, Finset.card_singleton]; simp [hk]

/-- Maximum-degree bound `≤ 3` on `growBinaryTrees F roots t` whenever `F` has maximum degree at
most `3` and every root in `roots` has degree at most `1` in `F`. -/
theorem degree_growBinaryTrees_le_three [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {roots : Finset W} {t : ℕ} (hdeg : ∀ w : W, F.degree w ≤ 3)
    (hroots : ∀ r ∈ roots, F.degree r ≤ 1) (z : GrowBinaryTreesVert W roots t) :
    (growBinaryTrees F roots t).degree z ≤ 3 := by
  cases z with
  | inl w =>
    rw [degree_growBinaryTrees_inl]; split_ifs with h <;> [have := hroots w h.1; exact hdeg w]
    omega
  | inr _ => rw [degree_growBinaryTrees_inr]; split_ifs <;> omega

/-! ### 4. Leaf Sets, Root-to-Leaf Paths, and Two-Branch Rollbacks -/

private def leafAddressEmb {roots : Finset W} {t : ℕ} (r : roots) (ht : t ≠ 0) :
    (Fin t → Bool) ↪ GrowBinaryTreesVert W roots t where
  toFun f := .inr (r, ⟨⟨t - 1, by omega⟩, fun i ↦ f ⟨i.1, by omega⟩⟩)
  inj' := fun f₁ f₂ heq ↦ by
    have hf : (fun i : Fin (t - 1 + 1) ↦ f₁ ⟨i.1, by omega⟩) =
        (fun i : Fin (t - 1 + 1) ↦ f₂ ⟨i.1, by omega⟩) := by simpa using heq
    funext j; exact congrFun hf ⟨j.1, by omega⟩
/-- The `2 ^ t`-element leaf finset of the depth-`t` complete binary tree grown at `r : roots`. -/
def treeLeavesAt {roots : Finset W} {t : ℕ} (r : roots) :
    Finset (GrowBinaryTreesVert W roots t) :=
  if ht : t = 0 then {Sum.inl r.1} else Finset.univ.map (leafAddressEmb r ht)
@[simp, grind =] theorem mem_treeLeavesAt {roots : Finset W} {t : ℕ} {r : roots}
    {z : GrowBinaryTreesVert W roots t} :
    z ∈ treeLeavesAt (t := t) r ↔
      (t = 0 ∧ z = Sum.inl r.1) ∨
        ∃ x : PosBinTreeNode t, x.1.1 + 1 = t ∧ z = Sum.inr (r, x) := by
  dsimp [treeLeavesAt]; split_ifs with ht
  · subst ht; simp only [Finset.mem_singleton, true_and]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨x, _, _⟩ ↦ Fin.elim0 x.1⟩
  · simp only [ht, false_and, false_or, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨f, hf⟩ ↦ ⟨⟨⟨t - 1, by omega⟩, fun i ↦ f ⟨i.1, by omega⟩⟩, by dsimp; omega,
        hf.symm⟩, fun ⟨x, hx, hz⟩ ↦ ⟨fun i ↦ x.2 ⟨i.1, by omega⟩, ?_⟩⟩
    subst hz; change Sum.inr (r, ⟨⟨t - 1, _⟩, _⟩) = Sum.inr (r, x)
    congr 2; exact sigma_posBinTreeNode_eq (by dsimp; omega) fun _ ↦ rfl
/-- The binary tree of depth `t` grown at `r` has exactly `2 ^ t` leaves. -/
@[simp] theorem card_treeLeavesAt {roots : Finset W} {t : ℕ} (r : roots) :
    #(treeLeavesAt (t := t) r) = 2 ^ t := by
  dsimp [treeLeavesAt]; split_ifs with ht <;> [subst ht; skip] <;> simp
/-- Distinct roots `r₁ ≠ r₂` in `roots` have disjoint binary-tree leaf finsets. -/
theorem disjoint_treeLeavesAt {roots : Finset W} {t : ℕ} {r₁ r₂ : roots} (hne : r₁ ≠ r₂) :
    Disjoint (treeLeavesAt (t := t) r₁) (treeLeavesAt (t := t) r₂) := by
  rw [Finset.disjoint_left]; intro z hz₁ hz₂
  rcases mem_treeLeavesAt.mp hz₁ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases mem_treeLeavesAt.mp hz₂ with ⟨_, h⟩ | ⟨_, _, h⟩
  · exact hne (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · exact hne (Prod.mk.inj (Sum.inr.inj h)).1
private def nodeBranchEmb {roots : Finset W} {t : ℕ} (r : roots) (x : PosBinTreeNode t) :
    Fin (x.1.1 + 1) ↪ GrowBinaryTreesVert W roots t where
  toFun j := .inr (r, posBinTreePrefix x j.1 (Nat.le_of_lt_succ j.2))
  inj' := fun j₁ j₂ heq ↦ by
    have hval := congrArg (fun p : PosBinTreeNode t ↦ p.1.1) (Prod.mk.inj (Sum.inr.inj heq)).2
    rw [fst_val_posBinTreePrefix, fst_val_posBinTreePrefix] at hval; exact Fin.ext hval
/-- The finset of non-root branch vertices along the path from `Sum.inl r.1` to `z`. -/
def branchFinset {roots : Finset W} {t : ℕ} (r : roots)
    (z : GrowBinaryTreesVert W roots t) : Finset (GrowBinaryTreesVert W roots t) :=
  match z with | .inl _ => ∅ | .inr (_, x) => Finset.univ.map (nodeBranchEmb r x)
@[simp] theorem branchFinset_inl {roots : Finset W} {t : ℕ} (r : roots) (w : W) :
    branchFinset (t := t) r (.inl w) = ∅ := by rfl
@[simp] theorem notMem_branchFinset_inl {roots : Finset W} {t : ℕ} (r : roots)
    (z : GrowBinaryTreesVert W roots t) (w : W) :
    Sum.inl w ∉ branchFinset r z := by cases z <;> simp [branchFinset, nodeBranchEmb]
private theorem mem_branchFinset_inr_iff {roots : Finset W} {t : ℕ} {r r' : roots}
    {x y : PosBinTreeNode t} :
    Sum.inr (r', y) ∈ branchFinset r (Sum.inr (r, x)) ↔
      r' = r ∧ ∃ j : Fin (x.1.1 + 1), y = posBinTreePrefix x j.1 (Nat.le_of_lt_succ j.2) := by
  simp only [branchFinset, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, h⟩ ↦ ?_, fun ⟨hr, j, hy⟩ ↦ ⟨j, ?_⟩⟩
  · obtain ⟨hr, hy⟩ := Prod.mk.inj (Sum.inr.inj h); exact ⟨hr.symm, j, hy.symm⟩
  · change Sum.inr (r, posBinTreePrefix x j.1 _) = Sum.inr (r', y); rw [hr, hy]
private theorem eq_root_of_inr_mem_branchFinset {roots : Finset W} {t : ℕ} {r r' : roots}
    {z : GrowBinaryTreesVert W roots t} {y : PosBinTreeNode t}
    (hmem : Sum.inr (r', y) ∈ branchFinset r z) : r' = r := by
  cases z with
  | inl _ => simp at hmem
  | inr _ =>
    simp only [branchFinset, Finset.mem_map, Finset.mem_univ, true_and] at hmem
    exact (Prod.mk.inj (Sum.inr.inj hmem.choose_spec)).1.symm
/-- For every leaf `z ∈ treeLeavesAt r`, `branchFinset r z` has exact cardinality `t`. -/
theorem card_branchFinset {roots : Finset W} {t : ℕ} {r : roots}
    {z : GrowBinaryTreesVert W roots t} (hz : z ∈ treeLeavesAt r) :
    #(branchFinset r z) = t := by
  rcases mem_treeLeavesAt.mp hz with ⟨rfl, rfl⟩ | ⟨x, hx, rfl⟩ <;> [simp [branchFinset];
    simp [branchFinset, hx]]
/-- `branchFinset r z` is disjoint from the base vertex set `Finset.univ.map Sum.inl`. -/
theorem disjoint_inl_branchFinset [Fintype W] {roots : Finset W} {t : ℕ} (r : roots)
    (z : GrowBinaryTreesVert W roots t) :
    Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) (branchFinset r z) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp h1; exact notMem_branchFinset_inl r z w h2
/-- Branches rooted at distinct roots `r₁ ≠ r₂` are vertex-disjoint. -/
theorem disjoint_branchFinset {roots : Finset W} {t : ℕ} {r₁ r₂ : roots} (hne : r₁ ≠ r₂)
    (z₁ z₂ : GrowBinaryTreesVert W roots t) : Disjoint (branchFinset r₁ z₁) (branchFinset r₂ z₂) :=
  Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ match v with
    | .inl w => notMem_branchFinset_inl r₁ z₁ w hv₁
    | .inr _ => hne ((eq_root_of_inr_mem_branchFinset hv₁).symm.trans
        (eq_root_of_inr_mem_branchFinset hv₂))
private theorem parentClosed_branchFinset {roots : Finset W} {t : ℕ} (r : roots)
    (z : GrowBinaryTreesVert W roots t) (r' : roots) (y : PosBinTreeNode t) (hy : 0 < y.1.1)
    (hmem : Sum.inr (r', y) ∈ branchFinset r z) :
    Sum.inr (r', posBinTreeParent y hy) ∈ branchFinset r z := by
  cases z with
  | inl _ => simp at hmem
  | inr _ =>
    simp only [branchFinset, Finset.mem_map, Finset.mem_univ, true_and, nodeBranchEmb] at hmem ⊢
    obtain ⟨j, hj⟩ := hmem; obtain ⟨rfl, hy_eq⟩ := Prod.mk.inj (Sum.inr.inj hj)
    subst hy_eq; have hjpos : 0 < j.1 := hy; exact ⟨⟨j.1 - 1, by omega⟩, rfl⟩
private def rootToPrefixWalk (F : SimpleGraph W) (roots : Finset W) (t : ℕ) (r : roots)
    (x : PosBinTreeNode t) : (m : ℕ) → (hm : m ≤ x.1.1) →
      (growBinaryTrees F roots t).Walk (.inl r.1) (.inr (r, posBinTreePrefix x m hm))
  | 0, hm => Walk.cons
      ((growBinaryTrees_adj_inl_inr F roots t r.1 r (posBinTreePrefix x 0 hm)).mpr ⟨rfl, rfl⟩)
      Walk.nil
  | m + 1, hm => (rootToPrefixWalk F roots t r x m (by omega)).concat
      ((growBinaryTrees_adj_inr_inr F roots t r r _ _).mpr ⟨rfl, Or.inl ⟨rfl, fun _ ↦ rfl⟩⟩)
private lemma length_rootToPrefixWalk (F : SimpleGraph W) (roots : Finset W) (t : ℕ) (r : roots)
    (x : PosBinTreeNode t) (m : ℕ) (hm : m ≤ x.1.1) :
    (rootToPrefixWalk F roots t r x m hm).length = m + 1 := by
  induction m with | zero => rfl | succ m ih => rw [rootToPrefixWalk, Walk.length_concat, ih]
private lemma mem_support_rootToPrefixWalk (F : SimpleGraph W) (roots : Finset W) (t : ℕ)
    (r : roots) (x : PosBinTreeNode t) (m : ℕ) (hm : m ≤ x.1.1)
    (v : GrowBinaryTreesVert W roots t) :
    v ∈ (rootToPrefixWalk F roots t r x m hm).support ↔
      v = .inl r.1 ∨ ∃ (j : ℕ) (hj : j ≤ m),
        v = .inr (r, posBinTreePrefix x j (hj.trans hm)) := by
  induction m with
  | zero =>
    simp only [rootToPrefixWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, Nat.le_zero_eq]
    exact ⟨fun h ↦ h.imp_right fun hv ↦ ⟨0, rfl, hv⟩,
      fun h ↦ h.imp_right fun ⟨j, hj, hv⟩ ↦ by subst hj; exact hv⟩
  | succ m ih =>
    rw [rootToPrefixWalk, Walk.support_concat, List.mem_append, List.mem_singleton, ih]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (rfl | ⟨j, hj, rfl⟩) | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, rfl⟩
      · exact Or.inr ⟨m + 1, le_rfl, rfl⟩
    · rcases h with rfl | ⟨j, hj, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact (eq_or_lt_of_le hj).elim (fun hjm ↦ by subst hjm; exact Or.inr rfl)
          fun _ ↦ Or.inl (Or.inr ⟨j, by omega, rfl⟩)
private lemma isPath_rootToPrefixWalk (F : SimpleGraph W) (roots : Finset W) (t : ℕ) (r : roots)
    (x : PosBinTreeNode t) (m : ℕ) (hm : m ≤ x.1.1) :
    (rootToPrefixWalk F roots t r x m hm).IsPath := by
  rw [Walk.isPath_def]; induction m with
  | zero => simp [rootToPrefixWalk]
  | succ m ih =>
    rw [rootToPrefixWalk, Walk.support_concat, List.nodup_append]
    refine ⟨ih (by omega), List.nodup_singleton _, fun v hv u hu heq ↦ ?_⟩
    rw [List.mem_singleton] at hu; subst hu; subst heq
    rcases (mem_support_rootToPrefixWalk F roots t r x m (by omega) _).mp hv with h | ⟨j, hj, h⟩
    · simp at h
    · have hval := congrArg (fun p : PosBinTreeNode t ↦ p.1.1) (Prod.mk.inj (Sum.inr.inj h)).2
      rw [fst_val_posBinTreePrefix, fst_val_posBinTreePrefix] at hval; omega
/-- Canonical root-to-leaf walk in `growBinaryTrees F roots t` from `Sum.inl r.1` to `z`. -/
def rootToLeafWalk (F : SimpleGraph W) (roots : Finset W) (t : ℕ) (r : roots)
    (z : GrowBinaryTreesVert W roots t) (hz : z ∈ treeLeavesAt r) :
    (growBinaryTrees F roots t).Walk (.inl r.1) z :=
  match z, hz with
  | .inl _, hz => Walk.nil.copy rfl (by
      rcases mem_treeLeavesAt.mp hz with ⟨_, h⟩ | ⟨_, _, h⟩ <;> [exact h.symm; cases h])
  | .inr (r', x), hz => (rootToPrefixWalk F roots t r x x.1.1 le_rfl).copy rfl (by
      have hr : r = r' := by
        rcases mem_treeLeavesAt.mp hz with ⟨_, h⟩ | ⟨_, _, h⟩
        · cases h
        · exact (Prod.mk.inj (Sum.inr.inj h)).1.symm
      rw [posBinTreePrefix_self, hr])
/-- `rootToLeafWalk F roots t r z hz` has exact length `t`. -/
@[simp] theorem length_rootToLeafWalk (F : SimpleGraph W) (roots : Finset W) (t : ℕ) (r : roots)
    {z : GrowBinaryTreesVert W roots t} (hz : z ∈ treeLeavesAt r) :
    (rootToLeafWalk F roots t r z hz).length = t := by
  cases z with
  | inl _ => rcases mem_treeLeavesAt.mp hz with ⟨rfl, _⟩ | ⟨_, _, h⟩ <;> [simp [rootToLeafWalk];
      cases h]
  | inr _ =>
    rcases mem_treeLeavesAt.mp hz with ⟨_, h⟩ | ⟨x₀, hx₀, h⟩
    · cases h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
      dsimp [rootToLeafWalk]; rw [Walk.length_copy, length_rootToPrefixWalk, hx₀]
/-- `rootToLeafWalk F roots t r z hz` is a simple path. -/
theorem isPath_rootToLeafWalk (F : SimpleGraph W) (roots : Finset W) (t : ℕ) (r : roots)
    {z : GrowBinaryTreesVert W roots t} (hz : z ∈ treeLeavesAt r) :
    (rootToLeafWalk F roots t r z hz).IsPath := by
  cases z with
  | inl _ => simp [rootToLeafWalk]
  | inr rx =>
    dsimp [rootToLeafWalk]; rw [Walk.isPath_copy]
    exact isPath_rootToPrefixWalk F roots t r rx.2 rx.2.1.1 le_rfl
/-- The support of `rootToLeafWalk F roots t r z hz` is `Sum.inl r.1` plus `branchFinset r z`. -/
@[simp, grind =] theorem mem_support_rootToLeafWalk (F : SimpleGraph W) (roots : Finset W) (t : ℕ)
    (r : roots) {z : GrowBinaryTreesVert W roots t} (hz : z ∈ treeLeavesAt r)
    {v : GrowBinaryTreesVert W roots t} :
    v ∈ (rootToLeafWalk F roots t r z hz).support ↔ v = .inl r.1 ∨ v ∈ branchFinset r z := by
  cases z with
  | inl _ =>
    rcases mem_treeLeavesAt.mp hz with ⟨rfl, h⟩ | ⟨_, _, h⟩
    · cases Sum.inl.inj h; simp [rootToLeafWalk]
    · cases h
  | inr _ =>
    rcases mem_treeLeavesAt.mp hz with ⟨_, h⟩ | ⟨x₀, _, h⟩
    · cases h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
      dsimp [rootToLeafWalk]; rw [Walk.support_copy, mem_support_rootToPrefixWalk]
      refine or_congr_right ?_
      cases v with
      | inl _ => simp
      | inr ry =>
        rcases ry with ⟨r'', y⟩; rw [mem_branchFinset_inr_iff]
        exact ⟨fun ⟨j, hj, h⟩ ↦ let ⟨hr, hy⟩ := Prod.mk.inj (Sum.inr.inj h)
            ⟨hr, ⟨j, Nat.lt_succ_of_le hj⟩, hy⟩,
          fun ⟨hr, ⟨j, hj⟩, hy⟩ ↦ ⟨j, Nat.le_of_lt_succ hj, by rw [hr, hy]⟩⟩

/-- Vertex finset retaining all base vertices `Sum.inl w` together with `branchFinset r z`. -/
noncomputable def keepOneBranchFinset [Fintype W] {roots : Finset W} {t : ℕ} (r : roots)
    (z : GrowBinaryTreesVert W roots t) : Finset (GrowBinaryTreesVert W roots t) :=
  @Finset.filter _ (fun v ↦ (∃ w : W, v = Sum.inl w) ∨ v ∈ branchFinset r z)
    (Classical.decPred _) Finset.univ
theorem keepOneBranchFinset_def [Fintype W] {roots : Finset W} {t : ℕ} (r : roots)
    (z : GrowBinaryTreesVert W roots t) : keepOneBranchFinset r z =
      @Finset.filter _ (fun v ↦ (∃ w : W, v = Sum.inl w) ∨ v ∈ branchFinset r z)
        (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_keepOneBranchFinset [Fintype W] {roots : Finset W} {t : ℕ}
    {r : roots} {z v : GrowBinaryTreesVert W roots t} :
    v ∈ keepOneBranchFinset r z ↔ (∃ w : W, v = Sum.inl w) ∨ v ∈ branchFinset r z := by
  simp [keepOneBranchFinset_def]
theorem keepOneBranchFinset_eq_union [Fintype W] [DecidableEq W] {roots : Finset W} {t : ℕ}
    (r : roots) (z : GrowBinaryTreesVert W roots t) :
    keepOneBranchFinset r z = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ branchFinset r z := by
  ext v; simp [eq_comm (b := v)]
/-- Vertex finset retaining all base vertices `Sum.inl w` together with two branches. -/
noncomputable def keepTwoBranchesFinset [Fintype W] {roots : Finset W} {t : ℕ} (r₁ r₂ : roots)
    (z₁ z₂ : GrowBinaryTreesVert W roots t) : Finset (GrowBinaryTreesVert W roots t) :=
  @Finset.filter _
    (fun v ↦ (∃ w : W, v = Sum.inl w) ∨ v ∈ branchFinset r₁ z₁ ∨ v ∈ branchFinset r₂ z₂)
    (Classical.decPred _) Finset.univ
theorem keepTwoBranchesFinset_def [Fintype W] {roots : Finset W} {t : ℕ} (r₁ r₂ : roots)
    (z₁ z₂ : GrowBinaryTreesVert W roots t) : keepTwoBranchesFinset r₁ r₂ z₁ z₂ =
      @Finset.filter _
        (fun v ↦ (∃ w : W, v = Sum.inl w) ∨ v ∈ branchFinset r₁ z₁ ∨ v ∈ branchFinset r₂ z₂)
        (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_keepTwoBranchesFinset [Fintype W] {roots : Finset W} {t : ℕ}
    {r₁ r₂ : roots} {z₁ z₂ v : GrowBinaryTreesVert W roots t} :
    v ∈ keepTwoBranchesFinset r₁ r₂ z₁ z₂ ↔
      (∃ w : W, v = Sum.inl w) ∨ v ∈ branchFinset r₁ z₁ ∨ v ∈ branchFinset r₂ z₂ := by
  simp [keepTwoBranchesFinset_def]
theorem keepTwoBranchesFinset_eq_union [Fintype W] [DecidableEq W] {roots : Finset W} {t : ℕ}
    (r₁ r₂ : roots) (z₁ z₂ : GrowBinaryTreesVert W roots t) :
    keepTwoBranchesFinset r₁ r₂ z₁ z₂ =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ branchFinset r₁ z₁ ∪ branchFinset r₂ z₂ := by
  ext v; simp only [mem_keepTwoBranchesFinset, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and, eq_comm (b := v), or_assoc]
/-- Cardinality `|W| + t` of `keepOneBranchFinset r z` for any leaf `z ∈ treeLeavesAt r`. -/
theorem card_keepOneBranchFinset [Fintype W] {roots : Finset W} {t : ℕ} {r : roots}
    {z : GrowBinaryTreesVert W roots t} (hz : z ∈ treeLeavesAt r) :
    #(keepOneBranchFinset r z) = Fintype.card W + t := by
  classical
  rw [keepOneBranchFinset_eq_union, Finset.card_union_of_disjoint (disjoint_inl_branchFinset r z),
    Finset.card_map, Finset.card_univ, card_branchFinset hz]
/-- Cardinality `|W| + 2 * t` of `keepTwoBranchesFinset r₁ r₂ z₁ z₂` for `r₁ ≠ r₂`. -/
theorem card_keepTwoBranchesFinset [Fintype W] {roots : Finset W} {t : ℕ} {r₁ r₂ : roots}
    (hne : r₁ ≠ r₂) {z₁ z₂ : GrowBinaryTreesVert W roots t} (hz₁ : z₁ ∈ treeLeavesAt r₁)
    (hz₂ : z₂ ∈ treeLeavesAt r₂) :
    #(keepTwoBranchesFinset r₁ r₂ z₁ z₂) = Fintype.card W + 2 * t := by
  classical
  have hdisj12 : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ branchFinset r₁ z₁)
      (branchFinset r₂ z₂) := Finset.disjoint_union_left.mpr
    ⟨disjoint_inl_branchFinset r₂ z₂, disjoint_branchFinset hne z₁ z₂⟩
  rw [keepTwoBranchesFinset_eq_union, Finset.card_union_of_disjoint hdisj12,
    Finset.card_union_of_disjoint (disjoint_inl_branchFinset r₁ z₁), Finset.card_map,
    Finset.card_univ, card_branchFinset hz₁, card_branchFinset hz₂]; omega
/-- Single-branch rollback leaf-growth certificate. -/
theorem canGrowByLeaves_keepOneBranch [Fintype W] (F : SimpleGraph W) (roots : Finset W) (t : ℕ)
    (r : roots) (z : GrowBinaryTreesVert W roots t) :
    CanGrowByLeaves (growBinaryTrees F roots t) (keepOneBranchFinset r z) Finset.univ :=
  canGrowByLeaves_of_parentClosed F roots t _
    (fun w ↦ mem_keepOneBranchFinset.mpr (Or.inl ⟨w, rfl⟩))
    fun r' y hy hmem ↦ (mem_keepOneBranchFinset.mp hmem).elim (fun ⟨_, hw⟩ ↦ by cases hw)
      fun hb ↦ mem_keepOneBranchFinset.mpr (Or.inr (parentClosed_branchFinset r z r' y hy hb))
/-- In `growBinaryTrees F roots t`, the full vertex set `Finset.univ` grows by leaves from
`keepTwoBranchesFinset r₁ r₂ z₁ z₂`. -/
theorem canGrowByLeaves_keepTwoBranches [Fintype W] (F : SimpleGraph W) (roots : Finset W) (t : ℕ)
    (r₁ r₂ : roots) (z₁ z₂ : GrowBinaryTreesVert W roots t) :
    CanGrowByLeaves (growBinaryTrees F roots t)
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂) Finset.univ :=
  canGrowByLeaves_of_parentClosed F roots t _
    (fun w ↦ mem_keepTwoBranchesFinset.mpr (Or.inl ⟨w, rfl⟩))
    fun r' y hy hmem ↦ match mem_keepTwoBranchesFinset.mp hmem with
      | Or.inl ⟨_, hw⟩ => by cases hw
      | Or.inr (Or.inl hb₁) => mem_keepTwoBranchesFinset.mpr
          (Or.inr (Or.inl (parentClosed_branchFinset r₁ z₁ r' y hy hb₁)))
      | Or.inr (Or.inr hb₂) => mem_keepTwoBranchesFinset.mpr
          (Or.inr (Or.inr (parentClosed_branchFinset r₂ z₂ r' y hy hb₂)))
theorem leaf_mem_keepOneBranchFinset [Fintype W] {roots : Finset W} {t : ℕ} {r : roots}
    {z : GrowBinaryTreesVert W roots t} (hz : z ∈ treeLeavesAt r) :
    z ∈ keepOneBranchFinset r z := by
  rcases mem_treeLeavesAt.mp hz with ⟨_, rfl⟩ | ⟨x, _, rfl⟩
  · exact mem_keepOneBranchFinset.mpr (Or.inl ⟨r.1, rfl⟩)
  · exact mem_keepOneBranchFinset.mpr (Or.inr
      (mem_branchFinset_inr_iff.mpr ⟨rfl, Fin.last x.1.1, (posBinTreePrefix_self x).symm⟩))
theorem leaf_mem_keepTwoBranchesFinset_left [Fintype W] {roots : Finset W} {t : ℕ}
    (r₁ r₂ : roots) {z₁ : GrowBinaryTreesVert W roots t} (hz₁ : z₁ ∈ treeLeavesAt r₁)
    (z₂ : GrowBinaryTreesVert W roots t) :
    z₁ ∈ keepTwoBranchesFinset r₁ r₂ z₁ z₂ :=
  (mem_keepOneBranchFinset.mp (leaf_mem_keepOneBranchFinset hz₁)).elim
    (mem_keepTwoBranchesFinset.mpr ∘ Or.inl) (mem_keepTwoBranchesFinset.mpr ∘ Or.inr ∘ Or.inl)
theorem leaf_mem_keepTwoBranchesFinset_right [Fintype W] {roots : Finset W} {t : ℕ}
    (r₁ r₂ : roots) (z₁ : GrowBinaryTreesVert W roots t)
    {z₂ : GrowBinaryTreesVert W roots t} (hz₂ : z₂ ∈ treeLeavesAt r₂) :
    z₂ ∈ keepTwoBranchesFinset r₁ r₂ z₁ z₂ :=
  (mem_keepOneBranchFinset.mp (leaf_mem_keepOneBranchFinset hz₂)).elim
    (mem_keepTwoBranchesFinset.mpr ∘ Or.inl) (mem_keepTwoBranchesFinset.mpr ∘ Or.inr ∘ Or.inr)
private lemma degree_induce_eq_card_inter {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) (v : (S : Set α))
    [DecidableRel (G.induce (S : Set α)).Adj] :
    (G.induce (S : Set α)).degree v = #(G.neighborFinset v.1 ∩ S) := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1; ext x; simp [and_comm]
private lemma degree_induce_le_degree {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) (v : (S : Set α))
    [DecidableRel (G.induce (S : Set α)).Adj] :
    (G.induce (S : Set α)).degree v ≤ G.degree v.1 := by
  classical
  rw [degree_induce_eq_card_inter, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

/-- Inside the induced subgraph on `keepOneBranchFinset r z`, any leaf `z ∈ treeLeavesAt r` has
degree at most `1` whenever `F.degree r.1 ≤ 1`. -/
theorem degree_induce_keepOneBranch_leaf_le_one [Fintype W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {roots : Finset W} {t : ℕ} {r : roots}
    {z : GrowBinaryTreesVert W roots t} (hz : z ∈ treeLeavesAt r) (hr : F.degree r.1 ≤ 1)
    [DecidableRel ((growBinaryTrees F roots t).induce
      (keepOneBranchFinset r z : Set (GrowBinaryTreesVert W roots t))).Adj] :
    ((growBinaryTrees F roots t).induce
      (keepOneBranchFinset r z : Set (GrowBinaryTreesVert W roots t))).degree
      ⟨z, leaf_mem_keepOneBranchFinset hz⟩ ≤ 1 := by
  classical
  rcases mem_treeLeavesAt.mp hz with ⟨rfl, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (degree_induce_le_degree _ _ _).trans (by rw [degree_growBinaryTrees_inl]; simp [hr])
  · exact (degree_induce_le_degree _ _ _).trans (by rw [degree_growBinaryTrees_inr]; simp [hx])

/-- Every vertex in the induced subgraph on `keepTwoBranchesFinset r₁ r₂ z₁ z₂` has degree at
most `3` whenever `F` has maximum degree at most `3` and roots in `roots` have degree at most `1`
in `F`. -/
theorem degree_induce_keepTwoBranches_le_three [Fintype W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {roots : Finset W} {t : ℕ} (hdeg : ∀ w : W, F.degree w ≤ 3)
    (hroots : ∀ r ∈ roots, F.degree r ≤ 1) (r₁ r₂ : roots)
    (z₁ z₂ : GrowBinaryTreesVert W roots t)
    [DecidableRel ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).Adj]
    (v : (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))) :
    ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).degree v ≤ 3 := by
  classical
  exact (degree_induce_le_degree _ _ v).trans (degree_growBinaryTrees_le_three hdeg hroots v.1)

/-- In the induced subgraph on `keepTwoBranchesFinset r₁ r₂ z₁ z₂`, every base vertex `Sum.inl w`
distinct from `r₁.1` and `r₂.1` retains its exact base degree `F.degree w`. -/
theorem degree_induce_keepTwoBranches_inl_of_ne [Fintype W] (F : SimpleGraph W)
    [DecidableRel F.Adj] {roots : Finset W} {t : ℕ} (r₁ r₂ : roots)
    (z₁ z₂ : GrowBinaryTreesVert W roots t) {w : W} (hw₁ : w ≠ r₁.1) (hw₂ : w ≠ r₂.1)
    [DecidableRel ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).Adj] :
    ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).degree
      ⟨Sum.inl w, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨w, rfl⟩)⟩ = F.degree w := by
  classical
  rw [degree_induce_eq_card_inter, ← card_neighborFinset_eq_degree]
  let inlEmb : W ↪ GrowBinaryTreesVert W roots t := ⟨Sum.inl, Sum.inl_injective⟩
  have hset : (growBinaryTrees F roots t).neighborFinset (Sum.inl w) ∩
      keepTwoBranchesFinset r₁ r₂ z₁ z₂ = (F.neighborFinset w).map inlEmb := by
    ext v; cases v with
    | inl _ => simp [inlEmb]
    | inr ry =>
      rcases ry with ⟨r', y⟩
      refine iff_of_false (fun hmem ↦ ?_) (by simp [inlEmb])
      obtain ⟨hadj, hkeep⟩ := Finset.mem_inter.mp hmem
      have hwr' : w = r'.1 := ((mem_neighborFinset _ _ _).mp hadj).1
      rcases mem_keepTwoBranchesFinset.mp hkeep with ⟨_, h⟩ | hb₁ | hb₂
      · cases h
      · exact hw₁ (hwr'.trans (congrArg Subtype.val (eq_root_of_inr_mem_branchFinset hb₁)))
      · exact hw₂ (hwr'.trans (congrArg Subtype.val (eq_root_of_inr_mem_branchFinset hb₂)))
  rw [hset, Finset.card_map]

/-- In the induced subgraph on `keepTwoBranchesFinset r₁ r₂ z₁ z₂` (`r₁ ≠ r₂`,
`z₁ ∈ treeLeavesAt r₁`), `Sum.inl r₁.1` has degree `F.degree r₁.1 + if 1 ≤ t then 1 else 0`. -/
theorem degree_induce_keepTwoBranches_inl_left [Fintype W] (F : SimpleGraph W)
    [DecidableRel F.Adj] {roots : Finset W} {t : ℕ} {r₁ r₂ : roots} (hne : r₁ ≠ r₂)
    {z₁ : GrowBinaryTreesVert W roots t} (hz₁ : z₁ ∈ treeLeavesAt r₁)
    (z₂ : GrowBinaryTreesVert W roots t)
    [DecidableRel ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).Adj] :
    ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).degree
      ⟨Sum.inl r₁.1, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨r₁.1, rfl⟩)⟩ =
      F.degree r₁.1 + if 1 ≤ t then 1 else 0 := by
  classical
  rw [degree_induce_eq_card_inter, ← card_neighborFinset_eq_degree]
  let inlEmb : W ↪ GrowBinaryTreesVert W roots t := ⟨Sum.inl, Sum.inl_injective⟩
  rcases mem_treeLeavesAt.mp hz₁ with ⟨rfl, rfl⟩ | ⟨x, hx, rfl⟩
  · have hset : (growBinaryTrees F roots 0).neighborFinset (Sum.inl r₁.1) ∩
        keepTwoBranchesFinset r₁ r₂ (Sum.inl r₁.1) z₂ = (F.neighborFinset r₁.1).map inlEmb := by
      ext v; cases v with | inl _ => simp [inlEmb] | inr ry => exact Fin.elim0 ry.2.1
    rw [hset, Finset.card_map]; simp
  · have ht1 : 1 ≤ t := by omega
    let p₀ : GrowBinaryTreesVert W roots t := .inr (r₁, posBinTreePrefix x 0 (by omega))
    have hp₀_mem : p₀ ∈ branchFinset r₁ (.inr (r₁, x)) :=
      mem_branchFinset_inr_iff.mpr ⟨rfl, 0, rfl⟩
    have hset : (growBinaryTrees F roots t).neighborFinset (Sum.inl r₁.1) ∩
        keepTwoBranchesFinset r₁ r₂ (.inr (r₁, x)) z₂ =
        insert p₀ ((F.neighborFinset r₁.1).map inlEmb) := by
      ext v; cases v with
      | inl _ => simp [p₀, inlEmb]
      | inr ry =>
        rcases ry with ⟨r', y⟩
        rw [Finset.mem_inter, mem_neighborFinset, growBinaryTrees_adj_inl_inr,
          mem_keepTwoBranchesFinset, Finset.mem_insert]
        refine ⟨fun ⟨⟨hr', hy0⟩, hkeep⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hkeep with ⟨_, h⟩ | hb₁ | hb₂
          · cases h
          · obtain ⟨rfl, j, rfl⟩ := mem_branchFinset_inr_iff.mp hb₁
            have hj0 : j = 0 := Fin.ext (by simpa using hy0)
            subst hj0; exact Or.inl rfl
          · exact (hne ((Subtype.ext hr').trans (eq_root_of_inr_mem_branchFinset hb₂))).elim
        · rcases h with hp | hmap
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hp)
            exact ⟨⟨rfl, rfl⟩, Or.inr (Or.inl hp₀_mem)⟩
          · simp [inlEmb] at hmap
    have hnot : p₀ ∉ (F.neighborFinset r₁.1).map inlEmb := by simp [p₀, inlEmb]
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]; simp [ht1]

/-- Symmetric right-root version of `degree_induce_keepTwoBranches_inl_left`. -/
theorem degree_induce_keepTwoBranches_inl_right [Fintype W] (F : SimpleGraph W)
    [DecidableRel F.Adj] {roots : Finset W} {t : ℕ} {r₁ r₂ : roots} (hne : r₁ ≠ r₂)
    (z₁ : GrowBinaryTreesVert W roots t)
    {z₂ : GrowBinaryTreesVert W roots t} (hz₂ : z₂ ∈ treeLeavesAt r₂)
    [DecidableRel ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).Adj] :
    ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).degree
      ⟨Sum.inl r₂.1, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨r₂.1, rfl⟩)⟩ =
      F.degree r₂.1 + if 1 ≤ t then 1 else 0 := by
  have hcomm : keepTwoBranchesFinset r₁ r₂ z₁ z₂ = keepTwoBranchesFinset r₂ r₁ z₂ z₁ := by
    ext v; simp only [mem_keepTwoBranchesFinset]; tauto
  let e : (growBinaryTrees F roots t).induce
        (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t)) ≃g
      (growBinaryTrees F roots t).induce
        (keepTwoBranchesFinset r₂ r₁ z₂ z₁ : Set (GrowBinaryTreesVert W roots t)) :=
    { toFun := fun v ↦ ⟨v.1, hcomm ▸ v.2⟩, invFun := fun v ↦ ⟨v.1, hcomm.symm ▸ v.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  classical
  rw [← e.degree_eq]; exact degree_induce_keepTwoBranches_inl_left F hne.symm hz₂ z₁

/-- In the induced subgraph on `keepTwoBranchesFinset r₁ r₂ z₁ z₂`, the leaf
`z₁ ∈ treeLeavesAt r₁` has degree at most `1` whenever `F.degree r₁.1 ≤ 1`. -/
theorem degree_induce_keepTwoBranches_leaf_left [Fintype W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {roots : Finset W} {t : ℕ} {r₁ r₂ : roots}
    {z₁ : GrowBinaryTreesVert W roots t} (hz₁ : z₁ ∈ treeLeavesAt r₁)
    (z₂ : GrowBinaryTreesVert W roots t) (hr₁ : F.degree r₁.1 ≤ 1)
    [DecidableRel ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).Adj] :
    ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).degree
      ⟨z₁, leaf_mem_keepTwoBranchesFinset_left r₁ r₂ hz₁ z₂⟩ ≤ 1 := by
  classical
  rcases mem_treeLeavesAt.mp hz₁ with ⟨rfl, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (degree_induce_le_degree _ _ _).trans (by rw [degree_growBinaryTrees_inl]; simp [hr₁])
  · exact (degree_induce_le_degree _ _ _).trans (by rw [degree_growBinaryTrees_inr]; simp [hx])

/-- Symmetric right-leaf version of `degree_induce_keepTwoBranches_leaf_left`. -/
theorem degree_induce_keepTwoBranches_leaf_right [Fintype W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {roots : Finset W} {t : ℕ} {r₁ r₂ : roots}
    (z₁ : GrowBinaryTreesVert W roots t)
    {z₂ : GrowBinaryTreesVert W roots t} (hz₂ : z₂ ∈ treeLeavesAt r₂) (hr₂ : F.degree r₂.1 ≤ 1)
    [DecidableRel ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).Adj] :
    ((growBinaryTrees F roots t).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set (GrowBinaryTreesVert W roots t))).degree
      ⟨z₂, leaf_mem_keepTwoBranchesFinset_right r₁ r₂ z₁ hz₂⟩ ≤ 1 := by
  classical
  rcases mem_treeLeavesAt.mp hz₂ with ⟨rfl, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (degree_induce_le_degree _ _ _).trans (by rw [degree_growBinaryTrees_inl]; simp [hr₂])
  · exact (degree_induce_le_degree _ _ _).trans (by rw [degree_growBinaryTrees_inr]; simp [hx])

end GrowBinaryTrees

/-! ### 5. Double Brooms $T_{\ell, t}$ -/

section DoubleBroom

/-- Vertex set of the double broom $T_{\ell, t}$. -/
abbrev DoubleBroomVert (ℓ t : ℕ) :=
  GrowBinaryTreesVert (Fin (ℓ + 1)) ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t
/-- The double broom graph $T_{\ell, t}$ of spine length `ℓ` and binary-brush depth `t`. -/
def doubleBroomGraph (ℓ t : ℕ) : SimpleGraph (DoubleBroomVert ℓ t) :=
  growBinaryTrees (pathGraph (ℓ + 1)) ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t
theorem doubleBroomGraph_def (ℓ t : ℕ) : doubleBroomGraph ℓ t =
    growBinaryTrees (pathGraph (ℓ + 1)) ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t := by rfl
/-- Decidability of adjacency in `doubleBroomGraph ℓ t`. -/
noncomputable instance instDecidableRelDoubleBroomGraphAdj (ℓ t : ℕ) :
    DecidableRel (doubleBroomGraph ℓ t).Adj :=
  inferInstanceAs (DecidableRel
    (growBinaryTrees (pathGraph (ℓ + 1)) ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t).Adj)
/-- Canonical induced spine embedding `pathGraph (ℓ + 1) ↪g doubleBroomGraph ℓ t`. -/
def doubleBroomSpineEmb (ℓ t : ℕ) : pathGraph (ℓ + 1) ↪g doubleBroomGraph ℓ t where
  toFun := Sum.inl; inj' := Sum.inl_injective; map_rel_iff' := Iff.rfl
@[simp, grind =] theorem doubleBroomSpineEmb_apply (ℓ t : ℕ) (i : Fin (ℓ + 1)) :
    doubleBroomSpineEmb ℓ t i = Sum.inl i := by rfl
/-- `doubleBroomGraph ℓ t` is a successive leaf extension of its spine `pathGraph (ℓ + 1)`. -/
theorem isSuccessiveLeafExtension_doubleBroomSpineEmb (ℓ t : ℕ) :
    IsSuccessiveLeafExtension (doubleBroomSpineEmb ℓ t) :=
  isSuccessiveLeafExtension_growBinaryTreesInl _ _ t
/-- Monotonicity upgrade: for `F ≤ pathGraph (ℓ + 1)`, growing binary trees gives a subgraph of
`doubleBroomGraph ℓ t`. -/
theorem growBinaryTrees_le_doubleBroomGraph {ℓ : ℕ} {F : SimpleGraph (Fin (ℓ + 1))}
    (hF : F ≤ pathGraph (ℓ + 1)) (t : ℕ) :
    growBinaryTrees F ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t ≤ doubleBroomGraph ℓ t :=
  growBinaryTrees_mono hF _ t
/-- Upgrades a copy of `growBinaryTrees F {0, Fin.last ℓ} t` that agrees on spine vertices with a
copy of `pathGraph (ℓ + 1)` into a copy of `doubleBroomGraph ℓ t`. -/
def doubleBroomCopyOfBaseCopy {V : Type*} {H : SimpleGraph V} {ℓ t : ℕ}
    {F : SimpleGraph (Fin (ℓ + 1))} (φ_spine : (pathGraph (ℓ + 1)).Copy H)
    (ψ : (growBinaryTrees F ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t).Copy H)
    (hagree : ∀ i : Fin (ℓ + 1), ψ (Sum.inl i) = φ_spine i) :
    (doubleBroomGraph ℓ t).Copy H where
  toHom :=
    { toFun := ψ
      map_rel' := fun {z₁ z₂} hadj ↦ by
        rw [doubleBroomGraph_def] at hadj
        cases z₁ with
        | inl i =>
          cases z₂ with
          | inl j => rw [hagree i, hagree j]; exact φ_spine.toHom.map_adj hadj
          | inr _ => exact ψ.toHom.map_adj hadj
        | inr _ => cases z₂ <;> exact ψ.toHom.map_adj hadj }
  injective' := ψ.injective
@[simp] theorem doubleBroomCopyOfBaseCopy_apply {V : Type*} {H : SimpleGraph V} {ℓ t : ℕ}
    {F : SimpleGraph (Fin (ℓ + 1))} (φ_spine : (pathGraph (ℓ + 1)).Copy H)
    (ψ : (growBinaryTrees F ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t).Copy H)
    (hagree : ∀ i : Fin (ℓ + 1), ψ (Sum.inl i) = φ_spine i) (z : DoubleBroomVert ℓ t) :
    doubleBroomCopyOfBaseCopy φ_spine ψ hagree z = ψ z := by rfl
/-- Exact vertex count `ℓ + 1 + 2 * (2 ^ (t + 1) - 2)` of $T_{\ell, t}$ when `1 ≤ ℓ`. -/
theorem card_doubleBroomVert {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : ℕ) :
    Fintype.card (DoubleBroomVert ℓ t) = ℓ + 1 + 2 * (2 ^ (t + 1) - 2) := by
  have hne : (0 : Fin (ℓ + 1)) ≠ Fin.last ℓ := by simp [Fin.ext_iff]; omega
  rw [card_growBinaryTreesVert, Fintype.card_fin, Finset.card_pair hne]
/-- Upper bound `|V(T_{\ell, t})| ≤ ℓ + 4 * 2 ^ t` valid for all `ℓ, t : ℕ`. -/
theorem card_doubleBroomVert_le (ℓ t : ℕ) :
    Fintype.card (DoubleBroomVert ℓ t) ≤ ℓ + 4 * 2 ^ t := by
  rw [card_growBinaryTreesVert, Fintype.card_fin]
  have hroots : #({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) ≤ 2 := Finset.card_insert_le _ _
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hmul := Nat.mul_le_mul_right (2 ^ (t + 1) - 2) hroots; omega
private lemma degree_pathGraph_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  let cand : Finset (Fin n) := (if h1 : 0 < i.1 then {⟨i.1 - 1, by omega⟩} else ∅) ∪
    (if h2 : i.1 + 1 < n then {⟨i.1 + 1, h2⟩} else ∅)
  have hsub : (pathGraph n).neighborFinset i ⊆ cand := fun j hj ↦ by
    rcases pathGraph_adj.mp ((mem_neighborFinset _ i j).mp hj) with hs | hp
    · refine Finset.mem_union_right _ ?_; have h2 : i.1 + 1 < n := hs ▸ j.2
      simp [h2, Fin.ext_iff, hs.symm]
    · refine Finset.mem_union_left _ ?_; have h1 : 0 < i.1 := by omega
      simp only [h1, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff]; omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have hc1 : #(if h1 : 0 < i.1 then ({⟨i.1 - 1, by omega⟩} : Finset (Fin n)) else ∅) ≤ 1 := by
    split_ifs <;> simp
  have hc2 : #(if h2 : i.1 + 1 < n then ({⟨i.1 + 1, h2⟩} : Finset (Fin n)) else ∅) ≤ 1 := by
    split_ifs <;> simp
  omega
private lemma degree_pathGraph_endpoint_le_one (ℓ : ℕ) :
    (pathGraph (ℓ + 1)).degree (0 : Fin (ℓ + 1)) ≤ 1 ∧
      (pathGraph (ℓ + 1)).degree (Fin.last ℓ) ≤ 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hempty : ∀ i : Fin 1, (pathGraph 1).neighborFinset i = ∅ := fun i ↦ by
      ext j; simp [Fin.eq_zero i, Fin.eq_zero j]
    rw [hempty 0, hempty (Fin.last 0)]; simp
  · refine ⟨(Finset.card_le_card (t := {⟨1, by omega⟩}) fun j hj ↦ ?_).trans (by simp),
      (Finset.card_le_card (t := {⟨ℓ - 1, by omega⟩}) fun j hj ↦ ?_).trans (by simp)⟩
    · have hadj := pathGraph_adj.mp ((mem_neighborFinset _ _ j).mp hj)
      simp only [Fin.val_zero, zero_add, Finset.mem_singleton, Fin.ext_iff] at hadj ⊢; omega
    · have hadj := pathGraph_adj.mp ((mem_neighborFinset _ _ j).mp hj); have hjlt := j.2
      simp only [Fin.val_last, Finset.mem_singleton, Fin.ext_iff] at hadj ⊢; omega
/-- Every vertex of the double broom `doubleBroomGraph ℓ t` has degree at most `3`. -/
theorem degree_doubleBroomGraph_le_three (ℓ t : ℕ) (z : DoubleBroomVert ℓ t) :
    (doubleBroomGraph ℓ t).degree z ≤ 3 := by
  change (growBinaryTrees (pathGraph (ℓ + 1))
    ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t).degree z ≤ 3
  refine degree_growBinaryTrees_le_three
    (fun i ↦ (degree_pathGraph_le_two (ℓ + 1) i).trans (by omega)) (fun r hr ↦ ?_) z
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact (degree_pathGraph_endpoint_le_one ℓ).1
  · rw [Finset.mem_singleton.mp hr']; exact (degree_pathGraph_endpoint_le_one ℓ).2
/-- Every double broom `doubleBroomGraph ℓ t` is a tree. -/
theorem isTree_doubleBroomGraph (ℓ t : ℕ) : (doubleBroomGraph ℓ t).IsTree :=
  isTree_of_isSuccessiveLeafExtension
    (isSuccessiveLeafExtension_doubleBroomSpineEmb ℓ t) (isTree_pathGraph_add_one ℓ)
/-- Left root `0` of `doubleBroomGraph ℓ t` in `{0, Fin.last ℓ}`. -/
def doubleBroomLeftRoot (ℓ : ℕ) : ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) := ⟨0, by simp⟩
/-- Right root `Fin.last ℓ` of `doubleBroomGraph ℓ t` in `{0, Fin.last ℓ}`. -/
def doubleBroomRightRoot (ℓ : ℕ) : ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) := ⟨Fin.last ℓ, by simp⟩
/-- Left brush leaf finset of `doubleBroomGraph ℓ t` (size `2 ^ t`). -/
def doubleBroomLeftLeaves (ℓ t : ℕ) : Finset (DoubleBroomVert ℓ t) :=
  treeLeavesAt (t := t) (doubleBroomLeftRoot ℓ)
theorem doubleBroomLeftLeaves_def (ℓ t : ℕ) :
    doubleBroomLeftLeaves ℓ t = treeLeavesAt (t := t) (doubleBroomLeftRoot ℓ) := by rfl
/-- Right brush leaf finset of `doubleBroomGraph ℓ t` (size `2 ^ t`). -/
def doubleBroomRightLeaves (ℓ t : ℕ) : Finset (DoubleBroomVert ℓ t) :=
  treeLeavesAt (t := t) (doubleBroomRightRoot ℓ)
theorem doubleBroomRightLeaves_def (ℓ t : ℕ) :
    doubleBroomRightLeaves ℓ t = treeLeavesAt (t := t) (doubleBroomRightRoot ℓ) := by rfl
@[simp] theorem card_doubleBroomLeftLeaves (ℓ t : ℕ) :
    #(doubleBroomLeftLeaves ℓ t) = 2 ^ t := card_treeLeavesAt (doubleBroomLeftRoot ℓ)
@[simp] theorem card_doubleBroomRightLeaves (ℓ t : ℕ) :
    #(doubleBroomRightLeaves ℓ t) = 2 ^ t := card_treeLeavesAt (doubleBroomRightRoot ℓ)
/-- For `1 ≤ ℓ`, the left and right brush leaf finsets of `doubleBroomGraph ℓ t` are disjoint. -/
theorem disjoint_doubleBroomLeftLeaves_doubleBroomRightLeaves {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : ℕ) :
    Disjoint (doubleBroomLeftLeaves ℓ t) (doubleBroomRightLeaves ℓ t) :=
  disjoint_treeLeavesAt fun heq ↦ by
    have hval := congrArg (fun r : ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) ↦ r.1.1) heq
    simp [doubleBroomLeftRoot, doubleBroomRightRoot] at hval; omega
private def pathGraphPrefixWalk (n : ℕ) :
    (k : ℕ) → (hk : k ≤ n) → (pathGraph (n + 1)).Walk 0 ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => Walk.nil
  | k + 1, hk => (pathGraphPrefixWalk n k (by omega)).concat (by simp [pathGraph_adj])
private lemma length_pathGraphPrefixWalk (n k : ℕ) (hk : k ≤ n) :
    (pathGraphPrefixWalk n k hk).length = k := by
  induction k with | zero => rfl | succ k ih => rw [pathGraphPrefixWalk, Walk.length_concat, ih]
private lemma mem_support_pathGraphPrefixWalk (n k : ℕ) (hk : k ≤ n) (i : Fin (n + 1)) :
    i ∈ (pathGraphPrefixWalk n k hk).support ↔ i.1 ≤ k := by
  induction k with
  | zero => dsimp [pathGraphPrefixWalk]; rw [List.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
  | succ k ih =>
    rw [pathGraphPrefixWalk, Walk.support_concat, List.mem_append, List.mem_singleton, ih,
      Fin.ext_iff]; dsimp only; omega
private lemma isPath_pathGraphPrefixWalk (n k : ℕ) (hk : k ≤ n) :
    (pathGraphPrefixWalk n k hk).IsPath := by
  rw [Walk.isPath_def]; induction k with
  | zero => simp [pathGraphPrefixWalk]
  | succ k ih =>
    rw [pathGraphPrefixWalk, Walk.support_concat, List.nodup_append]
    refine ⟨ih (by omega), List.nodup_singleton _, fun v hv u hu heq ↦ ?_⟩
    rw [List.mem_singleton] at hu; subst hu; subst heq
    have hvle := (mem_support_pathGraphPrefixWalk n k (by omega) _).mp hv; dsimp at hvle; omega
private lemma isPath_append_of_inter_support_eq {V : Type*} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ v : V, v ∈ p.support → v ∈ q.support → v = b) : (p.append q).IsPath := by
  cases q with
  | nil => simpa using hp
  | @cons _ d _ hadj q' =>
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    have hq_nodup := hq.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hq_nodup
    refine ⟨hp.support_nodup, hq_nodup.2, fun v hvp u huq heq ↦ ?_⟩; subst heq
    have hvq : v ∈ (Walk.cons hadj q').support := by
      rw [Walk.support_cons]; exact List.mem_cons_of_mem b huq
    exact hq_nodup.1 (hinter v hvp hvq ▸ huq)

/-- **Double-broom leaf-to-leaf spine-covering path**: for `1 ≤ ℓ`, every left leaf
`u ∈ doubleBroomLeftLeaves ℓ t` and every right leaf `w ∈ doubleBroomRightLeaves ℓ t` are joined
in `doubleBroomGraph ℓ t` by a simple path of exact length `ℓ + 2 * t` whose support contains
every spine vertex `Sum.inl i` (`i : Fin (ℓ + 1)`). -/
theorem exists_doubleBroom_leaf_to_leaf_path {ℓ t : ℕ} (hℓ : 1 ≤ ℓ)
    {u w : DoubleBroomVert ℓ t} (hu : u ∈ doubleBroomLeftLeaves ℓ t)
    (hw : w ∈ doubleBroomRightLeaves ℓ t) :
    ∃ p : (doubleBroomGraph ℓ t).Walk u w,
      p.IsPath ∧ p.length = ℓ + 2 * t ∧ ∀ i : Fin (ℓ + 1), Sum.inl i ∈ p.support := by
  let B := growBinaryTrees (pathGraph (ℓ + 1)) ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t
  change ∃ p : B.Walk u w,
    p.IsPath ∧ p.length = ℓ + 2 * t ∧ ∀ i : Fin (ℓ + 1), Sum.inl i ∈ p.support
  have hu' : u ∈ treeLeavesAt (doubleBroomLeftRoot ℓ) := hu
  have hw' : w ∈ treeLeavesAt (doubleBroomRightRoot ℓ) := hw
  let spineEmb := growBinaryTreesInl (pathGraph (ℓ + 1))
    ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) t
  let pL := (rootToLeafWalk (pathGraph (ℓ + 1)) _ t (doubleBroomLeftRoot ℓ) u hu').reverse
  have hL0 : spineEmb 0 = Sum.inl (doubleBroomLeftRoot ℓ).1 := rfl
  have hR0 : spineEmb (Fin.last ℓ) = Sum.inl (doubleBroomRightRoot ℓ).1 := rfl
  let pM : B.Walk (.inl (doubleBroomLeftRoot ℓ).1) (.inl (doubleBroomRightRoot ℓ).1) :=
    ((pathGraphPrefixWalk ℓ ℓ le_rfl).map spineEmb.toHom).copy hL0 hR0
  let pR := rootToLeafWalk (pathGraph (ℓ + 1)) _ t (doubleBroomRightRoot ℓ) w hw'
  have hpL_path : pL.IsPath := (isPath_rootToLeafWalk _ _ t _ hu').reverse
  have hpM_path : pM.IsPath := (Walk.isPath_copy _ _ _).mpr
    ((isPath_pathGraphPrefixWalk ℓ ℓ le_rfl).map spineEmb.injective)
  have hpR_path : pR.IsPath := isPath_rootToLeafWalk _ _ t _ hw'
  have hpLM_path : (pL.append pM).IsPath := by
    refine isPath_append_of_inter_support_eq hpL_path hpM_path fun v hvL hvM ↦ ?_
    dsimp [pL] at hvL
    rw [Walk.support_reverse, List.mem_reverse, mem_support_rootToLeafWalk] at hvL
    dsimp [pM] at hvM; rw [Walk.support_copy, Walk.support_map, List.mem_map] at hvM
    obtain ⟨i, -, hi⟩ := hvM
    rw [show spineEmb.toHom i = Sum.inl i from rfl] at hi; subst hi
    exact hvL.elim id fun hb ↦ (notMem_branchFinset_inl _ _ i hb).elim
  have hpLMR_path : ((pL.append pM).append pR).IsPath := by
    refine isPath_append_of_inter_support_eq hpLM_path hpR_path fun v hvLM hvR ↦ ?_
    refine (mem_support_rootToLeafWalk _ _ t _ hw').mp hvR |>.elim id fun hbR ↦ ?_
    rcases (Walk.mem_support_append_iff pL pM).mp hvLM with hvL | hvM
    · dsimp [pL] at hvL
      rw [Walk.support_reverse, List.mem_reverse, mem_support_rootToLeafWalk] at hvL
      rcases hvL with rfl | hbL
      · exact (notMem_branchFinset_inl _ _ _ hbR).elim
      · have hne : doubleBroomLeftRoot ℓ ≠ doubleBroomRightRoot ℓ := fun heq ↦ by
          have hval := congrArg (fun r : ({0, Fin.last ℓ} : Finset (Fin (ℓ + 1))) ↦ r.1.1) heq
          simp [doubleBroomLeftRoot, doubleBroomRightRoot] at hval; omega
        exact (Finset.disjoint_left.mp (disjoint_branchFinset hne u w) hbL hbR).elim
    · dsimp [pM] at hvM; rw [Walk.support_copy, Walk.support_map, List.mem_map] at hvM
      obtain ⟨i, -, hi⟩ := hvM
      rw [show spineEmb.toHom i = Sum.inl i from rfl] at hi; subst hi
      exact (notMem_branchFinset_inl _ _ i hbR).elim
  refine ⟨(pL.append pM).append pR, hpLMR_path, ?_, fun i ↦ ?_⟩
  · rw [Walk.length_append, Walk.length_append]; dsimp [pL, pM, pR]
    rw [Walk.length_reverse, length_rootToLeafWalk, Walk.length_copy, Walk.length_map,
      length_pathGraphPrefixWalk, length_rootToLeafWalk]; omega
  · refine (Walk.mem_support_append_iff _ _).mpr
      (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inr ?_)))
    dsimp [pM]; rw [Walk.support_copy, Walk.support_map, List.mem_map]
    exact ⟨i, (mem_support_pathGraphPrefixWalk ℓ ℓ le_rfl i).mpr (Nat.le_of_lt_succ i.2), rfl⟩

end DoubleBroom

/-! ### 6. Stage 2 Binary-Tree Depth Arithmetic -/

section Stage2Arithmetic

private lemma exists_pow_two_ge_of_two_le (n : ℕ) (δ : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    ∃ t : ℕ, δ * (n : ℝ) ≤ ((i / 2 : ℕ) : ℝ) * (2 : ℝ) ^ t := by
  let m : ℕ := Nat.ceil (δ * (n : ℝ))
  have hm_le : δ * (n : ℝ) ≤ 1 * (2 : ℝ) ^ m := by
    have h1 : δ * (n : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast m.lt_two_pow_self.le)
    simpa using h1
  have hi2 : (1 : ℝ) ≤ ((i / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i / 2 by omega)
  exact ⟨m, hm_le.trans (mul_le_mul_of_nonneg_right hi2 (by positivity))⟩

/-- Minimal binary-tree depth `t` such that `⌊i / 2⌋ * 2 ^ t ≥ δ * n` when `2 ≤ i`
(and `0` when `i < 2`). -/
noncomputable def stage2TreeDepth (n i : ℕ) (δ : ℝ) : ℕ :=
  if hi : 2 ≤ i then
    @Nat.find (fun t ↦ δ * (n : ℝ) ≤ ((i / 2 : ℕ) : ℝ) * (2 : ℝ) ^ t)
      (Classical.decPred _) (exists_pow_two_ge_of_two_le n δ hi)
  else 0

@[simp] theorem stage2TreeDepth_of_lt_two {n i : ℕ} (hi : i < 2) (δ : ℝ) :
    stage2TreeDepth n i δ = 0 := by
  have hnot : ¬ 2 ≤ i := by omega
  simp [stage2TreeDepth, hnot]

/-- Leaf-count threshold satisfied by `stage2TreeDepth n i δ` for `2 ≤ i`:
`δ * n ≤ ⌊i / 2⌋ * 2 ^ (stage2TreeDepth n i δ)`. -/
theorem le_mul_two_pow_stage2TreeDepth {n i : ℕ} (hi : 2 ≤ i) (δ : ℝ) :
    δ * (n : ℝ) ≤ ((i / 2 : ℕ) : ℝ) * (2 : ℝ) ^ stage2TreeDepth n i δ := by
  simp only [stage2TreeDepth, hi, ↓reduceDIte]
  exact @Nat.find_spec (fun t ↦ δ * (n : ℝ) ≤ ((i / 2 : ℕ) : ℝ) * (2 : ℝ) ^ t)
    (Classical.decPred _) (exists_pow_two_ge_of_two_le n δ hi)

/-- Specialization of `le_mul_two_pow_stage2TreeDepth` at `i = 2`:
`δ * n ≤ 2 ^ (stage2TreeDepth n 2 δ)`. -/
theorem le_two_pow_stage2TreeDepth_two (n : ℕ) (δ : ℝ) :
    δ * (n : ℝ) ≤ (2 : ℝ) ^ stage2TreeDepth n 2 δ := by
  simpa using le_mul_two_pow_stage2TreeDepth (n := n) (i := 2) le_rfl δ

/-- Minimality characterization of `stage2TreeDepth n i δ` for `2 ≤ i`. -/
theorem stage2TreeDepth_le_iff {n i m : ℕ} (hi : 2 ≤ i) {δ : ℝ} :
    stage2TreeDepth n i δ ≤ m ↔ δ * (n : ℝ) ≤ ((i / 2 : ℕ) : ℝ) * (2 : ℝ) ^ m := by
  refine ⟨fun hle ↦ (le_mul_two_pow_stage2TreeDepth hi δ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle) (Nat.cast_nonneg _)),
    fun hm ↦ ?_⟩
  simp only [stage2TreeDepth, hi, ↓reduceDIte]
  exact @Nat.find_min' (fun t ↦ δ * (n : ℝ) ≤ ((i / 2 : ℕ) : ℝ) * (2 : ℝ) ^ t)
    (Classical.decPred _) (exists_pow_two_ge_of_two_le n δ hi) m hm

/-- Strict sub-threshold bound below `stage2TreeDepth n i δ`: for `m < stage2TreeDepth n i δ` and
`2 ≤ i`, `⌊i / 2⌋ * 2 ^ m < δ * n`. -/
theorem mul_two_pow_lt_of_lt_stage2TreeDepth {n i m : ℕ} (hi : 2 ≤ i) {δ : ℝ}
    (hm : m < stage2TreeDepth n i δ) :
    ((i / 2 : ℕ) : ℝ) * (2 : ℝ) ^ m < δ * (n : ℝ) := by
  by_contra hge; push Not at hge
  have hle := (stage2TreeDepth_le_iff hi).mpr hge; omega

/-- Half-group vertex-growth bound: for `2 ≤ i` and `0 ≤ δ`,
`⌊i / 2⌋ * (2 ^ (stage2TreeDepth n i δ + 1) - 2) ≤ 4 * δ * n`. -/
theorem div_two_mul_two_pow_stage2TreeDepth_le {n i : ℕ} (hi : 2 ≤ i) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((i / 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (stage2TreeDepth n i δ + 1) - 2) ≤ 4 * δ * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos (stage2TreeDepth n i δ) with h0 | hpos
  · rw [h0]; norm_num; positivity
  · have hprev := mul_two_pow_lt_of_lt_stage2TreeDepth (n := n) hi (δ := δ)
      (m := stage2TreeDepth n i δ - 1) (by omega)
    have hpow : (2 : ℝ) ^ (stage2TreeDepth n i δ + 1) =
        4 * (2 : ℝ) ^ (stage2TreeDepth n i δ - 1) := by
      rw [show stage2TreeDepth n i δ + 1 = (stage2TreeDepth n i δ - 1) + 2 by omega, pow_add]; ring
    have hi2_nonneg : (0 : ℝ) ≤ ((i / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hpow]; nlinarith

/-- Specialization at `i = 2`: `(2 ^ (stage2TreeDepth n 2 δ + 1) - 2 : ℕ) ≤ 4 * δ * n`. -/
theorem two_pow_stage2TreeDepth_two_sub_two_le (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((2 ^ (stage2TreeDepth n 2 δ + 1) - 2 : ℕ) : ℝ) ≤ 4 * δ * (n : ℝ) := by
  have hge : 2 ≤ 2 ^ (stage2TreeDepth n 2 δ + 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by omega)
      (show 1 ≤ stage2TreeDepth n 2 δ + 1 by omega)
  rw [Nat.cast_sub hge]
  simpa using div_two_mul_two_pow_stage2TreeDepth_le (n := n) (i := 2) le_rfl hδ

/-- Full `i`-root binary-tree vertex-addition bound: for `2 ≤ i` and `0 ≤ δ`,
`i * (2 ^ (stage2TreeDepth n i δ + 1) - 2) ≤ 12 * δ * n`. -/
theorem mul_two_pow_stage2TreeDepth_le {n i : ℕ} (hi : 2 ≤ i) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((i * (2 ^ (stage2TreeDepth n i δ + 1) - 2) : ℕ) : ℝ) ≤ 12 * δ * (n : ℝ) := by
  have hi3 : (i : ℝ) ≤ 3 * ((i / 2 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ 3 * (i / 2) by omega)
  have hge : 2 ≤ 2 ^ (stage2TreeDepth n i δ + 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by omega)
      (show 1 ≤ stage2TreeDepth n i δ + 1 by omega)
  have hsub_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (stage2TreeDepth n i δ + 1) - 2 := by
    have : ((2 : ℕ) : ℝ) ≤ ((2 ^ (stage2TreeDepth n i δ + 1) : ℕ) : ℝ) := by exact_mod_cast hge
    simpa using sub_nonneg.mpr this
  have hhalf := div_two_mul_two_pow_stage2TreeDepth_le (n := n) hi hδ
  rw [Nat.cast_mul, Nat.cast_sub hge]; push_cast; nlinarith

private lemma prod_Icc_one_div_eq_pow_div_factorial (A : ℝ) (M : ℕ) :
    ∏ i ∈ Finset.Icc 1 M, (A / (i : ℝ)) = A ^ M / (M.factorial : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    have hfac_ne : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    push_cast; field_simp; ring

/-- Cumulative binary-tree depth bound: for all `n, s₂ : ℕ` and `0 ≤ δ`,
`2 * ∑_{i=2}^{s₂} stage2TreeDepth n i δ ≤ 20 * δ * n`. -/
theorem sum_binaryTreeDepth_le (n s₂ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    2 * ((∑ i ∈ Finset.Icc 2 s₂, stage2TreeDepth n i δ : ℕ) : ℝ) ≤ 20 * δ * (n : ℝ) := by
  by_cases hsmall : δ * (n : ℝ) ≤ 1
  · have hzero : ∀ i ∈ Finset.Icc 2 s₂, stage2TreeDepth n i δ = 0 := fun i hi ↦ by
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi_div : (1 : ℝ) ≤ ((i / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i / 2 by omega)
      have h0 : stage2TreeDepth n i δ ≤ 0 :=
        (stage2TreeDepth_le_iff hi2).mpr (by simp only [pow_zero, mul_one]; linarith)
      omega
    rw [Finset.sum_eq_zero hzero]; simp only [CharP.cast_eq_zero, mul_zero]; positivity
  · push Not at hsmall
    let A : ℝ := 6 * δ * (n : ℝ)
    have hA6 : 6 < A := by dsimp [A]; linarith
    let M : ℕ := Nat.floor A
    have hMA : (M : ℝ) ≤ A := Nat.floor_le (by linarith)
    have hAM1 : A < (M : ℝ) + 1 := Nat.lt_floor_add_one A
    have hM6 : 6 ≤ M := Nat.le_floor hA6.le
    have hzero_above : ∀ i : ℕ, M < i → stage2TreeDepth n i δ = 0 := fun i hMi ↦ by
      have hi2 : 2 ≤ i := by omega
      have hiM1 : (M : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show M + 1 ≤ i by omega)
      have hi3 : (i : ℝ) ≤ 3 * ((i / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show i ≤ 3 * (i / 2) by omega)
      have h0 : stage2TreeDepth n i δ ≤ 0 :=
        (stage2TreeDepth_le_iff (m := 0) hi2).mpr (by
          simp only [pow_zero, mul_one]; dsimp [A] at hAM1; linarith)
      omega
    have hsum_le : ∑ i ∈ Finset.Icc 2 s₂, stage2TreeDepth n i δ ≤
        ∑ i ∈ Finset.Icc 2 M, stage2TreeDepth n i δ :=
      Finset.sum_le_sum_of_ne_zero fun i hi hne ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, by by_contra hgt; exact hne (hzero_above i (by omega))⟩
    let S : ℕ := ∑ i ∈ Finset.Icc 2 M, stage2TreeDepth n i δ
    have hterm_le : ∀ i ∈ Finset.Icc 2 M,
        (2 : ℝ) ^ stage2TreeDepth n i δ ≤ A / (i : ℝ) := fun i hi ↦ by
      obtain ⟨hi2, hiM⟩ := Finset.mem_Icc.mp hi
      have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
      rcases Nat.eq_zero_or_pos (stage2TreeDepth n i δ) with h0 | hpos
      · rw [h0, pow_zero, one_le_div hipos]; exact (Nat.cast_le.mpr hiM).trans hMA
      · have hprev := mul_two_pow_lt_of_lt_stage2TreeDepth (n := n) hi2 (δ := δ)
          (m := stage2TreeDepth n i δ - 1) (by omega)
        have hpow : (2 : ℝ) ^ stage2TreeDepth n i δ =
            2 * (2 : ℝ) ^ (stage2TreeDepth n i δ - 1) := by
          conv_lhs => rw [show stage2TreeDepth n i δ = (stage2TreeDepth n i δ - 1) + 1 by omega]
          ring
        have hi3 : (i : ℝ) ≤ 3 * ((i / 2 : ℕ) : ℝ) := by
          exact_mod_cast (show i ≤ 3 * (i / 2) by omega)
        rw [le_div_iff₀ hipos, mul_comm, hpow]
        have hp_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (stage2TreeDepth n i δ - 1) := by positivity
        dsimp [A]; nlinarith
    have hprod2 : (2 : ℝ) ^ S ≤ ∏ i ∈ Finset.Icc 2 M, (A / (i : ℝ)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      gcongr with i hi; exact hterm_le i hi
    have hIcc1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Icc 2 M, (A / (i : ℝ)) :=
      Finset.prod_nonneg fun i _ ↦ div_nonneg (by linarith) (Nat.cast_nonneg i)
    have h2S_exp : (2 : ℝ) ^ S ≤ Real.exp A := by
      calc (2 : ℝ) ^ S ≤ 1 * ∏ i ∈ Finset.Icc 2 M, (A / (i : ℝ)) := by simpa using hprod2
        _ ≤ (A / (1 : ℝ)) * ∏ i ∈ Finset.Icc 2 M, (A / (i : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nonneg
        _ = ∏ i ∈ Finset.Icc 1 M, (A / (i : ℝ)) := by rw [hIcc1, Finset.prod_insert hnot1]; simp
        _ = A ^ M / (M.factorial : ℝ) := prod_Icc_one_div_eq_pow_div_factorial A M
        _ ≤ Real.exp A := Real.pow_div_factorial_le_exp (x := A) (by linarith) M
    let K₂ : ℕ := Nat.ceil (2 * A)
    have h2A_le_K₂ : 2 * A ≤ (K₂ : ℝ) := Nat.le_ceil _
    have hK₂_lt : (K₂ : ℝ) < 2 * A + 1 := Nat.ceil_lt_add_one (by linarith)
    have hexp9_le : (Real.exp 1) ^ 9 ≤ (2 : ℝ) ^ 13 :=
      (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 9).trans (by norm_num)
    have hpow18 : (2 : ℝ) ^ (18 * S) ≤ (2 : ℝ) ^ (13 * K₂) := by
      calc (2 : ℝ) ^ (18 * S) = ((2 : ℝ) ^ S) ^ 18 := by rw [mul_comm, pow_mul]
        _ ≤ (Real.exp A) ^ 18 := pow_le_pow_left₀ (by positivity) h2S_exp 18
        _ = Real.exp (9 * (2 * A)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ Real.exp (9 * (K₂ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = ((Real.exp 1) ^ 9) ^ K₂ := by
          rw [show (9 : ℝ) * (K₂ : ℝ) = ((9 * K₂ : ℕ) : ℝ) * 1 by push_cast; ring,
            Real.exp_nat_mul, pow_mul]
        _ ≤ ((2 : ℝ) ^ 13) ^ K₂ := pow_le_pow_left₀ (by positivity) hexp9_le K₂
        _ = (2 : ℝ) ^ (13 * K₂) := (pow_mul 2 13 K₂).symm
    have h18_R : 18 * (S : ℝ) ≤ 13 * (K₂ : ℝ) := by
      exact_mod_cast (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow18
    have hsum_R : ((∑ i ∈ Finset.Icc 2 s₂, stage2TreeDepth n i δ : ℕ) : ℝ) ≤ (S : ℝ) :=
      Nat.cast_le.mpr hsum_le
    dsimp [A] at hK₂_lt; linarith

/-- Combined initial-set and cumulative binary-tree depth bound: if `0 ≤ δ` and
`s₂ ≤ 48 * δ * n`, then `s₂ + 2 * ∑_{i=2}^{s₂} stage2TreeDepth n i δ ≤ 68 * δ * n`. -/
theorem add_two_mul_sum_binaryTreeDepth_le {n s₂ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hs₂ : (s₂ : ℝ) ≤ 48 * δ * (n : ℝ)) :
    (s₂ : ℝ) + 2 * ((∑ i ∈ Finset.Icc 2 s₂, stage2TreeDepth n i δ : ℕ) : ℝ) ≤
      68 * δ * (n : ℝ) := by
  have hsum := sum_binaryTreeDepth_le n s₂ hδ; linarith

end Stage2Arithmetic

end Papers.arxiv_2305_08442
