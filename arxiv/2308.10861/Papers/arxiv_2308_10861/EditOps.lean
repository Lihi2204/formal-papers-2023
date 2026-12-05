module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farah Ben Naoum, Christophe Godin, Romain
   Azaïs, "Characterization of random walks on space of unordered trees using efficient metric
   simulation", arXiv:2308.10861, https://arxiv.org/abs/2308.10861. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2308_10861.Trees
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary Edit Operations and CUTED Metric (`arXiv:2308.10861`, Sections 2.2, 2.3, 4.2)

Formalizes the four constrained elementary edit operations on unordered rooted trees
(`ss:zhang:operations`, `main.tex:173-203`), their exact cardinality decomposition
(`main.tex:228-236`), isomorphism transport of edit operations, the induced Constrained Unordered
Tree Edit Distance `cutedDist` (`eq:def:tree dist`, `main.tex:200`), its metric space structure
(`main.tex:202`), local finiteness of the distance-1 neighbor graph (`main.tex:222-226`), and the
size-distance inequalities (`eq:size:dist` and `eq:rel:size:dist`, `main.tex:626-633`).

## Main definitions

* `EditOp`: the four elementary edit operations (`addLeaf`, `delLeaf`, `addInternal`,
  `delInternal`) applicable to a concrete rooted tree `T`.
* `EditOp.apply`: tree `o(T)` obtained by applying `o` to `T`.
* `OneStepEdit`, `EditReach`: single-step edit relation and `n`-step reachability on
  `UnorderedTree`.
* `cutedDist`: shortest edit-sequence length `δ(T, T') = min_{s(T)=T'} #s` (`eq:def:tree dist`).
* `instMetricSpaceUnorderedTree`: `MetricSpace UnorderedTree` with `dist = cutedDist`.

## Main results

* `card_addLeafOp`, `card_delLeafOp`, `card_addInternalOp`, `card_delInternalOp_le`,
  `card_addOps`, `card_delOps_le`: exact operation counts from `main.tex:230-236`.
* `cutedDist_eq_one_iff`: `δ(T, T') = 1 ↔ OneStepEdit T T'` (`main.tex:223-226`).
* `finite_neighbors`: the distance-1 neighborhood `N(T)` is finite (`main.tex:222`).
* `cutedDist_mod_two`: parity invariant `δ(T, T') ≡ #T + #T' (mod 2)`.
* `abs_sub_size_le_cutedDist`, `cutedDist_le_add_size_sub_two`, `cutedDist_le_add_size`:
  size bounds `|#T' - #T| ≤ δ(T, T') ≤ #T' + #T` (`eq:size:dist`, `main.tex:628`).
* `rel_size_dist_bounds`: `1 - #T₀/#Tₜ ≤ δ(T₀, Tₜ)/#Tₜ ≤ 1 + #T₀/#Tₜ` (`eq:rel:size:dist`,
  `main.tex:632`).
-/

public section

namespace Papers.arxiv_2308_10861

open OTree

/-! ### 1. The Four Elementary Edit Operations (`main.tex:176-181`) -/

/-- An elementary CUTED edit operation applicable to a concrete rooted tree `T`
(`main.tex:176-181`, `main.tex:228-235`):
* `addLeaf u`: insert a new leaf child under `u` (`O_AL`).
* `delLeaf k`: remove a non-root leaf `k` from its parent's children (`O_DL`).
* `addInternal u`: insert a new internal node `k` as the sole child of non-leaf `u`, adopting all
  previous children of `u` (`O_AIN`).
* `delInternal k`: remove a non-leaf unique child `k`, promoting `k`'s children to `P(k)`
  (`O_DIN`). -/
inductive EditOp (T : OTree) : Type
  | addLeaf (u : Pos T) : EditOp T
  | delLeaf (k : Pos T) (hleaf : IsLeaf k) (hne : k ≠ .root) : EditOp T
  | addInternal (u : Pos T) (hnotleaf : ¬ IsLeaf u) : EditOp T
  | delInternal (k : Pos T) (hnotleaf : ¬ IsLeaf k) (huniq : IsUniqueChild k) : EditOp T

namespace EditOp

/-- Whether `o` increases tree size (`O_AL ∪ O_AIN`) rather than decreasing it (`O_DL ∪ O_DIN`). -/
@[expose] def isAdd {T : OTree} : EditOp T → Bool
  | .addLeaf _ => true
  | .addInternal _ _ => true
  | .delLeaf _ _ _ => false
  | .delInternal _ _ _ => false

/-- Whether `o` is a leaf-addition operation (`o ∈ O_AL`). -/
@[expose] def isAddLeaf {T : OTree} : EditOp T → Bool
  | .addLeaf _ => true
  | _ => false

/-- Whether `o` is a leaf-deletion operation (`o ∈ O_DL`). -/
@[expose] def isDelLeaf {T : OTree} : EditOp T → Bool
  | .delLeaf _ _ _ => true
  | _ => false

/-- Whether `o` is an internal-node-addition operation (`o ∈ O_AIN`). -/
@[expose] def isAddInternal {T : OTree} : EditOp T → Bool
  | .addInternal _ _ => true
  | _ => false

/-- Whether `o` is an internal-node-deletion operation (`o ∈ O_DIN`). -/
@[expose] def isDelInternal {T : OTree} : EditOp T → Bool
  | .delInternal _ _ _ => true
  | _ => false

/-- Decidable equality on `EditOp T`. -/
def decEq {T : OTree} : (o₁ o₂ : EditOp T) → Decidable (o₁ = o₂)
  | .addLeaf u₁, .addLeaf u₂ =>
    if h : u₁ = u₂ then isTrue (by subst h; rfl) else isFalse (fun heq => h (by cases heq; rfl))
  | .delLeaf k₁ _ _, .delLeaf k₂ _ _ =>
    if h : k₁ = k₂ then isTrue (by subst h; rfl) else isFalse (fun heq => h (by cases heq; rfl))
  | .addInternal u₁ _, .addInternal u₂ _ =>
    if h : u₁ = u₂ then isTrue (by subst h; rfl) else isFalse (fun heq => h (by cases heq; rfl))
  | .delInternal k₁ _ _, .delInternal k₂ _ _ =>
    if h : k₁ = k₂ then isTrue (by subst h; rfl) else isFalse (fun heq => h (by cases heq; rfl))
  | .addLeaf _, .delLeaf _ _ _ | .addLeaf _, .addInternal _ _ | .addLeaf _, .delInternal _ _ _
  | .delLeaf _ _ _, .addLeaf _ | .delLeaf _ _ _, .addInternal _ _
  | .delLeaf _ _ _, .delInternal _ _ _ | .addInternal _ _, .addLeaf _
  | .addInternal _ _, .delLeaf _ _ _ | .addInternal _ _, .delInternal _ _ _
  | .delInternal _ _ _, .addLeaf _ | .delInternal _ _ _, .delLeaf _ _ _
  | .delInternal _ _ _, .addInternal _ _ =>
    isFalse (by intro h; cases h)

instance (T : OTree) : DecidableEq (EditOp T) := decEq

/-- Complete duplicate-free enumeration of all elementary edit operations on `T`. -/
def editOpList (T : OTree) : List (EditOp T) :=
  (posList T).map EditOp.addLeaf ++
  (posList T).filterMap (fun k =>
    if hl : IsLeaf k then
      if hne : k ≠ .root then some (.delLeaf k hl hne) else none
    else none) ++
  (posList T).filterMap (fun u =>
    if hnl : ¬ IsLeaf u then some (.addInternal u hnl) else none) ++
  (posList T).filterMap (fun k =>
    if hnl : ¬ IsLeaf k then
      if hu : IsUniqueChild k then some (.delInternal k hnl hu) else none
    else none)

private theorem nodup_filterMap_of_inj {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → Option β) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih hl.2
    | some b =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hb
      rw [List.mem_filterMap] at hb
      obtain ⟨a', ha', hfa'⟩ := hb
      exact hl.1 (hinj a a' b hfa hfa' ▸ ha')

theorem nodup_editOpList (T : OTree) : (editOpList T).Nodup := by
  unfold editOpList
  have hnd := nodup_posList T
  have h1 : ((posList T).map EditOp.addLeaf).Nodup := hnd.map fun _ _ h => by injection h
  have h2 : ((posList T).filterMap fun k =>
      if hl : IsLeaf k then if hne : k ≠ .root then some (EditOp.delLeaf k hl hne) else none
      else none).Nodup :=
    nodup_filterMap_of_inj hnd _ fun a₁ a₂ b h1 h2 => by
      split_ifs at h1 h2; simp_all; cases h1.trans h2.symm; rfl
  have h3 : ((posList T).filterMap fun u =>
      if hnl : ¬ IsLeaf u then some (EditOp.addInternal u hnl) else none).Nodup :=
    nodup_filterMap_of_inj hnd _ fun a₁ a₂ b h1 h2 => by
      split_ifs at h1 h2; simp_all; cases h1.trans h2.symm; rfl
  have h4 : ((posList T).filterMap fun k =>
      if hnl : ¬ IsLeaf k then if hu : IsUniqueChild k then some (EditOp.delInternal k hnl hu)
        else none else none).Nodup :=
    nodup_filterMap_of_inj hnd _ fun a₁ a₂ b h1 h2 => by
      split_ifs at h1 h2; simp_all; cases h1.trans h2.symm; rfl
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
  · intro x hx y hy hxy; subst hxy
    rw [List.mem_map] at hx; rw [List.mem_filterMap] at hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; split_ifs at h; cases h
  · intro x hx y hy hxy; subst hxy
    rw [List.mem_filterMap] at hy; obtain ⟨_, _, h⟩ := hy
    split_ifs at h; cases h; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [List.mem_map] at hx; obtain ⟨_, _, h'⟩ := hx; cases h'
    · rw [List.mem_filterMap] at hx; obtain ⟨_, _, h'⟩ := hx; split_ifs at h'; cases h'
  · intro x hx y hy hxy; subst hxy
    rw [List.mem_filterMap] at hy; obtain ⟨_, _, h⟩ := hy
    split_ifs at h; cases h; rw [List.mem_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · rw [List.mem_map] at hx; obtain ⟨_, _, h'⟩ := hx; cases h'
    · rw [List.mem_filterMap] at hx; obtain ⟨_, _, h'⟩ := hx; split_ifs at h'; cases h'
    · rw [List.mem_filterMap] at hx; obtain ⟨_, _, h'⟩ := hx; split_ifs at h'; cases h'

theorem mem_editOpList (T : OTree) (o : EditOp T) : o ∈ editOpList T := by
  unfold editOpList
  cases o with
  | addLeaf u =>
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨u, mem_posList u, rfl⟩))
  | delLeaf k hl hne =>
    simp only [List.mem_append, List.mem_filterMap]
    exact Or.inl (Or.inl (Or.inr ⟨k, mem_posList k, by simp [hl, hne]⟩))
  | addInternal u hnl =>
    simp only [List.mem_append, List.mem_filterMap]
    exact Or.inl (Or.inr ⟨u, mem_posList u, by simp [hnl]⟩)
  | delInternal k hnl hu =>
    simp only [List.mem_append, List.mem_filterMap]
    exact Or.inr ⟨k, mem_posList k, by simp [hnl, hu]⟩

instance instFintypeEditOp (T : OTree) : Fintype (EditOp T) where
  elems := Finset.mk (editOpList T : Multiset (EditOp T)) (nodup_editOpList T)
  complete := mem_editOpList T

/-- Apply an elementary edit operation `o` to `T`, producing `o(T)` (`main.tex:194`). -/
@[expose] def apply {T : OTree} : EditOp T → OTree
  | .addLeaf u => T.replaceAt u (.node ((T.subtree u).children ++ [.leaf]))
  | .delLeaf k _ hne => T.delChildAt k hne
  | .addInternal u _ => T.replaceAt u (.node [T.subtree u])
  | .delInternal k _ huniq => T.replaceAt (parent k (isUniqueChild_ne_root huniq)) (T.subtree k)

private theorem subtree_parent_of_isUniqueChild : {T : OTree} → {k : Pos T} →
    (huniq : IsUniqueChild k) →
    T.subtree (parent k (isUniqueChild_ne_root huniq)) = .node [T.subtree k]
  | _, .root, h => False.elim h
  | .node cs, .child i .root, h => by
    change OTree.node cs = OTree.node [cs[i.1]]
    have hlen : cs.length = 1 := h
    cases cs with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        have hi0 : i.1 = 0 := by have := i.2; simp at this; omega
        simp [hi0]
      | cons _ _ => simp at hlen
  | .node cs, .child i (.child j q), h => by
    change cs[i.1].subtree (parent (.child j q) (by intro h'; cases h')) =
      .node [cs[i.1].subtree (.child j q)]
    exact subtree_parent_of_isUniqueChild (T := cs[i.1]) h

/-- Applying an adding operation increases tree size by `1`. -/
theorem size_apply_of_isAdd {T : OTree} {o : EditOp T} (h : o.isAdd = true) :
    o.apply.size = T.size + 1 := by
  cases o with
  | addLeaf u =>
    have hrep := size_replaceAt T u (.node ((T.subtree u).children ++ [OTree.leaf]))
    have hnew : (OTree.node ((T.subtree u).children ++ [OTree.leaf])).size =
        (T.subtree u).size + 1 := by
      cases hsub : T.subtree u with
      | node cs => simp [size_node, List.map_append, List.sum_append]; omega
    change (T.replaceAt u (.node ((T.subtree u).children ++ [OTree.leaf]))).size = T.size + 1
    omega
  | addInternal u _ =>
    have hrep := size_replaceAt T u (.node [T.subtree u])
    have hnew : (OTree.node [T.subtree u]).size = (T.subtree u).size + 1 := by
      simp [size_node]; omega
    change (T.replaceAt u (.node [T.subtree u])).size = T.size + 1
    omega
  | delLeaf _ _ _ => simp [isAdd] at h
  | delInternal _ _ _ => simp [isAdd] at h

/-- Applying a deleting operation decreases tree size by `1`. -/
theorem size_apply_of_not_isAdd {T : OTree} {o : EditOp T} (h : o.isAdd = false) :
    o.apply.size + 1 = T.size := by
  cases o with
  | addLeaf _ => simp [isAdd] at h
  | addInternal _ _ => simp [isAdd] at h
  | delLeaf k hleaf hne =>
    have hdel := size_delChildAt T k hne
    have hsz1 : (T.subtree k).size = 1 := by
      cases hsub : T.subtree k with
      | node cs =>
        have hcs : cs = [] := by simpa [IsLeaf, hsub] using hleaf
        subst hcs; simp
    change (T.delChildAt k hne).size + 1 = T.size
    omega
  | delInternal k _ huniq =>
    have hrep := size_replaceAt T (parent k (isUniqueChild_ne_root huniq)) (T.subtree k)
    have hpar := subtree_parent_of_isUniqueChild huniq
    rw [hpar] at hrep
    have hsz : (OTree.node [T.subtree k]).size = (T.subtree k).size + 1 := by
      simp [size_node]; omega
    change (T.replaceAt (parent k (isUniqueChild_ne_root huniq)) (T.subtree k)).size + 1 = T.size
    omega

/-! ### 2. Exact Operation Cardinalities (`main.tex:230-236`) -/

private theorem countP_isLeaf_posList (S : OTree) :
    ((posList S).countP fun v => decide (IsLeaf v)) = S.leafCount := by
  rw [posList_eq, List.countP_cons]
  cases S with
  | node cs =>
    cases cs with
    | nil =>
      have hleaf : IsLeaf (Pos.root (T := OTree.node [])) := rfl
      simp only [children_node, List.length_nil, List.finRange_zero, List.flatMap_nil,
        List.countP_nil, hleaf, decide_true, ↓reduceIte, zero_add]
      exact leafCount_leaf.symm
    | cons c rest =>
      have hnleaf : ¬ IsLeaf (Pos.root (T := OTree.node (c :: rest))) := by
        simp [IsLeaf]
      rw [leafCount_node_of_ne_nil (List.cons_ne_nil c rest)]
      simp only [hnleaf, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hflat : ∀ {α β : Type} (l : List α) (g : α → List β) (p : β → Bool),
          (l.flatMap g).countP p = (l.map fun x => (g x).countP p).sum := by
        intro α β l g p
        induction l with
        | nil => simp
        | cons a as ih => simp [List.flatMap_cons, List.countP_append, ih]
      rw [hflat]
      have hmap : ((List.finRange (OTree.node (c :: rest)).children.length).map fun i =>
          ((posList (OTree.node (c :: rest)).children[i]).map
            (Pos.child (T := .node (c :: rest)) i)).countP
            fun v => decide (IsLeaf v)) =
          (List.finRange (OTree.node (c :: rest)).children.length).map fun i =>
            (OTree.node (c :: rest)).children[i].leafCount := by
        congr 1; funext i
        rw [List.countP_map]
        have hcomp : ((fun v : Pos (.node (c :: rest)) => decide (IsLeaf v)) ∘
            Pos.child (T := .node (c :: rest)) i) =
            fun p : Pos (OTree.node (c :: rest)).children[i] => decide (IsLeaf p) := by
          funext p; rfl
        rw [hcomp]
        have _ : (OTree.node (c :: rest)).children[i].size < (OTree.node (c :: rest)).size :=
          size_child_lt (List.getElem_mem i.2)
        exact countP_isLeaf_posList (OTree.node (c :: rest)).children[i]
      rw [hmap]
      have hsum : ∀ (l : List OTree) (f : OTree → ℕ),
          ((List.finRange l.length).map fun i => f l[i]).sum = (l.map f).sum := by
        intro l f
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons,
            List.map_map, Function.comp_def]
          exact congrArg (f a + ·) ih
      exact hsum (c :: rest) leafCount
termination_by S.size
decreasing_by
  exact size_child_lt (List.getElem_mem i.2)

private theorem card_pos_isLeaf (T : OTree) :
    (Finset.univ.filter fun v : Pos T => IsLeaf v).card = T.leafCount := by
  have hcard : (Finset.univ.filter fun v : Pos T => IsLeaf v).card =
      ((posList T).countP fun v => decide (IsLeaf v)) := by
    rw [List.countP_eq_length_filter]
    change (Finset.filter (fun v : Pos T => IsLeaf v)
      (Finset.mk (posList T : Multiset (Pos T)) (nodup_posList T))).card = _
    simp [Finset.filter, Finset.card]
  rw [hcard, countP_isLeaf_posList T]

private theorem card_pos_not_isLeaf (T : OTree) :
    (Finset.univ.filter fun v : Pos T => ¬ IsLeaf v).card = T.size - T.leafCount := by
  have hdisj : Disjoint (Finset.univ.filter fun v : Pos T => IsLeaf v)
      (Finset.univ.filter fun v : Pos T => ¬ IsLeaf v) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 h1
  have hunion : (Finset.univ.filter fun v : Pos T => IsLeaf v) ∪
      (Finset.univ.filter fun v : Pos T => ¬ IsLeaf v) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (IsLeaf v)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, card_pos_eq_size T, card_pos_isLeaf T] at hsum
  omega

/-- `O_AL` has cardinality `#T` (`main.tex:231`). -/
theorem card_addLeafOp (T : OTree) :
    (Finset.univ.filter fun o : EditOp T => o.isAddLeaf = true).card = T.size := by
  rw [← card_pos_eq_size T]
  refine Finset.card_bij (fun (o : EditOp T) _ =>
      match o with | .addLeaf u => u | _ => .root) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro o₁ ho₁ o₂ ho₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho₁ ho₂
    cases o₁ with
    | addLeaf u₁ =>
      cases o₂ with
      | addLeaf u₂ => exact congrArg EditOp.addLeaf heq
      | _ => simp [isAddLeaf] at ho₂
    | _ => simp [isAddLeaf] at ho₁
  · intro u _
    exact ⟨.addLeaf u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- `O_DL` has cardinality `#L(T)` when `#T ≥ 2` (`main.tex:232`). -/
theorem card_delLeafOp {T : OTree} (h : 2 ≤ T.size) :
    (Finset.univ.filter fun o : EditOp T => o.isDelLeaf = true).card = T.leafCount := by
  have hroot_nleaf : ¬ IsLeaf (Pos.root (T := T)) := by
    cases T with
    | node cs =>
      cases cs with
      | nil => simp [size_node] at h
      | cons _ _ => simp [IsLeaf]
  rw [← card_pos_isLeaf T]
  refine Finset.card_bij (fun (o : EditOp T) _ =>
      match o with | .delLeaf k _ _ => k | _ => .root) ?_ ?_ ?_
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    cases o with
    | delLeaf _ hl _ => exact hl
    | _ => simp [isDelLeaf] at ho
  · intro o₁ ho₁ o₂ ho₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho₁ ho₂
    cases o₁ with
    | delLeaf k₁ _ _ =>
      cases o₂ with
      | delLeaf k₂ _ _ =>
        have hk : k₁ = k₂ := heq
        subst hk; rfl
      | _ => simp [isDelLeaf] at ho₂
    | _ => simp [isDelLeaf] at ho₁
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hne : k ≠ .root := fun hkr => hroot_nleaf (hkr ▸ hk)
    exact ⟨.delLeaf k hk hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- `O_DL` is empty on the single-node tree (`#T = 1`). -/
theorem card_delLeafOp_leaf :
    (Finset.univ.filter fun o : EditOp leaf => o.isDelLeaf = true).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro o _
  cases o with
  | delLeaf k _ hne =>
    cases k with
    | root => exact absurd rfl hne
    | child i _ => exact Fin.elim0 i
  | _ => simp [isDelLeaf]

/-- `O_AIN` has cardinality `#T - #L(T)` (`main.tex:233`). -/
theorem card_addInternalOp (T : OTree) :
    (Finset.univ.filter fun o : EditOp T => o.isAddInternal = true).card =
      T.size - T.leafCount := by
  rw [← card_pos_not_isLeaf T]
  refine Finset.card_bij (fun (o : EditOp T) _ =>
      match o with | .addInternal u _ => u | _ => .root) ?_ ?_ ?_
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    cases o with
    | addInternal _ hnl => exact hnl
    | _ => simp [isAddInternal] at ho
  · intro o₁ ho₁ o₂ ho₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho₁ ho₂
    cases o₁ with
    | addInternal u₁ _ =>
      cases o₂ with
      | addInternal u₂ _ =>
        have hu : u₁ = u₂ := heq
        subst hu; rfl
      | _ => simp [isAddInternal] at ho₂
    | _ => simp [isAddInternal] at ho₁
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨.addInternal u hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- `O_DIN` has cardinality at most `#T - #L(T) - 1` when `#T ≥ 2` (`main.tex:234`). -/
theorem card_delInternalOp_le {T : OTree} (h : 2 ≤ T.size) :
    (Finset.univ.filter fun o : EditOp T => o.isDelInternal = true).card ≤
      T.size - T.leafCount - 1 := by
  have hroot_nleaf : ¬ IsLeaf (Pos.root (T := T)) := by
    cases T with
    | node cs =>
      cases cs with
      | nil => simp [size_node] at h
      | cons _ _ => simp [IsLeaf]
  have hsub : (Finset.univ.filter fun v : Pos T => ¬ IsLeaf v ∧ v ≠ .root).card =
      T.size - T.leafCount - 1 := by
    have hmem : Pos.root ∈ (Finset.univ.filter fun v : Pos T => ¬ IsLeaf v) := by
      simp [Finset.mem_filter, hroot_nleaf]
    have heq : (Finset.univ.filter fun v : Pos T => ¬ IsLeaf v ∧ v ≠ .root) =
        (Finset.univ.filter fun v : Pos T => ¬ IsLeaf v).erase .root := by
      ext v; simp [Finset.mem_filter, and_comm]
    rw [heq, Finset.card_erase_of_mem hmem, card_pos_not_isLeaf T]
  rw [← hsub]
  refine Finset.card_le_card_of_injOn
    (fun (o : EditOp T) => match o with | .delInternal k _ _ => k | _ => .root) ?_ ?_
  · intro o ho
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    cases o with
    | delInternal k hnl hu => exact ⟨hnl, isUniqueChild_ne_root hu⟩
    | _ => simp [isDelInternal] at ho
  · intro o₁ ho₁ o₂ ho₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ho₁ ho₂
    cases o₁ with
    | delInternal k₁ _ _ =>
      cases o₂ with
      | delInternal k₂ _ _ =>
        have hk : k₁ = k₂ := heq
        subst hk; rfl
      | _ => simp [isDelInternal] at ho₂
    | _ => simp [isDelInternal] at ho₁

/-- Total number of adding operations `|O_AL ∪ O_AIN| = 2#T - #L(T)` (`main.tex:236`). -/
theorem card_addOps (T : OTree) :
    (Finset.univ.filter fun o : EditOp T => o.isAdd = true).card = 2 * T.size - T.leafCount := by
  have hunion : (Finset.univ.filter fun o : EditOp T => o.isAdd = true) =
      (Finset.univ.filter fun o : EditOp T => o.isAddLeaf = true) ∪
      (Finset.univ.filter fun o : EditOp T => o.isAddInternal = true) := by
    ext o
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases o <;> simp [isAdd, isAddLeaf, isAddInternal]
  have hdisj : Disjoint
      (Finset.univ.filter fun o : EditOp T => o.isAddLeaf = true)
      (Finset.univ.filter fun o : EditOp T => o.isAddInternal = true) := by
    rw [Finset.disjoint_left]
    intro o ho1 ho2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho1 ho2
    cases o <;> simp [isAddLeaf, isAddInternal] at ho1 ho2
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_addLeafOp, card_addInternalOp]
  have hle := T.leafCount_le_size
  omega

/-- Total number of deleting operations `|O_DL ∪ O_DIN| ≤ #T - 1` when `#T ≥ 2` (`main.tex:236`).
-/
theorem card_delOps_le {T : OTree} (h : 2 ≤ T.size) :
    (Finset.univ.filter fun o : EditOp T => o.isAdd = false).card ≤ T.size - 1 := by
  have hunion : (Finset.univ.filter fun o : EditOp T => o.isAdd = false) =
      (Finset.univ.filter fun o : EditOp T => o.isDelLeaf = true) ∪
      (Finset.univ.filter fun o : EditOp T => o.isDelInternal = true) := by
    ext o
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases o <;> simp [isAdd, isDelLeaf, isDelInternal]
  have hdisj : Disjoint
      (Finset.univ.filter fun o : EditOp T => o.isDelLeaf = true)
      (Finset.univ.filter fun o : EditOp T => o.isDelInternal = true) := by
    rw [Finset.disjoint_left]
    intro o ho1 ho2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho1 ho2
    cases o <;> simp [isDelLeaf, isDelInternal] at ho1 ho2
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_delLeafOp h]
  have hdin := card_delInternalOp_le h
  have hlt := leafCount_lt_size_of_two_le h
  omega

theorem addOps_nonempty (T : OTree) :
    (Finset.univ.filter fun o : EditOp T => o.isAdd = true).Nonempty :=
  ⟨.addLeaf .root, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl⟩

theorem delOps_nonempty {T : OTree} (h : 2 ≤ T.size) :
    (Finset.univ.filter fun o : EditOp T => o.isAdd = false).Nonempty := by
  have hpos : 0 < (Finset.univ.filter fun o : EditOp T => o.isDelLeaf = true).card := by
    rw [card_delLeafOp h]
    exact T.leafCount_pos
  obtain ⟨o, ho⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
  refine ⟨o, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases o <;> simp [isAdd, isDelLeaf] at ho ⊢

end EditOp

/-! ### 3. Isomorphism Transport of Positions and Edit Operations -/

namespace OTree.IsoData

private def castLeft {A B C : OTree} (h : A = B) (d : IsoData A C) : IsoData B C := h ▸ d

/-- Symmetry of data-carrying tree isomorphisms. -/
def symm : {T₁ T₂ : OTree} → IsoData T₁ T₂ → IsoData T₂ T₁
  | _, _, .node e h => .node e.symm fun j =>
    castLeft (congrArg (fun k : Fin _ => _[k]) (e.apply_symm_apply j)) (h (e.symm j)).symm

/-- Map a vertex position along a tree isomorphism. -/
def mapPos : {T₁ T₂ : OTree} → IsoData T₁ T₂ → Pos T₁ → Pos T₂
  | _, _, .node _ _, .root => .root
  | _, _, .node e h, .child i p => .child (e i) ((h i).mapPos p)

@[simp] theorem mapPos_root {T₁ T₂ : OTree} (d : IsoData T₁ T₂) : d.mapPos .root = .root := by
  cases d; rfl

private theorem mapPos_castLeft {A B C : OTree} (h : A = B) (d : IsoData A C) (p : Pos B) :
    (castLeft h d).mapPos p = d.mapPos (h ▸ p) := by
  subst h; rfl

private theorem child_eq_of_heq {T : OTree} {i j : Fin T.children.length}
    {p : Pos T.children[i]} {q : Pos T.children[j]}
    (hij : i = j) (hpq : p ≍ q) : Pos.child i p = Pos.child j q := by
  subst hij; cases eq_of_heq hpq; rfl

theorem mapPos_symm_apply : {T₁ T₂ : OTree} → (d : IsoData T₁ T₂) → (v : Pos T₁) →
    d.symm.mapPos (d.mapPos v) = v
  | _, _, .node _ _, .root => rfl
  | _, _, .node e h, .child i p => by
    simp only [mapPos, symm]
    refine child_eq_of_heq (e.symm_apply_apply i) ?_
    rw [mapPos_castLeft]
    have haux : ∀ (j : Fin _) (hj : j = i) (q : Pos _), q ≍ (h i).mapPos p →
        (h j).symm.mapPos q ≍ p := by
      intro j hj q hq
      subst hj
      cases eq_of_heq hq
      exact heq_of_eq (mapPos_symm_apply (h j) p)
    exact haux (e.symm (e i)) (e.symm_apply_apply i) _ (eqRec_heq _ _)

theorem mapPos_apply_symm : {T₁ T₂ : OTree} → (d : IsoData T₁ T₂) → (v : Pos T₂) →
    d.mapPos (d.symm.mapPos v) = v
  | _, _, .node _ _, .root => rfl
  | .node cs₁, .node cs₂, .node e h, .child j q => by
    simp only [mapPos, symm]
    refine child_eq_of_heq (e.apply_symm_apply j) ?_
    have hclean : ∀ (C A B : OTree) (hAB : A = B) (d : IsoData C A)
        (ih : ∀ y, d.mapPos (d.symm.mapPos y) = y) (x : Pos B),
        d.mapPos ((castLeft hAB d.symm).mapPos x) ≍ x := by
      intro C A B hAB d ih x
      subst hAB
      exact heq_of_eq (ih x)
    exact hclean _ _ _ (congrArg (fun t : Fin cs₂.length => cs₂[t]) (e.apply_symm_apply j))
      (h (e.symm j)) (mapPos_apply_symm (h (e.symm j))) q

/-- Bijection on vertex positions induced by an `IsoData`. -/
def posEquiv {T₁ T₂ : OTree} (d : IsoData T₁ T₂) : Pos T₁ ≃ Pos T₂ where
  toFun := d.mapPos
  invFun := d.symm.mapPos
  left_inv := d.mapPos_symm_apply
  right_inv := d.mapPos_apply_symm

theorem iso_subtree_mapPos : {T₁ T₂ : OTree} → (d : IsoData T₁ T₂) → (v : Pos T₁) →
    (T₁.subtree v).Iso (T₂.subtree (d.mapPos v))
  | _, _, .node e h, .root => (iso_iff_nonempty_isoData _ _).mpr ⟨.node e h⟩
  | _, _, .node _ h, .child i p => iso_subtree_mapPos (h i) p

theorem isLeaf_mapPos_iff {T₁ T₂ : OTree} (d : IsoData T₁ T₂) (v : Pos T₁) :
    IsLeaf (d.mapPos v) ↔ IsLeaf v := by
  have hiso := d.iso_subtree_mapPos v
  cases hsub1 : T₁.subtree v with
  | node cs₁ =>
    cases hsub2 : T₂.subtree (d.mapPos v) with
    | node cs₂ =>
      rw [hsub1, hsub2] at hiso
      cases hiso with
      | node e _ =>
        have hlen : cs₁.length = cs₂.length := by simpa using Fintype.card_congr e
        simp only [isLeaf_iff_children_eq_nil, hsub1, hsub2, children_node,
          ← List.length_eq_zero_iff, hlen]

theorem mapPos_ne_root_iff {T₁ T₂ : OTree} (d : IsoData T₁ T₂) (v : Pos T₁) :
    d.mapPos v ≠ .root ↔ v ≠ .root := by
  cases d with
  | node _ _ =>
    cases v <;> simp [mapPos]

private theorem isUniqueChild_child_of_ne_root {T : OTree} (i : Fin T.children.length)
    {p : Pos T.children[i]} (hp : p ≠ .root) :
    IsUniqueChild (Pos.child i p) ↔ IsUniqueChild p := by
  cases p with
  | root => exact absurd rfl hp
  | child _ _ => exact Iff.rfl

private theorem parent_child_of_eq_root {T : OTree} (i : Fin T.children.length)
    {p : Pos T.children[i]} (hp : p = .root) (h : Pos.child i p ≠ .root) :
    parent (Pos.child i p) h = .root := by
  subst hp; rfl

private theorem parent_child_of_ne_root {T : OTree} (i : Fin T.children.length)
    {p : Pos T.children[i]} (hp : p ≠ .root) (h : Pos.child i p ≠ .root) :
    parent (Pos.child i p) h = Pos.child i (parent p hp) := by
  cases p with
  | root => exact absurd rfl hp
  | child _ _ => rfl

private theorem delChildAt_child_of_eq_root {cs : List OTree}
    (i : Fin (OTree.node cs).children.length)
    {p : Pos (OTree.node cs).children[i]} (hp : p = .root)
    (h : Pos.child (T := .node cs) i p ≠ .root) :
    (OTree.node cs).delChildAt (.child i p) h = .node (cs.eraseIdx i.1) := by
  subst hp; rfl

private theorem delChildAt_child_of_ne_root {cs : List OTree}
    (i : Fin (OTree.node cs).children.length)
    {p : Pos (OTree.node cs).children[i]} (hp : p ≠ .root)
    (h : Pos.child (T := .node cs) i p ≠ .root) :
    (OTree.node cs).delChildAt (.child i p) h = .node (cs.set i.1 (cs[i.1].delChildAt p hp)) := by
  cases p with
  | root => exact absurd rfl hp
  | child _ _ => rfl

theorem isUniqueChild_mapPos_iff : {T₁ T₂ : OTree} → (d : IsoData T₁ T₂) → (v : Pos T₁) →
    IsUniqueChild (d.mapPos v) ↔ IsUniqueChild v
  | _, _, .node _ _, .root => Iff.rfl
  | _, _, .node e h, .child i .root => by
    have hlen : _ = _ := Fintype.card_congr e
    simp only [Fintype.card_fin] at hlen
    change IsUniqueChild (Pos.child (T := .node _) (e i) ((h i).mapPos .root)) ↔ _
    rw [mapPos_root, isUniqueChild_child_root_iff]
    exact (isUniqueChild_child_root_iff (cs := _) (e i)).trans (by rw [hlen])
  | .node cs₁, .node cs₂, .node e h, .child i (.child j q) => by
    have hne : (h i).mapPos (.child j q) ≠ .root :=
      ((h i).mapPos_ne_root_iff _).mpr (by intro h'; cases h')
    exact (isUniqueChild_child_of_ne_root (T := .node cs₂) (e i) hne).trans
      (isUniqueChild_mapPos_iff (h i) (.child j q))

theorem mapPos_parent : {T₁ T₂ : OTree} → (d : IsoData T₁ T₂) → (v : Pos T₁) →
    (hv : v ≠ .root) →
    d.mapPos (parent v hv) = parent (d.mapPos v) ((d.mapPos_ne_root_iff v).mpr hv)
  | _, _, .node _ _, .root, hv => absurd rfl hv
  | .node cs₁, .node cs₂, .node e h, .child i .root, _ => by
    simp only [parent, mapPos]
    exact (parent_child_of_eq_root (T := .node cs₂) (e i) (mapPos_root (h i)) _).symm
  | .node cs₁, .node cs₂, .node e h, .child i (.child j q), _ => by
    have hne : (h i).mapPos (.child j q) ≠ .root :=
      ((h i).mapPos_ne_root_iff _).mpr (by intro h'; cases h')
    have hpar := parent_child_of_ne_root (T := .node cs₂) (e i) hne (by intro h'; cases h')
    have hih := mapPos_parent (h i) (.child j q) (by intro h'; cases h')
    exact (congrArg (Pos.child (T := .node cs₂) (e i)) hih).trans hpar.symm

private theorem iso_replaceAt : {T₁ T₂ : OTree} → (d : IsoData T₁ T₂) → (v : Pos T₁) →
    {S₁ S₂ : OTree} → S₁.Iso S₂ → (T₁.replaceAt v S₁).Iso (T₂.replaceAt (d.mapPos v) S₂)
  | _, _, .node _ _, .root, _, _, hS => hS
  | .node cs₁, .node cs₂, .node e h, .child i p, S₁, S₂, hS => by
    simp only [replaceAt, mapPos, children_node]
    have hlen₁ : (cs₁.set i.1 (cs₁[i].replaceAt p S₁)).length = cs₁.length := List.length_set
    have hlen₂ : (cs₂.set (e i).1 (cs₂[e i].replaceAt ((h i).mapPos p) S₂)).length = cs₂.length :=
      List.length_set
    let e' : Fin (cs₁.set i.1 (cs₁[i].replaceAt p S₁)).length ≃
        Fin (cs₂.set (e i).1 (cs₂[e i].replaceAt ((h i).mapPos p) S₂)).length :=
      (finCongr hlen₁).trans (e.trans (finCongr hlen₂).symm)
    refine .node e' fun j => ?_
    let j₀ : Fin cs₁.length := ⟨j.1, by have := j.2; omega⟩
    have hej : (e' j).1 = (e j₀).1 := rfl
    change (cs₁.set i.1 (cs₁[i].replaceAt p S₁))[j.1].Iso
      (cs₂.set (e i).1 (cs₂[e i].replaceAt ((h i).mapPos p) S₂))[(e' j).1]
    simp only [hej]
    by_cases hji : j₀ = i
    · have hjv : j.1 = i.1 := congrArg Fin.val hji
      have hev : (e j₀).1 = (e i).1 := by rw [hji]
      simp only [hjv, hev, List.getElem_set_self]
      exact iso_replaceAt (h i) p hS
    · have hjv : i.1 ≠ j.1 := fun heq => hji (Fin.ext heq.symm)
      have hev : (e i).1 ≠ (e j₀).1 := fun heq => hji (e.injective (Fin.ext heq)).symm
      rw [List.getElem_set_ne hjv, List.getElem_set_ne hev]
      exact (iso_iff_nonempty_isoData _ _).mpr ⟨h j₀⟩

private theorem iso_eraseIdx_equiv {cs₁ cs₂ : List OTree}
    (e : Fin cs₁.length ≃ Fin cs₂.length) (h : ∀ j : Fin cs₁.length, cs₁[j].Iso cs₂[e j])
    (i : Fin cs₁.length) :
    (OTree.node (cs₁.eraseIdx i.1)).Iso (OTree.node (cs₂.eraseIdx (e i).1)) := by
  have h1 : (cs₁.eraseIdx i.1).length = cs₁.length - 1 := List.length_eraseIdx_of_lt i.2
  have h2 : (cs₂.eraseIdx (e i).1).length = cs₂.length - 1 := List.length_eraseIdx_of_lt (e i).2
  let ins₁ : Fin (cs₁.eraseIdx i.1).length → Fin cs₁.length :=
    fun k => if k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
  have hins₁_ne : ∀ k, ins₁ k ≠ i := fun k hk => by
    have hval : (ins₁ k).1 = i.1 := congrArg Fin.val hk
    by_cases hlt : k.1 < i.1 <;> simp [ins₁, hlt] at hval <;> omega
  let ins₂ : Fin (cs₂.eraseIdx (e i).1).length → Fin cs₂.length :=
    fun k => if k.1 < (e i).1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
  have hins₂_ne : ∀ k, ins₂ k ≠ e i := fun k hk => by
    have hval : (ins₂ k).1 = (e i).1 := congrArg Fin.val hk
    by_cases hlt : k.1 < (e i).1 <;> simp [ins₂, hlt] at hval <;> omega
  let proj₁ : {x : Fin cs₁.length // x ≠ i} ≃ Fin (cs₁.eraseIdx i.1).length :=
    { toFun := fun ⟨x, hx⟩ =>
        if hlt : x.1 < i.1 then ⟨x.1, by have := i.2; omega⟩
        else ⟨x.1 - 1, by have := x.2; have : x.1 ≠ i.1 := fun h' => hx (Fin.ext h'); omega⟩
      invFun := fun k => ⟨ins₁ k, hins₁_ne k⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; apply Fin.ext
        have hne : x.1 ≠ i.1 := fun h' => hx (Fin.ext h')
        by_cases hlt : x.1 < i.1
        · simp [ins₁, hlt]
        · have hge : ¬ (x.1 - 1 < i.1) := by omega
          simp [ins₁, hlt, hge]; omega
      right_inv := fun k => by
        apply Fin.ext
        by_cases hlt : k.1 < i.1
        · simp [ins₁, hlt]
        · have hge : ¬ (k.1 + 1 < i.1) := by omega
          simp [ins₁, hlt, hge] }
  let proj₂ : {x : Fin cs₂.length // x ≠ e i} ≃ Fin (cs₂.eraseIdx (e i).1).length :=
    { toFun := fun ⟨x, hx⟩ =>
        if hlt : x.1 < (e i).1 then ⟨x.1, by have := (e i).2; omega⟩
        else ⟨x.1 - 1, by have := x.2; have : x.1 ≠ (e i).1 := fun h' => hx (Fin.ext h'); omega⟩
      invFun := fun k => ⟨ins₂ k, hins₂_ne k⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; apply Fin.ext
        have hne : x.1 ≠ (e i).1 := fun h' => hx (Fin.ext h')
        by_cases hlt : x.1 < (e i).1
        · simp [ins₂, hlt]
        · have hge : ¬ (x.1 - 1 < (e i).1) := by omega
          simp [ins₂, hlt, hge]; omega
      right_inv := fun k => by
        apply Fin.ext
        by_cases hlt : k.1 < (e i).1
        · simp [ins₂, hlt]
        · have hge : ¬ (k.1 + 1 < (e i).1) := by omega
          simp [ins₂, hlt, hge] }
  let eSub : {x : Fin cs₁.length // x ≠ i} ≃ {y : Fin cs₂.length // y ≠ e i} :=
    { toFun := fun ⟨x, hx⟩ => ⟨e x, fun h' => hx (e.injective h')⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, fun h' => hy (by rw [← h', Equiv.apply_symm_apply])⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }
  let e' : Fin (cs₁.eraseIdx i.1).length ≃ Fin (cs₂.eraseIdx (e i).1).length :=
    proj₁.symm.trans (eSub.trans proj₂)
  refine .node e' fun k => ?_
  have hget₁ : (cs₁.eraseIdx i.1)[k.1] = cs₁[(ins₁ k).1] := by
    rw [List.getElem_eraseIdx]
    by_cases hlt : k.1 < i.1 <;> simp [ins₁, hlt]
  have hget₂ : (cs₂.eraseIdx (e i).1)[(e' k).1] = cs₂[(e (ins₁ k)).1] := by
    have hval : (e' k).1 =
        if (e (ins₁ k)).1 < (e i).1 then (e (ins₁ k)).1 else (e (ins₁ k)).1 - 1 := by
      change (proj₂ (eSub ⟨ins₁ k, hins₁_ne k⟩)).1 = _
      by_cases hlt : (e (ins₁ k)).1 < (e i).1 <;>
        simp only [proj₂, eSub, Equiv.coe_fn_mk, hlt, ↓reduceDIte, ↓reduceIte]
    have hne : (e (ins₁ k)).1 ≠ (e i).1 := fun h' => hins₁_ne k (e.injective (Fin.ext h'))
    rw [List.getElem_eraseIdx]
    by_cases hlt : (e' k).1 < (e i).1
    · simp only [hlt, ↓reduceDIte]
      congr 1
      by_cases h2 : (e (ins₁ k)).1 < (e i).1 <;> simp only [h2, ↓reduceIte] at hval <;> omega
    · simp only [hlt, ↓reduceDIte]
      congr 1
      by_cases h2 : (e (ins₁ k)).1 < (e i).1 <;> simp only [h2, ↓reduceIte] at hval <;> omega
  change (cs₁.eraseIdx i.1)[k.1].Iso (cs₂.eraseIdx (e i).1)[(e' k).1]
  rw [hget₁, hget₂]
  exact h (ins₁ k)

private theorem iso_delChildAt : {T₁ T₂ : OTree} → (d : IsoData T₁ T₂) → (k : Pos T₁) →
    (hk : k ≠ .root) →
    (T₁.delChildAt k hk).Iso (T₂.delChildAt (d.mapPos k) ((d.mapPos_ne_root_iff k).mpr hk))
  | _, _, .node _ _, .root, hk => absurd rfl hk
  | .node cs₁, .node cs₂, .node e h, .child i .root, _ => by
    have h2 : (OTree.node cs₂).delChildAt (.child (e i) ((h i).mapPos .root))
        (by intro h'; cases h') = .node (cs₂.eraseIdx (e i).1) :=
      delChildAt_child_of_eq_root (cs := cs₂) (e i) (mapPos_root (h i)) _
    change (OTree.node (cs₁.eraseIdx i.1)).Iso
      ((OTree.node cs₂).delChildAt (.child (e i) ((h i).mapPos .root)) _)
    rw [h2]
    exact iso_eraseIdx_equiv e (fun j => (iso_iff_nonempty_isoData _ _).mpr ⟨h j⟩) i
  | .node cs₁, .node cs₂, .node e h, .child i (.child j q), _ => by
    have ih := iso_delChildAt (h i) (.child j q) (by intro h'; cases h')
    have hne : (h i).mapPos (.child j q) ≠ .root :=
      ((h i).mapPos_ne_root_iff _).mpr (by intro h'; cases h')
    have h2 : (OTree.node cs₂).delChildAt (.child (e i) ((h i).mapPos (.child j q)))
        (by intro h'; cases h') =
        .node (cs₂.set (e i).1 (cs₂[(e i).1].delChildAt ((h i).mapPos (.child j q)) hne)) :=
      delChildAt_child_of_ne_root (cs := cs₂) (e i) hne _
    change (OTree.node (cs₁.set i.1 (cs₁[i.1].delChildAt (.child j q) (by intro h'; cases h')))).Iso
      ((OTree.node cs₂).delChildAt (.child (e i) ((h i).mapPos (.child j q))) _)
    rw [h2]
    have hlen₁ : (cs₁.set i.1 (cs₁[i].delChildAt (.child j q) (by intro h'; cases h'))).length =
        cs₁.length := List.length_set
    have hlen₂ : (cs₂.set (e i).1 (cs₂[e i].delChildAt ((h i).mapPos (.child j q)) hne)).length =
        cs₂.length := List.length_set
    let e' := (finCongr hlen₁).trans (e.trans (finCongr hlen₂).symm)
    refine .node e' fun idx => ?_
    let j₀ : Fin cs₁.length := ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 List.length_set⟩
    have hej : (e' idx).1 = (e j₀).1 := rfl
    change (cs₁.set i.1 _)[idx.1].Iso (cs₂.set (e i).1 _)[(e' idx).1]
    simp only [hej]
    by_cases hji : j₀ = i
    · have hjv : idx.1 = i.1 := congrArg Fin.val hji
      have hev : (e j₀).1 = (e i).1 := by rw [hji]
      simp only [hjv, hev, List.getElem_set_self]
      exact ih
    · have hjv : i.1 ≠ idx.1 := fun heq => hji (Fin.ext heq.symm)
      have hev : (e i).1 ≠ (e j₀).1 := fun heq => hji (e.injective (Fin.ext heq)).symm
      rw [List.getElem_set_ne hjv, List.getElem_set_ne hev]
      exact (iso_iff_nonempty_isoData _ _).mpr ⟨h j₀⟩

private theorem delLeaf_eq {T : OTree} {k₁ k₂ : Pos T} {hl₁ hl₂ hne₁ hne₂} (h : k₁ = k₂) :
    EditOp.delLeaf k₁ hl₁ hne₁ = EditOp.delLeaf k₂ hl₂ hne₂ := by subst h; rfl

private theorem addInternal_eq {T : OTree} {u₁ u₂ : Pos T} {h₁ h₂} (h : u₁ = u₂) :
    EditOp.addInternal u₁ h₁ = EditOp.addInternal u₂ h₂ := by subst h; rfl

private theorem delInternal_eq {T : OTree} {k₁ k₂ : Pos T} {hl₁ hl₂ hu₁ hu₂} (h : k₁ = k₂) :
    EditOp.delInternal k₁ hl₁ hu₁ = EditOp.delInternal k₂ hl₂ hu₂ := by subst h; rfl

/-- Bijection on elementary edit operations induced by a tree isomorphism `d : IsoData T₁ T₂`. -/
def mapEditOp {T₁ T₂ : OTree} (d : IsoData T₁ T₂) : EditOp T₁ ≃ EditOp T₂ where
  toFun
    | .addLeaf u => .addLeaf (d.mapPos u)
    | .delLeaf k hl hne =>
      .delLeaf (d.mapPos k) ((d.isLeaf_mapPos_iff k).mpr hl) ((d.mapPos_ne_root_iff k).mpr hne)
    | .addInternal u hnl =>
      .addInternal (d.mapPos u) (mt (d.isLeaf_mapPos_iff u).mp hnl)
    | .delInternal k hnl hu =>
      .delInternal (d.mapPos k) (mt (d.isLeaf_mapPos_iff k).mp hnl)
        ((d.isUniqueChild_mapPos_iff k).mpr hu)
  invFun
    | .addLeaf u => .addLeaf (d.symm.mapPos u)
    | .delLeaf k hl hne =>
      .delLeaf (d.symm.mapPos k)
        ((d.isLeaf_mapPos_iff (d.symm.mapPos k)).mp (by rw [d.mapPos_apply_symm]; exact hl))
        ((d.mapPos_ne_root_iff (d.symm.mapPos k)).mp (by rw [d.mapPos_apply_symm]; exact hne))
    | .addInternal u hnl =>
      .addInternal (d.symm.mapPos u)
        (fun hl => hnl (by
          have := (d.isLeaf_mapPos_iff (d.symm.mapPos u)).mpr hl
          rwa [d.mapPos_apply_symm] at this))
    | .delInternal k hnl hu =>
      .delInternal (d.symm.mapPos k)
        (fun hl => hnl (by
          have := (d.isLeaf_mapPos_iff (d.symm.mapPos k)).mpr hl
          rwa [d.mapPos_apply_symm] at this))
        ((d.isUniqueChild_mapPos_iff (d.symm.mapPos k)).mp (by rw [d.mapPos_apply_symm]; exact hu))
  left_inv o := by
    cases o with
    | addLeaf u => exact congrArg EditOp.addLeaf (d.mapPos_symm_apply u)
    | delLeaf k _ _ => exact delLeaf_eq (d.mapPos_symm_apply k)
    | addInternal u _ => exact addInternal_eq (d.mapPos_symm_apply u)
    | delInternal k _ _ => exact delInternal_eq (d.mapPos_symm_apply k)
  right_inv o := by
    cases o with
    | addLeaf u => exact congrArg EditOp.addLeaf (d.mapPos_apply_symm u)
    | delLeaf k _ _ => exact delLeaf_eq (d.mapPos_apply_symm k)
    | addInternal u _ => exact addInternal_eq (d.mapPos_apply_symm u)
    | delInternal k _ _ => exact delInternal_eq (d.mapPos_apply_symm k)

theorem mapEditOp_isAdd {T₁ T₂ : OTree} (d : IsoData T₁ T₂) (o : EditOp T₁) :
    (d.mapEditOp o).isAdd = o.isAdd := by
  cases o <;> rfl

theorem iso_apply_mapEditOp {T₁ T₂ : OTree} (d : IsoData T₁ T₂) (o : EditOp T₁) :
    o.apply.Iso (d.mapEditOp o).apply := by
  cases o with
  | addLeaf u =>
    refine iso_replaceAt d u ?_
    have hiso := d.iso_subtree_mapPos u
    cases h1 : T₁.subtree u with
    | node cs₁ =>
      cases h2 : T₂.subtree (d.mapPos u) with
      | node cs₂ =>
        rw [h1, h2] at hiso
        cases hiso with
        | node e he =>
          simp only [children_node]
          have hlen1 : (cs₁ ++ [OTree.leaf]).length = cs₁.length + 1 := by simp
          have hlen2 : (cs₂ ++ [OTree.leaf]).length = cs₂.length + 1 := by simp
          let e' : Fin (cs₁ ++ [OTree.leaf]).length ≃ Fin (cs₂ ++ [OTree.leaf]).length :=
            { toFun := fun i =>
                if hlt : i.1 < cs₁.length then ⟨(e ⟨i.1, hlt⟩).1, by omega⟩
                else ⟨cs₂.length, by omega⟩
              invFun := fun j =>
                if hlt : j.1 < cs₂.length then ⟨(e.symm ⟨j.1, hlt⟩).1, by omega⟩
                else ⟨cs₁.length, by omega⟩
              left_inv := fun i => by
                apply Fin.ext
                by_cases h1 : i.1 < cs₁.length
                · have h2 : (e ⟨i.1, h1⟩).1 < cs₂.length := (e ⟨i.1, h1⟩).2
                  simp [h1, h2]
                · have hi : i.1 = cs₁.length := by have := i.2; omega
                  simp [hi]
              right_inv := fun j => by
                apply Fin.ext
                by_cases h1 : j.1 < cs₂.length
                · have h2 : (e.symm ⟨j.1, h1⟩).1 < cs₁.length := (e.symm ⟨j.1, h1⟩).2
                  simp [h1, h2]
                · have hj : j.1 = cs₂.length := by have := j.2; omega
                  simp [hj] }
          refine .node e' fun i => ?_
          change (cs₁ ++ [OTree.leaf])[i.1].Iso (cs₂ ++ [OTree.leaf])[(e' i).1]
          by_cases hlt : i.1 < cs₁.length
          · have hev : (e' i).1 = (e ⟨i.1, hlt⟩).1 := by simp [e', hlt]
            simp only [hev]
            rw [List.getElem_append_left hlt, List.getElem_append_left (e ⟨i.1, hlt⟩).2]
            exact he ⟨i.1, hlt⟩
          · have hi : i.1 = cs₁.length := by have := i.2; omega
            have hev : (e' i).1 = cs₂.length := by simp [e', hlt]
            simp [hi, hev, iso_refl]
  | delLeaf k hl hne => exact iso_delChildAt d k hne
  | addInternal u _ =>
    refine iso_replaceAt d u (.node (Equiv.refl (Fin 1)) fun i => ?_)
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact d.iso_subtree_mapPos u
  | delInternal k _ hu =>
    have hpar := d.mapPos_parent k (isUniqueChild_ne_root hu)
    change (T₁.replaceAt (parent k (isUniqueChild_ne_root hu)) (T₁.subtree k)).Iso
      (T₂.replaceAt (parent (d.mapPos k) _) (T₂.subtree (d.mapPos k)))
    rw [← hpar]
    exact iso_replaceAt d (parent k (isUniqueChild_ne_root hu)) (d.iso_subtree_mapPos k)

end OTree.IsoData

/-! ### 4. Symmetry of Single-Step Edits and CUTED Distance (`main.tex:194-226`) -/

/-- One-step edit adjacency between unordered rooted trees: `y` is obtained from `x` by a single
elementary edit operation. -/
@[expose] def OneStepEdit (x y : UnorderedTree) : Prop :=
  ∃ (T : OTree) (o : EditOp T), Quotient.mk OTree.isoSetoid T = x ∧
    Quotient.mk OTree.isoSetoid o.apply = y

private def castPos {A B : OTree} (h : A = B) (p : Pos A) : Pos B := h ▸ p

private theorem subtree_castPos {A B : OTree} (h : A = B) (p : Pos A) :
    B.subtree (castPos h p) = A.subtree p := by subst h; rfl

private theorem replaceAt_castPos {A B : OTree} (h : A = B) (p : Pos A) (S : OTree) :
    B.replaceAt (castPos h p) S = A.replaceAt p S := by subst h; rfl

private theorem isLeaf_castPos {A B : OTree} (h : A = B) (p : Pos A) :
    IsLeaf (castPos h p) ↔ IsLeaf p := by subst h; exact Iff.rfl

private theorem isUniqueChild_castPos {A B : OTree} (h : A = B) (p : Pos A) :
    IsUniqueChild (castPos h p) ↔ IsUniqueChild p := by subst h; exact Iff.rfl

private theorem castPos_ne_root {A B : OTree} (h : A = B) {p : Pos A} (hp : p ≠ .root) :
    castPos h p ≠ .root := by subst h; exact hp

private theorem delChildAt_castPos {A B : OTree} (h : A = B) {p : Pos A} (hp : p ≠ .root) :
    B.delChildAt (castPos h p) (castPos_ne_root h hp) = A.delChildAt p hp := by subst h; rfl

private theorem parent_castPos {A B : OTree} (h : A = B) {p : Pos A} (hp : p ≠ .root) :
    parent (castPos h p) (castPos_ne_root h hp) = castPos h (parent p hp) := by subst h; rfl

private theorem perm_cons_eraseIdx {α : Type*} : (l : List α) → (i : Fin l.length) →
    (l[i.1] :: l.eraseIdx i.1).Perm l
  | [], i => Fin.elim0 i
  | a :: as, ⟨0, _⟩ => List.Perm.refl _
  | a :: as, ⟨n + 1, hn⟩ => by
    have hlt : n < as.length := Nat.lt_of_succ_lt_succ hn
    have ih := perm_cons_eraseIdx as ⟨n, hlt⟩
    exact (List.Perm.swap a (as[n]'hlt) (as.eraseIdx n)).trans (ih.cons a)

private theorem replaceAt_same_pos_iso : (T : OTree) → (u : Pos T) → (S : OTree) →
    ∃ v : Pos (T.replaceAt u S), (T.replaceAt u S).subtree v = S ∧
      ∀ S', (T.replaceAt u S).replaceAt v S' = T.replaceAt u S'
  | _, .root, S => ⟨.root, rfl, fun _ => rfl⟩
  | .node cs, .child i p, S => by
    change ∃ v : Pos (OTree.node (cs.set i.1 (cs[i.1].replaceAt p S))),
      (OTree.node (cs.set i.1 (cs[i.1].replaceAt p S))).subtree v = S ∧
        ∀ S', (OTree.node (cs.set i.1 (cs[i.1].replaceAt p S))).replaceAt v S' =
          OTree.node (cs.set i.1 (cs[i.1].replaceAt p S'))
    obtain ⟨v, hvsub, hvrep⟩ := replaceAt_same_pos_iso cs[i.1] p S
    have hlen : (cs.set i.1 (cs[i.1].replaceAt p S)).length = cs.length := List.length_set
    let idx : Fin (OTree.node (cs.set i.1 (cs[i.1].replaceAt p S))).children.length :=
      ⟨i.1, hlen.symm ▸ i.2⟩
    have hget : cs[i.1].replaceAt p S =
        (OTree.node (cs.set i.1 (cs[i.1].replaceAt p S))).children[idx] := by
      simp [idx]
    let v' : Pos (OTree.node (cs.set i.1 (cs[i.1].replaceAt p S))).children[idx] := castPos hget v
    refine ⟨.child idx v', ?_, ?_⟩
    · rw [subtree_child, subtree_castPos]; exact hvsub
    · intro S'
      change OTree.node ((cs.set i.1 (cs[i.1].replaceAt p S)).set i.1
        ((OTree.node (cs.set i.1 (cs[i.1].replaceAt p S))).children[idx].replaceAt v' S')) =
        OTree.node (cs.set i.1 (cs[i.1].replaceAt p S'))
      rw [replaceAt_castPos, hvrep, List.set_set]

private theorem delChildAt_of_addLeaf : (T : OTree) → (u : Pos T) →
    ∃ (k : Pos (EditOp.addLeaf u).apply) (hl : IsLeaf k) (hne : k ≠ .root),
      (EditOp.delLeaf k hl hne).apply = T
  | .node cs, .root => by
    let idx : Fin (cs ++ [OTree.leaf]).length := ⟨cs.length, by simp⟩
    have hget : (cs ++ [OTree.leaf])[idx.1] = OTree.leaf := by simp [idx]
    have hl : IsLeaf (T := .node (cs ++ [OTree.leaf])) (.child idx .root) := by
      change ((cs ++ [OTree.leaf])[idx.1]).children = []
      rw [hget]; rfl
    refine ⟨.child idx .root, hl, (by intro h; cases h), ?_⟩
    change OTree.node ((cs ++ [OTree.leaf]).eraseIdx cs.length) = OTree.node cs
    simp [List.eraseIdx_append_of_length_le]
  | .node cs, .child i p => by
    change ∃ (k : Pos (OTree.node (cs.set i.1 (EditOp.addLeaf p).apply)))
      (hl : IsLeaf k) (hne : k ≠ .root), (EditOp.delLeaf k hl hne).apply = OTree.node cs
    obtain ⟨k, hl, hne, hk⟩ := delChildAt_of_addLeaf (OTree.node cs).children[i] p
    have hlen : (cs.set i.1 (EditOp.addLeaf p).apply).length = cs.length := List.length_set
    let idx : Fin (OTree.node (cs.set i.1 (EditOp.addLeaf p).apply)).children.length :=
      ⟨i.1, hlen.symm ▸ i.2⟩
    have hget : (EditOp.addLeaf p).apply =
        (OTree.node (cs.set i.1 (EditOp.addLeaf p).apply)).children[idx] := by
      simp [idx]
    let k' : Pos (OTree.node (cs.set i.1 (EditOp.addLeaf p).apply)).children[idx] := castPos hget k
    have hl' : IsLeaf (T := .node (cs.set i.1 (EditOp.addLeaf p).apply)) (.child idx k') := by
      change IsLeaf k'
      exact (isLeaf_castPos hget k).mpr hl
    refine ⟨.child idx k', hl', (by intro h; cases h), ?_⟩
    change (OTree.node (cs.set i.1 (EditOp.addLeaf p).apply)).delChildAt (.child idx k') _ =
      OTree.node cs
    have hne' : k' ≠ .root := castPos_ne_root hget hne
    rw [OTree.IsoData.delChildAt_child_of_ne_root (cs := cs.set i.1 (EditOp.addLeaf p).apply)
      idx hne']
    have hdel : (cs.set i.1 (EditOp.addLeaf p).apply)[idx.1].delChildAt k' hne' =
        (EditOp.addLeaf p).apply.delChildAt k hne :=
      delChildAt_castPos hget hne
    have hk' : (EditOp.addLeaf p).apply.delChildAt k hne = cs[i.1] := hk
    rw [hdel, hk', List.set_set, List.set_getElem_self]

private theorem addLeaf_of_delLeaf : (T : OTree) → (k : Pos T) → (hl : IsLeaf k) →
    (hne : k ≠ .root) →
    ∃ o : EditOp (EditOp.delLeaf k hl hne).apply, o.apply.Iso T
  | _, .root, _, hne => absurd rfl hne
  | .node cs, .child i .root, hl, _ => by
    refine ⟨.addLeaf .root, ?_⟩
    change (OTree.node (cs.eraseIdx i.1 ++ [OTree.leaf])).Iso (OTree.node cs)
    have hcs_i : cs[i.1] = OTree.leaf := by
      have hl' : cs[i.1].children = [] := hl
      cases h : cs[i.1] with
      | node sub =>
        rw [h] at hl'
        have hsub : sub = [] := hl'
        subst hsub; rfl
    have hperm : (cs.eraseIdx i.1 ++ [OTree.leaf]).Perm cs := by
      have h1 : (cs.eraseIdx i.1 ++ [OTree.leaf]).Perm (OTree.leaf :: cs.eraseIdx i.1) :=
        List.perm_append_comm
      have h2 : (cs[i.1] :: cs.eraseIdx i.1).Perm cs := perm_cons_eraseIdx cs i
      rw [hcs_i] at h2
      exact h1.trans h2
    exact iso_of_perm hperm
  | .node cs, .child i (.child j q), hl, _ => by
    have hl_sub : IsLeaf (T := cs[i.1]) (.child j q) := hl
    obtain ⟨o, ho⟩ := addLeaf_of_delLeaf cs[i.1] (.child j q) hl_sub (by intro h; cases h)
    have hlen : (cs.set i.1 (cs[i.1].delChildAt (.child j q) (by intro h; cases h))).length =
        cs.length := List.length_set
    let idx : Fin (OTree.node (cs.set i.1
        (cs[i.1].delChildAt (.child j q) (by intro h; cases h)))).children.length :=
      ⟨i.1, hlen.symm ▸ i.2⟩
    have hget : (EditOp.delLeaf (T := cs[i.1]) (.child j q) hl_sub (by intro h; cases h)).apply =
        (OTree.node (cs.set i.1
          (cs[i.1].delChildAt (.child j q) (by intro h; cases h)))).children[idx] := by
      simp [EditOp.apply, idx]
    have hsz_sub : (cs[i.1].subtree (.child j q)).size = 1 := by
      cases h : cs[i.1].subtree (.child j q) with
      | node sub =>
        have hsub : sub = [] := by
          have : (cs[i.1].subtree (.child j q)).children = [] := hl_sub
          rw [h] at this; exact this
        subst hsub; simp
    cases o with
    | addLeaf u =>
      let u' : Pos (OTree.node (cs.set i.1 _)).children[idx] := castPos hget u
      refine ⟨.addLeaf (.child idx u'), ?_⟩
      change (OTree.node ((cs.set i.1 _).set i.1 _)).Iso (OTree.node cs)
      rw [List.set_set]
      have hsub_iso : ((OTree.node (cs.set i.1 _)).children[idx].replaceAt u'
          (.node (((OTree.node (cs.set i.1 _)).children[idx].subtree u').children ++
            [OTree.leaf]))).Iso cs[i.1] := by
        rw [subtree_castPos, replaceAt_castPos]; exact ho
      refine .node (finCongr List.length_set) fun m => ?_
      change (cs.set i.1 _)[m.1].Iso cs[m.1]
      by_cases hm : m.1 = i.1
      · simp only [hm, List.getElem_set_self]; exact hsub_iso
      · rw [List.getElem_set_ne (Ne.symm hm)]; exact iso_refl _
    | delLeaf k' hl' hne' =>
      have hdec := EditOp.size_apply_of_not_isAdd (o := EditOp.delLeaf k' hl' hne') rfl
      have h1 := ho.size_eq
      have h2 := size_delChildAt cs[i.1] (.child j q) (by intro h; cases h)
      dsimp only [EditOp.apply] at hdec h1
      omega
    | delInternal k' hnl' hu' =>
      have hdec := EditOp.size_apply_of_not_isAdd (o := EditOp.delInternal k' hnl' hu') rfl
      have h1 := ho.size_eq
      have h2 := size_delChildAt cs[i.1] (.child j q) (by intro h; cases h)
      dsimp only [EditOp.apply] at hdec h1
      omega
    | addInternal u hnl =>
      let u' : Pos (OTree.node (cs.set i.1 _)).children[idx] := castPos hget u
      have hnl' : ¬ IsLeaf (T := .node (cs.set i.1 _)) (.child idx u') := by
        change ¬ IsLeaf u'
        exact mt (isLeaf_castPos hget u).mp hnl
      refine ⟨.addInternal (.child idx u') hnl', ?_⟩
      change (OTree.node ((cs.set i.1 _).set i.1 _)).Iso (OTree.node cs)
      rw [List.set_set]
      have hsub_iso : ((OTree.node (cs.set i.1 _)).children[idx].replaceAt u'
          (.node [(OTree.node (cs.set i.1 _)).children[idx].subtree u'])).Iso cs[i.1] := by
        rw [subtree_castPos, replaceAt_castPos]; exact ho
      refine .node (finCongr List.length_set) fun m => ?_
      change (cs.set i.1 _)[m.1].Iso cs[m.1]
      by_cases hm : m.1 = i.1
      · simp only [hm, List.getElem_set_self]; exact hsub_iso
      · rw [List.getElem_set_ne (Ne.symm hm)]; exact iso_refl _

private theorem delInternal_of_addInternal : (T : OTree) → (u : Pos T) → (hnl : ¬ IsLeaf u) →
    ∃ (k : Pos (EditOp.addInternal u hnl).apply) (hnlk : ¬ IsLeaf k) (huk : IsUniqueChild k),
      (EditOp.delInternal k hnlk huk).apply = T
  | .node cs, .root, hnl => by
    let k : Pos (OTree.node [OTree.node cs]) := .child ⟨0, Nat.zero_lt_one⟩ .root
    have hnl' : ¬ IsLeaf k := hnl
    have huniq : IsUniqueChild k := rfl
    exact ⟨k, hnl', huniq, rfl⟩
  | .node cs, .child i p, hnl => by
    have hnl_sub : ¬ IsLeaf (T := (OTree.node cs).children[i]) p := hnl
    change ∃ (k : Pos (OTree.node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)))
      (hnlk : ¬ IsLeaf k) (huk : IsUniqueChild k),
      (EditOp.delInternal k hnlk huk).apply = OTree.node cs
    obtain ⟨k, hnlk, huk, ho⟩ := delInternal_of_addInternal (OTree.node cs).children[i] p hnl_sub
    have hlen : (cs.set i.1 (EditOp.addInternal p hnl_sub).apply).length = cs.length :=
      List.length_set
    let idx : Fin (OTree.node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)).children.length :=
      ⟨i.1, hlen.symm ▸ i.2⟩
    have hget : (EditOp.addInternal p hnl_sub).apply =
        (OTree.node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)).children[idx] := by
      simp [idx]
    let k' : Pos (OTree.node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)).children[idx] :=
      castPos hget k
    have hne : k ≠ .root := isUniqueChild_ne_root huk
    have hne' : k' ≠ .root := castPos_ne_root hget hne
    have hnlk' : ¬ IsLeaf (T := .node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply))
        (.child idx k') := by
      change ¬ IsLeaf k'
      exact mt (isLeaf_castPos hget k).mp hnlk
    have huk' : IsUniqueChild (T := .node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply))
        (.child idx k') := by
      rw [OTree.IsoData.isUniqueChild_child_of_ne_root idx hne']
      exact (isUniqueChild_castPos hget k).mpr huk
    refine ⟨.child idx k', hnlk', huk', ?_⟩
    change (OTree.node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)).replaceAt
      (parent (.child idx k') _)
      ((OTree.node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)).subtree (.child idx k')) =
      OTree.node cs
    rw [OTree.IsoData.parent_child_of_ne_root
      (T := .node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)) idx hne',
      parent_castPos hget hne, subtree_child]
    have hsubk :
        (OTree.node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)).children[idx].subtree k' =
        (EditOp.addInternal p hnl_sub).apply.subtree k :=
      subtree_castPos hget k
    rw [hsubk]
    change OTree.node ((cs.set i.1 (EditOp.addInternal p hnl_sub).apply).set i.1
      ((OTree.node (cs.set i.1 (EditOp.addInternal p hnl_sub).apply)).children[idx].replaceAt
        (castPos hget (parent k hne)) ((EditOp.addInternal p hnl_sub).apply.subtree k))) =
      OTree.node cs
    rw [replaceAt_castPos, List.set_set]
    change OTree.node (cs.set i.1 (EditOp.delInternal k hnlk huk).apply) = OTree.node cs
    rw [ho]
    exact congrArg OTree.node (List.set_getElem_self i.2)

private theorem replaceAt_subtree_self : {S : OTree} → (w : Pos S) →
    S.replaceAt w (S.subtree w) = S
  | _, .root => rfl
  | .node cs, .child i p => by
    simp only [replaceAt, subtree_child]
    rw [replaceAt_subtree_self p]
    exact congrArg OTree.node (List.set_getElem_self i.2)

theorem oneStepEdit_symm {x y : UnorderedTree} (h : OneStepEdit x y) : OneStepEdit y x := by
  obtain ⟨T, o, rfl, rfl⟩ := h
  cases o with
  | addLeaf u =>
    obtain ⟨k, hl, hne, hk⟩ := delChildAt_of_addLeaf T u
    exact ⟨_, .delLeaf k hl hne, rfl, congrArg (Quotient.mk OTree.isoSetoid) hk⟩
  | delLeaf k hl hne =>
    obtain ⟨o', ho'⟩ := addLeaf_of_delLeaf T k hl hne
    exact ⟨_, o', rfl, Quotient.sound ho'⟩
  | addInternal u hnl =>
    obtain ⟨k, hnlk, huk, ho'⟩ := delInternal_of_addInternal T u hnl
    exact ⟨_, .delInternal k hnlk huk, rfl, congrArg (Quotient.mk OTree.isoSetoid) ho'⟩
  | delInternal k hnl hu =>
    let u := parent k (isUniqueChild_ne_root hu)
    obtain ⟨v, hvsub, hvrep⟩ := replaceAt_same_pos_iso T u (T.subtree k)
    have hvnl : ¬ IsLeaf v := by simpa [IsLeaf, hvsub] using hnl
    refine ⟨_, .addInternal v hvnl, rfl, congrArg (Quotient.mk OTree.isoSetoid) ?_⟩
    change (T.replaceAt u (T.subtree k)).replaceAt v
      (.node [(T.replaceAt u (T.subtree k)).subtree v]) = T
    rw [hvsub, hvrep, ← EditOp.subtree_parent_of_isUniqueChild hu]
    exact replaceAt_subtree_self u

theorem oneStepEdit_size_diff {x y : UnorderedTree} (h : OneStepEdit x y) :
    y.size = x.size + 1 ∨ y.size + 1 = x.size := by
  obtain ⟨T, o, rfl, rfl⟩ := h
  simp only [UnorderedTree.size_mk]
  cases hadd : o.isAdd
  · exact Or.inr (EditOp.size_apply_of_not_isAdd hadd)
  · exact Or.inl (EditOp.size_apply_of_isAdd hadd)

theorem oneStepEdit_ne {x y : UnorderedTree} (h : OneStepEdit x y) : x ≠ y := by
  intro heq
  subst heq
  rcases oneStepEdit_size_diff h with h1 | h1 <;> omega

/-- `EditReach n x y` holds when `y` is obtained from `x` by an applicable sequence of `n`
elementary edit operations (`main.tex:194-200`). -/
inductive EditReach : ℕ → UnorderedTree → UnorderedTree → Prop
  | zero (x : UnorderedTree) : EditReach 0 x x
  | step {n : ℕ} {x y z : UnorderedTree} : OneStepEdit x y → EditReach n y z → EditReach (n + 1) x z

theorem EditReach.trans {m n : ℕ} {x y z : UnorderedTree}
    (h1 : EditReach m x y) (h2 : EditReach n y z) : EditReach (m + n) x z := by
  induction h1 with
  | zero _ => simpa using h2
  | step hxy _ ih =>
    rw [Nat.succ_add]
    exact .step hxy (ih h2)

theorem EditReach.symm {n : ℕ} {x y : UnorderedTree} (h : EditReach n x y) : EditReach n y x := by
  induction h with
  | zero x => exact .zero x
  | step hxy _ ih =>
    simpa [Nat.add_comm] using ih.trans (.step (oneStepEdit_symm hxy) (.zero _))

theorem EditReach.mod_two {n : ℕ} {x y : UnorderedTree} (h : EditReach n x y) :
    n % 2 = (x.size + y.size) % 2 := by
  induction h with
  | zero _ => omega
  | step hxy _ ih =>
    rcases oneStepEdit_size_diff hxy with hs | hs <;> omega

theorem EditReach.abs_sub_size_le {n : ℕ} {x y : UnorderedTree} (h : EditReach n x y) :
    |(y.size : ℤ) - (x.size : ℤ)| ≤ n := by
  induction h with
  | zero _ => simp
  | step hxy _ ih =>
    rw [abs_le] at ih ⊢
    rcases oneStepEdit_size_diff hxy with hs | hs <;> constructor <;> omega

private theorem editReach_leaf (T : OTree) :
    EditReach (T.size - 1) (Quotient.mk OTree.isoSetoid T) UnorderedTree.leaf := by
  by_cases h1 : T.size = 1
  · have hleaf : Quotient.mk OTree.isoSetoid T = UnorderedTree.leaf :=
      (UnorderedTree.size_eq_one_iff _).mp (by simpa [UnorderedTree.size_mk] using h1)
    rw [h1, Nat.sub_self, hleaf]
    exact .zero _
  · have h2 : 2 ≤ T.size := by have := T.size_pos; omega
    obtain ⟨o, ho⟩ := EditOp.delOps_nonempty h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    have hsz := EditOp.size_apply_of_not_isAdd ho
    have hlt : o.apply.size < T.size := by omega
    have ih := editReach_leaf o.apply
    have hstep :
        EditReach (o.apply.size - 1 + 1) (Quotient.mk OTree.isoSetoid T) UnorderedTree.leaf :=
      .step ⟨T, o, rfl, rfl⟩ ih
    have heq : o.apply.size - 1 + 1 = T.size - 1 := by
      have := o.apply.size_pos
      omega
    rwa [heq] at hstep
termination_by T.size

/-- Any two unordered trees are connected by an edit sequence of length at most `#x + #y - 2`. -/
theorem exists_editReach_le_add_size_sub_two (x y : UnorderedTree) :
    ∃ n ≤ x.size + y.size - 2, EditReach n x y := by
  induction x using Quotient.ind with
  | _ T₁ =>
    induction y using Quotient.ind with
    | _ T₂ =>
      have h1 := editReach_leaf T₁
      have h2 := (editReach_leaf T₂).symm
      refine ⟨(T₁.size - 1) + (T₂.size - 1), ?_, h1.trans h2⟩
      have := T₁.size_pos
      have := T₂.size_pos
      simp only [UnorderedTree.size_mk]
      omega

theorem exists_editReach (x y : UnorderedTree) : ∃ n, EditReach n x y :=
  let ⟨n, _, h⟩ := exists_editReach_le_add_size_sub_two x y
  ⟨n, h⟩

/-- The Constrained Unordered Tree Edit Distance `δ(T, T') = min_{s(T) = T'} #s`
(`eq:def:tree dist`, `main.tex:200`). -/
noncomputable def cutedDist (x y : UnorderedTree) : ℕ := by
  classical
  exact Nat.find (exists_editReach x y)

theorem cutedDist_spec (x y : UnorderedTree) : EditReach (cutedDist x y) x y := by
  classical
  exact Nat.find_spec (exists_editReach x y)

theorem cutedDist_le_of_editReach {n : ℕ} {x y : UnorderedTree} (h : EditReach n x y) :
    cutedDist x y ≤ n := by
  classical
  exact Nat.find_min' (exists_editReach x y) h

@[simp] theorem cutedDist_self (x : UnorderedTree) : cutedDist x x = 0 :=
  Nat.eq_zero_of_le_zero (cutedDist_le_of_editReach (.zero x))

theorem cutedDist_eq_zero_iff {x y : UnorderedTree} : cutedDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hr := cutedDist_spec x y
    rw [h] at hr
    cases hr
    rfl
  · rintro rfl; exact cutedDist_self x

theorem cutedDist_symm (x y : UnorderedTree) : cutedDist x y = cutedDist y x :=
  le_antisymm
    (cutedDist_le_of_editReach (cutedDist_spec y x).symm)
    (cutedDist_le_of_editReach (cutedDist_spec x y).symm)

theorem cutedDist_triangle (x y z : UnorderedTree) :
    cutedDist x z ≤ cutedDist x y + cutedDist y z :=
  cutedDist_le_of_editReach ((cutedDist_spec x y).trans (cutedDist_spec y z))

/-- Neighbors at CUTED distance `1` are precisely trees reachable by one edit operation
(`main.tex:223-226`). -/
theorem cutedDist_eq_one_iff {x y : UnorderedTree} : cutedDist x y = 1 ↔ OneStepEdit x y := by
  constructor
  · intro h
    have hr := cutedDist_spec x y
    rw [h] at hr
    cases hr with
    | step hxz hzy =>
      cases hzy
      exact hxz
  · intro h
    have hle : cutedDist x y ≤ 1 := cutedDist_le_of_editReach (.step h (.zero y))
    have hne : cutedDist x y ≠ 0 := fun h0 => oneStepEdit_ne h (cutedDist_eq_zero_iff.mp h0)
    omega

/-- Parity invariant: `δ(T, T') ≡ #T + #T' (mod 2)`. -/
theorem cutedDist_mod_two (x y : UnorderedTree) :
    cutedDist x y % 2 = (x.size + y.size) % 2 :=
  (cutedDist_spec x y).mod_two

/-- Sharp upper bound `δ(T, T') ≤ #T + #T' - 2` on nonempty unordered trees. -/
theorem cutedDist_le_add_size_sub_two (x y : UnorderedTree) :
    cutedDist x y ≤ x.size + y.size - 2 := by
  obtain ⟨n, hle, hr⟩ := exists_editReach_le_add_size_sub_two x y
  exact (cutedDist_le_of_editReach hr).trans hle

/-- Equation `eq:size:dist` (`main.tex:628`): `|#T' - #T| ≤ δ(T, T') ≤ #T' + #T`. -/
theorem size_dist_bounds (T T' : UnorderedTree) :
    |(T'.size : ℤ) - (T.size : ℤ)| ≤ cutedDist T T' ∧ cutedDist T T' ≤ T'.size + T.size := by
  refine ⟨(cutedDist_spec T T').abs_sub_size_le, ?_⟩
  have h := cutedDist_le_add_size_sub_two T T'
  omega

/-- Equation `eq:rel:size:dist` (`main.tex:632`):
`1 - #T₀ / #Tₜ ≤ δ(T₀, Tₜ) / #Tₜ ≤ 1 + #T₀ / #Tₜ`. -/
theorem rel_size_dist_bounds (T₀ T_t : UnorderedTree) :
    1 - (T₀.size : ℝ) / (T_t.size : ℝ) ≤ (cutedDist T₀ T_t : ℝ) / (T_t.size : ℝ) ∧
      (cutedDist T₀ T_t : ℝ) / (T_t.size : ℝ) ≤ 1 + (T₀.size : ℝ) / (T_t.size : ℝ) := by
  have hpos : (0 : ℝ) < T_t.size := Nat.cast_pos.mpr T_t.size_pos
  obtain ⟨hlo, hhi⟩ := size_dist_bounds T₀ T_t
  have hloR : (T_t.size : ℝ) - (T₀.size : ℝ) ≤ (cutedDist T₀ T_t : ℝ) := by
    have h1 : (T_t.size : ℤ) - (T₀.size : ℤ) ≤ cutedDist T₀ T_t :=
      (le_abs_self _).trans hlo
    exact_mod_cast h1
  have hhiR : (cutedDist T₀ T_t : ℝ) ≤ (T_t.size : ℝ) + (T₀.size : ℝ) := by
    exact_mod_cast hhi
  constructor
  · have : 1 - (T₀.size : ℝ) / (T_t.size : ℝ) = ((T_t.size : ℝ) - T₀.size) / T_t.size := by
      field_simp
    rw [this, div_le_div_iff_of_pos_right hpos]
    linarith
  · have : 1 + (T₀.size : ℝ) / (T_t.size : ℝ) = ((T_t.size : ℝ) + T₀.size) / T_t.size := by
      field_simp
    rw [this, div_le_div_iff_of_pos_right hpos]
    exact hhiR

/-- `cutedDist` endows `UnorderedTree` with a genuine `MetricSpace` structure (`main.tex:202`). -/
noncomputable instance instMetricSpaceUnorderedTree : MetricSpace UnorderedTree :=
  @MetricSpace.ofDistTopology UnorderedTree ⊥
    (fun x y => (cutedDist x y : ℝ))
    (fun x => by simp)
    (fun x y => by simp [cutedDist_symm])
    (fun x y z => by exact_mod_cast cutedDist_triangle x y z)
    (fun s => by
      refine ⟨fun _ x hx => ?_, fun _ => trivial⟩
      refine ⟨1, zero_lt_one, fun y hy => ?_⟩
      have h0 : cutedDist x y = 0 := by
        have : (cutedDist x y : ℝ) < 1 := hy
        have : cutedDist x y < 1 := by exact_mod_cast this
        omega
      rwa [← cutedDist_eq_zero_iff.mp h0])
    (fun x y h => cutedDist_eq_zero_iff.mp (by exact_mod_cast h))

/-- The set of distance-1 neighbors `N(T) = {T' : δ(T, T') = 1}` (`main.tex:223`). -/
@[expose] def neighbors (x : UnorderedTree) : Set UnorderedTree :=
  {y | cutedDist x y = 1}

/-- The CUTED neighbor graph is locally finite (`main.tex:222`). -/
theorem finite_neighbors (x : UnorderedTree) : (neighbors x).Finite := by
  induction x using Quotient.ind with
  | _ T =>
    refine (Set.finite_range fun o : EditOp T => Quotient.mk OTree.isoSetoid o.apply).subset ?_
    intro y hy
    obtain ⟨S, o, hST, rfl⟩ := cutedDist_eq_one_iff.mp hy
    have hiso : S.Iso T := Quotient.exact hST
    obtain ⟨d⟩ := (OTree.iso_iff_nonempty_isoData S T).mp hiso
    exact ⟨d.mapEditOp o, Quotient.sound (OTree.iso_symm (d.iso_apply_mapEditOp o))⟩

/-- Every unordered tree has at least one neighbor. -/
theorem nonempty_neighbors (x : UnorderedTree) : (neighbors x).Nonempty := by
  induction x using Quotient.ind with
  | _ T =>
    exact ⟨Quotient.mk OTree.isoSetoid (EditOp.addLeaf (T := T) .root).apply,
      cutedDist_eq_one_iff.mpr ⟨T, .addLeaf .root, rfl, rfl⟩⟩

/-- The single-node tree has a unique neighbor, namely the 2-node tree (`main.tex:132`). -/
theorem neighbors_leaf_eq_singleton :
    neighbors UnorderedTree.leaf = {Quotient.mk OTree.isoSetoid twoNodeOTree} := by
  ext y
  simp only [neighbors, Set.mem_ofPred_eq, cutedDist_eq_one_iff]
  constructor
  · rintro ⟨T, o, hT, rfl⟩
    have hTl : T = OTree.leaf := OTree.Iso.eq_leaf_iff.mp (Quotient.exact hT)
    subst hTl
    cases o with
    | addLeaf u =>
      cases u with
      | root => rfl
      | child i _ => exact Fin.elim0 i
    | delLeaf k _ hne =>
      cases k with
      | root => exact absurd rfl hne
      | child i _ => exact Fin.elim0 i
    | addInternal u hnl =>
      cases u with
      | root => exact absurd rfl hnl
      | child i _ => exact Fin.elim0 i
    | delInternal k _ hu =>
      cases k with
      | root => exact False.elim hu
      | child i _ => exact Fin.elim0 i
  · rintro rfl
    exact ⟨OTree.leaf, .addLeaf .root, rfl, rfl⟩

end Papers.arxiv_2308_10861
