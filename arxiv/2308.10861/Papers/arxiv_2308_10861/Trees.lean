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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# Rooted and Unordered Trees (`arXiv:2308.10861`, Section 2.1)

Formalizes finite rooted trees, tree isomorphism, unordered rooted trees as the quotient by tree
isomorphism, and the four integer-valued tree characteristics from Section 2.1 (`ss:def:trees`,
`main.tex:148-171`) of Ben Naoum–Godin–Azaïs (`arXiv:2308.10861`):
size `#T`, height `H(T)`, outdegree `D(T)`, and Strahler number `S(T)`.

The canonical equivalence with finite rooted `SimpleGraph.IsTree`s modulo
`SimpleGraph.TreeRootedIso` (reusing `PaperLib.Combinatorics.SimpleGraph.RootedTree` and
`RootedTreeAut`) is established in `Papers.arxiv_2308_10861.TreeGraphBridge`.

## Main definitions

* `OTree`, `OTree.Pos`: finite rooted trees and typed vertex addresses.
* `OTree.size`, `OTree.height`, `OTree.outdegree`, `OTree.strahler`, `OTree.leafCount`: tree
  characteristics (`main.tex:156-171`).
* `OTree.subtree`, `OTree.IsChild`, `OTree.IsLeaf`, `OTree.IsProperAncestor`, `OTree.ancestors`,
  `OTree.parent`, `OTree.replaceAt`, `OTree.delChildAt`: vertex-level rooted-tree structure
  (`main.tex:151`).
* `OTree.Iso`, `OTree.IsoData`, `UnorderedTree`: tree isomorphism and the space of unordered
  rooted trees (`main.tex:153-154`).

## Main results

* `OTree.sum_vertexOutdegree_eq_size_sub_one`: `∑ v : T.Pos, T.vertexOutdegree v = T.size - 1`.
* `OTree.length_ancestors_le_height`: `#P⁺(v) ≤ H(T)`.
* `UnorderedTree.size`, `UnorderedTree.height`, `UnorderedTree.outdegree`,
  `UnorderedTree.strahler`: well-defined characteristics on the quotient space.
-/

public section

namespace Papers.arxiv_2308_10861

/-! ### 1. Inductive Rooted Trees and Tree Characteristics -/

/-- A concrete finite nonempty rooted tree with ordered child list. -/
inductive OTree : Type
  | node (children : List OTree) : OTree

namespace OTree

/-- The single-node (leaf) tree. -/
@[expose] def leaf : OTree := .node []

/-- The list of child subtrees of the root of `T`. -/
@[expose] def children : OTree → List OTree
  | .node cs => cs

@[simp] theorem children_node (cs : List OTree) : (OTree.node cs).children = cs := rfl

@[simp] theorem children_leaf : leaf.children = [] := rfl

/-- Structural equality decision for `OTree`. -/
def decEq : (T₁ T₂ : OTree) → Decidable (T₁ = T₂)
  | .node cs₁, .node cs₂ =>
    match decEqList cs₁ cs₂ with
    | isTrue h => isTrue (congrArg OTree.node h)
    | isFalse h => isFalse (fun heq => h (OTree.node.inj heq))
where
  decEqList : (l₁ l₂ : List OTree) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by simp)
    | _ :: _, [] => isFalse (by simp)
    | a :: as, b :: bs =>
      match decEq a b with
      | isFalse ha => isFalse (fun h => ha (List.cons.inj h).1)
      | isTrue ha =>
        match decEqList as bs with
        | isFalse has => isFalse (fun h => has (List.cons.inj h).2)
        | isTrue has => isTrue (by rw [ha, has])

instance : DecidableEq OTree := decEq

mutual
  /-- Bottom-up structural catamorphism on `OTree`. -/
  def fold {α : Type*} (f : List α → α) : OTree → α
    | .node cs => f (foldList f cs)

  /-- List auxiliary for `OTree.fold`. -/
  def foldList {α : Type*} (f : List α → α) : List OTree → List α
    | [] => []
    | c :: cs => fold f c :: foldList f cs
end

private theorem foldList_eq_map {α : Type*} (f : List α → α) (cs : List OTree) :
    foldList f cs = cs.map (fold f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [foldList, ih]

theorem fold_node {α : Type*} (f : List α → α) (cs : List OTree) :
    fold f (.node cs) = f (cs.map (fold f)) := by
  rw [fold, foldList_eq_map]

/-- Helper: maximum of a list of natural numbers (`0` on empty list). -/
@[expose] def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

@[simp] theorem listMax_nil : listMax [] = 0 := rfl

@[simp] theorem listMax_cons (x : ℕ) (xs : List ℕ) :
    listMax (x :: xs) = max x (listMax xs) := rfl

theorem le_listMax_of_mem {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_max_left _ _
    · exact (ih hx').trans (Nat.le_max_right _ _)

theorem listMax_le_iff {xs : List ℕ} {m : ℕ} : listMax xs ≤ m ↔ ∀ x ∈ xs, x ≤ m := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [listMax_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem exists_eq_listMax {xs : List ℕ} (hne : xs ≠ []) : ∃ x ∈ xs, x = listMax xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, by simp⟩
    | cons b bs =>
      obtain ⟨y, hy, hyeq⟩ := ih (List.cons_ne_nil b bs)
      by_cases h : a ≤ listMax (b :: bs)
      · refine ⟨y, List.mem_cons_of_mem a hy, ?_⟩
        rw [listMax_cons, max_eq_right h, hyeq]
      · refine ⟨a, List.mem_cons_self, ?_⟩
        rw [listMax_cons, max_eq_left (Nat.le_of_not_ge h)]

theorem listMax_eq_of_equiv {α β : Type*} (l₁ : List α) (l₂ : List β)
    (e : Fin l₁.length ≃ Fin l₂.length) (f : α → ℕ) (g : β → ℕ)
    (h : ∀ i, f l₁[i] = g l₂[e i]) :
    listMax (l₁.map f) = listMax (l₂.map g) := by
  apply le_antisymm
  · rw [listMax_le_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' : f l₁[i] = g l₂[e ⟨i, hi⟩] := h ⟨i, hi⟩
    rw [hi']
    exact le_listMax_of_mem (List.mem_map_of_mem (List.getElem_mem _))
  · rw [listMax_le_iff]
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hinv : f l₁[e.symm ⟨j, hj⟩] = g l₂[j] := by
      have := h (e.symm ⟨j, hj⟩)
      simpa using this
    rw [← hinv]
    exact le_listMax_of_mem (List.mem_map_of_mem (List.getElem_mem _))

/-- Number of vertices `#T` of a rooted tree `T` (`main.tex:158`). -/
def size : OTree → ℕ := fold fun xs => 1 + xs.sum

@[simp] theorem size_node (cs : List OTree) :
    (OTree.node cs).size = 1 + (cs.map size).sum :=
  fold_node _ cs

@[simp] theorem size_leaf : leaf.size = 1 := by
  simp [leaf]

theorem size_pos (T : OTree) : 0 < T.size := by
  cases T
  rw [size_node]
  omega

theorem one_le_size (T : OTree) : 1 ≤ T.size := T.size_pos

private theorem le_list_sum_of_mem {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · simp only [List.sum_cons]; have := ih hx'; omega

theorem size_child_lt {cs : List OTree} {c : OTree} (hc : c ∈ cs) :
    c.size < (OTree.node cs).size := by
  rw [size_node]
  have hle : c.size ≤ (cs.map size).sum := le_list_sum_of_mem (List.mem_map_of_mem hc)
  omega

theorem size_child_lt' {T : OTree} {c : OTree} (hc : c ∈ T.children) : c.size < T.size := by
  cases T with
  | node cs => exact size_child_lt hc

/-- Number of leaves `#L(T)` of a rooted tree `T`. -/
def leafCount : OTree → ℕ := fold fun xs => if xs = [] then 1 else xs.sum

@[simp] theorem leafCount_leaf : leaf.leafCount = 1 := by
  simp [leaf, leafCount, fold_node]

theorem leafCount_node_of_ne_nil {cs : List OTree} (hcs : cs ≠ []) :
    (OTree.node cs).leafCount = (cs.map leafCount).sum := by
  rw [leafCount, fold_node]
  simp [hcs]

theorem leafCount_pos (T : OTree) : 0 < T.leafCount := by
  match T with
  | .node [] => rw [← leaf, leafCount_leaf]; omega
  | .node (c :: cs) =>
    rw [leafCount_node_of_ne_nil (List.cons_ne_nil c cs), List.map_cons, List.sum_cons]
    have hlt : c.size < (OTree.node (c :: cs)).size := size_child_lt List.mem_cons_self
    have hc := leafCount_pos c
    omega
termination_by T.size

theorem leafCount_le_size (T : OTree) : T.leafCount ≤ T.size := by
  match T with
  | .node [] => rw [← leaf, leafCount_leaf, size_leaf]
  | .node (c :: cs) =>
    rw [leafCount_node_of_ne_nil (List.cons_ne_nil c cs), size_node]
    have hsum : ∀ l : List OTree, (∀ t ∈ l, t.size < (OTree.node (c :: cs)).size) →
        (l.map leafCount).sum ≤ (l.map size).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha : a.size < (OTree.node (c :: cs)).size := hl a List.mem_cons_self
        have ha' : a.size < 1 + (c.size + (cs.map size).sum) := by
          simpa [size_node] using ha
        exact Nat.add_le_add (leafCount_le_size a)
          (ih fun t ht => hl t (List.mem_cons_of_mem a ht))
    have hle := hsum (c :: cs) fun t ht => size_child_lt ht
    omega
termination_by T.size

theorem leafCount_lt_size_of_two_le {T : OTree} (h : 2 ≤ T.size) :
    T.leafCount < T.size := by
  match T with
  | .node [] => rw [← leaf, size_leaf] at h; omega
  | .node (c :: cs) =>
    rw [leafCount_node_of_ne_nil (List.cons_ne_nil c cs), size_node]
    have hsum : ∀ l : List OTree, (l.map leafCount).sum ≤ (l.map size).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (leafCount_le_size a) ih
    have hle := hsum (c :: cs)
    omega

/-- Height `H(T)` of a rooted tree: maximum edge length from root to a leaf (`main.tex:159`). -/
def height : OTree → ℕ := fold fun xs => if xs = [] then 0 else 1 + listMax xs

@[simp] theorem height_leaf : leaf.height = 0 := by
  simp [leaf, height, fold_node]

theorem height_node_of_ne_nil {cs : List OTree} (hcs : cs ≠ []) :
    (OTree.node cs).height = 1 + listMax (cs.map height) := by
  rw [height, fold_node]
  simp [hcs]

theorem height_eq_zero_iff (T : OTree) : T.height = 0 ↔ T = leaf := by
  cases T with
  | node cs =>
    cases cs with
    | nil => exact ⟨fun _ => rfl, fun _ => height_leaf⟩
    | cons c cs => simp [height_node_of_ne_nil (List.cons_ne_nil c cs), leaf]

theorem height_pos_of_two_le_size {T : OTree} (h : 2 ≤ T.size) : 0 < T.height := by
  by_contra h0
  have heq : T = leaf := (height_eq_zero_iff T).mp (by omega)
  subst heq
  simp at h

/-- Outdegree `D(T)` of a rooted tree: maximum number of children of any vertex
(`main.tex:160`). -/
def outdegree : OTree → ℕ := fold fun xs => max xs.length (listMax xs)

@[simp] theorem outdegree_node (cs : List OTree) :
    (OTree.node cs).outdegree = max cs.length (listMax (cs.map outdegree)) := by
  rw [outdegree, fold_node, List.length_map]

@[simp] theorem outdegree_leaf : leaf.outdegree = 0 := by
  simp [leaf]

theorem outdegree_eq_zero_iff (T : OTree) : T.outdegree = 0 ↔ T = leaf := by
  cases T with
  | node cs =>
    cases cs with
    | nil => simp [leaf]
    | cons c cs => simp [leaf]

theorem outdegree_pos_of_two_le_size {T : OTree} (h : 2 ≤ T.size) : 0 < T.outdegree := by
  by_contra h0
  have heq : T = leaf := (outdegree_eq_zero_iff T).mp (by omega)
  subst heq
  simp at h

/-- Strahler number `S(T)` of a rooted tree (`main.tex:161-170`): `1` on a leaf, otherwise
`m + 0` if a unique child attains the maximum `m` and `m + 1` if at least two children attain `m`.
-/
def strahler : OTree → ℕ :=
  fold fun xs =>
    if xs = [] then 1
    else
      let m := listMax xs
      if 2 ≤ xs.count m then m + 1 else m

@[simp] theorem strahler_leaf : leaf.strahler = 1 := by
  simp [leaf, strahler, fold_node]

theorem strahler_node_of_ne_nil {cs : List OTree} (hcs : cs ≠ []) :
    (OTree.node cs).strahler =
      let vals := cs.map strahler
      let m := listMax vals
      if 2 ≤ vals.count m then m + 1 else m := by
  rw [strahler, fold_node]
  simp [hcs]

theorem strahler_pos (T : OTree) : 0 < T.strahler := by
  match T with
  | .node [] => rw [← leaf, strahler_leaf]; omega
  | .node (c :: cs) =>
    rw [strahler_node_of_ne_nil (List.cons_ne_nil c cs)]
    dsimp only
    have hlt : c.size < (OTree.node (c :: cs)).size := size_child_lt List.mem_cons_self
    have hc : 0 < c.strahler := strahler_pos c
    have hm : c.strahler ≤ listMax ((c :: cs).map strahler) :=
      le_listMax_of_mem (List.mem_map_of_mem List.mem_cons_self)
    split_ifs <;> omega
termination_by T.size

/-! ### 2. Typed Vertex Positions, Subtrees, Ancestors, and Replacement -/

/-- A typed vertex address in a concrete rooted tree `T`. -/
inductive Pos : OTree → Type
  | root {T : OTree} : Pos T
  | child {T : OTree} (i : Fin T.children.length) (p : Pos T.children[i]) : Pos T

instance (T : OTree) : Nonempty (Pos T) := ⟨.root⟩

/-- Structural decidable equality on `Pos T`. -/
def posDecEq : {T : OTree} → (u v : Pos T) → Decidable (u = v)
  | _, .root, .root => isTrue rfl
  | _, .root, .child _ _ => isFalse (by intro h; cases h)
  | _, .child _ _, .root => isFalse (by intro h; cases h)
  | _, .child i p, .child j q =>
    if hij : i = j then
      by
        subst hij
        exact match posDecEq p q with
          | isTrue hpq => isTrue (by rw [hpq])
          | isFalse hpq => isFalse (fun h => hpq (by injection h))
    else
      isFalse (fun h => hij (by injection h))

instance (T : OTree) : DecidableEq (Pos T) := posDecEq

/-- Depth (edge distance from the root) of vertex `v` in `T`. -/
@[expose] def Pos.depth : {T : OTree} → Pos T → ℕ
  | _, .root => 0
  | _, .child _ p => p.depth + 1

@[simp] theorem Pos.depth_root (T : OTree) : (Pos.root (T := T)).depth = 0 := rfl

@[simp] theorem Pos.depth_child {T : OTree} (i : Fin T.children.length) (p : Pos T.children[i]) :
    (Pos.child i p).depth = p.depth + 1 := rfl

/-- The subtree `T[v]` rooted at vertex `v` (`main.tex:151`). -/
@[expose] def subtree : {T : OTree} → Pos T → OTree
  | T, .root => T
  | T, .child i p => T.children[i].subtree p

@[simp] theorem subtree_root (T : OTree) : T.subtree .root = T := rfl

@[simp] theorem subtree_child {T : OTree} (i : Fin T.children.length) (p : Pos T.children[i]) :
    T.subtree (.child i p) = T.children[i].subtree p := rfl

theorem depth_le_height : {T : OTree} → (v : Pos T) → v.depth ≤ T.height
  | _, .root => Nat.zero_le _
  | .node cs, .child i p => by
    have hne : cs ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)
    rw [height_node_of_ne_nil hne, Pos.depth_child]
    have ih : p.depth ≤ cs[i.1].height := depth_le_height p
    have hle : cs[i.1].height ≤ listMax (cs.map height) :=
      le_listMax_of_mem (List.mem_map_of_mem (List.getElem_mem i.2))
    omega

/-- Vertex `v` is a leaf of `T` (`v ∈ L(T)`, `main.tex:151`). -/
@[expose] def IsLeaf {T : OTree} (v : Pos T) : Prop :=
  (T.subtree v).children = []

instance {T : OTree} (v : Pos T) : Decidable (IsLeaf v) :=
  inferInstanceAs (Decidable ((T.subtree v).children = []))

/-- Outdegree `D(v) = #C(v)` of vertex `v` in `T`. -/
@[expose] def vertexOutdegree {T : OTree} (v : Pos T) : ℕ :=
  (T.subtree v).children.length

theorem vertexOutdegree_le_outdegree : {T : OTree} → (v : Pos T) →
    T.vertexOutdegree v ≤ T.outdegree
  | .node cs, .root => by simp [vertexOutdegree]
  | .node cs, .child i p => by
    have ih : (cs[i.1].subtree p).children.length ≤ cs[i.1].outdegree :=
      vertexOutdegree_le_outdegree p
    rw [outdegree_node]
    change (cs[i.1].subtree p).children.length ≤ max cs.length (listMax (cs.map outdegree))
    have hle : cs[i.1].outdegree ≤ listMax (cs.map outdegree) :=
      le_listMax_of_mem (List.mem_map_of_mem (List.getElem_mem i.2))
    omega

/-- Child relation `v ∈ C(u)` in `T` (`main.tex:151`). -/
inductive IsChild : {T : OTree} → Pos T → Pos T → Prop
  | rootChild {T : OTree} (i : Fin T.children.length) : IsChild .root (.child i .root)
  | step {T : OTree} (i : Fin T.children.length) {p q : Pos T.children[i]} :
      IsChild p q → IsChild (.child i p) (.child i q)

/-- Structural decision procedure for `IsChild`. -/
def isChildDec : {T : OTree} → (u v : Pos T) → Decidable (IsChild u v)
  | _, .root, .root => isFalse (by intro h; cases h)
  | _, .root, .child i .root => isTrue (.rootChild i)
  | _, .root, .child _ (.child _ _) => isFalse (by intro h; cases h)
  | _, .child _ _, .root => isFalse (by intro h; cases h)
  | _, .child i p, .child j q =>
    if hij : i = j then
      by
        subst hij
        exact match isChildDec p q with
          | isTrue h => isTrue (.step i h)
          | isFalse h => isFalse (fun h' => by cases h' with | step _ hs => exact h hs)
    else
      isFalse (fun h => by cases h; exact hij rfl)

instance {T : OTree} (u v : Pos T) : Decidable (IsChild u v) := isChildDec u v

/-- Parent `P(v)` of a non-root vertex `v` in `T` (`main.tex:151`). -/
@[expose] def parent : {T : OTree} → (v : Pos T) → v ≠ .root → Pos T
  | _, .root, h => absurd rfl h
  | _, .child _ .root, _ => .root
  | _, .child i (.child j q), _ => .child i (parent (.child j q) (by intro h; cases h))

theorem isChild_parent : {T : OTree} → (v : Pos T) → (hv : v ≠ .root) →
    IsChild (parent v hv) v
  | _, .root, h => absurd rfl h
  | _, .child i .root, _ => .rootChild i
  | _, .child i (.child j q), _ => .step i (isChild_parent (.child j q) (by intro h; cases h))

theorem isChild_ne_root : {T : OTree} → {u v : Pos T} → IsChild u v → v ≠ .root
  | _, _, _, .rootChild _ => by intro h; cases h
  | _, _, _, .step _ _ => by intro h; cases h

theorem parent_eq_of_isChild : {T : OTree} → {u v : Pos T} → (h : IsChild u v) →
    (hv : v ≠ .root) → parent v hv = u
  | _, _, _, .rootChild _, _ => rfl
  | _, _, _, .step i hsub, _ => by
    have hne := isChild_ne_root hsub
    cases hsub with
    | rootChild j => rfl
    | step j hsub' =>
      simp only [parent]
      congr 1
      exact parent_eq_of_isChild (.step j hsub') (by intro h; cases h)

theorem depth_eq_of_isChild : {T : OTree} → {u v : Pos T} → IsChild u v → v.depth = u.depth + 1
  | _, _, _, .rootChild _ => rfl
  | _, _, _, .step _ hsub => by simp [Pos.depth_child, depth_eq_of_isChild hsub]

/-- Proper ancestor relation `u ∈ P⁺(v)` (`main.tex:151`). -/
inductive IsProperAncestor : {T : OTree} → Pos T → Pos T → Prop
  | rootDesc {T : OTree} (i : Fin T.children.length) (p : Pos T.children[i]) :
      IsProperAncestor .root (.child i p)
  | step {T : OTree} (i : Fin T.children.length) {p q : Pos T.children[i]} :
      IsProperAncestor p q → IsProperAncestor (.child i p) (.child i q)

/-- Reflexive ancestor relation `u = v ∨ u ∈ P⁺(v)`. -/
@[expose] def IsAncestor {T : OTree} (u v : Pos T) : Prop :=
  u = v ∨ IsProperAncestor u v

/-- Exact list of proper ancestors `P⁺(v)` ordered from root downward (`main.tex:151`). -/
@[expose] def ancestors : {T : OTree} → Pos T → List (Pos T)
  | _, .root => []
  | _, .child i p => .root :: (ancestors p).map (Pos.child i)

theorem mem_ancestors_iff : {T : OTree} → {v u : Pos T} →
    u ∈ ancestors v ↔ IsProperAncestor u v
  | _, .root, u => by
    simp only [ancestors, List.not_mem_nil, false_iff]
    intro h; cases h
  | _, .child j q, .root => by
    simp only [ancestors, List.mem_cons, true_or, true_iff]
    exact .rootDesc j q
  | _, .child j q, .child i p => by
    simp only [ancestors, List.mem_cons, List.mem_map]
    constructor
    · rintro (h | ⟨r, hr, hchild⟩)
      · cases h
      · have hji : j = i := by injection hchild
        subst hji
        have hrp : r = p := by injection hchild
        subst hrp
        exact .step j (mem_ancestors_iff.mp hr)
    · intro h
      cases h with
      | step _ hsub => exact Or.inr ⟨p, mem_ancestors_iff.mpr hsub, rfl⟩

theorem length_ancestors : {T : OTree} → (v : Pos T) → (ancestors v).length = v.depth
  | _, .root => rfl
  | _, .child _ p => by simp [ancestors, length_ancestors p]

theorem length_ancestors_le_height {T : OTree} (v : Pos T) :
    (ancestors v).length ≤ T.height := by
  rw [length_ancestors]
  exact depth_le_height v

theorem nodup_ancestors : {T : OTree} → (v : Pos T) → (ancestors v).Nodup
  | _, .root => List.nodup_nil
  | _, .child i p => by
    simp only [ancestors, List.nodup_cons, List.mem_map]
    refine ⟨?_, (nodup_ancestors p).map fun _ _ h => by injection h⟩
    rintro ⟨_, _, h⟩; cases h

/-- `v` is the unique child of its parent (`#C(P(v)) = 1`, `main.tex:180`). -/
@[expose] def IsUniqueChild : {T : OTree} → Pos T → Prop
  | _, .root => False
  | T, .child _ .root => T.children.length = 1
  | T, .child i (.child j q) => IsUniqueChild (T := T.children[i]) (.child j q)

/-- Structural decision procedure for `IsUniqueChild`. -/
def isUniqueChildDec : {T : OTree} → (v : Pos T) → Decidable (IsUniqueChild v)
  | _, .root => isFalse (by simp [IsUniqueChild])
  | T, .child _ .root => inferInstanceAs (Decidable (T.children.length = 1))
  | T, .child i (.child j q) => isUniqueChildDec (T := T.children[i]) (.child j q)

instance {T : OTree} (v : Pos T) : Decidable (IsUniqueChild v) := isUniqueChildDec v

theorem isUniqueChild_ne_root : {T : OTree} → {v : Pos T} → IsUniqueChild v → v ≠ .root
  | _, .root, h => False.elim h
  | _, .child _ _, _ => by intro h; cases h

/-- Complete duplicate-free enumeration of all vertices of `T`. -/
def posList (T : OTree) : List (Pos T) :=
  .root :: (List.finRange T.children.length).flatMap fun (i : Fin T.children.length) =>
    have : T.children[i].size < T.size := size_child_lt' (List.getElem_mem i.2)
    (posList T.children[i]).map (Pos.child i)
termination_by T.size

theorem posList_eq (T : OTree) :
    posList T =
      .root :: (List.finRange T.children.length).flatMap fun i =>
        (posList T.children[i]).map (Pos.child i) := by
  conv_lhs => unfold posList

theorem mem_posList : {T : OTree} → (v : Pos T) → v ∈ posList T
  | T, .root => by rw [posList_eq]; exact List.mem_cons_self
  | T, .child i p => by
    rw [posList_eq]
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨i, List.mem_finRange i, p, mem_posList p, rfl⟩

theorem nodup_posList (T : OTree) : (posList T).Nodup := by
  rw [posList_eq, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_map]
    rintro ⟨_, _, _, _, h⟩
    cases h
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · have : T.children[i].size < T.size := size_child_lt' (List.getElem_mem i.2)
      exact (nodup_posList T.children[i]).map fun _ _ h => by injection h
    · refine (List.nodup_finRange T.children.length).imp fun {i j} hij => ?_
      change List.Disjoint _ _
      rw [List.disjoint_iff_ne]
      rintro _ ha _ hb heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact hij (by injection heq)
termination_by T.size

private theorem sum_finRange_eq_sum_map {α : Type*} (l : List α) (f : α → ℕ) :
    ((List.finRange l.length).map fun i => f l[i]).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def]
    exact congrArg (f a + ·) ih

private theorem sum_finRange_eq_finset_sum (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  change _ = (Finset.mk (List.finRange n : Multiset (Fin n)) (List.nodup_finRange n)).sum f
  simp [Finset.sum]

private theorem sum_flatMap_eq {α : Type*} (l : List α) (g : α → List ℕ) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem length_posList (T : OTree) : (posList T).length = T.size := by
  rw [posList_eq, List.length_cons, List.length_flatMap]
  have hmap : ((List.finRange T.children.length).map fun i =>
      ((posList T.children[i]).map (Pos.child i)).length) =
      (List.finRange T.children.length).map fun i => T.children[i].size := by
    congr 1; funext i
    have : T.children[i].size < T.size := size_child_lt' (List.getElem_mem i.2)
    rw [List.length_map, length_posList T.children[i]]
  rw [hmap, sum_finRange_eq_sum_map]
  cases T with
  | node cs => simp [size_node]; omega
termination_by T.size

instance instFintypePos (T : OTree) : Fintype (Pos T) where
  elems := ⟨posList T, nodup_posList T⟩
  complete := mem_posList

theorem card_pos_eq_size (T : OTree) : Fintype.card (Pos T) = T.size := by
  change (posList T).length = T.size
  exact length_posList T

private theorem length_add_sum_size_sub_one (cs : List OTree) :
    cs.length + (cs.map fun c => c.size - 1).sum = (cs.map size).sum := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hpos := c.size_pos
    omega

private theorem sum_posList_vertexOutdegree (S : OTree) :
    ((posList S).map S.vertexOutdegree).sum = S.size - 1 := by
  rw [posList_eq, List.map_cons, List.sum_cons, List.map_flatMap, sum_flatMap_eq]
  have hroot : S.vertexOutdegree .root = S.children.length := rfl
  rw [hroot]
  have hsub : ((List.finRange S.children.length).map fun i =>
      (((posList S.children[i]).map (Pos.child i)).map S.vertexOutdegree).sum) =
      (List.finRange S.children.length).map fun i => S.children[i].size - 1 := by
    congr 1; funext i
    rw [List.map_map]
    have hcomp : (S.vertexOutdegree ∘ Pos.child i) = S.children[i].vertexOutdegree := by
      funext p; rfl
    rw [hcomp]
    have : S.children[i].size < S.size := size_child_lt' (List.getElem_mem i.2)
    exact sum_posList_vertexOutdegree S.children[i]
  rw [hsub, sum_finRange_eq_sum_map S.children (fun c => c.size - 1)]
  cases S with
  | node cs =>
    simp only [children_node, size_node]
    have hcs := length_add_sum_size_sub_one cs
    omega
termination_by S.size

/-- The sum of vertex outdegrees across all vertices of `T` equals `#T - 1` (`main.tex:547`). -/
theorem sum_vertexOutdegree_eq_size_sub_one (T : OTree) :
    ∑ v : Pos T, T.vertexOutdegree v = T.size - 1 := by
  have hfin : (∑ v : Pos T, T.vertexOutdegree v) = ((posList T).map T.vertexOutdegree).sum := by
    change (Finset.mk (posList T : Multiset (Pos T)) (nodup_posList T)).sum T.vertexOutdegree = _
    simp [Finset.sum]
  rw [hfin, sum_posList_vertexOutdegree T]

/-- Replace the subtree at vertex `v` of `T` with `S`. -/
@[expose] def replaceAt : (T : OTree) → Pos T → OTree → OTree
  | _, .root, S => S
  | T, .child i p, S => .node (T.children.set i (T.children[i].replaceAt p S))

theorem size_replaceAt : (T : OTree) → (v : Pos T) → (S : OTree) →
    (T.replaceAt v S).size + (T.subtree v).size = T.size + S.size
  | T, .root, S => by simp [replaceAt, Nat.add_comm]
  | .node cs, .child i p, S => by
    simp only [replaceAt, subtree_child, children_node, size_node]
    have ih := size_replaceAt cs[i] p S
    have hset : ∀ (l : List OTree) (k : ℕ) (hk : k < l.length) (x : OTree),
        ((l.set k x).map size).sum + l[k].size = (l.map size).sum + x.size := by
      intro l k hk x
      induction l generalizing k with
      | nil => simp at hk
      | cons a as ih' =>
        cases k with
        | zero => simp; omega
        | succ k' =>
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          have := ih' k' (by simpa using hk)
          omega
    have hs := hset cs i.1 i.2 (cs[i].replaceAt p S)
    have hsz : cs[i.1].size = cs[i].size := rfl
    omega

/-- Delete the child subtree at a non-root position `k` of `T`. -/
@[expose] def delChildAt : (T : OTree) → (k : Pos T) → k ≠ .root → OTree
  | _, .root, h => absurd rfl h
  | T, .child i .root, _ => .node (T.children.eraseIdx i)
  | T, .child i (.child j q), _ =>
    .node (T.children.set i (delChildAt T.children[i] (.child j q) (by intro h; cases h)))

theorem size_delChildAt : (T : OTree) → (k : Pos T) → (hk : k ≠ .root) →
    (T.delChildAt k hk).size + (T.subtree k).size = T.size
  | _, .root, h => absurd rfl h
  | .node cs, .child i .root, _ => by
    change (OTree.node (cs.eraseIdx i.1)).size + cs[i.1].size = (OTree.node cs).size
    simp only [size_node]
    have herase : ∀ (l : List OTree) (m : ℕ) (hm : m < l.length),
        ((l.eraseIdx m).map size).sum + l[m].size = (l.map size).sum := by
      intro l m hm
      induction l generalizing m with
      | nil => simp at hm
      | cons a as ih =>
        cases m with
        | zero => simp; omega
        | succ m' =>
          simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          have := ih m' (by simpa using hm)
          omega
    have he := herase cs i.1 i.2
    omega
  | .node cs, .child i (.child j q), _ => by
    change (OTree.node (cs.set i.1 (cs[i.1].delChildAt (.child j q) (by intro h; cases h)))).size +
        (cs[i.1].subtree (.child j q)).size = (OTree.node cs).size
    simp only [size_node]
    have ih := size_delChildAt cs[i.1] (.child j q) (by intro h; cases h)
    have hset : ∀ (l : List OTree) (m : ℕ) (hm : m < l.length) (x : OTree),
        ((l.set m x).map size).sum + l[m].size = (l.map size).sum + x.size := by
      intro l m hm x
      induction l generalizing m with
      | nil => simp at hm
      | cons a as ih' =>
        cases m with
        | zero => simp; omega
        | succ m' =>
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          have := ih' m' (by simpa using hm)
          omega
    have hs := hset cs i.1 i.2 (cs[i.1].delChildAt (.child j q) (by intro h; cases h))
    omega

/-! ### 3. Tree Isomorphism and Unordered Trees (`main.tex:153-154`) -/

/-- Data-carrying structural rooted-tree isomorphism between two concrete ordered trees. -/
inductive IsoData : OTree → OTree → Type
  | node {cs₁ cs₂ : List OTree} (e : Fin cs₁.length ≃ Fin cs₂.length)
      (h : ∀ i, IsoData cs₁[i] cs₂[e i]) : IsoData (.node cs₁) (.node cs₂)

/-- Structural rooted-tree isomorphism proposition between two concrete ordered trees. -/
inductive Iso : OTree → OTree → Prop
  | node {cs₁ cs₂ : List OTree} (e : Fin cs₁.length ≃ Fin cs₂.length)
      (h : ∀ i, Iso cs₁[i] cs₂[e i]) : Iso (.node cs₁) (.node cs₂)

theorem iso_iff_nonempty_isoData (T₁ T₂ : OTree) :
    Iso T₁ T₂ ↔ Nonempty (IsoData T₁ T₂) := by
  constructor
  · intro h
    induction h with
    | node e _ ih => exact ⟨.node e fun i => Classical.choice (ih i)⟩
  · rintro ⟨d⟩
    induction d with
    | node e _ ih => exact .node e ih

theorem iso_refl (T : OTree) : Iso T T := by
  match T with
  | .node cs =>
    refine .node (Equiv.refl _) fun i => ?_
    have : cs[i.1].size < 1 + (cs.map size).sum := by
      simpa [size_node] using size_child_lt (List.getElem_mem i.2)
    exact iso_refl cs[i]
termination_by T.size

theorem iso_symm : ∀ {T₁ T₂ : OTree}, Iso T₁ T₂ → Iso T₂ T₁
  | _, _, .node e h => .node e.symm fun j => by
    have := iso_symm (h (e.symm j))
    simpa using this

theorem iso_trans : ∀ {T₁ T₂ T₃ : OTree}, Iso T₁ T₂ → Iso T₂ T₃ → Iso T₁ T₃
  | _, _, _, .node e₁ h₁, .node e₂ h₂ => .node (e₁.trans e₂) fun i => iso_trans (h₁ i) (h₂ (e₁ i))

/-- Equivalence relation of rooted-tree isomorphism on `OTree`. -/
@[expose] def isoSetoid : Setoid OTree where
  r := Iso
  iseqv := ⟨iso_refl, iso_symm, iso_trans⟩

theorem Iso.size_eq : ∀ {T₁ T₂ : OTree}, Iso T₁ T₂ → T₁.size = T₂.size
  | .node cs₁, .node cs₂, .node e h => by
    simp only [size_node]
    congr 1
    rw [← sum_finRange_eq_sum_map cs₁ size, ← sum_finRange_eq_sum_map cs₂ size,
      sum_finRange_eq_finset_sum, sum_finRange_eq_finset_sum]
    exact Fintype.sum_equiv e _ _ fun i => (h i).size_eq

private theorem eq_nil_of_equiv_nil {cs₁ cs₂ : List OTree}
    (e : Fin cs₁.length ≃ Fin cs₂.length) (h1 : cs₁ = []) : cs₂ = [] := by
  subst h1
  have hc := Fintype.card_congr e
  simp only [List.length_nil, Fintype.card_fin] at hc
  exact List.eq_nil_of_length_eq_zero hc.symm

theorem Iso.leafCount_eq : ∀ {T₁ T₂ : OTree}, Iso T₁ T₂ → T₁.leafCount = T₂.leafCount
  | .node cs₁, .node cs₂, .node e h => by
    by_cases h1 : cs₁ = []
    · have h2 := eq_nil_of_equiv_nil e h1
      subst h1; subst h2; rfl
    · have h2 : cs₂ ≠ [] := fun hnil => h1 (eq_nil_of_equiv_nil e.symm hnil)
      rw [leafCount_node_of_ne_nil h1, leafCount_node_of_ne_nil h2]
      rw [← sum_finRange_eq_sum_map cs₁ leafCount, ← sum_finRange_eq_sum_map cs₂ leafCount,
        sum_finRange_eq_finset_sum, sum_finRange_eq_finset_sum]
      exact Fintype.sum_equiv e _ _ fun i => (h i).leafCount_eq

theorem Iso.height_eq : ∀ {T₁ T₂ : OTree}, Iso T₁ T₂ → T₁.height = T₂.height
  | .node cs₁, .node cs₂, .node e h => by
    by_cases h1 : cs₁ = []
    · have h2 := eq_nil_of_equiv_nil e h1
      subst h1; subst h2; rfl
    · have h2 : cs₂ ≠ [] := fun hnil => h1 (eq_nil_of_equiv_nil e.symm hnil)
      rw [height_node_of_ne_nil h1, height_node_of_ne_nil h2]
      congr 1
      exact listMax_eq_of_equiv cs₁ cs₂ e height height fun i => (h i).height_eq

theorem Iso.outdegree_eq : ∀ {T₁ T₂ : OTree}, Iso T₁ T₂ → T₁.outdegree = T₂.outdegree
  | .node cs₁, .node cs₂, .node e h => by
    simp only [outdegree_node]
    have hlen : cs₁.length = cs₂.length := by simpa using Fintype.card_congr e
    rw [hlen, listMax_eq_of_equiv cs₁ cs₂ e outdegree outdegree fun i => (h i).outdegree_eq]

private theorem count_map_eq_sum_fin {γ : Type*} (l : List γ) (fn : γ → ℕ) (m : ℕ) :
    (l.map fn).count m = ∑ i : Fin l.length, if fn l[i] = m then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.count_cons, ih]
    have hsum : (∑ i : Fin (as.length + 1), if fn (a :: as)[i.1] = m then 1 else 0) =
        (if fn a = m then 1 else 0) + ∑ i : Fin as.length, if fn as[i.1] = m then 1 else 0 := by
      rw [Fin.sum_univ_succ]
      rfl
    change (∑ i : Fin as.length, if fn as[i.1] = m then 1 else 0) +
        (if (fn a == m) = true then 1 else 0) =
        ∑ i : Fin (as.length + 1), if fn (a :: as)[i.1] = m then 1 else 0
    rw [hsum]
    simp only [beq_iff_eq]
    split_ifs <;> omega

private theorem count_map_eq_of_equiv {α β : Type*} (l₁ : List α) (l₂ : List β)
    (e : Fin l₁.length ≃ Fin l₂.length) (f : α → ℕ) (g : β → ℕ)
    (h : ∀ i, f l₁[i] = g l₂[e i]) (m : ℕ) :
    (l₁.map f).count m = (l₂.map g).count m := by
  rw [count_map_eq_sum_fin l₁ f m, count_map_eq_sum_fin l₂ g m]
  exact Fintype.sum_equiv e _ _ fun i => by rw [h i]

theorem Iso.strahler_eq : ∀ {T₁ T₂ : OTree}, Iso T₁ T₂ → T₁.strahler = T₂.strahler
  | .node cs₁, .node cs₂, .node e h => by
    by_cases h1 : cs₁ = []
    · have h2 := eq_nil_of_equiv_nil e h1
      subst h1; subst h2; rfl
    · have h2 : cs₂ ≠ [] := fun hnil => h1 (eq_nil_of_equiv_nil e.symm hnil)
      rw [strahler_node_of_ne_nil h1, strahler_node_of_ne_nil h2]
      dsimp only
      have hmax := listMax_eq_of_equiv cs₁ cs₂ e strahler strahler fun i => (h i).strahler_eq
      have hcnt := count_map_eq_of_equiv cs₁ cs₂ e strahler strahler
        (fun i => (h i).strahler_eq) (listMax (cs₁.map strahler))
      rw [hmax] at hcnt ⊢
      rw [hcnt]

theorem Iso.eq_leaf_iff {T : OTree} : Iso T leaf ↔ T = leaf := by
  constructor
  · intro h
    cases T with
    | node cs =>
      cases h with
      | node e _ =>
        have hnil := eq_nil_of_equiv_nil e.symm rfl
        rw [hnil]; rfl
  · rintro rfl; exact iso_refl _

/-- Permuting children produces an isomorphic tree. -/
theorem iso_of_perm {cs₁ cs₂ : List OTree} (h : cs₁.Perm cs₂) :
    Iso (.node cs₁) (.node cs₂) := by
  induction h with
  | nil => exact iso_refl _
  | @cons x l₁ l₂ _ ih =>
    cases ih with
    | node e he =>
      let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
        { toFun := fun i => Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun j => (e j).succ) i
          invFun := fun i => Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun j => (e.symm j).succ) i
          left_inv := fun i => Fin.cases rfl (fun j => by simp) i
          right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
      refine .node e' fun i => ?_
      refine Fin.cases (iso_refl x) (fun j => he j) i
  | swap x y l =>
    let sw : (n : ℕ) → Fin (n + 2) ≃ Fin (n + 2) := fun n =>
      { toFun := fun i =>
          if i.1 = 0 then ⟨1, by omega⟩
          else if i.1 = 1 then ⟨0, by omega⟩
          else i
        invFun := fun i =>
          if i.1 = 0 then ⟨1, by omega⟩
          else if i.1 = 1 then ⟨0, by omega⟩
          else i
        left_inv := fun i => by
          rcases i with ⟨k, hk⟩
          match k with
          | 0 => rfl
          | 1 => rfl
          | m + 2 => ext; simp
        right_inv := fun i => by
          rcases i with ⟨k, hk⟩
          match k with
          | 0 => rfl
          | 1 => rfl
          | m + 2 => ext; simp }
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length := sw l.length
    refine .node e fun i => ?_
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => exact iso_refl y
    | 1 => exact iso_refl x
    | m + 2 =>
      have hm : m < l.length := by simp at hk; omega
      change Iso (y :: x :: l)[m + 2] (x :: y :: l)[m + 2]
      exact iso_refl l[m]
  | trans _ _ ih₁ ih₂ => exact iso_trans ih₁ ih₂

end OTree

/-- The space of unordered rooted trees: quotient of finite rooted trees by tree isomorphism
(`main.tex:153-154`). -/
@[expose] def UnorderedTree : Type := Quotient OTree.isoSetoid

namespace UnorderedTree

/-- The single-node unordered tree. -/
@[expose] def leaf : UnorderedTree := Quotient.mk OTree.isoSetoid OTree.leaf

/-- Size `#T` of an unordered tree (`main.tex:158`). -/
def size : UnorderedTree → ℕ :=
  Quotient.lift OTree.size fun _ _ h => h.size_eq

@[simp] theorem size_mk (T : OTree) : size (Quotient.mk OTree.isoSetoid T) = T.size := by rfl

@[simp] theorem size_leaf : size leaf = 1 := by
  change OTree.leaf.size = 1
  exact OTree.size_leaf

theorem size_pos (T : UnorderedTree) : 0 < T.size := by
  induction T using Quotient.ind with
  | _ t => exact t.size_pos

theorem one_le_size (T : UnorderedTree) : 1 ≤ T.size := T.size_pos

/-- Number of leaves `#L(T)` of an unordered tree. -/
def leafCount : UnorderedTree → ℕ :=
  Quotient.lift OTree.leafCount fun _ _ h => h.leafCount_eq

@[simp] theorem leafCount_mk (T : OTree) :
    leafCount (Quotient.mk OTree.isoSetoid T) = T.leafCount := by rfl

/-- Height `H(T)` of an unordered tree (`main.tex:159`). -/
def height : UnorderedTree → ℕ :=
  Quotient.lift OTree.height fun _ _ h => h.height_eq

@[simp] theorem height_mk (T : OTree) : height (Quotient.mk OTree.isoSetoid T) = T.height := by rfl

/-- Outdegree `D(T)` of an unordered tree (`main.tex:160`). -/
def outdegree : UnorderedTree → ℕ :=
  Quotient.lift OTree.outdegree fun _ _ h => h.outdegree_eq

@[simp] theorem outdegree_mk (T : OTree) :
    outdegree (Quotient.mk OTree.isoSetoid T) = T.outdegree := by rfl

/-- Strahler number `S(T)` of an unordered tree (`main.tex:161-170`). -/
def strahler : UnorderedTree → ℕ :=
  Quotient.lift OTree.strahler fun _ _ h => h.strahler_eq

@[simp] theorem strahler_mk (T : OTree) :
    strahler (Quotient.mk OTree.isoSetoid T) = T.strahler := by rfl

theorem size_eq_one_iff (T : UnorderedTree) : T.size = 1 ↔ T = leaf := by
  induction T using Quotient.ind with
  | _ t =>
    change t.size = 1 ↔ Quotient.mk OTree.isoSetoid t = Quotient.mk OTree.isoSetoid OTree.leaf
    rw [Quotient.eq]
    change t.size = 1 ↔ t.Iso OTree.leaf
    rw [OTree.Iso.eq_leaf_iff]
    cases t with
    | node cs =>
      cases cs with
      | nil => simp [OTree.leaf]
      | cons c rest =>
        have hc := c.size_pos
        simp [OTree.leaf]
        omega

end UnorderedTree

/-! ### 4. Concrete Ground Witnesses -/

/-- The single-node tree `leaf` equals `.node []`. -/
theorem OTree.leaf_eq_node_nil : OTree.leaf = .node [] := rfl

/-- Characterization of `IsLeaf v` in terms of `subtree`. -/
theorem OTree.isLeaf_iff_children_eq_nil {T : OTree} (v : OTree.Pos T) :
    OTree.IsLeaf v ↔ (T.subtree v).children = [] := Iff.rfl

/-- Characterization of `IsUniqueChild` at depth 1. -/
theorem OTree.isUniqueChild_child_root_iff {cs : List OTree}
    (i : Fin (OTree.node cs).children.length) :
    OTree.IsUniqueChild (OTree.Pos.child (T := .node cs) i .root) ↔ cs.length = 1 := Iff.rfl

/-- The unique 2-node tree (root with one leaf child). -/
@[expose] def twoNodeOTree : OTree := .node [.leaf]

theorem twoNodeOTree_size : twoNodeOTree.size = 2 := by simp [twoNodeOTree]

theorem twoNodeOTree_children : twoNodeOTree.children = [.leaf] := rfl

theorem not_isLeaf_twoNodeOTree_root : ¬ OTree.IsLeaf (OTree.Pos.root (T := twoNodeOTree)) := by
  simp [OTree.IsLeaf, twoNodeOTree]

/-- The 3-node star tree (root with two leaf children). -/
@[expose] def star3OTree : OTree := .node [.leaf, .leaf]

theorem star3OTree_size : star3OTree.size = 3 := by simp [star3OTree]

theorem star3OTree_leafCount : star3OTree.leafCount = 2 := by
  simp [star3OTree, OTree.leafCount_node_of_ne_nil]

theorem star3OTree_children : star3OTree.children = [.leaf, .leaf] := rfl

theorem star3OTree_children_length : star3OTree.children.length = 2 := rfl

theorem not_isLeaf_star3OTree_root : ¬ OTree.IsLeaf (OTree.Pos.root (T := star3OTree)) := by
  simp [OTree.IsLeaf, star3OTree]

/-- The 3-node path tree (root with one child which has one leaf child). -/
@[expose] def path3OTree : OTree := .node [twoNodeOTree]

/-- Non-trivial tree witness verifying size, height, outdegree, and Strahler number on `star3OTree`
and `path3OTree`. -/
theorem witness_tree_characteristics :
    star3OTree.size = 3 ∧ star3OTree.height = 1 ∧ star3OTree.outdegree = 2 ∧
      star3OTree.strahler = 2 ∧
    path3OTree.size = 3 ∧ path3OTree.height = 2 ∧ path3OTree.outdegree = 1 ∧
      path3OTree.strahler = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [star3OTree]
  · simp [star3OTree, OTree.height_node_of_ne_nil]
  · simp [star3OTree]
  · simp [star3OTree, OTree.strahler_node_of_ne_nil]
  · simp [path3OTree, twoNodeOTree]
  · simp [path3OTree, twoNodeOTree, OTree.height_node_of_ne_nil]
  · simp [path3OTree, twoNodeOTree]
  · simp [path3OTree, twoNodeOTree, OTree.strahler_node_of_ne_nil]

end Papers.arxiv_2308_10861
