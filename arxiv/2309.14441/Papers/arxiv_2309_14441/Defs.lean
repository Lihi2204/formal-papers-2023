module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, "Revisiting Tree
   Isomorphism: An Algorithmic Bric-à-Brac", arXiv:2309.14441, https://arxiv.org/abs/2309.14441.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Log
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Rooted Tree Isomorphism and Tree Invariants

This module establishes the foundational definitions and structural lemmas for Florian Ingels,
*"Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac"* (`arXiv:2309.14441`, Section 1.2 and
Section 3.2), built directly on the canonical rooted-tree carriers of
`PaperLib.Combinatorics.SimpleGraph.RootedTree` and
`PaperLib.Combinatorics.SimpleGraph.RootedTreeAut`.

## Main definitions

- `Papers.arxiv_2309_14441.RootedTreeIsoDef`: Definition 1 (`main.tex:148-150`), a vertex
  bijection preserving roots and the parent-child relation.
- `Papers.arxiv_2309_14441.IsRootedTreeIso`: rooted tree isomorphism relation (`T₁ ≃ T₂`),
  bridged to `SimpleGraph.TreeRootedIso`.
- `Papers.arxiv_2309_14441.nodeDeg`, `Papers.arxiv_2309_14441.treeDeg`,
  `Papers.arxiv_2309_14441.nodeDepth`, `Papers.arxiv_2309_14441.treeDepth`,
  `Papers.arxiv_2309_14441.nodeLevel`, `Papers.arxiv_2309_14441.levelSet`: degree, depth,
  level, and level-slice sets (`T^d`) of a finite rooted tree (`main.tex:142-146`).
- `Papers.arxiv_2309_14441.FinTreeClass`, `Papers.arxiv_2309_14441.toFinTreeClass`,
  `Papers.arxiv_2309_14441.subtreeClass`, `Papers.arxiv_2309_14441.levelClasses`,
  `Papers.arxiv_2309_14441.treeWidth`: universe-independent quotient of finite rooted-tree
  isomorphism classes and the tree width `W(T)` (`main.tex:478`).
- `Papers.arxiv_2309_14441.logPos`, `Papers.arxiv_2309_14441.bitLen`: guarded positive
  logarithm and binary bit-length used in complexity bounds.
- Concrete benchmark trees `Papers.arxiv_2309_14441.singleNodeTree`,
  `Papers.arxiv_2309_14441.starRootedGraph`, `Papers.arxiv_2309_14441.fig1Left`, and
  `Papers.arxiv_2309_14441.fig1Right` (Figure 1, `main.tex:162-215`).

## Main results

- `Papers.arxiv_2309_14441.rootedTreeIsoDefEquiv`: equivalence between Definition 1 and
  `SimpleGraph.TreeRootedIso`.
- `Papers.arxiv_2309_14441.sum_nodeDeg_levelSet_succ`: `∑ u ∈ T^{d+1}, deg(u) = #T^d`.
- `Papers.arxiv_2309_14441.isRootedTreeIso_iff_children_multiset`: two finite rooted trees are
  isomorphic iff their multisets of child-subtree isomorphism classes coincide.
- `Papers.arxiv_2309_14441.fig1_isRootedTreeIso`: the two 10-vertex trees of Figure 1 are
  isomorphic.
-/

public section

namespace Papers.arxiv_2309_14441

open SimpleGraph

/-! ### 1. Definition 1: Rooted Tree Isomorphism (`main.tex:148-158`) -/

section RootedTreeIso

/-- Definition 1 (`main.tex:148-150`): a rooted tree isomorphism between `(T₁, o₁)` and
`(T₂, o₂)` is a bijection `φ : V₁ ≃ V₂` mapping `o₁ ↦ o₂` and preserving the child relation
`v ∈ C(u) ↔ φ(v) ∈ C(φ(u))`. -/
@[ext]
structure RootedTreeIsoDef {V W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree) (o₂ : W) where
  /-- Underlying vertex bijection `φ : V ≃ W`. -/
  toEquiv : V ≃ W
  /-- The roots are mapped to each other. -/
  map_root : toEquiv o₁ = o₂
  /-- Bi-implication preserving children. -/
  map_isChild_iff : ∀ u v : V, hT₁.IsChild o₁ u v ↔ hT₂.IsChild o₂ (toEquiv u) (toEquiv v)

/-- Canonical equivalence between the paper's Definition 1 (`RootedTreeIsoDef`) and
`SimpleGraph.TreeRootedIso`. -/
def rootedTreeIsoDefEquiv {V W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree) (o₂ : W) :
    RootedTreeIsoDef hT₁ o₁ hT₂ o₂ ≃ TreeRootedIso hT₁ o₁ hT₂ o₂ where
  toFun φ :=
    { toIso :=
        { toEquiv := φ.toEquiv
          map_rel_iff' := fun {a b} ↦ by
            rw [hT₁.adj_iff_isChild_or_isChild (o := o₁),
              hT₂.adj_iff_isChild_or_isChild (o := o₂),
              φ.map_isChild_iff a b, φ.map_isChild_iff b a] }
      map_root' := φ.map_root }
  invFun e :=
    { toEquiv := e.toIso.toEquiv
      map_root := e.map_root
      map_isChild_iff := fun u v ↦ (e.map_isChild_iff (u := u) (v := v)).symm }
  left_inv φ := by
    ext v
    rfl
  right_inv e := TreeRootedIso.ext fun _ ↦ rfl

/-- Two rooted trees are isomorphic (`T₁ ≃ T₂`) if there exists a `SimpleGraph.TreeRootedIso`
between them. -/
def IsRootedTreeIso {V W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree) (o₂ : W) : Prop :=
  Nonempty (TreeRootedIso hT₁ o₁ hT₂ o₂)

/-- Semantic API lemma: `IsRootedTreeIso` is `Nonempty (TreeRootedIso hT₁ o₁ hT₂ o₂)`. -/
theorem isRootedTreeIso_iff_nonempty {V W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree) (o₂ : W) :
    IsRootedTreeIso hT₁ o₁ hT₂ o₂ ↔ Nonempty (TreeRootedIso hT₁ o₁ hT₂ o₂) := by rfl

/-- `IsRootedTreeIso` is equivalent to the existence of a `RootedTreeIsoDef` (Definition 1). -/
theorem isRootedTreeIso_iff_def {V W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree) (o₂ : W) :
    IsRootedTreeIso hT₁ o₁ hT₂ o₂ ↔ Nonempty (RootedTreeIsoDef hT₁ o₁ hT₂ o₂) :=
  (rootedTreeIsoDefEquiv hT₁ o₁ hT₂ o₂).nonempty_congr.symm

/-- Reflexivity of rooted tree isomorphism (`main.tex:158`). -/
theorem IsRootedTreeIso.refl {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o : V) :
    IsRootedTreeIso hT o hT o :=
  ⟨TreeRootedIso.refl hT o⟩

/-- Symmetry of rooted tree isomorphism (`main.tex:158`). -/
theorem IsRootedTreeIso.symm {V W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    {hT₁ : T₁.IsTree} {o₁ : V} {hT₂ : T₂.IsTree} {o₂ : W}
    (h : IsRootedTreeIso hT₁ o₁ hT₂ o₂) : IsRootedTreeIso hT₂ o₂ hT₁ o₁ :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of rooted tree isomorphism (`main.tex:158`). -/
theorem IsRootedTreeIso.trans {U V W : Type*} {T₁ : SimpleGraph U} {T₂ : SimpleGraph V}
    {T₃ : SimpleGraph W} {hT₁ : T₁.IsTree} {o₁ : U} {hT₂ : T₂.IsTree} {o₂ : V}
    {hT₃ : T₃.IsTree} {o₃ : W}
    (h₁ : IsRootedTreeIso hT₁ o₁ hT₂ o₂) (h₂ : IsRootedTreeIso hT₂ o₂ hT₃ o₃) :
    IsRootedTreeIso hT₁ o₁ hT₃ o₃ :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

end RootedTreeIso

/-! ### 2. Degrees, Depths, Levels, and Level-Slice Identities (`main.tex:142-146`) -/

section NodeDepth

variable {V : Type*} {T : SimpleGraph V}

/-- Depth `D(u)` of node `u`: length of the path between `u` and the root `o` (`main.tex:144`). -/
noncomputable def nodeDepth (T : SimpleGraph V) (o u : V) : ℕ :=
  T.vertexLength o u

/-- Semantic API lemma: `nodeDepth T o u = T.vertexLength o u`. -/
theorem nodeDepth_eq_vertexLength (T : SimpleGraph V) (o u : V) :
    nodeDepth T o u = T.vertexLength o u := by rfl

/-- The root has depth `0`. -/
@[simp]
theorem nodeDepth_root (o : V) : nodeDepth T o o = 0 :=
  T.vertexLength_self o

/-- If `v` is a child of `u`, then `nodeDepth T o v = nodeDepth T o u + 1`. -/
theorem nodeDepth_of_isChild (hT : T.IsTree) {o u v : V} (h : hT.IsChild o u v) :
    nodeDepth T o v = nodeDepth T o u + 1 :=
  h.vertexLength_eq

end NodeDepth

section TreeInvariants

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- Finite set of children `C(u)` of node `u` in a finite rooted tree `(T, o)`. -/
noncomputable def childrenFinset (hT : T.IsTree) (o u : V) : Finset V := by
  classical exact Finset.univ.filter (hT.IsChild o u)

/-- Membership in `childrenFinset hT o u` is exact childship `hT.IsChild o u v`. -/
@[simp]
theorem mem_childrenFinset_iff (hT : T.IsTree) (o u v : V) :
    v ∈ childrenFinset hT o u ↔ hT.IsChild o u v := by
  classical
  simp [childrenFinset]

/-- Coercion of `childrenFinset hT o u` to `Set V` equals `hT.children o u`. -/
theorem coe_childrenFinset (hT : T.IsTree) (o u : V) :
    (childrenFinset hT o u : Set V) = hT.children o u := by
  ext v
  simp [SimpleGraph.IsTree.mem_children_iff]

/-- Out-degree (number of children) `deg(u) = #C(u)` of node `u` (`main.tex:144`). -/
noncomputable def nodeDeg (hT : T.IsTree) (o u : V) : ℕ :=
  (childrenFinset hT o u).card

/-- Semantic API lemma: `nodeDeg hT o u` equals `(childrenFinset hT o u).card`. -/
theorem nodeDeg_eq_card_childrenFinset (hT : T.IsTree) (o u : V) :
    nodeDeg hT o u = (childrenFinset hT o u).card := by rfl

/-- `childrenFinset hT o u` is empty iff `nodeDeg hT o u = 0`. -/
theorem childrenFinset_eq_empty_iff (hT : T.IsTree) (o u : V) :
    childrenFinset hT o u = ∅ ↔ nodeDeg hT o u = 0 := by
  exact Finset.card_eq_zero.symm

/-- Tree degree `deg(T) = max_{u ∈ T} deg(u)` (`main.tex:144`). -/
noncomputable def treeDeg (hT : T.IsTree) (o : V) : ℕ :=
  Finset.univ.sup (nodeDeg hT o)

/-- Depth (height) `D(T)` of tree `T`: maximal depth among all nodes (`main.tex:144`). -/
noncomputable def treeDepth (hT : T.IsTree) (o : V) : ℕ :=
  hT.height o

/-- Level `D(T) - D(u)` of node `u` (`main.tex:144`). Deepest leaves have level `0`, and the root
has level `D(T)`. -/
noncomputable def nodeLevel (hT : T.IsTree) (o u : V) : ℕ :=
  treeDepth hT o - nodeDepth T o u

/-- Semantic API lemma: `nodeLevel hT o u = treeDepth hT o - nodeDepth T o u`. -/
theorem nodeLevel_eq_sub (hT : T.IsTree) (o u : V) :
    nodeLevel hT o u = treeDepth hT o - nodeDepth T o u := by rfl

/-- The set `T^d` of nodes at level `d` in `(T, o)` (`main.tex:144`). -/
noncomputable def levelSet (hT : T.IsTree) (o : V) (d : ℕ) : Finset V := by
  classical exact Finset.univ.filter (fun u ↦ nodeLevel hT o u = d)

/-- Membership in `levelSet hT o d` (`T^d`). -/
@[simp]
theorem mem_levelSet_iff (hT : T.IsTree) (o : V) (d : ℕ) (u : V) :
    u ∈ levelSet hT o d ↔ nodeLevel hT o u = d := by
  classical
  simp [levelSet]

/-- Every node has `nodeDepth T o u ≤ treeDepth hT o`. -/
theorem nodeDepth_le_treeDepth (hT : T.IsTree) (o u : V) :
    nodeDepth T o u ≤ treeDepth hT o :=
  hT.vertexLength_le_height o u

/-- Every node has `nodeLevel hT o u ≤ treeDepth hT o`. -/
theorem nodeLevel_le_treeDepth (hT : T.IsTree) (o u : V) :
    nodeLevel hT o u ≤ treeDepth hT o :=
  Nat.sub_le _ _

/-- The root has level equal to `treeDepth hT o`. -/
@[simp]
theorem nodeLevel_root (hT : T.IsTree) (o : V) : nodeLevel hT o o = treeDepth hT o := by
  simp [nodeLevel, nodeDepth_root]

/-- A node has level `treeDepth hT o` iff it is the root. -/
theorem nodeLevel_eq_treeDepth_iff (hT : T.IsTree) (o u : V) :
    nodeLevel hT o u = treeDepth hT o ↔ u = o := by
  have hle := nodeDepth_le_treeDepth hT o u
  rw [nodeLevel]
  constructor
  · intro h
    have h0 : nodeDepth T o u = 0 := by omega
    exact (hT.vertexLength_eq_zero_iff (o := o) (v := u)).mp h0
  · rintro rfl
    simp [nodeDepth_root]

/-- The top level `T^{D(T)}` consists solely of the root `{o}`. -/
@[simp]
theorem levelSet_treeDepth (hT : T.IsTree) (o : V) :
    levelSet hT o (treeDepth hT o) = {o} := by
  ext u
  simp [nodeLevel_eq_treeDepth_iff]

/-- Every level `d ≤ treeDepth hT o` is nonempty. -/
theorem levelSet_nonempty (hT : T.IsTree) (o : V) {d : ℕ} (hd : d ≤ treeDepth hT o) :
    (levelSet hT o d).Nonempty := by
  suffices ∀ m ≤ treeDepth hT o, ∃ u : V, nodeDepth T o u = treeDepth hT o - m by
    obtain ⟨u, hu⟩ := this d hd
    refine ⟨u, ?_⟩
    rw [mem_levelSet_iff, nodeLevel, hu]
    omega
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨v, hv⟩ := hT.exists_vertexLength_eq_height o
    exact ⟨v, by simpa [nodeDepth, treeDepth] using hv⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hu⟩ := ih (by omega)
    have hne : u ≠ o := by
      rintro rfl
      rw [nodeDepth_root] at hu
      omega
    refine ⟨hT.treeParent o u, ?_⟩
    have hp := hT.vertexLength_treeParent_add_one hne
    change nodeDepth T o (hT.treeParent o u) + 1 = nodeDepth T o u at hp
    omega

/-- If `v` is a child of `u`, then `nodeLevel hT o v + 1 = nodeLevel hT o u`. -/
theorem nodeLevel_of_isChild (hT : T.IsTree) {o u v : V} (h : hT.IsChild o u v) :
    nodeLevel hT o v + 1 = nodeLevel hT o u := by
  have hd : nodeDepth T o v = nodeDepth T o u + 1 := nodeDepth_of_isChild hT h
  have hv : nodeDepth T o v ≤ treeDepth hT o := nodeDepth_le_treeDepth hT o v
  simp only [nodeLevel]
  omega

/-- Every node at level `0` is a leaf (has no children). -/
theorem isLeaf_of_nodeLevel_zero (hT : T.IsTree) {o u : V} (h : nodeLevel hT o u = 0) :
    hT.IsLeaf o u := by
  rw [hT.isLeaf_iff]
  intro v hv
  have := nodeLevel_of_isChild hT hv
  omega

/-- Every node at level `0` has degree `0`. -/
theorem nodeDeg_eq_zero_of_nodeLevel_zero (hT : T.IsTree) {o u : V} (h : nodeLevel hT o u = 0) :
    nodeDeg hT o u = 0 := by
  rw [nodeDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_childrenFinset_iff] at hv
  exact (hT.isLeaf_iff.mp (isLeaf_of_nodeLevel_zero hT h)) v hv

/-- Node `u` is a leaf iff `nodeDeg hT o u = 0`. -/
theorem isLeaf_iff_nodeDeg_eq_zero (hT : T.IsTree) (o u : V) :
    hT.IsLeaf o u ↔ nodeDeg hT o u = 0 := by
  rw [nodeDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, hT.isLeaf_iff]
  simp

/-- Every node `u` has `nodeDeg hT o u ≤ treeDeg hT o`. -/
theorem nodeDeg_le_treeDeg (hT : T.IsTree) (o u : V) :
    nodeDeg hT o u ≤ treeDeg hT o :=
  Finset.le_sup (f := nodeDeg hT o) (Finset.mem_univ u)

/-- Sum of level sizes equals total vertex count: `∑_{d=0}^{D(T)} #T^d = #T` (`main.tex:146`). -/
theorem sum_card_levelSet (hT : T.IsTree) (o : V) :
    ∑ d ∈ Finset.range (treeDepth hT o + 1), (levelSet hT o d).card = Fintype.card V := by
  classical
  have hpart : (Finset.range (treeDepth hT o + 1)).biUnion (levelSet hT o) = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_levelSet_iff, Finset.mem_univ, iff_true]
    exact ⟨nodeLevel hT o u, Nat.lt_succ_of_le (nodeLevel_le_treeDepth hT o u), rfl⟩
  rw [← Finset.card_univ, ← hpart, Finset.card_biUnion]
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_levelSet_iff] at hu₁ hu₂
  exact hne (hu₁.symm.trans hu₂)

/-- Fundamental degree-level identity (`main.tex:346, 552`): for every level `d < D(T)`,
`∑_{u ∈ T^{d+1}} deg(u) = #T^d`. -/
theorem sum_nodeDeg_levelSet_succ (hT : T.IsTree) (o : V) {d : ℕ} (hd : d < treeDepth hT o) :
    ∑ u ∈ levelSet hT o (d + 1), nodeDeg hT o u = (levelSet hT o d).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(levelSet hT o (d + 1))) (childrenFinset hT o) := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_childrenFinset_iff] at hv₁ hv₂
    exact hne (hv₁.unique_parent hv₂)
  have hbi : (levelSet hT o (d + 1)).biUnion (childrenFinset hT o) = levelSet hT o d := by
    ext v
    simp only [Finset.mem_biUnion, mem_levelSet_iff, mem_childrenFinset_iff]
    constructor
    · rintro ⟨u, hu, hchild⟩
      have := nodeLevel_of_isChild hT hchild
      omega
    · intro hv
      have hne : v ≠ o := by
        rintro rfl
        rw [nodeLevel_root] at hv
        omega
      refine ⟨hT.treeParent o v, ?_, hT.isChild_treeParent hne⟩
      have := nodeLevel_of_isChild hT (hT.isChild_treeParent hne)
      omega
  rw [← hbi, Finset.card_biUnion hdisj]
  rfl

/-- Sum of node degrees over all vertices equals `#T - 1`. -/
theorem sum_nodeDeg (hT : T.IsTree) (o : V) :
    ∑ u : V, nodeDeg hT o u = Fintype.card V - 1 := by
  classical
  have hpart : (Finset.range (treeDepth hT o + 1)).biUnion (levelSet hT o) = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_levelSet_iff, Finset.mem_univ, iff_true]
    exact ⟨nodeLevel hT o u, Nat.lt_succ_of_le (nodeLevel_le_treeDepth hT o u), rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (treeDepth hT o + 1))) (levelSet hT o) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [mem_levelSet_iff] at hu₁ hu₂
    exact hne (hu₁.symm.trans hu₂)
  have hsum : ∑ u : V, nodeDeg hT o u =
      ∑ d ∈ Finset.range (treeDepth hT o + 1), ∑ u ∈ levelSet hT o d, nodeDeg hT o u := by
    rw [← Finset.sum_biUnion hdisj, hpart]
  rw [hsum, Finset.sum_range_succ']
  have hzero : ∑ u ∈ levelSet hT o 0, nodeDeg hT o u = 0 :=
    Finset.sum_eq_zero fun u hu ↦
      nodeDeg_eq_zero_of_nodeLevel_zero hT ((mem_levelSet_iff ..).mp hu)
  rw [hzero, add_zero]
  have hshift :
      ∑ k ∈ Finset.range (treeDepth hT o), ∑ u ∈ levelSet hT o (k + 1), nodeDeg hT o u =
      ∑ k ∈ Finset.range (treeDepth hT o), (levelSet hT o k).card :=
    Finset.sum_congr rfl fun k hk ↦ sum_nodeDeg_levelSet_succ hT o (Finset.mem_range.mp hk)
  rw [hshift]
  have htot := sum_card_levelSet hT o
  rw [Finset.sum_range_succ, levelSet_treeDepth, Finset.card_singleton] at htot
  omega

/-- The degree of a tree is strictly smaller than its vertex count: `deg(T) < #T` (`main.tex:557`).
-/
theorem treeDeg_lt_card (hT : T.IsTree) (o : V) :
    treeDeg hT o < Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hle : treeDeg hT o ≤ Fintype.card V - 1 := by
    rw [treeDeg, Finset.sup_le_iff]
    intro u _
    rw [← sum_nodeDeg hT o]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
  omega

/-- Distinct nodes at the same level have disjoint subtrees (sectors). -/
theorem disjoint_sector_of_same_level (hT : T.IsTree) (o : V) {u v : V}
    (hlvl : nodeLevel hT o u = nodeLevel hT o v) (hne : u ≠ v) :
    Disjoint (hT.sector o u) (hT.sector o v) := by
  classical
  rw [Set.disjoint_left]
  intro w hwu hwv
  rw [hT.mem_sector_iff] at hwu hwv
  have hdu : nodeDepth T o u = nodeDepth T o v := by
    have hu := nodeDepth_le_treeDepth hT o u
    have hv := nodeDepth_le_treeDepth hT o v
    simp only [nodeLevel] at hlvl
    omega
  have hu_path : u ∈ (hT.uniquePath o w).support := (hT.isAncestor_def o u w).mp hwu
  have hv_path : v ∈ (hT.uniquePath o w).support := (hT.isAncestor_def o v w).mp hwv
  have hp := hT.uniquePath_isPath o w
  have hu_eq : u = (hT.uniquePath o w).getVert (nodeDepth T o u) := by
    have htu := hp.takeUntil hu_path
    have heq := hT.uniquePath_eq_of_isPath htu
    have hlen : ((hT.uniquePath o w).takeUntil u hu_path).length = nodeDepth T o u := by
      rw [heq, hT.uniquePath_length_eq_dist, nodeDepth, vertexLength_def]
    rw [← hlen, Walk.getVert_length_takeUntil hu_path]
  have hv_eq : v = (hT.uniquePath o w).getVert (nodeDepth T o v) := by
    have htv := hp.takeUntil hv_path
    have heq := hT.uniquePath_eq_of_isPath htv
    have hlen : ((hT.uniquePath o w).takeUntil v hv_path).length = nodeDepth T o v := by
      rw [heq, hT.uniquePath_length_eq_dist, nodeDepth, vertexLength_def]
    rw [← hlen, Walk.getVert_length_takeUntil hv_path]
  exact hne (by rw [hu_eq, hv_eq, hdu])

/-- Any node strictly below the root (`nodeLevel < treeDepth`) does not contain the root in its
subtree. -/
theorem root_notMem_sector_of_nodeLevel_lt (hT : T.IsTree) (o : V) {u : V}
    (hlt : nodeLevel hT o u < treeDepth hT o) : o ∉ hT.sector o u := by
  intro ho
  rw [hT.mem_sector_iff, hT.isAncestor_root_iff] at ho
  subst ho
  rw [nodeLevel_root] at hlt
  omega

end TreeInvariants

/-- Rooted tree isomorphisms preserve `treeDepth`. -/
theorem treeDepth_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} {hT₁ : T₁.IsTree} {o₁ : V}
    {hT₂ : T₂.IsTree} {o₂ : W} (e : TreeRootedIso hT₁ o₁ hT₂ o₂) :
    treeDepth hT₁ o₁ = treeDepth hT₂ o₂ :=
  e.height_eq

/-- Rooted tree isomorphisms preserve `nodeLevel`. -/
theorem map_nodeLevel_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} {hT₁ : T₁.IsTree} {o₁ : V}
    {hT₂ : T₂.IsTree} {o₂ : W} (e : TreeRootedIso hT₁ o₁ hT₂ o₂) (u : V) :
    nodeLevel hT₂ o₂ (e u) = nodeLevel hT₁ o₁ u := by
  simp only [nodeLevel, nodeDepth, treeDepth, e.height_eq, e.map_vertexLength]

/-! ### 3. Universe-Independent Quotient of Finite Rooted Trees & Tree Width (`main.tex:478`) -/

section FinTreeClass

/-- Small sigma carrier of finite rooted trees on `Fin n` (`n : ℕ`). -/
@[expose]
def FinTreeSigma : Type :=
  Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}

/-- Rooted-tree isomorphism setoid on `FinTreeSigma`. -/
@[expose]
def finTreeSetoid : Setoid FinTreeSigma where
  r x y := IsRootedTreeIso x.2.2 x.2.1.2 y.2.2 y.2.1.2
  iseqv := ⟨fun x ↦ IsRootedTreeIso.refl x.2.2 x.2.1.2,
    fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Universe-independent quotient type of isomorphism classes of finite unordered rooted trees. -/
@[expose]
def FinTreeClass : Type :=
  Quotient finTreeSetoid

private noncomputable def toFinTreeSigma {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : FinTreeSigma :=
  ⟨Nat.card V, ⟨(T.comap (Finite.equivFin V).symm, Finite.equivFin V o),
    (Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT⟩⟩

private noncomputable def toFinTreeSigmaIso {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    TreeRootedIso (toFinTreeSigma hT o).2.2 (toFinTreeSigma hT o).2.1.2 hT o :=
  ⟨Iso.comap (Finite.equivFin V).symm T, (Finite.equivFin V).symm_apply_apply o⟩

/-- Canonical isomorphism class `toFinTreeClass hT o : FinTreeClass` of any finite rooted tree. -/
noncomputable def toFinTreeClass {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : FinTreeClass :=
  Quotient.mk finTreeSetoid (toFinTreeSigma hT o)

/-- **Universal property of `FinTreeClass`**: two finite rooted trees (in arbitrary universes)
have the same `FinTreeClass` iff they are isomorphic as rooted trees. -/
theorem toFinTreeClass_eq_iff {V W : Type*} [Finite V] [Finite W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree) (o₂ : W) :
    toFinTreeClass hT₁ o₁ = toFinTreeClass hT₂ o₂ ↔ IsRootedTreeIso hT₁ o₁ hT₂ o₂ := by
  change Quotient.mk finTreeSetoid (toFinTreeSigma hT₁ o₁) =
      Quotient.mk finTreeSetoid (toFinTreeSigma hT₂ o₂) ↔ _
  rw [Quotient.eq]
  change IsRootedTreeIso _ _ _ _ ↔ IsRootedTreeIso _ _ _ _
  constructor
  · intro ⟨e⟩
    exact ⟨((toFinTreeSigmaIso hT₁ o₁).symm.trans e).trans (toFinTreeSigmaIso hT₂ o₂)⟩
  · intro ⟨e⟩
    exact ⟨((toFinTreeSigmaIso hT₁ o₁).trans e).trans (toFinTreeSigmaIso hT₂ o₂).symm⟩

/-- Every `FinTreeClass` is realized by a rooted tree on `Fin n` for some `n : ℕ`. -/
theorem FinTreeClass.exists_rep (c : FinTreeClass) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
      toFinTreeClass hT o = c := by
  rcases Quotient.exists_rep c with ⟨x, rfl⟩
  exact ⟨x.1, x.2.1.1, x.2.2, x.2.1.2, Quotient.sound ⟨toFinTreeSigmaIso x.2.2 x.2.1.2⟩⟩

/-- Number of vertices of a finite rooted-tree isomorphism class. -/
def FinTreeClass.size (c : FinTreeClass) : ℕ :=
  Quotient.liftOn c (fun x ↦ x.1) fun _ _ ⟨e⟩ ↦ by
    simpa only [Nat.card_fin] using Nat.card_congr e.toIso.toEquiv

/-- Evaluating `FinTreeClass.size` on `toFinTreeClass hT o` gives `Nat.card V`. -/
@[simp]
theorem FinTreeClass.size_toFinTreeClass {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    (toFinTreeClass hT o).size = Nat.card V := by
  rw [FinTreeClass.size, toFinTreeClass, Quotient.liftOn_mk]
  rfl

/-- Evaluating `FinTreeClass.size` on a `Fintype` vertex set gives `Fintype.card V`. -/
theorem FinTreeClass.size_toFinTreeClass_fintype {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    (toFinTreeClass hT o).size = Fintype.card V := by
  simp [Nat.card_eq_fintype_card]

/-- Every finite rooted-tree isomorphism class has positive vertex count. -/
theorem FinTreeClass.size_pos (c : FinTreeClass) : 0 < c.size := by
  obtain ⟨n, _, _, o, rfl⟩ := c.exists_rep
  have : Nonempty (Fin n) := ⟨o⟩
  simpa [FinTreeClass.size_toFinTreeClass, Nat.card_eq_fintype_card] using
    Fintype.card_pos (α := Fin n)

/-- Isomorphism class of the subtree rooted at node `u` in `(T, o)`. -/
noncomputable def subtreeClass {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o u : V) : FinTreeClass :=
  toFinTreeClass (hT.isTree_sectorGraph o u) (hT.sectorRoot o u)

/-- The subtree rooted at the root `o` is isomorphic to the whole tree `(T, o)`. -/
theorem subtreeClass_root {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    subtreeClass hT o o = toFinTreeClass hT o := by
  rw [subtreeClass, toFinTreeClass_eq_iff]
  refine ⟨⟨⟨⟨fun x ↦ x.1, fun v ↦ ⟨v, hT.isAncestor_root o v⟩,
    fun x ↦ Subtype.ext rfl, fun _ ↦ rfl⟩, ?_⟩, rfl⟩⟩
  intro a b
  exact (hT.sectorGraph_adj (o := o) (u := o)).symm

/-- Any rooted tree isomorphism preserves `subtreeClass`. -/
theorem subtreeClass_map_of_iso {V W : Type*} [Finite V] [Finite W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} {hT₁ : T₁.IsTree} {o₁ : V}
    {hT₂ : T₂.IsTree} {o₂ : W} (e : TreeRootedIso hT₁ o₁ hT₂ o₂) (u : V) :
    subtreeClass hT₂ o₂ (e u) = subtreeClass hT₁ o₁ u :=
  ((toFinTreeClass_eq_iff ..).mpr ⟨e.restrictSector u⟩).symm

/-- Multiset of child-subtree isomorphism classes of node `u`. -/
noncomputable def childSubtreeClasses {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o u : V) : Multiset FinTreeClass :=
  (childrenFinset hT o u).val.map (subtreeClass hT o)

/-- Semantic API lemma characterizing `childSubtreeClasses` as a mapped multiset. -/
theorem childSubtreeClasses_eq_map {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o u : V) :
    childSubtreeClasses hT o u = (childrenFinset hT o u).val.map (subtreeClass hT o) := by rfl

/-- When `u` has no children, `childSubtreeClasses hT o u = 0`. -/
theorem childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {o u : V} (h : childrenFinset hT o u = ∅) :
    childSubtreeClasses hT o u = 0 := by
  simp [childSubtreeClasses_eq_map, h]

/-- **Structural characterization of rooted-tree isomorphism**: two finite rooted trees are
isomorphic iff their multisets of child-subtree isomorphism classes coincide. -/
theorem isRootedTreeIso_iff_children_multiset {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree) (o₂ : W) :
    IsRootedTreeIso hT₁ o₁ hT₂ o₂ ↔
      childSubtreeClasses hT₁ o₁ o₁ = childSubtreeClasses hT₂ o₂ o₂ := by
  classical
  constructor
  · rintro ⟨e⟩
    have hmap : (childrenFinset hT₁ o₁ o₁).image (fun v ↦ e v) = childrenFinset hT₂ o₂ o₂ := by
      ext w
      simp only [Finset.mem_image, mem_childrenFinset_iff]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hc := e.map_isChild_iff.mpr hv
        rwa [e.map_root] at hc
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        have h := e.map_isChild_iff (u := o₁) (v := e.symm w)
        rw [e.map_root, e.apply_symm_apply] at h
        exact h.mp hw
    rw [childSubtreeClasses, childSubtreeClasses, ← hmap]
    have hinj : Set.InjOn (fun v : V ↦ e v) (childrenFinset hT₁ o₁ o₁ : Set V) :=
      fun _ _ _ _ h ↦ e.injective h
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    exact Multiset.map_congr rfl fun v _ ↦ (subtreeClass_map_of_iso e v).symm
  · intro hmult
    have hbij : ∃ e₁ : childrenFinset hT₁ o₁ o₁ ≃ childrenFinset hT₂ o₂ o₂,
        ∀ u, subtreeClass hT₁ o₁ u.1 = subtreeClass hT₂ o₂ (e₁ u).1 := by
      have hcard : ∀ c : FinTreeClass,
          ((childrenFinset hT₁ o₁ o₁).filter (fun u ↦ subtreeClass hT₁ o₁ u = c)).card =
          ((childrenFinset hT₂ o₂ o₂).filter (fun v ↦ subtreeClass hT₂ o₂ v = c)).card := by
        intro c
        have hc := congrArg (Multiset.count c) hmult
        simpa only [childSubtreeClasses, Multiset.count_map, ← Finset.filter_val,
          Finset.card_def, eq_comm] using hc
      have hfiber : ∀ c : FinTreeClass,
          Nonempty ({u : childrenFinset hT₁ o₁ o₁ // subtreeClass hT₁ o₁ u.1 = c} ≃
            {v : childrenFinset hT₂ o₂ o₂ // subtreeClass hT₂ o₂ v.1 = c}) := by
        intro c
        apply Fintype.card_eq.mp
        have h1 : Fintype.card {u : childrenFinset hT₁ o₁ o₁ // subtreeClass hT₁ o₁ u.1 = c} =
            ((childrenFinset hT₁ o₁ o₁).filter (fun u ↦ subtreeClass hT₁ o₁ u = c)).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩,
            fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        have h2 : Fintype.card {v : childrenFinset hT₂ o₂ o₂ // subtreeClass hT₂ o₂ v.1 = c} =
            ((childrenFinset hT₂ o₂ o₂).filter (fun v ↦ subtreeClass hT₂ o₂ v = c)).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩,
            fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [h1, h2, hcard c]
      let eSig := Equiv.sigmaCongrRight fun c ↦ Classical.choice (hfiber c)
      let eL : childrenFinset hT₁ o₁ o₁ ≃
          Σ c : FinTreeClass, {u : childrenFinset hT₁ o₁ o₁ // subtreeClass hT₁ o₁ u.1 = c} :=
        (Equiv.sigmaFiberEquiv (fun u : childrenFinset hT₁ o₁ o₁ ↦ subtreeClass hT₁ o₁ u.1)).symm
      let eR : (Σ c : FinTreeClass,
          {v : childrenFinset hT₂ o₂ o₂ // subtreeClass hT₂ o₂ v.1 = c}) ≃
          childrenFinset hT₂ o₂ o₂ :=
        Equiv.sigmaFiberEquiv (fun v : childrenFinset hT₂ o₂ o₂ ↦ subtreeClass hT₂ o₂ v.1)
      refine ⟨(eL.trans eSig).trans eR, fun u ↦ ?_⟩
      change subtreeClass hT₁ o₁ u.1 = subtreeClass hT₂ o₂ ((eSig ⟨subtreeClass hT₁ o₁ u.1,
        ⟨u, rfl⟩⟩).2.1).1
      exact ((eSig ⟨subtreeClass hT₁ o₁ u.1, ⟨u, rfl⟩⟩).2.2).symm
    obtain ⟨e₁, he₁⟩ := hbij
    let toF₁ : hT₁.children o₁ o₁ ≃ childrenFinset hT₁ o₁ o₁ :=
      Equiv.subtypeEquivRight fun v ↦
        (hT₁.mem_children_iff).trans (mem_childrenFinset_iff hT₁ o₁ o₁ v).symm
    let toF₂ : hT₂.children o₂ o₂ ≃ childrenFinset hT₂ o₂ o₂ :=
      Equiv.subtypeEquivRight fun v ↦
        (hT₂.mem_children_iff).trans (mem_childrenFinset_iff hT₂ o₂ o₂ v).symm
    let e₁' : hT₁.children o₁ o₁ ≃ hT₂.children o₂ o₂ := (toF₁.trans e₁).trans toF₂.symm
    have hsec : ∀ u : hT₁.children o₁ o₁,
        Nonempty (TreeRootedIso (hT₁.isTree_sectorGraph o₁ u.1) (hT₁.sectorRoot o₁ u.1)
          (hT₂.isTree_sectorGraph o₂ (e₁' u).1) (hT₂.sectorRoot o₂ (e₁' u).1)) := by
      intro u
      exact (toFinTreeClass_eq_iff ..).mp (he₁ (toF₁ u))
    exact ⟨TreeRootedIso.mkFirstLevel e₁' (fun u ↦ Classical.choice (hsec u))⟩

private theorem childSubtreeClasses_sectorRoot {U : Type*} [Fintype U] {T : SimpleGraph U}
    (hT : T.IsTree) (o x : U) [Fintype (hT.sector o x)] :
    childSubtreeClasses (hT.isTree_sectorGraph o x) (hT.sectorRoot o x) (hT.sectorRoot o x) =
      childSubtreeClasses hT o x := by
  classical
  rw [childSubtreeClasses, childSubtreeClasses]
  have himg : (childrenFinset (hT.isTree_sectorGraph o x) (hT.sectorRoot o x)
      (hT.sectorRoot o x)).image Subtype.val = childrenFinset hT o x := by
    ext y
    simp only [Finset.mem_image, mem_childrenFinset_iff, hT.isChild_sectorGraph_iff,
      hT.coe_sectorRoot, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hy ↦ ⟨y, hy.isAncestor, hy, rfl⟩⟩
  rw [← himg, Finset.image_val_of_injOn (Subtype.val_injective.injOn), Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ ↦ ?_
  rw [Function.comp_apply, subtreeClass, subtreeClass, toFinTreeClass_eq_iff]
  refine ⟨⟨⟨⟨fun z ↦ ⟨z.1.1, (hT.sector_sectorGraph_iff).mp z.2⟩,
    fun w ↦ ⟨⟨w.1, hT.isAncestor_trans ((hT.mem_sector_iff).mp c.2) ((hT.mem_sector_iff).mp w.2)⟩,
      (hT.sector_sectorGraph_iff).mpr w.2⟩,
    fun z ↦ by ext; rfl, fun w ↦ by ext; rfl⟩, ?_⟩, ?_⟩⟩
  · intro a b
    simp [SimpleGraph.IsTree.sectorGraph_adj]
  · ext; rfl

/-- Two nodes `u` in `(T₁, o₁)` and `v` in `(T₂, o₂)` have isomorphic subtrees iff their multisets
of child-subtree isomorphism classes coincide. -/
theorem subtreeClass_eq_iff_children_multiset {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (o₁ : V) (hT₂ : T₂.IsTree) (o₂ : W) (u : V) (v : W) :
    subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v ↔
      childSubtreeClasses hT₁ o₁ u = childSubtreeClasses hT₂ o₂ v := by
  classical
  let _ : Fintype (hT₁.sector o₁ u) := Fintype.ofFinite _
  let _ : Fintype (hT₂.sector o₂ v) := Fintype.ofFinite _
  rw [subtreeClass, subtreeClass, toFinTreeClass_eq_iff, isRootedTreeIso_iff_children_multiset]
  rw [childSubtreeClasses_sectorRoot hT₁ o₁ u, childSubtreeClasses_sectorRoot hT₂ o₂ v]

/-- Set of distinct subtree isomorphism classes at level `d` of `(T, o)`. -/
noncomputable def levelClasses {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) (d : ℕ) : Finset FinTreeClass := by
  classical exact (levelSet hT o d).image (subtreeClass hT o)

/-- Membership in `levelClasses hT o d`: `c` belongs to `levelClasses hT o d` iff `c` is the
subtree class of some vertex at level `d`. -/
theorem mem_levelClasses_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) (d : ℕ) (c : FinTreeClass) :
    c ∈ levelClasses hT o d ↔ ∃ u ∈ levelSet hT o d, subtreeClass hT o u = c := by
  classical
  simp [levelClasses]

/-- The top level `T^{D(T)}` has exactly one subtree isomorphism class (the whole tree). -/
theorem card_levelClasses_treeDepth {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    (levelClasses hT o (treeDepth hT o)).card = 1 := by
  classical
  simp [levelClasses, levelSet_treeDepth]

/-- The size of `subtreeClass hT o u` equals the cardinality of the sector `hT.sector o u`. -/
theorem size_subtreeClass {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o u : V) :
    (subtreeClass hT o u).size = (hT.sector o u).ncard := by
  simp [subtreeClass, FinTreeClass.size_toFinTreeClass, Set.ncard_def]

/-- `subtreeClass hT o u` equals the isomorphism class of the sector rooted tree at `u`. -/
theorem subtreeClass_eq_sector {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o u : V) :
    subtreeClass hT o u = toFinTreeClass (hT.isTree_sectorGraph o u) (hT.sectorRoot o u) := by
  rfl

/-- Tree width `W(T) = max_{d ∈ [0, D(T)]} #{c(u) : u ∈ T^d}` (`main.tex:478`): the maximum number
of distinct subtree isomorphism classes at any single level of `(T, o)`. -/
noncomputable def treeWidth {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : ℕ :=
  (Finset.range (treeDepth hT o + 1)).sup (fun d ↦ (levelClasses hT o d).card)

/-- `treeWidth hT o ≤ k` iff every level `d ≤ treeDepth hT o` has at most `k` distinct classes. -/
theorem treeWidth_le_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) (k : ℕ) :
    treeWidth hT o ≤ k ↔ ∀ d ≤ treeDepth hT o, (levelClasses hT o d).card ≤ k := by
  rw [treeWidth, Finset.sup_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- For every level `d ≤ D(T)`, `(levelClasses hT o d).card ≤ treeWidth hT o`. -/
theorem card_levelClasses_le_treeWidth {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) {d : ℕ} (hd : d ≤ treeDepth hT o) :
    (levelClasses hT o d).card ≤ treeWidth hT o :=
  Finset.le_sup (f := fun d ↦ (levelClasses hT o d).card) (Finset.mem_range.mpr (by omega))

/-- There exists a level `d ≤ D(T)` achieving `treeWidth hT o`. -/
theorem exists_level_card_eq_treeWidth {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    ∃ d ≤ treeDepth hT o, (levelClasses hT o d).card = treeWidth hT o := by
  have hne : (Finset.range (treeDepth hT o + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun d ↦ (levelClasses hT o d).card)
  exact ⟨d, Nat.lt_succ_iff.mp (Finset.mem_range.mp hd), hmax.symm⟩

/-- Every finite rooted tree has `1 ≤ treeWidth hT o`. -/
theorem one_le_treeWidth {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : 1 ≤ treeWidth hT o := by
  have h := card_levelClasses_le_treeWidth hT o (le_refl (treeDepth hT o))
  have hcard : (levelClasses hT o (treeDepth hT o)).card = 1 := by
    classical
    simp [levelClasses, levelSet_treeDepth]
  omega

/-- At every level `d`, `(levelClasses hT o d).card ≤ (levelSet hT o d).card`. -/
theorem card_levelClasses_le_card_levelSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) (d : ℕ) :
    (levelClasses hT o d).card ≤ (levelSet hT o d).card := by
  classical
  exact Finset.card_image_le

/-- Always `treeWidth hT o ≤ Fintype.card V`. -/
theorem treeWidth_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : treeWidth hT o ≤ Fintype.card V := by
  obtain ⟨d, _, hd⟩ := exists_level_card_eq_treeWidth hT o
  rw [← hd]
  exact (card_levelClasses_le_card_levelSet hT o d).trans (Finset.card_le_univ _)

end FinTreeClass

/-! ### 4. Guarded Logarithm & Bit-Length Helpers -/

section LogHelpers

/-- Guarded positive natural logarithm `logPos x = max 1 (Real.log x)`, avoiding negative or
degenerate values of `Real.log` on small inputs (`≤ e`). -/
noncomputable def logPos (x : ℝ) : ℝ := max 1 (Real.log x)

/-- Semantic API lemma: `logPos x = max 1 (Real.log x)`. -/
theorem logPos_eq_max (x : ℝ) : logPos x = max 1 (Real.log x) := by rfl

/-- `1 ≤ logPos x` for every `x : ℝ`. -/
@[simp]
theorem one_le_logPos (x : ℝ) : 1 ≤ logPos x := le_max_left _ _

/-- `0 < logPos x` for every `x : ℝ`. -/
theorem logPos_pos (x : ℝ) : 0 < logPos x := lt_of_lt_of_le zero_lt_one (one_le_logPos x)

/-- `Real.log x ≤ logPos x` for every `x : ℝ`. -/
theorem log_le_logPos (x : ℝ) : Real.log x ≤ logPos x := le_max_right _ _

/-- `logPos` is monotone on positive reals (`0 < x ≤ y`). -/
@[gcongr]
theorem logPos_le_logPos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logPos x ≤ logPos y :=
  max_le_max_left 1 (Real.log_le_log hx hxy)

/-- `logPos` is monotone on all `ℕ` casts (`m ≤ n → logPos m ≤ logPos n`). -/
theorem logPos_nat_mono {m n : ℕ} (h : m ≤ n) : logPos (m : ℝ) ≤ logPos (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [logPos]
  · exact logPos_le_logPos (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

/-- `logPos (x * y) ≤ logPos x + logPos y` for `x > 0, y > 0`. -/
theorem logPos_mul_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logPos (x * y) ≤ logPos x + logPos y := by
  unfold logPos
  rw [Real.log_mul hx.ne' hy.ne']
  exact max_le (by linarith [le_max_left 1 (Real.log x), le_max_left 1 (Real.log y)])
    (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Binary bit-length `Nat.log 2 m + 1` of a natural number `m` (`≥ 1`). -/
def bitLen (m : ℕ) : ℕ := Nat.log 2 m + 1

/-- Semantic API lemma: `bitLen m = Nat.log 2 m + 1`. -/
theorem bitLen_eq (m : ℕ) : bitLen m = Nat.log 2 m + 1 := by rfl

/-- Every natural number has `1 ≤ bitLen m`. -/
theorem one_le_bitLen (m : ℕ) : 1 ≤ bitLen m := Nat.succ_le_succ (Nat.zero_le _)

/-- `bitLen` is monotone. -/
@[gcongr]
theorem bitLen_mono {m n : ℕ} (h : m ≤ n) : bitLen m ≤ bitLen n :=
  Nat.succ_le_succ (Nat.log_mono_right h)

/-- Upper bound `bitLen m ≤ 3 * logPos m` for all `m : ℕ`. -/
theorem bitLen_le_three_mul_logPos (m : ℕ) : (bitLen m : ℝ) ≤ 3 * logPos (m : ℝ) := by
  rcases lt_or_ge m 2 with hm | hm
  · have hlog : Nat.log 2 m = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hm)
    simp only [bitLen, hlog, zero_add, Nat.cast_one]
    linarith [one_le_logPos (m : ℝ)]
  · have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      simpa [Real.log_pow] using this
    have hlog2_ge : (1 : ℝ) / 2 < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hnatlog : (Nat.log 2 m : ℝ) ≤ 2 * logPos (m : ℝ) := by
      have h1 : (Nat.log 2 m : ℝ) * (1 / 2) ≤ (Nat.log 2 m : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge.le (Nat.cast_nonneg _)
      have h2 : Real.log (m : ℝ) ≤ logPos (m : ℝ) := log_le_logPos _
      linarith
    simp only [bitLen, Nat.cast_add, Nat.cast_one]
    linarith [one_le_logPos (m : ℝ)]

end LogHelpers

/-! ### 5. Concrete Benchmark Trees (Single-Node, Star, and Figure 1) -/

section Benchmarks

/-- The `n`-leaf star graph on `Option (Fin n)`, rooted at `none` (`n + 1` vertices).
For `n = 0` this is the single-node tree (`#T = 1`, `width = 1`). -/
abbrev starRootedGraph (n : ℕ) : SimpleGraph (Option (Fin n)) :=
  SimpleGraph.starGraph (none : Option (Fin n))

/-- The `n`-leaf star graph is a tree. -/
theorem isTree_starRootedGraph (n : ℕ) : (starRootedGraph n).IsTree :=
  SimpleGraph.isTree_starGraph (none : Option (Fin n))

/-- The single-node tree (`n = 0` star graph, `#T = 1`). -/
abbrev singleNodeTree : SimpleGraph (Option (Fin 0)) := starRootedGraph 0

/-- `singleNodeTree` is a tree. -/
theorem isTree_singleNodeTree : singleNodeTree.IsTree := isTree_starRootedGraph 0

/-- In `starRootedGraph n`, the children of `none` are precisely `some i`. -/
theorem isChild_starRootedGraph_none (n : ℕ) (v : Option (Fin n)) :
    (isTree_starRootedGraph n).IsChild none none v ↔ v ≠ none := by
  rw [SimpleGraph.IsTree.isChild_def]
  simp only [SimpleGraph.starGraph_adj, ne_eq, SimpleGraph.IsTree.isAncestor_root, and_true]
  constructor
  · rintro ⟨h, _⟩
    exact fun hv ↦ h hv.symm
  · intro h
    exact ⟨fun hv ↦ h hv.symm, Or.inl trivial⟩

/-- In `starRootedGraph n`, every leaf `some i` has no children. -/
theorem not_isChild_starRootedGraph_some (n : ℕ) (i : Fin n) (v : Option (Fin n)) :
    ¬ (isTree_starRootedGraph n).IsChild none (some i) v := by
  intro hc
  have hadj := hc.adj
  rw [SimpleGraph.starGraph_adj] at hadj
  rcases hadj.2 with h1 | rfl
  · exact Option.some_ne_none i h1
  · exact hc.ne_root rfl

/-- In `starRootedGraph n`, the tree degree is `n`. -/
theorem treeDeg_starRootedGraph (n : ℕ) :
    treeDeg (isTree_starRootedGraph n) none = n := by
  have hnone : nodeDeg (isTree_starRootedGraph n) none none = n := by
    rw [nodeDeg]
    have hset : childrenFinset (isTree_starRootedGraph n) none none =
        Finset.univ.image Option.some := by
      ext v
      simp only [mem_childrenFinset_iff, isChild_starRootedGraph_none, Finset.mem_image,
        Finset.mem_univ, true_and]
      cases v with
      | none => simp
      | some i => simp
    rw [hset, Finset.card_image_of_injective _ (Option.some_injective (Fin n)), Finset.card_fin]
  have hsome : ∀ i : Fin n, nodeDeg (isTree_starRootedGraph n) none (some i) = 0 := by
    intro i
    rw [← isLeaf_iff_nodeDeg_eq_zero, SimpleGraph.IsTree.isLeaf_iff]
    exact not_isChild_starRootedGraph_some n i
  refine le_antisymm ?_ ?_
  · rw [treeDeg, Finset.sup_le_iff]
    rintro (_ | i) _
    · exact hnone.le
    · rw [hsome i]; exact Nat.zero_le _
  · calc n = nodeDeg (isTree_starRootedGraph n) none none := hnone.symm
      _ ≤ treeDeg (isTree_starRootedGraph n) none :=
          nodeDeg_le_treeDeg (isTree_starRootedGraph n) none none

/-- In `starRootedGraph n` (`n ≥ 1`), the tree depth is `1`. -/
theorem treeDepth_starRootedGraph {n : ℕ} (hn : 1 ≤ n) :
    treeDepth (isTree_starRootedGraph n) none = 1 := by
  have hi : Fin n := ⟨0, by omega⟩
  have h1 : nodeDepth (starRootedGraph n) none (some hi) = 1 := by
    have hc : (isTree_starRootedGraph n).IsChild none none (some hi) :=
      (isChild_starRootedGraph_none n (some hi)).mpr (Option.some_ne_none hi)
    rw [nodeDepth_of_isChild _ hc, nodeDepth_root]
  refine le_antisymm ?_ (h1 ▸ nodeDepth_le_treeDepth _ _ _)
  rw [treeDepth, SimpleGraph.IsTree.height_le_iff]
  rintro (_ | i)
  · simp
  · have hc : (isTree_starRootedGraph n).IsChild none none (some i) :=
      (isChild_starRootedGraph_none n (some i)).mpr (Option.some_ne_none i)
    rw [hc.vertexLength_eq, vertexLength_self]

/-- In `starRootedGraph n`, the tree width is `1` (all leaves are isomorphic single-node
subtrees). -/
theorem treeWidth_starRootedGraph (n : ℕ) :
    treeWidth (isTree_starRootedGraph n) none = 1 := by
  classical
  refine le_antisymm ?_ (one_le_treeWidth _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (treeWidth_le_card _ _).trans (by simp)
  · have hd := treeDepth_starRootedGraph hn
    rw [treeWidth, hd, Finset.sup_le_iff]
    intro d hd_mem
    have hd_le : d ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_mem)
    interval_cases d
    · have hsub : ∀ i j : Fin n,
          subtreeClass (isTree_starRootedGraph n) none (some i) =
          subtreeClass (isTree_starRootedGraph n) none (some j) := by
        intro i j
        rw [subtreeClass_eq_iff_children_multiset]
        have hch : ∀ k : Fin n,
            childrenFinset (isTree_starRootedGraph n) none (some k) = ∅ := by
          intro k
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          exact not_isChild_starRootedGraph_some n k v ((mem_childrenFinset_iff ..).mp hv)
        simp [childSubtreeClasses, hch]
      let i0 : Fin n := ⟨0, hn⟩
      have himg : levelClasses (isTree_starRootedGraph n) none 0 ⊆
          {subtreeClass (isTree_starRootedGraph n) none (some i0)} := by
        intro c hc
        simp only [levelClasses, Finset.mem_image, mem_levelSet_iff, Finset.mem_singleton] at hc ⊢
        rcases hc with ⟨u, hu, rfl⟩
        cases u with
        | none =>
          rw [nodeLevel_root, hd] at hu
          omega
        | some j => exact hsub j i0
      exact (Finset.card_le_card himg).trans (by simp)
    · have h1 : (levelClasses (isTree_starRootedGraph n) none
          (treeDepth (isTree_starRootedGraph n) none)).card = 1 := by
        simp [levelClasses, levelSet_treeDepth]
      rw [hd] at h1
      exact h1.le

private def fig1Parent : Fin 10 → Fin 10
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 3
  | 5 => 2
  | 6 => 2
  | 7 => 0
  | 8 => 7
  | 9 => 0

private def fig1RightParent : Fin 10 → Fin 10
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 5
  | 5 => 2
  | 6 => 2
  | 7 => 0
  | 8 => 7
  | 9 => 0

/-- Left 10-vertex rooted tree of Figure 1 (`main.tex:167-189`), vertices `0..9` corresponding to
TikZ nodes `10..19` with root `0`. -/
def fig1Left : SimpleGraph (Fin 10) where
  Adj u v := (u ≠ 0 ∧ fig1Parent u = v) ∨ (v ≠ 0 ∧ fig1Parent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [fig1Parent] at h⟩

/-- Right 10-vertex rooted tree of Figure 1 (`main.tex:190-212`), vertices `0..9` corresponding to
TikZ nodes `10..19` with root `0` (where vertex `4` attaches to `5` instead of `3`). -/
def fig1Right : SimpleGraph (Fin 10) where
  Adj u v := (u ≠ 0 ∧ fig1RightParent u = v) ∨ (v ≠ 0 ∧ fig1RightParent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [fig1RightParent] at h⟩

private theorem fig1Left_connected : fig1Left.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hstep : ∀ x : Fin 10, x ≠ 0 → fig1Left.Adj (fig1Parent x) x := fun x hx ↦ Or.inr ⟨hx, rfl⟩
  have h0 : ∀ w : Fin 10, fig1Left.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact (hstep 1 (by decide)).reachable
    · exact (hstep 2 (by decide)).reachable
    · exact ((hstep 2 (by decide)).reachable).trans (hstep 3 (by decide)).reachable
    · exact (((hstep 2 (by decide)).reachable).trans (hstep 3 (by decide)).reachable).trans
        (hstep 4 (by decide)).reachable
    · exact ((hstep 2 (by decide)).reachable).trans (hstep 5 (by decide)).reachable
    · exact ((hstep 2 (by decide)).reachable).trans (hstep 6 (by decide)).reachable
    · exact (hstep 7 (by decide)).reachable
    · exact ((hstep 7 (by decide)).reachable).trans (hstep 8 (by decide)).reachable
    · exact (hstep 9 (by decide)).reachable
  exact (h0 u).symm.trans (h0 v)

/-- `fig1Left` is a tree (10 vertices, connected, 9 edges). -/
theorem isTree_fig1Left : fig1Left.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨fig1Left_connected, ?_⟩
  have hedge : fig1Left.edgeFinset.card = 9 := by
    have h : fig1Left.edgeFinset =
        {s(0, 1), s(0, 2), s(0, 7), s(0, 9), s(2, 3), s(2, 5), s(2, 6), s(3, 4), s(7, 8)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
        change ((u ≠ 0 ∧ fig1Parent u = v) ∨ (v ≠ 0 ∧ fig1Parent v = u)) ↔ _
        fin_cases u <;> fin_cases v <;> decide
    rw [h]
    decide
  rw [SimpleGraph.edgeFinset_card] at hedge
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hedge, Fintype.card_fin]

/-- Explicit graph isomorphism between `fig1Left` and `fig1Right` swapping vertices `3` and `5`. -/
def fig1SwapIso : fig1Left ≃g fig1Right where
  toEquiv := Equiv.swap (3 : Fin 10) 5
  map_rel_iff' := fun {u v} ↦ by
    change ((Equiv.swap (3 : Fin 10) 5 u ≠ 0 ∧
        fig1RightParent (Equiv.swap (3 : Fin 10) 5 u) = Equiv.swap (3 : Fin 10) 5 v) ∨
      (Equiv.swap (3 : Fin 10) 5 v ≠ 0 ∧
        fig1RightParent (Equiv.swap (3 : Fin 10) 5 v) = Equiv.swap (3 : Fin 10) 5 u)) ↔
      ((u ≠ 0 ∧ fig1Parent u = v) ∨ (v ≠ 0 ∧ fig1Parent v = u))
    fin_cases u <;> fin_cases v <;> decide

/-- `fig1Right` is a tree. -/
theorem isTree_fig1Right : fig1Right.IsTree :=
  fig1SwapIso.isTree_iff.mp isTree_fig1Left

/-- Figure 1 (`main.tex:162-215`): the two 10-vertex rooted trees `fig1Left` and `fig1Right`
are isomorphic as rooted trees. -/
theorem fig1_isRootedTreeIso :
    IsRootedTreeIso isTree_fig1Left 0 isTree_fig1Right 0 :=
  ⟨⟨fig1SwapIso, by decide⟩⟩

end Benchmarks

end Papers.arxiv_2309_14441
