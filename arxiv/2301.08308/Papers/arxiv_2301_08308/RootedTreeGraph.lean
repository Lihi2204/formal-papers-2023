module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Gustavson and Sarah Rosen,
   "A Reduction Algorithm for Volterra Integral Equations", arXiv:2301.08308 (v1),
   https://arxiv.org/abs/2301.08308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_08308.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Rooted Tree Graph Theory and `SimpleGraph` Realization of Decorated Trees

This module formalizes finite rooted-tree notions on `SimpleGraph.IsTree` (tree height, rooted
leaves, branching points, chain trees, descendant subtrees $T(v)$, and trunk subtrees $B(v)$)
together with preorder position enumeration, finite vertex types, and the `SimpleGraph` tree
realization of `DecoratedTree` for Gustavson and Rosen (`arXiv:2301.08308v1`).

## Main declarations

- Rooted-tree graph invariants and subtrees in `Papers.arxiv_2301_08308`:
  `treeHeight`, `treeHeight_def`, `vertexLength_le_treeHeight`, `IsRootedLeaf`,
  `isRootedLeaf_def`, `isRootedLeaf_iff`, `not_isRootedLeaf_root`,
  `exists_isRootedLeaf_of_nontrivial`, `IsBranchingPoint`, `isBranchingPoint_def`,
  `isBranchingPoint_iff`, `IsChainTree`, `isChainTree_def`, `isChainTree_iff`,
  `descendantSubtree`, `descendantSubtree_def`, `descendantSubtree_adj_iff`,
  `isTree_descendantSubtree`, `trunkSet`, `trunkSet_def`, `mem_trunkSet_iff`,
  `root_mem_trunkSet`, `trunkSubtree`, `trunkSubtree_def`, `trunkSubtree_adj_iff`,
  `isTree_trunkSubtree`.
- `DecoratedTree` positions and `SimpleGraph` realization in
  `Papers.arxiv_2301_08308.DecoratedTree`: `positions`, `nodup_positions`,
  `mem_positions_iff_validPos`, `Vertex`, `instNonemptyVertex`, `instDecidableEqVertex`,
  `instFintypeVertex`, `toSimpleGraph`, `toSimpleGraph_adj_iff`, `isTree_toSimpleGraph`,
  `vertexLength_toSimpleGraph`.

## Source correspondence

- `arXiv:2301.08308v1`, Section 3 (`main.tex` lines 181–240): finite rooted trees, vertex height,
  rooted leaves, branching points, chain subtrees, descendant subtrees $T(v)$, trunk subtrees
  $B(v)$, and `SimpleGraph` realization of vertex-edge decorated rooted trees.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08308

open SimpleGraph

/-! ### 1. Finite Rooted Trees, Leaves, Branching Points, and Subtrees $T(v)$, $B(v)$ -/

section FiniteRootedTree

variable {V : Type*} {G : SimpleGraph V}

/-- The height of a finite rooted tree `(G, root)`: maximum geodesic length from `root`. -/
noncomputable def treeHeight [Fintype V] (hG : G.IsTree) (root : V) : ℕ :=
  Finset.univ.sup fun v ↦ (hG.uniquePath root v).length

/-- Definitional characterization of `treeHeight` in terms of `vertexLength`. -/
theorem treeHeight_def [Fintype V] (hG : G.IsTree) (root : V) :
    treeHeight hG root = Finset.univ.sup fun v ↦ G.vertexLength root v := by
  simp only [treeHeight, hG.uniquePath_length_eq_dist, vertexLength_def]

/-- Every vertex in a finite rooted tree has vertex length at most `treeHeight hG root`. -/
theorem vertexLength_le_treeHeight [Fintype V] (hG : G.IsTree) (root v : V) :
    G.vertexLength root v ≤ treeHeight hG root := by
  rw [treeHeight_def]
  exact Finset.le_sup (f := fun w ↦ G.vertexLength root w) (Finset.mem_univ v)

/-- A vertex `v` of `(G, root)` is a rooted leaf if `v ≠ root` and `v` has no children. -/
def IsRootedLeaf (hG : G.IsTree) (root v : V) : Prop :=
  v ≠ root ∧ hG.children root v = ∅

/-- Definitional equivalence for `IsRootedLeaf`. -/
theorem isRootedLeaf_def (hG : G.IsTree) (root v : V) :
    IsRootedLeaf hG root v ↔ v ≠ root ∧ hG.children root v = ∅ := Iff.rfl

@[simp, grind =]
theorem isRootedLeaf_iff (hG : G.IsTree) {root v : V} :
    IsRootedLeaf hG root v ↔ v ≠ root ∧ hG.children root v = ∅ := Iff.rfl

/-- The root of a rooted tree is never a rooted leaf. -/
theorem not_isRootedLeaf_root (hG : G.IsTree) (root : V) :
    ¬ IsRootedLeaf hG root root := by
  rw [isRootedLeaf_iff]
  exact fun h ↦ h.1 rfl

/-- Every finite nontrivial rooted tree contains at least one rooted leaf, realized by a vertex of
maximum `vertexLength` from `root`. -/
theorem exists_isRootedLeaf_of_nontrivial [Finite V] [Nontrivial V] (hG : G.IsTree)
    (root : V) : ∃ v : V, IsRootedLeaf hG root v := by
  cases nonempty_fintype V
  obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ
    (fun w ↦ G.vertexLength root w) ⟨root, Finset.mem_univ root⟩
  refine ⟨v, (isRootedLeaf_iff hG).mpr ⟨?_, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := exists_ne root
    have hpos := hG.vertexLength_pos_of_ne hu
    have hle := hv_max u (Finset.mem_univ u)
    rintro rfl
    rw [vertexLength_self] at hle
    omega
  · have hlen := ((hG.mem_children_iff).mp hw).vertexLength_eq
    have hle := hv_max w (Finset.mem_univ w)
    omega

/-- A vertex `v` of `(G, root)` is a branching point if it has at least two distinct children. -/
def IsBranchingPoint (hG : G.IsTree) (root v : V) : Prop :=
  (hG.children root v).Nontrivial

/-- Definitional equivalence for `IsBranchingPoint`. -/
theorem isBranchingPoint_def (hG : G.IsTree) (root v : V) :
    IsBranchingPoint hG root v ↔ (hG.children root v).Nontrivial := Iff.rfl

@[grind =]
theorem isBranchingPoint_iff (hG : G.IsTree) {root v : V} :
    IsBranchingPoint hG root v ↔ (hG.children root v).Nontrivial := Iff.rfl

/-- A rooted tree `(G, root)` is a chain if it contains no branching points. -/
def IsChainTree (hG : G.IsTree) (root : V) : Prop :=
  ∀ v, ¬ IsBranchingPoint hG root v

/-- Definitional equivalence for `IsChainTree`. -/
theorem isChainTree_def (hG : G.IsTree) (root : V) :
    IsChainTree hG root ↔ ∀ v, ¬ IsBranchingPoint hG root v := Iff.rfl

@[grind =]
theorem isChainTree_iff (hG : G.IsTree) {root : V} :
    IsChainTree hG root ↔ ∀ v, ¬ IsBranchingPoint hG root v := Iff.rfl

/-- The descendant subtree $T(v)$ of `(G, root)` at `v`, induced on `hG.sector root v`. -/
def descendantSubtree (hG : G.IsTree) (root v : V) : SimpleGraph (hG.sector root v) :=
  G.induce (hG.sector root v)

/-- Definitional characterization of `descendantSubtree` as an induced subgraph. -/
theorem descendantSubtree_def (hG : G.IsTree) (root v : V) :
    descendantSubtree hG root v = G.induce (hG.sector root v) := by
  unfold descendantSubtree
  rfl

@[simp, grind =]
theorem descendantSubtree_adj_iff (hG : G.IsTree) {root v : V} {x y : hG.sector root v} :
    (descendantSubtree hG root v).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- For every vertex `v`, the induced descendant subgraph $T(v)$ is a tree. -/
theorem isTree_descendantSubtree (hG : G.IsTree) (root v : V) :
    (descendantSubtree hG root v).IsTree := by
  have hv : v ∈ hG.sector root v := hG.self_mem_sector root v
  refine ⟨{ preconnected := fun x y ↦ ?_, nonempty := ⟨⟨v, hv⟩⟩ },
    hG.isAcyclic.induce (hG.sector root v)⟩
  suffices ∀ w : hG.sector root v, (descendantSubtree hG root v).Reachable ⟨v, hv⟩ w from
    (this x).symm.trans (this y)
  intro w
  have hw := hG.isAncestor_iff_dist_add_dist_eq.mp ((hG.mem_sector_iff).mp w.2)
  refine ⟨(hG.uniquePath v w.1).induce (hG.sector root v) fun z hz ↦ ?_⟩
  rw [hG.mem_sector_iff, hG.isAncestor_iff_dist_add_dist_eq]
  have hvw := hG.dist_add_dist_eq_of_mem_uniquePath_support hz
  have htri₁ : G.dist root w.1 ≤ G.dist root z + G.dist z w.1 := hG.connected.dist_triangle
  have htri₂ : G.dist root z ≤ G.dist root v + G.dist v z := hG.connected.dist_triangle
  omega

/-- The vertex set of the trunk subtree $B(v)$: all vertices except strict descendants of `v`. -/
def trunkSet (hG : G.IsTree) (root v : V) : Set V :=
  {w : V | ¬ (w ∈ hG.sector root v ∧ w ≠ v)}

/-- Definitional characterization of `trunkSet`. -/
theorem trunkSet_def (hG : G.IsTree) (root v : V) :
    trunkSet hG root v = {w : V | ¬ (w ∈ hG.sector root v ∧ w ≠ v)} := by
  unfold trunkSet
  rfl

@[simp, grind =]
theorem mem_trunkSet_iff (hG : G.IsTree) {root v w : V} :
    w ∈ trunkSet hG root v ↔ ¬ (w ∈ hG.sector root v ∧ w ≠ v) := Iff.rfl

/-- The root always belongs to `trunkSet hG root v`. -/
theorem root_mem_trunkSet (hG : G.IsTree) (root v : V) : root ∈ trunkSet hG root v :=
  fun ⟨hsec, hne⟩ ↦ hne (hG.isAncestor_root_iff.mp ((hG.mem_sector_iff).mp hsec)).symm

/-- The trunk subtree $B(v)$ of `(G, root)` at `v`, induced on `trunkSet hG root v`. -/
def trunkSubtree (hG : G.IsTree) (root v : V) : SimpleGraph (trunkSet hG root v) :=
  G.induce (trunkSet hG root v)

/-- Definitional characterization of `trunkSubtree` as an induced subgraph. -/
theorem trunkSubtree_def (hG : G.IsTree) (root v : V) :
    trunkSubtree hG root v = G.induce (trunkSet hG root v) := by
  unfold trunkSubtree
  rfl

@[simp, grind =]
theorem trunkSubtree_adj_iff (hG : G.IsTree) {root v : V} {x y : trunkSet hG root v} :
    (trunkSubtree hG root v).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- For every vertex `v`, the induced trunk subgraph $B(v)$ is a tree. -/
theorem isTree_trunkSubtree (hG : G.IsTree) (root v : V) :
    (trunkSubtree hG root v).IsTree := by
  have hroot := root_mem_trunkSet hG root v
  refine ⟨{ preconnected := fun x y ↦ ?_, nonempty := ⟨⟨root, hroot⟩⟩ },
    hG.isAcyclic.induce (trunkSet hG root v)⟩
  suffices ∀ w : trunkSet hG root v, (trunkSubtree hG root v).Reachable ⟨root, hroot⟩ w from
    (this x).symm.trans (this y)
  intro w
  refine ⟨(hG.uniquePath root w.1).induce (trunkSet hG root v) fun z hz ⟨hz_sec, hzv⟩ ↦ ?_⟩
  have hzw : hG.IsAncestor root z w.1 := (hG.isAncestor_def root z w.1).mpr hz
  have hvw := hG.isAncestor_trans ((hG.mem_sector_iff).mp hz_sec) hzw
  have hwv : w.1 = v := by_contra fun hne ↦ w.2 ⟨(hG.mem_sector_iff).mp hvw, hne⟩
  rw [hwv] at hzw
  exact hzv (hG.isAncestor_antisymm hzw ((hG.mem_sector_iff).mp hz_sec))

end FiniteRootedTree

/-! ### 2. Positions, Finite Vertex Type, and `SimpleGraph` Realization of `DecoratedTree` -/

namespace DecoratedTree

section Positions

variable {B Ω : Type*}

private theorem subtreeAt_append (T : DecoratedTree B Ω) (p q : List ℕ) :
    T.subtreeAt (p ++ q) = (T.subtreeAt p).bind fun S ↦ S.subtreeAt q := by
  induction p generalizing T with
  | nil => simp
  | cons i p ih =>
    simp only [List.cons_append, subtreeAt_cons]
    cases T.branches[i]? with | none => rfl | some x => exact ih x.2

private theorem validPos_nil (T : DecoratedTree B Ω) : T.ValidPos [] := rfl

private theorem validPos_cons_iff (T : DecoratedTree B Ω) (i : ℕ) (p : List ℕ) :
    T.ValidPos (i :: p) ↔ ∃ x, T.branches[i]? = some x ∧ x.2.ValidPos p := by
  rw [validPos_iff, subtreeAt_cons]
  cases T.branches[i]? <;> simp [validPos_iff]

private theorem validPos_of_append {T : DecoratedTree B Ω} {p q : List ℕ}
    (h : T.ValidPos (p ++ q)) : T.ValidPos p := by
  rw [validPos_iff, subtreeAt_append] at h
  cases hsub : T.subtreeAt p <;> simp [validPos_iff, hsub] at h ⊢

/-- Duplicate-free preorder enumeration of all valid positions of `T`. -/
@[expose] def positions : DecoratedTree B Ω → List (List ℕ)
  | .node _ bs => [] :: positionsBranches bs 0
where
  /-- Helper enumerating positions in a branch suffix starting at index `k`. -/
  positionsBranches : List (Ω × DecoratedTree B Ω) → ℕ → List (List ℕ)
    | [], _ => []
    | (_, c) :: rest, k => (positions c).map (k :: ·) ++ positionsBranches rest (k + 1)

private theorem mem_positionsBranches_iff (bs : List (Ω × DecoratedTree B Ω)) (k : ℕ)
    (q : List ℕ) :
    q ∈ positions.positionsBranches bs k ↔
      ∃ j : ℕ, ∃ _ : j < bs.length, ∃ r : List ℕ,
        q = (k + j) :: r ∧ r ∈ (bs[j]).2.positions := by
  induction bs generalizing k with
  | nil => simp [positions.positionsBranches]
  | cons x rest ih =>
    rcases x with ⟨ω, c⟩
    simp only [positions.positionsBranches, List.mem_append, List.mem_map, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨j, hj, r, rfl, hr⟩)
      · exact ⟨0, Nat.zero_lt_succ _, r, by simp, hr⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, r, by simp [Nat.add_assoc, Nat.add_comm 1 j], hr⟩
    · rintro ⟨_ | j', hj, r, rfl, hr⟩
      · exact Or.inl ⟨r, hr, by simp⟩
      · exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, r,
          by simp [Nat.add_assoc, Nat.add_comm 1 j'], hr⟩

private theorem nodup_positionsBranches (bs : List (Ω × DecoratedTree B Ω))
    (ih : ∀ x ∈ bs, x.2.positions.Nodup) (k : ℕ) :
    (positions.positionsBranches bs k).Nodup := by
  induction bs generalizing k with
  | nil => simp [positions.positionsBranches]
  | cons x rest ihList =>
    rcases x with ⟨ω, c⟩
    simp only [positions.positionsBranches]
    refine List.nodup_append.mpr
      ⟨(ih (ω, c) List.mem_cons_self).map fun _ _ h ↦ (List.cons.inj h).2,
        ihList (fun y hy ↦ ih y (List.mem_cons_of_mem _ hy)) (k + 1), fun a ha b hb hab ↦ ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, _, rfl, -⟩ := (mem_positionsBranches_iff rest (k + 1) _).mp hb
    have hk := (List.cons.inj hab).1
    omega

/-- The position list `T.positions` has no duplicate addresses. -/
theorem nodup_positions (T : DecoratedTree B Ω) : T.positions.Nodup := by
  induction T with
  | node b bs ih =>
    rw [positions, List.nodup_cons]
    refine ⟨fun hnil ↦ ?_, nodup_positionsBranches bs ih 0⟩
    obtain ⟨_, -, _, heq, -⟩ := (mem_positionsBranches_iff bs 0 []).mp hnil
    nomatch heq

/-- An address `p` belongs to `T.positions` if and only if `T.ValidPos p`. -/
@[simp, grind =]
theorem mem_positions_iff_validPos (T : DecoratedTree B Ω) (p : List ℕ) :
    p ∈ T.positions ↔ T.ValidPos p := by
  induction T generalizing p with
  | node b bs ih =>
    rw [positions, List.mem_cons]
    cases p with
    | nil => simp
    | cons i r =>
      simp only [reduceCtorEq, false_or, mem_positionsBranches_iff, Nat.zero_add,
        validPos_cons_iff, branches_node]
      refine ⟨fun ⟨j, hj, r', heq, hr'⟩ ↦ ?_, fun ⟨x, hx, hval⟩ ↦ ?_⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact ⟨bs[i]'hj, List.getElem?_eq_getElem hj, (ih bs[i] (List.getElem_mem hj) r).mp hr'⟩
      · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hx
        exact ⟨i, hj, r, rfl, (ih bs[i] (List.getElem_mem hj) r).mpr hval⟩

end Positions

/-- The finite vertex type of `T`, consisting of all valid tree positions. -/
@[ext]
structure Vertex {B Ω : Type*} (T : DecoratedTree B Ω) : Type where
  /-- Tree address of the vertex. -/
  val : List ℕ
  /-- Proof that `val` is a valid position in `T`. -/
  property : T.ValidPos val

section SimpleGraphRealization

variable {B Ω : Type*}

/-- Every decorated tree has a nonempty vertex type, inhabited by the root `[]`. -/
instance instNonemptyVertex (T : DecoratedTree B Ω) : Nonempty T.Vertex :=
  ⟨⟨[], validPos_nil T⟩⟩

/-- Decidable equality on `T.Vertex` induced by `List ℕ` equality. -/
instance instDecidableEqVertex (T : DecoratedTree B Ω) : DecidableEq T.Vertex :=
  fun u v ↦ decidable_of_iff (u.val = v.val) Vertex.ext_iff.symm

/-- Canonical `Fintype` structure on `T.Vertex` induced by `T.positions`. -/
instance instFintypeVertex (T : DecoratedTree B Ω) : Fintype T.Vertex :=
  ⟨⟨Multiset.ofList
      (T.positions.pmap Vertex.mk fun _ hp ↦ (T.mem_positions_iff_validPos _).mp hp),
    T.nodup_positions.pmap fun _ _ _ _ h ↦ congrArg Vertex.val h⟩,
  fun ⟨p, hp⟩ ↦ List.mem_pmap.mpr ⟨p, (T.mem_positions_iff_validPos p).mpr hp, rfl⟩⟩

/-- The underlying `SimpleGraph` of a decorated tree `T`, with parent-child adjacency between `p`
and `p ++ [i]`. -/
@[expose] def toSimpleGraph (T : DecoratedTree B Ω) : SimpleGraph T.Vertex where
  Adj u v := (∃ i, u.val ++ [i] = v.val) ∨ (∃ i, v.val ++ [i] = u.val)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun ⟨p, _⟩ h ↦ by
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      (have hlen := congrArg List.length hi; simp at hlen)⟩

@[simp, grind =]
theorem toSimpleGraph_adj_iff (T : DecoratedTree B Ω) {u v : T.Vertex} :
    T.toSimpleGraph.Adj u v ↔ (∃ i, u.val ++ [i] = v.val) ∨ (∃ i, v.val ++ [i] = u.val) :=
  Iff.rfl

private theorem exists_root_path_toSimpleGraph (T : DecoratedTree B Ω) (p : List ℕ) :
    ∀ hp : T.ValidPos p, ∃ w : T.toSimpleGraph.Walk ⟨[], rfl⟩ ⟨p, hp⟩,
      w.IsPath ∧ w.length = p.length ∧ ∀ u ∈ w.support, u.val.length ≤ p.length := by
  induction p using List.reverseRecOn with
  | nil => exact fun _ ↦ ⟨.nil, .nil, rfl, by simp⟩
  | append_singleton q j ih =>
    intro hqj
    let vq : T.Vertex := ⟨q, validPos_of_append hqj⟩
    let vqj : T.Vertex := ⟨q ++ [j], hqj⟩
    obtain ⟨w, hpath, hlen, hsupp⟩ := ih vq.property
    have hnotMem : vqj ∉ w.support := fun hmem ↦ by
      have hle := hsupp _ hmem
      simp [vqj] at hle
    have hadj : T.toSimpleGraph.Adj vq vqj := Or.inl ⟨j, rfl⟩
    refine ⟨w.concat hadj, hpath.concat hnotMem hadj, ?_, fun u hu ↦ ?_⟩
    · rw [SimpleGraph.Walk.length_concat, hlen, List.length_append, List.length_singleton]
    · rcases List.mem_append.mp (SimpleGraph.Walk.support_concat w hadj ▸ hu) with hu' | hu'
      · have hle := hsupp u hu'
        simp
        omega
      · simp only [List.mem_singleton] at hu'
        subst hu'
        exact le_rfl

/-- The underlying `SimpleGraph` of any decorated tree `T` is a tree. -/
theorem isTree_toSimpleGraph (T : DecoratedTree B Ω) : T.toSimpleGraph.IsTree := by
  refine ⟨{ preconnected := fun u v ↦ ?_, nonempty := ⟨⟨[], rfl⟩⟩ }, fun u c hc ↦ ?_⟩
  · obtain ⟨wu, -, -, -⟩ := exists_root_path_toSimpleGraph T u.val u.property
    obtain ⟨wv, -, -, -⟩ := exists_root_path_toSimpleGraph T v.val v.property
    exact ⟨wu.reverse.append wv⟩
  · obtain ⟨m, hm_fin, hm_max⟩ := Finset.exists_max_image c.support.toFinset
      (fun w : T.Vertex ↦ w.val.length) ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    have hm : m ∈ c.support := List.mem_toFinset.mp hm_fin
    let c' := c.rotate m hm
    have hc' : c'.IsCycle := hc.rotate hm
    have hsnd_le : c'.snd.val.length ≤ m.val.length := hm_max c'.snd
      (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm).mp (c'.getVert_mem_support 1)))
    have hpen_le : c'.penultimate.val.length ≤ m.val.length := hm_max c'.penultimate
      (List.mem_toFinset.mpr
        ((c.mem_support_rotate_iff m hm).mp (c'.getVert_mem_support (c'.length - 1))))
    have hdown₁ : ∃ i, c'.snd.val ++ [i] = m.val := by
      rcases c'.adj_snd hc'.not_nil with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hlen := congrArg List.length hi
        simp at hlen
        omega
      · exact ⟨i, hi⟩
    have hdown₂ : ∃ j, c'.penultimate.val ++ [j] = m.val := by
      rcases c'.adj_penultimate hc'.not_nil with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, hj⟩
      · have hlen := congrArg List.length hj
        simp at hlen
        omega
    obtain ⟨i, hi⟩ := hdown₁
    obtain ⟨j, hj⟩ := hdown₂
    have heq_len : c'.snd.val.length = c'.penultimate.val.length := by
      have h1 := congrArg List.length hi
      have h2 := congrArg List.length hj
      simp at h1 h2
      omega
    exact hc'.snd_ne_penultimate (Vertex.ext (List.append_inj (hi.trans hj.symm) heq_len).1)

/-- In `T.toSimpleGraph`, the `vertexLength` of `v` from the root `[]` equals `v.val.length`. -/
@[simp, grind =]
theorem vertexLength_toSimpleGraph (T : DecoratedTree B Ω) (v : T.Vertex) :
    T.toSimpleGraph.vertexLength ⟨[], rfl⟩ v = v.val.length := by
  obtain ⟨w, hpath, hlen, -⟩ := exists_root_path_toSimpleGraph T v.val v.property
  rw [SimpleGraph.vertexLength_def,
    ← T.isTree_toSimpleGraph.uniquePath_length_eq_dist ⟨[], rfl⟩ v,
    ← T.isTree_toSimpleGraph.uniquePath_eq_of_isPath hpath, hlen]

end SimpleGraphRealization

end DecoratedTree

end Papers.arxiv_2301_08308
