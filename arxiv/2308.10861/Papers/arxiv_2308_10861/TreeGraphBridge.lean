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

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import Papers.arxiv_2308_10861.Trees
import Mathlib.Data.Fintype.Card

/-!
# Bridge Between Inductive Trees and `SimpleGraph.IsTree` (`arXiv:2308.10861`, Section 2.1)

Establishes the exact isomorphism bridge between `OTree` / `UnorderedTree` and finite rooted
simple-graph trees `(G : SimpleGraph (Fin n), hG : G.IsTree, root : Fin n)` using
`PaperLib.Combinatorics.SimpleGraph.RootedTree` and `SimpleGraph.TreeRootedIso`
(`main.tex:151-154`).

## Main definitions

* `OTree.toSimpleGraph`: undirected `SimpleGraph (Pos T)` of a rooted tree `T`.
* `OTree.FinRootedTree`, `OTree.FinRootedTree.isoSetoid`: finite rooted `SimpleGraph.IsTree`s on
  `Fin n` modulo `SimpleGraph.TreeRootedIso`.
* `UnorderedTree.equivFinRootedTreeQuot`: canonical bijection
  `UnorderedTree ≃ Quotient OTree.FinRootedTree.isoSetoid`.

## Main results

* `OTree.isTree_toSimpleGraph`: `T.toSimpleGraph` is a `SimpleGraph.IsTree`.
* `OTree.isChild_toSimpleGraph_iff`: rooted-tree child relations agree identically.
* `OTree.height_toSimpleGraph`: `SimpleGraph.IsTree.height` equals `OTree.height`.
* `OTree.iso_iff_nonempty_treeRootedIso`: inductive isomorphism agrees with
  `SimpleGraph.TreeRootedIso`.
-/

public section

namespace Papers.arxiv_2308_10861

namespace OTree

/-- The undirected `SimpleGraph` underlying a concrete rooted tree `T`. -/
@[expose] def toSimpleGraph (T : OTree) : SimpleGraph (Pos T) where
  Adj u v := IsChild u v ∨ IsChild v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h <;> (have := depth_eq_of_isChild h; omega)⟩

@[simp] theorem toSimpleGraph_adj (T : OTree) (u v : Pos T) :
    T.toSimpleGraph.Adj u v ↔ IsChild u v ∨ IsChild v u := Iff.rfl

/-- Canonical upward path from any vertex `v` to `.root` in `T.toSimpleGraph`. -/
def walkToRoot : {T : OTree} → (v : Pos T) → T.toSimpleGraph.Walk v .root
  | _, .root => .nil
  | _, .child i .root => .cons (Or.inr (.rootChild i)) .nil
  | T, .child i (.child j q) =>
    let w := walkToRoot (.child j q)
    let f : T.children[i].toSimpleGraph →g T.toSimpleGraph :=
      ⟨Pos.child i, fun h => by
        rw [toSimpleGraph_adj] at h ⊢
        exact h.elim (fun h' => Or.inl (.step i h')) (fun h' => Or.inr (.step i h'))⟩
    (w.map f).append (.cons (Or.inr (.rootChild i)) .nil)

private theorem walk_getVert_one_cons {V : Type*} {G : SimpleGraph V} {x y z : V}
    (h : G.Adj x y) (p : G.Walk y z) : (SimpleGraph.Walk.cons h p).getVert 1 = y := by
  simp

private theorem walk_getVert_one_append_cons {V : Type*} {G : SimpleGraph V} {x y z w : V}
    (h : G.Adj x y) (p : G.Walk y z) (q : G.Walk z w) :
    ((SimpleGraph.Walk.cons h p).append q).getVert 1 = y := by
  simp [SimpleGraph.Walk.cons_append]

theorem isTree_toSimpleGraph (T : OTree) : T.toSimpleGraph.IsTree := by
  refine ⟨⟨fun u v => ⟨(walkToRoot u).append (walkToRoot v).reverse⟩⟩, ?_⟩
  intro v c hc
  have hne : c.support ≠ [] := SimpleGraph.Walk.support_ne_nil c
  let depths := c.support.map Pos.depth
  have hdne : depths ≠ [] := by simp [depths, hne]
  obtain ⟨m, hm_mem, hm_eq⟩ := exists_eq_listMax hdne
  obtain ⟨x, hx_mem, hxd⟩ := List.mem_map.mp hm_mem
  have hmax : ∀ y ∈ c.support, y.depth ≤ x.depth := fun y hy => by
    rw [hxd, hm_eq]
    exact le_listMax_of_mem (List.mem_map_of_mem hy)
  let c' := c.rotate x hx_mem
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx_mem).mpr hc
  have hsup : ∀ y ∈ c'.support, y.depth ≤ x.depth := fun y hy =>
    hmax y ((SimpleGraph.Walk.mem_support_rotate_iff c x hx_mem).mp hy)
  cases hc'_eq : c' with
  | nil => exact hc'.ne_nil hc'_eq
  | @cons _ y _ hxy rest =>
    rw [hc'_eq] at hc' hsup
    let rev := (SimpleGraph.Walk.cons hxy rest).reverse
    cases hrev : rev with
    | nil => exact absurd (congrArg SimpleGraph.Walk.length hrev) (by simp [rev])
    | @cons _ z _ hxz rest' =>
      have hy_mem : y ∈ (SimpleGraph.Walk.cons hxy rest).support := by simp
      have hz_mem : z ∈ (SimpleGraph.Walk.cons hxy rest).support := by
        have h1 : z ∈ rev.support := by rw [hrev]; simp
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      have hy_le : y.depth ≤ x.depth := hsup y hy_mem
      have hz_le : z.depth ≤ x.depth := hsup z hz_mem
      have hy_child : IsChild y x := by
        rcases (toSimpleGraph_adj T x y).mp hxy with h | h
        · have := depth_eq_of_isChild h; omega
        · exact h
      have hz_child : IsChild z x := by
        rcases (toSimpleGraph_adj T x z).mp hxz with h | h
        · have := depth_eq_of_isChild h; omega
        · exact h
      have hx_ne : x ≠ .root := isChild_ne_root hy_child
      have hyz : y = z := by
        rw [← parent_eq_of_isChild hy_child hx_ne, ← parent_eq_of_isChild hz_child hx_ne]
      have hne_yz : y ≠ z := by
        have hnd := hc'.support_nodup
        have htail : (SimpleGraph.Walk.cons hxy rest).support.tail = rest.support := rfl
        rw [htail] at hnd
        have hrest_len : 2 ≤ rest.length := by
          have := hc'.three_le_length
          simp only [SimpleGraph.Walk.length_cons] at this
          omega
        cases hr : rest with
        | nil => simp [hr] at hrest_len
        | @cons _ w _ hyw rest2 =>
          cases hr2 : rest2 with
          | nil => simp [hr, hr2] at hrest_len
          | @cons _ u _ hwu rest3 =>
            have hrev2 : rev = (SimpleGraph.Walk.cons hwu rest3).reverse.append
                (SimpleGraph.Walk.cons hyw.symm (SimpleGraph.Walk.cons hxy.symm .nil)) := by
              simp only [rev, hr, hr2, SimpleGraph.Walk.reverse_cons]
              rw [← SimpleGraph.Walk.append_assoc]
              rfl
            have hz_tail : z ∈ (SimpleGraph.Walk.cons hwu rest3).support := by
              cases hrev3 : (SimpleGraph.Walk.cons hwu rest3).reverse with
              | nil =>
                exfalso
                have := congrArg SimpleGraph.Walk.length hrev3
                simp at this
              | @cons _ a _ hxa p =>
                have hza : z = a := by
                  have h1 : rev.getVert 1 = z := by rw [hrev]; exact walk_getVert_one_cons hxz rest'
                  rw [← h1, hrev2, hrev3]
                  exact walk_getVert_one_append_cons hxa p _
                have ha_mem : a ∈ (SimpleGraph.Walk.cons hwu rest3).reverse.support := by
                  rw [hrev3]; simp
                rw [hza]
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha_mem
            rw [hr, hr2] at hnd
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            intro hyz'
            exact hnd.1 (hyz' ▸ hz_tail)
      exact hne_yz hyz

theorem length_walkToRoot : {T : OTree} → (v : Pos T) → (walkToRoot v).length = v.depth
  | _, .root => rfl
  | _, .child _ .root => rfl
  | _, .child i (.child j q) => by
    simp only [walkToRoot, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_map]
    rw [length_walkToRoot (.child j q)]
    change (Pos.child j q).depth + 1 = (Pos.child j q).depth + 1
    rfl

private theorem depth_le_add_walk_length {T : OTree} {a b : Pos T}
    (w : T.toSimpleGraph.Walk a b) : b.depth ≤ a.depth + w.length := by
  induction w with
  | nil => omega
  | cons h _ ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rcases (toSimpleGraph_adj T _ _).mp h with h | h
    · have := depth_eq_of_isChild h; omega
    · have := depth_eq_of_isChild h; omega

theorem dist_root_eq_depth (T : OTree) (v : Pos T) :
    T.toSimpleGraph.dist .root v = v.depth := by
  have hle : T.toSimpleGraph.dist .root v ≤ v.depth := by
    rw [← length_walkToRoot v, ← SimpleGraph.Walk.length_reverse]
    exact SimpleGraph.dist_le (walkToRoot v).reverse
  have hge := depth_le_add_walk_length (T.isTree_toSimpleGraph.uniquePath .root v)
  rw [T.isTree_toSimpleGraph.uniquePath_length_eq_dist, Pos.depth_root, zero_add] at hge
  omega

theorem isChild_toSimpleGraph_iff (T : OTree) {u v : Pos T} :
    T.isTree_toSimpleGraph.IsChild .root u v ↔ IsChild u v := by
  rw [T.isTree_toSimpleGraph.isChild_iff_adj_and_dist_eq, toSimpleGraph_adj,
    dist_root_eq_depth, dist_root_eq_depth]
  constructor
  · rintro ⟨h | h, hd⟩
    · exact h
    · have := depth_eq_of_isChild h; omega
  · intro h
    exact ⟨Or.inl h, depth_eq_of_isChild h⟩

private theorem exists_depth_eq_height (S : OTree) : ∃ v : Pos S, v.depth = S.height := by
  match S with
  | .node [] => exact ⟨.root, by rw [Pos.depth_root, ← leaf_eq_node_nil, height_leaf]⟩
  | .node (c :: cs) =>
    rw [height_node_of_ne_nil (List.cons_ne_nil c cs)]
    have hmapne : (c :: cs).map height ≠ [] := by simp
    obtain ⟨m, hm, hmeq⟩ := exists_eq_listMax hmapne
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hsz : (c :: cs)[i].size < 1 + (c.size + (cs.map size).sum) := by
      simpa [size_node] using size_child_lt ht
    let idx : Fin (OTree.node (c :: cs)).children.length := ⟨i, hi⟩
    have hchild : (OTree.node (c :: cs)).children[idx] = (c :: cs)[i] := rfl
    obtain ⟨p, hp⟩ := exists_depth_eq_height (OTree.node (c :: cs)).children[idx]
    refine ⟨Pos.child (T := .node (c :: cs)) idx p, ?_⟩
    rw [Pos.depth_child, hp, hchild, hmeq]
    omega
termination_by S.size

theorem height_toSimpleGraph (T : OTree) :
    T.isTree_toSimpleGraph.height .root = T.height := by
  rw [T.isTree_toSimpleGraph.height_def]
  apply le_antisymm
  · refine Finset.sup_le fun v _ => ?_
    rw [SimpleGraph.vertexLength_def, dist_root_eq_depth]
    exact depth_le_height v
  · obtain ⟨v, hv⟩ := exists_depth_eq_height T
    rw [← hv, ← dist_root_eq_depth, ← SimpleGraph.vertexLength_def]
    exact Finset.le_sup (Finset.mem_univ v)

/-- Equivalence between `Fin T.children.length` and the first-level children of `T.toSimpleGraph`.
-/
noncomputable def firstLevelEquiv (T : OTree) :
    Fin T.children.length ≃ T.isTree_toSimpleGraph.children .root .root where
  toFun i := ⟨.child i .root, (isChild_toSimpleGraph_iff T).mpr (.rootChild i)⟩
  invFun u := match h : u.1 with
    | .child i .root => i
    | .root => False.elim <| by
        have hch := (isChild_toSimpleGraph_iff T).mp u.2
        rw [h] at hch
        cases hch
    | .child _ (.child _ _) => False.elim <| by
        have hch := (isChild_toSimpleGraph_iff T).mp u.2
        rw [h] at hch
        cases hch
  left_inv _ := rfl
  right_inv u := by
    rcases u with ⟨v, hv⟩
    have hch := (isChild_toSimpleGraph_iff T).mp hv
    cases v with
    | root => cases hch
    | child i p =>
      cases p with
      | root => rfl
      | child _ _ => cases hch

@[simp] theorem firstLevelEquiv_apply_val (T : OTree) (i : Fin T.children.length) :
    (firstLevelEquiv T i).1 = Pos.child i .root := by rfl

/-- Canonical rooted isomorphism between `T.children[i].toSimpleGraph` and the sector subtree at
`.child i .root` in `T.toSimpleGraph`. -/
noncomputable def sectorIsoChild (T : OTree) (i : Fin T.children.length) :
    SimpleGraph.TreeRootedIso T.children[i].isTree_toSimpleGraph .root
      (T.isTree_toSimpleGraph.isTree_sectorGraph .root (.child i .root))
      (T.isTree_toSimpleGraph.sectorRoot .root (.child i .root)) := by
  have hmem : ∀ p : Pos T.children[i],
      Pos.child i p ∈ T.isTree_toSimpleGraph.sector .root (.child i .root) := by
    intro p
    rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
    rw [dist_root_eq_depth, dist_root_eq_depth]
    simp only [Pos.depth_child, Pos.depth_root, zero_add]
    have hle : T.toSimpleGraph.dist (.child i .root) (.child i p) ≤ p.depth := by
      let f : T.children[i].toSimpleGraph →g T.toSimpleGraph :=
        ⟨Pos.child i, fun h => by
          rw [toSimpleGraph_adj] at h ⊢
          exact h.elim (fun h' => Or.inl (.step i h')) (fun h' => Or.inr (.step i h'))⟩
      let hw := (walkToRoot p).reverse.map f
      have hlen : hw.length = p.depth := by
        simp [hw, length_walkToRoot]
      exact hlen ▸ SimpleGraph.dist_le hw
    have htri := T.isTree_toSimpleGraph.connected.dist_triangle
      (u := .root) (v := .child i .root) (w := .child i p)
    rw [dist_root_eq_depth, dist_root_eq_depth] at htri
    simp only [Pos.depth_child, Pos.depth_root] at htri
    omega
  have honly : ∀ v : Pos T,
      v ∈ T.isTree_toSimpleGraph.sector .root (.child i .root) →
      ∃ p : Pos T.children[i], v = .child i p := by
    intro v hv
    rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq] at hv
    cases v with
    | root =>
      rw [dist_root_eq_depth, dist_root_eq_depth] at hv
      simp at hv
    | child j q =>
      by_cases hij : j = i
      · subst hij; exact ⟨q, rfl⟩
      · exfalso
        have hge : ∀ (a b : Pos T) (w : T.toSimpleGraph.Walk a b),
            (∃ p, a = .child i p) → (∀ p, b ≠ .child i p) →
            a.depth + b.depth ≤ w.length := by
          intro a b w ha hb
          induction w with
          | nil =>
            obtain ⟨p, rfl⟩ := ha
            exact absurd rfl (hb p)
          | @cons x y z hxy rest ih =>
            obtain ⟨p, rfl⟩ := ha
            cases y with
            | root =>
              have h1 := depth_le_add_walk_length rest
              have h2 : (Pos.child i p).depth = 1 := by
                rcases (toSimpleGraph_adj T _ _).mp hxy with h | h
                · cases h
                · cases h; rfl
              simp only [SimpleGraph.Walk.length_cons, Pos.depth_root, zero_add] at h1 ⊢
              omega
            | child k r =>
              have hki : k = i := by
                rcases (toSimpleGraph_adj T _ _).mp hxy with h | h
                · cases h; rfl
                · cases h; rfl
              subst k
              have ih' := ih ⟨r, rfl⟩ hb
              have hstep : (Pos.child i p).depth ≤ (Pos.child i r).depth + 1 := by
                rcases (toSimpleGraph_adj T _ _).mp hxy with h | h <;>
                  (have := depth_eq_of_isChild h; omega)
              simp only [SimpleGraph.Walk.length_cons]
              omega
        have hlb := hge (.child i .root) (.child j q)
          (T.isTree_toSimpleGraph.uniquePath (.child i .root) (.child j q))
          ⟨.root, rfl⟩ (fun p heq => hij (by injection heq))
        rw [SimpleGraph.IsTree.uniquePath_length_eq_dist] at hlb
        rw [dist_root_eq_depth, dist_root_eq_depth] at hv
        simp only [Pos.depth_child, Pos.depth_root] at hlb hv
        omega
  refine SimpleGraph.TreeRootedIso.ofBijectiveHom
    ⟨fun p => ⟨.child i p, hmem p⟩, Subtype.ext rfl, fun h => ?_⟩ ⟨?_, ?_⟩
  · rw [SimpleGraph.IsTree.isChild_sectorGraph_iff]
    exact (isChild_toSimpleGraph_iff T).mpr
      (.step i ((isChild_toSimpleGraph_iff T.children[i]).mp h))
  · intro p q hpq
    have hval := congrArg Subtype.val hpq
    injection hval
  · rintro ⟨v, hv⟩
    obtain ⟨p, rfl⟩ := honly v hv
    exact ⟨p, Subtype.ext rfl⟩

/-- Inductive isomorphism `OTree.Iso` coincides with `SimpleGraph.TreeRootedIso` on the induced
rooted trees (`main.tex:153`). -/
theorem iso_iff_nonempty_treeRootedIso (T₁ T₂ : OTree) :
    T₁.Iso T₂ ↔ Nonempty (SimpleGraph.TreeRootedIso
      T₁.isTree_toSimpleGraph .root T₂.isTree_toSimpleGraph .root) := by
  constructor
  · intro hiso
    induction hiso with
    | @node cs₁ cs₂ e _ ih =>
      let e₁ := (firstLevelEquiv (.node cs₁)).symm.trans (e.trans (firstLevelEquiv (.node cs₂)))
      refine ⟨SimpleGraph.TreeRootedIso.mkFirstLevel e₁ fun u => ?_⟩
      let i : Fin cs₁.length := (firstLevelEquiv (.node cs₁)).symm u
      have hu : u = firstLevelEquiv (.node cs₁) i := (Equiv.apply_symm_apply _ u).symm
      have heu : e₁ u = firstLevelEquiv (.node cs₂) (e i) := rfl
      have hcast1 : u.1 = Pos.child (T := .node cs₁) i .root := congrArg Subtype.val hu
      have hcast2 : (e₁ u).1 = Pos.child (T := .node cs₂) (e i) .root := congrArg Subtype.val heu
      exact (SimpleGraph.TreeRootedIso.castSector hcast1).trans
        ((sectorIsoChild (.node cs₁) i).symm.trans
          ((Classical.choice (ih i)).trans
            ((sectorIsoChild (.node cs₂) (e i)).trans
              (SimpleGraph.TreeRootedIso.castSector hcast2.symm))))
  · rintro ⟨φ⟩
    match T₁, T₂ with
    | .node cs₁, .node cs₂ =>
      let eChild : (OTree.node cs₁).isTree_toSimpleGraph.children .root .root ≃
          (OTree.node cs₂).isTree_toSimpleGraph.children .root .root :=
        { toFun := fun u => ⟨φ u.1, by simpa using φ.map_isChild_iff.mpr u.2⟩
          invFun := fun v => ⟨φ.symm v.1, by
            have := φ.symm.map_isChild_iff.mpr v.2
            simpa using this⟩
          left_inv := fun u => Subtype.ext (φ.symm_apply_apply u.1)
          right_inv := fun v => Subtype.ext (φ.apply_symm_apply v.1) }
      let e : Fin cs₁.length ≃ Fin cs₂.length :=
        (firstLevelEquiv (.node cs₁)).trans (eChild.trans (firstLevelEquiv (.node cs₂)).symm)
      refine .node e fun i => ?_
      have h1 : cs₁[i.1].size < (OTree.node cs₁).size := size_child_lt (List.getElem_mem i.2)
      have h2 : cs₂[(e i).1].size < (OTree.node cs₂).size :=
        size_child_lt (List.getElem_mem (e i).2)
      have hsz : cs₁[i.1].size + cs₂[(e i).1].size <
          1 + (cs₁.map size).sum + (1 + (cs₂.map size).sum) := by
        simp only [size_node] at h1 h2
        omega
      have hphi_child : φ (Pos.child (T := .node cs₁) i .root) =
          Pos.child (T := .node cs₂) (e i) .root := by
        have h1 := congrArg Subtype.val
          ((firstLevelEquiv (.node cs₂)).apply_symm_apply (eChild (firstLevelEquiv (.node cs₁) i)))
        exact h1.symm
      have hsec : SimpleGraph.TreeRootedIso cs₁[i].isTree_toSimpleGraph .root
          cs₂[e i].isTree_toSimpleGraph .root :=
        (sectorIsoChild (.node cs₁) i).trans
          ((φ.restrictSector (Pos.child (T := .node cs₁) i .root)).trans
            ((SimpleGraph.TreeRootedIso.castSector hphi_child).trans
              (sectorIsoChild (.node cs₂) (e i)).symm))
      exact (iso_iff_nonempty_treeRootedIso cs₁[i] cs₂[e i]).mpr ⟨hsec⟩
termination_by T₁.size + T₂.size

/-- A concrete finite rooted simple-graph tree on `Fin n` (`main.tex:151`). -/
structure FinRootedTree where
  /-- Number of vertices. -/
  n : ℕ
  /-- Underlying simple graph. -/
  graph : SimpleGraph (Fin n)
  /-- Proof that `graph` is a tree. -/
  isTree : graph.IsTree
  /-- Distinguished root vertex. -/
  root : Fin n

/-- Tree isomorphism relation on `FinRootedTree` via `SimpleGraph.TreeRootedIso`. -/
@[expose] def FinRootedTree.isoSetoid : Setoid FinRootedTree where
  r T₁ T₂ := Nonempty (SimpleGraph.TreeRootedIso T₁.isTree T₁.root T₂.isTree T₂.root)
  iseqv :=
    ⟨fun T => ⟨SimpleGraph.TreeRootedIso.refl T.isTree T.root⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Convert a finite rooted simple-graph tree `(G, hG, o)` recursively into an `OTree`. -/
noncomputable def ofSimpleGraphTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : OTree := by
  classical
  let ch : List (hG.children o o) := (Finset.univ : Finset (hG.children o o)).toList
  exact .node ((List.finRange ch.length).map fun (j : Fin ch.length) =>
    have hcard_lt : (Finset.filter (· ∈ hG.sector o ch[j].1) Finset.univ).card <
        Fintype.card V := by
      simpa [Fintype.card_subtype] using hG.sectorGraph_card_lt ch[j].2.ne_root
    ofSimpleGraphTree (hG.isTree_sectorGraph o ch[j].1) (hG.sectorRoot o ch[j].1))
termination_by Fintype.card V

/-- The `OTree` obtained from `(G, hG, o)` is rooted-tree isomorphic to `(G, hG, o)`. -/
theorem nonempty_treeRootedIso_ofSimpleGraphTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    Nonempty (SimpleGraph.TreeRootedIso
      (ofSimpleGraphTree hG o).isTree_toSimpleGraph .root hG o) := by
  classical
  set ch : List (hG.children o o) := (Finset.univ : Finset (hG.children o o)).toList
  have hnd : ch.Nodup := Finset.nodup_toList _
  have hmem : ∀ u : hG.children o o, u ∈ ch := fun u => Finset.mem_toList.mpr (Finset.mem_univ u)
  let cs : List OTree := (List.finRange ch.length).map fun (j : Fin ch.length) =>
    ofSimpleGraphTree (hG.isTree_sectorGraph o ch[j].1) (hG.sectorRoot o ch[j].1)
  have htree_eq : ofSimpleGraphTree hG o = .node cs := by
    conv_lhs => unfold ofSimpleGraphTree
  rw [htree_eq]
  have hlen : cs.length = ch.length := by simp [cs]
  let eCh : Fin cs.length ≃ hG.children o o :=
    { toFun := fun i => ch[i.1]'(hlen ▸ i.2)
      invFun := fun u => ⟨ch.idxOf u, hlen ▸ List.idxOf_lt_length_of_mem (hmem u)⟩
      left_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hnd i.1 (hlen ▸ i.2))
      right_inv := fun u => List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem u)) }
  let e₁ := (firstLevelEquiv (.node cs)).symm.trans eCh
  refine ⟨SimpleGraph.TreeRootedIso.mkFirstLevel e₁ fun u => ?_⟩
  let i : Fin cs.length := (firstLevelEquiv (.node cs)).symm u
  have hu : u.1 = Pos.child (T := .node cs) i .root :=
    (congrArg Subtype.val ((firstLevelEquiv (.node cs)).apply_symm_apply u)).symm.trans
      (firstLevelEquiv_apply_val (.node cs) i)
  have hcs_i : cs[i] = ofSimpleGraphTree (hG.isTree_sectorGraph o (e₁ u).1)
      (hG.sectorRoot o (e₁ u).1) := by
    have hcongr : ∀ {a b : hG.children o o}, a = b →
        ofSimpleGraphTree (hG.isTree_sectorGraph o a.1) (hG.sectorRoot o a.1) =
          ofSimpleGraphTree (hG.isTree_sectorGraph o b.1) (hG.sectorRoot o b.1) := by
      rintro a _ rfl; rfl
    change cs[i.1] = ofSimpleGraphTree (hG.isTree_sectorGraph o (e₁ u).1) (hG.sectorRoot o (e₁ u).1)
    simp only [cs, List.getElem_map]
    exact hcongr (by simp [e₁, i, eCh]; rfl)
  have hih := nonempty_treeRootedIso_ofSimpleGraphTree
    (hG.isTree_sectorGraph o (e₁ u).1) (hG.sectorRoot o (e₁ u).1)
  have hcastTree : SimpleGraph.TreeRootedIso cs[i].isTree_toSimpleGraph .root
      (ofSimpleGraphTree (hG.isTree_sectorGraph o (e₁ u).1)
        (hG.sectorRoot o (e₁ u).1)).isTree_toSimpleGraph .root :=
    hcs_i ▸ SimpleGraph.TreeRootedIso.refl cs[i].isTree_toSimpleGraph .root
  exact (SimpleGraph.TreeRootedIso.castSector hu).trans
    ((sectorIsoChild (.node cs) i).symm.trans (hcastTree.trans (Classical.choice hih)))
termination_by Fintype.card V
decreasing_by
  classical
  exact hG.sectorGraph_card_lt (e₁ u).2.ne_root

private theorem isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  have : Nonempty W := ⟨e (Classical.choice hG.connected.nonempty)⟩
  refine ⟨⟨fun u v => ?_⟩, fun v c hc => ?_⟩
  · have ⟨w⟩ := hG.connected (e.symm u) (e.symm v)
    have w' : H.Walk (e (e.symm u)) (e (e.symm v)) := w.map e.toHom
    rw [e.apply_symm_apply, e.apply_symm_apply] at w'
    exact ⟨w'⟩
  · exact hG.isAcyclic (c.map e.symm.toHom) (hc.map e.symm.injective)

/-- Convert an `OTree` to a `FinRootedTree` by indexing its vertices by `Fin T.size`. -/
noncomputable def toFinRootedTree (T : OTree) : FinRootedTree := by
  let e : Pos T ≃ Fin T.size := (Fintype.equivFin (Pos T)).trans (finCongr T.card_pos_eq_size)
  let G : SimpleGraph (Fin T.size) := SimpleGraph.comap e.symm T.toSimpleGraph
  have hiso : T.toSimpleGraph ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [G] }
  exact ⟨T.size, G, isTree_of_iso hiso T.isTree_toSimpleGraph, e .root⟩

theorem nonempty_treeRootedIso_toFinRootedTree (T : OTree) :
    Nonempty (SimpleGraph.TreeRootedIso T.isTree_toSimpleGraph .root
      T.toFinRootedTree.isTree T.toFinRootedTree.root) := by
  let e : Pos T ≃ Fin T.size := (Fintype.equivFin (Pos T)).trans (finCongr T.card_pos_eq_size)
  refine ⟨⟨⟨e, ?_⟩, rfl⟩⟩
  intro u v
  change T.toSimpleGraph.Adj (e.symm (e u)) (e.symm (e v)) ↔ T.toSimpleGraph.Adj u v
  simp

end OTree

namespace UnorderedTree

/-- Canonical equivalence identifying `UnorderedTree` with the quotient of finite rooted
`SimpleGraph.IsTree`s (`FinRootedTree`) modulo `SimpleGraph.TreeRootedIso` (`main.tex:154`). -/
noncomputable def equivFinRootedTreeQuot :
    UnorderedTree ≃ Quotient OTree.FinRootedTree.isoSetoid where
  toFun := Quotient.lift (fun T => Quotient.mk OTree.FinRootedTree.isoSetoid T.toFinRootedTree)
    fun T₁ T₂ h => Quotient.sound <| by
      obtain ⟨e⟩ := (OTree.iso_iff_nonempty_treeRootedIso T₁ T₂).mp h
      obtain ⟨e₁⟩ := T₁.nonempty_treeRootedIso_toFinRootedTree
      obtain ⟨e₂⟩ := T₂.nonempty_treeRootedIso_toFinRootedTree
      exact ⟨e₁.symm.trans (e.trans e₂)⟩
  invFun := Quotient.lift
    (fun F => Quotient.mk OTree.isoSetoid (OTree.ofSimpleGraphTree F.isTree F.root))
    fun F₁ F₂ ⟨e⟩ => Quotient.sound <| by
      change OTree.Iso _ _
      rw [OTree.iso_iff_nonempty_treeRootedIso]
      obtain ⟨e₁⟩ := OTree.nonempty_treeRootedIso_ofSimpleGraphTree F₁.isTree F₁.root
      obtain ⟨e₂⟩ := OTree.nonempty_treeRootedIso_ofSimpleGraphTree F₂.isTree F₂.root
      exact ⟨e₁.trans (e.trans e₂.symm)⟩
  left_inv := Quotient.ind fun T => Quotient.sound <| by
    change OTree.Iso _ _
    rw [OTree.iso_iff_nonempty_treeRootedIso]
    obtain ⟨e₁⟩ := OTree.nonempty_treeRootedIso_ofSimpleGraphTree
      T.toFinRootedTree.isTree T.toFinRootedTree.root
    obtain ⟨e₂⟩ := T.nonempty_treeRootedIso_toFinRootedTree
    exact ⟨e₁.trans e₂.symm⟩
  right_inv := Quotient.ind fun F => Quotient.sound <| by
    obtain ⟨e₁⟩ := (OTree.ofSimpleGraphTree F.isTree F.root).nonempty_treeRootedIso_toFinRootedTree
    obtain ⟨e₂⟩ := OTree.nonempty_treeRootedIso_ofSimpleGraphTree F.isTree F.root
    exact ⟨e₁.symm.trans e₂⟩

end UnorderedTree

end Papers.arxiv_2308_10861
