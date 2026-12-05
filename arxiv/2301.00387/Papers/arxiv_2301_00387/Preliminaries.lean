module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Dhannya, N. S. Narayanaswamy, K. K.
   Nisha, "Exactly Hittable Interval Graphs", arXiv:2301.00387,
   https://arxiv.org/abs/2301.00387, DOI: https://doi.org/10.46298/dmtcs.10762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00387.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree

import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Order

/-!
# Preliminaries for "Exactly Hittable Interval Graphs" (`arXiv:2301.00387`)

This module proves the foundational results of Section 1, Section 1.1, and the opening of
Section 3 of `arXiv:2301.00387`:

* **Observation 1 (`obs:UGEHH`)**:
  - `obs_simpleGraph_exactlyHittable_hypergraph`: Every simple undirected graph is isomorphic to
    the intersection graph of an exactly hittable hypergraph.
  - `obs_connected_chordal_exactlyHittable_subtreeModel`: Every finite connected chordal graph
    admits an exactly hittable subtree intersection model on a tree.
* **Gilmore–Hoffman Theorem (`thm:linord`)**:
  - `gilmore_hoffman_clique_ordering` and `isIntervalGraph_iff_exists_cliqueOrdering`: A finite
    simple graph is an interval graph iff its maximal cliques admit a consecutive-ones linear
    ordering.
* **Observation (`obs:imp1`) — Twin deduplication**:
  - `twin_deduplication_preserves_ehig`: Deduplicating vertices sharing the same maximal-clique
    interval preserves `IsExactlyHittableIntervalGraph`.
* **Ordered clique-partition characterization of `EHIG`**:
  - `hasOrderedCliquePartition_of_linearOrderIntervalModel`: Any finite graph admitting an
    exactly hittable order-convex interval model over an arbitrary linear order admits an
    ordered clique partition.
  - `ehig_iff_hasOrderedCliquePartition`: For any finite interval graph, `EHIG` is equivalent to
    admitting an ordered clique partition.
-/

public section

namespace Papers.arxiv_2301_00387

open SimpleGraph

universe u

/-! ### 1. Observation 1 (`obs:UGEHH`, `main.tex:45-48`, proof `L250-255`) -/

section ObservationOne

variable {V : Type u}

/-- The hyperedge associated to vertex `v` in Harary's modified intersection model: `v` itself
together with all edges of `G` incident to `v`. -/
def incidentHyperedge (G : SimpleGraph V) (v : V) : Set (V ⊕ Sym2 V) :=
  {Sum.inl v} ∪ {x | ∃ e ∈ G.edgeSet, v ∈ e ∧ x = Sum.inr e}

/-- Harary's modified hypergraph for a simple graph `G` (`main.tex:252`). -/
def hararyExactHypergraph (G : SimpleGraph V) : Hypergraph (V ⊕ Sym2 V) where
  vertexSet := Set.univ
  edgeSet := Set.range (incidentHyperedge G)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma incidentHyperedge_injective (G : SimpleGraph V) :
    Function.Injective (incidentHyperedge G) := by
  intro u v h
  have hu : Sum.inl u ∈ incidentHyperedge G u := Or.inl rfl
  rw [h] at hu
  rcases hu with hu | ⟨e, _, _, hcontra⟩
  · exact Sum.inl.inj hu
  · exact absurd hcontra (by simp)

/-- **Observation 1, Part 1 (`obs:UGEHH`, `main.tex:45-48`)**: Every simple undirected graph `G`
is isomorphic to the intersection graph of an exactly hittable hypergraph. -/
theorem obs_simpleGraph_exactlyHittable_hypergraph (G : SimpleGraph V) :
    ∃ (α : Type u) (H : Hypergraph α),
      HypergraphIsExactlyHittable H ∧ Nonempty (G ≃g hypergraphIntersectionGraph H) := by
  refine ⟨V ⊕ Sym2 V, hararyExactHypergraph G, ?_, ?_⟩
  · rw [hypergraphIsExactlyHittable_iff]
    refine ⟨Set.range Sum.inl, ?_⟩
    rw [hypergraphIsExactHittingSet_iff]
    refine ⟨Set.subset_univ _, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine ⟨Sum.inl v, ⟨Or.inl rfl, ⟨v, rfl⟩⟩, ?_⟩
    rintro y ⟨hyE, ⟨w, rfl⟩⟩
    rcases hyE with h | ⟨e, _, _, hcontra⟩
    · exact h
    · exact absurd hcontra (by simp)
  · let eFun : V ≃ (hararyExactHypergraph G).edgeSet :=
      Equiv.ofBijective (fun v ↦ ⟨incidentHyperedge G v, ⟨v, rfl⟩⟩)
        ⟨fun u v h ↦ incidentHyperedge_injective G (congrArg Subtype.val h),
         fun ⟨_, ⟨v, hv⟩⟩ ↦ ⟨v, Subtype.ext hv⟩⟩
    refine ⟨{ toEquiv := eFun, map_rel_iff' := ?_ }⟩
    intro u v
    rw [hypergraphIntersectionGraph_adj]
    change (eFun u ≠ eFun v ∧ (incidentHyperedge G u ∩ incidentHyperedge G v).Nonempty) ↔ G.Adj u v
    constructor
    · rintro ⟨hne, x, hxu, hxv⟩
      have huv : u ≠ v := fun h ↦ hne (by simp [h])
      rcases hxu with rfl | ⟨e, he, hue, rfl⟩
      · rcases hxv with h | ⟨e, _, _, hcontra⟩
        · exact absurd (Sum.inl.inj h) huv
        · exact absurd hcontra (by simp)
      · rcases hxv with hcontra | ⟨e', _, hve', heq⟩
        · exact absurd hcontra (by simp)
        · have hee' : e = e' := Sum.inr.inj heq
          subst hee'
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hue hve'
            rcases hue with rfl | rfl <;> rcases hve' with rfl | rfl
            · exact absurd rfl huv
            · exact he
            · exact he.symm
            · exact absurd rfl huv
    · intro hadj
      refine ⟨fun h ↦ hadj.ne (eFun.injective h), Sum.inr s(u, v),
        Or.inr ⟨s(u, v), hadj, Sym2.mem_mk_left u v, rfl⟩,
        Or.inr ⟨s(u, v), hadj, Sym2.mem_mk_right u v, rfl⟩⟩

private def augmentTree {I : Type*} (T : SimpleGraph I) (anchor : V → I) :
    SimpleGraph (I ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inl j => T.Adj i j
    | Sum.inl i, Sum.inr v => i = anchor v
    | Sum.inr v, Sum.inl i => i = anchor v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact T.loopless.irrefl _ h
    · exact h⟩

private lemma augmentTree_connected {I : Type*} {T : SimpleGraph I} (hT : T.Connected)
    (anchor : V → I) : (augmentTree T anchor).Connected := by
  have : Nonempty I := hT.nonempty
  have : Nonempty (I ⊕ V) := ⟨Sum.inl (Classical.arbitrary I)⟩
  have liftWalk : ∀ {i j : I}, T.Walk i j → (augmentTree T anchor).Walk (Sum.inl i) (Sum.inl j) :=
    fun p ↦ p.map { toFun := Sum.inl, map_rel' := fun h ↦ h }
  refine ⟨fun x y ↦ ?_⟩
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      obtain ⟨p⟩ := hT i j
      exact ⟨liftWalk p⟩
    | inr v =>
      obtain ⟨p⟩ := hT i (anchor v)
      have hlast : (augmentTree T anchor).Adj (Sum.inl (anchor v)) (Sum.inr v) := rfl
      exact ⟨(liftWalk p).concat hlast⟩
  | inr u =>
    have hstep : (augmentTree T anchor).Adj (Sum.inr u) (Sum.inl (anchor u)) := rfl
    cases y with
    | inl j =>
      obtain ⟨p⟩ := hT (anchor u) j
      exact ⟨Walk.cons hstep (liftWalk p)⟩
    | inr v =>
      obtain ⟨p⟩ := hT (anchor u) (anchor v)
      exact ⟨Walk.cons hstep ((liftWalk p).concat
        (rfl : (augmentTree T anchor).Adj (Sum.inl (anchor v)) (Sum.inr v)))⟩

private def pullAugmentWalk {I : Type*} {T : SimpleGraph I} {anchor : V → I} :
    ∀ {x y : I ⊕ V} (p : (augmentTree T anchor).Walk x y)
      {a b : I} (_ : x = Sum.inl a) (_ : y = Sum.inl b),
      (∀ w ∈ p.support, ∃ j : I, w = Sum.inl j) → T.Walk a b
  | _, _, .nil, a, b, ha, hb, _ => by
    have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
    subst hab; exact .nil
  | _, _, .cons (v := Sum.inl k) hadj rest, a, b, ha, hb, hp => by
    subst ha
    exact .cons hadj (pullAugmentWalk rest rfl hb (fun w hw ↦ hp w (List.mem_cons_of_mem _ hw)))
  | _, _, .cons (v := Sum.inr v) _ _, _, _, _, _, hp =>
    False.elim (by
      obtain ⟨j, hj⟩ := hp (Sum.inr v) (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      exact Sum.inr_ne_inl hj)

private lemma pullAugmentWalk_edges {I : Type*} {T : SimpleGraph I} {anchor : V → I}
    {x y : I ⊕ V} (p : (augmentTree T anchor).Walk x y)
    {a b : I} (ha : x = Sum.inl a) (hb : y = Sum.inl b)
    (hp : ∀ w ∈ p.support, ∃ j : I, w = Sum.inl j) :
    (pullAugmentWalk p ha hb hp).edges.map (Sym2.map Sum.inl) = p.edges := by
  induction p generalizing a b with
  | nil =>
    have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
    subst hab; subst ha; rfl
  | @cons u v w hadj rest ih =>
    subst ha
    cases v with
    | inr r =>
      obtain ⟨j, hj⟩ := hp (Sum.inr r) (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      exact absurd hj (by simp)
    | inl k =>
      simp only [pullAugmentWalk, Walk.edges_cons]
      exact congrArg (s(Sum.inl a, Sum.inl k) :: ·)
        (ih rfl hb (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)))

private lemma pullAugmentWalk_support {I : Type*} {T : SimpleGraph I} {anchor : V → I}
    {x y : I ⊕ V} (p : (augmentTree T anchor).Walk x y)
    {a b : I} (ha : x = Sum.inl a) (hb : y = Sum.inl b)
    (hp : ∀ w ∈ p.support, ∃ j : I, w = Sum.inl j) :
    (pullAugmentWalk p ha hb hp).support.map Sum.inl = p.support := by
  induction p generalizing a b with
  | nil =>
    have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
    subst hab; subst ha; rfl
  | @cons u v w hadj rest ih =>
    subst ha
    cases v with
    | inr r =>
      obtain ⟨j, hj⟩ := hp (Sum.inr r) (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      exact absurd hj (by simp)
    | inl k =>
      simp only [pullAugmentWalk, Walk.support_cons]
      exact congrArg (Sum.inl a :: ·)
        (ih rfl hb (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)))

private lemma augmentTree_isAcyclic {I : Type*} {T : SimpleGraph I} (hT : T.IsAcyclic)
    (anchor : V → I) : (augmentTree T anchor).IsAcyclic := by
  classical
  intro x c hc
  have hno_inr : ∀ v : V, Sum.inr v ∉ c.support := by
    intro v hv
    have hc_rot : (c.rotate (Sum.inr v) hv).IsCycle := hc.rotate hv
    generalize hrot : c.rotate (Sum.inr v) hv = r at hc_rot
    cases r with
    | nil => exact hc_rot.ne_nil rfl
    | cons hadj1 tail1 =>
      cases tail1 with
      | nil => exact hadj1.ne rfl
      | cons hadj2 tail2 =>
        rename_i y z
        cases y with
        | inr w => exact hadj1
        | inl i =>
          have hi : i = anchor v := hadj1
          have hpen_adj : (augmentTree T anchor).Adj
              (Walk.cons hadj1 (Walk.cons hadj2 tail2)).penultimate (Sum.inr v) :=
            Walk.adj_penultimate (by simp)
          have hpen_eq : (Walk.cons hadj1 (Walk.cons hadj2 tail2)).penultimate = Sum.inl i := by
            cases hpen : (Walk.cons hadj1 (Walk.cons hadj2 tail2)).penultimate with
            | inr w =>
              rw [hpen] at hpen_adj
              exact hpen_adj.elim
            | inl j =>
              rw [hpen] at hpen_adj
              exact congrArg Sum.inl (hpen_adj.trans hi.symm)
          have h3 : 3 ≤ (Walk.cons hadj1 (Walk.cons hadj2 tail2)).length := hc_rot.three_le_length
          cases tail2 with
          | nil =>
            simp only [Walk.length_cons, Walk.length_nil] at h3; omega
          | cons hadj3 tail3 =>
            have hpen_in : (Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 tail3))).penultimate ∈
                (Walk.cons hadj3 tail3).support := by
              have hval : (Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 tail3))).penultimate =
                  (Walk.cons hadj3 tail3).getVert tail3.length := by
                simp [Walk.penultimate, Walk.length_cons]
              rw [hval]
              exact Walk.getVert_mem_support _ _
            rw [hpen_eq] at hpen_in
            have hnd := hc_rot.support_nodup
            rw [Walk.support_cons, List.tail_cons, Walk.support_cons] at hnd
            exact (List.nodup_cons.mp hnd).1 hpen_in
  cases x with
  | inr v => exact hno_inr v (Walk.start_mem_support c)
  | inl i =>
    have hall : ∀ w ∈ c.support, ∃ j : I, w = Sum.inl j := by
      intro w hw
      cases w with
      | inl j => exact ⟨j, rfl⟩
      | inr v => exact absurd hw (hno_inr v)
    let c' : T.Walk i i := pullAugmentWalk c rfl rfl hall
    have hedges := pullAugmentWalk_edges c rfl rfl hall
    have hsupp := pullAugmentWalk_support c rfl rfl hall
    have hc' : c'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have hnd := hc.edges_nodup
        rw [← hedges] at hnd
        exact List.Nodup.of_map _ hnd
      · intro hnil
        have hnil' : c.edges = [] := by
          rw [← hedges]; simp [c', hnil]
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hnil'
      · have hnd := hc.support_nodup
        have htail : c'.support.tail.map Sum.inl = c.support.tail := by
          rw [← hsupp, List.map_tail]
        rw [← htail] at hnd
        exact List.Nodup.of_map _ hnd
    exact hT c' hc'

/-- **Observation 1, Part 2 (`obs:UGEHH`, `main.tex:47-48`, proof `L254`)**: Every finite connected
chordal graph is the intersection graph of an exactly hittable set of subtrees of a tree. -/
theorem obs_connected_chordal_exactlyHittable_subtreeModel [Finite V] {G : SimpleGraph V}
    (_hconn : G.Connected) (hchord : G.IsChordal) :
    ∃ (I : Type u) (T : SimpleGraph I) (S : V → T.Subgraph),
      SubtreeModelIsExactlyHittable G S := by
  classical
  obtain ⟨n, T₀, bag₀, hJT₀⟩ := hchord.exists_isJunctionTree
  let eLift : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
  let T : SimpleGraph (ULift.{u} (Fin n)) := T₀.comap eLift
  let isoT : T ≃g T₀ := { toEquiv := eLift, map_rel_iff' := Iff.rfl }
  let bag : ULift.{u} (Fin n) → Set V := bag₀ ∘ eLift
  have hTD : G.IsTreeDecomposition T bag := hJT₀.isTreeDecomposition.comap_treeIso isoT
  have hT_tree : T.IsTree := isoT.isTree_iff.mpr hJT₀.isTree
  let anchor : V → ULift.{u} (Fin n) := fun v ↦ Classical.choose (hTD.exists_mem_of_vertex v)
  have hanchor : ∀ v : V, v ∈ bag (anchor v) :=
    fun v ↦ Classical.choose_spec (hTD.exists_mem_of_vertex v)
  let T' : SimpleGraph (ULift.{u} (Fin n) ⊕ V) := augmentTree T anchor
  have hT'_tree : T'.IsTree :=
    ⟨augmentTree_connected hT_tree.connected anchor,
     augmentTree_isAcyclic hT_tree.isAcyclic anchor⟩
  let vertsOf : V → Set (ULift.{u} (Fin n) ⊕ V) :=
    fun v ↦ (Sum.inl '' {i | v ∈ bag i}) ∪ {Sum.inr v}
  let S : V → T'.Subgraph := fun v ↦ (⊤ : T'.Subgraph).induce (vertsOf v)
  refine ⟨ULift.{u} (Fin n) ⊕ V, T', S, ?_⟩
  rw [subtreeModelIsExactlyHittable_iff, SimpleGraph.isSubtreeModel_iff]
  refine ⟨⟨hT'_tree, ?_, ?_⟩, ?_⟩
  · intro v
    rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT'_tree.isAcyclic]
    have hfib : (T.induce {i | v ∈ bag i}).Connected := hTD.connected_fiber v
    have : Nonempty (S v).verts := ⟨⟨Sum.inr v, Or.inr rfl⟩⟩
    have hreach_anchor : ∀ i (hi : v ∈ bag i),
        (S v).coe.Reachable ⟨Sum.inl i, Or.inl ⟨i, hi, rfl⟩⟩
          ⟨Sum.inl (anchor v), Or.inl ⟨anchor v, hanchor v, rfl⟩⟩ := by
      intro i hi
      obtain ⟨p⟩ := hfib ⟨i, hi⟩ ⟨anchor v, hanchor v⟩
      let f : T.induce {i | v ∈ bag i} →g (S v).coe :=
        { toFun := fun x ↦ ⟨Sum.inl x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩
          map_rel' := fun {a b} h ↦ ⟨Or.inl ⟨a.1, a.2, rfl⟩, Or.inl ⟨b.1, b.2, rfl⟩, h⟩ }
      exact ⟨p.map f⟩
    have hadj_leaf : (S v).coe.Adj ⟨Sum.inl (anchor v), Or.inl ⟨anchor v, hanchor v, rfl⟩⟩
        ⟨Sum.inr v, Or.inr rfl⟩ :=
      ⟨Or.inl ⟨anchor v, hanchor v, rfl⟩, Or.inr rfl, rfl⟩
    have hx_to_leaf : ∀ z : (S v).verts, (S v).coe.Reachable z ⟨Sum.inr v, Or.inr rfl⟩ := by
      rintro ⟨z, (⟨i, hi, rfl⟩ | rfl)⟩
      · exact (hreach_anchor i hi).trans ⟨Walk.cons hadj_leaf .nil⟩
      · exact Reachable.refl _
    exact Subgraph.connected_iff.mpr
      ⟨⟨fun x y ↦ (hx_to_leaf x).trans (hx_to_leaf y).symm⟩, ⟨Sum.inr v, Or.inr rfl⟩⟩
  · intro u v hne
    constructor
    · intro hadj
      obtain ⟨i, hui, hvi⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨Sum.inl i, Or.inl ⟨i, hui, rfl⟩, Or.inl ⟨i, hvi, rfl⟩⟩
    · rintro ⟨x, hxu, hxv⟩
      rcases hxu with ⟨i, hui, rfl⟩ | rfl
      · rcases hxv with ⟨j, hvj, hji⟩ | hcontra
        · have hij : j = i := Sum.inl.inj hji
          subst hij
          exact (hJT₀.2.2.1 (eLift j)).prop hui hvj hne
        · exact absurd hcontra (by simp)
      · rcases hxv with ⟨_, _, hcontra⟩ | hEq
        · exact absurd hcontra (by simp)
        · exact absurd (Sum.inr.inj hEq) hne
  · rw [familyIsExactlyHittable_iff]
    refine ⟨Set.range Sum.inr, ?_⟩
    rw [familyIsExactHittingSet_iff]
    intro v
    refine ⟨Sum.inr v, ⟨⟨v, rfl⟩, Or.inr rfl⟩, ?_⟩
    rintro y ⟨⟨w, rfl⟩, hy⟩
    rcases hy with ⟨_, _, hcontra⟩ | hEq
    · exact absurd hcontra (by simp)
    · exact hEq

end ObservationOne

/-! ### 2. Gilmore–Hoffman Theorem (`thm:linord`, `main.tex:146-149`) -/

section GilmoreHoffman

variable {V : Type*}

/-- Every graph admitting a linear ordering of maximal cliques is an interval graph. -/
theorem IsCliqueOrdering.isIntervalGraph [Finite V] {G : SimpleGraph V} {t : ℕ}
    {Q : Fin t → Set V} (hQ : IsCliqueOrdering G t Q) : IsIntervalGraph G := by
  rw [isIntervalGraph_iff]
  refine ⟨t, ⟨{
    interval := fun v ↦ ⟨leftCliqueIdx hQ v, rightCliqueIdx hQ v,
      leftCliqueIdx_le_rightCliqueIdx hQ v⟩
    adj_iff := fun u v hne ↦ ?_ }⟩⟩
  rw [hQ.adj_iff_exists_mem hne]
  constructor
  · rintro ⟨i, hu, hv⟩
    exact ⟨i, (mem_clique_iff_between_endpoints hQ).mp hu,
      (mem_clique_iff_between_endpoints hQ).mp hv⟩
  · rintro ⟨i, hu, hv⟩
    exact ⟨i, (mem_clique_iff_between_endpoints hQ).mpr hu,
      (mem_clique_iff_between_endpoints hQ).mpr hv⟩

/-- **Theorem (`thm:linord`, Gilmore and Hoffman 1964, `main.tex:146-149`)**: The maximal cliques
of a finite interval graph `G` can be linearly ordered so that, for every vertex `x` of `G`, the
maximal cliques containing `x` occur consecutively. -/
theorem gilmore_hoffman_clique_ordering [Finite V] {G : SimpleGraph V} (hG : IsIntervalGraph G) :
    ∃ (t : ℕ) (Q : Fin t → Set V), IsCliqueOrdering G t Q := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · refine ⟨1, fun _ ↦ ∅, ?_, ?_, ?_, ?_⟩
    · intro i j _; exact Subsingleton.elim i j
    · intro _
      refine ⟨by simp, fun C _ _ ↦ fun v _ ↦ isEmptyElim v⟩
    · intro C _
      exact ⟨0, by ext v; exact isEmptyElim v⟩
    · intro v; exact isEmptyElim v
  · obtain ⟨n, ⟨M⟩⟩ := isIntervalGraph_iff.mp hG
    let maxCliques : Finset (Finset V) := G.maximalCliquesFinset
    have hne_of_mem : ∀ C ∈ maxCliques, C.Nonempty := by
      intro C hC
      rw [SimpleGraph.mem_maximalCliquesFinset_iff] at hC
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      obtain ⟨v₀⟩ := hNonempty
      have hv₀ : v₀ ∈ (C : Set V) := by
        have hcl : G.IsClique ({v₀} : Set V) := by simp
        have hsub : (C : Set V) ⊆ {v₀} := by simp [hEmp]
        exact (hC.eq_of_le hcl hsub) ▸ Set.mem_singleton v₀
      simp [hEmp] at hv₀
    have hhelly : ∀ C ∈ maxCliques, ∃ p : Fin n,
        (C : Set V) = {v : V | p ∈ (M.interval v).toSet} := by
      intro C hC
      have hCne : C.Nonempty := hne_of_mem C hC
      let p : Fin n := C.sup' hCne (fun v ↦ (M.interval v).left)
      have hCmax : Maximal G.IsClique (C : Set V) :=
        SimpleGraph.mem_maximalCliquesFinset_iff.mp hC
      have hsub : (C : Set V) ⊆ {v : V | p ∈ (M.interval v).toSet} := by
        intro u hu
        refine ⟨Finset.le_sup' (f := fun v ↦ (M.interval v).left) hu, ?_⟩
        refine Finset.sup'_le hCne _ fun w hw ↦ ?_
        by_cases hwu : w = u
        · subst hwu; exact (M.interval w).left_le_right
        · exact ((M.adj_iff_le hwu).mp (hCmax.prop hw hu hwu)).1
      have hcl_p : G.IsClique {v : V | p ∈ (M.interval v).toSet} := by
        intro u hu v hv hne
        exact (M.adj_iff hne).mpr ⟨p, hu, hv⟩
      exact ⟨p, hCmax.eq_of_le hcl_p hsub⟩
    let witness : Finset V → Fin n := fun C ↦
      if h : C ∈ maxCliques then Classical.choose (hhelly C h)
      else (M.interval (Classical.arbitrary V)).left
    have hwitness_spec : ∀ C ∈ maxCliques,
        (C : Set V) = {v : V | witness C ∈ (M.interval v).toSet} := by
      intro C hC
      simp only [witness, hC, ↓reduceDIte]
      exact Classical.choose_spec (hhelly C hC)
    let pts : Finset (Fin n) := maxCliques.image witness
    let t : ℕ := pts.card
    let emb : Fin t ↪o Fin n := pts.orderEmbOfFin rfl
    let Q : Fin t → Set V := fun i ↦ {v : V | emb i ∈ (M.interval v).toSet}
    have hQ_mem : ∀ i : Fin t, ∃ C ∈ maxCliques, Q i = (C : Set V) := by
      intro i
      have hi : emb i ∈ pts := Finset.orderEmbOfFin_mem pts rfl i
      obtain ⟨C, hC, hCw⟩ := Finset.mem_image.mp hi
      exact ⟨C, hC, by simp only [Q, ← hCw, hwitness_spec C hC]⟩
    refine ⟨t, Q, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      have hne_pt : emb i ≠ emb j := fun h ↦ hne (emb.injective h)
      have hi_mem : emb i ∈ pts := Finset.orderEmbOfFin_mem pts rfl i
      have hj_mem : emb j ∈ pts := Finset.orderEmbOfFin_mem pts rfl j
      obtain ⟨Ci', hCi', hwi⟩ := Finset.mem_image.mp hi_mem
      obtain ⟨Cj', hCj', hwj⟩ := Finset.mem_image.mp hj_mem
      have hCi'_eq : (Ci' : Set V) = Q i := by rw [hwitness_spec Ci' hCi', hwi]
      have hCj'_eq : (Cj' : Set V) = Q j := by rw [hwitness_spec Cj' hCj', hwj]
      have hEq' : Ci' = Cj' := Finset.coe_injective (hCi'_eq.trans (hij.trans hCj'_eq.symm))
      exact hne_pt (hwi.symm.trans ((congrArg witness hEq').trans hwj))
    · intro i
      obtain ⟨C, hC, hQi⟩ := hQ_mem i
      rw [hQi]
      exact SimpleGraph.mem_maximalCliquesFinset_iff.mp hC
    · intro C hC
      let Cf : Finset V := C.toFinset
      have hCf_coe : (Cf : Set V) = C := Set.coe_toFinset C
      have hCf_mem : Cf ∈ maxCliques := by
        rw [SimpleGraph.mem_maximalCliquesFinset_iff, hCf_coe]; exact hC
      have hpt : witness Cf ∈ pts := Finset.mem_image_of_mem witness hCf_mem
      have hrng : witness Cf ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact hpt
      obtain ⟨i, hi⟩ := hrng
      refine ⟨i, ?_⟩
      change {v : V | emb i ∈ (M.interval v).toSet} = C
      rw [hi, ← hwitness_spec Cf hCf_mem, hCf_coe]
    · intro v i j k hij hjk hi hk
      have hle1 : emb i ≤ emb j := emb.monotone hij
      have hle2 : emb j ≤ emb k := emb.monotone hjk
      exact ⟨hi.1.trans hle1, hle2.trans hk.2⟩

/-- Characterization of finite interval graphs via linear maximal-clique orderings. -/
theorem isIntervalGraph_iff_exists_cliqueOrdering [Finite V] (G : SimpleGraph V) :
    IsIntervalGraph G ↔ ∃ (t : ℕ) (Q : Fin t → Set V), IsCliqueOrdering G t Q :=
  ⟨gilmore_hoffman_clique_ordering, fun ⟨_, _, hQ⟩ ↦ hQ.isIntervalGraph⟩

end GilmoreHoffman

/-! ### 3. Observation (`obs:imp1`, `main.tex:156-161`) — Twin Deduplication -/

section TwinDeduplication

variable {V : Type*}

/-- **Observation (`obs:imp1`, `main.tex:156-161`)**: Given a finite interval graph `G` with clique
ordering `Q`, retaining a single vertex for each occupied maximal-clique interval `(l(v), r(v))`
yields a twin-free induced subgraph `G.induce R` which is an `EHIG` iff `G` is an `EHIG`. -/
theorem twin_deduplication_preserves_ehig [Finite V] {G : SimpleGraph V} {t : ℕ}
    {Q : Fin t → Set V} (hQ : IsCliqueOrdering G t Q) :
    ∃ R : Set V,
      IsTwinFree (G.induce R) ∧
      (IsExactlyHittableIntervalGraph G ↔ IsExactlyHittableIntervalGraph (G.induce R)) := by
  classical
  let lr : V → Fin t × Fin t := fun v ↦ (leftCliqueIdx hQ v, rightCliqueIdx hQ v)
  let rep : Set.range lr → V := fun p ↦ Classical.choose p.2
  have hrep_spec : ∀ p : Set.range lr, lr (rep p) = p.1 :=
    fun p ↦ Classical.choose_spec p.2
  let R : Set V := Set.range rep
  refine ⟨R, ?_, ?_⟩
  · rw [isTwinFree_iff]
    rintro ⟨u, ⟨pu, rfl⟩⟩ ⟨v, ⟨pv, rfl⟩⟩ hN
    have hpu_pv : pu = pv := by
      apply Subtype.ext
      have hN_G : closedNeighborhoodSet G (rep pu) = closedNeighborhoodSet G (rep pv) := by
        ext w
        let pw : Set.range lr := ⟨lr w, ⟨w, rfl⟩⟩
        have hw_same : ∀ x : V, (w = x ∨ G.Adj x w) ↔ (rep pw = x ∨ G.Adj x (rep pw)) := by
          intro x
          have hlr_eq : lr (rep pw) = lr w := hrep_spec pw
          have hl : leftCliqueIdx hQ (rep pw) = leftCliqueIdx hQ w := congrArg Prod.fst hlr_eq
          have hr : rightCliqueIdx hQ (rep pw) = rightCliqueIdx hQ w := congrArg Prod.snd hlr_eq
          have hcl_eq : ∀ i : Fin t, rep pw ∈ Q i ↔ w ∈ Q i := fun i ↦ by
            rw [mem_clique_iff_between_endpoints hQ, mem_clique_iff_between_endpoints hQ, hl, hr]
          have h1 : (w = x ∨ G.Adj x w) ↔ ∃ i : Fin t, x ∈ Q i ∧ w ∈ Q i := by
            by_cases hwx : w = x
            · subst hwx
              exact ⟨fun _ ↦ let ⟨i, hi⟩ := hQ.exists_mem w; ⟨i, hi, hi⟩, fun _ ↦ Or.inl rfl⟩
            · simp only [hwx, false_or, hQ.adj_iff_exists_mem (Ne.symm hwx)]
          have h2 : (rep pw = x ∨ G.Adj x (rep pw)) ↔ ∃ i : Fin t, x ∈ Q i ∧ rep pw ∈ Q i := by
            by_cases hwx : rep pw = x
            · subst hwx
              exact ⟨fun _ ↦ let ⟨i, hi⟩ := hQ.exists_mem (rep pw); ⟨i, hi, hi⟩,
                fun _ ↦ Or.inl rfl⟩
            · simp only [hwx, false_or, hQ.adj_iff_exists_mem (Ne.symm hwx)]
          rw [h1, h2]
          simp only [hcl_eq]
        rw [mem_closedNeighborhoodSet_iff, mem_closedNeighborhoodSet_iff, hw_same, hw_same]
        have hmem := Set.ext_iff.mp hN ⟨rep pw, ⟨pw, rfl⟩⟩
        simp only [mem_closedNeighborhoodSet_iff, Subtype.ext_iff, SimpleGraph.induce_adj] at hmem
        exact hmem
      have hlr_eq : lr (rep pu) = lr (rep pv) := by
        have hmem : ∀ i : Fin t, rep pu ∈ Q i ↔ rep pv ∈ Q i := by
          intro i
          rw [← clique_subset_closedNeighborhood_iff hQ,
            ← clique_subset_closedNeighborhood_iff hQ, hN_G]
        exact Prod.ext
          (le_antisymm (leftCliqueIdx_le_of_mem hQ ((hmem _).mpr (leftCliqueIdx_mem hQ _)))
            (leftCliqueIdx_le_of_mem hQ ((hmem _).mp (leftCliqueIdx_mem hQ _))))
          (le_antisymm (le_rightCliqueIdx_of_mem hQ ((hmem _).mp (rightCliqueIdx_mem hQ _)))
            (le_rightCliqueIdx_of_mem hQ ((hmem _).mpr (rightCliqueIdx_mem hQ _))))
      rw [← hrep_spec pu, ← hrep_spec pv]
      exact hlr_eq
    subst hpu_pv
    rfl
  · constructor
    · intro h
      exact h.of_embedding (Embedding.induce R)
    · intro hR
      obtain ⟨n, M, hMEH⟩ := isExactlyHittableIntervalGraph_iff.mp hR
      obtain ⟨S, hS⟩ := IntervalModel.isExactlyHittable_iff.mp hMEH
      have hS' := IntervalModel.isExactHittingSet_iff.mp hS
      let proj : V → R := fun v ↦ ⟨rep ⟨lr v, ⟨v, rfl⟩⟩, ⟨⟨lr v, ⟨v, rfl⟩⟩, rfl⟩⟩
      have hlr_proj : ∀ v : V, lr (proj v).1 = lr v := fun v ↦ hrep_spec ⟨lr v, ⟨v, rfl⟩⟩
      let M' : IntervalModel G n :=
        { interval := fun v ↦ M.interval (proj v)
          adj_iff := fun u v hne ↦ by
            by_cases hp : proj u = proj v
            · have hlr_uv : lr u = lr v := (hlr_proj u).symm.trans
                ((congrArg (fun x : R ↦ lr x.1) hp).trans (hlr_proj v))
              have hl : leftCliqueIdx hQ u = leftCliqueIdx hQ v := congrArg Prod.fst hlr_uv
              have hadj : G.Adj u v := by
                rw [hQ.adj_iff_exists_mem hne]
                refine ⟨leftCliqueIdx hQ u, leftCliqueIdx_mem hQ u, ?_⟩
                rw [hl]; exact leftCliqueIdx_mem hQ v
              simp only [hp, Set.inter_self, DiscreteInterval.toSet_nonempty, iff_true]
              exact hadj
            · rw [← M.adj_iff hp]
              change G.Adj u v ↔ G.Adj (proj u).1 (proj v).1
              have hne' : (proj u).1 ≠ (proj v).1 := fun h ↦ hp (Subtype.ext h)
              rw [hQ.adj_iff_exists_mem hne, hQ.adj_iff_exists_mem hne']
              have hmem_u : ∀ i, u ∈ Q i ↔ (proj u).1 ∈ Q i := fun i ↦ by
                have hl : leftCliqueIdx hQ (proj u).1 = leftCliqueIdx hQ u :=
                  congrArg Prod.fst (hlr_proj u)
                have hr : rightCliqueIdx hQ (proj u).1 = rightCliqueIdx hQ u :=
                  congrArg Prod.snd (hlr_proj u)
                rw [mem_clique_iff_between_endpoints hQ, mem_clique_iff_between_endpoints hQ,
                  hl, hr]
              have hmem_v : ∀ i, v ∈ Q i ↔ (proj v).1 ∈ Q i := fun i ↦ by
                have hl : leftCliqueIdx hQ (proj v).1 = leftCliqueIdx hQ v :=
                  congrArg Prod.fst (hlr_proj v)
                have hr : rightCliqueIdx hQ (proj v).1 = rightCliqueIdx hQ v :=
                  congrArg Prod.snd (hlr_proj v)
                rw [mem_clique_iff_between_endpoints hQ, mem_clique_iff_between_endpoints hQ,
                  hl, hr]
              simp only [hmem_u, hmem_v] }
      rw [isExactlyHittableIntervalGraph_iff]
      refine ⟨n, M', IntervalModel.isExactlyHittable_iff.mpr ⟨S, ?_⟩⟩
      rw [IntervalModel.isExactHittingSet_iff]
      exact fun v ↦ hS' (proj v)

end TwinDeduplication

/-! ### 4. Ordered Clique-Partition Characterization of `EHIG` -/

section OrderedCliquePartitionChar

variable {V : Type*}

/-- **Necessary condition over arbitrary linear orders**: If a finite graph `G` admits an
exact hitting set for any order-convex interval representation over an arbitrary linear order `T`,
then `G` admits an `OrderedCliquePartition`. -/
theorem hasOrderedCliquePartition_of_linearOrderIntervalModel [Finite V] {G : SimpleGraph V}
    {T : Type*} [LinearOrder T] (M : LinearOrderIntervalModel G T) (S : Set T)
    (hS : FamilyIsExactHittingSet M.interval S) : HasOrderedCliquePartition G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hS' := familyIsExactHittingSet_iff.mp hS
  let hit : V → T := fun v ↦ Classical.choose (hS' v)
  have hhit_S : ∀ v : V, hit v ∈ S := fun v ↦ (Classical.choose_spec (hS' v)).1.1
  have hhit_I : ∀ v : V, hit v ∈ M.interval v := fun v ↦ (Classical.choose_spec (hS' v)).1.2
  have hhit_uniq : ∀ (v : V) (x : T), x ∈ S → x ∈ M.interval v → x = hit v :=
    fun v x hxS hxI ↦ (Classical.choose_spec (hS' v)).2 x ⟨hxS, hxI⟩
  let pts : Finset T := Finset.univ.image hit
  let m : ℕ := pts.card
  let emb : Fin m ↪o T := pts.orderEmbOfFin rfl
  have hmem_range : ∀ v : V, hit v ∈ Set.range emb := fun v ↦ by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem hit (Finset.mem_univ v)
  let part : V → Fin m := fun v ↦ Classical.choose (hmem_range v)
  have hpart_spec : ∀ v : V, emb (part v) = hit v :=
    fun v ↦ Classical.choose_spec (hmem_range v)
  rw [hasOrderedCliquePartition_iff]
  refine ⟨m, ⟨{ part := part, adj_of_eq := ?_, dist_le_one := ?_ }⟩⟩
  · intro u v hne heq
    have hhit_eq : hit u = hit v := by rw [← hpart_spec u, ← hpart_spec v, heq]
    exact (M.adj_iff hne).mpr ⟨hit u, hhit_I u, hhit_eq ▸ hhit_I v⟩
  · intro u v hadj
    by_contra hgt
    push Not at hgt
    let mid : Fin m := ⟨(part v : ℕ) + 1, by omega⟩
    have hmid_gt : part v < mid := by
      change (part v : ℕ) < (part v : ℕ) + 1; omega
    have hmid_lt : mid < part u := by
      change (part v : ℕ) + 1 < (part u : ℕ); omega
    have hmid_mem : emb mid ∈ pts := Finset.orderEmbOfFin_mem pts rfl mid
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmid_mem
    have hmid_S : emb mid ∈ S := hw ▸ hhit_S w
    have hlt1 : hit v < emb mid := by rw [← hpart_spec v]; exact emb.strictMono hmid_gt
    have hlt2 : emb mid < hit u := by rw [← hpart_spec u]; exact emb.strictMono hmid_lt
    obtain ⟨z, hzu, hzv⟩ := (M.adj_iff hadj.ne).mp hadj
    rcases le_total z (emb mid) with hzle | hlez
    · have hmem_u : emb mid ∈ M.interval u :=
        (M.ordConnected u).out hzu (hhit_I u) ⟨hzle, hlt2.le⟩
      exact hlt2.ne (hhit_uniq u (emb mid) hmid_S hmem_u)
    · have hmem_v : emb mid ∈ M.interval v :=
        (M.ordConnected v).out (hhit_I v) hzv ⟨hlt1.le, hlez⟩
      exact hlt1.ne' (hhit_uniq v (emb mid) hmid_S hmem_v)

/-- Every finite `EHIG` admits an ordered clique partition. -/
theorem IsExactlyHittableIntervalGraph.hasOrderedCliquePartition [Finite V] {G : SimpleGraph V}
    (h : IsExactlyHittableIntervalGraph G) : HasOrderedCliquePartition G := by
  obtain ⟨n, M, hMEH⟩ := isExactlyHittableIntervalGraph_iff.mp h
  obtain ⟨S, hS⟩ := IntervalModel.isExactlyHittable_iff.mp hMEH
  let M' : LinearOrderIntervalModel G (Fin n) :=
    { interval := fun v ↦ (M.interval v).toSet
      nonempty := fun v ↦ (M.interval v).toSet_nonempty
      ordConnected := fun v ↦ Set.ordConnected_Icc
      adj_iff := M.adj_iff }
  exact hasOrderedCliquePartition_of_linearOrderIntervalModel M' S
    (familyIsExactHittingSet_iff.mpr (IntervalModel.isExactHittingSet_iff.mp hS))

/-- Interval graphs contain no induced `4`-cycle (every `4`-cycle has a chord). -/
theorem IsIntervalGraph.not_induced_c4 {G : SimpleGraph V} (hInt : IsIntervalGraph G)
    {u₁ u₂ v₁ v₂ : V} (hu1v2 : u₁ ≠ v₂) (hu2v1 : u₂ ≠ v₁) (hu : G.Adj u₁ u₂) (hv : G.Adj v₁ v₂)
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂) (h12 : ¬ G.Adj u₁ v₂) (h21 : ¬ G.Adj u₂ v₁) :
    False := by
  obtain ⟨n, ⟨M⟩⟩ := isIntervalGraph_iff.mp hInt
  have h1' := (M.adj_iff_le h1.ne).mp h1
  have h2' := (M.adj_iff_le h2.ne).mp h2
  have hu' := (M.adj_iff_le hu.ne).mp hu
  have hv' := (M.adj_iff_le hv.ne).mp hv
  have hn12 : (M.interval v₂).right < (M.interval u₁).left ∨
      (M.interval u₁).right < (M.interval v₂).left := by
    by_contra h
    push Not at h
    exact h12 ((M.adj_iff_le hu1v2).mpr ⟨h.1, h.2⟩)
  have hn21 : (M.interval v₁).right < (M.interval u₂).left ∨
      (M.interval u₂).right < (M.interval v₁).left := by
    by_contra h
    push Not at h
    exact h21 ((M.adj_iff_le hu2v1).mpr ⟨h.1, h.2⟩)
  have h1l : ((M.interval u₁).left : ℕ) ≤ (M.interval v₁).right := h1'.1
  have h1r : ((M.interval v₁).left : ℕ) ≤ (M.interval u₁).right := h1'.2
  have h2l : ((M.interval u₂).left : ℕ) ≤ (M.interval v₂).right := h2'.1
  have h2r : ((M.interval v₂).left : ℕ) ≤ (M.interval u₂).right := h2'.2
  have hul : ((M.interval u₁).left : ℕ) ≤ (M.interval u₂).right := hu'.1
  have hur : ((M.interval u₂).left : ℕ) ≤ (M.interval u₁).right := hu'.2
  have hvl : ((M.interval v₁).left : ℕ) ≤ (M.interval v₂).right := hv'.1
  have hvr : ((M.interval v₂).left : ℕ) ≤ (M.interval v₁).right := hv'.2
  rcases hn12 with hA | hB <;> rcases hn21 with hC | hD
  · have : ((M.interval v₂).right : ℕ) < (M.interval u₁).left := hA
    have : ((M.interval v₁).right : ℕ) < (M.interval u₂).left := hC
    omega
  · have : ((M.interval v₂).right : ℕ) < (M.interval u₁).left := hA
    have : ((M.interval u₂).right : ℕ) < (M.interval v₁).left := hD
    omega
  · have : ((M.interval u₁).right : ℕ) < (M.interval v₂).left := hB
    have : ((M.interval v₁).right : ℕ) < (M.interval u₂).left := hC
    omega
  · have : ((M.interval u₁).right : ℕ) < (M.interval v₂).left := hB
    have : ((M.interval u₂).right : ℕ) < (M.interval v₁).left := hD
    omega

/-- **Sufficient condition**: Any finite interval graph admitting an `OrderedCliquePartition` is
an `EHIG`. -/
theorem isExactlyHittableIntervalGraph_of_orderedCliquePartition [Finite V] {G : SimpleGraph V}
    (hInt : IsIntervalGraph G) {m : ℕ} (P : OrderedCliquePartition G m) :
    IsExactlyHittableIntervalGraph G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isExactlyHittableIntervalGraph_iff]
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · refine ⟨1, { interval := fun v ↦ isEmptyElim v, adj_iff := fun u ↦ isEmptyElim u }, ?_⟩
    rw [IntervalModel.isExactlyHittable_iff]
    exact ⟨∅, IntervalModel.isExactHittingSet_iff.mpr fun v ↦ isEmptyElim v⟩
  · have hm_pos : 0 < m := Fin.pos (P.part (Classical.arbitrary V))
    let N : ℕ := Fintype.card V + 1
    let step : ℕ := N + 1
    let total : ℕ := m * step
    let rightNbrs (v : V) : Finset V :=
      Finset.univ.filter (fun w ↦ (P.part w : ℕ) = (P.part v : ℕ) + 1 ∧ G.Adj v w)
    let leftNbrs (v : V) : Finset V :=
      Finset.univ.filter (fun u ↦ (P.part u : ℕ) + 1 = (P.part v : ℕ) ∧ G.Adj u v)
    have hdeg_lt : ∀ v : V, (rightNbrs v).card < step := by
      intro v
      have hle : (rightNbrs v).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    let lVal (v : V) : ℕ :=
      if h : (leftNbrs v).Nonempty then
        ((P.part v : ℕ) - 1) * step +
          ((leftNbrs v).image (fun u ↦ (rightNbrs u).card)).min'
            (Finset.Nonempty.image h (fun u ↦ (rightNbrs u).card))
      else
        (P.part v : ℕ) * step
    let rVal (v : V) : ℕ := (P.part v : ℕ) * step + (rightNbrs v).card
    have hsub_mul : ∀ k : ℕ, 1 ≤ k → (k - 1) * step + step = k * step := by
      intro k hk
      calc (k - 1) * step + step
          = (k - 1 + 1) * step := by rw [Nat.add_mul, one_mul]
        _ = k * step := by rw [Nat.sub_add_cancel hk]
    have hsucc_mul : ∀ k : ℕ, (k + 1) * step = k * step + step := fun k ↦ by
      rw [Nat.add_mul, one_mul]
    have hlVal_le_mid : ∀ v : V, lVal v ≤ (P.part v : ℕ) * step := by
      intro v
      simp only [lVal]
      split_ifs with h
      · obtain ⟨u, hu⟩ := h
        have hu_mem : (P.part u : ℕ) + 1 = (P.part v : ℕ) ∧ G.Adj u v :=
          (Finset.mem_filter.mp hu).2
        have hmin_le : ((leftNbrs v).image (fun u ↦ (rightNbrs u).card)).min'
            (Finset.Nonempty.image ⟨u, hu⟩ (fun u ↦ (rightNbrs u).card)) ≤ (rightNbrs u).card :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)
        have hlt := hdeg_lt u
        have hsm := hsub_mul (P.part v : ℕ) (by omega)
        omega
      · exact le_rfl
    have hlVal_gt_prev : ∀ v : V, 0 < (P.part v : ℕ) →
        ((P.part v : ℕ) - 1) * step < lVal v := by
      intro v hvpos
      simp only [lVal]
      split_ifs with h
      · have hmin_mem := Finset.min'_mem ((leftNbrs v).image (fun u ↦ (rightNbrs u).card))
          (Finset.Nonempty.image h (fun u ↦ (rightNbrs u).card))
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmin_mem
        have hu_spec := (Finset.mem_filter.mp hu).2
        have hv_in : v ∈ rightNbrs u := Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, hu_spec.1.symm, hu_spec.2⟩
        have hpos : 0 < (rightNbrs u).card := Finset.card_pos.mpr ⟨v, hv_in⟩
        omega
      · have hsm := hsub_mul (P.part v : ℕ) hvpos
        have hstep_pos : 0 < step := by omega
        omega
    have hrVal_lt_next : ∀ v : V, rVal v < ((P.part v : ℕ) + 1) * step := by
      intro v
      have hlt := hdeg_lt v
      have hsm := hsucc_mul (P.part v : ℕ)
      simp only [rVal]
      omega
    have hrVal_lt_total : ∀ v : V, rVal v < total := by
      intro v
      have h1 := hrVal_lt_next v
      have h2 : (P.part v : ℕ) + 1 ≤ m := (P.part v).isLt
      have h3 : ((P.part v : ℕ) + 1) * step ≤ m * step := Nat.mul_le_mul_right step h2
      omega
    have hlVal_le_rVal : ∀ v : V, lVal v ≤ rVal v := fun v ↦
      (hlVal_le_mid v).trans (Nat.le_add_right _ _)
    let M : IntervalModel G total :=
      { interval := fun v ↦
          ⟨⟨lVal v, lt_of_le_of_lt (hlVal_le_rVal v) (hrVal_lt_total v)⟩,
           ⟨rVal v, hrVal_lt_total v⟩, hlVal_le_rVal v⟩
        adj_iff := fun u v hne ↦ by
          rw [DiscreteInterval.inter_nonempty_iff]
          change G.Adj u v ↔ lVal u ≤ rVal v ∧ lVal v ≤ rVal u
          have hstep_adj : ∀ {a b : V}, (P.part a : ℕ) + 1 = (P.part b : ℕ) →
              (G.Adj a b ↔ lVal b ≤ rVal a) := by
            intro a b hab
            constructor
            · intro hadj
              have ha_mem : a ∈ leftNbrs b := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, hadj⟩
              have hne_l : (leftNbrs b).Nonempty := ⟨a, ha_mem⟩
              simp only [lVal, hne_l, ↓reduceDIte, rVal]
              have hsub : (P.part b : ℕ) - 1 = (P.part a : ℕ) := by omega
              rw [hsub]
              exact Nat.add_le_add_left (Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha_mem)) _
            · intro hle
              by_contra hnadj
              have hl_lt : lVal b < (P.part b : ℕ) * step := by
                have h1 := hrVal_lt_next a
                rw [hab] at h1
                omega
              have hne_l : (leftNbrs b).Nonempty := by
                by_contra hEmp
                simp only [lVal, hEmp, ↓reduceDIte] at hl_lt
                omega
              have hmin_mem := Finset.min'_mem ((leftNbrs b).image (fun x ↦ (rightNbrs x).card))
                (Finset.Nonempty.image hne_l (fun x ↦ (rightNbrs x).card))
              obtain ⟨a', ha', ha'eq⟩ := Finset.mem_image.mp hmin_mem
              have ha'_spec := (Finset.mem_filter.mp ha').2
              have hcard_le : (rightNbrs a').card ≤ (rightNbrs a).card := by
                simp only [lVal, hne_l, ↓reduceDIte, rVal] at hle
                have hsub : (P.part b : ℕ) - 1 = (P.part a : ℕ) := by omega
                rw [hsub, ← ha'eq] at hle
                omega
              have ha_ne_a' : a ≠ a' := fun h ↦ hnadj (h ▸ ha'_spec.2)
              have ha_adj_a' : G.Adj a a' :=
                P.adj_of_eq ha_ne_a' (Fin.ext (by omega))
              have hb_in_a' : b ∈ rightNbrs a' :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ b, ha'_spec.1.symm, ha'_spec.2⟩
              have hb_notin_a : b ∉ rightNbrs a := fun hb ↦ hnadj (Finset.mem_filter.mp hb).2.2
              have hnot_sub : ¬ (rightNbrs a ⊆ rightNbrs a') := by
                intro hsub
                have hlt : (rightNbrs a).card < (rightNbrs a').card :=
                  Finset.card_lt_card ⟨hsub, fun h2 ↦ hb_notin_a (h2 hb_in_a')⟩
                omega
              obtain ⟨b', hb'a, hb'na'⟩ := Finset.not_subset.mp hnot_sub
              have hb'a_spec := (Finset.mem_filter.mp hb'a).2
              have hb_ne_b' : b ≠ b' := fun h ↦ hb_notin_a (h ▸ hb'a)
              have hb_adj_b' : G.Adj b b' :=
                P.adj_of_eq hb_ne_b' (Fin.ext (by omega))
              have hna'_b' : ¬ G.Adj a' b' := fun h ↦
                hb'na' (Finset.mem_filter.mpr ⟨Finset.mem_univ b', by omega, h⟩)
              have hab_ne : a ≠ b := fun h ↦ by subst h; omega
              have ha'b'_ne : a' ≠ b' := fun h ↦ by subst h; omega
              exact hInt.not_induced_c4 hab_ne ha'b'_ne ha_adj_a' hb_adj_b'.symm hb'a_spec.2
                ha'_spec.2 hnadj hna'_b'
          rcases lt_trichotomy (P.part u : ℕ) (P.part v : ℕ) with hlt | heq | hgt
          · by_cases h1 : (P.part u : ℕ) + 1 = (P.part v : ℕ)
            · have hlu_rv : lVal u ≤ rVal v := by
                have := hlVal_le_mid u
                have hle : (P.part u : ℕ) * step ≤ (P.part v : ℕ) * step :=
                  Nat.mul_le_mul_right step hlt.le
                exact this.trans (hle.trans (Nat.le_add_right _ _))
              rw [hstep_adj h1]
              exact ⟨fun h ↦ ⟨hlu_rv, h⟩, fun h ↦ h.2⟩
            · have hnadj : ¬ G.Adj u v := fun hadj ↦ by
                have := P.dist_le_one hadj.symm; omega
              have hru_lt_lv : rVal u < lVal v := by
                have hru := hrVal_lt_next u
                have hlv := hlVal_gt_prev v (by omega)
                have hmul : ((P.part u : ℕ) + 1) * step ≤ ((P.part v : ℕ) - 1) * step :=
                  Nat.mul_le_mul_right step (by omega)
                omega
              exact ⟨fun hadj ↦ absurd hadj hnadj, fun ⟨_, h⟩ ↦ absurd h (not_le_of_gt hru_lt_lv)⟩
          · have hadj : G.Adj u v := P.adj_of_eq hne (Fin.ext heq)
            have h1 : lVal u ≤ rVal v := (hlVal_le_mid u).trans (by
              simp only [rVal, heq]; exact Nat.le_add_right _ _)
            have h2 : lVal v ≤ rVal u := (hlVal_le_mid v).trans (by
              simp only [rVal, ← heq]; exact Nat.le_add_right _ _)
            exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ hadj⟩
          · by_cases h1 : (P.part v : ℕ) + 1 = (P.part u : ℕ)
            · have hlv_ru : lVal v ≤ rVal u := by
                have := hlVal_le_mid v
                have hle : (P.part v : ℕ) * step ≤ (P.part u : ℕ) * step :=
                  Nat.mul_le_mul_right step hgt.le
                exact this.trans (hle.trans (Nat.le_add_right _ _))
              rw [SimpleGraph.adj_comm, hstep_adj h1]
              exact ⟨fun h ↦ ⟨h, hlv_ru⟩, fun h ↦ h.1⟩
            · have hnadj : ¬ G.Adj u v := fun hadj ↦ by
                have := P.dist_le_one hadj; omega
              have hrv_lt_lu : rVal v < lVal u := by
                have hrv := hrVal_lt_next v
                have hlu := hlVal_gt_prev u (by omega)
                have hmul : ((P.part v : ℕ) + 1) * step ≤ ((P.part u : ℕ) - 1) * step :=
                  Nat.mul_le_mul_right step (by omega)
                omega
              exact ⟨fun hadj ↦ absurd hadj hnadj, fun ⟨h, _⟩ ↦ absurd h (not_le_of_gt hrv_lt_lu)⟩ }
    let hitPt : Fin m → Fin total := fun a ↦
      ⟨(a : ℕ) * step, Nat.lt_of_lt_of_le (by
        have hstep_pos : 0 < step := by omega
        have hsm := hsucc_mul (a : ℕ)
        omega) (Nat.mul_le_mul_right step (by
          have := a.isLt; omega : (a : ℕ) + 1 ≤ m))⟩
    refine ⟨total, M, IntervalModel.isExactlyHittable_iff.mpr ⟨Set.range hitPt, ?_⟩⟩
    rw [IntervalModel.isExactHittingSet_iff]
    intro v
    refine ⟨hitPt (P.part v), ⟨⟨P.part v, rfl⟩, hlVal_le_mid v, Nat.le_add_right _ _⟩, ?_⟩
    rintro x ⟨⟨a, rfl⟩, hx1, hx2⟩
    have ha_eq : a = P.part v := by
      apply Fin.ext
      by_contra hne_a
      rcases lt_or_gt_of_ne hne_a with hlt | hgt
      · have hlv := hlVal_gt_prev v (by omega)
        have hmul : (a : ℕ) * step ≤ ((P.part v : ℕ) - 1) * step :=
          Nat.mul_le_mul_right step (by omega)
        have hx1' : lVal v ≤ (a : ℕ) * step := hx1
        omega
      · have hrv := hrVal_lt_next v
        have hmul : ((P.part v : ℕ) + 1) * step ≤ (a : ℕ) * step :=
          Nat.mul_le_mul_right step (by omega)
        have hx2' : (a : ℕ) * step ≤ rVal v := hx2
        omega
    rw [ha_eq]

/-- **Structural Characterization Theorem**: A finite interval graph is an `EHIG` if and only if
it admits an ordered clique partition. -/
theorem ehig_iff_hasOrderedCliquePartition [Finite V] {G : SimpleGraph V}
    (hInt : IsIntervalGraph G) :
    IsExactlyHittableIntervalGraph G ↔ HasOrderedCliquePartition G :=
  ⟨IsExactlyHittableIntervalGraph.hasOrderedCliquePartition,
   fun h ↦ let ⟨_, ⟨P⟩⟩ := hasOrderedCliquePartition_iff.mp h
     isExactlyHittableIntervalGraph_of_orderedCliquePartition hInt P⟩

end OrderedCliquePartitionChar

end Papers.arxiv_2301_00387
