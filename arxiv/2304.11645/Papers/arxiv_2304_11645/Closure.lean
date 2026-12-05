module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Fang and Xiying Yuan,
   "Turán problems for linear forests and cliques", arXiv:2304.11645v1,
   https://arxiv.org/abs/2304.11645v1. Original paper copyright (c) 2023 Tao Fang and Xiying Yuan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11645.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Closure and Strong-Closure Lemmas for `arXiv:2304.11645v1`

This module formalizes Lemmas 2.4 and 2.5 from Section 2 of Tao Fang and Xiying Yuan,
*"Turán problems for linear forests and cliques"* (`arXiv:2304.11645v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2304_11645.lemma_s_stable`: Lemma 2.4 (`main.tex:189-191`, Ning–Wang 2020),
  showing that adding an edge `{u, v}` with `d_G(u) + d_G(v) ≥ s` preserves
  $\mathcal{L}_{n,s}$-freeness.
- `Papers.arxiv_2304_11645.isKStable_linearForestFree`: `LinearForestFree n s` is `s`-stable
  (`main.tex:188`).
- `Papers.arxiv_2304_11645.lemma_strong_closure`: Lemma 2.5 (`main.tex:194-201`), showing that
  adding an edge `{u, v}` between distinct color classes of an `r`-coloring with
  `d_G(u) + d_G(v) ≥ s` preserves $\{K_{r+1}, \mathcal{L}_{n,s}\}$-freeness.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2304_11645

section AcyclicEdgeSurgery

variable {V : Type*}

private lemma not_reachable_deleteEdges_singleton_of_isAcyclic {F : SimpleGraph V}
    (hF : F.IsAcyclic) {a b : V} (hab : F.Adj a b) :
    ¬ (F.deleteEdges {s(a, b)}).Reachable a b := by
  classical
  rintro ⟨p⟩
  let q := p.toPath
  have hq_edges : ∀ e ∈ q.1.edges, e ≠ s(a, b) := by
    intro e he
    have hmem : e ∈ (F.deleteEdges {s(a, b)}).edgeSet := q.1.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_deleteEdges] at hmem
    exact fun heq ↦ hmem.2 (Set.mem_singleton_iff.mpr heq)
  let f : F.deleteEdges {s(a, b)} →g F := SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)
  let qF : F.Path a b := ⟨q.1.map f, q.2.map (fun _ _ h ↦ h)⟩
  let edgePath : F.Path a b :=
    ⟨Walk.cons hab Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [F.ne_of_adj hab])⟩
  have huniq : qF = edgePath := (hF.subsingleton_path a b).elim qF edgePath
  have hmem : s(a, b) ∈ qF.1.edges := by
    rw [huniq]
    simp [edgePath]
  have heq_edges : qF.1.edges = q.1.edges := by
    simp [qF, f]
  rw [heq_edges] at hmem
  exact hq_edges s(a, b) hmem rfl

private lemma walk_split_of_mem_edges_nodup {G : SimpleGraph V} {x y a b : V}
    (w : G.Walk x y) (hmem : s(a, b) ∈ w.edges) (hnodup : w.edges.Nodup) :
    ∃ (u₁ u₂ : V) (w₁ : G.Walk x u₁) (w₂ : G.Walk u₂ y),
      ((u₁ = a ∧ u₂ = b) ∨ (u₁ = b ∧ u₂ = a)) ∧
      s(a, b) ∉ w₁.edges ∧ s(a, b) ∉ w₂.edges := by
  induction w with
  | nil => simp at hmem
  | @cons x z y hxz w' ih =>
    simp only [Walk.edges_cons, List.mem_cons, List.nodup_cons] at hmem hnodup
    rcases hmem with hhead | htail
    · refine ⟨x, z, Walk.nil, w', ?_, by simp, ?_⟩
      · exact Sym2.eq_iff.mp hhead.symm
      · rw [← hhead] at hnodup
        exact hnodup.1
    · obtain ⟨u₁, u₂, w₁', w₂, hu, hw₁', hw₂⟩ := ih htail hnodup.2
      refine ⟨u₁, u₂, Walk.cons hxz w₁', w₂, hu, ?_, hw₂⟩
      simp only [Walk.edges_cons, List.mem_cons, not_or]
      exact ⟨fun heq ↦ hnodup.1 (heq ▸ htail), hw₁'⟩

private lemma reachable_of_walk_not_mem_edge {F : SimpleGraph V} {a b x y : V}
    (w : (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Walk x y) (hnot : s(a, b) ∉ w.edges) :
    F.Reachable x y := by
  refine ⟨w.transfer F fun e he ↦ ?_⟩
  have hmem : e ∈ (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet := w.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_sup, Set.mem_union] at hmem
  rcases hmem with hF | hE
  · exact hF
  · rw [SimpleGraph.edgeSet_fromEdgeSet] at hE
    exact False.elim (hnot (Set.mem_singleton_iff.mp hE.1 ▸ he))

private lemma isAcyclic_sup_fromEdgeSet_singleton {F : SimpleGraph V}
    (hF : F.IsAcyclic) {a b : V} (hab : ¬ F.Reachable a b) :
    (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsAcyclic := by
  intro x c hc
  by_cases hmem : s(a, b) ∈ c.edges
  · obtain ⟨u₁, u₂, w₁, w₂, hu, hw₁, hw₂⟩ :=
      walk_split_of_mem_edges_nodup c hmem hc.isTrail.edges_nodup
    have hnot : s(a, b) ∉ (w₂.append w₁).edges := by
      simp [Walk.edges_append, hw₁, hw₂]
    have hreach : F.Reachable u₂ u₁ := reachable_of_walk_not_mem_edge (w₂.append w₁) hnot
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab hreach.symm
    · exact hab hreach
  · have hsub : ∀ e ∈ c.edges, e ∈ F.edgeSet := by
      intro e he
      have hm : e ∈ (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet :=
        c.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_sup, Set.mem_union] at hm
      rcases hm with h1 | h2
      · exact h1
      · rw [SimpleGraph.edgeSet_fromEdgeSet] at h2
        exact False.elim (hmem (Set.mem_singleton_iff.mp h2.1 ▸ he))
    exact hF (c.transfer F hsub) (hc.transfer hsub)

private lemma reachable_sup_fromEdgeSet_singleton {F : SimpleGraph V} {a b x y : V}
    (h : (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Reachable x y) :
    F.Reachable x y ∨ (F.Reachable x a ∧ F.Reachable b y) ∨
      (F.Reachable x b ∧ F.Reachable a y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons x z y hxz w' ih =>
    rcases hxz with hF | hE
    · have hrxz : F.Reachable x z := hF.reachable
      rcases ih with hzy | ⟨hza, hby⟩ | ⟨hzb, hay⟩
      · exact Or.inl (hrxz.trans hzy)
      · exact Or.inr (Or.inl ⟨hrxz.trans hza, hby⟩)
      · exact Or.inr (Or.inr ⟨hrxz.trans hzb, hay⟩)
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
      rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hby | ⟨_, hby⟩ | ⟨_, hay⟩
        · exact Or.inr (Or.inl ⟨Reachable.refl _, hby⟩)
        · exact Or.inr (Or.inl ⟨Reachable.refl _, hby⟩)
        · exact Or.inl hay
      · rcases ih with hay | ⟨_, hby⟩ | ⟨_, hay⟩
        · exact Or.inr (Or.inr ⟨Reachable.refl _, hay⟩)
        · exact Or.inl hby
        · exact Or.inr (Or.inr ⟨Reachable.refl _, hay⟩)

private lemma isLinearForest_sup_fromEdgeSet_singleton [Finite V] {F : SimpleGraph V}
    (hF : F.IsLinearForest) {a b : V} (hab : ¬ F.Reachable a b)
    (hda : (F.neighborSet a).ncard ≤ 1) (hdb : (F.neighborSet b).ncard ≤ 1) :
    (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsLinearForest := by
  have hne : a ≠ b := fun heq ↦ hab (heq ▸ Reachable.refl _)
  rw [SimpleGraph.isLinearForest_iff_of_finite] at hF ⊢
  refine ⟨isAcyclic_sup_fromEdgeSet_singleton hF.1 hab, fun x ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa
    have hsub : (F ⊔ SimpleGraph.fromEdgeSet {s(x, b)}).neighborSet x ⊆
        insert b (F.neighborSet x) := by
      intro y hy
      rw [SimpleGraph.mem_neighborSet] at hy
      rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
      rcases hy with h1 | h2
      · exact Or.inr h1
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2.1 with ⟨_, rfl⟩ | ⟨hxb, _⟩
        · exact Or.inl rfl
        · exact False.elim (hne hxb)
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle := Set.ncard_insert_le b (F.neighborSet x)
    omega
  · by_cases hxb : x = b
    · subst hxb
      have hsub : (F ⊔ SimpleGraph.fromEdgeSet {s(a, x)}).neighborSet x ⊆
          insert a (F.neighborSet x) := by
        intro y hy
        rw [SimpleGraph.mem_neighborSet] at hy
        rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
        rcases hy with h1 | h2
        · exact Or.inr h1
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
          rcases h2.1 with ⟨hxa', _⟩ | ⟨_, rfl⟩
          · exact False.elim (hne hxa'.symm)
          · exact Or.inl rfl
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle := Set.ncard_insert_le a (F.neighborSet x)
      omega
    · have heq : (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).neighborSet x = F.neighborSet x := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, sup_adj, SimpleGraph.fromEdgeSet_adj,
          Set.mem_singleton_iff, Sym2.eq_iff, hxa, hxb, false_and, or_self, or_false]
      rw [heq]
      exact hF.2 x

private lemma ncard_edgeSet_sup_fromEdgeSet_singleton [Finite V] (F : SimpleGraph V)
    {a b : V} (hne : a ≠ b) (hnadj : ¬ F.Adj a b) :
    (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet.ncard = F.edgeSet.ncard + 1 := by
  have hmem : s(a, b) ∉ F.edgeSet := hnadj
  have heq : (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet = insert s(a, b) F.edgeSet := by
    ext e
    simp only [SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨rfl, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, by simp [hne]⟩
      · exact Or.inl h
  rw [heq, Set.ncard_insert_of_notMem hmem (Set.toFinite _)]

private lemma ncard_edgeSet_deleteEdges_singleton (F : SimpleGraph V)
    {a b : V} (hab : F.Adj a b) :
    (F.deleteEdges {s(a, b)}).edgeSet.ncard = F.edgeSet.ncard - 1 := by
  rw [SimpleGraph.edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_of_mem hab

private lemma ncard_neighborSet_sup_fromEdgeSet_singleton_of_ne (F : SimpleGraph V)
    {a b x : V} (hxa : x ≠ a) (hxb : x ≠ b) :
    ((F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).neighborSet x).ncard = (F.neighborSet x).ncard := by
  have heq : (F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).neighborSet x = F.neighborSet x := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, sup_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, hxa, hxb, false_and, or_self, or_false]
  rw [heq]

private lemma ncard_neighborSet_deleteEdges_singleton_left (F : SimpleGraph V)
    {a b : V} (hab : F.Adj a b) :
    ((F.deleteEdges {s(a, b)}).neighborSet a).ncard = (F.neighborSet a).ncard - 1 := by
  have heq : (F.deleteEdges {s(a, b)}).neighborSet a = F.neighborSet a \ {b} := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨hay, hne⟩
      exact ⟨hay, fun hyb ↦ hne (Or.inl ⟨trivial, hyb⟩)⟩
    · rintro ⟨hay, hyb⟩
      refine ⟨hay, ?_⟩
      rintro (⟨_, rfl⟩ | ⟨hab', _⟩)
      · exact hyb rfl
      · exact F.ne_of_adj hab hab'
  rw [heq]
  exact Set.ncard_sdiff_singleton_of_mem hab

end AcyclicEdgeSurgery

section PathGraphHelpers

private lemma ncard_edgeSet_pathGraph (m : ℕ) : (pathGraph m).edgeSet.ncard = m - 1 := by
  classical
  let f : Fin (m - 1) ↪ Sym2 (Fin m) :=
    ⟨fun i ↦ s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      apply Fin.ext
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have h1' : i.val = j.val := by simpa using congrArg Fin.val h1
        exact h1'
      · have h1' : i.val = j.val + 1 := by simpa using congrArg Fin.val h1
        have h2' : i.val + 1 = j.val := by simpa using congrArg Fin.val h2
        omega⟩
  have hset : (pathGraph m).edgeFinset = Finset.univ.map f := by
    ext e
    refine Sym2.ind (fun a b ↦ ?_) e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj,
      Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · refine ⟨⟨a.val, by omega⟩, ?_⟩
        change s((⟨a.val, by omega⟩ : Fin m), (⟨a.val + 1, by omega⟩ : Fin m)) = s(a, b)
        rw [Sym2.eq_iff]
        exact Or.inl ⟨Fin.ext rfl, Fin.ext h⟩
      · refine ⟨⟨b.val, by omega⟩, ?_⟩
        change s((⟨b.val, by omega⟩ : Fin m), (⟨b.val + 1, by omega⟩ : Fin m)) = s(a, b)
        rw [Sym2.eq_iff]
        exact Or.inr ⟨Fin.ext rfl, Fin.ext h⟩
    · rintro ⟨i, hi⟩
      change s((⟨i.val, by omega⟩ : Fin m), (⟨i.val + 1, by omega⟩ : Fin m)) = s(a, b) at hi
      rw [Sym2.eq_iff] at hi
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1' : i.val = a.val := by simpa using congrArg Fin.val h1
        have h2' : i.val + 1 = b.val := by simpa using congrArg Fin.val h2
        omega
      · right
        have h1' : i.val = b.val := by simpa using congrArg Fin.val h1
        have h2' : i.val + 1 = a.val := by simpa using congrArg Fin.val h2
        omega
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hset, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]

private lemma ncard_neighborSet_pathGraph_zero_le_one {m : ℕ} (hm : 0 < m) :
    ((pathGraph m).neighborSet ⟨0, hm⟩).ncard ≤ 1 := by
  classical
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  rw [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hx hy
  dsimp only at hx hy
  apply Fin.ext
  omega

private lemma ncard_neighborSet_pathGraph_last_le_one {m : ℕ} (hm : 0 < m) :
    ((pathGraph m).neighborSet ⟨m - 1, by omega⟩).ncard ≤ 1 := by
  classical
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  rw [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hx hy
  dsimp only at hx hy
  apply Fin.ext
  omega

private lemma eq_zero_or_last_of_ncard_neighborSet_pathGraph_le_one {m : ℕ} {i : Fin m}
    (hi : ((pathGraph m).neighborSet i).ncard ≤ 1) : i.val = 0 ∨ i.val = m - 1 := by
  classical
  by_contra h
  push Not at h
  let u₁ : Fin m := ⟨i.val - 1, by omega⟩
  let u₂ : Fin m := ⟨i.val + 1, by omega⟩
  have h1 : u₁ ∈ (pathGraph m).neighborFinset i := by
    rw [SimpleGraph.mem_neighborFinset, pathGraph_adj]
    right
    simp only [u₁]
    omega
  have h2 : u₂ ∈ (pathGraph m).neighborFinset i := by
    rw [SimpleGraph.mem_neighborFinset, pathGraph_adj]
    left
    rfl
  have hne : u₁ ≠ u₂ := by
    intro heq
    have : u₁.val = u₂.val := congrArg Fin.val heq
    simp only [u₁, u₂] at this
    omega
  have hsub : ({u₁, u₂} : Finset (Fin m)) ⊆ (pathGraph m).neighborFinset i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset] at hcard
  omega

private def pathGraphRev (m : ℕ) : pathGraph m ≃g pathGraph m where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    omega

private lemma card_filter_add_card_filter_le_sub_one {m : ℕ} (hm : 1 ≤ m)
    (P Q : Fin m → Prop) [DecidablePred P] [DecidablePred Q]
    (hP0 : ¬ P ⟨0, by omega⟩) (hQlast : ¬ Q ⟨m - 1, by omega⟩)
    (hpair : ∀ (i : ℕ) (hi : i + 1 < m), ¬ (P ⟨i + 1, hi⟩ ∧ Q ⟨i, by omega⟩)) :
    (Finset.univ.filter P).card + (Finset.univ.filter Q).card ≤ m - 1 := by
  let f : Fin (m - 1) ↪ Fin m :=
    ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun i j h ↦ by
      apply Fin.ext
      have h' : i.val + 1 = j.val + 1 := by simpa using congrArg Fin.val h
      omega⟩
  let g : Fin (m - 1) ↪ Fin m :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ by
      apply Fin.ext
      simpa using congrArg Fin.val h⟩
  let A : Finset (Fin (m - 1)) := Finset.univ.filter fun i ↦ P (f i)
  let B : Finset (Fin (m - 1)) := Finset.univ.filter fun i ↦ Q (g i)
  have hA : Finset.univ.filter P ⊆ A.map f := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hj0 : j.val ≠ 0 := by
      intro h0
      have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
      exact hP0 (hjeq ▸ hj.2)
    have hfj : f ⟨j.val - 1, by omega⟩ = j := by
      apply Fin.ext
      change (j.val - 1) + 1 = j.val
      omega
    rw [Finset.mem_map]
    refine ⟨⟨j.val - 1, by omega⟩, ?_, hfj⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hfj.symm ▸ hj.2⟩
  have hB : Finset.univ.filter Q ⊆ B.map g := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hjl : j.val ≠ m - 1 := by
      intro hl
      have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext hl
      exact hQlast (hjeq ▸ hj.2)
    rw [Finset.mem_map]
    refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj.2⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rw [Finset.mem_filter] at hiA hiB
    exact hpair i.val (by omega) ⟨hiA.2, hiB.2⟩
  have hleA : (Finset.univ.filter P).card ≤ A.card := by
    simpa [Finset.card_map] using Finset.card_le_card hA
  have hleB : (Finset.univ.filter Q).card ≤ B.card := by
    simpa [Finset.card_map] using Finset.card_le_card hB
  have hAB : A.card + B.card ≤ m - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (m - 1))).card := Finset.card_le_univ _
      _ = m - 1 := by simp
  omega

end PathGraphHelpers

section ComponentDecomposition

variable {V : Type*}

private lemma ncard_neighborSet_induce_connectedComponent (F : SimpleGraph V)
    (c : F.ConnectedComponent) (w : V) (hw : w ∈ c.supp) :
    ((F.induce c.supp).neighborSet ⟨w, hw⟩).ncard = (F.neighborSet w).ncard := by
  have himg : Subtype.val '' ((F.induce c.supp).neighborSet ⟨w, hw⟩) = F.neighborSet w := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists, SimpleGraph.induce_adj]
    constructor
    · rintro ⟨_, _, hwy, rfl⟩
      exact hwy
    · intro hwy
      have hy : y ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hw ⊢
        rw [← hw]
        exact ConnectedComponent.sound hwy.symm.reachable
      exact ⟨y, hy, hwy, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma ncard_neighborSet_iso {W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (x : V) :
    (G₂.neighborSet (e x)).ncard = (G₁.neighborSet x).ncard := by
  have himg : e '' (G₁.neighborSet x) = G₂.neighborSet (e x) := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ e.map_rel_iff.mpr hz,
      fun hy ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma ncard_edgeSet_eq_sum_connectedComponent_ncard_sub_one [Finite V]
    (F : SimpleGraph V) (hF : F.IsLinearForest) [Fintype F.ConnectedComponent] :
    F.edgeSet.ncard = ∑ c : F.ConnectedComponent, (c.supp.ncard - 1) := by
  have _ := Fintype.ofFinite V
  classical
  let mapEdge (c : F.ConnectedComponent) : Sym2 c.supp ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let edgesIn (c : F.ConnectedComponent) : Finset (Sym2 V) :=
    (F.induce c.supp).edgeFinset.map (mapEdge c)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset F.ConnectedComponent) edgesIn := by
    intro c₁ _ c₂ _ hne
    change Disjoint (edgesIn c₁) (edgesIn c₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [edgesIn, Finset.mem_map, mapEdge, Function.Embedding.coeFn_mk] at he₁ he₂
    obtain ⟨e₁, _, rfl⟩ := he₁
    obtain ⟨e₂, _, heq⟩ := he₂
    refine Sym2.ind (fun a₁ b₁ heq' ↦ ?_) e₁ heq
    refine Sym2.ind (fun a₂ b₂ heq'' ↦ ?_) e₂ heq'
    change s(a₂.val, b₂.val) = s(a₁.val, b₁.val) at heq''
    rw [Sym2.eq_iff] at heq''
    have hc1 : F.connectedComponentMk a₁.val = c₁ := a₁.property
    have hc2 : F.connectedComponentMk a₂.val = c₂ := a₂.property
    have hc2b : F.connectedComponentMk b₂.val = c₂ := b₂.property
    rcases heq'' with ⟨h, _⟩ | ⟨_, h⟩
    · exact hne (hc1.symm.trans (h ▸ hc2))
    · exact hne (hc1.symm.trans (h ▸ hc2b))
  have hunion : Finset.univ.biUnion edgesIn = F.edgeFinset := by
    ext e
    refine Sym2.ind (fun x y ↦ ?_) e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, edgesIn, Finset.mem_map,
      mapEdge, Function.Embedding.coeFn_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨c, e', he', heq⟩
      refine Sym2.ind (fun a b he' heq' ↦ ?_) e' he' heq
      change s(a.val, b.val) = s(x, y) at heq'
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he'
      · exact he'.symm
    · intro hxy
      let c := F.connectedComponentMk x
      have hx : x ∈ c.supp := rfl
      have hy : y ∈ c.supp := ConnectedComponent.sound hxy.symm.reachable
      exact ⟨c, s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.card_map, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  obtain ⟨m, _, ⟨e⟩⟩ :=
    (SimpleGraph.isLinearForest_iff_forall_connectedComponent_iso_pathGraph F).mp hF c
  have hcardV : c.supp.ncard = m := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]
  have hcardE : (F.induce c.supp).edgeSet.ncard = (pathGraph m).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e.mapEdgeSet]
  rw [hcardE, ncard_edgeSet_pathGraph, hcardV]

private lemma ncard_neighborSet_eq_sum_inter_connectedComponent [Finite V]
    (G F : SimpleGraph V) [Fintype F.ConnectedComponent] (u : V) :
    (G.neighborSet u).ncard = ∑ c : F.ConnectedComponent, (G.neighborSet u ∩ c.supp).ncard := by
  have _ := Fintype.ofFinite V
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F.ConnectedComponent))
      (fun c : F.ConnectedComponent ↦ G.neighborFinset u ∩ c.supp.toFinset) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_inter, Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hw₁ hw₂
    exact hne (hw₁.2.symm.trans hw₂.2)
  have hunion : Finset.univ.biUnion (fun c : F.ConnectedComponent ↦
      G.neighborFinset u ∩ c.supp.toFinset) = G.neighborFinset u := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, Set.mem_toFinset,
      ConnectedComponent.mem_supp_iff]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨F.connectedComponentMk w, h, rfl⟩⟩
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, ← hunion,
    Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborSet]

end ComponentDecomposition

section StableAndStrongClosure

variable {V : Type*}

private lemma reachable_along_path_deleteEdges {L' : SimpleGraph V}
    {c : L'.ConnectedComponent} {m : ℕ} (e : L'.induce c.supp ≃g pathGraph m)
    {i : ℕ} (hi : i + 1 < m) (k : ℕ) (hk : k ≤ i) :
    (L'.deleteEdges {s((e.symm ⟨i, by omega⟩).val, (e.symm ⟨i + 1, hi⟩).val)}).Reachable
      (e.symm ⟨0, by omega⟩).val (e.symm ⟨k, by omega⟩).val := by
  induction k with
  | zero => exact Reachable.refl _
  | succ k ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨?_, ?_⟩
    · have hadj : (pathGraph m).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
        rw [pathGraph_adj]
        left
        rfl
      exact e.symm.map_rel_iff.mpr hadj
    · rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · have h1' : k = i := by simpa using congrArg Fin.val (e.symm.injective (Subtype.ext h1))
        omega
      · have h1' : k = i + 1 := by
          simpa using congrArg Fin.val (e.symm.injective (Subtype.ext h1))
        omega

private lemma component_deg_sum_le [Fintype V] {n s : ℕ} (hn : Fintype.card V = n)
    {G L' : SimpleGraph V} (hG : LinearForestFree n s G) (hL'_le : L' ≤ G)
    (hL'_lf : L'.IsLinearForest) (hs : 1 ≤ s) (hL'_card : L'.edgeSet.ncard = s - 1)
    {u v : V} (hnadj : ¬ G.Adj u v)
    (hc_ne : L'.connectedComponentMk u ≠ L'.connectedComponentMk v)
    (hdu : (L'.neighborSet u).ncard ≤ 1) (hdv : (L'.neighborSet v).ncard ≤ 1)
    (c : L'.ConnectedComponent) (hcv : c ≠ L'.connectedComponentMk v) :
    (G.neighborSet u ∩ c.supp).ncard + (G.neighborSet v ∩ c.supp).ncard ≤ c.supp.ncard - 1 := by
  classical
  have hG_lt : ∀ H : SimpleGraph V, H ≤ G → H.IsLinearForest → H.edgeSet.ncard < s := by
    intro H hHG hHlf
    have hlt := (linearForestFree_iff_forall_le_edgeFinset_lt hn G).mp hG H hHG hHlf
    rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  -- Helper: adding an edge in `G` between two endpoints in distinct components contradicts `hG`.
  have hno_merge : ∀ a b : V, G.Adj a b → ¬ L'.Reachable a b →
      (L'.neighborSet a).ncard ≤ 1 → (L'.neighborSet b).ncard ≤ 1 → False := by
    intro a b hab hnr hda hdb
    let H := L' ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
    have hHG : H ≤ G := sup_le hL'_le fun x y hxy ↦ by
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    have hHlf : H.IsLinearForest :=
      isLinearForest_sup_fromEdgeSet_singleton hL'_lf hnr hda hdb
    have hHcard : H.edgeSet.ncard = L'.edgeSet.ncard + 1 :=
      ncard_edgeSet_sup_fromEdgeSet_singleton L' (G.ne_of_adj hab) fun h ↦ hnr h.reachable
    have hlt := hG_lt H hHG hHlf
    omega
  -- Choose an isomorphism `e : L'.induce c.supp ≃g pathGraph m`, oriented so `u ↦ 0` if `c = c_u`.
  obtain ⟨m, hm, ⟨e₀⟩⟩ :=
    (SimpleGraph.isLinearForest_iff_forall_connectedComponent_iso_pathGraph L').mp hL'_lf c
  have hm_eq : c.supp.ncard = m := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e₀.toEquiv, Nat.card_fin]
  have hex_iso : ∃ e : L'.induce c.supp ≃g pathGraph m,
      (hu : u ∈ c.supp) → (e ⟨u, hu⟩).val = 0 := by
    by_cases huc : u ∈ c.supp
    · have hdu_ind : ((pathGraph m).neighborSet (e₀ ⟨u, huc⟩)).ncard ≤ 1 := by
        rw [ncard_neighborSet_iso e₀ ⟨u, huc⟩,
          ncard_neighborSet_induce_connectedComponent L' c u huc]
        exact hdu
      rcases eq_zero_or_last_of_ncard_neighborSet_pathGraph_le_one hdu_ind with h0 | hlast
      · exact ⟨e₀, fun _ ↦ h0⟩
      · refine ⟨e₀.trans (pathGraphRev m), fun _ ↦ ?_⟩
        simp only [RelIso.trans_apply, pathGraphRev, RelIso.coe_fn_mk, Fin.revPerm_apply,
          Fin.val_rev]
        omega
    · exact ⟨e₀, fun hu ↦ False.elim (huc hu)⟩
  obtain ⟨e, heu⟩ := hex_iso
  let x : Fin m → V := fun j ↦ (e.symm j).val
  have hx_inj : Function.Injective x := fun j₁ j₂ h ↦ e.symm.injective (Subtype.ext h)
  have hx_mem : ∀ j : Fin m, x j ∈ c.supp := fun j ↦ (e.symm j).property
  have hcard_u : (G.neighborSet u ∩ c.supp).ncard =
      (Finset.univ.filter fun j : Fin m ↦ G.Adj u (x j)).card := by
    let ψ : Fin m ↪ V := ⟨x, hx_inj⟩
    have hset : (G.neighborSet u ∩ c.supp) =
        (((Finset.univ.filter fun j : Fin m ↦ G.Adj u (x j)).map ψ : Finset V) : Set V) := by
      ext w
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, ψ, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hadj, hw⟩
        exact ⟨e ⟨w, hw⟩, by simpa [x] using hadj, by simp [x]⟩
      · rintro ⟨j, hadj, rfl⟩
        exact ⟨hadj, hx_mem j⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_map]
  have hcard_v : (G.neighborSet v ∩ c.supp).ncard =
      (Finset.univ.filter fun j : Fin m ↦ G.Adj v (x j)).card := by
    let ψ : Fin m ↪ V := ⟨x, hx_inj⟩
    have hset : (G.neighborSet v ∩ c.supp) =
        (((Finset.univ.filter fun j : Fin m ↦ G.Adj v (x j)).map ψ : Finset V) : Set V) := by
      ext w
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, ψ, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hadj, hw⟩
        exact ⟨e ⟨w, hw⟩, by simpa [x] using hadj, by simp [x]⟩
      · rintro ⟨j, hadj, rfl⟩
        exact ⟨hadj, hx_mem j⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_map]
  rw [hcard_u, hcard_v, hm_eq]
  refine card_filter_add_card_filter_le_sub_one hm
    (fun j ↦ G.Adj u (x j)) (fun j ↦ G.Adj v (x j)) ?_ ?_ ?_
  · -- `¬ G.Adj u (x 0)`
    intro hadj
    by_cases huc : u ∈ c.supp
    · have hx0 : x ⟨0, by omega⟩ = u := by
        have h0 : e ⟨u, huc⟩ = ⟨0, by omega⟩ := Fin.ext (heu huc)
        simpa [x, h0] using congrArg Subtype.val (e.symm_apply_apply ⟨u, huc⟩)
      exact G.loopless.irrefl u (hx0 ▸ hadj)
    · have hnr : ¬ L'.Reachable u (x ⟨0, by omega⟩) := by
        intro hreach
        apply huc
        rw [ConnectedComponent.mem_supp_iff]
        have hx0c : L'.connectedComponentMk (x ⟨0, by omega⟩) = c := hx_mem ⟨0, by omega⟩
        exact (ConnectedComponent.sound hreach).trans hx0c
      have hdx0 : (L'.neighborSet (x ⟨0, by omega⟩)).ncard ≤ 1 := by
        rw [← ncard_neighborSet_induce_connectedComponent L' c _ (hx_mem ⟨0, by omega⟩)]
        have hd : ((L'.induce c.supp).neighborSet (e.symm ⟨0, by omega⟩)).ncard =
            ((pathGraph m).neighborSet ⟨0, by omega⟩).ncard :=
          ncard_neighborSet_iso e.symm ⟨0, by omega⟩
        rw [hd]
        exact ncard_neighborSet_pathGraph_zero_le_one (by omega)
      exact hno_merge u (x ⟨0, by omega⟩) hadj hnr hdu hdx0
  · -- `¬ G.Adj v (x (m - 1))`
    intro hadj
    have hnr : ¬ L'.Reachable v (x ⟨m - 1, by omega⟩) := by
      intro hreach
      apply hcv
      have hxmc : L'.connectedComponentMk (x ⟨m - 1, by omega⟩) = c :=
        hx_mem ⟨m - 1, by omega⟩
      exact hxmc.symm.trans (ConnectedComponent.sound hreach.symm)
    have hdxm : (L'.neighborSet (x ⟨m - 1, by omega⟩)).ncard ≤ 1 := by
      rw [← ncard_neighborSet_induce_connectedComponent L' c _ (hx_mem ⟨m - 1, by omega⟩)]
      have hd : ((L'.induce c.supp).neighborSet (e.symm ⟨m - 1, by omega⟩)).ncard =
          ((pathGraph m).neighborSet ⟨m - 1, by omega⟩).ncard :=
        ncard_neighborSet_iso e.symm ⟨m - 1, by omega⟩
      rw [hd]
      exact ncard_neighborSet_pathGraph_last_le_one (by omega)
    exact hno_merge v (x ⟨m - 1, by omega⟩) hadj hnr hdv hdxm
  · -- `¬ (G.Adj u (x (i + 1)) ∧ G.Adj v (x i))`
    intro i hi ⟨hux, hvx⟩
    let xi := x ⟨i, by omega⟩
    let xi1 := x ⟨i + 1, hi⟩
    have hxi_adj : L'.Adj xi xi1 := by
      have hadj : (pathGraph m).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
        rw [pathGraph_adj]
        left
        rfl
      exact e.symm.map_rel_iff.mpr hadj
    have hL'_pos : 1 ≤ L'.edgeSet.ncard := by
      have hne : L'.edgeSet.Nonempty := ⟨s(xi, xi1), hxi_adj⟩
      exact (Set.ncard_pos (Set.toFinite _)).mpr hne
    -- If `u = xi`, then `G.Adj v u`, contradicting `hnadj`.
    by_cases huxi : u = xi
    · exact hnadj (huxi ▸ hvx.symm)
    -- Delete edge `s(xi, xi1)` from `L'`, then add `s(u, xi1)` and `s(v, xi)`.
    let L'' := L'.deleteEdges {s(xi, xi1)}
    have hL''_le_L' : L'' ≤ L' := SimpleGraph.deleteEdges_le _
    have hL''_le_G : L'' ≤ G := hL''_le_L'.trans hL'_le
    have hL''_lf : L''.IsLinearForest := isLinearForest_deleteEdges hL'_lf _
    have hL''_card : L''.edgeSet.ncard = L'.edgeSet.ncard - 1 :=
      ncard_edgeSet_deleteEdges_singleton L' hxi_adj
    have hL'_ac := ((SimpleGraph.isLinearForest_iff_of_finite L').mp hL'_lf).1
    have hL'_deg := ((SimpleGraph.isLinearForest_iff_of_finite L').mp hL'_lf).2
    have hnr_xi_xi1 : ¬ L''.Reachable xi xi1 :=
      not_reachable_deleteEdges_singleton_of_isAcyclic hL'_ac hxi_adj
    have hnr_u_xi1 : ¬ L''.Reachable u xi1 := by
      by_cases huc : u ∈ c.supp
      · have hx0 : x ⟨0, by omega⟩ = u := by
          have h0 : e ⟨u, huc⟩ = ⟨0, by omega⟩ := Fin.ext (heu huc)
          simpa [x, h0] using congrArg Subtype.val (e.symm_apply_apply ⟨u, huc⟩)
        have hreach_u_xi : L''.Reachable u xi := by
          simpa [hx0, x, xi, xi1, L''] using
            reachable_along_path_deleteEdges e hi i le_rfl
        exact fun h ↦ hnr_xi_xi1 (hreach_u_xi.symm.trans h)
      · intro h
        apply huc
        rw [ConnectedComponent.mem_supp_iff]
        have hr' : L'.Reachable u xi1 := h.mono hL''_le_L'
        have hx1c : L'.connectedComponentMk xi1 = c := hx_mem ⟨i + 1, hi⟩
        exact (ConnectedComponent.sound hr').trans hx1c
    have hd_L''_u : (L''.neighborSet u).ncard ≤ 1 :=
      (Set.ncard_le_ncard (SimpleGraph.neighborSet_mono hL''_le_L' u) (Set.toFinite _)).trans hdu
    have hd_L''_v : (L''.neighborSet v).ncard ≤ 1 :=
      (Set.ncard_le_ncard (SimpleGraph.neighborSet_mono hL''_le_L' v) (Set.toFinite _)).trans hdv
    have hd_L''_xi : (L''.neighborSet xi).ncard ≤ 1 := by
      have h1 : (L''.neighborSet xi).ncard = (L'.neighborSet xi).ncard - 1 :=
        ncard_neighborSet_deleteEdges_singleton_left L' hxi_adj
      have h2 := hL'_deg xi
      omega
    have hd_L''_xi1 : (L''.neighborSet xi1).ncard ≤ 1 := by
      have hsym : L'' = L'.deleteEdges {s(xi1, xi)} := by
        simp [L'', Sym2.eq_swap]
      have h1 : (L''.neighborSet xi1).ncard = (L'.neighborSet xi1).ncard - 1 := by
        rw [hsym]
        exact ncard_neighborSet_deleteEdges_singleton_left L' hxi_adj.symm
      have h2 := hL'_deg xi1
      omega
    -- Step 1: add `s(u, xi1)` to `L''`.
    let L₁ := L'' ⊔ SimpleGraph.fromEdgeSet {s(u, xi1)}
    have hL₁_le_G : L₁ ≤ G := sup_le hL''_le_G fun a b hab ↦ by
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hux
      · exact hux.symm
    have hL₁_lf : L₁.IsLinearForest :=
      isLinearForest_sup_fromEdgeSet_singleton hL''_lf hnr_u_xi1 hd_L''_u hd_L''_xi1
    have hL₁_card : L₁.edgeSet.ncard = L''.edgeSet.ncard + 1 :=
      ncard_edgeSet_sup_fromEdgeSet_singleton L'' (G.ne_of_adj hux) fun h ↦
        hnr_u_xi1 h.reachable
    -- Check `v` is not reachable from `xi` in `L₁`, and `v, xi ∉ {u, xi1}`.
    have hnr_v_c : ∀ y ∈ c.supp, ¬ L''.Reachable v y := fun y hy hr ↦
      hcv ((show L'.connectedComponentMk y = c from hy).symm.trans
        (ConnectedComponent.sound (hr.mono hL''_le_L').symm))
    have hnr_v_u : ¬ L''.Reachable v u := fun hr ↦
      hc_ne (ConnectedComponent.sound (hr.mono hL''_le_L').symm)
    have hnr_v_xi_L₁ : ¬ L₁.Reachable v xi := by
      intro hr
      rcases reachable_sup_fromEdgeSet_singleton hr with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact hnr_v_c xi (hx_mem ⟨i, by omega⟩) h1
      · exact hnr_v_u h2
      · exact hnr_v_c xi1 (hx_mem ⟨i + 1, hi⟩) h3
    have hvu : v ≠ u := fun h ↦ hc_ne (h ▸ rfl)
    have hvxi1 : v ≠ xi1 := fun h ↦ hnr_v_c xi1 (hx_mem ⟨i + 1, hi⟩) (h ▸ Reachable.refl _)
    have hxiu : xi ≠ u := fun h ↦ huxi h.symm
    have hxixi1 : xi ≠ xi1 := L'.ne_of_adj hxi_adj
    have hd_L₁_v : (L₁.neighborSet v).ncard ≤ 1 := by
      rw [ncard_neighborSet_sup_fromEdgeSet_singleton_of_ne L'' hvu hvxi1]
      exact hd_L''_v
    have hd_L₁_xi : (L₁.neighborSet xi).ncard ≤ 1 := by
      rw [ncard_neighborSet_sup_fromEdgeSet_singleton_of_ne L'' hxiu hxixi1]
      exact hd_L''_xi
    -- Step 2: add `s(v, xi)` to `L₁`.
    let L₂ := L₁ ⊔ SimpleGraph.fromEdgeSet {s(v, xi)}
    have hL₂_le_G : L₂ ≤ G := sup_le hL₁_le_G fun a b hab ↦ by
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvx
      · exact hvx.symm
    have hL₂_lf : L₂.IsLinearForest :=
      isLinearForest_sup_fromEdgeSet_singleton hL₁_lf hnr_v_xi_L₁ hd_L₁_v hd_L₁_xi
    have hL₂_card : L₂.edgeSet.ncard = L₁.edgeSet.ncard + 1 :=
      ncard_edgeSet_sup_fromEdgeSet_singleton L₁ (G.ne_of_adj hvx) fun h ↦
        hnr_v_xi_L₁ h.reachable
    have hlt := hG_lt L₂ hL₂_le_G hL₂_lf
    omega

/-- **Lemma 2.4 (`s`-stability of $\mathcal{L}_{n,s}$-freeness, Ning–Wang 2020,
`main.tex:189-191`)**: For an `n`-vertex graph `G` and vertices `u, v` with
`d_G(u) + d_G(v) ≥ s`, `G` is $\mathcal{L}_{n,s}$-free if and only if
`G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}` is $\mathcal{L}_{n,s}$-free. -/
theorem lemma_s_stable {V : Type*} [Fintype V] {n s : ℕ}
    (hn : Fintype.card V = n) (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hdeg : s ≤ G.degree u + G.degree v) :
    LinearForestFree n s G ↔
      LinearForestFree n s (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  classical
  refine ⟨fun hG ↦ ?_, fun hsup ↦ hsup.mono le_sup_left⟩
  by_cases huv : u = v
  · subst huv
    have hbot : SimpleGraph.fromEdgeSet ({s(u, u)} : Set (Sym2 V)) = ⊥ := by
      ext x y
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, bot_adj,
        iff_false, not_and]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hne
      · exact hne rfl
      · exact hne rfl
    simpa [hbot] using hG
  by_cases hadj : G.Adj u v
  · have hle : SimpleGraph.fromEdgeSet {s(u, v)} ≤ G := by
      intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    simpa [sup_eq_left.mpr hle] using hG
  -- Now `u ≠ v` and `¬ G.Adj u v`.
  rw [linearForestFree_iff_forall_le_edgeFinset_lt hn]
  intro L₀ _ hL₀_le hL₀_lf
  by_contra hge
  push Not at hge
  obtain ⟨L, hL_le_L₀, hL_lf, hL_ncard⟩ := exists_le_isLinearForest_card_eq hL₀_lf hge
  have hL_le : L ≤ G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := hL_le_L₀.trans hL₀_le
  have hL_card : L.edgeSet.ncard = s := by
    rwa [← Nat.card_coe_set_eq]
  have hL_adj_uv : L.Adj u v := by
    by_contra hnot
    have hL_le_G : L ≤ G := fun x y hxy ↦ by
      rcases hL_le hxy with h1 | h2
      · exact h1
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (hnot hxy)
        · exact False.elim (hnot hxy.symm)
    have hlt := (linearForestFree_iff_forall_le_edgeFinset_lt hn G).mp hG L hL_le_G hL_lf
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hlt
    omega
  have hs : 1 ≤ s := by
    have hpos : 0 < L.edgeSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), hL_adj_uv⟩
    omega
  let L' := L.deleteEdges {s(u, v)}
  have hL'_le_G : L' ≤ G := fun x y hxy ↦ by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
    rcases hL_le hxy.1 with h1 | h2
    · exact h1
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h2
      exact False.elim (hxy.2 h2.1)
  have hL'_lf : L'.IsLinearForest := isLinearForest_deleteEdges hL_lf {s(u, v)}
  have hL'_card : L'.edgeSet.ncard = s - 1 := by
    have hc : L'.edgeSet.ncard = L.edgeSet.ncard - 1 :=
      ncard_edgeSet_deleteEdges_singleton L hL_adj_uv
    omega
  have hL_ac := ((SimpleGraph.isLinearForest_iff_of_finite L).mp hL_lf).1
  have hL_deg := ((SimpleGraph.isLinearForest_iff_of_finite L).mp hL_lf).2
  have hc_ne : L'.connectedComponentMk u ≠ L'.connectedComponentMk v := fun heq ↦
    not_reachable_deleteEdges_singleton_of_isAcyclic hL_ac hL_adj_uv
      (ConnectedComponent.exact heq)
  have hdu : (L'.neighborSet u).ncard ≤ 1 := by
    have h1 : (L'.neighborSet u).ncard = (L.neighborSet u).ncard - 1 :=
      ncard_neighborSet_deleteEdges_singleton_left L hL_adj_uv
    have h2 := hL_deg u
    omega
  have hdv : (L'.neighborSet v).ncard ≤ 1 := by
    have hsym : L' = L.deleteEdges {s(v, u)} := by simp [L', Sym2.eq_swap]
    have h1 : (L'.neighborSet v).ncard = (L.neighborSet v).ncard - 1 := by
      rw [hsym]
      exact ncard_neighborSet_deleteEdges_singleton_left L hL_adj_uv.symm
    have h2 := hL_deg v
    omega
  have hsum_le : ∑ c : L'.ConnectedComponent,
      ((G.neighborSet u ∩ c.supp).ncard + (G.neighborSet v ∩ c.supp).ncard) ≤
      ∑ c : L'.ConnectedComponent, (c.supp.ncard - 1) := by
    refine Finset.sum_le_sum fun c _ ↦ ?_
    by_cases hcv : c = L'.connectedComponentMk v
    · have hcu : c ≠ L'.connectedComponentMk u := fun h ↦ hc_ne (h.symm.trans hcv)
      rw [add_comm]
      exact component_deg_sum_le hn hG hL'_le_G hL'_lf hs hL'_card
        (fun h ↦ hadj h.symm) hc_ne.symm hdv hdu c hcu
    · exact component_deg_sum_le hn hG hL'_le_G hL'_lf hs hL'_card
        hadj hc_ne hdu hdv c hcv
  have hdu_G : (G.neighborSet u).ncard = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
  have hdv_G : (G.neighborSet v).ncard = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
  have hdeg_sum : G.degree u + G.degree v = ∑ c : L'.ConnectedComponent,
      ((G.neighborSet u ∩ c.supp).ncard + (G.neighborSet v ∩ c.supp).ncard) := by
    rw [Finset.sum_add_distrib, ← ncard_neighborSet_eq_sum_inter_connectedComponent G L' u,
      ← ncard_neighborSet_eq_sum_inter_connectedComponent G L' v, hdu_G, hdv_G]
  have hedge_sum : ∑ c : L'.ConnectedComponent, (c.supp.ncard - 1) = s - 1 := by
    rw [← ncard_edgeSet_eq_sum_connectedComponent_ncard_sub_one L' hL'_lf, hL'_card]
  omega

/-- Corollary of Lemma 2.4 (`main.tex:188`): on an `n`-vertex graph, $\mathcal{L}_{n,s}$-freeness
is `s`-stable. -/
theorem isKStable_linearForestFree {V : Type*} [Fintype V] {n s : ℕ}
    (hn : Fintype.card V = n) :
    IsKStable s (LinearForestFree n s : SimpleGraph V → Prop) := by
  classical
  rw [isKStable_def]
  intro G u v _ hdeg hsup
  have hu : (G.neighborSet u).ncard = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
  have hv : (G.neighborSet v).ncard = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
  have hdeg' : s ≤ G.degree u + G.degree v := by omega
  exact (lemma_s_stable hn G hdeg').mpr hsup

/-- **Lemma 2.5 (Strong-closure lemma, `main.tex:194-201`)**: Given an `r`-coloring `c` of an
`n`-vertex graph `G` and vertices `u, v` in distinct color classes (`c u ≠ c v`) with
`d_G(u) + d_G(v) ≥ s`, `G` is $\{K_{r+1}, \mathcal{L}_{n,s}\}$-free if and only if
`G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}` is $\{K_{r+1}, \mathcal{L}_{n,s}\}$-free. -/
theorem lemma_strong_closure {V : Type*} [Fintype V] {n r s : ℕ}
    (hn : Fintype.card V = n) (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin r)) {u v : V} (hcol : c u ≠ c v)
    (hdeg : s ≤ G.degree u + G.degree v) :
    CliqueLinearForestFree n r s G ↔
      CliqueLinearForestFree n r s (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  refine ⟨fun hG ↦ ?_, fun hsup ↦ hsup.mono le_sup_left⟩
  rw [cliqueLinearForestFree_iff] at hG ⊢
  refine ⟨?_, (lemma_s_stable hn G hdeg).mp hG.2⟩
  let c' : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Coloring (Fin r) :=
    SimpleGraph.Coloring.mk (fun x ↦ c x) fun {x y} hxy ↦ by
      rcases hxy with h1 | h2
      · exact c.valid h1
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcol
        · exact hcol.symm
  exact SimpleGraph.Colorable.cliqueFree ⟨c'⟩ (Nat.lt_succ_self r)

end StableAndStrongClosure

end Papers.arxiv_2304_11645
