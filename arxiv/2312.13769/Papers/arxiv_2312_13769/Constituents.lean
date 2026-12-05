module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13769.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Constituent Subtrees, Lemma `lem:basic_red`, and Corollary `cor:path`

Formalization of:
* Constituent subtree properties (`constituentVerts_union`, `constituentVerts_inter`,
  `isTree_constituent`, `constituent_adj_other_iff`, `constituent_degree_eq`,
  `constituent_degree_other`).
* Lemma `lem:basic_red` (`main.tex:448-453`):
  $|E_{fix}(T)| = |E_{fix}(T_1, v_1)| |E_{fix}(T_2, v_2)| + |E_{fix}(T_1)| |E_{fix}(T_2)|$.
* Corollary `cor:path` (`main.tex:486-489`):
  $|E_{fix}(P_n)| = \mathbb{F}_{n - 1}$ for $n \ge 2$, together with the counterexample
  `cor_path_counterexample_one` at $n = 1$.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 1: Constituent Subtrees -/

private lemma not_reachable_deleteEdges_of_tree {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {u v : V} (huv : G.Adj u v) :
    ¬(G.deleteEdges {s(u, v)}).Reachable u v := by
  have hbr : G.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  exact SimpleGraph.isBridge_iff.mp hbr

private lemma reachable_deleteEdges_or {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {u v : V} (huv : G.Adj u v) (x : V) :
    (G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u x
  by_cases hmem : s(u, v) ∈ p.edges
  · right
    have hv : v ∈ p.support := p.snd_mem_support_of_mem_edges hmem
    refine ⟨(p.dropUntil v hv).transfer (G.deleteEdges {s(u, v)}) ?_⟩
    intro e he
    have hpe : e ∈ G.edgeSet := (p.dropUntil v hv).edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
      refine ⟨hpe, fun heq ↦ ?_⟩
      have hsub : s(u, v) ∈ (p.dropUntil v hv).edges := by
        have hse : s(a, b) = s(u, v) := Set.mem_singleton_iff.mp heq
        rwa [← hse]
      have hu_in : u ∈ (p.dropUntil v hv).support :=
        (p.dropUntil v hv).fst_mem_support_of_mem_edges hsub
      have hu_take : u ∈ (p.takeUntil v hv).support := Walk.start_mem_support _
      have hnodup := hp.support_nodup
      rw [← p.take_spec hv, Walk.support_append] at hnodup
      have hne : u ≠ v := huv.ne
      have hu_in_tail : u ∈ (p.dropUntil v hv).support.tail := by
        cases hq : p.dropUntil v hv with
        | nil =>
          rw [hq, Walk.support_nil, List.mem_singleton] at hu_in
          exact False.elim (hne hu_in)
        | cons hadj q' =>
          rw [hq, Walk.support_cons] at hu_in
          rw [Walk.support_cons]
          rcases List.mem_cons.mp hu_in with rfl | htail
          · exact False.elim (hne rfl)
          · exact htail
      exact (List.nodup_append.mp hnodup).2.2 u hu_take u hu_in_tail rfl
  · left
    refine ⟨p.transfer (G.deleteEdges {s(u, v)}) ?_⟩
    intro e he
    have hpe : e ∈ G.edgeSet := p.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
      refine ⟨hpe, fun heq ↦ ?_⟩
      have hse : s(a, b) = s(u, v) := Set.mem_singleton_iff.mp heq
      exact hmem (hse ▸ he)

private lemma not_reachable_both {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {u v x : V} (huv : G.Adj u v)
    (hu : (G.deleteEdges {s(u, v)}).Reachable u x)
    (hv : (G.deleteEdges {s(u, v)}).Reachable v x) : False :=
  not_reachable_deleteEdges_of_tree hT huv (hu.trans hv.symm)

/-- The vertices of the two constituents for an edge `(u, v)` cover the whole vertex set. -/
theorem constituentVerts_union {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (huv : G.Adj u v) :
    constituentVerts G u v ∪ constituentVerts G v u = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_constituentVerts_iff]
  rcases reachable_deleteEdges_or hT huv x with h | h
  · exact Or.inl (Or.inl h)
  · refine Or.inr (Or.inl ?_)
    rwa [Sym2.eq_swap]

/-- The vertices of the two constituents for an edge `(u, v)` intersect in `{u, v}`. -/
theorem constituentVerts_inter {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (huv : G.Adj u v) :
    constituentVerts G u v ∩ constituentVerts G v u = {u, v} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_constituentVerts_iff]
  constructor
  · rintro ⟨hu | rfl, hv | rfl⟩
    · exfalso
      rw [Sym2.eq_swap] at hv
      exact not_reachable_both hT huv hu hv
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl Reachable.rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl Reachable.rfl⟩

/-- Each constituent $T_1$ of a tree `G` for an edge `(u, v)` is itself a tree. -/
theorem isTree_constituent {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (huv : G.Adj u v) : (constituent G u v).IsTree := by
  classical
  have : Nonempty (constituentVerts G u v) := ⟨⟨u, left_mem_constituentVerts G u v⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, isAcyclic_constituent hT.isAcyclic u v⟩
  have hreach_u : ∀ x : constituentVerts G u v,
      (constituent G u v).Reachable ⟨u, left_mem_constituentVerts G u v⟩ x := by
    rintro ⟨x, hx⟩
    rcases mem_constituentVerts_iff.mp hx with hx' | rfl
    · obtain ⟨p⟩ := hx'
      have hp_mem : ∀ z ∈ p.support, z ∈ constituentVerts G u v := fun z hz ↦
        mem_constituentVerts_iff.mpr (Or.inl (p.takeUntil z hz).reachable)
      rw [constituent_eq_induce]
      let f : (G.deleteEdges {s(u, v)}).induce (constituentVerts G u v) →g
          G.induce (constituentVerts G u v) :=
        ⟨id, fun h ↦ SimpleGraph.deleteEdges_le (G := G) {s(u, v)} h⟩
      exact ⟨(p.induce (constituentVerts G u v) hp_mem).map f⟩
    · exact Adj.reachable (constituent_adj_iff.mpr huv)
  exact (hreach_u a).symm.trans (hreach_u b)

/-- In `constituent G u v`, the vertex `v` is adjacent only to `u` and hence has degree 1. -/
theorem constituent_adj_other_iff {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (huv : G.Adj u v) (x : constituentVerts G u v) :
    (constituent G u v).Adj ⟨v, right_mem_constituentVerts G u v⟩ x ↔
      x = ⟨u, left_mem_constituentVerts G u v⟩ := by
  rw [constituent_adj_iff]
  constructor
  · intro hadj
    rcases x with ⟨x, hx⟩
    rcases mem_constituentVerts_iff.mp hx with hx' | rfl
    · ext
      by_contra hne
      have hdel : (G.deleteEdges {s(u, v)}).Adj v x := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hadj, fun heq ↦ ?_⟩
        have hse : s(v, x) = s(u, v) := Set.mem_singleton_iff.mp heq
        rcases Sym2.eq_iff.mp hse with ⟨hvu, _⟩ | ⟨_, hxu⟩
        · exact huv.ne hvu.symm
        · exact hne hxu
      exact not_reachable_both hT huv hx' hdel.reachable
    · exact False.elim (G.loopless.irrefl _ hadj)
  · rintro rfl
    exact huv.symm

/-- For every vertex `x ≠ v` in `constituent G u v`, its neighborhood in `G` is contained in
`constituentVerts G u v`, so its degree in `constituent G u v` equals its degree in `G`. -/
theorem constituent_degree_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (x : constituentVerts G u v) (hxv : x.val ≠ v)
    [Fintype (constituentVerts G u v)] :
    (constituent G u v).degree x = G.degree x.val := by
  classical
  apply degree_constituent_of_neighborSet_subset
  intro w hw
  rw [SimpleGraph.mem_neighborSet] at hw
  rw [mem_constituentVerts_iff]
  rcases mem_constituentVerts_iff.mp x.prop with hx | hx
  · by_cases hwv : w = v
    · exact Or.inr hwv
    · left
      have hdel : (G.deleteEdges {s(u, v)}).Adj x.val w := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hw, fun heq ↦ ?_⟩
        have hse : s(x.val, w) = s(u, v) := Set.mem_singleton_iff.mp heq
        rcases Sym2.eq_iff.mp hse with ⟨_, hwv'⟩ | ⟨hxv', _⟩
        · exact hwv hwv'
        · exact hxv hxv'
      exact hx.trans hdel.reachable
  · exact False.elim (hxv hx)

/-- The degree of `v` in `constituent G u v` is `1`. -/
theorem constituent_degree_other {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    {u v : V} (huv : G.Adj u v) [Fintype (constituentVerts G u v)] :
    (constituent G u v).degree ⟨v, right_mem_constituentVerts G u v⟩ = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnf : (constituent G u v).neighborFinset ⟨v, right_mem_constituentVerts G u v⟩ =
      {⟨u, left_mem_constituentVerts G u v⟩} := by
    ext x
    simp [SimpleGraph.mem_neighborFinset, constituent_adj_other_iff hT huv]
  rw [hnf, Finset.card_singleton]

/-! ### Part 2: Lemma `lem:basic_red` -/

/-- **Lemma `lem:basic_red`** (`main.tex:448-453`): Let $T$ be a tree, $e = (v_1, v_2)$ an edge
of $T$ (in particular $e \in E^2(T)$), and $T_1, T_2$ the constituents of $T$ for $e$. Then
$|E_{fix}(T)| = |E_{fix}(T_1, v_1)| |E_{fix}(T_2, v_2)| + |E_{fix}(T_1)| |E_{fix}(T_2)|$. -/
theorem lem_basic_red {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂)
    [Fintype (constituentVerts G v₁ v₂)] [Fintype (constituentVerts G v₂ v₁)] :
    (eFix G).card =
      (eFixAt (constituent G v₁ v₂) ⟨v₁, left_mem_constituentVerts G v₁ v₂⟩).card *
        (eFixAt (constituent G v₂ v₁) ⟨v₂, left_mem_constituentVerts G v₂ v₁⟩).card +
      (eFix (constituent G v₁ v₂)).card * (eFix (constituent G v₂ v₁)).card := by
  classical
  let T₁ := constituent G v₁ v₂
  let T₂ := constituent G v₂ v₁
  let u₁ : constituentVerts G v₁ v₂ := ⟨v₁, left_mem_constituentVerts G v₁ v₂⟩
  let w₁ : constituentVerts G v₁ v₂ := ⟨v₂, right_mem_constituentVerts G v₁ v₂⟩
  let u₂ : constituentVerts G v₂ v₁ := ⟨v₂, left_mem_constituentVerts G v₂ v₁⟩
  let w₂ : constituentVerts G v₂ v₁ := ⟨v₁, right_mem_constituentVerts G v₂ v₁⟩
  let emb₁ : constituentVerts G v₁ v₂ ↪ V := Function.Embedding.subtype _
  let emb₂ : constituentVerts G v₂ v₁ ↪ V := Function.Embedding.subtype _
  let e : Sym2 V := s(v₁, v₂)
  let A : Finset (Finset (Sym2 V)) := (eFix G).filter (fun F ↦ e ∈ F)
  let B : Finset (Finset (Sym2 V)) := (eFix G).filter (fun F ↦ e ∉ F)
  have hpart : (eFix G).card = A.card + B.card :=
    (Finset.card_filter_add_card_filter_not (s := eFix G) (p := fun F ↦ e ∈ F)).symm
  have hpush₁_sub : ∀ F₁ ⊆ T₁.edgeFinset, F₁.map emb₁.sym2Map ⊆ G.edgeFinset := by
    intro F₁ hF₁ x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy' := SimpleGraph.mem_edgeFinset.mp (hF₁ hy)
    rw [SimpleGraph.mem_edgeFinset]
    induction y using Sym2.ind with
    | _ a b => exact constituent_adj_iff.mp hy'
  have hpush₂_sub : ∀ F₂ ⊆ T₂.edgeFinset, F₂.map emb₂.sym2Map ⊆ G.edgeFinset := by
    intro F₂ hF₂ x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy' := SimpleGraph.mem_edgeFinset.mp (hF₂ hy)
    rw [SimpleGraph.mem_edgeFinset]
    induction y using Sym2.ind with
    | _ a b => exact constituent_adj_iff.mp hy'
  have hnot_v₂ : ∀ F₁ ∈ eFix T₁, ∀ x ∈ F₁.map emb₁.sym2Map, v₂ ∉ x := by
    intro F₁ hF₁ x hx hv₂
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hmem : w₁ ∈ y := by
      induction y using Sym2.ind with
      | _ a b =>
        change v₂ ∈ s(a.val, b.val) at hv₂
        rw [Sym2.mem_iff] at hv₂ ⊢
        rcases hv₂ with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
    have hdeg1 : 1 ≤ edgeDeg F₁ w₁ := one_le_edgeDeg_of_mem hy hmem
    have hle := (isFLegal_iff.mp (mem_eFix_iff.mp hF₁)).2 w₁
    have hdegT : T₁.degree w₁ = 1 := constituent_degree_other hT hadj
    omega
  have hnot_v₁ : ∀ F₂ ∈ eFix T₂, ∀ x ∈ F₂.map emb₂.sym2Map, v₁ ∉ x := by
    intro F₂ hF₂ x hx hv₁
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hmem : w₂ ∈ y := by
      induction y using Sym2.ind with
      | _ a b =>
        change v₁ ∈ s(a.val, b.val) at hv₁
        rw [Sym2.mem_iff] at hv₁ ⊢
        rcases hv₁ with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
    have hdeg1 : 1 ≤ edgeDeg F₂ w₂ := one_le_edgeDeg_of_mem hy hmem
    have hle := (isFLegal_iff.mp (mem_eFix_iff.mp hF₂)).2 w₂
    have hdegT : T₂.degree w₂ = 1 := constituent_degree_other hT hadj.symm
    omega
  have hedge_side : ∀ x ∈ G.edgeFinset, x ≠ e →
      (∃ y ∈ T₁.edgeFinset, emb₁.sym2Map y = x) ∨
      (∃ y ∈ T₂.edgeFinset, emb₂.sym2Map y = x) := by
    intro x hx hxe
    rw [SimpleGraph.mem_edgeFinset] at hx
    induction x using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := hx
      have hdel : (G.deleteEdges {s(v₁, v₂)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hab, hxe⟩
      rcases reachable_deleteEdges_or hT hadj a with ha | ha
      · left
        have hb : (G.deleteEdges {s(v₁, v₂)}).Reachable v₁ b := ha.trans hdel.reachable
        refine ⟨s(⟨a, mem_constituentVerts_iff.mpr (Or.inl ha)⟩,
          ⟨b, mem_constituentVerts_iff.mpr (Or.inl hb)⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact constituent_adj_iff.mpr hab
      · right
        have hb : (G.deleteEdges {s(v₁, v₂)}).Reachable v₂ b := ha.trans hdel.reachable
        have ha' : (G.deleteEdges {s(v₂, v₁)}).Reachable v₂ a := by rwa [Sym2.eq_swap]
        have hb' : (G.deleteEdges {s(v₂, v₁)}).Reachable v₂ b := by rwa [Sym2.eq_swap]
        refine ⟨s(⟨a, mem_constituentVerts_iff.mpr (Or.inl ha')⟩,
          ⟨b, mem_constituentVerts_iff.mpr (Or.inl hb')⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact constituent_adj_iff.mpr hab
  have hdisj_push : ∀ F₁ ∈ eFix T₁, ∀ F₂ ∈ eFix T₂,
      Disjoint (F₁.map emb₁.sym2Map) (F₂.map emb₂.sym2Map) := by
    intro F₁ hF₁ F₂ hF₂
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨y₂, hy₂, heq⟩
    have hv₂_not := hnot_v₂ F₁ hF₁ (emb₁.sym2Map y₁) hx₁
    have hv₁_not := hnot_v₁ F₂ hF₂ (emb₁.sym2Map y₁) hx₂
    induction y₁ using Sym2.ind with
    | _ a b =>
      induction y₂ using Sym2.ind with
      | _ c d =>
        change s(c.val, d.val) = s(a.val, b.val) at heq
        have ha_in : a.val ∈ s(c.val, d.val) := by rw [heq]; exact Sym2.mem_mk_left _ _
        have ha_mem₂ : a.val ∈ constituentVerts G v₂ v₁ := by
          rw [Sym2.mem_iff] at ha_in
          rcases ha_in with hac | had
          · exact hac ▸ c.prop
          · exact had ▸ d.prop
        have ha_inter : a.val ∈ constituentVerts G v₁ v₂ ∩ constituentVerts G v₂ v₁ :=
          ⟨a.prop, ha_mem₂⟩
        rw [constituentVerts_inter hT hadj] at ha_inter
        rcases ha_inter with ha1 | ha2
        · exact hv₁_not (by change v₁ ∈ s(a.val, b.val); rw [ha1]; exact Sym2.mem_mk_left _ _)
        · exact hv₂_not (by change v₂ ∈ s(a.val, b.val); rw [ha2]; exact Sym2.mem_mk_left _ _)
  have hedgeDeg_zero₁ : ∀ F₁ ∈ eFix T₁, ∀ w : V,
      w ∉ constituentVerts G v₁ v₂ ∨ w = v₂ → edgeDeg (F₁.map emb₁.sym2Map) w = 0 := by
    intro F₁ hF₁ w hw
    rw [edgeDeg_eq_zero_iff]
    intro x hx hwx
    rcases hw with hw | rfl
    · rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      induction y using Sym2.ind with
      | _ a b =>
        change w ∈ s(a.val, b.val) at hwx
        rw [Sym2.mem_iff] at hwx
        rcases hwx with rfl | rfl
        · exact hw a.prop
        · exact hw b.prop
    · exact hnot_v₂ F₁ hF₁ x hx hwx
  have hedgeDeg_zero₂ : ∀ F₂ ∈ eFix T₂, ∀ w : V,
      w ∉ constituentVerts G v₂ v₁ ∨ w = v₁ → edgeDeg (F₂.map emb₂.sym2Map) w = 0 := by
    intro F₂ hF₂ w hw
    rw [edgeDeg_eq_zero_iff]
    intro x hx hwx
    rcases hw with hw | rfl
    · rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      induction y using Sym2.ind with
      | _ a b =>
        change w ∈ s(a.val, b.val) at hwx
        rw [Sym2.mem_iff] at hwx
        rcases hwx with rfl | rfl
        · exact hw a.prop
        · exact hw b.prop
    · exact hnot_v₁ F₂ hF₂ x hx hwx
  -- Bijection for B (sets not containing e)
  have hB : B.card = (eFix T₁).card * (eFix T₂).card := by
    rw [← Finset.card_product]
    symm
    refine Finset.card_bij
      (fun p _ ↦ p.1.map emb₁.sym2Map ∪ p.2.map emb₂.sym2Map) ?_ ?_ ?_
    · rintro ⟨F₁, F₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hF₁, hF₂⟩
      rw [Finset.mem_filter, mem_eFix_iff, isFLegal_iff]
      refine ⟨⟨Finset.union_subset (hpush₁_sub F₁ (isFLegal_iff.mp (mem_eFix_iff.mp hF₁)).1)
          (hpush₂_sub F₂ (isFLegal_iff.mp (mem_eFix_iff.mp hF₂)).1), fun w ↦ ?_⟩, ?_⟩
      · rw [edgeDeg_union_of_disjoint (hdisj_push F₁ hF₁ F₂ hF₂)]
        rcases reachable_deleteEdges_or hT hadj w with hw | hw
        · have hw₁ : w ∈ constituentVerts G v₁ v₂ := mem_constituentVerts_iff.mpr (Or.inl hw)
          have hwv₂ : w ≠ v₂ := fun h ↦ not_reachable_deleteEdges_of_tree hT hadj (h ▸ hw)
          have hw_not₂ : w ∉ constituentVerts G v₂ v₁ ∨ w = v₁ := by
            by_cases h1 : w = v₁
            · exact Or.inr h1
            · left; intro hm
              rcases mem_constituentVerts_iff.mp hm with h2 | h2
              · rw [Sym2.eq_swap] at h2; exact not_reachable_both hT hadj hw h2
              · exact h1 h2
          rw [hedgeDeg_zero₂ F₂ hF₂ w hw_not₂, add_zero]
          have hdeg_eq : edgeDeg (F₁.map emb₁.sym2Map) (emb₁ ⟨w, hw₁⟩) = edgeDeg F₁ ⟨w, hw₁⟩ :=
            edgeDeg_map emb₁ F₁ ⟨w, hw₁⟩
          change 2 * edgeDeg (F₁.map emb₁.sym2Map) (emb₁ ⟨w, hw₁⟩) ≤ G.degree w
          rw [hdeg_eq, ← constituent_degree_eq ⟨w, hw₁⟩ hwv₂]
          exact (isFLegal_iff.mp (mem_eFix_iff.mp hF₁)).2 ⟨w, hw₁⟩
        · have hw' : (G.deleteEdges {s(v₂, v₁)}).Reachable v₂ w := by rwa [Sym2.eq_swap]
          have hw₂ : w ∈ constituentVerts G v₂ v₁ := mem_constituentVerts_iff.mpr (Or.inl hw')
          have hwv₁ : w ≠ v₁ := fun h ↦ not_reachable_deleteEdges_of_tree hT hadj (h ▸ hw).symm
          have hw_not₁ : w ∉ constituentVerts G v₁ v₂ ∨ w = v₂ := by
            by_cases h2 : w = v₂
            · exact Or.inr h2
            · left; intro hm
              rcases mem_constituentVerts_iff.mp hm with h1 | h1
              · exact not_reachable_both hT hadj h1 hw
              · exact h2 h1
          rw [hedgeDeg_zero₁ F₁ hF₁ w hw_not₁, zero_add]
          have hdeg_eq : edgeDeg (F₂.map emb₂.sym2Map) (emb₂ ⟨w, hw₂⟩) = edgeDeg F₂ ⟨w, hw₂⟩ :=
            edgeDeg_map emb₂ F₂ ⟨w, hw₂⟩
          change 2 * edgeDeg (F₂.map emb₂.sym2Map) (emb₂ ⟨w, hw₂⟩) ≤ G.degree w
          rw [hdeg_eq, ← constituent_degree_eq ⟨w, hw₂⟩ hwv₁]
          exact (isFLegal_iff.mp (mem_eFix_iff.mp hF₂)).2 ⟨w, hw₂⟩
      · intro he_mem
        rcases Finset.mem_union.mp he_mem with h1 | h2
        · exact hnot_v₂ F₁ hF₁ e h1 (Sym2.mem_mk_right v₁ v₂)
        · exact hnot_v₁ F₂ hF₂ e h2 (Sym2.mem_mk_left v₁ v₂)
    · rintro ⟨F₁, F₂⟩ hp ⟨F₁', F₂'⟩ hp' heq
      rcases Finset.mem_product.mp hp with ⟨hF₁, hF₂⟩
      rcases Finset.mem_product.mp hp' with ⟨hF₁', hF₂'⟩
      have heq₁ : F₁.map emb₁.sym2Map = F₁'.map emb₁.sym2Map := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left _ hx) with h | h
          · exact h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_push F₁ hF₁ F₂' hF₂') hx h)
        · intro hx
          rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_left _ hx) with h | h
          · exact h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_push F₁' hF₁' F₂ hF₂) hx h)
      have heq₂ : F₂.map emb₂.sym2Map = F₂'.map emb₂.sym2Map := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_right _ hx) with h | h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_push F₁' hF₁' F₂ hF₂) h hx)
          · exact h
        · intro hx
          rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_right _ hx) with h | h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_push F₁ hF₁ F₂' hF₂') h hx)
          · exact h
      exact Prod.ext (Finset.map_injective _ heq₁) (Finset.map_injective _ heq₂)
    · intro F hF
      rw [Finset.mem_filter, mem_eFix_iff, isFLegal_iff] at hF
      let F₁ : Finset (Sym2 (constituentVerts G v₁ v₂)) :=
        T₁.edgeFinset.filter (fun y ↦ emb₁.sym2Map y ∈ F)
      let F₂ : Finset (Sym2 (constituentVerts G v₂ v₁)) :=
        T₂.edgeFinset.filter (fun y ↦ emb₂.sym2Map y ∈ F)
      have hF₁_mem : F₁ ∈ eFix T₁ := by
        rw [mem_eFix_iff, isFLegal_iff]
        refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
        by_cases hxv₂ : x.val = v₂
        · have hx_eq : x = w₁ := Subtype.ext hxv₂
          subst hx_eq
          have hzero : edgeDeg F₁ w₁ = 0 := by
            rw [edgeDeg_eq_zero_iff]
            intro y hy hv₂_mem
            have hyT₁ := (Finset.mem_filter.mp hy).1
            have hyF := (Finset.mem_filter.mp hy).2
            have hspec := Sym2.other_spec hv₂_mem
            have hadj_y : T₁.Adj w₁ (Sym2.Mem.other hv₂_mem) := by
              rw [SimpleGraph.mem_edgeFinset] at hyT₁
              rwa [← hspec] at hyT₁
            have hoth := (constituent_adj_other_iff hT hadj _).mp hadj_y
            have hy_eq : y = s(w₁, u₁) := by rw [← hspec, hoth]
            have hme : emb₁.sym2Map y = e := by rw [hy_eq]; exact Sym2.eq_swap
            exact hF.2 (hme ▸ hyF)
          rw [hzero]; omega
        · rw [constituent_degree_eq x hxv₂, ← edgeDeg_map emb₁ F₁ x]
          have hsubF : F₁.map emb₁.sym2Map ⊆ F := by
            intro z hz
            rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
            exact (Finset.mem_filter.mp hy).2
          exact le_trans (Nat.mul_le_mul_left 2 (edgeDeg_mono hsubF (emb₁ x))) (hF.1.2 x.val)
      have hF₂_mem : F₂ ∈ eFix T₂ := by
        rw [mem_eFix_iff, isFLegal_iff]
        refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
        by_cases hxv₁ : x.val = v₁
        · have hx_eq : x = w₂ := Subtype.ext hxv₁
          subst hx_eq
          have hzero : edgeDeg F₂ w₂ = 0 := by
            rw [edgeDeg_eq_zero_iff]
            intro y hy hv₁_mem
            have hyT₂ := (Finset.mem_filter.mp hy).1
            have hyF := (Finset.mem_filter.mp hy).2
            have hspec := Sym2.other_spec hv₁_mem
            have hadj_y : T₂.Adj w₂ (Sym2.Mem.other hv₁_mem) := by
              rw [SimpleGraph.mem_edgeFinset] at hyT₂
              rwa [← hspec] at hyT₂
            have hoth := (constituent_adj_other_iff hT hadj.symm _).mp hadj_y
            have hy_eq : y = s(w₂, u₂) := by rw [← hspec, hoth]
            have hme : emb₂.sym2Map y = e := by rw [hy_eq]; rfl
            exact hF.2 (hme ▸ hyF)
          rw [hzero]; omega
        · rw [constituent_degree_eq x hxv₁, ← edgeDeg_map emb₂ F₂ x]
          have hsubF : F₂.map emb₂.sym2Map ⊆ F := by
            intro z hz
            rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
            exact (Finset.mem_filter.mp hy).2
          exact le_trans (Nat.mul_le_mul_left 2 (edgeDeg_mono hsubF (emb₂ x))) (hF.1.2 x.val)
      refine ⟨(F₁, F₂), Finset.mem_product.mpr ⟨hF₁_mem, hF₂_mem⟩, ?_⟩
      ext z
      simp only [Finset.mem_union, Finset.mem_map, F₁, F₂, Finset.mem_filter]
      constructor
      · rintro (⟨y, ⟨_, hy⟩, rfl⟩ | ⟨y, ⟨_, hy⟩, rfl⟩) <;> exact hy
      · intro hz
        have hze : z ≠ e := fun h ↦ hF.2 (h ▸ hz)
        rcases hedge_side z (hF.1.1 hz) hze with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Or.inl ⟨y, ⟨hy, hz⟩, rfl⟩
        · exact Or.inr ⟨y, ⟨hy, hz⟩, rfl⟩
  -- Bijection for A (sets containing e)
  have hA : A.card = (eFixAt T₁ u₁).card * (eFixAt T₂ u₂).card := by
    rw [← Finset.card_product]
    symm
    refine Finset.card_bij
      (fun p _ ↦ insert e (p.1.map emb₁.sym2Map ∪ p.2.map emb₂.sym2Map)) ?_ ?_ ?_
    · rintro ⟨F₁, F₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hF₁, hF₂⟩
      have hF₁' : F₁ ∈ eFix T₁ := mem_eFix_iff.mpr (mem_eFixAt_iff.mp hF₁).1
      have hF₂' : F₂ ∈ eFix T₂ := mem_eFix_iff.mpr (mem_eFixAt_iff.mp hF₂).1
      have he_not_u : e ∉ F₁.map emb₁.sym2Map ∪ F₂.map emb₂.sym2Map := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hnot_v₂ F₁ hF₁' e h1 (Sym2.mem_mk_right v₁ v₂)
        · exact hnot_v₁ F₂ hF₂' e h2 (Sym2.mem_mk_left v₁ v₂)
      rw [Finset.mem_filter, mem_eFix_iff, isFLegal_iff]
      refine ⟨⟨Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hadj)
          (Finset.union_subset (hpush₁_sub F₁ (isFLegal_iff.mp (mem_eFix_iff.mp hF₁')).1)
            (hpush₂_sub F₂ (isFLegal_iff.mp (mem_eFix_iff.mp hF₂')).1)), fun w ↦ ?_⟩,
        Finset.mem_insert_self _ _⟩
      rw [edgeDeg_insert_of_notMem he_not_u, edgeDeg_union_of_disjoint (hdisj_push F₁ hF₁' F₂ hF₂')]
      rcases reachable_deleteEdges_or hT hadj w with hw | hw
      · have hw₁ : w ∈ constituentVerts G v₁ v₂ := mem_constituentVerts_iff.mpr (Or.inl hw)
        have hwv₂ : w ≠ v₂ := fun h ↦ not_reachable_deleteEdges_of_tree hT hadj (h ▸ hw)
        have hw_not₂ : w ∉ constituentVerts G v₂ v₁ ∨ w = v₁ := by
          by_cases h1 : w = v₁
          · exact Or.inr h1
          · left; intro hm
            rcases mem_constituentVerts_iff.mp hm with h2 | h2
            · rw [Sym2.eq_swap] at h2; exact not_reachable_both hT hadj hw h2
            · exact h1 h2
        rw [hedgeDeg_zero₂ F₂ hF₂' w hw_not₂, add_zero]
        have hdeg_eq : edgeDeg (F₁.map emb₁.sym2Map) (emb₁ ⟨w, hw₁⟩) = edgeDeg F₁ ⟨w, hw₁⟩ :=
          edgeDeg_map emb₁ F₁ ⟨w, hw₁⟩
        change 2 * (edgeDeg (F₁.map emb₁.sym2Map) (emb₁ ⟨w, hw₁⟩) + (if w ∈ e then 1 else 0)) ≤
          G.degree w
        rw [hdeg_eq, ← constituent_degree_eq ⟨w, hw₁⟩ hwv₂]
        by_cases hwv₁ : w = v₁
        · have hmem_e : w ∈ e := hwv₁ ▸ Sym2.mem_mk_left v₁ v₂
          simp only [hmem_e, ↓reduceIte]
          have hsub_eq : (⟨w, hw₁⟩ : constituentVerts G v₁ v₂) = u₁ := Subtype.ext hwv₁
          rw [hsub_eq]
          exact (mem_eFixAt_iff.mp hF₁).2
        · have hnot_e : w ∉ e := by
            intro hmem
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · exact hwv₁ rfl
            · exact hwv₂ rfl
          simp only [hnot_e, ↓reduceIte, add_zero]
          exact (isFLegal_iff.mp (mem_eFix_iff.mp hF₁')).2 ⟨w, hw₁⟩
      · have hw' : (G.deleteEdges {s(v₂, v₁)}).Reachable v₂ w := by rwa [Sym2.eq_swap]
        have hw₂ : w ∈ constituentVerts G v₂ v₁ := mem_constituentVerts_iff.mpr (Or.inl hw')
        have hwv₁ : w ≠ v₁ := fun h ↦ not_reachable_deleteEdges_of_tree hT hadj (h ▸ hw).symm
        have hw_not₁ : w ∉ constituentVerts G v₁ v₂ ∨ w = v₂ := by
          by_cases h2 : w = v₂
          · exact Or.inr h2
          · left; intro hm
            rcases mem_constituentVerts_iff.mp hm with h1 | h1
            · exact not_reachable_both hT hadj h1 hw
            · exact h2 h1
        rw [hedgeDeg_zero₁ F₁ hF₁' w hw_not₁, zero_add]
        have hdeg_eq : edgeDeg (F₂.map emb₂.sym2Map) (emb₂ ⟨w, hw₂⟩) = edgeDeg F₂ ⟨w, hw₂⟩ :=
          edgeDeg_map emb₂ F₂ ⟨w, hw₂⟩
        change 2 * (edgeDeg (F₂.map emb₂.sym2Map) (emb₂ ⟨w, hw₂⟩) + (if w ∈ e then 1 else 0)) ≤
          G.degree w
        rw [hdeg_eq, ← constituent_degree_eq ⟨w, hw₂⟩ hwv₁]
        by_cases hwv₂ : w = v₂
        · have hmem_e : w ∈ e := hwv₂ ▸ Sym2.mem_mk_right v₁ v₂
          simp only [hmem_e, ↓reduceIte]
          have hsub_eq : (⟨w, hw₂⟩ : constituentVerts G v₂ v₁) = u₂ := Subtype.ext hwv₂
          rw [hsub_eq]
          exact (mem_eFixAt_iff.mp hF₂).2
        · have hnot_e : w ∉ e := by
            intro hmem
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · exact hwv₁ rfl
            · exact hwv₂ rfl
          simp only [hnot_e, ↓reduceIte, add_zero]
          exact (isFLegal_iff.mp (mem_eFix_iff.mp hF₂')).2 ⟨w, hw₂⟩
    · rintro ⟨F₁, F₂⟩ hp ⟨F₁', F₂'⟩ hp' heq
      rcases Finset.mem_product.mp hp with ⟨hF₁, hF₂⟩
      rcases Finset.mem_product.mp hp' with ⟨hF₁', hF₂'⟩
      have hF₁m : F₁ ∈ eFix T₁ := mem_eFix_iff.mpr (mem_eFixAt_iff.mp hF₁).1
      have hF₂m : F₂ ∈ eFix T₂ := mem_eFix_iff.mpr (mem_eFixAt_iff.mp hF₂).1
      have hF₁m' : F₁' ∈ eFix T₁ := mem_eFix_iff.mpr (mem_eFixAt_iff.mp hF₁').1
      have hF₂m' : F₂' ∈ eFix T₂ := mem_eFix_iff.mpr (mem_eFixAt_iff.mp hF₂').1
      have he_not : e ∉ F₁.map emb₁.sym2Map ∪ F₂.map emb₂.sym2Map := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hnot_v₂ F₁ hF₁m e h1 (Sym2.mem_mk_right v₁ v₂)
        · exact hnot_v₁ F₂ hF₂m e h2 (Sym2.mem_mk_left v₁ v₂)
      have he_not' : e ∉ F₁'.map emb₁.sym2Map ∪ F₂'.map emb₂.sym2Map := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hnot_v₂ F₁' hF₁m' e h1 (Sym2.mem_mk_right v₁ v₂)
        · exact hnot_v₁ F₂' hF₂m' e h2 (Sym2.mem_mk_left v₁ v₂)
      have hunion_eq : F₁.map emb₁.sym2Map ∪ F₂.map emb₂.sym2Map =
          F₁'.map emb₁.sym2Map ∪ F₂'.map emb₂.sym2Map := by
        have := congrArg (fun S ↦ S.erase e) heq
        simpa [Finset.erase_insert he_not, Finset.erase_insert he_not'] using this
      have heq₁ : F₁.map emb₁.sym2Map = F₁'.map emb₁.sym2Map := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hunion_eq ▸ Finset.mem_union_left _ hx) with h | h
          · exact h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_push F₁ hF₁m F₂' hF₂m') hx h)
        · intro hx
          rcases Finset.mem_union.mp (hunion_eq.symm ▸ Finset.mem_union_left _ hx) with h | h
          · exact h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_push F₁' hF₁m' F₂ hF₂m) hx h)
      have heq₂ : F₂.map emb₂.sym2Map = F₂'.map emb₂.sym2Map := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hunion_eq ▸ Finset.mem_union_right _ hx) with h | h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_push F₁' hF₁m' F₂ hF₂m) h hx)
          · exact h
        · intro hx
          rcases Finset.mem_union.mp (hunion_eq.symm ▸ Finset.mem_union_right _ hx) with h | h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_push F₁ hF₁m F₂' hF₂m') h hx)
          · exact h
      exact Prod.ext (Finset.map_injective _ heq₁) (Finset.map_injective _ heq₂)
    · intro F hF
      rw [Finset.mem_filter, mem_eFix_iff, isFLegal_iff] at hF
      let F' := F.erase e
      let F₁ : Finset (Sym2 (constituentVerts G v₁ v₂)) :=
        T₁.edgeFinset.filter (fun y ↦ emb₁.sym2Map y ∈ F')
      let F₂ : Finset (Sym2 (constituentVerts G v₂ v₁)) :=
        T₂.edgeFinset.filter (fun y ↦ emb₂.sym2Map y ∈ F')
      have hF₁_mem : F₁ ∈ eFixAt T₁ u₁ := by
        rw [mem_eFixAt_iff]
        have hF₁_sub : F₁.map emb₁.sym2Map ⊆ F' := by
          intro z hz
          rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.mp hy).2
        have hF₁_legal : IsFLegal T₁ F₁ := by
          rw [isFLegal_iff]
          refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
          by_cases hxv₂ : x.val = v₂
          · have hx_eq : x = w₁ := Subtype.ext hxv₂
            subst hx_eq
            have hzero : edgeDeg F₁ w₁ = 0 := by
              rw [edgeDeg_eq_zero_iff]
              intro y hy hv₂_mem
              have hyT₁ := (Finset.mem_filter.mp hy).1
              have hyF' := (Finset.mem_filter.mp hy).2
              have hspec := Sym2.other_spec hv₂_mem
              have hadj_y : T₁.Adj w₁ (Sym2.Mem.other hv₂_mem) := by
                rw [SimpleGraph.mem_edgeFinset] at hyT₁
                rwa [← hspec] at hyT₁
              have hoth := (constituent_adj_other_iff hT hadj _).mp hadj_y
              have hy_eq : y = s(w₁, u₁) := by rw [← hspec, hoth]
              have hme : emb₁.sym2Map y = e := by rw [hy_eq]; exact Sym2.eq_swap
              exact (Finset.mem_erase.mp (hme ▸ hyF')).1 rfl
            rw [hzero]; omega
          · rw [constituent_degree_eq x hxv₂, ← edgeDeg_map emb₁ F₁ x]
            exact le_trans
              (Nat.mul_le_mul_left 2 (edgeDeg_mono (hF₁_sub.trans (Finset.erase_subset _ _)) _))
              (hF.1.2 x.val)
        refine ⟨hF₁_legal, ?_⟩
        rw [constituent_degree_eq u₁ hadj.ne, ← edgeDeg_map emb₁ F₁ u₁]
        have hle' : edgeDeg (F₁.map emb₁.sym2Map) v₁ ≤ edgeDeg F' v₁ := edgeDeg_mono hF₁_sub v₁
        have herase : edgeDeg F' v₁ + 1 = edgeDeg F v₁ :=
          edgeDeg_erase_add_one hF.2 (Sym2.mem_mk_left v₁ v₂)
        have hbd := hF.1.2 v₁
        change 2 * (edgeDeg (F₁.map emb₁.sym2Map) v₁ + 1) ≤ G.degree v₁
        omega
      have hF₂_mem : F₂ ∈ eFixAt T₂ u₂ := by
        rw [mem_eFixAt_iff]
        have hF₂_sub : F₂.map emb₂.sym2Map ⊆ F' := by
          intro z hz
          rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.mp hy).2
        have hF₂_legal : IsFLegal T₂ F₂ := by
          rw [isFLegal_iff]
          refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
          by_cases hxv₁ : x.val = v₁
          · have hx_eq : x = w₂ := Subtype.ext hxv₁
            subst hx_eq
            have hzero : edgeDeg F₂ w₂ = 0 := by
              rw [edgeDeg_eq_zero_iff]
              intro y hy hv₁_mem
              have hyT₂ := (Finset.mem_filter.mp hy).1
              have hyF' := (Finset.mem_filter.mp hy).2
              have hspec := Sym2.other_spec hv₁_mem
              have hadj_y : T₂.Adj w₂ (Sym2.Mem.other hv₁_mem) := by
                rw [SimpleGraph.mem_edgeFinset] at hyT₂
                rwa [← hspec] at hyT₂
              have hoth := (constituent_adj_other_iff hT hadj.symm _).mp hadj_y
              have hy_eq : y = s(w₂, u₂) := by rw [← hspec, hoth]
              have hme : emb₂.sym2Map y = e := by rw [hy_eq]; rfl
              exact (Finset.mem_erase.mp (hme ▸ hyF')).1 rfl
            rw [hzero]; omega
          · rw [constituent_degree_eq x hxv₁, ← edgeDeg_map emb₂ F₂ x]
            exact le_trans
              (Nat.mul_le_mul_left 2 (edgeDeg_mono (hF₂_sub.trans (Finset.erase_subset _ _)) _))
              (hF.1.2 x.val)
        refine ⟨hF₂_legal, ?_⟩
        rw [constituent_degree_eq u₂ hadj.ne.symm, ← edgeDeg_map emb₂ F₂ u₂]
        have hle' : edgeDeg (F₂.map emb₂.sym2Map) v₂ ≤ edgeDeg F' v₂ := edgeDeg_mono hF₂_sub v₂
        have herase : edgeDeg F' v₂ + 1 = edgeDeg F v₂ :=
          edgeDeg_erase_add_one hF.2 (Sym2.mem_mk_right v₁ v₂)
        have hbd := hF.1.2 v₂
        change 2 * (edgeDeg (F₂.map emb₂.sym2Map) v₂ + 1) ≤ G.degree v₂
        omega
      refine ⟨(F₁, F₂), Finset.mem_product.mpr ⟨hF₁_mem, hF₂_mem⟩, ?_⟩
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, F₁, F₂, Finset.mem_filter,
        F', Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨y, ⟨_, _, hy⟩, rfl⟩ | ⟨y, ⟨_, _, hy⟩, rfl⟩)
        · exact hF.2
        · exact hy
        · exact hy
      · intro hz
        by_cases hze : z = e
        · exact Or.inl hze
        · right
          rcases hedge_side z (hF.1.1 hz) hze with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
          · exact Or.inl ⟨y, ⟨hy, hze, hz⟩, rfl⟩
          · exact Or.inr ⟨y, ⟨hy, hze, hz⟩, rfl⟩
  rw [hpart, hA, hB]

/-! ### Part 3: Corollary `cor:path` (Paths and Fibonacci Numbers) -/

/-- Exact vertex degrees in `pathGraph n`. -/
theorem degree_pathGraph {n : ℕ} (v : Fin n) :
    (pathGraph n).degree v =
      (if 0 < v.val then 1 else 0) + (if v.val + 1 < n then 1 else 0) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let s₁ : Finset (Fin n) := if h : 0 < v.val then {⟨v.val - 1, by omega⟩} else ∅
  let s₂ : Finset (Fin n) := if h : v.val + 1 < n then {⟨v.val + 1, h⟩} else ∅
  have hnf : (pathGraph n).neighborFinset v = s₁ ∪ s₂ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_union,
      s₁, s₂]
    constructor
    · rintro (h | h)
      · right
        have hlt : v.val + 1 < n := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
        apply Fin.ext; dsimp only; omega
      · left
        have hpos : 0 < v.val := by omega
        simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
        apply Fin.ext; dsimp only; omega
    · rintro (h | h)
      · split_ifs at h with hpos
        · rw [Finset.mem_singleton] at h
          subst h; right; exact Nat.sub_add_cancel hpos
        · simp at h
      · split_ifs at h with hlt
        · rw [Finset.mem_singleton] at h
          subst h; left; rfl
        · simp at h
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [s₁, s₂] at hw₁ hw₂
    split_ifs at hw₁ with h1 <;> split_ifs at hw₂ with h2
    · rw [Finset.mem_singleton] at hw₁ hw₂
      have := congrArg Fin.val (hw₁.symm.trans hw₂)
      dsimp only at this
      omega
    all_goals simp at hw₁ hw₂
  rw [hnf, Finset.card_union_of_disjoint hdisj]
  simp only [s₁, s₂]
  split_ifs <;> simp

/-- **Corollary `cor:path`** (`main.tex:486-489`, repaired domain $n \ge 2$):
For any path graph $P_n$ on $n \ge 2$ nodes, $|E_{fix}(P_n)| = \mathbb{F}_{n - 1}$. -/
theorem cor_path {n : ℕ} (hn : 2 ≤ n) :
    (eFix (pathGraph n)).card = Nat.fib (n - 1) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => omega
    | 2 =>
      have hsub : eFix (pathGraph 2) = {∅} := by
        ext F
        simp only [mem_eFix_iff, isFLegal_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hdeg⟩
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          have he' := SimpleGraph.mem_edgeFinset.mp (hsub he)
          induction e using Sym2.ind with
          | _ a b =>
            have h1 := one_le_edgeDeg_of_mem he (Sym2.mem_mk_left a b)
            have hd := hdeg a
            have hda := degree_pathGraph a
            have ha_le : (pathGraph 2).degree a ≤ 1 := by
              rw [hda]; split_ifs <;> omega
            omega
        · rintro rfl
          exact ⟨Finset.empty_subset _, fun v ↦ by simp⟩
      rw [hsub, Finset.card_singleton]
      rfl
    | 3 =>
      have hsub : eFix (pathGraph 3) = {∅} := by
        ext F
        simp only [mem_eFix_iff, isFLegal_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hdeg⟩
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          have he' := SimpleGraph.mem_edgeFinset.mp (hsub he)
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : (pathGraph 3).Adj a b := he'
            rw [SimpleGraph.pathGraph_adj] at hadj
            have hleaf : (pathGraph 3).degree a = 1 ∨ (pathGraph 3).degree b = 1 := by
              have hda := degree_pathGraph a
              have hdb := degree_pathGraph b
              have ha3 := a.isLt
              have hb3 := b.isLt
              split_ifs at hda hdb <;> omega
            rcases hleaf with hda | hdb
            · have h1 := one_le_edgeDeg_of_mem he (Sym2.mem_mk_left a b)
              have := hdeg a; omega
            · have h1 := one_le_edgeDeg_of_mem he (Sym2.mem_mk_right a b)
              have := hdeg b; omega
        · rintro rfl
          exact ⟨Finset.empty_subset _, fun v ↦ by simp⟩
      rw [hsub, Finset.card_singleton]
      rfl
    | k + 4 =>
      let v₁ : Fin (k + 4) := ⟨1, by omega⟩
      let v₂ : Fin (k + 4) := ⟨2, by omega⟩
      have hv₁_val : v₁.val = 1 := rfl
      have hv₂_val : v₂.val = 2 := rfl
      have hadj : (pathGraph (k + 4)).Adj v₁ v₂ := by
        rw [SimpleGraph.pathGraph_adj]
        left; rfl
      have hT : (pathGraph (k + 4)).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
      have hred := lem_basic_red hT hadj
      have hcv₁ : ∀ x : Fin (k + 4),
          x ∈ constituentVerts (pathGraph (k + 4)) v₁ v₂ ↔ x.val ≤ 2 := by
        intro x
        rw [mem_constituentVerts_iff]
        constructor
        · rintro (hreach | rfl)
          · obtain ⟨p⟩ := hreach
            have : ∀ {a b : Fin (k + 4)}
                (q : ((pathGraph (k + 4)).deleteEdges {s(v₁, v₂)}).Walk a b),
                a.val ≤ 1 → b.val ≤ 1 := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons a b c hab _ ihq =>
                intro ha
                apply ihq
                rw [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj] at hab
                rcases hab with ⟨h1 | h1, hne⟩
                · by_contra hgt
                  have ha1 : a = v₁ := Fin.ext (by omega)
                  have hb2 : b = v₂ := Fin.ext (by omega)
                  exact hne (by rw [ha1, hb2]; exact Set.mem_singleton _)
                · omega
            have := this p (by omega)
            omega
          · omega
        · intro hx
          match hx' : x.val with
          | 0 =>
            left
            have hadj01 : ((pathGraph (k + 4)).deleteEdges {s(v₁, v₂)}).Adj v₁ x := by
              rw [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj]
              refine ⟨Or.inr (by omega), fun heq ↦ ?_⟩
              have hse : s(v₁, x) = s(v₁, v₂) := Set.mem_singleton_iff.mp heq
              rcases Sym2.eq_iff.mp hse with ⟨_, h⟩ | ⟨h, _⟩
              · have := congrArg Fin.val h; omega
              · have := congrArg Fin.val h; omega
            exact hadj01.reachable
          | 1 =>
            left
            have : x = v₁ := Fin.ext (by omega)
            subst this; exact Reachable.rfl
          | 2 =>
            right; exact Fin.ext (by omega)
          | _ + 3 => omega
      have hcv₂ : ∀ x : Fin (k + 4),
          x ∈ constituentVerts (pathGraph (k + 4)) v₂ v₁ ↔ 1 ≤ x.val := by
        intro x
        rw [mem_constituentVerts_iff]
        constructor
        · rintro (hreach | rfl)
          · obtain ⟨p⟩ := hreach
            have : ∀ {a b : Fin (k + 4)}
                (q : ((pathGraph (k + 4)).deleteEdges {s(v₂, v₁)}).Walk a b),
                2 ≤ a.val → 2 ≤ b.val := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons a b c hab _ ihq =>
                intro ha
                apply ihq
                rw [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj] at hab
                rcases hab with ⟨h1 | h1, hne⟩
                · omega
                · by_contra hlt
                  have ha2 : a = v₂ := Fin.ext (by omega)
                  have hb1 : b = v₁ := Fin.ext (by omega)
                  exact hne (by rw [ha2, hb1]; exact Set.mem_singleton _)
            have := this p (by omega)
            omega
          · omega
        · intro hx
          by_cases hx1 : x.val = 1
          · right; exact Fin.ext (by omega)
          · left
            have hbuild : ∀ m : ℕ, ∀ hm : m + 2 < k + 4,
                ((pathGraph (k + 4)).deleteEdges {s(v₂, v₁)}).Reachable v₂ ⟨m + 2, hm⟩ := by
              intro m
              induction m with
              | zero => intro _; exact Reachable.rfl
              | succ m ihm =>
                intro hm
                have hstep : ((pathGraph (k + 4)).deleteEdges {s(v₂, v₁)}).Adj
                    ⟨m + 2, by omega⟩ ⟨m + 3, hm⟩ := by
                  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj]
                  refine ⟨Or.inl rfl, fun heq ↦ ?_⟩
                  have hse : s((⟨m + 2, by omega⟩ : Fin (k + 4)), ⟨m + 3, hm⟩) = s(v₂, v₁) :=
                    Set.mem_singleton_iff.mp heq
                  rcases Sym2.eq_iff.mp hse with ⟨_, h⟩ | ⟨_, h⟩
                  · have := congrArg Fin.val h; dsimp only at this; omega
                  · have := congrArg Fin.val h; dsimp only at this; omega
                exact (ihm (by omega)).trans hstep.reachable
            have hx_eq : x = ⟨x.val - 2 + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hx_eq]
            exact hbuild (x.val - 2) (by omega)
      let iso₁ : constituent (pathGraph (k + 4)) v₁ v₂ ≃g pathGraph 3 :=
        { toFun := fun x ↦ ⟨x.val.val, by have := (hcv₁ x.val).mp x.prop; omega⟩
          invFun := fun i ↦ ⟨⟨i.val, by omega⟩, (hcv₁ _).mpr (by dsimp only; omega)⟩
          left_inv := fun x ↦ by ext; rfl
          right_inv := fun i ↦ by ext; rfl
          map_rel_iff' := fun {a b} ↦ by
            simp [constituent_adj_iff, SimpleGraph.pathGraph_adj] }
      let iso₂ : constituent (pathGraph (k + 4)) v₂ v₁ ≃g pathGraph (k + 3) :=
        { toFun := fun x ↦ ⟨x.val.val - 1, by have := (hcv₂ x.val).mp x.prop; omega⟩
          invFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, (hcv₂ _).mpr (by dsimp only; omega)⟩
          left_inv := fun x ↦ by
            have := (hcv₂ x.val).mp x.prop
            ext; dsimp only; omega
          right_inv := fun i ↦ by ext; dsimp only; omega
          map_rel_iff' := fun {a b} ↦ by
            have ha := (hcv₂ a.val).mp a.prop
            have hb := (hcv₂ b.val).mp b.prop
            change (pathGraph (k + 3)).Adj ⟨a.val.val - 1, _⟩ ⟨b.val.val - 1, _⟩ ↔
              (constituent (pathGraph (k + 4)) v₂ v₁).Adj a b
            rw [constituent_adj_iff, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
            dsimp only
            omega }
      have hcardT₁ : (eFix (constituent (pathGraph (k + 4)) v₁ v₂)).card = 1 := by
        rw [Iso.card_eFix_eq iso₁, ih 3 (by omega) (by omega)]
        rfl
      have hcardT₁_at : (eFixAt (constituent (pathGraph (k + 4)) v₁ v₂)
          ⟨v₁, left_mem_constituentVerts _ _ _⟩).card = 1 := by
        have hsub : eFixAt (constituent (pathGraph (k + 4)) v₁ v₂)
            ⟨v₁, left_mem_constituentVerts _ _ _⟩ = {∅} := by
          ext F
          rw [mem_eFixAt_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hF, _⟩
            have hempty := empty_mem_eFix (constituent (pathGraph (k + 4)) v₁ v₂)
            have hFmem := mem_eFix_iff.mpr hF
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcardT₁
            exact (Finset.mem_singleton.mp (hx ▸ hFmem)).trans
              (Finset.mem_singleton.mp (hx ▸ hempty)).symm
          · rintro rfl
            refine ⟨mem_eFix_iff.mp (empty_mem_eFix _), ?_⟩
            rw [constituent_degree_eq ⟨v₁, left_mem_constituentVerts _ _ _⟩ hadj.ne]
            have hdv₁ := degree_pathGraph v₁
            rw [edgeDeg_empty, hdv₁]
            split_ifs <;> omega
        rw [hsub, Finset.card_singleton]
      have hcardT₂ : (eFix (constituent (pathGraph (k + 4)) v₂ v₁)).card = Nat.fib (k + 2) := by
        rw [Iso.card_eFix_eq iso₂, ih (k + 3) (by omega) (by omega)]
        rfl
      have hcardT₂_at : (eFixAt (constituent (pathGraph (k + 4)) v₂ v₁)
          ⟨v₂, left_mem_constituentVerts _ _ _⟩).card = Nat.fib (k + 1) := by
        have hih2 : (eFix (pathGraph (k + 2))).card = Nat.fib (k + 1) :=
          ih (k + 2) (by omega) (by omega)
        rw [← hih2]
        let emb : Fin (k + 2) ↪ constituentVerts (pathGraph (k + 4)) v₂ v₁ :=
          ⟨fun i ↦ ⟨⟨i.val + 2, by omega⟩, (hcv₂ _).mpr (by dsimp only; omega)⟩,
            fun a b h ↦ by
              have := congrArg (fun z ↦ z.val.val) h
              dsimp only at this
              exact Fin.ext (by omega)⟩
        have hemb_val : ∀ j : Fin (k + 2), (emb j).val.val = j.val + 2 := fun _ ↦ rfl
        symm
        refine Finset.card_bij (fun F _ ↦ F.map emb.sym2Map) ?_ ?_ ?_
        · intro F hF
          rw [mem_eFix_iff, isFLegal_iff] at hF
          rw [mem_eFixAt_iff, isFLegal_iff]
          have hsub_edge : F.map emb.sym2Map ⊆
              (constituent (pathGraph (k + 4)) v₂ v₁).edgeFinset := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
            have hy' := SimpleGraph.mem_edgeFinset.mp (hF.1 hy)
            rw [SimpleGraph.mem_edgeFinset]
            induction y using Sym2.ind with
            | _ a b =>
              change (constituent (pathGraph (k + 4)) v₂ v₁).Adj (emb a) (emb b)
              rw [constituent_adj_iff, SimpleGraph.pathGraph_adj]
              have hy'' : (pathGraph (k + 2)).Adj a b := hy'
              rw [SimpleGraph.pathGraph_adj] at hy''
              have hae := hemb_val a
              have hbe := hemb_val b
              omega
          have hzero_v₂ : edgeDeg (F.map emb.sym2Map)
              ⟨v₂, left_mem_constituentVerts _ _ _⟩ = 0 := by
            rw [edgeDeg_eq_zero_iff]
            intro x hx hmem
            rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
            induction y using Sym2.ind with
            | _ a b =>
              change (⟨v₂, left_mem_constituentVerts _ _ _⟩ : constituentVerts _ _ _) ∈
                s(emb a, emb b) at hmem
              rw [Sym2.mem_iff] at hmem
              have hae := hemb_val a
              have hbe := hemb_val b
              have hval : a.val = 0 ∨ b.val = 0 := by
                rcases hmem with h | h
                · left
                  have hv₂_sub : (⟨v₂, left_mem_constituentVerts _ _ _⟩ :
                      constituentVerts (pathGraph (k + 4)) v₂ v₁).val.val = 2 := rfl
                  have := congrArg (fun z ↦ z.val.val) h
                  omega
                · right
                  have hv₂_sub : (⟨v₂, left_mem_constituentVerts _ _ _⟩ :
                      constituentVerts (pathGraph (k + 4)) v₂ v₁).val.val = 2 := rfl
                  have := congrArg (fun z ↦ z.val.val) h
                  omega
              rcases hval with ha0 | hb0
              · have h1 := one_le_edgeDeg_of_mem hy (Sym2.mem_mk_left a b)
                have hd := hF.2 a
                have hda := degree_pathGraph a
                split_ifs at hda <;> omega
              · have h1 := one_le_edgeDeg_of_mem hy (Sym2.mem_mk_right a b)
                have hd := hF.2 b
                have hdb := degree_pathGraph b
                split_ifs at hdb <;> omega
          refine ⟨⟨hsub_edge, fun x ↦ ?_⟩, ?_⟩
          · by_cases hx1 : x.val.val = 1
            · have hzero : edgeDeg (F.map emb.sym2Map) x = 0 := by
                rw [edgeDeg_eq_zero_iff]
                intro z hz hmem
                rcases Finset.mem_map.mp hz with ⟨y, _, rfl⟩
                induction y using Sym2.ind with
                | _ a b =>
                  change x ∈ s(emb a, emb b) at hmem
                  rw [Sym2.mem_iff] at hmem
                  have hae := hemb_val a
                  have hbe := hemb_val b
                  rcases hmem with h | h <;>
                    (have := congrArg (fun z ↦ z.val.val) h; omega)
              rw [hzero]; omega
            · have hx2 : 2 ≤ x.val.val := by have := (hcv₂ x.val).mp x.prop; omega
              let i : Fin (k + 2) := ⟨x.val.val - 2, by omega⟩
              have hxi : x = emb i := by
                apply Subtype.ext; apply Fin.ext
                have hi_val : i.val = x.val.val - 2 := rfl
                have hei := hemb_val i
                omega
              rw [hxi, edgeDeg_map emb F i]
              have hei := hemb_val i
              have hxv₁ : (emb i).val ≠ v₁ := by
                intro heq; have := congrArg Fin.val heq; omega
              rw [constituent_degree_eq (emb i) hxv₁]
              have hd1 := degree_pathGraph i
              have hd2 := degree_pathGraph (emb i).val
              have hle := hF.2 i
              rw [hei] at hd2
              split_ifs at hd1 hd2 <;> omega
          · rw [hzero_v₂, constituent_degree_eq
              ⟨v₂, left_mem_constituentVerts _ _ _⟩ hadj.ne.symm]
            have hdv₂ := degree_pathGraph v₂
            change 2 * (0 + 1) ≤ (pathGraph (k + 4)).degree v₂
            rw [hdv₂]
            split_ifs <;> omega
        · intro F₁ _ F₂ _ h
          exact Finset.map_injective _ h
        · intro F' hF'
          rw [mem_eFixAt_iff, isFLegal_iff] at hF'
          have hdv₂ : (constituent (pathGraph (k + 4)) v₂ v₁).degree
              ⟨v₂, left_mem_constituentVerts _ _ _⟩ = 2 := by
            rw [constituent_degree_eq
              ⟨v₂, left_mem_constituentVerts _ _ _⟩ hadj.ne.symm]
            have hdv2 := degree_pathGraph v₂
            split_ifs at hdv2 <;> omega
          have hzero_v₂ : edgeDeg F' ⟨v₂, left_mem_constituentVerts _ _ _⟩ = 0 := by
            have := hF'.2; omega
          have hdv₁ : (constituent (pathGraph (k + 4)) v₂ v₁).degree
              ⟨v₁, right_mem_constituentVerts _ _ _⟩ = 1 := constituent_degree_other hT hadj.symm
          have hzero_v₁ : edgeDeg F' ⟨v₁, right_mem_constituentVerts _ _ _⟩ = 0 := by
            have := hF'.1.2 ⟨v₁, right_mem_constituentVerts _ _ _⟩; omega
          let F : Finset (Sym2 (Fin (k + 2))) :=
            (pathGraph (k + 2)).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F')
          have hmap_eq : F.map emb.sym2Map = F' := by
            ext z
            simp only [Finset.mem_map, F, Finset.mem_filter]
            constructor
            · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
            · intro hz
              have hz_edge := SimpleGraph.mem_edgeFinset.mp (hF'.1.1 hz)
              induction z using Sym2.ind with
              | _ a b =>
                have ha_ne1 : a.val.val ≠ 1 := by
                  intro h1
                  have ha_eq : a = ⟨v₁, right_mem_constituentVerts _ _ _⟩ :=
                    Subtype.ext (Fin.ext (by omega))
                  have hmem_a : (⟨v₁, right_mem_constituentVerts _ _ _⟩ :
                      constituentVerts (pathGraph (k + 4)) v₂ v₁) ∈ s(a, b) := by
                    rw [← ha_eq]; exact Sym2.mem_mk_left a b
                  have hpos := one_le_edgeDeg_of_mem hz hmem_a
                  omega
                have hb_ne1 : b.val.val ≠ 1 := by
                  intro h1
                  have hb_eq : b = ⟨v₁, right_mem_constituentVerts _ _ _⟩ :=
                    Subtype.ext (Fin.ext (by omega))
                  have hmem_b : (⟨v₁, right_mem_constituentVerts _ _ _⟩ :
                      constituentVerts (pathGraph (k + 4)) v₂ v₁) ∈ s(a, b) := by
                    rw [← hb_eq]; exact Sym2.mem_mk_right a b
                  have hpos := one_le_edgeDeg_of_mem hz hmem_b
                  omega
                have ha_ge2 : 2 ≤ a.val.val := by have := (hcv₂ a.val).mp a.prop; omega
                have hb_ge2 : 2 ≤ b.val.val := by have := (hcv₂ b.val).mp b.prop; omega
                let ia : Fin (k + 2) := ⟨a.val.val - 2, by omega⟩
                let ib : Fin (k + 2) := ⟨b.val.val - 2, by omega⟩
                have hia : ia.val = a.val.val - 2 := rfl
                have hib : ib.val = b.val.val - 2 := rfl
                have hea : emb ia = a := by
                  apply Subtype.ext; apply Fin.ext; have := hemb_val ia; omega
                have heb : emb ib = b := by
                  apply Subtype.ext; apply Fin.ext; have := hemb_val ib; omega
                refine ⟨s(ia, ib), ⟨?_, ?_⟩, ?_⟩
                · rw [SimpleGraph.mem_edgeFinset]
                  change (pathGraph (k + 2)).Adj ia ib
                  rw [SimpleGraph.pathGraph_adj]
                  have hab : (pathGraph (k + 4)).Adj a.val b.val := constituent_adj_iff.mp hz_edge
                  rw [SimpleGraph.pathGraph_adj] at hab
                  omega
                · change s(emb ia, emb ib) ∈ F'
                  rwa [hea, heb]
                · change s(emb ia, emb ib) = s(a, b)
                  rw [hea, heb]
          refine ⟨F, ?_, hmap_eq⟩
          rw [mem_eFix_iff, isFLegal_iff]
          refine ⟨Finset.filter_subset _ _, fun i ↦ ?_⟩
          by_cases hi0 : i.val = 0
          · have hzero_i : edgeDeg F i = 0 := by
              rw [← edgeDeg_map emb F i, hmap_eq]
              have hei := hemb_val i
              have hi_eq : emb i = ⟨v₂, left_mem_constituentVerts _ _ _⟩ := by
                apply Subtype.ext; apply Fin.ext
                change (emb i).val.val = v₂.val
                omega
              rwa [hi_eq]
            rw [hzero_i]; omega
          · rw [← edgeDeg_map emb F i, hmap_eq]
            have hle := hF'.1.2 (emb i)
            have hemb := hemb_val i
            have hxv₁ : (emb i).val ≠ v₁ := by
              intro heq; have := congrArg Fin.val heq; omega
            rw [constituent_degree_eq (emb i) hxv₁] at hle
            have hd1 := degree_pathGraph i
            have hd2 := degree_pathGraph (emb i).val
            rw [hemb] at hd2
            split_ifs at hd1 hd2 <;> omega
      rw [hred, hcardT₁_at, hcardT₂_at, hcardT₁, hcardT₂, one_mul, one_mul]
      have hfib : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      exact hfib.symm

/-- Counterexample for Corollary `cor:path` (`main.tex:486-489`) at $n = 1$:
$|E_{fix}(P_1)| = 1 \neq 0 = \mathbb{F}_{1 - 1}$. -/
theorem cor_path_counterexample_one :
    (eFix (pathGraph 1)).card = 1 ∧ Nat.fib (1 - 1) = 0 ∧
      (eFix (pathGraph 1)).card ≠ Nat.fib (1 - 1) := by
  have h1 : (eFix (pathGraph 1)).card = 1 := by
    have hsub : eFix (pathGraph 1) = {∅} := by
      ext F
      simp only [mem_eFix_iff, isFLegal_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, _⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have he' := SimpleGraph.mem_edgeFinset.mp (hsub he)
        induction e using Sym2.ind with
        | _ a b => exact (pathGraph 1).loopless.irrefl a (Subsingleton.elim b a ▸ he')
      · rintro rfl
        exact ⟨Finset.empty_subset _, fun v ↦ by simp⟩
    rw [hsub, Finset.card_singleton]
  exact ⟨h1, rfl, by rw [h1]; decide⟩

end Papers.arxiv_2312_13769
