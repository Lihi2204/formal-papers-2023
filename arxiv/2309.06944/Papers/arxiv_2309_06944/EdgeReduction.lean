module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Papers.arxiv_2309_06944.Basic

import Mathlib.Tactic.FinCases

/-!
# Edge Reductions, Girth, and Line-Graph Distance (Claims 4–5 Setup)

Pure `SimpleGraph` foundation and reduction definition for the cyclically 5-edge-connected case of
Section 3 of arXiv:2309.06944 (*Three-cuts are a charm: acyclicity in 3-connected cubic graphs*):

1. Minimum order (`≥ 10`), girth (`≥ 5`), line-graph distance 2, and local neighborhood structure
   of finite cubic cyclically 5-edge-connected graphs.
2. Shared vertex-deletion, cut-counting, matching surgery, and cycle-lifting infrastructure.
3. The $(\alpha\beta:\gamma\delta)_{uv}$-reduction (`edgeReduce`): definition, vertex
   count, and preservation of cubicity.

## Main declarations
- `IsCubic.ten_le_card_of_isCyclicallyEdgeConnected_five`,
  `IsCubic.no_three_or_four_cycle_of_cyc5`,
  `IsCubic.not_adj_of_adj_of_cyc5`,
  `IsCubic.eq_or_eq_of_four_cycle_of_cyc5`,
  `IsCubic.common_neighbor_unique_of_cyc5`
- `SimpleGraph.lineGraph`, `lineGraph_edist_eq_two_iff`,
  `lineGraph_dist_eq_two_iff`, `edge_dist_two_decomp`,
  `IsCubic.edge_neighborhood_six_distinct_of_cyc5`,
  `IsCubic.no_edge_dist_le_two_of_no_edge_dist_two`
- `cycle_lift_subtype`
- `edgeReduce`, `edgeReduce_card`, `edgeReduce_isCubic`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (Claims 4–5 setup, lines 391–444):
  `SimpleGraph.lineGraph`, `edge_dist_two_decomp`,
  `IsCubic.edge_neighborhood_six_distinct_of_cyc5`,
  `IsCubic.no_edge_dist_le_two_of_no_edge_dist_two`,
  `edgeReduce`, `edgeReduce_isCubic`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Girth, Minimum Order, and Line-Graph Distance in Cyclically 5-Edge-Connected Graphs -/

section GirthAndLineGraph

variable {V : Type*}

private lemma three_le_ncard_verts_of_not_isAcyclic [Finite V] {G : SimpleGraph V}
    {S : Set V} (h : ¬ (G.induce S).IsAcyclic) : 3 ≤ S.ncard := by
  classical
  rw [IsAcyclic] at h; push Not at h
  obtain ⟨u, c, hc⟩ := h
  have hlen := hc.three_le_length
  have hfin : Fintype S := Fintype.ofFinite S
  have hle : c.support.tail.length ≤ Fintype.card S := hc.support_nodup.length_le_card
  rw [Set.fintypeCard_eq_ncard, List.length_tail, c.length_support] at hle
  omega

private lemma sym2_mk_ne_of_left_notMem {a b x y : V} (hax : a ≠ x) (hay : a ≠ y) :
    s(a, b) ≠ s(x, y) := fun h ↦
  (Sym2.eq_iff.mp h).elim (fun h' ↦ hax h'.1) (fun h' ↦ hay h'.1)

private lemma triangle_walk_isCycle {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩
  · rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil,
      List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_nil⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨sym2_mk_ne_of_left_notMem hab.ne hca.ne.symm,
        Sym2.eq_swap ▸ sym2_mk_ne_of_left_notMem hbc.ne hab.ne.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact sym2_mk_ne_of_left_notMem hbc.ne hab.ne.symm
    · exact List.not_mem_nil
  · simp [hab.ne.symm, hbc.ne, hca.ne]

private lemma exists_triangle_of_adj {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ C : SimpleCycle G, C.length = 3 :=
  ⟨SimpleCycle.ofWalk _ (triangle_walk_isCycle hab hbc hca), by simp⟩

private lemma four_cycle_walk_isCycle {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩
  · rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil,
      List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, ?_, List.nodup_nil⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨sym2_mk_ne_of_left_notMem hab.ne hac,
        sym2_mk_ne_of_left_notMem hac hda.ne.symm,
        Sym2.eq_swap ▸ sym2_mk_ne_of_left_notMem hbd hab.ne.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨sym2_mk_ne_of_left_notMem hbc.ne hbd,
        sym2_mk_ne_of_left_notMem hbd hab.ne.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact sym2_mk_ne_of_left_notMem hcd.ne hac.symm
    · exact List.not_mem_nil
  · simp [hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]

private lemma exists_four_cycle_of_adj {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ C : SimpleCycle G, C.length = 4 :=
  ⟨SimpleCycle.ofWalk _ (four_cycle_walk_isCycle hab hbc hcd hda hac hbd), by simp⟩

/-- Every nonempty finite cubic cyclically 5-edge-connected graph has at least 10 vertices. -/
theorem IsCubic.ten_le_card_of_isCyclicallyEdgeConnected_five [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) :
    10 ≤ Fintype.card V := by
  classical
  have h4 := hG.four_le_card; have heven := hG.even_card
  have h2E : 2 * G.edgeSet.ncard = 3 * Fintype.card V := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]; exact hG.two_mul_card_edgeFinset
  have hconn_else : (¬ ∃ S : Set V, IsCyclicEdgeCut G S) →
      cyclicEdgeConnectivity G = (G.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) + 1 :=
    cyclicEdgeConnectivity_eq_edge_sub_vert_add_one
  by_contra! hlt
  have hcard_cases : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 := by
    obtain ⟨m, hm⟩ := heven; omega
  rcases hcard_cases with hV4 | hV6 | hV8
  · have hno : ¬ ∃ S : Set V, IsCyclicEdgeCut G S := by
      rintro ⟨S, hS1, hS2⟩
      have h1 := three_le_ncard_verts_of_not_isAcyclic hS1
      have h2 := three_le_ncard_verts_of_not_isAcyclic hS2
      have hsum : S.ncard + Sᶜ.ncard = Fintype.card V := by
        rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' Sᶜ, Set.toFinset_compl]
        exact Finset.card_add_card_compl S.toFinset
      omega
    have hconn := hconn_else hno; have h5le : (5 : ℤ) ≤ cyclicEdgeConnectivity G := h5; omega
  · by_cases hex : ∃ S : Set V, IsCyclicEdgeCut G S
    · obtain ⟨S, hS1, hS2⟩ := hex
      have h1 := three_le_ncard_verts_of_not_isAcyclic hS1
      have h2 := three_le_ncard_verts_of_not_isAcyclic hS2
      have hsum : S.ncard + Sᶜ.ncard = Fintype.card V := by
        rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' Sᶜ, Set.toFinset_compl]
        exact Finset.card_add_card_compl S.toFinset
      have hS3 : S.ncard = 3 := by omega
      obtain ⟨u, c, hc⟩ := by rw [IsAcyclic] at hS1; push Not at hS1; exact hS1
      have hc3 : 3 ≤ (G.induce S).edgeSet.ncard := by
        have hsub : ((SimpleCycle.ofWalk c hc).edges : Set (Sym2 S)) ⊆ (G.induce S).edgeSet :=
          fun _ he ↦ (SimpleCycle.ofWalk c hc).edges_subset_edgeSet he
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset] at hle
        have hlen := (SimpleCycle.ofWalk c hc).three_le_length
        rw [SimpleCycle.length_def] at hlen; omega
      have hdeg := hG.sum_degree_induce_add_edgeCut S
      have h5le := h5.le_ncard_edgeCut_of_isCyclicEdgeCut ⟨hS1, hS2⟩; omega
    · have hconn := hconn_else hex; have h5le : (5 : ℤ) ≤ cyclicEdgeConnectivity G := h5; omega
  · have hno34 := hG.no_four_cycle_of_isCyclicallyEdgeConnected_five (by omega) h5
    have htri : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z := fun x y z hxy hyz hxz ↦ by
      obtain ⟨C, hC⟩ := exists_triangle_of_adj hxy hyz hxz.symm; exact (hno34 C).1 hC
    have hc4 : ∀ x y z w : V, G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x → x = z ∨ y = w :=
      fun x y z w hxy hyz hzw hwx ↦ by
        by_contra! hne; obtain ⟨C, hC⟩ := exists_four_cycle_of_adj hxy hyz hzw hwx hne.1 hne.2
        exact (hno34 C).2 hC
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨a, b, c, hab, hac, hbc, hN0⟩ := hG.exists_three_neighbors v₀
    have ha0 : G.Adj v₀ a := by rw [← mem_neighborSet, hN0]; simp
    have hb0 : G.Adj v₀ b := by rw [← mem_neighborSet, hN0]; simp
    have hc0 : G.Adj v₀ c := by rw [← mem_neighborSet, hN0]; simp
    let S0 : Finset V := {v₀, a, b, c}
    let Sa : Finset V := G.neighborFinset a \ {v₀}
    let Sb : Finset V := G.neighborFinset b \ {v₀}
    let Sc : Finset V := G.neighborFinset c \ {v₀}
    have hS0_card : S0.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [ha0.ne, hb0.ne, hc0.ne]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hSx_card : ∀ x : V, G.Adj v₀ x → (G.neighborFinset x \ {v₀}).card = 2 := fun x hx ↦ by
      rw [Finset.card_sdiff_of_subset (by simp [hx.symm]),
        card_neighborFinset_eq_degree, hG.degree_eq x, Finset.card_singleton]
    have hdisj0 : ∀ x : V, G.Adj v₀ x → Disjoint S0 (G.neighborFinset x \ {v₀}) := fun x hx ↦ by
      rw [Finset.disjoint_left]; intro z hz0 hzx
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hzx
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hz0
      rcases hz0 with hzv | hza | hzb | hzc
      · exact hzx.2 hzv
      · exact htri v₀ x a hx (hza ▸ hzx.1) ha0
      · exact htri v₀ x b hx (hzb ▸ hzx.1) hb0
      · exact htri v₀ x c hx (hzc ▸ hzx.1) hc0
    have hdisj_xy : ∀ x y : V, x ≠ y → G.Adj v₀ x → G.Adj v₀ y →
        Disjoint (G.neighborFinset x \ {v₀}) (G.neighborFinset y \ {v₀}) :=
      fun x y hxy hx hy ↦ by
        rw [Finset.disjoint_left]; intro z hzx hzy
        simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hzx hzy
        rcases hc4 v₀ x z y hx hzx.1 hzy.1.symm hy.symm with h | h
        · exact hzx.2 h.symm
        · exact hxy h
    have hsum10 : (S0 ∪ Sa ∪ Sb ∪ Sc).card = 10 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj0 c hc0, hdisj_xy a c hac ha0 hc0⟩,
            hdisj_xy b c hbc hb0 hc0⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hdisj0 b hb0, hdisj_xy a b hab ha0 hb0⟩),
        Finset.card_union_of_disjoint (hdisj0 a ha0),
        hS0_card, hSx_card a ha0, hSx_card b hb0, hSx_card c hc0]
    have hle := Finset.card_le_univ (S0 ∪ Sa ∪ Sb ∪ Sc); omega

/-- A finite cubic cyclically 5-edge-connected graph has no 3-cycle and no 4-cycle. -/
theorem IsCubic.no_three_or_four_cycle_of_cyc5 [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) (C : SimpleCycle G) :
    C.length ≠ 3 ∧ C.length ≠ 4 := by
  have hne : Nonempty V := by obtain ⟨u, _, _⟩ := C.exists_ofWalk_eq; exact ⟨u⟩
  exact hG.no_four_cycle_of_isCyclicallyEdgeConnected_five
    (by have := hG.ten_le_card_of_isCyclicallyEdgeConnected_five h5; omega) h5 C

/-- A finite cubic cyclically 5-edge-connected graph is triangle-free at the vertex level. -/
theorem IsCubic.not_adj_of_adj_of_cyc5 [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj a c := fun hac ↦ by
  obtain ⟨C, hC⟩ := exists_triangle_of_adj hab hbc hac.symm
  exact (hG.no_three_or_four_cycle_of_cyc5 h5 C).1 hC

/-- A finite cubic cyclically 5-edge-connected graph has no 4-cycles at the vertex level. -/
theorem IsCubic.eq_or_eq_of_four_cycle_of_cyc5 [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra! hne
  obtain ⟨C, hC⟩ := exists_four_cycle_of_adj hab hbc hcd hda hne.1 hne.2
  exact (hG.no_three_or_four_cycle_of_cyc5 h5 C).2 hC

/-- In a finite cubic cyclically 5-edge-connected graph, any two distinct vertices have at most
one common neighbor. -/
theorem IsCubic.common_neighbor_unique_of_cyc5 [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) {a b c d : V}
    (hac : a ≠ c) (hab : G.Adj a b) (hcb : G.Adj c b) (had : G.Adj a d) (hcd : G.Adj c d) :
    b = d :=
  (hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hab hcb.symm hcd had.symm).resolve_left hac

/-- Characterization of extended distance 2 in `G.lineGraph`. -/
theorem lineGraph_edist_eq_two_iff {G : SimpleGraph V} (e f : G.edgeSet) :
    G.lineGraph.edist e f = 2 ↔
      e ≠ f ∧ (¬ ∃ v : V, v ∈ e.1 ∧ v ∈ f.1) ∧
        ∃ g : G.edgeSet, (∃ u : V, u ∈ e.1 ∧ u ∈ g.1) ∧ (∃ w : V, w ∈ g.1 ∧ w ∈ f.1) := by
  rw [edist_eq_two_iff, lineGraph_adj_iff_exists, not_and]
  refine ⟨fun ⟨hne, hna, ⟨g, hg1, hg2⟩⟩ ↦ ⟨hne, hna hne, g, hg1.2, ?_⟩,
    fun ⟨hne, hdisj, ⟨g, hge, hgf⟩⟩ ↦ ⟨hne, fun _ ↦ hdisj, ⟨g, ⟨?_, hge⟩, ⟨?_, ?_⟩⟩⟩⟩
  · obtain ⟨w, hw1, hw2⟩ := hg2.2; exact ⟨w, hw2, hw1⟩
  · exact fun heq ↦ hdisj (let ⟨w, hw1, hw2⟩ := hgf; ⟨w, heq ▸ hw1, hw2⟩)
  · exact fun heq ↦ hdisj (let ⟨u, hu1, hu2⟩ := hge; ⟨u, hu1, heq ▸ hu2⟩)
  · obtain ⟨w, hw1, hw2⟩ := hgf; exact ⟨w, hw2, hw1⟩

/-- Bridge between `dist = 2` and `edist = 2` in `G.lineGraph`. -/
theorem lineGraph_dist_eq_two_iff {G : SimpleGraph V} (e f : G.edgeSet) :
    G.lineGraph.dist e f = 2 ↔ G.lineGraph.edist e f = 2 := by
  rw [dist, ENat.toNat_eq_iff (by norm_num)]; rfl

private lemma sym2_eq_mk_of_mem_of_mem {g : Sym2 V} {α u : V} (hne : α ≠ u)
    (hα : α ∈ g) (hu : u ∈ g) : g = s(α, u) := by
  induction g using Sym2.inductionOn with
  | _ x y =>
    simp only [Sym2.mem_iff] at hα hu
    rcases hα with rfl | rfl <;> rcases hu with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne rfl).elim

private lemma exists_pair_of_mem_sym2 {e : Sym2 V} {α : V} (hα : α ∈ e) :
    ∃ α' : V, e = s(α, α') := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases Sym2.mem_iff.mp hα with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨a, Sym2.eq_swap⟩

/-- Endpoint decomposition of an edge `f` at line-graph distance 2 from `e`. -/
theorem edge_dist_two_decomp {G : SimpleGraph V} {e f : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (hdist : G.lineGraph.edist ⟨e, he⟩ ⟨f, hf⟩ = 2) :
    ∃ α α' u v : V,
      e = s(α, α') ∧ f = s(u, v) ∧ G.Adj α u ∧ u ≠ α ∧ u ≠ α' ∧ v ≠ α ∧ v ≠ α' := by
  obtain ⟨_, hdisj, ⟨⟨g0, hgE⟩, ⟨α, hαe, hαg⟩, ⟨u, hug, huf⟩⟩⟩ :=
    (lineGraph_edist_eq_two_iff ⟨e, he⟩ ⟨f, hf⟩).mp hdist
  have hau : α ≠ u := fun h ↦ hdisj ⟨α, hαe, h ▸ huf⟩
  have hg_eq : g0 = s(α, u) := sym2_eq_mk_of_mem_of_mem hau hαg hug
  have hAdj : G.Adj α u := by rw [hg_eq] at hgE; exact hgE
  obtain ⟨α', he_eq⟩ := exists_pair_of_mem_sym2 hαe
  obtain ⟨v, hf_eq⟩ := exists_pair_of_mem_sym2 huf
  refine ⟨α, α', u, v, he_eq, hf_eq, hAdj, hau.symm, ?_, ?_, ?_⟩
  · intro h; exact hdisj ⟨u, he_eq ▸ h ▸ Sym2.mem_mk_right _ _, hf_eq ▸ Sym2.mem_mk_left _ _⟩
  · intro h; exact hdisj ⟨v, he_eq ▸ h ▸ Sym2.mem_mk_left _ _, hf_eq ▸ Sym2.mem_mk_right _ _⟩
  · intro h; exact hdisj ⟨v, he_eq ▸ h ▸ Sym2.mem_mk_right _ _, hf_eq ▸ Sym2.mem_mk_right _ _⟩

private lemma three_ne_of_neighborSet_eq {G : SimpleGraph V} (hG : IsCubic G) {u a b c : V}
    (hN : G.neighborSet u = {a, b, c}) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have henc := hG u; rw [hN] at henc
  refine ⟨fun hab ↦ ?_, fun hac ↦ ?_, fun hbc ↦ ?_⟩
  · subst hab
    have h2 : ({a, c} : Set V).encard ≤ 2 :=
      (Set.encard_insert_le {c} a).trans (by rw [Set.encard_singleton]; norm_num)
    rw [show ({a, a, c} : Set V) = {a, c} by ext x; simp] at henc
    rw [henc] at h2; norm_num at h2
  · subst hac
    have h2 : ({a, b} : Set V).encard ≤ 2 :=
      (Set.encard_insert_le {b} a).trans (by rw [Set.encard_singleton]; norm_num)
    rw [show ({a, b, a} : Set V) = {a, b} by ext x; simp [or_comm]] at henc
    rw [henc] at h2; norm_num at h2
  · subst hbc
    have h2 : ({a, b} : Set V).encard ≤ 2 :=
      (Set.encard_insert_le {b} a).trans (by rw [Set.encard_singleton]; norm_num)
    rw [show ({a, b, b} : Set V) = {a, b} by ext x; simp] at henc
    rw [henc] at h2; norm_num at h2

/-- In a finite cubic cyclically 5-edge-connected graph, for any edge `uv` with
`N(u) = {v, α, γ}` and `N(v) = {u, β, δ}`, all six vertices `u, v, α, β, γ, δ` are pairwise
distinct and `{α, β, γ, δ}` are pairwise non-adjacent. -/
theorem IsCubic.edge_neighborhood_six_distinct_of_cyc5 [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {u v α β γ δ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ}) :
    (u ≠ v ∧ u ≠ α ∧ u ≠ β ∧ u ≠ γ ∧ u ≠ δ ∧
      v ≠ α ∧ v ≠ β ∧ v ≠ γ ∧ v ≠ δ ∧
      α ≠ β ∧ α ≠ γ ∧ α ≠ δ ∧ β ≠ γ ∧ β ≠ δ ∧ γ ≠ δ) ∧
    (¬ G.Adj α β ∧ ¬ G.Adj α γ ∧ ¬ G.Adj α δ ∧
      ¬ G.Adj β γ ∧ ¬ G.Adj β δ ∧ ¬ G.Adj γ δ) := by
  obtain ⟨hvα, hvγ, hαγ⟩ := three_ne_of_neighborSet_eq hG hNu
  obtain ⟨huβ, huδ, hβδ⟩ := three_ne_of_neighborSet_eq hG hNv
  have huα : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huγ : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvβ : G.Adj v β := by rw [← mem_neighborSet, hNv]; simp
  have hvδ : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  have hαβ : α ≠ β := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 huv (h ▸ hvβ) huα
  have hαδ : α ≠ δ := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 huv (h ▸ hvδ) huα
  have hβγ : β ≠ γ := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 huv (h ▸ hvβ) huγ
  have hγδ : γ ≠ δ := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 huv (h ▸ hvδ) huγ
  refine ⟨⟨huv.ne, huα.ne, huβ, huγ.ne, huδ, hvα, hvβ.ne, hvγ, hvδ.ne,
    hαβ, hαγ, hαδ, hβγ, hβδ, hγδ⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 huv hvβ h.symm huα.symm with h1 | h2
    · exact huβ h1
    · exact hvα h2
  · exact hG.not_adj_of_adj_of_cyc5 h5 huα.symm huγ
  · intro h; rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 huv hvδ h.symm huα.symm with h1 | h2
    · exact huδ h1
    · exact hvα h2
  · intro h; rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 huv hvβ h huγ.symm with h1 | h2
    · exact huβ h1
    · exact hvγ h2
  · exact hG.not_adj_of_adj_of_cyc5 h5 hvβ.symm hvδ
  · intro h; rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 huv hvδ h.symm huγ.symm with h1 | h2
    · exact huδ h1
    · exact hvγ h2

private lemma walk_exists_cons_of_ne {G : SimpleGraph V} {a b : V} (hne : a ≠ b)
    (p : G.Walk a b) : ∃ (z : V) (h : G.Adj a z) (r : G.Walk z b), p = Walk.cons h r := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h r => exact ⟨_, h, r, rfl⟩

private lemma walk_cycle_orient_first_edge {G : SimpleGraph V} {C : SimpleCycle G}
    {a b : V} (hab_mem : s(a, b) ∈ C.edges) :
    ∃ (c : G.Walk a a) (hc : c.IsCycle) (hax : G.Adj a b) (rest : G.Walk b a),
      c = Walk.cons hax rest ∧ SimpleCycle.ofWalk c hc = C := by
  classical
  obtain ⟨u, w, hw, rfl⟩ := C.exists_ofWalk_eq
  have ha_supp : a ∈ w.support := w.fst_mem_support_of_mem_edges
    ((SimpleCycle.mem_edges_ofWalk_iff w hw s(a, b)).mp hab_mem)
  generalize hw'_eq : w.rotate a ha_supp = w'
  have hw' : w'.IsCycle := hw'_eq ▸ hw.rotate ha_supp
  have hCw' : SimpleCycle.ofWalk w' hw' = SimpleCycle.ofWalk w hw := by
    subst hw'_eq; exact SimpleCycle.ofWalk_rotate w hw ha_supp
  cases w' with
  | nil => exact (hw'.ne_nil rfl).elim
  | @cons _ y _ hay q =>
    by_cases hyb : y = b
    · subst hyb; exact ⟨Walk.cons hay q, hw', hay, q, rfl, hCw'⟩
    · obtain ⟨z, haz, r, hqrev⟩ := walk_exists_cons_of_ne hay.ne q.reverse
      have hrev_eq : (Walk.cons hay q).reverse =
          Walk.cons haz (r.append (Walk.cons hay.symm Walk.nil)) := by
        rw [Walk.reverse_cons, hqrev, Walk.cons_append]
      have hrev_cyc : ((Walk.cons hay q).reverse).IsCycle := hw'.reverse
      have hmem_z : s(a, z) ∈ (SimpleCycle.ofWalk (Walk.cons hay q) hw').edges := by
        rw [SimpleCycle.mem_edges_ofWalk_iff, ← List.mem_reverse, ← Walk.edges_reverse, hrev_eq]
        simp
      have hmem_y : s(a, y) ∈ (SimpleCycle.ofWalk (Walk.cons hay q) hw').edges := by
        rw [SimpleCycle.mem_edges_ofWalk_iff]; simp
      have hne_yz : y ≠ z := fun heq ↦ by
        have htrail := hrev_cyc.isTrail
        rw [hrev_eq, Walk.isTrail_cons] at htrail
        have hm : s(z, a) ∈ (r.append (Walk.cons hay.symm Walk.nil)).edges := by
          rw [Walk.edges_append, List.mem_append]; right; simp [heq, Sym2.eq_swap]
        exact htrail.2 (Sym2.eq_swap ▸ hm)
      have hne_syz : s(a, y) ≠ s(a, z) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun h1 ↦ hne_yz h1.2) (fun h1 ↦ (haz.ne h1.1).elim)
      have ha_mem : a ∈ (cycleVerts (SimpleCycle.ofWalk (Walk.cons hay q) hw')) :=
        ⟨s(a, b), hCw' ▸ hab_mem, Sym2.mem_mk_left a b⟩
      have hinc := (SimpleCycle.ofWalk (Walk.cons hay q) hw').card_edges_incident_of_mem ha_mem
      have hpair : ({s(a, y), s(a, z)} : Finset (Sym2 V)) =
          (SimpleCycle.ofWalk (Walk.cons hay q) hw').edges.filter (fun e ↦ a ∈ e) := by
        refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hmem_y, Sym2.mem_mk_left a y⟩
          · exact Finset.mem_filter.mpr ⟨hmem_z, Sym2.mem_mk_left a z⟩
        · rw [hinc, Finset.card_pair hne_syz]
      have hmem_ab : s(a, b) ∈ ({s(a, y), s(a, z)} : Finset (Sym2 V)) := by
        rw [hpair, Finset.mem_filter]; exact ⟨hCw' ▸ hab_mem, Sym2.mem_mk_left a b⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_ab
      have hzb : z = b := by
        rcases hmem_ab with h1 | h2
        · exfalso; exact (Sym2.eq_iff.mp h1).elim (fun h' ↦ hyb h'.2.symm)
            (fun h' ↦ hay.ne h'.1)
        · exact (Sym2.eq_iff.mp h2).elim (fun h' ↦ h'.2.symm) (fun h' ↦ (haz.ne h'.1).elim)
      subst hzb
      have hc_cyc : (Walk.cons haz (r.append (Walk.cons hay.symm Walk.nil))).IsCycle :=
        hrev_eq ▸ hrev_cyc
      refine ⟨Walk.cons haz (r.append (Walk.cons hay.symm Walk.nil)), hc_cyc, haz,
        r.append (Walk.cons hay.symm Walk.nil), rfl, ?_⟩
      apply SimpleCycle.ext; ext e; simp only [SimpleCycle.mem_edges_ofWalk_iff]
      rw [← hrev_eq, Walk.edges_reverse, List.mem_reverse, ← SimpleCycle.mem_edges_ofWalk_iff _ hw',
        hCw', SimpleCycle.mem_edges_ofWalk_iff]

private lemma exists_edge_dist_two_of_mem_cycle [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {C : SimpleCycle G} {e f : Sym2 V} (he : e ∈ G.edgeSet) (hfC : f ∈ C.edges)
    (hclose : f = e ∨ G.lineGraph.Adj ⟨e, he⟩ ⟨f, C.edges_subset_edgeSet hfC⟩) :
    ∃ (g : Sym2 V), ∃ hg : g ∈ C.edges,
      G.lineGraph.edist ⟨e, he⟩ ⟨g, C.edges_subset_edgeSet hg⟩ = 2 := by
  have h5len : 5 ≤ C.length := by
    have h3 := C.three_le_length; have hno := hG.no_three_or_four_cycle_of_cyc5 h5 C; omega
  have hex_a : ∃ a b : V, f = s(a, b) ∧ a ∈ e := by
    rcases hclose with hfe | hadj
    · induction e using Sym2.inductionOn with
      | _ a b => exact ⟨a, b, hfe, Sym2.mem_mk_left a b⟩
    · obtain ⟨a, hae, haf⟩ := hadj.2; obtain ⟨b, rfl⟩ := exists_pair_of_mem_sym2 haf
      exact ⟨a, b, rfl, hae⟩
  obtain ⟨a, b, rfl, hae⟩ := hex_a
  obtain ⟨a', rfl⟩ := exists_pair_of_mem_sym2 hae
  obtain ⟨c, hc, hab, rest, hc_eq, hCc⟩ := walk_cycle_orient_first_edge hfC
  have hc5 : 5 ≤ rest.length + 1 := by
    have := SimpleCycle.length_ofWalk c hc; rw [hCc, hc_eq, Walk.length_cons] at this; omega
  cases rest with
  | nil => simp at hc5
  | @cons _ x₁ _ hbx₁ rest₁ =>
    cases rest₁ with
    | nil => simp at hc5
    | @cons _ x₂ _ hx₁₂ rest₂ =>
      have hnd := hc.support_nodup; rw [hc_eq] at hnd
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      have hx₁_ne_a : x₁ ≠ a := fun h ↦ hnd.2.1 (h ▸ rest₂.end_mem_support)
      have hx₂_ne_a : x₂ ≠ a := fun h ↦ by
        cases rest₂ with
        | nil => simp at hc5
        | @cons _ x₃ _ hx₂₃ rest₃ =>
          have hnd2 := hnd.2.2; rw [Walk.support_cons, List.nodup_cons] at hnd2
          exact hnd2.1 (h ▸ rest₃.end_mem_support)
      have hx₂_ne_b : x₂ ≠ b := fun h ↦ hnd.1.2 (h ▸ rest₂.start_mem_support)
      have hx₁_ne_b : x₁ ≠ b := hbx₁.ne.symm
      rcases hclose with heq | hadj
      · have hba' : b = a' :=
          (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ (hab.ne h.2.symm).elim)
        subst hba'
        let g : Sym2 V := s(x₁, x₂)
        have hgC : g ∈ C.edges := by rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_eq]; simp [g]
        have hgE := C.edges_subset_edgeSet hgC
        have hdisj : ¬ ∃ v : V, v ∈ s(a, b) ∧ v ∈ g := by
          rintro ⟨v, hv1, hv2⟩; simp only [g, Sym2.mem_iff] at hv1 hv2
          rcases hv1 with hva | hvb <;> rcases hv2 with hvx1 | hvx2
          · exact hx₁_ne_a (hvx1.symm.trans hva)
          · exact hx₂_ne_a (hvx2.symm.trans hva)
          · exact hx₁_ne_b (hvx1.symm.trans hvb)
          · exact hx₂_ne_b (hvx2.symm.trans hvb)
        have hne : (⟨s(a, b), he⟩ : G.edgeSet) ≠ ⟨g, hgE⟩ := fun h ↦ by
          have hval : s(a, b) = g := congrArg Subtype.val h
          exact hdisj ⟨a, Sym2.mem_mk_left a b, by rw [← hval]; exact Sym2.mem_mk_left a b⟩
        refine ⟨g, hgC, (lineGraph_edist_eq_two_iff ⟨s(a, b), he⟩ ⟨g, hgE⟩).mpr
          ⟨hne, hdisj, ⟨s(b, x₁), hbx₁⟩, ⟨b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b x₁⟩,
            ⟨x₁, Sym2.mem_mk_right b x₁, Sym2.mem_mk_left x₁ x₂⟩⟩⟩
      · have hba' : b ≠ a' := fun h ↦
          hadj.1 (Subtype.ext (show s(a, a') = s(a, b) by rw [h]))
        have hx₁_ne_a' : x₁ ≠ a' := fun h ↦
          hG.not_adj_of_adj_of_cyc5 h5 hab hbx₁ (h ▸ (he : G.Adj a a'))
        let g : Sym2 V := s(b, x₁)
        have hgC : g ∈ C.edges := by rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_eq]; simp [g]
        have hgE := C.edges_subset_edgeSet hgC
        have hdisj : ¬ ∃ v : V, v ∈ s(a, a') ∧ v ∈ g := by
          rintro ⟨v, hv1, hv2⟩; simp only [g, Sym2.mem_iff] at hv1 hv2
          rcases hv1 with hva | hva' <;> rcases hv2 with hvb | hvx1
          · exact hab.ne.symm (hvb.symm.trans hva)
          · exact hx₁_ne_a (hvx1.symm.trans hva)
          · exact hba' (hvb.symm.trans hva')
          · exact hx₁_ne_a' (hvx1.symm.trans hva')
        have hne : (⟨s(a, a'), he⟩ : G.edgeSet) ≠ ⟨g, hgE⟩ := fun h ↦ by
          have hval : s(a, a') = g := congrArg Subtype.val h
          exact hdisj ⟨a, Sym2.mem_mk_left a a', by rw [← hval]; exact Sym2.mem_mk_left a a'⟩
        refine ⟨g, hgC, (lineGraph_edist_eq_two_iff ⟨s(a, a'), he⟩ ⟨g, hgE⟩).mpr
          ⟨hne, hdisj, ⟨s(a, b), hab⟩, ⟨a, Sym2.mem_mk_left a a', Sym2.mem_mk_left a b⟩,
            ⟨b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b x₁⟩⟩⟩

/-- If no edge at line-graph distance 2 from `e` belongs to any circuit in `𝒞`, then no edge at
line-graph distance at most 2 from `e` belongs to any circuit in `𝒞`. -/
theorem IsCubic.no_edge_dist_le_two_of_no_edge_dist_two [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {e : Sym2 V} (he : e ∈ G.edgeSet) {𝒞 : Set (SimpleCycle G)}
    (h2 : ∀ f (hf : f ∈ G.edgeSet), G.lineGraph.edist ⟨e, he⟩ ⟨f, hf⟩ = 2 →
      ∀ C ∈ 𝒞, f ∉ C.edges) :
    ∀ f (hf : f ∈ G.edgeSet), G.lineGraph.edist ⟨e, he⟩ ⟨f, hf⟩ ≤ 2 →
      ∀ C ∈ 𝒞, f ∉ C.edges := by
  intro f hf hle C hC hfC
  have hcases : G.lineGraph.edist ⟨e, he⟩ ⟨f, hf⟩ = 0 ∨
      G.lineGraph.edist ⟨e, he⟩ ⟨f, hf⟩ = 1 ∨
      G.lineGraph.edist ⟨e, he⟩ ⟨f, hf⟩ = 2 := by
    have hne_top : G.lineGraph.edist ⟨e, he⟩ ⟨f, hf⟩ ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide) hle
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [← hn] at hle ⊢
    have hn2 : n ≤ 2 := by exact_mod_cast hle
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp
  rcases hcases with h0 | h1 | h2'
  · rw [edist_eq_zero_iff] at h0
    have hfe : f = e := (congrArg Subtype.val h0).symm
    obtain ⟨g, hgC, hg2⟩ := exists_edge_dist_two_of_mem_cycle hG h5 he hfC (Or.inl hfe)
    exact h2 g (C.edges_subset_edgeSet hgC) hg2 C hC hgC
  · rw [edist_eq_one_iff_adj] at h1
    obtain ⟨g, hgC, hg2⟩ := exists_edge_dist_two_of_mem_cycle hG h5 he hfC (Or.inr h1)
    exact h2 g (C.edges_subset_edgeSet hgC) hg2 C hC hgC
  · exact h2 f hf h2' C hC hfC

end GirthAndLineGraph

/-! ### Shared Infrastructure for Vertex Deletions, Edge Cuts, and PM Surgery -/

section SharedHelpers

variable {V : Type*}

private lemma encard_three_of_insert_sdiff_singleton {α : Type*} {S : Set α} {u a : α}
    (hS : S.encard = 3) (hu : u ∈ S) (ha : a ∉ S) :
    (insert a (S \ {u})).encard = 3 := by
  have hfin : S.Finite := Set.finite_of_encard_eq_coe hS
  have hnc : S.ncard = 3 := by rw [Set.ncard_def, hS]; rfl
  have h1 : (S \ {u}).ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one hu hfin
  have ha_diff : a ∉ S \ {u} := fun h ↦ ha h.1
  have h2 : (insert a (S \ {u})).ncard = (S \ {u}).ncard + 1 :=
    Set.ncard_insert_of_notMem ha_diff (hfin.subset Set.sdiff_subset)
  rw [← ((hfin.subset Set.sdiff_subset).insert a).cast_ncard_eq, h2, h1, hnc]; rfl

private lemma encard_three_of_val_injOn {α : Type*} {P : α → Prop} (s : Set {x : α // P x})
    {t : Set α} (ht : t.encard = 3) (heq : Subtype.val '' s = t) : s.encard = 3 := by
  rw [← heq, Subtype.val_injective.encard_image] at ht; exact ht

private lemma neighbor_replace_encard {G : SimpleGraph V} (hG : IsCubic G) {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} (x : {x : V // P x}) {a b : V} (ha : ¬ P a) (hb : P b)
    (ha_in : a ∈ G.neighborSet x.1) (hb_out : b ∉ G.neighborSet x.1)
    (hH_iff : ∀ y : {x : V // P x}, H.Adj x y ↔ G.Adj x.1 y.1 ∨ y.1 = b)
    (hG_keep : ∀ y : V, G.Adj x.1 y → y ≠ a → P y) :
    (H.neighborSet x).encard = 3 := by
  refine encard_three_of_val_injOn (H.neighborSet x)
    (encard_three_of_insert_sdiff_singleton (hG x.1) ha_in hb_out) ?_
  ext y; simp only [Set.mem_image, mem_neighborSet, hH_iff, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, Subtype.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hzP, hg | hzb, rfl⟩
    · exact Or.inr ⟨hg, fun hza ↦ ha (hza ▸ hzP)⟩
    · exact Or.inl hzb
  · rintro (hyb | ⟨hg, hne⟩)
    · exact ⟨b, hb, Or.inr rfl, hyb.symm⟩
    · exact ⟨y, hG_keep y hg hne, Or.inl hg, rfl⟩

private lemma neighbor_keep_encard {G : SimpleGraph V} (hG : IsCubic G) {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} (x : {x : V // P x})
    (hH_iff : ∀ y : {x : V // P x}, H.Adj x y ↔ G.Adj x.1 y.1)
    (hG_keep : ∀ y : V, G.Adj x.1 y → P y) :
    (H.neighborSet x).encard = 3 := by
  refine encard_three_of_val_injOn (H.neighborSet x) (hG x.1) ?_
  ext y; simp only [Set.mem_image, mem_neighborSet, hH_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, hg, rfl⟩ ↦ hg, fun hg ↦ ⟨y, hG_keep y hg, hg, rfl⟩⟩

private lemma cut_ncard_sdiff_insert [Finite V] {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} (newEdges : Set (Sym2 {x : V // P x}))
    (hadj_sub : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    (hnew_sub : newEdges ⊆ H.edgeSet)
    (hnew_notG : ∀ e ∈ newEdges, Sym2.map Subtype.val e ∉ G.edgeSet)
    (hadj_or : ∀ x y : {x : V // P x}, H.Adj x y → G.Adj x.1 y.1 ∨ s(x, y) ∈ newEdges)
    {T : Set {x : V // P x}} {S : Set V} (hTS : ∀ x : {x : V // P x}, x.1 ∈ S ↔ x ∈ T) :
    (edgeCut H T).ncard =
        {e ∈ edgeCut G S | ∀ p ∈ e, P p}.ncard + {e ∈ newEdges | e.Crosses T}.ncard ∧
      (edgeCut G S).ncard =
        {e ∈ edgeCut G S | ∀ p ∈ e, P p}.ncard +
          {e ∈ edgeCut G S | ∃ p ∈ e, ¬ P p}.ncard := by
  let oldH := {e ∈ edgeCut H T | e ∉ newEdges}
  let newH := {e ∈ newEdges | e.Crosses T}
  let oldG := {e ∈ edgeCut G S | ∀ p ∈ e, P p}
  let bridgeG := {e ∈ edgeCut G S | ∃ p ∈ e, ¬ P p}
  have hH_union : edgeCut H T = oldH ∪ newH := by
    ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, mem_edgeCut_iff, oldH, newH]
    exact ⟨fun ⟨he, hcr⟩ ↦ by by_cases hn : e ∈ newEdges <;> tauto,
      fun h ↦ h.elim (fun ⟨⟨he, hcr⟩, _⟩ ↦ ⟨he, hcr⟩) fun ⟨hn, hcr⟩ ↦ ⟨hnew_sub hn, hcr⟩⟩
  have hH_disj : Disjoint oldH newH := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  have hG_union : edgeCut G S = oldG ∪ bridgeG := by
    ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, mem_edgeCut_iff, oldG, bridgeG]
    refine ⟨fun ⟨he, hcr⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
    by_cases hd : ∃ p ∈ e, ¬ P p
    · exact Or.inr ⟨⟨he, hcr⟩, hd⟩
    · push Not at hd; exact Or.inl ⟨⟨he, hcr⟩, hd⟩
  have hG_disj : Disjoint oldG bridgeG :=
    Set.disjoint_left.mpr fun _ h1 ⟨_, p, hp, hpP⟩ ↦ hpP (h1.2 p hp)
  have himg : Sym2.map Subtype.val '' oldH = oldG := by
    ext e; induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Set.mem_image, oldH, oldG, Set.mem_ofPred_eq, mem_edgeCut_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨f, ⟨⟨hfE, hfcr⟩, hfnot⟩, hfe⟩
        induction f using Sym2.inductionOn with
        | _ x y =>
          have hadj : G.Adj x.1 y.1 := (hadj_or x y hfE).resolve_right fun hm ↦ hfnot hm
          have hxy : s(x.1, y.1) = s(a, b) := hfe
          have hcr' : s(x.1, y.1).Crosses S := by
            rw [Sym2.crosses_mk_iff, hTS x, hTS y]; exact Sym2.crosses_mk_iff.mp hfcr
          rw [hxy] at hcr'
          refine ⟨⟨hxy ▸ hadj, hcr'⟩, fun p hp ↦ ?_⟩
          rw [← hxy, Sym2.mem_iff] at hp; rcases hp with rfl | rfl <;> exact Subtype.prop _
      · rintro ⟨⟨habE, habcr⟩, hnotD⟩
        have ha : P a := hnotD a (Sym2.mem_mk_left a b)
        have hb : P b := hnotD b (Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨⟨hadj_sub ⟨a, ha⟩ ⟨b, hb⟩ habE, ?_⟩, ?_⟩, rfl⟩
        · rw [Sym2.crosses_mk_iff, ← hTS ⟨a, ha⟩, ← hTS ⟨b, hb⟩]
          exact Sym2.crosses_mk_iff.mp habcr
        · intro hm; exact hnew_notG _ hm habE
  have hfinH : Finite {x : V // P x} := Subtype.finite
  have hold_eq : oldH.ncard = oldG.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  refine ⟨?_, ?_⟩
  · rw [hH_union, Set.ncard_union_eq hH_disj (Set.toFinite _) (Set.toFinite _), hold_eq]
  · calc (edgeCut G S).ncard
      _ = (oldG ∪ bridgeG).ncard := by rw [hG_union]
      _ = oldG.ncard + bridgeG.ncard := Set.ncard_union_eq hG_disj (Set.toFinite _) (Set.toFinite _)

private lemma ncard_sep_crosses_finset {α : Type*} (F : Finset (Sym2 α)) (S : Set α) :
    {e ∈ (F : Set (Sym2 α)) | e.Crosses S}.ncard =
      ∑ e ∈ F, @ite ℕ (e.Crosses S) (Classical.propDecidable _) 1 0 := by
  classical
  have hset : {e ∈ (F : Set (Sym2 α)) | e.Crosses S} =
      ((F.filter fun e ↦ e.Crosses S : Finset (Sym2 α)) : Set (Sym2 α)) := by ext e; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]

private lemma ncard_inter_finset_eq_sum {α : Type*} (T : Set α) (F : Finset α) :
    (T ∩ (F : Set α)).ncard = ∑ x ∈ F, @ite ℕ (x ∈ T) (Classical.propDecidable _) 1 0 := by
  classical
  have hset : T ∩ (F : Set α) = ((F.filter fun x ↦ x ∈ T : Finset α) : Set α) := by
    ext x; simp [and_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]

private lemma isPerfectMatchingSet_surgery {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} {M' : Set (Sym2 {x : V // P x})}
    (hM' : IsPerfectMatchingSet H M') (B : Set V) (hPB : ∀ x, ¬ P x → x ∈ B)
    (R : Set (Sym2 {x : V // P x})) (hRM' : R ⊆ M')
    (hR_cover : ∀ x : {x : V // P x}, x.1 ∈ B ↔ ∃ y : {x : V // P x}, s(x, y) ∈ R)
    (hM'_G : ∀ f ∈ M' \ R, Sym2.map Subtype.val f ∈ G.edgeSet)
    (A : Set (Sym2 V)) (hA_G : A ⊆ G.edgeSet)
    (hA_dom : ∀ e ∈ A, ∀ z ∈ e, z ∈ B)
    (hA_pm : ∀ z ∈ B, ∃! w : V, s(z, w) ∈ A) :
    IsPerfectMatchingSet G ((Sym2.map Subtype.val '' (M' \ R)) ∪ A) := by
  refine ⟨fun e he ↦ he.elim (fun ⟨f, hf, hfe⟩ ↦ hfe ▸ hM'_G f hf) (fun ha ↦ hA_G ha), fun z ↦ ?_⟩
  by_cases hzB : z ∈ B
  · obtain ⟨w, hwA, hw_uniq⟩ := hA_pm z hzB
    refine ⟨w, Or.inr hwA, fun w' hw' ↦ hw'.elim ?_ (hw_uniq w')⟩
    rintro ⟨f, ⟨hfM, hfnotR⟩, hfe⟩
    induction f using Sym2.inductionOn with
    | _ x y =>
      have hfe' : s(x.1, y.1) = s(z, w') := hfe
      have hmem : z ∈ s(x.1, y.1) := by rw [hfe']; exact Sym2.mem_mk_left z w'
      have hxin : ∃ u : {x : V // P x}, u.1 = z ∧ (u = x ∨ u = y) := by
        rcases Sym2.mem_iff.mp hmem with hzx | hzy
        · exact ⟨x, hzx.symm, Or.inl rfl⟩
        · exact ⟨y, hzy.symm, Or.inr rfl⟩
      obtain ⟨u, huz, huxy⟩ := hxin
      obtain ⟨v, hvR⟩ := (hR_cover u).mp (huz ▸ hzB)
      have huv_eq : s(u, v) = s(x, y) := by
        rcases huxy with rfl | rfl
        · rw [hM'.eq_of_mem_left (hRM' hvR) hfM]
        · rw [hM'.eq_of_mem_left (hRM' hvR) (Sym2.eq_swap ▸ hfM), Sym2.eq_swap]
      exact (hfnotR (huv_eq ▸ hvR)).elim
  · have hzP : P z := by_contra fun hn ↦ hzB (hPB z hn)
    let z₀ : {x : V // P x} := ⟨z, hzP⟩
    obtain ⟨w₀, hw₀M, hw₀_uniq⟩ := hM'.2 z₀
    have hnotR : s(z₀, w₀) ∉ R := fun hR ↦ hzB ((hR_cover z₀).mpr ⟨w₀, hR⟩)
    refine ⟨w₀.1, Or.inl ⟨s(z₀, w₀), ⟨hw₀M, hnotR⟩, rfl⟩, fun w' hw' ↦ hw'.elim ?_ ?_⟩
    · rintro ⟨f, ⟨hfM, _⟩, hfe⟩
      induction f using Sym2.inductionOn with
      | _ x y =>
        rcases Sym2.eq_iff.mp hfe with ⟨hxz, hyw⟩ | ⟨hxw, hyz⟩
        · have hx0 : x = z₀ := Subtype.ext hxz
          exact hyw ▸ congrArg Subtype.val (hw₀_uniq y (hx0 ▸ hfM))
        · have hy0 : y = z₀ := Subtype.ext hyz
          exact hxw ▸ congrArg Subtype.val
            (hw₀_uniq x (hy0 ▸ (by simpa [Sym2.eq_swap] using hfM : s(y, x) ∈ M')))
    · intro hwA; exact (hzB (hA_dom _ hwA z (Sym2.mem_mk_left z w'))).elim

private lemma mem_support_eq_start_or_incident {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (x : V) (hx : x ∈ p.support) : x = a ∨ ∃ e ∈ p.edges, x ∈ e := by
  induction p with
  | nil => left; simpa using hx
  | @cons a₁ b₁ _ _ r ih =>
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hx) with rfl | hxr
    · exact Or.inl rfl
    · rcases ih hxr with hxb | ⟨e, he, hxe⟩
      · exact Or.inr ⟨s(a₁, b₁), by simp, hxb ▸ Sym2.mem_mk_right a₁ b₁⟩
      · exact Or.inr ⟨e, by simp [he], hxe⟩

private lemma mem_verts_of_mem_support_walk {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) :
    v ∈ (cycleVerts (SimpleCycle.ofWalk c hc)) := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ _ q =>
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hv) with hvu | hq
    · exact ⟨s(u, w), by simp, hvu ▸ Sym2.mem_mk_left u w⟩
    · rcases mem_support_eq_start_or_incident q v hq with hvw | ⟨e, he, hve⟩
      · exact ⟨s(u, w), by simp, hvw ▸ Sym2.mem_mk_right u w⟩
      · exact ⟨e, by simp [he], hve⟩

private lemma isCycle_of_tail_nodup_three_le {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hnd : c.support.tail.Nodup) (h3 : 3 ≤ c.length) : c.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, h3⟩
  cases c with
  | nil => simp at h3
  | cons h q => simpa [Walk.isPath_def] using hnd

private lemma triangle_exists_three_vertices {G : SimpleGraph V} {T : SimpleCycle G}
    (hT : T.length = 3) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ e, e ∈ T.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a)) ∧
        cycleVerts T = {a, b, c} := by
  classical
  obtain ⟨a, w, hw, rfl⟩ := T.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hT
  match w with
  | .cons (v := b) hab (.cons (v := c) hbc (.cons hca .nil)) =>
    have he : ∀ e, e ∈ (SimpleCycle.ofWalk
        (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))) hw).edges ↔
        e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a) := fun e ↦ by
      simp [SimpleCycle.mem_edges_ofWalk_iff]
    have hv : (cycleVerts (SimpleCycle.ofWalk
        (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))) hw)) = {a, b, c} := by
      ext v; simp only [mem_cycleVerts_iff, he, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨e, h1, hve⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases h1 with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hve <;> tauto
      · rcases h with hv | hv | hv <;> rw [hv]
        · exact ⟨s(a, b), Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(a, b), Or.inl rfl, Sym2.mem_mk_right _ _⟩
        · exact ⟨s(b, c), Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
    exact ⟨a, b, c, hab, hbc, hca, hab.ne, hca.ne.symm, hbc.ne, he, hv⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil)
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp at hT

private lemma four_cycle_exists_four_vertices {G : SimpleGraph V} {C : SimpleCycle G}
    (hC : C.length = 4) :
    ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ e, e ∈ C.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a)) ∧
      (cycleVerts C) = {a, b, c, d} := by
  classical
  obtain ⟨a, w, hw, rfl⟩ := C.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hC
  match w with
  | .cons (v := b) hab (.cons (v := c) hbc (.cons (v := d) hcd (.cons hda .nil))) =>
    have hnd := hw.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    have he : ∀ e, e ∈ (SimpleCycle.ofWalk
        (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))) hw).edges ↔
        e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a) := fun e ↦ by
      simp [SimpleCycle.mem_edges_ofWalk_iff]
    have hv : (cycleVerts (SimpleCycle.ofWalk
        (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))) hw)) =
        {a, b, c, d} := by
      ext v; simp only [mem_cycleVerts_iff, he, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨e, h1, hve⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases h1 with rfl | rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hve <;> tauto
      · rcases h with hv | hv | hv | hv <;> rw [hv]
        · exact ⟨s(a, b), Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(a, b), Or.inl rfl, Sym2.mem_mk_right _ _⟩
        · exact ⟨s(b, c), Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
        · exact ⟨s(c, d), Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_mk_right _ _⟩
    exact ⟨a, b, c, d, hab, hbc, hcd, hda, hab.ne, Ne.symm hnd.2.1.2, hda.ne.symm, hbc.ne,
      hnd.1.2.1, hcd.ne, he, hv⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hC

private def liftWalkSubtype {G : SimpleGraph V} {P : V → Prop} {H : SimpleGraph {x : V // P x}}
    (hadj : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y) :
    ∀ {a b : V} (p : G.Walk a b) (ha : P a) (hb : P b), (∀ v ∈ p.support, P v) →
      H.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := m) h q, ha, hb, hp =>
    have hm : P m := hp m (by simp)
    Walk.cons (hadj ⟨_, ha⟩ ⟨m, hm⟩ h) (liftWalkSubtype hadj q hm hb fun v hv ↦ hp v (by simp [hv]))

private lemma support_liftWalkSubtype {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} (hadj : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    {a b : V} (p : G.Walk a b) (ha : P a) (hb : P b) (hp : ∀ v ∈ p.support, P v) :
    (liftWalkSubtype hadj p ha hb hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [liftWalkSubtype, ih]

private lemma edges_liftWalkSubtype {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} (hadj : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    {a b : V} (p : G.Walk a b) (ha : P a) (hb : P b) (hp : ∀ v ∈ p.support, P v) :
    (liftWalkSubtype hadj p ha hb hp).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [liftWalkSubtype, ih]

/-- Lift any cycle of `G` avoiding `{x | ¬ P x}` to a cycle of any graph `H` on `{x // P x}`
preserving `G`-edges. -/
theorem cycle_lift_subtype {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} (hadj : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    (C : SimpleCycle G) (hP : ∀ v ∈ cycleVerts C, P v) :
    ∃ C' : SimpleCycle H,
      (∀ f, f ∈ C'.edges ↔ ∃ e ∈ C.edges, Sym2.map Subtype.val f = e) ∧
      (∀ x, x ∈ cycleVerts C' ↔ x.1 ∈ cycleVerts C) := by
  classical
  obtain ⟨u, w, hw, rfl⟩ := C.exists_ofWalk_eq
  have hsupp : ∀ v ∈ w.support, P v := fun v hv ↦ hP v (mem_verts_of_mem_support_walk w hw hv)
  let hu : P u := hsupp u w.start_mem_support
  let w' := liftWalkSubtype hadj w hu hu hsupp
  have hlen : w'.length = w.length := by
    have := congrArg List.length (edges_liftWalkSubtype hadj w hu hu hsupp)
    simpa [Walk.length_edges] using this
  have hnd : w'.support.tail.Nodup := by
    have hmap := support_liftWalkSubtype hadj w hu hu hsupp
    have htail : w'.support.tail.map Subtype.val = w.support.tail := by
      cases hs : w'.support with
      | nil => exact (Walk.support_ne_nil w' hs).elim
      | cons _ t =>
        cases hs2 : w.support with
        | nil => exact (Walk.support_ne_nil w hs2).elim
        | cons _ t2 =>
          rw [hs, hs2, List.map_cons, List.cons.injEq] at hmap
          simpa [hs, hs2] using hmap.2
    exact List.Nodup.of_map Subtype.val (htail ▸ hw.support_nodup)
  have hw' : w'.IsCycle := isCycle_of_tail_nodup_three_le hnd (hlen ▸ hw.three_le_length)
  have hed := edges_liftWalkSubtype hadj w hu hu hsupp
  refine ⟨SimpleCycle.ofWalk w' hw', fun f ↦ ?_, fun x ↦ ?_⟩
  · simp only [SimpleCycle.mem_edges_ofWalk_iff]
    refine ⟨fun hf ↦ ⟨Sym2.map Subtype.val f, hed ▸ List.mem_map_of_mem hf, rfl⟩,
      fun ⟨e, he, hfe⟩ ↦ ?_⟩
    rw [← hed, List.mem_map] at he
    obtain ⟨g, hg, hge⟩ := he
    exact (Sym2.map.injective Subtype.val_injective (hfe.trans hge.symm)) ▸ hg
  · simp only [mem_cycleVerts_iff, SimpleCycle.mem_edges_ofWalk_iff]
    refine ⟨fun ⟨f, hf, hxf⟩ ↦ ⟨Sym2.map Subtype.val f, hed ▸ List.mem_map_of_mem hf, ?_⟩,
      fun ⟨e, he, hxe⟩ ↦ ?_⟩
    · induction f using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.mem_iff.mp hxf with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
    · rw [← hed, List.mem_map] at he
      obtain ⟨f, hf, rfl⟩ := he
      refine ⟨f, hf, ?_⟩
      induction f using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.mem_iff.mp hxe with hxa | hxb
        · exact Subtype.ext hxa ▸ Sym2.mem_mk_left _ _
        · exact Subtype.ext hxb ▸ Sym2.mem_mk_right _ _

end SharedHelpers

/-! ### 2. The $(\alpha\beta:\gamma\delta)_{uv}$-Reduction -/

section EdgeReduce

variable {V : Type*}

/-- The $(\alpha\beta:\gamma\delta)_{uv}$-reduction of `G`: delete `u` and `v` and add edges
`αβ` and `γδ`. -/
def edgeReduce (G : SimpleGraph V) (u v α β γ δ : V) :
    SimpleGraph {x : V // x ≠ u ∧ x ≠ v} where
  Adj x y := G.Adj x.1 y.1 ∨ x.1 ≠ y.1 ∧
    ((x.1 = α ∧ y.1 = β) ∨ (x.1 = β ∧ y.1 = α) ∨
     (x.1 = γ ∧ y.1 = δ) ∨ (x.1 = δ ∧ y.1 = γ))
  symm := ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm)
    fun ⟨hne, h⟩ ↦ Or.inr ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun x h ↦ h.elim (fun ha ↦ G.loopless.irrefl x.1 ha) fun ⟨hne, _⟩ ↦ hne rfl⟩

lemma edgeReduce_def (G : SimpleGraph V) (u v α β γ δ : V)
    (x y : {x : V // x ≠ u ∧ x ≠ v}) :
    (edgeReduce G u v α β γ δ).Adj x y =
      (G.Adj x.1 y.1 ∨ x.1 ≠ y.1 ∧
        ((x.1 = α ∧ y.1 = β) ∨ (x.1 = β ∧ y.1 = α) ∨
         (x.1 = γ ∧ y.1 = δ) ∨ (x.1 = δ ∧ y.1 = γ))) := rfl

@[simp, grind =]
lemma edgeReduce_adj (G : SimpleGraph V) (u v α β γ δ : V)
    (x y : {x : V // x ≠ u ∧ x ≠ v}) :
    (edgeReduce G u v α β γ δ).Adj x y ↔
      G.Adj x.1 y.1 ∨ x.1 ≠ y.1 ∧
        ((x.1 = α ∧ y.1 = β) ∨ (x.1 = β ∧ y.1 = α) ∨
         (x.1 = γ ∧ y.1 = δ) ∨ (x.1 = δ ∧ y.1 = γ)) := Iff.rfl

lemma edgeReduce_swap_eq (G : SimpleGraph V) (u v α β γ δ : V) :
    edgeReduce G u v α β γ δ = edgeReduce G u v γ δ α β := by
  ext x y; simp only [edgeReduce_adj]; tauto

/-- Deleting two distinct vertices `u` and `v` decreases the vertex count by exactly 2. -/
theorem edgeReduce_card [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {x : V // x ≠ u ∧ x ≠ v} + 2 = Fintype.card V := by
  classical
  let S : Set V := {x : V | x ≠ u ∧ x ≠ v}
  have hSc : Sᶜ = ({u, v} : Set V) := by ext x; simp [S]; tauto
  have hsum : S.ncard + Sᶜ.ncard = Fintype.card V := by
    rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' Sᶜ, Set.toFinset_compl]
    exact Finset.card_add_card_compl S.toFinset
  have hcardS : Fintype.card {x : V // x ≠ u ∧ x ≠ v} = S.ncard := Set.fintypeCard_eq_ncard S
  rw [← hcardS, hSc, Set.ncard_pair huv] at hsum; exact hsum

/-- Under the cyclically 5-edge-connected neighborhood hypotheses on `uv`,
`(edgeReduce G) u v α β γ δ` is cubic. -/
theorem edgeReduce_isCubic [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ}) :
    IsCubic (edgeReduce G u v α β γ δ) := by
  obtain ⟨⟨_, huα, huβ, huγ, huδ, hvα, hvβ, hvγ, hvδ, hαβ, hαγ, hαδ, hβγ, hβδ, hγδ⟩,
    ⟨hna_αβ, _, _, _, _, hna_γδ⟩⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huγ_adj : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvβ_adj : G.Adj v β := by rw [← mem_neighborSet, hNv]; simp
  have hvδ_adj : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  have hu_mem : ∀ {p : V}, G.Adj p u → p = v ∨ p = α ∨ p = γ := fun {p} hp ↦ by
    have hpN : p ∈ G.neighborSet u := hp.symm; rw [hNu] at hpN; simpa using hpN
  have hv_mem : ∀ {p : V}, G.Adj p v → p = u ∨ p = β ∨ p = δ := fun {p} hp ↦ by
    have hpN : p ∈ G.neighborSet v := hp.symm; rw [hNv] at hpN; simpa using hpN
  intro x
  by_cases hxα : x.1 = α
  · refine neighbor_replace_encard hG x (a := u) (b := β) (by simp) ⟨huβ.symm, hvβ.symm⟩
      (hxα ▸ huα_adj.symm) (by rw [mem_neighborSet, hxα]; exact hna_αβ)
      (fun y ↦ ?_) (fun y hy hyu ↦ ⟨hyu, fun hyv ↦ by
        rcases hv_mem (hxα ▸ hyv ▸ hy) with h1 | h1 | h1
        · exact huα h1.symm
        · exact hαβ h1
        · exact hαδ h1⟩)
    simp only [edgeReduce_adj, hxα]
    refine ⟨fun h ↦ h.elim Or.inl (fun ⟨_, h⟩ ↦ Or.inr ?_),
      fun h ↦ h.elim Or.inl (fun hyβ ↦ Or.inr ⟨hyβ ▸ hαβ, Or.inl ⟨trivial, hyβ⟩⟩)⟩
    rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · rfl
    · exact (hαβ h1).elim
    · exact (hαγ h1).elim
    · exact (hαδ h1).elim
  · by_cases hxβ : x.1 = β
    · refine neighbor_replace_encard hG x (a := v) (b := α) (by simp) ⟨huα.symm, hvα.symm⟩
        (hxβ ▸ hvβ_adj.symm) (by rw [mem_neighborSet, hxβ]; exact fun h ↦ hna_αβ h.symm)
        (fun y ↦ ?_) (fun y hy hyv ↦ ⟨fun hyu ↦ by
          rcases hu_mem (hxβ ▸ hyu ▸ hy) with h1 | h1 | h1
          · exact hvβ h1.symm
          · exact hαβ h1.symm
          · exact hβγ h1, hyv⟩)
      simp only [edgeReduce_adj, hxβ]
      refine ⟨fun h ↦ h.elim Or.inl (fun ⟨_, h⟩ ↦ Or.inr ?_),
        fun h ↦ h.elim Or.inl (fun hyα ↦ Or.inr ⟨hyα ▸ hαβ.symm, Or.inr (Or.inl ⟨trivial, hyα⟩)⟩)⟩
      rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hαβ h1.symm).elim
      · rfl
      · exact (hβγ h1).elim
      · exact (hβδ h1).elim
    · by_cases hxγ : x.1 = γ
      · refine neighbor_replace_encard hG x (a := u) (b := δ) (by simp) ⟨huδ.symm, hvδ.symm⟩
          (hxγ ▸ huγ_adj.symm) (by rw [mem_neighborSet, hxγ]; exact hna_γδ)
          (fun y ↦ ?_) (fun y hy hyu ↦ ⟨hyu, fun hyv ↦ by
            rcases hv_mem (hxγ ▸ hyv ▸ hy) with h1 | h1 | h1
            · exact huγ h1.symm
            · exact hβγ h1.symm
            · exact hγδ h1⟩)
        simp only [edgeReduce_adj, hxγ]
        refine ⟨fun h ↦ h.elim Or.inl (fun ⟨_, h⟩ ↦ Or.inr ?_), fun h ↦
          h.elim Or.inl (fun hyδ ↦ Or.inr ⟨hyδ ▸ hγδ, Or.inr (Or.inr (Or.inl ⟨trivial, hyδ⟩))⟩)⟩
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact (hαγ h1.symm).elim
        · exact (hβγ h1.symm).elim
        · rfl
        · exact (hγδ h1).elim
      · by_cases hxδ : x.1 = δ
        · refine neighbor_replace_encard hG x (a := v) (b := γ) (by simp) ⟨huγ.symm, hvγ.symm⟩
            (hxδ ▸ hvδ_adj.symm) (by rw [mem_neighborSet, hxδ]; exact fun h ↦ hna_γδ h.symm)
            (fun y ↦ ?_) (fun y hy hyv ↦ ⟨fun hyu ↦ by
              rcases hu_mem (hxδ ▸ hyu ▸ hy) with h1 | h1 | h1
              · exact hvδ h1.symm
              · exact hαδ h1.symm
              · exact hγδ h1.symm, hyv⟩)
          simp only [edgeReduce_adj, hxδ]
          refine ⟨fun h ↦ h.elim Or.inl (fun ⟨_, h⟩ ↦ Or.inr ?_), fun h ↦
            h.elim Or.inl (fun hyγ ↦
              Or.inr ⟨hyγ ▸ hγδ.symm, Or.inr (Or.inr (Or.inr ⟨trivial, hyγ⟩))⟩)⟩
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact (hαδ h1.symm).elim
          · exact (hβδ h1.symm).elim
          · exact (hγδ h1.symm).elim
          · rfl
        · refine neighbor_keep_encard hG x (fun y ↦ ?_) (fun y hy ↦ ?_)
          · simp only [edgeReduce_adj]
            refine ⟨fun h ↦ h.elim id (fun ⟨_, h⟩ ↦ ?_), Or.inl⟩
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hxα h1).elim
            · exact (hxβ h1).elim
            · exact (hxγ h1).elim
            · exact (hxδ h1).elim
          · refine ⟨fun hyu ↦ ?_, fun hyv ↦ ?_⟩
            · subst hyu; rcases hu_mem hy with h1 | h1 | h1
              · exact x.2.2 h1
              · exact hxα h1
              · exact hxγ h1
            · subst hyv; rcases hv_mem hy with h1 | h1 | h1
              · exact x.2.1 h1
              · exact hxβ h1
              · exact hxδ h1

end EdgeReduce

end Papers.arxiv_2309_06944
