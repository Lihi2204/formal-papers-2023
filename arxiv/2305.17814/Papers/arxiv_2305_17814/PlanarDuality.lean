module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Papers.arxiv_2305_17814.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Papers.arxiv_2305_17814.PreviousResults

/-!
# Planar Duality, Triangulations, and Cubic Bipartite $i$-Graphs (Section 7.2)

This module formalizes the positive results of Section 7.2 (Maximal Planar Graphs) of the paper:

- `thm_c_ref_cub3con`: a finite nonempty cubic graph is $3$-vertex-connected iff it is
  $3$-edge-connected.
- `exists_closed_isEulerian_iff_forall_even_degree`: a finite nonempty connected graph admits a
  closed Eulerian trail iff every vertex has even degree.
- `thm_c_ref_3col` / `thm_c_ref_3col_eulerian`: a polyhedral map's primal graph is bipartite iff
  its dual graph is Eulerian (every face has even size / every dual vertex has even degree).
- `thm_c_ref_maxPlan` / `thm_c_ref_maxPlan_eulerian`: a triangulated polyhedral map has chromatic
  number $3$ iff it is Eulerian (every vertex has even degree), together with the $K_3$ base case
  `thm_c_ref_maxPlan_K3`.
- `thm_c_3con_isIGraph`: every cubic $3$-connected bipartite planar graph is an $i$-graph.
- `thm_c_3con_isAlphaGraph_repaired`: sharp repair of the $\alpha$-graph half — when the dual
  triangulation has no separating (non-facial) triangles, the primal graph is isomorphic to
  $\mathscr{A}((G^*)^c)$ and hence is both an $\alpha$-graph and an $i$-graph.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2305_17814

open SimpleGraph Equiv Equiv.Perm

public section

/-! ## Cubic 3-Connectivity -/

private lemma exists_cross_edge_of_walk {V : Type*} {G : SimpleGraph V} {X : Finset V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ X) (hv : v ∉ X) :
    ∃ x y : V, x ∈ X ∧ y ∉ X ∧ G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ X
    · exact ih hb hv
    · exact ⟨a, b, hu, hb, hab⟩

/-- A finite nonempty cubic graph is $3$-vertex-connected if and only if it is
$3$-edge-connected. -/
theorem thm_c_ref_cub3con {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (hcub : G.IsRegularOfDegree 3) :
    G.IsVertexConnected 3 ↔ G.IsEdgeConnected 3 := by
  classical
  refine ⟨SimpleGraph.IsVertexConnected.isEdgeConnected, fun hedge ↦ ?_⟩
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hcard : 4 ≤ Fintype.card V := by
      have h1 := Finset.card_le_card (Finset.subset_univ (insert v₀ (G.neighborFinset v₀)))
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
        G.card_neighborFinset_eq_degree, hcub v₀] at h1
      simpa using h1
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  · intro S hS
    by_contra hnot
    have hSfin_lt : S.toFinset.card < 3 := by
      have h1 : (S.toFinset.card : ℕ∞) = S.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      rw [← h1] at hS
      exact_mod_cast hS
    rw [SimpleGraph.Preconnected] at hnot
    push Not at hnot
    obtain ⟨a₀, b₀, hnab⟩ := hnot
    let Sfin : Finset V := S.toFinset
    let A : Finset V := Finset.univ.filter fun v ↦
      ∃ hv : v ∈ Sᶜ, (G.induce Sᶜ).Reachable a₀ ⟨v, hv⟩
    let B : Finset V := (Finset.univ \ Sfin) \ A
    have ha₀A : a₀.1 ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a₀.2, SimpleGraph.Reachable.refl a₀⟩
    have hb₀B : b₀.1 ∈ B := by
      simp only [B, A, Sfin, Finset.mem_sdiff, Finset.mem_univ, Set.mem_toFinset, true_and,
        Finset.mem_filter]
      exact ⟨b₀.2, fun ⟨_, hr⟩ ↦ hnab hr⟩
    have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb hadj
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [B, A, Sfin, Finset.mem_sdiff, Finset.mem_univ, Set.mem_toFinset, true_and,
        Finset.mem_filter] at hb
      obtain ⟨haS, hra⟩ := ha
      have hadj' : (G.induce Sᶜ).Adj ⟨a, haS⟩ ⟨b, hb.1⟩ := hadj
      exact hb.2 ⟨hb.1, hra.trans hadj'.reachable⟩
    let SA : Finset V := Sfin.filter fun v ↦ 2 ≤ (G.neighborFinset v ∩ A).card
    let SB : Finset V := Sfin \ SA
    let X : Finset V := A ∪ SA
    let Y : Finset V := B ∪ SB
    have hdisj_AS : Disjoint A Sfin := by
      rw [Finset.disjoint_left]
      intro v hvA hvS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
      exact hvA.1 (Set.mem_toFinset.mp hvS)
    have hdisj_XY : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro v hvX hvY
      simp only [X, Y, B, SA, SB, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and] at hvX hvY
      rcases hvX with hvA | ⟨hvS, h2⟩
      · rcases hvY with ⟨_, hnotA⟩ | ⟨hvS, _⟩
        · exact hnotA hvA
        · exact Finset.disjoint_left.mp hdisj_AS hvA hvS
      · rcases hvY with ⟨hnotS, _⟩ | ⟨_, hnot⟩
        · exact hnotS hvS
        · exact hnot ⟨hvS, h2⟩
    have hnotX_mem_Y : ∀ v : V, v ∉ X → v ∈ Y := by
      intro v hvX
      simp only [X, Finset.mem_union, not_or] at hvX
      by_cases hvS : v ∈ Sfin
      · exact Finset.mem_union_right B (Finset.mem_sdiff.mpr ⟨hvS, hvX.2⟩)
      · exact Finset.mem_union_left SB
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩, hvX.1⟩)
    let Ecross : Finset (V × V) := (X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2
    let F : Finset (Sym2 V) := Ecross.image fun p ↦ s(p.1, p.2)
    have hEsub : Ecross ⊆
        (SA.biUnion fun u ↦ (G.neighborFinset u ∩ Y).image fun y ↦ (u, y)) ∪
        (SB.biUnion fun v ↦ (G.neighborFinset v ∩ A).image fun a ↦ (a, v)) := by
      intro ⟨x, y⟩ hp
      simp only [Ecross, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hxX, hyY⟩, hxy⟩
      simp only [X, Finset.mem_union] at hxX
      rcases hxX with hxA | hxSA
      · have hySB : y ∈ SB := by
          simp only [Y, Finset.mem_union] at hyY
          rcases hyY with hyB | hySB
          · exact (hnoAB x hxA y hyB hxy).elim
          · exact hySB
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hySB,
          Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxA⟩, rfl⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hxSA,
          Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset x y).mpr hxy, hyY⟩, rfl⟩⟩)
    have hSA_bound : ∀ u ∈ SA, ((G.neighborFinset u ∩ Y).image fun y ↦ (u, y)).card ≤ 1 := by
      intro u hu
      have hle : ((G.neighborFinset u ∩ Y).image fun y ↦ (u, y)).card ≤
          (G.neighborFinset u ∩ Y).card := Finset.card_image_le
      have hdisj_AY : Disjoint (G.neighborFinset u ∩ A) (G.neighborFinset u ∩ Y) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact Finset.disjoint_left.mp hdisj_XY
          (Finset.mem_union_left SA (Finset.mem_inter.mp hw1).2) (Finset.mem_inter.mp hw2).2
      have hsum : (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ Y).card ≤ 3 := by
        rw [← Finset.card_union_of_disjoint hdisj_AY]
        calc ((G.neighborFinset u ∩ A) ∪ (G.neighborFinset u ∩ Y)).card
            ≤ (G.neighborFinset u).card := Finset.card_le_card
              (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          _ = 3 := by rw [G.card_neighborFinset_eq_degree, hcub u]
      have h2 : 2 ≤ (G.neighborFinset u ∩ A).card := (Finset.mem_filter.mp hu).2
      omega
    have hSB_bound : ∀ v ∈ SB, ((G.neighborFinset v ∩ A).image fun a ↦ (a, v)).card ≤ 1 := by
      intro v hv
      have hle : ((G.neighborFinset v ∩ A).image fun a ↦ (a, v)).card ≤
          (G.neighborFinset v ∩ A).card := Finset.card_image_le
      have hlt2 : ¬ 2 ≤ (G.neighborFinset v ∩ A).card := fun h2 ↦
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h2⟩)
      omega
    have hFcard : F.card < 3 := by
      calc F.card ≤ Ecross.card := Finset.card_image_le
        _ ≤ ((SA.biUnion fun u ↦ (G.neighborFinset u ∩ Y).image fun y ↦ (u, y)) ∪
              (SB.biUnion fun v ↦ (G.neighborFinset v ∩ A).image fun a ↦ (a, v))).card :=
            Finset.card_le_card hEsub
        _ ≤ (SA.biUnion fun u ↦ (G.neighborFinset u ∩ Y).image fun y ↦ (u, y)).card +
            (SB.biUnion fun v ↦ (G.neighborFinset v ∩ A).image fun a ↦ (a, v)).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ u ∈ SA, ((G.neighborFinset u ∩ Y).image fun y ↦ (u, y)).card) +
            (∑ v ∈ SB, ((G.neighborFinset v ∩ A).image fun a ↦ (a, v)).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ _u ∈ SA, 1) + (∑ _v ∈ SB, 1) :=
            Nat.add_le_add (Finset.sum_le_sum hSA_bound) (Finset.sum_le_sum hSB_bound)
        _ = SA.card + SB.card := by simp
        _ = Sfin.card := by
            rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        _ < 3 := hSfin_lt
    have hFencard : (F : Set (Sym2 V)).encard < 3 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hFcard
    obtain ⟨p⟩ := (SimpleGraph.isEdgeConnected_iff.mp hedge) hFencard a₀.1 b₀.1
    have ha₀X : a₀.1 ∈ X := Finset.mem_union_left SA ha₀A
    have hb₀X : b₀.1 ∉ X := fun h ↦
      Finset.disjoint_left.mp hdisj_XY h (Finset.mem_union_left SB hb₀B)
    obtain ⟨x, y, hxX, hyX, hadj⟩ := exists_cross_edge_of_walk p ha₀X hb₀X
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hnotX_mem_Y y hyX⟩, hadj.1⟩, rfl⟩))

/-! ## Eulerian Closed Trails on Finite Connected Graphs -/

private lemma trail_length_le_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    p.length ≤ G.edgeFinset.card := by
  classical
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hlen : p.length = p.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]
  rw [hlen]
  exact Finset.card_le_card hsub

private lemma degree_eq_deleteEdges_degree_add_countP {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    (w : V) [DecidableRel (G.deleteEdges p.edgeSet).Adj] :
    G.degree w = (G.deleteEdges p.edgeSet).degree w + p.edges.countP (fun e ↦ decide (w ∈ e)) := by
  classical
  let A : Finset V := (G.deleteEdges p.edgeSet).neighborFinset w
  let B : Finset V := G.neighborFinset w \ A
  have hAB : G.neighborFinset w = A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
      SimpleGraph.deleteEdges_adj]
    tauto
  have hBcard : B.card = p.edges.countP (fun e ↦ decide (w ∈ e)) := by
    have hcount : p.edges.countP (fun e ↦ decide (w ∈ e)) =
        (p.edges.toFinset.filter (fun e ↦ w ∈ e)).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _)]
      congr 1; ext e; simp
    rw [hcount]
    refine Finset.card_bij (fun x _ ↦ s(w, x)) ?_ ?_ ?_
    · intro x hx
      simp only [B, A, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
        SimpleGraph.deleteEdges_adj, not_and, not_not] at hx
      simp only [Finset.mem_filter, List.mem_toFinset, Sym2.mem_iff, true_or, and_true]
      exact SimpleGraph.Walk.mem_edgeSet.mp (hx.2 hx.1)
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [B, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx₁ hx₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact (hx₂.1.ne h1).elim
    · intro e he
      simp only [Finset.mem_filter, List.mem_toFinset] at he
      obtain ⟨he_mem, hw_mem⟩ := he
      have hedge : e ∈ G.edgeSet := p.edges_subset_edgeSet he_mem
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hw_mem
        rcases hw_mem with rfl | rfl
        · refine ⟨b, ?_, rfl⟩
          simp only [B, A, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
            SimpleGraph.deleteEdges_adj]
          exact ⟨hedge, fun h ↦ h.2 (SimpleGraph.Walk.mem_edgeSet.mpr he_mem)⟩
        · refine ⟨a, ?_, Sym2.eq_swap⟩
          simp only [B, A, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
            SimpleGraph.deleteEdges_adj]
          exact ⟨hedge.symm, fun h ↦ h.2 (SimpleGraph.Walk.mem_edgeSet.mpr
            (by simpa [Sym2.eq_swap] using he_mem))⟩
  rw [← G.card_neighborFinset_eq_degree, ← (G.deleteEdges p.edgeSet).card_neighborFinset_eq_degree,
    hAB, Finset.card_union_of_disjoint Finset.disjoint_sdiff, hBcard]

private lemma exists_nontrivial_closed_trail_of_even_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heven : ∀ v : V, Even (G.degree v))
    {w : V} (hdeg : 0 < G.degree w) :
    ∃ q : G.Walk w w, q.IsTrail ∧ 0 < q.length := by
  let Ecard := G.edgeFinset.card
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (z : V) (q : G.Walk w z), q.IsTrail ∧ q.length = n
  have hP0 : P 0 := ⟨w, Walk.nil, Walk.IsTrail.nil, rfl⟩
  let m := Nat.findGreatest P Ecard
  obtain ⟨z, q, hq, hqm⟩ := Nat.findGreatest_spec (Nat.zero_le Ecard) hP0
  have hmax : ∀ (z' : V) (q' : G.Walk w z'), q'.IsTrail → q'.length ≤ m := fun z' q' hq' ↦
    Nat.le_findGreatest (trail_length_le_card_edgeFinset hq') ⟨z', q', hq', rfl⟩
  have hpos : 0 < m := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree w ▸ hdeg)
    have hadj : G.Adj w v := (G.mem_neighborFinset w v).mp hv
    have hq1 : (Walk.cons hadj Walk.nil).IsTrail := by rw [SimpleGraph.Walk.isTrail_def]; simp
    have hle := hmax v (Walk.cons hadj Walk.nil) hq1
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    omega
  have hzw : z = w := by
    by_contra hne
    have hodd_count : ¬ Even (q.edges.countP (fun e ↦ decide (z ∈ e))) := by
      rw [hq.even_countP_edges_iff z]
      exact fun h ↦ (h (Ne.symm hne)).2 rfl
    have hdeg_eq := degree_eq_deleteEdges_degree_add_countP hq z
    have hrem_pos : 0 < (G.deleteEdges q.edgeSet).degree z := by
      by_contra h0
      have h0' : (G.deleteEdges q.edgeSet).degree z = 0 := by omega
      rw [h0', zero_add] at hdeg_eq
      exact hodd_count (hdeg_eq ▸ heven z)
    obtain ⟨z', hz'⟩ := Finset.card_pos.mp
      ((G.deleteEdges q.edgeSet).card_neighborFinset_eq_degree z ▸ hrem_pos)
    have hadj' : (G.deleteEdges q.edgeSet).Adj z z' :=
      ((G.deleteEdges q.edgeSet).mem_neighborFinset z z').mp hz'
    rw [SimpleGraph.deleteEdges_adj] at hadj'
    let q' : G.Walk w z' := q.concat hadj'.1
    have hq'_trail : q'.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
        List.nodup_append]
      refine ⟨hq.edges_nodup, List.nodup_singleton _, fun e he _ he' heq ↦ ?_⟩
      simp only [List.mem_singleton] at he'
      subst he' heq
      exact hadj'.2 (SimpleGraph.Walk.mem_edgeSet.mpr he)
    have hle : q'.length ≤ m := hmax z' q' hq'_trail
    rw [SimpleGraph.Walk.length_concat, hqm] at hle
    omega
  subst hzw
  exact ⟨q, hq, hqm.symm ▸ hpos⟩

/-- A finite nonempty connected simple graph admits a closed Eulerian trail if and only if every
vertex has even degree. -/
theorem exists_closed_isEulerian_iff_forall_even_degree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∃ u : V, ∃ p : G.Walk u u, p.IsEulerian) ↔ ∀ v : V, Even (G.degree v) := by
  let Ecard := G.edgeFinset.card
  classical
  constructor
  · rintro ⟨u, p, hp⟩ v
    exact (hp.even_degree_iff).mpr (fun h ↦ (h rfl).elim)
  · intro heven
    obtain ⟨u₀⟩ := ‹Nonempty V›
    let P : ℕ → Prop := fun n ↦ ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧ p.length = n
    have hP0 : P 0 := ⟨u₀, Walk.nil, Walk.IsTrail.nil, rfl⟩
    let m := Nat.findGreatest P Ecard
    obtain ⟨u, p, hp, hpm⟩ := Nat.findGreatest_spec (Nat.zero_le Ecard) hP0
    have hmax : ∀ (u' : V) (p' : G.Walk u' u'), p'.IsTrail → p'.length ≤ m := fun u' p' hp' ↦
      Nat.le_findGreatest (trail_length_le_card_edgeFinset hp') ⟨u', p', hp', rfl⟩
    refine ⟨u, p, hp.isEulerian_of_forall_mem fun e he ↦ ?_⟩
    by_contra henot
    let G' := G.deleteEdges p.edgeSet
    have heven' : ∀ v : V, Even (G'.degree v) := fun v ↦ by
      have h1 := degree_eq_deleteEdges_degree_add_countP hp v
      have h2 : Even (p.edges.countP (fun e ↦ decide (v ∈ e))) :=
        (hp.even_countP_edges_iff v).mpr (fun h ↦ (h rfl).elim)
      have h3 := heven v
      rw [h1] at h3
      exact (Nat.even_add.mp h3).mpr h2
    have hex_w : ∃ w ∈ p.support, 0 < G'.degree w := by
      induction e using Sym2.ind with
      | _ a b =>
        have habG' : G'.Adj a b :=
          SimpleGraph.deleteEdges_adj.mpr ⟨he, fun h ↦ henot (SimpleGraph.Walk.mem_edgeSet.mp h)⟩
        by_cases ha : a ∈ p.support
        · refine ⟨a, ha, ?_⟩
          rw [← G'.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨b, (G'.mem_neighborFinset a b).mpr habG'⟩
        · obtain ⟨r⟩ := hconn u a
          obtain ⟨x, y, hxS, hyS, hxy⟩ := exists_cross_edge_of_walk r
            (X := p.support.toFinset) (List.mem_toFinset.mpr p.start_mem_support)
            (fun h ↦ ha (List.mem_toFinset.mp h))
          have hnotp : s(x, y) ∉ p.edgeSet := fun hmem ↦ hyS (List.mem_toFinset.mpr
            (SimpleGraph.Walk.snd_mem_support_of_mem_edges p
              (SimpleGraph.Walk.mem_edgeSet.mp hmem)))
          refine ⟨x, List.mem_toFinset.mp hxS, ?_⟩
          rw [← G'.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (G'.mem_neighborFinset x y).mpr
            (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hnotp⟩)⟩
    obtain ⟨w, hw, hw_deg⟩ := hex_w
    obtain ⟨q, hq_trail, hq_pos⟩ := exists_nontrivial_closed_trail_of_even_degree heven' hw_deg
    let qG : G.Walk w w := q.mapLe (SimpleGraph.deleteEdges_le p.edgeSet)
    let p₁ := p.takeUntil w hw
    let p₂ := p.dropUntil w hw
    let p' : G.Walk u u := p₁.append (qG.append p₂)
    have hp_spec : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hw
    have hp_edges : p₁.edges ++ p₂.edges = p.edges := by
      rw [← SimpleGraph.Walk.edges_append, hp_spec]
    have hqG_edges : qG.edges = q.edges := by
      have haux : ∀ {a b : V} (r : G'.Walk a b),
          (r.mapLe (SimpleGraph.deleteEdges_le p.edgeSet)).edges = r.edges := fun r ↦ by
        induction r with
        | nil => rfl
        | cons _ _ ih => simp [SimpleGraph.Walk.mapLe, ih]
      exact haux q
    have hdisj_qp : ∀ e' ∈ qG.edges, e' ∉ p.edges := by
      intro e' he' hmem
      rw [hqG_edges] at he'
      have heG' : e' ∈ G'.edgeSet := q.edges_subset_edgeSet he'
      induction e' using Sym2.ind with
      | _ x y =>
        exact (SimpleGraph.deleteEdges_adj.mp heG').2 (SimpleGraph.Walk.mem_edgeSet.mpr hmem)
    have hp'_trail : p'.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def]
      simp only [p', SimpleGraph.Walk.edges_append]
      have hnodup_p : (p₁.edges ++ p₂.edges).Nodup := hp_edges.symm ▸ hp.edges_nodup
      rw [List.nodup_append] at hnodup_p
      have hnodup_q : qG.edges.Nodup := hqG_edges ▸ hq_trail.edges_nodup
      rw [List.nodup_append, List.nodup_append]
      refine ⟨hnodup_p.1, ⟨hnodup_q, hnodup_p.2.1, fun e₁ he₁ e₂ he₂ heq ↦
        hdisj_qp e₁ he₁ (hp_edges ▸ List.mem_append_right _ (heq ▸ he₂))⟩,
        fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
      rcases List.mem_append.mp he₂ with hq2 | hp2
      · exact hdisj_qp e₂ hq2 (hp_edges ▸ List.mem_append_left _ (heq ▸ he₁))
      · exact hnodup_p.2.2 e₁ he₁ e₂ hp2 heq
    have hp'_len : p'.length = p.length + q.length := by
      have h1 : p₁.length + p₂.length = p.length := by
        rw [← SimpleGraph.Walk.length_append, hp_spec]
      simp only [p', SimpleGraph.Walk.length_append, qG, SimpleGraph.Walk.length_mapLe]
      omega
    have hle : p'.length ≤ m := hmax u p' hp'_trail
    rw [hp'_len, hpm] at hle
    omega

/-! ## Polyhedral Map Degrees, Orbits, and Cohomology -/

/-- The graph degree of a vertex `v` in `M.graph` equals its combinatorial dart degree
`M.degree v`. -/
theorem polyhedralMap_graph_degree_eq_degree {D : Type} [Fintype D] (M : PolyhedralMap D)
    [Fintype M.Vert] [DecidableRel M.graph.Adj] (v : M.Vert) :
    M.graph.degree v = M.degree v := by
  classical
  rw [← M.graph.card_neighborFinset_eq_degree, M.degree_def]
  have hset : ({d : D | M.vertOf d = v} : Set D) =
      ((Finset.univ.filter fun d : D ↦ M.vertOf d = v : Finset D) : Set D) := by
    ext d; simp
  rw [hset, Set.ncard_coe_finset]
  symm
  refine Finset.card_bij (fun d _ ↦ M.vertOf (M.inv d)) ?_ ?_ ?_
  · intro d hd
    rw [SimpleGraph.mem_neighborFinset, ← (Finset.mem_filter.mp hd).2]
    exact M.graph_adj_of_dart d
  · intro d₁ hd₁ d₂ hd₂ heq
    exact M.no_parallel d₁ d₂
      (M.vertOf_eq_iff.mp ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm))
      (M.vertOf_eq_iff.mp heq)
  · intro w hw
    obtain ⟨_, d, hdv, hdw⟩ := M.graph_adj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdv⟩, hdw⟩

/-- The dual-graph degree of a face `f` in `M.dualGraph` equals its face size `M.faceSize f`. -/
theorem polyhedralMap_dualGraph_degree_eq_faceSize {D : Type} [Fintype D] (M : PolyhedralMap D)
    [Fintype M.Face] [DecidableRel M.dualGraph.Adj] (f : M.Face) :
    M.dualGraph.degree f = M.faceSize f := by
  let : Fintype M.dual.Vert := ‹Fintype M.Face›
  let : DecidableRel M.dual.graph.Adj := ‹DecidableRel M.dualGraph.Adj›
  exact polyhedralMap_graph_degree_eq_degree M.dual f

private lemma perm_minimalPeriod_eq_ncard_sameCycle {D : Type} [Finite D] (σ : Perm D) (d : D) :
    Function.minimalPeriod σ d = ({e : D | σ.SameCycle e d} : Set D).ncard := by
  classical
  have : Fintype D := Fintype.ofFinite D
  have hfin : (Finset.univ.filter fun e : D ↦ σ.SameCycle e d).card =
      ({e : D | σ.SameCycle e d} : Set D).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  rw [← hfin]
  have hper_mem : d ∈ Function.periodicPts σ := by
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    change σ^[orderOf σ] d = d
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hpos : 0 < Function.minimalPeriod σ d :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper_mem
  rw [← Fintype.card_fin (Function.minimalPeriod σ d)]
  refine Finset.card_bij (fun i _ ↦ (σ ^ i.1) d) ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (SimpleGraph.sameCycle_iff_exists_nat_pow.mpr ⟨i.1, rfl⟩).symm⟩
  · intro i _ j _ heq
    have h1 : σ^[i.1] d = σ^[j.1] d := by simpa [Equiv.Perm.coe_pow] using heq
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 h1)
  · intro e he
    obtain ⟨k, rfl⟩ := SimpleGraph.sameCycle_iff_exists_nat_pow.mp (Finset.mem_filter.mp he).2.symm
    refine ⟨⟨k % Function.minimalPeriod σ d, Nat.mod_lt k hpos⟩, Finset.mem_univ _, ?_⟩
    simp [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]

private lemma pow_faceSize_faceRot {D : Type} [Fintype D] (M : PolyhedralMap D) (d : D) :
    (M.faceRot ^ (M.faceSize (M.faceOf d))) d = d := by
  have hper : Function.minimalPeriod M.faceRot d = M.faceSize (M.faceOf d) := by
    rw [perm_minimalPeriod_eq_ncard_sameCycle, M.faceSize_def]
    congr 1; ext e; exact M.faceOf_eq_iff.symm
  rw [← hper, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

private lemma pow_degree_rot {D : Type} [Fintype D] (M : PolyhedralMap D) (d : D) :
    (M.rot ^ (M.degree (M.vertOf d))) d = d := by
  have hper : Function.minimalPeriod M.rot d = M.degree (M.vertOf d) := by
    rw [perm_minimalPeriod_eq_ncard_sameCycle, M.degree_def]
    congr 1; ext e; exact M.vertOf_eq_iff.symm
  rw [← hper, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

private lemma polyhedralMap_euler_nat {D : Type} [Fintype D] (M : PolyhedralMap D)
    [Fintype M.Vert] [Fintype M.Face] [DecidableRel M.graph.Adj] :
    Fintype.card M.Vert + Fintype.card M.Face = M.graph.edgeFinset.card + 2 := by
  classical
  have hV : TauCeti.orbitCount M.rot = Fintype.card M.Vert := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  have hF : TauCeti.orbitCount M.faceRot = Fintype.card M.Face := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  have h2E : 2 * M.graph.edgeFinset.card = Fintype.card D := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hsum : ∑ v : M.Vert, M.graph.degree v =
        ∑ v : M.Vert, (Finset.univ.filter fun d : D ↦ M.vertOf d = v).card := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [polyhedralMap_graph_degree_eq_degree, M.degree_def, ← Set.ncard_coe_finset]
      congr 1; ext d; simp
    rw [hsum, ← Finset.card_eq_sum_card_fiberwise (f := M.vertOf) (fun _ _ ↦ Finset.mem_univ _)]
    simp
  have h2inv : 2 * TauCeti.involutionEdgeCount M.inv = Fintype.card D := by
    rw [TauCeti.two_mul_involutionEdgeCount M.inv_involutive]
    exact Fintype.card_congr ⟨Subtype.val, fun d ↦ ⟨d, M.inv_ne_self d⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hE : TauCeti.involutionEdgeCount M.inv = M.graph.edgeFinset.card := by omega
  have heul := M.eulerChar_eq_two
  rw [TauCeti.dartEulerChar_def, ← M.faceRot_def, hV, hF, hE] at heul
  omega

private lemma polyhedralMap_adj_vertOf_faceRot {D : Type} [Fintype D] (M : PolyhedralMap D)
    (d : D) : M.graph.Adj (M.vertOf d) (M.vertOf (M.faceRot d)) := by
  have h : M.faceRot d = M.inv (M.rot d) := rfl
  rw [h, ← M.vertOf_rot d]
  exact M.graph_adj_of_dart (M.rot d)

private def walkFold {V α : Type*} [AddCommMonoid α] {G : SimpleGraph V}
    (f : ∀ {u v : V}, G.Adj u v → α) : ∀ {u v : V}, G.Walk u v → α
  | _, _, Walk.nil => 0
  | _, _, Walk.cons h p => f h + walkFold f p

private lemma walkFold_append {V α : Type*} [AddCommMonoid α] {G : SimpleGraph V}
    (f : ∀ {u v : V}, G.Adj u v → α) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkFold f (p.append q) = walkFold f p + walkFold f q := by
  induction p with
  | nil => simp [walkFold]
  | cons h p ih => simp [walkFold, ih, add_assoc]

/-- Unified cohomology / potential-function engine over an arbitrary field `K`: if an
antisymmetric nowhere-zero dart $1$-cochain `ω : D → K` has zero sum around every face of a
polyhedral map `M`, then `M.graph` admits a proper `K`-coloring. -/
private lemma polyhedralMap_exists_coloring_of_zero_face_sum {D : Type} [Fintype D]
    (M : PolyhedralMap D) [DecidableEq M.Face] {K : Type*} [Field K] (ω : D → K)
    (hanti : ∀ d : D, ω (M.inv d) = -ω d) (hne : ∀ d : D, ω d ≠ 0)
    (hface : ∀ f : M.Face,
      (∑ d ∈ Finset.univ.filter (fun d : D ↦ M.faceOf d = f), ω d) = 0) :
    Nonempty (M.graph.Coloring K) := by
  classical
  have : Finite M.Vert := Quotient.finite _
  have : Finite M.Face := Quotient.finite _
  have : Fintype M.Vert := Fintype.ofFinite _
  have : Fintype M.Face := Fintype.ofFinite _
  obtain ⟨d₀⟩ := M.nonempty_dart
  let E := {e : Sym2 M.Vert // e ∈ M.graph.edgeFinset}
  have hex_rep : ∀ e : E, ∃ d : D, s(M.vertOf d, M.vertOf (M.inv d)) = e.1 := fun e ↦ by
    have he : e.1 ∈ M.graph.edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
    induction h1 : e.1 using Sym2.ind with
    | _ u v =>
      rw [h1] at he
      obtain ⟨_, d, hdu, hdv⟩ := M.graph_adj_iff.mp he
      exact ⟨d, by rw [hdu, hdv]⟩
  choose rep hrep using hex_rep
  let edgeOf : D → E := fun d ↦
    ⟨s(M.vertOf d, M.vertOf (M.inv d)), SimpleGraph.mem_edgeFinset.mpr (M.graph_adj_of_dart d)⟩
  have hedgeOf_inv : ∀ d : D, edgeOf (M.inv d) = edgeOf d := fun d ↦
    Subtype.ext (by simp [edgeOf, M.inv_inv, Sym2.eq_swap])
  have hedgeOf_rep : ∀ e : E, edgeOf (rep e) = e := fun e ↦ Subtype.ext (hrep e)
  have hdart_eq_rep_or_inv : ∀ d : D, d = rep (edgeOf d) ∨ d = M.inv (rep (edgeOf d)) := fun d ↦ by
    have h1 : s(M.vertOf d, M.vertOf (M.inv d)) =
        s(M.vertOf (rep (edgeOf d)), M.vertOf (M.inv (rep (edgeOf d)))) :=
      (hrep (edgeOf d)).symm
    rcases Sym2.eq_iff.mp h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl
        (M.no_parallel d (rep (edgeOf d)) (M.vertOf_eq_iff.mp hu) (M.vertOf_eq_iff.mp hv))
    · refine Or.inr (M.no_parallel d (M.inv (rep (edgeOf d))) (M.vertOf_eq_iff.mp hu) ?_)
      rw [M.inv_inv]; exact M.vertOf_eq_iff.mp hv
  let orient : D → K := fun d ↦ if d = rep (edgeOf d) then 1 else -1
  have horient_rep : ∀ e : E, orient (rep e) = 1 := fun e ↦ by simp [orient, hedgeOf_rep]
  have horient_inv_rep : ∀ e : E, orient (M.inv (rep e)) = -1 := fun e ↦ by
    simp [orient, hedgeOf_inv, hedgeOf_rep, M.inv_ne_self (rep e)]
  have hω_eq : ∀ d : D, ω d = orient d * ω (rep (edgeOf d)) := fun d ↦ by
    rcases hdart_eq_rep_or_inv d with h | h
    · conv_lhs => rw [h]
      rw [h, horient_rep, one_mul, hedgeOf_rep]
    · conv_lhs => rw [h]
      rw [h, horient_inv_rep, neg_one_mul, hedgeOf_inv, hedgeOf_rep, hanti]
  have hfiber_edge : ∀ e : E,
      Finset.univ.filter (fun d : D ↦ edgeOf d = e) = {rep e, M.inv (rep e)} := fun e ↦ by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h; rcases hdart_eq_rep_or_inv d with h1 | h1 <;>
        [exact Or.inl (h ▸ h1); exact Or.inr (h ▸ h1)]
    · rintro (rfl | rfl)
      · exact hedgeOf_rep e
      · rw [hedgeOf_inv, hedgeOf_rep]
  -- Boundary map ∂₁ : (E → K) →ₗ[K] (M.Vert → K)
  let d1 : (E → K) →ₗ[K] (M.Vert → K) :=
    { toFun := fun x v ↦
        ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.vertOf d = v), orient d * x (edgeOf d)
      map_add' := fun x y ↦ by ext v; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by ring }
  have hd1_single : ∀ e : E,
      d1 (Pi.single e (1 : K)) =
        Pi.single (M.vertOf (rep e)) (1 : K) - Pi.single (M.vertOf (M.inv (rep e))) (1 : K) := by
    intro e
    ext v
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
    have hsum : ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.vertOf d = v),
          orient d * (Pi.single e (1 : K) : E → K) (edgeOf d) =
        ∑ d ∈ ({rep e, M.inv (rep e)} : Finset D),
          if M.vertOf d = v then orient d else 0 := by
      rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hde : edgeOf d = e := by
          rw [← hfiber_edge e] at hd; exact (Finset.mem_filter.mp hd).2
        simp [hde]
      · intro d _ hd
        have hne_e : edgeOf d ≠ e := fun h ↦
          hd (hfiber_edge e ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩)
        simp [Pi.single_eq_of_ne hne_e]
    rw [hsum, Finset.sum_pair (M.inv_ne_self (rep e)).symm, horient_rep, horient_inv_rep]
    by_cases h1 : M.vertOf (rep e) = v <;> by_cases h2 : M.vertOf (M.inv (rep e)) = v
    · exact ((M.vertOf_inv_ne (rep e)) (h2.trans h1.symm)).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  let sumV : (M.Vert → K) →ₗ[K] K :=
    { toFun := fun g ↦ ∑ v : M.Vert, g v
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hrange_d1 : LinearMap.range d1 = LinearMap.ker sumV := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ v : M.Vert, ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.vertOf d = v),
          orient d * x (edgeOf d) = 0
      rw [Finset.sum_fiberwise_of_maps_to (g := M.vertOf) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _),
        ← Finset.sum_fiberwise_of_maps_to (g := edgeOf) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [hfiber_edge e, Finset.sum_pair (M.inv_ne_self (rep e)).symm, horient_rep,
        horient_inv_rep, hedgeOf_inv, hedgeOf_rep]
      ring
    · intro g hg
      rw [LinearMap.mem_ker] at hg
      have hsum_g : ∑ v : M.Vert, g v = 0 := hg
      have hdiff_mem : ∀ u v : M.Vert,
          (Pi.single u (1 : K) - Pi.single v (1 : K)) ∈ LinearMap.range d1 := by
        intro u v
        obtain ⟨p⟩ := M.vertexConnected_three.connected (by decide) u v
        induction p with
        | nil => simp
        | @cons a b c hab p ih =>
          obtain ⟨d, hda, hdb⟩ := (M.exists_unique_dart_of_adj hab).exists
          have hstep : (Pi.single a (1 : K) - Pi.single b (1 : K)) ∈ LinearMap.range d1 := by
            refine ⟨orient d • Pi.single (edgeOf d) (1 : K), ?_⟩
            rw [map_smul, hd1_single]
            rcases hdart_eq_rep_or_inv d with h | h
            · have h1 : orient d = 1 := by conv_lhs => rw [h]; exact horient_rep (edgeOf d)
              rw [h1, one_smul, ← h, hda, hdb]
            · have h1 : orient d = -1 := by conv_lhs => rw [h]; exact horient_inv_rep (edgeOf d)
              have h2 : rep (edgeOf d) = M.inv d := by conv_rhs => rw [h]; rw [M.inv_inv]
              rw [h1, neg_one_smul, neg_sub, h2, M.inv_inv, hda, hdb]
          have hsum_eq : (Pi.single a (1 : K) - Pi.single c (1 : K) : M.Vert → K) =
              (Pi.single a (1 : K) - Pi.single b (1 : K)) +
              (Pi.single b (1 : K) - Pi.single c (1 : K)) := by abel
          rw [hsum_eq]
          exact Submodule.add_mem _ hstep ih
      let v₀ : M.Vert := M.vertOf d₀
      have hg_eq : g = ∑ v : M.Vert, g v • (Pi.single v (1 : K) - Pi.single v₀ (1 : K)) := by
        ext u
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
        simp [hsum_g]
      rw [hg_eq]
      exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (hdiff_mem v v₀)
  have hsumV_surj : Function.Surjective sumV := fun c ↦
    ⟨Pi.single (M.vertOf d₀) c, by simp [sumV]⟩
  have hrank_sumV : Module.finrank K (LinearMap.range sumV) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsumV_surj, finrank_top, Module.finrank_self]
  have hker_sumV : Module.finrank K (LinearMap.ker sumV) + 1 = Fintype.card M.Vert := by
    have h := LinearMap.finrank_range_add_finrank_ker sumV
    rw [hrank_sumV, Module.finrank_pi] at h
    omega
  have hker_d1 : Module.finrank K (LinearMap.ker d1) + Fintype.card M.Vert =
      Fintype.card E + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker d1
    rw [hrange_d1, Module.finrank_pi] at h
    omega
  -- Face-boundary map ∂₂ : (M.Face → K) →ₗ[K] (E → K)
  let d2 : (M.Face → K) →ₗ[K] (E → K) :=
    { toFun := fun φ e ↦ φ (M.faceOf (rep e)) - φ (M.faceOf (M.inv (rep e)))
      map_add' := fun _ _ ↦ by ext e; simp; ring
      map_smul' := fun _ _ ↦ by ext e; simp [mul_sub] }
  have hd2_dart : ∀ (φ : M.Face → K) (d : D),
      orient d * d2 φ (edgeOf d) = φ (M.faceOf d) - φ (M.faceOf (M.inv d)) := fun φ d ↦ by
    rcases hdart_eq_rep_or_inv d with h | h
    · conv_rhs => rw [h]
      rw [h, horient_rep, one_mul, hedgeOf_rep]
      rfl
    · conv_rhs => rw [h, M.inv_inv]
      rw [h, horient_inv_rep, neg_one_mul, hedgeOf_inv, hedgeOf_rep]
      simp [d2]
  have hd2_le_ker : LinearMap.range d2 ≤ LinearMap.ker d1 := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    ext v
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hrew : ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.vertOf d = v),
          orient d * d2 φ (edgeOf d) =
        ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.vertOf d = v),
          (φ (M.faceOf d) - φ (M.faceOf (M.inv d))) :=
      Finset.sum_congr rfl fun d _ ↦ hd2_dart φ d
    rw [hrew, Finset.sum_sub_distrib, sub_eq_zero]
    refine Finset.sum_bij (fun d _ ↦ M.rot d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [M.vertOf_rot]; exact (Finset.mem_filter.mp hd).2⟩
    · intro _ _ _ _ heq; exact M.rot.injective heq
    · intro d hd
      exact ⟨M.rot⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [M.vertOf_rot_inv]; exact (Finset.mem_filter.mp hd).2⟩, M.rot.apply_symm_apply d⟩
    · intro d _
      have hfr : M.inv (M.rot d) = M.faceRot d := rfl
      rw [hfr, M.faceOf_faceRot]
  have hker_d2 : LinearMap.ker d2 = Submodule.span K ({fun _ : M.Face ↦ (1 : K)} : Set _) := by
    apply le_antisymm
    · intro φ hφ
      rw [LinearMap.mem_ker] at hφ
      have hadj_eq : ∀ f₁ f₂ : M.Face, M.dualGraph.Adj f₁ f₂ → φ f₁ = φ f₂ := by
        intro f₁ f₂ hadj
        obtain ⟨_, d, hd1, hd2⟩ := M.dual.graph_adj_iff.mp hadj
        have hzero : orient d * d2 φ (edgeOf d) = 0 := by rw [hφ]; simp
        rw [hd2_dart] at hzero
        have h1 : M.faceOf d = f₁ := hd1
        have h2 : M.faceOf (M.inv d) = f₂ := hd2
        rw [h1, h2] at hzero
        exact sub_eq_zero.mp hzero
      have hreach_eq : ∀ f₁ f₂ : M.Face, M.dualGraph.Reachable f₁ f₂ → φ f₁ = φ f₂ := by
        rintro f₁ f₂ ⟨p⟩
        induction p with
        | nil => rfl
        | @cons a b c hab _ ih => exact (hadj_eq a b hab).trans ih
      rw [Submodule.mem_span_singleton]
      exact ⟨φ (M.faceOf d₀), funext fun f ↦ by
        simp [hreach_eq (M.faceOf d₀) f
          (M.dualGraph_isVertexConnected_three.connected (by decide) _ _)]⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext e; simp [d2]
  have hker_d2_rank : Module.finrank K (LinearMap.ker d2) = 1 := by
    rw [hker_d2, finrank_span_singleton]
    exact fun h0 ↦ one_ne_zero (congrFun h0 (M.faceOf d₀))
  have hrange_d2_eq : LinearMap.range d2 = LinearMap.ker d1 := by
    apply Submodule.eq_of_le_of_finrank_eq hd2_le_ker
    have h2 := LinearMap.finrank_range_add_finrank_ker d2
    rw [hker_d2_rank, Module.finrank_pi] at h2
    have heul := polyhedralMap_euler_nat M
    have hEcard : Fintype.card E = M.graph.edgeFinset.card := Fintype.card_coe _
    omega
  -- Walk integrals and 1-chains via `walkFold`
  let dartOfAdj : ∀ {u v : M.Vert}, M.graph.Adj u v → D :=
    fun h ↦ (M.exists_unique_dart_of_adj h).choose
  have hdartOfAdj_spec : ∀ {u v : M.Vert} (h : M.graph.Adj u v),
      M.vertOf (dartOfAdj h) = u ∧ M.vertOf (M.inv (dartOfAdj h)) = v :=
    fun h ↦ (M.exists_unique_dart_of_adj h).choose_spec.1
  have hdartOfAdj_symm : ∀ {u v : M.Vert} (h : M.graph.Adj u v),
      dartOfAdj h.symm = M.inv (dartOfAdj h) := fun h ↦ by
    have h1 := hdartOfAdj_spec h
    exact (M.exists_unique_dart_of_adj h.symm).choose_spec.2 (M.inv (dartOfAdj h))
      ⟨h1.2, by rw [M.inv_inv]; exact h1.1⟩ |>.symm
  let fSum : ∀ {u v : M.Vert}, M.graph.Adj u v → K := fun h ↦ ω (dartOfAdj h)
  let fChain : ∀ {u v : M.Vert}, M.graph.Adj u v → (E → K) :=
    fun h ↦ orient (dartOfAdj h) • Pi.single (edgeOf (dartOfAdj h)) (1 : K)
  have hwalkSum_reverse : ∀ {u v : M.Vert} (p : M.graph.Walk u v),
      walkFold fSum p.reverse = -walkFold fSum p := by
    intro u v p
    induction p with
    | nil => simp [walkFold]
    | cons h p ih =>
      rw [SimpleGraph.Walk.reverse_cons, walkFold_append, ih]
      simp only [walkFold, fSum, add_zero]
      rw [hdartOfAdj_symm h, hanti]
      ring
  have hd1_walkChain : ∀ {u v : M.Vert} (p : M.graph.Walk u v),
      d1 (walkFold fChain p) = Pi.single u (1 : K) - Pi.single v (1 : K) := by
    intro u v p
    induction p with
    | nil => simp [walkFold]
    | @cons a b c hab p ih =>
      simp only [walkFold, fChain, map_add, map_smul, hd1_single, ih]
      have hspec := hdartOfAdj_spec hab
      have hstep : orient (dartOfAdj hab) •
          (Pi.single (M.vertOf (rep (edgeOf (dartOfAdj hab)))) (1 : K) -
            Pi.single (M.vertOf (M.inv (rep (edgeOf (dartOfAdj hab))))) (1 : K)) =
          (Pi.single a (1 : K) - Pi.single b (1 : K) : M.Vert → K) := by
        rcases hdart_eq_rep_or_inv (dartOfAdj hab) with h | h
        · have h1 : orient (dartOfAdj hab) = 1 := by
            conv_lhs => rw [h]; exact horient_rep (edgeOf (dartOfAdj hab))
          rw [h1, one_smul, ← h, hspec.1, hspec.2]
        · have h1 : orient (dartOfAdj hab) = -1 := by
            conv_lhs => rw [h]; exact horient_inv_rep (edgeOf (dartOfAdj hab))
          have h2 : rep (edgeOf (dartOfAdj hab)) = M.inv (dartOfAdj hab) := by
            conv_rhs => rw [h]; rw [M.inv_inv]
          rw [h1, neg_one_smul, neg_sub, h2, M.inv_inv, hspec.1, hspec.2]
      rw [hstep]; abel
  have hwalkSum_eq_dot : ∀ {u v : M.Vert} (p : M.graph.Walk u v),
      walkFold fSum p = ∑ e : E, ω (rep e) * walkFold fChain p e := by
    intro u v p
    induction p with
    | nil => simp [walkFold]
    | cons h p ih =>
      simp only [walkFold, fSum, fChain, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, ← ih]
      congr 1
      rw [hω_eq (dartOfAdj h)]
      have hsingle : ∑ e : E, ω (rep e) * (orient (dartOfAdj h) *
          (Pi.single (edgeOf (dartOfAdj h)) (1 : K) : E → K) e) =
          orient (dartOfAdj h) * ω (rep (edgeOf (dartOfAdj h))) := by
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      exact hsingle.symm
  have hclosed_zero : ∀ {u : M.Vert} (p : M.graph.Walk u u), walkFold fSum p = 0 := by
    intro u p
    have hker : walkFold fChain p ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker, hd1_walkChain, sub_self]
    rw [← hrange_d2_eq] at hker
    obtain ⟨φ, hφ⟩ := hker
    rw [hwalkSum_eq_dot, ← hφ]
    have hsumE : ∑ e : E, ω (rep e) * d2 φ e = ∑ d : D, ω d * φ (M.faceOf d) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := edgeOf) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hfiber_edge e, Finset.sum_pair (M.inv_ne_self (rep e)).symm, hanti]
      simp only [d2, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    rw [hsumE, ← Finset.sum_fiberwise_of_maps_to (g := M.faceOf) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hfac : ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.faceOf d = f), ω d * φ (M.faceOf d) =
        (∑ d ∈ Finset.univ.filter (fun d : D ↦ M.faceOf d = f), ω d) * φ f := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hfac, hface f, zero_mul]
  let v₀ : M.Vert := M.vertOf d₀
  have hwalk : ∀ v : M.Vert, Nonempty (M.graph.Walk v₀ v) := fun v ↦
    M.vertexConnected_three.connected (by decide) v₀ v
  let c : M.Vert → K := fun v ↦ walkFold fSum (hwalk v).some
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩
  have h0 := hclosed_zero (((hwalk u).some.append (Walk.cons huv Walk.nil)).append
    (hwalk v).some.reverse)
  rw [walkFold_append, walkFold_append, hwalkSum_reverse] at h0
  simp only [walkFold, fSum, add_zero] at h0
  intro heq
  change walkFold fSum (hwalk u).some = walkFold fSum (hwalk v).some at heq
  rw [heq] at h0
  exact hne (dartOfAdj huv) (by linear_combination h0)

/-! ## Bipartite-Eulerian Duality (Theorem 7.3) -/

/-- A polyhedral map's primal graph is bipartite if and only if every vertex of its dual graph
has even degree (equivalently, every face has even size). -/
theorem thm_c_ref_3col {D : Type} [Fintype D] (M : PolyhedralMap D)
    [Fintype M.Face] [DecidableRel M.dualGraph.Adj] :
    M.graph.IsBipartite ↔ ∀ f : M.Face, Even (M.dualGraph.degree f) := by
  classical
  constructor
  · intro hbip f
    rw [polyhedralMap_dualGraph_degree_eq_faceSize]
    obtain ⟨c⟩ := hbip
    obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f
    have halt : ∀ n : ℕ,
        (c (M.vertOf ((M.faceRot ^ n) d₀)) = c (M.vertOf d₀)) ↔ Even n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hadj : M.graph.Adj (M.vertOf ((M.faceRot ^ n) d₀))
            (M.vertOf ((M.faceRot ^ (n + 1)) d₀)) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact polyhedralMap_adj_vertOf_faceRot M ((M.faceRot ^ n) d₀)
        have hne : c (M.vertOf ((M.faceRot ^ n) d₀)) ≠
            c (M.vertOf ((M.faceRot ^ (n + 1)) d₀)) := c.valid hadj
        have hfin2 : ∀ a b x : Fin 2, a ≠ b → (b = x ↔ ¬ a = x) := by decide
        rw [hfin2 _ _ _ hne, ih, Nat.even_add_one]
    exact (halt (M.faceSize (M.faceOf d₀))).mp (by rw [pow_faceSize_faceRot M d₀])
  · intro heven
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c⟩ := polyhedralMap_exists_coloring_of_zero_face_sum M (K := ZMod 2)
      (fun _ ↦ (1 : ZMod 2))
      (fun _ ↦ rfl)
      (fun _ ↦ one_ne_zero) fun f ↦ by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter fun d : D ↦ M.faceOf d = f).card = M.faceSize f := by
          rw [M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp
        rw [hcard, ← polyhedralMap_dualGraph_degree_eq_faceSize M f]
        obtain ⟨k, hk⟩ := heven f
        rw [hk, Nat.cast_add]
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
    exact ⟨SimpleGraph.Coloring.mk (fun v ↦ ZMod.finEquiv 2 (c v))
      fun h ↦ (ZMod.finEquiv 2).injective.ne (c.valid h)⟩

/-- A polyhedral map's primal graph is bipartite if and only if its dual graph admits a closed
Eulerian trail. -/
theorem thm_c_ref_3col_eulerian {D : Type} [Fintype D] (M : PolyhedralMap D)
    [DecidableEq M.Face] :
    M.graph.IsBipartite ↔ ∃ f : M.Face, ∃ p : M.dualGraph.Walk f f, p.IsEulerian := by
  classical
  have : Finite M.Face := Quotient.finite _
  have : Fintype M.Face := Fintype.ofFinite _
  have : Nonempty M.Face := ⟨M.faceOf M.nonempty_dart.some⟩
  rw [thm_c_ref_3col M,
    ← exists_closed_isEulerian_iff_forall_even_degree M.dualGraph
      (M.dualGraph_isVertexConnected_three.connected (by decide))]

/-! ## Heawood's 3-Coloring Theorem for Triangulations (Theorem 7.4) -/

private lemma dual_faceSize_eq_degree {D : Type} [Fintype D] (M : PolyhedralMap D) (d : D) :
    M.dual.faceSize (M.dual.faceOf d) = M.degree (M.vertOf d) := by
  rw [M.dual.faceSize_def, M.degree_def]
  congr 1; ext e
  simp only [Set.mem_ofPred_eq, M.dual.faceOf_eq_iff, M.dual_faceRot, M.vertOf_eq_iff]

/-- For a triangulated polyhedral map (`∀ f, M.faceSize f = 3`), the primal graph has chromatic
number $3$ if and only if every vertex has even degree. -/
theorem thm_c_ref_maxPlan {D : Type} [Fintype D] (M : PolyhedralMap D)
    [Fintype M.Vert] [DecidableRel M.graph.Adj]
    (htri : ∀ f : M.Face, M.faceSize f = 3) :
    M.graph.chromaticNumber = 3 ↔ ∀ v : M.Vert, Even (M.graph.degree v) := by
  classical
  have : Finite M.Face := Quotient.finite _
  have : Fintype M.Face := Fintype.ofFinite _
  have hface_adj : ∀ d : D,
      M.graph.Adj (M.vertOf (M.inv d)) (M.vertOf (M.inv (M.rot d))) := by
    intro d
    have hpow := pow_faceSize_faceRot M d
    rw [htri (M.faceOf d)] at hpow
    set e₁ := M.faceRot d
    set e₂ := M.faceRot e₁
    have he₂_rot : M.faceRot e₂ = d := by
      simpa [e₁, e₂, pow_succ, Equiv.Perm.mul_apply] using hpow
    have hrot_e₂ : M.rot e₂ = M.inv d := by
      have h := congrArg M.inv he₂_rot
      rw [PolyhedralMap.faceRot_def, Equiv.Perm.mul_apply, M.inv_inv] at h
      exact h
    have hv_e₂ : M.vertOf e₂ = M.vertOf (M.inv d) := by
      rw [← M.vertOf_rot e₂, hrot_e₂]
    have hv_e₁ : M.vertOf e₁ = M.vertOf (M.inv (M.rot d)) := rfl
    have hadj := polyhedralMap_adj_vertOf_faceRot M e₁
    rw [hv_e₁] at hadj
    change M.graph.Adj (M.vertOf (M.inv (M.rot d))) (M.vertOf e₂) at hadj
    rw [hv_e₂] at hadj
    exact hadj.symm
  constructor
  · intro hchi v
    rw [polyhedralMap_graph_degree_eq_degree]
    have hcol3 : M.graph.Colorable 3 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hchi]; norm_cast)
    obtain ⟨c⟩ := hcol3
    obtain ⟨d₀, rfl⟩ := Quotient.exists_rep v
    have halt : ∀ n : ℕ,
        (c (M.vertOf (M.inv ((M.rot ^ n) d₀))) = c (M.vertOf (M.inv d₀))) ↔ Even n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        set d := (M.rot ^ n) d₀
        have hd_vert : M.vertOf d = M.vertOf d₀ := by
          rw [M.vertOf_eq_iff]
          exact (SimpleGraph.sameCycle_iff_exists_nat_pow.mpr ⟨n, rfl⟩).symm
        have hstep_ne : c (M.vertOf (M.inv d)) ≠ c (M.vertOf (M.inv (M.rot d))) :=
          c.valid (hface_adj d)
        have hv_ne1 : c (M.vertOf (M.inv d)) ≠ c (M.vertOf d₀) := by
          rw [← hd_vert]; exact c.valid (M.graph_adj_of_dart d).symm
        have hv_ne2 : c (M.vertOf (M.inv (M.rot d))) ≠ c (M.vertOf d₀) := by
          rw [← hd_vert, ← M.vertOf_rot d]; exact c.valid (M.graph_adj_of_dart (M.rot d)).symm
        have hv_ne0 : c (M.vertOf (M.inv d₀)) ≠ c (M.vertOf d₀) :=
          c.valid (M.graph_adj_of_dart d₀).symm
        have hfin3 : ∀ x a b y : Fin 3,
            a ≠ x → b ≠ x → y ≠ x → a ≠ b → (b = y ↔ ¬ a = y) := by decide
        have hpow_succ : (M.rot ^ (n + 1)) d₀ = M.rot d := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hpow_succ, hfin3 _ _ _ _ hv_ne1 hv_ne2 hv_ne0 hstep_ne, ih, Nat.even_add_one]
    exact (halt (M.degree (M.vertOf d₀))).mp (by rw [pow_degree_rot M d₀])
  · intro heven
    have : Finite M.dual.Face := Quotient.finite _
    have : Fintype M.dual.Face := Fintype.ofFinite _
    have hdual_even : ∀ f : M.dual.Face, Even (M.dual.dualGraph.degree f) := by
      intro f
      rw [polyhedralMap_dualGraph_degree_eq_faceSize]
      obtain ⟨d, hd⟩ := Quotient.exists_rep f
      have hf : f = M.dual.faceOf d := hd.symm
      rw [hf, dual_faceSize_eq_degree M d, ← polyhedralMap_graph_degree_eq_degree M]
      exact heven (M.vertOf d)
    have hdual_bip : M.dualGraph.IsBipartite := (thm_c_ref_3col M.dual).mpr hdual_even
    obtain ⟨σ⟩ := hdual_bip
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ω : D → ZMod 3 := fun d ↦ if σ (M.faceOf d) = 0 then 1 else -1
    have hanti : ∀ d : D, ω (M.inv d) = -ω d := fun d ↦ by
      have hne : σ (M.faceOf d) ≠ σ (M.faceOf (M.inv d)) := σ.valid (M.dual.graph_adj_of_dart d)
      simp only [ω]
      have hfin2 : ∀ a b : Fin 2, a ≠ b → (b = 0 ↔ a ≠ 0) := by decide
      by_cases h0 : σ (M.faceOf d) = 0
      · have h1 : σ (M.faceOf (M.inv d)) ≠ 0 := fun hb ↦ hne (h0.trans hb.symm)
        simp [h0, h1]
      · have h1 : σ (M.faceOf (M.inv d)) = 0 := (hfin2 _ _ hne).mpr h0
        simp [h0, h1]
    have hne0 : ∀ d : D, ω d ≠ 0 := fun d ↦ by
      simp only [ω]
      split_ifs
      · exact one_ne_zero
      · exact neg_ne_zero.mpr one_ne_zero
    have hface0 : ∀ f : M.Face,
        (∑ d ∈ Finset.univ.filter (fun d : D ↦ M.faceOf d = f), ω d) = 0 := fun f ↦ by
      have hconst : ∑ d ∈ Finset.univ.filter (fun d : D ↦ M.faceOf d = f), ω d =
          ∑ _d ∈ Finset.univ.filter (fun d : D ↦ M.faceOf d = f),
            (if σ f = 0 then (1 : ZMod 3) else -1) :=
        Finset.sum_congr rfl fun d hd ↦ by simp [ω, (Finset.mem_filter.mp hd).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun d : D ↦ M.faceOf d = f).card = M.faceSize f := by
        rw [M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp
      rw [hcard, htri f]
      have h3 : ((3 : ℕ) : ZMod 3) = 0 := rfl
      rw [h3, zero_mul]
    obtain ⟨c⟩ := polyhedralMap_exists_coloring_of_zero_face_sum M ω hanti hne0 hface0
    have hcol3 : M.graph.Colorable 3 :=
      ⟨SimpleGraph.Coloring.mk (fun v ↦ ZMod.finEquiv 3 (c v))
        fun h ↦ (ZMod.finEquiv 3).injective.ne (c.valid h)⟩
    have hle3 : M.graph.chromaticNumber ≤ 3 := hcol3.chromaticNumber_le
    have hnot2 : ¬ M.graph.Colorable 2 := by
      rintro ⟨c₂⟩
      obtain ⟨d₀⟩ := M.nonempty_dart
      have h01 : M.graph.Adj (M.vertOf d₀) (M.vertOf (M.inv d₀)) := M.graph_adj_of_dart d₀
      have h02 : M.graph.Adj (M.vertOf d₀) (M.vertOf (M.inv (M.rot d₀))) := by
        rw [← M.vertOf_rot d₀]; exact M.graph_adj_of_dart (M.rot d₀)
      have h12 : M.graph.Adj (M.vertOf (M.inv d₀)) (M.vertOf (M.inv (M.rot d₀))) := hface_adj d₀
      exact (by decide : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False)
        _ _ _ (c₂.valid h01) (c₂.valid h02) (c₂.valid h12)
    have hgt2 : ¬ M.graph.chromaticNumber ≤ 2 := fun hle ↦
      hnot2 (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)
    have hge3 : (3 : ℕ∞) ≤ M.graph.chromaticNumber := by
      cases h : M.graph.chromaticNumber with
      | top => exact le_top
      | coe n =>
        rw [h] at hgt2
        have hlt : ¬ n ≤ 2 := fun h2 ↦ hgt2 (by exact_mod_cast h2)
        exact_mod_cast (by omega : 3 ≤ n)
    exact le_antisymm hle3 hge3

/-- A triangulated polyhedral map has chromatic number $3$ if and only if its primal graph admits
a closed Eulerian trail. -/
theorem thm_c_ref_maxPlan_eulerian {D : Type} [Fintype D] (M : PolyhedralMap D)
    [DecidableEq M.Vert] (htri : ∀ f : M.Face, M.faceSize f = 3) :
    M.graph.chromaticNumber = 3 ↔ ∃ v : M.Vert, ∃ p : M.graph.Walk v v, p.IsEulerian := by
  classical
  have : Finite M.Vert := Quotient.finite _
  have : Fintype M.Vert := Fintype.ofFinite _
  have : Nonempty M.Vert := ⟨M.vertOf M.nonempty_dart.some⟩
  rw [thm_c_ref_maxPlan M htri,
    ← exists_closed_isEulerian_iff_forall_even_degree M.graph
      (M.vertexConnected_three.connected (by decide))]

/-- The order-3 maximal planar graph $K_3$ has chromatic number $3$ and every vertex has even
degree $2$. -/
theorem thm_c_ref_maxPlan_K3 :
    (⊤ : SimpleGraph (Fin 3)).chromaticNumber = 3 ∧
      ∀ v : Fin 3, Even ((⊤ : SimpleGraph (Fin 3)).degree v) := by
  refine ⟨by rw [SimpleGraph.chromaticNumber_top]; simp, fun v ↦ ?_⟩
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by fin_cases v <;> decide
  rw [hdeg]
  exact ⟨1, rfl⟩

/-! ## Cubic 3-Connected Bipartite Planar Graphs are $i$-Graphs (Theorem 7.5) -/

private lemma cliqueFree_four_of_colorable_three {V : Type*} {G : SimpleGraph V}
    (hcol : G.Colorable 3) : G.CliqueFree 4 := by
  obtain ⟨c⟩ := hcol
  intro T ⟨hTcl, hTcard⟩
  have hinj : Set.InjOn c (T : Set V) := fun u hu v hv heq ↦ by
    by_contra hne
    exact c.valid (hTcl hu hv hne) heq
  have hle : T.card ≤ Fintype.card (Fin 3) := by
    calc T.card = (T.image c).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
  simp [hTcard] at hle

private noncomputable def incidentFaces {D : Type} [Fintype D] (M : PolyhedralMap D)
    [Fintype M.Face] (v : M.Vert) : Finset M.Face := by
  classical exact Finset.univ.filter fun f : M.Face ↦ M.Incident v f

private lemma mem_incidentFaces {D : Type} [Fintype D] (M : PolyhedralMap D) [Fintype M.Face]
    {v : M.Vert} {f : M.Face} : f ∈ incidentFaces M v ↔ M.Incident v f := by
  classical simp [incidentFaces]

private lemma cubic_bipartite_dual_data {D : Type} [Fintype D] (M : PolyhedralMap D)
    [Fintype M.Face] [DecidableEq M.Face]
    (hcub : ∀ v : M.Vert, M.degree v = 3) (hbip : M.graph.IsBipartite) :
    M.dualGraph.CliqueFree 4 ∧
    Function.Injective (incidentFaces M) ∧
    (∀ v, Maximal M.dualGraph.IsClique (incidentFaces M v : Set M.Face)) ∧
    (∀ v, (incidentFaces M v).card = 3) ∧
    (∀ u v, M.graph.Adj u v ↔ (incidentFaces M u ∩ incidentFaces M v).card = 2) ∧
    (∀ T : Finset M.Face, Maximal M.dualGraph.IsClique (T : Set M.Face) → 3 ≤ T.card) := by
  classical
  have hdual_tri : ∀ x : M.dual.Face, M.dual.faceSize x = 3 := by
    intro x
    obtain ⟨d, hd⟩ := Quotient.exists_rep x
    have hx : x = M.dual.faceOf d := hd.symm
    rw [hx, dual_faceSize_eq_degree M d, hcub]
  have hdual_even : ∀ f : M.Face, Even (M.dualGraph.degree f) := (thm_c_ref_3col M).mp hbip
  let : Fintype M.dual.Vert := ‹Fintype M.Face›
  have hchi : M.dualGraph.chromaticNumber = 3 :=
    (thm_c_ref_maxPlan M.dual hdual_tri).mpr hdual_even
  have hk4 : M.dualGraph.CliqueFree 4 :=
    cliqueFree_four_of_colorable_three
      (SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hchi]; norm_cast))
  have hcard : ∀ v : M.Vert, (incidentFaces M v).card = 3 := fun v ↦ by
    have hdeg := hcub v
    rw [M.degree_def] at hdeg
    have hset : ({d : D | M.vertOf d = v} : Set D) =
        ((Finset.univ.filter fun d : D ↦ M.vertOf d = v : Finset D) : Set D) := by
      ext d; simp
    rw [hset, Set.ncard_coe_finset] at hdeg
    rw [← hdeg]
    symm
    refine Finset.card_bij (fun d _ ↦ M.faceOf d) ?_ ?_ ?_
    · intro d hd
      exact (mem_incidentFaces M).mpr ⟨d, (Finset.mem_filter.mp hd).2, rfl⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      exact M.same_vert_same_face_eq
        ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) heq
    · intro f hf
      obtain ⟨d, hdv, hdf⟩ := (mem_incidentFaces M).mp hf
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩, hdf⟩
  have hclique : ∀ v : M.Vert, M.dualGraph.IsClique (incidentFaces M v : Set M.Face) := by
    intro v f₁ hf₁ f₂ hf₂ hne
    obtain ⟨d₁, hd₁v, rfl⟩ := (mem_incidentFaces M).mp (Finset.mem_coe.mp hf₁)
    obtain ⟨d₂, hd₂v, rfl⟩ := (mem_incidentFaces M).mp (Finset.mem_coe.mp hf₂)
    obtain ⟨k, rfl⟩ := SimpleGraph.sameCycle_iff_exists_nat_pow.mp
      (M.vertOf_eq_iff.mp (hd₁v.trans hd₂v.symm))
    have hpow3 : (M.rot ^ 3) d₁ = d₁ := by
      have h := pow_degree_rot M d₁; rw [hcub] at h; exact h
    have hmod : (M.rot ^ k) d₁ = (M.rot ^ (k % 3)) d₁ := by
      have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, Equiv.Perm.mul_apply]
      have hfix : ∀ m : ℕ, ((M.rot ^ 3) ^ m) d₁ = d₁ := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hpow3]
      have hcomm : (M.rot ^ (k % 3) * (M.rot ^ 3) ^ (k / 3)) d₁ =
          ((M.rot ^ 3) ^ (k / 3) * M.rot ^ (k % 3)) d₁ := by
        rw [← pow_mul, ← pow_add, ← pow_add, Nat.add_comm]
      rw [← Equiv.Perm.mul_apply, ← hcomm, Equiv.Perm.mul_apply, hfix]
    have hstep : ∀ d : D, M.dualGraph.Adj (M.faceOf d) (M.faceOf (M.rot d)) := fun d ↦ by
      have hfr : M.faceOf (M.inv (M.rot d)) = M.faceOf d := M.faceOf_faceRot d
      have hadj := M.dual.graph_adj_of_dart (M.rot d)
      change M.dualGraph.Adj (M.faceOf (M.rot d)) (M.faceOf (M.inv (M.rot d))) at hadj
      rw [hfr] at hadj
      exact hadj.symm
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    rw [hmod] at hne ⊢
    interval_cases (k % 3)
    · exact (hne rfl).elim
    · simpa using hstep d₁
    · have h2 : (M.rot ^ 2) d₁ = M.rot (M.rot d₁) := by rw [pow_two, Equiv.Perm.mul_apply]
      have h3 : M.rot (M.rot (M.rot d₁)) = d₁ := by
        simpa [pow_succ, Equiv.Perm.mul_apply] using hpow3
      rw [h2]
      have hadj := hstep (M.rot (M.rot d₁))
      rw [h3] at hadj
      exact hadj.symm
  have hmax : ∀ v : M.Vert, Maximal M.dualGraph.IsClique (incidentFaces M v : Set M.Face) :=
    fun v ↦ by
      rw [maximal_isClique_iff]
      refine ⟨hclique v, fun f hf ↦ ?_⟩
      by_contra hall
      push Not at hall
      have hins :
          M.dualGraph.IsClique ((insert f (incidentFaces M v) : Finset M.Face) : Set M.Face) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        exact ⟨hclique v, fun g hg _ ↦ hall g hg⟩
      have hcard4 : (insert f (incidentFaces M v)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simpa using hf), hcard v]
      exact hk4 (insert f (incidentFaces M v)) ⟨hins, hcard4⟩
  have hinj : Function.Injective (incidentFaces M) := by
    intro u v heq
    by_contra huv
    obtain ⟨du, hdu⟩ := Quotient.exists_rep u
    obtain ⟨dv, hdv⟩ := Quotient.exists_rep v
    have hu : u = M.vertOf du := hdu.symm
    have hv : v = M.vertOf dv := hdv.symm
    subst hu hv
    have h3 : 2 < (incidentFaces M (M.vertOf du)).card := by rw [hcard]; decide
    obtain ⟨f₁, hf₁, f₂, hf₂, f₃, hf₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
    have hinc_dual : ∀ (d : D) (f : M.Face),
        f ∈ incidentFaces M (M.vertOf d) → M.dual.Incident f (M.dual.faceOf d) := fun d f hf ↦ by
      obtain ⟨e, hev, hef⟩ := (mem_incidentFaces M).mp hf
      refine ⟨e, hef, ?_⟩
      rw [M.dual.faceOf_eq_iff, M.dual_faceRot]
      exact M.vertOf_eq_iff.mp hev
    have hface_ne : M.dual.faceOf du ≠ M.dual.faceOf dv := fun h ↦
      huv (M.vertOf_eq_iff.mpr (by rwa [M.dual.faceOf_eq_iff, M.dual_faceRot] at h))
    rcases M.dual.common_verts_subsingleton_or_pair hface_ne
      (hinc_dual du f₁ hf₁) (hinc_dual dv f₁ (heq ▸ hf₁))
      (hinc_dual du f₂ hf₂) (hinc_dual dv f₂ (heq ▸ hf₂))
      (hinc_dual du f₃ hf₃) (hinc_dual dv f₃ (heq ▸ hf₃)) with h | h | h
    · exact h12 h
    · exact h13 h
    · exact h23 h
  have hadj : ∀ u v : M.Vert, M.graph.Adj u v ↔ (incidentFaces M u ∩ incidentFaces M v).card = 2 :=
    by
      intro u v
      constructor
      · intro huv
        obtain ⟨d, hdu, hdv⟩ := (M.exists_unique_dart_of_adj huv).exists
        have hne_f : M.faceOf d ≠ M.faceOf (M.inv d) := (M.dual.vertOf_inv_ne d).symm
        have hsub : ({M.faceOf d, M.faceOf (M.inv d)} : Finset M.Face) ⊆
            incidentFaces M u ∩ incidentFaces M v := by
          intro f hf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          refine Finset.mem_inter.mpr ?_
          rcases hf with rfl | rfl
          · exact ⟨(mem_incidentFaces M).mpr (hdu ▸ M.incident_vertOf_faceOf d),
              (mem_incidentFaces M).mpr (hdv ▸ M.incident_vertOf_inv_faceOf d)⟩
          · exact ⟨(mem_incidentFaces M).mpr (hdu ▸ M.incident_vertOf_faceOf_inv d),
              (mem_incidentFaces M).mpr (hdv ▸ M.incident_vertOf_faceOf (M.inv d))⟩
        have h2le : 2 ≤ (incidentFaces M u ∩ incidentFaces M v).card := by
          rw [← Finset.card_pair hne_f]; exact Finset.card_le_card hsub
        have hle3 : (incidentFaces M u ∩ incidentFaces M v).card ≤ 3 := by
          rw [← hcard u]; exact Finset.card_le_card Finset.inter_subset_left
        have hne3 : (incidentFaces M u ∩ incidentFaces M v).card ≠ 3 := fun h3 ↦ by
          have hsub1 : incidentFaces M u = incidentFaces M u ∩ incidentFaces M v :=
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard u, h3])).symm
          have hsub2 : incidentFaces M v = incidentFaces M u ∩ incidentFaces M v :=
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard v, h3])).symm
          exact huv.ne (hinj (hsub1.trans hsub2.symm))
        omega
      · intro h2
        have huv : u ≠ v := fun h ↦ by
          subst h; rw [Finset.inter_self, hcard] at h2; omega
        obtain ⟨f₁, hf₁, f₂, hf₂, hf12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (incidentFaces M u ∩ incidentFaces M v).card)
        obtain ⟨x, hxu, hxv, _⟩ := M.exists_shared_edge_of_two_common_verts hf12 huv
          ((mem_incidentFaces M).mp (Finset.mem_inter.mp hf₁).1)
          ((mem_incidentFaces M).mp (Finset.mem_inter.mp hf₂).1)
          ((mem_incidentFaces M).mp (Finset.mem_inter.mp hf₁).2)
          ((mem_incidentFaces M).mp (Finset.mem_inter.mp hf₂).2)
        rw [← hxu, ← hxv]
        exact M.graph_adj_of_dart x
  have hmin3 : ∀ T : Finset M.Face,
      Maximal M.dualGraph.IsClique (T : Set M.Face) → 3 ≤ T.card := by
    intro T hT
    by_contra hlt
    push Not at hlt
    have hlt3 : T.card ≤ 2 := by omega
    interval_cases hcardT : T.card
    · obtain ⟨d₀⟩ := M.nonempty_dart
      have hsub : ({M.faceOf d₀} : Set M.Face) ⊆ (T : Set M.Face) :=
        hT.le_of_ge (SimpleGraph.isClique_singleton (a := M.faceOf d₀))
          (by simp [Finset.card_eq_zero.mp hcardT])
      have hpos := Finset.card_pos.mpr ⟨M.faceOf d₀, Finset.mem_coe.mp (hsub (Set.mem_singleton _))⟩
      omega
    · obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hcardT
      have hdeg3 : 3 ≤ M.dualGraph.degree f := by
        rw [polyhedralMap_dualGraph_degree_eq_faceSize]; exact M.three_le_faceSize f
      obtain ⟨g, hg⟩ := Finset.card_pos.mp
        (by rw [M.dualGraph.card_neighborFinset_eq_degree]; omega :
          0 < (M.dualGraph.neighborFinset f).card)
      have hfg : M.dualGraph.Adj f g := (M.dualGraph.mem_neighborFinset f g).mp hg
      have hsub : ({f, g} : Finset M.Face) ⊆ {f} := by
        have hcl : M.dualGraph.IsClique (({f, g} : Finset M.Face) : Set M.Face) := by
          rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr (fun _ ↦ hfg)
        exact Finset.coe_subset.mp (hT.le_of_ge hcl (by simp))
      exact hfg.ne (Finset.mem_singleton.mp (hsub (by simp))).symm
    · obtain ⟨f₁, f₂, hf12, rfl⟩ := Finset.card_eq_two.mp hcardT
      have hadj12 : M.dualGraph.Adj f₁ f₂ := hT.prop (by simp) (by simp) hf12
      obtain ⟨d, hd1, hd2⟩ := (M.dual.exists_unique_dart_of_adj hadj12).exists
      have hf1 : M.faceOf d = f₁ := hd1
      have hf2 : M.faceOf (M.inv d) = f₂ := hd2
      let v := M.vertOf d
      have hsubT : ({f₁, f₂} : Finset M.Face) ⊆ incidentFaces M v := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact (mem_incidentFaces M).mpr (hf1 ▸ M.incident_vertOf_faceOf d)
        · exact (mem_incidentFaces M).mpr (hf2 ▸ M.incident_vertOf_faceOf_inv d)
      have hrev : (incidentFaces M v : Set M.Face) ⊆ (({f₁, f₂} : Finset M.Face) : Set M.Face) :=
        hT.le_of_ge (hclique v) (Finset.coe_subset.mpr hsubT)
      have hle2 := Finset.card_le_card (Finset.coe_subset.mp hrev)
      rw [hcard v, Finset.card_pair hf12] at hle2
      omega
  exact ⟨hk4, hinj, hmax, hcard, hadj, hmin3⟩

/-- Every cubic $3$-connected bipartite planar graph is an $i$-graph. -/
theorem thm_c_3con_isIGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (hconn : G.IsVertexConnected 3)
    (hbip : G.IsBipartite) (hplan : G.IsWagnerPlanar) :
    IsIGraph G := by
  classical
  obtain ⟨D, hfinD, M, ⟨e⟩⟩ :=
    SimpleGraph.exists_polyhedralMap_of_isVertexConnected_three_and_isWagnerPlanar hconn hplan
  suffices hM : IsIGraph M.graph from isIGraph_of_iso e.symm hM
  have : Finite M.Vert := Quotient.finite _
  have : Finite M.Face := Quotient.finite _
  have : Fintype M.Vert := Fintype.ofFinite _
  have : Fintype M.Face := Fintype.ofFinite _
  have hM_cub : ∀ v : M.Vert, M.degree v = 3 := fun v ↦ by
    have h1 := e.degree_eq (e.symm v)
    rw [e.apply_symm_apply, hcub (e.symm v)] at h1
    rw [← polyhedralMap_graph_degree_eq_degree M v, h1]
  have hM_bip : M.graph.IsBipartite := by
    obtain ⟨c⟩ := hbip
    exact ⟨c.comp e.symm.toHom⟩
  obtain ⟨_, hinj, hmax, hcard, hadj, hmin3⟩ := cubic_bipartite_dual_data M hM_cub hM_bip
  let H : SimpleGraph M.Face := M.dualGraphᶜ
  have hiH : H.indepDominationNumber = 3 := by
    apply le_antisymm
    · obtain ⟨d₀⟩ := M.nonempty_dart
      calc H.indepDominationNumber
          ≤ (incidentFaces M (M.vertOf d₀)).card :=
            SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet
              ((isIndepDominatingSet_compl_iff_maximal_isClique _ _).mpr (hmax _))
        _ = 3 := hcard _
    · rw [SimpleGraph.le_indepDominationNumber_iff]
      intro T hT
      exact hmin3 T ((isIndepDominatingSet_compl_iff_maximal_isClique _ _).mp hT)
  let ψ : M.Vert → ISet H := fun v ↦
    ⟨incidentFaces M v, (isIndepDominatingSet_compl_iff_maximal_isClique _ _).mpr (hmax v),
      (hcard v).trans hiH.symm⟩
  have hψ_inj : Function.Injective ψ := fun u v h ↦ hinj (congrArg Subtype.val h)
  have hIsoInd : M.graph ≃g (iGraph H).induce (Set.range ψ) :=
    { toFun := fun v ↦ ⟨ψ v, Set.mem_range_self v⟩
      invFun := fun x ↦ x.2.choose
      left_inv := fun v ↦ hψ_inj (Set.mem_range_self v).choose_spec
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec
      map_rel_iff' := fun {u v} ↦ by
        simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, iGraph_adj, ψ]
        rw [slideAdj_compl_iff_card_inter_eq_two (hmax u) (hmax v).prop (hcard u) (hcard v),
          hadj u v] }
  have hIsIGraph_H : IsIGraph (iGraph H) := isIGraph_of_finite_seed H (SimpleGraph.Iso.refl)
  obtain ⟨d₀⟩ := M.nonempty_dart
  have hInd : IsIGraph ((iGraph H).induce (Set.range ψ)) :=
    lem_i_inducedI hIsIGraph_H ⟨ψ (M.vertOf d₀), M.vertOf d₀, rfl⟩
  exact isIGraph_of_iso hIsoInd.symm hInd

/-- If `M` is a cubic bipartite polyhedral map whose dual triangulation has no separating
(non-facial) triangles, then `M.graph` is isomorphic to $\mathscr{A}((M^*)^c)$ and hence is both
an $\alpha$-graph and an $i$-graph. -/
theorem thm_c_3con_isAlphaGraph_repaired {D : Type} [Fintype D] (M : PolyhedralMap D)
    (hcub : ∀ v : M.Vert, M.degree v = 3) (hbip : M.graph.IsBipartite)
    (hno_sep : ∀ T : Finset M.Face, M.dualGraph.IsNClique 3 T →
      ∃ v : M.Vert, ∀ f ∈ T, M.Incident v f) :
    Nonempty (M.graph ≃g alphaGraph M.dualGraphᶜ) ∧
      IsAlphaGraph M.graph ∧ IsIGraph M.graph := by
  classical
  have : Finite M.Vert := Quotient.finite _
  have : Finite M.Face := Quotient.finite _
  have : Fintype M.Vert := Fintype.ofFinite _
  have : Fintype M.Face := Fintype.ofFinite _
  have : Nonempty M.Vert := ⟨M.vertOf M.nonempty_dart.some⟩
  obtain ⟨hk4, hinj, hmax, hcard, hadj, hmin3⟩ := cubic_bipartite_dual_data M hcub hbip
  let φ : M.Vert ↪ Finset M.Face := ⟨incidentFaces M, hinj⟩
  have hcomplete : ∀ T : Finset M.Face,
      Maximal M.dualGraph.IsClique (T : Set M.Face) → T.card ≤ 3 → ∃ v : M.Vert, φ v = T := by
    intro T hT hle3
    have hge3 := hmin3 T hT
    have hcardT : T.card = 3 := by omega
    obtain ⟨v, hv⟩ := hno_sep T ⟨hT.prop, hcardT⟩
    refine ⟨v, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro f hf
      exact (mem_incidentFaces M).mpr (hv f hf)
    · simp only [φ, Function.Embedding.coeFn_mk, hcard v, hcardT, le_refl]
  let eAlpha : M.graph ≃g alphaGraph M.dualGraphᶜ :=
    alphaGraphComplIsoOfMaxTriangles M.dualGraph M.graph φ hmax hcard hcomplete hadj hk4
  let eI : M.graph ≃g iGraph M.dualGraphᶜ :=
    iGraphComplIsoOfMaxTriangles M.dualGraph M.graph φ hmax hcard hcomplete hadj
  exact ⟨⟨eAlpha⟩, isAlphaGraph_of_finite_seed M.dualGraphᶜ eAlpha,
    isIGraph_of_finite_seed M.dualGraphᶜ eI⟩

end

end Papers.arxiv_2305_17814
