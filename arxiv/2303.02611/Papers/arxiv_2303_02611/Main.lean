module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Keusch, "A solution to the 1-2-3
   conjecture", arXiv:2303.02611, https://arxiv.org/abs/2303.02611, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeightColoring
public import Mathlib.Combinatorics.SimpleGraph.Sum
import PaperLib.Combinatorics.SimpleGraph.TreeParityJoin
import Papers.arxiv_2303_02611.EvenBlueCases
import Papers.arxiv_2303_02611.LowDegreeCases
import Papers.arxiv_2303_02611.OddBlueCases
import Papers.arxiv_2303_02611.Preparations

/-!
# Main Theorem: Solution to the 1-2-3 Conjecture

Formalizes the proof of Theorem 1 of Ralph Keusch,
*A Solution to the 1-2-3 Conjecture* (`arXiv:2303.02611`,
`123ConjectureRevisedVersion.tex`), under standard Lean axioms:

1. **Connected graphs on at least `3` vertices (`exists_edgeWeighting_of_connected_three_le`)**:
   - if some vertex has degree `1`, handled by `LowDegreeCases.exists_edgeWeighting_of_deg_one`;
   - otherwise every vertex has degree at least `2`, so `Preparations`
     yields an adjacent pair `x, y` whose deletion leaves a connected subgraph
     `G'' = G[V \ {x, y}]`;
   - if `deg(x) = deg(y) = 2`, handled by `LowDegreeCases.exists_edgeWeighting_of_pair_deg_two`;
   - otherwise `deg(x) + deg(y) > 4`, so after ordering `deg(x) ≥ 3` and `deg(y) ≥ 2`, a
     shortest internally-disjoint `(N(x) \ {y})`-`(N(y) \ {x})`-path `p` in `G''`
     (`TreeParityJoin.Connected.exists_shortest_path_between_sets_avoiding`) and an alternating red
     independent set `R₀` (`Preparations.exists_isIndepSet_between_connected_alternating`) reduce
     the problem to `EvenBlueCases` (`Even |B|`) or `OddBlueCases` (`Odd |B|`).
2. **Main Theorem 1 (`one_two_three_conjecture`, `one_two_three_conjecture_iff`,
   `exists_edgeWeighting_sum_neighborFinset`)**: every finite simple graph `G` without isolated
   edges (`G.HasNoIsolatedEdge`, i.e., without connected components isomorphic to `K₂`) admits a
   vertex-coloring `{1, 2, 3}`-edge-weighting (`G.HasVertexColoringWeighting 3`), deduced from the
   connected `≥ 3` theorem via component lifting
   (`SimpleGraph.hasVertexColoringWeighting_of_connected_ge_three`).
3. **Concrete `[Nontrivial]` witnesses**: connected non-bipartite `K₄`, disconnected multi-component
   `K₁ ⊕ P₃ ⊕ K₃`, and sharpness on disconnected `K₂ ⊕ K₃`.
-/

public section

namespace Papers.arxiv_2303_02611

open SimpleGraph

/-! ### 1. Connected Reduction and General Main Theorem -/

section MainTheorem

private lemma walk_getVert_transfer {V : Type*} {G H : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) (i : ℕ) :
    (p.transfer H hp).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil => simp
  | cons hadj q ih =>
    cases i with
    | zero => simp
    | succ k => simp only [Walk.transfer]; exact ih _ k

private lemma two_le_ncard_of_connected_no_deg_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V)
    (hno1 : ¬ ∃ x : V, (G.neighborSet x).ncard = 1) (v : V) :
    2 ≤ (G.neighborSet v).ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  have hpos : 0 < (G.neighborSet v).ncard := by
    cases p with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hvu _ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hvu⟩
  have hne1 : (G.neighborSet v).ncard ≠ 1 := fun h ↦ hno1 ⟨v, h⟩
  omega

private theorem exists_edgeWeighting_of_connected_compl_pair_three_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (hconn'' : (G.induce ({x, y}ᶜ : Set V)).Connected)
    (hx3 : 3 ≤ (G.neighborSet x).ncard) (hy2 : 2 ≤ (G.neighborSet y).ncard) :
    G.HasVertexColoringWeighting 3 := by
  classical
  let V'' : Set V := ({x, y}ᶜ : Set V)
  let G'' : SimpleGraph V'' := G.induce V''
  let A : Set V'' := Subtype.val ⁻¹' (G.neighborSet x \ {y})
  let B_nbr : Set V'' := Subtype.val ⁻¹' (G.neighborSet y \ {x})
  have hA : A.Nonempty := by
    have hdiff_ne : (G.neighborSet x \ {y}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hle := Set.ncard_le_ncard hemp (Set.toFinite _)
      rw [Set.ncard_singleton] at hle
      omega
    obtain ⟨a, haN, hay⟩ := hdiff_ne
    have haV'' : a ∈ V'' := not_or.mpr ⟨haN.ne.symm, hay⟩
    exact ⟨⟨a, haV''⟩, haN, hay⟩
  have hB_nbr : B_nbr.Nonempty := by
    have hdiff_ne : (G.neighborSet y \ {x}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hle := Set.ncard_le_ncard hemp (Set.toFinite _)
      rw [Set.ncard_singleton] at hle
      omega
    obtain ⟨b, hbN, hbx⟩ := hdiff_ne
    have hbV'' : b ∈ V'' := not_or.mpr ⟨hbx, hbN.ne.symm⟩
    exact ⟨⟨b, hbV''⟩, hbN, hbx⟩
  obtain ⟨z_x'', hz_x''A, z_y'', hz_y''B, p'', hp''_path, hp''_dist, _, hp''_avoid, _⟩ :=
    hconn''.exists_shortest_path_between_sets_avoiding hA hB_nbr
  obtain ⟨R₀, hR₀_ind, hR₀_conn, halt⟩ :=
    exists_isIndepSet_between_connected_alternating hconn'' p'' hp''_dist false
  let R : Set V := Subtype.val '' R₀
  let B : Set V := Subtype.val '' R₀ᶜ
  have hR_sub : R ⊆ V'' := Subtype.coe_image_subset V'' R₀
  have hB_sub : B ⊆ V'' := Subtype.coe_image_subset V'' R₀ᶜ
  have hRB_sub : R ∪ B ⊆ V'' := Set.union_subset hR_sub hB_sub
  have hpreR : Subtype.val ⁻¹' R = R₀ := Set.preimage_image_eq R₀ Subtype.val_injective
  have hpreB : Subtype.val ⁻¹' B = R₀ᶜ := Set.preimage_image_eq R₀ᶜ Subtype.val_injective
  have hdisj : Disjoint R B := Set.disjoint_left.mpr fun _ ⟨u, hu, he1⟩ ⟨v, hv, he2⟩ ↦
    hv (Subtype.ext (he2.trans he1.symm) ▸ hu)
  have hunion : R ∪ B = V'' := by
    ext v
    refine ⟨fun h ↦ hRB_sub h, fun hv ↦ ?_⟩
    by_cases hvR : (⟨v, hv⟩ : V'') ∈ R₀
    · exact Or.inl ⟨⟨v, hv⟩, hvR, rfl⟩
    · exact Or.inr ⟨⟨v, hv⟩, hvR, rfl⟩
  have hR_indep : G.IsIndepSet R := fun _ ⟨u, hu, he1⟩ _ ⟨v, hv, he2⟩ huv ↦ by
    subst he1; subst he2
    exact hR₀_ind hu hv fun h ↦ huv (congrArg Subtype.val h)
  have hRB_conn : ((G.between R B).induce V'').Connected :=
    (induceBetweenIso G V'' R B).connected_iff.mp (by rwa [hpreR, hpreB])
  have hz_x''_not_R₀ : z_x'' ∉ R₀ := by
    have h0 := halt 0 (Nat.zero_le p''.length)
    rw [Walk.getVert_zero] at h0
    intro hmem
    have hev := h0.mp hmem
    simp at hev
  have hz_x : z_x''.1 ∈ G.neighborSet x ∩ B := ⟨hz_x''A.1, z_x'', hz_x''_not_R₀, rfl⟩
  by_cases hBeven : Even B.ncard
  · have hRB : IsGoodRBPartition G'' (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) :=
      (isGoodRBPartition_induce_iff hR_sub hB_sub).mpr
        ⟨hdisj, hunion, hR_indep, hRB_conn, hBeven⟩
    exact exists_edgeWeighting_of_even_blue hxy hx3 hy2 hRB_sub hRB hz_x
  · have hB_odd : Odd B.ncard := Nat.not_even_iff_odd.mp hBeven
    let H : SimpleGraph V'' := G''.between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)
    have hp''_edges : ∀ e ∈ p''.edges, e ∈ H.edgeSet := by
      dsimp only [H]; rw [hpreR, hpreB]
      exact edges_subset_between_of_alternating halt
    let p : H.Walk z_x'' z_y'' := p''.transfer H hp''_edges
    have hp_path : p.IsPath := hp''_path.transfer hp''_edges
    have hp_avoid : ∀ i : ℕ, 0 < i → i < p.length →
        ¬ G.Adj x (p.getVert i).1 ∧ ¬ G.Adj y (p.getVert i).1 := by
      intro i hi0 hil
      rw [Walk.length_transfer] at hil
      rw [walk_getVert_transfer p'' hp''_edges i]
      have hnot := hp''_avoid i hi0 hil
      refine ⟨fun hadj ↦ hnot (Or.inl ⟨hadj, fun hy_eq ↦ ?_⟩),
        fun hadj ↦ hnot (Or.inr ⟨hadj, fun hx_eq ↦ ?_⟩)⟩
      · exact (p''.getVert i).2 (Or.inr hy_eq)
      · exact (p''.getVert i).2 (Or.inl hx_eq)
    exact exists_edgeWeighting_of_odd_blue hxy R B hdisj hunion hR_indep hRB_conn hB_odd
      hz_x ⟨hz_y''B.1, z_y''.2⟩ p hp_path hp_avoid

/-- **Connected reduction (, Section 3):** every finite connected simple graph
on at least `3` vertices admits a vertex-coloring `3`-edge-weighting. -/
theorem exists_edgeWeighting_of_connected_three_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    G.HasVertexColoringWeighting 3 := by
  by_cases hdeg1 : ∃ x : V, (G.neighborSet x).ncard = 1
  · exact exists_edgeWeighting_of_deg_one hG hcard hdeg1
  · have hmin2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard :=
      two_le_ncard_of_connected_no_deg_one hG hcard hdeg1
    obtain ⟨x, y, hxy, _, hconn''⟩ := exists_adj_induce_compl_pair_connected hG hmin2
    by_cases h22 : (G.neighborSet x).ncard = 2 ∧ (G.neighborSet y).ncard = 2
    · exact exists_edgeWeighting_of_pair_deg_two hxy hconn'' h22.1 h22.2
    · have hx2 := hmin2 x
      have hy2 := hmin2 y
      by_cases hx3 : 3 ≤ (G.neighborSet x).ncard
      · exact exists_edgeWeighting_of_connected_compl_pair_three_le hxy hconn'' hx3 hy2
      · have hy3 : 3 ≤ (G.neighborSet y).ncard := by omega
        have hconn''_symm : (G.induce ({y, x}ᶜ : Set V)).Connected := by
          rwa [Set.pair_comm]
        exact exists_edgeWeighting_of_connected_compl_pair_three_le hxy.symm hconn''_symm hy3 hx2

/-- **`[Fintype V]` corollary of `exists_edgeWeighting_of_connected_three_le`.** -/
theorem exists_edgeWeighting_of_connected_three_le_fintype {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.HasVertexColoringWeighting 3 :=
  exists_edgeWeighting_of_connected_three_le hG (by rwa [Nat.card_eq_fintype_card])

/-- **Theorem 1 (, Keusch 2024 — Solution to the 1-2-3 Conjecture):**
every finite simple graph `G` without isolated edges (`G.HasNoIsolatedEdge`, equivalently without
connected components isomorphic to `K₂`) admits a vertex-coloring `3`-edge-weighting. -/
theorem one_two_three_conjecture {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : G.HasNoIsolatedEdge) :
    G.HasVertexColoringWeighting 3 :=
  G.hasVertexColoringWeighting_of_connected_ge_three hno fun C hC ↦
    exists_edgeWeighting_of_connected_three_le
      (C.maximal_connected_induce_supp).1 (by simpa using hC)

/-- **Characterization of vertex-coloring `3`-edge-weightability:** a finite simple graph `G`
admits a vertex-coloring `3`-edge-weighting if and only if `G` has no isolated edge (`K₂`
component). -/
theorem one_two_three_conjecture_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.HasVertexColoringWeighting 3 ↔ G.HasNoIsolatedEdge :=
  ⟨HasVertexColoringWeighting.hasNoIsolatedEdge, one_two_three_conjecture⟩

/-- **Explicit neighborhood-sum form of Theorem 1:**
if no connected component of a finite simple graph `G` is isomorphic to `completeGraph (Fin 2)`,
there exists an edge weighting `ω : G.edgeSet → {1, 2, 3}` such that adjacent vertices receive
distinct sums of incident edge weights over their neighborhoods. -/
theorem exists_edgeWeighting_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoK2 : ∀ C : G.ConnectedComponent,
      ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin 2))) :
    ∃ ω : G.EdgeLabeling ℕ, (∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ 3) ∧
      ∀ ⦃v w : V⦄, G.Adj v w →
        (∑ u ∈ (G.neighborFinset v).attach,
          ω ⟨s(v, u.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u.1).mp u.2)⟩) ≠
        (∑ u ∈ (G.neighborFinset w).attach,
          ω ⟨s(w, u.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset w u.1).mp u.2)⟩) := by
  have hno : G.HasNoIsolatedEdge :=
    hasNoIsolatedEdge_iff_forall_component_not_iso_completeGraph_fin2.mpr hnoK2
  obtain ⟨ω, hbdd, hcol⟩ :=
    hasVertexColoringWeighting_iff_inducedWeight.mp (one_two_three_conjecture hno)
  refine ⟨ω, fun e ↦ ⟨hbdd.one_le e, hbdd.le e⟩, fun v w hvw ↦ ?_⟩
  rw [← G.inducedWeight_eq_sum_neighborFinset ω v, ← G.inducedWeight_eq_sum_neighborFinset ω w]
  exact hcol hvw

end MainTheorem

/-! ### 2. Concrete `[Nontrivial]` and Multi-Component Witnesses -/

section Witnesses

/-- Concrete connected non-bipartite witness: `K₄ = (⊤ : SimpleGraph (Fin 4))` admits a
vertex-coloring `3`-edge-weighting. -/
theorem hasVertexColoringWeighting_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).HasVertexColoringWeighting 3 :=
  exists_edgeWeighting_of_connected_three_le_fintype connected_top (by decide)

/-- Concrete disconnected multi-component witness: the disjoint union `K₁ ⊕ P₃ ⊕ K₃` has no
isolated edge and hence admits a vertex-coloring `3`-edge-weighting by `one_two_three_conjecture`.
-/
theorem hasVertexColoringWeighting_k1_sum_p3_sum_k3 :
    ((⊥ : SimpleGraph (Fin 1)) ⊕g
      (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3)))).HasVertexColoringWeighting 3 := by
  refine one_two_three_conjecture ?_
  rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  rintro (u | u | u) (v | v | v) huv
  · simp [sum_adj] at huv
  · simp [sum_adj] at huv
  · simp [sum_adj] at huv
  · simp [sum_adj] at huv
  · rw [sum_adj_inr, sum_adj_inl] at huv
    rcases (hasNoIsolatedEdge_iff_forall_adj_exists_other_adj _).mp
      hasNoIsolatedEdge_pathGraph_three u v huv with ⟨w, hwv, huw⟩ | ⟨w, hwu, hvw⟩
    · exact Or.inl ⟨Sum.inr (Sum.inl w), by simp [hwv], by rwa [sum_adj_inr, sum_adj_inl]⟩
    · exact Or.inr ⟨Sum.inr (Sum.inl w), by simp [hwu], by rwa [sum_adj_inr, sum_adj_inl]⟩
  · simp [sum_adj] at huv
  · simp [sum_adj] at huv
  · simp [sum_adj] at huv
  · rw [sum_adj_inr, sum_adj_inr] at huv
    rcases (hasNoIsolatedEdge_iff_forall_adj_exists_other_adj _).mp
      hasNoIsolatedEdge_top_fin_three u v huv with ⟨w, hwv, huw⟩ | ⟨w, hwu, hvw⟩
    · exact Or.inl ⟨Sum.inr (Sum.inr w), by simp [hwv], by rwa [sum_adj_inr, sum_adj_inr]⟩
    · exact Or.inr ⟨Sum.inr (Sum.inr w), by simp [hwu], by rwa [sum_adj_inr, sum_adj_inr]⟩

/-- Concrete sharpness witness on a disconnected graph: `K₂ ⊕ K₃` contains an isolated edge and
therefore fails `HasVertexColoringWeighting 3` (by `one_two_three_conjecture_iff`). -/
theorem not_hasVertexColoringWeighting_k2_sum_k3 :
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g
      (⊤ : SimpleGraph (Fin 3))).HasVertexColoringWeighting 3 := by
  rw [one_two_three_conjecture_iff, hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  intro h
  rcases h (Sum.inl 0) (Sum.inl 1) (by rw [sum_adj_inl]; decide) with
    ⟨w, hw1, h0w⟩ | ⟨w, hw0, h1w⟩
  · rcases w with w | w
    · fin_cases w <;> simp_all
    · simp [sum_adj] at h0w
  · rcases w with w | w
    · fin_cases w <;> simp_all
    · simp [sum_adj] at h1w

end Witnesses

end Papers.arxiv_2303_02611
