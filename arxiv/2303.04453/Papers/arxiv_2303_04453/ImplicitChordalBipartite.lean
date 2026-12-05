module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453,
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_04453.ImplicitOneSided

import PaperLib.Combinatorics.HereditaryGraph.ChordalBipartiteSpeed
import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_04453.Preliminaries

/-!
# Implicit Representation for $S_{2,2,2}$-Free Chordal Bipartite Graphs

This module formalizes the first part of Subsection 4.3 (*Subclasses of chordal bipartite graphs*,
`main.tex` lines 940–971) of Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, and
Viktor Zamaraev, *Graph parameters, implicit representations and factorial properties*
(`arXiv:2303.04453`), together with shared BFS distance-layer helpers reused in
`Papers.arxiv_2303_04453.LinkedChainUnicyclic`.

All proofs in this module—including `not_hasAtMostFactorialSpeed_s222Free_bipartite`,
`not_admitsImplicitRepresentation_s222Free_bipartite`, and `thm_s222_free_chordal_bipartite` (via
`SimpleGraph.admitsImplicitRepresentation_bipartite_matching_free_cycleSix_free`)—rely exclusively
on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Papers.arxiv_2303_04453.exists_adj_dist_pred_of_reachable_ne`: BFS predecessor witness along
  distances in connected graphs.

## Main results

- `Papers.arxiv_2303_04453.not_adj_of_dist_diff_gt_one`,
  `Papers.arxiv_2303_04453.isChainGraph_bfsLayerSet_one_of_not_isP5Center`: reusable BFS
  distance-layer helpers for connected bipartite graphs.
- `Papers.arxiv_2303_04453.not_hasAtMostFactorialSpeed_s222Free_bipartite`,
  `Papers.arxiv_2303_04453.not_admitsImplicitRepresentation_s222Free_bipartite`: without
  chordality, $S_{2,2,2}$-free bipartite graphs are superfactorial (`main.tex` lines 942–943).
- `Papers.arxiv_2303_04453.thm_s222_free_chordal_bipartite`: $S_{2,2,2}$-free chordal bipartite
  graphs admit an implicit representation (`main.tex` lines 946–970).
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

section S222FreeChordalBipartite

/-- Every vertex `u ≠ r` reachable from `r` has a neighbor `p` one BFS step closer to `r`. -/
theorem exists_adj_dist_pred_of_reachable_ne {V : Type*} {G : SimpleGraph V} {r u : V}
    (hr : G.Reachable r u) (hne : u ≠ r) :
    ∃ p : V, G.Adj p u ∧ G.dist r p + 1 = G.dist r u := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hrev_len : w.reverse.length = G.dist r u := by simp [hw]
  rcases hrev : w.reverse with _ | @⟨_, p, _, hadj, rest⟩
  · exact absurd (Walk.eq_of_length_eq_zero (by simp [hrev] : w.reverse.length = 0)) hne
  · simp only [hrev, Walk.length_cons] at hrev_len
    obtain ⟨wp, hwp⟩ := rest.reverse.reachable.exists_walk_length_eq_dist
    have hle1 : G.dist r p ≤ rest.length := by simpa using G.dist_le rest.reverse
    have hle2 : G.dist r u ≤ G.dist r p + 1 :=
      (G.dist_le (wp.concat hadj.symm)).trans (by simp [hwp])
    exact ⟨p, hadj.symm, by omega⟩

/-- Two vertices whose distances from `v` in a connected graph differ by at least `2` cannot be
adjacent. -/
theorem not_adj_of_dist_diff_gt_one {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v x y : V) (hdiff : G.dist v x + 1 < G.dist v y) :
    ¬ G.Adj x y := fun hadj ↦ by
  obtain ⟨wx, hwx⟩ := (hconn.preconnected v x).exists_walk_length_eq_dist
  have hle := G.dist_le (wx.concat hadj)
  rw [Walk.length_concat, hwx] at hle
  omega

/-- If `v` is not the center of an induced $P_5$ in a connected bipartite graph `G`, then
the layer subgraph on `bfsLayerSet G v i` for `i.1 = 1` is a chain graph. -/
theorem isChainGraph_bfsLayerSet_one_of_not_isP5Center {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) {v : V}
    (hv : ¬ G.IsP5Center v) (i : Fin (Nat.card V)) (hi1 : i.1 = 1) :
    (G.induce (bfsLayerSet G v i)).IsChainGraph := by
  let S := G.neighborSet v ∪ {u : V | u ≠ v ∧ ∃ b ∈ G.neighborSet v, G.Adj b u}
  have hS_chain : (G.induce S).IsChainGraph :=
    hbip.isChainGraph_sphere_one_two_of_not_isP5Center hv
  have hsub : bfsLayerSet G v i ⊆ S := fun z hz ↦ by
    rw [mem_bfsLayerSet, hi1] at hz
    rcases hz with hd1 | hd2
    · exact Or.inl (G.dist_eq_one_iff_adj.mp hd1)
    · refine Or.inr ⟨fun hzv ↦ by rw [hzv, G.dist_self] at hd2; omega, ?_⟩
      obtain ⟨b, hbz, hdb⟩ := exists_adj_dist_pred_of_reachable_ne (hconn.preconnected v z)
        (fun hzv ↦ by rw [hzv, G.dist_self] at hd2; omega)
      exact ⟨b, G.dist_eq_one_iff_adj.mp (by omega), hbz⟩
  exact hS_chain.of_embedding
    ⟨⟨fun z ↦ ⟨z.1, hsub z.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩

/-- **Superfactoriality of $S_{2,2,2}$-free bipartite graphs (`main.tex` lines 942–943)**:
without chordality, the class of $S_{2,2,2}$-free bipartite graphs does not have at most factorial
speed of growth. -/
theorem not_hasAtMostFactorialSpeed_s222Free_bipartite :
    ¬ HasAtMostFactorialSpeed
        (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (subdividedThreeStar 2 2 2)) := by
  refine not_hasAtMostFactorialSpeed_bipartiteFree_of_forall_bipartiteCompl_not_isAcyclic
    fun A B hbip huniv hacyc ↦ ?_
  let H := subdividedThreeStar 2 2 2
  let c₀ : Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2) := none
  let u₀ : Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2) := some (.inl 0)
  let u₁ : Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2) := some (.inr (.inl 0))
  let u₂ : Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2) := some (.inr (.inr 0))
  let w₀ : Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2) := some (.inl 1)
  let w₁ : Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2) := some (.inr (.inl 1))
  let w₂ : Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2) := some (.inr (.inr 1))
  have adj_c : H.Adj c₀ u₀ ∧ H.Adj c₀ u₁ ∧ H.Adj c₀ u₂ := by decide
  have adj_w : H.Adj u₀ w₀ ∧ H.Adj u₁ w₁ ∧ H.Adj u₂ w₂ := by decide
  let K := (BipartiteGraph.betweenParts H A B).compl.toSimpleGraph
  have build_c6 : ∀ {P Q : Set (Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2))}
      (_ : (BipartiteGraph.betweenParts H P Q).compl.toSimpleGraph ↪g K)
      (_ : w₀ ∈ P) (_ : w₁ ∈ P) (_ : w₂ ∈ P)
      (_ : u₀ ∈ Q) (_ : u₁ ∈ Q) (_ : u₂ ∈ Q), False := by
    intro P Q hPQ hw₀P hw₁P hw₂P hu₀Q hu₁Q hu₂Q
    let g : Fin 6 → P ⊕ Q
      | 0 => .inl ⟨w₀, hw₀P⟩ | 1 => .inr ⟨u₁, hu₁Q⟩
      | 2 => .inl ⟨w₂, hw₂P⟩ | 3 => .inr ⟨u₀, hu₀Q⟩
      | 4 => .inl ⟨w₁, hw₁P⟩ | 5 => .inr ⟨u₂, hu₂Q⟩
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [g, w₀, w₁, w₂, u₀, u₁, u₂] at hij <;>
        first | rfl | cases hij
    have hg_rel : ∀ {i j : Fin 6},
        (BipartiteGraph.betweenParts H P Q).compl.toSimpleGraph.Adj (g i) (g j) ↔
          (cycleGraph 6).Adj i j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [g, H, w₀, w₁, w₂, u₀, u₁, u₂, BipartiteGraph.toSimpleGraph_adj_inl_inr,
          BipartiteGraph.toSimpleGraph_adj_inr_inl, BipartiteGraph.toSimpleGraph_adj_inl_inl,
          BipartiteGraph.toSimpleGraph_adj_inr_inr, BipartiteGraph.compl_adj,
          BipartiteGraph.betweenParts_adj] <;> decide
    let emb6 : cycleGraph 6 ↪g K := hPQ.comp ⟨⟨g, hg_inj⟩, hg_rel⟩
    exact (hacyc.embedding emb6) (cycleGraph.cycle 3) cycleGraph.isCycle_cycle
  rcases (Set.mem_union c₀ A B).mp (huniv ▸ Set.mem_univ c₀) with hcA | hcB
  · have hu₀B : u₀ ∈ B := hbip.mem_of_mem_adj hcA adj_c.1
    have hu₁B : u₁ ∈ B := hbip.mem_of_mem_adj hcA adj_c.2.1
    have hu₂B : u₂ ∈ B := hbip.mem_of_mem_adj hcA adj_c.2.2
    exact build_c6 Embedding.refl
      (hbip.symm.mem_of_mem_adj hu₀B adj_w.1)
      (hbip.symm.mem_of_mem_adj hu₁B adj_w.2.1)
      (hbip.symm.mem_of_mem_adj hu₂B adj_w.2.2) hu₀B hu₁B hu₂B
  · have hu₀A : u₀ ∈ A := hbip.symm.mem_of_mem_adj hcB adj_c.1
    have hu₁A : u₁ ∈ A := hbip.symm.mem_of_mem_adj hcB adj_c.2.1
    have hu₂A : u₂ ∈ A := hbip.symm.mem_of_mem_adj hcB adj_c.2.2
    let swapEmb : (BipartiteGraph.betweenParts H B A).compl.toSimpleGraph ↪g K :=
      { toEmbedding := (Equiv.sumComm B A).toEmbedding
        map_rel_iff' := by
          rintro (b | a) (b' | a') <;>
            simp [K, BipartiteGraph.toSimpleGraph_adj_inl_inr,
              BipartiteGraph.toSimpleGraph_adj_inr_inl, BipartiteGraph.toSimpleGraph_adj_inl_inl,
              BipartiteGraph.toSimpleGraph_adj_inr_inr, BipartiteGraph.compl_adj,
              BipartiteGraph.betweenParts_adj, H.adj_comm] }
    exact build_c6 swapEmb
      (hbip.mem_of_mem_adj hu₀A adj_w.1)
      (hbip.mem_of_mem_adj hu₁A adj_w.2.1)
      (hbip.mem_of_mem_adj hu₂A adj_w.2.2) hu₀A hu₁A hu₂A

/-- Without chordality, $S_{2,2,2}$-free bipartite graphs do not admit an implicit
representation (`main.tex` lines 942–943). -/
theorem not_admitsImplicitRepresentation_s222Free_bipartite :
    ¬ AdmitsImplicitRepresentation
        (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (subdividedThreeStar 2 2 2)) :=
  fun h ↦ not_hasAtMostFactorialSpeed_s222Free_bipartite h.hasAtMostFactorialSpeed

private lemma not_isInducedSubgraphFree_s222_of_bipartite {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) (hdisj : Disjoint A B)
    {c u₀ u₁ u₂ w₀ w₁ w₂ : V}
    (hc : c ∈ A) (hw₀ : w₀ ∈ A) (hw₁ : w₁ ∈ A) (hw₂ : w₂ ∈ A)
    (hu₀ : u₀ ∈ B) (hu₁ : u₁ ∈ B) (hu₂ : u₂ ∈ B)
    (hne_cw₀ : c ≠ w₀) (hne_cw₁ : c ≠ w₁) (hne_cw₂ : c ≠ w₂)
    (hne_w₀₁ : w₀ ≠ w₁) (hne_w₀₂ : w₀ ≠ w₂) (hne_w₁₂ : w₁ ≠ w₂)
    (hne_u₀₁ : u₀ ≠ u₁) (hne_u₀₂ : u₀ ≠ u₂) (hne_u₁₂ : u₁ ≠ u₂)
    (hadj_cu₀ : G.Adj c u₀) (hadj_cu₁ : G.Adj c u₁) (hadj_cu₂ : G.Adj c u₂)
    (hadj_u₀w₀ : G.Adj u₀ w₀) (hadj_u₁w₁ : G.Adj u₁ w₁) (hadj_u₂w₂ : G.Adj u₂ w₂)
    (hn_u₀w₁ : ¬ G.Adj u₀ w₁) (hn_u₀w₂ : ¬ G.Adj u₀ w₂)
    (hn_u₁w₀ : ¬ G.Adj u₁ w₀) (hn_u₁w₂ : ¬ G.Adj u₁ w₂)
    (hn_u₂w₀ : ¬ G.Adj u₂ w₀) (hn_u₂w₁ : ¬ G.Adj u₂ w₁) :
    ¬ G.IsInducedSubgraphFree (subdividedThreeStar 2 2 2) := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff]
  let g : Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2) → V
    | none => c
    | some (.inl 0) => u₀ | some (.inl 1) => w₀
    | some (.inr (.inl 0)) => u₁ | some (.inr (.inl 1)) => w₁
    | some (.inr (.inr 0)) => u₂ | some (.inr (.inr 1)) => w₂
  have hAB_ne : ∀ {x y : V}, x ∈ A → y ∈ B → x ≠ y :=
    fun hx hy heq ↦ Set.disjoint_left.mp hdisj hx (heq ▸ hy)
  have hA_nadj : ∀ {x y : V}, x ∈ A → y ∈ A → ¬ G.Adj x y := fun hx hy hadj ↦
    hA hx hy (G.ne_of_adj hadj) hadj
  have hB_nadj : ∀ {x y : V}, x ∈ B → y ∈ B → ¬ G.Adj x y := fun hx hy hadj ↦
    hB hx hy (G.ne_of_adj hadj) hadj
  refine ⟨⟨⟨g, fun x y hxy ↦ ?_⟩, fun {x y} ↦ ?_⟩⟩
  · rcases x with _ | (i | i | i) <;> (try fin_cases i) <;>
      rcases y with _ | (j | j | j) <;> (try fin_cases j) <;>
      dsimp [g] at hxy <;>
      first | rfl
            | exact (hne_cw₀ hxy).elim | exact (hne_cw₀ hxy.symm).elim
            | exact (hne_cw₁ hxy).elim | exact (hne_cw₁ hxy.symm).elim
            | exact (hne_cw₂ hxy).elim | exact (hne_cw₂ hxy.symm).elim
            | exact (hne_w₀₁ hxy).elim | exact (hne_w₀₁ hxy.symm).elim
            | exact (hne_w₀₂ hxy).elim | exact (hne_w₀₂ hxy.symm).elim
            | exact (hne_w₁₂ hxy).elim | exact (hne_w₁₂ hxy.symm).elim
            | exact (hne_u₀₁ hxy).elim | exact (hne_u₀₁ hxy.symm).elim
            | exact (hne_u₀₂ hxy).elim | exact (hne_u₀₂ hxy.symm).elim
            | exact (hne_u₁₂ hxy).elim | exact (hne_u₁₂ hxy.symm).elim
            | exact (hAB_ne hc hu₀ hxy).elim | exact (hAB_ne hc hu₀ hxy.symm).elim
            | exact (hAB_ne hc hu₁ hxy).elim | exact (hAB_ne hc hu₁ hxy.symm).elim
            | exact (hAB_ne hc hu₂ hxy).elim | exact (hAB_ne hc hu₂ hxy.symm).elim
            | exact (hAB_ne hw₀ hu₀ hxy).elim | exact (hAB_ne hw₀ hu₀ hxy.symm).elim
            | exact (hAB_ne hw₀ hu₁ hxy).elim | exact (hAB_ne hw₀ hu₁ hxy.symm).elim
            | exact (hAB_ne hw₀ hu₂ hxy).elim | exact (hAB_ne hw₀ hu₂ hxy.symm).elim
            | exact (hAB_ne hw₁ hu₀ hxy).elim | exact (hAB_ne hw₁ hu₀ hxy.symm).elim
            | exact (hAB_ne hw₁ hu₁ hxy).elim | exact (hAB_ne hw₁ hu₁ hxy.symm).elim
            | exact (hAB_ne hw₁ hu₂ hxy).elim | exact (hAB_ne hw₁ hu₂ hxy.symm).elim
            | exact (hAB_ne hw₂ hu₀ hxy).elim | exact (hAB_ne hw₂ hu₀ hxy.symm).elim
            | exact (hAB_ne hw₂ hu₁ hxy).elim | exact (hAB_ne hw₂ hu₁ hxy.symm).elim
            | exact (hAB_ne hw₂ hu₂ hxy).elim | exact (hAB_ne hw₂ hu₂ hxy.symm).elim
  · change G.Adj (g x) (g y) ↔ (subdividedThreeStar 2 2 2).Adj x y
    rcases x with _ | (i | i | i) <;> (try fin_cases i) <;>
      rcases y with _ | (j | j | j) <;> (try fin_cases j) <;>
      dsimp [g] <;>
      first | exact iff_of_true hadj_cu₀ (by decide)
            | exact iff_of_true hadj_cu₀.symm (by decide)
            | exact iff_of_true hadj_cu₁ (by decide)
            | exact iff_of_true hadj_cu₁.symm (by decide)
            | exact iff_of_true hadj_cu₂ (by decide)
            | exact iff_of_true hadj_cu₂.symm (by decide)
            | exact iff_of_true hadj_u₀w₀ (by decide)
            | exact iff_of_true hadj_u₀w₀.symm (by decide)
            | exact iff_of_true hadj_u₁w₁ (by decide)
            | exact iff_of_true hadj_u₁w₁.symm (by decide)
            | exact iff_of_true hadj_u₂w₂ (by decide)
            | exact iff_of_true hadj_u₂w₂.symm (by decide)
            | exact iff_of_false hn_u₀w₁ (by decide)
            | exact iff_of_false (mt Adj.symm hn_u₀w₁) (by decide)
            | exact iff_of_false hn_u₀w₂ (by decide)
            | exact iff_of_false (mt Adj.symm hn_u₀w₂) (by decide)
            | exact iff_of_false hn_u₁w₀ (by decide)
            | exact iff_of_false (mt Adj.symm hn_u₁w₀) (by decide)
            | exact iff_of_false hn_u₁w₂ (by decide)
            | exact iff_of_false (mt Adj.symm hn_u₁w₂) (by decide)
            | exact iff_of_false hn_u₂w₀ (by decide)
            | exact iff_of_false (mt Adj.symm hn_u₂w₀) (by decide)
            | exact iff_of_false hn_u₂w₁ (by decide)
            | exact iff_of_false (mt Adj.symm hn_u₂w₁) (by decide)
            | exact iff_of_false (hA_nadj hc hc) (by decide)
            | exact iff_of_false (hA_nadj hc hw₀) (by decide)
            | exact iff_of_false (hA_nadj hw₀ hc) (by decide)
            | exact iff_of_false (hA_nadj hc hw₁) (by decide)
            | exact iff_of_false (hA_nadj hw₁ hc) (by decide)
            | exact iff_of_false (hA_nadj hc hw₂) (by decide)
            | exact iff_of_false (hA_nadj hw₂ hc) (by decide)
            | exact iff_of_false (hA_nadj hw₀ hw₀) (by decide)
            | exact iff_of_false (hA_nadj hw₀ hw₁) (by decide)
            | exact iff_of_false (hA_nadj hw₁ hw₀) (by decide)
            | exact iff_of_false (hA_nadj hw₀ hw₂) (by decide)
            | exact iff_of_false (hA_nadj hw₂ hw₀) (by decide)
            | exact iff_of_false (hA_nadj hw₁ hw₁) (by decide)
            | exact iff_of_false (hA_nadj hw₁ hw₂) (by decide)
            | exact iff_of_false (hA_nadj hw₂ hw₁) (by decide)
            | exact iff_of_false (hA_nadj hw₂ hw₂) (by decide)
            | exact iff_of_false (hB_nadj hu₀ hu₀) (by decide)
            | exact iff_of_false (hB_nadj hu₀ hu₁) (by decide)
            | exact iff_of_false (hB_nadj hu₁ hu₀) (by decide)
            | exact iff_of_false (hB_nadj hu₀ hu₂) (by decide)
            | exact iff_of_false (hB_nadj hu₂ hu₀) (by decide)
            | exact iff_of_false (hB_nadj hu₁ hu₁) (by decide)
            | exact iff_of_false (hB_nadj hu₁ hu₂) (by decide)
            | exact iff_of_false (hB_nadj hu₂ hu₁) (by decide)
            | exact iff_of_false (hB_nadj hu₂ hu₂) (by decide)

private lemma isInducedSubgraphFree_starForest_three_one_bfsLayer {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcb : G.IsChordalBipartite)
    (hs222 : G.IsInducedSubgraphFree (subdividedThreeStar 2 2 2))
    {v : V} (hv_max : ∀ z : V, (G.neighborSet z).ncard ≤ (G.neighborSet v).ncard) (k : ℕ) :
    (G.induce {z : V | G.dist v z = k ∨ G.dist v z = k + 1}).IsInducedSubgraphFree
      (starForest 3 1) := by
  classical
  let EvenP : Set V := {z | G.dist v z % 2 = 0}
  let OddP : Set V := {z | G.dist v z % 2 = 1}
  have hEven_ind : G.IsIndepSet EvenP := fun _ hx _ hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite (hx.trans hy.symm)
  have hOdd_ind : G.IsIndepSet OddP := fun _ hx _ hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite (hx.trans hy.symm)
  have hEO_disj : Disjoint EvenP OddP := Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    simp only [EvenP, OddP, Set.mem_ofPred_eq] at h0 h1; omega
  let P_par : ℕ → Set V := fun m ↦ if m % 2 = 0 then EvenP else OddP
  have hP_ind : ∀ m, G.IsIndepSet (P_par m) := fun m ↦ by
    dsimp only [P_par]; split_ifs <;> assumption
  have hP_disj : ∀ m, Disjoint (P_par m) (P_par (m + 1)) := fun m ↦ by
    dsimp only [P_par]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]; exact hEO_disj
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte]; exact hEO_disj.symm
  have mem_P : ∀ {z : V} {m : ℕ}, G.dist v z % 2 = m % 2 → z ∈ P_par m := fun {z m} hm ↦ by
    dsimp only [P_par]
    split_ifs with he
    · change G.dist v z % 2 = 0; omega
    · change G.dist v z % 2 = 1; omega
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun φ ↦ ?_⟩
    have edge_r : ∀ r : Fin 3, G.Adj (φ (r, none)).1 (φ (r, some 0)).1 := fun r ↦
      φ.map_rel_iff.mpr ((starForest_adj 3 1 _ _).mpr ⟨rfl, optionStarGraph_adj_none_some 1 0⟩)
    let a : Fin 3 → V := fun r ↦
      if G.dist v (φ (r, none)).1 = k then (φ (r, none)).1 else (φ (r, some 0)).1
    let b : Fin 3 → V := fun r ↦
      if G.dist v (φ (r, none)).1 = k then (φ (r, some 0)).1 else (φ (r, none)).1
    have hab_dist : ∀ r : Fin 3, G.dist v (a r) = k ∧ G.dist v (b r) = k + 1 := fun r ↦ by
      have hadj := edge_r r
      rcases (φ (r, none)).2 with hn0 | hn1 <;> rcases (φ (r, some 0)).2 with hs0 | hs1
      · exact False.elim (not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
          (by rw [hn0, hs0]) hadj)
      · simp [a, b, hn0, hs1]
      · simp [a, b, hs0, hn1]
      · exact False.elim (not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
          (by rw [hn1, hs1]) hadj)
    have ha_inj : ∀ {r₁ r₂ : Fin 3}, r₁ ≠ r₂ → a r₁ ≠ a r₂ := fun {r₁ r₂} hne heq ↦ by
      have hsrc : ∀ r, ∃ o, (φ (r, o)).1 = a r := fun r ↦ by
        dsimp only [a]; split_ifs <;> [exact ⟨none, rfl⟩; exact ⟨some 0, rfl⟩]
      obtain ⟨o₁, ho₁⟩ := hsrc r₁; obtain ⟨o₂, ho₂⟩ := hsrc r₂
      have hinj := φ.injective (Subtype.ext (ho₁.trans (heq.trans ho₂.symm)))
      exact hne (congrArg Prod.fst hinj)
    have hb_inj : ∀ {r₁ r₂ : Fin 3}, r₁ ≠ r₂ → b r₁ ≠ b r₂ := fun {r₁ r₂} hne heq ↦ by
      have hsrc : ∀ r, ∃ o, (φ (r, o)).1 = b r := fun r ↦ by
        dsimp only [b]; split_ifs <;> [exact ⟨some 0, rfl⟩; exact ⟨none, rfl⟩]
      obtain ⟨o₁, ho₁⟩ := hsrc r₁; obtain ⟨o₂, ho₂⟩ := hsrc r₂
      have hinj := φ.injective (Subtype.ext (ho₁.trans (heq.trans ho₂.symm)))
      exact hne (congrArg Prod.fst hinj)
    have hab_adj : ∀ r₁ r₂ : Fin 3, G.Adj (a r₁) (b r₂) ↔ r₁ = r₂ := fun r₁ r₂ ↦ by
      refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
      · by_contra hne
        have hsrc_a : ∃ o₁, (φ (r₁, o₁)).1 = a r₁ := by
          dsimp only [a]; split_ifs <;> [exact ⟨none, rfl⟩; exact ⟨some 0, rfl⟩]
        have hsrc_b : ∃ o₂, (φ (r₂, o₂)).1 = b r₂ := by
          dsimp only [b]; split_ifs <;> [exact ⟨some 0, rfl⟩; exact ⟨none, rfl⟩]
        obtain ⟨o₁, ho₁⟩ := hsrc_a; obtain ⟨o₂, ho₂⟩ := hsrc_b
        rw [← ho₁, ← ho₂] at hadj
        exact hne ((starForest_adj 3 1 _ _).mp (φ.map_rel_iff.mp hadj)).1
      · subst h
        dsimp only [a, b]
        split_ifs
        · exact edge_r r₁
        · exact (edge_r r₁).symm
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · have ha0 : a 0 = v := (dist_eq_zero_iff_eq_of_connected hconn v (a 0)).mp (hab_dist 0).1
      have ha1 : a 1 = v := (dist_eq_zero_iff_eq_of_connected hconn v (a 1)).mp (hab_dist 1).1
      exact ha_inj (by decide : (0 : Fin 3) ≠ 1) (ha0.trans ha1.symm)
    · exact not_isInducedSubgraphFree_s222_of_bipartite hEven_ind hOdd_ind hEO_disj
        (by simp [EvenP])
        (by simp [EvenP, (hab_dist 0).2])
        (by simp [EvenP, (hab_dist 1).2])
        (by simp [EvenP, (hab_dist 2).2])
        (by simp [OddP, (hab_dist 0).1])
        (by simp [OddP, (hab_dist 1).1])
        (by simp [OddP, (hab_dist 2).1])
        (fun h ↦ by have := (hab_dist 0).2; rw [← h, G.dist_self] at this; omega)
        (fun h ↦ by have := (hab_dist 1).2; rw [← h, G.dist_self] at this; omega)
        (fun h ↦ by have := (hab_dist 2).2; rw [← h, G.dist_self] at this; omega)
        (hb_inj (by decide)) (hb_inj (by decide)) (hb_inj (by decide))
        (ha_inj (by decide)) (ha_inj (by decide)) (ha_inj (by decide))
        (G.dist_eq_one_iff_adj.mp (hab_dist 0).1)
        (G.dist_eq_one_iff_adj.mp (hab_dist 1).1)
        (G.dist_eq_one_iff_adj.mp (hab_dist 2).1)
        ((hab_adj 0 0).mpr rfl) ((hab_adj 1 1).mpr rfl) ((hab_adj 2 2).mpr rfl)
        (mt (hab_adj 0 1).mp (by decide)) (mt (hab_adj 0 2).mp (by decide))
        (mt (hab_adj 1 0).mp (by decide)) (mt (hab_adj 1 2).mp (by decide))
        (mt (hab_adj 2 0).mp (by decide)) (mt (hab_adj 2 1).mp (by decide)) hs222
    · have hex_pred : ∀ r : Fin 3, ∃ p : V, G.dist v p = k - 1 ∧ G.Adj p (a r) := fun r ↦ by
        obtain ⟨p, hpa, hdp⟩ := exists_adj_dist_pred_of_reachable_ne
          (hconn.preconnected v (a r))
          (fun h ↦ by have := (hab_dist r).1; rw [h, G.dist_self] at this; omega)
        exact ⟨p, by have := (hab_dist r).1; omega, hpa⟩
      choose pr hpr_dist hpr_adj using hex_pred
      have hex_shared : ∃ (r₁ r₂ r₃ : Fin 3) (c : V),
          r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ G.dist v c = k - 1 ∧
            G.Adj c (a r₁) ∧ G.Adj c (a r₂) := by
        by_contra hno
        have hno_pair : ∀ {r₁ r₂ : Fin 3}, r₁ ≠ r₂ → ∀ c : V,
            G.dist v c = k - 1 → ¬ (G.Adj c (a r₁) ∧ G.Adj c (a r₂)) := by
          intro r₁ r₂ hne c hc ⟨h1, h2⟩
          let sF : Finset (Fin 3) := (Finset.univ.erase r₁).erase r₂
          have hsF_card : sF.card = 1 := by
            fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd rfl hne | decide
          obtain ⟨r₃, hr₃⟩ := Finset.card_eq_one.mp hsF_card
          have hr₃_mem : r₃ ∈ sF := hr₃ ▸ Finset.mem_singleton_self r₃
          have hr₃_ne₂ : r₃ ≠ r₂ := (Finset.mem_erase.mp hr₃_mem).1
          have hr₃_ne₁ : r₃ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₃_mem).2).1
          exact hno ⟨r₁, r₂, r₃, c, hne, hr₃_ne₁.symm, hr₃_ne₂.symm, hc, h1, h2⟩
        let Lk1 : Set V := {z : V | G.dist v z = k - 1 ∨ G.dist v z = (k - 1) + 1}
        let gprev : Fin 3 × Option (Fin 1) → Lk1 := fun
          | (r, none) => ⟨pr r, Or.inl (hpr_dist r)⟩
          | (r, some _) => ⟨a r, Or.inr (by have := (hab_dist r).1; omega)⟩
        have hgprev_inj : Function.Injective gprev := by
          rintro x y h
          have hv : (gprev x).1 = (gprev y).1 := congrArg Subtype.val h
          rcases x with ⟨r₁, _ | _⟩ <;> rcases y with ⟨r₂, _ | _⟩ <;> dsimp [gprev] at hv
          · by_cases hr : r₁ = r₂
            · exact Prod.ext hr rfl
            · exact False.elim (hno_pair hr (pr r₁) (hpr_dist r₁)
                ⟨hpr_adj r₁, hv ▸ hpr_adj r₂⟩)
          · have h1 := hpr_dist r₁; have h2 := (hab_dist r₂).1; rw [hv] at h1; omega
          · have h1 := (hab_dist r₁).1; have h2 := hpr_dist r₂; rw [hv] at h1; omega
          · by_cases hr : r₁ = r₂
            · exact Prod.ext hr (congrArg some (Subsingleton.elim _ _))
            · exact False.elim (ha_inj hr hv)
        have hgprev_rel : ∀ {x y : Fin 3 × Option (Fin 1)},
            (G.induce Lk1).Adj (gprev x) (gprev y) ↔ (starForest 3 1).Adj x y := by
          rintro ⟨r₁, o₁⟩ ⟨r₂, o₂⟩
          change G.Adj (gprev (r₁, o₁)).1 (gprev (r₂, o₂)).1 ↔ _
          rcases o₁ with _ | j₁ <;> rcases o₂ with _ | j₂ <;> dsimp [gprev]
          · refine iff_of_false ?_ (by simp [starForest_adj])
            exact not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
              (by rw [hpr_dist r₁, hpr_dist r₂])
          · rw [starForest_adj, Subsingleton.elim j₂ 0]
            simp only [optionStarGraph_adj_none_some, and_true]
            refine ⟨fun hadj ↦ ?_, fun hr ↦ hr ▸ hpr_adj r₁⟩
            by_contra hr
            exact hno_pair hr (pr r₁) (hpr_dist r₁) ⟨hpr_adj r₁, hadj⟩
          · rw [starForest_adj, Subsingleton.elim j₁ 0, G.adj_comm,
              (optionStarGraph 1).adj_comm (some 0) none]
            simp only [optionStarGraph_adj_none_some, and_true]
            refine ⟨fun hadj ↦ ?_, fun hr ↦ hr ▸ hpr_adj r₂⟩
            by_contra hr
            exact hno_pair (Ne.symm hr) (pr r₂) (hpr_dist r₂) ⟨hpr_adj r₂, hadj⟩
          · refine iff_of_false ?_ (by simp [starForest_adj])
            exact not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
              (by rw [(hab_dist r₁).1, (hab_dist r₂).1])
        exact ((isInducedSubgraphFree_iff _ _).mp (ih (k - 1) (by omega))).false
          ⟨⟨gprev, hgprev_inj⟩, hgprev_rel⟩
      obtain ⟨r₁, r₂, r₃, c, hr₁₂, hr₁₃, hr₂₃, hc_dist, hca₁, hca₂⟩ := hex_shared
      by_cases hca₃ : G.Adj c (a r₃)
      · exact not_isInducedSubgraphFree_s222_of_bipartite
          (hP_ind (k - 1)) (hP_ind k)
          (by convert hP_disj (k - 1) using 2; omega)
          (mem_P (by rw [hc_dist]))
          (mem_P (by rw [(hab_dist r₁).2]; omega))
          (mem_P (by rw [(hab_dist r₂).2]; omega))
          (mem_P (by rw [(hab_dist r₃).2]; omega))
          (mem_P (by rw [(hab_dist r₁).1]))
          (mem_P (by rw [(hab_dist r₂).1]))
          (mem_P (by rw [(hab_dist r₃).1]))
          (fun h ↦ by have h1 := hc_dist; have h2 := (hab_dist r₁).2; rw [h] at h1; omega)
          (fun h ↦ by have h1 := hc_dist; have h2 := (hab_dist r₂).2; rw [h] at h1; omega)
          (fun h ↦ by have h1 := hc_dist; have h2 := (hab_dist r₃).2; rw [h] at h1; omega)
          (hb_inj hr₁₂) (hb_inj hr₁₃) (hb_inj hr₂₃)
          (ha_inj hr₁₂) (ha_inj hr₁₃) (ha_inj hr₂₃)
          hca₁ hca₂ hca₃
          ((hab_adj r₁ r₁).mpr rfl) ((hab_adj r₂ r₂).mpr rfl) ((hab_adj r₃ r₃).mpr rfl)
          (mt (hab_adj r₁ r₂).mp hr₁₂) (mt (hab_adj r₁ r₃).mp hr₁₃)
          (mt (hab_adj r₂ r₁).mp hr₁₂.symm) (mt (hab_adj r₂ r₃).mp hr₂₃)
          (mt (hab_adj r₃ r₁).mp hr₁₃.symm) (mt (hab_adj r₃ r₂).mp hr₂₃.symm) hs222
      · by_cases hk3 : 3 ≤ k
        · obtain ⟨d, hdc, hdd⟩ := exists_adj_dist_pred_of_reachable_ne
            (hconn.preconnected v c)
            (fun h ↦ by rw [h, G.dist_self] at hc_dist; omega)
          have hd_dist : G.dist v d = k - 2 := by omega
          obtain ⟨e, hed, hde⟩ := exists_adj_dist_pred_of_reachable_ne
            (hconn.preconnected v d)
            (fun h ↦ by rw [h, G.dist_self] at hd_dist; omega)
          have he_dist : G.dist v e = k - 3 := by omega
          exact not_isInducedSubgraphFree_s222_of_bipartite
            (hP_ind (k - 1)) (hP_ind k)
            (by convert hP_disj (k - 1) using 2; omega)
            (mem_P (by rw [hc_dist]))
            (mem_P (by rw [(hab_dist r₁).2]; omega))
            (mem_P (by rw [(hab_dist r₂).2]; omega))
            (mem_P (by rw [he_dist]; omega))
            (mem_P (by rw [(hab_dist r₁).1]))
            (mem_P (by rw [(hab_dist r₂).1]))
            (mem_P (by rw [hd_dist]; omega))
            (fun h ↦ by have h1 := hc_dist; have h2 := (hab_dist r₁).2; rw [h] at h1; omega)
            (fun h ↦ by have h1 := hc_dist; have h2 := (hab_dist r₂).2; rw [h] at h1; omega)
            (fun h ↦ by rw [h] at hc_dist; omega)
            (hb_inj hr₁₂)
            (fun h ↦ by have h1 := (hab_dist r₁).2; rw [h] at h1; omega)
            (fun h ↦ by have h1 := (hab_dist r₂).2; rw [h] at h1; omega)
            (ha_inj hr₁₂)
            (fun h ↦ by have h1 := (hab_dist r₁).1; rw [h] at h1; omega)
            (fun h ↦ by have h1 := (hab_dist r₂).1; rw [h] at h1; omega)
            hca₁ hca₂ hdc.symm
            ((hab_adj r₁ r₁).mpr rfl) ((hab_adj r₂ r₂).mpr rfl) hed.symm
            (mt (hab_adj r₁ r₂).mp hr₁₂)
            (fun h ↦ not_adj_of_dist_diff_gt_one hconn v e (a r₁)
              (by have := (hab_dist r₁).1; omega) h.symm)
            (mt (hab_adj r₂ r₁).mp hr₁₂.symm)
            (fun h ↦ not_adj_of_dist_diff_gt_one hconn v e (a r₂)
              (by have := (hab_dist r₂).1; omega) h.symm)
            (not_adj_of_dist_diff_gt_one hconn v d (b r₁) (by have := (hab_dist r₁).2; omega))
            (not_adj_of_dist_diff_gt_one hconn v d (b r₂) (by have := (hab_dist r₂).2; omega))
            hs222
        · have hk_eq2 : k = 2 := by omega
          subst hk_eq2
          let d := pr r₃
          have hd_dist : G.dist v d = 1 := hpr_dist r₃
          have hda₃ : G.Adj d (a r₃) := hpr_adj r₃
          have hdc_ne : d ≠ c := fun h ↦ hca₃ (h ▸ hda₃)
          have mixed_case : ∀ (s₁ s₂ : Fin 3), s₁ ≠ s₂ → s₁ ≠ r₃ → s₂ ≠ r₃ →
              G.Adj c (a s₁) → G.Adj c (a s₂) → ¬ G.Adj d (a s₁) → G.Adj d (a s₂) → False := by
            intro s₁ s₂ hs₁₂ hs₁₃ hs₂₃ hcs₁ hcs₂ hnds₁ hds₂
            have hex_e : ∃ e : V, G.dist v e = 1 ∧ ¬ G.Adj e (a s₂) := by
              by_contra! hall_e
              have hsub : insert (b s₂) (G.neighborSet v) ⊆ G.neighborSet (a s₂) := by
                rintro z (rfl | hzv)
                · exact (hab_adj s₂ s₂).mpr rfl
                · exact (hall_e z (G.dist_eq_one_iff_adj.mpr hzv)).symm
              have hb_not : b s₂ ∉ G.neighborSet v := fun hbv ↦ by
                have h1 := G.dist_eq_one_iff_adj.mpr hbv
                have h3 := (hab_dist s₂).2; omega
              have hcard1 := Set.ncard_le_ncard hsub (Set.toFinite _)
              rw [Set.ncard_insert_of_notMem hb_not (Set.toFinite _)] at hcard1
              have hcard2 := hv_max (a s₂)
              omega
            obtain ⟨e, he_dist, hnea₂⟩ := hex_e
            have hec_ne : e ≠ c := fun h ↦ hnea₂ (h ▸ hcs₂)
            have hed_ne : e ≠ d := fun h ↦ hnea₂ (h ▸ hds₂)
            by_cases hea₁ : G.Adj e (a s₁)
            · by_cases hea₃ : G.Adj e (a r₃)
              · let g6 : Fin 6 → V
                  | 0 => c | 1 => a s₂ | 2 => d | 3 => a r₃ | 4 => e | 5 => a s₁
                have hg6_inj : Function.Injective g6 := fun i j hij ↦ by
                  have hOE : ∀ x y, G.dist v x = 1 → G.dist v y = 2 → x ≠ y :=
                    fun _ _ h1 h2 heq ↦ by rw [heq] at h1; omega
                  fin_cases i <;> fin_cases j <;> dsimp [g6] at hij <;>
                    first | rfl
                          | exact (hdc_ne hij.symm).elim | exact (hdc_ne hij).elim
                          | exact (hec_ne hij.symm).elim | exact (hec_ne hij).elim
                          | exact (hed_ne hij.symm).elim | exact (hed_ne hij).elim
                          | exact (ha_inj hs₂₃ hij).elim | exact (ha_inj hs₂₃ hij.symm).elim
                          | exact (ha_inj hs₁₂.symm hij).elim | exact (ha_inj hs₁₂ hij).elim
                          | exact (ha_inj hs₁₃.symm hij).elim | exact (ha_inj hs₁₃ hij).elim
                          | exact (hOE _ _ hc_dist (hab_dist s₂).1 hij).elim
                          | exact (hOE _ _ hc_dist (hab_dist s₂).1 hij.symm).elim
                          | exact (hOE _ _ hc_dist (hab_dist r₃).1 hij).elim
                          | exact (hOE _ _ hc_dist (hab_dist r₃).1 hij.symm).elim
                          | exact (hOE _ _ hc_dist (hab_dist s₁).1 hij).elim
                          | exact (hOE _ _ hc_dist (hab_dist s₁).1 hij.symm).elim
                          | exact (hOE _ _ hd_dist (hab_dist s₂).1 hij).elim
                          | exact (hOE _ _ hd_dist (hab_dist s₂).1 hij.symm).elim
                          | exact (hOE _ _ hd_dist (hab_dist r₃).1 hij).elim
                          | exact (hOE _ _ hd_dist (hab_dist r₃).1 hij.symm).elim
                          | exact (hOE _ _ hd_dist (hab_dist s₁).1 hij).elim
                          | exact (hOE _ _ hd_dist (hab_dist s₁).1 hij.symm).elim
                          | exact (hOE _ _ he_dist (hab_dist s₂).1 hij).elim
                          | exact (hOE _ _ he_dist (hab_dist s₂).1 hij.symm).elim
                          | exact (hOE _ _ he_dist (hab_dist r₃).1 hij).elim
                          | exact (hOE _ _ he_dist (hab_dist r₃).1 hij.symm).elim
                          | exact (hOE _ _ he_dist (hab_dist s₁).1 hij).elim
                          | exact (hOE _ _ he_dist (hab_dist s₁).1 hij.symm).elim
                have hg6_rel : ∀ {i j : Fin 6}, G.Adj (g6 i) (g6 j) ↔ (cycleGraph 6).Adj i j := by
                  have hn1 : ∀ x y, G.dist v x = 1 → G.dist v y = 1 → ¬ G.Adj x y :=
                    fun _ _ h1 h2 ↦ not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
                      (by rw [h1, h2])
                  have hn2 : ∀ x y, G.dist v x = 2 → G.dist v y = 2 → ¬ G.Adj x y :=
                    fun _ _ h1 h2 ↦ not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
                      (by rw [h1, h2])
                  intro i j
                  fin_cases i <;> fin_cases j <;> dsimp [g6] <;>
                    first | exact iff_of_true hcs₂ (by decide)
                          | exact iff_of_true hcs₂.symm (by decide)
                          | exact iff_of_true hds₂.symm (by decide)
                          | exact iff_of_true hds₂ (by decide)
                          | exact iff_of_true hda₃ (by decide)
                          | exact iff_of_true hda₃.symm (by decide)
                          | exact iff_of_true hea₃.symm (by decide)
                          | exact iff_of_true hea₃ (by decide)
                          | exact iff_of_true hea₁ (by decide)
                          | exact iff_of_true hea₁.symm (by decide)
                          | exact iff_of_true hcs₁.symm (by decide)
                          | exact iff_of_true hcs₁ (by decide)
                          | exact iff_of_false hca₃ (by decide)
                          | exact iff_of_false (mt Adj.symm hca₃) (by decide)
                          | exact iff_of_false hnds₁ (by decide)
                          | exact iff_of_false (mt Adj.symm hnds₁) (by decide)
                          | exact iff_of_false hnea₂ (by decide)
                          | exact iff_of_false (mt Adj.symm hnea₂) (by decide)
                          | exact iff_of_false (hn1 _ _ hc_dist hc_dist) (by decide)
                          | exact iff_of_false (hn1 _ _ hc_dist hd_dist) (by decide)
                          | exact iff_of_false (hn1 _ _ hd_dist hc_dist) (by decide)
                          | exact iff_of_false (hn1 _ _ hc_dist he_dist) (by decide)
                          | exact iff_of_false (hn1 _ _ he_dist hc_dist) (by decide)
                          | exact iff_of_false (hn1 _ _ hd_dist hd_dist) (by decide)
                          | exact iff_of_false (hn1 _ _ hd_dist he_dist) (by decide)
                          | exact iff_of_false (hn1 _ _ he_dist hd_dist) (by decide)
                          | exact iff_of_false (hn1 _ _ he_dist he_dist) (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist s₂).1 (hab_dist s₂).1)
                              (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist s₂).1 (hab_dist r₃).1)
                              (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist r₃).1 (hab_dist s₂).1)
                              (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist s₂).1 (hab_dist s₁).1)
                              (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist s₁).1 (hab_dist s₂).1)
                              (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist r₃).1 (hab_dist r₃).1)
                              (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist r₃).1 (hab_dist s₁).1)
                              (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist s₁).1 (hab_dist r₃).1)
                              (by decide)
                          | exact iff_of_false (hn2 _ _ (hab_dist s₁).1 (hab_dist s₁).1)
                              (by decide)
                exact (hcb.isEmpty_cycleGraph_embedding (by decide : 6 ≤ 6)).false
                  ⟨⟨g6, hg6_inj⟩, hg6_rel⟩
              · exact not_isInducedSubgraphFree_s222_of_bipartite hOdd_ind hEven_ind hEO_disj.symm
                  (by simp [OddP, hd_dist])
                  (by simp [OddP, (hab_dist s₂).2])
                  (by simp [OddP, (hab_dist r₃).2])
                  (by simp [OddP, he_dist])
                  (by simp [EvenP, (hab_dist s₂).1])
                  (by simp [EvenP, (hab_dist r₃).1])
                  (by simp [EvenP])
                  (fun h ↦ by have h2 := (hab_dist s₂).2; rw [← h, hd_dist] at h2; omega)
                  (fun h ↦ by have h2 := (hab_dist r₃).2; rw [← h, hd_dist] at h2; omega)
                  hed_ne.symm
                  (hb_inj hs₂₃)
                  (fun h ↦ by have h2 := (hab_dist s₂).2; rw [h, he_dist] at h2; omega)
                  (fun h ↦ by have h2 := (hab_dist r₃).2; rw [h, he_dist] at h2; omega)
                  (ha_inj hs₂₃)
                  (fun h ↦ by have h1 := (hab_dist s₂).1; rw [h, G.dist_self] at h1; omega)
                  (fun h ↦ by have h1 := (hab_dist r₃).1; rw [h, G.dist_self] at h1; omega)
                  hds₂ hda₃ (G.dist_eq_one_iff_adj.mp hd_dist).symm
                  ((hab_adj s₂ s₂).mpr rfl) ((hab_adj r₃ r₃).mpr rfl)
                  (G.dist_eq_one_iff_adj.mp he_dist)
                  (mt (hab_adj s₂ r₃).mp hs₂₃) (mt Adj.symm hnea₂)
                  (mt (hab_adj r₃ s₂).mp hs₂₃.symm) (mt Adj.symm hea₃)
                  (not_adj_of_dist_diff_gt_one hconn v v (b s₂)
                    (by rw [G.dist_self, (hab_dist s₂).2]; decide))
                  (not_adj_of_dist_diff_gt_one hconn v v (b r₃)
                    (by rw [G.dist_self, (hab_dist r₃).2]; decide)) hs222
            · exact not_isInducedSubgraphFree_s222_of_bipartite hOdd_ind hEven_ind hEO_disj.symm
                (by simp [OddP, hc_dist])
                (by simp [OddP, (hab_dist s₁).2])
                (by simp [OddP, (hab_dist s₂).2])
                (by simp [OddP, he_dist])
                (by simp [EvenP, (hab_dist s₁).1])
                (by simp [EvenP, (hab_dist s₂).1])
                (by simp [EvenP])
                (fun h ↦ by have h2 := (hab_dist s₁).2; rw [← h, hc_dist] at h2; omega)
                (fun h ↦ by have h2 := (hab_dist s₂).2; rw [← h, hc_dist] at h2; omega)
                hec_ne.symm
                (hb_inj hs₁₂)
                (fun h ↦ by have h2 := (hab_dist s₁).2; rw [h, he_dist] at h2; omega)
                (fun h ↦ by have h2 := (hab_dist s₂).2; rw [h, he_dist] at h2; omega)
                (ha_inj hs₁₂)
                (fun h ↦ by have h1 := (hab_dist s₁).1; rw [h, G.dist_self] at h1; omega)
                (fun h ↦ by have h1 := (hab_dist s₂).1; rw [h, G.dist_self] at h1; omega)
                hcs₁ hcs₂ (G.dist_eq_one_iff_adj.mp hc_dist).symm
                ((hab_adj s₁ s₁).mpr rfl) ((hab_adj s₂ s₂).mpr rfl)
                (G.dist_eq_one_iff_adj.mp he_dist)
                (mt (hab_adj s₁ s₂).mp hs₁₂) (mt Adj.symm hea₁)
                (mt (hab_adj s₂ s₁).mp hs₁₂.symm)
                (mt Adj.symm hnea₂)
                (not_adj_of_dist_diff_gt_one hconn v v (b s₁)
                  (by rw [G.dist_self, (hab_dist s₁).2]; decide))
                (not_adj_of_dist_diff_gt_one hconn v v (b s₂)
                  (by rw [G.dist_self, (hab_dist s₂).2]; decide)) hs222
          by_cases hda₁ : G.Adj d (a r₁) <;> by_cases hda₂ : G.Adj d (a r₂)
          · exact not_isInducedSubgraphFree_s222_of_bipartite hOdd_ind hEven_ind hEO_disj.symm
              (by simp [OddP, hd_dist])
              (by simp [OddP, (hab_dist r₁).2])
              (by simp [OddP, (hab_dist r₂).2])
              (by simp [OddP, (hab_dist r₃).2])
              (by simp [EvenP, (hab_dist r₁).1])
              (by simp [EvenP, (hab_dist r₂).1])
              (by simp [EvenP, (hab_dist r₃).1])
              (fun h ↦ by have h2 := (hab_dist r₁).2; rw [← h, hd_dist] at h2; omega)
              (fun h ↦ by have h2 := (hab_dist r₂).2; rw [← h, hd_dist] at h2; omega)
              (fun h ↦ by have h2 := (hab_dist r₃).2; rw [← h, hd_dist] at h2; omega)
              (hb_inj hr₁₂) (hb_inj hr₁₃) (hb_inj hr₂₃)
              (ha_inj hr₁₂) (ha_inj hr₁₃) (ha_inj hr₂₃)
              hda₁ hda₂ hda₃
              ((hab_adj r₁ r₁).mpr rfl) ((hab_adj r₂ r₂).mpr rfl) ((hab_adj r₃ r₃).mpr rfl)
              (mt (hab_adj r₁ r₂).mp hr₁₂) (mt (hab_adj r₁ r₃).mp hr₁₃)
              (mt (hab_adj r₂ r₁).mp hr₁₂.symm) (mt (hab_adj r₂ r₃).mp hr₂₃)
              (mt (hab_adj r₃ r₁).mp hr₁₃.symm) (mt (hab_adj r₃ r₂).mp hr₂₃.symm) hs222
          · exact mixed_case r₂ r₁ hr₁₂.symm hr₂₃ hr₁₃ hca₂ hca₁ hda₂ hda₁
          · exact mixed_case r₁ r₂ hr₁₂ hr₁₃ hr₂₃ hca₁ hca₂ hda₁ hda₂
          · exact not_isInducedSubgraphFree_s222_of_bipartite hOdd_ind hEven_ind hEO_disj.symm
              (by simp [OddP, hc_dist])
              (by simp [OddP, (hab_dist r₁).2])
              (by simp [OddP, (hab_dist r₂).2])
              (by simp [OddP, hd_dist])
              (by simp [EvenP, (hab_dist r₁).1])
              (by simp [EvenP, (hab_dist r₂).1])
              (by simp [EvenP])
              (fun h ↦ by have h2 := (hab_dist r₁).2; rw [← h, hc_dist] at h2; omega)
              (fun h ↦ by have h2 := (hab_dist r₂).2; rw [← h, hc_dist] at h2; omega)
              hdc_ne.symm
              (hb_inj hr₁₂)
              (fun h ↦ by have h2 := (hab_dist r₁).2; rw [h, hd_dist] at h2; omega)
              (fun h ↦ by have h2 := (hab_dist r₂).2; rw [h, hd_dist] at h2; omega)
              (ha_inj hr₁₂)
              (fun h ↦ by have h1 := (hab_dist r₁).1; rw [h, G.dist_self] at h1; omega)
              (fun h ↦ by have h1 := (hab_dist r₂).1; rw [h, G.dist_self] at h1; omega)
              hca₁ hca₂ (G.dist_eq_one_iff_adj.mp hc_dist).symm
              ((hab_adj r₁ r₁).mpr rfl) ((hab_adj r₂ r₂).mpr rfl)
              (G.dist_eq_one_iff_adj.mp hd_dist)
              (mt (hab_adj r₁ r₂).mp hr₁₂) (mt Adj.symm hda₁)
              (mt (hab_adj r₂ r₁).mp hr₁₂.symm) (mt Adj.symm hda₂)
              (not_adj_of_dist_diff_gt_one hconn v v (b r₁)
                (by rw [G.dist_self, (hab_dist r₁).2]; decide))
              (not_adj_of_dist_diff_gt_one hconn v v (b r₂)
                (by rw [G.dist_self, (hab_dist r₂).2]; decide)) hs222

/-- **Theorem (`main.tex` lines 946–970)**: The hereditary class of $S_{2,2,2}$-free chordal
bipartite graphs admits an implicit representation. -/
theorem thm_s222_free_chordal_bipartite :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree (subdividedThreeStar 2 2 2)) := by
  rw [(isHereditaryGraphClass_chordalBipartite_isInducedSubgraphFree
    (subdividedThreeStar 2 2 2)).admitsImplicitRepresentation_iff_connected]
  let Y : GraphClass := fun ⦃_⦄ H ↦
    H.IsBipartite ∧ H.IsInducedSubgraphFree (starForest 3 1) ∧
      H.IsInducedSubgraphFree (cycleGraph 6)
  have hY : IsGraphClass Y := (isGraphClass_def Y).mpr fun _ _ _ _ e ⟨hb, hm, hc⟩ ↦
    ⟨let ⟨col⟩ := hb; ⟨col.comp e.symm.toEmbedding.toHom⟩,
     (e.isInducedSubgraphFree_iff_left _).mp hm,
     (e.isInducedSubgraphFree_iff_left _).mp hc⟩
  refine thm_local hY (admitsImplicitRepresentation_bipartite_matching_free_cycleSix_free 3) 2
    fun V _ _ G ⟨⟨hcb, hs222⟩, hconn⟩ ↦ ?_
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Set.toFinite (Set.univ : Set V)).toFinset
    (fun x ↦ (G.neighborSet x).ncard) ⟨v₀, by simp⟩
  refine ⟨Fin (Nat.card V), inferInstance, bfsLayerSet G v,
    fun i ↦ G.induce (bfsLayerSet G v i),
    isLocallyBoundedCovering_bfsLayerSet hconn hcb.isBipartite v, fun i ↦ ?_⟩
  refine ⟨(hcb.induce _).isBipartite, ?_,
    (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦
      ((hcb.induce _).isEmpty_cycleGraph_embedding (by decide : 6 ≤ 6)).false f⟩⟩
  dsimp only
  rw [bfsLayerSet_def]
  exact isInducedSubgraphFree_starForest_three_one_bfsLayer hconn hcb hs222
    (fun z ↦ hv_max z (by simp)) i.1

end S222FreeChordalBipartite

end Papers.arxiv_2303_04453
