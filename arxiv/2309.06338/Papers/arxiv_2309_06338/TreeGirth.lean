module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Arora, Rajiv Mishra, "Eccentric graph
   of trees and their Cartesian products", arXiv:2309.06338v2, https://arxiv.org/abs/2309.06338,
   DOI: https://doi.org/10.1016/j.disc.2024.114062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06338.Defs

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Bipartite

/-!
# Eccentric Girth of a Tree (Section 3)

This module formalizes **Section 3** (*Eccentric girth of a tree*)
of Anita Arora and Rajiv Mishra, *Eccentric graph of trees and their Cartesian products*
(`arXiv:2309.06338v2`):

1. **Intersection of diametrical paths in trees vs. general connected graphs**:
   any two diametrical paths in a finite tree intersect in at least one common vertex
   (`diametricalPaths_intersect_of_isTree`), whereas general finite connected graphs admit
   vertex-disjoint diametrical paths (`exists_connected_disjoint_diametricalPaths`, corresponding
   to Figure 8).
2. **Complete classification of the eccentric girth of a tree** (**Theorem 2**):
   - `girth_eccentricGraph_mem_of_isTree`: `T.eccentricGraph.girth ∈ {0, 3, 4}`.
   - `girth_eccentricGraph_eq_of_isTree`: exact three-branch classification (`3` if `Even T.diam`,
     `0` if `Odd T.diam` with `HasUniqueDiametricalPath T`, and `4` otherwise), together with
     explicit `iff` characterizations of each regime.

## Main declarations

- `Papers.arxiv_2309_06338.diametricalPaths_intersect_of_isTree`,
  `Papers.arxiv_2309_06338.exists_connected_disjoint_diametricalPaths`
- `Papers.arxiv_2309_06338.girth_eccentricGraph_mem_of_isTree`,
  `Papers.arxiv_2309_06338.girth_eccentricGraph_eq_of_isTree`,
  `Papers.arxiv_2309_06338.girth_eccentricGraph_eq_zero_iff_of_isTree`,
  `Papers.arxiv_2309_06338.girth_eccentricGraph_eq_three_iff_of_isTree`,
  `Papers.arxiv_2309_06338.girth_eccentricGraph_eq_four_iff_of_isTree`

## Source correspondence

Corresponds to `Verson2.tex`, Section 3
(`\label{sec:EccGir of a tree}`, lines 879–1210): intersection note and Figure 8
(`\label{fig:countExm}`, lines 883–986), and Theorem 2 (`\label{Thm: Tree_Girth}`,
lines 1143–1154).

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2309_06338

open SimpleGraph

section TreeGirth

variable {V : Type*}

/-- Section 3 observation (`Verson2.tex:883-884`): any two diametrical paths in a finite tree `T`
intersect in at least one common vertex. -/
theorem diametricalPaths_intersect_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    {u₁ v₁ u₂ v₂ : V} {p₁ : T.Walk u₁ v₁} {p₂ : T.Walk u₂ v₂}
    (hp₁ : IsDiametricalPath T p₁) (hp₂ : IsDiametricalPath T p₂) :
    ∃ x : V, x ∈ p₁.support ∧ x ∈ p₂.support := by
  by_contra hdisj
  push Not at hdisj
  have h1_eq : p₁ = hT.uniquePath u₁ v₁ := hT.uniquePath_eq_of_isPath hp₁.1
  let H₁ := hT.pathSubgraph u₁ v₁
  have hH₁ : H₁.IsSubtree := hT.isSubtree_pathSubgraph u₁ v₁
  set y := hT.nearestSubtreeVertex hH₁ u₂
  have hy_p₁ : y.1 ∈ p₁.support := by
    rw [h1_eq, ← hT.mem_verts_pathSubgraph_iff]; exact y.2
  have hy_not_p₂ : y.1 ∉ p₂.support := hdisj y.1 hy_p₁
  have hconst : ∀ {a b : V}, a ∈ p₂.support → T.Adj a b →
      hT.nearestSubtreeVertex hH₁ a = hT.nearestSubtreeVertex hH₁ b := by
    intro a b ha hab
    rcases hT.nearestSubtreeVertex_eq_or_adj_of_adj hH₁ hab with heq | hadj_coe
    · exact heq
    · exfalso
      set pa := hT.nearestSubtreeVertex hH₁ a
      set pb := hT.nearestSubtreeVertex hH₁ b
      have hspec_a : T.dist a pb.1 = T.dist a pa.1 + T.dist pa.1 pb.1 :=
        hT.nearestSubtreeVertex_spec hH₁ a pb
      have hspec_b : T.dist b pa.1 = T.dist b pb.1 + T.dist pb.1 pa.1 :=
        hT.nearestSubtreeVertex_spec hH₁ b pa
      have hd_ab : T.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
      have hd_p : T.dist pa.1 pb.1 = 1 := by
        rw [← hH₁.dist_coe hT pa pb]
        exact dist_eq_one_iff_adj.mpr hadj_coe
      have h4 := hT.dist_add_dist_le_max a pb.1 b pa.1
      have hc1 : T.dist pb.1 b = T.dist b pb.1 := SimpleGraph.dist_comm
      have hc2 : T.dist pb.1 pa.1 = T.dist pa.1 pb.1 := SimpleGraph.dist_comm
      have hc3 : T.dist b pa.1 = T.dist pa.1 b := SimpleGraph.dist_comm
      have hpos_a : 0 < T.dist a pa.1 := (hT.connected a pa.1).pos_dist_of_ne fun heq ↦ by
        have hm : pa.1 ∈ p₁.support := by rw [h1_eq, ← hT.mem_verts_pathSubgraph_iff]; exact pa.2
        exact hdisj pa.1 hm (heq ▸ ha)
      omega
  have hnear_v₂ : hT.nearestSubtreeVertex hH₁ v₂ = y := by
    suffices ∀ k ≤ p₂.length, hT.nearestSubtreeVertex hH₁ (p₂.getVert k) = y by
      simpa using this p₂.length le_rfl
    intro k hk
    induction k with
    | zero => simp [y]
    | succ k ih =>
      have hk_lt : k < p₂.length := hk
      have hstep := hconst (Walk.getVert_mem_support p₂ k) (p₂.adj_getVert_succ hk_lt)
      exact hstep.symm.trans (ih (Nat.le_of_lt hk_lt))
  have hsu₁ : T.dist u₂ u₁ = T.dist u₂ y.1 + T.dist y.1 u₁ :=
    hT.nearestSubtreeVertex_spec hH₁ u₂ ⟨u₁, hT.left_mem_verts_pathSubgraph u₁ v₁⟩
  have hsv₁ : T.dist u₂ v₁ = T.dist u₂ y.1 + T.dist y.1 v₁ :=
    hT.nearestSubtreeVertex_spec hH₁ u₂ ⟨v₁, hT.right_mem_verts_pathSubgraph u₁ v₁⟩
  have hsu₂ : T.dist v₂ u₁ = T.dist v₂ y.1 + T.dist y.1 u₁ := by
    simpa [hnear_v₂] using
      hT.nearestSubtreeVertex_spec hH₁ v₂ ⟨u₁, hT.left_mem_verts_pathSubgraph u₁ v₁⟩
  have hsv₂ : T.dist v₂ v₁ = T.dist v₂ y.1 + T.dist y.1 v₁ := by
    simpa [hnear_v₂] using
      hT.nearestSubtreeVertex_spec hH₁ v₂ ⟨v₁, hT.right_mem_verts_pathSubgraph u₁ v₁⟩
  have hp₁_add := hT.dist_add_dist_eq_of_mem_uniquePath_support (h1_eq ▸ hy_p₁)
  have h2_eq : p₂ = hT.uniquePath u₂ v₂ := hT.uniquePath_eq_of_isPath hp₂.1
  let H₂ := hT.pathSubgraph u₂ v₂
  have hH₂ : H₂.IsSubtree := hT.isSubtree_pathSubgraph u₂ v₂
  set z := hT.nearestSubtreeVertex hH₂ y.1
  have hz_p₂ : z.1 ∈ (hT.uniquePath u₂ v₂).support := hT.mem_verts_pathSubgraph_iff.mp z.2
  have hp₂_add := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_p₂
  have hzy_pos : 0 < T.dist y.1 z.1 :=
    (hT.connected y.1 z.1).pos_dist_of_ne fun h ↦ hy_not_p₂ (h ▸ h2_eq ▸ hz_p₂)
  have hyu₂ : T.dist y.1 u₂ = T.dist y.1 z.1 + T.dist z.1 u₂ :=
    hT.nearestSubtreeVertex_spec hH₂ y.1 ⟨u₂, hT.left_mem_verts_pathSubgraph u₂ v₂⟩
  have hyv₂ : T.dist y.1 v₂ = T.dist y.1 z.1 + T.dist z.1 v₂ :=
    hT.nearestSubtreeVertex_spec hH₂ y.1 ⟨v₂, hT.right_mem_verts_pathSubgraph u₂ v₂⟩
  have hd1 := hp₁.2.2.2.1
  have hd2 := hp₂.2.2.2.1
  have hle1 : T.dist u₂ u₁ ≤ T.diam := dist_le_diam hp₁.2.2.2.2
  have hle2 : T.dist u₂ v₁ ≤ T.diam := dist_le_diam hp₁.2.2.2.2
  have hle3 : T.dist v₂ u₁ ≤ T.diam := dist_le_diam hp₁.2.2.2.2
  have hle4 : T.dist v₂ v₁ ≤ T.diam := dist_le_diam hp₁.2.2.2.2
  have hc1 : T.dist y.1 v₂ = T.dist v₂ y.1 := SimpleGraph.dist_comm
  have hc2 : T.dist u₁ y.1 = T.dist y.1 u₁ := SimpleGraph.dist_comm
  have hc3 : T.dist y.1 u₂ = T.dist u₂ y.1 := SimpleGraph.dist_comm
  have hc4 : T.dist z.1 u₂ = T.dist u₂ z.1 := SimpleGraph.dist_comm
  omega

/-- Figure 8 note (`\label{fig:countExm}`, `Verson2.tex:883-986`): on general finite connected
graphs outside trees, two diametrical paths need not intersect, witnessed by the triangular prism
`(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))` of diameter `2` with vertex-disjoint
diametrical paths `(0, 0) - (1, 0) - (1, 1)` and `(2, 0) - (2, 1) - (0, 1)`. -/
theorem exists_connected_disjoint_diametricalPaths :
    ∃ (G : SimpleGraph (Fin 3 × Fin 2)) (u₁ v₁ u₂ v₂ : Fin 3 × Fin 2)
      (p₁ : G.Walk u₁ v₁) (p₂ : G.Walk u₂ v₂),
      G.Connected ∧ IsDiametricalPath G p₁ ∧ IsDiametricalPath G p₂ ∧
        ∀ x, x ∈ p₁.support → x ∉ p₂.support := by
  let G : SimpleGraph (Fin 3 × Fin 2) := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))
  have hconn : G.Connected :=
    Connected.boxProd (connected_top (V := Fin 3)) (connected_top (V := Fin 2))
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hd_pair : ∀ (a b : Fin 3 × Fin 2), a.1 ≠ b.1 → a.2 ≠ b.2 → G.dist a b = 2 := by
    intro a b h1 h2
    have hed2 : G.edist a b = 2 := by
      rw [edist_boxProd, edist_top_of_ne h1, edist_top_of_ne h2]; rfl
    rw [SimpleGraph.dist, hed2]; rfl
  have hdiam : G.diam = 2 := by
    have hle : G.diam ≤ 2 := by
      rw [← ENat.natCast_le_natCast (n := G.diam) (m := 2), natCast_diam_eq_ediam_iff.mpr hed]
      refine ediam_le_of_edist_le fun x y ↦ ?_
      rw [edist_boxProd]
      have h1 : (⊤ : SimpleGraph (Fin 3)).edist x.1 y.1 ≤ 1 := by
        by_cases h : x.1 = y.1 <;> [simp [h]; simp [edist_top_of_ne h]]
      have h2 : (⊤ : SimpleGraph (Fin 2)).edist x.2 y.2 ≤ 1 := by
        by_cases h : x.2 = y.2 <;> [simp [h]; simp [edist_top_of_ne h]]
      exact (add_le_add h1 h2).trans_eq rfl
    have hge : 2 ≤ G.diam := by
      have hd01 : G.dist (0, 0) (1, 1) = 2 := hd_pair (0, 0) (1, 1) (by decide) (by decide)
      have hle01 : G.dist (0, 0) (1, 1) ≤ G.diam := dist_le_diam hed
      omega
    omega
  have ha1 : G.Adj (0, 0) (1, 0) := boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩)
  have hb1 : G.Adj (1, 0) (1, 1) := boxProd_adj.mpr (Or.inr ⟨by decide, rfl⟩)
  let p₁ : G.Walk (0, 0) (1, 1) := Walk.cons ha1 (Walk.cons hb1 .nil)
  have ha2 : G.Adj (2, 0) (2, 1) := boxProd_adj.mpr (Or.inr ⟨by decide, rfl⟩)
  have hb2 : G.Adj (2, 1) (0, 1) := boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩)
  let p₂ : G.Walk (2, 0) (0, 1) := Walk.cons ha2 (Walk.cons hb2 .nil)
  have hd1 := hd_pair (0, 0) (1, 1) (by decide) (by decide)
  have hd2 := hd_pair (2, 0) (0, 1) (by decide) (by decide)
  have hp₁ : IsDiametricalPath G p₁ := ⟨by rw [Walk.isPath_def]; simp [p₁], by decide,
    by simp [p₁, hd1], hd1.trans hdiam.symm, hed⟩
  have hp₂ : IsDiametricalPath G p₂ := ⟨by rw [Walk.isPath_def]; simp [p₂], by decide,
    by simp [p₂, hd2], hd2.trans hdiam.symm, hed⟩
  refine ⟨G, (0, 0), (1, 1), (2, 0), (0, 1), p₁, p₂, hconn, hp₁, hp₂, ?_⟩
  intro x hx₁ hx₂
  simp only [p₁, p₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx₁ hx₂
  rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;> cases h

/-- **Theorem 2, Part 1** (`\label{Thm: Tree_Girth}`, `Verson2.tex:1143-1145`): for every finite
tree `T`, the girth of `T.eccentricGraph` is `0`, `3`, or `4`. -/
theorem girth_eccentricGraph_mem_of_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.eccentricGraph.girth ∈ ({0, 3, 4} : Set ℕ) :=
  hT.girth_eccentricGraph_mem

/-- **Theorem 2, Part 2** (`\label{Thm: Tree_Girth}`, `Verson2.tex:1146-1153`): for every
nontrivial finite tree `T`, `T.eccentricGraph.girth` is `3` if `T.diam` is even, `0` if `T.diam` is
odd with a unique diametrical path, and `4` if `T.diam` is odd without a unique diametrical
path. -/
theorem girth_eccentricGraph_eq_of_isTree [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (Even T.diam → T.eccentricGraph.girth = 3) ∧
      (Odd T.diam → HasUniqueDiametricalPath T → T.eccentricGraph.girth = 0) ∧
      (Odd T.diam → ¬ HasUniqueDiametricalPath T → T.eccentricGraph.girth = 4) := by
  classical
  suffices h : T.eccentricGraph.girth =
      if Even T.diam then 3
      else if HasUniqueDiametricalPath T then 0
      else 4 by
    rw [h]
    refine ⟨fun he ↦ by simp only [he, ↓reduceIte], fun ho hu ↦ ?_, fun ho hnu ↦ ?_⟩
    · have hne : ¬ Even T.diam := Nat.not_even_iff_odd.mpr ho
      simp only [hne, hu, ↓reduceIte]
    · have hne : ¬ Even T.diam := Nat.not_even_iff_odd.mpr ho
      simp only [hne, hnu, ↓reduceIte]
  split_ifs with heven huniq
  · exact hT.girth_eccentricGraph_eq_three_of_even_diam heven
  · have hodd : Odd T.diam := Nat.not_even_iff_odd.mp heven
    obtain ⟨u, v, huv, hpair_uniq⟩ :=
      (hasUniqueDiametricalPath_iff_unique_pair_of_isTree hT).mp huniq
    have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
    have hbip := hT.isBipartite_eccentricGraph_of_odd_diam hodd
    have hadj_uv : ∀ {x y : V}, T.eccentricGraph.Adj x y →
        x = u ∨ x = v ∨ y = u ∨ y = v := by
      intro x y hxy
      rcases hxy with hxy | hyx
      · have hx_ecc : T.natEccent x = T.diam := hT.natEccent_eq_diam_of_isEccentricTo hed hxy
        obtain ⟨z, hxz⟩ := hT.connected.exists_dist_eq_natEccent x
        rw [SimpleGraph.dist_comm, hx_ecc] at hxz
        rcases Sym2.eq_iff.mp (hpair_uniq x z hxz) with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hy_ecc : T.natEccent y = T.diam := hT.natEccent_eq_diam_of_isEccentricTo hed hyx
        obtain ⟨z, hyz⟩ := hT.connected.exists_dist_eq_natEccent y
        rw [SimpleGraph.dist_comm, hy_ecc] at hyz
        rcases Sym2.eq_iff.mp (hpair_uniq y z hyz) with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have huv_adj : T.eccentricGraph.Adj u v := by
      have hv_ecc : T.natEccent v = T.diam :=
        le_antisymm (ENat.toNat_le_toNat eccent_le_ediam hed)
          (by rw [← huv, SimpleGraph.dist_comm]; exact hT.connected.dist_le_natEccent v u)
      exact (hT.connected.isEccentricTo_iff_dist_eq_natEccent.mpr
        (by rw [huv, hv_ecc])).eccentricGraph_adj_left
    have hnot_both : ∀ x : V, ¬ (T.eccentricGraph.Adj x u ∧ T.eccentricGraph.Adj x v) := by
      rintro x ⟨hxu, hxv⟩
      let w : T.eccentricGraph.Walk x x :=
        Walk.cons hxu (Walk.cons huv_adj (Walk.cons hxv.symm .nil))
      have hcyc : w.IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        refine ⟨?_, by simp [w]⟩
        rw [Walk.isPath_def]
        simp [w, hxu.ne.symm, huv_adj.ne, hxv.ne.symm]
      exact (isBipartite_iff_not_exists_odd_isCycle.mp hbip)
        ⟨x, w, hcyc, by simp only [w, Walk.length_cons, Walk.length_nil]; decide⟩
    have hacyc : T.eccentricGraph.IsAcyclic := by
      refine isAcyclic_of_forall_adj_le_eq (fun x ↦ if x = u ∨ x = v then (0 : ℕ) else 1) ?_
      intro x a b hxa hxb hle1 hle2
      rcases eq_or_ne x u with rfl | hxu
      · have ha_uv : a = x ∨ a = v := by by_contra h; simp [h] at hle1
        have hb_uv : b = x ∨ b = v := by by_contra h; simp [h] at hle2
        exact (ha_uv.resolve_left hxa.ne.symm).trans (hb_uv.resolve_left hxb.ne.symm).symm
      · rcases eq_or_ne x v with rfl | hxv
        · have ha_uv : a = u ∨ a = x := by by_contra h; simp [h] at hle1
          have hb_uv : b = u ∨ b = x := by by_contra h; simp [h] at hle2
          exact (ha_uv.resolve_right hxa.ne.symm).trans (hb_uv.resolve_right hxb.ne.symm).symm
        · have ha_uv : a = u ∨ a = v := by
            rcases hadj_uv hxa with rfl | rfl | rfl | rfl
            · exact (hxu rfl).elim
            · exact (hxv rfl).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hb_uv : b = u ∨ b = v := by
            rcases hadj_uv hxb with rfl | rfl | rfl | rfl
            · exact (hxu rfl).elim
            · exact (hxv rfl).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
          · rfl
          · exact False.elim (hnot_both x ⟨hxa, hxb⟩)
          · exact False.elim (hnot_both x ⟨hxb, hxa⟩)
          · rfl
    exact hacyc.girth_eq_zero
  · have hodd : Odd T.diam := Nat.not_even_iff_odd.mp heven
    have hmem := hT.girth_eccentricGraph_mem_of_odd_diam hodd
    rcases hmem with h0 | h4
    · exfalso
      obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
      have hex2 : ∃ x y : V, T.dist x y = T.diam ∧ s(x, y) ≠ s(u, v) := by
        by_contra hall; push Not at hall
        exact huniq ((hasUniqueDiametricalPath_iff_unique_pair_of_isTree hT).mpr ⟨u, v, huv, hall⟩)
      obtain ⟨x, y, hxy, hne_pair⟩ := hex2
      have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
      have hdiam_ge3 : 3 ≤ T.diam := by
        obtain ⟨k, hk⟩ := hodd
        by_cases hk0 : k = 0
        · exfalso
          have hd1 : T.diam = 1 := by omega
          have hall_uv : ∀ z : V, z = u ∨ z = v := fun z ↦ by
            by_contra hnor; push Not at hnor
            have h1 : T.dist z u = 1 := by
              have hpos := (hT.connected z u).pos_dist_of_ne hnor.1
              have hle := dist_le_diam (G := T) (u := z) (v := u) hed
              omega
            have h2 : T.dist z v = 1 := by
              have hpos := (hT.connected z v).pos_dist_of_ne hnor.2
              have hle := dist_le_diam (G := T) (u := z) (v := v) hed
              omega
            have h3 : T.dist u v = 1 := huv.trans hd1
            let w : T.Walk z z := Walk.cons (dist_eq_one_iff_adj.mp h1)
              (Walk.cons (dist_eq_one_iff_adj.mp h3)
                (Walk.cons (dist_eq_one_iff_adj.mp h2).symm .nil))
            have hcyc : w.IsCycle := by
              rw [Walk.isCycle_iff_isPath_tail_and_le_length]
              refine ⟨?_, by simp [w]⟩
              rw [Walk.isPath_def]
              have huv_ne : u ≠ v := fun h ↦ by rw [h, SimpleGraph.dist_self] at h3; omega
              simp [w, hnor.1.symm, huv_ne, hnor.2.symm]
            exact hT.isAcyclic w hcyc
          have hxy_ne : x ≠ y := fun h ↦ by rw [h, SimpleGraph.dist_self] at hxy; omega
          rcases hall_uv x with rfl | rfl <;> rcases hall_uv y with rfl | rfl
          · exact hxy_ne rfl
          · exact hne_pair rfl
          · exact hne_pair Sym2.eq_swap
          · exact hxy_ne rfl
        · omega
      let r : ℕ := T.diam / 2
      have hr : T.diam = 2 * r + 1 := by obtain ⟨k, hk⟩ := hodd; dsimp [r]; omega
      have hr_pos : 1 ≤ r := by omega
      let p := hT.uniquePath u v
      have hp_len : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
      let c₁ := p.getVert r
      let c₂ := p.getVert (r + 1)
      have hc₁₂ : T.Adj c₁ c₂ := p.adj_getVert_succ (by omega)
      have hd_get : ∀ m ≤ p.length, T.dist u (p.getVert m) = m ∧
          T.dist (p.getVert m) v = p.length - m := fun m hm ↦ by
        have h1 : T.dist u (p.getVert m) ≤ m := by
          have ht := dist_le (p.take m); rwa [Walk.take_length, min_eq_left hm] at ht
        have h2 : T.dist (p.getVert m) v ≤ p.length - m := by
          have hd := dist_le (p.drop m); rwa [Walk.drop_length] at hd
        have htri := hT.connected.dist_triangle (u := u) (v := p.getVert m) (w := v)
        omega
      have huc₁ : T.dist u c₁ = r := (hd_get r (by omega)).1
      have hc₁v : T.dist c₁ v = r + 1 := by
        have h := (hd_get r (by omega)).2; dsimp only [c₁]; omega
      have huc₂ : T.dist u c₂ = r + 1 := (hd_get (r + 1) (by omega)).1
      have hc₂v : T.dist c₂ v = r := by
        have h := (hd_get (r + 1) (by omega)).2; dsimp only [c₂]; omega
      have hcross : ∀ {a b : V}, T.dist a c₁ < T.dist a c₂ → T.dist b c₂ < T.dist b c₁ →
          T.dist a b = T.dist a c₁ + 1 + T.dist b c₂ := fun {a b} ha hb ↦ by
        have ha' : T.dist a c₂ = T.dist a c₁ + 1 := by
          rcases hT.dist_eq_dist_add_one_of_adj a hc₁₂ with h | h <;> omega
        have hb' : T.dist b c₁ = T.dist b c₂ + 1 := by
          rcases hT.dist_eq_dist_add_one_of_adj b hc₁₂ with h | h <;> omega
        have h4 := hT.dist_add_dist_le_max a c₂ c₁ b
        have h12 : T.dist c₁ c₂ = 1 := dist_eq_one_iff_adj.mpr hc₁₂
        have h21 : T.dist c₂ c₁ = 1 := SimpleGraph.dist_comm.trans h12
        have hcb1 : T.dist c₁ b = T.dist b c₁ := SimpleGraph.dist_comm
        have hcb2 : T.dist c₂ b = T.dist b c₂ := SimpleGraph.dist_comm
        have htri := hT.connected.dist_triangle (u := a) (v := c₁) (w := b)
        omega
      have hside : ∀ z : V,
          (T.dist z c₁ < T.dist z c₂ ∧ T.dist z c₁ ≤ r ∧ T.natEccent z = T.dist z c₁ + r + 1) ∨
          (T.dist z c₂ < T.dist z c₁ ∧ T.dist z c₂ ≤ r ∧ T.natEccent z = T.dist z c₂ + r + 1) := by
        intro z
        rcases hT.dist_eq_dist_add_one_of_adj z hc₁₂ with h1 | h2
        · right
          have hlt : T.dist z c₂ < T.dist z c₁ := by omega
          have hul : T.dist u c₁ < T.dist u c₂ := by omega
          have huz : T.dist u z = T.dist u c₁ + 1 + T.dist z c₂ := hcross hul hlt
          have hle_d : T.dist u z ≤ T.diam := dist_le_diam hed
          have hzv : T.dist z v ≤ T.dist z c₂ + r := by
            have ht := hT.connected.dist_triangle (u := z) (v := c₂) (w := v)
            omega
          have hecc := hT.natEccent_eq_max_dist_of_dist_eq_diam huv z
          have hzu : T.dist z u = T.dist u z := SimpleGraph.dist_comm
          exact ⟨hlt, by omega, by omega⟩
        · left
          have hlt : T.dist z c₁ < T.dist z c₂ := by omega
          have hvl : T.dist v c₂ < T.dist v c₁ := by
            have hv1 : T.dist v c₁ = T.dist c₁ v := SimpleGraph.dist_comm
            have hv2 : T.dist v c₂ = T.dist c₂ v := SimpleGraph.dist_comm
            omega
          have hzv : T.dist z v = T.dist z c₁ + 1 + T.dist v c₂ := hcross hlt hvl
          have hle_d : T.dist z v ≤ T.diam := dist_le_diam hed
          have hzu : T.dist z u ≤ T.dist z c₁ + r := by
            have ht := hT.connected.dist_triangle (u := z) (v := c₁) (w := u)
            have hc1u : T.dist c₁ u = T.dist u c₁ := SimpleGraph.dist_comm
            omega
          have hecc := hT.natEccent_eq_max_dist_of_dist_eq_diam huv z
          have hv2 : T.dist v c₂ = T.dist c₂ v := SimpleGraph.dist_comm
          exact ⟨hlt, by omega, by omega⟩
      have hadj_iff : ∀ {a b : V},
          T.dist a c₁ < T.dist a c₂ → T.dist a c₁ ≤ r → T.natEccent a = T.dist a c₁ + r + 1 →
          T.dist b c₂ < T.dist b c₁ → T.dist b c₂ ≤ r → T.natEccent b = T.dist b c₂ + r + 1 →
          (T.eccentricGraph.Adj a b ↔ T.dist a c₁ = r ∨ T.dist b c₂ = r) := by
        intro a b ha1 har hae hb1 hbr hbe
        rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, hcross ha1 hb1]
        omega
      have hex_other :
          (∃ u' : V, u' ≠ u ∧ T.dist u' c₁ < T.dist u' c₂ ∧ T.dist u' c₁ = r) ∨
          (∃ v' : V, v' ≠ v ∧ T.dist v' c₂ < T.dist v' c₁ ∧ T.dist v' c₂ = r) := by
        rcases hside x with ⟨hx1, hxr, _⟩ | ⟨hx2, hxr, _⟩ <;>
          rcases hside y with ⟨hy1, hyr, _⟩ | ⟨hy2, hyr, _⟩
        · exfalso
          have htri := hT.connected.dist_triangle (u := x) (v := c₁) (w := y)
          have hcy : T.dist c₁ y = T.dist y c₁ := SimpleGraph.dist_comm
          omega
        · have hd_xy := hcross hx1 hy2
          have hxr_eq : T.dist x c₁ = r := by omega
          have hyr_eq : T.dist y c₂ = r := by omega
          by_cases hxu : x = u
          · exact Or.inr ⟨y, fun hyv ↦ hne_pair (by rw [hxu, hyv]), hy2, hyr_eq⟩
          · exact Or.inl ⟨x, hxu, hx1, hxr_eq⟩
        · have hd_yx := hcross hy1 hx2
          have hyx_comm : T.dist y x = T.dist x y := SimpleGraph.dist_comm
          have hyr_eq : T.dist y c₁ = r := by omega
          have hxr_eq : T.dist x c₂ = r := by omega
          by_cases hyv : y = u
          · exact Or.inr ⟨x, fun hxv ↦ hne_pair (by rw [hyv, hxv]; exact Sym2.eq_swap),
              hx2, hxr_eq⟩
          · exact Or.inl ⟨y, hyv, hy1, hyr_eq⟩
        · exfalso
          have htri := hT.connected.dist_triangle (u := x) (v := c₂) (w := y)
          have hcy : T.dist c₂ y = T.dist y c₂ := SimpleGraph.dist_comm
          omega
      have hu_side : T.dist u c₁ < T.dist u c₂ ∧ T.dist u c₁ ≤ r ∧
          T.natEccent u = T.dist u c₁ + r + 1 := by
        rcases hside u with h | h <;> [exact h; omega]
      have hv_side : T.dist v c₂ < T.dist v c₁ ∧ T.dist v c₂ ≤ r ∧
          T.natEccent v = T.dist v c₂ + r + 1 := by
        have hv1 : T.dist v c₁ = T.dist c₁ v := SimpleGraph.dist_comm
        have hv2 : T.dist v c₂ = T.dist c₂ v := SimpleGraph.dist_comm
        rcases hside v with h | h <;> [omega; exact h]
      have hc₁_side : T.dist c₁ c₁ < T.dist c₁ c₂ ∧ T.dist c₁ c₁ ≤ r ∧
          T.natEccent c₁ = T.dist c₁ c₁ + r + 1 := by
        have hd12 : T.dist c₁ c₂ = 1 := dist_eq_one_iff_adj.mpr hc₁₂
        rcases hside c₁ with h | h
        · exact h
        · exfalso; have := h.1; rw [SimpleGraph.dist_self] at this; omega
      have hc₂_side : T.dist c₂ c₂ < T.dist c₂ c₁ ∧ T.dist c₂ c₂ ≤ r ∧
          T.natEccent c₂ = T.dist c₂ c₂ + r + 1 := by
        have hd21 : T.dist c₂ c₁ = 1 := SimpleGraph.dist_comm.trans (dist_eq_one_iff_adj.mpr hc₁₂)
        rcases hside c₂ with h | h
        · exfalso; have := h.1; rw [SimpleGraph.dist_self] at this; omega
        · exact h
      have hacyc := girth_eq_zero.mp h0
      rcases hex_other with ⟨u', hu'u, hu'1, hu'r⟩ | ⟨v', hv'v, hv'2, hv'r⟩
      · have hu'_side : T.dist u' c₁ < T.dist u' c₂ ∧ T.dist u' c₁ ≤ r ∧
            T.natEccent u' = T.dist u' c₁ + r + 1 := by
          rcases hside u' with h | h <;> [exact h; omega]
        have hvc₂ : v ≠ c₂ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hc₂v; omega
        have e1 : T.eccentricGraph.Adj u v :=
          (hadj_iff hu_side.1 hu_side.2.1 hu_side.2.2 hv_side.1 hv_side.2.1 hv_side.2.2).mpr
            (Or.inl huc₁)
        have e2 : T.eccentricGraph.Adj v u' :=
          ((hadj_iff hu'_side.1 hu'_side.2.1 hu'_side.2.2 hv_side.1 hv_side.2.1 hv_side.2.2).mpr
            (Or.inl hu'r)).symm
        have e3 : T.eccentricGraph.Adj u' c₂ :=
          (hadj_iff hu'_side.1 hu'_side.2.1 hu'_side.2.2 hc₂_side.1 hc₂_side.2.1 hc₂_side.2.2).mpr
            (Or.inl hu'r)
        have e4 : T.eccentricGraph.Adj c₂ u :=
          ((hadj_iff hu_side.1 hu_side.2.1 hu_side.2.2 hc₂_side.1 hc₂_side.2.1 hc₂_side.2.2).mpr
            (Or.inl huc₁)).symm
        let cyc := Walk.cons e1 (Walk.cons e2 (Walk.cons e3 (Walk.cons e4 .nil)))
        have hcyc : cyc.IsCycle := by
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          refine ⟨?_, by simp [cyc]⟩
          rw [Walk.isPath_def]
          simp [cyc, e1.ne.symm, e2.ne, e3.ne, e4.ne, hvc₂, hu'u]
        exact hacyc cyc hcyc
      · have hv'_side : T.dist v' c₂ < T.dist v' c₁ ∧ T.dist v' c₂ ≤ r ∧
            T.natEccent v' = T.dist v' c₂ + r + 1 := by
          rcases hside v' with h | h <;> [omega; exact h]
        have huc₁_ne : u ≠ c₁ := fun h ↦ by rw [h, SimpleGraph.dist_self] at huc₁; omega
        have hv_r : T.dist v c₂ = r := SimpleGraph.dist_comm.trans hc₂v
        have e1 : T.eccentricGraph.Adj u v :=
          (hadj_iff hu_side.1 hu_side.2.1 hu_side.2.2 hv_side.1 hv_side.2.1 hv_side.2.2).mpr
            (Or.inr hv_r)
        have e2 : T.eccentricGraph.Adj v c₁ :=
          ((hadj_iff hc₁_side.1 hc₁_side.2.1 hc₁_side.2.2 hv_side.1 hv_side.2.1 hv_side.2.2).mpr
            (Or.inr hv_r)).symm
        have e3 : T.eccentricGraph.Adj c₁ v' :=
          (hadj_iff hc₁_side.1 hc₁_side.2.1 hc₁_side.2.2 hv'_side.1 hv'_side.2.1 hv'_side.2.2).mpr
            (Or.inr hv'r)
        have e4 : T.eccentricGraph.Adj v' u :=
          ((hadj_iff hu_side.1 hu_side.2.1 hu_side.2.2 hv'_side.1 hv'_side.2.1 hv'_side.2.2).mpr
            (Or.inr hv'r)).symm
        let cyc := Walk.cons e1 (Walk.cons e2 (Walk.cons e3 (Walk.cons e4 .nil)))
        have hcyc : cyc.IsCycle := by
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          refine ⟨?_, by simp [cyc]⟩
          rw [Walk.isPath_def]
          simp [cyc, e1.ne.symm, e2.ne, e3.ne, e4.ne, hv'v.symm, huc₁_ne.symm]
        exact hacyc cyc hcyc
    · exact h4

/-- Characterization of eccentric girth `0` on a nontrivial finite tree `T`. -/
theorem girth_eccentricGraph_eq_zero_iff_of_isTree [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.eccentricGraph.girth = 0 ↔ Odd T.diam ∧ HasUniqueDiametricalPath T := by
  classical
  have h := girth_eccentricGraph_eq_of_isTree hT
  constructor
  · intro hg0
    have hodd : Odd T.diam := Nat.not_even_iff_odd.mp fun he ↦ by rw [h.1 he] at hg0; cases hg0
    refine ⟨hodd, ?_⟩
    by_contra hnu
    rw [h.2.2 hodd hnu] at hg0
    cases hg0
  · rintro ⟨hodd, hu⟩
    exact h.2.1 hodd hu

/-- Characterization of eccentric girth `3` on a nontrivial finite tree `T`. -/
theorem girth_eccentricGraph_eq_three_iff_of_isTree [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.eccentricGraph.girth = 3 ↔ Even T.diam := by
  classical
  have h := girth_eccentricGraph_eq_of_isTree hT
  refine ⟨fun hg3 ↦ ?_, h.1⟩
  by_contra hne
  have hodd : Odd T.diam := Nat.not_even_iff_odd.mp hne
  by_cases hu : HasUniqueDiametricalPath T
  · rw [h.2.1 hodd hu] at hg3; cases hg3
  · rw [h.2.2 hodd hu] at hg3; cases hg3

/-- Characterization of eccentric girth `4` on a nontrivial finite tree `T`. -/
theorem girth_eccentricGraph_eq_four_iff_of_isTree [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.eccentricGraph.girth = 4 ↔ Odd T.diam ∧ ¬ HasUniqueDiametricalPath T := by
  have h := girth_eccentricGraph_eq_of_isTree hT
  constructor
  · intro hg4
    have hodd : Odd T.diam := Nat.not_even_iff_odd.mp fun he ↦ by rw [h.1 he] at hg4; cases hg4
    exact ⟨hodd, fun hu ↦ by rw [h.2.1 hodd hu] at hg4; cases hg4⟩
  · rintro ⟨hodd, hnu⟩
    exact h.2.2 hodd hnu

end TreeGirth

end Papers.arxiv_2309_06338
