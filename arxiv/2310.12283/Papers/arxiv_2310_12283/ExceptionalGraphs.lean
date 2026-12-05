module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.Defs

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Exceptional $4$-Connected Graphs ($K_6 \setminus e$, $\Gamma_1$, $\Gamma_2$, $\Gamma_3$)

This module defines the four finite exceptional $4$-connected graphs appearing in the
characterization of $4$-connected $(K_{3,3}+v)$-minor-free simple graphs by Wei, Xu, Yang, and
Zhang (`arXiv:2310.12283`) under standard Lean axioms, together with their basic structural
properties:

1. **`k6MinusEdge` ($K_6 \setminus e$)**: adjacency characterization, isomorphism for deleting any
   edge of $K_6$, $4$-connectivity, non-planarity, and $(K_{3,3}+v)$-minor-freeness.
2. **`gamma1` ($\Gamma_1$)**: $7$-vertex graph obtained from the triangular prism plus a universal
   vertex, with $4$-connectivity, non-planarity, and $(K_{3,3}+v)$-minor-freeness.
3. **`gamma2` ($\Gamma_2$)**: $8$-vertex graph formed by two $K_4$ cliques joined by a
   $4$-matching, with $4$-connectivity and non-planarity.
4. **`gamma3` ($\Gamma_3$)**: $8$-vertex graph obtained by adding edge `s(0, 6)` to `gamma2`,
   satisfying `gamma2 < gamma3` and $4$-connectivity.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

/-! ### 1. $K_{3,3}$ Minor Helper and Exceptional Graphs -/

private lemma isMinor_k33_of_branchMap {V : Type*} {G : SimpleGraph V}
    (B : Fin 3 ⊕ Fin 3 → Finset V)
    (hne : ∀ u, (B u).Nonempty)
    (hconn : ∀ u, ∀ x ∈ B u, ∀ y ∈ B u, x = y ∨ G.Adj x y)
    (hdisj : ∀ u v, u ≠ v → Disjoint (B u) (B v))
    (hadj : ∀ i j : Fin 3, ∃ x ∈ B (.inl i), ∃ y ∈ B (.inr j), G.Adj x y) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  refine isMinor_of_branchMap_twoStep B hne
    (fun u x hx y hy ↦ (hconn u x hx y hy).imp_right Or.inl) hdisj fun u v huv ↦ ?_
  rcases u with i | j <;> rcases v with i' | j'
  · simp at huv
  · exact hadj i j'
  · obtain ⟨x, hx, y, hy, hxy⟩ := hadj i' j
    exact ⟨y, hy, x, hx, hxy.symm⟩
  · simp at huv

/-- The graph $K_6 \setminus e$ obtained by deleting the edge `s(0, 1)` from
`completeGraph (Fin 6)`. -/
def k6MinusEdge : SimpleGraph (Fin 6) := (completeGraph (Fin 6)).deleteEdges {s(0, 1)}

/-- Definitional expansion of `k6MinusEdge`. -/
theorem k6MinusEdge_def : k6MinusEdge = (completeGraph (Fin 6)).deleteEdges {s(0, 1)} := by rfl

@[simp] theorem k6MinusEdge_adj {u v : Fin 6} :
    k6MinusEdge.Adj u v ↔ u ≠ v ∧ ¬ (u = 0 ∧ v = 1) ∧ ¬ (u = 1 ∧ v = 0) := by
  rw [k6MinusEdge_def, deleteEdges_adj, completeGraph_eq_top, top_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, not_or]

/-- Decidable adjacency on `k6MinusEdge`. -/
instance instDecidableRelK6MinusEdgeAdj : DecidableRel k6MinusEdge.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ¬ (u = 0 ∧ v = 1) ∧ ¬ (u = 1 ∧ v = 0)) k6MinusEdge_adj.symm

private def fin6PairEquiv (a b : Fin 6) : Fin 6 ≃ Fin 6 :=
  (Equiv.swap a 0).trans (Equiv.swap (Equiv.swap a 0 b) 1)

/-- Deleting any edge `s(a, b)` (`a ≠ b`) from `completeGraph (Fin 6)` yields a graph canonically
isomorphic to `k6MinusEdge`. -/
def k6DeletePairIso {a b : Fin 6} (hab : a ≠ b) :
    (completeGraph (Fin 6)).deleteEdges {s(a, b)} ≃g k6MinusEdge where
  toEquiv := fin6PairEquiv a b
  map_rel_iff' {u v} := by
    have h0 : fin6PairEquiv a b a = 0 := by revert a b hab; decide
    have h1 : fin6PairEquiv a b b = 1 := by revert a b hab; decide
    change k6MinusEdge.Adj (fin6PairEquiv a b u) (fin6PairEquiv a b v) ↔
      ((completeGraph (Fin 6)).deleteEdges {s(a, b)}).Adj u v
    simp only [k6MinusEdge_adj, deleteEdges_adj, completeGraph_eq_top, top_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, not_or, (fin6PairEquiv a b).injective.ne_iff]
    rw [← h0, ← h1, (fin6PairEquiv a b).injective.eq_iff, (fin6PairEquiv a b).injective.eq_iff,
      (fin6PairEquiv a b).injective.eq_iff, (fin6PairEquiv a b).injective.eq_iff]

/-- Deleting any edge `e ∈ (completeGraph (Fin 6)).edgeSet` produces a graph isomorphic to
`k6MinusEdge`. -/
theorem nonempty_iso_k6MinusEdge_of_mem_edgeSet {e : Sym2 (Fin 6)}
    (he : e ∈ (completeGraph (Fin 6)).edgeSet) :
    Nonempty ((completeGraph (Fin 6)).deleteEdges {e} ≃g k6MinusEdge) := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨k6DeletePairIso ((completeGraph (Fin 6)).mem_edgeSet.mp he)⟩

/-- `k6MinusEdge` is $4$-vertex-connected. -/
theorem isVertexConnected_four_k6MinusEdge : k6MinusEdge.IsVertexConnected 4 :=
  isVertexConnected_four_of_radius_two (by decide) (by decide)

/-- `k6MinusEdge` is not topologically planar since it contains $K_{3,3}$ as a spanning
subgraph. -/
theorem not_isTopologicallyPlanar_k6MinusEdge : ¬ k6MinusEdge.IsTopologicallyPlanar := by
  intro hplan
  let f : Copy (completeBipartiteGraph (Fin 3) (Fin 3)) k6MinusEdge :=
    { toHom :=
        { toFun := fun u ↦ match u with
            | .inl i => ⟨i.val, by omega⟩
            | .inr j => ⟨j.val + 3, by omega⟩
          map_rel' := fun {u w} hadj ↦ by
            (rcases u with i | i <;> fin_cases i) <;>
              (rcases w with j | j <;> fin_cases j) <;> simp_all }
      injective' := fun u w huw ↦ by
        (rcases u with i | i <;> fin_cases i) <;>
          (rcases w with j | j <;> fin_cases j) <;> simp_all }
  exact not_isTopologicallyPlanar_completeBipartiteGraph_fin3 (Copy.isTopologicallyPlanar f hplan)

/-- `k6MinusEdge` is $(K_{3,3}+v)$-minor-free by vertex cardinality (`6 < 7`). -/
theorem not_isMinor_k33PlusV_k6MinusEdge : ¬ IsMinor k33PlusV k6MinusEdge :=
  fun h ↦ absurd h.card_le (by decide)

/-- The $7$-vertex exceptional graph $\Gamma_1$ on `Fin 7` (`0..6` = $v_1, \dots, v_7$): vertex
`3` ($v_4$) is adjacent to all six other vertices, while `{0, 1, 2}` and `{4, 5, 6}` form
triangles joined by the matching `(0, 6)`, `(1, 5)`, `(2, 4)`. -/
def gamma1 : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧ (u = 3 ∨ v = 3 ∨ (u.val < 3 ∧ v.val < 3) ∨ (3 < u.val ∧ 3 < v.val) ∨
      u.val + v.val = 6)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `gamma1`. -/
theorem gamma1_def :
    gamma1 = SimpleGraph.mk
      (fun u v : Fin 7 ↦ u ≠ v ∧ (u = 3 ∨ v = 3 ∨ (u.val < 3 ∧ v.val < 3) ∨
        (3 < u.val ∧ 3 < v.val) ∨ u.val + v.val = 6))
      ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ := by rfl

@[simp] theorem gamma1_adj {u v : Fin 7} :
    gamma1.Adj u v ↔
      u ≠ v ∧ (u = 3 ∨ v = 3 ∨ (u.val < 3 ∧ v.val < 3) ∨ (3 < u.val ∧ 3 < v.val) ∨
        u.val + v.val = 6) := by rfl

/-- Decidable adjacency on `gamma1`. -/
instance instDecidableRelGamma1Adj : DecidableRel gamma1.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (u = 3 ∨ v = 3 ∨ (u.val < 3 ∧ v.val < 3) ∨ (3 < u.val ∧ 3 < v.val) ∨
      u.val + v.val = 6)) gamma1_adj.symm

/-- `gamma1` is $4$-vertex-connected. -/
theorem isVertexConnected_four_gamma1 : gamma1.IsVertexConnected 4 :=
  isVertexConnected_four_of_radius_two (by decide) (by decide)

/-- `gamma1` is not topologically planar since it contains $K_{3,3}$ as a minor. -/
theorem not_isTopologicallyPlanar_gamma1 : ¬ gamma1.IsTopologicallyPlanar := by
  intro hplan
  let B : Fin 3 ⊕ Fin 3 → Finset (Fin 7)
    | .inl 0 => {0}
    | .inl 1 => {1}
    | .inl 2 => {4}
    | .inr 0 => {2}
    | .inr 1 => {3}
    | .inr 2 => {5, 6}
  have hmin : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) gamma1 :=
    isMinor_k33_of_branchMap B (by decide) (by decide) (by decide) (by decide)
  exact hplan.not_isMinor_completeBipartiteGraph_fin3 hmin

/-- `gamma1` does not contain $K_{3,3}+v$ as a minor: any minor model on `7` vertices induces a
bijective spanning subgraph map, and examining the preimage of the apex `3` ($v_4$) rules out
every case via degree counts on the $3$-regular prism `gamma1 \ {3}` and $2$-colorability of
$K_{3,3}$. -/
theorem not_isMinor_k33PlusV_gamma1 : ¬ IsMinor k33PlusV gamma1 := by
  intro hmin
  obtain ⟨e, hadj⟩ := exists_equiv_of_isMinor_of_card_eq hmin (by decide)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, e.symm 3 = w₀ := ⟨e.symm 3, rfl⟩
  let H₀ := k33PlusV.induce {u : Option (Fin 3 ⊕ Fin 3) | u ≠ w₀}
  let G₀ := gamma1.induce {x : Fin 7 | x ≠ 3}
  let e₀ : {u : Option (Fin 3 ⊕ Fin 3) | u ≠ w₀} ≃ {x : Fin 7 | x ≠ 3} :=
    { toFun := fun u ↦ ⟨e u.1, fun h ↦ u.2 ((e.symm_apply_eq.mpr h.symm).symm.trans hw₀)⟩
      invFun := fun x ↦ ⟨e.symm x.1, fun h ↦ x.2 (e.symm.injective (h.trans hw₀.symm))⟩
      left_inv := fun u ↦ by ext; simp
      right_inv := fun x ↦ by ext; simp }
  have hadj₀ : ∀ u v, H₀.Adj u v → G₀.Adj (e₀ u) (e₀ v) := fun u v huv ↦ hadj u.1 v.1 huv
  have hdeg_le : ∀ u, H₀.degree u ≤ G₀.degree (e₀ u) := degree_le_of_adj_hom e₀ hadj₀
  have hG₀_deg : ∀ x : {x : Fin 7 | x ≠ 3}, G₀.degree x = 3 := by decide
  have hsum_le : ∑ u, H₀.degree u ≤ 18 := by
    calc ∑ u, H₀.degree u ≤ ∑ u, G₀.degree (e₀ u) := Finset.sum_le_sum fun u _ ↦ hdeg_le u
      _ = ∑ x, G₀.degree x := e₀.sum_comp (fun x ↦ G₀.degree x)
      _ = 18 := by decide
  have hdeg2_contra : ∀ u₂ : {u : Option (Fin 3 ⊕ Fin 3) | u ≠ w₀},
      H₀.degree u₂ = 2 → ∑ u, H₀.degree u = 18 → False := fun u₂ hu₂ hsum18 ↦ by
    have hrest : ∑ u ∈ Finset.univ.erase u₂, H₀.degree u ≤ 15 := by
      calc ∑ u ∈ Finset.univ.erase u₂, H₀.degree u
          ≤ ∑ _ ∈ Finset.univ.erase u₂, 3 :=
            Finset.sum_le_sum fun u _ ↦ (hdeg_le u).trans (hG₀_deg (e₀ u)).le
        _ = 15 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₂)]
          have hc : (Finset.univ : Finset {u : Option (Fin 3 ⊕ Fin 3) | u ≠ w₀}).card = 6 := by
            rw [Finset.card_univ]; rcases w₀ with _ | (a | b) <;>
              [decide; (fin_cases a <;> decide); (fin_cases b <;> decide)]
          rw [hc]; rfl
    have hsplit : H₀.degree u₂ + ∑ u ∈ Finset.univ.erase u₂, H₀.degree u = ∑ u, H₀.degree u :=
      Finset.add_sum_erase Finset.univ (fun u ↦ H₀.degree u) (Finset.mem_univ u₂)
    rw [hu₂, hsum18] at hsplit
    omega
  rcases w₀ with _ | (i | j)
  · have hH₀_deg : ∀ u : {u : Option (Fin 3 ⊕ Fin 3) | u ≠ none}, H₀.degree u = 3 := by decide
    have hiso_adj : ∀ u v, H₀.Adj u v ↔ G₀.Adj (e₀ u) (e₀ v) := fun u v ↦ by
      refine ⟨hadj₀ u v, fun hg ↦ ?_⟩
      have hsub : (H₀.neighborFinset u).map e₀.toEmbedding ⊆ G₀.neighborFinset (e₀ u) := by
        intro y hy; rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact (G₀.mem_neighborFinset _ _).mpr (hadj₀ u z ((H₀.mem_neighborFinset _ _).mp hz))
      have hcard_eq : ((H₀.neighborFinset u).map e₀.toEmbedding).card =
          (G₀.neighborFinset (e₀ u)).card := by
        rw [Finset.card_map, H₀.card_neighborFinset_eq_degree, G₀.card_neighborFinset_eq_degree,
          hH₀_deg u, hG₀_deg (e₀ u)]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      have hmem : e₀ v ∈ (H₀.neighborFinset u).map e₀.toEmbedding :=
        heq ▸ (G₀.mem_neighborFinset _ _).mpr hg
      rcases Finset.mem_map.mp hmem with ⟨z, hz, hze⟩
      exact e₀.injective hze ▸ (H₀.mem_neighborFinset _ _).mp hz
    let x0 : {x : Fin 7 | x ≠ 3} := ⟨0, by decide⟩
    let x1 : {x : Fin 7 | x ≠ 3} := ⟨1, by decide⟩
    let x2 : {x : Fin 7 | x ≠ 3} := ⟨2, by decide⟩
    have h01 : H₀.Adj (e₀.symm x0) (e₀.symm x1) := by
      rw [hiso_adj, e₀.apply_symm_apply, e₀.apply_symm_apply]; decide
    have h12 : H₀.Adj (e₀.symm x1) (e₀.symm x2) := by
      rw [hiso_adj, e₀.apply_symm_apply, e₀.apply_symm_apply]; decide
    have h02 : H₀.Adj (e₀.symm x0) (e₀.symm x2) := by
      rw [hiso_adj, e₀.apply_symm_apply, e₀.apply_symm_apply]; decide
    rcases ha : (e₀.symm x0).1 with _ | (a | a)
    · exact (e₀.symm x0).2 ha
    · rcases hb : (e₀.symm x1).1 with _ | (b | b)
      · exact (e₀.symm x1).2 hb
      · change k33PlusV.Adj (e₀.symm x0).1 (e₀.symm x1).1 at h01; rw [ha, hb] at h01; simp at h01
      · rcases hc : (e₀.symm x2).1 with _ | (c | c)
        · exact (e₀.symm x2).2 hc
        · change k33PlusV.Adj (e₀.symm x0).1 (e₀.symm x2).1 at h02
          rw [ha, hc] at h02; simp at h02
        · change k33PlusV.Adj (e₀.symm x1).1 (e₀.symm x2).1 at h12
          rw [hb, hc] at h12; simp at h12
    · rcases hb : (e₀.symm x1).1 with _ | (b | b)
      · exact (e₀.symm x1).2 hb
      · rcases hc : (e₀.symm x2).1 with _ | (c | c)
        · exact (e₀.symm x2).2 hc
        · change k33PlusV.Adj (e₀.symm x1).1 (e₀.symm x2).1 at h12
          rw [hb, hc] at h12; simp at h12
        · change k33PlusV.Adj (e₀.symm x0).1 (e₀.symm x2).1 at h02
          rw [ha, hc] at h02; simp at h02
      · change k33PlusV.Adj (e₀.symm x0).1 (e₀.symm x1).1 at h01; rw [ha, hb] at h01; simp at h01
  · fin_cases i
    · exact hdeg2_contra ⟨some (.inr 2), by decide⟩ (by decide) (by decide)
    · exact hdeg2_contra ⟨some (.inr 2), by decide⟩ (by decide) (by decide)
    · have hsum20 : ∑ u, H₀.degree u = 20 := by decide
      omega
  · fin_cases j
    · exact hdeg2_contra ⟨some (.inl 2), by decide⟩ (by decide) (by decide)
    · exact hdeg2_contra ⟨some (.inl 2), by decide⟩ (by decide) (by decide)
    · have hsum20 : ∑ u, H₀.degree u = 20 := by decide
      omega

/-- The $8$-vertex exceptional graph $\Gamma_2$ on `Fin 8` (`0, 1, 2` = $v_1, v_2, v_3$;
`3, 4, 5` = $v_5, v_6, v_7$; `6` = $a$; `7` = $b$): two disjoint $K_4$ cliques `{0, 1, 2, 7}`
and `{3, 4, 5, 6}` joined by the $4$-matching `(0, 5)`, `(1, 4)`, `(2, 3)`, `(6, 7)`. -/
def gamma2 : SimpleGraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧ (((u.val < 3 ∨ u = 7) ∧ (v.val < 3 ∨ v = 7)) ∨
      ((3 ≤ u.val ∧ u.val < 7) ∧ (3 ≤ v.val ∧ v.val < 7)) ∨
      (u.val + v.val) % 8 = 5)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hm
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (by omega))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `gamma2`. -/
theorem gamma2_def :
    gamma2 = SimpleGraph.mk
      (fun u v : Fin 8 ↦ u ≠ v ∧ (((u.val < 3 ∨ u = 7) ∧ (v.val < 3 ∨ v = 7)) ∨
        ((3 ≤ u.val ∧ u.val < 7) ∧ (3 ≤ v.val ∧ v.val < 7)) ∨
        (u.val + v.val) % 8 = 5))
      ⟨fun _ _ h ↦ ⟨h.1.symm, by
        rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hm
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inr (Or.inr (by omega))⟩⟩
      ⟨fun _ h ↦ h.1 rfl⟩ := by rfl

@[simp] theorem gamma2_adj {u v : Fin 8} :
    gamma2.Adj u v ↔
      u ≠ v ∧ (((u.val < 3 ∨ u = 7) ∧ (v.val < 3 ∨ v = 7)) ∨
        ((3 ≤ u.val ∧ u.val < 7) ∧ (3 ≤ v.val ∧ v.val < 7)) ∨
        (u.val + v.val) % 8 = 5) := by rfl

/-- Decidable adjacency on `gamma2`. -/
instance instDecidableRelGamma2Adj : DecidableRel gamma2.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (((u.val < 3 ∨ u = 7) ∧ (v.val < 3 ∨ v = 7)) ∨
      ((3 ≤ u.val ∧ u.val < 7) ∧ (3 ≤ v.val ∧ v.val < 7)) ∨
      (u.val + v.val) % 8 = 5)) gamma2_adj.symm

/-- `gamma2` is $4$-vertex-connected. -/
theorem isVertexConnected_four_gamma2 : gamma2.IsVertexConnected 4 :=
  isVertexConnected_four_of_radius_two (by decide) (by decide)

/-- `gamma2` is not topologically planar since it contains $K_{3,3}$ as a minor. -/
theorem not_isTopologicallyPlanar_gamma2 : ¬ gamma2.IsTopologicallyPlanar := by
  intro hplan
  let B : Fin 3 ⊕ Fin 3 → Finset (Fin 8)
    | .inl 0 => {0}
    | .inl 1 => {1}
    | .inl 2 => {3}
    | .inr 0 => {2}
    | .inr 1 => {4, 5}
    | .inr 2 => {6, 7}
  have hmin : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) gamma2 :=
    isMinor_k33_of_branchMap B (by decide) (by decide) (by decide) (by decide)
  exact hplan.not_isMinor_completeBipartiteGraph_fin3 hmin

/-- The $8$-vertex graph $\Gamma_3$ obtained by adding the edge `s(0, 6)` ($v_1 a$) to
`gamma2`. -/
def gamma3 : SimpleGraph (Fin 8) := gamma2 ⊔ SimpleGraph.fromEdgeSet {s(0, 6)}

/-- Definitional expansion of `gamma3`. -/
theorem gamma3_def : gamma3 = gamma2 ⊔ SimpleGraph.fromEdgeSet {s(0, 6)} := by rfl

@[simp] theorem gamma3_adj {u v : Fin 8} :
    gamma3.Adj u v ↔ gamma2.Adj u v ∨ (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0) := by
  rw [gamma3_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine or_congr_right ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Decidable adjacency on `gamma3`. -/
instance instDecidableRelGamma3Adj : DecidableRel gamma3.Adj :=
  fun u v ↦ decidable_of_iff
    (gamma2.Adj u v ∨ (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0)) gamma3_adj.symm

/-- `gamma3` strictly contains `gamma2` as a spanning subgraph (`gamma2 < gamma3`). -/
theorem gamma2_lt_gamma3 : gamma2 < gamma3 := by
  refine lt_of_le_of_ne (gamma3_def ▸ le_sup_left) fun h ↦ ?_
  have hadj : gamma3.Adj 0 6 := by simp
  rw [← h] at hadj
  revert hadj; decide

/-- `gamma3` is $4$-vertex-connected. -/
theorem isVertexConnected_four_gamma3 : gamma3.IsVertexConnected 4 :=
  isVertexConnected_four_of_radius_two (by decide) (by decide)

end Papers.arxiv_2310_12283
