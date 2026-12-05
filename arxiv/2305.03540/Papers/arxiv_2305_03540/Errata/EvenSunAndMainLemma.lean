module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03540.Errata.SimplicialAndNeighborhood

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Errata 7–8 Counterexamples: Even $8$-Sun and Minimal $S$-Imperfect Chordal Graph Without $3$-Sun

Formal Lean 4 counterexamples on genuine `SimpleGraph` carriers for Errata 7 and 8 in
Ravindra, Ghosh, and Abraham, *Odd sun-free Triangulated Graphs are $S$-perfect*
(`main.tex`, `arXiv:2305.03540v1`).

## Main declarations

- **Erratum 8 (Lemma `\ref{mainlemma}` — minimal $S$-imperfect chordal graph with no $3$-sun)**:
  `isChordal_completeSunFin_five`, `sIndepNumber_completeSunFin_five`,
  `dominationNumber_completeSunFin_five`, `isMinimalSImperfect_completeSunFin_five`,
  `not_isSPerfect_completeSunFin_five`, `isSimplicial_completeSunFin_five_inr_zero`,
  `incomparable_neighborSets_completeSunFin_five`,
  `incomparable_closedNeighborSets_completeSunFin_five`,
  `not_hasInducedSun_three_completeSunFin_five`.
- **Erratum 7 (Lemma `\ref{evensunlemma}` — 3-sun-free triangulated $8$-sun)**:
  `g16Nbrs`, `g16Graph`, `isChordal_g16Graph`, `isSun_g16Graph_eight`,
  `not_hasInducedSun_three_g16Graph`, `completeSunFinFiveEmbeddingG16`,
  `not_isSPerfect_g16Graph`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`): lines 223–244.

## Formalization Notes

Formal counterexamples for Errata 7 and 8 of `arXiv:2305.03540v1`.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### Erratum 8 (Lemma `\ref{mainlemma}`: minimal $S$-imperfect chordal, no $3$-sun) -/

section Erratum8

/-- `completeSunFin 5` is chordal. -/
theorem isChordal_completeSunFin_five : (completeSunFin 5).IsChordal := isChordal_completeSunFin

/-- The $S$-independence number of `completeSunFin 5` is `2`. -/
theorem sIndepNumber_completeSunFin_five : sIndepNumber (completeSunFin 5) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hcard⟩ := exists_isSIndepSet_card_eq_sIndepNumber (completeSunFin 5)
    rw [← hcard]
    by_cases hinl : ∃ c : Fin 5, Sum.inl c ∈ T
    · obtain ⟨c, hc⟩ := hinl
      have hsub : T ⊆ {.inl c} := fun y hy ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦ by
        rcases y with d | i
        · exact errata_not_both_cl_at hT (.inl c) hc hy (Ne.symm hne) (Or.inl rfl)
            (Or.inr ((completeSunFin_adj_inl_inl d c).mpr fun h ↦ hne (congrArg Sum.inl h)))
        · exact errata_not_both_cl_at hT (.inl i) hc hy (Ne.symm hne)
            ((eq_or_ne c i).elim (fun h ↦ Or.inl (congrArg Sum.inl h.symm))
              (fun h ↦ Or.inr ((completeSunFin_adj_inl_inl c i).mpr h)))
            (Or.inr ((completeSunFin_adj_inr_inl i i).mpr (Or.inl rfl))))
      exact (Finset.card_le_card hsub).trans (by simp)
    · push Not at hinl; by_contra! hlt
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
      have to_inr {w : Fin 5 ⊕ Fin 5} (hw : w ∈ T) : ∃ i : Fin 5, w = .inr i := by
        rcases w with i | i
        · exact (hinl i hw).elim
        · exact ⟨i, rfl⟩
      obtain ⟨a, rfl⟩ := to_inr hx; obtain ⟨b, rfl⟩ := to_inr hy; obtain ⟨d, rfl⟩ := to_inr hz
      have adj_contra {p q : Fin 5} (hp : .inr p ∈ T) (hq : .inr q ∈ T)
          (hpq : (cycleGraph 5).Adj p q) : False := by
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hpq with rfl | rfl
        · exact errata_not_both_cl_at hT (.inl (p + 1)) hp hq (Sum.inr_injective.ne hpq.ne)
            (Or.inr (by simp)) (Or.inr (by simp))
        · exact errata_not_both_cl_at hT (.inl (q + 1)) hq hp (Sum.inr_injective.ne hpq.ne.symm)
            (Or.inr (by simp)) (Or.inr (by simp))
      rcases (by decide : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w →
          (cycleGraph 5).Adj u v ∨ (cycleGraph 5).Adj v w ∨ (cycleGraph 5).Adj w u) a b d
          (fun h ↦ hxy (congrArg Sum.inr h)) (fun h ↦ hxz (congrArg Sum.inr h))
          (fun h ↦ hyz (congrArg Sum.inr h)) with h | h | h
      exacts [adj_contra hx hy h, adj_contra hy hz h, adj_contra hz hx h]
  · simpa using card_le_sIndepNumber_of_isSIndepSet
      (errata_isSIndep_disjoint_check (completeSunFin 5) {.inr 0, .inr 2} (by decide))

/-- The domination number of `completeSunFin 5` is `3`. -/
theorem dominationNumber_completeSunFin_five : (completeSunFin 5).dominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hdom : ∀ u : Fin 5 ⊕ Fin 5, u ∈ ({.inl 0, .inl 2, .inl 4} : Finset (Fin 5 ⊕ Fin 5)) ∨
        ∃ v ∈ ({.inl 0, .inl 2, .inl 4} : Finset (Fin 5 ⊕ Fin 5)),
          (completeSunFin 5).Adj u v := by decide
    simpa using (completeSunFin 5).dominationNumber_le_of_isDominatingSet
      (fun u hu ↦ (hdom u).resolve_left hu)
  · by_contra! hlt
    obtain ⟨D, hD, hcard⟩ := (completeSunFin 5).exists_isDominatingSet_card_eq_dominationNumber
    let hit (d : Fin 5 ⊕ Fin 5) : Finset (Fin 5) :=
      Finset.univ.filter fun i : Fin 5 ↦ d = .inr i ∨ (completeSunFin 5).Adj (.inr i) d
    have hhit_le : ∀ d : Fin 5 ⊕ Fin 5, (hit d).card ≤ 2 := by decide
    have hle4 : (D.biUnion hit).card ≤ 4 := by
      calc (D.biUnion hit).card ≤ ∑ d ∈ D, (hit d).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ D, 2 := Finset.sum_le_sum fun d _ ↦ hhit_le d
        _ = 2 * D.card := by simp [mul_comm]
        _ ≤ 4 := by omega
    obtain ⟨i, hi⟩ : ∃ i : Fin 5, i ∉ D.biUnion hit := by
      by_contra! hall
      have h5 : (Finset.univ : Finset (Fin 5)).card ≤ (D.biUnion hit).card :=
        Finset.card_le_card fun i _ ↦ hall i
      simp only [Finset.card_fin] at h5; omega
    by_cases hir : (.inr i : Fin 5 ⊕ Fin 5) ∈ D
    · exact hi (Finset.mem_biUnion.mpr
        ⟨.inr i, hir, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
    · obtain ⟨d, hdD, hadj⟩ := hD (.inr i) hir
      exact hi (Finset.mem_biUnion.mpr
        ⟨d, hdD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hadj⟩⟩)

/-- `completeSunFin 5` is minimal $S$-imperfect. -/
theorem isMinimalSImperfect_completeSunFin_five : IsMinimalSImperfect (completeSunFin 5) :=
  ⟨by rw [dominationNumber_completeSunFin_five, sIndepNumber_completeSunFin_five]; decide,
   fun v ↦ isSPerfect_of_isBalanced_closedNeighborMatrix
     (errata_isBalanced_closedNeighborMatrix_deleteVertex_completeSunFin (Or.inr rfl) v)⟩

/-- `completeSunFin 5` is not $S$-perfect. -/
theorem not_isSPerfect_completeSunFin_five : ¬ IsSPerfect (completeSunFin 5) :=
  isMinimalSImperfect_completeSunFin_five.not_isSPerfect

/-- Vertex `.inr 0` is simplicial in `completeSunFin 5`. -/
theorem isSimplicial_completeSunFin_five_inr_zero : (completeSunFin 5).IsSimplicial (.inr 0) :=
  isSimplicial_completeSunFin_inr 0

/-- The neighbors `.inl 0` and `.inl 1` of `.inr 0` in `completeSunFin 5` have incomparable open
neighborhoods. -/
theorem incomparable_neighborSets_completeSunFin_five :
    ∃ u w : Fin 5 ⊕ Fin 5, (completeSunFin 5).Adj (.inr 0) u ∧ (completeSunFin 5).Adj (.inr 0) w ∧
      ¬ (completeSunFin 5).neighborSet u ⊆ (completeSunFin 5).neighborSet w ∧
      ¬ (completeSunFin 5).neighborSet w ⊆ (completeSunFin 5).neighborSet u := by
  refine ⟨.inl 0, .inl 1, by decide, by decide, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact absurd (h (show (.inr 4 : Fin 5 ⊕ Fin 5) ∈ (completeSunFin 5).neighborSet (.inl 0) by
      decide)) (by decide)
  · exact absurd (h (show (.inr 1 : Fin 5 ⊕ Fin 5) ∈ (completeSunFin 5).neighborSet (.inl 1) by
      decide)) (by decide)

/-- The neighbors `.inl 0` and `.inl 1` of `.inr 0` in `completeSunFin 5` have incomparable closed
neighborhoods. -/
theorem incomparable_closedNeighborSets_completeSunFin_five :
    ∃ u w : Fin 5 ⊕ Fin 5, (completeSunFin 5).Adj (.inr 0) u ∧ (completeSunFin 5).Adj (.inr 0) w ∧
      ¬ (completeSunFin 5).closedNeighborSet u ⊆ (completeSunFin 5).closedNeighborSet w ∧
      ¬ (completeSunFin 5).closedNeighborSet w ⊆ (completeSunFin 5).closedNeighborSet u := by
  refine ⟨.inl 0, .inl 1, by decide, by decide, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h (((completeSunFin 5).mem_closedNeighborSet (.inl 0) (.inr 4)).mpr
      (Or.inr (by decide)))
    rw [mem_closedNeighborSet] at h1; exact absurd h1 (by decide)
  · have h1 := h (((completeSunFin 5).mem_closedNeighborSet (.inl 1) (.inr 1)).mpr
      (Or.inr (by decide)))
    rw [mem_closedNeighborSet] at h1; exact absurd h1 (by decide)

/-- `completeSunFin 5` contains no induced `3`-sun (refuting Lemma `\ref{mainlemma}`). -/
theorem not_hasInducedSun_three_completeSunFin_five : ¬ HasInducedSun (completeSunFin 5) 3 :=
  not_hasInducedSun_three_completeSunFin (by decide)

end Erratum8

/-! ### Erratum 7 (Lemma `\ref{evensunlemma}`: 3-sun-free triangulated $8$-sun) -/

section Erratum7

/-- Adjacency list of `g16Graph` on `Fin 16`. -/
def g16Nbrs (u : Fin 16) : List (Fin 16) :=
  match u.val with
  | 0 => [1, 2, 3, 4, 5, 6, 7, 8, 15] | 1 => [0, 2, 3, 4, 8, 9] | 2 => [0, 1, 3, 4, 9, 10]
  | 3 => [0, 1, 2, 4, 10, 11] | 4 => [0, 1, 2, 3, 5, 6, 7, 11, 12] | 5 => [0, 4, 6, 7, 12, 13]
  | 6 => [0, 4, 5, 7, 13, 14] | 7 => [0, 4, 5, 6, 14, 15] | 8 => [0, 1] | 9 => [1, 2]
  | 10 => [2, 3] | 11 => [3, 4] | 12 => [4, 5] | 13 => [5, 6] | 14 => [6, 7]
  | 15 => [7, 0] | _ => []

/-- `16`-vertex `3`-sun-free triangulated $8$-sun containing `completeSunFin 5` as an induced
subgraph, refuting Lemma `\ref{evensunlemma}` of `arXiv:2305.03540v1`. -/
def g16Graph : SimpleGraph (Fin 16) where
  Adj u v := v ∈ g16Nbrs u
  symm := ⟨fun u v h ↦ (by decide : ∀ a : Fin 16, ∀ b ∈ g16Nbrs a, a ∈ g16Nbrs b) u v h⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `g16Graph`. -/
instance instDecidableRelG16GraphAdj : DecidableRel g16Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (v ∈ g16Nbrs u))

lemma g16Graph_def :
    g16Graph = ⟨fun u v ↦ v ∈ g16Nbrs u, g16Graph.symm, g16Graph.loopless⟩ := rfl

@[simp, grind =] lemma g16Graph_adj (u v : Fin 16) : g16Graph.Adj u v ↔ v ∈ g16Nbrs u := Iff.rfl

private lemma g16_walk_hits_sep : ∀ {a b : Fin 16} (q : g16Graph.Walk a b),
    (∀ z ∈ q.support, z.val < 8) →
    ((1 ≤ a.val ∧ a.val ≤ 3) ∧ (5 ≤ b.val ∧ b.val ≤ 7) ∨
     (5 ≤ a.val ∧ a.val ≤ 7) ∧ (1 ≤ b.val ∧ b.val ≤ 3)) →
    (0 : Fin 16) ∈ q.support ∨ (4 : Fin 16) ∈ q.support
  | _, _, .nil, _, hsep => by rcases hsep with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  | a, b, .cons (v := m) hadj q, hlt8, hsep => by
    have ha8 := hlt8 a List.mem_cons_self
    have hm8 := hlt8 m (List.mem_cons_of_mem _ q.start_mem_support)
    have hstep : ∀ u v : Fin 16, u.val < 8 → v.val < 8 → g16Graph.Adj u v →
        (1 ≤ u.val ∧ u.val ≤ 3 → v.val < 5) ∧ (5 ≤ u.val ∧ u.val ≤ 7 → v = 0 ∨ 4 ≤ v.val) :=
      fun u ↦ by fin_cases u <;> decide
    rcases eq_or_ne m 0 with rfl | hm0
    · exact Or.inl (List.mem_cons_of_mem _ q.start_mem_support)
    · rcases eq_or_ne m 4 with rfl | hm4
      · exact Or.inr (List.mem_cons_of_mem _ q.start_mem_support)
      · have hrec : ((1 ≤ m.val ∧ m.val ≤ 3) ∧ (5 ≤ b.val ∧ b.val ≤ 7)) ∨
            ((5 ≤ m.val ∧ m.val ≤ 7) ∧ (1 ≤ b.val ∧ b.val ≤ 3)) := by
          have hm0' : m.val ≠ 0 := fun h ↦ hm0 (Fin.ext h)
          have hm4' : m.val ≠ 4 := fun h ↦ hm4 (Fin.ext h)
          rcases hsep with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have := (hstep a m ha8 hm8 hadj).1 ha; exact Or.inl ⟨⟨by omega, by omega⟩, hb⟩
          · rcases (hstep a m ha8 hm8 hadj).2 ha with rfl | _
            · exact absurd rfl hm0
            · exact Or.inr ⟨⟨by omega, by omega⟩, hb⟩
        exact (g16_walk_hits_sep q (fun z hz ↦ hlt8 z (List.mem_cons_of_mem _ hz)) hrec).imp
          (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- `g16Graph` is chordal (triangulated). -/
theorem isChordal_g16Graph : g16Graph.IsChordal := by
  intro u c hc hlen hcl
  have hsimp : ∀ w : Fin 16, 8 ≤ w.val → g16Graph.IsSimplicial w := fun w hw a ha b hb hne ↦
    (by decide : ∀ w : Fin 16, 8 ≤ w.val → ∀ a ∈ g16Nbrs w, ∀ b ∈ g16Nbrs w,
      a ≠ b → g16Graph.Adj a b) w hw a ha b hb hne
  have hlt8 : ∀ w ∈ c.support, w.val < 8 := fun w hw ↦ by
    by_contra! hge
    exact errata_not_isSimplicial_of_mem_support_isChordless hc hlen hcl hw (hsimp w hge)
  obtain ⟨hne, hnotMem⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
  by_cases hx : ∃ x ∈ c.support, 1 ≤ x.val ∧ x.val ≤ 3
  · by_cases hy : ∃ y ∈ c.support, 5 ≤ y.val ∧ y.val ≤ 7
    · obtain ⟨x, hx_mem, hx_rng⟩ := hx; obtain ⟨y, hy_mem, hy_rng⟩ := hy
      let c' := c.rotate x hx_mem; have hc' : c'.IsCycle := hc.rotate hx_mem
      have hcl' : c'.IsChordless := errata_isChordless_rotate hcl hx_mem
      have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx_mem).mpr hy_mem
      let p₁ := c'.takeUntil y hy'; let p₂ := c'.dropUntil y hy'
      have hspec : p₁.append p₂ = c' := c'.take_spec hy'
      have hlt8' : ∀ z ∈ c'.support, z.val < 8 := fun z hz ↦
        hlt8 z ((c.mem_support_rotate_iff x hx_mem).mp hz)
      have h1_hit := g16_walk_hits_sep p₁
        (fun z hz ↦ hlt8' z (c'.support_takeUntil_subset_support hy' hz)) (Or.inl ⟨hx_rng, hy_rng⟩)
      have h2_hit := g16_walk_hits_sep p₂
        (fun z hz ↦ hlt8' z (c'.support_dropUntil_subset_support hy' hz)) (Or.inr ⟨hy_rng, hx_rng⟩)
      have hdisj : ∀ a ∈ p₁.support.tail, a ∉ p₂.support.tail := fun a ha hb ↦ by
        have hnd := hc'.support_nodup
        rw [← hspec, Walk.tail_support_append, List.nodup_append] at hnd
        exact hnd.2.2 a ha a hb rfl
      have hnot_both {z : Fin 16} (hzx : z ≠ x) (hzy : z ≠ y)
          (hz1 : z ∈ p₁.support) (hz2 : z ∈ p₂.support) : False :=
        hdisj _ ((List.mem_cons.mp (p₁.cons_tail_support.symm ▸ hz1)).resolve_left hzx)
          ((List.mem_cons.mp (p₂.cons_tail_support.symm ▸ hz2)).resolve_left hzy)
      have h0mem : (0 : Fin 16) ∈ c'.support := by
        rcases h1_hit with h | h
        · exact c'.support_takeUntil_subset_support hy' h
        · rcases h2_hit with h' | h'
          · exact c'.support_dropUntil_subset_support hy' h'
          · exact (hnot_both (by omega) (by omega) h h').elim
      have h4mem : (4 : Fin 16) ∈ c'.support := by
        rcases h1_hit with h | h
        · rcases h2_hit with h' | h'
          · exact (hnot_both (by omega) (by omega) h h').elim
          · exact c'.support_dropUntil_subset_support hy' h'
        · exact c'.support_takeUntil_subset_support hy' h
      have he04 : s(0, 4) ∈ c'.edges := hcl'.mem_edges h0mem h4mem (by decide)
      rw [← hspec, Walk.edges_append, List.mem_append] at he04
      rcases he04 with h | h
      · rcases h2_hit with h' | h'
        exacts [hnot_both (by omega) (by omega) (p₁.fst_mem_support_of_mem_edges h) h',
          hnot_both (by omega) (by omega) (p₁.snd_mem_support_of_mem_edges h) h']
      · rcases h1_hit with h' | h'
        exacts [hnot_both (by omega) (by omega) h' (p₂.fst_mem_support_of_mem_edges h),
          hnot_both (by omega) (by omega) h' (p₂.snd_mem_support_of_mem_edges h)]
    · push Not at hy
      have hadj : g16Graph.Adj u (c.getVert 2) := (fun a ↦ by fin_cases a <;> decide :
        ∀ a b : Fin 16, a.val < 8 → b.val < 8 → (5 ≤ a.val → 7 < a.val) →
        (5 ≤ b.val → 7 < b.val) → a ≠ b → g16Graph.Adj a b) u (c.getVert 2)
        (hlt8 u c.start_mem_support) (hlt8 _ (c.getVert_mem_support 2))
        (hy u c.start_mem_support) (hy _ (c.getVert_mem_support 2)) hne
      exact hnotMem (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) hadj)
  · push Not at hx
    have hadj : g16Graph.Adj u (c.getVert 2) := (fun a ↦ by fin_cases a <;> decide :
      ∀ a b : Fin 16, a.val < 8 → b.val < 8 → (1 ≤ a.val → 3 < a.val) →
      (1 ≤ b.val → 3 < b.val) → a ≠ b → g16Graph.Adj a b) u (c.getVert 2)
      (hlt8 u c.start_mem_support) (hlt8 _ (c.getVert_mem_support 2))
      (hx u c.start_mem_support) (hx _ (c.getVert_mem_support 2)) hne
    exact hnotMem (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) hadj)

/-- `g16Graph` is an $8$-sun. -/
theorem isSun_g16Graph_eight : IsSun g16Graph 8 := by
  let v : Fin 8 → Fin 16 := fun i ↦ ⟨i.val, by omega⟩
  let u : Fin 8 → Fin 16 := fun i ↦ ⟨i.val + 8, by omega⟩
  have hbij : Function.Bijective (Sum.elim v u) := Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ if h : x.val < 8 then .inl ⟨x.val, h⟩ else .inr ⟨x.val - 8, by omega⟩,
      by rintro (i | i) <;> simp [v, u],
      by
        intro x
        by_cases h : x.val < 8
        · simp [v, u, h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr, u]; exact Fin.ext (by dsimp; omega)⟩
  exact ⟨by omega, v, u, hbij, by decide, by decide⟩

private def g16ToC2 (x : Fin 16) : Fin 5 :=
  if x.val = 0 then 0 else ⟨(x.val - 3) % 5, Nat.mod_lt _ (by decide)⟩

private def g16IsC2W (w : Fin 16) : Bool := (1 ≤ w.val && w.val ≤ 3) || 8 ≤ w.val
private def g16IsC2 (x : Fin 16) : Bool := x == 0 || (4 ≤ x.val && x.val < 8)
private def g16C2Edge (a b : Fin 16) : Bool :=
  ([(0, 4), (4, 0), (4, 5), (5, 4), (5, 6), (6, 5), (6, 7), (7, 6),
    (7, 0), (0, 7)] : List (Fin 16 × Fin 16)).any fun p ↦ p.1 == a && p.2 == b

private lemma g16_c2_nbr_pair_bool : ∀ w : Fin 16, g16IsC2W w = true →
    ∀ a ∈ g16Nbrs w, ∀ b ∈ g16Nbrs w, g16IsC2 a = true → g16IsC2 b = true →
    a ≠ b → g16C2Edge a b = true := by decide

private lemma g16_c2_pair_adj {w a b : Fin 16} (hw : (1 ≤ w.val ∧ w.val ≤ 3) ∨ 8 ≤ w.val)
    (ha : a ∈ g16Nbrs w) (hb : b ∈ g16Nbrs w)
    (ha2 : a.val = 0 ∨ (4 ≤ a.val ∧ a.val < 8)) (hb2 : b.val = 0 ∨ (4 ≤ b.val ∧ b.val < 8))
    (hne : a ≠ b) : (cycleGraph 5).Adj (g16ToC2 a) (g16ToC2 b) := by
  have h := g16_c2_nbr_pair_bool w
    (by simp only [g16IsC2W, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact hw)
    a ha b hb
    (by simp only [g16IsC2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Fin.ext_iff, Fin.val_zero]; exact ha2)
    (by simp only [g16IsC2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Fin.ext_iff, Fin.val_zero]; exact hb2)
    hne
  simp only [g16C2Edge, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `g16Graph` contains no induced `3`-sun. -/
theorem not_hasInducedSun_three_g16Graph : ¬ HasInducedSun g16Graph 3 := by
  intro h; obtain ⟨v, u, hinj, hv, hu⟩ := errata_exists_three_sun_witness h
  have hv_inj : Function.Injective v := fun i j hij ↦ Sum.inl.inj
    (hinj (show Sum.elim v u (.inl i) = Sum.elim v u (.inl j) from hij))
  have hv8 : ∀ r : Fin 3, (v r).val < 8 := fun r ↦ by
    by_contra! hge
    obtain ⟨a, b, hsub⟩ := (by decide : ∀ c : Fin 16, 8 ≤ c.val → ∃ a b : Fin 16,
      ∀ w : Fin 16, g16Graph.Adj c w → w = a ∨ w = b) (v r) hge
    exact errata_not_mem_two_set_of_three_sun_core hinj hv hu r hsub
  have hedge : ∀ a b : Fin 16, a.val < 8 → b.val < 8 → g16Graph.Adj a b →
      (a.val < 5 ∧ b.val < 5) ∨ ((a.val = 0 ∨ 4 ≤ a.val) ∧ (b.val = 0 ∨ 4 ≤ b.val)) :=
    fun a ↦ by fin_cases a <;> decide
  have hc1_or_c2 : (∀ r : Fin 3, (v r).val < 5) ∨
      (∀ r : Fin 3, (v r).val = 0 ∨ 4 ≤ (v r).val) := by
    by_cases h13 : ∃ r : Fin 3, 1 ≤ (v r).val ∧ (v r).val ≤ 3
    · left; obtain ⟨r₀, hr₀⟩ := h13; intro r
      rcases eq_or_ne r r₀ with rfl | hne
      · omega
      · have hadj : g16Graph.Adj (v r₀) (v r) := by
          have hr' : r = r₀ + 1 ∨ r = r₀ + 2 := by
            revert hne; fin_cases r <;> fin_cases r₀ <;> decide
          rcases hr' with rfl | rfl
          · exact hv r₀
          · exact ((show (r₀ + 2) + 1 = r₀ by fin_cases r₀ <;> decide) ▸ hv (r₀ + 2)).symm
        rcases hedge (v r₀) (v r) (hv8 r₀) (hv8 r) hadj with h | h
        · exact h.2
        · omega
    · push Not at h13; right; intro r; have := h13 r; have := hv8 r; omega
  rcases hc1_or_c2 with hC1 | hC2
  · have hu_out : ∀ r : Fin 3, 5 ≤ (u r).val := fun r ↦ by
      by_contra! hlt
      have hne : u r ≠ v (r + 2) := fun heq ↦ by
        cases hinj (show Sum.elim v u (.inl (r + 2)) = Sum.elim v u (.inr r) from heq.symm)
      have hadj := (fun x ↦ by fin_cases x <;> decide :
        ∀ x y : Fin 16, x.val < 5 → y.val < 5 → x ≠ y → g16Graph.Adj x y)
        (u r) (v (r + 2)) hlt (hC1 (r + 2)) hne
      have hnadj : ¬ g16Graph.Adj (u r) (v (r + 2)) := by rw [hu r (r + 2)]; fin_cases r <;> decide
      exact hnadj hadj
    have hc5 : ∀ r : Fin 3, (cycleGraph 5).Adj ⟨(v r).val, hC1 r⟩ ⟨(v (r + 1)).val, hC1 (r + 1)⟩ :=
      fun r ↦ (by decide : ∀ w : Fin 16, 5 ≤ w.val → ∀ a ∈ g16Nbrs w, ∀ b ∈ g16Nbrs w,
        (ha : a.val < 5) → (hb : b.val < 5) → a ≠ b →
        (cycleGraph 5).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩) (u r) (hu_out r) (v r)
        ((hu r r).mpr (Or.inl rfl)) (v (r + 1)) ((hu r (r + 1)).mpr (Or.inr rfl))
        (hC1 r) (hC1 (r + 1)) (hv_inj.ne (by fin_cases r <;> decide))
    exact (by decide : ∀ x y z : Fin 5,
      ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj y z ∧ (cycleGraph 5).Adj z x))
      _ _ _ ⟨hc5 0, hc5 1, hc5 2⟩
  · have hu_out : ∀ r : Fin 3, (1 ≤ (u r).val ∧ (u r).val ≤ 3) ∨ 8 ≤ (u r).val := fun r ↦ by
      by_contra! hnot
      have hC2u : (u r).val = 0 ∨ (4 ≤ (u r).val ∧ (u r).val < 8) := by omega
      have hne : u r ≠ v (r + 2) := fun heq ↦ by
        cases hinj (show Sum.elim v u (.inl (r + 2)) = Sum.elim v u (.inr r) from heq.symm)
      have hadj := (fun x ↦ by fin_cases x <;> decide :
        ∀ x y : Fin 16, (x.val = 0 ∨ (4 ≤ x.val ∧ x.val < 8)) →
        (y.val = 0 ∨ (4 ≤ y.val ∧ y.val < 8)) → x ≠ y → g16Graph.Adj x y)
        (u r) (v (r + 2)) hC2u ((hC2 (r + 2)).imp id fun h ↦ ⟨h, hv8 (r + 2)⟩) hne
      have hnadj : ¬ g16Graph.Adj (u r) (v (r + 2)) := by rw [hu r (r + 2)]; fin_cases r <;> decide
      exact hnadj hadj
    have hc5 : ∀ r : Fin 3, (cycleGraph 5).Adj (g16ToC2 (v r)) (g16ToC2 (v (r + 1))) := fun r ↦
      g16_c2_pair_adj (hu_out r) ((hu r r).mpr (Or.inl rfl)) ((hu r (r + 1)).mpr (Or.inr rfl))
        ((hC2 r).imp id fun h ↦ ⟨h, hv8 r⟩) ((hC2 (r + 1)).imp id fun h ↦ ⟨h, hv8 (r + 1)⟩)
        (hv_inj.ne (by fin_cases r <;> decide))
    exact (by decide : ∀ x y z : Fin 5,
      ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj y z ∧ (cycleGraph 5).Adj z x))
      _ _ _ ⟨hc5 0, hc5 1, hc5 2⟩

/-- Induced embedding of `completeSunFin 5` into `g16Graph` via
`[0, 1, 2, 3, 4, 8, 9, 10, 11, 5]`. -/
def completeSunFinFiveEmbeddingG16 : completeSunFin 5 ↪g g16Graph where
  toFun
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3 | .inl 4 => 4
    | .inr 0 => 8 | .inr 1 => 9 | .inr 2 => 10 | .inr 3 => 11 | .inr 4 => 5
  inj' := by decide
  map_rel_iff' := by decide

/-- `g16Graph` is not $S$-perfect, refuting Lemma `\ref{evensunlemma}` of `arXiv:2305.03540v1`. -/
theorem not_isSPerfect_g16Graph : ¬ IsSPerfect g16Graph := fun h ↦
  not_isSPerfect_completeSunFin_five (h.of_embedding completeSunFinFiveEmbeddingG16)

end Erratum7

end Papers.arxiv_2305_03540
