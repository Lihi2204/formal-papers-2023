module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.HereditaryChar
public import Papers.arxiv_2301_01696.InducedEdgeCol

import Mathlib.Tactic.Linarith

/-!
# Section 3.2: `P_2`-Packings (`lem:odd_fractures`, `lem:isolate_P2`, `lem:P2_hardness`)

This module formalizes the combinatorial characterization and fine-grained `rETH` lower bound for
`P_2`-packings (`p2PackingClass ⊆ ℋ`):

1. **Odd/2-2 fractures (`IsTwoTwoSplit`)**: for any 4-regular graph `H`, a fracture `ρ` of its
   1-subdivision `H^2 = subdivGraph H` splits every degree-4 original vertex into two blocks of
   size 2 and every degree-2 subdivision vertex into two singleton blocks.
2. **Cardinality (`lem:odd_fractures`)**: `{ρ // IsTwoTwoSplit H ρ} ≃ (Fin |V(H)| → Fin 3)`, so
   there are `3^{|V(H)|}` such fractures (always odd!).
3. **Isolation (`lem:isolate_P2`)**: among 2-block fractures `ρ` of `subdivGraph H`,
   `subdivGraph H ♯ ρ ≃g (2 |V(H)|) P_2` holds if and only if `IsTwoTwoSplit H ρ`.
4. **Odd top coefficient**: `Odd (fractureCoeff (subdivGraph H) (p2Packing (2 * |V(H)|)) ⊤)`.
5. **Fine-grained `rETH` lower bound**: applies
   `rETH_not_solvableInSubLogExpTime_paritySub_of_benes_oddTopCoeff`
   to `subdivGraph (wBenes d)` (`d ≥ 2`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Degrees and Bipartiteness of `subdivGraph H` -/

section SubdivCombinatorics

private theorem mem_subdivGraph_vertices_iff (H : Graph) (u : ℕ) :
    u ∈ (subdivGraph H).vertices ↔ u < H.distinctVertices.length + H.edgeList.length := by
  simp [subdivGraph_def]

private theorem subdivGraph_bipartite (H : Graph) {u v : ℕ}
    (hadj : (subdivGraph H).toSimpleGraph.Adj u v) :
    (u < H.distinctVertices.length ∧ H.distinctVertices.length ≤ v) ∨
    (v < H.distinctVertices.length ∧ H.distinctVertices.length ≤ u) := by
  rw [subdivGraph_adj_iff] at hadj
  rcases hadj with ⟨e, he, ⟨rfl, hu | hu⟩ | ⟨rfl, hv | hv⟩⟩
  · have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
    have hidx := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.1)
    exact Or.inl ⟨hu ▸ hidx, Nat.le_add_right _ _⟩
  · have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
    have hidx := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.2)
    exact Or.inl ⟨hu ▸ hidx, Nat.le_add_right _ _⟩
  · have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
    have hidx := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.1)
    exact Or.inr ⟨hv ▸ hidx, Nat.le_add_right _ _⟩
  · have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
    have hidx := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.2)
    exact Or.inr ⟨hv ▸ hidx, Nat.le_add_right _ _⟩

/-- Every subdivision vertex `n + e` of `subdivGraph H` has degree `2`. -/
theorem subdivGraph_degree_subdiv (H : Graph) (s : {u // u ∈ (subdivGraph H).vertices})
    (hs : H.distinctVertices.length ≤ s.1) :
    (subdivGraph H).induced.degree s = 2 := by
  classical
  set n := H.distinctVertices.length
  have hlt : s.1 < n + H.edgeList.length := (mem_subdivGraph_vertices_iff H _).mp s.2
  set e := s.1 - n
  have he : e < H.edgeList.length := by omega
  have hs_eq : s.1 = n + e := by omega
  set p := H.edgeList.getD e (0, 0)
  have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
  have hi1 : H.distinctVertices.idxOf p.1 < n :=
    List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.1)
  have hi2 : H.distinctVertices.idxOf p.2 < n :=
    List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.2)
  have hne : H.distinctVertices.idxOf p.1 ≠ H.distinctVertices.idxOf p.2 := by
    intro h
    have h1 := List.getElem_idxOf hi1
    have h2 := List.getElem_idxOf hi2
    exact hm.2.1 (h1.symm.trans (by simpa only [h] using h2))
  let v1 : {u // u ∈ (subdivGraph H).vertices} :=
    ⟨H.distinctVertices.idxOf p.1, (mem_subdivGraph_vertices_iff H _).mpr (by omega)⟩
  let v2 : {u // u ∈ (subdivGraph H).vertices} :=
    ⟨H.distinctVertices.idxOf p.2, (mem_subdivGraph_vertices_iff H _).mpr (by omega)⟩
  have hset : (subdivGraph H).induced.neighborFinset s = {v1, v2} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj, subdivGraph_adj_iff,
      Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · rintro ⟨e', he', ⟨hw, hs1 | hs2⟩ | ⟨hs', hw1 | hw2⟩⟩
      · have hm' := H.of_mem_edgeList (H.getD_edgeList_mem he')
        have hidx := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm'.2.2.1)
        omega
      · have hm' := H.of_mem_edgeList (H.getD_edgeList_mem he')
        have hidx := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm'.2.2.2)
        omega
      · have heq : e' = e := by omega
        subst heq; exact Or.inl hw1
      · have heq : e' = e := by omega
        subst heq; exact Or.inr hw2
    · rintro (hw | hw)
      · exact ⟨e, he, Or.inr ⟨hs_eq, Or.inl hw⟩⟩
      · exact ⟨e, he, Or.inr ⟨hs_eq, Or.inr hw⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    Finset.card_pair (fun h => hne (congrArg Subtype.val h))]

/-- Every original vertex `i < |V(H)|` of `subdivGraph H` has the same degree as the corresponding
vertex of `H` (in particular, degree `4` when `H` is 4-regular). -/
theorem subdivGraph_degree_orig {H : Graph} {r : ℕ}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = r)
    (u : {w // w ∈ (subdivGraph H).vertices}) (hu : u.1 < H.distinctVertices.length) :
    (subdivGraph H).induced.degree u = r := by
  classical
  set n := H.distinctVertices.length
  let v : {w // w ∈ H.vertices} :=
    ⟨H.distinctVertices[u.1]'hu, Graph.mem_distinctVertices.mp (List.getElem_mem hu)⟩
  have hv_idx : H.distinctVertices.idxOf v.1 = u.1 :=
    List.Nodup.idxOf_getElem H.nodup_distinctVertices u.1 hu
  have hbi : {w : {x // x ∈ (subdivGraph H).vertices} // (subdivGraph H).induced.Adj u w} ≃
      {w : {x // x ∈ H.vertices} // H.induced.Adj v w} :=
    { toFun := fun ⟨w, hw⟩ =>
        have hbw : n ≤ w.1 := by
          rcases subdivGraph_bipartite H ((Graph.induced_adj ..).mp hw) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        have hwlt : w.1 < n + H.edgeList.length := (mem_subdivGraph_vertices_iff H _).mp w.2
        let e := w.1 - n
        have he : e < H.edgeList.length := by omega
        let p := H.edgeList.getD e (0, 0)
        have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
        have hor : p.1 = v.1 ∨ p.2 = v.1 := by
          rw [Graph.induced_adj, subdivGraph_adj_iff] at hw
          rcases hw with ⟨e', he', ⟨hw', hu1 | hu2⟩ | ⟨hu', _⟩⟩
          · have heq : e' = e := by omega
            subst heq
            left
            have h1 := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.1)
            have hg : H.distinctVertices[u.1]'hu = p.1 := by
              simpa only [hu1] using List.getElem_idxOf h1
            exact hg.symm
          · have heq : e' = e := by omega
            subst heq
            right
            have h2 := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.2)
            have hg : H.distinctVertices[u.1]'hu = p.2 := by
              simpa only [hu2] using List.getElem_idxOf h2
            exact hg.symm
          · omega
        if h1 : p.1 = v.1 then
          ⟨⟨p.2, hm.2.2.2⟩, by
            rw [Graph.induced_adj]
            exact ⟨by rw [← h1]; exact hm.2.1, Or.inl (by rw [← h1]; exact hm.1)⟩⟩
        else
          have h2 : p.2 = v.1 := hor.resolve_left h1
          ⟨⟨p.1, hm.2.2.1⟩, by
            rw [Graph.induced_adj]
            exact ⟨by rw [← h2]; exact Ne.symm hm.2.1, Or.inr (by rw [← h2]; exact hm.1)⟩⟩
      invFun := fun ⟨w, hw⟩ =>
        let e := edgeIdxOf H hw
        ⟨⟨n + e.1, (mem_subdivGraph_vertices_iff H _).mpr (by omega)⟩, by
          rw [Graph.induced_adj, subdivGraph_adj_iff]
          refine ⟨e.1, e.2, Or.inl ⟨rfl, ?_⟩⟩
          rcases edgeIdxOf_spec H hw with h | h
          · left; rw [congrArg Prod.fst h, hv_idx]
          · right; rw [congrArg Prod.snd h, hv_idx]⟩
      left_inv := fun ⟨w, hw⟩ => by
        ext
        dsimp only
        have hbw : n ≤ w.1 := by
          rcases subdivGraph_bipartite H ((Graph.induced_adj ..).mp hw) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        have hwlt : w.1 < n + H.edgeList.length := (mem_subdivGraph_vertices_iff H _).mp w.2
        set e := w.1 - n
        have he : e < H.edgeList.length := by omega
        have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
        split_ifs with h1
        · have hadj1 : H.induced.Adj v ⟨(H.edgeList.getD e (0, 0)).2, hm.2.2.2⟩ := by
            rw [Graph.induced_adj]
            exact ⟨by rw [← h1]; exact hm.2.1, Or.inl (by rw [← h1]; exact hm.1)⟩
          have hsp := edgeIdxOf_spec H hadj1
          have heq : (edgeIdxOf H hadj1).1 = e :=
            H.eq_of_getD_edgeList (edgeIdxOf H hadj1).2 he (by
              rcases hsp with h | h
              · left; rw [h, ← h1]
              · right; rw [h, ← h1]; rfl)
          omega
        · have hor : (H.edgeList.getD e (0, 0)).1 = v.1 ∨ (H.edgeList.getD e (0, 0)).2 = v.1 := by
            rw [Graph.induced_adj, subdivGraph_adj_iff] at hw
            rcases hw with ⟨e', he', ⟨hw', hu1 | hu2⟩ | ⟨hu', _⟩⟩
            · have heq : e' = e := by omega
              subst heq
              left
              have h1' := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.1)
              have hg : H.distinctVertices[u.1]'hu = (H.edgeList.getD e (0, 0)).1 := by
                simpa only [hu1] using List.getElem_idxOf h1'
              exact hg.symm
            · have heq : e' = e := by omega
              subst heq
              right
              have h2' := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hm.2.2.2)
              have hg : H.distinctVertices[u.1]'hu = (H.edgeList.getD e (0, 0)).2 := by
                simpa only [hu2] using List.getElem_idxOf h2'
              exact hg.symm
            · omega
          have h2 : (H.edgeList.getD e (0, 0)).2 = v.1 := hor.resolve_left h1
          have hadj2 : H.induced.Adj v ⟨(H.edgeList.getD e (0, 0)).1, hm.2.2.1⟩ := by
            rw [Graph.induced_adj]
            exact ⟨by rw [← h2]; exact Ne.symm hm.2.1, Or.inr (by rw [← h2]; exact hm.1)⟩
          have hsp := edgeIdxOf_spec H hadj2
          have heq : (edgeIdxOf H hadj2).1 = e :=
            H.eq_of_getD_edgeList (edgeIdxOf H hadj2).2 he (by
              rcases hsp with h | h
              · right; rw [h, ← h2]; rfl
              · left; rw [h, ← h2])
          omega
      right_inv := fun ⟨w, hw⟩ => by
        ext
        dsimp only
        have hsub : n + (edgeIdxOf H hw).1 - n = (edgeIdxOf H hw).1 := by omega
        have hsp := edgeIdxOf_spec H hw
        simp only [hsub]
        split_ifs with h1
        · rcases hsp with h | h
          · exact congrArg Prod.snd h
          · exact absurd ((congrArg Prod.fst h).symm.trans h1)
              (fun heq => H.induced.ne_of_adj hw (Subtype.ext heq.symm))
        · rcases hsp with h | h
          · exact absurd (congrArg Prod.fst h) h1
          · exact congrArg Prod.fst h }
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard1 : ((subdivGraph H).induced.neighborFinset u).card =
      Fintype.card {w : {x // x ∈ (subdivGraph H).vertices} // (subdivGraph H).induced.Adj u w}
        := by
    rw [Fintype.card_subtype]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  have hcard2 : (H.induced.neighborFinset v).card =
      Fintype.card {w : {x // x ∈ H.vertices} // H.induced.Adj v w} := by
    rw [Fintype.card_subtype]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hcard1, Fintype.card_congr hbi, ← hcard2, SimpleGraph.card_neighborFinset_eq_degree, hreg v]

/-- In any fracture `Q ♯ ρ`, the degree of `⟨v, b⟩` equals the number of incident edges in
block `b`. -/
theorem fractureGraph_degree_eq_blockCard {V : Type*} {Q : SimpleGraph V}
    (ρ : Fracture Q) (v : V) (b : Quotient (ρ.rel v))
    [Fintype ((fractureGraph Q ρ).neighborSet ⟨v, b⟩)]
    [Fintype (IncidentEdge Q v)] [DecidablePred fun e : IncidentEdge Q v =>
      Quotient.mk (ρ.rel v) e = b] :
    (fractureGraph Q ρ).degree ⟨v, b⟩ =
      (Finset.univ.filter fun e : IncidentEdge Q v => Quotient.mk (ρ.rel v) e = b).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun y hy => incidentEdgeOfAdj ((SimpleGraph.mem_neighborFinset ..).mp hy).1)
    (fun y hy => ?_)
    (fun y₁ hy₁ y₂ hy₂ heq => ?_)
    (fun e he => ?_)
  · have hadj := (SimpleGraph.mem_neighborFinset ..).mp hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hadj.2.1.symm
  · have h1 := (SimpleGraph.mem_neighborFinset ..).mp hy₁
    have h2 := (SimpleGraph.mem_neighborFinset ..).mp hy₂
    have hs : s(v, y₁.1) = s(v, y₂.1) := congrArg (fun e : IncidentEdge Q v => e.1.1) heq
    rw [Sym2.eq_iff] at hs
    have hv12 : y₁.1 = y₂.1 := by
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (Q.ne_of_adj h2.1)
    rcases y₁ with ⟨v₁, b₁⟩
    rcases y₂ with ⟨v₂, b₂⟩
    dsimp only at hv12
    subst hv12
    refine Sigma.ext rfl (heq_of_eq (h1.2.2.trans h2.2.2.symm))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    set w := Sym2.Mem.other e.2
    have hvw : Q.Adj v w := by
      have hs := Sym2.other_spec e.2
      have hm : s(v, w) ∈ Q.edgeSet := by rw [hs]; exact e.1.2
      exact hm
    refine ⟨⟨w, Quotient.mk (ρ.rel w) (incidentEdgeOfAdj hvw.symm)⟩, ?_, ?_⟩
    · rw [SimpleGraph.mem_neighborFinset]
      refine ⟨hvw, ?_, rfl⟩
      dsimp only
      rw [← he]; congr 1; apply Subtype.ext; apply Subtype.ext
      exact (Sym2.other_spec e.2).symm
    · apply Subtype.ext; apply Subtype.ext
      exact Sym2.other_spec e.2

end SubdivCombinatorics

/-! ### 2. `IsTwoTwoSplit`, `lem:odd_fractures`, and `lem:isolate_P2` -/

section P2Fracture

/-- An **odd (2+2 / 1+1) fracture** of `subdivGraph H`: every original vertex `u < |V(H)|` splits
its 4 incident edges into blocks of size 2, and every subdivision vertex `s ≥ |V(H)|` splits its
2 incident edges into singletons. -/
@[expose]
def IsTwoTwoSplit (H : Graph) (ρ : Fracture (subdivGraph H).induced) : Prop :=
  (∀ u : {w // w ∈ (subdivGraph H).vertices}, u.1 < H.distinctVertices.length →
    ∀ e : IncidentEdge (subdivGraph H).induced u,
      (@Finset.filter _ (fun e' : IncidentEdge (subdivGraph H).induced u =>
        (ρ.rel u).r e e') (Classical.decPred _) Finset.univ).card = 2) ∧
  (∀ s : {w // w ∈ (subdivGraph H).vertices}, H.distinctVertices.length ≤ s.1 →
    ∀ e₁ e₂ : IncidentEdge (subdivGraph H).induced s, (ρ.rel s).r e₁ e₂ ↔ e₁ = e₂)

private theorem card_incidentEdge_eq_degree {V : Type*} [Finite V] (Q : SimpleGraph V) (v : V)
    [Fintype (Q.neighborSet v)] [Fintype (IncidentEdge Q v)] :
    Fintype.card (IncidentEdge Q v) = Q.degree v := by
  classical
  let _ := Fintype.ofFinite V
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbi : IncidentEdge Q v ≃ {w : V // Q.Adj v w} :=
    { toFun := fun e => ⟨Sym2.Mem.other e.2, by
        have hs := Sym2.other_spec e.2
        have hm : s(v, Sym2.Mem.other e.2) ∈ Q.edgeSet := by rw [hs]; exact e.1.2
        exact hm⟩
      invFun := fun ⟨w, hw⟩ => incidentEdgeOfAdj hw
      left_inv := fun e => Subtype.ext (Subtype.ext (Sym2.other_spec e.2))
      right_inv := fun ⟨w, hw⟩ => Subtype.ext (by
        have hs := Sym2.other_spec (incidentEdgeOfAdj hw).2
        change s(v, Sym2.Mem.other (incidentEdgeOfAdj hw).2) = s(v, w) at hs
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (Q.ne_of_adj hw)) }
  rw [Fintype.card_congr hbi, Fintype.card_subtype]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

private theorem sum_blockCard_eq_degree {V : Type*} [Finite V] (Q : SimpleGraph V)
    (ρ : Fracture Q) (v : V) [Fintype (Q.neighborSet v)] [Fintype (IncidentEdge Q v)]
    [DecidableRel (ρ.rel v).r] :
    ∑ b : Quotient (ρ.rel v),
      (Finset.univ.filter fun e : IncidentEdge Q v => Quotient.mk (ρ.rel v) e = b).card =
    Q.degree v := by
  classical
  rw [← card_incidentEdge_eq_degree Q v, ← Finset.card_univ]
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp
  · intro b₁ _ b₂ _ hne
    exact Finset.disjoint_filter.mpr fun e _ h1 h2 => hne (h1.symm.trans h2)

theorem isTwoTwoSplit_numBlocks_eq {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 4)
    {ρ : Fracture (subdivGraph H).induced} (hρ : IsTwoTwoSplit H ρ)
    (v : {w // w ∈ (subdivGraph H).vertices}) :
    ρ.numBlocks v = 2 := by
  classical
  simp only [Fracture.numBlocks_def]
  rw [Nat.card_eq_fintype_card]
  by_cases hv : v.1 < H.distinctVertices.length
  · have hdeg : (subdivGraph H).induced.degree v = 4 := subdivGraph_degree_orig hreg v hv
    have hsum := sum_blockCard_eq_degree (subdivGraph H).induced ρ v
    rw [hdeg] at hsum
    have heach : ∀ b : Quotient (ρ.rel v),
        (Finset.univ.filter fun e : IncidentEdge (subdivGraph H).induced v =>
          Quotient.mk (ρ.rel v) e = b).card = 2 := fun b => by
      induction b using Quotient.inductionOn with
      | _ e =>
        have hfilt : (Finset.univ.filter fun e' : IncidentEdge (subdivGraph H).induced v =>
            Quotient.mk (ρ.rel v) e' = Quotient.mk (ρ.rel v) e) =
          Finset.univ.filter fun e' => (ρ.rel v).r e e' := by
          ext e'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
          exact ⟨fun h => (ρ.rel v).iseqv.symm h, fun h => (ρ.rel v).iseqv.symm h⟩
        rw [hfilt]; convert hρ.1 v hv e
    have hsum2 : ∑ _b : Quotient (ρ.rel v), 2 = 4 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun b _ => (heach b).symm
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum2
    omega
  · have hge : H.distinctVertices.length ≤ v.1 := Nat.le_of_not_lt hv
    have hdeg : (subdivGraph H).induced.degree v = 2 := subdivGraph_degree_subdiv H v hge
    have hbi : Quotient (ρ.rel v) ≃ IncidentEdge (subdivGraph H).induced v :=
      Equiv.symm (Equiv.ofBijective (Quotient.mk (ρ.rel v))
        ⟨fun e₁ e₂ h => (hρ.2 v hge e₁ e₂).mp (Quotient.exact h), Quotient.mk_surjective⟩)
    rw [Fintype.card_congr hbi, card_incidentEdge_eq_degree, hdeg]

/-- **Lemma `lem:odd_fractures`**: the odd (2+2 / 1+1) fractures of `subdivGraph H` biject with
`Fin |V(H)| → Fin 3`, hence there are `3^{|V(H)|}` of them (an odd number). -/
theorem card_isTwoTwoSplit_eq_three_pow {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 4) :
    Nat.card {ρ : Fracture (subdivGraph H).induced // IsTwoTwoSplit H ρ} =
      3 ^ H.distinctVertices.length := by
  classical
  set n := H.distinctVertices.length
  let origV (i : Fin n) : {w // w ∈ (subdivGraph H).vertices} :=
    ⟨i.1, (mem_subdivGraph_vertices_iff H i.1).mpr (by omega)⟩
  have hinc4 : ∀ i : Fin n, Fintype.card (IncidentEdge (subdivGraph H).induced (origV i)) = 4 :=
    fun i => by rw [card_incidentEdge_eq_degree, subdivGraph_degree_orig hreg (origV i) i.2]
  let eInc (i : Fin n) : IncidentEdge (subdivGraph H).induced (origV i) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (hinc4 i)
  let pairSet (c : Fin 3) (x : Fin 4) : Bool := decide (x.1 = 0 ∨ x.1 = c.1 + 1)
  have hcard_pair : ∀ c : Fin 3, ∀ a : Fin 4,
      (Finset.univ.filter fun b : Fin 4 => pairSet c a = pairSet c b).card = 2 := by
    decide
  let mkFrac (f : Fin n → Fin 3) : Fracture (subdivGraph H).induced :=
    { rel := fun v =>
        if hv : v.1 < n then
          { r := fun e₁ e₂ =>
              pairSet (f ⟨v.1, hv⟩) (eInc ⟨v.1, hv⟩ e₁) =
                pairSet (f ⟨v.1, hv⟩) (eInc ⟨v.1, hv⟩ e₂)
            iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
        else
          { r := fun e₁ e₂ => e₁ = e₂
            iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } }
  have hmk_rel_lt : ∀ f (u : {w // w ∈ (subdivGraph H).vertices}) (hu : u.1 < n) e₁ e₂,
      ((mkFrac f).rel u).r e₁ e₂ ↔
        pairSet (f ⟨u.1, hu⟩) (eInc ⟨u.1, hu⟩ e₁) = pairSet (f ⟨u.1, hu⟩) (eInc ⟨u.1, hu⟩ e₂) := by
    intro f u hu e₁ e₂
    have hrel : (mkFrac f).rel u =
        { r := fun a b =>
            pairSet (f ⟨u.1, hu⟩) (eInc ⟨u.1, hu⟩ a) = pairSet (f ⟨u.1, hu⟩) (eInc ⟨u.1, hu⟩ b)
          iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
      dite_eq_left_of_eq_true (eq_true hu)
    rw [hrel]; exact Iff.rfl
  have hmk_rel_ge : ∀ f (s : {w // w ∈ (subdivGraph H).vertices}) (_ : n ≤ s.1) e₁ e₂,
      ((mkFrac f).rel s).r e₁ e₂ ↔ e₁ = e₂ := by
    intro f s hs e₁ e₂
    have hrel : (mkFrac f).rel s =
        { r := fun a b => a = b
          iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
      dite_eq_right_of_eq_false (eq_false (by omega : ¬(s.1 < n)))
    rw [hrel]; exact Iff.rfl
  have hmk_valid : ∀ f : Fin n → Fin 3, IsTwoTwoSplit H (mkFrac f) := fun f => by
    refine ⟨fun u hu e => ?_, fun s hs e₁ e₂ => hmk_rel_ge f s hs e₁ e₂⟩
    have hfilt : (Finset.univ.filter fun e' : IncidentEdge (subdivGraph H).induced u =>
        ((mkFrac f).rel u).r e e') =
      (Finset.univ.filter fun b : Fin 4 =>
        pairSet (f ⟨u.1, hu⟩) (eInc ⟨u.1, hu⟩ e) = pairSet (f ⟨u.1, hu⟩) b).map
        (eInc ⟨u.1, hu⟩).symm.toEmbedding := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, hmk_rel_lt f u hu]
      constructor
      · intro h
        exact ⟨eInc ⟨u.1, hu⟩ e', h, (eInc ⟨u.1, hu⟩).symm_apply_apply e'⟩
      · rintro ⟨b, hb, rfl⟩
        rw [(eInc ⟨u.1, hu⟩).apply_symm_apply]; exact hb
    convert (by rw [hfilt, Finset.card_map, hcard_pair] :
      (Finset.univ.filter fun e' : IncidentEdge (subdivGraph H).induced u =>
        ((mkFrac f).rel u).r e e').card = 2)
  -- Extract partner of `0` from any `IsTwoTwoSplit` fracture
  have hex_partner : ∀ (ρ : Fracture (subdivGraph H).induced), IsTwoTwoSplit H ρ →
      ∀ i : Fin n, ∃! c : Fin 3,
        (ρ.rel (origV i)).r ((eInc i).symm 0) ((eInc i).symm ⟨c.1 + 1, by omega⟩) := by
    intro ρ hρ i
    let e0 := (eInc i).symm 0
    have hcard2 := hρ.1 (origV i) i.2 e0
    have hmem0 : e0 ∈ Finset.univ.filter fun e' => (ρ.rel (origV i)).r e0 e' := by
      simp
    have hcard1 : ((Finset.univ.filter fun e' => (ρ.rel (origV i)).r e0 e') \ {e0}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem0), hcard2,
        Finset.card_singleton]
    obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp hcard1
    have h1_mem : e1 ∈ (Finset.univ.filter fun e' => (ρ.rel (origV i)).r e0 e') \ {e0} := by
      rw [he1]; exact Finset.mem_singleton_self e1
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton] at h1_mem
    have hlt4 : (eInc i e1).1 < 4 := (eInc i e1).2
    have hne0 : (eInc i e1).1 ≠ 0 := fun h0 => h1_mem.2 ((eInc i).injective (by
      dsimp only [e0]; rw [(eInc i).apply_symm_apply]; exact Fin.ext h0))
    refine ⟨⟨(eInc i e1).1 - 1, by omega⟩, ?_, ?_⟩
    · have heq : (⟨(eInc i e1).1 - 1 + 1, by omega⟩ : Fin 4) = eInc i e1 :=
        Fin.ext (by dsimp only; omega)
      dsimp only; rw [heq, (eInc i).symm_apply_apply]; exact h1_mem.1.2
    · intro c hc
      have hc3 : c.1 < 3 := c.2
      have hcmem : (eInc i).symm ⟨c.1 + 1, by omega⟩ ∈
          (Finset.univ.filter fun e' => (ρ.rel (origV i)).r e0 e') \ {e0} := by
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨⟨Finset.mem_univ _, hc⟩, fun h => ?_⟩
        have := congrArg (fun x => (eInc i x).1) h
        simp only [e0, Equiv.apply_symm_apply, Fin.val_zero] at this
        omega
      rw [he1, Finset.mem_singleton] at hcmem
      have := congrArg (fun x => (eInc i x).1) hcmem
      simp only [Equiv.apply_symm_apply] at this
      exact Fin.ext (by dsimp only at this ⊢; omega)
  let eBi : {ρ : Fracture (subdivGraph H).induced // IsTwoTwoSplit H ρ} ≃ (Fin n → Fin 3) :=
    { toFun := fun ⟨ρ, hρ⟩ i => (hex_partner ρ hρ i).choose
      invFun := fun f => ⟨mkFrac f, hmk_valid f⟩
      left_inv := fun ⟨ρ, hρ⟩ => by
        apply Subtype.ext; ext ⟨vn, hvn⟩ e₁ e₂
        by_cases hv : vn < n
        · set i : Fin n := ⟨vn, hv⟩
          set c := (hex_partner ρ hρ i).choose
          have hc : (ρ.rel (origV i)).r ((eInc i).symm 0) ((eInc i).symm ⟨c.1 + 1, by omega⟩) :=
            (hex_partner ρ hρ i).choose_spec.1
          change ((mkFrac (fun j => (hex_partner ρ hρ j).choose)).rel ⟨vn, hvn⟩).r e₁ e₂ ↔
            (ρ.rel ⟨vn, hvn⟩).r e₁ e₂
          refine (hmk_rel_lt (fun j => (hex_partner ρ hρ j).choose) ⟨vn, hvn⟩ hv e₁ e₂).trans ?_
          change (pairSet c (eInc i e₁) = pairSet c (eInc i e₂)) ↔ (ρ.rel (origV i)).r e₁ e₂
          have hclass0 : ∀ e, (ρ.rel (origV i)).r ((eInc i).symm 0) e ↔
            pairSet c (eInc i e) = true := by
            intro e
            constructor
            · intro hrel
              by_cases h0 : (eInc i e).1 = 0
              · simp only [pairSet, h0, true_or, decide_true]
              · have hlt4 : (eInc i e).1 < 4 := (eInc i e).2
                have hne : (eInc i e).1 - 1 < 3 := by omega
                have hc' : (⟨(eInc i e).1 - 1, hne⟩ : Fin 3) = c :=
                  (hex_partner ρ hρ i).choose_spec.2 ⟨(eInc i e).1 - 1, hne⟩ (by
                    have : (⟨(eInc i e).1 - 1 + 1, by omega⟩ : Fin 4) = eInc i e :=
                      Fin.ext (by dsimp only; omega)
                    dsimp only; rw [this, (eInc i).symm_apply_apply]; exact hrel)
                have hval : (eInc i e).1 = c.1 + 1 := by
                  have := congrArg Fin.val hc'; dsimp only at this; omega
                simp [pairSet, hval]
            · intro ht
              simp only [pairSet, decide_eq_true_eq] at ht
              rcases ht with h0 | h1
              · have : e = (eInc i).symm 0 := (eInc i).injective (by
                  rw [(eInc i).apply_symm_apply]; exact Fin.ext h0)
                rw [this]
              · have : e = (eInc i).symm ⟨c.1 + 1, by omega⟩ := (eInc i).injective (by
                  rw [(eInc i).apply_symm_apply]; exact Fin.ext h1)
                rw [this]; exact hc
          have hcomp_rel : ∀ a b, pairSet c (eInc i a) = false → pairSet c (eInc i b) = false →
              (ρ.rel (origV i)).r a b := fun a b ha hb => by
            have hsub : (Finset.univ.filter fun e' => (ρ.rel (origV i)).r a e') ⊆
                Finset.univ.filter fun e' => pairSet c (eInc i e') = false := by
              intro e' he'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
              rw [Bool.eq_false_iff]; intro ht
              have h0e' := (hclass0 e').mpr ht
              have h0a := (ρ.rel (origV i)).iseqv.trans h0e' ((ρ.rel (origV i)).iseqv.symm he')
              rw [(hclass0 a).mp h0a] at ha; cases ha
            have hc1 : (Finset.univ.filter fun e' => (ρ.rel (origV i)).r a e').card = 2 :=
              hρ.1 (origV i) i.2 a
            have hc2 : (Finset.univ.filter fun e' => pairSet c (eInc i e') = false).card = 2 := by
              have hm : (Finset.univ.filter fun e' => pairSet c (eInc i e') = false) =
                  (Finset.univ.filter fun x : Fin 4 => pairSet c x = false).map
                    (eInc i).symm.toEmbedding := by
                ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Equiv.coe_toEmbedding]
                exact ⟨fun h => ⟨eInc i e', h, (eInc i).symm_apply_apply _⟩,
                  fun ⟨x, hx, hxe⟩ => by subst hxe; simpa using hx⟩
              rw [hm, Finset.card_map]
              have hcard_false : ∀ c0 : Fin 3,
                  (Finset.univ.filter fun x : Fin 4 => pairSet c0 x = false).card = 2 := by decide
              exact hcard_false c
            have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
            have hbm : b ∈ Finset.univ.filter fun e' => (ρ.rel (origV i)).r a e' := by
              rw [heq]; simp [hb]
            exact (Finset.mem_filter.mp hbm).2
          cases h1 : pairSet c (eInc i e₁) <;> cases h2 : pairSet c (eInc i e₂)
          · simp only [true_iff]; exact hcomp_rel e₁ e₂ h1 h2
          · simp only [Bool.false_eq_true, false_iff]
            intro hr
            have h0e2 := (hclass0 e₂).mpr h2
            have h0e1 := (ρ.rel (origV i)).iseqv.trans h0e2 ((ρ.rel (origV i)).iseqv.symm hr)
            rw [(hclass0 e₁).mp h0e1] at h1; cases h1
          · simp only [Bool.true_eq_false, false_iff]
            intro hr
            have h0e1 := (hclass0 e₁).mpr h1
            have h0e2 := (ρ.rel (origV i)).iseqv.trans h0e1 hr
            rw [(hclass0 e₂).mp h0e2] at h2; cases h2
          · simp only [true_iff]
            exact (ρ.rel (origV i)).iseqv.trans ((ρ.rel (origV i)).iseqv.symm ((hclass0 e₁).mpr h1))
              ((hclass0 e₂).mpr h2)
        · have hge : n ≤ vn := Nat.le_of_not_lt hv
          change ((mkFrac (fun j => (hex_partner ρ hρ j).choose)).rel ⟨vn, hvn⟩).r e₁ e₂ ↔
            (ρ.rel ⟨vn, hvn⟩).r e₁ e₂
          exact (hmk_rel_ge (fun j => (hex_partner ρ hρ j).choose) ⟨vn, hvn⟩ hge e₁ e₂).trans
            (hρ.2 ⟨vn, hvn⟩ hge e₁ e₂).symm
      right_inv := fun f => by
        funext i
        symm
        refine (hex_partner (mkFrac f) (hmk_valid f) i).choose_spec.2 (f i) ?_
        refine (hmk_rel_lt f (origV i) i.2 _ _).mpr ?_
        change pairSet (f i) (eInc i ((eInc i).symm 0)) =
          pairSet (f i) (eInc i ((eInc i).symm ⟨(f i).1 + 1, by omega⟩))
        rw [(eInc i).apply_symm_apply, (eInc i).apply_symm_apply]
        simp [pairSet] }
  rw [Nat.card_congr eBi, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

private theorem p2Packing_degree_eq (m : ℕ) (x : {u // u ∈ (p2Packing m).vertices}) :
    (p2Packing m).induced.degree x = if x.1 % 3 = 1 then 2 else 1 := by
  classical
  have hx : x.1 < 3 * m := by simpa [p2Packing_def] using x.2
  set q := x.1 / 3
  have hq : q < m := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with hmod
  · have hx_eq : x.1 = 3 * q + 1 := by omega
    let a : {u // u ∈ (p2Packing m).vertices} :=
      ⟨3 * q, by simp only [p2Packing_def, List.mem_range]; omega⟩
    let b : {u // u ∈ (p2Packing m).vertices} :=
      ⟨3 * q + 2, by simp only [p2Packing_def, List.mem_range]; omega⟩
    have hset : (p2Packing m).induced.neighborFinset x = {a, b} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj, p2Packing_adj_iff,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, hx_eq, a, b]
      constructor
      · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
      · rintro (hy | hy)
        · exact ⟨q, hq, Or.inr (Or.inl ⟨rfl, hy⟩)⟩
        · exact ⟨q, hq, Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩))⟩
    have hab : a ≠ b := fun h => by
      have := congrArg Subtype.val h; dsimp only [a, b] at this; omega
    rw [hset, Finset.card_pair hab]
  · let c : {u // u ∈ (p2Packing m).vertices} :=
      ⟨3 * q + 1, by simp only [p2Packing_def, List.mem_range]; omega⟩
    have hset : (p2Packing m).induced.neighborFinset x = {c} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj, p2Packing_adj_iff,
        Finset.mem_singleton, Subtype.ext_iff, c]
      constructor
      · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
      · intro hy
        have hrem : x.1 = 3 * q ∨ x.1 = 3 * q + 2 := by omega
        rcases hrem with h0 | h2'
        · exact ⟨q, hq, Or.inl ⟨h0, hy⟩⟩
        · exact ⟨q, hq, Or.inr (Or.inr (Or.inr ⟨h2', hy⟩))⟩
    rw [hset, Finset.card_singleton]

private theorem iso_p2Packing_of_bipartite_deg2_deg1 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (isCenter : V → Prop) [DecidablePred isCenter] (m : ℕ)
    (hcard : Fintype.card {x : V // isCenter x} = m)
    (hbip : ∀ x y : V, G.Adj x y → (isCenter x ∧ ¬isCenter y) ∨ (¬isCenter x ∧ isCenter y))
    (hdegC : ∀ x : V, isCenter x → G.degree x = 2)
    (hdegL : ∀ x : V, ¬isCenter x → G.degree x = 1) :
    Nonempty (G ≃g (p2Packing m).induced) := by
  classical
  let Centers := {x : V // isCenter x}
  let eC : Centers ≃ Fin m := Fintype.equivFinOfCardEq hcard
  have hcard_nbrC : ∀ c : Centers, Fintype.card {y : V // G.Adj c.1 y} = 2 := fun c => by
    rw [Fintype.card_subtype]
    have hset : (Finset.univ.filter fun y => G.Adj c.1 y) = G.neighborFinset c.1 := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hset, SimpleGraph.card_neighborFinset_eq_degree, hdegC c.1 c.2]
  let eL (c : Centers) : {y : V // G.Adj c.1 y} ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (hcard_nbrC c)
  have huniq_center : ∀ y : V, ¬isCenter y → ∃! c : Centers, G.Adj c.1 y := fun y hy => by
    have hcard1 : (G.neighborFinset y).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdegL y hy
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
    have hcmem : c ∈ G.neighborFinset y := by rw [hc]; exact Finset.mem_singleton_self c
    have hadj : G.Adj c y := ((SimpleGraph.mem_neighborFinset ..).mp hcmem).symm
    have hc_is : isCenter c := by
      rcases hbip c y hadj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 hy
    refine ⟨⟨c, hc_is⟩, hadj, fun c' hc' => Subtype.ext ?_⟩
    have hcmem' : c'.1 ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset ..).mpr hc'.symm
    rw [hc, Finset.mem_singleton] at hcmem'
    exact hcmem'
  let toP : V → {u // u ∈ (p2Packing m).vertices} := fun x =>
    if hx : isCenter x then
      ⟨3 * (eC ⟨x, hx⟩).1 + 1, by simp only [p2Packing_def, List.mem_range]; omega⟩
    else
      let c := (huniq_center x hx).choose
      let r := eL c ⟨x, (huniq_center x hx).choose_spec.1⟩
      ⟨3 * (eC c).1 + (if r.1 = 0 then 0 else 2), by
        simp only [p2Packing_def, List.mem_range]; split_ifs <;> omega⟩
  let ofP : {u // u ∈ (p2Packing m).vertices} → V := fun ⟨u, hu⟩ =>
    have hu' : u < 3 * m := by simpa [p2Packing_def] using hu
    let c := eC.symm ⟨u / 3, by omega⟩
    if u % 3 = 1 then c.1
    else if u % 3 = 0 then ((eL c).symm ⟨0, by decide⟩).1
    else ((eL c).symm ⟨1, by decide⟩).1
  have hofP_val : ∀ (u : {w // w ∈ (p2Packing m).vertices}) (q : Fin m) (r : Fin 3),
      u.1 = 3 * q.1 + r.1 →
      ofP u = if r.1 = 1 then (eC.symm q).1
        else if r.1 = 0 then ((eL (eC.symm q)).symm ⟨0, by decide⟩).1
        else ((eL (eC.symm q)).symm ⟨1, by decide⟩).1 := fun ⟨u, hu⟩ q r hq => by
    dsimp only [ofP] at hq ⊢
    have hdiv : u / 3 = q.1 := by omega
    have hmod : u % 3 = r.1 := by omega
    have hq_eq : (⟨u / 3, by omega⟩ : Fin m) = q := Fin.ext hdiv
    rw [hq_eq, hmod]
  have hleft : Function.LeftInverse ofP toP := fun x => by
    by_cases hx : isCenter x
    · have hval : (toP x).1 = 3 * (eC ⟨x, hx⟩).1 + (⟨1, by decide⟩ : Fin 3).1 := by
        simp only [toP, hx, ↓reduceDIte]
      rw [hofP_val (toP x) (eC ⟨x, hx⟩) ⟨1, by decide⟩ hval]
      simp only [↓reduceIte, Equiv.symm_apply_apply]
    · let c := (huniq_center x hx).choose
      let r := eL c ⟨x, (huniq_center x hx).choose_spec.1⟩
      have heL_cancel : ∀ (c' : Centers) (_ : c' = c) (r' : Fin 2),
          r' = r → ((eL c').symm r').1 = x := by
        rintro _ rfl _ rfl; simp [r]
      have hr01 : r.1 = 0 ∨ r.1 = 1 := by omega
      rcases hr01 with hr0 | hr1
      · have hval : (toP x).1 = 3 * (eC c).1 + (⟨0, by decide⟩ : Fin 3).1 := by
          simp only [toP, hx, ↓reduceDIte]
          change 3 * (eC c).1 + (if r.1 = 0 then 0 else 2) = 3 * (eC c).1 + 0
          simp only [hr0, ↓reduceIte]
        rw [hofP_val (toP x) (eC c) ⟨0, by decide⟩ hval]
        simp only [Nat.zero_ne_one, ↓reduceIte]
        exact heL_cancel _ (eC.symm_apply_apply c) _ (Fin.ext hr0.symm)
      · have hne0 : r.1 ≠ 0 := by omega
        have hval : (toP x).1 = 3 * (eC c).1 + (⟨2, by decide⟩ : Fin 3).1 := by
          simp only [toP, hx, ↓reduceDIte]
          change 3 * (eC c).1 + (if r.1 = 0 then 0 else 2) = 3 * (eC c).1 + 2
          simp only [hne0, ↓reduceIte]
        rw [hofP_val (toP x) (eC c) ⟨2, by decide⟩ hval]
        simp only [OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, ↓reduceIte]
        exact heL_cancel _ (eC.symm_apply_apply c) _ (Fin.ext hr1.symm)
  have hright : Function.RightInverse ofP toP := fun ⟨u, hu⟩ => by
    have hu' : u < 3 * m := by simpa [p2Packing_def] using hu
    ext
    set q := u / 3
    have hq : q < m := by omega
    set c := eC.symm ⟨q, hq⟩
    by_cases hm1 : u % 3 = 1
    · have hof_eq : ofP ⟨u, hu⟩ = c.1 := by
        dsimp only [ofP]; simp only [hm1, ↓reduceIte]; rfl
      rw [hof_eq]
      have hto : (toP c.1).1 = 3 * (eC ⟨c.1, c.2⟩).1 + 1 := by simp only [toP, c.2, ↓reduceDIte]
      rw [hto, Subtype.coe_eta]
      simp only [c, Equiv.apply_symm_apply]; omega
    · by_cases hm0 : u % 3 = 0
      · set y := (eL c).symm ⟨0, by decide⟩
        have hof_eq : ofP ⟨u, hu⟩ = y.1 := by
          dsimp only [ofP]; simp only [hm0, ↓reduceIte]; rfl
        have hy_not : ¬isCenter y.1 := by
          rcases hbip c.1 y.1 y.2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd c.2 h
        rw [hof_eq]
        have hto : (toP y.1).1 =
            3 * (eC (huniq_center y.1 hy_not).choose).1 +
              (if (eL (huniq_center y.1 hy_not).choose
                ⟨y.1, (huniq_center y.1 hy_not).choose_spec.1⟩).1 = 0 then 0 else 2) := by
          simp only [toP, hy_not, ↓reduceDIte]
        rw [hto]
        have hc_eq : (huniq_center y.1 hy_not).choose = c :=
          ((huniq_center y.1 hy_not).choose_spec.2 c y.2).symm
        have hval : ∀ (c' : Centers) (_ : c' = c) (ha : G.Adj c'.1 y.1),
            3 * (eC c').1 + (if (eL c' ⟨y.1, ha⟩).1 = 0 then 0 else 2) = u := by
          rintro _ rfl ha
          have heq : (⟨y.1, ha⟩ : {z // G.Adj c.1 z}) = y := Subtype.ext rfl
          rw [heq]
          simp only [y, Equiv.apply_symm_apply, ↓reduceIte]
          simp only [c, Equiv.apply_symm_apply]; omega
        exact hval _ hc_eq _
      · set y := (eL c).symm ⟨1, by decide⟩
        have hof_eq : ofP ⟨u, hu⟩ = y.1 := by
          dsimp only [ofP]; simp only [hm1, hm0, ↓reduceIte]; rfl
        have hy_not : ¬isCenter y.1 := by
          rcases hbip c.1 y.1 y.2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd c.2 h
        rw [hof_eq]
        have hto : (toP y.1).1 =
            3 * (eC (huniq_center y.1 hy_not).choose).1 +
              (if (eL (huniq_center y.1 hy_not).choose
                ⟨y.1, (huniq_center y.1 hy_not).choose_spec.1⟩).1 = 0 then 0 else 2) := by
          simp only [toP, hy_not, ↓reduceDIte]
        rw [hto]
        have hc_eq : (huniq_center y.1 hy_not).choose = c :=
          ((huniq_center y.1 hy_not).choose_spec.2 c y.2).symm
        have hval : ∀ (c' : Centers) (_ : c' = c) (ha : G.Adj c'.1 y.1),
            3 * (eC c').1 + (if (eL c' ⟨y.1, ha⟩).1 = 0 then 0 else 2) = u := by
          rintro _ rfl ha
          have heq : (⟨y.1, ha⟩ : {z // G.Adj c.1 z}) = y := Subtype.ext rfl
          rw [heq]
          simp only [y, Equiv.apply_symm_apply, one_ne_zero, ↓reduceIte]
          simp only [c, Equiv.apply_symm_apply]; omega
        exact hval _ hc_eq _
  have hmod_adj : ∀ a b : ℕ, (∃ i < m, (a = 3 * i ∧ b = 3 * i + 1) ∨
      (a = 3 * i + 1 ∧ b = 3 * i) ∨ (a = 3 * i + 1 ∧ b = 3 * i + 2) ∨
      (a = 3 * i + 2 ∧ b = 3 * i + 1)) →
      a / 3 = b / 3 ∧ ((a % 3 = 1 ∧ b % 3 ≠ 1) ∨ (a % 3 ≠ 1 ∧ b % 3 = 1)) := by
    rintro a b ⟨i, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega
  have hmap : ∀ x y : V, (p2Packing m).induced.Adj (toP x) (toP y) ↔ G.Adj x y := fun x y => by
    rw [Graph.induced_adj, p2Packing_adj_iff]
    by_cases hx : isCenter x <;> by_cases hy : isCenter y
    · have hxv : (toP x).1 = 3 * (eC ⟨x, hx⟩).1 + 1 := by simp only [toP, hx, ↓reduceDIte]
      have hyv : (toP y).1 = 3 * (eC ⟨y, hy⟩).1 + 1 := by simp only [toP, hy, ↓reduceDIte]
      rw [hxv, hyv]
      constructor
      · intro h; have := (hmod_adj _ _ h).2; omega
      · intro hadj; rcases hbip x y hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> contradiction
    · set c := (huniq_center y hy).choose
      set hadj := (huniq_center y hy).choose_spec.1
      set d : ℕ := if (eL c ⟨y, hadj⟩).1 = 0 then 0 else 2
      have hd : d = 0 ∨ d = 2 := by dsimp [d]; split_ifs <;> simp
      have hxv : (toP x).1 = 3 * (eC ⟨x, hx⟩).1 + 1 := by simp only [toP, hx, ↓reduceDIte]
      have hyv : (toP y).1 = 3 * (eC c).1 + d := by simp only [toP, hy, ↓reduceDIte]; rfl
      rw [hxv, hyv]
      constructor
      · intro h
        have hdiv := (hmod_adj _ _ h).1
        have hxc : (⟨x, hx⟩ : Centers) = c := eC.injective (Fin.ext (by omega))
        rw [show x = c.1 from congrArg Subtype.val hxc]; exact hadj
      · intro hxy
        have hcx : c = ⟨x, hx⟩ := ((huniq_center y hy).choose_spec.2 ⟨x, hx⟩ hxy).symm
        have heq : (eC c).1 = (eC ⟨x, hx⟩).1 := congrArg (fun a => (eC a).1) hcx
        refine ⟨(eC ⟨x, hx⟩).1, (eC ⟨x, hx⟩).2, ?_⟩
        rw [heq]
        rcases hd with hd0 | hd2
        · rw [hd0]; exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · rw [hd2]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · set c := (huniq_center x hx).choose
      set hadj := (huniq_center x hx).choose_spec.1
      set d : ℕ := if (eL c ⟨x, hadj⟩).1 = 0 then 0 else 2
      have hd : d = 0 ∨ d = 2 := by dsimp [d]; split_ifs <;> simp
      have hxv : (toP x).1 = 3 * (eC c).1 + d := by simp only [toP, hx, ↓reduceDIte]; rfl
      have hyv : (toP y).1 = 3 * (eC ⟨y, hy⟩).1 + 1 := by simp only [toP, hy, ↓reduceDIte]
      rw [hxv, hyv]
      constructor
      · intro h
        have hdiv := (hmod_adj _ _ h).1
        have hyc : (⟨y, hy⟩ : Centers) = c := eC.injective (Fin.ext (by omega))
        rw [show y = c.1 from congrArg Subtype.val hyc]; exact hadj.symm
      · intro hxy
        have hcy : c = ⟨y, hy⟩ := ((huniq_center x hx).choose_spec.2 ⟨y, hy⟩ hxy.symm).symm
        have heq : (eC c).1 = (eC ⟨y, hy⟩).1 := congrArg (fun a => (eC a).1) hcy
        refine ⟨(eC ⟨y, hy⟩).1, (eC ⟨y, hy⟩).2, ?_⟩
        rw [heq]
        rcases hd with hd0 | hd2
        · rw [hd0]; exact Or.inl ⟨by omega, rfl⟩
        · rw [hd2]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · set cx := (huniq_center x hx).choose
      set cy := (huniq_center y hy).choose
      set dx : ℕ := if (eL cx ⟨x, (huniq_center x hx).choose_spec.1⟩).1 = 0 then 0 else 2
      set dy : ℕ := if (eL cy ⟨y, (huniq_center y hy).choose_spec.1⟩).1 = 0 then 0 else 2
      have hdx : dx = 0 ∨ dx = 2 := by dsimp [dx]; split_ifs <;> simp
      have hdy : dy = 0 ∨ dy = 2 := by dsimp [dy]; split_ifs <;> simp
      have hxv : (toP x).1 = 3 * (eC cx).1 + dx := by simp only [toP, hx, ↓reduceDIte]; rfl
      have hyv : (toP y).1 = 3 * (eC cy).1 + dy := by simp only [toP, hy, ↓reduceDIte]; rfl
      rw [hxv, hyv]
      constructor
      · intro h; have := (hmod_adj _ _ h).2; omega
      · intro hadj; rcases hbip x y hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> contradiction
  exact ⟨{
    toFun := toP
    invFun := ofP
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := fun {x y} => hmap x y }⟩

private theorem iso_p2Packing_of_isTwoTwoSplit {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 4)
    {ρ : Fracture (subdivGraph H).induced}
    (hρ : IsTwoTwoSplit H ρ) :
    Nonempty (fractureGraph (subdivGraph H).induced ρ ≃g
      (p2Packing (2 * H.distinctVertices.length)).induced) := by
  classical
  set n := H.distinctVertices.length
  refine iso_p2Packing_of_bipartite_deg2_deg1 (fractureGraph (subdivGraph H).induced ρ)
    (fun x => x.1.1 < n) (2 * n) ?_ ?_ ?_ ?_
  · have hbi : {x : FractureVert (subdivGraph H).induced ρ // x.1.1 < n} ≃
        Σ u : {u : {w // w ∈ (subdivGraph H).vertices} // u.1 < n}, Quotient (ρ.rel u.1) :=
      { toFun := fun ⟨⟨u, b⟩, hu⟩ => ⟨⟨u, hu⟩, b⟩
        invFun := fun ⟨⟨u, hu⟩, b⟩ => ⟨⟨u, b⟩, hu⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_eq : Fintype.card {x : FractureVert (subdivGraph H).induced ρ // x.1.1 < n} =
        2 * n := by
      rw [Fintype.card_congr hbi, Fintype.card_sigma]
      have heach : ∀ u : {u : {w // w ∈ (subdivGraph H).vertices} // u.1 < n},
          Fintype.card (Quotient (ρ.rel u.1)) = 2 := fun u => by
        simpa only [Fracture.numBlocks_def, Nat.card_eq_fintype_card] using
          isTwoTwoSplit_numBlocks_eq hreg hρ u.1
      simp only [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcu : Fintype.card {u : {w // w ∈ (subdivGraph H).vertices} // u.1 < n} = n := by
        have hbiU : {u : {w // w ∈ (subdivGraph H).vertices} // u.1 < n} ≃ Fin n :=
          { toFun := fun ⟨u, hu⟩ => ⟨u.1, hu⟩
            invFun := fun i => ⟨⟨i.1, (mem_subdivGraph_vertices_iff H i.1).mpr (by omega)⟩, i.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr hbiU, Fintype.card_fin]
      rw [hcu]; ring
    convert hcard_eq
  · intro x y hadj
    rcases subdivGraph_bipartite H ((Graph.induced_adj ..).mp hadj.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨by omega, h1⟩
  · rintro ⟨u, b⟩ hu
    rw [fractureGraph_degree_eq_blockCard]
    induction b using Quotient.inductionOn with
    | _ e =>
      have hfilt : (Finset.univ.filter fun e' : IncidentEdge (subdivGraph H).induced u =>
          Quotient.mk (ρ.rel u) e' = Quotient.mk (ρ.rel u) e) =
          Finset.univ.filter fun e' => (ρ.rel u).r e e' := by
        ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact ⟨fun h => (ρ.rel u).iseqv.symm h, fun h => (ρ.rel u).iseqv.symm h⟩
      convert (by rw [hfilt]; convert hρ.1 u hu e :
        (Finset.univ.filter fun e' : IncidentEdge (subdivGraph H).induced u =>
          Quotient.mk (ρ.rel u) e' = Quotient.mk (ρ.rel u) e).card = 2)
  · rintro ⟨s, b⟩ hs
    have hge : n ≤ s.1 := Nat.le_of_not_lt hs
    rw [fractureGraph_degree_eq_blockCard]
    induction b using Quotient.inductionOn with
    | _ e =>
      have hfilt : (Finset.univ.filter fun e' : IncidentEdge (subdivGraph H).induced s =>
          Quotient.mk (ρ.rel s) e' = Quotient.mk (ρ.rel s) e) = {e} := by
        ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
          Finset.mem_singleton]
        exact hρ.2 s hge e' e
      convert (by rw [hfilt, Finset.card_singleton] :
        (Finset.univ.filter fun e' : IncidentEdge (subdivGraph H).induced s =>
          Quotient.mk (ρ.rel s) e' = Quotient.mk (ρ.rel s) e).card = 1)

/-- **Lemma `lem:isolate_P2`**: for any 4-regular graph `H` and any 2-block fracture `ρ` of
`subdivGraph H`, `subdivGraph H ♯ ρ ≃g (2 |V(H)|) P_2` holds iff `IsTwoTwoSplit H ρ`. -/
theorem iso_p2Packing_iff_isTwoTwoSplit {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 4)
    {ρ : Fracture (subdivGraph H).induced}
    (h2 : ∀ v, ρ.numBlocks v ≤ 2) :
    Nonempty (fractureGraph (subdivGraph H).induced ρ ≃g
      (p2Packing (2 * H.distinctVertices.length)).induced) ↔ IsTwoTwoSplit H ρ := by
  classical
  set n := H.distinctVertices.length
  set P := p2Packing (2 * n)
  have hp2_deg2_card : (Finset.univ.filter fun x : {u // u ∈ P.vertices} =>
      P.induced.degree x = 2).card = 2 * n := by
    let fEmb : Fin (2 * n) ↪ {u // u ∈ P.vertices} :=
      ⟨fun i : Fin (2 * n) => ⟨3 * i.1 + 1, by simp only [P, p2Packing_def, List.mem_range]; omega⟩,
        fun i j h => Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega)⟩
    have hbi : (Finset.univ.filter fun x : {u // u ∈ P.vertices} => P.induced.degree x = 2) =
        (Finset.univ : Finset (Fin (2 * n))).map fEmb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Subtype.ext_iff,
        fEmb]
      have hdeg := p2Packing_degree_eq (2 * n) x
      have hx : x.1 < 3 * (2 * n) := by simpa [P, p2Packing_def] using x.2
      rw [hdeg]
      constructor
      · intro h
        split_ifs at h with hmod
        · exact ⟨⟨x.1 / 3, by omega⟩, by change 3 * (x.1 / 3) + 1 = x.1; omega⟩
        · omega
      · rintro ⟨i, hi⟩
        change 3 * i.1 + 1 = x.1 at hi
        have hmod : x.1 % 3 = 1 := by omega
        simp [hmod]
    rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨iso⟩
    have hfg_deg_le2 : ∀ x : FractureVert (subdivGraph H).induced ρ,
        (fractureGraph (subdivGraph H).induced ρ).degree x ≤ 2 := fun x => by
      rw [← iso.degree_eq x, p2Packing_degree_eq]
      split_ifs <;> omega
    have horig : ∀ u : {w // w ∈ (subdivGraph H).vertices}, u.1 < n →
        ∀ b : Quotient (ρ.rel u),
          (Finset.univ.filter fun e : IncidentEdge (subdivGraph H).induced u =>
            Quotient.mk (ρ.rel u) e = b).card = 2 := by
      intro u hu b
      have hsum := sum_blockCard_eq_degree (subdivGraph H).induced ρ u
      rw [subdivGraph_degree_orig hreg u hu] at hsum
      have hle2 : ∀ b' : Quotient (ρ.rel u),
          (Finset.univ.filter fun e : IncidentEdge (subdivGraph H).induced u =>
            Quotient.mk (ρ.rel u) e = b').card ≤ 2 := fun b' => by
        rw [← fractureGraph_degree_eq_blockCard ρ u b']; exact hfg_deg_le2 ⟨u, b'⟩
      have hnb : Fintype.card (Quotient (ρ.rel u)) ≤ 2 := by
        simpa only [Fracture.numBlocks_def, Nat.card_eq_fintype_card] using h2 u
      by_contra hne2
      have hlt2 : (Finset.univ.filter fun e : IncidentEdge (subdivGraph H).induced u =>
          Quotient.mk (ρ.rel u) e = b).card ≤ 1 := by have := hle2 b; omega
      have hsum_le : ∑ b' : Quotient (ρ.rel u),
          (Finset.univ.filter fun e : IncidentEdge (subdivGraph H).induced u =>
            Quotient.mk (ρ.rel u) e = b').card ≤ 3 := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Quotient (ρ.rel u)))
          (fun b' => (Finset.univ.filter fun e : IncidentEdge (subdivGraph H).induced u =>
            Quotient.mk (ρ.rel u) e = b').card) (Finset.mem_univ b)
        have hrest : ∑ b' ∈ Finset.univ.erase b,
            (Finset.univ.filter fun e : IncidentEdge (subdivGraph H).induced u =>
              Quotient.mk (ρ.rel u) e = b').card ≤ (Finset.univ.erase b).card * 2 := by
          calc _ ≤ ∑ _b' ∈ Finset.univ.erase b, 2 := Finset.sum_le_sum fun b' _ => hle2 b'
            _ = _ := by simp
        have hc : (Finset.univ.erase b).card ≤ 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
        omega
      omega
    have horig_numBlocks : ∀ u : {w // w ∈ (subdivGraph H).vertices}, u.1 < n →
        Fintype.card (Quotient (ρ.rel u)) = 2 := fun u hu => by
      have hsum := sum_blockCard_eq_degree (subdivGraph H).induced ρ u
      rw [subdivGraph_degree_orig hreg u hu] at hsum
      have hsum2 : ∑ _b : Quotient (ρ.rel u), 2 = 4 := by
        rw [← hsum]; exact Finset.sum_congr rfl fun b _ => (horig u hu b).symm
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum2
      omega
    have hfg_deg2_card : (Finset.univ.filter fun x : FractureVert (subdivGraph H).induced ρ =>
        (fractureGraph (subdivGraph H).induced ρ).degree x = 2).card = 2 * n := by
      rw [← hp2_deg2_card]
      refine Finset.card_bij (fun x _ => iso x)
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rwa [iso.degree_eq x])
        (fun _ _ _ _ h => iso.injective h)
        (fun y hy => ⟨iso.symm y, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [← iso.degree_eq (iso.symm y), iso.apply_symm_apply]; exact hy,
          iso.apply_symm_apply y⟩)
    have horig_sub :
        (Finset.univ.filter fun x : FractureVert (subdivGraph H).induced ρ => x.1.1 < n) ⊆
        Finset.univ.filter fun x : FractureVert (subdivGraph H).induced ρ =>
          (fractureGraph (subdivGraph H).induced ρ).degree x = 2 := by
      intro ⟨u, b⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [fractureGraph_degree_eq_blockCard]; convert horig u hx b
    have horig_card : (Finset.univ.filter fun x : FractureVert (subdivGraph H).induced ρ =>
        x.1.1 < n).card = 2 * n := by
      have heq : (Finset.univ.filter fun x : FractureVert (subdivGraph H).induced ρ =>
          x.1.1 < n).card =
          ∑ u ∈ Finset.univ.filter (fun u : {w // w ∈ (subdivGraph H).vertices} => u.1 < n),
            Fintype.card (Quotient (ρ.rel u)) := by
        rw [← Fintype.card_subtype]
        have hbi : {x : FractureVert (subdivGraph H).induced ρ // x.1.1 < n} ≃
            Σ u : {u : {w // w ∈ (subdivGraph H).vertices} // u.1 < n}, Quotient (ρ.rel u.1) :=
          { toFun := fun ⟨⟨u, b⟩, hu⟩ => ⟨⟨u, hu⟩, b⟩
            invFun := fun ⟨⟨u, hu⟩, b⟩ => ⟨⟨u, b⟩, hu⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr hbi, Fintype.card_sigma]
        exact (Finset.sum_subtype (Finset.univ.filter fun u : {w // w ∈ (subdivGraph H).vertices} =>
          u.1 < n) (fun _ => by simp) (fun u => Fintype.card (Quotient (ρ.rel u)))).symm
      rw [heq]
      have hsum : ∑ u ∈ Finset.univ.filter (fun u : {w // w ∈ (subdivGraph H).vertices} => u.1 < n),
          Fintype.card (Quotient (ρ.rel u)) =
          (Finset.univ.filter fun u : {w // w ∈ (subdivGraph H).vertices} => u.1 < n).card * 2 := by
        rw [Finset.sum_congr rfl fun u hu => horig_numBlocks u (Finset.mem_filter.mp hu).2,
          Finset.sum_const, smul_eq_mul]
      have hcard_u : (Finset.univ.filter fun u : {w // w ∈ (subdivGraph H).vertices} =>
          u.1 < n).card = n := by
        have hmap : (Finset.univ.filter fun u : {w // w ∈ (subdivGraph H).vertices} => u.1 < n) =
            (Finset.univ : Finset (Fin n)).map
              ⟨fun i => ⟨i.1, (mem_subdivGraph_vertices_iff H i.1).mpr (by omega)⟩,
                fun i j h => Fin.ext (congrArg Subtype.val h)⟩ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Subtype.ext_iff]
          exact ⟨fun h => ⟨⟨u.1, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
        rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hsum, hcard_u]; ring
    have heq_deg2 := Finset.eq_of_subset_of_card_le horig_sub (by rw [horig_card, hfg_deg2_card])
    refine ⟨fun u hu e => ?_, fun s hs e₁ e₂ => ?_⟩
    · have hfilt : (Finset.univ.filter fun e' => (ρ.rel u).r e e') =
          Finset.univ.filter fun e' => Quotient.mk (ρ.rel u) e' = Quotient.mk (ρ.rel u) e := by
        ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact ⟨fun h => (ρ.rel u).iseqv.symm h, fun h => (ρ.rel u).iseqv.symm h⟩
      convert (by rw [hfilt]; convert horig u hu (Quotient.mk (ρ.rel u) e) :
        (Finset.univ.filter fun e' => (ρ.rel u).r e e').card = 2)
    · constructor
      · intro hrel
        by_contra hne
        let b := Quotient.mk (ρ.rel s) e₁
        have hcard_ge2 : 2 ≤ (Finset.univ.filter fun e' : IncidentEdge (subdivGraph H).induced s =>
            Quotient.mk (ρ.rel s) e' = b).card := by
          have hpair : ({e₁, e₂} : Finset _) ⊆
              Finset.univ.filter fun e' => Quotient.mk (ρ.rel s) e' = b := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]
            rcases he with rfl | rfl
            · rfl
            · exact Quotient.sound ((ρ.rel s).iseqv.symm hrel)
          rw [← Finset.card_pair hne]; exact Finset.card_le_card hpair
        have hdeg_eq2 : (fractureGraph (subdivGraph H).induced ρ).degree ⟨s, b⟩ = 2 := by
          have h1 := hfg_deg_le2 ⟨s, b⟩
          rw [fractureGraph_degree_eq_blockCard] at h1 ⊢
          omega
        have hmem : (⟨s, b⟩ : FractureVert (subdivGraph H).induced ρ) ∈
            Finset.univ.filter fun x => x.1.1 < n := by
          rw [heq_deg2]; simp [hdeg_eq2]
        have hlt : s.1 < n := (Finset.mem_filter.mp hmem).2
        omega
      · rintro rfl; exact (ρ.rel s).iseqv.refl e₁
  · exact iso_p2Packing_of_isTwoTwoSplit hreg

/-- **Section 3.2 Master Combinatorial Theorem (`lem:odd_fractures` + `lem:isolate_P2`)**:
for any 4-regular graph `H`, the top fracture coefficient of `(2 |V(H)|) P_2` inside
`subdivGraph H` is odd (`≡ 3^{|V(H)|} ≡ 1 (mod 2)`). -/
theorem odd_fractureCoeff_subdivGraph_p2Packing {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 4) :
    Odd (fractureCoeff (subdivGraph H).induced
      (p2Packing (2 * H.distinctVertices.length)).induced
      (Fracture.top (subdivGraph H).induced)) := by
  classical
  rw [odd_fractureCoeff_top_iff]
  have hfilt : (Finset.univ.filter fun ρ : Fracture (subdivGraph H).induced =>
      (∀ v, ρ.numBlocks v ≤ 2) ∧
        Nonempty (fractureGraph (subdivGraph H).induced ρ ≃g
          (p2Packing (2 * H.distinctVertices.length)).induced)) =
      Finset.univ.filter fun ρ : Fracture (subdivGraph H).induced => IsTwoTwoSplit H ρ := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h2, hiso⟩
      exact (iso_p2Packing_iff_isTwoTwoSplit hreg h2).mp hiso
    · intro hsp
      have h2 : ∀ v, ρ.numBlocks v ≤ 2 := fun v => (isTwoTwoSplit_numBlocks_eq hreg hsp v).le
      exact ⟨h2, (iso_p2Packing_iff_isTwoTwoSplit hreg h2).mpr hsp⟩
  rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_isTwoTwoSplit_eq_three_pow hreg]
  exact Odd.pow (by decide : Odd 3)

end P2Fracture

/-! ### 3. Fine-Grained `rETH` Lower Bound for `P_2`-Packings -/

section P2FineGrained

/-- **Section 3.2 Fine-Grained `rETH` Lower Bound (`lem:P2_hardness`)**:
if `ℋ` contains all `P_2`-packings (`p2PackingClass ⊆ ℋ`), then assuming `rETH`,
`⊕Sub(ℋ)` cannot be solved in time `f(|H|) · |G|^{o(|V(H)| / log |V(H)|)}`. -/
theorem rETH_not_solvableInSubLogExpTime_paritySub_p2Packings
    {ℋ : Set Graph} (hP2 : p2PackingClass ⊆ ℋ) (hrETH : rETH) :
    ¬SolvableInSubLogExpTime (encSubInstanceOn ℋ) (ParitySub ℋ)
      (paramSub ℋ) (fun x => x.1.pattern.distinctVertices.length)
      (fun x => graphSize x.1.host) := by
  refine rETH_not_solvableInSubLogExpTime_paritySub_of_benes_oddTopCoeff
    (fun d => subdivGraph (wBenes d))
    (fun d hd => benesRouter_subdivWBenes hd)
    (fun d hd => subdivGraph_noIsolated (by
      intro v
      have hcard : 0 < ((wBenes d).induced.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, wBenes_degree hd v]; decide
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
      exact ⟨w, (SimpleGraph.mem_neighborFinset ..).mp hw⟩))
    (C_V := 6) (C_H := 2) (by decide) (by decide)
    (fun d hd => by
      rw [subdivWBenes_distinctVertices_length hd]
      have : 1 ≤ 6 * d := by omega
      nlinarith [Nat.two_pow_pos d])
    (fun d hd => by rw [subdivWBenes_distinctVertices_length hd])
    ℋ (fun d => p2Packing (2 * (wBenes d).distinctVertices.length))
    (fun d _ => hP2 (p2Packing_mem_p2PackingClass _))
    (fun d hd => by
      have hwb : (wBenes d).distinctVertices.length = 2 * d * 2 ^ d := by
        rw [Graph.length_distinctVertices, wBenes_def, List.toFinset_card_of_nodup List.nodup_range,
          List.length_range]
      rw [subdivWBenes_distinctVertices_length hd, p2Packing_distinctVertices_length, hwb]
      nlinarith [Nat.two_pow_pos d])
    (fun d hd => by
      have hwb : (wBenes d).distinctVertices.length = 2 * d * 2 ^ d := by
        rw [Graph.length_distinctVertices, wBenes_def, List.toFinset_card_of_nodup List.nodup_range,
          List.length_range]
      rw [subdivWBenes_distinctVertices_length hd, p2Packing_distinctVertices_length, hwb]
      nlinarith [Nat.two_pow_pos d])
    (fun d hd => odd_fractureCoeff_subdivGraph_p2Packing (wBenes_degree hd))
    hrETH

end P2FineGrained

end Papers.arxiv_2301_01696
