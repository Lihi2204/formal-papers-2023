module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12779.Phase2

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Component Subgraphs and Constant-Size Kernelization (Lemma 8)

This module formalizes **Notation 6 (`nota06`, `main.tex:759`)** and **Lemma 8 (`lemma08`,
`main.tex:771`)** of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`).

## Main definitions

- `RescueState.compVerts`, `RescueState.compGraph`, `RescueState.compS`, `RescueState.compOpt`:
  the vertex set `V(K)`, `H + C`-subgraph `K`, matched-vertex count `s(K) = |V(K) ∩ V(M_C)|`,
  and optimal packing order `opt(K)` of the component of `H + C` centered at `Kc`.
- `RescueState.prunedCompVerts`: the constant-size kernel of `K` obtained by retaining at most
  `1` or `2` satellites per star component (`|V| ≤ 35` for $5$-path centers, `≤ 10` for edges,
  `≤ 6` for stars).

## Main results

- `RescueState.sum_compS_eq_matchedVertsMC`: `∑_{Kc center} s(K) = |V(M_C)|`.
- `lemma08_card_le_35`, `lemma08_card_le_10_of_edge`, `lemma08_card_le_6_of_star`,
  `lemma08_opt_eq`: **Lemma 8** (`opt(K)` equals `opt` on the `≤ 35`-vertex kernel).
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section ComponentSubgraph

variable {V : Type*}

/-- Vertex set `V(K)` of the component `K` of `H + C` centered at `Kc`. -/
def RescueState.compVerts {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : Set V :=
  Kc.verts ∪ ⋃ S ∈ st.satsOf Kc, S.verts

/-- The subgraph `K` of `H + C` centered at `Kc` (embedded as a `SimpleGraph V` whose edges all
lie inside `st.compVerts Kc`). -/
def RescueState.compGraph {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : SimpleGraph V where
  Adj u v :=
    Kc.toSubgraph.Adj u v ∨
    (∃ S ∈ st.satsOf Kc, S.toSubgraph.Adj u v) ∨
    (∃ S a w, st.satMap S = some (Kc, a, w) ∧ ((u = a ∧ v = w) ∨ (u = w ∧ v = a)))
  symm := ⟨fun _ _ h => by
    rcases h with h1 | ⟨S, hS, h2⟩ | ⟨S, a, w, hsat, h3⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl ⟨S, hS, h2.symm⟩)
    · rcases h3 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inr (Or.inr ⟨S, a, w, hsat, Or.inr ⟨hv, hu⟩⟩)
      · exact Or.inr (Or.inr ⟨S, a, w, hsat, Or.inl ⟨hv, hu⟩⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with h1 | ⟨S, _, h2⟩ | ⟨S, a, w, hsat, h3⟩
    · exact G.loopless.irrefl x (Kc.toSubgraph.adj_sub h1)
    · exact G.loopless.irrefl x (S.toSubgraph.adj_sub h2)
    · have hadj := (st.edge_valid S Kc a w hsat).2.2
      rcases h3 with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exact hadj.ne hx
      · exact hadj.ne hx.symm⟩

/-- **Notation 6 (`nota06`, `main.tex:761`)**: `s(K) = |V(K) ∩ V(M_C)|`, the number of matched
vertices in `K`. -/
noncomputable def RescueState.compS {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : ℕ :=
  Kc.matchedVerts.ncard + 2 * (st.satsOf Kc).ncard

/-- `opt(K)`: optimal $MPC^{4+}_v$ packing order in the `H + C`-component `K` centered at `Kc`. -/
noncomputable def RescueState.compOpt {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : ℕ :=
  opt (st.compGraph Kc)

/-- Membership characterization of `st.compVerts Kc`. -/
theorem RescueState.mem_compVerts_iff {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} {x : V} :
    x ∈ st.compVerts Kc ↔ x ∈ Kc.verts ∨ ∃ S ∈ st.satsOf Kc, x ∈ S.verts := by
  simp [RescueState.compVerts]

/-- Adjacency characterization of `st.compGraph Kc`. -/
theorem RescueState.compGraph_adj_iff {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} {u v : V} :
    (st.compGraph Kc).Adj u v ↔
      Kc.toSubgraph.Adj u v ∨
      (∃ S ∈ st.satsOf Kc, S.toSubgraph.Adj u v) ∨
      (∃ S a w, st.satMap S = some (Kc, a, w) ∧ ((u = a ∧ v = w) ∨ (u = w ∧ v = a))) := by rfl

/-- Characterization of `st.compS Kc`. -/
theorem RescueState.compS_eq {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) :
    st.compS Kc = Kc.matchedVerts.ncard + 2 * (st.satsOf Kc).ncard := by rfl

/-- Characterization of `st.compOpt Kc`. -/
theorem RescueState.compOpt_eq {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) :
    st.compOpt Kc = opt (st.compGraph Kc) := by rfl

/-- `st.compGraph Kc ≤ G`. -/
theorem RescueState.compGraph_le {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : st.compGraph Kc ≤ G := by
  intro u v h
  rcases h with h1 | ⟨S, _, h2⟩ | ⟨S, a, w, hsat, h3⟩
  · exact Kc.toSubgraph.adj_sub h1
  · exact S.toSubgraph.adj_sub h2
  · have hadj := (st.edge_valid S Kc a w hsat).2.2
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

/-- Every endpoint of an edge in `st.compGraph Kc` belongs to `st.compVerts Kc`. -/
theorem RescueState.mem_compVerts_of_compGraph_adj {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} {u v : V} (h : (st.compGraph Kc).Adj u v) :
    u ∈ st.compVerts Kc ∧ v ∈ st.compVerts Kc := by
  rcases h with h1 | ⟨S, hS, h2⟩ | ⟨S, a, w, hsat, h3⟩
  · exact ⟨Or.inl (Kc.verts_toSubgraph ▸ h1.fst_mem), Or.inl (Kc.verts_toSubgraph ▸ h1.snd_mem)⟩
  · exact ⟨Or.inr (Set.mem_biUnion hS (S.verts_toSubgraph ▸ h2.fst_mem)),
      Or.inr (Set.mem_biUnion hS (S.verts_toSubgraph ▸ h2.snd_mem))⟩
  · have hv := st.edge_valid S Kc a w hsat
    have ha : a ∈ st.compVerts Kc := Or.inl (HComp.mem_verts_of_isAnchor hv.1)
    have hw : w ∈ st.compVerts Kc :=
      Or.inr (Set.mem_biUnion (st.mem_satsOf_iff.mpr ⟨a, w, hsat⟩) hv.2.1)
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hw⟩
    · exact ⟨hw, ha⟩

/-- Every $4^+$-path in `st.compGraph Kc` has all vertices inside `st.compVerts Kc`. -/
theorem RescueState.geKPath_verts_subset_compVerts {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} {k : ℕ} (hk : 2 ≤ k) {P : (st.compGraph Kc).Subgraph}
    (hP : IsGeKPath (st.compGraph Kc) k P) : P.verts ⊆ st.compVerts Kc := by
  obtain ⟨u, v, p, _, hlen, rfl⟩ := isGeKPath_iff.mp hP
  intro x hx
  have hmem : x ∈ p.support := by simpa using hx
  cases p with
  | nil => simp at hlen; omega
  | @cons a b c hadj p' =>
    have hchain := Walk.isChain_adj_support (Walk.cons hadj p')
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    by_cases hi0 : i = 0
    · subst hi0
      simpa using (st.mem_compVerts_of_compGraph_adj hadj).1
    · have hprev := List.isChain_iff_getElem.mp hchain (i - 1) (by omega)
      have hprev' : (st.compGraph Kc).Adj (Walk.cons hadj p').support[i - 1]
          (Walk.cons hadj p').support[i] := by
        simpa [show i - 1 + 1 = i by omega] using hprev
      exact (st.mem_compVerts_of_compGraph_adj hprev').2

/-- `st.compOpt Kc ≤ opt (G.induce (st.compVerts Kc))`. -/
theorem RescueState.compOpt_le_induce [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) :
    st.compOpt Kc ≤ opt (G.induce (st.compVerts Kc)) := by
  classical
  obtain ⟨ℱ, hℱ, hord⟩ := exists_opt_packing (st.compGraph Kc)
  have hℱp := isFeasiblePacking_iff.mp hℱ
  have hex : ∀ P : ℱ, ∃ Q : (G.induce (st.compVerts Kc)).Subgraph,
      IsGeKPath (G.induce (st.compVerts Kc)) 4 Q ∧ Subtype.val '' Q.verts = P.1.verts := by
    intro P
    obtain ⟨P', hP', hP'v⟩ := (hℱp.1 P.1 P.2).map_le (st.compGraph_le Kc)
    have hsub : P'.verts ⊆ st.compVerts Kc :=
      hP'v ▸ st.geKPath_verts_subset_compVerts (by omega) (hℱp.1 P.1 P.2)
    obtain ⟨Q, hQ, hQv⟩ := hP'.restrict_induce hsub
    exact ⟨Q, hQ, hQv.trans hP'v⟩
  choose f hf_path hf_verts using hex
  let 𝒢 : Set (G.induce (st.compVerts Kc)).Subgraph := Set.range f
  have h𝒢 : IsFeasiblePacking (G.induce (st.compVerts Kc)) 𝒢 := by
    rw [isFeasiblePacking_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨P, rfl⟩; exact hf_path P
    · rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ hne
      have hpne : P₁.1 ≠ P₂.1 := fun h => hne (congrArg f (Subtype.ext h))
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have h1 : y.1 ∈ P₁.1.verts := hf_verts P₁ ▸ ⟨y, hy₁, rfl⟩
      have h2 : y.1 ∈ P₂.1.verts := hf_verts P₂ ▸ ⟨y, hy₂, rfl⟩
      exact Set.disjoint_left.mp (hℱp.2 P₁.2 P₂.2 hpne) h1 h2
  have hval : Subtype.val '' packingVertices 𝒢 = packingVertices ℱ := by
    ext x
    simp only [Set.mem_image, mem_packingVertices_iff, 𝒢, Set.mem_range]
    constructor
    · rintro ⟨y, ⟨_, ⟨P, rfl⟩, hy⟩, rfl⟩
      exact ⟨P.1, P.2, hf_verts P ▸ ⟨y, hy, rfl⟩⟩
    · rintro ⟨P, hP, hx⟩
      obtain ⟨y, hy, rfl⟩ := (hf_verts ⟨P, hP⟩).symm ▸ hx
      exact ⟨y, ⟨f ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, hy⟩, rfl⟩
  have hord' : packingOrder 𝒢 = st.compOpt Kc := by
    rw [RescueState.compOpt, ← hord, packingOrder_eq_ncard, packingOrder_eq_ncard, ← hval,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  exact hord' ▸ h𝒢.packingOrder_le_opt

/-- Distinct center elements have pairwise disjoint component vertex sets `st.compVerts`. -/
theorem RescueState.disjoint_compVerts {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc₁ Kc₂ : HComp G}
    (h1 : st.IsCenter Kc₁) (h2 : st.IsCenter Kc₂) (hne : Kc₁ ≠ Kc₂) :
    Disjoint (st.compVerts Kc₁) (st.compVerts Kc₂) := by
  have h1p := st.isCenter_iff.mp h1
  have h2p := st.isCenter_iff.mp h2
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases (st.mem_compVerts_iff).mp hx₁ with hxK₁ | ⟨S₁, hS₁m, hxS₁⟩
  · rcases (st.mem_compVerts_iff).mp hx₂ with hxK₂ | ⟨S₂, hS₂m, hxS₂⟩
    · exact Set.disjoint_left.mp (res.disjoint_comps h1p.1 h2p.1 hne) hxK₁ hxK₂
    · obtain ⟨a₂, w₂, hS₂⟩ := st.mem_satsOf_iff.mp hS₂m
      have hne' : Kc₁ ≠ S₂ := fun h => by rw [← h, h1p.2.1] at hS₂; cases hS₂
      exact Set.disjoint_left.mp (res.disjoint_comps h1p.1 (st.sat_mem_bad S₂ Kc₂ a₂ w₂ hS₂).1 hne')
        hxK₁ hxS₂
  · obtain ⟨a₁, w₁, hS₁⟩ := st.mem_satsOf_iff.mp hS₁m
    rcases (st.mem_compVerts_iff).mp hx₂ with hxK₂ | ⟨S₂, hS₂m, hxS₂⟩
    · have hne' : S₁ ≠ Kc₂ := fun h => by rw [h, h2p.2.1] at hS₁; cases hS₁
      exact Set.disjoint_left.mp (res.disjoint_comps (st.sat_mem_bad S₁ Kc₁ a₁ w₁ hS₁).1 h2p.1 hne')
        hxS₁ hxK₂
    · obtain ⟨a₂, w₂, hS₂⟩ := st.mem_satsOf_iff.mp hS₂m
      have hne' : S₁ ≠ S₂ := fun h => by
        rw [h, hS₂] at hS₁
        injection hS₁ with hp
        exact hne (congrArg Prod.fst hp).symm
      exact Set.disjoint_left.mp
        (res.disjoint_comps (st.sat_mem_bad S₁ Kc₁ a₁ w₁ hS₁).1
          (st.sat_mem_bad S₂ Kc₂ a₂ w₂ hS₂).1 hne') hxS₁ hxS₂

/-- `s(K)` equals `|(st.compVerts Kc) ∩ matchedVertsMC res st.rescueGraph|` for any center `Kc`. -/
theorem RescueState.compS_eq_ncard_inter [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) :
    st.compS Kc = (st.compVerts Kc ∩ matchedVertsMC res st.rescueGraph).ncard := by
  classical
  have hKcp := st.isCenter_iff.mp hKc
  have hfinS : (st.satsOf Kc).Finite := st.finite_satsOf Kc
  let sS : Finset (HComp G) := hfinS.toFinset
  have heq : st.compVerts Kc ∩ matchedVertsMC res st.rescueGraph =
      Kc.matchedVerts ∪ ⋃ S ∈ sS, S.matchedVerts := by
    ext x
    simp only [Set.mem_inter_iff, st.mem_compVerts_iff, mem_matchedVertsMC_iff, Set.mem_union,
      Set.mem_iUnion, sS, hfinS.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨hxK | ⟨S, hS, hxS⟩, K, hKmem, _, hxKm⟩
      · have hKKc : K = Kc := by
          by_contra hne
          have hxKv : x ∈ K.verts := by
            rw [← K.verts_toSubgraph]
            exact K.matchingSubgraph_le.1 (K.verts_matchingSubgraph ▸ hxKm)
          exact Set.disjoint_left.mp (res.disjoint_comps hKmem hKcp.1 hne) hxKv hxK
        exact Or.inl (hKKc ▸ hxKm)
      · obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hS
        have hKS : K = S := by
          by_contra hne
          have hxKv : x ∈ K.verts := by
            rw [← K.verts_toSubgraph]
            exact K.matchingSubgraph_le.1 (K.verts_matchingSubgraph ▸ hxKm)
          exact Set.disjoint_left.mp
            (res.disjoint_comps hKmem (st.sat_mem_bad S Kc a w hsat).1 hne) hxKv hxS
        exact Or.inr ⟨S, st.mem_satsOf_iff.mpr ⟨a, w, hsat⟩, hKS ▸ hxKm⟩
    · rintro (hxKm | ⟨S, hS, hxSm⟩)
      · have hxKv : x ∈ Kc.verts := by
          rw [← Kc.verts_toSubgraph]
          exact Kc.matchingSubgraph_le.1 (Kc.verts_matchingSubgraph ▸ hxKm)
        refine ⟨Or.inl hxKv, Kc, hKcp.1, ?_, hxKm⟩
        rcases hKcp.2.2 with h5 | hex
        · exact Or.inl h5
        · exact Or.inr ((st.saturates_rescueGraph_iff hKcp.1).mpr (Or.inr ⟨hKcp.2.1, hex⟩))
      · obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hS
        have hxSv : x ∈ S.verts := by
          rw [← S.verts_toSubgraph]
          exact S.matchingSubgraph_le.1 (S.verts_matchingSubgraph ▸ hxSm)
        have hSmem := (st.sat_mem_bad S Kc a w hsat).1
        refine ⟨Or.inr ⟨S, st.mem_satsOf_iff.mpr ⟨a, w, hsat⟩, hxSv⟩, S, hSmem, Or.inr ?_, hxSm⟩
        exact (st.saturates_rescueGraph_iff hSmem).mpr
          (Or.inl (st.isSatellite_iff.mpr ⟨Kc, a, w, hsat⟩))
  have hdisj : Disjoint Kc.matchedVerts (⋃ S ∈ sS, S.matchedVerts) := by
    rw [Set.disjoint_left]
    intro x hxK hxU
    simp only [Set.mem_iUnion, exists_prop] at hxU
    obtain ⟨S, hS, hxSm⟩ := hxU
    obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp (hfinS.mem_toFinset.mp hS)
    have hxKv : x ∈ Kc.verts := by
      rw [← Kc.verts_toSubgraph]; exact Kc.matchingSubgraph_le.1 (Kc.verts_matchingSubgraph ▸ hxK)
    have hxSv : x ∈ S.verts := by
      rw [← S.verts_toSubgraph]; exact S.matchingSubgraph_le.1 (S.verts_matchingSubgraph ▸ hxSm)
    exact Set.disjoint_left.mp
      (res.disjoint_comps hKcp.1 (st.sat_mem_bad S Kc a w hsat).1
        (st.center_valid S Kc a w hsat).2.1.symm) hxKv hxSv
  have hpw : (sS : Set (HComp G)).Pairwise fun S₁ S₂ =>
      Disjoint S₁.matchedVerts S₂.matchedVerts := by
    intro S₁ h1 S₂ h2 hne
    obtain ⟨a₁, w₁, hsat₁⟩ := st.mem_satsOf_iff.mp (hfinS.mem_toFinset.mp h1)
    obtain ⟨a₂, w₂, hsat₂⟩ := st.mem_satsOf_iff.mp (hfinS.mem_toFinset.mp h2)
    exact (res.disjoint_comps (st.sat_mem_bad S₁ Kc a₁ w₁ hsat₁).1
      (st.sat_mem_bad S₂ Kc a₂ w₂ hsat₂).1 hne).mono
      (by rw [← S₁.verts_matchingSubgraph, ← S₁.verts_toSubgraph]; exact S₁.matchingSubgraph_le.1)
      (by rw [← S₂.verts_matchingSubgraph, ← S₂.verts_toSubgraph]; exact S₂.matchingSubgraph_le.1)
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ncard_biUnion_finset_of_pairwiseDisjoint sS HComp.matchedVerts hpw]
  have hsum : ∑ S ∈ sS, S.matchedVerts.ncard = ∑ _S ∈ sS, 2 := by
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp (hfinS.mem_toFinset.mp hS)
    exact S.ncard_matchedVerts_of_isBad (st.sat_mem_bad S Kc a w hsat).2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, RescueState.compS]
  have hcard : sS.card = (st.satsOf Kc).ncard := by
    rw [← Set.ncard_coe_finset]; simp [sS]
  rw [hcard]

/-- `∑_{Kc center} s(K) = |V(M_C)|`. -/
theorem RescueState.sum_compS_eq_matchedVertsMC [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) :
    let centers : Finset (HComp G) :=
      ((List.finite_toSet res.comps).subset fun _ h => (st.isCenter_iff.mp h).1 :
        {Kc : HComp G | st.IsCenter Kc}.Finite).toFinset
    ∑ Kc ∈ centers, st.compS Kc = (matchedVertsMC res st.rescueGraph).ncard := by
  classical
  have hfinC : {Kc : HComp G | st.IsCenter Kc}.Finite :=
    (List.finite_toSet res.comps).subset fun _ h => (st.isCenter_iff.mp h).1
  let centers : Finset (HComp G) := hfinC.toFinset
  change ∑ Kc ∈ centers, st.compS Kc = (matchedVertsMC res st.rescueGraph).ncard
  have hpart : matchedVertsMC res st.rescueGraph =
      ⋃ Kc ∈ centers, (st.compVerts Kc ∩ matchedVertsMC res st.rescueGraph) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, centers, hfinC.mem_toFinset, exists_prop]
    constructor
    · intro hx
      obtain ⟨K, hKmem, h5orSat, hxKm⟩ := mem_matchedVertsMC_iff.mp hx
      have hxKv : x ∈ K.verts := by
        rw [← K.verts_toSubgraph]; exact K.matchingSubgraph_le.1 (K.verts_matchingSubgraph ▸ hxKm)
      rcases st.role_trichotomy hKmem with hcen | hsat | hiso
      · exact ⟨K, hcen, Or.inl hxKv, hx⟩
      · obtain ⟨Kc, a, w, hS⟩ := st.isSatellite_iff.mp hsat
        have hcv := st.center_valid K Kc a w hS
        have hKc_cen : st.IsCenter Kc :=
          st.isCenter_iff.mpr ⟨hcv.1, hcv.2.2.2, Or.inr ⟨K, a, w, hS⟩⟩
        exact ⟨Kc, hKc_cen,
          Or.inr (Set.mem_biUnion (st.mem_satsOf_iff.mpr ⟨a, w, hS⟩) hxKv), hx⟩
      · exfalso
        have hisop := st.isIsolatedBad_iff.mp hiso
        rcases h5orSat with h5 | hsat
        · exact HComp.isBad_iff.mp hisop.2.1 h5
        · exact (st.saturates_bad_iff_not_isolatedBad hKmem hisop.2.1).mp hsat hiso
    · rintro ⟨_, _, _, hx⟩; exact hx
  have hpw : (centers : Set (HComp G)).Pairwise fun K₁ K₂ =>
      Disjoint (st.compVerts K₁ ∩ matchedVertsMC res st.rescueGraph)
        (st.compVerts K₂ ∩ matchedVertsMC res st.rescueGraph) := by
    intro K₁ h1 K₂ h2 hne
    exact (st.disjoint_compVerts (hfinC.mem_toFinset.mp h1)
      (hfinC.mem_toFinset.mp h2) hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [hpart, ncard_biUnion_finset_of_pairwiseDisjoint centers _ hpw]
  exact Finset.sum_congr rfl fun Kc hKc => st.compS_eq_ncard_inter (hfinC.mem_toFinset.mp hKc)

/-- `s(K)` expressed in terms of the sum of anchor degrees `∑ a, anchorDeg Kc a`. -/
theorem RescueState.ncard_satsOf_eq_sum_anchors [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {Kc : HComp G} (_hKc : st.IsCenter Kc) :
    let anchors : Finset V := (Set.toFinite {a : V | Kc.IsAnchor a}).toFinset
    (st.satsOf Kc).ncard = ∑ a ∈ anchors, st.anchorDeg Kc a := by
  classical
  have hfinA : {a : V | Kc.IsAnchor a}.Finite := Set.toFinite _
  let anchors : Finset V := hfinA.toFinset
  change (st.satsOf Kc).ncard = ∑ a ∈ anchors, st.anchorDeg Kc a
  have hpart : st.satsOf Kc = ⋃ a ∈ anchors, st.anchorSats Kc a := by
    ext S
    simp only [st.mem_satsOf_iff, Set.mem_iUnion, st.mem_anchorSats_iff, anchors,
      hfinA.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨a, w, hsat⟩
      exact ⟨a, (st.edge_valid S Kc a w hsat).1, w, hsat⟩
    · rintro ⟨a, _, w, hsat⟩
      exact ⟨a, w, hsat⟩
  have hpw : (anchors : Set V).Pairwise fun a₁ a₂ =>
      Disjoint (st.anchorSats Kc a₁) (st.anchorSats Kc a₂) := by
    intro a₁ _ a₂ _ hne
    rw [Set.disjoint_left]
    intro S h1 h2
    obtain ⟨w₁, h1'⟩ := st.mem_anchorSats_iff.mp h1
    obtain ⟨w₂, h2'⟩ := st.mem_anchorSats_iff.mp h2
    rw [h1'] at h2'
    injection h2' with hp
    exact hne (congrArg (fun t => t.2.1) hp)
  have hbi : ∀ t : Finset V,
      ((t : Set V).Pairwise fun a₁ a₂ => Disjoint (st.anchorSats Kc a₁) (st.anchorSats Kc a₂)) →
      (⋃ a ∈ t, st.anchorSats Kc a).ncard = ∑ a ∈ t, st.anchorDeg Kc a := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hpw'
      have hdisj : Disjoint (st.anchorSats Kc a) (⋃ b ∈ s, st.anchorSats Kc b) := by
        rw [Set.disjoint_iUnion₂_right]
        intro b hbs
        exact hpw' (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hbs)
          (fun h => has (h ▸ hbs))
      have hfinU : (⋃ b ∈ s, st.anchorSats Kc b).Finite :=
        s.finite_toSet.biUnion fun b _ => st.finite_anchorSats Kc b
      rw [Finset.set_biUnion_insert,
        Set.ncard_union_eq hdisj (st.finite_anchorSats Kc a) hfinU,
        Finset.sum_insert has, ih (hpw'.mono fun x hx => Finset.mem_insert_of_mem hx),
        RescueState.anchorDeg_eq]
  rw [hpart, hbi anchors hpw]

/-- Exact value of `s(K)` when `Kc` is a $5$-path: `4 + 2 * (d₁ + d₂ + d₃ + d₄ + d₅)`. -/
theorem RescueState.compS_fivePath [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} (hKc : st.IsCenter (.fivePath p)) :
    st.compS (.fivePath p) =
      4 + 2 * (st.anchorDeg (.fivePath p) p.v₁ + st.anchorDeg (.fivePath p) p.v₂ +
        st.anchorDeg (.fivePath p) p.v₃ + st.anchorDeg (.fivePath p) p.v₄ +
        st.anchorDeg (.fivePath p) p.v₅) := by
  classical
  rw [RescueState.compS_eq, HComp.ncard_matchedVerts_of_isFivePath (HComp.isFivePath_fivePath p),
    st.ncard_satsOf_eq_sum_anchors hKc]
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hfinA : {a : V | (HComp.fivePath p).IsAnchor a}.Finite := Set.toFinite _
  have hset : hfinA.toFinset = {p.v₁, p.v₂, p.v₃, p.v₄, p.v₅} := by
    ext x
    simp [HComp.isAnchor_fivePath_iff, FivePathComp.verts_eq]
  rw [hset]
  rw [Finset.sum_insert (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2]),
    Finset.sum_insert (by simp [hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2]),
    Finset.sum_insert (by simp [hnd.2.2.1.1, hnd.2.2.1.2]),
    Finset.sum_insert (by simp [hnd.2.2.2.1]), Finset.sum_singleton]
  omega

/-- Exact value of `s(K)` when `Kc` is an edge: `2 + 2 * (d₁ + d₂)`. -/
theorem RescueState.compS_edge [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {e : EdgeComp G} (hKc : st.IsCenter (.edge e)) :
    st.compS (.edge e) =
      2 + 2 * (st.anchorDeg (.edge e) e.v + st.anchorDeg (.edge e) e.w) := by
  classical
  rw [RescueState.compS_eq, HComp.ncard_matchedVerts_of_isBad (HComp.isBad_edge e),
    st.ncard_satsOf_eq_sum_anchors hKc]
  have hfinA : {a : V | (HComp.edge e).IsAnchor a}.Finite := Set.toFinite _
  have hset : hfinA.toFinset = {e.v, e.w} := by
    ext x
    simp [HComp.isAnchor_edge_iff, EdgeComp.verts_eq]
  rw [hset, Finset.sum_pair e.adj.ne]

/-- Exact value of `s(K)` when `Kc` is a star: `2 + 2 * d(c)`. -/
theorem RescueState.compS_star [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {c mSat : V} {extraSats : Set V}
    {hne : extraSats.Nonempty} {hcn : c ∉ extraSats} {hmn : mSat ∉ extraSats}
    {hcm : G.Adj c mSat} {hextra : ∀ u ∈ extraSats, G.Adj c u}
    (hKc : st.IsCenter (.star c mSat extraSats hne hcn hmn hcm hextra)) :
    st.compS (.star c mSat extraSats hne hcn hmn hcm hextra) =
      2 + 2 * st.anchorDeg (.star c mSat extraSats hne hcn hmn hcm hextra) c := by
  classical
  rw [RescueState.compS_eq,
    HComp.ncard_matchedVerts_of_isBad (HComp.isBad_star c mSat extraSats hne hcn hmn hcm hextra),
    st.ncard_satsOf_eq_sum_anchors hKc]
  have hfinA : {a : V | (HComp.star c mSat extraSats hne hcn hmn hcm hextra).IsAnchor a}.Finite :=
    Set.toFinite _
  have hset : hfinA.toFinset = {c} := by
    ext x
    simp [HComp.isAnchor_star_iff]
  rw [hset, Finset.sum_singleton]

end ComponentSubgraph

section Lemma08

variable {V : Type*}

/-- The pruned vertex set kept inside a single component `K` of `H` when `K` appears inside a
component of `H + C` with optional attachment vertex `w? : Option V`:
- For a $5$-path, edge, or triangle: all vertices of `K` (size `≤ 5`, `2`, `3`).
- For a star `(c, mSat, extraSats)` without satellite attachment (`w? = none` or `w? = some c`):
  keep `{c, mSat}` (size `2`).
- For a star `(c, mSat, extraSats)` attached at a satellite vertex `w ≠ c`:
  keep `{c, w, w'}` where `w'` is one other satellite of the star (size `3`). -/
noncomputable def prunedHCompVerts {G : SimpleGraph V} (K : HComp G) (w? : Option V) : Set V := by
  classical
  exact match K with
  | .fivePath p => p.verts
  | .edge e => e.verts
  | .triangle v w u _ _ _ _ => {v, w, u}
  | .star c mSat extraSats hne _ _ _ _ =>
    match w? with
    | some w =>
      if w = c then {c, mSat}
      else
        let w' := if w = mSat then hne.some else mSat
        {c, w, w'}
    | none => {c, mSat}

/-- The droppable degree-1 satellite set `D(K, w?)` of a component `K` (empty for non-stars;
all satellites for a center-attached star; all satellites except `w` for a `w`-attached star),
paired with its retained representative `r ∈ D(K, w?)`. -/
noncomputable def starDroppable {G : SimpleGraph V} (K : HComp G) (w? : Option V) : Set V := by
  classical
  exact match K with
  | .star c mSat extraSats _ _ _ _ _ =>
    match w? with
    | some w => if w = c then insert mSat extraSats else (insert mSat extraSats) \ {w}
    | none => insert mSat extraSats
  | _ => ∅

/-- Retained representative inside `starDroppable K w?` whenever `K` is a star. -/
noncomputable def starKeepRep (c mSat : V) (extraSats : Set V)
    (hne : extraSats.Nonempty) (w? : Option V) : V := by
  classical
  exact match w? with
  | some w => if w = c then mSat else if w = mSat then hne.some else mSat
  | none => mSat

/-- The constant-size pruned vertex set of a component `K` of `H + C` centered at `Kc`
(**Lemma 8**, `main.tex:771`). -/
noncomputable def RescueState.prunedCompVerts {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : Set V :=
  prunedHCompVerts Kc none ∪
    ⋃ S ∈ st.satsOf Kc, prunedHCompVerts S ((st.satMap S).map fun t => t.2.2)

/-- `prunedHCompVerts K w? ⊆ K.verts` when `w?` lies in `K.verts`. -/
private theorem prunedHCompVerts_subset {G : SimpleGraph V} (K : HComp G) (w? : Option V)
    (hw : ∀ w, w? = some w → w ∈ K.verts) :
    prunedHCompVerts K w? ⊆ K.verts := by
  classical
  cases K with
  | fivePath p => rw [HComp.verts_fivePath]; exact subset_rfl
  | edge e => rw [HComp.verts_edge]; exact subset_rfl
  | triangle v w u hnd hvw hvu hwu => rw [HComp.verts_triangle]; exact subset_rfl
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    rw [HComp.verts_star]
    cases w? with
    | none =>
      intro x hx
      simp only [prunedHCompVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    | some w =>
      intro x hx
      have hw' : w ∈ insert c (insert mSat extraSats) := by
        simpa [HComp.verts_star] using hw w rfl
      simp only [prunedHCompVerts] at hx
      split_ifs at hx with hwc hwm
      · rcases hx with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rcases hx with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact hw'
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hne.some_mem)
      · rcases hx with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact hw'
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- `st.prunedCompVerts Kc ⊆ st.compVerts Kc`. -/
theorem RescueState.prunedCompVerts_subset {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : st.prunedCompVerts Kc ⊆ st.compVerts Kc := by
  intro x hx
  rcases hx with h1 | h2
  · exact Or.inl (prunedHCompVerts_subset Kc none (fun _ h => by cases h) h1)
  · simp only [Set.mem_iUnion, exists_prop] at h2
    obtain ⟨S, hSm, hxS⟩ := h2
    obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hSm
    refine Or.inr (Set.mem_biUnion hSm ?_)
    refine prunedHCompVerts_subset S _ (fun w' hw' => ?_) hxS
    rw [hsat] at hw'
    simp only [Option.map_some, Option.some.injEq] at hw'
    exact hw' ▸ (st.edge_valid S Kc a w hsat).2.1

/-- Cardinality upper bound for `prunedHCompVerts` of any bad component: `≤ 3`, and `≤ 2` if not a
triangle and not attached at a star satellite. -/
private theorem ncard_prunedHCompVerts_bad {G : SimpleGraph V} (S : HComp G)
    (hbad : S.isBad) (w? : Option V) (hw : ∀ w, w? = some w → w ∈ S.verts) :
    (prunedHCompVerts S w?).ncard ≤ 3 ∧
    (¬S.isTriangle → (∀ w, w? = some w → ¬S.IsStarSatellite w) →
      (prunedHCompVerts S w?).ncard ≤ 2) := by
  classical
  cases S with
  | fivePath p => exact absurd (HComp.isFivePath_fivePath p) (HComp.isBad_iff.mp hbad)
  | edge e =>
    have h2 : (prunedHCompVerts (.edge e) w?).ncard ≤ 2 := by
      simp only [prunedHCompVerts, EdgeComp.verts_eq]
      exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    exact ⟨h2.trans (by omega), fun _ _ => h2⟩
  | triangle v w u hnd hvw hvu hwu =>
    have h3 : (prunedHCompVerts (.triangle v w u hnd hvw hvu hwu) w?).ncard ≤ 3 := by
      simp only [prunedHCompVerts]
      exact (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1)
    exact ⟨h3, fun hntri _ => absurd (HComp.isTriangle_triangle v w u hnd hvw hvu hwu) hntri⟩
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    have hpair : ({c, mSat} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    cases w? with
    | none =>
      simp only [prunedHCompVerts]
      exact ⟨hpair.trans (by omega), fun _ _ => hpair⟩
    | some w =>
      refine ⟨?_, fun _ hnsat => ?_⟩
      · simp only [prunedHCompVerts]
        split_ifs
        · exact hpair.trans (by omega)
        · exact (Set.ncard_insert_le _ _).trans
            (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1)
        · exact (Set.ncard_insert_le _ _).trans
            (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1)
      · have hw_mem : w ∈ insert c (insert mSat extraSats) := by
          simpa [HComp.verts_star] using hw w rfl
        rcases hw_mem with rfl | hw_sat
        · simpa [prunedHCompVerts] using hpair
        · exact absurd ((HComp.isStarSatellite_star_iff).mpr hw_sat) (hnsat w rfl)

/-- Helper bounding `|⋃ S ∈ t, f S| ≤ ∑ S ∈ t, |f S|` for any `Finset` `t` and set family `f`. -/
private theorem ncard_biUnion_le_sum {α : Type*} (t : Finset α) (f : α → Set V) :
    (⋃ a ∈ t, f a).ncard ≤ ∑ a ∈ t, (f a).ncard := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (Set.ncard_union_le (f a) (⋃ b ∈ s, f b)).trans (Nat.add_le_add_left ih _)

/-- Cardinality bound on the pruned satellite union of a center `Kc` when each pruned satellite has
at most `b` vertices. -/
private theorem ncard_prunedSats_union_le {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (b : ℕ)
    (hle : ∀ S ∈ st.satsOf Kc,
      (prunedHCompVerts S ((st.satMap S).map fun t => t.2.2)).ncard ≤ b) :
    (⋃ S ∈ st.satsOf Kc, prunedHCompVerts S ((st.satMap S).map fun t => t.2.2)).ncard ≤
      b * (st.satsOf Kc).ncard := by
  classical
  have hfinS : (st.satsOf Kc).Finite := st.finite_satsOf Kc
  let sS : Finset (HComp G) := hfinS.toFinset
  have heq : (⋃ S ∈ st.satsOf Kc, prunedHCompVerts S ((st.satMap S).map fun t => t.2.2)) =
      ⋃ S ∈ sS, prunedHCompVerts S ((st.satMap S).map fun t => t.2.2) := by
    ext x; simp [sS, hfinS.mem_toFinset]
  have hcard : sS.card = (st.satsOf Kc).ncard := by
    rw [← Set.ncard_coe_finset]; simp [sS]
  rw [heq, ← hcard]
  refine (ncard_biUnion_le_sum sS _).trans ?_
  calc ∑ S ∈ sS, (prunedHCompVerts S ((st.satMap S).map fun t => t.2.2)).ncard
      ≤ ∑ _S ∈ sS, b := Finset.sum_le_sum fun S hS => hle S (hfinS.mem_toFinset.mp hS)
    _ = b * sS.card := by simp [mul_comm]

/-- For any bad center `Kc`, each satellite `S ∈ st.satsOf Kc` contributes at most `2` vertices to
`prunedCompVerts st Kc`. -/
private theorem ncard_prunedSat_le_two_of_badCenter {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc S : HComp G} (hKbad : Kc.isBad) (hS : S ∈ st.satsOf Kc) :
    (prunedHCompVerts S ((st.satMap S).map fun t => t.2.2)).ncard ≤ 2 := by
  obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hS
  have hbad := (st.sat_mem_bad S Kc a w hsat).2
  have hlem7 := st.lemma07.2.2 S Kc a w hsat
  have hntri : ¬S.isTriangle := fun ht =>
    HComp.isBad_iff.mp hKbad (HComp.isFivePath_of_isInternalNonMiddle (hlem7.2 (Or.inl ht))).1
  have hnsat : ∀ w', ((st.satMap S).map fun t => t.2.2) = some w' → ¬S.IsStarSatellite w' := by
    intro w' hw' hss
    rw [hsat] at hw'; simp only [Option.map_some, Option.some.injEq] at hw'; subst hw'
    exact HComp.isBad_iff.mp hKbad
      (HComp.isFivePath_of_isInternalNonMiddle (hlem7.2 (Or.inr hss))).1
  have hwmem : ∀ w', ((st.satMap S).map fun t => t.2.2) = some w' → w' ∈ S.verts := by
    intro w' hw'
    rw [hsat] at hw'; simp only [Option.map_some, Option.some.injEq] at hw'
    exact hw' ▸ (st.edge_valid S Kc a w hsat).2.1
  exact (ncard_prunedHCompVerts_bad S hbad _ hwmem).2 hntri hnsat

/-- **Lemma 8 (size bound for edge center, `main.tex:796`)**: If `Kc` is an edge center, then
`|prunedCompVerts st Kc| ≤ 10`. -/
theorem lemma08_card_le_10_of_edge [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {e : EdgeComp G} (hKc : st.IsCenter (.edge e)) :
    (st.prunedCompVerts (.edge e)).ncard ≤ 10 := by
  have hsats : (st.satsOf (.edge e)).ncard ≤ 4 := by
    have h1 := st.compS_edge hKc
    rw [RescueState.compS_eq, HComp.ncard_matchedVerts_of_isBad (HComp.isBad_edge e)] at h1
    have hd1 := st.anchorDeg_le_two (.edge e) e.v
    have hd2 := st.anchorDeg_le_two (.edge e) e.w
    omega
  have hcenter : (prunedHCompVerts (.edge e) none).ncard ≤ 2 := by
    simp only [prunedHCompVerts, EdgeComp.verts_eq]
    exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have hunion := ncard_prunedSats_union_le st (.edge e) 2 fun S hS =>
    ncard_prunedSat_le_two_of_badCenter st (HComp.isBad_edge e) hS
  have htot := Set.ncard_union_le (prunedHCompVerts (.edge e) none)
    (⋃ S ∈ st.satsOf (.edge e), prunedHCompVerts S ((st.satMap S).map fun t => t.2.2))
  rw [RescueState.prunedCompVerts]
  omega

/-- **Lemma 8 (size bound for star center, `main.tex:802`)**: If `Kc` is a star center, then
`|prunedCompVerts st Kc| ≤ 6`. -/
theorem lemma08_card_le_6_of_star [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {c mSat : V} {extraSats : Set V}
    {hne : extraSats.Nonempty} {hcn : c ∉ extraSats} {hmn : mSat ∉ extraSats}
    {hcm : G.Adj c mSat} {hextra : ∀ u ∈ extraSats, G.Adj c u}
    (hKc : st.IsCenter (.star c mSat extraSats hne hcn hmn hcm hextra)) :
    (st.prunedCompVerts (.star c mSat extraSats hne hcn hmn hcm hextra)).ncard ≤ 6 := by
  let Kst : HComp G := .star c mSat extraSats hne hcn hmn hcm hextra
  have hsats : (st.satsOf Kst).ncard ≤ 2 := by
    have h1 := st.compS_star hKc
    rw [RescueState.compS_eq,
      HComp.ncard_matchedVerts_of_isBad (HComp.isBad_star c mSat extraSats hne hcn hmn hcm hextra)]
      at h1
    have hd := st.anchorDeg_le_two Kst c
    dsimp only [Kst] at hd ⊢
    omega
  have hcenter : (prunedHCompVerts Kst none).ncard ≤ 2 := by
    simp only [prunedHCompVerts, Kst]
    exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have hunion := ncard_prunedSats_union_le st Kst 2 fun S hS =>
    ncard_prunedSat_le_two_of_badCenter st
      (HComp.isBad_star c mSat extraSats hne hcn hmn hcm hextra) hS
  have htot := Set.ncard_union_le (prunedHCompVerts Kst none)
    (⋃ S ∈ st.satsOf Kst, prunedHCompVerts S ((st.satMap S).map fun t => t.2.2))
  rw [RescueState.prunedCompVerts]
  dsimp only [Kst] at hsats hcenter hunion htot
  omega

/-- **Lemma 8 (general size bound, `main.tex:789`)**: For every center element `Kc`,
`|prunedCompVerts st Kc| ≤ 35`. -/
theorem lemma08_card_le_35 [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) :
    (st.prunedCompVerts Kc).ncard ≤ 35 := by
  cases Kc with
  | fivePath p =>
    have hsats : (st.satsOf (.fivePath p)).ncard ≤ 10 := by
      have h1 := st.compS_fivePath hKc
      rw [RescueState.compS_eq,
        HComp.ncard_matchedVerts_of_isFivePath (HComp.isFivePath_fivePath p)] at h1
      have hd1 := st.anchorDeg_le_two (.fivePath p) p.v₁
      have hd2 := st.anchorDeg_le_two (.fivePath p) p.v₂
      have hd3 := st.anchorDeg_le_two (.fivePath p) p.v₃
      have hd4 := st.anchorDeg_le_two (.fivePath p) p.v₄
      have hd5 := st.anchorDeg_le_two (.fivePath p) p.v₅
      omega
    have hcenter : (prunedHCompVerts (.fivePath p) none).ncard ≤ 5 := by
      simp only [prunedHCompVerts, FivePathComp.verts_eq]
      refine (Set.ncard_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans ?_) 1
      exact Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1
    have hunion := ncard_prunedSats_union_le st (.fivePath p) 3 fun S hS => by
      obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hS
      have hbad := (st.sat_mem_bad S (.fivePath p) a w hsat).2
      have hwmem : ∀ w', ((st.satMap S).map fun t => t.2.2) = some w' → w' ∈ S.verts := by
        intro w' hw'
        rw [hsat] at hw'; simp only [Option.map_some, Option.some.injEq] at hw'
        exact hw' ▸ (st.edge_valid S (.fivePath p) a w hsat).2.1
      exact (ncard_prunedHCompVerts_bad S hbad _ hwmem).1
    have htot := Set.ncard_union_le (prunedHCompVerts (.fivePath p) none)
      (⋃ S ∈ st.satsOf (.fivePath p), prunedHCompVerts S ((st.satMap S).map fun t => t.2.2))
    rw [RescueState.prunedCompVerts]
    omega
  | edge e => exact (lemma08_card_le_10_of_edge st hKc).trans (by omega)
  | triangle v w u hnd hvw hvu hwu =>
    exact absurd (HComp.isTriangle_triangle v w u hnd hvw hvu hwu) (st.lemma07.1 _ hKc)
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    exact (lemma08_card_le_6_of_star st hKc).trans (by omega)

/-- Mapping a feasible packing through a graph automorphism preserves feasibility and order. -/
private theorem feasiblePacking_map_aut {H : SimpleGraph V} (σ : V ≃ V)
    (hσ : ∀ x y, H.Adj (σ x) (σ y) ↔ H.Adj x y)
    {ℱ : Set H.Subgraph} (hℱ : IsFeasiblePacking H ℱ) :
    ∃ ℱ' : Set H.Subgraph, IsFeasiblePacking H ℱ' ∧
      packingVertices ℱ' = σ '' packingVertices ℱ ∧ packingOrder ℱ' = packingOrder ℱ := by
  classical
  have hℱp := isFeasiblePacking_iff.mp hℱ
  have hex : ∀ P : ℱ, ∃ Q : H.Subgraph, IsGeKPath H 4 Q ∧ Q.verts = σ '' P.1.verts := by
    intro P
    obtain ⟨u, v, p, hp, hlen, hp_eq⟩ := isGeKPath_iff.mp (hℱp.1 P.1 P.2)
    let l : List V := p.support.map σ
    have hvp : IsVertexPath H l := by
      rw [isVertexPath_iff]
      refine ⟨hp.support_nodup.map σ.injective, ?_,
        fun h => Walk.support_ne_nil p (List.map_eq_nil_iff.mp h)⟩
      exact List.isChain_map_of_isChain (f := σ) (fun _ _ h => (hσ _ _).mpr h)
        (Walk.isChain_adj_support p)
    have hk : 4 ≤ l.length := by simpa [l, Walk.length_support] using hlen
    obtain ⟨Q, hQ, hQv, _⟩ := hvp.exists_geKPath hk
    refine ⟨Q, hQ, ?_⟩
    ext x
    simp only [hQv, Set.mem_ofPred_eq, l, List.mem_map, Set.mem_image, hp_eq,
      Walk.mem_verts_toSubgraph]
  choose f hf_path hf_verts using hex
  let ℱ' : Set H.Subgraph := Set.range f
  have hℱ' : IsFeasiblePacking H ℱ' := by
    rw [isFeasiblePacking_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨P, rfl⟩; exact hf_path P
    · rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ hne
      have hpne : P₁.1 ≠ P₂.1 := fun h => hne (congrArg f (Subtype.ext h))
      rw [hf_verts P₁, hf_verts P₂]
      exact Set.disjoint_image_of_injective σ.injective (hℱp.2 P₁.2 P₂.2 hpne)
  have hv : packingVertices ℱ' = σ '' packingVertices ℱ := by
    ext x
    simp only [mem_packingVertices_iff, ℱ', Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, hx⟩
      rw [hf_verts P] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, ⟨P.1, P.2, hy⟩, rfl⟩
    · rintro ⟨y, ⟨P, hP, hy⟩, rfl⟩
      exact ⟨f ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, by rw [hf_verts ⟨P, hP⟩]; exact ⟨y, hy, rfl⟩⟩
  refine ⟨ℱ', hℱ', hv, ?_⟩
  rw [packingOrder_eq_ncard, packingOrder_eq_ncard, hv,
    Set.ncard_image_of_injective _ σ.injective]

/-- If every vertex in `D` has unique neighbor `c` in `H`, then any feasible $4^+$-path packing of
`H` covers at most one vertex of `D`, and we can swap that vertex with any chosen `r ∈ D` via an
automorphism of `H`. -/
private theorem prune_pendant_star {H : SimpleGraph V} {D : Set V} {c r : V}
    (hr : r ∈ D) (hcD : c ∉ D) (hdeg1 : ∀ u ∈ D, ∀ y, H.Adj u y ↔ y = c)
    {ℱ : Set H.Subgraph} (hℱ : IsFeasiblePacking H ℱ) :
    ∃ ℱ' : Set H.Subgraph, IsFeasiblePacking H ℱ' ∧
      packingOrder ℱ' = packingOrder ℱ ∧
      packingVertices ℱ' ⊆ (packingVertices ℱ \ D) ∪ {r} := by
  classical
  have hℱp := isFeasiblePacking_iff.mp hℱ
  -- First show any vertex `u ∈ D` covered by a `4⁺`-path `P ∈ ℱ` forces `u` to be an endpoint of
  -- `P` and `c` to be its unique adjacent vertex in `P` (hence `c ∈ P.verts`).
  have hpend : ∀ P ∈ ℱ, ∀ u ∈ D, u ∈ P.verts →
      c ∈ P.verts ∧ ∀ u' ∈ D, u' ∈ P.verts → u' = u := by
    intro P hP u huD huP
    obtain ⟨a, b, p, hp, hlen, rfl⟩ := isGeKPath_iff.mp (hℱp.1 P hP)
    let l := p.support
    have hnd : l.Nodup := hp.support_nodup
    have hch : l.IsChain H.Adj := Walk.isChain_adj_support p
    have hl4 : 4 ≤ l.length := by rw [Walk.length_support]; exact hlen
    have hend : ∀ x ∈ D, x ∈ l →
        (x = l[0]'(by omega) ∧ l[1]'(by omega) = c) ∨
        (x = l[l.length - 1]'(by omega) ∧ l[l.length - 2]'(by omega) = c) := by
      intro x hxD hxl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxl
      by_cases hi0 : i = 0
      · subst hi0
        have hadj := List.isChain_iff_getElem.mp hch 0 (by omega)
        exact Or.inl ⟨rfl, (hdeg1 _ hxD _).mp hadj⟩
      · by_cases hil : i = l.length - 1
        · subst hil
          have hadj := List.isChain_iff_getElem.mp hch (l.length - 2) (by omega)
          have hadj' : H.Adj l[l.length - 2] l[l.length - 1] := by
            simpa [show l.length - 2 + 1 = l.length - 1 by omega] using hadj
          exact Or.inr ⟨rfl, (hdeg1 _ hxD _).mp hadj'.symm⟩
        · exfalso
          have hprev := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
          have hprev' : H.Adj l[i - 1] l[i] := by
            simpa [show i - 1 + 1 = i by omega] using hprev
          have hnext := List.isChain_iff_getElem.mp hch i (by omega)
          have hc1 : l[i - 1]'(by omega) = c := (hdeg1 _ hxD _).mp hprev'.symm
          have hc2 : l[i + 1]'(by omega) = c := (hdeg1 _ hxD _).mp hnext
          have heq := (List.Nodup.getElem_inj_iff hnd).mp (hc1.trans hc2.symm)
          omega
    have hu_l : u ∈ l := by simpa [l] using huP
    have hc_in : c ∈ p.toSubgraph.verts := by
      rcases hend u huD hu_l with ⟨_, h1⟩ | ⟨_, h2⟩
      · simp [l, ← h1]
      · simp [l, ← h2]
    refine ⟨hc_in, fun u' hu'D hu'P => ?_⟩
    have hu'_l : u' ∈ l := by simpa [l] using hu'P
    rcases hend u huD hu_l with ⟨hu0, h1⟩ | ⟨hul, h2⟩ <;>
      rcases hend u' hu'D hu'_l with ⟨hu'0, h1'⟩ | ⟨hu'l, h2'⟩
    · exact hu'0.trans hu0.symm
    · exfalso
      have heq := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2'.symm)
      omega
    · exfalso
      have heq := (List.Nodup.getElem_inj_iff hnd).mp (h1'.trans h2.symm)
      omega
    · exact hu'l.trans hul.symm
  -- Thus at most one vertex of `D` belongs to `packingVertices ℱ`.
  by_cases hex : ∃ u, u ∈ packingVertices ℱ ∧ u ∈ D
  · obtain ⟨u, huV, huD⟩ := hex
    have huniq : ∀ x ∈ packingVertices ℱ, x ∈ D → x = u := by
      intro x hxV hxD
      obtain ⟨P₁, hP₁, huP₁⟩ := mem_packingVertices_iff.mp huV
      obtain ⟨P₂, hP₂, hxP₂⟩ := mem_packingVertices_iff.mp hxV
      have hc₁ := (hpend P₁ hP₁ u huD huP₁).1
      have hc₂ := (hpend P₂ hP₂ x hxD hxP₂).1
      have hPeq : P₁ = P₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hℱp.2 hP₁ hP₂ hne) hc₁ hc₂
      subst hPeq
      exact (hpend P₁ hP₁ u huD huP₁).2 x hxD hxP₂
    let σ : V ≃ V := Equiv.swap u r
    have hσ_c : σ c = c := by
      have hcu : c ≠ u := fun h => hcD (h ▸ huD)
      have hcr : c ≠ r := fun h => hcD (h ▸ hr)
      exact Equiv.swap_apply_of_ne_of_ne hcu hcr
    have hσ_aut : ∀ x y, H.Adj (σ x) (σ y) ↔ H.Adj x y := by
      have hdir : ∀ x y, H.Adj x y → H.Adj (σ x) (σ y) := by
        intro x y hxy
        by_cases hx : x = u ∨ x = r
        · have hxD : x ∈ D := by rcases hx with rfl | rfl <;> assumption
          have hyc : y = c := (hdeg1 x hxD y).mp hxy
          rw [hyc, hσ_c]
          have hσxD : σ x ∈ D := by
            rcases hx with rfl | rfl
            · simpa [σ] using hr
            · simpa [σ] using huD
          exact (hdeg1 (σ x) hσxD c).mpr rfl
        · push Not at hx
          have hσx : σ x = x := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
          by_cases hy : y = u ∨ y = r
          · have hyD : y ∈ D := by rcases hy with rfl | rfl <;> assumption
            have hxc : x = c := (hdeg1 y hyD x).mp hxy.symm
            rw [hxc, hσ_c]
            have hσyD : σ y ∈ D := by
              rcases hy with rfl | rfl
              · simpa [σ] using hr
              · simpa [σ] using huD
            exact ((hdeg1 (σ y) hσyD c).mpr rfl).symm
          · push Not at hy
            rw [hσx, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
            exact hxy
      intro x y
      constructor
      · intro h
        have := hdir (σ x) (σ y) h
        simpa [σ] using this
      · exact hdir x y
    obtain ⟨ℱ', hℱ', hverts', hord'⟩ := feasiblePacking_map_aut σ hσ_aut hℱ
    refine ⟨ℱ', hℱ', hord', ?_⟩
    intro x hx
    rw [hverts'] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hyD : y ∈ D
    · have hyu : y = u := huniq y hy hyD
      subst hyu
      exact Or.inr (by simp [σ])
    · have hyu : y ≠ u := fun h => hyD (h ▸ huD)
      have hyr : y ≠ r := fun h => hyD (h ▸ hr)
      rw [Equiv.swap_apply_of_ne_of_ne hyu hyr]
      exact Or.inl ⟨hy, hyD⟩
  · push Not at hex
    refine ⟨ℱ, hℱ, rfl, fun x hx => Or.inl ⟨hx, hex x hx⟩⟩

/-- **Lemma 8 (exact kernelization, `main.tex:771`)**: Pruning `K` to `st.prunedCompVerts Kc`
preserves `opt(K)` exactly. -/
theorem lemma08_opt_eq [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) :
    opt ((st.compGraph Kc).induce (st.prunedCompVerts Kc)) = st.compOpt Kc := by
  classical
  apply le_antisymm
  · exact opt_induce_le (st.compGraph Kc) (st.prunedCompVerts Kc)
  · obtain ⟨ℱ₀, hℱ₀, hℱ₀ord⟩ := exists_opt_packing (st.compGraph Kc)
    have hℱ₀_sub : packingVertices ℱ₀ ⊆ st.compVerts Kc := by
      intro x hx
      obtain ⟨P, hP, hxP⟩ := mem_packingVertices_iff.mp hx
      exact st.geKPath_verts_subset_compVerts (by omega)
        ((isFeasiblePacking_iff.mp hℱ₀).1 P hP) hxP
    -- Collect the finite list of components of `H` inside `K`: `{Kc} ∪ satsOf Kc`.
    have hfinS : (st.satsOf Kc).Finite := st.finite_satsOf Kc
    let compsK : Finset (HComp G) := insert Kc hfinS.toFinset
    let wOf : HComp G → Option V := fun M =>
      if M = Kc then none else (st.satMap M).map fun t => t.2.2
    -- For every `M ∈ compsK`, we can prune `M`'s droppable satellites inside `packingVertices ℱ`
    -- without changing `packingOrder` and without modifying vertices outside `M.verts`.
    have hstep : ∀ M ∈ compsK, ∀ ℱ : Set (st.compGraph Kc).Subgraph,
        IsFeasiblePacking (st.compGraph Kc) ℱ →
        ∃ ℱ' : Set (st.compGraph Kc).Subgraph,
          IsFeasiblePacking (st.compGraph Kc) ℱ' ∧
          packingOrder ℱ' = packingOrder ℱ ∧
          packingVertices ℱ' ⊆ (packingVertices ℱ \ M.verts) ∪ prunedHCompVerts M (wOf M) := by
      intro M hM ℱ hℱ
      have hM_in : M = Kc ∨ M ∈ st.satsOf Kc := by
        simpa [compsK, hfinS.mem_toFinset] using hM
      cases hM_eq : M with
      | fivePath p =>
        refine ⟨ℱ, hℱ, rfl, fun x hx => ?_⟩
        by_cases hxM : x ∈ (HComp.fivePath p).verts
        · exact Or.inr (by rwa [HComp.verts_fivePath] at hxM)
        · exact Or.inl ⟨hx, hxM⟩
      | edge e =>
        refine ⟨ℱ, hℱ, rfl, fun x hx => ?_⟩
        by_cases hxM : x ∈ (HComp.edge e).verts
        · exact Or.inr (by rwa [HComp.verts_edge] at hxM)
        · exact Or.inl ⟨hx, hxM⟩
      | triangle v w u hnd hvw hvu hwu =>
        refine ⟨ℱ, hℱ, rfl, fun x hx => ?_⟩
        by_cases hxM : x ∈ (HComp.triangle v w u hnd hvw hvu hwu).verts
        · exact Or.inr (by rwa [HComp.verts_triangle] at hxM)
        · exact Or.inl ⟨hx, hxM⟩
      | star c mSat extraSats hne hcn hmn hcm hextra =>
        let Kst : HComp G := .star c mSat extraSats hne hcn hmn hcm hextra
        let w? := wOf Kst
        let D : Set V := starDroppable Kst w?
        let r : V := starKeepRep c mSat extraSats hne w?
        have hM_mem_res : Kst ∈ res.comps := by
          rcases hM_in with hMKc | hSm
          · have hEq : Kst = Kc := hM_eq.symm.trans hMKc
            rw [hEq]; exact (st.isCenter_iff.mp hKc).1
          · rw [hM_eq] at hSm
            obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hSm
            exact (st.sat_mem_bad Kst Kc a w hsat).1
        have hKst_sub : Kst.verts \ D ⊆ prunedHCompVerts Kst w? := by
          intro x ⟨hxV, hxD⟩
          rw [HComp.verts_star] at hxV
          dsimp only [D, starDroppable, prunedHCompVerts, w?, wOf] at hxD ⊢
          split_ifs at hxD ⊢ with hMKc
          · -- `Kst = Kc`, `w? = none`, `D = insert mSat extraSats`.
            rcases hxV with rfl | hx_sat
            · exact Or.inl rfl
            · exact absurd hx_sat hxD
          · cases hsat : st.satMap Kst with
            | none =>
              rw [hsat] at hxD
              rcases hxV with rfl | hx_sat
              · exact Or.inl rfl
              · exact absurd hx_sat hxD
            | some t =>
              rcases t with ⟨Kc', a, w⟩
              rw [hsat] at hxD
              simp only [Option.map_some, Kst] at hxD ⊢
              split_ifs at hxD ⊢ with hwc hwm
              · rcases hxV with rfl | hx_sat
                · exact Or.inl rfl
                · exact absurd hx_sat hxD
              · rcases hxV with rfl | hx_sat
                · exact Or.inl rfl
                · by_cases hxw : x = w
                  · exact Or.inr (Or.inl hxw)
                  · exact absurd ⟨hx_sat, hxw⟩ hxD
              · rcases hxV with rfl | hx_sat
                · exact Or.inl rfl
                · by_cases hxw : x = w
                  · exact Or.inr (Or.inl hxw)
                  · exact absurd ⟨hx_sat, hxw⟩ hxD
        have hr_in_D : r ∈ D := by
          dsimp only [r, D, starKeepRep, starDroppable, w?, wOf]
          split_ifs with hMKc
          · exact Set.mem_insert _ _
          · cases hsat : st.satMap Kst with
            | none => exact Set.mem_insert _ _
            | some t =>
              rcases t with ⟨Kc', a, w⟩
              simp only [Option.map_some, Kst]
              split_ifs with hwc hwm
              · exact Set.mem_insert _ _
              · exact ⟨Set.mem_insert_of_mem _ hne.some_mem,
                  fun h => hmn (hwm ▸ h.symm ▸ hne.some_mem)⟩
              · exact ⟨Set.mem_insert _ _, Ne.symm hwm⟩
        have hr_in_pruned : r ∈ prunedHCompVerts Kst w? := by
          dsimp only [r, prunedHCompVerts, starKeepRep, w?, wOf]
          split_ifs with hMKc
          · exact Or.inr rfl
          · cases hsat : st.satMap Kst with
            | none => exact Or.inr rfl
            | some t =>
              rcases t with ⟨Kc', a, w⟩
              simp only [Option.map_some, Kst]
              split_ifs <;> simp
        have hc_not_D : c ∉ D := by
          dsimp only [D, starDroppable, w?, wOf]
          split_ifs with hMKc
          · intro h; rcases h with h1 | h2
            · exact hcm.ne h1
            · exact hcn h2
          · cases hsat : st.satMap Kst with
            | none =>
              intro h; rcases h with h1 | h2
              · exact hcm.ne h1
              · exact hcn h2
            | some t =>
              rcases t with ⟨Kc', a, w⟩
              simp only [Option.map_some, Kst]
              split_ifs with hwc
              · intro h; rcases h with h1 | h2
                · exact hcm.ne h1
                · exact hcn h2
              · intro ⟨h, _⟩; rcases h with h1 | h2
                · exact hcm.ne h1
                · exact hcn h2
        have hD_sub_sats : ∀ u ∈ D, u = mSat ∨ u ∈ extraSats := by
          intro u hu
          dsimp only [D, starDroppable, w?, wOf] at hu
          split_ifs at hu with hMKc
          · exact hu
          · cases hsat : st.satMap Kst with
            | none => rw [hsat] at hu; exact hu
            | some t =>
              rcases t with ⟨Kc', a, w⟩
              rw [hsat] at hu
              simp only [Option.map_some, Kst] at hu
              split_ifs at hu with hwc
              · exact hu
              · exact hu.1
        have hD_deg1 : ∀ u ∈ D, ∀ y, (st.compGraph Kc).Adj u y ↔ y = c := by
          intro u huD y
          have hu_sat : u = mSat ∨ u ∈ extraSats := hD_sub_sats u huD
          have hu_in_Kst : u ∈ Kst.verts := by
            rw [HComp.verts_star]; exact Set.mem_insert_of_mem c hu_sat
          have hu_ne_c : u ≠ c := fun h => hc_not_D (h ▸ huD)
          constructor
          · intro hadj
            rcases hadj with h1 | ⟨S, hS, h2⟩ | ⟨S, a, w, hsat, h3⟩
            · -- Edge inside `Kc.toSubgraph`
              have hEq : Kst = Kc := by
                by_contra hne'
                exact Set.disjoint_left.mp
                  (res.disjoint_comps hM_mem_res (st.isCenter_iff.mp hKc).1 hne')
                  hu_in_Kst (Kc.verts_toSubgraph ▸ h1.fst_mem)
              rw [← hEq] at h1
              rcases (HComp.toSubgraph_star_adj_iff).mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hu_ne_c
              · rfl
            · -- Edge inside `S.toSubgraph` for `S ∈ st.satsOf Kc`
              obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hS
              have hEq : Kst = S := by
                by_contra hne'
                exact Set.disjoint_left.mp
                  (res.disjoint_comps hM_mem_res (st.sat_mem_bad S Kc a w hsat).1 hne')
                  hu_in_Kst (S.verts_toSubgraph ▸ h2.fst_mem)
              rw [← hEq] at h2
              rcases (HComp.toSubgraph_star_adj_iff).mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hu_ne_c
              · rfl
            · -- Rescue edge `{a, w}` of `S` attached to `Kc`
              exfalso
              rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · -- `u = a ∈ Kc.verts` and `Kc.IsAnchor u`
                have hEq : Kst = Kc := by
                  by_contra hne'
                  exact Set.disjoint_left.mp
                    (res.disjoint_comps hM_mem_res (st.isCenter_iff.mp hKc).1 hne')
                    hu_in_Kst (HComp.mem_verts_of_isAnchor (st.edge_valid S Kc u y hsat).1)
                have hanc : Kst.IsAnchor u := hEq.symm ▸ (st.edge_valid S Kc u y hsat).1
                exact hu_ne_c ((HComp.isAnchor_star_iff).mp hanc)
              · -- `u = w ∈ S.verts`
                have hEq : Kst = S := by
                  by_contra hne'
                  exact Set.disjoint_left.mp
                    (res.disjoint_comps hM_mem_res (st.sat_mem_bad S Kc y u hsat).1 hne')
                    hu_in_Kst (st.edge_valid S Kc y u hsat).2.1
                rw [← hEq] at hsat
                have hMKc : Kst ≠ Kc := (st.center_valid Kst Kc y u hsat).2.1
                dsimp only [D, starDroppable, w?, wOf] at huD
                simp only [hMKc, ↓reduceIte, hsat, Option.map_some, Kst] at huD
                split_ifs at huD with huc
                · exact hu_ne_c huc
                · exact huD.2 rfl
          · intro hy
            rw [hy]
            have hadj_Kst : Kst.toSubgraph.Adj u c :=
              (HComp.toSubgraph_star_adj_iff).mpr (Or.inr ⟨rfl, hu_sat⟩)
            rcases hM_in with hMKc | hMsat
            · have hEq : Kst = Kc := hM_eq.symm.trans hMKc
              exact Or.inl (hEq ▸ hadj_Kst)
            · rw [hM_eq] at hMsat
              exact Or.inr (Or.inl ⟨Kst, hMsat, hadj_Kst⟩)
        obtain ⟨ℱ', hℱ', hord', hsub'⟩ := prune_pendant_star hr_in_D hc_not_D hD_deg1 hℱ
        refine ⟨ℱ', hℱ', hord', fun x hx => ?_⟩
        rcases hsub' hx with ⟨hxF, hxnotD⟩ | hxr
        · by_cases hxKst : x ∈ Kst.verts
          · exact Or.inr (hKst_sub ⟨hxKst, hxnotD⟩)
          · exact Or.inl ⟨hxF, hxKst⟩
        · exact Or.inr (hxr ▸ hr_in_pruned)
    -- Apply `hstep` across all `M ∈ compsK` by induction on any subset `t ⊆ compsK`.
    have hind : ∀ t : Finset (HComp G), t ⊆ compsK →
        ∃ ℱ : Set (st.compGraph Kc).Subgraph,
          IsFeasiblePacking (st.compGraph Kc) ℱ ∧
          packingOrder ℱ = packingOrder ℱ₀ ∧
          packingVertices ℱ ⊆
            (st.compVerts Kc \ ⋃ M ∈ t, M.verts) ∪
              ⋃ M ∈ t, prunedHCompVerts M (wOf M) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨ℱ₀, hℱ₀, rfl, fun x hx => Or.inl ⟨hℱ₀_sub hx, by simp⟩⟩
      | @insert M s hMs ih =>
        intro ht
        have hM_in : M ∈ compsK := ht (Finset.mem_insert_self M s)
        have hs_sub : s ⊆ compsK := fun x hx => ht (Finset.mem_insert_of_mem hx)
        obtain ⟨ℱ, hℱ, hord, hverts⟩ := ih hs_sub
        obtain ⟨ℱ', hℱ', hord', hverts'⟩ := hstep M hM_in ℱ hℱ
        refine ⟨ℱ', hℱ', hord'.trans hord, fun x hx => ?_⟩
        rcases hverts' hx with ⟨hxF, hxnotM⟩ | hxPrM
        · rcases hverts hxF with ⟨hxK, hxnotS⟩ | hxPrS
          · refine Or.inl ⟨hxK, ?_⟩
            simp only [Finset.set_biUnion_insert, Set.mem_union, not_or]
            exact ⟨hxnotM, hxnotS⟩
          · exact Or.inr (by rw [Finset.set_biUnion_insert]; exact Or.inr hxPrS)
        · exact Or.inr (by rw [Finset.set_biUnion_insert]; exact Or.inl hxPrM)
    obtain ⟨ℱ, hℱ, hord, hverts⟩ := hind compsK (Finset.Subset.refl _)
    have hcover : st.compVerts Kc ⊆ ⋃ M ∈ compsK, M.verts := by
      intro x hx
      rcases (st.mem_compVerts_iff).mp hx with hxK | ⟨S, hS, hxS⟩
      · exact Set.mem_biUnion (Finset.mem_insert_self Kc _) hxK
      · exact Set.mem_biUnion (Finset.mem_insert_of_mem (hfinS.mem_toFinset.mpr hS)) hxS
    have hpruned_eq : (⋃ M ∈ compsK, prunedHCompVerts M (wOf M)) = st.prunedCompVerts Kc := by
      ext x
      simp only [compsK, Finset.set_biUnion_insert, RescueState.prunedCompVerts, Set.mem_union,
        Set.mem_iUnion, hfinS.mem_toFinset, exists_prop]
      constructor
      · rintro (h1 | ⟨S, hS, h2⟩)
        · exact Or.inl (by simpa [wOf] using h1)
        · have hSKc : S ≠ Kc := by
            obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hS
            exact (st.center_valid S Kc a w hsat).2.1
          exact Or.inr ⟨S, hS, by simpa [wOf, hSKc] using h2⟩
      · rintro (h1 | ⟨S, hS, h2⟩)
        · exact Or.inl (by simpa [wOf] using h1)
        · have hSKc : S ≠ Kc := by
            obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hS
            exact (st.center_valid S Kc a w hsat).2.1
          exact Or.inr ⟨S, hS, by simpa [wOf, hSKc] using h2⟩
    have hsub_pruned : packingVertices ℱ ⊆ st.prunedCompVerts Kc := by
      intro x hx
      rcases hverts hx with ⟨hxK, hnotU⟩ | hxP
      · exact absurd (hcover hxK) hnotU
      · exact hpruned_eq ▸ hxP
    -- Restrict `ℱ` to `(st.compGraph Kc).induce (st.prunedCompVerts Kc)`.
    have hℱp := isFeasiblePacking_iff.mp hℱ
    have hex : ∀ P : ℱ, ∃ Q : ((st.compGraph Kc).induce (st.prunedCompVerts Kc)).Subgraph,
        IsGeKPath ((st.compGraph Kc).induce (st.prunedCompVerts Kc)) 4 Q ∧
        Subtype.val '' Q.verts = P.1.verts := fun P =>
      (hℱp.1 P.1 P.2).restrict_induce fun y hy =>
        hsub_pruned (mem_packingVertices_iff.mpr ⟨P.1, P.2, hy⟩)
    choose f hf_path hf_verts using hex
    let 𝒢 : Set ((st.compGraph Kc).induce (st.prunedCompVerts Kc)).Subgraph := Set.range f
    have h𝒢 : IsFeasiblePacking ((st.compGraph Kc).induce (st.prunedCompVerts Kc)) 𝒢 := by
      rw [isFeasiblePacking_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨P, rfl⟩; exact hf_path P
      · rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ hne
        have hpne : P₁.1 ≠ P₂.1 := fun h => hne (congrArg f (Subtype.ext h))
        rw [Set.disjoint_left]
        intro y hy₁ hy₂
        have h1 : y.1 ∈ P₁.1.verts := hf_verts P₁ ▸ ⟨y, hy₁, rfl⟩
        have h2 : y.1 ∈ P₂.1.verts := hf_verts P₂ ▸ ⟨y, hy₂, rfl⟩
        exact Set.disjoint_left.mp (hℱp.2 P₁.2 P₂.2 hpne) h1 h2
    have hval : Subtype.val '' packingVertices 𝒢 = packingVertices ℱ := by
      ext x
      simp only [Set.mem_image, mem_packingVertices_iff, 𝒢, Set.mem_range]
      constructor
      · rintro ⟨y, ⟨_, ⟨P, rfl⟩, hy⟩, rfl⟩
        exact ⟨P.1, P.2, hf_verts P ▸ ⟨y, hy, rfl⟩⟩
      · rintro ⟨P, hP, hx⟩
        obtain ⟨y, hy, rfl⟩ := (hf_verts ⟨P, hP⟩).symm ▸ hx
        exact ⟨y, ⟨f ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, hy⟩, rfl⟩
    have hord_eq : packingOrder 𝒢 = st.compOpt Kc := by
      rw [RescueState.compOpt, ← hℱ₀ord, ← hord, packingOrder_eq_ncard, packingOrder_eq_ncard,
        ← hval, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hord_eq ▸ h𝒢.packingOrder_le_opt

end Lemma08

end Papers.arxiv_2304_12779
