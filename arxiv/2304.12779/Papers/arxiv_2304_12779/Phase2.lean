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

public import Papers.arxiv_2304_12779.Phase2Factor

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Phase 2, Part B: Lemmas 5–7, Contracted Graph $(H + C)_m$, and `RescueState`

This module formalizes Notations 4–5, **Lemma 5 (`lemma05`, `main.tex:574`)**, **Definitions 5–7
(`def05`–`def07`, `main.tex:630, 669, 745`)**, **Lemma 6 (`lemma06`, `main.tex:638`)**, and
**Lemma 7 (`lemma07`, `main.tex:682`)** of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`), and introduces
the persistent `RescueState` representation maintained across Phase 2 and Phase 3 (Operations 1–3).

## Main definitions

- `matchedVertsMC`: the vertex set `V(M_C)` of edges of `M` in $5$-paths of `H` or in bad
  components saturated by `C` (Notation 4).
- `HCompIdx`, `contractedGraph`: the component-contracted graph `(H + C)_m` (Notation 5), together
  with `IsCompositeComp` and `IsIsolatedComp` (Definition 5).
- `RescueState`: explicit assignment `satMap` of satellite elements to `(center, anchor, vertex)`
  triples satisfying Lemmas 6–7, Definition 7 (`0`-, `1`-, `2`-anchors), and `maxPCCWeight`.

## Main results

- `lemma05_nat`, `lemma05`: **Lemma 5** (`|V(M_C)| ≥ (4 / 5) * opt(G)`).
- `minimalMaxPCC_edge_leaf`, `lemma06_no_two_deg_ge_two_adj`, `lemma06_comp_structure`:
  **Lemma 6** (every component of `(H + C)_m` is an isolated node, edge, or star with bad
  satellites).
- `RescueState.exists_of_minimalMaxPCC`, `RescueState.exists`: builds a `RescueState` from any
  minimal maximum-weight path-cycle cover (including **Lemma 7**).
- `RescueState.not_adj_sat_isolatedBad`: no vertex of a satellite element is adjacent in `G` to any
  isolated bad component (by maximality of `pccWeight`).
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Lemma05

variable {V : Type*}

/-- Every simple path subgraph has maximum degree at most `2`, and its start vertex has degree at
most `1`. -/
private theorem walk_isPath_deg_le {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath →
      (∀ x : V, {y : V | p.toSubgraph.Adj x y}.ncard ≤ 2) ∧
      {y : V | p.toSubgraph.Adj u y}.ncard ≤ 1 := by
  intro u v p
  induction p with
  | @nil a =>
    intro _
    refine ⟨fun x => ?_, ?_⟩
    · have h : {y : V | (Walk.nil : G.Walk a a).toSubgraph.Adj x y} = ∅ := by
        ext y; simp
      rw [h, Set.ncard_empty]
      omega
    · have h : {y : V | (Walk.nil : G.Walk a a).toSubgraph.Adj a y} = ∅ := by
        ext y; simp
      rw [h, Set.ncard_empty]
      omega
  | @cons a b c hadj p' ih =>
    intro hp
    have hp' : p'.IsPath := hp.of_cons
    have ha_not_supp : a ∉ p'.support := (List.nodup_cons.mp hp.support_nodup).1
    obtain ⟨ih_all, ih_start⟩ := ih hp'
    have ha_notMem : a ∉ p'.toSubgraph.verts := by
      simpa [Walk.mem_verts_toSubgraph] using ha_not_supp
    have h_a : {y : V | (Walk.cons hadj p').toSubgraph.Adj a y} ⊆ {b} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, Walk.toSubgraph, Subgraph.sup_adj] at hy
      rcases hy with h1 | h2
      · rw [subgraphOfAdj_adj, Sym2.eq_iff] at h1
        rcases h1 with ⟨_, rfl⟩ | ⟨_, hba⟩
        · rfl
        · exact absurd hba.symm hadj.ne
      · exact absurd h2.fst_mem ha_notMem
    have h_a_card : {y : V | (Walk.cons hadj p').toSubgraph.Adj a y}.ncard ≤ 1 :=
      (Set.ncard_le_ncard h_a (Set.finite_singleton b)).trans_eq (Set.ncard_singleton b)
    refine ⟨fun x => ?_, h_a_card⟩
    by_cases hxa : x = a
    · subst hxa; omega
    · by_cases hxb : x = b
      · subst hxb
        have h_b : {y : V | (Walk.cons hadj p').toSubgraph.Adj x y} ⊆
            insert a {y : V | p'.toSubgraph.Adj x y} := by
          intro y hy
          simp only [Set.mem_ofPred_eq, Walk.toSubgraph, Subgraph.sup_adj] at hy
          rcases hy with h1 | h2
          · rw [subgraphOfAdj_adj, Sym2.eq_iff] at h1
            rcases h1 with ⟨hax, _⟩ | ⟨rfl, _⟩
            · exact absurd hax hadj.ne
            · exact Or.inl rfl
          · exact Or.inr h2
        have hfin : {y : V | p'.toSubgraph.Adj x y}.Finite :=
          (finite_verts_toSubgraph p').subset fun _ hy => hy.snd_mem
        have hle := Set.ncard_le_ncard h_b (hfin.insert a)
        have hins := Set.ncard_insert_le a {y : V | p'.toSubgraph.Adj x y}
        omega
      · have h_x : {y : V | (Walk.cons hadj p').toSubgraph.Adj x y} =
            {y : V | p'.toSubgraph.Adj x y} := by
          ext y
          simp only [Set.mem_ofPred_eq, Walk.toSubgraph, Subgraph.sup_adj, subgraphOfAdj_adj,
            Sym2.eq_iff]
          constructor
          · rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | h3)
            · exact absurd h1.symm hxa
            · exact absurd h2.symm hxb
            · exact h3
          · exact Or.inr
        rw [h_x]
        exact ih_all x

/-- If a path subgraph meets `S` and is not contained in `S`, it has an edge crossing from `S` to
`Sᶜ`. -/
private theorem walk_exists_crossing_edge {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v),
      (∃ x ∈ p.toSubgraph.verts, x ∈ S) → ¬(p.toSubgraph.verts ⊆ S) →
      ∃ x y : V, p.toSubgraph.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  intro u v p
  induction p with
  | @nil a =>
    intro ⟨x, hx, hxS⟩ hnsub
    have hxa : x = a := by simpa using hx
    subst hxa
    refine absurd (fun y hy => ?_) hnsub
    have hya : y = x := by simpa using hy
    rwa [hya]
  | @cons a b c hadj p' ih =>
    intro hex hnsub
    have hab : (Walk.cons hadj p').toSubgraph.Adj a b := by
      simp only [Walk.toSubgraph, Subgraph.sup_adj]
      exact Or.inl (by simp [subgraphOfAdj_adj])
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have hnsub' : ¬(p'.toSubgraph.verts ⊆ S) := by
          intro hsub
          apply hnsub
          intro x hx
          simp only [Walk.toSubgraph, Subgraph.verts_sup, Set.mem_union] at hx
          rcases hx with h1 | h2
          · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            rcases h1 with rfl | rfl <;> assumption
          · exact hsub h2
        obtain ⟨x, y, hxy, hxS, hyS⟩ := ih ⟨b, by simp, hb⟩ hnsub'
        exact ⟨x, y, by simp only [Walk.toSubgraph, Subgraph.sup_adj]; exact Or.inr hxy, hxS, hyS⟩
      · exact ⟨a, b, hab, ha, hb⟩
    · by_cases hb : b ∈ S
      · exact ⟨b, a, hab.symm, hb, ha⟩
      · have hex' : ∃ x ∈ p'.toSubgraph.verts, x ∈ S := by
          obtain ⟨x, hx, hxS⟩ := hex
          simp only [Walk.toSubgraph, Subgraph.verts_sup, Set.mem_union] at hx
          rcases hx with h1 | h2
          · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            rcases h1 with rfl | rfl
            · exact absurd hxS ha
            · exact absurd hxS hb
          · exact ⟨x, h2, hxS⟩
        have hnsub' : ¬(p'.toSubgraph.verts ⊆ S) := fun hsub => hb (hsub (by simp))
        obtain ⟨x, y, hxy, hxS, hyS⟩ := ih hex' hnsub'
        exact ⟨x, y, by simp only [Walk.toSubgraph, Subgraph.sup_adj]; exact Or.inr hxy, hxS, hyS⟩

/-- **Notation 4 (`nota04`, `main.tex:566`)**: The vertex set `V(M_C)` of edges in `M` belonging to
$5$-paths of `H` or to bad components of `H` saturated by `C`. -/
def matchedVertsMC {G : SimpleGraph V} (res : Phase1Result G) (C : SimpleGraph V) : Set V :=
  ⋃ K ∈ {K : HComp G | K ∈ res.comps ∧ (K.isFivePath ∨ Saturates C K)}, K.matchedVerts

/-- Membership characterization of `matchedVertsMC`. -/
theorem mem_matchedVertsMC_iff {G : SimpleGraph V} {res : Phase1Result G} {C : SimpleGraph V}
    {x : V} :
    x ∈ matchedVertsMC res C ↔
      ∃ K ∈ res.comps, (K.isFivePath ∨ Saturates C K) ∧ x ∈ K.matchedVerts := by
  simp [matchedVertsMC, and_assoc]

/-- `V(M)` partitions into `V(M_C)` and the matched vertices of unsaturated bad components, giving
`|V(M)| = |V(M_C)| + 2 * ℓ`. -/
theorem ncard_matching_eq_matchedVertsMC_add [Finite V] {G : SimpleGraph V} (res : Phase1Result G)
    (C : SimpleGraph V) :
    res.matching.verts.ncard =
      (matchedVertsMC res C).ncard +
        2 * {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ ¬Saturates C K}.ncard := by
  classical
  let U : Set V := ⋃ K ∈ {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ ¬Saturates C K}, K.matchedVerts
  have hpart : res.matching.verts = matchedVertsMC res C ∪ U := by
    ext x
    simp only [res.verts_matching, matchedVertsMC, U, Set.mem_union, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨K, hK, hx⟩
      by_cases h5 : K.isFivePath
      · exact Or.inl ⟨K, ⟨hK, Or.inl h5⟩, hx⟩
      · by_cases hsat : Saturates C K
        · exact Or.inl ⟨K, ⟨hK, Or.inr hsat⟩, hx⟩
        · exact Or.inr ⟨K, ⟨hK, HComp.isBad_iff.mpr h5, hsat⟩, hx⟩
    · rintro (⟨K, ⟨hK, _⟩, hx⟩ | ⟨K, ⟨hK, _, _⟩, hx⟩)
      · exact ⟨K, hK, hx⟩
      · exact ⟨K, hK, hx⟩
  have hdisj : Disjoint (matchedVertsMC res C) U := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [matchedVertsMC, U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx1 hx2
    obtain ⟨K₁, ⟨h1, h5orSat⟩, hxK₁⟩ := hx1
    obtain ⟨K₂, ⟨h2, hbad₂, hnsat₂⟩, hxK₂⟩ := hx2
    have hsub₁ : x ∈ K₁.verts := by
      rw [← K₁.verts_toSubgraph]; exact K₁.matchingSubgraph_le.1 (K₁.verts_matchingSubgraph ▸ hxK₁)
    have hsub₂ : x ∈ K₂.verts := by
      rw [← K₂.verts_toSubgraph]; exact K₂.matchingSubgraph_le.1 (K₂.verts_matchingSubgraph ▸ hxK₂)
    by_cases heq : K₁ = K₂
    · subst heq
      rcases h5orSat with h5 | hsat
      · exact HComp.isBad_iff.mp hbad₂ h5
      · exact hnsat₂ hsat
    · exact Set.disjoint_left.mp (res.disjoint_comps h1 h2 heq) hsub₁ hsub₂
  have hfinB : {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ ¬Saturates C K}.Finite :=
    (List.finite_toSet res.comps).subset fun _ h => h.1
  let sB : Finset (HComp G) := hfinB.toFinset
  have hU_eq : U = ⋃ K ∈ sB, K.matchedVerts := by
    ext x; simp [U, sB]
  have hpw : (sB : Set (HComp G)).Pairwise fun K₁ K₂ =>
      Disjoint K₁.matchedVerts K₂.matchedVerts := by
    intro K₁ h1 K₂ h2 hne
    have h1' : K₁ ∈ res.comps := (hfinB.mem_toFinset.mp h1).1
    have h2' : K₂ ∈ res.comps := (hfinB.mem_toFinset.mp h2).1
    have hs₁ : K₁.matchedVerts ⊆ K₁.verts := by
      rw [← K₁.verts_matchingSubgraph, ← K₁.verts_toSubgraph]; exact K₁.matchingSubgraph_le.1
    have hs₂ : K₂.matchedVerts ⊆ K₂.verts := by
      rw [← K₂.verts_matchingSubgraph, ← K₂.verts_toSubgraph]; exact K₂.matchingSubgraph_le.1
    exact (res.disjoint_comps h1' h2' hne).mono hs₁ hs₂
  have hU_card : U.ncard = 2 * {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ ¬Saturates C K}.ncard := by
    rw [hU_eq, ncard_biUnion_finset_of_pairwiseDisjoint sB HComp.matchedVerts hpw]
    have hsum : ∑ K ∈ sB, K.matchedVerts.ncard = ∑ _K ∈ sB, 2 :=
      Finset.sum_congr rfl fun K hK => K.ncard_matchedVerts_of_isBad (hfinB.mem_toFinset.mp hK).2.1
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard : sB.card = {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ ¬Saturates C K}.ncard := by
      rw [← Set.ncard_coe_finset]
      simp [sB]
    rw [hcard]
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hU_card]

/-- **Lemma 5 (`lemma05`, `main.tex:574`, integer form)**: For any maximum-weight path-cycle cover
`C` of `G₁`, `4 * opt(G) ≤ 5 * |V(M_C)|`. -/
theorem lemma05_nat [Finite V] {G : SimpleGraph V} (res : Phase1Result G)
    {C : SimpleGraph V} (hC : IsMaxWeightPCC res C) :
    4 * opt G ≤ 5 * (matchedVertsMC res C).ncard := by
  classical
  have hCp := isMaxWeightPCC_iff.mp hC
  obtain ⟨ℱ, hℱ, hℱord⟩ := exists_opt_packing G
  have hℱp := isFeasiblePacking_iff.mp hℱ
  -- Restrict `E(ℱ)` to `G₁` to form a path-cycle cover `C_opt` of `G₁`.
  let Copt : SimpleGraph V :=
    { Adj := fun u v => res.step21Graph.Adj u v ∧ ∃ P ∈ ℱ, P.Adj u v
      symm := ⟨fun _ _ ⟨h1, P, hP, h2⟩ => ⟨h1.symm, P, hP, h2.symm⟩⟩
      loopless := ⟨fun v ⟨h1, _⟩ => res.step21Graph.loopless.irrefl v h1⟩ }
  have hCopt_pcc : IsPathCycleCover res.step21Graph Copt := by
    rw [isPathCycleCover_iff]
    refine ⟨fun _ _ h => h.1, fun v => ?_⟩
    by_cases hv : ∃ P ∈ ℱ, v ∈ P.verts
    · obtain ⟨P, hP, hvP⟩ := hv
      obtain ⟨a, b, p, hp, _, rfl⟩ := isGeKPath_iff.mp (hℱp.1 P hP)
      have hsub : Copt.neighborSet v ⊆ {w : V | p.toSubgraph.Adj v w} := by
        intro w ⟨_, Q, hQ, hQvw⟩
        by_cases hQP : Q = p.toSubgraph
        · rwa [← hQP]
        · exact absurd hQvw.fst_mem (Set.disjoint_left.mp (hℱp.2 hP hQ (Ne.symm hQP)) hvP)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((walk_isPath_deg_le p hp).1 v)
    · have hempty : Copt.neighborSet v = ∅ := by
        ext w
        simp only [mem_neighborSet, Copt, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, P, hP, hPvw⟩
        exact hv ⟨P, hP, hPvw.fst_mem⟩
      rw [hempty, Set.ncard_empty]
      omega
  -- Compare unsaturated bad components of `C` (`ℓ`) and `Copt` (`h`).
  let B_all : Set (HComp G) := {K : HComp G | K ∈ res.comps ∧ K.isBad}
  let B_satC : Set (HComp G) := {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C K}
  let B_unsatC : Set (HComp G) := {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ ¬Saturates C K}
  let B_satO : Set (HComp G) := {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates Copt K}
  let B_unsatO : Set (HComp G) := {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ ¬Saturates Copt K}
  have hfinAll : B_all.Finite := (List.finite_toSet res.comps).subset fun _ h => h.1
  have hsplitC : B_all.ncard = B_satC.ncard + B_unsatC.ncard := by
    have hu : B_all = B_satC ∪ B_unsatC := by
      ext K; simp only [B_all, B_satC, B_unsatC, Set.mem_union, Set.mem_ofPred_eq]; tauto
    have hd : Disjoint B_satC B_unsatC := Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2.2
    rw [hu, Set.ncard_union_eq hd (hfinAll.subset fun _ h => ⟨h.1, h.2.1⟩)
      (hfinAll.subset fun _ h => ⟨h.1, h.2.1⟩)]
  have hsplitO : B_all.ncard = B_satO.ncard + B_unsatO.ncard := by
    have hu : B_all = B_satO ∪ B_unsatO := by
      ext K; simp only [B_all, B_satO, B_unsatO, Set.mem_union, Set.mem_ofPred_eq]; tauto
    have hd : Disjoint B_satO B_unsatO := Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2.2
    rw [hu, Set.ncard_union_eq hd (hfinAll.subset fun _ h => ⟨h.1, h.2.1⟩)
      (hfinAll.subset fun _ h => ⟨h.1, h.2.1⟩)]
  have hwt_le : B_satO.ncard ≤ B_satC.ncard := by
    have h1 : pccWeight res Copt ≤ pccWeight res C := by
      rw [hCp.2]; exact pccWeight_le_maxPCCWeight res hCopt_pcc
    rwa [pccWeight_eq, pccWeight_eq] at h1
  have hℓ_le_h : B_unsatC.ncard ≤ B_unsatO.ncard := by omega
  -- Every `B ∈ B_unsatO` is completely disjoint from `packingVertices ℱ`.
  let U_h : Set V := ⋃ B ∈ B_unsatO, B.verts
  have hℱ_disj : packingVertices ℱ ⊆ U_hᶜ := by
    intro x hx
    simp only [mem_packingVertices_iff] at hx
    obtain ⟨P, hP, hxP⟩ := hx
    intro hxU
    simp only [U_h, Set.mem_iUnion, exists_prop] at hxU
    obtain ⟨B, ⟨hBmem, hBbad, hBnsat⟩, hxB⟩ := hxU
    obtain ⟨a, b, p, hp, hlen, rfl⟩ := isGeKPath_iff.mp (hℱp.1 P hP)
    -- `p` cannot stay inside `B.verts` because `B` has no `4⁺`-path in `G[V(B)]`.
    have hnsub : ¬(p.toSubgraph.verts ⊆ B.verts) := by
      intro hsub
      have hge4 : IsGeKPath G 4 p.toSubgraph := isGeKPath_iff.mpr ⟨a, b, p, hp, hlen, rfl⟩
      obtain ⟨Q, hQ, _⟩ := hge4.restrict_induce hsub
      exact res.bad_no_geFourPath hBmem hBbad Q hQ
    obtain ⟨u, w, huw, huB, hwB⟩ := walk_exists_crossing_edge p ⟨x, hxP, hxB⟩ hnsub
    have hGuw : G.Adj u w := p.toSubgraph.adj_sub huw
    -- `w` must lie in `res.verts`; otherwise Lemma 3(4) forces `u` to be in a 5-path.
    have hw_in : w ∈ res.verts := by
      by_contra hw_out
      have hw_out' : w ∉ ⋃ K ∈ res.comps, K.verts := by
        simpa [res.mem_verts_iff] using hw_out
      obtain ⟨K', hK'mem, hK'inm⟩ := res.adj_outside w hw_out' u hGuw.symm
      have ⟨hK'5, huK'⟩ := HComp.isFivePath_of_isInternalNonMiddle hK'inm
      have hne : B ≠ K' := fun h => HComp.isBad_iff.mp hBbad (h ▸ hK'5)
      exact Set.disjoint_left.mp (res.disjoint_comps hBmem hK'mem hne) huB huK'
    obtain ⟨K₂, hK₂mem, hwK₂⟩ := (res.mem_verts_iff w).mp hw_in
    have hBK₂ : B ≠ K₂ := fun h => hwB (h ▸ hwK₂)
    have hG1 : res.step21Graph.Adj u w :=
      (res.step21Graph_adj_iff u w).mpr
        ⟨hGuw, B, hBmem, K₂, hK₂mem, hBK₂, huB, hwK₂, Or.inl hBbad⟩
    exact hBnsat (saturates_iff.mpr ⟨u, huB, w, hG1, p.toSubgraph, hP, huw⟩)
  -- Restrict `ℱ` to `G_o = G.induce U_hᶜ` to get `opt G ≤ opt (G.induce U_hᶜ)`.
  have hopt_le : opt G ≤ opt (G.induce U_hᶜ) := by
    have hex : ∀ P : ℱ, ∃ Q : (G.induce U_hᶜ).Subgraph,
        IsGeKPath (G.induce U_hᶜ) 4 Q ∧ Subtype.val '' Q.verts = P.1.verts := fun P =>
      (hℱp.1 P.1 P.2).restrict_induce fun y hy =>
        hℱ_disj (mem_packingVertices_iff.mpr ⟨P.1, P.2, hy⟩)
    choose f hf_path hf_verts using hex
    let 𝒢 : Set (G.induce U_hᶜ).Subgraph := Set.range f
    have h𝒢 : IsFeasiblePacking (G.induce U_hᶜ) 𝒢 := by
      rw [isFeasiblePacking_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨P, rfl⟩; exact hf_path P
      · rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ hne
        have hpne : P₁.1 ≠ P₂.1 := fun h => hne (congrArg f (Subtype.ext h))
        rw [Set.disjoint_left]
        intro y hy₁ hy₂
        have hy₁' : y.1 ∈ P₁.1.verts := hf_verts P₁ ▸ ⟨y, hy₁, rfl⟩
        have hy₂' : y.1 ∈ P₂.1.verts := hf_verts P₂ ▸ ⟨y, hy₂, rfl⟩
        exact Set.disjoint_left.mp (hℱp.2 P₁.2 P₂.2 hpne) hy₁' hy₂'
    have hval_img : Subtype.val '' packingVertices 𝒢 = packingVertices ℱ := by
      ext x
      simp only [Set.mem_image, mem_packingVertices_iff, 𝒢, Set.mem_range]
      constructor
      · rintro ⟨y, ⟨_, ⟨P, rfl⟩, hy⟩, rfl⟩
        exact ⟨P.1, P.2, hf_verts P ▸ ⟨y, hy, rfl⟩⟩
      · rintro ⟨P, hP, hxP⟩
        have hx' : x ∈ Subtype.val '' (f ⟨P, hP⟩).verts := (hf_verts ⟨P, hP⟩).symm ▸ hxP
        obtain ⟨y, hy, rfl⟩ := hx'
        exact ⟨y, ⟨f ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, hy⟩, rfl⟩
    have hord_eq : packingOrder 𝒢 = opt G := by
      rw [← hℱord, packingOrder_eq_ncard, packingOrder_eq_ncard, ← hval_img,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hord_eq ▸ h𝒢.packingOrder_le_opt
  -- Apply Lemma 1 to a maximum matching `M_o` of `G.induce U_hᶜ`.
  obtain ⟨Mo, hMo_max⟩ := exists_isMaximumMatching (G.induce U_hᶜ)
  have hlem1 : 4 * opt (G.induce U_hᶜ) ≤ 5 * Mo.verts.ncard := lemma01_nat hMo_max
  -- Lift `Mo` to a matching `Mo_G` of `G` inside `U_hᶜ`.
  let Mo_G : G.Subgraph :=
    { verts := Subtype.val '' Mo.verts
      Adj := fun x y => ∃ (hx : x ∈ U_hᶜ) (hy : y ∈ U_hᶜ), Mo.Adj ⟨x, hx⟩ ⟨y, hy⟩
      adj_sub := fun ⟨hx, hy, h⟩ => Mo.adj_sub h
      edge_vert := fun ⟨hx, _, h⟩ => ⟨⟨_, hx⟩, h.fst_mem, rfl⟩
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩ }
  have hMo_G_match : Mo_G.IsMatching := by
    rintro x ⟨⟨x', hx'⟩, hxMo, rfl⟩
    obtain ⟨⟨y, hy⟩, hxy, huniq⟩ := hMo_max.1 hxMo
    refine ⟨y, ⟨hx', hy, hxy⟩, fun w ⟨_, hw, hxw⟩ => ?_⟩
    exact congrArg Subtype.val (huniq ⟨w, hw⟩ hxw)
  have hMo_G_card : Mo_G.verts.ncard = Mo.verts.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  -- Combine `Mo_G` with `⨆ B ∈ B_unsatO, B.matchingSubgraph`.
  have hfinBO : B_unsatO.Finite := hfinAll.subset fun _ h => ⟨h.1, h.2.1⟩
  let sBO : Finset (HComp G) := hfinBO.toFinset
  let M_bad : G.Subgraph := (sBO.toList.map HComp.matchingSubgraph).foldr (· ⊔ ·) ⊥
  have hM_bad_verts : M_bad.verts = ⋃ B ∈ sBO, B.matchedVerts := by
    ext x
    simp only [M_bad, verts_foldr_sup, Set.mem_iUnion, List.mem_map, Finset.mem_toList,
      exists_prop]
    constructor
    · rintro ⟨S, ⟨B, hB, rfl⟩, hx⟩
      exact ⟨B, hB, B.verts_matchingSubgraph ▸ hx⟩
    · rintro ⟨B, hB, hx⟩
      exact ⟨B.matchingSubgraph, ⟨B, hB, rfl⟩, B.verts_matchingSubgraph.symm ▸ hx⟩
  have hM_bad_match : M_bad.IsMatching := by
    have hpw : sBO.toList.Pairwise fun B₁ B₂ =>
        Disjoint B₁.matchingSubgraph.verts B₂.matchingSubgraph.verts := by
      have hnd := sBO.nodup_toList
      rw [List.nodup_iff_pairwise_ne] at hnd
      refine (List.pairwise_iff_getElem.mpr fun i j hi hj hlt => ?_)
      have hne : sBO.toList[i] ≠ sBO.toList[j] :=
        List.pairwise_iff_getElem.mp hnd i j hi hj hlt
      have h1 : sBO.toList[i] ∈ res.comps :=
        (hfinBO.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem hi))).1
      have h2 : sBO.toList[j] ∈ res.comps :=
        (hfinBO.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem hj))).1
      exact (res.disjoint_comps h1 h2 hne).mono
        (by rw [← (sBO.toList[i]).verts_toSubgraph]; exact (sBO.toList[i]).matchingSubgraph_le.1)
        (by rw [← (sBO.toList[j]).verts_toSubgraph]; exact (sBO.toList[j]).matchingSubgraph_le.1)
    have hfold : ∀ l : List (HComp G),
        (l.Pairwise fun B₁ B₂ => Disjoint B₁.matchingSubgraph.verts B₂.matchingSubgraph.verts) →
        ((l.map HComp.matchingSubgraph).foldr (· ⊔ ·) ⊥).IsMatching := by
      intro l
      induction l with
      | nil =>
        intro _ v hv
        exact absurd hv (Set.notMem_empty v)
      | cons B rest ih =>
        intro hp
        rw [List.pairwise_cons] at hp
        refine isMatching_sup_of_disjoint B.isMatching_matchingSubgraph (ih hp.2) ?_
        rw [Set.disjoint_left]
        intro x hxB hxR
        simp only [verts_foldr_sup, Set.mem_iUnion, List.mem_map, exists_prop] at hxR
        obtain ⟨S, ⟨B', hB', rfl⟩, hxB'⟩ := hxR
        exact Set.disjoint_left.mp (hp.1 B' hB') hxB hxB'
    exact hfold sBO.toList hpw
  have hdisj_Mo_bad : Disjoint Mo_G.verts M_bad.verts := by
    rw [hM_bad_verts, Set.disjoint_left]
    rintro x ⟨⟨x', hx'⟩, _, rfl⟩ hxB
    simp only [Set.mem_iUnion, exists_prop] at hxB
    obtain ⟨B, hB, hxBm⟩ := hxB
    have hxBv : x' ∈ B.verts := by
      rw [← B.verts_toSubgraph]; exact B.matchingSubgraph_le.1 (B.verts_matchingSubgraph ▸ hxBm)
    exact hx' (Set.mem_biUnion (hfinBO.mem_toFinset.mp hB) hxBv)
  have hM_comb : (Mo_G ⊔ M_bad).IsMatching :=
    isMatching_sup_of_disjoint hMo_G_match hM_bad_match hdisj_Mo_bad
  have hM_bad_card : M_bad.verts.ncard = 2 * B_unsatO.ncard := by
    rw [hM_bad_verts]
    have hpw : (sBO : Set (HComp G)).Pairwise fun B₁ B₂ =>
        Disjoint B₁.matchedVerts B₂.matchedVerts := by
      intro B₁ h1 B₂ h2 hne
      have h1' : B₁ ∈ res.comps := (hfinBO.mem_toFinset.mp h1).1
      have h2' : B₂ ∈ res.comps := (hfinBO.mem_toFinset.mp h2).1
      exact (res.disjoint_comps h1' h2' hne).mono
        (by rw [← B₁.verts_matchingSubgraph, ← B₁.verts_toSubgraph]; exact B₁.matchingSubgraph_le.1)
        (by rw [← B₂.verts_matchingSubgraph, ← B₂.verts_toSubgraph]; exact B₂.matchingSubgraph_le.1)
    rw [ncard_biUnion_finset_of_pairwiseDisjoint sBO HComp.matchedVerts hpw]
    have hsum : ∑ B ∈ sBO, B.matchedVerts.ncard = ∑ _B ∈ sBO, 2 :=
      Finset.sum_congr rfl fun B hB => B.ncard_matchedVerts_of_isBad (hfinBO.mem_toFinset.mp hB).2.1
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard : sBO.card = B_unsatO.ncard := by
      rw [← Set.ncard_coe_finset]; simp [sBO]
    rw [hcard]
  have hle_max : (Mo_G ⊔ M_bad).verts.ncard ≤ res.matching.verts.ncard :=
    (res.matching_isMaximumMatching.isMatching.isMaximumMatching_iff_ncard_verts.mp
      res.matching_isMaximumMatching) (Mo_G ⊔ M_bad) hM_comb
  have hcomb_card : (Mo_G ⊔ M_bad).verts.ncard = Mo.verts.ncard + 2 * B_unsatO.ncard := by
    rw [Subgraph.verts_sup, Set.ncard_union_eq hdisj_Mo_bad (Set.toFinite _) (Set.toFinite _),
      hMo_G_card, hM_bad_card]
  have hmatch_eq := ncard_matching_eq_matchedVertsMC_add res C
  dsimp only [B_unsatC] at hℓ_le_h
  omega

/-- **Lemma 5 (`lemma05`, `main.tex:574`, real form)**: `|V(M_C)| ≥ (4 / 5) * opt(G)`. -/
theorem lemma05 [Finite V] {G : SimpleGraph V} (res : Phase1Result G)
    {C : SimpleGraph V} (hC : IsMaxWeightPCC res C) :
    (4 / 5 : ℝ) * (opt G : ℝ) ≤ ((matchedVertsMC res C).ncard : ℝ) := by
  have h : (4 : ℝ) * (opt G : ℝ) ≤ 5 * ((matchedVertsMC res C).ncard : ℝ) := by
    exact_mod_cast lemma05_nat res hC
  linarith

end Lemma05

section ContractedGraphAndLemma06

variable {V : Type*}

/-- Node set of the contracted graph `(H + C)_m` (**Notation 5**, `main.tex:621`): components of
`H` in `res.comps`. -/
abbrev HCompIdx {G : SimpleGraph V} (res : Phase1Result G) : Type _ :=
  {K : HComp G // K ∈ res.comps}

/-- **Notation 5 (`nota05`, `main.tex:621`)**: The contracted graph `(H + C)_m` obtained by
contracting each component of `H` to a single vertex. -/
def contractedGraph {G : SimpleGraph V} (res : Phase1Result G) (C : SimpleGraph V) :
    SimpleGraph (HCompIdx res) where
  Adj K₁ K₂ := K₁ ≠ K₂ ∧ ∃ u ∈ K₁.1.verts, ∃ v ∈ K₂.1.verts, C.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, huv⟩ => ⟨hne.symm, v, hv, u, hu, huv.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Adjacency characterization of `contractedGraph`. -/
theorem contractedGraph_adj_iff {G : SimpleGraph V} (res : Phase1Result G) (C : SimpleGraph V)
    (K₁ K₂ : HCompIdx res) :
    (contractedGraph res C).Adj K₁ K₂ ↔
      K₁ ≠ K₂ ∧ ∃ u ∈ K₁.1.verts, ∃ v ∈ K₂.1.verts, C.Adj u v := by rfl

/-- **Definition 5 (`def05`, `main.tex:632`)**: A connected component `T` of `(H + C)_m` is
composite if it contains at least `2` components of `H`. -/
def IsCompositeComp {G : SimpleGraph V} {res : Phase1Result G} {C : SimpleGraph V}
    (T : (contractedGraph res C).ConnectedComponent) : Prop :=
  2 ≤ T.supp.ncard

/-- **Definition 5 (`def05`, `main.tex:634`)**: A connected component `T` of `(H + C)_m` is
isolated if it contains exactly `1` component of `H`. -/
def IsIsolatedComp {G : SimpleGraph V} {res : Phase1Result G} {C : SimpleGraph V}
    (T : (contractedGraph res C).ConnectedComponent) : Prop :=
  T.supp.ncard = 1

/-- Core minimality property of Step 2.3: for every edge `{u, v} ∈ E(C)` connecting `K₁` and `K₂`,
at least one of `K₁, K₂` is a bad component whose *only* incident edge in `C` is `{u, v}`. -/
theorem minimalMaxPCC_edge_leaf {G : SimpleGraph V} (res : Phase1Result G)
    {C : SimpleGraph V} (hC : IsMinimalMaxPCC res C)
    {u v : V} (huv : C.Adj u v)
    {K₁ K₂ : HComp G} (h₁ : K₁ ∈ res.comps) (h₂ : K₂ ∈ res.comps)
    (hu : u ∈ K₁.verts) (hv : v ∈ K₂.verts) :
    (K₁.isBad ∧ ∀ x ∈ K₁.verts, ∀ y, C.Adj x y → s(x, y) = s(u, v)) ∨
    (K₂.isBad ∧ ∀ x ∈ K₂.verts, ∀ y, C.Adj x y → s(x, y) = s(u, v)) := by
  let C' : SimpleGraph V := C.deleteEdges {s(u, v)}
  have hC'_le : C' ≤ C := SimpleGraph.deleteEdges_le {s(u, v)}
  have hC'_lt : C' < C := by
    refine lt_of_le_of_ne hC'_le ?_
    intro heq
    have h1 : C'.Adj u v := heq ▸ huv
    simp [C', SimpleGraph.deleteEdges_adj] at h1
  have hwt_lt : pccWeight res C' < pccWeight res C := (isMinimalMaxPCC_iff.mp hC).2 C' hC'_lt
  -- There must be a bad component `B` saturated by `C` and not by `C'`.
  have hexB : ∃ B ∈ res.comps, B.isBad ∧ Saturates C B ∧ ¬Saturates C' B := by
    by_contra hno
    push Not at hno
    have hle : pccWeight res C ≤ pccWeight res C' := by
      rw [pccWeight_eq, pccWeight_eq]
      have hfin : {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C' K}.Finite :=
        (List.finite_toSet res.comps).subset fun _ h => h.1
      refine Set.ncard_le_ncard ?_ hfin
      intro K ⟨hKm, hKb, hKsat⟩
      exact ⟨hKm, hKb, hno K hKm hKb hKsat⟩
    omega
  obtain ⟨B, hBmem, hBbad, hBsat, hBnsat⟩ := hexB
  obtain ⟨x₀, hx₀B, y₀, hx₀y₀⟩ := saturates_iff.mp hBsat
  have huniq : ∀ x ∈ B.verts, ∀ y, C.Adj x y → s(x, y) = s(u, v) := by
    intro x hxB y hxy
    by_contra hne
    exact hBnsat (saturates_iff.mpr
      ⟨x, hxB, y, by simp [C', SimpleGraph.deleteEdges_adj, hxy, hne]⟩)
  have h0eq : s(x₀, y₀) = s(u, v) := huniq x₀ hx₀B y₀ hx₀y₀
  rw [Sym2.eq_iff] at h0eq
  rcases h0eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have hBK₁ : B = K₁ := by
      by_contra hne
      exact Set.disjoint_left.mp (res.disjoint_comps hBmem h₁ hne) hx₀B hu
    subst hBK₁
    exact Or.inl ⟨hBbad, huniq⟩
  · have hBK₂ : B = K₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (res.disjoint_comps hBmem h₂ hne) hx₀B hv
    subst hBK₂
    exact Or.inr ⟨hBbad, huniq⟩

/-- **Lemma 6 (no adjacent nodes of degree ≥ 2 in `(H + C)_m`)**: For any minimal maximum-weight
path-cycle cover `C`, every edge of `(H + C)_m` has at least one endpoint that is a bad leaf of
`(H + C)_m` (unique neighbor in `(H + C)_m`, unique incident edge in `C`). -/
theorem lemma06_edge_has_bad_leaf {G : SimpleGraph V} (res : Phase1Result G)
    {C : SimpleGraph V} (hC : IsMinimalMaxPCC res C)
    {K₁ K₂ : HCompIdx res} (hadj : (contractedGraph res C).Adj K₁ K₂) :
    (K₁.1.isBad ∧ ∀ K', (contractedGraph res C).Adj K₁ K' → K' = K₂) ∨
    (K₂.1.isBad ∧ ∀ K', (contractedGraph res C).Adj K₂ K' → K' = K₁) := by
  obtain ⟨hne, u, hu, v, hv, huv⟩ := hadj
  rcases minimalMaxPCC_edge_leaf res hC huv K₁.2 K₂.2 hu hv with ⟨hbad, huniq⟩ | ⟨hbad, huniq⟩
  · refine Or.inl ⟨hbad, fun K' hK' => ?_⟩
    obtain ⟨hne', x, hx, y, hy, hxy⟩ := hK'
    have heq := huniq x hx y hxy
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · by_contra hne₂
      exact Set.disjoint_left.mp (res.disjoint_comps K'.2 K₂.2
        (fun h => hne₂ (Subtype.ext h))) hy hv
    · exact absurd (by
        by_contra hne₁
        exact Set.disjoint_left.mp (res.disjoint_comps K₁.2 K₂.2
          (fun h => hne₁ (Subtype.ext h))) hx hv) hne
  · refine Or.inr ⟨hbad, fun K' hK' => ?_⟩
    obtain ⟨hne', x, hx, y, hy, hxy⟩ := hK'
    have heq := huniq x hx y hxy
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact absurd (by
        by_contra hne₁
        exact Set.disjoint_left.mp (res.disjoint_comps K₂.2 K₁.2
          (fun h => hne₁ (Subtype.ext h))) hx hu) hne.symm
    · by_contra hne₂
      exact Set.disjoint_left.mp (res.disjoint_comps K'.2 K₁.2
        (fun h => hne₂ (Subtype.ext h))) hy hu

/-- **Lemma 6 (`lemma06`, `main.tex:638`)**: Every connected component `T` of `(H + C)_m` is either:
1. an isolated node (`|T| = 1`),
2. an edge (`|T| = 2`, at least one endpoint bad), or
3. a star (`|T| ≥ 3`) with a unique center `K_c ∈ T` such that every other node `S ∈ T \ {K_c}` is
   bad and adjacent only to `K_c`. -/
theorem lemma06_comp_structure {G : SimpleGraph V} (res : Phase1Result G)
    {C : SimpleGraph V} (hC : IsMinimalMaxPCC res C)
    (T : (contractedGraph res C).ConnectedComponent) :
    (∃ K, T.supp = {K}) ∨
    (∃ K₁ K₂, K₁ ≠ K₂ ∧ T.supp = {K₁, K₂} ∧ (contractedGraph res C).Adj K₁ K₂ ∧
      (K₁.1.isBad ∨ K₂.1.isBad)) ∨
    (∃ Kc ∈ T.supp,
      (∀ S ∈ T.supp, S ≠ Kc → S.1.isBad ∧ (contractedGraph res C).Adj Kc S ∧
        ∀ K', (contractedGraph res C).Adj S K' → K' = Kc) ∧
      ∃ S₁ ∈ T.supp, ∃ S₂ ∈ T.supp, S₁ ≠ Kc ∧ S₂ ≠ Kc ∧ S₁ ≠ S₂) := by
  classical
  let Gm := contractedGraph res C
  -- Pick a representative `K₀ ∈ T.supp`.
  obtain ⟨K₀, hK₀⟩ := T.nonempty_supp
  by_cases hiso : ∀ K', ¬Gm.Adj K₀ K'
  · refine Or.inl ⟨K₀, ?_⟩
    ext K
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hK
      have hreach : Gm.Reachable K₀ K := by
        have h1 : Gm.connectedComponentMk K₀ = T := hK₀
        have h2 : Gm.connectedComponentMk K = T := hK
        exact ConnectedComponent.exact (h1.trans h2.symm)
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hiso _)
    · rintro rfl; exact hK₀
  · push Not at hiso
    obtain ⟨K₁, hK₀K₁⟩ := hiso
    -- Either `K₀` or `K₁` has a second neighbor (unique star center), or `T = {K₀, K₁}`.
    have hstar : ∀ c : HCompIdx res, c ∈ T.supp →
        (∃ a b, a ≠ b ∧ Gm.Adj c a ∧ Gm.Adj c b) →
        (∀ S ∈ T.supp, S ≠ c → S.1.isBad ∧ Gm.Adj c S ∧ ∀ K', Gm.Adj S K' → K' = c) ∧
        ∃ S₁ ∈ T.supp, ∃ S₂ ∈ T.supp, S₁ ≠ c ∧ S₂ ≠ c ∧ S₁ ≠ S₂ := by
      intro c hc ⟨a, b, hab, hca, hcb⟩
      have hleaf : ∀ S, Gm.Adj c S → S.1.isBad ∧ ∀ K', Gm.Adj S K' → K' = c := by
        intro S hcS
        rcases lemma06_edge_has_bad_leaf res hC hcS with ⟨_, huc⟩ | hleafS
        · exfalso
          exact hab ((huc a hca).trans (huc b hcb).symm)
        · exact hleafS
      have hwalk_c : ∀ {x y : HCompIdx res} (w : Gm.Walk x y),
          (x = c ∨ Gm.Adj c x) → (y = c ∨ Gm.Adj c y) := by
        intro x y w
        induction w with
        | nil => exact id
        | @cons x z y hxz w' ih =>
          intro hx
          apply ih
          rcases hx with rfl | hcx
          · exact Or.inr hxz
          · exact Or.inl ((hleaf x hcx).2 z hxz)
      have hreach_c : ∀ S, Gm.Reachable c S → S = c ∨ Gm.Adj c S := by
        intro S ⟨w⟩
        exact hwalk_c w (Or.inl rfl)
      have hmem_of_adj : ∀ S, Gm.Adj c S → S ∈ T.supp := by
        intro S hcS
        have hcT : Gm.connectedComponentMk c = T := hc
        change Gm.connectedComponentMk S = T
        rw [← hcT]
        exact ConnectedComponent.sound hcS.symm.reachable
      refine ⟨fun S hS hne => ?_, a, hmem_of_adj a hca, b, hmem_of_adj b hcb,
        hca.ne.symm, hcb.ne.symm, hab⟩
      have hreach : Gm.Reachable c S := by
        have h1 : Gm.connectedComponentMk c = T := hc
        have h2 : Gm.connectedComponentMk S = T := hS
        exact ConnectedComponent.exact (h1.trans h2.symm)
      rcases hreach_c S hreach with rfl | hcS
      · exact absurd rfl hne
      · have hl := hleaf S hcS
        exact ⟨hl.1, hcS, hl.2⟩
    by_cases h0_two : ∃ a b, a ≠ b ∧ Gm.Adj K₀ a ∧ Gm.Adj K₀ b
    · exact Or.inr (Or.inr ⟨K₀, hK₀, hstar K₀ hK₀ h0_two⟩)
    · by_cases h1_two : ∃ a b, a ≠ b ∧ Gm.Adj K₁ a ∧ Gm.Adj K₁ b
      · have hK₁ : K₁ ∈ T.supp := by
          have h0T : Gm.connectedComponentMk K₀ = T := hK₀
          change Gm.connectedComponentMk K₁ = T
          rw [← h0T]
          exact ConnectedComponent.sound hK₀K₁.symm.reachable
        exact Or.inr (Or.inr ⟨K₁, hK₁, hstar K₁ hK₁ h1_two⟩)
      · -- Neither `K₀` nor `K₁` has a second neighbor, so `T.supp = {K₀, K₁}`.
        have huniq0 : ∀ K', Gm.Adj K₀ K' → K' = K₁ := by
          intro K' hK'
          by_contra hne
          exact h0_two ⟨K', K₁, hne, hK', hK₀K₁⟩
        have huniq1 : ∀ K', Gm.Adj K₁ K' → K' = K₀ := by
          intro K' hK'
          by_contra hne
          exact h1_two ⟨K', K₀, hne, hK', hK₀K₁.symm⟩
        have hwalk01 : ∀ {x y : HCompIdx res} (w : Gm.Walk x y),
            (x = K₀ ∨ x = K₁) → (y = K₀ ∨ y = K₁) := by
          intro x y w
          induction w with
          | nil => exact id
          | @cons x z y hxz w' ih =>
            intro hx
            apply ih
            rcases hx with rfl | rfl
            · exact Or.inr (huniq0 z hxz)
            · exact Or.inl (huniq1 z hxz)
        have hbad : K₀.1.isBad ∨ K₁.1.isBad := by
          rcases lemma06_edge_has_bad_leaf res hC hK₀K₁ with ⟨hb, _⟩ | ⟨hb, _⟩
          · exact Or.inl hb
          · exact Or.inr hb
        refine Or.inr (Or.inl ⟨K₀, K₁, hK₀K₁.ne, ?_, hK₀K₁, hbad⟩)
        ext K
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hK
          have hreach : Gm.Reachable K₀ K := by
            have h1 : Gm.connectedComponentMk K₀ = T := hK₀
            have h2 : Gm.connectedComponentMk K = T := hK
            exact ConnectedComponent.exact (h1.trans h2.symm)
          obtain ⟨w⟩ := hreach
          exact hwalk01 w (Or.inl rfl)
        · rintro (rfl | rfl)
          · exact hK₀
          · have h0T : Gm.connectedComponentMk K₀ = T := hK₀
            change Gm.connectedComponentMk K = T
            rw [← h0T]
            exact ConnectedComponent.sound hK₀K₁.symm.reachable

end ContractedGraphAndLemma06

section RescueStateAndLemma07

variable {V : Type*}

/-- The spanning rescue-edge graph `C` determined by a satellite-to-center map `satMap`. -/
def rescueGraphOfSatMap {G : SimpleGraph V}
    (satMap : HComp G → Option (HComp G × V × V)) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ ∃ S Kc a w, satMap S = some (Kc, a, w) ∧ ((u = a ∧ v = w) ∨ (u = w ∧ v = a))
  symm := ⟨fun _ _ ⟨hne, S, Kc, a, w, hsat, h⟩ =>
    ⟨hne.symm, S, Kc, a, w, hsat, by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Adjacency characterization of `rescueGraphOfSatMap`. -/
theorem rescueGraphOfSatMap_adj_iff {G : SimpleGraph V}
    (satMap : HComp G → Option (HComp G × V × V)) (u v : V) :
    (rescueGraphOfSatMap satMap).Adj u v ↔
      u ≠ v ∧ ∃ S Kc a w, satMap S = some (Kc, a, w) ∧ ((u = a ∧ v = w) ∨ (u = w ∧ v = a)) := by
  rfl

/-- Persistent state of the rescue-edge cover `C` maintained from Step 2.3 through Phase 3
(Operations 1–3), encoding **Definitions 6–7** and **Lemmas 6–7** together with maximum
saturation weight. -/
structure RescueState {G : SimpleGraph V} (res : Phase1Result G) where
  /-- Maps each satellite element `S ∈ res.comps` to `(K_c, a, w)`: its center element `K_c`,
  supporting anchor `a ∈ K_c.verts`, and attachment vertex `w ∈ S.verts`. Returns `none` for
  center elements and isolated bad components. -/
  satMap : HComp G → Option (HComp G × V × V)
  /-- Only bad components in `res.comps` can be satellites (Lemma 6(3), Lemma 7(1)). -/
  sat_mem_bad : ∀ S Kc a w, satMap S = some (Kc, a, w) → S ∈ res.comps ∧ S.isBad
  /-- Every target center is in `res.comps`, distinct from `S`, not a triangle, and not itself a
  satellite (Lemma 6(1), Lemma 7(1)). -/
  center_valid : ∀ S Kc a w, satMap S = some (Kc, a, w) →
    Kc ∈ res.comps ∧ S ≠ Kc ∧ ¬Kc.isTriangle ∧ satMap Kc = none
  /-- Each rescue edge `{a, w}` belongs to `G` with `a` an anchor of `Kc` (Lemma 7(2), Def 7)
  and `w ∈ S.verts`. -/
  edge_valid : ∀ S Kc a w, satMap S = some (Kc, a, w) →
    Kc.IsAnchor a ∧ w ∈ S.verts ∧ G.Adj a w
  /-- Each anchor supports at most `2` satellite elements (path-cycle cover degree `≤ 2`). -/
  anchor_deg_le_two : ∀ Kc a,
    {S : HComp G | ∃ w, satMap S = some (Kc, a, w)}.ncard ≤ 2
  /-- The rescue graph has maximum saturation weight `maxPCCWeight res`. -/
  max_weight : pccWeight res (rescueGraphOfSatMap satMap) = maxPCCWeight res

/-- The rescue-edge graph `C` of a `RescueState`. -/
def RescueState.rescueGraph {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : SimpleGraph V :=
  rescueGraphOfSatMap st.satMap

/-- Characterization of `st.rescueGraph`. -/
theorem RescueState.rescueGraph_eq {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : st.rescueGraph = rescueGraphOfSatMap st.satMap := by rfl

/-- **Definition 6 (`def06`, `main.tex:675`)**: `K` is a satellite element of `H + C`. -/
def RescueState.IsSatellite {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (K : HComp G) : Prop :=
  (st.satMap K).isSome

/-- **Definition 6 (`def06`, `main.tex:675`)**: `Kc` is a center element of `H + C` (either a
$5$-path of `H`, or a component supporting at least one satellite element). -/
def RescueState.IsCenter {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : Prop :=
  Kc ∈ res.comps ∧ st.satMap Kc = none ∧ (Kc.isFivePath ∨ ∃ S a w, st.satMap S = some (Kc, a, w))

/-- An isolated bad component of `H + C` (unsaturated by `C`, ignored from further discussion). -/
def RescueState.IsIsolatedBad {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (B : HComp G) : Prop :=
  B ∈ res.comps ∧ B.isBad ∧ st.satMap B = none ∧ ∀ S a w, st.satMap S ≠ some (B, a, w)

/-- The set of satellite elements supported by a center element `Kc`. -/
def RescueState.satsOf {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : Set (HComp G) :=
  {S : HComp G | ∃ a w, st.satMap S = some (Kc, a, w)}

/-- The set of satellite elements supported by a specific anchor `a` of center `Kc`. -/
def RescueState.anchorSats {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (a : V) : Set (HComp G) :=
  {S : HComp G | ∃ w, st.satMap S = some (Kc, a, w)}

/-- **Definition 7 (`def07`, `main.tex:749`)**: The anchor degree `j` of an anchor `a` of `Kc`
(making `a` a `j`-anchor, `j ∈ {0, 1, 2}`). -/
noncomputable def RescueState.anchorDeg {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (a : V) : ℕ :=
  (st.anchorSats Kc a).ncard

/-- Characterization of `RescueState.IsSatellite`. -/
theorem RescueState.isSatellite_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {K : HComp G} :
    st.IsSatellite K ↔ ∃ Kc a w, st.satMap K = some (Kc, a, w) := by
  simp [RescueState.IsSatellite, Option.isSome_iff_exists]

/-- Characterization of `RescueState.IsCenter`. -/
theorem RescueState.isCenter_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} :
    st.IsCenter Kc ↔
      Kc ∈ res.comps ∧ st.satMap Kc = none ∧
        (Kc.isFivePath ∨ ∃ S a w, st.satMap S = some (Kc, a, w)) := by rfl

/-- Characterization of `RescueState.IsIsolatedBad`. -/
theorem RescueState.isIsolatedBad_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {B : HComp G} :
    st.IsIsolatedBad B ↔
      B ∈ res.comps ∧ B.isBad ∧ st.satMap B = none ∧ ∀ S a w, st.satMap S ≠ some (B, a, w) := by
  rfl

/-- Membership characterization of `RescueState.satsOf`. -/
theorem RescueState.mem_satsOf_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc S : HComp G} :
    S ∈ st.satsOf Kc ↔ ∃ a w, st.satMap S = some (Kc, a, w) := by rfl

/-- Membership characterization of `RescueState.anchorSats`. -/
theorem RescueState.mem_anchorSats_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc S : HComp G} {a : V} :
    S ∈ st.anchorSats Kc a ↔ ∃ w, st.satMap S = some (Kc, a, w) := by rfl

/-- Characterization of `RescueState.anchorDeg`. -/
theorem RescueState.anchorDeg_eq {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (a : V) :
    st.anchorDeg Kc a = (st.anchorSats Kc a).ncard := by rfl

/-- Every anchor has degree at most `2` (`0`-, `1`-, or `2`-anchor). -/
theorem RescueState.anchorDeg_le_two {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (a : V) : st.anchorDeg Kc a ≤ 2 :=
  st.anchor_deg_le_two Kc a

/-- `satsOf Kc` is finite. -/
theorem RescueState.finite_satsOf {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : (st.satsOf Kc).Finite :=
  (List.finite_toSet res.comps).subset fun S ⟨a, w, h⟩ => (st.sat_mem_bad S Kc a w h).1

/-- `anchorSats Kc a` is finite. -/
theorem RescueState.finite_anchorSats {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (a : V) : (st.anchorSats Kc a).Finite :=
  (List.finite_toSet res.comps).subset fun S ⟨w, h⟩ => (st.sat_mem_bad S Kc a w h).1

/-- Every component in `res.comps` is a center, a satellite, or an isolated bad component (mutually
exclusively). -/
theorem RescueState.role_trichotomy {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {K : HComp G} (hK : K ∈ res.comps) :
    st.IsCenter K ∨ st.IsSatellite K ∨ st.IsIsolatedBad K := by
  cases h : st.satMap K with
  | some p => exact Or.inr (Or.inl (by simp [RescueState.IsSatellite, h]))
  | none =>
    by_cases h5 : K.isFivePath
    · exact Or.inl ⟨hK, h, Or.inl h5⟩
    · by_cases hhas : ∃ S a w, st.satMap S = some (K, a, w)
      · exact Or.inl ⟨hK, h, Or.inr hhas⟩
      · push Not at hhas
        exact Or.inr (Or.inr ⟨hK, HComp.isBad_iff.mpr h5, h, hhas⟩)

/-- Centers and satellites are disjoint. -/
theorem RescueState.not_isSatellite_of_isCenter {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {K : HComp G} (h : st.IsCenter K) : ¬st.IsSatellite K := by
  simp [RescueState.IsSatellite, h.2.1]

/-- Centers and isolated bad components are disjoint. -/
theorem RescueState.not_isIsolatedBad_of_isCenter {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {K : HComp G} (h : st.IsCenter K) : ¬st.IsIsolatedBad K := by
  intro hi
  rcases h.2.2 with h5 | ⟨S, a, w, hS⟩
  · exact HComp.isBad_iff.mp hi.2.1 h5
  · exact hi.2.2.2 S a w hS

/-- Satellites and isolated bad components are disjoint. -/
theorem RescueState.not_isIsolatedBad_of_isSatellite {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {K : HComp G} (h : st.IsSatellite K) : ¬st.IsIsolatedBad K := by
  intro hi
  simp [RescueState.IsSatellite, hi.2.2.1] at h

/-- **Lemma 7 (`lemma07`, `main.tex:682`)**:
1. Every center element `Kc` is a $5$-path, edge, or star (never a triangle); every satellite `S` is
   bad (never a $5$-path).
2. If satellite `S` is attached to `a ∈ Kc.verts` via `{a, w}`, then:
   - if `Kc` is a star, then `a` is the center of `Kc` (and `a ∈ Kc.matchedVerts`);
   - if `S` is a triangle (or `w` is a star satellite of `S`), then `Kc` is a $5$-path and `a` is
     an internal non-middle vertex of `Kc`. -/
theorem RescueState.lemma07 {G : SimpleGraph V} {res : Phase1Result G} (st : RescueState res) :
    (∀ Kc, st.IsCenter Kc → ¬Kc.isTriangle) ∧
    (∀ S, st.IsSatellite S → S.isBad) ∧
    (∀ S Kc a w, st.satMap S = some (Kc, a, w) →
      Kc.IsAnchor a ∧
      ((S.isTriangle ∨ S.IsStarSatellite w) → Kc.IsInternalNonMiddle a)) := by
  refine ⟨fun Kc hKc => ?_, fun S hS => ?_, fun S Kc a w hsat => ?_⟩
  · rcases hKc.2.2 with h5 | ⟨S, a, w, hsat⟩
    · exact HComp.not_isTriangle_of_isFivePath h5
    · exact (st.center_valid S Kc a w hsat).2.2.1
  · obtain ⟨Kc, a, w, hsat⟩ := st.isSatellite_iff.mp hS
    exact (st.sat_mem_bad S Kc a w hsat).2
  · obtain ⟨hSmem, _⟩ := st.sat_mem_bad S Kc a w hsat
    obtain ⟨hKcmem, hSKc, _, _⟩ := st.center_valid S Kc a w hsat
    obtain ⟨hanc, hwS, hadj⟩ := st.edge_valid S Kc a w hsat
    refine ⟨hanc, fun htriOrSat => ?_⟩
    exact res.adj_starSat_or_triangle S hSmem Kc hKcmem hSKc w hwS a
      (HComp.mem_verts_of_isAnchor hanc) hadj.symm htriOrSat.symm

/-- Every rescue edge belongs to `res.step21Graph`. -/
theorem RescueState.rescueGraph_le_step21Graph {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : st.rescueGraph ≤ res.step21Graph := by
  intro u v ⟨_, S, Kc, a, w, hsat, h⟩
  obtain ⟨hSmem, hSbad⟩ := st.sat_mem_bad S Kc a w hsat
  obtain ⟨hKcmem, hSKc, _, _⟩ := st.center_valid S Kc a w hsat
  obtain ⟨hanc, hwS, hadj⟩ := st.edge_valid S Kc a w hsat
  rw [res.step21Graph_adj_iff]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hadj, Kc, hKcmem, S, hSmem, hSKc.symm, HComp.mem_verts_of_isAnchor hanc, hwS,
      Or.inr hSbad⟩
  · exact ⟨hadj.symm, S, hSmem, Kc, hKcmem, hSKc, hwS, HComp.mem_verts_of_isAnchor hanc,
      Or.inl hSbad⟩

/-- Every vertex of a satellite element has degree at most `1` in `st.rescueGraph`. -/
theorem RescueState.ncard_neighborSet_sat_le_one {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {S Kc : HComp G} {a w x : V}
    (hsat : st.satMap S = some (Kc, a, w)) (hx : x ∈ S.verts) :
    (st.rescueGraph.neighborSet x).ncard ≤ 1 := by
  obtain ⟨hSmem, _⟩ := st.sat_mem_bad S Kc a w hsat
  have hsub : st.rescueGraph.neighborSet x ⊆ {a} := by
    intro y ⟨_, S', Kc', a', w', hsat', h⟩
    obtain ⟨hS'mem, _⟩ := st.sat_mem_bad S' Kc' a' w' hsat'
    obtain ⟨hKc'mem, _, _, hKc'none⟩ := st.center_valid S' Kc' a' w' hsat'
    obtain ⟨hanc', hw'S', _⟩ := st.edge_valid S' Kc' a' w' hsat'
    rcases h with ⟨hxa', _⟩ | ⟨hxw', hya'⟩
    · exfalso
      have hne : S ≠ Kc' := fun heq => by rw [heq, hKc'none] at hsat; cases hsat
      exact Set.disjoint_left.mp (res.disjoint_comps hSmem hKc'mem hne) hx
        (hxa'.symm ▸ HComp.mem_verts_of_isAnchor hanc')
    · have hSS' : S = S' := by
        by_contra hne
        exact Set.disjoint_left.mp (res.disjoint_comps hSmem hS'mem hne) hx (hxw'.symm ▸ hw'S')
      subst hSS'
      rw [hsat] at hsat'
      injection hsat' with hp
      have ha : a = a' := congrArg (fun t => t.2.1) hp
      exact hya'.trans ha.symm
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton a)).trans_eq (Set.ncard_singleton a)

/-- The degree in `st.rescueGraph` of any vertex `x ∈ Kc.verts` of a non-satellite component `Kc`
equals `st.anchorDeg Kc x`. -/
theorem RescueState.ncard_neighborSet_nonSat_eq_anchorDeg {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {Kc : HComp G} {x : V}
    (hKc : Kc ∈ res.comps) (hnone : st.satMap Kc = none) (hx : x ∈ Kc.verts) :
    (st.rescueGraph.neighborSet x).ncard = st.anchorDeg Kc x := by
  classical
  have hfinS : (st.anchorSats Kc x).Finite := st.finite_anchorSats Kc x
  have hex : ∀ S : st.anchorSats Kc x, ∃ w : V, st.satMap S.1 = some (Kc, x, w) := fun S => S.2
  choose fw hfw using hex
  have hfw_inj : Function.Injective fw := by
    intro S₁ S₂ heq
    have h1 := st.sat_mem_bad S₁.1 Kc x (fw S₁) (hfw S₁)
    have h2 := st.sat_mem_bad S₂.1 Kc x (fw S₂) (hfw S₂)
    have hw1 := (st.edge_valid S₁.1 Kc x (fw S₁) (hfw S₁)).2.1
    have hw2 := (st.edge_valid S₂.1 Kc x (fw S₂) (hfw S₂)).2.1
    by_contra hne
    have hsne : S₁.1 ≠ S₂.1 := fun h => hne (Subtype.ext h)
    exact Set.disjoint_left.mp (res.disjoint_comps h1.1 h2.1 hsne) hw1 (heq ▸ hw2)
  have hrange : Set.range fw = st.rescueGraph.neighborSet x := by
    ext y
    constructor
    · rintro ⟨S, rfl⟩
      have hadj := (st.edge_valid S.1 Kc x (fw S) (hfw S)).2.2
      exact ⟨hadj.ne, S.1, Kc, x, fw S, hfw S, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨_, S', Kc', a', w', hsat', h⟩
      obtain ⟨hS'mem, _⟩ := st.sat_mem_bad S' Kc' a' w' hsat'
      obtain ⟨hKc'mem, _, _, _⟩ := st.center_valid S' Kc' a' w' hsat'
      obtain ⟨hanc', hw'S', _⟩ := st.edge_valid S' Kc' a' w' hsat'
      rcases h with ⟨hxa', hyw'⟩ | ⟨hxw', _⟩
      · have hKcEq : Kc = Kc' := by
          by_contra hne
          exact Set.disjoint_left.mp (res.disjoint_comps hKc hKc'mem hne) hx
            (hxa'.symm ▸ HComp.mem_verts_of_isAnchor hanc')
        subst hKcEq
        subst hxa'
        have hmem : S' ∈ st.anchorSats Kc x := ⟨w', hsat'⟩
        have hw_eq : fw ⟨S', hmem⟩ = w' := by
          have h1 := hfw ⟨S', hmem⟩
          rw [hsat'] at h1
          injection h1 with hp
          exact (congrArg (fun t => t.2.2) hp).symm
        exact ⟨⟨S', hmem⟩, hw_eq.trans hyw'.symm⟩
      · exfalso
        have hne : Kc ≠ S' := fun heq => by rw [heq] at hnone; rw [hnone] at hsat'; cases hsat'
        exact Set.disjoint_left.mp (res.disjoint_comps hKc hS'mem hne) hx (hxw'.symm ▸ hw'S')
  have : Finite (st.anchorSats Kc x) := hfinS.to_subtype
  rw [← hrange, Set.ncard_range_of_injective hfw_inj, RescueState.anchorDeg, Nat.card_coe_set_eq]

/-- Every vertex of an isolated bad component has degree `0` in `st.rescueGraph`. -/
theorem RescueState.ncard_neighborSet_isolatedBad_eq_zero {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {B : HComp G} {x : V}
    (hB : st.IsIsolatedBad B) (hx : x ∈ B.verts) :
    (st.rescueGraph.neighborSet x).ncard = 0 := by
  rw [st.ncard_neighborSet_nonSat_eq_anchorDeg hB.1 hB.2.2.1 hx, RescueState.anchorDeg]
  have hempty : st.anchorSats B x = ∅ := by
    ext S
    simp only [RescueState.anchorSats, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨w, hsat⟩
    exact hB.2.2.2 S x w hsat
  rw [hempty, Set.ncard_empty]

/-- `st.rescueGraph` is always a path-cycle cover of `res.step21Graph`. -/
theorem RescueState.rescueGraph_isPathCycleCover {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : IsPathCycleCover res.step21Graph st.rescueGraph := by
  rw [isPathCycleCover_iff]
  refine ⟨st.rescueGraph_le_step21Graph, fun v => ?_⟩
  by_cases hv : v ∈ res.verts
  · obtain ⟨K, hKmem, hvK⟩ := (res.mem_verts_iff v).mp hv
    cases hsat : st.satMap K with
    | some p =>
      rcases p with ⟨Kc, a, w⟩
      exact (st.ncard_neighborSet_sat_le_one hsat hvK).trans (by omega)
    | none =>
      rw [st.ncard_neighborSet_nonSat_eq_anchorDeg hKmem hsat hvK]
      exact st.anchorDeg_le_two K v
  · have hempty : st.rescueGraph.neighborSet v = ∅ := by
      ext y
      simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hvy
      obtain ⟨_, K₁, h1, _, _, _, hvK₁, _, _⟩ :=
        (res.step21Graph_adj_iff v y).mp (st.rescueGraph_le_step21Graph hvy)
      exact hv ((res.mem_verts_iff v).mpr ⟨K₁, h1, hvK₁⟩)
    rw [hempty, Set.ncard_empty]
    omega

/-- `st.rescueGraph` is always a maximum-weight path-cycle cover of `res.step21Graph`. -/
theorem RescueState.rescueGraph_isMaxWeightPCC {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : IsMaxWeightPCC res st.rescueGraph :=
  isMaxWeightPCC_iff.mpr ⟨st.rescueGraph_isPathCycleCover, st.max_weight⟩

/-- **Lemma 5** directly on any `RescueState`. -/
theorem RescueState.four_mul_opt_le [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) :
    4 * opt G ≤ 5 * (matchedVertsMC res st.rescueGraph).ncard :=
  lemma05_nat res st.rescueGraph_isMaxWeightPCC

/-- Characterization of saturation in `st.rescueGraph` for `K ∈ res.comps`: `K` is saturated iff it
is either a satellite element or a center element with at least one satellite. -/
theorem RescueState.saturates_rescueGraph_iff {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {K : HComp G} (hK : K ∈ res.comps) :
    Saturates st.rescueGraph K ↔
      st.IsSatellite K ∨ (st.satMap K = none ∧ ∃ S a w, st.satMap S = some (K, a, w)) := by
  rw [saturates_iff]
  constructor
  · rintro ⟨v, hvK, w, hvw⟩
    rcases st.role_trichotomy hK with hcen | hsat | hiso
    · rcases hcen.2.2 with _ | hex
      · by_cases hhas : ∃ S a u, st.satMap S = some (K, a, u)
        · exact Or.inr ⟨hcen.2.1, hhas⟩
        · exfalso
          obtain ⟨_, S', Kc', a', w', hsat', h⟩ := hvw
          obtain ⟨hS'mem, _⟩ := st.sat_mem_bad S' Kc' a' w' hsat'
          obtain ⟨hKc'mem, _, _, _⟩ := st.center_valid S' Kc' a' w' hsat'
          obtain ⟨hanc', hw'S', _⟩ := st.edge_valid S' Kc' a' w' hsat'
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hKEq : K = Kc' := by
              by_contra hne
              exact Set.disjoint_left.mp (res.disjoint_comps hK hKc'mem hne) hvK
                (HComp.mem_verts_of_isAnchor hanc')
            exact hhas ⟨S', v, w, hKEq ▸ hsat'⟩
          · have hne : K ≠ S' := fun heq => by
              rw [heq] at hcen; rw [hcen.2.1] at hsat'; cases hsat'
            exact Set.disjoint_left.mp (res.disjoint_comps hK hS'mem hne) hvK hw'S'
      · exact Or.inr ⟨hcen.2.1, hex⟩
    · exact Or.inl hsat
    · exfalso
      have h0 := st.ncard_neighborSet_isolatedBad_eq_zero hiso hvK
      have hfin : (st.rescueGraph.neighborSet v).Finite := by
        rw [st.ncard_neighborSet_nonSat_eq_anchorDeg hiso.1 hiso.2.2.1 hvK] at h0
        have : st.rescueGraph.neighborSet v = ∅ := by
          ext y
          simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, S', Kc', a', w', hsat', h⟩
          obtain ⟨hS'mem, _⟩ := st.sat_mem_bad S' Kc' a' w' hsat'
          obtain ⟨hKc'mem, _, _, _⟩ := st.center_valid S' Kc' a' w' hsat'
          obtain ⟨hanc', hw'S', _⟩ := st.edge_valid S' Kc' a' w' hsat'
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hEq : K = Kc' := by
              by_contra hne
              exact Set.disjoint_left.mp (res.disjoint_comps hK hKc'mem hne) hvK
                (HComp.mem_verts_of_isAnchor hanc')
            exact hiso.2.2.2 S' v y (hEq ▸ hsat')
          · have hne : K ≠ S' := fun heq => by
              rw [← heq, hiso.2.2.1] at hsat'; cases hsat'
            exact Set.disjoint_left.mp (res.disjoint_comps hK hS'mem hne) hvK hw'S'
        rw [this]; exact Set.finite_empty
      have hpos := (Set.ncard_pos hfin).mpr ⟨w, hvw⟩
      omega
  · rintro (hsat | ⟨_, S, a, w, hsat⟩)
    · obtain ⟨Kc, a, w, h⟩ := st.isSatellite_iff.mp hsat
      obtain ⟨_, hwK, hadj⟩ := st.edge_valid K Kc a w h
      exact ⟨w, hwK, a, hadj.ne.symm, K, Kc, a, w, h, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨hanc, _, hadj⟩ := st.edge_valid S K a w hsat
      exact ⟨a, HComp.mem_verts_of_isAnchor hanc, w, hadj.ne, S, K, a, w, hsat, Or.inl ⟨rfl, rfl⟩⟩

/-- For a bad component `B ∈ res.comps`, `B` is saturated by `st.rescueGraph` iff `B` is NOT
isolated bad. -/
theorem RescueState.saturates_bad_iff_not_isolatedBad {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {B : HComp G} (hB : B ∈ res.comps) (hbad : B.isBad) :
    Saturates st.rescueGraph B ↔ ¬st.IsIsolatedBad B := by
  rw [st.saturates_rescueGraph_iff hB, st.isIsolatedBad_iff, st.isSatellite_iff]
  cases h : st.satMap B with
  | some p =>
    rcases p with ⟨Kc, a, w⟩
    simp
  | none =>
    simp only [reduceCtorEq, exists_false, false_or, true_and, hB, hbad, not_forall, not_ne_iff]

/-- Crucial maximality property: no vertex of degree `≤ 1` in `st.rescueGraph` inside any component
of `H` can be adjacent in `G` to any vertex of an isolated bad component `B`. -/
theorem RescueState.not_adj_deg_le_one_isolatedBad [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res)
    {K B : HComp G} (hK : K ∈ res.comps) (hB : st.IsIsolatedBad B)
    {x y : V} (hx : x ∈ K.verts) (hy : y ∈ B.verts)
    (hdeg : (st.rescueGraph.neighborSet x).ncard ≤ 1) (hKB : K ≠ B) :
    ¬G.Adj x y := by
  intro hxy
  -- Adding `{x, y}` to `st.rescueGraph` yields a path-cycle cover of strictly larger weight!
  let C' : SimpleGraph V :=
    { Adj := fun u v => st.rescueGraph.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      symm := ⟨fun _ _ h => by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun v h => by
        rcases h with h | ⟨rfl, hxy'⟩ | ⟨rfl, hxy'⟩
        · exact st.rescueGraph.loopless.irrefl v h
        · exact hxy.ne hxy'
        · exact hxy.ne hxy'.symm⟩ }
  have hle : st.rescueGraph ≤ C' := fun _ _ h => Or.inl h
  have hC'_pcc : IsPathCycleCover res.step21Graph C' := by
    rw [isPathCycleCover_iff]
    refine ⟨?_, fun v => ?_⟩
    · intro u w huw
      rcases huw with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact st.rescueGraph_le_step21Graph h
      · exact (res.step21Graph_adj_iff _ _).mpr
          ⟨hxy, K, hK, B, hB.1, hKB, hx, hy, Or.inr hB.2.1⟩
      · exact (res.step21Graph_adj_iff _ _).mpr
          ⟨hxy.symm, B, hB.1, K, hK, hKB.symm, hy, hx, Or.inl hB.2.1⟩
    · by_cases hvx : v = x
      · subst hvx
        have hsub : C'.neighborSet v ⊆ insert y (st.rescueGraph.neighborSet v) := by
          intro w hw
          rcases hw with h | ⟨_, rfl⟩ | ⟨hv, _⟩
          · exact Or.inr h
          · exact Or.inl rfl
          · exact absurd hv hxy.ne
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        have h2 := Set.ncard_insert_le y (st.rescueGraph.neighborSet v)
        omega
      · by_cases hvy : v = y
        · subst hvy
          have hsub : C'.neighborSet v ⊆ insert x (st.rescueGraph.neighborSet v) := by
            intro w hw
            rcases hw with h | ⟨hv, _⟩ | ⟨_, rfl⟩
            · exact Or.inr h
            · exact absurd hv hxy.ne.symm
            · exact Or.inl rfl
          have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
          have h2 := Set.ncard_insert_le x (st.rescueGraph.neighborSet v)
          have h0 := st.ncard_neighborSet_isolatedBad_eq_zero hB hy
          omega
        · have heq : C'.neighborSet v = st.rescueGraph.neighborSet v := by
            ext w
            simp only [mem_neighborSet, C']
            constructor
            · rintro (h | ⟨rfl, _⟩ | ⟨rfl, _⟩)
              · exact h
              · exact absurd rfl hvx
              · exact absurd rfl hvy
            · exact Or.inl
          rw [heq]
          exact (isPathCycleCover_iff.mp st.rescueGraph_isPathCycleCover).2 v
  have hB_nsat : ¬Saturates st.rescueGraph B :=
    (st.saturates_bad_iff_not_isolatedBad hB.1 hB.2.1).not.mpr (not_not.mpr hB)
  have hB_sat' : Saturates C' B := saturates_iff.mpr ⟨y, hy, x, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hssub : {M : HComp G | M ∈ res.comps ∧ M.isBad ∧ Saturates st.rescueGraph M} ⊂
      {M : HComp G | M ∈ res.comps ∧ M.isBad ∧ Saturates C' M} := by
    refine ⟨fun M ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono hle⟩, ?_⟩
    intro hsup
    exact hB_nsat (hsup ⟨hB.1, hB.2.1, hB_sat'⟩).2.2
  have hfin : {M : HComp G | M ∈ res.comps ∧ M.isBad ∧ Saturates C' M}.Finite :=
    (List.finite_toSet res.comps).subset fun _ h => h.1
  have hlt : pccWeight res st.rescueGraph < pccWeight res C' := by
    rw [pccWeight_eq, pccWeight_eq]
    exact Set.ncard_lt_ncard hssub hfin
  have hle_max := pccWeight_le_maxPCCWeight res hC'_pcc
  rw [RescueState.rescueGraph_eq, st.max_weight] at hlt
  omega

/-- No vertex of a satellite element is adjacent in `G` to any vertex of an isolated bad
component. -/
theorem RescueState.not_adj_sat_isolatedBad [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res)
    {S Kc B : HComp G} {a w x y : V}
    (hsat : st.satMap S = some (Kc, a, w)) (hB : st.IsIsolatedBad B)
    (hx : x ∈ S.verts) (hy : y ∈ B.verts) : ¬G.Adj x y := by
  have hSB : S ≠ B := fun h => by rw [h, hB.2.2.1] at hsat; cases hsat
  exact st.not_adj_deg_le_one_isolatedBad (st.sat_mem_bad S Kc a w hsat).1 hB hx hy
    (st.ncard_neighborSet_sat_le_one hsat hx) hSB

/-- No `0`- or `1`-anchor of a center element is adjacent in `G` to any vertex of an isolated bad
component. -/
theorem RescueState.not_adj_anchor_isolatedBad [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res)
    {Kc B : HComp G} {a y : V}
    (hKc : st.IsCenter Kc) (hB : st.IsIsolatedBad B)
    (ha : a ∈ Kc.verts) (hdeg : st.anchorDeg Kc a ≤ 1) (hy : y ∈ B.verts) : ¬G.Adj a y := by
  have hKB : Kc ≠ B := fun h => st.not_isIsolatedBad_of_isCenter hKc (h ▸ hB)
  have hdeg' : (st.rescueGraph.neighborSet a).ncard ≤ 1 := by
    rw [st.ncard_neighborSet_nonSat_eq_anchorDeg hKc.1 hKc.2.1 ha]
    exact hdeg
  exact st.not_adj_deg_le_one_isolatedBad hKc.1 hB ha hy hdeg' hKB

/-- No edge of `G` connects two distinct isolated bad components. -/
theorem RescueState.not_adj_isolatedBad_isolatedBad [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res)
    {B₁ B₂ : HComp G} (h1 : st.IsIsolatedBad B₁) (h2 : st.IsIsolatedBad B₂) (hne : B₁ ≠ B₂)
    {x y : V} (hx : x ∈ B₁.verts) (hy : y ∈ B₂.verts) : ¬G.Adj x y := by
  have h0 := st.ncard_neighborSet_isolatedBad_eq_zero h1 hx
  exact st.not_adj_deg_le_one_isolatedBad h1.1 h2 hx hy (by omega) hne

/-- Constructing a `RescueState` from any minimal maximum-weight path-cycle cover `C` of `G₁`
(Step 2.3 + Lemmas 6–7). -/
theorem RescueState.exists_of_minimalMaxPCC [Finite V] {G : SimpleGraph V} (res : Phase1Result G)
    {C : SimpleGraph V} (hC : IsMinimalMaxPCC res C) :
    Nonempty (RescueState res) := by
  classical
  have hCmin := isMinimalMaxPCC_iff.mp hC
  have hCmax := isMaxWeightPCC_iff.mp hCmin.1
  have hCpcc := isPathCycleCover_iff.mp hCmax.1
  let Gm := contractedGraph res C
  -- For every component `T` of `(H + C)_m`, choose a canonical center `compCenter T ∈ T.supp`
  -- such that every other `S ∈ T.supp` is bad and connected to `compCenter T` at an anchor of
  -- `compCenter T`, and `¬(compCenter T).1.isTriangle`.
  have hcenter_spec : ∀ T : Gm.ConnectedComponent,
      ∃ Kc ∈ T.supp,
        (∀ S ∈ T.supp, S ≠ Kc →
          S.1.isBad ∧ ¬Kc.1.isTriangle ∧
          ∃ a ∈ Kc.1.verts, ∃ w ∈ S.1.verts, C.Adj a w ∧ Kc.1.IsAnchor a) := by
    intro T
    rcases lemma06_comp_structure res hC T with
      ⟨K, hT⟩ | ⟨K₁, K₂, hne, hT, hadj, hbad⟩ | ⟨Kc, hKc, hstar, _⟩
    · refine ⟨K, by rw [hT]; exact Set.mem_singleton K, fun S hS hSK => ?_⟩
      rw [hT, Set.mem_singleton_iff] at hS
      exact absurd hS hSK
    · obtain ⟨_, u, hu, v, hv, huv⟩ := hadj
      have hGuv : G.Adj u v := res.step21Graph_le (hCpcc.1 huv)
      have hK₁T : K₁ ∈ T.supp := by rw [hT]; exact Or.inl rfl
      have hK₂T : K₂ ∈ T.supp := by rw [hT]; exact Or.inr rfl
      by_cases h15 : K₁.1.isFivePath
      · have h2bad : K₂.1.isBad := hbad.resolve_left (fun h => HComp.isBad_iff.mp h h15)
        have h1ntri : ¬K₁.1.isTriangle := HComp.not_isTriangle_of_isFivePath h15
        have h1anc : K₁.1.IsAnchor u := HComp.isAnchor_of_isFivePath h15 hu
        refine ⟨K₁, hK₁T, fun S hS hSK => ?_⟩
        rw [hT, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
        have hSK₂ : S = K₂ := hS.resolve_left hSK
        subst hSK₂
        exact ⟨h2bad, h1ntri, u, hu, v, hv, huv, h1anc⟩
      · by_cases h25 : K₂.1.isFivePath
        · have h1bad : K₁.1.isBad := hbad.resolve_right (fun h => HComp.isBad_iff.mp h h25)
          have h2ntri : ¬K₂.1.isTriangle := HComp.not_isTriangle_of_isFivePath h25
          have h2anc : K₂.1.IsAnchor v := HComp.isAnchor_of_isFivePath h25 hv
          refine ⟨K₂, hK₂T, fun S hS hSK => ?_⟩
          rw [hT, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
          have hSK₁ : S = K₁ := hS.resolve_right hSK
          subst hSK₁
          exact ⟨h1bad, h2ntri, v, hv, u, hu, huv.symm, h2anc⟩
        · -- Both `K₁` and `K₂` are bad; Lemma 3(3) prevents either from being a triangle or
          -- attaching via a star satellite.
          have h1ntri : ¬K₁.1.isTriangle := fun ht =>
            h25 (HComp.isFivePath_of_isInternalNonMiddle
              (res.adj_starSat_or_triangle K₁.1 K₁.2 K₂.1 K₂.2
                (fun h => hne (Subtype.ext h)) u hu v hv hGuv (Or.inr ht))).1
          have h1anc : K₁.1.IsAnchor u := by
            by_contra hna
            have hss := K₁.1.isStarSatellite_of_not_isAnchor hu h1ntri hna
            exact h25 (HComp.isFivePath_of_isInternalNonMiddle
              (res.adj_starSat_or_triangle K₁.1 K₁.2 K₂.1 K₂.2
                (fun h => hne (Subtype.ext h)) u hu v hv hGuv (Or.inl hss))).1
          refine ⟨K₁, hK₁T, fun S hS hSK => ?_⟩
          rw [hT, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
          have hSK₂ : S = K₂ := hS.resolve_left hSK
          subst hSK₂
          exact ⟨HComp.isBad_iff.mpr h25, h1ntri, u, hu, v, hv, huv, h1anc⟩
    · refine ⟨Kc, hKc, fun S hS hSK => ?_⟩
      obtain ⟨hSbad, ⟨hne, a, ha, w, hw, haw⟩, _⟩ := hstar S hS hSK
      have hGaw : G.Adj a w := res.step21Graph_le (hCpcc.1 haw)
      have hntri : ¬Kc.1.isTriangle := fun ht =>
        HComp.isBad_iff.mp hSbad (HComp.isFivePath_of_isInternalNonMiddle
          (res.adj_starSat_or_triangle Kc.1 Kc.2 S.1 S.2
            (fun h => hne (Subtype.ext h)) a ha w hw hGaw (Or.inr ht))).1
      have hanc : Kc.1.IsAnchor a := by
        by_contra hna
        have hss := Kc.1.isStarSatellite_of_not_isAnchor ha hntri hna
        exact HComp.isBad_iff.mp hSbad (HComp.isFivePath_of_isInternalNonMiddle
          (res.adj_starSat_or_triangle Kc.1 Kc.2 S.1 S.2
            (fun h => hne (Subtype.ext h)) a ha w hw hGaw (Or.inl hss))).1
      exact ⟨hSbad, hntri, a, ha, w, hw, haw, hanc⟩
  choose compCenter hcenter_mem hcenter_sat using hcenter_spec
  -- Build `satMap` from `compCenter`.
  let satMap : HComp G → Option (HComp G × V × V) := fun S =>
    if hS : S ∈ res.comps then
      let T := Gm.connectedComponentMk ⟨S, hS⟩
      let Kc := compCenter T
      if hne : (⟨S, hS⟩ : HCompIdx res) ≠ Kc then
        have hSmemT : (⟨S, hS⟩ : HCompIdx res) ∈ T.supp := rfl
        have hspec := hcenter_sat T ⟨S, hS⟩ hSmemT hne
        let a := hspec.2.2.choose
        let w := hspec.2.2.choose_spec.2.choose
        some (Kc.1, a, w)
      else none
    else none
  have hsat_unpack : ∀ S Kc a w, satMap S = some (Kc, a, w) →
      ∃ hS : S ∈ res.comps,
        let T := Gm.connectedComponentMk ⟨S, hS⟩
        (⟨S, hS⟩ : HCompIdx res) ≠ compCenter T ∧
        Kc = (compCenter T).1 ∧
        S.isBad ∧ ¬Kc.isTriangle ∧
        a ∈ Kc.verts ∧ w ∈ S.verts ∧ C.Adj a w ∧ Kc.IsAnchor a := by
    intro S Kc a w h
    dsimp only [satMap] at h
    split_ifs at h with hS hne
    · injection h with hp
      have hKc : Kc = (compCenter (Gm.connectedComponentMk ⟨S, hS⟩)).1 :=
        (congrArg Prod.fst hp).symm
      have hSmemT : (⟨S, hS⟩ : HCompIdx res) ∈ (Gm.connectedComponentMk ⟨S, hS⟩).supp := rfl
      have hspec := hcenter_sat (Gm.connectedComponentMk ⟨S, hS⟩) ⟨S, hS⟩ hSmemT hne
      have ha_eq : a = hspec.2.2.choose := (congrArg (fun t => t.2.1) hp).symm
      have hw_eq : w = hspec.2.2.choose_spec.2.choose := (congrArg (fun t => t.2.2) hp).symm
      have ha_spec := hspec.2.2.choose_spec
      have hw_spec := ha_spec.2.choose_spec
      refine ⟨hS, hne, hKc, hspec.1, hKc ▸ hspec.2.1, ?_, ?_, ?_, ?_⟩
      · rw [ha_eq, hKc]; exact ha_spec.1
      · rw [hw_eq]; exact hw_spec.1
      · rw [ha_eq, hw_eq]; exact hw_spec.2.1
      · rw [ha_eq, hKc]; exact hw_spec.2.2
  have hcenter_none : ∀ T, satMap (compCenter T).1 = none := by
    intro T
    dsimp only [satMap]
    have hmem : (compCenter T).1 ∈ res.comps := (compCenter T).2
    have hTeq : Gm.connectedComponentMk ⟨(compCenter T).1, hmem⟩ = T := hcenter_mem T
    have hnotne : ¬((⟨(compCenter T).1, hmem⟩ : HCompIdx res) ≠
        compCenter (Gm.connectedComponentMk ⟨(compCenter T).1, hmem⟩)) :=
      not_not.mpr (Subtype.ext (by rw [hTeq]))
    simp only [hmem, ↓reduceDIte, hnotne]
  have hleC : rescueGraphOfSatMap satMap ≤ C := by
    intro u v ⟨_, S, Kc, a, w, hsat, h⟩
    obtain ⟨_, _, _, _, _, _, _, haw, _⟩ := hsat_unpack S Kc a w hsat
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact haw
    · exact haw.symm
  have hsat_iff_C : ∀ B ∈ res.comps, B.isBad →
      (Saturates (rescueGraphOfSatMap satMap) B ↔ Saturates C B) := by
    intro B hB _
    constructor
    · exact Saturates.mono hleC
    · intro hsatC
      obtain ⟨u, huB, v, huv⟩ := saturates_iff.mp hsatC
      -- `C.Adj u v` gives a neighbor of `B` in `Gm`, so `T.supp` has size ≥ 2.
      have hG1 := (res.step21Graph_adj_iff u v).mp (hCpcc.1 huv)
      obtain ⟨_, K₁, h1, K₂, h2, hne12, hu1, hv2, _⟩ := hG1
      have hBK₁ : B = K₁ := by
        by_contra hne
        exact Set.disjoint_left.mp (res.disjoint_comps hB h1 hne) huB hu1
      subst hBK₁
      let T := Gm.connectedComponentMk ⟨B, hB⟩
      have hK₂_adj : Gm.Adj ⟨B, hB⟩ ⟨K₂, h2⟩ :=
        ⟨fun h => hne12 (congrArg Subtype.val h), u, huB, v, hv2, huv⟩
      have hB_in : (⟨B, hB⟩ : HCompIdx res) ∈ T.supp := rfl
      have hK₂_in : (⟨K₂, h2⟩ : HCompIdx res) ∈ T.supp :=
        ConnectedComponent.sound hK₂_adj.symm.reachable
      by_cases hBc : (⟨B, hB⟩ : HCompIdx res) = compCenter T
      · -- `B` is the center of `T`; `K₂ ≠ B` is a satellite of `B`.
        have hK₂ne : (⟨K₂, h2⟩ : HCompIdx res) ≠ compCenter T := by
          rw [← hBc]; exact fun h => hne12 (congrArg Subtype.val h).symm
        have hTK₂ : Gm.connectedComponentMk ⟨K₂, h2⟩ = T := hK₂_in
        have hsatK₂ : ∃ a w, satMap K₂ = some (B, a, w) := by
          have hne_c : (⟨K₂, h2⟩ : HCompIdx res) ≠
              compCenter (Gm.connectedComponentMk ⟨K₂, h2⟩) := hTK₂.symm ▸ hK₂ne
          have hspec := hcenter_sat (Gm.connectedComponentMk ⟨K₂, h2⟩) ⟨K₂, h2⟩ rfl hne_c
          refine ⟨hspec.2.2.choose, hspec.2.2.choose_spec.2.choose, ?_⟩
          have hBeq : (compCenter (Gm.connectedComponentMk ⟨K₂, h2⟩)).1 = B := by rw [hTK₂, ← hBc]
          dsimp only [satMap]; simp only [h2, ↓reduceDIte, hBeq]
          split_ifs with hcond
          · rfl
          · exact absurd hne_c hcond
        obtain ⟨a, w, hsat'⟩ := hsatK₂
        obtain ⟨_, _, _, _, _, haB, _, haw, _⟩ := hsat_unpack K₂ B a w hsat'
        exact saturates_iff.mpr ⟨a, haB, w, haw.ne, K₂, B, a, w, hsat', Or.inl ⟨rfl, rfl⟩⟩
      · -- `B ≠ compCenter T`, so `B` itself is a satellite.
        have hspec := hcenter_sat T ⟨B, hB⟩ hB_in hBc
        have hsatB : satMap B = some ((compCenter T).1, hspec.2.2.choose,
            hspec.2.2.choose_spec.2.choose) := by
          dsimp only [satMap]; simp only [hB, ↓reduceDIte]
          split_ifs with hcond
          · rfl
          · exact absurd hBc hcond
        obtain ⟨_, _, _, _, _, _, hwB, haw, _⟩ := hsat_unpack B (compCenter T).1 _ _ hsatB
        exact saturates_iff.mpr ⟨_, hwB, _, haw.ne.symm, B, (compCenter T).1, _, _, hsatB,
          Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨{
    satMap := satMap
    sat_mem_bad := fun S Kc a w h => by
      obtain ⟨hS, _, _, hbad, _⟩ := hsat_unpack S Kc a w h; exact ⟨hS, hbad⟩
    center_valid := fun S Kc a w h => by
      obtain ⟨hS, hne, rfl, _, hntri, _⟩ := hsat_unpack S Kc a w h
      exact ⟨(compCenter _).2, fun heq => hne (Subtype.ext heq), hntri, hcenter_none _⟩
    edge_valid := fun S Kc a w h => by
      obtain ⟨_, _, _, _, _, _, hw, haw, hanc⟩ := hsat_unpack S Kc a w h
      exact ⟨hanc, hw, res.step21Graph_le (hCpcc.1 haw)⟩
    anchor_deg_le_two := fun Kc a => by
      let Sset : Set (HComp G) := {S : HComp G | ∃ w, satMap S = some (Kc, a, w)}
      have hfinS : Sset.Finite :=
        (List.finite_toSet res.comps).subset fun S ⟨w, h⟩ => (hsat_unpack S Kc a w h).1
      have : Finite Sset := hfinS.to_subtype
      choose fw hfw using (fun S : Sset => S.2)
      have hfw_inj : Function.Injective fw := by
        intro S₁ S₂ heq
        obtain ⟨hS₁, _, _, _, _, _, hw₁, _, _⟩ := hsat_unpack S₁.1 Kc a (fw S₁) (hfw S₁)
        obtain ⟨hS₂, _, _, _, _, _, hw₂, _, _⟩ := hsat_unpack S₂.1 Kc a (fw S₂) (hfw S₂)
        by_contra hne
        exact Set.disjoint_left.mp (res.disjoint_comps hS₁ hS₂ (fun h => hne (Subtype.ext h)))
          hw₁ (heq ▸ hw₂)
      have hsub : Set.range fw ⊆ C.neighborSet a := by
        rintro _ ⟨S, rfl⟩; exact (hsat_unpack S.1 Kc a (fw S) (hfw S)).2.2.2.2.2.2.2.1
      calc Sset.ncard = Nat.card Sset := (Nat.card_coe_set_eq Sset).symm
        _ = (Set.range fw).ncard := (Set.ncard_range_of_injective hfw_inj).symm
        _ ≤ (C.neighborSet a).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := hCpcc.2 a
    max_weight := by
      have hset :
          {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates (rescueGraphOfSatMap satMap) K} =
          {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C K} := by
        ext B; simp only [Set.mem_ofPred_eq]; constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hsat_iff_C B h1 h2).mp h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hsat_iff_C B h1 h2).mpr h3⟩
      rw [pccWeight_eq, hset, ← pccWeight_eq]; exact hCmax.2
  }⟩

/-- Existence of a `RescueState` for every Phase 1 result on a finite graph (combining Steps 2.1–2.3
and Lemmas 4–7). -/
theorem RescueState.exists [Finite V] {G : SimpleGraph V} (res : Phase1Result G) :
    Nonempty (RescueState res) := by
  obtain ⟨C, hC⟩ := exists_minimalMaxPCC res
  exact RescueState.exists_of_minimalMaxPCC res hC

end RescueStateAndLemma07

end Papers.arxiv_2304_12779
