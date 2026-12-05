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

public import Papers.arxiv_2309_06944.Claim7Smooth
public import Papers.arxiv_2309_06944.DoubleReduction
public import Papers.arxiv_2309_06944.FourCut4Cycle
public import Papers.arxiv_2309_06944.FourCutGeneral
public import Papers.arxiv_2309_06944.FourCutNotKlee
public import Papers.arxiv_2309_06944.ThreeCut

/-!
# Main Theorems and Corollaries

Assembly of the strong induction on vertex count and derivation of the main theorems and
corollaries of `arXiv:2309.06944` (*Three-cuts are a charm: acyclicity in 3-connected cubic
graphs*):

1. **Theorem 1.3** (`theorem_acyclic2`): every finite cyclically 3-edge-connected cubic graph that
   is not a Klee-graph satisfies `HasCircuitHitting` — for every edge `e` and every collection `𝒞`
   of pairwise vertex-disjoint circuits, there exists a perfect matching `M` containing `e` that
   intersects every circuit in `𝒞`.
2. **Theorem 1.2** (`theorem_acyclic`, `theorem_acyclic_subgraph`): equivalently, for every edge
   `e` and every `1^+`-factor `F`, there exists a perfect matching `M` containing `e` such that
   `G \ (F ∪ M)` is acyclic (stated both for `IsPerfectMatchingSet` and for Mathlib's
   `SimpleGraph.Subgraph.IsPerfectMatching`).
3. **Corollary 3.1** (`cor_3ec_collection`): for every finite cyclically 3-edge-connected cubic
   graph `G` (including Klee-graphs) and every collection `𝒞` of pairwise vertex-disjoint circuits,
   there exists a perfect matching intersecting every circuit in `𝒞`.
4. **Corollary 3.2** (`cor_3ec_two_perfectMatchings_acyclic`): for every finite cyclically
   3-edge-connected cubic graph `G` and every perfect matching `M₁`, there exists a perfect
   matching `M₂` such that `G \ (M₁ ∪ M₂)` is acyclic.
5. **Non-vacuity witnesses** (`petersenGraph_satisfies_main_hypotheses`,
   `completeBipartiteGraph_fin3_satisfies_main_hypotheses`): concrete intended-domain graphs
   jointly satisfying all hypotheses of Theorems 1.2 and 1.3.

## Main declarations
- `theorem_acyclic2`
- `theorem_acyclic`, `theorem_acyclic_subgraph`
- `cor_3ec_collection`
- `cor_3ec_two_perfectMatchings_acyclic`
- `petersenGraph_satisfies_main_hypotheses`
- `completeBipartiteGraph_fin3_satisfies_main_hypotheses`

## Source correspondence
In `Manuscript.tex`:
- Section 1 (, lines 79–81): `theorem_acyclic`,
  `theorem_acyclic_subgraph`.
- Section 1 & Section 3 (, lines 93–95, 194–554): `theorem_acyclic2`.
- Section 3 (, lines 558–560): `cor_3ec_collection`.
- Section 3 (unlabelled Corollary, lines 562–564): `cor_3ec_two_perfectMatchings_acyclic`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Inductive Assembly Helpers -/

section AssemblyHelpers

universe u

variable {V : Type u}

private lemma exists_third_nbr {G : SimpleGraph V} (hG : IsCubic G) {u a b : V}
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∃ c : V, G.Adj u c ∧ a ≠ c ∧ b ≠ c ∧ G.neighborSet u = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := hG.exists_three_neighbors u
  have ha : a ∈ ({x, y, z} : Set V) := by rw [← hN]; exact hua
  have hb : b ∈ ({x, y, z} : Set V) := by rw [← hN]; exact hub
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨z, by rw [← mem_neighborSet, hN]; simp, hxz, hyz, hN⟩
  · exact ⟨y, by rw [← mem_neighborSet, hN]; simp, hxy, hyz.symm,
      hN.trans (by ext w; simp; tauto)⟩
  · exact ⟨z, by rw [← mem_neighborSet, hN]; simp, hyz, hxz, hN.trans (by ext w; simp; tauto)⟩
  · exact (hab rfl).elim
  · exact ⟨x, by rw [← mem_neighborSet, hN]; simp, hxy.symm, hxz.symm,
      hN.trans (by ext w; simp; tauto)⟩
  · exact ⟨y, by rw [← mem_neighborSet, hN]; simp, hyz.symm, hxy,
      hN.trans (by ext w; simp; tauto)⟩
  · exact ⟨x, by rw [← mem_neighborSet, hN]; simp, hxz.symm, hxy.symm,
      hN.trans (by ext w; simp; tauto)⟩
  · exact (hab rfl).elim

private lemma exists_two_other_nbrs {G : SimpleGraph V} (hG : IsCubic G) {u a : V}
    (hua : G.Adj u a) :
    ∃ b c : V, G.Adj u b ∧ G.Adj u c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborSet u = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := hG.exists_three_neighbors u
  have ha : a ∈ ({x, y, z} : Set V) := by rw [← hN]; exact hua
  rcases ha with rfl | rfl | rfl
  · exact ⟨y, z, by rw [← mem_neighborSet, hN]; simp, by rw [← mem_neighborSet, hN]; simp,
      hxy, hxz, hyz, hN⟩
  · exact ⟨x, z, by rw [← mem_neighborSet, hN]; simp, by rw [← mem_neighborSet, hN]; simp,
      hxy.symm, hyz, hxz, hN.trans (by ext w; simp; tauto)⟩
  · exact ⟨x, y, by rw [← mem_neighborSet, hN]; simp, by rw [← mem_neighborSet, hN]; simp,
      hxz.symm, hyz.symm, hxy, hN.trans (by ext w; simp; tauto)⟩

private lemma triple_swap_23 {α : Type*} (a b c : α) : ({a, b, c} : Set α) = {a, c, b} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact or_congr_right or_comm

private lemma exists_isCyclicEdgeCut_eq_of_not_cyc_succ [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h8 : 8 ≤ Fintype.card V) {k : ℕ} (hk : k = 3 ∨ k = 4)
    (hge : IsCyclicallyEdgeConnected G k) (hnot : ¬ IsCyclicallyEdgeConnected G (k + 1)) :
    ∃ S : Set V, IsCyclicEdgeCut G S ∧ (edgeCut G S).ncard = k := by
  classical
  have hlt : cyclicEdgeConnectivity G < (k : ℤ) + 1 := by
    rw [isCyclicallyEdgeConnected_iff_le] at hnot; omega
  have hex : ∃ S : Set V, IsCyclicEdgeCut G S := by
    by_contra hno
    have hconn := cyclicEdgeConnectivity_eq_edge_sub_vert_add_one hno
    have h2E : 2 * G.edgeSet.ncard = 3 * Fintype.card V := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]; exact hG.two_mul_card_edgeFinset
    omega
  have hne : {m : ℕ | ∃ S : Set V, IsCyclicEdgeCut G S ∧ (edgeCut G S).ncard = m}.Nonempty :=
    let ⟨S, hS⟩ := hex; ⟨_, S, hS, rfl⟩
  have hmem := Nat.sInf_mem hne
  have hconn := cyclicEdgeConnectivity_eq_sInf hex
  obtain ⟨S, hS, hcard⟩ := hmem
  have hge' : (k : ℤ) ≤ cyclicEdgeConnectivity G := hge
  exact ⟨S, hS, by omega⟩

private lemma exists_cycle_verts_subset_of_not_isAcyclic {G : SimpleGraph V} {T : Set V}
    (hna : ¬ (G.induce T).IsAcyclic) :
    ∃ C : SimpleCycle G, cycleVerts C ⊆ T := by
  obtain ⟨x, c, hc⟩ : ∃ x : {z : V // z ∈ T}, ∃ c : (G.induce T).Walk x x, c.IsCycle := by
    by_contra! hno; exact hna fun {x} c hc ↦ hno x c hc
  refine ⟨SimpleCycle.ofWalk (c.map (Embedding.induce T).toHom)
    (hc.map Subtype.val_injective), fun z ⟨e, he, hze⟩ ↦ ?_⟩
  rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map] at he
  obtain ⟨f, _, rfl⟩ := he
  induction f using Sym2.inductionOn with
  | _ p q => rcases Sym2.mem_iff.mp hze with rfl | rfl <;> exact Subtype.prop _

private lemma isKleeGraph_of_isCubic_card_four [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : Fintype.card V = 4) : IsKleeGraph G := by
  classical
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
  have hadj_top : ∀ u v : V, G.Adj u v ↔ u ≠ v := fun u v ↦ by
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have hsub : G.neighborSet u ⊆ ({u} : Set V)ᶜ := fun w hw hwu ↦ G.loopless.irrefl u (hwu ▸ hw)
    have heq : G.neighborSet u = ({u} : Set V)ᶜ :=
      Set.eq_of_subset_of_ncard_le hsub (by
        have hsum := ncard_add_ncard_compl ({u} : Set V)
        rw [Set.ncard_singleton] at hsum
        rw [hG.ncard_neighborSet u]; omega)
        (Set.toFinite _)
    rw [← mem_neighborSet, heq]; exact hne.symm
  let iso : G ≃g (⊤ : SimpleGraph (Fin 4)) :=
    { toEquiv := e, map_rel_iff' := fun {a b} ↦ by
        simp only [top_adj, ne_eq, e.injective.eq_iff]; exact (hadj_top a b).symm }
  exact (iso_isKleeGraph_iff iso).mpr isKleeGraph_top_fin4

private lemma not_isKleeGraph_contractThreeCut_of_triangle [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (hnotK : ¬ IsKleeGraph G) {T : SimpleCycle G}
    {v' : Fin 3 → {x : V // x ∈ (cycleVerts T)ᶜ}} {v'' : Fin 3 → {x : V // x ∈ cycleVerts T}}
    (hv'_inj : Function.Injective v') (hv''_inj : Function.Injective v'')
    (hv''_surj : Function.Surjective v'')
    (hv''_adj : ∀ i j : Fin 3, i ≠ j → G.Adj (v'' i).1 (v'' j).1)
    (hv'v''_adj : ∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1)
    [Fintype ({x : V // x ∈ (cycleVerts T)ᶜ} ⊕ Unit)] :
    ¬ IsKleeGraph (contractThreeCut G (cycleVerts T)ᶜ v') := by
  classical
  intro hK'
  have htw_disj : ∀ i j : Fin 3, (v'' i).1 ≠ (v' j).1 := fun i j h ↦ (v' j).2 (h ▸ (v'' i).2)
  have ht_nbr : ∀ i : Fin 3, G.neighborSet (v'' i).1 =
      {(v'' (i + 1)).1, (v'' (i + 2)).1, (v' i).1} := fun i ↦ by
    have hsub : ({(v'' (i + 1)).1, (v'' (i + 2)).1, (v' i).1} : Set V) ⊆
        G.neighborSet (v'' i).1 := by
      rintro z (rfl | rfl | rfl)
      · exact hv''_adj i (i + 1) (by fin_cases i <;> decide)
      · exact hv''_adj i (i + 2) (by fin_cases i <;> decide)
      · exact (hv'v''_adj i).symm
    have hne1 : (v'' (i + 1)).1 ≠ (v'' (i + 2)).1 := fun h ↦ by
      have := hv''_inj (Subtype.ext h); fin_cases i <;> simp_all
    have h3 : ({(v'' (i + 1)).1, (v'' (i + 2)).1, (v' i).1} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne1, htw_disj]),
        Set.ncard_insert_of_notMem (by simp [htw_disj]), Set.ncard_singleton]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [h3, hG.ncard_neighborSet])
      (hG.neighborSet_finite (v'' i).1)).symm
  let G' := contractThreeCut G (cycleVerts T)ᶜ v'
  let nbr : Fin 3 → {x : V // x ∈ (cycleVerts T)ᶜ} ⊕ Unit := fun i ↦ Sum.inl (v' i)
  have hnbr_inj : Function.Injective nbr := Sum.inl_injective.comp hv'_inj
  have hN' : G'.neighborSet (Sum.inr ()) = Set.range nbr := by
    ext z; rcases z with x | ⟨⟩
    · simp [G', nbr]
    · simp [G', nbr]
  let idx : {x : V // x ∈ cycleVerts T} → Fin 3 := fun x ↦ (hv''_surj x).choose
  have hidx_val : ∀ x : {z : V // z ∈ cycleVerts T}, v'' (idx x) = x :=
    fun x ↦ (hv''_surj x).choose_spec
  have hidx_v'' : ∀ i : Fin 3, idx (v'' i) = i := fun i ↦ hv''_inj (hidx_val (v'' i))
  let eqv : V ≃ ({z : {x : V // x ∈ (cycleVerts T)ᶜ} ⊕ Unit // z ≠ Sum.inr ()} ⊕ Fin 3) :=
    { toFun := fun z ↦ if hz : z ∈ cycleVerts T then Sum.inr (idx ⟨z, hz⟩)
        else Sum.inl ⟨Sum.inl ⟨z, hz⟩, by simp⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨Sum.inl x, _⟩ => x.1
        | Sum.inl ⟨Sum.inr (), h⟩ => (h rfl).elim
        | Sum.inr i => (v'' i).1
      left_inv := fun z ↦ by
        by_cases hz : z ∈ cycleVerts T
        · simp only [hz, ↓reduceDIte]
          exact congrArg Subtype.val (hidx_val ⟨z, hz⟩)
        · simp [hz]
      right_inv := fun s ↦ by
        rcases s with ⟨x | ⟨⟩, hx⟩ | i
        · have hxT : x.1 ∉ cycleVerts T := x.2
          simp [hxT]
        · exact (hx rfl).elim
        · have hiT : (v'' i).1 ∈ cycleVerts T := (v'' i).2
          simp only [hiT, ↓reduceDIte, Sum.inr.injEq]
          exact hidx_v'' i }
  have hmix : ∀ (i : Fin 3) {z : V} (hz : z ∉ cycleVerts T), G.Adj (v'' i).1 z ↔ z = (v' i).1 :=
    fun i z hz ↦ by
      rw [← mem_neighborSet, ht_nbr i]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ (hz (h1 ▸ (v'' _).2)).elim)
          (fun h2 ↦ h2.elim (fun h3 ↦ (hz (h3 ▸ (v'' _).2)).elim) id),
        fun h ↦ Or.inr (Or.inr h)⟩
  have hφ : G ≃g expandVertex G' (Sum.inr ()) nbr :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by
        by_cases ha : a ∈ cycleVerts T <;> by_cases hb : b ∈ cycleVerts T
        · simp only [eqv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, expandVertex_adj_inr_inr]
          have ha' : (v'' (idx ⟨a, ha⟩)).1 = a := congrArg Subtype.val (hidx_val ⟨a, ha⟩)
          have hb' : (v'' (idx ⟨b, hb⟩)).1 = b := congrArg Subtype.val (hidx_val ⟨b, hb⟩)
          refine ⟨fun h ↦ ?_, fun h heq ↦ G.loopless.irrefl b ?_⟩
          · rw [← ha', ← hb']; exact hv''_adj _ _ h
          · rw [← ha', heq, hb'] at h; exact h
        · simp only [eqv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, expandVertex_adj_inr_inl, nbr,
            Sum.inl.injEq, Subtype.ext_iff]
          have ha' : (v'' (idx ⟨a, ha⟩)).1 = a := congrArg Subtype.val (hidx_val ⟨a, ha⟩)
          have hm := (hmix (idx ⟨a, ha⟩) hb).symm
          rwa [ha'] at hm
        · simp only [eqv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, expandVertex_adj_inl_inr, nbr,
            Sum.inl.injEq, Subtype.ext_iff]
          have hb' : (v'' (idx ⟨b, hb⟩)).1 = b := congrArg Subtype.val (hidx_val ⟨b, hb⟩)
          have hm := (hmix (idx ⟨b, hb⟩) ha).symm
          rw [hb', G.adj_comm] at hm; exact hm
        · simp only [eqv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, expandVertex_adj_inl_inl]
          rfl }
  exact hnotK (hK'.expand ⟨Sum.inr (), nbr, hnbr_inj, hN', ⟨hφ⟩⟩)

private lemma hasCircuitHitting_of_cyc3_step [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3) (hnotK : ¬ IsKleeGraph G)
    (h8 : 8 ≤ Fintype.card V) (hnot4 : ¬ IsCyclicallyEdgeConnected G 4)
    (hIH : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsCubic H → IsCyclicallyEdgeConnected H 3 →
      ¬ IsKleeGraph H → HasCircuitHitting H) :
    HasCircuitHitting G := by
  classical
  by_cases htri : ∃ T : SimpleCycle G, T.length = 3
  · obtain ⟨T, hT⟩ := htri
    obtain ⟨v', v'', hv'_inj, hv''_inj, hv''_surj, hv''_adj, hadj, hcut, _⟩ :=
      hG.exists_triangle_threeCut_endpoints h3 (by omega) hT
    let w'' : Fin 3 → {x : V // x ∈ (cycleVerts T)ᶜᶜ} := fun i ↦ ⟨(v'' i).1, not_not.mpr (v'' i).2⟩
    have hadj_w : ∀ i : Fin 3, G.Adj (v' i).1 (w'' i).1 := hadj
    have hcut_w : edgeCut G (cycleVerts T)ᶜ = {e | ∃ i : Fin 3, e = s((v' i).1, (w'' i).1)} := hcut
    have hTc_card : (cycleVerts T)ᶜᶜ.ncard = 3 := by
      rw [compl_compl, card_verts_eq_length, hT]
    have hlt : Fintype.card ({x : V // x ∈ (cycleVerts T)ᶜ} ⊕ Unit) < Fintype.card V :=
      card_contractThreeCut_lt (by omega)
    have hHit' := hIH _ (contractThreeCut G (cycleVerts T)ᶜ v') hlt
      (hG.contractThreeCut_isCubic hv'_inj hadj_w hcut_w)
      (hG.isCyclicallyEdgeConnected_three_contractThreeCut h3 hv'_inj hadj_w hcut_w)
      (not_isKleeGraph_contractThreeCut_of_triangle hG hnotK hv'_inj hv''_inj hv''_surj
        hv''_adj hadj)
    exact hG.hasCircuitHitting_of_triangle_contraction hT hv'_inj hv''_inj hv''_surj hadj hcut hHit'
  · push Not at htri
    obtain ⟨S, hS, hcut3⟩ := exists_isCyclicEdgeCut_eq_of_not_cyc_succ hG h8 (Or.inl rfl) h3 hnot4
    have hthree : ∀ T : Set V, ¬ (G.induce T).IsAcyclic → 3 ≤ T.ncard := fun T hna ↦ by
      obtain ⟨C, hCT⟩ := exists_cycle_verts_subset_of_not_isAcyclic hna
      have hle := Set.ncard_le_ncard hCT (Set.toFinite T)
      rw [card_verts_eq_length] at hle
      exact le_trans C.three_le_length hle
    have hS3 : 3 ≤ S.ncard := hthree S hS.1
    have hSc3 : 3 ≤ Sᶜ.ncard := hthree Sᶜ hS.2
    obtain ⟨v', v'', hv'_inj, hv''_inj, hadj, hcut⟩ :=
      hG.exists_threeCut_endpoints h3 (by omega) (by omega) hcut3
    have hHit' : HasCircuitHitting (contractThreeCut G S v') := by
      have h6' := hG.six_le_card_contractThreeCut_of_triangleFree htri hS.1 hv'_inj hadj hcut
      exact hIH _ _ (card_contractThreeCut_lt hSc3)
        (hG.contractThreeCut_isCubic hv'_inj hadj hcut)
        (hG.isCyclicallyEdgeConnected_three_contractThreeCut h3 hv'_inj hadj hcut)
        (fun hK' ↦ contractThreeCut_not_two_disjoint_triangles_of_triangleFree htri v'
          (hK'.two_le_card_triangles_and_disjoint h6'))
    have hHit'' : HasCircuitHitting (contractThreeCut G Sᶜ v'') := by
      let u' : Fin 3 → {x : V // x ∈ Sᶜᶜ} := fun i ↦ ⟨(v' i).1, not_not.mpr (v' i).2⟩
      have hcut_c : edgeCut G Sᶜ = {e | ∃ i : Fin 3, e = s((v'' i).1, (u' i).1)} := by
        rw [edgeCut_compl, hcut]; ext f; simp [u', Sym2.eq_swap]
      have hadj_c : ∀ i : Fin 3, G.Adj (v'' i).1 (u' i).1 := fun i ↦ (hadj i).symm
      have h6'' := hG.six_le_card_contractThreeCut_of_triangleFree htri hS.2 hv''_inj hadj_c hcut_c
      exact hIH _ _ (card_contractThreeCut_lt (by rwa [compl_compl]))
        (hG.contractThreeCut_isCubic hv''_inj hadj_c hcut_c)
        (hG.isCyclicallyEdgeConnected_three_contractThreeCut h3 hv''_inj hadj_c hcut_c)
        (fun hK'' ↦ contractThreeCut_not_two_disjoint_triangles_of_triangleFree htri v''
          (hK''.two_le_card_triangles_and_disjoint h6''))
    exact hG.hasCircuitHitting_of_threeCut_of_sides hv'_inj hv''_inj hadj hcut hHit' hHit''

private lemma hasCircuitHitting_of_cyc4_step [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    (hnotL : ¬ IsLadder G) (hnotML : ¬ IsMobiusLadder G) (hnotQL : ¬ IsQuasiLadder G)
    (hnot5 : ¬ IsCyclicallyEdgeConnected G 5)
    (hIH : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsCubic H → IsCyclicallyEdgeConnected H 3 →
      ¬ IsKleeGraph H → HasCircuitHitting H) :
    HasCircuitHitting G := by
  classical
  by_cases hc4 : ∃ C : SimpleCycle G, C.length = 4
  · obtain ⟨C, hC⟩ := hc4
    obtain ⟨v'', v', hv''_bij, hv'_inj, hC_adj, hC_edges, hadj, hcut, hcut4, hcyc⟩ :=
      exists_fourCycle_cut_setup hG h4 h8 hC
    let w'' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜᶜ} := fun i ↦ ⟨(v'' i).1, not_not.mpr (v'' i).2⟩
    have hadj_w : ∀ i : Fin 4, G.Adj (v' i).1 (w'' i).1 := hadj
    have hcut_w : edgeCut G (cycleVerts C)ᶜ = {e | ∃ i : Fin 4, e = s((v' i).1, (w'' i).1)} := hcut
    have hlt : Fintype.card ({x : V // x ∈ (cycleVerts C)ᶜ} ⊕ Bool) < Fintype.card V := by
      have hcc : (cycleVerts C)ᶜᶜ.ncard = 4 := by rw [compl_compl, card_verts_eq_length, hC]
      exact fourCutGlue_card_lt (cycleVerts C)ᶜ (by omega)
    exact hG.hasCircuitHitting_of_fourCycle h4 h8 hC hv''_bij hv'_inj hC_adj hC_edges hadj hcut
      fun a b c d hab hac had hbc hbd hcd hcov ↦
        hIH _ (fourCutGlue G (cycleVerts C)ᶜ a b c d) hlt
          (hG.fourCutGlue_isCubic hv'_inj hcut_w hadj_w hab hac had hbc hbd hcd hcov)
          (hG.isCyclicallyEdgeConnected_three_fourCutGlue h4 hcyc hcut4 hv'_inj hcut_w hadj_w
            hab hac had hbc hbd hcd hcov)
          (fourCutGlue_not_isKleeGraph_of_fourCycle hG h4 h8 hnotL hnotML hnotQL hC hv''_bij
            hadj hac had hbc hbd hcov)
  · push Not at hc4
    have htri := hG.no_triangle_of_isCyclicallyEdgeConnected_four (by omega) h4
    obtain ⟨S, hS, hcut4⟩ := exists_isCyclicEdgeCut_eq_of_not_cyc_succ hG h8 (Or.inr rfl) h4 hnot5
    obtain ⟨hS6, hSc6⟩ := hG.six_le_ncard_of_isCyclicEdgeCut_eq_four h4 hc4 hS hcut4
    obtain ⟨v', v'', hv'_inj, hv''_inj, hcut, hadj⟩ :=
      hG.exists_four_cut_edges_of_isCyclicEdgeCut h4 hS hcut4
    have hHit' : ∀ (a b c d : {x : V // x ∈ S}),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ u, (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) →
        HasCircuitHitting (fourCutGlue G S a b c d) :=
      fun a b c d hab hac had hbc hbd hcd hcov ↦
        hIH _ (fourCutGlue G S a b c d) (fourCutGlue_card_lt S (by omega))
          (hG.fourCutGlue_isCubic hv'_inj hcut hadj hab hac had hbc hbd hcd hcov)
          (hG.isCyclicallyEdgeConnected_three_fourCutGlue h4 hS hcut4 hv'_inj hcut hadj
            hab hac had hbc hbd hcd hcov)
          (fourCutGlue_not_isKleeGraph_of_no_fourCycle htri hc4 (by omega) hac had hbc hbd)
    have hHit'' : ∀ (a b c d : {x : V // x ∈ Sᶜ}),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ u, (∃ i : Fin 4, u = v'' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) →
        HasCircuitHitting (fourCutGlue G Sᶜ a b c d) := by
      let u' : Fin 4 → {x : V // x ∈ Sᶜᶜ} := fun i ↦ ⟨(v' i).1, not_not.mpr (v' i).2⟩
      have hcut_c : edgeCut G Sᶜ = {e | ∃ i : Fin 4, e = s((v'' i).1, (u' i).1)} := by
        rw [edgeCut_compl, hcut]; ext f; simp [u', Sym2.eq_swap]
      have hadj_c : ∀ i : Fin 4, G.Adj (v'' i).1 (u' i).1 := fun i ↦ (hadj i).symm
      exact fun a b c d hab hac had hbc hbd hcd hcov ↦
        hIH _ (fourCutGlue G Sᶜ a b c d) (fourCutGlue_card_lt Sᶜ (by rw [compl_compl]; omega))
          (hG.fourCutGlue_isCubic hv''_inj hcut_c hadj_c hab hac had hbc hbd hcd hcov)
          (hG.isCyclicallyEdgeConnected_three_fourCutGlue h4 hS.compl
            (by rwa [edgeCut_compl]) hv''_inj hcut_c hadj_c hab hac had hbc hbd hcd hcov)
          (fourCutGlue_not_isKleeGraph_of_no_fourCycle htri hc4 (by omega) hac had hbc hbd)
    exact hG.hasCircuitHitting_of_cyclicFourCut_of_no_fourCycle hv'_inj hv''_inj hcut hadj
      hHit' hHit''

private lemma hasCircuitHitting_of_cyc5_step [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    (hnotPet : ¬ Nonempty (G ≃g petersenGraph))
    (hIH : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsCubic H → IsCyclicallyEdgeConnected H 3 →
      ¬ IsKleeGraph H → HasCircuitHitting H) :
    HasCircuitHitting G := by
  classical
  intro e he
  induction e using Sym2.inductionOn with
  | _ α α' =>
    have he' : G.Adj α α' := he
    intro 𝒞₀ h𝒞₀
    by_contra hfail₀
    let 𝒞 : Set (SimpleCycle G) := {C ∈ 𝒞₀ | s(α, α') ∉ C.edges}
    have h𝒞 : IsDisjointCircuitCollection G 𝒞 := fun _ h₁ _ h₂ hne ↦ h𝒞₀ h₁.1 h₂.1 hne
    have hfail : ¬ ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
        ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := fun ⟨M, hM, heM, hhit⟩ ↦
      hfail₀ ⟨M, hM, heM, fun C hC ↦
        if h : s(α, α') ∈ C.edges then ⟨s(α, α'), heM, h⟩ else hhit C ⟨hC, h⟩⟩
    have hlt2 : ∀ {u v : V}, G.Adj u v → Fintype.card {x : V // x ≠ u ∧ x ≠ v} < Fintype.card V :=
      fun {u v} huv ↦ (edgeReduce_card huv.ne).symm ▸
        Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨u⟩) Nat.zero_lt_two
    have hno2 : ∀ f (hf : f ∈ G.edgeSet),
        G.lineGraph.edist ⟨s(α, α'), he'⟩ ⟨f, hf⟩ = 2 → ∀ C ∈ 𝒞, f ∉ C.edges := by
      intro f hf hdist C_f hC_f hfC
      obtain ⟨a, a', u, v, haeq, hfeq, hau, _, hu_ne_a', hv_ne_a, hv_ne_a'⟩ :=
        edge_dist_two_decomp (show s(α, α') ∈ G.edgeSet from he') hf hdist
      have haa' : G.Adj a a' := (mem_edgeSet G).mp (haeq ▸ (show s(α, α') ∈ G.edgeSet from he'))
      have huv : G.Adj u v := (mem_edgeSet G).mp (hfeq ▸ hf)
      have huvC : s(u, v) ∈ C_f.edges := hfeq ▸ hfC
      obtain ⟨γ, _, _, _, hNu⟩ := exists_third_nbr hG huv hau.symm hv_ne_a
      obtain ⟨β₀, δ₀, _, _, _, _, _, hNv₀⟩ := exists_two_other_nbrs hG huv.symm
      have hsame_ex : ∃ β δ : V, G.neighborSet v = {u, β, δ} ∧
          (s(u, a) ∈ C_f.edges ↔ s(v, β) ∈ C_f.edges) := by
        by_cases h1 : s(u, a) ∈ C_f.edges ↔ s(v, β₀) ∈ C_f.edges
        · exact ⟨β₀, δ₀, hNv₀, h1⟩
        · refine ⟨δ₀, β₀, hNv₀.trans (triple_swap_23 _ _ _), ?_⟩
          have hv2 := incident_cycle_edges_two_of_cubic hG hNv₀
            ⟨s(u, v), huvC, Sym2.mem_mk_right _ _⟩
          have hv_xor : s(v, β₀) ∈ C_f.edges ↔ s(v, δ₀) ∉ C_f.edges := by
            have hvuC : s(v, u) ∈ C_f.edges := Sym2.eq_swap ▸ huvC
            rcases hv2 with ⟨_, hβ, hδ⟩ | ⟨_, hδ, hβ⟩ | ⟨_, _, hvu⟩
            · exact ⟨fun _ ↦ hδ, fun _ ↦ hβ⟩
            · exact ⟨fun h ↦ (hβ h).elim, fun h ↦ (h hδ).elim⟩
            · exact (hvu hvuC).elim
          tauto
      obtain ⟨β, δ, hNv, hsame⟩ := hsame_ex
      have hNv' : G.neighborSet v = {u, δ, β} := hNv.trans (triple_swap_23 _ _ _)
      have hHitM : ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(a, a') ∈ M ∧
          ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
        rcases edgeReduce_alt_not_isKleeGraph hG h5 hnotPet huv hNu hNv with hnotK1 | hnotK2
        · have hHit1 := hIH _ (edgeReduce G u v a β γ δ) (hlt2 huv)
            (edgeReduce_isCubic hG h5 huv hNu hNv)
            (edgeReduce_isCyclicallyEdgeConnected_three hG h5 huv hNu hNv) hnotK1
          exact claim4_hit_of_not_isKlee_same hG h5 huv hNu hNv haa' hu_ne_a'.symm hv_ne_a'.symm
            h𝒞 hC_f huvC hsame hHit1
        · have hHit2 := hIH _ (edgeReduce G u v a δ γ β) (hlt2 huv)
            (edgeReduce_isCubic hG h5 huv hNu hNv')
            (edgeReduce_isCyclicallyEdgeConnected_three hG h5 huv hNu hNv') hnotK2
          exact claim4_hit_of_not_isKlee_cross hG h5 huv hNu hNv haa' hu_ne_a'.symm hv_ne_a'.symm
            h𝒞 hC_f huvC hsame hHit2
      exact hfail (haeq ▸ hHitM)
    have htrav : ∀ a p q : V, a ∈ s(α, α') → G.Adj a p → G.Adj p q →
        p ∉ s(α, α') → q ∉ s(α, α') → ∃ C ∈ 𝒞, q ∈ cycleVerts C := by
      intro a p q ha hap hpq hp hq
      have ha_cases : ∃ a' : V, s(α, α') = s(a, a') ∧ G.Adj a a' ∧ a' ≠ p ∧ a' ≠ q := by
        rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact ⟨α', rfl, he', fun h ↦ hp (by simp [h]), fun h ↦ hq (by simp [h])⟩
        · exact ⟨α, Sym2.eq_swap, he'.symm, fun h ↦ hp (by simp [h]), fun h ↦ hq (by simp [h])⟩
      obtain ⟨a', haeq, haa', ha'_ne_p, ha'_ne_q⟩ := ha_cases
      have hqa : q ≠ a := fun h ↦ hq (haeq ▸ h ▸ Sym2.mem_mk_left _ _)
      obtain ⟨γ, _, _, _, hNp⟩ := exists_third_nbr hG hpq hap.symm hqa
      obtain ⟨β, δ, _, _, _, _, _, hNq⟩ := exists_two_other_nbrs hG hpq.symm
      have hNq' : G.neighborSet q = {p, δ, β} := hNq.trans (triple_swap_23 _ _ _)
      have hHitAlt : HasCircuitHitting (edgeReduce G p q a β γ δ) ∨
          HasCircuitHitting (edgeReduce G p q a δ γ β) := by
        rcases edgeReduce_alt_not_isKleeGraph hG h5 hnotPet hpq hNp hNq with h1 | h2
        · exact Or.inl (hIH _ _ (hlt2 hpq) (edgeReduce_isCubic hG h5 hpq hNp hNq)
            (edgeReduce_isCyclicallyEdgeConnected_three hG h5 hpq hNp hNq) h1)
        · exact Or.inr (hIH _ _ (hlt2 hpq) (edgeReduce_isCubic hG h5 hpq hNp hNq')
            (edgeReduce_isCyclicallyEdgeConnected_three hG h5 hpq hNp hNq') h2)
      have hno2_a : ∀ f (hf : f ∈ G.edgeSet),
          G.lineGraph.edist ⟨s(a, a'), haa'⟩ ⟨f, hf⟩ = 2 → ∀ C ∈ 𝒞, f ∉ C.edges :=
        fun f hf hd ↦ hno2 f hf (by convert hd using 2; exact Subtype.ext haeq)
      obtain ⟨C, hC, hqβ, _⟩ := claim5_vert_traversed_and_edges hG h5 hpq hNp hNq haa'
        ha'_ne_p ha'_ne_q h𝒞 hno2_a (haeq ▸ hfail) hHitAlt
      exact ⟨C, hC, s(q, β), hqβ, Sym2.mem_mk_left _ _⟩
    obtain ⟨u, _, hαu, _, hα'_ne_u, _, _, _⟩ := exists_two_other_nbrs hG he'
    obtain ⟨v, γ, huv, huγ, hα_ne_v, hα_ne_γ, hv_ne_γ, hNu'⟩ := exists_two_other_nbrs hG hαu.symm
    have hNu : G.neighborSet u = {v, α, γ} := hNu'.trans (by ext z; simp; tauto)
    obtain ⟨β, δ, _, _, _, _, _, hNv⟩ := exists_two_other_nbrs hG huv.symm
    have hNv' : G.neighborSet v = {u, δ, β} := hNv.trans (triple_swap_23 _ _ _)
    have hnoLe2 := hG.no_edge_dist_le_two_of_no_edge_dist_two h5 he' hno2
    have hα'_ne_v : α' ≠ v := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 hαu huv (h ▸ he')
    have hα'_ne_γ : α' ≠ γ := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 hαu huγ (h ▸ he')
    have hHitAlt : HasCircuitHitting (edgeReduce G u v α β γ δ) ∨
        HasCircuitHitting (edgeReduce G u v α δ γ β) := by
      rcases edgeReduce_alt_not_isKleeGraph hG h5 hnotPet huv hNu hNv with h1 | h2
      · exact Or.inl (hIH _ _ (hlt2 huv) (edgeReduce_isCubic hG h5 huv hNu hNv)
          (edgeReduce_isCyclicallyEdgeConnected_three hG h5 huv hNu hNv) h1)
      · exact Or.inr (hIH _ _ (hlt2 huv) (edgeReduce_isCubic hG h5 huv hNu hNv')
          (edgeReduce_isCyclicallyEdgeConnected_three hG h5 huv hNu hNv') h2)
    obtain ⟨C_v, hC_v, hvβC, hvδC⟩ := claim5_vert_traversed_and_edges hG h5 huv hNu hNv he'
      hα'_ne_u hα'_ne_v h𝒞 hno2 hfail hHitAlt
    have hno5d2 : ∀ C₅ : SimpleCycle G, C₅.length = 5 →
        s(u, v) ∈ C₅.edges → s(u, γ) ∈ C₅.edges → False := fun C₅ hC₅ huv5 huγ5 ↦
      hfail (claim7_no_fiveCycle_through_two_dist_two_edges hG h5 he' h𝒞 hnoLe2 htrav hIH hαu
        hv_ne_γ hα'_ne_u.symm hα_ne_v.symm hα'_ne_v.symm hα_ne_γ.symm hα'_ne_γ.symm C₅ hC₅
        huv5 huγ5)
    exact hfail (doubleEdgeReduce_final_contradiction hG h5 hnotPet he' hα'_ne_u huv hNu hNv h𝒞
      hno2 htrav hno5d2 hC_v hvβC hvδC hIH)

end AssemblyHelpers

/-! ### 2. Main Theorems and Corollaries -/

section MainResults

universe u

variable {V : Type u}

/-- **Theorem 1.3** (`arXiv:2309.06944`, ):
Let `G` be a finite cyclically 3-edge-connected cubic graph which is not a Klee-graph. Then for
any edge `e ∈ E(G)` and any collection `𝒞` of pairwise vertex-disjoint circuits of `G`, there
exists a perfect matching `M` of `G` containing `e` such that every circuit in `𝒞` contains an
edge from `M`. -/
theorem theorem_acyclic2 [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3) (hnotK : ¬ IsKleeGraph G) :
    HasCircuitHitting G := by
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → IsCubic H → IsCyclicallyEdgeConnected H 3 →
      ¬ IsKleeGraph H → HasCircuitHitting H from h (Fintype.card V) V G rfl hG h3 hnotK
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard hH hH3 hHnotK
    have hIH : ∀ (W' : Type u) [Fintype W'] (H' : SimpleGraph W'),
        Fintype.card W' < Fintype.card W → IsCubic H' → IsCyclicallyEdgeConnected H' 3 →
        ¬ IsKleeGraph H' → HasCircuitHitting H' :=
      fun W' _ H' hlt ↦ ih (Fintype.card W') (hcard ▸ hlt) W' H' rfl
    by_cases hEmpty : IsEmpty W
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u _ => exact (hEmpty.false u).elim
    · have : Nonempty W := not_isEmpty_iff.mp hEmpty
      have h4 := hH.four_le_card
      obtain ⟨m, hm⟩ := hH.even_card
      by_cases hn4 : Fintype.card W = 4
      · exact (hHnotK (isKleeGraph_of_isCubic_card_four hH hn4)).elim
      · by_cases hn6 : Fintype.card W = 6
        · rcases isKleeGraph_or_iso_K33_of_isCubic_card_six hH hH3 hn6 with hK | hφ
          · exact (hHnotK hK).elim
          · exact (iso_hasCircuitHitting_iff hφ.some).mpr
              hasCircuitHitting_completeBipartiteGraph_fin3
        · have h8 : 8 ≤ Fintype.card W := by omega
          by_cases hL : IsLadder H
          · exact hL.hasCircuitHitting
          · by_cases hML : IsMobiusLadder H
            · exact hML.hasCircuitHitting
            · by_cases hQL : IsQuasiLadder H
              · exact hQL.hasCircuitHitting
              · by_cases hPet : Nonempty (H ≃g petersenGraph)
                · exact (iso_hasCircuitHitting_iff hPet.some).mpr hasCircuitHitting_petersenGraph
                · by_cases hH4 : IsCyclicallyEdgeConnected H 4
                  · by_cases hH5 : IsCyclicallyEdgeConnected H 5
                    · exact hasCircuitHitting_of_cyc5_step hH hH5 hPet hIH
                    · exact hasCircuitHitting_of_cyc4_step hH hH4 h8 hL hML hQL hH5 hIH
                  · exact hasCircuitHitting_of_cyc3_step hH hH3 hHnotK h8 hH4 hIH

/-- **Theorem 1.2** (`arXiv:2309.06944`, ):
Let `G` be a finite cyclically 3-edge-connected cubic graph which is not a Klee-graph. Then for
any edge `e ∈ E(G)` and any `1^+`-factor `F` of `G`, there exists a perfect matching `M` of `G`
containing `e` such that `G \ (F ∪ M)` is acyclic. -/
theorem theorem_acyclic [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3) (hnotK : ¬ IsKleeGraph G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) {F : Set (Sym2 V)} (hF : IsOnePlusFactor G F) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ e ∈ M ∧ (G.deleteEdges (F ∪ M)).IsAcyclic :=
  (hG.hasAcyclicQuellingAt_iff_hasCircuitHittingAt.mpr
    (theorem_acyclic2 hG h3 hnotK e he)) F hF

/-- **Theorem 1.2 (Mathlib `Subgraph.IsPerfectMatching` form)**:
Equivalently, the perfect matching `M` in Theorem 1.2 is given as a Mathlib `G.Subgraph`
satisfying `M.IsPerfectMatching`. -/
theorem theorem_acyclic_subgraph [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3) (hnotK : ¬ IsKleeGraph G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) {F : Set (Sym2 V)} (hF : IsOnePlusFactor G F) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet ∧
      (G.deleteEdges (F ∪ M.edgeSet)).IsAcyclic :=
  (exists_isPerfectMatchingSet_iff_exists_isPerfectMatching F e).mp
    (theorem_acyclic hG h3 hnotK he hF)

/-- **Corollary 3.1** (`arXiv:2309.06944`, ):
Let `G` be a finite cyclically 3-edge-connected cubic graph and let `𝒞` be a collection of
pairwise vertex-disjoint circuits of `G`. Then there exists a perfect matching `M` of `G` such
that every circuit in `𝒞` contains an edge from `M`. -/
theorem cor_3ec_collection [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3)
    (𝒞 : Set (SimpleCycle G)) (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ ∀ C ∈ 𝒞, ∃ f ∈ M, f ∈ C.edges := by
  by_cases hEmpty : IsEmpty V
  · refine ⟨∅, ⟨Set.empty_subset _, fun v ↦ (hEmpty.false v).elim⟩, fun C _ ↦ ?_⟩
    obtain ⟨v, _⟩ := C.exists_ofWalk_eq
    exact (hEmpty.false v).elim
  · by_cases hK : IsKleeGraph G
    · exact hK.exists_perfectMatchingSet_hitting 𝒞 h𝒞
    · obtain ⟨v⟩ := not_isEmpty_iff.mp hEmpty
      obtain ⟨w, _, _, _, _, _, hN⟩ := hG.exists_three_neighbors v
      have hvw : G.Adj v w := by rw [← mem_neighborSet, hN]; simp
      obtain ⟨M, hM, _, hhit⟩ := theorem_acyclic2 hG h3 hK s(v, w) hvw 𝒞 h𝒞
      exact ⟨M, hM, hhit⟩

/-- **Corollary 3.2** (`arXiv:2309.06944`, Section 3):
Let `G` be a finite cyclically 3-edge-connected cubic graph. For every perfect matching `M₁` of `G`,
there exists a perfect matching `M₂` of `G` such that `G \ (M₁ ∪ M₂)` is acyclic. -/
theorem cor_3ec_two_perfectMatchings_acyclic [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3)
    {M₁ : Set (Sym2 V)} (hM₁ : IsPerfectMatchingSet G M₁) :
    ∃ M₂ : Set (Sym2 V), IsPerfectMatchingSet G M₂ ∧ (G.deleteEdges (M₁ ∪ M₂)).IsAcyclic :=
  (hG.exists_quelling_acyclic_iff_exists_hitting_circuits.mpr
    (fun 𝒞 h𝒞 ↦ cor_3ec_collection hG h3 𝒞 h𝒞)) M₁ hM₁.isOnePlusFactor

end MainResults

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- The complete bipartite graph `K_{3,3}` is a concrete intended-domain witness jointly satisfying
all hypotheses of Theorems 1.2 and 1.3 (`IsCubic`, `IsCyclicallyEdgeConnected · 3`, and
`¬ IsKleeGraph`). -/
theorem completeBipartiteGraph_fin3_satisfies_main_hypotheses :
    IsCubic (completeBipartiteGraph (Fin 3) (Fin 3)) ∧
    IsCyclicallyEdgeConnected (completeBipartiteGraph (Fin 3) (Fin 3)) 3 ∧
    ¬ IsKleeGraph (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  have hcub : IsCubic K33 := by
    rw [isCubic_iff]
    rintro (i | j)
    · have hN : K33.neighborSet (Sum.inl i) = Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) := by
        ext (x | y) <;> simp [K33, completeBipartiteGraph]
      rw [hN, ← Set.image_univ, Sum.inr_injective.encard_image, Set.encard_univ,
        ENat.card_eq_coe_fintype_card]; rfl
    · have hN : K33.neighborSet (Sum.inr j) = Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) := by
        ext (x | y) <;> simp [K33, completeBipartiteGraph]
      rw [hN, ← Set.image_univ, Sum.inl_injective.encard_image, Set.encard_univ,
        ENat.card_eq_coe_fintype_card]; rfl
  classical
  have hno3 : ∀ C : SimpleCycle K33, C.length ≠ 3 := fun C hlen ↦ by
    obtain ⟨a, b, c, hab, hbc, hca, _, _⟩ := triangle_exists_three_vertices hlen
    rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;>
      simp [K33, completeBipartiteGraph] at hab hbc hca
  have hcyc3 : IsCyclicallyEdgeConnected K33 3 := by
    rw [hcub.isCyclicallyEdgeConnected_three_iff]
    intro S hS
    have h4 : ∀ T : Set (Fin 3 ⊕ Fin 3), ¬ (K33.induce T).IsAcyclic → 4 ≤ T.ncard :=
      fun T hna ↦ by
        obtain ⟨C, hCT⟩ := exists_cycle_verts_subset_of_not_isAcyclic hna
        have hlen3 : 3 ≤ C.length := C.three_le_length
        have hne3 : C.length ≠ 3 := hno3 C
        have hle := Set.ncard_le_ncard hCT (Set.toFinite T)
        rw [card_verts_eq_length] at hle; omega
    have hS4 := h4 S hS.1; have hSc4 := h4 Sᶜ hS.2
    have hsum := ncard_add_ncard_compl S
    have hcard6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
    omega
  have hnotK : ¬ IsKleeGraph K33 := fun hK ↦ by
    have h2 := (hK.two_le_card_triangles_and_disjoint (by decide)).1
    have hempty : {C : SimpleCycle K33 | C.length = 3} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr hno3
    rw [hempty, Set.ncard_empty] at h2; omega
  exact ⟨hcub, hcyc3, hnotK⟩

/-- The Petersen graph is a concrete non-3-edge-colorable (snark) intended-domain witness jointly
satisfying all hypotheses of Theorems 1.2 and 1.3 (`IsCubic`, `IsCyclicallyEdgeConnected · 3`,
and `¬ IsKleeGraph`). -/
theorem petersenGraph_satisfies_main_hypotheses :
    IsCubic petersenGraph ∧
    IsCyclicallyEdgeConnected petersenGraph 3 ∧
    ¬ IsKleeGraph petersenGraph := by
  classical
  have hcub : IsCubic petersenGraph :=
    isCubic_iff_isRegularOfDegree.mpr isRegularOfDegree_petersenGraph
  have hno3 : ∀ C : SimpleCycle petersenGraph, C.length ≠ 3 := fun C hlen ↦ by
    obtain ⟨a, b, c, hab, hbc, hca, _, _⟩ := triangle_exists_three_vertices hlen
    revert hab hbc hca; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hno4 : ∀ C : SimpleCycle petersenGraph, C.length ≠ 4 := fun C hlen ↦ by
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hlen
    match c with
    | .cons (v := v₁) hab (.cons (v := v₂) hbc (.cons (v := v₃) hcd (.cons hda .nil))) =>
      have hnd := hc.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hac : u ≠ v₂ := fun h ↦ hnd.2.1.2 h.symm
      have hbd : v₁ ≠ v₃ := hnd.1.2.1
      have h4p : ∀ a b c d : Fin 5 × Bool,
          petersenGraph.Adj a b → petersenGraph.Adj b c → petersenGraph.Adj c d →
            petersenGraph.Adj d a → a = c ∨ b = d := by decide
      exact (h4p u v₁ v₂ v₃ hab hbc hcd hda).elim hac hbd
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hlen
  have hcyc3 : IsCyclicallyEdgeConnected petersenGraph 3 := by
    rw [hcub.isCyclicallyEdgeConnected_three_iff]
    intro S hS
    have h5 : ∀ T : Set (Fin 5 × Bool), ¬ (petersenGraph.induce T).IsAcyclic → 5 ≤ T.ncard :=
      fun T hna ↦ by
        obtain ⟨C, hCT⟩ := exists_cycle_verts_subset_of_not_isAcyclic hna
        have hlen3 : 3 ≤ C.length := C.three_le_length
        have hne3 : C.length ≠ 3 := hno3 C
        have hne4 : C.length ≠ 4 := hno4 C
        have hle := Set.ncard_le_ncard hCT (Set.toFinite T)
        rw [card_verts_eq_length] at hle; omega
    have hS5 := h5 S hS.1; have hSc5 := h5 Sᶜ hS.2
    have hsum := ncard_add_ncard_compl S
    have hcard10 : Fintype.card (Fin 5 × Bool) = 10 := by decide
    have hS_eq : S.ncard = 5 := by omega
    have hdeg := hcub.sum_degree_induce_add_edgeCut S
    have hodd : (edgeCut petersenGraph S).ncard % 2 = 1 := by omega
    by_contra! hlt
    have hcut1 : (edgeCut petersenGraph S).ncard = 1 := by omega
    obtain ⟨C, hCT⟩ := exists_cycle_verts_subset_of_not_isAcyclic hS.1
    have hC5 : C.length = 5 := by
      have hlen3 := C.three_le_length; have hne3 := hno3 C; have hne4 := hno4 C
      have hle := Set.ncard_le_ncard hCT (Set.toFinite S); rw [card_verts_eq_length] at hle; omega
    have hSeq : cycleVerts C = S := Set.eq_of_subset_of_ncard_le hCT
      (by rw [card_verts_eq_length, hC5, hS_eq]) (Set.toFinite S)
    have hedge5 : (petersenGraph.induce S).edgeSet.ncard = 5 := by
      have hno_chord : ∀ x y : Fin 5 × Bool, x ∈ cycleVerts C → y ∈ cycleVerts C →
          petersenGraph.Adj x y → s(x, y) ∈ C.edges := fun x y hx hy hxy ↦ by
        obtain ⟨u₀, w, hw, hCeq⟩ := C.exists_ofWalk_eq
        rw [← hCeq, SimpleCycle.length_ofWalk] at hC5
        match w with
        | .cons (v := v₁) h01 (.cons (v := v₂) h12 (.cons (v := v₃) h23
            (.cons (v := v₄) h34 (.cons h40 .nil)))) =>
          have hnd := hw.support_nodup
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
          have hCe : ∀ e, e ∈ C.edges ↔
              e = s(u₀, v₁) ∨ e = s(v₁, v₂) ∨ e = s(v₂, v₃) ∨ e = s(v₃, v₄) ∨ e = s(v₄, u₀) := by
            intro e; rw [← hCeq, SimpleCycle.mem_edges_ofWalk_iff]; simp
          have hCv : ∀ z, z ∈ cycleVerts C → z = u₀ ∨ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = v₄ := by
            rintro z ⟨e, he, hze⟩
            rcases (hCe e).mp he with rfl | rfl | rfl | rfl | rfl <;>
              rcases Sym2.mem_iff.mp hze with rfl | rfl <;> simp
          have htriP : ∀ a b c : Fin 5 × Bool,
              petersenGraph.Adj a b → petersenGraph.Adj b c → ¬ petersenGraph.Adj a c := by decide
          rw [hCe]
          rcases hCv x hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases hCv y hy with rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact (petersenGraph.loopless.irrefl _ hxy).elim
            | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
            | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
            | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
            | exact (htriP _ _ _ h01 h12 hxy).elim
            | exact (htriP _ _ _ h01 h12 hxy.symm).elim
            | exact (htriP _ _ _ h12 h23 hxy).elim
            | exact (htriP _ _ _ h12 h23 hxy.symm).elim
            | exact (htriP _ _ _ h23 h34 hxy).elim
            | exact (htriP _ _ _ h23 h34 hxy.symm).elim
            | exact (htriP _ _ _ h34 h40 hxy).elim
            | exact (htriP _ _ _ h34 h40 hxy.symm).elim
            | exact (htriP _ _ _ h40 h01 hxy).elim
            | exact (htriP _ _ _ h40 h01 hxy.symm).elim
        | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
        | .cons _ (.cons _ (.cons _ (.cons _ .nil)))
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => simp at hC5
      have hmap_eq : Sym2.map Subtype.val '' (petersenGraph.induce S).edgeSet =
          (C.edges : Set (Sym2 (Fin 5 × Bool))) := by
        ext e; induction e using Sym2.inductionOn with
        | _ x y =>
          refine ⟨fun ⟨f, hf, hfe⟩ ↦ ?_, fun heC ↦ ?_⟩
          · induction f using Sym2.inductionOn with
            | _ a b =>
              rcases Sym2.eq_iff.mp hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hno_chord a.1 b.1 (hSeq.symm ▸ a.2) (hSeq.symm ▸ b.2) hf
              · exact Sym2.eq_swap ▸ hno_chord a.1 b.1 (hSeq.symm ▸ a.2) (hSeq.symm ▸ b.2) hf
          · exact ⟨s(⟨x, hSeq ▸ ⟨s(x, y), heC, Sym2.mem_mk_left _ _⟩⟩,
              ⟨y, hSeq ▸ ⟨s(x, y), heC, Sym2.mem_mk_right _ _⟩⟩), C.edges_subset_edgeSet heC, rfl⟩
      rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hmap_eq,
        Set.ncard_coe_finset]
      exact hC5
    omega
  have hnotK : ¬ IsKleeGraph petersenGraph := fun hK ↦ by
    have h2 := (hK.two_le_card_triangles_and_disjoint (by decide)).1
    have hempty : {C : SimpleCycle petersenGraph | C.length = 3} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr hno3
    rw [hempty, Set.ncard_empty] at h2; omega
  exact ⟨hcub, hcyc3, hnotK⟩

end NonVacuity

end Papers.arxiv_2309_06944
