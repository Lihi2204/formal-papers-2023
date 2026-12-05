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

public import Papers.arxiv_2309_06944.Basic

/-!
# Cyclic 4-Edge-Cut Operations

Provides the structural theory of cyclic $4$-edge-cuts in finite cyclically $4$-edge-connected
cubic graphs from Section 3 (Claim 3) of arXiv:2309.06944:

1. **Cyclic $4$-edge-cut structure & `fourCutGlue`**: parity and vertex-count lower
   bounds on sides of a cyclic $4$-edge-cut, distinctness of all $8$ cut-edge endpoints, and the
   $G_{1i}$ gluing construction attaching an edge $xy$ to the $4$ boundary vertices on one side.
2. **Cyclic $3$-edge-connectivity (EKK) and triangles of `fourCutGlue`**: elementary cut-counting
   proof that every $G_{1i}$ is cyclically $3$-edge-connected whenever $G$ is cyclically
   $4$-edge-connected, and exact characterization of triangles in $G_{1i}$ when $G$ is
   triangle-free.

## Main declarations
- `IsCubic.even_ncard_of_ncard_edgeCut_eq_four`,
  `IsCubic.four_le_ncard_of_isCyclicEdgeCut_eq_four`,
  `IsCubic.six_le_ncard_of_isCyclicEdgeCut_eq_four`,
  `IsCubic.exists_four_cut_edges_of_isCyclicEdgeCut`
- `fourCutGlue`, `IsCubic.fourCutGlue_isCubic`,
  `fourCutGlue_card_eq`, `fourCutGlue_card_lt`
- `IsCubic.isCyclicallyEdgeConnected_three_fourCutGlue`,
  `fourCutGlue_triangle_verts`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (Claim 3 setup & EKK $3$-connectivity, lines 324–335, 367–370):
  `fourCutGlue`, `IsCubic.exists_four_cut_edges_of_isCyclicEdgeCut`,
  `IsCubic.isCyclicallyEdgeConnected_three_fourCutGlue`,
  `fourCutGlue_triangle_verts`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Cyclic 4-Edge-Cut Structure and `fourCutGlue` -/

section FourCutStructure

variable {V : Type*}

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

private lemma ncard_add_ncard_compl_local [Fintype V] (S : Set V) :
    S.ncard + Sᶜ.ncard = Fintype.card V := by
  classical
  rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' Sᶜ, Set.toFinset_compl]
  exact Finset.card_add_card_compl S.toFinset

private lemma mem_verts_of_mem_support_cycle_local {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) : v ∈ (cycleVerts (SimpleCycle.ofWalk c hc)) := by
  have hwalk : ∀ {a b : V} (p : G.Walk a b), v ∈ p.support →
      v = a ∨ ∃ e ∈ p.edges, v ∈ e := fun p ↦ by
    induction p with
    | nil => intro h; exact Or.inl (by simpa using h)
    | @cons a₁ b₁ _ _ r ih =>
      intro h
      rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ h) with rfl | hr
      · exact Or.inl rfl
      · rcases ih hr with hvb | ⟨e, he, hve⟩
        · exact Or.inr ⟨s(a₁, b₁), by simp, hvb ▸ Sym2.mem_mk_right a₁ b₁⟩
        · exact Or.inr ⟨e, by simp [he], hve⟩
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ _ q =>
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hv) with rfl | hq
    · exact ⟨s(v, w), by simp, Sym2.mem_mk_left v w⟩
    · rcases hwalk q hq with hvw | ⟨e, he, hve⟩
      · exact ⟨s(u, w), by simp, hvw ▸ Sym2.mem_mk_right u w⟩
      · exact ⟨e, by simp [he], hve⟩

private lemma card_verts_eq_length_local {G : SimpleGraph V} (C : SimpleCycle G) :
    (cycleVerts C).ncard = C.length := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk]
  have hverts : (cycleVerts (SimpleCycle.ofWalk c hc)) = (c.support.tail.toFinset : Set V) := by
    ext v; simp only [mem_cycleVerts_iff, SimpleCycle.mem_edges_ofWalk_iff, Finset.mem_coe,
      List.mem_toFinset]
    refine ⟨fun ⟨e, he, hve⟩ ↦ ?_,
      fun hv ↦ mem_verts_of_mem_support_cycle_local c hc (List.mem_of_mem_tail hv)⟩
    have hsupp : v ∈ c.support := by
      induction e using Sym2.inductionOn with
      | _ a b =>
        exact (Sym2.mem_iff.mp hve).elim (· ▸ c.fst_mem_support_of_mem_edges he)
          (· ▸ c.snd_mem_support_of_mem_edges he)
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | @cons _ _ _ _ q =>
      exact (List.mem_cons.mp (Walk.support_cons _ _ ▸ hsupp)).elim
        (fun h ↦ by subst h; simp [Walk.end_mem_support]) id
  rw [hverts, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup,
    List.length_tail, c.length_support, Nat.add_sub_cancel]

private lemma exists_cycle_of_not_isAcyclic_induce {G : SimpleGraph V} {S : Set V}
    (hna : ¬ (G.induce S).IsAcyclic) :
    ∃ C : SimpleCycle G, (cycleVerts C) ⊆ S := by
  classical
  have hex : ∃ u : S, ∃ c : (G.induce S).Walk u u, c.IsCycle := by
    by_contra! hall; exact hna fun {u} c hc ↦ hall u c hc
  obtain ⟨u, c, hc⟩ := hex
  let c' : G.Walk u.1 u.1 := c.map (Embedding.induce S).toHom
  have hc' : c'.IsCycle := hc.map Subtype.val_injective
  refine ⟨SimpleCycle.ofWalk c' hc', fun v hv ↦ ?_⟩
  obtain ⟨e, he, hve⟩ := hv
  have he' : e ∈ (c.map (Embedding.induce S).toHom).edges :=
    (SimpleCycle.mem_edges_ofWalk_iff c' hc' e).mp he
  rw [Walk.edges_map, List.mem_map] at he'
  obtain ⟨e₀, _, rfl⟩ := he'
  induction e₀ using Sym2.inductionOn with
  | _ x y =>
    simp only [Sym2.map_mk, RelEmbedding.coe_toRelHom, Embedding.induce, Sym2.mem_iff] at hve
    exact hve.elim (· ▸ x.2) (· ▸ y.2)

private lemma three_le_ncard_of_not_isAcyclic_induce [Finite V] {G : SimpleGraph V} {S : Set V}
    (hna : ¬ (G.induce S).IsAcyclic) : 3 ≤ S.ncard := by
  obtain ⟨C, hCS⟩ := exists_cycle_of_not_isAcyclic_induce hna
  have h3 := C.three_le_length
  rw [← card_verts_eq_length_local C] at h3
  exact h3.trans (Set.ncard_le_ncard hCS (Set.toFinite S))

/-- In a finite cubic graph, every vertex subset whose edge-cut has size 4 has even cardinality. -/
theorem IsCubic.even_ncard_of_ncard_edgeCut_eq_four [Finite V] {G : SimpleGraph V}
    (hG : IsCubic G) {S : Set V} (hcut : (edgeCut G S).ncard = 4) : Even S.ncard := by
  have hdeg := hG.sum_degree_induce_add_edgeCut S
  rw [Nat.even_iff]; omega

/-- In a finite cubic graph, both sides of a cyclic 4-edge-cut have at least 4 vertices. -/
theorem IsCubic.four_le_ncard_of_isCyclicEdgeCut_eq_four [Finite V] {G : SimpleGraph V}
    (hG : IsCubic G) {S : Set V} (hS : IsCyclicEdgeCut G S) (hcut : (edgeCut G S).ncard = 4) :
    4 ≤ S.ncard ∧ 4 ≤ Sᶜ.ncard := by
  have h3S := three_le_ncard_of_not_isAcyclic_induce hS.1
  have h3Sc := three_le_ncard_of_not_isAcyclic_induce hS.2
  obtain ⟨k, hk⟩ := hG.even_ncard_of_ncard_edgeCut_eq_four hcut
  obtain ⟨m, hm⟩ := hG.even_ncard_of_ncard_edgeCut_eq_four (by rwa [edgeCut_compl])
  omega

/-- In a finite cyclically 4-edge-connected cubic graph with no 4-cycles, both sides of a cyclic
4-edge-cut have at least 6 vertices. -/
theorem IsCubic.six_le_ncard_of_isCyclicEdgeCut_eq_four [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4)
    (hno4 : ∀ C : SimpleCycle G, C.length ≠ 4) {S : Set V} (hS : IsCyclicEdgeCut G S)
    (hcut : (edgeCut G S).ncard = 4) : 6 ≤ S.ncard ∧ 6 ≤ Sᶜ.ncard := by
  have h4s := hG.four_le_ncard_of_isCyclicEdgeCut_eq_four hS hcut
  have h8 : 6 ≤ Fintype.card V := by
    have := ncard_add_ncard_compl_local S; omega
  have hno3 := hG.no_triangle_of_isCyclicallyEdgeConnected_four h8 h4
  have hside : ∀ T : Set V, ¬ (G.induce T).IsAcyclic → (edgeCut G T).ncard = 4 → 6 ≤ T.ncard :=
    fun T hna hTc ↦ by
      obtain ⟨C, hCT⟩ := exists_cycle_of_not_isAcyclic_induce hna
      have h3 := C.three_le_length; have hne3 := hno3 C; have hne4 := hno4 C
      have h5 : 5 ≤ T.ncard := by
        have hle := Set.ncard_le_ncard hCT (Set.toFinite T)
        rw [card_verts_eq_length_local C] at hle; omega
      obtain ⟨k, hk⟩ := hG.even_ncard_of_ncard_edgeCut_eq_four hTc
      omega
  exact ⟨hside S hS.1 hcut, hside Sᶜ hS.2 (by rwa [edgeCut_compl])⟩

private lemma edgeCut_sdiff_singleton_ncard [Finite V] {G : SimpleGraph V} (hG : IsCubic G)
    {S : Set V} {u : V} (hu : u ∈ S) :
    (edgeCut G (S \ {u})).ncard + 2 * (G.neighborSet u ∩ Sᶜ).ncard =
      (edgeCut G S).ncard + 3 := by
  classical
  let A : Set (Sym2 V) := (fun w ↦ s(u, w)) '' (G.neighborSet u ∩ Sᶜ)
  let B : Set (Sym2 V) := (fun w ↦ s(u, w)) '' (G.neighborSet u ∩ S)
  have hA_sub : A ⊆ edgeCut G S := by
    rintro _ ⟨w, ⟨hwN, hwSc⟩, rfl⟩
    exact ⟨(mem_neighborSet G u w).mp hwN, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hu, hwSc⟩)⟩
  have hB_disj : Disjoint (edgeCut G S \ A) B := by
    rw [Set.disjoint_left]; rintro e ⟨heS, _⟩ ⟨w, ⟨_, hwS⟩, rfl⟩
    rcases Sym2.crosses_mk_iff.mp heS.2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h hwS
    · exact h hu
  have heq : edgeCut G (S \ {u}) = (edgeCut G S \ A) ∪ B := by
    ext e; induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_edgeCut_iff, mem_edgeSet, Sym2.crosses_mk_iff, Set.mem_sdiff, Set.mem_union,
        Set.mem_singleton_iff]
      have hA_eq : ∀ z, s(u, z) ∈ A ↔ G.Adj u z ∧ z ∉ S := fun z ↦
        ⟨fun ⟨w, ⟨hwN, hwSc⟩, hwe⟩ ↦ by
          rcases Sym2.eq_iff.mp hwe with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact ⟨h2 ▸ (mem_neighborSet G u w).mp hwN, h2 ▸ hwSc⟩
          · exact (((mem_neighborSet G u w).mp hwN).ne h2.symm).elim,
        fun ⟨huz, hzS⟩ ↦ ⟨z, ⟨(mem_neighborSet G u z).mpr huz, hzS⟩, rfl⟩⟩
      have hB_eq : ∀ z, s(u, z) ∈ B ↔ G.Adj u z ∧ z ∈ S := fun z ↦
        ⟨fun ⟨w, ⟨hwN, hwS⟩, hwe⟩ ↦ by
          rcases Sym2.eq_iff.mp hwe with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact ⟨h2 ▸ (mem_neighborSet G u w).mp hwN, h2 ▸ hwS⟩
          · exact (((mem_neighborSet G u w).mp hwN).ne h2.symm).elim,
        fun ⟨huz, hzS⟩ ↦ ⟨z, ⟨(mem_neighborSet G u z).mpr huz, hzS⟩, rfl⟩⟩
      by_cases hx : x = u <;> by_cases hy : y = u
      · subst hx hy; simp [hA_eq, hB_eq]
      · subst hx; simp [hA_eq, hB_eq, hu]; tauto
      · subst hy; rw [Sym2.eq_swap (a := x) (b := y)]
        simp [hA_eq, hB_eq, hu, adj_comm G x y]; tauto
      · have hnotA : s(x, y) ∉ A := by
          rintro ⟨w, _, hwe⟩; rcases Sym2.eq_iff.mp hwe with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            [exact hx h1.symm; exact hy h1.symm]
        have hnotB : s(x, y) ∉ B := by
          rintro ⟨w, _, hwe⟩; rcases Sym2.eq_iff.mp hwe with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            [exact hx h1.symm; exact hy h1.symm]
        simp only [hnotA, hnotB, not_false_eq_true, and_true, or_false, hx, hy]
  have hinj : Function.Injective (fun w ↦ s(u, w)) := fun w₁ w₂ h ↦
    (Sym2.eq_iff.mp h).elim And.right fun ⟨h1, h2⟩ ↦ h2.trans h1
  have hA_card : A.ncard = (G.neighborSet u ∩ Sᶜ).ncard := Set.ncard_image_of_injective _ hinj
  have hB_card : B.ncard = (G.neighborSet u ∩ S).ncard := Set.ncard_image_of_injective _ hinj
  have hdisjN : Disjoint (G.neighborSet u ∩ S) (G.neighborSet u ∩ Sᶜ) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hN_split : (G.neighborSet u ∩ S).ncard + (G.neighborSet u ∩ Sᶜ).ncard = 3 := by
    rw [← Set.ncard_union_eq hdisjN (Set.toFinite _) (Set.toFinite _)]
    have hunion : (G.neighborSet u ∩ S) ∪ (G.neighborSet u ∩ Sᶜ) = G.neighborSet u := by
      ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [hunion, hG.ncard_neighborSet]
  rw [heq, Set.ncard_union_eq hB_disj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_sdiff hA_sub (Set.toFinite _), hA_card, hB_card]
  have hle : (G.neighborSet u ∩ Sᶜ).ncard ≤ (edgeCut G S).ncard := by
    rw [← hA_card]; exact Set.ncard_le_ncard hA_sub (Set.toFinite _)
  omega

private lemma IsCubic.ncard_neighborSet_inter_compl_le_one [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) {S : Set V}
    (hS4 : 4 ≤ S.ncard) (hSc4 : 4 ≤ Sᶜ.ncard) (hcut : (edgeCut G S).ncard = 4)
    {u : V} (hu : u ∈ S) : (G.neighborSet u ∩ Sᶜ).ncard ≤ 1 := by
  by_contra! hge2
  have hsum := edgeCut_sdiff_singleton_ncard hG hu
  have hle3 : (G.neighborSet u ∩ Sᶜ).ncard ≤ 3 := by
    have := Set.ncard_le_ncard (Set.inter_subset_left (s := G.neighborSet u) (t := Sᶜ))
      (Set.toFinite _)
    rwa [hG.ncard_neighborSet] at this
  have hSu : (S \ {u}).ncard = S.ncard - 1 := by
    have := Set.ncard_sdiff_singleton_add_one hu (Set.toFinite S); omega
  have hSuc : (S \ {u})ᶜ.ncard = Sᶜ.ncard + 1 := by
    have := ncard_add_ncard_compl_local (S \ {u})
    have := ncard_add_ncard_compl_local S
    omega
  rcases (by omega : (G.neighborSet u ∩ Sᶜ).ncard = 2 ∨ (G.neighborSet u ∩ Sᶜ).ncard = 3) with
    h2 | h3
  · have hcut3 : (edgeCut G (S \ {u})).ncard = 3 := by omega
    have hcyc : IsCyclicEdgeCut G (S \ {u}) :=
      ⟨hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three (by omega) (by omega),
        hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three (by omega)
          (by rw [edgeCut_compl]; omega)⟩
    have := h4.le_ncard_edgeCut_of_isCyclicEdgeCut hcyc; omega
  · have hcut1 : (edgeCut G (S \ {u})).ncard = 1 := by omega
    have hne1 : (S \ {u}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hne2 : (S \ {u})ᶜ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have := hG.three_le_ncard_edgeCut_of_isCyclicallyEdgeConnected_three (h4.anti (by omega))
      hne1 hne2
    omega

/-- In a finite cyclically 4-edge-connected cubic graph, the 4 edges of any cyclic 4-edge-cut have
8 pairwise distinct endpoints. -/
theorem IsCubic.exists_four_cut_edges_of_isCyclicEdgeCut [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) {S : Set V}
    (hS : IsCyclicEdgeCut G S) (hcut : (edgeCut G S).ncard = 4) :
    ∃ (v' : Fin 4 → {x : V // x ∈ S}) (v'' : Fin 4 → {x : V // x ∈ Sᶜ}),
      Function.Injective v' ∧ Function.Injective v'' ∧
      edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)} ∧
      ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1 := by
  classical
  obtain ⟨hS4, hSc4⟩ := hG.four_le_ncard_of_isCyclicEdgeCut_eq_four hS hcut
  have hcard : Fintype.card (edgeCut G S) = 4 := by rw [Set.fintypeCard_eq_ncard, hcut]
  let eqv : Fin 4 ≃ edgeCut G S := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ i : Fin 4, ∃ (a : {x : V // x ∈ S}) (b : {x : V // x ∈ Sᶜ}),
      (eqv i).1 = s(a.1, b.1) ∧ G.Adj a.1 b.1 := fun i ↦ by
    have he := (eqv i).2
    induction h : (eqv i).1 using Sym2.inductionOn with
    | _ x y =>
      have he' : s(x, y) ∈ edgeCut G S := h ▸ he
      rcases Sym2.crosses_mk_iff.mp he'.2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, he'.1⟩
      · exact ⟨⟨y, hy⟩, ⟨x, hx⟩, Sym2.eq_swap, he'.1.symm⟩
  choose v' v'' hv_eq hv_adj using hex
  have hv'_inj : Function.Injective v' := fun i j hij ↦ by
    by_contra hne
    have hle := hG.ncard_neighborSet_inter_compl_le_one h4 hS4 hSc4 hcut (v' i).2
    have hne_w : (v'' i).1 ≠ (v'' j).1 := fun hw ↦
      hne (eqv.injective (Subtype.ext (by rw [hv_eq i, hv_eq j, hij, hw])))
    have hsub : ({(v'' i).1, (v'' j).1} : Set V) ⊆ G.neighborSet (v' i).1 ∩ Sᶜ := by
      rintro w (rfl | rfl) <;> [exact ⟨hv_adj i, (v'' i).2⟩; exact ⟨hij ▸ hv_adj j, (v'' j).2⟩]
    have h2 : ({(v'' i).1, (v'' j).1} : Set V).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne_w]), Set.ncard_singleton]
    have hle2 := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hv''_inj : Function.Injective v'' := fun i j hij ↦ by
    by_contra hne
    have hle := hG.ncard_neighborSet_inter_compl_le_one h4 hSc4 (by rwa [compl_compl])
      (by rwa [edgeCut_compl]) (v'' i).2
    rw [compl_compl] at hle
    have hne_w : (v' i).1 ≠ (v' j).1 := fun hw ↦
      hne (eqv.injective (Subtype.ext (by rw [hv_eq i, hv_eq j, hij, hw])))
    have hsub : ({(v' i).1, (v' j).1} : Set V) ⊆ G.neighborSet (v'' i).1 ∩ S := by
      rintro w (rfl | rfl) <;> [exact ⟨(hv_adj i).symm, (v' i).2⟩;
        exact ⟨(hij ▸ hv_adj j).symm, (v' j).2⟩]
    have h2 : ({(v' i).1, (v' j).1} : Set V).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne_w]), Set.ncard_singleton]
    have hle2 := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  refine ⟨v', v'', hv'_inj, hv''_inj, ?_, hv_adj⟩
  ext e; refine ⟨fun he ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := eqv.surjective ⟨e, he⟩
    exact ⟨i, (congrArg Subtype.val hi).symm.trans (hv_eq i)⟩
  · rintro ⟨i, rfl⟩; rw [← hv_eq i]; exact (eqv i).2

/-- Given a vertex subset `S` and four boundary vertices `a, b, c, d ∈ S`, `fourCutGlue G S a b c d`
is the graph on `{x : V // x ∈ S} ⊕ Bool` obtained from `G[S]` by adding two adjacent vertices
`Sum.inr false` (joined to `a, b`) and `Sum.inr true` (joined to `c, d`). -/
def fourCutGlue (G : SimpleGraph V) (S : Set V) (a b c d : {x : V // x ∈ S}) :
    SimpleGraph ({x : V // x ∈ S} ⊕ Bool) where
  Adj
    | Sum.inl u, Sum.inl w => G.Adj u.1 w.1
    | Sum.inr p, Sum.inr q => p ≠ q
    | Sum.inl u, Sum.inr p => if p then u = c ∨ u = d else u = a ∨ u = b
    | Sum.inr p, Sum.inl u => if p then u = c ∨ u = d else u = a ∨ u = b
  symm := ⟨by rintro (u | p) (w | q) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun z ↦ match z with | Sum.inl u => G.loopless.irrefl u.1 | Sum.inr _ => (· rfl)⟩

lemma fourCutGlue_def (G : SimpleGraph V) (S : Set V) (a b c d : {x : V // x ∈ S}) :
    fourCutGlue G S a b c d =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl u, Sum.inl w => G.Adj u.1 w.1
          | Sum.inr p, Sum.inr q => p ≠ q
          | Sum.inl u, Sum.inr p => if p then u = c ∨ u = d else u = a ∨ u = b
          | Sum.inr p, Sum.inl u => if p then u = c ∨ u = d else u = a ∨ u = b
        symm := ⟨by rintro (u | p) (w | q) h <;> first | exact h | exact h.symm⟩
        loopless := ⟨fun z ↦ match z with
          | Sum.inl u => G.loopless.irrefl u.1 | Sum.inr _ => (· rfl)⟩ } := rfl

@[simp] lemma fourCutGlue_adj_inl_inl (G : SimpleGraph V) (S : Set V)
    (a b c d u w : {x : V // x ∈ S}) :
    (fourCutGlue G S a b c d).Adj (Sum.inl u) (Sum.inl w) ↔ G.Adj u.1 w.1 := Iff.rfl

@[simp] lemma fourCutGlue_adj_inr_inr (G : SimpleGraph V) (S : Set V)
    (a b c d : {x : V // x ∈ S}) (p q : Bool) :
    (fourCutGlue G S a b c d).Adj (Sum.inr p) (Sum.inr q) ↔ p ≠ q := Iff.rfl

@[simp] lemma fourCutGlue_adj_inl_inr (G : SimpleGraph V) (S : Set V)
    (a b c d u : {x : V // x ∈ S}) (p : Bool) :
    (fourCutGlue G S a b c d).Adj (Sum.inl u) (Sum.inr p) ↔
      if p then u = c ∨ u = d else u = a ∨ u = b := Iff.rfl

@[simp] lemma fourCutGlue_adj_inr_inl (G : SimpleGraph V) (S : Set V)
    (a b c d : {x : V // x ∈ S}) (p : Bool) (u : {x : V // x ∈ S}) :
    (fourCutGlue G S a b c d).Adj (Sum.inr p) (Sum.inl u) ↔
      if p then u = c ∨ u = d else u = a ∨ u = b := Iff.rfl

lemma fourCutGlue_adj_inl_false (G : SimpleGraph V) (S : Set V) (a b c d u : {x : V // x ∈ S}) :
    (fourCutGlue G S a b c d).Adj (Sum.inl u) (Sum.inr false) ↔ u = a ∨ u = b := Iff.rfl

lemma fourCutGlue_adj_inl_true (G : SimpleGraph V) (S : Set V) (a b c d u : {x : V // x ∈ S}) :
    (fourCutGlue G S a b c d).Adj (Sum.inl u) (Sum.inr true) ↔ u = c ∨ u = d := Iff.rfl

lemma fourCutGlue_adj_false_inl (G : SimpleGraph V) (S : Set V) (a b c d u : {x : V // x ∈ S}) :
    (fourCutGlue G S a b c d).Adj (Sum.inr false) (Sum.inl u) ↔ u = a ∨ u = b := Iff.rfl

lemma fourCutGlue_adj_true_inl (G : SimpleGraph V) (S : Set V) (a b c d u : {x : V // x ∈ S}) :
    (fourCutGlue G S a b c d).Adj (Sum.inr true) (Sum.inl u) ↔ u = c ∨ u = d := Iff.rfl

/-- Swapping `a` and `b` yields an isomorphic `fourCutGlue`. -/
def fourCutGlueSwapAB (G : SimpleGraph V) (S : Set V) (a b c d : {x : V // x ∈ S}) :
    fourCutGlue G S a b c d ≃g fourCutGlue G S b a c d where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro (u | p) (w | q)
    · simp
    · cases q <;> simp [or_comm]
    · cases p <;> simp [or_comm]
    · simp

/-- Swapping `c` and `d` yields an isomorphic `fourCutGlue`. -/
def fourCutGlueSwapCD (G : SimpleGraph V) (S : Set V) (a b c d : {x : V // x ∈ S}) :
    fourCutGlue G S a b c d ≃g fourCutGlue G S a b d c where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro (u | p) (w | q)
    · simp
    · cases q <;> simp [or_comm]
    · cases p <;> simp [or_comm]
    · simp

/-- Swapping `(a, b)` and `(c, d)` (along with `false ↔ true`) yields an isomorphic
`fourCutGlue`. -/
def fourCutGlueSwapPairs (G : SimpleGraph V) (S : Set V) (a b c d : {x : V // x ∈ S}) :
    fourCutGlue G S a b c d ≃g fourCutGlue G S c d a b where
  toEquiv := Equiv.sumCongr (Equiv.refl _)
    ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  map_rel_iff' := by
    rintro (u | p) (w | q)
    · simp
    · cases q <;> simp
    · cases p <;> simp
    · cases p <;> cases q <;> simp

/-- Order of `fourCutGlue G S a b c d`: `S.ncard + 2`. -/
theorem fourCutGlue_card_eq (S : Set V) [Fintype S] :
    Fintype.card ({x : V // x ∈ S} ⊕ Bool) = S.ncard + 2 := by
  rw [Fintype.card_sum, Fintype.card_bool, Set.fintypeCard_eq_ncard]

/-- When `Sᶜ` has at least 3 vertices, `fourCutGlue G S a b c d` has strictly fewer vertices than
`G`. -/
theorem fourCutGlue_card_lt [Fintype V] (S : Set V) [Fintype S] (hSc : 3 ≤ Sᶜ.ncard) :
    Fintype.card ({x : V // x ∈ S} ⊕ Bool) < Fintype.card V := by
  have h1 := fourCutGlue_card_eq S
  have h2 := ncard_add_ncard_compl_local S
  omega

private lemma mem_edgeCut_iff_cutEndpoints {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hE : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    (u : {x : V // x ∈ S}) (w : V) (hw : w ∈ Sᶜ) :
    G.Adj u.1 w ↔ ∃ i : Fin 4, u = v' i ∧ w = (v'' i).1 := by
  refine ⟨fun huw ↦ ?_, fun ⟨i, h1, h2⟩ ↦ h1 ▸ h2 ▸ hadj i⟩
  have he : s(u.1, w) ∈ edgeCut G S := ⟨huw, Sym2.crosses_mk_iff.mpr (Or.inl ⟨u.2, hw⟩)⟩
  rw [hE] at he; obtain ⟨i, hi⟩ := he
  refine ⟨i, ?_⟩
  rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨Subtype.ext h1, h2⟩
  · exact absurd (h1 ▸ u.2) (v'' i).2

/-- Gluing a side `S` of a 4-edge-cut of a cubic graph along four distinct cut endpoints
produces a cubic graph. -/
theorem IsCubic.fourCutGlue_isCubic {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv' : Function.Injective v')
    (hE : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    {a b c d : {x : V // x ∈ S}}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ u : {x : V // x ∈ S}, (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) :
    IsCubic (fourCutGlue G S a b c d) := by
  classical
  let H := fourCutGlue G S a b c d
  intro z
  rcases z with u | p
  · have hdeg_eq : (H.neighborSet (Sum.inl u)).encard = (G.neighborSet u.1).encard := by
      let toF : H.neighborSet (Sum.inl u) → G.neighborSet u.1 := fun ⟨y, hy⟩ ↦
        match y, hy with
        | Sum.inl w, hw => ⟨w.1, hw⟩
        | Sum.inr false, hf =>
          have hmem : ∃ i, u = v' i := (hcov u).mpr (by
            rcases (fourCutGlue_adj_inl_false G S a b c d u).mp hf with hua | hub
            · exact Or.inl hua
            · exact Or.inr (Or.inl hub))
          ⟨(v'' hmem.choose).1, (mem_neighborSet _ _ _).mpr
            (congrArg Subtype.val hmem.choose_spec ▸ hadj hmem.choose)⟩
        | Sum.inr true, ht =>
          have hmem : ∃ i, u = v' i := (hcov u).mpr (by
            rcases (fourCutGlue_adj_inl_true G S a b c d u).mp ht with huc | hud
            · exact Or.inr (Or.inr (Or.inl huc))
            · exact Or.inr (Or.inr (Or.inr hud)))
          ⟨(v'' hmem.choose).1, (mem_neighborSet _ _ _).mpr
            (congrArg Subtype.val hmem.choose_spec ▸ hadj hmem.choose)⟩
      let invF : G.neighborSet u.1 → H.neighborSet (Sum.inl u) := fun ⟨w, hw⟩ ↦
        if hwS : w ∈ S then ⟨Sum.inl ⟨w, hwS⟩, hw⟩
        else (by
          have huab : u = a ∨ u = b ∨ u = c ∨ u = d :=
            (hcov u).mp (let ⟨i, hi, _⟩ :=
              (mem_edgeCut_iff_cutEndpoints hE hadj u w hwS).mp hw; ⟨i, hi⟩)
          exact if h1 : u = a ∨ u = b then ⟨Sum.inr false, h1⟩
          else ⟨Sum.inr true, by tauto⟩)
      have hleft : ∀ y : H.neighborSet (Sum.inl u), invF (toF y) = y := by
        rintro ⟨y, hy⟩; apply Subtype.ext
        rcases y with w | p
        · simp [toF, invF, w.2]
        · cases p
          · have hmem : ∃ i, u = v' i := (hcov u).mpr (by
              rcases (fourCutGlue_adj_inl_false G S a b c d u).mp hy with hua | hub <;> tauto)
            have hwSc : (v'' hmem.choose).1 ∉ S := (v'' hmem.choose).2
            have h1 : u = a ∨ u = b := hy
            simp [toF, invF, hwSc, h1]
          · have hmem : ∃ i, u = v' i := (hcov u).mpr (by
              rcases (fourCutGlue_adj_inl_true G S a b c d u).mp hy with huc | hud <;> tauto)
            have hwSc : (v'' hmem.choose).1 ∉ S := (v'' hmem.choose).2
            have h1 : ¬ (u = a ∨ u = b) := by
              rcases (fourCutGlue_adj_inl_true G S a b c d u).mp hy with huc | hud <;>
                rintro (h | h)
              · exact hac (h.symm.trans huc)
              · exact hbc (h.symm.trans huc)
              · exact had (h.symm.trans hud)
              · exact hbd (h.symm.trans hud)
            simp [toF, invF, hwSc, h1]
      have hright : ∀ y : G.neighborSet u.1, toF (invF y) = y := by
        rintro ⟨w, hw⟩; apply Subtype.ext
        by_cases hwS : w ∈ S
        · simp [invF, toF, hwS]
        · obtain ⟨i, hui, hwi⟩ := (mem_edgeCut_iff_cutEndpoints hE hadj u w hwS).mp hw
          have huab : u = a ∨ u = b ∨ u = c ∨ u = d := (hcov u).mp ⟨i, hui⟩
          by_cases h1 : u = a ∨ u = b
          · simp only [invF, hwS, ↓reduceDIte, h1, toF]
            have hmem : ∃ j, u = v' j := ⟨i, hui⟩
            exact (hv' (hmem.choose_spec.symm.trans hui)) ▸ hwi.symm
          · simp only [invF, hwS, ↓reduceDIte, h1, toF]
            have hmem : ∃ j, u = v' j := ⟨i, hui⟩
            exact (hv' (hmem.choose_spec.symm.trans hui)) ▸ hwi.symm
      rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
      exact ENat.card_congr ⟨toF, invF, hleft, hright⟩
    exact hdeg_eq.trans (hG u.1)
  · cases p
    · have hset : H.neighborSet (Sum.inr false) = {Sum.inl a, Sum.inl b, Sum.inr true} := by
        ext y; rcases y with w | q
        · simp [H]
        · cases q <;> simp [H]
      rw [hset, Set.encard_insert_of_notMem (by simp [hab]),
        Set.encard_insert_of_notMem (by simp), Set.encard_singleton]; rfl
    · have hset : H.neighborSet (Sum.inr true) = {Sum.inl c, Sum.inl d, Sum.inr false} := by
        ext y; rcases y with w | q
        · simp [H]
        · cases q <;> simp [H]
      rw [hset, Set.encard_insert_of_notMem (by simp [hcd]),
        Set.encard_insert_of_notMem (by simp), Set.encard_singleton]; rfl

end FourCutStructure

/-! ### 2. Cyclic 3-Edge-Connectivity (EKK) and Triangles of `fourCutGlue` -/

section ConnectivityAndTriangles

variable {V : Type*}

private lemma edgeCut_T₀_split [Finite V] {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv' : Function.Injective v')
    (hE : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    {a b c d : {x : V // x ∈ S}}
    (T : Set ({x : V // x ∈ S} ⊕ Bool)) :
    let H := fourCutGlue G S a b c d
    let T₀ : Set V := Subtype.val '' {u : {x : V // x ∈ S} | Sum.inl u ∈ T}
    let H_in : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool)) :=
      edgeCut H T ∩ Set.range (Sym2.map Sum.inl)
    let C_in : Set (Fin 4) := {i : Fin 4 | Sum.inl (v' i) ∈ T}
    (edgeCut G T₀).ncard = H_in.ncard + C_in.ncard := by
  classical
  intro H T₀ H_in C_in
  let E_in : Set (Sym2 V) := {e ∈ edgeCut G T₀ | ∀ z ∈ e, z ∈ S}
  let E_cr : Set (Sym2 V) := {e ∈ edgeCut G T₀ | ∃ z ∈ e, z ∈ Sᶜ}
  have hpart : edgeCut G T₀ = E_in ∪ E_cr := by
    ext e; simp only [E_in, E_cr, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro he; by_cases h : ∀ z ∈ e, z ∈ S
      · exact Or.inl ⟨he, h⟩
      · push Not at h; exact Or.inr ⟨he, h⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj : Disjoint E_in E_cr := Set.disjoint_left.mpr fun _ h₁ ⟨_, z, hz, hzSc⟩ ↦
    hzSc (h₁.2 z hz)
  have hEin_eq : E_in.ncard = H_in.ncard := by
    have hinj : Set.InjOn (Sym2.map (Sum.inl : {x : V // x ∈ S} → {x : V // x ∈ S} ⊕ Bool))
        (Sym2.map Subtype.val ⁻¹' E_in) :=
      (Sym2.map.injective (Sum.inl_injective (β := Bool))).injOn
    have himg : Sym2.map (Sum.inl : {x : V // x ∈ S} → {x : V // x ∈ S} ⊕ Bool) ''
        (Sym2.map Subtype.val ⁻¹' E_in) = H_in := by
      ext e; induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [H_in, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, mem_edgeCut_iff,
          mem_edgeSet, Set.mem_range]
        have hT₀_mem : ∀ z : {x : V // x ∈ S}, z.1 ∈ T₀ ↔ Sum.inl z ∈ T := fun z ↦
          ⟨fun ⟨b, hb, hbz⟩ ↦ (Subtype.ext hbz) ▸ hb, fun h ↦ ⟨z, h, rfl⟩⟩
        refine ⟨?_, ?_⟩
        · rintro ⟨e₀, ⟨he₀, _⟩, he₀_eq⟩
          induction e₀ using Sym2.inductionOn with
          | _ u w =>
            rw [Sym2.map_mk] at he₀_eq
            have he₁ : s(u.1, w.1) ∈ edgeCut G T₀ := he₀
            rcases Sym2.eq_iff.mp he₀_eq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨(show G.Adj u.1 w.1 from he₁.1),
                by simpa [Sym2.crosses_mk_iff, hT₀_mem] using he₁.2⟩,
                s(u, w), Sym2.map_mk Sum.inl u w⟩
            · exact ⟨⟨(show G.Adj w.1 u.1 from he₁.1.symm),
                by simpa [Sym2.crosses_mk_iff, hT₀_mem, or_comm] using he₁.2⟩,
                s(u, w), he₀_eq ▸ Sym2.map_mk Sum.inl u w⟩
        · rintro ⟨⟨hxy, hcr⟩, e₀, he₀⟩
          induction e₀ using Sym2.inductionOn with
          | _ u w =>
            rw [Sym2.map_mk] at he₀
            rcases Sym2.eq_iff.mp he₀.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨s(u, w), ⟨⟨(show G.Adj u.1 w.1 from hxy),
                by simpa [Sym2.crosses_mk_iff, hT₀_mem] using hcr⟩, fun z hz ↦
                by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.prop _⟩,
                Sym2.map_mk Sum.inl u w⟩
            · exact ⟨s(w, u), ⟨⟨(show G.Adj w.1 u.1 from hxy),
                by simpa [Sym2.crosses_mk_iff, hT₀_mem, or_comm] using hcr⟩,
                fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.prop _⟩,
                Sym2.map_mk Sum.inl w u⟩
    have hinj2 : Set.InjOn (Sym2.map (Subtype.val : {x : V // x ∈ S} → V))
        (Sym2.map Subtype.val ⁻¹' E_in) :=
      (Sym2.map.injective Subtype.val_injective).injOn
    have himg2 : Sym2.map (Subtype.val : {x : V // x ∈ S} → V) ''
        (Sym2.map Subtype.val ⁻¹' E_in) = E_in := by
      ext e; induction e using Sym2.inductionOn with
      | _ p q =>
        simp only [Set.mem_image, Set.mem_preimage]
        refine ⟨fun ⟨e₀, he₀, h⟩ ↦ h ▸ he₀, fun hpq ↦ ?_⟩
        exact ⟨s(⟨p, hpq.2 p (Sym2.mem_mk_left _ _)⟩, ⟨q, hpq.2 q (Sym2.mem_mk_right _ _)⟩),
          hpq, rfl⟩
    rw [← himg2, Set.InjOn.ncard_image hinj2, ← himg, Set.InjOn.ncard_image hinj]
  have hEcr_eq : E_cr.ncard = C_in.ncard := by
    let g : Fin 4 → Sym2 V := fun i ↦ s((v' i).1, (v'' i).1)
    have hginj : Function.Injective g := fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv' (Subtype.ext h1)
      · exact absurd (h1 ▸ (v' i).2) (v'' j).2
    have himg : g '' C_in = E_cr := by
      ext e; induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [E_cr, C_in, Set.mem_image, Set.mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hiT, hij⟩
          have he₁ : s((v' i).1, (v'' i).1) ∈ edgeCut G T₀ := ⟨hadj i, Sym2.crosses_mk_iff.mpr
            (Or.inl ⟨⟨v' i, hiT, rfl⟩, fun ⟨u, _, hu⟩ ↦ (v'' i).2 (hu ▸ u.2)⟩)⟩
          dsimp [g] at hij; rw [← hij]
          exact ⟨he₁, (v'' i).1, Sym2.mem_mk_right _ _, (v'' i).2⟩
        · rintro ⟨⟨hxy, hcr⟩, z, hz, hzSc⟩
          have hcrossS : s(x, y) ∈ edgeCut G S := by
            refine ⟨hxy, Sym2.crosses_mk_iff.mpr ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact Or.inr ⟨(Sym2.crosses_mk_iff.mp hcr).elim
                (fun ⟨hxT₀, _⟩ ↦ absurd (by obtain ⟨u, _, hu⟩ := hxT₀; exact hu ▸ u.2) hzSc)
                (fun ⟨⟨u, _, hu⟩, _⟩ ↦ hu ▸ u.2), hzSc⟩
            · exact Or.inl ⟨(Sym2.crosses_mk_iff.mp hcr).elim
                (fun ⟨⟨u, _, hu⟩, _⟩ ↦ hu ▸ u.2)
                (fun ⟨hyT₀, _⟩ ↦ absurd (by obtain ⟨u, _, hu⟩ := hyT₀; exact hu ▸ u.2) hzSc), hzSc⟩
          rw [hE] at hcrossS; obtain ⟨i, hi⟩ := hcrossS
          refine ⟨i, ?_, hi.symm⟩
          have hmem : (v' i).1 ∈ T₀ := by
            rcases Sym2.crosses_mk_iff.mp hcr with ⟨⟨u, huT, hu⟩, _⟩ | ⟨⟨u, huT, hu⟩, _⟩
            · rcases Sym2.eq_iff.mp hi with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact ⟨u, huT, hu.trans h1⟩
              · exact absurd (h1 ▸ hu ▸ u.2) (v'' i).2
            · rcases Sym2.eq_iff.mp hi with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact absurd (h2 ▸ hu ▸ u.2) (v'' i).2
              · exact ⟨u, huT, hu.trans h2⟩
          obtain ⟨u, huT, hu⟩ := hmem
          rwa [show v' i = u from Subtype.ext hu.symm]
    rw [← himg, Set.ncard_image_of_injective _ hginj]
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hEin_eq, hEcr_eq]

private lemma fourCutGlue_Hout_lower_bound [Finite V] {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} (hv' : Function.Injective v')
    {a b c d : {x : V // x ∈ S}}
    (hcov : ∀ u : {x : V // x ∈ S}, (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d)
    (T : Set ({x : V // x ∈ S} ⊕ Bool)) (hf : Sum.inr false ∉ T) (ht : Sum.inr true ∉ T) :
    {i : Fin 4 | Sum.inl (v' i) ∈ T}.ncard ≤
      (edgeCut (fourCutGlue G S a b c d) T \ Set.range (Sym2.map Sum.inl)).ncard := by
  classical
  let H := fourCutGlue G S a b c d
  let φ : Fin 4 → Sym2 ({x : V // x ∈ S} ⊕ Bool) := fun i ↦
    s(Sum.inl (v' i), Sum.inr (if v' i = c ∨ v' i = d then true else false))
  have hinj : Function.Injective φ := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hv' (Sum.inl.inj h1)
    · cases h1
  have hmap : φ '' {i : Fin 4 | Sum.inl (v' i) ∈ T} ⊆
      edgeCut H T \ Set.range (Sym2.map Sum.inl) := by
    rintro _ ⟨i, hiT, rfl⟩
    have hcov_i := (hcov (v' i)).mp ⟨i, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hcd' : v' i = c ∨ v' i = d
      · simp only [φ, hcd', ↓reduceIte]; exact hcd'
      · simp only [φ, hcd', ↓reduceIte]; change v' i = a ∨ v' i = b; tauto
    · rw [Sym2.crosses_mk_iff]; left; refine ⟨hiT, ?_⟩
      split_ifs <;> [exact ht; exact hf]
    · rintro ⟨e₀, he₀⟩
      induction e₀ using Sym2.inductionOn with | _ x y =>
        rw [Sym2.map_mk] at he₀
        rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  rw [← Set.ncard_image_of_injective _ hinj]
  have : Fintype V := Fintype.ofFinite V
  exact Set.ncard_le_ncard hmap (Set.finite_univ.subset (Set.subset_univ _))

private lemma not_edgeCut_le_two_of_no_inr [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h4 : IsCyclicallyEdgeConnected G 4) {S : Set V} (hSc4 : 4 ≤ Sᶜ.ncard)
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv' : Function.Injective v')
    (hE : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1) {a b c d : {x : V // x ∈ S}}
    (hcov : ∀ u : {x : V // x ∈ S}, (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d)
    (T' : Set ({x : V // x ∈ S} ⊕ Bool)) (hT'ne : T'.Nonempty)
    (hf : Sum.inr false ∉ T') (ht : Sum.inr true ∉ T')
    (hT'cut : (edgeCut (fourCutGlue G S a b c d) T').ncard ≤ 2) : False := by
  classical
  let T₀ : Set V := Subtype.val '' {u : {x : V // x ∈ S} | Sum.inl u ∈ T'}
  have hT₀ne : T₀.Nonempty := by
    obtain ⟨z, hz⟩ := hT'ne; rcases z with u | p
    · exact ⟨u.1, u, hz, rfl⟩
    · cases p <;> [exact (hf hz).elim; exact (ht hz).elim]
  have hT₀cne : T₀ᶜ.Nonempty := by
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Sᶜ.ncard ≠ 0)
    exact ⟨w, fun ⟨u, _, hu⟩ ↦ hw (hu ▸ u.2)⟩
  have hsplit := edgeCut_T₀_split (a := a) (b := b) (c := c) (d := d) hv' hE hadj T'
  have hlow := fourCutGlue_Hout_lower_bound (G := G) hv' hcov T' hf ht
  have hdisj : Disjoint (edgeCut (fourCutGlue G S a b c d) T' ∩ Set.range (Sym2.map Sum.inl))
      (edgeCut (fourCutGlue G S a b c d) T' \ Set.range (Sym2.map Sum.inl)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hHsplit : (edgeCut (fourCutGlue G S a b c d) T').ncard =
      (edgeCut (fourCutGlue G S a b c d) T' ∩ Set.range (Sym2.map Sum.inl)).ncard +
      (edgeCut (fourCutGlue G S a b c d) T' \ Set.range (Sym2.map Sum.inl)).ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.finite_univ.subset (Set.subset_univ _))
      (Set.finite_univ.subset (Set.subset_univ _)), Set.inter_union_sdiff]
  have hge3 := hG.three_le_ncard_edgeCut_of_isCyclicallyEdgeConnected_three (h4.anti (by omega))
    hT₀ne hT₀cne
  dsimp only [T₀] at hge3; dsimp only at hsplit
  omega

private lemma not_edgeCut_le_two_of_false_in_true_out [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) {S : Set V} (hSc4 : 4 ≤ Sᶜ.ncard)
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv' : Function.Injective v')
    (hE : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    {a b c d : {x : V // x ∈ S}}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcov : ∀ u : {x : V // x ∈ S}, (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d)
    (T' : Set ({x : V // x ∈ S} ⊕ Bool))
    (hf : Sum.inr false ∈ T') (ht : Sum.inr true ∉ T')
    (hcutT' : (edgeCut (fourCutGlue G S a b c d) T').ncard ≤ 2) : False := by
  classical
  let T₀ : Set V := Subtype.val '' {u : {x : V // x ∈ S} | Sum.inl u ∈ T'}
  let H_in := edgeCut (fourCutGlue G S a b c d) T' ∩ Set.range (Sym2.map Sum.inl)
  let H_out := edgeCut (fourCutGlue G S a b c d) T' \ Set.range (Sym2.map Sum.inl)
  have hsplit := edgeCut_T₀_split (a := a) (b := b) (c := c) (d := d) hv' hE hadj T'
  dsimp only at hsplit
  have hdisj_io : Disjoint H_in H_out := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hHsplit : (edgeCut (fourCutGlue G S a b c d) T').ncard = H_in.ncard + H_out.ncard := by
    rw [← Set.ncard_union_eq hdisj_io (Set.finite_univ.subset (Set.subset_univ _))
      (Set.finite_univ.subset (Set.subset_univ _)), Set.inter_union_sdiff]
  let e_ft : Sym2 ({x : V // x ∈ S} ⊕ Bool) := s(Sum.inr false, Sum.inr true)
  have he_ft : e_ft ∈ H_out :=
    ⟨⟨(fourCutGlue_adj_inr_inr G S a b c d false true).mpr (by decide),
      Sym2.crosses_mk_iff.mpr (Or.inl ⟨hf, ht⟩)⟩, by
      rintro ⟨e₀, he₀⟩; induction e₀ using Sym2.inductionOn with | _ x y =>
        rw [Sym2.map_mk] at he₀; rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩
  let S_ab_out : Set {x : V // x ∈ S} := {u ∈ ({a, b} : Set _) | Sum.inl u ∉ T'}
  let S_ab_in : Set {x : V // x ∈ S} := {u ∈ ({a, b} : Set _) | Sum.inl u ∈ T'}
  let S_cd_in : Set {x : V // x ∈ S} := {u ∈ ({c, d} : Set _) | Sum.inl u ∈ T'}
  have hC_eq : {i : Fin 4 | Sum.inl (v' i) ∈ T'}.ncard = S_ab_in.ncard + S_cd_in.ncard := by
    have himg : v' '' {i : Fin 4 | Sum.inl (v' i) ∈ T'} = S_ab_in ∪ S_cd_in := by
      ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, S_ab_in, S_cd_in]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hiT, rfl⟩; have := (hcov (v' i)).mp ⟨i, rfl⟩; tauto
      · rintro (⟨h1, huT⟩ | ⟨h1, huT⟩) <;>
          [obtain ⟨i, hi⟩ := (hcov u).mpr (by tauto); obtain ⟨i, hi⟩ := (hcov u).mpr (by tauto)] <;>
          exact ⟨i, hi ▸ huT, hi.symm⟩
    have hdisj : Disjoint S_ab_in S_cd_in := Set.disjoint_left.mpr fun u h₁ h₂ ↦ by
      rcases h₁.1 with rfl | rfl <;> rcases h₂.1 with h | h <;>
        first | exact hac h | exact had h | exact hbc h | exact hbd h
    rw [← Set.ncard_image_of_injective _ hv', himg,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hab_sum : S_ab_in.ncard + S_ab_out.ncard = 2 := by
    have hun : S_ab_in ∪ S_ab_out = ({a, b} : Set _) := by
      ext u; simp only [S_ab_in, S_ab_out, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_cases h : Sum.inl u ∈ T' <;> tauto
    have hdisj : Disjoint S_ab_in S_ab_out := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hun,
      Set.ncard_insert_of_notMem (by simp [hab]), Set.ncard_singleton]
  let ψ_ab : {x : V // x ∈ S} → Sym2 ({x : V // x ∈ S} ⊕ Bool) := fun u ↦
    s(Sum.inl u, Sum.inr false)
  let ψ_cd : {x : V // x ∈ S} → Sym2 ({x : V // x ∈ S} ⊕ Bool) := fun u ↦
    s(Sum.inl u, Sum.inr true)
  have hψ_ab_inj : Function.Injective ψ_ab := fun _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · cases h1
  have hψ_cd_inj : Function.Injective ψ_cd := fun _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · cases h1
  have hHout_lb : 1 + S_ab_out.ncard + S_cd_in.ncard ≤ H_out.ncard := by
    let A1 : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool)) := ψ_ab '' S_ab_out
    let A2 : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool)) := ψ_cd '' S_cd_in
    have hsub : insert e_ft (A1 ∪ A2) ⊆ H_out := by
      rintro e (rfl | ⟨u, ⟨hu, huT⟩, rfl⟩ | ⟨u, ⟨hu, huT⟩, rfl⟩)
      · exact he_ft
      · refine ⟨⟨by simpa [ψ_ab, fourCutGlue_adj_inl_false] using hu,
            Sym2.crosses_mk_iff.mpr (Or.inr ⟨hf, huT⟩)⟩, ?_⟩
        rintro ⟨e₀, he₀⟩; induction e₀ using Sym2.inductionOn with | _ x y =>
          rw [Sym2.map_mk] at he₀
          rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      · refine ⟨⟨by simpa [ψ_cd, fourCutGlue_adj_inl_true] using hu,
            Sym2.crosses_mk_iff.mpr (Or.inl ⟨huT, ht⟩)⟩, ?_⟩
        rintro ⟨e₀, he₀⟩; induction e₀ using Sym2.inductionOn with | _ x y =>
          rw [Sym2.map_mk] at he₀
          rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    have hnot : e_ft ∉ A1 ∪ A2 := by
      rintro (⟨u, _, h⟩ | ⟨u, _, h⟩) <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    have hdisj12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun _ ⟨u₁, _, h₁⟩ ⟨u₂, _, h₂⟩ ↦ by
      rw [← h₁] at h₂; rcases Sym2.eq_iff.mp h₂ with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    have hcard := Set.ncard_le_ncard hsub (Set.finite_univ.subset (Set.subset_univ _))
    rw [Set.ncard_insert_of_notMem hnot,
      Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ hψ_ab_inj, Set.ncard_image_of_injective _ hψ_cd_inj] at hcard
    omega
  dsimp only [H_in, H_out] at hHsplit hHout_lb
  have hSab_out_le1 : S_ab_out.ncard ≤ 1 := by omega
  rcases (by omega : S_ab_out.ncard = 1 ∨ S_ab_out.ncard = 0) with h1 | h0
  · have hcut1 : (edgeCut G T₀).ncard = 1 := by dsimp only [T₀]; omega
    have hT₀ne : T₀.Nonempty := by
      obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S_ab_in.ncard ≠ 0)
      exact ⟨u.1, u, hu.2, rfl⟩
    have hT₀cne : T₀ᶜ.Nonempty := by
      obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Sᶜ.ncard ≠ 0)
      exact ⟨w, fun ⟨u, _, hu⟩ ↦ hw (hu ▸ u.2)⟩
    have := hG.three_le_ncard_edgeCut_of_isCyclicallyEdgeConnected_three (h4.anti (by omega))
      hT₀ne hT₀cne
    omega
  · have hT₀cut : (edgeCut G T₀).ncard ≤ 3 := by dsimp only [T₀]; omega
    have ha_in : Sum.inl a ∈ T' := by
      by_contra hnot
      have : ({a} : Set _).ncard ≤ S_ab_out.ncard :=
        Set.ncard_le_ncard (fun x hx ↦ by subst hx; exact ⟨Or.inl rfl, hnot⟩) (Set.toFinite _)
      rw [Set.ncard_singleton] at this; omega
    have hb_in : Sum.inl b ∈ T' := by
      by_contra hnot
      have : ({b} : Set _).ncard ≤ S_ab_out.ncard :=
        Set.ncard_le_ncard (fun x hx ↦ by subst hx; exact ⟨Or.inr rfl, hnot⟩) (Set.toFinite _)
      rw [Set.ncard_singleton] at this; omega
    have hT₀3 : 3 ≤ T₀.ncard := by
      by_contra! hlt
      have hne_ab : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      have h2le : 2 ≤ T₀.ncard := by
        have hsub : ({a.1, b.1} : Set V) ⊆ T₀ := by
          rintro x (rfl | rfl) <;> [exact ⟨a, ha_in, rfl⟩; exact ⟨b, hb_in, rfl⟩]
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_insert_of_notMem (by simp [hne_ab]), Set.ncard_singleton] at hle
      have hT₀2 : T₀.ncard = 2 := by omega
      have hT₀_eq : T₀ = {a.1, b.1} := (Set.eq_of_subset_of_ncard_le
        (by rintro x (rfl | rfl) <;> [exact ⟨a, ha_in, rfl⟩; exact ⟨b, hb_in, rfl⟩])
        (by rw [Set.ncard_insert_of_notMem (by simp [hne_ab]),
          Set.ncard_singleton, hT₀2])).symm
      have he_le1 : (G.induce T₀).edgeSet.ncard ≤ 1 := by
        have hle := Set.ncard_le_ncard (s := Sym2.map Subtype.val '' (G.induce T₀).edgeSet)
          (t := {s(a.1, b.1)}) (by
            rintro _ ⟨e, he, rfl⟩
            induction e using Sym2.inductionOn with | _ x y =>
              have hx : x.1 = a.1 ∨ x.1 = b.1 := by simpa [hT₀_eq] using x.2
              have hy : y.1 = a.1 ∨ y.1 = b.1 := by simpa [hT₀_eq] using y.2
              rcases hx with hxa | hxb <;> rcases hy with hya | hyb
              · exact ((he : G.Adj x.1 y.1).ne (hxa.trans hya.symm)).elim
              · simp [hxa, hyb]
              · simp [hxb, hya, Sym2.eq_swap]
              · exact ((he : G.Adj x.1 y.1).ne (hxb.trans hyb.symm)).elim)
        rwa [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
          Set.ncard_singleton] at hle
      have := hG.sum_degree_induce_add_edgeCut T₀
      omega
    have hT₀c3 : 3 ≤ T₀ᶜ.ncard := by
      have hsub : Sᶜ ⊆ T₀ᶜ := fun x hxSc ⟨u, _, hu⟩ ↦ hxSc (hu ▸ u.2)
      exact le_trans (by omega) (Set.ncard_le_ncard hsub (Set.toFinite _))
    have hcyc : IsCyclicEdgeCut G T₀ :=
      ⟨hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three hT₀3 hT₀cut,
        hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three hT₀c3
          (by rwa [edgeCut_compl])⟩
    have := h4.le_ncard_edgeCut_of_isCyclicEdgeCut hcyc
    omega

/-- In `fourCutGlue`, when `G` is finite, cubic, and cyclically 4-edge-connected, any `fourCutGlue`
across a cyclic 4-edge-cut is cyclically 3-edge-connected. -/
theorem IsCubic.isCyclicallyEdgeConnected_three_fourCutGlue [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) {S : Set V} [Fintype S]
    (hS : IsCyclicEdgeCut G S) (hcut : (edgeCut G S).ncard = 4)
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv' : Function.Injective v')
    (hE : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    {a b c d : {x : V // x ∈ S}}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ u : {x : V // x ∈ S}, (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) :
    IsCyclicallyEdgeConnected (fourCutGlue G S a b c d) 3 := by
  have hH_cub := hG.fourCutGlue_isCubic hv' hE hadj hab hac had hbc hbd hcd hcov
  have : Nonempty ({x : V // x ∈ S} ⊕ Bool) := ⟨Sum.inr false⟩
  rw [hH_cub.isCyclicallyEdgeConnected_three_iff]
  obtain ⟨_, hSc4⟩ := hG.four_le_ncard_of_isCyclicEdgeCut_eq_four hS hcut
  intro T hT; by_contra! hlt
  have hTne : T.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h; exact hT.1 fun {u} _ _ ↦ u.2
  have hTcne : Tᶜ.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hT.2 (by rw [h]; exact fun {u} _ _ ↦ u.2)
  by_cases hf : Sum.inr false ∈ T <;> by_cases ht : Sum.inr true ∈ T
  · exact not_edgeCut_le_two_of_no_inr hG h4 hSc4 hv' hE hadj hcov
      Tᶜ hTcne (fun h ↦ h hf) (fun h ↦ h ht) (by rw [edgeCut_compl]; omega)
  · exact not_edgeCut_le_two_of_false_in_true_out hG h4 hSc4 hv' hE hadj hab hac had hbc hbd hcov
      T hf ht (by omega)
  · exact not_edgeCut_le_two_of_false_in_true_out hG h4 hSc4 hv' hE hadj hab hac had hbc hbd hcov
      Tᶜ hf (by simpa using ht) (by rw [edgeCut_compl]; omega)
  · exact not_edgeCut_le_two_of_no_inr hG h4 hSc4 hv' hE hadj hcov
      T hTne hf ht (by omega)

private lemma fourCutGlue_triangle_false_case {G : SimpleGraph V} {S : Set V}
    {a b c d : {x : V // x ∈ S}} {u₁ u₂ : {x : V // x ∈ S}}
    (h12 : (fourCutGlue G S a b c d).Adj (Sum.inl u₁) (Sum.inl u₂))
    (h1f : (fourCutGlue G S a b c d).Adj (Sum.inl u₁) (Sum.inr false))
    (h2f : (fourCutGlue G S a b c d).Adj (Sum.inl u₂) (Sum.inr false)) :
    ({Sum.inl u₁, Sum.inl u₂, Sum.inr false} : Set ({x : V // x ∈ S} ⊕ Bool)) =
      {Sum.inl a, Sum.inl b, Sum.inr false} ∧ G.Adj a.1 b.1 := by
  have hu12 : u₁ ≠ u₂ := fun h ↦ h12.ne (congrArg Sum.inl h)
  rcases (fourCutGlue_adj_inl_false G S a b c d u₁).mp h1f with h₁ | h₁ <;>
    rcases (fourCutGlue_adj_inl_false G S a b c d u₂).mp h2f with h₂ | h₂ <;>
    rw [h₁, h₂] at hu12 h12 ⊢
  · exact (hu12 rfl).elim
  · exact ⟨rfl, h12⟩
  · exact ⟨by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, h12.symm⟩
  · exact (hu12 rfl).elim

private lemma simpleCycle_edges_of_three_verts {G : SimpleGraph V} {T : SimpleCycle G}
    {p q r : V} (hverts : (cycleVerts T) = {p, q, r}) (hT : T.length = 3) :
    (T.edges : Set (Sym2 V)) = {s(p, q), s(p, r), s(q, r)} := by
  classical
  have hsub : T.edges ⊆ ({s(p, q), s(p, r), s(q, r)} : Finset (Sym2 V)) := fun e he ↦ by
    induction e using Sym2.inductionOn with | _ x y =>
      have hx : x = p ∨ x = q ∨ x = r := by
        have h : x ∈ ({p, q, r} : Set V) :=
          hverts ▸ (⟨s(x, y), he, Sym2.mem_mk_left x y⟩ : x ∈ cycleVerts T)
        simpa using h
      have hy : y = p ∨ y = q ∨ y = r := by
        have h : y ∈ ({p, q, r} : Set V) :=
          hverts ▸ (⟨s(x, y), he, Sym2.mem_mk_right x y⟩ : y ∈ cycleVerts T)
        simpa using h
      have hne : x ≠ y := (T.edges_subset_edgeSet he).ne
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | simp [Sym2.eq_swap]
  have hcard : ({s(p, q), s(p, r), s(q, r)} : Finset (Sym2 V)).card ≤ 3 :=
    Finset.card_le_three
  have hlen : T.edges.card = 3 := hT
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  simpa using congrArg (fun s : Finset (Sym2 V) ↦ (s : Set (Sym2 V))) heq

/-- When `G` is triangle-free, every triangle in `fourCutGlue G S a b c d` (for pairwise distinct
`a, b, c, d`) is either `{Sum.inl a, Sum.inl b, Sum.inr false}` or
`{Sum.inl c, Sum.inl d, Sum.inr true}`, and forces the corresponding edge `ab` or `cd` in `G`. -/
theorem fourCutGlue_triangle_verts {G : SimpleGraph V}
    (htri : ∀ C : SimpleCycle G, C.length ≠ 3) {S : Set V}
    {a b c d : {x : V // x ∈ S}}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {T : SimpleCycle (fourCutGlue G S a b c d)} (hT : T.length = 3) :
    ((cycleVerts T) = {Sum.inl a, Sum.inl b, Sum.inr false} ∧ G.Adj a.1 b.1 ∧
      (T.edges : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))) =
        {s(Sum.inl a, Sum.inl b), s(Sum.inl a, Sum.inr false),
          s(Sum.inl b, Sum.inr false)}) ∨
    ((cycleVerts T) = {Sum.inl c, Sum.inl d, Sum.inr true} ∧ G.Adj c.1 d.1 ∧
      (T.edges : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))) =
        {s(Sum.inl c, Sum.inl d), s(Sum.inl c, Sum.inr true),
          s(Sum.inl d, Sum.inr true)}) := by
  classical
  let H := fourCutGlue G S a b c d
  obtain ⟨u, w, hw, rfl⟩ := T.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hT
  have hno_tri : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z := fun x y z hxy hyz hxz ↦ by
    let cyc : G.Walk x x := Walk.cons hxy (Walk.cons hyz (Walk.cons hxz.symm Walk.nil))
    have hcyc : cyc.IsCycle := by
      rw [Walk.isCycle_def, Walk.isTrail_def]
      refine ⟨?_, by simp [cyc], by simp [cyc, hxy.ne.symm, hyz.ne, hxz.ne.symm]⟩
      simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hxy.ne h'.1) (fun h' ↦ hxz.ne h'.1),
        fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hxz.ne h'.1) (fun h' ↦ hyz.ne h'.2)⟩,
        fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hyz.ne h'.1) (fun h' ↦ hxy.ne h'.1.symm)⟩
    exact htri (SimpleCycle.ofWalk cyc hcyc) (by simp [cyc])
  have hno_both : ∀ (u₁ : {x : V // x ∈ S}) (p q : Bool),
      H.Adj (Sum.inl u₁) (Sum.inr p) → H.Adj (Sum.inr p) (Sum.inr q) →
      H.Adj (Sum.inr q) (Sum.inl u₁) → False := fun u₁ p q h1p hpq hq1 ↦ by
    have hpq' : p ≠ q := hpq; cases p <;> cases q <;> simp at hpq'
    · rcases (fourCutGlue_adj_inl_false G S a b c d u₁).mp h1p with h₁ | h₁ <;>
        rcases (fourCutGlue_adj_true_inl G S a b c d u₁).mp hq1 with h₂ | h₂ <;>
        [exact hac (h₁.symm.trans h₂); exact had (h₁.symm.trans h₂);
         exact hbc (h₁.symm.trans h₂); exact hbd (h₁.symm.trans h₂)]
    · rcases (fourCutGlue_adj_inl_true G S a b c d u₁).mp h1p with h₁ | h₁ <;>
        rcases (fourCutGlue_adj_false_inl G S a b c d u₁).mp hq1 with h₂ | h₂ <;>
        [exact hac (h₂.symm.trans h₁); exact hbc (h₂.symm.trans h₁);
         exact had (h₂.symm.trans h₁); exact hbd (h₂.symm.trans h₁)]
  have hperm_cd : ∀ u₁ u₂ : {x : V // x ∈ S}, H.Adj (Sum.inl u₁) (Sum.inl u₂) →
      H.Adj (Sum.inl u₁) (Sum.inr true) → H.Adj (Sum.inl u₂) (Sum.inr true) →
      ({Sum.inl u₁, Sum.inl u₂, Sum.inr true} : Set _) = {Sum.inl c, Sum.inl d, Sum.inr true} ∧
        G.Adj c.1 d.1 := fun u₁ u₂ h12 h1t h2t ↦ by
    let iso := fourCutGlueSwapPairs G S a b c d
    have hc := fourCutGlue_triangle_false_case (G := G) (S := S) (a := c) (b := d) (c := a) (d := b)
      (iso.map_adj_iff.mpr h12) (iso.map_adj_iff.mpr h1t) (iso.map_adj_iff.mpr h2t)
    refine ⟨?_, hc.2⟩
    ext t; rcases t with w | q
    · simpa [Set.mem_insert_iff] using (Set.ext_iff.mp hc.1 (Sum.inl w))
    · cases q <;> simp
  have hmk : ∀ {x y z : {x : V // x ∈ S} ⊕ Bool} (hxy : H.Adj x y) (hyz : H.Adj y z)
      (hzx : H.Adj z x),
      (({x, y, z} : Set _) = {Sum.inl a, Sum.inl b, Sum.inr false} ∧ G.Adj a.1 b.1) ∨
      (({x, y, z} : Set _) = {Sum.inl c, Sum.inl d, Sum.inr true} ∧ G.Adj c.1 d.1) := by
    intro x y z hxy hyz hzx
    rcases x with u₁ | p <;> rcases y with u₂ | q <;> rcases z with u₃ | r
    · exact (hno_tri u₁.1 u₂.1 u₃.1 hxy hyz hzx.symm).elim
    · cases r
      · exact Or.inl (fourCutGlue_triangle_false_case hxy hzx.symm hyz)
      · exact Or.inr (hperm_cd u₁ u₂ hxy hzx.symm hyz)
    · cases q
      · have hc := fourCutGlue_triangle_false_case hzx.symm hxy hyz.symm
        exact Or.inl ⟨(by rw [← hc.1]; ext t; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto), hc.2⟩
      · have hc := hperm_cd u₁ u₃ hzx.symm hxy hyz.symm
        exact Or.inr ⟨(by rw [← hc.1]; ext t; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto), hc.2⟩
    · exact (hno_both u₁ q r hxy hyz hzx).elim
    · cases p
      · have hc := fourCutGlue_triangle_false_case hyz hxy.symm hzx
        exact Or.inl ⟨(by rw [← hc.1]; ext t; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto), hc.2⟩
      · have hc := hperm_cd u₂ u₃ hyz hxy.symm hzx
        exact Or.inr ⟨(by rw [← hc.1]; ext t; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto), hc.2⟩
    · exact (hno_both u₂ r p hyz hzx hxy).elim
    · exact (hno_both u₃ p q hzx hxy hyz).elim
    · have hpq : p ≠ q := hxy; have hqr : q ≠ r := hyz; have hrp : r ≠ p := hzx
      cases p <;> cases q <;> cases r <;> simp at hpq hqr hrp
  match w with
  | .cons (v := y₁) hxy (.cons (v := z₁) hyz (.cons hzx .nil)) =>
    let C := SimpleCycle.ofWalk (Walk.cons hxy (Walk.cons hyz (Walk.cons hzx Walk.nil))) hw
    have hverts_eq : (cycleVerts C) = {u, y₁, z₁} := by
      ext t; simp only [C, mem_cycleVerts_iff, SimpleCycle.mem_edges_ofWalk_iff,
        Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨e, he, hte⟩ ↦ ?_, fun ht ↦ ?_⟩
      · rcases he with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hte <;> tauto
      · rcases ht with ht | ht | ht <;> rw [ht]
        · exact ⟨s(u, y₁), Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(u, y₁), Or.inl rfl, Sym2.mem_mk_right _ _⟩
        · exact ⟨s(y₁, z₁), Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
    have hlen3 : C.length = 3 := by simp [C]
    rcases hmk hxy hyz hzx with ⟨hvs, hadj'⟩ | ⟨hvs, hcd'⟩
    · left; refine ⟨hverts_eq.trans hvs, hadj',
        simpleCycle_edges_of_three_verts (hverts_eq.trans hvs) hlen3⟩
    · right; refine ⟨hverts_eq.trans hvs, hcd',
        simpleCycle_edges_of_three_verts (hverts_eq.trans hvs) hlen3⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil)
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp at hT

end ConnectivityAndTriangles

end Papers.arxiv_2309_06944
