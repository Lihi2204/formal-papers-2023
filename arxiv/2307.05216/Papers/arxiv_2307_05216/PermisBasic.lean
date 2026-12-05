module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2307_05216.KernelNetwork

/-!
# Graphs With a Permis: Simplicial Domination, Comparability Graphs, and Graph Composition

Formalization of Section 4.1 (and its proof in Appendix C, items 2, 3, and 4) together with the
corona-graph construction from Section 4.2 of Maximilien Gadouleau and David C. Kutner,
*"Words fixing the kernel network and maximum independent sets in graphs"*
(`arXiv:2307.05216v1`).

A **permis** for a simple graph $G = (V, E)$ is a permutation word of $V$ that fixes the kernel
network $\mathrm{K}(G)$. This module establishes three broad structural families of graphs that
admit a permis:

1. **Graphs dominated by simplicial vertices**: if the set of simplicial vertices of a finite
   graph $G$ is a dominating set, then it contains an independent dominating set (maximal
   independent set) $M$, and any permutation word visiting $M^{\mathrm{c}}$ before $M$ is a
   permis for $G$. As a corollary, the corona $H \circ K_1$ of any finite graph $H$ (in
   particular $C_7 \circ K_1$, which contains an induced heptagon $C_7$) has a permis.
2. **Comparability graphs**: every finite comparability graph (and in particular every complete
   graph and every bipartite graph) admits a permis obtained by ordering the vertices along a
   linear extension of an underlying partial order.
3. **Graph compositions (modular substitutions)**: if $H$ has a permis and each fiber graph
   $G_i$ ($i \in V(H)$, nonempty) has a permis, then the composition $H(G_1, \dots, G_n)$
   (`H.subst G`) has a permis. Special cases include disjoint unions (`G₁ ⊕g G₂`) and complete
   joins (`G₁.join G₂`).

## Main declarations

- **Simplicial neighborhoods and maximal independent sets of simplicial vertices**:
  `Papers.arxiv_2307_05216.IsSimplicial.closedNeighborSet_subset`,
  `Papers.arxiv_2307_05216.isSimplicial_iff_forall_closedNeighborSet_subset`,
  `Papers.arxiv_2307_05216.closedNeighborSet_eq_of_isSimplicial_of_adj`,
  `Papers.arxiv_2307_05216.lemma_simplicial_MIS`.
- **Closed-neighborhood inclusion criterion, simplicial domination, and corona graphs**:
  `Papers.arxiv_2307_05216.updateWord_kernelNet_apply_of_isIndepSet_visited`,
  `Papers.arxiv_2307_05216.isPermis_of_isIndepSet_closedNeighborSet_subset`,
  `Papers.arxiv_2307_05216.hasPermis_of_exists_isIndepSet_closedNeighborSet_subset`,
  `Papers.arxiv_2307_05216.hasPermis_of_isDominatingSet_isSimplicial`,
  `Papers.arxiv_2307_05216.isSimplicial_corona_unit_inr`,
  `Papers.arxiv_2307_05216.isDominatingSet_isSimplicial_corona_unit`,
  `Papers.arxiv_2307_05216.hasPermis_corona_unit`,
  `Papers.arxiv_2307_05216.hasPermis_cycleGraph_seven_corona_unit`.
- **Comparability graphs, complete graphs, and bipartite graphs**:
  `Papers.arxiv_2307_05216.hasPermis_comparabilityGraph`,
  `Papers.arxiv_2307_05216.hasPermis_of_isComparabilityGraph`,
  `Papers.arxiv_2307_05216.isComparabilityGraph_of_isIndepSet_compl`,
  `Papers.arxiv_2307_05216.hasPermis_of_isIndepSet_compl`,
  `Papers.arxiv_2307_05216.hasPermis_top`,
  `Papers.arxiv_2307_05216.hasPermis_bot`.
- **Graph composition (modular substitution), disjoint unions, and complete joins**:
  `Papers.arxiv_2307_05216.substWord`,
  `Papers.arxiv_2307_05216.substProj`,
  `Papers.arxiv_2307_05216.isPermis_substWord`,
  `Papers.arxiv_2307_05216.hasPermis_subst`,
  `Papers.arxiv_2307_05216.hasPermis_sum`,
  `Papers.arxiv_2307_05216.joinIsoSubst`,
  `Papers.arxiv_2307_05216.hasPermis_join`.

## Source correspondence

- Section 4, characterization of simplicial vertices via closed neighborhoods:
  `IsSimplicial.closedNeighborSet_subset`, `isSimplicial_iff_forall_closedNeighborSet_subset`.
- Appendix C, Lemma 1: `lemma_simplicial_MIS`.
- Section 4.1, Theorem 4 and Appendix C:
  - Item 2: `hasPermis_comparabilityGraph`,
    `hasPermis_of_isComparabilityGraph`, `isComparabilityGraph_of_isIndepSet_compl`,
    `hasPermis_of_isIndepSet_compl`, `hasPermis_top`.
  - Item 3: `isPermis_of_isIndepSet_closedNeighborSet_subset`,
    `hasPermis_of_exists_isIndepSet_closedNeighborSet_subset`,
    `hasPermis_of_isDominatingSet_isSimplicial`.
  - Item 4: `isPermis_substWord`, `hasPermis_subst`,
    `hasPermis_sum`, `hasPermis_join`.
- Section 4.2, pending-vertex / corona construction on graphs with an induced heptagon:
  `isSimplicial_corona_unit_inr`, `isDominatingSet_isSimplicial_corona_unit`,
  `hasPermis_corona_unit`, `hasPermis_cycleGraph_seven_corona_unit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Simplicial Vertices and Maximal Independent Sets of Simplicial Vertices -/

/-- If `s` is a simplicial vertex of `G` and `v ∈ N[s]`, then $N[s] \subseteq N[v]$. -/
theorem IsSimplicial.closedNeighborSet_subset {G : SimpleGraph V} {s v : V}
    (hs : G.IsSimplicial s) (hv : v ∈ G.closedNeighborSet s) :
    G.closedNeighborSet s ⊆ G.closedNeighborSet v := by
  intro u hu
  rw [mem_closedNeighborSet] at hv hu ⊢
  rcases hv with rfl | hsv
  · exact hu
  · rcases hu with rfl | hsu
    · exact Or.inr hsv.symm
    · by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr (hs hsv hsu (Ne.symm huv))

/-- A vertex `s` is simplicial in `G` if and only if $N[s] \subseteq N[v]$ for every
$v \in N[s]$. -/
theorem isSimplicial_iff_forall_closedNeighborSet_subset {G : SimpleGraph V} {s : V} :
    G.IsSimplicial s ↔
      ∀ v ∈ G.closedNeighborSet s, G.closedNeighborSet s ⊆ G.closedNeighborSet v := by
  refine ⟨fun hs _ hv ↦ IsSimplicial.closedNeighborSet_subset hs hv, fun h u hu v hv huv ↦ ?_⟩
  have hsub := h u (Or.inr hu) (Or.inr hv)
  rw [mem_closedNeighborSet] at hsub
  exact hsub.resolve_left huv.symm

/-- Two adjacent simplicial vertices in `G` have identical closed neighborhoods. -/
theorem closedNeighborSet_eq_of_isSimplicial_of_adj {G : SimpleGraph V} {s t : V}
    (hs : G.IsSimplicial s) (ht : G.IsSimplicial t) (hadj : G.Adj s t) :
    G.closedNeighborSet s = G.closedNeighborSet t :=
  Set.Subset.antisymm
    (IsSimplicial.closedNeighborSet_subset hs (Or.inr hadj))
    (IsSimplicial.closedNeighborSet_subset ht (Or.inr hadj.symm))

/-- If the set of simplicial vertices of a finite graph `G` is a dominating set, then it contains
an independent dominating set (maximal independent set) of `G`. -/
theorem lemma_simplicial_MIS [Finite V] {G : SimpleGraph V}
    (hdom : G.IsDominatingSet {v | G.IsSimplicial v}) :
    ∃ M : Set V, M ⊆ {v | G.IsSimplicial v} ∧ G.IsIndepDominatingSet M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S₀ : Finset V := Finset.univ.filter fun v ↦ G.IsSimplicial v
  have hS₀_coe : (S₀ : Set V) = {v | G.IsSimplicial v} := by
    ext v
    simp [S₀]
  suffices ∀ T : Finset V, (T : Set V) ⊆ {v | G.IsSimplicial v} →
      G.IsDominatingSet (T : Set V) →
      ∃ M : Set V, M ⊆ {v | G.IsSimplicial v} ∧ G.IsIndepDominatingSet M by
    exact this S₀ (by rw [hS₀_coe]) (by rwa [hS₀_coe])
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hTsub hTdom
    by_cases hInd : G.IsIndepSet (T : Set V)
    · exact ⟨T, hTsub, hInd, hTdom⟩
    · simp only [IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall] at hInd
      obtain ⟨t, ht, t', ht', htt', hadj⟩ := hInd
      have hadj' : G.Adj t t' := Classical.not_not.mp hadj
      let T' := T.erase t'
      have hssub : T' ⊂ T := Finset.erase_ssubset ht'
      have hT'sub : (T' : Set V) ⊆ {v | G.IsSimplicial v} :=
        (Finset.coe_subset.mpr (Finset.erase_subset t' T)).trans hTsub
      have htT' : t ∈ T' := Finset.mem_erase.mpr ⟨htt', ht⟩
      have hT'dom : G.IsDominatingSet (T' : Set V) := by
        intro u hu
        by_cases hut' : u = t'
        · subst hut'
          exact ⟨t, htT', hadj'.symm⟩
        · have huT : u ∉ (T : Set V) := fun huT ↦
            hu (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hut', huT⟩))
          obtain ⟨w, hwT, huw⟩ := hTdom u huT
          by_cases hwt' : w = t'
          · subst hwt'
            have hsim_t : G.IsSimplicial t := hTsub ht
            have hsim_t' : G.IsSimplicial w := hTsub ht'
            have hmem : u ∈ G.closedNeighborSet t := by
              rw [closedNeighborSet_eq_of_isSimplicial_of_adj hsim_t hsim_t' hadj']
              exact Or.inr huw.symm
            rcases hmem with rfl | htu
            · exact False.elim (hu htT')
            · exact ⟨t, htT', htu.symm⟩
          · exact ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwt', hwT⟩), huw⟩
      exact ih T' hssub hT'sub hT'dom

/-! ### 2. Closed-Neighborhood Inclusion Criterion, Theorem 4(3), and Corona Graphs -/

/-- When the set of vertices visited by `w` is an independent set of `G`, updating along `w` sets
every visited vertex `m ∈ visited w` to `kernelNet G z m`. -/
theorem updateWord_kernelNet_apply_of_isIndepSet_visited {G : SimpleGraph V} {w : List V}
    (hw : G.IsIndepSet (visited w)) (z : V → Bool) {m : V} (hm : m ∈ visited w) :
    updateWord (kernelNet G) w z m = kernelNet G z m := by
  induction w generalizing z with
  | nil => simp at hm
  | cons a w ih =>
    have hw' : G.IsIndepSet (visited w) := hw.mono (by simp)
    have hka : kernelNet G (updateVertex (kernelNet G) a z) m = kernelNet G z m := by
      rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
      refine forall_congr' fun u ↦ imp_congr_right fun hadj ↦ ?_
      have hua : u ≠ a := fun hua ↦
        hw hm (by simp) (G.ne_of_adj (hua ▸ hadj)) (hua ▸ hadj)
      rw [updateVertex_of_ne (kernelNet G) z hua]
    by_cases hmw : m ∈ visited w
    · rw [updateWord_cons, ih hw' _ hmw, hka]
    · simp only [visited_cons, Set.mem_insert_iff] at hm
      rcases hm with rfl | hmw'
      · rw [updateWord_cons, updateWord_apply_of_not_mem_visited hmw, updateVertex_self]
      · exact False.elim (hmw hmw')

/-- If `M` is an independent set of `G` such that every vertex `v` has some `m ∈ M` with
$N[m] \subseteq N[v]$, then any permutation word `w₁ ++ w₂` whose suffix `w₂` visits `M` is a
permis for `G`. -/
theorem isPermis_of_isIndepSet_closedNeighborSet_subset {G : SimpleGraph V} {M : Set V}
    (hind : G.IsIndepSet M)
    (hcov : ∀ v : V, ∃ m ∈ M, G.closedNeighborSet m ⊆ G.closedNeighborSet v)
    {w₁ w₂ : List V} (hp : IsPermutationWord (w₁ ++ w₂)) (hw₂ : visited w₂ = M) :
    IsPermis G (w₁ ++ w₂) := by
  refine ⟨hp, fun x ↦ ?_⟩
  rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet, updateWord_append]
  let z := updateWord (kernelNet G) w₁ x
  let y := updateWord (kernelNet G) w₂ z
  change G.IsIndepDominatingSet (ones y)
  have hy_ind : G.IsIndepSet (ones y) := by
    simpa [y, z, updateWord_append] using hp.prefixes (G := G) x
  refine ⟨hy_ind, fun v hv ↦ ?_⟩
  obtain ⟨m, hmM, hsub⟩ := hcov v
  have hm_vis : m ∈ visited w₂ := by rwa [hw₂]
  have hind_w₂ : G.IsIndepSet (visited w₂) := by rwa [hw₂]
  have hym : y m = kernelNet G z m :=
    updateWord_kernelNet_apply_of_isIndepSet_visited hind_w₂ z hm_vis
  have hkzy : kernelNet G z m = kernelNet G y m := by
    rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
    refine forall_congr' fun u ↦ imp_congr_right fun hadj ↦ ?_
    have huM : u ∉ visited w₂ := by
      rw [hw₂]
      exact fun huM ↦ hind hmM huM (G.ne_of_adj hadj) hadj
    rw [← updateWord_apply_of_not_mem_visited (F := kernelNet G) (x := z) huM]
  have hym' : y m = kernelNet G y m := hym.trans hkzy
  cases hmy : y m
  · have hky : kernelNet G y m = false := hym'.symm.trans hmy
    obtain ⟨u, hadj, hyu⟩ := kernelNet_eq_false_iff.mp hky
    have huv : u ∈ G.closedNeighborSet v := hsub (Or.inr hadj)
    rcases huv with rfl | hadj'
    · exact False.elim (hv hyu)
    · exact ⟨u, hyu, hadj'⟩
  · have hmv : m ∈ G.closedNeighborSet v := hsub (Or.inl rfl)
    rcases hmv with rfl | hadj
    · exact False.elim (hv hmy)
    · exact ⟨m, hmy, hadj⟩

/-- Existence of an independent set `M` satisfying the closed-neighborhood inclusion property
implies `HasPermis G` on any finite vertex type. -/
theorem hasPermis_of_exists_isIndepSet_closedNeighborSet_subset [Finite V] {G : SimpleGraph V}
    (hM : ∃ M : Set V, G.IsIndepSet M ∧
      ∀ v : V, ∃ m ∈ M, G.closedNeighborSet m ⊆ G.closedNeighborSet v) :
    HasPermis G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨M, hind, hcov⟩ := hM
  let s₁ : Finset V := Finset.univ.filter (· ∉ M)
  let s₂ : Finset V := Finset.univ.filter (· ∈ M)
  let w₁ : List V := s₁.toList
  let w₂ : List V := s₂.toList
  have hw₁ : visited w₁ = Mᶜ := by
    ext v
    simp [w₁, s₁]
  have hw₂ : visited w₂ = M := by
    ext v
    simp [w₂, s₂]
  have hdisj : w₁.Disjoint w₂ := by
    intro v hv₁ hv₂
    have h1 : v ∈ Mᶜ := by rwa [← hw₁]
    have h2 : v ∈ M := by rwa [← hw₂]
    exact h1 h2
  have hp : IsPermutationWord (w₁ ++ w₂) := by
    refine ⟨(s₁.nodup_toList.append s₂.nodup_toList) hdisj, fun v ↦ ?_⟩
    rw [List.mem_append]
    by_cases hv : v ∈ M
    · exact Or.inr (by simpa [w₂, s₂] using hv)
    · exact Or.inl (by simpa [w₁, s₁] using hv)
  exact ⟨w₁ ++ w₂, isPermis_of_isIndepSet_closedNeighborSet_subset hind hcov hp hw₂⟩

/-- If the set of simplicial vertices of a finite graph `G` is a dominating set, then `G` has a
permis. -/
theorem hasPermis_of_isDominatingSet_isSimplicial [Finite V] {G : SimpleGraph V}
    (hdom : G.IsDominatingSet {v | G.IsSimplicial v}) :
    HasPermis G := by
  obtain ⟨M, hMsim, hMind, hMdom⟩ := lemma_simplicial_MIS hdom
  refine hasPermis_of_exists_isIndepSet_closedNeighborSet_subset ⟨M, hMind, fun v ↦ ?_⟩
  by_cases hv : v ∈ M
  · exact ⟨v, hv, Set.Subset.rfl⟩
  · obtain ⟨m, hmM, hadj⟩ := hMdom v hv
    exact ⟨m, hmM, IsSimplicial.closedNeighborSet_subset (hMsim hmM) (Or.inr hadj.symm)⟩

/-- In the corona `H.corona (⊥ : SimpleGraph Unit)`, every pendant vertex `Sum.inr (v, ())` is
simplicial. -/
theorem isSimplicial_corona_unit_inr (H : SimpleGraph V) (p : V × Unit) :
    (H.corona (⊥ : SimpleGraph Unit)).IsSimplicial (Sum.inr p) := by
  rintro (u | q) hx (v | r) hy hxy
  · simp only [mem_neighborSet, corona_adj_inr_inl] at hx hy
    exact False.elim (hxy (by rw [← hx, ← hy]))
  · simp [mem_neighborSet] at hy
  · simp [mem_neighborSet] at hx
  · simp [mem_neighborSet] at hx

/-- In the corona `H.corona (⊥ : SimpleGraph Unit)`, the set of simplicial vertices is a
dominating set. -/
theorem isDominatingSet_isSimplicial_corona_unit (H : SimpleGraph V) :
    (H.corona (⊥ : SimpleGraph Unit)).IsDominatingSet
      {x | (H.corona (⊥ : SimpleGraph Unit)).IsSimplicial x} := by
  rintro (v | ⟨v, u⟩) hx
  · exact ⟨Sum.inr (v, ()), isSimplicial_corona_unit_inr H (v, ()), rfl⟩
  · exact False.elim (hx (isSimplicial_corona_unit_inr H (v, u)))

/-- Attaching a pendant vertex to every vertex of a finite graph `H` produces a graph
`H.corona (⊥ : SimpleGraph Unit)` that always has a permis. -/
theorem hasPermis_corona_unit [Finite V] (H : SimpleGraph V) :
    HasPermis (H.corona (⊥ : SimpleGraph Unit)) :=
  hasPermis_of_isDominatingSet_isSimplicial (isDominatingSet_isSimplicial_corona_unit H)

/-- The corona `(SimpleGraph.cycleGraph 7).corona (⊥ : SimpleGraph Unit)` contains an induced
heptagon $C_7$ (via `SimpleGraph.Embedding.coronaInl`) yet admits a permis. -/
theorem hasPermis_cycleGraph_seven_corona_unit :
    HasPermis ((SimpleGraph.cycleGraph 7).corona (⊥ : SimpleGraph Unit)) :=
  hasPermis_corona_unit (SimpleGraph.cycleGraph 7)

/-! ### 3. Comparability Graphs, Complete Graphs, and Bipartite Graphs -/

/-- Every finite subset `s` of a partially ordered type `V` admits a duplicate-free list `w`
visiting `s` in topological order: whenever `a, b ∈ s` satisfy `a < b` and `w = w₁ ++ b :: w₂`,
we have `a ∈ visited w₁`. -/
private lemma exists_topological_list [PartialOrder V] (s : Finset V) :
    ∃ w : List V, w.Nodup ∧ visited w = (s : Set V) ∧
      ∀ ⦃a b : V⦄, a ∈ s → b ∈ s → a < b →
        ∀ ⦃w₁ w₂ : List V⦄, w = w₁ ++ b :: w₂ → a ∈ visited w₁ := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨[], List.nodup_nil, by simp, ?_⟩
      intro a _ ha
      exact False.elim (Finset.notMem_empty a ha)
    · obtain ⟨m, hmin⟩ := s.exists_minimal hne
      have hm : m ∈ s := hmin.prop
      let s' := s.erase m
      have hssub : s' ⊂ s := Finset.erase_ssubset hm
      obtain ⟨w', hw'nodup, hw'vis, hw'ord⟩ := ih s' hssub
      have hm_not : m ∉ w' := by
        rw [← mem_visited_iff, hw'vis]
        simp [s']
      refine ⟨m :: w', List.nodup_cons.mpr ⟨hm_not, hw'nodup⟩, ?_, ?_⟩
      · rw [visited_cons, hw'vis, Finset.coe_erase, Set.insert_sdiff_self_of_mem hm]
      · intro a b ha hb hab w₁ w₂ hsplit
        have hbm : b ≠ m := fun hbm ↦ hmin.not_lt ha (hbm ▸ hab)
        cases w₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hsplit
          exact False.elim (hbm hsplit.1.symm)
        | cons x w₁' =>
          simp only [List.cons_append, List.cons.injEq] at hsplit
          rcases hsplit with ⟨rfl, hsplit'⟩
          rw [visited_cons, Set.mem_insert_iff]
          by_cases ham : a = m
          · exact Or.inl ham
          · have ha' : a ∈ s' := Finset.mem_erase.mpr ⟨ham, ha⟩
            have hb' : b ∈ s' := Finset.mem_erase.mpr ⟨hbm, hb⟩
            exact Or.inr (hw'ord ha' hb' hab hsplit')

/-- Every finite partially ordered type `V` admits a topological permutation word `w` such that
every `v : V` splits `w = w₁ ++ v :: w₂` with all strict predecessors in `visited w₁` and all
strict successors in `visited w₂`. -/
private lemma exists_topological_permutationWord [Finite V] [PartialOrder V] :
    ∃ w : List V, IsPermutationWord w ∧
      ∀ v : V, ∃ w₁ w₂ : List V, w = w₁ ++ v :: w₂ ∧
        v ∉ visited w₁ ∧ v ∉ visited w₂ ∧
        (∀ u < v, u ∈ visited w₁) ∧ (∀ u > v, u ∈ visited w₂) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨w, hnodup, hvis, hord⟩ := exists_topological_list (Finset.univ : Finset V)
  have hperm : IsPermutationWord w := by
    refine ⟨hnodup, fun v ↦ ?_⟩
    rw [← mem_visited_iff, hvis]
    simp
  refine ⟨w, hperm, fun v ↦ ?_⟩
  obtain ⟨w₁, w₂, hsplit⟩ := List.append_of_mem (hperm.mem v)
  have hnodup' : (w₁ ++ v :: w₂).Nodup := hsplit ▸ hnodup
  have hdisj := List.nodup_append.mp hnodup'
  have hv₁ : v ∉ visited w₁ := fun hv₁ ↦ hdisj.2.2 v hv₁ v List.mem_cons_self rfl
  have hv₂ : v ∉ visited w₂ := (List.nodup_cons.mp hdisj.2.1).1
  refine ⟨w₁, w₂, hsplit, hv₁, hv₂, ?_, ?_⟩
  · intro u huv
    exact hord (Finset.mem_univ u) (Finset.mem_univ v) huv hsplit
  · intro u hvu
    have hu_mem : u ∈ visited (w₁ ++ v :: w₂) := by
      rw [← hsplit, hvis]
      simp
    simp only [visited_append, visited_cons, Set.mem_union, Set.mem_insert_iff] at hu_mem
    rcases hu_mem with hu₁ | rfl | hu₂
    · obtain ⟨u₁, u₂, hu_split⟩ := List.append_of_mem hu₁
      have hw_split : w = u₁ ++ u :: (u₂ ++ v :: w₂) := by
        rw [hsplit, hu_split, List.append_assoc, List.cons_append]
      have hv_u₁ : v ∈ visited u₁ :=
        hord (Finset.mem_univ v) (Finset.mem_univ u) hvu hw_split
      have hv_w₁ : v ∈ visited w₁ := by
        rw [hu_split]
        simp [hv_u₁]
      exact False.elim (hv₁ hv_w₁)
    · exact False.elim (ne_of_lt hvu rfl)
    · exact hu₂

/-- The comparability graph `Order.comparabilityGraph V` of any finite partially ordered type `V`
admits a permis. -/
theorem hasPermis_comparabilityGraph [Finite V] [PartialOrder V] :
    HasPermis (Order.comparabilityGraph V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨w, hperm, hsplit⟩ := exists_topological_permutationWord (V := V)
  refine ⟨w, hperm, fun x ↦ ?_⟩
  rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet]
  let y := updateWord (kernelNet (Order.comparabilityGraph V)) w x
  change (Order.comparabilityGraph V).IsIndepDominatingSet (ones y)
  have hy_char : ∀ v : V,
      y v = true ↔ (∀ u < v, y u = false) ∧ (∀ u > v, x u = false) := by
    intro v
    obtain ⟨w₁, w₂, hw, hv₁, hv₂, hlt, hgt⟩ := hsplit v
    let z := updateWord (kernelNet (Order.comparabilityGraph V)) w₁ x
    have hyv : y v = kernelNet (Order.comparabilityGraph V) z v := by
      dsimp [y]
      rw [hw, updateWord_append, updateWord_cons,
        updateWord_apply_of_not_mem_visited hv₂, updateVertex_self]
    have hzu_lt : ∀ u < v, z u = y u := by
      intro u huv
      have hu₁ : u ∈ visited w₁ := hlt u huv
      have hnodup' : (w₁ ++ v :: w₂).Nodup := hw ▸ hperm.nodup
      have hu_not : u ∉ visited (v :: w₂) := fun hu₂ ↦
        (List.nodup_append.mp hnodup').2.2 u hu₁ u hu₂ rfl
      dsimp [y]
      rw [hw, updateWord_append,
        updateWord_apply_of_not_mem_visited
          (F := kernelNet (Order.comparabilityGraph V)) (x := z) hu_not]
    have hzu_gt : ∀ u > v, z u = x u := by
      intro u hvu
      have hu₂ : u ∈ visited w₂ := hgt u hvu
      have hnodup' : (w₁ ++ v :: w₂).Nodup := hw ▸ hperm.nodup
      have hu_not : u ∉ visited w₁ := fun hu₁ ↦
        (List.nodup_append.mp hnodup').2.2 u hu₁ u (List.mem_cons_of_mem v hu₂) rfl
      exact updateWord_apply_of_not_mem_visited hu_not
    rw [hyv, kernelNet_eq_true_iff]
    constructor
    · intro h
      refine ⟨fun u huv ↦ ?_, fun u hvu ↦ ?_⟩
      · rw [← hzu_lt u huv]
        exact h u (Or.inr huv)
      · rw [← hzu_gt u hvu]
        exact h u (Or.inl hvu)
    · rintro ⟨h1, h2⟩ u hadj
      rcases Order.comparabilityGraph_adj.mp hadj with hvu | huv
      · rw [hzu_gt u hvu]
        exact h2 u hvu
      · rw [hzu_lt u huv]
        exact h1 u huv
  have hpred_false : ∀ {u z : V}, z < u → x u = true → y z = false := by
    intro u z hzu hxu
    by_contra hyz
    have hyz' : y z = true := Bool.eq_true_of_not_eq_false hyz
    have hfalse := (hy_char z).mp hyz' |>.2 u hzu
    exact Bool.false_ne_true (hfalse.symm.trans hxu)
  refine ⟨hperm.prefixes x, fun v hv ↦ ?_⟩
  have hyv : y v = false := Bool.eq_false_iff.mpr hv
  have hnot : ¬ ((∀ u < v, y u = false) ∧ (∀ u > v, x u = false)) := by
    rw [← hy_char v, hyv]
    exact Bool.false_ne_true
  by_cases h1 : ∀ u < v, y u = false
  · have h2 : ∃ u > v, x u = true := by
      by_contra! h2
      exact hnot ⟨h1, fun u hu ↦ Bool.eq_false_iff.mpr (h2 u hu)⟩
    let S : Finset V := Finset.univ.filter fun u ↦ v < u ∧ x u = true
    have hS : S.Nonempty := by
      obtain ⟨u, hvu, hxu⟩ := h2
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu, hxu⟩⟩
    obtain ⟨m, hmax⟩ := S.exists_maximal hS
    rcases Finset.mem_filter.mp hmax.prop with ⟨_, hvm, hxm⟩
    have hym : y m = true := by
      rw [hy_char m]
      refine ⟨fun z hzm ↦ hpred_false hzm hxm, fun u hum ↦ ?_⟩
      by_contra hxu
      have hxu' : x u = true := Bool.eq_true_of_not_eq_false hxu
      have huS : u ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, lt_trans hvm hum, hxu'⟩
      exact not_le_of_gt hum (hmax.2 huS (le_of_lt hum))
    exact ⟨m, hym, Or.inl hvm⟩
  · push Not at h1
    obtain ⟨u, huv, hyu⟩ := h1
    exact ⟨u, Bool.eq_true_of_not_eq_false hyu, Or.inr huv⟩

/-- Every finite comparability graph has a permis. -/
theorem hasPermis_of_isComparabilityGraph [Finite V] {G : SimpleGraph V}
    (hcomp : G.IsComparabilityGraph) :
    HasPermis G := by
  obtain ⟨inst, rfl⟩ := isComparabilityGraph_iff_exists_partialOrder.mp hcomp
  exact @hasPermis_comparabilityGraph V _ inst

/-- Any graph whose vertex set can be partitioned into two independent sets `S` and `Sᶜ`
(i.e. any bipartite graph) is a comparability graph. -/
theorem isComparabilityGraph_of_isIndepSet_compl {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hSc : G.IsIndepSet Sᶜ) :
    G.IsComparabilityGraph := by
  rw [isComparabilityGraph_iff_exists_partialOrder]
  let inst : PartialOrder V :=
    { le := fun u v ↦ u = v ∨ (G.Adj u v ∧ u ∈ S ∧ v ∉ S)
      le_refl := fun u ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | ⟨_, _, hbSc⟩
        · exact hbc
        · rcases hbc with rfl | ⟨_, hbS, _⟩
          · exact Or.inr ⟨‹G.Adj a b›, ‹a ∈ S›, hbSc⟩
          · exact False.elim (hbSc hbS)
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | ⟨_, haS, _⟩
        · rfl
        · rcases hba with rfl | ⟨_, _, haSc⟩
          · rfl
          · exact False.elim (haSc haS) }
  refine ⟨inst, ?_⟩
  ext u v
  have hlt : ∀ a b : V, @LT.lt V inst.toLT a b ↔ G.Adj a b ∧ a ∈ S ∧ b ∉ S := by
    intro a b
    rw [@lt_iff_le_not_ge V inst.toPreorder]
    change (a = b ∨ (G.Adj a b ∧ a ∈ S ∧ b ∉ S)) ∧
      ¬ (b = a ∨ (G.Adj b a ∧ b ∈ S ∧ a ∉ S)) ↔ G.Adj a b ∧ a ∈ S ∧ b ∉ S
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun hab ↦ h2 (Or.inl hab.symm)), ?_⟩
    rintro ⟨hadj, haS, hbSc⟩
    refine ⟨Or.inr ⟨hadj, haS, hbSc⟩, ?_⟩
    rintro (rfl | ⟨_, hbS, _⟩)
    · exact hbSc haS
    · exact hbSc hbS
  rw [Order.comparabilityGraph_adj, hlt u v, hlt v u]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun hadj ↦ ?_⟩
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · exact False.elim (hS hu hv (G.ne_of_adj hadj) hadj)
  · exact Or.inl ⟨hadj, hu, hv⟩
  · exact Or.inr ⟨hadj.symm, hv, hu⟩
  · exact False.elim (hSc hu hv (G.ne_of_adj hadj) hadj)

/-- Every finite bipartite graph (partitioned into independent sets `S` and `Sᶜ`) has a permis. -/
theorem hasPermis_of_isIndepSet_compl [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hSc : G.IsIndepSet Sᶜ) :
    HasPermis G :=
  hasPermis_of_isComparabilityGraph (isComparabilityGraph_of_isIndepSet_compl hS hSc)

/-- Every finite complete graph `⊤` has a permis. -/
theorem hasPermis_top [Finite V] : HasPermis (⊤ : SimpleGraph V) := by
  have h : {v : V | (⊤ : SimpleGraph V).IsSimplicial v} = Set.univ :=
    Set.eq_univ_iff_forall.mpr isSimplicial_top
  exact hasPermis_of_isDominatingSet_isSimplicial (h ▸ (⊤ : SimpleGraph V).isDominatingSet_univ)

/-- Every finite edgeless graph `⊥` has a permis. -/
theorem hasPermis_bot [Finite V] : HasPermis (⊥ : SimpleGraph V) := by
  have h : {v : V | (⊥ : SimpleGraph V).IsSimplicial v} = Set.univ :=
    Set.eq_univ_iff_forall.mpr isSimplicial_bot
  exact hasPermis_of_isDominatingSet_isSimplicial (h ▸ (⊥ : SimpleGraph V).isDominatingSet_univ)

/-! ### 4. Graph Composition (Modular Substitution), Disjoint Unions, and Complete Joins -/

section Composition

variable {I : Type*} {U : I → Type*}

/-- The lexicographically concatenated word on `Σ i : I, U i` obtained by replacing each vertex
`i` in `wH : List I` with the fiber word `(wG i).map (Sigma.mk i)`. -/
def substWord (wH : List I) (wG : ∀ i : I, List (U i)) : List (Σ i : I, U i) :=
  wH.flatMap fun i ↦ (wG i).map (Sigma.mk i)

lemma substWord_def (wH : List I) (wG : ∀ i : I, List (U i)) :
    substWord wH wG = wH.flatMap fun i ↦ (wG i).map (Sigma.mk i) := rfl

@[simp]
lemma substWord_nil (wG : ∀ i : I, List (U i)) :
    substWord ([] : List I) wG = [] := rfl

@[simp]
lemma substWord_cons (i : I) (wH : List I) (wG : ∀ i : I, List (U i)) :
    substWord (i :: wH) wG = (wG i).map (Sigma.mk i) ++ substWord wH wG := rfl

/-- If `wH` is a permutation word of `I` and each `wG i` is a permutation word of `U i`, then
`substWord wH wG` is a permutation word of `Σ i : I, U i`. -/
theorem IsPermutationWord.substWord {wH : List I} {wG : ∀ i : I, List (U i)}
    (hwH : IsPermutationWord wH) (hwG : ∀ i : I, IsPermutationWord (wG i)) :
    IsPermutationWord (substWord wH wG) := by
  refine ⟨List.nodup_flatMap.mpr ⟨fun i _ ↦ (hwG i).nodup.map sigma_mk_injective, ?_⟩,
    fun ⟨i, u⟩ ↦ List.mem_flatMap.mpr ⟨i, hwH.mem i, List.mem_map_of_mem ((hwG i).mem u)⟩⟩
  refine hwH.nodup.imp fun {i j} hij ↦ ?_
  intro x hx₁ hx₂
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx₁
  obtain ⟨v, _, heq⟩ := List.mem_map.mp hx₂
  exact hij (congrArg Sigma.fst heq).symm

/-- The boolean projection $\hat{x}_i = \bigvee_{u \in U_i} x_{(i, u)}$ of a configuration
`x : (Σ i : I, U i) → Bool` onto the quotient vertex set `I`. -/
noncomputable def substProj (x : (Σ i : I, U i) → Bool) (i : I) : Bool :=
  by classical exact decide (∃ u : U i, x ⟨i, u⟩ = true)

@[simp, grind =]
lemma substProj_eq_true_iff {x : (Σ i : I, U i) → Bool} {i : I} :
    substProj x i = true ↔ ∃ u : U i, x ⟨i, u⟩ = true := by
  classical simp [substProj]

@[simp, grind =]
lemma substProj_eq_false_iff {x : (Σ i : I, U i) → Bool} {i : I} :
    substProj x i = false ↔ ∀ u : U i, x ⟨i, u⟩ = false := by
  rw [← Bool.not_eq_true, substProj_eq_true_iff]
  push Not
  simp

private lemma updateWord_subst_fiber_of_ne {H : SimpleGraph I} {G : ∀ i, SimpleGraph (U i)}
    {i j : I} (hij : j ≠ i) (l : List (U i)) (α : (Σ i, U i) → Bool) (v : U j) :
    updateWord (kernelNet (H.subst G)) (l.map (Sigma.mk i)) α ⟨j, v⟩ = α ⟨j, v⟩ := by
  refine updateWord_apply_of_not_mem_visited fun hmem ↦ ?_
  obtain ⟨u, _, heq⟩ := List.mem_map.mp hmem
  exact hij (congrArg Sigma.fst heq).symm

private lemma updateWord_subst_fiber_eq_false_of_kernelNet_false
    {H : SimpleGraph I} {G : ∀ i, SimpleGraph (U i)} {i : I}
    {α : (Σ i, U i) → Bool} (hfalse : kernelNet H (substProj α) i = false)
    (l : List (U i)) {u : U i} (hu : u ∈ visited l) :
    updateWord (kernelNet (H.subst G)) (l.map (Sigma.mk i)) α ⟨i, u⟩ = false := by
  induction l generalizing α with
  | nil => simp at hu
  | cons a l ih =>
    let α' := updateVertex (kernelNet (H.subst G)) ⟨i, a⟩ α
    have hfalse' : kernelNet H (substProj α') i = false := by
      obtain ⟨j, hadj, hj⟩ := kernelNet_eq_false_iff.mp hfalse
      obtain ⟨v, hv⟩ := substProj_eq_true_iff.mp hj
      have hji : j ≠ i := (H.ne_of_adj hadj).symm
      refine kernelNet_eq_false_iff.mpr ⟨j, hadj, substProj_eq_true_iff.mpr ⟨v, ?_⟩⟩
      dsimp [α']
      rw [updateVertex_of_ne _ _ (fun h ↦ hji (congrArg Sigma.fst h))]
      exact hv
    by_cases hul : u ∈ visited l
    · rw [List.map_cons, updateWord_cons]
      exact ih hfalse' hul
    · simp only [visited_cons, Set.mem_insert_iff] at hu
      rcases hu with rfl | hul'
      · have hnot : (⟨i, u⟩ : Σ k, U k) ∉ visited (l.map (Sigma.mk i)) := by
          intro hmem
          obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
          exact hul ((sigma_mk_injective heq) ▸ hw)
        rw [List.map_cons, updateWord_cons, updateWord_apply_of_not_mem_visited hnot,
          updateVertex_self, kernelNet_eq_false_iff]
        obtain ⟨j, hadj, hj⟩ := kernelNet_eq_false_iff.mp hfalse
        obtain ⟨v, hv⟩ := substProj_eq_true_iff.mp hj
        exact ⟨⟨j, v⟩, (subst_adj_mk_of_ne (H.ne_of_adj hadj)).mpr hadj, hv⟩
      · exact False.elim (hul hul')

private lemma updateWord_subst_fiber_eq_updateWord_of_kernelNet_true
    {H : SimpleGraph I} {G : ∀ i, SimpleGraph (U i)} {i : I}
    {α : (Σ i, U i) → Bool} (htrue : kernelNet H (substProj α) i = true)
    (l : List (U i)) (u : U i) :
    updateWord (kernelNet (H.subst G)) (l.map (Sigma.mk i)) α ⟨i, u⟩ =
      updateWord (kernelNet (G i)) l (fun w ↦ α ⟨i, w⟩) u := by
  induction l generalizing α with
  | nil => rfl
  | cons a l ih =>
    let α' := updateVertex (kernelNet (H.subst G)) ⟨i, a⟩ α
    have htrue' : kernelNet H (substProj α') i = true := by
      rw [kernelNet_eq_true_iff] at htrue ⊢
      intro j hadj
      have hji : j ≠ i := (H.ne_of_adj hadj).symm
      rw [substProj_eq_false_iff]
      intro v
      dsimp [α']
      rw [updateVertex_of_ne _ _ (fun h ↦ hji (congrArg Sigma.fst h))]
      exact substProj_eq_false_iff.mp (htrue j hadj) v
    have hka :
        kernelNet (H.subst G) α ⟨i, a⟩ = kernelNet (G i) (fun w ↦ α ⟨i, w⟩) a := by
      rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
      constructor
      · intro h w hadj
        exact h ⟨i, w⟩ (subst_adj_mk_same.mpr hadj)
      · rintro h ⟨j, v⟩ hadj
        by_cases hji : j = i
        · subst hji
          exact h v (subst_adj_mk_same.mp hadj)
        · have hadjH : H.Adj i j := (subst_adj_mk_of_ne (Ne.symm hji)).mp hadj
          exact substProj_eq_false_iff.mp (kernelNet_eq_true_iff.mp htrue j hadjH) v
    have hslice :
        (fun w ↦ α' ⟨i, w⟩) =
          updateVertex (kernelNet (G i)) a (fun w ↦ α ⟨i, w⟩) := by
      funext w
      dsimp [α']
      by_cases hwa : w = a
      · subst hwa
        rw [updateVertex_self, updateVertex_self, hka]
      · rw [updateVertex_of_ne _ _ (fun h ↦ hwa (sigma_mk_injective h)),
          updateVertex_of_ne _ _ hwa]
    rw [List.map_cons, updateWord_cons, updateWord_cons, ih htrue', hslice]

private lemma substProj_updateWord_subst_fiber [∀ i, Nonempty (U i)]
    {H : SimpleGraph I} {G : ∀ i, SimpleGraph (U i)}
    {wG : ∀ i, List (U i)} (hwG : ∀ i, IsPermis (G i) (wG i))
    (i : I) (α : (Σ i, U i) → Bool) :
    substProj (updateWord (kernelNet (H.subst G)) ((wG i).map (Sigma.mk i)) α) =
      updateVertex (kernelNet H) i (substProj α) ∧
    (kernelNet H (substProj α) i = true →
      (G i).IsIndepDominatingSet
        (ones (fun u ↦ updateWord (kernelNet (H.subst G)) ((wG i).map (Sigma.mk i)) α ⟨i, u⟩))) ∧
    (kernelNet H (substProj α) i = false →
      ∀ u : U i,
        updateWord (kernelNet (H.subst G)) ((wG i).map (Sigma.mk i)) α ⟨i, u⟩ = false) := by
  let β := updateWord (kernelNet (H.subst G)) ((wG i).map (Sigma.mk i)) α
  have hdom_slice :
      kernelNet H (substProj α) i = true →
        (G i).IsIndepDominatingSet (ones (fun u ↦ β ⟨i, u⟩)) := by
    intro htrue
    have hfun : (fun u ↦ β ⟨i, u⟩) =
        updateWord (kernelNet (G i)) (wG i) (fun w ↦ α ⟨i, w⟩) := by
      funext u
      exact updateWord_subst_fiber_eq_updateWord_of_kernelNet_true htrue (wG i) u
    rw [hfun, ← mem_fixedPoints_kernelNet_iff_isIndepDominatingSet]
    exact (hwG i).fixes (fun w ↦ α ⟨i, w⟩)
  have hfalse_slice :
      kernelNet H (substProj α) i = false → ∀ u : U i, β ⟨i, u⟩ = false := by
    intro hfalse u
    exact updateWord_subst_fiber_eq_false_of_kernelNet_false hfalse (wG i)
      ((hwG i).isPermutationWord.mem u)
  refine ⟨?_, hdom_slice, hfalse_slice⟩
  funext j
  by_cases hji : j = i
  · subst hji
    rw [updateVertex_self]
    cases hk : kernelNet H (substProj α) j
    · rw [substProj_eq_false_iff]
      exact hfalse_slice hk
    · rw [substProj_eq_true_iff]
      have hdom := hdom_slice hk
      obtain ⟨u₀⟩ := (inferInstance : Nonempty (U j))
      by_cases hu₀ : β ⟨j, u₀⟩ = true
      · exact ⟨u₀, hu₀⟩
      · have hu₀' : u₀ ∉ ones (fun u ↦ β ⟨j, u⟩) := by
          simp [hu₀]
        obtain ⟨u₁, hu₁, _⟩ := hdom.isDominatingSet u₀ hu₀'
        exact ⟨u₁, hu₁⟩
  · rw [updateVertex_of_ne (kernelNet H) (substProj α) hji, Bool.eq_iff_iff,
      substProj_eq_true_iff, substProj_eq_true_iff]
    refine exists_congr fun v ↦ ?_
    rw [updateWord_subst_fiber_of_ne hji (wG i) α v]

private lemma substProj_updateWord_substWord [∀ i, Nonempty (U i)]
    {H : SimpleGraph I} {G : ∀ i, SimpleGraph (U i)}
    {wG : ∀ i, List (U i)} (hwG : ∀ i, IsPermis (G i) (wG i))
    (L : List I) (x : (Σ i, U i) → Bool) :
    substProj (updateWord (kernelNet (H.subst G)) (substWord L wG) x) =
      updateWord (kernelNet H) L (substProj x) ∧
    ∀ i ∈ visited L,
      (substProj (updateWord (kernelNet (H.subst G)) (substWord L wG) x) i = true →
        (G i).IsIndepDominatingSet
          (ones (fun u ↦ updateWord (kernelNet (H.subst G)) (substWord L wG) x ⟨i, u⟩))) ∧
      (substProj (updateWord (kernelNet (H.subst G)) (substWord L wG) x) i = false →
        ∀ u : U i,
          updateWord (kernelNet (H.subst G)) (substWord L wG) x ⟨i, u⟩ = false) := by
  induction L generalizing x with
  | nil =>
    refine ⟨rfl, fun i hi ↦ False.elim (by simp at hi)⟩
  | cons a L ih =>
    rw [substWord_cons, updateWord_append]
    set x' := updateWord (kernelNet (H.subst G)) ((wG a).map (Sigma.mk a)) x
    obtain ⟨hproj_a, htrue_a, hfalse_a⟩ := substProj_updateWord_subst_fiber hwG a x
    obtain ⟨hproj_L, hfib_L⟩ := ih x'
    refine ⟨by rw [hproj_L, hproj_a, updateWord_cons], fun i hi ↦ ?_⟩
    by_cases hiL : i ∈ visited L
    · exact hfib_L i hiL
    · simp only [visited_cons, Set.mem_insert_iff] at hi
      rcases hi with rfl | hiL'
      · have hnot_mem : ∀ u : U i, (⟨i, u⟩ : Σ k, U k) ∉ visited (substWord L wG) := by
          intro u hmem
          obtain ⟨j, hjL, hj_map⟩ := List.mem_flatMap.mp hmem
          obtain ⟨w, _, heq⟩ := List.mem_map.mp hj_map
          have hji : j = i := congrArg Sigma.fst heq
          exact hiL (hji ▸ hjL)
        have hslice_eq :
            (fun u ↦ updateWord (kernelNet (H.subst G)) (substWord L wG) x' ⟨i, u⟩) =
              fun u ↦ x' ⟨i, u⟩ := by
          funext u
          exact updateWord_apply_of_not_mem_visited (hnot_mem u)
        have hproj_i :
            substProj (updateWord (kernelNet (H.subst G)) (substWord L wG) x') i =
              kernelNet H (substProj x) i := by
          rw [hproj_L, updateWord_apply_of_not_mem_visited hiL, hproj_a, updateVertex_self]
        rw [hproj_i]
        refine ⟨fun hk ↦ ?_, fun hk u ↦ ?_⟩
        · rw [hslice_eq]
          exact htrue_a hk
        · rw [congrFun hslice_eq u]
          exact hfalse_a hk u
      · exact False.elim (hiL hiL')

/-- If `wH` is a permis for `H` and each `wG i` is a permis for the nonempty graph `G i`, then
`substWord wH wG` is a permis for the graph composition `H.subst G`. -/
theorem isPermis_substWord [∀ i, Nonempty (U i)]
    {H : SimpleGraph I} {G : ∀ i, SimpleGraph (U i)}
    {wH : List I} {wG : ∀ i, List (U i)}
    (hwH : IsPermis H wH) (hwG : ∀ i, IsPermis (G i) (wG i)) :
    IsPermis (H.subst G) (substWord wH wG) := by
  refine ⟨hwH.isPermutationWord.substWord (fun i ↦ (hwG i).isPermutationWord), fun x ↦ ?_⟩
  rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet]
  let y := updateWord (kernelNet (H.subst G)) (substWord wH wG) x
  change (H.subst G).IsIndepDominatingSet (ones y)
  obtain ⟨hproj, hfib⟩ := substProj_updateWord_substWord hwG wH x
  have hH_dom : H.IsIndepDominatingSet (ones (substProj y)) := by
    dsimp [y]
    rw [hproj, ← mem_fixedPoints_kernelNet_iff_isIndepDominatingSet]
    exact hwH.fixes (substProj x)
  refine ⟨?_, ?_⟩
  · rintro ⟨i, u⟩ hu ⟨j, v⟩ hv hne hadj
    have hi_true : substProj y i = true := substProj_eq_true_iff.mpr ⟨u, hu⟩
    have hj_true : substProj y j = true := substProj_eq_true_iff.mpr ⟨v, hv⟩
    by_cases hij : i = j
    · subst hij
      have huv : u ≠ v := fun huv ↦ hne (congrArg (Sigma.mk i) huv)
      have hadjG : (G i).Adj u v := subst_adj_mk_same.mp hadj
      have hGi := (hfib i (hwH.isPermutationWord.mem i)).1 hi_true
      exact hGi.isIndepSet hu hv huv hadjG
    · have hadjH : H.Adj i j := (subst_adj_mk_of_ne hij).mp hadj
      exact hH_dom.isIndepSet hi_true hj_true hij hadjH
  · rintro ⟨i, u⟩ hu
    cases hpi : substProj y i
    · have hi_not : i ∉ ones (substProj y) := by simp [hpi]
      obtain ⟨j, hj_ones, hadjH⟩ := hH_dom.isDominatingSet i hi_not
      obtain ⟨v, hv⟩ := substProj_eq_true_iff.mp hj_ones
      exact ⟨⟨j, v⟩, hv, (subst_adj_mk_of_ne (H.ne_of_adj hadjH)).mpr hadjH⟩
    · have hGi := (hfib i (hwH.isPermutationWord.mem i)).1 hpi
      obtain ⟨v, hv, hadjG⟩ := hGi.isDominatingSet u hu
      exact ⟨⟨i, v⟩, hv, subst_adj_mk_same.mpr hadjG⟩

/-- If `H` has a permis and each nonempty fiber graph `G i` has a permis, then the graph
composition (modular substitution) `H.subst G` has a permis. -/
theorem hasPermis_subst [∀ i, Nonempty (U i)]
    {H : SimpleGraph I} {G : ∀ i, SimpleGraph (U i)}
    (hH : HasPermis H) (hG : ∀ i, HasPermis (G i)) :
    HasPermis (H.subst G) := by
  obtain ⟨wH, hwH⟩ := hH
  choose wG hwG using hG
  exact ⟨substWord wH wG, isPermis_substWord hwH hwG⟩

end Composition

/-! ### 5. Special Cases of Graph Composition: Disjoint Unions and Complete Joins -/

private lemma updateWord_sum_inl {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (w₁ : List V) (x : V ⊕ W → Bool) :
    updateWord (kernelNet (G₁ ⊕g G₂)) (w₁.map Sum.inl) x =
      Sum.elim (updateWord (kernelNet G₁) w₁ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  induction w₁ generalizing x with
  | nil =>
    funext z
    rcases z with u | v <;> rfl
  | cons a w₁ ih =>
    have hka : kernelNet (G₁ ⊕g G₂) x (Sum.inl a) = kernelNet G₁ (x ∘ Sum.inl) a := by
      rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
      refine ⟨fun h u hadj ↦ h (Sum.inl u) (sum_adj_inl.mpr hadj), ?_⟩
      rintro h (u | v) hadj
      · exact h u (sum_adj_inl.mp hadj)
      · simp at hadj
    have hstep :
        updateVertex (kernelNet (G₁ ⊕g G₂)) (Sum.inl a) x =
          Sum.elim (updateVertex (kernelNet G₁) a (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
      funext z
      rcases z with u | v
      · by_cases hua : u = a
        · subst hua
          simp [hka]
        · simp [updateVertex_of_ne, hua]
      · simp [updateVertex_of_ne]
    rw [List.map_cons, updateWord_cons, updateWord_cons, ih, hstep]
    rfl

private lemma updateWord_sum_inr {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (w₂ : List W) (x : V ⊕ W → Bool) :
    updateWord (kernelNet (G₁ ⊕g G₂)) (w₂.map Sum.inr) x =
      Sum.elim (x ∘ Sum.inl) (updateWord (kernelNet G₂) w₂ (x ∘ Sum.inr)) := by
  induction w₂ generalizing x with
  | nil =>
    funext z
    rcases z with u | v <;> rfl
  | cons b w₂ ih =>
    have hkb : kernelNet (G₁ ⊕g G₂) x (Sum.inr b) = kernelNet G₂ (x ∘ Sum.inr) b := by
      rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
      refine ⟨fun h v hadj ↦ h (Sum.inr v) (sum_adj_inr.mpr hadj), ?_⟩
      rintro h (u | v) hadj
      · simp at hadj
      · exact h v (sum_adj_inr.mp hadj)
    have hstep :
        updateVertex (kernelNet (G₁ ⊕g G₂)) (Sum.inr b) x =
          Sum.elim (x ∘ Sum.inl) (updateVertex (kernelNet G₂) b (x ∘ Sum.inr)) := by
      funext z
      rcases z with u | v
      · simp [updateVertex_of_ne]
      · by_cases hvb : v = b
        · subst hvb
          simp [hkb]
        · simp [updateVertex_of_ne, hvb]
    rw [List.map_cons, updateWord_cons, updateWord_cons, ih, hstep]
    rfl

/-- The disjoint union `G₁ ⊕g G₂` of two graphs with a permis has a permis. -/
theorem hasPermis_sum {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : HasPermis G₁) (h₂ : HasPermis G₂) :
    HasPermis (G₁ ⊕g G₂) := by
  obtain ⟨w₁, hw₁_perm, hw₁_fix⟩ := h₁
  obtain ⟨w₂, hw₂_perm, hw₂_fix⟩ := h₂
  refine ⟨w₁.map Sum.inl ++ w₂.map Sum.inr, ?_, fun x ↦ ?_⟩
  · refine ⟨((hw₁_perm.nodup.map Sum.inl_injective).append
      (hw₂_perm.nodup.map Sum.inr_injective)) ?_, ?_⟩
    · intro z hz₁ hz₂
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz₁
      obtain ⟨v, _, heq⟩ := List.mem_map.mp hz₂
      exact Sum.inl_ne_inr heq.symm
    · rintro (u | v)
      · exact List.mem_append_left _ (List.mem_map_of_mem (hw₁_perm.mem u))
      · exact List.mem_append_right _ (List.mem_map_of_mem (hw₂_perm.mem v))
  · rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet, updateWord_append,
      updateWord_sum_inl, updateWord_sum_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
      isIndepDominatingSet_sum_iff]
    have hpre₁ :
        Sum.inl ⁻¹' ones (Sum.elim (updateWord (kernelNet G₁) w₁ (x ∘ Sum.inl))
          (updateWord (kernelNet G₂) w₂ (x ∘ Sum.inr))) =
        ones (updateWord (kernelNet G₁) w₁ (x ∘ Sum.inl)) := by
      ext u; rfl
    have hpre₂ :
        Sum.inr ⁻¹' ones (Sum.elim (updateWord (kernelNet G₁) w₁ (x ∘ Sum.inl))
          (updateWord (kernelNet G₂) w₂ (x ∘ Sum.inr))) =
        ones (updateWord (kernelNet G₂) w₂ (x ∘ Sum.inr)) := by
      ext v; rfl
    rw [hpre₁, hpre₂, ← mem_fixedPoints_kernelNet_iff_isIndepDominatingSet,
      ← mem_fixedPoints_kernelNet_iff_isIndepDominatingSet]
    exact ⟨hw₁_fix (x ∘ Sum.inl), hw₂_fix (x ∘ Sum.inr)⟩

section Join

universe u
variable {V₁ V₂ : Type u}

/-- Two-component vertex family on `Bool` sending `false` to `V₁` and `true` to `V₂`. -/
def joinSubstVertex (V₁ V₂ : Type u) : Bool → Type u
  | false => V₁
  | true => V₂

/-- Two-component graph family on `Bool` sending `false` to `G₁` and `true` to `G₂`. -/
def joinSubstGraph (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ∀ b : Bool, SimpleGraph (joinSubstVertex V₁ V₂ b)
  | false => G₁
  | true => G₂

/-- Canonical graph isomorphism between the complete join `G₁.join G₂` and the binary substitution
$K_2(G_1, G_2)$ (`(⊤ : SimpleGraph Bool).subst (joinSubstGraph G₁ G₂)`). -/
def joinIsoSubst (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.join G₂ ≃g (⊤ : SimpleGraph Bool).subst (joinSubstGraph G₁ G₂) where
  toFun
    | .inl v => ⟨false, v⟩
    | .inr w => ⟨true, w⟩
  invFun
    | ⟨false, v⟩ => .inl v
    | ⟨true, w⟩ => .inr w
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | ⟨false, _⟩ => rfl
    | ⟨true, _⟩ => rfl
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;> simp [subst_adj, joinSubstGraph]

/-- The complete join `G₁.join G₂` ($K_2(G_1, G_2)$) of two nonempty graphs with a permis has a
permis. -/
theorem hasPermis_join [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : HasPermis G₁) (h₂ : HasPermis G₂) :
    HasPermis (G₁.join G₂) := by
  have : ∀ b : Bool, Nonempty (joinSubstVertex V₁ V₂ b)
    | false => inferInstanceAs (Nonempty V₁)
    | true => inferInstanceAs (Nonempty V₂)
  have hG : ∀ b : Bool, HasPermis (joinSubstGraph G₁ G₂ b)
    | false => h₁
    | true => h₂
  exact (Iso.hasPermis_iff (joinIsoSubst G₁ G₂)).mpr (hasPermis_subst hasPermis_top hG)

end Join

end Papers.arxiv_2307_05216
