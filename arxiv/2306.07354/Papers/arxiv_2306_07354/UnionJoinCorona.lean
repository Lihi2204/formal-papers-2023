module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Vertex
   decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations",
   arXiv:2306.07354, https://arxiv.org/abs/2306.07354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2306_07354.CohenMacaulay
public import Papers.arxiv_2306_07354.CyclesChordal

import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening

/-!
# Disjoint Union and Complete Join of Graphs

This module formalizes Sections 2.1 and 2.2 of Fahimeh Khosh-Ahang Ghasr's *"Vertex
decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations"*
(`arXiv:2306.07354v1`), proved under standard Lean axioms, together with the unmixed / shellable /
Cohen–Macaulay bridges and iterated closed-neighborhood link deletion helpers
(`induce_compl_biUnion_closedNeighborSet_vd`, `induce_compl_biUnion_closedNeighborSet_sh`) used by
`Papers.arxiv_2306_07354.RootedCorona`.

1. **Unmixed, shellable, and Cohen–Macaulay bridges**:
   `IsCohenMacaulayGraph.isUnmixedGraph` shows that every finite Cohen–Macaulay graph over a field
   is unmixed, and `IsUnmixedGraph.isCohenMacaulayGraph_of_isShellableGraph` proves that every
   finite unmixed shellable graph is Cohen–Macaulay over any field.
2. **Disjoint union (`G ⊕g H` and `SimpleGraph.disjointUnion`)**:
   `isVertexDecomposable_sum_iff`, `IsShellableGraph.sum`, `isShellableGraph_sum_iff`,
   `isVertexDecomposable_sigma_iff`, `isVertexDecomposable_disjointUnion_of_forall`, and
   `isShellableGraph_sigma_iff` prove that a binary or finite indexed disjoint union of finite
   graphs is vertex decomposable (resp. shellable) if and only if each summand is vertex
   decomposable (resp. shellable).
3. **Complete join (`G.join H`)**:
   `isVertexDecomposable_join_iff` and `isShellableGraph_join_iff` characterize when `G.join H` is
   vertex decomposable or shellable (`G` and `H` have the property and `G = ⊤ ∨ H = ⊤`), and
   `indepNum_eq_of_isCohenMacaulayGraph_join` and
   `isVertexDecomposable_join_iff_eq_top_of_isCohenMacaulayGraph` deduce that a Cohen–Macaulay join
   of finite nonempty graphs satisfies `G.indepNum = H.indepNum` and is vertex decomposable iff
   `G.join H = ⊤`.

## Main declarations

- `Papers.arxiv_2306_07354.IsCohenMacaulayGraph.isUnmixedGraph`,
  `Papers.arxiv_2306_07354.IsUnmixedGraph.isCohenMacaulayGraph_of_isShellableGraph`,
  `Papers.arxiv_2306_07354.induce_compl_biUnion_closedNeighborSet_vd`,
  `Papers.arxiv_2306_07354.induce_compl_biUnion_closedNeighborSet_sh`.
- `Papers.arxiv_2306_07354.isVertexDecomposable_sum_iff`,
  `Papers.arxiv_2306_07354.IsShellableGraph.sum`,
  `Papers.arxiv_2306_07354.isShellableGraph_sum_iff`,
  `Papers.arxiv_2306_07354.isVertexDecomposable_sigma_iff`,
  `Papers.arxiv_2306_07354.isVertexDecomposable_disjointUnion_of_forall`,
  `Papers.arxiv_2306_07354.isShellableGraph_sigma_iff`.
- `Papers.arxiv_2306_07354.isVertexDecomposable_join_iff`,
  `Papers.arxiv_2306_07354.isShellableGraph_join_iff`,
  `Papers.arxiv_2306_07354.indepNum_eq_of_isCohenMacaulayGraph_join`,
  `Papers.arxiv_2306_07354.isVertexDecomposable_join_iff_eq_top_of_isCohenMacaulayGraph`.

## Source correspondence

- Section 1 preliminaries (`arXiv:2306.07354`): `IsCohenMacaulayGraph.isUnmixedGraph`,
  `IsUnmixedGraph.isCohenMacaulayGraph_of_isShellableGraph`.
- Section 2.1, `\label{lemma2.4}`: `isVertexDecomposable_sum_iff`, `isShellableGraph_sum_iff`,
  `isVertexDecomposable_sigma_iff`, `isShellableGraph_sigma_iff`.
- Section 2.2, `\label{2.2}` and the unlabelled corollary (`main.tex` lines 165–171):
  `isVertexDecomposable_join_iff`, `isShellableGraph_join_iff`,
  `indepNum_eq_of_isCohenMacaulayGraph_join`,
  `isVertexDecomposable_join_iff_eq_top_of_isCohenMacaulayGraph`.

## Formalization Notes

None for Sections 2.1–2.2; see `Papers/arxiv_2306_07354/RootedCorona.lean` and
`README.md#formalization-notes` for Section 2.3.
-/

public section

namespace Papers.arxiv_2306_07354

/-! ### 0. Bridges and Iterated Link Deletion Helpers -/

section BridgesAndHelpers

universe u v

private lemma isFacet_indepLowerSet_iff_maximal {V : Type*} {G : SimpleGraph V} {S : Set V} :
    G.indepLowerSet.IsFacet S ↔ Maximal G.IsIndepSet S := by
  rw [LowerSet.isFacet_iff_eq, maximal_iff]
  exact and_congr SimpleGraph.mem_indepLowerSet_iff
    (forall_congr' fun _ ↦ imp_congr SimpleGraph.mem_indepLowerSet_iff
      (imp_congr_right fun _ ↦ eq_comm))

/-- Every finite Cohen–Macaulay simple graph over a field `K` is unmixed. -/
theorem IsCohenMacaulayGraph.isUnmixedGraph {K : Type*} [Field K] {V : Type*} [Finite V]
    {G : SimpleGraph V} (hCM : IsCohenMacaulayGraph K G) : IsUnmixedGraph G :=
  isUnmixedGraph_iff.mpr fun _ _ hS hT ↦ ncard_eq_ncard_of_isCohenMacaulayGraph hCM hS hT

/-- Every finite unmixed shellable simple graph is Cohen–Macaulay over any field `K`. -/
theorem IsUnmixedGraph.isCohenMacaulayGraph_of_isShellableGraph (K : Type*) [Field K]
    {V : Type*} [Finite V] {G : SimpleGraph V} (hUnm : IsUnmixedGraph G)
    (hSh : IsShellableGraph G) : IsCohenMacaulayGraph K G := by
  obtain ⟨m, F, hFacet, hInj, hSurj, hExch⟩ := isShellableGraph_iff.mp hSh
  let F' : Fin m → Finset V := fun i ↦ (F i).toFinite.toFinset
  have hcoe : ∀ i : Fin m, (F' i : Set V) = F i := fun i ↦ Set.Finite.coe_toFinset _
  refine isCohenMacaulayGraph_of_pure_facets K (isUnmixedGraph_iff.mp hUnm)
    ⟨m, F', fun i ↦ ?_, fun i j hij ↦ ?_, fun A hA ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hcoe i]
    exact isFacet_indepLowerSet_iff_maximal.mpr (hFacet i)
  · apply hInj
    rw [← hcoe i, ← hcoe j, hij]
  · obtain ⟨i, hi⟩ := hSurj (A : Set V) (isFacet_indepLowerSet_iff_maximal.mp hA)
    refine ⟨i, Finset.coe_inj.mp ?_⟩
    rw [hcoe i, hi]
  · obtain ⟨v, hv, l, hlj, hdiff⟩ := hExch hij
    refine ⟨v, ?_, l, hlj, ?_⟩
    · rwa [hcoe j, hcoe i]
    · rwa [hcoe j, hcoe l]

private lemma exists_maximal_isIndepSet_superset {V : Type u} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) : ∃ M : Set V, S ⊆ M ∧ Maximal G.IsIndepSet M := by
  refine zorn_subset_nonempty {A | G.IsIndepSet A} (fun c hc hchain _ ↦ ?_) S hS
  refine ⟨⋃₀ c, fun a ha b hb hab hadj ↦ ?_, fun A hAc ↦ Set.subset_sUnion_of_mem hAc⟩
  obtain ⟨A, hAc, haA⟩ := Set.mem_sUnion.mp ha
  obtain ⟨B, hBc, hbB⟩ := Set.mem_sUnion.mp hb
  rcases hchain.total hAc hBc with hAB | hBA
  · exact hc hBc (hAB haA) hbB hab hadj
  · exact hc hAc haA (hBA hbB) hab hadj

private lemma nonempty_of_maximal_isIndepSet {V : Type u} [Nonempty V] {G : SimpleGraph V}
    {M : Set V} (hM : Maximal G.IsIndepSet M) : M.Nonempty := by
  by_contra! hemp
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsing : G.IsIndepSet ({v₀} : Set V) := Set.pairwise_singleton _ _
  have hsub : ({v₀} : Set V) ⊆ M := hM.2 hsing (by rw [hemp]; exact Set.empty_subset _)
  have hv₀ : v₀ ∈ (∅ : Set V) := hemp ▸ hsub (Set.mem_singleton v₀)
  exact hv₀

private lemma eq_singleton_of_maximal_isIndepSet_top {V : Type u} [Nonempty V] {M : Set V}
    (hM : Maximal (⊤ : SimpleGraph V).IsIndepSet M) : ∃ v : V, M = {v} := by
  obtain ⟨v, hv⟩ := nonempty_of_maximal_isIndepSet hM
  refine ⟨v, Set.Subset.antisymm (fun u hu ↦ ?_) (Set.singleton_subset_iff.mpr hv)⟩
  by_contra huv
  exact hM.prop hu hv huv ((SimpleGraph.top_adj u v).mpr huv)

private def isoInduceUniv {V : Type u} (G : SimpleGraph V) :
    G.induce (Set.univ : Set V) ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := Iff.rfl

private def isoInduceLinkInsert {V : Type u} (G : SimpleGraph V) {T : Set V} {a : V}
    (haU : a ∈ (⋃ s ∈ T, G.closedNeighborSet s)ᶜ) :
    ((G.induce (⋃ s ∈ T, G.closedNeighborSet s)ᶜ).induce
        ((G.induce (⋃ s ∈ T, G.closedNeighborSet s)ᶜ).closedNeighborSet ⟨a, haU⟩)ᶜ) ≃g
      G.induce (⋃ s ∈ insert a T, G.closedNeighborSet s)ᶜ where
  toEquiv :=
    { toFun := fun z ↦ ⟨z.1.1, by
        have hz1 := z.1.2
        have hz2 := z.2
        simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hz1 ⊢
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or] at hz2
        rintro s (rfl | hsT) hmem
        · rcases hmem with hza | haz
          · exact hz2.1 (Subtype.ext hza)
          · exact hz2.2 haz
        · exact hz1 s hsT hmem⟩
      invFun := fun z ↦ ⟨⟨z.1, by
        have hz := z.2
        simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hz ⊢
        exact fun s hsT hmem ↦ hz s (Set.mem_insert_of_mem a hsT) hmem⟩, by
        have hz := z.2
        simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hz
        simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet,
          SimpleGraph.induce_adj, not_or]
        exact ⟨fun h ↦ hz a (Set.mem_insert a T) (Or.inl (congrArg Subtype.val h)),
          fun h ↦ hz a (Set.mem_insert a T) (Or.inr h)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

/-- Iterated link hereditariness for vertex decomposability along any finite independent set `S`. -/
lemma induce_compl_biUnion_closedNeighborSet_vd {V : Type u} {G : SimpleGraph V}
    (hG : IsVertexDecomposable G) {S : Set V} (hSfin : S.Finite) :
    G.IsIndepSet S → IsVertexDecomposable (G.induce (⋃ s ∈ S, G.closedNeighborSet s)ᶜ) := by
  induction S, hSfin using Set.Finite.induction_on with
  | empty =>
    intro _
    have huniv : (⋃ s ∈ (∅ : Set V), G.closedNeighborSet s)ᶜ = (Set.univ : Set V) := by simp
    exact Iso.isVertexDecomposable hG ((isoInduceOfEq huniv).trans (isoInduceUniv G)).symm
  | @insert a T haT _ ih =>
    intro hInd
    obtain ⟨hTind, hno⟩ := isIndepSet_insert_iff.mp hInd
    have haU : a ∈ (⋃ s ∈ T, G.closedNeighborSet s)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      rintro s hsT (rfl | hsa)
      · exact haT hsT
      · exact hno s hsT hsa.symm
    have hlink := (ih hTind).induce_compl_closedNeighborSet ⟨a, haU⟩
    exact Iso.isVertexDecomposable hlink (isoInduceLinkInsert G haU)

/-- Iterated link hereditariness for graph shellability along any finite independent set `S`. -/
lemma induce_compl_biUnion_closedNeighborSet_sh {V : Type u} {G : SimpleGraph V}
    (hG : IsShellableGraph G) {S : Set V} (hSfin : S.Finite) :
    G.IsIndepSet S → IsShellableGraph (G.induce (⋃ s ∈ S, G.closedNeighborSet s)ᶜ) := by
  induction S, hSfin using Set.Finite.induction_on with
  | empty =>
    intro _
    have huniv : (⋃ s ∈ (∅ : Set V), G.closedNeighborSet s)ᶜ = (Set.univ : Set V) := by simp
    exact (Iso.isShellableGraph_iff ((isoInduceOfEq huniv).trans (isoInduceUniv G))).mpr hG
  | @insert a T haT _ ih =>
    intro hInd
    obtain ⟨hTind, hno⟩ := isIndepSet_insert_iff.mp hInd
    have haU : a ∈ (⋃ s ∈ T, G.closedNeighborSet s)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      rintro s hsT (rfl | hsa)
      · exact haT hsT
      · exact hno s hsT hsa.symm
    have hlink := (ih hTind).induce_compl_closedNeighborSet ⟨a, haU⟩
    exact (Iso.isShellableGraph_iff (isoInduceLinkInsert G haU)).mp hlink

private lemma natCard_compl_singleton_lt {V : Type u} [Finite V] (x : V) :
    Nat.card ↥({x}ᶜ : Set V) < Nat.card V := by
  let _ := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
  have h1 : Fintype.card ↥({x} : Set V) = 1 := by simp
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

end BridgesAndHelpers

/-! ### 1. Disjoint Union (`G ⊕g H` and `SimpleGraph.disjointUnion`) -/

section DisjointUnion

universe u v

private def isoSumInduceRangeInl {V : Type u} {W : Type v} (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G ⊕g H).induce (Set.range (Sum.inl : V → V ⊕ W)) ≃g G where
  toEquiv :=
    { toFun := fun ⟨z, hz⟩ ↦ by
        cases z with
        | inl v => exact v
        | inr w => exact False.elim (by obtain ⟨_, h⟩ := hz; exact Sum.inl_ne_inr h)
      invFun := fun v ↦ ⟨Sum.inl v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        cases z with
        | inl v => rfl
        | inr w => exact False.elim (by obtain ⟨_, h⟩ := hz; exact Sum.inl_ne_inr h)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · simp
    · obtain ⟨_, h⟩ := hb; exact False.elim (Sum.inl_ne_inr h)
    · obtain ⟨_, h⟩ := ha; exact False.elim (Sum.inl_ne_inr h)
    · obtain ⟨_, h⟩ := ha; exact False.elim (Sum.inl_ne_inr h)

private lemma compl_biUnion_sum_inr_maximal {V : Type u} {W : Type v} (G : SimpleGraph V)
    {H : SimpleGraph W} {M : Set W} (hM : Maximal H.IsIndepSet M) :
    (⋃ s ∈ (Sum.inr '' M : Set (V ⊕ W)), (G ⊕g H).closedNeighborSet s)ᶜ =
      Set.range (Sum.inl : V → V ⊕ W) := by
  ext z
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, SimpleGraph.mem_closedNeighborSet,
    Set.mem_range]
  cases z with
  | inl v =>
    simp [SimpleGraph.sum_adj]
  | inr w =>
    refine iff_of_false (not_not.mpr ?_) fun ⟨_, h⟩ ↦ Sum.inl_ne_inr h
    by_cases hwM : w ∈ M
    · exact ⟨.inr w, ⟨w, hwM, rfl⟩, Or.inl rfl⟩
    · obtain ⟨u, huM, huw⟩ :=
        (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hM).2 w hwM
      exact ⟨.inr u, ⟨u, huM, rfl⟩, Or.inr (SimpleGraph.sum_adj_inr.mpr huw)⟩

private lemma isVertexDecomposable_sum_left {V : Type u} {W : Type v} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hsum : IsVertexDecomposable (G ⊕g H)) :
    IsVertexDecomposable G := by
  obtain ⟨M, -, hM⟩ := exists_maximal_isIndepSet_superset (G := H) (Set.pairwise_empty _)
  have hSin : (G ⊕g H).IsIndepSet (Sum.inr '' M) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact hM.prop ha hb (fun h ↦ hab (congrArg Sum.inr h)) (SimpleGraph.sum_adj_inr.mp hadj)
  have hvd := induce_compl_biUnion_closedNeighborSet_vd hsum ((Set.toFinite M).image _) hSin
  exact Iso.isVertexDecomposable hvd
    ((isoInduceOfEq (compl_biUnion_sum_inr_maximal G hM)).trans (isoSumInduceRangeInl G H))

/-- A disjoint sum `G ⊕g H` of finite simple graphs is vertex decomposable if and only if both `G`
and `H` are vertex decomposable. -/
theorem isVertexDecomposable_sum_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    (IsVertexDecomposable G ∧ IsVertexDecomposable H) ↔ IsVertexDecomposable (G ⊕g H) :=
  ⟨fun ⟨hG, hH⟩ ↦ hG.sum hH, fun hGH ↦ ⟨isVertexDecomposable_sum_left hGH,
    isVertexDecomposable_sum_left (Iso.isVertexDecomposable hGH SimpleGraph.Iso.sumComm)⟩⟩

private lemma maximal_isIndepSet_sum_iff {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} {S : Set (V ⊕ W)} :
    Maximal (G ⊕g H).IsIndepSet S ↔
      Maximal G.IsIndepSet (Sum.inl ⁻¹' S) ∧ Maximal H.IsIndepSet (Sum.inr ⁻¹' S) := by
  rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj,
    SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj,
    SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
  refine ⟨fun ⟨hInd, hDom⟩ ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun ⟨⟨hGL, hDomL⟩, ⟨hGR, hDomR⟩⟩ ↦ ⟨?_, ?_⟩⟩
  · exact fun a ha b hb hab hadj ↦
      hInd ha hb (fun h ↦ hab (Sum.inl.inj h)) (SimpleGraph.sum_adj_inl.mpr hadj)
  · intro v hv
    obtain ⟨u | u, huS, hadj⟩ := hDom (.inl v) hv
    · exact ⟨u, huS, SimpleGraph.sum_adj_inl.mp hadj⟩
    · simp at hadj
  · exact fun a ha b hb hab hadj ↦
      hInd ha hb (fun h ↦ hab (Sum.inr.inj h)) (SimpleGraph.sum_adj_inr.mpr hadj)
  · intro w hw
    obtain ⟨u | u, huS, hadj⟩ := hDom (.inr w) hw
    · simp at hadj
    · exact ⟨u, huS, SimpleGraph.sum_adj_inr.mp hadj⟩
  · rintro (a | a) ha (b | b) hb hab hadj
    · exact hGL ha hb (fun h ↦ hab (congrArg Sum.inl h)) (SimpleGraph.sum_adj_inl.mp hadj)
    · simp at hadj
    · simp at hadj
    · exact hGR ha hb (fun h ↦ hab (congrArg Sum.inr h)) (SimpleGraph.sum_adj_inr.mp hadj)
  · rintro (v | w) hnot
    · obtain ⟨a, ha, hadj⟩ := hDomL v hnot
      exact ⟨.inl a, ha, SimpleGraph.sum_adj_inl.mpr hadj⟩
    · obtain ⟨b, hb, hadj⟩ := hDomR w hnot
      exact ⟨.inr b, hb, SimpleGraph.sum_adj_inr.mpr hadj⟩

/-- The disjoint sum `G ⊕g H` of two shellable graphs is shellable. -/
theorem IsShellableGraph.sum {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsShellableGraph G) (hH : IsShellableGraph H) : IsShellableGraph (G ⊕g H) := by
  obtain ⟨m₁, F₁, hF₁⟩ := isShellableGraph_iff.mp hG
  obtain ⟨m₂, F₂, hF₂⟩ := isShellableGraph_iff.mp hH
  let e : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
  let F : Fin (m₁ * m₂) → Set (V ⊕ W) := fun k ↦
    Sum.inl '' F₁ (e.symm k).1 ∪ Sum.inr '' F₂ (e.symm k).2
  have hpre_inl : ∀ (A : Set V) (B : Set W),
      Sum.inl ⁻¹' (Sum.inl '' A ∪ Sum.inr '' B : Set (V ⊕ W)) = A := by
    intro A B; ext v; simp
  have hpre_inr : ∀ (A : Set V) (B : Set W),
      Sum.inr ⁻¹' (Sum.inl '' A ∪ Sum.inr '' B : Set (V ⊕ W)) = B := by
    intro A B; ext w; simp
  refine isShellableGraph_iff.mpr ⟨m₁ * m₂, F, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_, fun S hS ↦ ?_,
    fun i j hij ↦ ?_⟩
  · rw [maximal_isIndepSet_sum_iff]
    dsimp only [F]
    rw [hpre_inl, hpre_inr]
    exact ⟨hF₁.1 _, hF₂.1 _⟩
  · apply e.symm.injective
    have hL := congrArg (Sum.inl ⁻¹' ·) hk
    have hR := congrArg (Sum.inr ⁻¹' ·) hk
    dsimp only [F] at hL hR
    rw [hpre_inl, hpre_inl] at hL
    rw [hpre_inr, hpre_inr] at hR
    exact Prod.ext (hF₁.2.1 hL) (hF₂.2.1 hR)
  · obtain ⟨hSL, hSR⟩ := maximal_isIndepSet_sum_iff.mp hS
    obtain ⟨a, ha⟩ := hF₁.2.2.1 (Sum.inl ⁻¹' S) hSL
    obtain ⟨b, hb⟩ := hF₂.2.2.1 (Sum.inr ⁻¹' S) hSR
    refine ⟨e (a, b), ?_⟩
    dsimp only [F]
    rw [e.symm_apply_apply, ha, hb]
    ext (v | w) <;> simp
  · obtain ⟨p₁, rfl⟩ := e.surjective i
    obtain ⟨p₂, rfl⟩ := e.surjective j
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    have hlt_val : b₁.val + m₂ * a₁.val < b₂.val + m₂ * a₂.val := hij
    have hb₁_lt : b₁.val < m₂ := b₁.isLt
    have hb₂_lt : b₂.val < m₂ := b₂.isLt
    rcases lt_trichotomy a₁ a₂ with ha_lt | rfl | ha_gt
    · obtain ⟨v, ⟨hv₂, hv₁⟩, l₁, hl₁, hdiff⟩ := hF₁.2.2.2 ha_lt
      let l : Fin (m₁ * m₂) := e (l₁, b₂)
      have hlj : l < e (a₂, b₂) := by
        change b₂.val + m₂ * l₁.val < b₂.val + m₂ * a₂.val
        have hl₁_val : l₁.val < a₂.val := hl₁
        nlinarith
      refine ⟨Sum.inl v, ?_, l, hlj, ?_⟩
      · simp only [F, e.symm_apply_apply, Set.mem_sdiff, Set.mem_union, Set.mem_image,
          Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨hv₂, hv₁⟩
      · simp only [F, l, e.symm_apply_apply]
        ext (x | y)
        · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
            reduceCtorEq, and_false, exists_false, or_false, Set.mem_singleton_iff]
          have hmem := congrArg (x ∈ ·) hdiff
          simpa only [Set.mem_sdiff, Set.mem_singleton_iff] using hmem.to_iff
        · simp
    · have hb_lt : b₁ < b₂ := Fin.lt_def.mpr (by omega)
      obtain ⟨w, ⟨hw₂, hw₁⟩, l₂, hl₂, hdiff⟩ := hF₂.2.2.2 hb_lt
      let l : Fin (m₁ * m₂) := e (a₁, l₂)
      have hlj : l < e (a₁, b₂) := by
        change l₂.val + m₂ * a₁.val < b₂.val + m₂ * a₁.val
        have hl₂_val : l₂.val < b₂.val := hl₂
        omega
      refine ⟨Sum.inr w, ?_, l, hlj, ?_⟩
      · simp only [F, e.symm_apply_apply, Set.mem_sdiff, Set.mem_union, Set.mem_image,
          reduceCtorEq, and_false, exists_false, Sum.inr.injEq, exists_eq_right, false_or]
        exact ⟨hw₂, hw₁⟩
      · simp only [F, l, e.symm_apply_apply]
        ext (x | y)
        · simp
        · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_image, reduceCtorEq, and_false,
            exists_false, Sum.inr.injEq, exists_eq_right, false_or, Set.mem_singleton_iff]
          have hmem := congrArg (y ∈ ·) hdiff
          simpa only [Set.mem_sdiff, Set.mem_singleton_iff] using hmem.to_iff
    · exfalso
      have ha_gt_val : a₂.val + 1 ≤ a₁.val := ha_gt
      nlinarith

private lemma isShellableGraph_sum_left {V : Type u} {W : Type v} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hsum : IsShellableGraph (G ⊕g H)) :
    IsShellableGraph G := by
  obtain ⟨M, -, hM⟩ := exists_maximal_isIndepSet_superset (G := H) (Set.pairwise_empty _)
  have hSin : (G ⊕g H).IsIndepSet (Sum.inr '' M) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact hM.prop ha hb (fun h ↦ hab (congrArg Sum.inr h)) (SimpleGraph.sum_adj_inr.mp hadj)
  have hsh := induce_compl_biUnion_closedNeighborSet_sh hsum ((Set.toFinite M).image _) hSin
  exact (Iso.isShellableGraph_iff
    ((isoInduceOfEq (compl_biUnion_sum_inr_maximal G hM)).trans (isoSumInduceRangeInl G H))).mp hsh

/-- A disjoint sum `G ⊕g H` of finite simple graphs is shellable if and only if both `G` and `H`
are shellable. -/
theorem isShellableGraph_sum_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    (IsShellableGraph G ∧ IsShellableGraph H) ↔ IsShellableGraph (G ⊕g H) :=
  ⟨fun ⟨hG, hH⟩ ↦ hG.sum hH, fun hGH ↦ ⟨isShellableGraph_sum_left hGH,
    isShellableGraph_sum_left ((Iso.isShellableGraph_iff SimpleGraph.Iso.sumComm).mp hGH)⟩⟩

private noncomputable def isoDisjointUnionSplit {ι : Type u} {W : ι → Type v}
    (G : ∀ i : ι, SimpleGraph (W i)) (i₀ : ι) :
    SimpleGraph.disjointUnion G ≃g
      (G i₀ ⊕g SimpleGraph.disjointUnion (fun j : ↥({i₀}ᶜ : Set ι) ↦ G j.1)) := by
  classical
  refine
    { toEquiv :=
        { toFun := fun ⟨i, w⟩ ↦
            if hi : i = i₀ then .inl (hi ▸ w) else .inr ⟨⟨i, hi⟩, w⟩
          invFun := fun
            | .inl w => ⟨i₀, w⟩
            | .inr ⟨⟨i, _⟩, w⟩ => ⟨i, w⟩
          left_inv := fun ⟨i, w⟩ ↦ by
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi]
          right_inv := fun
            | .inl w => by simp
            | .inr ⟨⟨i, hi⟩, w⟩ => by
              have hne : i ≠ i₀ := hi
              simp [hne] }
      map_rel_iff' := by
        rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩
        by_cases h₁ : i₁ = i₀ <;> by_cases h₂ : i₂ = i₀
        · subst h₁ h₂; simp
        · subst h₁
          simp only [↓reduceDIte, h₂, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
            SimpleGraph.disjointUnion_adj]
          refine ⟨False.elim, fun ⟨h, _⟩ ↦ h₂ h.symm⟩
        · subst h₂
          have hne : i₁ ≠ i₂ := h₁
          simp only [hne, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
            SimpleGraph.disjointUnion_adj]
          exact ⟨False.elim, fun ⟨h, _⟩ ↦ h⟩
        · simp only [h₁, h₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
            SimpleGraph.disjointUnion_adj]
          constructor
          · rintro ⟨h, hadj⟩
            have h' : i₁ = i₂ := congrArg Subtype.val h
            exact ⟨h', by subst h'; exact hadj⟩
          · rintro ⟨h, hadj⟩
            exact ⟨Subtype.ext h, by subst h; exact hadj⟩ }

private lemma isEmpty_of_natCard_eq_zero {ι : Type u} [Finite ι] (h0 : Nat.card ι = 0) :
    IsEmpty ι := by
  by_contra hne
  have : Nonempty ι := not_isEmpty_iff.mp hne
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at h0
  exact Fintype.card_ne_zero h0

private lemma isVertexDecomposable_disjointUnion_of_card_le :
    ∀ n : ℕ, ∀ {ι : Type u} {W : ι → Type v} [Finite ι] {G : ∀ i : ι, SimpleGraph (W i)},
      Nat.card ι ≤ n → (∀ i : ι, IsVertexDecomposable (G i)) →
      IsVertexDecomposable (SimpleGraph.disjointUnion G) := by
  intro n
  induction n with
  | zero =>
    intro ι W _ G hn _
    have : IsEmpty ι := isEmpty_of_natCard_eq_zero (Nat.le_zero.mp hn)
    have hbot : SimpleGraph.disjointUnion G = ⊥ := Subsingleton.elim _ _
    rw [hbot]; exact .of_bot
  | succ n ih =>
    intro ι W _ G hn hG
    rcases isEmpty_or_nonempty ι with hEmpty | hNon
    · have hbot : SimpleGraph.disjointUnion G = ⊥ := Subsingleton.elim _ _
      rw [hbot]; exact .of_bot
    · obtain ⟨i₀⟩ := hNon
      have hlt_card := natCard_compl_singleton_lt i₀
      have hlt : Nat.card ↥({i₀}ᶜ : Set ι) ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt_card hn)
      let ι' := ↥({i₀}ᶜ : Set ι)
      let G' : ∀ j : ι', SimpleGraph (W j.1) := fun j ↦ G j.1
      have hrest : IsVertexDecomposable (SimpleGraph.disjointUnion G') :=
        ih (ι := ι') (W := fun j : ι' ↦ W j.1) (G := G') hlt (fun j ↦ hG j.1)
      exact Iso.isVertexDecomposable ((hG i₀).sum hrest) (isoDisjointUnionSplit G i₀).symm

/-- A finite indexed disjoint union `SimpleGraph.disjointUnion G` of finite simple graphs is vertex
decomposable if and only if each component `G i` is vertex decomposable. -/
theorem isVertexDecomposable_sigma_iff {ι : Type u} {W : ι → Type v} [Finite ι]
    [∀ i, Finite (W i)] {G : ∀ i : ι, SimpleGraph (W i)} :
    IsVertexDecomposable (SimpleGraph.disjointUnion G) ↔ ∀ i : ι, IsVertexDecomposable (G i) := by
  refine ⟨fun h i ↦ ?_, isVertexDecomposable_disjointUnion_of_card_le (Nat.card ι) le_rfl⟩
  have hsplit := Iso.isVertexDecomposable h (isoDisjointUnionSplit G i)
  exact (isVertexDecomposable_sum_iff.mpr hsplit).1

private lemma isShellableGraph_disjointUnion_of_card_le :
    ∀ n : ℕ, ∀ {ι : Type u} {W : ι → Type v} [Finite ι] {G : ∀ i : ι, SimpleGraph (W i)},
      Nat.card ι ≤ n → (∀ i : ι, IsShellableGraph (G i)) →
      IsShellableGraph (SimpleGraph.disjointUnion G) := by
  intro n
  induction n with
  | zero =>
    intro ι W _ G hn _
    have : IsEmpty ι := isEmpty_of_natCard_eq_zero (Nat.le_zero.mp hn)
    have hbot : SimpleGraph.disjointUnion G = ⊥ := Subsingleton.elim _ _
    rw [hbot]; exact isShellableGraph_bot _
  | succ n ih =>
    intro ι W _ G hn hG
    rcases isEmpty_or_nonempty ι with hEmpty | hNon
    · have hbot : SimpleGraph.disjointUnion G = ⊥ := Subsingleton.elim _ _
      rw [hbot]; exact isShellableGraph_bot _
    · obtain ⟨i₀⟩ := hNon
      have hlt_card := natCard_compl_singleton_lt i₀
      have hlt : Nat.card ↥({i₀}ᶜ : Set ι) ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt_card hn)
      let ι' := ↥({i₀}ᶜ : Set ι)
      let G' : ∀ j : ι', SimpleGraph (W j.1) := fun j ↦ G j.1
      have hrest : IsShellableGraph (SimpleGraph.disjointUnion G') :=
        ih (ι := ι') (W := fun j : ι' ↦ W j.1) (G := G') hlt (fun j ↦ hG j.1)
      have hsum : IsShellableGraph (G i₀ ⊕g SimpleGraph.disjointUnion G') :=
        (hG i₀).sum hrest
      exact (Iso.isShellableGraph_iff (isoDisjointUnionSplit G i₀)).mpr hsum

/-- A finite indexed disjoint union `SimpleGraph.disjointUnion G` of finite simple graphs is
shellable if and only if each component `G i` is shellable. -/
theorem isShellableGraph_sigma_iff {ι : Type u} {W : ι → Type v} [Finite ι]
    [∀ i, Finite (W i)] {G : ∀ i : ι, SimpleGraph (W i)} :
    IsShellableGraph (SimpleGraph.disjointUnion G) ↔ ∀ i : ι, IsShellableGraph (G i) := by
  refine ⟨fun h i ↦ ?_, isShellableGraph_disjointUnion_of_card_le (Nat.card ι) le_rfl⟩
  have hsplit := (Iso.isShellableGraph_iff (isoDisjointUnionSplit G i)).mp h
  exact (isShellableGraph_sum_iff.mpr hsplit).1

/-- Any finite indexed disjoint union of vertex decomposable graphs is vertex decomposable. -/
lemma isVertexDecomposable_disjointUnion_of_forall {ι : Type u} {W : ι → Type v} [Finite ι]
    {G : ∀ i : ι, SimpleGraph (W i)} (hG : ∀ i : ι, IsVertexDecomposable (G i)) :
    IsVertexDecomposable (SimpleGraph.disjointUnion G) :=
  isVertexDecomposable_disjointUnion_of_card_le (Nat.card ι) le_rfl hG

end DisjointUnion

/-! ### 2. Complete Join (`G.join H`) -/

section CompleteJoin

universe u v

private def isoJoinEmptyLeft {V : Type u} {W : Type v} [IsEmpty V] (G : SimpleGraph V)
    (H : SimpleGraph W) : G.join H ≃g H where
  toEquiv :=
    { toFun := fun | .inl v => isEmptyElim v | .inr w => w
      invFun := Sum.inr
      left_inv := fun | .inl v => isEmptyElim v | .inr _ => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro (v₁ | w₁) (v₂ | w₂)
    · exact isEmptyElim v₁
    · exact isEmptyElim v₁
    · exact isEmptyElim v₂
    · simp

private lemma maximal_isIndepSet_join_iff {V : Type u} {W : Type v} [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {M : Set (V ⊕ W)} :
    Maximal (G.join H).IsIndepSet M ↔
      (∃ A : Set V, Maximal G.IsIndepSet A ∧ M = Sum.inl '' A) ∨
      (∃ B : Set W, Maximal H.IsIndepSet B ∧ M = Sum.inr '' B) := by
  constructor
  · intro hM
    have : Nonempty (V ⊕ W) := ⟨.inl ‹Nonempty V›.some⟩
    obtain ⟨z₀, hz₀⟩ := nonempty_of_maximal_isIndepSet hM
    rcases z₀ with u₀ | w₀
    · left
      have hno_inr : ∀ w : W, Sum.inr w ∉ M := fun w hw ↦
        hM.prop hz₀ hw Sum.inl_ne_inr (SimpleGraph.join_adj_inl_inr u₀ w)
      let A : Set V := Sum.inl ⁻¹' M
      have hMA : M = Sum.inl '' A := by
        ext (u | w)
        · simp [A]
        · simp [hno_inr w]
      refine ⟨A, ?_, hMA⟩
      rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
      refine ⟨fun a ha b hb hab hadj ↦ hM.prop ha hb (fun h ↦ hab (Sum.inl.inj h))
        (SimpleGraph.join_adj_inl.mpr hadj), fun v hv ↦ ?_⟩
      obtain ⟨u | w, huM, hadj⟩ :=
        (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hM).2 (.inl v) hv
      · exact ⟨u, huM, SimpleGraph.join_adj_inl.mp hadj⟩
      · exact False.elim (hno_inr w huM)
    · right
      have hno_inl : ∀ u : V, Sum.inl u ∉ M := fun u hu ↦
        hM.prop hu hz₀ Sum.inl_ne_inr (SimpleGraph.join_adj_inl_inr u w₀)
      let B : Set W := Sum.inr ⁻¹' M
      have hMB : M = Sum.inr '' B := by
        ext (u | w)
        · simp [hno_inl u]
        · simp [B]
      refine ⟨B, ?_, hMB⟩
      rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
      refine ⟨fun a ha b hb hab hadj ↦ hM.prop ha hb (fun h ↦ hab (Sum.inr.inj h))
        (SimpleGraph.join_adj_inr.mpr hadj), fun w hw ↦ ?_⟩
      obtain ⟨u | z, huM, hadj⟩ :=
        (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hM).2 (.inr w) hw
      · exact False.elim (hno_inl u huM)
      · exact ⟨z, huM, SimpleGraph.join_adj_inr.mp hadj⟩
  · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
    · obtain ⟨a₀, ha₀⟩ := nonempty_of_maximal_isIndepSet hA
      rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
        exact hA.prop ha hb (fun h ↦ hab (congrArg Sum.inl h)) (SimpleGraph.join_adj_inl.mp hadj)
      · rintro (v | w) hnot
        · have hvA : v ∉ A := fun hv ↦ hnot ⟨v, hv, rfl⟩
          obtain ⟨a, ha, hadj⟩ :=
            (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hA).2 v hvA
          exact ⟨.inl a, ⟨a, ha, rfl⟩, SimpleGraph.join_adj_inl.mpr hadj⟩
        · exact ⟨.inl a₀, ⟨a₀, ha₀, rfl⟩, SimpleGraph.join_adj_inl_inr a₀ w⟩
    · obtain ⟨b₀, hb₀⟩ := nonempty_of_maximal_isIndepSet hB
      rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
        exact hB.prop ha hb (fun h ↦ hab (congrArg Sum.inr h)) (SimpleGraph.join_adj_inr.mp hadj)
      · rintro (v | w) hnot
        · exact ⟨.inr b₀, ⟨b₀, hb₀, rfl⟩, SimpleGraph.join_adj_inr_inl b₀ v⟩
        · have hwB : w ∉ B := fun hw ↦ hnot ⟨w, hw, rfl⟩
          obtain ⟨b, hb, hadj⟩ :=
            (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hB).2 w hwB
          exact ⟨.inr b, ⟨b, hb, rfl⟩, SimpleGraph.join_adj_inr.mpr hadj⟩

private lemma isShellableGraph_join_top_right {V : Type u} {W : Type v} [Nonempty V] [Nonempty W]
    [Finite W] {G : SimpleGraph V} (hG : IsShellableGraph G) :
    IsShellableGraph (G.join (⊤ : SimpleGraph W)) := by
  classical
  obtain ⟨m₁, F₁, hF₁⟩ := isShellableGraph_iff.mp hG
  obtain ⟨M₀, -, hM₀⟩ := exists_maximal_isIndepSet_superset (G := G) (Set.pairwise_empty _)
  obtain ⟨i₀, -⟩ := hF₁.2.2.1 M₀ hM₀
  have hm₁ : 1 ≤ m₁ := Nat.succ_le_of_lt i₀.pos
  let eW : Fin (Nat.card W) ≃ W := (Finite.equivFin W).symm
  let Lf : Fin m₁ → Set (V ⊕ W) := fun i ↦ Sum.inl '' F₁ i
  let Rf : Fin (Nat.card W) → Set (V ⊕ W) := fun j ↦ {Sum.inr (eW j)}
  let F : Fin (m₁ + Nat.card W) → Set (V ⊕ W) := Fin.append Lf Rf
  refine isShellableGraph_iff.mpr ⟨m₁ + Nat.card W, F, fun k ↦ ?_, fun a b hab ↦ ?_,
    fun M hM ↦ ?_, fun a b hab ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [F, Fin.append_left]
      exact maximal_isIndepSet_join_iff.mpr (Or.inl ⟨F₁ i, hF₁.1 i, rfl⟩)
    · simp only [F, Fin.append_right]
      refine maximal_isIndepSet_join_iff.mpr (Or.inr ⟨{eW j}, ?_, by simp [Rf]⟩)
      rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
      exact ⟨Set.pairwise_singleton _ _, fun w hw ↦
        ⟨eW j, Set.mem_singleton _, (SimpleGraph.top_adj _ _).mpr (Ne.symm hw)⟩⟩
  · induction a using Fin.addCases with
    | left ia =>
      induction b using Fin.addCases with
      | left ib =>
        simp only [F, Fin.append_left, Lf] at hab
        exact congrArg (Fin.castAdd _)
          (hF₁.2.1 (Set.image_injective.mpr Sum.inl_injective hab))
      | right jb =>
        simp only [F, Fin.append_left, Fin.append_right, Lf, Rf] at hab
        have hmem : Sum.inr (eW jb) ∈ Sum.inl '' F₁ ia := hab ▸ Set.mem_singleton _
        obtain ⟨_, _, h⟩ := hmem
        exact False.elim (Sum.inl_ne_inr h)
    | right ja =>
      induction b using Fin.addCases with
      | left ib =>
        simp only [F, Fin.append_left, Fin.append_right, Lf, Rf] at hab
        have hmem : Sum.inr (eW ja) ∈ Sum.inl '' F₁ ib := hab.symm ▸ Set.mem_singleton _
        obtain ⟨_, _, h⟩ := hmem
        exact False.elim (Sum.inl_ne_inr h)
      | right jb =>
        simp only [F, Fin.append_right, Rf] at hab
        exact congrArg (Fin.natAdd m₁)
          (eW.injective (Sum.inr.inj (Set.singleton_eq_singleton_iff.mp hab)))
  · rcases maximal_isIndepSet_join_iff.mp hM with ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩
    · obtain ⟨i, hi⟩ := hF₁.2.2.1 A hA
      exact ⟨Fin.castAdd _ i, by simp [F, Lf, hi]⟩
    · obtain ⟨w, rfl⟩ := eq_singleton_of_maximal_isIndepSet_top hB
      exact ⟨Fin.natAdd m₁ (eW.symm w), by simp [F, Rf, eW.apply_symm_apply]⟩
  · induction b using Fin.addCases with
    | left ib =>
      have ha_lt : a.val < m₁ := lt_trans (Fin.lt_def.mp hab) ib.isLt
      let ia : Fin m₁ := ⟨a.val, ha_lt⟩
      have ha_eq : a = Fin.castAdd _ ia := Fin.ext rfl
      rw [ha_eq]
      have hib : ia < ib := Fin.lt_def.mpr (Fin.lt_def.mp hab)
      obtain ⟨v, ⟨hv₂, hv₁⟩, l, hlb, hdiff⟩ := hF₁.2.2.2 hib
      refine ⟨Sum.inl v, ?_, Fin.castAdd _ l, Fin.lt_def.mpr hlb, ?_⟩
      · simp only [F, Fin.append_left, Lf]
        exact ⟨⟨v, hv₂, rfl⟩, fun ⟨u, hu₁, huv⟩ ↦ hv₁ (Sum.inl.inj huv ▸ hu₁)⟩
      · simp only [F, Fin.append_left, Lf]
        rw [← Set.image_sdiff Sum.inl_injective, hdiff, Set.image_singleton]
    | right jb =>
      induction a using Fin.addCases with
      | left ia =>
        refine ⟨Sum.inr (eW jb), ?_, Fin.castAdd _ ⟨0, hm₁⟩,
          Fin.lt_def.mpr (by simp; omega), ?_⟩
        · simp only [F, Fin.append_right, Fin.append_left, Lf, Rf, Set.mem_sdiff,
            Set.mem_singleton_iff, Set.mem_image, reduceCtorEq, and_false, exists_false,
            not_false_eq_true, and_true]
        · ext (u | w)
          · simp only [F, Fin.append_right, Set.mem_sdiff, Rf, Set.mem_singleton_iff,
              reduceCtorEq, false_and]
          · simp only [F, Fin.append_right, Rf, Set.mem_sdiff, Set.mem_singleton_iff,
              Sum.inr.injEq, and_iff_left_iff_imp]
            intro _ hmem
            rw [Fin.append_left] at hmem
            obtain ⟨_, _, hne⟩ := hmem
            exact Sum.inl_ne_inr hne
      | right ja =>
        have hja_lt : ja < jb := Fin.lt_def.mpr (by
          have h := Fin.lt_def.mp hab; simp only [Fin.val_natAdd] at h; omega)
        have hne : eW jb ≠ eW ja := fun h ↦ hja_lt.ne (eW.injective h).symm
        have hdiff : Rf jb \ Rf ja = {Sum.inr (eW jb)} := by
          ext (u | w)
          · simp [Rf]
          · simp only [Rf, Set.mem_sdiff, Set.mem_singleton_iff, Sum.inr.injEq]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hne⟩⟩
        refine ⟨Sum.inr (eW jb), ?_, Fin.natAdd m₁ ja, Fin.lt_def.mpr (by simp [hja_lt]), ?_⟩
        · simp only [F, Fin.append_right]
          rw [hdiff]; exact Set.mem_singleton _
        · simp only [F, Fin.append_right, hdiff]

private lemma isShellableGraph_left_of_join {V : Type u} {W : Type v} [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hGH : IsShellableGraph (G.join H)) :
    IsShellableGraph G := by
  classical
  obtain ⟨m, F, hFacet, hInj, hSurj, hExch⟩ := isShellableGraph_iff.mp hGH
  let P : Fin m → Prop := fun i ↦ ∃ u : V, Sum.inl u ∈ F i
  let s : Finset (Fin m) := Finset.univ.filter P
  let ι : Fin s.card ≃o ↥s := s.orderIsoOfFin rfl
  let F' : Fin s.card → Set V := fun a ↦ Sum.inl ⁻¹' F (ι a).1
  have hFi_eq : ∀ a : Fin s.card, Maximal G.IsIndepSet (F' a) ∧ F (ι a).1 = Sum.inl '' F' a := by
    intro a
    obtain ⟨u₀, hu₀⟩ := (Finset.mem_filter.mp (ι a).2).2
    rcases maximal_isIndepSet_join_iff.mp (hFacet (ι a).1) with ⟨A, hA, hEq⟩ | ⟨B, _, hEq⟩
    · have hF'A : F' a = A := by change Sum.inl ⁻¹' F (ι a).1 = A; rw [hEq]; ext v; simp
      exact ⟨hF'A ▸ hA, hEq.trans (congrArg _ hF'A.symm)⟩
    · rw [hEq] at hu₀
      obtain ⟨_, _, h⟩ := hu₀
      exact False.elim (Sum.inl_ne_inr h.symm)
  refine isShellableGraph_iff.mpr ⟨s.card, F', fun a ↦ (hFi_eq a).1, fun a b hab ↦ ?_,
    fun A hA ↦ ?_, fun a b hab ↦ ?_⟩
  · apply Subtype.val_injective.comp ι.injective
    apply hInj
    change F (ι a).1 = F (ι b).1
    rw [(hFi_eq a).2, (hFi_eq b).2, hab]
  · obtain ⟨i, hi⟩ := hSurj (Sum.inl '' A) (maximal_isIndepSet_join_iff.mpr (Or.inl ⟨A, hA, rfl⟩))
    obtain ⟨a₀, ha₀⟩ := nonempty_of_maximal_isIndepSet hA
    have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, hi ▸ ⟨a₀, ha₀, rfl⟩⟩
    refine ⟨ι.symm ⟨i, his⟩, ?_⟩
    change Sum.inl ⁻¹' F (ι (ι.symm ⟨i, his⟩)).1 = A
    rw [ι.apply_symm_apply, Subtype.coe_mk, hi]
    ext v; simp
  · have hlt : (ι a).1 < (ι b).1 := ι.strictMono hab
    obtain ⟨z, ⟨hzb, hza⟩, l, hlb, hdiff⟩ := hExch hlt
    have hzb' : z ∈ Sum.inl '' F' b := (hFi_eq b).2 ▸ hzb
    obtain ⟨v, hvb, rfl⟩ := hzb'
    have hva : v ∉ F' a := fun h ↦ hza (by rw [(hFi_eq a).2]; exact ⟨v, h, rfl⟩)
    by_cases hPl : P l
    · have hls : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩
      let c : Fin s.card := ι.symm ⟨l, hls⟩
      have hcb : c < b := by
        rw [← ι.lt_iff_lt]
        change (ι (ι.symm ⟨l, hls⟩)).1 < (ι b).1
        rwa [ι.apply_symm_apply]
      refine ⟨v, ⟨hvb, hva⟩, c, hcb, ?_⟩
      have hFl : F l = Sum.inl '' F' c := by
        have hιc : (ι c).1 = l := congrArg Subtype.val (ι.apply_symm_apply ⟨l, hls⟩)
        change F l = Sum.inl '' (Sum.inl ⁻¹' F (ι c).1)
        rw [← hιc]
        exact (hFi_eq c).2
      rw [(hFi_eq b).2, hFl, ← Set.image_sdiff Sum.inl_injective] at hdiff
      exact Set.image_injective.mpr Sum.inl_injective
        (hdiff.trans Set.image_singleton.symm)
    · rcases maximal_isIndepSet_join_iff.mp (hFacet l) with ⟨A, hA, hEq⟩ | ⟨B, _, hEq⟩
      · obtain ⟨a₀, ha₀⟩ := nonempty_of_maximal_isIndepSet hA
        exact False.elim (hPl ⟨a₀, hEq ▸ ⟨a₀, ha₀, rfl⟩⟩)
      · have hsdiff : F (ι b).1 \ F l = F (ι b).1 := by
          rw [(hFi_eq b).2, hEq]
          ext (x | y) <;> simp
        rw [hsdiff, (hFi_eq b).2] at hdiff
        have hsing : F' b = {v} :=
          Set.image_injective.mpr Sum.inl_injective (hdiff.trans Set.image_singleton.symm)
        refine ⟨v, ⟨hvb, hva⟩, a, hab, ?_⟩
        rw [hsing]
        ext x
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hva⟩⟩

private lemma exists_maximal_pair_of_ne_top {U : Type*} {K : SimpleGraph U} (hKne : K ≠ ⊤) :
    ∃ M : Set U, Maximal K.IsIndepSet M ∧ ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ u₁ ∈ M ∧ u₂ ∈ M := by
  have hex_nonadj : ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ ¬ K.Adj u₁ u₂ := by
    by_contra! hall
    apply hKne
    ext a b
    exact ⟨fun h ↦ (SimpleGraph.top_adj a b).mpr h.ne, fun h ↦ by
      by_contra hna
      exact hna (hall a b ((SimpleGraph.top_adj a b).mp h))⟩
  obtain ⟨u₁, u₂, hu₁₂, hna⟩ := hex_nonadj
  have hind : K.IsIndepSet ({u₁, u₂} : Set U) := by
    rintro a (rfl | rfl) b (rfl | rfl) hab hadj
    · exact hab rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hab rfl
  obtain ⟨M, hsub, hM⟩ := exists_maximal_isIndepSet_superset hind
  exact ⟨M, hM, u₁, u₂, hu₁₂, hsub (by simp), hsub (by simp)⟩

private lemma eq_top_or_eq_top_of_isShellableGraph_join {V : Type u} {W : Type v}
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hGH : IsShellableGraph (G.join H)) : G = ⊤ ∨ H = ⊤ := by
  classical
  by_contra! hnot
  obtain ⟨hGne, hHne⟩ := hnot
  obtain ⟨m, F, hFacet, _, hSurj, hExch⟩ := isShellableGraph_iff.mp hGH
  obtain ⟨A₀, hA₀, u₁₀, u₂₀, hu₁₂₀, hu₁A₀, hu₂A₀⟩ := exists_maximal_pair_of_ne_top hGne
  obtain ⟨B₀, hB₀, w₁₀, w₂₀, hw₁₂₀, hw₁B₀, hw₂B₀⟩ := exists_maximal_pair_of_ne_top hHne
  obtain ⟨i₀, hi₀⟩ := hSurj (Sum.inl '' A₀)
    (maximal_isIndepSet_join_iff.mpr (Or.inl ⟨A₀, hA₀, rfl⟩))
  obtain ⟨j₀, hj₀⟩ := hSurj (Sum.inr '' B₀)
    (maximal_isIndepSet_join_iff.mpr (Or.inr ⟨B₀, hB₀, rfl⟩))
  let SL : Finset (Fin m) := Finset.univ.filter fun i ↦
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ Sum.inl u₁ ∈ F i ∧ Sum.inl u₂ ∈ F i
  let SR : Finset (Fin m) := Finset.univ.filter fun j ↦
    ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ Sum.inr w₁ ∈ F j ∧ Sum.inr w₂ ∈ F j
  have hSL_ne : SL.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    u₁₀, u₂₀, hu₁₂₀, hi₀ ▸ ⟨u₁₀, hu₁A₀, rfl⟩, hi₀ ▸ ⟨u₂₀, hu₂A₀, rfl⟩⟩⟩
  have hSR_ne : SR.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    w₁₀, w₂₀, hw₁₂₀, hj₀ ▸ ⟨w₁₀, hw₁B₀, rfl⟩, hj₀ ▸ ⟨w₂₀, hw₂B₀, rfl⟩⟩⟩
  let imin : Fin m := SL.min' hSL_ne
  let jmin : Fin m := SR.min' hSR_ne
  obtain ⟨_, u₁, u₂, hu₁₂, hu₁F, hu₂F⟩ := Finset.mem_filter.mp (Finset.min'_mem SL hSL_ne)
  obtain ⟨_, w₁, w₂, hw₁₂, hw₁F, hw₂F⟩ := Finset.mem_filter.mp (Finset.min'_mem SR hSR_ne)
  have hij_ne : imin ≠ jmin := fun h ↦ by
    have hw₁' : Sum.inr w₁ ∈ F imin := h ▸ hw₁F
    exact (hFacet imin).prop hu₁F hw₁' Sum.inl_ne_inr (SimpleGraph.join_adj_inl_inr u₁ w₁)
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · obtain ⟨z, -, l, hlj, hdiff⟩ := hExch hij
    have hw_in_l : ∃ w : W, Sum.inr w ∈ F jmin ∧ Sum.inr w ∈ F l := by
      by_cases hz₁ : Sum.inr w₁ = z
      · refine ⟨w₂, hw₂F, ?_⟩
        by_contra hnotl
        have hm : Sum.inr w₂ ∈ F jmin \ F l := ⟨hw₂F, hnotl⟩
        rw [hdiff, Set.mem_singleton_iff, ← hz₁] at hm
        exact hw₁₂ (Sum.inr.inj hm).symm
      · refine ⟨w₁, hw₁F, ?_⟩
        by_contra hnotl
        have hm : Sum.inr w₁ ∈ F jmin \ F l := ⟨hw₁F, hnotl⟩
        rw [hdiff, Set.mem_singleton_iff] at hm
        exact hz₁ hm
    obtain ⟨w_keep, hwk_j, hwk_l⟩ := hw_in_l
    rcases maximal_isIndepSet_join_iff.mp (hFacet jmin) with ⟨A', _, hEq'⟩ | ⟨B', hB', hEq'⟩
    · rw [hEq'] at hwk_j; obtain ⟨_, _, h⟩ := hwk_j; exact Sum.inl_ne_inr h
    rcases maximal_isIndepSet_join_iff.mp (hFacet l) with ⟨A, _, hEq⟩ | ⟨B, hB, hEq⟩
    · rw [hEq] at hwk_l; obtain ⟨_, _, h⟩ := hwk_l; exact Sum.inl_ne_inr h
    have hnot_sub : ¬ F l ⊆ F jmin := fun hsub ↦ by
      have heq : F l = F jmin :=
        Set.Subset.antisymm hsub ((hFacet l).2 (hFacet jmin).prop hsub)
      rw [heq, sdiff_self] at hdiff
      exact Set.singleton_ne_empty z hdiff.symm
    obtain ⟨y, hyl, hyj⟩ := Set.not_subset.mp hnot_sub
    have hyl' : y ∈ Sum.inr '' B := hEq ▸ hyl
    obtain ⟨w_new, _, rfl⟩ := hyl'
    have hwn_ne : w_new ≠ w_keep := fun h ↦ hyj (h ▸ hwk_j)
    have hl_SR : l ∈ SR := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      w_new, w_keep, hwn_ne, hyl, hwk_l⟩
    exact not_lt_of_ge (Finset.min'_le SR l hl_SR) hlj
  · obtain ⟨z, -, l, hli, hdiff⟩ := hExch hji
    have hu_in_l : ∃ u : V, Sum.inl u ∈ F imin ∧ Sum.inl u ∈ F l := by
      by_cases hz₁ : Sum.inl u₁ = z
      · refine ⟨u₂, hu₂F, ?_⟩
        by_contra hnotl
        have hm : Sum.inl u₂ ∈ F imin \ F l := ⟨hu₂F, hnotl⟩
        rw [hdiff, Set.mem_singleton_iff, ← hz₁] at hm
        exact hu₁₂ (Sum.inl.inj hm).symm
      · refine ⟨u₁, hu₁F, ?_⟩
        by_contra hnotl
        have hm : Sum.inl u₁ ∈ F imin \ F l := ⟨hu₁F, hnotl⟩
        rw [hdiff, Set.mem_singleton_iff] at hm
        exact hz₁ hm
    obtain ⟨u_keep, huk_i, huk_l⟩ := hu_in_l
    rcases maximal_isIndepSet_join_iff.mp (hFacet l) with ⟨A, _, hEq⟩ | ⟨B, _, hEq⟩
    · have hnot_sub : ¬ F l ⊆ F imin := fun hsub ↦ by
        have heq : F l = F imin :=
          Set.Subset.antisymm hsub ((hFacet l).2 (hFacet imin).prop hsub)
        rw [heq, sdiff_self] at hdiff
        exact Set.singleton_ne_empty z hdiff.symm
      obtain ⟨y, hyl, hyi⟩ := Set.not_subset.mp hnot_sub
      have hyl' : y ∈ Sum.inl '' A := hEq ▸ hyl
      obtain ⟨u_new, _, rfl⟩ := hyl'
      have hun_ne : u_new ≠ u_keep := fun h ↦ hyi (h ▸ huk_i)
      have hl_SL : l ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        u_new, u_keep, hun_ne, hyl, huk_l⟩
      exact not_lt_of_ge (Finset.min'_le SL l hl_SL) hli
    · rw [hEq] at huk_l; obtain ⟨_, _, h⟩ := huk_l; exact Sum.inl_ne_inr h.symm

/-- A complete join `G.join H` of finite simple graphs is shellable if and only if `G` and `H` are
shellable and at least one of `G` and `H` is complete. -/
theorem isShellableGraph_join_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    IsShellableGraph (G.join H) ↔
      IsShellableGraph G ∧ IsShellableGraph H ∧ (G = ⊤ ∨ H = ⊤) := by
  rcases isEmpty_or_nonempty V with hEV | hNV
  · have hGtop : G = ⊤ := Subsingleton.elim _ _
    have hGbot : G = ⊥ := Subsingleton.elim _ _
    have hGsh : IsShellableGraph G := hGbot ▸ isShellableGraph_bot V
    exact ⟨fun h ↦ ⟨hGsh, (Iso.isShellableGraph_iff (isoJoinEmptyLeft G H)).mp h, Or.inl hGtop⟩,
      fun ⟨_, hH, _⟩ ↦ (Iso.isShellableGraph_iff (isoJoinEmptyLeft G H)).mpr hH⟩
  rcases isEmpty_or_nonempty W with hEW | hNW
  · have hHtop : H = ⊤ := Subsingleton.elim _ _
    have hHbot : H = ⊥ := Subsingleton.elim _ _
    have hHsh : IsShellableGraph H := hHbot ▸ isShellableGraph_bot W
    let e : G.join H ≃g G := SimpleGraph.Iso.joinComm.trans (isoJoinEmptyLeft H G)
    exact ⟨fun h ↦ ⟨(Iso.isShellableGraph_iff e).mp h, hHsh, Or.inr hHtop⟩,
      fun ⟨hG, _, _⟩ ↦ (Iso.isShellableGraph_iff e).mpr hG⟩
  refine ⟨fun h ↦ ⟨isShellableGraph_left_of_join h,
    isShellableGraph_left_of_join ((Iso.isShellableGraph_iff SimpleGraph.Iso.joinComm).mp h),
    eq_top_or_eq_top_of_isShellableGraph_join h⟩, ?_⟩
  rintro ⟨hG, hH, rfl | rfl⟩
  · exact (Iso.isShellableGraph_iff SimpleGraph.Iso.joinComm).mpr
      (isShellableGraph_join_top_right hH)
  · exact isShellableGraph_join_top_right hG

private def isoJoinInduceInl {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) :
    (G.join H).induce ({Sum.inl x}ᶜ : Set (V ⊕ W)) ≃g (G.induce ({x}ᶜ : Set V)).join H where
  toEquiv :=
    { toFun := fun
        | ⟨.inl u, hu⟩ => .inl ⟨u, fun h ↦ hu (congrArg Sum.inl h)⟩
        | ⟨.inr w, _⟩ => .inr w
      invFun := fun
        | .inl ⟨u, hu⟩ => ⟨.inl u, fun h ↦ hu (Sum.inl.inj h)⟩
        | .inr w => ⟨.inr w, by simp⟩
      left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
      right_inv := fun | .inl ⟨_, _⟩ => rfl | .inr _ => rfl }
  map_rel_iff' := by
    rintro ⟨a | a, _⟩ ⟨b | b, _⟩ <;> simp

private def isoJoinInduceLinkInl {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) :
    (G.join H).induce ((G.join H).closedNeighborSet (.inl x))ᶜ ≃g
      G.induce (G.closedNeighborSet x)ᶜ where
  toEquiv :=
    { toFun := fun
        | ⟨.inl u, hu⟩ => ⟨u, fun h ↦ hu (by
            rcases h with rfl | hxu
            · exact Or.inl rfl
            · exact Or.inr ((SimpleGraph.join_adj_inl (G := G) (H := H)).mpr hxu))⟩
        | ⟨.inr w, hw⟩ =>
          absurd (Or.inr (SimpleGraph.join_adj_inl_inr (G := G) (H := H) x w)) hw
      invFun := fun ⟨u, hu⟩ ↦ ⟨.inl u, fun h ↦ hu (by
        rcases h with h1 | hxu
        · exact Or.inl (Sum.inl.inj h1)
        · exact Or.inr ((SimpleGraph.join_adj_inl (G := G) (H := H)).mp hxu))⟩
      left_inv := fun
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr w, hw⟩ =>
          absurd (Or.inr (SimpleGraph.join_adj_inl_inr (G := G) (H := H) x w)) hw
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · simp
    · exact absurd (Or.inr (SimpleGraph.join_adj_inl_inr (G := G) (H := H) x b)) hb
    · exact absurd (Or.inr (SimpleGraph.join_adj_inl_inr (G := G) (H := H) x a)) ha
    · exact absurd (Or.inr (SimpleGraph.join_adj_inl_inr (G := G) (H := H) x a)) ha

private lemma isVertexDecomposable_top_join_aux :
    ∀ n : ℕ, ∀ {V : Type u} {W : Type v} [Finite V] [Nonempty W] {H : SimpleGraph W},
      Nat.card V = n → IsVertexDecomposable H →
      IsVertexDecomposable ((⊤ : SimpleGraph V).join H) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V W _ _ H hn hH
    rcases isEmpty_or_nonempty V with hEV | hNV
    · exact Iso.isVertexDecomposable hH (isoJoinEmptyLeft (⊤ : SimpleGraph V) H).symm
    · obtain ⟨x⟩ := hNV
      obtain ⟨w₀⟩ := ‹Nonempty W›
      have hshed : IsSheddingVertex ((⊤ : SimpleGraph V).join H) (.inl x) := by
        rw [isSheddingVertex_iff]
        intro S hSsub _
        have hSempty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          rcases z with u | w
          · by_cases hux : u = x
            · exact hSsub hz (Or.inl (congrArg Sum.inl hux))
            · exact hSsub hz (Or.inr
                ((SimpleGraph.join_adj_inl (G := (⊤ : SimpleGraph V)) (H := H)).mpr
                  ((SimpleGraph.top_adj x u).mpr (Ne.symm hux))))
          · exact hSsub hz (Or.inr
              (SimpleGraph.join_adj_inl_inr (G := (⊤ : SimpleGraph V)) (H := H) x w))
        rw [hSempty]
        exact ⟨.inr w₀, Sum.inl_ne_inr.symm, Set.notMem_empty _, fun _ hu ↦ hu.elim⟩
      have htop_ind : (⊤ : SimpleGraph V).induce ({x}ᶜ : Set V) = ⊤ := by
        ext ⟨a, _⟩ ⟨b, _⟩; simp
      have hlt : Nat.card ↥({x}ᶜ : Set V) < n := hn ▸ natCard_compl_singleton_lt x
      have hdel_ih := ih _ hlt rfl hH (V := ↥({x}ᶜ : Set V))
      have hdel : IsVertexDecomposable
          (((⊤ : SimpleGraph V).join H).induce ({Sum.inl x}ᶜ)) := by
        rw [← htop_ind] at hdel_ih
        exact Iso.isVertexDecomposable hdel_ih (isoJoinInduceInl (⊤ : SimpleGraph V) H x).symm
      have hlink : IsVertexDecomposable (((⊤ : SimpleGraph V).join H).induce
          (((⊤ : SimpleGraph V).join H).closedNeighborSet (.inl x))ᶜ) := by
        have hbot : (⊤ : SimpleGraph V).induce
            ((⊤ : SimpleGraph V).closedNeighborSet x)ᶜ = ⊥ := by
          ext ⟨a, ha⟩ ⟨b, _⟩; simp at ha
        have hvd : IsVertexDecomposable
            ((⊤ : SimpleGraph V).induce ((⊤ : SimpleGraph V).closedNeighborSet x)ᶜ) := by
          rw [hbot]; exact .of_bot
        exact Iso.isVertexDecomposable hvd (isoJoinInduceLinkInl (⊤ : SimpleGraph V) H x).symm
      exact .of_shedding (.inl x) hshed hdel hlink

private lemma isSheddingVertex_left_of_join_of_nontrivial {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {x : V} (hx_nt : ∃ w : V, w ≠ x)
    (hx : IsSheddingVertex (G.join H) (.inl x)) : IsSheddingVertex G x := by
  rw [isSheddingVertex_iff] at hx ⊢
  intro S hSsub hSind
  by_cases hSne : S.Nonempty
  · let S' : Set (V ⊕ W) := Sum.inl '' S
    have hS'sub : S' ⊆ ((G.join H).closedNeighborSet (.inl x))ᶜ := by
      rintro z ⟨u, huS, rfl⟩ hmem
      apply hSsub huS
      rcases hmem with h1 | h1
      · exact Or.inl (Sum.inl.inj h1)
      · exact Or.inr ((SimpleGraph.join_adj_inl (G := G) (H := H)).mp h1)
    have hS'ind : (G.join H).IsIndepSet S' := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
      exact hSind ha hb (fun h ↦ hab (congrArg Sum.inl h)) (SimpleGraph.join_adj_inl.mp hadj)
    obtain ⟨z, hzx, hzS', hno⟩ := hx S' hS'sub hS'ind
    rcases z with w | y
    · refine ⟨w, fun h ↦ hzx (congrArg Sum.inl h), fun hwS ↦ hzS' ⟨w, hwS, rfl⟩,
        fun u huS hadj ↦ hno (.inl u) ⟨u, huS, rfl⟩ (SimpleGraph.join_adj_inl.mpr hadj)⟩
    · exfalso
      obtain ⟨u, huS⟩ := hSne
      exact hno (.inl u) ⟨u, huS, rfl⟩ (SimpleGraph.join_adj_inl_inr u y)
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    obtain ⟨w, hwx⟩ := hx_nt
    exact ⟨w, hwx, Set.notMem_empty w, fun _ hu ↦ hu.elim⟩

private lemma isVertexDecomposable_join_ne_bot {V : Type u} {W : Type v} [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hbot : G.join H = ⊥) : False := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  have hadj : (G.join H).Adj (.inl u) (.inr w) := SimpleGraph.join_adj_inl_inr u w
  rw [hbot] at hadj
  exact hadj

private def isoJoinInduceInr {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (y : W) :
    (G.join H).induce ({Sum.inr y}ᶜ : Set (V ⊕ W)) ≃g G.join (H.induce ({y}ᶜ : Set W)) where
  toEquiv :=
    { toFun := fun
        | ⟨.inl u, _⟩ => .inl u
        | ⟨.inr w, hw⟩ => .inr ⟨w, fun h ↦ hw (congrArg Sum.inr h)⟩
      invFun := fun
        | .inl u => ⟨.inl u, by simp⟩
        | .inr ⟨w, hw⟩ => ⟨.inr w, fun h ↦ hw (Sum.inr.inj h)⟩
      left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
      right_inv := fun | .inl _ => rfl | .inr ⟨_, _⟩ => rfl }
  map_rel_iff' := by
    rintro ⟨a | a, _⟩ ⟨b | b, _⟩ <;> simp

private def isoJoinInduceLinkInr {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (y : W) :
    (G.join H).induce ((G.join H).closedNeighborSet (.inr y))ᶜ ≃g
      H.induce (H.closedNeighborSet y)ᶜ where
  toEquiv :=
    { toFun := fun
        | ⟨.inl u, hu⟩ => False.elim (hu (Or.inr
            (SimpleGraph.join_adj_inr_inl (G := G) (H := H) y u)))
        | ⟨.inr w, hw⟩ => ⟨w, fun h ↦ hw (by
            rcases h with rfl | hyw
            · exact Or.inl rfl
            · exact Or.inr ((SimpleGraph.join_adj_inr (G := G) (H := H)).mpr hyw))⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨.inr w, fun h ↦ hw (by
        rcases h with h1 | hyw
        · exact Or.inl (Sum.inr.inj h1)
        · exact Or.inr ((SimpleGraph.join_adj_inr (G := G) (H := H)).mp hyw))⟩
      left_inv := fun z ↦ by
        rcases z with ⟨u | w, hw⟩
        · exact False.elim (hw (Or.inr (SimpleGraph.join_adj_inr_inl (G := G) (H := H) y u)))
        · rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · exfalso; exact ha (Or.inr (SimpleGraph.join_adj_inr_inl (G := G) (H := H) y a))
    · exfalso; exact ha (Or.inr (SimpleGraph.join_adj_inr_inl (G := G) (H := H) y a))
    · exfalso; exact hb (Or.inr (SimpleGraph.join_adj_inr_inl (G := G) (H := H) y b))
    · simp

private lemma isVertexDecomposable_of_join_aux :
    ∀ n : ℕ, ∀ {V : Type u} {W : Type v} [Finite V] [Finite W]
      {G : SimpleGraph V} {H : SimpleGraph W},
      Nat.card V + Nat.card W = n →
      IsVertexDecomposable (G.join H) →
      IsVertexDecomposable G ∧ IsVertexDecomposable H ∧ (G = ⊤ ∨ H = ⊤) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V W _ _ G H hn hJ
    rcases isEmpty_or_nonempty V with hEV | hNV
    · have hGtop : G = ⊤ := Subsingleton.elim _ _
      have hGbot : G = ⊥ := Subsingleton.elim _ _
      exact ⟨hGbot ▸ .of_bot, Iso.isVertexDecomposable hJ (isoJoinEmptyLeft G H), Or.inl hGtop⟩
    rcases isEmpty_or_nonempty W with hEW | hNW
    · have hHtop : H = ⊤ := Subsingleton.elim _ _
      have hHbot : H = ⊥ := Subsingleton.elim _ _
      let e : G.join H ≃g G := SimpleGraph.Iso.joinComm.trans (isoJoinEmptyLeft H G)
      exact ⟨Iso.isVertexDecomposable hJ e, hHbot ▸ .of_bot, Or.inr hHtop⟩
    have hsh : G = ⊤ ∨ H = ⊤ := eq_top_or_eq_top_of_isShellableGraph_join hJ.isShellableGraph
    have hleft : IsVertexDecomposable G := by
      by_cases hGbot : G = ⊥
      · rw [hGbot]; exact .of_bot
      have hVnt : Nontrivial V := by
        by_contra! hsub
        exact hGbot (Subsingleton.elim _ _)
      have hcases : ∀ {K : SimpleGraph (V ⊕ W)},
          K = G.join H → IsVertexDecomposable K → IsVertexDecomposable G := by
        intro K hKeq hK
        cases hK with
        | of_bot => exact False.elim (isVertexDecomposable_join_ne_bot hKeq.symm)
        | of_shedding z₀ hz₀ hdel₀ hlink₀ =>
          subst hKeq
          rcases z₀ with x | y
          · have hdel_lt : Nat.card ↥({x}ᶜ : Set V) + Nat.card W < n := by
              have := natCard_compl_singleton_lt x; omega
            have hdel_J : IsVertexDecomposable ((G.induce ({x}ᶜ)).join H) :=
              Iso.isVertexDecomposable hdel₀ (isoJoinInduceInl G H x)
            have hdel_G : IsVertexDecomposable (G.induce ({x}ᶜ)) :=
              (ih _ hdel_lt rfl hdel_J).1
            have hlink_G : IsVertexDecomposable (G.induce (G.closedNeighborSet x)ᶜ) :=
              Iso.isVertexDecomposable hlink₀ (isoJoinInduceLinkInl G H x)
            obtain ⟨w, hwx⟩ := exists_ne x
            exact .of_shedding x (isSheddingVertex_left_of_join_of_nontrivial ⟨w, hwx⟩ hz₀)
              hdel_G hlink_G
          · have hdel_lt : Nat.card V + Nat.card ↥({y}ᶜ : Set W) < n := by
              have := natCard_compl_singleton_lt y; omega
            have hdel_J : IsVertexDecomposable (G.join (H.induce ({y}ᶜ))) :=
              Iso.isVertexDecomposable hdel₀ (isoJoinInduceInr G H y)
            exact (ih _ hdel_lt rfl hdel_J).1
      exact hcases rfl hJ
    have hright : IsVertexDecomposable H := by
      by_cases hHbot : H = ⊥
      · rw [hHbot]; exact .of_bot
      have hWnt : Nontrivial W := by
        by_contra! hsub
        exact hHbot (Subsingleton.elim _ _)
      have hcases : ∀ {K : SimpleGraph (V ⊕ W)},
          K = G.join H → IsVertexDecomposable K → IsVertexDecomposable H := by
        intro K hKeq hK
        cases hK with
        | of_bot => exact False.elim (isVertexDecomposable_join_ne_bot hKeq.symm)
        | of_shedding z₀ hz₀ hdel₀ hlink₀ =>
          subst hKeq
          rcases z₀ with x | y
          · have hdel_lt : Nat.card ↥({x}ᶜ : Set V) + Nat.card W < n := by
              have := natCard_compl_singleton_lt x; omega
            have hdel_J : IsVertexDecomposable ((G.induce ({x}ᶜ)).join H) :=
              Iso.isVertexDecomposable hdel₀ (isoJoinInduceInl G H x)
            exact (ih _ hdel_lt rfl hdel_J).2.1
          · have hdel_lt : Nat.card V + Nat.card ↥({y}ᶜ : Set W) < n := by
              have := natCard_compl_singleton_lt y; omega
            have hdel_J : IsVertexDecomposable (G.join (H.induce ({y}ᶜ))) :=
              Iso.isVertexDecomposable hdel₀ (isoJoinInduceInr G H y)
            have hdel_H : IsVertexDecomposable (H.induce ({y}ᶜ)) :=
              (ih _ hdel_lt rfl hdel_J).2.1
            have hlink_H : IsVertexDecomposable (H.induce (H.closedNeighborSet y)ᶜ) :=
              Iso.isVertexDecomposable hlink₀ (isoJoinInduceLinkInr G H y)
            obtain ⟨w, hwy⟩ := exists_ne y
            have hz₀' : IsSheddingVertex (H.join G) (.inl y) :=
              (Iso.isSheddingVertex_iff SimpleGraph.Iso.joinComm).mp hz₀
            exact .of_shedding y (isSheddingVertex_left_of_join_of_nontrivial ⟨w, hwy⟩ hz₀')
              hdel_H hlink_H
      exact hcases rfl hJ
    exact ⟨hleft, hright, hsh⟩

/-- A complete join `G.join H` of finite simple graphs is vertex decomposable if and only if `G`
and `H` are vertex decomposable and at least one of `G` and `H` is complete. -/
theorem isVertexDecomposable_join_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    IsVertexDecomposable (G.join H) ↔
      IsVertexDecomposable G ∧ IsVertexDecomposable H ∧ (G = ⊤ ∨ H = ⊤) := by
  refine ⟨isVertexDecomposable_of_join_aux (Nat.card V + Nat.card W) rfl, ?_⟩
  rintro ⟨hG, hH, rfl | rfl⟩
  · rcases isEmpty_or_nonempty W with hEW | hNW
    · let e : (⊤ : SimpleGraph V).join H ≃g (⊤ : SimpleGraph V) :=
        SimpleGraph.Iso.joinComm.trans (isoJoinEmptyLeft H (⊤ : SimpleGraph V))
      exact Iso.isVertexDecomposable isVertexDecomposable_top e.symm
    · exact isVertexDecomposable_top_join_aux (Nat.card V) rfl hH
  · rcases isEmpty_or_nonempty V with hEV | hNV
    · exact Iso.isVertexDecomposable isVertexDecomposable_top
        (isoJoinEmptyLeft G (⊤ : SimpleGraph W)).symm
    · exact Iso.isVertexDecomposable
        (isVertexDecomposable_top_join_aux (Nat.card W) rfl hG) SimpleGraph.Iso.joinComm

/-- If the join `G.join H` of two finite nonempty simple graphs is Cohen–Macaulay over a field `K`,
then `G.indepNum = H.indepNum`. -/
theorem indepNum_eq_of_isCohenMacaulayGraph_join {K : Type*} [Field K]
    {V : Type u} {W : Type v} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hCM : IsCohenMacaulayGraph K (G.join H)) :
    G.indepNum = H.indepNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨A, hSA, hA⟩ := exists_maximal_isIndepSet_superset hs.isIndepSet
  have hA_card : A.ncard = G.indepNum := by
    let Af : Finset V := A.toFinite.toFinset
    have hAf : (Af : Set V) = A := Set.Finite.coe_toFinset _
    refine le_antisymm ?_ ?_
    · rw [← hAf, Set.ncard_coe_finset]
      exact (hAf.symm ▸ hA.prop).card_le_indepNum
    · have hle := Set.ncard_le_ncard hSA (Set.toFinite A)
      rwa [Set.ncard_coe_finset, hs.card_eq] at hle
  obtain ⟨t, ht⟩ := H.exists_isNIndepSet_indepNum
  obtain ⟨B, htB, hB⟩ := exists_maximal_isIndepSet_superset ht.isIndepSet
  have hB_card : B.ncard = H.indepNum := by
    let Bf : Finset W := B.toFinite.toFinset
    have hBf : (Bf : Set W) = B := Set.Finite.coe_toFinset _
    refine le_antisymm ?_ ?_
    · rw [← hBf, Set.ncard_coe_finset]
      exact (hBf.symm ▸ hB.prop).card_le_indepNum
    · have hle := Set.ncard_le_ncard htB (Set.toFinite B)
      rwa [Set.ncard_coe_finset, ht.card_eq] at hle
  have hUnm := hCM.isUnmixedGraph
  have heq := isUnmixedGraph_iff.mp hUnm
    (maximal_isIndepSet_join_iff.mpr (Or.inl ⟨A, hA, rfl⟩))
    (maximal_isIndepSet_join_iff.mpr (Or.inr ⟨B, hB, rfl⟩))
  rwa [Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, hA_card, hB_card] at heq

private lemma join_eq_top_iff {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} :
    G.join H = ⊤ ↔ G = ⊤ ∧ H = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext a b
      have h' := congrArg (fun (K : SimpleGraph (V ⊕ W)) ↦ K.Adj (.inl a) (.inl b)) h
      simpa using h'
    · ext a b
      have h' := congrArg (fun (K : SimpleGraph (V ⊕ W)) ↦ K.Adj (.inr a) (.inr b)) h
      simpa using h'
  · rintro ⟨rfl, rfl⟩
    ext (a | a) (b | b) <;> simp

private lemma eq_top_of_indepNum_eq_one {V : Type u} [Finite V] {G : SimpleGraph V}
    (h1 : G.indepNum = 1) : G = ⊤ := by
  ext a b
  refine ⟨fun h ↦ (SimpleGraph.top_adj a b).mpr h.ne, fun h ↦ ?_⟩
  by_contra hna
  have hab : a ≠ b := (SimpleGraph.top_adj a b).mp h
  classical
  let _ := Fintype.ofFinite V
  let s : Finset V := {a, b}
  have hind : G.IsIndepSet (s : Set V) := by
    rintro x hx y hy hxy hadj
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hxy rfl
  have hcard : s.card = 2 := Finset.card_pair hab
  have hle : 2 ≤ G.indepNum := hcard ▸ hind.card_le_indepNum
  omega

/-- If the join `G.join H` of two finite nonempty simple graphs is Cohen–Macaulay over a field `K`,
then `G.join H` is vertex decomposable if and only if `G.join H = ⊤`. -/
theorem isVertexDecomposable_join_iff_eq_top_of_isCohenMacaulayGraph {K : Type*} [Field K]
    {V : Type u} {W : Type v} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hCM : IsCohenMacaulayGraph K (G.join H)) :
    IsVertexDecomposable (G.join H) ↔ G.join H = ⊤ := by
  refine ⟨fun hVD ↦ ?_, fun htop ↦ ?_⟩
  · have heq := indepNum_eq_of_isCohenMacaulayGraph_join hCM
    obtain ⟨_, _, htop⟩ := isVertexDecomposable_join_iff.mp hVD
    rcases htop with rfl | rfl
    · have h1 : H.indepNum = 1 := by
        rw [← heq, SimpleGraph.indepNum_top_of_nonempty]
      exact join_eq_top_iff.mpr ⟨rfl, eq_top_of_indepNum_eq_one h1⟩
    · have h1 : G.indepNum = 1 := by
        rw [heq, SimpleGraph.indepNum_top_of_nonempty]
      exact join_eq_top_iff.mpr ⟨eq_top_of_indepNum_eq_one h1, rfl⟩
  · rw [htop]; exact isVertexDecomposable_top

end CompleteJoin

end Papers.arxiv_2306_07354

end
