module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kwaśny and Marcin Stawiski,
   "Breaking small automorphisms by list colourings", arXiv:2306.12178 (v1),
   https://arxiv.org/abs/2306.12178, DOI: https://doi.org/10.1002/jgt.23181.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_12178.Defs
public import Papers.arxiv_2306_12178.Sharpness

import Papers.arxiv_2306_12178.AlmostDistinguishing
import Papers.arxiv_2306_12178.ComponentGluing
import Papers.arxiv_2306_12178.ListCompression

/-!
# List Total Colourings Breaking Small Automorphisms (`arXiv:2306.12178v1`)

Formalization of the main list total-colouring theorem and its sharpness equalities on $K_3$ for
Jakub Kwaśny and Marcin Stawiski, *Breaking small automorphisms by list colourings*
(`arXiv:2306.12178v1`).

Every locally finite simple graph without a $K_2$ connected component admits a total colouring from
any assignment of vertex and edge lists of size at least $2$ that breaks all small automorphisms. On
each connected component $H$, choosing a root vertex $r$, applying the rooted $2$-list edge
colouring to $(H, r)$, and assigning $r$ a colour from its vertex list avoided by all other vertices
of $H$ pins $r$ under every colour-preserving automorphism of $H$ and therefore breaks all small
automorphisms of $H$. Combining this upper bound with the $K_3$ lower bounds yields exact values of
both the ordinary and list small distinguishing total indices on $K_3$.

## Main declarations

- **List total colourings and upper bounds** (`Papers.arxiv_2306_12178`):
  `exists_totalFromLists_breaksSmallAuts_of_two_lists`,
  `exists_finset_totalBreaksSmallAuts_of_card_two`,
  `admitsSmallListDistinguishingTotalLabeling_two`,
  `smallListDistinguishingTotalIndex_le_two`,
  `smallDistinguishingTotalIndex_le_two`.
- **Sharpness equalities on $K_3$** (`Papers.arxiv_2306_12178`):
  `smallDistinguishingTotalIndex_complete_three`,
  `smallListDistinguishingTotalIndex_complete_three`.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Section 3 (`main.tex:121–130`): `exists_totalFromLists_breaksSmallAuts_of_two_lists`,
    `exists_finset_totalBreaksSmallAuts_of_card_two`,
    `admitsSmallListDistinguishingTotalLabeling_two`,
    `smallListDistinguishingTotalIndex_le_two`,
    `smallDistinguishingTotalIndex_le_two`.
  - Abstract and Section 1 (`main.tex:38, 62`, sharpness of $2$-list total colourings):
    `smallDistinguishingTotalIndex_complete_three`,
    `smallListDistinguishingTotalIndex_complete_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph

/-! ### 1. Connected-Component Root-Pinning Total Colouring -/

section ComponentStep

private lemma exists_color_of_two_le_encard {K : Type*} {S : Set K}
    (hS : (2 : ℕ∞) ≤ S.encard) : ∃ k : K, k ∈ S := by
  obtain ⟨f, hf⟩ := exists_embedding_fin_of_le_encard hS
  exact ⟨f 0, hf 0⟩

private lemma exists_color_ne_of_two_le_encard {K : Type*} {S : Set K}
    (hS : (2 : ℕ∞) ≤ S.encard) (bad : K) : ∃ k ∈ S, k ≠ bad := by
  obtain ⟨f, hf⟩ := exists_embedding_fin_of_le_encard hS
  by_cases h0 : f 0 = bad
  · exact ⟨f 1, hf 1, fun h1 ↦ absurd (f.injective (h1.trans h0.symm)) (by decide)⟩
  · exact ⟨f 0, hf 0, h0⟩

private lemma exists_component_totalLabeling
    {V K : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hnoK2 : HasNoK2Component G)
    {L : (V ⊕ G.edgeSet) → Set K}
    (hL : ∀ x : V ⊕ G.edgeSet, (2 : ℕ∞) ≤ (L x).encard)
    (C : G.ConnectedComponent) :
    ∃ cC : TotalLabeling C.toSimpleGraph K,
      cC.FromLists (restrictTotalLists L C) ∧ cC.BreaksSmallAuts := by
  classical
  let _ : C.toSimpleGraph.LocallyFinite := locallyFiniteConnectedComponent C
  have hconnC : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  have hnotK2C : ¬ IsK2Graph C.toSimpleGraph := hasNoK2Component_iff.mp hnoK2 C
  let r : C := ⟨C.out, C.out_eq⟩
  obtain ⟨cE, hcEL, hcEBreak⟩ := exists_edgeFromLists_breaksRootedSmallAuts hconnC hnotK2C r
    (L := fun e ↦ L (Sum.inr (C.toSimpleGraph_hom.mapEdgeSet e)))
    (fun e ↦ hL (Sum.inr (C.toSimpleGraph_hom.mapEdgeSet e)))
  obtain ⟨kr, hkr⟩ := exists_color_of_two_le_encard (hL (Sum.inl r.1))
  choose cVOther hcVMem hcVNe using fun u : C ↦
    exists_color_ne_of_two_le_encard (hL (Sum.inl u.1)) kr
  let cV : C → K := fun u ↦ if u = r then kr else cVOther u
  let cC : TotalLabeling C.toSimpleGraph K := TotalLabeling.ofVertAndEdge cV cE
  have hcCL : cC.FromLists (restrictTotalLists L C) := by
    rw [TotalLabeling.fromLists_iff]
    rintro (u | e)
    · dsimp only [cC]
      rw [TotalLabeling.ofVertAndEdge_inl, restrictTotalLists_inl]
      by_cases hur : u = r
      · rw [hur]
        simpa [cV] using hkr
      · simpa [cV, hur] using hcVMem u
    · dsimp only [cC]
      rw [TotalLabeling.ofVertAndEdge_inr, restrictTotalLists_inr]
      exact edgeFromLists_iff.mp hcEL e
  have hcCBreak : cC.BreaksSmallAuts := by
    rw [TotalLabeling.breaksSmallAuts_iff]
    intro φ hsmall
    rw [TotalLabeling.breaks_iff]
    intro hpres
    obtain ⟨hpresV, hpresE⟩ := TotalLabeling.preserves_iff_vert_and_edge.mp hpres
    rw [TotalLabeling.vertColoring_ofVertAndEdge] at hpresV
    rw [TotalLabeling.edgeLabeling_ofVertAndEdge] at hpresE
    have hfix : FixesRoot C.toSimpleGraph φ r := by
      rw [fixesRoot_iff]
      by_contra hne
      have hcol := hpresV r
      have h1 : cV (φ r) = cVOther (φ r) := by simp [cV, hne]
      have h2 : cV r = kr := by simp [cV]
      exact hcVNe (φ r) (h1.symm.trans (hcol.trans h2))
    exact edgeBreaks_iff.mp (breaksRootedSmallAuts_iff.mp hcEBreak φ hfix hsmall) hpresE
  exact ⟨cC, hcCL, hcCBreak⟩

end ComponentStep

/-! ### 2. Main List Total-Colouring Theorem and Distinguishing Index Bounds -/

/-- Every locally finite simple graph `G` without a $K_2$ connected component admits a total
colouring chosen from any assignment `L` of vertex and edge lists of extended cardinality at least
`2` that breaks all small automorphisms of `G`. -/
theorem exists_totalFromLists_breaksSmallAuts_of_two_lists
    {V K : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G)
    {L : (V ⊕ G.edgeSet) → Set K}
    (hL : ∀ x : V ⊕ G.edgeSet, (2 : ℕ∞) ≤ (L x).encard) :
    ∃ c : TotalLabeling G K, c.FromLists L ∧ c.BreaksSmallAuts := by
  choose cC hcCL hcCBreak using exists_component_totalLabeling hnoK2 hL
  exact ⟨glueTotalLabeling cC, fromLists_glueTotalLabeling hcCL,
    breaksSmallAuts_glueTotalLabeling hcCBreak⟩

/-- Finite-list (`Finset`) specialization of `exists_totalFromLists_breaksSmallAuts_of_two_lists`
for vertex and edge lists of exact cardinality `2`. -/
theorem exists_finset_totalBreaksSmallAuts_of_card_two
    {V K : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G)
    {L : (V ⊕ G.edgeSet) → Finset K}
    (hL : ∀ x : V ⊕ G.edgeSet, (L x).card = 2) :
    ∃ c : TotalLabeling G K, (∀ x : V ⊕ G.edgeSet, c x ∈ L x) ∧ c.BreaksSmallAuts := by
  obtain ⟨c, hcL, hbreak⟩ := exists_totalFromLists_breaksSmallAuts_of_two_lists hnoK2
    (L := fun x ↦ (L x : Set K)) fun x ↦ by
      rw [Set.encard_coe_eq_coe_finsetCard, hL x]
      rfl
  exact ⟨c, fun x ↦ TotalLabeling.fromLists_iff.mp hcL x, hbreak⟩

/-- Every locally finite simple graph without a $K_2$ connected component admits $2$-list
small-distinguishing total colourings. -/
theorem admitsSmallListDistinguishingTotalLabeling_two
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G) :
    AdmitsSmallListDistinguishingTotalLabeling G 2 :=
  admitsSmallListDistinguishingTotalLabeling_iff.mpr fun _ _ hL ↦
    exists_totalFromLists_breaksSmallAuts_of_two_lists hnoK2 hL

/-- The small list distinguishing total index of any locally finite simple graph without a $K_2$
connected component is at most `2`. -/
theorem smallListDistinguishingTotalIndex_le_two
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G) :
    smallListDistinguishingTotalIndex G ≤ 2 :=
  (smallListDistinguishingTotalIndex_le_iff (k := 2)).mpr
    (admitsSmallListDistinguishingTotalLabeling_two hnoK2)

/-- The small distinguishing total index of any locally finite simple graph without a $K_2$
connected component is at most `2`. -/
theorem smallDistinguishingTotalIndex_le_two
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hnoK2 : HasNoK2Component G) :
    smallDistinguishingTotalIndex G ≤ 2 :=
  (smallDistinguishingTotalIndex_le_smallListDistinguishingTotalIndex G).trans
    (smallListDistinguishingTotalIndex_le_two hnoK2)

/-! ### 3. Exact Total Distinguishing Indices of $K_3$ -/

/-- Exact value of the small distinguishing total index on $K_3$:
`smallDistinguishingTotalIndex (⊤ : SimpleGraph (Fin 3)) = 2`. -/
theorem smallDistinguishingTotalIndex_complete_three :
    smallDistinguishingTotalIndex (⊤ : SimpleGraph (Fin 3)) = 2 := by
  classical
  exact le_antisymm
    (smallDistinguishingTotalIndex_le_two (hasNoK2Component_complete_fin (by decide)))
    two_le_smallDistinguishingTotalIndex_complete_three

/-- Exact value of the small list distinguishing total index on $K_3$:
`smallListDistinguishingTotalIndex (⊤ : SimpleGraph (Fin 3)) = 2`. -/
theorem smallListDistinguishingTotalIndex_complete_three :
    smallListDistinguishingTotalIndex (⊤ : SimpleGraph (Fin 3)) = 2 := by
  classical
  exact le_antisymm
    (smallListDistinguishingTotalIndex_le_two (hasNoK2Component_complete_fin (by decide)))
    two_le_smallListDistinguishingTotalIndex_complete_three

end Papers.arxiv_2306_12178
