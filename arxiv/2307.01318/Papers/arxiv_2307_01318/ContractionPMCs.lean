module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A contraction-recursive
   algorithm for treewidth", arXiv:2307.01318, https://arxiv.org/abs/2307.01318. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01318.BTDynamicProgramming

import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Uncontracting and Contracting Potential Maximal Cliques (Sections 6–7)

This module formalizes the uncontraction and contraction operations on tree-decompositions and
potential maximal clique families (Sections 6–7, `main.tex:821-895`).

## Main definitions

- `Papers.arxiv_2307_01318.uncontractWeight`, `uncontractPMCs` (Equations (2)–(3) and
  Algorithm 3, `main.tex:855-880`)
- `Papers.arxiv_2307_01318.contractWeight`, `contractPMCs` (Section 7, `main.tex:882-894`)

## Main results

- `Papers.arxiv_2307_01318.IsContractor.isTreeDecomposition_uncontract` and
  `treewidth_le_treewidth_contractEdge_add_one` (`main.tex:218-222`).
- `Papers.arxiv_2307_01318.IsMinimalizationOfTD.exists_bag_eq_of_isPMC_preimage`:
  uncontracted PMC preservation under minimalization (`main.tex:845-853`).
- `Papers.arxiv_2307_01318.uncontractPMCs_subset_pmcs`,
  `pmcTreewidth_uncontractPMCs_le`, and `pmcTreewidth_uncontractPMCs_contractEdge_le`.
- `Papers.arxiv_2307_01318.IsContractor.isTreeDecomposition_contract`,
  `contractPMCs_subset_pmcs`, and `pmcTreewidth_contractPMCs_le`.
-/

public section

namespace Papers.arxiv_2307_01318

open SimpleGraph

/-! ### 1. Uncontracting Tree-Decompositions and PMCs (Section 6, `main.tex:821-880`) -/

section Uncontract

variable {V W I J : Type*}

/-- Uncontracting a tree-decomposition `(T, bag)` of `G / γ` by taking preimages `γ ⁻¹' bag i`
yields a valid tree-decomposition of `G` (`γ⁻¹(T)`, Section 1, `main.tex:218-222`; Section 6,
`main.tex:828-839`). -/
theorem IsContractor.isTreeDecomposition_uncontract {G : SimpleGraph V} {γ : V → W}
    (_ : IsContractor G γ) {T : SimpleGraph I} {bag : I → Set W}
    (hTD : (contractGraph G γ).IsTreeDecomposition T bag) :
    G.IsTreeDecomposition T (fun i ↦ γ ⁻¹' bag i) := by
  refine ⟨hTD.isTree, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hv : γ v ∈ ⋃ i, bag i := by rw [hTD.iUnion_eq_univ]; trivial
    exact Set.mem_iUnion.mp hv
  · intro u v huv
    by_cases hEq : γ u = γ v
    · have hu : γ u ∈ ⋃ i, bag i := by rw [hTD.iUnion_eq_univ]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      exact ⟨i, hi, show γ v ∈ bag i from hEq ▸ hi⟩
    · exact hTD.exists_bag_of_adj
        (contractGraph_adj_iff.mpr ⟨hEq, u, v, huv, rfl, rfl⟩)
  · intro v
    exact hTD.preconnected_fiber (γ v)

/-- For a single edge `e ∈ G.edgeSet`, the preimage of any subset `X ⊆ V(G / e)` under
`contractProj e` has cardinality at most `|X| + 1` (`main.tex:218-222`). -/
theorem ncard_preimage_contractProj_le [Finite V] {e : Sym2 V} (X : Set (Quotient (edgeSetoid e))) :
    (contractProj e ⁻¹' X).ncard ≤ X.ncard + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  revert X
  refine Sym2.ind (fun u v X ↦ ?_) e
  let S : Set V := contractProj s(u, v) ⁻¹' X
  have hinj : Set.InjOn (contractProj s(u, v)) (S \ {v}) := by
    intro a ⟨_, hav⟩ b ⟨_, hbv⟩ hEq
    have hrel : (edgeSetoid s(u, v)).r a b := Quotient.exact hEq
    rcases hrel with hEq' | hpair
    · exact hEq'
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hbv rfl).elim
      · exact (hav rfl).elim
  have h1 : (S \ {v}).ncard ≤ X.ncard := by
    rw [Set.ncard_eq_toFinset_card (S \ {v}) (Set.toFinite _),
      Set.ncard_eq_toFinset_card X (Set.toFinite _)]
    refine Finset.card_le_card_of_injOn (contractProj s(u, v)) ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha ⊢
      exact ha.1
    · intro a ha b hb hEq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha hb
      exact hinj ha hb hEq
  have h2 : S ⊆ (S \ {v}) ∪ {v} := fun a ha ↦ by
    by_cases hav : a = v
    · exact Or.inr hav
    · exact Or.inl ⟨ha, hav⟩
  calc
    S.ncard ≤ ((S \ {v}) ∪ {v}).ncard := Set.ncard_le_ncard h2 (Set.toFinite _)
    _ ≤ (S \ {v}).ncard + ({v} : Set V).ncard := Set.ncard_union_le _ _
    _ = (S \ {v}).ncard + 1 := by rw [Set.ncard_singleton]
    _ ≤ X.ncard + 1 := by omega

/-- Uncontracting a single edge increases treewidth by at most `1`:
`tw(G) ≤ tw(G / e) + 1` (Section 1, `main.tex:218-222`). -/
theorem treewidth_le_treewidth_contractEdge_add_one [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    G.treewidth ≤ (G.contractEdge e).treewidth + 1 := by
  obtain ⟨hγ, hEq⟩ := IsContractor.of_mem_edgeSet he
  obtain ⟨m, T, bag, hTD⟩ := (G.contractEdge e).hasTreewidthLe_treewidth
  have hTD' : (contractGraph G (contractProj e)).IsTreeDecomposition T bag := hEq.symm ▸ hTD.1
  have hUnc : G.IsTreeDecomposition T (fun i ↦ contractProj e ⁻¹' bag i) :=
    hγ.isTreeDecomposition_uncontract hTD'
  refine G.treewidth_le_iff.mpr ⟨m, T, fun i ↦ contractProj e ⁻¹' bag i, hUnc,
    fun i ↦ ⟨Set.toFinite _, ?_⟩⟩
  dsimp only
  have h1 := ncard_preimage_contractProj_le (e := e) (bag i)
  have h2 := (hTD.2 i).2
  omega

/-- **Uncontracted PMC Preservation Theorem** (Section 6, `main.tex:845-853`):
let `(T, bag)` be a tree-decomposition of `G / γ` whose bags are PMCs of `G / γ`, and let
`X = bag i₀`. If `X' = γ ⁻¹' X` is a PMC of `G`, then EVERY minimalization `(T', bag')` of
`γ⁻¹(T)` MUST contain `X'` as a bag. -/
theorem IsMinimalizationOfTD.exists_bag_eq_of_isPMC_preimage [Finite V] [Finite W]
    {G : SimpleGraph V} {γ : V → W} (hγ : IsContractor G γ)
    {T : SimpleGraph I} {bag : I → Set W}
    (hTD : AdmitsTD (contractGraph G γ) (pmcs (contractGraph G γ)) T bag)
    {i₀ : I} (hPMC' : IsPMC G (γ ⁻¹' bag i₀))
    {T' : SimpleGraph J} {bag' : J → Set V}
    (hmin : IsMinimalizationOfTD G (fun i ↦ γ ⁻¹' bag i) T' bag') :
    ∃ j : J, bag' j = γ ⁻¹' bag i₀ := by
  classical
  let G' : SimpleGraph W := contractGraph G γ
  let X : Set W := bag i₀
  let X' : Set V := γ ⁻¹' X
  obtain ⟨H', hH'le, hH'min, hJT'⟩ := isMinimalizationOfTD_iff.mp hmin
  have hX'cl : H'.IsClique X' := by
    intro a ha b hb hne
    by_contra hnadjH'
    have hnadjG : ¬ G.Adj a b := fun h ↦ hnadjH' (hH'min.le h)
    obtain ⟨S', hS'min⟩ := exists_isMinVertexSep_of_ne_of_not_adj hne hnadjH'
    have hS'cl : H'.IsClique S' :=
      IsChordal.isClique_of_isMinVertexSep hH'min.isChordal hS'min
    have hUncTD : G.IsTreeDecomposition T (fun i ↦ γ ⁻¹' bag i) :=
      hγ.isTreeDecomposition_uncontract hTD.isTreeDecomposition
    have hFillTD : (cliqueUnionGraph (fun i ↦ γ ⁻¹' bag i)).IsTreeDecomposition T
        (fun i ↦ γ ⁻¹' bag i) :=
      ⟨hUncTD.isTree, hUncTD.iUnion_eq_univ, fun _ _ h ↦ h.2, hUncTD.preconnected_fiber⟩
    obtain ⟨j, hS'sub⟩ :=
      hFillTD.exists_subset_bag_of_isClique (Set.toFinite S') (hS'cl.mono hH'le)
    obtain ⟨C, hCcomp, haNC, hbNC⟩ :=
      hPMC'.exists_component_mem_openNeighborhood_of_not_adj ha hb hne hnadjG
    have hS'meetC : (S' ∩ C).Nonempty := by
      by_contra hE
      obtain ⟨_, c₁, hc₁C, hc₁a⟩ := mem_openNeighborhood_iff.mp haNC
      obtain ⟨_, c₂, hc₂C, hc₂b⟩ := mem_openNeighborhood_iff.mp hbNC
      obtain ⟨p, hp⟩ :=
        reachable_induce_iff.mp (hCcomp.connected.preconnected ⟨c₁, hc₁C⟩ ⟨c₂, hc₂C⟩)
      let pH : H'.Walk a b :=
        .cons (hH'min.le hc₁a.symm) ((p.map (Hom.ofLE hH'min.le)).concat (hH'min.le hc₂b))
      obtain ⟨z, hz, hzS'⟩ := (isVertexSep_iff.mp hS'min.1).2.2 pH
      simp only [pH, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, Walk.support_map, List.mem_map, Hom.ofLE_apply,
        exists_eq_right] at hz
      rcases hz with rfl | hmid | rfl
      · exact (isVertexSep_iff.mp hS'min.1).1 hzS'
      · exact hE ⟨z, hzS', hp z hmid⟩
      · exact (isVertexSep_iff.mp hS'min.1).2.1 hzS'
    obtain ⟨c₀, hc₀S', hc₀C⟩ := hS'meetC
    have hγc₀_notX : γ c₀ ∉ X := hCcomp.subset hc₀C
    let D : Set W := connectedComponentOf G' Xᶜ (γ c₀) hγc₀_notX
    have hDcomp : IsConnectedComponentOf G' Xᶜ D :=
      isConnectedComponentOf_connectedComponentOf G' Xᶜ hγc₀_notX
    have hγc₀D : γ c₀ ∈ D := self_mem_connectedComponentOf G' Xᶜ hγc₀_notX
    have hD_sub : bag j ⊆ D ∪ openNeighborhood G' D := by
      have hP_univ : IsPartialTD G' (pmcs G') Set.univ T bag := isPartialTD_univ_iff.mpr hTD
      have hD_univ : IsConnectedComponentOf G' (Set.univ \ bag i₀) D := by
        simpa [Set.compl_eq_univ_sdiff] using hDcomp
      have hsep := (hP_univ.restrict_component subset_rfl (by simp) hD_univ).1
      exact hsep j ⟨γ c₀, hS'sub hc₀S', hγc₀D⟩
    have hXpmc : IsPMC G' X := mem_pmcs_iff.mp (hTD.bag_mem i₀)
    obtain ⟨w₀, hw₀X, hw₀ND⟩ := Set.exists_of_ssubset (hXpmc.openNeighborhood_ssubset hDcomp)
    obtain ⟨w, hw⟩ := hγ.surjective w₀
    have hwX' : w ∈ X' := by simpa [X', hw] using hw₀X
    have hw_not_bagj : w ∉ γ ⁻¹' bag j := fun hmem ↦ by
      rcases hD_sub (by simpa [hw] using hmem) with hwD | hwND
      · exact hDcomp.subset hwD hw₀X
      · exact hw₀ND hwND
    have hw_notS' : w ∉ S' := fun hwS' ↦ hw_not_bagj (hS'sub hwS')
    have hreach_w : ∀ x ∈ X', x ∉ S' →
        ∃ p : H'.Walk x w, ∀ z ∈ p.support, z ∉ S' := by
      intro x hxX' hxS'
      by_cases hxw : x = w
      · subst hxw
        refine ⟨.nil, fun z hz ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hz
        rwa [hz]
      · by_cases hadj : G.Adj x w
        · refine ⟨.cons (hH'min.le hadj) .nil, fun z hz ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl <;> assumption
        · obtain ⟨C₁, hC₁, hxNC₁, hwNC₁⟩ :=
            hPMC'.exists_component_mem_openNeighborhood_of_not_adj hxX' hwX' hxw hadj
          have hC₁_disj : Disjoint C₁ (γ ⁻¹' bag j) := by
            refine Set.disjoint_left.mpr fun z hzC₁ hzbag ↦ ?_
            have hγz_notX : γ z ∉ X := hC₁.subset hzC₁
            have hγzD : γ z ∈ D := (hD_sub hzbag).resolve_right fun hND ↦
              hγz_notX (hDcomp.openNeighborhood_subset hND)
            have himg_sub : γ '' C₁ ⊆ Xᶜ := by
              rintro _ ⟨u, huC₁, rfl⟩; exact hC₁.subset huC₁
            have himg_conn : (G'.induce (γ '' C₁)).Connected := by
              rw [connected_iff]
              refine ⟨fun ⟨a', ha'⟩ ⟨b', hb'⟩ ↦ ?_, ⟨⟨γ z, z, hzC₁, rfl⟩⟩⟩
              obtain ⟨u₁, hu₁, rfl⟩ := ha'
              obtain ⟨u₂, hu₂, rfl⟩ := hb'
              obtain ⟨p, hp⟩ := reachable_induce_iff.mp
                (hC₁.connected.preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)
              have hlift : ∀ {x₁ x₂ : V} (q : G.Walk x₁ x₂) (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₁),
                  (∀ w ∈ q.support, w ∈ C₁) →
                  (G'.induce (γ '' C₁)).Reachable ⟨γ x₁, x₁, hx₁, rfl⟩ ⟨γ x₂, x₂, hx₂, rfl⟩ := by
                intro x₁ x₂ q
                induction q with
                | nil => intro hx₁ hx₂ _; exact .refl _
                | @cons p₁ p₂ _ hp₁₂ _ ih =>
                  intro hp₁C hx₂ hsupp
                  have hp₂C : p₂ ∈ C₁ := hsupp p₂ (by simp)
                  have hstep : (G'.induce (γ '' C₁)).Reachable
                      ⟨γ p₁, p₁, hp₁C, rfl⟩ ⟨γ p₂, p₂, hp₂C, rfl⟩ := by
                    by_cases hEq : γ p₁ = γ p₂
                    · have hsubeq : (⟨γ p₁, p₁, hp₁C, rfl⟩ : γ '' C₁) =
                          ⟨γ p₂, p₂, hp₂C, rfl⟩ := Subtype.ext hEq
                      rw [hsubeq]
                    · exact Adj.reachable (G := G'.induce (γ '' C₁))
                        (contractGraph_adj_iff.mpr ⟨hEq, p₁, p₂, hp₁₂, rfl, rfl⟩)
                  exact hstep.trans (ih hp₂C hx₂ fun t ht ↦ hsupp t (by simp [ht]))
              exact hlift p hu₁ hu₂ hp
            have himg_subD : γ '' C₁ ⊆ D :=
              hDcomp.subset_of_connected himg_conn himg_sub ⟨γ z, hγzD, z, hzC₁, rfl⟩
            obtain ⟨_, u, huC₁, huw⟩ := mem_openNeighborhood_iff.mp hwNC₁
            have hγuD : γ u ∈ D := himg_subD ⟨u, huC₁, rfl⟩
            have hne_uw : γ u ≠ w₀ := fun hEq ↦ hDcomp.subset hγuD (hEq ▸ hw₀X)
            have hadj' : G'.Adj (γ u) w₀ := contractGraph_adj_iff.mpr ⟨hne_uw, u, w, huw, rfl, hw⟩
            exact hw₀ND (mem_openNeighborhood_iff.mpr
              ⟨fun h ↦ hDcomp.subset h hw₀X, γ u, hγuD, hadj'⟩)
          obtain ⟨_, u₁, hu₁C₁, hu₁x⟩ := mem_openNeighborhood_iff.mp hxNC₁
          obtain ⟨_, u₂, hu₂C₁, hu₂w⟩ := mem_openNeighborhood_iff.mp hwNC₁
          obtain ⟨p, hp⟩ := reachable_induce_iff.mp
            (hC₁.connected.preconnected ⟨u₁, hu₁C₁⟩ ⟨u₂, hu₂C₁⟩)
          refine ⟨.cons (hH'min.le hu₁x.symm) ((p.map (Hom.ofLE hH'min.le)).concat
            (hH'min.le hu₂w)), fun z hz ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false, Walk.support_map, List.mem_map, Hom.ofLE_apply,
            exists_eq_right] at hz
          rcases hz with rfl | hmid | rfl
          · exact hxS'
          · exact fun hzS' ↦ Set.disjoint_left.mp hC₁_disj (hp z hmid) (hS'sub hzS')
          · exact hw_notS'
    obtain ⟨pa, hpa⟩ := hreach_w a ha (isVertexSep_iff.mp hS'min.1).1
    obtain ⟨pb, hpb⟩ := hreach_w b hb (isVertexSep_iff.mp hS'min.1).2.1
    obtain ⟨z, hz, hzS'⟩ := (isVertexSep_iff.mp hS'min.1).2.2 (pa.append pb.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hza | hzb
    · exact hpa z hza hzS'
    · exact hpb z hzb hzS'
  have hmax : Maximal H'.IsClique X' := by
    let _ : Fintype V := Fintype.ofFinite V
    have hex : ∃ Y : Set V, X' ⊆ Y ∧ Maximal H'.IsClique Y := by
      have aux : ∀ n : ℕ, ∀ Y : Set V, (Set.univ \ Y).ncard ≤ n → X' ⊆ Y → H'.IsClique Y →
          ∃ M : Set V, X' ⊆ M ∧ Maximal H'.IsClique M := by
        intro n
        induction n with
        | zero =>
          intro Y hn hsub hcl
          have hEq : Y = Set.univ := by
            have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hn)
            exact Set.Subset.antisymm (Set.subset_univ _) (Set.sdiff_eq_empty.mp h0)
          exact ⟨Y, hsub, hcl, fun Z _ _ ↦ hEq.symm ▸ Set.subset_univ Z⟩
        | succ n ih =>
          intro Y hn hsub hcl
          by_cases hm : Maximal H'.IsClique Y
          · exact ⟨Y, hsub, hm⟩
          · simp only [Maximal, hcl, true_and, not_forall] at hm
            obtain ⟨Z, hZcl, hYZ, hnotZY⟩ := hm
            have hssub : Set.univ \ Z ⊂ Set.univ \ Y := by
              refine ⟨fun x hx ↦ ⟨trivial, fun hxY ↦ hx.2 (hYZ hxY)⟩, fun hle ↦ hnotZY ?_⟩
              intro x hxZ
              by_contra hxY
              exact (hle ⟨trivial, hxY⟩).2 hxZ
            have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
            exact ih Z (by omega) (hsub.trans hYZ) hZcl
      exact aux (Set.univ \ X').ncard X' le_rfl subset_rfl hX'cl
    obtain ⟨Y, hXY, hYmax⟩ := hex
    have hYpmc : IsPMC G Y := isPMC_iff.mpr ⟨H', hH'min, hYmax⟩
    have hEq : X' = Y := hPMC'.antichain hYpmc hXY
    exact hEq.symm ▸ hYmax
  obtain ⟨j, hj⟩ := hJT'.exists_bag_eq_of_maximal_isClique hmax
  exact ⟨j, hj⟩

/-- Corollary (`main.tex:847-850`): if `X' = γ ⁻¹' bag i₀` is a PMC of `G` with `|X'| > k + 1`,
then no minimalization of `γ⁻¹(T)` can have width `≤ k`. -/
theorem IsMinimalizationOfTD.not_width_le_of_isPMC_preimage [Finite V] [Finite W]
    {G : SimpleGraph V} {γ : V → W} (hγ : IsContractor G γ)
    {T : SimpleGraph I} {bag : I → Set W}
    (hTD : AdmitsTD (contractGraph G γ) (pmcs (contractGraph G γ)) T bag)
    {i₀ : I} (hPMC' : IsPMC G (γ ⁻¹' bag i₀))
    {T' : SimpleGraph J} {bag' : J → Set V}
    (hmin : IsMinimalizationOfTD G (fun i ↦ γ ⁻¹' bag i) T' bag')
    {k : ℕ} (hgt : k + 1 < (γ ⁻¹' bag i₀).ncard) :
    ¬ G.IsTreeDecompositionOfWidthLe T' bag' k := by
  intro hW
  obtain ⟨j, hj⟩ := hmin.exists_bag_eq_of_isPMC_preimage hγ hTD hPMC'
  have hle := (hW.2 j).2
  rw [hj] at hle
  omega

/-- Converse (`main.tex:850-851`): if `X' = γ ⁻¹' bag i₀` is NOT a PMC of `G`, then no
minimalization of `γ⁻¹(T)` contains `X'` as a bag. -/
theorem IsMinimalizationOfTD.bag_ne_of_not_isPMC_preimage {G : SimpleGraph V} {γ : V → W}
    {bag : I → Set W} {i₀ : I} (hnot : ¬ IsPMC G (γ ⁻¹' bag i₀))
    {T' : SimpleGraph J} {bag' : J → Set V}
    (hmin : IsMinimalizationOfTD G (fun i ↦ γ ⁻¹' bag i) T' bag') (j : J) :
    bag' j ≠ γ ⁻¹' bag i₀ := fun hEq ↦
  hnot (hEq ▸ mem_pmcs_iff.mp
    (hmin.isMinimalTreeDecomposition.isTreeDecomposition_and_mem_pmcs.2 j))

/-- The modified bag weight function `ω` for `uncontractPMCs` (Equations (2)–(3), `eqn:1`–`eqn:2`,
`main.tex:855-859`): `2 |γ⁻¹(U)|` if `γ⁻¹(U)` is a PMC of `G`, and `2 |γ⁻¹(U)| - 1` otherwise. -/
noncomputable def uncontractWeight (G : SimpleGraph V) (γ : V → W) (U : Set W) : ℕ :=
  by
    classical
    exact if IsPMC G (γ ⁻¹' U) then 2 * (γ ⁻¹' U).ncard else 2 * (γ ⁻¹' U).ncard - 1

/-- Lower and upper bounds relating `uncontractWeight` to `2 * |γ⁻¹(U)|`. -/
theorem uncontractWeight_bounds (G : SimpleGraph V) (γ : V → W) (U : Set W) :
    2 * (γ ⁻¹' U).ncard - 1 ≤ uncontractWeight G γ U ∧
      uncontractWeight G γ U ≤ 2 * (γ ⁻¹' U).ncard := by
  classical
  unfold uncontractWeight
  split_ifs <;> omega

/-- Value of `uncontractWeight` when `γ⁻¹(U)` is a PMC of `G` (`eqn:1`, `main.tex:856`). -/
theorem uncontractWeight_of_isPMC {G : SimpleGraph V} {γ : V → W} {U : Set W}
    (h : IsPMC G (γ ⁻¹' U)) :
    uncontractWeight G γ U = 2 * (γ ⁻¹' U).ncard := by
  classical
  simp [uncontractWeight, h]

/-- Value of `uncontractWeight` when `γ⁻¹(U)` is not a PMC of `G` (`eqn:2`, `main.tex:858`). -/
theorem uncontractWeight_of_not_isPMC {G : SimpleGraph V} {γ : V → W} {U : Set W}
    (h : ¬ IsPMC G (γ ⁻¹' U)) :
    uncontractWeight G γ U = 2 * (γ ⁻¹' U).ncard - 1 := by
  classical
  simp [uncontractWeight, h]

/-- **Algorithm 3 (`alg:uncontract`, `main.tex:863-880`)**: given `G`, contractor `γ : V → W`, and
`P ⊆ Π(G / γ)`, pick an `uncontractWeight`-optimal tree-decomposition `T ∈ T_P(G / γ)`,
minimalize `γ⁻¹(T)`, and return the set of bags of the minimalization (or `∅` if `T_P(G / γ)` is
empty). -/
noncomputable def uncontractPMCs [Finite V] (G : SimpleGraph V) (γ : V → W)
    (P : Set (Set W)) : Set (Set V) :=
  by
    classical
    let ω := uncontractWeight G γ
    exact if h : IsContractor G γ ∧ pmcWeightedTreewidth (contractGraph G γ) P ω < ⊤ then
      let hex := exists_admitsTD_of_pmcWeightedTreewidth_lt_top h.2
      let m := Classical.choose hex
      let T := Classical.choose (Classical.choose_spec hex)
      let bag := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      let hUnc := h.1.isTreeDecomposition_uncontract hspec.1.isTreeDecomposition
      let k := Finset.univ.sup fun i : Fin m ↦ (γ ⁻¹' bag i).ncard - 1
      let hW : G.IsTreeDecompositionOfWidthLe T (fun i ↦ γ ⁻¹' bag i) k :=
        ⟨hUnc, fun i ↦ ⟨Set.toFinite _, by
          dsimp only
          have hle : (γ ⁻¹' bag i).ncard - 1 ≤ k :=
            Finset.le_sup (f := fun j : Fin m ↦ (γ ⁻¹' bag j).ncard - 1) (Finset.mem_univ i)
          omega⟩⟩
      let hmin := exists_isMinimalizationOfTD hW
      let bag' := Classical.choose (Classical.choose_spec (Classical.choose_spec hmin))
      Set.range bag'
    else ∅

/-- Every set returned by `uncontractPMCs` is a PMC of `G` (`alg:uncontract`, `main.tex:869`). -/
theorem uncontractPMCs_subset_pmcs [Finite V] (G : SimpleGraph V) (γ : V → W)
    (P : Set (Set W)) : uncontractPMCs G γ P ⊆ pmcs G := by
  classical
  unfold uncontractPMCs
  dsimp only
  split_ifs with h
  · rintro _ ⟨j, rfl⟩
    set hex := exists_admitsTD_of_pmcWeightedTreewidth_lt_top h.2
    set m := Classical.choose hex
    set T := Classical.choose (Classical.choose_spec hex)
    set bag := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    set hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    set hUnc := h.1.isTreeDecomposition_uncontract hspec.1.isTreeDecomposition
    set k := Finset.univ.sup fun i : Fin m ↦ (γ ⁻¹' bag i).ncard - 1
    set hW : G.IsTreeDecompositionOfWidthLe T (fun i ↦ γ ⁻¹' bag i) k :=
      ⟨hUnc, fun i ↦ ⟨Set.toFinite _, by
        dsimp only
        have hle : (γ ⁻¹' bag i).ncard - 1 ≤ k :=
          Finset.le_sup (f := fun j : Fin m ↦ (γ ⁻¹' bag j).ncard - 1) (Finset.mem_univ i)
        omega⟩⟩
    set hmin := exists_isMinimalizationOfTD hW
    set hmspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmin))
    exact hmspec.1.isMinimalTreeDecomposition.isTreeDecomposition_and_mem_pmcs.2 j
  · exact Set.empty_subset _

/-- Quantitative width bound for `uncontractPMCs`: if `T_P(G / γ)` admits a tree-decomposition
whose preimage has every bag of size `≤ k + 1`, then `tw_{uncontractPMCs G γ P}(G) ≤ k`. -/
theorem pmcTreewidth_uncontractPMCs_le [Finite V] {G : SimpleGraph V} {γ : V → W}
    (hγ : IsContractor G γ) {P : Set (Set W)} {k : ℕ}
    (hexTD : ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set W),
      AdmitsTD (contractGraph G γ) P T bag ∧ ∀ i : Fin m, (γ ⁻¹' bag i).ncard ≤ k + 1) :
    pmcTreewidth G (uncontractPMCs G γ P) ≤ (k : ℕ∞) := by
  classical
  obtain ⟨m₀, T₀, bag₀, hA₀, hcard₀⟩ := hexTD
  let ω := uncontractWeight G γ
  have hω_le : pmcWeightedTreewidth (contractGraph G γ) P ω ≤ ((2 * (k + 1) : ℕ) : ℕ∞) := by
    refine (pmcWeightedTreewidth_le_of_admitsTD hA₀).trans ?_
    rw [weightedWidth_le_iff]
    intro i
    have h1 := (uncontractWeight_bounds G γ (bag₀ i)).2
    have h2 := hcard₀ i
    exact_mod_cast (show ω (bag₀ i) ≤ 2 * (k + 1) by dsimp only [ω]; omega)
  have hlt : pmcWeightedTreewidth (contractGraph G γ) P ω < ⊤ :=
    lt_of_le_of_lt hω_le (ENat.natCast_lt_top _)
  have hcond : IsContractor G γ ∧ pmcWeightedTreewidth (contractGraph G γ) P ω < ⊤ := ⟨hγ, hlt⟩
  set hex := exists_admitsTD_of_pmcWeightedTreewidth_lt_top hcond.2
  set m := Classical.choose hex
  set T := Classical.choose (Classical.choose_spec hex)
  set bag := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  set hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  set hUnc := hcond.1.isTreeDecomposition_uncontract hspec.1.isTreeDecomposition
  set k₀ := Finset.univ.sup fun i : Fin m ↦ (γ ⁻¹' bag i).ncard - 1
  set hW : G.IsTreeDecompositionOfWidthLe T (fun i ↦ γ ⁻¹' bag i) k₀ :=
    ⟨hUnc, fun i ↦ ⟨Set.toFinite _, by
      dsimp only
      have hle : (γ ⁻¹' bag i).ncard - 1 ≤ k₀ :=
        Finset.le_sup (f := fun j : Fin m ↦ (γ ⁻¹' bag j).ncard - 1) (Finset.mem_univ i)
      omega⟩⟩
  set hmin := exists_isMinimalizationOfTD hW
  set m' := Classical.choose hmin
  set T' := Classical.choose (Classical.choose_spec hmin)
  set bag' := Classical.choose (Classical.choose_spec (Classical.choose_spec hmin))
  set hmspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmin))
  have hEqRange : uncontractPMCs G γ P = Set.range bag' := by
    unfold uncontractPMCs; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hA' : AdmitsTD G (uncontractPMCs G γ P) T' bag' :=
    admitsTD_iff.mpr ⟨hmspec.2.1, fun j ↦ by rw [hEqRange]; exact Set.mem_range_self j⟩
  have hk₀_le : k₀ ≤ k := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hwi : (ω (bag i) : ℕ∞) ≤ ((2 * (k + 1) : ℕ) : ℕ∞) := by
      calc (ω (bag i) : ℕ∞) ≤ weightedWidth ω bag := le_weightedWidth bag i
        _ = pmcWeightedTreewidth (contractGraph G γ) P ω := hspec.2
        _ ≤ ((2 * (k + 1) : ℕ) : ℕ∞) := hω_le
    have hwi' : ω (bag i) ≤ 2 * (k + 1) := by exact_mod_cast hwi
    have hlb := (uncontractWeight_bounds G γ (bag i)).1
    dsimp only [ω] at hwi'
    omega
  refine (pmcTreewidth_le_of_admitsTD hA').trans ?_
  rw [weightedWidth_le_iff]
  intro j
  have hj : (bag' j).ncard ≤ k₀ + 1 := (hmspec.2.2 j).2
  exact_mod_cast (show (bag' j).ncard - 1 ≤ k by omega)

/-- For a single edge `e ∈ G.edgeSet`, uncontracting `P` via `uncontractPMCs` increases
`pmcTreewidth` by at most `1`:
`tw_{uncontractPMCs G (contractProj e) P}(G) ≤ tw_P(G / e) + 1` (`main.tex:218-222`,
`main.tex:558-561`). -/
theorem pmcTreewidth_uncontractPMCs_contractEdge_le [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (P : Set (Set (Quotient (edgeSetoid e)))) :
    pmcTreewidth G (uncontractPMCs G (contractProj e) P) ≤
      pmcTreewidth (G.contractEdge e) P + 1 := by
  by_cases htop : pmcTreewidth (G.contractEdge e) P = ⊤
  · rw [htop]; simp
  · obtain ⟨hγ, hEq⟩ := IsContractor.of_mem_edgeSet he
    have hlt : pmcTreewidth (G.contractEdge e) P < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨m, T, bag, hA, hW⟩ := exists_admitsTD_of_pmcTreewidth_lt_top hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk]
    refine pmcTreewidth_uncontractPMCs_le hγ (k := k + 1) ⟨m, T, bag, hEq.symm ▸ hA, fun i ↦ ?_⟩
    have hi : ((bag i).ncard - 1 : ℕ) ≤ k := by
      have hle : (((bag i).ncard - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
        rw [hk, ← hW]; exact le_weightedWidth (ω := fun U ↦ U.ncard - 1) bag i
      exact_mod_cast hle
    have hpre := ncard_preimage_contractProj_le (e := e) (bag i)
    omega

end Uncontract

/-! ### 2. Contracting Tree-Decompositions and PMCs (Section 7, `main.tex:882-894`) -/

section Contract

variable {V W I : Type*}

/-- Contracting a tree-decomposition `(T, bag)` of `G` by a contractor `γ : V → W` via
`i ↦ γ '' bag i` yields a valid tree-decomposition `γ(T)` of `G / γ` (Section 7,
`main.tex:886-887`). -/
theorem IsContractor.isTreeDecomposition_contract {G : SimpleGraph V} {γ : V → W}
    (hγ : IsContractor G γ) {T : SimpleGraph I} {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) :
    (contractGraph G γ).IsTreeDecomposition T (fun i ↦ γ '' bag i) := by
  refine ⟨hTD.isTree, ?_, ?_, ?_⟩
  · ext w
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := hγ.surjective w
    have hv : v ∈ ⋃ i, bag i := by rw [hTD.iUnion_eq_univ]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact ⟨i, v, hi, rfl⟩
  · intro w₁ w₂ h
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := contractGraph_adj_iff.mp h
    obtain ⟨i, hu, hv⟩ := hTD.exists_bag_of_adj huv
    exact ⟨i, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  · intro w
    have hEq : {i : I | w ∈ γ '' bag i} = bagFiber bag (γ ⁻¹' {w}) := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_image, mem_bagFiber_iff, Set.Nonempty,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    rw [hEq]
    exact (hTD.connected_bagFiber (hγ.connected_preimage w)).preconnected

/-- The modified bag weight function `ω` for `contractPMCs` (Section 7, `main.tex:889-892`):
`2 |γ(U)|` if `γ(U)` is a PMC of `G / γ`, and `2 |γ(U)| - 1` otherwise. -/
noncomputable def contractWeight (G : SimpleGraph V) (γ : V → W) (U : Set V) : ℕ :=
  by
    classical
    exact if IsPMC (contractGraph G γ) (γ '' U) then 2 * (γ '' U).ncard
      else 2 * (γ '' U).ncard - 1

/-- Lower and upper bounds relating `contractWeight` to `2 * |γ(U)|`. -/
theorem contractWeight_bounds (G : SimpleGraph V) (γ : V → W) (U : Set V) :
    2 * (γ '' U).ncard - 1 ≤ contractWeight G γ U ∧
      contractWeight G γ U ≤ 2 * (γ '' U).ncard := by
  classical
  unfold contractWeight
  split_ifs <;> omega

/-- **Procedure `contractPMCs`** (Section 7, `main.tex:882-894`): given finite `G`, contractor
`γ : V → W`, and `P ⊆ Π(G)`, pick a `contractWeight`-optimal tree-decomposition `T ∈ T_P(G)`,
minimalize `γ(T)` in `G / γ`, and return the set of bags of the minimalization (or `∅` if `T_P(G)`
is empty). -/
noncomputable def contractPMCs [Finite W] (G : SimpleGraph V) (γ : V → W)
    (P : Set (Set V)) : Set (Set W) :=
  by
    classical
    let ω := contractWeight G γ
    exact if h : IsContractor G γ ∧ pmcWeightedTreewidth G P ω < ⊤ then
      let hex := exists_admitsTD_of_pmcWeightedTreewidth_lt_top h.2
      let m := Classical.choose hex
      let T := Classical.choose (Classical.choose_spec hex)
      let bag := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      let hCon := h.1.isTreeDecomposition_contract hspec.1.isTreeDecomposition
      let k := Finset.univ.sup fun i : Fin m ↦ (γ '' bag i).ncard - 1
      let hW : (contractGraph G γ).IsTreeDecompositionOfWidthLe T (fun i ↦ γ '' bag i) k :=
        ⟨hCon, fun i ↦ ⟨Set.toFinite _, by
          dsimp only
          have hle : (γ '' bag i).ncard - 1 ≤ k :=
            Finset.le_sup (f := fun j : Fin m ↦ (γ '' bag j).ncard - 1) (Finset.mem_univ i)
          omega⟩⟩
      let hmin := exists_isMinimalizationOfTD hW
      let bag' := Classical.choose (Classical.choose_spec (Classical.choose_spec hmin))
      Set.range bag'
    else ∅

/-- Every set returned by `contractPMCs` is a PMC of `G / γ` (Section 7, `main.tex:893-894`). -/
theorem contractPMCs_subset_pmcs [Finite W] (G : SimpleGraph V) (γ : V → W)
    (P : Set (Set V)) : contractPMCs G γ P ⊆ pmcs (contractGraph G γ) := by
  classical
  unfold contractPMCs
  dsimp only
  split_ifs with h
  · rintro _ ⟨j, rfl⟩
    set hex := exists_admitsTD_of_pmcWeightedTreewidth_lt_top h.2
    set m := Classical.choose hex
    set T := Classical.choose (Classical.choose_spec hex)
    set bag := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    set hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    set hCon := h.1.isTreeDecomposition_contract hspec.1.isTreeDecomposition
    set k := Finset.univ.sup fun i : Fin m ↦ (γ '' bag i).ncard - 1
    set hW : (contractGraph G γ).IsTreeDecompositionOfWidthLe T (fun i ↦ γ '' bag i) k :=
      ⟨hCon, fun i ↦ ⟨Set.toFinite _, by
        dsimp only
        have hle : (γ '' bag i).ncard - 1 ≤ k :=
          Finset.le_sup (f := fun j : Fin m ↦ (γ '' bag j).ncard - 1) (Finset.mem_univ i)
        omega⟩⟩
    set hmin := exists_isMinimalizationOfTD hW
    set hmspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmin))
    exact hmspec.1.isMinimalTreeDecomposition.isTreeDecomposition_and_mem_pmcs.2 j
  · exact Set.empty_subset _

/-- Contracting `P` via `contractPMCs` never increases `pmcTreewidth`:
`tw_{contractPMCs G γ P}(G / γ) ≤ tw_P(G)` (Section 7, `main.tex:885-894`). -/
theorem pmcTreewidth_contractPMCs_le [Finite V] [Finite W] {G : SimpleGraph V} {γ : V → W}
    (hγ : IsContractor G γ) (P : Set (Set V)) :
    pmcTreewidth (contractGraph G γ) (contractPMCs G γ P) ≤ pmcTreewidth G P := by
  classical
  by_cases htop : pmcTreewidth G P = ⊤
  · rw [htop]; exact le_top
  · have hlt_tw : pmcTreewidth G P < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨m₀, T₀, bag₀, hA₀, hW₀⟩ := exists_admitsTD_of_pmcTreewidth_lt_top hlt_tw
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk]
    let ω := contractWeight G γ
    have hω_le : pmcWeightedTreewidth G P ω ≤ ((2 * (k + 1) : ℕ) : ℕ∞) := by
      refine (pmcWeightedTreewidth_le_of_admitsTD hA₀).trans ?_
      rw [weightedWidth_le_iff]
      intro i
      have hi : ((bag₀ i).ncard - 1 : ℕ) ≤ k := by
        have hle : (((bag₀ i).ncard - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
          rw [hk, ← hW₀]; exact le_weightedWidth (ω := fun U ↦ U.ncard - 1) bag₀ i
        exact_mod_cast hle
      have himg : (γ '' bag₀ i).ncard ≤ (bag₀ i).ncard := Set.ncard_image_le (Set.toFinite _)
      have h1 := (contractWeight_bounds G γ (bag₀ i)).2
      exact_mod_cast (show ω (bag₀ i) ≤ 2 * (k + 1) by dsimp only [ω]; omega)
    have hlt : pmcWeightedTreewidth G P ω < ⊤ := lt_of_le_of_lt hω_le (ENat.natCast_lt_top _)
    have hcond : IsContractor G γ ∧ pmcWeightedTreewidth G P ω < ⊤ := ⟨hγ, hlt⟩
    set hex := exists_admitsTD_of_pmcWeightedTreewidth_lt_top hcond.2
    set m := Classical.choose hex
    set T := Classical.choose (Classical.choose_spec hex)
    set bag := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    set hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    set hCon := hcond.1.isTreeDecomposition_contract hspec.1.isTreeDecomposition
    set k₀ := Finset.univ.sup fun i : Fin m ↦ (γ '' bag i).ncard - 1
    set hW : (contractGraph G γ).IsTreeDecompositionOfWidthLe T (fun i ↦ γ '' bag i) k₀ :=
      ⟨hCon, fun i ↦ ⟨Set.toFinite _, by
        dsimp only
        have hle : (γ '' bag i).ncard - 1 ≤ k₀ :=
          Finset.le_sup (f := fun j : Fin m ↦ (γ '' bag j).ncard - 1) (Finset.mem_univ i)
        omega⟩⟩
    set hmin := exists_isMinimalizationOfTD hW
    set m' := Classical.choose hmin
    set T' := Classical.choose (Classical.choose_spec hmin)
    set bag' := Classical.choose (Classical.choose_spec (Classical.choose_spec hmin))
    set hmspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmin))
    have hEqRange : contractPMCs G γ P = Set.range bag' := by
      unfold contractPMCs; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hA' : AdmitsTD (contractGraph G γ) (contractPMCs G γ P) T' bag' :=
      admitsTD_iff.mpr ⟨hmspec.2.1, fun j ↦ by rw [hEqRange]; exact Set.mem_range_self j⟩
    have hk₀_le : k₀ ≤ k := by
      refine Finset.sup_le fun i _ ↦ ?_
      have hwi : (ω (bag i) : ℕ∞) ≤ ((2 * (k + 1) : ℕ) : ℕ∞) := by
        calc (ω (bag i) : ℕ∞) ≤ weightedWidth ω bag := le_weightedWidth bag i
          _ = pmcWeightedTreewidth G P ω := hspec.2
          _ ≤ ((2 * (k + 1) : ℕ) : ℕ∞) := hω_le
      have hwi' : ω (bag i) ≤ 2 * (k + 1) := by exact_mod_cast hwi
      have hlb := (contractWeight_bounds G γ (bag i)).1
      dsimp only [ω] at hwi'
      omega
    refine (pmcTreewidth_le_of_admitsTD hA').trans ?_
    rw [weightedWidth_le_iff]
    intro j
    have hj : (bag' j).ncard ≤ k₀ + 1 := (hmspec.2.2 j).2
    exact_mod_cast (show (bag' j).ncard - 1 ≤ k by omega)

end Contract

end Papers.arxiv_2307_01318
