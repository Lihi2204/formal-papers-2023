module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.Defs
public import TauCeti.Combinatorics.Network.Subnetwork

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Induced Subnetwork Deletion Equivalence and Non-Vacuity Witness

Establishes exact agreement between capacity-zeroing vertex deletion (`deleteVertsCap`) and induced
subnetwork deletion (`TauCeti.Network.Subnetwork.deleteVerts`), and constructs a concrete 5-vertex
strongly connected, loop-free, unit-capacity directed network on which deleting an alternate relay
vertex strictly increases the all-pairs vitality of the key vertex (`0 < vitalityEffect`).

## Main declarations

- **Subnetwork deletion equivalence**: `deletedSubnetwork`, `maxFlowVal_subnetwork_deleteVerts`,
  `flowCapacity_subnetwork_deleteVerts`, `allPairsVitality_subnetwork_deleteVerts`.
- **Non-vacuity witness**: `RelayFiveHom`, `relayFiveCap`, `relayFiveHom_loopless`,
  `relayFiveHom_isStronglyConnected`, `allPairsVitality_relayFiveCap`,
  `allPairsVitality_deleteVertsCap_relayFiveCap`,
  `exists_stronglyConnected_positive_vitalityEffect`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Section 3.1,
  lines 245–260):
  - `deletedSubnetwork`, `allPairsVitality_subnetwork_deleteVerts`
    (induced subgraph $G \setminus S$).
  - `exists_stronglyConnected_positive_vitalityEffect` (strictly positive vitality effect via
    rerouting flow through key vertex $k$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

universe u v w

/-! ### 1. Induced Subnetwork Deletion Agreement -/

section SubnetworkAgreement

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Vertex-deleted subnetwork `(Network.ofCapacity Q cap _).fullSubnetwork.deleteVerts S`
associated with nonnegative capacities `cap` and deleted vertex set `S`. -/
abbrev deletedSubnetwork [Zero K] [LE K] {cap : Assignment Q K} (hcap : 0 ≤ cap) (S : Set V) :
    (Network.ofCapacity Q cap fun e ↦ hcap _ _ e).Subnetwork :=
  (Network.ofCapacity Q cap fun e ↦ hcap _ _ e).fullSubnetwork.deleteVerts S

private lemma notMem_of_mem_deletedSubnetwork [Zero K] [LE K] {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {S : Set V}
    (x : ↥(deletedSubnetwork hcap S).vertexSet) : x.1 ∉ S := by
  have hx := x.2
  simp only [deletedSubnetwork, Network.Subnetwork.vertexSet_deleteVerts,
    Network.Subnetwork.vertexSet_full, Set.mem_sdiff, Set.mem_univ, true_and] at hx
  exact hx

variable [Fintype V] [∀ v w, Fintype (Q v w)] [AddCommGroup K] [LinearOrder K]
  [IsOrderedAddMonoid K]

/-- **Subnetwork Deletion Agreement**: for any nonnegative-capacity network `cap`, vertex subset
`S : Set V`, and surviving vertices `s ∉ S`, `t ∉ S`, the maximum `s`–`t` flow value in the
induced deleted subnetwork `(deletedSubnetwork hcap S).toNetwork` equals
`maxFlowVal (deleteVertsCap cap S) s t`. -/
theorem maxFlowVal_subnetwork_deleteVerts {cap : Assignment Q K} (hcap : 0 ≤ cap) (S : Set V)
    [Fintype ↥(deletedSubnetwork hcap S).vertexSet]
    [∀ v w, Fintype ((deletedSubnetwork hcap S).Hom v w)]
    {s t : V} (hs : s ∉ S) (ht : t ∉ S) :
    maxFlowVal (Q := (deletedSubnetwork hcap S).Hom) (deletedSubnetwork hcap S).toNetwork.upper
        ⟨s, by simp [deletedSubnetwork, hs]⟩ ⟨t, by simp [deletedSubnetwork, ht]⟩ =
      maxFlowVal (deleteVertsCap cap S) s t := by
  classical
  let Sub := deletedSubnetwork hcap S
  let subCap : Assignment Sub.Hom K := Sub.toNetwork.upper
  have hSubCap : 0 ≤ subCap := fun x y e ↦ hcap x.1 y.1 e.1
  have hDelCap : 0 ≤ deleteVertsCap cap S := deleteVertsCap_nonneg hcap S
  let s' : ↥Sub.vertexSet := ⟨s, by simp [Sub, deletedSubnetwork, hs]⟩
  let t' : ↥Sub.vertexSet := ⟨t, by simp [Sub, deletedSubnetwork, ht]⟩
  change maxFlowVal subCap s' t' = maxFlowVal (deleteVertsCap cap S) s t
  rcases eq_or_ne s t with rfl | hst
  · have hst' : s' = t' := rfl
    rw [hst', maxFlowVal_self, maxFlowVal_self]
  · have hst' : s' ≠ t' := fun h ↦ hst (congrArg Subtype.val h)
    have cutLift (U : Finset ↥Sub.vertexSet) :
        arrowSum subCap U Uᶜ =
          arrowSum (deleteVertsCap cap S) (U.map Sub.vertexEmbedding)
            (U.map Sub.vertexEmbedding)ᶜ := by
      rw [arrowSum_def, arrowSum_def, sum_map]
      refine sum_congr rfl fun x _ ↦ ?_
      have hxNotS : x.1 ∉ S := notMem_of_mem_deletedSubnetwork hcap x
      have hSubEq : (Uᶜ : Finset ↥Sub.vertexSet).map Sub.vertexEmbedding =
          ((U.map Sub.vertexEmbedding)ᶜ : Finset V).filter (· ∉ S) := by
        ext w
        simp only [mem_map, mem_compl, mem_filter, Network.Subnetwork.vertexEmbedding_apply]
        constructor
        · rintro ⟨y, hyU, rfl⟩
          exact ⟨fun ⟨z, hzU, hzEq⟩ ↦ hyU (Subtype.ext hzEq ▸ hzU),
            notMem_of_mem_deletedSubnetwork hcap y⟩
        · rintro ⟨hwU, hwS⟩
          refine ⟨⟨w, by simp [Sub, deletedSubnetwork, hwS]⟩, fun hwMem ↦ ?_, rfl⟩
          exact hwU ⟨⟨w, by simp [Sub, deletedSubnetwork, hwS]⟩, hwMem, rfl⟩
      symm
      rw [← sum_filter_add_sum_filter_not ((U.map Sub.vertexEmbedding)ᶜ) (· ∉ S),
        add_eq_left.mpr (sum_eq_zero fun w hw ↦ sum_eq_zero fun e _ ↦ by
          simp only [mem_filter, not_not] at hw
          exact deleteVertsCap_apply_of_mem_right cap hw.2 e),
        ← hSubEq, sum_map]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [Network.Subnetwork.vertexEmbedding_apply Sub x,
        Network.Subnetwork.vertexEmbedding_apply Sub y]
      have hyNotS : y.1 ∉ S := notMem_of_mem_deletedSubnetwork hcap y
      let hEquiv : Sub.Hom x y ≃ Q x.1 y.1 :=
        { toFun := Subtype.val
          invFun := fun e ↦ ⟨e, by simp [Sub, deletedSubnetwork, hxNotS, hyNotS]⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.sum_equiv hEquiv.symm (fun e ↦ deleteVertsCap cap S e) (fun e ↦ subCap e)
        fun e ↦ by simp [hEquiv, subCap, deleteVertsCap_apply_of_notMem cap hxNotS hyNotS]
    refine le_antisymm ?_ ?_
    · obtain ⟨W, hsW, htW, hW⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hDelCap
      let U : Finset ↥Sub.vertexSet := univ.filter fun x ↦ x.1 ∈ W
      have hsU : s' ∈ U := by simp [U, s', hsW]
      have htU : t' ∉ U := by simp [U, t', htW]
      calc
        maxFlowVal subCap s' t'
            ≤ arrowSum subCap U Uᶜ := maxFlowVal_le_arrowSum hSubCap hsU htU
        _ = arrowSum (deleteVertsCap cap S) (U.map Sub.vertexEmbedding)
              (U.map Sub.vertexEmbedding)ᶜ := cutLift U
        _ ≤ arrowSum (deleteVertsCap cap S) W Wᶜ := by
          rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
          refine sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ sum_le_sum fun e _ ↦ ?_
          split_ifs with hMem hMemW
          · exact le_rfl
          · rcases mem_map.mp hMem.1 with ⟨x, hxU, rfl⟩
            have hxW : x.1 ∈ W := (mem_filter.mp hxU).2
            by_cases hwS : w ∈ S
            · simp [deleteVertsCap_apply_of_mem_right cap hwS e]
            · exfalso
              apply hMemW
              refine ⟨by simpa using hxW, mem_compl.mpr fun hwW ↦ mem_compl.mp hMem.2 ?_⟩
              exact mem_map.mpr ⟨⟨w, by simp [Sub, deletedSubnetwork, hwS]⟩,
                by simp [U, hwW], Network.Subnetwork.vertexEmbedding_apply Sub _⟩
          · exact hDelCap u w e
          · exact le_rfl
        _ = maxFlowVal (deleteVertsCap cap S) s t := hW.symm
    · obtain ⟨U, hsU, htU, hU⟩ := exists_cut_arrowSum_eq_maxFlowVal hst' hSubCap
      have hsMap : s ∈ U.map Sub.vertexEmbedding :=
        mem_map.mpr ⟨s', hsU, Network.Subnetwork.vertexEmbedding_apply Sub s'⟩
      have htMap : t ∉ U.map Sub.vertexEmbedding := by
        rintro htMem
        rcases mem_map.mp htMem with ⟨x, hxU, hxEq⟩
        rw [Network.Subnetwork.vertexEmbedding_apply] at hxEq
        exact htU ((Subtype.ext hxEq : x = t') ▸ hxU)
      calc
        maxFlowVal (deleteVertsCap cap S) s t
            ≤ arrowSum (deleteVertsCap cap S) (U.map Sub.vertexEmbedding)
                (U.map Sub.vertexEmbedding)ᶜ :=
              maxFlowVal_le_arrowSum hDelCap hsMap htMap
        _ = arrowSum subCap U Uᶜ := (cutLift U).symm
        _ = maxFlowVal subCap s' t' := hU.symm

/-- **Subnetwork Flow-Capacity Agreement**: for `k ∉ S`, `flowCapacity` on the deleted subnetwork
`(deletedSubnetwork hcap S).toNetwork` coincides with `flowCapacity (deleteVertsCap cap S) k`. -/
theorem flowCapacity_subnetwork_deleteVerts {cap : Assignment Q K} (hcap : 0 ≤ cap) {S : Set V}
    [Fintype ↥(deletedSubnetwork hcap S).vertexSet]
    [∀ v w, Fintype ((deletedSubnetwork hcap S).Hom v w)]
    {k : V} (hk : k ∉ S) :
    flowCapacity (Q := (deletedSubnetwork hcap S).Hom) (deletedSubnetwork hcap S).toNetwork.upper
        ⟨k, by simp [deletedSubnetwork, hk]⟩ =
      flowCapacity (deleteVertsCap cap S) k := by
  classical
  let Sub := deletedSubnetwork hcap S
  let subCap : Assignment Sub.Hom K := Sub.toNetwork.upper
  let k' : ↥Sub.vertexSet := ⟨k, by simp [Sub, deletedSubnetwork, hk]⟩
  change flowCapacity subCap k' = flowCapacity (deleteVertsCap cap S) k
  rw [flowCapacity_eq_sum_erase, flowCapacity_eq_sum_erase]
  let emb : ↥Sub.vertexSet ↪ V := Sub.vertexEmbedding
  have hMapSub : (univ.erase k').map emb ⊆ univ.erase k := by
    intro u hu
    rcases mem_map.mp hu with ⟨x, hx, rfl⟩
    simp only [emb, Network.Subnetwork.vertexEmbedding_apply]
    exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hx).1 (Subtype.ext h), mem_univ _⟩
  rw [← sum_subset hMapSub]
  · rw [sum_map]
    refine sum_congr rfl fun x _ ↦ ?_
    have hxNotS : x.1 ∉ S := notMem_of_mem_deletedSubnetwork hcap x
    rw [← sum_subset hMapSub]
    · rw [sum_map]
      refine sum_congr rfl fun y _ ↦ ?_
      have hyNotS : y.1 ∉ S := notMem_of_mem_deletedSubnetwork hcap y
      simpa [emb, subCap] using maxFlowVal_subnetwork_deleteVerts hcap S hxNotS hyNotS
    · intro w hwK hwNot
      have hwInS : w ∈ S := by
        by_contra hwS
        apply hwNot
        refine mem_map.mpr ⟨⟨w, by simp [Sub, deletedSubnetwork, hwS]⟩, ?_,
          Network.Subnetwork.vertexEmbedding_apply Sub _⟩
        exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hwK).1 (congrArg Subtype.val h), mem_univ _⟩
      simpa [emb] using maxFlowVal_deleteVertsCap_of_mem_right hcap x.1 hwInS
  · intro u huK huNot
    have huInS : u ∈ S := by
      by_contra huS
      apply huNot
      refine mem_map.mpr ⟨⟨u, by simp [Sub, deletedSubnetwork, huS]⟩, ?_,
        Network.Subnetwork.vertexEmbedding_apply Sub _⟩
      exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp huK).1 (congrArg Subtype.val h), mem_univ _⟩
    exact sum_eq_zero fun w _ ↦ maxFlowVal_deleteVertsCap_of_mem_left hcap huInS w

/-- **Subnetwork Vitality Agreement**: for `k ∉ S`, `allPairsVitality` on the deleted subnetwork
`(deletedSubnetwork hcap S).toNetwork` coincides with
`allPairsVitality (deleteVertsCap cap S) k`. -/
theorem allPairsVitality_subnetwork_deleteVerts {cap : Assignment Q K} (hcap : 0 ≤ cap) {S : Set V}
    [Fintype ↥(deletedSubnetwork hcap S).vertexSet]
    [∀ v w, Fintype ((deletedSubnetwork hcap S).Hom v w)]
    {k : V} (hk : k ∉ S) :
    allPairsVitality (Q := (deletedSubnetwork hcap S).Hom)
        (deletedSubnetwork hcap S).toNetwork.upper
        ⟨k, by simp [deletedSubnetwork, hk]⟩ =
      allPairsVitality (deleteVertsCap cap S) k := by
  classical
  let Sub := deletedSubnetwork hcap S
  let subCap : Assignment Sub.Hom K := Sub.toNetwork.upper
  let k' : ↥Sub.vertexSet := ⟨k, by simp [Sub, deletedSubnetwork, hk]⟩
  change allPairsVitality subCap k' = allPairsVitality (deleteVertsCap cap S) k
  rw [allPairsVitality_eq_sum_erase, allPairsVitality_eq_sum_erase]
  let emb : ↥Sub.vertexSet ↪ V := Sub.vertexEmbedding
  have hMapSub : (univ.erase k').map emb ⊆ univ.erase k := by
    intro u hu
    rcases mem_map.mp hu with ⟨x, hx, rfl⟩
    simp only [emb, Network.Subnetwork.vertexEmbedding_apply]
    exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hx).1 (Subtype.ext h), mem_univ _⟩
  rw [← sum_subset hMapSub]
  · rw [sum_map]
    refine sum_congr rfl fun x hx ↦ ?_
    have hxNotS : x.1 ∉ S := notMem_of_mem_deletedSubnetwork hcap x
    have hxNeK : x.1 ≠ k := fun h ↦ (mem_erase.mp hx).1 (Subtype.ext h)
    rw [← sum_subset hMapSub]
    · rw [sum_map]
      refine sum_congr rfl fun y hy ↦ ?_
      have hyNotS : y.1 ∉ S := notMem_of_mem_deletedSubnetwork hcap y
      have hyNeK : y.1 ≠ k := fun h ↦ (mem_erase.mp hy).1 (Subtype.ext h)
      simp only [emb, Network.Subnetwork.vertexEmbedding_apply]
      rw [pairVitality_def, pairVitality_def]
      have h1 : maxFlowVal subCap x y = maxFlowVal (deleteVertsCap cap S) x.1 y.1 :=
        maxFlowVal_subnetwork_deleteVerts hcap S hxNotS hyNotS
      have h2 : maxFlowVal (deleteVertsCap subCap {k'}) x y =
          maxFlowVal (deleteVertsCap (deleteVertsCap cap S) {k}) x.1 y.1 := by
        rw [deleteVertsCap_deleteVertsCap]
        have hxNotSK : x.1 ∉ S ∪ {k} := by simp [hxNotS, hxNeK]
        have hyNotSK : y.1 ∉ S ∪ {k} := by simp [hyNotS, hyNeK]
        have hSubSK := maxFlowVal_subnetwork_deleteVerts hcap (S ∪ {k}) hxNotSK hyNotSK
        let SubSK := deletedSubnetwork hcap (S ∪ {k})
        let subSKCap : Assignment SubSK.Hom K := SubSK.toNetwork.upper
        have hSubSub : maxFlowVal (deleteVertsCap subCap {k'}) x y =
            maxFlowVal subSKCap ⟨x.1, by simp [SubSK, deletedSubnetwork, hxNotS, hxNeK]⟩
              ⟨y.1, by simp [SubSK, deletedSubnetwork, hyNotS, hyNeK]⟩ := by
          have hSubCap : 0 ≤ subCap := fun a b e ↦ hcap a.1 b.1 e.1
          have hxK' : x ≠ k' := (mem_erase.mp hx).1
          have hyK' : y ≠ k' := (mem_erase.mp hy).1
          have hStep := maxFlowVal_subnetwork_deleteVerts hSubCap ({k'} : Set ↥Sub.vertexSet)
            (by simpa using hxK') (by simpa using hyK')
          rcases eq_or_ne x.1 y.1 with hxy | hxy
          · obtain rfl : x = y := Subtype.ext hxy
            simp
          · have hSubSKCap : 0 ≤ subSKCap := fun a b e ↦ hcap a.1 b.1 e.1
            rw [← hStep]
            let SubIter := deletedSubnetwork hSubCap ({k'} : Set ↥Sub.vertexSet)
            let subIterCap : Assignment SubIter.Hom K := SubIter.toNetwork.upper
            let vEquiv : ↥SubIter.vertexSet ≃ ↥SubSK.vertexSet :=
              { toFun := fun z ↦ ⟨z.1.1, by
                  have hz1 := notMem_of_mem_deletedSubnetwork hcap z.1
                  have hz2 : z.1 ≠ k' := by simpa using notMem_of_mem_deletedSubnetwork hSubCap z
                  have hzk : z.1.1 ≠ k := fun h ↦ hz2 (Subtype.ext h)
                  simp [SubSK, deletedSubnetwork, hz1, hzk]⟩
                invFun := fun z ↦
                  have hz := notMem_of_mem_deletedSubnetwork hcap z
                  have hzS : z.1 ∉ S := fun h ↦ hz (Or.inl h)
                  have hzk : z.1 ≠ k := fun h ↦ hz (Or.inr h)
                  ⟨⟨z.1, by simp [Sub, deletedSubnetwork, hzS]⟩,
                    by simp [SubIter, deletedSubnetwork, k', Subtype.ext_iff, hzk]⟩
                left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ ↦ Subtype.ext rfl }
            have hCutEq : ∀ U : Finset ↥SubIter.vertexSet,
                arrowSum subSKCap (U.map vEquiv.toEmbedding)
                  (U.map vEquiv.toEmbedding)ᶜ =
                arrowSum subIterCap U Uᶜ := by
              intro U
              have hComplMap : (U.map vEquiv.toEmbedding)ᶜ = Uᶜ.map vEquiv.toEmbedding := by
                ext z
                simp only [mem_compl, mem_map, Equiv.coe_toEmbedding]
                exact ⟨fun hz ↦ ⟨vEquiv.symm z,
                    fun h ↦ hz ⟨vEquiv.symm z, h, vEquiv.apply_symm_apply z⟩,
                    vEquiv.apply_symm_apply z⟩,
                  fun ⟨w, hw, hwEq⟩ ⟨w', hw', hwEq'⟩ ↦
                    hw (vEquiv.injective (hwEq'.trans hwEq.symm) ▸ hw')⟩
              rw [hComplMap, arrowSum_def, arrowSum_def, sum_map]
              refine sum_congr rfl fun a _ ↦ ?_
              rw [sum_map]
              refine sum_congr rfl fun b _ ↦ ?_
              let eEquiv : SubIter.Hom a b ≃ SubSK.Hom (vEquiv a) (vEquiv b) :=
                { toFun := fun e ↦ ⟨e.1.1, by
                    have ha := notMem_of_mem_deletedSubnetwork hcap (vEquiv a)
                    have hb := notMem_of_mem_deletedSubnetwork hcap (vEquiv b)
                    have haS : (vEquiv a).1 ∉ S := fun h ↦ ha (Or.inl h)
                    have hak : (vEquiv a).1 ≠ k := fun h ↦ ha (Or.inr h)
                    have hbS : (vEquiv b).1 ∉ S := fun h ↦ hb (Or.inl h)
                    have hbk : (vEquiv b).1 ≠ k := fun h ↦ hb (Or.inr h)
                    simp [SubSK, deletedSubnetwork, haS, hak, hbS, hbk]⟩
                  invFun := fun e ↦ ⟨⟨e.1, by
                      simp [Sub, deletedSubnetwork, notMem_of_mem_deletedSubnetwork hcap a.1,
                        notMem_of_mem_deletedSubnetwork hcap b.1]⟩,
                    by simp [SubIter, deletedSubnetwork,
                      notMem_of_mem_deletedSubnetwork hSubCap a,
                      notMem_of_mem_deletedSubnetwork hSubCap b]⟩
                  left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                  right_inv := fun _ ↦ Subtype.ext rfl }
              exact Fintype.sum_equiv eEquiv.symm _ _ fun _ ↦ rfl
            have hIterCap : 0 ≤ subIterCap := fun a b e ↦ hSubCap a.1 b.1 e.1
            let xIter : ↥SubIter.vertexSet := ⟨x, by simpa [SubIter, deletedSubnetwork] using hxK'⟩
            let yIter : ↥SubIter.vertexSet := ⟨y, by simpa [SubIter, deletedSubnetwork] using hyK'⟩
            have hxyIter : xIter ≠ yIter := fun h ↦ hxy (congrArg (fun z ↦ z.1.1) h)
            have hxySK : vEquiv xIter ≠ vEquiv yIter := fun h ↦ hxyIter (vEquiv.injective h)
            change maxFlowVal subIterCap xIter yIter =
              maxFlowVal subSKCap (vEquiv xIter) (vEquiv yIter)
            refine le_antisymm ?_ ?_
            · obtain ⟨W, hxW, hyW, hW⟩ := exists_cut_arrowSum_eq_maxFlowVal hxySK hSubSKCap
              let U : Finset ↥SubIter.vertexSet := W.map vEquiv.symm.toEmbedding
              have hUMap : U.map vEquiv.toEmbedding = W := by ext z; simp [U]
              have hxU : xIter ∈ U := mem_map.mpr ⟨vEquiv xIter, hxW, vEquiv.symm_apply_apply _⟩
              have hyU : yIter ∉ U := fun h ↦ by
                rcases mem_map.mp h with ⟨a, haW, haEq⟩
                exact hyW ((vEquiv.symm_apply_eq.mp haEq) ▸ haW)
              calc
                maxFlowVal subIterCap xIter yIter
                    ≤ arrowSum subIterCap U Uᶜ := maxFlowVal_le_arrowSum hIterCap hxU hyU
                _ = arrowSum subSKCap W Wᶜ := by rw [← hCutEq U, hUMap]
                _ = maxFlowVal subSKCap (vEquiv xIter) (vEquiv yIter) := hW.symm
            · obtain ⟨U, hxU, hyU, hU⟩ := exists_cut_arrowSum_eq_maxFlowVal hxyIter hIterCap
              calc
                maxFlowVal subSKCap (vEquiv xIter) (vEquiv yIter)
                    ≤ arrowSum subSKCap (U.map vEquiv.toEmbedding)
                        (U.map vEquiv.toEmbedding)ᶜ :=
                      maxFlowVal_le_arrowSum hSubSKCap (mem_map_of_mem _ hxU) (by simpa using hyU)
                _ = arrowSum subIterCap U Uᶜ := hCutEq U
                _ = maxFlowVal subIterCap xIter yIter := hU.symm
        exact hSubSub.trans hSubSK
      rw [h1, h2]
    · intro w hwK hwNot
      have hwInS : w ∈ S := by
        by_contra hwS
        apply hwNot
        refine mem_map.mpr ⟨⟨w, by simp [Sub, deletedSubnetwork, hwS]⟩, ?_,
          Network.Subnetwork.vertexEmbedding_apply Sub _⟩
        exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hwK).1 (congrArg Subtype.val h), mem_univ _⟩
      simpa [emb] using pairVitality_deleteVertsCap_of_mem_right hcap k x.1 hwInS
  · intro u huK huNot
    have huInS : u ∈ S := by
      by_contra huS
      apply huNot
      refine mem_map.mpr ⟨⟨u, by simp [Sub, deletedSubnetwork, huS]⟩, ?_,
        Network.Subnetwork.vertexEmbedding_apply Sub _⟩
      exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp huK).1 (congrArg Subtype.val h), mem_univ _⟩
    exact sum_eq_zero fun w _ ↦ pairVitality_deleteVertsCap_of_mem_left hcap k huInS w

end SubnetworkAgreement

/-! ### 2. Concrete Non-Vacuity Witness: 5-Vertex Strongly Connected Relay Network -/

section NonVacuity

/-- Directed adjacency of the 5-vertex strongly connected relay network (`Fin 5`):
`0 → 1`, `1 → 2`, `2 → 4`, `1 → 3`, `3 → 4`, `4 → 0`.
Vertices `2` (the key vertex) and `3` (the alternate relay) form parallel paths `1 → 2 → 4` and
`1 → 3 → 4`, returned to `0` and `1` via `4 → 0 → 1`. -/
def relayFiveAdj (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 4) ||
  (u == 1 && v == 3) || (u == 3 && v == 4) || (u == 4 && v == 0)

/-- Arrow family of the 5-vertex strongly connected relay network (`Fin 5`). -/
abbrev RelayFiveHom (u v : Fin 5) : Type :=
  { _u : Unit // relayFiveAdj u v = true }

/-- Unit capacity assignment on `RelayFiveHom`. -/
def relayFiveCap : Assignment RelayFiveHom ℤ :=
  fun _ _ _ ↦ 1

theorem relayFiveCap_nonneg : 0 ≤ relayFiveCap :=
  fun _ _ _ ↦ zero_le_one

theorem relayFiveHom_loopless (u : Fin 5) : IsEmpty (RelayFiveHom u u) := by
  fin_cases u <;> exact ⟨fun ⟨_, h⟩ ↦ by revert h; decide⟩

theorem relayFiveHom_isStronglyConnected :
    @Quiver.IsStronglyConnected (Fin 5) ⟨RelayFiveHom⟩ := by
  intro u v
  let e01 : RelayFiveHom 0 1 := ⟨(), by decide⟩
  let e12 : RelayFiveHom 1 2 := ⟨(), by decide⟩
  let e24 : RelayFiveHom 2 4 := ⟨(), by decide⟩
  let e13 : RelayFiveHom 1 3 := ⟨(), by decide⟩
  let e34 : RelayFiveHom 3 4 := ⟨(), by decide⟩
  let e40 : RelayFiveHom 4 0 := ⟨(), by decide⟩
  have to0 : ∀ x : Fin 5, Nonempty (ArrowWalk RelayFiveHom x 0)
    | 0 => ⟨ArrowWalk.nil 0⟩
    | 1 => ⟨((ArrowWalk.nil 1).cons e13).cons e34 |>.cons e40⟩
    | 2 => ⟨((ArrowWalk.nil 2).cons e24).cons e40⟩
    | 3 => ⟨((ArrowWalk.nil 3).cons e34).cons e40⟩
    | 4 => ⟨(ArrowWalk.nil 4).cons e40⟩
  have from0 : ∀ y : Fin 5, Nonempty (ArrowWalk RelayFiveHom 0 y)
    | 0 => ⟨ArrowWalk.nil 0⟩
    | 1 => ⟨(ArrowWalk.nil 0).cons e01⟩
    | 2 => ⟨((ArrowWalk.nil 0).cons e01).cons e12⟩
    | 3 => ⟨((ArrowWalk.nil 0).cons e01).cons e13⟩
    | 4 => ⟨(((ArrowWalk.nil 0).cons e01).cons e12).cons e24⟩
  obtain ⟨p1⟩ := to0 u
  obtain ⟨p2⟩ := from0 v
  exact ⟨p1.comp p2⟩

private def relayFiveDelCap (P : Fin 5 → Bool) : Assignment RelayFiveHom ℤ :=
  fun x y _ ↦ if P x || P y then 0 else 1

private theorem relayFiveDelCap_nonneg (P : Fin 5 → Bool) : 0 ≤ relayFiveDelCap P := by
  intro x y e
  change (0 : ℤ) ≤ if P x || P y then 0 else 1
  split_ifs <;> omega

private theorem deleteVertsCap_relayFiveCap_eq (S : Set (Fin 5)) (P : Fin 5 → Bool)
    (hP : ∀ x, P x = true ↔ x ∈ S) :
    deleteVertsCap relayFiveCap S = relayFiveDelCap P := by
  classical
  funext x y e
  rw [deleteVertsCap_apply]
  simp only [relayFiveDelCap, relayFiveCap, Bool.or_eq_true, hP]

private lemma forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ x : Fin 5, P x := by
  intro ⟨x, hx⟩
  interval_cases x <;> assumption

private theorem sum_relayFiveHom (f : ∀ u v, RelayFiveHom u v → ℤ) :
    (∑ u : Fin 5, ∑ v : Fin 5, ∑ e : RelayFiveHom u v, f u v e) =
      f 0 1 ⟨(), rfl⟩ + f 1 2 ⟨(), rfl⟩ + f 2 4 ⟨(), rfl⟩ +
      f 1 3 ⟨(), rfl⟩ + f 3 4 ⟨(), rfl⟩ + f 4 0 ⟨(), rfl⟩ := by
  have hEmpty : ∀ (u v : Fin 5), relayFiveAdj u v = false →
      (∑ e : RelayFiveHom u v, f u v e) = 0 := fun u v h ↦ by
    have : IsEmpty (RelayFiveHom u v) := ⟨fun ⟨_, he⟩ ↦ by rw [h] at he; cases he⟩
    simp
  have hSingle : ∀ (u v : Fin 5) (h : relayFiveAdj u v = true),
      (∑ e : RelayFiveHom u v, f u v e) = f u v ⟨(), h⟩ := fun u v h ↦ by
    have : Unique (RelayFiveHom u v) := ⟨⟨⟨(), h⟩⟩, fun ⟨(), _⟩ ↦ rfl⟩
    exact Fintype.sum_unique (f u v)
  simp only [Fin.sum_univ_five]
  rw [hEmpty 0 0 rfl, hSingle 0 1 rfl, hEmpty 0 2 rfl, hEmpty 0 3 rfl, hEmpty 0 4 rfl,
    hEmpty 1 0 rfl, hEmpty 1 1 rfl, hSingle 1 2 rfl, hSingle 1 3 rfl, hEmpty 1 4 rfl,
    hEmpty 2 0 rfl, hEmpty 2 1 rfl, hEmpty 2 2 rfl, hEmpty 2 3 rfl, hSingle 2 4 rfl,
    hEmpty 3 0 rfl, hEmpty 3 1 rfl, hEmpty 3 2 rfl, hEmpty 3 3 rfl, hSingle 3 4 rfl,
    hSingle 4 0 rfl, hEmpty 4 1 rfl, hEmpty 4 2 rfl, hEmpty 4 3 rfl, hEmpty 4 4 rfl]
  omega

private theorem arrowSum_relayFive_eq (c : Assignment RelayFiveHom ℤ) (S : Finset (Fin 5)) :
    arrowSum c S Sᶜ =
      (if (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∉ S then c (⟨(), rfl⟩ : RelayFiveHom 0 1) else 0) +
      (if (1 : Fin 5) ∈ S ∧ (2 : Fin 5) ∉ S then c (⟨(), rfl⟩ : RelayFiveHom 1 2) else 0) +
      (if (2 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S then c (⟨(), rfl⟩ : RelayFiveHom 2 4) else 0) +
      (if (1 : Fin 5) ∈ S ∧ (3 : Fin 5) ∉ S then c (⟨(), rfl⟩ : RelayFiveHom 1 3) else 0) +
      (if (3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S then c (⟨(), rfl⟩ : RelayFiveHom 3 4) else 0) +
      (if (4 : Fin 5) ∈ S ∧ (0 : Fin 5) ∉ S then c (⟨(), rfl⟩ : RelayFiveHom 4 0) else 0) := by
  rw [arrowSum_eq_sum_ite, sum_relayFiveHom]
  simp only [mem_compl]

private theorem maxFlowVal_relayFive_one_four : maxFlowVal relayFiveCap 1 4 = 2 := by
  rw [maxFlowVal_eq_iff_forall_le_and_exists_le relayFiveCap_nonneg (by decide)]
  refine ⟨fun S h1 h4 ↦ ?_, ⟨{1, 2, 3}, by simp, by simp, ?_⟩⟩
  · rw [arrowSum_relayFive_eq]
    simp only [relayFiveCap]
    by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
      simp [h1, h4, h2, h3]
  · rw [arrowSum_relayFive_eq]
    simp [relayFiveCap]

private lemma arrowWalk_arrows_comp {u v w : Fin 5} (p₁ : ArrowWalk RelayFiveHom u v)
    (p₂ : ArrowWalk RelayFiveHom v w) :
    (p₁.comp p₂).arrows = p₁.arrows ++ p₂.arrows := by
  induction p₂ with
  | nil => simp [ArrowWalk.comp]
  | cons _ _ => simp [ArrowWalk.comp, List.append_assoc]

private lemma sum_erase_two_fin5 (g : Fin 5 → ℤ) (hg : g 2 = 0) :
    (∑ x ∈ (univ : Finset (Fin 5)).erase 2, g x) = ∑ x : Fin 5, g x := by
  have h := sum_erase_add (s := (univ : Finset (Fin 5))) (f := g) (mem_univ (2 : Fin 5))
  omega

private theorem maxFlowVal_relayFiveDel2 {s t : Fin 5} (hst : s ≠ t) (hs : s ≠ 2) (ht : t ≠ 2) :
    maxFlowVal (deleteVertsCap relayFiveCap ({2} : Set (Fin 5))) s t = 1 := by
  have hEq := deleteVertsCap_relayFiveCap_eq ({2} : Set (Fin 5)) (· == 2) (by simp)
  rw [hEq]
  let e01 : RelayFiveHom 0 1 := ⟨(), rfl⟩
  let e13 : RelayFiveHom 1 3 := ⟨(), rfl⟩
  let e34 : RelayFiveHom 3 4 := ⟨(), rfl⟩
  let e40 : RelayFiveHom 4 0 := ⟨(), rfl⟩
  refine le_antisymm ?_ ?_
  · suffices ∀ (a b : Fin 5), a ≠ b → a ≠ 2 → b ≠ 2 →
        maxFlowVal (relayFiveDelCap (· == 2)) a b ≤ 1 from this s t hst hs ht
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
      intro hst hs ht
    all_goals try contradiction
    all_goals
      first
      | exact (maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg _) (S := {0}) (by decide)
          (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg _) (S := {1}) (by decide)
          (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg _) (S := {3}) (by decide)
          (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg _) (S := {4}) (by decide)
          (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide)
  · have to0 : ∀ x : Fin 5, x ≠ 2 →
        ∃ p : ArrowWalk RelayFiveHom x 0, ∀ a ∈ p.arrows, 1 ≤ relayFiveDelCap (· == 2) a.2.2 := by
      refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · exact fun _ ↦ ⟨ArrowWalk.nil 0, by simp⟩
      · exact fun _ ↦ ⟨(((ArrowWalk.nil 1).cons e13).cons e34).cons e40, by simp [relayFiveDelCap]⟩
      · exact fun h ↦ False.elim (h rfl)
      · exact fun _ ↦ ⟨((ArrowWalk.nil 3).cons e34).cons e40, by simp [relayFiveDelCap]⟩
      · exact fun _ ↦ ⟨(ArrowWalk.nil 4).cons e40, by simp [relayFiveDelCap]⟩
    have from0 : ∀ y : Fin 5, y ≠ 2 →
        ∃ p : ArrowWalk RelayFiveHom 0 y, ∀ a ∈ p.arrows, 1 ≤ relayFiveDelCap (· == 2) a.2.2 := by
      refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · exact fun _ ↦ ⟨ArrowWalk.nil 0, by simp⟩
      · exact fun _ ↦ ⟨(ArrowWalk.nil 0).cons e01, by simp [relayFiveDelCap]⟩
      · exact fun h ↦ False.elim (h rfl)
      · exact fun _ ↦ ⟨((ArrowWalk.nil 0).cons e01).cons e13, by simp [relayFiveDelCap]⟩
      · exact fun _ ↦ ⟨(((ArrowWalk.nil 0).cons e01).cons e13).cons e34, by simp [relayFiveDelCap]⟩
    obtain ⟨p1, hp1⟩ := to0 s hs
    obtain ⟨p2, hp2⟩ := from0 t ht
    refine le_maxFlowVal_of_arrowWalk (relayFiveDelCap_nonneg _) hst (p1.comp p2) fun a ha ↦ ?_
    rw [arrowWalk_arrows_comp, List.mem_append] at ha
    exact ha.elim (hp1 a) (hp2 a)

private theorem maxFlowVal_relayFive_other {s t : Fin 5} (hst : s ≠ t) (hs : s ≠ 2) (ht : t ≠ 2)
    (h14 : ¬ (s = 1 ∧ t = 4)) :
    maxFlowVal relayFiveCap s t = 1 := by
  refine le_antisymm ?_ ?_
  · suffices ∀ (a b : Fin 5), a ≠ b → a ≠ 2 → b ≠ 2 → ¬ (a = 1 ∧ b = 4) →
        maxFlowVal relayFiveCap a b ≤ 1 from this s t hst hs ht h14
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
      intro hst hs ht h14
    all_goals try contradiction
    all_goals
      first
      | exact (maxFlowVal_le_arrowSum relayFiveCap_nonneg (S := {0}) (by decide) (by decide)).trans
          (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum relayFiveCap_nonneg (S := {3}) (by decide) (by decide)).trans
          (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum relayFiveCap_nonneg (S := {4}) (by decide) (by decide)).trans
          (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum relayFiveCap_nonneg (S := {0}ᶜ) (by decide) (by decide)).trans
          (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum relayFiveCap_nonneg (S := {3}ᶜ) (by decide) (by decide)).trans
          (by rw [arrowSum_relayFive_eq]; decide)
  · calc
      (1 : ℤ) = maxFlowVal (deleteVertsCap relayFiveCap ({2} : Set (Fin 5))) s t :=
        (maxFlowVal_relayFiveDel2 hst hs ht).symm
      _ ≤ maxFlowVal relayFiveCap s t :=
        maxFlowVal_mono (deleteVertsCap_nonneg relayFiveCap_nonneg _)
          (deleteVertsCap_le relayFiveCap_nonneg _) s t

/-- On the 5-vertex relay network, the key vertex `2` has all-pairs vitality `1` (`(1, 4)` drops
from flow `2` to `1`, and every other non-key pair has flow `1` along `0 → 1 → 3 → 4 → 0`). -/
theorem allPairsVitality_relayFiveCap : allPairsVitality relayFiveCap 2 = 1 := by
  rw [allPairsVitality_eq_sum_erase]
  have hPV : ∀ s ∈ (univ : Finset (Fin 5)).erase 2,
      ∀ t ∈ (univ : Finset (Fin 5)).erase 2,
      pairVitality relayFiveCap 2 s t = if s = 1 ∧ t = 4 then 1 else 0 := by
    intro s hs t ht
    rcases eq_or_ne s t with rfl | hst
    · have : ¬ (s = 1 ∧ s = 4) := by omega
      simp [this]
    · have hs2 : s ≠ 2 := (mem_erase.mp hs).1
      have ht2 : t ≠ 2 := (mem_erase.mp ht).1
      rw [pairVitality_def, maxFlowVal_relayFiveDel2 hst hs2 ht2]
      split_ifs with h14
      · rcases h14 with ⟨rfl, rfl⟩
        rw [maxFlowVal_relayFive_one_four]
        norm_num
      · rw [maxFlowVal_relayFive_other hst hs2 ht2 h14, sub_self]
  calc
    ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
        ∑ t ∈ (univ : Finset (Fin 5)).erase 2, pairVitality relayFiveCap 2 s t
      = ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
          ∑ t ∈ (univ : Finset (Fin 5)).erase 2, (if s = 1 ∧ t = 4 then (1 : ℤ) else 0) :=
        sum_congr rfl fun s hs ↦ sum_congr rfl fun t ht ↦ hPV s hs t ht
    _ = ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
          ∑ t : Fin 5, (if s = 1 ∧ t = 4 then (1 : ℤ) else 0) :=
        sum_congr rfl fun s _ ↦ sum_erase_two_fin5 _ (by simp)
    _ = ∑ s : Fin 5, ∑ t : Fin 5, (if s = 1 ∧ t = 4 then (1 : ℤ) else 0) :=
        sum_erase_two_fin5 _ (by simp only [Fin.sum_univ_five]; decide)
    _ = 1 := by simp only [Fin.sum_univ_five]; decide

private theorem maxFlowVal_relayFiveDel3 {s t : Fin 5} (hst : s ≠ t) (hs2 : s ≠ 2) (ht2 : t ≠ 2)
    (hs3 : s ≠ 3) (ht3 : t ≠ 3) :
    maxFlowVal (deleteVertsCap relayFiveCap ({3} : Set (Fin 5))) s t = 1 := by
  have hEq := deleteVertsCap_relayFiveCap_eq ({3} : Set (Fin 5)) (· == 3) (by simp)
  rw [hEq]
  let e01 : RelayFiveHom 0 1 := ⟨(), rfl⟩
  let e12 : RelayFiveHom 1 2 := ⟨(), rfl⟩
  let e24 : RelayFiveHom 2 4 := ⟨(), rfl⟩
  let e40 : RelayFiveHom 4 0 := ⟨(), rfl⟩
  refine le_antisymm ?_ ?_
  · suffices ∀ (a b : Fin 5), a ≠ b → a ≠ 2 → b ≠ 2 → a ≠ 3 → b ≠ 3 →
        maxFlowVal (relayFiveDelCap (· == 3)) a b ≤ 1 from this s t hst hs2 ht2 hs3 ht3
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
      intro hst hs2 ht2 hs3 ht3
    all_goals try contradiction
    all_goals
      first
      | exact (maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg _) (S := {0}) (by decide)
          (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg _) (S := {1}) (by decide)
          (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide)
      | exact (maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg _) (S := {4}) (by decide)
          (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide)
  · have to0 : ∀ x : Fin 5, x ≠ 2 → x ≠ 3 →
        ∃ p : ArrowWalk RelayFiveHom x 0, ∀ a ∈ p.arrows, 1 ≤ relayFiveDelCap (· == 3) a.2.2 := by
      refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ ↦ ⟨ArrowWalk.nil 0, by simp⟩
      · exact fun _ _ ↦
          ⟨(((ArrowWalk.nil 1).cons e12).cons e24).cons e40, by simp [relayFiveDelCap]⟩
      · exact fun h _ ↦ False.elim (h rfl)
      · exact fun _ h ↦ False.elim (h rfl)
      · exact fun _ _ ↦ ⟨(ArrowWalk.nil 4).cons e40, by simp [relayFiveDelCap]⟩
    have from0 : ∀ y : Fin 5, y ≠ 2 → y ≠ 3 →
        ∃ p : ArrowWalk RelayFiveHom 0 y, ∀ a ∈ p.arrows, 1 ≤ relayFiveDelCap (· == 3) a.2.2 := by
      refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ ↦ ⟨ArrowWalk.nil 0, by simp⟩
      · exact fun _ _ ↦ ⟨(ArrowWalk.nil 0).cons e01, by simp [relayFiveDelCap]⟩
      · exact fun h _ ↦ False.elim (h rfl)
      · exact fun _ h ↦ False.elim (h rfl)
      · exact fun _ _ ↦
          ⟨(((ArrowWalk.nil 0).cons e01).cons e12).cons e24, by simp [relayFiveDelCap]⟩
    obtain ⟨p1, hp1⟩ := to0 s hs2 hs3
    obtain ⟨p2, hp2⟩ := from0 t ht2 ht3
    refine le_maxFlowVal_of_arrowWalk (relayFiveDelCap_nonneg _) hst (p1.comp p2) fun a ha ↦ ?_
    rw [arrowWalk_arrows_comp, List.mem_append] at ha
    exact ha.elim (hp1 a) (hp2 a)

private theorem maxFlowVal_relayFiveDel32 {s t : Fin 5} (hst : s ≠ t) (hs2 : s ≠ 2) (ht2 : t ≠ 2)
    (hs3 : s ≠ 3) (ht3 : t ≠ 3) :
    maxFlowVal (deleteVertsCap (deleteVertsCap relayFiveCap ({3} : Set (Fin 5))) {2}) s t =
      if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then 0 else 1 := by
  rw [deleteVertsCap_deleteVertsCap]
  have hEq := deleteVertsCap_relayFiveCap_eq (({3} : Set (Fin 5)) ∪ {2})
    (fun x ↦ (x == 3) || (x == 2)) (fun x ↦ by simp [Bool.or_eq_true, or_comm])
  rw [hEq]
  let P23 : Fin 5 → Bool := fun x ↦ (x == 3) || (x == 2)
  let e01 : RelayFiveHom 0 1 := ⟨(), rfl⟩
  let e40 : RelayFiveHom 4 0 := ⟨(), rfl⟩
  suffices ∀ (a b : Fin 5), a ≠ b → a ≠ 2 → b ≠ 2 → a ≠ 3 → b ≠ 3 →
      maxFlowVal (relayFiveDelCap P23) a b =
        if (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 4) then 0 else 1 from
    this s t hst hs2 ht2 hs3 ht3
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
    intro hst hs2 ht2 hs3 ht3
  all_goals try contradiction
  · split_ifs with hC; · exact absurd hC (by decide)
    exact le_antisymm ((maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg P23) (S := {0}) (by decide)
      (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide))
      (le_maxFlowVal_of_arrowWalk (relayFiveDelCap_nonneg P23) (by decide)
        ((ArrowWalk.nil 0).cons e01) (by simp [relayFiveDelCap, P23]))
  · split_ifs with hC; swap; · exact absurd (by decide) hC
    exact le_antisymm ((maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg P23) (S := {0, 1})
      (by decide) (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide))
      (maxFlowVal_nonneg _ _ _)
  · split_ifs with hC; swap; · exact absurd (by decide) hC
    exact le_antisymm ((maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg P23) (S := {1})
      (by decide) (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide))
      (maxFlowVal_nonneg _ _ _)
  · split_ifs with hC; swap; · exact absurd (by decide) hC
    exact le_antisymm ((maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg P23) (S := {1})
      (by decide) (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide))
      (maxFlowVal_nonneg _ _ _)
  · split_ifs with hC; · exact absurd hC (by decide)
    exact le_antisymm ((maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg P23) (S := {4}) (by decide)
      (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide))
      (le_maxFlowVal_of_arrowWalk (relayFiveDelCap_nonneg P23) (by decide)
        ((ArrowWalk.nil 4).cons e40) (by simp [relayFiveDelCap, P23]))
  · split_ifs with hC; · exact absurd hC (by decide)
    exact le_antisymm ((maxFlowVal_le_arrowSum (relayFiveDelCap_nonneg P23) (S := {4}) (by decide)
      (by decide)).trans (by rw [arrowSum_relayFive_eq]; decide))
      (le_maxFlowVal_of_arrowWalk (relayFiveDelCap_nonneg P23) (by decide)
        (((ArrowWalk.nil 4).cons e40).cons e01) (by simp [relayFiveDelCap, P23]))

/-- Deleting the alternate relay vertex `3` increases the all-pairs vitality of key vertex `2` from
`1` to `3` (pairs `(0, 4)`, `(1, 0)`, and `(1, 4)` are disconnected upon further deleting `2`). -/
theorem allPairsVitality_deleteVertsCap_relayFiveCap :
    allPairsVitality (deleteVertsCap relayFiveCap ({3} : Set (Fin 5))) 2 = 3 := by
  rw [allPairsVitality_eq_sum_erase]
  have hPV : ∀ s ∈ (univ : Finset (Fin 5)).erase 2,
      ∀ t ∈ (univ : Finset (Fin 5)).erase 2,
      pairVitality (deleteVertsCap relayFiveCap ({3} : Set (Fin 5))) 2 s t =
        if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then 1 else 0 := by
    intro s hs t ht
    rcases eq_or_ne s t with rfl | hst
    · have : ¬ ((s = 0 ∧ s = 4) ∨ (s = 1 ∧ s = 0) ∨ (s = 1 ∧ s = 4)) := by omega
      simp [this]
    · by_cases hs3 : s = 3
      · subst hs3
        have : ¬ (((3 : Fin 5) = 0 ∧ t = 4) ∨ ((3 : Fin 5) = 1 ∧ t = 0) ∨
            ((3 : Fin 5) = 1 ∧ t = 4)) := by omega
        simp only [this, ite_false]
        exact pairVitality_deleteVertsCap_of_mem_left relayFiveCap_nonneg 2 (Set.mem_singleton 3) t
      · by_cases ht3 : t = 3
        · subst ht3
          have : ¬ ((s = 0 ∧ (3 : Fin 5) = 4) ∨ (s = 1 ∧ (3 : Fin 5) = 0) ∨
              (s = 1 ∧ (3 : Fin 5) = 4)) := by omega
          simp only [this, ite_false]
          exact pairVitality_deleteVertsCap_of_mem_right relayFiveCap_nonneg 2 s
            (Set.mem_singleton 3)
        · have hs2 : s ≠ 2 := (mem_erase.mp hs).1
          have ht2 : t ≠ 2 := (mem_erase.mp ht).1
          rw [pairVitality_def,
            maxFlowVal_relayFiveDel3 hst hs2 ht2 hs3 ht3,
            maxFlowVal_relayFiveDel32 hst hs2 ht2 hs3 ht3]
          split_ifs <;> norm_num
  calc
    ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
        ∑ t ∈ (univ : Finset (Fin 5)).erase 2,
          pairVitality (deleteVertsCap relayFiveCap ({3} : Set (Fin 5))) 2 s t
      = ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
          ∑ t ∈ (univ : Finset (Fin 5)).erase 2,
            (if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then (1 : ℤ) else 0) :=
        sum_congr rfl fun s hs ↦ sum_congr rfl fun t ht ↦ hPV s hs t ht
    _ = ∑ s ∈ (univ : Finset (Fin 5)).erase 2,
          ∑ t : Fin 5,
            (if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then (1 : ℤ) else 0) :=
        sum_congr rfl fun s _ ↦ sum_erase_two_fin5 _ (by simp)
    _ = ∑ s : Fin 5, ∑ t : Fin 5,
          (if (s = 0 ∧ t = 4) ∨ (s = 1 ∧ t = 0) ∨ (s = 1 ∧ t = 4) then (1 : ℤ) else 0) :=
        sum_erase_two_fin5 _ (by simp only [Fin.sum_univ_five]; decide)
    _ = 3 := by simp only [Fin.sum_univ_five]; decide

/-- Non-vacuity witness (`arXiv:2302.01227v1`, Section 3.1, line 259): there exists a finite
strongly connected, loop-free, nonnegative-capacity directed network `(Fin 5, Q, cap)` with key
vertex `k = 2` and singleton removal subset `S = {3}` such that removing `S` strictly increases the
all-pairs vitality of `k` (`0 < vitalityEffect cap k S`). -/
theorem exists_stronglyConnected_positive_vitalityEffect :
    ∃ (Q : Fin 5 → Fin 5 → Type) (_ : ∀ u v, Fintype (Q u v)) (cap : Assignment Q ℤ),
      0 ≤ cap ∧ (∀ u, IsEmpty (Q u u)) ∧ @Quiver.IsStronglyConnected (Fin 5) ⟨Q⟩ ∧
      0 < vitalityEffect cap 2 ({3} : Set (Fin 5)) := by
  refine ⟨RelayFiveHom, inferInstance, relayFiveCap, relayFiveCap_nonneg,
    relayFiveHom_loopless, relayFiveHom_isStronglyConnected, ?_⟩
  rw [vitalityEffect_def, allPairsVitality_deleteVertsCap_relayFiveCap,
    allPairsVitality_relayFiveCap]
  omega

end NonVacuity

end Papers.arxiv_2302_01227
