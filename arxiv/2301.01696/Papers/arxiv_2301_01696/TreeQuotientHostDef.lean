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

public import Papers.arxiv_2301_01696.InducedEdgeCol

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Unified Core-Substitution / Quotient-Host Definitions and Forward Map (Section 4)

This module defines the shared host construction `quotientHost` unifying `def:hatG_caseH`,
`def:hatG_caseStar`, and `def:hatG_caseF` of Goldberg and Roth (`arXiv:2301.01696`), together with:

1. Polynomial-time certificate `computableInPolyTime_quotientHost`.
2. Core specification `QuotientCoreSpec`, induced fracture `coreFracture`, bijection
   `coreFractureEquiv`, and block bound `coreFracture_numBlocks_le`.
3. Vertex/edge-colour characterizations and `quotientHost_isColorDisjoint`.
4. Injective forward map `quotientForwardMap` from `ColEmb (Q ♯ τ, c_τ) (G, c)` into rainbow
   `T`-copies of `quotientHost ((T, coreMap), x)`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Core Lookup and Polynomial-Time Quotient Host Construction -/

section HostDef

/-- List of core vertex IDs `C ⊆ V(T)` extracted from `coreMap`. -/
@[expose]
def coreVerts (coreMap : List (ℕ × ℕ)) : List ℕ :=
  coreMap.map Prod.fst

theorem coreVerts_def (coreMap : List (ℕ × ℕ)) :
    coreVerts coreMap = (coreMap.map Prod.fst) := rfl

/-- Image `γ(t) ∈ V(Q)` of a core vertex `t ∈ coreVerts coreMap` (defaulting to `0` outside). -/
@[expose]
def coreVal (coreMap : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  (coreMap.map Prod.snd).getD ((coreMap.map Prod.fst).idxOf t) 0

theorem coreVal_eq_of_mem {coreMap : List (ℕ × ℕ)} (hnodup : (coreVerts coreMap).Nodup)
    {t q : ℕ} (hmem : (t, q) ∈ coreMap) : coreVal coreMap t = q := by
  unfold coreVal
  have ht : t ∈ coreMap.map Prod.fst := List.mem_map.mpr ⟨(t, q), hmem, rfl⟩
  have hidx := List.idxOf_lt_length_of_mem ht
  have hlen : (coreMap.map Prod.fst).length = coreMap.length := List.length_map _
  have hlt : (coreMap.map Prod.fst).idxOf t < coreMap.length := hlen ▸ hidx
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map]
  have hfst : (coreMap[(coreMap.map Prod.fst).idxOf t]'hlt).1 = t := by
    have h1 := List.getElem_idxOf hidx
    rwa [List.getElem_map] at h1
  rcases List.getElem_of_mem hmem with ⟨i, hi, hi_eq⟩
  have heq_idx : (coreMap.map Prod.fst).idxOf t = i := by
    have h1 : (coreMap.map Prod.fst)[(coreMap.map Prod.fst).idxOf t]'(by
          rw [List.length_map]; exact hlt) =
        (coreMap.map Prod.fst)[i]'(by rw [List.length_map]; exact hi) := by
      rw [List.getElem_map, List.getElem_map, hfst, hi_eq]
    exact (List.Nodup.getElem_inj_iff hnodup).mp h1
  simp [heq_idx, hi_eq]

/-- Edges in `Ĝ` assigned to the edge-colour corresponding to `e ∈ canonicalEdges T`. -/
@[expose]
def quotientColorEdges (coreMap : List (ℕ × ℕ)) (x : CpHomInstance) (e : ℕ × ℕ) :
    List (ℕ × ℕ) :=
  let C := coreVerts coreMap
  if decide (e.1 ∈ C) then
    if decide (e.2 ∈ C) then
      let target := ordPair (coreVal coreMap e.1) (coreVal coreMap e.2)
      ((canonicalEdges x.host).filter fun g =>
        decide (ordPair (lookupCol x.host x.colList g.1)
          (lookupCol x.host x.colList g.2) = target)).map fun g => (2 * g.1, 2 * g.2)
    else
      let target := coreVal coreMap e.1
      (x.host.distinctVertices.filter fun g =>
        decide (lookupCol x.host x.colList g = target)).map fun g => (2 * g, 2 * e.2 + 1)
  else
    if decide (e.2 ∈ C) then
      let target := coreVal coreMap e.2
      (x.host.distinctVertices.filter fun g =>
        decide (lookupCol x.host x.colList g = target)).map fun g => (2 * g, 2 * e.1 + 1)
    else
      [(2 * e.1 + 1, 2 * e.2 + 1)]

/-- Unified core-substitution host `(T, (Ĝ, γ̂))` implementing Definitions `def:hatG_caseH`,
`def:hatG_caseStar`, and `def:hatG_caseF`. -/
@[expose]
def quotientHost (p : (Graph × List (ℕ × ℕ)) × CpHomInstance) : Graph × EdgeColHost :=
  let T := p.1.1
  let coreMap := p.1.2
  let x := p.2
  let C := coreVerts coreMap
  let ces := canonicalEdges T
  let hostVerts := x.host.distinctVertices.map fun g => 2 * g
  let nonCoreVerts :=
    (T.distinctVertices.filter fun t => !(decide (t ∈ C))).map fun t => 2 * t + 1
  let colEdges := ces.flatMap fun e =>
    (quotientColorEdges coreMap x e).map fun ed => (ed, ces.idxOf e)
  (T, { vertices := hostVerts ++ nonCoreVerts
        alwaysEdges := []
        coloredEdges := colEdges
        numColors := ces.length })

theorem quotientHost_def (p : (Graph × List (ℕ × ℕ)) × CpHomInstance) :
    quotientHost p = (
      let T := p.1.1
      let coreMap := p.1.2
      let x := p.2
      let C := coreVerts coreMap
      let ces := canonicalEdges T
      let hostVerts := x.host.distinctVertices.map fun g => 2 * g
      let nonCoreVerts :=
        (T.distinctVertices.filter fun t => !(decide (t ∈ C))).map fun t => 2 * t + 1
      let colEdges := ces.flatMap fun e =>
        (quotientColorEdges coreMap x e).map fun ed => (ed, ces.idxOf e)
      (T, { vertices := hostVerts ++ nonCoreVerts
            alwaysEdges := []
            coloredEdges := colEdges
            numColors := ces.length })) := rfl

theorem quotientHost_fst (p : (Graph × List (ℕ × ℕ)) × CpHomInstance) :
    (quotientHost p).1 = p.1.1 := rfl

theorem quotientHost_numColors (p : (Graph × List (ℕ × ℕ)) × CpHomInstance) :
    (quotientHost p).2.numColors = (canonicalEdges p.1.1).length := rfl

theorem computableInPolyTime_coreVerts :
    ComputableInPolyTime coreVerts (encList (encPair encNat encNat)) (encList encNat) :=
  ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)

theorem computableInPolyTime_coreVal :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => coreVal p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold coreVal
  let encM := encList (encPair encNat encNat)
  have hm := ComputableInPolyTime.fst encM encNat
  have ht := ComputableInPolyTime.snd encM encNat
  have hfst := (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)).comp hm
  have hsnd := (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)).comp hm
  have hidx := ComputableInPolyTime.idxOfWithInput hfst ht
  exact (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hsnd.prod hidx)

theorem computableInPolyTime_quotientColorEdges :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × CpHomInstance) × (ℕ × ℕ) =>
        quotientColorEdges p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encCpHomInstance)
        (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by
  unfold quotientColorEdges
  let encM := encList (encPair encNat encNat)
  let encMX := encPair encM encCpHomInstance
  let encE := encPair encNat encNat
  let encIn := encPair encMX encE
  have hmx := ComputableInPolyTime.fst encMX encE
  have he := ComputableInPolyTime.snd encMX encE
  have hm := (ComputableInPolyTime.fst encM encCpHomInstance).comp hmx
  have hx := (ComputableInPolyTime.snd encM encCpHomInstance).comp hmx
  have hC := computableInPolyTime_coreVerts.comp hm
  have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
  have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
  have hmem1 := ComputableInPolyTime.decide_mem hC he1
  have hmem2 := ComputableInPolyTime.decide_mem hC he2
  have hhost := encCpHomInstance_host_polyTime hx
  have hcol := encCpHomInstance_colList_polyTime hx
  have hcesG := computableInPolyTime_canonicalEdges.comp hhost
  have hdvsG := Graph.computableInPolyTime_distinctVertices.comp hhost
  have hv1 := computableInPolyTime_coreVal.comp (hm.prod he1)
  have hv2 := computableInPolyTime_coreVal.comp (hm.prod he2)
  have hmul2 : ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod ComputableInPolyTime.id')
  have hmul2p1 : ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encNat encNat :=
    ComputableInPolyTime.binary_add' hmul2 (ComputableInPolyTime.const 1)
  have hcc : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × CpHomInstance) × (ℕ × ℕ) =>
        ((canonicalEdges p.1.2.host).filter fun g =>
          decide (ordPair (lookupCol p.1.2.host p.1.2.colList g.1)
            (lookupCol p.1.2.host p.1.2.colList g.2) =
            ordPair (coreVal p.1.1 p.2.1) (coreVal p.1.1 p.2.2))).map
          fun g => (2 * g.1, 2 * g.2))
      encIn (encList encE) := by
    have hfilt : ComputableInPolyTime
        (fun p : (List (ℕ × ℕ) × CpHomInstance) × (ℕ × ℕ) =>
          (canonicalEdges p.1.2.host).filter fun g =>
            decide (ordPair (lookupCol p.1.2.host p.1.2.colList g.1)
              (lookupCol p.1.2.host p.1.2.colList g.2) =
              ordPair (coreVal p.1.1 p.2.1) (coreVal p.1.1 p.2.2)))
        encIn (encList encE) := by
      refine ComputableInPolyTime.filterWithInput hcesG ?_
      have hp := ComputableInPolyTime.fst encIn encE
      have hg := ComputableInPolyTime.snd encIn encE
      have hg1 := (ComputableInPolyTime.fst encNat encNat).comp hg
      have hg2 := (ComputableInPolyTime.snd encNat encNat).comp hg
      have hhc := (hhost.comp hp).prod (hcol.comp hp)
      have hc1 := computableInPolyTime_lookupCol.comp (hhc.prod hg1)
      have hc2 := computableInPolyTime_lookupCol.comp (hhc.prod hg2)
      have hlhs := computableInPolyTime_ordPair.comp (hc1.prod hc2)
      have hrhs := computableInPolyTime_ordPair.comp ((hv1.comp hp).prod (hv2.comp hp))
      exact ComputableInPolyTime.decide_eq' hlhs hrhs
    have hpair2 : ComputableInPolyTime (fun g : ℕ × ℕ => (2 * g.1, 2 * g.2)) encE encE :=
      (hmul2.comp (ComputableInPolyTime.fst encNat encNat)).prod
        (hmul2.comp (ComputableInPolyTime.snd encNat encNat))
    exact (ComputableInPolyTime.map hpair2).comp hfilt
  have hcn : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × CpHomInstance) × (ℕ × ℕ) =>
        (p.1.2.host.distinctVertices.filter fun g =>
          decide (lookupCol p.1.2.host p.1.2.colList g = coreVal p.1.1 p.2.1)).map
          fun g => (2 * g, 2 * p.2.2 + 1))
      encIn (encList encE) := by
    have hfilt : ComputableInPolyTime
        (fun p : (List (ℕ × ℕ) × CpHomInstance) × (ℕ × ℕ) =>
          p.1.2.host.distinctVertices.filter fun g =>
            decide (lookupCol p.1.2.host p.1.2.colList g = coreVal p.1.1 p.2.1))
        encIn (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hdvsG ?_
      have hp := ComputableInPolyTime.fst encIn encNat
      have hg := ComputableInPolyTime.snd encIn encNat
      have hhc := (hhost.comp hp).prod (hcol.comp hp)
      exact ComputableInPolyTime.decide_eq'
        (computableInPolyTime_lookupCol.comp (hhc.prod hg)) (hv1.comp hp)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hp := ComputableInPolyTime.fst encIn encNat
    have hg := ComputableInPolyTime.snd encIn encNat
    exact (hmul2.comp hg).prod (hmul2p1.comp (he2.comp hp))
  have hnc : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × CpHomInstance) × (ℕ × ℕ) =>
        (p.1.2.host.distinctVertices.filter fun g =>
          decide (lookupCol p.1.2.host p.1.2.colList g = coreVal p.1.1 p.2.2)).map
          fun g => (2 * g, 2 * p.2.1 + 1))
      encIn (encList encE) := by
    have hfilt : ComputableInPolyTime
        (fun p : (List (ℕ × ℕ) × CpHomInstance) × (ℕ × ℕ) =>
          p.1.2.host.distinctVertices.filter fun g =>
            decide (lookupCol p.1.2.host p.1.2.colList g = coreVal p.1.1 p.2.2))
        encIn (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hdvsG ?_
      have hp := ComputableInPolyTime.fst encIn encNat
      have hg := ComputableInPolyTime.snd encIn encNat
      have hhc := (hhost.comp hp).prod (hcol.comp hp)
      exact ComputableInPolyTime.decide_eq'
        (computableInPolyTime_lookupCol.comp (hhc.prod hg)) (hv2.comp hp)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hp := ComputableInPolyTime.fst encIn encNat
    have hg := ComputableInPolyTime.snd encIn encNat
    exact (hmul2.comp hg).prod (hmul2p1.comp (he1.comp hp))
  have hnn : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × CpHomInstance) × (ℕ × ℕ) => [(2 * p.2.1 + 1, 2 * p.2.2 + 1)])
      encIn (encList encE) :=
    ComputableInPolyTime.cons' ((hmul2p1.comp he1).prod (hmul2p1.comp he2))
      (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.ite hmem1
    (ComputableInPolyTime.ite hmem2 hcc hcn)
    (ComputableInPolyTime.ite hmem2 hnc hnn)

theorem computableInPolyTime_quotientHost :
    ComputableInPolyTime quotientHost
      (encPair (encPair encGraph (encList (encPair encNat encNat))) encCpHomInstance)
      (encPair encGraph encEdgeColHost) := by
  unfold quotientHost
  let encM := encList (encPair encNat encNat)
  let encTM := encPair encGraph encM
  let encIn := encPair encTM encCpHomInstance
  let encE := encPair encNat encNat
  have htm := ComputableInPolyTime.fst encTM encCpHomInstance
  have hx := ComputableInPolyTime.snd encTM encCpHomInstance
  have hT := (ComputableInPolyTime.fst encGraph encM).comp htm
  have hm := (ComputableInPolyTime.snd encGraph encM).comp htm
  have hC := computableInPolyTime_coreVerts.comp hm
  have hces := computableInPolyTime_canonicalEdges.comp hT
  have hhost := encCpHomInstance_host_polyTime hx
  have hmul2 : ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod ComputableInPolyTime.id')
  have hmul2p1 : ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encNat encNat :=
    ComputableInPolyTime.binary_add' hmul2 (ComputableInPolyTime.const 1)
  have hhostVerts : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ)) × CpHomInstance =>
        p.2.host.distinctVertices.map fun g => 2 * g)
      encIn (encList encNat) :=
    (ComputableInPolyTime.map hmul2).comp (Graph.computableInPolyTime_distinctVertices.comp hhost)
  have hnonCoreVerts : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ)) × CpHomInstance =>
        (p.1.1.distinctVertices.filter fun t => !(decide (t ∈ coreVerts p.1.2))).map
          fun t => 2 * t + 1)
      encIn (encList encNat) := by
    have hfilt : ComputableInPolyTime
        (fun p : (Graph × List (ℕ × ℕ)) × CpHomInstance =>
          p.1.1.distinctVertices.filter fun t => !(decide (t ∈ coreVerts p.1.2)))
        encIn (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (Graph.computableInPolyTime_distinctVertices.comp hT) ?_
      have hp := ComputableInPolyTime.fst encIn encNat
      have ht := ComputableInPolyTime.snd encIn encNat
      exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem (hC.comp hp) ht)
    exact (ComputableInPolyTime.map hmul2p1).comp hfilt
  have hverts := ComputableInPolyTime.listAppend' hhostVerts hnonCoreVerts
  have hcolEdges : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ)) × CpHomInstance =>
        (canonicalEdges p.1.1).flatMap fun e =>
          (quotientColorEdges p.1.2 p.2 e).map fun ed => (ed, (canonicalEdges p.1.1).idxOf e))
      encIn (encList (encPair encE encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hces ?_
    let encA := encPair encIn encE
    have hp := ComputableInPolyTime.fst encIn encE
    have he := ComputableInPolyTime.snd encIn encE
    have hqce := computableInPolyTime_quotientColorEdges.comp
      (((hm.comp hp).prod (hx.comp hp)).prod he)
    refine ComputableInPolyTime.mapWithInput hqce ?_
    have ha := ComputableInPolyTime.fst encA encE
    have hed := ComputableInPolyTime.snd encA encE
    have hidx := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.idxOfWithInput (hces.comp (hp.comp ha)) (he.comp ha))
    exact hed.prod hidx
  have hnum := (ComputableInPolyTime.length (enc := encE)).comp hces
  exact hT.prod (encEdgeColHost_mk_polyTime hverts (ComputableInPolyTime.const []) hcolEdges hnum)

end HostDef

/-! ### 2. Quotient Core Specification and Core-Induced Fracture -/

section CoreSpec

/-- Specification of a valid core-substitution map `coreMap : List (ℕ × ℕ)` realizing an
edge-bijective homomorphism `γ : T[C] → Q` on `C = coreVerts coreMap ⊆ V(T)`. -/
structure QuotientCoreSpec (T Q : Graph) (coreMap : List (ℕ × ℕ)) : Prop where
  /-- Core vertex IDs in `coreMap` are duplicate-free. -/
  nodup_fst : (coreVerts coreMap).Nodup
  /-- Every core vertex lies in `V(T)`. -/
  core_sub_T : ∀ t ∈ coreVerts coreMap, t ∈ T.vertices
  /-- Every core image `γ(t)` lies in `V(Q)`. -/
  val_mem_Q : ∀ t ∈ coreVerts coreMap, coreVal coreMap t ∈ Q.vertices
  /-- `γ` preserves adjacency on `T[C]`. -/
  edge_maps : ∀ u v, u ∈ coreVerts coreMap → v ∈ coreVerts coreMap →
    T.toSimpleGraph.Adj u v → Q.toSimpleGraph.Adj (coreVal coreMap u) (coreVal coreMap v)
  /-- `γ` is injective on undirected edges of `T[C]`. -/
  edge_inj : ∀ u₁ v₁ u₂ v₂,
    u₁ ∈ coreVerts coreMap → v₁ ∈ coreVerts coreMap →
    u₂ ∈ coreVerts coreMap → v₂ ∈ coreVerts coreMap →
    T.toSimpleGraph.Adj u₁ v₁ → T.toSimpleGraph.Adj u₂ v₂ →
    ordPair (coreVal coreMap u₁) (coreVal coreMap v₁) =
      ordPair (coreVal coreMap u₂) (coreVal coreMap v₂) →
    ordPair u₁ v₁ = ordPair u₂ v₂
  /-- `γ` is surjective on directed edges of `Q`. -/
  edge_surj : ∀ q₁ q₂, q₁ ∈ Q.vertices → q₂ ∈ Q.vertices → Q.toSimpleGraph.Adj q₁ q₂ →
    ∃ u v, u ∈ coreVerts coreMap ∧ v ∈ coreVerts coreMap ∧
      T.toSimpleGraph.Adj u v ∧ coreVal coreMap u = q₁ ∧ coreVal coreMap v = q₂
  /-- No non-core vertex `z ∈ V(T) \ C` is adjacent to two distinct core vertices with the same
  `γ`-image. -/
  cross_inj : ∀ z y₁ y₂, z ∈ T.vertices → z ∉ coreVerts coreMap →
    y₁ ∈ coreVerts coreMap → y₂ ∈ coreVerts coreMap →
    T.toSimpleGraph.Adj z y₁ → T.toSimpleGraph.Adj z y₂ →
    coreVal coreMap y₁ = coreVal coreMap y₂ → y₁ = y₂
  /-- Every core vertex has at least one neighbour in the core. -/
  core_noIso : ∀ t ∈ coreVerts coreMap, ∃ t' ∈ coreVerts coreMap, T.toSimpleGraph.Adj t t'
  /-- `T` has no isolated vertices. -/
  T_noIso : NoIsolated T.induced

variable {T Q : Graph} {coreMap : List (ℕ × ℕ)}

/-- Unique directed core-edge preimage `(u, v)` of a directed `Q`-edge `(q₁, q₂)`. -/
theorem QuotientCoreSpec.existsUnique_coreEdge (h : QuotientCoreSpec T Q coreMap)
    {q₁ q₂ : {q // q ∈ Q.vertices}} (hadj : Q.induced.Adj q₁ q₂) :
    ∃! p : ℕ × ℕ, p.1 ∈ coreVerts coreMap ∧ p.2 ∈ coreVerts coreMap ∧
      T.toSimpleGraph.Adj p.1 p.2 ∧ coreVal coreMap p.1 = q₁.1 ∧ coreVal coreMap p.2 = q₂.1 := by
  have hQadj : Q.toSimpleGraph.Adj q₁.1 q₂.1 := hadj
  have hqne : q₁.1 ≠ q₂.1 := Q.toSimpleGraph.ne_of_adj hQadj
  obtain ⟨u, v, hu, hv, huv, hcu, hcv⟩ := h.edge_surj q₁.1 q₂.1 q₁.2 q₂.2 hQadj
  refine ⟨(u, v), ⟨hu, hv, huv, hcu, hcv⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv', huv', hcu', hcv'⟩
  have hord : ordPair u' v' = ordPair u v :=
    h.edge_inj u' v' u v hu' hv' hu hv huv' huv (by rw [hcu', hcv', hcu, hcv])
  rcases ordPair_eq_iff.mp hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (hcu'.symm.trans hcv) hqne

/-- For any incident edge `e` at `q` in `Q.induced`, the unique core vertex `t ∈ C` mapped to `q`
that is an endpoint of the unique core-edge preimage of `e`. -/
noncomputable def QuotientCoreSpec.coreEndOfIncident (h : QuotientCoreSpec T Q coreMap)
    (q : {v // v ∈ Q.vertices}) (e : IncidentEdge Q.induced q) : {t // t ∈ coreVerts coreMap} :=
  let other : {v // v ∈ Q.vertices} := (Sym2.mem_iff_exists.mp e.2).choose
  have hother : s(q, other) = e.1.1 := (Sym2.mem_iff_exists.mp e.2).choose_spec.symm
  have hadj : Q.induced.Adj q other := by
    have := e.1.2; rw [← hother] at this; exact this
  ⟨(h.existsUnique_coreEdge hadj).choose.1, (h.existsUnique_coreEdge hadj).choose_spec.1.1⟩

theorem QuotientCoreSpec.coreEndOfIncident_spec (h : QuotientCoreSpec T Q coreMap)
    {q₁ q₂ : {v // v ∈ Q.vertices}} (hadj : Q.induced.Adj q₁ q₂)
    {u v : ℕ} (hu : u ∈ coreVerts coreMap) (hv : v ∈ coreVerts coreMap)
    (huv : T.toSimpleGraph.Adj u v) (hcu : coreVal coreMap u = q₁.1)
    (hcv : coreVal coreMap v = q₂.1) :
    (h.coreEndOfIncident q₁ (incidentEdgeOfAdj hadj)).1 = u := by
  unfold QuotientCoreSpec.coreEndOfIncident
  dsimp only
  let e := incidentEdgeOfAdj hadj
  let other := (Sym2.mem_iff_exists.mp e.2).choose
  have hother : s(q₁, other) = s(q₁, q₂) := (Sym2.mem_iff_exists.mp e.2).choose_spec.symm
  have ho_eq : other = q₂ := by
    have hqne : q₁ ≠ q₂ := Q.induced.ne_of_adj hadj
    rcases Sym2.eq_iff.mp hother with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 hqne
  have hadj' : Q.induced.Adj q₁ other := by
    rw [ho_eq]; exact hadj
  have huniq := (h.existsUnique_coreEdge hadj').choose_spec.2 (u, v)
    ⟨hu, hv, huv, hcu, by rw [ho_eq]; exact hcv⟩
  exact (congrArg Prod.fst huniq).symm

theorem QuotientCoreSpec.coreVal_coreEndOfIncident (h : QuotientCoreSpec T Q coreMap)
    (q : {v // v ∈ Q.vertices}) (e : IncidentEdge Q.induced q) :
    coreVal coreMap (h.coreEndOfIncident q e).1 = q.1 := by
  unfold QuotientCoreSpec.coreEndOfIncident
  dsimp only
  let other := (Sym2.mem_iff_exists.mp e.2).choose
  have hother : s(q, other) = e.1.1 := (Sym2.mem_iff_exists.mp e.2).choose_spec.symm
  have hadj : Q.induced.Adj q other := by have := e.1.2; rw [← hother] at this; exact this
  exact (h.existsUnique_coreEdge hadj).choose_spec.1.2.2.2.1

/-- The fracture `τ` of `Q` induced by the quotient homomorphism `γ : T[C] → Q`: two incident edges
at `q ∈ V(Q)` belong to the same block iff their unique core-edge preimages share the same
`q`-endpoint in `C`. -/
@[expose]
noncomputable def coreFracture (h : QuotientCoreSpec T Q coreMap) : Fracture Q.induced where
  rel q := Setoid.ker (h.coreEndOfIncident q)

/-- Bijection between vertices of `Q ♯ (coreFracture h)` and core vertices `{t // t ∈ C}`. -/
noncomputable def coreFractureEquiv (h : QuotientCoreSpec T Q coreMap) :
    FractureVert Q.induced (coreFracture h) ≃ {t // t ∈ coreVerts coreMap} where
  toFun x := Quotient.lift (h.coreEndOfIncident x.1) (fun _ _ hr => hr) x.2
  invFun t :=
    let t' := (h.core_noIso t.1 t.2).choose
    let ht' := (h.core_noIso t.1 t.2).choose_spec.1
    let hadj := (h.core_noIso t.1 t.2).choose_spec.2
    let q₁ : {v // v ∈ Q.vertices} := ⟨coreVal coreMap t.1, h.val_mem_Q t.1 t.2⟩
    let q₂ : {v // v ∈ Q.vertices} := ⟨coreVal coreMap t', h.val_mem_Q t' ht'⟩
    have hQadj : Q.induced.Adj q₁ q₂ := h.edge_maps t.1 t' t.2 ht' hadj
    ⟨q₁, Quotient.mk ((coreFracture h).rel q₁) (incidentEdgeOfAdj hQadj)⟩
  left_inv := by
    rintro ⟨q, b⟩
    induction b using Quotient.inductionOn with
    | _ e =>
      dsimp only
      let t := h.coreEndOfIncident q e
      have hqt : coreVal coreMap t.1 = q.1 := h.coreVal_coreEndOfIncident q e
      have hqeq : (⟨coreVal coreMap t.1, h.val_mem_Q t.1 t.2⟩ : {v // v ∈ Q.vertices}) = q :=
        Subtype.ext hqt
      refine Sigma.ext hqeq ?_
      have hgen : ∀ (q' : {v // v ∈ Q.vertices}) (he : q' = q)
          (e' : IncidentEdge Q.induced q'),
          h.coreEndOfIncident q' e' = t →
          HEq (Quotient.mk ((coreFracture h).rel q') e')
            (Quotient.mk ((coreFracture h).rel q) e) := by
        rintro _ rfl e' he'
        exact heq_of_eq (Quotient.sound he')
      refine hgen _ hqeq _ ?_
      apply Subtype.ext
      exact h.coreEndOfIncident_spec _ t.2 (h.core_noIso t.1 t.2).choose_spec.1
        (h.core_noIso t.1 t.2).choose_spec.2 rfl rfl
  right_inv := by
    intro t
    dsimp only
    apply Subtype.ext
    exact h.coreEndOfIncident_spec _ t.2 (h.core_noIso t.1 t.2).choose_spec.1
      (h.core_noIso t.1 t.2).choose_spec.2 rfl rfl

theorem coreFractureEquiv_col (h : QuotientCoreSpec T Q coreMap)
    (x : FractureVert Q.induced (coreFracture h)) :
    coreVal coreMap (coreFractureEquiv h x).1 = x.1.1 := by
  rcases x with ⟨q, b⟩
  induction b using Quotient.inductionOn with
  | _ e => exact h.coreVal_coreEndOfIncident q e

theorem coreFractureEquiv_adj_iff (h : QuotientCoreSpec T Q coreMap)
    (x y : FractureVert Q.induced (coreFracture h)) :
    (fractureGraph Q.induced (coreFracture h)).Adj x y ↔
      T.toSimpleGraph.Adj (coreFractureEquiv h x).1 (coreFractureEquiv h y).1 := by
  constructor
  · rintro ⟨hadj, hx, hy⟩
    obtain ⟨u, v, hu, hv, huv, hcu, hcv⟩ :=
      h.edge_surj x.1.1 y.1.1 x.1.2 y.1.2 hadj
    have hux : (coreFractureEquiv h x).1 = u := by
      rw [show x = ⟨x.1, Quotient.mk _ (incidentEdgeOfAdj hadj)⟩ from Sigma.ext rfl (heq_of_eq hx)]
      exact h.coreEndOfIncident_spec hadj hu hv huv hcu hcv
    have hvy : (coreFractureEquiv h y).1 = v := by
      rw [show y = ⟨y.1, Quotient.mk _ (incidentEdgeOfAdj hadj.symm)⟩ from
        Sigma.ext rfl (heq_of_eq hy)]
      exact h.coreEndOfIncident_spec hadj.symm hv hu huv.symm hcv hcu
    rw [hux, hvy]; exact huv
  · intro huv
    set u := coreFractureEquiv h x
    set v := coreFractureEquiv h y
    have hcu : coreVal coreMap u.1 = x.1.1 := coreFractureEquiv_col h x
    have hcv : coreVal coreMap v.1 = y.1.1 := coreFractureEquiv_col h y
    have hQadj : Q.induced.Adj x.1 y.1 := by
      change Q.toSimpleGraph.Adj x.1.1 y.1.1
      rw [← hcu, ← hcv]
      exact h.edge_maps u.1 v.1 u.2 v.2 huv
    refine ⟨hQadj, ?_, ?_⟩
    · rcases x with ⟨qx, bx⟩
      induction bx using Quotient.inductionOn with
      | _ ex =>
        refine Quotient.sound ?_
        change h.coreEndOfIncident qx ex = h.coreEndOfIncident qx (incidentEdgeOfAdj hQadj)
        apply Subtype.ext
        exact (h.coreEndOfIncident_spec hQadj u.2 v.2 huv hcu hcv).symm
    · rcases y with ⟨qy, by_⟩
      induction by_ using Quotient.inductionOn with
      | _ ey =>
        refine Quotient.sound ?_
        change h.coreEndOfIncident qy ey = h.coreEndOfIncident qy (incidentEdgeOfAdj hQadj.symm)
        apply Subtype.ext
        exact (h.coreEndOfIncident_spec hQadj.symm v.2 u.2 huv.symm hcv hcu).symm

/-- If every vertex `q ∈ V(Q)` has at most `B` preimages in `coreVerts coreMap`, then
`(coreFracture h).numBlocks q ≤ B` for every `q`. -/
theorem coreFracture_numBlocks_le (h : QuotientCoreSpec T Q coreMap) {B : ℕ}
    (hpre : ∀ q ∈ Q.vertices,
      ((coreVerts coreMap).filter fun t => decide (coreVal coreMap t = q)).length ≤ B)
    (q : {v // v ∈ Q.vertices}) :
    (coreFracture h).numBlocks q ≤ B := by
  classical
  simp only [Fracture.numBlocks_def]
  let filt := (coreVerts coreMap).filter fun t => decide (coreVal coreMap t = q.1)
  have hnod : filt.Nodup := h.nodup_fst.filter _
  let f : Quotient ((coreFracture h).rel q) → {t // t ∈ filt} := fun b =>
    ⟨(Quotient.lift (h.coreEndOfIncident q) (fun _ _ hr => hr) b).1, by
      induction b using Quotient.inductionOn with
      | _ e =>
        exact List.mem_filter.mpr ⟨(h.coreEndOfIncident q e).2,
          decide_eq_true (h.coreVal_coreEndOfIncident q e)⟩⟩
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ heq
    have hval : (Quotient.lift (h.coreEndOfIncident q) (fun _ _ hr => hr) b₁).1 =
        (Quotient.lift (h.coreEndOfIncident q) (fun _ _ hr => hr) b₂).1 :=
      congrArg (fun z : {t // t ∈ filt} => z.1) heq
    induction b₁ using Quotient.inductionOn with
    | _ e₁ =>
      induction b₂ using Quotient.inductionOn with
      | _ e₂ => exact Quotient.sound (Subtype.ext hval)
  have hcard_le : Nat.card (Quotient ((coreFracture h).rel q)) ≤ Nat.card {t // t ∈ filt} :=
    Nat.card_le_card_of_injective f hf_inj
  have hfilt_card : Nat.card {t // t ∈ filt} = filt.length := by
    rw [Nat.card_eq_fintype_card]
    have e : {t // t ∈ filt} ≃ {t // t ∈ filt.toFinset} :=
      Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
    rw [Fintype.card_congr e, Fintype.card_coe, List.toFinset_card_of_nodup hnod]
  exact (hcard_le.trans_eq hfilt_card).trans (hpre q.1 q.2)

end CoreSpec

/-! ### 3. Structure of `quotientHost`: Vertices, Edges, and Colour-Disjointness -/

section HostProps

variable {T Q : Graph} {coreMap : List (ℕ × ℕ)} {x : CpHomInstance}

theorem quotientHost_mem_vertices_iff (w : ℕ) :
    w ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices ↔
      (∃ g ∈ x.host.vertices, w = 2 * g) ∨
      (∃ t ∈ T.vertices, t ∉ coreVerts coreMap ∧ w = 2 * t + 1) := by
  simp only [quotientHost, EdgeColHost.toGraph_def, List.mem_append, List.mem_map, List.mem_filter,
    Bool.not_eq_true', decide_eq_false_iff_not, Graph.mem_distinctVertices]
  constructor
  · rintro (⟨g, hg, rfl⟩ | ⟨t, ⟨ht, htn⟩, rfl⟩)
    · exact Or.inl ⟨g, hg, rfl⟩
    · exact Or.inr ⟨t, ht, htn, rfl⟩
  · rintro (⟨g, hg, rfl⟩ | ⟨t, ht, htn, rfl⟩)
    · exact Or.inl ⟨g, hg, rfl⟩
    · exact Or.inr ⟨t, ⟨ht, htn⟩, rfl⟩

theorem quotientHost_hasEdgeColor_iff (u v c : ℕ) :
    (quotientHost ((T, coreMap), x)).2.HasEdgeColor u v c ↔
      ∃ e ∈ canonicalEdges T, c = (canonicalEdges T).idxOf e ∧
        ((e.1 ∈ coreVerts coreMap ∧ e.2 ∈ coreVerts coreMap ∧
          ∃ g₁ g₂, g₁ ∈ x.host.vertices ∧ g₂ ∈ x.host.vertices ∧
            x.host.toSimpleGraph.Adj g₁ g₂ ∧
            ordPair (lookupCol x.host x.colList g₁) (lookupCol x.host x.colList g₂) =
              ordPair (coreVal coreMap e.1) (coreVal coreMap e.2) ∧
            u = 2 * g₁ ∧ v = 2 * g₂) ∨
         (e.1 ∈ coreVerts coreMap ∧ e.2 ∉ coreVerts coreMap ∧
          ∃ g ∈ x.host.vertices, lookupCol x.host x.colList g = coreVal coreMap e.1 ∧
            ((u = 2 * g ∧ v = 2 * e.2 + 1) ∨ (u = 2 * e.2 + 1 ∧ v = 2 * g))) ∨
         (e.1 ∉ coreVerts coreMap ∧ e.2 ∈ coreVerts coreMap ∧
          ∃ g ∈ x.host.vertices, lookupCol x.host x.colList g = coreVal coreMap e.2 ∧
            ((u = 2 * g ∧ v = 2 * e.1 + 1) ∨ (u = 2 * e.1 + 1 ∧ v = 2 * g))) ∨
         (e.1 ∉ coreVerts coreMap ∧ e.2 ∉ coreVerts coreMap ∧
          ((u = 2 * e.1 + 1 ∧ v = 2 * e.2 + 1) ∨ (u = 2 * e.2 + 1 ∧ v = 2 * e.1 + 1)))) := by
  simp only [EdgeColHost.HasEdgeColor_def]; unfold quotientHost
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨e, he, ed, hed, heq_ed, rfl⟩ | ⟨e, he, ed, hed, heq_ed, rfl⟩)
    · refine ⟨e, he, rfl, ?_⟩
      unfold quotientColorEdges at hed
      by_cases h1 : e.1 ∈ coreVerts coreMap <;> by_cases h2 : e.2 ∈ coreVerts coreMap
      · simp only [h1, h2, decide_true, ↓reduceIte, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hed
        rcases hed with ⟨g, ⟨hg, hcol⟩, rfl⟩
        rw [mem_canonicalEdges_iff] at hg
        exact Or.inl ⟨h1, h2, g.1, g.2, hg.2.1, hg.2.2.1, hg.2.2.2, hcol,
          (congrArg Prod.fst heq_ed).symm, (congrArg Prod.snd heq_ed).symm⟩
      · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          List.mem_map, List.mem_filter, decide_eq_true_eq, Graph.mem_distinctVertices] at hed
        rcases hed with ⟨g, ⟨hg, hcol⟩, rfl⟩
        exact Or.inr (Or.inl ⟨h1, h2, g, hg, hcol,
          Or.inl ⟨(congrArg Prod.fst heq_ed).symm, (congrArg Prod.snd heq_ed).symm⟩⟩)
      · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          List.mem_map, List.mem_filter, decide_eq_true_eq, Graph.mem_distinctVertices] at hed
        rcases hed with ⟨g, ⟨hg, hcol⟩, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨h1, h2, g, hg, hcol,
          Or.inl ⟨(congrArg Prod.fst heq_ed).symm, (congrArg Prod.snd heq_ed).symm⟩⟩))
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hed
        rw [hed] at heq_ed
        exact Or.inr (Or.inr (Or.inr ⟨h1, h2,
          Or.inl ⟨(congrArg Prod.fst heq_ed).symm, (congrArg Prod.snd heq_ed).symm⟩⟩))
    · refine ⟨e, he, rfl, ?_⟩
      unfold quotientColorEdges at hed
      by_cases h1 : e.1 ∈ coreVerts coreMap <;> by_cases h2 : e.2 ∈ coreVerts coreMap
      · simp only [h1, h2, decide_true, ↓reduceIte, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hed
        rcases hed with ⟨g, ⟨hg, hcol⟩, rfl⟩
        rw [mem_canonicalEdges_iff] at hg
        have hcol' : ordPair (lookupCol x.host x.colList g.2) (lookupCol x.host x.colList g.1) =
            ordPair (coreVal coreMap e.1) (coreVal coreMap e.2) := by
          rw [ordPair_comm]; exact hcol
        exact Or.inl ⟨h1, h2, g.2, g.1, hg.2.2.1, hg.2.1, hg.2.2.2.symm, hcol',
          (congrArg Prod.snd heq_ed).symm, (congrArg Prod.fst heq_ed).symm⟩
      · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          List.mem_map, List.mem_filter, decide_eq_true_eq, Graph.mem_distinctVertices] at hed
        rcases hed with ⟨g, ⟨hg, hcol⟩, rfl⟩
        exact Or.inr (Or.inl ⟨h1, h2, g, hg, hcol,
          Or.inr ⟨(congrArg Prod.snd heq_ed).symm, (congrArg Prod.fst heq_ed).symm⟩⟩)
      · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          List.mem_map, List.mem_filter, decide_eq_true_eq, Graph.mem_distinctVertices] at hed
        rcases hed with ⟨g, ⟨hg, hcol⟩, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨h1, h2, g, hg, hcol,
          Or.inr ⟨(congrArg Prod.snd heq_ed).symm, (congrArg Prod.fst heq_ed).symm⟩⟩))
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hed
        rw [hed] at heq_ed
        exact Or.inr (Or.inr (Or.inr ⟨h1, h2,
          Or.inr ⟨(congrArg Prod.snd heq_ed).symm, (congrArg Prod.fst heq_ed).symm⟩⟩))
  · rintro ⟨e, he, rfl, hcase⟩
    rcases hcase with
      ⟨h1, h2, g₁, g₂, hg₁, hg₂, hadj, hcol, rfl, rfl⟩ |
      ⟨h1, h2, g, hg, hcol, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h1, h2, g, hg, hcol, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hne : g₁ ≠ g₂ := x.host.toSimpleGraph.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inl ⟨e, he, (2 * g₁, 2 * g₂), ?_, rfl, rfl⟩
        unfold quotientColorEdges
        simp only [h1, h2, decide_true, ↓reduceIte, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨(g₁, g₂), ⟨(mem_canonicalEdges_iff _ _).mpr ⟨hlt, hg₁, hg₂, hadj⟩, hcol⟩, rfl⟩
      · refine Or.inr ⟨e, he, (2 * g₂, 2 * g₁), ?_, rfl, rfl⟩
        unfold quotientColorEdges
        simp only [h1, h2, decide_true, ↓reduceIte, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨(g₂, g₁), ⟨(mem_canonicalEdges_iff _ _).mpr ⟨hgt, hg₂, hg₁, hadj.symm⟩,
          by rw [ordPair_comm]; exact hcol⟩, rfl⟩
    · refine Or.inl ⟨e, he, (2 * g, 2 * e.2 + 1), ?_, rfl, rfl⟩
      unfold quotientColorEdges
      simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.mem_map,
        List.mem_filter, decide_eq_true_eq, Graph.mem_distinctVertices]
      exact ⟨g, ⟨hg, hcol⟩, rfl⟩
    · refine Or.inr ⟨e, he, (2 * g, 2 * e.2 + 1), ?_, rfl, rfl⟩
      unfold quotientColorEdges
      simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.mem_map,
        List.mem_filter, decide_eq_true_eq, Graph.mem_distinctVertices]
      exact ⟨g, ⟨hg, hcol⟩, rfl⟩
    · refine Or.inl ⟨e, he, (2 * g, 2 * e.1 + 1), ?_, rfl, rfl⟩
      unfold quotientColorEdges
      simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.mem_map,
        List.mem_filter, decide_eq_true_eq, Graph.mem_distinctVertices]
      exact ⟨g, ⟨hg, hcol⟩, rfl⟩
    · refine Or.inr ⟨e, he, (2 * g, 2 * e.1 + 1), ?_, rfl, rfl⟩
      unfold quotientColorEdges
      simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.mem_map,
        List.mem_filter, decide_eq_true_eq, Graph.mem_distinctVertices]
      exact ⟨g, ⟨hg, hcol⟩, rfl⟩
    · refine Or.inl ⟨e, he, (2 * e.1 + 1, 2 * e.2 + 1), ?_, rfl, rfl⟩
      unfold quotientColorEdges
      simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
    · refine Or.inr ⟨e, he, (2 * e.1 + 1, 2 * e.2 + 1), ?_, rfl, rfl⟩
      unfold quotientColorEdges
      simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]

theorem quotientHost_isColorDisjoint (hspec : QuotientCoreSpec T Q coreMap) :
    (quotientHost ((T, coreMap), x)).2.IsColorDisjoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro ec hec
    simp only [quotientHost, List.mem_flatMap, List.mem_map] at hec
    rcases hec with ⟨e, he, _, _, rfl⟩
    exact List.idxOf_lt_length_of_mem he
  · intro _ _ _ _; simp [quotientHost]
  · intro u v c₁ c₂ h1 h2
    rw [quotientHost_hasEdgeColor_iff] at h1 h2
    rcases h1 with ⟨e₁, he₁, rfl, hc1⟩
    rcases h2 with ⟨e₂, he₂, rfl, hc2⟩
    have hme₁ := (mem_canonicalEdges_iff T e₁).mp he₁
    have hme₂ := (mem_canonicalEdges_iff T e₂).mp he₂
    have hlt₁ := hme₁.1
    have hlt₂ := hme₂.1
    have hord_eq : ordPair e₁.1 e₁.2 = ordPair e₂.1 e₂.2 → e₁ = e₂ := fun ho => by
      rcases ordPair_eq_iff.mp ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · omega
    have heeq : e₁ = e₂ := by
      rcases hc1 with
        ⟨ha1, hb1, g₁, g₂, _, _, _, hcol1, hu1, hv1⟩ |
        ⟨ha1, hb1, g, _, hcol1, ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩⟩ |
        ⟨ha1, hb1, g, _, hcol1, ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩⟩ |
        ⟨ha1, hb1, ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩⟩ <;>
      rcases hc2 with
        ⟨ha2, hb2, g₁', g₂', _, _, _, hcol2, hu2, hv2⟩ |
        ⟨ha2, hb2, g', _, hcol2, ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩⟩ |
        ⟨ha2, hb2, g', _, hcol2, ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩⟩ |
        ⟨ha2, hb2, ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩⟩ <;>
      try omega
      · have : g₁ = g₁' ∧ g₂ = g₂' := ⟨by omega, by omega⟩
        rcases this with ⟨rfl, rfl⟩
        exact hord_eq (hspec.edge_inj e₁.1 e₁.2 e₂.1 e₂.2 ha1 hb1 ha2 hb2 hme₁.2.2.2 hme₂.2.2.2
          (hcol1.symm.trans hcol2))
      · have hg : g = g' := by omega
        have hz : e₁.2 = e₂.2 := by omega
        subst hg
        have hy : e₁.1 = e₂.1 := hspec.cross_inj e₁.2 e₁.1 e₂.1 hme₁.2.2.1 hb1 ha1 ha2
          hme₁.2.2.2.symm (hz ▸ hme₂.2.2.2.symm) (hcol1.symm.trans hcol2)
        exact Prod.ext hy hz
      · have hg : g = g' := by omega
        have hz : e₁.2 = e₂.1 := by omega
        subst hg
        have hy : e₁.1 = e₂.2 := hspec.cross_inj e₁.2 e₁.1 e₂.2 hme₁.2.2.1 hb1 ha1 hb2
          hme₁.2.2.2.symm (hz ▸ hme₂.2.2.2) (hcol1.symm.trans hcol2)
        exact hord_eq (ordPair_eq_iff.mpr (Or.inr ⟨hy, hz⟩))
      · have hg : g = g' := by omega
        have hz : e₁.2 = e₂.2 := by omega
        subst hg
        have hy : e₁.1 = e₂.1 := hspec.cross_inj e₁.2 e₁.1 e₂.1 hme₁.2.2.1 hb1 ha1 ha2
          hme₁.2.2.2.symm (hz ▸ hme₂.2.2.2.symm) (hcol1.symm.trans hcol2)
        exact Prod.ext hy hz
      · have hg : g = g' := by omega
        have hz : e₁.2 = e₂.1 := by omega
        subst hg
        have hy : e₁.1 = e₂.2 := hspec.cross_inj e₁.2 e₁.1 e₂.2 hme₁.2.2.1 hb1 ha1 hb2
          hme₁.2.2.2.symm (hz ▸ hme₂.2.2.2) (hcol1.symm.trans hcol2)
        exact hord_eq (ordPair_eq_iff.mpr (Or.inr ⟨hy, hz⟩))
      · have hg : g = g' := by omega
        have hz : e₁.1 = e₂.2 := by omega
        subst hg
        have hy : e₁.2 = e₂.1 := hspec.cross_inj e₁.1 e₁.2 e₂.1 hme₁.2.1 ha1 hb1 ha2
          hme₁.2.2.2 (hz ▸ hme₂.2.2.2.symm) (hcol1.symm.trans hcol2)
        exact hord_eq (ordPair_eq_iff.mpr (Or.inr ⟨hz, hy⟩))
      · have hg : g = g' := by omega
        have hz : e₁.1 = e₂.1 := by omega
        subst hg
        have hy : e₁.2 = e₂.2 := hspec.cross_inj e₁.1 e₁.2 e₂.2 hme₁.2.1 ha1 hb1 hb2
          hme₁.2.2.2 (hz ▸ hme₂.2.2.2) (hcol1.symm.trans hcol2)
        exact Prod.ext hz hy
      · have hg : g = g' := by omega
        have hz : e₁.1 = e₂.2 := by omega
        subst hg
        have hy : e₁.2 = e₂.1 := hspec.cross_inj e₁.1 e₁.2 e₂.1 hme₁.2.1 ha1 hb1 ha2
          hme₁.2.2.2 (hz ▸ hme₂.2.2.2.symm) (hcol1.symm.trans hcol2)
        exact hord_eq (ordPair_eq_iff.mpr (Or.inr ⟨hz, hy⟩))
      · have hg : g = g' := by omega
        have hz : e₁.1 = e₂.1 := by omega
        subst hg
        have hy : e₁.2 = e₂.2 := hspec.cross_inj e₁.1 e₁.2 e₂.2 hme₁.2.1 ha1 hb1 hb2
          hme₁.2.2.2 (hz ▸ hme₂.2.2.2) (hcol1.symm.trans hcol2)
        exact Prod.ext hz hy
      · exact Prod.ext (by omega) (by omega)
      · exact Prod.ext (by omega) (by omega)
    rw [heeq]

end HostProps

/-! ### 4. Forward Map `ColEmb(Q ♯ τ, G) ↪ Rainbow(T → Ĝ)` -/

section ForwardMap

variable {T Q : Graph} {coreMap : List (ℕ × ℕ)} {x : CpHomInstance}

/-- Clean transport helper for adjacency of a `ColEmb` under `hpat : x.pattern = Q`. -/
theorem colEmb_map_adj_host {ρ : Fracture Q.induced} {hx : x.IsValidSurjective}
    {hpat : x.pattern = Q}
    (φ : ColEmb (canonicalCol Q.induced ρ)
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}))
    {b₁ b₂ : FractureVert Q.induced ρ}
    (hadj : (fractureGraph Q.induced ρ).Adj b₁ b₂) :
    x.host.toSimpleGraph.Adj (φ.toHom b₁).1 (φ.toHom b₂).1 := by
  subst hpat
  exact φ.toHom.map_rel hadj

/-- Clean transport helper for colour of a `ColEmb` under `hpat : x.pattern = Q`. -/
theorem colEmb_col_val_host {ρ : Fracture Q.induced} {hx : x.IsValidSurjective}
    {hpat : x.pattern = Q}
    (φ : ColEmb (canonicalCol Q.induced ρ)
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}))
    (b : FractureVert Q.induced ρ) :
    lookupCol x.host x.colList (φ.toHom b).1 = b.1.1 := by
  subst hpat
  exact congrArg Subtype.val (φ.col_comp b)

/-- Vertex embedding `T → Ĝ` induced by `φ : ColEmb (Q ♯ τ, c_τ) (G, c)`. -/
@[expose]
noncomputable def quotientForwardVert (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (φ : ColEmb (canonicalCol Q.induced (coreFracture hspec))
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}))
    (t : {v // v ∈ T.vertices}) :
    {w // w ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices} :=
  if ht : t.1 ∈ coreVerts coreMap then
    let g := φ.toHom ((coreFractureEquiv hspec).symm ⟨t.1, ht⟩)
    ⟨2 * g.1, (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨g.1, g.2, rfl⟩)⟩
  else
    ⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff _).mpr (Or.inr ⟨t.1, t.2, ht, rfl⟩)⟩

theorem quotientForwardVert_def (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (φ : ColEmb (canonicalCol Q.induced (coreFracture hspec))
    (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}))
    (t : {v // v ∈ T.vertices}) :
    quotientForwardVert hspec hx hpat φ t = (
      if ht : t.1 ∈ coreVerts coreMap then
        let g := φ.toHom ((coreFractureEquiv hspec).symm ⟨t.1, ht⟩)
        ⟨2 * g.1, (quotientHost_mem_vertices_iff _).mpr (Or.inl ⟨g.1, g.2, rfl⟩)⟩
      else
        ⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff _).mpr (Or.inr ⟨t.1, t.2, ht, rfl⟩)⟩) := rfl

theorem quotientForwardVert_injective (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (φ : ColEmb (canonicalCol Q.induced (coreFracture hspec))
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices})) :
    Function.Injective (quotientForwardVert hspec hx hpat φ) := by
  intro t₁ t₂ heq
  have hval := congrArg Subtype.val heq
  unfold quotientForwardVert at hval
  by_cases h1 : t₁.1 ∈ coreVerts coreMap <;> by_cases h2 : t₂.1 ∈ coreVerts coreMap
  · simp only [h1, h2, ↓reduceDIte] at hval
    have hg : φ.toHom ((coreFractureEquiv hspec).symm ⟨t₁.1, h1⟩) =
        φ.toHom ((coreFractureEquiv hspec).symm ⟨t₂.1, h2⟩) := Subtype.ext (by omega)
    have hb := (coreFractureEquiv hspec).symm.injective (φ.injective hg)
    have hval' : t₁.1 = t₂.1 :=
      congrArg (fun z : {t // t ∈ coreVerts coreMap} => z.1) hb
    exact Subtype.ext hval'
  · simp only [h1, h2, ↓reduceDIte] at hval; omega
  · simp only [h1, h2, ↓reduceDIte] at hval; omega
  · simp only [h1, h2, ↓reduceDIte] at hval
    exact Subtype.ext (by omega)

theorem quotientForwardVert_col_core (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (φ : ColEmb (canonicalCol Q.induced (coreFracture hspec))
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}))
    {t : ℕ} (ht : t ∈ coreVerts coreMap) :
    lookupCol x.host x.colList (φ.toHom ((coreFractureEquiv hspec).symm ⟨t, ht⟩)).1 =
      coreVal coreMap t := by
  rw [colEmb_col_val_host φ]
  have h2 := coreFractureEquiv_col hspec ((coreFractureEquiv hspec).symm ⟨t, ht⟩)
  rw [(coreFractureEquiv hspec).apply_symm_apply] at h2
  exact h2.symm

theorem quotientForwardVert_hasEdgeColor (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (φ : ColEmb (canonicalCol Q.induced (coreFracture hspec))
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}))
    {t₁ t₂ : {v // v ∈ T.vertices}} (hadj : T.induced.Adj t₁ t₂) :
    (quotientHost ((T, coreMap), x)).2.HasEdgeColor
      (quotientForwardVert hspec hx hpat φ t₁).1
      (quotientForwardVert hspec hx hpat φ t₂).1
      ((canonicalEdges T).idxOf (ordPair t₁.1 t₂.1)) := by
  have hTadj : T.toSimpleGraph.Adj t₁.1 t₂.1 := hadj
  have hne : t₁.1 ≠ t₂.1 := T.toSimpleGraph.ne_of_adj hTadj
  have he_mem : ordPair t₁.1 t₂.1 ∈ canonicalEdges T :=
    (mem_canonicalEdges_iff T _).mpr ⟨ordPair_fst_lt_snd hne, by
      simp only [ordPair_def]; split_ifs <;> [exact t₁.2; exact t₂.2], by
      simp only [ordPair_def]; split_ifs <;> [exact t₂.2; exact t₁.2], by
      simp only [ordPair_def]; split_ifs <;> [exact hTadj; exact hTadj.symm]⟩
  rw [quotientHost_hasEdgeColor_iff]
  refine ⟨ordPair t₁.1 t₂.1, he_mem, rfl, ?_⟩
  by_cases h1 : t₁.1 ∈ coreVerts coreMap <;> by_cases h2 : t₂.1 ∈ coreVerts coreMap
  · refine Or.inl ?_
    have hfadj : (fractureGraph Q.induced (coreFracture hspec)).Adj
        ((coreFractureEquiv hspec).symm ⟨t₁.1, h1⟩)
        ((coreFractureEquiv hspec).symm ⟨t₂.1, h2⟩) := by
      rw [coreFractureEquiv_adj_iff]
      simp only [Equiv.apply_symm_apply]
      exact hTadj
    have hGadj := colEmb_map_adj_host φ hfadj
    have hc1 := quotientForwardVert_col_core hspec hx hpat φ h1
    have hc2 := quotientForwardVert_col_core hspec hx hpat φ h2
    refine ⟨?_, ?_, _, _, (φ.toHom _).2, (φ.toHom _).2, hGadj, ?_, ?_, ?_⟩
    · simp only [ordPair_def]; split_ifs <;> assumption
    · simp only [ordPair_def]; split_ifs <;> assumption
    · rw [hc1, hc2]
      by_cases hlt : t₁.1 < t₂.1
      · simp [ordPair_def, hlt]
      · simp only [ordPair_def, hlt, ↓reduceIte]
        exact ordPair_comm _ _
    · simp [quotientForwardVert, h1]
    · simp [quotientForwardVert, h2]
  · by_cases hlt : t₁.1 < t₂.1
    · have hop : ordPair t₁.1 t₂.1 = (t₁.1, t₂.1) := by simp [ordPair_def, hlt]
      rw [hop]
      refine Or.inr (Or.inl ⟨h1, h2, _, (φ.toHom _).2,
        quotientForwardVert_col_core hspec hx hpat φ h1, Or.inl ?_⟩)
      simp [quotientForwardVert, h1, h2]
    · have hop : ordPair t₁.1 t₂.1 = (t₂.1, t₁.1) := by simp [ordPair_def, hlt]
      rw [hop]
      refine Or.inr (Or.inr (Or.inl ⟨h2, h1, _, (φ.toHom _).2,
        quotientForwardVert_col_core hspec hx hpat φ h1, Or.inl ?_⟩))
      simp [quotientForwardVert, h1, h2]
  · by_cases hlt : t₁.1 < t₂.1
    · have hop : ordPair t₁.1 t₂.1 = (t₁.1, t₂.1) := by simp [ordPair_def, hlt]
      rw [hop]
      refine Or.inr (Or.inr (Or.inl ⟨h1, h2, _, (φ.toHom _).2,
        quotientForwardVert_col_core hspec hx hpat φ h2, Or.inr ?_⟩))
      simp [quotientForwardVert, h1, h2]
    · have hop : ordPair t₁.1 t₂.1 = (t₂.1, t₁.1) := by simp [ordPair_def, hlt]
      rw [hop]
      refine Or.inr (Or.inl ⟨h2, h1, _, (φ.toHom _).2,
        quotientForwardVert_col_core hspec hx hpat φ h2, Or.inr ?_⟩)
      simp [quotientForwardVert, h1, h2]
  · refine Or.inr (Or.inr (Or.inr ?_))
    by_cases hlt : t₁.1 < t₂.1
    · have hop : ordPair t₁.1 t₂.1 = (t₁.1, t₂.1) := by simp [ordPair_def, hlt]
      rw [hop]; exact ⟨h1, h2, Or.inl (by simp [quotientForwardVert, h1, h2])⟩
    · have hop : ordPair t₁.1 t₂.1 = (t₂.1, t₁.1) := by simp [ordPair_def, hlt]
      rw [hop]; exact ⟨h2, h1, Or.inr (by simp [quotientForwardVert, h1, h2])⟩

/-- Forward map from colour-preserving embeddings `ColEmb (Q ♯ τ, c_τ) (G, c)` into rainbow
`T`-copies in `quotientHost ((T, coreMap), x)`. -/
noncomputable def quotientForwardMap (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (φ : ColEmb (canonicalCol Q.induced (coreFracture hspec))
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices})) :
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph //
      Nonempty (S.coe ≃g T.induced) ∧ (quotientHost ((T, coreMap), x)).2.IsRainbow S} := by
  let H := (quotientHost ((T, coreMap), x)).2
  let f := quotientForwardVert hspec hx hpat φ
  have hf_inj := quotientForwardVert_injective hspec hx hpat φ
  have hf_adj : ∀ {t₁ t₂}, T.induced.Adj t₁ t₂ → H.toGraph.induced.Adj (f t₁) (f t₂) := by
    intro t₁ t₂ hadj
    have hcol := quotientForwardVert_hasEdgeColor hspec hx hpat φ hadj
    have hne : (f t₁).1 ≠ (f t₂).1 := fun h =>
      T.induced.ne_of_adj hadj (hf_inj (Subtype.ext h))
    refine ⟨hne, ?_⟩
    rcases hcol with h | h
    · exact Or.inl (List.mem_append_right _
        (List.mem_map.mpr ⟨(((f t₁).1, (f t₂).1), _), h, rfl⟩))
    · exact Or.inr (List.mem_append_right _
        (List.mem_map.mpr ⟨(((f t₂).1, (f t₁).1), _), h, rfl⟩))
  let S : H.toGraph.induced.Subgraph :=
    { verts := Set.range f
      Adj := fun u v => ∃ t₁ t₂, T.induced.Adj t₁ t₂ ∧ f t₁ = u ∧ f t₂ = v
      adj_sub := by rintro _ _ ⟨t₁, t₂, hadj, rfl, rfl⟩; exact hf_adj hadj
      edge_vert := by rintro _ _ ⟨t₁, _, _, rfl, _⟩; exact ⟨t₁, rfl⟩
      symm := ⟨by rintro _ _ ⟨t₁, t₂, hadj, rfl, rfl⟩; exact ⟨t₂, t₁, hadj.symm, rfl, rfl⟩⟩ }
  have hiso : Nonempty (S.coe ≃g T.induced) := ⟨{
    toFun := fun w => (w.2 : ∃ t, f t = w.1).choose
    invFun := fun t => ⟨f t, ⟨t, rfl⟩⟩
    left_inv := fun w => Subtype.ext (w.2 : ∃ t, f t = w.1).choose_spec
    right_inv := fun t => hf_inj (⟨t, rfl⟩ : ∃ t', f t' = f t).choose_spec
    map_rel_iff' := by
      intro w₁ w₂
      dsimp only [Equiv.coe_fn_mk]
      constructor
      · intro h
        exact ⟨(w₁.2 : ∃ t, f t = w₁.1).choose, (w₂.2 : ∃ t, f t = w₂.1).choose, h,
          (w₁.2 : ∃ t, f t = w₁.1).choose_spec, (w₂.2 : ∃ t, f t = w₂.1).choose_spec⟩
      · rintro ⟨t₁, t₂, hadj, h1, h2⟩
        have e1 : t₁ = (w₁.2 : ∃ t, f t = w₁.1).choose :=
          hf_inj (h1.trans (w₁.2 : ∃ t, f t = w₁.1).choose_spec.symm)
        have e2 : t₂ = (w₂.2 : ∃ t, f t = w₂.1).choose :=
          hf_inj (h2.trans (w₂.2 : ∃ t, f t = w₂.1).choose_spec.symm)
        rw [← e1, ← e2]; exact hadj }⟩
  have hrain : H.IsRainbow S := by
    intro c
    have hc' : c.1 < (canonicalEdges T).length := c.2
    set e := (canonicalEdges T)[c.1]'hc'
    have hme := (mem_canonicalEdges_iff T e).mp (List.getElem_mem hc')
    let t₁ : {v // v ∈ T.vertices} := ⟨e.1, hme.2.1⟩
    let t₂ : {v // v ∈ T.vertices} := ⟨e.2, hme.2.2.1⟩
    have htadj : T.induced.Adj t₁ t₂ := hme.2.2.2
    have hord_e : ordPair t₁.1 t₂.1 = e := by simp only [ordPair_def]; simp [t₁, t₂, hme.1]
    have hidx_e : (canonicalEdges T).idxOf e = c.1 :=
      List.Nodup.idxOf_getElem (canonicalEdges_nodup T) c.1 hc'
    refine ⟨f t₁, f t₂, ⟨t₁, t₂, htadj, rfl, rfl⟩, ?_⟩
    have hcol := quotientForwardVert_hasEdgeColor hspec hx hpat φ htadj
    rwa [hord_e, hidx_e] at hcol
  exact ⟨S, hiso, hrain⟩

theorem quotientForwardMap_injective (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q) :
    Function.Injective (quotientForwardMap hspec hx hpat) := by
  intro φ₁ φ₂ heq
  have hS := congrArg Subtype.val heq
  have hdisj := quotientHost_isColorDisjoint (x := x) hspec
  have hcore : ∀ (t : {t // t ∈ coreVerts coreMap}),
      φ₁.toHom ((coreFractureEquiv hspec).symm t) =
      φ₂.toHom ((coreFractureEquiv hspec).symm t) := by
    intro t
    obtain ⟨t', ht', hadj⟩ := hspec.core_noIso t.1 t.2
    let u : {v // v ∈ T.vertices} := ⟨t.1, hspec.core_sub_T t.1 t.2⟩
    let v : {v // v ∈ T.vertices} := ⟨t', hspec.core_sub_T t' ht'⟩
    have huv : T.induced.Adj u v := hadj
    have h1_adj : (quotientForwardMap hspec hx hpat φ₁).1.Adj
        (quotientForwardVert hspec hx hpat φ₁ u)
        (quotientForwardVert hspec hx hpat φ₁ v) := ⟨u, v, huv, rfl, rfl⟩
    rw [hS] at h1_adj
    rcases h1_adj with ⟨u', v', huv', hu', hv'⟩
    have hc1 := quotientForwardVert_hasEdgeColor hspec hx hpat φ₁ huv
    have hc2 := quotientForwardVert_hasEdgeColor hspec hx hpat φ₂ huv'
    rw [← hu', ← hv'] at hc1
    have hidx_eq : (canonicalEdges T).idxOf (ordPair u.1 v.1) =
        (canonicalEdges T).idxOf (ordPair u'.1 v'.1) := hdisj.2.2 _ _ _ _ hc1 hc2
    have hmem1 : ordPair u.1 v.1 ∈ canonicalEdges T := by
      have hne : u.1 ≠ v.1 := T.toSimpleGraph.ne_of_adj hadj
      refine (mem_canonicalEdges_iff T _).mpr ⟨ordPair_fst_lt_snd hne, ?_, ?_, ?_⟩
      · simp only [ordPair_def]; split_ifs <;> [exact u.2; exact v.2]
      · simp only [ordPair_def]; split_ifs <;> [exact v.2; exact u.2]
      · simp only [ordPair_def]; split_ifs <;> [exact hadj; exact hadj.symm]
    have hmem2 : ordPair u'.1 v'.1 ∈ canonicalEdges T := by
      have hne : u'.1 ≠ v'.1 := T.toSimpleGraph.ne_of_adj huv'
      refine (mem_canonicalEdges_iff T _).mpr ⟨ordPair_fst_lt_snd hne, ?_, ?_, ?_⟩
      · simp only [ordPair_def]; split_ifs <;> [exact u'.2; exact v'.2]
      · simp only [ordPair_def]; split_ifs <;> [exact v'.2; exact u'.2]
      · simp only [ordPair_def]; split_ifs <;> [exact huv'; exact huv'.symm]
    have hord_eq : ordPair u.1 v.1 = ordPair u'.1 v'.1 := by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem1)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem2)
      rw [← h1, ← h2]; congr 1
    have hqne : coreVal coreMap u.1 ≠ coreVal coreMap v.1 :=
      Q.toSimpleGraph.ne_of_adj (hspec.edge_maps u.1 v.1 t.2 ht' hadj)
    rcases ordPair_eq_iff.mp hord_eq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hu'_eq : u' = u := Subtype.ext h1.symm
      subst hu'_eq
      have hv_eq := congrArg Subtype.val hu'
      simp only [quotientForwardVert, u, t.2, ↓reduceDIte, Subtype.eta] at hv_eq
      exact Subtype.ext (by omega)
    · exfalso
      have hu'_eq : u' = v := Subtype.ext h2.symm
      subst hu'_eq
      have hv_eq := congrArg Subtype.val hu'
      simp only [quotientForwardVert, u, v, t.2, ht', ↓reduceDIte, Subtype.eta] at hv_eq
      have hg_eq : (φ₂.toHom ((coreFractureEquiv hspec).symm ⟨t', ht'⟩)).1 =
          (φ₁.toHom ((coreFractureEquiv hspec).symm t)).1 := by omega
      have hcol_eq : lookupCol x.host x.colList
            (φ₂.toHom ((coreFractureEquiv hspec).symm ⟨t', ht'⟩)).1 =
          lookupCol x.host x.colList
            (φ₁.toHom ((coreFractureEquiv hspec).symm t)).1 := congrArg _ hg_eq
      rw [quotientForwardVert_col_core hspec hx hpat φ₂ ht',
        quotientForwardVert_col_core hspec hx hpat φ₁ t.2] at hcol_eq
      exact hqne hcol_eq.symm
  ext b
  have hb := hcore (coreFractureEquiv hspec b)
  rw [(coreFractureEquiv hspec).symm_apply_apply] at hb
  exact congrArg Subtype.val hb

theorem quotientForwardMap_adj_iff (hspec : QuotientCoreSpec T Q coreMap)
    (hx : x.IsValidSurjective) (hpat : x.pattern = Q)
    (φ : ColEmb (canonicalCol Q.induced (coreFracture hspec))
      (hpat ▸ x.toQColoured hx : QColouredGraph Q.induced {v // v ∈ x.host.vertices}))
    (u v : {w // w ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) :
    (quotientForwardMap hspec hx hpat φ).1.Adj u v ↔
      ∃ t₁ t₂ : {w // w ∈ T.vertices}, T.induced.Adj t₁ t₂ ∧
        quotientForwardVert hspec hx hpat φ t₁ = u ∧
        quotientForwardVert hspec hx hpat φ t₂ = v :=
  Iff.rfl

end ForwardMap

end Papers.arxiv_2301_01696
