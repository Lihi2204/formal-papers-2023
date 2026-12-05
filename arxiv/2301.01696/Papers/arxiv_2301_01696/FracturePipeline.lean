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

public import Papers.arxiv_2301_01696.FractureReduction
public import Papers.arxiv_2301_01696.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Computability.Primrec.List

/-!
# Unified Fracture-to-Subgraph Reduction Pipeline

This file provides the complete polynomial-time infrastructure turning any combinatorial gadget
implementing a 2-block fracture `Q ♯ τ` into a non-adaptive XOR parameterised Turing reduction
`⊕cp-Hom(𝒬) ≤^{fpt}_T ⊕Sub(ℋ)`:

1. Polynomial-time certificates for `lookupCol`, `graphNbrs`, `nonFirstPairs`, and
   `concreteFiberProduct`.
2. Colour-class parity padding `padColorClasses`, which appends isolated vertices to force every
   colour class to have odd (or even) cardinality while preserving `#ColEmb((Q ♯ τ) → G)` for every
   fracture `Q ♯ τ` with no isolated vertices.
3. Edge-coloured host graphs (`EdgeColHost`) and mod-2 inclusion–exclusion over edge-colour
   subsets, isolating rainbow subgraph copies.
4. Master theorem `parityCpHom_fptQueryList_paritySub_of_fractureGadget`, used uniformly by all
   five gadget reductions in Sections 3.1, 3.2, 4.1, 4.2, and 4.3.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Polynomial-Time Certificates for Concrete Fiber Products -/

section FiberProductPolyTime

theorem computableInPolyTime_lookupCol :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => lookupCol p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encNat := by
  simp only [lookupCol_def]
  let encGL := encPair encGraph (encList encNat)
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp
    (ComputableInPolyTime.fst encGL encNat)
  have hcol := (ComputableInPolyTime.snd encGraph (encList encNat)).comp
    (ComputableInPolyTime.fst encGL encNat)
  have hv := ComputableInPolyTime.snd encGL encNat
  have hidx := ComputableInPolyTime.idxOfWithInput (encGraph_vertices_polyTime hG) hv
  exact (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hcol.prod hidx)

theorem computableInPolyTime_graphNbrs :
    ComputableInPolyTime (fun p : Graph × ℕ => graphNbrs p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  simp only [graphNbrs_def]
  let encP := encPair encGraph encNat
  have hQ := ComputableInPolyTime.fst encGraph encNat
  have hv := ComputableInPolyTime.snd encGraph encNat
  have hvs := Graph.computableInPolyTime_distinctVertices.comp hQ
  refine ComputableInPolyTime.filterWithInput hvs ?_
  have hp := ComputableInPolyTime.fst encP encNat
  have hw := ComputableInPolyTime.snd encP encNat
  have hQ' := hQ.comp hp
  have hv' := hv.comp hp
  have hedges := encGraph_edges_polyTime hQ'
  have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hv' hw)
  have hvw := ComputableInPolyTime.decide_mem hedges (hv'.prod hw)
  have hwv := ComputableInPolyTime.decide_mem hedges (hw.prod hv')
  have hraw := ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_or' hvw hwv)
  have heq : (fun q : (Graph × ℕ) × ℕ =>
        decide (q.1.2 ≠ q.2 ∧ ((q.1.2, q.2) ∈ q.1.1.edges ∨ (q.2, q.1.2) ∈ q.1.1.edges))) =
      fun q => !(decide (q.1.2 = q.2)) &&
        (decide ((q.1.2, q.2) ∈ q.1.1.edges) || decide ((q.2, q.1.2) ∈ q.1.1.edges)) := by
    funext q
    by_cases h1 : q.1.2 = q.2 <;>
      by_cases h2 : (q.1.2, q.2) ∈ q.1.1.edges <;>
      by_cases h3 : (q.2, q.1.2) ∈ q.1.1.edges <;>
      simp [h1, h2, h3]
  rw [heq]; exact hraw

theorem computableInPolyTime_nonFirstPairs :
    ComputableInPolyTime nonFirstPairs encGraph (encList (encPair encNat encNat)) := by
  rw [nonFirstPairs_eq_fun]
  refine ComputableInPolyTime.flatMapWithInput Graph.computableInPolyTime_distinctVertices ?_
  let encA := encPair encGraph encNat
  have hdrop : ComputableInPolyTime (fun p : Graph × ℕ => (graphNbrs p.1 p.2).drop 1)
      encA (encList encNat) :=
    ComputableInPolyTime.listDropWithInput computableInPolyTime_graphNbrs
      (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.mapWithInput hdrop ?_
  have hv := (ComputableInPolyTime.snd encGraph encNat).comp (ComputableInPolyTime.fst encA encNat)
  have hw := ComputableInPolyTime.snd encA encNat
  exact hv.prod hw

theorem computableInPolyTime_twoBlockHasSecond :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => twoBlockHasSecond p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encBool := by
  simp only [twoBlockHasSecond_def]
  let encS := encList (encPair encNat encNat)
  let encP := encPair encS encNat
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst encS encNat) ?_
  have hq := (ComputableInPolyTime.snd encS encNat).comp
    (ComputableInPolyTime.fst encP (encPair encNat encNat))
  have hp1 := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd encP (encPair encNat encNat))
  exact ComputableInPolyTime.decide_eq' hp1 hq

theorem computableInPolyTime_twoBlockSide :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => twoBlockSide p.1 p.2.1 p.2.2)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) encBool := by
  simp only [twoBlockSide_def]
  exact ComputableInPolyTime.decide_mem
    (ComputableInPolyTime.fst (encList (encPair encNat encNat)) (encPair encNat encNat))
    (ComputableInPolyTime.snd (encList (encPair encNat encNat)) (encPair encNat encNat))

theorem computableInPolyTime_concreteFiberProduct :
    ComputableInPolyTime (fun p : CpHomInstance × List (ℕ × ℕ) => concreteFiberProduct p.1 p.2)
      (encPair encCpHomInstance (encList (encPair encNat encNat))) encCpHomInstance := by
  let encS := encList (encPair encNat encNat)
  let encP := encPair encCpHomInstance encS
  have hx := ComputableInPolyTime.fst encCpHomInstance encS
  have hS := ComputableInPolyTime.snd encCpHomInstance encS
  have hpat := encCpHomInstance_pattern_polyTime hx
  have hhost := encCpHomInstance_host_polyTime hx
  have hcol := encCpHomInstance_colList_polyTime hx
  have hvs := Graph.computableInPolyTime_distinctVertices.comp hhost
  have hvc : ComputableInPolyTime
      (fun p : CpHomInstance × List (ℕ × ℕ) => concreteFiberVertsWithCol p.1 p.2)
      encP (encList (encPair encNat encNat)) := by
    simp only [concreteFiberVertsWithCol_def]
    refine ComputableInPolyTime.flatMapWithInput hvs ?_
    have hp := ComputableInPolyTime.fst encP encNat
    have hu := ComputableInPolyTime.snd encP encNat
    have hq := computableInPolyTime_lookupCol.comp
      (((hhost.comp hp).prod (hcol.comp hp)).prod hu)
    have hcond := computableInPolyTime_twoBlockHasSecond.comp ((hS.comp hp).prod hq)
    have h2u := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hu)
    have h2u1 := ComputableInPolyTime.binary_add' h2u (ComputableInPolyTime.const 1)
    have hpair0 := h2u.prod hq
    have hpair1 := h2u1.prod hq
    exact ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.cons' hpair0
        (ComputableInPolyTime.cons' hpair1 (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.cons' hpair0 (ComputableInPolyTime.const []))
  have hedges : ComputableInPolyTime
      (fun p : CpHomInstance × List (ℕ × ℕ) => concreteFiberEdges p.1 p.2)
      encP (encList (encPair encNat encNat)) := by
    simp only [concreteFiberEdges_def]
    refine ComputableInPolyTime.flatMapWithInput (encGraph_edges_polyTime hhost) ?_
    let encE := encPair encNat encNat
    have hp := ComputableInPolyTime.fst encP encE
    have he := ComputableInPolyTime.snd encP encE
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    have hvs' := hvs.comp hp
    have hcond : ComputableInPolyTime
        (fun r : (CpHomInstance × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          decide (r.2.1 ≠ r.2.2 ∧ r.2.1 ∈ r.1.1.host.distinctVertices ∧
            r.2.2 ∈ r.1.1.host.distinctVertices))
        (encPair encP encE) encBool := by
      have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' he1 he2)
      have hm1 := ComputableInPolyTime.decide_mem hvs' he1
      have hm2 := ComputableInPolyTime.decide_mem hvs' he2
      have hraw := ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_and' hm1 hm2)
      have heq : (fun r : (CpHomInstance × List (ℕ × ℕ)) × (ℕ × ℕ) =>
            decide (r.2.1 ≠ r.2.2 ∧ r.2.1 ∈ r.1.1.host.distinctVertices ∧
              r.2.2 ∈ r.1.1.host.distinctVertices)) =
          fun r => !(decide (r.2.1 = r.2.2)) &&
            (decide (r.2.1 ∈ r.1.1.host.distinctVertices) &&
              decide (r.2.2 ∈ r.1.1.host.distinctVertices)) := by
        funext r
        by_cases h1 : r.2.1 = r.2.2 <;>
          by_cases h2 : r.2.1 ∈ r.1.1.host.distinctVertices <;>
          by_cases h3 : r.2.2 ∈ r.1.1.host.distinctVertices <;>
          simp [h1, h2, h3]
      rw [heq]; exact hraw
    have hq1 := computableInPolyTime_lookupCol.comp
      (((hhost.comp hp).prod (hcol.comp hp)).prod he1)
    have hq2 := computableInPolyTime_lookupCol.comp
      (((hhost.comp hp).prod (hcol.comp hp)).prod he2)
    have hs1 := computableInPolyTime_twoBlockSide.comp ((hS.comp hp).prod (hq1.prod hq2))
    have hs2 := computableInPolyTime_twoBlockSide.comp ((hS.comp hp).prod (hq2.prod hq1))
    have hb1 := ComputableInPolyTime.ite hs1
      (ComputableInPolyTime.const (encOut := encNat) 1)
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hb2 := ComputableInPolyTime.ite hs2
      (ComputableInPolyTime.const (encOut := encNat) 1)
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hv1 := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod he1)) hb1
    have hv2 := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod he2)) hb2
    exact ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.cons' (hv1.prod hv2) (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  simp only [concreteFiberProduct_def]
  have hverts := (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)).comp hvc
  have hcols := (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)).comp hvc
  exact encCpHomInstance_mk_polyTime hpat (encGraph_mk_polyTime hverts hedges) hcols

end FiberProductPolyTime

/-! ### 2. Colour-Class Parity Padding (`padColorClasses`) -/

section ParityPadding

/-- Colours in `x.pattern.distinctVertices` needing one isolated vertex to reach target parity
(`targetOdd = true` forces every colour class to have odd size; `false` forces even size). -/
@[expose]
def parityPadCols (targetOdd : Bool) (x : CpHomInstance) : List ℕ :=
  x.pattern.distinctVertices.filter fun q =>
    decide ((x.host.distinctVertices.countP fun u =>
      decide (lookupCol x.host x.colList u = q)) % 2 = if targetOdd then 0 else 1)

/-- Pad `x` with at most `|V(Q)|` isolated vertices so every colour class has odd
(`targetOdd = true`) or even (`targetOdd = false`) cardinality, while filtering dangling edges
outside `distinctVertices` so every newly added vertex is strictly isolated. -/
@[expose]
def padColorClasses (targetOdd : Bool) (x : CpHomInstance) : CpHomInstance :=
  ⟨x.pattern,
    ⟨x.host.distinctVertices ++
      (List.range (parityPadCols targetOdd x).length).map
        (fun i => x.host.distinctVertices.sum + 1 + i),
      x.host.edges.filter fun e =>
        decide (e.1 ∈ x.host.distinctVertices ∧ e.2 ∈ x.host.distinctVertices)⟩,
    (x.host.distinctVertices.map fun u => lookupCol x.host x.colList u) ++
      parityPadCols targetOdd x⟩

private theorem mem_le_list_sum {l : List ℕ} {u : ℕ} (hu : u ∈ l) : u ≤ l.sum := by
  induction l with
  | nil => cases hu
  | cons a xs ih =>
    rw [List.mem_cons] at hu
    rw [List.sum_cons]
    rcases hu with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem padColorClasses_verts_nodup (targetOdd : Bool) (x : CpHomInstance) :
    (padColorClasses targetOdd x).host.vertices.Nodup := by
  unfold padColorClasses
  dsimp only
  rw [List.nodup_append]
  refine ⟨Graph.nodup_distinctVertices x.host,
    List.Nodup.map (fun _ _ h => by omega) List.nodup_range, ?_⟩
  intro u hu v hv
  rw [List.mem_map] at hv
  rcases hv with ⟨i, _, rfl⟩
  have hle := mem_le_list_sum hu
  omega

theorem padColorClasses_lookupCol_old (targetOdd : Bool) (x : CpHomInstance)
    {u : ℕ} (hu : u ∈ x.host.vertices) :
    lookupCol (padColorClasses targetOdd x).host (padColorClasses targetOdd x).colList u =
      lookupCol x.host x.colList u := by
  have hnd : (x.host.distinctVertices ++
      (List.range (parityPadCols targetOdd x).length).map
        (fun i => x.host.distinctVertices.sum + 1 + i)).Nodup :=
    padColorClasses_verts_nodup targetOdd x
  have hu' : u ∈ x.host.distinctVertices := Graph.mem_distinctVertices.mpr hu
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hu'
  simp only [lookupCol_def]; unfold padColorClasses
  dsimp only
  have hidx : (x.host.distinctVertices ++
      (List.range (parityPadCols targetOdd x).length).map
        (fun i => x.host.distinctVertices.sum + 1 + i)).idxOf u = i := by
    rw [← List.Nodup.getElem_inj_iff hnd]
    · rw [List.getElem_idxOf, List.getElem_append_left hi, hget]
    · rw [List.idxOf_lt_length_iff, List.mem_append]; exact Or.inl hu'
    · rw [List.length_append]; omega
  rw [hidx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_append, List.length_map]; omega),
    List.getElem_append_left (by rw [List.length_map]; exact hi), List.getElem_map, hget]
  rfl

theorem padColorClasses_lookupCol_new (targetOdd : Bool) (x : CpHomInstance)
    {i : ℕ} (hi : i < (parityPadCols targetOdd x).length) :
    lookupCol (padColorClasses targetOdd x).host (padColorClasses targetOdd x).colList
      (x.host.distinctVertices.sum + 1 + i) = (parityPadCols targetOdd x)[i] := by
  have hnd : (x.host.distinctVertices ++
      (List.range (parityPadCols targetOdd x).length).map
        (fun j => x.host.distinctVertices.sum + 1 + j)).Nodup :=
    padColorClasses_verts_nodup targetOdd x
  have hlen_l : x.host.distinctVertices.length + i <
      (x.host.distinctVertices ++ (List.range (parityPadCols targetOdd x).length).map
        (fun j => x.host.distinctVertices.sum + 1 + j)).length := by
    rw [List.length_append, List.length_map, List.length_range]; omega
  have hget_v : (x.host.distinctVertices ++ (List.range (parityPadCols targetOdd x).length).map
      (fun j => x.host.distinctVertices.sum + 1 + j))[x.host.distinctVertices.length + i] =
      x.host.distinctVertices.sum + 1 + i := by
    rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_range]
    simp
  simp only [lookupCol_def]; unfold padColorClasses
  dsimp only
  have hidx : (x.host.distinctVertices ++ (List.range (parityPadCols targetOdd x).length).map
      (fun j => x.host.distinctVertices.sum + 1 + j)).idxOf
      (x.host.distinctVertices.sum + 1 + i) = x.host.distinctVertices.length + i := by
    rw [← List.Nodup.getElem_inj_iff hnd]
    · rw [List.getElem_idxOf, hget_v]
    · rw [List.idxOf_lt_length_iff, List.mem_append]
      right; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    · exact hlen_l
  have hlen_c : x.host.distinctVertices.length + i <
      ((x.host.distinctVertices.map fun u => lookupCol x.host x.colList u) ++
        parityPadCols targetOdd x).length := by
    rw [List.length_append, List.length_map]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_c,
    List.getElem_append_right (by rw [List.length_map]; omega)]
  simp [List.length_map]

theorem padColorClasses_validSurjective (targetOdd : Bool) {x : CpHomInstance}
    (hx : x.IsValidSurjective) : (padColorClasses targetOdd x).IsValidSurjective := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [padColorClasses, List.mem_append, Graph.mem_distinctVertices, List.mem_map,
      List.mem_range] at hv
    rcases hv with hv | ⟨i, hi, rfl⟩
    · rw [padColorClasses_lookupCol_old targetOdd x hv]
      exact hx.1 v hv
    · rw [padColorClasses_lookupCol_new targetOdd x hi]
      have hmem : (parityPadCols targetOdd x)[i] ∈ parityPadCols targetOdd x := List.getElem_mem hi
      simp only [parityPadCols, List.mem_filter, Graph.mem_distinctVertices] at hmem
      exact hmem.1
  · intro u v _ _ hadj
    rcases hadj with ⟨hne, he | he⟩
    · simp only [padColorClasses, List.mem_filter, decide_eq_true_eq,
        Graph.mem_distinctVertices] at he
      rw [padColorClasses_lookupCol_old targetOdd x he.2.1,
        padColorClasses_lookupCol_old targetOdd x he.2.2]
      exact hx.2.1 u v he.2.1 he.2.2 ⟨hne, Or.inl he.1⟩
    · simp only [padColorClasses, List.mem_filter, decide_eq_true_eq,
        Graph.mem_distinctVertices] at he
      rw [padColorClasses_lookupCol_old targetOdd x he.2.2,
        padColorClasses_lookupCol_old targetOdd x he.2.1]
      exact hx.2.1 u v he.2.2 he.2.1 ⟨hne, Or.inr he.1⟩
  · intro q hq
    obtain ⟨u, hu, hcol⟩ := hx.2.2 q hq
    refine ⟨u, List.mem_append_left _ (Graph.mem_distinctVertices.mpr hu), ?_⟩
    rw [padColorClasses_lookupCol_old targetOdd x hu]
    exact hcol

/-- Padding isolated vertices preserves `colEmbCount A` whenever `A` has no isolated vertices. -/
theorem padColorClasses_colEmbCount_eq {T : Type*} (targetOdd : Bool) {x : CpHomInstance}
    (hx : x.IsValidSurjective) (A : QColouredGraph x.pattern.induced T) (hA : NoIsolated A.graph) :
    colEmbCount A
      ((padColorClasses targetOdd x).toQColoured (padColorClasses_validSurjective targetOdd hx)) =
    colEmbCount A (x.toQColoured hx) := by
  symm
  let f : {v // v ∈ x.host.vertices} ↪ {v // v ∈ (padColorClasses targetOdd x).host.vertices} :=
    ⟨fun v => ⟨v.1, List.mem_append_left _ (Graph.mem_distinctVertices.mpr v.2)⟩,
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  refine colEmbCount_eq_of_restrict_nonIsolated hA f ?_ ?_ ?_
  · intro u v
    simp only [CpHomInstance.toQColoured_graph, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype, Graph.induced, f]
    change (padColorClasses targetOdd x).host.toSimpleGraph.Adj u.1 v.1 ↔
      x.host.toSimpleGraph.Adj u.1 v.1
    simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, padColorClasses, List.mem_filter,
      decide_eq_true_eq, Graph.mem_distinctVertices]
    exact ⟨fun ⟨hne, h⟩ => ⟨hne, h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)⟩,
      fun ⟨hne, h⟩ => ⟨hne, h.elim (fun h1 => Or.inl ⟨h1, u.2, v.2⟩)
        (fun h2 => Or.inr ⟨h2, v.2, u.2⟩)⟩⟩
  · intro u
    apply Subtype.ext
    exact padColorClasses_lookupCol_old targetOdd x u.2
  · intro w hnot w' hadj
    rcases hadj with ⟨_, he | he⟩
    · simp only [padColorClasses, List.mem_filter, decide_eq_true_eq,
        Graph.mem_distinctVertices] at he
      exact hnot ⟨w.1, he.2.1⟩ (Subtype.ext rfl)
    · simp only [padColorClasses, List.mem_filter, decide_eq_true_eq,
        Graph.mem_distinctVertices] at he
      exact hnot ⟨w.1, he.2.2⟩ (Subtype.ext rfl)

/-- Every colour class `q ∈ x.pattern.vertices` in `padColorClasses targetOdd x` has cardinality
congruent to `if targetOdd then 1 else 0` modulo 2. -/
theorem padColorClasses_class_card_mod_two (targetOdd : Bool) {x : CpHomInstance}
    (hx : x.IsValidSurjective) (q : {v // v ∈ x.pattern.vertices}) :
    Nat.card {u : {v // v ∈ (padColorClasses targetOdd x).host.vertices} //
        ((padColorClasses targetOdd x).toQColoured
          (padColorClasses_validSurjective targetOdd hx)).col u = q} % 2 =
      if targetOdd then 1 else 0 := by
  classical
  have hnd := padColorClasses_verts_nodup targetOdd x
  set Gp := padColorClasses targetOdd x
  set vs := x.host.distinctVertices with hvs
  set pc := parityPadCols targetOdd x with hpc
  have hcard : Nat.card {u : {v // v ∈ Gp.host.vertices} //
        (Gp.toQColoured (padColorClasses_validSurjective targetOdd hx)).col u = q} =
      Gp.host.vertices.countP (fun v => decide (lookupCol Gp.host Gp.colList v = q.1)) := by
    rw [Nat.card_eq_fintype_card, List.countP_eq_length_filter]
    have hndF : (Gp.host.vertices.filter fun v =>
        decide (lookupCol Gp.host Gp.colList v = q.1)).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hndF, ← Fintype.card_coe]
    refine Fintype.card_of_bijective
      (f := fun u : {u : {v // v ∈ Gp.host.vertices} //
          (Gp.toQColoured (padColorClasses_validSurjective targetOdd hx)).col u = q} =>
        (⟨u.1.1, by
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨u.1.2, congrArg Subtype.val u.2⟩⟩ :
          (Gp.host.vertices.filter fun v =>
            decide (lookupCol Gp.host Gp.colList v = q.1)).toFinset))
      ⟨fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)), fun b => by
        have hb := b.2
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hb
        exact ⟨⟨⟨b.1, hb.1⟩, Subtype.ext hb.2⟩, Subtype.ext rfl⟩⟩
  rw [hcard]
  have hsplit : Gp.host.vertices.countP (fun v => decide (lookupCol Gp.host Gp.colList v = q.1)) =
      vs.countP (fun u => decide (lookupCol x.host x.colList u = q.1)) +
      pc.countP (fun c => decide (c = q.1)) := by
    change (vs ++ (List.range pc.length).map (fun i => vs.sum + 1 + i)).countP _ = _
    rw [List.countP_append]
    congr 1
    · refine List.countP_congr fun u hu => ?_
      rw [padColorClasses_lookupCol_old targetOdd x (Graph.mem_distinctVertices.mp hu)]
    · rw [List.countP_map]
      have hpc_eq : pc = (List.range pc.length).map (fun i => pc[i]!) := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      conv_rhs => rw [hpc_eq, List.countP_map]
      refine List.countP_congr fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp_apply, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some]
      rw [padColorClasses_lookupCol_new targetOdd x hi]
  rw [hsplit]
  have hpc_nd : pc.Nodup := (Graph.nodup_distinctVertices x.pattern).filter _
  have hpc_cnt : pc.countP (fun c => decide (c = q.1)) = if q.1 ∈ pc then 1 else 0 := by
    rw [List.countP_eq_length_filter]
    by_cases hmem : q.1 ∈ pc
    · have hfilt : (pc.filter fun c => decide (c = q.1)) = [q.1] := by
        have hnd' := hpc_nd.filter (fun c => decide (c = q.1))
        have hsub : ∀ a, a ∈ pc.filter (fun c => decide (c = q.1)) ↔ a = q.1 := fun a => by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
        cases hf : pc.filter (fun c => decide (c = q.1)) with
        | nil => exact absurd ((hsub q.1).mpr rfl) (by rw [hf]; simp)
        | cons a rest =>
          have ha : a = q.1 := (hsub a).mp (by rw [hf]; exact List.mem_cons_self)
          subst ha
          cases rest with
          | nil => rfl
          | cons b bs =>
            have hb : b = q.1 := (hsub b).mp (by rw [hf]; simp)
            rw [hf, List.nodup_cons] at hnd'
            exact absurd (hb ▸ List.mem_cons_self) hnd'.1
      rw [hfilt]; simp [hmem]
    · have hfilt : (pc.filter fun c => decide (c = q.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha; simp only [decide_eq_true_eq]; rintro rfl; exact hmem ha
      rw [hfilt]; simp [hmem]
  rw [hpc_cnt]
  have hmem_iff : q.1 ∈ pc ↔
      vs.countP (fun u => decide (lookupCol x.host x.colList u = q.1)) % 2 =
        if targetOdd then 0 else 1 := by
    simp only [pc, parityPadCols, List.mem_filter, Graph.mem_distinctVertices, q.2, true_and,
      decide_eq_true_eq, vs]
  by_cases hmem : q.1 ∈ pc
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
    have hmod := hmem_iff.mp hmem
    cases targetOdd <;> simp at hmod ⊢ <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]
    have hmod : vs.countP (fun u => decide (lookupCol x.host x.colList u = q.1)) % 2 ≠
        if targetOdd then 0 else 1 := fun h => hmem (hmem_iff.mpr h)
    cases targetOdd <;> simp at hmod ⊢ <;> omega

theorem computableInPolyTime_padColorClasses (targetOdd : Bool) :
    ComputableInPolyTime (padColorClasses targetOdd) encCpHomInstance encCpHomInstance := by
  have hx := ComputableInPolyTime.id' (encIn := encCpHomInstance)
  have hpat := encCpHomInstance_pattern_polyTime hx
  have hhost := encCpHomInstance_host_polyTime hx
  have hcol := encCpHomInstance_colList_polyTime hx
  have hvs := Graph.computableInPolyTime_distinctVertices.comp hhost
  have hqvs := Graph.computableInPolyTime_distinctVertices.comp hpat
  have hpc : ComputableInPolyTime (parityPadCols targetOdd) encCpHomInstance (encList encNat) := by
    unfold parityPadCols
    refine ComputableInPolyTime.filterWithInput hqvs ?_
    let encA := encPair encCpHomInstance encNat
    have hx' := ComputableInPolyTime.fst encCpHomInstance encNat
    have hq := ComputableInPolyTime.snd encCpHomInstance encNat
    have hcnt : ComputableInPolyTime
        (fun p : CpHomInstance × ℕ =>
          p.1.host.distinctVertices.countP fun u => decide (lookupCol p.1.host p.1.colList u = p.2))
        encA encUnary := by
      refine ComputableInPolyTime.countPWithInput (hvs.comp hx') ?_
      have hp := ComputableInPolyTime.fst encA encNat
      have hu := ComputableInPolyTime.snd encA encNat
      have hlu := computableInPolyTime_lookupCol.comp
        (((hhost.comp (hx'.comp hp)).prod (hcol.comp (hx'.comp hp))).prod hu)
      exact ComputableInPolyTime.decide_eq' hlu (hq.comp hp)
    have hmod := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.unary_to_binary.comp hcnt) (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.decide_eq' hmod
      (ComputableInPolyTime.const (encOut := encNat) (if targetOdd then 0 else 1))
  have hsum := ComputableInPolyTime.binary_sum.comp hvs
  have hbase := ComputableInPolyTime.binary_add' hsum (ComputableInPolyTime.const 1)
  have hnewV : ComputableInPolyTime
      (fun x : CpHomInstance =>
        (List.range (parityPadCols targetOdd x).length).map
          (fun i => x.host.distinctVertices.sum + 1 + i))
      encCpHomInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length (enc := encNat)).comp hpc)) ?_
    exact ComputableInPolyTime.binary_add'
      (hbase.comp (ComputableInPolyTime.fst encCpHomInstance encUnary))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encCpHomInstance encUnary))
  have hverts := ComputableInPolyTime.listAppend' hvs hnewV
  have hedges : ComputableInPolyTime
      (fun x : CpHomInstance =>
        x.host.edges.filter fun e =>
          decide (e.1 ∈ x.host.distinctVertices ∧ e.2 ∈ x.host.distinctVertices))
      encCpHomInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput (encGraph_edges_polyTime hhost) ?_
    let encE := encPair encNat encNat
    have hx' := ComputableInPolyTime.fst encCpHomInstance encE
    have he := ComputableInPolyTime.snd encCpHomInstance encE
    have hvs' := hvs.comp hx'
    have hm1 := ComputableInPolyTime.decide_mem hvs'
      ((ComputableInPolyTime.fst encNat encNat).comp he)
    have hm2 := ComputableInPolyTime.decide_mem hvs'
      ((ComputableInPolyTime.snd encNat encNat).comp he)
    have hraw := ComputableInPolyTime.bool_and' hm1 hm2
    have heq : (fun p : CpHomInstance × (ℕ × ℕ) =>
          decide (p.2.1 ∈ p.1.host.distinctVertices ∧ p.2.2 ∈ p.1.host.distinctVertices)) =
        fun p => decide (p.2.1 ∈ p.1.host.distinctVertices) &&
          decide (p.2.2 ∈ p.1.host.distinctVertices) := by
      funext p
      by_cases h1 : p.2.1 ∈ p.1.host.distinctVertices <;>
        by_cases h2 : p.2.2 ∈ p.1.host.distinctVertices <;> simp [h1, h2]
    rw [heq]; exact hraw
  have holdCols : ComputableInPolyTime
      (fun x : CpHomInstance =>
        x.host.distinctVertices.map fun u => lookupCol x.host x.colList u)
      encCpHomInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hvs ?_
    have hx' := ComputableInPolyTime.fst encCpHomInstance encNat
    have hu := ComputableInPolyTime.snd encCpHomInstance encNat
    exact computableInPolyTime_lookupCol.comp (((hhost.comp hx').prod (hcol.comp hx')).prod hu)
  have hcols := ComputableInPolyTime.listAppend' holdCols hpc
  unfold padColorClasses
  exact encCpHomInstance_mk_polyTime hpat (encGraph_mk_polyTime hverts hedges) hcols

end ParityPadding

/-! ### 3. Edge-Coloured Host Graphs and Mod-2 Inclusion–Exclusion -/

section EdgeColoredHost

/-- An edge-coloured host graph for mod-2 inclusion–exclusion over `numColors` edge colours:
`alwaysEdges` are retained in every mask; each `((u, v), c) ∈ coloredEdges` is retained iff
bit `c` of the colour-subset mask is `1`. -/
structure EdgeColHost where
  /-- Vertex list of the host graph. -/
  vertices : List ℕ
  /-- Permanent edges kept in every inclusion–exclusion subgraph. -/
  alwaysEdges : List (ℕ × ℕ)
  /-- Colour-tagged edges `((u, v), c)` with `c < numColors`. -/
  coloredEdges : List ((ℕ × ℕ) × ℕ)
  /-- Number of edge colours `m` toggled in inclusion–exclusion. -/
  numColors : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `EdgeColHost` with `numColors` in unary (since inclusion–exclusion iterates over
`2 ^ numColors` masks). -/
enc_structure encEdgeColHost : EdgeColHost where
  vertices : (encList encNat),
  alwaysEdges : (encList (encPair encNat encNat)),
  coloredEdges : (encList (encPair (encPair encNat encNat) encNat)),
  numColors : encUnary

/-- Underlying full host graph of an `EdgeColHost`. -/
@[expose]
def EdgeColHost.toGraph (E : EdgeColHost) : Graph :=
  ⟨E.vertices, E.alwaysEdges ++ E.coloredEdges.map Prod.fst⟩

theorem EdgeColHost.toGraph_def (E : EdgeColHost) :
    EdgeColHost.toGraph E = (⟨E.vertices, E.alwaysEdges ++ E.coloredEdges.map Prod.fst⟩) := rfl

/-- Subgraph obtained by keeping `alwaysEdges` and all `coloredEdges` whose colour lies in the
subset selected by `mask`. -/
@[expose]
def EdgeColHost.subgraphMask (E : EdgeColHost) (mask : ℕ) : Graph :=
  ⟨E.vertices,
    E.alwaysEdges ++
      (E.coloredEdges.filter fun ec =>
        decide (ec.2 ∈ filterByMask (List.range E.numColors) mask)).map Prod.fst⟩

theorem EdgeColHost.subgraphMask_def (E : EdgeColHost) (mask : ℕ) :
    EdgeColHost.subgraphMask E mask = (
      ⟨E.vertices,
        E.alwaysEdges ++
          (E.coloredEdges.filter fun ec =>
            decide (ec.2 ∈ filterByMask (List.range E.numColors) mask)).map Prod.fst⟩) := rfl

/-- Predicate stating that undirected edge `{u, v}` carries colour `c` in `E.coloredEdges`. -/
@[expose]
def EdgeColHost.HasEdgeColor (E : EdgeColHost) (u v c : ℕ) : Prop :=
  ((u, v), c) ∈ E.coloredEdges ∨ ((v, u), c) ∈ E.coloredEdges

theorem EdgeColHost.HasEdgeColor_def (E : EdgeColHost) (u v c : ℕ) :
    EdgeColHost.HasEdgeColor E u v c = (
      ((u, v), c) ∈ E.coloredEdges ∨ ((v, u), c) ∈ E.coloredEdges) := rfl

/-- `E` is colour-disjoint if every coloured edge has colour `< numColors`, no undirected edge
appears in both `alwaysEdges` and `coloredEdges`, and every undirected coloured edge has a unique
colour. -/
@[expose]
def EdgeColHost.IsColorDisjoint (E : EdgeColHost) : Prop :=
  (∀ ec ∈ E.coloredEdges, ec.2 < E.numColors) ∧
  (∀ u v c, E.HasEdgeColor u v c → (u, v) ∉ E.alwaysEdges ∧ (v, u) ∉ E.alwaysEdges) ∧
  (∀ u v c₁ c₂, E.HasEdgeColor u v c₁ → E.HasEdgeColor u v c₂ → c₁ = c₂)

/-- A subgraph `S` of `E.toGraph.induced` is **rainbow** if every colour `c < E.numColors` appears
on at least one edge of `S`. -/
@[expose]
def EdgeColHost.IsRainbow (E : EdgeColHost) (S : E.toGraph.induced.Subgraph) : Prop :=
  ∀ c : Fin E.numColors, ∃ u v : {w // w ∈ E.toGraph.vertices},
    S.Adj u v ∧ E.HasEdgeColor u.1 v.1 c.1

theorem computableInPolyTime_edgeColSubgraphMask :
    ComputableInPolyTime (fun p : EdgeColHost × ℕ => p.1.subgraphMask p.2)
      (encPair encEdgeColHost encUnary) encGraph := by
  unfold EdgeColHost.subgraphMask
  let encP := encPair encEdgeColHost encUnary
  have hE := ComputableInPolyTime.fst encEdgeColHost encUnary
  have hm := ComputableInPolyTime.snd encEdgeColHost encUnary
  have hverts := encEdgeColHost_vertices_polyTime hE
  have halw := encEdgeColHost_alwaysEdges_polyTime hE
  have hcolE := encEdgeColHost_coloredEdges_polyTime hE
  have hnum := encEdgeColHost_numColors_polyTime hE
  have hactive_u : ComputableInPolyTime
      (fun p : EdgeColHost × ℕ => filterByMask (List.range p.1.numColors) p.2)
      encP (encList encUnary) :=
    (computableInPolyTime_filterByMask encUnary).comp
      ((ComputableInPolyTime.range.comp hnum).prod hm)
  have hactive : ComputableInPolyTime
      (fun p : EdgeColHost × ℕ => filterByMask (List.range p.1.numColors) p.2)
      encP (encList encNat) := by
    have hmap := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hactive_u
    simpa [List.map_id] using hmap
  have hfilt : ComputableInPolyTime
      (fun p : EdgeColHost × ℕ =>
        p.1.coloredEdges.filter fun ec =>
          decide (ec.2 ∈ filterByMask (List.range p.1.numColors) p.2))
      encP (encList (encPair (encPair encNat encNat) encNat)) := by
    refine ComputableInPolyTime.filterWithInput hcolE ?_
    let encEC := encPair (encPair encNat encNat) encNat
    have hp := ComputableInPolyTime.fst encP encEC
    have hec := ComputableInPolyTime.snd encP encEC
    exact ComputableInPolyTime.decide_mem (hactive.comp hp)
      ((ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp hec)
  have hkept := (ComputableInPolyTime.map
    (ComputableInPolyTime.fst (encPair encNat encNat) encNat)).comp hfilt
  exact encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' halw hkept)

private theorem mem_filterByMask_range_iff {m mask c : ℕ} :
    c ∈ filterByMask (List.range m) mask ↔ c < m ∧ (mask / 2 ^ c) % 2 = 1 := by
  rw [mem_filterByMask_iff List.nodup_range]
  constructor
  · rintro ⟨i, hi, hget, hbit⟩
    rw [List.length_range] at hi
    rw [List.getElem_range] at hget
    subst hget
    exact ⟨hi, hbit⟩
  · rintro ⟨hc, hbit⟩
    exact ⟨c, by rw [List.length_range]; exact hc, by simp, hbit⟩

private theorem subgraph_finite {W : Type*} [Finite W] (G : SimpleGraph W) :
    Finite G.Subgraph := by
  refine Finite.of_injective (fun S : G.Subgraph => (S.verts, S.Adj)) ?_
  intro S₁ S₂ h
  cases S₁; cases S₂
  simp only [Prod.mk.injEq] at h
  cases h.1; cases h.2; rfl

/-- **Mod-2 Inclusion–Exclusion over Edge Colours**: for any colour-disjoint `EdgeColHost`, the
sum over all edge-colour subsets `mask : Fin (2 ^ E.numColors)` of `#Sub(H → E.subgraphMask mask)`
has the same parity as the number of rainbow copies of `H` in `E.toGraph`. -/
theorem EdgeColHost.odd_sum_subgraphCount_iff {V : Type*}
    (H : SimpleGraph V) (E : EdgeColHost) (hE : E.IsColorDisjoint) :
    Odd (∑ mask : Fin (2 ^ E.numColors),
        subgraphCount H (E.subgraphMask mask.1).induced) ↔
      Odd (Nat.card {S : E.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g H) ∧ E.IsRainbow S}) := by
  classical
  have : Finite E.toGraph.induced.Subgraph := subgraph_finite E.toGraph.induced
  have : Fintype E.toGraph.induced.Subgraph := Fintype.ofFinite _
  -- Note `(E.subgraphMask mask).vertices = E.vertices = E.toGraph.vertices` definitionally!
  have hadj_sub : ∀ (mask : ℕ) (u v : {w // w ∈ E.toGraph.vertices}),
      (E.subgraphMask mask).induced.Adj u v ↔
        E.toGraph.induced.Adj u v ∧
          (∀ c : Fin E.numColors, E.HasEdgeColor u.1 v.1 c.1 → (mask / 2 ^ c.1) % 2 = 1) := by
    intro mask u v
    change (E.subgraphMask mask).toSimpleGraph.Adj u.1 v.1 ↔
      E.toGraph.toSimpleGraph.Adj u.1 v.1 ∧ _
    simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, EdgeColHost.subgraphMask,
      EdgeColHost.toGraph, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨⟨hne, ?_⟩, ?_⟩
      · rcases h with (h | ⟨⟨e, c⟩, ⟨hmem, _⟩, heq⟩) | (h | ⟨⟨e, c⟩, ⟨hmem, _⟩, heq⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨(e, c), hmem, heq⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨(e, c), hmem, heq⟩)
      · intro c hc
        rcases h with (h | ⟨⟨e, c'⟩, ⟨hmem, hbit⟩, heq⟩) | (h | ⟨⟨e, c'⟩, ⟨hmem, hbit⟩, heq⟩)
        · exact absurd h (hE.2.1 u.1 v.1 c.1 hc).1
        · dsimp only at heq; subst heq
          have hceq : c' = c.1 := hE.2.2 u.1 v.1 c' c.1 (Or.inl hmem) hc
          rw [← hceq]; exact (mem_filterByMask_range_iff.mp hbit).2
        · exact absurd h (hE.2.1 u.1 v.1 c.1 hc).2
        · dsimp only at heq; subst heq
          have hceq : c' = c.1 := hE.2.2 u.1 v.1 c' c.1 (Or.inr hmem) hc
          rw [← hceq]; exact (mem_filterByMask_range_iff.mp hbit).2
    · rintro ⟨⟨hne, h⟩, hall⟩
      refine ⟨hne, ?_⟩
      rcases h with (h | ⟨⟨e, c⟩, hmem, heq⟩) | (h | ⟨⟨e, c⟩, hmem, heq⟩)
      · exact Or.inl (Or.inl h)
      · dsimp only at heq; subst heq
        have hc : c < E.numColors := hE.1 _ hmem
        exact Or.inl (Or.inr ⟨((u.1, v.1), c),
          ⟨hmem, mem_filterByMask_range_iff.mpr ⟨hc, hall ⟨c, hc⟩ (Or.inl hmem)⟩⟩, rfl⟩)
      · exact Or.inr (Or.inl h)
      · dsimp only at heq; subst heq
        have hc : c < E.numColors := hE.1 _ hmem
        exact Or.inr (Or.inr ⟨((v.1, u.1), c),
          ⟨hmem, mem_filterByMask_range_iff.mpr ⟨hc, hall ⟨c, hc⟩ (Or.inr hmem)⟩⟩, rfl⟩)
  -- For each copy `S` of `H` in `E.toGraph.induced`, let `used S` be its set of edge colours.
  let used (S : {S : E.toGraph.induced.Subgraph // Nonempty (S.coe ≃g H)}) :
      Finset (Fin E.numColors) :=
    Finset.univ.filter fun c => ∃ u v, S.1.Adj u v ∧ E.HasEdgeColor u.1 v.1 c.1
  -- For fixed `mask`, copies of `H` in `(E.subgraphMask mask).induced` biject with copies `S` in
  -- `E.toGraph.induced` whose `used S` is contained in the active bits of `mask`.
  have hcount_mask : ∀ mask : Fin (2 ^ E.numColors),
      subgraphCount H (E.subgraphMask mask.1).induced =
        (Finset.univ.filter fun S : {S : E.toGraph.induced.Subgraph // Nonempty (S.coe ≃g H)} =>
          ∀ c ∈ used S, (mask.1 / 2 ^ c.1) % 2 = 1).card := fun mask => by
    have : Finite (E.subgraphMask mask.1).induced.Subgraph :=
      subgraph_finite (E.subgraphMask mask.1).induced
    have : Fintype (E.subgraphMask mask.1).induced.Subgraph := Fintype.ofFinite _
    simp only [subgraphCount_def]
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨S, hS⟩ =>
          ⟨⟨⟨S.verts, S.Adj, fun {u v} huv => ((hadj_sub mask.1 u v).mp (S.adj_sub huv)).1,
              S.edge_vert, S.symm⟩, hS⟩, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun c hc => ?_⟩
            simp only [used, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rcases hc with ⟨u, v, huv, hcol⟩
            exact ((hadj_sub mask.1 u v).mp (S.adj_sub huv)).2 c hcol⟩
        invFun := fun ⟨⟨S, hS⟩, hmem⟩ =>
          ⟨⟨S.verts, S.Adj, fun {u v} huv => (hadj_sub mask.1 u v).mpr ⟨S.adj_sub huv, fun c hcol =>
              (Finset.mem_filter.mp hmem).2 c (by
                simp only [used, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨u, v, huv, hcol⟩)⟩,
            S.edge_vert, S.symm⟩, hS⟩
        left_inv := fun ⟨S, _⟩ => by cases S; rfl
        right_inv := fun ⟨⟨S, _⟩, _⟩ => by cases S; rfl }
  have hsum : (∑ mask : Fin (2 ^ E.numColors),
        subgraphCount H (E.subgraphMask mask.1).induced) =
      ∑ S : {S : E.toGraph.induced.Subgraph // Nonempty (S.coe ≃g H)},
        (Finset.univ.filter fun mask : Fin (2 ^ E.numColors) =>
          ∀ c ∈ used S, (mask.1 / 2 ^ c.1) % 2 = 1).card := by
    simp_rw [hcount_mask, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hsum]
  -- For each `S`, the number of masks covering `used S` is `2 ^ (E.numColors - (used S).card)`.
  have hpow : ∀ S : {S : E.toGraph.induced.Subgraph // Nonempty (S.coe ≃g H)},
      (Finset.univ.filter fun mask : Fin (2 ^ E.numColors) =>
        ∀ c ∈ used S, (mask.1 / 2 ^ c.1) % 2 = 1).card =
      2 ^ (E.numColors - (used S).card) := fun S => by
    let eMask : Fin (2 ^ E.numColors) ≃ (Fin E.numColors → Bool) :=
      Equiv.ofBijective (maskToBoolFun E.numColors) (maskToBoolFun_bijective E.numColors)
    have hbij :
        (Finset.univ.filter fun mask : Fin (2 ^ E.numColors) =>
          ∀ c ∈ used S, (mask.1 / 2 ^ c.1) % 2 = 1).card =
        Fintype.card ({c : Fin E.numColors // c ∉ used S} → Bool) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨mask, _⟩ c => maskToBoolFun E.numColors mask c.1
          invFun := fun g =>
            ⟨eMask.symm (fun c => if hc : c ∈ used S then true else g ⟨c, hc⟩), by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun c hc => ?_⟩
              have hval := congrFun (eMask.apply_symm_apply
                (fun c => if hc : c ∈ used S then true else g ⟨c, hc⟩)) c
              change maskToBoolFun E.numColors _ c = _ at hval
              simp only [hc, ↓reduceDIte, maskToBoolFun_def, decide_eq_true_eq] at hval
              exact hval⟩
          left_inv := fun ⟨mask, hmask⟩ => by
            apply Subtype.ext
            apply eMask.injective
            rw [eMask.apply_symm_apply]
            funext c
            by_cases hc : c ∈ used S
            · simp only [hc, ↓reduceDIte]
              change true = maskToBoolFun E.numColors mask c
              symm
              simp only [maskToBoolFun_def, decide_eq_true_eq]
              exact (Finset.mem_filter.mp hmask).2 c hc
            · simp only [hc, ↓reduceDIte]; rfl
          right_inv := fun g => by
            funext ⟨c, hc⟩
            have hval := congrFun (eMask.apply_symm_apply
              (fun c => if hc : c ∈ used S then true else g ⟨c, hc⟩)) c
            change maskToBoolFun E.numColors _ c = _ at hval
            simpa [hc] using hval }
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  simp_rw [hpow]
  -- Reduce modulo 2 via `ZMod 2`.
  have hnat : ∀ n : ℕ, ((n : ZMod 2) = 1) ↔ Odd n := fun n => by
    have h1 : ((n : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) ↔ (2 : ℤ) ∣ (1 - (n : ℤ)) :=
      ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) 1 2
    simp only [Int.cast_natCast, Int.cast_one] at h1
    rw [h1]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨(-k).toNat, by omega⟩
    · rintro ⟨k, rfl⟩; exact ⟨-(k : ℤ), by omega⟩
  rw [← hnat, ← hnat]
  refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
  have hcard_rain :
      Nat.card {S : E.toGraph.induced.Subgraph // Nonempty (S.coe ≃g H) ∧ E.IsRainbow S} =
      (Finset.univ.filter fun S : {S : E.toGraph.induced.Subgraph // Nonempty (S.coe ≃g H)} =>
        E.IsRainbow S.1).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨S, hS, hR⟩ => ⟨⟨S, hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩⟩
        invFun := fun ⟨⟨S, hS⟩, hmem⟩ => ⟨S, hS, (Finset.mem_filter.mp hmem).2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [hcard_rain, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun S _ => ?_
  have hle : (used S).card ≤ E.numColors := by
    have := Finset.card_le_univ (used S)
    simpa using this
  by_cases hrain : E.IsRainbow S.1
  · have hcard_eq : (used S).card = E.numColors := by
      have huniv : used S = Finset.univ := by
        ext c; simp only [used, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hrain c
      rw [huniv, Finset.card_fin]
    simp [hcard_eq, hrain]
  · have hlt : (used S).card < E.numColors := by
      refine lt_of_le_of_ne hle fun heq => hrain fun c => ?_
      have huniv : used S = Finset.univ :=
        Finset.eq_univ_of_card (used S) (by simpa using heq)
      have hmem : c ∈ used S := by rw [huniv]; exact Finset.mem_univ c
      simpa [used] using hmem
    have hzero : ((2 : ZMod 2) ^ (E.numColors - (used S).card)) = 0 :=
      zero_pow (by omega)
    simp [hrain, hzero]

end EdgeColoredHost

/-! ### 4. Master Fracture-to-Subgraph Reduction Theorem -/

section MasterReduction

private theorem nonFirstPairs_length_le (Q : Graph) :
    (nonFirstPairs Q).length ≤ graphSize Q * graphSize Q := by
  have hsub : (nonFirstPairs Q).toFinset ⊆
      Q.distinctVertices.toFinset ×ˢ Q.distinctVertices.toFinset := by
    intro p hp
    rw [List.mem_toFinset] at hp
    simp only [nonFirstPairs_def, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨v, hv, w, hw, rfl⟩
    rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
    exact ⟨hv, (List.mem_filter.mp (List.mem_of_mem_drop hw)).1⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (nodup_nonFirstPairs Q), Finset.card_product,
    List.toFinset_card_of_nodup (Graph.nodup_distinctVertices Q)] at hcard
  have hvle : Q.distinctVertices.length ≤ graphSize Q := Nat.le_add_right _ _
  exact le_trans hcard (Nat.mul_le_mul hvle hvle)

private theorem isComputable_nat_pow2 : IsComputable (fun n : ℕ => 2 ^ n) encNat encNat := by
  refine isComputable_nat_of_computable ?_
  have hstep : Computable (fun p : ℕ × (ℕ × ℕ) => 2 * p.2.2) :=
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to_comp
  have hr : Partrec (fun n : ℕ =>
      Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
        (fun _ ih => ih.bind fun acc => Part.some (2 * acc)) n) :=
    Partrec.nat_rec Computable.id (Computable.const 1) hstep.partrec.to₂
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) n) := by
    exact hr.of_eq fun n => by
      induction n with
      | zero => rfl
      | succ k ih =>
        change (Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
          (fun _ ih => ih.bind fun acc => Part.some (2 * acc)) k).bind
          (fun acc => Part.some (2 * acc)) = _
        rw [ih]
        simp [Part.bind_some]
  exact hrec.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih =>
      change 2 * Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) k = 2 ^ (k + 1)
      rw [ih, pow_succ']

private theorem isComputable_nat_sq : IsComputable (fun n : ℕ => n * n) encNat encNat :=
  isComputable_nat_of_computable (Primrec.nat_mul.comp Primrec.id Primrec.id).to_comp

private theorem odd_countP_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α) (p : α → Bool) :
    Odd (((List.range n).flatMap f).countP p) ↔
      Odd (∑ i : Fin n, (f i.1).countP p) := by
  have hlen : ((List.range n).flatMap f).countP p = ∑ i : Fin n, (f i.1).countP p := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.countP_append, ih,
        List.flatMap_singleton, Fin.sum_univ_castSucc]
      rfl
  rw [hlen]

private theorem odd_countP_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (p : α → Bool) :
    Odd (((List.range n).map f).countP p) ↔
      Odd (∑ i : Fin n, if p (f i.1) = true then 1 else 0) := by
  have hlen : ((List.range n).map f).countP p =
      ∑ i : Fin n, if p (f i.1) = true then 1 else 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.countP_append, ih,
        List.map_singleton, List.countP_singleton, Fin.sum_univ_castSucc]
      rfl
  rw [hlen]

/-- Optional colour-class parity padding mode (`none` for no padding, `some true` for odd classes,
`some false` for even classes). -/
@[expose]
def applyPadMode (padMode : Option Bool) (x : CpHomInstance) : CpHomInstance :=
  match padMode with
  | none => x
  | some b => padColorClasses b x

theorem applyPadMode_def (padMode : Option Bool) (x : CpHomInstance) :
    applyPadMode padMode x = (
      match padMode with
      | none => x
      | some b => padColorClasses b x) := rfl

private theorem computableInPolyTime_applyPadMode (padMode : Option Bool) :
    ComputableInPolyTime (applyPadMode padMode) encCpHomInstance encCpHomInstance := by
  cases padMode with
  | none => exact ComputableInPolyTime.id'
  | some b => exact computableInPolyTime_padColorClasses b

private def fractureGadgetRawQueries (padMode : Option Bool)
    (build : CpHomInstance × ℕ → List (Graph × EdgeColHost)) (p : CpHomInstance × ℕ) :
    List SubInstance :=
  (List.range (cappedPow2 (nonFirstPairs p.1.pattern).length p.2)).flatMap fun m =>
    (build (applyPadMode padMode
        (concreteFiberProduct p.1 (filterByMask (nonFirstPairs p.1.pattern) m)), p.2)).flatMap
      fun res =>
        (List.range (cappedPow2 res.2.numColors p.2)).map fun cMask =>
          ⟨res.1, res.2.subgraphMask cMask⟩

private theorem computableInPolyTime_fractureGadgetRawQueries (padMode : Option Bool)
    {build : CpHomInstance × ℕ → List (Graph × EdgeColHost)}
    (hbuild : ComputableInPolyTime build (encPair encCpHomInstance encUnary)
      (encList (encPair encGraph encEdgeColHost))) :
    ComputableInPolyTime (fractureGadgetRawQueries padMode build)
      (encPair encCpHomInstance encUnary) (encList encSubInstance) := by
  unfold fractureGadgetRawQueries
  let encP := encPair encCpHomInstance encUnary
  have hx := ComputableInPolyTime.fst encCpHomInstance encUnary
  have hpad := ComputableInPolyTime.snd encCpHomInstance encUnary
  have hpairs := computableInPolyTime_nonFirstPairs.comp (encCpHomInstance_pattern_polyTime hx)
  have hlen := (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hpairs
  have hM := computableInPolyTime_cappedPow2.comp (hlen.prod hpad)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM) ?_
  let encA := encPair encP encUnary
  have hpA := ComputableInPolyTime.fst encP encUnary
  have hmA := ComputableInPolyTime.snd encP encUnary
  have hS := (computableInPolyTime_filterByMask (encPair encNat encNat)).comp
    ((hpairs.comp hpA).prod hmA)
  have hxm := (computableInPolyTime_applyPadMode padMode).comp
    (computableInPolyTime_concreteFiberProduct.comp ((hx.comp hpA).prod hS))
  have hresList := hbuild.comp (hxm.prod (hpad.comp hpA))
  refine ComputableInPolyTime.flatMapWithInput hresList ?_
  let encR := encPair encGraph encEdgeColHost
  let encB := encPair encA encR
  have haB := ComputableInPolyTime.fst encA encR
  have hrB := ComputableInPolyTime.snd encA encR
  have hH := (ComputableInPolyTime.fst encGraph encEdgeColHost).comp hrB
  have hE := (ComputableInPolyTime.snd encGraph encEdgeColHost).comp hrB
  have hK := computableInPolyTime_cappedPow2.comp
    ((encEdgeColHost_numColors_polyTime hE).prod (hpad.comp (hpA.comp haB)))
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hK) ?_
  have hbC := ComputableInPolyTime.fst encB encUnary
  have hcC := ComputableInPolyTime.snd encB encUnary
  exact encSubInstance_mk_polyTime (hH.comp hbC)
    (computableInPolyTime_edgeColSubgraphMask.comp ((hE.comp hbC).prod hcC))

private theorem computableInPolyTime_cpHomSubtypePairProj (𝒬 : Set Graph) :
    ComputableInPolyTime (fun p : CpHomInstanceOn 𝒬 × ℕ => (p.1.1, p.2))
      (encPair (encCpHomInstanceOn 𝒬) encUnary) (encPair encCpHomInstance encUnary) :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.id' (encIn := encPair (encCpHomInstanceOn 𝒬) encUnary)) fun _ => rfl

private theorem zmod2_natCast_eq_one_iff_odd (n : ℕ) : ((n : ZMod 2) = 1) ↔ Odd n := by
  have h1 : ((n : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) ↔ (2 : ℤ) ∣ (1 - (n : ℤ)) :=
    ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) 1 2
  simp only [Int.cast_natCast, Int.cast_one] at h1
  rw [h1]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨(-k).toNat, by omega⟩
  · rintro ⟨k, rfl⟩; exact ⟨-(k : ℤ), by omega⟩

private theorem fractureGadget_hcorrect
    {𝒬 : Set Graph}
    (hNoIso : ∀ Q ∈ 𝒬, NoIsolated Q.induced)
    (τOf : ∀ Q, Q ∈ 𝒬 → Fracture Q.induced)
    (hτ : ∀ Q (hQ : Q ∈ 𝒬) v, (τOf Q hQ).numBlocks v ≤ 2)
    (padMode : Option Bool)
    (build : CpHomInstance × ℕ → List (Graph × EdgeColHost))
    (f_build g_H g_C : ℕ → ℕ)
    (hspec : ∀ (x : CpHomInstance) (hQ : x.pattern ∈ 𝒬) (hx : x.IsValidSurjective) (pad : ℕ),
      f_build (graphSize x.pattern) ≤ pad →
      ∃ (H : Graph) (E : EdgeColHost),
        build (applyPadMode padMode x, pad) = [(H, E)] ∧
        graphSize H ≤ g_H (graphSize x.pattern) ∧
        E.IsColorDisjoint ∧
        E.numColors ≤ g_C (graphSize x.pattern) ∧
        (Odd (Nat.card {S : E.toGraph.induced.Subgraph //
            Nonempty (S.coe ≃g H.induced) ∧ E.IsRainbow S}) ↔
          Odd (colEmbCount (canonicalCol x.pattern.induced (τOf x.pattern hQ))
            (x.toQColoured hx))))
    (x : CpHomInstanceOn 𝒬) (pad : ℕ)
    (hpad : max (f_build (graphSize x.1.pattern))
        (max (2 ^ (graphSize x.1.pattern * graphSize x.1.pattern))
          (2 ^ g_C (graphSize x.1.pattern))) ≤ pad) :
    Odd ((fractureGadgetRawQueries padMode build (x.1, pad)).countP
        (fun b => by
          classical exact decide (Odd (subgraphCount b.pattern.induced b.host.induced)))) ↔
      x ∈ ParityCpHom 𝒬 := by
  classical
  have hfb : f_build (graphSize x.1.pattern) ≤ pad := le_trans (le_max_left _ _) hpad
  have hM_le : 2 ^ (nonFirstPairs x.1.pattern).length ≤ pad := by
    have hlen := nonFirstPairs_length_le x.1.pattern
    have hpow : 2 ^ (nonFirstPairs x.1.pattern).length ≤
        2 ^ (graphSize x.1.pattern * graphSize x.1.pattern) :=
      Nat.pow_le_pow_right (by omega) hlen
    exact le_trans hpow (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hpad))
  have hM_eq : cappedPow2 (nonFirstPairs x.1.pattern).length pad =
      2 ^ (nonFirstPairs x.1.pattern).length := cappedPow2_eq_pow hM_le
  unfold fractureGadgetRawQueries
  rw [hM_eq, odd_countP_flatMap_range]
  have hterm : ∀ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
      Odd (((build (applyPadMode padMode (concreteFiberProduct x.1
          (filterByMask (nonFirstPairs x.1.pattern) m.1)), pad)).flatMap fun res =>
        (List.range (cappedPow2 res.2.numColors pad)).map fun cMask =>
          SubInstance.mk res.1 (res.2.subgraphMask cMask)).countP
        (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced)))) ↔
      Odd (colEmbCount (canonicalCol x.1.pattern.induced (τOf x.1.pattern x.2.1))
        (fiberProduct (x.1.toQColoured x.2.2)
          (canonicalCol x.1.pattern.induced
            (fractureOfSubset x.1.pattern (filterByMask (nonFirstPairs x.1.pattern) m.1))))) := by
    intro m
    set S := filterByMask (nonFirstPairs x.1.pattern) m.1
    have hS : ∀ r ∈ S, r ∈ nonFirstPairs x.1.pattern := fun _ hr => filterByMask_subset _ _ hr
    have hxm_val := concreteFiberProduct_validSurjective x.2.2 (hNoIso _ x.2.1) hS
    obtain ⟨H, E, hbeq, _, hEdisj, hEnum, hpar⟩ :=
      hspec (concreteFiberProduct x.1 S) x.2.1 hxm_val pad hfb
    have hK_le : 2 ^ E.numColors ≤ pad :=
      le_trans (Nat.pow_le_pow_right (by omega) hEnum)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hpad))
    have hK_eq : cappedPow2 E.numColors pad = 2 ^ E.numColors := cappedPow2_eq_pow hK_le
    change Odd (((build (applyPadMode padMode (concreteFiberProduct x.1 S), pad)).flatMap
      _).countP _) ↔ _
    rw [hbeq, List.flatMap_singleton, hK_eq, odd_countP_map_range]
    have hsum_odd :
        Odd (∑ i : Fin (2 ^ E.numColors),
          if decide (Odd (subgraphCount H.induced (E.subgraphMask i.1).induced)) = true
          then 1 else 0) ↔
        Odd (∑ i : Fin (2 ^ E.numColors),
          subgraphCount H.induced (E.subgraphMask i.1).induced) := by
      rw [← zmod2_natCast_eq_one_iff_odd, ← zmod2_natCast_eq_one_iff_odd]
      refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ho : Odd (subgraphCount H.induced (E.subgraphMask i.1).induced)
      · simp [ho, (zmod2_natCast_eq_one_iff_odd _).mpr ho]
      · have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hz (subgraphCount H.induced (E.subgraphMask i.1).induced : ZMod 2) with h0 | h1
        · simp [ho, h0]
        · exact absurd ((zmod2_natCast_eq_one_iff_odd _).mp h1) ho
    rw [hsum_odd, EdgeColHost.odd_sum_subgraphCount_iff H.induced E hEdisj, hpar]
    exact Iff.of_eq (congrArg Odd (colEmbCount_concreteFiberProduct x.2.2 (hNoIso _ x.2.1) hS _))
  have hsum_masks :
      Odd (∑ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
        ((build (applyPadMode padMode (concreteFiberProduct x.1
            (filterByMask (nonFirstPairs x.1.pattern) m.1)), pad)).flatMap fun res =>
          (List.range (cappedPow2 res.2.numColors pad)).map fun cMask =>
            SubInstance.mk res.1 (res.2.subgraphMask cMask)).countP
          (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced)))) ↔
      Odd (∑ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
        colEmbCount (canonicalCol x.1.pattern.induced (τOf x.1.pattern x.2.1))
          (fiberProduct (x.1.toQColoured x.2.2)
            (canonicalCol x.1.pattern.induced
              (fractureOfSubset x.1.pattern (filterByMask (nonFirstPairs x.1.pattern) m.1))))) := by
    rw [← zmod2_natCast_eq_one_iff_odd, ← zmod2_natCast_eq_one_iff_odd]
    refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    have hz_eq : ∀ {a b : ℕ}, (Odd a ↔ Odd b) → (a : ZMod 2) = (b : ZMod 2) := by
      intro a b hab
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz (a : ZMod 2) with h0 | h1 <;> rcases hz (b : ZMod 2) with g0 | g1
      · rw [h0, g0]
      · exact absurd (hab.mpr ((zmod2_natCast_eq_one_iff_odd b).mp g1)) (fun ho => by
          have := (zmod2_natCast_eq_one_iff_odd a).mpr ho; rw [h0] at this; exact zero_ne_one this)
      · exact absurd (hab.mp ((zmod2_natCast_eq_one_iff_odd a).mp h1)) (fun ho => by
          have := (zmod2_natCast_eq_one_iff_odd b).mpr ho; rw [g0] at this; exact zero_ne_one this)
      · rw [h1, g1]
    exact hz_eq (hterm m)
  rw [hsum_masks]
  let e2 : Fin (2 ^ (nonFirstPairs x.1.pattern).length) ≃
      {σ : Fracture x.1.pattern.induced // ∀ v, σ.numBlocks v ≤ 2} :=
    Equiv.ofBijective _ (fractureOfSubset_bijective_on_masks (hNoIso _ x.2.1))
  have hreindex :
      (∑ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
        colEmbCount (canonicalCol x.1.pattern.induced (τOf x.1.pattern x.2.1))
          (fiberProduct (x.1.toQColoured x.2.2)
            (canonicalCol x.1.pattern.induced
              (fractureOfSubset x.1.pattern (filterByMask (nonFirstPairs x.1.pattern) m.1))))) =
      ∑ σ : Fracture x.1.pattern.induced,
        if ∀ v, σ.numBlocks v ≤ 2 then
          colEmbCount (canonicalCol x.1.pattern.induced (τOf x.1.pattern x.2.1))
            (fiberProduct (x.1.toQColoured x.2.2) (canonicalCol x.1.pattern.induced σ))
        else 0 := by
    rw [← Finset.sum_filter]
    refine Fintype.sum_equiv e2 _ (fun σ =>
        colEmbCount (canonicalCol x.1.pattern.induced (τOf x.1.pattern x.2.1))
          (fiberProduct (x.1.toQColoured x.2.2) (canonicalCol x.1.pattern.induced σ.1)))
        (fun _ => rfl) |>.trans ?_
    exact (Finset.sum_subtype (Finset.univ.filter fun σ : Fracture x.1.pattern.induced =>
        ∀ v, σ.numBlocks v ≤ 2) (fun _ => by simp)
      (fun σ => colEmbCount (canonicalCol x.1.pattern.induced (τOf x.1.pattern x.2.1))
        (fiberProduct (x.1.toQColoured x.2.2) (canonicalCol x.1.pattern.induced σ)))).symm
  rw [hreindex, ← odd_colHomCount_iff_sum_twoBlock_colEmb (hNoIso _ x.2.1)
    (x.1.toQColoured x.2.2) (τOf x.1.pattern x.2.1) (hτ _ x.2.1)]
  rfl

/-- **Master Fracture-to-Subgraph Reduction**: any polynomial-time gadget mapping a (fiber-producted
and optionally parity-padded) `CpHomInstance` `x` with pattern `Q ∈ 𝒬` and unary budget `pad` to
a list `build (applyPadMode padMode x, pad) : List (Graph × EdgeColHost)` such that every emitted
`(H, E)` satisfies `H ∈ ℋ` unconditionally and, once `pad ≥ f_build |Q|`, emits a singleton
`[(H, E)]` whose colour-disjoint host `E` has `E.numColors ≤ g_C |Q|`, `|H| ≤ g_H |Q|`, and
rainbow copies of `H` in `E` equinumerous mod 2 with `#ColEmb((Q ♯ τ_Q) → x)`, yields a
non-adaptive XOR parameterised Turing reduction `⊕cp-Hom(𝒬) ≤^{fpt}_T ⊕Sub(ℋ)`. -/
noncomputable def parityCpHom_fptQueryList_paritySub_of_fractureGadget
    {𝒬 ℋ : Set Graph}
    (hNoIso : ∀ Q ∈ 𝒬, NoIsolated Q.induced)
    (τOf : ∀ Q, Q ∈ 𝒬 → Fracture Q.induced)
    (hτ : ∀ Q (hQ : Q ∈ 𝒬) v, (τOf Q hQ).numBlocks v ≤ 2)
    (padMode : Option Bool)
    (build : CpHomInstance × ℕ → List (Graph × EdgeColHost))
    (f_build g_H g_C : ℕ → ℕ)
    (hf_build : IsComputable f_build encNat encNat)
    (hg_H : IsComputable g_H encNat encNat)
    (hg_C : IsComputable g_C encNat encNat)
    (hbuild : ComputableInPolyTime build (encPair encCpHomInstance encUnary)
      (encList (encPair encGraph encEdgeColHost)))
    (hH_always : ∀ (x : CpHomInstance), x.pattern ∈ 𝒬 → x.IsValidSurjective →
      ∀ (pad : ℕ) (res : Graph × EdgeColHost),
        res ∈ build (applyPadMode padMode x, pad) → res.1 ∈ ℋ)
    (hspec : ∀ (x : CpHomInstance) (hQ : x.pattern ∈ 𝒬) (hx : x.IsValidSurjective) (pad : ℕ),
      f_build (graphSize x.pattern) ≤ pad →
      ∃ (H : Graph) (E : EdgeColHost),
        build (applyPadMode padMode x, pad) = [(H, E)] ∧
        graphSize H ≤ g_H (graphSize x.pattern) ∧
        E.IsColorDisjoint ∧
        E.numColors ≤ g_C (graphSize x.pattern) ∧
        (Odd (Nat.card {S : E.toGraph.induced.Subgraph //
            Nonempty (S.coe ≃g H.induced) ∧ E.IsRainbow S}) ↔
          Odd (colEmbCount (canonicalCol x.pattern.induced (τOf x.pattern hQ))
            (x.toQColoured hx)))) :
    FPTQueryListReduction (encCpHomInstanceOn 𝒬) (encSubInstanceOn ℋ)
      (paramCpHom 𝒬) (paramSub ℋ) (ParityCpHom 𝒬) (ParitySub ℋ) := by
  classical
  let f : ℕ → ℕ := fun k => max (f_build k) (max (2 ^ (k * k)) (2 ^ (g_C k)))
  have hf : IsComputable f encNat encNat :=
    isComputable_nat_max hf_build
      (isComputable_nat_max (isComputable_nat_pow2.comp isComputable_nat_sq)
        (isComputable_nat_pow2.comp hg_C))
  have hraw_mem : ∀ (p : CpHomInstanceOn 𝒬 × ℕ) (q : SubInstance),
      q ∈ fractureGadgetRawQueries padMode build (p.1.1, p.2) → q.pattern ∈ ℋ := by
    intro p q hq
    simp only [fractureGadgetRawQueries, List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨m, _, res, hres, cMask, _, rfl⟩
    have hS : ∀ r ∈ filterByMask (nonFirstPairs p.1.1.pattern) m,
        r ∈ nonFirstPairs p.1.1.pattern := fun _ hr => filterByMask_subset _ _ hr
    have hxm_val : (concreteFiberProduct p.1.1
        (filterByMask (nonFirstPairs p.1.1.pattern) m)).IsValidSurjective :=
      concreteFiberProduct_validSurjective p.1.2.2 (hNoIso _ p.1.2.1) hS
    exact hH_always
      (concreteFiberProduct p.1.1 (filterByMask (nonFirstPairs p.1.1.pattern) m))
      p.1.2.1 hxm_val p.2 res hres
  let queries (p : CpHomInstanceOn 𝒬 × ℕ) : List (SubInstanceOn ℋ) :=
    (fractureGadgetRawQueries padMode build (p.1.1, p.2)).attach.map
      fun ⟨q, hq⟩ => ⟨q, hraw_mem p q hq⟩
  refine FPTQueryListReduction.of_xor queries f g_H hf hg_H ?_ ?_ ?_
  · have hpre : ComputableInPolyTime
        (fun p : CpHomInstanceOn 𝒬 × ℕ => fractureGadgetRawQueries padMode build (p.1.1, p.2))
        (encPair (encCpHomInstanceOn 𝒬) encUnary) (encList encSubInstance) :=
      (computableInPolyTime_fractureGadgetRawQueries padMode hbuild).comp
        (computableInPolyTime_cpHomSubtypePairProj 𝒬)
    refine ComputableInPolyTime.of_enc_eq hpre fun p => ?_
    change ((fractureGadgetRawQueries padMode build (p.1.1, p.2)).attach.map
        fun q => (⟨q.1, hraw_mem p q.1 q.2⟩ : SubInstanceOn ℋ)).flatMap
        (frame ∘ ⇑(encSubInstanceOn ℋ)) =
      (fractureGadgetRawQueries padMode build (p.1.1, p.2)).flatMap (frame ∘ ⇑encSubInstance)
    rw [List.flatMap_map]
    have hfa : ∀ (l : List SubInstance),
        (l.attach.flatMap fun q => frame (encSubInstance q.1)) =
        l.flatMap (frame ∘ ⇑encSubInstance) := fun l => by
      have h := List.flatMap_map (f := Subtype.val) (g := frame ∘ ⇑encSubInstance) (l := l.attach)
      rw [List.attach_map_subtype_val] at h
      exact h.symm
    exact hfa _
  · intro x pad hpad
    have hcount_eq : (queries (x, pad)).countP (fun b => decide (b ∈ ParitySub ℋ)) =
        (fractureGadgetRawQueries padMode build (x.1, pad)).countP
          (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced))) := by
      simp only [queries, List.countP_map]
      rw [← List.countP_attach (p := fun b : SubInstance =>
          decide (Odd (subgraphCount b.pattern.induced b.host.induced)))]
      refine List.countP_congr fun q _ => ?_
      dsimp only [Function.comp_apply]
      rw [decide_eq_true_iff, decide_eq_true_iff]; rfl
    rw [hcount_eq]
    exact fractureGadget_hcorrect hNoIso τOf hτ padMode build f_build g_H g_C hspec x pad hpad
  · intro x pad hpad b hb
    have hfb : f_build (graphSize x.1.pattern) ≤ pad := le_trans (le_max_left _ _) hpad
    simp only [queries, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hb
    rcases hb with ⟨q, hq, rfl⟩
    simp only [fractureGadgetRawQueries, List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨m, _, res, hres, cMask, _, rfl⟩
    set S := filterByMask (nonFirstPairs x.1.pattern) m
    have hS : ∀ r ∈ S, r ∈ nonFirstPairs x.1.pattern := fun _ hr => filterByMask_subset _ _ hr
    have hxm_val := concreteFiberProduct_validSurjective x.2.2 (hNoIso _ x.2.1) hS
    obtain ⟨H, E, hbeq, hHsize, _, _, _⟩ :=
      hspec (concreteFiberProduct x.1 S) x.2.1 hxm_val pad hfb
    change res ∈ build (applyPadMode padMode (concreteFiberProduct x.1 S), pad) at hres
    rw [hbeq, List.mem_singleton] at hres
    subst hres
    exact hHsize

end MasterReduction

end Papers.arxiv_2301_01696
