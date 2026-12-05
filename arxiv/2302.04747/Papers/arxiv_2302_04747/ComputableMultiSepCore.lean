module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.ComputableKruskal
public import Papers.arxiv_2302_04747.ComputableMerge

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Multi-Rooted Separator Core (Lemma 12 Implementation)

This module implements the polynomial-time multi-rooted planar separator `findMultiRootSep`
(**Polynomial-Time Lemma 12** of Friggstad and Mousavi, `arXiv:2302.04747`), proves its
`ComputableInPolyTime` certificate, unconditional terminal-halving soundness, and the triple-to-
arborescence construction `multiSep_of_triple`. The top-level specification `findMultiRootSep_spec`
is proved in `ComputableMultiSep.lean`.

## Main definitions

* `Papers.arxiv_2302_04747.extractMultiSepTriple`: extracts `(Tverts, Tids)` from a tree triple.
* `Papers.arxiv_2302_04747.isGoodMultiSepTriple`: terminal-halving check for a tree triple.
* `Papers.arxiv_2302_04747.findMultiSepFromTree`: triple search on a precomputed spanning tree.
* `Papers.arxiv_2302_04747.findMultiSepOnComp`: Case B separator on a heavy component `K`.
* `Papers.arxiv_2302_04747.findMultiRootSep`: full polynomial-time Lemma 12 separator.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_findMultiRootSep`
* `Papers.arxiv_2302_04747.multiSep_of_triple`
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Computable Multi-Rooted Separator and Polynomial-Time Certificates -/

/-- Given `W`, its `multiBFS` table `tbl`, the heavy component `K`, the bidirectional spanning-tree
edge list `edgesT`, its `multiBFS` table `treeTbl`, and a vertex triple `tr = (v₁, (v₂, v₃))`,
extract `(Tverts, Tids)` by tracing the three tree paths in `T'` and then tracing each hit vertex
back to its root in `tbl`. -/
@[expose] def extractMultiSepTriple (W : WorkInst) (tbl : List BfsEntry)
    (K : List ℕ) (edgesT : List WorkEdge) (treeTbl : List BfsEntry)
    (tr : ℕ × (ℕ × ℕ)) : List ℕ × List ℕ :=
  let p₁ := (traceBfs K edgesT treeTbl tr.1).1.1
  let p₂ := (traceBfs K edgesT treeTbl tr.2.1).1.1
  let p₃ := (traceBfs K edgesT treeTbl tr.2.2).1.1
  let sTree := dedupNat (p₁ ++ (p₂ ++ p₃))
  let tVerts := dedupNat (sTree.flatMap fun x => (traceBfs W.verts W.edges tbl x).1.1)
  let tIds := dedupNat (sTree.flatMap fun x => (traceBfs W.verts W.edges tbl x).1.2.2)
  (tVerts, tIds)

/-- `extractMultiSepTriple` is computable in polynomial time. -/
private theorem computableInPolyTime_extractMultiSepTriple :
    ComputableInPolyTime
      (fun p : ((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) ×
          (ℕ × (ℕ × ℕ)) =>
        extractMultiSepTriple p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair
        (encPair (encPair (encPair (encPair encWorkInst (encList encBfsEntry)) (encList encNat))
          (encList encWorkEdge)) (encList encBfsEntry))
        (encPair encNat (encPair encNat encNat)))
      (encPair (encList encNat) (encList encNat)) := by
  unfold extractMultiSepTriple
  let encWT := encPair encWorkInst (encList encBfsEntry)
  let encWTK := encPair encWT (encList encNat)
  let encWTKE := encPair encWTK (encList encWorkEdge)
  let encCtx := encPair encWTKE (encList encBfsEntry)
  let encTr := encPair encNat (encPair encNat encNat)
  let encIn := encPair encCtx encTr
  have hctx := ComputableInPolyTime.fst encCtx encTr
  have htr := ComputableInPolyTime.snd encCtx encTr
  have hwt := hctx.fst'.fst'.fst'
  have hW := hwt.fst'
  have htbl := hwt.snd'
  have hK := hctx.fst'.fst'.snd'
  have hedgesT := hctx.fst'.snd'
  have htreeTbl := hctx.snd'
  have hTctx := (hK.prod hedgesT).prod htreeTbl
  have hp₁ := (computableInPolyTime_traceBfs.comp (hTctx.prod htr.fst')).fst'.fst'
  have hp₂ := (computableInPolyTime_traceBfs.comp (hTctx.prod htr.snd'.fst')).fst'.fst'
  have hp₃ := (computableInPolyTime_traceBfs.comp (hTctx.prod htr.snd'.snd')).fst'.fst'
  have hsTree := computableInPolyTime_dedupNat.comp
    ((ComputableInPolyTime.listAppend encNat).comp
      (hp₁.prod ((ComputableInPolyTime.listAppend encNat).comp (hp₂.prod hp₃))))
  have hWverts := encWorkInst_verts_polyTime hW
  have hWedges := encWorkInst_edges_polyTime hW
  have hGctx := (hWverts.prod hWedges).prod htbl
  have htraceX := computableInPolyTime_traceBfs.comp
    ((hGctx.comp (ComputableInPolyTime.fst encIn encNat)).prod
      (ComputableInPolyTime.snd encIn encNat))
  have htxV : ComputableInPolyTime
      (fun q : (((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) ×
          (ℕ × (ℕ × ℕ))) × ℕ =>
        (traceBfs q.1.1.1.1.1.1.verts q.1.1.1.1.1.1.edges q.1.1.1.1.1.2 q.2).1.1)
      (encPair encIn encNat) (encList encNat) := htraceX.fst'.fst'
  have htxI : ComputableInPolyTime
      (fun q : (((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) ×
          (ℕ × (ℕ × ℕ))) × ℕ =>
        (traceBfs q.1.1.1.1.1.1.verts q.1.1.1.1.1.1.edges q.1.1.1.1.1.2 q.2).1.2.2)
      (encPair encIn encNat) (encList encNat) := htraceX.fst'.snd'.snd'
  have htVerts := computableInPolyTime_dedupNat.comp
    (ComputableInPolyTime.flatMapWithInput (encIn := encIn)
      (f := fun p x => (traceBfs p.1.1.1.1.1.verts p.1.1.1.1.1.edges p.1.1.1.1.2 x).1.1)
      hsTree htxV)
  have htIds := computableInPolyTime_dedupNat.comp
    (ComputableInPolyTime.flatMapWithInput (encIn := encIn)
      (f := fun p x => (traceBfs p.1.1.1.1.1.verts p.1.1.1.1.1.edges p.1.1.1.1.2 x).1.2.2)
      hsTree htxI)
  exact htVerts.prod htIds

/-- Unconditional terminal-halving test on a candidate multi-rooted separator triple. -/
@[expose] def isGoodMultiSepTriple (W : WorkInst) (tbl : List BfsEntry)
    (K : List ℕ) (edgesT : List WorkEdge) (treeTbl : List BfsEntry) (r₁ : ℕ)
    (tr : ℕ × (ℕ × ℕ)) : Bool :=
  let res := extractMultiSepTriple W tbl K edgesT treeTbl tr
  memNat r₁ res.1 &&
  (buildSubInsts W res.1 r₁).all fun sub =>
    decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)

/-- `isGoodMultiSepTriple` is computable in polynomial time. -/
private theorem computableInPolyTime_isGoodMultiSepTriple :
    ComputableInPolyTime
      (fun p : (((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) × ℕ) ×
          (ℕ × (ℕ × ℕ)) =>
        isGoodMultiSepTriple p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair
        (encPair
          (encPair (encPair (encPair (encPair encWorkInst (encList encBfsEntry)) (encList encNat))
            (encList encWorkEdge)) (encList encBfsEntry))
          encNat)
        (encPair encNat (encPair encNat encNat)))
      encBool := by
  unfold isGoodMultiSepTriple
  let encCtx := encPair (encPair (encPair (encPair encWorkInst (encList encBfsEntry))
    (encList encNat)) (encList encWorkEdge)) (encList encBfsEntry)
  let encCtxR := encPair encCtx encNat
  let encTr := encPair encNat (encPair encNat encNat)
  let encIn := encPair encCtxR encTr
  have hp1 := ComputableInPolyTime.fst encCtxR encTr
  have htr := ComputableInPolyTime.snd encCtxR encTr
  have hctx := hp1.fst'
  have hr₁ := hp1.snd'
  have hW := hctx.fst'.fst'.fst'.fst'
  have hres := computableInPolyTime_extractMultiSepTriple.comp (hctx.prod htr)
  have hsubs := computableInPolyTime_buildSubInsts.comp ((hW.prod hres.fst').prod hr₁)
  have hT_sub := encWorkInst_terminals_polyTime (ComputableInPolyTime.snd encIn encWorkInst)
  have hT_W := encWorkInst_terminals_polyTime (hW.comp (ComputableInPolyTime.fst encIn encWorkInst))
  have hlen_sub := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hT_sub)
  have hlen_W := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hT_W)
  have htest := ComputableInPolyTime.binary_le.comp
    ((ComputableInPolyTime.binary_add.comp (hlen_sub.prod hlen_sub)).prod hlen_W)
  have hall := ComputableInPolyTime.allWithInput
    (test := fun p sub =>
      decide (sub.terminals.length + sub.terminals.length ≤ p.1.1.1.1.1.1.terminals.length))
    hsubs htest
  exact boolAndPoly (computableInPolyTime_memNat.comp (hr₁.prod hres.fst')) hall

/-- Search all triples in `K` on the precomputed spanning tree and extract `(Tverts, (Tids, r₁))`.
-/
@[expose] def findMultiSepFromTree (W : WorkInst) (tbl : List BfsEntry)
    (K : List ℕ) (edgesT : List WorkEdge) (treeTbl : List BfsEntry) (r₁ : ℕ) :
    Option (List ℕ × (List ℕ × ℕ)) :=
  ((allTriples K).find? (isGoodMultiSepTriple W tbl K edgesT treeTbl r₁)).map fun tr =>
    let res := extractMultiSepTriple W tbl K edgesT treeTbl tr
    (res.1, (res.2, r₁))

/-- `findMultiSepFromTree` is computable in polynomial time. -/
private theorem computableInPolyTime_findMultiSepFromTree :
    ComputableInPolyTime
      (fun p : ((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) × ℕ =>
        findMultiSepFromTree p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair
        (encPair (encPair (encPair (encPair encWorkInst (encList encBfsEntry)) (encList encNat))
          (encList encWorkEdge)) (encList encBfsEntry))
        encNat)
      (encOption (encPair (encList encNat) (encPair (encList encNat) encNat))) := by
  let encCtx := encPair (encPair (encPair (encPair encWorkInst (encList encBfsEntry))
    (encList encNat)) (encList encWorkEdge)) (encList encBfsEntry)
  let encIn := encPair encCtx encNat
  let encTr := encPair encNat (encPair encNat encNat)
  let encOut := encPair (encList encNat) (encPair (encList encNat) encNat)
  have hctx : ComputableInPolyTime
      (fun p : ((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) × ℕ =>
        p.1) encIn encCtx := ComputableInPolyTime.fst encCtx encNat
  have hr₁ : ComputableInPolyTime
      (fun p : ((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) × ℕ =>
        p.2) encIn encNat := ComputableInPolyTime.snd encCtx encNat
  have hK := hctx.fst'.fst'.snd'
  have htriples := computableInPolyTime_allTriples.comp hK
  have hfound := ComputableInPolyTime.findWithInput
    (encIn := encIn) (encA := encTr)
    (test := fun p tr =>
      isGoodMultiSepTriple p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2 tr)
    htriples computableInPolyTime_isGoodMultiSepTriple
  have hextract0 := computableInPolyTime_extractMultiSepTriple.comp
    ((hctx.comp (ComputableInPolyTime.fst encIn encTr)).prod
      (ComputableInPolyTime.snd encIn encTr))
  have hr₁_q := hr₁.comp (ComputableInPolyTime.fst encIn encTr)
  have hmapBody : ComputableInPolyTime
      (fun q : (((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) × ℕ) ×
          (ℕ × (ℕ × ℕ)) =>
        let res := extractMultiSepTriple q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2
          q.1.1.2 q.2
        (res.1, (res.2, q.1.2)))
      (encPair encIn encTr) encOut :=
    hextract0.fst'.prod (hextract0.snd'.prod hr₁_q)
  exact ComputableInPolyTime.optionMapWithInput
    (encA := encIn) (encB := encTr) (encC := encOut)
    (f := fun p tr =>
      let res := extractMultiSepTriple p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 tr
      (res.1, (res.2, p.2)))
    hfound hmapBody

/-- Filter induced-edge positions inside `K` to those that are `multiBFS` parent edges. -/
@[expose] def mkMultiSepInitPos (W : WorkInst) (tbl : List BfsEntry) (indPos : List ℕ) : List ℕ :=
  (List.range indPos.length).filter fun j =>
    let idx := indPos.getD j 0
    let e := W.edges.getD idx ((0, 0), (0, 0))
    (tbl.getD (W.verts.idxOf e.1.2) none).elim false fun entry => entry.2.2 == idx

/-- `mkMultiSepInitPos` is computable in polynomial time (with unary edge-position encoding). -/
private theorem computableInPolyTime_mkMultiSepInitPos :
    ComputableInPolyTime
      (fun p : (WorkInst × List BfsEntry) × List ℕ => mkMultiSepInitPos p.1.1 p.1.2 p.2)
      (encPair (encPair encWorkInst (encList encBfsEntry)) (encList encUnary))
      (encList encUnary) := by
  unfold mkMultiSepInitPos
  let encWT := encPair encWorkInst (encList encBfsEntry)
  let encP := encPair encWT (encList encUnary)
  let encPJ := encPair encP encUnary
  have hwt := ComputableInPolyTime.fst encWT (encList encUnary)
  have hindPos := ComputableInPolyTime.snd encWT (encList encUnary)
  have hW := hwt.fst'
  have htbl := hwt.snd'
  have hV := encWorkInst_verts_polyTime hW
  have hE := encWorkInst_edges_polyTime hW
  have hrangeInd := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encUnary).comp hindPos)
  have hp_j := ComputableInPolyTime.fst encP encUnary
  have hj_u := ComputableInPolyTime.snd encP encUnary
  have hidx_u := ComputableInPolyTime.listGetDWithInput (hindPos.comp hp_j) hj_u 0
  have hidx_b := ComputableInPolyTime.unary_to_binary.comp hidx_u
  have he_j := ComputableInPolyTime.listGetDWithInput (hE.comp hp_j) hidx_u ((0, 0), (0, 0))
  have hvIdx_j := ComputableInPolyTime.idxOfWithInput (hV.comp hp_j) he_j.fst'.snd'
  have hentry? := ComputableInPolyTime.listGetDWithInput (htbl.comp hp_j) hvIdx_j none
  have hbody : ComputableInPolyTime
      (fun r : (((WorkInst × List BfsEntry) × List ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) =>
        r.2.2.2 == r.1.1.2.getD r.1.2 0)
      (encPair encPJ (encPair encNat (encPair encNat encNat))) encBool :=
    natBeqPoly
      ((ComputableInPolyTime.snd encPJ (encPair encNat (encPair encNat encNat))).snd'.snd')
      (hidx_b.comp (ComputableInPolyTime.fst encPJ (encPair encNat (encPair encNat encNat))))
  have htest : ComputableInPolyTime
      (fun s : ((WorkInst × List BfsEntry) × List ℕ) × ℕ =>
        let idx := s.1.2.getD s.2 0
        let e := s.1.1.1.edges.getD idx ((0, 0), (0, 0))
        (s.1.1.2.getD (s.1.1.1.verts.idxOf e.1.2) none).elim false fun entry => entry.2.2 == idx)
      encPJ encBool :=
    ComputableInPolyTime.optionElimWithInput
      (encA := encPJ) (encB := encPair encNat (encPair encNat encNat)) (encC := encBool)
      (body := fun s entry => entry.2.2 == s.1.2.getD s.2 0)
      hentry? (ComputableInPolyTime.const false) hbody
  exact ComputableInPolyTime.filterWithInput hrangeInd htest

/-- Stage 1 of Case B: precompute `tbl`, `indPos`, and `indRaw` on `(W, K, r₁)` once. -/
@[expose] def mkMultiSepInd (q : (WorkInst × List ℕ) × ℕ) :
    (((WorkInst × List ℕ) × ℕ) × List BfsEntry) × (List ℕ × List (ℕ × ℕ)) :=
  let W := q.1.1
  let K := q.1.2
  let tbl := multiBFS W.verts W.edges W.roots
  let indPos := (List.range W.edges.length).filter fun idx =>
    let e := W.edges.getD idx ((0, 0), (0, 0))
    memNat e.1.1 K && memNat e.1.2 K
  let indRaw := indPos.map fun idx => (W.edges.getD idx ((0, 0), (0, 0))).1
  ((q, tbl), (indPos, indRaw))

private theorem computableInPolyTime_mkMultiSepInd :
    ComputableInPolyTime mkMultiSepInd
      (encPair (encPair encWorkInst (encList encNat)) encNat)
      (encPair (encPair (encPair (encPair encWorkInst (encList encNat)) encNat)
          (encList encBfsEntry))
        (encPair (encList encUnary) (encList (encPair encNat encNat)))) := by
  unfold mkMultiSepInd
  let encWK := encPair encWorkInst (encList encNat)
  let encQ := encPair encWK encNat
  have hQ := ComputableInPolyTime.id' (encIn := encQ)
  have hWK := ComputableInPolyTime.fst encWK encNat
  have hW := hWK.fst'
  have hK := hWK.snd'
  have hV := encWorkInst_verts_polyTime hW
  have hE := encWorkInst_edges_polyTime hW
  have hR := encWorkInst_roots_polyTime hW
  have htbl := computableInPolyTime_multiBFS.comp ((hV.prod hE).prod hR)
  have hrangeE := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encWorkEdge).comp hE)
  have hgetE := ComputableInPolyTime.listGetDWithInput
    (hE.comp (ComputableInPolyTime.fst encQ encUnary))
    (ComputableInPolyTime.snd encQ encUnary) ((0, 0), (0, 0))
  have hK_idx := hK.comp (ComputableInPolyTime.fst encQ encUnary)
  have hindTest : ComputableInPolyTime
      (fun s : ((WorkInst × List ℕ) × ℕ) × ℕ =>
        let e := s.1.1.1.edges.getD s.2 ((0, 0), (0, 0))
        memNat e.1.1 s.1.1.2 && memNat e.1.2 s.1.1.2)
      (encPair encQ encUnary) encBool :=
    boolAndPoly
      (computableInPolyTime_memNat.comp (hgetE.fst'.fst'.prod hK_idx))
      (computableInPolyTime_memNat.comp (hgetE.fst'.snd'.prod hK_idx))
  have hindPos := ComputableInPolyTime.filterWithInput (encIn := encQ)
    (test := fun q idx =>
      let e := q.1.1.edges.getD idx ((0, 0), (0, 0))
      memNat e.1.1 q.1.2 && memNat e.1.2 q.1.2)
    hrangeE hindTest
  have hgetRaw : ComputableInPolyTime
      (fun s : ((WorkInst × List ℕ) × ℕ) × ℕ => (s.1.1.1.edges.getD s.2 ((0, 0), (0, 0))).1)
      (encPair encQ encUnary) (encPair encNat encNat) := hgetE.fst'
  have hindRaw := ComputableInPolyTime.mapWithInput (encIn := encQ)
    (f := fun q idx => (q.1.1.edges.getD idx ((0, 0), (0, 0))).1)
    hindPos hgetRaw
  exact (hQ.prod htbl).prod (hindPos.prod hindRaw)

/-- Stage 2 of Case B: run Kruskal extension and tree BFS from stage 1 output. -/
@[expose] def mkMultiSepTree
    (p : (((WorkInst × List ℕ) × ℕ) × List BfsEntry) × (List ℕ × List (ℕ × ℕ))) :
    ((((WorkInst × List BfsEntry) × List ℕ) × List WorkEdge) × List BfsEntry) × ℕ :=
  let W := p.1.1.1.1
  let K := p.1.1.1.2
  let r₁ := p.1.1.2
  let tbl := p.1.2
  let indPos := p.2.1
  let indRaw := p.2.2
  let initPos := mkMultiSepInitPos W tbl indPos
  let treePos := kruskalExtend K indRaw initPos
  let edgesT := treeBfsEdges indRaw treePos
  let treeTbl := multiBFS K edgesT [r₁]
  (((((W, tbl), K), edgesT), treeTbl), r₁)

private theorem computableInPolyTime_mkMultiSepTree :
    ComputableInPolyTime mkMultiSepTree
      (encPair (encPair (encPair (encPair encWorkInst (encList encNat)) encNat)
          (encList encBfsEntry))
        (encPair (encList encUnary) (encList (encPair encNat encNat))))
      (encPair
        (encPair (encPair (encPair (encPair encWorkInst (encList encBfsEntry)) (encList encNat))
          (encList encWorkEdge)) (encList encBfsEntry))
        encNat) := by
  unfold mkMultiSepTree
  let encQ := encPair (encPair encWorkInst (encList encNat)) encNat
  let encL := encPair encQ (encList encBfsEntry)
  let encR := encPair (encList encUnary) (encList (encPair encNat encNat))
  have hL := ComputableInPolyTime.fst encL encR
  have hR := ComputableInPolyTime.snd encL encR
  have hW := hL.fst'.fst'.fst'
  have hK := hL.fst'.fst'.snd'
  have hr₁ := hL.fst'.snd'
  have htbl := hL.snd'
  have hindPos := hR.fst'
  have hindRaw := hR.snd'
  have hinitPos := computableInPolyTime_mkMultiSepInitPos.comp ((hW.prod htbl).prod hindPos)
  have htreePos := computableInPolyTime_kruskalExtend.comp ((hK.prod hindRaw).prod hinitPos)
  have hedgesT := computableInPolyTime_treeBfsEdges.comp (hindRaw.prod htreePos)
  have hr₁_list := (ComputableInPolyTime.cons encNat).comp
    (hr₁.prod (ComputableInPolyTime.const []))
  have htreeTbl := computableInPolyTime_multiBFS.comp ((hK.prod hedgesT).prod hr₁_list)
  exact ((((hW.prod htbl).prod hK).prod hedgesT).prod htreeTbl).prod hr₁

/-- Case B separator construction on a heavy component `K` with a chosen root `r₁`. -/
@[expose] def findMultiSepForRoot (W : WorkInst) (K : List ℕ) (r₁ : ℕ) :
    Option (List ℕ × (List ℕ × ℕ)) :=
  let s := mkMultiSepTree (mkMultiSepInd ((W, K), r₁))
  findMultiSepFromTree s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2 s.1.2 s.2

/-- `findMultiSepForRoot` is computable in polynomial time. -/
private theorem computableInPolyTime_findMultiSepForRoot :
    ComputableInPolyTime
      (fun q : (WorkInst × List ℕ) × ℕ => findMultiSepForRoot q.1.1 q.1.2 q.2)
      (encPair (encPair encWorkInst (encList encNat)) encNat)
      (encOption (encPair (encList encNat) (encPair (encList encNat) encNat))) :=
  computableInPolyTime_findMultiSepFromTree.comp
    (computableInPolyTime_mkMultiSepTree.comp computableInPolyTime_mkMultiSepInd)

/-- Case B separator construction on a heavy weakly connected component `K`. -/
@[expose] def findMultiSepOnComp (W : WorkInst) (K : List ℕ) :
    Option (List ℕ × (List ℕ × ℕ)) :=
  (W.roots.find? fun r => memNat r K && memNat r W.verts).elim none (findMultiSepForRoot W K)

/-- `findMultiSepOnComp` is computable in polynomial time. -/
private theorem computableInPolyTime_findMultiSepOnComp :
    ComputableInPolyTime (fun p : WorkInst × List ℕ => findMultiSepOnComp p.1 p.2)
      (encPair encWorkInst (encList encNat))
      (encOption (encPair (encList encNat) (encPair (encList encNat) encNat))) := by
  unfold findMultiSepOnComp
  let encWK := encPair encWorkInst (encList encNat)
  let encOut := encPair (encList encNat) (encPair (encList encNat) encNat)
  have hW := ComputableInPolyTime.fst encWorkInst (encList encNat)
  have hK := ComputableInPolyTime.snd encWorkInst (encList encNat)
  have hV := encWorkInst_verts_polyTime hW
  have hR := encWorkInst_roots_polyTime hW
  have hr₁_test : ComputableInPolyTime
      (fun q : (WorkInst × List ℕ) × ℕ => memNat q.2 q.1.2 && memNat q.2 q.1.1.verts)
      (encPair encWK encNat) encBool :=
    boolAndPoly
      (computableInPolyTime_memNat.comp
        ((ComputableInPolyTime.snd encWK encNat).prod
          (hK.comp (ComputableInPolyTime.fst encWK encNat))))
      (computableInPolyTime_memNat.comp
        ((ComputableInPolyTime.snd encWK encNat).prod
          (hV.comp (ComputableInPolyTime.fst encWK encNat))))
  have hr₁? := ComputableInPolyTime.findWithInput
    (encIn := encWK) (encA := encNat)
    (test := fun p r => memNat r p.2 && memNat r p.1.verts) hR hr₁_test
  exact ComputableInPolyTime.optionElimWithInput
    (encA := encWK) (encB := encNat) (encC := encOption encOut)
    (body := fun p r₁ => findMultiSepForRoot p.1 p.2 r₁)
    hr₁? (ComputableInPolyTime.const none) computableInPolyTime_findMultiSepForRoot

/-- Full polynomial-time multi-rooted planar separator (**Polynomial-Time Lemma 12**). -/
@[expose] def findMultiRootSep (W : WorkInst) : Option (List ℕ × (List ℕ × ℕ)) :=
  if W.roots.length == 0 then none
  else
    let r₀ := W.roots.getD 0 0
    if !memNat r₀ W.verts then none
    else
      let comps0 := weakCompsAfter W.verts (W.edges.map Prod.fst) []
      let heavy? := comps0.find? fun C =>
        let tc := (W.terminals.filter fun t => memNat t C).length
        decide (W.terminals.length < tc + tc)
      heavy?.elim
        (if (buildSubInsts W [r₀] r₀).all fun sub =>
            decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)
         then some ([r₀], ([], r₀))
         else none)
        (fun K => findMultiSepOnComp W K)

/-- Characterization of `isGoodMultiSepTriple = true`. -/
theorem isGoodMultiSepTriple_eq_true_iff (W : WorkInst) (tbl : List BfsEntry)
    (K : List ℕ) (edgesT : List WorkEdge) (treeTbl : List BfsEntry) (r₁ : ℕ)
    (tr : ℕ × (ℕ × ℕ)) :
    isGoodMultiSepTriple W tbl K edgesT treeTbl r₁ tr = true ↔
      r₁ ∈ (extractMultiSepTriple W tbl K edgesT treeTbl tr).1 ∧
      ∀ sub ∈ buildSubInsts W (extractMultiSepTriple W tbl K edgesT treeTbl tr).1 r₁,
        2 * sub.terminals.length ≤ W.terminals.length := by
  simp only [isGoodMultiSepTriple, Bool.and_eq_true, memNat_eq_true_iff, List.all_eq_true,
    decide_eq_true_eq]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => by omega

/-- Evaluation of `findMultiSepFromTree` when `List.find?` locates a good triple. -/
theorem findMultiSepFromTree_eq_some (W : WorkInst) (tbl : List BfsEntry) (K : List ℕ)
    (edgesT : List WorkEdge) (treeTbl : List BfsEntry) (r₁ : ℕ) (tr : ℕ × (ℕ × ℕ))
    (hfind : (allTriples K).find? (isGoodMultiSepTriple W tbl K edgesT treeTbl r₁) = some tr) :
    findMultiSepFromTree W tbl K edgesT treeTbl r₁ =
      some ((extractMultiSepTriple W tbl K edgesT treeTbl tr).1,
        ((extractMultiSepTriple W tbl K edgesT treeTbl tr).2, r₁)) := by
  simp only [findMultiSepFromTree, hfind, Option.map_some]

/-- Expansion of `findMultiSepOnComp` when a root `r₁ ∈ K ∩ W.verts` is found. -/
theorem findMultiSepOnComp_eq_fromTree (W : WorkInst) (K : List ℕ) (r₁ : ℕ)
    (hr₁ : W.roots.find? (fun r => memNat r K && memNat r W.verts) = some r₁) :
    let indPos := (List.range W.edges.length).filter fun idx =>
      memNat (W.edges.getD idx ((0, 0), (0, 0))).1.1 K &&
        memNat (W.edges.getD idx ((0, 0), (0, 0))).1.2 K
    let indRaw := indPos.map fun idx => (W.edges.getD idx ((0, 0), (0, 0))).1
    let edgesT := treeBfsEdges indRaw
      (kruskalExtend K indRaw (mkMultiSepInitPos W (multiBFS W.verts W.edges W.roots) indPos))
    findMultiSepOnComp W K =
      findMultiSepFromTree W (multiBFS W.verts W.edges W.roots) K edgesT
        (multiBFS K edgesT [r₁]) r₁ := by
  simp only [findMultiSepOnComp, hr₁, Option.elim_some, findMultiSepForRoot, mkMultiSepTree,
    mkMultiSepInd]

/-- Expansion of `findMultiRootSep` when `W.roots` is nonempty and its head lies in `W.verts`. -/
theorem findMultiRootSep_eq_of_valid (W : WorkInst)
    (hne : (W.roots.length == 0) = false) (hr₀ : memNat (W.roots.getD 0 0) W.verts = true) :
    findMultiRootSep W =
      ((weakCompsAfter W.verts (W.edges.map Prod.fst) []).find? fun C =>
          decide (W.terminals.length < (W.terminals.filter fun t => memNat t C).length +
            (W.terminals.filter fun t => memNat t C).length)).elim
        (if (buildSubInsts W [W.roots.getD 0 0] (W.roots.getD 0 0)).all fun sub =>
            decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)
         then some ([W.roots.getD 0 0], ([], W.roots.getD 0 0)) else none)
        (fun K => findMultiSepOnComp W K) := by
  dsimp only [findMultiRootSep]; simp only [hne, Bool.false_eq_true, ↓reduceIte, hr₀, Bool.not_true]

/-- Unconditional structural properties whenever `findMultiRootSep W` succeeds. -/
theorem findMultiRootSep_some_invariants {W : WorkInst} {Tverts Tids : List ℕ} {rT : ℕ}
    (h : findMultiRootSep W = some (Tverts, (Tids, rT))) :
    rT ∈ W.verts ∧ rT ∈ Tverts ∧
      ∀ sub ∈ buildSubInsts W Tverts rT, 2 * sub.terminals.length ≤ W.terminals.length := by
  cases hnil : (W.roots.length == 0) with
  | true => dsimp only [findMultiRootSep] at h; simp [hnil] at h
  | false =>
    cases hm : memNat (W.roots.getD 0 0) W.verts with
    | false => dsimp only [findMultiRootSep] at h; rw [hnil, hm] at h; simp at h
    | true =>
      rw [findMultiRootSep_eq_of_valid W hnil hm] at h
      cases hhv : (weakCompsAfter W.verts (W.edges.map Prod.fst) []).find? _ with
      | none =>
        rw [hhv] at h; simp only [Option.elim_none] at h; split_ifs at h with hall
        injection h with heq; obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        rw [List.all_eq_true] at hall
        exact ⟨(memNat_eq_true_iff _ _).mp hm, List.mem_singleton.mpr rfl,
          fun s hs => by have := decide_eq_true_eq.mp (hall s hs); omega⟩
      | some K =>
        rw [hhv] at h; simp only [Option.elim_some, findMultiSepOnComp] at h
        cases hr₁ : W.roots.find? (fun r => memNat r K && memNat r W.verts) with
        | none => rw [hr₁] at h; simp at h
        | some r₁ =>
          rw [hr₁] at h; simp only [Option.elim_some, findMultiSepForRoot, mkMultiSepTree,
            mkMultiSepInd, findMultiSepFromTree] at h
          have hr₁p := List.find?_some hr₁; simp only [Bool.and_eq_true, memNat_eq_true_iff] at hr₁p
          cases htr : (allTriples K).find? _ with
          | none => rw [htr] at h; simp at h
          | some tr =>
            rw [htr] at h; simp only [Option.map_some] at h
            injection h with heq; obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            obtain ⟨h1, h2⟩ := (isGoodMultiSepTriple_eq_true_iff ..).mp (List.find?_some htr)
            exact ⟨hr₁p.2, h1, h2⟩

/-- `findMultiRootSep` is computable in polynomial time. -/
theorem computableInPolyTime_findMultiRootSep :
    ComputableInPolyTime findMultiRootSep encWorkInst
      (encOption (encPair (encList encNat) (encPair (encList encNat) encNat))) := by
  unfold findMultiRootSep
  let encOut := encPair (encList encNat) (encPair (encList encNat) encNat)
  have hW := ComputableInPolyTime.id' (encIn := encWorkInst)
  have hV := encWorkInst_verts_polyTime hW
  have hE := encWorkInst_edges_polyTime hW
  have hR := encWorkInst_roots_polyTime hW
  have hisNil := natBeqPoly (ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hR)) (ComputableInPolyTime.const 0)
  have hr₀ := ComputableInPolyTime.listGetDWithInput hR (ComputableInPolyTime.const 0) 0
  have hr₀_not := boolNotPoly (computableInPolyTime_memNat.comp (hr₀.prod hV))
  have hrawE := ComputableInPolyTime.mapWithInput (f := fun (_ : WorkInst) e => e.1) hE
    ((ComputableInPolyTime.snd encWorkInst encWorkEdge).fst')
  have hcomps0 := computableInPolyTime_weakCompsAfter.comp
    ((hV.prod hrawE).prod (ComputableInPolyTime.const []))
  let encWC := encPair encWorkInst (encList encNat)
  have hT_c := encWorkInst_terminals_polyTime
    (ComputableInPolyTime.fst encWorkInst (encList encNat))
  have hC_c := ComputableInPolyTime.snd encWorkInst (encList encNat)
  have hfiltT := ComputableInPolyTime.filterWithInput (encIn := encWC)
    (test := fun q t => memNat t q.2) hT_c (computableInPolyTime_memNat.comp
      ((ComputableInPolyTime.snd encWC encNat).prod
        (hC_c.comp (ComputableInPolyTime.fst encWC encNat))))
  have htc := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hfiltT)
  have hlenT := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hT_c)
  have hheavy? := ComputableInPolyTime.findWithInput (encIn := encWorkInst)
    (encA := encList encNat) (test := fun W C =>
      let tc := (W.terminals.filter fun t => memNat t C).length
      decide (W.terminals.length < tc + tc)) hcomps0
    (ComputableInPolyTime.binary_lt.comp
      (hlenT.prod (ComputableInPolyTime.binary_add.comp (htc.prod htc))))
  have hsing := (ComputableInPolyTime.cons encNat).comp (hr₀.prod (ComputableInPolyTime.const []))
  have hsubsA := computableInPolyTime_buildSubInsts.comp ((hW.prod hsing).prod hr₀)
  have hlen_sub := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp
      (encWorkInst_terminals_polyTime (ComputableInPolyTime.snd encWorkInst encWorkInst)))
  have hlen_W0 := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp
      (encWorkInst_terminals_polyTime (ComputableInPolyTime.fst encWorkInst encWorkInst)))
  have hallA := ComputableInPolyTime.allWithInput
    (test := fun W sub =>
      decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)) hsubsA
    (ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.binary_add.comp (hlen_sub.prod hlen_sub)).prod hlen_W0))
  have hcaseA := hallA.ite ((ComputableInPolyTime.optionSome encOut).comp
    (hsing.prod ((ComputableInPolyTime.const []).prod hr₀))) (ComputableInPolyTime.const none)
  have helim := ComputableInPolyTime.optionElimWithInput (encA := encWorkInst)
    (encB := encList encNat) (encC := encOption encOut) (body := fun W K => findMultiSepOnComp W K)
    hheavy? hcaseA computableInPolyTime_findMultiSepOnComp
  exact hisNil.ite (ComputableInPolyTime.const none)
    (hr₀_not.ite (ComputableInPolyTime.const none) helim)

/-! ### Structural Helpers and Triple-to-Arborescence Construction -/

private theorem dart_endpoints' {G : Graph} (d : Dart G) :
    (d.vertex = (G.edges[d.1]).1 ∧ d.reverse.vertex = (G.edges[d.1]).2) ∨
    (d.vertex = (G.edges[d.1]).2 ∧ d.reverse.vertex = (G.edges[d.1]).1) := by
  have hve := Dart.edge_eq_vertices (G := G) d.1
  rcases d with ⟨e, _ | _⟩
  · exact Or.inl ⟨(congrArg Prod.fst hve).symm, (congrArg Prod.snd hve).symm⟩
  · exact Or.inr ⟨(congrArg Prod.snd hve).symm, (congrArg Prod.fst hve).symm⟩

private def revUWalk' {G : Graph} (p : List (Dart G)) : List (Dart G) :=
  (p.map Dart.reverse).reverse

private theorem revUWalk'_rev {G : Graph} (p : List (Dart G)) :
    revUWalk' (revUWalk' p) = p := by
  simp only [revUWalk', List.map_reverse, List.reverse_reverse, List.map_map]
  have hid : (Dart.reverse (G := G) ∘ Dart.reverse) = id := by
    funext d; exact Dart.reverse_reverse d
  rw [hid, List.map_id]

private theorem IsUWalk.toRevUWalk' {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) :
    IsUWalk G F v u (revUWalk' p) := by
  induction p generalizing u with
  | nil => rw [isUWalk_nil] at hp; subst hp; simp [revUWalk']
  | cons d ds ih =>
    rw [isUWalk_cons] at hp
    have hrev : revUWalk' (d :: ds) = revUWalk' ds ++ [d.reverse] := by simp [revUWalk']
    rw [hrev]
    refine (ih hp.2.2).append ?_
    rw [isUWalk_cons, isUWalk_nil]
    exact ⟨hp.1, rfl, by simpa [Dart.reverse_reverse] using hp.2.1⟩

private theorem uwalkVertices_append_eq' {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p q : List (Dart G)} (hp : IsUWalk G F u v p) :
    uwalkVertices G u (p ++ q) = (uwalkVertices G u p).dropLast ++ uwalkVertices G v q := by
  induction p generalizing u with
  | nil => rw [isUWalk_nil] at hp; subst hp; simp
  | cons d ds ih =>
    rw [isUWalk_cons] at hp
    have hne : uwalkVertices G d.reverse.vertex ds ≠ [] := by cases ds <;> simp
    simp only [List.cons_append, uwalkVertices_cons, List.dropLast_cons_of_ne_nil hne]
    exact congrArg (u :: ·) (ih hp.2.2)

private theorem uwalkVertices_revUWalk' {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) :
    uwalkVertices G v (revUWalk' p) = (uwalkVertices G u p).reverse := by
  induction p generalizing u with
  | nil => rw [isUWalk_nil] at hp; subst hp; simp [revUWalk']
  | cons d ds ih =>
    rw [isUWalk_cons] at hp
    have hrev : revUWalk' (d :: ds) = revUWalk' ds ++ [d.reverse] := by simp [revUWalk']
    rw [hrev, uwalkVertices_append_eq' hp.2.2.toRevUWalk', ih hp.2.2]
    have hne : (uwalkVertices G d.reverse.vertex ds).reverse ≠ [] := by cases ds <;> simp
    have hgl : (uwalkVertices G d.reverse.vertex ds).reverse.getLast hne = d.reverse.vertex := by
      have hs : (uwalkVertices G d.reverse.vertex ds).head? = some d.reverse.vertex := by
        cases ds <;> simp
      have hl : (uwalkVertices G d.reverse.vertex ds).reverse.getLast? =
          some d.reverse.vertex := by
        rw [List.getLast?_reverse]; exact hs
      rw [List.getLast?_eq_some_getLast hne] at hl; exact Option.some.inj hl
    have hdrop := List.dropLast_append_getLast hne
    rw [hgl] at hdrop
    simp only [uwalkVertices_cons, uwalkVertices_nil, Dart.reverse_reverse, hp.2.1,
      List.reverse_cons]
    calc (uwalkVertices G d.reverse.vertex ds).reverse.dropLast ++ [d.reverse.vertex, u]
        = ((uwalkVertices G d.reverse.vertex ds).reverse.dropLast ++
            [d.reverse.vertex]) ++ [u] := by
            simp [List.append_assoc]
      _ = (uwalkVertices G d.reverse.vertex ds).reverse ++ [u] := by rw [hdrop]

private theorem IsUPath.toRevUWalk' {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F u v p) : IsUPath G F v u (revUWalk' p) :=
  IsUPath.mk hp.isUWalk.toRevUWalk'
    (by rw [uwalkVertices_revUWalk' hp.isUWalk]; exact List.nodup_reverse.mpr hp.nodup_vertices)

private theorem split_isUPath_first' {G : Graph} {F : Finset (Fin G.edges.length)} {s t : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F s t p) {S : Finset ℕ}
    (hinter : ∃ x ∈ uwalkVertices G s p, x ∈ S) :
    ∃ (a : ℕ) (p₁ p₂ : List (Dart G)),
      a ∈ S ∧ p = p₁ ++ p₂ ∧ IsUPath G F s a p₁ ∧ IsUPath G F a t p₂ ∧
      ∀ x ∈ uwalkVertices G s p₁, x ∈ S → x = a := by
  induction p generalizing s with
  | nil =>
    have hst : s = t := isUWalk_nil.mp hp.isUWalk
    rcases hinter with ⟨x, hx, hxS⟩
    simp only [uwalkVertices_nil, List.mem_singleton] at hx
    subst hst; subst hx
    exact ⟨x, [], [], hxS, rfl, hp, hp, fun y hy _ => by simpa using hy⟩
  | cons d ds ih =>
    have hw := hp.isUWalk; rw [isUWalk_cons] at hw
    rcases hw with ⟨hd, hsrc, hrest⟩
    have hnd := hp.nodup_vertices; rw [uwalkVertices_cons, List.nodup_cons] at hnd
    by_cases hsS : s ∈ S
    · exact ⟨s, [], d :: ds, hsS, rfl,
        IsUPath.mk (by rw [isUWalk_nil]) (by simp), hp, fun y hy _ => by simpa using hy⟩
    · have hinter' : ∃ x ∈ uwalkVertices G d.reverse.vertex ds, x ∈ S := by
        rcases hinter with ⟨x, hx, hxS⟩
        rw [uwalkVertices_cons] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact (hsS hxS).elim
        · exact ⟨x, hx', hxS⟩
      obtain ⟨a, q₁, q₂, haS, hds, hq₁, hq₂, hfirst⟩ := ih (IsUPath.mk hrest hnd.2) hinter'
      have hs_not_q₁ : s ∉ uwalkVertices G d.reverse.vertex q₁ := by
        intro hmem; apply hnd.1; rw [hds, uwalkVertices_append_eq' hq₁.isUWalk, List.mem_append]
        by_cases hlast : s = a
        · subst hlast; exact Or.inr (start_mem_uwalkVertices G _ _)
        · have hne : uwalkVertices G d.reverse.vertex q₁ ≠ [] := by cases q₁ <;> simp
          have hgl : (uwalkVertices G d.reverse.vertex q₁).getLast hne = a := by
            have hgl? : (uwalkVertices G d.reverse.vertex q₁).getLast? = some a := by
              rw [← List.head?_reverse, ← uwalkVertices_revUWalk' hq₁.isUWalk]
              cases revUWalk' q₁ <;> simp
            rw [List.getLast?_eq_some_getLast hne] at hgl?; exact Option.some.inj hgl?
          have hdec := List.dropLast_append_getLast hne
          rw [← hdec, List.mem_append, List.mem_singleton, hgl] at hmem
          exact Or.inl (hmem.resolve_right hlast)
      refine ⟨a, d :: q₁, q₂, haS, by simp [hds],
        IsUPath.mk (by rw [isUWalk_cons]; exact ⟨hd, hsrc, hq₁.isUWalk⟩)
          (by rw [uwalkVertices_cons]; exact List.nodup_cons.mpr ⟨hs_not_q₁, hq₁.nodup_vertices⟩),
        hq₂, fun x hx hxS => ?_⟩
      rw [uwalkVertices_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (hsS hxS).elim
      · exact hfirst x hx' hxS

private theorem split_isUPath_first_last' {G : Graph} {F : Finset (Fin G.edges.length)} {s t : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F s t p) {S : Finset ℕ}
    (hinter : ∃ x ∈ uwalkVertices G s p, x ∈ S) :
    ∃ (a b : ℕ) (p₁ p₂ p₃ : List (Dart G)),
      a ∈ S ∧ b ∈ S ∧ p = p₁ ++ p₂ ++ p₃ ∧
      IsUPath G F s a p₁ ∧ IsUPath G F a b p₂ ∧ IsUPath G F b t p₃ ∧
      (∀ x ∈ uwalkVertices G s p₁, x ∈ S → x = a) ∧
      (∀ x ∈ uwalkVertices G b p₃, x ∈ S → x = b) := by
  obtain ⟨a, p₁, prest, haS, hp_eq, hp₁, hprest, hfirst⟩ := split_isUPath_first' hp hinter
  have hinter_rev : ∃ x ∈ uwalkVertices G t (revUWalk' prest), x ∈ S := by
    refine ⟨a, ?_, haS⟩
    rw [uwalkVertices_revUWalk' hprest.isUWalk, List.mem_reverse]
    exact start_mem_uwalkVertices G _ _
  obtain ⟨b, q₁, q₂, hbS, hrev_eq, hq₁, hq₂, hlast_rev⟩ :=
    split_isUPath_first' hprest.toRevUWalk' hinter_rev
  let p₂ := revUWalk' q₂
  let p₃ := revUWalk' q₁
  have hprest_eq : prest = p₂ ++ p₃ := by
    calc prest = revUWalk' (revUWalk' prest) := (revUWalk'_rev prest).symm
      _ = revUWalk' (q₁ ++ q₂) := by rw [hrev_eq]
      _ = p₂ ++ p₃ := by simp [p₂, p₃, revUWalk', List.map_append, List.reverse_append]
  refine ⟨a, b, p₁, p₂, p₃, haS, hbS, by rw [hp_eq, hprest_eq, List.append_assoc],
    hp₁, hq₂.toRevUWalk', hq₁.toRevUWalk', hfirst, fun x hx hxS => ?_⟩
  have hx' : x ∈ uwalkVertices G t q₁ := by
    have hq₁_eq : q₁ = revUWalk' p₃ := (revUWalk'_rev q₁).symm
    rw [hq₁_eq, uwalkVertices_revUWalk' hq₁.toRevUWalk'.isUWalk, List.mem_reverse]
    exact hx
  exact hlast_rev x hx' hxS

private theorem diwalkVertices_sublist_append {G : Graph} {F : Finset (Fin G.edges.length)}
    {a b : ℕ} {p₁ p₂ : List (Fin G.edges.length)} (hp₁ : IsDiwalk G F a b p₁) :
    (diwalkVertices G a p₁).Sublist (diwalkVertices G a (p₁ ++ p₂)) := by
  induction p₁ generalizing a with
  | nil =>
    rw [isDiwalk_nil] at hp₁; subst hp₁
    rw [List.nil_append, diwalkVertices_nil]
    cases p₂ with
    | nil => simp [diwalkVertices_nil]
    | cons e es =>
      rw [diwalkVertices_cons]
      exact List.Sublist.cons_cons _ (List.nil_sublist _)
  | cons e es ih =>
    rw [isDiwalk_cons] at hp₁
    rw [List.cons_append, diwalkVertices_cons, diwalkVertices_cons]
    exact List.Sublist.cons_cons _ (ih hp₁.2.2)

/-- Prefix closure of `PartialArborescence.subArborescence`. -/
private theorem subArborescence_dipath_subset {G : Graph} {r : ℕ}
    (B : PartialArborescence G r) (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ B.verts)
    {v : ℕ} (hv : v ∈ (B.subArborescence M hM).verts) :
    let hvB : v ∈ B.verts := (B.subArborescence_subset M hM).1 hv
    (diwalkVertices G r (B.dipath v hvB)).toFinset ⊆ (B.subArborescence M hM).verts ∧
    (B.dipath v hvB).toFinset ⊆ (B.subArborescence M hM).edges := by
  intro hvB
  rw [B.subArborescence_verts] at hv
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · have hnil : B.dipath v hvB = [] :=
      (B.dipath_eq_of_isDipath hvB (IsDipath.mk (by rw [isDiwalk_nil]) (by simp))).symm
    rw [hnil]
    exact ⟨by simp [B.subArborescence_verts], by simp⟩
  · obtain ⟨⟨m, hmM⟩, -, hvm⟩ := Finset.mem_biUnion.mp hv'
    have hdm := B.dipath_isDipath m (hM m hmM)
    obtain ⟨p₁, p₂, hpeq, hp₁, -⟩ := hdm.isDiwalk.split_at_vertex (List.mem_toFinset.mp hvm)
    have hsub := diwalkVertices_sublist_append (p₂ := p₂) hp₁
    have hnd₁ : (diwalkVertices G r p₁).Nodup :=
      (hpeq ▸ hdm.nodup_vertices).sublist hsub
    have hp₁_eq : B.dipath v hvB = p₁ :=
      (B.dipath_eq_of_isDipath hvB (IsDipath.mk hp₁ hnd₁)).symm
    rw [hp₁_eq]
    constructor
    · intro x hx
      rw [B.subArborescence_verts]
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨m, hmM⟩, Finset.mem_attach _ _, ?_⟩)
      rw [hpeq, List.mem_toFinset]
      exact hsub.subset (List.mem_toFinset.mp hx)
    · intro e he
      rw [B.subArborescence_edges]
      refine Finset.mem_biUnion.mpr ⟨⟨m, hmM⟩, Finset.mem_attach _ _, ?_⟩
      rw [hpeq, List.mem_toFinset, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp he)

/-- Given any triple `tr = (v₁, (v₂, v₃))` in `K` and a spanning tree `T'` of
`inducedGraph M.graph K.toFinset` extending the lifted multi-BFS arborescences `AK`, construct the
exact `MultiRootedPartialArborescence T` realized by `extractMultiSepTriple`, with `T.verts`
matching `res.1.toFinset`, `T.arbEdges` represented by `res.2`, and
`edgeSetCost M.cost T.arbEdges ≤ 4 * T.usedRoots.card * W.est`. -/
theorem multiSep_of_triple (W : WorkInst) (hwf : W.WellFormed)
    (costs : List ℕ) (hids : W.OrigIdsValid costs)
    (hdist : ∀ v ∈ W.verts,
      distFromSet (W.toMRDSTInstance hwf).graph (W.toMRDSTInstance hwf).cost
        (W.toMRDSTInstance hwf).roots v ≤ ((W.est : ℝ) : WithTop ℝ))
    (K : List ℕ) (hK_sub : ∀ v ∈ K, v ∈ W.verts)
    (hK_closed : ∀ {a b : ℕ}, a ∈ K.toFinset →
      WeaklyReachable (W.toMRDSTInstance hwf).graph Finset.univ a b →
      b ∈ (W.toMRDSTInstance hwf).graph.vertices → b ∈ K.toFinset)
    (r₁ : ℕ) (hr₁R : r₁ ∈ (W.toMRDSTInstance hwf).roots) (hr₁K : r₁ ∈ K)
    (A : (r : ℕ) → r ∈ (W.toMRDSTInstance hwf).roots →
      PartialArborescence (W.toMRDSTInstance hwf).graph r)
    (hA_verts : ∀ r (hr : r ∈ (W.toMRDSTInstance hwf).roots) v, v ∈ (A r hr).verts ↔
      v ∈ W.verts ∧ ((multiBFS W.verts W.edges W.roots).getD (W.verts.idxOf v) none).isSome = true ∧
        (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots) v).2 = r)
    (hA_disj : ∀ r₁ (h₁ : r₁ ∈ (W.toMRDSTInstance hwf).roots)
      r₂ (h₂ : r₂ ∈ (W.toMRDSTInstance hwf).roots), r₁ ≠ r₂ →
      Disjoint (A r₁ h₁).verts (A r₂ h₂).verts)
    (hA_cov : ∀ v ∈ W.verts, ∃ r, ∃ hr : r ∈ (W.toMRDSTInstance hwf).roots, v ∈ (A r hr).verts)
    (hA_tr : ∀ r (hr : r ∈ (W.toMRDSTInstance hwf).roots) v, v ∈ (A r hr).verts →
      ∃ (hp_lt : ∀ idx ∈ (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots) v).1.2.1,
          idx < (W.toMRDSTInstance hwf).graph.edges.length),
        let q : List (Fin (W.toMRDSTInstance hwf).graph.edges.length) :=
          (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots) v).1.2.1.attach.map
            fun x => ⟨x.1, hp_lt x.1 x.2⟩
        IsDipath (W.toMRDSTInstance hwf).graph (A r hr).edges r v q ∧
        (walkCost (W.toMRDSTInstance hwf).cost q : WithTop ℝ) =
          distFromSet (W.toMRDSTInstance hwf).graph (W.toMRDSTInstance hwf).cost
            (W.toMRDSTInstance hwf).roots v)
    (eMap : Fin (inducedGraph (W.toMRDSTInstance hwf).graph K.toFinset).edges.length ≃
      {e : Fin (W.toMRDSTInstance hwf).graph.edges.length //
        ((W.toMRDSTInstance hwf).graph.edges[e]).1 ∈ K.toFinset ∧
        ((W.toMRDSTInstance hwf).graph.edges[e]).2 ∈ K.toFinset})
    (heMap : ∀ j, (inducedGraph (W.toMRDSTInstance hwf).graph K.toFinset).edges[j] =
      (W.toMRDSTInstance hwf).graph.edges[(eMap j).1])
    (T' : SpanningTree (inducedGraph (W.toMRDSTInstance hwf).graph K.toFinset) r₁)
    (hAKsubT' : ∀ r (hr : r ∈ (W.toMRDSTInstance hwf).roots.filter (· ∈ K.toFinset)),
      (liftArbToInduced (A r (Finset.mem_filter.mp hr).1) (fun v hv => by
          have hrK : r ∈ K.toFinset := (Finset.mem_filter.mp hr).2
          have hrv := ((A r (Finset.mem_filter.mp hr).1).weaklyReachable hv).mono
            (Finset.subset_univ _)
          exact hK_closed hrK hrv ((A r (Finset.mem_filter.mp hr).1).verts_sub v hv))
        eMap heMap).edges ⊆ T'.edges)
    (edgesT : List WorkEdge) (treeTbl : List BfsEntry)
    (htree_tr : ∀ v ∈ K, (traceBfs K edgesT treeTbl v).1.1.toFinset = treePathVerts T' r₁ v)
    (tr : ℕ × (ℕ × ℕ)) (hv₁ : tr.1 ∈ K) (hv₂ : tr.2.1 ∈ K) (hv₃ : tr.2.2 ∈ K) :
    let M := W.toMRDSTInstance hwf
    let tbl := multiBFS W.verts W.edges W.roots
    let res := extractMultiSepTriple W tbl K edgesT treeTbl tr
    ∃ T : MultiRootedPartialArborescence M.graph M.roots,
      r₁ ∈ T.verts ∧
      res.1.toFinset = T.verts ∧
      (treePathVerts T' r₁ tr.1 ∪ treePathVerts T' r₁ tr.2.1 ∪ treePathVerts T' r₁ tr.2.2) ⊆
        T.verts ∧
      MaskRepresents W hwf costs.length (maskOfIds costs.length res.2) T.arbEdges ∧
      edgeSetCost M.cost T.arbEdges ≤ 4 * (T.usedRoots.card : ℝ) * (W.est : ℝ) := by
  intro M tbl res
  classical
  let GK : Graph := inducedGraph M.graph K.toFinset
  have hVK : ValidGraph GK := validGraph_inducedGraph M.graph K.toFinset
  have hGK_verts : ∀ v, v ∈ GK.vertices ↔ v ∈ K.toFinset := fun _ => Finset.mem_toList
  let rootsK : Finset ℕ := M.roots.filter (· ∈ K.toFinset)
  have hA_in_K : ∀ r (hr : r ∈ rootsK), (A r (Finset.mem_filter.mp hr).1).verts ⊆ K.toFinset := by
    intro r hr v hv
    exact hK_closed (Finset.mem_filter.mp hr).2
      (((A r (Finset.mem_filter.mp hr).1).weaklyReachable hv).mono (Finset.subset_univ _))
      ((A r (Finset.mem_filter.mp hr).1).verts_sub v hv)
  let AK : ∀ r ∈ rootsK, PartialArborescence GK r := fun r hr =>
    liftArbToInduced (A r (Finset.mem_filter.mp hr).1) (hA_in_K r hr) eMap heMap
  have hAK_disj : ∀ a (ha : a ∈ rootsK) b (hb : b ∈ rootsK), a ≠ b →
      Disjoint (AK a ha).verts (AK b hb).verts := fun a ha b hb hne =>
    hA_disj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hAK_cov : ∀ v ∈ GK.vertices, ∃ r, ∃ hr : r ∈ rootsK, v ∈ (AK r hr).verts := by
    intro v hv
    have hvK : v ∈ K.toFinset := (hGK_verts v).mp hv
    obtain ⟨r, hrI, hvA⟩ := hA_cov v (hK_sub v (List.mem_toFinset.mp hvK))
    have hrK : r ∈ K.toFinset := hK_closed hvK
      (((A r hrI).weaklyReachable hvA).mono (Finset.subset_univ _)).symm (M.roots_sub r hrI)
    exact ⟨r, Finset.mem_filter.mpr ⟨hrI, hrK⟩, hvA⟩
  have hr₁_rootsK : r₁ ∈ rootsK := Finset.mem_filter.mpr ⟨hr₁R, List.mem_toFinset.mpr hr₁K⟩
  let AKedges : Finset (Fin GK.edges.length) := rootsK.attach.biUnion fun x => (AK x.1 x.2).edges
  obtain ⟨P₁, hP₁⟩ := T'.exists_isUPath T'.root_mem ((hGK_verts _).mpr (List.mem_toFinset.mpr hv₁))
  obtain ⟨P₂, hP₂⟩ := T'.exists_isUPath T'.root_mem ((hGK_verts _).mpr (List.mem_toFinset.mpr hv₂))
  obtain ⟨P₃, hP₃⟩ := T'.exists_isUPath T'.root_mem ((hGK_verts _).mpr (List.mem_toFinset.mpr hv₃))
  let S_tree : Finset ℕ :=
    treePathVerts T' r₁ tr.1 ∪ treePathVerts T' r₁ tr.2.1 ∪ treePathVerts T' r₁ tr.2.2
  have hP₁_v : (uwalkVertices GK r₁ P₁).toFinset = treePathVerts T' r₁ tr.1 :=
    T'.uwalkVertices_eq_treePathVerts T'.root_mem
      ((hGK_verts _).mpr (List.mem_toFinset.mpr hv₁)) hP₁
  have hP₂_v : (uwalkVertices GK r₁ P₂).toFinset = treePathVerts T' r₁ tr.2.1 :=
    T'.uwalkVertices_eq_treePathVerts T'.root_mem
      ((hGK_verts _).mpr (List.mem_toFinset.mpr hv₂)) hP₂
  have hP₃_v : (uwalkVertices GK r₁ P₃).toFinset = treePathVerts T' r₁ tr.2.2 :=
    T'.uwalkVertices_eq_treePathVerts T'.root_mem
      ((hGK_verts _).mpr (List.mem_toFinset.mpr hv₃)) hP₃
  let hits (r : ℕ) (hr : r ∈ rootsK) (P : List (Dart GK)) : Prop :=
    ∃ x ∈ uwalkVertices GK r₁ P, x ∈ (AK r hr).verts
  let entryOf (r : ℕ) (hr : r ∈ rootsK) {v : ℕ} (P : List (Dart GK))
      (hP : IsUPath GK T'.edges r₁ v P) (hh : hits r hr P) : ℕ :=
    Classical.choose (split_isUPath_first_last' hP hh)
  let exitOf (r : ℕ) (hr : r ∈ rootsK) {v : ℕ} (P : List (Dart GK))
      (hP : IsUPath GK T'.edges r₁ v P) (hh : hits r hr P) : ℕ :=
    Classical.choose (Classical.choose_spec (split_isUPath_first_last' hP hh))
  have hsplit_spec : ∀ (r : ℕ) (hr : r ∈ rootsK) {v : ℕ} (P : List (Dart GK))
      (hP : IsUPath GK T'.edges r₁ v P) (hh : hits r hr P),
      ∃ p₁ p₂ p₃ : List (Dart GK),
        entryOf r hr P hP hh ∈ (AK r hr).verts ∧ exitOf r hr P hP hh ∈ (AK r hr).verts ∧
        P = p₁ ++ p₂ ++ p₃ ∧
        IsUPath GK T'.edges r₁ (entryOf r hr P hP hh) p₁ ∧
        IsUPath GK T'.edges (entryOf r hr P hP hh) (exitOf r hr P hP hh) p₂ ∧
        IsUPath GK T'.edges (exitOf r hr P hP hh) v p₃ ∧
        (∀ x ∈ uwalkVertices GK r₁ p₁, x ∈ (AK r hr).verts → x = entryOf r hr P hP hh) ∧
        (∀ x ∈ uwalkVertices GK (exitOf r hr P hP hh) p₃, x ∈ (AK r hr).verts →
          x = exitOf r hr P hP hh) := fun r hr _ P hP hh =>
    Classical.choose_spec (Classical.choose_spec (split_isUPath_first_last' hP hh))
  let optSet (P : Prop) [Decidable P] (f : P → ℕ) : Finset ℕ := if h : P then {f h} else ∅
  have optSet_card : ∀ (P : Prop) [Decidable P] (f : P → ℕ), (optSet P f).card ≤ 1 := by
    intro P _ f; dsimp only [optSet]; split_ifs <;> simp
  have mem_optSet : ∀ {P : Prop} [Decidable P] {f : P → ℕ} {x : ℕ},
      x ∈ optSet P f → ∃ h : P, x = f h := by
    intro P _ f x hx; dsimp only [optSet] at hx
    split_ifs at hx with h
    · exact ⟨h, Finset.mem_singleton.mp hx⟩
    · exact (Finset.notMem_empty _ hx).elim
  let Aset (r : ℕ) (hr : r ∈ rootsK) : Finset ℕ :=
    optSet (hits r hr P₁) (entryOf r hr P₁ hP₁) ∪
    optSet (hits r hr P₂) (entryOf r hr P₂ hP₂) ∪
    optSet (hits r hr P₃) (entryOf r hr P₃ hP₃)
  let Bset (r : ℕ) (hr : r ∈ rootsK) : Finset ℕ :=
    optSet (hits r hr P₁) (exitOf r hr P₁ hP₁) ∪
    optSet (hits r hr P₂) (exitOf r hr P₂ hP₂) ∪
    optSet (hits r hr P₃) (exitOf r hr P₃ hP₃)
  let Mset (r : ℕ) (hr : r ∈ rootsK) : Finset ℕ := Aset r hr ∪ Bset r hr
  have hMset_sub : ∀ r (hr : r ∈ rootsK), ∀ m ∈ Mset r hr, m ∈ (AK r hr).verts := by
    intro r hr m hm
    simp only [Mset, Aset, Bset, Finset.mem_union] at hm
    rcases hm with ((h | h) | h) | ((h | h) | h)
    · obtain ⟨hh, rfl⟩ := mem_optSet h
      obtain ⟨_, _, _, ha, _⟩ := hsplit_spec r hr P₁ hP₁ hh; exact ha
    · obtain ⟨hh, rfl⟩ := mem_optSet h
      obtain ⟨_, _, _, ha, _⟩ := hsplit_spec r hr P₂ hP₂ hh; exact ha
    · obtain ⟨hh, rfl⟩ := mem_optSet h
      obtain ⟨_, _, _, ha, _⟩ := hsplit_spec r hr P₃ hP₃ hh; exact ha
    · obtain ⟨hh, rfl⟩ := mem_optSet h
      obtain ⟨_, _, _, _, hb, _⟩ := hsplit_spec r hr P₁ hP₁ hh; exact hb
    · obtain ⟨hh, rfl⟩ := mem_optSet h
      obtain ⟨_, _, _, _, hb, _⟩ := hsplit_spec r hr P₂ hP₂ hh; exact hb
    · obtain ⟨hh, rfl⟩ := mem_optSet h
      obtain ⟨_, _, _, _, hb, _⟩ := hsplit_spec r hr P₃ hP₃ hh; exact hb
  have hMset_in_S : ∀ r (hr : r ∈ rootsK), ∀ m ∈ Mset r hr, m ∈ S_tree := by
    intro r hr m hm
    have hmem_of : ∀ {v : ℕ} (P : List (Dart GK)) (hP : IsUPath GK T'.edges r₁ v P)
        (hh : hits r hr P),
        entryOf r hr P hP hh ∈ uwalkVertices GK r₁ P ∧
        exitOf r hr P hP hh ∈ uwalkVertices GK r₁ P := by
      intro v P hP hh
      obtain ⟨p₁, p₂, p₃, -, -, hPeq, hp₁, hp₂, hp₃, -, -⟩ := hsplit_spec r hr P hP hh
      have hPv : uwalkVertices GK r₁ P = uwalkVertices GK r₁ (p₁ ++ p₂ ++ p₃) :=
        congrArg (uwalkVertices GK r₁) hPeq
      rw [hPv]
      constructor
      · rw [List.append_assoc, uwalkVertices_append_eq' hp₁.isUWalk, List.mem_append]
        exact Or.inr (start_mem_uwalkVertices GK _ _)
      · rw [uwalkVertices_append_eq' (hp₁.isUWalk.append hp₂.isUWalk), List.mem_append]
        exact Or.inr (start_mem_uwalkVertices GK _ _)
    simp only [Mset, Aset, Bset, Finset.mem_union] at hm
    simp only [S_tree, Finset.mem_union, ← hP₁_v, ← hP₂_v, ← hP₃_v, List.mem_toFinset]
    rcases hm with ((h | h) | h) | ((h | h) | h)
    · obtain ⟨hh, rfl⟩ := mem_optSet h; exact Or.inl (Or.inl (hmem_of P₁ hP₁ hh).1)
    · obtain ⟨hh, rfl⟩ := mem_optSet h; exact Or.inl (Or.inr (hmem_of P₂ hP₂ hh).1)
    · obtain ⟨hh, rfl⟩ := mem_optSet h; exact Or.inr (hmem_of P₃ hP₃ hh).1
    · obtain ⟨hh, rfl⟩ := mem_optSet h; exact Or.inl (Or.inl (hmem_of P₁ hP₁ hh).2)
    · obtain ⟨hh, rfl⟩ := mem_optSet h; exact Or.inl (Or.inr (hmem_of P₂ hP₂ hh).2)
    · obtain ⟨hh, rfl⟩ := mem_optSet h; exact Or.inr (hmem_of P₃ hP₃ hh).2
  have hMset_card : ∀ r (hr : r ∈ rootsK), (Mset r hr).card ≤ 4 := by
    intro r hr
    have hA_card : (Aset r hr).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      have hpath_of : ∀ z ∈ Aset r hr,
          ∃ p : List (Dart GK), z ∈ (AK r hr).verts ∧ IsUPath GK T'.edges r₁ z p ∧
            ∀ w ∈ uwalkVertices GK r₁ p, w ∈ (AK r hr).verts → w = z := by
        intro z hz
        simp only [Aset, Finset.mem_union] at hz
        rcases hz with (h | h) | h
        · obtain ⟨hh, rfl⟩ := mem_optSet h
          obtain ⟨p₁, _, _, ha, _, _, hp₁, _, _, hf, _⟩ := hsplit_spec r hr P₁ hP₁ hh
          exact ⟨p₁, ha, hp₁, hf⟩
        · obtain ⟨hh, rfl⟩ := mem_optSet h
          obtain ⟨p₁, _, _, ha, _, _, hp₁, _, _, hf, _⟩ := hsplit_spec r hr P₂ hP₂ hh
          exact ⟨p₁, ha, hp₁, hf⟩
        · obtain ⟨hh, rfl⟩ := mem_optSet h
          obtain ⟨p₁, _, _, ha, _, _, hp₁, _, _, hf, _⟩ := hsplit_spec r hr P₃ hP₃ hh
          exact ⟨p₁, ha, hp₁, hf⟩
      obtain ⟨px, hxA, hpx, hfx⟩ := hpath_of x hx
      obtain ⟨py, hyA, hpy, hfy⟩ := hpath_of y hy
      exact unique_entry_vertex T' (AK r hr) (hAKsubT' r hr) hxA hyA hpx hpy hfx hfy
    have hB_card : (Bset r hr).card ≤ 3 := by
      have h1 := optSet_card (hits r hr P₁) (exitOf r hr P₁ hP₁)
      have h2 := optSet_card (hits r hr P₂) (exitOf r hr P₂ hP₂)
      have h3 := optSet_card (hits r hr P₃) (exitOf r hr P₃ hP₃)
      have hu1 := Finset.card_union_le
        (optSet (hits r hr P₁) (exitOf r hr P₁ hP₁) ∪
          optSet (hits r hr P₂) (exitOf r hr P₂ hP₂))
        (optSet (hits r hr P₃) (exitOf r hr P₃ hP₃))
      have hu2 := Finset.card_union_le
        (optSet (hits r hr P₁) (exitOf r hr P₁ hP₁))
        (optSet (hits r hr P₂) (exitOf r hr P₂ hP₂))
      dsimp only [Bset]; omega
    calc (Mset r hr).card ≤ (Aset r hr).card + (Bset r hr).card := Finset.card_union_le _ _
      _ ≤ 1 + 3 := Nat.add_le_add hA_card hB_card
      _ = 4 := rfl
  let U : Finset ℕ := rootsK.filter fun r =>
    ∃ hr : r ∈ rootsK, hits r hr P₁ ∨ hits r hr P₂ ∨ hits r hr P₃
  have hU_sub_rootsK : U ⊆ rootsK := Finset.filter_subset _ _
  have hU_sub_roots : U ⊆ M.roots := hU_sub_rootsK.trans (Finset.filter_subset _ _)
  have hr₁U : r₁ ∈ U := Finset.mem_filter.mpr
    ⟨hr₁_rootsK, hr₁_rootsK,
      Or.inl ⟨r₁, start_mem_uwalkVertices GK _ _, (AK r₁ hr₁_rootsK).root_mem⟩⟩
  have hMset_subG : ∀ r (hr : r ∈ rootsK), ∀ m ∈ Mset r hr,
      m ∈ (A r (Finset.mem_filter.mp hr).1).verts := hMset_sub
  let TK : ∀ r ∈ U, PartialArborescence GK r := fun r hr =>
    (AK r (hU_sub_rootsK hr)).subArborescence (Mset r (hU_sub_rootsK hr))
      (hMset_sub r (hU_sub_rootsK hr))
  let TG : ∀ r ∈ U, PartialArborescence M.graph r := fun r hr =>
    (A r (hU_sub_roots hr)).subArborescence (Mset r (hU_sub_rootsK hr))
      (hMset_subG r (hU_sub_rootsK hr))
  have hTK_TG : ∀ r (hr : r ∈ U),
      (TK r hr).verts = (TG r hr).verts ∧
      ((TK r hr).edges.image fun j => (eMap j).1) = (TG r hr).edges := fun r hr =>
    liftArbToInduced_subArborescence (A r (hU_sub_roots hr))
      (hA_in_K r (hU_sub_rootsK hr)) eMap heMap
      (Mset r (hU_sub_rootsK hr)) (hMset_subG r (hU_sub_rootsK hr))
  let TKverts : Finset ℕ := U.attach.biUnion fun x => (TK x.1 x.2).verts
  let TKedges : Finset (Fin GK.edges.length) := U.attach.biUnion fun x => (TK x.1 x.2).edges
  let PedgesK : Finset (Fin GK.edges.length) :=
    (P₁.map Prod.fst).toFinset ∪ (P₂.map Prod.fst).toFinset ∪ (P₃.map Prod.fst).toFinset
  let FK : Finset (Fin GK.edges.length) := PedgesK \ AKedges
  have hsingle : ∀ {v : ℕ} (P : List (Dart GK)) (hP : IsUPath GK T'.edges r₁ v P)
      (hdP : ∀ d ∈ P, d.1 ∈ PedgesK)
      (hmark : ∀ r (hr : r ∈ rootsK) (hh : hits r hr P),
        r ∈ U ∧ entryOf r hr P hP hh ∈ Mset r hr ∧ exitOf r hr P hP hh ∈ Mset r hr),
      (∀ x ∈ uwalkVertices GK r₁ P, x ∈ TKverts) ∧
      (∀ d ∈ P, d.1 ∈ FK ∪ TKedges) := by
    intro v P hP hdP hmark
    have hvert_in : ∀ x ∈ uwalkVertices GK r₁ P, x ∈ TKverts := by
      intro x hx
      have hxV : x ∈ GK.vertices := by
        have hwalk_v : ∀ {u w : ℕ} {l : List (Dart GK)}, IsUWalk GK T'.edges u w l →
            u ∈ GK.vertices → ∀ y ∈ uwalkVertices GK u l, y ∈ GK.vertices := by
          intro u w l hl hu y hy
          induction l generalizing u with
          | nil => simp only [uwalkVertices_nil, List.mem_singleton] at hy; exact hy ▸ hu
          | cons d ds ih =>
            rw [isUWalk_cons] at hl; rw [uwalkVertices_cons] at hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hu
            · have hdV : d.reverse.vertex ∈ GK.vertices := by
                rcases dart_endpoints' d with ⟨_, h2⟩ | ⟨_, h1⟩
                · exact h2.symm ▸ (hVK.endpoints_mem d.1).2
                · exact h1.symm ▸ (hVK.endpoints_mem d.1).1
              exact ih hl.2.2 hdV hy'
        exact hwalk_v hP.isUWalk T'.root_mem x hx
      obtain ⟨r, hrK, hxA⟩ := hAK_cov x hxV
      have hh : hits r hrK P := ⟨x, hx, hxA⟩
      obtain ⟨hrU, haM, hbM⟩ := hmark r hrK hh
      obtain ⟨p₁, p₂, p₃, haA, hbA, hPeq, hp₁, hp₂, hp₃, hfirst, hlast⟩ :=
        hsplit_spec r hrK P hP hh
      have hx_p₂ : x ∈ uwalkVertices GK (entryOf r hrK P hP hh) p₂ := by
        rw [hPeq] at hx
        rcases (hp₁.isUWalk.append hp₂.isUWalk).mem_uwalkVertices_append hx with h12 | h3
        · rcases hp₁.isUWalk.mem_uwalkVertices_append h12 with h1 | h2
          · exact (hfirst x h1 hxA) ▸ start_mem_uwalkVertices GK _ _
          · exact h2
        · exact (hlast x h3 hxA) ▸ hp₂.isUWalk.end_mem_uwalkVertices
      have hx_sub2 := (tree_subpath_in_arborescence T' (AK r hrK) (hAKsubT' r hrK)
        haA hbA hp₂).1 x hx_p₂
      have hM2 : ∀ m ∈ ({entryOf r hrK P hP hh, exitOf r hrK P hP hh} : Finset ℕ),
          m ∈ (AK r hrK).verts := fun m hm => by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact haA
        · rw [Finset.mem_singleton.mp hm']; exact hbA
      have hsub_verts : ∀ y ∈ ((AK r hrK).subArborescence
          {entryOf r hrK P hP hh, exitOf r hrK P hP hh} hM2).verts, y ∈ (TK r hrU).verts := by
        intro y hy
        rw [PartialArborescence.subArborescence_verts] at hy ⊢
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_insert_self y _
        · obtain ⟨⟨m, hm⟩, -, hym⟩ := Finset.mem_biUnion.mp hy'
          have hmM : m ∈ Mset r hrK := by
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact haM
            · rw [Finset.mem_singleton.mp hm']; exact hbM
          exact Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨⟨m, hmM⟩, Finset.mem_attach _ _, hym⟩)
      exact Finset.mem_biUnion.mpr ⟨⟨r, hrU⟩, Finset.mem_attach _ _, hsub_verts x hx_sub2⟩
    refine ⟨hvert_in, fun d hd => ?_⟩
    by_cases hdA : d.1 ∈ AKedges
    · refine Finset.mem_union_right _ ?_
      obtain ⟨⟨r, hrK⟩, -, hdr⟩ := Finset.mem_biUnion.mp hdA
      have hd_verts := hP.isUWalk.dart_vertices_mem hd
      have hd_inA : d.vertex ∈ (AK r hrK).verts ∧ d.reverse.vertex ∈ (AK r hrK).verts := by
        have hin := (AK r hrK).edges_in d.1 hdr
        rcases dart_endpoints' d with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.symm ▸ hin.1, h2.symm ▸ hin.2⟩
        · exact ⟨h1.symm ▸ hin.2, h2.symm ▸ hin.1⟩
      have hh : hits r hrK P := ⟨d.vertex, hd_verts.1, hd_inA.1⟩
      obtain ⟨hrU, haM, hbM⟩ := hmark r hrK hh
      obtain ⟨p₁, p₂, p₃, haA, hbA, hPeq, hp₁, hp₂, hp₃, hfirst, hlast⟩ :=
        hsplit_spec r hrK P hP hh
      have hd_ne : d.vertex ≠ d.reverse.vertex := by
        have hstep : ∀ {u w : ℕ} {l : List (Dart GK)},
            IsUPath GK T'.edges u w l → d ∈ l → d.vertex ≠ d.reverse.vertex := by
          intro u w l hl hdl
          induction l generalizing u with
          | nil => cases hdl
          | cons a as ih =>
            have hw := hl.isUWalk; rw [isUWalk_cons] at hw
            have hnd := hl.nodup_vertices; rw [uwalkVertices_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp hdl with rfl | hdl'
            · intro heq; exact hnd.1 (hw.2.1 ▸ heq ▸ start_mem_uwalkVertices GK _ _)
            · exact ih (IsUPath.mk hw.2.2 hnd.2) hdl'
        exact hstep hP hd
      have hd_in_p₂ : d ∈ p₂ := by
        rw [hPeq, List.mem_append, List.mem_append] at hd
        rcases hd with (hd1 | hd2) | hd3
        · exfalso
          have h1 := hp₁.isUWalk.dart_vertices_mem hd1
          exact hd_ne ((hfirst _ h1.1 hd_inA.1).trans (hfirst _ h1.2 hd_inA.2).symm)
        · exact hd2
        · exfalso
          have h3 := hp₃.isUWalk.dart_vertices_mem hd3
          exact hd_ne ((hlast _ h3.1 hd_inA.1).trans (hlast _ h3.2 hd_inA.2).symm)
      have hd_sub2 := (tree_subpath_in_arborescence T' (AK r hrK) (hAKsubT' r hrK)
        haA hbA hp₂).2 d hd_in_p₂
      have hM2 : ∀ m ∈ ({entryOf r hrK P hP hh, exitOf r hrK P hP hh} : Finset ℕ),
          m ∈ (AK r hrK).verts := fun m hm => by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact haA
        · rw [Finset.mem_singleton.mp hm']; exact hbA
      have hsub_edges : ∀ e ∈ ((AK r hrK).subArborescence
          {entryOf r hrK P hP hh, exitOf r hrK P hP hh} hM2).edges, e ∈ (TK r hrU).edges := by
        intro e he
        rw [PartialArborescence.subArborescence_edges] at he ⊢
        obtain ⟨⟨m, hm⟩, -, hem⟩ := Finset.mem_biUnion.mp he
        have hmM : m ∈ Mset r hrK := by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact haM
          · rw [Finset.mem_singleton.mp hm']; exact hbM
        exact Finset.mem_biUnion.mpr ⟨⟨m, hmM⟩, Finset.mem_attach _ _, hem⟩
      exact Finset.mem_biUnion.mpr ⟨⟨r, hrU⟩, Finset.mem_attach _ _, hsub_edges d.1 hd_sub2⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hdP d hd, hdA⟩)
  have hP₁_cov := hsingle P₁ hP₁
    (fun d hd => Finset.mem_union_left _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map_of_mem hd))))
    (fun r hr hh => ⟨Finset.mem_filter.mpr ⟨hr, hr, Or.inl hh⟩,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (by simp [optSet, hh]))),
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (by simp [optSet, hh])))⟩)
  have hP₂_cov := hsingle P₂ hP₂
    (fun d hd => Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map_of_mem hd))))
    (fun r hr hh => ⟨Finset.mem_filter.mpr ⟨hr, hr, Or.inr (Or.inl hh)⟩,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (by simp [optSet, hh]))),
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (by simp [optSet, hh])))⟩)
  have hP₃_cov := hsingle P₃ hP₃
    (fun d hd => Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hd)))
    (fun r hr hh => ⟨Finset.mem_filter.mpr ⟨hr, hr, Or.inr (Or.inr hh)⟩,
      Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [optSet, hh])),
      Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [optSet, hh]))⟩)
  have hStree_sub : S_tree ⊆ TKverts := by
    intro x hx
    simp only [S_tree, Finset.mem_union, ← hP₁_v, ← hP₂_v, ← hP₃_v, List.mem_toFinset] at hx
    rcases hx with (h1 | h2) | h3
    · exact hP₁_cov.1 x h1
    · exact hP₂_cov.1 x h2
    · exact hP₃_cov.1 x h3
  have hFK_in : ∀ j ∈ FK, (GK.edges[j]).1 ∈ TKverts ∧ (GK.edges[j]).2 ∈ TKverts := by
    intro j hj
    have hjP : j ∈ PedgesK := (Finset.mem_sdiff.mp hj).1
    have hfrom : ∀ {v : ℕ} (P : List (Dart GK)), IsUPath GK T'.edges r₁ v P →
        (∀ x ∈ uwalkVertices GK r₁ P, x ∈ TKverts) → j ∈ P.map Prod.fst →
        (GK.edges[j]).1 ∈ TKverts ∧ (GK.edges[j]).2 ∈ TKverts := by
      intro v P hP hcovP hmem
      obtain ⟨d, hdP, rfl⟩ := List.mem_map.mp hmem
      have hv := hP.isUWalk.dart_vertices_mem hdP
      rcases dart_endpoints' d with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hcovP _ hv.1, h2 ▸ hcovP _ hv.2⟩
      · exact ⟨h2 ▸ hcovP _ hv.2, h1 ▸ hcovP _ hv.1⟩
    simp only [PedgesK, Finset.mem_union, List.mem_toFinset] at hjP
    rcases hjP with (h1 | h2) | h3
    · exact hfrom P₁ hP₁ hP₁_cov.1 h1
    · exact hfrom P₂ hP₂ hP₂_cov.1 h2
    · exact hfrom P₃ hP₃ hP₃_cov.1 h3
  have hwalk_reach : ∀ {E : Finset (Fin GK.edges.length)} {a b : ℕ} {l : List (Dart GK)},
      IsUWalk GK E a b l → ∀ x ∈ uwalkVertices GK a l, WeaklyReachable GK E a x := by
    intro E a b l hl x hx
    induction l generalizing a with
    | nil =>
      simp only [uwalkVertices_nil, List.mem_singleton] at hx; subst hx
      exact WeaklyReachable.refl _ _ _
    | cons d ds ih =>
      rw [isUWalk_cons] at hl; rw [uwalkVertices_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact WeaklyReachable.refl _ _ _
      · have hstep : WeaklyReachable GK E a d.reverse.vertex := by
          rw [weaklyReachable_iff]
          refine Relation.ReflTransGen.single (by
            rw [weakAdj_iff]; refine ⟨d.1, hl.1, ?_⟩
            rcases dart_endpoints' d with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1.symm.trans hl.2.1, h2.symm⟩
            · exact Or.inr ⟨h2.symm, h1.symm.trans hl.2.1⟩)
        exact hstep.trans (ih hl.2.2 hx')
  have hwalk_relabel : ∀ {v : ℕ} {P : List (Dart GK)},
      IsUWalk GK T'.edges r₁ v P → (∀ d ∈ P, d.1 ∈ FK ∪ TKedges) →
      IsUWalk GK (FK ∪ TKedges) r₁ v P := by
    intro v P
    have hgen : ∀ {a : ℕ} {l : List (Dart GK)},
        IsUWalk GK T'.edges a v l → (∀ d ∈ l, d.1 ∈ FK ∪ TKedges) →
        IsUWalk GK (FK ∪ TKedges) a v l := by
      intro a l hl hle
      induction l generalizing a with
      | nil => rw [isUWalk_nil] at hl ⊢; exact hl
      | cons d ds ih =>
        rw [isUWalk_cons] at hl ⊢
        exact ⟨hle d List.mem_cons_self, hl.2.1,
          ih hl.2.2 fun x hx => hle x (List.mem_cons_of_mem d hx)⟩
    exact hgen
  have hTK_conn : ∀ v ∈ TKverts, WeaklyReachable GK (FK ∪ TKedges) r₁ v := by
    have hfrom_hit : ∀ {r : ℕ} (hrU : r ∈ U) {v : ℕ} (hvTK : v ∈ (TK r hrU).verts)
        {w : ℕ} (P : List (Dart GK)) (hP : IsUPath GK T'.edges r₁ w P)
        (hcovP : (∀ x ∈ uwalkVertices GK r₁ P, x ∈ TKverts) ∧
          (∀ d ∈ P, d.1 ∈ FK ∪ TKedges)),
        hits r (hU_sub_rootsK hrU) P → WeaklyReachable GK (FK ∪ TKedges) r₁ v := by
      intro r hrU v hvTK w P hP hcovP ⟨x, hxP, hxA⟩
      have hx_in_TK : x ∈ (TK r hrU).verts := by
        obtain ⟨⟨r', hr'U⟩, -, hxr'⟩ := Finset.mem_biUnion.mp (hcovP.1 x hxP)
        have hxr'A : x ∈ (AK r' (hU_sub_rootsK hr'U)).verts :=
          ((AK r' (hU_sub_rootsK hr'U)).subArborescence_subset _ _).1 hxr'
        have hreq : r' = r := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hAK_disj r' (hU_sub_rootsK hr'U) r (hU_sub_rootsK hrU) hne) hxr'A hxA
        subst hreq; exact hxr'
      have hr₁_x : WeaklyReachable GK (FK ∪ TKedges) r₁ x :=
        hwalk_reach (hwalk_relabel hP.isUWalk hcovP.2) x hxP
      have hsubE : (TK r hrU).edges ⊆ FK ∪ TKedges := fun e he =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨r, hrU⟩, Finset.mem_attach _ _, he⟩)
      exact hr₁_x.trans ((((TK r hrU).weaklyReachable hx_in_TK).mono hsubE).symm.trans
        (((TK r hrU).weaklyReachable hvTK).mono hsubE))
    intro v hv
    obtain ⟨⟨r, hrU⟩, -, hvTK⟩ := Finset.mem_biUnion.mp hv
    rcases (Finset.mem_filter.mp hrU).2 with ⟨_, (hh1 | hh2 | hh3)⟩
    · exact hfrom_hit hrU hvTK P₁ hP₁ hP₁_cov hh1
    · exact hfrom_hit hrU hvTK P₂ hP₂ hP₂_cov hh2
    · exact hfrom_hit hrU hvTK P₃ hP₃ hP₃_cov hh3
  have hFKTK_sub_T' : FK ∪ TKedges ⊆ T'.edges := by
    intro j hj
    rcases Finset.mem_union.mp hj with hjF | hjT
    · have hjP := (Finset.mem_sdiff.mp hjF).1
      simp only [PedgesK, Finset.mem_union, List.mem_toFinset, List.mem_map] at hjP
      rcases hjP with (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
      · exact hP₁.isUWalk.mem_edges hd
      · exact hP₂.isUWalk.mem_edges hd
      · exact hP₃.isUWalk.mem_edges hd
    · obtain ⟨⟨r, hrU⟩, -, hjr⟩ := Finset.mem_biUnion.mp hjT
      exact hAKsubT' r (hU_sub_rootsK hrU)
        (((AK r (hU_sub_rootsK hrU)).subArborescence_subset _ _).2 hjr)
  let FG : Finset (Fin M.graph.edges.length) := FK.image fun j => (eMap j).1
  have hverts_eq : U.attach.biUnion (fun x => (TG x.1 x.2).verts) = TKverts :=
    Finset.biUnion_congr rfl fun x _ => (hTK_TG x.1 x.2).1.symm
  have hedges_eq : FG ∪ U.attach.biUnion (fun x => (TG x.1 x.2).edges) =
      (FK ∪ TKedges).image (fun j => (eMap j).1) := by
    rw [Finset.image_union]; congr 1; ext e
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_image, TKedges]
    constructor
    · rintro ⟨r, hrU, he⟩
      rw [← (hTK_TG r hrU).2] at he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      exact ⟨j, ⟨r, hrU, hj⟩, rfl⟩
    · rintro ⟨j, ⟨r, hrU, hj⟩, rfl⟩
      refine ⟨r, hrU, ?_⟩
      rw [← (hTK_TG r hrU).2]; exact Finset.mem_image_of_mem _ hj
  let T : MultiRootedPartialArborescence M.graph M.roots :=
    { usedRoots := U
      usedRoots_sub := hU_sub_roots
      usedRoots_nonempty := ⟨r₁, hr₁U⟩
      comp := TG
      pairwise_disjoint := fun a ha b hb hne =>
        (hA_disj a (hU_sub_roots ha) b (hU_sub_roots hb) hne).mono
          ((A a (hU_sub_roots ha)).subArborescence_subset _ _).1
          ((A b (hU_sub_roots hb)).subArborescence_subset _ _).1
      extraEdges := FG
      extraEdges_disjoint := fun r hrU => by
        rw [Finset.disjoint_left]; intro e heF heT
        obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp heF
        rw [← (hTK_TG r hrU).2] at heT
        obtain ⟨j', hj'T, heq⟩ := Finset.mem_image.mp heT
        have hjeq : j' = j := eMap.injective (Subtype.ext heq); subst hjeq
        exact (Finset.mem_sdiff.mp hjF).2
          (Finset.mem_biUnion.mpr ⟨⟨r, hU_sub_rootsK hrU⟩, Finset.mem_attach _ _,
            ((AK r (hU_sub_rootsK hrU)).subArborescence_subset _ _).2 hj'T⟩)
      extraEdges_in := fun e he => by
        obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp he
        rw [hverts_eq, ← heMap j]; exact hFK_in j hjF
      weakly_connected := fun u hu v hv => by
        rw [hverts_eq] at hu hv; rw [hedges_eq]
        have hK_uv : WeaklyReachable GK (FK ∪ TKedges) u v :=
          (hTK_conn u hu).symm.trans (hTK_conn v hv)
        clear hv; rw [weaklyReachable_iff] at hK_uv ⊢
        induction hK_uv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          refine ih.trans (Relation.ReflTransGen.single ?_)
          rw [weakAdj_iff] at hab ⊢
          rcases hab with ⟨j, hj, hdir⟩
          exact ⟨(eMap j).1, Finset.mem_image_of_mem _ hj, by rwa [← heMap j]⟩
      acyclic := by
        rw [hedges_eq]
        exact acyclic_of_induced_acyclic eMap heMap
          (fun xK hsupp heven => T'.acyclic xK (fun j hj => hFKTK_sub_T' (hsupp j hj)) heven)
          (Finset.Subset.refl _) }
  have hTverts_eq : T.verts = TKverts := by
    ext v; rw [T.mem_verts_iff, ← hverts_eq]; simp [T]
  have hsTree_mem : ∀ x,
      x ∈ (traceBfs K edgesT treeTbl tr.1).1.1 ++
        ((traceBfs K edgesT treeTbl tr.2.1).1.1 ++ (traceBfs K edgesT treeTbl tr.2.2).1.1) ↔
      x ∈ S_tree := by
    intro x
    simp only [List.mem_append, S_tree, Finset.mem_union]
    rw [← htree_tr _ hv₁, ← htree_tr _ hv₂, ← htree_tr _ hv₃]
    simp only [List.mem_toFinset, or_assoc]
  have htrace_eq_dipath : ∀ (r : ℕ) (hr : r ∈ M.roots) (x : ℕ) (hx : x ∈ (A r hr).verts),
      let trX := traceBfs W.verts W.edges tbl x
      (∀ idx ∈ trX.1.2.1, idx < M.graph.edges.length) ∧
      trX.1.1 = diwalkVertices M.graph r ((A r hr).dipath x hx) ∧
      (∀ e : Fin M.graph.edges.length, e.val ∈ trX.1.2.1 ↔ e ∈ (A r hr).dipath x hx) ∧
      trX.1.2.2 = trX.1.2.1.map fun idx => (W.edges.getD idx ((0, 0), (0, 0))).2.2 := by
    intro r hr x hx trX
    obtain ⟨hp_lt, hdip, -⟩ := hA_tr r hr x hx
    have hxV : x ∈ W.verts := ((hA_verts r hr x).mp hx).1
    have hreach : ∃ r' ∈ M.roots, Reachable M.graph Finset.univ r' x :=
      ⟨r, hr, ((A r hr).reachable x hx).mono (Finset.subset_univ _)⟩
    have htr_r :=
      traceBfs_of_reachable W.verts W.edges W.roots hwf.1 hwf.2.1 hwf.2.2.1 x hxV hreach
    obtain ⟨hp_lt', hrest⟩ := htr_r.2
    obtain ⟨-, -, hvseq, hoseq⟩ := hrest
    have hrt : trX.2 = r := ((hA_verts r hr x).mp hx).2.2
    rw [hrt] at hvseq
    have hq_eq : (trX.1.2.1.attach.map fun y => (⟨y.1, hp_lt y.1 y.2⟩ : Fin M.graph.edges.length)) =
        (A r hr).dipath x hx := (A r hr).dipath_eq_of_isDipath hx hdip
    refine ⟨hp_lt, hvseq.symm.trans (congrArg (diwalkVertices M.graph r) hq_eq), fun e => ?_, hoseq⟩
    rw [← hq_eq]
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun he => ⟨e.val, he, Fin.eta e _⟩, fun ⟨idx, hidx, heq⟩ => by cases heq; exact hidx⟩
  have hx_in_TG : ∀ x ∈ S_tree, ∃ (r : ℕ) (hrU : r ∈ U), x ∈ (TG r hrU).verts := fun x hx =>
    T.mem_verts_iff.mp (hTverts_eq.symm ▸ hStree_sub hx)
  have hres1_eq : res.1.toFinset = T.verts := by
    ext v
    simp only [res, extractMultiSepTriple, List.mem_toFinset, mem_dedupNat, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx_s, hv_tr⟩
      obtain ⟨r, hrU, hxTG⟩ := hx_in_TG x ((hsTree_mem x).mp hx_s)
      have hxA : x ∈ (A r (hU_sub_roots hrU)).verts :=
        ((A r (hU_sub_roots hrU)).subArborescence_subset _ _).1 hxTG
      obtain ⟨-, hv_eq, -, -⟩ := htrace_eq_dipath r (hU_sub_roots hrU) x hxA
      rw [hv_eq] at hv_tr
      have hv_sub := (subArborescence_dipath_subset (A r (hU_sub_roots hrU))
        (Mset r (hU_sub_rootsK hrU)) (hMset_subG r (hU_sub_rootsK hrU)) hxTG).1
        (List.mem_toFinset.mpr hv_tr)
      exact T.mem_verts_iff.mpr ⟨r, hrU, hv_sub⟩
    · intro hvT
      obtain ⟨r, hrU, hvTG⟩ := T.mem_verts_iff.mp hvT
      dsimp only [T, TG] at hvTG
      rw [PartialArborescence.subArborescence_verts] at hvTG
      rcases Finset.mem_insert.mp hvTG with hvr | hv'
      · have hx_ex : ∃ x ∈ S_tree, x ∈ (AK r (hU_sub_rootsK hrU)).verts := by
          rcases (Finset.mem_filter.mp hrU).2 with ⟨_, ⟨x, hx, hxA⟩ | ⟨x, hx, hxA⟩ | ⟨x, hx, hxA⟩⟩
          · exact ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _
              (hP₁_v ▸ List.mem_toFinset.mpr hx)), hxA⟩
          · exact ⟨x, Finset.mem_union_left _ (Finset.mem_union_right _
              (hP₂_v ▸ List.mem_toFinset.mpr hx)), hxA⟩
          · exact ⟨x, Finset.mem_union_right _ (hP₃_v ▸ List.mem_toFinset.mpr hx), hxA⟩
        obtain ⟨x, hxS, hxAK⟩ := hx_ex
        obtain ⟨-, hv_eq, -, -⟩ := htrace_eq_dipath r (hU_sub_roots hrU) x hxAK
        refine ⟨x, (hsTree_mem x).mpr hxS, ?_⟩
        rw [hvr, hv_eq]; exact start_mem_diwalkVertices M.graph r _
      · obtain ⟨⟨m, hmM⟩, -, hvm⟩ := Finset.mem_biUnion.mp hv'
        have hmA := hMset_subG r (hU_sub_rootsK hrU) m hmM
        obtain ⟨-, hv_eq, -, -⟩ := htrace_eq_dipath r (hU_sub_roots hrU) m hmA
        refine ⟨m, (hsTree_mem m).mpr (hMset_in_S r (hU_sub_rootsK hrU) m hmM), ?_⟩
        rw [hv_eq]; exact List.mem_toFinset.mp hvm
  have hres2_iff : ∀ id : ℕ, id ∈ res.2 ↔
      ∃ e ∈ T.arbEdges, (W.edges[e.val]'(by
        rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt)).2.2 = id := by
    intro id
    simp only [res, extractMultiSepTriple, mem_dedupNat, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx_s, hid⟩
      obtain ⟨r, hrU, hxTG⟩ := hx_in_TG x ((hsTree_mem x).mp hx_s)
      have hxA : x ∈ (A r (hU_sub_roots hrU)).verts :=
        ((A r (hU_sub_roots hrU)).subArborescence_subset _ _).1 hxTG
      obtain ⟨hp_lt, -, hpos_iff, hoseq⟩ := htrace_eq_dipath r (hU_sub_roots hrU) x hxA
      rw [hoseq, List.mem_map] at hid
      obtain ⟨idx, hidx_in, hidx_id⟩ := hid
      let e : Fin M.graph.edges.length := ⟨idx, hp_lt idx hidx_in⟩
      have he_dip : e ∈ (A r (hU_sub_roots hrU)).dipath x hxA := (hpos_iff e).mp hidx_in
      have he_TG : e ∈ (TG r hrU).edges :=
        (subArborescence_dipath_subset (A r (hU_sub_roots hrU))
          (Mset r (hU_sub_rootsK hrU)) (hMset_subG r (hU_sub_rootsK hrU)) hxTG).2
          (List.mem_toFinset.mpr he_dip)
      have hlt_W : idx < W.edges.length := by
        rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact hp_lt idx hidx_in
      refine ⟨e, T.mem_arbEdges_iff.mpr ⟨r, hrU, he_TG⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt_W] at hidx_id
      exact hidx_id
    · rintro ⟨e, heT, rfl⟩
      obtain ⟨r, hrU, heTG⟩ := T.mem_arbEdges_iff.mp heT
      dsimp only [T, TG] at heTG
      rw [PartialArborescence.subArborescence_edges] at heTG
      obtain ⟨⟨m, hmM⟩, -, hem⟩ := Finset.mem_biUnion.mp heTG
      have hmA := hMset_subG r (hU_sub_rootsK hrU) m hmM
      obtain ⟨-, -, hpos_iff, hoseq⟩ := htrace_eq_dipath r (hU_sub_roots hrU) m hmA
      refine ⟨m, (hsTree_mem m).mpr (hMset_in_S r (hU_sub_rootsK hrU) m hmM), ?_⟩
      rw [hoseq, List.mem_map]
      have hlt_W : e.val < W.edges.length := by
        rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
      exact ⟨e.val, (hpos_iff e).mpr (List.mem_toFinset.mp hem), by
        rw [List.getD_eq_getElem _ _ hlt_W]⟩
  have hmask : MaskRepresents W hwf costs.length (maskOfIds costs.length res.2) T.arbEdges := by
    refine maskRepresents_maskOfIds (fun id hid => ?_) hres2_iff
    obtain ⟨e, -, rfl⟩ := (hres2_iff id).mp hid
    have he_lt : e.val < W.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
    exact (hids.2 _ (List.getElem_mem he_lt)).1
  have hcost : edgeSetCost M.cost T.arbEdges ≤ 4 * (T.usedRoots.card : ℝ) * (W.est : ℝ) := by
    have hcomp_cost : ∀ (r : ℕ) (hr : r ∈ U),
        edgeSetCost M.cost (TG r hr).edges ≤ 4 * (W.est : ℝ) := by
      intro r hrU
      have h1 := (A r (hU_sub_roots hrU)).edgeSetCost_subArborescence_le M.cost_nonneg
        (Mset r (hU_sub_rootsK hrU)) (hMset_subG r (hU_sub_rootsK hrU))
      have hterm : ∀ m ∈ (Mset r (hU_sub_rootsK hrU)).attach,
          walkCost M.cost ((A r (hU_sub_roots hrU)).dipath m.1
            (hMset_subG r (hU_sub_rootsK hrU) m.1 m.2)) ≤ (W.est : ℝ) := by
        intro m _
        have hmA := hMset_subG r (hU_sub_rootsK hrU) m.1 m.2
        obtain ⟨hp_lt, hdip, hwc⟩ := hA_tr r (hU_sub_roots hrU) m.1 hmA
        have hq_eq : ((traceBfs W.verts W.edges tbl m.1).1.2.1.attach.map
            fun y => (⟨y.1, hp_lt y.1 y.2⟩ : Fin M.graph.edges.length)) =
            (A r (hU_sub_roots hrU)).dipath m.1 hmA :=
          (A r (hU_sub_roots hrU)).dipath_eq_of_isDipath hmA hdip
        rw [← hq_eq]
        have hmV : m.1 ∈ W.verts := ((hA_verts r (hU_sub_roots hrU) m.1).mp hmA).1
        exact WithTop.coe_le_coe.mp (hwc.le.trans (hdist m.1 hmV))
      have hsum_le : ∑ m ∈ (Mset r (hU_sub_rootsK hrU)).attach,
          walkCost M.cost ((A r (hU_sub_roots hrU)).dipath m.1
            (hMset_subG r (hU_sub_rootsK hrU) m.1 m.2)) ≤
          ((Mset r (hU_sub_rootsK hrU)).card : ℝ) * (W.est : ℝ) := by
        calc _ ≤ ∑ _m ∈ (Mset r (hU_sub_rootsK hrU)).attach, (W.est : ℝ) :=
              Finset.sum_le_sum hterm
          _ = ((Mset r (hU_sub_rootsK hrU)).card : ℝ) * (W.est : ℝ) := by simp
      have hcard4 : ((Mset r (hU_sub_rootsK hrU)).card : ℝ) ≤ 4 := by
        exact_mod_cast hMset_card r (hU_sub_rootsK hrU)
      have hest_nn : (0 : ℝ) ≤ (W.est : ℝ) := Nat.cast_nonneg _
      exact h1.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcard4 hest_nn))
    have hbi : ∀ (S : Finset {r // r ∈ U}),
        edgeSetCost M.cost (S.biUnion fun x => (TG x.1 x.2).edges) ≤
          ∑ x ∈ S, edgeSetCost M.cost (TG x.1 x.2).edges := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S' hx ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hx]
        have hu := edgeSetCost_union_le M.cost_nonneg (TG x.1 x.2).edges
          (S'.biUnion fun y => (TG y.1 y.2).edges)
        linarith
    have hTarb_eq : T.arbEdges = U.attach.biUnion fun x => (TG x.1 x.2).edges := by
      ext e; rw [T.mem_arbEdges_iff]; simp [T]
    calc edgeSetCost M.cost T.arbEdges
        = edgeSetCost M.cost (U.attach.biUnion fun x => (TG x.1 x.2).edges) := by rw [hTarb_eq]
      _ ≤ ∑ x ∈ U.attach, edgeSetCost M.cost (TG x.1 x.2).edges := hbi U.attach
      _ ≤ ∑ _x ∈ U.attach, (4 * (W.est : ℝ)) := Finset.sum_le_sum fun x _ => hcomp_cost x.1 x.2
      _ = (U.card : ℝ) * (4 * (W.est : ℝ)) := by simp
      _ = 4 * (T.usedRoots.card : ℝ) * (W.est : ℝ) := by ring
  exact ⟨T, T.usedRoot_mem_verts hr₁U, hres1_eq, hTverts_eq.symm ▸ hStree_sub, hmask, hcost⟩

end Papers.arxiv_2302_04747
