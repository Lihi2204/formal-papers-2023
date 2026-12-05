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

public import Papers.arxiv_2302_04747.ComputableComps
public import Papers.arxiv_2302_04747.DistanceScaling

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Distance Scaling (Lemma 5) and Zero-Cost Shortest-Path Union

This module certifies polynomial-time distance scaling (`scaleMRDSTInstance`, Lemma 5) and the
exact `Δ = 0` shortest-path union (`zeroCostMask`) under `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2302_04747.zeroCostMask`: exact zero-cost solution mask when `Δ = 0`.
* `Papers.arxiv_2302_04747.scaleMRDSTInstance`: prunes vertices and edges exceeding `k · Δ` and
  scales edge costs to `(c · n' · q) / Δ + 1` via binary division.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_zeroCostMask`,
  `Papers.arxiv_2302_04747.zeroCostMask_spec`: polynomial-time exact `Δ = 0` solver.
* `Papers.arxiv_2302_04747.computableInPolyTime_scaleMRDSTInstance`,
  `Papers.arxiv_2302_04747.scaleMRDSTInstance_spec`: polynomial-time Lemma 5 certificate.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Polynomial-Time Distance Scaling (Lemma 5) and Zero-Cost Union -/

/-- Exact zero-cost solution mask built by taking the union of `multiBFS` shortest paths to all
terminals. Used when `Δ = 0` (every terminal is at distance `0` from `roots`). -/
@[expose] def zeroCostMask (I : NatMRDSTInstance) : List Bool :=
  let verts := dedupNat I.graph.vertices
  let edges : List WorkEdge :=
    I.graph.edges.zipIdx.map fun p => (p.1, (I.costs.getD p.2 0, p.2))
  let roots := dedupNat I.roots
  let terms := dedupNat I.terminals
  let tbl := multiBFS verts edges roots
  let ids := terms.flatMap fun t => (traceBfs verts edges tbl t).1.2.2
  maskOfIds I.graph.edges.length ids

/-- `zeroCostMask` is computable in polynomial time. -/
theorem computableInPolyTime_zeroCostMask :
    ComputableInPolyTime zeroCostMask encNatMRDSTInstance encBits := by
  unfold zeroCostMask
  have hG : ComputableInPolyTime (fun I : NatMRDSTInstance => I.graph)
      encNatMRDSTInstance encGraph := by polytime
  have hC : ComputableInPolyTime (fun I : NatMRDSTInstance => I.costs)
      encNatMRDSTInstance (encList encNat) := by polytime
  have hR : ComputableInPolyTime (fun I : NatMRDSTInstance => I.roots)
      encNatMRDSTInstance (encList encNat) := by polytime
  have hT : ComputableInPolyTime (fun I : NatMRDSTInstance => I.terminals)
      encNatMRDSTInstance (encList encNat) := by polytime
  have hverts := computableInPolyTime_dedupNat.comp
    ((ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp hG)
  have hrawE := (ComputableInPolyTime.snd (encList encNat)
    (encList (encPair encNat encNat))).comp hG
  have hedges : ComputableInPolyTime
      (fun I : NatMRDSTInstance =>
        I.graph.edges.zipIdx.map fun p => (p.1, (I.costs.getD p.2 0, p.2)))
      encNatMRDSTInstance (encList encWorkEdge) := by
    have hzip := (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hrawE
    refine ComputableInPolyTime.mapWithInput hzip ?_
    have hq1 :=
      ComputableInPolyTime.fst encNatMRDSTInstance (encPair (encPair encNat encNat) encUnary)
    have hq2 :=
      ComputableInPolyTime.snd encNatMRDSTInstance (encPair (encPair encNat encNat) encUnary)
    have hc := ComputableInPolyTime.listGetDWithInput (hC.comp hq1) hq2.snd' 0
    have hid := ComputableInPolyTime.unary_to_binary.comp hq2.snd'
    exact hq2.fst'.prod (hc.prod hid)
  have hroots := computableInPolyTime_dedupNat.comp hR
  have hterms := computableInPolyTime_dedupNat.comp hT
  have htbl := computableInPolyTime_multiBFS.comp ((hverts.prod hedges).prod hroots)
  have hids : ComputableInPolyTime
      (fun I : NatMRDSTInstance =>
        let verts := dedupNat I.graph.vertices
        let edges : List WorkEdge :=
          I.graph.edges.zipIdx.map fun p => (p.1, (I.costs.getD p.2 0, p.2))
        let tbl := multiBFS verts edges (dedupNat I.roots)
        (dedupNat I.terminals).flatMap fun t => (traceBfs verts edges tbl t).1.2.2)
      encNatMRDSTInstance (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hterms ?_
    have hq1 := ComputableInPolyTime.fst encNatMRDSTInstance encNat
    have ht := ComputableInPolyTime.snd encNatMRDSTInstance encNat
    exact (computableInPolyTime_traceBfs.comp
      ((((hverts.prod hedges).prod htbl).comp hq1).prod ht)).fst'.snd'.snd'
  have hmlen := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hrawE
  exact computableInPolyTime_maskOfIds.comp (hmlen.prod hids)

/-- Polynomial-time **Lemma 5**:
given `I : NatMRDSTInstance` and precision denominator `q : ℕ` (representing `ε = 1 / q`), computes
`(W', Δ)` where `Δ = max_{t ∈ X} distFromSet(R, t)`, vertices/edges beyond `k · Δ` are pruned, and
edge costs are scaled to `(c · n' · q) / Δ + 1` (preserving original edge IDs). -/
@[expose] def scaleMRDSTInstance (I : NatMRDSTInstance) (q : ℕ) : WorkInst × ℕ :=
  let verts := dedupNat I.graph.vertices
  let edges : List WorkEdge :=
    I.graph.edges.zipIdx.map fun p => (p.1, (I.costs.getD p.2 0, p.2))
  let roots := dedupNat I.roots
  let terms := dedupNat I.terminals
  let tbl := multiBFS verts edges roots
  let Δ := terms.foldl
    (fun acc t => max acc ((tbl.getD (verts.idxOf t) none).elim 0 Prod.fst)) 0
  let B := terms.length * Δ
  let V' := verts.filter fun v =>
    (tbl.getD (verts.idxOf v) none).elim false fun entry => decide (entry.1 ≤ B)
  let n' := V'.length
  let E' := (edges.filter fun e =>
      memNat e.1.1 V' && memNat e.1.2 V' && decide (e.2.1 ≤ B)).map fun e =>
    (e.1, (if Δ == 0 then 1 else (e.2.1 * n' * q) / Δ + 1, e.2.2))
  ({ verts := V', edges := E', roots := roots, terminals := terms, est := 0 }, Δ)

/-- Every scaled edge produced by `scaleMRDSTInstance` has both endpoints in `verts`. -/
theorem scaleMRDSTInstance_edge_endpoints (I : NatMRDSTInstance) (q : ℕ) :
    ∀ e ∈ (scaleMRDSTInstance I q).1.edges,
      e.1.1 ∈ (scaleMRDSTInstance I q).1.verts ∧ e.1.2 ∈ (scaleMRDSTInstance I q).1.verts := by
  intro e he
  dsimp only [scaleMRDSTInstance] at he ⊢
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  have hf := (List.mem_filter.mp he₀).2
  simp only [Bool.and_eq_true, memNat_eq_true_iff] at hf
  exact hf.1

/-- Original edge IDs in `(scaleMRDSTInstance I q).1.edges` are duplicate-free. -/
theorem scaleMRDSTInstance_origIds_nodup (I : NatMRDSTInstance) (q : ℕ) :
    ((scaleMRDSTInstance I q).1.edges.map fun e => e.2.2).Nodup := by
  have hraw : ((I.graph.edges.zipIdx.map fun p =>
      (p.1, (I.costs.getD p.2 0, p.2))).map fun e => e.2.2) = List.range I.graph.edges.length := by
    rw [List.map_map]; apply List.ext_getElem (by simp); intro i _ _; simp [List.getElem_zipIdx]
  dsimp only [scaleMRDSTInstance]
  rw [List.map_map]
  exact (hraw ▸ List.nodup_range).sublist (List.filter_sublist.map (fun e : WorkEdge => e.2.2))

/-- Every scaled edge produced by `scaleMRDSTInstance` has cost at least `1`. -/
theorem scaleMRDSTInstance_edge_cost_pos (I : NatMRDSTInstance) (q : ℕ) :
    ∀ e ∈ (scaleMRDSTInstance I q).1.edges, 1 ≤ e.2.1 := by
  intro e he
  dsimp only [scaleMRDSTInstance] at he
  obtain ⟨e₀, -, rfl⟩ := List.mem_map.mp he
  dsimp only
  split_ifs
  · exact le_rfl
  · exact Nat.succ_le_succ (Nat.zero_le _)

/-- Helper packaging the raw `WorkEdge` list extracted from `I : NatMRDSTInstance`. -/
private abbrev rawWorkEdges (I : NatMRDSTInstance) : List WorkEdge :=
  I.graph.edges.zipIdx.map fun p => (p.1, (I.costs.getD p.2 0, p.2))

private theorem rawWorkEdges_map_fst (I : NatMRDSTInstance) :
    (rawWorkEdges I).map Prod.fst = I.graph.edges := by
  apply List.ext_getElem (by simp [rawWorkEdges])
  intro i _ _; simp [rawWorkEdges, List.getElem_zipIdx]

private theorem rawWorkEdges_endpoints {I : NatMRDSTInstance} (hwf : I.WellFormed) :
    ∀ e ∈ rawWorkEdges I,
      e.1.1 ∈ dedupNat I.graph.vertices ∧ e.1.2 ∈ dedupNat I.graph.vertices := by
  intro e he
  simp only [rawWorkEdges, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  have hzi := List.mem_zipIdx hp
  have hp_mem : p.1 ∈ I.graph.edges := hzi.2.2 ▸ List.getElem_mem (by omega)
  have hV := hwf.1; rw [validGraph_iff] at hV
  exact ⟨(mem_dedupNat _ _).mpr (hV p.1 hp_mem).1, (mem_dedupNat _ _).mpr (hV p.1 hp_mem).2⟩

private theorem mem_scaleMRDSTInstance_edges (I : NatMRDSTInstance) (q : ℕ)
    (e : Fin I.graph.edges.length)
    (h1 : (I.graph.edges[e]).1 ∈ (scaleMRDSTInstance I q).1.verts)
    (h2 : (I.graph.edges[e]).2 ∈ (scaleMRDSTInstance I q).1.verts)
    (hc : I.costs.getD e.val 0 ≤ (dedupNat I.terminals).length * (scaleMRDSTInstance I q).2) :
    (I.graph.edges[e],
      (if (scaleMRDSTInstance I q).2 == 0 then 1
       else (I.costs.getD e.val 0 * (scaleMRDSTInstance I q).1.verts.length * q) /
         (scaleMRDSTInstance I q).2 + 1, e.val)) ∈ (scaleMRDSTInstance I q).1.edges := by
  dsimp only [scaleMRDSTInstance] at h1 h2 hc ⊢
  rw [List.mem_map]
  refine ⟨(I.graph.edges[e], (I.costs.getD e.val 0, e.val)), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · exact List.mem_map.mpr
      ⟨(I.graph.edges[e], e.val), by rw [List.mem_zipIdx_iff_getElem?]; simp, rfl⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, memNat_eq_true_iff]
    exact ⟨⟨h1, h2⟩, hc⟩

/-- `scaleMRDSTInstance` is computable in polynomial time. -/
theorem computableInPolyTime_scaleMRDSTInstance :
    ComputableInPolyTime (fun p : NatMRDSTInstance × ℕ => scaleMRDSTInstance p.1 p.2)
      (encPair encNatMRDSTInstance encNat) (encPair encWorkInst encNat) := by
  unfold scaleMRDSTInstance
  let encIn := encPair encNatMRDSTInstance encNat
  have hI := ComputableInPolyTime.fst encNatMRDSTInstance encNat
  have hq := ComputableInPolyTime.snd encNatMRDSTInstance encNat
  have hG : ComputableInPolyTime (fun p : NatMRDSTInstance × ℕ => p.1.graph)
      encIn encGraph := (by polytime : ComputableInPolyTime NatMRDSTInstance.graph
        encNatMRDSTInstance encGraph).comp hI
  have hC : ComputableInPolyTime (fun p : NatMRDSTInstance × ℕ => p.1.costs)
      encIn (encList encNat) := (by polytime : ComputableInPolyTime NatMRDSTInstance.costs
        encNatMRDSTInstance (encList encNat)).comp hI
  have hR : ComputableInPolyTime (fun p : NatMRDSTInstance × ℕ => p.1.roots)
      encIn (encList encNat) := (by polytime : ComputableInPolyTime NatMRDSTInstance.roots
        encNatMRDSTInstance (encList encNat)).comp hI
  have hT : ComputableInPolyTime (fun p : NatMRDSTInstance × ℕ => p.1.terminals)
      encIn (encList encNat) := (by polytime : ComputableInPolyTime NatMRDSTInstance.terminals
        encNatMRDSTInstance (encList encNat)).comp hI
  have hverts := computableInPolyTime_dedupNat.comp
    ((ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp hG)
  have hrawE := (ComputableInPolyTime.snd (encList encNat)
    (encList (encPair encNat encNat))).comp hG
  have hedges : ComputableInPolyTime
      (fun p : NatMRDSTInstance × ℕ =>
        p.1.graph.edges.zipIdx.map fun x => (x.1, (p.1.costs.getD x.2 0, x.2)))
      encIn (encList encWorkEdge) := by
    have hzip := (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hrawE
    refine ComputableInPolyTime.mapWithInput hzip ?_
    have hq1 := ComputableInPolyTime.fst encIn (encPair (encPair encNat encNat) encUnary)
    have hq2 := ComputableInPolyTime.snd encIn (encPair (encPair encNat encNat) encUnary)
    have hc := ComputableInPolyTime.listGetDWithInput (hC.comp hq1) hq2.snd' 0
    have hid := ComputableInPolyTime.unary_to_binary.comp hq2.snd'
    exact hq2.fst'.prod (hc.prod hid)
  have hroots := computableInPolyTime_dedupNat.comp hR
  have hterms := computableInPolyTime_dedupNat.comp hT
  have htbl := computableInPolyTime_multiBFS.comp ((hverts.prod hedges).prod hroots)
  -- `Δ` via `foldlWith` (every intermediate `acc` is either `0` or some entry's `.1` from `tbl`).
  have hΔ : ComputableInPolyTime
      (fun p : NatMRDSTInstance × ℕ =>
        let verts := dedupNat p.1.graph.vertices
        let edges : List WorkEdge :=
          p.1.graph.edges.zipIdx.map fun x => (x.1, (p.1.costs.getD x.2 0, x.2))
        let tbl := multiBFS verts edges (dedupNat p.1.roots)
        (dedupNat p.1.terminals).foldl
          (fun acc t => max acc ((tbl.getD (verts.idxOf t) none).elim 0 Prod.fst)) 0)
      encIn encNat := by
    have hstep : ComputableInPolyTime
        (fun s : ((List ℕ × List BfsEntry) × ℕ) × ℕ =>
          max s.1.2 ((s.1.1.2.getD (s.1.1.1.idxOf s.2) none).elim 0 Prod.fst))
        (encPair (encPair (encPair (encList encNat) (encList encBfsEntry)) encNat) encNat)
        encNat := by
      let encS := encPair (encPair (encPair (encList encNat) (encList encBfsEntry)) encNat) encNat
      have hs1 := ComputableInPolyTime.fst
        (encPair (encPair (encList encNat) (encList encBfsEntry)) encNat) encNat
      have ht := ComputableInPolyTime.snd
        (encPair (encPair (encList encNat) (encList encBfsEntry)) encNat) encNat
      have hlu := ComputableInPolyTime.listGetDWithInput hs1.fst'.snd'
        (ComputableInPolyTime.idxOfWithInput hs1.fst'.fst' ht) none
      have hval := ComputableInPolyTime.optionElimWithInput
        (body := fun _ (en : ℕ × (ℕ × ℕ)) => en.1) hlu
        (ComputableInPolyTime.const 0)
        ((ComputableInPolyTime.snd encS (encPair encNat (encPair encNat encNat))).fst')
      exact natMaxPoly hs1.snd' hval
    obtain ⟨cT, dT, hTbd⟩ := htbl.polyBounded_length.exists_le
    refine ComputableInPolyTime.foldlWith
      (step := fun par acc t => max acc ((par.2.getD (par.1.idxOf t) none).elim 0 Prod.fst))
      (hverts.prod htbl) hterms (ComputableInPolyTime.const 0) hstep
      (B := fun p => cT * ((encIn p).length + 1) ^ dT + 1)
      (PolyBounded.of_forall_le (cT + 1) dT fun p => by
        have h1 : 1 ≤ ((encIn p).length + 1) ^ dT := Nat.one_le_pow _ _ (by omega)
        nlinarith)
      (fun p i _ => ?_)
    have hfold_le : ∀ (l : List ℕ) (verts : List ℕ) (tbl : List BfsEntry) (acc : ℕ),
        (encNat acc).length ≤ (encList encBfsEntry tbl).length →
        (encNat (l.foldl (fun a t =>
          max a ((tbl.getD (verts.idxOf t) none).elim 0 Prod.fst)) acc)).length ≤
          (encList encBfsEntry tbl).length := by
      intro l verts tbl
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons t rest ih =>
        intro acc hacc
        rw [List.foldl_cons]
        refine ih _ ?_
        rcases max_choice acc ((tbl.getD (verts.idxOf t) none).elim 0 Prod.fst) with h | h
        · rw [h]; exact hacc
        · rw [h]
          cases hlu : tbl.getD (verts.idxOf t) none with
          | none => simp
          | some en =>
            dsimp only [Option.elim_some]
            have hmem : some en ∈ tbl := by
              by_cases hlt : verts.idxOf t < tbl.length
              · rw [List.getD_eq_getElem _ _ hlt] at hlu; exact hlu ▸ List.getElem_mem hlt
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hlu; cases hlu
            have hel := length_enc_le_of_mem_encList encBfsEntry hmem
            rcases en with ⟨d, hh, pp⟩
            rw [length_encBfsEntry_some] at hel
            dsimp only
            omega
    change (encNat (((dedupNat p.1.terminals).take i).foldl _ 0)).length ≤ _
    exact (hfold_le _ _ _ 0 (by simp)).trans ((hTbd p).trans (Nat.le_succ _))
  have hB : ComputableInPolyTime
      (fun p : NatMRDSTInstance × ℕ =>
        let verts := dedupNat p.1.graph.vertices
        let edges : List WorkEdge :=
          p.1.graph.edges.zipIdx.map fun x => (x.1, (p.1.costs.getD x.2 0, x.2))
        let tbl := multiBFS verts edges (dedupNat p.1.roots)
        (dedupNat p.1.terminals).length *
          (dedupNat p.1.terminals).foldl
            (fun acc t => max acc ((tbl.getD (verts.idxOf t) none).elim 0 Prod.fst)) 0)
      encIn encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hterms)) hΔ
  have hV' : ComputableInPolyTime
      (fun p : NatMRDSTInstance × ℕ =>
        let verts := dedupNat p.1.graph.vertices
        let edges : List WorkEdge :=
          p.1.graph.edges.zipIdx.map fun x => (x.1, (p.1.costs.getD x.2 0, x.2))
        let tbl := multiBFS verts edges (dedupNat p.1.roots)
        let Δ := (dedupNat p.1.terminals).foldl
          (fun acc t => max acc ((tbl.getD (verts.idxOf t) none).elim 0 Prod.fst)) 0
        let B := (dedupNat p.1.terminals).length * Δ
        verts.filter fun v =>
          (tbl.getD (verts.idxOf v) none).elim false fun entry => decide (entry.1 ≤ B))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hverts ?_
    let encQ := encPair encIn encNat
    have hq1 := ComputableInPolyTime.fst encIn encNat
    have hv := ComputableInPolyTime.snd encIn encNat
    have hlu := ComputableInPolyTime.listGetDWithInput (htbl.comp hq1)
      (ComputableInPolyTime.idxOfWithInput (hverts.comp hq1) hv) none
    exact ComputableInPolyTime.optionElimWithInput hlu (ComputableInPolyTime.const false)
      (ComputableInPolyTime.binary_le.comp
        (((ComputableInPolyTime.snd encQ (encPair encNat (encPair encNat encNat))).fst').prod
          ((hB.comp hq1).comp
            (ComputableInPolyTime.fst encQ (encPair encNat (encPair encNat encNat))))))
  have hn' := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hV')
  have hEfilt : ComputableInPolyTime
      (fun p : NatMRDSTInstance × ℕ =>
        let verts := dedupNat p.1.graph.vertices
        let edges : List WorkEdge :=
          p.1.graph.edges.zipIdx.map fun x => (x.1, (p.1.costs.getD x.2 0, x.2))
        let tbl := multiBFS verts edges (dedupNat p.1.roots)
        let Δ := (dedupNat p.1.terminals).foldl
          (fun acc t => max acc ((tbl.getD (verts.idxOf t) none).elim 0 Prod.fst)) 0
        let B := (dedupNat p.1.terminals).length * Δ
        let V' := verts.filter fun v =>
          (tbl.getD (verts.idxOf v) none).elim false fun entry => decide (entry.1 ≤ B)
        edges.filter fun e => memNat e.1.1 V' && memNat e.1.2 V' && decide (e.2.1 ≤ B))
      encIn (encList encWorkEdge) := by
    refine ComputableInPolyTime.filterWithInput hedges ?_
    have hq1 := ComputableInPolyTime.fst encIn encWorkEdge
    have he := ComputableInPolyTime.snd encIn encWorkEdge
    exact boolAndPoly
      (boolAndPoly
        (computableInPolyTime_memNat.comp (he.fst'.fst'.prod (hV'.comp hq1)))
        (computableInPolyTime_memNat.comp (he.fst'.snd'.prod (hV'.comp hq1))))
      (ComputableInPolyTime.binary_le.comp (he.snd'.fst'.prod (hB.comp hq1)))
  have hE' : ComputableInPolyTime
      (fun p : NatMRDSTInstance × ℕ =>
        let verts := dedupNat p.1.graph.vertices
        let edges : List WorkEdge :=
          p.1.graph.edges.zipIdx.map fun x => (x.1, (p.1.costs.getD x.2 0, x.2))
        let tbl := multiBFS verts edges (dedupNat p.1.roots)
        let Δ := (dedupNat p.1.terminals).foldl
          (fun acc t => max acc ((tbl.getD (verts.idxOf t) none).elim 0 Prod.fst)) 0
        let B := (dedupNat p.1.terminals).length * Δ
        let V' := verts.filter fun v =>
          (tbl.getD (verts.idxOf v) none).elim false fun entry => decide (entry.1 ≤ B)
        let n' := V'.length
        (edges.filter fun e => memNat e.1.1 V' && memNat e.1.2 V' && decide (e.2.1 ≤ B)).map
          fun e => (e.1, (if Δ == 0 then 1 else (e.2.1 * n' * p.2) / Δ + 1, e.2.2)))
      encIn (encList encWorkEdge) := by
    refine ComputableInPolyTime.mapWithInput hEfilt ?_
    have hq1 := ComputableInPolyTime.fst encIn encWorkEdge
    have he := ComputableInPolyTime.snd encIn encWorkEdge
    have hΔ' := hΔ.comp hq1
    have hcond := natBeqPoly hΔ' (ComputableInPolyTime.const 0)
    have hnum := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' he.snd'.fst' (hn'.comp hq1))
      (hq.comp hq1)
    have hscaled := ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_div' hnum hΔ').prod (ComputableInPolyTime.const 1))
    exact he.fst'.prod ((hcond.ite (ComputableInPolyTime.const 1) hscaled).prod he.snd'.snd')
  have hW : ComputableInPolyTime
      (fun p : NatMRDSTInstance × ℕ => (scaleMRDSTInstance p.1 p.2).1) encIn encWorkInst :=
    encWorkInst_mk_polyTime hV' hE' hroots hterms (ComputableInPolyTime.const 0)
  exact hW.prod hΔ

private theorem isDiwalk_map_of_edges_eq {G₁ G₂ : Graph} (heq : G₁.edges = G₂.edges)
    {F : Finset (Fin G₁.edges.length)} {u v : ℕ} {l : List (Fin G₁.edges.length)}
    (hl : IsDiwalk G₁ F u v l) :
    IsDiwalk G₂ Finset.univ u v (l.map (finCongr (congrArg List.length heq))) := by
  induction l generalizing u with
  | nil => rw [List.map_nil, isDiwalk_nil]; rw [isDiwalk_nil] at hl; exact hl
  | cons e es ih =>
    rw [isDiwalk_cons] at hl; rw [List.map_cons, isDiwalk_cons]
    have hge : G₂.edges[finCongr (congrArg List.length heq) e] = G₁.edges[e] := by
      have hget := congrArg (fun xs => xs.getD e.val (0, 0)) heq
      rw [List.getD_eq_getElem _ _ e.isLt,
        List.getD_eq_getElem _ _ (by rw [← heq]; exact e.isLt)] at hget
      exact hget.symm
    exact ⟨Finset.mem_univ _, by rw [hge]; exact hl.2.1, by rw [hge]; exact ih hl.2.2⟩

private theorem foldl_max_ge (f : ℕ → ℕ) (l : List ℕ) (acc : ℕ) :
    acc ≤ l.foldl (fun a t => max a (f t)) acc ∧
      ∀ t ∈ l, f t ≤ l.foldl (fun a t => max a (f t)) acc := by
  induction l generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    have h1 := ih (max acc (f x))
    refine ⟨(le_max_left _ _).trans h1.1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hxs
    · exact (le_max_right _ _).trans h1.1
    · exact h1.2 y hxs

/-- Exact correctness of `zeroCostMask` when `Δ = 0` on a feasible `NatMRDSTInstance`. -/
theorem zeroCostMask_spec (I : NatMRDSTInstance) (hwf : I.WellFormed)
    (hF : (I.toMRDSTInstance hwf).Feasible)
    (hΔ0 : (scaleMRDSTInstance I 1).2 = 0) :
    let M := I.toMRDSTInstance hwf
    let mask := zeroCostMask I
    mask.length = I.graph.edges.length ∧
    M.IsFeasible (maskToFinset I.graph mask) ∧
    maskCost I.costs mask = 0 ∧
    (maskCost I.costs mask : ℝ) = M.optCost := by
  intro M mask
  let verts := dedupNat I.graph.vertices
  let edges : List WorkEdge := rawWorkEdges I
  let roots := dedupNat I.roots
  let terms := dedupNat I.terminals
  let tbl := multiBFS verts edges roots
  have hnd : verts.Nodup := nodup_dedupNat _
  have hedges : ∀ e ∈ edges, e.1.1 ∈ verts ∧ e.1.2 ∈ verts := rawWorkEdges_endpoints hwf
  have hroots : ∀ r ∈ roots, r ∈ verts := fun r hr =>
    (mem_dedupNat _ _).mpr (hwf.2.2.1 r ((mem_dedupNat _ _).mp hr))
  have hG_edges_eq : (edges.map Prod.fst) = I.graph.edges := rawWorkEdges_map_fst I
  -- Every terminal has `tbl[idxOf t].1 = 0` because `Δ = 0`.
  have hterm_zero : ∀ t ∈ terms, (tbl.getD (verts.idxOf t) none).elim 0 Prod.fst = 0 := by
    intro t ht
    have hle := (foldl_max_ge (fun x => (tbl.getD (verts.idxOf x) none).elim 0 Prod.fst)
      terms 0).2 t ht
    change (tbl.getD (verts.idxOf t) none).elim 0 Prod.fst ≤ (scaleMRDSTInstance I 1).2 at hle
    omega
  have hmask_len : mask.length = I.graph.edges.length := length_maskOfIds _ _
  -- Every edge ID emitted by `traceBfs` for a terminal has cost `0` and gives reachability.
  let F : Finset (Fin M.graph.edges.length) := maskToFinset M.graph mask
  have hF_feas : M.IsFeasible F := by
    rw [MRDSTInstance.isFeasible_iff M F]
    intro t ht
    have ht_terms : t ∈ terms := (mem_dedupNat _ _).mpr (List.mem_toFinset.mp ht)
    have ht_verts : t ∈ verts := (mem_dedupNat _ _).mpr (hwf.2.2.2.2.1 t (List.mem_toFinset.mp ht))
    obtain ⟨F₀, hF₀⟩ := (MRDSTInstance.feasible_iff_exists M).mp hF
    rw [MRDSTInstance.isFeasible_iff M F₀] at hF₀
    obtain ⟨r₀, hr₀, hreach₀⟩ := hF₀ t ht
    let G' : Graph := ⟨verts, edges.map Prod.fst⟩
    have hreach_G' : ∃ r ∈ roots.toFinset, Reachable G' Finset.univ r t := by
      refine ⟨r₀, by simpa [roots, M, NatMRDSTInstance.toMRDSTInstance_roots,
        mem_dedupNat] using hr₀, ?_⟩
      obtain ⟨q, hq⟩ := reachable_iff_exists_isDipath.mp hreach₀
      exact Reachable.of_isDiwalk (isDiwalk_map_of_edges_eq hG_edges_eq.symm hq.isDiwalk)
    obtain ⟨hr, hlt, hdip, -, -, hids⟩ :=
      traceBfs_of_reachable verts edges roots hnd hedges hroots t ht_verts hreach_G'
    refine ⟨(traceBfs verts edges tbl t).2,
      by simpa [roots, M, NatMRDSTInstance.toMRDSTInstance_roots, mem_dedupNat] using hr, ?_⟩
    -- Lift `q` to `M.graph` inside `F`!
    let ps := (traceBfs verts edges tbl t).1.2.1
    have hwalk_lift : ∀ (a : ℕ) (xs : List ℕ) (hxs : ∀ idx ∈ xs, idx < edges.length),
        (∀ idx ∈ xs, idx ∈ (traceBfs verts edges tbl t).1.2.1) →
        IsDiwalk G' Finset.univ a t
          (xs.attach.map fun x => ⟨x.1, by simpa [G'] using hxs x.1 x.2⟩) →
        IsDiwalk M.graph F a t
          (xs.attach.map fun x => ⟨x.1, (by
            simpa [edges, rawWorkEdges, M,
              NatMRDSTInstance.toMRDSTInstance_graph] using hxs x.1 x.2)⟩) := by
      intro a xs hxs hsub hwk
      induction xs generalizing a with
      | nil => rw [List.attach_nil, List.map_nil, isDiwalk_nil] at hwk ⊢; exact hwk
      | cons idx rest ih =>
        rw [List.attach_cons, List.map_cons, isDiwalk_cons] at hwk ⊢
        have hidx_lt : idx < edges.length := hxs idx List.mem_cons_self
        have hidx_I : idx < M.graph.edges.length := by
          simpa [edges, rawWorkEdges, M, NatMRDSTInstance.toMRDSTInstance_graph] using hidx_lt
        have hedge_eq : M.graph.edges[idx]'hidx_I = edges[idx].1 := by
          simp [edges, rawWorkEdges, List.getElem_zipIdx, M, NatMRDSTInstance.toMRDSTInstance_graph]
        have hidx_in_ids : idx ∈ terms.flatMap fun t' => (traceBfs verts edges tbl t').1.2.2 := by
          rw [List.mem_flatMap]
          refine ⟨t, ht_terms, ?_⟩
          rw [hids, List.mem_map]
          refine ⟨idx, hsub idx List.mem_cons_self, ?_⟩
          rw [List.getD_eq_getElem _ _ hidx_lt]
          simp [edges, rawWorkEdges, List.getElem_zipIdx]
        have hidx_F : (⟨idx, hidx_I⟩ : Fin M.graph.edges.length) ∈ F := by
          dsimp only [F]
          rw [mem_maskToFinset]
          dsimp only [mask, zeroCostMask]
          have hidx_I' : idx < I.graph.edges.length := hidx_I
          rw [getD_maskOfIds _ _ hidx_I']
          exact (memNat_eq_true_iff _ _).mpr hidx_in_ids
        let iG : Fin G'.edges.length := ⟨idx, by simpa [G'] using hidx_lt⟩
        have hG'_e : G'.edges[iG] = edges[idx].1 := by simp [G', iG]
        refine ⟨hidx_F, ?_, ?_⟩
        · have hs : G'.edges[iG].1 = a := hwk.2.1
          rw [hG'_e] at hs
          change (M.graph.edges[idx]'hidx_I).1 = a
          rw [hedge_eq]; exact hs
        · have hr' : IsDiwalk G' Finset.univ G'.edges[iG].2 t _ := hwk.2.2
          rw [hG'_e] at hr'
          change IsDiwalk M.graph F (M.graph.edges[idx]'hidx_I).2 t _
          rw [hedge_eq, List.map_map]
          exact ih _ (fun z hz => hxs z (List.mem_cons_of_mem idx hz))
            (fun z hz => hsub z (List.mem_cons_of_mem idx hz))
            (by rw [List.map_map] at hr'; exact hr')
    exact Reachable.of_isDiwalk (hwalk_lift _ ps
      (fun idx hidx => by have := hlt idx hidx; simpa using this)
      (fun _ h => h) (hdip.isDiwalk.mono (Finset.subset_univ _)))
  -- Every selected edge in `mask` came from some `traceBfs` path of cost `0`, hence has cost `0`!
  have hcost_zero : maskCost I.costs mask = 0 := by
    have hreal : (maskCost I.costs mask : ℝ) = 0 := by
      rw [maskCost_eq_edgeSetCost I.graph I.costs hwf.2.1 mask, edgeSetCost_eq_sum]
      refine Finset.sum_eq_zero fun e he => ?_
      rw [mem_maskToFinset] at he
      dsimp only [mask, zeroCostMask] at he
      rw [getD_maskOfIds _ _ e.isLt, memNat_eq_true_iff, List.mem_flatMap] at he
      obtain ⟨t, ht_terms, he_id⟩ := he
      have ht_verts : t ∈ verts :=
        (mem_dedupNat _ _).mpr (hwf.2.2.2.2.1 t ((mem_dedupNat _ _).mp ht_terms))
      have hi : verts.idxOf t < verts.length := List.idxOf_lt_length_iff.mpr ht_verts
      have hvi : verts[verts.idxOf t]'hi = t := List.getElem_idxOf hi
      have hzero_t := hterm_zero t ht_terms
      rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi)] at hzero_t
      cases hval : tbl[verts.idxOf t]'(by rw [length_multiBFS]; exact hi) with
      | none =>
        obtain ⟨F₀, hF₀⟩ := (MRDSTInstance.feasible_iff_exists M).mp hF
        rw [MRDSTInstance.isFeasible_iff M F₀] at hF₀
        obtain ⟨r₀, hr₀, hreach₀⟩ := hF₀ t (List.mem_toFinset.mpr ((mem_dedupNat _ _).mp ht_terms))
        have hspec := multiBFS_spec verts edges roots hnd hedges hroots (verts.idxOf t) hi
        let G' : Graph := ⟨verts, edges.map Prod.fst⟩
        have hreach_G' : ∃ r ∈ roots.toFinset, Reachable G' Finset.univ r t := by
          refine ⟨r₀,
            by simpa [roots, M, NatMRDSTInstance.toMRDSTInstance_roots,
              mem_dedupNat] using hr₀, ?_⟩
          obtain ⟨q, hq⟩ := reachable_iff_exists_isDipath.mp hreach₀
          exact Reachable.of_isDiwalk (isDiwalk_map_of_edges_eq hG_edges_eq.symm hq.isDiwalk)
        exact ((hspec.1.mp hval) (by rwa [hvi])).elim
      | some entry =>
        rcases entry with ⟨d, h, p⟩
        rw [hval] at hzero_t
        dsimp only [Option.elim_some] at hzero_t
        subst hzero_t
        have htr := traceBfs_spec verts edges roots hnd hedges hroots (verts.idxOf t) hi 0 h p hval
        rw [hvi] at htr
        obtain ⟨-, hlt, -, hwc, -, -, hids⟩ := htr
        rw [hids, List.mem_map] at he_id
        obtain ⟨idx, hidx, hidx_eq⟩ := he_id
        have hidx_lt : idx < edges.length := by have := hlt idx hidx; simpa using this
        rw [List.getD_eq_getElem _ _ hidx_lt] at hidx_eq
        have he_eq_idx : idx = e.val := by
          simpa [edges, rawWorkEdges, List.getElem_zipIdx] using hidx_eq
        subst he_eq_idx
        let G' : Graph := ⟨verts, edges.map Prod.fst⟩
        let c' : Fin G'.edges.length → ℝ := fun e' =>
          ((edges[e'.val]'(by simpa [G'] using e'.isLt)).2.1 : ℝ)
        have he_mem_q : (⟨e.val, hlt e.val hidx⟩ : Fin G'.edges.length) ∈
            (traceBfs verts edges tbl t).1.2.1.attach.map
              (fun x => (⟨x.1, hlt x.1 x.2⟩ : Fin G'.edges.length)) := by
          rw [List.mem_map]; exact ⟨⟨e.val, hidx⟩, List.mem_attach _ _, rfl⟩
        have hle_wc : ((edges[e.val]'hidx_lt).2.1 : ℝ) ≤
            walkCost c' ((traceBfs verts edges tbl t).1.2.1.attach.map
              (fun x => (⟨x.1, hlt x.1 x.2⟩ : Fin G'.edges.length))) := by
          have hgen : ∀ (l : List (Fin G'.edges.length)) (x : Fin G'.edges.length), x ∈ l →
              c' x ≤ walkCost c' l := by
            intro l x hx
            induction l with
            | nil => cases hx
            | cons a as ih =>
              rw [walkCost_cons]
              rcases List.mem_cons.mp hx with rfl | hx'
              · linarith [walkCost_nonneg (G := G') (c := c') (fun _ => Nat.cast_nonneg _) as]
              · linarith [ih hx', show (0 : ℝ) ≤ c' a from Nat.cast_nonneg _]
          exact hgen _ _ he_mem_q
        rw [hwc] at hle_wc
        have hnn : (0 : ℝ) ≤ ((edges[e.val]'hidx_lt).2.1 : ℝ) := Nat.cast_nonneg _
        have hz : ((edges[e.val]'hidx_lt).2.1 : ℝ) = 0 := le_antisymm (by simpa using hle_wc) hnn
        simpa [edges, rawWorkEdges, List.getElem_zipIdx] using hz
    exact_mod_cast hreal
  refine ⟨hmask_len, hF_feas, hcost_zero, ?_⟩
  have hle : M.optCost ≤ (maskCost I.costs mask : ℝ) := by
    rw [maskCost_eq_edgeSetCost I.graph I.costs hwf.2.1 mask]
    exact M.optCost_le hF_feas
  have hge : 0 ≤ M.optCost := M.optCost_nonneg
  rw [hcost_zero, Nat.cast_zero] at hle ⊢
  linarith

/-- Helper for `scaleMRDSTInstance_spec`: optimal cost upper bound on the scaled instance `W'`. -/
private theorem scaleMRDSTInstance_optCost_le (I : NatMRDSTInstance) (hwf : I.WellFormed)
    (hF : (I.toMRDSTInstance hwf).Feasible) (q : ℕ)
    (hΔ_pos : 0 < (scaleMRDSTInstance I q).2)
    (hwf' : (scaleMRDSTInstance I q).1.WellFormed)
    (hopt_le_B : (I.toMRDSTInstance hwf).optCost ≤
      (((dedupNat I.terminals).length * (scaleMRDSTInstance I q).2 : ℕ) : ℝ))
    (hV'_mem : ∀ v, v ∈ (scaleMRDSTInstance I q).1.verts ↔
      v ∈ dedupNat I.graph.vertices ∧
      distFromSet (I.toMRDSTInstance hwf).graph (I.toMRDSTInstance hwf).cost
        (I.toMRDSTInstance hwf).roots v ≤
        ((((dedupNat I.terminals).length * (scaleMRDSTInstance I q).2 : ℕ) : ℝ) : WithTop ℝ)) :
    let res := scaleMRDSTInstance I q
    let W' := res.1
    let Δ := res.2
    let M := I.toMRDSTInstance hwf
    (W'.toMRDSTInstance hwf').optCost ≤
      M.optCost * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) + (W'.verts.length : ℝ) := by
  intro res W' Δ M
  let verts := dedupNat I.graph.vertices
  let edges : List WorkEdge :=
    I.graph.edges.zipIdx.map fun p => (p.1, (I.costs.getD p.2 0, p.2))
  let terms := dedupNat I.terminals
  let B := terms.length * Δ
  have hnd : verts.Nodup := nodup_dedupNat _
  have hΔ_ne : (Δ == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hΔ_pos)
  have hW'_roots : W'.roots = dedupNat I.roots := rfl
  have hW'_terms : W'.terminals = terms := rfl
  have hW'_edges : W'.edges = (edges.filter fun x => memNat x.1.1 W'.verts &&
      memNat x.1.2 W'.verts && decide (x.2.1 ≤ B)).map fun x => (x.1,
        (if Δ == 0 then 1 else (x.2.1 * W'.verts.length * q) / Δ + 1, x.2.2)) := rfl
  obtain ⟨F_opt, hF_opt, hopt_eq⟩ := M.exists_opt_solution hF
  obtain ⟨F_br, -, hF_br_feas, -, hF_br_indeg, -, -, hF_br_le⟩ :=
    exists_feasible_branching_le_cost hF_opt
  have hF_br_cost : edgeSetCost M.cost F_br ≤ M.optCost := by linarith
  let F_keep : Finset (Fin M.graph.edges.length) :=
    F_br.filter fun e => (M.graph.edges[e]).1 ∈ W'.verts ∧ (M.graph.edges[e]).2 ∈ W'.verts ∧
      I.costs.getD e.val 0 ≤ B
  have hF_keep_feas : M.IsFeasible F_keep := by
    rw [MRDSTInstance.isFeasible_iff M F_br] at hF_br_feas
    rw [MRDSTInstance.isFeasible_iff M F_keep]
    intro t ht
    obtain ⟨r, hr, hreach⟩ := hF_br_feas t ht
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    have hpc : walkCost M.cost p ≤ (B : ℝ) := by
      have h1 : walkCost M.cost p ≤ edgeSetCost M.cost F_br := by
        rw [hp.walkCost_eq_edgeSetCost]
        exact edgeSetCost_mono M.cost_nonneg fun e he =>
          hp.isDiwalk.mem_edges (List.mem_toFinset.mp he)
      linarith
    have hall_e := dipath_edges_le_bound hr (hp.isDiwalk.mono (Finset.subset_univ _)) hpc
    refine ⟨r, hr, Reachable.of_isDiwalk (p := p) ?_⟩
    have hgen : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
        IsDiwalk M.graph F_br a t l → (∀ e ∈ l, e ∈ F_keep) → IsDiwalk M.graph F_keep a t l := by
      intro a l hl hmem
      induction l generalizing a with
      | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
      | cons e es ih =>
        rw [isDiwalk_cons] at hl ⊢
        exact ⟨hmem e List.mem_cons_self, hl.2.1,
          ih _ hl.2.2 fun x hx => hmem x (List.mem_cons_of_mem e hx)⟩
    refine hgen r p hp.isDiwalk fun e he => ?_
    have he_br := hp.isDiwalk.mem_edges he
    obtain ⟨h1d, h2d, hce⟩ := hall_e e he
    have hV := hwf.1; rw [validGraph_iff] at hV
    have hce' : (I.costs.getD e.val 0 : ℝ) ≤ (B : ℝ) := hce
    exact Finset.mem_filter.mpr ⟨he_br,
      (hV'_mem _).mpr ⟨(mem_dedupNat _ _).mpr (hV _ (List.getElem_mem e.isLt)).1, h1d⟩,
      (hV'_mem _).mpr ⟨(mem_dedupNat _ _).mpr (hV _ (List.getElem_mem e.isLt)).2, h2d⟩,
      by exact_mod_cast hce'⟩
  let F_lift : Finset (Fin (W'.toMRDSTInstance hwf').graph.edges.length) :=
    Finset.univ.filter fun j =>
      ∃ e ∈ F_keep,
        (W'.edges[j.val]'(by rw [← WorkInst.toMRDSTInstance_edges_length]; exact j.isLt)).2.2
          = e.val
  have horig_nodup : (W'.edges.map fun e => e.2.2).Nodup := scaleMRDSTInstance_origIds_nodup I q
  have hFlift_feas : (W'.toMRDSTInstance hwf').IsFeasible F_lift := by
    rw [MRDSTInstance.isFeasible_iff M F_keep] at hF_keep_feas
    rw [MRDSTInstance.isFeasible_iff (W'.toMRDSTInstance hwf') F_lift]
    intro t ht
    have htM : t ∈ M.terminals := by
      simpa [WorkInst.toMRDSTInstance_terminals, hW'_terms, terms, M,
        NatMRDSTInstance.toMRDSTInstance_terminals, mem_dedupNat] using ht
    obtain ⟨r, hr, hreach⟩ := hF_keep_feas t htM
    obtain ⟨q₀, hq₀⟩ := reachable_iff_exists_isDipath.mp hreach
    refine ⟨r, by simpa [WorkInst.toMRDSTInstance_roots, hW'_roots, M,
      NatMRDSTInstance.toMRDSTInstance_roots, mem_dedupNat] using hr, ?_⟩
    have hgen : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
        IsDiwalk M.graph F_keep a t l →
        Reachable (W'.toMRDSTInstance hwf').graph F_lift a t := by
      intro a l hl
      induction l generalizing a with
      | nil => rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        obtain ⟨-, h1V, h2V, hce⟩ := Finset.mem_filter.mp hl.1
        have he_W' : (I.graph.edges[e],
            ((I.costs.getD e.val 0 * W'.verts.length * q) / Δ + 1, e.val)) ∈ W'.edges := by
          have h := mem_scaleMRDSTInstance_edges I q e h1V h2V hce
          change (I.graph.edges[e],
            (if Δ == 0 then 1 else (I.costs.getD e.val 0 * W'.verts.length * q) / Δ + 1, e.val)) ∈
            W'.edges at h
          rwa [hΔ_ne, ite_eq_right Bool.false_ne_true] at h
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he_W'
        let jF : Fin (W'.toMRDSTInstance hwf').graph.edges.length :=
          ⟨j, by rw [WorkInst.toMRDSTInstance_edges_length]; exact hj⟩
        have hjF_in : jF ∈ F_lift := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hl.1,
          by simp [jF, hj_eq]⟩
        have hstep : Reachable (W'.toMRDSTInstance hwf').graph F_lift a (M.graph.edges[e]).2 :=
          Reachable.of_isDiwalk (p := [jF]) (by
            rw [isDiwalk_cons, isDiwalk_nil]
            have hge : (W'.toMRDSTInstance hwf').graph.edges[jF] = M.graph.edges[e] := by
              rw [Fin.getElem_fin, WorkInst.toMRDSTInstance_edges_getElem]
              simp [M, NatMRDSTInstance.toMRDSTInstance_graph, jF, hj_eq]
            exact ⟨hjF_in, by rw [hge]; exact hl.2.1, by rw [hge]⟩)
        exact hstep.trans (ih _ hl.2.2)
    exact hgen r q₀ hq₀.isDiwalk
  have hcost_lift : edgeSetCost (W'.toMRDSTInstance hwf').cost F_lift ≤
      edgeSetCost M.cost F_keep * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) +
        (F_keep.card : ℝ) := by
    rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum]
    have hcard_le : ∀ j ∈ F_lift, ∃ e ∈ F_keep,
        (W'.edges[j.val]'(by rw [← WorkInst.toMRDSTInstance_edges_length]; exact j.isLt)).2.2
          = e.val :=
      fun j hj => (Finset.mem_filter.mp hj).2
    have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
    have hbound_j : ∀ j ∈ F_lift, ∃ e ∈ F_keep,
        (W'.edges[j.val]'(by rw [← WorkInst.toMRDSTInstance_edges_length]; exact j.isLt)).2.2
          = e.val ∧
        (W'.toMRDSTInstance hwf').cost j ≤
          M.cost e * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) + 1 := by
      intro j hj
      obtain ⟨e, he, hid⟩ := hcard_le j hj
      refine ⟨e, he, hid, ?_⟩
      have hj_lt : j.val < W'.edges.length := by
        rw [← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact j.isLt
      have hj_mem : W'.edges[j.val]'hj_lt ∈
          (edges.filter fun x => memNat x.1.1 W'.verts && memNat x.1.2 W'.verts &&
            decide (x.2.1 ≤ B)).map fun x => (x.1,
              (if Δ == 0 then 1 else (x.2.1 * W'.verts.length * q) / Δ + 1, x.2.2)) :=
        hW'_edges ▸ List.getElem_mem hj_lt
      rw [List.mem_map] at hj_mem
      obtain ⟨e₀, he₀_filt, heq⟩ := hj_mem
      have he₀ := (List.mem_filter.mp he₀_filt).1
      simp only [edges, List.mem_map] at he₀
      obtain ⟨p, hp, rfl⟩ := he₀
      have hp2 : p.2 = e.val := by
        have : (W'.edges[j.val]'hj_lt).2.2 = p.2 := by rw [← heq]
        exact this.symm.trans hid
      have hcj : (W'.toMRDSTInstance hwf').cost j =
          (((I.costs.getD e.val 0 * W'.verts.length * q) / Δ + 1 : ℕ) : ℝ) := by
        change ((W'.edges[j.val]'hj_lt).2.1 : ℝ) = _
        rw [← heq, hp2]; simp [hΔ_ne]
      rw [hcj]
      have hmul : ((I.costs.getD e.val 0 * W'.verts.length * q) / Δ) * Δ ≤
          I.costs.getD e.val 0 * W'.verts.length * q := Nat.div_mul_le_self _ _
      have hdiv : (((I.costs.getD e.val 0 * W'.verts.length * q) / Δ : ℕ) : ℝ) ≤
          M.cost e * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) := by
        have hMe : M.cost e = (I.costs.getD e.val 0 : ℝ) := rfl
        rw [hMe, le_div_iff₀ hΔR]
        exact_mod_cast hmul
      push_cast; linarith
    classical
    let f : Fin (W'.toMRDSTInstance hwf').graph.edges.length → ℕ := fun j =>
      (W'.edges[j.val]'(by rw [← WorkInst.toMRDSTInstance_edges_length]; exact j.isLt)).2.2
    have hf_inj : Set.InjOn f F_lift := by
      intro j₁ _ j₂ _ heq
      have hj₁ : j₁.val < (W'.edges.map fun e => e.2.2).length := by
        rw [List.length_map, ← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact j₁.isLt
      have hj₂ : j₂.val < (W'.edges.map fun e => e.2.2).length := by
        rw [List.length_map, ← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact j₂.isLt
      have hget : (W'.edges.map fun e => e.2.2)[j₁.val]'hj₁ =
          (W'.edges.map fun e => e.2.2)[j₂.val]'hj₂ := by
        simpa [f] using heq
      exact Fin.ext ((horig_nodup.getElem_inj_iff (hi := hj₁) (hj := hj₂)).mp hget)
    have hf_sub : F_lift.image f ⊆ F_keep.image Fin.val := by
      intro id hid
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hid
      obtain ⟨e, he, hid_e⟩ := hcard_le j hj
      exact Finset.mem_image.mpr ⟨e, he, hid_e.symm⟩
    calc ∑ j ∈ F_lift, (W'.toMRDSTInstance hwf').cost j
        ≤ ∑ j ∈ F_lift,
            (((I.costs.getD (f j) 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ)) + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨e, -, hid, hbd⟩ := hbound_j j hj
          have hfj : f j = e.val := hid
          have hMe : M.cost e = (I.costs.getD e.val 0 : ℝ) := rfl
          rw [hfj, ← hMe]
          exact hbd
      _ = ∑ id ∈ F_lift.image f,
            (((I.costs.getD id 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ)) + 1) := by
          symm
          exact Finset.sum_image fun j₁ h₁ j₂ h₂ heq => hf_inj h₁ h₂ heq
      _ ≤ ∑ id ∈ F_keep.image Fin.val,
            (((I.costs.getD id 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ)) + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun id _ _ => ?_
          positivity
      _ = ∑ e ∈ F_keep, (M.cost e * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) + 1) := by
          have hMcost : ∀ e : Fin M.graph.edges.length,
              M.cost e = (I.costs.getD e.val 0 : ℝ) := fun _ => rfl
          simpa only [hMcost] using
            (Finset.sum_image (s := F_keep) (g := Fin.val)
              (f := fun id => (I.costs.getD id 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) /
                (Δ : ℝ) + 1)
              (fun _ _ _ _ h => Fin.ext h))
      _ = (∑ e ∈ F_keep, M.cost e) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) +
            (F_keep.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
  have hcard_Fkeep : F_keep.card ≤ W'.verts.length := by
    have hinj : Set.InjOn (fun e : Fin M.graph.edges.length => (M.graph.edges[e]).2) F_keep := by
      intro e₁ h₁ e₂ h₂ htgt
      exact hF_br_indeg e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 htgt
    have hsub_t : F_keep.image (fun e => (M.graph.edges[e]).2) ⊆ W'.verts.toFinset := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2.2.1
    have hndW : W'.verts.Nodup := hnd.filter _
    calc F_keep.card
        = (F_keep.image fun e => (M.graph.edges[e]).2).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ W'.verts.toFinset.card := Finset.card_le_card hsub_t
      _ = W'.verts.length := List.toFinset_card_of_nodup hndW
  have hcost_Fkeep : edgeSetCost M.cost F_keep ≤ M.optCost :=
    (edgeSetCost_mono M.cost_nonneg (Finset.filter_subset _ _)).trans hF_br_cost
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
  calc (W'.toMRDSTInstance hwf').optCost
      ≤ edgeSetCost (W'.toMRDSTInstance hwf').cost F_lift :=
        (W'.toMRDSTInstance hwf').optCost_le hFlift_feas
    _ ≤ edgeSetCost M.cost F_keep * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) +
          (F_keep.card : ℝ) := hcost_lift
    _ ≤ M.optCost * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) + (W'.verts.length : ℝ) := by
        have hcardR : (F_keep.card : ℝ) ≤ (W'.verts.length : ℝ) := Nat.cast_le.mpr hcard_Fkeep
        have h1 : edgeSetCost M.cost F_keep * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) ≤
            M.optCost * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) := by gcongr
        linarith

/-- Helper proving `HasPolyBoundedIntDistances (1 / q)` for `scaleMRDSTInstance I q`. -/
private theorem scaleMRDSTInstance_polyBounded (I : NatMRDSTInstance) (hwf : I.WellFormed)
    (q : ℕ) (hq : 1 ≤ q) (hΔ_pos : 0 < (scaleMRDSTInstance I q).2)
    (hwf' : (scaleMRDSTInstance I q).1.WellFormed)
    (hV'_mem : ∀ v, v ∈ (scaleMRDSTInstance I q).1.verts ↔
      v ∈ dedupNat I.graph.vertices ∧
      distFromSet (I.toMRDSTInstance hwf).graph (I.toMRDSTInstance hwf).cost
        (I.toMRDSTInstance hwf).roots v ≤
        ((((dedupNat I.terminals).length * (scaleMRDSTInstance I q).2 : ℕ) : ℝ) : WithTop ℝ))
    (hroots_V' : ∀ r ∈ (scaleMRDSTInstance I q).1.roots, r ∈ (scaleMRDSTInstance I q).1.verts) :
    let W' := (scaleMRDSTInstance I q).1
    HasPolyBoundedIntDistances (1 / (q : ℝ)) (W'.toMRDSTInstance hwf') := by
  intro W'
  let Δ := (scaleMRDSTInstance I q).2
  let M := I.toMRDSTInstance hwf
  let verts := dedupNat I.graph.vertices
  let edges : List WorkEdge := rawWorkEdges I
  let roots := dedupNat I.roots
  let terms := dedupNat I.terminals
  let B := terms.length * Δ
  have hnd : verts.Nodup := nodup_dedupNat _
  have hΔ_ne : (Δ == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hΔ_pos)
  have hW'_roots : W'.roots = roots := rfl
  have hW'_terms : W'.terminals = terms := rfl
  have hW'_edges : W'.edges = (edges.filter fun x => memNat x.1.1 W'.verts &&
      memNat x.1.2 W'.verts && decide (x.2.1 ≤ B)).map fun x => (x.1,
        (if Δ == 0 then 1 else (x.2.1 * W'.verts.length * q) / Δ + 1, x.2.2)) := rfl
  rw [hasPolyBoundedIntDistances_iff]
  refine ⟨?_, ?_⟩
  · intro e
    have he_lt : e.val < W'.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact e.isLt
    have he_mem : W'.edges[e.val]'he_lt ∈
        (edges.filter fun x => memNat x.1.1 W'.verts && memNat x.1.2 W'.verts &&
          decide (x.2.1 ≤ B)).map fun x => (x.1,
            (if Δ == 0 then 1 else (x.2.1 * W'.verts.length * q) / Δ + 1, x.2.2)) :=
      hW'_edges ▸ List.getElem_mem he_lt
    rw [List.mem_map] at he_mem
    obtain ⟨e₀, -, he_eq⟩ := he_mem
    refine ⟨(W'.edges[e.val]'he_lt).2.1, ?_, rfl⟩
    have hval : (W'.edges[e.val]'he_lt).2.1 =
        (if Δ == 0 then 1 else (e₀.2.1 * W'.verts.length * q) / Δ + 1) :=
      congrArg (fun x : WorkEdge => x.2.1) he_eq.symm
    rw [hval, hΔ_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_add_left 1 _
  · intro v hv
    have hv' : v ∈ W'.verts := hv
    obtain ⟨_, hdv_le⟩ := (hV'_mem v).mp hv'
    obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := M.graph) (c := M.cost)
      M.roots_nonempty v
    have htop : dist M.graph M.cost r v ≠ ⊤ := by
      intro ht; rw [hdeq, ht] at hdv_le
      exact not_le_of_gt (WithTop.coe_lt_top (B : ℝ)) hdv_le
    obtain ⟨p, hp, hpcost, -⟩ :=
      exists_min_dipath_of_reachable M.cost_nonneg (dist_ne_top_iff_reachable.mp htop)
    have hpc_le : walkCost M.cost p ≤ (B : ℝ) := by
      rw [hdeq, ← hpcost] at hdv_le
      exact WithTop.coe_le_coe.mp hdv_le
    have hall_e := dipath_edges_le_bound hr (hp.isDiwalk.mono (Finset.subset_univ _)) hpc_le
    have hkept_edge : ∀ e : Fin M.graph.edges.length,
        (M.graph.edges[e]).1 ∈ W'.verts → (M.graph.edges[e]).2 ∈ W'.verts →
        I.costs.getD e.val 0 ≤ B →
        ∃ j : Fin (W'.toMRDSTInstance hwf').graph.edges.length,
          (W'.toMRDSTInstance hwf').graph.edges[j] = M.graph.edges[e] ∧
          (W'.toMRDSTInstance hwf').cost j =
            (((I.costs.getD e.val 0 * W'.verts.length * q) / Δ + 1 : ℕ) : ℝ) := by
      intro e h1 h2 hc
      have he_W' : (I.graph.edges[e],
          ((I.costs.getD e.val 0 * W'.verts.length * q) / Δ + 1, e.val)) ∈ W'.edges := by
        have h := mem_scaleMRDSTInstance_edges I q e h1 h2 hc
        change (I.graph.edges[e],
          (if Δ == 0 then 1 else (I.costs.getD e.val 0 * W'.verts.length * q) / Δ + 1, e.val)) ∈
          W'.edges at h
        rwa [hΔ_ne, ite_eq_right Bool.false_ne_true] at h
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he_W'
      refine ⟨⟨j, by rw [WorkInst.toMRDSTInstance_edges_length]; exact hj⟩,
        by
          rw [Fin.getElem_fin, WorkInst.toMRDSTInstance_edges_getElem]
          simp [M, NatMRDSTInstance.toMRDSTInstance_graph, hj_eq],
        by rw [WorkInst.toMRDSTInstance_cost]; simp [hj_eq]⟩
    have hlift : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
        IsDiwalk M.graph Finset.univ a v l →
        (∀ e ∈ l,
          distFromSet M.graph M.cost M.roots (M.graph.edges[e]).1 ≤ ((B : ℝ) : WithTop ℝ) ∧
          distFromSet M.graph M.cost M.roots (M.graph.edges[e]).2 ≤ ((B : ℝ) : WithTop ℝ) ∧
          M.cost e ≤ (B : ℝ)) →
        ∃ l' : List (Fin (W'.toMRDSTInstance hwf').graph.edges.length),
          IsDiwalk (W'.toMRDSTInstance hwf').graph Finset.univ a v l' ∧
          l'.length = l.length ∧
          walkCost (W'.toMRDSTInstance hwf').cost l' ≤
            walkCost M.cost l * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) +
              (l.length : ℝ) := by
      intro a l hl hbd
      induction l generalizing a with
      | nil =>
        rw [isDiwalk_nil] at hl; subst hl
        exact ⟨[], by rw [isDiwalk_nil], rfl, by simp [walkCost_nil]⟩
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        obtain ⟨h1d, h2d, hce⟩ := hbd e List.mem_cons_self
        have hV := hwf.1; rw [validGraph_iff] at hV
        have h1V : (M.graph.edges[e]).1 ∈ W'.verts := (hV'_mem _).mpr
          ⟨(mem_dedupNat _ _).mpr (hV _ (List.getElem_mem e.isLt)).1, h1d⟩
        have h2V : (M.graph.edges[e]).2 ∈ W'.verts := (hV'_mem _).mpr
          ⟨(mem_dedupNat _ _).mpr (hV _ (List.getElem_mem e.isLt)).2, h2d⟩
        have hcnat : I.costs.getD e.val 0 ≤ B := by
          have : (I.costs.getD e.val 0 : ℝ) ≤ (B : ℝ) := hce; exact_mod_cast this
        obtain ⟨j, hj_eq, hj_cost⟩ := hkept_edge e h1V h2V hcnat
        obtain ⟨es', hes', hlen', hcost'⟩ :=
          ih _ hl.2.2 fun x hx => hbd x (List.mem_cons_of_mem e hx)
        refine ⟨j :: es', ?_, by simp [hlen'], ?_⟩
        · rw [isDiwalk_cons]
          exact ⟨Finset.mem_univ _, by rw [hj_eq]; exact hl.2.1, by rw [hj_eq]; exact hes'⟩
        · rw [walkCost_cons, walkCost_cons, hj_cost]
          have hdiv_le : (((I.costs.getD e.val 0 * W'.verts.length * q) / Δ : ℕ) : ℝ) ≤
              (I.costs.getD e.val 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) := by
            have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
            rw [le_div_iff₀ hΔR]
            have hmul : (I.costs.getD e.val 0 * W'.verts.length * q) / Δ * Δ ≤
                I.costs.getD e.val 0 * W'.verts.length * q := Nat.div_mul_le_self _ _
            exact_mod_cast hmul
          have hMe : M.cost e = (I.costs.getD e.val 0 : ℝ) := rfl
          rw [hMe]
          simp only [Nat.cast_add, Nat.cast_one, List.length_cons]
          linarith [show (I.costs.getD e.val 0 + walkCost M.cost es) *
              (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) =
              (I.costs.getD e.val 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) +
              walkCost M.cost es * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ)
              by ring]
    obtain ⟨p', hp', -, hpcost'⟩ :=
      hlift r p (hp.isDiwalk.mono (Finset.subset_univ _)) hall_e
    have hplen_le : p.length ≤ W'.verts.length := by
      have hsub : (diwalkVertices M.graph r p).toFinset ⊆ W'.verts.toFinset := by
        intro x hx
        have hxmem := List.mem_toFinset.mp hx
        have hall_v : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
            IsDiwalk M.graph Finset.univ a v l → a ∈ W'.verts →
            (∀ e ∈ l, (M.graph.edges[e]).2 ∈ W'.verts) →
            ∀ y ∈ diwalkVertices M.graph a l, y ∈ W'.verts := by
          intro a l hl ha h2 y hy
          induction l generalizing a with
          | nil => rw [diwalkVertices_nil] at hy; exact (List.mem_singleton.mp hy) ▸ ha
          | cons e es ih =>
            rw [isDiwalk_cons] at hl; rw [diwalkVertices_cons] at hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact ha
            · exact ih _ hl.2.2 (h2 e List.mem_cons_self)
                (fun x hx => h2 x (List.mem_cons_of_mem e hx)) hy'
        have hV := hwf.1; rw [validGraph_iff] at hV
        refine List.mem_toFinset.mpr (hall_v r p (hp.isDiwalk.mono (Finset.subset_univ _))
          (hroots_V' r (by
            change r ∈ W'.roots
            rw [hW'_roots]
            exact (mem_dedupNat _ _).mpr (List.mem_toFinset.mp hr)))
          (fun e he => (hV'_mem _).mpr ⟨(mem_dedupNat _ _).mpr
            (hV _ (List.getElem_mem e.isLt)).2, (hall_e e he).2.1⟩)
          x hxmem)
      have hcard := Finset.card_le_card hsub
      have hndW : W'.verts.Nodup := hnd.filter _
      rw [List.toFinset_card_of_nodup hp.nodup_vertices,
        List.toFinset_card_of_nodup hndW, length_diwalkVertices] at hcard
      omega
    have hr' : r ∈ (W'.toMRDSTInstance hwf').roots := by
      simpa [WorkInst.toMRDSTInstance_roots, hW'_roots, roots, M,
        NatMRDSTInstance.toMRDSTInstance_roots, mem_dedupNat] using hr
    have hdist_le : distFromSet (W'.toMRDSTInstance hwf').graph
        (W'.toMRDSTInstance hwf').cost (W'.toMRDSTInstance hwf').roots v ≤
        (walkCost (W'.toMRDSTInstance hwf').cost p' : WithTop ℝ) :=
      (distFromSet_le hr').trans (dist_le_walkCost (W'.toMRDSTInstance hwf').cost_nonneg hp')
    refine hdist_le.trans (WithTop.coe_le_coe.mpr ?_)
    have hcard_V' : (vertexFinset (W'.toMRDSTInstance hwf').graph).card = W'.verts.length := by
      have hset : vertexFinset (W'.toMRDSTInstance hwf').graph = W'.verts.toFinset := by
        ext x; simp [mem_vertexFinset, WorkInst.toMRDSTInstance_vertices]
      have hndW : W'.verts.Nodup := hnd.filter _
      rw [hset, List.toFinset_card_of_nodup hndW]
    have hcard_T' : (W'.toMRDSTInstance hwf').terminals.card = terms.length := by
      have hset : (W'.toMRDSTInstance hwf').terminals = terms.toFinset := by
        ext x; simp [WorkInst.toMRDSTInstance_terminals, hW'_terms]
      have hndT : terms.Nodup := nodup_dedupNat I.terminals
      rw [hset, List.toFinset_card_of_nodup hndT]
    rw [hcard_V', hcard_T']
    have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_calc : walkCost M.cost p * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) ≤
        (((terms.length * W'.verts.length : ℕ) : ℝ) / (1 / (q : ℝ))) := by
      have h1 : walkCost M.cost p * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) ≤
          (B : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) := by
        gcongr
      have h2 : (B : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) =
          (((terms.length * W'.verts.length : ℕ) : ℝ) / (1 / (q : ℝ))) := by
        simp only [B, Nat.cast_mul]; field_simp
      linarith
    have hplen_R : (p.length : ℝ) ≤ (W'.verts.length : ℝ) := Nat.cast_le.mpr hplen_le
    linarith

/-- Exact correctness of `scaleMRDSTInstance` (**Polynomial-Time Lemma 5**):
when `I` is well-formed, planar, feasible, `q ≥ 1`, and `Δ > 0`, the returned `WorkInst` `W'` is
well-formed, planar, feasible, satisfies `HasPolyBoundedIntDistances (1 / q)`, preserves original
edge endpoints & IDs, scales costs tightly (`I.cost · n' · q / Δ ≤ c' ≤ I.cost · n' · q / Δ + 1`),
and satisfies `M'.optCost ≤ M.optCost · n' · q / Δ + n'`. -/
theorem scaleMRDSTInstance_spec (I : NatMRDSTInstance) (hwf : I.WellFormed)
    (hP : IsPlanar I.graph) (hF : (I.toMRDSTInstance hwf).Feasible)
    (q : ℕ) (hq : 1 ≤ q)
    (hΔ_pos : 0 < (scaleMRDSTInstance I q).2) :
    let res := scaleMRDSTInstance I q
    let W' := res.1
    let Δ := res.2
    let M := I.toMRDSTInstance hwf
    ∃ (hwf' : W'.WellFormed),
      let M' := W'.toMRDSTInstance hwf'
      IsPlanar M'.graph ∧ M'.Feasible ∧
      M'.roots = M.roots ∧ M'.terminals = M.terminals ∧
      HasPolyBoundedIntDistances (1 / (q : ℝ)) M' ∧
      (∀ e ∈ W'.edges, ∃ he : e.2.2 < I.graph.edges.length,
        I.graph.edges[e.2.2]'he = e.1 ∧
        ((I.costs.getD e.2.2 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ)) / (Δ : ℝ) ≤ (e.2.1 : ℝ) ∧
        (e.2.1 : ℝ) ≤
          ((I.costs.getD e.2.2 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ)) / (Δ : ℝ) + 1) ∧
      0 < W'.verts.length ∧
      M'.optCost ≤ M.optCost * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) + (W'.verts.length : ℝ) ∧
      (Δ : ℝ) ≤ M.optCost := by
  intro res W' Δ M
  let verts := dedupNat I.graph.vertices
  let edges : List WorkEdge := rawWorkEdges I
  let roots := dedupNat I.roots
  let terms := dedupNat I.terminals
  let tbl := multiBFS verts edges roots
  let B := terms.length * Δ
  have hW'_roots : W'.roots = roots := rfl
  have hW'_terms : W'.terminals = terms := rfl
  have hW'_verts : W'.verts = verts.filter fun v =>
      (tbl.getD (verts.idxOf v) none).elim false (fun e => decide (e.1 ≤ B)) := rfl
  have hW'_edges : W'.edges = (edges.filter fun x => memNat x.1.1 W'.verts &&
      memNat x.1.2 W'.verts && decide (x.2.1 ≤ B)).map fun x => (x.1,
        (if Δ == 0 then 1 else (x.2.1 * W'.verts.length * q) / Δ + 1, x.2.2)) := rfl
  have hnd : verts.Nodup := nodup_dedupNat _
  have hedges : ∀ e ∈ edges, e.1.1 ∈ verts ∧ e.1.2 ∈ verts := rawWorkEdges_endpoints hwf
  have hroots : ∀ r ∈ roots, r ∈ verts := fun r hr =>
    (mem_dedupNat _ _).mpr (hwf.2.2.1 r ((mem_dedupNat _ _).mp hr))
  have hG_edges_eq : (edges.map Prod.fst) = I.graph.edges := rawWorkEdges_map_fst I
  let G' : Graph := ⟨verts, edges.map Prod.fst⟩
  let c' : Fin G'.edges.length → ℝ := fun e => ((edges[e.val]'(by simpa [G'] using e.isLt)).2.1 : ℝ)
  have hlen_eq : M.graph.edges.length = G'.edges.length :=
    congrArg List.length hG_edges_eq.symm
  -- Distance equality between `G'` and `M.graph`.
  have hdist_eq : ∀ v,
      distFromSet G' c' roots.toFinset v = distFromSet M.graph M.cost M.roots v := by
    intro v
    have hR_eq : roots.toFinset = M.roots := by
      ext x; simp [roots, M, NatMRDSTInstance.toMRDSTInstance_roots, mem_dedupNat]
    rw [hR_eq]
    have hdist_r : ∀ r, dist G' c' r v = dist M.graph M.cost r v := by
      intro r
      have hcast : ∀ (q : List (Fin M.graph.edges.length)),
          IsDiwalk M.graph Finset.univ r v q ↔
            IsDiwalk G' Finset.univ r v (q.map (finCongr hlen_eq)) := by
        intro q
        induction q generalizing r with
        | nil => simp only [List.map_nil, isDiwalk_nil]
        | cons e es ih =>
          rw [List.map_cons, isDiwalk_cons, isDiwalk_cons]
          have heq : G'.edges[finCongr hlen_eq e] = M.graph.edges[e] := by
            have he_lt : e.val < I.graph.edges.length := e.isLt
            have hget := congrArg (fun xs => xs.getD e.val (0, 0)) hG_edges_eq
            rw [List.getD_eq_getElem _ _ (by rw [hG_edges_eq]; exact he_lt),
              List.getD_eq_getElem _ _ he_lt] at hget
            exact hget
          simp only [Finset.mem_univ, true_and, heq]
          exact and_congr_right fun _ => ih _
      have hcost_q : ∀ (q : List (Fin M.graph.edges.length)),
          walkCost c' (q.map (finCongr hlen_eq)) = walkCost M.cost q := by
        intro q
        induction q with
        | nil => simp only [List.map_nil, walkCost_nil]
        | cons e es ih =>
          rw [List.map_cons, walkCost_cons, walkCost_cons, ih]
          congr 1
          have he_edges : e.val < edges.length := by
            simpa [edges, rawWorkEdges, M, NatMRDSTInstance.toMRDSTInstance_graph] using e.isLt
          change ((edges[e.val]'he_edges).2.1 : ℝ) = (I.costs.getD e.val 0 : ℝ)
          simp [edges, rawWorkEdges, List.getElem_zipIdx]
      apply le_antisymm
      · by_cases hr : Reachable M.graph Finset.univ r v
        · obtain ⟨p, hp, hpc, -⟩ := exists_min_dipath_of_reachable M.cost_nonneg hr
          rw [← hpc, ← hcost_q p]
          exact dist_le_walkCost (fun _ => Nat.cast_nonneg _) ((hcast p).mp hp.isDiwalk)
        · have htop : dist M.graph M.cost r v = ⊤ :=
            not_not.mp (mt dist_ne_top_iff_reachable.mp hr)
          rw [htop]; exact le_top
      · by_cases hr : Reachable G' Finset.univ r v
        · obtain ⟨p', hp', hpc', -⟩ :=
            exists_min_dipath_of_reachable (c := c') (fun _ => Nat.cast_nonneg _) hr
          let p := p'.map (finCongr hlen_eq.symm)
          have hp_back : p.map (finCongr hlen_eq) = p' := by
            apply List.ext_getElem (by simp [p])
            intro i _ _; simp [p]
          rw [← hpc', ← hp_back, hcost_q p]
          exact dist_le_walkCost M.cost_nonneg ((hcast p).mpr (hp_back.symm ▸ hp'.isDiwalk))
        · have htop : dist G' c' r v = ⊤ := not_not.mp (mt dist_ne_top_iff_reachable.mp hr)
          rw [htop]; exact le_top
    apply le_antisymm
    · obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := M.graph) (c := M.cost)
        M.roots_nonempty v
      rw [hdeq, ← hdist_r r]
      exact distFromSet_le hr
    · obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := G') (c := c') M.roots_nonempty v
      rw [hdeq, hdist_r r]
      exact distFromSet_le hr
  -- Every terminal is reachable (since `M.Feasible`), so `tbl[idxOf t] = some (dt, ...)`.
  have hterm_entry : ∀ t ∈ terms,
      ∃ dt ht pt, tbl.getD (verts.idxOf t) none = some (dt, (ht, pt)) ∧
        ((dt : ℝ) : WithTop ℝ) = distFromSet M.graph M.cost M.roots t ∧ dt ≤ Δ := by
    intro t ht
    have ht_V : t ∈ verts := (mem_dedupNat _ _).mpr (hwf.2.2.2.2.1 t ((mem_dedupNat _ _).mp ht))
    have hi : verts.idxOf t < verts.length := List.idxOf_lt_length_iff.mpr ht_V
    have hvi : verts[verts.idxOf t]'hi = t := List.getElem_idxOf hi
    have hspec := multiBFS_spec verts edges roots hnd hedges hroots (verts.idxOf t) hi
    cases hval : tbl[verts.idxOf t]'(by rw [length_multiBFS]; exact hi) with
    | none =>
      obtain ⟨F₀, hF₀⟩ := (MRDSTInstance.feasible_iff_exists M).mp hF
      rw [MRDSTInstance.isFeasible_iff M F₀] at hF₀
      obtain ⟨r₀, hr₀, hreach₀⟩ := hF₀ t (List.mem_toFinset.mpr ((mem_dedupNat _ _).mp ht))
      have hreach_G' : ∃ r ∈ roots.toFinset, Reachable G' Finset.univ r t := by
        refine ⟨r₀,
          by simpa [roots, M, NatMRDSTInstance.toMRDSTInstance_roots, mem_dedupNat] using hr₀, ?_⟩
        obtain ⟨q', hq'⟩ := reachable_iff_exists_isDipath.mp hreach₀
        exact Reachable.of_isDiwalk (isDiwalk_map_of_edges_eq hG_edges_eq.symm hq'.isDiwalk)
      exact ((hspec.1.mp hval) (by rwa [hvi])).elim
    | some entry =>
      rcases entry with ⟨dt, ht', pt⟩
      have hgetD : tbl.getD (verts.idxOf t) none = some (dt, (ht', pt)) := by
        rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval]
      have hdt_le : dt ≤ Δ := by
        have := (foldl_max_ge (fun x => (tbl.getD (verts.idxOf x) none).elim 0 Prod.fst)
          terms 0).2 t ht
        rwa [hgetD] at this
      have hd_eq := (hspec.2 dt ht' pt hval).2.1
      rw [hvi, hdist_eq] at hd_eq
      exact ⟨dt, ht', pt, hgetD, hd_eq, hdt_le⟩
  -- `Δ` is achieved by some terminal (since `Δ > 0`), hence `(Δ : ℝ) ≤ M.optCost`.
  have hΔ_le_opt : (Δ : ℝ) ≤ M.optCost := by
    have hex : ∃ t ∈ terms, (tbl.getD (verts.idxOf t) none).elim 0 Prod.fst = Δ := by
      have hfold_mem : ∀ (l : List ℕ) (acc : ℕ),
          l.foldl (fun a x => max a ((tbl.getD (verts.idxOf x) none).elim 0 Prod.fst)) acc = acc ∨
          ∃ x ∈ l, (tbl.getD (verts.idxOf x) none).elim 0 Prod.fst =
            l.foldl (fun a x => max a ((tbl.getD (verts.idxOf x) none).elim 0 Prod.fst)) acc := by
        intro l
        induction l with
        | nil => intro acc; exact Or.inl rfl
        | cons x xs ih =>
          intro acc; rw [List.foldl_cons]
          rcases ih (max acc ((tbl.getD (verts.idxOf x) none).elim 0 Prod.fst)) with
            h | ⟨y, hy, hy_eq⟩
          · rcases max_choice acc ((tbl.getD (verts.idxOf x) none).elim 0 Prod.fst) with hm | hm
            · exact Or.inl (h.trans hm)
            · exact Or.inr ⟨x, List.mem_cons_self, (h.trans hm).symm⟩
          · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hy_eq⟩
      rcases hfold_mem terms 0 with h0 | hex
      · change (scaleMRDSTInstance I q).2 = 0 at h0; omega
      · exact hex
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := hex
    obtain ⟨dt, _ht', _pt', hgetD, hd_eq, -⟩ := hterm_entry t₀ ht₀
    rw [hgetD] at ht₀_eq
    dsimp only [Option.elim_some] at ht₀_eq
    subst ht₀_eq
    obtain ⟨F_opt, hF_opt, hopt_eq⟩ := M.exists_opt_solution hF
    rw [MRDSTInstance.isFeasible_iff _ _] at hF_opt
    obtain ⟨r₀, hr₀, hreach₀⟩ := hF_opt t₀ (List.mem_toFinset.mpr ((mem_dedupNat _ _).mp ht₀))
    obtain ⟨p₀, hp₀⟩ := reachable_iff_exists_isDipath.mp hreach₀
    have hle1 : distFromSet M.graph M.cost M.roots t₀ ≤ (walkCost M.cost p₀ : WithTop ℝ) :=
      (distFromSet_le hr₀).trans
        (dist_le_walkCost M.cost_nonneg (hp₀.isDiwalk.mono (Finset.subset_univ _)))
    have hle2 : walkCost M.cost p₀ ≤ edgeSetCost M.cost F_opt := by
      rw [hp₀.walkCost_eq_edgeSetCost]
      exact edgeSetCost_mono M.cost_nonneg
        (fun e he => hp₀.isDiwalk.mem_edges (List.mem_toFinset.mp he))
    rw [← hd_eq] at hle1
    have hle1' : (Δ : ℝ) ≤ walkCost M.cost p₀ := WithTop.coe_le_coe.mp hle1
    linarith
  -- Also `M.optCost ≤ terms.length * Δ = B`!
  have hopt_le_B : M.optCost ≤ (B : ℝ) := by
    -- Take union of shortest paths to each terminal `t ∈ terms`.
    have hsum_le : M.optCost ≤ (terms.length : ℝ) * (Δ : ℝ) := by
      have hex_path : ∀ t ∈ M.terminals,
          ∃ (r : ℕ) (p : List (Fin M.graph.edges.length)),
            r ∈ M.roots ∧ IsDipath M.graph Finset.univ r t p ∧ walkCost M.cost p ≤ (Δ : ℝ) := by
        intro t ht
        have ht_terms : t ∈ terms := (mem_dedupNat _ _).mpr (List.mem_toFinset.mp ht)
        obtain ⟨dt, -, -, -, hd_eq, hdt_le⟩ := hterm_entry t ht_terms
        obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := M.graph) (c := M.cost)
          M.roots_nonempty t
        have htop : dist M.graph M.cost r t ≠ ⊤ := by
          rw [← hdeq, ← hd_eq]; exact WithTop.coe_ne_top
        obtain ⟨p, hp, hpcost, -⟩ :=
          exists_min_dipath_of_reachable M.cost_nonneg (dist_ne_top_iff_reachable.mp htop)
        refine ⟨r, p, hr, hp, ?_⟩
        rw [← hdeq, ← hd_eq] at hpcost
        have hce : walkCost M.cost p = (dt : ℝ) := WithTop.coe_inj.mp hpcost
        rw [hce]; exact_mod_cast hdt_le
      classical
      choose r_of p_of hr_of hp_of hpc_of using fun (t : M.terminals) => hex_path t.1 t.2
      let F_union : Finset (Fin M.graph.edges.length) :=
        Finset.univ.biUnion fun t : M.terminals => (p_of t).toFinset
      have hFu_feas : M.IsFeasible F_union := by
        rw [MRDSTInstance.isFeasible_iff M F_union]
        intro t ht
        refine ⟨r_of ⟨t, ht⟩, hr_of ⟨t, ht⟩, Reachable.of_isDiwalk (p := p_of ⟨t, ht⟩) ?_⟩
        have hgen : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
            IsDiwalk M.graph Finset.univ a t l → (∀ e ∈ l, e ∈ F_union) →
            IsDiwalk M.graph F_union a t l := by
          intro a l hl hmem
          induction l generalizing a with
          | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
          | cons e es ih =>
            rw [isDiwalk_cons] at hl ⊢
            exact ⟨hmem e List.mem_cons_self, hl.2.1,
              ih _ hl.2.2 fun x hx => hmem x (List.mem_cons_of_mem e hx)⟩
        exact hgen _ _ (hp_of ⟨t, ht⟩).isDiwalk fun e he =>
          Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, List.mem_toFinset.mpr he⟩
      have hcost_u : edgeSetCost M.cost F_union ≤ ∑ t : M.terminals, walkCost M.cost (p_of t) := by
        have hbi : ∀ (S : Finset M.terminals),
            edgeSetCost M.cost (S.biUnion fun t => (p_of t).toFinset) ≤
              ∑ t ∈ S, edgeSetCost M.cost (p_of t).toFinset := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp [edgeSetCost_eq_sum]
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hu := edgeSetCost_union_le M.cost_nonneg (p_of a).toFinset
              (s.biUnion fun t => (p_of t).toFinset)
            linarith
        refine (hbi Finset.univ).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [(hp_of t).walkCost_eq_edgeSetCost]
      have hsum_Δ :
          (∑ t : M.terminals, walkCost M.cost (p_of t)) ≤ (terms.length : ℝ) * (Δ : ℝ) := by
        have hcard : M.terminals.card = terms.length := by
          have hset : M.terminals = terms.toFinset := by
            ext x; simp [terms, M, NatMRDSTInstance.toMRDSTInstance_terminals, mem_dedupNat]
          rw [hset, List.toFinset_card_of_nodup (nodup_dedupNat I.terminals)]
        calc ∑ t : M.terminals, walkCost M.cost (p_of t)
            ≤ ∑ _t : M.terminals, (Δ : ℝ) := Finset.sum_le_sum fun t _ => hpc_of t
          _ = (M.terminals.card : ℝ) * (Δ : ℝ) := by simp
          _ = (terms.length : ℝ) * (Δ : ℝ) := by rw [hcard]
      exact (M.optCost_le hFu_feas).trans (hcost_u.trans hsum_Δ)
    simpa [B, Nat.cast_mul] using hsum_le
  -- Check `W'.verts` membership characterization: `v ∈ W'.verts ↔ v ∈ verts ∧ distFromSet ≤ B`.
  have hV'_mem : ∀ v, v ∈ W'.verts ↔
      v ∈ verts ∧ distFromSet M.graph M.cost M.roots v ≤ ((B : ℝ) : WithTop ℝ) := by
    intro v
    rw [hW'_verts, List.mem_filter]
    constructor
    · rintro ⟨hv, hpass⟩
      have hi : verts.idxOf v < verts.length := List.idxOf_lt_length_iff.mpr hv
      have hvi : verts[verts.idxOf v]'hi = v := List.getElem_idxOf hi
      rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi)] at hpass
      cases hval : tbl[verts.idxOf v]'(by rw [length_multiBFS]; exact hi) with
      | none => rw [hval] at hpass; simp at hpass
      | some entry =>
        rcases entry with ⟨d, h, p⟩
        rw [hval] at hpass
        simp only [Option.elim_some, decide_eq_true_eq] at hpass
        have hd := ((multiBFS_spec verts edges roots hnd hedges hroots _ hi).2 d h p hval).2.1
        rw [hvi, hdist_eq] at hd
        refine ⟨hv, ?_⟩
        rw [← hd]
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hpass)
    · rintro ⟨hv, hle⟩
      have hi : verts.idxOf v < verts.length := List.idxOf_lt_length_iff.mpr hv
      have hvi : verts[verts.idxOf v]'hi = v := List.getElem_idxOf hi
      have hspec := multiBFS_spec verts edges roots hnd hedges hroots _ hi
      refine ⟨hv, ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi)]
      cases hval : tbl[verts.idxOf v]'(by rw [length_multiBFS]; exact hi) with
      | none =>
        have htop : distFromSet M.graph M.cost M.roots v = ⊤ := by
          rw [← hdist_eq]
          have hnot := hspec.1.mp hval
          rw [hvi] at hnot
          have hall_top : ∀ r ∈ roots.toFinset, dist G' c' r v = ⊤ := by
            intro r hr
            exact not_not.mp (mt dist_ne_top_iff_reachable.mp fun hreach => hnot ⟨r, hr, hreach⟩)
          have hRne : roots.toFinset.Nonempty := by
            obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil I.roots hwf.2.2.2.1
            exact ⟨r₀, List.mem_toFinset.mpr ((mem_dedupNat _ _).mpr hr₀)⟩
          obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := G') (c := c') hRne v
          rw [hdeq, hall_top r hr]
        rw [htop] at hle
        exact (not_le_of_gt (WithTop.coe_lt_top (B : ℝ)) hle).elim
      | some entry =>
        rcases entry with ⟨d, h, p⟩
        simp only [Option.elim_some, decide_eq_true_eq]
        have hd := (hspec.2 d h p hval).2.1
        rw [hvi, hdist_eq] at hd
        rw [← hd] at hle
        exact_mod_cast WithTop.coe_le_coe.mp hle
  -- Check `W'.WellFormed`!
  have hroots_V' : ∀ r ∈ W'.roots, r ∈ W'.verts := by
    intro r hr
    rw [hV'_mem]
    refine ⟨hroots r hr, ?_⟩
    have hrM : r ∈ M.roots := List.mem_toFinset.mpr ((mem_dedupNat _ _).mp hr)
    exact ((distFromSet_le hrM).trans_eq (dist_self M.cost_nonneg r)).trans
      (WithTop.coe_le_coe.mpr (Nat.cast_nonneg B))
  have hterms_V' : ∀ t ∈ W'.terminals, t ∈ W'.verts := by
    intro t ht
    rw [hV'_mem]
    have ht_V : t ∈ verts := (mem_dedupNat _ _).mpr (hwf.2.2.2.2.1 t ((mem_dedupNat _ _).mp ht))
    obtain ⟨dt, -, -, -, hd_eq, hdt_le⟩ := hterm_entry t ht
    refine ⟨ht_V, ?_⟩
    rw [← hd_eq]
    have h1 : 1 ≤ terms.length := List.length_pos_of_mem ht
    exact WithTop.coe_le_coe.mpr (by
      have : dt ≤ terms.length * Δ := hdt_le.trans (Nat.le_mul_of_pos_left Δ h1)
      exact_mod_cast this)
  have hwf' : W'.WellFormed := by
    refine ⟨hnd.filter _, ?_, hroots_V', ?_, nodup_dedupNat _, hterms_V', nodup_dedupNat _, ?_⟩
    · intro e he
      rw [hW'_edges, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      rw [List.mem_filter] at he₀
      simp only [Bool.and_eq_true] at he₀
      exact ⟨(memNat_eq_true_iff _ _).mp he₀.2.1.1, (memNat_eq_true_iff _ _).mp he₀.2.1.2⟩
    · intro hnil
      obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil I.roots hwf.2.2.2.1
      have : r₀ ∈ W'.roots := (mem_dedupNat _ _).mpr hr₀
      rw [hnil] at this; cases this
    · intro r hr ht
      exact hwf.2.2.2.2.2 r ((mem_dedupNat _ _).mp hr) ((mem_dedupNat _ _).mp ht)
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hΔ_le_opt⟩
  · -- Planarity of `W'.toMRDSTInstance.graph`: its edges are a sublist of `I.graph.edges`!
    have hsub_e : (W'.toMRDSTInstance hwf').graph.edges <+ I.graph.edges := by
      have hmap_eq : (W'.toMRDSTInstance hwf').graph.edges =
          (edges.filter fun e => memNat e.1.1 W'.verts && memNat e.1.2 W'.verts &&
            decide (e.2.1 ≤ B)).map Prod.fst := by
        rw [WorkInst.toMRDSTInstance_edges, hW'_edges, List.map_map]; rfl
      rw [hmap_eq, ← hG_edges_eq]
      exact List.filter_sublist.map Prod.fst
    have hPmid := isPlanar_of_sublist_edges hwf.1 hsub_e hP
    have hVmid : ValidGraph ⟨I.graph.vertices, (W'.toMRDSTInstance hwf').graph.edges⟩ := by
      have hV := hwf.1; rw [validGraph_iff] at hV ⊢
      exact fun p hp => hV p (hsub_e.subset hp)
    exact isPlanar_of_edges_eq hVmid (W'.toMRDSTInstance hwf').valid rfl hPmid
  · -- Feasibility of `M'`: lift an optimal solution of `M` whose edges all have endpoints in `V'`
    -- and cost `≤ B`!
    obtain ⟨F_opt, hF_opt, hopt_eq⟩ := M.exists_opt_solution hF
    rw [MRDSTInstance.isFeasible_iff _ _] at hF_opt
    have hkept_edge : ∀ e : Fin I.graph.edges.length,
        (I.graph.edges[e]).1 ∈ W'.verts → (I.graph.edges[e]).2 ∈ W'.verts →
        I.costs.getD e.val 0 ≤ B →
        ∃ j : Fin W'.edges.length, (W'.edges[j]).1 = I.graph.edges[e] ∧
          (W'.edges[j]).2.2 = e.val := by
      intro e h1 h2 hc
      have he_W' := mem_scaleMRDSTInstance_edges I q e h1 h2 hc
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he_W'
      refine ⟨⟨j, hj⟩, ?_, ?_⟩
      · change (W'.edges[j]'hj).1 = _; rw [hj_eq]
      · change (W'.edges[j]'hj).2.2 = _; rw [hj_eq]
    rw [MRDSTInstance.feasible_iff, MRDSTInstance.isFeasible_iff _ _]
    intro t ht
    have htM : t ∈ M.terminals := by
      simpa [WorkInst.toMRDSTInstance_terminals, hW'_terms, terms, M,
        NatMRDSTInstance.toMRDSTInstance_terminals, mem_dedupNat] using ht
    obtain ⟨r, hr, hreach⟩ := hF_opt t htM
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    have hpcost : walkCost M.cost p ≤ (B : ℝ) := by
      have h1 : walkCost M.cost p ≤ edgeSetCost M.cost F_opt := by
        rw [hp.walkCost_eq_edgeSetCost]
        exact edgeSetCost_mono M.cost_nonneg fun e he =>
          hp.isDiwalk.mem_edges (List.mem_toFinset.mp he)
      linarith
    have hall_e := dipath_edges_le_bound hr (hp.isDiwalk.mono (Finset.subset_univ _)) hpcost
    refine ⟨r, by simpa [WorkInst.toMRDSTInstance_roots, hW'_roots, roots, M,
      NatMRDSTInstance.toMRDSTInstance_roots, mem_dedupNat] using hr, ?_⟩
    have hlift : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
        IsDiwalk M.graph Finset.univ a t l →
        (∀ e ∈ l, distFromSet M.graph M.cost M.roots (M.graph.edges[e]).1 ≤ ((B : ℝ) : WithTop ℝ) ∧
          distFromSet M.graph M.cost M.roots (M.graph.edges[e]).2 ≤ ((B : ℝ) : WithTop ℝ) ∧
          M.cost e ≤ (B : ℝ)) →
        Reachable (W'.toMRDSTInstance hwf').graph Finset.univ a t := by
      intro a l hl hbd
      induction l generalizing a with
      | nil => rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        obtain ⟨h1d, h2d, hce⟩ := hbd e List.mem_cons_self
        have hV := hwf.1; rw [validGraph_iff] at hV
        have h1V : (I.graph.edges[e]).1 ∈ W'.verts := (hV'_mem _).mpr
          ⟨(mem_dedupNat _ _).mpr (hV _ (List.getElem_mem e.isLt)).1, h1d⟩
        have h2V : (I.graph.edges[e]).2 ∈ W'.verts := (hV'_mem _).mpr
          ⟨(mem_dedupNat _ _).mpr (hV _ (List.getElem_mem e.isLt)).2, h2d⟩
        have hcnat : I.costs.getD e.val 0 ≤ B := by
          have : (I.costs.getD e.val 0 : ℝ) ≤ (B : ℝ) := hce
          exact_mod_cast this
        obtain ⟨j, hj_eq, -⟩ := hkept_edge e h1V h2V hcnat
        let jF : Fin (W'.toMRDSTInstance hwf').graph.edges.length :=
          ⟨j.val, by rw [WorkInst.toMRDSTInstance_edges_length]; exact j.isLt⟩
        have hstep : Reachable (W'.toMRDSTInstance hwf').graph Finset.univ a (M.graph.edges[e]).2 :=
          Reachable.of_isDiwalk (p := [jF]) (by
            rw [isDiwalk_cons, isDiwalk_nil]
            have hge : (W'.toMRDSTInstance hwf').graph.edges[jF] = M.graph.edges[e] := by
              rw [Fin.getElem_fin, WorkInst.toMRDSTInstance_edges_getElem]
              exact hj_eq
            exact ⟨Finset.mem_univ _, by rw [hge]; exact hl.2.1, by rw [hge]⟩)
        exact hstep.trans (ih _ hl.2.2 fun x hx => hbd x (List.mem_cons_of_mem e hx))
    exact hlift r p (hp.isDiwalk.mono (Finset.subset_univ _)) hall_e
  · ext x
    simp [WorkInst.toMRDSTInstance_roots, hW'_roots, roots, M,
      NatMRDSTInstance.toMRDSTInstance_roots, mem_dedupNat]
  · ext x
    simp [WorkInst.toMRDSTInstance_terminals, hW'_terms, terms, M,
      NatMRDSTInstance.toMRDSTInstance_terminals, mem_dedupNat]
  · exact scaleMRDSTInstance_polyBounded I hwf q hq hΔ_pos hwf' hV'_mem hroots_V'
  · -- Edge preservation & tight scaling bounds.
    intro e he
    have hΔ_ne : (Δ == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hΔ_pos)
    have hΔ_pos' : 0 < Δ := hΔ_pos
    have he' : e ∈ (edges.filter fun x => memNat x.1.1 W'.verts && memNat x.1.2 W'.verts &&
        decide (x.2.1 ≤ B)).map fun x => (x.1,
          (if Δ == 0 then 1 else (x.2.1 * W'.verts.length * q) / Δ + 1, x.2.2)) := he
    rw [List.mem_map] at he'
    obtain ⟨e₀, he₀_filt, rfl⟩ := he'
    have he₀_in := (List.mem_filter.mp he₀_filt).1
    simp only [edges, rawWorkEdges, List.mem_map] at he₀_in
    obtain ⟨p, hp, rfl⟩ := he₀_in
    have hzi := List.mem_zipIdx hp
    have hlt : p.2 < I.graph.edges.length := by omega
    refine ⟨hlt, hzi.2.2.symm, ?_, ?_⟩
    · simp only [hΔ_ne, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos'
      rw [div_le_iff₀ hΔR]
      have hR : ((I.costs.getD p.2 0 * W'.verts.length * q : ℕ) : ℝ) ≤
          (((I.costs.getD p.2 0 * W'.verts.length * q) / Δ + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
        have hnat : I.costs.getD p.2 0 * W'.verts.length * q ≤
            ((I.costs.getD p.2 0 * W'.verts.length * q) / Δ + 1) * Δ := by
          rw [Nat.add_mul, one_mul]
          have h1 := Nat.div_add_mod (I.costs.getD p.2 0 * W'.verts.length * q) Δ
          rw [Nat.mul_comm Δ _] at h1
          have h2 := Nat.mod_lt (I.costs.getD p.2 0 * W'.verts.length * q) hΔ_pos'
          omega
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hR
    · simp only [hΔ_ne, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos'
      have hmul : ((I.costs.getD p.2 0 * W'.verts.length * q) / Δ) * Δ ≤
          I.costs.getD p.2 0 * W'.verts.length * q := Nat.div_mul_le_self _ _
      have hdiv : (((I.costs.getD p.2 0 * W'.verts.length * q) / Δ : ℕ) : ℝ) ≤
          (I.costs.getD p.2 0 : ℝ) * (W'.verts.length : ℝ) * (q : ℝ) / (Δ : ℝ) := by
        rw [le_div_iff₀ hΔR]; exact_mod_cast hmul
      linarith
  · -- `0 < W'.verts.length`
    obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil I.roots hwf.2.2.2.1
    exact List.length_pos_of_mem (hroots_V' r₀ ((mem_dedupNat _ _).mpr hr₀))
  · -- `M'.optCost ≤ M.optCost * n' * q / Δ + n'`.
    exact scaleMRDSTInstance_optCost_le I hwf hF q hΔ_pos hwf' hopt_le_B hV'_mem

end Papers.arxiv_2302_04747
