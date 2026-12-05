module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.PathDecomp
public import Papers.arxiv_2307_12646.ActivationPath
public import Papers.arxiv_2307_12646.ThreeCostTheory
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Attachment-path preprocessing definitions and structural lemmas

Executable definitions, per-edge structural lemmas, and polynomial-time preprocessing certificates
for the reduction (`arXiv:2307.12646` §3, lines 385–436) from *Activation 2-DP Augmentation* to
*3-Cost Hamiltonian Activation 2-DP Augmentation*.

## Main definitions

* `attachEdgeFilter`, `attachPairs`, `attachBuildEdge`, `buildThreeCostPairs`: construction of
  the auxiliary attachment-path subinstances and resulting 3-cost edges paired with non-zero
  augmenting edge witnesses.
* `pathWalkSeg`, `chainSegs`: path-reconstruction and attachment-chain utilities used by
  `HamiltonianReduction.lean`.

## Main results

* `mem_buildThreeCostPairs_spec`: backward witness and activation-cost specification for each
  generated 3-cost edge.
* `exists_threeCostEdge_of_attachWalk`: forward projection of an attachment walk in `G₀ ∪ F` to a
  3-cost edge in `Î`.
* `computableInPolyTime_buildThreeCostPairs`: polynomial-time preprocessing certificate for
  `buildThreeCostPairs`.
-/

public section

namespace Papers.arxiv_2307_12646

open Graph Graph.Walk Turing.MultiTapeTM ComputableInPolyTime

/-- Default sentinel 3-cost edge for total list lookup. -/
@[expose] def defaultThreeCostEdge : ThreeCostEdge := ⟨0, 0, 0, 0, 0⟩

/-! ### Executable attachment-path reduction `A ↦ Î` -/

/-- Filter and reweight a single original edge `(e, idx)` for the attachment-path subinstance
between vertices `u, v` on `P = (verts, pTags)` under endpoint activation budgets `(l_u, l_v)`. -/
@[expose] def attachEdgeFilter (A : AugInstance) (verts pTags : List ℕ)
    (u v l_u l_v : ℕ) (ep : ActivationEdge × ℕ) : List (ActivationEdge × ℕ) :=
  let e := ep.1
  let idx := ep.2
  let notP := !(pTags.any (· == idx))
  let uOk := !(verts.any (· == e.u)) || (e.u == u) || (e.u == v)
  let vOk := !(verts.any (· == e.v)) || (e.v == u) || (e.v == v)
  if !(notP && uOk && vOk) then []
  else if A.zeroEdges.any (· == idx) then
    [(⟨e.u, e.v, 0, 0⟩, idx)]
  else if decide (e.costAt u ≤ l_u) && decide (e.costAt v ≤ l_v) then
    let cu := if e.u == u || e.u == v then 0 else e.costU
    let cv := if e.v == u || e.v == v then 0 else e.costV
    [(⟨e.u, e.v, cu, cv⟩, idx)]
  else []

/-- Candidate reweighted edges paired with original edge indices for the attachment subinstance
between `u` and `v` at levels `(l_u, l_v)`. -/
@[expose] def attachPairs (A : AugInstance) (verts pTags : List ℕ)
    (u v l_u l_v : ℕ) : List (ActivationEdge × ℕ) :=
  A.graph.edges.zipIdx.flatMap fun ep => attachEdgeFilter A verts pTags u v l_u l_v ep

/-- Build at most one 3-cost edge `(a, b, l_u, midC, l_v)` together with its normalized non-zero
original edge list for a single quadruple `(a, b, l_u, l_v)`. -/
@[expose] def attachBuildEdge (A : AugInstance) (verts pTags : List ℕ)
    (a b l_u l_v : ℕ) : List (ThreeCostEdge × List ℕ) :=
  if decide (a < b) && decide (b < verts.length) then
    let u := verts.getD a 0
    let v := verts.getD b 0
    let pairs := attachPairs A verts pTags u v l_u l_v
    let inst : ActivationInstance := ⟨A.graph.numVerts, pairs.map Prod.fst, u, v⟩
    (solveActivationPath inst).elim [] fun L_sub =>
      let midC := inst.actCostList L_sub
      let origAll :=
        (L_sub.filter fun i => decide (i < pairs.length)).map fun i =>
          (pairs.getD i (defaultActEdge, 0)).2
      let origNonZero :=
        A.graph.normalizeEdges (origAll.filter fun idx => !(A.zeroEdges.any (· == idx)))
      [(⟨a, b, l_u, midC, l_v⟩, origNonZero)]
  else []

/-- Construct all 3-cost edges and their non-zero witness lists for `(A, verts, pTags)`. -/
@[expose] def buildThreeCostPairs (A : AugInstance) (verts pTags : List ℕ) :
    List (ThreeCostEdge × List ℕ) :=
  (List.range verts.length).flatMap fun a =>
    (List.range verts.length).flatMap fun b =>
      let u := verts.getD a 0
      let v := verts.getD b 0
      (levelsAt A.graph u).flatMap fun l_u =>
        (levelsAt A.graph v).flatMap fun l_v =>
          attachBuildEdge A verts pTags a b l_u l_v

/-! ### Path `P` reconstructed inside `A.graph.toGraph (A.zeroSet ∪ F)` -/

/-- Reconstruct a subwalk of length `d` starting at index `a` along `(verts, pTags)` inside
`A.graph.toGraph (A.zeroSet ∪ F)`. -/
def pathWalkSeg {A : AugInstance} {F : Finset (Fin A.graph.edges.length)}
    {verts pTags : List ℕ}
    (hlen : verts.length = pTags.length + 1)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    (htag_spec : ∀ idx ∈ pTags, idx ∈ A.zeroEdges ∧ idx < A.graph.edges.length)
    (hlink : ∀ (k : ℕ) (hk : k < pTags.length) (h1 : k < verts.length) (h2 : k + 1 < verts.length),
      let e := A.graph.edges.getD (pTags[k]'hk) defaultActEdge
      let u := verts[k]'h1
      let w := verts[k + 1]'h2
      (u = e.u ∧ w = e.v) ∨ (u = e.v ∧ w = e.u))
    (a : ℕ) : ∀ (d : ℕ) (h : a + d < verts.length),
      (A.graph.toGraph ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length))).Walk
        ⟨verts[a]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩
        ⟨verts[a + d]'h, hv_lt _ (List.getElem_mem h)⟩
  | 0, _ => Graph.Walk.nil
  | d + 1, h =>
    let k := a + d
    have hk : k < pTags.length := by omega
    have h1 : k < verts.length := by omega
    have h2 : k + 1 < verts.length := h
    have htag := htag_spec (pTags[k]'hk) (List.getElem_mem hk)
    let eFin : Fin A.graph.edges.length := ⟨pTags[k]'hk, htag.2⟩
    have hget : A.graph.edges.getD (pTags[k]'hk) defaultActEdge = A.graph.edges[eFin] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htag.2]; rfl
    have he_link :
        (A.graph.toGraph ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length))).IsLink
          eFin ⟨verts[k]'h1, hv_lt _ (List.getElem_mem h1)⟩
          ⟨verts[k + 1]'h2, hv_lt _ (List.getElem_mem h2)⟩ := by
      rw [A.graph.toGraph_isLink_iff]
      refine ⟨Finset.mem_coe.2 (Finset.mem_union_left F (A.mem_zeroSet.2 htag.1)), ?_⟩
      simpa only [hget] using hlink k hk h1 h2
    (pathWalkSeg hlen hv_lt htag_spec hlink a d (by omega)).append
      (Graph.Walk.cons eFin he_link Graph.Walk.nil)

/-- Length of `pathWalkSeg` is `d`. -/
theorem pathWalkSeg_length {A : AugInstance} {F : Finset (Fin A.graph.edges.length)}
    {verts pTags : List ℕ}
    (hlen : verts.length = pTags.length + 1)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    (htag_spec : ∀ idx ∈ pTags, idx ∈ A.zeroEdges ∧ idx < A.graph.edges.length)
    (hlink : ∀ (k : ℕ) (hk : k < pTags.length) (h1 : k < verts.length) (h2 : k + 1 < verts.length),
      let e := A.graph.edges.getD (pTags[k]'hk) defaultActEdge
      let u := verts[k]'h1
      let w := verts[k + 1]'h2
      (u = e.u ∧ w = e.v) ∨ (u = e.v ∧ w = e.u))
    (a : ℕ) : ∀ (d : ℕ) (h : a + d < verts.length),
      (pathWalkSeg (F := F) hlen hv_lt htag_spec hlink a d h).length = d
  | 0, _ => by simp [pathWalkSeg]
  | d + 1, h => by
    simp [pathWalkSeg, pathWalkSeg_length (F := F) hlen hv_lt htag_spec hlink a d (by omega)]

/-- Support characterization of `pathWalkSeg`. -/
theorem mem_support_pathWalkSeg_iff {A : AugInstance}
    {F : Finset (Fin A.graph.edges.length)} {verts pTags : List ℕ}
    (hlen : verts.length = pTags.length + 1)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    (htag_spec : ∀ idx ∈ pTags, idx ∈ A.zeroEdges ∧ idx < A.graph.edges.length)
    (hlink : ∀ (k : ℕ) (hk : k < pTags.length) (h1 : k < verts.length) (h2 : k + 1 < verts.length),
      let e := A.graph.edges.getD (pTags[k]'hk) defaultActEdge
      let u := verts[k]'h1
      let w := verts[k + 1]'h2
      (u = e.u ∧ w = e.v) ∨ (u = e.v ∧ w = e.u))
    (a : ℕ) : ∀ (d : ℕ) (h : a + d < verts.length) (w : Fin A.graph.numVerts),
      w ∈ (pathWalkSeg (F := F) hlen hv_lt htag_spec hlink a d h).support ↔
        ∃ k, a ≤ k ∧ k ≤ a + d ∧ ∃ hk : k < verts.length, verts[k]'hk = w.val
  | 0, h, w => by
    simp only [pathWalkSeg, Graph.Walk.support_nil, List.mem_singleton, Fin.ext_iff]
    constructor
    · intro hw; exact ⟨a, le_rfl, le_rfl, h, hw.symm⟩
    · rintro ⟨k, h1, h2, hk, hkw⟩
      have : k = a := by omega
      subst this; exact hkw.symm
  | d + 1, h, w => by
    simp only [pathWalkSeg, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, Fin.ext_iff,
      mem_support_pathWalkSeg_iff hlen hv_lt htag_spec hlink a d (by omega) w]
    constructor
    · rintro (⟨k, h1, h2, hk, hkw⟩ | hw)
      · exact ⟨k, h1, by omega, hk, hkw⟩
      · exact ⟨a + d + 1, by omega, le_rfl, h, hw.symm⟩
    · rintro ⟨k, h1, h2, hk, hkw⟩
      by_cases hkeq : k = a + d + 1
      · right; subst hkeq; exact hkw.symm
      · left; exact ⟨k, h1, by omega, hk, hkw⟩

/-- `pathWalkSeg` is a simple path whenever `verts` is duplicate-free. -/
theorem pathWalkSeg_isPath {A : AugInstance} {F : Finset (Fin A.graph.edges.length)}
    {verts pTags : List ℕ}
    (hnod : verts.Nodup) (hlen : verts.length = pTags.length + 1)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    (htag_spec : ∀ idx ∈ pTags, idx ∈ A.zeroEdges ∧ idx < A.graph.edges.length)
    (hlink : ∀ (k : ℕ) (hk : k < pTags.length) (h1 : k < verts.length) (h2 : k + 1 < verts.length),
      let e := A.graph.edges.getD (pTags[k]'hk) defaultActEdge
      let u := verts[k]'h1
      let w := verts[k + 1]'h2
      (u = e.u ∧ w = e.v) ∨ (u = e.v ∧ w = e.u))
    (a : ℕ) : ∀ (d : ℕ) (h : a + d < verts.length),
      (pathWalkSeg (F := F) hlen hv_lt htag_spec hlink a d h).IsPath
  | 0, _ => by rw [Graph.Walk.isPath_def]; simp [pathWalkSeg]
  | d + 1, h => by
    rw [Graph.Walk.isPath_def, pathWalkSeg, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.nodup_append]
    refine ⟨(Graph.Walk.isPath_def _).1
      (pathWalkSeg_isPath hnod hlen hv_lt htag_spec hlink a d (by omega)), by simp, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy
    rw [mem_support_pathWalkSeg_iff] at hx
    obtain ⟨k, _, hkd, hk, hkw⟩ := hx
    have hval : verts[k]'hk = verts[a + d + 1]'h := hkw.trans (congrArg Fin.val heq)
    have hkinj := List.nodup_iff_injective_getElem.1 hnod
      (a₁ := ⟨k, hk⟩) (a₂ := ⟨a + d + 1, h⟩) hval
    have : k = a + d + 1 := congrArg Fin.val hkinj
    omega

/-- Every edge of `pathWalkSeg` belongs to `pTags`. -/
theorem mem_edges_pathWalkSeg_mem_pTags {A : AugInstance}
    {F : Finset (Fin A.graph.edges.length)} {verts pTags : List ℕ}
    (hlen : verts.length = pTags.length + 1)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    (htag_spec : ∀ idx ∈ pTags, idx ∈ A.zeroEdges ∧ idx < A.graph.edges.length)
    (hlink : ∀ (k : ℕ) (hk : k < pTags.length) (h1 : k < verts.length) (h2 : k + 1 < verts.length),
      let e := A.graph.edges.getD (pTags[k]'hk) defaultActEdge
      let u := verts[k]'h1
      let w := verts[k + 1]'h2
      (u = e.u ∧ w = e.v) ∨ (u = e.v ∧ w = e.u))
    (a : ℕ) : ∀ (d : ℕ) (h : a + d < verts.length) (e : Fin A.graph.edges.length),
      e ∈ (pathWalkSeg (F := F) hlen hv_lt htag_spec hlink a d h).edges → e.val ∈ pTags
  | 0, _, _, he => by simp [pathWalkSeg] at he
  | d + 1, h, e, he => by
    simp only [pathWalkSeg, Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
      List.mem_append, List.mem_singleton] at he
    rcases he with h1 | rfl
    · exact mem_edges_pathWalkSeg_mem_pTags hlen hv_lt htag_spec hlink a d (by omega) e h1
    · exact List.getElem_mem (by omega)

/-! ### Properties of `attachPairs` and `buildThreeCostPairs` -/

private theorem mem_attachPairs_spec {A : AugInstance} {verts pTags : List ℕ}
    {u v l_u l_v : ℕ} {e' : ActivationEdge} {origIdx : ℕ}
    (hmem : (e', origIdx) ∈ attachPairs A verts pTags u v l_u l_v) :
    ∃ hlt : origIdx < A.graph.edges.length,
      let e0 := A.graph.edges[origIdx]'hlt
      origIdx ∉ pTags ∧
      (e0.u ∉ verts ∨ e0.u = u ∨ e0.u = v) ∧
      (e0.v ∉ verts ∨ e0.v = u ∨ e0.v = v) ∧
      e'.u = e0.u ∧ e'.v = e0.v ∧
      ((origIdx ∈ A.zeroEdges ∧ e'.costU = 0 ∧ e'.costV = 0) ∨
       (origIdx ∉ A.zeroEdges ∧ e0.costAt u ≤ l_u ∧ e0.costAt v ≤ l_v ∧
        e'.costU = (if e0.u = u ∨ e0.u = v then 0 else e0.costU) ∧
        e'.costV = (if e0.v = u ∨ e0.v = v then 0 else e0.costV))) := by
  simp only [attachPairs, List.mem_flatMap] at hmem
  obtain ⟨ep, hep, hfilt⟩ := hmem
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hep
  rw [List.length_zipIdx] at hk
  rw [List.getElem_zipIdx] at hget
  have he1 : ep.1 = A.graph.edges[k]'hk := (congrArg Prod.fst hget).symm
  have he2 : ep.2 = k := by simpa using (congrArg Prod.snd hget).symm
  unfold attachEdgeFilter at hfilt
  dsimp only at hfilt
  have hcond : (!(pTags.any (· == ep.2))) = true ∧
      (!(verts.any (· == ep.1.u)) || (ep.1.u == u) || (ep.1.u == v)) = true ∧
      (!(verts.any (· == ep.1.v)) || (ep.1.v == u) || (ep.1.v == v)) = true := by
    cases h1 : pTags.any (· == ep.2) <;>
      cases h2 : (!(verts.any (· == ep.1.u)) || (ep.1.u == u) || (ep.1.u == v)) <;>
      cases h3 : (!(verts.any (· == ep.1.v)) || (ep.1.v == u) || (ep.1.v == v)) <;>
      simp_all
  simp only [hcond.1, hcond.2.1, hcond.2.2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at hfilt
  have hnotP : ep.2 ∉ pTags := by
    have h1 := hcond.1
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h1
    intro hp; exact h1 ep.2 hp rfl
  have huOk' : ep.1.u ∉ verts ∨ ep.1.u = u ∨ ep.1.u = v := by
    have h2 := hcond.2.1
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h2
    rcases h2 with (h | h) | h
    · exact Or.inl fun hm => h _ hm rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hvOk' : ep.1.v ∉ verts ∨ ep.1.v = u ∨ ep.1.v = v := by
    have h3 := hcond.2.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h3
    rcases h3 with (h | h) | h
    · exact Or.inl fun hm => h _ hm rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have he1' : A.graph.edges[ep.2]'(he2 ▸ hk) = ep.1 := by simpa [he2] using he1.symm
  cases hzero : A.zeroEdges.any (· == ep.2) with
  | true =>
    simp only [hzero, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hfilt
    rcases hfilt with ⟨rfl, rfl⟩
    refine ⟨he2 ▸ hk, hnotP, he1'.symm ▸ huOk', he1'.symm ▸ hvOk',
      by simp [he1'], by simp [he1'], Or.inl ?_⟩
    obtain ⟨z, hz, hze⟩ := List.any_eq_true.1 hzero
    simp only [beq_iff_eq] at hze
    exact ⟨hze ▸ hz, rfl, rfl⟩
  | false =>
    simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hfilt
    cases hbud : (decide (ep.1.costAt u ≤ l_u) && decide (ep.1.costAt v ≤ l_v)) with
    | true =>
      simp only [hbud, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hfilt
      rcases hfilt with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbud
      have hnz : ep.2 ∉ A.zeroEdges := fun hz => by
        have hfalse := List.any_eq_false.1 hzero ep.2 hz
        simp at hfalse
      refine ⟨he2 ▸ hk, hnotP, he1'.symm ▸ huOk', he1'.symm ▸ hvOk',
        by simp [he1'], by simp [he1'], Or.inr ?_⟩
      refine ⟨hnz, he1'.symm ▸ hbud.1, he1'.symm ▸ hbud.2, ?_, ?_⟩
      · rw [he1']
        by_cases h : ep.1.u = u ∨ ep.1.u = v
        · rcases h with h | h <;> simp [h]
        · push Not at h; simp [h.1, h.2]
      · rw [he1']
        by_cases h : ep.1.v = u ∨ ep.1.v = v
        · rcases h with h | h <;> simp [h]
        · push Not at h; simp [h.1, h.2]
    | false =>
      simp [hbud] at hfilt

private theorem attachInstance_valid {A : AugInstance} (hA : A.Valid)
    {verts pTags : List ℕ} {u v l_u l_v : ℕ}
    (hu : u < A.graph.numVerts) (hv : v < A.graph.numVerts) (huv : u ≠ v) :
    (⟨A.graph.numVerts, (attachPairs A verts pTags u v l_u l_v).map Prod.fst, u, v⟩ :
      ActivationInstance).Valid where
  s_lt := hu
  t_lt := hv
  s_ne_t := huv
  edges_valid := by
    intro e' he'
    obtain ⟨⟨e'', origIdx⟩, hmem, rfl⟩ := List.mem_map.1 he'
    obtain ⟨hlt, _, _, _, heu, hev, _⟩ := mem_attachPairs_spec hmem
    have horig := hA.graph_valid.edges_valid (A.graph.edges[origIdx]'hlt) (List.getElem_mem hlt)
    exact ⟨heu ▸ horig.1, hev ▸ horig.2.1, by rw [heu, hev]; exact horig.2.2⟩

private theorem bool_ok_of_endpoint {verts : List ℕ} {x u v : ℕ}
    (hx : x ∉ verts ∨ x = u ∨ x = v) :
    (!(verts.any (· == x)) || (x == u) || (x == v)) = true := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  rcases hx with h | h | h
  · left; left; intro y hy hyx; exact h (hyx ▸ hy)
  · left; right; exact h
  · right; exact h

private theorem mem_attachPairs_of_zero {A : AugInstance} {verts pTags : List ℕ}
    {u v l_u l_v : ℕ} {e : Fin A.graph.edges.length}
    (hnotP : e.val ∉ pTags)
    (huOk : A.graph.edges[e].u ∉ verts ∨ A.graph.edges[e].u = u ∨ A.graph.edges[e].u = v)
    (hvOk : A.graph.edges[e].v ∉ verts ∨ A.graph.edges[e].v = u ∨ A.graph.edges[e].v = v)
    (hzero : e.val ∈ A.zeroEdges) :
    (⟨A.graph.edges[e].u, A.graph.edges[e].v, 0, 0⟩, e.val) ∈
      attachPairs A verts pTags u v l_u l_v := by
  simp only [attachPairs, List.mem_flatMap]
  refine ⟨(A.graph.edges[e], e.val), ?_, ?_⟩
  · have hlt : e.val < A.graph.edges.zipIdx.length := by rw [List.length_zipIdx]; exact e.isLt
    have hget : A.graph.edges.zipIdx[e.val]'hlt = (A.graph.edges[e], e.val) := by
      simp [List.getElem_zipIdx]
    exact hget ▸ List.getElem_mem hlt
  · unfold attachEdgeFilter
    dsimp only
    have h1 : (!(pTags.any (· == e.val))) = true := by
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro x hx hxe; exact hnotP (hxe ▸ hx)
    have h2 : (!(verts.any (· == A.graph.edges[e].u)) ||
        (A.graph.edges[e].u == u) || (A.graph.edges[e].u == v)) = true :=
      bool_ok_of_endpoint huOk
    have h3 : (!(verts.any (· == A.graph.edges[e].v)) ||
        (A.graph.edges[e].v == u) || (A.graph.edges[e].v == v)) = true :=
      bool_ok_of_endpoint hvOk
    have h4 : A.zeroEdges.any (· == e.val) = true :=
      List.any_eq_true.2 ⟨e.val, hzero, by simp⟩
    simp only [h1, h2, h3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h4,
      List.mem_singleton]

private theorem mem_attachPairs_of_nonZero {A : AugInstance} {verts pTags : List ℕ}
    {u v l_u l_v : ℕ} {e : Fin A.graph.edges.length}
    (hnotP : e.val ∉ pTags)
    (huOk : A.graph.edges[e].u ∉ verts ∨ A.graph.edges[e].u = u ∨ A.graph.edges[e].u = v)
    (hvOk : A.graph.edges[e].v ∉ verts ∨ A.graph.edges[e].v = u ∨ A.graph.edges[e].v = v)
    (hnz : e.val ∉ A.zeroEdges)
    (hbu : A.graph.edges[e].costAt u ≤ l_u) (hbv : A.graph.edges[e].costAt v ≤ l_v) :
    (⟨A.graph.edges[e].u, A.graph.edges[e].v,
      if A.graph.edges[e].u == u || A.graph.edges[e].u == v then 0 else A.graph.edges[e].costU,
      if A.graph.edges[e].v == u || A.graph.edges[e].v == v then 0 else A.graph.edges[e].costV⟩,
      e.val) ∈ attachPairs A verts pTags u v l_u l_v := by
  simp only [attachPairs, List.mem_flatMap]
  refine ⟨(A.graph.edges[e], e.val), ?_, ?_⟩
  · have hlt : e.val < A.graph.edges.zipIdx.length := by rw [List.length_zipIdx]; exact e.isLt
    have hget : A.graph.edges.zipIdx[e.val]'hlt = (A.graph.edges[e], e.val) := by
      simp [List.getElem_zipIdx]
    exact hget ▸ List.getElem_mem hlt
  · unfold attachEdgeFilter
    dsimp only
    have h1 : (!(pTags.any (· == e.val))) = true := by
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro x hx hxe; exact hnotP (hxe ▸ hx)
    have h2 : (!(verts.any (· == A.graph.edges[e].u)) ||
        (A.graph.edges[e].u == u) || (A.graph.edges[e].u == v)) = true :=
      bool_ok_of_endpoint huOk
    have h3 : (!(verts.any (· == A.graph.edges[e].v)) ||
        (A.graph.edges[e].v == u) || (A.graph.edges[e].v == v)) = true :=
      bool_ok_of_endpoint hvOk
    have h4 : A.zeroEdges.any (· == e.val) = false := by
      simp only [List.any_eq_false, beq_iff_eq]
      intro x hx hxe; exact hnz (hxe ▸ hx)
    have h5 : (decide (A.graph.edges[e].costAt u ≤ l_u) &&
        decide (A.graph.edges[e].costAt v ≤ l_v)) = true :=
      Bool.and_eq_true_iff.2 ⟨decide_eq_true hbu, decide_eq_true hbv⟩
    simp only [h1, h2, h3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h4, h5,
      List.mem_singleton]

/-- Every edge produced by `buildThreeCostPairs` is valid, carries a non-zero witness set disjoint
from `E₀` with bounded endpoint and internal activation costs, and yields a walk between
`verts[eHat.u]` and `verts[eHat.v]` avoiding `pTags` and `V(P) \ {verts[eHat.u], verts[eHat.v]}`. -/
theorem mem_buildThreeCostPairs_spec {A : AugInstance} (hA : A.Valid)
    {verts pTags : List ℕ} (hnod : verts.Nodup)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    {eHat : ThreeCostEdge} {origNonZero : List ℕ}
    (hmem : (eHat, origNonZero) ∈ buildThreeCostPairs A verts pTags) :
    eHat.u < eHat.v ∧ eHat.v < verts.length ∧
    let F_e := A.graph.edgeFinset origNonZero
    Disjoint F_e A.zeroSet ∧
    (∃ hu : eHat.u < verts.length, ∃ hv : eHat.v < verts.length,
      let u := verts[eHat.u]'hu
      let v := verts[eHat.v]'hv
      (∀ w : Fin A.graph.numVerts, w.val = u → A.graph.levelAt F_e w ≤ eHat.costU) ∧
      (∀ w : Fin A.graph.numVerts, w.val = v → A.graph.levelAt F_e w ≤ eHat.costV) ∧
      (∀ w : Fin A.graph.numVerts, w.val ∈ verts → w.val ≠ u → w.val ≠ v →
        A.graph.levelAt F_e w = 0) ∧
      A.graph.actCostOn F_e (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∉ verts) ≤
        eHat.midCost ∧
      ∃ q : (A.graph.toGraph ((A.zeroSet ∪ F_e : Finset _) : Set (Fin A.graph.edges.length))).Walk
          ⟨u, hv_lt _ (List.getElem_mem hu)⟩ ⟨v, hv_lt _ (List.getElem_mem hv)⟩,
        (∀ x ∈ q.support, x.val ∉ verts ∨ x.val = u ∨ x.val = v) ∧
        (∀ idx ∈ q.edges, idx.val ∉ pTags)) := by
  simp only [buildThreeCostPairs, List.mem_flatMap, List.mem_range] at hmem
  obtain ⟨a, ha_lt, b, hb_lt, l_u, _, l_v, _, hbuild⟩ := hmem
  unfold attachBuildEdge at hbuild
  dsimp only at hbuild
  have hcond : (decide (a < b) && decide (b < verts.length)) = true := by
    by_contra h
    have hf : (decide (a < b) && decide (b < verts.length)) = false := by
      cases h' : (decide (a < b) && decide (b < verts.length)) <;> simp_all
    simp [hf] at hbuild
  simp only [hcond, ↓reduceIte] at hbuild
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hab, _⟩ := hcond
  have hu_get : verts.getD a 0 = verts[a]'ha_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]; rfl
  have hv_get : verts.getD b 0 = verts[b]'hb_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt]; rfl
  set u := verts[a]'ha_lt
  set v := verts[b]'hb_lt
  set pairs := attachPairs A verts pTags u v l_u l_v
  set inst : ActivationInstance := ⟨A.graph.numVerts, pairs.map Prod.fst, u, v⟩
  rw [hu_get, hv_get] at hbuild
  cases hsol : solveActivationPath inst with
  | none => simp [pairs, inst, hsol] at hbuild
  | some L_sub =>
    simp only [pairs, inst, hsol, Option.elim_some, List.mem_singleton, Prod.mk.injEq] at hbuild
    rcases hbuild with ⟨rfl, rfl⟩
    dsimp only
    have huv : u ≠ v := fun h => by
      have := List.nodup_iff_injective_getElem.1 hnod (a₁ := ⟨a, ha_lt⟩) (a₂ := ⟨b, hb_lt⟩) h
      have : a = b := congrArg Fin.val this
      omega
    have hinst_valid : inst.Valid :=
      attachInstance_valid hA (hv_lt _ (List.getElem_mem ha_lt))
        (hv_lt _ (List.getElem_mem hb_lt)) huv
    obtain ⟨hreach_sub, -⟩ := (solveActivationPath_spec hinst_valid).1 L_sub hsol
    set F_sub := inst.edgeFinset L_sub
    set origAll :=
      (L_sub.filter fun i => decide (i < pairs.length)).map fun i =>
        (pairs.getD i (defaultActEdge, 0)).2
    set F_e := A.graph.edgeFinset
      (A.graph.normalizeEdges (origAll.filter fun idx => !(A.zeroEdges.any (· == idx))))
    have hF_e_mem : ∀ j : Fin A.graph.edges.length, j ∈ F_e ↔
        j.val ∉ A.zeroEdges ∧ ∃ k : Fin inst.edges.length, k ∈ F_sub ∧
          (pairs[k.val]'(by simpa [inst] using k.isLt)).2 = j.val := by
      intro j
      simp only [F_e, ActivationInstance.edgeFinset_normalizeEdges,
        ActivationInstance.mem_edgeFinset, List.mem_filter, Bool.not_eq_true', List.any_eq_false,
        beq_iff_eq, origAll, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨k, ⟨hkL, hk_lt⟩, hget_eq⟩, hnz⟩
        refine ⟨fun hz => hnz j.val hz rfl, ⟨k, by simpa [inst] using hk_lt⟩,
          by simp [F_sub, hkL], ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt] at hget_eq
        exact hget_eq
      · rintro ⟨hnz, k, hk_sub, hk_eq⟩
        have hk_lt : k.val < pairs.length := by simpa [inst] using k.isLt
        refine ⟨⟨k.val, ⟨(inst.mem_edgeFinset.1 hk_sub), hk_lt⟩, ?_⟩,
          fun x hx hxj => hnz (hxj ▸ hx)⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
        exact hk_eq
    have hdisj : Disjoint F_e A.zeroSet := by
      rw [Finset.disjoint_left]
      intro j hj h0
      exact ((hF_e_mem j).1 hj).1 (A.mem_zeroSet.1 h0)
    have hpair_at : ∀ (j : Fin A.graph.edges.length) (k : Fin inst.edges.length),
        (pairs[k.val]'(by simpa [inst] using k.isLt)).2 = j.val →
        ((pairs[k.val]'(by simpa [inst] using k.isLt)).1, j.val) ∈ pairs := by
      intro j k hk_eq
      have hk_lt : k.val < pairs.length := by simpa [inst] using k.isLt
      have hpair_eq : ((pairs[k.val]'hk_lt).1, j.val) = pairs[k.val]'hk_lt :=
        Prod.ext rfl hk_eq.symm
      rw [hpair_eq]
      exact List.getElem_mem hk_lt
    refine ⟨hab, hb_lt, hdisj, ha_lt, hb_lt, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hwu
      rw [A.graph.levelAt_le_iff]
      intro j hj
      obtain ⟨hnz, k, -, hk_eq⟩ := (hF_e_mem j).1 hj
      obtain ⟨_, _, _, _, _, _, hzero | hnon⟩ := mem_attachPairs_spec (hpair_at j k hk_eq)
      · exact (hnz hzero.1).elim
      · rw [hwu]; exact hnon.2.1
    · intro w hwv
      rw [A.graph.levelAt_le_iff]
      intro j hj
      obtain ⟨hnz, k, -, hk_eq⟩ := (hF_e_mem j).1 hj
      obtain ⟨_, _, _, _, _, _, hzero | hnon⟩ := mem_attachPairs_spec (hpair_at j k hk_eq)
      · exact (hnz hzero.1).elim
      · rw [hwv]; exact hnon.2.2.1
    · intro w hw_verts hwu hwv
      apply Nat.le_zero.1
      rw [A.graph.levelAt_le_iff]
      intro j hj
      obtain ⟨-, k, -, hk_eq⟩ := (hF_e_mem j).1 hj
      obtain ⟨_, _, huOk, hvOk, _, _, _⟩ := mem_attachPairs_spec (hpair_at j k hk_eq)
      have hne_u : w.val ≠ A.graph.edges[j].u := fun heq => by
        rcases huOk with h | h | h
        · exact h (heq ▸ hw_verts)
        · exact hwu (heq.trans h)
        · exact hwv (heq.trans h)
      have hne_v : w.val ≠ A.graph.edges[j].v := fun heq => by
        rcases hvOk with h | h | h
        · exact h (heq ▸ hw_verts)
        · exact hwu (heq.trans h)
        · exact hwv (heq.trans h)
      rw [ActivationEdge.costAt_of_ne _ hne_u hne_v]
    · rw [inst.actCostList_eq_actCost, A.graph.actCostOn_eq_sum, inst.actCost_eq_sum]
      calc ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts => w.val ∉ verts),
            A.graph.levelAt F_e w
          ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts => w.val ∉ verts),
              inst.levelAt F_sub w := by
            refine Finset.sum_le_sum fun w hw => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rw [A.graph.levelAt_le_iff]
            intro j hj
            obtain ⟨hnz, k, hk_sub, hk_eq⟩ := (hF_e_mem j).1 hj
            have hk_lt : k.val < pairs.length := by simpa [inst] using k.isLt
            obtain ⟨_, _, _, _, heu, hev, hzero | hnon⟩ :=
              mem_attachPairs_spec (hpair_at j k hk_eq)
            · exact (hnz hzero.1).elim
            · have hcost_eq : (A.graph.edges[j]).costAt w.val = (inst.edges[k]).costAt w.val := by
                have hinst_k : inst.edges[k] = (pairs[k.val]'hk_lt).1 := by
                  simp [inst, List.getElem_map]
                rw [hinst_k]
                have hwu : w.val ≠ u := fun h => hw (h ▸ List.getElem_mem ha_lt)
                have hwv : w.val ≠ v := fun h => hw (h ▸ List.getElem_mem hb_lt)
                set e0 : ActivationEdge := A.graph.edges[j]
                set e1 : ActivationEdge := (pairs[k.val]'hk_lt).1
                have heu' : e1.u = e0.u := heu
                have hev' : e1.v = e0.v := hev
                have hcU : e1.costU = if e0.u = u ∨ e0.u = v then 0 else e0.costU := hnon.2.2.2.1
                have hcV : e1.costV = if e0.v = u ∨ e0.v = v then 0 else e0.costV := hnon.2.2.2.2
                change e0.costAt w.val = e1.costAt w.val
                by_cases h1 : w.val = e0.u
                · rw [e0.costAt_of_eq_u h1, e1.costAt_of_eq_u (h1.trans heu'.symm), hcU]
                  have hne_uv : ¬ (e0.u = u ∨ e0.u = v) := by
                    rintro (h | h) <;> [exact hwu (h1.trans h); exact hwv (h1.trans h)]
                  simp only [hne_uv, ↓reduceIte]
                · by_cases h2 : w.val = e0.v
                  · rw [e0.costAt_of_ne_u_eq_v h1 h2,
                      e1.costAt_of_ne_u_eq_v (heu' ▸ h1) (h2.trans hev'.symm), hcV]
                    have hne_uv : ¬ (e0.v = u ∨ e0.v = v) := by
                      rintro (h | h) <;> [exact hwu (h2.trans h); exact hwv (h2.trans h)]
                    simp only [hne_uv, ↓reduceIte]
                  · rw [e0.costAt_of_ne h1 h2, e1.costAt_of_ne (heu' ▸ h1) (hev' ▸ h2)]
              rw [hcost_eq]
              exact inst.costAt_le_levelAt hk_sub w
        _ ≤ ∑ w : Fin A.graph.numVerts, inst.levelAt F_sub w :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · obtain ⟨wsub, -⟩ := hreach_sub.exists_isPath
      have hmap : ∀ {x y : Fin A.graph.numVerts}
          (p : (inst.toGraph (F_sub : Set (Fin inst.edges.length))).Walk x y),
          x ≠ y →
          ∃ q : (A.graph.toGraph ((A.zeroSet ∪ F_e : Finset _) :
              Set (Fin A.graph.edges.length))).Walk x y,
            (∀ z ∈ q.support, z.val ∉ verts ∨ z.val = u ∨ z.val = v) ∧
            (∀ idx ∈ q.edges, idx.val ∉ pTags) := by
        intro x y p
        induction p with
        | nil => intro hne; exact (hne rfl).elim
        | @cons x z y k hk rest ih =>
          intro _
          rw [inst.toGraph_isLink_iff] at hk
          obtain ⟨hk_sub, hk_ends⟩ := hk
          have hk_lt : k.val < pairs.length := by simpa [inst] using k.isLt
          have hinst_k : inst.edges[k] = (pairs[k.val]'hk_lt).1 := by simp [inst, List.getElem_map]
          obtain ⟨hlt, hnotP, huOk, hvOk, heu, hev, _⟩ :=
            mem_attachPairs_spec (List.getElem_mem hk_lt)
          simp only [List.get_eq_getElem] at hlt hnotP huOk hvOk heu hev
          let j : Fin A.graph.edges.length := ⟨(pairs[k.val]'hk_lt).2, hlt⟩
          have hj_mem : j ∈ A.zeroSet ∪ F_e := by
            by_cases hz : j.val ∈ A.zeroEdges
            · exact Finset.mem_union_left _ (A.mem_zeroSet.2 hz)
            · exact Finset.mem_union_right _ ((hF_e_mem j).2 ⟨hz, k, hk_sub, rfl⟩)
          have hj_link :
              (A.graph.toGraph ((A.zeroSet ∪ F_e : Finset _) :
                Set (Fin A.graph.edges.length))).IsLink j x z := by
            rw [A.graph.toGraph_isLink_iff]
            refine ⟨Finset.mem_coe.2 hj_mem, ?_⟩
            rw [hinst_k, heu, hev] at hk_ends
            exact hk_ends
          have hxOk : x.val ∉ verts ∨ x.val = u ∨ x.val = v := by
            rw [hinst_k, heu, hev] at hk_ends
            rcases hk_ends with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1 ▸ huOk
            · exact h1 ▸ hvOk
          have hzOk : z.val ∉ verts ∨ z.val = u ∨ z.val = v := by
            rw [hinst_k, heu, hev] at hk_ends
            rcases hk_ends with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2 ▸ hvOk
            · exact h2 ▸ huOk
          by_cases hzy : z = y
          · subst hzy
            refine ⟨Graph.Walk.cons j hj_link Graph.Walk.nil, ?_, ?_⟩
            · intro w hw
              simp only [Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact hxOk
              · exact hzOk
            · intro idx hidx
              simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_singleton] at hidx
              subst hidx; exact hnotP
          · obtain ⟨qrest, hq_sup, hq_ed⟩ := ih hzy
            refine ⟨Graph.Walk.cons j hj_link qrest, ?_, ?_⟩
            · intro w hw
              rw [Graph.Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact hxOk
              · exact hq_sup w hw'
            · intro idx hidx
              rw [Graph.Walk.edges_cons, List.mem_cons] at hidx
              rcases hidx with rfl | hidx'
              · exact hnotP
              · exact hq_ed idx hidx'
      exact hmap wsub (fun h => huv (congrArg Fin.val h))

/-! ### Forward direction: projecting an attachment path to a 3-cost edge -/

/-- Given a walk `q` in `A.graph.toGraph (A.zeroSet ∪ F)` from `verts[a]` to `verts[b]` (`a < b`)
whose vertices lie in `(V \ V(P)) ∪ {verts[a], verts[b]}` and whose edges avoid `pTags`,
there exists a corresponding edge `i : Fin hatPairs.length` with endpoints `(a, b)`, endpoint
costs `(ℓ_F(u), ℓ_F(v))`, and middle cost at most `∑ w ∈ internalVerts(q), ℓ_F(w)`. -/
theorem exists_threeCostEdge_of_attachWalk {A : AugInstance} (hA : A.Valid)
    {verts pTags : List ℕ} (hnod : verts.Nodup)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    {F : Finset (Fin A.graph.edges.length)}
    {a b : ℕ} (hab : a < b) (hb_lt : b < verts.length)
    (q : (A.graph.toGraph ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length))).Walk
      ⟨verts[a]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩
      ⟨verts[b]'hb_lt, hv_lt _ (List.getElem_mem hb_lt)⟩)
    (hq_sup : ∀ z ∈ q.support, z.val ∉ verts ∨ z.val = verts[a]'(by omega) ∨ z.val = verts[b]'hb_lt)
    (hq_notP : ∀ e ∈ q.edges, e.val ∉ pTags) :
    let hatPairs := buildThreeCostPairs A verts pTags
    ∃ i : Fin hatPairs.length,
      (hatPairs[i].1).u = a ∧
      (hatPairs[i].1).v = b ∧
      (hatPairs[i].1).costU =
        A.graph.levelAt F ⟨verts[a]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ ∧
      (hatPairs[i].1).costV =
        A.graph.levelAt F ⟨verts[b]'hb_lt, hv_lt _ (List.getElem_mem hb_lt)⟩ ∧
      (hatPairs[i].1).midCost ≤
        ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts => w ∈ q.support ∧ w.val ∉ verts),
          A.graph.levelAt F w := by
  intro hatPairs
  have ha_lt : a < verts.length := by omega
  let u := verts[a]'ha_lt
  let v := verts[b]'hb_lt
  let uFin : Fin A.graph.numVerts := ⟨u, hv_lt _ (List.getElem_mem ha_lt)⟩
  let vFin : Fin A.graph.numVerts := ⟨v, hv_lt _ (List.getElem_mem hb_lt)⟩
  let l_u := A.graph.levelAt F uFin
  let l_v := A.graph.levelAt F vFin
  let pairs := attachPairs A verts pTags u v l_u l_v
  let inst : ActivationInstance := ⟨A.graph.numVerts, pairs.map Prod.fst, u, v⟩
  have huv : u ≠ v := fun h => by
    have := List.nodup_iff_injective_getElem.1 hnod (a₁ := ⟨a, ha_lt⟩) (a₂ := ⟨b, hb_lt⟩) h
    have : a = b := congrArg Fin.val this
    omega
  have hinst_valid : inst.Valid :=
    attachInstance_valid hA uFin.isLt vFin.isLt huv
  have hlift_edge : ∀ (e : Fin A.graph.edges.length) (x y : Fin A.graph.numVerts),
      e ∈ q.edges →
      (A.graph.toGraph ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length))).IsLink e x y →
      x ∈ q.support → y ∈ q.support →
      ∃ k : Fin inst.edges.length,
        (inst.toGraph Set.univ).IsLink k x y ∧
        (∀ w : Fin A.graph.numVerts,
          (inst.edges[k]).costAt w.val ≤
            if w ∈ q.support ∧ w.val ∉ verts then A.graph.levelAt F w else 0) := by
    intro e x y he_q hlink hx_q hy_q
    rw [A.graph.toGraph_isLink_iff] at hlink
    obtain ⟨he_mem, he_ends⟩ := hlink
    have hnotP := hq_notP e he_q
    have hxOk := hq_sup x hx_q
    have hyOk := hq_sup y hy_q
    have huOk : A.graph.edges[e].u ∉ verts ∨ A.graph.edges[e].u = u ∨ A.graph.edges[e].u = v := by
      rcases he_ends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ hxOk
      · exact h2 ▸ hyOk
    have hvOk : A.graph.edges[e].v ∉ verts ∨ A.graph.edges[e].v = u ∨ A.graph.edges[e].v = v := by
      rcases he_ends with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ hyOk
      · exact h1 ▸ hxOk
    by_cases hzero : e.val ∈ A.zeroEdges
    · have hpmem := mem_attachPairs_of_zero (A := A) (u := u) (v := v) (l_u := l_u) (l_v := l_v)
        hnotP huOk hvOk hzero
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpmem
      let k : Fin inst.edges.length := ⟨idx, by simpa [inst] using hidx⟩
      have hk_eq : inst.edges[k] = ⟨A.graph.edges[e].u, A.graph.edges[e].v, 0, 0⟩ := by
        change (pairs.map Prod.fst)[idx]'(by simpa [pairs] using hidx) = _
        rw [List.getElem_map]
        exact congrArg Prod.fst hget
      refine ⟨k, ?_, ?_⟩
      · rw [inst.toGraph_isLink_iff]
        refine ⟨Set.mem_univ _, ?_⟩
        simpa [hk_eq] using he_ends
      · intro w
        rw [hk_eq]
        have : (⟨A.graph.edges[e].u, A.graph.edges[e].v, 0, 0⟩ : ActivationEdge).costAt w.val =
            0 := by
          set e' : ActivationEdge := ⟨A.graph.edges[e].u, A.graph.edges[e].v, 0, 0⟩
          by_cases h1 : w.val = e'.u
          · exact e'.costAt_of_eq_u h1
          · by_cases h2 : w.val = e'.v
            · exact e'.costAt_of_ne_u_eq_v h1 h2
            · exact e'.costAt_of_ne h1 h2
        rw [this]; exact Nat.zero_le _
    · have heF : e ∈ F := by
        rcases Finset.mem_union.1 (Finset.mem_coe.1 he_mem) with h0 | hF'
        · exact (hzero (A.mem_zeroSet.1 h0)).elim
        · exact hF'
      have hbu : A.graph.edges[e].costAt u ≤ l_u := A.graph.costAt_le_levelAt heF uFin
      have hbv : A.graph.edges[e].costAt v ≤ l_v := A.graph.costAt_le_levelAt heF vFin
      have hpmem := mem_attachPairs_of_nonZero (A := A) (u := u) (v := v) (l_u := l_u) (l_v := l_v)
        hnotP huOk hvOk hzero hbu hbv
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpmem
      let k : Fin inst.edges.length := ⟨idx, by simpa [inst] using hidx⟩
      have hk_eq : inst.edges[k] =
          ⟨A.graph.edges[e].u, A.graph.edges[e].v,
            if A.graph.edges[e].u == u || A.graph.edges[e].u == v then 0
              else A.graph.edges[e].costU,
            if A.graph.edges[e].v == u || A.graph.edges[e].v == v then 0
              else A.graph.edges[e].costV⟩ := by
        change (pairs.map Prod.fst)[idx]'(by simpa [pairs] using hidx) = _
        rw [List.getElem_map]
        exact congrArg Prod.fst hget
      refine ⟨k, ?_, ?_⟩
      · rw [inst.toGraph_isLink_iff]
        refine ⟨Set.mem_univ _, ?_⟩
        simpa [hk_eq] using he_ends
      · intro w
        rw [hk_eq]
        set e0 : ActivationEdge := A.graph.edges[e]
        set e1 : ActivationEdge :=
          ⟨e0.u, e0.v,
            if e0.u == u || e0.u == v then 0 else e0.costU,
            if e0.v == u || e0.v == v then 0 else e0.costV⟩
        by_cases hwu : w.val = e0.u
        · have hw_q : w ∈ q.support := by
            rcases he_ends with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (Fin.ext (hwu.trans h1.symm) ▸ hx_q)
            · exact (Fin.ext (hwu.trans h2.symm) ▸ hy_q)
          rw [e1.costAt_of_eq_u hwu]
          by_cases hwV : w.val ∈ verts
          · rcases hq_sup w hw_q with h | h | h
            · exact (h hwV).elim
            · have heu_eq : e0.u = u := hwu.symm.trans h
              simp only [e1, heu_eq, beq_self_eq_true, Bool.true_or, ↓reduceIte, Nat.zero_le]
            · have heu_eq : e0.u = v := hwu.symm.trans h
              simp only [e1, heu_eq, beq_self_eq_true, Bool.or_true, ↓reduceIte, Nat.zero_le]
          · simp only [hw_q, hwV, not_false_eq_true, and_self, ↓reduceIte]
            have hle : e0.costAt w.val ≤ A.graph.levelAt F w := A.graph.costAt_le_levelAt heF w
            rw [e0.costAt_of_eq_u hwu] at hle
            dsimp only [e1]
            split_ifs
            · exact Nat.zero_le _
            · exact hle
        · by_cases hwv : w.val = e0.v
          · have hw_q : w ∈ q.support := by
              rcases he_ends with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact (Fin.ext (hwv.trans h2.symm) ▸ hy_q)
              · exact (Fin.ext (hwv.trans h1.symm) ▸ hx_q)
            rw [e1.costAt_of_ne_u_eq_v hwu hwv]
            by_cases hwV : w.val ∈ verts
            · rcases hq_sup w hw_q with h | h | h
              · exact (h hwV).elim
              · have hev_eq : e0.v = u := hwv.symm.trans h
                simp only [e1, hev_eq, beq_self_eq_true, Bool.true_or, ↓reduceIte, Nat.zero_le]
              · have hev_eq : e0.v = v := hwv.symm.trans h
                simp only [e1, hev_eq, beq_self_eq_true, Bool.or_true, ↓reduceIte, Nat.zero_le]
            · simp only [hw_q, hwV, not_false_eq_true, and_self, ↓reduceIte]
              have hle : e0.costAt w.val ≤ A.graph.levelAt F w := A.graph.costAt_le_levelAt heF w
              rw [e0.costAt_of_ne_u_eq_v hwu hwv] at hle
              dsimp only [e1]
              split_ifs
              · exact Nat.zero_le _
              · exact hle
          · rw [e1.costAt_of_ne hwu hwv]
            exact Nat.zero_le _
  have hlift_walk : ∀ {x y : Fin A.graph.numVerts}
      (p : (A.graph.toGraph
        ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length))).Walk x y),
      (∀ e ∈ p.edges, e ∈ q.edges) →
      (∀ z ∈ p.support, z ∈ q.support) →
      ∃ F_p : Finset (Fin inst.edges.length),
        (inst.toGraph (F_p : Set (Fin inst.edges.length))).Reachable x y ∧
        ∀ k ∈ F_p, ∀ w : Fin A.graph.numVerts,
          (inst.edges[k]).costAt w.val ≤
            if w ∈ q.support ∧ w.val ∉ verts then A.graph.levelAt F w else 0 := by
    intro x y p
    induction p with
    | nil =>
      intro _ _
      exact ⟨∅, Graph.Reachable.refl (by simp), fun _ hk => by simp at hk⟩
    | @cons x z y e he rest ih =>
      intro hed hsup
      obtain ⟨F_r, hreach_r, hcost_r⟩ := ih
        (fun e' h => hed e' (by simp [h]))
        (fun z' h => hsup z' (by simp [h]))
      obtain ⟨k, hk_link, hk_cost⟩ := hlift_edge e x z (hed e (by simp)) he
        (hsup x (by simp)) (hsup z (by simp [rest.start_mem_support]))
      refine ⟨insert k F_r, ?_, ?_⟩
      · have h1 : (inst.toGraph ((insert k F_r : Finset _) : Set _)).IsLink k x z := by
          rw [inst.toGraph_isLink_iff]
          rw [inst.toGraph_isLink_iff] at hk_link
          exact ⟨Finset.mem_coe.2 (Finset.mem_insert_self _ _), hk_link.2⟩
        have h2 : (inst.toGraph ((insert k F_r : Finset _) : Set _)).Reachable z y := by
          obtain ⟨wr, -⟩ := hreach_r.exists_isPath
          exact (wr.mapLe (inst.toGraph_mono
            (Finset.coe_subset.2 (Finset.subset_insert k F_r)))).reachable (by simp)
        exact h1.reachable.trans h2
      · intro k' hk' w
        rcases Finset.mem_insert.1 hk' with rfl | hk_r
        · exact hk_cost w
        · exact hcost_r k' hk_r w
  obtain ⟨F_q, hreach_q, hcost_q⟩ := hlift_walk q (fun _ h => h) (fun _ h => h)
  have hreach_univ : (inst.toGraph Set.univ).Reachable (inst.srcFin hinst_valid)
      (inst.dstFin hinst_valid) := by
    obtain ⟨wq, -⟩ := hreach_q.exists_isPath
    exact (wq.mapLe (inst.toGraph_mono (Set.subset_univ _))).reachable (by simp)
  cases hsol : solveActivationPath inst with
  | none =>
    exact ((solveActivationPath_spec hinst_valid).2 hsol hreach_univ).elim
  | some L_sub =>
    obtain ⟨-, hopt⟩ := (solveActivationPath_spec hinst_valid).1 L_sub hsol
    have hmid_le : inst.actCostList L_sub ≤
        ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts => w ∈ q.support ∧ w.val ∉ verts),
          A.graph.levelAt F w := by
      rw [inst.actCostList_eq_actCost]
      calc inst.actCost (inst.edgeFinset L_sub)
          ≤ inst.actCost F_q := hopt F_q hreach_q
        _ = ∑ w : Fin A.graph.numVerts, inst.levelAt F_q w := inst.actCost_eq_sum F_q
        _ ≤ ∑ w : Fin A.graph.numVerts,
              if w ∈ q.support ∧ w.val ∉ verts then A.graph.levelAt F w else 0 := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [inst.levelAt_le_iff]
            intro k hk; exact hcost_q k hk w
        _ = ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts =>
              w ∈ q.support ∧ w.val ∉ verts), A.graph.levelAt F w := by
            rw [Finset.sum_filter]
    let origAll :=
      (L_sub.filter fun i => decide (i < pairs.length)).map fun i =>
        (pairs.getD i (defaultActEdge, 0)).2
    let origNonZero :=
      A.graph.normalizeEdges (origAll.filter fun idx => !(A.zeroEdges.any (· == idx)))
    have hpair_mem : (⟨a, b, l_u, inst.actCostList L_sub, l_v⟩, origNonZero) ∈ hatPairs := by
      simp only [hatPairs, buildThreeCostPairs, List.mem_flatMap, List.mem_range]
      refine ⟨a, ha_lt, b, hb_lt, l_u, ?_, l_v, ?_, ?_⟩
      · have hu_get : verts.getD a 0 = u := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]; rfl
        rw [hu_get]
        exact mem_levelsAt_of_levelAt A.graph F uFin
      · have hv_get : verts.getD b 0 = v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt]; rfl
        rw [hv_get]
        exact mem_levelsAt_of_levelAt A.graph F vFin
      · unfold attachBuildEdge
        have hu_get : verts.getD a 0 = u := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]; rfl
        have hv_get : verts.getD b 0 = v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt]; rfl
        simp only [hab, hb_lt, decide_true, Bool.and_self, ↓reduceIte, hu_get, hv_get]
        change ((⟨a, b, l_u, inst.actCostList L_sub, l_v⟩ : ThreeCostEdge), origNonZero) ∈
          (solveActivationPath inst).elim [] fun L_sub =>
            let midC := inst.actCostList L_sub
            let origAll :=
              (L_sub.filter fun i => decide (i < pairs.length)).map fun i =>
                (pairs.getD i (defaultActEdge, 0)).2
            let origNonZero :=
              A.graph.normalizeEdges (origAll.filter fun idx => !(A.zeroEdges.any (· == idx)))
            [(⟨a, b, l_u, midC, l_v⟩, origNonZero)]
        rw [hsol]
        simp [origAll, origNonZero]
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hpair_mem
    refine ⟨⟨idx, hidx⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hget]
    · simp [hget]
    · simp [hget, l_u, uFin, u]
    · simp [hget, l_v, vFin, v]
    · simpa [hget] using hmid_le

/-! ### Attachment-chain segment list utilities -/

/-- Extract the list of attachment segments from an `AttachmentChain`. -/
def chainSegs {α β : Type*} {G : Graph α β} {S : Set α} :
    {x y : α} → AttachmentChain G S x y → List (Σ a b : α, AttachmentSeg G S a b)
  | _, _, .nil _ => []
  | _, _, .cons seg rest => ⟨_, _, seg⟩ :: chainSegs rest

private theorem mem_support_eq_start_or_mem_tail {α β : Type*} {G : Graph α β}
    {a b : α} (w : G.Walk a b) {z : α} (hz : z ∈ w.support) :
    z = a ∨ z ∈ w.support.tail := by
  cases w with
  | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact Or.inl hz
  | cons _ _ _ =>
    simp only [Graph.Walk.support_cons, List.mem_cons, List.tail_cons] at hz ⊢
    exact hz

/-- Every vertex in any segment of `ch` lies in `ch.toWalk.support`. -/
theorem chainSegs_support_subset {α β : Type*} {G : Graph α β} {S : Set α}
    {x y : α} (ch : AttachmentChain G S x y) :
    ∀ s ∈ chainSegs ch, ∀ w ∈ s.2.2.walk.support, w ∈ ch.toWalk.support := by
  induction ch with
  | nil _ => intro _ h; simp [chainSegs] at h
  | cons seg rest ih =>
    intro s hs w hw
    simp only [chainSegs, List.mem_cons] at hs
    simp only [AttachmentChain.toWalk_cons, Graph.Walk.support_append, List.mem_append]
    rcases hs with rfl | hrest
    · exact Or.inl hw
    · rcases mem_support_eq_start_or_mem_tail rest.toWalk (ih s hrest w hw) with rfl | htl
      · exact Or.inl seg.walk.end_mem_support
      · exact Or.inr htl

/-- Internal vertices (`∉ S`) of distinct segments in a simple-path `AttachmentChain` are
disjoint. -/
theorem chainSegs_internal_disjoint {α β : Type*} {G : Graph α β} {S : Set α}
    {x y : α} (ch : AttachmentChain G S x y) (hp : ch.toWalk.IsPath) :
    (chainSegs ch).Pairwise fun s₁ s₂ =>
      ∀ w ∈ s₁.2.2.walk.support, w ∈ s₂.2.2.walk.support → w ∈ S := by
  induction ch with
  | nil _ => simp [chainSegs]
  | @cons a b y seg rest ih =>
    simp only [AttachmentChain.toWalk_cons] at hp
    have hnod := (Graph.Walk.isPath_def _).1 hp
    rw [Graph.Walk.support_append, List.nodup_append] at hnod
    have hrest_path : rest.toWalk.IsPath := by
      rw [Graph.Walk.isPath_def]
      cases h : rest.toWalk with
      | nil => simp
      | cons _ _ p' =>
        rw [h, Graph.Walk.support_cons, List.tail_cons] at hnod
        rw [Graph.Walk.support_cons, List.nodup_cons]
        exact ⟨fun hmem => hnod.2.2 b seg.walk.end_mem_support b hmem rfl, hnod.2.1⟩
    simp only [chainSegs, List.pairwise_cons]
    refine ⟨?_, ih hrest_path⟩
    intro s hs w hw1 hw2
    rcases mem_support_eq_start_or_mem_tail rest.toWalk (chainSegs_support_subset rest s hs w hw2)
      with rfl | htl
    · exact seg.end_mem
    · exact (hnod.2.2 w hw1 w htl rfl).elim

/-- If `ch` goes from `idx x < z` to `z < idx y` and avoids every `w ∈ S` with `idx w = z`,
some segment of `ch` strictly crosses `z`. -/
theorem chainSegs_exists_crossing {α β : Type*} {G : Graph α β} {S : Set α}
    (idx : α → ℕ) {x y : α} (ch : AttachmentChain G S x y) (z : ℕ)
    (hx : idx x < z) (hy : z < idx y)
    (havoid : ∀ w ∈ ch.toWalk.support, w ∈ S → idx w ≠ z) :
    ∃ s ∈ chainSegs ch, idx s.1 < z ∧ z < idx s.2.1 := by
  induction ch with
  | nil _ => omega
  | @cons a b y seg rest ih =>
    have hb_ne : idx b ≠ z := havoid b (by
      simp only [AttachmentChain.toWalk_cons, Graph.Walk.support_append, List.mem_append]
      exact Or.inl seg.walk.end_mem_support) seg.end_mem
    by_cases hbz : z < idx b
    · exact ⟨⟨a, b, seg⟩, List.mem_cons_self, hx, hbz⟩
    · have hblt : idx b < z := by omega
      have havoid_rest : ∀ w ∈ rest.toWalk.support, w ∈ S → idx w ≠ z := by
        intro w hw hwS
        apply havoid w _ hwS
        simp only [AttachmentChain.toWalk_cons, Graph.Walk.support_append, List.mem_append]
        rcases mem_support_eq_start_or_mem_tail rest.toWalk hw with rfl | htl
        · exact Or.inl seg.walk.end_mem_support
        · exact Or.inr htl
      obtain ⟨s, hs, hs1, hs2⟩ := ih hblt hy havoid_rest
      exact ⟨s, List.mem_cons_of_mem _ hs, hs1, hs2⟩

/-! ### Polynomial-time certificates for attachment-path preprocessing -/

private theorem poly_not {α : Type*} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool := by
  have heq : (fun x => !f x) = (fun x => if f x then false else true) :=
    funext fun x => by cases f x <;> rfl
  rw [heq]
  exact ite' hf (const false) (const true)

private abbrev encVP : (AugInstance × (List ℕ × List ℕ)) ↪ List Bool :=
  encPair encAugInstance (encPair encEdgeList encEdgeList)

private abbrev encEP : (ActivationEdge × ℕ) ↪ List Bool :=
  encPair encActivationEdge encUnary

private abbrev encThreePair : (ThreeCostEdge × List ℕ) ↪ List Bool :=
  encPair encThreeCostEdge encEdgeList

private theorem computableInPolyTime_attachEdgeFilter :
    ComputableInPolyTime
      (fun q : ((AugInstance × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ActivationEdge × ℕ) =>
        attachEdgeFilter q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair (encPair encVP (encPair (encPair encUnary encUnary) (encPair encNat encNat))) encEP)
      (encList encEP) := by
  unfold attachEdgeFilter
  dsimp only
  let encU := encPair encUnary encUnary
  let encL := encPair encNat encNat
  let encPar := encPair encVP (encPair encU encL)
  let encQ := encPair encPar encEP
  have hpar : ComputableInPolyTime (fun q => q.1) encQ encPar := fst encPar encEP
  have hep : ComputableInPolyTime (fun q => q.2) encQ encEP := snd encPar encEP
  have hvp : ComputableInPolyTime (fun q => q.1.1) encQ encVP := (fst encVP _).comp hpar
  have hA : ComputableInPolyTime (fun q => q.1.1.1) encQ encAugInstance :=
    (fst encAugInstance _).comp hvp
  have hverts : ComputableInPolyTime (fun q => q.1.1.2.1) encQ encEdgeList :=
    (fst encEdgeList encEdgeList).comp ((snd encAugInstance _).comp hvp)
  have hpTags : ComputableInPolyTime (fun q => q.1.1.2.2) encQ encEdgeList :=
    (snd encEdgeList encEdgeList).comp ((snd encAugInstance _).comp hvp)
  have hu : ComputableInPolyTime (fun q => q.1.2.1.1) encQ encUnary :=
    (fst encUnary encUnary).comp ((fst encU encL).comp ((snd encVP _).comp hpar))
  have hv : ComputableInPolyTime (fun q => q.1.2.1.2) encQ encUnary :=
    (snd encUnary encUnary).comp ((fst encU encL).comp ((snd encVP _).comp hpar))
  have hlu : ComputableInPolyTime (fun q => q.1.2.2.1) encQ encNat :=
    (fst encNat encNat).comp ((snd encU encL).comp ((snd encVP _).comp hpar))
  have hlv : ComputableInPolyTime (fun q => q.1.2.2.2) encQ encNat :=
    (snd encNat encNat).comp ((snd encU encL).comp ((snd encVP _).comp hpar))
  have he : ComputableInPolyTime (fun q => q.2.1) encQ encActivationEdge :=
    (fst encActivationEdge encUnary).comp hep
  have hidx : ComputableInPolyTime (fun q => q.2.2) encQ encUnary :=
    (snd encActivationEdge encUnary).comp hep
  have heu := encActivationEdge_u_polyTime he
  have hev := encActivationEdge_v_polyTime he
  have hcu_orig := encActivationEdge_costU_polyTime he
  have hcv_orig := encActivationEdge_costV_polyTime he
  have hnotP : ComputableInPolyTime (fun q => !(q.1.1.2.2.any (· == q.2.2))) encQ encBool :=
    poly_not (ComputableInPolyTime.anyWithInput (encA := encUnary) hpTags
      (unary_beq (snd encQ encUnary) (hidx.comp (fst encQ encUnary))))
  have huMem : ComputableInPolyTime (fun q => q.1.1.2.1.any (· == q.2.1.u)) encQ encBool :=
    ComputableInPolyTime.anyWithInput (encA := encUnary) hverts
      (unary_beq (snd encQ encUnary) (heu.comp (fst encQ encUnary)))
  have hvMem : ComputableInPolyTime (fun q => q.1.1.2.1.any (· == q.2.1.v)) encQ encBool :=
    ComputableInPolyTime.anyWithInput (encA := encUnary) hverts
      (unary_beq (snd encQ encUnary) (hev.comp (fst encQ encUnary)))
  have huOk := bool_or' (bool_or' (poly_not huMem) (unary_beq heu hu)) (unary_beq heu hv)
  have hvOk := bool_or' (bool_or' (poly_not hvMem) (unary_beq hev hu)) (unary_beq hev hv)
  have hbad := poly_not (bool_and' (bool_and' hnotP huOk) hvOk)
  have hzero : ComputableInPolyTime (fun q => q.1.1.1.zeroEdges.any (· == q.2.2)) encQ encBool :=
    ComputableInPolyTime.anyWithInput (encA := encUnary) (encAugInstance_zeroEdges_polyTime hA)
      (unary_beq (snd encQ encUnary) (hidx.comp (fst encQ encUnary)))
  have hbud := bool_and'
    (binary_le' (computableInPolyTime_activationEdge_costAt.comp (he.prod hu)) hlu)
    (binary_le' (computableInPolyTime_activationEdge_costAt.comp (he.prod hv)) hlv)
  have hzeroPair := cons' ((encActivationEdge_mk_polyTime heu hev (const 0) (const 0)).prod hidx)
    (const [])
  have hcu := ite' (bool_or' (unary_beq heu hu) (unary_beq heu hv)) (const 0) hcu_orig
  have hcv := ite' (bool_or' (unary_beq hev hu) (unary_beq hev hv)) (const 0) hcv_orig
  have hnonZeroPair := cons' ((encActivationEdge_mk_polyTime heu hev hcu hcv).prod hidx) (const [])
  exact ite' hbad (const []) (ite' hzero hzeroPair (ite' hbud hnonZeroPair (const [])))

private theorem computableInPolyTime_attachPairs :
    ComputableInPolyTime
      (fun p : (AugInstance × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        attachPairs p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encVP (encPair (encPair encUnary encUnary) (encPair encNat encNat)))
      (encList encEP) := by
  unfold attachPairs
  let encPar := encPair encVP (encPair (encPair encUnary encUnary) (encPair encNat encNat))
  have hez : ComputableInPolyTime (fun p => p.1.1.graph.edges.zipIdx) encPar (encList encEP) :=
    (ComputableInPolyTime.zipIdx encActivationEdge).comp
      (encActivationInstance_edges_polyTime
        (encAugInstance_graph_polyTime ((fst encAugInstance _).comp (fst encVP _))))
  exact flatMapWith computableInPolyTime_attachEdgeFilter id' hez

private theorem computableInPolyTime_attachBuildEdge :
    ComputableInPolyTime
      (fun p : (AugInstance × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        attachBuildEdge p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encVP (encPair (encPair encUnary encUnary) (encPair encNat encNat)))
      (encList encThreePair) := by
  unfold attachBuildEdge
  dsimp only
  let encU := encPair encUnary encUnary
  let encL := encPair encNat encNat
  let encPar := encPair encVP (encPair encU encL)
  have hvp : ComputableInPolyTime (fun p => p.1) encPar encVP := fst encVP _
  have hA : ComputableInPolyTime (fun p => p.1.1) encPar encAugInstance :=
    (fst encAugInstance _).comp hvp
  have hverts : ComputableInPolyTime (fun p => p.1.2.1) encPar encEdgeList :=
    (fst encEdgeList encEdgeList).comp ((snd encAugInstance _).comp hvp)
  have ha : ComputableInPolyTime (fun p => p.2.1.1) encPar encUnary :=
    (fst encUnary encUnary).comp ((fst encU encL).comp (snd encVP _))
  have hb : ComputableInPolyTime (fun p => p.2.1.2) encPar encUnary :=
    (snd encUnary encUnary).comp ((fst encU encL).comp (snd encVP _))
  have hlu : ComputableInPolyTime (fun p => p.2.2.1) encPar encNat :=
    (fst encNat encNat).comp ((snd encU encL).comp (snd encVP _))
  have hlv : ComputableInPolyTime (fun p => p.2.2.2) encPar encNat :=
    (snd encNat encNat).comp ((snd encU encL).comp (snd encVP _))
  have hcond := bool_and' (unary_lt' ha hb)
    (unary_lt' hb ((ComputableInPolyTime.length encUnary).comp hverts))
  have hu := listGetDWithInput hverts ha 0
  have hv := listGetDWithInput hverts hb 0
  have hpairs : ComputableInPolyTime
      (fun p => attachPairs p.1.1 p.1.2.1 p.1.2.2 (p.1.2.1.getD p.2.1.1 0)
        (p.1.2.1.getD p.2.1.2 0) p.2.2.1 p.2.2.2) encPar (encList encEP) :=
    computableInPolyTime_attachPairs.comp (hvp.prod ((hu.prod hv).prod (hlu.prod hlv)))
  have hinst : ComputableInPolyTime
      (fun p => (⟨p.1.1.graph.numVerts,
        (attachPairs p.1.1 p.1.2.1 p.1.2.2 (p.1.2.1.getD p.2.1.1 0)
          (p.1.2.1.getD p.2.1.2 0) p.2.2.1 p.2.2.2).map Prod.fst,
        p.1.2.1.getD p.2.1.1 0, p.1.2.1.getD p.2.1.2 0⟩ : ActivationInstance))
      encPar encActivationInstance :=
    encActivationInstance_mk_polyTime
      (encActivationInstance_numVerts_polyTime (encAugInstance_graph_polyTime hA))
      ((ComputableInPolyTime.map (fst encActivationEdge encUnary)).comp hpairs)
      hu hv
  have hsol := computableInPolyTime_solveActivationPath.comp hinst
  have hbody : ComputableInPolyTime
      (fun q : ((AugInstance × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ =>
        let p := q.1
        let L_sub := q.2
        let u := p.1.2.1.getD p.2.1.1 0
        let v := p.1.2.1.getD p.2.1.2 0
        let pairs := attachPairs p.1.1 p.1.2.1 p.1.2.2 u v p.2.2.1 p.2.2.2
        let inst : ActivationInstance := ⟨p.1.1.graph.numVerts, pairs.map Prod.fst, u, v⟩
        let midC := inst.actCostList L_sub
        let origAll :=
          (L_sub.filter fun i => decide (i < pairs.length)).map fun i =>
            (pairs.getD i (defaultActEdge, 0)).2
        let origNonZero :=
          p.1.1.graph.normalizeEdges (origAll.filter fun idx => !(p.1.1.zeroEdges.any (· == idx)))
        [(⟨p.2.1.1, p.2.1.2, p.2.2.1, midC, p.2.2.2⟩, origNonZero)])
      (encPair encPar encEdgeList) (encList encThreePair) := by
    let encQ := encPair encPar encEdgeList
    have hq1 : ComputableInPolyTime (fun q => q.1) encQ encPar := fst encPar encEdgeList
    have hL : ComputableInPolyTime (fun q => q.2) encQ encEdgeList := snd encPar encEdgeList
    have hpairsQ := hpairs.comp hq1
    have hinstQ := hinst.comp hq1
    have hmidC := computableInPolyTime_actCostList.comp (hinstQ.prod hL)
    have hfilt1 : ComputableInPolyTime
        (fun q => q.2.filter fun i => decide (i <
          (attachPairs q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.1.2.1.getD q.1.2.1.1 0)
            (q.1.1.2.1.getD q.1.2.1.2 0) q.1.2.2.1 q.1.2.2.2).length))
        encQ encEdgeList :=
      filterWith
        (unary_lt' (snd (encList encEP) encUnary)
          ((ComputableInPolyTime.length encEP).comp (fst (encList encEP) encUnary)))
        hpairsQ hL
    have horigAll : ComputableInPolyTime
        (fun q => (q.2.filter fun i => decide (i <
          (attachPairs q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.1.2.1.getD q.1.2.1.1 0)
            (q.1.1.2.1.getD q.1.2.1.2 0) q.1.2.2.1 q.1.2.2.2).length)).map fun i =>
          ((attachPairs q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.1.2.1.getD q.1.2.1.1 0)
            (q.1.1.2.1.getD q.1.2.1.2 0) q.1.2.2.1 q.1.2.2.2).getD i (defaultActEdge, 0)).2)
        encQ encEdgeList :=
      mapWith
        ((snd encActivationEdge encUnary).comp
          (listGetDWithInput (fst (encList encEP) encUnary) (snd (encList encEP) encUnary)
            (defaultActEdge, 0)))
        hpairsQ hfilt1
    have hfilt2 : ComputableInPolyTime
        (fun q => ((q.2.filter fun i => decide (i <
          (attachPairs q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.1.2.1.getD q.1.2.1.1 0)
            (q.1.1.2.1.getD q.1.2.1.2 0) q.1.2.2.1 q.1.2.2.2).length)).map fun i =>
          ((attachPairs q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.1.2.1.getD q.1.2.1.1 0)
            (q.1.1.2.1.getD q.1.2.1.2 0) q.1.2.2.1 q.1.2.2.2).getD i (defaultActEdge, 0)).2).filter
            fun idx => !(q.1.1.1.zeroEdges.any (· == idx)))
        encQ encEdgeList := by
      have hpred : ComputableInPolyTime
          (fun p : (List ℕ × ℕ) × ℕ => p.2 == p.1.2)
          (encPair (encPair encEdgeList encUnary) encUnary) encBool :=
        unary_beq (snd (encPair encEdgeList encUnary) encUnary)
          ((snd encEdgeList encUnary).comp (fst (encPair encEdgeList encUnary) encUnary))
      exact filterWith
        (poly_not (ComputableInPolyTime.anyWithInput
          (test := fun (r : List ℕ × ℕ) (x : ℕ) => x == r.2) (encA := encUnary)
          (fst encEdgeList encUnary) hpred))
        (encAugInstance_zeroEdges_polyTime (hA.comp hq1)) horigAll
    have horigNZ := computableInPolyTime_normalizeEdges.comp
      ((encAugInstance_graph_polyTime (hA.comp hq1)).prod hfilt2)
    have hedge := encThreeCostEdge_mk_polyTime (ha.comp hq1) (hb.comp hq1) (hlu.comp hq1)
      hmidC (hlv.comp hq1)
    exact cons' (hedge.prod horigNZ) (const [])
  exact ite' hcond (optionElimWithInput hsol (const []) hbody) (const [])

/-- Polynomial-time certificate for `buildThreeCostPairs`. -/
theorem computableInPolyTime_buildThreeCostPairs :
    ComputableInPolyTime
      (fun vp : AugInstance × (List ℕ × List ℕ) => buildThreeCostPairs vp.1 vp.2.1 vp.2.2)
      (encPair encAugInstance (encPair encEdgeList encEdgeList))
      (encList (encPair encThreeCostEdge encEdgeList)) := by
  unfold buildThreeCostPairs
  dsimp only
  have hrange : ComputableInPolyTime (fun vp => List.range vp.2.1.length) encVP
      (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length encUnary).comp
        ((fst encEdgeList encEdgeList).comp (snd encAugInstance _)))
  have h3 : ComputableInPolyTime
      (fun q : ((AugInstance × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ =>
        (levelsAt q.1.1.1.graph (q.1.1.2.1.getD q.1.2.2 0)).flatMap fun l_v =>
          attachBuildEdge q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2 l_v)
      (encPair (encPair encVP (encPair encUnary encUnary)) encNat) (encList encThreePair) := by
    let encQ := encPair (encPair encVP (encPair encUnary encUnary)) encNat
    have hstep : ComputableInPolyTime
        (fun r : (((AugInstance × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ =>
          attachBuildEdge r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2 r.1.1.2.1 r.1.1.2.2 r.1.2 r.2)
        (encPair encQ encNat) (encList encThreePair) :=
      computableInPolyTime_attachBuildEdge.comp
        (((fst encVP _).comp ((fst _ encNat).comp (fst encQ encNat))).prod
          ((((snd encVP _).comp ((fst _ encNat).comp (fst encQ encNat))).prod
            (((snd _ encNat).comp (fst encQ encNat)).prod (snd encQ encNat)))))
    have hlvList : ComputableInPolyTime
        (fun q => levelsAt q.1.1.1.graph (q.1.1.2.1.getD q.1.2.2 0)) encQ (encList encNat) :=
      computableInPolyTime_levelsAt.comp
        ((encAugInstance_graph_polyTime
          ((fst encAugInstance _).comp ((fst encVP _).comp (fst _ encNat)))).prod
          (listGetDWithInput
            ((fst encEdgeList encEdgeList).comp
              ((snd encAugInstance _).comp ((fst encVP _).comp (fst _ encNat))))
            ((snd encUnary encUnary).comp ((snd encVP _).comp (fst _ encNat))) 0))
    exact flatMapWith hstep id' hlvList
  have h2 : ComputableInPolyTime
      (fun q : (AugInstance × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        (levelsAt q.1.1.graph (q.1.2.1.getD q.2.1 0)).flatMap fun l_u =>
          (levelsAt q.1.1.graph (q.1.2.1.getD q.2.2 0)).flatMap fun l_v =>
            attachBuildEdge q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 l_u l_v)
      (encPair encVP (encPair encUnary encUnary)) (encList encThreePair) := by
    let encQ := encPair encVP (encPair encUnary encUnary)
    have hluList : ComputableInPolyTime
        (fun q => levelsAt q.1.1.graph (q.1.2.1.getD q.2.1 0)) encQ (encList encNat) :=
      computableInPolyTime_levelsAt.comp
        ((encAugInstance_graph_polyTime ((fst encAugInstance _).comp (fst encVP _))).prod
          (listGetDWithInput
            ((fst encEdgeList encEdgeList).comp ((snd encAugInstance _).comp (fst encVP _)))
            ((fst encUnary encUnary).comp (snd encVP _)) 0))
    exact flatMapWith h3 id' hluList
  have h1 : ComputableInPolyTime
      (fun q : (AugInstance × (List ℕ × List ℕ)) × ℕ =>
        (List.range q.1.2.1.length).flatMap fun b =>
          (levelsAt q.1.1.graph (q.1.2.1.getD q.2 0)).flatMap fun l_u =>
            (levelsAt q.1.1.graph (q.1.2.1.getD b 0)).flatMap fun l_v =>
              attachBuildEdge q.1.1 q.1.2.1 q.1.2.2 q.2 b l_u l_v)
      (encPair encVP encUnary) (encList encThreePair) := by
    have hstep : ComputableInPolyTime
        (fun r : ((AugInstance × (List ℕ × List ℕ)) × ℕ) × ℕ =>
          (levelsAt r.1.1.1.graph (r.1.1.2.1.getD r.1.2 0)).flatMap fun l_u =>
            (levelsAt r.1.1.1.graph (r.1.1.2.1.getD r.2 0)).flatMap fun l_v =>
              attachBuildEdge r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2 r.2 l_u l_v)
        (encPair (encPair encVP encUnary) encUnary) (encList encThreePair) :=
      h2.comp (((fst encVP encUnary).comp (fst _ encUnary)).prod
        (((snd encVP encUnary).comp (fst _ encUnary)).prod (snd _ encUnary)))
    exact flatMapWith hstep id' (hrange.comp (fst encVP encUnary))
  exact flatMapWith h1 id' hrange

end Papers.arxiv_2307_12646
