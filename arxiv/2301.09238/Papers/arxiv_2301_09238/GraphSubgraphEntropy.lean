module

/- Source paper attribution (adapted work):
   Adapted from: Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   "Entropy of local homeomorphisms with applications to infinite alphabet shift spaces",
   arXiv:2301.09238 (published in Int. Math. Res. Not., 2023,
   https://doi.org/10.1093/imrn/rnad205), https://arxiv.org/abs/2301.09238.
   Copyright (c) 2023 Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.Topological.DeaconuRenault.DirectedGraph
public import PaperLib.Dynamics.Topological.DeaconuRenault.Shift
public import Papers.arxiv_2301_09238.EntropyComparison

/-!
# Finite Subgraph Supremum for Row-Finite Directed Graphs

This module formalizes the finite-subgraph supremum theorem in
Section 7.3 (`\subsection{The entropy of a row-finite graph.}`) of `arXiv:2301.09238`:

1. **Sink-free core and finite subgraph shift entropy**: for any subgraph `H` of a directed graph
   `G`, its backward-closed sink-free core `Subgraph.core H` retains precisely the vertices and
   edges visited by right-infinite paths in `H`, satisfies
   `(Subgraph.core H).toDirectedGraph.HasNoSinks`, and carries a compact full-domain Deaconu–Renault
   shift system `Subgraph.coreShiftMap H hH` (when `H` is finite) whose open-cover topological
   entropy `Subgraph.subgraphTopologicalEntropy H hH` coincides with its Bowen metric entropy under
   `stdEdgeMetricSpace`, while `Subgraph.coreShiftPointHomeomorphEdgeShift H hH` identifies the
   underlying shift space with `oneSidedEdgeShift` of `H` and intertwines `Subgraph.coreShiftMap H
   hH` with `SymbolicDynamics.FullShift.shift 1`.
2. **Finite subgraph supremum theorem**: for every row-finite directed graph without sinks, the
   open-cover topological entropy of `(X, σ)` equals the supremum of
   `Subgraph.subgraphTopologicalEntropy H hH` over all finite subgraphs `H`, together with a
   verified counterexample on a `2`-vertex finite subgraph with a sink showing why passing to
   `Subgraph.core H` repairs the path-counting claims in the informal proof.

## Main declarations

* `Papers.arxiv_2301_09238.GraphShift.Subgraph.core`,
  `Papers.arxiv_2301_09238.GraphShift.Subgraph.core_hasNoSinks`,
  `Papers.arxiv_2301_09238.GraphShift.Subgraph.core_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.Subgraph.coreShiftMap`,
  `Papers.arxiv_2301_09238.GraphShift.Subgraph.subgraphTopologicalEntropy`,
  `GraphShift.Subgraph.subgraphTopologicalEntropy_eq_stdEdgeMetricEntropy`,
  `Papers.arxiv_2301_09238.GraphShift.Subgraph.coreShiftPointHomeomorphEdgeShift`,
  `Papers.arxiv_2301_09238.GraphShift.Subgraph.coreShiftPointHomeomorphEdgeShift_oneSidedShift`:
  sink-free core, shift conjugacy, and canonical topological entropy of a finite subgraph.
* `Papers.arxiv_2301_09238.GraphShift.finitePaths`,
  `Papers.arxiv_2301_09238.GraphShift.topologicalEntropy_eq_limsup_finitePaths`,
  `Papers.arxiv_2301_09238.GraphShift.limsup_finitePaths_le_subgraphTopologicalEntropy`,
  `Papers.arxiv_2301_09238.GraphShift.topologicalEntropy_eq_iSup_subgraph`,
  `Papers.arxiv_2301_09238.GraphShift.sinkSubgraph_counterexample`: finite-path growth formula,
  finite-subgraph supremum formula for row-finite directed graphs without sinks, and counterexample
  to sink-unpruned cylinder claims.

## Source correspondence

Section 7.3 (`\subsection{The entropy of a row-finite graph.}`, lines 1305–1358) of
`main.tex`:

* `\label{sup dos subgrafos}`:
  `Papers.arxiv_2301_09238.GraphShift.topologicalEntropy_eq_iSup_subgraph`,
  `Papers.arxiv_2301_09238.GraphShift.sinkSubgraph_counterexample`.

## Formalization Notes

* In `\label{sup dos subgrafos}` (Claims 1–3, lines 1313–1358), a finite subgraph $H \subseteq E$ of
  a sink-free row-finite graph $E$ may itself have sinks, so a finite path $\xi$ in $H$ can have
  $D_\xi = \emptyset$ in $X_H$ while $C_\xi \ne \emptyset$ in $X$, violating $N(\gamma_n, K_n) =
  N(\alpha_n, (X_H)_n)$ (`Papers.arxiv_2301_09238.GraphShift.sinkSubgraph_counterexample`).
  Decomposing finite paths in $H$ into a prefix in the backward-closed sink-free core
  `Subgraph.core H` plus a sink-component tail of length $< |V(H)|$ establishes $h(\sigma, K) \le
  h(\sigma_H)$ and proves the stated theorem cleanly without extra hypotheses.
-/

@[expose] public section

open ENNReal Filter Function Set TopologicalSpace Topology
open scoped NNReal

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DirectedGraph

namespace GraphShift

/-! ### 1. Sink-Free Core and Finite Subgraph Shift Entropy -/

namespace Subgraph

section Core

variable {V E : Type*} {G : DirectedGraph V E} (H : G.Subgraph)

/-- The *sink-free core* of a subgraph `H` of `G`: the subgraph consisting of all vertices of `H`
from which a right-infinite path in `H` starts, and all edges of `H` whose source and range lie in
that vertex set. -/
def core : G.Subgraph where
  verts := {v : V | v ∈ H.verts ∧ ∃ γ : H.toDirectedGraph.toUltragraph.InfPath,
    (H.toDirectedGraph.source (γ.1 0)).1 = v}
  edges := {e : E | e ∈ H.edges ∧
    (G.source e ∈ H.verts ∧ ∃ γ : H.toDirectedGraph.toUltragraph.InfPath,
      (H.toDirectedGraph.source (γ.1 0)).1 = G.source e) ∧
    (G.range e ∈ H.verts ∧ ∃ γ : H.toDirectedGraph.toUltragraph.InfPath,
      (H.toDirectedGraph.source (γ.1 0)).1 = G.range e)}
  source_mem he := he.2.1
  range_mem he := he.2.2

theorem core_def : core H =
    { verts := {v : V | v ∈ H.verts ∧ ∃ γ : H.toDirectedGraph.toUltragraph.InfPath,
        (H.toDirectedGraph.source (γ.1 0)).1 = v}
      edges := {e : E | e ∈ H.edges ∧
        (G.source e ∈ H.verts ∧ ∃ γ : H.toDirectedGraph.toUltragraph.InfPath,
          (H.toDirectedGraph.source (γ.1 0)).1 = G.source e) ∧
        (G.range e ∈ H.verts ∧ ∃ γ : H.toDirectedGraph.toUltragraph.InfPath,
          (H.toDirectedGraph.source (γ.1 0)).1 = G.range e)}
      source_mem := fun he ↦ he.2.1
      range_mem := fun he ↦ he.2.2 } := rfl

/-- Every vertex of `core H` belongs to `H.verts`. -/
theorem core_verts_subset : (core H).verts ⊆ H.verts := fun _ ⟨hv, _⟩ ↦ hv

/-- Every edge of `core H` belongs to `H.edges`. -/
theorem core_edges_subset : (core H).edges ⊆ H.edges := fun _ he ↦ he.1

/-- Membership characterization for `(core H).verts`. -/
@[simp, grind =] theorem mem_core_verts_iff {v : V} : v ∈ (core H).verts ↔
    v ∈ H.verts ∧ ∃ γ : H.toDirectedGraph.toUltragraph.InfPath,
      (H.toDirectedGraph.source (γ.1 0)).1 = v := Iff.rfl

/-- Backward closure of `(core H).verts` along edges of `H`: if `e ∈ H.edges` has `G.range e ∈
(core H).verts`, then `G.source e ∈ (core H).verts` and `e ∈ (core H).edges`. -/
theorem mem_core_of_edge_range_mem {e : E} (he : e ∈ H.edges)
    (hr : G.range e ∈ (core H).verts) : G.source e ∈ (core H).verts ∧ e ∈ (core H).edges := by
  rcases hr with ⟨hrv, γ, hγ⟩
  have hs : G.source e ∈ (core H).verts := ⟨H.source_mem he,
    H.toDirectedGraph.toUltragraph.infPathCons ⟨e, he⟩ γ (mem_singleton_iff.mpr (Subtype.ext hγ)),
    rfl⟩
  exact ⟨hs, he, hs, hrv, γ, hγ⟩

/-- The sink-free core `core H` has no sinks (`(core H).toDirectedGraph.HasNoSinks`). -/
theorem core_hasNoSinks : (core H).toDirectedGraph.HasNoSinks := by
  rintro ⟨v, hv, γ, hγ⟩
  have hr_core : G.range (γ.1 0).1 ∈ (core H).verts := ⟨H.range_mem (γ.1 0).2,
    H.toDirectedGraph.toUltragraph.infPathShift γ,
    congrArg Subtype.val (mem_singleton_iff.mp (γ.2 0))⟩
  have hγ0 : G.source (γ.1 0).1 = v := hγ
  exact ⟨⟨(γ.1 0).1, (γ.1 0).2, hγ0 ▸ ⟨hv, γ, hγ⟩, hr_core⟩, Subtype.ext hγ0⟩

/-- If `H` is a finite subgraph of `G`, then `core H` is also a finite subgraph of `G`. -/
theorem core_isFinite (hH : H.IsFinite) : (core H).IsFinite :=
  ⟨hH.1.subset (core_verts_subset H), hH.2.subset (core_edges_subset H)⟩

/-- Every right-infinite path `γ` in `H` has all of its edges in `(core H).edges`. -/
theorem infPath_edge_mem_core (γ : H.toDirectedGraph.toUltragraph.InfPath) (i : ℕ) :
    (γ.1 i).1 ∈ (core H).edges :=
  ⟨(γ.1 i).2,
    ⟨H.source_mem (γ.1 i).2,
      ⟨fun k ↦ γ.1 (i + k), fun k ↦ by
        dsimp only; rw [show i + (k + 1) = (i + k) + 1 by omega]; exact γ.2 (i + k)⟩,
      rfl⟩,
    ⟨H.range_mem (γ.1 i).2,
      ⟨fun k ↦ γ.1 (i + 1 + k), fun k ↦ by
        dsimp only; rw [show i + 1 + (k + 1) = (i + 1 + k) + 1 by omega]; exact γ.2 (i + 1 + k)⟩,
      congrArg Subtype.val (mem_singleton_iff.mp (γ.2 i))⟩⟩

/-- Canonical bijection between right-infinite paths in `core H` and right-infinite paths in `H`.
-/
def coreInfPathEquiv :
    (core H).toDirectedGraph.toUltragraph.InfPath ≃ H.toDirectedGraph.toUltragraph.InfPath where
  toFun γ := ⟨fun i ↦ ⟨(γ.1 i).1, core_edges_subset H (γ.1 i).2⟩, fun i ↦ by
    have h0 :
        (core H).toDirectedGraph.source (γ.1 (i + 1)) = (core H).toDirectedGraph.range (γ.1 i) :=
      mem_singleton_iff.mp (γ.2 i)
    exact mem_singleton_iff.mpr (Subtype.ext (congrArg (@Subtype.val V (· ∈ (core H).verts)) h0))⟩
  invFun γ := ⟨fun i ↦ ⟨(γ.1 i).1, infPath_edge_mem_core H γ i⟩, fun i ↦ by
    have h0 : H.toDirectedGraph.source (γ.1 (i + 1)) = H.toDirectedGraph.range (γ.1 i) :=
      mem_singleton_iff.mp (γ.2 i)
    exact mem_singleton_iff.mpr (Subtype.ext (congrArg (@Subtype.val V (· ∈ H.verts)) h0))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coreInfPathEquiv_apply_val (γ : (core H).toDirectedGraph.toUltragraph.InfPath) (i : ℕ) :
    ((coreInfPathEquiv H γ).1 i).1 = (γ.1 i).1 := rfl

/-- The Deaconu–Renault shift system `(X_{H.core}, σ_{H.core})` associated to a finite subgraph `H`
of `G`. -/
noncomputable def coreShiftMap (hH : H.IsFinite) :
    DeaconuRenaultMap (core H).toDirectedGraph.toUltragraph.ShiftPoint :=
  (core H).toDirectedGraph.toUltragraph.shiftMap
    ((core H).toDirectedGraph.hasNoSinks_iff_toUltragraph.mp (core_hasNoSinks H))
    (satisfiesRFUM_of_isRowFinite (core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite)

theorem coreShiftMap_def (hH : H.IsFinite) : coreShiftMap H hH =
    (core H).toDirectedGraph.toUltragraph.shiftMap
      ((core H).toDirectedGraph.hasNoSinks_iff_toUltragraph.mp (core_hasNoSinks H))
      (satisfiesRFUM_of_isRowFinite (core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite) :=
  rfl

@[simp, grind =] theorem coreShiftMap_dom (hH : H.IsFinite) :
    (coreShiftMap H hH).dom = Set.univ :=
  (core H).toDirectedGraph.shiftMap_dom_eq_univ_of_isRowFinite
    ((core H).toDirectedGraph.hasNoSinks_iff_toUltragraph.mp (core_hasNoSinks H))
    (core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite

@[simp, grind =] theorem coreShiftMap_toFun (hH : H.IsFinite) :
    (coreShiftMap H hH).toFun = (core H).toDirectedGraph.toUltragraph.shiftFun := rfl

/-- The canonical topological entropy $h(\sigma_H)$ of the shift space $X_H$ of a finite subgraph
`H` of `G`, defined as the open-cover topological entropy of `coreShiftMap H hH`. -/
noncomputable def subgraphTopologicalEntropy (hH : H.IsFinite) : ℝ≥0∞ :=
  DR.topologicalEntropy (coreShiftMap H hH)

theorem subgraphTopologicalEntropy_def (hH : H.IsFinite) :
    subgraphTopologicalEntropy H hH = DR.topologicalEntropy (coreShiftMap H hH) := rfl

/-- On any finite subgraph `H`, `subgraphTopologicalEntropy H hH` coincides with the Bowen metric
entropy of `coreShiftMap H hH` under `stdEdgeMetricSpace`. -/
theorem subgraphTopologicalEntropy_eq_stdEdgeMetricEntropy (hH : H.IsFinite) :
    subgraphTopologicalEntropy H hH =
      @DR.metricEntropy (core H).toDirectedGraph.toUltragraph.ShiftPoint
        ((core H).toDirectedGraph.stdEdgeMetricSpace
          (core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite)
        (coreShiftMap H hH) := by
  let hrf := (core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite
  let _ : MetricSpace (core H).toDirectedGraph.toUltragraph.ShiftPoint :=
    (core H).toDirectedGraph.stdEdgeMetricSpace hrf
  have : CompactSpace (core H).toDirectedGraph.toUltragraph.ShiftPoint :=
    (core H).toDirectedGraph.compactSpace_of_isFinite (core_isFinite H hH).toDirectedGraph_isFinite
  exact DR.topologicalEntropy_eq_metricEntropy_of_compactSpace (coreShiftMap H hH)
    (coreShiftMap_dom H hH)

/-- Homeomorphism between `(core H).toDirectedGraph.toUltragraph.ShiftPoint` and the one-sided
edge shift `SymbolicDynamics.FullShift.oneSidedEdgeShift H.toDirectedGraph.source
H.toDirectedGraph.range` of `H` itself (endowing `H.edges` with the discrete topology). -/
noncomputable def coreShiftPointHomeomorphEdgeShift [TopologicalSpace H.edges]
    [DiscreteTopology H.edges] (hH : H.IsFinite) :
    (core H).toDirectedGraph.toUltragraph.ShiftPoint ≃ₜ
      ↥(SymbolicDynamics.FullShift.oneSidedEdgeShift H.toDirectedGraph.source
        H.toDirectedGraph.range) := by
  let hrf_core := (core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite
  let hrf_H := hH.toDirectedGraph_isFinite.isRowFinite
  have : CompactSpace (core H).toDirectedGraph.toUltragraph.ShiftPoint :=
    (core H).toDirectedGraph.compactSpace_of_isFinite (core_isFinite H hH).toDirectedGraph_isFinite
  let f := ((((core H).toDirectedGraph.infPathEquiv hrf_core).trans (coreInfPathEquiv H)).trans
      (H.toDirectedGraph.infPathEquiv hrf_H).symm).trans
        (H.toDirectedGraph.shiftPointHomeomorphEdgeShift hrf_H).toEquiv
  have hf_val : ∀ (z : (core H).toDirectedGraph.toUltragraph.ShiftPoint) (i : ℕ),
      (f z).1 i = ⟨((core H).toDirectedGraph.edgeAt hrf_core z i).1,
        core_edges_subset H ((core H).toDirectedGraph.edgeAt hrf_core z i).2⟩ := fun z _ ↦ by
    obtain ⟨γ, rfl⟩ := ((core H).toDirectedGraph.infPathEquiv hrf_core).symm.surjective z; rfl
  have hf_cont : Continuous f := by
    refine continuous_induced_rng.mpr (continuous_pi fun i ↦
      continuous_discrete_rng.mpr fun e ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)
    let β := List.ofFn fun j : Fin (i + 1) ↦ (core H).toDirectedGraph.edgeAt hrf_core x j
    refine ⟨(core H).toDirectedGraph.edgeCylinder β, fun y hy ↦ ?_,
      (core H).toDirectedGraph.isOpen_edgeCylinder β, by
        rw [mem_edgeCylinder, List.length_ofFn,
          (core H).toDirectedGraph.prefixList_eq_ofFn_edgeAt hrf_core x]⟩
    have hy' :=
      ((core H).toDirectedGraph.mem_edgeCylinder_iff_edgeAt hrf_core).mp hy i (by simp [β])
    simp only [β, List.getElem_ofFn] at hy'
    change (f y).1 i = e; rwa [hf_val y i, hy', ← hf_val x i]
  exact (hf_cont.isClosedEmbedding f.injective).toHomeomorphOfSurjective f.surjective

/-- `Subgraph.coreShiftPointHomeomorphEdgeShift` intertwines `Subgraph.coreShiftMap` with the
one-sided left shift `SymbolicDynamics.FullShift.shift (1 : ℕ)`. -/
theorem coreShiftPointHomeomorphEdgeShift_oneSidedShift [TopologicalSpace H.edges]
    [DiscreteTopology H.edges] (hH : H.IsFinite)
    (x : (core H).toDirectedGraph.toUltragraph.ShiftPoint) :
    (coreShiftPointHomeomorphEdgeShift H hH ((coreShiftMap H hH).toFun x)).1 =
      SymbolicDynamics.FullShift.shift (1 : ℕ) (coreShiftPointHomeomorphEdgeShift H hH x).1 := by
  let hrf_core := (core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite
  have hval : ∀ (z : (core H).toDirectedGraph.toUltragraph.ShiftPoint) (i : ℕ),
      (coreShiftPointHomeomorphEdgeShift H hH z).1 i =
        ⟨((core H).toDirectedGraph.edgeAt hrf_core z i).1,
          core_edges_subset H ((core H).toDirectedGraph.edgeAt hrf_core z i).2⟩ := by
    intro z i
    unfold coreShiftPointHomeomorphEdgeShift
    obtain ⟨γ, rfl⟩ := ((core H).toDirectedGraph.infPathEquiv hrf_core).symm.surjective z
    rfl
  ext i
  rw [SymbolicDynamics.FullShift.shift_apply, add_comm, hval, hval, coreShiftMap_toFun,
    (core H).toDirectedGraph.edgeAt_shiftFun_of_isRowFinite]

end Core

end Subgraph

/-! ### 2. Finite Paths, Core-Tail Decomposition, and Finite Subgraph Supremum -/

section SubgraphSupremum

variable {V E : Type*}

/-- The set $\mathfrak{p}^n(G)$ of finite paths of length `n` in `G`. -/
def finitePaths (G : DirectedGraph V E) (n : ℕ) : Set (List E) :=
  {α : List E | α.length = n ∧ G.toUltragraph.IsPath α}

theorem finitePaths_def (G : DirectedGraph V E) (n : ℕ) :
    finitePaths G n = {α : List E | α.length = n ∧ G.toUltragraph.IsPath α} := rfl

@[simp, grind =]
theorem mem_finitePaths_iff {G : DirectedGraph V E} {n : ℕ} {α : List E} :
    α ∈ finitePaths G n ↔ α.length = n ∧ G.toUltragraph.IsPath α := Iff.rfl

private lemma finite_finitePaths_of_finite (G : DirectedGraph V E) [Finite E] (n : ℕ) :
    (finitePaths G n).Finite := by
  refine (Set.finite_range (fun w : Fin n → E ↦ List.ofFn w)).subset fun α ⟨hlen, _⟩ ↦ ?_
  exact ⟨fun i ↦ α[i.1]'(hlen ▸ i.2), by subst hlen; simp⟩

private lemma exists_shiftPoint_extending {G : DirectedGraph V E} (hns : G.HasNoSinks)
    {α : List E} (hne : α ≠ []) (hpath : G.toUltragraph.IsPath α) :
    ∃ x : G.toUltragraph.ShiftPoint, x.prefixList α.length = α := by
  classical
  choose nextEdge hnext using fun v : V ↦ hns v
  let tail : ℕ → E := Nat.rec (nextEdge (G.range (α.getLast hne)))
    fun _ prev ↦ nextEdge (G.range prev)
  let seq : ℕ → E := fun i ↦ if hi : i < α.length then α[i] else tail (i - α.length)
  have hseq : ∀ i : ℕ, G.toUltragraph.source (seq (i + 1)) ∈ G.toUltragraph.range (seq i) := by
    intro i; rw [G.toUltragraph_source, G.toUltragraph_range, mem_singleton_iff]; dsimp only [seq]
    by_cases hi1 : i + 1 < α.length
    · rw [dite_eq_left hi1, dite_eq_left (Nat.lt_of_succ_lt hi1)]
      exact (G.toUltragraph_isPath_iff.mp hpath) i hi1
    · by_cases hi : i < α.length
      · rw [dite_eq_right hi1, dite_eq_left hi, show i + 1 - α.length = 0 by omega]
        change G.source (nextEdge (G.range (α.getLast hne))) = G.range α[i]
        rw [hnext, List.getLast_eq_getElem]; congr 2; omega
      · rw [dite_eq_right hi1, dite_eq_right hi,
          show i + 1 - α.length = (i - α.length) + 1 by omega]
        exact hnext _
  refine ⟨.inf ⟨seq, hseq⟩, ?_⟩
  rw [Ultragraph.ShiftPoint.prefixList_inf]
  exact List.ext_getElem (by simp) fun i _ hi₂ ↦ by
    simp only [List.getElem_ofFn, seq, dite_eq_left hi₂]

private lemma finitePaths_eq_image_prefixList {G : DirectedGraph V E} (hns : G.HasNoSinks)
    (hrf : G.IsRowFinite) {n : ℕ} (hn : 1 ≤ n) :
    finitePaths G n = (fun x : G.toUltragraph.ShiftPoint ↦ x.prefixList n) '' Set.univ := by
  ext α; simp only [mem_finitePaths_iff, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨hlen, hpath⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_shiftPoint_extending hns
      (fun h0 ↦ by rw [h0] at hlen; simp at hlen; omega) hpath
    exact ⟨x, hlen ▸ hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨by rw [G.prefixList_eq_ofFn_edgeAt hrf]; simp, x.prefixList_isPath n⟩

private lemma prefixList_eq_iff_forall_edgeAt {G : DirectedGraph V E} (hrf : G.IsRowFinite)
    {x y : G.toUltragraph.ShiftPoint} (k : ℕ) :
    x.prefixList k = y.prefixList k ↔ ∀ j < k, G.edgeAt hrf x j = G.edgeAt hrf y j := by
  rw [G.prefixList_eq_ofFn_edgeAt hrf x k, G.prefixList_eq_ofFn_edgeAt hrf y k]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
  · have hget := congrArg (fun l : List E ↦ l[j]?) h
    simp only [List.getElem?_ofFn, hj, ↓reduceDIte] at hget; exact Option.some.inj hget
  · simpa only [List.getElem_ofFn] using h j (by simpa using hj)

private lemma edgeAt_iterate_shift {G : DirectedGraph V E} (hrf : G.IsRowFinite)
    (i : ℕ) (x : G.toUltragraph.ShiftPoint) (j : ℕ) :
    G.edgeAt hrf (G.toUltragraph.shiftFun^[i] x) j = G.edgeAt hrf x (j + i) := by
  induction i generalizing x j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    obtain ⟨γ, rfl⟩ := (G.infPathEquiv hrf).symm.surjective x
    simp [Nat.add_assoc]

private lemma stdEdgeDist_le_pow_succ_iff {G : DirectedGraph V E} (hrf : G.IsRowFinite)
    {x y : G.toUltragraph.ShiftPoint} (m : ℕ) :
    G.stdEdgeDist x y ≤ (1 / 2 : ℝ) ^ (m + 1) ↔ y.prefixList m = x.prefixList m := by
  classical
  rw [← stdEdgeDist_lt_pow_iff hrf m, stdEdgeDist_def]; split_ifs with hex
  · rw [pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num),
      pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)]; omega
  · exact iff_of_true (by positivity) (by positivity)

private lemma tendsto_add_div_ennreal (d : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + d : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ ↦ ((n + d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (d : ℝ) * (1 / (n : ℝ))) atTop (𝓝 (1 + (d : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
    rw [mul_zero, add_zero] at h0; refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn_ne]
  refine (by simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n + d : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

private lemma tendsto_div_add_ennreal (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / ((n + d : ℕ) : ℝ≥0∞)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + d : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add] using tendsto_natCast_div_add_atTop (d : ℝ)
  refine (by simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ((n + d : ℕ) : ℝ))) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private lemma limsup_div_le_of_le_add {a b : ℕ → ℝ≥0∞} (d : ℕ) (hab : ∀ n ≥ 1, a n ≤ b (n + d)) :
    Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop ≤
      Filter.limsup (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) atTop := by
  have hr := (tendsto_add_div_ennreal d).limsup_eq
  let qb : ℕ → ℝ≥0∞ := fun k ↦ b k / (k : ℝ≥0∞)
  calc Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop
      ≤ Filter.limsup (fun n : ℕ ↦ qb (n + d) * (((n + d : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞))) atTop := by
        refine Filter.limsup_le_limsup ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : (0 : ℝ≥0∞) < ((n + d : ℕ) : ℝ≥0∞) := by positivity
        refine (ENNReal.div_le_div_right (hab n hn) _).trans_eq ?_
        dsimp only [qb]; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc (((n + d : ℕ) : ℝ≥0∞)⁻¹),
          ENNReal.inv_mul_cancel hpos.ne' (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ Filter.limsup (fun n ↦ qb (n + d)) atTop *
          Filter.limsup (fun n ↦ ((n + d : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) atTop :=
        ENNReal.limsup_mul_le' (Or.inr (hr ▸ ENNReal.one_ne_top)) (Or.inr (hr ▸ one_ne_zero))
    _ = Filter.limsup qb atTop := by rw [hr, mul_one, Filter.limsup_nat_add qb d]

private lemma limsup_div_le_of_add_le {a b : ℕ → ℝ≥0∞} (d : ℕ) (hba : ∀ n ≥ 1, b (n + d) ≤ a n) :
    Filter.limsup (fun n : ℕ ↦ b n / (n : ℝ≥0∞)) atTop ≤
      Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop := by
  have hr := (tendsto_div_add_ennreal d).limsup_eq
  let qb : ℕ → ℝ≥0∞ := fun k ↦ b k / (k : ℝ≥0∞)
  calc Filter.limsup qb atTop = Filter.limsup (fun n ↦ qb (n + d)) atTop :=
        (Filter.limsup_nat_add qb d).symm
    _ ≤ Filter.limsup (fun n : ℕ ↦ (a n / (n : ℝ≥0∞)) *
          ((n : ℝ≥0∞) / ((n + d : ℕ) : ℝ≥0∞))) atTop := by
        refine Filter.limsup_le_limsup ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ≥0∞) < n := Nat.cast_pos.mpr hn
        refine (ENNReal.div_le_div_right (hba n hn) _).trans_eq ?_
        rw [div_eq_mul_inv (a n), div_eq_mul_inv (n : ℝ≥0∞), div_eq_mul_inv, mul_assoc,
          ← mul_assoc ((n : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hn0.ne' (ENNReal.natCast_ne_top n),
          one_mul]
    _ ≤ Filter.limsup (fun n ↦ a n / (n : ℝ≥0∞)) atTop *
          Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) / ((n + d : ℕ) : ℝ≥0∞)) atTop :=
        ENNReal.limsup_mul_le' (Or.inr (hr ▸ ENNReal.one_ne_top)) (Or.inr (hr ▸ one_ne_zero))
    _ = Filter.limsup (fun n ↦ a n / (n : ℝ≥0∞)) atTop := by rw [hr, mul_one]

/-- For a finite directed graph `G` without sinks, the topological entropy of its shift system
equals the exponential growth rate `limsup_{n → ∞} cardLog ((finitePaths G n).ncard) / n`. -/
theorem topologicalEntropy_eq_limsup_finitePaths {G : DirectedGraph V E}
    (hns : G.HasNoSinks) (hfin : G.IsFinite) :
    DR.topologicalEntropy (G.toUltragraph.shiftMap (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hfin.isRowFinite)) =
      Filter.limsup (fun n : ℕ ↦ cardLog ((finitePaths G n).ncard : ℕ∞) / (n : ℝ≥0∞))
        Filter.atTop := by
  classical
  have : Finite E := hfin.2
  let hrf := hfin.isRowFinite
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.stdEdgeMetricSpace hrf
  have : CompactSpace G.toUltragraph.ShiftPoint := G.compactSpace_of_isFinite hfin
  let S := G.toUltragraph.shiftMap (G.hasNoSinks_iff_toUltragraph.mp hns)
    (satisfiesRFUM_of_isRowFinite hrf)
  have hdom : S.dom = Set.univ := G.shiftMap_dom_eq_univ_of_isRowFinite
    (G.hasNoSinks_iff_toUltragraph.mp hns) hrf
  have hiterDom : ∀ r : ℕ, S.iterDom r = Set.univ := G.shiftMap_iterDom_eq_univ_of_isRowFinite
    (G.hasNoSinks_iff_toUltragraph.mp hns) hrf
  rw [DR.topologicalEntropy_eq_metricEntropy_of_compactSpace S hdom,
    show DR.metricEntropy S = DR.metricCompactEntropy S Set.univ from
      le_antisymm (iSup₂_le fun K _ ↦ DR.metricCompactEntropy_mono S (subset_univ K))
        (DR.metricCompactEntropy_le_metricEntropy S isCompact_univ)]
  have hdyn_iff : ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ {x y : G.toUltragraph.ShiftPoint},
      DR.dynDist S n x y ≤ (1 / 2 : ℝ) ^ (m + 1) ↔
        y.prefixList (n - 1 + m) = x.prefixList (n - 1 + m) := fun {n m} hn _ {x y} ↦ by
    rw [DR.dynDist_le_iff S hn, DR.orbitDomainIndices_eq_range_of_mem S (by simp [hiterDom]),
      DR.orbitDomainIndices_eq_range_of_mem S (by simp [hiterDom]),
      prefixList_eq_iff_forall_edgeAt hrf]
    refine ⟨fun hall r hr ↦ ?_, fun hall i hi _ ↦ ?_⟩
    · have hi_lt : min r (n - 1) < n := by omega
      have hcoord := (prefixList_eq_iff_forall_edgeAt hrf m).mp
        ((stdEdgeDist_le_pow_succ_iff hrf m).mp
          (hall _ (Finset.mem_range.mpr hi_lt) (Finset.mem_range.mpr hi_lt)))
        (r - min r (n - 1)) (by omega)
      change G.edgeAt hrf (G.toUltragraph.shiftFun^[min r (n - 1)] y) _ =
        G.edgeAt hrf (G.toUltragraph.shiftFun^[min r (n - 1)] x) _ at hcoord
      rwa [edgeAt_iterate_shift hrf, edgeAt_iterate_shift hrf,
        show r - min r (n - 1) + min r (n - 1) = r by omega] at hcoord
    · simp only [Finset.mem_range] at hi
      change G.stdEdgeDist (G.toUltragraph.shiftFun^[i] x)
        (G.toUltragraph.shiftFun^[i] y) ≤ (1 / 2 : ℝ) ^ (m + 1)
      rw [stdEdgeDist_le_pow_succ_iff hrf m, prefixList_eq_iff_forall_edgeAt hrf]
      intro j hj; rw [edgeAt_iterate_shift hrf, edgeAt_iterate_shift hrf]
      exact hall (j + i) (by omega)
  have hssep_eq : ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m →
      DR.ssepCard S n ((1 / 2 : ℝ) ^ (m + 1)) Set.univ =
        ((finitePaths G (n - 1 + m)).ncard : ℕ∞) := fun {n m} hn hm ↦ by
    rw [DR.ssepCard_eq_sepCard_inter_iterDom S, hiterDom, inter_univ]
    let L := n - 1 + m
    have hpath_fin := finite_finitePaths_of_finite G L
    refine le_antisymm (DR.sepCard_le_iff S |>.mpr fun A hA ↦ ?_) ?_
    · have hinj : Set.InjOn (fun x : G.toUltragraph.ShiftPoint ↦ x.prefixList L) A :=
        fun x hx y hy hpre ↦ by
          by_contra hne; linarith [hA.2 x hx y hy hne, (hdyn_iff hn hm).mpr hpre.symm]
      have hsub : (fun x : G.toUltragraph.ShiftPoint ↦ x.prefixList L) '' A ⊆ finitePaths G L :=
        by
          rw [finitePaths_eq_image_prefixList hns hrf (by omega)]; exact image_mono (subset_univ A)
      calc A.encard = ((fun x : G.toUltragraph.ShiftPoint ↦ x.prefixList L) '' A).encard :=
            hinj.encard_image.symm
        _ ≤ (finitePaths G L).encard := Set.encard_mono hsub
        _ = ((finitePaths G L).ncard : ℕ∞) := by
            rw [hpath_fin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hpath_fin]
    · choose rep hrep using fun α : finitePaths G L ↦ exists_shiftPoint_extending hns
        (fun h0 ↦ by have := α.2.1; rw [h0] at this; simp at this; omega) α.2.2
      have hrep_pre : ∀ α : finitePaths G L, (rep α).prefixList L = α.1 := fun α ↦ by
        simpa only [α.2.1] using hrep α
      have hinj : Function.Injective rep := fun α₁ α₂ heq ↦ Subtype.ext <| by
        rw [← hrep_pre α₁, ← hrep_pre α₂, heq]
      have hsep : DR.IsSeparated S Set.univ n ((1 / 2 : ℝ) ^ (m + 1)) (Set.range rep) := by
        refine ⟨subset_univ _, ?_⟩; rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ hne
        by_contra hle; push Not at hle
        have hpre := (hdyn_iff hn hm).mp hle
        rw [hrep_pre α₂, hrep_pre α₁] at hpre
        exact hne (congrArg rep (Subtype.ext hpre.symm))
      have : Finite (finitePaths G L) := hpath_fin.to_subtype
      calc ((finitePaths G L).ncard : ℕ∞) = (finitePaths G L).encard := by
            rw [hpath_fin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hpath_fin]
        _ = (Set.range rep).encard := by rw [hinj.encard_range, ENat.card_coe_set_eq]
        _ ≤ DR.sepCard S n ((1 / 2 : ℝ) ^ (m + 1)) Set.univ := DR.encard_le_sepCard S hsep
  have hscale_eq : ∀ {m : ℕ}, 1 ≤ m →
      DR.metricScaleEntropy S Set.univ ((1 / 2 : ℝ) ^ (m + 1)) =
        Filter.limsup (fun n : ℕ ↦ cardLog ((finitePaths G n).ncard : ℕ∞) / (n : ℝ≥0∞))
          Filter.atTop := fun {m} hm ↦ by
    rw [DR.metricScaleEntropy_def S]
    refine le_antisymm
      (limsup_div_le_of_le_add (m - 1) fun n hn ↦ by
        rw [hssep_eq hn hm, show n - 1 + m = n + (m - 1) by omega])
      (limsup_div_le_of_add_le (m - 1) fun n hn ↦ by
        rw [hssep_eq hn hm, show n - 1 + m = n + (m - 1) by omega])
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) ?_
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow_le : (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ ε :=
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k ≤ k + 1 + 1)).trans_lt hk).le
    exact (DR.metricScaleEntropy_antitone_eps S Set.univ hpow_le).trans_eq
      (hscale_eq (Nat.succ_pos k))
  · rw [← hscale_eq (le_rfl : 1 ≤ 1)]
    exact le_iSup₂_of_le ((1 / 2 : ℝ) ^ (1 + 1)) (by positivity) le_rfl

/-- Any path in `H` whose vertices all lie outside `(Subgraph.core H).verts` has length at most
`H.verts.ncard` when `H` is finite. -/
private lemma length_le_verts_ncard_of_disjoint_core {G : DirectedGraph V E} {H : G.Subgraph}
    (hH : H.IsFinite) {α : List H.edges} (hpath : H.toDirectedGraph.toUltragraph.IsPath α)
    (hno_core : ∀ e ∈ α, G.source e.1 ∉ (Subgraph.core H).verts) : α.length ≤ H.verts.ncard := by
  by_cases hlen : α.length ≤ H.verts.ncard; · exact hlen
  exfalso; push Not at hlen
  have : Finite H.verts := hH.1.to_subtype; cases nonempty_fintype H.verts
  have hgt : Fintype.card H.verts < Fintype.card (Fin α.length) := by
    rwa [Fintype.card_fin, (Set.toFinset_card H.verts).symm, ← Set.ncard_eq_toFinset_card']
  obtain ⟨i, j, hij_ne, hv_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin α.length ↦ H.toDirectedGraph.source α[i.1]) hgt
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hv_eq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  let d : ℕ := j.1 - i.1
  have hd_pos : 0 < d := by omega
  let cyc : ℕ → H.edges := fun k ↦ α[i.1 + k % d]'(by have := Nat.mod_lt k hd_pos; omega)
  have hcyc_step : ∀ k : ℕ, H.toDirectedGraph.toUltragraph.source (cyc (k + 1)) ∈
      H.toDirectedGraph.toUltragraph.range (cyc k) := fun k ↦ by
    rw [H.toDirectedGraph.toUltragraph_source, H.toDirectedGraph.toUltragraph_range,
      mem_singleton_iff]; dsimp only [cyc]
    have hlt_mod : k % d < d := Nat.mod_lt k hd_pos
    by_cases hlast : k % d + 1 < d
    · have hmod_succ : (k + 1) % d = k % d + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega), Nat.mod_eq_of_lt hlast]
      simp only [hmod_succ, show i.1 + (k % d + 1) = (i.1 + k % d) + 1 by omega]
      exact (H.toDirectedGraph.toUltragraph_isPath_iff.mp hpath) (i.1 + k % d) (by omega)
    · have hmod_succ : (k + 1) % d = 0 := by
        have hmul : k + 1 = d * (k / d + 1) := by have := Nat.div_add_mod k d; nlinarith
        rw [hmul, Nat.mul_mod_right]
      simp only [hmod_succ, Nat.add_zero]
      have hstep := (H.toDirectedGraph.toUltragraph_isPath_iff.mp hpath) (i.1 + k % d) (by omega)
      simpa only [show (i.1 + k % d) + 1 = j.1 by omega, hv_eq.symm] using hstep
  exact hno_core α[i.1] (List.getElem_mem _)
    ⟨(H.toDirectedGraph.source α[i.1]).2, ⟨cyc, hcyc_step⟩, by simp [cyc]⟩

private lemma limsup_add_le_ennreal {α : Type*} {l : Filter α} (u v : α → ℝ≥0∞) :
    Filter.limsup (fun x ↦ u x + v x) l ≤ Filter.limsup u l + Filter.limsup v l := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_top_or_lt_top (Filter.limsup u l) with hu_top | hu_fin
  · rw [hu_top, top_add] at hc; exact absurd hc (not_lt_of_ge le_top)
  rcases eq_top_or_lt_top (Filter.limsup v l) with hv_top | hv_fin
  · rw [hv_top, add_top] at hc; exact absurd hc (not_lt_of_ge le_top)
  rcases eq_top_or_lt_top c with rfl | hc_fin; · exact le_top
  set Lu := Filter.limsup u l; set Lv := Filter.limsup v l
  lift Lu to NNReal using hu_fin.ne with a ha
  lift Lv to NNReal using hv_fin.ne with b hb
  lift c to NNReal using hc_fin.ne with c' hc'
  have hlt : (a : ℝ) + b < c' :=
    by exact_mod_cast ENNReal.coe_lt_coe.mp (by simpa [ENNReal.coe_add] using hc)
  let δ : NNReal := ⟨(c' - (a + b : ℝ)) / 2, by linarith⟩
  have hδ_pos : 0 < δ := by change (0 : ℝ) < (c' - (a + b : ℝ)) / 2; linarith
  have ha_lt : Filter.limsup u l < ((a + δ : NNReal) : ℝ≥0∞) := by
    change Lu < _; rw [← ha]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right a hδ_pos)
  have hb_lt : Filter.limsup v l < ((b + δ : NNReal) : ℝ≥0∞) := by
    change Lv < _; rw [← hb]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right b hδ_pos)
  have hsum_eq : ((a + δ : NNReal) : ℝ≥0∞) + ((b + δ : NNReal) : ℝ≥0∞) = (c' : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; apply NNReal.coe_injective
    have : (δ : ℝ) = ((c' : ℝ) - ((a : ℝ) + (b : ℝ))) / 2 := rfl; push_cast; linarith
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt ha_lt,
    Filter.eventually_lt_of_limsup_lt hb_lt] with x hux hvx
  exact (add_le_add hux.le hvx.le).trans_eq hsum_eq

/-- Every path in a finite subgraph `H` splits into a prefix in `Subgraph.core H` and a suffix
outside `Subgraph.core H` of length at most `H.verts.ncard + 1`, so the exponential growth rate of
paths in `H` is bounded above by `Subgraph.subgraphTopologicalEntropy H hH`. -/
theorem limsup_finitePaths_le_subgraphTopologicalEntropy {G : DirectedGraph V E}
    (H : G.Subgraph) (hH : H.IsFinite) :
    Filter.limsup
        (fun n : ℕ ↦ cardLog ((finitePaths H.toDirectedGraph n).ncard : ℕ∞) / (n : ℝ≥0∞))
        Filter.atTop ≤
      Subgraph.subgraphTopologicalEntropy H hH := by
  classical
  have : Finite H.edges := hH.2.to_subtype
  have : Finite (Subgraph.core H).edges := (Subgraph.core_isFinite H hH).2.to_subtype
  cases nonempty_fintype H.edges
  let Vc := H.verts.ncard
  by_cases hcore_empty : IsEmpty (Subgraph.core H).edges
  · have hev : (fun n : ℕ ↦
        cardLog ((finitePaths H.toDirectedGraph n).ncard : ℕ∞) / (n : ℝ≥0∞)) =ᶠ[atTop]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [eventually_gt_atTop Vc] with n hn
      have hzero : (finitePaths H.toDirectedGraph n).ncard = 0 := by
        rw [Set.ncard_eq_zero (hs := finite_finitePaths_of_finite H.toDirectedGraph n)]
        ext α; simp only [mem_finitePaths_iff, mem_empty_iff_false, iff_false, not_and]
        intro hlen hpath
        have hle := length_le_verts_ncard_of_disjoint_core hH hpath fun e _ hs ↦
          let ⟨e', _⟩ := Subgraph.core_hasNoSinks H ⟨G.source e.1, hs⟩; hcore_empty.false e'
        omega
      rw [hzero, Nat.cast_zero, cardLog_zero, ENNReal.zero_div]
    rw [Filter.limsup_congr hev, limsup_const]; exact zero_le
  · have : Nonempty (Subgraph.core H).edges := not_isEmpty_iff.mp hcore_empty
    have : Nonempty (Subgraph.core H).verts :=
      ⟨(Subgraph.core H).toDirectedGraph.source (Classical.arbitrary _)⟩
    let TailType := Fin (Vc + 2) × (Fin (Vc + 1) → Option H.edges)
    have : Finite TailType := inferInstance; cases nonempty_fintype TailType
    have hbound : ∀ n : ℕ, (finitePaths H.toDirectedGraph n).ncard ≤
        Fintype.card TailType * (finitePaths (Subgraph.core H).toDirectedGraph n).ncard :=
      fun n ↦ by
      let firstNonCore : List H.edges → ℕ := fun α ↦
        if h : ∃ i : Fin α.length, (α[i.1]).1 ∉ (Subgraph.core H).edges then
          (Finset.univ.filter (fun i : Fin α.length ↦ (α[i.1]).1 ∉ (Subgraph.core H).edges)).min'
            (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        else α.length
      have hsplit : ∀ α ∈ finitePaths H.toDirectedGraph n, firstNonCore α ≤ n ∧
          (∀ i (hi : i < firstNonCore α) (hia : i < α.length),
            (α[i]).1 ∈ (Subgraph.core H).edges) ∧
          n - firstNonCore α ≤ Vc + 1 := fun α ⟨hlen, hpath⟩ ↦ by
        dsimp only [firstNonCore]; split_ifs with hex
        · set S :=
            Finset.univ.filter (fun i : Fin α.length ↦ (α[i.1]).1 ∉ (Subgraph.core H).edges)
          have hSne : S.Nonempty :=
            let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          set i₀ : Fin α.length := S.min' hSne
          have hi₀_not : (α[i₀.1]).1 ∉ (Subgraph.core H).edges :=
            (Finset.mem_filter.mp (S.min'_mem hSne)).2
          refine ⟨by omega, fun i hi hia ↦ by_contra fun hnot ↦ absurd hi (not_lt.mpr
            (Fin.le_def.mp (S.min'_le ⟨i, hia⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)))),
            ?_⟩
          have hnot_range : ∀ j (hj : j < α.length), i₀.1 ≤ j →
              G.range (α[j]).1 ∉ (Subgraph.core H).verts := fun j hj hij ↦ by
            obtain ⟨t, rfl⟩ : ∃ t, j = i₀.1 + t := ⟨j - i₀.1, by omega⟩
            induction t with
            | zero =>
              intro hr
              exact hi₀_not (Subgraph.mem_core_of_edge_range_mem H (α[i₀.1]).2 hr).2
            | succ t ih =>
              intro hr
              have hs := (Subgraph.mem_core_of_edge_range_mem H (α[i₀.1 + (t + 1)]).2 hr).1
              have hsr : G.source (α[i₀.1 + (t + 1)]).1 = G.range (α[i₀.1 + t]).1 :=
                congrArg Subtype.val
                  ((H.toDirectedGraph.toUltragraph_isPath_iff.mp hpath) (i₀.1 + t) (by omega))
              exact ih (by omega) (Nat.le_add_right _ _) (hsr ▸ hs)
          let β := α.drop (i₀.1 + 1)
          have hβ_path : H.toDirectedGraph.toUltragraph.IsPath β := by
            rw [H.toDirectedGraph.toUltragraph_isPath_iff] at hpath ⊢
            intro k hk; simp only [β, List.getElem_drop]
            exact hpath (i₀.1 + 1 + k) (by simp [β] at hk; omega)
          have hβ_disj : ∀ e ∈ β, G.source e.1 ∉ (Subgraph.core H).verts := fun e he ↦ by
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
            have hk_lt : i₀.1 + 1 + k < α.length := by simp [β] at hk; omega
            simp only [β, List.getElem_drop]
            have hsr : G.source (α[i₀.1 + 1 + k]'hk_lt).1 =
                G.range (α[i₀.1 + k]'(by omega)).1 := by
              simpa [show i₀.1 + 1 + k = i₀.1 + k + 1 by omega] using congrArg Subtype.val
                ((H.toDirectedGraph.toUltragraph_isPath_iff.mp hpath) (i₀.1 + k) (by omega))
            exact hsr ▸ hnot_range (i₀.1 + k) (by omega) (Nat.le_add_right _ _)
          have hβ_le := length_le_verts_ncard_of_disjoint_core hH hβ_path hβ_disj
          have : β.length = α.length - (i₀.1 + 1) := List.length_drop; omega
        · push Not at hex; exact ⟨by omega, fun i _ hia ↦ hex ⟨i, hia⟩, by omega⟩
      obtain ⟨x₀_default⟩ := nonempty_shiftPoint_of_hasNoSinks (Subgraph.core_hasNoSinks H)
      have hrf_c := (Subgraph.core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite
      have hext : ∀ (p : ℕ) (γ : finitePaths (Subgraph.core H).toDirectedGraph p), p ≤ n →
          ∃ δ : finitePaths (Subgraph.core H).toDirectedGraph n, δ.1.take p = γ.1 :=
        fun p γ hp ↦ by
          rcases Nat.eq_zero_or_pos p with rfl | hp_pos
          · exact ⟨⟨x₀_default.prefixList n,
              by rw [(Subgraph.core H).toDirectedGraph.prefixList_eq_ofFn_edgeAt hrf_c]; simp,
              x₀_default.prefixList_isPath n⟩, by simp [List.length_eq_zero_iff.mp γ.2.1]⟩
          · obtain ⟨x, hx⟩ := exists_shiftPoint_extending (Subgraph.core_hasNoSinks H)
              (fun h0 ↦ by have := γ.2.1; rw [h0] at this; simp at this; omega) γ.2.2
            exact ⟨⟨x.prefixList n,
              by rw [(Subgraph.core H).toDirectedGraph.prefixList_eq_ofFn_edgeAt hrf_c]; simp,
              x.prefixList_isPath n⟩,
              (Ultragraph.ShiftPoint.prefixList_take _ hp).trans (by simpa only [γ.2.1] using hx)⟩
      choose padFn hpadFn using hext
      let enc : finitePaths H.toDirectedGraph n →
          TailType × finitePaths (Subgraph.core H).toDirectedGraph n := fun ⟨α, hα⟩ ↦
        let p := firstNonCore α; let hp := hsplit α hα
        let corePre : List (Subgraph.core H).edges := List.ofFn fun i : Fin p ↦
          ⟨(α[i.1]'(by rw [hα.1]; exact lt_of_lt_of_le i.2 hp.1)).1,
            hp.2.1 i.1 i.2 (by rw [hα.1]; exact lt_of_lt_of_le i.2 hp.1)⟩
        have hcorePre_path : corePre ∈ finitePaths (Subgraph.core H).toDirectedGraph p :=
          ⟨by simp [corePre], by
            rw [(Subgraph.core H).toDirectedGraph.toUltragraph_isPath_iff]; intro i hi
            simp only [corePre, List.length_ofFn] at hi; simp only [corePre, List.getElem_ofFn]
            have hstep :=
              (H.toDirectedGraph.toUltragraph_isPath_iff.mp hα.2) i (by rw [hα.1]; omega)
            exact Subtype.ext (congrArg (@Subtype.val V (· ∈ H.verts)) hstep)⟩
        ((⟨n - p, Nat.lt_succ_of_le hp.2.2⟩,
          fun j ↦ if hj : p + j.1 < α.length then some α[p + j.1] else none),
          padFn p ⟨corePre, hcorePre_path⟩ hp.1)
      have henc_inj : Function.Injective enc := by
        rintro ⟨α₁, hα₁⟩ ⟨α₂, hα₂⟩ heq
        have htail_eq := (Prod.mk.inj heq).1
        have hpad_eq := congrArg Subtype.val (Prod.mk.inj heq).2
        have hr_eq : n - firstNonCore α₁ = n - firstNonCore α₂ :=
          congrArg (fun s : TailType ↦ s.1.1) htail_eq
        have hp₁_le := (hsplit α₁ hα₁).1; have hp₂_le := (hsplit α₂ hα₂).1
        have hp_eq : firstNonCore α₁ = firstNonCore α₂ := by omega
        apply Subtype.ext
        refine List.ext_getElem (hα₁.1.trans hα₂.1.symm) fun k hk₁ hk₂ ↦ ?_
        by_cases hkp : k < firstNonCore α₁
        · have htake_eq : List.take (firstNonCore α₁) (enc ⟨α₁, hα₁⟩).2.1 =
              List.take (firstNonCore α₂) (enc ⟨α₂, hα₂⟩).2.1 := by rw [hpad_eq, hp_eq]
          rw [hpadFn (firstNonCore α₁) _ hp₁_le, hpadFn (firstNonCore α₂) _ hp₂_le] at htake_eq
          have hget := congrArg (fun l : List (Subgraph.core H).edges ↦ l[k]?) htake_eq
          have hkp₂ : k < firstNonCore α₂ := hp_eq ▸ hkp
          simp only [List.getElem?_ofFn, hkp, hkp₂, ↓reduceDIte] at hget
          have hget' : (⟨(α₁[k]'(by rw [hα₁.1]; exact lt_of_lt_of_le hkp hp₁_le)).1,
              (hsplit α₁ hα₁).2.1 k hkp (by rw [hα₁.1]; exact lt_of_lt_of_le hkp hp₁_le)⟩ :
                (Subgraph.core H).edges) =
            ⟨(α₂[k]'(by rw [hα₂.1]; exact lt_of_lt_of_le hkp₂ hp₂_le)).1,
              (hsplit α₂ hα₂).2.1 k hkp₂ (by rw [hα₂.1]; exact lt_of_lt_of_le hkp₂ hp₂_le)⟩ :=
            Option.some.inj hget
          exact Subtype.ext (congrArg (@Subtype.val E (· ∈ (Subgraph.core H).edges)) hget')
        · have hj_lt : k - firstNonCore α₁ < Vc + 1 := by
            have := (hsplit α₁ hα₁).2.2; rw [hα₁.1] at hk₁; omega
          have hv := congrFun (congrArg Prod.snd htail_eq) ⟨k - firstNonCore α₁, hj_lt⟩
          have hidx₁ : firstNonCore α₁ + (k - firstNonCore α₁) = k := by omega
          have hidx₂ : firstNonCore α₂ + (k - firstNonCore α₁) = k := by omega
          dsimp only at hv
          rw [dite_eq_left (hidx₁.symm ▸ hk₁), dite_eq_left (hidx₂.symm ▸ hk₂)] at hv
          simpa only [hidx₁, hidx₂] using Option.some.inj hv
      have : Finite (finitePaths H.toDirectedGraph n) :=
        (finite_finitePaths_of_finite H.toDirectedGraph n).to_subtype
      have : Finite (finitePaths (Subgraph.core H).toDirectedGraph n) :=
        (finite_finitePaths_of_finite (Subgraph.core H).toDirectedGraph n).to_subtype
      cases nonempty_fintype (finitePaths H.toDirectedGraph n)
      cases nonempty_fintype (finitePaths (Subgraph.core H).toDirectedGraph n)
      have hcard₁ : (finitePaths H.toDirectedGraph n).ncard =
          Fintype.card (finitePaths H.toDirectedGraph n) :=
        (Set.ncard_eq_toFinset_card' _).trans (Set.toFinset_card _)
      have hcard₂ : (finitePaths (Subgraph.core H).toDirectedGraph n).ncard =
          Fintype.card (finitePaths (Subgraph.core H).toDirectedGraph n) :=
        (Set.ncard_eq_toFinset_card' _).trans (Set.toFinset_card _)
      rw [hcard₁, hcard₂, ← Fintype.card_prod]
      exact Fintype.card_le_of_injective enc henc_inj
    have hconst_zero : Filter.limsup
        (fun n : ℕ ↦ cardLog (Fintype.card TailType : ℕ∞) / (n : ℝ≥0∞)) Filter.atTop = 0 := by
      have hc' : cardLog (Fintype.card TailType : ℕ∞) ≠ ⊤ := by simp
      exact (by simpa only [div_eq_mul_inv, mul_zero] using
        ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hc') :
        Tendsto (fun n : ℕ ↦ cardLog (Fintype.card TailType : ℕ∞) / (n : ℝ≥0∞))
          atTop (𝓝 0)).limsup_eq
    rw [Subgraph.subgraphTopologicalEntropy_def, Subgraph.coreShiftMap_def,
      topologicalEntropy_eq_limsup_finitePaths (Subgraph.core_hasNoSinks H)
        (Subgraph.core_isFinite H hH).toDirectedGraph_isFinite]
    calc Filter.limsup
          (fun n : ℕ ↦ cardLog ((finitePaths H.toDirectedGraph n).ncard : ℕ∞) / (n : ℝ≥0∞))
          Filter.atTop
        ≤ Filter.limsup (fun n : ℕ ↦
            cardLog (Fintype.card TailType : ℕ∞) / (n : ℝ≥0∞) +
              cardLog ((finitePaths (Subgraph.core H).toDirectedGraph n).ncard : ℕ∞) /
                (n : ℝ≥0∞))
            Filter.atTop := by
          refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
          have hm := (cardLog_mono (by exact_mod_cast hbound n :
            ((finitePaths H.toDirectedGraph n).ncard : ℕ∞) ≤
              (Fintype.card TailType : ℕ∞) *
                ((finitePaths (Subgraph.core H).toDirectedGraph n).ncard : ℕ∞))).trans
            (cardLog_mul_le _ _)
          exact (ENNReal.div_le_div_right hm _).trans_eq ENNReal.add_div
      _ ≤ Filter.limsup (fun n : ℕ ↦ cardLog (Fintype.card TailType : ℕ∞) / (n : ℝ≥0∞))
            Filter.atTop +
          Filter.limsup (fun n : ℕ ↦
            cardLog ((finitePaths (Subgraph.core H).toDirectedGraph n).ncard : ℕ∞) / (n : ℝ≥0∞))
            Filter.atTop := limsup_add_le_ennreal _ _
      _ = Filter.limsup (fun n : ℕ ↦
            cardLog ((finitePaths (Subgraph.core H).toDirectedGraph n).ncard : ℕ∞) / (n : ℝ≥0∞))
            Filter.atTop := by rw [hconst_zero, zero_add]

/-- Every finite path in `Subgraph.core H` induces a distinct cylinder on a compact subset `K`
of `G.toUltragraph.ShiftPoint`, proving
`Subgraph.subgraphTopologicalEntropy H hH ≤ DR.topologicalEntropy S`. -/
private lemma coreTopologicalEntropy_le {G : DirectedGraph V E} (hns : G.HasNoSinks)
    (hrf : G.IsRowFinite) (H : G.Subgraph) (hH : H.IsFinite) :
    Subgraph.subgraphTopologicalEntropy H hH ≤
      DR.topologicalEntropy (G.toUltragraph.shiftMap (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hrf)) := by
  classical
  let hrf_c := (Subgraph.core_isFinite H hH).toDirectedGraph_isFinite.isRowFinite
  have : Finite (Subgraph.core H).edges := (Subgraph.core_isFinite H hH).2.to_subtype
  by_cases hcore_empty : IsEmpty (Subgraph.core H).edges
  · rw [Subgraph.subgraphTopologicalEntropy_def, Subgraph.coreShiftMap_def,
      topologicalEntropy_eq_limsup_finitePaths (Subgraph.core_hasNoSinks H)
        (Subgraph.core_isFinite H hH).toDirectedGraph_isFinite]
    have hzero : (fun n : ℕ ↦
        cardLog ((finitePaths (Subgraph.core H).toDirectedGraph n).ncard : ℕ∞) /
          (n : ℝ≥0∞)) =ᶠ[atTop]
        fun _ ↦ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hemp : finitePaths (Subgraph.core H).toDirectedGraph n = ∅ := by
        ext α; simp only [mem_finitePaths_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hlen _ ↦ hcore_empty.false (α[0]'(by omega))
      rw [hemp, Set.ncard_empty, Nat.cast_zero, cardLog_zero, ENNReal.zero_div]
    rw [Filter.limsup_congr hzero, limsup_const]; exact zero_le
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.stdEdgeMetricSpace hrf
  let S_G := G.toUltragraph.shiftMap (G.hasNoSinks_iff_toUltragraph.mp hns)
    (satisfiesRFUM_of_isRowFinite hrf)
  have hiterDom_G : ∀ r : ℕ, S_G.iterDom r = Set.univ :=
    G.shiftMap_iterDom_eq_univ_of_isRowFinite (G.hasNoSinks_iff_toUltragraph.mp hns) hrf
  have : CompactSpace (Subgraph.core H).toDirectedGraph.toUltragraph.ShiftPoint :=
    (Subgraph.core H).toDirectedGraph.compactSpace_of_isFinite
      (Subgraph.core_isFinite H hH).toDirectedGraph_isFinite
  let ι : (Subgraph.core H).toDirectedGraph.toUltragraph.ShiftPoint →
      G.toUltragraph.ShiftPoint :=
    fun x ↦ .inf ⟨fun i ↦ ((Subgraph.core H).toDirectedGraph.edgeAt hrf_c x i).1, fun i ↦ by
      rw [G.toUltragraph_source, G.toUltragraph_range, mem_singleton_iff]
      exact congrArg Subtype.val ((Subgraph.core H).toDirectedGraph.edgeAt_step hrf_c x i)⟩
  have hι_edge : ∀ x i,
      G.edgeAt hrf (ι x) i = ((Subgraph.core H).toDirectedGraph.edgeAt hrf_c x i).1 :=
    fun _ _ ↦ rfl
  have hι_cont : Continuous ι := by
    refine (G.isTopologicalBasis_edgeCylinder hrf).continuous_iff.mpr ?_
    rintro _ ⟨β, _, _, rfl⟩
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    let βc : List (Subgraph.core H).edges :=
      List.ofFn fun j : Fin β.length ↦ (Subgraph.core H).toDirectedGraph.edgeAt hrf_c x j
    refine ⟨(Subgraph.core H).toDirectedGraph.edgeCylinder βc, fun y hy ↦ ?_,
      (Subgraph.core H).toDirectedGraph.isOpen_edgeCylinder βc, by
        rw [mem_edgeCylinder, List.length_ofFn,
          (Subgraph.core H).toDirectedGraph.prefixList_eq_ofFn_edgeAt hrf_c]⟩
    have hx' : ι x ∈ G.edgeCylinder β := hx
    change ι y ∈ G.edgeCylinder β
    rw [G.mem_edgeCylinder_iff_edgeAt hrf] at hx' ⊢
    intro j hj
    have hyj := ((Subgraph.core H).toDirectedGraph.mem_edgeCylinder_iff_edgeAt hrf_c).mp hy j
      (by simp [βc, hj])
    simp only [βc, List.getElem_ofFn] at hyj
    rw [hι_edge, hyj, ← hι_edge]; exact hx' j hj
  let K_H : Set G.toUltragraph.ShiftPoint := Set.range ι
  have hK_comp : IsCompact K_H := isCompact_range hι_cont
  obtain ⟨α, _, hα_cov, hα_diam⟩ :=
    exists_finite_isOpenCover_coverDiam_le hK_comp (by norm_num : (0 : ℝ) < (1 / 4 : ℝ) / 2)
  rw [Subgraph.subgraphTopologicalEntropy_def, Subgraph.coreShiftMap_def,
    topologicalEntropy_eq_limsup_finitePaths (Subgraph.core_hasNoSinks H)
      (Subgraph.core_isFinite H hH).toDirectedGraph_isFinite]
  refine (?_ : Filter.limsup
      (fun n : ℕ ↦
        cardLog ((finitePaths (Subgraph.core H).toDirectedGraph n).ncard : ℕ∞) / (n : ℝ≥0∞))
      Filter.atTop ≤ DR.coverEntropyRel S_G α K_H).trans
    ((le_iSup₂_of_le α hα_cov le_rfl :
      DR.coverEntropyRel S_G α K_H ≤ DR.topologicalCompactEntropy S_G K_H).trans
      (le_iSup₂_of_le K_H hK_comp le_rfl))
  rw [DR.coverEntropyRel_def S_G]
  refine limsup_div_le_of_add_le 1 fun n _ ↦ ?_
  rw [coverEntropyH_eq_cardLog]
  refine cardLog_mono ?_
  rcases eq_top_or_lt_top
      (Dynamics.subcoverMincard (DR.dynSubset S_G K_H n) (DR.dynCover S_G α n)) with htop | hlt
  · exact htop ▸ le_top
  obtain ⟨Gcov, hG_sub, hG_cov, hG_card⟩ :=
    (Dynamics.subcoverMincard_finite_iff (DR.dynSubset S_G K_H n) (DR.dynCover S_G α n)).mp hlt
  have hp_fin := finite_finitePaths_of_finite (Subgraph.core H).toDirectedGraph (n + 1)
  choose x_ext hx_ext using fun ξ : finitePaths (Subgraph.core H).toDirectedGraph (n + 1) ↦
    exists_shiftPoint_extending (Subgraph.core_hasNoSinks H)
      (fun h0 ↦ by have := ξ.2.1; rw [h0] at this; simp at this) ξ.2.2
  have hι_in_dyn : ∀ z : (Subgraph.core H).toDirectedGraph.toUltragraph.ShiftPoint,
      ι z ∈ DR.dynSubset S_G K_H n := fun z ↦
    (DR.mem_dynSubset_iff S_G).mpr fun k ↦ by
      rw [DeaconuRenaultMap.mem_iterPreimage, hiterDom_G]
      refine ⟨mem_univ _, (Subgraph.coreShiftMap H hH).toFun^[k.1] z, G.edgeAt_ext hrf fun j ↦ ?_⟩
      change G.edgeAt hrf (ι ((Subgraph.core H).toDirectedGraph.toUltragraph.shiftFun^[k.1] z)) j =
        G.edgeAt hrf (G.toUltragraph.shiftFun^[k.1] (ι z)) j
      rw [hι_edge, edgeAt_iterate_shift hrf_c, edgeAt_iterate_shift hrf, hι_edge]
  choose fcov hfcov_mem hfcov_in using
    fun ξ : finitePaths (Subgraph.core H).toDirectedGraph (n + 1) ↦
      mem_iUnion₂.mp (hG_cov (hι_in_dyn (x_ext ξ)))
  have hinj : Function.Injective (fun ξ : finitePaths (Subgraph.core H).toDirectedGraph (n + 1) ↦
      (⟨fcov ξ, hfcov_mem ξ⟩ : Gcov)) := by
    intro ξ₁ ξ₂ heq
    have hfeq : fcov ξ₁ = fcov ξ₂ := congrArg Subtype.val heq
    obtain ⟨C, hCα, hC_eq⟩ := (DR.mem_dynCover_iff S_G).mp (hG_sub (hfcov_mem ξ₁))
    have hx₁C : ι (x_ext ξ₁) ∈ ⋂ k : Fin (n + 1), S_G.iterPreimage k.1 (C k) :=
      hC_eq ▸ hfcov_in ξ₁
    have hx₂C : ι (x_ext ξ₂) ∈ ⋂ k : Fin (n + 1), S_G.iterPreimage k.1 (C k) := by
      rw [← hC_eq, hfeq]; exact hfcov_in ξ₂
    apply Subtype.ext; refine List.ext_getElem (ξ₁.2.1.trans ξ₂.2.1.symm) fun k hk₁ hk₂ ↦ ?_
    have hk_fin : k < n + 1 := ξ₁.2.1 ▸ hk₁
    have hed : edist (S_G.toFun^[k] (ι (x_ext ξ₁))) (S_G.toFun^[k] (ι (x_ext ξ₂))) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) / 2) :=
      (Metric.edist_le_ediam_of_mem
        (S_G.mem_iterPreimage.mp (mem_iInter.mp hx₁C ⟨k, hk_fin⟩)).2
        (S_G.mem_iterPreimage.mp (mem_iInter.mp hx₂C ⟨k, hk_fin⟩)).2).trans
        ((ediam_le_coverDiam (hCα ⟨k, hk_fin⟩)).trans hα_diam)
    rw [edist_dist] at hed
    have hd : G.stdEdgeDist (G.toUltragraph.shiftFun^[k] (ι (x_ext ξ₁)))
        (G.toUltragraph.shiftFun^[k] (ι (x_ext ξ₂))) ≤ (1 / 4 : ℝ) / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hed
    have hpre1 := (stdEdgeDist_lt_pow_iff hrf 1).mp (lt_of_le_of_lt hd (by norm_num))
    have hedge0 := (prefixList_eq_iff_forall_edgeAt hrf 1).mp hpre1.symm 0 (by omega)
    rw [edgeAt_iterate_shift hrf, edgeAt_iterate_shift hrf, Nat.zero_add,
      hι_edge, hι_edge] at hedge0
    have he1 := ((Subgraph.core H).toDirectedGraph.mem_edgeCylinder_iff_edgeAt hrf_c).mp
      (by rw [mem_edgeCylinder, ξ₁.2.1]; simpa only [ξ₁.2.1] using hx_ext ξ₁) k hk₁
    have he2 := ((Subgraph.core H).toDirectedGraph.mem_edgeCylinder_iff_edgeAt hrf_c).mp
      (by rw [mem_edgeCylinder, ξ₂.2.1]; simpa only [ξ₂.2.1] using hx_ext ξ₂) k hk₂
    exact he1.symm.trans ((Subtype.ext hedge0).trans he2)
  have : Finite (finitePaths (Subgraph.core H).toDirectedGraph (n + 1)) := hp_fin.to_subtype
  cases nonempty_fintype (finitePaths (Subgraph.core H).toDirectedGraph (n + 1))
  rw [show ((finitePaths (Subgraph.core H).toDirectedGraph (n + 1)).ncard : ℕ∞) =
      (Fintype.card (finitePaths (Subgraph.core H).toDirectedGraph (n + 1)) : ℕ∞) by
        congr 1; exact (Set.ncard_eq_toFinset_card' _).trans (Set.toFinset_card _),
    ← hG_card, show (Gcov.card : ℕ∞) = (Fintype.card Gcov : ℕ∞) by
      congr 1; exact (Fintype.card_coe Gcov).symm]
  exact WithTop.coe_le_coe.mpr (Fintype.card_le_of_injective _ hinj)

/-- In a row-finite graph `G`, for any finite vertex set `S₀ : Set V` and length `M : ℕ`, the set
of paths of length `M` starting at a vertex in `S₀` (or `{[]}` when `M = 0`) is finite. -/
private lemma finite_paths_from_finset {G : DirectedGraph V E} (hrf : G.IsRowFinite)
    (S₀ : Set V) (hS₀ : S₀.Finite) :
    ∀ M : ℕ, {α : List E | α.length = M ∧ G.toUltragraph.IsPath α ∧
      ∀ hne : α ≠ [], G.source (α.head hne) ∈ S₀}.Finite
  | 0 => (Set.finite_singleton []).subset fun α ⟨h0, _⟩ ↦ List.length_eq_zero_iff.mp h0
  | 1 => ((hS₀.biUnion fun v _ ↦ hrf v).image fun e ↦ [e]).subset fun α ⟨h1, _, hsrc⟩ ↦ by
    cases α with
    | nil => simp at h1
    | cons e tl =>
      have htl : tl = [] := List.length_eq_zero_iff.mp (by simpa using h1)
      subst htl
      exact ⟨e, mem_biUnion (hsrc (List.cons_ne_nil e [])) rfl, rfl⟩
  | M + 2 => by
    have ih := finite_paths_from_finset hrf S₀ hS₀ (M + 1)
    refine (ih.biUnion (t := fun α ↦
      if hne : α ≠ [] then (fun e ↦ α ++ [e]) '' {e : E | G.source e = G.range (α.getLast hne)}
      else ∅) fun α _ ↦ by
        split_ifs with hne
        · exact (hrf (G.range (α.getLast hne))).image _
        · exact Set.finite_empty
      ).subset fun γ ⟨hlen, hpath, hsrc⟩ ↦ ?_
    let α := γ.take (M + 1)
    have hα_len : α.length = M + 1 := by simp [α, hlen]
    have hα_ne : α ≠ [] := fun h0 ↦ by rw [h0] at hα_len; simp at hα_len
    have hγ_ne : γ ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
    refine mem_biUnion (x := α) ⟨hα_len, by
      rw [G.toUltragraph_isPath_iff] at hpath ⊢
      intro i hi; simp only [α, List.getElem_take]; exact hpath i (by rw [hα_len] at hi; omega),
      fun hne ↦ by
        have : α.head hne = γ.head hγ_ne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [α]
        exact this ▸ hsrc hγ_ne⟩ ?_
    rw [dite_eq_left hα_ne]
    refine ⟨γ[M + 1]'(by omega), ?_, List.ext_getElem (by simp [hα_len, hlen]) fun i hi₁ _ ↦ ?_⟩
    · rw [List.getLast_eq_getElem, show α[α.length - 1] = γ[M]'(by omega) by simp [hα_len, α]]
      exact (G.toUltragraph_isPath_iff.mp hpath) M (by omega)
    · by_cases hi : i < M + 1
      · rw [List.getElem_append_left (by omega)]; simp [α]
      · have hieq : i = M + 1 := by simp [hα_len] at hi₁; omega
        subst hieq
        simp [List.getElem_append_right (by omega : α.length ≤ M + 1), hα_len]

/-- **Finite subgraph supremum theorem**: for any row-finite directed graph `G` without sinks, the
open-cover topological entropy of the Deaconu–Renault shift system `(X, σ)` equals the supremum of
`Subgraph.subgraphTopologicalEntropy H hH` over all finite subgraphs `H` of `G`. -/
theorem topologicalEntropy_eq_iSup_subgraph {G : DirectedGraph V E}
    (hns : G.HasNoSinks) (hrf : G.IsRowFinite) :
    DR.topologicalEntropy (G.toUltragraph.shiftMap (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hrf)) =
      ⨆ (H : G.Subgraph) (hH : H.IsFinite), Subgraph.subgraphTopologicalEntropy H hH := by
  classical
  let S := G.toUltragraph.shiftMap (G.hasNoSinks_iff_toUltragraph.mp hns)
    (satisfiesRFUM_of_isRowFinite hrf)
  have hiterDom : ∀ r : ℕ, S.iterDom r = Set.univ :=
    G.shiftMap_iterDom_eq_univ_of_isRowFinite (G.hasNoSinks_iff_toUltragraph.mp hns) hrf
  refine le_antisymm (iSup₂_le fun K hK ↦ ?_)
    (iSup₂_le fun H hH ↦ coreTopologicalEntropy_le hns hrf H hH)
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp only [DR.topologicalCompactEntropy_def]
    refine iSup₂_le fun α _ ↦ ?_
    have hzero : (fun n : ℕ ↦ coverEntropyH (DR.dynCover S α n) (DR.dynSubset S ∅ n) /
        (n : ℝ≥0∞)) = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [DR.coverEntropyRel_eq_lim S (by rw [hzero]; exact tendsto_const_nhds)]
    exact zero_le
  refine iSup₂_le fun α hα ↦ ?_
  have hpt_cyl : ∀ x ∈ K, ∃ β : List E, β ≠ [] ∧ G.toUltragraph.IsPath β ∧
      x ∈ G.edgeCylinder β ∧ ∃ A ∈ α, G.edgeCylinder β ⊆ A := fun x hxK ↦ by
    obtain ⟨A, hAα, hxA⟩ := mem_sUnion.mp (hα.2 hxK)
    obtain ⟨_, ⟨β, hne, hpath, rfl⟩, hxU, hUA⟩ :=
      (G.isTopologicalBasis_edgeCylinder hrf).isOpen_iff.mp (hα.1 A hAα) x hxA
    exact ⟨β, hne, hpath, hxU, A, hAα, hUA⟩
  choose βx hβ_ne _ hx_β hβ_inA using hpt_cyl
  let βx_total : G.toUltragraph.ShiftPoint → List E := fun x ↦ if hx : x ∈ K then βx x hx else []
  obtain ⟨t, htK, htfin, hK_sub_t⟩ := hK.elim_finite_subcover_image
    (c := fun x ↦ G.edgeCylinder (βx_total x))
    (fun x _ ↦ G.isOpen_edgeCylinder (βx_total x)) fun x hx ↦
      mem_biUnion hx (by simpa [βx_total, hx] using hx_β x hx)
  let tFin : Finset G.toUltragraph.ShiftPoint := htfin.toFinset
  let M : ℕ := max 1 (tFin.sup fun x ↦ (βx_total x).length)
  let S₀ : Set V :=
    (fun x : G.toUltragraph.ShiftPoint ↦ G.source (G.edgeAt hrf x 0)) '' (tFin : Set _)
  have hPM_fin : {ξ : List E | ξ.length = M ∧ G.toUltragraph.IsPath ξ ∧
      (∀ hne : ξ ≠ [], G.source (ξ.head hne) ∈ S₀) ∧ ∃ A ∈ α, G.edgeCylinder ξ ⊆ A}.Finite :=
    (finite_paths_from_finset hrf S₀ (tFin.finite_toSet.image _) M).subset
      fun _ ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩
  let F_words : Finset (List E) := hPM_fin.toFinset
  let F_edges : Finset E := F_words.biUnion List.toFinset
  let H : G.Subgraph := DirectedGraph.Subgraph.ofFinset G F_edges
  have hH_fin : H.IsFinite := DirectedGraph.Subgraph.ofFinset_isFinite G F_edges
  refine le_iSup₂_of_le H hH_fin ?_
  let γ_cov : Set (Set G.toUltragraph.ShiftPoint) := (fun ξ ↦ G.edgeCylinder ξ) '' (F_words : Set _)
  have hK_in_γ : ∀ x ∈ K, x.prefixList M ∈ F_words := fun x hxK ↦ by
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (hK_sub_t hxK)
    have hcK : c ∈ K := htK hct
    have hxc' : x ∈ G.edgeCylinder (βx c hcK) := by simpa [βx_total, hcK] using hxc
    have hlen_le : (βx c hcK).length ≤ M := le_trans (by
      simpa [βx_total, hcK] using Finset.le_sup (f := fun z ↦ (βx_total z).length)
        (htfin.mem_toFinset.mpr hct)) (le_max_right _ _)
    obtain ⟨A, hAα, hsubA⟩ := hβ_inA c hcK
    refine hPM_fin.mem_toFinset.mpr ⟨by rw [G.prefixList_eq_ofFn_edgeAt hrf]; simp,
      x.prefixList_isPath M, fun hne ↦ ?_, A, hAα, fun y hy ↦ hsubA ?_⟩
    · have h0_eq : (x.prefixList M).head hne = G.edgeAt hrf x 0 := by
        rw [List.head_eq_getElem_zero]; simp [G.prefixList_eq_ofFn_edgeAt hrf]
      have hpos_β : 0 < (βx c hcK).length := List.length_pos_of_ne_nil (hβ_ne c hcK)
      have hx0_c0 : G.edgeAt hrf x 0 = G.edgeAt hrf c 0 :=
        ((G.mem_edgeCylinder_iff_edgeAt hrf).mp hxc' 0 hpos_β).trans
          ((G.mem_edgeCylinder_iff_edgeAt hrf).mp (hx_β c hcK) 0 hpos_β).symm
      exact h0_eq ▸ hx0_c0 ▸ ⟨c, htfin.mem_toFinset.mpr hct, rfl⟩
    · rw [G.mem_edgeCylinder] at hy ⊢
      rw [show (x.prefixList M).length = M by rw [G.prefixList_eq_ofFn_edgeAt hrf]; simp] at hy
      rw [← Ultragraph.ShiftPoint.prefixList_take y hlen_le, hy,
        Ultragraph.ShiftPoint.prefixList_take x hlen_le, (G.mem_edgeCylinder).mp hxc']
  have hcard_le : ∀ n : ℕ, Dynamics.subcoverMincard (DR.dynSubset S K n) (DR.dynCover S α n) ≤
      ((finitePaths H.toDirectedGraph (n + M)).ncard : ℕ∞) := fun n ↦ by
    have href_n :
        Dynamics.IsCoverRefinement (DR.dynCover S γ_cov n) (DR.dynCover S α n) := fun U hU ↦ by
      obtain ⟨W, hW, rfl⟩ := (DR.mem_dynCover_iff S).mp hU
      have hγ_ref : Dynamics.IsCoverRefinement γ_cov α := by
        rintro _ ⟨ξ, hξF, rfl⟩; obtain ⟨_, _, _, A, hAα, hsubA⟩ := hPM_fin.mem_toFinset.mp hξF
        exact ⟨A, hAα, hsubA⟩
      choose A hAα hWA using fun k : Fin (n + 1) ↦ hγ_ref (W k) (hW k)
      exact ⟨⋂ k : Fin (n + 1), S.iterPreimage k.1 (A k), (DR.mem_dynCover_iff S).mpr ⟨A, hAα, rfl⟩,
        fun x hx ↦ mem_iInter.mpr fun k ↦ S.iterPreimage_mono k.1 (hWA k) (mem_iInter.mp hx k)⟩
    refine (href_n.subcoverMincard_le _).trans ?_
    have hx_word : ∀ x ∈ DR.dynSubset S K n,
        (∀ j < n + M, G.edgeAt hrf x j ∈ H.edges) ∧
        (⋂ k : Fin (n + 1), S.iterPreimage k.1
          (G.edgeCylinder ((S.toFun^[k.1] x).prefixList M))) ∈ DR.dynCover S γ_cov n :=
      fun x hxK ↦ by
        have hk_F : ∀ k : Fin (n + 1), (S.toFun^[k.1] x).prefixList M ∈ F_words := fun k ↦
          hK_in_γ _ ((DR.mem_dynSubset_iff S).mp hxK k).2
        refine ⟨fun j hj ↦ ?_, (DR.mem_dynCover_iff S).mpr
          ⟨fun k ↦ G.edgeCylinder ((S.toFun^[k.1] x).prefixList M),
            fun k ↦ ⟨_, hk_F k, rfl⟩, rfl⟩⟩
        let k₀ : ℕ := min j n
        have hedge_in_pre : G.edgeAt hrf (S.toFun^[k₀] x) (j - k₀) ∈
            ((S.toFun^[k₀] x).prefixList M).toFinset := by
          rw [List.mem_toFinset, G.prefixList_eq_ofFn_edgeAt hrf]
          exact List.mem_ofFn.mpr ⟨⟨j - k₀, by omega⟩, rfl⟩
        have hshift_eq : G.edgeAt hrf (S.toFun^[k₀] x) (j - k₀) = G.edgeAt hrf x j := by
          change G.edgeAt hrf (G.toUltragraph.shiftFun^[k₀] x) (j - k₀) = G.edgeAt hrf x j
          rw [edgeAt_iterate_shift hrf, show j - k₀ + k₀ = j by omega]
        exact hshift_eq ▸ Finset.mem_biUnion.mpr ⟨_, hk_F ⟨k₀, by omega⟩, hedge_in_pre⟩
    have : Finite H.edges := hH_fin.2.to_subtype
    let hp_fin := finite_finitePaths_of_finite H.toDirectedGraph (n + M)
    let PFin := hp_fin.toFinset
    let toSet : List H.edges → Set G.toUltragraph.ShiftPoint := fun ξ ↦
      if h : ∃ x ∈ DR.dynSubset S K n, x.prefixList (n + M) = ξ.map Subtype.val then
        ⋂ k : Fin (n + 1), S.iterPreimage k.1
          (G.edgeCylinder ((S.toFun^[k.1] (Classical.choose h)).prefixList M))
      else ∅
    let Gcov : Finset (Set G.toUltragraph.ShiftPoint) :=
      (PFin.filter fun ξ ↦
        ∃ x ∈ DR.dynSubset S K n, x.prefixList (n + M) = ξ.map Subtype.val).image toSet
    have hG_sub : (Gcov : Set (Set G.toUltragraph.ShiftPoint)) ⊆ DR.dynCover S γ_cov n := by
      intro U hU; rcases Finset.mem_image.mp hU with ⟨ξ, hξ, rfl⟩
      have hex := (Finset.mem_filter.mp hξ).2; dsimp only [toSet]; rw [dite_eq_left hex]
      exact (hx_word (Classical.choose hex) (Classical.choose_spec hex).1).2
    have hG_cov : DR.dynSubset S K n ⊆ ⋃ U ∈ Gcov, U := fun y hyK ↦ by
      let ξH : List H.edges := List.ofFn fun j : Fin (n + M) ↦
        ⟨G.edgeAt hrf y j.1, (hx_word y hyK).1 j.1 j.2⟩
      have hξH_mem : ξH ∈ PFin := hp_fin.mem_toFinset.mpr ⟨by simp [ξH], by
        rw [H.toDirectedGraph.toUltragraph_isPath_iff]; intro j hj
        simp only [ξH, List.length_ofFn] at hj; simp only [ξH, List.getElem_ofFn]
        exact Subtype.ext (G.edgeAt_step hrf y j)⟩
      have hy_map : y.prefixList (n + M) = ξH.map Subtype.val := by
        rw [G.prefixList_eq_ofFn_edgeAt hrf]
        exact List.ext_getElem (by simp [ξH]) fun j _ _ ↦ by simp [ξH]
      have hex : ∃ x ∈ DR.dynSubset S K n, x.prefixList (n + M) = ξH.map Subtype.val :=
        ⟨y, hyK, hy_map⟩
      refine mem_iUnion₂.mpr ⟨toSet ξH,
        Finset.mem_image_of_mem toSet (Finset.mem_filter.mpr ⟨hξH_mem, hex⟩), ?_⟩
      dsimp only [toSet]; rw [dite_eq_left hex]
      have hxy_pre : y.prefixList (n + M) = (Classical.choose hex).prefixList (n + M) :=
        hy_map.trans (Classical.choose_spec hex).2.symm
      refine mem_iInter.mpr fun k ↦ ?_
      rw [DeaconuRenaultMap.mem_iterPreimage, hiterDom]
      refine ⟨mem_univ _, ?_⟩
      rw [mem_edgeCylinder, show ((S.toFun^[k.1] _).prefixList M).length = M by
        rw [G.prefixList_eq_ofFn_edgeAt hrf]; simp, prefixList_eq_iff_forall_edgeAt hrf]
      intro r hr
      change G.edgeAt hrf (G.toUltragraph.shiftFun^[k.1] y) r =
        G.edgeAt hrf (G.toUltragraph.shiftFun^[k.1] (Classical.choose hex)) r
      rw [edgeAt_iterate_shift hrf, edgeAt_iterate_shift hrf]
      exact (prefixList_eq_iff_forall_edgeAt hrf (n + M)).mp hxy_pre (r + k.1) (by omega)
    exact (Dynamics.subcoverMincard_le_card hG_sub hG_cov).trans
      ((WithTop.coe_le_coe.mpr (Finset.card_image_le.trans (Finset.card_filter_le _ _))).trans
        (le_of_eq (by
          change ((hp_fin.toFinset.card : ℕ) : ℕ∞) = _
          rw [Set.ncard_eq_toFinset_card _ hp_fin])))
  rw [DR.coverEntropyRel_def S]
  exact (limsup_div_le_of_le_add M fun n _ ↦ by
    rw [coverEntropyH_eq_cardLog]; exact cardLog_mono (hcard_le n)).trans
    (limsup_finitePaths_le_subgraphTopologicalEntropy H hH_fin)

/-- **Sink-subgraph counterexample**: on a finite directed graph `G` without sinks (`Bool` vertices,
`Fin 3` edges `0 : false → false`, `1 : false → true`, `2 : true → true`), the finite subgraph `H`
retaining vertices `{false, true}` and edges `{0, 1}` has `true` as a sink:
1. `[1]` is a valid path of length `1` in `H` whose cylinder in `G` is nonempty (`0 ↦ 1` followed
   by `2^∞`), while its cylinder in the one-sided edge shift `X_H` of `H` is empty;
2. the minimal subcover cardinality of `K = C_[0] ∪ C_[1]` in `G` by `{C_[0], C_[1]}` is `2`,
   whereas the minimal subcover cardinality of `X_H = {0^∞}` by `{D_[0], D_[1]}` is `1 ≠ 2`. -/
theorem sinkSubgraph_counterexample :
    ∃ (G : DirectedGraph Bool (Fin 3)) (H : G.Subgraph) (e0 e1 : H.edges),
      G.IsRowFinite ∧ G.HasNoSinks ∧ H.IsFinite ∧
      e0.1 = 0 ∧ e1.1 = 1 ∧
      (G.edgeCylinder [e1.1]).Nonempty ∧
      (∀ γ : H.toDirectedGraph.toUltragraph.InfPath, γ.1 0 ≠ e1) ∧
      Dynamics.subcoverMincard
        (G.edgeCylinder [(0 : Fin 3)] ∪ G.edgeCylinder [(1 : Fin 3)])
        {G.edgeCylinder [(0 : Fin 3)], G.edgeCylinder [(1 : Fin 3)]} = 2 ∧
      Dynamics.subcoverMincard
        (Set.univ : Set H.toDirectedGraph.toUltragraph.InfPath)
        ({{γ | γ.1 0 = e0}, {γ | γ.1 0 = e1}} :
          Set (Set H.toDirectedGraph.toUltragraph.InfPath)) = 1 := by
  let G : DirectedGraph Bool (Fin 3) :=
    { source := ![false, false, true], range := ![false, true, true] }
  have hfinG : G.IsFinite := ⟨inferInstance, inferInstance⟩
  have hns : G.HasNoSinks := fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]
  let H : G.Subgraph :=
    { verts := Set.univ, edges := {(0 : Fin 3), (1 : Fin 3)}
      source_mem := fun _ ↦ trivial, range_mem := fun _ ↦ trivial }
  have hH : H.IsFinite := ⟨Set.finite_univ, (Set.finite_singleton _).insert _⟩
  let e0 : H.edges := ⟨0, Or.inl rfl⟩; let e1 : H.edges := ⟨1, Or.inr (mem_singleton _)⟩
  have hno_e1 : ∀ γ : H.toDirectedGraph.toUltragraph.InfPath, γ.1 0 ≠ e1 := fun γ hγ0 ↦ by
    have hsrc : G.source (γ.1 1).1 = true := by
      have hval := congrArg Subtype.val (mem_singleton_iff.mp (γ.2 0))
      rwa [hγ0] at hval
    rcases (γ.1 1).2 with h0 | h1
    · rw [h0] at hsrc; simp [G] at hsrc
    · rw [mem_singleton_iff.mp h1] at hsrc; simp [G] at hsrc
  refine ⟨G, H, e0, e1, hfinG.isRowFinite, hns, hH, rfl, rfl,
    ⟨.inf ⟨fun i ↦ if i = 0 then 1 else 2, fun i ↦ by
      rw [G.toUltragraph_source, G.toUltragraph_range, mem_singleton_iff]; cases i <;> rfl⟩, rfl⟩,
    hno_e1, ?_, ?_⟩
  · let x0 : G.toUltragraph.ShiftPoint := .inf ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
    let x1 : G.toUltragraph.ShiftPoint := .inf ⟨fun i ↦ if i = 0 then 1 else 2,
      fun i ↦ by cases i <;> rfl⟩
    have hx0_not1 : x0 ∉ G.edgeCylinder [1] := by rw [mem_edgeCylinder]; decide
    have hx1_not0 : x1 ∉ G.edgeCylinder [0] := by rw [mem_edgeCylinder]; decide
    refine le_antisymm ?_ (le_iInf fun Gf ↦ le_iInf fun hGf_sub ↦ le_iInf fun hGf_cov ↦ ?_)
    · refine (Dynamics.subcoverMincard_le_card (G := {G.edgeCylinder [0], G.edgeCylinder [1]})
        (fun A hA ↦ (Finset.mem_insert.mp hA).elim Or.inl
          fun h ↦ Or.inr (Finset.mem_singleton.mp h)) fun x hx ↦ ?_).trans
        (WithTop.coe_le_coe.mpr (Finset.card_insert_le _ _))
      rcases hx with hx | hx
      · exact mem_iUnion₂.mpr ⟨G.edgeCylinder [0], Finset.mem_insert_self _ _, hx⟩
      · exact mem_iUnion₂.mpr ⟨G.edgeCylinder [1],
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hx⟩
    · obtain ⟨A0, hA0_G, hx0_A0⟩ := mem_iUnion₂.mp (hGf_cov (Or.inl (rfl : x0 ∈ _)))
      obtain ⟨A1, hA1_G, hx1_A1⟩ := mem_iUnion₂.mp (hGf_cov (Or.inr (rfl : x1 ∈ _)))
      have hA0_eq : A0 = G.edgeCylinder [0] := (hGf_sub hA0_G).elim id
        fun h ↦ absurd (mem_singleton_iff.mp h ▸ hx0_A0) hx0_not1
      have hA1_eq : A1 = G.edgeCylinder [1] := (hGf_sub hA1_G).elim
        (fun h ↦ absurd (h ▸ hx1_A1) hx1_not0) mem_singleton_iff.mp
      exact WithTop.coe_le_coe.mpr (Finset.one_lt_card_iff.mpr
        ⟨A0, A1, hA0_G, hA1_G, fun h ↦ hx0_not1 (hA1_eq ▸ h ▸ hx0_A0)⟩)
  · have hcov1 : (Set.univ : Set H.toDirectedGraph.toUltragraph.InfPath) ⊆
        {γ | γ.1 0 = e0} := fun γ _ ↦
      (γ.1 0).2.elim (fun h0 ↦ Subtype.ext h0) fun h1 ↦
        absurd (Subtype.ext (mem_singleton_iff.mp h1)) (hno_e1 γ)
    exact le_antisymm ((Dynamics.subcoverMincard_le_card (G := {{γ | γ.1 0 = e0}})
        (fun A hA ↦ Finset.mem_singleton.mp hA ▸ Or.inl rfl)
        (fun γ hγ ↦ mem_iUnion₂.mpr ⟨_, Finset.mem_singleton_self _, hcov1 hγ⟩)).trans_eq (by simp))
      (Dynamics.one_le_subcoverMincard_iff.mpr ⟨⟨fun _ ↦ e0, fun _ ↦ rfl⟩, mem_univ _⟩)

end SubgraphSupremum

end GraphShift

end Papers.arxiv_2301_09238
