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
# Metric and Topological Entropy of Row-Finite Directed Graphs

This module formalizes the first half of Section 7.3 (`\subsection{The entropy of a row-finite
graph.}`) of `arXiv:2301.09238`, establishing uniform-continuity and entropy comparisons between
the ultragraph cylinder metric, the standard edge-shift ultrametric, and the Gurevich metric on
row-finite, locally finite, and finite directed graphs without sinks:

1. **Standard edge-shift ultrametric comparison**: for any row-finite directed graph without sinks,
   the ultragraph metric is uniformly continuous with respect to the standard edge-shift
   ultrametric, and the two metrics are uniformly equivalent (hence yield equal Bowen metric
   entropy) when the graph is finite.
2. **Sharpness on locally finite infinite graphs**: explicit construction of the countable locally
   finite parallel-edge ladder graph `Papers.arxiv_2301_09238.GraphShift.ladderGraph`, showing
   that uniform continuity of the identity from the ultragraph metric to the standard edge-shift
   ultrametric fails for every simple-covering ultrapath enumeration.
3. **Finite-graph path-growth entropy formula**: for a finite directed graph without sinks,
   topological cover entropy and metric entropy (under both the ultragraph metric and the standard
   edge-shift ultrametric) coincide with the Fekete limit $\lim_{n \to \infty} \frac{1}{n}
   \log |\mathfrak{p}^n|$ of finite path counts.
4. **Gurevich metric comparison and Bowen–Gurevich metric entropy**: for any row-finite directed
   graph without sinks and edge numbering $h : E \hookrightarrow \mathbb{N}_+$, the ultragraph
   metric is uniformly continuous with respect to the Gurevich metric, and when the graph is
   locally finite the two metrics are uniformly equivalent, yielding equality between the
   ultragraph metric entropy and the Bowen–Gurevich metric entropy.

## Main declarations

* `Papers.arxiv_2301_09238.GraphShift.shiftDeaconuRenaultMap`,
  `Papers.arxiv_2301_09238.GraphShift.shiftDeaconuRenaultMap_dom_eq_univ`: Deaconu–Renault shift
  system of a row-finite directed graph without sinks and full-domain identity `dom = Set.univ`.
* `Papers.arxiv_2301_09238.GraphShift.ultragraphMetricEntropy`,
  `Papers.arxiv_2301_09238.GraphShift.stdEdgeMetricEntropy`,
  `Papers.arxiv_2301_09238.GraphShift.gurevichMetricEntropy`: Bowen metric entropies of the graph
  shift under `ultragraphMetricSpace`, `stdEdgeMetricSpace`, and `gurevichMetricSpace`.
* `Papers.arxiv_2301_09238.GraphShift.metricUniformlyContWrt_stdEdge_ultragraph`,
  `Papers.arxiv_2301_09238.GraphShift.metricsUniformlyEquiv_ultragraph_stdEdge_of_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.ultragraphMetricEntropy_eq_stdEdge_of_isFinite`: uniform
  comparison and finite-graph uniform equivalence between `ultragraphMetricSpace` and
  `stdEdgeMetricSpace`.
* `Papers.arxiv_2301_09238.GraphShift.ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.isRowFinite_ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.isLocallyFinite_ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.hasNoSinks_ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.exists_bijective_ultrapath_ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.not_metricUniformlyContWrt_ladderGraph`: locally finite
  infinite counterexample proving sharpness of finiteness for uniform equivalence with
  `stdEdgeMetricSpace`.
* `Papers.arxiv_2301_09238.GraphShift.finitePathSet`,
  `Papers.arxiv_2301_09238.GraphShift.pathCount`,
  `Papers.arxiv_2301_09238.GraphShift.pathLogSeq`,
  `Papers.arxiv_2301_09238.GraphShift.subadditive_pathLogSeq`,
  `Papers.arxiv_2301_09238.GraphShift.finiteGraphPathEntropy`,
  `Papers.arxiv_2301_09238.GraphShift.tendsto_pathLogSeq_div`,
  `Papers.arxiv_2301_09238.GraphShift.tendsto_cardLog_pathCount_div`,
  `Papers.arxiv_2301_09238.GraphShift.stdEdgeMetricEntropy_eq_of_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.ultragraphMetricEntropy_eq_pathLimit_of_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.topologicalEntropy_eq_pathLimit_of_isFinite`: finite-graph
  path-counting Fekete limit and coincidence with metric and topological entropy.
* `Papers.arxiv_2301_09238.GraphShift.metricUniformlyContWrt_gurevich_ultragraph`,
  `GraphShift.metricsUniformlyEquiv_ultragraph_gurevich_of_isLocallyFinite`,
  `Papers.arxiv_2301_09238.GraphShift.ultragraphMetricEntropy_eq_gurevich_of_isLocallyFinite`:
  uniform comparison and locally-finite uniform equivalence with `gurevichMetricSpace`, and equality
  of ultragraph metric entropy with Bowen–Gurevich metric entropy.

## Source correspondence

Section 7.3 (`\subsection{The entropy of a row-finite graph.}`, lines 1137–1304) of
`main.tex`:

* Row-finite and locally finite graph definitions (lines 1141–1143):
  `Dynamics.DirectedGraph.IsRowFinite`, `Dynamics.DirectedGraph.IsLocallyFinite` (imported from
  `PaperLib.Dynamics.DeaconuRenault.DirectedGraph`).
* `\label{dorsal}`:
  `Papers.arxiv_2301_09238.GraphShift.metricUniformlyContWrt_stdEdge_ultragraph`,
  `Papers.arxiv_2301_09238.GraphShift.metricsUniformlyEquiv_ultragraph_stdEdge_of_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.ultragraphMetricEntropy_eq_stdEdge_of_isFinite`.
* Sharpness Remark after `\label{dorsal}` (lines 1165–1235):
  `Papers.arxiv_2301_09238.GraphShift.ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.isRowFinite_ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.isLocallyFinite_ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.hasNoSinks_ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.exists_bijective_ultrapath_ladderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.not_metricUniformlyContWrt_ladderGraph`.
* `\label{entropy of finite graphs}`: `Papers.arxiv_2301_09238.GraphShift.finitePathSet`,
  `Papers.arxiv_2301_09238.GraphShift.pathCount`,
  `Papers.arxiv_2301_09238.GraphShift.pathLogSeq`,
  `Papers.arxiv_2301_09238.GraphShift.finiteGraphPathEntropy`,
  `Papers.arxiv_2301_09238.GraphShift.tendsto_pathLogSeq_div`,
  `Papers.arxiv_2301_09238.GraphShift.tendsto_cardLog_pathCount_div`,
  `Papers.arxiv_2301_09238.GraphShift.stdEdgeMetricEntropy_eq_of_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.ultragraphMetricEntropy_eq_pathLimit_of_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.topologicalEntropy_eq_pathLimit_of_isFinite`.
* `\label{jacare}` and Gurevich entropy Corollary (lines 1250–1303):
  `Papers.arxiv_2301_09238.GraphShift.gurevichMetricEntropy`,
  `Papers.arxiv_2301_09238.GraphShift.metricUniformlyContWrt_gurevich_ultragraph`,
  `GraphShift.metricsUniformlyEquiv_ultragraph_gurevich_of_isLocallyFinite`,
  `Papers.arxiv_2301_09238.GraphShift.ultragraphMetricEntropy_eq_gurevich_of_isLocallyFinite`.

## Formalization Notes

* In `\label{dorsal}` and `\label{jacare}`, the informal proofs write ultrapath elements as
  positive-length edge strings $p_i = e_i^1 \cdots e_i^{|p_i|}$, whereas $\mathfrak{p}$ also
  contains length-$0$ vertex-set ultrapaths $(A, A)$ with $A \in \mathcal{G}^0$ finite nonempty; in
  both arguments, agreeing at the first edge $x_0 = y_0$ already implies $s(x_0) = s(y_0)$, so
  length-$0$ cylinders are handled uniformly by taking prefix length $\max(1, \max_{j \le k}
  |p_j|)$ (and, for `\label{jacare}`, bounding edge indices over both `p_i.edges` and the finite
  emitted edge set of `p_i.range`, as well as bounding incoming and outgoing edge neighborhoods in
  the locally finite reverse direction).
-/

@[expose] public section

open ENNReal Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DirectedGraph

namespace GraphShift

/-! ### 1. Graph Shift System and Metric Entropy Packaging -/

section ShiftEntropyDefs
variable {V E : Type*} (G : DirectedGraph V E)

/-- The Deaconu–Renault shift system `(X, σ)` associated to a row-finite directed graph `G` without
sinks, obtained from `G.toUltragraph.shiftMap`. -/
def shiftDeaconuRenaultMap (hns : G.HasNoSinks) (hrf : G.IsRowFinite) :
    DeaconuRenaultMap G.toUltragraph.ShiftPoint :=
  G.toUltragraph.shiftMap (G.hasNoSinks_iff_toUltragraph.mp hns) (satisfiesRFUM_of_isRowFinite hrf)

theorem shiftDeaconuRenaultMap_def (hns : G.HasNoSinks) (hrf : G.IsRowFinite) :
    shiftDeaconuRenaultMap G hns hrf = G.toUltragraph.shiftMap
      (G.hasNoSinks_iff_toUltragraph.mp hns) (satisfiesRFUM_of_isRowFinite hrf) := rfl

@[simp, grind =] theorem shiftDeaconuRenaultMap_toFun (hns : G.HasNoSinks) (hrf : G.IsRowFinite) :
    (shiftDeaconuRenaultMap G hns hrf).toFun = G.toUltragraph.shiftFun := rfl

/-- For a row-finite directed graph `G` without sinks, every shift point is an infinite path, so
the domain of `shiftDeaconuRenaultMap G hns hrf` is all of `Set.univ`. -/
@[simp, grind =] theorem shiftDeaconuRenaultMap_dom_eq_univ (hns : G.HasNoSinks)
    (hrf : G.IsRowFinite) : (shiftDeaconuRenaultMap G hns hrf).dom = Set.univ := by
  ext x; rw [G.eq_inf_infPathEquiv hrf x]; simp [shiftDeaconuRenaultMap_def]

/-- Every iterated domain `(shiftDeaconuRenaultMap G hns hrf).iterDom m` equals `Set.univ`. -/
@[simp, grind =] theorem shiftDeaconuRenaultMap_iterDom_eq_univ (hns : G.HasNoSinks)
    (hrf : G.IsRowFinite) (m : ℕ) : (shiftDeaconuRenaultMap G hns hrf).iterDom m = Set.univ := by
  ext x; rw [G.eq_inf_infPathEquiv hrf x]; simp [shiftDeaconuRenaultMap_def]

/-- Action of the `i`-th iterate of `G.toUltragraph.shiftFun` on edge coordinates in a row-finite
directed graph. -/
@[simp, grind =] theorem edgeAt_iterate_shiftFun (hrf : G.IsRowFinite) (i : ℕ)
    (x : G.toUltragraph.ShiftPoint) (j : ℕ) :
    G.edgeAt hrf (G.toUltragraph.shiftFun^[i] x) j = G.edgeAt hrf x (j + i) := by
  induction i generalizing x j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    obtain ⟨γ, rfl⟩ := (G.infPathEquiv hrf).symm.surjective x; simp [Nat.add_assoc]

/-- Bowen metric entropy of `shiftDeaconuRenaultMap G hns hrf` with respect to the ultragraph
cylinder metric `G.toUltragraph.ultragraphMetricSpace` induced by a simple-covering enumeration
`p`. -/
noncomputable def ultragraphMetricEntropy (hns : G.HasNoSinks) (hrf : G.IsRowFinite)
    (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) : ℝ≥0∞ :=
  @DR.metricEntropy G.toUltragraph.ShiftPoint
    (G.toUltragraph.ultragraphMetricSpace p hp (G.hasNoSinks_iff_toUltragraph.mp hns)
      (satisfiesRFUM_of_isRowFinite hrf)) (shiftDeaconuRenaultMap G hns hrf)

theorem ultragraphMetricEntropy_def (hns : G.HasNoSinks) (hrf : G.IsRowFinite)
    (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    ultragraphMetricEntropy G hns hrf p hp =
      @DR.metricEntropy G.toUltragraph.ShiftPoint
        (G.toUltragraph.ultragraphMetricSpace p hp (G.hasNoSinks_iff_toUltragraph.mp hns)
          (satisfiesRFUM_of_isRowFinite hrf)) (shiftDeaconuRenaultMap G hns hrf) := rfl

/-- Bowen metric entropy of `shiftDeaconuRenaultMap G hns hrf` with respect to the standard
edge-shift ultrametric `G.stdEdgeMetricSpace hrf`. -/
noncomputable def stdEdgeMetricEntropy (hns : G.HasNoSinks) (hrf : G.IsRowFinite) : ℝ≥0∞ :=
  @DR.metricEntropy G.toUltragraph.ShiftPoint (G.stdEdgeMetricSpace hrf)
    (shiftDeaconuRenaultMap G hns hrf)

theorem stdEdgeMetricEntropy_def (hns : G.HasNoSinks) (hrf : G.IsRowFinite) :
    stdEdgeMetricEntropy G hns hrf =
      @DR.metricEntropy G.toUltragraph.ShiftPoint (G.stdEdgeMetricSpace hrf)
        (shiftDeaconuRenaultMap G hns hrf) := rfl

/-- Bowen–Gurevich metric entropy of `shiftDeaconuRenaultMap G hns hrf` with respect to the
Gurevich metric `G.gurevichMetricSpace hrf h` associated to an edge numbering `h : E ↪ ℕ+`. -/
noncomputable def gurevichMetricEntropy (hns : G.HasNoSinks) (hrf : G.IsRowFinite)
    (h : E ↪ ℕ+) : ℝ≥0∞ :=
  @DR.metricEntropy G.toUltragraph.ShiftPoint (G.gurevichMetricSpace hrf h)
    (shiftDeaconuRenaultMap G hns hrf)

theorem gurevichMetricEntropy_def (hns : G.HasNoSinks) (hrf : G.IsRowFinite) (h : E ↪ ℕ+) :
    gurevichMetricEntropy G hns hrf h =
      @DR.metricEntropy G.toUltragraph.ShiftPoint (G.gurevichMetricSpace hrf h)
        (shiftDeaconuRenaultMap G hns hrf) := rfl
end ShiftEntropyDefs

/-! ### 2. Comparison with the Standard Edge-Shift Ultrametric -/

section StdEdgeComparison
variable {V E : Type*} {G : DirectedGraph V E}

private lemma mem_cylinder_iff_of_prefix_eq (hrf : G.IsRowFinite)
    (q : G.toUltragraph.Ultrapath) {x y : G.toUltragraph.ShiftPoint} {m : ℕ}
    (hm_pos : 1 ≤ m) (hq_len : q.length ≤ m) (hpre : y.prefixList m = x.prefixList m) :
    x ∈ G.toUltragraph.cylinder q ↔ y ∈ G.toUltragraph.cylinder q := by
  have hedge0 : G.edgeAt hrf y 0 = G.edgeAt hrf x 0 := by
    have h0 := congrArg (fun l : List E ↦ l[0]?) hpre
    rw [G.prefixList_eq_ofFn_edgeAt hrf y m, G.prefixList_eq_ofFn_edgeAt hrf x m,
      List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left (by omega),
      dite_eq_left (by omega)] at h0
    exact Option.some.inj h0
  cases q with
  | zero A hA =>
    rw [G.eq_inf_infPathEquiv hrf x, G.eq_inf_infPathEquiv hrf y]
    simp only [Ultragraph.mem_cylinder_zero_inf, toUltragraph_source]
    change G.source (G.edgeAt hrf x 0) ∈ A ↔ G.source (G.edgeAt hrf y 0) ∈ A; rw [hedge0]
  | pos β hne hpath B hB hsub =>
    rw [G.cylinder_pos_eq_edgeCylinder β hne hpath B hB hsub, mem_edgeCylinder, mem_edgeCylinder]
    have hlen : β.length ≤ m := hq_len
    rw [← x.prefixList_take hlen, ← y.prefixList_take hlen, hpre]

private lemma metricUniformlyCont_of_dist_iff {X : Type*} (m₁ m₂ : MetricSpace X)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x y : X,
      @dist X m₁.toDist x y < δ → @dist X m₂.toDist x y < ε) :
    MetricUniformlyContWrt m₁ m₂ :=
  metricUniformlyContWrt_iff.mpr <|
    @Metric.uniformContinuous_iff X X m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace id |>.mpr h

/-- For any row-finite directed graph `G` without sinks and any simple-covering enumeration `p` of
`G.toUltragraph.Ultrapath`, the ultragraph metric `G.toUltragraph.ultragraphMetricSpace` is
uniformly continuous with respect to the standard edge-shift ultrametric `G.stdEdgeMetricSpace
hrf`. -/
theorem metricUniformlyContWrt_stdEdge_ultragraph (hns : G.HasNoSinks) (hrf : G.IsRowFinite)
    (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    MetricUniformlyContWrt (G.stdEdgeMetricSpace hrf)
      (G.toUltragraph.ultragraphMetricSpace p hp (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hrf)) := by
  refine metricUniformlyCont_of_dist_iff _ _ fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let m : ℕ := max 1 ((Finset.range (k + 1)).sup fun j ↦ (p j).length)
  refine ⟨(1 / 2 : ℝ) ^ m, by positivity, fun x y hdist ↦ ?_⟩
  simp only [stdEdgeMetricSpace_dist] at hdist; simp only [Ultragraph.ultragraphMetricSpace_dist]
  have hpre : y.prefixList m = x.prefixList m := (stdEdgeDist_lt_pow_iff hrf m).mp hdist
  have hk' : (1 / 2 : ℝ) ^ (k + 1) < ε :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk
  refine ((G.toUltragraph.ultrapathDist_lt_iff p x y k).mpr fun j hj ↦ ?_).trans hk'
  exact mem_cylinder_iff_of_prefix_eq hrf (p j) (le_max_left _ _)
    ((Finset.le_sup (f := fun i ↦ (p i).length)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)) hpre

private lemma finite_simple_ultrapath_length_le (hfin : G.IsFinite) (k : ℕ) :
    {q : G.toUltragraph.Ultrapath | q.IsSimple ∧ q.length ≤ k}.Finite := by
  classical
  have : Finite V := hfin.1; have : Finite E := hfin.2
  let W : Type _ := Σ m : Fin (k + 1), Fin m.1 → E
  let f : W → Set G.toUltragraph.Ultrapath := fun x ↦
    let β := List.ofFn x.2
    if h : β ≠ [] ∧ G.toUltragraph.IsPath β then
      {Ultragraph.Ultrapath.pos β h.1 h.2 {G.range (β.getLast h.1)} (.singleton _) (by simp)}
    else ∅
  have hW : (⋃ x : W, f x).Finite := Set.finite_iUnion fun x ↦ by
    dsimp only [f]; split_ifs <;> simp
  refine ((Set.finite_range fun v : V ↦ Ultragraph.Ultrapath.zero {v} (.singleton v)).union
    hW).subset fun q ⟨hq_simp, hq_len⟩ ↦ ?_
  rcases hq_simp with ⟨v, hv⟩ | hmin
  · cases q with
    | zero A hA =>
      rw [Ultragraph.Ultrapath.range_zero] at hv; subst hv; exact Or.inl ⟨v, rfl⟩
    | pos β hne hpath A hA hsub =>
      rw [Ultragraph.Ultrapath.range_pos] at hv
      rw [Ultragraph.Ultrapath.length_pos] at hq_len
      have hv_eq : v = G.range (β.getLast hne) := by simpa using hsub (hv ▸ mem_singleton v)
      subst hv
      let w : Fin β.length → E := fun i ↦ β[i.1]
      have hβ : List.ofFn w = β := by simp [w]
      have hw : List.ofFn w ≠ [] ∧ G.toUltragraph.IsPath (List.ofFn w) := by
        rw [hβ]; exact ⟨hne, hpath⟩
      refine Or.inr (mem_iUnion.mpr ⟨⟨⟨β.length, Nat.lt_succ_of_le hq_len⟩, w⟩, ?_⟩)
      dsimp only [f]; rw [dite_eq_left hw]
      refine mem_singleton_iff.mpr (Ultragraph.Ultrapath.ext ?_ ?_)
      · rw [Ultragraph.Ultrapath.edges_pos, Ultragraph.Ultrapath.edges_pos, hβ]
      · rw [Ultragraph.Ultrapath.range_pos, Ultragraph.Ultrapath.range_pos, hv_eq]
        congr 2; exact List.getLast_congr _ _ hβ.symm
  · exact False.elim (not_isMinInfEmitter_of_isRowFinite hfin.isRowFinite _ hmin)

/-- When the directed graph `G` is finite and has no sinks, the ultragraph metric
`G.toUltragraph.ultragraphMetricSpace` and the standard edge-shift ultrametric
`G.stdEdgeMetricSpace` are uniformly equivalent. -/
theorem metricsUniformlyEquiv_ultragraph_stdEdge_of_isFinite (hns : G.HasNoSinks)
    (hfin : G.IsFinite) (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    MetricsUniformlyEquiv
      (G.toUltragraph.ultragraphMetricSpace p hp (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hfin.isRowFinite))
      (G.stdEdgeMetricSpace hfin.isRowFinite) := by
  classical
  refine ⟨metricUniformlyCont_of_dist_iff _ _ fun ε hε ↦ ?_,
    metricUniformlyContWrt_stdEdge_ultragraph hns hfin.isRowFinite p hp⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hA_fin := finite_simple_ultrapath_length_le hfin (k + 1)
  choose idx hidx using fun q : {q : G.toUltragraph.Ultrapath // q.IsSimple ∧ q.length ≤ k + 1} ↦
    hp q.1 q.2.1
  have : Finite {q : G.toUltragraph.Ultrapath // q.IsSimple ∧ q.length ≤ k + 1} := hA_fin.to_subtype
  cases nonempty_fintype {q : G.toUltragraph.Ultrapath // q.IsSimple ∧ q.length ≤ k + 1}
  let J : ℕ := Finset.univ.sup idx
  refine ⟨(1 / 2 : ℝ) ^ (J + 1), by positivity, fun x y hdist ↦ ?_⟩
  simp only [Ultragraph.ultragraphMetricSpace_dist] at hdist; simp only [stdEdgeMetricSpace_dist]
  have hk' : (1 / 2 : ℝ) ^ (k + 1) < ε :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk
  refine ((stdEdgeDist_lt_pow_iff hfin.isRowFinite (k + 1)).mpr ?_).trans hk'
  let β : List E := x.prefixList (k + 1)
  have hβ_def : β = List.ofFn fun i : Fin (k + 1) ↦ G.edgeAt hfin.isRowFinite x i :=
    G.prefixList_eq_ofFn_edgeAt hfin.isRowFinite x (k + 1)
  have hβ_len : β.length = k + 1 := by rw [hβ_def, List.length_ofFn]
  have hβ_ne : β ≠ [] := fun h0 ↦ by have := congrArg List.length h0; simp [hβ_len] at this
  have hβ_path : G.toUltragraph.IsPath β := x.prefixList_isPath (k + 1)
  let q : G.toUltragraph.Ultrapath :=
    .pos β hβ_ne hβ_path {G.range (β.getLast hβ_ne)} (.singleton _) (by simp)
  let qSub : {q : G.toUltragraph.Ultrapath // q.IsSimple ∧ q.length ≤ k + 1} :=
    ⟨q, Or.inl ⟨G.range (β.getLast hβ_ne), rfl⟩, by simp [q, hβ_len]⟩
  have hiff := (G.toUltragraph.ultrapathDist_lt_iff p x y J).mp hdist (idx qSub)
    (Finset.le_sup (f := idx) (Finset.mem_univ qSub))
  rw [hidx qSub] at hiff
  have hx_cyl : x ∈ G.toUltragraph.cylinder q := by
    rw [G.cylinder_pos_eq_edgeCylinder β hβ_ne hβ_path _ _ _, mem_edgeCylinder, hβ_len]
  have hy_cyl : y ∈ G.toUltragraph.cylinder q := hiff.mp hx_cyl
  rwa [G.cylinder_pos_eq_edgeCylinder β hβ_ne hβ_path _ _ _, mem_edgeCylinder, hβ_len] at hy_cyl

/-- For a finite directed graph `G` without sinks, the Bowen metric entropy under
`ultragraphMetricSpace` coincides with `stdEdgeMetricEntropy G`. -/
theorem ultragraphMetricEntropy_eq_stdEdge_of_isFinite (hns : G.HasNoSinks) (hfin : G.IsFinite)
    (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    ultragraphMetricEntropy G hns hfin.isRowFinite p hp =
      stdEdgeMetricEntropy G hns hfin.isRowFinite :=
  DR.metricEntropy_eq_of_metricsUniformlyEquiv
    (metricsUniformlyEquiv_ultragraph_stdEdge_of_isFinite hns hfin p hp) rfl (fun _ _ ↦ rfl)
end StdEdgeComparison

/-! ### 3. Sharpness Remark: Countable Locally Finite Ladder Graph Counterexample -/

section LadderGraph

/-- The countable parallel-edge *ladder graph* with vertex set `ℕ` and edge set `ℕ × Bool`, where
both `(k, false)` ($e_k$) and `(k, true)` ($f_k$) have source `k` and range `k + 1`. -/
def ladderGraph : DirectedGraph ℕ (ℕ × Bool) := ⟨Prod.fst, fun e ↦ e.1 + 1⟩
theorem ladderGraph_def : ladderGraph = ⟨Prod.fst, fun e : ℕ × Bool ↦ e.1 + 1⟩ := rfl
@[simp, grind =] theorem ladderGraph_source (e : ℕ × Bool) : ladderGraph.source e = e.1 := rfl
@[simp, grind =] theorem ladderGraph_range (e : ℕ × Bool) : ladderGraph.range e = e.1 + 1 := rfl

/-- `ladderGraph` is row-finite: each vertex `v : ℕ` emits only `(v, false)` and `(v, true)`. -/
theorem isRowFinite_ladderGraph : ladderGraph.IsRowFinite := fun v ↦ by
  refine ((Set.finite_singleton (v, false)).union (Set.finite_singleton (v, true))).subset ?_
  rintro ⟨k, b⟩ hk
  have hkv : k = v := hk
  subst hkv; cases b <;> simp

/-- `ladderGraph` is locally finite: each vertex emits and receives at most `2` edges. -/
theorem isLocallyFinite_ladderGraph : ladderGraph.IsLocallyFinite :=
  ⟨isRowFinite_ladderGraph, fun v ↦ by
    rcases v with _ | k
    · refine Set.finite_empty.subset ?_
      rintro ⟨m, b⟩ hm; simp at hm
    · refine ((Set.finite_singleton (k, false)).union (Set.finite_singleton (k, true))).subset ?_
      rintro ⟨m, b⟩ hm; obtain rfl : m = k := by simp at hm; omega
      cases b <;> simp⟩

/-- `ladderGraph` has no sinks: every vertex `v : ℕ` emits `(v, false)`. -/
theorem hasNoSinks_ladderGraph : ladderGraph.HasNoSinks := fun v ↦ ⟨(v, false), rfl⟩

/-- `ladderGraph` is not finite. -/
theorem not_isFinite_ladderGraph : ¬ ladderGraph.IsFinite :=
  fun h ↦ by have := h.1; exact _root_.not_finite ℕ

/-- `ladderGraph.toUltragraph.Ultrapath` admits a bijective enumeration from `ℕ`. -/
theorem exists_bijective_ultrapath_ladderGraph :
    ∃ p : ℕ → ladderGraph.toUltragraph.Ultrapath, Function.Bijective p :=
  ladderGraph.toUltragraph.exists_bijective_ultrapath
    (ladderGraph.hasNoSinks_iff_toUltragraph.mp hasNoSinks_ladderGraph)

private def ladderPathFrom (k : ℕ) (b : Bool) : ladderGraph.toUltragraph.ShiftPoint :=
  .inf ⟨fun i ↦ (k + i, if i = 0 then b else false), fun i ↦ by simp; omega⟩

private lemma ladderPathFrom_notMem_cylinder_of_gt (q : ladderGraph.toUltragraph.Ultrapath)
    {k : ℕ} (hk_vert : ∀ v ∈ q.range, v < k) (hk_edge : ∀ e ∈ q.edges, e.1 < k) (b : Bool) :
    ladderPathFrom k b ∉ ladderGraph.toUltragraph.cylinder q := by
  cases q with
  | zero A hA =>
    change ladderGraph.source (k + 0, if 0 = 0 then b else false) ∉ A
    rw [ladderGraph_source, Nat.add_zero]
    exact fun hkA ↦ (lt_irrefl k) (hk_vert k hkA)
  | pos β hne hpath A hA hsub =>
    rw [ladderGraph.cylinder_pos_eq_edgeCylinder β hne hpath A hA hsub, mem_edgeCylinder]
    intro hpre; have hpos : 0 < β.length := List.length_pos_of_ne_nil hne
    have h0 := congrArg (fun l : List (ℕ × Bool) ↦ l[0]?) hpre
    simp only [ladderPathFrom, Ultragraph.ShiftPoint.prefixList_inf, List.getElem?_ofFn, hpos,
      ↓reduceDIte, Nat.add_zero, ↓reduceIte, List.getElem?_eq_getElem hpos] at h0
    exact (lt_irrefl k) (hk_edge (k, b) (Option.some.inj h0 ▸ List.getElem_mem hpos))

/-- On the locally finite infinite `ladderGraph`, for every simple-covering enumeration `p` of
`ladderGraph.toUltragraph.Ultrapath`, the identity map from `ultragraphMetricSpace` to
`stdEdgeMetricSpace` fails to be uniformly continuous. -/
theorem not_metricUniformlyContWrt_ladderGraph (p : ℕ → ladderGraph.toUltragraph.Ultrapath)
    (hp : ∀ q : ladderGraph.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    ¬ MetricUniformlyContWrt
      (ladderGraph.toUltragraph.ultragraphMetricSpace p hp
        (ladderGraph.hasNoSinks_iff_toUltragraph.mp hasNoSinks_ladderGraph)
        (satisfiesRFUM_of_isRowFinite isRowFinite_ladderGraph))
      (ladderGraph.stdEdgeMetricSpace isRowFinite_ladderGraph) := by
  classical
  rw [metricUniformlyContWrt_iff, @Metric.uniformContinuous_iff _ _
    (ladderGraph.toUltragraph.ultragraphMetricSpace p hp
      (ladderGraph.hasNoSinks_iff_toUltragraph.mp hasNoSinks_ladderGraph)
      (satisfiesRFUM_of_isRowFinite isRowFinite_ladderGraph)).toPseudoMetricSpace
    (ladderGraph.stdEdgeMetricSpace isRowFinite_ladderGraph).toPseudoMetricSpace id]
  intro huc; obtain ⟨δ, hδ, hball⟩ := huc (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hfin_range : ∀ j : ℕ, (p j).range.Finite := fun j ↦
    ((ladderGraph.memSetAlg_iff_finite_nonempty).mp (p j).range_memSetAlg).1
  let Bv : Finset ℕ := (Finset.range (N + 1)).biUnion fun j ↦ (hfin_range j).toFinset
  let Be : Finset ℕ := (Finset.range (N + 1)).biUnion fun j ↦ ((p j).edges.toFinset.image Prod.fst)
  let k : ℕ := max (Bv.sup id) (Be.sup id) + 1
  let x := ladderPathFrom k false; let y := ladderPathFrom k true
  have hd_ultra : ladderGraph.toUltragraph.ultrapathDist p x y < δ := by
    refine ((ladderGraph.toUltragraph.ultrapathDist_lt_iff p x y N).mpr fun j hj ↦ ?_).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)).trans_lt hN)
    have hj_mem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hkv : ∀ v ∈ (p j).range, v < k := fun v hv ↦ Nat.lt_succ_of_le <|
      (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr
        ⟨j, hj_mem, (hfin_range j).mem_toFinset.mpr hv⟩)).trans (le_max_left _ _)
    have hke : ∀ e ∈ (p j).edges, e.1 < k := fun e he ↦ Nat.lt_succ_of_le <|
      (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨j, hj_mem,
        Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, rfl⟩⟩)).trans (le_max_right _ _)
    exact iff_of_false (ladderPathFrom_notMem_cylinder_of_gt (p j) hkv hke false)
      (ladderPathFrom_notMem_cylinder_of_gt (p j) hkv hke true)
  have hd_std : 1 / 2 ≤ ladderGraph.stdEdgeDist x y := by
    by_contra hlt; push Not at hlt
    have hpre := (stdEdgeDist_lt_pow_iff isRowFinite_ladderGraph 1).mp (by simpa using hlt)
    rw [ladderGraph.prefixList_eq_ofFn_edgeAt isRowFinite_ladderGraph y 1,
      ladderGraph.prefixList_eq_ofFn_edgeAt isRowFinite_ladderGraph x 1] at hpre
    have h0 := congrArg (fun l : List (ℕ × Bool) ↦ l[0]?) hpre
    simp only [List.getElem?_ofFn, Nat.zero_lt_one, ↓reduceDIte, Option.some.injEq] at h0
    have hx0 : ladderGraph.edgeAt isRowFinite_ladderGraph x 0 = (k, false) := by
      change (k + 0, if 0 = 0 then false else false) = (k, false); simp
    have hy0 : ladderGraph.edgeAt isRowFinite_ladderGraph y 0 = (k, true) := by
      change (k + 0, if 0 = 0 then true else false) = (k, true); simp
    rw [hy0, hx0] at h0; simp at h0
  have hlt := hball hd_ultra; simp only [id_eq, stdEdgeMetricSpace_dist] at hlt
  linarith
end LadderGraph

/-! ### 4. Path-Growth Formula for Finite Directed Graphs -/

section FiniteGraphEntropy
variable {V E : Type*} (G : DirectedGraph V E)

/-- The set $\mathfrak{p}^n$ of finite edge paths of length `n` in `G` (`n ≥ 1`), together with
the empty path `[]` for `n = 0`. -/
def finitePathSet (n : ℕ) : Set (List E) := {α : List E | α.length = n ∧ G.toUltragraph.IsPath α}
theorem finitePathSet_def (n : ℕ) :
    finitePathSet G n = {α : List E | α.length = n ∧ G.toUltragraph.IsPath α} := rfl
@[simp, grind =] theorem mem_finitePathSet_iff {n : ℕ} {α : List E} :
    α ∈ finitePathSet G n ↔ α.length = n ∧ G.toUltragraph.IsPath α := Iff.rfl

/-- Cardinality $|\mathfrak{p}^n|$ of the set of length-`n` paths in `G`. -/
noncomputable def pathCount (n : ℕ) : ℕ := (finitePathSet G n).ncard
theorem pathCount_def (n : ℕ) : pathCount G n = (finitePathSet G n).ncard := rfl

/-- Real logarithmic path-growth sequence $n \mapsto \log |\mathfrak{p}^n|$. -/
noncomputable def pathLogSeq (n : ℕ) : ℝ := Real.log (pathCount G n : ℝ)
theorem pathLogSeq_def : pathLogSeq G = fun n ↦ Real.log (pathCount G n : ℝ) := rfl
@[simp, grind =] theorem pathLogSeq_apply (n : ℕ) : pathLogSeq G n = Real.log (pathCount G n : ℝ) :=
  rfl

/-- Asymptotic path-growth rate $\inf_{n \ge 1} \frac{1}{n} \log |\mathfrak{p}^n|$ of `G`. -/
noncomputable def finiteGraphPathEntropy : ℝ :=
  sInf ((fun n : ℕ ↦ pathLogSeq G n / (n : ℝ)) '' Ici 1)
theorem finiteGraphPathEntropy_def :
    finiteGraphPathEntropy G = sInf ((fun n : ℕ ↦ pathLogSeq G n / (n : ℝ)) '' Ici 1) := rfl

private lemma finite_finitePathSet_of_finite_edges [Finite E] (n : ℕ) :
    (finitePathSet G n).Finite :=
  (Set.finite_range (fun w : Fin n → E ↦ List.ofFn w)).subset fun α ⟨hlen, _⟩ ↦
    ⟨fun i ↦ α[i.1]'(hlen ▸ i.2), by subst hlen; simp⟩

/-- At length `0`, `finitePathSet G 0 = {[]}` and `pathCount G 0 = 1`. -/
@[simp] theorem pathCount_zero : pathCount G 0 = 1 := by
  have hEq : finitePathSet G 0 = {[]} := by
    ext α; simp only [mem_finitePathSet_iff, List.length_eq_zero_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Ultragraph.isPath_nil _⟩⟩
  rw [pathCount_def, hEq, Set.ncard_singleton]

/-- Submultiplicativity $|\mathfrak{p}^{m+n}| \le |\mathfrak{p}^m| \cdot |\mathfrak{p}^n|$ of
finite path counts on a graph with finite edge set. -/
theorem pathCount_add_le [Finite E] (m n : ℕ) :
    pathCount G (m + n) ≤ pathCount G m * pathCount G n := by
  have hinj : Set.InjOn (fun α : List E ↦ (α.take m, α.drop m)) (finitePathSet G (m + n)) :=
    fun α₁ _ α₂ _ heq ↦ by
      rw [← List.take_append_drop m α₁, ← List.take_append_drop m α₂,
        (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
  have hfin_mn := finite_finitePathSet_of_finite_edges G (m + n)
  have hfin_prod :=
    (finite_finitePathSet_of_finite_edges G m).prod (finite_finitePathSet_of_finite_edges G n)
  rw [pathCount_def, pathCount_def, pathCount_def, ← Set.ncard_image_iff hfin_mn |>.mpr hinj,
    ← Set.ncard_prod]
  refine Set.ncard_le_ncard (fun p hp ↦ ?_) hfin_prod
  rcases hp with ⟨α, ⟨hlen, hpath⟩, rfl⟩
  have hpath' : G.toUltragraph.IsPath (α.take m ++ α.drop m) := by rwa [List.take_append_drop]
  exact ⟨⟨by simp [hlen], hpath.take m⟩,
    ⟨by simp [hlen], (G.toUltragraph.isPath_append_iff.mp hpath').2.1⟩⟩

private lemma exists_shiftPoint_with_prefix {G : DirectedGraph V E} (hns : G.HasNoSinks)
    {α : List E} (hne : α ≠ []) (hpath : G.toUltragraph.IsPath α) :
    ∃ x : G.toUltragraph.ShiftPoint, x.prefixList α.length = α := by
  classical
  choose nextEdge hnext using fun v : V ↦ hns v
  let tail : ℕ → E := Nat.rec (nextEdge (G.range (α.getLast hne)))
    fun _ prev ↦ nextEdge (G.range prev)
  let seq : ℕ → E := fun i ↦ if hi : i < α.length then α[i] else tail (i - α.length)
  refine ⟨.inf ⟨seq, fun i ↦ ?_⟩, ?_⟩
  · rw [G.toUltragraph_source, G.toUltragraph_range, mem_singleton_iff]; dsimp only [seq]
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
  · rw [Ultragraph.ShiftPoint.prefixList_inf]
    exact List.ext_getElem (by simp) fun i _ hi₂ ↦ by
      simp only [List.getElem_ofFn, seq, dite_eq_left hi₂]

private lemma finitePathSet_eq_image_prefixList {G : DirectedGraph V E} (hns : G.HasNoSinks)
    (hrf : G.IsRowFinite) {n : ℕ} (hn : 1 ≤ n) :
    finitePathSet G n = (fun x : G.toUltragraph.ShiftPoint ↦ x.prefixList n) '' Set.univ := by
  ext α; simp only [mem_finitePathSet_iff, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨hlen, hpath⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_shiftPoint_with_prefix hns
      (fun h0 ↦ by rw [h0] at hlen; simp at hlen; omega) hpath
    exact ⟨x, hlen ▸ hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨by rw [G.prefixList_eq_ofFn_edgeAt hrf]; simp, x.prefixList_isPath n⟩

private lemma pathCount_pos_of_nonempty {G : DirectedGraph V E} [Nonempty V] [Finite E]
    (hns : G.HasNoSinks) (hrf : G.IsRowFinite) (n : ℕ) : 1 ≤ pathCount G n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  obtain ⟨x₀⟩ := nonempty_shiftPoint_of_hasNoSinks (G := G) hns
  have hmem : x₀.prefixList n ∈ finitePathSet G n := by
    rw [finitePathSet_eq_image_prefixList hns hrf hn]; exact ⟨x₀, mem_univ x₀, rfl⟩
  exact Nat.succ_le_of_lt
    ((Set.ncard_pos (finite_finitePathSet_of_finite_edges G n)).mpr ⟨x₀.prefixList n, hmem⟩)

private lemma pathLogSeq_nonneg (n : ℕ) : 0 ≤ pathLogSeq G n := by
  rw [pathLogSeq_apply]
  rcases Nat.eq_zero_or_pos (pathCount G n) with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)

/-- Global subadditivity of `pathLogSeq G` on a directed graph with finite edge set and no sinks. -/
theorem subadditive_pathLogSeq [Finite E] (hns : G.HasNoSinks) (hrf : G.IsRowFinite) :
    Subadditive (pathLogSeq G) := fun m n ↦ by
  rcases isEmpty_or_nonempty V with hV | _
  · have hE : IsEmpty E := ⟨fun e ↦ hV.false (G.source e)⟩
    rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0; simp
    · have hemp : finitePathSet G (m + n) = ∅ := by
        ext α; simp only [mem_finitePathSet_iff, mem_empty_iff_false, iff_false, not_and]
        intro hlen _
        cases α with
        | nil => simp at hlen; omega
        | cons e _ => exact hE.false e
      simp only [pathLogSeq_apply, pathCount_def, hemp, Set.ncard_empty, Nat.cast_zero,
        Real.log_zero]
      exact add_nonneg (pathLogSeq_nonneg G m) (pathLogSeq_nonneg G n)
  · have hm : 0 < (pathCount G m : ℝ) := Nat.cast_pos.mpr (pathCount_pos_of_nonempty hns hrf m)
    have hn : 0 < (pathCount G n : ℝ) := Nat.cast_pos.mpr (pathCount_pos_of_nonempty hns hrf n)
    have hmn : 0 < (pathCount G (m + n) : ℝ) :=
      Nat.cast_pos.mpr (pathCount_pos_of_nonempty hns hrf (m + n))
    simp only [pathLogSeq_apply, ← Real.log_mul hm.ne' hn.ne']
    exact Real.log_le_log hmn (by exact_mod_cast pathCount_add_le G m n)

/-- Fekete convergence of $\frac{1}{n} \log |\mathfrak{p}^n|$ to `finiteGraphPathEntropy G` on
any row-finite directed graph with finite edge set and no sinks. -/
theorem tendsto_pathLogSeq_div [Finite E] (hns : G.HasNoSinks) (hrf : G.IsRowFinite) :
    0 ≤ finiteGraphPathEntropy G ∧
      Tendsto (fun n : ℕ ↦ pathLogSeq G n / (n : ℝ)) atTop (𝓝 (finiteGraphPathEntropy G)) := by
  have hsub := subadditive_pathLogSeq G hns hrf
  have htend : Tendsto (fun n : ℕ ↦ pathLogSeq G n / (n : ℝ)) atTop
      (𝓝 (finiteGraphPathEntropy G)) := by
    simpa only [Subadditive.lim, finiteGraphPathEntropy_def] using hsub.tendsto_lim
      ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (pathLogSeq_nonneg G n) (Nat.cast_nonneg n)⟩
  exact ⟨ge_of_tendsto htend ((eventually_ge_atTop 1).mono fun n _ ↦
    div_nonneg (pathLogSeq_nonneg G n) (Nat.cast_nonneg n)), htend⟩

/-- Extended-real Fekete convergence of `cardLog (pathCount G n) / n` to
`ENNReal.ofReal (finiteGraphPathEntropy G)` on any row-finite directed graph with finite edge set
and no sinks. -/
theorem tendsto_cardLog_pathCount_div [Finite E] (hns : G.HasNoSinks) (hrf : G.IsRowFinite) :
    Tendsto (fun n : ℕ ↦ cardLog (pathCount G n : ℕ∞) / (n : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal (finiteGraphPathEntropy G))) := by
  refine (ENNReal.tendsto_ofReal (tendsto_pathLogSeq_div G hns hrf).2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast, cardLog_coe,
    pathLogSeq_apply]

private lemma stdEdgeDist_le_pow_succ_iff {G : DirectedGraph V E} (hrf : G.IsRowFinite)
    {x y : G.toUltragraph.ShiftPoint} (m : ℕ) :
    G.stdEdgeDist x y ≤ (1 / 2 : ℝ) ^ (m + 1) ↔ y.prefixList m = x.prefixList m := by
  classical
  rw [← stdEdgeDist_lt_pow_iff hrf m, stdEdgeDist_def]; split_ifs with hex
  · rw [pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num),
      pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)]; omega
  · exact iff_of_true (by positivity) (by positivity)

private lemma dynDist_stdEdge_le_pow_succ_iff {G : DirectedGraph V E} (hns : G.HasNoSinks)
    (hrf : G.IsRowFinite) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {x y : G.toUltragraph.ShiftPoint} :
    @DR.dynDist G.toUltragraph.ShiftPoint (G.stdEdgeMetricSpace hrf)
      (shiftDeaconuRenaultMap G hns hrf) n x y ≤ (1 / 2 : ℝ) ^ (m + 1) ↔
      y.prefixList (n - 1 + m) = x.prefixList (n - 1 + m) := by
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.stdEdgeMetricSpace hrf
  let S := shiftDeaconuRenaultMap G hns hrf
  rw [DR.dynDist_le_iff S hn, DR.orbitDomainIndices_eq_range_of_mem S (by simp [S]),
    DR.orbitDomainIndices_eq_range_of_mem S (by simp [S])]
  have hp_iff : ∀ k : ℕ, ∀ a b : G.toUltragraph.ShiftPoint,
      a.prefixList k = b.prefixList k ↔ ∀ j < k, G.edgeAt hrf a j = G.edgeAt hrf b j := by
    intro k a b; rw [G.prefixList_eq_ofFn_edgeAt hrf a k, G.prefixList_eq_ofFn_edgeAt hrf b k]
    refine ⟨fun h j hj ↦ ?_, fun h ↦ List.ext_getElem (by simp) fun j hj _ ↦ ?_⟩
    · have hget := congrArg (fun l : List E ↦ l[j]?) h
      simp only [List.getElem?_ofFn, hj, ↓reduceDIte] at hget; exact Option.some.inj hget
    · simpa only [List.getElem_ofFn] using h j (by simpa using hj)
  rw [hp_iff]; refine ⟨fun hall r hr ↦ ?_, fun hall i hi _ ↦ ?_⟩
  · by_cases hrn : r ≤ n - 1
    · have hstep := (stdEdgeDist_le_pow_succ_iff hrf m).mp
        (hall r (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)))
      have hcoord := (hp_iff m _ _).mp hstep 0 (by omega)
      simpa only [S, shiftDeaconuRenaultMap_toFun, edgeAt_iterate_shiftFun, Nat.zero_add]
        using hcoord
    · have hi_lt : n - 1 < n := by omega
      have hj_lt : r - (n - 1) < m := by omega
      have hstep := (stdEdgeDist_le_pow_succ_iff hrf m).mp
        (hall (n - 1) (Finset.mem_range.mpr hi_lt) (Finset.mem_range.mpr hi_lt))
      have hcoord := (hp_iff m _ _).mp hstep (r - (n - 1)) hj_lt
      simp only [S, shiftDeaconuRenaultMap_toFun, edgeAt_iterate_shiftFun] at hcoord
      rwa [show r - (n - 1) + (n - 1) = r by omega] at hcoord
  · simp only [Finset.mem_range] at hi
    change G.stdEdgeDist (S.toFun^[i] x) (S.toFun^[i] y) ≤ (1 / 2 : ℝ) ^ (m + 1)
    rw [stdEdgeDist_le_pow_succ_iff hrf m, hp_iff]; intro j hj
    simp only [S, shiftDeaconuRenaultMap_toFun, edgeAt_iterate_shiftFun]
    exact hall (j + i) (by omega)

private lemma ssepCard_stdEdge_univ_eq_pathCount {G : DirectedGraph V E} [Finite E]
    (hns : G.HasNoSinks) (hrf : G.IsRowFinite) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    @DR.ssepCard G.toUltragraph.ShiftPoint (G.stdEdgeMetricSpace hrf)
      (shiftDeaconuRenaultMap G hns hrf) n ((1 / 2 : ℝ) ^ (m + 1)) Set.univ =
      (pathCount G (n - 1 + m) : ℕ∞) := by
  classical
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.stdEdgeMetricSpace hrf
  let S := shiftDeaconuRenaultMap G hns hrf
  rw [DR.ssepCard_eq_sepCard_inter_iterDom S, shiftDeaconuRenaultMap_iterDom_eq_univ, inter_univ]
  let L := n - 1 + m
  have hpath_fin : (finitePathSet G L).Finite := finite_finitePathSet_of_finite_edges G L
  have hencard : (finitePathSet G L).encard = (pathCount G L : ℕ∞) := by
    rw [pathCount_def, hpath_fin.encard_eq_coe_toFinset_card,
      Set.ncard_eq_toFinset_card _ hpath_fin]
  refine le_antisymm ((DR.sepCard_le_iff S).mpr fun A hA ↦ ?_) ?_
  · have hinj : Set.InjOn (fun x : G.toUltragraph.ShiftPoint ↦ x.prefixList L) A :=
      fun x hx y hy hpre ↦ by
        by_contra hne
        linarith [hA.2 x hx y hy hne,
          (dynDist_stdEdge_le_pow_succ_iff hns hrf hn hm).mpr hpre.symm]
    rw [← hinj.encard_image, ← hencard]
    exact Set.encard_mono (by
      rw [finitePathSet_eq_image_prefixList hns hrf (by omega : 1 ≤ L)]
      exact image_mono (subset_univ A))
  · choose rep hrep using fun α : finitePathSet G L ↦ exists_shiftPoint_with_prefix hns
      (fun h0 ↦ by have := α.2.1; rw [h0] at this; simp at this; omega) α.2.2
    have hrep_pre : ∀ α : finitePathSet G L, (rep α).prefixList L = α.1 := fun α ↦ by
      simpa only [α.2.1] using hrep α
    have hinj : Function.Injective rep := fun α₁ α₂ heq ↦ Subtype.ext <| by
      rw [← hrep_pre α₁, ← hrep_pre α₂, heq]
    have hsep : DR.IsSeparated S Set.univ n ((1 / 2 : ℝ) ^ (m + 1)) (Set.range rep) :=
      ⟨subset_univ _, by
        rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ hne; by_contra hle; push Not at hle
        have hpre := (dynDist_stdEdge_le_pow_succ_iff hns hrf hn hm).mp hle
        rw [hrep_pre α₂, hrep_pre α₁] at hpre
        exact hne (congrArg rep (Subtype.ext hpre.symm))⟩
    have : Finite (finitePathSet G L) := hpath_fin.to_subtype
    rw [← hencard, ← ENat.card_coe_set_eq, ← hinj.encard_range]
    exact DR.encard_le_sepCard S hsep

private lemma metricScaleEntropy_stdEdge_pow_eq {G : DirectedGraph V E} [Finite E]
    (hns : G.HasNoSinks) (hrf : G.IsRowFinite) {m : ℕ} (hm : 1 ≤ m) :
    @DR.metricScaleEntropy G.toUltragraph.ShiftPoint (G.stdEdgeMetricSpace hrf)
      (shiftDeaconuRenaultMap G hns hrf) Set.univ ((1 / 2 : ℝ) ^ (m + 1)) =
      ENNReal.ofReal (finiteGraphPathEntropy G) := by
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.stdEdgeMetricSpace hrf
  let S := shiftDeaconuRenaultMap G hns hrf; rw [DR.metricScaleEntropy_def S]; let d : ℕ := m - 1
  have htend_shift : Tendsto (fun n : ℕ ↦ pathLogSeq G (n + d) / ((n + d : ℕ) : ℝ)) atTop
      (𝓝 (finiteGraphPathEntropy G)) :=
    (tendsto_pathLogSeq_div G hns hrf).2.comp (tendsto_add_atTop_nat d)
  have hrat : Tendsto (fun n : ℕ ↦ ((n + d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (d : ℝ) * (1 / (n : ℝ))) atTop
        (𝓝 (1 + (d : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
    rw [mul_zero, add_zero] at h0; refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn_ne]
  have hreal : Tendsto (fun n : ℕ ↦ pathLogSeq G (n + d) / (n : ℝ)) atTop
      (𝓝 (finiteGraphPathEntropy G)) := by
    have hmul := htend_shift.mul hrat; rw [mul_one] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hnd_ne : ((n + d : ℕ) : ℝ) ≠ 0 := by positivity
    change (pathLogSeq G (n + d) / ((n + d : ℕ) : ℝ)) * (((n + d : ℕ) : ℝ) / (n : ℝ)) =
      pathLogSeq G (n + d) / (n : ℝ)
    field_simp [hnd_ne]
  refine ((ENNReal.tendsto_ofReal hreal).congr' ?_).limsup_eq
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
    ssepCard_stdEdge_univ_eq_pathCount hns hrf hn hm, show n - 1 + m = n + d by omega,
    cardLog_coe, pathLogSeq_apply]

/-- For a finite directed graph `G` without sinks, `stdEdgeMetricEntropy G` equals
`ENNReal.ofReal (finiteGraphPathEntropy G)`. -/
theorem stdEdgeMetricEntropy_eq_of_isFinite {G : DirectedGraph V E} (hns : G.HasNoSinks)
    (hfin : G.IsFinite) :
    stdEdgeMetricEntropy G hns hfin.isRowFinite = ENNReal.ofReal (finiteGraphPathEntropy G) := by
  have : Finite E := hfin.2
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.stdEdgeMetricSpace hfin.isRowFinite
  let S := shiftDeaconuRenaultMap G hns hfin.isRowFinite
  have : CompactSpace G.toUltragraph.ShiftPoint := G.compactSpace_of_isFinite hfin
  have hcomp_univ : DR.metricEntropy S = DR.metricCompactEntropy S Set.univ :=
    le_antisymm (iSup₂_le fun K _ ↦ DR.metricCompactEntropy_mono S (subset_univ K))
      (DR.metricCompactEntropy_le_metricEntropy S isCompact_univ)
  rw [stdEdgeMetricEntropy_def]; change DR.metricEntropy S = _; rw [hcomp_univ]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) ?_
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow_le : (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ ε :=
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k ≤ k + 1 + 1)).trans_lt hk).le
    exact (DR.metricScaleEntropy_antitone_eps S Set.univ hpow_le).trans_eq
      (metricScaleEntropy_stdEdge_pow_eq hns hfin.isRowFinite (Nat.succ_pos k))
  · rw [← metricScaleEntropy_stdEdge_pow_eq hns hfin.isRowFinite (le_rfl : 1 ≤ 1)]
    exact le_iSup₂_of_le ((1 / 2 : ℝ) ^ (1 + 1)) (by positivity) le_rfl

/-- For a finite directed graph `G` without sinks and any simple-covering enumeration `p` of
`G.toUltragraph.Ultrapath`, the Bowen metric entropy `ultragraphMetricEntropy G` equals the
path-growth limit `ENNReal.ofReal (finiteGraphPathEntropy G)`. -/
theorem ultragraphMetricEntropy_eq_pathLimit_of_isFinite {G : DirectedGraph V E}
    (hns : G.HasNoSinks) (hfin : G.IsFinite) (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    ultragraphMetricEntropy G hns hfin.isRowFinite p hp =
      ENNReal.ofReal (finiteGraphPathEntropy G) :=
  (ultragraphMetricEntropy_eq_stdEdge_of_isFinite hns hfin p hp).trans
    (stdEdgeMetricEntropy_eq_of_isFinite hns hfin)

/-- For a finite directed graph `G` without sinks, the open-cover topological entropy of
`shiftDeaconuRenaultMap G hns hfin.isRowFinite` equals
`ENNReal.ofReal (finiteGraphPathEntropy G)`. -/
theorem topologicalEntropy_eq_pathLimit_of_isFinite {G : DirectedGraph V E} (hns : G.HasNoSinks)
    (hfin : G.IsFinite) :
    DR.topologicalEntropy (shiftDeaconuRenaultMap G hns hfin.isRowFinite) =
      ENNReal.ofReal (finiteGraphPathEntropy G) := by
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.stdEdgeMetricSpace hfin.isRowFinite
  have : CompactSpace G.toUltragraph.ShiftPoint := G.compactSpace_of_isFinite hfin
  let S := shiftDeaconuRenaultMap G hns hfin.isRowFinite
  exact (DR.topologicalEntropy_eq_metricEntropy_of_compactSpace S
    (shiftDeaconuRenaultMap_dom_eq_univ G hns hfin.isRowFinite)).trans
    (stdEdgeMetricEntropy_eq_of_isFinite hns hfin)
end FiniteGraphEntropy

/-! ### 5. Comparison with the Gurevich Metric and Locally Finite Graph Entropy -/

section GurevichComparison
variable {V E : Type*} {G : DirectedGraph V E}

private lemma abs_inv_sub_inv_le_one (a b : ℕ+) :
    |(1 : ℝ) / ((a : ℕ) : ℝ) - 1 / ((b : ℕ) : ℝ)| ≤ 1 := by
  have hmem (c : ℕ+) : (0 : ℝ) < 1 / ((c : ℕ) : ℝ) ∧ 1 / ((c : ℕ) : ℝ) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.mpr c.pos) (by positivity)⟩
  exact abs_le.mpr ⟨by linarith [hmem a, hmem b], by linarith [hmem a, hmem b]⟩

private lemma inv_sub_inv_ge_of_ne {a b : ℕ+} {M : ℕ} (ha : (a : ℕ) ≤ M) (hne : a ≠ b) :
    (1 : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) <
      |(1 : ℝ) / ((a : ℕ) : ℝ) - 1 / ((b : ℕ) : ℝ)| := by
  have hlt {u v : ℕ+} (hu : (u : ℕ) ≤ M) (huv : u < v) :
      (1 : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) <
        (1 : ℝ) / ((u : ℕ) : ℝ) - 1 / ((v : ℕ) : ℝ) := by
    have hu_pos : (0 : ℝ) < (u : ℕ) := Nat.cast_pos.mpr u.pos
    have hv_pos : (0 : ℝ) < (v : ℕ) := Nat.cast_pos.mpr v.pos
    have hu_le : ((u : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hu
    have hu1 : ((u : ℕ) : ℝ) + 1 ≤ (v : ℕ) := by exact_mod_cast (huv : (u : ℕ) < v)
    calc (1 : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2))
      _ < 1 / (((u : ℕ) : ℝ) * (((u : ℕ) : ℝ) + 1)) :=
          one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
      _ = 1 / ((u : ℕ) : ℝ) - 1 / (((u : ℕ) : ℝ) + 1) := by field_simp; ring
      _ ≤ 1 / ((u : ℕ) : ℝ) - 1 / ((v : ℕ) : ℝ) := by gcongr
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact (hlt ha hab).trans_le (le_abs_self _)
  · rw [abs_sub_comm]; exact (hlt (le_trans (le_of_lt hba) ha) hba).trans_le (le_abs_self _)

private lemma summable_half_pow_succ : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
  simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
  have h : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
    simpa [pow_succ'] using summable_geometric_two.tsum_mul_left (1 / 2 : ℝ)
  rw [h, tsum_geometric_two]; norm_num

/-- For any row-finite directed graph `G` without sinks, edge numbering `h : E ↪ ℕ+`, and
simple-covering enumeration `p` of `G.toUltragraph.Ultrapath`, the ultragraph metric
`G.toUltragraph.ultragraphMetricSpace` is uniformly continuous with respect to the Gurevich metric
`G.gurevichMetricSpace hrf h`. -/
theorem metricUniformlyContWrt_gurevich_ultragraph (hns : G.HasNoSinks) (hrf : G.IsRowFinite)
    (h : E ↪ ℕ+) (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    MetricUniformlyContWrt (G.gurevichMetricSpace hrf h)
      (G.toUltragraph.ultragraphMetricSpace p hp (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hrf)) := by
  classical
  refine metricUniformlyCont_of_dist_iff _ _ fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hEmit_fin : ∀ j : ℕ, (G.toUltragraph.emitted (p j).range).Finite := fun j ↦ by
    have hAfin : (p j).range.Finite :=
      ((G.memSetAlg_iff_finite_nonempty).mp (p j).range_memSetAlg).1
    have hEq : G.toUltragraph.emitted (p j).range =
        ⋃ v ∈ (p j).range, {e : E | G.source e = v} := by ext; simp
    exact hEq ▸ hAfin.biUnion fun v _ ↦ hrf v
  let Fe : Finset E := (Finset.range (k + 1)).biUnion fun j ↦
    (p j).edges.toFinset ∪ (hEmit_fin j).toFinset
  let M : ℕ := Fe.sup fun e ↦ (h e : ℕ)
  let L : ℕ := max 1 ((Finset.range (k + 1)).sup fun j ↦ (p j).length)
  let δ' : ℝ := (1 : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2))
  refine ⟨(1 / 2 : ℝ) ^ L * δ', by positivity, fun x y hdist ↦ ?_⟩
  simp only [gurevichMetricSpace_dist] at hdist; simp only [Ultragraph.ultragraphMetricSpace_dist]
  have hcoord : ∀ i < L, G.edgeAt hrf x i = G.edgeAt hrf y i ∨
      (M < (h (G.edgeAt hrf x i) : ℕ) ∧ M < (h (G.edgeAt hrf y i) : ℕ)) := fun i hi ↦ by
    by_cases heq : G.edgeAt hrf x i = G.edgeAt hrf y i; · exact Or.inl heq
    refine Or.inr ?_
    have hterm_lt :=
      ((summable_gurevichTerm hrf h x y).le_tsum i fun _ _ ↦ by positivity).trans_lt hdist
    have hpow_le : (1 / 2 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have habs_lt : |(1 : ℝ) / ((h (G.edgeAt hrf x i) : ℕ) : ℝ) -
        1 / ((h (G.edgeAt hrf y i) : ℕ) : ℝ)| < δ' :=
      lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)).trans_lt hterm_lt)
        (by positivity)
    have hne_h : h (G.edgeAt hrf x i) ≠ h (G.edgeAt hrf y i) := fun hh ↦ heq (h.injective hh)
    refine ⟨by_contra fun hxM ↦
      not_lt_of_ge (inv_sub_inv_ge_of_ne (not_lt.mp hxM) hne_h).le habs_lt,
      by_contra fun hyM ↦ ?_⟩
    rw [abs_sub_comm] at habs_lt
    exact not_lt_of_ge (inv_sub_inv_ge_of_ne (not_lt.mp hyM) hne_h.symm).le habs_lt
  refine ((G.toUltragraph.ultrapathDist_lt_iff p x y k).mpr fun j hj ↦ ?_).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk)
  have hj_mem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  cases hqj : p j with
  | zero A hA =>
    rw [G.eq_inf_infPathEquiv hrf x, G.eq_inf_infPathEquiv hrf y]
    simp only [Ultragraph.mem_cylinder_zero_inf, toUltragraph_source]
    change G.source (G.edgeAt hrf x 0) ∈ A ↔ G.source (G.edgeAt hrf y 0) ∈ A
    rcases hcoord 0 (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) with heq0 | ⟨hxM, hyM⟩
    · rw [heq0]
    · refine iff_of_false (fun hxA ↦ ?_) (fun hyA ↦ ?_)
      · have heFe : G.edgeAt hrf x 0 ∈ Fe := Finset.mem_biUnion.mpr
          ⟨j, hj_mem, Finset.mem_union.mpr (Or.inr
            ((hEmit_fin j).mem_toFinset.mpr (by simpa [hqj] using hxA)))⟩
        exact not_lt_of_ge (Finset.le_sup (f := fun e ↦ (h e : ℕ)) heFe) hxM
      · have heFe : G.edgeAt hrf y 0 ∈ Fe := Finset.mem_biUnion.mpr
          ⟨j, hj_mem, Finset.mem_union.mpr (Or.inr
            ((hEmit_fin j).mem_toFinset.mpr (by simpa [hqj] using hyA)))⟩
        exact not_lt_of_ge (Finset.le_sup (f := fun e ↦ (h e : ℕ)) heFe) hyM
  | pos β hne hpath B hB hsub =>
    rw [G.cylinder_pos_eq_edgeCylinder β hne hpath B hB hsub,
      G.mem_edgeCylinder_iff_edgeAt hrf, G.mem_edgeCylinder_iff_edgeAt hrf]
    have hpj_len : (p j).length ≤ L :=
      (Finset.le_sup (f := fun i ↦ (p i).length) hj_mem).trans (le_max_right _ _)
    have hβ_len : β.length ≤ L := by
      rw [hqj, Ultragraph.Ultrapath.length_pos] at hpj_len; exact hpj_len
    have hβ_le_M : ∀ i (hi : i < β.length), (h β[i] : ℕ) ≤ M := fun i hi ↦
      Finset.le_sup (f := fun e ↦ (h e : ℕ)) (Finset.mem_biUnion.mpr
        ⟨j, hj_mem, Finset.mem_union.mpr (Or.inl (by simp [hqj]))⟩)
    refine ⟨fun hx i hi ↦ ?_, fun hy i hi ↦ ?_⟩
    · rcases hcoord i (lt_of_lt_of_le hi hβ_len) with heqi | ⟨hxM, _⟩
      · exact heqi.symm.trans (hx i hi)
      · rw [hx i hi] at hxM; exact absurd hxM (not_lt_of_ge (hβ_le_M i hi))
    · rcases hcoord i (lt_of_lt_of_le hi hβ_len) with heqi | ⟨_, hyM⟩
      · exact heqi.trans (hy i hi)
      · rw [hy i hi] at hyM; exact absurd hyM (not_lt_of_ge (hβ_le_M i hi))

private def adjExpand (G : DirectedGraph V E) (S : Set E) : Set E :=
  S ∪ (⋃ e ∈ S, {f : E | G.source f = G.range e}) ∪ (⋃ e ∈ S, {f : E | G.range f = G.source e})

private lemma finite_adjExpand {G : DirectedGraph V E} (hlf : G.IsLocallyFinite) {S : Set E}
    (hS : S.Finite) : (adjExpand G S).Finite :=
  (hS.union (hS.biUnion fun e _ ↦ hlf.1 (G.range e))).union
    (hS.biUnion fun e _ ↦ hlf.2 (G.source e))

private lemma path_subset_iterate_adjExpand {G : DirectedGraph V E} {S : Set E} {β : List E}
    (hpath : G.toUltragraph.IsPath β) {i₀ : ℕ} (hi₀ : i₀ < β.length) (he₀ : β[i₀] ∈ S) :
    ∀ j (hj : j < β.length), β[j] ∈ (adjExpand G)^[β.length] S := by
  have hiter_mono : ∀ {a b : ℕ}, a ≤ b → (adjExpand G)^[a] S ⊆ (adjExpand G)^[b] S := by
    intro a b hab; induction b, hab using Nat.le_induction with
    | base => exact Subset.rfl
    | succ m _ ih =>
      exact ih.trans (Function.iterate_succ' (adjExpand G) m ▸ fun _ he ↦ Or.inl (Or.inl he))
  have hright : ∀ d : ℕ, ∀ (hd : i₀ + d < β.length), β[i₀ + d] ∈ (adjExpand G)^[d] S := fun d ↦ by
    induction d with
    | zero => intro _; simpa using he₀
    | succ d ih =>
      intro hd; rw [Function.iterate_succ_apply']
      exact Or.inl (Or.inr (mem_iUnion₂.mpr
        ⟨β[i₀ + d], ih (Nat.lt_of_succ_lt hd), (G.toUltragraph_isPath_iff.mp hpath) (i₀ + d) hd⟩))
  have hleft : ∀ d : ℕ, d ≤ i₀ → β[i₀ - d]'(by omega) ∈ (adjExpand G)^[d] S := fun d ↦ by
    induction d with
    | zero => intro _; simpa using he₀
    | succ d ih =>
      intro hd; rw [Function.iterate_succ_apply']
      refine Or.inr (mem_iUnion₂.mpr ⟨β[i₀ - d]'(by omega), ih (Nat.le_of_succ_le hd), ?_⟩)
      have hstep := (G.toUltragraph_isPath_iff.mp hpath) (i₀ - (d + 1)) (by omega)
      have hidx : β[i₀ - (d + 1) + 1]'(by omega) = β[i₀ - d]'(by omega) := by congr 1; omega
      rw [hidx] at hstep; exact hstep.symm
  intro j hj
  by_cases hij : i₀ ≤ j
  · have hget : β[i₀ + (j - i₀)]'(by omega) = β[j] := by congr 1; omega
    exact hiter_mono (by omega) (hget ▸ hright (j - i₀) (by omega))
  · have hget : β[i₀ - (i₀ - j)]'(by omega) = β[j] := by congr 1; omega
    exact hiter_mono (by omega) (hget ▸ hleft (i₀ - j) (by omega))

/-- When the directed graph `G` is locally finite and has no sinks, the ultragraph metric
`G.toUltragraph.ultragraphMetricSpace` and the Gurevich metric `G.gurevichMetricSpace` are
uniformly equivalent for every edge numbering `h : E ↪ ℕ+` and every simple-covering enumeration
`p` of `G.toUltragraph.Ultrapath`. -/
theorem metricsUniformlyEquiv_ultragraph_gurevich_of_isLocallyFinite (hns : G.HasNoSinks)
    (hlf : G.IsLocallyFinite) (h : E ↪ ℕ+) (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    MetricsUniformlyEquiv
      (G.toUltragraph.ultragraphMetricSpace p hp (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hlf.isRowFinite))
      (G.gurevichMetricSpace hlf.isRowFinite h) := by
  classical
  refine ⟨metricUniformlyCont_of_dist_iff _ _ fun ε hε ↦ ?_,
    metricUniformlyContWrt_gurevich_ultragraph hns hlf.isRowFinite h p hp⟩
  obtain ⟨L, hL⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  let k : ℕ := k0 + 1
  have hk_pow : (1 / 2 : ℝ) ^ k < ε / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k0)).trans_lt hk0
  let E₀ : Set E := {e : E | (h e : ℕ) ≤ L + 1}
  have hE₀_fin : E₀.Finite :=
    ((Finset.range (L + 2)).finite_toSet.preimage
      (PNat.coe_injective.comp h.injective).injOn).subset fun _ he ↦
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  let Ek : Set E := (adjExpand G)^[k] E₀
  have hEk_fin : Ek.Finite := by
    have hiter : ∀ m : ℕ, ((adjExpand G)^[m] E₀).Finite := fun m ↦ by
      induction m with
      | zero => simpa using hE₀_fin
      | succ m ih => rw [Function.iterate_succ_apply']; exact finite_adjExpand hlf ih
    exact hiter k
  let W : Type _ := Fin k → Ek
  let toUp : W → Set G.toUltragraph.Ultrapath := fun w ↦
    let β : List E := List.ofFn fun i : Fin k ↦ (w i).1
    if hβ : β ≠ [] ∧ G.toUltragraph.IsPath β then
      {Ultragraph.Ultrapath.pos β hβ.1 hβ.2 {G.range (β.getLast hβ.1)} (.singleton _) (by simp)}
    else ∅
  have : Finite Ek := hEk_fin.to_subtype
  let Aset : Set G.toUltragraph.Ultrapath := ⋃ w : W, toUp w
  have hA_fin : Aset.Finite := Set.finite_iUnion fun _ ↦ by dsimp only [toUp]; split_ifs <;> simp
  have hA_simp : ∀ q ∈ Aset, q.IsSimple := fun q hq ↦ by
    rcases mem_iUnion.mp hq with ⟨w, hw⟩; dsimp only [toUp] at hw
    split_ifs at hw with hβ <;> [exact mem_singleton_iff.mp hw ▸ Or.inl ⟨_, rfl⟩; exact hw.elim]
  choose idx hidx using fun q : Aset ↦ hp q.1 (hA_simp q.1 q.2)
  have : Finite Aset := hA_fin.to_subtype; cases nonempty_fintype Aset
  let M : ℕ := Finset.univ.sup idx
  refine ⟨(1 / 2 : ℝ) ^ (M + 1), by positivity, fun x y hdist ↦ ?_⟩
  simp only [Ultragraph.ultragraphMetricSpace_dist] at hdist; simp only [gurevichMetricSpace_dist]
  have htail : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k + 1) *
      |(1 : ℝ) / ((h (G.edgeAt hlf.isRowFinite x (j + k)) : ℕ) : ℝ) -
        1 / ((h (G.edgeAt hlf.isRowFinite y (j + k)) : ℕ) : ℝ)|) < ε / 2 := by
    refine ((((summable_gurevichTerm hlf.isRowFinite h x y).comp_injective
      (add_left_injective k)).tsum_le_tsum (fun _ ↦ ?_)
      (summable_half_pow_succ.mul_left ((1 / 2 : ℝ) ^ k))).trans_eq
      (by rw [summable_half_pow_succ.tsum_mul_left, tsum_half_pow_succ, mul_one])).trans_lt hk_pow
    refine (mul_le_mul_of_nonneg_left (abs_inv_sub_inv_le_one _ _) (by positivity)).trans_eq ?_
    dsimp only; rw [mul_one, ← pow_add]; congr 1; omega
  rw [gurevichDist_def, ← (summable_gurevichTerm hlf.isRowFinite h x y).sum_add_tsum_nat_add k]
  have hprefix_eq_of_mem : ∀ z₁ z₂ : G.toUltragraph.ShiftPoint,
      G.toUltragraph.ultrapathDist p z₁ z₂ < (1 / 2 : ℝ) ^ (M + 1) →
      (∃ i < k, G.edgeAt hlf.isRowFinite z₁ i ∈ E₀) →
      ∀ i < k, G.edgeAt hlf.isRowFinite z₁ i = G.edgeAt hlf.isRowFinite z₂ i := by
    intro z₁ z₂ hz ⟨i₀, hi₀, he₀⟩
    let β : List E := z₁.prefixList k
    have hβ_def : β = List.ofFn fun j : Fin k ↦ G.edgeAt hlf.isRowFinite z₁ j :=
      G.prefixList_eq_ofFn_edgeAt hlf.isRowFinite z₁ k
    have hβ_len : β.length = k := by rw [hβ_def, List.length_ofFn]
    have hβ_ne : β ≠ [] := fun h0 ↦ by
      have := congrArg List.length h0; rw [hβ_len] at this; simp [k] at this
    have hβ_path : G.toUltragraph.IsPath β := z₁.prefixList_isPath k
    have hβ_get : ∀ j (hj : j < k), β[j]'(hβ_len ▸ hj) = G.edgeAt hlf.isRowFinite z₁ j := by
      intro j hj
      have h1 := congrArg (fun l : List E ↦ l[j]?) hβ_def
      rw [List.getElem?_eq_getElem (hβ_len ▸ hj), List.getElem?_ofFn, dite_eq_left hj] at h1
      exact Option.some.inj h1
    have hall_Ek : ∀ j (hj : j < k), G.edgeAt hlf.isRowFinite z₁ j ∈ Ek := fun j hj ↦ by
      have he₀' : β[i₀]'(hβ_len ▸ hi₀) ∈ E₀ := (hβ_get i₀ hi₀).symm ▸ he₀
      have hmem : β[j]'(hβ_len ▸ hj) ∈ (adjExpand G)^[β.length] E₀ :=
        path_subset_iterate_adjExpand hβ_path (hβ_len ▸ hi₀) he₀' j (hβ_len ▸ hj)
      have hset_eq : (adjExpand G)^[β.length] E₀ = Ek := by rw [hβ_len]
      rw [hset_eq, hβ_get j hj] at hmem; exact hmem
    let w : W := fun j ↦ ⟨G.edgeAt hlf.isRowFinite z₁ j.1, hall_Ek j.1 j.2⟩
    have hβ_w : List.ofFn (fun j : Fin k ↦ (w j).1) = β := hβ_def.symm
    let q : G.toUltragraph.Ultrapath :=
      .pos β hβ_ne hβ_path {G.range (β.getLast hβ_ne)} (.singleton _) (by simp)
    let qSub : Aset := ⟨q, mem_iUnion.mpr ⟨w, by
      dsimp only [toUp]; rw [dite_eq_left (hβ_w ▸ ⟨hβ_ne, hβ_path⟩)]
      refine mem_singleton_iff.mpr (Ultragraph.Ultrapath.ext ?_ ?_)
      · rw [Ultragraph.Ultrapath.edges_pos, Ultragraph.Ultrapath.edges_pos, hβ_w]
      · rw [Ultragraph.Ultrapath.range_pos, Ultragraph.Ultrapath.range_pos]
        congr 2; exact List.getLast_congr _ _ hβ_w.symm⟩⟩
    have hiff := (G.toUltragraph.ultrapathDist_lt_iff p z₁ z₂ M).mp hz (idx qSub)
      (Finset.le_sup (f := idx) (Finset.mem_univ qSub))
    rw [hidx qSub] at hiff
    have hz₁_cyl : z₁ ∈ G.toUltragraph.cylinder q := by
      rw [G.cylinder_pos_eq_edgeCylinder β hβ_ne hβ_path _ _ _, mem_edgeCylinder, hβ_len]
    have hz₂_cyl := hiff.mp hz₁_cyl
    rw [G.cylinder_pos_eq_edgeCylinder β hβ_ne hβ_path _ _ _,
      G.mem_edgeCylinder_iff_edgeAt hlf.isRowFinite] at hz₂_cyl
    intro i hi
    exact (hβ_get i hi).symm.trans (hz₂_cyl i (hβ_len ▸ hi)).symm
  by_cases hxE : ∃ i < k, G.edgeAt hlf.isRowFinite x i ∈ E₀
  · have hpre := hprefix_eq_of_mem x y hdist hxE
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]; simp, zero_add]
    exact htail.trans (half_lt_self hε)
  · by_cases hyE : ∃ i < k, G.edgeAt hlf.isRowFinite y i ∈ E₀
    · have hpre := hprefix_eq_of_mem y x (G.toUltragraph.ultrapathDist_comm p x y ▸ hdist) hyE
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]; simp, zero_add]
      exact htail.trans (half_lt_self hε)
    · push Not at hxE hyE
      have hterm_le : ∀ i ∈ Finset.range k,
          |(1 : ℝ) / ((h (G.edgeAt hlf.isRowFinite x i) : ℕ) : ℝ) -
            1 / ((h (G.edgeAt hlf.isRowFinite y i) : ℕ) : ℝ)| ≤ ε / 2 := fun i hi ↦ by
        have hx_inv : (1 : ℝ) / ((h (G.edgeAt hlf.isRowFinite x i) : ℕ) : ℝ) < ε / 2 :=
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (not_le.mp (hxE i (Finset.mem_range.mp hi))).le)).trans_lt hL
        have hy_inv : (1 : ℝ) / ((h (G.edgeAt hlf.isRowFinite y i) : ℕ) : ℝ) < ε / 2 :=
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (not_le.mp (hyE i (Finset.mem_range.mp hi))).le)).trans_lt hL
        have hx_pos : (0 : ℝ) < 1 / ((h (G.edgeAt hlf.isRowFinite x i) : ℕ) : ℝ) := by positivity
        have hy_pos : (0 : ℝ) < 1 / ((h (G.edgeAt hlf.isRowFinite y i) : ℕ) : ℝ) := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum_pow : (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1)) ≤ 1 :=
        (summable_half_pow_succ.sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity).trans_eq
          tsum_half_pow_succ
      have hhead_le :=
        calc (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) *
              |(1 : ℝ) / ((h (G.edgeAt hlf.isRowFinite x i) : ℕ) : ℝ) -
                1 / ((h (G.edgeAt hlf.isRowFinite y i) : ℕ) : ℝ)|)
            ≤ ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) * (ε / 2) :=
              Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_left (hterm_le i hi) (by positivity)
          _ = (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hsum_pow (by positivity)
          _ = ε / 2 := one_mul _
      linarith

/-- For any locally finite directed graph `G` without sinks, edge numbering `h : E ↪ ℕ+`, and
simple-covering enumeration `p` of `G.toUltragraph.Ultrapath`, the Bowen metric entropy
`ultragraphMetricEntropy G` under the ultragraph metric coincides with the Bowen–Gurevich metric
entropy `gurevichMetricEntropy G` under `G.gurevichMetricSpace`. -/
theorem ultragraphMetricEntropy_eq_gurevich_of_isLocallyFinite (hns : G.HasNoSinks)
    (hlf : G.IsLocallyFinite) (h : E ↪ ℕ+) (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    ultragraphMetricEntropy G hns hlf.isRowFinite p hp =
      gurevichMetricEntropy G hns hlf.isRowFinite h :=
  DR.metricEntropy_eq_of_metricsUniformlyEquiv
    (metricsUniformlyEquiv_ultragraph_gurevich_of_isLocallyFinite hns hlf h p hp)
    rfl (fun _ _ ↦ rfl)

end GurevichComparison

end GraphShift

end Papers.arxiv_2301_09238
