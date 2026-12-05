module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Graph-theoretic insights on the constructability of complex entangled states",
   arXiv:2304.06407, https://arxiv.org/abs/2304.06407, DOI:
   https://doi.org/10.22331/q-2024-07-03-1396. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06407.Defs

import Mathlib.Data.Finset.Card

/-!
# Edge Pruning for Valid Experiment Graphs (Section 3)

This module formalizes Section 3 (`\label{prelim}`, `main.tex:229-281`) of L. Sunil Chandran and
Rishikesh Gajjala, *"Graph-theoretic insights on the constructability of complex entangled states"*
(`arXiv:2304.06407`, `main.tex`).

## Main results

* `Papers.arxiv_2304_06407.ExperimentGraph.isEdgeMinimum_isMatchingCovered`:
  Observation (`main.tex:239-244`) — edge-minimum valid experiment graphs are matching covered.
* `Papers.arxiv_2304_06407.ExperimentGraph.exists_monochromatic_edge_of_mem_feasibleMonoColors`:
  Observation (`\label{obs:monoedge}`, `main.tex:247-253`) — for every vertex `v` and feasible
  monochromatic color `i`, there is a monochromatic edge of color `i` incident on `v`.
* `Papers.arxiv_2304_06407.ExperimentGraph.mem_feasibleMonoColors_of_isEdgeMinimum`:
  inline edge-pruning claim (`main.tex:236`) — in an edge-minimum valid experiment graph, every
  half-edge color belongs to `feasibleMonoColors`.
* `Papers.arxiv_2304_06407.ExperimentGraph.pruneAtVertex_isValid`:
  Observation (`main.tex:265-278`) — pruning other edges of color `c(e)` incident on `v` yields a
  valid experiment graph of the same dimension.
* `Papers.arxiv_2304_06407.ExperimentGraph.isColorIsolated_of_colorDegree_eq_one`:
  Lemma (`\label{c_isolated_edges}`, `main.tex:257-281`) — in an edge-minimum valid experiment
  graph, if `e` is incident on `u` with `d(u, c(e, u)) = 1`, then `e` is color-isolated.
-/

public section

namespace Papers.arxiv_2304_06407

namespace ExperimentGraph

universe u

variable {V : Type u}

/-- Helper: if `H ≤ G.graph` and `e₀ ∈ G.graph.edgeSet \ H.edgeSet`, then
`(G.restrictSubgraph H hHG).edgeCount < G.edgeCount`. -/
private theorem restrictSubgraph_edgeCount_lt [Fintype V] (G : ExperimentGraph V)
    {H : SimpleGraph V} (hHG : H ≤ G.graph) {e₀ : Sym2 V}
    (he₀G : e₀ ∈ G.graph.edgeSet) (he₀H : e₀ ∉ H.edgeSet) :
    (G.restrictSubgraph H hHG).edgeCount < G.edgeCount := by
  rw [edgeCount_eq_card, edgeCount_eq_card]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun e he ↦ ?_, fun hEq ↦ ?_⟩
  · rw [mem_edgeFinset_iff] at he ⊢
    exact SimpleGraph.edgeSet_mono hHG he
  · have hmem : e₀ ∈ (G.restrictSubgraph H hHG).edgeFinset := by
      rw [hEq, mem_edgeFinset_iff]
      exact he₀G
    exact he₀H (((G.restrictSubgraph H hHG).mem_edgeFinset_iff e₀).mp hmem)

/-- The underlying graph obtained by removing all redundant edges (edges not contained in any
perfect matching of `G`, `main.tex:238`). -/
def matchingCoveredSimpleGraph (G : ExperimentGraph V) : SimpleGraph V where
  Adj u v := G.graph.Adj u v ∧ ∃ P : Finset (Sym2 V), G.IsPerfectMatching P ∧ s(u, v) ∈ P
  symm := ⟨fun _ _ ⟨h, P, hP, he⟩ ↦ ⟨h.symm, P, hP, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.graph.loopless.irrefl _ h⟩

/-- `matchingCoveredSimpleGraph G` is a subgraph of `G.graph`. -/
theorem matchingCoveredSimpleGraph_le (G : ExperimentGraph V) :
    G.matchingCoveredSimpleGraph ≤ G.graph :=
  fun _ _ h ↦ h.1

/-- Membership in `(matchingCoveredSimpleGraph G).edgeSet`. -/
theorem mem_matchingCoveredSimpleGraph_edgeSet (G : ExperimentGraph V) (e : Sym2 V) :
    e ∈ G.matchingCoveredSimpleGraph.edgeSet ↔
      e ∈ G.graph.edgeSet ∧ ∃ P : Finset (Sym2 V), G.IsPerfectMatching P ∧ e ∈ P := by
  induction e using Sym2.ind with
  | _ u v => rfl

/-- The maximum matching-covered subgraph of `G` (`main.tex:238`). -/
def matchingCoveredSubgraph (G : ExperimentGraph V) : ExperimentGraph V :=
  G.restrictSubgraph G.matchingCoveredSimpleGraph G.matchingCoveredSimpleGraph_le

/-- Observation (`main.tex:239-244`): every edge-minimum valid experiment graph is matching
covered. -/
theorem isEdgeMinimum_isMatchingCovered [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) : G.IsMatchingCovered := by
  rw [isMatchingCovered_iff]
  intro e₀ he₀
  by_contra hred
  let H := G.matchingCoveredSubgraph
  have hmatch : ∀ vc : V → ℕ, H.matchingsOfColoring vc = G.matchingsOfColoring vc := by
    intro vc
    ext P
    simp only [mem_matchingsOfColoring_iff, H, matchingCoveredSubgraph,
      restrictSubgraph_inducesColoring_iff, and_iff_left_iff_imp]
    intro hP e heP
    rw [mem_matchingCoveredSimpleGraph_edgeSet]
    exact ⟨hP.isPerfectMatching.subset_edgeSet heP, P, hP.isPerfectMatching, heP⟩
  have hfeas : ∀ vc : V → ℕ, H.IsFeasibleColoring vc ↔ G.IsFeasibleColoring vc := by
    intro vc
    simp only [isFeasibleColoring_iff_nonempty, hmatch vc]
  have hweight : ∀ vc : V → ℕ, H.coloringWeight vc = G.coloringWeight vc := by
    intro vc
    rw [coloringWeight_eq_sum, coloringWeight_eq_sum, hmatch vc]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPM := ((G.mem_matchingsOfColoring_iff vc P).mp hP).isPerfectMatching
    exact G.restrictSubgraph_matchingWeight G.matchingCoveredSimpleGraph_le fun e heP ↦
      (G.mem_matchingCoveredSimpleGraph_edgeSet e).mpr ⟨hPM.subset_edgeSet heP, P, hPM, heP⟩
  have hHval : H.IsValid := by
    rw [isValid_iff]
    refine ⟨fun vc hf hm ↦ ?_, fun vc hnm ↦ ?_⟩
    · rw [hweight vc]
      exact hmin.isValid.mono_weight_eq_one ((hfeas vc).mp hf) hm
    · rw [hweight vc]
      exact hmin.isValid.nonmono_weight_eq_zero hnm
  have hHdim : H.dimension = G.dimension := by
    rw [hHval.dimension_eq_ncard, hmin.isValid.dimension_eq_ncard]
    congr 1
    ext vc
    simp only [mem_feasibleMonoColorings_iff, hfeas vc]
  have he₀H : e₀ ∉ G.matchingCoveredSimpleGraph.edgeSet := by
    rw [mem_matchingCoveredSimpleGraph_edgeSet]
    exact fun ⟨_, h⟩ ↦ hred h
  have hlt : H.edgeCount < G.edgeCount :=
    G.restrictSubgraph_edgeCount_lt G.matchingCoveredSimpleGraph_le he₀ he₀H
  have hle : G.edgeCount ≤ H.edgeCount := hmin.edgeCount_le hHval hHdim
  omega

/-- Observation (`\label{obs:monoedge}`, `main.tex:247-253`): for any vertex `v` and any feasible
monochromatic color `i ∈ G.feasibleMonoColors`, there exists a monochromatic edge `e` incident on
`v` of color `i`. -/
theorem exists_monochromatic_edge_of_mem_feasibleMonoColors [Fintype V] [Nonempty V]
    (G : ExperimentGraph V) (v : V) {i : ℕ} (hi : i ∈ G.feasibleMonoColors) :
    ∃ e : Sym2 V, G.IsMonoEdgeOfColor e i ∧ v ∈ e := by
  obtain ⟨P, hP⟩ := (G.isFeasibleColoring_iff _).mp ((G.mem_feasibleMonoColors_iff i).mp hi)
  obtain ⟨e, heP, hv⟩ := hP.isPerfectMatching.exists_mem v
  refine ⟨e, (G.isMonoEdgeOfColor_iff e i).mpr
    ⟨hP.isPerfectMatching.subset_edgeSet heP, fun w hw ↦
      hP.colorAt_eq heP (hP.isPerfectMatching.subset_edgeSet heP) hw⟩, hv⟩

/-- Consequence of `obs:monoedge`: every feasible monochromatic color has color degree at least `1`
at every vertex. -/
theorem one_le_colorDegree_of_mem_feasibleMonoColors [Fintype V] [Nonempty V]
    (G : ExperimentGraph V) (v : V) {i : ℕ} (hi : i ∈ G.feasibleMonoColors) :
    1 ≤ G.colorDegree v i := by
  obtain ⟨e, hmono, hv⟩ := G.exists_monochromatic_edge_of_mem_feasibleMonoColors v hi
  rw [G.colorDegree_eq_card_incidentColorEdges v i]
  exact Finset.card_pos.mpr
    ⟨e, (G.mem_incidentColorEdges_iff v i e).mpr
      ⟨hmono.mem_edgeSet, hv, hmono.colorAt_eq hmono.mem_edgeSet hv⟩⟩

/-- Subgraph obtained by deleting all edges having at least one half colored `i` (`main.tex:236`).
-/
private def deleteColorSimpleGraph (G : ExperimentGraph V) (i : ℕ) : SimpleGraph V where
  Adj u v :=
    ∃ h : G.graph.Adj u v, G.halfColor ⟨(u, v), h⟩ ≠ i ∧ G.halfColor ⟨(v, u), h.symm⟩ ≠ i
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.graph.loopless.irrefl _ h⟩

private theorem deleteColorSimpleGraph_le (G : ExperimentGraph V) (i : ℕ) :
    G.deleteColorSimpleGraph i ≤ G.graph :=
  fun _ _ ⟨h, _⟩ ↦ h

private theorem mem_deleteColorSimpleGraph_edgeSet (G : ExperimentGraph V) (i : ℕ) (e : Sym2 V) :
    e ∈ (G.deleteColorSimpleGraph i).edgeSet ↔
      ∃ he : e ∈ G.graph.edgeSet, ∀ (w : V) (hw : w ∈ e), G.colorAt he hw ≠ i := by
  induction e using Sym2.ind with
  | _ u v =>
    change (∃ h : G.graph.Adj u v,
      G.halfColor ⟨(u, v), h⟩ ≠ i ∧ G.halfColor ⟨(v, u), h.symm⟩ ≠ i) ↔ _
    constructor
    · rintro ⟨h, h1, h2⟩
      refine ⟨G.graph.mem_edgeSet.mpr h, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · rw [G.colorAt_mk_left h]; exact h1
      · rw [G.colorAt_mk_right h]; exact h2
    · rintro ⟨he, hall⟩
      have h : G.graph.Adj u v := G.graph.mem_edgeSet.mp he
      refine ⟨h, ?_, ?_⟩
      · rw [← G.colorAt_mk_left h]
        exact hall u (Sym2.mem_mk_left u v)
      · rw [← G.colorAt_mk_right h]
        exact hall v (Sym2.mem_mk_right u v)

/-- Inline claim (`main.tex:236`): in an edge-minimum valid experiment graph, every color
appearing on any half-edge of `G` is a feasible monochromatic color. -/
theorem mem_feasibleMonoColors_of_isEdgeMinimum [Fintype V] [Nonempty V]
    {G : ExperimentGraph V} (hmin : G.IsEdgeMinimum) (d : G.graph.Dart) :
    G.halfColor d ∈ G.feasibleMonoColors := by
  set i := G.halfColor d
  by_contra hni
  have hnotfeas : ¬ G.IsFeasibleColoring (fun _ ↦ i) := by
    rwa [G.mem_feasibleMonoColors_iff i] at hni
  let H := G.restrictSubgraph (G.deleteColorSimpleGraph i) (G.deleteColorSimpleGraph_le i)
  have hno_hit : ∀ vc : V → ℕ, (∃ w, vc w = i) → ¬ H.IsFeasibleColoring vc := by
    rintro vc ⟨w, hw⟩ hfeas
    obtain ⟨P, hP⟩ := (H.isFeasibleColoring_iff vc).mp hfeas
    obtain ⟨e, heP, hwe⟩ := hP.isPerfectMatching.exists_mem w
    have heH : e ∈ (G.deleteColorSimpleGraph i).edgeSet := hP.isPerfectMatching.subset_edgeSet heP
    obtain ⟨_, hall⟩ := (G.mem_deleteColorSimpleGraph_edgeSet i e).mp heH
    have hc := hP.colorAt_eq heP heH hwe
    rw [G.restrictSubgraph_colorAt (G.deleteColorSimpleGraph_le i) heH hwe] at hc
    exact hall w hwe (hc.trans hw)
  have hsame : ∀ vc : V → ℕ, (∀ w, vc w ≠ i) →
      H.matchingsOfColoring vc = G.matchingsOfColoring vc := by
    intro vc hvc
    ext P
    simp only [mem_matchingsOfColoring_iff, H, restrictSubgraph_inducesColoring_iff,
      and_iff_left_iff_imp]
    intro hP e heP
    rw [mem_deleteColorSimpleGraph_edgeSet]
    refine ⟨hP.isPerfectMatching.subset_edgeSet heP, fun w hwe ↦ ?_⟩
    rw [hP.colorAt_eq heP (hP.isPerfectMatching.subset_edgeSet heP) hwe]
    exact hvc w
  have hweight_same : ∀ vc : V → ℕ, (∀ w, vc w ≠ i) →
      H.coloringWeight vc = G.coloringWeight vc := by
    intro vc hvc
    rw [coloringWeight_eq_sum, coloringWeight_eq_sum, hsame vc hvc]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hP' := (G.mem_matchingsOfColoring_iff vc P).mp hP
    exact G.restrictSubgraph_matchingWeight (G.deleteColorSimpleGraph_le i) fun e heP ↦
      (G.mem_deleteColorSimpleGraph_edgeSet i e).mpr
        ⟨hP'.isPerfectMatching.subset_edgeSet heP, fun w hwe ↦ by
          rw [hP'.colorAt_eq heP (hP'.isPerfectMatching.subset_edgeSet heP) hwe]
          exact hvc w⟩
  have hHval : H.IsValid := by
    rw [isValid_iff]
    refine ⟨fun vc hf hm ↦ ?_, fun vc hnm ↦ ?_⟩
    · by_cases hit : ∃ w, vc w = i
      · exact (hno_hit vc hit hf).elim
      · push Not at hit
        rw [hweight_same vc hit]
        exact hmin.isValid.mono_weight_eq_one ((G.isFeasibleColoring_iff_nonempty vc).mpr
          (by rw [← hsame vc hit]; exact (H.isFeasibleColoring_iff_nonempty vc).mp hf)) hm
    · by_cases hit : ∃ w, vc w = i
      · exact H.coloringWeight_eq_zero_of_not_feasible (hno_hit vc hit)
      · push Not at hit
        rw [hweight_same vc hit]
        exact hmin.isValid.nonmono_weight_eq_zero hnm
  have hHdim : H.dimension = G.dimension := by
    rw [hHval.dimension_eq_ncard, hmin.isValid.dimension_eq_ncard]
    congr 1
    ext vc
    simp only [mem_feasibleMonoColorings_iff]
    constructor
    · rintro ⟨hf, hm⟩
      by_cases hit : ∃ w, vc w = i
      · exact (hno_hit vc hit hf).elim
      · push Not at hit
        refine ⟨(G.isFeasibleColoring_iff_nonempty vc).mpr ?_, hm⟩
        rw [← hsame vc hit]
        exact (H.isFeasibleColoring_iff_nonempty vc).mp hf
    · rintro ⟨hf, hm⟩
      by_cases hit : ∃ w, vc w = i
      · obtain ⟨w₀, hw₀⟩ := hit
        have hconst : vc = fun _ ↦ i := by
          funext w
          exact ((Graph.isMonochromaticColoring_def vc).mp hm w w₀).trans hw₀
        exact (hnotfeas (hconst ▸ hf)).elim
      · push Not at hit
        refine ⟨(H.isFeasibleColoring_iff_nonempty vc).mpr ?_, hm⟩
        rw [hsame vc hit]
        exact (G.isFeasibleColoring_iff_nonempty vc).mp hf
  have hdG : d.edge ∈ G.graph.edgeSet := G.graph.mem_edgeSet.mpr d.adj
  have hdH : d.edge ∉ (G.deleteColorSimpleGraph i).edgeSet := by
    rw [mem_deleteColorSimpleGraph_edgeSet]
    rintro ⟨he, hall⟩
    have h1 := hall d.fst (Sym2.mem_mk_left d.fst d.snd)
    rw [G.colorAt_dart d he (Sym2.mem_mk_left d.fst d.snd)] at h1
    exact h1 rfl
  have hlt : H.edgeCount < G.edgeCount :=
    G.restrictSubgraph_edgeCount_lt (G.deleteColorSimpleGraph_le i) hdG hdH
  have hle : G.edgeCount ≤ H.edgeCount := hmin.edgeCount_le hHval hHdim
  omega

/-- Underlying simple graph of `G'`, obtained by removing every edge `e' ≠ {u, v}` incident on `v`
with `c(e', v) = i` (`main.tex:263`). -/
def pruneAtVertexSimpleGraph (G : ExperimentGraph V) (u v : V) (i : ℕ) : SimpleGraph V where
  Adj a b :=
    ∃ h : G.graph.Adj a b,
      ¬ (s(a, b) ≠ s(u, v) ∧
        ((a = v ∧ G.halfColor ⟨(a, b), h⟩ = i) ∨ (b = v ∧ G.halfColor ⟨(b, a), h.symm⟩ = i)))
  symm := ⟨fun a b ⟨h, hkeep⟩ ↦ by
    refine ⟨h.symm, fun ⟨hne, hor⟩ ↦ hkeep ⟨by rwa [Sym2.eq_swap], ?_⟩⟩
    rcases hor with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.graph.loopless.irrefl _ h⟩

/-- `pruneAtVertexSimpleGraph G u v i` is a subgraph of `G.graph`. -/
theorem pruneAtVertexSimpleGraph_le (G : ExperimentGraph V) (u v : V) (i : ℕ) :
    G.pruneAtVertexSimpleGraph u v i ≤ G.graph :=
  fun _ _ ⟨h, _⟩ ↦ h

/-- Membership characterization for `(G.pruneAtVertexSimpleGraph u v i).edgeSet`. -/
theorem mem_pruneAtVertexSimpleGraph_edgeSet (G : ExperimentGraph V) (u v : V) (i : ℕ)
    (e : Sym2 V) :
    e ∈ (G.pruneAtVertexSimpleGraph u v i).edgeSet ↔
      ∃ he : e ∈ G.graph.edgeSet,
        ¬ (e ≠ s(u, v) ∧ ∃ hv : v ∈ e, G.colorAt he hv = i) := by
  induction e using Sym2.ind with
  | _ a b =>
    change (∃ h : G.graph.Adj a b, ¬ (s(a, b) ≠ s(u, v) ∧ _)) ↔ _
    constructor
    · rintro ⟨h, hkeep⟩
      refine ⟨G.graph.mem_edgeSet.mpr h, fun ⟨hne, hv, hc⟩ ↦ hkeep ⟨hne, ?_⟩⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · left
        exact ⟨rfl, by rwa [← G.colorAt_mk_left h]⟩
      · right
        exact ⟨rfl, by rwa [← G.colorAt_mk_right h]⟩
    · rintro ⟨he, hkeep⟩
      have h : G.graph.Adj a b := G.graph.mem_edgeSet.mp he
      refine ⟨h, fun ⟨hne, hor⟩ ↦ hkeep ⟨hne, ?_⟩⟩
      rcases hor with ⟨ha, hc⟩ | ⟨hb, hc⟩
      · subst ha
        exact ⟨Sym2.mem_mk_left a b, by rwa [G.colorAt_mk_left h]⟩
      · subst hb
        exact ⟨Sym2.mem_mk_right a b, by rwa [G.colorAt_mk_right h]⟩

/-- The pruned experiment graph `G'` obtained by removing all edges `e' ≠ {u, v}` incident on `v`
with `c(e', v) = i` (`main.tex:263`). -/
def pruneAtVertex (G : ExperimentGraph V) (u v : V) (i : ℕ) : ExperimentGraph V :=
  G.restrictSubgraph (G.pruneAtVertexSimpleGraph u v i) (G.pruneAtVertexSimpleGraph_le u v i)

/-- Key structural step in the proof of Lemma `c_isolated_edges` (`main.tex:272-274`): any perfect
matching `P` of `G` not contained in `G' = G.pruneAtVertex u v i` induces a vertex coloring `vc`
with `vc v = i` and `vc u ≠ i`, and such a coloring is infeasible in `G'`. -/
private theorem pruneAtVertex_removed_matching_infeasible [Fintype V] (G : ExperimentGraph V)
    {u v : V} {i : ℕ} (hmono : G.IsMonoEdgeOfColor s(u, v) i) (hdu : G.colorDegree u i = 1)
    {P : Finset (Sym2 V)} {vc : V → ℕ} (hP : G.InducesColoring P vc)
    (hnotG' : ¬ ∀ e ∈ P, e ∈ (G.pruneAtVertexSimpleGraph u v i).edgeSet) :
    vc v = i ∧ vc u ≠ i ∧ ¬ (G.pruneAtVertex u v i).IsFeasibleColoring vc := by
  push Not at hnotG'
  obtain ⟨e', he'P, he'not⟩ := hnotG'
  have he'G : e' ∈ G.graph.edgeSet := hP.isPerfectMatching.subset_edgeSet he'P
  rw [mem_pruneAtVertexSimpleGraph_edgeSet] at he'not
  push Not at he'not
  obtain ⟨hne, hv_e', hc_e'⟩ := he'not he'G
  have hvcv : vc v = i := (hP.colorAt_eq he'P he'G hv_e').symm.trans hc_e'
  have henotP : s(u, v) ∉ P := fun hmem ↦
    hne (hP.isPerfectMatching.eq_of_mem_of_mem he'P hmem hv_e' (Sym2.mem_mk_right u v))
  have hvcu : vc u ≠ i := by
    intro hEq
    obtain ⟨f, hfP, huf⟩ := hP.isPerfectMatching.exists_mem u
    have hfG : f ∈ G.graph.edgeSet := hP.isPerfectMatching.subset_edgeSet hfP
    have hcf : G.colorAt hfG huf = i := (hP.colorAt_eq hfP hfG huf).trans hEq
    have hf_inc : f ∈ G.incidentColorEdges u i :=
      (G.mem_incidentColorEdges_iff u i f).mpr ⟨hfG, huf, hcf⟩
    have huv_inc : s(u, v) ∈ G.incidentColorEdges u i :=
      (G.mem_incidentColorEdges_iff u i s(u, v)).mpr
        ⟨hmono.mem_edgeSet, Sym2.mem_mk_left u v,
          hmono.colorAt_eq hmono.mem_edgeSet (Sym2.mem_mk_left u v)⟩
    have hcard1 : (G.incidentColorEdges u i).card = 1 := by
      rw [← G.colorDegree_eq_card_incidentColorEdges u i, hdu]
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
    have hfg : f = g := Finset.mem_singleton.mp (hg ▸ hf_inc)
    have huvg : s(u, v) = g := Finset.mem_singleton.mp (hg ▸ huv_inc)
    exact henotP (hfg.trans huvg.symm ▸ hfP)
  refine ⟨hvcv, hvcu, ?_⟩
  intro hfeas'
  obtain ⟨P', hP'⟩ := ((G.pruneAtVertex u v i).isFeasibleColoring_iff vc).mp hfeas'
  obtain ⟨f, hfP', hvf⟩ := hP'.isPerfectMatching.exists_mem v
  have hfH : f ∈ (G.pruneAtVertexSimpleGraph u v i).edgeSet :=
    hP'.isPerfectMatching.subset_edgeSet hfP'
  obtain ⟨hfG, hkeep⟩ := (G.mem_pruneAtVertexSimpleGraph_edgeSet u v i f).mp hfH
  have hcf : G.colorAt hfG hvf = i := by
    have h1 := hP'.colorAt_eq hfP' hfH hvf
    have h2 : (G.pruneAtVertex u v i).colorAt hfH hvf = G.colorAt hfG hvf :=
      G.restrictSubgraph_colorAt (G.pruneAtVertexSimpleGraph_le u v i) hfH hvf
    exact h2.symm.trans (h1.trans hvcv)
  have hfeq : f = s(u, v) := by
    by_contra hfne
    exact hkeep ⟨hfne, hvf, hcf⟩
  have huvP' : s(u, v) ∈ P' := hfeq ▸ hfP'
  have huvH : s(u, v) ∈ (G.pruneAtVertexSimpleGraph u v i).edgeSet := hfeq ▸ hfH
  have hu_eq := hP'.colorAt_eq huvP' huvH (Sym2.mem_mk_left u v)
  have hu_eq2 : (G.pruneAtVertex u v i).colorAt huvH (Sym2.mem_mk_left u v) =
      G.colorAt (SimpleGraph.edgeSet_mono (G.pruneAtVertexSimpleGraph_le u v i) huvH)
        (Sym2.mem_mk_left u v) :=
    G.restrictSubgraph_colorAt (G.pruneAtVertexSimpleGraph_le u v i) huvH (Sym2.mem_mk_left u v)
  have hcu : G.colorAt (SimpleGraph.edgeSet_mono (G.pruneAtVertexSimpleGraph_le u v i) huvH)
      (Sym2.mem_mk_left u v) = i :=
    hmono.colorAt_eq _ (Sym2.mem_mk_left u v)
  exact hvcu ((hu_eq2.symm.trans hu_eq).symm.trans hcu)

/-- Observation (`main.tex:265-278`): if `G` is valid, `{u, v}` is monochromatic of color `i`,
and `d(u, i) = 1`, then `G' = G.pruneAtVertex u v i` is a valid experiment graph. -/
theorem pruneAtVertex_isValid [Fintype V] {G : ExperimentGraph V} (hG : G.IsValid)
    {u v : V} {i : ℕ} (hmono : G.IsMonoEdgeOfColor s(u, v) i) (hdu : G.colorDegree u i = 1) :
    (G.pruneAtVertex u v i).IsValid := by
  let G' := G.pruneAtVertex u v i
  have hsame_of_feas : ∀ vc : V → ℕ, G'.IsFeasibleColoring vc →
      G'.matchingsOfColoring vc = G.matchingsOfColoring vc := by
    intro vc hfeas
    ext P
    simp only [mem_matchingsOfColoring_iff, G', pruneAtVertex,
      restrictSubgraph_inducesColoring_iff, and_iff_left_iff_imp]
    intro hP
    by_contra hnot
    exact (G.pruneAtVertex_removed_matching_infeasible hmono hdu hP hnot).2.2 hfeas
  have hweight_of_feas : ∀ vc : V → ℕ, G'.IsFeasibleColoring vc →
      G'.coloringWeight vc = G.coloringWeight vc := by
    intro vc hfeas
    rw [coloringWeight_eq_sum, coloringWeight_eq_sum, hsame_of_feas vc hfeas]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hP' : P ∈ G'.matchingsOfColoring vc := by rwa [hsame_of_feas vc hfeas]
    exact G.restrictSubgraph_matchingWeight (G.pruneAtVertexSimpleGraph_le u v i)
      ((G'.mem_matchingsOfColoring_iff vc P).mp hP').isPerfectMatching.subset_edgeSet
  rw [isValid_iff]
  refine ⟨fun vc hf hm ↦ ?_, fun vc hnm ↦ ?_⟩
  · rw [hweight_of_feas vc hf]
    have hfeasG : G.IsFeasibleColoring vc :=
      (G.isFeasibleColoring_iff_nonempty vc).mpr
        (by rw [← hsame_of_feas vc hf]; exact (G'.isFeasibleColoring_iff_nonempty vc).mp hf)
    exact hG.mono_weight_eq_one hfeasG hm
  · by_cases hf : G'.IsFeasibleColoring vc
    · rw [hweight_of_feas vc hf]
      exact hG.nonmono_weight_eq_zero hnm
    · exact G'.coloringWeight_eq_zero_of_not_feasible hf

/-- `G' = G.pruneAtVertex u v i` preserves the dimension `μ(G') = μ(G)` (`main.tex:279`). -/
theorem pruneAtVertex_dimension [Fintype V] {G : ExperimentGraph V} (hG : G.IsValid)
    {u v : V} {i : ℕ} (hmono : G.IsMonoEdgeOfColor s(u, v) i) (hdu : G.colorDegree u i = 1) :
    (G.pruneAtVertex u v i).dimension = G.dimension := by
  let G' := G.pruneAtVertex u v i
  have hG'val : G'.IsValid := G.pruneAtVertex_isValid hG hmono hdu
  rw [hG'val.dimension_eq_ncard, hG.dimension_eq_ncard]
  congr 1
  ext vc
  simp only [mem_feasibleMonoColorings_iff]
  constructor
  · rintro ⟨hf, hm⟩
    obtain ⟨P, hP⟩ := (G'.isFeasibleColoring_iff vc).mp hf
    exact ⟨(G.isFeasibleColoring_iff vc).mpr ⟨P, ((G.restrictSubgraph_inducesColoring_iff
      (G.pruneAtVertexSimpleGraph_le u v i) P vc).mp hP).1⟩, hm⟩
  · rintro ⟨hf, hm⟩
    obtain ⟨P, hP⟩ := (G.isFeasibleColoring_iff vc).mp hf
    refine ⟨(G'.isFeasibleColoring_iff vc).mpr ⟨P, (G.restrictSubgraph_inducesColoring_iff
      (G.pruneAtVertexSimpleGraph_le u v i) P vc).mpr ⟨hP, ?_⟩⟩, hm⟩
    by_contra hnot
    have ⟨hvcv, hvcu, _⟩ := G.pruneAtVertex_removed_matching_infeasible hmono hdu hP hnot
    exact hvcu (((Graph.isMonochromaticColoring_def vc).mp hm u v).trans hvcv)

/-- Lemma (`\label{c_isolated_edges}`, `main.tex:257-281`): in an edge-minimum valid experiment
graph `G`, if an edge `e ∈ E(G)` is incident on `u` and `d(u, c(e, u)) = 1`, then `e` is a
color-isolated edge of color `c(e, u)`. -/
theorem isColorIsolated_of_colorDegree_eq_one [Fintype V] {G : ExperimentGraph V}
    (hmin : G.IsEdgeMinimum) {e : Sym2 V} (he : e ∈ G.graph.edgeSet) {u : V} (hu : u ∈ e)
    (hdu : G.colorDegree u (G.colorAt he hu) = 1) :
    G.IsColorIsolatedOfColor e (G.colorAt he hu) := by
  classical
  have : Nonempty V := ⟨u⟩
  set i := G.colorAt he hu
  set v := hu.other
  have he_eq : s(u, v) = e := Sym2.other_spec hu
  have hadj : G.graph.Adj u v := by rwa [← G.graph.mem_edgeSet, he_eq]
  have hi_dart : G.halfColor ⟨(u, v), hadj⟩ = i := by
    rw [← G.colorAt_mk_left hadj]
    exact G.colorAt_congr he_eq (G.graph.mem_edgeSet.mpr hadj) he (Sym2.mem_mk_left u v) hu
  have hi_feas : i ∈ G.feasibleMonoColors := by
    rw [← hi_dart]
    exact G.mem_feasibleMonoColors_of_isEdgeMinimum hmin ⟨(u, v), hadj⟩
  -- From obs:monoedge, e must be monochromatic of color i.
  obtain ⟨e₀, he₀mono, hue₀⟩ := G.exists_monochromatic_edge_of_mem_feasibleMonoColors u hi_feas
  have he_eq_e₀ : e = e₀ := by
    have hcard1 : (G.incidentColorEdges u i).card = 1 := by
      rw [← G.colorDegree_eq_card_incidentColorEdges u i, hdu]
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
    have h1 : e ∈ G.incidentColorEdges u i :=
      (G.mem_incidentColorEdges_iff u i e).mpr ⟨he, hu, rfl⟩
    have h2 : e₀ ∈ G.incidentColorEdges u i :=
      (G.mem_incidentColorEdges_iff u i e₀).mpr
        ⟨he₀mono.mem_edgeSet, hue₀, he₀mono.colorAt_eq he₀mono.mem_edgeSet hue₀⟩
    exact (Finset.mem_singleton.mp (hg ▸ h1)).trans (Finset.mem_singleton.mp (hg ▸ h2)).symm
  have he_mono : G.IsMonoEdgeOfColor e i := he_eq_e₀ ▸ he₀mono
  have huv_mono : G.IsMonoEdgeOfColor s(u, v) i := he_eq.symm ▸ he_mono
  -- Show d(v, i) = 1; otherwise pruning edges at v contradicts edge minimality.
  have hdv : G.colorDegree v i = 1 := by
    have hdv_ge : 1 ≤ G.colorDegree v i :=
      G.one_le_colorDegree_of_mem_feasibleMonoColors v hi_feas
    by_contra hne1
    have hdv_ge2 : 2 ≤ G.colorDegree v i := by omega
    have hu_in : u ∈ G.colorNeighbors v i := by
      rw [mem_colorNeighbors_iff]
      obtain ⟨_, _, h2⟩ := (G.isMonoEdgeOfColor_mk_iff u v i).mp huv_mono
      exact ⟨hadj.symm, h2⟩
    have hcard_erase : 1 ≤ ((G.colorNeighbors v i).erase u).card := by
      have h1 := Finset.card_erase_of_mem hu_in
      rw [colorDegree_eq_card_colorNeighbors] at hdv_ge2
      omega
    obtain ⟨w, hw_erase⟩ := Finset.card_pos.mp hcard_erase
    have hwu : w ≠ u := (Finset.mem_erase.mp hw_erase).1
    obtain ⟨hvw, hcvw⟩ := (G.mem_colorNeighbors_iff v w i).mp (Finset.mem_erase.mp hw_erase).2
    let G' := G.pruneAtVertex u v i
    have hG'val : G'.IsValid := G.pruneAtVertex_isValid hmin.isValid huv_mono hdu
    have hG'dim : G'.dimension = G.dimension :=
      G.pruneAtVertex_dimension hmin.isValid huv_mono hdu
    have hvw_ne : s(v, w) ≠ s(u, v) := by
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact G.graph.ne_of_adj hadj h1.symm
      · exact hwu h2
    have hvw_notG' : s(v, w) ∉ (G.pruneAtVertexSimpleGraph u v i).edgeSet := by
      rw [mem_pruneAtVertexSimpleGraph_edgeSet]
      rintro ⟨hevw, hkeep⟩
      refine hkeep ⟨hvw_ne, Sym2.mem_mk_left v w, ?_⟩
      rw [G.colorAt_mk_left hvw]
      exact hcvw
    have hlt : G'.edgeCount < G.edgeCount :=
      G.restrictSubgraph_edgeCount_lt (G.pruneAtVertexSimpleGraph_le u v i)
        (G.graph.mem_edgeSet.mpr hvw) hvw_notG'
    have hle : G.edgeCount ≤ G'.edgeCount := hmin.edgeCount_le hG'val hG'dim
    omega
  rw [isColorIsolatedOfColor_iff]
  refine ⟨he_mono, fun x hx ↦ ?_⟩
  rw [← he_eq] at hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hdu
  · exact hdv

end ExperimentGraph

end Papers.arxiv_2304_06407
