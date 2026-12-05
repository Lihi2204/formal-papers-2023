module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Vera Kovačević-Vujčić,
   Mirjana Čangalović, "A new lower bound for doubly metric dimension and related extremal
   differences", arXiv:2310.06071, https://arxiv.org/abs/2310.06071. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06071.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Hitting-Set Lower Bounds for Mixed and Doubly Metric Dimension (arXiv:2310.06071)

Formalization of Sections 1 and 2 of Jozef Kratica, Vera Kovačević-Vujčić, and Mirjana
Čangalović, *"A new lower bound for doubly metric dimension and related extremal differences"*
(`arXiv:2310.06071`), built on `Papers.arxiv_2310_06071.Defs` and the reusable metric and
doubly-metric graph theory modules under standard Lean axioms:

1. **Closer-set identities, `mhsLt ≥ 2`, and the mixed metric dimension lower bound**:
   equidistant-set characterizations via `complCloserSet` and `SimpleGraph.closerSet`, the general
   lower bound `2 ≤ mhsLt G` on finite graphs with an edge (`two_le_mhsLt_of_exists_adj`,
   `two_le_mhsLt_of_connected`), the proof that every mixed metric generator of a connected graph
   meets `G.closerSet u v` and `G.closerSet v u` for every edge (`IsLtHittingSet`), and the
   resulting inequality `mhsLt G ≤ G.mixedMetricDim`. Also includes the extremal difference remarks
   expressing minimal differences via `-extDiff` and collapsing order-2 connected differences to
   `pathGraph 2`.
2. **Hitting-set lower bound for doubly metric dimension**:
   proof that every doubly resolving set `S` of a connected graph `G` meets `complCloserSet G u v`
   and `complCloserSet G v u` for every edge `G.Adj u v`, hence is a non-strict hitting set
   (`IsLeHittingSet G S`), yielding `mhsLe G ≤ G.doublyMetricDim`.
3. **Exact evaluations on standard graph families**:
   exact evaluations of `mhsLe` and `mhsLt` on path graphs `pathGraph n` (`n ≥ 2`), star graphs
   `starGraph r` (`|V| ≥ 3`), complete graphs `⊤` (`|V| ≥ 3`), and complete bipartite graphs
   `completeBipartiteGraph α β` with `|α| = 2` and `|β| ≥ 2`, plus Proposition 6 exact
   `metricDim` evaluations on paths (`metricDim_pathGraph_eq_one`) and cycles
   (`metricDim_cycleGraph_eq_two`).
4. **General tight bounds and boundary witnesses**:
   universal bounds `mhsLe G ≤ mhsLt G`, `2 ≤ mhsLe G ≤ |V| - 1`, and `mhsLt G ≤ |V|` on finite
   connected graphs of order at least `3`, together with tightness witnesses on paths, stars, and
   complete graphs, plus boundary witnesses on edgeless graphs and order-2 graphs.

## Main declarations

* `Papers.arxiv_2310_06071.equidistantSet_eq_complCloserSet_sdiff_closerSet`
* `Papers.arxiv_2310_06071.two_le_mhsLt_of_exists_adj`,
  `Papers.arxiv_2310_06071.two_le_mhsLt_of_connected`
* `Papers.arxiv_2310_06071.Connected.closerSet_inter_nonempty_of_isMixedMetricGenerator`,
  `Papers.arxiv_2310_06071.Connected.isLtHittingSet_of_isMixedMetricGenerator`,
  `Papers.arxiv_2310_06071.Connected.mhsLt_le_mixedMetricDim`
* `Papers.arxiv_2310_06071.Connected.complCloserSet_inter_nonempty_of_isDoublyResolvingSet`,
  `Papers.arxiv_2310_06071.Connected.isLeHittingSet_of_isDoublyResolvingSet`,
  `Papers.arxiv_2310_06071.Connected.mhsLe_le_doublyMetricDim`
* `Papers.arxiv_2310_06071.two_le_mhsLe_of_connected`,
  `Papers.arxiv_2310_06071.mhsLe_pathGraph`, `Papers.arxiv_2310_06071.mhsLt_pathGraph`,
  `Papers.arxiv_2310_06071.mhsLe_starGraph`, `Papers.arxiv_2310_06071.mhsLt_starGraph`,
  `Papers.arxiv_2310_06071.mhsLe_top`, `Papers.arxiv_2310_06071.mhsLt_top`,
  `Papers.arxiv_2310_06071.mhsLe_completeBipartiteGraph`,
  `Papers.arxiv_2310_06071.mhsLt_completeBipartiteGraph`,
  `Papers.arxiv_2310_06071.metricDim_pathGraph_eq_one`,
  `Papers.arxiv_2310_06071.metricDim_cycleGraph_eq_two`
* `Papers.arxiv_2310_06071.Connected.mhsLe_le_card_sub_one`,
  `Papers.arxiv_2310_06071.Connected.mhsLe_le_mhsLt_and_bounds`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2310.06071`):
* Section 1: `equidistantSet_eq_complCloserSet_sdiff_closerSet`,
  `equidistantSet_eq_complCloserSet_symm_sdiff_closerSet`.
* Section 1, Property 1: `two_le_mhsLt_of_exists_adj`,
  `two_le_mhsLt_of_connected` (with edge-existence sharpness witnesses `mhsLt_bot_eq_zero`,
  `mhsLt_bot_fin_two`, `not_two_le_mhsLt_bot_fin_two`).
* Section 1, Proposition 1 and Corollary 1:
  `Connected.closerSet_inter_nonempty_of_isMixedMetricGenerator`,
  `Connected.closerSet_symm_inter_nonempty_of_isMixedMetricGenerator`,
  `Connected.isLtHittingSet_of_isMixedMetricGenerator`, `Connected.mhsLt_le_mixedMetricDim`.
* Section 1, background results (`\label{dou1a}`--`\label{mngt}`): proved in
  `PaperLib.Combinatorics.SimpleGraph.DoublyMetric.Basic`,
  `PaperLib.Combinatorics.SimpleGraph.DoublyMetric.DimensionClassifications`,
  `PaperLib.Combinatorics.SimpleGraph.DoublyMetric.MaximalNeighbor`,
  `PaperLib.Combinatorics.SimpleGraph.MetricDimension`, and
  `PaperLib.Combinatorics.SimpleGraph.MetricDimensionExtremal`, together with
  `metricDim_pathGraph_eq_one` and `metricDim_cycleGraph_eq_two` below.
* Section 1, extremal difference remarks: `isLeast_sub_neg_extDiff`,
  `sInf_sub_eq_neg_extDiff`, `connected_fin_two_eq_pathGraph_two`, `extDiff_two_eq`.
* Section 2, Theorem 2 and Corollary 3:
  `Connected.complCloserSet_inter_nonempty_of_isDoublyResolvingSet`,
  `Connected.complCloserSet_symm_inter_nonempty_of_isDoublyResolvingSet`,
  `Connected.isLeHittingSet_of_isDoublyResolvingSet`, `Connected.mhsLe_le_doublyMetricDim`.
* Section 2, Proposition 10 (i)--(iv): `mhsLe_pathGraph`, `mhsLt_pathGraph`,
  `mhsLe_starGraph`, `mhsLt_starGraph`, `mhsLe_starGraph_fin`, `mhsLt_starGraph_fin`, `mhsLe_top`,
  `mhsLt_top`, `mhsLe_top_fin`, `mhsLt_top_fin`, `mhsLe_completeBipartiteGraph`,
  `mhsLt_completeBipartiteGraph`, `mhsLe_completeBipartiteGraph_two_fin`,
  `mhsLt_completeBipartiteGraph_two_fin`, `mhsLe_pathGraph_eq_doublyMetricDim`.
* Section 2, Lemma 1 (i)--(iii): `mhsLe_le_mhsLt` (in `Defs.lean`),
  `two_le_mhsLe_of_connected`, `two_le_mhsLe_of_connected_three_le_card`,
  `Connected.mhsLe_le_card_sub_one`, `mhsLt_le_card` (in `Defs.lean`),
  `Connected.mhsLe_le_mhsLt_and_bounds`, and `mhs_bounds_tightness`.

## Formalization Notes

Explicit boundary-hypothesis counterexamples in `arXiv:2310.06071`:
* Proposition 2 omits `n ≥ 3` and connectedness for `\psi(G) ≤ n - 1`: at
  `n = 2`, `pathGraph 2` is connected of order `2` with `(pathGraph 2).doublyMetricDim = 2 > 1`
  (`connected_and_one_lt_doublyMetricDim_pathGraph_two`), and at `n = 3`,
  `(⊥ : SimpleGraph (Fin 3)).doublyMetricDim = 3 > 2` (`doublyMetricDim_bot_fin_three`).
* Proposition 6 states `\beta_E(P_n) = 1` and `\beta_E(K_n) = n - 1` for
  `n ≥ 2`: at `n = 2`, `(pathGraph 2).edgeMetricDim = 0` and
  `(⊤ : SimpleGraph (Fin 2)).edgeMetricDim = 0` (`edgeMetricDim_pathGraph_two`,
  `edgeMetricDim_top_fin_two`).
-/

public section

namespace Papers.arxiv_2310_06071

open SimpleGraph

/-! ### 1. Closer-Set Identities, Strict Hitting-Set Bounds, and Mixed Metric Dimension -/

section SectionOne

variable {V : Type*}

/-- The equidistant vertex set `G.equidistantSet u v` equals `complCloserSet G u v \ G.closerSet v
u`. -/
theorem equidistantSet_eq_complCloserSet_sdiff_closerSet (G : SimpleGraph V) (u v : V) :
    G.equidistantSet u v = complCloserSet G u v \ G.closerSet v u := by
  ext w
  rw [SimpleGraph.mem_equidistantSet, Set.mem_sdiff, mem_complCloserSet, SimpleGraph.mem_closerSet,
    not_lt, eq_comm]
  exact le_antisymm_iff

/-- The equidistant vertex set `G.equidistantSet u v` equals `complCloserSet G v u \ G.closerSet u
v`. -/
theorem equidistantSet_eq_complCloserSet_symm_sdiff_closerSet (G : SimpleGraph V) (u v : V) :
    G.equidistantSet u v = complCloserSet G v u \ G.closerSet u v := by
  rw [equidistantSet_comm]
  exact equidistantSet_eq_complCloserSet_sdiff_closerSet G v u

/-- Any finite graph possessing at least one edge satisfies `2 ≤ mhsLt G`. -/
theorem two_le_mhsLt_of_exists_adj [Finite V] {G : SimpleGraph V}
    (hadj : ∃ u v : V, G.Adj u v) : 2 ≤ mhsLt G := by
  classical
  obtain ⟨u, v, huv⟩ := hadj
  obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLt G
  rw [← hcard]
  obtain ⟨w₁, hw₁H, hw₁⟩ := hH huv
  obtain ⟨w₂, hw₂H, hw₂⟩ := hH huv.symm
  have hne : w₁ ≠ w₂ := fun heq ↦
    Set.disjoint_left.mp (G.disjoint_closerSet_symm u v) hw₁ (heq ▸ hw₂)
  have hsub : ({w₁, w₂} : Finset V) ⊆ H := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hw₁H
    · rw [Finset.mem_singleton.mp hz]
      exact hw₂H
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- Any finite connected nontrivial graph satisfies `2 ≤ mhsLt G`. -/
theorem two_le_mhsLt_of_connected [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 2 ≤ mhsLt G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG u v
  exact two_le_mhsLt_of_exists_adj ⟨u, p.snd, p.adj_snd (Walk.not_nil_of_ne huv)⟩

/-- An edgeless graph `⊥` has `mhsLt ⊥ = 0`. -/
@[simp] theorem mhsLt_bot {V : Type*} : mhsLt (⊥ : SimpleGraph V) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hH : IsLtHittingSet (⊥ : SimpleGraph V) ((∅ : Finset V) : Set V) := by
    rw [isLtHittingSet_iff]
    intro _ _ hadj
    exact hadj.elim
  exact (mhsLt_le_of_isLtHittingSet hH).trans_eq Finset.card_empty

/-- Any edgeless graph `G = ⊥` satisfies `mhsLt G = 0`. -/
theorem mhsLt_bot_eq_zero {V : Type*} (G : SimpleGraph V) (hG : G = ⊥) : mhsLt G = 0 :=
  hG ▸ mhsLt_bot

/-- An edgeless graph `⊥` has `mhsLe ⊥ = 0`. -/
@[simp] theorem mhsLe_bot {V : Type*} : mhsLe (⊥ : SimpleGraph V) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hH : IsLeHittingSet (⊥ : SimpleGraph V) ((∅ : Finset V) : Set V) := by
    rw [isLeHittingSet_iff]
    intro _ _ hadj
    exact hadj.elim
  exact (mhsLe_le_of_isLeHittingSet hH).trans_eq Finset.card_empty

/-- If `G` is connected, `G.Adj u v`, and `M` is a mixed metric generator of `G`, then `M` meets
`G.closerSet u v`. -/
theorem Connected.closerSet_inter_nonempty_of_isMixedMetricGenerator {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hadj : G.Adj u v) {M : Set V}
    (hM : G.IsMixedMetricGenerator M) : (G.closerSet u v ∩ M).Nonempty := by
  rw [hG.isMixedMetricGenerator_iff_dist] at hM
  let e : G.edgeSet := ⟨s(u, v), hadj⟩
  obtain ⟨w, hwM, hdiff⟩ := hM (Sum.inl_ne_inr (a := v) (b := e))
  simp only [elemDist_inl, elemDist_inr, e, edgeDist_mk] at hdiff
  have hlt : G.dist w u < G.dist w v := by
    rcases lt_or_ge (G.dist w u) (G.dist w v) with h | h
    · exact h
    · rw [min_eq_right h] at hdiff
      exact (hdiff rfl).elim
  exact ⟨w, hG.mem_closerSet_iff.mpr hlt, hwM⟩

/-- Symmetric counterpart: if `G` is connected, `G.Adj u v`, and `M` is a mixed metric generator
of `G`, then `M` meets `G.closerSet v u`. -/
theorem Connected.closerSet_symm_inter_nonempty_of_isMixedMetricGenerator {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hadj : G.Adj u v) {M : Set V}
    (hM : G.IsMixedMetricGenerator M) : (G.closerSet v u ∩ M).Nonempty :=
  Connected.closerSet_inter_nonempty_of_isMixedMetricGenerator hG hadj.symm hM

/-- Every mixed metric generator of a connected graph is a strict closer-set hitting set. -/
theorem Connected.isLtHittingSet_of_isMixedMetricGenerator {G : SimpleGraph V} (hG : G.Connected)
    {M : Set V} (hM : G.IsMixedMetricGenerator M) : IsLtHittingSet G M := by
  rw [isLtHittingSet_iff]
  intro u v hadj
  obtain ⟨w, hw_mem, hwM⟩ := Connected.closerSet_inter_nonempty_of_isMixedMetricGenerator hG hadj hM
  exact ⟨w, hwM, hw_mem⟩

/-- For every finite connected graph `G`, `mhsLt G ≤ G.mixedMetricDim`. -/
theorem Connected.mhsLt_le_mixedMetricDim [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    mhsLt G ≤ G.mixedMetricDim := by
  obtain ⟨M, hcard, hM⟩ := G.exists_finset_card_eq_mixedMetricDim
  exact (mhsLt_le_of_isLtHittingSet
    (Connected.isLtHittingSet_of_isMixedMetricGenerator hG hM)).trans_eq hcard

private lemma finite_extDiff_set (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) (n : ℕ) :
    {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d}.Finite := by
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  exact (Set.finite_range (fun G : SimpleGraph (Fin n) ↦ (ξ₁ G : ℤ) - (ξ₂ G : ℤ))).subset
    fun _ ⟨G, _, hG⟩ ↦ ⟨G, hG⟩

/-- For `1 ≤ n`, the least value of `(ξ₁ G : ℤ) - (ξ₂ G : ℤ)` over connected graphs `G` on `Fin n`
equals `-extDiff ξ₂ ξ₁ n`. -/
theorem isLeast_sub_neg_extDiff (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d}
      (-extDiff ξ₂ ξ₁ n) := by
  classical
  let S₂ : Set ℤ :=
    {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₂ G : ℤ) - (ξ₁ G : ℤ) = d}
  have hfin := finite_extDiff_set ξ₂ ξ₁ n
  have hne := nonempty_extDiff_set ξ₂ ξ₁ hn
  let T : Finset ℤ := hfin.toFinset
  have hT : T.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hgreat : IsGreatest S₂ (T.max' hT) :=
    ⟨hfin.mem_toFinset.mp (T.max'_mem hT), fun d hd ↦ T.le_max' d (hfin.mem_toFinset.mpr hd)⟩
  have hmem : extDiff ξ₂ ξ₁ n ∈ S₂ := by
    rw [extDiff_def, hgreat.csSup_eq]
    exact hgreat.1
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG, hdiff⟩ := hmem
    exact ⟨G, hG, by omega⟩
  · rintro d ⟨G, hG, rfl⟩
    have hle : (ξ₂ G : ℤ) - (ξ₁ G : ℤ) ≤ extDiff ξ₂ ξ₁ n :=
      le_extDiff_of_connected ξ₂ ξ₁ hG
    omega

/-- For `1 ≤ n`, the infimum of `(ξ₁ G : ℤ) - (ξ₂ G : ℤ)` over connected graphs `G` on `Fin n`
equals `-extDiff ξ₂ ξ₁ n`. -/
theorem sInf_sub_eq_neg_extDiff (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    sInf {d : ℤ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ (ξ₁ G : ℤ) - (ξ₂ G : ℤ) = d} =
      -extDiff ξ₂ ξ₁ n :=
  (isLeast_sub_neg_extDiff ξ₁ ξ₂ hn).csInf_eq

/-- Every connected simple graph on `Fin 2` equals `pathGraph 2`. -/
theorem connected_fin_two_eq_pathGraph_two {G : SimpleGraph (Fin 2)} (hG : G.Connected) :
    G = pathGraph 2 := by
  have hadj : G.Adj 0 1 := by
    obtain ⟨p⟩ := hG 0 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have hsnd : G.Adj 0 p.snd := p.adj_snd (Walk.not_nil_of_ne hne)
    have hp1 : p.snd = 1 := by
      have hp0 : p.snd ≠ 0 := hsnd.ne.symm
      ext
      have hlt := p.snd.isLt
      have hne0 : p.snd.val ≠ 0 := fun h ↦ hp0 (Fin.ext h)
      omega
    exact hp1 ▸ hsnd
  ext u v
  rw [pathGraph_adj]
  fin_cases u <;> fin_cases v
  · simp
  · simp [hadj]
  · simp [hadj.symm]
  · simp

/-- At order `n = 2`, the extremal difference `extDiff ξ₁ ξ₂ 2` collapses to
`(ξ₁ (pathGraph 2) : ℤ) - (ξ₂ (pathGraph 2) : ℤ)`. -/
theorem extDiff_two_eq (ξ₁ ξ₂ : ∀ {V : Type}, SimpleGraph V → ℕ) :
    extDiff ξ₁ ξ₂ 2 = (ξ₁ (pathGraph 2) : ℤ) - (ξ₂ (pathGraph 2) : ℤ) := by
  refine extDiff_eq_of_bounds ξ₁ ξ₂ (by decide) (connected_pathGraph.mpr (by decide)) rfl ?_
  intro H hH
  rw [connected_fin_two_eq_pathGraph_two hH]

end SectionOne

/-! ### 2. Lower Bound for Doubly Metric Dimension -/

section DoublyResolvingBound

variable {V : Type*}

/-- If `G` is connected, `G.Adj u v`, and `S` is a doubly resolving set of `G`, then `S` meets
`complCloserSet G u v`. -/
theorem Connected.complCloserSet_inter_nonempty_of_isDoublyResolvingSet {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hadj : G.Adj u v) {S : Set V}
    (hS : G.IsDoublyResolvingSet S) : (complCloserSet G u v ∩ S).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  have hdist : ∀ w ∈ S, G.dist w v = G.dist w u + 1 := by
    intro w hwS
    have hw_notMem : w ∉ complCloserSet G u v := fun hmem ↦
      Set.eq_empty_iff_forall_notMem.mp hnot w ⟨hmem, hwS⟩
    rw [Connected.mem_complCloserSet_iff hG, not_le] at hw_notMem
    have hdiff := hadj.diff_dist_adj (u := w)
    omega
  rw [hG.isDoublyResolvingSet_iff_sub_ne] at hS
  obtain ⟨x, hxS, y, hyS, hxy⟩ := hS hadj.ne
  have hx := hdist x hxS
  have hy := hdist y hyS
  rw [G.dist_comm (u := u) (v := x), G.dist_comm (u := u) (v := y),
    G.dist_comm (u := v) (v := x), G.dist_comm (u := v) (v := y)] at hxy
  omega

/-- Symmetric counterpart: if `G` is connected, `G.Adj u v`, and `S` is a doubly resolving set
of `G`, then `S` meets `complCloserSet G v u`. -/
theorem Connected.complCloserSet_symm_inter_nonempty_of_isDoublyResolvingSet {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hadj : G.Adj u v) {S : Set V}
    (hS : G.IsDoublyResolvingSet S) : (complCloserSet G v u ∩ S).Nonempty :=
  Connected.complCloserSet_inter_nonempty_of_isDoublyResolvingSet hG hadj.symm hS

/-- Every doubly resolving set of a connected graph is a non-strict hitting set. -/
theorem Connected.isLeHittingSet_of_isDoublyResolvingSet {G : SimpleGraph V} (hG : G.Connected)
    {S : Set V} (hS : G.IsDoublyResolvingSet S) : IsLeHittingSet G S := by
  rw [isLeHittingSet_iff]
  intro u v hadj
  obtain ⟨w, hw_mem, hwS⟩ :=
    Connected.complCloserSet_inter_nonempty_of_isDoublyResolvingSet hG hadj hS
  exact ⟨w, hwS, hw_mem⟩

/-- For every finite connected graph `G`, `mhsLe G ≤ G.doublyMetricDim`. -/
theorem Connected.mhsLe_le_doublyMetricDim [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    mhsLe G ≤ G.doublyMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_doublyMetricDim
  exact (mhsLe_le_of_isLeHittingSet
    (Connected.isLeHittingSet_of_isDoublyResolvingSet hG hS)).trans_eq hcard

end DoublyResolvingBound

/-! ### 3. General Lower Bound and Exact Evaluations on Graph Families -/

section Families

variable {V : Type*}

/-- Every finite connected nontrivial graph satisfies `2 ≤ mhsLe G`. -/
theorem two_le_mhsLe_of_connected [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 2 ≤ mhsLe G := by
  obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLe G
  rw [← hcard]
  by_contra hlt
  have hle : H.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨x, hx⟩
  have hsub : (H : Set V) ⊆ {x} := by
    simpa only [Finset.coe_singleton] using Finset.coe_subset.mpr hx
  have hsing : IsLeHittingSet G ({x} : Set V) := hH.mono hsub
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hG x y
  have hadj : G.Adj x p.snd := p.adj_snd (Walk.not_nil_of_ne hy.symm)
  exact not_isLeHittingSet_singleton_of_adj hadj hsing

/-- Every finite connected graph on at least `3` vertices satisfies `2 ≤ mhsLe G`. -/
theorem two_le_mhsLe_of_connected_three_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) : 2 ≤ mhsLe G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact two_le_mhsLe_of_connected hG

/-- For `2 ≤ n`, the endpoints `{0, n - 1}` form a strict closer-set hitting set of
`pathGraph n`. -/
theorem isLtHittingSet_pathGraph_endpoints {n : ℕ} (hn : 2 ≤ n) :
    IsLtHittingSet (pathGraph n) ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [Connected.isLtHittingSet_iff_dist hconn]
  intro u v hadj
  rw [pathGraph_adj] at hadj
  rcases hadj with huv | hvu
  · refine ⟨⟨0, by omega⟩, Set.mem_insert _ _, ?_⟩
    rw [dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist]
    simp only [Nat.dist]
    omega
  · refine ⟨⟨n - 1, by omega⟩, Set.mem_insert_of_mem _ rfl, ?_⟩
    rw [dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist]
    simp only [Nat.dist]
    have hu := u.isLt
    omega

/-- For `2 ≤ n`, `mhsLt (pathGraph n) = 2`. -/
@[simp] theorem mhsLt_pathGraph {n : ℕ} (hn : 2 ≤ n) : mhsLt (pathGraph n) = 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  refine le_antisymm ?_ ((two_le_mhsLe_of_connected hconn).trans (mhsLe_le_mhsLt (pathGraph n)))
  have hH : IsLtHittingSet (pathGraph n)
      (({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using isLtHittingSet_pathGraph_endpoints hn
  exact (mhsLt_le_of_isLtHittingSet hH).trans Finset.card_le_two

/-- For `2 ≤ n`, `mhsLe (pathGraph n) = 2`. -/
@[simp] theorem mhsLe_pathGraph {n : ℕ} (hn : 2 ≤ n) : mhsLe (pathGraph n) = 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  exact le_antisymm ((mhsLe_le_mhsLt (pathGraph n)).trans_eq (mhsLt_pathGraph hn))
    (two_le_mhsLe_of_connected hconn)

/-- When `3 ≤ Fintype.card V`, the set `{r}ᶜ` of leaves of `starGraph r` is a strict closer-set
hitting set. -/
theorem isLtHittingSet_starGraph_compl_singleton {V : Type*} [Fintype V] {r : V}
    (hV : 3 ≤ Fintype.card V) : IsLtHittingSet (starGraph r) ({r}ᶜ : Set V) := by
  classical
  rw [isLtHittingSet_iff]
  intro u v hadj
  obtain ⟨huv, hr⟩ := starGraph_adj.mp hadj
  rcases hr with rfl | rfl
  · have hcard : ({u, v} : Finset V).card < (Finset.univ : Finset V).card :=
      Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    refine ⟨w, hw.1, ?_⟩
    rw [closerSet_starGraph_center_ne huv.symm]
    exact hw.2
  · refine ⟨u, huv, ?_⟩
    rw [closerSet_starGraph_ne_center huv]
    rfl

/-- When `3 ≤ Fintype.card V`, `mhsLe (starGraph r) = Fintype.card V - 1`. -/
theorem mhsLe_starGraph {V : Type*} [Fintype V] {r : V} (hV : 3 ≤ Fintype.card V) :
    mhsLe (starGraph r) = Fintype.card V - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · have hcoe : ((Finset.univ.erase r : Finset V) : Set V) = ({r}ᶜ : Set V) := by ext w; simp
    have hH : IsLtHittingSet (starGraph r) ((Finset.univ.erase r : Finset V) : Set V) :=
      hcoe ▸ isLtHittingSet_starGraph_compl_singleton hV
    have hcard : (Finset.univ.erase r : Finset V).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    exact (mhsLe_le_mhsLt (starGraph r)).trans
      ((mhsLt_le_of_isLtHittingSet hH).trans_eq hcard)
  · obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLe (starGraph r)
    rw [← hcard]
    have hsub : Finset.univ.erase r ⊆ H := by
      intro v hv
      have hvr : v ≠ r := Finset.ne_of_mem_erase hv
      obtain ⟨w, hwH, hw_mem⟩ := hH (starGraph_center_adj hvr.symm)
      rw [complCloserSet_starGraph_center_ne hvr, Set.mem_singleton_iff] at hw_mem
      exact hw_mem ▸ hwH
    simpa [Finset.card_erase_of_mem (Finset.mem_univ r)] using Finset.card_le_card hsub

/-- When `3 ≤ Fintype.card V`, `mhsLt (starGraph r) = Fintype.card V - 1`. -/
theorem mhsLt_starGraph {V : Type*} [Fintype V] {r : V} (hV : 3 ≤ Fintype.card V) :
    mhsLt (starGraph r) = Fintype.card V - 1 := by
  classical
  refine le_antisymm ?_ ((mhsLe_starGraph hV).symm.trans_le (mhsLe_le_mhsLt (starGraph r)))
  have hcoe : ((Finset.univ.erase r : Finset V) : Set V) = ({r}ᶜ : Set V) := by ext w; simp
  have hH : IsLtHittingSet (starGraph r) ((Finset.univ.erase r : Finset V) : Set V) :=
    hcoe ▸ isLtHittingSet_starGraph_compl_singleton hV
  simpa [Finset.card_erase_of_mem (Finset.mem_univ r)] using mhsLt_le_of_isLtHittingSet hH

/-- On `Fin n` with `3 ≤ n`, `mhsLe (starGraph (0 : Fin n)) = n - 1`. -/
theorem mhsLe_starGraph_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    mhsLe (starGraph (0 : Fin n)) = n - 1 := by
  simpa using mhsLe_starGraph (V := Fin n) (r := 0) (by simpa using hn)

/-- On `Fin n` with `3 ≤ n`, `mhsLt (starGraph (0 : Fin n)) = n - 1`. -/
theorem mhsLt_starGraph_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    mhsLt (starGraph (0 : Fin n)) = n - 1 := by
  simpa using mhsLt_starGraph (V := Fin n) (r := 0) (by simpa using hn)

/-- Any two distinct vertices `{a, b}` form a non-strict hitting set of the complete graph `⊤`. -/
theorem isLeHittingSet_top_pair {V : Type*} {a b : V} (hab : a ≠ b) :
    IsLeHittingSet (⊤ : SimpleGraph V) ({a, b} : Set V) := by
  rw [isLeHittingSet_iff]
  intro u v huv
  rw [top_adj] at huv
  by_cases hua : u = a
  · refine ⟨b, Set.mem_insert_of_mem _ rfl, ?_⟩
    rw [complCloserSet_eq_compl_closerSet, closerSet_top_of_ne huv]
    simp [hua, hab.symm]
  · refine ⟨a, Set.mem_insert _ _, ?_⟩
    rw [complCloserSet_eq_compl_closerSet, closerSet_top_of_ne huv]
    simp [Ne.symm hua]

/-- For `3 ≤ Fintype.card V`, `mhsLe (⊤ : SimpleGraph V) = 2`. -/
theorem mhsLe_top {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V) :
    mhsLe (⊤ : SimpleGraph V) = 2 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm ?_ (two_le_mhsLe_of_connected (connected_top (V := V)))
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hH : IsLeHittingSet (⊤ : SimpleGraph V) (({a, b} : Finset V) : Set V) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using isLeHittingSet_top_pair hab
  exact (mhsLe_le_of_isLeHittingSet hH).trans Finset.card_le_two

/-- For `3 ≤ Fintype.card V`, `mhsLt (⊤ : SimpleGraph V) = Fintype.card V`. -/
theorem mhsLt_top {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V) :
    mhsLt (⊤ : SimpleGraph V) = Fintype.card V := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm (mhsLt_le_card (⊤ : SimpleGraph V)) ?_
  obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLt (⊤ : SimpleGraph V)
  rw [← hcard]
  have hall : ∀ u : V, u ∈ H := by
    intro u
    obtain ⟨v, hvu⟩ := exists_ne u
    obtain ⟨w, hwH, hw⟩ := hH ((top_adj u v).mpr hvu.symm)
    rw [closerSet_top_of_ne hvu.symm, Set.mem_singleton_iff] at hw
    exact hw ▸ hwH
  simpa [← Finset.card_univ] using Finset.card_le_card fun u _ ↦ hall u

/-- On `Fin n` with `3 ≤ n`, `mhsLe (⊤ : SimpleGraph (Fin n)) = 2`. -/
theorem mhsLe_top_fin {n : ℕ} (hn : 3 ≤ n) : mhsLe (⊤ : SimpleGraph (Fin n)) = 2 := by
  simpa using mhsLe_top (V := Fin n) (by simpa using hn)

/-- On `Fin n` with `3 ≤ n`, `mhsLt (⊤ : SimpleGraph (Fin n)) = n`. -/
theorem mhsLt_top_fin {n : ℕ} (hn : 3 ≤ n) : mhsLt (⊤ : SimpleGraph (Fin n)) = n := by
  simpa using mhsLt_top (V := Fin n) (by simpa using hn)

/-- Whenever `α` is nontrivial, the left part `Set.range Sum.inl` is a strict closer-set hitting
set of `completeBipartiteGraph α β`. -/
theorem isLtHittingSet_completeBipartiteGraph_inl {α β : Type*} [Nontrivial α] :
    IsLtHittingSet (completeBipartiteGraph α β) (Set.range (Sum.inl : α → α ⊕ β)) := by
  rw [isLtHittingSet_iff]
  rintro (a | b) (a' | b') hadj
  · simp at hadj
  · refine ⟨Sum.inl a, ⟨a, rfl⟩, ?_⟩
    rw [SimpleGraph.mem_closerSet, edist_self, edist_completeBipartiteGraph_inl_inr]
    exact zero_lt_one
  · obtain ⟨a₀, ha₀⟩ := exists_ne a'
    refine ⟨Sum.inl a₀, ⟨a₀, rfl⟩, ?_⟩
    have : Nonempty β := ⟨b⟩
    rw [SimpleGraph.mem_closerSet, edist_completeBipartiteGraph_inl_inr,
      edist_completeBipartiteGraph_inl_inl_of_ne ha₀]
    decide
  · simp at hadj

/-- For `Fintype.card α = 2` and `2 ≤ Fintype.card β`,
`mhsLt (completeBipartiteGraph α β) = 2`. -/
theorem mhsLt_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    (hα : Fintype.card α = 2) (hβ : 2 ≤ Fintype.card β) :
    mhsLt (completeBipartiteGraph α β) = 2 := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty α := inferInstance
  have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have hconn : (completeBipartiteGraph α β).Connected := connected_completeBipartiteGraph
  refine le_antisymm ?_
    ((two_le_mhsLe_of_connected hconn).trans (mhsLe_le_mhsLt (completeBipartiteGraph α β)))
  let H : Finset (α ⊕ β) := Finset.univ.image Sum.inl
  have hcoe : (H : Set (α ⊕ β)) = Set.range (Sum.inl : α → α ⊕ β) := by
    ext x
    simp [H]
  have hH : IsLtHittingSet (completeBipartiteGraph α β) (H : Set (α ⊕ β)) :=
    hcoe ▸ isLtHittingSet_completeBipartiteGraph_inl
  have hcard : H.card = 2 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, hα]
  exact (mhsLt_le_of_isLtHittingSet hH).trans_eq hcard

/-- For `Fintype.card α = 2` and `2 ≤ Fintype.card β`,
`mhsLe (completeBipartiteGraph α β) = 2`. -/
theorem mhsLe_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    (hα : Fintype.card α = 2) (hβ : 2 ≤ Fintype.card β) :
    mhsLe (completeBipartiteGraph α β) = 2 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial (α ⊕ β) := ⟨⟨.inl (Classical.arbitrary α), .inr (Classical.arbitrary β),
    Sum.inl_ne_inr⟩⟩
  have hconn : (completeBipartiteGraph α β).Connected := connected_completeBipartiteGraph
  exact le_antisymm
    ((mhsLe_le_mhsLt (completeBipartiteGraph α β)).trans_eq
      (mhsLt_completeBipartiteGraph hα hβ))
    (two_le_mhsLe_of_connected hconn)

/-- For `2 ≤ m`, `mhsLe (completeBipartiteGraph (Fin 2) (Fin m)) = 2`. -/
theorem mhsLe_completeBipartiteGraph_two_fin {m : ℕ} (hm : 2 ≤ m) :
    mhsLe (completeBipartiteGraph (Fin 2) (Fin m)) = 2 :=
  mhsLe_completeBipartiteGraph (by simp) (by simpa using hm)

/-- For `2 ≤ m`, `mhsLt (completeBipartiteGraph (Fin 2) (Fin m)) = 2`. -/
theorem mhsLt_completeBipartiteGraph_two_fin {m : ℕ} (hm : 2 ≤ m) :
    mhsLt (completeBipartiteGraph (Fin 2) (Fin m)) = 2 :=
  mhsLt_completeBipartiteGraph (by simp) (by simpa using hm)

/-- Tightness of the hitting-set lower bound for doubly metric dimension on path graphs:
`mhsLe (pathGraph n) = (pathGraph n).doublyMetricDim` for `2 ≤ n`. -/
theorem mhsLe_pathGraph_eq_doublyMetricDim {n : ℕ} (hn : 2 ≤ n) :
    mhsLe (pathGraph n) = (pathGraph n).doublyMetricDim := by
  rw [mhsLe_pathGraph hn, doublyMetricDim_pathGraph hn]

/-- For `2 ≤ n`, the metric dimension of `pathGraph n` equals `1` (Proposition 6). -/
theorem metricDim_pathGraph_eq_one {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).metricDim = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  refine le_antisymm ?_ (one_le_metricDim_of_nontrivial (pathGraph n))
  have hgen : (pathGraph n).IsMetricGenerator
      (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    refine ⟨⟨0, by omega⟩, by simp, ?_⟩
    simp only [dist_pathGraph_eq_natDist, Nat.dist]
    intro heq
    apply hxy
    ext
    omega
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (Finset.card_singleton _)

/-- For `3 ≤ n`, the metric dimension of `cycleGraph n` equals `2` (Proposition 6). -/
theorem metricDim_cycleGraph_eq_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).metricDim = 2 := by
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := connected_cycleGraph (by omega)
  have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h0_eval : ∀ k : Fin n, (cycleGraph n).dist 0 k = min k.val (n - k.val) := by
    intro k
    rw [dist_cycleGraph, cycleDist_def]
    by_cases hk0 : k.val = 0
    · have : k = 0 := Fin.ext hk0; subst this; simp
    · have hne0 : k ≠ 0 := fun h ↦ hk0 (congrArg Fin.val h)
      rw [sub_zero, zero_sub, Fin.val_neg, ite_eq_right hne0]
  have h1_eval : ∀ k : Fin n, (cycleGraph n).dist 1 k =
      if k.val = 0 then 1 else min (k.val - 1) (n - (k.val - 1)) := by
    intro k
    have hrot : (cycleGraph n).dist 1 k = (cycleGraph n).dist 0 (k - 1) := by
      let f : cycleGraph n ≃g cycleGraph n :=
        { toFun := fun x ↦ x - 1
          invFun := fun x ↦ x + 1
          left_inv := fun x ↦ sub_add_cancel x 1
          right_inv := fun x ↦ add_sub_cancel_right x 1
          map_rel_iff' := fun {a b} ↦ by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            simp [cycleGraph_adj, sub_sub_sub_cancel_right] }
      have hf1 : f 1 = 0 := sub_self 1
      rw [← f.dist_eq 1 k, hf1]
      rfl
    rw [hrot, h0_eval (k - 1)]
    by_cases hk0 : k.val = 0
    · have hk_eq0 : k = 0 := Fin.ext hk0
      have hm1 : ((0 : Fin n) - 1).val = n - 1 := by
        have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [h1val, Fin.val_zero] at this; omega
        rw [zero_sub, Fin.val_neg, ite_eq_right h1ne0, h1val]
      rw [hk_eq0, Fin.val_zero, ite_eq_left rfl, hm1]
      omega
    · have hm1 : (k - 1).val = k.val - 1 := by
        rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [h1val]; omega)), h1val]
      rw [ite_eq_right hk0, hm1]
  refine le_antisymm ?_ ?_
  · have hgen : (cycleGraph n).IsMetricGenerator (({0, 1} : Finset (Fin n)) : Set (Fin n)) := by
      rw [hconn.isMetricGenerator_iff_dist]
      intro x y hxy
      by_contra hnot
      push Not at hnot
      have h0 := hnot 0 (by simp)
      have h1 := hnot 1 (by simp)
      rw [h0_eval x, h0_eval y] at h0
      rw [h1_eval x, h1_eval y] at h1
      have hne_val : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
      split_ifs at h1 <;> omega
    exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
  · obtain ⟨S, hcard, hS⟩ := (cycleGraph n).exists_finset_card_eq_metricDim
    rw [← hcard]
    by_contra hlt
    have hle : S.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨w, hw⟩
    rw [hconn.isMetricGenerator_iff_dist] at hS
    have hne : w + 1 ≠ w - 1 := by
      intro heq
      have hsub : (w + 1) - (w - 1) = 0 := sub_eq_zero.mpr heq
      have h2eq : (1 : Fin n) + 1 = 0 := by
        calc (1 : Fin n) + 1 = (w + 1) - (w - 1) := by abel
          _ = 0 := hsub
      have h2val : ((1 : Fin n) + 1).val = 2 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have := congrArg Fin.val h2eq
      rw [h2val, Fin.val_zero] at this
      omega
    obtain ⟨z, hzS, hdiff⟩ := hS hne
    have hzw : z = w := Finset.mem_singleton.mp (hw hzS)
    subst hzw
    have hadj₁ : (cycleGraph n).Adj z (z + 1) := TauCeti.cycleGraph_adj_add_one hn z
    have hadj₂ : (cycleGraph n).Adj z (z - 1) := by
      have h := TauCeti.cycleGraph_adj_add_one hn (z - 1)
      rw [sub_add_cancel] at h
      exact h.symm
    rw [dist_eq_one_iff_adj.mpr hadj₁, dist_eq_one_iff_adj.mpr hadj₂] at hdiff
    exact hdiff rfl

end Families

/-! ### 4. General Tight Bounds and Boundary Witnesses -/

section BoundsAndWitnesses

variable {V : Type*}

/-- Every finite connected graph on at least `3` vertices satisfies `mhsLe G ≤ Fintype.card V - 1`.
-/
theorem Connected.mhsLe_le_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) : mhsLe G ≤ Fintype.card V - 1 := by
  have h1 := Connected.mhsLe_le_doublyMetricDim hG
  have h2 := hG.doublyMetricDim_le_card_sub_one (by simpa [Nat.card_eq_fintype_card] using hV)
  rw [Nat.card_eq_fintype_card] at h2
  exact h1.trans h2

/-- Combined general bounds for `mhsLe G` and `mhsLt G` on any finite connected graph of order at
least `3`. -/
theorem Connected.mhsLe_le_mhsLt_and_bounds [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    mhsLe G ≤ mhsLt G ∧ 2 ≤ mhsLe G ∧ mhsLe G ≤ Fintype.card V - 1 ∧
      mhsLt G ≤ Fintype.card V :=
  ⟨mhsLe_le_mhsLt G, two_le_mhsLe_of_connected_three_le_card hG hV,
    Connected.mhsLe_le_card_sub_one hG hV, mhsLt_le_card G⟩

/-- On path graphs `pathGraph n` (`3 ≤ n`), `mhsLe` and `mhsLt` coincide (tightness of
`mhsLe ≤ mhsLt`). -/
theorem mhsLe_eq_mhsLt_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    mhsLe (pathGraph n) = mhsLt (pathGraph n) := by
  rw [mhsLe_pathGraph (by omega), mhsLt_pathGraph (by omega)]

/-- Tightness summary for all general bounds at every order `n ≥ 3`. -/
theorem mhs_bounds_tightness {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    mhsLe (pathGraph n) = mhsLt (pathGraph n) ∧
      mhsLe (pathGraph n) = 2 ∧
      mhsLe (⊤ : SimpleGraph (Fin n)) = 2 ∧
      mhsLe (starGraph (0 : Fin n)) = n - 1 ∧
      mhsLt (⊤ : SimpleGraph (Fin n)) = n :=
  ⟨mhsLe_eq_mhsLt_pathGraph hn, mhsLe_pathGraph (by omega), mhsLe_top_fin hn,
    mhsLe_starGraph_fin hn, mhsLt_top_fin hn⟩

/-- Edge-existence sharpness witness for `two_le_mhsLt_of_exists_adj`:
`mhsLt (⊥ : SimpleGraph (Fin 2)) = 0`. -/
theorem mhsLt_bot_fin_two : mhsLt (⊥ : SimpleGraph (Fin 2)) = 0 := mhsLt_bot

/-- Strict inequality witness showing `mhsLt (⊥ : SimpleGraph (Fin 2)) < 2`. -/
theorem not_two_le_mhsLt_bot_fin_two : mhsLt (⊥ : SimpleGraph (Fin 2)) < 2 := by
  rw [mhsLt_bot_fin_two]
  decide

/-- At order `2`, `(⊤ : SimpleGraph (Fin 2)).edgeMetricDim = 0` (not `2 - 1 = 1`), since the graph
has only a single edge. -/
theorem edgeMetricDim_top_fin_two : (⊤ : SimpleGraph (Fin 2)).edgeMetricDim = 0 := by
  have : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := by
    refine ⟨fun e₁ e₂ ↦ ?_⟩
    rcases e₁ with ⟨s₁, hs₁⟩
    rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with
    | _ a b =>
      induction s₂ using Sym2.ind with
      | _ c d =>
        rw [mem_edgeSet, top_adj] at hs₁ hs₂
        apply Subtype.ext
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [Sym2.eq_swap]
  exact edgeMetricDim_eq_zero_of_subsingleton_edgeSet (⊤ : SimpleGraph (Fin 2))

/-- At order `2`, `(pathGraph 2).edgeMetricDim = 0` (not `1`). -/
theorem edgeMetricDim_pathGraph_two : (pathGraph 2).edgeMetricDim = 0 := by
  rw [pathGraph_two_eq_top]
  exact edgeMetricDim_top_fin_two

/-- At order `2`, `pathGraph 2` is connected with `1 < (pathGraph 2).doublyMetricDim`, showing
that `G.doublyMetricDim ≤ n - 1` requires `3 ≤ n`. -/
theorem connected_and_one_lt_doublyMetricDim_pathGraph_two :
    (pathGraph 2).Connected ∧ 1 < (pathGraph 2).doublyMetricDim := by
  refine ⟨connected_pathGraph.mpr (by decide), ?_⟩
  rw [doublyMetricDim_pathGraph (by decide)]
  decide

/-- On the edgeless graph `⊥ : SimpleGraph (Fin 3)`, `(⊥ : SimpleGraph (Fin 3)).doublyMetricDim =
3`, showing that `ψ(G) ≤ n - 1` requires connectedness even for `3 ≤ n`. -/
theorem doublyMetricDim_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).doublyMetricDim = 3 := by
  refine le_antisymm (by simpa using (⊥ : SimpleGraph (Fin 3)).doublyMetricDim_le_card) ?_
  obtain ⟨S, hcard, hS⟩ := (⊥ : SimpleGraph (Fin 3)).exists_finset_card_eq_doublyMetricDim
  rw [← hcard]
  by_contra hlt
  have hle : S.card ≤ 2 := by omega
  have hne : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨v, hv⟩ := hne
  rw [Finset.mem_sdiff] at hv
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨x, hxS, y, hyS, hxy⟩ := hS huv
  have hxv : v ≠ x := fun h ↦ hv.2 (h ▸ hxS)
  have hyv : v ≠ y := fun h ↦ hv.2 (h ▸ hyS)
  rw [doublyResolves_iff, edist_bot_of_ne hxv, edist_bot_of_ne hyv, add_top, top_add] at hxy
  exact hxy rfl

/-- Positive witness: `mhsLe` and `mhsLt` on `completeBipartiteGraph (Fin 2) (Fin 3)` both
equal `2`. -/
theorem completeBipartiteGraph_two_three_witness :
    mhsLe (completeBipartiteGraph (Fin 2) (Fin 3)) = 2 ∧
      mhsLt (completeBipartiteGraph (Fin 2) (Fin 3)) = 2 :=
  ⟨mhsLe_completeBipartiteGraph_two_fin (by decide),
    mhsLt_completeBipartiteGraph_two_fin (by decide)⟩

/-- Positive witness: `mhsLe` and `mhsLt` on `starGraph (0 : Fin 4)` both equal `3`. -/
theorem starGraph_fin_four_witness :
    mhsLe (starGraph (0 : Fin 4)) = 3 ∧ mhsLt (starGraph (0 : Fin 4)) = 3 :=
  ⟨mhsLe_starGraph_fin (by decide), mhsLt_starGraph_fin (by decide)⟩

end BoundsAndWitnesses

end Papers.arxiv_2310_06071
