module

/- Source paper attribution (adapted work):
Title: Dispersion entropy: A Measure of Irregularity for Graph Signals
Authors: John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
Source: arXiv:2303.18079 (https://arxiv.org/abs/2303.18079)
Copyright: Copyright © 2023 John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors/licensors do not endorse this formalization or its creators. -/

public import Papers.arxiv_2303_18079.DispersionEntropy
public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import PaperLib.Combinatorics.SimpleGraph.Centrality.Betweenness
public import PaperLib.Combinatorics.SimpleGraph.Centrality.Distance
public import PaperLib.Combinatorics.SimpleGraph.HarmonicCentrality
public import PaperLib.Combinatorics.SpectralGraph.PageRank
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Graph Centrality Measures and Dispersion Entropy

Formalization of six graph centrality measures—degree, closeness, harmonic, betweenness,
eigenvector (via Perron–Frobenius), and PageRank—reusing and bridging to canonical `PaperLib`
graph-centrality and `TauCeti` Perron–Frobenius APIs, with isomorphism invariance, vanishing
$\mathrm{DE}_G$ on vertex-transitive and regular graphs, and strictly positive $\mathrm{DE}_G$
witnesses for all six centralities on the star graph $K_{1,3}$, adapted from Fabila-Carrasco, Tan,
and Escudero, *Dispersion entropy: A Measure of Irregularity for Graph Signals*
(`arXiv:2303.18079`), declared inside `namespace Papers.arxiv_2303_18079`.

## Main declarations

- **Six centrality definitions and `PaperLib` / `TauCeti` bridges**: `degreeCentrality`,
  `degreeCentrality_def`, `degreeCentrality_apply`, `closenessCentrality`,
  `closenessCentrality_def`, `closenessCentrality_of_connected`,
  `closenessCentrality_eq_zero_of_not_reachable`,
  `closenessCentrality_eq_unnormalizedClosenessCentrality_of_connected`, `harmonicCentrality`,
  `harmonicCentrality_def`, `harmonicCentrality_eq_rawHarmonic`,
  `harmonicCentrality_eq_mul_paperLib`, `betweennessCentrality`, `betweennessCentrality_def`,
  `betweennessCentrality_eq_walk_support`, `shortestPathCount_eq_one_of_unique_shortestWalk`,
  `betweennessCentrality_of_unique_shortestWalk`, `shortestPathCount_eq_one_of_isTree`,
  `betweennessCentrality_of_isTree`, `IsEigenvectorCentrality`, `isEigenvectorCentrality_iff`,
  `isIrreducible_adjMatrix_of_connected`, `exists_isEigenvectorCentrality_of_isIrreducible`,
  `exists_isEigenvectorCentrality_of_connected`, `isEigenvectorCentrality_pos_of_connected`,
  `isEigenvectorCentrality_unique_of_connected`,
  `isEigenvectorCentrality_eq_of_dotProduct_eq_one_of_connected`,
  `existsUnique_unit_isEigenvectorCentrality_of_connected`, `IsPageRank`, `isPageRank_iff`,
  `isPageRank_iff_eq_pageRankVec`, `existsUnique_isPageRank`.
- **Isomorphism invariance and regular/vertex-transitive vanishing**:
  `Iso.degreeCentrality_eq`, `Iso.closenessCentrality_eq`, `Iso.harmonicCentrality_eq`,
  `Iso.betweennessCentrality_eq`, `Iso.isEigenvectorCentrality_iff`, `Iso.isPageRank_iff`,
  `degreeCentrality_const_of_vertexTransitive`, `closenessCentrality_const_of_vertexTransitive`,
  `harmonicCentrality_const_of_vertexTransitive`, `betweennessCentrality_const_of_vertexTransitive`,
  `graphDispersionEntropy_degreeCentrality_eq_zero_of_vertexTransitive`,
  `graphDispersionEntropy_closenessCentrality_eq_zero_of_vertexTransitive`,
  `graphDispersionEntropy_harmonicCentrality_eq_zero_of_vertexTransitive`,
  `graphDispersionEntropy_betweennessCentrality_eq_zero_of_vertexTransitive`,
  `cycleGraph_vertexTransitive`, `graphDispersionEntropy_cycleGraph_centralities_eq_zero`,
  `isEigenvectorCentrality_const_of_isRegularOfDegree`,
  `isPageRank_const_of_isRegularOfDegree`.
- **Positive `DE_G` witnesses for all six centralities**:
  `exists_starGraph_degreeCentrality_pos_entropy`,
  `exists_starGraph_closenessCentrality_pos_entropy`,
  `exists_starGraph_harmonicCentrality_pos_entropy`,
  `exists_starGraph_betweennessCentrality_pos_entropy`,
  `graphDispersionEntropy_pos_of_isEigenvectorCentrality_starGraph`,
  `exists_starGraph_eigenvectorCentrality_pos_entropy`,
  `exists_starGraph_pageRank_pos_entropy`.

## Source correspondence

Corresponds to `Dispersion_Entropy_Arxiv.tex` (`arXiv:2303.18079`):
- Lines 290–298 (six graph centrality measures as graph signals and $\mathrm{DE}_G$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_18079

open Matrix

/-! ### Shared Helpers -/

section Helpers

private lemma vertexTransitive_const {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {f : V → ℝ} (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v)
    (hiso : ∀ (φ : G ≃g G) (v : V), f (φ v) = f v) : ∃ c : ℝ, f = Function.const V c := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; refine ⟨f v₀, funext fun v ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := ht v₀ v; exact hiso φ v₀

private lemma pos_de_of_lt_ge_mean {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : V → ℝ} (hstd : 0 < signalStd X) (u v : V)
    (hu : X u < signalMean X) (hv : signalMean X ≤ X v) :
    0 < graphDispersionEntropy G X 2 1 2 := by
  refine lt_of_le_of_ne (graphDispersionEntropy_nonneg _ _ _ _ _) ?_; symm
  rw [ne_eq, graphDispersionEntropy_def,
    graphDispersionEntropyWith_eq_zero_iff _ _ _ (by norm_num) (by norm_num) 1]
  rintro ⟨π, hπ⟩
  have hu0 : matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 u 0 = 0 := by
    rw [matrixPatternRow_apply, embeddingRow_apply, Fin.val_zero, embeddingCol_zero]
    exact signalNcdfMap_two_lt_mean hstd (X u) hu
  have hv0 : matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v 0 = 1 := by
    rw [matrixPatternRow_apply, embeddingRow_apply, Fin.val_zero, embeddingCol_zero]
    exact signalNcdfMap_two_ge_mean hstd (X v) hv
  exact Fin.zero_ne_one (hu0.symm.trans ((congrFun (hπ u) 0).trans ((congrFun (hπ v) 0).symm.trans
    hv0)))

private lemma pos_de_of_signalStd_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : V → ℝ} (hstd : 0 < signalStd X) :
    0 < graphDispersionEntropy G X 2 1 2 := by
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image (Finset.univ : Finset V) X Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V) X Finset.univ_nonempty
  obtain ⟨a, b, hab⟩ := (signalStd_pos_iff X).mp hstd
  have huv : X u < X v := by
    have hua : X u ≤ X a := hu a (Finset.mem_univ a)
    have hub : X u ≤ X b := hu b (Finset.mem_univ b)
    have hav : X a ≤ X v := hv a (Finset.mem_univ a)
    have hbv : X b ≤ X v := hv b (Finset.mem_univ b)
    by_cases h : X u < X v
    · exact h
    · exfalso; apply hab; linarith
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lt : (Fintype.card V : ℝ) * X u < ∑ w : V, X w := by
    have hlt : ∑ _w : V, X u < ∑ w : V, X w :=
      Finset.sum_lt_sum (fun w _ ↦ hu w (Finset.mem_univ w)) ⟨v, Finset.mem_univ v, huv⟩
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have hsum_le : ∑ w : V, X w ≤ (Fintype.card V : ℝ) * X v := by
    have hle : ∑ w : V, X w ≤ ∑ _w : V, X v :=
      Finset.sum_le_sum fun w _ ↦ hv w (Finset.mem_univ w)
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  refine pos_de_of_lt_ge_mean G hstd u v ?_ ?_
  · rw [signalMean_def, lt_div_iff₀ hcard]; linarith
  · rw [signalMean_def, div_le_iff₀ hcard]; linarith

private lemma de_eq_zero_of_connected_const {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {X : V → ℝ}
    (hc : ∃ a : ℝ, X = Function.const V a) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G X m L c = 0 := by
  obtain ⟨a, ha⟩ := hc; rw [ha]
  exact graphDispersionEntropy_const_of_not_isIsolated (hconn.preconnected.not_isIsolated ·) a m L c

end Helpers

/-! ### 1. Six Graph Centrality Definitions and `PaperLib` Bridges -/

section CentralityDefinitions

/-- Degree centrality `deg(v)` viewed as a real-valued graph signal, reusing canonical
`SimpleGraph.degreeCentrality`. -/
noncomputable abbrev degreeCentrality {V : Type*} (G : SimpleGraph V) (v : V) : ℝ :=
  SimpleGraph.degreeCentrality G v

/-- Definitional expansion of `Papers.arxiv_2303_18079.degreeCentrality`. -/
lemma degreeCentrality_def {V : Type*} (G : SimpleGraph V) (v : V) :
    degreeCentrality G v = ((G.neighborSet v).ncard : ℝ) :=
  SimpleGraph.degreeCentrality_def G v

/-- Pointwise evaluation of `Papers.arxiv_2303_18079.degreeCentrality`. -/
theorem degreeCentrality_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : degreeCentrality G v = (G.degree v : ℝ) :=
  SimpleGraph.degreeCentrality_apply G v

/-- Unnormalized closeness centrality `(∑ u, dist v u)⁻¹` when `v` can reach every vertex of `G`,
and `0` when `G` has a vertex unreachable from `v`. -/
noncomputable def closenessCentrality {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    ℝ := by
  classical exact if ∀ u : V, G.Reachable v u then (∑ u : V, (G.dist v u : ℝ))⁻¹ else 0

/-- Definitional expansion of `Papers.arxiv_2303_18079.closenessCentrality`. -/
lemma closenessCentrality_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    closenessCentrality G v = by
      classical
      exact if ∀ u : V, G.Reachable v u then (∑ u : V, (G.dist v u : ℝ))⁻¹ else 0 := by rfl

/-- On a connected graph, `closenessCentrality G v` equals `(∑ u, dist v u)⁻¹`. -/
theorem closenessCentrality_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) :
    closenessCentrality G v = (∑ u : V, (G.dist v u : ℝ))⁻¹ := by
  classical
  rw [closenessCentrality_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (fun u ↦ hconn v u) h

/-- If some vertex is unreachable from `v`, then `closenessCentrality G v = 0`. -/
theorem closenessCentrality_eq_zero_of_not_reachable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} (h : ∃ u : V, ¬ G.Reachable v u) : closenessCentrality G v = 0 := by
  classical
  rw [closenessCentrality_def]
  exact ite_eq_right_iff.mpr fun hall ↦ by
    obtain ⟨u, hu⟩ := h
    exact absurd (hall u) hu

/-- Bridge identifying `Papers.arxiv_2303_18079.closenessCentrality` with canonical
`SimpleGraph.unnormalizedClosenessCentrality` on connected graphs. -/
theorem closenessCentrality_eq_unnormalizedClosenessCentrality_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    closenessCentrality G v = G.unnormalizedClosenessCentrality v := by
  rw [closenessCentrality_of_connected hconn,
    SimpleGraph.unnormalizedClosenessCentrality_eq_inv_sum_dist]

/-- Raw harmonic centrality `∑_{u ≠ v} (dist v u)⁻¹` summed over reachable vertices `u ≠ v`,
reusing canonical `SimpleGraph.rawHarmonic`. -/
noncomputable abbrev harmonicCentrality {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  SimpleGraph.rawHarmonic G v

/-- Expansion of `Papers.arxiv_2303_18079.harmonicCentrality` over reachable vertices `u ≠ v`. -/
lemma harmonicCentrality_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    harmonicCentrality G v = by
      classical exact ∑ u ∈ Finset.univ.erase v,
        if G.Reachable v u then (G.dist v u : ℝ)⁻¹ else 0 := by
  classical
  dsimp only [harmonicCentrality]
  rw [SimpleGraph.rawHarmonic_eq_sum_reachable, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun u ↦ u ≠ v ∧ G.Reachable u v) =
      (Finset.univ.erase v).filter (G.Reachable v) := by
    ext u
    simp [SimpleGraph.reachable_comm, and_comm]
  rw [hfilt]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [SimpleGraph.dist_comm]

/-- Bridge identifying `Papers.arxiv_2303_18079.harmonicCentrality` with
`SimpleGraph.rawHarmonic`. -/
theorem harmonicCentrality_eq_rawHarmonic {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    harmonicCentrality G v = G.rawHarmonic v := rfl

/-- Bridge relating `Papers.arxiv_2303_18079.harmonicCentrality` to normalized
`SimpleGraph.harmonicCentrality` on nontrivial graphs. -/
theorem harmonicCentrality_eq_mul_paperLib {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (v : V) :
    harmonicCentrality G v = ((Fintype.card V : ℝ) - 1) * G.harmonicCentrality v := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [harmonicCentrality_eq_rawHarmonic, SimpleGraph.harmonicCentrality_def,
    mul_div_cancel₀ _ hpos.ne']

/-- Shortest-path betweenness centrality `∑_{s ≠ v, t ≠ v, s ≠ t} σ_{st}(v) / σ_{st}`, reusing
canonical `SimpleGraph.betweennessCentrality`. -/
noncomputable abbrev betweennessCentrality {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    ℝ :=
  SimpleGraph.betweennessCentrality G v

/-- Expansion of `Papers.arxiv_2303_18079.betweennessCentrality` over ordered off-diagonal
pairs in terms of `SimpleGraph.shortestPathThroughCount` and `SimpleGraph.shortestPathCount`. -/
theorem betweennessCentrality_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    betweennessCentrality G v = ∑ st ∈ (Finset.univ.erase v).offDiag,
      (G.shortestPathThroughCount st.1 st.2 v : ℝ) / (G.shortestPathCount st.1 st.2 : ℝ) := by
  dsimp only [betweennessCentrality]
  rw [SimpleGraph.betweennessCentrality_apply]
  have hfilt : (Finset.univ.erase v).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter
        fun st : V × V ↦ st.1 ≠ v ∧ st.2 ≠ v ∧ st.1 ≠ st.2 := by
    ext st; simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, Finset.mem_product, true_and]
  rw [hfilt, Finset.sum_filter, Finset.sum_product]

private lemma mem_walk_support_iff_mem_tail_dropLast {V : Type*} {G : SimpleGraph V} {s t v : V}
    (hs : v ≠ s) (ht : v ≠ t) (w : G.Walk s t) :
    v ∈ w.support ↔ v ∈ w.support.tail.dropLast := by
  cases w with
  | nil => simp [hs]
  | cons _ w' =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, or_iff_right hs, List.tail_cons]
    have hne : w'.support ≠ [] := SimpleGraph.Walk.support_ne_nil w'
    have hlast : w'.support.getLast hne = t := SimpleGraph.Walk.getLast_support w'
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast, List.mem_append, List.mem_singleton]
    exact or_iff_left ht

/-- Equivalence between `betweennessCentrality` and the interior walk-support cardinality
formula. -/
theorem betweennessCentrality_eq_walk_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    betweennessCentrality G v = ∑ st ∈ (Finset.univ.erase v).offDiag,
      (Nat.card {w : G.Walk st.1 st.2 // w.length = G.dist st.1 st.2 ∧
          v ∈ w.support.tail.dropLast} : ℝ) /
        (Nat.card {w : G.Walk st.1 st.2 // w.length = G.dist st.1 st.2} : ℝ) := by
  classical
  rw [betweennessCentrality_def]
  refine Finset.sum_congr rfl fun st hst ↦ ?_
  simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at hst
  have hnum : G.shortestPathThroughCount st.1 st.2 v =
      Nat.card {w : G.Walk st.1 st.2 // w.length = G.dist st.1 st.2 ∧
        v ∈ w.support.tail.dropLast} := by
    rw [SimpleGraph.shortestPathThroughCount_apply, ← Fintype.card_coe, Fintype.card_eq_nat_card]
    refine Nat.card_congr ⟨fun p ↦ ⟨p.1, by
        have hp := Finset.mem_filter.mp p.2
        rw [SimpleGraph.mem_finsetWalkLength_iff] at hp
        exact ⟨hp.1, (mem_walk_support_iff_mem_tail_dropLast hst.1.symm hst.2.1.symm p.1).mp hp.2⟩⟩,
      fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr w.2.1,
        (mem_walk_support_iff_mem_tail_dropLast hst.1.symm hst.2.1.symm w.1).mpr w.2.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hden : G.shortestPathCount st.1 st.2 =
      Nat.card {w : G.Walk st.1 st.2 // w.length = G.dist st.1 st.2} := by
    rw [SimpleGraph.shortestPathCount_apply, ← Fintype.card_coe, Fintype.card_eq_nat_card]
    refine Nat.card_congr ⟨fun p ↦ ⟨p.1, SimpleGraph.mem_finsetWalkLength_iff.mp p.2⟩,
      fun w ↦ ⟨w.1, SimpleGraph.mem_finsetWalkLength_iff.mpr w.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hnum, hden]

/-- Whenever there is a unique shortest walk between `s` and `t`, `G.shortestPathCount s t = 1`. -/
theorem shortestPathCount_eq_one_of_unique_shortestWalk {V : Type*} [Fintype V]
    {G : SimpleGraph V} (s t : V) (huniq : ∃! p : G.Walk s t, p.length = G.dist s t) :
    G.shortestPathCount s t = 1 := by
  classical
  rw [SimpleGraph.shortestPathCount_apply]
  obtain ⟨p, hp, hup⟩ := huniq
  have hmem : G.finsetWalkLength (G.dist s t) s t = {p} := by
    ext q
    rw [SimpleGraph.mem_finsetWalkLength_iff, Finset.mem_singleton]
    exact ⟨fun hq ↦ hup q hq, fun hq ↦ hq ▸ hp⟩
  rw [hmem, Finset.card_singleton]

/-- Whenever every pair of vertices has a unique shortest walk, `betweennessCentrality G v`
simplifies to the sum of `G.shortestPathThroughCount st.1 st.2 v` over ordered off-diagonal
pairs distinct from `v`. -/
theorem betweennessCentrality_of_unique_shortestWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (huniq : ∀ s t : V, ∃! p : G.Walk s t, p.length = G.dist s t) (v : V) :
    betweennessCentrality G v = ∑ st ∈ (Finset.univ.erase v).offDiag,
      (G.shortestPathThroughCount st.1 st.2 v : ℝ) := by
  rw [betweennessCentrality_def]
  refine Finset.sum_congr rfl fun st _ ↦ ?_
  rw [shortestPathCount_eq_one_of_unique_shortestWalk st.1 st.2 (huniq st.1 st.2),
    Nat.cast_one, div_one]

/-- On any finite tree `G`, every pair of vertices is joined by a unique shortest walk, so
`G.shortestPathCount s t = 1`. -/
theorem shortestPathCount_eq_one_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (s t : V) : G.shortestPathCount s t = 1 := by
  refine shortestPathCount_eq_one_of_unique_shortestWalk s t ?_
  obtain ⟨p, hp⟩ := hT.1.exists_walk_length_eq_dist s t
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have hsub := (hT.2.subsingleton_path s t).elim
    ⟨p, p.isPath_of_length_eq_dist hp⟩ ⟨q, q.isPath_of_length_eq_dist hq⟩
  exact congrArg Subtype.val hsub.symm

/-- On any finite tree `G`, `betweennessCentrality G v` simplifies to the sum of
`G.shortestPathThroughCount st.1 st.2 v` over ordered off-diagonal pairs distinct from `v`. -/
theorem betweennessCentrality_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (v : V) :
    betweennessCentrality G v = ∑ st ∈ (Finset.univ.erase v).offDiag,
      (G.shortestPathThroughCount st.1 st.2 v : ℝ) := by
  rw [betweennessCentrality_def]
  refine Finset.sum_congr rfl fun st _ ↦ ?_
  rw [shortestPathCount_eq_one_of_isTree hT st.1 st.2, Nat.cast_one, div_one]

/-- Predicate that `X` is a dominant (Perron–Frobenius) eigenvector centrality score of `G`
with eigenvalue `lam`. -/
def IsEigenvectorCentrality {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) (X : V → ℝ) : Prop :=
  G.adjMatrix ℝ *ᵥ X = lam • X ∧ (∀ v : V, 0 ≤ X v) ∧ X ≠ 0 ∧
    ∀ (μ : ℝ) (Y : V → ℝ), Y ≠ 0 → G.adjMatrix ℝ *ᵥ Y = μ • Y → |μ| ≤ lam

/-- Characterization of `Papers.arxiv_2303_18079.IsEigenvectorCentrality`. -/
@[simp, grind =] theorem isEigenvectorCentrality_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (X : V → ℝ) :
    IsEigenvectorCentrality G lam X ↔
      G.adjMatrix ℝ *ᵥ X = lam • X ∧ (∀ v : V, 0 ≤ X v) ∧ X ≠ 0 ∧
        ∀ (μ : ℝ) (Y : V → ℝ), Y ≠ 0 → G.adjMatrix ℝ *ᵥ Y = μ • Y → |μ| ≤ lam := Iff.rfl

private noncomputable def walkToAdjQuiverPath {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (G.adjMatrix ℝ).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (G.adjMatrix ℝ).toQuiver _
  | _, _, .cons h w =>
    let e : @Quiver.Hom V (G.adjMatrix ℝ).toQuiver _ _ :=
      PLift.up (by
        rw [SimpleGraph.adjMatrix_apply, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
        exact zero_lt_one)
    @Quiver.Path.comp V (G.adjMatrix ℝ).toQuiver _ _ _
      (@Quiver.Path.cons V (G.adjMatrix ℝ).toQuiver _ _ _
        (@Quiver.Path.nil V (G.adjMatrix ℝ).toQuiver _) e)
      (walkToAdjQuiverPath w)

private lemma walkToAdjQuiverPath_length {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (w : G.Walk u v) :
    @Quiver.Path.length V (G.adjMatrix ℝ).toQuiver _ _ (walkToAdjQuiverPath w) = w.length := by
  induction w with
  | nil => rfl
  | cons h w' ih =>
    dsimp only [walkToAdjQuiverPath]
    rw [@Quiver.Path.length_comp V (G.adjMatrix ℝ).toQuiver, ih]
    exact Nat.add_comm 1 w'.length

/-- The adjacency matrix of a connected nontrivial simple graph is irreducible. -/
theorem isIrreducible_adjMatrix_of_connected {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.adjMatrix ℝ).IsIrreducible := by
  refine ⟨fun i j ↦ by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num, fun i j ↦ ?_⟩
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨w₁⟩ := hconn i k
  obtain ⟨w₂⟩ := hconn k j
  have hw₁_pos : 0 < w₁.length := by
    by_contra h0
    have hlen : w₁.length = 0 := by omega
    exact hki (w₁.eq_of_length_eq_zero hlen).symm
  refine ⟨walkToAdjQuiverPath (w₁.append w₂), ?_⟩
  rw [walkToAdjQuiverPath_length, SimpleGraph.Walk.length_append]
  omega

/-- **Perron–Frobenius eigenvector centrality existence**: whenever `G.adjMatrix ℝ` is
irreducible on a nonempty finite vertex set, there exist `lam > 0` and a strictly positive
eigenvector centrality score `X > 0`. -/
theorem exists_isEigenvectorCentrality_of_isIrreducible {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hirr : (G.adjMatrix ℝ).IsIrreducible) :
    ∃ (lam : ℝ) (X : V → ℝ),
      0 < lam ∧ (∀ v : V, 0 < X v) ∧ IsEigenvectorCentrality G lam X := by
  classical
  let A := G.adjMatrix ℝ
  obtain ⟨r, hr, X, hXpos, hAX⟩ := hirr.exists_mulVec_eq_smul
  have hAw : Aᵀ *ᵥ X = r • X := by
    rw [show Aᵀ = A from G.isSymm_adjMatrix, hAX]
  refine ⟨r, X, hr, hXpos, hAX, fun v ↦ (hXpos v).le, ?_, ?_⟩
  · intro h0
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hX0 : X v₀ = 0 := congrFun h0 v₀
    linarith [hXpos v₀]
  · intro μ Y hY hAY
    have hnn : ∀ i j : V, 0 ≤ A i j := fun i j ↦ hirr.nonneg i j
    have hpt : ∀ i : V, |μ| * |Y i| ≤ ∑ j : V, A i j * |Y j| := fun i ↦ calc
      |μ| * |Y i| = |(A *ᵥ Y) i| := by rw [hAY, Pi.smul_apply, smul_eq_mul, abs_mul]
      _ = |∑ j : V, A i j * Y j| := by simp [mulVec, dotProduct]
      _ ≤ ∑ j : V, |A i j * Y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, A i j * |Y j| := Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hnn i j)]
    have hsum_le : |μ| * ∑ i : V, X i * |Y i| ≤ r * ∑ i : V, X i * |Y i| := calc
      |μ| * ∑ i : V, X i * |Y i| = ∑ i : V, X i * (|μ| * |Y i|) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : V, X i * ∑ j : V, A i j * |Y j| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hXpos i).le
      _ = ∑ j : V, (∑ i : V, A i j * X i) * |Y j| := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : V, (r * X j) * |Y j| := Finset.sum_congr rfl fun j _ ↦ by
        have hcol : ∑ i : V, A i j * X i = (Aᵀ *ᵥ X) j := by simp [mulVec, dotProduct]
        rw [hcol, hAw, Pi.smul_apply, smul_eq_mul]
      _ = r * ∑ i : V, X i * |Y i| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    obtain ⟨v₁, hv₁⟩ := Function.ne_iff.mp hY
    have hdot_pos : 0 < ∑ i : V, X i * |Y i| :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hXpos i).le (abs_nonneg _))
        ⟨v₁, Finset.mem_univ v₁, mul_pos (hXpos v₁) (abs_pos.mpr hv₁)⟩
    exact le_of_mul_le_mul_right hsum_le hdot_pos

/-- Every connected nontrivial finite simple graph admits a strictly positive Perron–Frobenius
eigenvector centrality score. -/
theorem exists_isEigenvectorCentrality_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ (lam : ℝ) (X : V → ℝ),
      0 < lam ∧ (∀ v : V, 0 < X v) ∧ IsEigenvectorCentrality G lam X :=
  exists_isEigenvectorCentrality_of_isIrreducible G (isIrreducible_adjMatrix_of_connected hconn)

/-- On any connected nontrivial finite simple graph, every `IsEigenvectorCentrality` pair
`(lam, X)` has strictly positive eigenvalue `lam > 0` and strictly positive entries `X v > 0`. -/
theorem isEigenvectorCentrality_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {lam : ℝ} {X : V → ℝ}
    (hX : IsEigenvectorCentrality G lam X) : 0 < lam ∧ ∀ v : V, 0 < X v := by
  have hirr := isIrreducible_adjMatrix_of_connected hconn
  obtain ⟨hAX, hnn, hX0, -⟩ := hX
  obtain ⟨r, hr, v, hv, hAv⟩ := hirr.exists_mulVec_eq_smul
  have hlam : lam = r := hirr.eq_of_mulVec_eq_smul_of_nonneg hv hAv hnn hX0 hAX
  exact ⟨hlam ▸ hr, hirr.pos_of_mulVec_eq_smul hnn hX0 hAX⟩

/-- On any connected nontrivial finite simple graph, `IsEigenvectorCentrality` is unique in
eigenvalue and unique up to positive scalar multiplication. -/
theorem isEigenvectorCentrality_unique_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {lam₁ lam₂ : ℝ}
    {X₁ X₂ : V → ℝ} (h₁ : IsEigenvectorCentrality G lam₁ X₁)
    (h₂ : IsEigenvectorCentrality G lam₂ X₂) :
    lam₁ = lam₂ ∧ ∃ c : ℝ, 0 < c ∧ X₂ = c • X₁ := by
  have hirr := isIrreducible_adjMatrix_of_connected hconn
  have hpos₁ := (isEigenvectorCentrality_pos_of_connected hconn h₁).2
  have hlam : lam₂ = lam₁ :=
    hirr.eq_of_mulVec_eq_smul_of_nonneg hpos₁ h₁.1 h₂.2.1 h₂.2.2.1 h₂.1
  exact ⟨hlam.symm, hirr.exists_pos_eq_smul_of_mulVec_eq_smul hpos₁ h₁.1 h₂.2.1 h₂.2.2.1 h₂.1⟩

/-- On any connected nontrivial finite simple graph, two `ℓ₂`-unit `IsEigenvectorCentrality`
solutions coincide identically. -/
theorem isEigenvectorCentrality_eq_of_dotProduct_eq_one_of_connected {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {lam₁ lam₂ : ℝ} {X₁ X₂ : V → ℝ} (h₁ : IsEigenvectorCentrality G lam₁ X₁)
    (h₂ : IsEigenvectorCentrality G lam₂ X₂) (hu₁ : X₁ ⬝ᵥ X₁ = 1) (hu₂ : X₂ ⬝ᵥ X₂ = 1) :
    lam₁ = lam₂ ∧ X₁ = X₂ := by
  obtain ⟨hlam, c, hc, rfl⟩ := isEigenvectorCentrality_unique_of_connected hconn h₁ h₂
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu₁, mul_one] at hu₂
  have hc1 : c = 1 := by nlinarith
  exact ⟨hlam, by rw [hc1, one_smul]⟩

/-- Every connected nontrivial finite simple graph admits a unique `ℓ₂`-unit
`IsEigenvectorCentrality` eigenpair `(lam, X)`. -/
theorem existsUnique_unit_isEigenvectorCentrality_of_connected {V : Type*} [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃! p : ℝ × (V → ℝ), IsEigenvectorCentrality G p.1 p.2 ∧ p.2 ⬝ᵥ p.2 = 1 := by
  obtain ⟨lam, X, _, hXpos, hAX, hnn, hX0, hdom⟩ :=
    exists_isEigenvectorCentrality_of_connected G hconn
  obtain ⟨v₀⟩ := hconn.nonempty
  have hdot_pos : 0 < X ⬝ᵥ X :=
    Finset.sum_pos (fun v _ ↦ mul_pos (hXpos v) (hXpos v)) ⟨v₀, Finset.mem_univ v₀⟩
  let c := Real.sqrt (X ⬝ᵥ X)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hdot_pos
  have hY_unit : (c⁻¹ • X) ⬝ᵥ (c⁻¹ • X) = 1 := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : c * c = X ⬝ᵥ X := Real.mul_self_sqrt hdot_pos.le
    calc c⁻¹ * (c⁻¹ * (X ⬝ᵥ X)) = (c * c)⁻¹ * (X ⬝ᵥ X) := by ring
      _ = (X ⬝ᵥ X)⁻¹ * (X ⬝ᵥ X) := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ hdot_pos.ne'
  have hY : IsEigenvectorCentrality G lam (c⁻¹ • X) :=
    ⟨by rw [mulVec_smul, hAX, smul_comm],
      fun v ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hnn v),
      smul_ne_zero (inv_ne_zero hc_pos.ne') hX0, hdom⟩
  refine ⟨(lam, c⁻¹ • X), ⟨hY, hY_unit⟩, fun ⟨lam', Y'⟩ ⟨hY', hY'_unit⟩ ↦ ?_⟩
  obtain ⟨hlam, hvec⟩ :=
    isEigenvectorCentrality_eq_of_dotProduct_eq_one_of_connected hconn hY hY' hY_unit hY'_unit
  exact Prod.ext hlam.symm hvec.symm

/-- Predicate that `pr` is a PageRank centrality distribution of `G` with damping `d ∈ [0, 1)`. -/
def IsPageRank {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℝ) (pr : V → ℝ) : Prop :=
  0 ≤ d ∧ d < 1 ∧ (∀ v : V, 0 ≤ pr v) ∧ (∑ v : V, pr v = 1) ∧
    ∀ v : V, pr v = (1 - d) / (Fintype.card V : ℝ) +
      d * ∑ u ∈ G.neighborFinset v, pr u / (G.degree u : ℝ)

/-- Characterization of `Papers.arxiv_2303_18079.IsPageRank`. -/
@[simp, grind =] theorem isPageRank_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℝ) (pr : V → ℝ) :
    IsPageRank G d pr ↔ 0 ≤ d ∧ d < 1 ∧ (∀ v : V, 0 ≤ pr v) ∧ (∑ v : V, pr v = 1) ∧
      ∀ v : V, pr v = (1 - d) / (Fintype.card V : ℝ) +
        d * ∑ u ∈ G.neighborFinset v, pr u / (G.degree u : ℝ) := Iff.rfl

private lemma pageRankStep_eq_neighbor_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ u : V, 0 < G.degree u) (d : ℝ) (pr : V → ℝ) (v : V) :
    G.pageRankStep d pr v = (1 - d) / (Fintype.card V : ℝ) +
      d * ∑ u ∈ G.neighborFinset v, pr u / (G.degree u : ℝ) := by
  classical
  rw [SimpleGraph.pageRankStep_apply, add_comm]
  congr 2
  have hsum : ∑ u : V, G.stochasticWalkMatrix u v * pr u =
      ∑ u ∈ G.neighborFinset v, pr u / (G.degree u : ℝ) := by
    have hpt : ∀ u : V, G.stochasticWalkMatrix u v * pr u =
        if u ∈ G.neighborFinset v then pr u / (G.degree u : ℝ) else 0 := fun u ↦ by
      rw [SimpleGraph.stochasticWalkMatrix_apply,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (hdeg u).ne']
      by_cases hadj : G.Adj u v
      · have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
        simp [hadj, hmem, div_eq_inv_mul, mul_comm]
      · have hmem : u ∉ G.neighborFinset v := fun h ↦ hadj ((G.mem_neighborFinset v u).mp h).symm
        simp [hadj, hmem]
    simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact hsum

/-- Bridge identifying `Papers.arxiv_2303_18079.IsPageRank` on graphs without isolated vertices
with equality `pr = G.pageRankVec d`. -/
theorem isPageRank_iff_eq_pageRankVec {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ u : V, 0 < G.degree u) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (pr : V → ℝ) : IsPageRank G d pr ↔ pr = G.pageRankVec d := by
  rw [isPageRank_iff]
  constructor
  · rintro ⟨_, _, _, _, hfp⟩
    refine G.eq_pageRankVec_of_pageRankStep_eq hd0 hd1 (funext fun v ↦ ?_)
    rw [pageRankStep_eq_neighbor_sum G hdeg d pr v, ← hfp v]
  · rintro rfl
    refine ⟨hd0, hd1, G.pageRankVec_nonneg d, G.sum_pageRankVec_eq_one hd0 hd1, fun v ↦ ?_⟩
    rw [← pageRankStep_eq_neighbor_sum G hdeg d (G.pageRankVec d) v,
      congrFun (G.pageRankVec_fixedPoint hd0 hd1) v]

/-- Existence and uniqueness of the PageRank centrality distribution for `d ∈ [0, 1)` on any
nonempty finite graph without isolated vertices. -/
theorem existsUnique_isPageRank {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ u : V, 0 < G.degree u) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∃! pr : V → ℝ, IsPageRank G d pr :=
  ⟨G.pageRankVec d, (isPageRank_iff_eq_pageRankVec G hdeg hd0 hd1 _).mpr rfl,
    fun pr hpr ↦ (isPageRank_iff_eq_pageRankVec G hdeg hd0 hd1 pr).mp hpr⟩

end CentralityDefinitions

/-! ### 2. Isomorphism Invariance and Vanishing on Vertex-Transitive / Regular Graphs -/

section SymmetryAndVanishing

/-- Graph isomorphism invariance of `Papers.arxiv_2303_18079.degreeCentrality`. -/
theorem Iso.degreeCentrality_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    degreeCentrality H (e v) = degreeCentrality G v := by
  rw [degreeCentrality_def, degreeCentrality_def]
  have hset : H.neighborSet (e v) = e '' G.neighborSet v := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    exact ⟨fun h ↦ ⟨e.symm w, by simpa using (e.symm.map_rel_iff (a := e v) (b := w)).mpr h,
      e.apply_symm_apply w⟩, fun ⟨u, hu, hwu⟩ ↦ hwu ▸ (e.map_rel_iff.mpr hu)⟩
  rw [hset, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphism invariance of `Papers.arxiv_2303_18079.closenessCentrality`. -/
theorem Iso.closenessCentrality_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    closenessCentrality H (e v) = closenessCentrality G v := by
  classical
  rw [closenessCentrality_def, closenessCentrality_def]
  have hreach : (∀ w : W, H.Reachable (e v) w) ↔ (∀ u : V, G.Reachable v u) := by
    constructor
    · intro h u; obtain ⟨p⟩ := h (e u)
      exact ⟨(p.map e.symm.toHom).copy (by simp) (by simp)⟩
    · intro h w; obtain ⟨p⟩ := h (e.symm w)
      exact ⟨(p.map e.toHom).copy rfl (by simp)⟩
  by_cases h1 : ∀ w : W, H.Reachable (e v) w <;> by_cases h2 : ∀ u : V, G.Reachable v u
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    congr 1
    exact (Fintype.sum_equiv e.toEquiv (fun u ↦ (G.dist v u : ℝ))
      (fun w ↦ (H.dist (e v) w : ℝ)) fun u ↦ by
        change (G.dist v u : ℝ) = (H.dist (e v) (e u) : ℝ); rw [e.dist_eq]).symm
  · exact absurd (hreach.mp h1) h2
  · exact absurd (hreach.mpr h2) h1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- Graph isomorphism invariance of `Papers.arxiv_2303_18079.harmonicCentrality`. -/
theorem Iso.harmonicCentrality_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    harmonicCentrality H (e v) = harmonicCentrality G v :=
  (e.rawHarmonic_eq v).symm

private lemma iso_shortestPathCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s t : V) :
    H.shortestPathCount (e s) (e t) = G.shortestPathCount s t := by
  classical
  rw [SimpleGraph.shortestPathCount_apply, SimpleGraph.shortestPathCount_apply]
  symm
  refine Finset.card_bij (fun w _ ↦ w.map e.toHom) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
    (fun p hp ↦ ?_)
  · rw [SimpleGraph.mem_finsetWalkLength_iff] at hw ⊢
    rw [SimpleGraph.Walk.length_map, e.dist_eq, hw]
  · refine SimpleGraph.Walk.ext_support
      ((List.map_injective_iff.mpr (show Function.Injective e.toHom from e.injective)) ?_)
    simpa only [SimpleGraph.Walk.support_map] using congrArg SimpleGraph.Walk.support h
  · rw [SimpleGraph.mem_finsetWalkLength_iff] at hp
    refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply s) (e.symm_apply_apply t), ?_, ?_⟩
    · rw [SimpleGraph.mem_finsetWalkLength_iff, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.length_map, ← e.dist_eq, hp]
    · refine SimpleGraph.Walk.ext_support ?_
      rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_map, List.map_map]
      exact List.map_id'' (fun x ↦ e.apply_symm_apply x) p.support

private lemma iso_shortestPathThroughCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s t v : V) :
    H.shortestPathThroughCount (e s) (e t) (e v) = G.shortestPathThroughCount s t v := by
  classical
  rw [SimpleGraph.shortestPathThroughCount_apply, SimpleGraph.shortestPathThroughCount_apply]
  symm
  refine Finset.card_bij (fun w _ ↦ w.map e.toHom) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
    (fun p hp ↦ ?_)
  · rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hw ⊢
    refine ⟨by rw [SimpleGraph.Walk.length_map, e.dist_eq, hw.1], ?_⟩
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map_of_mem hw.2
  · refine SimpleGraph.Walk.ext_support
      ((List.map_injective_iff.mpr (show Function.Injective e.toHom from e.injective)) ?_)
    simpa only [SimpleGraph.Walk.support_map] using congrArg SimpleGraph.Walk.support h
  · rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hp
    refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply s) (e.symm_apply_apply t), ?_, ?_⟩
    · rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.length_map, ← e.dist_eq, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_map]
      refine ⟨hp.1, ?_⟩
      simpa only [show e.symm.toHom (e v) = v from e.symm_apply_apply v] using
        List.mem_map_of_mem (f := e.symm.toHom) hp.2
    · refine SimpleGraph.Walk.ext_support ?_
      rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_map, List.map_map]
      exact List.map_id'' (fun x ↦ e.apply_symm_apply x) p.support

/-- Graph isomorphism invariance of `Papers.arxiv_2303_18079.betweennessCentrality`. -/
theorem Iso.betweennessCentrality_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    betweennessCentrality H (e v) = betweennessCentrality G v := by
  classical
  rw [betweennessCentrality_def, betweennessCentrality_def]
  let fEmb : V × V ↪ W × W :=
    ⟨fun p ↦ (e p.1, e p.2), fun p q h ↦
      Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))⟩
  have hmap : (Finset.univ.erase (e v)).offDiag = (Finset.univ.erase v).offDiag.map fEmb := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
    constructor
    · rintro ⟨hp1, hp2, hne⟩
      refine ⟨(e.symm p.1, e.symm p.2), ⟨fun h ↦ hp1 (by simp [← h]),
        fun h ↦ hp2 (by simp [← h]), fun h ↦ hne (by simpa using congrArg e h)⟩,
        Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)⟩
    · rintro ⟨q, ⟨hq1, hq2, hne⟩, rfl⟩
      exact ⟨e.injective.ne hq1, e.injective.ne hq2, fun h ↦ hne (e.injective h)⟩
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun st _ ↦ ?_
  change (H.shortestPathThroughCount (e st.1) (e st.2) (e v) : ℝ) /
    (H.shortestPathCount (e st.1) (e st.2) : ℝ) = _
  rw [iso_shortestPathThroughCount_eq, iso_shortestPathCount_eq]

/-- Graph isomorphism invariance of `Papers.arxiv_2303_18079.IsEigenvectorCentrality`. -/
theorem Iso.isEigenvectorCentrality_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (lam : ℝ) (X : W → ℝ) :
    IsEigenvectorCentrality H lam X ↔ IsEigenvectorCentrality G lam (X ∘ e) := by
  classical
  rw [Papers.arxiv_2303_18079.isEigenvectorCentrality_iff H,
    Papers.arxiv_2303_18079.isEigenvectorCentrality_iff G]
  have hmul : ∀ (μ : ℝ) (Z : W → ℝ),
      H.adjMatrix ℝ *ᵥ Z = μ • Z ↔ G.adjMatrix ℝ *ᵥ (Z ∘ e) = μ • (Z ∘ e) := fun μ Z ↦ by
    have hsum : ∀ v : V, (H.adjMatrix ℝ *ᵥ Z) (e v) = (G.adjMatrix ℝ *ᵥ (Z ∘ e)) v := fun v ↦ by
      rw [SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply]
      refine Finset.sum_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦
        e.symm.injective h) (fun u hu ↦ ⟨e u, ?_, by simp⟩) (fun w _ ↦ by simp)
      · rw [SimpleGraph.mem_neighborFinset, ← e.map_adj_iff, e.apply_symm_apply]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      · rw [SimpleGraph.mem_neighborFinset, e.map_adj_iff]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    constructor
    · intro h; ext v; rw [← hsum v, h]; rfl
    · intro h; ext w; have hw := congrFun h (e.symm w)
      have hv := hsum (e.symm w); rw [e.apply_symm_apply] at hv
      rw [hv, hw]; simp [Function.comp_apply]
  have hnn : (∀ w : W, 0 ≤ X w) ↔ (∀ v : V, 0 ≤ (X ∘ e) v) :=
    ⟨fun h v ↦ h (e v), fun h w ↦ by simpa using h (e.symm w)⟩
  have hne : ∀ (Z : W → ℝ), Z ≠ 0 ↔ Z ∘ e ≠ 0 := fun Z ↦ by
    rw [ne_eq, ne_eq, not_iff_not]
    exact ⟨fun h ↦ by subst h; rfl, fun h ↦ funext fun w ↦ by
      have hw := congrFun h (e.symm w); simpa using hw⟩
  have hspec : (∀ (μ : ℝ) (Z : W → ℝ), Z ≠ 0 → H.adjMatrix ℝ *ᵥ Z = μ • Z → |μ| ≤ lam) ↔
      (∀ (μ : ℝ) (Y : V → ℝ), Y ≠ 0 → G.adjMatrix ℝ *ᵥ Y = μ • Y → |μ| ≤ lam) := by
    constructor
    · intro hH μ Y hY hAY
      let Z : W → ℝ := Y ∘ e.symm
      have hZe : Z ∘ e = Y := funext fun v ↦ by simp [Z]
      exact hH μ Z ((hne Z).mpr (by rwa [hZe])) ((hmul μ Z).mpr (by rwa [hZe]))
    · intro hG μ Z hZ hAZ
      exact hG μ (Z ∘ e) ((hne Z).mp hZ) ((hmul μ Z).mp hAZ)
  rw [hmul lam X, hnn, hne X, hspec]

/-- Graph isomorphism invariance of `Papers.arxiv_2303_18079.IsPageRank`. -/
theorem Iso.isPageRank_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (d : ℝ)
    (pr : W → ℝ) : IsPageRank H d pr ↔ IsPageRank G d (pr ∘ e) := by
  rw [Papers.arxiv_2303_18079.isPageRank_iff H,
    Papers.arxiv_2303_18079.isPageRank_iff G, e.card_eq]
  have hnn : (∀ w : W, 0 ≤ pr w) ↔ (∀ v : V, 0 ≤ (pr ∘ e) v) :=
    ⟨fun h v ↦ h (e v), fun h w ↦ by simpa using h (e.symm w)⟩
  have hsum : (∑ w : W, pr w = 1) ↔ (∑ v : V, (pr ∘ e) v = 1) := by
    rw [← e.toEquiv.sum_comp pr]; rfl
  have heq : (∀ w : W, pr w = (1 - d) / (Fintype.card W : ℝ) +
      d * ∑ u ∈ H.neighborFinset w, pr u / (H.degree u : ℝ)) ↔
      (∀ v : V, (pr ∘ e) v = (1 - d) / (Fintype.card W : ℝ) +
        d * ∑ u ∈ G.neighborFinset v, (pr ∘ e) u / (G.degree u : ℝ)) := by
    have hterm : ∀ v : V,
        ∑ u ∈ H.neighborFinset (e v), pr u / (H.degree u : ℝ) =
          ∑ u ∈ G.neighborFinset v, (pr ∘ e) u / (G.degree u : ℝ) := fun v ↦ by
      refine Finset.sum_bij (fun u _ ↦ e.symm u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦
        e.symm.injective h) (fun u hu ↦ ⟨e u, ?_, by simp⟩) (fun u _ ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset, ← e.map_adj_iff, e.apply_symm_apply]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      · rw [SimpleGraph.mem_neighborFinset, e.map_adj_iff]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      · rw [Function.comp_apply, e.apply_symm_apply, ← e.degree_eq (e.symm u), e.apply_symm_apply]
    constructor
    · intro h v; rw [Function.comp_apply, ← hterm v]; exact h (e v)
    · intro h w; rw [← e.apply_symm_apply w, hterm (e.symm w)]; exact h (e.symm w)
  rw [hnn, hsum, heq]

/-- `Papers.arxiv_2303_18079.degreeCentrality` is constant on any vertex-transitive graph. -/
theorem degreeCentrality_const_of_vertexTransitive {V : Type*} [Nonempty V]
    {G : SimpleGraph V} (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) :
    ∃ c : ℝ, degreeCentrality G = Function.const V c :=
  vertexTransitive_const ht fun φ ↦ Iso.degreeCentrality_eq φ

/-- `Papers.arxiv_2303_18079.closenessCentrality` is constant on any vertex-transitive graph. -/
theorem closenessCentrality_const_of_vertexTransitive {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) :
    ∃ c : ℝ, closenessCentrality G = Function.const V c :=
  vertexTransitive_const ht fun φ ↦ Iso.closenessCentrality_eq φ

/-- `Papers.arxiv_2303_18079.harmonicCentrality` is constant on any vertex-transitive graph. -/
theorem harmonicCentrality_const_of_vertexTransitive {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) :
    ∃ c : ℝ, harmonicCentrality G = Function.const V c :=
  vertexTransitive_const ht fun φ ↦ Iso.harmonicCentrality_eq φ

/-- `Papers.arxiv_2303_18079.betweennessCentrality` is constant on any vertex-transitive
graph. -/
theorem betweennessCentrality_const_of_vertexTransitive {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) :
    ∃ c : ℝ, betweennessCentrality G = Function.const V c :=
  vertexTransitive_const ht fun φ ↦ Iso.betweennessCentrality_eq φ

/-- On a connected nontrivial vertex-transitive graph, `DE_G` of `degreeCentrality` vanishes. -/
theorem graphDispersionEntropy_degreeCentrality_eq_zero_of_vertexTransitive {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G (degreeCentrality G) m L c = 0 :=
  de_eq_zero_of_connected_const hconn (degreeCentrality_const_of_vertexTransitive ht) m L c

/-- On a connected nontrivial vertex-transitive graph, `DE_G` of `closenessCentrality` vanishes. -/
theorem graphDispersionEntropy_closenessCentrality_eq_zero_of_vertexTransitive {V : Type*}
    [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G (closenessCentrality G) m L c = 0 :=
  de_eq_zero_of_connected_const hconn (closenessCentrality_const_of_vertexTransitive ht) m L c

/-- On a connected nontrivial vertex-transitive graph, `DE_G` of `harmonicCentrality` vanishes. -/
theorem graphDispersionEntropy_harmonicCentrality_eq_zero_of_vertexTransitive {V : Type*}
    [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G (harmonicCentrality G) m L c = 0 :=
  de_eq_zero_of_connected_const hconn (harmonicCentrality_const_of_vertexTransitive ht) m L c

/-- On a connected nontrivial vertex-transitive graph, `DE_G` of `betweennessCentrality`
vanishes. -/
theorem graphDispersionEntropy_betweennessCentrality_eq_zero_of_vertexTransitive {V : Type*}
    [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (ht : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G (betweennessCentrality G) m L c = 0 :=
  de_eq_zero_of_connected_const hconn (betweennessCentrality_const_of_vertexTransitive ht) m L c

/-- Every cycle graph `SimpleGraph.cycleGraph (n + 3)` is vertex-transitive. -/
theorem cycleGraph_vertexTransitive (n : ℕ) (u v : Fin (n + 3)) :
    ∃ φ : SimpleGraph.cycleGraph (n + 3) ≃g SimpleGraph.cycleGraph (n + 3), φ u = v := by
  let k : Fin (n + 3) := v - u
  refine ⟨⟨Equiv.addRight k, fun {x y} ↦ ?_⟩, by simp [k]⟩
  change (x + k) - (y + k) = 1 ∨ (y + k) - (x + k) = 1 ↔ x - y = 1 ∨ y - x = 1
  simp only [add_sub_add_right_eq_sub]

/-- On `SimpleGraph.cycleGraph (n + 3)`, the dispersion entropies of degree, closeness, harmonic,
and betweenness centralities all vanish. -/
theorem graphDispersionEntropy_cycleGraph_centralities_eq_zero (n m L c : ℕ) [NeZero c] :
    let G := SimpleGraph.cycleGraph (n + 3)
    graphDispersionEntropy G (degreeCentrality G) m L c = 0 ∧
    graphDispersionEntropy G (closenessCentrality G) m L c = 0 ∧
    graphDispersionEntropy G (harmonicCentrality G) m L c = 0 ∧
    graphDispersionEntropy G (betweennessCentrality G) m L c = 0 := by
  have hconn : (SimpleGraph.cycleGraph (n + 3)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := n + 2)
  exact ⟨graphDispersionEntropy_degreeCentrality_eq_zero_of_vertexTransitive
      hconn (cycleGraph_vertexTransitive n) m L c,
    graphDispersionEntropy_closenessCentrality_eq_zero_of_vertexTransitive
      hconn (cycleGraph_vertexTransitive n) m L c,
    graphDispersionEntropy_harmonicCentrality_eq_zero_of_vertexTransitive
      hconn (cycleGraph_vertexTransitive n) m L c,
    graphDispersionEntropy_betweennessCentrality_eq_zero_of_vertexTransitive
      hconn (cycleGraph_vertexTransitive n) m L c⟩

/-- On any `d`-regular graph (`0 < d`) on a nonempty finite vertex type, the constant signal `1` is
a dominant eigenvector centrality score for eigenvalue `d` with vanishing
`graphDispersionEntropy`. -/
theorem isEigenvectorCentrality_const_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (m L c : ℕ) [NeZero c] :
    IsEigenvectorCentrality G (d : ℝ) (Function.const V (1 : ℝ)) ∧
      graphDispersionEntropy G (Function.const V (1 : ℝ)) m L c = 0 := by
  refine ⟨⟨?_, fun _ ↦ zero_le_one, fun h ↦ by
      obtain ⟨v₀⟩ := ‹Nonempty V›; have h0 := congrFun h v₀; simp at h0, ?_⟩, ?_⟩
  · ext v
    rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply,
      mul_one]
    simp only [Function.const_apply, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_one, hreg.degree_eq v]
  · intro μ Y hY hAY
    obtain ⟨v₀, _, hv₀⟩ :=
      Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ |Y v|) Finset.univ_nonempty
    obtain ⟨v₁, hv₁⟩ := Function.ne_iff.mp hY
    have hv₀_pos : 0 < |Y v₀| :=
      lt_of_lt_of_le (abs_pos.mpr hv₁) (hv₀ v₁ (Finset.mem_univ v₁))
    have hbound : |μ| * |Y v₀| ≤ (d : ℝ) * |Y v₀| := calc
      |μ| * |Y v₀| = |μ * Y v₀| := (abs_mul μ (Y v₀)).symm
      _ = |(G.adjMatrix ℝ *ᵥ Y) v₀| := by rw [hAY, Pi.smul_apply, smul_eq_mul]
      _ = |∑ u ∈ G.neighborFinset v₀, Y u| := by rw [SimpleGraph.adjMatrix_mulVec_apply]
      _ ≤ ∑ u ∈ G.neighborFinset v₀, |Y u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ G.neighborFinset v₀, |Y v₀| :=
        Finset.sum_le_sum fun u _ ↦ hv₀ u (Finset.mem_univ u)
      _ = (d : ℝ) * |Y v₀| := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
          hreg.degree_eq v₀]
    exact le_of_mul_le_mul_right hbound hv₀_pos
  · refine graphDispersionEntropy_const_of_not_isIsolated (fun v hv ↦ ?_) 1 m L c
    have hdeg := hreg.degree_eq v; rw [hv.degree_eq_zero] at hdeg; omega

/-- On any `k`-regular graph (`0 < k`) on a nonempty finite vertex type, the uniform distribution
`Function.const V (Fintype.card V : ℝ)⁻¹` is a PageRank centrality distribution for every damping
factor `d ∈ [0, 1)`, with vanishing `graphDispersionEntropy`. -/
theorem isPageRank_const_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (m L c : ℕ) [NeZero c] :
    IsPageRank G d (Function.const V ((Fintype.card V : ℝ)⁻¹)) ∧
      graphDispersionEntropy G (Function.const V ((Fintype.card V : ℝ)⁻¹)) m L c = 0 := by
  have hdeg : ∀ u : V, 0 < G.degree u := fun u ↦ by rw [hreg.degree_eq u]; exact hk
  refine ⟨?_, ?_⟩
  · rw [isPageRank_iff_eq_pageRankVec G hdeg hd0 hd1]
    exact (hreg.pageRankVec_eq hd0 hd1).symm
  · refine graphDispersionEntropy_const_of_not_isIsolated (fun v hv ↦ ?_) _ m L c
    have hd := hreg.degree_eq v; rw [hv.degree_eq_zero] at hd; omega

end SymmetryAndVanishing

/-! ### 3. Positive Dispersion Entropy Witnesses for All Six Centralities on $K_{1,3}$ -/

section PositiveCentralityWitnesses

/-- Positive `DE_G` witness for **degree centrality** on $K_{1,3} = \mathrm{starGraph}\,0$. -/
theorem exists_starGraph_degreeCentrality_pos_entropy :
    let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
    0 < graphDispersionEntropy K₁₃ (degreeCentrality K₁₃) 2 1 2 := by
  let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  have hstd : 0 < signalStd (degreeCentrality K₁₃) :=
    (signalStd_pos_iff _).mpr ⟨0, 1, by
      dsimp only [K₁₃]
      rw [degreeCentrality_apply, degreeCentrality_apply, SimpleGraph.degree_starGraph_center,
        SimpleGraph.degree_starGraph_of_ne_center (by decide : (1 : Fin 4) ≠ 0),
        Fintype.card_fin]
      norm_num⟩
  exact pos_de_of_signalStd_pos K₁₃ hstd

/-- Positive `DE_G` witness for **closeness centrality** on $K_{1,3} = \mathrm{starGraph}\,0$. -/
theorem exists_starGraph_closenessCentrality_pos_entropy :
    let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
    0 < graphDispersionEntropy K₁₃ (closenessCentrality K₁₃) 2 1 2 := by
  let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  have hconn : K₁₃.Connected := SimpleGraph.connected_starGraph 0
  have hd0 : ∀ u : Fin 4, u ≠ 0 → K₁₃.dist 0 u = 1 := fun u hu ↦ by
    have hadj : K₁₃.Adj 0 u := by
      dsimp only [K₁₃]
      exact SimpleGraph.starGraph_adj.mpr ⟨hu.symm, Or.inl rfl⟩
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have hd12 : K₁₃.dist 1 2 = 2 := by
    refine le_antisymm ?_ ?_
    · calc K₁₃.dist 1 2 ≤ K₁₃.dist 1 0 + K₁₃.dist 0 2 :=
            (hconn 1 0).dist_triangle_left 2
        _ = 1 + 1 := by
            rw [K₁₃.dist_comm, hd0 1 (by decide), hd0 2 (by decide)]
        _ = 2 := rfl
    · by_contra hlt
      have hle : K₁₃.dist 1 2 ≤ 1 := by omega
      have hne : (1 : Fin 4) ≠ 2 := by decide
      have hpos : 1 ≤ K₁₃.dist 1 2 := hconn.pos_dist_of_ne hne
      have heq : K₁₃.dist 1 2 = 1 := by omega
      have hadj : K₁₃.Adj 1 2 := SimpleGraph.dist_eq_one_iff_adj.mp heq
      dsimp only [K₁₃] at hadj
      rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj with ⟨_, h | h⟩ <;> simp at h
  have hd13 : K₁₃.dist 1 3 = 2 := by
    refine le_antisymm ?_ ?_
    · calc K₁₃.dist 1 3 ≤ K₁₃.dist 1 0 + K₁₃.dist 0 3 :=
            (hconn 1 0).dist_triangle_left 3
        _ = 1 + 1 := by
            rw [K₁₃.dist_comm, hd0 1 (by decide), hd0 3 (by decide)]
        _ = 2 := rfl
    · by_contra hlt
      have hle : K₁₃.dist 1 3 ≤ 1 := by omega
      have hne : (1 : Fin 4) ≠ 3 := by decide
      have hpos : 1 ≤ K₁₃.dist 1 3 := hconn.pos_dist_of_ne hne
      have heq : K₁₃.dist 1 3 = 1 := by omega
      have hadj : K₁₃.Adj 1 3 := SimpleGraph.dist_eq_one_iff_adj.mp heq
      dsimp only [K₁₃] at hadj
      rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj with ⟨_, h | h⟩ <;> simp at h
  have hc0 : closenessCentrality K₁₃ 0 = 1 / 3 := by
    rw [closenessCentrality_of_connected hconn, Fin.sum_univ_four, SimpleGraph.dist_self,
      hd0 1 (by decide), hd0 2 (by decide), hd0 3 (by decide)]
    norm_num
  have hc1 : closenessCentrality K₁₃ 1 = 1 / 5 := by
    rw [closenessCentrality_of_connected hconn, Fin.sum_univ_four, SimpleGraph.dist_self,
      K₁₃.dist_comm (u := 1) (v := 0), hd0 1 (by decide), hd12, hd13]
    norm_num
  have hstd : 0 < signalStd (closenessCentrality K₁₃) :=
    (signalStd_pos_iff _).mpr ⟨0, 1, by rw [hc0, hc1]; norm_num⟩
  exact pos_de_of_signalStd_pos K₁₃ hstd

/-- Positive `DE_G` witness for **harmonic centrality** on $K_{1,3} = \mathrm{starGraph}\,0$. -/
theorem exists_starGraph_harmonicCentrality_pos_entropy :
    let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
    0 < graphDispersionEntropy K₁₃ (harmonicCentrality K₁₃) 2 1 2 := by
  let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  have huniv : K₁₃.IsUniversal 0 := SimpleGraph.isUniversal_starGraph_self
  have hh0 : harmonicCentrality K₁₃ 0 = 3 := by
    rw [harmonicCentrality_eq_rawHarmonic,
      (K₁₃.rawHarmonic_eq_card_sub_one_iff_isUniversal 0).mpr huniv, Fintype.card_fin]
    norm_num
  have hh1 : harmonicCentrality K₁₃ 1 = 2 := by
    rw [harmonicCentrality_eq_rawHarmonic,
      K₁₃.rawHarmonic_eq_of_isUniversal_neighbor huniv (by decide : (1 : Fin 4) ≠ 0),
      SimpleGraph.degree_starGraph_of_ne_center (by decide : (1 : Fin 4) ≠ 0), Fintype.card_fin]
    norm_num
  have hstd : 0 < signalStd (harmonicCentrality K₁₃) :=
    (signalStd_pos_iff _).mpr ⟨0, 1, by rw [hh0, hh1]; norm_num⟩
  exact pos_de_of_signalStd_pos K₁₃ hstd

/-- Positive `DE_G` witness for **betweenness centrality** on $K_{1,3} = \mathrm{starGraph}\,0$. -/
theorem exists_starGraph_betweennessCentrality_pos_entropy :
    let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
    0 < graphDispersionEntropy K₁₃ (betweennessCentrality K₁₃) 2 1 2 := by
  let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  have hconn : K₁₃.Connected := SimpleGraph.connected_starGraph 0
  have hT : K₁₃.IsTree := ⟨hconn, SimpleGraph.isAcyclic_starGraph 0⟩
  have hd0 : ∀ u : Fin 4, u ≠ 0 → K₁₃.dist 0 u = 1 := fun u hu ↦
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.starGraph_adj.mpr ⟨hu.symm, Or.inl rfl⟩)
  have hdleaf : ∀ u v : Fin 4, u ≠ 0 → v ≠ 0 → u ≠ v → K₁₃.dist u v = 2 :=
    fun u v hu hv huv ↦ by
      refine le_antisymm ?_ ?_
      · calc K₁₃.dist u v ≤ K₁₃.dist u 0 + K₁₃.dist 0 v := (hconn u 0).dist_triangle_left v
          _ = 1 + 1 := by rw [K₁₃.dist_comm, hd0 u hu, hd0 v hv]
          _ = 2 := rfl
      · by_contra hlt
        have hpos : 1 ≤ K₁₃.dist u v := hconn.pos_dist_of_ne huv
        have heq : K₁₃.dist u v = 1 := by omega
        have hadj : K₁₃.Adj u v := SimpleGraph.dist_eq_one_iff_adj.mp heq
        rcases SimpleGraph.starGraph_adj.mp hadj with ⟨_, rfl | rfl⟩
        · exact hu rfl
        · exact hv rfl
  have hb0 : betweennessCentrality K₁₃ 0 = 6 := by
    rw [betweennessCentrality_of_isTree hT]
    have hterm : ∀ st ∈ (Finset.univ.erase (0 : Fin 4)).offDiag,
        (K₁₃.shortestPathThroughCount st.1 st.2 0 : ℝ) = 1 := fun st hst ↦ by
      simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at hst
      rcases hst with ⟨hs, ht, hne⟩
      have hdist : K₁₃.dist st.1 0 + K₁₃.dist 0 st.2 = K₁₃.dist st.1 st.2 := by
        rw [K₁₃.dist_comm (u := st.1), hd0 st.1 hs, hd0 st.2 ht, hdleaf st.1 st.2 hs ht hne]
      rw [SimpleGraph.shortestPathThroughCount_eq_mul (hconn _ _) (hconn _ _) hdist,
        shortestPathCount_eq_one_of_isTree hT, shortestPathCount_eq_one_of_isTree hT]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.offDiag_card,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 4)), Finset.card_univ, Fintype.card_fin]
    norm_num
  have hb1 : betweennessCentrality K₁₃ 1 = 0 := by
    rw [betweennessCentrality_of_isTree hT]
    refine Finset.sum_eq_zero fun ⟨s, t⟩ hst ↦ ?_
    simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at hst
    rcases hst with ⟨hs, ht, hne⟩
    have hzero : K₁₃.shortestPathThroughCount s t 1 = 0 := by
      refine SimpleGraph.shortestPathThroughCount_eq_zero_of_not_geodesic fun ⟨_, _, hdist⟩ ↦ ?_
      by_cases hs0 : s = 0
      · subst hs0
        have ht0 : t ≠ 0 := hne.symm
        rw [hd0 1 (by decide), hdleaf 1 t (by decide) ht0 ht.symm, hd0 t ht0] at hdist
        omega
      · by_cases ht0 : t = 0
        · subst ht0
          rw [hdleaf s 1 hs0 (by decide) hs, K₁₃.dist_comm (u := 1), hd0 1 (by decide),
            K₁₃.dist_comm (u := s), hd0 s hs0] at hdist
          omega
        · rw [hdleaf s 1 hs0 (by decide) hs, hdleaf 1 t (by decide) ht0 ht.symm,
            hdleaf s t hs0 ht0 hne] at hdist
          omega
    rw [hzero, Nat.cast_zero]
  have hstd : 0 < signalStd (betweennessCentrality K₁₃) :=
    (signalStd_pos_iff _).mpr ⟨0, 1, by rw [hb0, hb1]; norm_num⟩
  exact pos_de_of_signalStd_pos K₁₃ hstd

/-- Every eigenvector centrality score on $K_{1,3} = \mathrm{starGraph}\,0$ has strictly positive
graph dispersion entropy. -/
theorem graphDispersionEntropy_pos_of_isEigenvectorCentrality_starGraph {lam : ℝ}
    {X : Fin 4 → ℝ} (hX : IsEigenvectorCentrality (SimpleGraph.starGraph (0 : Fin 4)) lam X) :
    0 < graphDispersionEntropy (SimpleGraph.starGraph (0 : Fin 4)) X 2 1 2 := by
  let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  have hconn : K₁₃.Connected := SimpleGraph.connected_starGraph 0
  have hXpos : ∀ v : Fin 4, 0 < X v := (isEigenvectorCentrality_pos_of_connected hconn hX).2
  have hAX : K₁₃.adjMatrix ℝ *ᵥ X = lam • X := hX.1
  have hrow : ∀ v : Fin 4, (K₁₃.adjMatrix ℝ *ᵥ X) v = lam * X v := fun v ↦ by
    rw [hAX, Pi.smul_apply, smul_eq_mul]
  have hnb0 : K₁₃.neighborFinset 0 = {1, 2, 3} := by
    dsimp only [K₁₃]
    ext x; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj]; fin_cases x <;> simp
  have hleaf : ∀ i : Fin 4, i ≠ 0 → X 0 = lam * X i := fun i hi ↦ by
    have hnb : K₁₃.neighborFinset i = {0} := by
      dsimp only [K₁₃]
      ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.starGraph_adj]
      fin_cases i
      · exact absurd rfl hi
      · fin_cases x <;> simp
      · fin_cases x <;> simp
      · fin_cases x <;> simp
    have := hrow i; rwa [SimpleGraph.adjMatrix_mulVec_apply, hnb, Finset.sum_singleton] at this
  have hne01 : X 0 ≠ X 1 := by
    intro heq
    have h0 : X 1 + X 2 + X 3 = lam * X 0 := by
      have := hrow 0
      rw [SimpleGraph.adjMatrix_mulVec_apply, hnb0, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at this
      linarith
    have h1 := hleaf 1 (by decide)
    have h2 := hleaf 2 (by decide)
    have h3 := hleaf 3 (by decide)
    have hX0 : 0 < X 0 := hXpos 0
    have hlam1 : lam = 1 := mul_right_cancel₀ hX0.ne' (by rw [heq]; linarith [h1])
    rw [hlam1, one_mul] at h0 h1 h2 h3
    linarith
  exact pos_de_of_signalStd_pos K₁₃ ((signalStd_pos_iff X).mpr ⟨0, 1, hne01⟩)

/-- Positive `DE_G` witness for **eigenvector centrality** on $K_{1,3} = \mathrm{starGraph}\,0$. -/
theorem exists_starGraph_eigenvectorCentrality_pos_entropy :
    let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
    ∃ (lam : ℝ) (X : Fin 4 → ℝ),
      0 < lam ∧ (∀ v : Fin 4, 0 < X v) ∧
      IsEigenvectorCentrality K₁₃ lam X ∧
      0 < graphDispersionEntropy K₁₃ X 2 1 2 := by
  let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  obtain ⟨lam, X, hlam, hpos, hX⟩ :=
    exists_isEigenvectorCentrality_of_connected K₁₃ (SimpleGraph.connected_starGraph 0)
  exact ⟨lam, X, hlam, hpos, hX, graphDispersionEntropy_pos_of_isEigenvectorCentrality_starGraph hX⟩

/-- Positive `DE_G` witness for **PageRank centrality** (`d = 1 / 2`) on
$K_{1,3} = \mathrm{starGraph}\,0$. -/
theorem exists_starGraph_pageRank_pos_entropy :
    let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
    ∃ pr : Fin 4 → ℝ,
      IsPageRank K₁₃ (1 / 2) pr ∧
      0 < graphDispersionEntropy K₁₃ pr 2 1 2 := by
  let K₁₃ : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  have hdeg : ∀ u : Fin 4, 0 < K₁₃.degree u := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]; norm_num
    · rw [SimpleGraph.degree_starGraph_of_ne_center hu]; norm_num
  obtain ⟨pr, hpr, _⟩ :=
    existsUnique_isPageRank K₁₃ hdeg (d := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, hsum, hfp⟩ := (isPageRank_iff K₁₃ (1 / 2) pr).mp hpr
  have hne01 : pr 0 ≠ pr 1 := by
    intro heq
    have hnb0 : K₁₃.neighborFinset 0 = {1, 2, 3} := by
      dsimp only [K₁₃]
      ext x; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj]; fin_cases x <;> simp
    have hnb_leaf : ∀ i : Fin 4, i ≠ 0 → K₁₃.neighborFinset i = {0} := fun i hi ↦ by
      dsimp only [K₁₃]
      ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.starGraph_adj]
      fin_cases i
      · exact absurd rfl hi
      · fin_cases x <;> simp
      · fin_cases x <;> simp
      · fin_cases x <;> simp
    have hleaf_eq : ∀ i : Fin 4, i ≠ 0 → pr i = pr 1 := fun i hi ↦ by
      rw [hfp i, hfp 1, hnb_leaf i hi, hnb_leaf 1 (by decide)]
    have hpr0 := hfp 0
    rw [hnb0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      SimpleGraph.degree_starGraph_of_ne_center (by decide : (1 : Fin 4) ≠ 0),
      SimpleGraph.degree_starGraph_of_ne_center (by decide : (2 : Fin 4) ≠ 0),
      SimpleGraph.degree_starGraph_of_ne_center (by decide : (3 : Fin 4) ≠ 0),
      hleaf_eq 2 (by decide), hleaf_eq 3 (by decide), Fintype.card_fin] at hpr0
    have hpr1 := hfp 1
    rw [hnb_leaf 1 (by decide), Finset.sum_singleton, SimpleGraph.degree_starGraph_center,
      Fintype.card_fin] at hpr1
    norm_num at hpr0 hpr1; linarith
  exact ⟨pr, hpr, pos_de_of_signalStd_pos K₁₃ ((signalStd_pos_iff pr).mpr ⟨0, 1, hne01⟩)⟩

end PositiveCentralityWitnesses

end Papers.arxiv_2303_18079

end
