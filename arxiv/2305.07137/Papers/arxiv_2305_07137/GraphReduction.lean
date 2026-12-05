module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Linear Eulerian Extensions of Inhomogenous Random Graphs", arXiv:2305.07137,
   https://arxiv.org/abs/2305.07137 (2023-05-11). Original paper copyright (c) 2023
   Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EulerianExtension
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.InhomogeneousConcentration
public import Papers.arxiv_2305_07137.Defs

/-!
# Deterministic Graph Reduction and Iterative 3-Edge Path Extension (`arxiv-2305.07137`)

Formalization of the two-phase odd-degree clique reduction `G ↦ G_mod` and the iterative `3`-edge
complement-path augmentation `H_0 ⊆ H_1 ⊆ ... ⊆ H_{t'}` from Section 2 of Ghurumuruhan Ganesan,
*Linear Eulerian Extensions of Inhomogenous Random Graphs* (`arXiv:2305.07137v1`,
`main.tex`, lines 428–465), proved with standard Lean axioms:

1. **Odd-degree lower bound (`halfOddDegreeCount_le_eulerianExtensionNumber`)**: every
   Eulerian-extendable finite graph `G` satisfies `t(G) ≤ N_ext(G)`.
2. **Greedy non-adjacent odd-degree pairing (`exists_nonAdj_odd_pairing`)**: repeatedly adjoining
   non-edges between odd-degree vertices yields `G₁ ≥ G` and an even-cardinality clique
   `A ⊆ G.oddDegreeFinset` in `G` with `G₁.oddDegreeFinset = A`, preserved degrees on `A`, and
   `2 * |E(G₁) \ E(G)| + |A| = |odd(G)|`.
3. **Greedy common-non-neighbour clique reduction (`exists_commonNonAdj_clique_reduction`)**:
   repeatedly routing pairs in `A` with a common non-neighbour `z ∉ A` through `2`-edge paths
   `{s(x, z), s(y, z)}` yields `G_mod ≥ G` and an even-cardinality clique `U ⊆ G.oddDegreeFinset`
   in `G` without common non-neighbours in `G`, satisfying
   `|E(G_mod) \ E(G)| + 2 * (|U| / 2) ≤ 3 * t(G)` and `|E(G_mod) \ E(G)| ≤ 2 * t(G)`.
4. **Iterative `3`-edge path augmentation (`exists_threeEdgePath_step`,
   `exists_isEulerianExtension_of_good_bounds`)**: whenever `G` is connected with `Δ(G) ≤ d_max ≤
   n - 1`, `|E(G)| ≤ m_max`, and `2 * (n - 1 - d_max)^2 > n + 2 * (m_max + 4 * n)`, each pair
   `{u, v} ⊆ U` admits a `3`-edge path `(u, y, z, v)` in the complement of the current graph,
   producing an Eulerian extension of `G` with at most `3 * G.halfOddDegreeCount` added edges.
5. **Equation `(2.11)` connected forced maximum-degree counterexample
   (`maxDegreeCounterexampleGraph`, `maxDegreeCounterexampleGraph_connected`,
   `maxDegreeCounterexampleGraph_commonNonAdj_iff`, `not_maxDegree_gMod_le_add_one`,
   `forall_stepB_not_maxDegree_le_add_one`)**: an explicit connected `13`-vertex graph on `Fin 13`
   with `Δ(G) = 9`, whose odd-degree set `{0, 1, 2, 3}` is already a clique (so Step A adds `0`
   edges) and admits vertex `12` as the unique common non-neighbour of every distinct pair; hence
   every valid Step B outcome `G_mod` has `U = ∅` and `G_mod.degree 12 = 12 > 10 = Δ(G) + 1`.

## Main declarations

- `Papers.arxiv_2305_07137.halfOddDegreeCount_le_eulerianExtensionNumber`.
- `Papers.arxiv_2305_07137.exists_nonAdj_odd_pairing`.
- `Papers.arxiv_2305_07137.exists_commonNonAdj_clique_reduction`.
- `Papers.arxiv_2305_07137.exists_threeEdgePath_step`.
- `Papers.arxiv_2305_07137.exists_isEulerianExtension_of_good_bounds`.
- `Papers.arxiv_2305_07137.maxDegreeCounterexampleGraph`,
  `Papers.arxiv_2305_07137.maxDegreeCounterexampleGraph_adj`,
  `Papers.arxiv_2305_07137.instDecidableRelMaxDegreeCounterexampleGraphAdj`,
  `Papers.arxiv_2305_07137.maxDegreeCounterexampleGraph_connected`,
  `Papers.arxiv_2305_07137.maxDegreeCounterexampleGraph_commonNonAdj_iff`,
  `Papers.arxiv_2305_07137.not_maxDegree_gMod_le_add_one`,
  `Papers.arxiv_2305_07137.forall_stepB_not_maxDegree_le_add_one`.

## Source correspondence

`main.tex`, `\label{sec_lin_eul}`:
- Line 318 (`N_ext(G) ≥ t(G)` lower bound):
  `Papers.arxiv_2305_07137.halfOddDegreeCount_le_eulerianExtensionNumber`.
- Line 428 (greedy pairing of non-adjacent odd-degree vertices into a clique):
  `Papers.arxiv_2305_07137.exists_nonAdj_odd_pairing`.
- Lines 430–434 (common-non-neighbour `2`-edge path reduction to `G_mod`):
  `Papers.arxiv_2305_07137.exists_commonNonAdj_clique_reduction`.
- `\label{del_g_mod}` (Equation `(2.11)`, line 432):
  `Papers.arxiv_2305_07137.maxDegreeCounterexampleGraph`,
  `Papers.arxiv_2305_07137.maxDegreeCounterexampleGraph_connected`,
  `Papers.arxiv_2305_07137.maxDegreeCounterexampleGraph_commonNonAdj_iff`,
  `Papers.arxiv_2305_07137.not_maxDegree_gMod_le_add_one`,
  `Papers.arxiv_2305_07137.forall_stepB_not_maxDegree_le_add_one`.
- Lines 437–456 and Equations `(2.13)`–`(2.17)`: `exists_threeEdgePath_step`,
  `Papers.arxiv_2305_07137.exists_isEulerianExtension_of_good_bounds`.

## Formalization Notes

- Statement discrepancy in Equation `(2.11)` (`\label{del_g_mod}`, line 432): the paper states
  `Δ(G_mod) ≤ Δ(G) + 1`, whereas routing `k ≥ 2` clique pairs through a single common
  non-neighbour `z ∉ A` increases `deg(z)` by `2k ≥ 4`. On the connected `13`-vertex graph
  `maxDegreeCounterexampleGraph` (`Fin 13`), `Δ(G) = 9`, `G.oddDegreeFinset = {0, 1, 2, 3}` is
  already a clique (fixing Step A uniquely with `0` added edges), and `12` is the unique common
  non-neighbour of every distinct pair in `G.oddDegreeFinset`; consequently every valid Step B
  outcome `G_mod` has `U = ∅` and `G_mod.degree 12 = 12 > 10 = Δ(G) + 1`
  (`Papers.arxiv_2305_07137.not_maxDegree_gMod_le_add_one`,
  `Papers.arxiv_2305_07137.forall_stepB_not_maxDegree_le_add_one`). The main proof never uses
  `Δ(G_mod) ≤ Δ(G) + 1`, requiring only that vertices in `U` retain their exact degree in `G` and
  `|E(G_mod) \ E(G)| ≤ 2 * t(G) ≤ n`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_07137

open SimpleGraph Finset

/-! ### 1. Edge-addition helper lemmas -/

section EdgeAdditionHelpers

private lemma adjoinEdges_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag ∧ e ∉ G.edgeSet) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      G ≤ H ∧
      H.edgeSet \ G.edgeSet = (F : Set (Sym2 V)) ∧
      (H.edgeSet \ G.edgeSet).ncard = F.card ∧
      ∀ w : V, @SimpleGraph.degree V H w (Fintype.ofFinite _) =
        G.degree w + (F.filter (w ∈ ·)).card := by
  classical
  let H : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  have hfrom : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
    exact fun he ↦ (hF e he).1
  have hH_edge : H.edgeSet = G.edgeSet ∪ (F : Set (Sym2 V)) := by
    change (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = _
    rw [edgeSet_sup, hfrom]
  have hdisj : Disjoint G.edgeSet (F : Set (Sym2 V)) :=
    Set.disjoint_right.mpr fun e he ↦ (hF e (Finset.mem_coe.mp he)).2
  have hsdiff : H.edgeSet \ G.edgeSet = (F : Set (Sym2 V)) := by
    rw [hH_edge, Set.union_sdiff_left, sdiff_eq_left.mpr hdisj.symm]
  refine ⟨H, Classical.decRel H.Adj, le_sup_left, hsdiff, ?_, ?_⟩
  · rw [hsdiff, Set.ncard_coe_finset]
  · intro w
    have hinc : H.incidenceFinset w = G.incidenceFinset w ∪ F.filter (w ∈ ·) := by
      ext e
      simp only [incidenceFinset_eq_filter, Finset.mem_filter, Finset.mem_union, mem_edgeFinset,
        hH_edge, Set.mem_union, Finset.mem_coe]
      tauto
    have hinc_disj : Disjoint (G.incidenceFinset w) (F.filter (w ∈ ·)) :=
      Finset.disjoint_left.mpr fun e heG heF ↦ by
        rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset] at heG
        exact (hF e (Finset.mem_filter.mp heF).1).2 heG.1
    have hdeg_eq : @SimpleGraph.degree V H w (Fintype.ofFinite _) =
        (H.incidenceFinset w).card := by
      rw [← card_incidenceFinset_eq_degree]
      congr
      exact Subsingleton.elim _ _
    rw [hdeg_eq, hinc, Finset.card_union_of_disjoint hinc_disj, card_incidenceFinset_eq_degree]

private lemma ncard_sdiff_trans {α : Type*} [Finite α] {A B C : Set α}
    (hAB : A ⊆ B) (hBC : B ⊆ C) :
    (C \ A).ncard = (C \ B).ncard + (B \ A).ncard := by
  have hunion : C \ A = (C \ B) ∪ (B \ A) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    exact ⟨fun ⟨hxC, hxA⟩ ↦ by_cases (fun hxB ↦ Or.inr ⟨hxB, hxA⟩) (fun hxB ↦ Or.inl ⟨hxC, hxB⟩),
      fun h ↦ h.elim (fun ⟨hxC, hxB⟩ ↦ ⟨hxC, fun hxA ↦ hxB (hAB hxA)⟩)
        (fun ⟨hxB, hxA⟩ ↦ ⟨hBC hxB, hxA⟩)⟩
  have hdisj : Disjoint (C \ B) (B \ A) :=
    Set.disjoint_left.mpr fun _ ⟨_, hxB⟩ ⟨hxB', _⟩ ↦ hxB hxB'
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

private lemma adj_iff_of_le_of_degree_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) {u : V} (hdeg : H.degree u = G.degree u) (z : V) :
    H.Adj u z ↔ G.Adj u z := by
  have hsub : G.neighborFinset u ⊆ H.neighborFinset u := fun w hw ↦ by
    rw [mem_neighborFinset] at hw ⊢
    exact hGH hw
  have hcard : (H.neighborFinset u).card ≤ (G.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg]
  have heq : G.neighborFinset u = H.neighborFinset u := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : z ∈ G.neighborFinset u ↔ z ∈ H.neighborFinset u := by rw [heq]
  exact ⟨fun h ↦ (mem_neighborFinset _ _ _).mp (hmem.mpr ((mem_neighborFinset _ _ _).mpr h)),
    fun h ↦ (mem_neighborFinset _ _ _).mp (hmem.mp ((mem_neighborFinset _ _ _).mpr h))⟩

end EdgeAdditionHelpers

/-- Lower bound `t(G) ≤ N_ext(G)` (`main.tex`, line 318):
every Eulerian-extendable finite graph `G` requires at least `G.halfOddDegreeCount` added edges. -/
theorem halfOddDegreeCount_le_eulerianExtensionNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.EulerianExtendable) :
    G.halfOddDegreeCount ≤ G.eulerianExtensionNumber :=
  hG.halfOddDegreeCount_le_eulerianExtensionNumber

/-! ### 2. Step A: Greedy non-adjacent odd-degree pairing -/

section GreedyOddPairing

/-- **Step A (greedy non-adjacent odd-degree pairing)**: repeatedly adjoining non-edges between
odd-degree vertices of `G` produces a spanning supergraph `G₁ ≥ G` and an even-cardinality clique
`A ⊆ G.oddDegreeFinset` in `G` such that `G₁.oddDegreeFinset = A`, every `u ∈ A` retains
`G₁.degree u = G.degree u`, and `2 * (G₁.edgeSet \ G.edgeSet).ncard + A.card =
G.oddDegreeFinset.card`. -/
theorem exists_nonAdj_odd_pairing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (G₁ : SimpleGraph V) (_ : DecidableRel G₁.Adj) (A : Finset V),
      G ≤ G₁ ∧
      A ⊆ G.oddDegreeFinset ∧
      Even A.card ∧
      G₁.oddDegreeFinset = A ∧
      (∀ u ∈ A, G₁.degree u = G.degree u) ∧
      2 * (G₁.edgeSet \ G.edgeSet).ncard + A.card = G.oddDegreeFinset.card ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) := by
  classical
  suffices hmain : ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.oddDegreeFinset.card = k →
      ∃ (G₁ : SimpleGraph V) (_ : DecidableRel G₁.Adj) (A : Finset V),
        G ≤ G₁ ∧
        A ⊆ G.oddDegreeFinset ∧
        Even A.card ∧
        G₁.oddDegreeFinset = A ∧
        (∀ u ∈ A, G₁.degree u = G.degree u) ∧
        2 * (G₁.edgeSet \ G.edgeSet).ncard + A.card = G.oddDegreeFinset.card ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) from
    hmain G.oddDegreeFinset.card G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G instG hk
    by_cases hclique : ∀ x ∈ G.oddDegreeFinset, ∀ y ∈ G.oddDegreeFinset, x ≠ y → G.Adj x y
    · refine ⟨G, instG, G.oddDegreeFinset, le_rfl, Finset.Subset.rfl,
        G.even_card_oddDegreeFinset, rfl, fun _ _ ↦ rfl, ?_, hclique⟩
      simp
    · push Not at hclique
      obtain ⟨x, hx, y, hy, hxy, hnadj⟩ := hclique
      let F : Finset (Sym2 V) := {s(x, y)}
      have hF : ∀ e ∈ F, ¬ e.IsDiag ∧ e ∉ G.edgeSet := by
        intro e he
        rw [Finset.mem_singleton.mp he]
        exact ⟨Sym2.mk_isDiag_iff.not.mpr hxy, fun hm ↦ hnadj (G.mem_edgeSet.mp hm)⟩
      obtain ⟨G', instG', hG_le', hsdiff', hncard', hdeg'⟩ := adjoinEdges_spec G hF
      have hdeg_step : ∀ w : V,
          G'.degree w = G.degree w + if w = x ∨ w = y then 1 else 0 := by
        intro w
        have hsub : G'.degree w = @SimpleGraph.degree V G' w (Fintype.ofFinite _) := by
          congr; exact Subsingleton.elim _ _
        rw [hsub, hdeg' w]
        congr 1
        by_cases hw : w = x ∨ w = y
        · have hfilt : F.filter (w ∈ ·) = F := by
            ext e
            simp only [F, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl
            rcases hw with rfl | rfl
            · exact Sym2.mem_mk_left _ _
            · exact Sym2.mem_mk_right _ _
          rw [hfilt, ite_eq_left_iff.mpr fun h ↦ False.elim (h hw)]
          simp [F]
        · have hfilt : F.filter (w ∈ ·) = ∅ := by
            ext e
            simp only [F, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
              not_and]
            rintro rfl hmem
            rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> exact hw (by tauto)
          rw [hfilt, ite_eq_right_iff.mpr fun h ↦ False.elim (hw h), Finset.card_empty]
      have hodd' : G'.oddDegreeFinset = G.oddDegreeFinset \ {x, y} := by
        ext w
        simp only [mem_oddDegreeFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        rw [hdeg_step w]
        by_cases hw : w = x ∨ w = y
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hw)]
          have hwG : Odd (G.degree w) := by
            rcases hw with rfl | rfl
            · exact (G.mem_oddDegreeFinset w).mp hx
            · exact (G.mem_oddDegreeFinset w).mp hy
          simp only [Odd, hw, not_true_eq_false, and_false, iff_false] at hwG ⊢
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw h), Nat.add_zero]
          simp [hw]
      have hsub_pair : ({x, y} : Finset V) ⊆ G.oddDegreeFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hx
        · rw [Finset.mem_singleton.mp hw']; exact hy
      have hcard' : G'.oddDegreeFinset.card + 2 = G.oddDegreeFinset.card := by
        rw [hodd', Finset.card_sdiff_of_subset hsub_pair, Finset.card_pair hxy]
        have h2 : 2 ≤ G.oddDegreeFinset.card := by
          have := Finset.card_le_card hsub_pair
          rw [Finset.card_pair hxy] at this
          exact this
        omega
      obtain ⟨G₁, instG₁, A, hG'_le₁, hA_sub', hA_even, hG₁_odd, hG₁_deg, hG₁_edges, hA_clique'⟩ :=
        @ih G'.oddDegreeFinset.card (by omega) G' instG' rfl
      have hA_sub : A ⊆ G.oddDegreeFinset := by
        intro w hw
        have hw' := hA_sub' hw
        rw [hodd', Finset.mem_sdiff] at hw'
        exact hw'.1
      refine ⟨G₁, instG₁, A, hG_le'.trans hG'_le₁, hA_sub, hA_even, hG₁_odd, ?_, ?_, ?_⟩
      · intro u hu
        have hu' := hA_sub' hu
        rw [hodd', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hu'
        have hdeg_eq : G₁.degree u = G'.degree u := by
          convert hG₁_deg u hu
        rw [hdeg_eq, hdeg_step u, ite_eq_right_iff.mpr (fun h ↦ (hu'.2 h).elim), Nat.add_zero]
      · have hsdiff_all := ncard_sdiff_trans (edgeSet_mono hG_le') (edgeSet_mono hG'_le₁)
        have hF_card : F.card = 1 := Finset.card_singleton _
        omega
      · intro a ha b hb hab
        have hadj' : G'.Adj a b := hA_clique' a ha b hb hab
        have hmemG' : s(a, b) ∈ G'.edgeSet := G'.mem_edgeSet.mpr hadj'
        have ha' := hA_sub' ha
        rw [hodd', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha'
        by_cases hmemG : s(a, b) ∈ G.edgeSet
        · exact G.mem_edgeSet.mp hmemG
        · exfalso
          have hmemF : s(a, b) ∈ (F : Set (Sym2 V)) := by
            rw [← hsdiff']
            exact ⟨hmemG', hmemG⟩
          rw [Finset.mem_coe, Finset.mem_singleton] at hmemF
          rcases Sym2.eq_iff.mp hmemF with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ha'.2 (Or.inl rfl)
          · exact ha'.2 (Or.inr rfl)

end GreedyOddPairing

/-! ### 3. Step B: Greedy common-non-neighbour clique reduction (`G_mod`) -/

section CommonNonNeighbourReduction

private def StepBInvariant {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (B : Finset V) : Prop :=
  G ≤ H ∧
  B ⊆ G.oddDegreeFinset ∧
  Even B.card ∧
  H.oddDegreeFinset = B ∧
  (∀ u ∈ B, H.degree u = G.degree u) ∧
  2 * (H.edgeSet \ G.edgeSet).ncard + 3 * B.card ≤ 3 * G.oddDegreeFinset.card ∧
  (H.edgeSet \ G.edgeSet).ncard + B.card ≤ G.oddDegreeFinset.card ∧
  (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)

/-- **Step B (greedy common-non-neighbour clique reduction, constructing `G_mod`)**: starting from
`G`, there exist a spanning supergraph `G_mod ≥ G` and an even-cardinality clique
`U ⊆ G.oddDegreeFinset` in `G` such that `G_mod.oddDegreeFinset = U`, every `u ∈ U` retains
`G_mod.degree u = G.degree u`, any two distinct vertices in `U` have no common non-neighbour in `G`,
and `(G_mod.edgeSet \ G.edgeSet).ncard + 2 * (U.card / 2) ≤ 3 * G.halfOddDegreeCount` (with
`(G_mod.edgeSet \ G.edgeSet).ncard ≤ 2 * G.halfOddDegreeCount`). -/
theorem exists_commonNonAdj_clique_reduction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (G_mod : SimpleGraph V) (_ : DecidableRel G_mod.Adj) (U : Finset V),
      G ≤ G_mod ∧
      U ⊆ G.oddDegreeFinset ∧
      Even U.card ∧
      G_mod.oddDegreeFinset = U ∧
      (∀ u ∈ U, G_mod.degree u = G.degree u) ∧
      (G_mod.edgeSet \ G.edgeSet).ncard + 3 * (U.card / 2) ≤ 3 * G.halfOddDegreeCount ∧
      (G_mod.edgeSet \ G.edgeSet).ncard + 2 * (U.card / 2) ≤ 3 * G.halfOddDegreeCount ∧
      (G_mod.edgeSet \ G.edgeSet).ncard ≤ 2 * G.halfOddDegreeCount ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z : V, z ≠ x → z ≠ y → G.Adj x z ∨ G.Adj y z) := by
  classical
  obtain ⟨G₁, instG₁, A, hG_le₁, hA_sub, hA_even, hG₁_odd, hG₁_deg, hG₁_edges, hA_clique⟩ :=
    exists_nonAdj_odd_pairing G
  have hinv₁ : @StepBInvariant V _ G G₁ _ instG₁ A := by
    have hA_le : A.card ≤ G.oddDegreeFinset.card := Finset.card_le_card hA_sub
    refine ⟨hG_le₁, hA_sub, hA_even, hG₁_odd, hG₁_deg, ?_, ?_, hA_clique⟩ <;> omega
  suffices hrec : ∀ (k : ℕ) (H : SimpleGraph V) (instH : DecidableRel H.Adj) (B : Finset V),
      B.card = k → @StepBInvariant V _ G H _ instH B →
      ∃ (G_mod : SimpleGraph V) (instMod : DecidableRel G_mod.Adj) (U : Finset V),
        @StepBInvariant V _ G G_mod _ instMod U ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z : V, z ≠ x → z ≠ y → G.Adj x z ∨ G.Adj y z) by
    obtain ⟨G_mod, instMod, U, hinvU, hU_cn⟩ := hrec A.card G₁ instG₁ A rfl hinv₁
    obtain ⟨hG_le, hU_sub, hU_even, hMod_odd, hMod_deg, hbound3, hbound2, hU_clique⟩ := hinvU
    have h2G : 2 * G.halfOddDegreeCount = G.oddDegreeFinset.card := G.two_mul_halfOddDegreeCount
    have h2U : 2 * (U.card / 2) = U.card := Nat.mul_div_cancel' (even_iff_two_dvd.mp hU_even)
    refine ⟨G_mod, instMod, U, hG_le, hU_sub, hU_even, hMod_odd, hMod_deg, ?_, ?_, ?_,
      hU_clique, hU_cn⟩ <;> omega
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H instH B hk hinv
    obtain ⟨hGH, hB_sub, hB_even, hH_odd, hH_deg, hbound3, hbound2, hB_clique⟩ := hinv
    by_cases hcn : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ z : V, z ≠ x → z ≠ y → G.Adj x z ∨ G.Adj y z
    · exact ⟨H, instH, B, ⟨hGH, hB_sub, hB_even, hH_odd, hH_deg, hbound3, hbound2, hB_clique⟩, hcn⟩
    · push Not at hcn
      obtain ⟨x, hx, y, hy, hxy, z, hzx, hzy, hnxz, hnyz⟩ := hcn
      have hzB : z ∉ B := fun hz ↦ hnxz (hB_clique x hx z hz hzx.symm)
      have hH_nxz : ¬ H.Adj x z := by
        rw [adj_iff_of_le_of_degree_eq hGH (hH_deg x hx)]
        exact hnxz
      have hH_nyz : ¬ H.Adj y z := by
        rw [adj_iff_of_le_of_degree_eq hGH (hH_deg y hy)]
        exact hnyz
      let F : Finset (Sym2 V) := {s(x, z), s(y, z)}
      have hne_pair : s(x, z) ≠ s(y, z) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy h1
        · exact hzx h1.symm
      have hF : ∀ e ∈ F, ¬ e.IsDiag ∧ e ∉ H.edgeSet := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨Sym2.mk_isDiag_iff.not.mpr hzx.symm, fun hm ↦ hH_nxz (H.mem_edgeSet.mp hm)⟩
        · rw [Finset.mem_singleton.mp he']
          exact ⟨Sym2.mk_isDiag_iff.not.mpr hzy.symm, fun hm ↦ hH_nyz (H.mem_edgeSet.mp hm)⟩
      obtain ⟨H', instH', hHH', _, hncard', hdeg'⟩ := adjoinEdges_spec H hF
      have hdeg_step : ∀ w : V,
          H'.degree w =
            H.degree w + (if w = z then 2 else 0) + (if w = x ∨ w = y then 1 else 0) := by
        intro w
        have hsub : H'.degree w = @SimpleGraph.degree V H' w (Fintype.ofFinite _) := by
          congr; exact Subsingleton.elim _ _
        rw [hsub, hdeg' w, Nat.add_assoc]
        congr 1
        by_cases hwz : w = z
        · subst hwz
          have hfilt : F.filter (w ∈ ·) = F := by
            ext e
            simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              and_iff_left_iff_imp]
            rintro (rfl | rfl)
            · exact Sym2.mem_mk_right _ _
            · exact Sym2.mem_mk_right _ _
          have hnotxy : ¬ (w = x ∨ w = y) := by tauto
          rw [hfilt, Finset.card_pair hne_pair, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hnotxy h).elim)]
        · by_cases hwxy : w = x ∨ w = y
          · have hfilt : F.filter (w ∈ ·) = if w = x then {s(x, z)} else {s(y, z)} := by
              ext e
              by_cases hwx : w = x
              · rw [ite_eq_left_iff.mpr (fun h ↦ (h hwx).elim)]
                subst hwx
                simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hm⟩
                  · rfl
                  · exfalso
                    rcases Sym2.mem_iff.mp hm with h1 | h2
                    · exact hxy h1
                    · exact hzx h2.symm
                · rintro rfl
                  exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
              · have hwy : w = y := hwxy.resolve_left hwx
                rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hwx h)]
                subst hwy
                simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hm⟩
                  · exfalso
                    rcases Sym2.mem_iff.mp hm with h1 | h2
                    · exact hxy h1.symm
                    · exact hzy h2.symm
                  · rfl
                · rintro rfl
                  exact ⟨Or.inr rfl, Sym2.mem_mk_left _ _⟩
            rw [hfilt, ite_eq_right_iff.mpr fun h ↦ False.elim (hwz h),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h hwxy)]
            split_ifs <;> simp
          · have hfilt : F.filter (w ∈ ·) = ∅ := by
              ext e
              simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | rfl) hm
              · rcases Sym2.mem_iff.mp hm with rfl | rfl
                · exact hwxy (Or.inl rfl)
                · exact hwz rfl
              · rcases Sym2.mem_iff.mp hm with rfl | rfl
                · exact hwxy (Or.inr rfl)
                · exact hwz rfl
            rw [hfilt, ite_eq_right_iff.mpr fun h ↦ False.elim (hwz h),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hwxy h), Finset.card_empty]
      let B' : Finset V := B \ {x, y}
      have hodd' : H'.oddDegreeFinset = B' := by
        ext w
        simp only [B', mem_oddDegreeFinset, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hdeg_step w]
        by_cases hwz : w = z
        · subst hwz
          have hevH : Even (H.degree w) := by
            have hnot : w ∉ H.oddDegreeFinset := hH_odd ▸ hzB
            rw [mem_oddDegreeFinset] at hnot
            exact Nat.not_odd_iff_even.mp hnot
          have hnotxy : ¬ (w = x ∨ w = y) := by tauto
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hnotxy h)]
          have hwB : w ∉ B := hzB
          simp only [Even, Odd, hnotxy, not_false_eq_true, and_true, hwB, iff_false] at hevH ⊢
          omega
        · by_cases hwxy : w = x ∨ w = y
          · have hoddH : Odd (H.degree w) := by
              have hmem : w ∈ H.oddDegreeFinset := hH_odd ▸ (hwxy.elim (· ▸ hx) (· ▸ hy))
              exact (H.mem_oddDegreeFinset w).mp hmem
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hwz h),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h hwxy)]
            simp only [Odd, hwxy, not_true_eq_false, and_false, iff_false] at hoddH ⊢
            omega
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hwz h),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hwxy h), Nat.add_zero]
            simp only [hwxy, not_false_eq_true, and_true]
            have hmem_iff : w ∈ H.oddDegreeFinset ↔ w ∈ B := by rw [hH_odd]
            simpa only [mem_oddDegreeFinset] using hmem_iff
      have hpair_sub : ({x, y} : Finset V) ⊆ B := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hx
        · rw [Finset.mem_singleton.mp hw']; exact hy
      have hB'_card : B'.card + 2 = B.card := by
        dsimp only [B']
        rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hxy]
        have h2 : 2 ≤ B.card := by
          have := Finset.card_le_card hpair_sub
          rw [Finset.card_pair hxy] at this
          exact this
        omega
      have hB'_even : Even B'.card := by
        obtain ⟨m, hm⟩ := hB_even
        refine ⟨m - 1, ?_⟩
        omega
      have hB'_deg : ∀ u ∈ B', H'.degree u = G.degree u := by
        intro u hu
        have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
        have huxy : ¬ (u = x ∨ u = y) := by
          simpa only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] using
            (Finset.mem_sdiff.mp hu).2
        have huz : u ≠ z := fun h ↦ hzB (h ▸ huB)
        rw [hdeg_step u, ite_eq_right_iff.mpr (fun h ↦ (huz h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (huxy h).elim), Nat.add_zero, hH_deg u huB]
      have hsdiff_all := ncard_sdiff_trans (edgeSet_mono hGH) (edgeSet_mono hHH')
      have hF_card : F.card = 2 := Finset.card_pair hne_pair
      have hinv' : @StepBInvariant V _ G H' _ instH' B' := by
        refine ⟨hGH.trans hHH', Finset.sdiff_subset.trans hB_sub, hB'_even, hodd', hB'_deg,
          ?_, ?_, fun a ha b hb hab ↦ hB_clique a (Finset.mem_sdiff.mp ha).1
            b (Finset.mem_sdiff.mp hb).1 hab⟩ <;> omega
      exact @ih B'.card (by omega) H' instH' B' rfl hinv'

end CommonNonNeighbourReduction

/-! ### 4. Step C: Single-step `3`-edge path augmentation and iterative Eulerian extension -/

section ThreeEdgePathExtension

private lemma card_filter_sym2_mem_edgeSet {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ s(p.1, p.2) ∈ H.edgeSet)).card =
      2 * H.edgeSet.ncard := by
  classical
  have hfib : ∀ e ∈ H.edgeFinset,
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ s(p.1, p.2) = e)).card = 2 := by
    intro e he
    have heH : e ∈ H.edgeSet := mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := H.ne_of_adj (H.mem_edgeSet.mp heH)
      have hset : (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
      rw [hset, Finset.card_pair (fun h ↦ hab (Prod.mk.inj h).1)]
  have hpart :
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ s(p.1, p.2) ∈ H.edgeSet)).card =
        ∑ e ∈ H.edgeFinset,
          ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ s(p.1, p.2) = e)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : s(p.1, p.2) ∈ H.edgeSet
    · have hp' : s(p.1, p.2) ∈ H.edgeFinset := mem_edgeFinset.mpr hp
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hp), Finset.sum_eq_single s(p.1, p.2)]
      · simp
      · intro e _ he; exact ite_eq_right_iff.mpr fun hpe ↦ False.elim (he hpe.symm)
      · intro hnot; exact (hnot hp').elim
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp h)]
      have hzero : ∀ e ∈ H.edgeFinset, (if s(p.1, p.2) = e then (1 : ℕ) else 0) = 0 :=
        fun e he ↦ ite_eq_right_iff.mpr fun hpe ↦ False.elim (hp (hpe ▸ mem_edgeFinset.mp he))
      exact (Finset.sum_eq_zero hzero).symm
  rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm,
    ← Set.ncard_coe_finset, coe_edgeFinset]

private lemma card_filter_prod_eq {V : Type*} [Fintype V] [DecidableEq V] :
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ p.1 = p.2)).card = Fintype.card V := by
  have hset : (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ p.1 = p.2) =
      Finset.univ.image (fun v : V ↦ (v, v)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨x, rfl, h⟩, fun ⟨v, hvx, hvy⟩ ↦ hvx ▸ hvy ▸ rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]

/-- **Single-step `3`-edge path augmentation (Equations `(2.13)`–`(2.17)`)**: if `G ≤ H`, `U` is a
clique in `G` without common non-neighbours in `G`, `u, v ∈ U` are distinct odd-degree vertices of
`H` with `H`-degree at most `d_max ≤ |V| - 1`, `H.edgeSet.ncard ≤ m_max`, and
`2 * (|V| - 1 - d_max)^2 > |V| + 2 * m_max`, then adjoining a `3`-edge path
`{s(u, y), s(y, z), s(z, v)}` in the complement of `H` yields `H' ≥ H` with `3` new edges,
`H'.oddDegreeFinset = H.oddDegreeFinset \ {u, v}`, and preserved degrees at all `w ∈ U \ {u, v}`. -/
theorem exists_threeEdgePath_step {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel H.Adj]
    (hGH : G ≤ H) {U : Finset V}
    (hU_clique : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y)
    (hU_cn : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z : V, z ≠ x → z ≠ y → G.Adj x z ∨ G.Adj y z)
    {u v : V} (huU : u ∈ U) (hvU : v ∈ U)
    (huH : u ∈ H.oddDegreeFinset) (hvH : v ∈ H.oddDegreeFinset) (huv : u ≠ v)
    {d_max m_max : ℝ} (hd_le : d_max ≤ (Fintype.card V : ℝ) - 1)
    (hdu : (H.degree u : ℝ) ≤ d_max) (hdv : (H.degree v : ℝ) ≤ d_max)
    (hm : (H.edgeSet.ncard : ℝ) ≤ m_max)
    (hgood : 2 * ((Fintype.card V : ℝ) - 1 - d_max) ^ 2 > (Fintype.card V : ℝ) + 2 * m_max) :
    ∃ (H' : SimpleGraph V) (_ : DecidableRel H'.Adj),
      H ≤ H' ∧
      (H'.edgeSet \ H.edgeSet).ncard = 3 ∧
      H'.oddDegreeFinset = H.oddDegreeFinset \ {u, v} ∧
      ∀ w ∈ U \ {u, v}, H'.degree w = H.degree w := by
  classical
  let A₁ : Finset V := (Finset.univ.erase u).filter (fun y ↦ ¬ H.Adj u y)
  let A₂ : Finset V := (Finset.univ.erase v).filter (fun z ↦ ¬ H.Adj v z)
  have hA₁_u : u ∉ A₁ := by simp [A₁]
  have hA₂_v : v ∉ A₂ := by simp [A₂]
  have hA₁_v : v ∉ A₁ := fun hv ↦ by
    have hnH := (Finset.mem_filter.mp hv).2
    exact hnH (hGH (hU_clique u huU v hvU huv))
  have hA₂_u : u ∉ A₂ := fun hu ↦ by
    have hnH := (Finset.mem_filter.mp hu).2
    exact hnH (hGH (hU_clique v hvU u huU huv.symm))
  have hdisjA : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨hz1e, hnz1⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨hz2e, hnz2⟩ := Finset.mem_filter.mp hz₂
    have hzu : z ≠ u := (Finset.mem_erase.mp hz1e).1
    have hzv : z ≠ v := (Finset.mem_erase.mp hz2e).1
    rcases hU_cn u huU v hvU huv z hzu hzv with hG1 | hG2
    · exact hnz1 (hGH hG1)
    · exact hnz2 (hGH hG2)
  have hcard_one_le : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hA₁_card : (Fintype.card V : ℝ) - 1 - d_max ≤ (A₁.card : ℝ) := by
    have hpart : ((Finset.univ.erase u).filter (fun y ↦ H.Adj u y)).card + A₁.card =
        (Finset.univ.erase u).card :=
      Finset.card_filter_add_card_filter_not (fun y ↦ H.Adj u y)
    have hdeg_eq : ((Finset.univ.erase u).filter (fun y ↦ H.Adj u y)).card = H.degree u := by
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(H.ne_of_adj h).symm, h⟩⟩
    rw [hdeg_eq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hpart
    have hcast : (H.degree u : ℝ) + (A₁.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hcast0 : ((H.degree u + A₁.card : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
        exact_mod_cast hpart
      simpa [Nat.cast_add, Nat.cast_sub hcard_one_le] using hcast0
    linarith
  have hA₂_card : (Fintype.card V : ℝ) - 1 - d_max ≤ (A₂.card : ℝ) := by
    have hpart : ((Finset.univ.erase v).filter (fun z ↦ H.Adj v z)).card + A₂.card =
        (Finset.univ.erase v).card :=
      Finset.card_filter_add_card_filter_not (fun z ↦ H.Adj v z)
    have hdeg_eq : ((Finset.univ.erase v).filter (fun z ↦ H.Adj v z)).card = H.degree v := by
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(H.ne_of_adj h).symm, h⟩⟩
    rw [hdeg_eq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hpart
    have hcast : (H.degree v : ℝ) + (A₂.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hcast0 : ((H.degree v + A₂.card : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
        exact_mod_cast hpart
      simpa [Nat.cast_add, Nat.cast_sub hcard_one_le] using hcast0
    linarith
  let S : Finset (V × V) := (A₁ ×ˢ A₂) ∪ (A₂ ×ˢ A₁)
  have hS_disj : Disjoint (A₁ ×ˢ A₂) (A₂ ×ˢ A₁) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      Finset.disjoint_left.mp hdisjA (Finset.mem_product.mp h2).2 (Finset.mem_product.mp h1).2
  have hS_card : S.card = 2 * (A₁.card * A₂.card) := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_product, Finset.card_product]
    ring
  have hbase_nn : 0 ≤ (Fintype.card V : ℝ) - 1 - d_max := by linarith
  have hsq_le : ((Fintype.card V : ℝ) - 1 - d_max) ^ 2 ≤ (A₁.card : ℝ) * (A₂.card : ℝ) := by
    rw [sq]
    exact mul_le_mul hA₁_card hA₂_card hbase_nn (Nat.cast_nonneg _)
  have hS_real : (Fintype.card V : ℝ) + 2 * (H.edgeSet.ncard : ℝ) < (S.card : ℝ) := by
    have hSc : (S.card : ℝ) = 2 * ((A₁.card : ℝ) * (A₂.card : ℝ)) := by
      have : ((S.card : ℕ) : ℝ) = ((2 * (A₁.card * A₂.card) : ℕ) : ℝ) := by exact_mod_cast hS_card
      simpa [Nat.cast_mul, mul_assoc] using this
    linarith
  have hS_gt : Fintype.card V + 2 * H.edgeSet.ncard < S.card := by exact_mod_cast hS_real
  let B : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ p.1 = p.2 ∨ s(p.1, p.2) ∈ H.edgeSet)
  have hB_le : B.card ≤ Fintype.card V + 2 * H.edgeSet.ncard := by
    have hsub : B ⊆ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ p.1 = p.2) ∪
        (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ s(p.1, p.2) ∈ H.edgeSet) := by
      intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_union] at hp ⊢
      rcases hp.2 with h1 | h2
      · exact Or.inl ⟨hp.1, h1⟩
      · exact Or.inr ⟨hp.1, h2⟩
    calc B.card
        ≤ ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ p.1 = p.2) ∪
            (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ s(p.1, p.2) ∈ H.edgeSet)).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ p.1 = p.2)).card +
            ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ s(p.1, p.2) ∈ H.edgeSet)).card :=
          Finset.card_union_le _ _
      _ = Fintype.card V + 2 * H.edgeSet.ncard := by
          rw [card_filter_prod_eq, card_filter_sym2_mem_edgeSet]
  obtain ⟨p, hpS, hpB⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : B.card < S.card)
  have hp_clean : p.1 ≠ p.2 ∧ s(p.1, p.2) ∉ H.edgeSet := by
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, not_or] at hpB
    exact hpB
  have hex_orient : ∃ y z : V, y ∈ A₁ ∧ z ∈ A₂ ∧ y ≠ z ∧ ¬ H.Adj y z := by
    rcases Finset.mem_union.mp hpS with hp12 | hp21
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
      exact ⟨p.1, p.2, hp1, hp2, hp_clean.1, fun hadj ↦ hp_clean.2 (H.mem_edgeSet.mpr hadj)⟩
    · obtain ⟨hp2, hp1⟩ := Finset.mem_product.mp hp21
      exact ⟨p.2, p.1, hp1, hp2, hp_clean.1.symm,
        fun hadj ↦ hp_clean.2 (H.mem_edgeSet.mpr hadj.symm)⟩
  obtain ⟨y, z, hyA₁, hzA₂, hyz, hnHyz⟩ := hex_orient
  have hyu : y ≠ u := fun h ↦ hA₁_u (h ▸ hyA₁)
  have hyv : y ≠ v := fun h ↦ hA₁_v (h ▸ hyA₁)
  have hzu : z ≠ u := fun h ↦ hA₂_u (h ▸ hzA₂)
  have hzv : z ≠ v := fun h ↦ hA₂_v (h ▸ hzA₂)
  have hnHuy : ¬ H.Adj u y := (Finset.mem_filter.mp hyA₁).2
  have hnHvz : ¬ H.Adj v z := (Finset.mem_filter.mp hzA₂).2
  let F : Finset (Sym2 V) := {s(u, y), s(y, z), s(z, v)}
  have he12 : s(u, y) ≠ s(y, z) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyu h1.symm
    · exact hzu h1.symm
  have he13 : s(u, y) ≠ s(z, v) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hzu h1.symm
    · exact huv h1
  have he23 : s(y, z) ≠ s(z, v) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyz h1
    · exact hyv h1
  have hF_card : F.card = 3 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem, Finset.card_pair he23]
    simp [he12, he13]
  have hF : ∀ e ∈ F, ¬ e.IsDiag ∧ e ∉ H.edgeSet := by
    intro e he
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr hyu.symm, fun hm ↦ hnHuy (H.mem_edgeSet.mp hm)⟩
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr hyz, fun hm ↦ hnHyz (H.mem_edgeSet.mp hm)⟩
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr hzv, fun hm ↦ hnHvz ((H.mem_edgeSet.mp hm).symm)⟩
  obtain ⟨H', instH', hHH', _, hncard', hdeg'⟩ := adjoinEdges_spec H hF
  have hdeg_step : ∀ w : V,
      H'.degree w =
        H.degree w + (if w = u ∨ w = v then 1 else 0) + (if w = y ∨ w = z then 2 else 0) := by
    intro w
    have hsub : H'.degree w = @SimpleGraph.degree V H' w (Fintype.ofFinite _) := by
      congr; exact Subsingleton.elim _ _
    rw [hsub, hdeg' w, Nat.add_assoc]
    congr 1
    by_cases hwuv : w = u ∨ w = v
    · have hnotyz : ¬ (w = y ∨ w = z) := by
        rcases hwuv with rfl | rfl <;> simp [hyu.symm, hyv.symm, hzu.symm, hzv.symm]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hwuv).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hnotyz h).elim), Nat.add_zero]
      rcases hwuv with rfl | rfl
      · have hfilt : F.filter (w ∈ ·) = {s(w, y)} := by
          ext e
          simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hm⟩
            · rfl
            · exfalso; rcases Sym2.mem_iff.mp hm with h1 | h2
              · exact hyu h1.symm
              · exact hzu h2.symm
            · exfalso; rcases Sym2.mem_iff.mp hm with h1 | h2
              · exact hzu h1.symm
              · exact huv h2
          · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : F.filter (w ∈ ·) = {s(z, w)} := by
          ext e
          simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hm⟩
            · exfalso; rcases Sym2.mem_iff.mp hm with h1 | h2
              · exact huv h1.symm
              · exact hyv h2.symm
            · exfalso; rcases Sym2.mem_iff.mp hm with h1 | h2
              · exact hyv h1.symm
              · exact hzv h2.symm
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_right _ _⟩
        rw [hfilt, Finset.card_singleton]
    · by_cases hwyz : w = y ∨ w = z
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hwuv h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hwyz).elim), Nat.zero_add]
        rcases hwyz with rfl | rfl
        · have hfilt : F.filter (w ∈ ·) = {s(u, w), s(w, z)} := by
            ext e
            simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hm⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exfalso; rcases Sym2.mem_iff.mp hm with h1 | h2
                · exact hyz h1
                · exact hyv h2
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩
              · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left _ _⟩
          rw [hfilt, Finset.card_pair he12]
        · have hfilt : F.filter (w ∈ ·) = {s(y, w), s(w, v)} := by
            ext e
            simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hm⟩
              · exfalso; rcases Sym2.mem_iff.mp hm with h1 | h2
                · exact hzu h1
                · exact hyz h2.symm
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
              · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_left _ _⟩
          rw [hfilt, Finset.card_pair he23]
      · have hfilt : F.filter (w ∈ ·) = ∅ := by
          ext e
          simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl | rfl) hm
          · rcases Sym2.mem_iff.mp hm with h1 | h2
            · exact hwuv (Or.inl h1)
            · exact hwyz (Or.inl h2)
          · rcases Sym2.mem_iff.mp hm with h1 | h2
            · exact hwyz (Or.inl h1)
            · exact hwyz (Or.inr h2)
          · rcases Sym2.mem_iff.mp hm with h1 | h2
            · exact hwyz (Or.inr h1)
            · exact hwuv (Or.inr h2)
        rw [hfilt, ite_eq_right_iff.mpr (fun h ↦ (hwuv h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hwyz h).elim), Finset.card_empty]
  have hodd' : H'.oddDegreeFinset = H.oddDegreeFinset \ {u, v} := by
    ext w
    simp only [mem_oddDegreeFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rw [hdeg_step w]
    by_cases hwuv : w = u ∨ w = v
    · have hnotyz : ¬ (w = y ∨ w = z) := by
        rcases hwuv with rfl | rfl <;> simp [hyu.symm, hyv.symm, hzu.symm, hzv.symm]
      have hoddH : Odd (H.degree w) := by
        rcases hwuv with rfl | rfl
        · exact (H.mem_oddDegreeFinset w).mp huH
        · exact (H.mem_oddDegreeFinset w).mp hvH
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hwuv),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hnotyz h)]
      simp only [Odd, hwuv, not_true_eq_false, and_false, iff_false] at hoddH ⊢
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hwuv h), Nat.add_zero]
      simp only [hwuv, not_false_eq_true, and_true]
      by_cases hwyz : w = y ∨ w = z
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hwyz)]
        by_cases hodd : Odd (H.degree w)
        · exact iff_of_true (hodd.add_even even_two) hodd
        · exact iff_of_false
            (Nat.not_odd_iff_even.mpr ((Nat.not_odd_iff_even.mp hodd).add even_two)) hodd
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hwyz h), Nat.add_zero]
  refine ⟨H', instH', hHH', hncard'.trans hF_card, hodd', ?_⟩
  intro w hw
  obtain ⟨hwU, hwuv⟩ := Finset.mem_sdiff.mp hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwuv
  have hwu : u ≠ w := fun h ↦ hwuv.1 h.symm
  have hwv : v ≠ w := fun h ↦ hwuv.2 h.symm
  have hwy : w ≠ y := fun h ↦ hnHuy (hGH (h ▸ hU_clique u huU w hwU hwu))
  have hwz : w ≠ z := fun h ↦ hnHvz (hGH (h ▸ hU_clique v hvU w hwU hwv))
  have hnotuv : ¬ (w = u ∨ w = v) := by tauto
  have hnotyz : ¬ (w = y ∨ w = z) := by tauto
  rw [hdeg_step w, ite_eq_right_iff.mpr fun h ↦ False.elim (hnotuv h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hnotyz h), Nat.add_zero]

/-- **Iterative `3`-edge path Eulerian extension**: if `G : SimpleGraph (Fin n)` is connected
with maximum degree bounded by `d_max ≤ n - 1` and edge count bounded by `m_max`, and
`2 * ((n : ℝ) - 1 - d_max) ^ 2 > (n : ℝ) + 2 * (m_max + 4 * (n : ℝ))`, then `G` is
Eulerian-extendable with `G.eulerianExtensionNumber ≤ 3 * G.halfOddDegreeCount`. -/
theorem exists_isEulerianExtension_of_good_bounds {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) {d_max m_max : ℝ}
    (hd_le : d_max ≤ (n : ℝ) - 1)
    (hdeg : ∀ u : Fin n, (G.degree u : ℝ) ≤ d_max)
    (hm : (G.edgeSet.ncard : ℝ) ≤ m_max)
    (hgood : 2 * ((n : ℝ) - 1 - d_max) ^ 2 > (n : ℝ) + 2 * (m_max + 4 * (n : ℝ))) :
    G.EulerianExtendable ∧ G.eulerianExtensionNumber ≤ 3 * G.halfOddDegreeCount := by
  classical
  obtain ⟨G_mod, instMod, U, hG_le_mod, hU_sub, hU_even, hMod_odd, hMod_deg, hMod_edges3, _,
    hMod_edges2, hU_clique, hU_cn⟩ := exists_commonNonAdj_clique_reduction G
  have hU_le_half : U.card / 2 ≤ G.halfOddDegreeCount := by
    have hcard_le : U.card ≤ G.oddDegreeFinset.card := Finset.card_le_card hU_sub
    have h2G : 2 * G.halfOddDegreeCount = G.oddDegreeFinset.card := G.two_mul_halfOddDegreeCount
    have h2U : 2 * (U.card / 2) = U.card := Nat.mul_div_cancel' (even_iff_two_dvd.mp hU_even)
    omega
  have hhalf_le_n : 2 * G.halfOddDegreeCount ≤ n := by
    have h2G : 2 * G.halfOddDegreeCount = G.oddDegreeFinset.card := G.two_mul_halfOddDegreeCount
    have hle : G.oddDegreeFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hle
    omega
  have hmod_le_n : (G_mod.edgeSet \ G.edgeSet).ncard ≤ n := by omega
  have hmod_edge_bound : (G_mod.edgeSet.ncard : ℝ) ≤ m_max + (n : ℝ) := by
    have hunion : G_mod.edgeSet = G.edgeSet ∪ (G_mod.edgeSet \ G.edgeSet) :=
      (Set.union_sdiff_cancel (edgeSet_mono hG_le_mod)).symm
    have hnc : G_mod.edgeSet.ncard ≤ G.edgeSet.ncard + (G_mod.edgeSet \ G.edgeSet).ncard := by
      conv_lhs => rw [hunion]
      exact Set.ncard_union_le _ _
    have hcast : (G_mod.edgeSet.ncard : ℝ) ≤
        (G.edgeSet.ncard : ℝ) + ((G_mod.edgeSet \ G.edgeSet).ncard : ℝ) := by
      exact_mod_cast hnc
    have hmod_real : ((G_mod.edgeSet \ G.edgeSet).ncard : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hmod_le_n
    linarith
  suffices hrec : ∀ (k : ℕ) (H : SimpleGraph (Fin n)) (instH : DecidableRel H.Adj)
      (B : Finset (Fin n)),
      B.card = k →
      G_mod ≤ H →
      Even B.card →
      H.oddDegreeFinset = B →
      B ⊆ U →
      (∀ u ∈ B, H.degree u = G.degree u) →
      (H.edgeSet \ G_mod.edgeSet).ncard + 3 * (B.card / 2) ≤ 3 * (U.card / 2) →
      G.EulerianExtendable ∧ G.eulerianExtensionNumber ≤ 3 * G.halfOddDegreeCount by
    exact hrec U.card G_mod instMod U rfl le_rfl hU_even hMod_odd Finset.Subset.rfl hMod_deg (by
      rw [Set.sdiff_self, Set.ncard_empty, Nat.zero_add])
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H instH B hk hMod_le_H hB_even hH_odd hB_sub hB_deg hbudget
    by_cases hemp : B = ∅
    · subst hemp
      have hevenH : ∀ v : Fin n, Even (H.degree v) := by
        intro v
        have hnot : v ∉ H.oddDegreeFinset := by simp [hH_odd]
        rw [mem_oddDegreeFinset] at hnot
        exact Nat.not_odd_iff_even.mp hnot
      have hG_le_H : G ≤ H := hG_le_mod.trans hMod_le_H
      have hH_conn : H.Connected :=
        { preconnected := fun u v ↦ (hconn u v).mono hG_le_H
          nonempty := hconn.nonempty }
      have hGH_ext : @IsEulerianExtension (Fin n) _ G H (Classical.decRel H.Adj) := by
        refine ⟨hG_le_H, hH_conn, ?_⟩
        intro v
        convert hevenH v
      have hsdiff_all := ncard_sdiff_trans (edgeSet_mono hG_le_mod) (edgeSet_mono hMod_le_H)
      have htot_le : (H.edgeSet \ G.edgeSet).ncard ≤ 3 * G.halfOddDegreeCount := by
        simp only [Finset.card_empty, Nat.zero_div, Nat.mul_zero, Nat.add_zero] at hbudget
        omega
      exact ⟨⟨H, hGH_ext⟩,
        (@IsEulerianExtension.eulerianExtensionNumber_le
          (Fin n) _ G H (Classical.decRel H.Adj) hGH_ext).trans htot_le⟩
    · have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨u, huB⟩ := hne
      have hB_ge_two : 2 ≤ B.card := by
        obtain ⟨m, hm2⟩ := hB_even
        have hpos : 0 < B.card := Finset.card_pos.mpr ⟨u, huB⟩
        omega
      have herase_ne : (B.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem huB]
        omega
      obtain ⟨v, hv_erase⟩ := herase_ne
      have huv : u ≠ v := (Finset.mem_erase.mp hv_erase).1.symm
      have hvB : v ∈ B := (Finset.mem_erase.mp hv_erase).2
      have huU : u ∈ U := hB_sub huB
      have hvU : v ∈ U := hB_sub hvB
      have huH : u ∈ H.oddDegreeFinset := hH_odd ▸ huB
      have hvH : v ∈ H.oddDegreeFinset := hH_odd ▸ hvB
      have hdu : (H.degree u : ℝ) ≤ d_max := by
        rw [hB_deg u huB]
        exact hdeg u
      have hdv : (H.degree v : ℝ) ≤ d_max := by
        rw [hB_deg v hvB]
        exact hdeg v
      have hH_edges : (H.edgeSet.ncard : ℝ) ≤ m_max + 4 * (n : ℝ) := by
        have hunion : H.edgeSet = G_mod.edgeSet ∪ (H.edgeSet \ G_mod.edgeSet) :=
          (Set.union_sdiff_cancel (edgeSet_mono hMod_le_H)).symm
        have hnc : H.edgeSet.ncard ≤ G_mod.edgeSet.ncard + (H.edgeSet \ G_mod.edgeSet).ncard := by
          conv_lhs => rw [hunion]
          exact Set.ncard_union_le _ _
        have hcast : (H.edgeSet.ncard : ℝ) ≤
            (G_mod.edgeSet.ncard : ℝ) + ((H.edgeSet \ G_mod.edgeSet).ncard : ℝ) := by
          exact_mod_cast hnc
        have hdiff_le : (H.edgeSet \ G_mod.edgeSet).ncard ≤ 3 * n := by omega
        have hdiff_real : ((H.edgeSet \ G_mod.edgeSet).ncard : ℝ) ≤ 3 * (n : ℝ) := by
          exact_mod_cast hdiff_le
        linarith
      have hd_le_card : d_max ≤ (Fintype.card (Fin n) : ℝ) - 1 := by
        simpa [Fintype.card_fin] using hd_le
      have hgood_card :
          2 * ((Fintype.card (Fin n) : ℝ) - 1 - d_max) ^ 2 >
            (Fintype.card (Fin n) : ℝ) + 2 * (m_max + 4 * (n : ℝ)) := by
        simpa [Fintype.card_fin] using hgood
      obtain ⟨H', instH', hHH', hncard', hodd', hdeg_rest⟩ :=
        @exists_threeEdgePath_step (Fin n) _ _ G H instH (hG_le_mod.trans hMod_le_H) U
          hU_clique hU_cn u v huU hvU huH hvH huv d_max (m_max + 4 * (n : ℝ))
          hd_le_card hdu hdv hH_edges hgood_card
      let B' : Finset (Fin n) := B \ {u, v}
      have hpair_sub : ({u, v} : Finset (Fin n)) ⊆ B := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact huB
        · rw [Finset.mem_singleton.mp hw']; exact hvB
      have hB'_card : B'.card + 2 = B.card := by
        dsimp only [B']
        rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair huv]
        omega
      have hB'_even : Even B'.card := by
        obtain ⟨m, hm2⟩ := hB_even
        exact ⟨m - 1, by omega⟩
      have hB'_sub : B' ⊆ U := Finset.sdiff_subset.trans hB_sub
      have hB'_deg : ∀ w ∈ B', H'.degree w = G.degree w := by
        intro w hw
        have hwU : w ∈ U \ {u, v} := Finset.mem_sdiff.mpr
          ⟨hB_sub (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
        have hdeg_eq : H'.degree w = H.degree w := by
          convert hdeg_rest w hwU
        rw [hdeg_eq, hB_deg w (Finset.mem_sdiff.mp hw).1]
      have hsdiff_H := ncard_sdiff_trans (edgeSet_mono hMod_le_H) (edgeSet_mono hHH')
      have hdiv_step : B'.card / 2 + 1 = B.card / 2 := by omega
      exact @ih B'.card (by omega) H' instH' B' rfl (hMod_le_H.trans hHH') hB'_even
        (hodd'.trans (by rw [hH_odd])) hB'_sub hB'_deg (by omega)

end ThreeEdgePathExtension

/-! ### 5. Equation `(2.11)` connected forced maximum-degree counterexample -/

section MaxDegreeCounterexample

/-- Explicit connected `13`-vertex graph on `Fin 13` consisting of the odd-degree clique
`A = {0, 1, 2, 3}`, the `8`-vertex layer `W = {4, …, 11}` (each `w ∈ W` adjacent to `12` and to
every vertex of `A` except `(w.1 - 4) / 2`), and the hub `12`. It witnesses that Equation `(2.11)`
(`Δ(G_mod) ≤ Δ(G) + 1`) fails for every valid Step B reduction `G_mod`. -/
def maxDegreeCounterexampleGraph : SimpleGraph (Fin 13) where
  Adj x y :=
    (x.1 < 4 ∧ y.1 < 4 ∧ x ≠ y) ∨
    (x.1 < 4 ∧ 4 ≤ y.1 ∧ y.1 < 12 ∧ x.1 ≠ (y.1 - 4) / 2) ∨
    (y.1 < 4 ∧ 4 ≤ x.1 ∧ x.1 < 12 ∧ y.1 ≠ (x.1 - 4) / 2) ∨
    (x = 12 ∧ 4 ≤ y.1 ∧ y.1 < 12) ∨
    (y = 12 ∧ 4 ≤ x.1 ∧ x.1 < 12)
  symm := ⟨by
    rintro x y (⟨hx, hy, hxy⟩ | h | h | h | h)
    · exact Or.inl ⟨hy, hx, hxy.symm⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  loopless := ⟨by
    rintro x (⟨_, _, hxx⟩ | ⟨hx1, hx2, _, _⟩ | ⟨hx1, hx2, _, _⟩ | ⟨rfl, _, hx⟩ | ⟨rfl, _, hx⟩)
    · exact hxx rfl
    · omega
    · omega
    · exact absurd hx (by decide)
    · exact absurd hx (by decide)⟩

/-- Definitional unfolding of adjacency in `maxDegreeCounterexampleGraph`. -/
@[simp, grind =]
theorem maxDegreeCounterexampleGraph_adj (x y : Fin 13) :
    maxDegreeCounterexampleGraph.Adj x y ↔
      (x.1 < 4 ∧ y.1 < 4 ∧ x ≠ y) ∨
      (x.1 < 4 ∧ 4 ≤ y.1 ∧ y.1 < 12 ∧ x.1 ≠ (y.1 - 4) / 2) ∨
      (y.1 < 4 ∧ 4 ≤ x.1 ∧ x.1 < 12 ∧ y.1 ≠ (x.1 - 4) / 2) ∨
      (x = 12 ∧ 4 ≤ y.1 ∧ y.1 < 12) ∨
      (y = 12 ∧ 4 ≤ x.1 ∧ x.1 < 12) := Iff.rfl

/-- Decidability of adjacency in `maxDegreeCounterexampleGraph`. -/
instance instDecidableRelMaxDegreeCounterexampleGraphAdj :
    DecidableRel maxDegreeCounterexampleGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (
    (x.1 < 4 ∧ y.1 < 4 ∧ x ≠ y) ∨
    (x.1 < 4 ∧ 4 ≤ y.1 ∧ y.1 < 12 ∧ x.1 ≠ (y.1 - 4) / 2) ∨
    (y.1 < 4 ∧ 4 ≤ x.1 ∧ x.1 < 12 ∧ y.1 ≠ (x.1 - 4) / 2) ∨
    (x = 12 ∧ 4 ≤ y.1 ∧ y.1 < 12) ∨
    (y = 12 ∧ 4 ≤ x.1 ∧ x.1 < 12)))

private lemma maxDegreeCounterexampleGraph_degree (w : Fin 13) :
    maxDegreeCounterexampleGraph.degree w =
      if w.1 < 4 then 9 else if w = 12 then 8 else 4 := by
  fin_cases w <;> decide

private lemma maxDegreeCounterexampleGraph_mem_oddDegreeFinset (w : Fin 13) :
    w ∈ maxDegreeCounterexampleGraph.oddDegreeFinset ↔ w.1 < 4 := by
  rw [mem_oddDegreeFinset, maxDegreeCounterexampleGraph_degree]
  fin_cases w <;> decide

private lemma maxDegreeCounterexampleGraph_oddDegreeFinset_eq :
    maxDegreeCounterexampleGraph.oddDegreeFinset = {0, 1, 2, 3} := by
  ext w
  rw [maxDegreeCounterexampleGraph_mem_oddDegreeFinset]
  fin_cases w <;> decide

private lemma maxDegreeCounterexampleGraph_maxDegree :
    maxDegreeCounterexampleGraph.maxDegree = 9 := by
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 9 fun w ↦ ?_
    rw [maxDegreeCounterexampleGraph_degree]
    split_ifs <;> omega
  · have h0 := maxDegreeCounterexampleGraph.degree_le_maxDegree 0
    rw [maxDegreeCounterexampleGraph_degree] at h0
    simpa using h0

private lemma maxDegreeCounterexampleGraph_halfOddDegreeCount :
    maxDegreeCounterexampleGraph.halfOddDegreeCount = 2 := by
  rw [halfOddDegreeCount_def, oddDegreeCount_def, maxDegreeCounterexampleGraph_oddDegreeFinset_eq]
  decide

/-- The `13`-vertex counterexample graph `maxDegreeCounterexampleGraph` is connected. -/
theorem maxDegreeCounterexampleGraph_connected : maxDegreeCounterexampleGraph.Connected := by
  have hreach : ∀ x : Fin 13, maxDegreeCounterexampleGraph.Reachable x 12 := by
    intro x
    by_cases h12 : x = 12
    · rw [h12]
    · by_cases h4 : 4 ≤ x.1
      · have hx12 : x.1 < 12 := by
          have hne : x.1 ≠ 12 := fun h ↦ h12 (Fin.ext h)
          omega
        exact SimpleGraph.Adj.reachable (by
          rw [maxDegreeCounterexampleGraph_adj]
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h4, hx12⟩))))
      · by_cases hx0 : x = 0
        · subst hx0
          have h1 : maxDegreeCounterexampleGraph.Adj 0 6 := by decide
          have h2 : maxDegreeCounterexampleGraph.Adj 6 12 := by decide
          exact h1.reachable.trans h2.reachable
        · have hx0' : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
          have h1 : maxDegreeCounterexampleGraph.Adj x 4 := by
            rw [maxDegreeCounterexampleGraph_adj]
            exact Or.inr (Or.inl ⟨by omega, by decide, by decide, by simp [hx0']⟩)
          have h2 : maxDegreeCounterexampleGraph.Adj 4 12 := by decide
          exact h1.reachable.trans h2.reachable
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

/-- Vertex `12` is the unique common non-neighbour of every distinct pair of odd-degree vertices
in `maxDegreeCounterexampleGraph`. -/
theorem maxDegreeCounterexampleGraph_commonNonAdj_iff
    {x y : Fin 13} (hx : x ∈ maxDegreeCounterexampleGraph.oddDegreeFinset)
    (hy : y ∈ maxDegreeCounterexampleGraph.oddDegreeFinset) (hxy : x ≠ y)
    {z : Fin 13} (hzx : z ≠ x) (hzy : z ≠ y) :
    (¬ maxDegreeCounterexampleGraph.Adj x z ∧ ¬ maxDegreeCounterexampleGraph.Adj y z) ↔
      z = 12 := by
  rw [maxDegreeCounterexampleGraph_mem_oddDegreeFinset] at hx hy
  constructor
  · rintro ⟨hxz, hyz⟩
    by_contra hz12
    have hzlt : z.1 < 12 := by
      have hne : z.1 ≠ 12 := fun h ↦ hz12 (Fin.ext h)
      omega
    by_cases hz4 : z.1 < 4
    · exact hxz (by
        rw [maxDegreeCounterexampleGraph_adj]
        exact Or.inl ⟨hx, hz4, hzx.symm⟩)
    · have hne : x.1 ≠ (z.1 - 4) / 2 ∨ y.1 ≠ (z.1 - 4) / 2 := by
        have hval : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
        omega
      rcases hne with hxn | hyn
      · exact hxz (by
          rw [maxDegreeCounterexampleGraph_adj]
          exact Or.inr (Or.inl ⟨hx, by omega, hzlt, hxn⟩))
      · exact hyz (by
          rw [maxDegreeCounterexampleGraph_adj]
          exact Or.inr (Or.inl ⟨hy, by omega, hzlt, hyn⟩))
  · rintro rfl
    have hnot12 : ∀ u : Fin 13, u.1 < 4 → ¬ maxDegreeCounterexampleGraph.Adj u 12 := by
      intro u hu
      rw [maxDegreeCounterexampleGraph_adj]
      rintro (⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · have hval : u.1 = 12 := congrArg Fin.val h
        omega
      · omega
    exact ⟨hnot12 x hx, hnot12 y hy⟩

/-- **Connected counterexample to Equation `(2.11)`**: on the connected
`13`-vertex graph `G = maxDegreeCounterexampleGraph` (`G.maxDegree = 9`), `G.oddDegreeFinset =
{0, 1, 2, 3}` is already a clique with unique common non-neighbour `12` for every distinct pair;
routing `{0, 1}` and `{2, 3}` through `12` yields a valid Step B reduction `G_mod` (`U = ∅`,
`4 = 2 * G.halfOddDegreeCount` added edges) with `G_mod.maxDegree = 12 > 10 = G.maxDegree + 1`. -/
theorem not_maxDegree_gMod_le_add_one :
    maxDegreeCounterexampleGraph.Connected ∧
    maxDegreeCounterexampleGraph.maxDegree = 9 ∧
    (∀ x ∈ maxDegreeCounterexampleGraph.oddDegreeFinset,
      ∀ y ∈ maxDegreeCounterexampleGraph.oddDegreeFinset,
      x ≠ y → maxDegreeCounterexampleGraph.Adj x y) ∧
    (∀ x ∈ maxDegreeCounterexampleGraph.oddDegreeFinset,
      ∀ y ∈ maxDegreeCounterexampleGraph.oddDegreeFinset,
      x ≠ y → ∀ z : Fin 13, z ≠ x → z ≠ y →
        ((¬ maxDegreeCounterexampleGraph.Adj x z ∧
          ¬ maxDegreeCounterexampleGraph.Adj y z) ↔ z = 12)) ∧
    ∃ (G_mod : SimpleGraph (Fin 13)) (_ : DecidableRel G_mod.Adj) (U : Finset (Fin 13)),
      maxDegreeCounterexampleGraph ≤ G_mod ∧
      U = ∅ ∧
      U ⊆ maxDegreeCounterexampleGraph.oddDegreeFinset ∧
      Even U.card ∧
      G_mod.oddDegreeFinset = U ∧
      (∀ u ∈ U, G_mod.degree u = maxDegreeCounterexampleGraph.degree u) ∧
      (G_mod.edgeSet \ maxDegreeCounterexampleGraph.edgeSet).ncard = 4 ∧
      (G_mod.edgeSet \ maxDegreeCounterexampleGraph.edgeSet).ncard ≤
        2 * maxDegreeCounterexampleGraph.halfOddDegreeCount ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → maxDegreeCounterexampleGraph.Adj x y) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z : Fin 13, z ≠ x → z ≠ y →
        maxDegreeCounterexampleGraph.Adj x z ∨ maxDegreeCounterexampleGraph.Adj y z) ∧
      G_mod.maxDegree = 12 ∧
      ¬ (G_mod.maxDegree ≤ maxDegreeCounterexampleGraph.maxDegree + 1) := by
  let G := maxDegreeCounterexampleGraph
  let F : Finset (Sym2 (Fin 13)) := {s(0, 12), s(1, 12), s(2, 12), s(3, 12)}
  have hF : ∀ e ∈ F, ¬ e.IsDiag ∧ e ∉ G.edgeSet := by
    intro e he
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨G_mod, instMod, hG_le, _, hncard, hdeg⟩ := adjoinEdges_spec G hF
  have hn1 :
      s((0 : Fin 13), 12) ∉ ({s(1, 12), s(2, 12), s(3, 12)} : Finset (Sym2 (Fin 13))) := by simp
  have hn2 :
      s((1 : Fin 13), 12) ∉ ({s(2, 12), s(3, 12)} : Finset (Sym2 (Fin 13))) := by simp
  have hn3 :
      s((2 : Fin 13), 12) ∉ ({s(3, 12)} : Finset (Sym2 (Fin 13))) := by simp
  have hF_card : F.card = 4 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_singleton]
  have hfilt_formula : ∀ w : Fin 13,
      (F.filter (w ∈ ·)).card =
        (if w = 0 ∨ w = 12 then 1 else 0) +
        ((if w = 1 ∨ w = 12 then 1 else 0) +
        ((if w = 2 ∨ w = 12 then 1 else 0) +
        (if w = 3 ∨ w = 12 then 1 else 0))) := by
    intro w
    dsimp only [F]
    have hstep : ∀ (a b : Fin 13) (S : Finset (Sym2 (Fin 13))),
        s(a, b) ∉ S →
        ((insert s(a, b) S).filter (w ∈ ·)).card =
          (if w = a ∨ w = b then 1 else 0) + (S.filter (w ∈ ·)).card := by
      intro a b S hnot
      by_cases hw : w = a ∨ w = b
      · have hmem : w ∈ s(a, b) := Sym2.mem_iff.mpr hw
        rw [Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem),
          Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_filter.mp h).1),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hw)]
        omega
      · have hnotmem : w ∉ s(a, b) := fun h ↦ hw (Sym2.mem_iff.mp h)
        rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ False.elim (hnotmem h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hw h), Nat.zero_add]
    rw [hstep _ _ _ hn1, hstep _ _ _ hn2, hstep _ _ _ hn3]
    by_cases hw3 : w = 3 ∨ w = 12
    · have hmem : w ∈ s((3 : Fin 13), 12) := Sym2.mem_iff.mpr hw3
      rw [Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hw3), Finset.card_singleton]
    · have hnotmem : w ∉ s((3 : Fin 13), 12) := fun h ↦ hw3 (Sym2.mem_iff.mp h)
      rw [Finset.filter_singleton, ite_eq_right_iff.mpr fun h ↦ False.elim (hnotmem h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hw3 h), Finset.card_empty]
  have hdeg_mod : ∀ (w : Fin 13) (inst : Fintype ↑(G_mod.neighborSet w)),
      @SimpleGraph.degree (Fin 13) G_mod w inst = G.degree w + (F.filter (w ∈ ·)).card :=
    fun w inst ↦
      (congrArg (@SimpleGraph.degree (Fin 13) G_mod w) (Subsingleton.elim inst _)).trans (hdeg w)
  have hodd_empty : @SimpleGraph.oddDegreeFinset (Fin 13) G_mod _ instMod = ∅ := by
    ext w
    simp only [mem_oddDegreeFinset, Finset.notMem_empty, iff_false]
    rw [hdeg_mod w, maxDegreeCounterexampleGraph_degree w, hfilt_formula w]
    fin_cases w <;> decide
  have hdeg12 : @SimpleGraph.degree (Fin 13) G_mod 12 _ = 12 := by
    rw [hdeg_mod 12, maxDegreeCounterexampleGraph_degree 12, hfilt_formula 12]
    decide
  have hmax_mod : @SimpleGraph.maxDegree (Fin 13) G_mod _ instMod = 12 := by
    apply le_antisymm
    · have hlt := @SimpleGraph.maxDegree_lt_card_verts (Fin 13) G_mod _ instMod _
      simp only [Fintype.card_fin] at hlt
      omega
    · have hle := @SimpleGraph.degree_le_maxDegree (Fin 13) G_mod _ instMod 12
      rw [hdeg12] at hle
      exact hle
  have hclique : ∀ x ∈ maxDegreeCounterexampleGraph.oddDegreeFinset,
      ∀ y ∈ maxDegreeCounterexampleGraph.oddDegreeFinset,
      x ≠ y → maxDegreeCounterexampleGraph.Adj x y := by
    intro x hx y hy hxy
    rw [maxDegreeCounterexampleGraph_mem_oddDegreeFinset] at hx hy
    rw [maxDegreeCounterexampleGraph_adj]
    exact Or.inl ⟨hx, hy, hxy⟩
  have hncard4 : (G_mod.edgeSet \ maxDegreeCounterexampleGraph.edgeSet).ncard = 4 := by
    dsimp only [G] at hncard
    rw [hncard, hF_card]
  have hmaxG := maxDegreeCounterexampleGraph_maxDegree
  have hhalfG := maxDegreeCounterexampleGraph_halfOddDegreeCount
  refine ⟨maxDegreeCounterexampleGraph_connected, hmaxG, hclique,
    fun _ hx _ hy hxy _ hzx hzy ↦ maxDegreeCounterexampleGraph_commonNonAdj_iff hx hy hxy hzx hzy,
    G_mod, instMod, ∅, hG_le, rfl, Finset.empty_subset _, Even.zero, hodd_empty,
    fun _ hu ↦ (Finset.notMem_empty _ hu).elim, hncard4, by omega,
    fun _ hu ↦ (Finset.notMem_empty _ hu).elim,
    fun _ hu ↦ (Finset.notMem_empty _ hu).elim, hmax_mod, by omega⟩

/-- **Forced failure of Equation `(2.11)` across all Step B outcomes**: on the connected
`13`-vertex graph `maxDegreeCounterexampleGraph`, **every** valid Step B reduction `G_mod` with
remaining odd-degree set `U` must satisfy `U = ∅`, connect every odd-degree vertex of `G` to `12`,
give `G_mod.degree 12 = 12`, and violate `G_mod.maxDegree ≤ maxDegreeCounterexampleGraph.maxDegree
+ 1`. -/
theorem forall_stepB_not_maxDegree_le_add_one
    (G_mod : SimpleGraph (Fin 13)) [DecidableRel G_mod.Adj] (U : Finset (Fin 13))
    (hG_le : maxDegreeCounterexampleGraph ≤ G_mod)
    (hU_sub : U ⊆ maxDegreeCounterexampleGraph.oddDegreeFinset)
    (hU_even : Even U.card)
    (hG_odd : G_mod.oddDegreeFinset = U)
    (hU_no_cn : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z : Fin 13, z ≠ x → z ≠ y →
      maxDegreeCounterexampleGraph.Adj x z ∨ maxDegreeCounterexampleGraph.Adj y z)
    (hAdded : ∀ e ∈ G_mod.edgeSet \ maxDegreeCounterexampleGraph.edgeSet,
      ∃ a ∈ maxDegreeCounterexampleGraph.oddDegreeFinset,
      ∃ b ∈ maxDegreeCounterexampleGraph.oddDegreeFinset,
      ∃ z : Fin 13,
        b ≠ a ∧ z ≠ a ∧ z ≠ b ∧
        ¬ maxDegreeCounterexampleGraph.Adj a z ∧
        ¬ maxDegreeCounterexampleGraph.Adj b z ∧
        e = s(a, z)) :
    U = ∅ ∧
    (∀ a ∈ maxDegreeCounterexampleGraph.oddDegreeFinset, G_mod.Adj a 12) ∧
    G_mod.degree 12 = 12 ∧
    ¬ (G_mod.maxDegree ≤ maxDegreeCounterexampleGraph.maxDegree + 1) := by
  have hU_empty : U = ∅ := by
    by_contra hne
    have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨k, hk⟩ := hU_even
    have hgt1 : 1 < U.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
    have hxA : x ∈ maxDegreeCounterexampleGraph.oddDegreeFinset := hU_sub hx
    have hyA : y ∈ maxDegreeCounterexampleGraph.oddDegreeFinset := hU_sub hy
    have hx4 : x.1 < 4 := (maxDegreeCounterexampleGraph_mem_oddDegreeFinset x).mp hxA
    have hy4 : y.1 < 4 := (maxDegreeCounterexampleGraph_mem_oddDegreeFinset y).mp hyA
    have h12x : (12 : Fin 13) ≠ x := fun h ↦ by
      have : (12 : Fin 13).1 = x.1 := congrArg Fin.val h
      omega
    have h12y : (12 : Fin 13) ≠ y := fun h ↦ by
      have : (12 : Fin 13).1 = y.1 := congrArg Fin.val h
      omega
    have hcn := (maxDegreeCounterexampleGraph_commonNonAdj_iff hxA hyA hxy h12x h12y).mpr rfl
    rcases hU_no_cn x hx y hy hxy 12 h12x h12y with h | h
    · exact hcn.1 h
    · exact hcn.2 h
  have hadj12 : ∀ a ∈ maxDegreeCounterexampleGraph.oddDegreeFinset, G_mod.Adj a 12 := by
    intro a ha
    have ha4 : a.1 < 4 := (maxDegreeCounterexampleGraph_mem_oddDegreeFinset a).mp ha
    have hdeg_ne : G_mod.degree a ≠ maxDegreeCounterexampleGraph.degree a := by
      intro heq
      have hoddG : Odd (maxDegreeCounterexampleGraph.degree a) :=
        (maxDegreeCounterexampleGraph.mem_oddDegreeFinset a).mp ha
      have haU : a ∈ U := by
        rw [← hG_odd, mem_oddDegreeFinset, heq]
        exact hoddG
      rw [hU_empty] at haU
      exact Finset.notMem_empty a haU
    have hsub : maxDegreeCounterexampleGraph.neighborFinset a ⊆ G_mod.neighborFinset a := by
      intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hG_le hw
    have hne_fin : maxDegreeCounterexampleGraph.neighborFinset a ≠ G_mod.neighborFinset a := by
      intro heq
      apply hdeg_ne
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, heq]
    have hssub : maxDegreeCounterexampleGraph.neighborFinset a ⊂ G_mod.neighborFinset a :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_fin⟩
    obtain ⟨w, hw_mod, hw_notG⟩ := Finset.exists_of_ssubset hssub
    rw [mem_neighborFinset] at hw_mod hw_notG
    have he_mem : s(a, w) ∈ G_mod.edgeSet \ maxDegreeCounterexampleGraph.edgeSet :=
      ⟨G_mod.mem_edgeSet.mpr hw_mod,
        fun h ↦ hw_notG (maxDegreeCounterexampleGraph.mem_edgeSet.mp h)⟩
    obtain ⟨a', ha', b', hb', z, hba', hza', hzb', hna'z, hnb'z, heq⟩ := hAdded s(a, w) he_mem
    have hz12 : z = 12 :=
      (maxDegreeCounterexampleGraph_commonNonAdj_iff ha' hb' hba'.symm hza' hzb').mp ⟨hna'z, hnb'z⟩
    rw [hz12] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨ha12, _⟩
    · exact hw_mod
    · have : a.1 = (12 : Fin 13).1 := congrArg Fin.val ha12
      omega
  have hdeg12 : G_mod.degree 12 = 12 := by
    have hnbr : G_mod.neighborFinset 12 = Finset.univ.erase 12 := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hv
        exact (G_mod.ne_of_adj hv).symm
      · intro hv12
        by_cases hv4 : v.1 < 4
        · exact (hadj12 v ((maxDegreeCounterexampleGraph_mem_oddDegreeFinset v).mpr hv4)).symm
        · have hvlt : v.1 < 12 := by
            have hne : v.1 ≠ 12 := fun h ↦ hv12 (Fin.ext h)
            omega
          exact hG_le (by
            rw [maxDegreeCounterexampleGraph_adj]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hvlt⟩))))
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hnot_le : ¬ (G_mod.maxDegree ≤ maxDegreeCounterexampleGraph.maxDegree + 1) := by
    have hle := G_mod.degree_le_maxDegree 12
    have hmaxG := maxDegreeCounterexampleGraph_maxDegree
    omega
  exact ⟨hU_empty, hadj12, hdeg12, hnot_le⟩

end MaxDegreeCounterexample

end Papers.arxiv_2305_07137
