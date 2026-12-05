module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Minimum Weight
   Random Graphs with Edge Constraints", arXiv:2301.04800, https://arxiv.org/abs/2301.04800.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Edge-Constrained Minimum Weight Trees in Complete Graphs

This module defines the deterministic graph-theoretic objects underlying the study of
edge-constrained minimum weight trees in the complete graph `K_n = (⊤ : SimpleGraph (Fin n))`:
tree edge sets with at least `τ` edges, tree weight, the minimum weight `M_n(τ)`, the minimum
external incident edge weight `Y_j(a_1, ..., a_j)`, and the greedy spanning path together with
its edge-disjointness and measurability properties.

## Main declarations

* `Papers.arxiv_2301_04800.card_completeEdgeSet_eq_choose`: `K_n` has `n.choose 2` edges.
* `Papers.arxiv_2301_04800.completeTreeEdgeSets`: the finset of edge sets of trees in `K_n`
  having at least `τ` edges.
* `Papers.arxiv_2301_04800.treeWeight`: the sum of weights of edges in a subgraph `T` of `K_n`.
* `Papers.arxiv_2301_04800.minWeightTree`: the minimum weight `M_n(τ)` over all trees in `K_n`
  with at least `τ` edges, with continuity, measurability, and a deterministic lower bound from
  counting light edges (`Papers.arxiv_2301_04800.le_minWeightTree_of_card_lt`).
* `Papers.arxiv_2301_04800.outsideVertices`, `Papers.arxiv_2301_04800.outsideIncidentEdges`,
  `Papers.arxiv_2301_04800.minWeightOutside`, `Papers.arxiv_2301_04800.minWeightOutsideOn`:
  the minimum external incident edge weight `Y_j(a_1, ..., a_j)` and its local restriction to
  incident outside edges.
* `Papers.arxiv_2301_04800.greedyVertex`, `Papers.arxiv_2301_04800.greedyPrefixEmb`,
  `Papers.arxiv_2301_04800.greedyStepWeight`: the deterministic greedy spanning path in `K_n`,
  upper-bounding `M_n(τ)`.
* `Papers.arxiv_2301_04800.prefixEdges`,
  `Papers.arxiv_2301_04800.disjoint_prefixEdges_outsideIncidentEdges`,
  `Papers.arxiv_2301_04800.greedyPrefix_depends_on_prefixEdges`,
  `Papers.arxiv_2301_04800.greedyPrefixFactor`: edge-disjointness and local measurability of
  the prefix event and step weights.

## Source correspondence

* Section `sec_mst`, equation `min_weight_tree`: `Papers.arxiv_2301_04800.treeWeight`,
  `Papers.arxiv_2301_04800.minWeightTree`.
* Section `sec_mst`, equation `yj_def`: `Papers.arxiv_2301_04800.minWeightOutside`.
* Section `sec_mst`, equations `mst_z` and `yj_exp_one`: `Papers.arxiv_2301_04800.greedyVertex`,
  `Papers.arxiv_2301_04800.greedyStepWeight`,
  `Papers.arxiv_2301_04800.minWeightTree_le_sum_greedyStepWeight`,
  `Papers.arxiv_2301_04800.disjoint_prefixEdges_outsideIncidentEdges`,
  `Papers.arxiv_2301_04800.greedyPrefix_depends_on_prefixEdges`,
  `Papers.arxiv_2301_04800.greedyPrefixFactor`.

## Implementation notes

* Because `K_n` is a simple graph with no self-loops, `outsideVertices` ranges over the
  `n - j` vertices outside `{a_1, ..., a_j}` (matching the count of `n - j` incident external edge
  weights in `main.tex`, where equation `yj_def` writes `a ∉ {a_1, ..., a_{j-1}}` for `w(a_j, a)`).
* Greedy path prefixes are indexed 0-based via `a : Fin (j + 1) ↪ Fin n` (length `j + 1`) so that
  the step-`j` edge starts from `a_j` and exits `{a_0, ..., a_j}`, while the prefix event and the
  first `j` step weights depend only on `prefixEdges a` (edges incident to
  `{a_0, ..., a_{j-1}}`), which is disjoint from the `n - (j + 1)` edges in
  `outsideIncidentEdges` joining `a_j` to outside vertices.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04800

open SimpleGraph

/-! ### Complete graph edges and tree edge sets -/

/-- The complete graph on `Fin n` has `n.choose 2` edges. -/
theorem card_completeEdgeSet_eq_choose (n : ℕ) :
    Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2 := by
  rw [card_edgeSet, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The finset of edge sets of trees (connected acyclic subgraphs) in `K_n` having at least `τ`
edges. -/
noncomputable def completeTreeEdgeSets (n τ : ℕ) :
    Finset (Finset (⊤ : SimpleGraph (Fin n)).edgeSet) := by
  classical
  exact Finset.univ.filter fun S ↦
    ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
      T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧
        ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e ∈ S ↔ e.1 ∈ T.edgeSet

/-- Membership in `completeTreeEdgeSets n τ` characterizes finsets of edges of `K_n` coming from a
tree subgraph with at least `τ` edges. -/
@[simp, grind =]
theorem mem_completeTreeEdgeSets_iff {n τ : ℕ}
    {S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet} :
    S ∈ completeTreeEdgeSets n τ ↔
      ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
        T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧
          ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e ∈ S ↔ e.1 ∈ T.edgeSet := by
  classical
  simp [completeTreeEdgeSets]

/-- Unfolding definition of `completeTreeEdgeSets`. -/
lemma completeTreeEdgeSets_def (n τ : ℕ) :
    completeTreeEdgeSets n τ =
      let _ := Classical.decPred fun S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
          T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧
            ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e ∈ S ↔ e.1 ∈ T.edgeSet
      Finset.univ.filter fun S ↦
        ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
          T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧
            ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e ∈ S ↔ e.1 ∈ T.edgeSet := by
  ext S
  simp [mem_completeTreeEdgeSets_iff]

/-- The cardinality of a subgraph's edge set equals the cardinality of the corresponding finset
of edges of `K_n`. -/
private lemma card_finset_eq_ncard_edgeSet {n : ℕ} {T : (⊤ : SimpleGraph (Fin n)).Subgraph}
    {S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet}
    (hS : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e ∈ S ↔ e.1 ∈ T.edgeSet) :
    S.card = T.edgeSet.ncard := by
  classical
  have himg : (S.image Subtype.val : Set (Sym2 (Fin n))) = T.edgeSet := by
    ext e
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hxS, rfl⟩
      exact (hS ⟨x, hx⟩).mp hxS
    · intro he
      exact ⟨e, T.edgeSet_subset he, (hS ⟨e, T.edgeSet_subset he⟩).mpr he, rfl⟩
  rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]

/-- The edge set of `T.coe` has the same `ncard` as `T.edgeSet`. -/
private lemma ncard_edgeSet_coe_eq {n : ℕ} (T : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    T.coe.edgeSet.ncard = T.edgeSet.ncard := by
  rw [← T.image_coe_edgeSet_coe]
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm

/-- A spanning subgraph `(⊤ : SimpleGraph (Fin n)).toSubgraph H le_top` has `coe` isomorphic to
`H`. -/
private def toSubgraphCoeIso {n : ℕ} (H : SimpleGraph (Fin n)) :
    ((⊤ : SimpleGraph (Fin n)).toSubgraph H le_top).coe ≃g H where
  toFun v := v.1
  invFun v := ⟨v, trivial⟩
  left_inv v := by cases v; rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- For `1 ≤ n` and `τ ≤ n - 1`, there exists a tree in `K_n` with at least `τ` edges (namely the
spanning path graph `pathGraph n`). -/
theorem completeTreeEdgeSets_nonempty {n τ : ℕ} (hn : 1 ≤ n) (hτ : τ ≤ n - 1) :
    (completeTreeEdgeSets n τ).Nonempty := by
  classical
  let T : (⊤ : SimpleGraph (Fin n)).Subgraph :=
    (⊤ : SimpleGraph (Fin n)).toSubgraph (pathGraph n) le_top
  have htree : T.coe.IsTree :=
    (toSubgraphCoeIso (pathGraph n)).isTree_iff.mpr (isTree_pathGraph.mpr (by omega))
  have hcard : T.edgeSet.ncard = n - 1 := by
    have h1 := htree.ncard_edgeSet_add_one
    have h2 : Nat.card T.verts = n := by
      simp [T, toSubgraph]
    rw [ncard_edgeSet_coe_eq T, h2] at h1
    omega
  refine ⟨Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ e.1 ∈ T.edgeSet, ?_⟩
  rw [mem_completeTreeEdgeSets_iff]
  refine ⟨T, htree, by omega, ?_⟩
  intro e
  simp

/-- Every edge set in `completeTreeEdgeSets n τ` has cardinality at least `τ`. -/
theorem card_ge_of_mem_completeTreeEdgeSets {n τ : ℕ}
    {S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet}
    (hS : S ∈ completeTreeEdgeSets n τ) : τ ≤ S.card := by
  rcases mem_completeTreeEdgeSets_iff.mp hS with ⟨T, _, hτ, hST⟩
  rw [card_finset_eq_ncard_edgeSet hST]
  exact hτ

/-- Every edge set of a tree in `K_n` has cardinality at most `n - 1`. -/
theorem card_le_sub_one_of_mem_completeTreeEdgeSets {n τ : ℕ}
    {S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet}
    (hS : S ∈ completeTreeEdgeSets n τ) : S.card ≤ n - 1 := by
  rcases mem_completeTreeEdgeSets_iff.mp hS with ⟨T, htree, _, hST⟩
  rw [card_finset_eq_ncard_edgeSet hST, ← ncard_edgeSet_coe_eq T]
  have h1 := htree.ncard_edgeSet_add_one
  have h2 : Nat.card T.verts ≤ n := by
    have hle : Nat.card T.verts ≤ Nat.card (Fin n) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    simpa using hle
  omega

/-! ### Tree weight and minimum weight tree `M_n(τ)` -/

/-- The weight `W(T) = ∑_{e ∈ T} w(e)` of a subgraph `T` of `K_n` under edge weights `w`. -/
noncomputable def treeWeight {n : ℕ} (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    (T : (⊤ : SimpleGraph (Fin n)).Subgraph) : ℝ := by
  classical
  exact ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet, if e.1 ∈ T.edgeSet then w e else 0

/-- Unfolding definition of `treeWeight`. -/
lemma treeWeight_def {n : ℕ} (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    (T : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    treeWeight w T =
      let _ := Classical.decPred (· ∈ T.edgeSet)
      ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet, if e.1 ∈ T.edgeSet then w e else 0 := by
  classical
  rw [treeWeight]

private lemma treeWeight_eq_sum_of_iff {n : ℕ} (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    {T : (⊤ : SimpleGraph (Fin n)).Subgraph}
    {S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet}
    (hS : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e ∈ S ↔ e.1 ∈ T.edgeSet) :
    treeWeight w T = ∑ e ∈ S, w e := by
  classical
  rw [treeWeight]
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp [hS]

/-- If all edge weights are nonnegative, then every subgraph has nonnegative weight. -/
theorem treeWeight_nonneg {n : ℕ} {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ}
    (hw : ∀ e, 0 ≤ w e) (T : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    0 ≤ treeWeight w T := by
  classical
  rw [treeWeight]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact hw e
  · exact le_rfl

/-- If all edge weights are at most `1`, then `treeWeight w T ≤ T.edgeSet.ncard`. -/
theorem treeWeight_le_card_of_le_one {n : ℕ} {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ}
    (hw : ∀ e, w e ≤ 1) (T : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    treeWeight w T ≤ (T.edgeSet.ncard : ℝ) := by
  classical
  let S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
    Finset.univ.filter fun e ↦ e.1 ∈ T.edgeSet
  have hS : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e ∈ S ↔ e.1 ∈ T.edgeSet := by
    intro e; simp [S]
  rw [treeWeight_eq_sum_of_iff w hS, ← card_finset_eq_ncard_edgeSet hS]
  calc
    ∑ e ∈ S, w e ≤ ∑ _e ∈ S, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hw e
    _ = (S.card : ℝ) := by simp

/-- The minimum weight `M_n(τ)` over all trees in `K_n` having at least `τ` edges. -/
noncomputable def minWeightTree (n τ : ℕ) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
    T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧ r = treeWeight w T}

/-- Unfolding definition of `minWeightTree`. -/
lemma minWeightTree_def (n τ : ℕ) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    minWeightTree n τ w =
      sInf {r : ℝ | ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
        T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧ r = treeWeight w T} := by
  rfl

private lemma treeWeights_set_eq_coe_image (n τ : ℕ)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    {r : ℝ | ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
      T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧ r = treeWeight w T} =
      (((completeTreeEdgeSets n τ).image fun S ↦ ∑ e ∈ S, w e) : Set ℝ) := by
  classical
  ext r
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    mem_completeTreeEdgeSets_iff]
  constructor
  · rintro ⟨T, htree, hτ, rfl⟩
    let S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
      Finset.univ.filter fun e ↦ e.1 ∈ T.edgeSet
    have hS : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e ∈ S ↔ e.1 ∈ T.edgeSet := by
      intro e; simp [S]
    refine ⟨S, ⟨T, htree, hτ, hS⟩, (treeWeight_eq_sum_of_iff w hS).symm⟩
  · rintro ⟨S, ⟨T, htree, hτ, hS⟩, rfl⟩
    exact ⟨T, htree, hτ, (treeWeight_eq_sum_of_iff w hS).symm⟩

/-- For `1 ≤ n` and `τ ≤ n - 1`, `minWeightTree n τ w` equals the minimum weight over the
nonempty finset `completeTreeEdgeSets n τ`. -/
theorem minWeightTree_eq_min' {n τ : ℕ} (hn : 1 ≤ n) (hτ : τ ≤ n - 1)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    minWeightTree n τ w =
      ((completeTreeEdgeSets n τ).image fun S ↦ ∑ e ∈ S, w e).min'
        ((completeTreeEdgeSets_nonempty hn hτ).image _) := by
  classical
  rw [minWeightTree_def, treeWeights_set_eq_coe_image]
  let F : Finset ℝ := (completeTreeEdgeSets n τ).image fun S ↦ ∑ e ∈ S, w e
  have hne : F.Nonempty := (completeTreeEdgeSets_nonempty hn hτ).image _
  apply le_antisymm
  · exact csInf_le F.bddBelow (Finset.mem_coe.mpr (Finset.min'_mem F hne))
  · exact le_csInf (Finset.coe_nonempty.mpr hne) fun r hr ↦
      Finset.min'_le F r (Finset.mem_coe.mp hr)

/-- Any tree in `K_n` with at least `τ` edges has weight at least `minWeightTree n τ w`. -/
theorem minWeightTree_le_treeWeight {n τ : ℕ}
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ}
    {T : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hT : T.coe.IsTree) (hcard : τ ≤ T.edgeSet.ncard) :
    minWeightTree n τ w ≤ treeWeight w T := by
  rw [minWeightTree_def]
  have hbdd : BddBelow {r : ℝ | ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
      T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧ r = treeWeight w T} := by
    rw [treeWeights_set_eq_coe_image]
    exact Finset.bddBelow _
  exact csInf_le hbdd ⟨T, hT, hcard, rfl⟩

/-- For `1 ≤ n` and `τ ≤ n - 1`, the minimum weight `minWeightTree n τ w` is attained by some
tree in `K_n` with at least `τ` edges. -/
theorem exists_isTree_minWeightTree_eq {n τ : ℕ} (hn : 1 ≤ n) (hτ : τ ≤ n - 1)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    ∃ T : (⊤ : SimpleGraph (Fin n)).Subgraph,
      T.coe.IsTree ∧ τ ≤ T.edgeSet.ncard ∧ treeWeight w T = minWeightTree n τ w := by
  rw [minWeightTree_eq_min' hn hτ w]
  have hmem := Finset.min'_mem ((completeTreeEdgeSets n τ).image fun S ↦ ∑ e ∈ S, w e)
    ((completeTreeEdgeSets_nonempty hn hτ).image _)
  rcases Finset.mem_image.mp hmem with ⟨S, hS, hsum⟩
  rcases mem_completeTreeEdgeSets_iff.mp hS with ⟨T, htree, hcard, hST⟩
  refine ⟨T, htree, hcard, ?_⟩
  rw [treeWeight_eq_sum_of_iff w hST, hsum]

/-- If all edge weights are nonnegative, then `0 ≤ minWeightTree n τ w`. -/
theorem minWeightTree_nonneg {n τ : ℕ} {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ}
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ minWeightTree n τ w := by
  rw [minWeightTree_def]
  apply Real.sInf_nonneg
  rintro r ⟨T, _, _, rfl⟩
  exact treeWeight_nonneg hw T

/-- If `1 ≤ n`, `τ ≤ n - 1`, and all edge weights are at most `1`, then
`minWeightTree n τ w ≤ (n - 1 : ℕ)`. -/
theorem minWeightTree_le_sub_one_of_le_one {n τ : ℕ} (hn : 1 ≤ n) (hτ : τ ≤ n - 1)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ} (hw : ∀ e, w e ≤ 1) :
    minWeightTree n τ w ≤ (n - 1 : ℕ) := by
  rw [minWeightTree_eq_min' hn hτ w]
  obtain ⟨S, hS⟩ := completeTreeEdgeSets_nonempty hn hτ
  have hle : ((completeTreeEdgeSets n τ).image fun S ↦ ∑ e ∈ S, w e).min'
      ((completeTreeEdgeSets_nonempty hn hτ).image _) ≤ ∑ e ∈ S, w e :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)
  have hsum : ∑ e ∈ S, w e ≤ (S.card : ℝ) := by
    calc
      ∑ e ∈ S, w e ≤ ∑ _e ∈ S, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hw e
      _ = (S.card : ℝ) := by simp
  have hcard : (S.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast card_le_sub_one_of_mem_completeTreeEdgeSets hS
  linarith

/-- The minimum weight tree functional `minWeightTree n τ` is continuous in the edge weights. -/
theorem continuous_minWeightTree (n τ : ℕ) : Continuous (minWeightTree n τ) := by
  by_cases hne : (completeTreeEdgeSets n τ).Nonempty
  · have hfn : minWeightTree n τ =
        fun w ↦ (completeTreeEdgeSets n τ).inf' hne (fun S ↦ ∑ e ∈ S, w e) := by
      funext w
      rw [minWeightTree_def, treeWeights_set_eq_coe_image]
      let F : Finset ℝ := (completeTreeEdgeSets n τ).image fun S ↦ ∑ e ∈ S, w e
      have hF : F.Nonempty := hne.image _
      have hsInf : sInf (F : Set ℝ) = F.min' hF := by
        apply le_antisymm
        · exact csInf_le F.bddBelow (Finset.mem_coe.mpr (Finset.min'_mem F hF))
        · exact le_csInf (Finset.coe_nonempty.mpr hF) fun r hr ↦
            Finset.min'_le F r (Finset.mem_coe.mp hr)
      rw [hsInf, Finset.min'_eq_inf', Finset.inf'_image]
      rfl
    rw [hfn]
    refine Continuous.finset_inf'_apply hne fun S _ ↦ ?_
    exact continuous_finsetSum S fun e _ ↦ continuous_apply e
  · have hempty : completeTreeEdgeSets n τ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hconst : minWeightTree n τ = fun _ ↦ 0 := by
      funext w
      rw [minWeightTree_def, treeWeights_set_eq_coe_image, hempty]
      simp
    rw [hconst]
    exact continuous_const

/-- The minimum weight tree functional `minWeightTree n τ` is Borel measurable. -/
theorem measurable_minWeightTree (n τ : ℕ) : Measurable (minWeightTree n τ) :=
  (continuous_minWeightTree n τ).measurable

/-- Deterministic lower bound on `minWeightTree n τ w` from counting light edges: if a tree has
at least `τ` edges and all edge weights are nonnegative, then at least `τ - #{e | w e < c}` of its
edges have weight at least `c`. -/
theorem le_minWeightTree_of_card_lt {n τ : ℕ} (hn : 1 ≤ n) (hτ : τ ≤ n - 1)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) {c : ℝ} (hc : 0 ≤ c) :
    ((τ : ℝ) - ((Finset.univ.filter fun e ↦ w e < c).card : ℝ)) * c ≤
      minWeightTree n τ w := by
  classical
  rw [minWeightTree_eq_min' hn hτ w]
  have hmem := Finset.min'_mem ((completeTreeEdgeSets n τ).image fun S ↦ ∑ e ∈ S, w e)
    ((completeTreeEdgeSets_nonempty hn hτ).image _)
  rcases Finset.mem_image.mp hmem with ⟨S, hS, hsum⟩
  rw [← hsum]
  let L : Finset (⊤ : SimpleGraph (Fin n)).edgeSet := Finset.univ.filter fun e ↦ w e < c
  let H : Finset (⊤ : SimpleGraph (Fin n)).edgeSet := S.filter fun e ↦ ¬ w e < c
  have hsub : S \ H ⊆ L := by
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_filter, H, not_and, not_not] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he.2 he.1⟩
  have hcard1 : S.card ≤ H.card + L.card := by
    have hHsub : H ⊆ S := Finset.filter_subset _ S
    have h1 : S.card = (S \ H).card + H.card := (Finset.card_sdiff_add_card_eq_card hHsub).symm
    have h2 : (S \ H).card ≤ L.card := Finset.card_le_card hsub
    omega
  have hτS : τ ≤ S.card := card_ge_of_mem_completeTreeEdgeSets hS
  have hcard_real : (τ : ℝ) - (L.card : ℝ) ≤ (H.card : ℝ) := by
    have hnat : τ ≤ H.card + L.card := le_trans hτS hcard1
    have hcast : (τ : ℝ) ≤ (H.card : ℝ) + (L.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hmul : ((τ : ℝ) - (L.card : ℝ)) * c ≤ (H.card : ℝ) * c :=
    mul_le_mul_of_nonneg_right hcard_real hc
  have hHsum : (H.card : ℝ) * c ≤ ∑ e ∈ H, w e := by
    calc
      (H.card : ℝ) * c = ∑ _e ∈ H, c := by simp
      _ ≤ ∑ e ∈ H, w e := Finset.sum_le_sum fun e he ↦ by
        have hnot : ¬ w e < c := (Finset.mem_filter.mp he).2
        linarith
  have hHS : ∑ e ∈ H, w e ≤ ∑ e ∈ S, w e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun e _ _ ↦ hw e
  linarith

/-! ### Minimum external incident edge weight `Y_j(a_1, ..., a_j)` -/

/-- The vertices of `Fin n` not occurring in the image of `a : Fin j ↪ Fin n`. -/
def outsideVertices {n j : ℕ} (a : Fin j ↪ Fin n) : Finset (Fin n) :=
  Finset.univ \ Finset.univ.image a

/-- Unfolding definition of `outsideVertices`. -/
lemma outsideVertices_def {n j : ℕ} (a : Fin j ↪ Fin n) :
    outsideVertices a = Finset.univ \ Finset.univ.image a := by
  rfl

/-- A vertex belongs to `outsideVertices a` if and only if it is outside the image of `a`. -/
@[simp, grind =]
theorem mem_outsideVertices {n j : ℕ} (a : Fin j ↪ Fin n) {v : Fin n} :
    v ∈ outsideVertices a ↔ ∀ i : Fin j, a i ≠ v := by
  simp [outsideVertices]

/-- There are `n - j` vertices outside the image of an embedding `a : Fin j ↪ Fin n`. -/
theorem card_outsideVertices {n j : ℕ} (a : Fin j ↪ Fin n) :
    (outsideVertices a).card = n - j := by
  rw [outsideVertices, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ a.injective, Finset.card_univ,
    Fintype.card_fin]

/-- When `j < n`, there is at least one vertex outside the image of `a : Fin j ↪ Fin n`. -/
theorem outsideVertices_nonempty {n j : ℕ} (a : Fin j ↪ Fin n) (hj2 : j < n) :
    (outsideVertices a).Nonempty := by
  rw [← Finset.card_pos, card_outsideVertices]
  omega

/-- The edge of `K_n` joining two distinct vertices `u ≠ v`. -/
private def mkCompleteEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    (⊤ : SimpleGraph (Fin n)).edgeSet :=
  ⟨s(u, v), by simp [h]⟩

/-- The finset of edges of `K_n` joining the last prefix vertex `a ⟨j - 1, _⟩` to each vertex
outside the image of `a`. -/
def outsideIncidentEdges {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) :
    Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
  (outsideVertices a).attach.image fun v ↦
    mkCompleteEdge (a ⟨j - 1, by omega⟩) v.1 ((mem_outsideVertices a).mp v.2 ⟨j - 1, by omega⟩)

/-- Unfolding definition of `outsideIncidentEdges`. -/
lemma outsideIncidentEdges_def {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) :
    outsideIncidentEdges a hj1 =
      (outsideVertices a).attach.image fun v ↦
        ⟨s(a ⟨j - 1, by omega⟩, v.1), by
          simp [(mem_outsideVertices a).mp v.2 ⟨j - 1, by omega⟩]⟩ := by
  rfl

/-- An edge belongs to `outsideIncidentEdges a hj1` if and only if it joins `a ⟨j - 1, _⟩` to a
vertex in `outsideVertices a`. -/
@[simp, grind =]
theorem mem_outsideIncidentEdges_iff {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j)
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet} :
    e ∈ outsideIncidentEdges a hj1 ↔
      ∃ v ∈ outsideVertices a, e.1 = s(a ⟨j - 1, by omega⟩, v) := by
  simp only [outsideIncidentEdges, mkCompleteEdge, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Subtype.ext_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨v, hv, he.symm⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨v, hv, he.symm⟩

/-- There are `n - j` edges joining `a ⟨j - 1, _⟩` to `outsideVertices a`. -/
theorem card_outsideIncidentEdges {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) :
    (outsideIncidentEdges a hj1).card = n - j := by
  rw [outsideIncidentEdges, Finset.card_image_of_injective]
  · rw [Finset.card_attach, card_outsideVertices]
  · intro u v huv
    apply Subtype.ext
    have hpair : s(a ⟨j - 1, by omega⟩, u.1) = s(a ⟨j - 1, by omega⟩, v.1) :=
      congrArg Subtype.val huv
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact ((mem_outsideVertices a).mp v.2 ⟨j - 1, by omega⟩ h).elim

/-- When `1 ≤ j < n`, `outsideIncidentEdges a hj1` is nonempty. -/
theorem outsideIncidentEdges_nonempty {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j)
    (hj2 : j < n) : (outsideIncidentEdges a hj1).Nonempty := by
  rw [← Finset.card_pos, card_outsideIncidentEdges]
  omega

/-- The minimum external incident edge weight `Y_j(a_1, ..., a_j)` from the last vertex of `a` to
vertices outside the image of `a`. -/
noncomputable def minWeightOutside {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) : ℝ :=
  ((outsideIncidentEdges a hj1).image w).min' ((outsideIncidentEdges_nonempty a hj1 hj2).image _)

/-- Unfolding definition of `minWeightOutside`. -/
lemma minWeightOutside_def {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    minWeightOutside a hj1 hj2 w =
      ((outsideIncidentEdges a hj1).image w).min'
        ((outsideIncidentEdges_nonempty a hj1 hj2).image _) := by
  rfl

/-- `x < minWeightOutside a hj1 hj2 w` if and only if every edge in `outsideIncidentEdges a hj1`
has weight strictly greater than `x`. -/
@[simp, grind =]
theorem lt_minWeightOutside_iff {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) {x : ℝ} :
    x < minWeightOutside a hj1 hj2 w ↔ ∀ e ∈ outsideIncidentEdges a hj1, x < w e := by
  rw [minWeightOutside, Finset.lt_min'_iff]
  constructor
  · intro h e he
    exact h (w e) (Finset.mem_image_of_mem w he)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    exact h e he

/-- `minWeightOutside a hj1 hj2 w` is at most the weight of any edge in
`outsideIncidentEdges a hj1`. -/
theorem minWeightOutside_le_of_mem {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet} (he : e ∈ outsideIncidentEdges a hj1) :
    minWeightOutside a hj1 hj2 w ≤ w e :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem w he)

/-- If all edge weights are nonnegative, then `0 ≤ minWeightOutside a hj1 hj2 w`. -/
theorem minWeightOutside_nonneg {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ minWeightOutside a hj1 hj2 w := by
  rw [minWeightOutside, Finset.le_min'_iff]
  rintro r hr
  rcases Finset.mem_image.mp hr with ⟨e, _, rfl⟩
  exact hw e

/-- If all edge weights are at most `1`, then `minWeightOutside a hj1 hj2 w ≤ 1`. -/
theorem minWeightOutside_le_one {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ} (hw : ∀ e, w e ≤ 1) :
    minWeightOutside a hj1 hj2 w ≤ 1 := by
  obtain ⟨e, he⟩ := outsideIncidentEdges_nonempty a hj1 hj2
  exact (minWeightOutside_le_of_mem a hj1 hj2 w he).trans (hw e)

/-- `minWeightOutside a hj1 hj2` is continuous in the edge weight vector. -/
theorem continuous_minWeightOutside {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n) :
    Continuous (minWeightOutside a hj1 hj2) := by
  have hfn : minWeightOutside a hj1 hj2 =
      fun w ↦ (outsideIncidentEdges a hj1).inf' (outsideIncidentEdges_nonempty a hj1 hj2) w := by
    funext w
    rw [minWeightOutside, Finset.min'_eq_inf', Finset.inf'_image]
    rfl
  rw [hfn]
  exact Continuous.finset_inf'_apply (outsideIncidentEdges_nonempty a hj1 hj2) fun e _ ↦
    continuous_apply e

/-- `minWeightOutside a hj1 hj2` is Borel measurable. -/
theorem measurable_minWeightOutside {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n) :
    Measurable (minWeightOutside a hj1 hj2) :=
  (continuous_minWeightOutside a hj1 hj2).measurable

/-- `minWeightOutside a hj1 hj2 w` depends only on the weights of edges in
`outsideIncidentEdges a hj1`. -/
theorem minWeightOutside_eq_of_eqOn {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    {w₁ w₂ : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ}
    (h : ∀ e ∈ outsideIncidentEdges a hj1, w₁ e = w₂ e) :
    minWeightOutside a hj1 hj2 w₁ = minWeightOutside a hj1 hj2 w₂ := by
  have himg : (outsideIncidentEdges a hj1).image w₁ = (outsideIncidentEdges a hj1).image w₂ :=
    Finset.image_congr h
  simp only [minWeightOutside, himg]

/-- The local version of `minWeightOutside`, defined directly on weights restricted to
`outsideIncidentEdges a hj1`. -/
noncomputable def minWeightOutsideOn {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    (u : outsideIncidentEdges a hj1 → ℝ) : ℝ :=
  (Finset.univ.image u).min' (by
    have : Nonempty (outsideIncidentEdges a hj1) :=
      (outsideIncidentEdges_nonempty a hj1 hj2).to_subtype
    exact Finset.univ_nonempty.image u)

/-- Unfolding definition of `minWeightOutsideOn`. -/
lemma minWeightOutsideOn_def {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n)
    (u : outsideIncidentEdges a hj1 → ℝ) :
    minWeightOutsideOn a hj1 hj2 u =
      (Finset.univ.image u).min' (by
        have : Nonempty (outsideIncidentEdges a hj1) :=
          (outsideIncidentEdges_nonempty a hj1 hj2).to_subtype
        exact Finset.univ_nonempty.image u) := by
  rfl

/-- `minWeightOutsideOn a hj1 hj2` is Borel measurable. -/
theorem measurable_minWeightOutsideOn {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j)
    (hj2 : j < n) : Measurable (minWeightOutsideOn a hj1 hj2) := by
  have hne : (Finset.univ : Finset (outsideIncidentEdges a hj1)).Nonempty := by
    have : Nonempty (outsideIncidentEdges a hj1) :=
      (outsideIncidentEdges_nonempty a hj1 hj2).to_subtype
    exact Finset.univ_nonempty
  have hfn : minWeightOutsideOn a hj1 hj2 = fun u ↦ Finset.univ.inf' hne u := by
    funext u
    rw [minWeightOutsideOn, Finset.min'_eq_inf', Finset.inf'_image]
    rfl
  rw [hfn]
  exact (Continuous.finset_inf'_apply hne fun e _ ↦ continuous_apply e).measurable

/-- `minWeightOutside a hj1 hj2 w` factors through restriction to `outsideIncidentEdges a hj1`. -/
theorem minWeightOutside_eq_minWeightOutsideOn {n j : ℕ} (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j)
    (hj2 : j < n) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    minWeightOutside a hj1 hj2 w = minWeightOutsideOn a hj1 hj2 (fun e ↦ w e.1) := by
  have himg : (outsideIncidentEdges a hj1).image w =
      Finset.univ.image (fun e : outsideIncidentEdges a hj1 ↦ w e.1) := by
    ext r
    simp
  simp only [minWeightOutside, minWeightOutsideOn, himg]

/-! ### Greedy spanning path and edge-disjointness -/

private lemma ne_of_notMem_of_mem {n : ℕ} {cur v : Fin n} {avail : Finset (Fin n)}
    (hnot : cur ∉ avail) (hv : v ∈ avail) : cur ≠ v :=
  fun h ↦ hnot (h ▸ hv)

/-- Given a current vertex `cur`, a finset `avail` of available vertices not containing `cur`, and
edge weights `w`, pick the smallest vertex in `avail` achieving the minimum incident edge weight
from `cur`. -/
private noncomputable def greedyNext {n : ℕ} (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    (cur : Fin n) (avail : Finset (Fin n)) (havail : avail.Nonempty)
    (hnot : cur ∉ avail) : Fin n :=
  let m : ℝ :=
    (avail.attach.image fun v ↦
      w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))).min' (havail.attach.image _)
  let mins : Finset (Fin n) :=
    (avail.attach.filter fun v ↦
      w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)) = m).image Subtype.val
  have hmins : mins.Nonempty := by
    have hmem := Finset.min'_mem
      (avail.attach.image fun v ↦ w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)))
      (havail.attach.image _)
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    exact ⟨v.1, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_attach _ v, hv⟩, rfl⟩⟩
  mins.min' hmins

private lemma greedyNext_mem {n : ℕ} (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    (cur : Fin n) (avail : Finset (Fin n)) (havail : avail.Nonempty) (hnot : cur ∉ avail) :
    greedyNext w cur avail havail hnot ∈ avail := by
  let m : ℝ :=
    (avail.attach.image fun v ↦
      w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))).min' (havail.attach.image _)
  let mins : Finset (Fin n) :=
    (avail.attach.filter fun v ↦
      w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)) = m).image Subtype.val
  have hmem : greedyNext w cur avail havail hnot ∈ mins := Finset.min'_mem mins _
  rcases Finset.mem_image.mp hmem with ⟨v, _, hveq⟩
  exact hveq ▸ v.2

private lemma greedyNext_weight_eq_min' {n : ℕ} (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    (cur : Fin n) (avail : Finset (Fin n)) (havail : avail.Nonempty) (hnot : cur ∉ avail) :
    w (mkCompleteEdge cur (greedyNext w cur avail havail hnot)
        (ne_of_notMem_of_mem hnot (greedyNext_mem w cur avail havail hnot))) =
      (avail.attach.image fun v ↦
        w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))).min'
        (havail.attach.image _) := by
  let m : ℝ :=
    (avail.attach.image fun v ↦
      w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))).min' (havail.attach.image _)
  let mins : Finset (Fin n) :=
    (avail.attach.filter fun v ↦
      w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)) = m).image Subtype.val
  have hmem : greedyNext w cur avail havail hnot ∈ mins := Finset.min'_mem mins _
  rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
  have hfeq : w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)) = m :=
    (Finset.mem_filter.mp hv).2
  convert hfeq using 2
  apply Subtype.ext
  simp [mkCompleteEdge, hveq]

private lemma greedyNext_eq_of_eq {n : ℕ} {w₁ w₂ : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ}
    (cur : Fin n) (avail : Finset (Fin n)) (havail : avail.Nonempty) (hnot : cur ∉ avail)
    (heq : ∀ v (hv : v ∈ avail),
      w₁ (mkCompleteEdge cur v (ne_of_notMem_of_mem hnot hv)) =
        w₂ (mkCompleteEdge cur v (ne_of_notMem_of_mem hnot hv))) :
    greedyNext w₁ cur avail havail hnot = greedyNext w₂ cur avail havail hnot := by
  have himg :
      (avail.attach.image fun v ↦ w₁ (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))) =
        (avail.attach.image fun v ↦
          w₂ (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))) :=
    Finset.image_congr fun v _ ↦ heq v.1 v.2
  have hfilt :
      (avail.attach.filter fun v ↦
        w₁ (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)) =
          (avail.attach.image fun v ↦
            w₁ (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))).min'
            (havail.attach.image _)) =
      (avail.attach.filter fun v ↦
        w₂ (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)) =
          (avail.attach.image fun v ↦
            w₂ (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))).min'
            (havail.attach.image _)) := by
    refine Finset.filter_congr fun v _ ↦ ?_
    rw [heq v.1 v.2]
    simp only [himg]
  simp only [greedyNext, hfilt]

private lemma measurable_greedyNext {n : ℕ} (cur : Fin n) (avail : Finset (Fin n))
    (havail : avail.Nonempty) (hnot : cur ∉ avail) :
    Measurable (fun w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ ↦
      greedyNext w cur avail havail hnot) := by
  let mFun : ((⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) → ℝ := fun w ↦
    avail.attach.inf' havail.attach fun v ↦
      w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))
  have hm_meas : Measurable mFun :=
    (Continuous.finset_inf'_apply havail.attach fun v _ ↦
      continuous_apply (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))).measurable
  have hsingle : ∀ x : Fin n, MeasurableSet {w | greedyNext w cur avail havail hnot = x} := by
    intro x
    by_cases hx : x ∈ avail
    · have hset : {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ |
          greedyNext w cur avail havail hnot = x} =
          {w | w (mkCompleteEdge cur x (ne_of_notMem_of_mem hnot hx)) = mFun w} ∩
            ⋂ (y : Fin n) (hy : y ∈ avail) (_ : y < x),
              {w | mFun w < w (mkCompleteEdge cur y (ne_of_notMem_of_mem hnot hy))} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        have hm_eq : mFun w = (avail.attach.image fun v ↦
            w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2))).min'
            (havail.attach.image _) := by
          rw [Finset.min'_eq_inf', Finset.inf'_image]
          rfl
        let mins : Finset (Fin n) :=
          (avail.attach.filter fun v ↦
            w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)) = mFun w).image Subtype.val
        have hmins_mem : ∀ z : Fin n, z ∈ mins ↔
            ∃ hz : z ∈ avail, w (mkCompleteEdge cur z (ne_of_notMem_of_mem hnot hz)) = mFun w := by
          intro z
          simp only [mins, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
            Subtype.exists]
          constructor
          · rintro ⟨y, hy, heq, rfl⟩
            exact ⟨hy, heq⟩
          · rintro ⟨hz, heq⟩
            exact ⟨z, hz, heq, rfl⟩
        have hgn_eq : greedyNext w cur avail havail hnot =
            mins.min' (by
              have hmem := Finset.min'_mem
                (avail.attach.image fun v ↦
                  w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)))
                (havail.attach.image _)
              rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
              exact ⟨v.1, (hmins_mem v.1).mpr ⟨v.2, hv.trans hm_eq.symm⟩⟩) := by
          simp only [greedyNext, mins, hm_eq]
        constructor
        · intro hgx
          have hx_in : x ∈ mins := by
            rw [← hgx, hgn_eq]
            exact Finset.min'_mem mins _
          refine ⟨((hmins_mem x).mp hx_in).2, fun y hy hyx ↦ ?_⟩
          have hge : mFun w ≤ w (mkCompleteEdge cur y (ne_of_notMem_of_mem hnot hy)) :=
            Finset.inf'_le
              (fun v ↦ w (mkCompleteEdge cur v.1 (ne_of_notMem_of_mem hnot v.2)))
              (Finset.mem_attach avail ⟨y, hy⟩)
          refine lt_of_le_of_ne hge fun heq ↦ ?_
          have hy_in : y ∈ mins := (hmins_mem y).mpr ⟨hy, heq.symm⟩
          have hle : x ≤ y := by
            rw [← hgx, hgn_eq]
            exact Finset.min'_le mins y hy_in
          exact not_lt_of_ge hle hyx
        · rintro ⟨hx_eq, hlt⟩
          rw [hgn_eq]
          apply le_antisymm
          · exact Finset.min'_le mins x ((hmins_mem x).mpr ⟨hx, hx_eq⟩)
          · rw [Finset.le_min'_iff]
            intro y hy_in
            rcases (hmins_mem y).mp hy_in with ⟨hy, hy_eq⟩
            by_contra hnotle
            have hyx : y < x := lt_of_not_ge hnotle
            have := hlt y hy hyx
            linarith
      rw [hset]
      refine MeasurableSet.inter (measurableSet_eq_fun (measurable_pi_apply _) hm_meas) ?_
      refine MeasurableSet.iInter fun y ↦ MeasurableSet.iInter fun hy ↦
        MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_lt hm_meas (measurable_pi_apply _)
    · have hset : {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ |
          greedyNext w cur avail havail hnot = x} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro heq
        exact hx (heq ▸ greedyNext_mem w cur avail havail hnot)
      rw [hset]
      exact MeasurableSet.empty
  intro s _
  have hpre : (fun w ↦ greedyNext w cur avail havail hnot) ⁻¹' s =
      ⋃ x ∈ s, {w | greedyNext w cur avail havail hnot = x} := by
    ext w
    simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ hsingle x

/-- Recursive state for the greedy spanning path: an embedding `Fin (k + 1) ↪ Fin n`. -/
private noncomputable def greedyState {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    (k : ℕ) → k < n → (Fin (k + 1) ↪ Fin n)
  | 0, _ => ⟨fun _ ↦ ⟨0, hn⟩, fun i j _ ↦ Fin.ext (by omega)⟩
  | k + 1, hk =>
    let prev : Fin (k + 1) ↪ Fin n := greedyState hn w k (by omega)
    let cur : Fin n := prev ⟨k, Nat.lt_succ_self k⟩
    let avail : Finset (Fin n) := outsideVertices prev
    have havail : avail.Nonempty := outsideVertices_nonempty prev (by omega)
    have hnot : cur ∉ avail := by
      intro hmem
      exact (mem_outsideVertices prev).mp hmem ⟨k, Nat.lt_succ_self k⟩ rfl
    let nxt : Fin n := greedyNext w cur avail havail hnot
    have hnxt_out : nxt ∈ outsideVertices prev := greedyNext_mem w cur avail havail hnot
    have hinj : Function.Injective (Fin.snoc prev nxt) := fun i j ↦ by
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hj ↦ ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hj
        exact ((mem_outsideVertices prev).mp hnxt_out j' hj.symm).elim
      · refine Fin.lastCases (fun hj ↦ ?_) (fun j' hj ↦ ?_) j
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hj
          exact ((mem_outsideVertices prev).mp hnxt_out i' hj).elim
        · simp only [Fin.snoc_castSucc] at hj
          exact congrArg Fin.castSucc (prev.injective hj)
    ⟨Fin.snoc prev nxt, hinj⟩

private lemma greedyState_castSucc {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) {k : ℕ} (hk : k + 1 < n) (i : Fin (k + 1)) :
    greedyState hn w (k + 1) hk (Fin.castSucc i) = greedyState hn w k (by omega) i := by
  rw [greedyState]
  exact @Fin.snoc_castSucc _ (fun _ ↦ Fin n) _ _ i

private lemma greedyState_last {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) {k : ℕ} (hk : k + 1 < n) :
    greedyState hn w (k + 1) hk (Fin.last (k + 1)) =
      greedyNext w (greedyState hn w k (by omega) ⟨k, Nat.lt_succ_self k⟩)
        (outsideVertices (greedyState hn w k (by omega)))
        (outsideVertices_nonempty (greedyState hn w k (by omega)) hk)
        (fun hmem ↦ (mem_outsideVertices _).mp hmem ⟨k, Nat.lt_succ_self k⟩ rfl) := by
  rw [greedyState]
  exact @Fin.snoc_last _ (fun _ ↦ Fin n) _ _

private lemma greedyState_eq_of_le {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) {k m : ℕ} (hkm : k ≤ m) (hm : m < n)
    (i : Fin (k + 1)) :
    greedyState hn w m hm (Fin.castLE (Nat.succ_le_succ hkm) i) =
      greedyState hn w k (lt_of_le_of_lt hkm hm) i := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hle : k ≤ m := Nat.le_of_lt_succ hlt
      have hcast : Fin.castLE (Nat.succ_le_succ hkm) i =
          Fin.castSucc (Fin.castLE (Nat.succ_le_succ hle) i) := rfl
      rw [hcast, greedyState_castSucc, ih hle (by omega)]

/-- The `k`-th vertex visited by the deterministic greedy spanning path starting at `0` in `K_n`.
-/
noncomputable def greedyVertex {n : ℕ} (hn : 0 < n) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    Fin n → Fin n :=
  fun k ↦ greedyState hn w (n - 1) (by omega) (k.cast (by omega))

private lemma greedyVertex_eq_greedyState {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) {k : ℕ} (hk : k < n) (i : Fin (k + 1)) :
    greedyVertex hn w ⟨i.1, by omega⟩ = greedyState hn w k hk i := by
  have h1 := greedyState_eq_of_le hn w (show k ≤ n - 1 by omega) (by omega) i
  rw [greedyVertex]
  convert h1 using 2
  exact Fin.ext rfl

/-- The greedy spanning path starts at vertex `0`. -/
@[simp, grind =]
theorem greedyVertex_zero {n : ℕ} (hn : 0 < n) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    greedyVertex hn w ⟨0, hn⟩ = ⟨0, hn⟩ := by
  rw [greedyVertex_eq_greedyState hn w hn ⟨0, Nat.zero_lt_one⟩, greedyState]
  rfl

/-- The greedy spanning path visits distinct vertices. -/
theorem greedyVertex_injective {n : ℕ} (hn : 0 < n) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    Function.Injective (greedyVertex hn w) := by
  intro i j hij
  have hcast : i.cast (by omega : n = n - 1 + 1) = j.cast (by omega : n = n - 1 + 1) :=
    (greedyState hn w (n - 1) (by omega)).injective hij
  exact Fin.ext (by simpa using congrArg Fin.val hcast)

/-- The length-`j` prefix of the greedy spanning path as an embedding `Fin j ↪ Fin n`. -/
noncomputable def greedyPrefixEmb {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) (j : ℕ) (hj : j ≤ n) : Fin j ↪ Fin n :=
  ⟨fun l ↦ greedyVertex hn w (Fin.castLE hj l),
    (greedyVertex_injective hn w).comp (Fin.castLE_injective hj)⟩

/-- Unfolding definition of `greedyPrefixEmb`. -/
lemma greedyPrefixEmb_def {n : ℕ} (hn : 0 < n) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    (j : ℕ) (hj : j ≤ n) :
    greedyPrefixEmb hn w j hj =
      ⟨fun l ↦ greedyVertex hn w (Fin.castLE hj l),
        (greedyVertex_injective hn w).comp (Fin.castLE_injective hj)⟩ := by
  rfl

/-- Evaluating `greedyPrefixEmb hn w j hj` at `l` returns the `l`-th greedy vertex. -/
@[simp, grind =]
theorem greedyPrefixEmb_apply {n : ℕ} (hn : 0 < n) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    (j : ℕ) (hj : j ≤ n) (l : Fin j) :
    greedyPrefixEmb hn w j hj l = greedyVertex hn w (Fin.castLE hj l) := by
  rfl

private lemma greedyPrefixEmb_succ_eq_greedyState {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) {k : ℕ} (hk : k < n) :
    greedyPrefixEmb hn w (k + 1) (by omega) = greedyState hn w k hk := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  exact greedyVertex_eq_greedyState hn w hk i

private lemma greedyVertex_ne_succ {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) (j : ℕ) (hj : j + 1 < n) :
    greedyVertex hn w ⟨j, by omega⟩ ≠ greedyVertex hn w ⟨j + 1, hj⟩ := by
  intro h
  have hfin : (⟨j, by omega⟩ : Fin n) = ⟨j + 1, hj⟩ := greedyVertex_injective hn w h
  have hval : j = j + 1 := Fin.mk.inj hfin
  omega

/-- The weight `Z_j` of the `j`-th edge of the greedy spanning path (between step `j` and `j + 1`).
-/
noncomputable def greedyStepWeight {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) (j : ℕ) (hj : j + 1 < n) : ℝ :=
  w (mkCompleteEdge (greedyVertex hn w ⟨j, by omega⟩) (greedyVertex hn w ⟨j + 1, hj⟩)
    (greedyVertex_ne_succ hn w j hj))

/-- Unfolding definition of `greedyStepWeight`. -/
lemma greedyStepWeight_def {n : ℕ} (hn : 0 < n) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ)
    (j : ℕ) (hj : j + 1 < n) :
    greedyStepWeight hn w j hj =
      w ⟨s(greedyVertex hn w ⟨j, by omega⟩, greedyVertex hn w ⟨j + 1, hj⟩), by
        simp [greedyVertex_ne_succ hn w j hj]⟩ := by
  rfl

/-- Conditioned on the length-`(j + 1)` prefix of the greedy path being `a`, the weight of the
`j`-th greedy step equals `minWeightOutside a (Nat.succ_pos j) hj w`. -/
theorem greedyStepWeight_eq_minWeightOutside {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) {j : ℕ} (hj : j + 1 < n)
    (a : Fin (j + 1) ↪ Fin n) (ha : greedyPrefixEmb hn w (j + 1) (by omega) = a) :
    greedyStepWeight hn w j hj = minWeightOutside a (Nat.succ_pos j) hj w := by
  have hstate : greedyState hn w j (by omega) = a := by
    rw [← greedyPrefixEmb_succ_eq_greedyState hn w (by omega), ha]
  have hvj : greedyVertex hn w ⟨j, by omega⟩ = a ⟨j, Nat.lt_succ_self j⟩ := by
    rw [← hstate]
    exact greedyVertex_eq_greedyState hn w (by omega) ⟨j, Nat.lt_succ_self j⟩
  have hvj1 : greedyVertex hn w ⟨j + 1, hj⟩ =
      greedyNext w (a ⟨j, Nat.lt_succ_self j⟩) (outsideVertices a)
        (outsideVertices_nonempty a hj)
        (fun hmem ↦ (mem_outsideVertices a).mp hmem ⟨j, Nat.lt_succ_self j⟩ rfl) := by
    have hstep := greedyVertex_eq_greedyState hn w hj (Fin.last (j + 1))
    rw [greedyState_last hn w hj] at hstep
    simpa only [Fin.val_last] using hstep.trans (by subst hstate; rfl)
  have hnot_a : a ⟨j, Nat.lt_succ_self j⟩ ∉ outsideVertices a :=
    fun hmem ↦ (mem_outsideVertices a).mp hmem ⟨j, Nat.lt_succ_self j⟩ rfl
  have hw_eq : greedyStepWeight hn w j hj =
      w (mkCompleteEdge (a ⟨j, Nat.lt_succ_self j⟩)
        (greedyNext w (a ⟨j, Nat.lt_succ_self j⟩) (outsideVertices a)
          (outsideVertices_nonempty a hj) hnot_a)
        (ne_of_notMem_of_mem hnot_a (greedyNext_mem w (a ⟨j, Nat.lt_succ_self j⟩)
          (outsideVertices a) (outsideVertices_nonempty a hj) hnot_a))) := by
    rw [greedyStepWeight]
    congr 1
    apply Subtype.ext
    simp [mkCompleteEdge, hvj, hvj1]
  rw [hw_eq, greedyNext_weight_eq_min' w]
  have himg : ((outsideVertices a).attach.image fun v ↦
        w (mkCompleteEdge (a ⟨j, Nat.lt_succ_self j⟩) v.1 (ne_of_notMem_of_mem hnot_a v.2))) =
      (outsideIncidentEdges a (Nat.succ_pos j)).image w := by
    rw [outsideIncidentEdges, Finset.image_image]
    rfl
  simp only [minWeightOutside, himg]

/-- The greedy spanning path is a spanning tree of `K_n`, so `minWeightTree n τ w` is at most the
sum of its `n - 1` step weights. -/
theorem minWeightTree_le_sum_greedyStepWeight {n τ : ℕ} (hn : 0 < n) (hτ : τ ≤ n - 1)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    minWeightTree n τ w ≤
      ∑ j : Fin (n - 1), greedyStepWeight hn w j.1 (by omega) := by
  classical
  let ePerm : Fin n ≃ Fin n :=
    Equiv.ofBijective (greedyVertex hn w)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨greedyVertex_injective hn w, rfl⟩)
  let H : SimpleGraph (Fin n) := (pathGraph n).map ePerm
  let T : (⊤ : SimpleGraph (Fin n)).Subgraph :=
    (⊤ : SimpleGraph (Fin n)).toSubgraph H le_top
  have hIso : pathGraph n ≃g H := Iso.map ePerm (pathGraph n)
  have htree : T.coe.IsTree :=
    (toSubgraphCoeIso H).isTree_iff.mpr (hIso.isTree_iff.mp (isTree_pathGraph.mpr (by omega)))
  have hcard : T.edgeSet.ncard = n - 1 := by
    have h1 := htree.ncard_edgeSet_add_one
    have h2 : Nat.card T.verts = n := by
      simp [T, toSubgraph]
    rw [ncard_edgeSet_coe_eq T, h2] at h1
    omega
  have hle : minWeightTree n τ w ≤ treeWeight w T :=
    minWeightTree_le_treeWeight htree (by omega)
  let edgeOf : Fin (n - 1) → (⊤ : SimpleGraph (Fin n)).edgeSet := fun j ↦
    mkCompleteEdge (greedyVertex hn w ⟨j.1, by omega⟩) (greedyVertex hn w ⟨j.1 + 1, by omega⟩)
      (greedyVertex_ne_succ hn w j.1 (by omega))
  have hedge_inj : Function.Injective edgeOf := by
    intro i j hij
    have hpair : s(greedyVertex hn w ⟨i.1, by omega⟩, greedyVertex hn w ⟨i.1 + 1, by omega⟩) =
        s(greedyVertex hn w ⟨j.1, by omega⟩, greedyVertex hn w ⟨j.1 + 1, by omega⟩) :=
      congrArg Subtype.val hij
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (Fin.mk.inj (greedyVertex_injective hn w h1))
    · have hv1 : i.1 = j.1 + 1 := Fin.mk.inj (greedyVertex_injective hn w h1)
      have hv2 : i.1 + 1 = j.1 := Fin.mk.inj (greedyVertex_injective hn w h2)
      omega
  have hS : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
      e ∈ Finset.univ.image edgeOf ↔ e.1 ∈ T.edgeSet := by
    intro e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := by simpa [mem_edgeSet] using he
      have hrhs : s(u, v) ∈ T.edgeSet ↔
          u ≠ v ∧ ∃ a b : Fin n, (pathGraph n).Adj a b ∧
            greedyVertex hn w a = u ∧ greedyVertex hn w b = v := by
        rw [Subgraph.mem_edgeSet]
        change ((⊤ : SimpleGraph (Fin n)).toSubgraph H le_top).Adj u v ↔ _
        rw [toSubgraph_adj]
        change ((pathGraph n).map ePerm).Adj u v ↔ _
        rw [map_adj']
        rfl
      rw [hrhs]
      simp only [Subtype.ext_iff, edgeOf, mkCompleteEdge]
      constructor
      · rintro ⟨j, hj⟩
        rw [Sym2.eq_iff] at hj
        rcases hj with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · refine ⟨hne, ⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩, ?_, hu, hv⟩
          exact pathGraph_adj.mpr (Or.inl rfl)
        · refine ⟨hne, ⟨j.1 + 1, by omega⟩, ⟨j.1, by omega⟩, ?_, hu, hv⟩
          exact pathGraph_adj.mpr (Or.inr rfl)
      · rintro ⟨_, a, b, hab, rfl, rfl⟩
        rw [pathGraph_adj] at hab
        rcases hab with hab | hab
        · have ha : a.1 < n - 1 := Nat.lt_sub_of_add_lt (hab.symm ▸ b.2)
          refine ⟨⟨a.1, ha⟩, ?_⟩
          apply Sym2.eq_iff.mpr
          left
          refine ⟨rfl, ?_⟩
          congr 1
          exact Fin.ext hab
        · have hb : b.1 < n - 1 := Nat.lt_sub_of_add_lt (hab.symm ▸ a.2)
          refine ⟨⟨b.1, hb⟩, ?_⟩
          apply Sym2.eq_iff.mpr
          right
          refine ⟨rfl, ?_⟩
          congr 1
          exact Fin.ext hab
  have hwt : treeWeight w T = ∑ j : Fin (n - 1), greedyStepWeight hn w j.1 (by omega) := by
    rw [treeWeight_eq_sum_of_iff w hS, Finset.sum_image (fun i _ j _ h ↦ hedge_inj h)]
    rfl
  rwa [hwt] at hle

/-- Each vertex of the greedy spanning path is a measurable function of the edge weights. -/
private lemma measurable_greedyState {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) :
    ∀ i : Fin (k + 1), Measurable (fun w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ ↦
      greedyState hn w k hk i) := by
  induction k with
  | zero =>
    intro i
    simp [greedyState]
  | succ k ih =>
    have hprev : ∀ a : Fin (k + 1) ↪ Fin n,
        MeasurableSet {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ |
          greedyState hn w k (by omega) = a} := by
      intro a
      have hset : {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ |
          greedyState hn w k (by omega) = a} =
          ⋂ l : Fin (k + 1), {w | greedyState hn w k (by omega) l = a l} := by
        ext w
        simp [DFunLike.ext_iff]
      rw [hset]
      exact MeasurableSet.iInter fun l ↦
        measurableSet_eq_fun (ih (by omega) l) measurable_const
    intro i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hsingle : ∀ x : Fin n,
          MeasurableSet {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ |
            greedyState hn w (k + 1) hk (Fin.last (k + 1)) = x} := by
        intro x
        have hset : {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ |
            greedyState hn w (k + 1) hk (Fin.last (k + 1)) = x} =
            ⋃ a : Fin (k + 1) ↪ Fin n,
              {w | greedyState hn w k (by omega) = a} ∩
                {w | greedyNext w (a ⟨k, Nat.lt_succ_self k⟩) (outsideVertices a)
                  (outsideVertices_nonempty a hk)
                  (fun hmem ↦
                    (mem_outsideVertices a).mp hmem ⟨k, Nat.lt_succ_self k⟩ rfl) = x} := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · intro hx
            refine ⟨greedyState hn w k (by omega), rfl, ?_⟩
            simpa [greedyState_last] using hx
          · rintro ⟨a, rfl, hx⟩
            simpa [greedyState_last] using hx
        rw [hset]
        refine MeasurableSet.iUnion fun a ↦ MeasurableSet.inter (hprev a) ?_
        exact measurableSet_eq_fun (measurable_greedyNext _ _ _ _) measurable_const
      intro s _
      have hpre : (fun w ↦ greedyState hn w (k + 1) hk (Fin.last (k + 1))) ⁻¹' s =
          ⋃ x ∈ s, {w | greedyState hn w (k + 1) hk (Fin.last (k + 1)) = x} := by
        ext w; simp
      rw [hpre]
      exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ hsingle x
    · simpa [greedyState_castSucc] using ih (by omega) i'

/-- Each vertex `greedyVertex hn w k` is a measurable function of the edge weights `w`. -/
theorem measurable_greedyVertex {n : ℕ} (hn : 0 < n) (k : Fin n) :
    Measurable (fun w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ ↦ greedyVertex hn w k) :=
  measurable_greedyState hn (n - 1) (by omega) (k.cast (by omega))

/-- Each step weight `greedyStepWeight hn w j hj` is a measurable function of the edge weights `w`.
-/
theorem measurable_greedyStepWeight {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j + 1 < n) :
    Measurable (fun w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ ↦
      greedyStepWeight hn w j hj) := by
  let stepEdge : ((⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) → (⊤ : SimpleGraph (Fin n)).edgeSet :=
    fun w ↦ mkCompleteEdge (greedyVertex hn w ⟨j, by omega⟩) (greedyVertex hn w ⟨j + 1, hj⟩)
      (greedyVertex_ne_succ hn w j hj)
  have hsingle : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
      MeasurableSet {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ | stepEdge w = e} := by
    intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hset : {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ | stepEdge w = ⟨s(u, v), he⟩} =
          ({w | greedyVertex hn w ⟨j, by omega⟩ = u} ∩
            {w | greedyVertex hn w ⟨j + 1, hj⟩ = v}) ∪
          ({w | greedyVertex hn w ⟨j, by omega⟩ = v} ∩
            {w | greedyVertex hn w ⟨j + 1, hj⟩ = u}) := by
        ext w
        simp [stepEdge, mkCompleteEdge, Subtype.ext_iff]
      rw [hset]
      exact MeasurableSet.union
        (MeasurableSet.inter
          (measurableSet_eq_fun (measurable_greedyVertex hn _) measurable_const)
          (measurableSet_eq_fun (measurable_greedyVertex hn _) measurable_const))
        (MeasurableSet.inter
          (measurableSet_eq_fun (measurable_greedyVertex hn _) measurable_const)
          (measurableSet_eq_fun (measurable_greedyVertex hn _) measurable_const))
  intro s hs
  have hpre : (fun w ↦ greedyStepWeight hn w j hj) ⁻¹' s =
      ⋃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, {w | stepEdge w = e} ∩ {w | w e ∈ s} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    change w (stepEdge w) ∈ s ↔ _
    exact ⟨fun h ↦ ⟨stepEdge w, rfl, h⟩, fun ⟨_, he, hwe⟩ ↦ he.symm ▸ hwe⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun e ↦ MeasurableSet.inter (hsingle e) (measurable_pi_apply e hs)

/-- The finset of edges of `K_n` having at least one endpoint among the first `j` vertices
`a 0, ..., a (j - 1)` of an embedding `a : Fin (j + 1) ↪ Fin n`. -/
def prefixEdges {n j : ℕ} (a : Fin (j + 1) ↪ Fin n) :
    Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
  Finset.univ.filter fun e ↦ ∃ l : Fin j, a (Fin.castSucc l) ∈ e.1

/-- Unfolding definition of `prefixEdges`. -/
lemma prefixEdges_def {n j : ℕ} (a : Fin (j + 1) ↪ Fin n) :
    prefixEdges a = Finset.univ.filter fun e ↦ ∃ l : Fin j, a (Fin.castSucc l) ∈ e.1 := by
  rfl

/-- An edge belongs to `prefixEdges a` if and only if it is incident to one of the first `j`
vertices `a 0, ..., a (j - 1)`. -/
@[simp, grind =]
theorem mem_prefixEdges_iff {n j : ℕ} (a : Fin (j + 1) ↪ Fin n)
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet} :
    e ∈ prefixEdges a ↔ ∃ l : Fin j, a (Fin.castSucc l) ∈ e.1 := by
  simp [prefixEdges]

/-- The edges incident to `{a 0, ..., a (j - 1)}` are disjoint from the external edges incident
to `a j`. -/
theorem disjoint_prefixEdges_outsideIncidentEdges {n j : ℕ} (a : Fin (j + 1) ↪ Fin n) :
    Disjoint (prefixEdges a) (outsideIncidentEdges a (Nat.succ_pos j)) := by
  rw [Finset.disjoint_left]
  intro e hpre hout
  rcases (mem_prefixEdges_iff a).mp hpre with ⟨l, hl⟩
  rcases (mem_outsideIncidentEdges_iff a (Nat.succ_pos j)).mp hout with ⟨v, hv, he⟩
  rw [he, Sym2.mem_iff] at hl
  rcases hl with h1 | h2
  · have hidx := a.injective h1
    have hval : l.1 = j := congrArg Fin.val hidx
    omega
  · exact (mem_outsideVertices a).mp hv (Fin.castSucc l) h2

private lemma greedyState_eq_of_eq_on_prefix {n : ℕ} (hn : 0 < n)
    {w₁ w₂ : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ} {j : ℕ} (hj : j + 1 < n)
    (a : Fin (j + 1) ↪ Fin n)
    (heq : ∀ e ∈ prefixEdges a, w₁ e = w₂ e)
    (h1 : greedyState hn w₁ j (by omega) = a) :
    greedyState hn w₂ j (by omega) = a := by
  have hsub : ∀ k (hk : k ≤ j),
      ∀ i : Fin (k + 1), greedyState hn w₂ k (by omega) i =
        a (Fin.castLE (Nat.succ_le_succ hk) i) := by
    intro k hk
    induction k with
    | zero =>
      intro i
      have h0 : greedyState hn w₁ 0 (by omega) i = a (Fin.castLE (Nat.succ_le_succ hk) i) := by
        rw [← h1]
        exact (greedyState_eq_of_le hn w₁ hk (by omega) i).symm
      simpa [greedyState] using h0
    | succ k ih =>
      have hk' : k ≤ j := by omega
      have hprev2 : greedyState hn w₂ k (by omega) =
          greedyState hn w₁ k (by omega) := by
        refine DFunLike.ext _ _ fun i ↦ ?_
        rw [ih hk' i, ← h1]
        exact greedyState_eq_of_le hn w₁ hk' (by omega) i
      have hprev_a : ∀ i : Fin (k + 1), greedyState hn w₁ k (by omega) i =
          a (Fin.castLE (Nat.succ_le_succ hk') i) := by
        intro i
        rw [← h1]
        exact (greedyState_eq_of_le hn w₁ hk' (by omega) i).symm
      intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · have hnext1 : greedyState hn w₁ (k + 1) (by omega) (Fin.last (k + 1)) =
            a (Fin.castLE (Nat.succ_le_succ hk) (Fin.last (k + 1))) := by
          rw [← h1]
          exact (greedyState_eq_of_le hn w₁ hk (by omega) (Fin.last (k + 1))).symm
        rw [← hnext1, greedyState_last, greedyState_last]
        let stepFn : (Fin (k + 1) ↪ Fin n) → Fin n := fun g ↦
          greedyNext w₂ (g ⟨k, Nat.lt_succ_self k⟩) (outsideVertices g)
            (outsideVertices_nonempty g (by omega))
            (fun hmem ↦ (mem_outsideVertices g).mp hmem ⟨k, Nat.lt_succ_self k⟩ rfl)
        have hstep2' : stepFn (greedyState hn w₂ k (by omega)) =
            stepFn (greedyState hn w₁ k (by omega)) :=
          congrArg stepFn hprev2
        dsimp only [stepFn] at hstep2'
        rw [hstep2']
        refine (greedyNext_eq_of_eq _ _ _ _ fun v hv ↦ ?_).symm
        apply heq
        rw [mem_prefixEdges_iff]
        refine ⟨⟨k, by omega⟩, ?_⟩
        have hcur : a (Fin.castSucc ⟨k, by omega⟩) =
            greedyState hn w₁ k (by omega) ⟨k, Nat.lt_succ_self k⟩ := by
          rw [hprev_a ⟨k, Nat.lt_succ_self k⟩]
          rfl
        rw [hcur]
        simp [mkCompleteEdge]
      · rw [greedyState_castSucc]
        exact ih hk' i'
  refine DFunLike.ext _ _ fun i ↦ ?_
  simpa using hsub j le_rfl i

/-- The prefix event `{greedyPrefixEmb hn w (j + 1) _ = a}` and the first `j` greedy step weights
depend only on the weights of edges in `prefixEdges a`. -/
theorem greedyPrefix_depends_on_prefixEdges {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j + 1 < n)
    (a : Fin (j + 1) ↪ Fin n) {w₁ w₂ : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ}
    (heq : ∀ e ∈ prefixEdges a, w₁ e = w₂ e) :
    (greedyPrefixEmb hn w₁ (j + 1) (by omega) = a ↔
      greedyPrefixEmb hn w₂ (j + 1) (by omega) = a) ∧
    (greedyPrefixEmb hn w₁ (j + 1) (by omega) = a →
      ∀ l : Fin j,
        greedyStepWeight hn w₁ l.1 (by omega) = greedyStepWeight hn w₂ l.1 (by omega)) := by
  have hiff : greedyPrefixEmb hn w₁ (j + 1) (by omega) = a ↔
      greedyPrefixEmb hn w₂ (j + 1) (by omega) = a := by
    rw [greedyPrefixEmb_succ_eq_greedyState hn w₁ (by omega),
      greedyPrefixEmb_succ_eq_greedyState hn w₂ (by omega)]
    exact ⟨greedyState_eq_of_eq_on_prefix hn hj a heq,
      greedyState_eq_of_eq_on_prefix hn hj a fun e he ↦ (heq e he).symm⟩
  refine ⟨hiff, fun h1 l ↦ ?_⟩
  have h2 : greedyPrefixEmb hn w₂ (j + 1) (by omega) = a := hiff.mp h1
  have hv1 : ∀ i : Fin (j + 1), greedyVertex hn w₁ (Fin.castLE (by omega) i) = a i := fun i ↦ by
    simpa [greedyPrefixEmb_apply] using DFunLike.congr_fun h1 i
  have hv2 : ∀ i : Fin (j + 1), greedyVertex hn w₂ (Fin.castLE (by omega) i) = a i := fun i ↦ by
    simpa [greedyPrefixEmb_apply] using DFunLike.congr_fun h2 i
  have hvl1 : greedyVertex hn w₁ ⟨l.1, by omega⟩ = a (Fin.castSucc l) := hv1 (Fin.castSucc l)
  have hvl2 : greedyVertex hn w₂ ⟨l.1, by omega⟩ = a (Fin.castSucc l) := hv2 (Fin.castSucc l)
  have hvs1 : greedyVertex hn w₁ ⟨l.1 + 1, by omega⟩ = a l.succ := hv1 l.succ
  have hvs2 : greedyVertex hn w₂ ⟨l.1 + 1, by omega⟩ = a l.succ := hv2 l.succ
  have hedge :
      mkCompleteEdge (greedyVertex hn w₁ ⟨l.1, by omega⟩) (greedyVertex hn w₁ ⟨l.1 + 1, by omega⟩)
        (greedyVertex_ne_succ hn w₁ l.1 (by omega)) =
      mkCompleteEdge (greedyVertex hn w₂ ⟨l.1, by omega⟩) (greedyVertex hn w₂ ⟨l.1 + 1, by omega⟩)
        (greedyVertex_ne_succ hn w₂ l.1 (by omega)) := by
    apply Subtype.ext
    simp [mkCompleteEdge, hvl1, hvl2, hvs1, hvs2]
  rw [greedyStepWeight, greedyStepWeight, ← hedge]
  apply heq
  rw [mem_prefixEdges_iff]
  refine ⟨l, ?_⟩
  simp [mkCompleteEdge, hvl1]

/-- Extending a weight assignment `u` on `prefixEdges a` by `0` outside `prefixEdges a`. -/
private def extendPrefixWeights {n j : ℕ} (a : Fin (j + 1) ↪ Fin n)
    (u : prefixEdges a → ℝ) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) : ℝ :=
  if h : e ∈ prefixEdges a then u ⟨e, h⟩ else 0

private lemma measurable_extendPrefixWeights {n j : ℕ} (a : Fin (j + 1) ↪ Fin n) :
    Measurable (extendPrefixWeights a) := by
  refine .of_eval fun e ↦ ?_
  by_cases h : e ∈ prefixEdges a
  · simp only [extendPrefixWeights, h, ↓reduceDIte]
    exact measurable_pi_apply (⟨e, h⟩ : prefixEdges a)
  · simp only [extendPrefixWeights, h, ↓reduceDIte]
    exact measurable_const

/-- The local prefix factor `exp(s * ∑_{l < j} Z_l) * 1_{prefix = a}` viewed as a function of the
weights on `prefixEdges a` alone. -/
noncomputable def greedyPrefixFactor {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j + 1 < n)
    (a : Fin (j + 1) ↪ Fin n) (s : ℝ) (u : prefixEdges a → ℝ) : ℝ :=
  let w := extendPrefixWeights a u
  if greedyPrefixEmb hn w (j + 1) (by omega) = a then
    Real.exp (s * ∑ l : Fin j, greedyStepWeight hn w l.1 (by omega))
  else 0

/-- `greedyPrefixFactor hn j hj a s` is Borel measurable on `prefixEdges a → ℝ`. -/
theorem measurable_greedyPrefixFactor {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j + 1 < n)
    (a : Fin (j + 1) ↪ Fin n) (s : ℝ) :
    Measurable (greedyPrefixFactor hn j hj a s) := by
  have hext : Measurable (extendPrefixWeights a) := measurable_extendPrefixWeights a
  have hcond : MeasurableSet {u : prefixEdges a → ℝ |
      greedyPrefixEmb hn (extendPrefixWeights a u) (j + 1) (by omega) = a} := by
    have hset : {u : prefixEdges a → ℝ |
        greedyPrefixEmb hn (extendPrefixWeights a u) (j + 1) (by omega) = a} =
        ⋂ l : Fin (j + 1),
          {u | greedyVertex hn (extendPrefixWeights a u) (Fin.castLE (by omega) l) = a l} := by
      ext u
      simp [DFunLike.ext_iff, greedyPrefixEmb_apply]
    rw [hset]
    exact MeasurableSet.iInter fun l ↦
      measurableSet_eq_fun ((measurable_greedyVertex hn _).comp hext) measurable_const
  have hexp : Measurable fun u : prefixEdges a → ℝ ↦
      Real.exp (s * ∑ l : Fin j, greedyStepWeight hn (extendPrefixWeights a u) l.1 (by omega)) := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      (measurable_greedyStepWeight hn l.1 (by omega)).comp hext
  exact Measurable.ite hcond hexp measurable_const

/-- Evaluating `greedyPrefixFactor` on the restriction of `w` to `prefixEdges a` recovers the
indicator-weighted exponential sum of the first `j` greedy step weights. -/
theorem greedyPrefixFactor_eq {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j + 1 < n)
    (a : Fin (j + 1) ↪ Fin n) (s : ℝ) (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    greedyPrefixFactor hn j hj a s (fun e ↦ w e.1) =
      if greedyPrefixEmb hn w (j + 1) (by omega) = a then
        Real.exp (s * ∑ l : Fin j, greedyStepWeight hn w l.1 (by omega))
      else 0 := by
  have heq : ∀ e ∈ prefixEdges a, extendPrefixWeights a (fun x ↦ w x.1) e = w e := by
    intro e he
    simp [extendPrefixWeights, he]
  have hdep := greedyPrefix_depends_on_prefixEdges hn hj a heq
  rw [greedyPrefixFactor]
  by_cases h : greedyPrefixEmb hn w (j + 1) (by omega) = a
  · have h' : greedyPrefixEmb hn (extendPrefixWeights a fun x ↦ w x.1) (j + 1) (by omega) = a :=
      hdep.1.mpr h
    rw [ite_eq_left h', ite_eq_left h]
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ hdep.2 h' l
  · have h' : ¬ greedyPrefixEmb hn (extendPrefixWeights a fun x ↦ w x.1) (j + 1) (by omega) = a :=
      mt hdep.1.mp h
    rw [ite_eq_right h', ite_eq_right h]

end Papers.arxiv_2301_04800
