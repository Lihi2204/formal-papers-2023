module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fabian, Patrick Morris, Tibor Szabó,
   "Slow graph bootstrap percolation II: Accelerating properties", arXiv:2311.18786,
   https://arxiv.org/abs/2311.18786. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Conjectures
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2311_18786.ConnectivityUpperBound

import Papers.arxiv_2311_18786.CompleteBipartite
import Papers.arxiv_2311_18786.Examples
import Papers.arxiv_2311_18786.MinTwoMaxThree
import Papers.arxiv_2311_18786.Trees

/-!
# Main Asymptotic Theorems, Examples, and Conjecture Consequences

This module assembles the paper-level `Θ(n)` running-time characterizations, the `K_5^-`
low-connectivity example, the tree/treewidth consequences and `M^*(t)` extremal limsup estimates,
and the sharpness counterexamples for Claim `clm:growing_complete_bipartite_graph` in
$H$-bootstrap percolation:

1. **Exact linear running time `Θ(n)`**:
   - `SimpleGraph.isTheta_maxBootstrapTime_completeBipartiteGraph_two`: for `s ≥ 3`,
     `M_{K_{2, s}}(n) = Θ(n)`.
   - `SimpleGraph.isTheta_maxBootstrapTime_gluedCliquesGraph`: for `k ≥ 3`,
     `M_{H'_k}(n) = Θ(n)`.
   - `SimpleGraph.k5MinusEdge`, `SimpleGraph.isBigO_maxBootstrapTime_k5_minus_edge`, and
     `SimpleGraph.isTheta_maxBootstrapTime_k5_minus_edge`: `K_5^-` (`K_5` minus one edge) is
     self-percolating, has an edge whose deletion drops vertex connectivity to `≤ 2`, and satisfies
     `M_{K_5^-}(n) = Θ(n)`.
2. **Tree asymptotic consequences and `M^*(t)`**:
   - `SimpleGraph.isBigO_maxBootstrapTime_tree_one` and
     `SimpleGraph.isBigO_maxBootstrapTime_tree_id`: every finite tree `T` satisfies `M_T(n) = O(1)`
     (and hence `O(n)`).
   - `SimpleGraph.maxTreeBootstrapLimsup`:
     `M^*(t) := sup { limsup_{n → ∞} M_T(n) | T tree on Fin t }`, together with the lower bound
     `t - 1 ≤ M^*(t)` (`SimpleGraph.sub_one_le_maxTreeBootstrapLimsup`), the quadratic upper bound
     `M^*(t) ≤ (1 / 8) * (t^2 + 6 t + 60)` (`SimpleGraph.maxTreeBootstrapLimsup_le`), and the
     conditional equality `M^*(t) = t - 1` under `SimpleGraph.TreeBootstrapLinearConjecture`
     (`SimpleGraph.TreeBootstrapLinearConjecture.maxTreeBootstrapLimsup_eq`).
3. **Treewidth-two connection**:
   - `SimpleGraph.treewidth_completeBipartiteGraph_two` proves
     `(completeBipartiteGraph (Fin 2) (Fin s)).treewidth = 2` for `s ≥ 2`, showing that the
     `Θ(n)` family `K_{2, s}` (`s ≥ 3`) matches the linear bound of
     `SimpleGraph.TreewidthTwoBootstrapLinearConjecture`.
4. **Sharpness counterexamples for `clm:growing_complete_bipartite_graph`**:
   - `SimpleGraph.exists_growing_complete_bipartite_sharpness_minDegree_zero`,
     `SimpleGraph.exists_growing_complete_bipartite_sharpness_not_isBipartite`, and
     `SimpleGraph.exists_growing_complete_bipartite_sharpness_not_initComplete` exhibit finite
     bipartite host graphs satisfying every remaining hypothesis of Claim
     `clm:growing_complete_bipartite_graph` whose bootstrap iterate fails to become complete
     between the partite sets when `1 ≤ H.minDegree`, `H.IsBipartite`, or initial completeness
     between the first two `r`-vertex blocks is omitted.

## Main declarations

- `SimpleGraph.isTheta_maxBootstrapTime_completeBipartiteGraph_two`
- `SimpleGraph.isTheta_maxBootstrapTime_gluedCliquesGraph`
- `SimpleGraph.k5MinusEdge`, `SimpleGraph.k5MinusEdge_def`, `SimpleGraph.k5MinusEdge_adj`,
  `SimpleGraph.k5MinusEdge_connected`, `SimpleGraph.k5MinusEdge_minDegree`,
  `SimpleGraph.k5MinusEdge_maxDegree`, `SimpleGraph.k5MinusEdge_bootstrapClosure_eq_top`,
  `SimpleGraph.k5MinusEdge_deleteEdge_vertexConnectivity_le_two`,
  `SimpleGraph.isBigO_maxBootstrapTime_k5_minus_edge`,
  `SimpleGraph.isTheta_maxBootstrapTime_k5_minus_edge`
- `SimpleGraph.isBigO_maxBootstrapTime_tree_one`, `SimpleGraph.isBigO_maxBootstrapTime_tree_id`
- `SimpleGraph.maxTreeBootstrapLimsup`, `SimpleGraph.maxTreeBootstrapLimsup_def`,
  `SimpleGraph.sub_one_le_maxTreeBootstrapLimsup`, `SimpleGraph.maxTreeBootstrapLimsup_le`,
  `SimpleGraph.TreeBootstrapLinearConjecture.maxTreeBootstrapLimsup_eq`
- `SimpleGraph.treewidth_completeBipartiteGraph_two`
- `SimpleGraph.exists_growing_complete_bipartite_sharpness_minDegree_zero`,
  `SimpleGraph.exists_growing_complete_bipartite_sharpness_not_isBipartite`,
  `SimpleGraph.exists_growing_complete_bipartite_sharpness_not_initComplete`

## Source correspondence

Corresponds to `Paper_II.tex`:
- Proposition `prop:k2s_upper`: `SimpleGraph.isTheta_maxBootstrapTime_completeBipartiteGraph_two`.
- Section `sec:connect` remark on `K_5^-`: `SimpleGraph.k5MinusEdge`,
  `SimpleGraph.isBigO_maxBootstrapTime_k5_minus_edge`,
  `SimpleGraph.isTheta_maxBootstrapTime_k5_minus_edge`.
- Example `ex:H'k`: `SimpleGraph.isTheta_maxBootstrapTime_gluedCliquesGraph`.
- Claim `clm:growing_complete_bipartite_graph` erratum sharpness witnesses:
  `SimpleGraph.exists_growing_complete_bipartite_sharpness_minDegree_zero`,
  `SimpleGraph.exists_growing_complete_bipartite_sharpness_not_isBipartite`,
  `SimpleGraph.exists_growing_complete_bipartite_sharpness_not_initComplete`.
- Section `sec:conclude` Question `q:tree`, Example `ex:star`, and Conjecture `conj:tree`:
  `SimpleGraph.maxTreeBootstrapLimsup`, `SimpleGraph.sub_one_le_maxTreeBootstrapLimsup`,
  `SimpleGraph.maxTreeBootstrapLimsup_le`,
  `SimpleGraph.TreeBootstrapLinearConjecture.maxTreeBootstrapLimsup_eq`.
- Section `sec:tree-width` and Conjecture `conj:tw`:
  `SimpleGraph.isBigO_maxBootstrapTime_tree_one`, `SimpleGraph.isBigO_maxBootstrapTime_tree_id`,
  `SimpleGraph.treewidth_completeBipartiteGraph_two`.

## Formalization Notes

- Claim `clm:growing_complete_bipartite_graph` (`Paper_II.tex:876-882`) omits `1 ≤ H.minDegree`,
  `H.IsBipartite`, and initial completeness between `{v_1..v_r}` and `{v_{r+1}..v_{2r}}`; the
  sharpness witnesses in Section 5 establish that dropping any one of these three hypotheses
  falsifies the conclusion even on bipartite hosts `G`.
-/

@[expose] public section

open Filter

namespace SimpleGraph

/-! ### 1. Exact Linear Running Time for `K_{2, s}` and `H'_k` -/

section LinearThetaFamilies

/-- For every `s ≥ 3`, the complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin s)` has
extremal bootstrap running time `Θ(n)`. -/
theorem isTheta_maxBootstrapTime_completeBipartiteGraph_two {s : ℕ} (hs : 3 ≤ s) :
    (fun n : ℕ ↦ (maxBootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) n : ℝ))
      =Θ[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := by
  classical
  exact ⟨isBigO_maxBootstrapTime_completeBipartiteGraph_two s,
    isBigO_id_maxBootstrapTime_of_minDegree_two_maxDegree_three
      (completeBipartiteGraph_two_connected (by omega : 1 ≤ s))
      (by rw [completeBipartiteGraph_two_minDegree (by omega : 2 ≤ s)])
      (by rw [completeBipartiteGraph_two_maxDegree (by omega : 2 ≤ s)]; exact hs)⟩

/-- For every `k ≥ 3`, the glued-clique graph `gluedCliquesGraph k` has extremal bootstrap running
time `Θ(n)`. -/
theorem isTheta_maxBootstrapTime_gluedCliquesGraph {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (maxBootstrapTime (gluedCliquesGraph k) n : ℝ))
      =Θ[Filter.atTop] fun n : ℕ ↦ (n : ℝ) :=
  ⟨isBigO_maxBootstrapTime_gluedCliquesGraph hk,
    isBigO_id_maxBootstrapTime_of_minDegree_two_maxDegree_three
      (gluedCliquesGraph_connected hk)
      (gluedCliquesGraph_two_le_minDegree hk)
      (gluedCliquesGraph_three_le_maxDegree hk)⟩

end LinearThetaFamilies

/-! ### 2. The `K_5^-` Low-Connectivity Example -/

section K5MinusEdge

/-- The graph `K_5^-` obtained from the complete graph on `Fin 5` by deleting the edge `{0, 1}`. -/
def k5MinusEdge : SimpleGraph (Fin 5) :=
  (completeGraph (Fin 5)).deleteEdges {s((0 : Fin 5), 1)}

/-- Definitional expansion of `SimpleGraph.k5MinusEdge`. -/
lemma k5MinusEdge_def :
    k5MinusEdge = (completeGraph (Fin 5)).deleteEdges {s((0 : Fin 5), 1)} := rfl

/-- Adjacency characterization of `SimpleGraph.k5MinusEdge`. -/
@[simp, grind =]
theorem k5MinusEdge_adj {u v : Fin 5} :
    k5MinusEdge.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s((0 : Fin 5), 1) := by
  simp [k5MinusEdge_def]

/-- Decidability of adjacency for `SimpleGraph.k5MinusEdge`. -/
instance instDecidableRelK5MinusEdgeAdj : DecidableRel k5MinusEdge.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ s(u, v) ≠ s((0 : Fin 5), 1)) k5MinusEdge_adj.symm

/-- `SimpleGraph.k5MinusEdge` is connected (vertex `2` is adjacent to every other vertex). -/
theorem k5MinusEdge_connected : k5MinusEdge.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨(2 : Fin 5), fun v ↦ ?_⟩
  by_cases hv : v = 2
  · exact hv ▸ .rfl
  · exact (Adj.reachable (k5MinusEdge_adj.mpr ⟨Ne.symm hv, by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)⟩))

private lemma k5MinusEdge_degree (v : Fin 5) :
    k5MinusEdge.degree v = if v = 0 ∨ v = 1 then 3 else 4 := by
  fin_cases v <;> decide

/-- The minimum degree of `SimpleGraph.k5MinusEdge` equals `3`. -/
theorem k5MinusEdge_minDegree : k5MinusEdge.minDegree = 3 := by
  refine le_antisymm ((k5MinusEdge.minDegree_le_degree 0).trans_eq (by simp [k5MinusEdge_degree]))
    ?_
  obtain ⟨v, hv⟩ := k5MinusEdge.exists_minimal_degree_vertex
  rw [hv, k5MinusEdge_degree]; split_ifs <;> omega

/-- The maximum degree of `SimpleGraph.k5MinusEdge` equals `4`. -/
theorem k5MinusEdge_maxDegree : k5MinusEdge.maxDegree = 4 := by
  refine le_antisymm ?_
    ((by simp [k5MinusEdge_degree] : 4 = k5MinusEdge.degree 2).trans_le
      (k5MinusEdge.degree_le_maxDegree 2))
  obtain ⟨v, hv⟩ := k5MinusEdge.exists_maximal_degree_vertex
  rw [hv, k5MinusEdge_degree]; split_ifs <;> omega

/-- `SimpleGraph.k5MinusEdge` is self-percolating: one bootstrap step adds the missing edge
`{0, 1}` and yields the complete graph `⊤`. -/
theorem k5MinusEdge_bootstrapClosure_eq_top :
    k5MinusEdge.bootstrapClosure k5MinusEdge = ⊤ := by
  have hstep : k5MinusEdge.bootstrapStep k5MinusEdge = ⊤ := by
    refine le_antisymm le_top fun u v huv ↦ ?_
    by_cases hadj : k5MinusEdge.Adj u v
    · exact le_bootstrapStep _ _ hadj
    · have hpair : s(u, v) = s((0 : Fin 5), 1) := by
        rw [k5MinusEdge_adj] at hadj; push Not at hadj; exact hadj huv
      let σ : Equiv.Perm (Fin 5) := Equiv.swap 1 2
      have h01 : (k5MinusEdge.bootstrapStep k5MinusEdge).Adj 0 1 :=
        bootstrapStep_adj.mpr (.inr ⟨0, 2, by decide, σ.toEmbedding, by decide, by decide,
          fun x y hxy hne ↦ by revert hxy hne; fin_cases x <;> fin_cases y <;> decide⟩)
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h01; exact h01.symm]
  have h1 : k5MinusEdge.bootstrapIter k5MinusEdge 1 = ⊤ := by
    rw [bootstrapIter_succ, bootstrapIter_zero, hstep]
  have hle := bootstrapIter_le_of_isBootstrapStable
    (le_bootstrapClosure k5MinusEdge k5MinusEdge)
    (isBootstrapStable_bootstrapClosure k5MinusEdge k5MinusEdge) 1
  exact le_antisymm le_top (h1 ▸ hle)

/-- Deleting the edge `{0, 2}` from `SimpleGraph.k5MinusEdge` yields vertex connectivity at most
`2`: removing `{3, 4}` isolates vertex `0` from `{1, 2}`. -/
theorem k5MinusEdge_deleteEdge_vertexConnectivity_le_two :
    (k5MinusEdge.deleteEdges {s((0 : Fin 5), 2)}).vertexConnectivity ≤ 2 := by
  set H' := k5MinusEdge.deleteEdges {s((0 : Fin 5), 2)}
  let S : Set (Fin 5) := {3, 4}
  have hS_card : S.encard < 3 := by
    rw [Set.encard_pair (by decide : (3 : Fin 5) ≠ 4)]
    exact ENat.natCast_lt_natCast.mpr (by decide)
  have h0_not : (0 : Fin 5) ∉ S := by decide
  have h1_not : (1 : Fin 5) ∉ S := by decide
  have hno_nbr0 : ∀ y : (Sᶜ : Set (Fin 5)), ¬ (H'.induce Sᶜ).Adj ⟨0, h0_not⟩ y := by
    rintro ⟨y, hy⟩ hadj
    have hH' : H'.Adj 0 y := hadj
    rw [deleteEdges_adj, k5MinusEdge_adj, Set.mem_singleton_iff] at hH'
    fin_cases y
    exacts [hH'.1.1 rfl, hH'.1.2 rfl, hH'.2 rfl, hy (.inl rfl), hy (.inr rfl)]
  have hnot_pre : ¬ (H'.induce Sᶜ).Preconnected := fun hpre ↦ by
    obtain ⟨p⟩ := hpre ⟨0, h0_not⟩ ⟨1, h1_not⟩
    cases p with | cons hadj _ => exact hno_nbr0 _ hadj
  have hnot3 : ¬ H'.IsVertexConnected 3 := fun h3 ↦
    hnot_pre ((isVertexConnected_iff.mp h3).2 hS_card)
  have hnot_le : ¬ ((3 : ℕ) : ℕ∞) ≤ H'.vertexConnectivity := fun hle ↦
    hnot3 ((isVertexConnected_iff_le_vertexConnectivity 3).mpr hle)
  exact Order.le_of_lt_add_one (not_le.mp hnot_le)

/-- `SimpleGraph.k5MinusEdge` satisfies the linear upper bound
`maxBootstrapTime k5MinusEdge n = O(n)`. -/
theorem isBigO_maxBootstrapTime_k5_minus_edge :
    (fun n : ℕ ↦ (maxBootstrapTime k5MinusEdge n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) :=
  isBigO_maxBootstrapTime_id_of_vertexConnectivity_le_two
    (a := (0 : Fin 5)) (b := 2) (by decide)
    k5MinusEdge_deleteEdge_vertexConnectivity_le_two
    k5MinusEdge_bootstrapClosure_eq_top

/-- `SimpleGraph.k5MinusEdge` has extremal bootstrap running time `Θ(n)`. -/
theorem isTheta_maxBootstrapTime_k5_minus_edge :
    (fun n : ℕ ↦ (maxBootstrapTime k5MinusEdge n : ℝ)) =Θ[Filter.atTop] fun n : ℕ ↦ (n : ℝ) :=
  ⟨isBigO_maxBootstrapTime_k5_minus_edge,
    isBigO_id_maxBootstrapTime_of_minDegree_two_maxDegree_three
      k5MinusEdge_connected
      (by rw [k5MinusEdge_minDegree]; omega)
      (by rw [k5MinusEdge_maxDegree]; omega)⟩

end K5MinusEdge

/-! ### 3. Tree Consequences and `M^*(t)` Bounds -/

section TreeAsymptoticsAndLimsup

/-- Every finite tree `T` satisfies `maxBootstrapTime T n = O(1)` as `n → ∞`. -/
theorem isBigO_maxBootstrapTime_tree_one {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) :
    (fun n : ℕ ↦ (maxBootstrapTime T n : ℝ)) =O[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  let _ : Fintype W := Fintype.ofFinite W
  exact isBigO_maxBootstrapTime_one_iff.mpr
    ⟨(1 / 8 : ℝ) * ((Fintype.card W : ℝ) ^ 2 + 6 * Fintype.card W + 60),
      Filter.eventually_atTop.mpr ⟨2 * Fintype.card W, fun _ hn ↦
        maxBootstrapTime_tree_le hT hn⟩⟩

/-- Every finite tree `T` satisfies `maxBootstrapTime T n = O(n)` as `n → ∞`. -/
theorem isBigO_maxBootstrapTime_tree_id {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) :
    (fun n : ℕ ↦ (maxBootstrapTime T n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine (isBigO_maxBootstrapTime_tree_one hT).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [norm_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hn

/-- The extremal tree limsup running time `M^*(t)`: the supremum over all trees `T` on `Fin t`
of `limsup_{n → ∞} maxBootstrapTime T n`. -/
noncomputable def maxTreeBootstrapLimsup (t : ℕ) : ℝ :=
  sSup { Filter.limsup (fun n : ℕ ↦ (maxBootstrapTime T n : ℝ)) Filter.atTop |
    (T : SimpleGraph (Fin t)) (_ : T.IsTree) }

/-- Definitional expansion of `SimpleGraph.maxTreeBootstrapLimsup`. -/
lemma maxTreeBootstrapLimsup_def (t : ℕ) :
    maxTreeBootstrapLimsup t =
      sSup { Filter.limsup (fun n : ℕ ↦ (maxBootstrapTime T n : ℝ)) Filter.atTop |
        (T : SimpleGraph (Fin t)) (_ : T.IsTree) } := rfl

private lemma isCoboundedUnder_maxBootstrapTime {W : Type*} (H : SimpleGraph W) :
    Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_eventually_le _
    (Filter.Eventually.of_forall fun n ↦ (Nat.cast_nonneg (maxBootstrapTime H n) : (0 : ℝ) ≤ _))

private lemma limsup_maxBootstrapTime_tree_le (t : ℕ) {T : SimpleGraph (Fin t)} (hT : T.IsTree) :
    Filter.limsup (fun n : ℕ ↦ (maxBootstrapTime T n : ℝ)) Filter.atTop ≤
      (1 / 8 : ℝ) * ((t : ℝ) ^ 2 + 6 * t + 60) :=
  Filter.limsup_le_of_le (isCoboundedUnder_maxBootstrapTime T)
    (Filter.eventually_atTop.mpr ⟨2 * t, fun _ hn ↦ by
      simpa [Fintype.card_fin] using
        maxBootstrapTime_tree_le hT (by simpa [Fintype.card_fin] using hn)⟩)

private lemma bddAbove_treeBootstrapLimsupSet (t : ℕ) :
    BddAbove { Filter.limsup (fun n : ℕ ↦ (maxBootstrapTime T n : ℝ)) Filter.atTop |
      (T : SimpleGraph (Fin t)) (_ : T.IsTree) } :=
  ⟨(1 / 8 : ℝ) * ((t : ℝ) ^ 2 + 6 * t + 60),
    by rintro _ ⟨T, hT, rfl⟩; exact limsup_maxBootstrapTime_tree_le t hT⟩

private lemma nonempty_treeBootstrapLimsupSet {t : ℕ} (ht : 1 ≤ t) :
    { Filter.limsup (fun n : ℕ ↦ (maxBootstrapTime T n : ℝ)) Filter.atTop |
      (T : SimpleGraph (Fin t)) (_ : T.IsTree) }.Nonempty :=
  have : NeZero t := ⟨by omega⟩
  ⟨_, starGraph (0 : Fin t), isTree_starGraph (0 : Fin t), rfl⟩

/-- Lower bound for `M^*(t)`: for every `t ≥ 1`, `t - 1 ≤ maxTreeBootstrapLimsup t`, witnessed by
the `t`-vertex star `starGraph (0 : Fin t)`. -/
theorem sub_one_le_maxTreeBootstrapLimsup {t : ℕ} (ht : 1 ≤ t) :
    (t - 1 : ℝ) ≤ maxTreeBootstrapLimsup t := by
  have : NeZero t := ⟨by omega⟩
  have hstar_lim :
      Filter.limsup (fun n : ℕ ↦ (maxBootstrapTime (starGraph (0 : Fin t)) n : ℝ)) Filter.atTop =
        (t - 1 : ℝ) := by
    have hev : ∀ᶠ n in Filter.atTop,
        (maxBootstrapTime (starGraph (0 : Fin t)) n : ℝ) = ((t - 1 : ℕ) : ℝ) :=
      maxBootstrapTime_starGraph_eq_eventually.mono fun _ hn ↦ by exact_mod_cast hn
    rw [Filter.limsup_congr hev, Filter.limsup_const, Nat.cast_sub ht, Nat.cast_one]
  rw [maxTreeBootstrapLimsup_def, ← hstar_lim]
  exact le_csSup (bddAbove_treeBootstrapLimsupSet t)
    ⟨starGraph (0 : Fin t), isTree_starGraph (0 : Fin t), rfl⟩

/-- Quadratic upper bound for `M^*(t)`: for every `t ≥ 1`,
`maxTreeBootstrapLimsup t ≤ (1 / 8) * (t ^ 2 + 6 * t + 60)`. -/
theorem maxTreeBootstrapLimsup_le {t : ℕ} (ht : 1 ≤ t) :
    maxTreeBootstrapLimsup t ≤ (1 / 8 : ℝ) * ((t : ℝ) ^ 2 + 6 * t + 60) := by
  rw [maxTreeBootstrapLimsup_def]
  refine csSup_le (nonempty_treeBootstrapLimsupSet ht) ?_
  rintro _ ⟨T, hT, rfl⟩
  exact limsup_maxBootstrapTime_tree_le t hT

/-- Conditional on `SimpleGraph.TreeBootstrapLinearConjecture`, `maxTreeBootstrapLimsup t = t - 1`
for every `t ≥ 1`. -/
theorem TreeBootstrapLinearConjecture.maxTreeBootstrapLimsup_eq
    (hc : TreeBootstrapLinearConjecture) {t : ℕ} (ht : 1 ≤ t) :
    maxTreeBootstrapLimsup t = (t - 1 : ℝ) := by
  refine le_antisymm ?_ (sub_one_le_maxTreeBootstrapLimsup ht)
  rw [maxTreeBootstrapLimsup_def]
  refine csSup_le (nonempty_treeBootstrapLimsupSet ht) ?_
  rintro _ ⟨T, hT, rfl⟩
  have hev : ∀ᶠ n in Filter.atTop, (maxBootstrapTime T n : ℝ) ≤ (t - 1 : ℝ) :=
    (hc t).mono fun n hn ↦ by
      have hnat : ((maxBootstrapTime T n : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hn hT)
      rwa [Nat.cast_sub ht, Nat.cast_one] at hnat
  exact Filter.limsup_le_of_le (isCoboundedUnder_maxBootstrapTime T) hev

end TreeAsymptoticsAndLimsup

/-! ### 4. Treewidth of `K_{2, s}` and Connection to Conjecture `conj:tw` -/

section TreewidthTwoConnection

/-- For every `s ≥ 2`, the complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin s)` has
treewidth `2`. Together with `SimpleGraph.isTheta_maxBootstrapTime_completeBipartiteGraph_two`,
this shows that the linear bound of `SimpleGraph.TreewidthTwoBootstrapLinearConjecture` is sharp
for `s ≥ 3`. -/
theorem treewidth_completeBipartiteGraph_two {s : ℕ} (hs : 2 ≤ s) :
    (completeBipartiteGraph (Fin 2) (Fin s)).treewidth = 2 := by
  set H := completeBipartiteGraph (Fin 2) (Fin s)
  refine le_antisymm ?_ ?_
  · rw [treewidth_le_iff]
    let X : Fin s → Set (Fin 2 ⊕ Fin s) := fun k ↦ {.inl 0, .inl 1, .inr k}
    let idx0 : Fin s := ⟨0, by omega⟩
    refine HasTreewidthLe.of_finite (T := starGraph idx0) (X := X)
      ⟨⟨isTree_starGraph idx0, ?_, ?_, ?_⟩, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases v with a | b
      · fin_cases a <;> [exact ⟨idx0, .inl rfl⟩; exact ⟨idx0, .inr (.inl rfl)⟩]
      · exact ⟨b, .inr (.inr rfl)⟩
    · intro u v huv
      rcases u with a | b <;> rcases v with c | d
      · simp [H] at huv
      · refine ⟨d, by fin_cases a <;> simp [X], by simp [X]⟩
      · refine ⟨b, by simp [X], by fin_cases c <;> simp [X]⟩
      · simp [H] at huv
    · intro v; rcases v with a | b
      · have hall : {k : Fin s | (.inl a : Fin 2 ⊕ Fin s) ∈ X k} = Set.univ := by
          ext k; fin_cases a <;> simp [X]
        rintro ⟨k₁, -⟩ ⟨k₂, -⟩
        obtain ⟨p⟩ := (connected_starGraph idx0).preconnected k₁ k₂
        exact ⟨p.induce _ fun _ _ ↦ by rw [hall]; trivial⟩
      · have hsing : {k : Fin s | (.inr b : Fin 2 ⊕ Fin s) ∈ X k} = {b} := by ext k; simp [X]
        rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        rw [hsing, Set.mem_singleton_iff] at hk₁ hk₂; subst hk₁; subst hk₂; exact ⟨Walk.nil⟩
    · intro k; refine ⟨Set.toFinite _, ?_⟩
      have hcard : (X k).ncard ≤ ({Sum.inl (0 : Fin 2), Sum.inl 1, Sum.inr k} :
          Finset (Fin 2 ⊕ Fin s)).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun x hx ↦ by simpa [X] using hx) (Set.toFinite _)
      have h3 : ({Sum.inl (0 : Fin 2), Sum.inl 1, Sum.inr k} :
          Finset (Fin 2 ⊕ Fin s)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)
      omega
  · by_contra! hlt
    have hacyc : H.IsAcyclic := treewidth_le_one_iff_isAcyclic.mp (by omega)
    let b₀ : Fin s := ⟨0, by omega⟩; let b₁ : Fin s := ⟨1, by omega⟩
    have h01 : b₀ ≠ b₁ := fun h ↦ by have := congrArg Fin.val h; simp [b₀, b₁] at this
    have e1 : H.Adj (.inl 0) (.inr b₀) := by simp [H]
    have e2 : H.Adj (.inr b₀) (.inl 1) := by simp [H]
    have e3 : H.Adj (.inl 1) (.inr b₁) := by simp [H]
    have e4 : H.Adj (.inr b₁) (.inl 0) := by simp [H]
    let c : H.Walk (.inl 0) (.inl 0) := .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))
    refine hacyc c ?_
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by simp [c, h01], by simp [c], by simp [c, h01]⟩

end TreewidthTwoConnection

/-! ### 5. Sharpness Witnesses for Claim `clm:growing_complete_bipartite_graph` -/

section GrowingBipartiteSharpnessWitnesses

private lemma fin2_not_tri {a b d : Fin 2} (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d) : False := by
  revert a b d h1 h2 h3; decide

private lemma fin4_tri_avoid {a b : Fin 4} :
    ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ c ≠ d ∧
      s(a, c) ≠ s(a, b) ∧ s(a, d) ≠ s(a, b) ∧ s(c, d) ≠ s(a, b) := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact ⟨2, 3, by decide⟩
    | exact ⟨1, 3, by decide⟩
    | exact ⟨1, 2, by decide⟩
    | exact ⟨0, 3, by decide⟩
    | exact ⟨0, 2, by decide⟩
    | exact ⟨0, 1, by decide⟩

private lemma cycleGraph4_fork_avoid {a b : Fin 4} (hab : (cycleGraph 4).Adj a b) :
    ∃ x y₁ y₂ : Fin 4, y₁ ≠ y₂ ∧ (cycleGraph 4).Adj x y₁ ∧ (cycleGraph 4).Adj x y₂ ∧
      s(x, y₁) ≠ s(a, b) ∧ s(x, y₂) ≠ s(a, b) := by
  revert a b hab; decide

/-- Sharpness witness for `SimpleGraph.growing_complete_bipartite_graph`: omitting
`1 ≤ H.minDegree` fails for `H = ⊥ : SimpleGraph (Fin 2)` on a `3`-vertex bipartite host `G`
satisfying all remaining hypotheses of Claim `clm:growing_complete_bipartite_graph`. -/
theorem exists_growing_complete_bipartite_sharpness_minDegree_zero :
    ∃ (G : SimpleGraph (Fin 3)) (X Y : Set (Fin 3)),
      (⊥ : SimpleGraph (Fin 2)).minDegree = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).IsBipartite ∧
      G.IsBipartiteWith X Y ∧
      Equiv.refl (Fin 3) '' {k : Fin 3 | k.1 < Fintype.card (Fin 2) - 1} ⊆ X ∧
      Equiv.refl (Fin 3) '' {k : Fin 3 |
        Fintype.card (Fin 2) - 1 ≤ k.1 ∧ k.1 < 2 * (Fintype.card (Fin 2) - 1)} ⊆ Y ∧
      G.IsCompleteBetween
        (Equiv.refl (Fin 3) '' {k : Fin 3 | k.1 < Fintype.card (Fin 2) - 1})
        (Equiv.refl (Fin 3) '' {k : Fin 3 |
          Fintype.card (Fin 2) - 1 ≤ k.1 ∧ k.1 < 2 * (Fintype.card (Fin 2) - 1)}) ∧
      (∀ k : Fin 3, 2 * (Fintype.card (Fin 2) - 1) ≤ k.1 →
        (k ∈ X ∧ (⊥ : SimpleGraph (Fin 2)).minDegree - 1 ≤
          {j : Fin 3 | j.1 < k.1 ∧ j ∈ Y ∧ G.Adj j k}.ncard) ∨
        (k ∈ Y ∧ (⊥ : SimpleGraph (Fin 2)).minDegree - 1 ≤
          {j : Fin 3 | j.1 < k.1 ∧ j ∈ X ∧ G.Adj j k}.ncard)) ∧
      ¬ (G.bootstrapIter (⊥ : SimpleGraph (Fin 2))
          (3 - 2 * (Fintype.card (Fin 2) - 1))).IsCompleteBetween X Y := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u w ↦ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)
      symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
  let X : Set (Fin 3) := {0, 2}
  let Y : Set (Fin 3) := {1}
  refine ⟨G, X, Y, by simp, ⟨Coloring.mk (fun _ ↦ 0) fun {u v} h ↦ by simp at h⟩, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, ?_⟩
    · simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> exact absurd hy (by decide)
    · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨by simp [X], by simp [Y]⟩
      · exact .inr ⟨by simp [Y], by simp [X]⟩
  · rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hk
    have hk0 : k = 0 := Fin.ext (by omega)
    simp [hk0, X]
  · rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hk
    have hk1 : k = 1 := Fin.ext (by omega)
    simp [hk1, Y]
  · rintro _ ⟨kx, hkx, rfl⟩ _ ⟨ky, hky, rfl⟩
    simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hkx hky
    have hkx0 : kx = 0 := Fin.ext (by omega)
    have hky1 : ky = 1 := Fin.ext (by omega)
    exact .inl ⟨hkx0, hky1⟩
  · intro k hk
    simp only [Fintype.card_fin] at hk
    have hk2 : k = 2 := Fin.ext (by omega)
    refine .inl ⟨by simp [hk2, X], by simp⟩
  · intro hcb
    rw [bootstrapIter_bot_right] at hcb
    have h21 : G.Adj 2 1 := hcb (by simp [X]) (by simp [Y])
    rcases h21 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Sharpness witness for `SimpleGraph.growing_complete_bipartite_graph`: omitting
`H.IsBipartite` fails for `H = completeGraph (Fin 4)` on a `7`-vertex bipartite host `G`
satisfying all remaining hypotheses of Claim `clm:growing_complete_bipartite_graph`. -/
theorem exists_growing_complete_bipartite_sharpness_not_isBipartite :
    ∃ (G : SimpleGraph (Fin 7)) (X Y : Set (Fin 7)),
      1 ≤ (completeGraph (Fin 4)).minDegree ∧
      ¬ (completeGraph (Fin 4)).IsBipartite ∧
      G.IsBipartiteWith X Y ∧
      Equiv.refl (Fin 7) '' {k : Fin 7 | k.1 < Fintype.card (Fin 4) - 1} ⊆ X ∧
      Equiv.refl (Fin 7) '' {k : Fin 7 |
        Fintype.card (Fin 4) - 1 ≤ k.1 ∧ k.1 < 2 * (Fintype.card (Fin 4) - 1)} ⊆ Y ∧
      G.IsCompleteBetween
        (Equiv.refl (Fin 7) '' {k : Fin 7 | k.1 < Fintype.card (Fin 4) - 1})
        (Equiv.refl (Fin 7) '' {k : Fin 7 |
          Fintype.card (Fin 4) - 1 ≤ k.1 ∧ k.1 < 2 * (Fintype.card (Fin 4) - 1)}) ∧
      (∀ k : Fin 7, 2 * (Fintype.card (Fin 4) - 1) ≤ k.1 →
        (k ∈ X ∧ (completeGraph (Fin 4)).minDegree - 1 ≤
          {j : Fin 7 | j.1 < k.1 ∧ j ∈ Y ∧ G.Adj j k}.ncard) ∨
        (k ∈ Y ∧ (completeGraph (Fin 4)).minDegree - 1 ≤
          {j : Fin 7 | j.1 < k.1 ∧ j ∈ X ∧ G.Adj j k}.ncard)) ∧
      ¬ (G.bootstrapIter (completeGraph (Fin 4))
          (7 - 2 * (Fintype.card (Fin 4) - 1))).IsCompleteBetween X Y := by
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun u w ↦
        (u.1 < 3 ∧ 3 ≤ w.1 ∧ w.1 < 6) ∨ (w.1 < 3 ∧ 3 ≤ u.1 ∧ u.1 < 6) ∨
          (u.1 = 6 ∧ (w.1 = 3 ∨ w.1 = 4)) ∨ (w.1 = 6 ∧ (u.1 = 3 ∨ u.1 = 4))
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | h | h | h
        exacts [.inr (.inl h), .inl h, .inr (.inr (.inr h)), .inr (.inr (.inl h))]⟩
      loopless := ⟨fun u h ↦ by rcases h with h | h | h | h <;> omega⟩ }
  let X : Set (Fin 7) := {x | x.1 < 3 ∨ x.1 = 6}
  let Y : Set (Fin 7) := {x | 3 ≤ x.1 ∧ x.1 < 6}
  have hGbip : G.IsBipartiteWith X Y := by
    refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, X, Y] at hx hy; omega
    · rcases huv with h | h | h | h
      · exact .inl ⟨.inl h.1, h.2⟩
      · exact .inr ⟨h.2, .inl h.1⟩
      · exact .inl ⟨.inr h.1, by simp only [Set.mem_ofPred_eq, Y]; omega⟩
      · exact .inr ⟨by simp only [Set.mem_ofPred_eq, Y]; omega, .inr h.1⟩
  have hstep : G.bootstrapStep (completeGraph (Fin 4)) = G := by
    refine le_antisymm ?_ (le_bootstrapStep _ _)
    rintro u v (hadj | ⟨a, b, -, φ, -, -, hφ⟩)
    · exact hadj
    · obtain ⟨c, d, hac, had, hcd, hsac, hsad, hscd⟩ := fin4_tri_avoid (a := a) (b := b)
      obtain ⟨col⟩ := hGbip.isBipartite
      exact False.elim (fin2_not_tri
        (col.valid (hφ (by simp [hac]) hsac))
        (col.valid (hφ (by simp [had]) hsad))
        (col.valid (hφ (by simp [hcd]) hscd)))
  have hstable : G.IsBootstrapStable (completeGraph (Fin 4)) :=
    isBootstrapStable_iff.mpr hstep
  refine ⟨G, X, Y, ?_, ?_, hGbip, ?_, ?_, ?_, ?_, ?_⟩
  · rw [minDegree_top]; simp
  · rintro ⟨col⟩
    exact fin2_not_tri
      (col.valid (by decide : (completeGraph (Fin 4)).Adj 0 1))
      (col.valid (by decide : (completeGraph (Fin 4)).Adj 0 2))
      (col.valid (by decide : (completeGraph (Fin 4)).Adj 1 2))
  · rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, Equiv.refl_apply, X] at hk ⊢
    exact .inl hk
  · rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, Equiv.refl_apply, Y] at hk ⊢
    exact hk
  · rintro _ ⟨kx, hkx, rfl⟩ _ ⟨ky, hky, rfl⟩
    simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hkx hky
    exact .inl ⟨hkx, hky⟩
  · intro k hk
    simp only [Fintype.card_fin] at hk
    have hk6 : k = 6 := Fin.ext (by omega)
    refine .inl ⟨.inr (by simp [hk6]), ?_⟩
    rw [hk6]
    have hset : {j : Fin 7 | j.1 < (6 : Fin 7).1 ∧ j ∈ Y ∧ G.Adj j 6} =
        (({(3 : Fin 7), 4} : Finset (Fin 7)) : Set (Fin 7)) := by
      ext j
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Y, G]
      fin_cases j <;> decide
    rw [hset, Set.ncard_coe_finset, Finset.card_pair (by decide), minDegree_top]
    simp
  · intro hcb
    rw [hstable.bootstrapIter_eq] at hcb
    have h65 : G.Adj 6 5 := hcb (.inr rfl) ⟨by decide, by decide⟩
    rcases h65 with h | h | h | h <;> exact absurd h (by decide)

/-- Sharpness witness for `SimpleGraph.growing_complete_bipartite_graph`: omitting initial
completeness between the first `r` and next `r` vertices fails for `H = cycleGraph 4` on a
`7`-vertex bipartite host `G` satisfying all remaining hypotheses of Claim
`clm:growing_complete_bipartite_graph`. -/
theorem exists_growing_complete_bipartite_sharpness_not_initComplete :
    ∃ (G : SimpleGraph (Fin 7)) (X Y : Set (Fin 7)),
      1 ≤ (cycleGraph 4).minDegree ∧
      (cycleGraph 4).IsBipartite ∧
      G.IsBipartiteWith X Y ∧
      Equiv.refl (Fin 7) '' {k : Fin 7 | k.1 < Fintype.card (Fin 4) - 1} ⊆ X ∧
      Equiv.refl (Fin 7) '' {k : Fin 7 |
        Fintype.card (Fin 4) - 1 ≤ k.1 ∧ k.1 < 2 * (Fintype.card (Fin 4) - 1)} ⊆ Y ∧
      ¬ G.IsCompleteBetween
        (Equiv.refl (Fin 7) '' {k : Fin 7 | k.1 < Fintype.card (Fin 4) - 1})
        (Equiv.refl (Fin 7) '' {k : Fin 7 |
          Fintype.card (Fin 4) - 1 ≤ k.1 ∧ k.1 < 2 * (Fintype.card (Fin 4) - 1)}) ∧
      (∀ k : Fin 7, 2 * (Fintype.card (Fin 4) - 1) ≤ k.1 →
        (k ∈ X ∧ (cycleGraph 4).minDegree - 1 ≤
          {j : Fin 7 | j.1 < k.1 ∧ j ∈ Y ∧ G.Adj j k}.ncard) ∨
        (k ∈ Y ∧ (cycleGraph 4).minDegree - 1 ≤
          {j : Fin 7 | j.1 < k.1 ∧ j ∈ X ∧ G.Adj j k}.ncard)) ∧
      ¬ (G.bootstrapIter (cycleGraph 4)
          (7 - 2 * (Fintype.card (Fin 4) - 1))).IsCompleteBetween X Y := by
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun u w ↦ (u = 3 ∧ w = 6) ∨ (u = 6 ∧ w = 3)
      symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
  let X : Set (Fin 7) := {x | x.1 < 3 ∨ x.1 = 6}
  let Y : Set (Fin 7) := {x | 3 ≤ x.1 ∧ x.1 < 6}
  have hmin : (cycleGraph 4).minDegree = 2 := by
    refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ 2 fun v ↦ ?_)
    · exact ((cycleGraph 4).minDegree_le_degree 0).trans_eq (cycleGraph_degree_three_le (n := 1))
    · rw [cycleGraph_degree_three_le (n := 1)]
  have hstep : G.bootstrapStep (cycleGraph 4) = G := by
    refine le_antisymm ?_ (le_bootstrapStep _ _)
    rintro u v (hadj | ⟨a, b, hab, φ, -, -, hφ⟩)
    · exact hadj
    · obtain ⟨x, y₁, y₂, hy12, hx1, hx2, hs1, hs2⟩ := cycleGraph4_fork_avoid hab
      have h1 : G.Adj (φ x) (φ y₁) := hφ hx1 hs1
      have h2 : G.Adj (φ x) (φ y₂) := hφ hx2 hs2
      have heq : φ y₁ = φ y₂ := by
        rcases h1 with ⟨hx3, hy3⟩ | ⟨hx6, hy6⟩ <;> rcases h2 with ⟨hx3', hy3'⟩ | ⟨hx6', hy6'⟩
        · exact hy3.trans hy3'.symm
        · exact absurd (hx3.symm.trans hx6') (by decide)
        · exact absurd (hx6.symm.trans hx3') (by decide)
        · exact hy6.trans hy6'.symm
      exact False.elim (hy12 (φ.injective heq))
  have hstable : G.IsBootstrapStable (cycleGraph 4) := isBootstrapStable_iff.mpr hstep
  refine ⟨G, X, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · refine ⟨Coloring.mk (fun x : Fin 4 ↦ (⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
      fun {u v} h ↦ by revert u v h; decide⟩
  · refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, X, Y] at hx hy; omega
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨⟨by decide, by decide⟩, .inr rfl⟩
      · exact .inl ⟨.inr rfl, ⟨by decide, by decide⟩⟩
  · rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, Equiv.refl_apply, X] at hk ⊢
    exact .inl hk
  · rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, Equiv.refl_apply, Y] at hk ⊢
    exact hk
  · intro hcb
    have h03 : G.Adj 0 3 :=
      hcb ⟨0, by simp [Fintype.card_fin], rfl⟩ ⟨3, by simp [Fintype.card_fin], rfl⟩
    rcases h03 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · intro k hk
    simp only [Fintype.card_fin] at hk
    have hk6 : k = 6 := Fin.ext (by omega)
    refine .inl ⟨.inr (by simp [hk6]), ?_⟩
    rw [hk6]
    have hset : {j : Fin 7 | j.1 < (6 : Fin 7).1 ∧ j ∈ Y ∧ G.Adj j 6} =
        (({(3 : Fin 7)} : Finset (Fin 7)) : Set (Fin 7)) := by
      ext j
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_singleton, Y, G]
      fin_cases j <;> decide
    rw [hset, Set.ncard_coe_finset, Finset.card_singleton, hmin]
  · intro hcb
    rw [hstable.bootstrapIter_eq] at hcb
    have h03 : G.Adj 0 3 := hcb (.inl (by decide)) ⟨by decide, by decide⟩
    rcases h03 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

end GrowingBipartiteSharpnessWitnesses

end SimpleGraph
