module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Pareto
   Frontier for the Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable
   Intelligent Surfaces", arXiv:2305.19773 (v2), https://arxiv.org/abs/2305.19773. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2305_19773.SystemModel
public import Papers.arxiv_2305_19773.RayleighExpectation
public import Papers.arxiv_2305_19773.GammaAsymptotics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph-Theoretic Reduction of BD-RIS Pareto Optimization

This module formalizes Section III and Appendices A--C of Matteo Nerini and Bruno Clerckx,
*"Pareto Frontier for the Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable
Intelligent Surfaces"* (`arXiv:2305.19773v2`), reducing the multiobjective BD-RIS topology
optimization problem over all simple graphs on `N` elements to the integer partition problem
for `G = 2N - C` connected components.

Specifically, we prove:
1. **Connected-component partition bridge**: For any simple graph `G : SimpleGraph V`, the
   expectation `expectedMaxReceivedPower PT G` under i.i.d. Rayleigh fading equals
   `PT * exactComponentPower (componentSizeTuple G)`, depending only on the multiset of connected
   component sizes.
2. **Acyclicity of optimal architectures (Lemma 1 and Appendix A)**: Deleting an edge from any
   cycle preserves reachability and every connected component's vertex set—hence leaves both
   instantaneous and expected achievable received power invariant—while strictly decreasing
   `circuitComplexity G` by `1`. Consequently, every Pareto-efficient BD-RIS graph is acyclic
   (a forest), and every graph admits a spanning forest with identical performance and no greater
   circuit complexity.
3. **Forest component-edge identity (Lemma 2 and Appendix B)**: Every finite forest satisfies
   `L + G = N`, i.e., `G = N - L` connected components and `L = N - G` edges.
4. **Component-count identity for optimal architectures (Proposition 1 and Appendix C)**: Every
   acyclic (and hence every Pareto-efficient) BD-RIS graph on `N ≥ 1` elements satisfies
   `N ≤ circuitComplexity G ≤ 2N - 1` and has `G = 2N - C` connected components.
5. **Constructive forest realization**: Conversely, every positive integer partition
   `n : Fin G → ℕ` summing to `N` is realized by an explicit acyclic forest of path graphs on `V`
   with `G` connected components of sizes `n g`, circuit complexity `2N - G`, and expected
   received power `PT * exactComponentPower n`.

## Main declarations

* `Papers.«arxiv-2305.19773».componentFinset`, `Papers.«arxiv-2305.19773».componentSizeTuple`
* `Papers.«arxiv-2305.19773».expectedMaxReceivedPower`,
  `Papers.«arxiv-2305.19773».expectedMaxReceivedPower_eq_mul_exactComponentPower`
* `Papers.«arxiv-2305.19773».bdRisTradeoffObj`
* `Papers.«arxiv-2305.19773».exists_strictly_better_of_not_isAcyclic`,
  `Papers.«arxiv-2305.19773».exists_isAcyclic_le_same_power`,
  `Papers.«arxiv-2305.19773».isAcyclic_of_isEfficient_bdRisTradeoff`
* `Papers.«arxiv-2305.19773».isAcyclic_card_edges_add_card_components`,
  `Papers.«arxiv-2305.19773».isAcyclic_card_components_eq_sub`,
  `Papers.«arxiv-2305.19773».isAcyclic_card_edges_eq_sub`
* `Papers.«arxiv-2305.19773».isAcyclic_circuitComplexity_bounds`,
  `Papers.«arxiv-2305.19773».isAcyclic_card_components_eq_two_mul_sub_circuitComplexity`,
  `Papers.«arxiv-2305.19773».card_components_eq_two_mul_sub_of_isEfficient`
* `Papers.«arxiv-2305.19773».exists_isAcyclic_of_partition`,
  `Papers.«arxiv-2305.19773».exists_isAcyclic_optimal_of_complexity`

## Source correspondence

* Lemma 1 (`\label{lem:forest1}`) and Appendix A: `exists_strictly_better_of_not_isAcyclic`,
  `isAcyclic_of_isEfficient_bdRisTradeoff`.
* Lemma 2 (`\label{lem:forest2}`) and Appendix B (Equation (25)):
  `isAcyclic_card_edges_add_card_components`, `isAcyclic_card_components_eq_sub`,
  `isAcyclic_card_edges_eq_sub`.
* Proposition 1 (`\label{pro:groups}`) and Appendix C:
  `isAcyclic_card_components_eq_two_mul_sub_circuitComplexity`,
  `card_components_eq_two_mul_sub_of_isEfficient`.
* Problem (5)--(6) (`\eqref{eq:p1-obj}`--`\eqref{eq:p1-c}`) reduction to partition optimization:
  `expectedMaxReceivedPower_eq_mul_exactComponentPower`, `exists_isAcyclic_le_same_power`,
  `exists_isAcyclic_of_partition`, `exists_isAcyclic_optimal_of_complexity`.
-/

@[expose] public section

namespace Papers.arxiv_2305_19773

open MeasureTheory SimpleGraph
open scoped BigOperators

/-! ### Connected-component partitions and expected achievable received power -/

section ComponentPartition

variable {V : Type*} [Fintype V]

/-- The finite set of vertices belonging to connected component `g` of `G`. -/
noncomputable def componentFinset (G : SimpleGraph V) (g : G.ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ G.connectedComponentMk v = g)

theorem componentFinset_def (G : SimpleGraph V) (g : G.ConnectedComponent)
    [DecidableEq G.ConnectedComponent] :
    componentFinset G g = Finset.univ.filter (fun v ↦ G.connectedComponentMk v = g) := by
  classical
  simp only [componentFinset]
  congr 1

@[simp, grind =]
theorem mem_componentFinset {G : SimpleGraph V} {g : G.ConnectedComponent} {v : V} :
    v ∈ componentFinset G g ↔ G.connectedComponentMk v = g := by
  classical
  simp [componentFinset_def]

/-- Every connected component of `G` has at least one vertex. -/
theorem componentFinset_nonempty (G : SimpleGraph V) (g : G.ConnectedComponent) :
    (componentFinset G g).Nonempty := by
  obtain ⟨v, rfl⟩ := g.exists_rep
  exact ⟨v, mem_componentFinset.mpr rfl⟩

/-- Distinct connected components have disjoint vertex sets. -/
theorem pairwise_disjoint_componentFinset (G : SimpleGraph V) :
    Pairwise fun g₁ g₂ ↦ Disjoint (componentFinset G g₁) (componentFinset G g₂) := by
  intro g₁ g₂ hne
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne ((mem_componentFinset.mp hv₁).symm.trans (mem_componentFinset.mp hv₂))

/-- The cardinalities of all connected components of `G` sum to `Fintype.card V`. -/
theorem sum_card_componentFinset (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    ∑ g : G.ConnectedComponent, (componentFinset G g).card = Fintype.card V := by
  classical
  have hpart : Finset.univ.biUnion (componentFinset G) = (Finset.univ : Finset V) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_componentFinset]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨G.connectedComponentMk v, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent)
      (componentFinset G) := fun g₁ _ g₂ _ hne ↦ pairwise_disjoint_componentFinset G hne
  rw [← Finset.card_univ, ← hpart, Finset.card_biUnion hdisj]

/-- `componentNorm G g z` coincides with `blockNorm (componentFinset G g) z`. -/
theorem componentNorm_eq_blockNorm (G : SimpleGraph V) (g : G.ConnectedComponent) (z : V → ℂ) :
    componentNorm G g z = blockNorm (componentFinset G g) z := by
  classical
  rw [componentNorm_def, blockNorm_def, componentFinset_def]
  congr 1
  rw [Finset.sum_filter]

/-- The tuple of connected-component sizes of `G`, indexed by
`Fin (Fintype.card G.ConnectedComponent)`. -/
noncomputable def componentSizeTuple (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    Fin (Fintype.card G.ConnectedComponent) → ℕ :=
  fun i ↦ (componentFinset G ((Fintype.equivFin G.ConnectedComponent).symm i)).card

theorem componentSizeTuple_def (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (i : Fin (Fintype.card G.ConnectedComponent)) :
    componentSizeTuple G i =
      (componentFinset G ((Fintype.equivFin G.ConnectedComponent).symm i)).card :=
  rfl

/-- Every connected component has size at least `1`. -/
theorem one_le_componentSizeTuple (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (i : Fin (Fintype.card G.ConnectedComponent)) :
    1 ≤ componentSizeTuple G i :=
  (componentFinset_nonempty G _).card_pos

/-- The component sizes of `G` sum to `Fintype.card V`. -/
theorem sum_componentSizeTuple (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    ∑ i, componentSizeTuple G i = Fintype.card V := by
  simp_rw [componentSizeTuple_def]
  rw [Equiv.sum_comp (Fintype.equivFin G.ConnectedComponent).symm
    (fun g ↦ (componentFinset G g).card)]
  exact sum_card_componentFinset G

/-- Expresses `circuitComplexity G` in terms of `Set.ncard G.edgeSet`. -/
theorem circuitComplexity_eq_card_add_ncard (G : SimpleGraph V) [Fintype G.edgeSet] :
    circuitComplexity G = Fintype.card V + G.edgeSet.ncard := by
  rw [circuitComplexity_def, ← G.coe_edgeFinset, Set.ncard_coe_finset]

end ComponentPartition

section ExpectedPower

variable {V : Type*} [Fintype V]

private lemma maxReceivedPower_eq_const_mul_sum_blockNorm (PT : ℝ) (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (hR hT : V → ℂ) :
    maxReceivedPower PT G hR hT =
      PT * (∑ g : G.ConnectedComponent,
        blockNorm (componentFinset G g) hR * blockNorm (componentFinset G g) hT) ^ 2 := by
  rw [maxReceivedPower_def]
  congr 2
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [componentNorm_eq_blockNorm, componentNorm_eq_blockNorm]

/-- Graphs with identical reachability relations have identical instantaneous maximum received
power. -/
theorem maxReceivedPower_of_reachable_eq (PT : ℝ) {G₁ G₂ : SimpleGraph V}
    (hreach : G₁.Reachable = G₂.Reachable) (hR hT : V → ℂ) :
    maxReceivedPower PT G₁ hR hT = maxReceivedPower PT G₂ hR hT := by
  classical
  let e : G₁.ConnectedComponent ≃ G₂.ConnectedComponent :=
    { toFun := Quot.lift G₂.connectedComponentMk fun _ _ h ↦
        ConnectedComponent.sound (hreach ▸ h)
      invFun := Quot.lift G₁.connectedComponentMk fun _ _ h ↦
        ConnectedComponent.sound (hreach.symm ▸ h)
      left_inv := fun g ↦ by obtain ⟨v, rfl⟩ := g.exists_rep; rfl
      right_inv := fun g ↦ by obtain ⟨v, rfl⟩ := g.exists_rep; rfl }
  have hcomp : ∀ g : G₁.ConnectedComponent, componentFinset G₂ (e g) = componentFinset G₁ g := by
    intro g
    obtain ⟨v, hv⟩ := g.exists_rep
    have hv' : G₁.connectedComponentMk v = g := hv
    have hev : e g = G₂.connectedComponentMk v := by
      rw [← hv']
      rfl
    ext u
    rw [hev, ← hv', mem_componentFinset, mem_componentFinset]
    simp only [ConnectedComponent.eq]
    exact ⟨fun h ↦ hreach ▸ h, fun h ↦ hreach.symm ▸ h⟩
  rw [maxReceivedPower_eq_const_mul_sum_blockNorm, maxReceivedPower_eq_const_mul_sum_blockNorm]
  congr 2
  rw [← Equiv.sum_comp e (fun g ↦ blockNorm (componentFinset G₂ g) hR *
    blockNorm (componentFinset G₂ g) hT)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [hcomp g]

variable [DecidableEq V]

/-- Expected maximum received signal power `E[\bar{P}_R]` of a BD-RIS architecture with graph `G`
under i.i.d. `CN(0, I)` Rayleigh fading channels `(h_R, h_T)`. -/
noncomputable def expectedMaxReceivedPower (PT : ℝ) (G : SimpleGraph V) : ℝ :=
  ∫ h : (V → ℂ) × (V → ℂ), maxReceivedPower PT G h.1 h.2 ∂(rayleighChannelMeasure V)

theorem expectedMaxReceivedPower_def (PT : ℝ) (G : SimpleGraph V) :
    expectedMaxReceivedPower PT G =
      ∫ h : (V → ℂ) × (V → ℂ), maxReceivedPower PT G h.1 h.2 ∂(rayleighChannelMeasure V) :=
  rfl

/-- `maxReceivedPower PT G` is integrable under `rayleighChannelMeasure V`. -/
theorem integrable_maxReceivedPower (PT : ℝ) (G : SimpleGraph V) :
    Integrable (fun h : (V → ℂ) × (V → ℂ) ↦ maxReceivedPower PT G h.1 h.2)
      (rayleighChannelMeasure V) := by
  classical
  have hfun : (fun h : (V → ℂ) × (V → ℂ) ↦ maxReceivedPower PT G h.1 h.2) =
      fun h ↦ PT * (∑ g : G.ConnectedComponent,
        blockNorm (componentFinset G g) h.1 * blockNorm (componentFinset G g) h.2) ^ 2 := by
    funext h
    exact maxReceivedPower_eq_const_mul_sum_blockNorm PT G h.1 h.2
  rw [hfun]
  exact integrable_const_mul_sum_mul_blockNorm_sq PT (componentFinset G)

/-- `expectedMaxReceivedPower PT G` is nonnegative when `0 ≤ PT`. -/
theorem expectedMaxReceivedPower_nonneg {PT : ℝ} (hPT : 0 ≤ PT) (G : SimpleGraph V) :
    0 ≤ expectedMaxReceivedPower PT G := by
  rw [expectedMaxReceivedPower_def]
  exact integral_nonneg fun h ↦ maxReceivedPower_nonneg hPT G h.1 h.2

/-- Adding edges cannot decrease `expectedMaxReceivedPower`. -/
theorem expectedMaxReceivedPower_mono {PT : ℝ} (hPT : 0 ≤ PT) {G G' : SimpleGraph V}
    (hGG' : G ≤ G') : expectedMaxReceivedPower PT G ≤ expectedMaxReceivedPower PT G' := by
  rw [expectedMaxReceivedPower_def, expectedMaxReceivedPower_def]
  exact integral_mono (integrable_maxReceivedPower PT G) (integrable_maxReceivedPower PT G')
    fun h ↦ maxReceivedPower_mono hPT hGG' h.1 h.2

/-- Closed-form expression for `expectedMaxReceivedPower PT G` in terms of `exactComponentPower`
evaluated at the connected-component sizes `componentSizeTuple G`. -/
theorem expectedMaxReceivedPower_eq_mul_exactComponentPower (PT : ℝ) (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    expectedMaxReceivedPower PT G = PT * exactComponentPower (componentSizeTuple G) := by
  classical
  have hfun : (fun h : (V → ℂ) × (V → ℂ) ↦ maxReceivedPower PT G h.1 h.2) =
      fun h ↦ PT * (∑ g : G.ConnectedComponent,
        blockNorm (componentFinset G g) h.1 * blockNorm (componentFinset G g) h.2) ^ 2 := by
    funext h
    exact maxReceivedPower_eq_const_mul_sum_blockNorm PT G h.1 h.2
  rw [expectedMaxReceivedPower_def, hfun,
    integral_const_mul_sum_mul_blockNorm_sq PT (componentFinset_nonempty G)
      (pairwise_disjoint_componentFinset G), exactComponentPower_def]
  congr 1
  let e : Fin (Fintype.card G.ConnectedComponent) ≃ G.ConnectedComponent :=
    (Fintype.equivFin G.ConnectedComponent).symm
  have hdiag : ∑ g : G.ConnectedComponent, ((componentFinset G g).card : ℝ) ^ 2 =
      ∑ i : Fin (Fintype.card G.ConnectedComponent), (componentSizeTuple G i : ℝ) ^ 2 := by
    rw [← Equiv.sum_comp e (fun g ↦ ((componentFinset G g).card : ℝ) ^ 2)]
    rfl
  have hoff :
      ∑ g₁ : G.ConnectedComponent, ∑ g₂ ∈ Finset.univ.erase g₁,
        (Real.Gamma (((componentFinset G g₁).card : ℝ) + 1 / 2) /
          Real.Gamma (componentFinset G g₁).card) ^ 2 *
        (Real.Gamma (((componentFinset G g₂).card : ℝ) + 1 / 2) /
          Real.Gamma (componentFinset G g₂).card) ^ 2 =
      ∑ i₁ : Fin (Fintype.card G.ConnectedComponent), ∑ i₂ ∈ Finset.univ.erase i₁,
        gammaRatioSq (componentSizeTuple G i₁) * gammaRatioSq (componentSizeTuple G i₂) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    have herase : Finset.univ.erase (e i₁) = (Finset.univ.erase i₁).map e.toEmbedding := by
      ext g
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hg
        refine ⟨e.symm g, fun h ↦ hg ?_, e.apply_symm_apply g⟩
        rw [← h, e.apply_symm_apply]
      · rintro ⟨i₂, hi₂, rfl⟩ h
        exact hi₂ (e.injective h)
    rw [herase, Finset.sum_map]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp only [e, Equiv.coe_toEmbedding, gammaRatioSq_def, componentSizeTuple_def]
  rw [hdiag, hoff]

/-- Graphs with identical reachability relations have identical expected maximum received power. -/
theorem expectedMaxReceivedPower_of_reachable_eq (PT : ℝ) {G₁ G₂ : SimpleGraph V}
    (hreach : G₁.Reachable = G₂.Reachable) :
    expectedMaxReceivedPower PT G₁ = expectedMaxReceivedPower PT G₂ := by
  rw [expectedMaxReceivedPower_def, expectedMaxReceivedPower_def]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  exact maxReceivedPower_of_reachable_eq PT hreach h.1 h.2

/-- Two-criterion objective `(circuitComplexity G, -expectedMaxReceivedPower PT G)` for the
performance-complexity trade-off in BD-RIS architectures. -/
noncomputable def bdRisTradeoffObj (PT : ℝ) (G : SimpleGraph V) : Fin 2 → ℝ :=
  ![((Fintype.card V + G.edgeSet.ncard : ℕ) : ℝ), -expectedMaxReceivedPower PT G]

theorem bdRisTradeoffObj_def (PT : ℝ) (G : SimpleGraph V) :
    bdRisTradeoffObj PT G =
      ![((Fintype.card V + G.edgeSet.ncard : ℕ) : ℝ), -expectedMaxReceivedPower PT G] :=
  rfl

@[simp]
theorem bdRisTradeoffObj_zero (PT : ℝ) (G : SimpleGraph V) :
    bdRisTradeoffObj PT G 0 = ((Fintype.card V + G.edgeSet.ncard : ℕ) : ℝ) :=
  rfl

@[simp]
theorem bdRisTradeoffObj_one (PT : ℝ) (G : SimpleGraph V) :
    bdRisTradeoffObj PT G 1 = -expectedMaxReceivedPower PT G :=
  rfl

theorem bdRisTradeoffObj_zero_eq_circuitComplexity (PT : ℝ) (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    bdRisTradeoffObj PT G 0 = (circuitComplexity G : ℝ) := by
  rw [bdRisTradeoffObj_zero, circuitComplexity_eq_card_add_ncard]

end ExpectedPower

/-! ### Lemma 1, Lemma 2, and Proposition 1 (Appendices A, B, and C) -/

section ForestReduction

/-- Deleting an edge from a cycle in a non-acyclic graph preserves reachability while reducing the
edge count by `1`. -/
theorem exists_deleteEdge_same_reachable_of_not_isAcyclic {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] (hnot : ¬ G.IsAcyclic) :
    ∃ e ∈ G.edgeFinset, (G.deleteEdges {e}).Reachable = G.Reachable ∧
      (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  classical
  have hex : ∃ e ∈ G.edgeSet, ¬ G.IsBridge e := by
    by_contra h
    push Not at h
    exact hnot (isAcyclic_iff_forall_isBridge.mpr fun _ he ↦ h _ he)
  obtain ⟨e, he_set, hnbridge⟩ := hex
  have he_fin : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he_set
  refine ⟨e, he_fin, ?_, ?_⟩
  · ext u v
    exact ⟨fun hr ↦ hr.mono (deleteEdges_le _),
      fun hr ↦ hr.reachable_deleteEdges_of_not_isBridge hnbridge⟩
  · rw [edgeSet_deleteEdges]
    have hins : insert e (G.edgeSet \ {e}) = G.edgeSet := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem he_set]
    have hfin : (G.edgeSet \ {e}).Finite := (Set.toFinite G.edgeSet).sdiff
    have hnotmem : e ∉ G.edgeSet \ {e} := fun h ↦ h.2 rfl
    have hcard := Set.ncard_insert_of_notMem hnotmem hfin
    rw [hins] at hcard
    exact hcard.symm

variable {V : Type*} [Fintype V]

/-- Cycle-edge deletion witness: any non-acyclic BD-RIS graph `G` is strictly dominated by a
subgraph `G' ≤ G` having `1` fewer tunable component and identical received power. -/
theorem exists_strictly_better_of_not_isAcyclic [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hnot : ¬ G.IsAcyclic) :
    ∃ (G' : SimpleGraph V) (_ : Fintype G'.edgeSet), G' ≤ G ∧
      circuitComplexity G' + 1 = circuitComplexity G ∧
      (∀ PT hR hT, maxReceivedPower PT G' hR hT = maxReceivedPower PT G hR hT) ∧
      (∀ PT, expectedMaxReceivedPower PT G' = expectedMaxReceivedPower PT G) := by
  classical
  obtain ⟨e, _, hreach, hcard⟩ := exists_deleteEdge_same_reachable_of_not_isAcyclic hnot
  let G' := G.deleteEdges {e}
  refine ⟨G', inferInstance, deleteEdges_le _, ?_,
    fun PT hR hT ↦ maxReceivedPower_of_reachable_eq PT hreach hR hT,
    fun PT ↦ expectedMaxReceivedPower_of_reachable_eq PT hreach⟩
  rw [circuitComplexity_eq_card_add_ncard, circuitComplexity_eq_card_add_ncard]
  dsimp [G']
  omega

/-- Every graph `G` admits a spanning forest `F ≤ G` with identical received power and no greater
circuit complexity (strictly smaller complexity whenever `G` is not acyclic). -/
theorem exists_isAcyclic_le_same_power [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ (F : SimpleGraph V) (_ : Fintype F.edgeSet), F ≤ G ∧ F.IsAcyclic ∧
      F.Reachable = G.Reachable ∧ circuitComplexity F ≤ circuitComplexity G ∧
      (∀ PT hR hT, maxReceivedPower PT F hR hT = maxReceivedPower PT G hR hT) ∧
      (∀ PT, expectedMaxReceivedPower PT F = expectedMaxReceivedPower PT G) := by
  classical
  obtain ⟨F, hFG, hF_acyc, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  exact ⟨F, inferInstance, hFG, hF_acyc, hreach, circuitComplexity_le_of_le hFG,
    fun PT hR hT ↦ maxReceivedPower_of_reachable_eq PT hreach hR hT,
    fun PT ↦ expectedMaxReceivedPower_of_reachable_eq PT hreach⟩

/-- Every Pareto-efficient BD-RIS architecture has an acyclic graph (a forest). -/
theorem isAcyclic_of_isEfficient_bdRisTradeoff [DecidableEq V] {PT : ℝ} {G : SimpleGraph V}
    (heff : Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) G) :
    G.IsAcyclic := by
  classical
  by_contra hnot
  obtain ⟨G', _, _, hcomp, _, hexp⟩ := exists_strictly_better_of_not_isAcyclic hnot
  have hlt : bdRisTradeoffObj PT G' < bdRisTradeoffObj PT G := by
    rw [Pi.lt_def]
    refine ⟨fun i ↦ ?_, ⟨⟨0, by omega⟩, ?_⟩⟩
    · rcases i with ⟨_ | _ | k, hk⟩
      · change bdRisTradeoffObj PT G' 0 ≤ bdRisTradeoffObj PT G 0
        rw [bdRisTradeoffObj_zero_eq_circuitComplexity, bdRisTradeoffObj_zero_eq_circuitComplexity]
        exact_mod_cast (by omega : circuitComplexity G' ≤ circuitComplexity G)
      · change bdRisTradeoffObj PT G' 1 ≤ bdRisTradeoffObj PT G 1
        rw [bdRisTradeoffObj_one, bdRisTradeoffObj_one, hexp]
      · omega
    · change bdRisTradeoffObj PT G' 0 < bdRisTradeoffObj PT G 0
      rw [bdRisTradeoffObj_zero_eq_circuitComplexity, bdRisTradeoffObj_zero_eq_circuitComplexity]
      exact_mod_cast (by omega : circuitComplexity G' < circuitComplexity G)
  exact heff.not_lt (Set.mem_univ G') hlt

/-- For a finite forest `G`, `|E(G)| + |C(G)| = |V|`. -/
theorem isAcyclic_card_edges_add_card_components {G : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) :
    G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
  have h := hG.ncard_edgeSet_add_card_connectedComponent
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h
  exact h

/-- A finite forest on `N` vertices with `L` edges has `N - L` connected components. -/
theorem isAcyclic_card_components_eq_sub {G : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) :
    Fintype.card G.ConnectedComponent = Fintype.card V - G.edgeFinset.card := by
  have h := isAcyclic_card_edges_add_card_components hG
  omega

/-- A finite forest on `N` vertices with `G` connected components has `N - G` edges. -/
theorem isAcyclic_card_edges_eq_sub {G : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) :
    G.edgeFinset.card = Fintype.card V - Fintype.card G.ConnectedComponent := by
  have h := isAcyclic_card_edges_add_card_components hG
  omega

/-- Circuit complexity bounds `N ≤ C ≤ 2N - 1` for any forest on `N ≥ 1` elements. -/
theorem isAcyclic_circuitComplexity_bounds [Nonempty V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.IsAcyclic) :
    Fintype.card V ≤ circuitComplexity G ∧ circuitComplexity G ≤ 2 * Fintype.card V - 1 := by
  classical
  have hsum := isAcyclic_card_edges_add_card_components hG
  have hc_pos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
  have hN_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [circuitComplexity_def]
  omega

/-- An acyclic BD-RIS graph on `N` elements with circuit complexity `C` has `G = 2N - C`
connected components. -/
theorem isAcyclic_card_components_eq_two_mul_sub_circuitComplexity {G : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) :
    Fintype.card G.ConnectedComponent = 2 * Fintype.card V - circuitComplexity G := by
  have hsum := isAcyclic_card_edges_add_card_components hG
  rw [circuitComplexity_def]
  omega

/-- Any Pareto-efficient BD-RIS architecture on `N` elements has `G = 2N - C` connected
components. -/
theorem card_components_eq_two_mul_sub_of_isEfficient [DecidableEq V] {PT : ℝ}
    {G : SimpleGraph V} [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    (heff : Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) G) :
    Fintype.card G.ConnectedComponent = 2 * Fintype.card V - circuitComplexity G :=
  isAcyclic_card_components_eq_two_mul_sub_circuitComplexity
    (isAcyclic_of_isEfficient_bdRisTradeoff heff)

end ForestReduction

/-! ### Constructive forest realization of positive integer partitions -/

section ForestRealization

/-- Disjoint union of `G` path graphs of lengths `n g` on `(g : Fin G) × Fin (n g)`. -/
private def sigmaPathGraph {G : ℕ} (n : Fin G → ℕ) : SimpleGraph ((g : Fin G) × Fin (n g)) where
  Adj x y := x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ by omega⟩

private def toFiber {G : ℕ} {n : Fin G → ℕ} (g : Fin G) (x : (g' : Fin G) × Fin (n g'))
    (hx : x.1 = g) : Fin (n g) :=
  ⟨x.2.val, hx ▸ x.2.isLt⟩

private lemma walk_fst_eq {G : ℕ} {n : Fin G → ℕ} {x y : (g : Fin G) × Fin (n g)}
    (p : (sigmaPathGraph n).Walk x y) : x.1 = y.1 := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

private def projectWalk {G : ℕ} {n : Fin G → ℕ} (g : Fin G) {x y : (g' : Fin G) × Fin (n g')}
    (p : (sigmaPathGraph n).Walk x y) (hx : x.1 = g) :
    (pathGraph (n g)).Walk (toFiber g x hx) (toFiber g y ((walk_fst_eq p).symm.trans hx)) :=
  match p with
  | .nil => .nil
  | .cons hadj q =>
      .cons (pathGraph_adj.mpr (by simpa [toFiber] using hadj.2))
        (projectWalk g q (hadj.1.symm.trans hx))

private lemma projectWalk_edges {G : ℕ} {n : Fin G → ℕ} (g : Fin G)
    {x y : (g' : Fin G) × Fin (n g')} (p : (sigmaPathGraph n).Walk x y) (hx : x.1 = g) :
    (projectWalk g p hx).edges.map (Sym2.map (Sigma.mk g)) = p.edges := by
  induction p with
  | nil => rfl
  | @cons u v w hadj q ih =>
      simp only [projectWalk, Walk.edges_cons, List.map_cons]
      have hfst : (⟨g, toFiber g u hx⟩ : (g' : Fin G) × Fin (n g')) = u := by
        rcases u with ⟨g', i'⟩
        simp only at hx
        subst hx
        rfl
      have hsnd :
          (⟨g, toFiber g v (hadj.1.symm.trans hx)⟩ : (g' : Fin G) × Fin (n g')) = v := by
        rcases v with ⟨g', i'⟩
        have hy : g' = g := hadj.1.symm.trans hx
        subst hy
        rfl
      have hedge : Sym2.map (Sigma.mk g) s(toFiber g u hx, toFiber g v (hadj.1.symm.trans hx)) =
          s(u, v) := by
        change s((⟨g, toFiber g u hx⟩ : (g' : Fin G) × Fin (n g')),
          (⟨g, toFiber g v (hadj.1.symm.trans hx)⟩ : (g' : Fin G) × Fin (n g'))) = s(u, v)
        rw [hfst, hsnd]
      rw [hedge, ih (hadj.1.symm.trans hx)]

private lemma projectWalk_support {G : ℕ} {n : Fin G → ℕ} (g : Fin G)
    {x y : (g' : Fin G) × Fin (n g')} (p : (sigmaPathGraph n).Walk x y) (hx : x.1 = g) :
    (projectWalk g p hx).support.map (Sigma.mk g) = p.support := by
  induction p with
  | nil =>
      rcases x with ⟨g', i'⟩
      subst hx
      rfl
  | @cons u v w hadj q ih =>
      simp only [projectWalk, Walk.support_cons, List.map_cons]
      have hfst : (⟨g, toFiber g u hx⟩ : (g' : Fin G) × Fin (n g')) = u := by
        rcases u with ⟨g', i'⟩
        simp only at hx
        subst hx
        rfl
      rw [hfst, ih (hadj.1.symm.trans hx)]

private lemma sigmaPathGraph_isAcyclic {G : ℕ} (n : Fin G → ℕ) :
    (sigmaPathGraph n).IsAcyclic := by
  intro ⟨g, i⟩ c hc
  have hcyc : (projectWalk g c rfl).IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def] at hc ⊢
    refine ⟨?_, ?_, ?_⟩
    · have hnodup := hc.1
      rw [← projectWalk_edges g c rfl] at hnodup
      exact hnodup.of_map _
    · intro hnil
      apply hc.2.1
      cases c with
      | nil => rfl
      | cons _ _ => simp [projectWalk] at hnil
    · have hnodup := hc.2.2
      have htail : (projectWalk g c rfl).support.tail.map (Sigma.mk g) = c.support.tail := by
        rw [List.map_tail, projectWalk_support g c rfl]
      rw [← htail] at hnodup
      exact hnodup.of_map _
  exact isAcyclic_pathGraph (n g) (projectWalk g c rfl) hcyc

private lemma sigmaPathGraph_reachable_iff {G : ℕ} (n : Fin G → ℕ)
    (x y : (g : Fin G) × Fin (n g)) :
    (sigmaPathGraph n).Reachable x y ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨p⟩
    exact walk_fst_eq p
  · rcases x with ⟨g₁, i₁⟩
    rcases y with ⟨g₂, i₂⟩
    rintro rfl
    obtain ⟨p⟩ := preconnected_pathGraph (n g₁) i₁ i₂
    let hom : pathGraph (n g₁) →g sigmaPathGraph n :=
      { toFun := fun i ↦ ⟨g₁, i⟩
        map_rel' := fun h ↦ ⟨rfl, pathGraph_adj.mp h⟩ }
    exact ⟨p.map hom⟩

/-- **Constructive forest realization**: Every positive integer partition `n : Fin G → ℕ` summing
to `Fintype.card V` is realized by an explicit acyclic graph `H : SimpleGraph V` with `G`
connected components of sizes `n g`, circuit complexity `2 * Fintype.card V - G`, and expected
received power `PT * exactComponentPower n`. -/
theorem exists_isAcyclic_of_partition {V : Type*} [Fintype V] [DecidableEq V] {G : ℕ}
    (n : Fin G → ℕ) (hn_pos : ∀ g, 1 ≤ n g) (hn_sum : ∑ g, n g = Fintype.card V) :
    ∃ (H : SimpleGraph V) (_ : Fintype H.edgeSet),
      H.IsAcyclic ∧
      Fintype.card H.ConnectedComponent = G ∧
      circuitComplexity H = 2 * Fintype.card V - G ∧
      (∃ e : Fin G ≃ H.ConnectedComponent, ∀ g, (componentFinset H (e g)).card = n g) ∧
      (∀ PT, expectedMaxReceivedPower PT H = PT * exactComponentPower n) := by
  classical
  let eV : ((g : Fin G) × Fin (n g)) ≃ V :=
    finSigmaFinEquiv.trans ((Fin.castOrderIso hn_sum).toEquiv.trans (Fintype.equivFin V).symm)
  let H : SimpleGraph V := (sigmaPathGraph n).map eV.toEmbedding
  let φ : sigmaPathGraph n ≃g H := Iso.map eV (sigmaPathGraph n)
  have hH_acyc : H.IsAcyclic := φ.isAcyclic_iff.mp (sigmaPathGraph_isAcyclic n)
  let e_comp : Fin G ≃ (sigmaPathGraph n).ConnectedComponent :=
    { toFun := fun g ↦ (sigmaPathGraph n).connectedComponentMk ⟨g, ⟨0, hn_pos g⟩⟩
      invFun := Quot.lift Sigma.fst fun _ _ h ↦ (sigmaPathGraph_reachable_iff n _ _).mp h
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by
        obtain ⟨⟨g, i⟩, rfl⟩ := c.exists_rep
        exact ConnectedComponent.sound ((sigmaPathGraph_reachable_iff n _ _).mpr rfl) }
  let eH : Fin G ≃ H.ConnectedComponent := e_comp.trans φ.connectedComponentEquiv
  have hcard_comp : Fintype.card H.ConnectedComponent = G := by
    rw [← Fintype.card_fin G]
    exact (Fintype.card_congr eH).symm
  have hcomp_card : ∀ g : Fin G, (componentFinset H (eH g)).card = n g := by
    intro g
    let emb : Fin (n g) ↪ (g' : Fin G) × Fin (n g') :=
      ⟨fun i ↦ ⟨g, i⟩, fun _ _ h ↦ by injection h⟩
    have hbij : componentFinset H (eH g) = Finset.univ.map (emb.trans eV.toEmbedding) := by
      ext v
      simp only [mem_componentFinset, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, emb, Function.Embedding.coeFn_mk]
      constructor
      · intro hv
        obtain ⟨⟨g', i'⟩, rfl⟩ := eV.surjective v
        have hmk : H.connectedComponentMk (eV ⟨g', i'⟩) =
            φ.connectedComponentEquiv ((sigmaPathGraph n).connectedComponentMk ⟨g', i'⟩) := rfl
        have heq_c : (sigmaPathGraph n).connectedComponentMk ⟨g', i'⟩ = e_comp g :=
          φ.connectedComponentEquiv.injective (hmk.symm.trans hv)
        have hg_eq : g' = g := (sigmaPathGraph_reachable_iff n _ _).mp
          (ConnectedComponent.exact heq_c)
        subst hg_eq
        exact ⟨i', rfl⟩
      · rintro ⟨i', rfl⟩
        change φ.connectedComponentEquiv ((sigmaPathGraph n).connectedComponentMk ⟨g, i'⟩) =
          φ.connectedComponentEquiv (e_comp g)
        congr 1
        exact ConnectedComponent.sound ((sigmaPathGraph_reachable_iff n _ _).mpr rfl)
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcomp_cplx : circuitComplexity H = 2 * Fintype.card V - G := by
    have hsum := isAcyclic_card_edges_add_card_components hH_acyc
    rw [circuitComplexity_def]
    omega
  refine ⟨H, inferInstance, hH_acyc, hcard_comp, hcomp_cplx, ⟨eH, hcomp_card⟩, fun PT ↦ ?_⟩
  rw [expectedMaxReceivedPower_eq_mul_exactComponentPower]
  congr 1
  let σ : Fin (Fintype.card H.ConnectedComponent) ≃ Fin G :=
    (Fintype.equivFin H.ConnectedComponent).symm.trans eH.symm
  have htuple : componentSizeTuple H = n ∘ σ := by
    funext i
    rw [componentSizeTuple_def, Function.comp_apply]
    have heq : (Fintype.equivFin H.ConnectedComponent).symm i = eH (σ i) := by
      simp [σ]
    rw [heq, hcomp_card]
  rw [htuple, exactComponentPower_def, exactComponentPower_def]
  congr 1
  · rw [← Equiv.sum_comp σ (fun g ↦ (n g : ℝ) ^ 2)]
    rfl
  · rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    have herase : Finset.univ.erase (σ i₁) = (Finset.univ.erase i₁).map σ.toEmbedding := by
      ext g
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun hg ↦ ⟨σ.symm g, fun h ↦ hg (by rw [← h, σ.apply_symm_apply]),
        σ.apply_symm_apply g⟩, fun ⟨i₂, hi₂, h⟩ ↦ fun heq ↦ hi₂ (σ.injective (h.trans heq))⟩
    rw [herase, Finset.sum_map]
    rfl

/-- Realization of the optimal group-size profile `optimalGroupSizes N (2 * N - C)` for any
circuit complexity budget `C ∈ [N, 2N - 1]`. -/
theorem exists_isAcyclic_optimal_of_complexity {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {C : ℕ} (hNC : Fintype.card V ≤ C) (hCN : C ≤ 2 * Fintype.card V - 1) :
    ∃ (H : SimpleGraph V) (_ : Fintype H.edgeSet),
      H.IsAcyclic ∧
      circuitComplexity H = C ∧
      Fintype.card H.ConnectedComponent = 2 * Fintype.card V - C ∧
      (∀ PT, expectedMaxReceivedPower PT H =
        PT * exactComponentPower
          (optimalGroupSizes (Fintype.card V) (2 * Fintype.card V - C))) := by
  let N := Fintype.card V
  let G := 2 * N - C
  have hN_pos : 1 ≤ N := Fintype.card_pos
  have hG_pos : 1 ≤ G := by omega
  have hGN : G ≤ N := by omega
  obtain ⟨H, instH, hH_acyc, hcard_comp, hcomp_cplx, _, hexp⟩ :=
    exists_isAcyclic_of_partition (V := V) (optimalGroupSizes N G)
      (fun g ↦ one_le_optimalGroupSizes g) (sum_optimalGroupSizes hG_pos hGN)
  refine ⟨H, instH, hH_acyc, ?_, hcard_comp, hexp⟩
  rw [hcomp_cplx]
  dsimp [N, G]
  omega

end ForestRealization

end Papers.arxiv_2305_19773
