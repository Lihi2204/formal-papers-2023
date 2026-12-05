module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich,
"Crowns in pseudo-random graphs and Hamilton cycles in their squares",
arXiv:2305.08442 (v1), https://arxiv.org/abs/2305.08442.
Original paper copyright (c) 2023 Michael Krivelevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_08442/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Crowns with Spikes, Structural Identities, and Square Hamiltonicity

This module formalizes the foundational constants, crown subgraph structures, crown cardinality and
matching bounds, the bipartite-matching crown constructor, the spanning-crown square-Hamiltonicity
theorem, and the 6-vertex 3-spike crown benchmark witness from Section 1 of Michael Krivelevich,
*Crowns in pseudo-random graphs and Hamilton cycles in their squares* (`arXiv:2305.08442v1`).

A *crown with $k$ spikes* in a simple graph $G$ (`CrownWithSpikes`) consists of a cycle
$C$ in $G$ together with a matching $M$ of $k$ edges of $G$, edge-disjoint from $C$, such that
every edge of $M$ shares a unique vertex with $C$. Inserting each spike's outer endpoint
immediately after its unique attachment vertex along the cyclic order of $C$ produces a cycle in
the graph square $G^2 = G.\mathrm{graphPower}\;2$ visiting the entire vertex set of the crown; in
particular, any spanning crown in $G$ (with any number of spikes $k$) certifies that $G^2$ contains
a Hamilton cycle and is Hamiltonian.

## Main declarations

* **Section 1 numerical parameters**:
  `krivelevichDelta`, `krivelevichDelta_def`, `krivelevichDelta_eq_div`, `krivelevichDelta_pos`,
  `krivelevichDeltaOne`, `krivelevichDeltaOne_def`, `krivelevichDeltaOne_eq_div`,
  `krivelevichDeltaOne_pos`, `krivelevichDeltaOne_div_four`.
* **Crowns with $k$ spikes and vertex/subgraph projections**:
  `CrownWithSpikes`, `CrownWithSpikes.vertexSet`, `CrownWithSpikes.vertexFinset`,
  `CrownWithSpikes.toSimpleGraph`, `CrownWithSpikes.toSimpleGraph_le`, `CrownWithSpikes.innerVert`,
  `CrownWithSpikes.outerVert`, `HasCrownWithSpikes`, `HasSpanningCrownWithSpikes`,
  `hasCrownWithSpikes_iff_of_iso`, `hasSpanningCrownWithSpikes_iff_of_iso`.
* **Constructor from a cycle and a bipartite matching injection**:
  `CrownWithSpikes.ofCycleAndMatching`, `CrownWithSpikes.vertexFinset_ofCycleAndMatching`,
  `CrownWithSpikes.card_vertexFinset_ofCycleAndMatching`, `HasCrownWithSpikes.ofCycleAndMatching`,
  `HasSpanningCrownWithSpikes.ofCycleAndMatching`.
* **Structural identities and spike bounds**:
  `CrownWithSpikes.three_le_length_cycle`, `CrownWithSpikes.card_vertexFinset`,
  `CrownWithSpikes.le_length_cycle`, `CrownWithSpikes.two_mul_le_card_vertexFinset`,
  `HasCrownWithSpikes.spikes_le_div_two`, `HasCrownWithSpikes.three_le_card`.
* **Square-Hamiltonicity of graphs with a spanning crown**:
  `CrownWithSpikes.exists_isCycle_graphPower_two`,
  `CrownWithSpikes.cycleGraph_isContained_graphPower_two`,
  `HasCrownWithSpikes.exists_isHamiltonianCycle_graphPower_two`,
  `HasCrownWithSpikes.isHamiltonian_graphPower_two`,
  `HasSpanningCrownWithSpikes.exists_isHamiltonianCycle_graphPower_two`,
  `HasSpanningCrownWithSpikes.isHamiltonian_graphPower_two`.
* **6-vertex 3-spike crown benchmark witness**:
  `crownSixGraph`, `hasCrownWithSpikes_crownSixGraph`, `not_isHamiltonian_crownSixGraph`,
  `isHamiltonian_graphPower_two_crownSixGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.08442v1`):

* Section 1 (`\label{s1}`, lines 126–129, constants $\delta = 0.001$ and
  $\delta_1 = 48\delta = 0.048$):
  `krivelevichDelta`, `krivelevichDeltaOne`.
* Abstract & Section 1 (`\label{s1}`, lines 82 and 113–119, crowns with $k$ spikes):
  `CrownWithSpikes`, `CrownWithSpikes.vertexSet`, `CrownWithSpikes.vertexFinset`,
  `CrownWithSpikes.toSimpleGraph`, `CrownWithSpikes.ofCycleAndMatching`, `HasCrownWithSpikes`,
  `HasSpanningCrownWithSpikes`, `CrownWithSpikes.three_le_length_cycle`,
  `CrownWithSpikes.card_vertexFinset`, `CrownWithSpikes.le_length_cycle`,
  `HasCrownWithSpikes.spikes_le_div_two`.
* Section 1 (`\label{s1}`, lines 113 and 119, spanning crowns imply Hamiltonicity of $G^2$):
  `CrownWithSpikes.exists_isCycle_graphPower_two`,
  `HasCrownWithSpikes.exists_isHamiltonianCycle_graphPower_two`,
  `HasCrownWithSpikes.isHamiltonian_graphPower_two`,
  `HasSpanningCrownWithSpikes.exists_isHamiltonianCycle_graphPower_two`,
  `HasSpanningCrownWithSpikes.isHamiltonian_graphPower_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2305_08442

/-! ### 1. Section 1 Constants -/

section Constants

/-- The spectral-ratio threshold $\delta = 1/1000 = 0.001$ for $(n, d, \lambda)$-graphs. -/
noncomputable def krivelevichDelta : ℝ := 1 / 1000

/-- Definitional unfolding of `krivelevichDelta`. -/
theorem krivelevichDelta_def : krivelevichDelta = 1 / 1000 := rfl

@[simp, grind =] theorem krivelevichDelta_eq_div : krivelevichDelta = (1 : ℝ) / 1000 := rfl

/-- Scientific-decimal form $0.001$ of `krivelevichDelta`. -/
theorem krivelevichDelta_eq_decimal : krivelevichDelta = (0.001 : ℝ) := by norm_num
/-- Strict positivity of `krivelevichDelta`. -/
theorem krivelevichDelta_pos : 0 < krivelevichDelta := by norm_num
/-- Nonnegativity of `krivelevichDelta`. -/
theorem krivelevichDelta_nonneg : 0 ≤ krivelevichDelta := krivelevichDelta_pos.le
/-- `krivelevichDelta` is strictly less than $1$. -/
theorem krivelevichDelta_lt_one : krivelevichDelta < 1 := by norm_num

/-- The matchmaker size constant $\delta_1 = 48 \delta = 0.048$. -/
noncomputable def krivelevichDeltaOne : ℝ := 48 * krivelevichDelta

/-- Definitional unfolding of `krivelevichDeltaOne`. -/
theorem krivelevichDeltaOne_def : krivelevichDeltaOne = 48 * krivelevichDelta := rfl

@[simp, grind =] theorem krivelevichDeltaOne_eq_div : krivelevichDeltaOne = (6 : ℝ) / 125 := by
  norm_num [krivelevichDeltaOne_def]

/-- Scientific-decimal form $0.048$ of `krivelevichDeltaOne`. -/
theorem krivelevichDeltaOne_eq_decimal : krivelevichDeltaOne = (0.048 : ℝ) := by norm_num
/-- Strict positivity of `krivelevichDeltaOne`. -/
theorem krivelevichDeltaOne_pos : 0 < krivelevichDeltaOne := by norm_num
/-- Nonnegativity of `krivelevichDeltaOne`. -/
theorem krivelevichDeltaOne_nonneg : 0 ≤ krivelevichDeltaOne := krivelevichDeltaOne_pos.le
/-- `krivelevichDeltaOne` is strictly less than $1$. -/
theorem krivelevichDeltaOne_lt_one : krivelevichDeltaOne < 1 := by norm_num
/-- Relation $\delta_1 / 4 = 12 \delta$ for matchmaker minimum-degree bounds. -/
theorem krivelevichDeltaOne_div_four : krivelevichDeltaOne / 4 = 12 * krivelevichDelta := by
  norm_num

end Constants

/-! ### 2. Crowns with `k` Spikes -/

section CrownDefs

variable {V W : Type*}

/-- A *crown with $k$ spikes* in a simple graph $G$ is an edge-disjoint combination of a cycle
`cycle` in $G$ and a $k$-edge matching `spikes` in $G$ such that every spike edge shares a unique
vertex with `cycle`. -/
structure CrownWithSpikes (G : SimpleGraph V) (k : ℕ) where
  /-- Base vertex of the crown's cycle walk. -/
  base : V
  /-- Underlying closed walk of the crown's cycle. -/
  cycle : G.Walk base base
  /-- Proof that `cycle` is a simple cycle in $G$. -/
  isCycle : cycle.IsCycle
  /-- Finite set of $k$ spike edges forming the matching $M$. -/
  spikes : Finset (Sym2 V)
  /-- The matching `spikes` has cardinality $k$. -/
  card_spikes : #spikes = k
  /-- Every spike edge belongs to the edge set of $G$. -/
  spikes_subset_edgeSet : ∀ e ∈ spikes, e ∈ G.edgeSet
  /-- Distinct spike edges are vertex-disjoint, so `spikes` is a matching. -/
  isMatching_spikes : ∀ e₁ ∈ spikes, ∀ e₂ ∈ spikes, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)
  /-- No spike edge appears among the edges of `cycle`. -/
  edgeDisjoint : ∀ e ∈ spikes, e ∉ cycle.edges
  /-- Every spike edge intersects `cycle` in a unique vertex. -/
  unique_cycle_inc : ∀ e ∈ spikes, ∃! v : V, v ∈ cycle.support ∧ v ∈ e

namespace CrownWithSpikes

section General

variable {G H : SimpleGraph V} {k : ℕ} (C : CrownWithSpikes G k)

/-- The vertex set of a crown $C$, consisting of all vertices on its cycle together with all
endpoints of its spike edges. -/
def vertexSet : Set V := {v | v ∈ C.cycle.support ∨ ∃ e ∈ C.spikes, v ∈ e}

/-- Definitional unfolding of `CrownWithSpikes.vertexSet`. -/
theorem vertexSet_def : C.vertexSet = {v | v ∈ C.cycle.support ∨ ∃ e ∈ C.spikes, v ∈ e} := rfl

@[simp, grind =] theorem mem_vertexSet {v : V} :
    v ∈ C.vertexSet ↔ v ∈ C.cycle.support ∨ ∃ e ∈ C.spikes, v ∈ e := Iff.rfl

/-- Every vertex on the crown's cycle belongs to `C.vertexSet`. -/
theorem mem_vertexSet_of_mem_cycle {v : V} (hv : v ∈ C.cycle.support) : v ∈ C.vertexSet := Or.inl hv
/-- Every endpoint of a spike edge of $C$ belongs to `C.vertexSet`. -/
theorem mem_vertexSet_of_mem_spikes {e : Sym2 V} {v : V} (he : e ∈ C.spikes) (hv : v ∈ e) :
    v ∈ C.vertexSet := Or.inr ⟨e, he, hv⟩

/-- The finite vertex set of a crown $C$ on a finite vertex type $V$, defined via classical
membership decidability without requiring `[DecidableEq V]`. -/
noncomputable def vertexFinset [Fintype V] (C : CrownWithSpikes G k) : Finset V :=
  @Set.toFinset V C.vertexSet (Fintype.ofFinite C.vertexSet)

/-- Definitional unfolding of `CrownWithSpikes.vertexFinset`. -/
theorem vertexFinset_def [Fintype V] (C : CrownWithSpikes G k) :
    C.vertexFinset = @Set.toFinset V C.vertexSet (Fintype.ofFinite C.vertexSet) := rfl

@[simp, grind =] theorem mem_vertexFinset [Fintype V] {C : CrownWithSpikes G k} {v : V} :
    v ∈ C.vertexFinset ↔ v ∈ C.cycle.support ∨ ∃ e ∈ C.spikes, v ∈ e :=
  @Set.mem_toFinset V C.vertexSet (Fintype.ofFinite C.vertexSet) v

@[simp] theorem coe_vertexFinset [Fintype V] (C : CrownWithSpikes G k) :
    (C.vertexFinset : Set V) = C.vertexSet :=
  @Set.coe_toFinset V C.vertexSet (Fintype.ofFinite C.vertexSet)

/-- The spanning simple graph on $V$ whose edge set is the union of the edges of `C.cycle` and
the spike matching `C.spikes`. -/
def toSimpleGraph (C : CrownWithSpikes G k) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ({e | e ∈ C.cycle.edges} ∪ (C.spikes : Set (Sym2 V)))

/-- Definitional unfolding of `CrownWithSpikes.toSimpleGraph`. -/
theorem toSimpleGraph_def (C : CrownWithSpikes G k) :
    C.toSimpleGraph =
      SimpleGraph.fromEdgeSet ({e | e ∈ C.cycle.edges} ∪ (C.spikes : Set (Sym2 V))) := rfl

@[simp, grind =] theorem toSimpleGraph_adj {u v : V} :
    C.toSimpleGraph.Adj u v ↔ s(u, v) ∈ C.cycle.edges ∨ s(u, v) ∈ C.spikes := by
  rw [toSimpleGraph_def, fromEdgeSet_adj, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with hcyc | hsp
  · have hedge := C.cycle.edges_subset_edgeSet hcyc
    rw [mem_edgeSet] at hedge; exact G.ne_of_adj hedge
  · have hedge := C.spikes_subset_edgeSet _ hsp
    rw [mem_edgeSet] at hedge; exact G.ne_of_adj hedge

/-- The subgraph `C.toSimpleGraph` is contained in $G$. -/
theorem toSimpleGraph_le (C : CrownWithSpikes G k) : C.toSimpleGraph ≤ G := by
  intro u v hadj
  rcases C.toSimpleGraph_adj.mp hadj with hcyc | hsp
  · have hedge := C.cycle.edges_subset_edgeSet hcyc; rwa [mem_edgeSet] at hedge
  · have hedge := C.spikes_subset_edgeSet _ hsp; rwa [mem_edgeSet] at hedge

@[simp] theorem edgeSet_toSimpleGraph (C : CrownWithSpikes G k) :
    C.toSimpleGraph.edgeSet = {e | e ∈ C.cycle.edges} ∪ (C.spikes : Set (Sym2 V)) := by
  rw [toSimpleGraph_def, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  intro e he hdiag
  have hedge : e ∈ G.edgeSet :=
    he.elim (fun hcyc ↦ C.cycle.edges_subset_edgeSet hcyc) (C.spikes_subset_edgeSet e)
  exact G.not_isDiag_of_mem_edgeSet hedge hdiag

/-- The cycle edges and spike edges of $C$ form disjoint sets in `Sym2 V`. -/
theorem disjoint_cycle_edges_spikes (C : CrownWithSpikes G k) :
    Disjoint {e | e ∈ C.cycle.edges} (C.spikes : Set (Sym2 V)) :=
  Set.disjoint_left.mpr fun e hcyc hsp ↦ C.edgeDisjoint e hsp hcyc

/-- Monotonicity of crowns with respect to subgraph inclusion $G \le H$. -/
def mono (hGH : G ≤ H) (C : CrownWithSpikes G k) : CrownWithSpikes H k where
  base := C.base
  cycle := C.cycle.map (Hom.ofLE hGH)
  isCycle := C.isCycle.map injective_id
  spikes := C.spikes
  card_spikes := C.card_spikes
  spikes_subset_edgeSet e he := edgeSet_mono hGH (C.spikes_subset_edgeSet e he)
  isMatching_spikes := C.isMatching_spikes
  edgeDisjoint e he := by
    change e ∉ (C.cycle.mapLe hGH).edges; rw [Walk.edges_mapLe_eq_edges]
    exact C.edgeDisjoint e he
  unique_cycle_inc e he := by
    change ∃! v : V, v ∈ (C.cycle.mapLe hGH).support ∧ v ∈ e; rw [Walk.support_mapLe_eq_support]
    exact C.unique_cycle_inc e he

@[simp] theorem vertexSet_mono (hGH : G ≤ H) (C : CrownWithSpikes G k) :
    (C.mono hGH).vertexSet = C.vertexSet := by
  ext v; simp only [mono, mem_vertexSet]
  change (v ∈ (C.cycle.mapLe hGH).support ∨ _) ↔ _; rw [Walk.support_mapLe_eq_support]

@[simp] theorem vertexFinset_mono [Fintype V] (hGH : G ≤ H) (C : CrownWithSpikes G k) :
    (C.mono hGH).vertexFinset = C.vertexFinset := by
  ext v; rw [← Finset.mem_coe, coe_vertexFinset, ← Finset.mem_coe, coe_vertexFinset, vertexSet_mono]

/-! #### Inner and Outer Spike Endpoints -/

/-- The unique attachment vertex on `C.cycle` of a spike `e : C.spikes`. -/
noncomputable def innerVert (C : CrownWithSpikes G k) (e : C.spikes) : V :=
  (C.unique_cycle_inc e.1 e.2).choose
/-- Definitional unfolding of `CrownWithSpikes.innerVert`. -/
theorem innerVert_def (C : CrownWithSpikes G k) (e : C.spikes) :
    C.innerVert e = (C.unique_cycle_inc e.1 e.2).choose := rfl
/-- `C.innerVert e` lies on `C.cycle`. -/
theorem innerVert_mem_cycle (e : C.spikes) : C.innerVert e ∈ C.cycle.support :=
  (C.unique_cycle_inc e.1 e.2).choose_spec.1.1
/-- `C.innerVert e` is an endpoint of `e`. -/
theorem innerVert_mem_edge (e : C.spikes) : C.innerVert e ∈ e.1 :=
  (C.unique_cycle_inc e.1 e.2).choose_spec.1.2
/-- Uniqueness of `C.innerVert e`: any cycle vertex incident to `e` equals `C.innerVert e`. -/
theorem eq_innerVert_of_mem {e : C.spikes} {v : V} (hvc : v ∈ C.cycle.support) (hve : v ∈ e.1) :
    v = C.innerVert e := (C.unique_cycle_inc e.1 e.2).choose_spec.2 v ⟨hvc, hve⟩

/-- The outer pendant endpoint (outside `C.cycle`) of a spike `e : C.spikes`. -/
noncomputable def outerVert (C : CrownWithSpikes G k) (e : C.spikes) : V :=
  Sym2.Mem.other (C.innerVert_mem_edge e)
/-- Definitional unfolding of `CrownWithSpikes.outerVert`. -/
theorem outerVert_def (C : CrownWithSpikes G k) (e : C.spikes) :
    C.outerVert e = Sym2.Mem.other (C.innerVert_mem_edge e) := rfl

@[simp] theorem mk_innerVert_outerVert (e : C.spikes) : s(C.innerVert e, C.outerVert e) = e.1 :=
  Sym2.other_spec (C.innerVert_mem_edge e)

/-- `C.outerVert e` is an endpoint of `e`. -/
theorem outerVert_mem_edge (e : C.spikes) : C.outerVert e ∈ e.1 := by
  rw [← C.mk_innerVert_outerVert e]; exact Sym2.mem_mk_right _ _

/-- `C.innerVert e` and `C.outerVert e` are adjacent in $G$. -/
theorem adj_innerVert_outerVert (e : C.spikes) : G.Adj (C.innerVert e) (C.outerVert e) := by
  rw [← mem_edgeSet, C.mk_innerVert_outerVert e]; exact C.spikes_subset_edgeSet e.1 e.2

/-- `C.outerVert e` is distinct from `C.innerVert e`. -/
theorem outerVert_ne_innerVert (e : C.spikes) : C.outerVert e ≠ C.innerVert e :=
  (C.adj_innerVert_outerVert e).ne.symm

/-- `C.outerVert e` never lies on `C.cycle`. -/
theorem outerVert_notMem_cycle (e : C.spikes) : C.outerVert e ∉ C.cycle.support := fun hmem ↦
  C.outerVert_ne_innerVert e (C.eq_innerVert_of_mem hmem (C.outerVert_mem_edge e))

/-- Distinct spikes attach to distinct cycle vertices (`innerVert` is injective). -/
theorem innerVert_injective : Injective C.innerVert := fun e₁ e₂ heq ↦ by
  by_contra hne
  exact C.isMatching_spikes e₁.1 e₁.2 e₂.1 e₂.2 (fun hval ↦ hne (Subtype.ext hval))
    (C.innerVert e₁) ⟨C.innerVert_mem_edge e₁, heq ▸ C.innerVert_mem_edge e₂⟩

/-- Distinct spikes have distinct outer endpoints (`outerVert` is injective). -/
theorem outerVert_injective : Injective C.outerVert := fun e₁ e₂ heq ↦ by
  by_contra hne
  exact C.isMatching_spikes e₁.1 e₁.2 e₂.1 e₂.2 (fun hval ↦ hne (Subtype.ext hval))
    (C.outerVert e₁) ⟨C.outerVert_mem_edge e₁, heq ▸ C.outerVert_mem_edge e₂⟩

/-- Decomposition of `C.vertexSet` into the cycle support and the range of `C.outerVert`. -/
theorem vertexSet_eq_union_range_outerVert :
    C.vertexSet = {v | v ∈ C.cycle.support} ∪ Set.range C.outerVert := by
  ext v
  simp only [mem_vertexSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim Or.inl fun ⟨e', h'⟩ ↦
    Or.inr ⟨e'.1, e'.2, h' ▸ C.outerVert_mem_edge e'⟩⟩
  rcases h with hcyc | ⟨e, he, hve⟩
  · exact Or.inl hcyc
  · let e' : C.spikes := ⟨e, he⟩
    have hmem : v ∈ s(C.innerVert e', C.outerVert e') := by rwa [C.mk_innerVert_outerVert e']
    exact (Sym2.mem_iff.mp hmem).elim (fun hv ↦ Or.inl (hv ▸ C.innerVert_mem_cycle e'))
      fun hv ↦ Or.inr ⟨e', hv.symm⟩

end General

/-! #### Graph Isomorphism Transport -/

section GraphIso

variable {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- Pushforward of a crown with $k$ spikes along a graph isomorphism $\varphi : G \simeq_g H$. -/
def mapIso (φ : G ≃g H) (C : CrownWithSpikes G k) : CrownWithSpikes H k where
  base := φ C.base
  cycle := C.cycle.map φ.toHom
  isCycle := C.isCycle.map φ.injective
  spikes := C.spikes.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  card_spikes := (Finset.card_map _).trans C.card_spikes
  spikes_subset_edgeSet := by
    intro e' he'; rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
    have hedge := C.spikes_subset_edgeSet e he
    induction e using Sym2.ind with | h u v =>
      change s(φ u, φ v) ∈ H.edgeSet; rw [mem_edgeSet] at hedge ⊢
      exact φ.map_adj_iff.mpr hedge
  isMatching_spikes := by
    intro e₁' he₁' e₂' he₂' hne w ⟨hw₁, hw₂⟩
    rcases Finset.mem_map.mp he₁' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp he₂' with ⟨e₂, he₂, rfl⟩
    rcases Sym2.mem_map.mp hw₁ with ⟨v₁, hv₁, hφ₁⟩
    rcases Sym2.mem_map.mp hw₂ with ⟨v₂, hv₂, hφ₂⟩
    exact C.isMatching_spikes e₁ he₁ e₂ he₂ (fun h ↦ hne (congrArg (Sym2.map φ) h)) v₁
      ⟨hv₁, φ.injective (hφ₁.trans hφ₂.symm) ▸ hv₂⟩
  edgeDisjoint := by
    intro e' he' hmem; rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
    rw [Walk.edges_map, List.mem_map] at hmem; rcases hmem with ⟨e₀, he₀, heq⟩
    exact C.edgeDisjoint e he (Sym2.map.injective φ.injective heq ▸ he₀)
  unique_cycle_inc := by
    intro e' he'; rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
    rcases C.unique_cycle_inc e he with ⟨v, ⟨hvc, hve⟩, huniq⟩
    refine ⟨φ v, ⟨Walk.support_map φ.toHom C.cycle ▸ List.mem_map_of_mem hvc,
      Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩, fun w ⟨hwc, hwe⟩ ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hwc; rcases hwc with ⟨u₁, hu₁, rfl⟩
    rcases Sym2.mem_map.mp hwe with ⟨u₂, hu₂, hφ⟩
    exact congrArg φ (huniq u₁ ⟨hu₁, φ.injective hφ.symm ▸ hu₂⟩)

/-- Membership in `(C.mapIso φ).vertexSet` pulls back along `φ.symm`. -/
theorem mem_vertexSet_mapIso (φ : G ≃g H) (C : CrownWithSpikes G k) {w : W} :
    w ∈ (C.mapIso φ).vertexSet ↔ φ.symm w ∈ C.vertexSet := by
  simp only [mapIso, mem_vertexSet, Walk.support_map, List.mem_map, Finset.mem_map,
    Embedding.coeFn_mk]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨u, hu, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, hwe⟩
    · change φ.symm (φ u) ∈ C.cycle.support ∨ _; rw [φ.symm_apply_apply]; exact Or.inl hu
    · rcases Sym2.mem_map.mp hwe with ⟨u, hu, rfl⟩
      rw [φ.symm_apply_apply]; exact Or.inr ⟨e, he, hu⟩
  · rcases h with hc | ⟨e, he, hue⟩
    · exact Or.inl ⟨φ.symm w, hc, φ.apply_symm_apply w⟩
    · exact Or.inr ⟨Sym2.map φ e, ⟨e, he, rfl⟩,
        Sym2.mem_map.mpr ⟨φ.symm w, hue, φ.apply_symm_apply w⟩⟩

@[simp]
theorem card_vertexFinset_mapIso [Fintype V] [Fintype W] (φ : G ≃g H) (C : CrownWithSpikes G k) :
    #(C.mapIso φ).vertexFinset = #C.vertexFinset := by
  refine Finset.card_bij (fun w _ ↦ φ.symm w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ φ.symm.injective h) (fun v hv ↦ ⟨φ v, ?_, φ.symm_apply_apply v⟩)
  · rw [← Finset.mem_coe, coe_vertexFinset] at hw ⊢; exact (mem_vertexSet_mapIso φ C).mp hw
  · rw [← Finset.mem_coe, coe_vertexFinset, mem_vertexSet_mapIso, φ.symm_apply_apply]
    rwa [← Finset.mem_coe, coe_vertexFinset] at hv

end GraphIso

/-! #### Constructor from a Cycle and a Bipartite Matching Injection -/

section OfCycleAndMatching

variable {G : SimpleGraph V} {k : ℕ} {v₀ : V}

/-- Construct a crown with $k$ spikes in $G$ from a cycle `c`, a finite vertex set `A` of size $k$
disjoint from `c.support`, and an injection `f : A → V` sending each `a : A` to an adjacent vertex
`f a` on `c`. -/
def ofCycleAndMatching {c : G.Walk v₀ v₀} (hc : c.IsCycle) (A : Finset V)
    (hA_disj : ∀ a ∈ A, a ∉ c.support) (hA_card : #A = k) (f : A → V) (hf_inj : Injective f)
    (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) : CrownWithSpikes G k where
  base := v₀
  cycle := c
  isCycle := hc
  spikes := A.attach.map ⟨fun a ↦ s(a.1, f a), fun a₁ a₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact False.elim (hA_disj a₁.1 a₁.2 (h1 ▸ (hf a₂).1))⟩
  card_spikes := by rw [Finset.card_map, Finset.card_attach, hA_card]
  spikes_subset_edgeSet := by
    intro e he; rcases Finset.mem_map.mp he with ⟨a, _, rfl⟩
    change s(a.1, f a) ∈ G.edgeSet; rw [mem_edgeSet]; exact (hf a).2
  isMatching_spikes := by
    intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
    rcases Finset.mem_map.mp he₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨a₂, _, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg (fun a : A ↦ s(a.1, f a)) h)
    rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h2 | h2
    · exact ha_ne (Subtype.ext h2)
    · exact hA_disj a₁.1 a₁.2 (h2 ▸ (hf a₂).1)
    · exact hA_disj a₂.1 a₂.2 (h2.symm ▸ (hf a₁).1)
    · exact ha_ne (hf_inj h2)
  edgeDisjoint := by
    intro e he hmem; rcases Finset.mem_map.mp he with ⟨a, _, rfl⟩
    exact hA_disj a.1 a.2 (c.fst_mem_support_of_mem_edges hmem)
  unique_cycle_inc := by
    intro e he; rcases Finset.mem_map.mp he with ⟨a, _, rfl⟩
    refine ⟨f a, ⟨(hf a).1, Sym2.mem_mk_right _ _⟩, fun v ⟨hvc, hve⟩ ↦ ?_⟩
    exact (Sym2.mem_iff.mp hve).elim (fun hv ↦ False.elim (hA_disj a.1 a.2 (hv ▸ hvc))) id

@[simp] theorem base_ofCycleAndMatching {c : G.Walk v₀ v₀} (hc : c.IsCycle) (A : Finset V)
    (hA_disj : ∀ a ∈ A, a ∉ c.support) (hA_card : #A = k) (f : A → V) (hf_inj : Injective f)
    (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) :
    (ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf).base = v₀ := rfl
@[simp] theorem cycle_ofCycleAndMatching {c : G.Walk v₀ v₀} (hc : c.IsCycle) (A : Finset V)
    (hA_disj : ∀ a ∈ A, a ∉ c.support) (hA_card : #A = k) (f : A → V) (hf_inj : Injective f)
    (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) :
    (ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf).cycle = c := rfl
@[simp] theorem mem_spikes_ofCycleAndMatching {c : G.Walk v₀ v₀} (hc : c.IsCycle) (A : Finset V)
    (hA_disj : ∀ a ∈ A, a ∉ c.support) (hA_card : #A = k) (f : A → V) (hf_inj : Injective f)
    (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) {e : Sym2 V} :
    e ∈ (ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf).spikes ↔
      ∃ a : A, s(a.1, f a) = e := by
  simp only [ofCycleAndMatching, Finset.mem_map, Finset.mem_attach, true_and]; rfl
@[simp] theorem vertexSet_ofCycleAndMatching {c : G.Walk v₀ v₀} (hc : c.IsCycle) (A : Finset V)
    (hA_disj : ∀ a ∈ A, a ∉ c.support) (hA_card : #A = k) (f : A → V) (hf_inj : Injective f)
    (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) :
    (ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf).vertexSet =
      {v | v ∈ c.support} ∪ (A : Set V) := by
  ext v
  simp only [mem_vertexSet, cycle_ofCycleAndMatching, mem_spikes_ofCycleAndMatching,
    Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim Or.inl fun hvA ↦
    Or.inr ⟨s(v, f ⟨v, hvA⟩), ⟨⟨v, hvA⟩, rfl⟩, Sym2.mem_mk_left _ _⟩⟩
  rcases h with hcyc | ⟨_, ⟨a, rfl⟩, hv⟩
  · exact Or.inl hcyc
  · exact (Sym2.mem_iff.mp hv).elim (fun h1 ↦ Or.inr (h1 ▸ a.2)) fun h2 ↦ Or.inl (h2 ▸ (hf a).1)

/-- On a finite vertex type with decidable equality, the vertex finset of
`CrownWithSpikes.ofCycleAndMatching` is `c.support.toFinset ∪ A`. -/
@[simp]
theorem vertexFinset_ofCycleAndMatching [Fintype V] [DecidableEq V] {c : G.Walk v₀ v₀}
    (hc : c.IsCycle) (A : Finset V) (hA_disj : ∀ a ∈ A, a ∉ c.support) (hA_card : #A = k)
    (f : A → V) (hf_inj : Injective f) (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) :
    (ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf).vertexFinset =
      c.support.toFinset ∪ A := by
  ext v; rw [← Finset.mem_coe, coe_vertexFinset, vertexSet_ofCycleAndMatching]; simp

end OfCycleAndMatching

/-! #### Structural Identities for `CrownWithSpikes` -/

section StructuralIdentities

variable {G : SimpleGraph V} {k : ℕ} (C : CrownWithSpikes G k)

/-- Every crown's cycle has length at least $3$. -/
theorem three_le_length_cycle : 3 ≤ C.cycle.length := C.isCycle.three_le_length

private theorem mem_tail_support_iff {v : V} :
    v ∈ C.cycle.tail.support ↔ v ∈ C.cycle.support := by
  rw [← C.cycle.cons_support_tail C.isCycle.not_nil, List.mem_cons]
  exact ⟨Or.inr, fun h ↦ h.elim (fun hv ↦ hv ▸ C.cycle.tail.end_mem_support) id⟩

private theorem length_tail_support : C.cycle.tail.support.length = C.cycle.length := by
  rw [Walk.length_support, C.cycle.length_tail_add_one C.isCycle.not_nil]

/-- On a finite vertex type, a crown with $k$ spikes and cycle `C.cycle` has exactly
`C.cycle.length + k` vertices. -/
theorem card_vertexFinset [Fintype V] (C : CrownWithSpikes G k) :
    #C.vertexFinset = C.cycle.length + k := by
  classical
  let cycFinset : Finset V := C.cycle.tail.support.toFinset
  let outFinset : Finset V := Finset.univ.image C.outerVert
  have hdisj : Disjoint cycFinset outFinset := Finset.disjoint_left.mpr fun v hvc hvo ↦ by
    rw [List.mem_toFinset, C.mem_tail_support_iff] at hvc
    rcases Finset.mem_image.mp hvo with ⟨e, _, rfl⟩
    exact C.outerVert_notMem_cycle e hvc
  have hunion : C.vertexFinset = cycFinset ∪ outFinset := by
    ext v; rw [← Finset.mem_coe, coe_vertexFinset, C.vertexSet_eq_union_range_outerVert]
    simp [cycFinset, outFinset, C.mem_tail_support_iff]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    List.toFinset_card_of_nodup C.isCycle.isPath_tail.support_nodup, C.length_tail_support,
    Finset.card_image_of_injective _ C.outerVert_injective, Finset.card_univ, Fintype.card_coe,
    C.card_spikes]

/-- The vertex cardinality of `CrownWithSpikes.ofCycleAndMatching` equals `c.length + k`. -/
@[simp]
theorem card_vertexFinset_ofCycleAndMatching [Fintype V] {v₀ : V} {c : G.Walk v₀ v₀}
    (hc : c.IsCycle) (A : Finset V) (hA_disj : ∀ a ∈ A, a ∉ c.support) (hA_card : #A = k)
    (f : A → V) (hf_inj : Injective f) (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) :
    #(ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf).vertexFinset = c.length + k :=
  (ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf).card_vertexFinset

/-- The number of spikes $k$ of a crown never exceeds the length of its cycle. -/
theorem le_length_cycle (C : CrownWithSpikes G k) : k ≤ C.cycle.length := by
  classical
  have hsub : Finset.univ.image C.innerVert ⊆ C.cycle.tail.support.toFinset := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨e, _, rfl⟩
    exact List.mem_toFinset.mpr ((C.mem_tail_support_iff).mpr (C.innerVert_mem_cycle e))
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ C.innerVert_injective, Finset.card_univ,
    Fintype.card_coe, C.card_spikes,
    List.toFinset_card_of_nodup C.isCycle.isPath_tail.support_nodup,
    C.length_tail_support] at hle

/-- On a finite vertex type, a crown with $k$ spikes covers at least $2k$ vertices. -/
theorem two_mul_le_card_vertexFinset [Fintype V] (C : CrownWithSpikes G k) :
    2 * k ≤ #C.vertexFinset := by
  have := C.card_vertexFinset; have := C.le_length_cycle; omega

/-- On a finite vertex type, every crown covers at least $3$ vertices. -/
theorem three_le_card_vertexFinset [Fintype V] (C : CrownWithSpikes G k) :
    3 ≤ #C.vertexFinset := by
  have := C.card_vertexFinset; have := C.three_le_length_cycle; omega

end StructuralIdentities

end CrownWithSpikes

/-! ### 3. Paper Crown Predicates and Isomorphism Invariance -/

/-- `HasCrownWithSpikes G m k` asserts that the finite graph $G$ contains a crown on $m$ vertices
with $k$ spikes. -/
def HasCrownWithSpikes [Fintype V] (G : SimpleGraph V) (m k : ℕ) : Prop :=
  ∃ C : CrownWithSpikes G k, #C.vertexFinset = m

/-- Definitional unfolding of `HasCrownWithSpikes`. -/
theorem hasCrownWithSpikes_def [Fintype V] (G : SimpleGraph V) (m k : ℕ) :
    HasCrownWithSpikes G m k = ∃ C : CrownWithSpikes G k, #C.vertexFinset = m := rfl

@[simp, grind =] theorem hasCrownWithSpikes_iff [Fintype V] {G : SimpleGraph V} {m k : ℕ} :
    HasCrownWithSpikes G m k ↔ ∃ C : CrownWithSpikes G k, #C.vertexFinset = m := Iff.rfl

/-- `HasSpanningCrownWithSpikes G k` asserts that the finite graph $G$ contains a spanning crown
(covering all `Fintype.card V` vertices) with $k$ spikes. -/
def HasSpanningCrownWithSpikes [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasCrownWithSpikes G (Fintype.card V) k
/-- Definitional unfolding of `HasSpanningCrownWithSpikes`. -/
theorem hasSpanningCrownWithSpikes_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    HasSpanningCrownWithSpikes G k = HasCrownWithSpikes G (Fintype.card V) k := rfl
/-- Characterization of `HasSpanningCrownWithSpikes` via `HasCrownWithSpikes`. -/
theorem hasSpanningCrownWithSpikes_iff_hasCrownWithSpikes [Fintype V] {G : SimpleGraph V}
    {k : ℕ} : HasSpanningCrownWithSpikes G k ↔ HasCrownWithSpikes G (Fintype.card V) k := Iff.rfl

@[simp, grind =] theorem hasSpanningCrownWithSpikes_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    HasSpanningCrownWithSpikes G k ↔
      ∃ C : CrownWithSpikes G k, #C.vertexFinset = Fintype.card V := Iff.rfl
/-- Equivalence of `HasSpanningCrownWithSpikes` with `C.vertexFinset = Finset.univ`. -/
theorem hasSpanningCrownWithSpikes_iff_vertexFinset_eq_univ [Fintype V] {G : SimpleGraph V}
    {k : ℕ} :
    HasSpanningCrownWithSpikes G k ↔
      ∃ C : CrownWithSpikes G k, C.vertexFinset = Finset.univ := by
  simp_rw [hasSpanningCrownWithSpikes_iff, Finset.card_eq_iff_eq_univ]

/-- Graph isomorphisms preserve `HasCrownWithSpikes`. -/
theorem hasCrownWithSpikes_iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {m k : ℕ} :
    HasCrownWithSpikes G m k ↔ HasCrownWithSpikes H m k :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.mapIso φ, (C.card_vertexFinset_mapIso φ).trans hC⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.mapIso φ.symm, (C.card_vertexFinset_mapIso φ.symm).trans hC⟩⟩

/-- Graph isomorphisms preserve `HasSpanningCrownWithSpikes`. -/
theorem hasSpanningCrownWithSpikes_iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} :
    HasSpanningCrownWithSpikes G k ↔ HasSpanningCrownWithSpikes H k := by
  rw [hasSpanningCrownWithSpikes_def, hasSpanningCrownWithSpikes_def,
    Fintype.card_congr φ.toEquiv]
  exact hasCrownWithSpikes_iff_of_iso φ

/-- Monotonicity of `HasCrownWithSpikes` under subgraph inclusion $G \le H$. -/
theorem HasCrownWithSpikes.mono [Fintype V] {G H : SimpleGraph V} {m k : ℕ} (hGH : G ≤ H)
    (h : HasCrownWithSpikes G m k) : HasCrownWithSpikes H m k :=
  let ⟨C, hC⟩ := h; ⟨C.mono hGH, (C.vertexFinset_mono hGH).symm ▸ hC⟩

/-- Monotonicity of `HasSpanningCrownWithSpikes` under subgraph inclusion $G \le H$. -/
theorem HasSpanningCrownWithSpikes.mono [Fintype V] {G H : SimpleGraph V} {k : ℕ} (hGH : G ≤ H)
    (h : HasSpanningCrownWithSpikes G k) : HasSpanningCrownWithSpikes H k :=
  HasCrownWithSpikes.mono hGH h

/-- Construct `HasCrownWithSpikes G (c.length + k) k` directly from a cycle and a bipartite
matching injection. -/
theorem HasCrownWithSpikes.ofCycleAndMatching [Fintype V] {G : SimpleGraph V} {k : ℕ} {v₀ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) (A : Finset V) (hA_disj : ∀ a ∈ A, a ∉ c.support)
    (hA_card : #A = k) (f : A → V) (hf_inj : Injective f)
    (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) :
    HasCrownWithSpikes G (c.length + k) k :=
  ⟨CrownWithSpikes.ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf,
    CrownWithSpikes.card_vertexFinset_ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf⟩

/-- Construct `HasSpanningCrownWithSpikes G k` from a cycle `c` and a bipartite matching injection
on a vertex set `A` of size $k$ when `c.length + k = Fintype.card V`. -/
theorem HasSpanningCrownWithSpikes.ofCycleAndMatching [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (A : Finset V)
    (hA_disj : ∀ a ∈ A, a ∉ c.support) (hA_card : #A = k)
    (hlen : c.length + k = Fintype.card V) (f : A → V) (hf_inj : Injective f)
    (hf : ∀ a : A, f a ∈ c.support ∧ G.Adj a.1 (f a)) :
    HasSpanningCrownWithSpikes G k := by
  rw [hasSpanningCrownWithSpikes_def, ← hlen]
  exact HasCrownWithSpikes.ofCycleAndMatching hc A hA_disj hA_card f hf_inj hf

/-- Any $m$-vertex crown with $k$ spikes satisfies $k \le \lfloor m / 2 \rfloor$. -/
theorem HasCrownWithSpikes.spikes_le_div_two [Fintype V] {G : SimpleGraph V} {m k : ℕ}
    (h : HasCrownWithSpikes G m k) : k ≤ m / 2 := by
  rcases h with ⟨C, rfl⟩; have := C.two_mul_le_card_vertexFinset; omega
/-- Any $m$-vertex crown has $3 \le m$. -/
theorem HasCrownWithSpikes.three_le [Fintype V] {G : SimpleGraph V} {m k : ℕ}
    (h : HasCrownWithSpikes G m k) : 3 ≤ m := by
  rcases h with ⟨C, rfl⟩; exact C.three_le_card_vertexFinset
/-- Any graph admitting a spanning crown (with any number of spikes $k$) has at least $3$
vertices. -/
theorem HasCrownWithSpikes.three_le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasCrownWithSpikes G (Fintype.card V) k) : 3 ≤ Fintype.card V := h.three_le
/-- Any graph admitting a spanning crown (with any number of spikes $k$) has at least $3$
vertices. -/
theorem HasSpanningCrownWithSpikes.three_le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasSpanningCrownWithSpikes G k) : 3 ≤ Fintype.card V :=
  HasCrownWithSpikes.three_le_card h

end CrownDefs

/-! ### 4. Section 1 Crown-Square Hamiltonicity Theorem -/

section CrownSquareHamiltonian

variable {V : Type*}

namespace CrownWithSpikes

section CycleConstruction

variable {G : SimpleGraph V} {k : ℕ}

private noncomputable def spikeBlock (C : CrownWithSpikes G k) (v : V) : List V :=
  let _ := Classical.propDecidable
  if h : ∃ e : C.spikes, C.innerVert e = v then [v, C.outerVert h.choose] else [v]

private theorem spikeBlock_ne_nil (C : CrownWithSpikes G k) (v : V) : C.spikeBlock v ≠ [] := by
  classical dsimp only [spikeBlock]; split_ifs <;> simp

private theorem mem_spikeBlock_self (C : CrownWithSpikes G k) (v : V) : v ∈ C.spikeBlock v := by
  classical dsimp only [spikeBlock]; split_ifs <;> simp

private theorem nodup_spikeBlock (C : CrownWithSpikes G k) (v : V) : (C.spikeBlock v).Nodup := by
  classical
  dsimp only [spikeBlock]; split_ifs with h
  · rw [List.nodup_cons, List.mem_singleton]
    exact ⟨fun heq ↦ C.outerVert_ne_innerVert h.choose (heq.symm.trans h.choose_spec.symm),
      List.nodup_singleton _⟩
  · exact List.nodup_singleton v

private theorem graphPower_two_adj_of_adj {u v : V} (hadj : G.Adj u v) :
    (G.graphPower 2).Adj u v :=
  graphPower_adj.mpr ⟨hadj.ne, (edist_le hadj.toWalk).trans (by norm_num)⟩

private theorem graphPower_two_adj_of_adj_adj {u v w : V} (hne : u ≠ w)
    (huv : G.Adj u v) (hvw : G.Adj v w) : (G.graphPower 2).Adj u w :=
  graphPower_adj.mpr ⟨hne, (edist_le (Walk.cons huv (Walk.cons hvw Walk.nil))).trans (by simp)⟩

private theorem isChain_spikeBlock (C : CrownWithSpikes G k) (v : V) :
    (C.spikeBlock v).IsChain (G.graphPower 2).Adj := by
  classical
  dsimp only [spikeBlock]; split_ifs with h
  · rw [List.isChain_cons_cons]
    have hadj_vu := C.adj_innerVert_outerVert h.choose; rw [h.choose_spec] at hadj_vu
    exact ⟨graphPower_two_adj_of_adj hadj_vu, List.IsChain.singleton _⟩
  · exact List.IsChain.singleton v

private theorem isChain_spikeBlock_cons (C : CrownWithSpikes G k) {v w : V} {rest : List V}
    (hadj : G.Adj v w) (hw_cyc : w ∈ C.cycle.support)
    (hrest : (w :: rest).IsChain (G.graphPower 2).Adj) :
    (C.spikeBlock v ++ (w :: rest)).IsChain (G.graphPower 2).Adj := by
  classical
  dsimp only [spikeBlock]; split_ifs with h
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    have hadj_vu := C.adj_innerVert_outerVert h.choose; rw [h.choose_spec] at hadj_vu
    have hne_uw : C.outerVert h.choose ≠ w := fun heq ↦
      C.outerVert_notMem_cycle h.choose (heq ▸ hw_cyc)
    exact ⟨graphPower_two_adj_of_adj hadj_vu,
      graphPower_two_adj_of_adj_adj hne_uw hadj_vu.symm hadj, hrest⟩
  · simp only [List.singleton_append, List.isChain_cons_cons]
    exact ⟨graphPower_two_adj_of_adj hadj, hrest⟩

private theorem flatMap_spikeBlock_cons_eq (C : CrownWithSpikes G k) (v : V) (xs : List V) :
    ∃ rest : List V, (v :: xs).flatMap C.spikeBlock = v :: rest := by
  classical
  rw [List.flatMap_cons]; dsimp only [spikeBlock]; split_ifs with h
  · exact ⟨C.outerVert h.choose :: xs.flatMap C.spikeBlock, rfl⟩
  · exact ⟨xs.flatMap C.spikeBlock, rfl⟩

private theorem isChain_flatMap_spikeBlock (C : CrownWithSpikes G k) :
    ∀ {xs : List V}, xs.IsChain G.Adj → (∀ w ∈ xs, w ∈ C.cycle.support) →
      (xs.flatMap C.spikeBlock).IsChain (G.graphPower 2).Adj
  | [], _, _ => List.IsChain.nil
  | [v], _, _ => List.flatMap_singleton _ _ ▸ C.isChain_spikeBlock v
  | v :: w :: xs, hch, hmem => by
    rw [List.isChain_cons_cons] at hch
    have hih := isChain_flatMap_spikeBlock C hch.2 (fun z hz ↦ hmem z (List.mem_cons_of_mem v hz))
    rcases C.flatMap_spikeBlock_cons_eq w xs with ⟨rest, hrest_eq⟩
    rw [List.flatMap_cons, hrest_eq]; rw [hrest_eq] at hih
    exact C.isChain_spikeBlock_cons hch.1 (hmem w (List.mem_cons_of_mem v List.mem_cons_self)) hih

private theorem mem_spikeBlock_cases (C : CrownWithSpikes G k) {v x : V}
    (hx : x ∈ C.spikeBlock v) :
    x = v ∨ ∃ e : C.spikes, C.innerVert e = v ∧ x = C.outerVert e := by
  classical
  dsimp only [spikeBlock] at hx; split_ifs at hx with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim Or.inl fun hx' ↦ Or.inr ⟨h.choose, h.choose_spec, hx'⟩
  · exact Or.inl (List.mem_singleton.mp hx)

private theorem disjoint_spikeBlock (C : CrownWithSpikes G k) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ C.cycle.support) (hv₂ : v₂ ∈ C.cycle.support) (hne : v₁ ≠ v₂) :
    List.Disjoint (C.spikeBlock v₁) (C.spikeBlock v₂) := fun x hx₁ hx₂ ↦ by
  rcases C.mem_spikeBlock_cases hx₁ with rfl | ⟨e₁, he₁, rfl⟩ <;>
    rcases C.mem_spikeBlock_cases hx₂ with h2 | ⟨e₂, he₂, h2⟩
  · exact hne h2
  · exact C.outerVert_notMem_cycle e₂ (h2 ▸ hv₁)
  · exact C.outerVert_notMem_cycle e₁ (h2.symm ▸ hv₂)
  · exact hne (he₁.symm.trans (C.outerVert_injective h2 ▸ he₂))

/-- Every crown with $k$ spikes in $G$ determines a simple cycle in $G^2 = G.\mathrm{graphPower}\;2$
of length `C.cycle.length + k` whose support is precisely `C.vertexSet`. -/
theorem exists_isCycle_graphPower_two (C : CrownWithSpikes G k) :
    ∃ (v : V) (p : (G.graphPower 2).Walk v v),
      p.IsCycle ∧ p.length = C.cycle.length + k ∧ {x | x ∈ p.support} = C.vertexSet := by
  classical
  let L : List V := C.cycle.tail.support
  let S : List V := L.flatMap C.spikeBlock
  have hL_ne : L ≠ [] := C.cycle.tail.support_ne_nil
  rcases C.flatMap_spikeBlock_cons_eq (L.head hL_ne) L.tail with ⟨rest0, hS_cons⟩
  have hS_eq_cons : S = L.head hL_ne :: rest0 := by
    change L.flatMap C.spikeBlock = L.head hL_ne :: rest0
    conv_lhs => rw [← List.cons_head_tail hL_ne]
    exact hS_cons
  have hS_ne : S ≠ [] := by rw [hS_eq_cons]; simp
  have hS_head : S.head hS_ne = C.cycle.snd := by
    simp only [hS_eq_cons, List.head_cons]; exact Walk.head_support C.cycle.tail
  have hL_mem : ∀ w ∈ L, w ∈ C.cycle.support := fun w hw ↦ (C.mem_tail_support_iff).mp hw
  have hS_chain : S.IsChain (G.graphPower 2).Adj :=
    isChain_flatMap_spikeBlock C C.cycle.tail.isChain_adj_support hL_mem
  have hS_nodup : S.Nodup := List.nodup_flatMap.mpr ⟨fun v _ ↦ C.nodup_spikeBlock v,
    C.isCycle.isPath_tail.support_nodup.pairwise_of_forall_ne fun v₁ hv₁ v₂ hv₂ hne ↦
      C.disjoint_spikeBlock (hL_mem v₁ hv₁) (hL_mem v₂ hv₂) hne⟩
  have hS_mem : ∀ x : V, x ∈ S ↔ x ∈ C.vertexSet := fun x ↦ by
    rw [C.vertexSet_eq_union_range_outerVert, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range]
    simp only [S, List.mem_flatMap]
    refine ⟨fun ⟨v, hvL, hxv⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases C.mem_spikeBlock_cases hxv with rfl | ⟨e, _, rfl⟩
      · exact Or.inl (hL_mem x hvL)
      · exact Or.inr ⟨e, rfl⟩
    · rcases hx with hx_cyc | ⟨e, rfl⟩
      · exact ⟨x, (C.mem_tail_support_iff).mpr hx_cyc, C.mem_spikeBlock_self x⟩
      · refine ⟨C.innerVert e, (C.mem_tail_support_iff).mpr (C.innerVert_mem_cycle e), ?_⟩
        dsimp only [spikeBlock]; split_ifs with hex
        · simp [C.innerVert_injective hex.choose_spec]
        · exact False.elim (hex ⟨e, rfl⟩)
  have hS_len : S.length = C.cycle.length + k := by
    have hfin_eq : S.toFinset = L.toFinset ∪ Finset.univ.image C.outerVert := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        hS_mem, C.vertexSet_eq_union_range_outerVert, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_range, L, C.mem_tail_support_iff]
    have hdisj : Disjoint L.toFinset (Finset.univ.image C.outerVert) :=
      Finset.disjoint_left.mpr fun u huL huo ↦ by
        rw [List.mem_toFinset] at huL; rcases Finset.mem_image.mp huo with ⟨e, _, rfl⟩
        exact C.outerVert_notMem_cycle e (hL_mem (C.outerVert e) huL)
    rw [← List.toFinset_card_of_nodup hS_nodup, hfin_eq, Finset.card_union_of_disjoint hdisj,
      List.toFinset_card_of_nodup C.isCycle.isPath_tail.support_nodup, C.length_tail_support,
      Finset.card_image_of_injective _ C.outerVert_injective, Finset.card_univ, Fintype.card_coe,
      C.card_spikes]
  have hwrap : (G.graphPower 2).Adj (S.head hS_ne) (S.getLast hS_ne) := by
    have hL_split : L = L.dropLast ++ [C.base] := by
      have hlast : L.getLast hL_ne = C.base := Walk.getLast_support C.cycle.tail
      conv_lhs => rw [← List.dropLast_append_getLast hL_ne, hlast]
    have hS_split : S = L.dropLast.flatMap C.spikeBlock ++ C.spikeBlock C.base := by
      change L.flatMap C.spikeBlock = L.dropLast.flatMap C.spikeBlock ++ C.spikeBlock C.base
      conv_lhs => rw [hL_split]
      rw [List.flatMap_append, List.flatMap_singleton]
    have hlast_eq : S.getLast hS_ne =
        (C.spikeBlock C.base).getLast (C.spikeBlock_ne_nil C.base) := by
      simp only [hS_split, List.getLast_append_of_ne_nil _ (C.spikeBlock_ne_nil C.base)]
    rw [hS_head, hlast_eq]
    have hadj_bs : G.Adj C.base C.cycle.snd := C.cycle.adj_snd C.isCycle.not_nil
    have hsnd_mem : C.cycle.snd ∈ C.cycle.support :=
      hL_mem C.cycle.snd (by rw [← Walk.head_support C.cycle.tail]; exact List.head_mem hL_ne)
    dsimp only [spikeBlock]; split_ifs with h
    · simp only [List.getLast_cons_cons, List.getLast_singleton]
      have hadj_bu := C.adj_innerVert_outerVert h.choose; rw [h.choose_spec] at hadj_bu
      exact graphPower_two_adj_of_adj_adj
        (fun heq ↦ C.outerVert_notMem_cycle h.choose (heq ▸ hsnd_mem)) hadj_bs.symm hadj_bu
    · simp only [List.getLast_singleton]; exact graphPower_two_adj_of_adj hadj_bs.symm
  let q : (G.graphPower 2).Walk (S.head hS_ne) (S.getLast hS_ne) := Walk.ofSupport S hS_ne hS_chain
  have hq_path : q.IsPath := Walk.IsPath.mk' (by rwa [Walk.support_ofSupport])
  let p : (G.graphPower 2).Walk (S.head hS_ne) (S.head hS_ne) := Walk.cons hwrap q.reverse
  have h3 := C.three_le_length_cycle
  have hp_len : p.length = C.cycle.length + k := by
    simp only [p, q, Walk.length_cons, Walk.length_reverse, Walk.length_ofSupport, hS_len]; omega
  have hp_cyc : p.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp only [p, Walk.tail_cons]; exact (Walk.isPath_copy _ _ _).mpr hq_path.reverse,
      by omega⟩
  refine ⟨S.head hS_ne, p, hp_cyc, hp_len, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, p, q, Walk.support_cons, Walk.support_reverse,
    Walk.support_ofSupport, List.mem_cons, List.mem_reverse, hS_mem]
  exact ⟨fun hx ↦ hx.elim (fun h ↦ (hS_mem _).mp (h ▸ List.head_mem hS_ne)) id, Or.inr⟩

/-- Every crown with $k$ spikes in $G$ embeds `cycleGraph (C.cycle.length + k)` into
$G^2 = G.\mathrm{graphPower}\;2$. -/
theorem cycleGraph_isContained_graphPower_two (C : CrownWithSpikes G k) :
    cycleGraph (C.cycle.length + k) ⊑ G.graphPower 2 := by
  have h3 : 2 < C.cycle.length + k := by have := C.three_le_length_cycle; omega
  rcases C.exists_isCycle_graphPower_two with ⟨v, p, hp, hlen, _⟩
  exact (cycleGraph_isContained_iff h3).mpr ⟨v, p, hp, hlen⟩

end CycleConstruction

end CrownWithSpikes

/-- If $G$ contains an $m$-vertex crown with $k$ spikes, then `cycleGraph m` embeds into
$G^2 = G.\mathrm{graphPower}\;2$. -/
theorem HasCrownWithSpikes.cycleGraph_isContained_graphPower_two [Fintype V]
    {G : SimpleGraph V} {m k : ℕ} (h : HasCrownWithSpikes G m k) :
    cycleGraph m ⊑ G.graphPower 2 := by
  rcases h with ⟨C, rfl⟩; rw [C.card_vertexFinset]; exact C.cycleGraph_isContained_graphPower_two

/-- If a finite graph $G$ contains a spanning crown with $k$ spikes (for any $k : \mathbb{N}$),
then its square $G^2 = G.\mathrm{graphPower}\;2$ contains a Hamiltonian cycle. -/
theorem HasCrownWithSpikes.exists_isHamiltonianCycle_graphPower_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (h : HasCrownWithSpikes G (Fintype.card V) k) :
    ∃ v : V, ∃ p : (G.graphPower 2).Walk v v, p.IsHamiltonianCycle := by
  rcases h with ⟨C, hC⟩; rw [Finset.card_eq_iff_eq_univ] at hC
  rcases C.exists_isCycle_graphPower_two with ⟨v, p, hp, _, hsupp⟩
  refine ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, fun w ↦ ?_⟩⟩
  have hw_fin : w ∈ C.vertexFinset := hC ▸ Finset.mem_univ w
  have hw_set : w ∈ C.vertexSet := by rwa [← C.coe_vertexFinset, Finset.mem_coe]
  change w ∈ {x | x ∈ p.support}; rwa [hsupp]

/-- If a finite graph $G$ contains a spanning crown with $k$ spikes (for any $k : \mathbb{N}$),
then its square $G^2 = G.\mathrm{graphPower}\;2$ is Hamiltonian. -/
theorem HasCrownWithSpikes.isHamiltonian_graphPower_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (h : HasCrownWithSpikes G (Fintype.card V) k) :
    (G.graphPower 2).IsHamiltonian :=
  (isHamiltonian_iff_cycleGraph_isContained h.three_le_card).mpr
    h.cycleGraph_isContained_graphPower_two

/-- If a finite graph $G$ contains a spanning crown with $k$ spikes, then
$G^2 = G.\mathrm{graphPower}\;2$ contains a Hamiltonian cycle. -/
theorem HasSpanningCrownWithSpikes.exists_isHamiltonianCycle_graphPower_two
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (h : HasSpanningCrownWithSpikes G k) :
    ∃ v : V, ∃ p : (G.graphPower 2).Walk v v, p.IsHamiltonianCycle :=
  HasCrownWithSpikes.exists_isHamiltonianCycle_graphPower_two h

/-- If a finite graph $G$ contains a spanning crown with $k$ spikes, then
$G^2 = G.\mathrm{graphPower}\;2$ is Hamiltonian. -/
theorem HasSpanningCrownWithSpikes.isHamiltonian_graphPower_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (h : HasSpanningCrownWithSpikes G k) :
    (G.graphPower 2).IsHamiltonian :=
  HasCrownWithSpikes.isHamiltonian_graphPower_two h

end CrownSquareHamiltonian

/-! ### 5. Concrete 6-Vertex 3-Spike Crown Benchmark Witness -/

section CrownSixWitness

/-- The concrete 6-vertex 3-spike crown graph on `Fin 6`, formed by the triangle `{0, 1, 2}`
together with the three pendant spikes `{0, 3}`, `{1, 4}`, and `{2, 5}`. -/
def crownSixGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ u.val + 3 = v.val ∨ v.val + 3 = u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by omega⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `crownSixGraph`. -/
theorem crownSixGraph_def :
    crownSixGraph.Adj = fun u v : Fin 6 ↦
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ u.val + 3 = v.val ∨ v.val + 3 = u.val) := rfl

@[simp, grind =] theorem crownSixGraph_adj {u v : Fin 6} :
    crownSixGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ u.val + 3 = v.val ∨ v.val + 3 = u.val) := Iff.rfl

/-- Decidable adjacency on `crownSixGraph`. -/
instance instDecidableRelCrownSixGraphAdj : DecidableRel crownSixGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ u.val + 3 = v.val ∨ v.val + 3 = u.val)))

private def crownSixTriangle : crownSixGraph.Walk 0 0 :=
  Walk.cons (by decide : crownSixGraph.Adj 0 1)
    (Walk.cons (by decide : crownSixGraph.Adj 1 2)
      (Walk.cons (by decide : crownSixGraph.Adj 2 0) Walk.nil))

/-- `crownSixGraph` contains a 6-vertex crown with 3 spikes. -/
theorem hasCrownWithSpikes_crownSixGraph : HasCrownWithSpikes crownSixGraph 6 3 := by
  have hc : crownSixTriangle.IsCycle :=
    (Walk.isCycle_def crownSixTriangle).mpr ⟨⟨by decide⟩, by decide, by decide⟩
  let A : Finset (Fin 6) := {3, 4, 5}
  have hA_disj : ∀ a ∈ A, a ∉ crownSixTriangle.support := by
    intro a ha; simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  let f : A → Fin 6 := fun a ↦ ⟨a.1.val - 3, by omega⟩
  have hf_inj : Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [f]
  have hf : ∀ a : A, f a ∈ crownSixTriangle.support ∧ crownSixGraph.Adj a.1 (f a) := by
    rintro ⟨a, ha⟩; simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [f, crownSixTriangle, crownSixGraph_adj]
  exact HasCrownWithSpikes.ofCycleAndMatching hc A hA_disj (by decide) f hf_inj hf

/-- `crownSixGraph` admits a spanning crown with 3 spikes. -/
theorem hasSpanningCrownWithSpikes_crownSixGraph :
    HasSpanningCrownWithSpikes crownSixGraph 3 := by
  rw [hasSpanningCrownWithSpikes_def, Fintype.card_fin]; exact hasCrownWithSpikes_crownSixGraph

/-- `crownSixGraph` is not Hamiltonian (each pendant vertex `3, 4, 5` has degree $1$). -/
theorem not_isHamiltonian_crownSixGraph : ¬ crownSixGraph.IsHamiltonian := by
  intro hH
  obtain ⟨p, hp⟩ := hH.exists_isHamiltonianCycle (3 : Fin 6)
  have hlen : p.length = 6 := by simpa using hp.length_eq
  have hadj1 : crownSixGraph.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
  have hadj5 : crownSixGraph.Adj (p.getVert 5) (p.getVert 6) := p.adj_getVert_succ (by omega)
  rw [Walk.getVert_zero] at hadj1
  have hp6 : p.getVert p.length = 3 := Walk.getVert_length p
  rw [hlen] at hp6; rw [hp6] at hadj5
  have hv1 : p.getVert 1 = 0 := by have := crownSixGraph_adj.mp hadj1; ext; dsimp; omega
  have hv5 : p.getVert 5 = 0 := by have := crownSixGraph_adj.mp hadj5; ext; dsimp; omega
  have hnodup : p.support.tail.Nodup := hp.isCycle.support_nodup
  have hlen_tail : p.support.tail.length = 6 := by simp [Walk.length_support, hlen]
  have heq04 : p.support.tail[0]'(by omega) = p.support.tail[4]'(by omega) := by
    rw [List.getElem_tail, List.getElem_tail, Walk.support_getElem_eq_getVert,
      Walk.support_getElem_eq_getVert, hv1, hv5]
  have h04 := (List.Nodup.getElem_inj_iff hnodup).mp heq04
  omega

/-- The square `(crownSixGraph.graphPower 2)` of the 6-vertex 3-spike crown graph is
Hamiltonian. -/
theorem isHamiltonian_graphPower_two_crownSixGraph :
    (crownSixGraph.graphPower 2).IsHamiltonian :=
  hasSpanningCrownWithSpikes_crownSixGraph.isHamiltonian_graphPower_two

end CrownSixWitness

end Papers.arxiv_2305_08442
