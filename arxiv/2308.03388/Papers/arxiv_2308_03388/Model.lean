module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joni Driessen, Joost de Kruijf, Joachim
   Arts, Geert-Jan van Houtum, "Optimal Design of Lines Replaceable Units", arXiv:2308.03388 (v1),
   https://arxiv.org/abs/2308.03388. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Optimization.IntegerProgramming.TotallyBalanced
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Tactic.Linarith

/-!
# System Representation, Disassembly Precedence, and the LRU Design Optimization Model

This module formalizes Section 2
and the foundational set-partitioning objects of Section 3 of
Driessen, de Kruijff, Arts, and van Houtum, *Optimal Design of Line Replaceable Units*
(`arXiv:2308.03388v1`):

- **Connection and precedence graphs**: a finite simple graph `G : SimpleGraph V` of parts and
  connections together with an acyclic precedence digraph `D : Digraph G.edgeSet` whose arcs only
  link adjacent connections sharing a common endpoint (`IsAdjacentEdgePrecedence G D`), plus the
  disconnected-component non-interaction property noted in Section 2.2 (`main4.tex:419`).
- **Successor sets, boundary edges, and disassembly sets**: the successor closure
  `successorEdges D e` ($H(e)$), boundary edge set `boundaryEdges G Q` ($B(Q)$), total disassembly
  set `disassemblyEdges G D Q` ($\Gamma(Q) = \bigcup_{e \in B(Q)} H(e)$), and relative disassembly
  difference `extraDisassemblyEdges G D X Y` ($\mathcal{F}(X, Y) = \Gamma(X) \setminus \Gamma(Y)$).
- **Symmetric submodularity of disassembly cost**: `disassemblyCost_compl`,
  `disassemblyEdges_union_inter_subset_union`, `disassemblyEdges_union_inter_subset_inter` (under
  `IsAdjacentEdgePrecedence`), and `disassemblyCost_union_add_inter_le`.
- **Failure-rate superadditivity and repair/testing cost invariance**: `IsFailureRateFn` (repairing
  the `R = T = ∅` boundary discrepancy of `main4.tex:411` by setting `λ(∅) = 0` and `λ(Q) > 0` on
  nonempty `Q`), `IsAdditiveFailureRate`, LRU cost `lruCost`, partition
  objective `partitionCost`, `IsOptimalLRUDesign`, and Remark 1
  (`\label{rem:repair_LRU}`, `repairTotalCost_sub_eq_partitionCost_sub`).
- **Connectedness of optimal LRUs**: every LRU in an optimal partition
  `S*` induces a connected subgraph of `G` (`isConnected_induce_of_isOptimalLRUDesign`), and every
  optimal solution `x*` to the relaxed master program `LPM` has induced-connected support
  (`isConnected_induce_of_isLPMOptimal`).
- **Master problem (`M`) and LP relaxation (`LPM`)**: `{0, 1}` column incidence matrix
  `lruIncidenceMatrix V`, set-partitioning polytope `(lruIncidenceMatrix V).setPartitionPolyhedron`,
  master objective `lpmObj`, `IsMasterFeasible`, `IsMasterOptimal`, `IsLPMFeasible`, `IsLPMOptimal`,
  and exact correspondence between `Finpartition Finset.univ` and `{0, 1}` solutions of `M`.

## Main declarations

- `Papers.arxiv_2308_03388.IsAdjacentEdgePrecedence`, `Papers.arxiv_2308_03388.successorEdges`,
  `Papers.arxiv_2308_03388.boundaryEdges`, `Papers.arxiv_2308_03388.disassemblyEdges`,
  `Papers.arxiv_2308_03388.extraDisassemblyEdges`, `Papers.arxiv_2308_03388.disassemblyCost`
- `Papers.arxiv_2308_03388.disassemblyCost_compl`,
  `Papers.arxiv_2308_03388.disassemblyEdges_union_inter_subset_inter`,
  `Papers.arxiv_2308_03388.disassemblyCost_union_add_inter_le`
- `Papers.arxiv_2308_03388.IsFailureRateFn`, `Papers.arxiv_2308_03388.IsAdditiveFailureRate`,
  `Papers.arxiv_2308_03388.lruCost`, `Papers.arxiv_2308_03388.partitionCost`,
  `Papers.arxiv_2308_03388.IsOptimalLRUDesign`,
  `Papers.arxiv_2308_03388.exists_isOptimalLRUDesign`,
  `Papers.arxiv_2308_03388.repairTotalCost_sub_eq_partitionCost_sub`
- `Papers.arxiv_2308_03388.inducedComponents`,
  `Papers.arxiv_2308_03388.isConnected_induce_of_isOptimalLRUDesign`,
  `Papers.arxiv_2308_03388.isConnected_induce_of_isLPMOptimal`
- `Papers.arxiv_2308_03388.lruIncidenceMatrix`, `Papers.arxiv_2308_03388.lpmObj`,
  `Papers.arxiv_2308_03388.IsMasterFeasible`, `Papers.arxiv_2308_03388.IsMasterOptimal`,
  `Papers.arxiv_2308_03388.IsLPMFeasible`, `Papers.arxiv_2308_03388.IsLPMOptimal`,
  `Papers.arxiv_2308_03388.finpartitionToMasterVec`,
  `Papers.arxiv_2308_03388.masterVecToFinpartition`

## Source correspondence

- `main4.tex` (`arXiv:2308.03388v1`):
  - Section 2.2 (`\label{sec:optimization_model}`, lines 406–486): `\label{eq:cost_LRU}`, Lemma
    1, Remark 1.
  - Section 3 (`\label{sec:analysis_cg}`, lines 491–542): `\label{eq:mp1}`,
    and line 551 (induced connectedness of LRUs in any optimal `LPM` solution).

## Formalization Notes

- In `main4.tex` line 411 (`arXiv:2308.03388v1`), the failure rate is typed as
  `λ : 2^V → ℝ_+` with `ℝ_+ = {x ∈ ℝ | x > 0}` and superadditivity
  `λ(R) + λ(T) ≤ λ(R ∪ T)` for all disjoint `R, T ⊆ V`. At `R = T = ∅`, this literally yields
  `2 λ(∅) ≤ λ(∅)`, i.e. `λ(∅) ≤ 0`, contradicting `λ(∅) > 0` (witnessed in
  `ErrataCounterexamples.lean`). `IsFailureRateFn` repairs this boundary convention cleanly by
  requiring `λ(∅) = 0`, `λ(Q) > 0` for all nonempty `Q`, and superadditivity on all disjoint pairs.
- In `main4.tex` line 417 (`arXiv:2308.03388v1`), the prose remarks that `H(e)` is a directed tree
  rooted at `e`. Because acyclic precedence digraphs on adjacent edges can contain undirected
  diamonds or triangles (including Figure 2 of the paper itself), `successorEdges D e` is formalized
  directly as the reachable edge set `{e' | ReflTransGen D.Adj e e'}` without assuming tree
  structure.
-/

@[expose] public section

namespace Papers.arxiv_2308_03388

open Finset Relation
open scoped Matrix

/-! ### System graphs, precedence arcs, successor sets, and disassembly edges -/

section PrecedenceWalks

variable {V : Type*}

/-- Every directed arc `(e₁, e₂)` of the precedence digraph `D` on `G.edgeSet` connects distinct
adjacent edges of `G` that share a common vertex (`({u, v}, {v, x}) ∈ A` with `u ≠ v` and
`v ≠ x`). -/
def IsAdjacentEdgePrecedence (G : SimpleGraph V) (D : Digraph G.edgeSet) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, D.Adj e₁ e₂ → e₁ ≠ e₂ ∧ ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)

/-- Definitional unfolding of `IsAdjacentEdgePrecedence`. -/
lemma isAdjacentEdgePrecedence_def (G : SimpleGraph V) (D : Digraph G.edgeSet) :
    IsAdjacentEdgePrecedence G D =
      ∀ ⦃e₁ e₂ : G.edgeSet⦄,
        D.Adj e₁ e₂ → e₁ ≠ e₂ ∧ ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) :=
  rfl

/-- Characterization of `IsAdjacentEdgePrecedence`. -/
@[simp, grind =]
lemma isAdjacentEdgePrecedence_iff {G : SimpleGraph V} {D : Digraph G.edgeSet} :
    IsAdjacentEdgePrecedence G D ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄,
        D.Adj e₁ e₂ → e₁ ≠ e₂ ∧ ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) :=
  Iff.rfl

/-- Empty precedence digraphs trivially satisfy `IsAdjacentEdgePrecedence`. -/
theorem isAdjacentEdgePrecedence_bot (G : SimpleGraph V) :
    IsAdjacentEdgePrecedence G (⊥ : Digraph G.edgeSet) :=
  fun _ _ h ↦ False.elim h

/-- Under `IsAdjacentEdgePrecedence G D`, the endpoints of any two edges linked by a directed
precedence walk lie in the same connected component of `G`. -/
theorem connectedComponentMk_eq_of_reflTransGen {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {e₁ e₂ : G.edgeSet} (hwalk : ReflTransGen D.Adj e₁ e₂)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (e₁ : Sym2 V)) (hu₂ : u₂ ∈ (e₂ : Sym2 V)) :
    G.connectedComponentMk u₁ = G.connectedComponentMk u₂ := by
  have edge_cc : ∀ {e : G.edgeSet} {a b : V},
      a ∈ (e : Sym2 V) → b ∈ (e : Sym2 V) →
        G.connectedComponentMk a = G.connectedComponentMk b := by
    intro ⟨e, he⟩ a b ha hb
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeSet.mp he
      have hcc : G.connectedComponentMk x = G.connectedComponentMk y :=
        SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
      · rfl
      · exact hcc
      · exact hcc.symm
      · rfl
  induction hwalk generalizing u₂ with
  | refl => exact edge_cc hu₁ hu₂
  | @tail eMid eEnd _ hstep ih =>
    obtain ⟨_, v, hvMid, hvEnd⟩ := hadj hstep
    exact (ih hvMid).trans (edge_cc hvEnd hu₂)

/-- Predicate stating that an edge `e : Sym2 V` crosses the boundary of `Q : Finset V` (one endpoint
in `Q`, the other outside `Q`). -/
def CrossesBoundary (Q : Finset V) (e : Sym2 V) : Prop :=
  ∃ u v : V, e = s(u, v) ∧ u ∈ Q ∧ v ∉ Q

/-- Definitional unfolding of `CrossesBoundary`. -/
lemma crossesBoundary_def (Q : Finset V) (e : Sym2 V) :
    CrossesBoundary Q e = ∃ u v : V, e = s(u, v) ∧ u ∈ Q ∧ v ∉ Q :=
  rfl

/-- Characterization of `CrossesBoundary`. -/
@[simp, grind =]
lemma crossesBoundary_iff {Q : Finset V} {e : Sym2 V} :
    CrossesBoundary Q e ↔ ∃ u v : V, e = s(u, v) ∧ u ∈ Q ∧ v ∉ Q :=
  Iff.rfl

/-- Neither `∅` nor any full set containing all endpoints has boundary crossings on `∅`. -/
theorem not_crossesBoundary_empty (e : Sym2 V) : ¬ CrossesBoundary (∅ : Finset V) e := by
  rintro ⟨_, _, -, hu, -⟩; exact Finset.notMem_empty _ hu

end PrecedenceWalks

section DisassemblyFinsets

variable {V : Type*} [Fintype V]

/-- `CrossesBoundary` is invariant under complementation `Finset.univ \ Q`. -/
theorem crossesBoundary_sdiff_univ [DecidableEq V] (Q : Finset V) (e : Sym2 V) :
    CrossesBoundary (Finset.univ \ Q) e ↔ CrossesBoundary Q e := by
  simp only [crossesBoundary_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact ⟨fun ⟨u, v, he, hu, hv⟩ ↦ ⟨v, u, he.trans Sym2.eq_swap, hv, hu⟩,
    fun ⟨u, v, he, hu, hv⟩ ↦ ⟨v, u, he.trans Sym2.eq_swap, hv, hu⟩⟩

theorem not_crossesBoundary_univ (e : Sym2 V) : ¬ CrossesBoundary (Finset.univ : Finset V) e := by
  rintro ⟨_, _, -, -, hv⟩; exact hv (Finset.mem_univ _)

/-- The successor edge set $H(e) \subseteq E$ of all connections (including `e` itself) that must be
broken in order to disconnect `e` under precedence digraph `D`. -/
noncomputable def successorEdges {G : SimpleGraph V} (D : Digraph G.edgeSet)
    (e : G.edgeSet) : Finset G.edgeSet :=
  have := Classical.decPred fun e' : G.edgeSet ↦ ReflTransGen D.Adj e e'
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  Finset.univ.filter fun e' ↦ ReflTransGen D.Adj e e'

/-- Definitional characterization of membership in `successorEdges D e`. -/
@[simp, grind =]
theorem mem_successorEdges_iff {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {e e' : G.edgeSet} :
    e' ∈ successorEdges D e ↔ ReflTransGen D.Adj e e' := by
  classical
  simp [successorEdges]

/-- Every edge belongs to its own successor set $e \in H(e)$. -/
theorem self_mem_successorEdges {G : SimpleGraph V} (D : Digraph G.edgeSet) (e : G.edgeSet) :
    e ∈ successorEdges D e :=
  mem_successorEdges_iff.mpr .refl

/-- Transitivity of `successorEdges`: if $e_2 \in H(e_1)$ then $H(e_2) \subseteq H(e_1)$. -/
theorem successorEdges_subset_of_mem {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {e₁ e₂ : G.edgeSet} (h : e₂ ∈ successorEdges D e₁) :
    successorEdges D e₂ ⊆ successorEdges D e₁ :=
  fun _ he₃ ↦ mem_successorEdges_iff.mpr
    ((mem_successorEdges_iff.mp h).trans (mem_successorEdges_iff.mp he₃))

/-- When the precedence digraph is empty (`⊥`), `successorEdges ⊥ e = {e}`. -/
@[simp]
theorem successorEdges_bot {G : SimpleGraph V} (e : G.edgeSet) :
    successorEdges (⊥ : Digraph G.edgeSet) e = {e} := by
  ext e'
  simp only [mem_successorEdges_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  induction h with
  | refl => rfl
  | tail _ hadj => exact False.elim hadj

/-- The boundary edge set $B(Q) = \{\{u, v\} \in E : u \in Q, v \in V \setminus Q\}$ of connections
crossing the boundary of `Q`. -/
noncomputable def boundaryEdges (G : SimpleGraph V) (Q : Finset V) : Finset G.edgeSet :=
  have := Classical.decPred fun e : G.edgeSet ↦ CrossesBoundary Q (e : Sym2 V)
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  Finset.univ.filter fun e ↦ CrossesBoundary Q (e : Sym2 V)

/-- Membership in `boundaryEdges G Q` ($B(Q)$). -/
@[simp, grind =]
theorem mem_boundaryEdges_iff {G : SimpleGraph V} {Q : Finset V} {e : G.edgeSet} :
    e ∈ boundaryEdges G Q ↔ ∃ u v : V, (e : Sym2 V) = s(u, v) ∧ u ∈ Q ∧ v ∉ Q := by
  classical
  simp [boundaryEdges]

@[simp]
theorem boundaryEdges_empty (G : SimpleGraph V) : boundaryEdges G (∅ : Finset V) = ∅ := by
  ext e; simp

@[simp]
theorem boundaryEdges_univ (G : SimpleGraph V) : boundaryEdges G (Finset.univ : Finset V) = ∅ := by
  ext e; simp

/-- Complementation symmetry $B(V \setminus Q) = B(Q)$. -/
@[simp]
theorem boundaryEdges_compl [DecidableEq V] (G : SimpleGraph V) (Q : Finset V) :
    boundaryEdges G (Finset.univ \ Q) = boundaryEdges G Q := by
  ext e
  simp only [mem_boundaryEdges_iff, ← crossesBoundary_iff, crossesBoundary_sdiff_univ]

/-- The disassembly edge set $\Gamma(Q) = \bigcup_{e \in B(Q)} H(e)$ of all connections that must be
broken in order to remove and replace LRU `Q`. -/
noncomputable def disassemblyEdges (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (Q : Finset V) : Finset G.edgeSet :=
  have := Classical.decEq G.edgeSet
  (boundaryEdges G Q).biUnion (successorEdges D)

/-- Membership in `disassemblyEdges G D Q` ($\Gamma(Q)$). -/
@[simp, grind =]
theorem mem_disassemblyEdges_iff {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {Q : Finset V} {e : G.edgeSet} :
    e ∈ disassemblyEdges G D Q ↔ ∃ b ∈ boundaryEdges G Q, e ∈ successorEdges D b := by
  classical
  simp [disassemblyEdges]

/-- Every boundary edge of `Q` belongs to $\Gamma(Q)$: $B(Q) \subseteq \Gamma(Q)$. -/
theorem boundaryEdges_subset_disassemblyEdges (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (Q : Finset V) :
    boundaryEdges G Q ⊆ disassemblyEdges G D Q :=
  fun e he ↦ mem_disassemblyEdges_iff.mpr ⟨e, he, self_mem_successorEdges D e⟩

/-- When `D = ⊥`, $\Gamma(Q) = B(Q)$. -/
@[simp]
theorem disassemblyEdges_bot (G : SimpleGraph V) (Q : Finset V) :
    disassemblyEdges G (⊥ : Digraph G.edgeSet) Q = boundaryEdges G Q := by
  classical
  ext e
  simp

@[simp]
theorem disassemblyEdges_empty (G : SimpleGraph V) (D : Digraph G.edgeSet) :
    disassemblyEdges G D (∅ : Finset V) = ∅ := by
  ext e; simp

@[simp]
theorem disassemblyEdges_univ (G : SimpleGraph V) (D : Digraph G.edgeSet) :
    disassemblyEdges G D (Finset.univ : Finset V) = ∅ := by
  ext e; simp

/-- Complementation symmetry $\Gamma(V \setminus Q) = \Gamma(Q)$. -/
@[simp]
theorem disassemblyEdges_compl [DecidableEq V] (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (Q : Finset V) :
    disassemblyEdges G D (Finset.univ \ Q) = disassemblyEdges G D Q := by
  ext e; simp

/-- The relative disassembly edge set $\mathcal{F}(X, Y) = \Gamma(X) \setminus \Gamma(Y)$ of edges
broken for `X` but not for `Y`. -/
noncomputable def extraDisassemblyEdges (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (X Y : Finset V) : Finset G.edgeSet :=
  have := Classical.decEq G.edgeSet
  disassemblyEdges G D X \ disassemblyEdges G D Y

/-- Membership in `extraDisassemblyEdges G D X Y` ($\mathcal{F}(X, Y)$). -/
@[simp, grind =]
theorem mem_extraDisassemblyEdges_iff {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {X Y : Finset V} {e : G.edgeSet} :
    e ∈ extraDisassemblyEdges G D X Y ↔
      e ∈ disassemblyEdges G D X ∧ e ∉ disassemblyEdges G D Y := by
  classical
  simp [extraDisassemblyEdges]

/-- Total edge-disassembly cost $g(Q) = \sum_{e \in \Gamma(Q)} w(e)$ of removing LRU `Q`. -/
noncomputable def disassemblyCost (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (Q : Finset V) : ℝ :=
  ∑ e ∈ disassemblyEdges G D Q, w e

/-- Definitional unfolding of `disassemblyCost`. -/
lemma disassemblyCost_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (Q : Finset V) :
    disassemblyCost G D w Q = ∑ e ∈ disassemblyEdges G D Q, w e :=
  rfl

@[simp]
theorem disassemblyCost_empty (G : SimpleGraph V) (D : Digraph G.edgeSet) (w : G.edgeSet → ℝ) :
    disassemblyCost G D w ∅ = 0 := by
  simp [disassemblyCost]

@[simp]
theorem disassemblyCost_univ (G : SimpleGraph V) (D : Digraph G.edgeSet) (w : G.edgeSet → ℝ) :
    disassemblyCost G D w Finset.univ = 0 := by
  simp [disassemblyCost]

@[simp]
theorem disassemblyCost_compl [DecidableEq V] (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (Q : Finset V) :
    disassemblyCost G D w (Finset.univ \ Q) = disassemblyCost G D w Q := by
  simp [disassemblyCost]

/-- Under `IsAdjacentEdgePrecedence G D`, if a directed precedence walk runs from an edge `e₁`
with an endpoint in `S` to an edge `e₂` with an endpoint outside `S` (or vice versa), then some
edge along that walk crosses `boundaryEdges G S`, so `e₂ ∈ disassemblyEdges G D S`. -/
theorem mem_disassemblyEdges_of_reflTransGen_sep {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {S : Finset V} {e₁ e₂ : G.edgeSet}
    (hwalk : ReflTransGen D.Adj e₁ e₂)
    (hsep : (∃ u ∈ (e₁ : Sym2 V), u ∈ S) ∧ (∃ v ∈ (e₂ : Sym2 V), v ∉ S) ∨
            (∃ u ∈ (e₁ : Sym2 V), u ∉ S) ∧ (∃ v ∈ (e₂ : Sym2 V), v ∈ S)) :
    e₂ ∈ disassemblyEdges G D S := by
  classical
  have single_cross {S' : Finset V} {e : G.edgeSet} {a b : V}
      (ha : a ∈ (e : Sym2 V)) (hb : b ∈ (e : Sym2 V))
      (haS : a ∈ S') (hbS : b ∉ S') : e ∈ boundaryEdges G S' := by
    rcases e with ⟨es, hes⟩
    induction es using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
      · exact False.elim (hbS haS)
      · exact mem_boundaryEdges_iff.mpr ⟨a, b, rfl, haS, hbS⟩
      · exact mem_boundaryEdges_iff.mpr ⟨a, b, Sym2.eq_swap, haS, hbS⟩
      · exact False.elim (hbS haS)
  suffices hgen : ∀ {S' : Finset V},
      (∃ u ∈ (e₁ : Sym2 V), u ∈ S') → (∃ v ∈ (e₂ : Sym2 V), v ∉ S') →
        e₂ ∈ disassemblyEdges G D S' by
    rcases hsep with ⟨h1, h2⟩ | ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
    · exact hgen h1 h2
    · rw [← disassemblyEdges_compl]
      exact hgen ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huS⟩⟩
        ⟨v, hv, fun hv' ↦ (Finset.mem_sdiff.mp hv').2 hvS⟩
  clear hsep S
  intro S' ⟨u, hu, huS⟩ ⟨v, hv, hvS⟩
  induction hwalk generalizing v with
  | refl =>
    exact boundaryEdges_subset_disassemblyEdges G D S' (single_cross hu hv huS hvS)
  | @tail eMid eEnd _ hstep ih =>
    obtain ⟨_, w, hwMid, hwEnd⟩ := hadj hstep
    by_cases hwS : w ∈ S'
    · exact boundaryEdges_subset_disassemblyEdges G D S' (single_cross hwEnd hv hwS hvS)
    · obtain ⟨b, hb, hm⟩ := mem_disassemblyEdges_iff.mp (ih w hwMid hwS)
      exact mem_disassemblyEdges_iff.mpr
        ⟨b, hb, mem_successorEdges_iff.mpr ((mem_successorEdges_iff.mp hm).tail hstep)⟩

/-- Boundary uncrossing inclusion: $B(X \cup Y) \cup B(X \cap Y) \subseteq B(X) \cup B(Y)$. -/
theorem boundaryEdges_union_inter_subset_union [DecidableEq V]
    (G : SimpleGraph V) [DecidableEq G.edgeSet] (X Y : Finset V) :
    boundaryEdges G (X ∪ Y) ∪ boundaryEdges G (X ∩ Y) ⊆
      boundaryEdges G X ∪ boundaryEdges G Y := by
  intro e he
  simp only [Finset.mem_union, mem_boundaryEdges_iff, Finset.mem_inter, not_and_or, not_or] at he ⊢
  rcases he with ⟨u, v, heuv, hu, hvx, hvy⟩ | ⟨u, v, heuv, ⟨hux, huy⟩, hv⟩
  · rcases hu with hux | huy
    · exact Or.inl ⟨u, v, heuv, hux, hvx⟩
    · exact Or.inr ⟨u, v, heuv, huy, hvy⟩
  · rcases hv with hvx | hvy
    · exact Or.inl ⟨u, v, heuv, hux, hvx⟩
    · exact Or.inr ⟨u, v, heuv, huy, hvy⟩

/-- Disassembly uncrossing union inclusion:
$\Gamma(X \cup Y) \cup \Gamma(X \cap Y) \subseteq \Gamma(X) \cup \Gamma(Y)$. -/
theorem disassemblyEdges_union_inter_subset_union [DecidableEq V] {G : SimpleGraph V}
    [DecidableEq G.edgeSet] (D : Digraph G.edgeSet) (X Y : Finset V) :
    disassemblyEdges G D (X ∪ Y) ∪ disassemblyEdges G D (X ∩ Y) ⊆
      disassemblyEdges G D X ∪ disassemblyEdges G D Y := by
  intro e he
  simp only [Finset.mem_union, mem_disassemblyEdges_iff] at he ⊢
  have hsub := boundaryEdges_union_inter_subset_union G X Y
  rcases he with ⟨b, hb, heb⟩ | ⟨b, hb, heb⟩
  · rcases Finset.mem_union.mp (hsub (Finset.mem_union_left _ hb)) with hbx | hby
    · exact Or.inl ⟨b, hbx, heb⟩
    · exact Or.inr ⟨b, hby, heb⟩
  · rcases Finset.mem_union.mp (hsub (Finset.mem_union_right _ hb)) with hbx | hby
    · exact Or.inl ⟨b, hbx, heb⟩
    · exact Or.inr ⟨b, hby, heb⟩

/-- Disassembly uncrossing intersection inclusion: under `IsAdjacentEdgePrecedence G D`,
$\Gamma(X \cup Y) \cap \Gamma(X \cap Y) \subseteq \Gamma(X) \cap \Gamma(Y)$. -/
theorem disassemblyEdges_union_inter_subset_inter [DecidableEq V] {G : SimpleGraph V}
    [DecidableEq G.edgeSet] {D : Digraph G.edgeSet} (hadj : IsAdjacentEdgePrecedence G D)
    (X Y : Finset V) :
    disassemblyEdges G D (X ∪ Y) ∩ disassemblyEdges G D (X ∩ Y) ⊆
      disassemblyEdges G D X ∩ disassemblyEdges G D Y := by
  intro e he
  obtain ⟨heU, heI⟩ := Finset.mem_inter.mp he
  obtain ⟨bU, hbU, hwU⟩ := mem_disassemblyEdges_iff.mp heU
  obtain ⟨bI, hbI, hwI⟩ := mem_disassemblyEdges_iff.mp heI
  obtain ⟨uU, vU, hbU_eq, _, hvU_out⟩ := mem_boundaryEdges_iff.mp hbU
  obtain ⟨uI, vI, hbI_eq, huI_in, _⟩ := mem_boundaryEdges_iff.mp hbI
  have hvU_mem : vU ∈ (bU : Sym2 V) := hbU_eq ▸ Sym2.mem_mk_right uU vU
  have huI_mem : uI ∈ (bI : Sym2 V) := hbI_eq ▸ Sym2.mem_mk_left uI vI
  have hvU_X : vU ∉ X := fun h ↦ hvU_out (Finset.mem_union_left Y h)
  have hvU_Y : vU ∉ Y := fun h ↦ hvU_out (Finset.mem_union_right X h)
  have huI_X : uI ∈ X := (Finset.mem_inter.mp huI_in).1
  have huI_Y : uI ∈ Y := (Finset.mem_inter.mp huI_in).2
  have mem_of (S : Finset V) (hvOut : vU ∉ S) (huIn : uI ∈ S) : e ∈ disassemblyEdges G D S := by
    rcases e with ⟨es, hes⟩
    induction es using Sym2.ind with
    | _ p q =>
      have hp_mem : p ∈ (⟨s(p, q), hes⟩ : G.edgeSet).1 := Sym2.mem_mk_left p q
      by_cases hpS : p ∈ S
      · exact mem_disassemblyEdges_of_reflTransGen_sep hadj (mem_successorEdges_iff.mp hwU)
          (Or.inr ⟨⟨vU, hvU_mem, hvOut⟩, ⟨p, hp_mem, hpS⟩⟩)
      · exact mem_disassemblyEdges_of_reflTransGen_sep hadj (mem_successorEdges_iff.mp hwI)
          (Or.inl ⟨⟨uI, huI_mem, huIn⟩, ⟨p, hp_mem, hpS⟩⟩)
  exact Finset.mem_inter.mpr ⟨mem_of X hvU_X huI_X, mem_of Y hvU_Y huI_Y⟩

/-- Symmetric submodularity of disassembly cost $g(Q) = \sum_{e \in \Gamma(Q)} w(e)$: under
`IsAdjacentEdgePrecedence G D` and nonnegative edge weights `0 ≤ w e`,
$g(X \cup Y) + g(X \cap Y) \le g(X) + g(Y)$. -/
theorem disassemblyCost_union_add_inter_le [DecidableEq V] {G : SimpleGraph V}
    {D : Digraph G.edgeSet} (hadj : IsAdjacentEdgePrecedence G D)
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) (X Y : Finset V) :
    disassemblyCost G D w (X ∪ Y) + disassemblyCost G D w (X ∩ Y) ≤
      disassemblyCost G D w X + disassemblyCost G D w Y := by
  classical
  simp only [disassemblyCost_def]
  have h1 := Finset.sum_union_inter (s₁ := disassemblyEdges G D (X ∪ Y))
    (s₂ := disassemblyEdges G D (X ∩ Y)) (f := w)
  have h2 := Finset.sum_union_inter (s₁ := disassemblyEdges G D X)
    (s₂ := disassemblyEdges G D Y) (f := w)
  linarith [Finset.sum_le_sum_of_subset_of_nonneg (disassemblyEdges_union_inter_subset_union D X Y)
      (fun e _ _ ↦ hw e),
    Finset.sum_le_sum_of_subset_of_nonneg (disassemblyEdges_union_inter_subset_inter hadj X Y)
      (fun e _ _ ↦ hw e)]

end DisassemblyFinsets

/-! ### Failure-rate superadditivity -/

section FailureRates

variable {V : Type*}

/-- Superadditive failure-rate predicate: `lam ∅ = 0`, `0 < lam Q` for every nonempty
`Q : Finset V`, and `lam R + lam T ≤ lam (R ∪ T)` for all disjoint `R, T : Finset V`. -/
structure IsFailureRateFn [DecidableEq V] (lam : Finset V → ℝ) : Prop where
  /-- The empty subset has zero failure rate. -/
  map_empty : lam ∅ = 0
  /-- Every nonempty LRU has strictly positive failure rate. -/
  pos_of_nonempty : ∀ ⦃Q : Finset V⦄, Q.Nonempty → 0 < lam Q
  /-- Superadditivity on disjoint subsets of parts. -/
  superadditive : ∀ ⦃R T : Finset V⦄, Disjoint R T → lam R + lam T ≤ lam (R ∪ T)

/-- Every `IsFailureRateFn` is nonnegative on all `Q : Finset V`. -/
theorem IsFailureRateFn.nonneg [DecidableEq V] {lam : Finset V → ℝ}
    (hlam : IsFailureRateFn lam) (Q : Finset V) : 0 ≤ lam Q := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact hlam.map_empty.symm.le
  · exact (hlam.pos_of_nonempty hne).le

/-- Monotonicity of a superadditive failure-rate function: `R ⊆ T → lam R ≤ lam T`. -/
theorem IsFailureRateFn.mono [DecidableEq V] {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam)
    {R T : Finset V} (hsub : R ⊆ T) : lam R ≤ lam T := by
  have hsup := hlam.superadditive (disjoint_sdiff_self_right (x := R) (y := T))
  rw [Finset.union_sdiff_of_subset hsub] at hsup
  linarith [hlam.nonneg (T \ R)]

/-- Finite pairwise-disjoint superadditivity: for any pairwise disjoint family
`𝒜 : Finset (Finset V)`, `∑ A ∈ 𝒜, lam A ≤ lam (𝒜.biUnion id)`. -/
theorem IsFailureRateFn.sum_le_biUnion [DecidableEq V] {lam : Finset V → ℝ}
    (hlam : IsFailureRateFn lam) {𝒜 : Finset (Finset V)}
    (hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint id) :
    ∑ A ∈ 𝒜, lam A ≤ lam (𝒜.biUnion id) := by
  induction 𝒜 using Finset.induction with
  | empty => simp [hlam.map_empty]
  | @insert A 𝒜 hA ih =>
    rw [Finset.sum_insert hA, Finset.biUnion_insert]
    have hdisj_sub : (𝒜 : Set (Finset V)).PairwiseDisjoint id :=
      hdisj.subset (Finset.subset_insert A 𝒜)
    have hdisj_A : Disjoint A (𝒜.biUnion id) := by
      refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
      obtain ⟨B, hB, hxB'⟩ := Finset.mem_biUnion.mp hxB
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_insert_self A 𝒜) (Finset.mem_insert_of_mem hB)
          (fun heq ↦ hA (heq ▸ hB))) hxA hxB'
    exact (add_le_add_right (ih hdisj_sub) _).trans
      (by simpa [id_eq] using hlam.superadditive hdisj_A)

/-- Additive failure rate predicate `lam Q = ∑ v ∈ Q, lam {v}`. -/
def IsAdditiveFailureRate (lam : Finset V → ℝ) : Prop :=
  ∀ Q : Finset V, lam Q = ∑ v ∈ Q, lam {v}

/-- Definitional unfolding of `IsAdditiveFailureRate`. -/
lemma isAdditiveFailureRate_def (lam : Finset V → ℝ) :
    IsAdditiveFailureRate lam = ∀ Q : Finset V, lam Q = ∑ v ∈ Q, lam {v} :=
  rfl

/-- Characterization of `IsAdditiveFailureRate`. -/
@[simp, grind =]
lemma isAdditiveFailureRate_iff {lam : Finset V → ℝ} :
    IsAdditiveFailureRate lam ↔ ∀ Q : Finset V, lam Q = ∑ v ∈ Q, lam {v} :=
  Iff.rfl

/-- Any additive function `lam` with strictly positive singleton failure rates satisfies
`IsFailureRateFn`. -/
theorem IsAdditiveFailureRate.isFailureRateFn [DecidableEq V] {lam : Finset V → ℝ}
    (hadd : IsAdditiveFailureRate lam) (hpos : ∀ v : V, 0 < lam {v}) :
    IsFailureRateFn lam where
  map_empty := by rw [hadd ∅, Finset.sum_empty]
  pos_of_nonempty _ hQ := by
    rw [hadd]
    exact Finset.sum_pos (fun v _ ↦ hpos v) hQ
  superadditive R T hRT := by
    rw [hadd R, hadd T, hadd (R ∪ T), Finset.sum_union hRT]

end FailureRates

/-! ### LRU costs, Remark 1 (`rem:repair_LRU`), and Lemma 1 (`lem:connected_LRU`) -/

section OptimizationModel

variable {V : Type*} [Fintype V]

/-- Average cost per time unit of a single LRU `Q`:
$\omega(Q) = \lambda(Q) \bigl(\sum_{e \in \Gamma(Q)} w(e) + \sum_{u \in Q} \ell(u)\bigr)$. -/
noncomputable def lruCost (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (Q : Finset V) : ℝ :=
  lam Q * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u)

/-- Definitional unfolding of `lruCost`. -/
lemma lruCost_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (Q : Finset V) :
    lruCost G D w ell lam Q = lam Q * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u) :=
  rfl

/-- Total average cost per time unit of an LRU design `S : Finpartition Finset.univ`:
$\pi(S) = \sum_{Q \in S} \omega(Q)$. -/
noncomputable def partitionCost [DecidableEq V] (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S : Finpartition (Finset.univ : Finset V)) : ℝ :=
  ∑ Q ∈ S.parts, lruCost G D w ell lam Q

/-- Definitional unfolding of `partitionCost`. -/
lemma partitionCost_def [DecidableEq V] (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S : Finpartition (Finset.univ : Finset V)) :
    partitionCost G D w ell lam S = ∑ Q ∈ S.parts, lruCost G D w ell lam Q :=
  rfl

/-- `S` is an optimal LRU design if it minimizes `partitionCost` over all partitions of `V`. -/
def IsOptimalLRUDesign [DecidableEq V] (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ S' : Finpartition (Finset.univ : Finset V),
    partitionCost G D w ell lam S ≤ partitionCost G D w ell lam S'

/-- Definitional unfolding of `IsOptimalLRUDesign`. -/
lemma isOptimalLRUDesign_def [DecidableEq V] (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S : Finpartition (Finset.univ : Finset V)) :
    IsOptimalLRUDesign G D w ell lam S =
      ∀ S' : Finpartition (Finset.univ : Finset V),
        partitionCost G D w ell lam S ≤ partitionCost G D w ell lam S' :=
  rfl

/-- Characterization of `IsOptimalLRUDesign`. -/
@[simp, grind =]
lemma isOptimalLRUDesign_iff [DecidableEq V] {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    {S : Finpartition (Finset.univ : Finset V)} :
    IsOptimalLRUDesign G D w ell lam S ↔
      ∀ S' : Finpartition (Finset.univ : Finset V),
        partitionCost G D w ell lam S ≤ partitionCost G D w ell lam S' :=
  Iff.rfl

/-- Because `Finpartition (Finset.univ : Finset V)` is finite and nonempty, an optimal LRU design
always exists. -/
theorem exists_isOptimalLRUDesign [DecidableEq V] (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) :
    ∃ S : Finpartition (Finset.univ : Finset V), IsOptimalLRUDesign G D w ell lam S := by
  let _ : Fintype (Finpartition (Finset.univ : Finset V)) := Fintype.ofFinite _
  obtain ⟨S, -, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset V)))
    (partitionCost G D w ell lam) Finset.univ_nonempty
  exact ⟨S, fun S' ↦ hmin S' (Finset.mem_univ S')⟩

/-- Offline repair plus testing total cost $\pi(S) + \lambda(V) \sum_{v \in V} q(v)$, where `q v`
is the offline repair cost of part `v` and `ell v` is the offline testing cost of part `v`. -/
noncomputable def repairTotalCost [DecidableEq V] (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell q : V → ℝ) (lam : Finset V → ℝ)
    (S : Finpartition (Finset.univ : Finset V)) : ℝ :=
  partitionCost G D w ell lam S + lam Finset.univ * ∑ v : V, q v

/-- The offline repair term $\lambda(V) \sum_{v \in V} q(v)$ is independent of the partition `S`,
so differences of `repairTotalCost` coincide identically with differences of `partitionCost`. -/
theorem repairTotalCost_sub_eq_partitionCost_sub [DecidableEq V] (G : SimpleGraph V)
    (D : Digraph G.edgeSet) (w : G.edgeSet → ℝ) (ell q : V → ℝ) (lam : Finset V → ℝ)
    (S₁ S₂ : Finpartition (Finset.univ : Finset V)) :
    repairTotalCost G D w ell q lam S₁ - repairTotalCost G D w ell q lam S₂ =
      partitionCost G D w ell lam S₁ - partitionCost G D w ell lam S₂ := by
  simp only [repairTotalCost]
  ring

end OptimizationModel

section InducedConnectedness

variable {V : Type*}

/-- Connected component of `u : Q` inside the induced subgraph `G.induce (Q : Set V)`. -/
noncomputable def inducedCompOf (G : SimpleGraph V) (Q : Finset V)
    (u : {v : V // v ∈ Q}) : Finset V :=
  have := Classical.decPred fun x : {v : V // v ∈ Q} ↦ (G.induce (Q : Set V)).Reachable u x
  (Q.attach.filter fun x ↦ (G.induce (Q : Set V)).Reachable u x).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
lemma mem_inducedCompOf_iff {G : SimpleGraph V} {Q : Finset V}
    {u : {v : V // v ∈ Q}} {x : V} :
    x ∈ inducedCompOf G Q u ↔ ∃ hx : x ∈ Q, (G.induce (Q : Set V)).Reachable u ⟨x, hx⟩ := by
  classical
  simp [inducedCompOf]

/-- Connected-component `Finpartition Q` of the subgraph of `G` induced by `Q : Finset V`. -/
noncomputable def inducedComponents [DecidableEq V] (G : SimpleGraph V) (Q : Finset V) :
    Finpartition Q where
  parts := Q.attach.image (inducedCompOf G Q)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨w, -, rfl⟩
    refine Finset.disjoint_left.mpr fun x hxu hxw ↦ hAB ?_
    obtain ⟨hxQ, hru⟩ := mem_inducedCompOf_iff.mp hxu
    obtain ⟨_, hrw⟩ := mem_inducedCompOf_iff.mp hxw
    ext y
    simp only [mem_inducedCompOf_iff]
    exact ⟨fun ⟨hyQ, hry⟩ ↦ ⟨hyQ, hrw.trans (hru.symm.trans hry)⟩,
      fun ⟨hyQ, hry⟩ ↦ ⟨hyQ, hru.trans (hrw.symm.trans hry)⟩⟩
  sup_parts := by
    ext x
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
      true_and, id_eq, exists_exists_eq_and, mem_inducedCompOf_iff]
    exact ⟨fun ⟨_, hxQ, _⟩ ↦ hxQ, fun hxQ ↦ ⟨⟨x, hxQ⟩, hxQ, .rfl⟩⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨u, -, hu_empty⟩
    have hu_in : u.1 ∈ inducedCompOf G Q u := mem_inducedCompOf_iff.mpr ⟨u.2, .rfl⟩
    rw [hu_empty] at hu_in
    exact Finset.notMem_empty _ hu_in

private lemma mem_inducedComponents_no_edge [DecidableEq V] {G : SimpleGraph V} {Q J : Finset V}
    (hJ : J ∈ (inducedComponents G Q).parts) {u v : V} (hu : u ∈ J) (hv : v ∈ Q)
    (hadj : G.Adj u v) : v ∈ J := by
  rcases Finset.mem_image.mp hJ with ⟨w, -, rfl⟩
  obtain ⟨huQ, hru⟩ := mem_inducedCompOf_iff.mp hu
  have hadj_ind : (G.induce (Q : Set V)).Adj ⟨u, huQ⟩ ⟨v, hv⟩ := hadj
  exact mem_inducedCompOf_iff.mpr ⟨hv, hru.trans hadj_ind.reachable⟩

private lemma isConnected_of_card_inducedComponents_le_one [DecidableEq V] {G : SimpleGraph V}
    {Q : Finset V} (hQ : Q.Nonempty) (hcard : (inducedComponents G Q).parts.card ≤ 1) :
    (G.induce (Q : Set V)).Connected := by
  obtain ⟨u₀, hu₀⟩ := hQ
  refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨u₀, hu₀⟩⟩ }
  obtain ⟨Ju, hJu, huJu⟩ := (inducedComponents G Q).exists_mem hu
  obtain ⟨Jv, hJv, hvJv⟩ := (inducedComponents G Q).exists_mem hv
  have hJeq : Ju = Jv := Finset.card_le_one.mp hcard Ju hJu Jv hJv
  rw [hJeq] at huJu
  rcases Finset.mem_image.mp hJv with ⟨w, -, rfl⟩
  obtain ⟨_, hru⟩ := mem_inducedCompOf_iff.mp huJu
  obtain ⟨_, hrv⟩ := mem_inducedCompOf_iff.mp hvJv
  exact hru.symm.trans hrv

section FiniteInducedConnectedness

variable [Fintype V] [DecidableEq V]

private lemma boundaryEdges_subset_of_mem_inducedComponents {G : SimpleGraph V} {Q J : Finset V}
    (hJ : J ∈ (inducedComponents G Q).parts) :
    boundaryEdges G J ⊆ boundaryEdges G Q := by
  intro e he
  obtain ⟨u, v, heuv, huJ, hvJ⟩ := mem_boundaryEdges_iff.mp he
  have hJQ : J ⊆ Q := (inducedComponents G Q).le hJ
  have huQ : u ∈ Q := hJQ huJ
  have hadj : G.Adj u v := G.mem_edgeSet.mp (heuv ▸ e.2)
  have hvQ : v ∉ Q := fun hvQ' ↦ hvJ (mem_inducedComponents_no_edge hJ huJ hvQ' hadj)
  exact mem_boundaryEdges_iff.mpr ⟨u, v, heuv, huQ, hvQ⟩

private lemma disassemblyEdges_subset_of_mem_inducedComponents {G : SimpleGraph V}
    (D : Digraph G.edgeSet) {Q J : Finset V} (hJ : J ∈ (inducedComponents G Q).parts) :
    disassemblyEdges G D J ⊆ disassemblyEdges G D Q := by
  intro e he
  obtain ⟨b, hb, heb⟩ := mem_disassemblyEdges_iff.mp he
  exact mem_disassemblyEdges_iff.mpr
    ⟨b, boundaryEdges_subset_of_mem_inducedComponents hJ hb, heb⟩

/-- If `Q : Finset V` is nonempty and `(G.induce (Q : Set V))` is disconnected, then summing
`lruCost` over the connected components of `G.induce Q` is strictly smaller than `lruCost Q`. -/
theorem sum_inducedComponents_lruCost_lt {G : SimpleGraph V} (D : Digraph G.edgeSet)
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} (hell : ∀ v, 0 < ell v)
    {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam) {Q : Finset V} (hQ : Q.Nonempty)
    (hnotconn : ¬ (G.induce (Q : Set V)).Connected) :
    ∑ J ∈ (inducedComponents G Q).parts, lruCost G D w ell lam J < lruCost G D w ell lam Q := by
  let 𝒥 := inducedComponents G Q
  have hcard_gt : 1 < 𝒥.parts.card := by
    by_contra hle
    exact hnotconn (isConnected_of_card_inducedComponents_le_one hQ (not_lt.mp hle))
  have hparts_ne : 𝒥.parts.Nonempty := Finset.card_pos.mp (by omega)
  have hg_le : ∀ J ∈ 𝒥.parts, disassemblyCost G D w J ≤ disassemblyCost G D w Q := fun J hJ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (disassemblyEdges_subset_of_mem_inducedComponents D hJ)
      fun e _ _ ↦ hw e
  have hl_lt : ∀ J ∈ 𝒥.parts, ∑ u ∈ J, ell u < ∑ u ∈ Q, ell u := by
    intro J hJ
    obtain ⟨J₁, hJ₁, J₂, hJ₂, h12⟩ := Finset.one_lt_card.mp hcard_gt
    let K : Finset V := if J = J₁ then J₂ else J₁
    have hK_mem : K ∈ 𝒥.parts := by by_cases h : J = J₁ <;> simp [K, h, hJ₁, hJ₂]
    have hKJ : K ≠ J := by
      by_cases h : J = J₁
      · simp only [K, h, ↓reduceIte]; exact h12.symm
      · simp only [K, h, ↓reduceIte]; exact Ne.symm h
    obtain ⟨v₂, hv₂⟩ := Finset.nonempty_iff_ne_empty.mpr (𝒥.ne_bot hK_mem)
    have hv₂Q : v₂ ∈ Q := 𝒥.le hK_mem hv₂
    have hv₂_notJ : v₂ ∉ J := Finset.disjoint_left.mp (𝒥.disjoint hK_mem hJ hKJ) hv₂
    exact Finset.sum_lt_sum_of_subset (𝒥.le hJ) hv₂Q hv₂_notJ (hell v₂)
      fun u _ _ ↦ (hell u).le
  have hstep1 :
      ∑ J ∈ 𝒥.parts, lruCost G D w ell lam J <
        ∑ J ∈ 𝒥.parts, lam J * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u) := by
    refine Finset.sum_lt_sum_of_nonempty hparts_ne fun J hJ ↦ ?_
    have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (𝒥.ne_bot hJ)
    exact mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt (hg_le J hJ) (hl_lt J hJ))
      (hlam.pos_of_nonempty hJ_ne)
  have hsum_lam : ∑ J ∈ 𝒥.parts, lam J ≤ lam Q := by
    have hsup : 𝒥.parts.biUnion id = Q := by
      simpa [Finset.sup_eq_biUnion] using 𝒥.sup_parts
    exact (hlam.sum_le_biUnion 𝒥.disjoint).trans_eq (congrArg lam hsup)
  have htot_nonneg : 0 ≤ disassemblyCost G D w Q + ∑ u ∈ Q, ell u :=
    add_nonneg (Finset.sum_nonneg fun e _ ↦ hw e) (Finset.sum_nonneg fun u _ ↦ (hell u).le)
  calc
    ∑ J ∈ 𝒥.parts, lruCost G D w ell lam J
      < (∑ J ∈ 𝒥.parts, lam J) * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u) := by
        rwa [Finset.sum_mul]
    _ ≤ lam Q * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u) :=
        mul_le_mul_of_nonneg_right hsum_lam htot_nonneg
    _ = lruCost G D w ell lam Q := rfl

/-- For any optimal LRU design `S` (under nonnegative edge disassembly costs `0 ≤ w e`, positive
part purchase costs `0 < ell v`, and `IsFailureRateFn lam`), every LRU `Q ∈ S.parts` induces a
connected subgraph of `G`. -/
theorem isConnected_induce_of_isOptimalLRUDesign {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} (hell : ∀ v, 0 < ell v)
    {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam)
    {S : Finpartition (Finset.univ : Finset V)} (hopt : IsOptimalLRUDesign G D w ell lam S)
    {Q : Finset V} (hQ : Q ∈ S.parts) :
    (G.induce (Q : Set V)).Connected := by
  by_contra hnotconn
  have hQ_ne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr (S.ne_bot hQ)
  let 𝒥 := inducedComponents G Q
  let parts' : Finset (Finset V) := (S.parts.erase Q) ∪ 𝒥.parts
  have hdisj_cross : Disjoint (S.parts.erase Q) 𝒥.parts := by
    refine Finset.disjoint_left.mpr fun R hR hRJ ↦ ?_
    obtain ⟨hRQ, hRS⟩ := Finset.mem_erase.mp hR
    have hR_sub : R ⊆ Q := 𝒥.le hRJ
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (S.ne_bot hRS)
    exact Finset.disjoint_left.mp (S.disjoint hRS hQ hRQ) hv (hR_sub hv)
  have hpdisj : (parts' : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases Finset.mem_union.mp hA with hA1 | hA2 <;> rcases Finset.mem_union.mp hB with hB1 | hB2
    · exact S.disjoint (Finset.erase_subset _ _ hA1) (Finset.erase_subset _ _ hB1) hAB
    · exact Disjoint.mono_right (𝒥.le hB2)
        (S.disjoint (Finset.erase_subset _ _ hA1) hQ (Finset.mem_erase.mp hA1).1)
    · exact Disjoint.mono_left (𝒥.le hA2)
        (S.disjoint hQ (Finset.erase_subset _ _ hB1) (Finset.mem_erase.mp hB1).1.symm)
    · exact 𝒥.disjoint hA2 hB2 hAB
  have hsup : parts'.sup id = Finset.univ := by
    rw [Finset.sup_union, 𝒥.sup_parts]
    have h1 := Finset.sup_insert (b := Q) (s := S.parts.erase Q) (f := id)
    rw [Finset.insert_erase hQ, S.sup_parts] at h1
    simpa [sup_comm] using h1.symm
  have hbot : (⊥ : Finset V) ∉ parts' := by
    intro hb
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact S.bot_notMem (Finset.erase_subset _ _ hb1)
    · exact 𝒥.bot_notMem hb2
  let S' : Finpartition (Finset.univ : Finset V) :=
    { parts := parts'
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hpdisj
      sup_parts := hsup
      bot_notMem := hbot }
  have hcost : partitionCost G D w ell lam S' < partitionCost G D w ell lam S := by
    change ∑ R ∈ parts', lruCost G D w ell lam R < ∑ R ∈ S.parts, lruCost G D w ell lam R
    rw [Finset.sum_union hdisj_cross, ← Finset.add_sum_erase _ _ hQ]
    linarith [sum_inducedComponents_lruCost_lt D hw hell hlam hQ_ne hnotconn]
  exact not_lt_of_ge (hopt S') hcost

end FiniteInducedConnectedness

end InducedConnectedness

/-! ### Set-partitioning Master Problem (`M`) and LP Relaxation (`LPM`) -/

section IncidenceMatrix

/-- The `{0, 1}` column incidence matrix $Z = (z_{v, Q})_{v \in V, Q \in 2^V}$, with entry `1` if
`v ∈ Q` and `0` otherwise. -/
def lruIncidenceMatrix (V : Type*) [DecidableEq V] : Matrix V (Finset V) ℤ :=
  Matrix.of fun v Q ↦ if v ∈ Q then 1 else 0

/-- Definitional unfolding of `lruIncidenceMatrix`. -/
lemma lruIncidenceMatrix_def (V : Type*) [DecidableEq V] :
    lruIncidenceMatrix V = Matrix.of fun v Q ↦ if v ∈ Q then 1 else 0 :=
  rfl

@[simp, grind =]
lemma lruIncidenceMatrix_apply {V : Type*} [DecidableEq V] {v : V} {Q : Finset V} :
    lruIncidenceMatrix V v Q = if v ∈ Q then 1 else 0 :=
  rfl

/-- `lruIncidenceMatrix V` is a `{0, 1}`-matrix. -/
theorem isZeroOne_lruIncidenceMatrix {V : Type*} [DecidableEq V] :
    (lruIncidenceMatrix V).IsZeroOne := by
  intro v Q
  by_cases h : v ∈ Q <;> simp [h]

end IncidenceMatrix

section MasterAndLPM

variable {V : Type*} [Fintype V]

/-- Master and LP relaxation linear objective $\sum_{Q \in 2^V} \omega(Q) x_Q$. -/
noncomputable def lpmObj (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (x : Finset V → ℝ) : ℝ :=
  ∑ Q : Finset V, lruCost G D w ell lam Q * x Q

/-- Definitional unfolding of `lpmObj`. -/
lemma lpmObj_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (x : Finset V → ℝ) :
    lpmObj G D w ell lam x = ∑ Q : Finset V, lruCost G D w ell lam Q * x Q :=
  rfl

/-- Positive support $S = \{Q \in 2^V : x_Q > 0\}$ of a vector `x : Finset V → ℝ`. -/
noncomputable def lpmSupport (x : Finset V → ℝ) : Finset (Finset V) :=
  have := Classical.decPred fun Q : Finset V ↦ 0 < x Q
  Finset.univ.filter fun Q ↦ 0 < x Q

@[simp, grind =]
lemma mem_lpmSupport_iff {x : Finset V → ℝ} {Q : Finset V} :
    Q ∈ lpmSupport x ↔ 0 < x Q := by
  classical
  simp [lpmSupport]

section DecidableMaster

variable [DecidableEq V]

/-- Feasibility for the set-partitioning LP relaxation (`LPM`):
$\sum_{Q \ni v} x_Q = 1$ for all $v \in V$ and $0 \le x_Q \le 1$ for all $Q \subseteq V$. -/
def IsLPMFeasible (x : Finset V → ℝ) : Prop :=
  (∀ v : V, ∑ Q : Finset V, (if v ∈ Q then x Q else 0) = 1) ∧
    ∀ Q : Finset V, 0 ≤ x Q ∧ x Q ≤ 1

/-- Definitional unfolding of `IsLPMFeasible`. -/
lemma isLPMFeasible_def (x : Finset V → ℝ) :
    IsLPMFeasible x =
      ((∀ v : V, ∑ Q : Finset V, (if v ∈ Q then x Q else 0) = 1) ∧
        ∀ Q : Finset V, 0 ≤ x Q ∧ x Q ≤ 1) :=
  rfl

@[simp, grind =]
lemma isLPMFeasible_iff {x : Finset V → ℝ} :
    IsLPMFeasible x ↔
      (∀ v : V, ∑ Q : Finset V, (if v ∈ Q then x Q else 0) = 1) ∧
        ∀ Q : Finset V, 0 ≤ x Q ∧ x Q ≤ 1 :=
  Iff.rfl

/-- `IsLPMFeasible x` coincides with membership in `(lruIncidenceMatrix V).setPartitionPolyhedron`
together with `x ∅ ≤ 1` (since for every nonempty `Q`, `v ∈ Q` already forces `x Q ≤ 1`). -/
theorem isLPMFeasible_iff_mem_setPartitionPolyhedron {x : Finset V → ℝ} :
    IsLPMFeasible x ↔
      x ∈ (lruIncidenceMatrix V).setPartitionPolyhedron ∧ x ∅ ≤ 1 := by
  rw [isLPMFeasible_iff, Matrix.mem_setPartitionPolyhedron_iff]
  have hmul (v : V) :
      (((lruIncidenceMatrix V).map (Int.cast : ℤ → ℝ)) *ᵥ x) v =
        ∑ Q : Finset V, if v ∈ Q then x Q else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, lruIncidenceMatrix_apply]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    split_ifs <;> simp
  constructor
  · rintro ⟨hpart, hbox⟩
    refine ⟨⟨fun Q ↦ (hbox Q).1, funext fun v ↦ by rw [hmul v, hpart v, Pi.one_apply]⟩,
      (hbox ∅).2⟩
  · rintro ⟨⟨hx0, hZx⟩, hx_emp⟩
    have hpart (v : V) : ∑ Q : Finset V, (if v ∈ Q then x Q else 0) = 1 := by
      have hv := congrFun hZx v
      rwa [hmul v, Pi.one_apply] at hv
    refine ⟨hpart, fun Q ↦ ⟨hx0 Q, ?_⟩⟩
    rcases Q.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact hx_emp
    · have hle : x Q ≤ ∑ R : Finset V, if v ∈ R then x R else 0 := by
        have hterm : x Q = if v ∈ Q then x Q else 0 := by simp [hv]
        rw [hterm]
        refine Finset.single_le_sum (f := fun R : Finset V ↦ if v ∈ R then x R else 0)
          (fun R _ ↦ ?_) (Finset.mem_univ Q)
        split_ifs
        · exact hx0 R
        · exact le_rfl
      linarith [hpart v]

/-- Optimality for the set-partitioning LP relaxation (`LPM`). -/
def IsLPMOptimal (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (x : Finset V → ℝ) : Prop :=
  IsLPMFeasible x ∧ ∀ y : Finset V → ℝ, IsLPMFeasible y →
    lpmObj G D w ell lam x ≤ lpmObj G D w ell lam y

/-- Definitional unfolding of `IsLPMOptimal`. -/
lemma isLPMOptimal_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (x : Finset V → ℝ) :
    IsLPMOptimal G D w ell lam x =
      (IsLPMFeasible x ∧ ∀ y : Finset V → ℝ, IsLPMFeasible y →
        lpmObj G D w ell lam x ≤ lpmObj G D w ell lam y) :=
  rfl

/-- Feasibility for the `{0, 1}` set-partitioning Master Problem (`M`):
$\sum_{Q \ni v} x_Q = 1$ for all $v \in V$ and $x_Q \in \{0, 1\}$ for all $Q \subseteq V$. -/
def IsMasterFeasible (x : Finset V → ℝ) : Prop :=
  (∀ v : V, ∑ Q : Finset V, (if v ∈ Q then x Q else 0) = 1) ∧
    ∀ Q : Finset V, x Q = 0 ∨ x Q = 1

/-- Definitional unfolding of `IsMasterFeasible`. -/
lemma isMasterFeasible_def (x : Finset V → ℝ) :
    IsMasterFeasible x =
      ((∀ v : V, ∑ Q : Finset V, (if v ∈ Q then x Q else 0) = 1) ∧
        ∀ Q : Finset V, x Q = 0 ∨ x Q = 1) :=
  rfl

/-- Every feasible `{0, 1}` solution of `M` is feasible for `LPM`. -/
theorem IsMasterFeasible.isLPMFeasible {x : Finset V → ℝ} (hx : IsMasterFeasible x) :
    IsLPMFeasible x :=
  ⟨hx.1, fun Q ↦ by rcases hx.2 Q with h | h <;> simp [h]⟩

/-- Optimality for the `{0, 1}` set-partitioning Master Problem (`M`). -/
def IsMasterOptimal (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (x : Finset V → ℝ) : Prop :=
  IsMasterFeasible x ∧ ∀ y : Finset V → ℝ, IsMasterFeasible y →
    lpmObj G D w ell lam x ≤ lpmObj G D w ell lam y

/-- Definitional unfolding of `IsMasterOptimal`. -/
lemma isMasterOptimal_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (x : Finset V → ℝ) :
    IsMasterOptimal G D w ell lam x =
      (IsMasterFeasible x ∧ ∀ y : Finset V → ℝ, IsMasterFeasible y →
        lpmObj G D w ell lam x ≤ lpmObj G D w ell lam y) :=
  rfl

/-- Canonical `{0, 1}` indicator vector in `Finset V → ℝ` encoding a partition
`S : Finpartition Finset.univ`. -/
def finpartitionToMasterVec (S : Finpartition (Finset.univ : Finset V)) : Finset V → ℝ :=
  fun Q ↦ if Q ∈ S.parts then 1 else 0

@[simp, grind =]
lemma finpartitionToMasterVec_apply (S : Finpartition (Finset.univ : Finset V)) (Q : Finset V) :
    finpartitionToMasterVec S Q = if Q ∈ S.parts then 1 else 0 :=
  rfl

/-- `finpartitionToMasterVec S` is feasible for `M` and evaluates `lpmObj` to `partitionCost S`. -/
theorem isMasterFeasible_finpartitionToMasterVec (S : Finpartition (Finset.univ : Finset V)) :
    IsMasterFeasible (finpartitionToMasterVec S) := by
  refine ⟨fun v ↦ ?_, fun Q ↦ by by_cases h : Q ∈ S.parts <;> simp [h]⟩
  obtain ⟨Q₀, hQ₀, hvQ₀⟩ := S.exists_mem (Finset.mem_univ v)
  rw [Finset.sum_eq_single Q₀]
  · simp [hQ₀, hvQ₀]
  · intro Q _ hne
    by_cases hQS : Q ∈ S.parts
    · have hvnot : v ∉ Q := Finset.disjoint_left.mp (S.disjoint hQ₀ hQS hne.symm) hvQ₀
      simp [hvnot]
    · simp [hQS]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ Q₀))

@[simp]
theorem lpmObj_finpartitionToMasterVec (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    (S : Finpartition (Finset.univ : Finset V)) :
    lpmObj G D w ell lam (finpartitionToMasterVec S) = partitionCost G D w ell lam S := by
  simp only [lpmObj_def, partitionCost_def, finpartitionToMasterVec_apply, mul_ite, mul_one,
    mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext Q
  simp

/-- Extracts the `Finpartition Finset.univ` of nonempty selected LRUs `{Q ≠ ∅ | x Q > 0}` from any
feasible `{0, 1}` solution `x` of `M`. -/
noncomputable def masterVecToFinpartition {x : Finset V → ℝ} (hx : IsMasterFeasible x) :
    Finpartition (Finset.univ : Finset V) := by
  have := Classical.decPred fun Q : Finset V ↦ Q.Nonempty ∧ x Q = 1
  let parts : Finset (Finset V) := Finset.univ.filter fun Q ↦ Q.Nonempty ∧ x Q = 1
  have hpdisj : (parts : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, parts] at hA hB
    refine Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_
    have hsum := hx.1 v
    have hvA' : v ∈ A := hvA
    have hvB' : v ∈ B := hvB
    have hpair : ∑ Q ∈ ({A, B} : Finset (Finset V)), (if v ∈ Q then x Q else 0) = 2 := by
      rw [Finset.sum_pair hAB]
      simp only [hvA', hvB', ↓reduceIte, hA.2, hB.2]
      norm_num
    have hle : ∑ Q ∈ ({A, B} : Finset (Finset V)), (if v ∈ Q then x Q else 0) ≤
        ∑ Q : Finset V, (if v ∈ Q then x Q else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun Q _ _ ↦ by
        split_ifs
        · rcases hx.2 Q with h0 | h1 <;> linarith
        · exact le_rfl
    linarith
  have hsup : parts.sup id = Finset.univ := by
    ext v
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true,
      Finset.mem_filter, true_and, parts]
    by_contra hno
    push Not at hno
    have hzero : ∑ Q : Finset V, (if v ∈ Q then x Q else 0) = 0 :=
      Finset.sum_eq_zero fun Q _ ↦ by
        by_cases hvQ : v ∈ Q
        · have hxQ0 : x Q = 0 := (hx.2 Q).resolve_right (fun h1 ↦ hno Q ⟨⟨v, hvQ⟩, h1⟩ hvQ)
          simp [hvQ, hxQ0]
        · simp [hvQ]
    linarith [hx.1 v]
  have hbot : (⊥ : Finset V) ∉ parts := by
    simp [parts]
  exact
    { parts := parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hpdisj
      sup_parts := hsup
      bot_notMem := hbot }

/-- When `lam ∅ = 0` (`IsFailureRateFn`), `partitionCost` of `masterVecToFinpartition hx` equals
`lpmObj x`. -/
theorem partitionCost_masterVecToFinpartition_eq {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam)
    {x : Finset V → ℝ} (hx : IsMasterFeasible x) :
    partitionCost G D w ell lam (masterVecToFinpartition hx) = lpmObj G D w ell lam x := by
  classical
  let P := masterVecToFinpartition hx
  change ∑ Q ∈ P.parts, lruCost G D w ell lam Q = ∑ Q : Finset V, lruCost G D w ell lam Q * x Q
  have hmem (Q : Finset V) : Q ∈ P.parts ↔ Q.Nonempty ∧ x Q = 1 := by
    simp [P, masterVecToFinpartition]
  have hsub := Finset.sum_subset (s₁ := P.parts) (s₂ := Finset.univ)
    (f := fun Q ↦ lruCost G D w ell lam Q * x Q) (Finset.subset_univ P.parts) fun Q _ hnot ↦ by
      rw [hmem] at hnot
      rcases Q.eq_empty_or_nonempty with rfl | hne
      · simp [lruCost_def, hlam.map_empty]
      · have hx0 : x Q = 0 := (hx.2 Q).resolve_right fun h1 ↦ hnot ⟨hne, h1⟩
        rw [hx0, mul_zero]
  rw [← hsub]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [((hmem Q).mp hQ).2, mul_one]

/-- For any optimal solution `x` to `LPM` (under `0 ≤ w e`, `0 < ell v`, and `IsFailureRateFn lam`),
every nonempty `Q` with `0 < x Q` induces a connected subgraph of `G`. -/
theorem isConnected_induce_of_isLPMOptimal {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} (hell : ∀ v, 0 < ell v)
    {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam)
    {x : Finset V → ℝ} (hopt : IsLPMOptimal G D w ell lam x)
    {Q : Finset V} (hQ_ne : Q.Nonempty) (hQ_pos : 0 < x Q) :
    (G.induce (Q : Set V)).Connected := by
  classical
  by_contra hnotconn
  let 𝒥 := inducedComponents G Q
  let y : Finset V → ℝ := fun R ↦
    if R = Q then 0 else x R + if R ∈ 𝒥.parts then x Q else 0
  have hQ_notJ : Q ∉ 𝒥.parts := by
    intro hQJ
    have hcard_gt : 1 < 𝒥.parts.card := by
      by_contra hle
      exact hnotconn (isConnected_of_card_inducedComponents_le_one hQ_ne (not_lt.mp hle))
    obtain ⟨J₁, hJ₁, J₂, hJ₂, h12⟩ := Finset.one_lt_card.mp hcard_gt
    let K : Finset V := if Q = J₁ then J₂ else J₁
    have hK_mem : K ∈ 𝒥.parts := by by_cases h : Q = J₁ <;> simp [K, h, hJ₁, hJ₂]
    have hKQ : K ≠ Q := by
      by_cases h : Q = J₁
      · simp only [K, h, ↓reduceIte]; exact h12.symm
      · simp only [K, h, ↓reduceIte]; exact Ne.symm h
    obtain ⟨v₂, hv₂⟩ := Finset.nonempty_iff_ne_empty.mpr (𝒥.ne_bot hK_mem)
    exact Finset.disjoint_left.mp (𝒥.disjoint hK_mem hQJ hKQ) hv₂ (𝒥.le hK_mem hv₂)
  have hsub_erase : 𝒥.parts ⊆ Finset.univ.erase Q := fun J hJ ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hQ_notJ (heq ▸ hJ), Finset.mem_univ J⟩
  have hy_part (v : V) : ∑ R : Finset V, (if v ∈ R then y R else 0) = 1 := by
    have hx_part := hopt.1.1 v
    have hsplit_y :
        ∑ R : Finset V, (if v ∈ R then y R else 0) =
          (∑ R ∈ Finset.univ.erase Q, if v ∈ R then x R else 0) +
            ∑ R ∈ 𝒥.parts, if v ∈ R then x Q else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q)]
      have hyQ : (if v ∈ Q then y Q else 0) = 0 := by simp [y]
      rw [hyQ, zero_add]
      have hsum_add :
          ∑ R ∈ Finset.univ.erase Q, (if v ∈ R then y R else 0) =
            (∑ R ∈ Finset.univ.erase Q, if v ∈ R then x R else 0) +
              ∑ R ∈ Finset.univ.erase Q,
                if R ∈ 𝒥.parts then (if v ∈ R then x Q else 0) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hRQ : R ≠ Q := (Finset.mem_erase.mp hR).1
        have hyR : y R = x R + if R ∈ 𝒥.parts then x Q else 0 := by simp [y, hRQ]
        rw [hyR]
        split_ifs <;> ring
      rw [hsum_add]
      congr 1
      have hsub_J := Finset.sum_subset (s₁ := 𝒥.parts) (s₂ := Finset.univ.erase Q)
        (f := fun R ↦ if R ∈ 𝒥.parts then (if v ∈ R then x Q else 0) else 0)
        hsub_erase (fun R _ hnot ↦ by simp [hnot])
      rw [← hsub_J]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      simp [hJ]
    have hJ_sum : (∑ R ∈ 𝒥.parts, if v ∈ R then x Q else 0) = if v ∈ Q then x Q else 0 := by
      by_cases hvQ : v ∈ Q
      · obtain ⟨J₀, hJ₀, hvJ₀⟩ := 𝒥.exists_mem hvQ
        rw [Finset.sum_eq_single J₀]
        · simp [hvQ, hvJ₀]
        · intro J hJ hne
          have hvnot : v ∉ J := Finset.disjoint_left.mp (𝒥.disjoint hJ₀ hJ hne.symm) hvJ₀
          simp [hvnot]
        · intro hnot; exact False.elim (hnot hJ₀)
      · refine (Finset.sum_eq_zero fun J hJ ↦ ?_).trans (by simp [hvQ])
        have hvnot : v ∉ J := fun hvJ ↦ hvQ (𝒥.le hJ hvJ)
        simp [hvnot]
    have hx_split := Finset.add_sum_erase Finset.univ (fun R : Finset V ↦ if v ∈ R then x R else 0)
      (Finset.mem_univ Q)
    linarith [hsplit_y, hJ_sum, hx_split, hx_part]
  have hy_feas : IsLPMFeasible y := by
    refine ⟨hy_part, fun R ↦ ?_⟩
    have hy0 : ∀ T : Finset V, 0 ≤ y T := fun T ↦ by
      by_cases hTQ : T = Q
      · simp [y, hTQ]
      · have hyT : y T = x T + if T ∈ 𝒥.parts then x Q else 0 := by simp [y, hTQ]
        rw [hyT]
        refine add_nonneg (hopt.1.2 T).1 ?_
        split_ifs
        · exact hQ_pos.le
        · exact le_rfl
    refine ⟨hy0 R, ?_⟩
    rcases R.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have hnot0 : (∅ : Finset V) ∉ 𝒥.parts := 𝒥.bot_notMem
      by_cases h0Q : (∅ : Finset V) = Q
      · simp [y, h0Q]
      · have hy0_eq : y ∅ = x ∅ := by simp [y, h0Q, hnot0]
        rw [hy0_eq]
        exact (hopt.1.2 ∅).2
    · have hle : y R ≤ ∑ T : Finset V, if v ∈ T then y T else 0 := by
        have hterm : y R = if v ∈ R then y R else 0 := by simp [hv]
        rw [hterm]
        refine Finset.single_le_sum (f := fun T : Finset V ↦ if v ∈ T then y T else 0)
          (fun T _ ↦ ?_) (Finset.mem_univ R)
        split_ifs
        · exact hy0 T
        · exact le_rfl
      linarith [hy_part v]
  have hobj_lt : lpmObj G D w ell lam y < lpmObj G D w ell lam x := by
    simp only [lpmObj_def]
    rw [← Finset.add_sum_erase _ (fun R ↦ lruCost G D w ell lam R * y R) (Finset.mem_univ Q),
      ← Finset.add_sum_erase _ (fun R ↦ lruCost G D w ell lam R * x R) (Finset.mem_univ Q)]
    have hyQ : lruCost G D w ell lam Q * y Q = 0 := by simp [y]
    rw [hyQ, zero_add]
    have hexp :
        ∑ R ∈ Finset.univ.erase Q, lruCost G D w ell lam R * y R =
          (∑ R ∈ Finset.univ.erase Q, lruCost G D w ell lam R * x R) +
            x Q * ∑ J ∈ 𝒥.parts, lruCost G D w ell lam J := by
      have h1 :
          ∑ R ∈ Finset.univ.erase Q, lruCost G D w ell lam R * y R =
            (∑ R ∈ Finset.univ.erase Q, lruCost G D w ell lam R * x R) +
              ∑ R ∈ Finset.univ.erase Q,
                if R ∈ 𝒥.parts then lruCost G D w ell lam R * x Q else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hRQ : R ≠ Q := (Finset.mem_erase.mp hR).1
        have hyR : y R = x R + if R ∈ 𝒥.parts then x Q else 0 := by simp [y, hRQ]
        rw [hyR]
        split_ifs <;> ring
      rw [h1]
      congr 1
      have hsub_J := Finset.sum_subset (s₁ := 𝒥.parts) (s₂ := Finset.univ.erase Q)
        (f := fun R ↦ if R ∈ 𝒥.parts then lruCost G D w ell lam R * x Q else 0)
        hsub_erase (fun R _ hnot ↦ by simp [hnot])
      rw [← hsub_J, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      simp [hJ, mul_comm]
    rw [hexp]
    have hstrict : x Q * ∑ J ∈ 𝒥.parts, lruCost G D w ell lam J <
        lruCost G D w ell lam Q * x Q := by
      rw [mul_comm (lruCost G D w ell lam Q)]
      exact mul_lt_mul_of_pos_left
        (sum_inducedComponents_lruCost_lt D hw hell hlam hQ_ne hnotconn) hQ_pos
    linarith
  exact not_lt_of_ge (hopt.2 y hy_feas) hobj_lt

end DecidableMaster

end MasterAndLPM

end Papers.arxiv_2308_03388
