module
/-
Source paper attribution (adapted work):
Authors: Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Title: "Hypergraphs defined on algebraic structures", arXiv:2303.00546 (v1),
https://arxiv.org/abs/2303.00546v1
Copyright (c) 2023 Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Source paper licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
of CC BY 4.0.
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source
preprint. No endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.SimpleGraph.Chordal.ChordalHypergraph
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.GroupTheory.PowerGraph.Basic
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Mathlib.GroupTheory.Torsion

/-!
# Hypergraph Preliminaries, Matroid Basis Hypergraphs, Clique Hypergraphs, and Power Hypergraphs

This module develops the foundational hypergraph notions, matroid basis hypergraphs, clique
hypergraph neighborhood identities, vertex-simple hypergraph paths/cycles/Hamiltonicity, and
semigroup power graphs and power hypergraphs introduced in Sections 1 and 4 of Cameron, Lakshmanan,
and Ajith (`arXiv:2303.00546v1`), working inside `namespace Papers.arxiv_2303_00546` and reusing
the canonical `SimpleGraph.cliqueHypergraph` from `PaperLib`:

1. **Hypergraph regularity and closed neighborhoods**: `Papers.arxiv_2303_00546.IsDegreeRegular`
   and `Papers.arxiv_2303_00546.closedNeighborSet`, together with compatibility with
   `Hypergraph.primalGraph`.
2. **Matroid basis hypergraphs**: `Papers.arxiv_2303_00546.basisHypergraph`, nonemptiness of its
   hyperedge set, the basis exchange axiom (`Papers.arxiv_2303_00546.basisHypergraph_exchange`),
   and `M.rank`-uniformity for finite-rank matroids
   (`Papers.arxiv_2303_00546.basisHypergraph_isUniform`).
3. **Maximal-clique hypergraphs of simple graphs**: Zorn extension of arbitrary cliques to maximal
   cliques (`Papers.arxiv_2303_00546.exists_mem_cliqueHypergraph_of_isClique`) and unconditional
   equality of open and closed neighborhoods in a simple graph and its canonical clique hypergraph
   `Γ.cliqueHypergraph` (`Papers.arxiv_2303_00546.cliqueHypergraph_neighborSet`,
   `Papers.arxiv_2303_00546.cliqueHypergraph_closedNeighborSet`).
4. **Dharmarajan–Kannan vs Berge paths, cycles, and Hamiltonicity**: vertex-simple hypergraph paths
   `Papers.arxiv_2303_00546.IsVertexPath`, vertex-simple cycles
   `Papers.arxiv_2303_00546.IsVertexCycle`, spanning Hamiltonicity
   `Papers.arxiv_2303_00546.IsHamiltonian`, lifting of simple-graph spanning cycles
   (`Papers.arxiv_2303_00546.isHamiltonian_of_primalGraph_cycle`,
   `Papers.arxiv_2303_00546.isHamiltonian_cliqueHypergraph_of_cycle`), and Voloshin's
   distinct-edge Berge Hamiltonicity `Papers.arxiv_2303_00546.IsBergeHamiltonian` with its size
   lower bound `Papers.arxiv_2303_00546.IsBergeHamiltonian.order_le_size`.
5. **Semigroup power graphs and power hypergraphs**: positive-power graph
   `Papers.arxiv_2303_00546.semigroupPowerGraph` and power hypergraph
   `Papers.arxiv_2303_00546.powerHypergraph`, identification with the clique hypergraph of
   `Papers.arxiv_2303_00546.semigroupPowerGraph`, and agreement with `Group.powerGraph` on
   torsion (`IsMulTorsion`) and finite groups.

## Main declarations

- `Papers.arxiv_2303_00546.IsDegreeRegular`, `Papers.arxiv_2303_00546.closedNeighborSet`,
  `Papers.arxiv_2303_00546.primalGraph_closedNeighborSet`
- `Papers.arxiv_2303_00546.basisHypergraph`,
  `Papers.arxiv_2303_00546.basisHypergraph_edgeSet_nonempty`,
  `Papers.arxiv_2303_00546.basisHypergraph_exchange`,
  `Papers.arxiv_2303_00546.basisHypergraph_isUniform`
- `Papers.arxiv_2303_00546.exists_mem_cliqueHypergraph_of_isClique`,
  `Papers.arxiv_2303_00546.cliqueHypergraph_neighborSet`,
  `Papers.arxiv_2303_00546.cliqueHypergraph_closedNeighborSet`
- `Papers.arxiv_2303_00546.IsVertexPath`, `Papers.arxiv_2303_00546.IsVertexCycle`,
  `Papers.arxiv_2303_00546.IsHamiltonian`,
  `Papers.arxiv_2303_00546.isHamiltonian_of_primalGraph_cycle`,
  `Papers.arxiv_2303_00546.isHamiltonian_cliqueHypergraph_of_cycle`,
  `Papers.arxiv_2303_00546.IsBergeHamiltonian`,
  `Papers.arxiv_2303_00546.IsBergeHamiltonian.order_le_size`
- `Papers.arxiv_2303_00546.IsPowerComparable`,
  `Papers.arxiv_2303_00546.semigroupPowerGraph`,
  `Papers.arxiv_2303_00546.powerHypergraph`,
  `Papers.arxiv_2303_00546.powerHypergraph_eq_cliqueHypergraph`,
  `Papers.arxiv_2303_00546.semigroupPowerGraph_eq_of_isMulTorsion`,
  `Papers.arxiv_2303_00546.semigroupPowerGraph_eq`,
  `Papers.arxiv_2303_00546.powerHypergraph_eq_groupPowerGraph_cliqueHypergraph`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 1 (lines 56–58): `Papers.arxiv_2303_00546.IsDegreeRegular`.
  - Section 1 (lines 70–80): `Papers.arxiv_2303_00546.basisHypergraph`,
    `Papers.arxiv_2303_00546.basisHypergraph_edgeSet_nonempty`,
    `Papers.arxiv_2303_00546.basisHypergraph_exchange`,
    `Papers.arxiv_2303_00546.basisHypergraph_isUniform`.
  - Section 1, Definition (lines 96–98): `Papers.arxiv_2303_00546.closedNeighborSet`.
  - Section 1,  (lines 102–109):
    `Papers.arxiv_2303_00546.cliqueHypergraph_neighborSet`,
    `Papers.arxiv_2303_00546.cliqueHypergraph_closedNeighborSet`.
  - Section 4 (lines 224–228, 244–246): `Papers.arxiv_2303_00546.semigroupPowerGraph`,
    `Papers.arxiv_2303_00546.powerHypergraph`,
    `Papers.arxiv_2303_00546.powerHypergraph_eq_cliqueHypergraph`.
  - Section 4.1, Definitions &  (lines 302–325, 334–340):
    `Papers.arxiv_2303_00546.IsVertexPath`, `Papers.arxiv_2303_00546.IsVertexCycle`,
    `Papers.arxiv_2303_00546.IsHamiltonian`,
    `Papers.arxiv_2303_00546.isHamiltonian_of_primalGraph_cycle`,
    `Papers.arxiv_2303_00546.IsBergeHamiltonian`,
    `Papers.arxiv_2303_00546.IsBergeHamiltonian.order_le_size`.

## Formalization Notes

None in this module (Proposition  is proved unconditionally for arbitrary simple
graphs without requiring finiteness of the vertex carrier).
-/

@[expose] public section

namespace SimpleGraph
export PaperLib.SimpleGraph (cliqueHypergraph cliqueHypergraph_edgeSet
  mem_cliqueHypergraph_edgeSet_iff)
end SimpleGraph

namespace Papers.arxiv_2303_00546

open scoped Hypergraph

/-! ### 1. Hypergraph Regularity and Closed Neighborhoods -/

section RegularityAndClosedNeighborhood

variable {V : Type*}

/-- A hypergraph `H` is *`d`-regular* (`d : ℕ`) if every vertex `v ∈ V(H)` is incident with
finitely many hyperedges and satisfies `H.degree v = d`. -/
def IsDegreeRegular (H : Hypergraph V) (d : ℕ) : Prop :=
  ∀ v ∈ V(H), (H.incEdges v).Finite ∧ H.degree v = d

lemma isDegreeRegular_def (H : Hypergraph V) (d : ℕ) :
    IsDegreeRegular H d ↔ ∀ v ∈ V(H), (H.incEdges v).Finite ∧ H.degree v = d := Iff.rfl

@[simp, grind =]
theorem isDegreeRegular_iff {H : Hypergraph V} {d : ℕ} :
    IsDegreeRegular H d ↔ ∀ v ∈ V(H), (H.incEdges v).Finite ∧ H.degree v = d := Iff.rfl

/-- Every vertex in a `d`-regular hypergraph has finitely many incident hyperedges. -/
theorem IsDegreeRegular.finite_incEdges {H : Hypergraph V} {d : ℕ} (hr : IsDegreeRegular H d)
    {v : V} (hv : v ∈ V(H)) : (H.incEdges v).Finite :=
  (hr v hv).1

/-- Every vertex in a `d`-regular hypergraph has degree `d`. -/
theorem IsDegreeRegular.degree_eq {H : Hypergraph V} {d : ℕ} (hr : IsDegreeRegular H d) {v : V}
    (hv : v ∈ V(H)) : H.degree v = d :=
  (hr v hv).2

/-- The empty hypergraph `⊥` is vacuously `d`-regular for every `d : ℕ`. -/
theorem bot_isDegreeRegular (d : ℕ) : IsDegreeRegular (⊥ : Hypergraph V) d := by
  simp [isDegreeRegular_def]

/-- The edgeless hypergraph `Hypergraph.trivialOn s` is `0`-regular. -/
theorem trivialOn_isDegreeRegular_zero (s : Set V) :
    IsDegreeRegular (Hypergraph.trivialOn s) 0 := by
  intro v _
  exact ⟨by simp [Hypergraph.incEdges_def], Hypergraph.trivialOn_degree s v⟩

/-- The *closed neighborhood* $N_H[v] = N_H(v) \cup \{v\}$ of a vertex `v` in a hypergraph `H`. -/
def closedNeighborSet (H : Hypergraph V) (v : V) : Set V :=
  insert v (H.neighborSet v)

lemma closedNeighborSet_def (H : Hypergraph V) (v : V) :
    closedNeighborSet H v = insert v (H.neighborSet v) := rfl

@[simp, grind =]
theorem mem_closedNeighborSet_iff {H : Hypergraph V} {v w : V} :
    w ∈ closedNeighborSet H v ↔ w = v ∨ H.Adj v w := by
  rw [closedNeighborSet_def, Set.mem_insert_iff, Hypergraph.mem_neighborSet_iff]
  by_cases h : w = v <;> simp [h]

/-- Every vertex belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborSet (H : Hypergraph V) (v : V) : v ∈ closedNeighborSet H v :=
  Set.mem_insert v _

/-- The open neighborhood is contained in the closed neighborhood. -/
theorem neighborSet_subset_closedNeighborSet (H : Hypergraph V) (v : V) :
    H.neighborSet v ⊆ closedNeighborSet H v :=
  Set.subset_insert v _

/-- The closed neighborhood of `v` in `H` equals `H.neighborSet v ∪ {v}`. -/
theorem closedNeighborSet_eq_neighborSet_union_singleton (H : Hypergraph V) (v : V) :
    closedNeighborSet H v = H.neighborSet v ∪ {v} := by
  rw [closedNeighborSet_def, Set.union_comm, Set.singleton_union]

/-- The closed neighborhood of `v` in `H.primalGraph` coincides with `closedNeighborSet H v`. -/
theorem primalGraph_closedNeighborSet (H : Hypergraph V) (v : V) :
    H.primalGraph.closedNeighborSet v = closedNeighborSet H v := by
  rw [SimpleGraph.closedNeighborSet_def, closedNeighborSet_def, Hypergraph.primalGraph_neighborSet]

end RegularityAndClosedNeighborhood

/-! ### 2. Basis Hypergraphs of Matroids -/

section BasisHypergraph

variable {V : Type*}

/-- The *basis hypergraph* of a matroid `M : Matroid V`, with vertex set `M.E` and hyperedges
consisting of the bases `{B : Set V | M.IsBase B}` of `M`. -/
def basisHypergraph (M : Matroid V) : Hypergraph V where
  vertexSet := M.E
  edgeSet := {B : Set V | M.IsBase B}
  subset_vertexSet_of_mem_edgeSet' _ hB := hB.subset_ground

lemma basisHypergraph_def (M : Matroid V) :
    basisHypergraph M = ⟨M.E, {B : Set V | M.IsBase B}, fun _ hB ↦ hB.subset_ground⟩ := rfl

@[simp]
theorem basisHypergraph_vertexSet (M : Matroid V) : V(basisHypergraph M) = M.E := rfl

/-- The hyperedge set of `basisHypergraph M` is `{B : Set V | M.IsBase B}`. -/
theorem basisHypergraph_edgeSet (M : Matroid V) :
    E(basisHypergraph M) = {B : Set V | M.IsBase B} := rfl

@[simp, grind =]
theorem mem_basisHypergraph_edgeSet_iff {M : Matroid V} {B : Set V} :
    B ∈ E(basisHypergraph M) ↔ M.IsBase B := Iff.rfl

/-- Every matroid has at least one basis, so `E(basisHypergraph M)` is nonempty. -/
theorem basisHypergraph_edgeSet_nonempty (M : Matroid V) : E(basisHypergraph M).Nonempty := by
  obtain ⟨B, hB, -⟩ := (Matroid.empty_indep M).exists_isBase_superset
  exact ⟨B, hB⟩

/-- **Basis Exchange Axiom for `basisHypergraph M`**: if `A` and `B` are hyperedges of
`basisHypergraph M` and `b ∈ B \ A`, then there exists `a ∈ A \ B` such that `insert b (A \ {a})`
is a hyperedge of `basisHypergraph M`. -/
theorem basisHypergraph_exchange {M : Matroid V} {A B : Set V} {b : V}
    (hA : A ∈ E(basisHypergraph M)) (hB : B ∈ E(basisHypergraph M)) (hb : b ∈ B \ A) :
    ∃ a ∈ A \ B, insert b (A \ {a}) ∈ E(basisHypergraph M) := by
  rw [mem_basisHypergraph_edgeSet_iff] at hA hB
  have hbE : b ∈ M.E := hB.subset_ground hb.1
  have hb' : b ∈ (M.E \ A) \ (M.E \ B) := ⟨⟨hbE, hb.2⟩, fun h ↦ h.2 hb.1⟩
  obtain ⟨a, ha, hbase⟩ := hA.compl_isBase_dual.exchange hB.compl_isBase_dual hb'
  have haA : a ∈ A := by_contra fun haA ↦ ha.2 ⟨ha.1.1, haA⟩
  refine ⟨a, ⟨haA, ha.1.2⟩, ?_⟩
  rw [mem_basisHypergraph_edgeSet_iff]
  have hset : M.E \ insert a ((M.E \ A) \ {b}) = insert b (A \ {a}) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hxb : x = b
    · subst hxb
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hbE, fun h ↦ h.elim (fun h' ↦ hb.2 (h' ▸ haA))
        fun h' ↦ h'.2 rfl⟩⟩
    · simp only [hxb, false_or, not_false_eq_true, and_true]
      exact ⟨fun ⟨hxE, hx⟩ ↦ ⟨by_contra fun hxA ↦ hx (Or.inr ⟨hxE, hxA⟩),
          fun hxa ↦ hx (Or.inl hxa)⟩,
        fun ⟨hxA, hxa⟩ ↦ ⟨hA.subset_ground hxA,
          by rintro (rfl | ⟨-, hxA'⟩); exacts [hxa rfl, hxA' hxA]⟩⟩
  exact hset ▸ hbase.compl_isBase_of_dual

/-- Any two hyperedges of `basisHypergraph M` have the same natural cardinality. -/
theorem basisHypergraph_ncard_eq {M : Matroid V} {A B : Set V}
    (hA : A ∈ E(basisHypergraph M)) (hB : B ∈ E(basisHypergraph M)) :
    A.ncard = B.ncard :=
  hA.ncard_eq_ncard_of_isBase hB

/-- For any finite-rank matroid `M`, `basisHypergraph M` is `M.rank`-uniform. -/
theorem basisHypergraph_isUniform (M : Matroid V) [Matroid.RankFinite M] :
    (basisHypergraph M).IsUniform M.rank :=
  fun _ hB ↦ ⟨hB.finite, hB.ncard_eq_rank⟩

end BasisHypergraph

/-! ### 3. Clique Hypergraphs of Simple Graphs -/

section CliqueHypergraph

variable {V : Type*}

/-- Every clique `s` of a simple graph `Γ` (finite or infinite) is contained in a maximal clique,
i.e., a hyperedge of `Γ.cliqueHypergraph`. -/
theorem exists_mem_cliqueHypergraph_of_isClique {Γ : SimpleGraph V} {s : Set V}
    (hs : Γ.IsClique s) : ∃ c ∈ E(Γ.cliqueHypergraph), s ⊆ c := by
  have hchain : ∀ C ⊆ {c : Set V | Γ.IsClique c}, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ ub ∈ {c : Set V | Γ.IsClique c}, ∀ a ∈ C, a ⊆ ub := by
    intro C hC hc _
    refine ⟨⋃₀ C, ?_, fun a ha ↦ Set.subset_sUnion_of_mem ha⟩
    rintro x ⟨c₁, hc₁, hx⟩ y ⟨c₂, hc₂, hy⟩ hxy
    rcases hc.total hc₁ hc₂ with h12 | h21
    · exact hC hc₂ (h12 hx) hy hxy
    · exact hC hc₁ hx (h21 hy) hxy
  obtain ⟨c, hsc, hcmax⟩ := zorn_subset_nonempty {c : Set V | Γ.IsClique c} hchain s hs
  exact ⟨c, hcmax, hsc⟩

/-- Every vertex `v : V` belongs to at least one hyperedge of `Γ.cliqueHypergraph`. -/
theorem exists_mem_cliqueHypergraph_of_vertex (Γ : SimpleGraph V) (v : V) :
    ∃ c ∈ E(Γ.cliqueHypergraph), v ∈ c := by
  obtain ⟨c, hc, hsub⟩ := exists_mem_cliqueHypergraph_of_isClique (Γ.isClique_singleton v)
  exact ⟨c, hc, hsub (Set.mem_singleton v)⟩

/-- Two distinct vertices are adjacent in `Γ.cliqueHypergraph` if and only if they are adjacent in
`Γ`. -/
theorem cliqueHypergraph_adj_iff {Γ : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    Γ.cliqueHypergraph.Adj u v ↔ Γ.Adj u v := by
  refine ⟨?_, fun hadj ↦ ?_⟩
  · rintro ⟨c, hc, hu, hv⟩
    exact hc.prop hu hv huv
  · have hpair : Γ.IsClique ({u, v} : Set V) := by
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · have hy' : y = v :=
          Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hy).resolve_left hxy.symm)
        exact hy' ▸ hadj
      · have hx'' : x = v := Set.mem_singleton_iff.mp hx'
        subst hx''
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact hadj.symm
        · exact (hxy (Set.mem_singleton_iff.mp hy').symm).elim
    obtain ⟨c, hc, hsub⟩ := exists_mem_cliqueHypergraph_of_isClique hpair
    exact ⟨c, hc, hsub (Set.mem_insert u {v}), hsub (Set.mem_insert_of_mem u rfl)⟩

private lemma primalGraph_cliqueHypergraph_eq (Γ : SimpleGraph V) :
    Γ.cliqueHypergraph.primalGraph = Γ := by
  ext u v
  rw [Hypergraph.primalGraph_adj]
  by_cases huv : u = v
  · subst huv; simp
  · exact ⟨fun h ↦ (cliqueHypergraph_adj_iff huv).mp h.2,
      fun h ↦ ⟨huv, (cliqueHypergraph_adj_iff huv).mpr h⟩⟩

/-- **Open Neighborhood Coincidence for Clique Hypergraphs**: for any simple graph `Γ` (without
requiring finiteness of `V`) and any vertex `v : V`, the open neighborhood of `v` in
`Γ.cliqueHypergraph` equals `Γ.neighborSet v`. -/
theorem cliqueHypergraph_neighborSet (Γ : SimpleGraph V) (v : V) :
    Γ.cliqueHypergraph.neighborSet v = Γ.neighborSet v := by
  rw [← Hypergraph.primalGraph_neighborSet, primalGraph_cliqueHypergraph_eq]

/-- **Closed Neighborhood Coincidence for Clique Hypergraphs**: for any simple graph `Γ` and any
vertex `v : V`, the closed neighborhood of `v` in `Γ.cliqueHypergraph` equals
`Γ.closedNeighborSet v`. -/
@[simp]
theorem cliqueHypergraph_closedNeighborSet (Γ : SimpleGraph V) (v : V) :
    closedNeighborSet Γ.cliqueHypergraph v = Γ.closedNeighborSet v := by
  rw [← primalGraph_closedNeighborSet, primalGraph_cliqueHypergraph_eq]

end CliqueHypergraph

/-! ### 4. Dharmarajan–Kannan vs Berge Hypergraph Paths, Cycles, and Hamiltonicity -/

section PathsCyclesAndHamiltonicity

variable {V : Type*} {H : Hypergraph V}

/-- A hypergraph walk `w : H.Walk u v` is a *vertex-simple path* (in the sense of
Dharmarajan–Kannan) if its endpoints `u` and `v` are distinct and its visited vertices
`w.vertices` are pairwise distinct (allowing repeated hyperedges along `w.edges`). -/
def IsVertexPath {u v : V} (w : H.Walk u v) : Prop :=
  u ≠ v ∧ w.vertices.Nodup

lemma isVertexPath_def {u v : V} (w : H.Walk u v) :
    IsVertexPath w ↔ u ≠ v ∧ w.vertices.Nodup := Iff.rfl

@[simp, grind =]
theorem isVertexPath_iff {u v : V} {w : H.Walk u v} :
    IsVertexPath w ↔ u ≠ v ∧ w.vertices.Nodup := Iff.rfl

/-- Every Berge path between distinct vertices is a Dharmarajan–Kannan vertex-simple path. -/
theorem isVertexPath_of_isPath {u v : V} {w : H.Walk u v} (hw : w.IsPath) (hne : u ≠ v) :
    IsVertexPath w :=
  ⟨hne, hw.1⟩

/-- A closed hypergraph walk `w : H.Walk u u` is a *vertex-simple cycle* (in the sense of
Dharmarajan–Kannan) if it has length at least `3` and its `w.length` cycle vertices
`w.vertices.tail` are pairwise distinct (allowing repeated hyperedges along `w.edges`). -/
def IsVertexCycle {u : V} (w : H.Walk u u) : Prop :=
  3 ≤ w.length ∧ w.vertices.tail.Nodup

lemma isVertexCycle_def {u : V} (w : H.Walk u u) :
    IsVertexCycle w ↔ 3 ≤ w.length ∧ w.vertices.tail.Nodup := Iff.rfl

@[simp, grind =]
theorem isVertexCycle_iff {u : V} {w : H.Walk u u} :
    IsVertexCycle w ↔ 3 ≤ w.length ∧ w.vertices.tail.Nodup := Iff.rfl

/-- Every Berge cycle of length at least `3` is a Dharmarajan–Kannan vertex-simple cycle. -/
theorem isVertexCycle_of_isCycle {u : V} {w : H.Walk u u} (hw : w.IsCycle) (hlen : 3 ≤ w.length) :
    IsVertexCycle w :=
  ⟨hlen, hw.2.1⟩

/-- Every Dharmarajan–Kannan cycle in `H` requires `V(H)` to contain at least `3` distinct
vertices, so `3 ≤ H.order` whenever `V(H)` is finite. -/
theorem IsVertexCycle.three_le_order {u : V} {w : H.Walk u u} (hw : IsVertexCycle w)
    (hV : V(H).Finite) : 3 ≤ H.order := by
  classical
  have hsub : w.vertices.tail.toFinset ⊆ hV.toFinset := fun x hx ↦
    hV.mem_toFinset.mpr
      (w.mem_vertexSet_of_mem_vertices (List.mem_of_mem_tail (List.mem_toFinset.mp hx)))
  have hlen : w.vertices.tail.length = w.length := by
    have h := w.length_vertices
    rw [w.vertices_eq_cons_tail, List.length_cons] at h
    omega
  calc 3 ≤ w.length := hw.1
    _ = w.vertices.tail.length := hlen.symm
    _ = w.vertices.tail.toFinset.card := (List.toFinset_card_of_nodup hw.2).symm
    _ ≤ hV.toFinset.card := Finset.card_le_card hsub
    _ = H.order := by rw [Hypergraph.order_def, Set.ncard_eq_toFinset_card V(H) hV]

/-- A hypergraph `H` is *Hamiltonian* (in the sense of Dharmarajan–Kannan) if it admits a
vertex-simple cycle `w` whose vertex set `{x : V | x ∈ w.vertices}` equals `V(H)`. -/
def IsHamiltonian (H : Hypergraph V) : Prop :=
  ∃ u ∈ V(H), ∃ w : H.Walk u u, IsVertexCycle w ∧ {x : V | x ∈ w.vertices} = V(H)

lemma isHamiltonian_def (H : Hypergraph V) :
    IsHamiltonian H ↔
      ∃ u ∈ V(H), ∃ w : H.Walk u u, IsVertexCycle w ∧ {x : V | x ∈ w.vertices} = V(H) := Iff.rfl

@[simp, grind =]
theorem isHamiltonian_iff {H : Hypergraph V} :
    IsHamiltonian H ↔
      ∃ u ∈ V(H), ∃ w : H.Walk u u, IsVertexCycle w ∧ {x : V | x ∈ w.vertices} = V(H) := Iff.rfl

private lemma walk_vertReachable_of_mem_vertices {a b : V} (p : H.Walk a b) :
    ∀ z ∈ p.vertices, H.VertReachable a z := by
  induction p with
  | nil ha =>
    intro z hz
    rw [Hypergraph.Walk.vertices_nil, List.mem_singleton] at hz
    subst hz
    exact Hypergraph.VertReachable.refl ha
  | @cons a₀ b₀ _ e he ha hb _ q ih =>
    intro z hz
    simp only [Hypergraph.Walk.vertices_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact Hypergraph.VertReachable.refl (H.mem_vertexSet_of_mem_edgeSet he ha)
    · exact (Hypergraph.VertReachable.of_mem_edgeSet he ha hb).trans (ih z hzq)

/-- Every Hamiltonian hypergraph is connected. -/
theorem IsHamiltonian.isConnected {H : Hypergraph V} (hH : IsHamiltonian H) : H.IsConnected := by
  obtain ⟨u, hu, w, -, hspan⟩ := hH
  refine ⟨⟨u, hu⟩, fun x hx y hy ↦ ?_⟩
  have hxu : x ∈ w.vertices := (Set.ext_iff.mp hspan x).mpr hx
  have hyu : y ∈ w.vertices := (Set.ext_iff.mp hspan y).mpr hy
  exact (walk_vertReachable_of_mem_vertices w x hxu).symm.trans
    (walk_vertReachable_of_mem_vertices w y hyu)

/-- Every Hamiltonian hypergraph has a finite vertex set (since a cycle has finitely many
vertices). -/
theorem IsHamiltonian.finite_vertexSet {H : Hypergraph V} (hH : IsHamiltonian H) :
    V(H).Finite := by
  obtain ⟨_, _, w, -, hspan⟩ := hH
  rw [← hspan]
  exact w.vertices.finite_toSet

/-- Every Hamiltonian hypergraph has order at least `3`. -/
theorem IsHamiltonian.three_le_order {H : Hypergraph V} (hH : IsHamiltonian H) : 3 ≤ H.order := by
  have hV := hH.finite_vertexSet
  obtain ⟨_, _, w, hw, -⟩ := hH
  exact hw.three_le_order hV

private noncomputable def liftPrimalWalk {H : Hypergraph V} {u v : V} :
    H.primalGraph.Walk u v → u ∈ V(H) → H.Walk u v
  | .nil, hu => Hypergraph.Walk.nil hu
  | .cons hadj q, _ =>
    let hne := (Hypergraph.primalGraph_adj.mp hadj).1
    let hex := (Hypergraph.primalGraph_adj.mp hadj).2
    let e := Classical.choose hex
    let he := Classical.choose_spec hex
    Hypergraph.Walk.cons e he.1 he.2.1 he.2.2 hne
      (liftPrimalWalk q (H.mem_vertexSet_of_mem_edgeSet he.1 he.2.2))

private lemma liftPrimalWalk_length {H : Hypergraph V} {u v : V}
    (p : H.primalGraph.Walk u v) (hu : u ∈ V(H)) :
    (liftPrimalWalk p hu).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftPrimalWalk, ih]

private lemma liftPrimalWalk_vertices {H : Hypergraph V} {u v : V}
    (p : H.primalGraph.Walk u v) (hu : u ∈ V(H)) :
    (liftPrimalWalk p hu).vertices = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftPrimalWalk, ih]

/-- **Lifting Graph Spanning Cycles to Hypergraph Hamiltonicity**: if the primal graph
`H.primalGraph` admits a cycle `p : H.primalGraph.Walk u u` whose support equals `V(H)`, then `H`
is Hamiltonian. -/
theorem isHamiltonian_of_primalGraph_cycle {H : Hypergraph V} {u : V}
    (p : H.primalGraph.Walk u u) (hp : p.IsCycle) (hspan : {x : V | x ∈ p.support} = V(H)) :
    IsHamiltonian H := by
  have hu : u ∈ V(H) := hspan ▸ p.start_mem_support
  refine ⟨u, hu, liftPrimalWalk p hu, ?_, ?_⟩
  · rw [isVertexCycle_iff, liftPrimalWalk_length, liftPrimalWalk_vertices]
    exact ⟨hp.three_le_length, hp.support_nodup⟩
  · rwa [liftPrimalWalk_vertices]

/-- In particular, if a simple graph `Γ : SimpleGraph V` admits a spanning cycle `p`, then its
clique hypergraph `Γ.cliqueHypergraph` is Hamiltonian. -/
theorem isHamiltonian_cliqueHypergraph_of_cycle {Γ : SimpleGraph V} {u : V}
    (p : Γ.Walk u u) (hp : p.IsCycle) (hspan : ∀ x : V, x ∈ p.support) :
    IsHamiltonian Γ.cliqueHypergraph := by
  have heq : Γ.cliqueHypergraph.primalGraph = Γ := primalGraph_cliqueHypergraph_eq Γ
  let p' : Γ.cliqueHypergraph.primalGraph.Walk u u := p.mapLe heq.ge
  have hp' : p'.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      simpa [p'] using hp.1.edges_nodup
    · intro hnil
      exact hp.2.1 (by cases p <;> simp_all [p'])
    · simpa [p'] using hp.2.2
  refine isHamiltonian_of_primalGraph_cycle p' hp' ?_
  ext x
  simp [p', hspan x]

/-- A hypergraph `H` is *Berge-Hamiltonian* (in the sense of Voloshin, requiring pairwise distinct
cycle hyperedges) if it admits a Berge cycle `w : H.Walk u u` whose vertex set
`{x : V | x ∈ w.vertices}` equals `V(H)`. -/
def IsBergeHamiltonian (H : Hypergraph V) : Prop :=
  ∃ u ∈ V(H), ∃ w : H.Walk u u, w.IsCycle ∧ {x : V | x ∈ w.vertices} = V(H)

lemma isBergeHamiltonian_def (H : Hypergraph V) :
    IsBergeHamiltonian H ↔
      ∃ u ∈ V(H), ∃ w : H.Walk u u, w.IsCycle ∧ {x : V | x ∈ w.vertices} = V(H) := Iff.rfl

@[simp, grind =]
theorem isBergeHamiltonian_iff {H : Hypergraph V} :
    IsBergeHamiltonian H ↔
      ∃ u ∈ V(H), ∃ w : H.Walk u u, w.IsCycle ∧ {x : V | x ∈ w.vertices} = V(H) := Iff.rfl

private lemma order_eq_length_of_spanning_closed_walk {H : Hypergraph V} {u : V}
    (w : H.Walk u u) (hpos : 0 < w.length) (hnodup : w.vertices.tail.Nodup)
    (hspan : {x : V | x ∈ w.vertices} = V(H)) : H.order = w.length := by
  classical
  have hV : V(H).Finite := by
    rw [← hspan]
    exact w.vertices.finite_toSet
  have hv_eq : hV.toFinset = w.vertices.tail.toFinset := by
    ext x
    rw [hV.mem_toFinset, ← hspan, Set.mem_ofPred_eq, List.mem_toFinset,
      w.vertices_eq_cons_tail, List.mem_cons]
    refine ⟨?_, fun hx ↦ Or.inr hx⟩
    rintro (rfl | hx)
    · cases w with
      | nil _ => simp at hpos
      | cons _ _ _ _ _ q => exact q.end_mem_vertices
    · exact hx
  rw [Hypergraph.order_def, Set.ncard_eq_toFinset_card V(H) hV, hv_eq,
    List.toFinset_card_of_nodup hnodup]
  have h := w.length_vertices
  rw [w.vertices_eq_cons_tail, List.length_cons] at h
  omega

/-- Every Berge-Hamiltonian hypergraph has a finite vertex set. -/
theorem IsBergeHamiltonian.finite_vertexSet {H : Hypergraph V} (hH : IsBergeHamiltonian H) :
    V(H).Finite := by
  obtain ⟨_, _, w, -, hspan⟩ := hH
  rw [← hspan]
  exact w.vertices.finite_toSet

/-- Every Berge-Hamiltonian hypergraph has order at least `2`. -/
theorem IsBergeHamiltonian.two_le_order {H : Hypergraph V} (hH : IsBergeHamiltonian H) :
    2 ≤ H.order := by
  obtain ⟨_, _, w, hw, hspan⟩ := hH
  have hlen : 2 ≤ w.length := hw.1
  have hord := order_eq_length_of_spanning_closed_walk w (by omega) hw.2.1 hspan
  omega

/-- Every Berge-Hamiltonian hypergraph is connected. -/
theorem IsBergeHamiltonian.isConnected {H : Hypergraph V} (hH : IsBergeHamiltonian H) :
    H.IsConnected := by
  obtain ⟨u, hu, w, -, hspan⟩ := hH
  refine ⟨⟨u, hu⟩, fun x hx y hy ↦ ?_⟩
  have hxu : x ∈ w.vertices := (Set.ext_iff.mp hspan x).mpr hx
  have hyu : y ∈ w.vertices := (Set.ext_iff.mp hspan y).mpr hy
  exact (walk_vertReachable_of_mem_vertices w x hxu).symm.trans
    (walk_vertReachable_of_mem_vertices w y hyu)

/-- Every Berge-Hamiltonian hypergraph of order at least `3` is Hamiltonian in the
Dharmarajan–Kannan sense. -/
theorem IsBergeHamiltonian.isHamiltonian {H : Hypergraph V} (hH : IsBergeHamiltonian H)
    (h3 : 3 ≤ H.order) : IsHamiltonian H := by
  obtain ⟨u, hu, w, hw, hspan⟩ := hH
  have hlen : 2 ≤ w.length := hw.1
  have hord := order_eq_length_of_spanning_closed_walk w (by omega) hw.2.1 hspan
  exact ⟨u, hu, w, isVertexCycle_of_isCycle hw (by omega), hspan⟩

/-- **Edge-Count Obstruction to Berge Hamiltonicity**: if a hypergraph `H` with finitely many
hyperedges is Berge-Hamiltonian, then `H.order ≤ H.size` (`|V(H)| ≤ |E(H)|`). -/
theorem IsBergeHamiltonian.order_le_size {H : Hypergraph V} (hH : IsBergeHamiltonian H)
    (hE : E(H).Finite) : H.order ≤ H.size := by
  classical
  obtain ⟨_, _, w, hw, hspan⟩ := hH
  have hlen : 2 ≤ w.length := hw.1
  have hcard_v := order_eq_length_of_spanning_closed_walk w (by omega) hw.2.1 hspan
  have he_sub : w.edges.toFinset ⊆ hE.toFinset := fun e he ↦
    hE.mem_toFinset.mpr (w.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp he))
  have hcard_e : w.length ≤ H.size := by
    calc w.length = w.edges.length := w.length_edges.symm
      _ = w.edges.toFinset.card := (List.toFinset_card_of_nodup hw.2.2).symm
      _ ≤ hE.toFinset.card := Finset.card_le_card he_sub
      _ = H.size := by rw [Hypergraph.size_def, Set.ncard_eq_toFinset_card E(H) hE]
  omega

end PathsCyclesAndHamiltonicity

/-! ### 5. Semigroup Power Graphs and Power Hypergraphs -/

section PowerHypergraph

variable {S : Type*} [Semigroup S]

/-- Two elements `a, b : S` of a semigroup are *power-comparable* if `a^m = b` or `b^n = a` for
some positive integer exponents `m, n : ℕ+`. -/
def IsPowerComparable (a b : S) : Prop :=
  (∃ m : ℕ+, Semigroup.ppow a m = b) ∨ (∃ n : ℕ+, Semigroup.ppow b n = a)

lemma isPowerComparable_def (a b : S) :
    IsPowerComparable a b ↔
      (∃ m : ℕ+, Semigroup.ppow a m = b) ∨ (∃ n : ℕ+, Semigroup.ppow b n = a) := Iff.rfl

@[simp, grind =]
theorem isPowerComparable_iff {a b : S} :
    IsPowerComparable a b ↔
      (∃ m : ℕ+, Semigroup.ppow a m = b) ∨ (∃ n : ℕ+, Semigroup.ppow b n = a) := Iff.rfl

/-- Every semigroup element is power-comparable to itself via exponent `1`. -/
@[refl]
theorem isPowerComparable_refl (a : S) : IsPowerComparable a a :=
  Or.inl ⟨1, Semigroup.ppow_one a⟩

@[symm]
theorem IsPowerComparable.symm {a b : S} (h : IsPowerComparable a b) : IsPowerComparable b a :=
  Or.symm h

variable (S) in
/-- The *undirected power graph* $\mathrm{Pow}(S)$ of a semigroup `S` (Chakrabarty–Ghosh–Sen), in
which distinct elements `a ≠ b` are adjacent iff `a^m = b` or `b^n = a` for some `m, n : ℕ+`. -/
def semigroupPowerGraph : SimpleGraph S where
  Adj a b := a ≠ b ∧ IsPowerComparable a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (S) in
lemma semigroupPowerGraph_def :
    semigroupPowerGraph S =
      { Adj := fun a b ↦ a ≠ b ∧ IsPowerComparable a b
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem semigroupPowerGraph_adj {a b : S} :
    (semigroupPowerGraph S).Adj a b ↔ a ≠ b ∧ IsPowerComparable a b := Iff.rfl

variable (S) in
/-- The *power hypergraph* $\mathrm{Pow}_H(S)$ of a semigroup `S`: vertex set `Set.univ` and
hyperedges given by maximal subsets `E ⊆ S` whose elements are pairwise power-comparable. -/
def powerHypergraph : Hypergraph S where
  vertexSet := Set.univ
  edgeSet := {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, IsPowerComparable a b) E}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

variable (S) in
lemma powerHypergraph_def :
    powerHypergraph S =
      ⟨Set.univ, {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, IsPowerComparable a b) E},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem powerHypergraph_vertexSet : V(powerHypergraph S) = Set.univ := rfl

/-- The hyperedge set of `powerHypergraph S` consists of maximal pairwise power-comparable subsets
of `S`. -/
theorem powerHypergraph_edgeSet :
    E(powerHypergraph S) =
      {E : Set S | Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, IsPowerComparable a b) E} := rfl

@[simp, grind =]
theorem mem_powerHypergraph_edgeSet_iff {E : Set S} :
    E ∈ E(powerHypergraph S) ↔
      Maximal (fun s : Set S ↦ ∀ a ∈ s, ∀ b ∈ s, IsPowerComparable a b) E := Iff.rfl

/-- A subset `s : Set S` is pairwise power-comparable if and only if it is a clique in
`semigroupPowerGraph S`. -/
theorem forall_isPowerComparable_iff_isClique {s : Set S} :
    (∀ a ∈ s, ∀ b ∈ s, IsPowerComparable a b) ↔ (semigroupPowerGraph S).IsClique s := by
  refine ⟨fun h a ha b hb hab ↦ ⟨hab, h a ha b hb⟩, fun h a ha b hb ↦ ?_⟩
  by_cases hab : a = b
  · exact hab ▸ isPowerComparable_refl a
  · exact (h ha hb hab).2

variable (S) in
/-- The power hypergraph `powerHypergraph S` coincides with the maximal-clique hypergraph
`(semigroupPowerGraph S).cliqueHypergraph`. -/
theorem powerHypergraph_eq_cliqueHypergraph :
    powerHypergraph S = (semigroupPowerGraph S).cliqueHypergraph := by
  ext x
  · rfl
  · simp only [mem_powerHypergraph_edgeSet_iff, SimpleGraph.mem_cliqueHypergraph_edgeSet_iff,
      forall_isPowerComparable_iff_isClique]

/-- Two distinct vertices are adjacent in `powerHypergraph S` if and only if they are adjacent in
`semigroupPowerGraph S`. -/
theorem powerHypergraph_adj_iff {a b : S} (hab : a ≠ b) :
    (powerHypergraph S).Adj a b ↔ (semigroupPowerGraph S).Adj a b := by
  rw [powerHypergraph_eq_cliqueHypergraph, cliqueHypergraph_adj_iff hab]

/-- Every pairwise power-comparable subset `s ⊆ S` is contained in a hyperedge of
`powerHypergraph S`. -/
theorem exists_mem_powerHypergraph_of_pairwise {s : Set S}
    (hs : ∀ a ∈ s, ∀ b ∈ s, IsPowerComparable a b) :
    ∃ E ∈ E(powerHypergraph S), s ⊆ E := by
  rw [powerHypergraph_eq_cliqueHypergraph]
  exact exists_mem_cliqueHypergraph_of_isClique (forall_isPowerComparable_iff_isClique.mp hs)

end PowerHypergraph

section TorsionPowerBridge

variable {G : Type*} [Group G]

/-- For an element `a : G` of finite order, positive semigroup powers `Semigroup.ppow a m`
(`m : ℕ+`) exhaust the cyclic subgroup `Subgroup.zpowers a`. -/
theorem exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder {a b : G} (ha : IsOfFinOrder a) :
    (∃ m : ℕ+, Semigroup.ppow a m = b) ↔ b ∈ Subgroup.zpowers a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩
    rw [Semigroup.ppow_eq_pow]
    exact Subgroup.npow_mem_zpowers a (m : ℕ)
  · intro hb
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff b a).mp (ha.mem_powers_iff_mem_zpowers.mpr hb)
    subst hn
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · let m : ℕ+ := ⟨orderOf a, ha.orderOf_pos⟩
      exact ⟨m, (Semigroup.ppow_eq_pow a m).trans (by simp [m, pow_orderOf_eq_one])⟩
    · let m : ℕ+ := ⟨n, hnpos⟩
      exact ⟨m, Semigroup.ppow_eq_pow a m⟩

/-- On any periodic (torsion) group `G`, the semigroup power graph `semigroupPowerGraph G`
coincides with `Group.powerGraph G`. -/
theorem semigroupPowerGraph_eq_of_isMulTorsion (hG : IsMulTorsion G) :
    semigroupPowerGraph G = Group.powerGraph G := by
  ext u v
  simp only [semigroupPowerGraph_adj, isPowerComparable_iff, Group.powerGraph_adj]
  rw [exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (hG u),
    exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (hG v), or_comm]

variable (G) in
/-- On any finite group `G`, `semigroupPowerGraph G` coincides with `Group.powerGraph G`. -/
theorem semigroupPowerGraph_eq [Finite G] :
    semigroupPowerGraph G = Group.powerGraph G :=
  semigroupPowerGraph_eq_of_isMulTorsion fun x ↦ isOfFinOrder_of_finite x

variable (G) in
/-- On any finite group `G`, `powerHypergraph G` equals the clique hypergraph of
`Group.powerGraph G`. -/
theorem powerHypergraph_eq_groupPowerGraph_cliqueHypergraph [Finite G] :
    powerHypergraph G = (Group.powerGraph G).cliqueHypergraph := by
  rw [powerHypergraph_eq_cliqueHypergraph, semigroupPowerGraph_eq]

end TorsionPowerBridge

end Papers.arxiv_2303_00546
