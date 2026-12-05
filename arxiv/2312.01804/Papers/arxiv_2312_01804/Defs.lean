module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Relation
import Mathlib.Order.Antichain
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Structural Lemmas for CG Min-Max Dissatisfaction

This module formalizes the foundational graph-theoretic definitions, allocations, dissatisfaction,
and structural results from Section 2 (`sec:prelim`) of Chiarelli, Dallard, Darmann, Lendl,
Milanič, Muršič, and Pferschy, *Minimizing Maximum Dissatisfaction in the Allocation of
Indivisible Items under a Common Preference Graph* (`arXiv:2312.01804`).

## Main definitions

* `Papers.arxiv_2312_01804.IsDAG`: directed acyclic graph (no directed cycle of positive length).
* `Papers.arxiv_2312_01804.Reaches`, `Papers.arxiv_2312_01804.StrictReaches`: reachability and
  strict preference relations induced by a directed graph.
* `Papers.arxiv_2312_01804.inNeighbors`, `Papers.arxiv_2312_01804.outNeighbors`,
  `Papers.arxiv_2312_01804.pred`, `Papers.arxiv_2312_01804.succ`,
  `Papers.arxiv_2312_01804.predClosed`, `Papers.arxiv_2312_01804.succClosed`:
  neighborhood, predecessor, and successor sets.
* `Papers.arxiv_2312_01804.IsAntichain`, `Papers.arxiv_2312_01804.IsChain`,
  `Papers.arxiv_2312_01804.HasWidthLe`: antichains, chains, and width of a DAG.
* `Papers.arxiv_2312_01804.IsOutTree`, `Papers.arxiv_2312_01804.IsOutStar`,
  `Papers.arxiv_2312_01804.IsOutForest`, `Papers.arxiv_2312_01804.IsOutStarCollection`:
  out-trees, out-stars, out-forests, and collections of out-stars.
* `Papers.arxiv_2312_01804.Allocation`, `Papers.arxiv_2312_01804.dominatedSet`,
  `Papers.arxiv_2312_01804.satisfaction`, `Papers.arxiv_2312_01804.dissatisfaction`,
  `Papers.arxiv_2312_01804.MinMaxFeasible`, `Papers.arxiv_2312_01804.IsOptimalAllocation`:
  item allocations, satisfaction, dissatisfaction, and `CG Min-Max Dissatisfaction`.

## Main results

* `Papers.arxiv_2312_01804.minMaxFeasible_iff_of_gt_card` (Observation `th:kgreatern`):
  if `k > |V|`, then `CG Min-Max Dissatisfaction` is feasible iff `|V| ≤ d`, independently of `G`,
  and the empty allocation is optimal.
* `Papers.arxiv_2312_01804.minMaxFeasible_iff_nonemptyAntichain`
  (Lemma `structure-of-optimal-solutions`): when `k ≤ |V|`, we may restrict without loss of
  generality to allocations assigning each agent a nonempty antichain in `G`.
* `Papers.arxiv_2312_01804.exists_chain_partition_iff_hasWidthLe`: Dilworth's theorem for DAGs
  via `Cslib.Algorithms.Lean.MaxFlow.exists_chain_coloring_iff`.
-/

public section

namespace Papers.arxiv_2312_01804

section GraphDefs

variable {V : Type*}

/-- Reachability in a digraph `G`: `Reaches G u v` holds when there is a directed walk of length
`≥ 0` from `u` to `v`. -/
def Reaches (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- Strict reachability (the induced preference relation `u ≻ v`): there is a directed walk of
positive length from `u` to `v`. -/
def StrictReaches (G : Digraph V) (u v : V) : Prop :=
  Relation.TransGen G.Adj u v

/-- A digraph `G` is a directed acyclic graph (DAG) if no vertex has a directed walk of positive
length back to itself. -/
def IsDAG (G : Digraph V) : Prop :=
  ∀ v : V, ¬ StrictReaches G v v

/-- A digraph has no directed path of length two if no three vertices satisfy `G.Adj u v` and
`G.Adj v w`. -/
def HasNoPathOfLengthTwo (G : Digraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → ¬ G.Adj v w

/-- A vertex `v` is a source of `G` if it has no incoming arcs. -/
def IsSource (G : Digraph V) (v : V) : Prop :=
  ∀ u : V, ¬ G.Adj u v

/-- A vertex `v` is a sink of `G` if it has no outgoing arcs. -/
def IsSink (G : Digraph V) (v : V) : Prop :=
  ∀ u : V, ¬ G.Adj v u

/-- A finite vertex subset `S` is an antichain in `G` if its distinct elements are pairwise
unreachable from each other. -/
def IsAntichain (G : Digraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Reaches G u v

/-- A finite vertex subset `C` is a chain in `G` if any two elements are comparable by
reachability. -/
def IsChain (G : Digraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, Reaches G u v ∨ Reaches G v u

/-- A digraph has width at most `w` if every antichain has cardinality at most `w`. -/
def HasWidthLe (G : Digraph V) (w : ℕ) : Prop :=
  ∀ S : Finset V, IsAntichain G S → S.card ≤ w

theorem reaches_refl (G : Digraph V) (v : V) : Reaches G v v :=
  Relation.ReflTransGen.refl

theorem reaches_single {G : Digraph V} {u v : V} (h : G.Adj u v) : Reaches G u v :=
  Relation.ReflTransGen.single h

theorem reaches_trans {G : Digraph V} {u v w : V}
    (h₁ : Reaches G u v) (h₂ : Reaches G v w) : Reaches G u w :=
  Relation.ReflTransGen.trans h₁ h₂

theorem strictReaches_single {G : Digraph V} {u v : V} (h : G.Adj u v) : StrictReaches G u v :=
  Relation.TransGen.single h

theorem strictReaches_trans {G : Digraph V} {u v w : V}
    (h₁ : StrictReaches G u v) (h₂ : StrictReaches G v w) : StrictReaches G u w :=
  Relation.TransGen.trans h₁ h₂

theorem strictReaches_of_reaches_of_strictReaches {G : Digraph V} {u v w : V}
    (h₁ : Reaches G u v) (h₂ : StrictReaches G v w) : StrictReaches G u w :=
  Relation.TransGen.trans_right h₁ h₂

theorem strictReaches_of_strictReaches_of_reaches {G : Digraph V} {u v w : V}
    (h₁ : StrictReaches G u v) (h₂ : Reaches G v w) : StrictReaches G u w :=
  Relation.TransGen.trans_left h₁ h₂

theorem reaches_of_strictReaches {G : Digraph V} {u v : V} (h : StrictReaches G u v) :
    Reaches G u v :=
  Relation.TransGen.to_reflTransGen h

theorem strictReaches_iff_ne_and_reaches {G : Digraph V} (hG : IsDAG G) {u v : V} :
    StrictReaches G u v ↔ u ≠ v ∧ Reaches G u v := by
  constructor
  · intro h
    refine ⟨fun heq => hG u (heq ▸ h), reaches_of_strictReaches h⟩
  · rintro ⟨hne, h⟩
    cases Relation.reflTransGen_iff_eq_or_transGen.mp h with
    | inl heq => exact absurd heq.symm hne
    | inr ht => exact ht

theorem strictReaches_iff_exists_adj_reaches {G : Digraph V} {u v : V} :
    StrictReaches G u v ↔ ∃ w : V, G.Adj u w ∧ Reaches G w v :=
  Relation.TransGen.head'_iff

theorem isDAG_iff {G : Digraph V} :
    IsDAG G ↔ ∀ v : V, ¬ StrictReaches G v v :=
  Iff.rfl

theorem hasNoPathOfLengthTwo_iff {G : Digraph V} :
    HasNoPathOfLengthTwo G ↔ ∀ u v w : V, G.Adj u v → ¬ G.Adj v w :=
  Iff.rfl

theorem isSource_iff {G : Digraph V} {v : V} :
    IsSource G v ↔ ∀ u : V, ¬ G.Adj u v :=
  Iff.rfl

theorem isSink_iff {G : Digraph V} {v : V} :
    IsSink G v ↔ ∀ u : V, ¬ G.Adj v u :=
  Iff.rfl

theorem isAntichain_iff {G : Digraph V} {S : Finset V} :
    IsAntichain G S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Reaches G u v :=
  Iff.rfl

theorem isChain_iff {G : Digraph V} {C : Finset V} :
    IsChain G C ↔ ∀ u ∈ C, ∀ v ∈ C, Reaches G u v ∨ Reaches G v u :=
  Iff.rfl

theorem hasWidthLe_iff {G : Digraph V} {w : ℕ} :
    HasWidthLe G w ↔ ∀ S : Finset V, IsAntichain G S → S.card ≤ w :=
  Iff.rfl

theorem IsDAG.irrefl {G : Digraph V} (hG : IsDAG G) (v : V) : ¬ G.Adj v v :=
  fun h => hG v (strictReaches_single h)

theorem IsDAG.antisymm {G : Digraph V} (hG : IsDAG G) {u v : V}
    (huv : Reaches G u v) (hvu : Reaches G v u) : u = v := by
  by_contra hne
  have h1 : StrictReaches G u v := (strictReaches_iff_ne_and_reaches hG).mpr ⟨hne, huv⟩
  have h2 : StrictReaches G v u := (strictReaches_iff_ne_and_reaches hG).mpr ⟨Ne.symm hne, hvu⟩
  exact hG u (strictReaches_trans h1 h2)

theorem isDAG_of_hasNoPathOfLengthTwo {G : Digraph V} (hloopless : ∀ v, ¬ G.Adj v v)
    (hno2 : HasNoPathOfLengthTwo G) : IsDAG G := by
  intro v hv
  cases hv with
  | single h => exact hloopless v h
  | tail hab hbc =>
    cases hab with
    | single h1 => exact hno2 _ _ _ h1 hbc
    | tail _ h1 => exact hno2 _ _ _ h1 hbc

theorem isAntichain_empty (G : Digraph V) : IsAntichain G ∅ := by
  intro _ hu
  simp at hu

theorem isAntichain_singleton (G : Digraph V) (v : V) : IsAntichain G {v} := by
  intro u hu w hw hne
  simp only [Finset.mem_singleton] at hu hw
  exact absurd (hu.trans hw.symm) hne

theorem isAntichain_subset {G : Digraph V} {S T : Finset V}
    (hT : IsAntichain G T) (hST : S ⊆ T) : IsAntichain G S :=
  fun u hu v hv hne => hT u (hST hu) v (hST hv) hne

theorem reaches_iff_eq_of_isSource {G : Digraph V} {v : V} (hv : IsSource G v) {u : V} :
    Reaches G u v ↔ u = v := by
  constructor
  · intro h
    cases Relation.ReflTransGen.cases_tail h with
    | inl heq => exact heq.symm
    | inr htail =>
      rcases htail with ⟨w, _, hwv⟩
      exact absurd hwv (hv w)
  · rintro rfl
    exact reaches_refl G u

/-- A directed walk of length `≥ 0` represented as a nonempty vertex list whose consecutive
vertices are joined by arcs. -/
def IsDirectedWalk (G : Digraph V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.Adj u v ∧ IsDirectedWalk G (v :: rest)

/-- A directed path is a directed walk with pairwise distinct vertices. -/
def IsDirectedPath (G : Digraph V) (p : List V) : Prop :=
  IsDirectedWalk G p ∧ p.Nodup

@[simp] theorem isDirectedWalk_nil (G : Digraph V) : IsDirectedWalk G [] ↔ False :=
  Iff.rfl

@[simp] theorem isDirectedWalk_singleton (G : Digraph V) (v : V) : IsDirectedWalk G [v] ↔ True :=
  Iff.rfl

theorem isDirectedPath_iff {G : Digraph V} {p : List V} :
    IsDirectedPath G p ↔ IsDirectedWalk G p ∧ p.Nodup :=
  Iff.rfl

theorem isDirectedWalk_iff_chain {G : Digraph V} {p : List V} :
    IsDirectedWalk G p ↔ p ≠ [] ∧ p.IsChain G.Adj := by
  induction p with
  | nil => simp [IsDirectedWalk]
  | cons u rest ih =>
    cases rest with
    | nil => simp [IsDirectedWalk]
    | cons v tl =>
      simp only [IsDirectedWalk, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
      have := ih
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and] at this
      rw [this]

private theorem exists_directedPath_of_reaches {G : Digraph V} {u v : V} (h : Reaches G u v) :
    ∃ p : List V, IsDirectedPath G p ∧ p.head? = some u ∧ p.getLast? = some v := by
  classical
  induction h with
  | refl =>
    exact ⟨[u], ⟨trivial, List.nodup_singleton u⟩, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, ⟨hwalk, hnodup⟩, hhead, hlast⟩ := ih
    by_cases hc : c ∈ p
    · -- Take the prefix of `p` ending at `c`.
      obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hc
      refine ⟨p₁ ++ [c], ⟨?_, ?_⟩, ?_, ?_⟩
      · have hch := (isDirectedWalk_iff_chain.mp hwalk).2
        rw [hp] at hch
        rw [isDirectedWalk_iff_chain]
        refine ⟨by simp, ?_⟩
        have hsub : List.IsChain G.Adj (p₁ ++ [c]) := by
          have : p₁ ++ c :: p₂ = (p₁ ++ [c]) ++ p₂ := by simp
          rw [this] at hch
          exact hch.left_of_append
        exact hsub
      · rw [hp] at hnodup
        have : p₁ ++ c :: p₂ = (p₁ ++ [c]) ++ p₂ := by simp
        rw [this] at hnodup
        exact hnodup.of_append_left
      · rw [hp] at hhead
        cases p₁ with
        | nil => simpa using hhead
        | cons x xs => simpa using hhead
      · simp
    · refine ⟨p ++ [c], ⟨?_, ?_⟩, ?_, by simp⟩
      · rw [isDirectedWalk_iff_chain] at hwalk ⊢
        refine ⟨by simp, ?_⟩
        exact hwalk.2.append (List.isChain_singleton c) fun x hx y hy => by
          simp only [Option.mem_def] at hx hy
          rw [hlast] at hx
          have hx' : x = b := Option.some.inj hx.symm
          have hy' : y = c := Option.some.inj hy.symm
          rw [hx', hy']
          exact hbc
      · exact hnodup.append (List.nodup_singleton c) (by simpa using hc)
      · cases p with
        | nil => simp at hhead
        | cons x xs => simpa using hhead

/-- A directed walk from `u` to `v` witnesses `Reaches G u v`. -/
theorem reaches_of_isDirectedWalk {G : Digraph V} {p : List V} {u v : V}
    (hwalk : IsDirectedWalk G p) (hhead : p.head? = some u) (hlast : p.getLast? = some v) :
    Reaches G u v := by
  induction p generalizing u with
  | nil => simp at hhead
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rw [← hhead, ← hlast]
      exact reaches_refl G x
    | cons y tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [← hhead]
      have hlast' : (y :: tl).getLast? = some v := by simpa using hlast
      exact reaches_trans (reaches_single hwalk.1) (ih hwalk.2 rfl hlast')

/-- Reachability `Reaches G u v` is equivalent to the existence of a directed path from `u` to `v`.
-/
theorem reaches_iff_exists_directedPath {G : Digraph V} {u v : V} :
    Reaches G u v ↔ ∃ p : List V, IsDirectedPath G p ∧ p.head? = some u ∧ p.getLast? = some v :=
  ⟨exists_directedPath_of_reaches, fun ⟨_, hp, hh, hl⟩ => reaches_of_isDirectedWalk hp.1 hh hl⟩

end GraphDefs

section FiniteGraphDefs

variable {V : Type*} [Fintype V]

/-- The set `N⁻(v)` of in-neighbors of `v` in `G`. -/
noncomputable def inNeighbors (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => G.Adj u v

/-- The set `N⁺(v)` of out-neighbors of `v` in `G`. -/
noncomputable def outNeighbors (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => G.Adj v u

/-- The in-degree of a vertex `v` in `G`. -/
noncomputable def inDegree (G : Digraph V) (v : V) : ℕ :=
  (inNeighbors G v).card

/-- The out-degree of a vertex `v` in `G`. -/
noncomputable def outDegree (G : Digraph V) (v : V) : ℕ :=
  (outNeighbors G v).card

/-- The set of strict predecessors `pred(v)` of `v` in `G`. -/
noncomputable def pred (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => StrictReaches G u v

/-- The set of strict successors `succ(v)` of `v` in `G`. -/
noncomputable def succ (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => StrictReaches G v u

/-- The closed predecessor set `pred[v] = pred(v) ∪ {v}` (all items dominating `v`). -/
noncomputable def predClosed (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => Reaches G u v

/-- The closed successor set `succ[v] = succ(v) ∪ {v}` (all items dominated by `v`). -/
noncomputable def succClosed (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u => Reaches G v u

/-- The set of sources of `G` (vertices of in-degree 0). -/
noncomputable def sources (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v => IsSource G v

/-- Every vertex in `G` has in-degree at most `d`. -/
def MaxInDegreeLe (G : Digraph V) (d : ℕ) : Prop :=
  ∀ v : V, inDegree G v ≤ d

/-- `G` is an out-tree with root `r`: a DAG in which every `v ≠ r` has a unique directed path from
`r` to `v`. -/
def IsOutTree (G : Digraph V) (r : V) : Prop :=
  IsDAG G ∧ ∀ v : V, v ≠ r →
    ∃! p : List V, IsDirectedPath G p ∧ p.head? = some r ∧ p.getLast? = some v

/-- `G` is an out-star with root `r`: an out-tree in which every `v ≠ r` is directly adjacent from
`r` (paths have length at most 1). -/
def IsOutStar (G : Digraph V) (r : V) : Prop :=
  IsOutTree G r ∧ ∀ v : V, v ≠ r → G.Adj r v

/-- `G` is an out-forest: a DAG in which every vertex has in-degree at most 1 (equivalently, a
disjoint union of out-trees). -/
def IsOutForest (G : Digraph V) : Prop :=
  IsDAG G ∧ MaxInDegreeLe G 1

/-- `G` is a collection (disjoint union) of out-stars: an out-forest with no directed path of
length two. -/
def IsOutStarCollection (G : Digraph V) : Prop :=
  IsOutForest G ∧ HasNoPathOfLengthTwo G

@[simp] theorem mem_inNeighbors {G : Digraph V} {u v : V} :
    u ∈ inNeighbors G v ↔ G.Adj u v := by
  classical simp [inNeighbors]

@[simp] theorem mem_outNeighbors {G : Digraph V} {u v : V} :
    u ∈ outNeighbors G v ↔ G.Adj v u := by
  classical simp [outNeighbors]

@[simp] theorem mem_pred {G : Digraph V} {u v : V} :
    u ∈ pred G v ↔ StrictReaches G u v := by
  classical simp [pred]

@[simp] theorem mem_succ {G : Digraph V} {u v : V} :
    u ∈ succ G v ↔ StrictReaches G v u := by
  classical simp [succ]

@[simp] theorem mem_predClosed {G : Digraph V} {u v : V} :
    u ∈ predClosed G v ↔ Reaches G u v := by
  classical simp [predClosed]

@[simp] theorem mem_succClosed {G : Digraph V} {u v : V} :
    u ∈ succClosed G v ↔ Reaches G v u := by
  classical simp [succClosed]

@[simp] theorem mem_sources {G : Digraph V} {v : V} :
    v ∈ sources G ↔ IsSource G v := by
  classical simp [sources]

theorem inDegree_eq_card_inNeighbors (G : Digraph V) (v : V) :
    inDegree G v = (inNeighbors G v).card := by
  rfl

theorem outDegree_eq_card_outNeighbors (G : Digraph V) (v : V) :
    outDegree G v = (outNeighbors G v).card := by
  rfl

theorem maxInDegreeLe_iff {G : Digraph V} {d : ℕ} :
    MaxInDegreeLe G d ↔ ∀ v : V, inDegree G v ≤ d :=
  Iff.rfl

theorem isOutForest_iff {G : Digraph V} :
    IsOutForest G ↔ IsDAG G ∧ MaxInDegreeLe G 1 :=
  Iff.rfl

theorem isOutStarCollection_iff {G : Digraph V} :
    IsOutStarCollection G ↔ IsOutForest G ∧ HasNoPathOfLengthTwo G :=
  Iff.rfl

theorem inDegree_eq_zero_iff {G : Digraph V} {v : V} :
    inDegree G v = 0 ↔ IsSource G v := by
  simp [inDegree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, IsSource]

theorem outDegree_eq_zero_iff {G : Digraph V} {v : V} :
    outDegree G v = 0 ↔ IsSink G v := by
  simp [outDegree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, IsSink]

theorem self_mem_succClosed (G : Digraph V) (v : V) : v ∈ succClosed G v :=
  mem_succClosed.mpr (reaches_refl G v)

theorem self_mem_predClosed (G : Digraph V) (v : V) : v ∈ predClosed G v :=
  mem_predClosed.mpr (reaches_refl G v)

theorem succClosed_subset_of_reaches {G : Digraph V} {u v : V} (h : Reaches G u v) :
    succClosed G v ⊆ succClosed G u := by
  intro w hw
  exact mem_succClosed.mpr (reaches_trans h (mem_succClosed.mp hw))

end FiniteGraphDefs

/-- In any finite DAG, every vertex is reachable from some source. -/
theorem exists_source_reaches {V : Type*} [Finite V] {G : Digraph V} (hG : IsDAG G) (v : V) :
    ∃ s : V, IsSource G s ∧ Reaches G s v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Induction on the cardinality of `pred G v` (strict predecessors).
  suffices ∀ n (x : V), (pred G x).card ≤ n → ∃ s, IsSource G s ∧ Reaches G s x from
    this (pred G v).card v le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    refine ⟨x, ?_, reaches_refl G x⟩
    intro u hux
    have hmem : u ∈ pred G x := mem_pred.mpr (strictReaches_single hux)
    have hpos : 0 < (pred G x).card := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  | succ m ih =>
    intro x hx
    by_cases hs : IsSource G x
    · exact ⟨x, hs, reaches_refl G x⟩
    · simp only [IsSource, not_forall, not_not] at hs
      obtain ⟨u, hux⟩ := hs
      have hsub : pred G u ⊂ pred G x := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => mem_pred.mpr (strictReaches_trans (mem_pred.mp hw)
          (strictReaches_single hux)), ?_⟩
        intro heq
        have hu : u ∈ pred G x := mem_pred.mpr (strictReaches_single hux)
        rw [← heq, mem_pred] at hu
        exact hG u hu
      have hlt : (pred G u).card < (pred G x).card := Finset.card_lt_card hsub
      obtain ⟨s, hs', hsu⟩ := ih u (by omega)
      exact ⟨s, hs', reaches_trans hsu (reaches_single hux)⟩

/-- Every nonempty finite DAG has at least one source. -/
theorem exists_source_of_nonempty {V : Type*} [Finite V] {G : Digraph V} (hG : IsDAG G)
    [Nonempty V] :
    ∃ s : V, IsSource G s := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨s, hs, _⟩ := exists_source_reaches hG v
  exact ⟨s, hs⟩

section FiniteGraphDefs

variable {V : Type*} [Fintype V]

/-- Characterization of out-trees: a DAG `G` is an out-tree with root `r` iff `r` is a source,
every `v ≠ r` has in-degree 1, and every vertex is reachable from `r`. -/
theorem isOutTree_iff {G : Digraph V} {r : V} :
    IsOutTree G r ↔ IsDAG G ∧ IsSource G r ∧ (∀ v : V, v ≠ r → inDegree G v = 1) ∧
      ∀ v : V, Reaches G r v := by
  classical
  constructor
  · rintro ⟨hDAG, huniq⟩
    have hreach : ∀ v, Reaches G r v := by
      intro v
      by_cases hvr : v = r
      · exact hvr ▸ reaches_refl G r
      · obtain ⟨p, ⟨hp, hh, hl⟩, _⟩ := huniq v hvr
        exact reaches_iff_exists_directedPath.mpr ⟨p, hp, hh, hl⟩
    have hsrc : IsSource G r := by
      intro u hur
      exact hDAG r (strictReaches_of_reaches_of_strictReaches (hreach u) (strictReaches_single hur))
    refine ⟨hDAG, hsrc, ?_, hreach⟩
    intro v hvr
    obtain ⟨p, ⟨hp, hh, hl⟩, hpuniq⟩ := huniq v hvr
    -- Every in-neighbor `u` of `v` gives a directed path from `r` to `v` ending in `(u, v)`.
    have hin_eq : ∀ u₁ u₂ : V, G.Adj u₁ v → G.Adj u₂ v → u₁ = u₂ := by
      intro u₁ u₂ h₁ h₂
      obtain ⟨p₁, hp₁, hh₁, hl₁⟩ := reaches_iff_exists_directedPath.mp (hreach u₁)
      obtain ⟨p₂, hp₂, hh₂, hl₂⟩ := reaches_iff_exists_directedPath.mp (hreach u₂)
      have hv_not_p₁ : v ∉ p₁ := by
        intro hv1
        obtain ⟨a, b, hab⟩ := List.append_of_mem hv1
        have hch : List.IsChain G.Adj (v :: b) := by
          have := (isDirectedWalk_iff_chain.mp hp₁.1).2
          rw [hab] at this
          exact this.right_of_append
        have hv_to_u₁ : Reaches G v u₁ := by
          refine reaches_of_isDirectedWalk
            (isDirectedWalk_iff_chain.mpr ⟨by simp, hch⟩) rfl ?_
          rw [hab] at hl₁
          simpa using hl₁
        exact hDAG v (strictReaches_of_reaches_of_strictReaches hv_to_u₁ (strictReaches_single h₁))
      have hv_not_p₂ : v ∉ p₂ := by
        intro hv2
        obtain ⟨a, b, hab⟩ := List.append_of_mem hv2
        have hch : List.IsChain G.Adj (v :: b) := by
          have := (isDirectedWalk_iff_chain.mp hp₂.1).2
          rw [hab] at this
          exact this.right_of_append
        have hv_to_u₂ : Reaches G v u₂ := by
          refine reaches_of_isDirectedWalk
            (isDirectedWalk_iff_chain.mpr ⟨by simp, hch⟩) rfl ?_
          rw [hab] at hl₂
          simpa using hl₂
        exact hDAG v (strictReaches_of_reaches_of_strictReaches hv_to_u₂ (strictReaches_single h₂))
      have mk_path : ∀ (q : List V) (u : V), IsDirectedPath G q → q.head? = some r →
          q.getLast? = some u → G.Adj u v → v ∉ q →
          IsDirectedPath G (q ++ [v]) ∧ (q ++ [v]).head? = some r ∧
            (q ++ [v]).getLast? = some v := by
        intro q u hq hqh hql huv hvn
        refine ⟨⟨?_, ?_⟩, ?_, by simp⟩
        · have hqch := (isDirectedWalk_iff_chain.mp hq.1).2
          rw [isDirectedWalk_iff_chain]
          refine ⟨by simp, hqch.append (List.isChain_singleton v) fun x hx y hy => ?_⟩
          simp only [Option.mem_def] at hx hy
          rw [hql] at hx
          rw [Option.some.inj hx.symm, Option.some.inj hy.symm]
          exact huv
        · exact hq.2.append (List.nodup_singleton v) (by simpa using hvn)
        · cases q with
          | nil => simp at hqh
          | cons x xs => simpa using hqh
      have heq1 : p₁ ++ [v] = p := hpuniq _ (mk_path p₁ u₁ hp₁ hh₁ hl₁ h₁ hv_not_p₁)
      have heq2 : p₂ ++ [v] = p := hpuniq _ (mk_path p₂ u₂ hp₂ hh₂ hl₂ h₂ hv_not_p₂)
      have hp12 : p₁ = p₂ := List.append_inj_left' (heq1.trans heq2.symm) rfl
      rw [hp12] at hl₁
      exact Option.some.inj (hl₁.symm.trans hl₂)
    -- Show `inNeighbors G v` is nonempty (since `v` is reachable from `r ≠ v`).
    have hne : (inNeighbors G v).Nonempty := by
      cases Relation.ReflTransGen.cases_tail (hreach v) with
      | inl heq => exact absurd heq hvr
      | inr htail =>
        rcases htail with ⟨u, _, huv⟩
        exact ⟨u, mem_inNeighbors.mpr huv⟩
    obtain ⟨u₀, hu₀⟩ := hne
    have hsub : inNeighbors G v = {u₀} := by
      ext u
      simp only [mem_inNeighbors, Finset.mem_singleton]
      exact ⟨fun hu => hin_eq u u₀ hu (mem_inNeighbors.mp hu₀),
        fun h => h ▸ mem_inNeighbors.mp hu₀⟩
    simp [inDegree, hsub]
  · rintro ⟨hDAG, hsrc, hindeg, hreach⟩
    refine ⟨hDAG, fun v hvr => ?_⟩
    obtain ⟨p, hp, hh, hl⟩ := reaches_iff_exists_directedPath.mp (hreach v)
    refine ⟨p, ⟨hp, hh, hl⟩, ?_⟩
    -- Prove uniqueness by reverse induction on path length using in-degree = 1.
    suffices ∀ (q₁ q₂ : List V) (x : V),
        IsDirectedPath G q₁ → q₁.head? = some r → q₁.getLast? = some x →
        IsDirectedPath G q₂ → q₂.head? = some r → q₂.getLast? = some x →
        q₁ = q₂ from
      fun q ⟨hq, hqh, hql⟩ => this q p v hq hqh hql hp hh hl
    intro q₁
    induction q₁ using List.reverseRecOn with
    | nil =>
      intro _ _ hq₁; exact absurd hq₁.1 (by simp [IsDirectedWalk])
    | append_singleton l₁ y ih =>
      intro q₂ x hq₁ hh₁ hl₁ hq₂ hh₂ hl₂
      have hyx : y = x := Option.some.inj (by simpa using hl₁)
      subst hyx
      induction q₂ using List.reverseRecOn with
      | nil => exact absurd hq₂.1 (by simp [IsDirectedWalk])
      | append_singleton l₂ z _ =>
        have hzy : z = y := Option.some.inj (by simpa using hl₂)
        rcases hzy with rfl
        cases l₁ with
        | nil =>
          have hyr : z = r := Option.some.inj (by simpa using hh₁)
          cases l₂ with
          | nil => rfl
          | cons a as =>
            have hch := (isDirectedWalk_iff_chain.mp hq₂.1).2
            have hlast_adj : G.Adj ((a :: as).getLast (by simp)) z := by
              have := List.isChain_append.mp hch
              exact this.2.2 _ (by simp [List.getLast?_eq_some_getLast]) z (by simp)
            exact absurd (hyr ▸ hlast_adj) (hsrc _)
        | cons a₁ as₁ =>
          cases l₂ with
          | nil =>
            have hyr : z = r := Option.some.inj (by simpa using hh₂)
            have hch := (isDirectedWalk_iff_chain.mp hq₁.1).2
            have hlast_adj : G.Adj ((a₁ :: as₁).getLast (by simp)) z := by
              have := List.isChain_append.mp hch
              exact this.2.2 _ (by simp [List.getLast?_eq_some_getLast]) z (by simp)
            exact absurd (hyr ▸ hlast_adj) (hsrc _)
          | cons a₂ as₂ =>
            have hyr : z ≠ r := by
              intro heq
              have hch := (isDirectedWalk_iff_chain.mp hq₁.1).2
              have hlast_adj : G.Adj ((a₁ :: as₁).getLast (by simp)) z := by
                have := List.isChain_append.mp hch
                exact this.2.2 _ (by simp [List.getLast?_eq_some_getLast]) z (by simp)
              exact absurd (heq ▸ hlast_adj) (hsrc _)
            have hch₁ := List.isChain_append.mp (isDirectedWalk_iff_chain.mp hq₁.1).2
            have hch₂ := List.isChain_append.mp (isDirectedWalk_iff_chain.mp hq₂.1).2
            set u₁ := (a₁ :: as₁).getLast (by simp)
            set u₂ := (a₂ :: as₂).getLast (by simp)
            have hu₁y : G.Adj u₁ z :=
              hch₁.2.2 u₁ (by simp [u₁, List.getLast?_eq_some_getLast]) z (by simp)
            have hu₂y : G.Adj u₂ z :=
              hch₂.2.2 u₂ (by simp [u₂, List.getLast?_eq_some_getLast]) z (by simp)
            have hu12 : u₁ = u₂ := by
              have hcard : (inNeighbors G z).card = 1 := hindeg z hyr
              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
              have h1 : u₁ ∈ ({w} : Finset V) := hw ▸ mem_inNeighbors.mpr hu₁y
              have h2 : u₂ ∈ ({w} : Finset V) := hw ▸ mem_inNeighbors.mpr hu₂y
              simp only [Finset.mem_singleton] at h1 h2
              exact h1.trans h2.symm
            have hpath₁ : IsDirectedPath G (a₁ :: as₁) :=
              ⟨isDirectedWalk_iff_chain.mpr ⟨by simp, hch₁.1⟩, hq₁.2.of_append_left⟩
            have hpath₂ : IsDirectedPath G (a₂ :: as₂) :=
              ⟨isDirectedWalk_iff_chain.mpr ⟨by simp, hch₂.1⟩, hq₂.2.of_append_left⟩
            have hhead₁ : (a₁ :: as₁).head? = some r := by simpa using hh₁
            have hhead₂ : (a₂ :: as₂).head? = some r := by simpa using hh₂
            have hlast₁ : (a₁ :: as₁).getLast? = some u₁ :=
              List.getLast?_eq_some_getLast (by simp)
            have hlast₂ : (a₂ :: as₂).getLast? = some u₁ :=
              hu12 ▸ List.getLast?_eq_some_getLast (by simp)
            have hleq : a₁ :: as₁ = a₂ :: as₂ :=
              ih (a₂ :: as₂) u₁ hpath₁ hhead₁ hlast₁ hpath₂ hhead₂ hlast₂
            rw [hleq]

/-- Type synonym equipping a finite DAG `G` with its reachability partial order (used internally to
apply Dilworth's theorem without registering any global `PartialOrder` on `V`). -/
private structure ReachPoset (G : Digraph V) where
  val : V

private def reachPosetEquiv (G : Digraph V) : ReachPoset G ≃ V where
  toFun := ReachPoset.val
  invFun := ReachPoset.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

@[instance_reducible]
private def reachPartialOrder {G : Digraph V} (hG : IsDAG G) : PartialOrder (ReachPoset G) where
  le a b := Reaches G a.val b.val
  le_refl a := reaches_refl G a.val
  le_trans _ _ _ := reaches_trans
  le_antisymm a b hab hba := by
    cases a; cases b
    exact congrArg ReachPoset.mk (hG.antisymm hab hba)

/-- **Dilworth's theorem for finite DAGs** (via `Cslib.Algorithms.Lean.MaxFlow`): a finite DAG `G`
can be partitioned into `w` chains if and only if `G` has width at most `w`. -/
theorem exists_chain_partition_iff_hasWidthLe {G : Digraph V} (hG : IsDAG G) (w : ℕ) :
    (∃ f : V → Fin w, ∀ i : Fin w, IsChain G (Finset.univ.filter fun v => f v = i)) ↔
      HasWidthLe G w := by
  classical
  let _ : PartialOrder (ReachPoset G) := reachPartialOrder hG
  let _ : Finite (ReachPoset G) := Finite.of_equiv V (reachPosetEquiv G).symm
  have hdil :=
    Cslib.Algorithms.Lean.MaxFlow.exists_chain_coloring_iff (α := ReachPoset G) (k := w)
  constructor
  · rintro ⟨f, hf⟩ S hS
    have hchain : ∀ i : Fin w,
        _root_.IsChain (· ≤ ·) ((fun x : ReachPoset G => f x.val) ⁻¹' {i}) := by
      intro i a ha b hb _
      have ha' : a.val ∈ Finset.univ.filter fun v => f v = i := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using ha
      have hb' : b.val ∈ Finset.univ.filter fun v => f v = i := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using hb
      exact hf i a.val ha' b.val hb'
    have hA : _root_.IsAntichain (· ≤ ·) ((S.image ReachPoset.mk : Finset (ReachPoset G)) :
        Set (ReachPoset G)) := by
      intro a ha b hb hab hle
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨u, hu, rfl⟩
      rcases hb with ⟨v, hv, rfl⟩
      exact hS u hu v hv (fun huv => hab (congrArg ReachPoset.mk huv)) hle
    have hle := (hdil.mp ⟨fun x => f x.val, hchain⟩) (S.image ReachPoset.mk) hA
    rwa [Finset.card_image_of_injective S (fun _ _ h => ReachPoset.mk.inj h)] at hle
  · intro hw
    have hbound : ∀ A : Finset (ReachPoset G),
        _root_.IsAntichain (· ≤ ·) (A : Set (ReachPoset G)) → A.card ≤ w := by
      intro A hA
      have hS : IsAntichain G (A.image ReachPoset.val) := by
        intro u hu v hv hne huv
        simp only [Finset.mem_image] at hu hv
        rcases hu with ⟨a, ha, rfl⟩
        rcases hv with ⟨b, hb, rfl⟩
        exact hA ha hb (fun hab => hne (congrArg ReachPoset.val hab)) huv
      have := hw (A.image ReachPoset.val) hS
      have hinj : Function.Injective (ReachPoset.val (G := G)) := (reachPosetEquiv G).injective
      rwa [Finset.card_image_of_injective A hinj] at this
    obtain ⟨f, hf⟩ := hdil.mpr hbound
    refine ⟨fun v => f ⟨v⟩, fun i u hu v hv => ?_⟩
    by_cases huv : u = v
    · exact Or.inl (huv ▸ reaches_refl G u)
    · have hu' : (⟨u⟩ : ReachPoset G) ∈ f ⁻¹' {i} := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using hu
      have hv' : (⟨v⟩ : ReachPoset G) ∈ f ⁻¹' {i} := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using hv
      exact hf i hu' hv' (fun h => huv (congrArg ReachPoset.val h))

end FiniteGraphDefs

section Allocations

variable {V : Type*}

/-- An allocation of indivisible items from `V` to `k` agents (`Fin k`) assigns pairwise disjoint
finite subsets of items to the agents. -/
@[ext]
structure Allocation (V : Type*) (k : ℕ) where
  /-- The subset of items allocated to each agent. -/
  items : Fin k → Finset V
  /-- Distinct agents receive disjoint sets of items. -/
  pairwiseDisjoint : ∀ i j : Fin k, i ≠ j → Disjoint (items i) (items j)

/-- The empty allocation giving no items to any agent. -/
def Allocation.empty (V : Type*) (k : ℕ) : Allocation V k where
  items := fun _ => ∅
  pairwiseDisjoint := fun _ _ _ => Finset.disjoint_empty_left ∅

instance (V : Type*) (k : ℕ) : Inhabited (Allocation V k) :=
  ⟨Allocation.empty V k⟩

variable [Fintype V]

/-- The set of items in `G` dominated by a bundle `S ⊆ V`: all `u ∈ V` reachable from some
`v ∈ S`. -/
noncomputable def dominatedSet (G : Digraph V) (S : Finset V) : Finset V := by
  classical exact Finset.univ.filter fun u => ∃ v ∈ S, Reaches G v u

/-- The satisfaction `s_π(i)` of agent `i` under allocation `π` in preference graph `G`: the
number of items dominated by `π.items i`. -/
noncomputable def satisfaction (G : Digraph V) {k : ℕ} (π : Allocation V k) (i : Fin k) : ℕ :=
  (dominatedSet G (π.items i)).card

/-- The dissatisfaction `δ_π(i)` of agent `i` under allocation `π` in preference graph `G`: the
number of items not dominated by any item in `π.items i`. -/
noncomputable def dissatisfaction (G : Digraph V) {k : ℕ} (π : Allocation V k) (i : Fin k) : ℕ := by
  classical exact (Finset.univ \ dominatedSet G (π.items i)).card

/-- Feasibility of the decision problem `CG Min-Max Dissatisfaction`: there exists an allocation to
`k` agents in which every agent has dissatisfaction at most `d`. -/
def MinMaxFeasible (G : Digraph V) (k d : ℕ) : Prop :=
  ∃ π : Allocation V k, ∀ i : Fin k, dissatisfaction G π i ≤ d

/-- An allocation `π` is optimal for `CG Min-Max Dissatisfaction` if whenever any allocation
achieves maximum dissatisfaction at most `d`, so does `π`. -/
def IsOptimalAllocation (G : Digraph V) {k : ℕ} (π : Allocation V k) : Prop :=
  ∀ (π' : Allocation V k) (d : ℕ),
    (∀ i : Fin k, dissatisfaction G π' i ≤ d) → ∀ i : Fin k, dissatisfaction G π i ≤ d

/-- An allocation `π` is a nonempty-antichain allocation if every agent receives a nonempty
antichain in `G`. -/
def IsNonemptyAntichainAlloc (G : Digraph V) {k : ℕ} (π : Allocation V k) : Prop :=
  ∀ i : Fin k, (π.items i).Nonempty ∧ IsAntichain G (π.items i)

theorem satisfaction_eq_card_dominatedSet (G : Digraph V) {k : ℕ} (π : Allocation V k)
    (i : Fin k) :
    satisfaction G π i = (dominatedSet G (π.items i)).card := by
  rfl

theorem dissatisfaction_eq_card_sdiff [DecidableEq V] (G : Digraph V) {k : ℕ}
    (π : Allocation V k) (i : Fin k) :
    dissatisfaction G π i = (Finset.univ \ dominatedSet G (π.items i)).card := by
  classical
  simp only [dissatisfaction]
  congr 1
  ext x
  simp

theorem minMaxFeasible_iff {G : Digraph V} {k d : ℕ} :
    MinMaxFeasible G k d ↔ ∃ π : Allocation V k, ∀ i : Fin k, dissatisfaction G π i ≤ d := by
  rfl

theorem isOptimalAllocation_iff {G : Digraph V} {k : ℕ} {π : Allocation V k} :
    IsOptimalAllocation G π ↔
      ∀ (π' : Allocation V k) (d : ℕ),
        (∀ i : Fin k, dissatisfaction G π' i ≤ d) → ∀ i : Fin k, dissatisfaction G π i ≤ d := by
  rfl

omit [Fintype V] in
theorem isNonemptyAntichainAlloc_iff {G : Digraph V} {k : ℕ} {π : Allocation V k} :
    IsNonemptyAntichainAlloc G π ↔
      ∀ i : Fin k, (π.items i).Nonempty ∧ IsAntichain G (π.items i) := by
  rfl

@[simp] theorem mem_dominatedSet {G : Digraph V} {S : Finset V} {u : V} :
    u ∈ dominatedSet G S ↔ ∃ v ∈ S, Reaches G v u := by
  classical simp [dominatedSet]

@[simp] theorem dominatedSet_empty (G : Digraph V) : dominatedSet G ∅ = ∅ := by
  ext u
  simp

theorem dominatedSet_singleton (G : Digraph V) (v : V) :
    dominatedSet G {v} = succClosed G v := by
  ext u
  simp

theorem dominatedSet_union [DecidableEq V] (G : Digraph V) (S T : Finset V) :
    dominatedSet G (S ∪ T) = dominatedSet G S ∪ dominatedSet G T := by
  ext u
  simp only [mem_dominatedSet, Finset.mem_union]
  constructor
  · rintro ⟨v, hv | hv, hvu⟩
    · exact Or.inl ⟨v, hv, hvu⟩
    · exact Or.inr ⟨v, hv, hvu⟩
  · rintro (⟨v, hv, hvu⟩ | ⟨v, hv, hvu⟩)
    · exact ⟨v, Or.inl hv, hvu⟩
    · exact ⟨v, Or.inr hv, hvu⟩

theorem dominatedSet_eq_biUnion [DecidableEq V] (G : Digraph V) (S : Finset V) :
    dominatedSet G S = S.biUnion (succClosed G) := by
  ext u
  simp

theorem subset_dominatedSet (G : Digraph V) (S : Finset V) : S ⊆ dominatedSet G S :=
  fun v hv => mem_dominatedSet.mpr ⟨v, hv, reaches_refl G v⟩

theorem dominatedSet_mono {G : Digraph V} {S T : Finset V} (h : S ⊆ T) :
    dominatedSet G S ⊆ dominatedSet G T := by
  intro u hu
  rcases mem_dominatedSet.mp hu with ⟨v, hv, hvu⟩
  exact mem_dominatedSet.mpr ⟨v, h hv, hvu⟩

/-- For every agent, satisfaction and dissatisfaction sum to `|V|`. -/
theorem satisfaction_add_dissatisfaction (G : Digraph V) {k : ℕ} (π : Allocation V k)
    (i : Fin k) :
    satisfaction G π i + dissatisfaction G π i = Fintype.card V := by
  classical
  simp only [satisfaction, dissatisfaction]
  have hsub : dominatedSet G (π.items i) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_univ] at hcard
  omega

theorem dissatisfaction_eq_card_sub_satisfaction (G : Digraph V) {k : ℕ} (π : Allocation V k)
    (i : Fin k) :
    dissatisfaction G π i = Fintype.card V - satisfaction G π i := by
  have := satisfaction_add_dissatisfaction G π i
  omega

theorem satisfaction_le_card (G : Digraph V) {k : ℕ} (π : Allocation V k) (i : Fin k) :
    satisfaction G π i ≤ Fintype.card V := by
  have := satisfaction_add_dissatisfaction G π i
  omega

theorem dissatisfaction_le_card (G : Digraph V) {k : ℕ} (π : Allocation V k) (i : Fin k) :
    dissatisfaction G π i ≤ Fintype.card V := by
  have := satisfaction_add_dissatisfaction G π i
  omega

theorem dissatisfaction_eq_card_of_items_empty (G : Digraph V) {k : ℕ} (π : Allocation V k)
    {i : Fin k} (h : π.items i = ∅) :
    dissatisfaction G π i = Fintype.card V := by
  have hs : satisfaction G π i = 0 := by simp [satisfaction, h]
  have := satisfaction_add_dissatisfaction G π i
  omega

theorem dissatisfaction_lt_card_of_items_nonempty (G : Digraph V) {k : ℕ} (π : Allocation V k)
    {i : Fin k} (h : (π.items i).Nonempty) :
    dissatisfaction G π i ≤ Fintype.card V - 1 := by
  obtain ⟨v, hv⟩ := h
  have hvdom : v ∈ dominatedSet G (π.items i) := subset_dominatedSet G _ hv
  have hs : 1 ≤ satisfaction G π i := Finset.card_pos.mpr ⟨v, hvdom⟩
  have := satisfaction_add_dissatisfaction G π i
  omega

theorem dissatisfaction_le_iff_card_sub_le_satisfaction (G : Digraph V) {k : ℕ}
    (π : Allocation V k) (i : Fin k) (d : ℕ) :
    dissatisfaction G π i ≤ d ↔ Fintype.card V - d ≤ satisfaction G π i := by
  have := satisfaction_add_dissatisfaction G π i
  omega

theorem minMaxFeasible_of_card_le (G : Digraph V) (k : ℕ) {d : ℕ} (hd : Fintype.card V ≤ d) :
    MinMaxFeasible G k d :=
  ⟨Allocation.empty V k, fun i => (dissatisfaction_le_card G _ i).trans hd⟩

/-- **Observation 1 (`th:kgreatern`, `main.tex:479`)**: If `k > |V|`, then in every allocation at
least one agent receives no items and therefore has dissatisfaction `|V|`. -/
theorem exists_agent_dissatisfaction_eq_card_of_gt_card (G : Digraph V) {k : ℕ}
    (hk : Fintype.card V < k) (π : Allocation V k) :
    ∃ i : Fin k, dissatisfaction G π i = Fintype.card V := by
  classical
  by_contra hall
  push Not at hall
  have hne : ∀ i : Fin k, (π.items i).Nonempty := by
    intro i
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hall i (dissatisfaction_eq_card_of_items_empty G π hemp)
  have hsum_ge : k ≤ ∑ i : Fin k, (π.items i).card := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, (π.items i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hne i)
  have hsum_le : ∑ i : Fin k, (π.items i).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => π.pairwiseDisjoint i j hij)]
    exact Finset.card_le_univ _
  omega

/-- **Observation 1 (`th:kgreatern`, `main.tex:479`)**: If `k > |V|`, then `CG Min-Max
Dissatisfaction` has a canonical solution independent of `G`: feasibility holds iff `|V| ≤ d`, and
the empty allocation is optimal. -/
theorem minMaxFeasible_iff_of_gt_card (G : Digraph V) {k d : ℕ} (hk : Fintype.card V < k) :
    MinMaxFeasible G k d ↔ Fintype.card V ≤ d := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨i, hi⟩ := exists_agent_dissatisfaction_eq_card_of_gt_card G hk π
    exact hi ▸ hπ i
  · exact minMaxFeasible_of_card_le G k

/-- **Observation 1 (`th:kgreatern`, optimality form)**: When `k > |V|`, the empty allocation is
optimal for `CG Min-Max Dissatisfaction`, independently of `G`. -/
theorem isOptimalAllocation_empty_of_gt_card (G : Digraph V) {k : ℕ} (hk : Fintype.card V < k) :
    IsOptimalAllocation G (Allocation.empty V k) := by
  intro π' d hπ' i
  obtain ⟨j, hj⟩ := exists_agent_dissatisfaction_eq_card_of_gt_card G hk π'
  have hd : Fintype.card V ≤ d := hj ▸ hπ' j
  exact (dissatisfaction_le_card G _ i).trans hd

/-- The set of maximal (undominated) elements of a finite set `S` in a DAG `G`. -/
noncomputable def antichainReduce (G : Digraph V) (S : Finset V) : Finset V := by
  classical exact S.filter fun v => ∀ u ∈ S, ¬ StrictReaches G u v

theorem antichainReduce_subset (G : Digraph V) (S : Finset V) : antichainReduce G S ⊆ S := by
  classical exact Finset.filter_subset _ S

theorem isAntichain_antichainReduce {G : Digraph V} (hG : IsDAG G) (S : Finset V) :
    IsAntichain G (antichainReduce G S) := by
  classical
  intro u hu v hv hne huv
  simp only [antichainReduce, Finset.mem_filter] at hu hv
  exact hv.2 u hu.1 ((strictReaches_iff_ne_and_reaches hG).mpr ⟨hne, huv⟩)

theorem dominatedSet_antichainReduce {G : Digraph V} (hG : IsDAG G) (S : Finset V) :
    dominatedSet G (antichainReduce G S) = dominatedSet G S := by
  classical
  apply Finset.Subset.antisymm (dominatedSet_mono (antichainReduce_subset G S))
  -- Every `w ∈ S` is reachable from some maximal element of `S`.
  have hmax : ∀ (n : ℕ) (w : V), w ∈ S → (pred G w ∩ S).card ≤ n →
      ∃ v ∈ antichainReduce G S, Reaches G v w := by
    intro n
    induction n with
    | zero =>
      intro w hw hcard
      refine ⟨w, ?_, reaches_refl G w⟩
      simp only [antichainReduce, Finset.mem_filter]
      refine ⟨hw, fun u hu huw => ?_⟩
      have hpos : 0 < (pred G w ∩ S).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨mem_pred.mpr huw, hu⟩⟩
      omega
    | succ m ih =>
      intro w hw hcard
      by_cases htop : ∀ u ∈ S, ¬ StrictReaches G u w
      · exact ⟨w, by simp only [antichainReduce, Finset.mem_filter]; exact ⟨hw, htop⟩,
          reaches_refl G w⟩
      · push Not at htop
        obtain ⟨u, hu, huw⟩ := htop
        have hsub : pred G u ∩ S ⊂ pred G w ∩ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => ?_⟩
          · rw [Finset.mem_inter, mem_pred] at hx ⊢
            exact ⟨strictReaches_trans hx.1 huw, hx.2⟩
          · have huin : u ∈ pred G w ∩ S := Finset.mem_inter.mpr ⟨mem_pred.mpr huw, hu⟩
            rw [← heq, Finset.mem_inter, mem_pred] at huin
            exact hG u huin.1
        have hlt : (pred G u ∩ S).card < (pred G w ∩ S).card := Finset.card_lt_card hsub
        obtain ⟨v, hv, hvu⟩ := ih u hu (by omega)
        exact ⟨v, hv, reaches_trans hvu (reaches_of_strictReaches huw)⟩
  intro x hx
  rcases mem_dominatedSet.mp hx with ⟨w, hw, hwx⟩
  obtain ⟨v, hv, hvw⟩ := hmax (pred G w ∩ S).card w hw le_rfl
  exact mem_dominatedSet.mpr ⟨v, hv, reaches_trans hvw hwx⟩

/-- **Lemma 2 (`structure-of-optimal-solutions`, `main.tex:492`)**: When `k ≤ |V|`, `CG Min-Max
Dissatisfaction` has a solution of threshold `d` if and only if it has a solution in which every
agent receives a nonempty antichain in `G`. -/
theorem minMaxFeasible_iff_nonemptyAntichain {G : Digraph V} (hG : IsDAG G) {k d : ℕ}
    (hk : k ≤ Fintype.card V) :
    MinMaxFeasible G k d ↔
      ∃ π : Allocation V k, IsNonemptyAntichainAlloc G π ∧
        ∀ i : Fin k, dissatisfaction G π i ≤ d := by
  classical
  constructor
  · rintro ⟨π, hπ⟩
    by_cases hfull : ∀ i : Fin k, (π.items i).Nonempty
    · -- Replace each `π.items i` by `antichainReduce G (π.items i)`.
      let π' : Allocation V k :=
        { items := fun i => antichainReduce G (π.items i)
          pairwiseDisjoint := fun i j hij =>
            (π.pairwiseDisjoint i j hij).mono
              (antichainReduce_subset G _) (antichainReduce_subset G _) }
      refine ⟨π', fun i => ⟨?_, isAntichain_antichainReduce hG _⟩, fun i => ?_⟩
      · -- Nonempty because `dominatedSet G (antichainReduce G (π.items i))` is nonempty.
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        dsimp only [π'] at hemp
        have hdom := dominatedSet_antichainReduce hG (π.items i)
        rw [hemp, dominatedSet_empty] at hdom
        obtain ⟨v, hv⟩ := hfull i
        have := subset_dominatedSet G (π.items i) hv
        rw [← hdom] at this
        simp at this
      · have hdom : dominatedSet G (π'.items i) = dominatedSet G (π.items i) :=
          dominatedSet_antichainReduce hG (π.items i)
        simpa only [dissatisfaction, hdom] using hπ i
    · -- Some agent receives no items, so `Fintype.card V ≤ d`; assign distinct singletons.
      push Not at hfull
      obtain ⟨i₀, hi₀⟩ := hfull
      have hd : Fintype.card V ≤ d :=
        (dissatisfaction_eq_card_of_items_empty G π hi₀) ▸ hπ i₀
      let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      let π' : Allocation V k :=
        { items := fun i => {e (Fin.castLE hk i)}
          pairwiseDisjoint := fun i j hij => by
            simp only [Finset.disjoint_singleton]
            intro heq
            exact hij (Fin.castLE_injective hk (e.injective heq)) }
      refine ⟨π', fun i => ⟨Finset.singleton_nonempty _, isAntichain_singleton G _⟩, fun i => ?_⟩
      exact (dissatisfaction_le_card G π' i).trans hd
  · rintro ⟨π, _, hπ⟩
    exact ⟨π, hπ⟩

/-- **Lemma 2 (`structure-of-optimal-solutions`, optimality form)**: When `k ≤ |V|`, there exists
an optimal allocation in which every agent receives a nonempty antichain in `G`. -/
theorem exists_optimalAllocation_nonemptyAntichain {G : Digraph V} (hG : IsDAG G) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ π : Allocation V k, IsNonemptyAntichainAlloc G π ∧ IsOptimalAllocation G π := by
  classical
  have hex : ∃ d : ℕ, MinMaxFeasible G k d := ⟨Fintype.card V, minMaxFeasible_of_card_le G k le_rfl⟩
  let d₀ := Nat.find hex
  have hd₀ : MinMaxFeasible G k d₀ := Nat.find_spec hex
  obtain ⟨π, hna, hπ⟩ := (minMaxFeasible_iff_nonemptyAntichain hG hk).mp hd₀
  refine ⟨π, hna, fun π' d hπ' i => ?_⟩
  have hle : d₀ ≤ d := Nat.find_min' hex ⟨π', hπ'⟩
  exact (hπ i).trans hle

end Allocations

end Papers.arxiv_2312_01804
