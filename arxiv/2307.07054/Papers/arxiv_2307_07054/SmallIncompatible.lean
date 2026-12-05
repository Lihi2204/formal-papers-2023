module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2307_07054.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Small Incompatible Sets, Flood's 2-Opt, Universal 3-Opt, Fast Elimination, and Edge Fixing

This module formalizes the small incompatible edge-set criteria, tour reconnection moves,
Jonker-Volgenant fast 2-opt elimination rule, paired follow-up Tutte move conflicts, and
candidate-set edge fixing from Cook, Helsgaun, Hougardy, and Schroeder (`arXiv:2307.07054v1`),
under standard Lean axioms:

1. **Path splitting along an internal edge (`exists_eq_append_cons_of_isPath_of_mem_edges`)**:
   any simple path `p : G.Walk u v` containing an undirected edge `s(x, y) ∈ p.edges` decomposes
   into vertex-disjoint subpaths `p₁` and `p₂` connected either by `x → y` or by `y → x`.
2. **Flood's 2-opt incompatibility condition (Section 2.1.2, Equation (1))**:
   `FloodTwoOptCondition`, the 2-opt Hamiltonian cycle reconnection theorem
   (`Tour.exists_twoOpt_reconnection`), existence of a strictly shorter tour under Flood's 2-opt
   inequality (`exists_shorter_tour_of_floodTwoOptCondition`), incompatibility in `G`
   (`isIncompatible_of_floodTwoOptCondition`), and the sparse-subgraph-of-$K_n$ version
   (`isIncompatible_of_floodTwoOptCondition_top`) under `ContainsAllOptimalTours G d`.
3. **Universal 3-opt incompatibility condition (Section 2.1.2, Equation (2), Figure 6)**:
   `UniversalThreeOptCondition`, the universal 3-opt Hamiltonian cycle reconnection theorem
   (`Tour.exists_threeOpt_reconnection`) replacing `{s(a, b), s(x, y), s(y, z)}` with
   `{s(a, y), s(b, y), s(x, z)}`, existence of a strictly shorter tour
   (`exists_shorter_tour_of_universalThreeOptCondition`), incompatibility in `G`
   (`isIncompatible_of_universalThreeOptCondition`), and the sparse-subgraph-of-$K_n$ version
   (`isIncompatible_of_universalThreeOptCondition_top`) under `ContainsAllOptimalTours G d`.
4. **Jonker-Volgenant fast 2-opt elimination (Section 3.6)**:
   for `4 ≤ Fintype.card V`, any tour containing `s(a, b)` has an edge `s(x, y)` incident to `y`
   with `x ∉ {a, b}` (`Tour.exists_incident_ne_endpoints_of_mem_edgeSet`), yielding elimination
   of `s(a, b)` when every `x ∈ ((G.neighborFinset y).erase a).erase b` makes
   `{s(a, b), s(x, y)}` incompatible (`isEliminatedEdge_of_forall_incident_incompatible`), its
   Flood 2-opt specialization on `G` (`isEliminatedEdge_of_jonkerVolgenant`), and its
   sparse-subgraph-of-$K_n$ version (`isEliminatedEdge_of_jonkerVolgenant_top`).
5. **Paired $(c, d)$ Tutte-move conflict pruning and edge fixing (Sections 2.2 and 2.4, Figure 7)**:
   incompatibility of any edge set containing `{s(a, b), s(c, d)}` when `s(c, d)` is absent from
   `G` or incompatible with `s(a, b)` (`isIncompatible_of_pairedTutteConflict`), the 4-edge
   candidate family `edgeFixingCandidateSets G a b`, and the edge fixing theorem
   (`isFixedEdge_of_edgeFixingCandidates_incompatible`).

## Main declarations

* `Papers.arxiv_2307_07054.exists_eq_append_cons_of_isPath_of_mem_edges`: Structural
  decomposition of a path at a traversed edge `s(x, y)`.
* `Papers.arxiv_2307_07054.FloodTwoOptCondition`: Flood's 2-opt inequality
  $\max \{d_{ax} + d_{by}, d_{ay} + d_{bx}\} < d_{ab} + d_{xy}$ (Equation (1)).
* `Papers.arxiv_2307_07054.Tour.exists_twoOpt_reconnection`: Deleting $ab$ and $xy$ from any
  tour containing both edges yields two paths that can be reconnected into a tour by adding
  either $\{ax, by\}$ or $\{ay, bx\}$.
* `Papers.arxiv_2307_07054.exists_shorter_tour_of_floodTwoOptCondition`,
  `Papers.arxiv_2307_07054.isIncompatible_of_floodTwoOptCondition`,
  `Papers.arxiv_2307_07054.isIncompatible_of_floodTwoOptCondition_top`: Flood's 2-opt tour
  improvement and incompatibility theorems (both within `G` and within `⊤` for sparse `G`).
* `Papers.arxiv_2307_07054.UniversalThreeOptCondition`: The 3-opt inequality
  $d_{ay} + d_{by} + d_{xz} < d_{ab} + d_{xy} + d_{yz}$ (Equation (2)).
* `Papers.arxiv_2307_07054.Tour.exists_threeOpt_reconnection`: Universal 3-opt tour
  reconnection replacing $\{ab, xy, yz\}$ by $\{ay, by, xz\}$.
* `Papers.arxiv_2307_07054.exists_shorter_tour_of_universalThreeOptCondition`,
  `Papers.arxiv_2307_07054.isIncompatible_of_universalThreeOptCondition`,
  `Papers.arxiv_2307_07054.isIncompatible_of_universalThreeOptCondition_top`: Universal 3-opt
  tour improvement and incompatibility theorems.
* `Papers.arxiv_2307_07054.Tour.exists_incident_ne_endpoints_of_mem_edgeSet`,
  `Papers.arxiv_2307_07054.isEliminatedEdge_of_forall_incident_incompatible`,
  `Papers.arxiv_2307_07054.isEliminatedEdge_of_jonkerVolgenant`,
  `Papers.arxiv_2307_07054.isEliminatedEdge_of_jonkerVolgenant_top`: Jonker-Volgenant fast
  2-opt edge elimination (excluding `{a, b}` from neighbors of `y` via triangle-freeness).
* `Papers.arxiv_2307_07054.isIncompatible_of_pairedTutteConflict`: Paired $(c, d)$ Tutte-move
  conflict criterion.
* `Papers.arxiv_2307_07054.edgeFixingCandidateSets`,
  `Papers.arxiv_2307_07054.exists_edgeFixingCandidate_subset_of_not_mem`,
  `Papers.arxiv_2307_07054.isFixedEdge_of_edgeFixingCandidates_incompatible`: Edge fixing via
  pairs of two-edge paths through $a$ and $b$.

## Source correspondence

* Section 1 (lines 148–150): sparse working subgraph $G$ containing all optimal tours of $K_n$,
  allowing 2-opt and 3-opt replacement edges to live in $K_n$.
* Section 2.1.2 (`\label{small_incompatible}`, lines 418–450, Equations (1)–(2), Figure 6):
  Flood's 2-opt incompatibility condition and the universal 3-opt incompatibility condition.
* Section 2.2 (lines 489–492): paired $(c, d)$ follow-up Tutte moves where $cd \notin E(G)$ or
  $\{ab, cd\}$ is incompatible.
* Section 2.4 (lines 504–515, Figure 7): fixing an edge $ab$ by ruling out all 4-edge sets
  $\{au, av, bx, by\}$ with $u, v \neq b$ and $x, y \neq a$.
* Section 3.6 (lines 814–817): Jonker-Volgenant fast 2-opt edge elimination.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Path splitting and Hamiltonian cycle reconnection helpers -/

section PathSplitting

/-- Any walk `p : G.Walk u v` traversing the undirected edge `s(x, y) ∈ p.edges` decomposes as
`p = p₁.append (Walk.cons hxy p₂)` (`x → y`) or `p = p₁.append (Walk.cons hyx p₂)` (`y → x`). -/
lemma exists_walk_eq_append_cons_of_mem_edges {u v x y : V} {p : G.Walk u v}
    (he : s(x, y) ∈ p.edges) :
    (∃ (hxy : G.Adj x y) (p₁ : G.Walk u x) (p₂ : G.Walk y v),
      p = p₁.append (Walk.cons hxy p₂)) ∨
    (∃ (hyx : G.Adj y x) (p₁ : G.Walk u y) (p₂ : G.Walk x v),
      p = p₁.append (Walk.cons hyx p₂)) := by
  induction p with
  | nil => simp at he
  | @cons u w v h q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with hEq | hmem
    · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨h, Walk.nil, q, rfl⟩
      · exact Or.inr ⟨h, Walk.nil, q, rfl⟩
    · rcases ih hmem with ⟨hxy, p₁, p₂, rfl⟩ | ⟨hyx, p₁, p₂, rfl⟩
      · exact Or.inl ⟨hxy, Walk.cons h p₁, p₂, rfl⟩
      · exact Or.inr ⟨hyx, Walk.cons h p₁, p₂, rfl⟩

/-- If an edge `s(u, w)` incident to the start vertex `u` of a simple path `p : G.Walk u v` belongs
to `p.edges`, then `p` begins with the step `u → w`. -/
lemma eq_cons_of_isPath_of_start_mem_edges {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (he : s(u, w) ∈ p.edges) :
    ∃ (h : G.Adj u w) (q : G.Walk w v), p = Walk.cons h q := by
  rcases p with _ | @⟨_, x, _, h, q⟩
  · simp at he
  · rw [Walk.cons_isPath_iff] at hp
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with hEq | hmem
    · rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact ⟨h, q, rfl⟩
      · exact (h.ne rfl).elim
    · exact (hp.2 (q.fst_mem_support_of_mem_edges hmem)).elim

/-- If an edge `s(v, w)` incident to the end vertex `v` of a simple path `p : G.Walk u v` belongs
to `p.edges`, then `p` ends with the step `w → v`. -/
lemma eq_append_cons_nil_of_isPath_of_end_mem_edges {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (he : s(v, w) ∈ p.edges) :
    ∃ (h : G.Adj w v) (q : G.Walk u w), p = q.append (Walk.cons h Walk.nil) := by
  induction p with
  | nil => simp at he
  | @cons u x v h r ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with hEq | hmem
    · rcases Sym2.eq_iff.mp hEq with ⟨hvu, _⟩ | ⟨rfl, rfl⟩
      · subst hvu
        exact (hp.2 r.end_mem_support).elim
      · have hr_nil : r.Nil := Walk.isPath_iff_nil.mp hp.1
        cases hr_nil
        exact ⟨h, Walk.nil, rfl⟩
    · obtain ⟨hwv, q, rfl⟩ := ih hp.1 hmem
      exact ⟨hwv, Walk.cons h q, rfl⟩

variable [DecidableEq V]

/-- If `p = p₁.append (Walk.cons hxy p₂)` is a simple path, then `p₁` and `p₂` are simple paths
with disjoint supports and `p.edges` is a permutation of `p₁.edges ++ s(x, y) :: p₂.edges`. -/
lemma isPath_and_disjoint_of_eq_append_cons {u v x y : V} {p : G.Walk u v}
    {hxy : G.Adj x y} {p₁ : G.Walk u x} {p₂ : G.Walk y v}
    (hp : p.IsPath) (hEq : p = p₁.append (Walk.cons hxy p₂)) :
    p₁.IsPath ∧ p₂.IsPath ∧ Disjoint p₁.support.toFinset p₂.support.toFinset ∧
      p.edges.Perm (p₁.edges ++ s(x, y) :: p₂.edges) := by
  have hsupp : p.support = p₁.support ++ p₂.support := by
    rw [hEq, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hnodup : (p₁.support ++ p₂.support).Nodup := hsupp ▸ hp.support_nodup
  obtain ⟨hn₁, hn₂, hdisj⟩ := List.nodup_append'.mp hnodup
  refine ⟨Walk.IsPath.mk' hn₁, Walk.IsPath.mk' hn₂, List.disjoint_toFinset_iff_disjoint.mpr hdisj,
    ?_⟩
  rw [hEq, Walk.edges_append, Walk.edges_cons]

/-- **Path splitting helper**: if a simple path `p : G.Walk u v` contains the edge
`s(x, y) ∈ p.edges`, then either `p` traverses `x → y` or `p` traverses `y → x`, splitting `p`
into two vertex-disjoint simple paths `p₁` and `p₂`. -/
theorem exists_eq_append_cons_of_isPath_of_mem_edges {u v x y : V} {p : G.Walk u v}
    (hp : p.IsPath) (he : s(x, y) ∈ p.edges) :
    (∃ (hxy : G.Adj x y) (p₁ : G.Walk u x) (p₂ : G.Walk y v),
      p = p₁.append (Walk.cons hxy p₂) ∧ p₁.IsPath ∧ p₂.IsPath ∧
      Disjoint p₁.support.toFinset p₂.support.toFinset ∧
      p.edges.Perm (p₁.edges ++ s(x, y) :: p₂.edges)) ∨
    (∃ (hyx : G.Adj y x) (p₁ : G.Walk u y) (p₂ : G.Walk x v),
      p = p₁.append (Walk.cons hyx p₂) ∧ p₁.IsPath ∧ p₂.IsPath ∧
      Disjoint p₁.support.toFinset p₂.support.toFinset ∧
      p.edges.Perm (p₁.edges ++ s(x, y) :: p₂.edges)) := by
  rcases exists_walk_eq_append_cons_of_mem_edges he with
      ⟨hxy, p₁, p₂, hEq⟩ | ⟨hyx, p₁, p₂, hEq⟩
  · obtain ⟨hp₁, hp₂, hdisj, hperm⟩ := isPath_and_disjoint_of_eq_append_cons hp hEq
    exact Or.inl ⟨hxy, p₁, p₂, hEq, hp₁, hp₂, hdisj, hperm⟩
  · obtain ⟨hp₁, hp₂, hdisj, hperm⟩ := isPath_and_disjoint_of_eq_append_cons hp hEq
    refine Or.inr ⟨hyx, p₁, p₂, hEq, hp₁, hp₂, hdisj, ?_⟩
    simpa [Sym2.eq_swap] using hperm

/-- Any closed walk `Walk.cons h p : G.Walk u u` whose tail `p : G.Walk v u` has support a
permutation of the tail `q : G.Walk b a` of a Hamiltonian cycle `Walk.cons hab q` is itself a
Hamiltonian cycle. -/
lemma isHamiltonianCycle_cons_of_support_perm
    {a b u v : V} {hab : G.Adj a b} {q : G.Walk b a}
    (hcyc : (Walk.cons hab q).IsHamiltonianCycle)
    (h : G.Adj u v) (p : G.Walk v u)
    (hperm : p.support.Perm q.support) :
    (Walk.cons h p).IsHamiltonianCycle := by
  have hq : q.IsHamiltonian := by
    simpa using hcyc.isHamiltonian_tail
  have hp : p.IsHamiltonian := fun w ↦ by
    rw [hperm.count_eq, hq w]
  have hlen : p.length = q.length := by
    have hslen := hperm.length_eq
    rw [Walk.length_support, Walk.length_support] at hslen
    lia
  have h3 : 3 ≤ (Walk.cons h p).length := by
    have h3' := hcyc.isCycle.three_le_length
    simp only [Walk.length_cons] at h3' ⊢
    lia
  have hcyc' : (Walk.cons h p).IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp.isPath, h3⟩
  exact ⟨hcyc', by simpa using hp⟩

/-- If two tours `T₀` (with `T₀.edgeSet = T.edgeSet`) and `T'` have edge lists that are
permutations of `removed ++ R` and `added ++ R` respectively, then
`T'.edgeSet = (T.edgeSet \ removed.toFinset) ∪ added.toFinset` and
`T'.length d = T.length d - (removed.map d).sum + (added.map d).sum`. -/
lemma tour_edgeSet_and_length_of_edges_perm
    {d : Sym2 V → ℝ} {T₀ T T' : Tour G} {removed added R : List (Sym2 V)}
    (hEdges : T₀.edgeSet = T.edgeSet)
    (hT₀ : T₀.walk.edges.Perm (removed ++ R))
    (hT' : T'.walk.edges.Perm (added ++ R)) :
    T'.edgeSet = (T.edgeSet \ removed.toFinset) ∪ added.toFinset ∧
      T'.length d = T.length d - (removed.map d).sum + (added.map d).sum := by
  have hnodup_rem : (removed ++ R).Nodup := hT₀.nodup_iff.mp T₀.edges_nodup
  have hdisj : removed.Disjoint R := (List.nodup_append'.mp hnodup_rem).2.2
  have hT₀_toFinset : T₀.walk.edges.toFinset = (removed ++ R).toFinset := by
    ext e
    simp [hT₀.mem_iff]
  have hT'_toFinset : T'.walk.edges.toFinset = (added ++ R).toFinset := by
    ext e
    simp [hT'.mem_iff]
  have hT_finset : T.edgeSet = removed.toFinset ∪ R.toFinset := by
    rw [← hEdges, Tour.edgeSet_def, hT₀_toFinset, List.toFinset_append]
  have hR_finset : T.edgeSet \ removed.toFinset = R.toFinset := by
    rw [hT_finset]
    ext e
    simp only [mem_sdiff, mem_union, List.mem_toFinset]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hR ↦ ⟨Or.inr hR, fun hrem ↦ hdisj hrem hR⟩⟩
  have hT'_finset : T'.edgeSet = (T.edgeSet \ removed.toFinset) ∪ added.toFinset := by
    rw [Tour.edgeSet_def, hT'_toFinset, List.toFinset_append, union_comm, hR_finset]
  have hT_len : T.length d = (removed.map d).sum + (R.map d).sum := by
    rw [← Tour.length_eq_of_edgeSet_eq hEdges, Tour.length_def, Tour.edgeSet_def,
      List.sum_toFinset _ T₀.edges_nodup, (hT₀.map d).sum_eq, List.map_append, List.sum_append]
  have hT'_len : T'.length d = (added.map d).sum + (R.map d).sum := by
    rw [Tour.length_def, Tour.edgeSet_def, List.sum_toFinset _ T'.edges_nodup,
      (hT'.map d).sum_eq, List.map_append, List.sum_append]
  exact ⟨hT'_finset, by linarith⟩

end PathSplitting

/-! ### Section 2.1.2: Flood's 2-opt incompatibility condition -/

section FloodTwoOpt

/-- **Flood's 2-opt incompatibility condition**:
$\max \{d_{ax} + d_{by}, d_{ay} + d_{bx}\} < d_{ab} + d_{xy}$. -/
def FloodTwoOptCondition (d : Sym2 V → ℝ) (a b x y : V) : Prop :=
  max (d s(a, x) + d s(b, y)) (d s(a, y) + d s(b, x)) < d s(a, b) + d s(x, y)

lemma floodTwoOptCondition_def (d : Sym2 V → ℝ) (a b x y : V) :
    FloodTwoOptCondition d a b x y ↔
      max (d s(a, x) + d s(b, y)) (d s(a, y) + d s(b, x)) < d s(a, b) + d s(x, y) := by
  rfl

@[simp, grind =]
lemma floodTwoOptCondition_iff {d : Sym2 V → ℝ} {a b x y : V} :
    FloodTwoOptCondition d a b x y ↔
      d s(a, x) + d s(b, y) < d s(a, b) + d s(x, y) ∧
        d s(a, y) + d s(b, x) < d s(a, b) + d s(x, y) := by
  rw [floodTwoOptCondition_def, max_lt_iff]

variable [DecidableEq V]

/-- Helper for 2-opt reconnection when the Hamiltonian path `p : G.Walk b a` after `a → b`
traverses `x → y`. -/
private lemma exists_twoOpt_reconnection_aux {d : Sym2 V → ℝ} {T : Tour G} {a b x y : V}
    {hab : G.Adj a b} {p : G.Walk b a}
    (hcyc : (Walk.cons hab p).IsHamiltonianCycle)
    (hT_edges : (⟨a, Walk.cons hab p, hcyc⟩ : Tour G).edgeSet = T.edgeSet)
    {hxy : G.Adj x y} {p₁ : G.Walk b x} {p₂ : G.Walk y a}
    (hp_eq : p = p₁.append (Walk.cons hxy p₂))
    (hax : G.Adj a x) (hby : G.Adj b y) :
    ∃ T' : Tour G,
      T'.edgeSet = (T.edgeSet \ {s(a, b), s(x, y)}) ∪ {s(a, x), s(b, y)} ∧
      T'.length d = T.length d - (d s(a, b) + d s(x, y)) + (d s(a, x) + d s(b, y)) := by
  let q' : G.Walk x a := p₁.reverse.append (Walk.cons hby p₂)
  have hsupp_p : p.support = p₁.support ++ p₂.support := by
    rw [hp_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hsupp_q' : q'.support = p₁.support.reverse ++ p₂.support := by
    simp [q', Walk.support_append]
  have hperm_supp : q'.support.Perm p.support := by
    rw [hsupp_q', hsupp_p]
    exact (List.reverse_perm p₁.support).append_right p₂.support
  have hcyc' : (Walk.cons hax q').IsHamiltonianCycle :=
    isHamiltonianCycle_cons_of_support_perm hcyc hax q' hperm_supp
  let T₀ : Tour G := ⟨a, Walk.cons hab p, hcyc⟩
  let T' : Tour G := ⟨a, Walk.cons hax q', hcyc'⟩
  have hperm_T₀ : T₀.walk.edges.Perm ([s(a, b), s(x, y)] ++ (p₁.edges ++ p₂.edges)) := by
    dsimp [T₀]
    rw [hp_eq, Walk.edges_append, Walk.edges_cons]
    exact List.Perm.cons s(a, b) List.perm_middle
  have hperm_T' : T'.walk.edges.Perm ([s(a, x), s(b, y)] ++ (p₁.edges ++ p₂.edges)) := by
    dsimp [T', q']
    rw [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse]
    refine List.Perm.cons s(a, x) (List.perm_middle.trans ?_)
    exact List.Perm.cons s(b, y) ((List.reverse_perm p₁.edges).append_right p₂.edges)
  obtain ⟨hE, hL⟩ :=
    tour_edgeSet_and_length_of_edges_perm (d := d) hT_edges hperm_T₀ hperm_T'
  refine ⟨T', ?_, ?_⟩
  · simpa using hE
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hL
    linarith

/-- **2-opt walk reconnection theorem**: deleting $ab$ and $xy$ from any tour `T` containing both
edges yields two paths that can be reconnected into a tour `T'` by adding either $\{ax, by\}$ or
$\{ay, bx\}$. -/
theorem Tour.exists_twoOpt_reconnection (d : Sym2 V → ℝ) (T : Tour G) {a b x y : V}
    (hab_mem : s(a, b) ∈ T.edgeSet) (hxy_mem : s(x, y) ∈ T.edgeSet)
    (hax : G.Adj a x) (hby : G.Adj b y) (hay : G.Adj a y) (hbx : G.Adj b x) :
    ∃ T' : Tour G,
      (T'.edgeSet = (T.edgeSet \ {s(a, b), s(x, y)}) ∪ {s(a, x), s(b, y)} ∧
        T'.length d = T.length d - (d s(a, b) + d s(x, y)) + (d s(a, x) + d s(b, y))) ∨
      (T'.edgeSet = (T.edgeSet \ {s(a, b), s(x, y)}) ∪ {s(a, y), s(b, x)} ∧
        T'.length d = T.length d - (d s(a, b) + d s(x, y)) + (d s(a, y) + d s(b, x))) := by
  obtain ⟨hab, p, hcyc, _, _, _, hp_edges, hT_edges⟩ :=
    T.exists_walk_cons_of_mem_edgeSet hab_mem
  have hxy_ne_ab : s(x, y) ≠ s(a, b) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hax.ne rfl
    · exact hay.ne rfl
  have hxy_p : s(x, y) ∈ p.edges := by
    rw [← List.mem_toFinset, hp_edges, mem_erase]
    exact ⟨hxy_ne_ab, hxy_mem⟩
  rcases exists_walk_eq_append_cons_of_mem_edges hxy_p with
      ⟨hxy, p₁, p₂, hp_eq⟩ | ⟨hyx, p₁, p₂, hp_eq⟩
  · obtain ⟨T', hE, hL⟩ := exists_twoOpt_reconnection_aux hcyc hT_edges hp_eq hax hby
    exact ⟨T', Or.inl ⟨hE, hL⟩⟩
  · obtain ⟨T', hE, hL⟩ := exists_twoOpt_reconnection_aux hcyc hT_edges hp_eq hay hbx
    refine ⟨T', Or.inr ⟨?_, ?_⟩⟩
    · simpa [Sym2.eq_swap] using hE
    · simpa [Sym2.eq_swap] using hL

/-- Under Flood's 2-opt condition, any tour `T` containing both `s(a, b)` and `s(x, y)` admits a
strictly shorter tour `T' : Tour G` obtained by a 2-opt move. -/
theorem exists_shorter_tour_of_floodTwoOptCondition {d : Sym2 V → ℝ} {T : Tour G} {a b x y : V}
    (hab_mem : s(a, b) ∈ T.edgeSet) (hxy_mem : s(x, y) ∈ T.edgeSet)
    (hax : G.Adj a x) (hby : G.Adj b y) (hay : G.Adj a y) (hbx : G.Adj b x)
    (hFlood : FloodTwoOptCondition d a b x y) :
    ∃ T' : Tour G, T'.length d < T.length d := by
  rw [floodTwoOptCondition_iff] at hFlood
  obtain ⟨T', ⟨_, hL₁⟩ | ⟨_, hL₂⟩⟩ :=
    T.exists_twoOpt_reconnection d hab_mem hxy_mem hax hby hay hbx
  · exact ⟨T', by linarith [hFlood.1]⟩
  · exact ⟨T', by linarith [hFlood.2]⟩

/-- **Flood's 2-opt incompatibility theorem**: if
$\max \{d_{ax} + d_{by}, d_{ay} + d_{bx}\} < d_{ab} + d_{xy}$ and the replacement edges belong to
`G`, then the two-edge set $\{ab, xy\}$ is incompatible with TSP optimality in `(G, d)`. -/
theorem isIncompatible_of_floodTwoOptCondition {d : Sym2 V → ℝ} {a b x y : V}
    (hax : G.Adj a x) (hby : G.Adj b y) (hay : G.Adj a y) (hbx : G.Adj b x)
    (hFlood : FloodTwoOptCondition d a b x y) :
    IsIncompatible G d {s(a, b), s(x, y)} := by
  apply isIncompatible_of_exists_shorter_tour
  intro T hsub
  have hab_mem : s(a, b) ∈ T.edgeSet := hsub (by simp)
  have hxy_mem : s(x, y) ∈ T.edgeSet := hsub (by simp)
  exact exists_shorter_tour_of_floodTwoOptCondition hab_mem hxy_mem hax hby hay hbx hFlood

/-- **Sparse-subgraph Flood's 2-opt incompatibility theorem**: if `G` contains all optimal tours
of the complete graph `⊤` and $\max \{d_{ax} + d_{by}, d_{ay} + d_{bx}\} < d_{ab} + d_{xy}$ for
distinct endpoints across the two replacement matchings (`a ≠ x`, `b ≠ y`, `a ≠ y`, `b ≠ x`), then
$\{ab, xy\}$ is incompatible with TSP optimality in `(G, d)` without requiring the replacement
edges to lie in `G`. -/
theorem isIncompatible_of_floodTwoOptCondition_top {d : Sym2 V → ℝ} {a b x y : V}
    (hAll : ContainsAllOptimalTours G d)
    (hax : a ≠ x) (hby : b ≠ y) (hay : a ≠ y) (hbx : b ≠ x)
    (hFlood : FloodTwoOptCondition d a b x y) :
    IsIncompatible G d {s(a, b), s(x, y)} := by
  apply isIncompatible_of_exists_shorter_top_tour hAll
  intro T hsub
  have hab_mem : s(a, b) ∈ (T.mapLe le_top).edgeSet := by
    rw [Tour.edgeSet_mapLe]
    exact hsub (by simp)
  have hxy_mem : s(x, y) ∈ (T.mapLe le_top).edgeSet := by
    rw [Tour.edgeSet_mapLe]
    exact hsub (by simp)
  obtain ⟨T', hlt⟩ := exists_shorter_tour_of_floodTwoOptCondition
    hab_mem hxy_mem (by simpa using hax) (by simpa using hby)
    (by simpa using hay) (by simpa using hbx) hFlood
  exact ⟨T', by simpa using hlt⟩

end FloodTwoOpt

/-! ### Section 2.1.2: Universal 3-opt incompatibility condition -/

section UniversalThreeOpt

/-- **Universal 3-opt incompatibility condition**:
$d_{ay} + d_{by} + d_{xz} < d_{ab} + d_{xy} + d_{yz}$. -/
def UniversalThreeOptCondition (d : Sym2 V → ℝ) (a b x y z : V) : Prop :=
  d s(a, y) + d s(b, y) + d s(x, z) < d s(a, b) + d s(x, y) + d s(y, z)

lemma universalThreeOptCondition_def (d : Sym2 V → ℝ) (a b x y z : V) :
    UniversalThreeOptCondition d a b x y z ↔
      d s(a, y) + d s(b, y) + d s(x, z) < d s(a, b) + d s(x, y) + d s(y, z) := by
  rfl

@[simp, grind =]
lemma universalThreeOptCondition_iff {d : Sym2 V → ℝ} {a b x y z : V} :
    UniversalThreeOptCondition d a b x y z ↔
      d s(a, y) + d s(b, y) + d s(x, z) < d s(a, b) + d s(x, y) + d s(y, z) := by
  rfl

variable [DecidableEq V]

/-- Helper for 3-opt reconnection when the Hamiltonian path `p : G.Walk b a` after `a → b`
traverses the two-edge path `x → y → z`. -/
private lemma exists_threeOpt_reconnection_aux {d : Sym2 V → ℝ} {T : Tour G} {a b x y z : V}
    {hab : G.Adj a b} {p : G.Walk b a}
    (hcyc : (Walk.cons hab p).IsHamiltonianCycle)
    (hT_edges : (⟨a, Walk.cons hab p, hcyc⟩ : Tour G).edgeSet = T.edgeSet)
    {hxy : G.Adj x y} {hyz : G.Adj y z} {p₁ : G.Walk b x} {p₃ : G.Walk z a}
    (hp_eq : p = p₁.append (Walk.cons hxy (Walk.cons hyz p₃)))
    (hay : G.Adj a y) (hby : G.Adj b y) (hxz : G.Adj x z) :
    ∃ T' : Tour G,
      T'.edgeSet = (T.edgeSet \ {s(a, b), s(x, y), s(y, z)}) ∪ {s(a, y), s(b, y), s(x, z)} ∧
      T'.length d =
        T.length d - (d s(a, b) + d s(x, y) + d s(y, z)) +
          (d s(a, y) + d s(b, y) + d s(x, z)) := by
  let q' : G.Walk y a := Walk.cons hby.symm (p₁.append (Walk.cons hxz p₃))
  have hsupp_p : p.support = p₁.support ++ y :: p₃.support := by
    rw [hp_eq, Walk.support_append, Walk.support_cons, Walk.support_cons, List.tail_cons]
  have hsupp_q' : q'.support = y :: (p₁.support ++ p₃.support) := by
    simp [q', Walk.support_append]
  have hperm_supp : q'.support.Perm p.support := by
    rw [hsupp_q', hsupp_p]
    exact List.perm_middle.symm
  have hcyc' : (Walk.cons hay q').IsHamiltonianCycle :=
    isHamiltonianCycle_cons_of_support_perm hcyc hay q' hperm_supp
  let T₀ : Tour G := ⟨a, Walk.cons hab p, hcyc⟩
  let T' : Tour G := ⟨a, Walk.cons hay q', hcyc'⟩
  have hperm_T₀ :
      T₀.walk.edges.Perm ([s(a, b), s(x, y), s(y, z)] ++ (p₁.edges ++ p₃.edges)) := by
    dsimp [T₀]
    rw [hp_eq, Walk.edges_append, Walk.edges_cons, Walk.edges_cons]
    refine List.Perm.cons s(a, b) (List.perm_middle.trans ?_)
    exact List.Perm.cons s(x, y) List.perm_middle
  have hperm_T' :
      T'.walk.edges.Perm ([s(a, y), s(b, y), s(x, z)] ++ (p₁.edges ++ p₃.edges)) := by
    dsimp [T', q']
    rw [Walk.edges_append, Walk.edges_cons]
    have hby_eq : s(y, b) = s(b, y) := Sym2.eq_swap
    rw [hby_eq]
    exact List.Perm.cons s(a, y) (List.Perm.cons s(b, y) List.perm_middle)
  obtain ⟨hE, hL⟩ :=
    tour_edgeSet_and_length_of_edges_perm (d := d) hT_edges hperm_T₀ hperm_T'
  refine ⟨T', ?_, ?_⟩
  · simpa using hE
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hL
    linarith

/-- **Universal 3-opt walk reconnection theorem**: for any tour `T` containing the edge $ab$ and
the two-edge path $x - y - z$ (with replacement edges $ay, by, xz$ in $G$), replacing
$\{ab, xy, yz\}$ by $\{ay, by, xz\}$ yields a valid tour `T'`. -/
theorem Tour.exists_threeOpt_reconnection (d : Sym2 V → ℝ) (T : Tour G) {a b x y z : V}
    (hab_mem : s(a, b) ∈ T.edgeSet)
    (hxy_mem : s(x, y) ∈ T.edgeSet) (hyz_mem : s(y, z) ∈ T.edgeSet)
    (hay : G.Adj a y) (hby : G.Adj b y) (hxz : G.Adj x z) :
    ∃ T' : Tour G,
      T'.edgeSet = (T.edgeSet \ {s(a, b), s(x, y), s(y, z)}) ∪ {s(a, y), s(b, y), s(x, z)} ∧
      T'.length d =
        T.length d - (d s(a, b) + d s(x, y) + d s(y, z)) +
          (d s(a, y) + d s(b, y) + d s(x, z)) := by
  obtain ⟨hab, p, hcyc, _, hp_path, _, hp_edges, hT_edges⟩ :=
    T.exists_walk_cons_of_mem_edgeSet hab_mem
  have hxy_ne_ab : s(x, y) ≠ s(a, b) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hby.ne rfl
    · exact hay.ne rfl
  have hyz_ne_ab : s(y, z) ≠ s(a, b) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hay.ne rfl
    · exact hby.ne rfl
  have hxy_p : s(x, y) ∈ p.edges := by
    rw [← List.mem_toFinset, hp_edges, mem_erase]
    exact ⟨hxy_ne_ab, hxy_mem⟩
  have hyz_p : s(y, z) ∈ p.edges := by
    rw [← List.mem_toFinset, hp_edges, mem_erase]
    exact ⟨hyz_ne_ab, hyz_mem⟩
  have hyz_ne_xy : s(y, z) ≠ s(x, y) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (T.ne_of_mem_edgeSet hxy_mem) h1.symm
    · exact hxz.ne h2.symm
  rcases exists_eq_append_cons_of_isPath_of_mem_edges hp_path hxy_p with
      ⟨hxy, p₁, p₂, hp_eq, hp₁, hp₂, hdisj, _⟩ |
      ⟨hyx, p₁, p₂, hp_eq, hp₁, hp₂, hdisj, _⟩
  · have hyz_p₂ : s(y, z) ∈ p₂.edges := by
      rw [hp_eq, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at hyz_p
      rcases hyz_p with hp₁_mem | hEq | hp₂_mem
      · exfalso
        have hy₁ : y ∈ p₁.support.toFinset :=
          List.mem_toFinset.mpr (p₁.fst_mem_support_of_mem_edges hp₁_mem)
        have hy₂ : y ∈ p₂.support.toFinset :=
          List.mem_toFinset.mpr p₂.start_mem_support
        exact Finset.disjoint_left.mp hdisj hy₁ hy₂
      · exact (hyz_ne_xy hEq).elim
      · exact hp₂_mem
    obtain ⟨hyz, p₃, rfl⟩ := eq_cons_of_isPath_of_start_mem_edges hp₂ hyz_p₂
    exact exists_threeOpt_reconnection_aux hcyc hT_edges hp_eq hay hby hxz
  · have hyz_p₁ : s(y, z) ∈ p₁.edges := by
      rw [hp_eq, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at hyz_p
      rcases hyz_p with hp₁_mem | hEq | hp₂_mem
      · exact hp₁_mem
      · exact (hyz_ne_xy (hEq.trans Sym2.eq_swap)).elim
      · exfalso
        have hy₁ : y ∈ p₁.support.toFinset :=
          List.mem_toFinset.mpr p₁.end_mem_support
        have hy₂ : y ∈ p₂.support.toFinset :=
          List.mem_toFinset.mpr (p₂.fst_mem_support_of_mem_edges hp₂_mem)
        exact Finset.disjoint_left.mp hdisj hy₁ hy₂
    obtain ⟨hzy, p₀, rfl⟩ := eq_append_cons_nil_of_isPath_of_end_mem_edges hp₁ hyz_p₁
    have hp_eq' : p = p₀.append (Walk.cons hzy (Walk.cons hyx p₂)) := by
      rw [hp_eq, ← Walk.append_assoc]
      rfl
    obtain ⟨T', hE, hL⟩ :=
      exists_threeOpt_reconnection_aux (d := d) hcyc hT_edges hp_eq' hay hby hxz.symm
    have hset : ({s(a, b), s(z, y), s(y, x)} : Finset (Sym2 V)) = {s(a, b), s(x, y), s(y, z)} := by
      ext e
      simp only [mem_insert, mem_singleton, Sym2.eq_swap]
      tauto
    refine ⟨T', ?_, ?_⟩
    · rw [hset, Sym2.eq_swap (a := z) (b := x)] at hE
      exact hE
    · rw [Sym2.eq_swap (a := z) (b := y), Sym2.eq_swap (a := y) (b := x),
        Sym2.eq_swap (a := z) (b := x)] at hL
      linarith

/-- Under the universal 3-opt inequality, any tour `T` containing `{s(a, b), s(x, y), s(y, z)}`
admits a strictly shorter tour `T' : Tour G`. -/
theorem exists_shorter_tour_of_universalThreeOptCondition {d : Sym2 V → ℝ} {T : Tour G}
    {a b x y z : V}
    (hab_mem : s(a, b) ∈ T.edgeSet)
    (hxy_mem : s(x, y) ∈ T.edgeSet) (hyz_mem : s(y, z) ∈ T.edgeSet)
    (hay : G.Adj a y) (hby : G.Adj b y) (hxz : G.Adj x z)
    (h3opt : UniversalThreeOptCondition d a b x y z) :
    ∃ T' : Tour G, T'.length d < T.length d := by
  rw [universalThreeOptCondition_iff] at h3opt
  obtain ⟨T', _, hL⟩ :=
    T.exists_threeOpt_reconnection d hab_mem hxy_mem hyz_mem hay hby hxz
  exact ⟨T', by linarith⟩

/-- **Universal 3-opt incompatibility theorem**: if
$d_{ay} + d_{by} + d_{xz} < d_{ab} + d_{xy} + d_{yz}$ and the replacement edges $ay, by, xz$ belong
to $G$, then $\{ab, xy, yz\}$ is incompatible with TSP optimality in `(G, d)`. -/
theorem isIncompatible_of_universalThreeOptCondition {d : Sym2 V → ℝ} {a b x y z : V}
    (hay : G.Adj a y) (hby : G.Adj b y) (hxz : G.Adj x z)
    (h3opt : UniversalThreeOptCondition d a b x y z) :
    IsIncompatible G d {s(a, b), s(x, y), s(y, z)} := by
  apply isIncompatible_of_exists_shorter_tour
  intro T hsub
  have hab_mem : s(a, b) ∈ T.edgeSet := hsub (by simp)
  have hxy_mem : s(x, y) ∈ T.edgeSet := hsub (by simp)
  have hyz_mem : s(y, z) ∈ T.edgeSet := hsub (by simp)
  exact exists_shorter_tour_of_universalThreeOptCondition
    hab_mem hxy_mem hyz_mem hay hby hxz h3opt

/-- **Sparse-subgraph universal 3-opt incompatibility theorem**: if `G` contains all optimal tours
of the complete graph `⊤` and $d_{ay} + d_{by} + d_{xz} < d_{ab} + d_{xy} + d_{yz}$ with `a ≠ y`,
`b ≠ y`, and `x ≠ z`, then $\{ab, xy, yz\}$ is incompatible with TSP optimality in `(G, d)`
without requiring the replacement edges $ay, by, xz$ to lie in `G`. -/
theorem isIncompatible_of_universalThreeOptCondition_top {d : Sym2 V → ℝ} {a b x y z : V}
    (hAll : ContainsAllOptimalTours G d)
    (hay : a ≠ y) (hby : b ≠ y) (hxz : x ≠ z)
    (h3opt : UniversalThreeOptCondition d a b x y z) :
    IsIncompatible G d {s(a, b), s(x, y), s(y, z)} := by
  apply isIncompatible_of_exists_shorter_top_tour hAll
  intro T hsub
  have hab_mem : s(a, b) ∈ (T.mapLe le_top).edgeSet := by
    rw [Tour.edgeSet_mapLe]
    exact hsub (by simp)
  have hxy_mem : s(x, y) ∈ (T.mapLe le_top).edgeSet := by
    rw [Tour.edgeSet_mapLe]
    exact hsub (by simp)
  have hyz_mem : s(y, z) ∈ (T.mapLe le_top).edgeSet := by
    rw [Tour.edgeSet_mapLe]
    exact hsub (by simp)
  obtain ⟨T', hlt⟩ := exists_shorter_tour_of_universalThreeOptCondition
    hab_mem hxy_mem hyz_mem (by simpa using hay) (by simpa using hby)
    (by simpa using hxz) h3opt
  exact ⟨T', by simpa using hlt⟩

end UniversalThreeOpt

/-! ### Section 3.6: Jonker-Volgenant fast 2-opt elimination rule -/

section JonkerVolgenant

variable [DecidableEq V] [Fintype V] [DecidableRel G.Adj]

/-- On a graph with at least `4` vertices, any tour `T : Tour G` containing `s(a, b)` has an
incident edge `s(x, y) ∈ T.edgeSet` at any vertex `y` with
`x ∈ ((G.neighborFinset y).erase a).erase b` (since a tour on at least `4` vertices cannot contain
the triangle `{s(a, b), s(b, y), s(y, a)}`). -/
lemma Tour.exists_incident_ne_endpoints_of_mem_edgeSet
    (T : Tour G) (h4 : 4 ≤ Fintype.card V) {a b : V}
    (hab_mem : s(a, b) ∈ T.edgeSet) (y : V) :
    ∃ x ∈ ((G.neighborFinset y).erase a).erase b, s(x, y) ∈ T.edgeSet := by
  obtain ⟨x₁, x₂, hx₁₂, hadj₁, hadj₂, hinc⟩ := T.exists_incidentEdges_eq_pair y
  have h₁_mem : s(y, x₁) ∈ T.edgeSet := by
    have : s(y, x₁) ∈ incidentEdges T.edgeSet y := by rw [hinc]; simp
    exact (mem_incidentEdges_iff.mp this).1
  have h₂_mem : s(y, x₂) ∈ T.edgeSet := by
    have : s(y, x₂) ∈ incidentEdges T.edgeSet y := by rw [hinc]; simp
    exact (mem_incidentEdges_iff.mp this).1
  by_cases h₁ : x₁ ≠ a ∧ x₁ ≠ b
  · refine ⟨x₁, ?_, Sym2.eq_swap ▸ h₁_mem⟩
    simp only [mem_erase, mem_neighborFinset]
    exact ⟨h₁.2, h₁.1, hadj₁⟩
  · by_cases h₂ : x₂ ≠ a ∧ x₂ ≠ b
    · refine ⟨x₂, ?_, Sym2.eq_swap ▸ h₂_mem⟩
      simp only [mem_erase, mem_neighborFinset]
      exact ⟨h₂.2, h₂.1, hadj₂⟩
    · exfalso
      have h₁' : x₁ = a ∨ x₁ = b := by tauto
      have h₂' : x₂ = a ∨ x₂ = b := by tauto
      rcases h₁' with rfl | rfl <;> rcases h₂' with rfl | rfl
      · exact hx₁₂ rfl
      · exact T.not_triangle_subset_edgeSet h4 hab_mem (Sym2.eq_swap ▸ h₂_mem) h₁_mem
      · exact T.not_triangle_subset_edgeSet h4 hab_mem (Sym2.eq_swap ▸ h₁_mem) h₂_mem
      · exact hx₁₂ rfl

/-- **Single-vertex incident-edge elimination rule**: on a graph with at least `4` vertices, if
there is a vertex `y` such that for every neighbor `x ∈ ((G.neighborFinset y).erase a).erase b`
of `y` outside `{a, b}`, the pair `{s(a, b), s(x, y)}` is incompatible with TSP optimality, then
`s(a, b)` can be eliminated. -/
theorem isEliminatedEdge_of_forall_incident_incompatible
    {d : Sym2 V → ℝ} {a b : V} (h4 : 4 ≤ Fintype.card V) (y : V)
    (hInc : ∀ x ∈ ((G.neighborFinset y).erase a).erase b,
      IsIncompatible G d {s(a, b), s(x, y)}) :
    IsEliminatedEdge G d s(a, b) := by
  rw [isEliminatedEdge_iff]
  intro T hT hab_mem
  obtain ⟨x, hx_mem, hxy_mem⟩ := T.exists_incident_ne_endpoints_of_mem_edgeSet h4 hab_mem y
  have hsub : ({s(a, b), s(x, y)} : Finset (Sym2 V)) ⊆ T.edgeSet := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact hab_mem
    · exact hxy_mem
  exact isIncompatible_iff.mp (hInc x hx_mem) T hT hsub

/-- **Jonker-Volgenant fast 2-opt elimination theorem**: on a graph `G` with at least `4`
vertices, if `y` is adjacent to `a` and `b` in `G` and every neighbor
`x ∈ ((G.neighborFinset y).erase a).erase b` of `y` outside `{a, b}` is adjacent to `a` and `b`
in `G` and satisfies Flood's 2-opt condition with `(a, b)`, then `s(a, b)` is eliminated. -/
theorem isEliminatedEdge_of_jonkerVolgenant
    {d : Sym2 V → ℝ} {a b y : V} (h4 : 4 ≤ Fintype.card V)
    (hay : G.Adj a y) (hby : G.Adj b y)
    (hJV : ∀ x ∈ ((G.neighborFinset y).erase a).erase b,
      G.Adj a x ∧ G.Adj b x ∧ FloodTwoOptCondition d a b x y) :
    IsEliminatedEdge G d s(a, b) := by
  refine isEliminatedEdge_of_forall_incident_incompatible h4 y fun x hx ↦ ?_
  obtain ⟨hax, hbx, hFlood⟩ := hJV x hx
  exact isIncompatible_of_floodTwoOptCondition hax hby hay hbx hFlood

/-- **Sparse-subgraph Jonker-Volgenant fast 2-opt elimination theorem**: if `G` contains all
optimal tours of the complete graph `⊤`, `4 ≤ Fintype.card V`, `y ≠ a`, `y ≠ b`, and every
neighbor `x ∈ ((G.neighborFinset y).erase a).erase b` of `y` in `G` outside `{a, b}` satisfies
Flood's 2-opt condition with `(a, b)`, then `s(a, b)` is eliminated from `(G, d)` without requiring
the replacement edges to belong to `G`. -/
theorem isEliminatedEdge_of_jonkerVolgenant_top
    {d : Sym2 V → ℝ} {a b y : V}
    (hAll : ContainsAllOptimalTours G d) (h4 : 4 ≤ Fintype.card V)
    (hya : y ≠ a) (hyb : y ≠ b)
    (hJV : ∀ x ∈ ((G.neighborFinset y).erase a).erase b,
      FloodTwoOptCondition d a b x y) :
    IsEliminatedEdge G d s(a, b) := by
  refine isEliminatedEdge_of_forall_incident_incompatible h4 y fun x hx ↦ ?_
  have hxb : x ≠ b := (mem_erase.mp hx).1
  have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx).2).1
  exact isIncompatible_of_floodTwoOptCondition_top hAll
    hxa.symm hyb.symm hya.symm hxb.symm (hJV x hx)

end JonkerVolgenant

/-! ### Section 2.2: Paired $(c, d)$ follow-up Tutte move conflicts -/

section PairedTutteConflict

variable [DecidableEq V] [Fintype V] [DecidableRel G.Adj]

/-- **Paired $(c, d)$ Tutte-move conflict pruning**: if an edge `s(c, d)` is either not present
in `G` or incompatible with `s(a, b)`, then any edge set `F` containing `{s(a, b), s(c, d)}` is
incompatible with TSP optimality. -/
theorem isIncompatible_of_pairedTutteConflict
    {d : Sym2 V → ℝ} {a b c d_vert : V} {F : Finset (Sym2 V)}
    (hcd : s(c, d_vert) ∉ G.edgeFinset ∨ IsIncompatible G d {s(a, b), s(c, d_vert)})
    (hsub : {s(a, b), s(c, d_vert)} ⊆ F) :
    IsIncompatible G d F := by
  rcases hcd with hnot_edge | hInc
  · refine isIncompatible_of_not_subset_any_tour fun T hFT ↦ hnot_edge ?_
    apply T.edgeSet_subset_edgeFinset
    exact hFT (hsub (by simp))
  · exact hInc.mono hsub

end PairedTutteConflict

/-! ### Section 2.4: Edge fixing via pairs of two-edge paths through $a$ and $b$ -/

section EdgeFixing

variable [DecidableEq V] [Fintype V]

/-- The family of 4-edge candidate sets $\{au, av, bx, by\}$ for fixing edge $ab$, ranging over
all pairs of distinct neighbors $u, v \neq b$ of $a$ and all pairs of distinct neighbors
$x, y \neq a$ of $b$ in $G$. -/
def edgeFixingCandidateSets (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) : Finset (Finset (Sym2 V)) :=
  (((G.neighborFinset a).erase b).offDiag ×ˢ ((G.neighborFinset b).erase a).offDiag).image
    fun p ↦ ({s(a, p.1.1), s(a, p.1.2), s(b, p.2.1), s(b, p.2.2)} : Finset (Sym2 V))

lemma edgeFixingCandidateSets_def (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    edgeFixingCandidateSets G a b =
      (((G.neighborFinset a).erase b).offDiag ×ˢ ((G.neighborFinset b).erase a).offDiag).image
        fun p ↦ ({s(a, p.1.1), s(a, p.1.2), s(b, p.2.1), s(b, p.2.2)} : Finset (Sym2 V)) := by
  rfl

variable [DecidableRel G.Adj]

@[simp, grind =]
lemma mem_edgeFixingCandidateSets_iff {a b : V} {F : Finset (Sym2 V)} :
    F ∈ edgeFixingCandidateSets G a b ↔
      ∃ u v x y : V,
        (u ≠ b ∧ G.Adj a u) ∧ (v ≠ b ∧ G.Adj a v) ∧ u ≠ v ∧
        (x ≠ a ∧ G.Adj b x) ∧ (y ≠ a ∧ G.Adj b y) ∧ x ≠ y ∧
        F = {s(a, u), s(a, v), s(b, x), s(b, y)} := by
  rw [edgeFixingCandidateSets_def, mem_image]
  constructor
  · rintro ⟨⟨⟨u, v⟩, ⟨x, y⟩⟩, hmem, rfl⟩
    simp only [mem_product, mem_offDiag, mem_erase, mem_neighborFinset] at hmem
    exact ⟨u, v, x, y, hmem.1.1, hmem.1.2.1, hmem.1.2.2, hmem.2.1, hmem.2.2.1, hmem.2.2.2, rfl⟩
  · rintro ⟨u, v, x, y, hu, hv, huv, hx, hy, hxy, rfl⟩
    refine ⟨⟨⟨u, v⟩, ⟨x, y⟩⟩, ?_, rfl⟩
    simp only [mem_product, mem_offDiag, mem_erase, mem_neighborFinset]
    exact ⟨⟨hu, hv, huv⟩, ⟨hx, hy, hxy⟩⟩

/-- Every tour `T : Tour G` that does not contain the edge `s(a, b)` contains at least one 4-edge
set `F ∈ edgeFixingCandidateSets G a b` formed by the two incident tour edges at `a` and the two
incident tour edges at `b`. -/
lemma exists_edgeFixingCandidate_subset_of_not_mem (T : Tour G) {a b : V}
    (hnot : s(a, b) ∉ T.edgeSet) :
    ∃ F ∈ edgeFixingCandidateSets G a b, F ⊆ T.edgeSet := by
  obtain ⟨u, v, huv, hau, hav, hinc_a⟩ := T.exists_incidentEdges_eq_pair a
  obtain ⟨x, y, hxy, hbx, hby, hinc_b⟩ := T.exists_incidentEdges_eq_pair b
  have hau_mem : s(a, u) ∈ T.edgeSet := by
    have : s(a, u) ∈ incidentEdges T.edgeSet a := by rw [hinc_a]; simp
    exact (mem_incidentEdges_iff.mp this).1
  have hav_mem : s(a, v) ∈ T.edgeSet := by
    have : s(a, v) ∈ incidentEdges T.edgeSet a := by rw [hinc_a]; simp
    exact (mem_incidentEdges_iff.mp this).1
  have hbx_mem : s(b, x) ∈ T.edgeSet := by
    have : s(b, x) ∈ incidentEdges T.edgeSet b := by rw [hinc_b]; simp
    exact (mem_incidentEdges_iff.mp this).1
  have hby_mem : s(b, y) ∈ T.edgeSet := by
    have : s(b, y) ∈ incidentEdges T.edgeSet b := by rw [hinc_b]; simp
    exact (mem_incidentEdges_iff.mp this).1
  have hub : u ≠ b := fun h ↦ hnot (h ▸ hau_mem)
  have hvb : v ≠ b := fun h ↦ hnot (h ▸ hav_mem)
  have hxa : x ≠ a := fun h ↦ hnot (Sym2.eq_swap ▸ h ▸ hbx_mem)
  have hya : y ≠ a := fun h ↦ hnot (Sym2.eq_swap ▸ h ▸ hby_mem)
  refine ⟨{s(a, u), s(a, v), s(b, x), s(b, y)}, ?_, ?_⟩
  · rw [mem_edgeFixingCandidateSets_iff]
    exact ⟨u, v, x, y, ⟨hub, hau⟩, ⟨hvb, hav⟩, huv, ⟨hxa, hbx⟩, ⟨hya, hby⟩, hxy, rfl⟩
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hau_mem
    · exact hav_mem
    · exact hbx_mem
    · exact hby_mem

/-- **Edge fixing theorem**: if for all pairs of edges $au, av$ meeting $a$ (with $u, v \neq b$)
and all pairs of edges $bx, by$ meeting $b$ (with $x, y \neq a$), the 4-edge set
$\{au, av, bx, by\}$ is incompatible with TSP optimality, then the edge $ab$ belongs to every
optimal tour (`IsFixedEdge G d s(a, b)`). -/
theorem isFixedEdge_of_edgeFixingCandidates_incompatible {d : Sym2 V → ℝ} {a b : V}
    (hInc : ∀ F ∈ edgeFixingCandidateSets G a b, IsIncompatible G d F) :
    IsFixedEdge G d s(a, b) := by
  rw [isFixedEdge_iff]
  intro T hT
  by_contra hnot
  obtain ⟨F, hF_mem, hF_sub⟩ := exists_edgeFixingCandidate_subset_of_not_mem T hnot
  exact isIncompatible_iff.mp (hInc F hF_mem) T hT hF_sub

end EdgeFixing

end Papers.arxiv_2307_07054
