module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik D. Demaine, Yael Kirkpatrick, Rebecca
   Lin, "Graph Threading", arXiv:2309.10122, https://arxiv.org/abs/2309.10122, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.38. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Threading: Core Definitions

Core definitions and basic double-counting identities for *Graph Threading*
(Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`, Sections 1--3 and 4.2):

- **Junction graphs and global graph threadings** (`junctionGraph`, `GraphThreading`),
  representing a closed walk on a finite simple graph `G` visiting every edge at least once,
  without U-turns (including the wrap-around transition at the start vertex), and inducing a
  connected loopless multigraph `J(v)` at every vertex `v`.
- **Local threadings** (`IsLocalThreading`, Definition 2.1, constraints `(C1)`--`(C4)`),
  their unweighted and weighted lengths (`localLength`, `weightedLocalLength`), and optimality
  predicates.
- **Perfect threadings** (Definition 3.2), **London vertices** (Section 3.1), and
  **double threadings** (Sections 3.1 and 5.2).
- The forward direction of the global-to-local equivalence (`GraphThreading.isLocalThreading`),
  showing every global threading induces a local threading with the same edge counts and length.
-/

public section

namespace Papers.arxiv_2309_10122

section WalkAndJunction

variable {V : Type*} {G : SimpleGraph V}

/-- Cyclic successor on `Fin n`, sending `i` to `(i + 1) % n`. -/
def nextIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.isLt; omega))⟩

theorem nextIdx_val {n : ℕ} (i : Fin n) : (nextIdx i).val = (i.val + 1) % n := by rfl

/-- Cyclic predecessor on `Fin n`, sending `i` to `(i + n - 1) % n`. -/
def prevIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.isLt; omega))⟩

theorem prevIdx_val {n : ℕ} (i : Fin n) : (prevIdx i).val = (i.val + n - 1) % n := by rfl

theorem nextIdx_prevIdx {n : ℕ} (i : Fin n) : nextIdx (prevIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi := i.isLt
  rcases eq_or_ne i.val 0 with h0 | h0
  · simp [h0, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt hi]

theorem prevIdx_nextIdx {n : ℕ} (i : Fin n) : prevIdx (nextIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    omega
  · have hlt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- `nextIdx` as a bijection on `Fin n`. -/
def nextIdxEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := nextIdx
  invFun := prevIdx
  left_inv := prevIdx_nextIdx
  right_inv := nextIdx_prevIdx

theorem getVert_nextIdx {v₀ : V} (w : G.Walk v₀ v₀) (i : Fin w.length) :
    w.getVert (nextIdx i).val = w.getVert (i.val + 1) := by
  simp only [nextIdx]
  by_cases hlast : i.val + 1 = w.length
  · rw [hlast, Nat.mod_self, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
  · have hlt : i.val + 1 < w.length := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]

theorem adj_getVert_nextIdx {v₀ : V} (w : G.Walk v₀ v₀) (i : Fin w.length) :
    G.Adj (w.getVert i.val) (w.getVert (nextIdx i).val) := by
  rw [getVert_nextIdx]
  exact w.adj_getVert_succ i.isLt

/-- Edge multiplicity of `e` along a closed walk `w`. -/
def walkEdgeCount [DecidableEq V] {v₀ : V} (w : G.Walk v₀ v₀) (e : Sym2 V) : ℕ :=
  w.edges.count e

theorem walkEdgeCount_eq [DecidableEq V] {v₀ : V} (w : G.Walk v₀ v₀) (e : Sym2 V) :
    walkEdgeCount w e = w.edges.count e := by rfl

/-- Weighted length of a closed walk `w` with edge lengths `ℓ`. -/
def walkWeightedLength {v₀ : V} (w : G.Walk v₀ v₀) (ℓ : Sym2 V → ℝ) : ℝ :=
  (w.edges.map ℓ).sum

theorem walkWeightedLength_eq {v₀ : V} (w : G.Walk v₀ v₀) (ℓ : Sym2 V → ℝ) :
    walkWeightedLength w ℓ = (w.edges.map ℓ).sum := by rfl

/-- The edge type of the junction multigraph `J(v)` induced by a closed walk `w`:
steps `i` where `w` arrives at vertex `v` at step `nextIdx i` and immediately departs from `v`. -/
abbrev JunctionEdge {v₀ : V} (w : G.Walk v₀ v₀) (v : V) : Type _ :=
  { i : Fin w.length // w.getVert (nextIdx i).val = v }

/-- The junction multigraph `J(v)` induced at vertex `v` by a closed walk `w` (Section 1).
Its vertices are the tubes (neighbors `u ∈ N(v)`) incident to `v`, and each visit `i` through `v`
contributes an edge joining the incoming tube and the outgoing tube. -/
def junctionGraph {v₀ : V} (w : G.Walk v₀ v₀) (v : V) :
    Combinatorics.Multigraph (G.neighborSet v) (JunctionEdge w v) where
  ends
    | ⟨i, hi⟩ =>
      s(⟨w.getVert i.val, by
            change G.Adj v (w.getVert i.val)
            rw [← hi]
            exact (adj_getVert_nextIdx w i).symm⟩,
        ⟨w.getVert (nextIdx (nextIdx i)).val, by
            change G.Adj v (w.getVert (nextIdx (nextIdx i)).val)
            rw [← hi]
            exact adj_getVert_nextIdx w (nextIdx i)⟩)

theorem junctionGraph_ends {v₀ : V} (w : G.Walk v₀ v₀) (v : V) (i : Fin w.length)
    (hi : w.getVert (nextIdx i).val = v) (h1 : G.Adj v (w.getVert i.val))
    (h2 : G.Adj v (w.getVert (nextIdx (nextIdx i)).val)) :
    (junctionGraph w v).ends ⟨i, hi⟩ =
      s(⟨w.getVert i.val, h1⟩, ⟨w.getVert (nextIdx (nextIdx i)).val, h2⟩) := by rfl

theorem walk_edges_getElem_eq {v₀ : V} (w : G.Walk v₀ v₀) (i : Fin w.length) :
    w.edges[i.val]'(by simp [SimpleGraph.Walk.length_edges]) =
      s(w.getVert i.val, w.getVert (nextIdx i).val) := by
  rw [getVert_nextIdx]
  have haux : ∀ {a b : V} (p : G.Walk a b) (k : ℕ) (hk : k < p.length),
      p.edges[k]'(by simp [SimpleGraph.Walk.length_edges, hk]) =
        s(p.getVert k, p.getVert (k + 1)) := by
    intro a b p
    induction p with
    | nil => intro k hk; simp at hk
    | cons h p ih =>
      intro k hk
      cases k with
      | zero => simp
      | succ k =>
        simpa using ih k (Nat.lt_of_succ_lt_succ hk)
  exact haux w i.val i.isLt

theorem walkEdgeCount_eq_card_filter [DecidableEq V] {v₀ : V} (w : G.Walk v₀ v₀) (e : Sym2 V) :
    walkEdgeCount w e =
      (Finset.univ.filter (fun i : Fin w.length ↦
        s(w.getVert i.val, w.getVert (nextIdx i).val) = e)).card := by
  unfold walkEdgeCount
  have hlen : w.edges.length = w.length := w.length_edges
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  have hfin : w.edges = List.ofFn (fun i : Fin w.length ↦
      s(w.getVert i.val, w.getVert (nextIdx i).val)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk₁ hk₂
      simp only [List.getElem_ofFn]
      exact walk_edges_getElem_eq w ⟨k, hlen ▸ hk₁⟩
  conv_lhs => rw [hfin]
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange w.length).filter _)]
  congr 1
  ext i
  simp

/-- In `junctionGraph w v`, the degree of a neighbor `u ∈ N(v)` equals the number of times
the closed walk `w` traverses the edge `{u, v}`. -/
theorem junctionGraph_vertexDegree_eq_walkEdgeCount [DecidableEq V] {v₀ : V}
    (w : G.Walk v₀ v₀) (v : V) (u : G.neighborSet v) :
    (junctionGraph w v).vertexDegree u = walkEdgeCount w s(u.1, v) := by
  classical
  have huv : u.1 ≠ v := (G.ne_of_adj u.2).symm
  rw [(junctionGraph w v).vertexDegree_def, walkEdgeCount_eq_card_filter]
  have hinc : ∀ e : JunctionEdge w v,
      (junctionGraph w v).edgeIncidenceCount u e =
        (if w.getVert e.1.val = u.1 then 1 else 0) +
          (if w.getVert (nextIdx (nextIdx e.1)).val = u.1 then 1 else 0) := by
    rintro ⟨i, hi⟩
    have h1 : G.Adj v (w.getVert i.val) := by
      rw [← hi]; exact (adj_getVert_nextIdx w i).symm
    have h2 : G.Adj v (w.getVert (nextIdx (nextIdx i)).val) := by
      rw [← hi]; exact adj_getVert_nextIdx w (nextIdx i)
    have hlink : (junctionGraph w v).IsLink ⟨i, hi⟩
        ⟨w.getVert i.val, h1⟩ ⟨w.getVert (nextIdx (nextIdx i)).val, h2⟩ := by
      rw [Combinatorics.Multigraph.isLink_iff]; rfl
    rw [(junctionGraph w v).edgeIncidenceCount_of_isLink hlink u]
    simp [Subtype.ext_iff]
  simp_rw [hinc, Finset.sum_add_distrib]
  have hsum1 :
      ∑ e : JunctionEdge w v, (if w.getVert e.1.val = u.1 then 1 else 0) =
        (Finset.univ.filter (fun i : Fin w.length ↦
          w.getVert i.val = u.1 ∧ w.getVert (nextIdx i).val = v)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he, e.2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i, hi.2⟩, by simp [hi.1], rfl⟩
  have hsum2 :
      ∑ e : JunctionEdge w v, (if w.getVert (nextIdx (nextIdx e.1)).val = u.1 then 1 else 0) =
        (Finset.univ.filter (fun j : Fin w.length ↦
          w.getVert j.val = v ∧ w.getVert (nextIdx j).val = u.1)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun e _ ↦ nextIdx e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨e.2, he⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext ((nextIdxEquiv w.length).injective h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨prevIdx j, by rw [nextIdx_prevIdx]; exact hj.1⟩, ?_, nextIdx_prevIdx j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [nextIdx_prevIdx]
      exact hj.2
  rw [hsum1, hsum2]
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin w.length ↦
        w.getVert i.val = u.1 ∧ w.getVert (nextIdx i).val = v))
      (Finset.univ.filter (fun i : Fin w.length ↦
        w.getVert i.val = v ∧ w.getVert (nextIdx i).val = u.1)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact huv (hi₁.1.symm.trans hi₂.1)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff]

theorem sum_walkEdgeCount_eq_length [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v₀ : V} (w : G.Walk v₀ v₀) :
    ∑ e ∈ G.edgeFinset, walkEdgeCount w e = w.length := by
  classical
  have hmem : ∀ e ∈ w.edges, e ∈ G.edgeFinset := fun e he ↦
    (SimpleGraph.mem_edgeFinset).2 (w.edges_subset_edgeSet he)
  have hsum : ∀ l : List (Sym2 V), (∀ e ∈ l, e ∈ G.edgeFinset) →
      ∑ e ∈ G.edgeFinset, l.count e = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro h
      have ha : a ∈ G.edgeFinset := h a List.mem_cons_self
      have ht : ∀ e ∈ t, e ∈ G.edgeFinset := fun e he ↦ h e (List.mem_cons_of_mem a he)
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, Finset.sum_boole,
        Nat.cast_id, List.length_cons]
      have hfilt : (G.edgeFinset.filter (fun e ↦ a = e)).card = 1 := by
        have hEq : G.edgeFinset.filter (fun e ↦ a = e) = {a} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, heq⟩ ↦ heq.symm, fun heq ↦ ⟨heq ▸ ha, heq.symm⟩⟩
        rw [hEq, Finset.card_singleton]
      rw [hfilt, ih ht]
  rw [← w.length_edges]
  exact hsum w.edges hmem

theorem sum_weighted_walkEdgeCount_eq_walkWeightedLength [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v₀ : V} (w : G.Walk v₀ v₀) (ℓ : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, ℓ e * (walkEdgeCount w e : ℝ) = walkWeightedLength w ℓ := by
  classical
  have hmem : ∀ e ∈ w.edges, e ∈ G.edgeFinset := fun e he ↦
    (SimpleGraph.mem_edgeFinset).2 (w.edges_subset_edgeSet he)
  have hsum : ∀ l : List (Sym2 V), (∀ e ∈ l, e ∈ G.edgeFinset) →
      ∑ e ∈ G.edgeFinset, ℓ e * (l.count e : ℝ) = (l.map ℓ).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro h
      have ha : a ∈ G.edgeFinset := h a List.mem_cons_self
      have ht : ∀ e ∈ t, e ∈ G.edgeFinset := fun e he ↦ h e (List.mem_cons_of_mem a he)
      simp only [List.count_cons, beq_iff_eq, List.map_cons, List.sum_cons]
      have hrewrite :
          ∑ e ∈ G.edgeFinset, ℓ e * ((t.count e + if a = e then 1 else 0 : ℕ) : ℝ) =
            (∑ e ∈ G.edgeFinset, ℓ e * (t.count e : ℝ)) +
              ∑ e ∈ G.edgeFinset, if a = e then ℓ e else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> push_cast <;> ring
      rw [hrewrite, ih ht]
      have hsingle : ∑ e ∈ G.edgeFinset, (if a = e then ℓ e else 0) = ℓ a := by
        have : ∑ e ∈ G.edgeFinset, (if e = a then ℓ e else 0) = ℓ a := by
          simp [ha]
        simpa [eq_comm] using this
      rw [hsingle, add_comm]
  exact hsum w.edges hmem

/-- A **graph threading** of a simple graph `G` (Sections 1 and 2): a closed walk `walk` visiting
every edge of `G` at least once, having no U-turns (including at the wrap-around transition),
and inducing a connected junction multigraph `J(v)` at every vertex `v`. -/
structure GraphThreading (G : SimpleGraph V) where
  /-- Base vertex of the closed walk. -/
  start : V
  /-- The closed walk traversing `G`. -/
  walk : G.Walk start start
  /-- Every edge of `G` is visited at least once. -/
  visits_all_edges : ∀ e ∈ G.edgeSet, e ∈ walk.edges
  /-- No U-turns: consecutive steps (including wrap-around) never traverse the same edge twice. -/
  no_uturns : ∀ i : Fin walk.length,
    walk.getVert i.val ≠ walk.getVert (nextIdx (nextIdx i)).val
  /-- Every vertex `v` has a connected induced junction multigraph `J(v)`. -/
  junction_connected : ∀ v : V, (junctionGraph walk v).toSimpleGraph.Connected

theorem GraphThreading.junctionGraph_isLoopless (T : GraphThreading G) (v : V) :
    (junctionGraph T.walk v).IsLoopless := by
  rw [Combinatorics.Multigraph.isLoopless_iff]
  rintro ⟨i, hi⟩ hdiag
  dsimp [junctionGraph] at hdiag
  rw [Sym2.mk_isDiag_iff] at hdiag
  exact T.no_uturns i (congrArg Subtype.val hdiag)

end WalkAndJunction

section GlobalPredicates

variable {V : Type*} (G : SimpleGraph V)

/-- An optimal unweighted global graph threading minimizes walk length. -/
def IsOptimalThreading (T : GraphThreading G) : Prop :=
  ∀ T' : GraphThreading G, T.walk.length ≤ T'.walk.length

/-- Unfolding characterization of `IsOptimalThreading`. -/
theorem isOptimalThreading_iff (T : GraphThreading G) :
    IsOptimalThreading G T ↔ ∀ T' : GraphThreading G, T.walk.length ≤ T'.walk.length :=
  Iff.rfl

/-- An optimal weighted global graph threading minimizes weighted walk length. -/
def IsWeightedOptimalThreading (ℓ : Sym2 V → ℝ) (T : GraphThreading G) : Prop :=
  ∀ T' : GraphThreading G, walkWeightedLength T.walk ℓ ≤ walkWeightedLength T'.walk ℓ

/-- Unfolding characterization of `IsWeightedOptimalThreading`. -/
theorem isWeightedOptimalThreading_iff (ℓ : Sym2 V → ℝ) (T : GraphThreading G) :
    IsWeightedOptimalThreading G ℓ T ↔
      ∀ T' : GraphThreading G, walkWeightedLength T.walk ℓ ≤ walkWeightedLength T'.walk ℓ :=
  Iff.rfl

/-- A **London vertex** (Section 3.1): a vertex all of whose incident edges are bridges of `G`. -/
def IsLondonVertex (v : V) : Prop :=
  ∀ u, G.Adj v u → G.IsBridge s(v, u)

/-- Unfolding characterization of `IsLondonVertex`. -/
theorem isLondonVertex_iff (v : V) :
    IsLondonVertex G v ↔ ∀ u, G.Adj v u → G.IsBridge s(v, u) :=
  Iff.rfl

end GlobalPredicates

section FiniteGraphLengths

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Unweighted length `∑_{e ∈ E(G)} x_e` of an edge-count assignment `x` (Definition 2.1). -/
def localLength (x : Sym2 V → ℕ) : ℕ :=
  ∑ e ∈ G.edgeFinset, x e

/-- Formula for `localLength` as a sum over edges of `G`. -/
theorem localLength_eq (x : Sym2 V → ℕ) : localLength G x = ∑ e ∈ G.edgeFinset, x e := by rfl

/-- Weighted length `∑_{e ∈ E(G)} ℓ(e) x_e` of an edge-count assignment `x` (Section 4.2). -/
def weightedLocalLength (ℓ : Sym2 V → ℝ) (x : Sym2 V → ℕ) : ℝ :=
  ∑ e ∈ G.edgeFinset, ℓ e * (x e : ℝ)

/-- Formula for `weightedLocalLength` as a weighted sum over edges of `G`. -/
theorem weightedLocalLength_eq (ℓ : Sym2 V → ℝ) (x : Sym2 V → ℕ) :
    weightedLocalLength G ℓ x = ∑ e ∈ G.edgeFinset, ℓ e * (x e : ℝ) := by rfl

/-- A **perfect threading** (Definition 3.2): a global graph threading of length `2|E| - |V|`. -/
def IsPerfectThreading (T : GraphThreading G) : Prop :=
  T.walk.length = 2 * G.edgeFinset.card - Fintype.card V

/-- Unfolding characterization of `IsPerfectThreading`. -/
theorem isPerfectThreading_iff (T : GraphThreading G) :
    IsPerfectThreading G T ↔ T.walk.length = 2 * G.edgeFinset.card - Fintype.card V :=
  Iff.rfl

/-- Constraint `(C*4)` (Section 4.1): `(C4)` holds with equality at every vertex. -/
def SatisfiesC4Star (x : Sym2 V → ℕ) : Prop :=
  ∀ v, ∑ u ∈ G.neighborFinset v, x s(u, v) = 2 * (G.degree v - 1)

/-- Unfolding characterization of `SatisfiesC4Star`. -/
theorem satisfiesC4Star_iff (x : Sym2 V → ℕ) :
    SatisfiesC4Star G x ↔ ∀ v, ∑ u ∈ G.neighborFinset v, x s(u, v) = 2 * (G.degree v - 1) :=
  Iff.rfl

end FiniteGraphLengths

section LocalDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A **local threading** of `G` (Definition 2.1): edge visit counts `x : Sym2 V → ℕ` satisfying
constraints `(C1)`--`(C4)`. -/
structure IsLocalThreading (x : Sym2 V → ℕ) : Prop where
  /-- `(C1)`: every edge of `G` is threaded at least once. -/
  c1 : ∀ u v, G.Adj u v → 1 ≤ x s(u, v)
  /-- `(C2)`: the sum of incident edge counts at every vertex is even. -/
  c2 : ∀ v, Even (∑ u ∈ G.neighborFinset v, x s(u, v))
  /-- `(C3)`: no single incident edge dominates the remaining incident edges at a vertex. -/
  c3 : ∀ u v, G.Adj u v → x s(u, v) ≤ ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v)
  /-- `(C4)`: every vertex has total incident count at least `2 (d(v) - 1)`. -/
  c4 : ∀ v, 2 * (G.degree v - 1) ≤ ∑ u ∈ G.neighborFinset v, x s(u, v)

/-- An optimal unweighted local threading minimizes `localLength` among all local threadings. -/
def IsOptimalLocalThreading (x : Sym2 V → ℕ) : Prop :=
  IsLocalThreading G x ∧ ∀ y, IsLocalThreading G y → localLength G x ≤ localLength G y

/-- Unfolding characterization of `IsOptimalLocalThreading`. -/
theorem isOptimalLocalThreading_iff (x : Sym2 V → ℕ) :
    IsOptimalLocalThreading G x ↔
      IsLocalThreading G x ∧ ∀ y, IsLocalThreading G y → localLength G x ≤ localLength G y :=
  Iff.rfl

/-- An optimal weighted local threading minimizes `weightedLocalLength` among all local
threadings. -/
def IsWeightedOptimalLocalThreading (ℓ : Sym2 V → ℝ) (x : Sym2 V → ℕ) : Prop :=
  IsLocalThreading G x ∧
    ∀ y, IsLocalThreading G y → weightedLocalLength G ℓ x ≤ weightedLocalLength G ℓ y

/-- Unfolding characterization of `IsWeightedOptimalLocalThreading`. -/
theorem isWeightedOptimalLocalThreading_iff (ℓ : Sym2 V → ℝ) (x : Sym2 V → ℕ) :
    IsWeightedOptimalLocalThreading G ℓ x ↔
      IsLocalThreading G x ∧
        ∀ y, IsLocalThreading G y → weightedLocalLength G ℓ x ≤ weightedLocalLength G ℓ y :=
  Iff.rfl

/-- A **perfect local threading** (Definition 3.2): a local threading of length `2|E| - |V|`. -/
def IsPerfectLocalThreading (x : Sym2 V → ℕ) : Prop :=
  IsLocalThreading G x ∧ localLength G x = 2 * G.edgeFinset.card - Fintype.card V

/-- Unfolding characterization of `IsPerfectLocalThreading`. -/
theorem isPerfectLocalThreading_iff (x : Sym2 V → ℕ) :
    IsPerfectLocalThreading G x ↔
      IsLocalThreading G x ∧ localLength G x = 2 * G.edgeFinset.card - Fintype.card V :=
  Iff.rfl

/-- A **double local threading** (Sections 3.1 and 5.2): a local threading visiting each edge at
most twice. -/
def IsDoubleLocalThreading (x : Sym2 V → ℕ) : Prop :=
  IsLocalThreading G x ∧ ∀ e ∈ G.edgeSet, x e ≤ 2

/-- Unfolding characterization of `IsDoubleLocalThreading`. -/
theorem isDoubleLocalThreading_iff (x : Sym2 V → ℕ) :
    IsDoubleLocalThreading G x ↔ IsLocalThreading G x ∧ ∀ e ∈ G.edgeSet, x e ≤ 2 :=
  Iff.rfl

/-- An optimal double local threading minimizes length among all double local threadings. -/
def IsOptimalDoubleLocalThreading (x : Sym2 V → ℕ) : Prop :=
  IsDoubleLocalThreading G x ∧
    ∀ y, IsDoubleLocalThreading G y → localLength G x ≤ localLength G y

/-- Unfolding characterization of `IsOptimalDoubleLocalThreading`. -/
theorem isOptimalDoubleLocalThreading_iff (x : Sym2 V → ℕ) :
    IsOptimalDoubleLocalThreading G x ↔
      IsDoubleLocalThreading G x ∧
        ∀ y, IsDoubleLocalThreading G y → localLength G x ≤ localLength G y :=
  Iff.rfl

end LocalDefinitions

section DoubleCounting

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Double-counting edge weights over vertex incidences in an additive commutative monoid. -/
theorem sum_neighborFinset_eq_two_mul_sum_edgeFinset {M : Type*} [AddCommMonoid M]
    (f : Sym2 V → M) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, f s(u, v) = 2 • ∑ e ∈ G.edgeFinset, f e := by
  classical
  have h1 :
      ∑ v : V, ∑ u ∈ G.neighborFinset v, f s(u, v) =
        ∑ d : G.Dart, f d.edge := by
    have hsig :
        ∑ v : V, ∑ u ∈ G.neighborFinset v, f s(u, v) =
          ∑ x : Σ v : V, { u : V // u ∈ G.neighborFinset v }, f s(x.2.1, x.1) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact (Finset.sum_attach (G.neighborFinset v) (fun u ↦ f s(u, v))).symm
    rw [hsig]
    refine Fintype.sum_equiv
      { toFun := fun ⟨v, u⟩ ↦ ⟨(v, u.1), (SimpleGraph.mem_neighborFinset G v u.1).1 u.2⟩
        invFun := fun d ↦ ⟨d.fst, ⟨d.snd, (SimpleGraph.mem_neighborFinset G d.fst d.snd).2 d.adj⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ ?_
    intro ⟨v, u⟩
    simp [SimpleGraph.Dart.edge, Sym2.eq_swap]
  have h2 : ∑ d : G.Dart, f d.edge = 2 • ∑ e ∈ G.edgeFinset, f e := by
    have hfiber : ∑ d : G.Dart, f d.edge =
        ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f d.edge := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge)
        (t := G.edgeFinset) (fun d _ ↦ (SimpleGraph.mem_edgeFinset).2 d.edge_mem)]
    rw [hfiber, two_nsmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst :
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f d.edge =
          (Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).card • f e := by
      rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.1 hd).2])]
      simp
    rw [hconst]
    have hcard : (Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).card = 2 := by
      rcases e with ⟨a, b⟩
      have hab : G.Adj a b := (SimpleGraph.mem_edgeFinset).1 he
      have hne : a ≠ b := G.ne_of_adj hab
      let d₁ : G.Dart := ⟨(a, b), hab⟩
      let d₂ : G.Dart := ⟨(b, a), hab.symm⟩
      have hdne : d₁ ≠ d₂ := by
        intro h
        have := congrArg (fun d : G.Dart ↦ d.fst) h
        exact hne this
      have hset : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(a, b)) = {d₁, d₂} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hed
          rcases Sym2.eq_iff.1 hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
          · right; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
        · rintro (rfl | rfl)
          · rfl
          · exact Sym2.eq_swap
      rw [hset, Finset.card_pair hdne]
    rw [hcard, two_nsmul]
  rw [h1, h2]

theorem sum_neighborFinset_eq_two_mul_localLength (x : Sym2 V → ℕ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, x s(u, v) = 2 * localLength G x := by
  simpa [localLength, two_nsmul, two_mul] using
    sum_neighborFinset_eq_two_mul_sum_edgeFinset G x

theorem sum_neighborFinset_weighted_eq_two_mul (ℓ : Sym2 V → ℝ) (x : Sym2 V → ℕ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, ℓ s(u, v) * (x s(u, v) : ℝ) =
      2 * weightedLocalLength G ℓ x := by
  simpa [weightedLocalLength, two_nsmul, two_mul] using
    sum_neighborFinset_eq_two_mul_sum_edgeFinset G (fun e ↦ ℓ e * (x e : ℝ))

theorem card_verts_le_card_edges_of_minDegree_two (hmin : ∀ v : V, 2 ≤ G.degree v) :
    Fintype.card V ≤ G.edgeFinset.card := by
  have h1 : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc
      2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hmin v
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at h1
  omega

/-- A connected multigraph on `k` vertices has at least `k - 1` edges. -/
theorem card_edges_ge_card_verts_sub_one_of_connected {W E : Type*} [Fintype W] [Fintype E]
    (M : Combinatorics.Multigraph W E) (hconn : M.toSimpleGraph.Connected) :
    Fintype.card W - 1 ≤ Fintype.card E := by
  classical
  have hcard : Nat.card W ≤ Nat.card M.toSimpleGraph.edgeSet + 1 :=
    hconn.card_vert_le_card_edgeSet_add_one
  have hsub : M.toSimpleGraph.edgeFinset.card ≤ Fintype.card E := by
    have hchoose : ∀ e ∈ M.toSimpleGraph.edgeFinset, ∃ f : E, M.ends f = e := by
      intro e he
      rcases e with ⟨u, v⟩
      have hadj : M.Adj u v := (M.toSimpleGraph_adj).1 ((SimpleGraph.mem_edgeFinset).1 he)
      exact ((M.adj_iff).1 hadj).2
    choose g hg using hchoose
    have hinj : ∀ e₁ (he₁ : e₁ ∈ M.toSimpleGraph.edgeFinset)
        e₂ (he₂ : e₂ ∈ M.toSimpleGraph.edgeFinset),
        g e₁ he₁ = g e₂ he₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hEq
      have h1 := hg e₁ he₁
      have h2 := hg e₂ he₂
      rw [← h1, ← h2, hEq]
    calc
      M.toSimpleGraph.edgeFinset.card = M.toSimpleGraph.edgeFinset.attach.card :=
        (Finset.card_attach).symm
      _ ≤ (Finset.univ : Finset E).card := Finset.card_le_card_of_injOn (fun x ↦ g x.1 x.2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x _ y _ hxy ↦ Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy))
      _ = Fintype.card E := Finset.card_univ
  have hEnat : Nat.card M.toSimpleGraph.edgeSet = M.toSimpleGraph.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hWnat : Nat.card W = Fintype.card W := Nat.card_eq_fintype_card
  omega

/-- Every global graph threading `T` of `G` induces a valid local threading via its edge visit
counts `walkEdgeCount T.walk`, with the same unweighted and weighted lengths (Section 2). -/
theorem GraphThreading.isLocalThreading [DecidableEq V] (T : GraphThreading G) :
    IsLocalThreading G (walkEdgeCount T.walk) where
  c1 u v huv := by
    have hmem : s(u, v) ∈ T.walk.edges := T.visits_all_edges s(u, v) huv
    exact List.count_pos_iff.2 hmem
  c2 v := by
    classical
    have hsum :
        ∑ u ∈ G.neighborFinset v, walkEdgeCount T.walk s(u, v) =
          ∑ u : G.neighborSet v, (junctionGraph T.walk v).vertexDegree u := by
      refine Finset.sum_bij (fun u hu ↦ ⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u _ ↦ ⟨u.1, (SimpleGraph.mem_neighborFinset G v u.1).2 u.2, rfl⟩)
        (fun u hu ↦ (junctionGraph_vertexDegree_eq_walkEdgeCount T.walk v
          ⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩).symm)
    rw [hsum, (junctionGraph T.walk v).handshaking_sum_degree]
    exact even_two_mul _
  c3 u v huv := by
    classical
    let J := junctionGraph T.walk v
    have hloop : J.IsLoopless := T.junctionGraph_isLoopless v
    let u' : G.neighborSet v := ⟨u, huv.symm⟩
    have hdeg_u : J.vertexDegree u' = walkEdgeCount T.walk s(u, v) :=
      junctionGraph_vertexDegree_eq_walkEdgeCount T.walk v u'
    have hsum_erase :
        ∑ w ∈ (G.neighborFinset v).erase u, walkEdgeCount T.walk s(w, v) =
          ∑ w ∈ (Finset.univ : Finset (G.neighborSet v)).erase u', J.vertexDegree w := by
      refine Finset.sum_bij
        (fun w hw ↦ ⟨w, (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)⟩)
        ?_ ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hw).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro w hw
        have hne : w.1 ≠ u := fun h ↦ (Finset.mem_erase.1 hw).1 (Subtype.ext h)
        exact ⟨w.1, Finset.mem_erase.2 ⟨hne, (SimpleGraph.mem_neighborFinset G v w.1).2 w.2⟩, rfl⟩
      · intro w hw
        exact (junctionGraph_vertexDegree_eq_walkEdgeCount T.walk v
          ⟨w, (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)⟩).symm
    rw [← hdeg_u, hsum_erase]
    have htotal := J.handshaking_sum_degree
    have hsplit : J.vertexDegree u' +
        ∑ w ∈ (Finset.univ : Finset (G.neighborSet v)).erase u', J.vertexDegree w =
          2 * Fintype.card (JunctionEdge T.walk v) := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ u'), htotal]
    have hle_card : J.vertexDegree u' ≤ Fintype.card (JunctionEdge T.walk v) := by
      rw [J.vertexDegree_def]
      calc
        ∑ e : JunctionEdge T.walk v, J.edgeIncidenceCount u' e
            ≤ ∑ _e : JunctionEdge T.walk v, 1 := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              have hne : J.ends e ≠ s(u', u') := by
                intro heq
                exact (Combinatorics.Multigraph.isLoopless_iff J).1 hloop e
                  (heq ▸ Sym2.mk_isDiag_iff.2 rfl)
              rw [J.edgeIncidenceCount_def]
              split_ifs with h1
              · exact absurd h1 hne
              · omega
              · omega
        _ = Fintype.card (JunctionEdge T.walk v) := by simp
    omega
  c4 v := by
    classical
    let J := junctionGraph T.walk v
    have hsum :
        ∑ u ∈ G.neighborFinset v, walkEdgeCount T.walk s(u, v) =
          ∑ u : G.neighborSet v, J.vertexDegree u := by
      refine Finset.sum_bij (fun u hu ↦ ⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u _ ↦ ⟨u.1, (SimpleGraph.mem_neighborFinset G v u.1).2 u.2, rfl⟩)
        (fun u hu ↦ (junctionGraph_vertexDegree_eq_walkEdgeCount T.walk v
          ⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩).symm)
    rw [hsum, J.handshaking_sum_degree]
    have hconn := card_edges_ge_card_verts_sub_one_of_connected J (T.junction_connected v)
    have hcard : Fintype.card (G.neighborSet v) = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Set.toFinset_card (G.neighborSet v)).symm
    rw [hcard] at hconn
    omega

theorem GraphThreading.localLength_walkEdgeCount [DecidableEq V] (T : GraphThreading G) :
    localLength G (walkEdgeCount T.walk) = T.walk.length :=
  sum_walkEdgeCount_eq_length T.walk

theorem GraphThreading.weightedLocalLength_walkEdgeCount [DecidableEq V] (T : GraphThreading G)
    (ℓ : Sym2 V → ℝ) :
    weightedLocalLength G ℓ (walkEdgeCount T.walk) = walkWeightedLength T.walk ℓ :=
  sum_weighted_walkEdgeCount_eq_walkWeightedLength T.walk ℓ

end DoubleCounting

end Papers.arxiv_2309_10122
