module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Lower Bounds for
   Non-Adaptive Shortest Path Relaxation", arXiv:2305.09230, https://arxiv.org/abs/2305.09230.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Non-Adaptive Shortest Path Relaxation

This module formalizes the core directed-graph, shortest-path, and non-adaptive relaxation
definitions from David Eppstein's *Lower Bounds for Non-Adaptive Shortest Path Relaxation*
(`arXiv:2305.09230`, Section 1 and Section 3 Definition 1):

* `DirEdge`, `edgeCount`, and `looplessCompleteDigraph` built on Mathlib's `Digraph`.
* Directed walks `DirWalk`, walk weights, absence of reachable negative cycles `NoNegCycle`,
  and shortest-path distances `IsShortestDist` / `shortestDist`.
* Non-adaptive relaxation sequences executed via `Cslib.Algorithms.Lean.BellmanFord.relax` and
  `Cslib.Algorithms.Lean.BellmanFord.init`, reduced cost `reducedCost`, and the round-robin
  Bellman–Ford relaxation sequence `bellmanFordSeq`.
-/

public section

namespace Papers.arxiv_2305_09230

open Cslib.Algorithms.Lean.BellmanFord

/-! ### Directed Edges and Loopless Complete Digraphs -/

/-- A directed edge of a digraph `G` from `src` to `dst`. -/
@[ext]
structure DirEdge {V : Type*} (G : Digraph V) where
  /-- The tail (source) vertex of the directed edge. -/
  src : V
  /-- The head (target) vertex of the directed edge. -/
  dst : V
  /-- Proof that `(src, dst)` is an edge of `G`. -/
  adj : G.Adj src dst

/-- The number of directed edges of `G`. -/
noncomputable def edgeCount {V : Type*} (G : Digraph V) : ℕ :=
  Nat.card (DirEdge G)

/-- Equivalence between `DirEdge G` and the subtype of adjacent vertex pairs. -/
def dirEdgeEquivSubtype {V : Type*} (G : Digraph V) :
    DirEdge G ≃ { p : V × V // G.Adj p.1 p.2 } where
  toFun e := ⟨(e.src, e.dst), e.adj⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqDirEdge {V : Type*} [DecidableEq V] {G : Digraph V} :
    DecidableEq (DirEdge G) := fun e₁ e₂ ↦
  decidable_of_iff (e₁.src = e₂.src ∧ e₁.dst = e₂.dst) (by
    constructor
    · rintro ⟨h1, h2⟩; exact DirEdge.ext h1 h2
    · rintro rfl; exact ⟨rfl, rfl⟩)

instance instFintypeDirEdge {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj] :
    Fintype (DirEdge G) :=
  Fintype.ofEquiv { p : V × V // G.Adj p.1 p.2 } (dirEdgeEquivSubtype G).symm

instance instFiniteDirEdge {V : Type*} [Finite V] {G : Digraph V} :
    Finite (DirEdge G) :=
  Finite.of_equiv { p : V × V // G.Adj p.1 p.2 } (dirEdgeEquivSubtype G).symm

/-- `edgeCount G` equals `Fintype.card (DirEdge G)` when `DirEdge G` is a `Fintype`. -/
theorem edgeCount_eq_card {V : Type*} (G : Digraph V) [Fintype (DirEdge G)] :
    edgeCount G = Fintype.card (DirEdge G) :=
  Nat.card_eq_fintype_card

/-- The complete loopless directed graph on a vertex type `V`, containing every ordered pair of
distinct vertices. -/
def looplessCompleteDigraph (V : Type*) : Digraph V where
  Adj u v := u ≠ v

/-- Adjacency in `looplessCompleteDigraph V` is distinctness. -/
@[simp]
theorem looplessCompleteDigraph_adj {V : Type*} {u v : V} :
    (looplessCompleteDigraph V).Adj u v ↔ u ≠ v := by
  rfl

instance instDecidableRelLooplessCompleteDigraph {V : Type*} [DecidableEq V] :
    DecidableRel (looplessCompleteDigraph V).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

/-- The complete loopless directed graph on `V` has `|V| * (|V| - 1)` directed edges. -/
theorem edgeCount_looplessCompleteDigraph {V : Type*} [Fintype V] :
    edgeCount (looplessCompleteDigraph V) = Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [edgeCount_eq_card, Fintype.card_congr (dirEdgeEquivSubtype (looplessCompleteDigraph V))]
  have hcard : Fintype.card { p : V × V // (looplessCompleteDigraph V).Adj p.1 p.2 } =
      (Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2)).card := by
    simpa [looplessCompleteDigraph_adj] using
      (Fintype.card_subtype (fun p : V × V ↦ (looplessCompleteDigraph V).Adj p.1 p.2))
  rw [hcard]
  have hdiag : (Finset.univ.filter (fun p : V × V ↦ p.1 = p.2)).card = Fintype.card V := by
    have heq : Finset.univ.filter (fun p : V × V ↦ p.1 = p.2) =
        Finset.univ.image (fun v : V ↦ (v, v)) := by
      ext ⟨u, v⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h), Finset.card_univ]
  have hdisj : Disjoint (Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2))
      (Finset.univ.filter (fun p : V × V ↦ p.1 = p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hp₁ hp₂
  have hunion : Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2) ∪
      Finset.univ.filter (fun p : V × V ↦ p.1 = p.2) = (Finset.univ : Finset (V × V)) := by
    ext p
    simp [em']
  have hpart : (Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2)).card +
      (Finset.univ.filter (fun p : V × V ↦ p.1 = p.2)).card = Fintype.card (V × V) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rw [hdiag, Fintype.card_prod] at hpart
  have hmul : Fintype.card V * (Fintype.card V - 1) + Fintype.card V =
      Fintype.card V * Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · simp [h0]
    · have : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
      calc Fintype.card V * (Fintype.card V - 1) + Fintype.card V
          = Fintype.card V * ((Fintype.card V - 1) + 1) := by rw [mul_add, mul_one]
        _ = Fintype.card V * Fintype.card V := by rw [← this]
  omega

/-- Every loopless digraph on `V` has at most `|V| * (|V| - 1)` directed edges. -/
theorem edgeCount_le_of_loopless {V : Type*} [Fintype V] (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) :
    edgeCount G ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [← edgeCount_looplessCompleteDigraph (V := V), edgeCount_eq_card, edgeCount_eq_card]
  let f : DirEdge G → DirEdge (looplessCompleteDigraph V) :=
    fun e ↦ ⟨e.src, e.dst, fun heq ↦ hloop e.src (heq ▸ e.adj)⟩
  refine Fintype.card_le_of_injective f ?_
  intro e₁ e₂ h
  have hsrc : e₁.src = e₂.src :=
    congrArg (fun e : DirEdge (looplessCompleteDigraph V) ↦ e.src) h
  have hdst : e₁.dst = e₂.dst :=
    congrArg (fun e : DirEdge (looplessCompleteDigraph V) ↦ e.dst) h
  exact DirEdge.ext hsrc hdst

/-! ### Directed Walks and Shortest-Path Distances -/

/-- A directed walk in `G` from `u` to `v`. -/
inductive DirWalk {V : Type*} (G : Digraph V) : V → V → Type _
  | nil {u : V} : DirWalk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : DirWalk G v w) : DirWalk G u w

/-- The number of edges in a directed walk. -/
def DirWalk.length {V : Type*} {G : Digraph V} : ∀ {u v : V}, DirWalk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

/-- Concatenation of two directed walks. -/
def DirWalk.append {V : Type*} {G : Digraph V} :
    ∀ {u v w : V}, DirWalk G u v → DirWalk G v w → DirWalk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

/-- The list of vertices visited by a directed walk, starting at `u` and ending at `v`. -/
def DirWalk.support {V : Type*} {G : Digraph V} : ∀ {u v : V}, DirWalk G u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

/-- The list of directed edges traversed by a directed walk. -/
def DirWalk.edges {V : Type*} {G : Digraph V} :
    ∀ {u v : V}, DirWalk G u v → List (DirEdge G)
  | _, _, .nil => []
  | u, _, .cons (v := v) h p => ⟨u, v, h⟩ :: p.edges

/-- The total weight of a directed walk under edge-weight function `w`. -/
def DirWalk.weight {V : Type*} {G : Digraph V} (w : DirEdge G → ℝ) :
    ∀ {u v : V}, DirWalk G u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) h p => w ⟨u, v, h⟩ + p.weight w

/-- Length of the empty walk is `0`. -/
@[simp]
theorem DirWalk.length_nil {V : Type*} {G : Digraph V} {u : V} :
    (DirWalk.nil : DirWalk G u u).length = 0 := by rfl

/-- Length of a `cons` walk. -/
@[simp]
theorem DirWalk.length_cons {V : Type*} {G : Digraph V} {u v w : V}
    (h : G.Adj u v) (p : DirWalk G v w) :
    (DirWalk.cons h p).length = p.length + 1 := by rfl

/-- Appending on the left with `.nil` is the identity. -/
@[simp]
theorem DirWalk.nil_append {V : Type*} {G : Digraph V} {u v : V} (q : DirWalk G u v) :
    DirWalk.nil.append q = q := by rfl

/-- Appending a `cons` walk on the left. -/
@[simp]
theorem DirWalk.cons_append {V : Type*} {G : Digraph V} {a b c d : V}
    (h : G.Adj a b) (p : DirWalk G b c) (q : DirWalk G c d) :
    (DirWalk.cons h p).append q = DirWalk.cons h (p.append q) := by rfl

/-- Support of the empty walk is `[u]`. -/
@[simp]
theorem DirWalk.support_nil {V : Type*} {G : Digraph V} {u : V} :
    (DirWalk.nil : DirWalk G u u).support = [u] := by rfl

/-- Support of a `cons` walk. -/
@[simp]
theorem DirWalk.support_cons {V : Type*} {G : Digraph V} {u v w : V}
    (h : G.Adj u v) (p : DirWalk G v w) :
    (DirWalk.cons h p).support = u :: p.support := by rfl

/-- Edge list of the empty walk is `[]`. -/
@[simp]
theorem DirWalk.edges_nil {V : Type*} {G : Digraph V} {u : V} :
    (DirWalk.nil : DirWalk G u u).edges = [] := by rfl

/-- Edge list of a `cons` walk. -/
@[simp]
theorem DirWalk.edges_cons {V : Type*} {G : Digraph V} {u v w : V}
    (h : G.Adj u v) (p : DirWalk G v w) :
    (DirWalk.cons h p).edges = ⟨u, v, h⟩ :: p.edges := by rfl

/-- Weight of the empty walk is `0`. -/
@[simp]
theorem DirWalk.weight_nil {V : Type*} {G : Digraph V} (w : DirEdge G → ℝ) {u : V} :
    (DirWalk.nil : DirWalk G u u).weight w = 0 := by rfl

/-- Weight of a `cons` walk. -/
@[simp]
theorem DirWalk.weight_cons {V : Type*} {G : Digraph V} (w : DirEdge G → ℝ) {u v x : V}
    (h : G.Adj u v) (p : DirWalk G v x) :
    (DirWalk.cons h p).weight w = w ⟨u, v, h⟩ + p.weight w := by rfl

/-- Any walk under nonnegative edge weights has nonnegative weight. -/
theorem DirWalk.weight_nonneg_of_nonneg {V : Type*} {G : Digraph V} {w : DirEdge G → ℝ}
    (hw : ∀ e, 0 ≤ w e) {u v : V} (p : DirWalk G u v) :
    0 ≤ p.weight w := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact add_nonneg (hw _) ih

/-- Appending walks adds their lengths. -/
@[simp]
theorem DirWalk.length_append {V : Type*} {G : Digraph V} {u v x : V}
    (p : DirWalk G u v) (q : DirWalk G v x) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [DirWalk.append, DirWalk.length]
  | cons _ _ ih => simp [DirWalk.append, DirWalk.length, ih]; omega

/-- Appending walks adds their weights. -/
@[simp]
theorem DirWalk.weight_append {V : Type*} {G : Digraph V} (w : DirEdge G → ℝ)
    {u v x : V} (p : DirWalk G u v) (q : DirWalk G v x) :
    (p.append q).weight w = p.weight w + q.weight w := by
  induction p with
  | nil => simp [DirWalk.append, DirWalk.weight]
  | cons h p ih => simp [DirWalk.append, DirWalk.weight, ih, add_assoc]

/-- Appending walks concatenates their edge lists. -/
@[simp]
theorem DirWalk.edges_append {V : Type*} {G : Digraph V} {u v x : V}
    (p : DirWalk G u v) (q : DirWalk G v x) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [DirWalk.append, DirWalk.edges, ih]

/-- Walk concatenation is associative. -/
theorem DirWalk.append_assoc {V : Type*} {G : Digraph V} {a b c d : V}
    (p : DirWalk G a b) (q : DirWalk G b c) (r : DirWalk G c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [DirWalk.append, ih]

/-- Appending `.nil` on the right is the identity. -/
@[simp]
theorem DirWalk.append_nil {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [DirWalk.append, ih]

/-- The support of a walk has length `p.length + 1`. -/
@[simp]
theorem DirWalk.length_support {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [DirWalk.support, DirWalk.length, ih]

/-- The edge list of a walk has length `p.length`. -/
@[simp]
theorem DirWalk.length_edges {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    p.edges.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [DirWalk.edges, DirWalk.length, ih]

/-- The starting vertex of a walk lies in its support. -/
theorem DirWalk.start_mem_support {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    u ∈ p.support := by
  cases p <;> simp [DirWalk.support]

/-- The ending vertex of a walk lies in its support. -/
theorem DirWalk.end_mem_support {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    v ∈ p.support := by
  induction p with
  | nil => simp [DirWalk.support]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The head of a walk's support is its starting vertex. -/
@[simp]
theorem DirWalk.head_support {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    p.support.head? = some u := by
  cases p <;> rfl

/-- The last vertex of a walk's support is its ending vertex. -/
@[simp]
theorem DirWalk.getLast_support {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    p.support.getLast? = some v := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
    simp [DirWalk.support, List.getLast?_cons, ih]

/-- Splitting a walk at any vertex in its support. -/
theorem DirWalk.exists_split_of_mem_support {V : Type*} {G : Digraph V}
    {u v x : V} (p : DirWalk G u v) (hx : x ∈ p.support) :
    ∃ (p₁ : DirWalk G u x) (p₂ : DirWalk G x v),
      p = p₁.append p₂ ∧ p.support = p₁.support.dropLast ++ p₂.support := by
  induction p with
  | nil =>
    simp only [DirWalk.support, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, rfl, by simp [DirWalk.support]⟩
  | @cons a b c h p ih =>
    simp only [DirWalk.support, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨.nil, .cons h p, rfl, by simp [DirWalk.support]⟩
    · obtain ⟨p₁, p₂, rfl, hsupp⟩ := ih hx
      refine ⟨.cons h p₁, p₂, rfl, ?_⟩
      have hne : p₁.support ≠ [] := by cases p₁ <;> simp [DirWalk.support]
      simp [DirWalk.support, List.dropLast_cons_of_ne_nil hne, hsupp]

/-- Two walks with the same endpoints and the same support are equal. -/
theorem DirWalk.eq_of_support_eq {V : Type*} {G : Digraph V} :
    ∀ {u v : V} (p q : DirWalk G u v), p.support = q.support → p = q
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ q, h => by
    simp only [DirWalk.support, List.cons.injEq] at h
    cases q <;> simp [DirWalk.support] at h
  | _, _, .cons _ p, .nil, h => by
    simp only [DirWalk.support, List.cons.injEq] at h
    cases p <;> simp [DirWalk.support] at h
  | _, _, .cons (v := v₁) h₁ p, .cons (v := v₂) h₂ q, h => by
    simp only [DirWalk.support, List.cons.injEq] at h
    have hv : v₁ = v₂ := by
      have hhead := congrArg List.head? h.2
      simp only [DirWalk.head_support, Option.some.injEq] at hhead
      exact hhead
    subst hv
    have hpq := DirWalk.eq_of_support_eq p q h.2
    subst hpq
    rfl

/-- Appending a single edge to the end of a walk. -/
def DirWalk.snoc {V : Type*} {G : Digraph V} {u v w : V}
    (p : DirWalk G u v) (h : G.Adj v w) : DirWalk G u w :=
  p.append (.cons h .nil)

/-- Weight of `p.snoc h`. -/
@[simp]
theorem DirWalk.weight_snoc {V : Type*} {G : Digraph V} (w : DirEdge G → ℝ)
    {u v x : V} (p : DirWalk G u v) (h : G.Adj v x) :
    (p.snoc h).weight w = p.weight w + w ⟨v, x, h⟩ := by
  simp [DirWalk.snoc, DirWalk.weight]

/-- Length of `p.snoc h`. -/
@[simp]
theorem DirWalk.length_snoc {V : Type*} {G : Digraph V} {u v x : V}
    (p : DirWalk G u v) (h : G.Adj v x) :
    (p.snoc h).length = p.length + 1 := by
  simp [DirWalk.snoc, DirWalk.length]

/-- Support of `p.snoc h`. -/
@[simp]
theorem DirWalk.support_snoc {V : Type*} {G : Digraph V} {u v x : V}
    (p : DirWalk G u v) (h : G.Adj v x) :
    (p.snoc h).support = p.support ++ [x] := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    simp only [DirWalk.snoc, DirWalk.cons_append, DirWalk.support_cons, List.cons_append]
    exact congrArg _ (ih h)

/-- Edges of `p.snoc h`. -/
@[simp]
theorem DirWalk.edges_snoc {V : Type*} {G : Digraph V} {u v x : V}
    (p : DirWalk G u v) (h : G.Adj v x) :
    (p.snoc h).edges = p.edges ++ [⟨v, x, h⟩] := by
  simp [DirWalk.snoc, DirWalk.edges]

/-- Appending after `p.snoc h` equals appending `.cons h q` after `p`. -/
theorem DirWalk.snoc_append {V : Type*} {G : Digraph V} {a b c d : V}
    (p : DirWalk G a b) (h : G.Adj b c) (q : DirWalk G c d) :
    (p.snoc h).append q = p.append (.cons h q) := by
  rw [DirWalk.snoc, DirWalk.append_assoc, DirWalk.cons_append, DirWalk.nil_append]

/-- Reachability from `u` to `v` in `G`. -/
def Reachable {V : Type*} (G : Digraph V) (u v : V) : Prop :=
  Nonempty (DirWalk G u v)

/-- Reachability is reflexive. -/
theorem reachable_refl {V : Type*} (G : Digraph V) (u : V) : Reachable G u u :=
  ⟨.nil⟩

/-- Reachability is transitive. -/
theorem Reachable.trans {V : Type*} {G : Digraph V} {u v w : V}
    (h₁ : Reachable G u v) (h₂ : Reachable G v w) : Reachable G u w :=
  ⟨h₁.some.append h₂.some⟩

/-- Every directed walk witnesses reachability between its endpoints. -/
theorem Reachable.of_walk {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    Reachable G u v :=
  ⟨p⟩

/-- Every edge gives reachability from its tail to its head. -/
theorem Reachable.of_adj {V : Type*} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    Reachable G u v :=
  ⟨.cons h .nil⟩

/-- A real edge weighting has no negative-weight cycle reachable from `s`. -/
def NoNegCycle {V : Type*} (G : Digraph V) (s : V) (w : DirEdge G → ℝ) : Prop :=
  ∀ v, Reachable G s v → ∀ c : DirWalk G v v, 0 ≤ c.weight w

/-- Nonnegative edge weights have no negative-weight cycles. -/
theorem noNegCycle_of_nonneg {V : Type*} {G : Digraph V} {s : V} {w : DirEdge G → ℝ}
    (hw : ∀ e, 0 ≤ w e) : NoNegCycle G s w := by
  have hwalk : ∀ {a b : V} (p : DirWalk G a b), 0 ≤ p.weight w := by
    intro a b p
    induction p with
    | nil => simp [DirWalk.weight]
    | cons _ _ ih => exact add_nonneg (hw _) ih
  intro v _ c
  exact hwalk c

/-- The subtype of valid (no-negative-cycle) real edge weightings for `(G, s)` (`W_G` in
Definition 1). -/
abbrev ValidWeight {V : Type*} (G : Digraph V) (s : V) : Type _ :=
  { w : DirEdge G → ℝ // NoNegCycle G s w }

/-- With no negative cycle reachable from `s`, every walk from `s` can be shortened to a
simple (nodup) walk of at most the same weight. -/
theorem exists_nodup_walk_le {V : Type*} {G : Digraph V} {s : V} {w : DirEdge G → ℝ}
    (hneg : NoNegCycle G s w) {v : V} (p : DirWalk G s v) :
    ∃ q : DirWalk G s v, q.support.Nodup ∧ q.weight w ≤ p.weight w := by
  suffices ∀ n (p : DirWalk G s v), p.length ≤ n →
      ∃ q : DirWalk G s v, q.support.Nodup ∧ q.weight w ≤ p.weight w from
    this p.length p le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    cases p with
    | nil => exact ⟨.nil, by simp [DirWalk.support], le_rfl⟩
    | cons _ _ => simp [DirWalk.length] at hp
  | succ n ih =>
    intro p hp
    by_cases hnd : p.support.Nodup
    · exact ⟨p, hnd, le_rfl⟩
    · have hex : ∃ (x : V) (p₁ : DirWalk G s x) (c : DirWalk G x x) (p₂ : DirWalk G x v),
          p = (p₁.append c).append p₂ ∧ 0 < c.length := by
        clear ih hp
        suffices ∀ {a b : V} (r : DirWalk G a b), ¬ r.support.Nodup →
            ∃ (x : V) (p₁ : DirWalk G a x) (c : DirWalk G x x) (p₂ : DirWalk G x b),
              r = (p₁.append c).append p₂ ∧ 0 < c.length from
          this p hnd
        intro a b r
        induction r with
        | nil => intro h; exact absurd (by simp [DirWalk.support]) h
        | @cons a₁ a₂ b₁ h₁ r₁ ih₁ =>
          intro hnot
          simp only [DirWalk.support, List.nodup_cons] at hnot
          by_cases ha : a₁ ∈ r₁.support
          · obtain ⟨q₁, q₂, rfl, _⟩ := r₁.exists_split_of_mem_support ha
            refine ⟨a₁, .nil, .cons h₁ q₁, q₂, ?_, by simp [DirWalk.length]⟩
            simp [DirWalk.append]
          · have hr₁ : ¬ r₁.support.Nodup := fun hnd' ↦ hnot ⟨ha, hnd'⟩
            obtain ⟨x, p₁, c, p₂, rfl, hcl⟩ := ih₁ hr₁
            refine ⟨x, .cons h₁ p₁, c, p₂, ?_, hcl⟩
            simp [DirWalk.append]
      obtain ⟨x, p₁, c, p₂, rfl, hcl⟩ := hex
      have hlen : (p₁.append p₂).length < ((p₁.append c).append p₂).length := by
        simp only [DirWalk.length_append]
        omega
      have hc0 : 0 ≤ c.weight w := hneg x ⟨p₁⟩ c
      obtain ⟨q, hqnd, hqw⟩ := ih (p₁.append p₂) (by omega)
      refine ⟨q, hqnd, hqw.trans ?_⟩
      simp only [DirWalk.weight_append]
      linarith

/-- A nodup walk in a finite graph has length strictly less than `Fintype.card V`. -/
theorem DirWalk.length_lt_card_of_nodup {V : Type*} [Fintype V] {G : Digraph V}
    {u v : V} (p : DirWalk G u v) (hp : p.support.Nodup) :
    p.length < Fintype.card V := by
  have hle : p.support.length ≤ Fintype.card V := hp.length_le_card
  rw [p.length_support] at hle
  omega

/-- `d` is the shortest-path distance from `s` to `v` in `(G, w)`. -/
def IsShortestDist {V : Type*} (G : Digraph V) (s v : V)
    (w : DirEdge G → ℝ) (d : WithTop ℝ) : Prop :=
  IsLeast (insert ⊤ (Set.range fun p : DirWalk G s v ↦ ((p.weight w : ℝ) : WithTop ℝ))) d

/-- On a finite digraph with no reachable negative cycle, every vertex has a shortest-path
distance. -/
theorem exists_isShortestDist {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) (v : V) :
    ∃ d : WithTop ℝ, IsShortestDist G s v w d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hreach : Reachable G s v
  · let SimpleWalk := { p : DirWalk G s v // p.support.Nodup }
    have hfin : Finite SimpleWalk := by
      have hinj : Function.Injective (fun p : SimpleWalk ↦
          (⟨p.1.support, p.2⟩ : { l : List V // l.Nodup })) := by
        intro p q h
        exact Subtype.ext (DirWalk.eq_of_support_eq p.1 q.1 (congrArg Subtype.val h))
      exact Finite.of_injective _ hinj
    let _ : Fintype SimpleWalk := Fintype.ofFinite SimpleWalk
    obtain ⟨q₀, hq₀nd, _⟩ := exists_nodup_walk_le hneg hreach.some
    have hne : (Finset.univ : Finset SimpleWalk).Nonempty := ⟨⟨q₀, hq₀nd⟩, Finset.mem_univ _⟩
    obtain ⟨pmin, _, hpmin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset SimpleWalk) (fun p ↦ p.1.weight w) hne
    refine ⟨(pmin.1.weight w : WithTop ℝ), ?_, ?_⟩
    · exact Or.inr ⟨pmin.1, rfl⟩
    · rintro x (rfl | ⟨p, rfl⟩)
      · exact le_top
      · obtain ⟨q, hqnd, hqw⟩ := exists_nodup_walk_le hneg p
        exact WithTop.coe_le_coe.2 ((hpmin ⟨q, hqnd⟩ (Finset.mem_univ _)).trans hqw)
  · refine ⟨⊤, Or.inl rfl, ?_⟩
    rintro x (rfl | ⟨p, rfl⟩)
    · exact le_rfl
    · exact absurd ⟨p⟩ hreach

/-- The canonical shortest-path distance function from `s` in `(G, w)` when `NoNegCycle G s w`
holds (and `⊤` otherwise). -/
noncomputable def shortestDist {V : Type*} [Finite V] (G : Digraph V) (s : V)
    (w : DirEdge G → ℝ) (v : V) : WithTop ℝ := by
  classical
  exact if h : NoNegCycle G s w then (exists_isShortestDist h v).choose else ⊤

/-- When `NoNegCycle G s w`, `shortestDist G s w v` satisfies `IsShortestDist`. -/
theorem isShortestDist_shortestDist {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) (v : V) :
    IsShortestDist G s v w (shortestDist G s w v) := by
  classical
  unfold shortestDist
  rw [dite_eq_left hneg]
  exact (exists_isShortestDist hneg v).choose_spec

/-- Uniqueness of shortest-path distance. -/
theorem IsShortestDist.eq_shortestDist {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) {v : V} {d : WithTop ℝ}
    (hd : IsShortestDist G s v w d) : d = shortestDist G s w v :=
  hd.unique (isShortestDist_shortestDist hneg v)

/-- `shortestDist` is at most the weight of every walk from `s`. -/
theorem shortestDist_le_walkWeight {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) {v : V} (p : DirWalk G s v) :
    shortestDist G s w v ≤ p.weight w :=
  (isShortestDist_shortestDist hneg v).2 (Or.inr ⟨p, rfl⟩)

/-- The shortest-path distance from `s` to itself is `0`. -/
theorem shortestDist_self {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) :
    shortestDist G s w s = 0 := by
  apply le_antisymm
  · simpa [DirWalk.weight] using shortestDist_le_walkWeight hneg (.nil : DirWalk G s s)
  · rcases (isShortestDist_shortestDist hneg s).1 with htop | ⟨c, hc⟩
    · rw [htop]; exact le_top
    · rw [← hc]
      exact WithTop.coe_le_coe.2 (hneg s (reachable_refl G s) c)

/-- `shortestDist G s w v = ⊤` iff `v` is not reachable from `s`. -/
theorem shortestDist_eq_top_iff {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) (v : V) :
    shortestDist G s w v = ⊤ ↔ ¬ Reachable G s v := by
  constructor
  · intro htop ⟨p⟩
    have hle := shortestDist_le_walkWeight hneg p
    rw [htop] at hle
    exact WithTop.top_ne_coe (le_antisymm hle le_top)
  · intro hnr
    rcases (isShortestDist_shortestDist hneg v).1 with htop | ⟨p, _⟩
    · exact htop
    · exact absurd ⟨p⟩ hnr

/-- Triangle inequality for `shortestDist`. -/
theorem shortestDist_triangle {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) (e : DirEdge G) :
    shortestDist G s w e.dst ≤ shortestDist G s w e.src + (w e : WithTop ℝ) := by
  rcases (isShortestDist_shortestDist hneg e.src).1 with htop | ⟨p, hp⟩
  · rw [htop, WithTop.top_add]; exact le_top
  · rw [← hp, ← WithTop.coe_add]
    have := shortestDist_le_walkWeight hneg (p.snoc e.adj)
    simpa [DirWalk.weight_snoc] using this

/-- Every reachable vertex admits a nodup shortest walk achieving `shortestDist`. -/
theorem exists_shortest_nodup_walk {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) {v : V} (hr : Reachable G s v) :
    ∃ p : DirWalk G s v, p.support.Nodup ∧ (p.weight w : WithTop ℝ) = shortestDist G s w v := by
  rcases (isShortestDist_shortestDist hneg v).1 with htop | ⟨p, hp⟩
  · exact absurd htop ((shortestDist_eq_top_iff hneg v).not.2 (not_not.2 hr))
  · obtain ⟨q, hqnd, hqw⟩ := exists_nodup_walk_le hneg p
    refine ⟨q, hqnd, le_antisymm ?_ (shortestDist_le_walkWeight hneg q)⟩
    exact (WithTop.coe_le_coe.2 hqw).trans hp.le

/-- `shortestDist` is either `⊤` or attained by some walk from `s`. -/
theorem shortestDist_eq_top_or_exists_walk {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) (v : V) :
    shortestDist G s w v = ⊤ ∨
      ∃ p : DirWalk G s v, (p.weight w : WithTop ℝ) = shortestDist G s w v :=
  (isShortestDist_shortestDist hneg v).1

/-- Under nonnegative edge weights, every shortest-path distance is nonnegative. -/
theorem shortestDist_nonneg_of_nonneg {V : Type*} [Finite V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hw : ∀ e, 0 ≤ w e) (v : V) :
    (0 : WithTop ℝ) ≤ shortestDist G s w v := by
  rcases shortestDist_eq_top_or_exists_walk (noNegCycle_of_nonneg hw) v with htop | ⟨p, hp⟩
  · rw [htop]; exact le_top
  · rw [← hp]; exact WithTop.coe_le_coe.2 (p.weight_nonneg_of_nonneg hw)

/-! ### Non-Adaptive Relaxation Sequences and Reduced Cost -/

/-- Execute a sequence of edge relaxations starting from tentative distance map `d`, using
`Cslib.Algorithms.Lean.BellmanFord.relax`. -/
noncomputable def runRelaxFrom {V : Type*} [DecidableEq V] {G : Digraph V} (w : DirEdge G → ℝ)
    (d : V → WithTop ℝ) (σ : List (DirEdge G)) : V → WithTop ℝ :=
  σ.foldl (fun acc e ↦ relax acc e.src e.dst (w e)) d

/-- Execute a non-adaptive relaxation sequence `σ` from standard initialization
`Cslib.Algorithms.Lean.BellmanFord.init s`. -/
noncomputable def runRelax {V : Type*} [DecidableEq V] {G : Digraph V} (s : V)
    (w : DirEdge G → ℝ) (σ : List (DirEdge G)) : V → WithTop ℝ :=
  runRelaxFrom w (init s) σ

/-- Relaxing an edge sets its head's distance to `min (d v) (d u + w)`. -/
theorem relax_apply_self {V : Type*} [DecidableEq V] (d : V → WithTop ℝ) (u v : V) (w : ℝ) :
    relax d u v w v = min (d v) (d u + (w : WithTop ℝ)) := by
  unfold relax
  split_ifs with h
  · simp [min_eq_right h.le]
  · simp [min_eq_left (not_lt.1 h)]

/-- Relaxing an edge `(u, v)` leaves distances at vertices `x ≠ v` unchanged. -/
theorem relax_apply_ne {V : Type*} [DecidableEq V] (d : V → WithTop ℝ) {u v x : V} (w : ℝ)
    (hx : x ≠ v) : relax d u v w x = d x := by
  unfold relax
  split_ifs
  · simp [Function.update_of_ne hx]
  · rfl

/-- Relaxation is monotone in the tentative distance map. -/
theorem relax_mono {V : Type*} [DecidableEq V] {d₁ d₂ : V → WithTop ℝ} (hle : d₁ ≤ d₂)
    (u v : V) (w : ℝ) : relax d₁ u v w ≤ relax d₂ u v w := by
  intro x
  rcases eq_or_ne x v with rfl | hx
  · rw [relax_apply_self, relax_apply_self]
    exact min_le_min (hle x) (add_le_add (hle u) le_rfl)
  · rw [relax_apply_ne _ _ hx, relax_apply_ne _ _ hx]
    exact hle x

/-- Running `runRelaxFrom` only lowers tentative distances. -/
theorem runRelaxFrom_le {V : Type*} [DecidableEq V] {G : Digraph V} (w : DirEdge G → ℝ)
    (d : V → WithTop ℝ) (σ : List (DirEdge G)) : runRelaxFrom w d σ ≤ d := by
  induction σ generalizing d with
  | nil => exact le_rfl
  | cons e σ ih =>
    exact (ih _).trans (relax_le d e.src e.dst (w e))

/-- `runRelaxFrom` is monotone in the starting distance map. -/
theorem runRelaxFrom_mono {V : Type*} [DecidableEq V] {G : Digraph V} (w : DirEdge G → ℝ)
    {d₁ d₂ : V → WithTop ℝ} (hle : d₁ ≤ d₂) (σ : List (DirEdge G)) :
    runRelaxFrom w d₁ σ ≤ runRelaxFrom w d₂ σ := by
  induction σ generalizing d₁ d₂ with
  | nil => exact hle
  | cons e σ ih =>
    exact ih (relax_mono hle e.src e.dst (w e))

/-- Appending two relaxation sequences composes `runRelaxFrom`. -/
@[simp]
theorem runRelaxFrom_append {V : Type*} [DecidableEq V] {G : Digraph V} (w : DirEdge G → ℝ)
    (d : V → WithTop ℝ) (σ₁ σ₂ : List (DirEdge G)) :
    runRelaxFrom w d (σ₁ ++ σ₂) = runRelaxFrom w (runRelaxFrom w d σ₁) σ₂ := by
  simp [runRelaxFrom, List.foldl_append]

/-- Running the empty relaxation sequence leaves distances unchanged. -/
@[simp]
theorem runRelaxFrom_nil {V : Type*} [DecidableEq V] {G : Digraph V} (w : DirEdge G → ℝ)
    (d : V → WithTop ℝ) : runRelaxFrom w d [] = d := by rfl

/-- Running a `cons` relaxation sequence relaxes the head edge first. -/
@[simp]
theorem runRelaxFrom_cons {V : Type*} [DecidableEq V] {G : Digraph V} (w : DirEdge G → ℝ)
    (d : V → WithTop ℝ) (e : DirEdge G) (σ : List (DirEdge G)) :
    runRelaxFrom w d (e :: σ) = runRelaxFrom w (relax d e.src e.dst (w e)) σ := by rfl

/-- `runRelax` unfolds to `runRelaxFrom` starting at `init s`. -/
theorem runRelax_eq_runRelaxFrom {V : Type*} [DecidableEq V] {G : Digraph V} (s : V)
    (w : DirEdge G → ℝ) (σ : List (DirEdge G)) :
    runRelax s w σ = runRelaxFrom w (init s) σ := by rfl

/-- Running the empty relaxation sequence from `s` gives `init s`. -/
@[simp]
theorem runRelax_nil {V : Type*} [DecidableEq V] {G : Digraph V} (s : V) (w : DirEdge G → ℝ) :
    runRelax s w [] = init s := by rfl

/-- Appending a single edge to `runRelax` applies one `relax` step. -/
theorem runRelax_append_singleton {V : Type*} [DecidableEq V] {G : Digraph V} (s : V)
    (w : DirEdge G → ℝ) (σ : List (DirEdge G)) (e : DirEdge G) :
    runRelax s w (σ ++ [e]) = relax (runRelax s w σ) e.src e.dst (w e) := by
  rw [runRelax_eq_runRelaxFrom, runRelaxFrom_append, runRelaxFrom_cons, runRelaxFrom_nil]
  rfl

/-- Every finite tentative distance produced by `runRelax` is the weight of a walk from `s`. -/
theorem exists_walk_of_runRelax_eq {V : Type*} [DecidableEq V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (σ : List (DirEdge G)) :
    ∀ {v : V} {x : ℝ}, runRelax s w σ v = x → ∃ p : DirWalk G s v, p.weight w = x := by
  have hsound : ∀ (d : V → WithTop ℝ),
      (∀ v (x : ℝ), d v = x → ∃ p : DirWalk G s v, p.weight w = x) →
      ∀ (τ : List (DirEdge G)) v (x : ℝ),
        runRelaxFrom w d τ v = x → ∃ p : DirWalk G s v, p.weight w = x := by
    intro d hd τ
    induction τ generalizing d with
    | nil => exact hd
    | cons e τ ih =>
      refine ih (relax d e.src e.dst (w e)) ?_
      intro v x hv
      rcases eq_or_ne v e.dst with rfl | hne
      · rw [relax_apply_self] at hv
        rcases min_cases (d e.dst) (d e.src + (w e : WithTop ℝ)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact hd e.dst x (hmin ▸ hv)
        · rw [hmin] at hv
          cases hu : d e.src with
          | top => simp [hu] at hv
          | coe a =>
            rw [hu, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv
            obtain ⟨p, hp⟩ := hd e.src a hu
            exact ⟨p.snoc e.adj, by rw [DirWalk.weight_snoc, hp, hv]⟩
      · rw [relax_apply_ne _ _ hne] at hv
        exact hd v x hv
  refine hsound (init s) ?_ σ
  intro v x hv
  rcases eq_or_ne v s with rfl | hne
  · rw [init_self] at hv
    exact ⟨.nil, by simpa [DirWalk.weight] using (WithTop.coe_eq_zero.1 hv.symm).symm⟩
  · simp [init, hne] at hv

/-- Tentative distances after any relaxation sequence never go below `shortestDist`. -/
theorem shortestDist_le_runRelax {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V}
    {s : V} {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) (σ : List (DirEdge G)) (v : V) :
    shortestDist G s w v ≤ runRelax s w σ v := by
  cases hv : runRelax s w σ v with
  | top => exact le_top
  | coe x =>
    obtain ⟨p, hp⟩ := exists_walk_of_runRelax_eq σ hv
    rw [← hp]
    exact shortestDist_le_walkWeight hneg p

/-- A relaxation sequence `σ` is correct on `(G, s, w)` if every vertex ends with its exact
shortest-path distance. -/
def IsCorrect {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (w : DirEdge G → ℝ) (σ : List (DirEdge G)) : Prop :=
  ∀ v, runRelax s w σ v = shortestDist G s w v

/-- Characterization of `IsCorrect`. -/
theorem isCorrect_iff {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} {σ : List (DirEdge G)} :
    IsCorrect G s w σ ↔ ∀ v, runRelax s w σ v = shortestDist G s w v :=
  Iff.rfl

/-- Applying `IsCorrect` at a vertex `v`. -/
theorem IsCorrect.apply {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} {σ : List (DirEdge G)} (h : IsCorrect G s w σ) (v : V) :
    runRelax s w σ v = shortestDist G s w v :=
  h v

/-- A relaxation sequence is universally correct on `(G, s)` if it is correct for every
no-negative-cycle real edge weighting. -/
def IsCorrectOnAll {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (σ : List (DirEdge G)) : Prop :=
  ∀ w : ValidWeight G s, IsCorrect G s w.1 σ

/-- Characterization of `IsCorrectOnAll`. -/
theorem isCorrectOnAll_iff {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V} {s : V}
    {σ : List (DirEdge G)} :
    IsCorrectOnAll G s σ ↔ ∀ w : ValidWeight G s, IsCorrect G s w.1 σ :=
  Iff.rfl

/-- A relaxation sequence is correct on all `{0, 1}` edge weightings. -/
def IsCorrectOnZeroOne {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (σ : List (DirEdge G)) : Prop :=
  ∀ w : DirEdge G → ℝ, (∀ e, w e = 0 ∨ w e = 1) → IsCorrect G s w σ

/-- Characterization of `IsCorrectOnZeroOne`. -/
theorem isCorrectOnZeroOne_iff {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V} {s : V}
    {σ : List (DirEdge G)} :
    IsCorrectOnZeroOne G s σ ↔ ∀ w : DirEdge G → ℝ, (∀ e, w e = 0 ∨ w e = 1) → IsCorrect G s w σ :=
  Iff.rfl

/-- The class `Σ_G` of relaxation sequences guaranteed to compute correct distances on all valid
edge weightings (Definition 1). -/
abbrev ValidRelaxSeq {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V) : Type _ :=
  { σ : List (DirEdge G) // IsCorrectOnAll G s σ }

/-- Correctness is preserved by appending more relaxation steps. -/
theorem IsCorrect.append_right {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) {σ₁ : List (DirEdge G)}
    (h : IsCorrect G s w σ₁) (σ₂ : List (DirEdge G)) :
    IsCorrect G s w (σ₁ ++ σ₂) := by
  intro v
  apply le_antisymm
  · rw [runRelax, runRelaxFrom_append]
    exact (runRelaxFrom_le w _ σ₂ v).trans (h v).le
  · exact shortestDist_le_runRelax hneg (σ₁ ++ σ₂) v

/-- Once a prefix of `σ` is correct, every longer prefix is also correct. -/
theorem IsCorrect.take_mono {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V} {s : V}
    {w : DirEdge G → ℝ} (hneg : NoNegCycle G s w) {σ : List (DirEdge G)} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsCorrect G s w (σ.take k₁)) :
    IsCorrect G s w (σ.take k₂) := by
  have heq : σ.take k₂ = σ.take k₁ ++ (σ.drop k₁).take (k₂ - k₁) := by
    have := List.take_add (l := σ) (i := k₁) (j := k₂ - k₁)
    rwa [Nat.add_sub_of_le hk] at this
  rw [heq]
  exact h.append_right hneg _

/-- The reduced cost of a relaxation sequence `σ` on weighting `w`: the smallest prefix length
`k ≤ σ.length` at which all tentative distances are already correct (or `σ.length` if `σ` is
not correct). -/
noncomputable def reducedCost {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (σ : List (DirEdge G)) (w : DirEdge G → ℝ) : ℕ := by
  classical
  exact if h : ∃ k ≤ σ.length, IsCorrect G s w (σ.take k) then Nat.find h else σ.length

/-- The reduced cost never exceeds the length of `σ`. -/
theorem reducedCost_le_length {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (σ : List (DirEdge G)) (w : DirEdge G → ℝ) :
    reducedCost G s σ w ≤ σ.length := by
  classical
  unfold reducedCost
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- If `σ` is correct on `w`, then `σ.take (reducedCost G s σ w)` is already correct. -/
theorem isCorrect_take_reducedCost {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V} {s : V}
    {σ : List (DirEdge G)} {w : DirEdge G → ℝ} (h : IsCorrect G s w σ) :
    IsCorrect G s w (σ.take (reducedCost G s σ w)) := by
  classical
  have hex : ∃ k ≤ σ.length, IsCorrect G s w (σ.take k) :=
    ⟨σ.length, le_rfl, by simpa using h⟩
  unfold reducedCost
  rw [dite_eq_left hex]
  exact (Nat.find_spec hex).2

/-- `reducedCost G s σ w ≤ k` whenever `k ≤ σ.length` and `σ.take k` is correct. -/
theorem reducedCost_le_of_isCorrect_take {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} {s : V} {σ : List (DirEdge G)} {w : DirEdge G → ℝ} {k : ℕ}
    (hk : k ≤ σ.length) (h : IsCorrect G s w (σ.take k)) :
    reducedCost G s σ w ≤ k := by
  classical
  have hex : ∃ j ≤ σ.length, IsCorrect G s w (σ.take j) := ⟨k, hk, h⟩
  unfold reducedCost
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨hk, h⟩

/-- If `σ₁` is already correct on `w`, appending `σ₂` does not increase reduced cost beyond
`σ₁.length`. -/
theorem reducedCost_append_le_left {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} {s : V} {σ₁ σ₂ : List (DirEdge G)} {w : DirEdge G → ℝ}
    (h : IsCorrect G s w σ₁) :
    reducedCost G s (σ₁ ++ σ₂) w ≤ σ₁.length := by
  refine reducedCost_le_of_isCorrect_take (by simp) ?_
  simpa using h

/-- Congruence of `reducedCost`: if two weightings have identical correctness on every prefix
of `σ`, they have the same reduced cost on `σ`. -/
theorem reducedCost_congr {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V} {s : V}
    {σ : List (DirEdge G)} {w₁ w₂ : DirEdge G → ℝ}
    (hiff : ∀ k ≤ σ.length, IsCorrect G s w₁ (σ.take k) ↔ IsCorrect G s w₂ (σ.take k)) :
    reducedCost G s σ w₁ = reducedCost G s σ w₂ := by
  classical
  have hiff' : ∀ k, (k ≤ σ.length ∧ IsCorrect G s w₁ (σ.take k)) ↔
      (k ≤ σ.length ∧ IsCorrect G s w₂ (σ.take k)) := fun k ↦
    ⟨fun ⟨hk, hc⟩ ↦ ⟨hk, (hiff k hk).1 hc⟩, fun ⟨hk, hc⟩ ↦ ⟨hk, (hiff k hk).2 hc⟩⟩
  unfold reducedCost
  by_cases h₁ : ∃ k ≤ σ.length, IsCorrect G s w₁ (σ.take k)
  · have h₂ : ∃ k ≤ σ.length, IsCorrect G s w₂ (σ.take k) :=
      let ⟨k, hk, hc⟩ := h₁; ⟨k, hk, (hiff k hk).1 hc⟩
    rw [dite_eq_left h₁, dite_eq_left h₂]
    exact le_antisymm
      (Nat.find_min' h₁ ((hiff' _).2 (Nat.find_spec h₂)))
      (Nat.find_min' h₂ ((hiff' _).1 (Nat.find_spec h₁)))
  · have h₂ : ¬ ∃ k ≤ σ.length, IsCorrect G s w₂ (σ.take k) := by
      rintro ⟨k, hk, hc⟩; exact h₁ ⟨k, hk, (hiff k hk).2 hc⟩
    rw [dite_eq_right h₁, dite_eq_right h₂]

/-! ### Round-Robin Bellman–Ford Relaxation Sequence -/

/-- A round-robin non-adaptive Bellman–Ford relaxation sequence on `G`: `|V| - 1` rounds, each
relaxing every directed edge of `G` once. -/
noncomputable def bellmanFordSeq {V : Type*} [Finite V] (G : Digraph V) : List (DirEdge G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact (List.replicate (Nat.card V - 1) (Finset.univ : Finset (DirEdge G)).toList).flatten

/-- The length of `bellmanFordSeq G` is `(Nat.card V - 1) * edgeCount G`. -/
theorem length_bellmanFordSeq {V : Type*} [Finite V] (G : Digraph V) :
    (bellmanFordSeq G).length = (Nat.card V - 1) * edgeCount G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  simp only [bellmanFordSeq, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, Finset.length_toList, Finset.card_univ, edgeCount_eq_card]

/-- Relaxing a list containing edge `e` lowers `d e.dst` to at most `d e.src + w e`. -/
private theorem runRelaxFrom_le_add_of_mem {V : Type*} [DecidableEq V] {G : Digraph V}
    (w : DirEdge G → ℝ) {τ : List (DirEdge G)} {e : DirEdge G} (he : e ∈ τ)
    (d : V → WithTop ℝ) :
    runRelaxFrom w d τ e.dst ≤ d e.src + (w e : WithTop ℝ) := by
  induction τ generalizing d with
  | nil => simp at he
  | cons a τ ih =>
    simp only [runRelaxFrom, List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | hmem
    · exact (runRelaxFrom_le w _ τ e.dst).trans (relax_apply_le d e.src e.dst (w e))
    · exact (ih hmem (relax d a.src a.dst (w a))).trans
        (add_le_add (relax_le d a.src a.dst (w a) e.src) le_rfl)

/-- After `k` full rounds of relaxing all edges from `init s`, every walk of length `≤ k`
from `s` to `v` upper-bounds the estimate at `v`. -/
private theorem runRelaxFrom_rounds_le_walkWeight {V : Type*} [DecidableEq V]
    {G : Digraph V} {s : V} (w : DirEdge G → ℝ) (round : List (DirEdge G))
    (hround : ∀ e : DirEdge G, e ∈ round) :
    ∀ (k : ℕ) {v : V} (p : DirWalk G s v), p.length ≤ k →
      runRelax s w (List.replicate k round).flatten v ≤ p.weight w := by
  intro k
  induction k with
  | zero =>
    intro v p hp
    cases p with
    | nil => simp [runRelax, runRelaxFrom, init_self, DirWalk.weight]
    | cons _ _ => simp [DirWalk.length] at hp
  | succ k ih =>
    intro v p hp
    cases p with
    | nil =>
      rw [DirWalk.weight, WithTop.coe_zero, ← init_self (W := ℝ) s]
      exact runRelaxFrom_le w (init s) _ s
    | cons h₀ p₀ =>
      have hlast : ∀ {a b : V} (q : DirWalk G a b), 0 < q.length →
          ∃ (u : V) (q' : DirWalk G a u) (h : G.Adj u b),
            q.length = q'.length + 1 ∧ q.weight w = q'.weight w + w ⟨u, b, h⟩ := by
        intro a b q
        induction q with
        | nil => intro h; simp [DirWalk.length] at h
        | @cons a₁ a₂ b₁ h₁ q₁ ihq =>
          intro _
          cases q₁ with
          | nil =>
            exact ⟨a₁, .nil, h₁, rfl, by simp [DirWalk.weight]⟩
          | cons h₂ q₂ =>
            obtain ⟨u, q', hu, hlen, hwt⟩ := ihq (by simp [DirWalk.length])
            refine ⟨u, .cons h₁ q', hu, ?_, ?_⟩
            · simp only [DirWalk.length] at hlen ⊢; omega
            · simp only [DirWalk.weight] at hwt ⊢; linarith
      obtain ⟨u, q', hu, hlen, hwt⟩ := hlast (.cons h₀ p₀) (by simp [DirWalk.length])
      have hflat : (List.replicate (k + 1) round).flatten =
          (List.replicate k round).flatten ++ round := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [runRelax, hflat, runRelaxFrom_append, hwt, WithTop.coe_add]
      have hstep := runRelaxFrom_le_add_of_mem w (hround ⟨u, v, hu⟩)
        (runRelaxFrom w (init s) (List.replicate k round).flatten)
      exact hstep.trans (add_le_add (ih q' (by omega)) le_rfl)

/-- `bellmanFordSeq G` is guaranteed to compute exact shortest-path distances for every
no-negative-cycle edge weighting. -/
theorem bellmanFordSeq_isCorrectOnAll {V : Type*} [Finite V] [DecidableEq V]
    (G : Digraph V) (s : V) : IsCorrectOnAll G s (bellmanFordSeq G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro w v
  apply le_antisymm
  · rcases (isShortestDist_shortestDist w.2 v).1 with htop | ⟨p, hp⟩
    · rw [htop]; exact le_top
    · obtain ⟨q, hqnd, hqw⟩ := exists_nodup_walk_le w.2 p
      have hlen : q.length ≤ Nat.card V - 1 := by
        rw [Nat.card_eq_fintype_card]
        have := q.length_lt_card_of_nodup hqnd
        omega
      have hround : ∀ e : DirEdge G, e ∈ (Finset.univ : Finset (DirEdge G)).toList := by
        intro e; simp
      have hle := runRelaxFrom_rounds_le_walkWeight w.1
        (Finset.univ : Finset (DirEdge G)).toList hround (Nat.card V - 1) q hlen
      exact hle.trans ((WithTop.coe_le_coe.2 hqw).trans hp.le)
  · exact shortestDist_le_runRelax w.2 (bellmanFordSeq G) v

/-- Appending `bellmanFordSeq G` after any sequence `σ` yields a universally correct relaxation
sequence. -/
theorem append_bellmanFordSeq_isCorrectOnAll {V : Type*} [Finite V] [DecidableEq V]
    (G : Digraph V) (s : V) (σ : List (DirEdge G)) :
    IsCorrectOnAll G s (σ ++ bellmanFordSeq G) := by
  intro w v
  apply le_antisymm
  · rw [runRelax, runRelaxFrom_append]
    have hmono := runRelaxFrom_mono w.1 (runRelaxFrom_le w.1 (init s) σ) (bellmanFordSeq G) v
    exact hmono.trans (bellmanFordSeq_isCorrectOnAll G s w v).le
  · exact shortestDist_le_runRelax w.2 (σ ++ bellmanFordSeq G) v

end Papers.arxiv_2305_09230
