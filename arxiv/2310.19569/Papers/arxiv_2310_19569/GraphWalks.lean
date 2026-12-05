/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Data.Finsupp.Basic

/-!
# Weighted Directed Multigraphs, Shortest-Walk Distance, and Walk Decomposition

Develops directed multigraphs with positive integer edge weights (`WeightedDirectedGraph`),
unweighted and undirected specializations (`IsUnweighted`, `IsUndirected`), unindexed walks
(`Walk`), paths (`Walk.IsPath`), simple directed cycles (`Walk.IsCycle`, `cycles`), shortest-walk
distance (`edist`, `dist`) and strong connectivity (`IsStronglyConnected`), integer `1`-chains and
first homology (`Chain1`, `Walk.toChain`, `chainWeight`, `homology1`), and the cycle-erasure and
support-chain walkability engine (`IsWalkablePair`, `exists_walkablePair_of_walk`,
`isWalkablePair_iff_exists_support_chain`).

## Main declarations

- `WeightedDirectedGraph`, `WeightedDirectedGraph.edgeWeight`,
  `WeightedDirectedGraph.IsUnweighted`, `WeightedDirectedGraph.IsUndirected`
- `WeightedDirectedGraph.Walk`, `WeightedDirectedGraph.Walk.IsPath`,
  `WeightedDirectedGraph.Walk.IsCycle`, `WeightedDirectedGraph.cycles`,
  `WeightedDirectedGraph.finite_setOf_isPath`, `WeightedDirectedGraph.finite_cycles`
- `WeightedDirectedGraph.edist`, `WeightedDirectedGraph.IsStronglyConnected`,
  `WeightedDirectedGraph.dist`, `WeightedDirectedGraph.edist_triangle`,
  `WeightedDirectedGraph.exists_isPath_of_edist_eq_coe`,
  `WeightedDirectedGraph.IsUndirected.edist_comm`
- `WeightedDirectedGraph.Chain1`, `WeightedDirectedGraph.Walk.toChain`,
  `WeightedDirectedGraph.chainWeight`, `WeightedDirectedGraph.homology1`
- `WeightedDirectedGraph.IsWalkablePair`, `WeightedDirectedGraph.exists_walkablePair_of_walk`,
  `WeightedDirectedGraph.isWalkablePair_iff_exists_support_chain`,
  `WeightedDirectedGraph.IsWalkablePair.of_support_eq`,
  `WeightedDirectedGraph.IsWalkablePair.of_support_subset_of_forall_subset`

## Source correspondence

- `bound_v12.tex` (`\label{section:pre}`) Section 3.1, Definition 3.1(1)–(6) (lines 359–435).
- `bound_v12.tex` Section 3.2, walkability and `\label{lem:bunkai}`(1)–(2) (lines 534–559).
-/

@[expose] public section

namespace Papers.arxiv_2310_19569

open scoped BigOperators

/-- A directed weighted multigraph `Γ = (V_Γ, E_Γ, s_Γ, t_Γ, w_Γ)` which may have loops and
multiple edges, equipped with positive integer edge weights `w_Γ : E → ℕ+`. -/
@[ext]
structure WeightedDirectedGraph (V E : Type*) extends DirectedMultigraph V E where
  /-- Positive integer weight `w_Γ(e) ∈ ℤ_{>0}` (`ℕ+`) of each directed edge `e`. -/
  weight : E → ℕ+

namespace WeightedDirectedGraph

/-! ### Edge Weights, Unweighted Graphs, and Undirected Graphs -/

section Basic
variable {V E : Type*}

/-- Natural-number weight `w_Γ(e) > 0` of a directed edge `e`. -/
def edgeWeight (G : WeightedDirectedGraph V E) (e : E) : ℕ := (G.weight e : ℕ)
theorem edgeWeight_def (G : WeightedDirectedGraph V E) (e : E) :
    G.edgeWeight e = (G.weight e : ℕ) := rfl
@[simp] theorem edgeWeight_pos (G : WeightedDirectedGraph V E) (e : E) : 0 < G.edgeWeight e :=
  (G.weight e).pos
@[simp] theorem edgeWeight_ne_zero (G : WeightedDirectedGraph V E) (e : E) : G.edgeWeight e ≠ 0 :=
  (G.edgeWeight_pos e).ne'

/-- A weighted directed graph is unweighted if every edge has weight `1`. -/
def IsUnweighted (G : WeightedDirectedGraph V E) : Prop := ∀ e : E, G.weight e = 1
theorem isUnweighted_def (G : WeightedDirectedGraph V E) :
    G.IsUnweighted ↔ ∀ e : E, G.weight e = 1 := Iff.rfl
@[simp, grind =] theorem isUnweighted_iff (G : WeightedDirectedGraph V E) :
    G.IsUnweighted ↔ ∀ e : E, G.weight e = 1 := Iff.rfl

/-- Every edge of an unweighted graph has natural-number weight `1`. -/
theorem IsUnweighted.edgeWeight_eq_one {G : WeightedDirectedGraph V E} (hG : G.IsUnweighted)
    (e : E) : G.edgeWeight e = 1 := by rw [edgeWeight, (G.isUnweighted_iff.mp hG) e]; rfl

/-- A weighted directed graph is undirected when there exists an edge involution reversing sources
and targets and preserving weights. -/
def IsUndirected (G : WeightedDirectedGraph V E) : Prop :=
  ∃ inv : E → E, Function.Involutive inv ∧ (∀ e, G.src (inv e) = G.tgt e) ∧
    (∀ e, G.tgt (inv e) = G.src e) ∧ ∀ e, G.weight (inv e) = G.weight e

theorem isUndirected_def (G : WeightedDirectedGraph V E) :
    G.IsUndirected ↔ ∃ inv : E → E, Function.Involutive inv ∧ (∀ e, G.src (inv e) = G.tgt e) ∧
      (∀ e, G.tgt (inv e) = G.src e) ∧ ∀ e, G.weight (inv e) = G.weight e := Iff.rfl
@[simp, grind =] theorem isUndirected_iff (G : WeightedDirectedGraph V E) :
    G.IsUndirected ↔ ∃ inv : E → E, Function.Involutive inv ∧ (∀ e, G.src (inv e) = G.tgt e) ∧
      (∀ e, G.tgt (inv e) = G.src e) ∧ ∀ e, G.weight (inv e) = G.weight e := Iff.rfl
end Basic

/-! ### Walks, Paths, and Cycles -/

/-- A directed walk `p` in `G`, specified by its starting vertex `start` and traversed edge list
`edges = [e₁, ..., e_ℓ]` satisfying consecutive compatibility `t(e_i) = s(e_{i+1})` and initial
source agreement `s(e₁) = start`. When `edges = []`, this is the trivial walk `∅_{start}`. -/
@[ext]
structure Walk {V E : Type*} (G : WeightedDirectedGraph V E) where
  /-- Starting vertex `s(p)` of the walk. -/
  start : V
  /-- Sequence of directed edges `e₁, ..., e_ℓ` traversed by the walk. -/
  edges : List E
  /-- Consecutive edge compatibility `t(e_i) = s(e_{i+1})` and initial source `s(e₁) = start`. -/
  valid : List.IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) edges ∧
    ∀ e₁, edges.head? = some e₁ → G.src e₁ = start

namespace Walk

section WalkAPI
variable {V E : Type*} {G : WeightedDirectedGraph V E}

/-- Source vertex `s(p)` of a walk `p`. -/
def src (p : G.Walk) : V := p.start
/-- Target vertex `t(p)` of a walk `p`, equal to `start` on `[]` and `t(e_ℓ)` otherwise. -/
def tgt (p : G.Walk) : V := p.edges.getLast?.elim p.start G.tgt
/-- Combinatorial length `ℓ` (number of edges) of a walk `p`. -/
def length (p : G.Walk) : ℕ := p.edges.length
/-- Total edge weight `w(p) = ∑_{i=1}^ℓ w(e_i)` of a walk `p`. -/
def weight (p : G.Walk) : ℕ := (p.edges.map G.edgeWeight).sum
/-- Ordered list `[s(p), t(e₁), ..., t(e_ℓ)]` of vertices visited along `p`. -/
def vertexList (p : G.Walk) : List V := p.start :: p.edges.map G.tgt
/-- Vertex support `supp(p) ⊆ V` of a walk `p`. -/
def support (p : G.Walk) : Set V := {x | x ∈ p.vertexList}

theorem src_def (p : G.Walk) : p.src = p.start := rfl
theorem tgt_def (p : G.Walk) : p.tgt = p.edges.getLast?.elim p.start G.tgt := rfl
theorem length_def (p : G.Walk) : p.length = p.edges.length := rfl
theorem weight_def (p : G.Walk) : p.weight = (p.edges.map G.edgeWeight).sum := rfl
theorem vertexList_def (p : G.Walk) : p.vertexList = p.start :: p.edges.map G.tgt := rfl
theorem support_def (p : G.Walk) : p.support = {x | x ∈ p.vertexList} := rfl

@[simp, grind =] theorem mem_support_iff (p : G.Walk) (x : V) :
    x ∈ p.support ↔ x ∈ p.vertexList := Iff.rfl
@[simp] theorem length_vertexList (p : G.Walk) : p.vertexList.length = p.length + 1 := by
  simp [vertexList, length]

/-- Trivial walk `∅_v` of length `0` at vertex `v`. -/
def nil (G : WeightedDirectedGraph V E) (v : V) : G.Walk := ⟨v, [], List.isChain_nil, by simp⟩
/-- Walk of length `1` traversing a single directed edge `e`. -/
def single (G : WeightedDirectedGraph V E) (e : E) : G.Walk :=
  ⟨G.src e, [e], List.isChain_singleton e, by simp⟩

/-- Prepend a compatible edge `e` (`G.tgt e = p.src`) to the front of a walk `p`. -/
def cons (e : E) (p : G.Walk) (h : G.tgt e = p.src) : G.Walk :=
  ⟨G.src e, e :: p.edges,
    List.isChain_cons.mpr ⟨fun e₂ he₂ ↦ h.trans (p.valid.2 e₂ he₂).symm, p.valid.1⟩,
    fun _ he₁ ↦ by simp only [List.head?_cons, Option.some.injEq] at he₁; subst he₁; rfl⟩

/-- Concatenate two compatible walks `p` and `q` satisfying `p.tgt = q.src`. -/
def append (p q : G.Walk) (h : p.tgt = q.src) : G.Walk where
  start := p.start
  edges := p.edges ++ q.edges
  valid := by
    refine ⟨p.valid.1.append q.valid.1 fun x hx y hy ↦ ?_, fun e₁ he₁ ↦ ?_⟩
    · rw [Option.mem_def] at hx hy
      exact (by simp [tgt, hx] : p.tgt = G.tgt x).symm.trans (h.trans (q.valid.2 y hy).symm)
    · cases hp : p.edges with
      | nil =>
        rw [hp, List.nil_append] at he₁
        exact (q.valid.2 e₁ he₁).trans (by simpa [tgt, src, hp] using h.symm)
      | cons a as =>
        rw [hp, List.cons_append, List.head?_cons, Option.some.injEq] at he₁
        exact he₁ ▸ p.valid.2 a (by simp [hp])

section NilSingleSimp
variable (G : WeightedDirectedGraph V E)
@[simp] theorem nil_start (v : V) : (nil G v).start = v := rfl
@[simp] theorem nil_edges (v : V) : (nil G v).edges = [] := rfl
@[simp] theorem nil_src (v : V) : (nil G v).src = v := rfl
@[simp] theorem nil_tgt (v : V) : (nil G v).tgt = v := rfl
@[simp] theorem nil_weight (v : V) : (nil G v).weight = 0 := rfl
@[simp] theorem nil_length (v : V) : (nil G v).length = 0 := rfl
@[simp] theorem nil_vertexList (v : V) : (nil G v).vertexList = [v] := rfl
@[simp] theorem nil_support (v : V) : (nil G v).support = {v} := by
  ext x; simp [support, vertexList]
@[simp] theorem single_start (e : E) : (single G e).start = G.src e := rfl
@[simp] theorem single_edges (e : E) : (single G e).edges = [e] := rfl
@[simp] theorem single_src (e : E) : (single G e).src = G.src e := rfl
@[simp] theorem single_tgt (e : E) : (single G e).tgt = G.tgt e := rfl
@[simp] theorem single_weight (e : E) : (single G e).weight = G.edgeWeight e := by
  simp [weight, single]
@[simp] theorem single_length (e : E) : (single G e).length = 1 := rfl
@[simp] theorem single_vertexList (e : E) : (single G e).vertexList = [G.src e, G.tgt e] := rfl
end NilSingleSimp

@[simp] theorem cons_start (e : E) (p : G.Walk) (h) : (cons e p h).start = G.src e := rfl
@[simp] theorem cons_edges (e : E) (p : G.Walk) (h) : (cons e p h).edges = e :: p.edges := rfl
@[simp] theorem cons_src (e : E) (p : G.Walk) (h) : (cons e p h).src = G.src e := rfl
@[simp] theorem cons_tgt (e : E) (p : G.Walk) (h) : (cons e p h).tgt = p.tgt := by
  cases hp : p.edges with
  | nil => simpa [tgt, cons, src, hp] using h
  | cons a as => simp [tgt, cons, hp, List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]
@[simp] theorem cons_length (e : E) (p : G.Walk) (h) : (cons e p h).length = p.length + 1 := rfl
@[simp] theorem cons_weight (e : E) (p : G.Walk) (h) :
    (cons e p h).weight = G.edgeWeight e + p.weight := by simp [weight, cons]
@[simp] theorem cons_vertexList (e : E) (p : G.Walk) (h) :
    (cons e p h).vertexList = G.src e :: p.vertexList := by simp [vertexList, cons, h, src]
@[simp] theorem cons_support (e : E) (p : G.Walk) (h) :
    (cons e p h).support = insert (G.src e) p.support := by ext x; simp [support]

@[simp] theorem src_mem_vertexList (p : G.Walk) : p.src ∈ p.vertexList := by simp [vertexList, src]
@[simp] theorem tgt_mem_vertexList (p : G.Walk) : p.tgt ∈ p.vertexList := by
  rw [vertexList, tgt]; cases p.edges with
  | nil => simp
  | cons e es =>
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil e es), Option.elim_some]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getLast_mem _))
theorem src_mem_support (p : G.Walk) : p.src ∈ p.support := p.src_mem_vertexList
theorem tgt_mem_support (p : G.Walk) : p.tgt ∈ p.support := p.tgt_mem_vertexList

@[simp] theorem append_start (p q : G.Walk) (h) : (p.append q h).start = p.start := rfl
@[simp] theorem append_edges (p q : G.Walk) (h) : (p.append q h).edges = p.edges ++ q.edges := rfl
@[simp] theorem append_src (p q : G.Walk) (h) : (p.append q h).src = p.src := rfl
@[simp] theorem append_tgt (p q : G.Walk) (h) : (p.append q h).tgt = q.tgt := by
  cases hq : q.edges with
  | nil => simpa [tgt, append, src, hq] using h
  | cons e es =>
    simp [tgt, append, hq, List.getLast?_append_of_ne_nil p.edges (List.cons_ne_nil e es),
      List.getLast?_eq_some_getLast (List.cons_ne_nil e es)]
@[simp] theorem append_weight (p q : G.Walk) (h) : (p.append q h).weight = p.weight + q.weight := by
  simp [weight, append, List.sum_append]
@[simp] theorem append_length (p q : G.Walk) (h) : (p.append q h).length = p.length + q.length := by
  simp [length, append]
@[simp] theorem append_vertexList (p q : G.Walk) (h) :
    (p.append q h).vertexList = p.vertexList ++ q.edges.map G.tgt := by simp [vertexList, append]
@[simp] theorem append_support (p q : G.Walk) (h) :
    (p.append q h).support = p.support ∪ q.support := by
  ext x; simp only [mem_support_iff, append_vertexList, List.mem_append, Set.mem_union]
  refine ⟨fun hx ↦ hx.elim Or.inl fun hxq ↦ Or.inr (List.mem_cons_of_mem _ hxq), fun hx ↦ ?_⟩
  rcases hx with hxp | hxq
  · exact Or.inl hxp
  · rcases List.mem_cons.mp hxq with rfl | hxq'
    · have hqs : q.start = p.tgt := h.symm; exact Or.inl (hqs ▸ p.tgt_mem_vertexList)
    · exact Or.inr hxq'
@[simp] theorem nil_append (q : G.Walk) : (nil G q.src).append q rfl = q :=
  Walk.ext rfl (List.nil_append _)
@[simp] theorem append_nil (p : G.Walk) : p.append (nil G p.tgt) rfl = p :=
  Walk.ext rfl (List.append_nil _)

/-- On an unweighted graph, walk weight equals combinatorial length. -/
theorem weight_eq_length_of_isUnweighted (hG : G.IsUnweighted) (p : G.Walk) :
    p.weight = p.length := by
  have hmap : p.edges.map G.edgeWeight = List.replicate p.edges.length 1 := by
    rw [← List.map_const']; exact List.map_congr_left fun e _ ↦ hG.edgeWeight_eq_one e
  rw [weight, hmap, List.sum_replicate, smul_eq_mul, mul_one, length]

@[simp] theorem weight_eq_zero_iff (p : G.Walk) : p.weight = 0 ↔ p.edges = [] := by
  cases hp : p.edges with
  | nil => simp [weight, hp]
  | cons e es =>
    simp only [weight, hp, List.map_cons, List.sum_cons, List.cons_ne_nil, iff_false]
    exact Nat.ne_of_gt (Nat.add_pos_left (G.edgeWeight_pos e) _)

theorem weight_pos_iff (p : G.Walk) : 0 < p.weight ↔ p.edges ≠ [] := by
  rw [Nat.pos_iff_ne_zero, Ne, weight_eq_zero_iff]

/-- Every walk of length `0` is the trivial walk at its source. -/
theorem eq_nil_of_length_eq_zero {p : G.Walk} (hp : p.length = 0) : p = nil G p.src :=
  Walk.ext rfl (List.eq_nil_of_length_eq_zero hp)

/-- Every walk's vertex list equals its edge-source list followed by `tgt`. -/
theorem vertexList_eq_map_src_concat (p : G.Walk) :
    p.vertexList = p.edges.map G.src ++ [p.tgt] := by
  rcases p with ⟨s, es, hchain, hhead⟩; induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hs : G.src e = s := hhead e rfl; subst hs
    cases es with
    | nil => rfl
    | cons e₂ es' =>
      have hh' : ∀ e₁, (e₂ :: es').head? = some e₁ → G.src e₁ = G.tgt e := fun e₁ hx ↦ by
        simp only [List.head?_cons, Option.some.injEq] at hx
        exact hx ▸ (List.isChain_cons_cons.mp hchain).1.symm
      simpa [vertexList, tgt, List.getLast?_eq_some_getLast (List.cons_ne_nil e₂ es')] using
        ih (G.tgt e) (List.isChain_cons_cons.mp hchain).2 hh'

theorem src_mem_support_of_mem_edges {p : G.Walk} {e : E} (he : e ∈ p.edges) :
    G.src e ∈ p.support := by
  rw [mem_support_iff, p.vertexList_eq_map_src_concat, List.mem_append]
  exact Or.inl (List.mem_map_of_mem he)

theorem tgt_mem_support_of_mem_edges {p : G.Walk} {e : E} (he : e ∈ p.edges) :
    G.tgt e ∈ p.support := List.mem_cons_of_mem _ (List.mem_map_of_mem he)

private def take (p : G.Walk) (n : ℕ) : G.Walk :=
  ⟨p.start, p.edges.take n, p.valid.1.take n, fun e₁ he₁ ↦ by
    cases n with
    | zero => simp at he₁
    | succ k => rw [List.head?_take, Option.ite_none_left_eq_some] at he₁; exact p.valid.2 e₁ he₁.2⟩

private def drop (p : G.Walk) (n : ℕ) : G.Walk :=
  ⟨(p.take n).tgt, p.edges.drop n, p.valid.1.drop n, fun e₁ he₁ ↦ by
    cases n with
    | zero => exact p.valid.2 e₁ he₁
    | succ k =>
      have htake_ne : p.edges.take (k + 1) ≠ [] := fun hnil ↦
        (List.take_eq_nil_iff.mp hnil).elim (by omega) (fun he ↦ by simp [he] at he₁)
      let e₀ := (p.edges.take (k + 1)).getLast htake_ne
      have hsplit : List.IsChain (fun a b ↦ G.tgt a = G.src b)
          (p.edges.take (k + 1) ++ p.edges.drop (k + 1)) := by
        simpa only [List.take_append_drop] using p.valid.1
      have hrel := (List.isChain_append.mp hsplit).2.2 e₀
        (List.getLast?_eq_some_getLast htake_ne) e₁ he₁
      exact hrel.symm.trans (by simp [tgt, take, List.getLast?_eq_some_getLast htake_ne, e₀])⟩

private theorem take_append_drop (p : G.Walk) (n : ℕ) : (p.take n).append (p.drop n) rfl = p :=
  Walk.ext rfl (List.take_append_drop n p.edges)
private theorem drop_tgt (p : G.Walk) (n : ℕ) : (p.drop n).tgt = p.tgt :=
  (append_tgt (p.take n) (p.drop n) rfl).symm.trans (congrArg Walk.tgt (p.take_append_drop n))
private theorem take_tgt_eq_getElem_vertexList (p : G.Walk) {n : ℕ}
    (hn : n < p.vertexList.length) : (p.take n).tgt = p.vertexList[n] := by
  cases n with
  | zero => rfl
  | succ k =>
    have hk : k < p.edges.length := by simpa [vertexList] using hn
    have hlast : (p.edges.take (k + 1)).getLast? = some p.edges[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.getLast?_concat]
    simp [tgt, take, vertexList, hlast]
private theorem take_take (p : G.Walk) {i j : ℕ} (hij : i ≤ j) : (p.take j).take i = p.take i :=
  Walk.ext rfl (by simp [take, List.take_take, Nat.min_eq_left hij])

/-- Push a walk forward along vertex and edge maps `(fV, fE)` intertwining `src` and `tgt`. -/
def map {V' E' : Type*} {G' : WeightedDirectedGraph V' E'} (fV : V → V') (fE : E → E')
    (hsrc : ∀ e, G'.src (fE e) = fV (G.src e)) (htgt : ∀ e, G'.tgt (fE e) = fV (G.tgt e))
    (p : G.Walk) : G'.Walk :=
  ⟨fV p.start, p.edges.map fE,
    List.isChain_map_of_isChain fE (fun _ _ h ↦ by rw [htgt, hsrc, h]) p.valid.1,
    fun _ he₁' ↦ by
      rw [List.head?_map, Option.map_eq_some_iff] at he₁'
      rcases he₁' with ⟨e₁, he₁, rfl⟩; rw [hsrc, p.valid.2 e₁ he₁]⟩

section WalkMap
variable {V' E' : Type*} {G' : WeightedDirectedGraph V' E'} (fV : V → V') (fE : E → E')
  (hsrc : ∀ e, G'.src (fE e) = fV (G.src e)) (htgt : ∀ e, G'.tgt (fE e) = fV (G.tgt e))
@[simp] theorem map_start (p : G.Walk) : (p.map fV fE hsrc htgt).start = fV p.start := rfl
@[simp] theorem map_edges (p : G.Walk) : (p.map fV fE hsrc htgt).edges = p.edges.map fE := rfl
@[simp] theorem map_src (p : G.Walk) : (p.map fV fE hsrc htgt).src = fV p.src := rfl
@[simp] theorem map_tgt (p : G.Walk) : (p.map fV fE hsrc htgt).tgt = fV p.tgt := by
  dsimp only [tgt, map]; cases p.edges with
  | nil => rfl
  | cons e es =>
    have hne : (e :: es).map fE ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast?_eq_some_getLast hne, List.getLast?_eq_some_getLast (List.cons_ne_nil e es),
      Option.elim_some, Option.elim_some, List.getLast_map hne, htgt]
@[simp] theorem map_length (p : G.Walk) : (p.map fV fE hsrc htgt).length = p.length := by
  simp [length, map]
@[simp] theorem map_vertexList (p : G.Walk) :
    (p.map fV fE hsrc htgt).vertexList = p.vertexList.map fV := by
  simp [vertexList, map, List.map_map, Function.comp_def, htgt]
@[simp] theorem map_support (p : G.Walk) : (p.map fV fE hsrc htgt).support = fV '' p.support := by
  ext x; simp [support]
@[simp] theorem map_nil (v : V) : (nil G v).map fV fE hsrc htgt = nil G' (fV v) := rfl
@[simp] theorem map_single (e : E) : (single G e).map fV fE hsrc htgt = single G' (fE e) :=
  Walk.ext (hsrc e).symm rfl
@[simp] theorem map_append (p q : G.Walk) (h : p.tgt = q.src) :
    (p.append q h).map fV fE hsrc htgt =
      (p.map fV fE hsrc htgt).append (q.map fV fE hsrc htgt) (by simp [h]) :=
  Walk.ext rfl List.map_append

/-- Pushing a walk along a weight-preserving morphism preserves total walk weight. -/
theorem map_weight (hw : ∀ e, G'.weight (fE e) = G.weight e) (p : G.Walk) :
    (p.map fV fE hsrc htgt).weight = p.weight := by
  have hew : G'.edgeWeight ∘ fE = G.edgeWeight := by ext e; simp [edgeWeight, hw e]
  simp [weight, map, List.map_map, hew]
end WalkMap

/-- A walk `p` is a path if its visited vertex sequence `s(p), t(e₁), ..., t(e_ℓ)` has no
repeated vertices (in particular, every walk of length `0` is a path). -/
def IsPath (p : G.Walk) : Prop := p.vertexList.Nodup
theorem isPath_def (p : G.Walk) : p.IsPath ↔ p.vertexList.Nodup := Iff.rfl
@[grind =] theorem isPath_iff (p : G.Walk) : p.IsPath ↔ p.vertexList.Nodup := Iff.rfl
@[simp] theorem isPath_nil (G : WeightedDirectedGraph V E) (v : V) : (nil G v).IsPath := by
  simp [IsPath, vertexList]

/-- A path with equal source and target is necessarily the trivial walk at its source. -/
theorem IsPath.eq_nil_of_src_eq_tgt {p : G.Walk} (hp : p.IsPath) (hst : p.src = p.tgt) :
    p = nil G p.src := by
  cases he : p.edges with
  | nil => exact Walk.ext rfl he
  | cons e es =>
    exfalso
    have hnodup : (p.start :: (e :: es).map G.tgt).Nodup := by
      simpa [IsPath, vertexList, he] using hp
    have hlast : p.tgt ∈ (e :: es).map G.tgt := by
      rw [tgt, he, List.getLast?_eq_some_getLast (List.cons_ne_nil e es), Option.elim_some]
      exact List.mem_map_of_mem (List.getLast_mem _)
    have hst' : p.start = p.tgt := hst
    exact (List.nodup_cons.mp hnodup).1 (hst'.symm ▸ hlast)

/-- On a finite vertex type, every path of length `ℓ` satisfies `ℓ + 1 ≤ |V|`. -/
theorem IsPath.length_add_one_le_card [Finite V] {p : G.Walk} (hp : p.IsPath) :
    p.length + 1 ≤ Nat.card V := by
  cases nonempty_fintype V; classical
  rw [← p.length_vertexList, ← List.toFinset_card_of_nodup hp, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

/-- A walk `p` is a directed cycle if it has positive length, `s(p) = t(p)`, and target vertices
`t(e₁), ..., t(e_ℓ)` are pairwise distinct. -/
def IsCycle (p : G.Walk) : Prop := p.edges ≠ [] ∧ p.src = p.tgt ∧ (p.edges.map G.tgt).Nodup
theorem isCycle_def (p : G.Walk) :
    p.IsCycle ↔ p.edges ≠ [] ∧ p.src = p.tgt ∧ (p.edges.map G.tgt).Nodup := Iff.rfl
@[grind =] theorem isCycle_iff (p : G.Walk) :
    p.IsCycle ↔ p.edges ≠ [] ∧ p.src = p.tgt ∧ (p.edges.map G.tgt).Nodup := Iff.rfl
@[simp] theorem not_isCycle_nil (G : WeightedDirectedGraph V E) (v : V) : ¬ (nil G v).IsCycle := by
  simp [IsCycle]

/-- Every cycle has strictly positive weight. -/
theorem IsCycle.weight_pos {p : G.Walk} (hp : p.IsCycle) : 0 < p.weight := p.weight_pos_iff.mpr hp.1
/-- Every cycle has strictly positive length. -/
theorem IsCycle.length_pos {p : G.Walk} (hp : p.IsCycle) : 0 < p.length :=
  List.length_pos_iff.mpr hp.1

/-- On a finite vertex type, every cycle has length at most `|V|`. -/
theorem IsCycle.length_le_card [Finite V] {p : G.Walk} (hp : p.IsCycle) :
    p.length ≤ Nat.card V := by
  cases nonempty_fintype V; classical
  have hlen : (p.edges.map G.tgt).length = p.length := by simp [length]
  rw [← hlen, ← List.toFinset_card_of_nodup hp.2.2, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _
end WalkAPI

end Walk

/-! ### Cycle Set, Finiteness, and Cycle-Erasure Reduction -/

section CyclesAndErasure
variable {V E : Type*}

/-- Set `Cyc_Γ` of directed cycles in `G`. -/
def cycles (G : WeightedDirectedGraph V E) : Set G.Walk := {p | p.IsCycle}
theorem cycles_def (G : WeightedDirectedGraph V E) : G.cycles = {p | p.IsCycle} := rfl
@[simp, grind =] theorem mem_cycles (G : WeightedDirectedGraph V E) (p : G.Walk) :
    p ∈ G.cycles ↔ p.IsCycle := Iff.rfl

private theorem finite_list_length_le [Finite E] (N : ℕ) :
    {l : List E | l.length ≤ N}.Finite := by
  induction N with
  | zero =>
    exact (Set.finite_singleton ([] : List E)).subset fun _ hl ↦
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
  | succ N ih =>
    have hp : (Set.univ ×ˢ {l : List E | l.length ≤ N} : Set (E × List E)).Finite :=
      Set.finite_univ.prod ih
    refine ((Set.finite_singleton []).union (hp.image fun q ↦ q.1 :: q.2)).subset fun l hl ↦ ?_
    cases l with
    | nil => exact Or.inl rfl
    | cons e es => exact Or.inr ⟨(e, es), ⟨trivial, Nat.le_of_succ_le_succ hl⟩, rfl⟩

/-- On a finite graph, there are only finitely many walks of bounded length. -/
theorem finite_setOf_length_le [Finite V] [Finite E] (G : WeightedDirectedGraph V E) (N : ℕ) :
    {p : G.Walk | p.length ≤ N}.Finite :=
  Set.Finite.of_finite_image (f := fun p : G.Walk ↦ (p.start, p.edges))
    ((Set.finite_univ.prod (finite_list_length_le N)).subset
      fun _ ⟨_, hp, hpeq⟩ ↦ hpeq ▸ ⟨trivial, hp⟩)
    fun _ _ _ _ hpq ↦ Walk.ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)

/-- On a finite graph, the set of paths is finite. -/
theorem finite_setOf_isPath [Finite V] [Finite E] (G : WeightedDirectedGraph V E) :
    {p : G.Walk | p.IsPath}.Finite :=
  (G.finite_setOf_length_le (Nat.card V)).subset fun _ hp ↦
    Nat.le_of_succ_le hp.length_add_one_le_card

/-- On a finite graph, the set `Cyc_Γ` of cycles is finite. -/
theorem finite_cycles [Finite V] [Finite E] (G : WeightedDirectedGraph V E) :
    G.cycles.Finite :=
  (G.finite_setOf_length_le (Nat.card V)).subset fun _ hp ↦ hp.length_le_card

private theorem not_nodup_iff_exists_lt_getElem_eq {α : Type*} (l : List α) :
    ¬ l.Nodup ↔ ∃ i j : ℕ, ∃ (_ : i < j) (hj : j < l.length),
      l[i]'(Nat.lt_trans ‹i < j› hj) = l[j] := by
  rw [List.nodup_iff_injective_get, Function.not_injective_iff]
  refine ⟨fun ⟨a, b, heq, hne⟩ ↦ ?_, fun ⟨i, j, hij, hj, heq⟩ ↦
    ⟨⟨i, Nat.lt_trans hij hj⟩, ⟨j, hj⟩, heq, Fin.ne_of_val_ne (Nat.ne_of_lt hij)⟩⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact ⟨a.1, b.1, hlt, b.2, heq⟩
  · exact ⟨b.1, a.1, hlt, a.2, heq.symm⟩

private theorem exists_cycle_erasure_step {G : WeightedDirectedGraph V E} {p : G.Walk}
    (hp : ¬ p.IsPath) :
    ∃ (p' c : G.Walk), p'.length < p.length ∧ p'.src = p.src ∧ p'.tgt = p.tgt ∧
      p'.support ⊆ p.support ∧ c.IsCycle ∧ c.support ⊆ p.support ∧
      List.Perm p.edges (p'.edges ++ c.edges) := by
  classical
  have hex_d : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, ∃ _ : i + d < p.vertexList.length,
      p.vertexList[i]'(by omega) = p.vertexList[i + d] := by
    obtain ⟨i, j, hij, hj, heq⟩ := (not_nodup_iff_exists_lt_getElem_eq p.vertexList).mp hp
    exact ⟨j - i, Nat.sub_pos_of_lt hij, i, by omega, by convert heq using 2; omega⟩
  let d := Nat.find hex_d; obtain ⟨hd_pos, i, hid, heq_id⟩ := Nat.find_spec hex_d
  have hd_min : ∀ d' < d, 0 < d' → ∀ i' : ℕ, ∀ _ : i' + d' < p.vertexList.length,
      p.vertexList[i']'(by omega) ≠ p.vertexList[i' + d'] :=
    fun d' hd' hd'_pos i' h' heq' ↦ Nat.find_min hex_d hd' ⟨hd'_pos, i', h', heq'⟩
  let j := i + d; have hj_lt_vl : j < p.vertexList.length := hid
  have hi_lt : i < p.vertexList.length := by omega
  have hij : i < j := by omega
  have hj_le : j ≤ p.edges.length := by
    have hvl := p.length_vertexList; rw [Walk.length] at hvl; omega
  let p₁ := p.take i; let c := (p.take j).drop i; let p₃ := p.drop j
  have hp₁_tgt : p₁.tgt = p.vertexList[i] := p.take_tgt_eq_getElem_vertexList hi_lt
  have htj_tgt : (p.take j).tgt = p.vertexList[j] := p.take_tgt_eq_getElem_vertexList hj_lt_vl
  have hc_src : c.src = p.vertexList[i] := by
    change ((p.take j).take i).tgt = p.vertexList[i]; rw [p.take_take hij.le, hp₁_tgt]
  have hc_tgt : c.tgt = p.vertexList[j] := by rw [Walk.drop_tgt, htj_tgt]
  have hp₃_src : p₃.src = p.vertexList[j] := htj_tgt
  let p' := p₁.append p₃ (by rw [hp₁_tgt, hp₃_src]; exact heq_id)
  have hdecomp₁ : p₁.append c (hp₁_tgt.trans hc_src.symm) = p.take j := Walk.ext rfl (by
    change p.edges.take i ++ (p.edges.take j).drop i = p.edges.take j
    have hti : p.edges.take i = (p.edges.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij.le]
    rw [hti, List.take_append_drop])
  have hdecomp : (p₁.append c (hp₁_tgt.trans hc_src.symm)).append p₃
      (by simp [hc_tgt, hp₃_src]) = p := Walk.ext rfl (by
    change (p₁.append c (hp₁_tgt.trans hc_src.symm)).edges ++ p₃.edges = p.edges
    rw [hdecomp₁]; exact List.take_append_drop j p.edges)
  have hc_edges : c.edges = (p.edges.take j).drop i := rfl
  have hc_len : c.edges.length = d := by
    rw [hc_edges, List.length_drop, List.length_take, Nat.min_eq_left hj_le]; omega
  have hc_nodup : (c.edges.map G.tgt).Nodup := by
    rw [List.nodup_iff_injective_get]; intro a b hab; by_contra hne
    have ha : a.1 < d := by simpa [hc_len] using a.2
    have hb : b.1 < d := by simpa [hc_len] using b.2
    have hval : ∀ k : ℕ, (hk : k < (c.edges.map G.tgt).length) →
        (c.edges.map G.tgt)[k] = p.vertexList[i + k + 1]'(by
          have : k < d := by simpa [hc_len] using hk
          omega) := fun _ _ ↦ by
      simp only [List.getElem_map, hc_edges, List.getElem_drop, List.getElem_take,
        Walk.vertexList, List.getElem_cons_succ]
    have hv_ab : p.vertexList[i + a.1 + 1]'(by omega) = p.vertexList[i + b.1 + 1]'(by omega) := by
      rw [← hval a.1 a.2, ← hval b.1 b.2]; exact hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hd_min (b.1 - a.1) (by omega) (by omega) (i + a.1 + 1) (by omega)
        (by convert hv_ab using 2; omega)
    · exact hd_min (a.1 - b.1) (by omega) (by omega) (i + b.1 + 1) (by omega)
        (by convert hv_ab.symm using 2; omega)
  have hc_cycle : c.IsCycle :=
    ⟨List.length_pos_iff.mp (hc_len ▸ hd_pos), hc_src.trans (heq_id.trans hc_tgt.symm), hc_nodup⟩
  have hsupp_all : (p₁.support ∪ c.support) ∪ p₃.support = p.support := by
    simpa only [Walk.append_support] using congrArg Walk.support hdecomp
  refine ⟨p', c, ?_, rfl, by simp [p', p₃, Walk.drop_tgt], ?_,
    hc_cycle, fun x hx ↦ hsupp_all ▸ Or.inl (Or.inr hx), ?_⟩
  · have hlen_eq := congrArg Walk.length hdecomp; have hc_lpos := hc_cycle.length_pos
    simp only [Walk.append_length, p'] at hlen_eq ⊢; omega
  · rw [← hsupp_all]; intro x hx; simp only [p', Walk.append_support, Set.mem_union] at hx ⊢; tauto
  · have hedges_eq : p.edges = (p₁.edges ++ c.edges) ++ p₃.edges := by
      simpa only [Walk.append_edges] using (congrArg Walk.edges hdecomp).symm
    rw [hedges_eq]; simp only [p', Walk.append_edges]
    exact (List.Perm.of_eq (List.append_assoc _ _ _)).trans
      ((List.Perm.append_left _ List.perm_append_comm).trans
        (List.Perm.of_eq (List.append_assoc _ _ _).symm))

/-- Every walk `p` admits a path `q` with the same endpoints and weight at most `p.weight`. -/
theorem exists_isPath_le_weight {G : WeightedDirectedGraph V E} (p : G.Walk) :
    ∃ q : G.Walk, q.IsPath ∧ q.src = p.src ∧ q.tgt = p.tgt ∧ q.weight ≤ p.weight := by
  classical
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hp : p.IsPath
    · exact ⟨p, hp, rfl, rfl, le_rfl⟩
    · obtain ⟨p', c, hlen, hsrc, htgt, -, _, -, hperm⟩ := exists_cycle_erasure_step hp
      obtain ⟨q, hq_path, hq_src, hq_tgt, hq_w⟩ := ih p'.length (hn ▸ hlen) p' rfl
      have hw_eq : p.weight = p'.weight + c.weight :=
        ((hperm.map G.edgeWeight).sum_eq).trans (by simp [Walk.weight, List.sum_append])
      exact ⟨q, hq_path, hq_src.trans hsrc, hq_tgt.trans htgt, by omega⟩
end CyclesAndErasure

/-! ### Shortest-Walk Distance and Strong Connectivity -/

section Distance
variable {V E : Type*}

/-- Extended shortest-walk distance `d_Γ(x, y) ∈ ℕ∞`, equal to `⊤` when no walk from `x` to `y`
exists. -/
noncomputable def edist (G : WeightedDirectedGraph V E) (x y : V) : ℕ∞ :=
  ⨅ (p : G.Walk) (_ : p.src = x ∧ p.tgt = y), (p.weight : ℕ∞)

theorem edist_def (G : WeightedDirectedGraph V E) (x y : V) :
    G.edist x y = ⨅ (p : G.Walk) (_ : p.src = x ∧ p.tgt = y), (p.weight : ℕ∞) := rfl

/-- Any walk `p` from `x` to `y` upper-bounds `G.edist x y` by `p.weight`. -/
theorem edist_le_walk_weight (G : WeightedDirectedGraph V E) {x y : V} (p : G.Walk)
    (hs : p.src = x) (ht : p.tgt = y) : G.edist x y ≤ (p.weight : ℕ∞) := iInf₂_le p ⟨hs, ht⟩

@[simp] theorem edist_self (G : WeightedDirectedGraph V E) (x : V) : G.edist x x = 0 :=
  le_antisymm (by simpa using G.edist_le_walk_weight (Walk.nil G x) rfl rfl) bot_le

/-- `G.edist x y < ⊤` holds if and only if there exists a walk from `x` to `y` in `G`. -/
theorem edist_lt_top_iff_exists_walk (G : WeightedDirectedGraph V E) (x y : V) :
    G.edist x y < ⊤ ↔ ∃ p : G.Walk, p.src = x ∧ p.tgt = y := by simp [edist, iInf_lt_top]

/-- `G.edist x y = ⊤` holds if and only if there is no walk from `x` to `y` in `G`. -/
theorem edist_eq_top_iff (G : WeightedDirectedGraph V E) (x y : V) :
    G.edist x y = ⊤ ↔ ¬ ∃ p : G.Walk, p.src = x ∧ p.tgt = y := by
  rw [← not_lt_top_iff, edist_lt_top_iff_exists_walk]

/-- Whenever `G.edist x y = n` for `n : ℕ`, there exists a walk from `x` to `y` of weight `n`. -/
theorem exists_walk_of_edist_eq_coe {G : WeightedDirectedGraph V E} {x y : V} {n : ℕ}
    (h : G.edist x y = n) : ∃ p : G.Walk, p.src = x ∧ p.tgt = y ∧ p.weight = n := by
  have hsub : (⨅ q : {p : G.Walk // p.src = x ∧ p.tgt = y}, (q.1.weight : ℕ∞)) = n := by
    simpa [edist, iInf_subtype] using h
  obtain ⟨⟨p, hs, ht⟩, hpw⟩ := (ENat.iInf_eq_natCast_iff.mp hsub).1
  exact ⟨p, hs, ht, Nat.cast_inj.mp hpw⟩

/-- Whenever `G.edist x y = n` for `n : ℕ`, the shortest distance is attained by a path from `x`
to `y` of weight `n`. -/
theorem exists_isPath_of_edist_eq_coe {G : WeightedDirectedGraph V E} {x y : V} {n : ℕ}
    (h : G.edist x y = n) : ∃ p : G.Walk, p.IsPath ∧ p.src = x ∧ p.tgt = y ∧ p.weight = n := by
  obtain ⟨p, hs, ht, hpw⟩ := exists_walk_of_edist_eq_coe h
  obtain ⟨q, hq_path, hq_src, hq_tgt, hq_le⟩ := exists_isPath_le_weight p
  have hge := Nat.cast_le.mp (h ▸ G.edist_le_walk_weight q (hq_src.trans hs) (hq_tgt.trans ht))
  exact ⟨q, hq_path, hq_src.trans hs, hq_tgt.trans ht, le_antisymm (hq_le.trans hpw.le) hge⟩

/-- Triangle inequality for extended shortest-walk distance. -/
theorem edist_triangle (G : WeightedDirectedGraph V E) (x y z : V) :
    G.edist x z ≤ G.edist x y + G.edist y z := by
  rcases eq_or_ne (G.edist x y) ⊤ with hxy | hxy
  · simp [hxy]
  rcases eq_or_ne (G.edist y z) ⊤ with hyz | hyz
  · simp [hyz]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hxy; obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hyz
  obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe hm.symm
  obtain ⟨q, hqs, hqt, hqw⟩ := exists_walk_of_edist_eq_coe hn.symm
  let pq := p.append q (hpt.trans hqs.symm)
  have hle : G.edist x z ≤ (pq.weight : ℕ∞) := G.edist_le_walk_weight pq hps (by simp [pq, hqt])
  rw [← hm, ← hn]; simpa [pq, hpw, hqw, Nat.cast_add] using hle

private def reverseWalk {G : WeightedDirectedGraph V E} (p : G.Walk) (inv : E → E)
    (hsrc : ∀ e, G.src (inv e) = G.tgt e) (htgt : ∀ e, G.tgt (inv e) = G.src e) : G.Walk :=
  ⟨p.tgt, p.edges.reverse.map inv,
    List.isChain_map_of_isChain inv (fun _ _ h ↦ by rw [htgt, hsrc, h])
      (List.isChain_reverse.mpr p.valid.1),
    fun _ he₁' ↦ by
      rw [List.head?_map, List.head?_reverse, Option.map_eq_some_iff] at he₁'
      rcases he₁' with ⟨e₁, he₁, rfl⟩; simp [Walk.tgt, he₁, hsrc]⟩

/-- On an undirected weighted graph, extended shortest-walk distance is symmetric. -/
theorem IsUndirected.edist_comm {G : WeightedDirectedGraph V E} (hG : G.IsUndirected)
    (x y : V) : G.edist x y = G.edist y x := by
  rcases hG with ⟨inv, _, hsrc, htgt, hw⟩
  have hle : ∀ a b : V, G.edist b a ≤ G.edist a b := fun a b ↦
    le_iInf₂ fun p ⟨hps, hpt⟩ ↦ by
      let pr := reverseWalk p inv hsrc htgt
      have hpr_tgt : pr.tgt = a := by
        cases hp : p.edges with
        | nil => simpa [pr, reverseWalk, Walk.tgt, Walk.src, hp] using hps
        | cons e es =>
          simp [pr, reverseWalk, Walk.tgt, hp, htgt, p.valid.2 e (by simp [hp]), ← hps, Walk.src]
      have hw_eq : pr.weight = p.weight := by
        have hew : G.edgeWeight ∘ inv = G.edgeWeight := by ext e; simp [edgeWeight, hw e]
        dsimp only [pr, reverseWalk, Walk.weight]
        rw [List.map_map, hew, List.map_reverse, List.sum_reverse]
      have h1 := G.edist_le_walk_weight pr hpt hpr_tgt; rwa [hw_eq] at h1
  exact le_antisymm (hle y x) (hle x y)

/-- A weighted directed graph is strongly connected when `edist x y < ⊤` for all `x, y : V`. -/
def IsStronglyConnected (G : WeightedDirectedGraph V E) : Prop := ∀ x y : V, G.edist x y < ⊤
theorem isStronglyConnected_def (G : WeightedDirectedGraph V E) :
    G.IsStronglyConnected ↔ ∀ x y : V, G.edist x y < ⊤ := Iff.rfl
@[simp, grind =] theorem isStronglyConnected_iff (G : WeightedDirectedGraph V E) :
    G.IsStronglyConnected ↔ ∀ x y : V, G.edist x y < ⊤ := Iff.rfl

/-- Strong connectivity is equivalent to existence of directed walks between all vertex pairs. -/
theorem isStronglyConnected_iff_exists_walk (G : WeightedDirectedGraph V E) :
    G.IsStronglyConnected ↔ ∀ x y : V, ∃ p : G.Walk, p.src = x ∧ p.tgt = y := by
  simp [isStronglyConnected_def, edist_lt_top_iff_exists_walk]

/-- Natural-valued shortest-walk distance `(G.edist x y).toNat`, coinciding with `G.edist x y`
whenever `G.edist x y < ⊤` (in particular on strongly connected graphs). -/
noncomputable def dist (G : WeightedDirectedGraph V E) (x y : V) : ℕ := (G.edist x y).toNat
theorem dist_def (G : WeightedDirectedGraph V E) (x y : V) :
    G.dist x y = (G.edist x y).toNat := rfl
@[simp] theorem dist_self (G : WeightedDirectedGraph V E) (x : V) : G.dist x x = 0 := by simp [dist]

/-- Coercion of `G.dist x y` to `ℕ∞` recovers `G.edist x y` whenever `G.edist x y < ⊤`. -/
theorem coe_dist_of_lt_top {G : WeightedDirectedGraph V E} {x y : V} (h : G.edist x y < ⊤) :
    (G.dist x y : ℕ∞) = G.edist x y := ENat.natCast_toNat h.ne

/-- On a strongly connected graph, `(G.dist x y : ℕ∞) = G.edist x y` for all `x, y`. -/
theorem IsStronglyConnected.coe_dist {G : WeightedDirectedGraph V E} (hG : G.IsStronglyConnected)
    (x y : V) : (G.dist x y : ℕ∞) = G.edist x y :=
  G.coe_dist_of_lt_top ((G.isStronglyConnected_def.mp hG) x y)

/-- Every walk `p` from `x` to `y` satisfies `G.dist x y ≤ p.weight`. -/
theorem dist_le_walk_weight (G : WeightedDirectedGraph V E) {x y : V} (p : G.Walk)
    (hs : p.src = x) (ht : p.tgt = y) : G.dist x y ≤ p.weight :=
  ENat.toNat_le_of_le_natCast (G.edist_le_walk_weight p hs ht)

/-- On an undirected graph, `G.dist` is symmetric. -/
theorem IsUndirected.dist_comm {G : WeightedDirectedGraph V E} (hG : G.IsUndirected)
    (x y : V) : G.dist x y = G.dist y x := by simp [dist, hG.edist_comm x y]

/-- On a strongly connected graph, `G.dist` satisfies the triangle inequality. -/
theorem IsStronglyConnected.dist_triangle {G : WeightedDirectedGraph V E}
    (hG : G.IsStronglyConnected) (x y z : V) : G.dist x z ≤ G.dist x y + G.dist y z := by
  have htri := G.edist_triangle x y z
  rw [← hG.coe_dist x z, ← hG.coe_dist x y, ← hG.coe_dist y z, ← Nat.cast_add] at htri
  exact Nat.cast_le.mp htri
end Distance

/-! ### `1`-Chains, First Homology, and Walk Decomposition -/

section ChainsAndHomology
variable {V E : Type*}

/-- Group `C_1(G, ℤ) = (E →₀ ℤ)` of integer `1`-chains freely generated by directed edges of `G`. -/
abbrev Chain1 (_ : WeightedDirectedGraph V E) := E →₀ ℤ

/-- Associated `1`-chain `⟨p⟩ = ∑_{i=1}^ℓ e_i ∈ E →₀ ℤ` of a walk `p`. -/
noncomputable def Walk.toChain {G : WeightedDirectedGraph V E} (p : G.Walk) : E →₀ ℤ :=
  (p.edges.map fun e ↦ Finsupp.single e (1 : ℤ)).sum

theorem Walk.toChain_def {G : WeightedDirectedGraph V E} (p : G.Walk) :
    p.toChain = (p.edges.map fun e ↦ Finsupp.single e (1 : ℤ)).sum := rfl
@[simp] theorem Walk.toChain_nil (G : WeightedDirectedGraph V E) (v : V) :
    (Walk.nil G v).toChain = 0 := rfl
@[simp] theorem Walk.toChain_single (G : WeightedDirectedGraph V E) (e : E) :
    (Walk.single G e).toChain = Finsupp.single e 1 := by simp [Walk.toChain, Walk.single]
@[simp] theorem Walk.toChain_cons {G : WeightedDirectedGraph V E} (e : E) (p : G.Walk) (h) :
    (Walk.cons e p h).toChain = Finsupp.single e 1 + p.toChain := by simp [Walk.toChain, Walk.cons]
@[simp] theorem Walk.toChain_append {G : WeightedDirectedGraph V E} (p q : G.Walk) (h) :
    (p.append q h).toChain = p.toChain + q.toChain := by
  simp [Walk.toChain, Walk.append, List.sum_append]

private theorem list_chain_apply_nonneg (es : List E) (e : E) :
    0 ≤ ((es.map fun b ↦ Finsupp.single b (1 : ℤ)).sum) e := by
  classical
  induction es with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply]
    exact add_nonneg (by by_cases h : b = e <;> simp [h]) ih

theorem Walk.toChain_apply_nonneg {G : WeightedDirectedGraph V E} (p : G.Walk) (e : E) :
    0 ≤ p.toChain e := list_chain_apply_nonneg p.edges e

theorem Walk.toChain_apply_pos_iff {G : WeightedDirectedGraph V E} (p : G.Walk) (e : E) :
    0 < p.toChain e ↔ e ∈ p.edges := by
  classical
  rw [Walk.toChain]; induction p.edges with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply, List.mem_cons]
    have hnn := list_chain_apply_nonneg as e
    by_cases ha : a = e
    · subst ha; simp only [Finsupp.single_eq_same, true_or, iff_true]; omega
    · simp [Ne.symm ha, ih]

/-- Additive homomorphism extending edge weights linearly to integer `1`-chains `E →₀ ℤ`. -/
def chainWeight (G : WeightedDirectedGraph V E) : (E →₀ ℤ) →+ ℤ where
  toFun c := c.sum fun e k ↦ k * (G.edgeWeight e : ℤ)
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem chainWeight_def (G : WeightedDirectedGraph V E) (c : E →₀ ℤ) :
    G.chainWeight c = c.sum (fun e k ↦ k * (G.edgeWeight e : ℤ)) := rfl
@[simp] theorem chainWeight_single (G : WeightedDirectedGraph V E) (e : E) (k : ℤ) :
    G.chainWeight (Finsupp.single e k) = k * (G.edgeWeight e : ℤ) := by
  rw [chainWeight_def]; exact Finsupp.sum_single_index (zero_mul (G.edgeWeight e : ℤ))
@[simp] theorem chainWeight_toChain {G : WeightedDirectedGraph V E} (p : G.Walk) :
    G.chainWeight p.toChain = (p.weight : ℤ) := by
  simp [Walk.toChain, Walk.weight, map_list_sum, List.map_map, Function.comp_def]

/-- First homology group `H_1(G, ℤ) ⊆ C_1(G, ℤ)`, defined as the additive subgroup generated by
`1`-chains `⟨p⟩` of directed cycles `p ∈ Cyc_G`. -/
noncomputable def homology1 (G : WeightedDirectedGraph V E) : AddSubgroup (E →₀ ℤ) :=
  AddSubgroup.closure (Walk.toChain '' G.cycles)

theorem homology1_def (G : WeightedDirectedGraph V E) :
    G.homology1 = AddSubgroup.closure (Walk.toChain '' G.cycles) := rfl

/-- The `1`-chain of every directed cycle lies in `G.homology1`. -/
theorem toChain_mem_homology1_of_isCycle {G : WeightedDirectedGraph V E} {p : G.Walk}
    (hp : p.IsCycle) : p.toChain ∈ G.homology1 := AddSubgroup.subset_closure ⟨p, hp, rfl⟩

/-- Every integer-multiplicity combination of cycle chains lies in `G.homology1`. -/
theorem cycle_sum_mem_homology1 (G : WeightedDirectedGraph V E) (a : G.cycles →₀ ℕ) :
    a.sum (fun c k ↦ (k : ℤ) • c.1.toChain) ∈ G.homology1 :=
  sum_mem fun c _ ↦ zsmul_mem (G.toChain_mem_homology1_of_isCycle c.2) _
end ChainsAndHomology

/-! ### Walkability, Cycle Erasure, and Support-Chain Characterization -/

section Walkability
variable {V E : Type*}

/-- A pair `(q₀, a)` consisting of a path `q₀` in `G` and a finitely supported cycle multiplicity
function `a : G.cycles →₀ ℕ` is walkable when there exists a walk `q'` in `G` from `q₀.src` to
`q₀.tgt` whose `1`-chain equals `⟨q₀⟩ + ∑_{c ∈ Cyc_G} a(c) ⟨c⟩`. -/
def IsWalkablePair (G : WeightedDirectedGraph V E) (q₀ : G.Walk) (a : G.cycles →₀ ℕ) : Prop :=
  q₀.IsPath ∧ ∃ q' : G.Walk, q'.src = q₀.src ∧ q'.tgt = q₀.tgt ∧
    q'.toChain = q₀.toChain + a.sum (fun c k ↦ (k : ℤ) • c.1.toChain)

theorem isWalkablePair_def (G : WeightedDirectedGraph V E) (q₀ : G.Walk) (a : G.cycles →₀ ℕ) :
    G.IsWalkablePair q₀ a ↔ q₀.IsPath ∧ ∃ q' : G.Walk, q'.src = q₀.src ∧ q'.tgt = q₀.tgt ∧
      q'.toChain = q₀.toChain + a.sum (fun c k ↦ (k : ℤ) • c.1.toChain) := Iff.rfl
@[grind =] theorem isWalkablePair_iff (G : WeightedDirectedGraph V E) (q₀ : G.Walk)
    (a : G.cycles →₀ ℕ) :
    G.IsWalkablePair q₀ a ↔ q₀.IsPath ∧ ∃ q' : G.Walk, q'.src = q₀.src ∧ q'.tgt = q₀.tgt ∧
      q'.toChain = q₀.toChain + a.sum (fun c k ↦ (k : ℤ) • c.1.toChain) := Iff.rfl
@[simp] theorem isWalkablePair_zero (G : WeightedDirectedGraph V E) (q₀ : G.Walk) :
    G.IsWalkablePair q₀ 0 ↔ q₀.IsPath := ⟨And.left, fun hq₀ ↦ ⟨hq₀, q₀, rfl, rfl, by simp⟩⟩

/-- Cycle-erasure decomposition of walks: every walk `q'` in `G` decomposes into a walkable pair
`(q₀, a)` with the same endpoints and vertex support contained in `q'.support`, and when `q'` is
closed (`q'.src = q'.tgt`), `q₀` is the trivial walk `Walk.nil G q'.src`. -/
theorem exists_walkablePair_of_walk {G : WeightedDirectedGraph V E} (q' : G.Walk) :
    ∃ (q₀ : G.Walk) (a : G.cycles →₀ ℕ),
      G.IsWalkablePair q₀ a ∧ q₀.src = q'.src ∧ q₀.tgt = q'.tgt ∧
      q₀.support ⊆ q'.support ∧ (∀ c ∈ a.support, c.1.support ⊆ q'.support) ∧
      q'.toChain = q₀.toChain + a.sum (fun c k ↦ (k : ℤ) • c.1.toChain) ∧
      (q'.src = q'.tgt → q₀ = Walk.nil G q'.src) := by
  classical
  induction hn : q'.length using Nat.strong_induction_on generalizing q' with
  | _ n ih =>
    by_cases hpath : q'.IsPath
    · exact ⟨q', 0, ⟨hpath, q', rfl, rfl, by simp⟩, rfl, rfl, Set.Subset.rfl, by simp, by simp,
        fun hst ↦ hpath.eq_nil_of_src_eq_tgt hst⟩
    · obtain ⟨p', c, hlen, hsrc, htgt, hp'_supp, hc_cyc, hc_supp, hperm⟩ :=
        exists_cycle_erasure_step hpath
      obtain ⟨q₀, a', hwalk', hq₀_src, hq₀_tgt, hq₀_supp, ha'_supp, hp'_chain, _⟩ :=
        ih p'.length (hn ▸ hlen) p' rfl
      let cSub : G.cycles := ⟨c, hc_cyc⟩
      let a : G.cycles →₀ ℕ := a' + Finsupp.single cSub 1
      have hsum_add : a.sum (fun x k ↦ (k : ℤ) • x.1.toChain) =
          a'.sum (fun x k ↦ (k : ℤ) • x.1.toChain) + c.toChain := by
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; rw [add_smul]),
          Finsupp.sum_single_index (by simp)]; simp [cSub]
      have hq'_perm : q'.toChain = p'.toChain + c.toChain :=
        ((hperm.map fun e ↦ Finsupp.single e (1 : ℤ)).sum_eq).trans
          (by simp [Walk.toChain, List.sum_append])
      have hq'_chain : q'.toChain = q₀.toChain + a.sum (fun x k ↦ (k : ℤ) • x.1.toChain) := by
        rw [hq'_perm, hp'_chain, hsum_add, add_assoc]
      have hq₀_s := hq₀_src.trans hsrc; have hq₀_t := hq₀_tgt.trans htgt
      refine ⟨q₀, a, ⟨hwalk'.1, q', hq₀_s.symm, hq₀_t.symm, hq'_chain⟩, hq₀_s, hq₀_t,
        hq₀_supp.trans hp'_supp, fun x hx ↦ ?_, hq'_chain, fun hst ↦ ?_⟩
      · exact (Finset.mem_union.mp (Finsupp.support_add hx)).elim
          (fun hxa' ↦ (ha'_supp x hxa').trans hp'_supp)
          (fun hxc ↦ Finset.mem_singleton.mp (Finsupp.support_single_subset hxc) ▸ hc_supp)
      · rw [← hq₀_s]; exact hwalk'.1.eq_nil_of_src_eq_tgt (hq₀_s.trans (hst.trans hq₀_t.symm))

private def iterClosedPos {G : WeightedDirectedGraph V E} (c : G.Walk) {w : V}
    (hs : c.src = w) (ht : c.tgt = w) : ℕ → {q : G.Walk // q.src = w ∧ q.tgt = w}
  | 0 => ⟨c, hs, ht⟩
  | m + 1 =>
    let prev := iterClosedPos c hs ht m
    ⟨c.append prev.1 (ht.trans prev.2.1.symm), hs, by simp [prev.2.2]⟩

private theorem iterClosedPos_toChain {G : WeightedDirectedGraph V E} (c : G.Walk) {w : V}
    (hs : c.src = w) (ht : c.tgt = w) (m : ℕ) :
    (iterClosedPos c hs ht m).1.toChain = ((m + 1 : ℕ) : ℤ) • c.toChain := by
  induction m with
  | zero => simp [iterClosedPos]
  | succ m ih =>
    simp only [iterClosedPos, Walk.toChain_append, ih]
    rw [Nat.cast_succ (m + 1), add_smul, one_smul, add_comm]

private theorem iterClosedPos_support {G : WeightedDirectedGraph V E} (c : G.Walk) {w : V}
    (hs : c.src = w) (ht : c.tgt = w) (m : ℕ) :
    (iterClosedPos c hs ht m).1.support = c.support := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterClosedPos, Walk.append_support, ih, Set.union_self]

private theorem exists_splice_cycle_copies {G : WeightedDirectedGraph V E} (p c : G.Walk)
    (hc_closed : c.src = c.tgt) {w : V} (hwp : w ∈ p.support) (hwc : w ∈ c.support)
    {k : ℕ} (hk : 0 < k) :
    ∃ p' : G.Walk, p'.src = p.src ∧ p'.tgt = p.tgt ∧
      p'.support = p.support ∪ c.support ∧ p'.toChain = p.toChain + (k : ℤ) • c.toChain := by
  obtain ⟨nc, hnc, hc_at⟩ := List.mem_iff_getElem.mp hwc
  have hc₁_tgt : (c.take nc).tgt = w := (c.take_tgt_eq_getElem_vertexList hnc).trans hc_at
  let cw := (c.drop nc).append (c.take nc) (by rw [c.drop_tgt, ← hc_closed]; rfl)
  have hcw_src : cw.src = w := hc₁_tgt; have hcw_tgt : cw.tgt = w := by simp [cw, hc₁_tgt]
  have hcw_supp : cw.support = c.support := by
    rw [Walk.append_support, Set.union_comm, ← Walk.append_support (c.take nc) (c.drop nc) rfl,
      c.take_append_drop nc]
  have hcw_chain : cw.toChain = c.toChain := by
    rw [Walk.toChain_append, add_comm, ← Walk.toChain_append (c.take nc) (c.drop nc) rfl,
      c.take_append_drop nc]
  let lp := iterClosedPos cw hcw_src hcw_tgt (k - 1)
  obtain ⟨np, hnp, hp_at⟩ := List.mem_iff_getElem.mp hwp
  have hp₁_tgt : (p.take np).tgt = w := (p.take_tgt_eq_getElem_vertexList hnp).trans hp_at
  let p' := ((p.take np).append lp.1 (hp₁_tgt.trans lp.2.1.symm)).append (p.drop np)
    (by simp [lp.2.2, hp₁_tgt, Walk.drop, Walk.src])
  refine ⟨p', rfl, by simp [p', Walk.drop_tgt], ?_, ?_⟩
  · rw [Walk.append_support, Walk.append_support, Set.union_right_comm,
      ← Walk.append_support (p.take np) (p.drop np) rfl, p.take_append_drop np,
      iterClosedPos_support, hcw_supp]
  · rw [Walk.toChain_append, Walk.toChain_append, add_right_comm,
      ← Walk.toChain_append (p.take np) (p.drop np) rfl, p.take_append_drop np,
      iterClosedPos_toChain, Nat.sub_add_cancel hk, hcw_chain]

private theorem walk_support_subset_of_closed {G : WeightedDirectedGraph V E} (p : G.Walk)
    {S : Set V} (hs : p.src ∈ S) (hedges : ∀ e ∈ p.edges, G.src e ∈ S → G.tgt e ∈ S) :
    p.support ⊆ S := by
  have hget : ∀ n : ℕ, (hn : n < p.vertexList.length) → p.vertexList[n] ∈ S := fun n ↦ by
    induction n with
    | zero => intro _; exact hs
    | succ k ih =>
      intro hk1; have hk : k < p.edges.length := by simpa [Walk.vertexList] using hk1
      have hvk : p.vertexList[k]'(Nat.lt_of_succ_lt hk1) = G.src p.edges[k] := by
        have heq := congrArg (fun l ↦ l[k]?) p.vertexList_eq_map_src_concat
        rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk1),
          List.getElem?_append_left (by simp [hk]), List.getElem?_map,
          List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at heq
        exact heq
      simpa [Walk.vertexList] using
        hedges p.edges[k] (List.getElem_mem hk) (hvk ▸ ih (Nat.lt_of_succ_lt hk1))
  intro x hx; obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx; exact hget n hn

private theorem mem_edges_iff_of_chain_eq {G : WeightedDirectedGraph V E}
    {q' q₀ : G.Walk} {a : G.cycles →₀ ℕ}
    (hchain : q'.toChain = q₀.toChain + a.sum (fun c k ↦ (k : ℤ) • c.1.toChain)) (e : E) :
    e ∈ q'.edges ↔ e ∈ q₀.edges ∨ ∃ c ∈ a.support, e ∈ c.1.edges := by
  classical
  rw [← Walk.toChain_apply_pos_iff, ← Walk.toChain_apply_pos_iff, hchain,
    Finsupp.coe_add, Pi.add_apply]
  have hsum_eval : (a.sum fun c k ↦ (k : ℤ) • c.1.toChain) e =
      ∑ c ∈ a.support, (a c : ℤ) * c.1.toChain e := by
    rw [Finsupp.sum]
    have h1 : ∀ s : Finset G.cycles, (∑ c ∈ s, (a c : ℤ) • c.1.toChain) e =
        ∑ c ∈ s, (a c : ℤ) * c.1.toChain e := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hcs ih =>
        rw [Finset.sum_insert hcs, Finset.sum_insert hcs, Finsupp.coe_add, Pi.add_apply, ih]; simp
    exact h1 a.support
  rw [hsum_eval]
  have hq₀_nn := q₀.toChain_apply_nonneg e
  have hterm_nn : ∀ c ∈ a.support, 0 ≤ (a c : ℤ) * c.1.toChain e :=
    fun c _ ↦ mul_nonneg (Nat.cast_nonneg _) (c.1.toChain_apply_nonneg e)
  have hsum_nn := Finset.sum_nonneg hterm_nn
  rw [show (0 < q₀.toChain e + ∑ c ∈ a.support, (a c : ℤ) * c.1.toChain e ↔
      0 < q₀.toChain e ∨ 0 < ∑ c ∈ a.support, (a c : ℤ) * c.1.toChain e) by omega]
  refine or_congr Iff.rfl ⟨fun hpos ↦ ?_, fun ⟨c, hc, hec⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hne_c⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hpos_c := lt_of_le_of_ne (hterm_nn c hc) (Ne.symm hne_c)
    have hac_pos : 0 < (a c : ℤ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc))
    exact ⟨c, hc, (c.1.toChain_apply_pos_iff e).mp (pos_of_mul_pos_right hpos_c hac_pos.le)⟩
  · have hac_pos : 0 < (a c : ℤ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc))
    exact Finset.sum_pos' hterm_nn ⟨c, hc, mul_pos hac_pos ((c.1.toChain_apply_pos_iff e).mpr hec)⟩

private theorem biUnion_lt_eq_take {G : WeightedDirectedGraph V E} (cs : List G.cycles) (m : ℕ) :
    (⋃ (i : Fin cs.length) (_ : i.1 < m), (cs.get i).1.support) =
      ⋃ c ∈ cs.take m, c.1.support := by
  ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨i, him, hxi⟩ ↦ ⟨cs.get i, List.mem_iff_getElem.mpr ⟨i.1, by simp [him, i.2],
    by simp⟩, hxi⟩, fun ⟨c, hcm, hxc⟩ ↦ ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcm
  exact ⟨⟨idx, lt_of_lt_of_le (by simpa using hidx) (Nat.min_le_right _ _)⟩,
    lt_of_lt_of_le (by simpa using hidx) (Nat.min_le_left _ _), by simpa using hxc⟩

/-- Support-chain characterization of walkability: for a path `q₀` and cycle multiplicities `a`,
`(q₀, a)` is walkable if and only if the support of `a` can be ordered as `q₁, ..., q_ℓ` so that
each `q_{k+1}` intersects `supp(q₀) ∪ ⋃_{i ≤ k} supp(q_i)`. -/
theorem isWalkablePair_iff_exists_support_chain {G : WeightedDirectedGraph V E} {q₀ : G.Walk}
    (hq₀ : q₀.IsPath) (a : G.cycles →₀ ℕ) :
    G.IsWalkablePair q₀ a ↔
      ∃ cs : List G.cycles,
        {c | c ∈ cs} = (a.support : Set G.cycles) ∧
        ∀ k : Fin cs.length,
          ((q₀.support ∪ ⋃ (i : Fin cs.length) (_ : i.1 < k.1), (cs.get i).1.support) ∩
            (cs.get k).1.support).Nonempty := by
  classical
  constructor
  · rintro ⟨_, q', hq'_src, _, hq'_chain⟩
    let validPrefix (cs : List G.cycles) : Prop :=
      cs.Nodup ∧ (∀ c ∈ cs, c ∈ a.support) ∧ ∀ k : Fin cs.length,
        ((q₀.support ∪ ⋃ c ∈ cs.take k.1, c.1.support) ∩ (cs.get k).1.support).Nonempty
    have hstep : ∀ r cs, validPrefix cs → a.support.card ≤ cs.length + r →
        ∃ cs', validPrefix cs' ∧ {c | c ∈ cs'} = (a.support : Set G.cycles) := by
      intro r; induction r with
      | zero =>
        intro cs hvp hcard
        have heq_fin : cs.toFinset = a.support := Finset.eq_of_subset_of_card_le
          (fun c hc ↦ hvp.2.1 c (List.mem_toFinset.mp hc))
          (by rw [List.toFinset_card_of_nodup hvp.1]; omega)
        exact ⟨cs, hvp, by ext c; simpa using congrArg (c ∈ ·) heq_fin⟩
      | succ r ih =>
        intro cs hvp hcard
        by_cases hall : ∀ c ∈ a.support, c ∈ cs
        · exact ⟨cs, hvp, Set.ext fun c ↦ ⟨fun hc ↦ hvp.2.1 c hc, fun hc ↦ hall c hc⟩⟩
        · push Not at hall; obtain ⟨c₀, hc₀_supp, hc₀_not⟩ := hall
          let S : Set V := q₀.support ∪ ⋃ c ∈ cs, c.1.support
          have hex_next : ∃ c₁ ∈ a.support, c₁ ∉ cs ∧ (S ∩ c₁.1.support).Nonempty := by
            by_contra hnone; push Not at hnone
            have hdisj : ∀ c₁ ∈ a.support, c₁ ∉ cs → ∀ x ∈ S, x ∉ c₁.1.support :=
              fun c₁ hc₁ hnc₁ x hxS hxc₁ ↦
                (Set.not_nonempty_iff_eq_empty.mpr (hnone c₁ hc₁ hnc₁)) ⟨x, hxS, hxc₁⟩
            have hq'_sub : q'.support ⊆ S :=
              walk_support_subset_of_closed q' (hq'_src ▸ Or.inl q₀.src_mem_support)
                fun e he hse ↦ by
                  rcases (mem_edges_iff_of_chain_eq hq'_chain e).mp he with he₀ | ⟨c, hc, hec⟩
                  · exact Or.inl (q₀.tgt_mem_support_of_mem_edges he₀)
                  · by_cases hccs : c ∈ cs
                    · exact Or.inr (Set.mem_iUnion₂.mpr
                        ⟨c, hccs, c.1.tgt_mem_support_of_mem_edges hec⟩)
                    · exact False.elim
                        (hdisj c hc hccs _ hse (c.1.src_mem_support_of_mem_edges hec))
            obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil c₀.1.edges c₀.2.1
            have he₀_q' := (mem_edges_iff_of_chain_eq hq'_chain e₀).mpr (Or.inr ⟨c₀, hc₀_supp, he₀⟩)
            exact hdisj c₀ hc₀_supp hc₀_not (G.src e₀)
              (hq'_sub (q'.src_mem_support_of_mem_edges he₀_q'))
              (c₀.1.src_mem_support_of_mem_edges he₀)
          obtain ⟨c₁, hc₁_supp, hc₁_not, hS_c₁⟩ := hex_next
          let cs' := cs ++ [c₁]
          have hvp' : validPrefix cs' := by
            refine ⟨List.Nodup.append hvp.1 (List.nodup_singleton c₁)
              (fun x hx hx1 ↦ hc₁_not (List.mem_singleton.mp hx1 ▸ hx)), fun c hc ↦
              (List.mem_append.mp hc).elim (hvp.2.1 c)
                (fun hc1 ↦ List.mem_singleton.mp hc1 ▸ hc₁_supp), fun k ↦ ?_⟩
            have hk_le : k.1 ≤ cs.length := Nat.le_of_lt_succ (by simpa [cs'] using k.2)
            rcases Nat.lt_or_eq_of_le hk_le with hlt | heq
            · have hk_get : cs'.get k = cs.get ⟨k.1, hlt⟩ := List.getElem_append_left hlt
              rw [hk_get, List.take_append_of_le_length hlt.le]; exact hvp.2.2 ⟨k.1, hlt⟩
            · have hk_get : cs'.get k = c₁ := by simp [cs', heq]
              rw [hk_get, heq, List.take_left]; exact hS_c₁
          exact ih cs' hvp' (by simp [cs']; omega)
    obtain ⟨cs, hvp, hset⟩ := hstep a.support.card []
      ⟨List.nodup_nil, by simp, fun k ↦ Fin.elim0 k⟩ (by simp)
    exact ⟨cs, hset, fun k ↦ by rw [biUnion_lt_eq_take]; exact hvp.2.2 k⟩
  · rintro ⟨cs, hset, hchain⟩
    have hind : ∀ m ≤ cs.length, ∃ p : G.Walk, p.src = q₀.src ∧ p.tgt = q₀.tgt ∧
        p.support = q₀.support ∪ (⋃ c ∈ cs.take m, c.1.support) ∧
        p.toChain = q₀.toChain + ∑ c ∈ (cs.take m).toFinset, (a c : ℤ) • c.1.toChain := by
      intro m; induction m with
      | zero => intro _; exact ⟨q₀, rfl, rfl, by ext x; simp, by simp⟩
      | succ m ih =>
        intro hm1; have hm : m < cs.length := hm1
        obtain ⟨p, hps, hpt, hpsupp, hpchain⟩ := ih hm.le
        let k : Fin cs.length := ⟨m, hm⟩; let c := cs.get k
        have htake_eq : cs.take (m + 1) = cs.take m ++ [c] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hm]; rfl
        have htake_fin : (cs.take (m + 1)).toFinset = insert c (cs.take m).toFinset := by
          rw [htake_eq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.insert_empty, Finset.union_comm, Finset.singleton_union]
        have hunion_step : (q₀.support ∪ ⋃ x ∈ cs.take m, x.1.support) ∪ c.1.support =
            q₀.support ∪ ⋃ x ∈ cs.take (m + 1), x.1.support := by
          ext x
          simp only [Set.mem_union, Set.mem_iUnion, htake_eq, List.mem_append, List.mem_singleton]
          grind
        by_cases hmem : c ∈ (cs.take m).toFinset
        · have hc_sub : c.1.support ⊆ p.support := fun x hx ↦ by
            rw [hpsupp]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mp hmem, hx⟩)
          exact ⟨p, hps, hpt,
            by rw [← hunion_step, ← hpsupp, Set.union_eq_self_of_subset_right hc_sub],
            by rw [htake_fin, Finset.insert_eq_of_mem hmem, hpchain]⟩
        · obtain ⟨w, hwp0, hwc⟩ := hchain k; rw [biUnion_lt_eq_take] at hwp0
          have hwp : w ∈ p.support := by rwa [hpsupp]
          have hc_in : c ∈ a.support := (Set.ext_iff.mp hset c).mp (List.get_mem cs k)
          have hac_pos : 0 < a c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc_in)
          obtain ⟨p', hp's, hp't, hp'supp, hp'chain⟩ :=
            exists_splice_cycle_copies p c.1 c.2.2.1 hwp hwc hac_pos
          refine ⟨p', hp's.trans hps, hp't.trans hpt, by rw [hp'supp, hpsupp, hunion_step], ?_⟩
          rw [hp'chain, hpchain, htake_fin, Finset.sum_insert hmem, add_assoc,
            add_comm (∑ _ ∈ _, _) _]
    obtain ⟨q', hq's, hq't, _, hq'chain⟩ := hind cs.length le_rfl
    have hfin_eq : (cs.take cs.length).toFinset = a.support := by
      rw [List.take_length]; ext c; simp only [List.mem_toFinset]; exact Set.ext_iff.mp hset c
    exact ⟨hq₀, q', hq's, hq't, by rw [hq'chain, hfin_eq, Finsupp.sum]⟩

/-- Walkability depends on the cycle multiplicity function `a` only through its support. -/
theorem IsWalkablePair.of_support_eq {G : WeightedDirectedGraph V E} {q₀ : G.Walk}
    {a a' : G.cycles →₀ ℕ} (h : G.IsWalkablePair q₀ a) (hsupp : a.support = a'.support) :
    G.IsWalkablePair q₀ a' := by
  have hq₀ := h.1; rw [isWalkablePair_iff_exists_support_chain hq₀] at h ⊢
  obtain ⟨cs, hset, hchain⟩ := h
  exact ⟨cs, hset.trans (congrArg (fun s : Finset G.cycles ↦ (s : Set G.cycles)) hsupp), hchain⟩

/-- Walkability is preserved upon shrinking `a.support` to `a'.support ⊆ a.support` whenever every
removed cycle has vertex support contained in some retained cycle in `a'.support`. -/
theorem IsWalkablePair.of_support_subset_of_forall_subset {G : WeightedDirectedGraph V E}
    {q₀ : G.Walk} {a a' : G.cycles →₀ ℕ} (h : G.IsWalkablePair q₀ a) (hsub : a'.support ⊆ a.support)
    (hcov : ∀ c ∈ a.support, c ∉ a'.support → ∃ c' ∈ a'.support, c.1.support ⊆ c'.1.support) :
    G.IsWalkablePair q₀ a' := by
  classical
  have hq₀ := h.1; rw [isWalkablePair_iff_exists_support_chain hq₀] at h ⊢
  obtain ⟨cs, hset, hchain⟩ := h
  let f : G.cycles → G.cycles := fun c ↦
    if hc' : c ∈ a'.support then c
    else if hc : c ∈ a.support then Classical.choose (hcov c hc hc') else c
  have hf_mem : ∀ c ∈ a.support, f c ∈ a'.support := fun c hc ↦ by
    dsimp only [f]; split_ifs with hc'
    · exact hc'
    · exact (Classical.choose_spec (hcov c hc hc')).1
  have hf_supp : ∀ c ∈ a.support, c.1.support ⊆ (f c).1.support := fun c hc ↦ by
    dsimp only [f]; split_ifs with hc'
    · exact Set.Subset.rfl
    · exact (Classical.choose_spec (hcov c hc hc')).2
  refine ⟨cs.map f, ?_, fun k ↦ ?_⟩
  · ext c'; simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_coe]
    refine ⟨fun ⟨c, hccs, hfc⟩ ↦ hfc ▸ hf_mem c ((Set.ext_iff.mp hset c).mp hccs), fun hc' ↦ ?_⟩
    exact ⟨c', (Set.ext_iff.mp hset c').mpr (hsub hc'), by dsimp only [f]; split_ifs; rfl⟩
  · have hk : k.1 < cs.length := by simpa using k.2
    obtain ⟨w, hw_left, hw_right⟩ := hchain ⟨k.1, hk⟩; rw [biUnion_lt_eq_take] at hw_left ⊢
    have hck_mem : cs[k.1] ∈ a.support := (Set.ext_iff.mp hset _).mp (List.getElem_mem hk)
    have hk_get : (cs.map f).get k = f cs[k.1] := by simp
    rw [hk_get, ← List.map_take]
    refine ⟨w, hw_left.elim Or.inl fun hwi ↦ ?_, hf_supp _ hck_mem hw_right⟩
    obtain ⟨ci, hci_take, hwci⟩ := Set.mem_iUnion₂.mp hwi
    have hci_mem : ci ∈ a.support := (Set.ext_iff.mp hset ci).mp (List.mem_of_mem_take hci_take)
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨f ci, List.mem_map_of_mem hci_take, hf_supp ci hci_mem hwci⟩)

end Walkability

end WeightedDirectedGraph

end Papers.arxiv_2310_19569

