module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.Defs

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists

/-!
# Planarity Preservation under Minor Operations

This module proves that topological planarity (`IsPlanar`) of finite directed multigraphs
(`Cslib.Complexity.Graph`) is preserved under edge deletion, edge reversal, vertex-set restriction
(induced subgraphs), non-loop edge contraction, and contraction of any weakly connected subgraph
into a single vertex. These preservation theorems justify that all recursive subinstances $G_{C_i}$
constructed in Sections 3 and 4 of Friggstad and Mousavi (`arXiv:2302.04747`) remain planar.

## Main definitions

* `Papers.arxiv_2302_04747.WeakAdj`, `Papers.arxiv_2302_04747.WeaklyReachable`: undirected
  (weak) adjacency and reachability in a directed edge subset.
* `Papers.arxiv_2302_04747.inducedGraph`: induced sub-multidigraph on a vertex set `U`.
* `Papers.arxiv_2302_04747.contractVerticesGraph`: multigraph obtained by contracting a vertex
  set `S` into a single vertex `r`, dropping internal edges of `S`.

## Main results

* `Papers.arxiv_2302_04747.isPlanar_of_sublist_edges`: deleting arbitrary edges preserves
  planarity.
* `Papers.arxiv_2302_04747.isPlanar_inducedGraph`: taking induced subgraphs preserves planarity.
* `Papers.arxiv_2302_04747.isPlanar_contractVerticesGraph`: contracting a weakly connected
  subgraph into a single vertex preserves planarity.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open scoped List

/-! ### Weakly Connected Reachability -/

/-- Undirected (weak) adjacency induced by a subset of directed edges `F`. -/
def WeakAdj (G : Graph) (F : Finset (Fin G.edges.length)) (u v : ℕ) : Prop :=
  ∃ e ∈ F, ((G.edges[e]).1 = u ∧ (G.edges[e]).2 = v) ∨
    ((G.edges[e]).1 = v ∧ (G.edges[e]).2 = u)

/-- Characterization of `WeakAdj`. -/
theorem weakAdj_iff (G : Graph) (F : Finset (Fin G.edges.length)) (u v : ℕ) :
    WeakAdj G F u v ↔ ∃ e ∈ F, ((G.edges[e]).1 = u ∧ (G.edges[e]).2 = v) ∨
      ((G.edges[e]).1 = v ∧ (G.edges[e]).2 = u) := Iff.rfl

/-- `WeakAdj` is symmetric. -/
theorem WeakAdj.symm {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    (h : WeakAdj G F u v) : WeakAdj G F v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

/-- Weak reachability in edge subset `F` (reflexive-transitive closure of `WeakAdj`). -/
def WeaklyReachable (G : Graph) (F : Finset (Fin G.edges.length)) (u v : ℕ) : Prop :=
  Relation.ReflTransGen (WeakAdj G F) u v

/-- Characterization of `WeaklyReachable`. -/
theorem weaklyReachable_iff (G : Graph) (F : Finset (Fin G.edges.length)) (u v : ℕ) :
    WeaklyReachable G F u v ↔ Relation.ReflTransGen (WeakAdj G F) u v := Iff.rfl

/-- `WeaklyReachable` is reflexive. -/
theorem WeaklyReachable.refl (G : Graph) (F : Finset (Fin G.edges.length)) (u : ℕ) :
    WeaklyReachable G F u u :=
  Relation.ReflTransGen.refl

/-- `WeaklyReachable` is symmetric. -/
theorem WeaklyReachable.symm {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    (h : WeaklyReachable G F u v) : WeaklyReachable G F v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- `WeaklyReachable` is transitive. -/
theorem WeaklyReachable.trans {G : Graph} {F : Finset (Fin G.edges.length)} {u v w : ℕ}
    (h1 : WeaklyReachable G F u v) (h2 : WeaklyReachable G F v w) :
    WeaklyReachable G F u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Monotonicity of `WeaklyReachable` under enlarging the edge set. -/
theorem WeaklyReachable.mono {G : Graph} {F₁ F₂ : Finset (Fin G.edges.length)} (hsub : F₁ ⊆ F₂)
    {u v : ℕ} (h : WeaklyReachable G F₁ u v) : WeaklyReachable G F₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, hd⟩
    exact Relation.ReflTransGen.tail ih ⟨e, hsub he, hd⟩

/-- Directed reachability implies weak reachability. -/
theorem Reachable.weaklyReachable {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    (h : Reachable G F u v) : WeaklyReachable G F u v := by
  obtain ⟨p, hp⟩ := h.exists_isDiwalk
  clear h
  induction p generalizing u with
  | nil =>
    rw [isDiwalk_nil] at hp
    subst hp
    exact WeaklyReachable.refl _ _ _
  | cons e es ih =>
    rw [isDiwalk_cons] at hp
    rcases hp with ⟨he, hsrc, hrest⟩
    exact Relation.ReflTransGen.head ⟨e, he, Or.inl ⟨hsrc, rfl⟩⟩ (ih hrest)

/-- Every partial arborescence is weakly connected. -/
theorem PartialArborescence.weaklyReachable {G : Graph} {r : ℕ} (T : PartialArborescence G r)
    {v : ℕ} (hv : v ∈ T.verts) : WeaklyReachable G T.edges r v :=
  (T.reachable v hv).weaklyReachable

/-! ### Dart Transport, Edge Reordering, Reversal, and Deletion -/

/-- Any dart equivalence preserving vertex fibers and edge reversal preserves planarity. -/
theorem isPlanar_of_dartEquiv {G H : Graph} (hG : ValidGraph G) (hH : ValidGraph H)
    (hP : IsPlanar G) (e : Dart G ≃ Dart H)
    (hv : ∀ a b, (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex)
    (hrev : ∀ a, e a.reverse = (e a).reverse) :
    IsPlanar H := by
  rw [isPlanar_iff_exists_numericalGenusZero hH]
  obtain ⟨r, hr⟩ := (isPlanar_iff_exists_numericalGenusZero hG).mp hP
  exact ⟨r.transport e hv,
    r.numericalGenusZero_transport e hv hrev hG.incidence_sub hH.incidence_sub hr⟩

/-- Changing `vertices` while keeping `edges` and validity preserves planarity. -/
theorem isPlanar_of_edges_eq {G H : Graph} (hG : ValidGraph G) (hH : ValidGraph H)
    (heq : G.edges = H.edges) (hP : IsPlanar G) : IsPlanar H := by
  let e : Dart G ≃ Dart H :=
    (finCongr (congrArg List.length heq)).prodCongr (Equiv.refl Bool)
  have hv_eq : ∀ d : Dart G, (e d).vertex = d.vertex := by
    rintro ⟨⟨i, hi⟩, b⟩
    have hiH : i < H.edges.length := heq ▸ hi
    have hget : H.edges[i]'hiH = G.edges[i]'hi := by
      simp [heq]
    have h1 := Dart.edge_eq_vertices (G := H) ⟨i, hiH⟩
    have h2 := Dart.edge_eq_vertices (G := G) ⟨i, hi⟩
    have hpair : (Dart.vertex (G := H) (⟨i, hiH⟩, false),
        Dart.vertex (G := H) (⟨i, hiH⟩, true)) =
        (Dart.vertex (G := G) (⟨i, hi⟩, false),
        Dart.vertex (G := G) (⟨i, hi⟩, true)) := by
      rw [← h1, ← h2]
      exact hget
    cases b
    · exact congrArg Prod.fst hpair
    · exact congrArg Prod.snd hpair
  exact isPlanar_of_dartEquiv hG hH hP e
    (fun a b => by rw [hv_eq a, hv_eq b])
    (fun ⟨_, _⟩ => rfl)

/-- Helper: build an index equivalence witnessing `List.Perm`. -/
private theorem perm_exists_finEquiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let τ : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
      (finSuccEquiv l₁.length).trans ((Equiv.optionCongr σ).trans (finSuccEquiv l₂.length).symm)
    refine ⟨τ, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simp [τ]
    | succ j =>
      simpa [τ] using hσ j
  | @swap x y l =>
    let τ : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap 0 1
    refine ⟨τ, fun i => ?_⟩
    cases i using Fin.cases with
    | zero =>
      have h0 : τ 0 = 1 := Equiv.swap_apply_left 0 1
      simp [h0]
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        have h1 : τ 1 = 0 := Equiv.swap_apply_right 0 1
        simp [h1]
      | succ k =>
        have hne0 : (k.succ.succ : Fin (l.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
        have hne1 : (k.succ.succ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
        have hk : τ k.succ.succ = k.succ.succ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
        simp [hk]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁
    obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i => (h₁ i).trans (h₂ (σ₁ i))⟩

/-- Permuting the edge list preserves planarity. -/
theorem isPlanar_of_edge_perm {G H : Graph} (hG : ValidGraph G) (hH : ValidGraph H)
    (hperm : G.edges.Perm H.edges) (hP : IsPlanar G) : IsPlanar H := by
  obtain ⟨σ, hσ⟩ := perm_exists_finEquiv hperm
  let e : Dart G ≃ Dart H := σ.prodCongr (Equiv.refl Bool)
  have hv_eq : ∀ d : Dart G, (e d).vertex = d.vertex := by
    rintro ⟨i, b⟩
    have hi : G.edges[i] = H.edges[σ i] := hσ i
    rw [Dart.edge_eq_vertices, Dart.edge_eq_vertices] at hi
    cases b
    · exact (congrArg Prod.fst hi).symm
    · exact (congrArg Prod.snd hi).symm
  exact isPlanar_of_dartEquiv hG hH hP e
    (fun a b => by rw [hv_eq a, hv_eq b])
    (fun ⟨_, _⟩ => rfl)

/-- Reversing the orientation of the last edge `(u, v) ↦ (v, u)` preserves planarity. -/
private theorem isPlanar_swap_lastEdge {G : Graph} {u v : ℕ}
    (hG : ValidGraph (lastEdgeGraph G u v)) (hP : IsPlanar (lastEdgeGraph G u v)) :
    IsPlanar (lastEdgeGraph G v u) := by
  have hH : ValidGraph (lastEdgeGraph G v u) := by
    rw [validGraph_iff] at hG ⊢
    intro e he
    simp only [lastEdgeGraph, List.mem_append, List.mem_singleton] at he
    rcases he with he' | rfl
    · exact hG e (by simp [lastEdgeGraph, he'])
    · have huv := hG (u, v) (by simp [lastEdgeGraph])
      exact ⟨huv.2, huv.1⟩
  have hlen : (lastEdgeGraph G u v).edges.length = (lastEdgeGraph G v u).edges.length := by
    simp [lastEdgeGraph]
  let e : Dart (lastEdgeGraph G u v) ≃ Dart (lastEdgeGraph G v u) :=
    { toFun := fun ⟨i, b⟩ =>
        (⟨i.val, hlen ▸ i.isLt⟩, if i.val = G.edges.length then !b else b)
      invFun := fun ⟨i, b⟩ =>
        (⟨i.val, hlen.symm ▸ i.isLt⟩, if i.val = G.edges.length then !b else b)
      left_inv := fun ⟨i, b⟩ => by
        ext
        · rfl
        · simp only; split_ifs <;> simp
      right_inv := fun ⟨i, b⟩ => by
        ext
        · rfl
        · simp only; split_ifs <;> simp }
  have hv_eq : ∀ d : Dart (lastEdgeGraph G u v), (e d).vertex = d.vertex := by
    rintro ⟨⟨i, hi⟩, b⟩
    have hi1 : i < (lastEdgeGraph G u v).edges.length := hi
    have hi2 : i < (lastEdgeGraph G v u).edges.length := hlen ▸ hi
    have h1 := Dart.edge_eq_vertices (G := lastEdgeGraph G u v) ⟨i, hi1⟩
    have h2 := Dart.edge_eq_vertices (G := lastEdgeGraph G v u) ⟨i, hi2⟩
    by_cases hlast : i = G.edges.length
    · subst hlast
      have hg1 : (lastEdgeGraph G u v).edges[G.edges.length]'hi1 = (u, v) := by
        simp [lastEdgeGraph]
      have hg2 : (lastEdgeGraph G v u).edges[G.edges.length]'hi2 = (v, u) := by
        simp [lastEdgeGraph]
      have h1' : (u, v) = (Dart.vertex (G := lastEdgeGraph G u v) (⟨G.edges.length, hi1⟩, false),
          Dart.vertex (G := lastEdgeGraph G u v) (⟨G.edges.length, hi1⟩, true)) :=
        hg1.symm.trans h1
      have h2' : (v, u) = (Dart.vertex (G := lastEdgeGraph G v u) (⟨G.edges.length, hi2⟩, false),
          Dart.vertex (G := lastEdgeGraph G v u) (⟨G.edges.length, hi2⟩, true)) :=
        hg2.symm.trans h2
      simp only [e, Equiv.coe_fn_mk, ↓reduceIte]
      cases b
      · exact (congrArg Prod.snd h2').symm.trans (congrArg Prod.fst h1')
      · exact (congrArg Prod.fst h2').symm.trans (congrArg Prod.snd h1')
    · have hi' : i < G.edges.length + 1 := by simpa [lastEdgeGraph] using hi
      have hlt : i < G.edges.length := by omega
      have hg1 : (lastEdgeGraph G u v).edges[i]'hi1 = G.edges[i]'hlt := by
        simpa [lastEdgeGraph] using List.getElem_append_left (bs := [(u, v)]) hlt
      have hg2 : (lastEdgeGraph G v u).edges[i]'hi2 = G.edges[i]'hlt := by
        simpa [lastEdgeGraph] using List.getElem_append_left (bs := [(v, u)]) hlt
      have hpair : (Dart.vertex (G := lastEdgeGraph G v u) (⟨i, hi2⟩, false),
          Dart.vertex (G := lastEdgeGraph G v u) (⟨i, hi2⟩, true)) =
          (Dart.vertex (G := lastEdgeGraph G u v) (⟨i, hi1⟩, false),
          Dart.vertex (G := lastEdgeGraph G u v) (⟨i, hi1⟩, true)) := by
        rw [← h1, ← h2]
        exact hg2.trans hg1.symm
      simp only [e, Equiv.coe_fn_mk, hlast, ↓reduceIte]
      cases b
      · exact congrArg Prod.fst hpair
      · exact congrArg Prod.snd hpair
  have hrev : ∀ d : Dart (lastEdgeGraph G u v), e d.reverse = (e d).reverse := by
    rintro ⟨i, b⟩
    simp only [e, Equiv.coe_fn_mk, Dart.reverse]
    split_ifs <;> simp
  exact isPlanar_of_dartEquiv hG hH hP e
    (fun a b => by rw [hv_eq a, hv_eq b]) hrev

/-- Deleting the last edge of a valid planar graph preserves planarity. -/
private theorem isPlanar_deleteLastEdge {G : Graph} {u v : ℕ}
    (hH : ValidGraph (lastEdgeGraph G u v)) (hP : IsPlanar (lastEdgeGraph G u v)) :
    IsPlanar G := by
  have hG : ValidGraph G := ValidGraph.of_incidence_sub
    (endpoints_declared_deleteLastEdge hH.incidence_sub)
  rw [isPlanar_iff_exists_numericalGenusZero hG]
  obtain ⟨r, hr⟩ := (isPlanar_iff_exists_numericalGenusZero hH).mp hP
  exact ⟨r.deleteLastEdge, r.numericalGenusZero_deleteLastEdge hH.incidence_sub hr⟩

/-- Helper: `l[i] :: l.eraseIdx i` is a permutation of `l`. -/
private theorem list_perm_cons_eraseIdx {α : Type*} :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length), (l[i] :: l.eraseIdx i).Perm l
  | [], _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: _, 0, _ => List.Perm.refl _
  | x :: xs, k + 1, hi =>
    have hk : k < xs.length := by simpa using hi
    (List.Perm.swap _ _ _).trans ((list_perm_cons_eraseIdx xs hk).cons x)

/-- Helper: splitting a list at index `i`. -/
private theorem list_eq_take_append_getElem_cons_drop {α : Type*} :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length),
      l = l.take i ++ l[i] :: l.drop (i + 1)
  | [], _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: _, 0, _ => rfl
  | x :: xs, k + 1, hi => by
    simp [List.take_succ_cons, List.drop_succ_cons]

/-- Deleting one edge at index `i` preserves planarity. -/
theorem isPlanar_eraseIdx_edge {G : Graph} (hG : ValidGraph G) (hP : IsPlanar G)
    (i : Fin G.edges.length) :
    IsPlanar ⟨G.vertices, G.edges.eraseIdx i.val⟩ := by
  let a := G.edges[i]
  let G' : Graph := ⟨G.vertices, G.edges.eraseIdx i.val⟩
  have hperm : G.edges.Perm (lastEdgeGraph G' a.1 a.2).edges := by
    have h1 : (a :: G.edges.eraseIdx i.val).Perm G.edges :=
      list_perm_cons_eraseIdx G.edges i.isLt
    have h2 : (a :: G.edges.eraseIdx i.val).Perm (G.edges.eraseIdx i.val ++ [a]) :=
      (List.perm_append_singleton a _).symm
    exact h1.symm.trans h2
  have hVlast : ValidGraph (lastEdgeGraph G' a.1 a.2) := by
    rw [validGraph_iff] at hG ⊢
    intro e he
    exact hG e (hperm.mem_iff.mpr he)
  exact isPlanar_deleteLastEdge hVlast (isPlanar_of_edge_perm hG hVlast hperm hP)

/-- Deleting arbitrary edges (taking any sublist of edges) preserves planarity. -/
theorem isPlanar_of_sublist_edges {G : Graph} {es : List (ℕ × ℕ)}
    (hG : ValidGraph G) (hsub : es <+ G.edges) (hP : IsPlanar G) :
    IsPlanar ⟨G.vertices, es⟩ := by
  have hrec : ∀ (n : ℕ) (E₁ E₂ : List (ℕ × ℕ)), E₂.length - E₁.length = n →
      E₁ <+ E₂ → ValidGraph ⟨G.vertices, E₂⟩ → IsPlanar ⟨G.vertices, E₂⟩ →
      IsPlanar ⟨G.vertices, E₁⟩ := by
    intro n
    induction n with
    | zero =>
      intro E₁ E₂ hdiff hsub _ hP
      have hlen : E₁.length = E₂.length := by
        have := hsub.length_le
        omega
      have heq : E₁ = E₂ := hsub.eq_of_length hlen
      exact heq ▸ hP
    | succ k ih =>
      intro E₁ E₂ hdiff hsub hV hP
      have hfind : ∀ (A B : List (ℕ × ℕ)), A <+ B → A.length < B.length →
          ∃ i : Fin B.length, A <+ B.eraseIdx i.val := by
        intro A B hAB
        induction hAB with
        | slnil => intro hlt; exact (Nat.lt_irrefl 0 hlt).elim
        | @cons a l₁ l₂ h _ =>
          intro _
          exact ⟨⟨0, Nat.succ_pos _⟩, by simpa using h⟩
        | @cons_cons l₁ l₂ a _ ihAB =>
          intro hlt
          have hlt' : l₁.length < l₂.length := by simp only [List.length_cons] at hlt; omega
          obtain ⟨i, hi⟩ := ihAB hlt'
          exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, by simpa using hi.cons_cons a⟩
      have hlt : E₁.length < E₂.length := by
        have := hsub.length_le
        omega
      obtain ⟨i, hi⟩ := hfind E₁ E₂ hsub hlt
      have hP' : IsPlanar ⟨G.vertices, E₂.eraseIdx i.val⟩ :=
        isPlanar_eraseIdx_edge (G := ⟨G.vertices, E₂⟩) hV hP i
      have hV' : ValidGraph ⟨G.vertices, E₂.eraseIdx i.val⟩ := by
        rw [validGraph_iff] at hV ⊢
        intro e he
        exact hV e (List.mem_of_mem_eraseIdx he)
      have hdiff' : (E₂.eraseIdx i.val).length - E₁.length = k := by
        rw [List.length_eraseIdx_of_lt i.isLt]
        omega
      exact ih E₁ (E₂.eraseIdx i.val) hdiff' hi hV' hP'
  exact hrec (G.edges.length - es.length) es G.edges rfl hsub hG hP

/-! ### Induced Subgraphs -/

/-- The induced sub-multidigraph `G[U]` on vertex subset `U : Finset ℕ`. -/
@[expose] noncomputable def inducedGraph (G : Graph) (U : Finset ℕ) : Graph :=
  ⟨U.toList, G.edges.filter fun e => decide (e.1 ∈ U ∧ e.2 ∈ U)⟩

/-- Vertices of `inducedGraph G U`. -/
theorem inducedGraph_vertices (G : Graph) (U : Finset ℕ) :
    (inducedGraph G U).vertices = U.toList := rfl

/-- Edges of `inducedGraph G U`. -/
theorem inducedGraph_edges (G : Graph) (U : Finset ℕ) :
    (inducedGraph G U).edges = G.edges.filter fun e => decide (e.1 ∈ U ∧ e.2 ∈ U) := rfl

/-- `inducedGraph G U` is always valid. -/
theorem validGraph_inducedGraph (G : Graph) (U : Finset ℕ) :
    ValidGraph (inducedGraph G U) := by
  rw [validGraph_iff]
  intro e he
  simp only [inducedGraph, List.mem_filter, decide_eq_true_eq] at he
  exact ⟨Finset.mem_toList.mpr he.2.1, Finset.mem_toList.mpr he.2.2⟩

/-- Taking an induced sub-multidigraph preserves planarity. -/
theorem isPlanar_inducedGraph {G : Graph} (hG : ValidGraph G) (hP : IsPlanar G) (U : Finset ℕ) :
    IsPlanar (inducedGraph G U) := by
  have hsub : (inducedGraph G U).edges <+ G.edges := List.filter_sublist
  have hPmid : IsPlanar ⟨G.vertices, (inducedGraph G U).edges⟩ :=
    isPlanar_of_sublist_edges hG hsub hP
  have hVmid : ValidGraph ⟨G.vertices, (inducedGraph G U).edges⟩ := by
    rw [validGraph_iff] at hG ⊢
    intro e he
    exact hG e (hsub.subset he)
  exact isPlanar_of_edges_eq hVmid (validGraph_inducedGraph G U) rfl hPmid

/-! ### Non-Loop Edge Contraction and Contraction of Weakly Connected Subgraphs -/

/-- Contracting the last edge `(u, v)` (`u ≠ v`) into `v` preserves planarity. -/
private theorem isPlanar_contractLastEdge {G : Graph} {u v : ℕ} (huv : u ≠ v)
    (hH : ValidGraph (lastEdgeGraph G u v)) (hP : IsPlanar (lastEdgeGraph G u v)) :
    IsPlanar (contractLastEdgeGraph G u v) := by
  have hC : ValidGraph (contractLastEdgeGraph G u v) := ValidGraph.of_incidence_sub
    (endpoints_declared_contractLastEdge hH.incidence_sub)
  rw [isPlanar_iff_exists_numericalGenusZero hC]
  obtain ⟨r, hr⟩ := (isPlanar_iff_exists_numericalGenusZero hH).mp hP
  exact ⟨r.contractLastEdge huv, r.numericalGenusZero_contractLastEdge huv hH.incidence_sub hr⟩

/-- Contracting an arbitrary non-loop edge at index `i` so that endpoint `u` is merged into `v`
(regardless of whether edge `i` is oriented `(u, v)` or `(v, u)`) preserves planarity. -/
private theorem isPlanar_contractEdge_to {G : Graph} (hG : ValidGraph G) (hP : IsPlanar G)
    (i : Fin G.edges.length) {u v : ℕ} (huv : u ≠ v)
    (he : (G.edges[i] = (u, v)) ∨ (G.edges[i] = (v, u))) :
    IsPlanar (contractLastEdgeGraph ⟨G.vertices, G.edges.eraseIdx i.val⟩ u v) := by
  let a := G.edges[i]
  let G' : Graph := ⟨G.vertices, G.edges.eraseIdx i.val⟩
  have hperm : G.edges.Perm (lastEdgeGraph G' a.1 a.2).edges := by
    have h1 : (a :: G.edges.eraseIdx i.val).Perm G.edges :=
      list_perm_cons_eraseIdx G.edges i.isLt
    have h2 : (a :: G.edges.eraseIdx i.val).Perm (G.edges.eraseIdx i.val ++ [a]) :=
      (List.perm_append_singleton a _).symm
    exact h1.symm.trans h2
  have hVa : ValidGraph (lastEdgeGraph G' a.1 a.2) := by
    rw [validGraph_iff] at hG ⊢
    intro e hm
    exact hG e (hperm.mem_iff.mpr hm)
  have hPa : IsPlanar (lastEdgeGraph G' a.1 a.2) := isPlanar_of_edge_perm hG hVa hperm hP
  rcases he with ha | ha
  · have hEq : lastEdgeGraph G' a.1 a.2 = lastEdgeGraph G' u v := by
      simp [lastEdgeGraph, a, ha]
    rw [hEq] at hVa hPa
    exact isPlanar_contractLastEdge huv hVa hPa
  · have hEq : lastEdgeGraph G' a.1 a.2 = lastEdgeGraph G' v u := by
      simp [lastEdgeGraph, a, ha]
    rw [hEq] at hVa hPa
    have hPswap : IsPlanar (lastEdgeGraph G' u v) := isPlanar_swap_lastEdge hVa hPa
    have hVswap : ValidGraph (lastEdgeGraph G' u v) := by
      rw [validGraph_iff] at hVa ⊢
      intro e hm
      simp only [lastEdgeGraph, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm' | rfl
      · exact hVa e (by simp [lastEdgeGraph, hm'])
      · have hvu := hVa (v, u) (by simp [lastEdgeGraph])
        exact ⟨hvu.2, hvu.1⟩
    exact isPlanar_contractLastEdge huv hVswap hPswap

/-- The multigraph obtained by contracting all vertices in `S : Finset ℕ` into a single vertex `r`,
deleting every edge with both endpoints in `S` and redirecting endpoints in `S` to `r`. -/
@[expose] def contractVerticesGraph (G : Graph) (S : Finset ℕ) (r : ℕ) : Graph :=
  let f : ℕ → ℕ := fun v => if v ∈ S then r else v
  ⟨G.vertices.map f,
    (G.edges.filter fun e => decide (¬ (e.1 ∈ S ∧ e.2 ∈ S))).map (Prod.map f f)⟩

/-- Vertices of `contractVerticesGraph G S r`. -/
theorem contractVerticesGraph_vertices (G : Graph) (S : Finset ℕ) (r : ℕ) :
    (contractVerticesGraph G S r).vertices = G.vertices.map (fun v => if v ∈ S then r else v) :=
  rfl

/-- Edges of `contractVerticesGraph G S r`. -/
theorem contractVerticesGraph_edges (G : Graph) (S : Finset ℕ) (r : ℕ) :
    (contractVerticesGraph G S r).edges =
      (G.edges.filter fun e => decide (¬ (e.1 ∈ S ∧ e.2 ∈ S))).map
        (Prod.map (fun v => if v ∈ S then r else v) (fun v => if v ∈ S then r else v)) := rfl

/-- `contractVerticesGraph G S r` is valid whenever `G` is valid. -/
theorem validGraph_contractVerticesGraph {G : Graph} (hG : ValidGraph G)
    (S : Finset ℕ) (r : ℕ) :
    ValidGraph (contractVerticesGraph G S r) := by
  rw [validGraph_iff] at hG ⊢
  intro e he
  simp only [contractVerticesGraph, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨e₀, ⟨he₀, -⟩, rfl⟩ := he
  exact ⟨List.mem_map_of_mem (hG e₀ he₀).1, List.mem_map_of_mem (hG e₀ he₀).2⟩

/-- Helper: contracting a single vertex `u ∈ S \ {r}` into `r` along a non-loop edge commutes with
`contractVerticesGraph`. -/
private theorem contractVerticesGraph_after_step (G : Graph) (S : Finset ℕ) (r u : ℕ)
    (hr : r ∈ S) (hu : u ∈ S) (hur : u ≠ r) (i : Fin G.edges.length)
    (hi : (G.edges[i] = (u, r)) ∨ (G.edges[i] = (r, u))) :
    let G₁ := contractLastEdgeGraph ⟨G.vertices, G.edges.eraseIdx i.val⟩ u r
    (contractVerticesGraph G S r).edges = (contractVerticesGraph G₁ (S.erase u) r).edges := by
  intro G₁
  have hcomp : ∀ x : ℕ, (if Function.update id u r x ∈ S.erase u then r
      else Function.update id u r x) = (if x ∈ S then r else x) := by
    intro x
    by_cases hxu : x = u
    · subst hxu
      simp [Function.update_self, hu]
    · simp [hxu]
  have hpred : ∀ p : ℕ × ℕ,
      (¬ (Function.update id u r p.1 ∈ S.erase u ∧ Function.update id u r p.2 ∈ S.erase u)) ↔
        ¬ (p.1 ∈ S ∧ p.2 ∈ S) := by
    intro ⟨a, b⟩
    have hmem : ∀ x, Function.update id u r x ∈ S.erase u ↔ x ∈ S := by
      intro x
      by_cases hxu : x = u
      · subst hxu
        simp [Function.update_self, Finset.mem_erase, hur.symm, hr, hu]
      · simp [hxu]
    simp only [hmem]
  have hskip : G.edges[i].1 ∈ S ∧ G.edges[i].2 ∈ S := by
    rcases hi with h | h <;> simp [h, hu, hr]
  have hfilter_erase :
      (G.edges.filter fun e => decide (¬ (e.1 ∈ S ∧ e.2 ∈ S))) =
        ((G.edges.eraseIdx i.val).filter fun e => decide (¬ (e.1 ∈ S ∧ e.2 ∈ S))) := by
    have hsplit : G.edges = G.edges.take i.val ++ G.edges[i] :: G.edges.drop (i.val + 1) :=
      list_eq_take_append_getElem_cons_drop G.edges i.isLt
    have herase : G.edges.eraseIdx i.val = G.edges.take i.val ++ G.edges.drop (i.val + 1) :=
      List.eraseIdx_eq_take_drop_succ G.edges i.val
    rw [herase]
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_append, List.filter_cons]
    have hf : decide (¬ (G.edges[i].1 ∈ S ∧ G.edges[i].2 ∈ S)) = false :=
      decide_eq_false (not_not.mpr hskip)
    rw [hf]
    rfl
  simp only [contractVerticesGraph, G₁, contractLastEdgeGraph, Graph.relabel, List.filter_map,
    List.map_map]
  rw [hfilter_erase]
  have hfilt : (List.filter ((fun e : ℕ × ℕ => decide (¬ (e.1 ∈ S.erase u ∧ e.2 ∈ S.erase u))) ∘
      Prod.map (Function.update id u r) (Function.update id u r)) (G.edges.eraseIdx i.val)) =
      (List.filter (fun e => decide (¬ (e.1 ∈ S ∧ e.2 ∈ S))) (G.edges.eraseIdx i.val)) := by
    refine List.filter_congr fun p _ => ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, decide_eq_decide]
    exact hpred p
  rw [hfilt]
  refine List.map_congr_left fun ⟨a, b⟩ _ => ?_
  exact Prod.ext (hcomp a).symm (hcomp b).symm

/-- Contracting a weakly connected vertex set `S` (connected by edges in `Tedges`, all with
endpoints in `S`) into a vertex `r ∈ S` preserves topological planarity. -/
theorem isPlanar_contractVerticesGraph {G : Graph} (hG : ValidGraph G) (hP : IsPlanar G)
    {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) (hSsub : ∀ v ∈ S, v ∈ G.vertices)
    (Tedges : Finset (Fin G.edges.length))
    (hTin : ∀ e ∈ Tedges, (G.edges[e]).1 ∈ S ∧ (G.edges[e]).2 ∈ S)
    (hconn : ∀ v ∈ S, WeaklyReachable G Tedges r v) :
    IsPlanar (contractVerticesGraph G S r) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing G S Tedges with
  | ind n ih =>
    by_cases hle : S.card ≤ 1
    · have hSeq : S = {r} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hr, fun v hv => by
          by_contra hne
          have htwo : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨v, hv, r, hr, hne⟩
          omega⟩
      subst hSeq
      have hedges : (contractVerticesGraph G {r} r).edges =
          G.edges.filter (fun e => decide (¬ (e.1 = r ∧ e.2 = r))) := by
        simp only [contractVerticesGraph, Finset.mem_singleton]
        have hmap_id : ∀ p ∈ G.edges.filter (fun e => decide (¬ (e.1 = r ∧ e.2 = r))),
            Prod.map (fun v => if v = r then r else v) (fun v => if v = r then r else v) p = p :=
          fun ⟨a, b⟩ _ => by
            ext <;> dsimp only [Prod.map] <;> split_ifs with h <;> simp [h]
        rw [List.map_congr_left (g := id) hmap_id, List.map_id]
      have hsub : (contractVerticesGraph G {r} r).edges <+ G.edges := by
        rw [hedges]; exact List.filter_sublist
      have hPmid : IsPlanar ⟨G.vertices, (contractVerticesGraph G {r} r).edges⟩ :=
        isPlanar_of_sublist_edges hG hsub hP
      have hVmid : ValidGraph ⟨G.vertices, (contractVerticesGraph G {r} r).edges⟩ := by
        rw [validGraph_iff] at hG ⊢
        intro e he
        exact hG e (hsub.subset he)
      exact isPlanar_of_edges_eq hVmid (validGraph_contractVerticesGraph hG {r} r) rfl hPmid
    · have hgt : 1 < S.card := by omega
      obtain ⟨w, hwS, hwr⟩ : ∃ w ∈ S, w ≠ r := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        by_cases har : a = r
        · exact ⟨b, hb, fun hbr => hab (har.trans hbr.symm)⟩
        · exact ⟨a, ha, har⟩
      have hex_adj : ∃ e ∈ Tedges, ∃ u ∈ S, u ≠ r ∧
          ((G.edges[e] = (u, r)) ∨ (G.edges[e] = (r, u))) := by
        have hstep : ∀ {a b : ℕ}, WeaklyReachable G Tedges a b → a = r → b ≠ r →
            ∃ e ∈ Tedges, ∃ u, u ≠ r ∧ ((G.edges[e] = (u, r)) ∨ (G.edges[e] = (r, u))) := by
          intro a b hab
          induction hab with
          | refl => intro ha hb; exact (hb ha).elim
          | @tail y z _ hyz ihw =>
            intro ha hzr
            by_cases hyr : y = r
            · subst hyr
              rcases hyz with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact ⟨e, he, z, hzr, Or.inr (Prod.ext h1 h2)⟩
              · exact ⟨e, he, z, hzr, Or.inl (Prod.ext h1 h2)⟩
            · exact ihw ha hyr
        obtain ⟨e, he, u, hur, hdir⟩ := hstep (hconn w hwS) rfl hwr
        have huS : u ∈ S := by
          rcases hdir with h | h
          · have h1 := (hTin e he).1; rw [h] at h1; exact h1
          · have h2 := (hTin e he).2; rw [h] at h2; exact h2
        exact ⟨e, he, u, huS, hur, hdir⟩
      obtain ⟨i, hiT, u, huS, hur, hi_eq⟩ := hex_adj
      let G₁ := contractLastEdgeGraph ⟨G.vertices, G.edges.eraseIdx i.val⟩ u r
      have hP₁ : IsPlanar G₁ := isPlanar_contractEdge_to hG hP i hur hi_eq
      have hV₁ : ValidGraph G₁ := by
        rw [validGraph_iff] at hG ⊢
        intro e he
        simp only [G₁, contractLastEdgeGraph, Graph.relabel, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have he₀G : e₀ ∈ G.edges := List.mem_of_mem_eraseIdx he₀
        exact ⟨List.mem_map_of_mem (hG e₀ he₀G).1, List.mem_map_of_mem (hG e₀ he₀G).2⟩
      let S₁ : Finset ℕ := S.erase u
      have hr₁ : r ∈ S₁ := Finset.mem_erase.mpr ⟨hur.symm, hr⟩
      have hS₁sub : ∀ v ∈ S₁, v ∈ G₁.vertices := by
        intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hvu, hvS⟩
        simp only [G₁, contractLastEdgeGraph, Graph.relabel, List.mem_map]
        exact ⟨v, hSsub v hvS, by simp [Function.update_of_ne hvu]⟩
      let mapEdge : {j : Fin G.edges.length // j ≠ i} → Fin G₁.edges.length := fun j =>
        let idx := if j.val.val < i.val then j.val.val else j.val.val - 1
        ⟨idx, by
          have hlen : G₁.edges.length = G.edges.length - 1 := by
            simp [G₁, contractLastEdgeGraph, Graph.relabel, List.length_eraseIdx_of_lt i.isLt]
          have hne : j.val.val ≠ i.val := fun h => j.property (Fin.ext h)
          have hlt := j.val.isLt
          have hilt := i.isLt
          dsimp only [idx]
          split_ifs <;> omega⟩
      have mapEdge_eq : ∀ (j : {j : Fin G.edges.length // j ≠ i}),
          G₁.edges[mapEdge j] =
            Prod.map (Function.update id u r) (Function.update id u r) G.edges[j.val] := by
        intro j
        have hne : j.val.val ≠ i.val := fun h => j.property (Fin.ext h)
        have hlt_erase : (mapEdge j).val < (G.edges.eraseIdx i.val).length := by
          simpa [G₁, contractLastEdgeGraph, Graph.relabel] using (mapEdge j).isLt
        have hmap : G₁.edges[mapEdge j] =
            Prod.map (Function.update id u r) (Function.update id u r)
              ((G.edges.eraseIdx i.val)[(mapEdge j).val]'hlt_erase) :=
          List.getElem_map (f := Prod.map (Function.update id u r) (Function.update id u r))
        rw [hmap]
        congr 1
        rw [List.getElem_eraseIdx]
        by_cases hlt : j.val.val < i.val
        · have hm : (mapEdge j).val = j.val.val := by simp [mapEdge, hlt]
          simp [hm, hlt]
        · have hm : (mapEdge j).val = j.val.val - 1 := by simp [mapEdge, hlt]
          have hnot : ¬ j.val.val - 1 < i.val := by omega
          have hadd : j.val.val - 1 + 1 = j.val.val := by omega
          simp [hm, hnot, hadd]
      let T₁ : Finset (Fin G₁.edges.length) :=
        (Tedges.erase i).attach.image fun j => mapEdge ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
      have hT₁in : ∀ e ∈ T₁, (G₁.edges[e]).1 ∈ S₁ ∧ (G₁.edges[e]).2 ∈ S₁ := by
        intro e he
        obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp he
        rw [mapEdge_eq]
        have hjT : j ∈ Tedges := (Finset.mem_erase.mp hj).2
        have hupd : ∀ x ∈ S, Function.update id u r x ∈ S₁ := by
          intro x hx
          by_cases hxu : x = u
          · subst hxu; simp [Function.update_self, hr₁]
          · simp [S₁, hxu, hx]
        exact ⟨hupd _ (hTin j hjT).1, hupd _ (hTin j hjT).2⟩
      have hconn₁ : ∀ v ∈ S₁, WeaklyReachable G₁ T₁ r v := by
        have hmap_reach : ∀ {a b : ℕ}, WeaklyReachable G Tedges a b →
            WeaklyReachable G₁ T₁ (Function.update id u r a) (Function.update id u r b) := by
          intro a b hab
          induction hab with
          | refl => exact WeaklyReachable.refl _ _ _
          | @tail y z _ hyz ihw =>
            refine ihw.trans ?_
            rcases hyz with ⟨j, hjT, hdir⟩
            by_cases hji : j = i
            · subst hji
              have hup : Function.update id u r y = Function.update id u r z := by
                rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi_eq with hi' | hi'
                · rw [← h1, ← h2, hi']; simp [Function.update_self, Function.update_of_ne hur.symm]
                · rw [← h1, ← h2, hi']; simp [Function.update_self, Function.update_of_ne hur.symm]
                · rw [← h1, ← h2, hi']; simp [Function.update_self, Function.update_of_ne hur.symm]
                · rw [← h1, ← h2, hi']; simp [Function.update_self, Function.update_of_ne hur.symm]
              rw [hup]
              exact WeaklyReachable.refl _ _ _
            · have hj' : j ∈ Tedges.erase i := Finset.mem_erase.mpr ⟨hji, hjT⟩
              have heT₁ : mapEdge ⟨j, hji⟩ ∈ T₁ :=
                Finset.mem_image.mpr ⟨⟨j, hj'⟩, Finset.mem_attach _ _, rfl⟩
              have heq := mapEdge_eq ⟨j, hji⟩
              refine Relation.ReflTransGen.single ⟨mapEdge ⟨j, hji⟩, heT₁, ?_⟩
              rw [heq]
              rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg (Function.update id u r) h1,
                  congrArg (Function.update id u r) h2⟩
              · exact Or.inr ⟨congrArg (Function.update id u r) h1,
                  congrArg (Function.update id u r) h2⟩
        intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hvu, hvS⟩
        have h := hmap_reach (hconn v hvS)
        simpa [Function.update_of_ne hur.symm, Function.update_of_ne hvu] using h
      have hcard₁ : S₁.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem huS
      have hPcontract₁ : IsPlanar (contractVerticesGraph G₁ S₁ r) :=
        ih S₁.card hcard₁ hV₁ hP₁ hr₁ hS₁sub T₁ hT₁in hconn₁ rfl
      have hedges_eq := contractVerticesGraph_after_step G S r u hr huS hur i hi_eq
      exact isPlanar_of_edges_eq
        (validGraph_contractVerticesGraph hV₁ S₁ r)
        (validGraph_contractVerticesGraph hG S r)
        hedges_eq.symm hPcontract₁

end Papers.arxiv_2302_04747
