module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.TSP.Walk
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the Covering Canadian Traveller Problem

This module formalizes the problem models from Section 3 (Preliminaries) of
Niklas Hahn and Michalis Xefteris, *The Covering Canadian Traveller Problem Revisited*
(`arXiv:2304.14319`):

* complete metric graphs (`CompleteMetricGraph`),
* closed covering walks and offline optimal tour cost (`IsCoveringWalk`, `optTourCost`),
* Hamiltonian tours and metric TSP approximation algorithms (`IsHamiltonianTour`, `tourCost`,
  `MetricTSPAlg`),
* the Online Graph Exploration problem (`ExplorationInstance`, `OnlineExplorationAlg`), and
* the Covering Canadian Traveller Problem (`CCTPInstance`, `OnlineCCTPAlg`).

Walk lengths and shortest-path distances reuse `SimpleGraph.walkLength` and
`SimpleGraph.vertexDist` from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph`.
Online algorithms enforce genuine online causality: at every step `t`, the next move (or
termination) depends only on the walk prefix and the edges incident to already-visited vertices.
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph

/-! ### Complete metric graphs -/

/-- A complete undirected graph on `V` equipped with a symmetric nonnegative metric cost function
satisfying the triangle inequality. -/
@[ext]
structure CompleteMetricGraph (V : Type*) where
  /-- Edge cost (length) between any two vertices. -/
  cost : V → V → ℝ
  /-- Every edge cost is nonnegative. -/
  cost_nonneg : ∀ u v, 0 ≤ cost u v
  /-- Self-cost is zero. -/
  cost_self : ∀ u, cost u u = 0
  /-- Edge costs are symmetric. -/
  cost_symm : ∀ u v, cost u v = cost v u
  /-- Edge costs satisfy the triangle inequality. -/
  cost_triangle : ∀ u v w, cost u w ≤ cost u v + cost v w

namespace CompleteMetricGraph

variable {V : Type*} (M : CompleteMetricGraph V)

/-- Edge cost viewed as a function on unordered vertex pairs `Sym2 V`. -/
@[expose] def edgeWeight : Sym2 V → ℝ :=
  Sym2.lift ⟨M.cost, M.cost_symm⟩

@[simp]
theorem edgeWeight_mk (u v : V) : M.edgeWeight s(u, v) = M.cost u v :=
  rfl

theorem edgeWeight_nonneg (e : Sym2 V) : 0 ≤ M.edgeWeight e := by
  induction e using Sym2.ind with
  | _ u v => exact M.cost_nonneg u v

end CompleteMetricGraph

/-! ### Covering walks and offline optimal tour cost -/

/-- A closed walk in `G` starting and ending at `s` that visits every vertex of `V`. -/
@[expose] def IsCoveringWalk {V : Type*} (G : SimpleGraph V) (s : V) (W : G.Walk s s) : Prop :=
  ∀ v : V, v ∈ W.support

/-- Every finite connected graph admits a closed covering walk starting and ending at any
vertex `s`. -/
theorem exists_isCoveringWalk {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (s : V) :
    ∃ W : G.Walk s s, IsCoveringWalk G s W := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ L : List V, ∃ W : G.Walk s s, ∀ v ∈ L, v ∈ W.support by
    obtain ⟨W, hW⟩ := h Finset.univ.toList
    exact ⟨W, fun v ↦ hW v (Finset.mem_toList.mpr (Finset.mem_univ v))⟩
  intro L
  induction L with
  | nil => exact ⟨Walk.nil, fun _ h ↦ nomatch h⟩
  | cons a L ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨p⟩ := hconn s a
    refine ⟨(p.append p.reverse).append W, fun v hv ↦ ?_⟩
    rw [Walk.mem_support_append_iff]
    rcases List.mem_cons.mp hv with rfl | hvL
    · left
      rw [Walk.mem_support_append_iff]
      exact Or.inl p.end_mem_support
    · exact Or.inr (hW v hvL)

/-- The offline optimal cost of a closed covering walk in `(G, w)` starting and ending at `s`. -/
noncomputable def optTourCost {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (s : V) : ℝ :=
  sInf { c : ℝ | ∃ W : G.Walk s s, IsCoveringWalk G s W ∧ walkLength w W = c }

/-- Any closed covering walk upper-bounds `optTourCost`. -/
theorem optTourCost_le {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {s : V}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {W : G.Walk s s} (hW : IsCoveringWalk G s W) :
    optTourCost G w s ≤ walkLength w W := by
  refine csInf_le ⟨0, ?_⟩ ⟨W, hW, rfl⟩
  rintro _ ⟨W', -, rfl⟩
  exact walkLength_nonneg w hw W'

/-- The optimal tour cost is nonnegative when edge weights are nonnegative. -/
theorem optTourCost_nonneg {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {s : V}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) :
    0 ≤ optTourCost G w s := by
  by_cases hne :
      { c : ℝ | ∃ W : G.Walk s s, IsCoveringWalk G s W ∧ walkLength w W = c }.Nonempty
  · exact le_csInf hne fun _ ⟨W, _, hW⟩ ↦ hW ▸ walkLength_nonneg w hw W
  · rw [optTourCost, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Any uniform lower bound on all closed covering walks is a lower bound on `optTourCost`. -/
theorem le_optTourCost {V : Type*} [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {s : V}
    (hconn : G.Connected) {c : ℝ}
    (hc : ∀ W : G.Walk s s, IsCoveringWalk G s W → c ≤ walkLength w W) :
    c ≤ optTourCost G w s := by
  obtain ⟨W₀, hW₀⟩ := exists_isCoveringWalk hconn s
  exact le_csInf ⟨_, W₀, hW₀, rfl⟩ fun _ ⟨W, hW, hlen⟩ ↦ hlen ▸ hc W hW

/-- Mapping a walk into a supergraph preserves its `walkLength`. -/
theorem walkLength_mapLe {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) (w : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) :
    walkLength w (p.mapLe hle) = walkLength w p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [Walk.mapLe, Walk.map_cons, walkLength_cons, ih]
    rfl

/-- Adding edges can only decrease `optTourCost`. -/
theorem optTourCost_mono_graph {V : Type*} [Finite V] {G H : SimpleGraph V} (hle : G ≤ H)
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ w s(a, b))
    (hG : G.Connected) (s : V) :
    optTourCost H w s ≤ optTourCost G w s := by
  refine le_optTourCost hG fun W hW ↦ ?_
  have hcov : IsCoveringWalk H s (W.mapLe hle) := by
    intro v
    rw [Walk.mapLe, Walk.support_map]
    exact List.mem_map.mpr ⟨v, hW v, rfl⟩
  exact (optTourCost_le hw hcov).trans_eq (walkLength_mapLe hle w W)

/-! ### Hamiltonian tours and metric TSP -/

/-- A Hamiltonian tour on `V` starting at `s`: a duplicate-free list visiting every vertex of `V`
whose first element is `s`. -/
@[expose] def IsHamiltonianTour {V : Type*} (s : V) (P : List V) : Prop :=
  P.Nodup ∧ (∀ v : V, v ∈ P) ∧ P.head? = some s

/-- The cyclic cost `c(v₀, v₁) + c(v₁, v₂) + ⋯ + c(vₖ, v₀)` of a closed vertex list `P` in a
complete metric graph `M`. Mirrors `Cslib.Algorithms.Lean.TSP.cycleCost` over `ℝ`. -/
@[expose] def tourCost {V : Type*} (M : CompleteMetricGraph V) (P : List V) : ℝ :=
  (List.zipWith M.cost P (P.rotate 1)).sum

theorem tourCost_nil {V : Type*} (M : CompleteMetricGraph V) : tourCost M [] = 0 :=
  rfl

theorem tourCost_singleton {V : Type*} (M : CompleteMetricGraph V) (a : V) :
    tourCost M [a] = 0 := by
  simp [tourCost, M.cost_self]

theorem tourCost_pair {V : Type*} (M : CompleteMetricGraph V) (a b : V) :
    tourCost M [a, b] = M.cost a b + M.cost b a := by
  simp [tourCost]

theorem tourCost_eq_sum_zip {V : Type*} (M : CompleteMetricGraph V) (P : List V) :
    tourCost M P = ((P.zip (P.rotate 1)).map fun p ↦ M.cost p.1 p.2).sum := by
  unfold tourCost
  rw [← List.map_uncurry_zip_eq_zipWith]
  rfl

theorem tourCost_cons_eq_sum_zipWith {V : Type*} (M : CompleteMetricGraph V)
    (a : V) (L : List V) :
    tourCost M (a :: L) = (List.zipWith M.cost (a :: L) (L ++ [a])).sum := by
  unfold tourCost
  rw [show (a :: L).rotate 1 = L ++ [a] by simp [List.rotate_cons_succ]]

theorem tourCost_eq_sum_getElem {V : Type*} (M : CompleteMetricGraph V)
    (l : List V) (hl : 0 < l.length) :
    tourCost M l = ∑ i : Fin l.length,
      M.cost l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ hl)) := by
  unfold tourCost
  have hlen : (List.zipWith M.cost l (l.rotate 1)).length = l.length := by simp
  rw [List.sum_eq_foldr]
  have hfn : List.zipWith M.cost l (l.rotate 1) =
      List.ofFn (fun i : Fin l.length ↦
        M.cost l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ hl))) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp [List.getElem_zipWith, List.getElem_rotate]
  rw [← List.sum_eq_foldr, hfn, List.sum_ofFn]

theorem tourCost_map {V W : Type*} (M : CompleteMetricGraph V) (M' : CompleteMetricGraph W)
    (f : V → W) (hf : ∀ u v, M.cost u v = M'.cost (f u) (f v)) (l : List V) :
    tourCost M l = tourCost M' (l.map f) := by
  unfold tourCost
  rw [← List.map_rotate, List.zipWith_map_left, List.zipWith_map_right]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_zipWith]
  exact hf _ _

theorem tourCost_nonneg {V : Type*} (M : CompleteMetricGraph V) (P : List V) :
    0 ≤ tourCost M P := by
  refine List.sum_nonneg ?_
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.getElem_zipWith]
  exact M.cost_nonneg _ _

theorem tourCost_rotate {V : Type*} (M : CompleteMetricGraph V) (P : List V) (k : ℕ) :
    tourCost M (P.rotate k) = tourCost M P := by
  unfold tourCost
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate,
    ← List.zipWith_rotate_distrib _ _ _ _ (List.length_rotate P 1).symm]
  exact (List.rotate_perm _ _).sum_eq

theorem tourCost_append_comm {V : Type*} (M : CompleteMetricGraph V) (A B : List V) :
    tourCost M (A ++ B) = tourCost M (B ++ A) := by
  rw [← tourCost_rotate M (A ++ B) A.length, List.rotate_append_length_eq]

private theorem sum_zipWith_append_singleton_real {V : Type*} (c : V → V → ℝ)
    (a x : V) (L : List V) :
    (List.zipWith c (x :: L) (L ++ [a])).sum = Cslib.Algorithms.Lean.TSP.walkCost c x L a := by
  induction L generalizing x with
  | nil => simp [Cslib.Algorithms.Lean.TSP.walkCost]
  | cons y L ih => simp [Cslib.Algorithms.Lean.TSP.walkCost, ih]

theorem tourCost_cons {V : Type*} (M : CompleteMetricGraph V) (a : V) (L : List V) :
    tourCost M (a :: L) = Cslib.Algorithms.Lean.TSP.walkCost M.cost a L a := by
  rw [tourCost, (List.rotate_cons_succ L a 0).trans (List.rotate_zero _),
    sum_zipWith_append_singleton_real]

/-- Shortcutting a walk in a complete metric graph does not increase its `walkCost`. -/
theorem walkCost_le_of_sublist {V : Type*} (M : CompleteMetricGraph V)
    {L₁ L₂ : List V} (h : L₁.Sublist L₂) (a b : V) :
    Cslib.Algorithms.Lean.TSP.walkCost M.cost a L₁ b ≤
      Cslib.Algorithms.Lean.TSP.walkCost M.cost a L₂ b := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons x _ ih =>
    refine (ih a).trans ?_
    rename_i l₁ l₂ _
    cases l₂ with
    | nil => exact M.cost_triangle a x b
    | cons y l₂ =>
      simp only [Cslib.Algorithms.Lean.TSP.walkCost]
      linarith [M.cost_triangle a x y]
  | cons_cons x _ ih =>
    simp only [Cslib.Algorithms.Lean.TSP.walkCost]
    linarith [ih x]

/-- Shortcutting a closed tour in a complete metric graph does not increase `tourCost`. -/
theorem tourCost_le_of_sublist {V : Type*} (M : CompleteMetricGraph V)
    {L₁ L₂ : List V} (h : L₁.Sublist L₂) :
    tourCost M L₁ ≤ tourCost M L₂ := by
  cases L₁ with
  | nil => exact tourCost_nonneg M L₂
  | cons a L =>
    obtain ⟨r₁, r₂, rfl, ha, hL⟩ := List.cons_sublist_iff.mp h
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
    have hrot : tourCost M (P ++ a :: Q ++ r₂) = tourCost M (a :: (Q ++ r₂ ++ P)) := by
      rw [List.append_assoc, tourCost_append_comm]
      simp
    rw [hrot, tourCost_cons, tourCost_cons]
    exact walkCost_le_of_sublist M
      ((hL.trans (List.sublist_append_right Q r₂)).trans (List.sublist_append_left _ P)) a a

/-- Decomposition of a walk in the complete graph `⊤` into `walkCost` along its support. -/
theorem walkCost_support_eq_walkLength {V : Type*} (M : CompleteMetricGraph V)
    {u v : V} (p : (⊤ : SimpleGraph V).Walk u v) :
    (∃ L : List V, p.support = u :: (L ++ [v]) ∧
      Cslib.Algorithms.Lean.TSP.walkCost M.cost u L v = walkLength M.edgeWeight p) ∨
    (u = v ∧ p.support = [u] ∧ walkLength M.edgeWeight p = 0) := by
  induction p with
  | nil => right; exact ⟨rfl, rfl, rfl⟩
  | @cons a b c hab q ih =>
    left
    rcases ih with ⟨L, hsup, hlen⟩ | ⟨rfl, hsup, hlen⟩
    · refine ⟨b :: L, ?_, ?_⟩
      · simp [hsup]
      · simp [Cslib.Algorithms.Lean.TSP.walkCost, hlen]
    · refine ⟨[], ?_, ?_⟩
      · simp [hsup]
      · simp [Cslib.Algorithms.Lean.TSP.walkCost, hlen]

/-- The `tourCost` of a deduplicated closed walk in `⊤` is at most its `walkLength`. -/
theorem tourCost_dedup_le_walkLength {V : Type*} [DecidableEq V] (M : CompleteMetricGraph V)
    {s : V} (W : (⊤ : SimpleGraph V).Walk s s) :
    tourCost M W.support.dedup ≤ walkLength M.edgeWeight W := by
  rcases walkCost_support_eq_walkLength M W with ⟨L, hsup, hlen⟩ | ⟨-, hsup, hlen⟩
  · rw [hsup, List.dedup_cons_of_mem (by simp)]
    calc tourCost M (L ++ [s]).dedup
        ≤ tourCost M (L ++ [s]) := tourCost_le_of_sublist M (List.dedup_sublist _)
      _ = tourCost M ([s] ++ L) := tourCost_append_comm M L [s]
      _ = walkLength M.edgeWeight W := by rw [List.singleton_append, tourCost_cons, hlen]
  · rw [hsup, hlen]
    simp [tourCost_singleton]

private def topWalkOfNodup {V : Type*} :
    (a : V) → (L : List V) → (b : V) → (a :: L).Nodup → b ∉ L → a ≠ b →
      (⊤ : SimpleGraph V).Walk a b
  | _, [], _, _, _, hab => Walk.cons hab Walk.nil
  | a, x :: L, b, hnd, hb, _ =>
    have hax : a ≠ x := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hxb : x ≠ b := fun h ↦ hb (h ▸ List.mem_cons_self)
    have hnd' : (x :: L).Nodup := (List.nodup_cons.mp hnd).2
    have hb' : b ∉ L := fun h ↦ hb (List.mem_cons_of_mem x h)
    Walk.cons hax (topWalkOfNodup x L b hnd' hb' hxb)

private theorem walkLength_topWalkOfNodup {V : Type*} (M : CompleteMetricGraph V) :
    ∀ (a : V) (L : List V) (b : V) (hnd : (a :: L).Nodup) (hb : b ∉ L) (hab : a ≠ b),
      walkLength M.edgeWeight (topWalkOfNodup a L b hnd hb hab) =
        Cslib.Algorithms.Lean.TSP.walkCost M.cost a L b
  | _, [], _, _, _, _ => by simp [topWalkOfNodup, Cslib.Algorithms.Lean.TSP.walkCost]
  | a, x :: L, b, hnd, hb, hab => by
    simp only [topWalkOfNodup, walkLength_cons, CompleteMetricGraph.edgeWeight_mk,
      Cslib.Algorithms.Lean.TSP.walkCost]
    congr 1
    exact walkLength_topWalkOfNodup M x L b _ _ _

private theorem support_topWalkOfNodup {V : Type*} :
    ∀ (a : V) (L : List V) (b : V) (hnd : (a :: L).Nodup) (hb : b ∉ L) (hab : a ≠ b),
      (topWalkOfNodup a L b hnd hb hab).support = a :: L ++ [b]
  | _, [], _, _, _, _ => rfl
  | a, x :: L, b, hnd, hb, hab => by
    simp only [topWalkOfNodup, Walk.support_cons, List.cons_append]
    congr 1
    exact support_topWalkOfNodup x L b _ _ _

/-- Every Hamiltonian tour on a complete metric graph induces a closed covering walk in `⊤` with
the same cost, hence `optTourCost (⊤) M.edgeWeight s ≤ tourCost M P`. -/
theorem optTourCost_top_le_tourCost {V : Type*} (M : CompleteMetricGraph V)
    {s : V} {P : List V} (hP : IsHamiltonianTour s P) :
    optTourCost (⊤ : SimpleGraph V) M.edgeWeight s ≤ tourCost M P := by
  obtain ⟨hnd, hcov, hhead⟩ := hP
  cases P with
  | nil => simp at hhead
  | cons a L =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases L with
    | nil =>
      have hcov' : IsCoveringWalk (⊤ : SimpleGraph V) a Walk.nil := by
        intro v
        have hv := hcov v
        simpa using hv
      exact (optTourCost_le (fun _ _ _ ↦ M.cost_nonneg _ _) hcov').trans_eq
        (by simp [tourCost_singleton])
    | cons x L' =>
      have hax : a ≠ x := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      have haL : a ∉ L' := fun h ↦ (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem x h)
      have hnd' : (x :: L').Nodup := (List.nodup_cons.mp hnd).2
      let W : (⊤ : SimpleGraph V).Walk a a :=
        Walk.cons hax (topWalkOfNodup x L' a hnd' haL hax.symm)
      have hWcov : IsCoveringWalk (⊤ : SimpleGraph V) a W := by
        intro v
        have hv := hcov v
        change v ∈ a :: (topWalkOfNodup x L' a hnd' haL hax.symm).support
        rw [support_topWalkOfNodup]
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_append_left _ hv')
      have hWlen : walkLength M.edgeWeight W = tourCost M (a :: x :: L') := by
        change M.cost a x + walkLength M.edgeWeight (topWalkOfNodup x L' a hnd' haL hax.symm) = _
        rw [walkLength_topWalkOfNodup, tourCost_cons]
        rfl
      exact (optTourCost_le (fun _ _ _ ↦ M.cost_nonneg _ _) hWcov).trans_eq hWlen

/-- A deterministic algorithm computing a Hamiltonian TSP tour on any finite complete metric graph
starting at a given vertex `s`. -/
structure MetricTSPAlg where
  /-- The Hamiltonian tour starting at `s`. -/
  tour : ∀ {n : ℕ}, CompleteMetricGraph (Fin n) → Fin n → List (Fin n)
  /-- The output is a Hamiltonian tour starting at `s`. -/
  isHamiltonian : ∀ {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n),
    IsHamiltonianTour s (tour M s)

/-- `A` is an `α`-approximation algorithm for metric TSP. -/
@[expose] def MetricTSPAlg.IsApprox (A : MetricTSPAlg) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ {n : ℕ} (M : CompleteMetricGraph (Fin n)) (s : Fin n),
    tourCost M (A.tour M s) ≤ α * optTourCost (⊤ : SimpleGraph (Fin n)) M.edgeWeight s

/-! ### Online Graph Exploration problem -/

/-- An instance of the Online Graph Exploration problem: a connected weighted undirected graph
with nonnegative edge weights and a starting vertex `start`. -/
@[ext]
structure ExplorationInstance (V : Type*) where
  /-- The underlying undirected simple graph. -/
  graph : SimpleGraph V
  /-- Edge weight (cost) function on unordered pairs of vertices. -/
  weight : Sym2 V → ℝ
  /-- Edge weights are nonnegative on edges of `graph`. -/
  weight_nonneg : ∀ ⦃u v : V⦄, graph.Adj u v → 0 ≤ weight s(u, v)
  /-- The graph is connected. -/
  connected : graph.Connected
  /-- The starting (and ending) vertex. -/
  start : V

namespace ExplorationInstance

variable {V : Type*}

/-- The offline optimal tour cost of an Online Graph Exploration instance. -/
@[expose] noncomputable def opt (I : ExplorationInstance V) : ℝ :=
  optTourCost I.graph I.weight I.start

theorem opt_nonneg (I : ExplorationInstance V) : 0 ≤ I.opt :=
  optTourCost_nonneg I.weight_nonneg

/-- Two exploration instances on `V` agree on all edges incident to every vertex in `visited`. -/
@[expose] def AgreesOn (I₁ I₂ : ExplorationInstance V) (visited : List V) : Prop :=
  ∀ u ∈ visited, ∀ v : V,
    (I₁.graph.Adj u v ↔ I₂.graph.Adj u v) ∧
    (I₁.graph.Adj u v → I₁.weight s(u, v) = I₂.weight s(u, v))

end ExplorationInstance

/-- A deterministic online algorithm for the Online Graph Exploration problem on finite labeled
graphs `Fin n`. At every step `t`, the next move (or termination) depends only on the walk prefix
and the edges and weights incident to vertices already visited. -/
structure OnlineExplorationAlg where
  /-- The closed walk executed by the algorithm on instance `I`. -/
  run : ∀ {n : ℕ} (I : ExplorationInstance (Fin n)), I.graph.Walk I.start I.start
  /-- The executed walk visits every vertex of the graph. -/
  covers : ∀ {n : ℕ} (I : ExplorationInstance (Fin n)),
    IsCoveringWalk I.graph I.start (run I)
  /-- Online causality: if two instances share the same start vertex, agree on the walk prefix
  up to step `t`, and agree on all edges incident to vertices visited up to step `t`, then they
  agree on step `t + 1` (including whether to halt). -/
  causal : ∀ {n : ℕ} (I₁ I₂ : ExplorationInstance (Fin n)) (t : ℕ),
    I₁.start = I₂.start →
    (run I₁).support.take (t + 1) = (run I₂).support.take (t + 1) →
    I₁.AgreesOn I₂ ((run I₁).support.take (t + 1)) →
    (run I₁).support.take (t + 2) = (run I₂).support.take (t + 2)

namespace OnlineExplorationAlg

/-- The total cost incurred by an exploration algorithm `A` on instance `I`. -/
@[expose] def cost (A : OnlineExplorationAlg) {n : ℕ} (I : ExplorationInstance (Fin n)) : ℝ :=
  walkLength I.weight (A.run I)

theorem cost_eq_walkLength (A : OnlineExplorationAlg) {n : ℕ} (I : ExplorationInstance (Fin n)) :
    A.cost I = walkLength I.weight (A.run I) :=
  rfl

theorem cost_nonneg (A : OnlineExplorationAlg) {n : ℕ} (I : ExplorationInstance (Fin n)) :
    0 ≤ A.cost I :=
  walkLength_nonneg I.weight I.weight_nonneg (A.run I)

/-- `A` is `c`-competitive for the Online Graph Exploration problem on graphs with at most `m`
vertices. -/
@[expose] def IsCompetitiveOn (A : OnlineExplorationAlg) (m : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ {n : ℕ} (I : ExplorationInstance (Fin n)), n ≤ m → A.cost I ≤ c * I.opt

end OnlineExplorationAlg

/-! ### The Covering Canadian Traveller Problem (`k`-CCTP) -/

/-- An instance of the Covering Canadian Traveller Problem (CCTP): a complete metric graph with a
starting vertex `start` and a set of undirected blocked edges `blocked` whose removal leaves the
graph connected. -/
@[ext]
structure CCTPInstance (V : Type*) where
  /-- The underlying complete metric graph. -/
  metric : CompleteMetricGraph V
  /-- The simple graph of blocked undirected edges. -/
  blocked : SimpleGraph V
  /-- The starting (and ending) vertex. -/
  start : V
  /-- Removing all blocked edges leaves the graph connected. -/
  unblocked_connected : blockedᶜ.Connected

namespace CCTPInstance

variable {V : Type*}

/-- The unblocked subgraph `G \ B = blockedᶜ` of a CCTP instance. -/
@[expose] def unblockedGraph (I : CCTPInstance V) : SimpleGraph V :=
  I.blockedᶜ

theorem unblockedGraph_adj_iff (I : CCTPInstance V) {u v : V} :
    I.unblockedGraph.Adj u v ↔ u ≠ v ∧ ¬ I.blocked.Adj u v :=
  SimpleGraph.compl_adj I.blocked u v

/-- Edge weight function of a CCTP instance. -/
@[expose] def edgeWeight (I : CCTPInstance V) : Sym2 V → ℝ :=
  I.metric.edgeWeight

theorem edgeWeight_eq_metric (I : CCTPInstance V) :
    I.edgeWeight = I.metric.edgeWeight :=
  rfl

@[simp]
theorem edgeWeight_mk (I : CCTPInstance V) (u v : V) :
    I.edgeWeight s(u, v) = I.metric.cost u v :=
  rfl

/-- The offline optimal tour cost of a CCTP instance (knowing all blocked edges). -/
@[expose] noncomputable def opt (I : CCTPInstance V) : ℝ :=
  optTourCost I.unblockedGraph I.edgeWeight I.start

theorem opt_nonneg (I : CCTPInstance V) : 0 ≤ I.opt :=
  optTourCost_nonneg fun _ _ _ ↦ I.metric.cost_nonneg _ _

/-- The unblocked graph of a CCTP instance viewed as an `ExplorationInstance`. -/
@[expose] def toExploration (I : CCTPInstance V) : ExplorationInstance V where
  graph := I.unblockedGraph
  weight := I.edgeWeight
  weight_nonneg _ _ _ := I.metric.cost_nonneg _ _
  connected := I.unblocked_connected
  start := I.start

/-- The offline optimal TSP cost on the complete metric graph (without blocks) is at most the
offline optimal CCTP cost (with blocks). -/
theorem optTourCost_top_le_opt [Finite V] (I : CCTPInstance V) :
    optTourCost (⊤ : SimpleGraph V) I.edgeWeight I.start ≤ I.opt :=
  optTourCost_mono_graph le_top (fun _ _ _ ↦ I.metric.cost_nonneg _ _) I.unblocked_connected I.start

/-- Two CCTP instances share the same complete metric graph and start vertex, and agree on all
blocked edges incident to `visited`. -/
@[expose] def AgreesOn (I₁ I₂ : CCTPInstance V) (visited : List V) : Prop :=
  I₁.metric = I₂.metric ∧ I₁.start = I₂.start ∧
  ∀ u ∈ visited, ∀ v : V, I₁.blocked.Adj u v ↔ I₂.blocked.Adj u v

end CCTPInstance

/-- A deterministic online algorithm for the Covering Canadian Traveller Problem on finite
complete metric graphs on `Fin n`. The algorithm does not depend on any upper bound `k` on the
number of blocked edges; at each step `t`, its next move (or termination) depends only on the
known complete metric graph and the blockage status of edges incident to visited vertices. -/
structure OnlineCCTPAlg where
  /-- The closed walk in the unblocked graph executed by the algorithm on instance `I`. -/
  run : ∀ {n : ℕ} (I : CCTPInstance (Fin n)), I.unblockedGraph.Walk I.start I.start
  /-- The executed walk visits every vertex of the graph. -/
  covers : ∀ {n : ℕ} (I : CCTPInstance (Fin n)),
    IsCoveringWalk I.unblockedGraph I.start (run I)
  /-- Online causality: if two instances share the same complete metric graph and start vertex,
  agree on the walk prefix up to step `t`, and agree on all blocked edges incident to vertices
  visited up to step `t`, then they agree on step `t + 1`. -/
  causal : ∀ {n : ℕ} (I₁ I₂ : CCTPInstance (Fin n)) (t : ℕ),
    (run I₁).support.take (t + 1) = (run I₂).support.take (t + 1) →
    I₁.AgreesOn I₂ ((run I₁).support.take (t + 1)) →
    (run I₁).support.take (t + 2) = (run I₂).support.take (t + 2)

namespace OnlineCCTPAlg

/-- The total cost incurred by a CCTP algorithm `A` on instance `I`. -/
@[expose] def cost (A : OnlineCCTPAlg) {n : ℕ} (I : CCTPInstance (Fin n)) : ℝ :=
  walkLength I.edgeWeight (A.run I)

theorem cost_eq_walkLength (A : OnlineCCTPAlg) {n : ℕ} (I : CCTPInstance (Fin n)) :
    A.cost I = walkLength I.edgeWeight (A.run I) :=
  rfl

theorem cost_nonneg (A : OnlineCCTPAlg) {n : ℕ} (I : CCTPInstance (Fin n)) :
    0 ≤ A.cost I :=
  walkLength_nonneg I.edgeWeight (fun _ _ _ ↦ I.metric.cost_nonneg _ _) (A.run I)

/-- `A` is `c`-competitive for `k`-CCTP (instances with at most `k` blocked edges). -/
@[expose] def IsCompetitive (A : OnlineCCTPAlg) (k : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ {n : ℕ} (I : CCTPInstance (Fin n)),
    I.blocked.edgeSet.ncard ≤ k → A.cost I ≤ c * I.opt

end OnlineCCTPAlg

end Papers.arxiv_2304_14319
