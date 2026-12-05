module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krish Matta, Xiaoyuan Liu, Ilya Safro,
   "Decomposition Based Refinement for the Network Interdiction Problem", arXiv:2307.07577,
   https://arxiv.org/abs/2307.07577. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Sigma
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Walk
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Shortest Path Network Interdiction (SPNI): Core Definitions and Shortest-Path API

This module defines the core mathematical carriers for the Shortest Path Network Interdiction
(SPNI) problem from Matta, Liu, and Safro (`arXiv:2307.07577`, Sections 3 and 4), built on top of
`TauCeti.Combinatorics.Network` (`TauCeti.Assignment`, `TauCeti.ArrowWalk`, and
`TauCeti.Quiver.underlyingGraph`) and Mathlib's `Quiver.Path.addWeight` and `SimpleGraph`.

## Main definitions

* `Papers.arxiv_2307_07577.Arc`: bundled directed arc `(u, v, e)` in an arrow family `Q`.
* `Papers.arxiv_2307_07577.SPNIInstance`: SPNI problem instance `P = (G, c, d, s, t, r_0)`
  (`main.tex:91, 144`) with nonnegative arc lengths `c_k ≥ 0` and interdiction increments `d_k ≥ 0`.
* `Papers.arxiv_2307_07577.IsFeasibleInterdiction`: cardinality-bounded interdiction set
  `|A'| ≤ r_0` (`main.tex:100, 148`).
* `Papers.arxiv_2307_07577.effectiveWeight`: post-interdiction arc length `c_k + x_k d_k`.
* `Papers.arxiv_2307_07577.walkLength`: total weight of a `TauCeti.ArrowWalk`.
* `Papers.arxiv_2307_07577.shortestDist` / `Papers.arxiv_2307_07577.calcLength`: exact
  shortest-path distance via finite Bellman–Ford relaxation (`CALC-LENGTH`, `main.tex:148`).
* `Papers.arxiv_2307_07577.IsShortestSTPath`: shortest simple `s`–`t` path (`CALC-PATH`,
  `main.tex:150`).
* `Papers.arxiv_2307_07577.spniOptimum`: optimal SPNI objective `max_{A' ∈ X} CALC-LENGTH(P, A')`.
* `Papers.arxiv_2307_07577.IsConnectedPartition`, `associatedArcs`, `internalArcs`,
  `boundaryArcs`: weakly connected partition `N_p ⊆ N` and arc partition `A_p = A_{p,1} ∪ A_{p,2}`
  (`main.tex:124-126`).

## Main results

* `Papers.arxiv_2307_07577.isShortestDist_shortestDist`: `shortestDist` is the least walk
  weight in `WithTop K` for any nonnegative weight assignment.
* `Papers.arxiv_2307_07577.shortestDist_triangle`: shortest-path potentials satisfy
  `dist(s, j) ≤ dist(s, i) + w(i, j)` for every arc.
* `Papers.arxiv_2307_07577.shortestDist_le_maxPotentialBound`: every finite shortest-path
  distance is bounded above by `|N| * max_{k' ∈ A} (c_{k'} + d_{k'})` (`main.tex:110, 116`).
* `Papers.arxiv_2307_07577.associatedArcs_eq_union` and
  `Papers.arxiv_2307_07577.disjoint_internalArcs_boundaryArcs`: `A_p = A_{p,1} ⊔ A_{p,2}`.
-/

public section

namespace Papers.arxiv_2307_07577

open TauCeti

universe u v w

/-! ### Arcs, SPNI Instances, and Effective Weights -/

/-- A bundled directed arc `(u, v, e)` of an explicit arrow family `Q : V → V → Type v`. -/
abbrev Arc {V : Type u} (Q : V → V → Type v) : Type (max u v) :=
  Σ u v : V, Q u v

/-- A set of arcs chosen for interdiction (`A' ⊆ A`, `main.tex:127`). -/
abbrev InterdictionSet {V : Type u} (Q : V → V → Type v) : Type (max u v) :=
  Finset (Arc Q)

/-- An instance `P = (G, c, d, s, t, r_0)` of the Shortest Path Network Interdiction (SPNI)
problem (`main.tex:91, 144`), with directed multigraph arrow family `Q`, nonnegative base arc
lengths `arcLength`, nonnegative added interdiction lengths `interdictLength`, source `source`,
sink `sink`, and unit-cost interdiction budget `budget`. -/
@[ext]
structure SPNIInstance {V : Type u} (Q : V → V → Type v) (K : Type w) [Zero K] [LE K] where
  /-- Base arc lengths `c_k ≥ 0`. -/
  arcLength : Assignment Q K
  /-- Added interdiction arc lengths `d_k ≥ 0`. -/
  interdictLength : Assignment Q K
  /-- Base arc lengths are nonnegative. -/
  arcLength_nonneg : 0 ≤ arcLength
  /-- Added interdiction arc lengths are nonnegative. -/
  interdictLength_nonneg : 0 ≤ interdictLength
  /-- Source node `s ∈ N`. -/
  source : V
  /-- Sink node `t ∈ N`. -/
  sink : V
  /-- Interdiction budget `r_0` (unit cost per interdicted arc). -/
  budget : ℕ

section BasicAPI

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- An interdiction set `A' ⊆ A` is budget-feasible if `|A'| ≤ r_0` (`main.tex:100, 148`). -/
def IsFeasibleInterdiction [Zero K] [LE K] (P : SPNIInstance Q K) (A' : InterdictionSet Q) :
    Prop :=
  A'.card ≤ P.budget

/-- Characterization of budget feasibility in terms of cardinality. -/
theorem isFeasibleInterdiction_iff [Zero K] [LE K] {P : SPNIInstance Q K}
    {A' : InterdictionSet Q} :
    IsFeasibleInterdiction P A' ↔ A'.card ≤ P.budget :=
  Iff.rfl

/-- The empty interdiction set is always feasible. -/
@[simp]
theorem isFeasibleInterdiction_empty [Zero K] [LE K] (P : SPNIInstance Q K) :
    IsFeasibleInterdiction P ∅ :=
  Nat.zero_le P.budget

/-- Any subset of a feasible interdiction set is feasible. -/
theorem IsFeasibleInterdiction.subset [Zero K] [LE K] {P : SPNIInstance Q K}
    {A₁ A₂ : InterdictionSet Q} (h : IsFeasibleInterdiction P A₂) (hsub : A₁ ⊆ A₂) :
    IsFeasibleInterdiction P A₁ :=
  (Finset.card_le_card hsub).trans h

/-- Post-interdiction effective arc length `c_k + x_k d_k` (`main.tex:91, 94`):
equals `c_k + d_k` for interdicted arcs `k ∈ A'` and `c_k` otherwise. -/
def effectiveWeight [Zero K] [LE K] [Add K] [DecidableEq (Arc Q)]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) : Assignment Q K :=
  fun u v e ↦ if (⟨u, v, e⟩ : Arc Q) ∈ A' then P.arcLength e + P.interdictLength e
    else P.arcLength e

/-- On an interdicted arc, the effective weight is `c_k + d_k`. -/
@[simp]
theorem effectiveWeight_apply_of_mem [Zero K] [LE K] [Add K] [DecidableEq (Arc Q)]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {u v : V} {e : Q u v}
    (he : (⟨u, v, e⟩ : Arc Q) ∈ A') :
    effectiveWeight P A' e = P.arcLength e + P.interdictLength e := by
  simp [effectiveWeight, he]

/-- On an uninterdicted arc, the effective weight is `c_k`. -/
@[simp]
theorem effectiveWeight_apply_of_notMem [Zero K] [LE K] [Add K] [DecidableEq (Arc Q)]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {u v : V} {e : Q u v}
    (he : (⟨u, v, e⟩ : Arc Q) ∉ A') :
    effectiveWeight P A' e = P.arcLength e := by
  simp [effectiveWeight, he]

/-- With no interdicted arcs, effective weights equal base arc lengths. -/
@[simp]
theorem effectiveWeight_empty [Zero K] [LE K] [Add K] [DecidableEq (Arc Q)]
    (P : SPNIInstance Q K) :
    effectiveWeight P ∅ = P.arcLength := by
  funext u v e
  exact effectiveWeight_apply_of_notMem (by simp)

/-- Effective weights are nonnegative whenever base and interdiction lengths are nonnegative. -/
theorem effectiveWeight_nonneg [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    [DecidableEq (Arc Q)] (P : SPNIInstance Q K) (A' : InterdictionSet Q) :
    0 ≤ effectiveWeight P A' := by
  intro u v e
  by_cases h : (⟨u, v, e⟩ : Arc Q) ∈ A'
  · rw [effectiveWeight_apply_of_mem h]
    exact add_nonneg (P.arcLength_nonneg u v e) (P.interdictLength_nonneg u v e)
  · rw [effectiveWeight_apply_of_notMem h]
    exact P.arcLength_nonneg u v e

/-- Effective weights are monotone with respect to inclusion of interdiction sets. -/
@[gcongr]
theorem effectiveWeight_mono [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    [DecidableEq (Arc Q)] (P : SPNIInstance Q K) {A₁ A₂ : InterdictionSet Q} (h : A₁ ⊆ A₂) :
    effectiveWeight P A₁ ≤ effectiveWeight P A₂ := by
  intro u v e
  by_cases h₁ : (⟨u, v, e⟩ : Arc Q) ∈ A₁
  · rw [effectiveWeight_apply_of_mem h₁, effectiveWeight_apply_of_mem (h h₁)]
  · rw [effectiveWeight_apply_of_notMem h₁]
    by_cases h₂ : (⟨u, v, e⟩ : Arc Q) ∈ A₂
    · rw [effectiveWeight_apply_of_mem h₂]
      exact le_add_of_nonneg_right (P.interdictLength_nonneg u v e)
    · rw [effectiveWeight_apply_of_notMem h₂]

/-- Every effective arc weight is bounded above by `c_k + d_k`. -/
theorem effectiveWeight_le_add [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    [DecidableEq (Arc Q)] (P : SPNIInstance Q K) (A' : InterdictionSet Q)
    {u v : V} (e : Q u v) :
    effectiveWeight P A' e ≤ P.arcLength e + P.interdictLength e := by
  by_cases h : (⟨u, v, e⟩ : Arc Q) ∈ A'
  · rw [effectiveWeight_apply_of_mem h]
  · rw [effectiveWeight_apply_of_notMem h]
    exact le_add_of_nonneg_right (P.interdictLength_nonneg u v e)

end BasicAPI

/-! ### Walk Lengths and Path Shortening -/

section WalkLength

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- The total weight of a directed walk `p` under arc weight assignment `w`. -/
def walkLength [AddMonoid K] (w : Assignment Q K) {s t : V} (p : ArrowWalk Q s t) : K :=
  @Quiver.Path.addWeight V ⟨Q⟩ K _ (fun {_ _} e ↦ w e) s t p

/-- The empty walk has weight `0`. -/
@[simp]
theorem walkLength_nil [AddMonoid K] (w : Assignment Q K) (s : V) :
    walkLength w (ArrowWalk.nil s : ArrowWalk Q s s) = 0 :=
  @Quiver.Path.addWeight_nil V ⟨Q⟩ K _ (fun {_ _} e ↦ w e) s

/-- Extending a walk by an arc adds that arc's weight. -/
@[simp]
theorem walkLength_cons [AddMonoid K] (w : Assignment Q K) {s t x : V}
    (p : ArrowWalk Q s t) (e : Q t x) :
    walkLength w (p.cons e) = walkLength w p + w e :=
  @Quiver.Path.addWeight_cons V ⟨Q⟩ K _ (fun {_ _} e ↦ w e) s t x p e

/-- Concatenating two walks adds their weights. -/
@[simp]
theorem walkLength_comp [AddMonoid K] (w : Assignment Q K) {s t x : V}
    (p : ArrowWalk Q s t) (q : ArrowWalk Q t x) :
    walkLength w (p.comp q) = walkLength w p + walkLength w q :=
  @Quiver.Path.addWeight_comp V ⟨Q⟩ K _ (fun {_ _} e ↦ w e) s t x p q

/-- The weight of a walk equals the sum of weights of its traversed arrows. -/
theorem walkLength_eq_sum_arrows [AddMonoid K] (w : Assignment Q K) {s t : V}
    (p : ArrowWalk Q s t) :
    walkLength w p = (p.arrows.map fun a ↦ w a.2.2).sum := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- Under nonnegative arc weights, every walk has nonnegative length. -/
theorem walkLength_nonneg [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) {s t : V} (p : ArrowWalk Q s t) :
    0 ≤ walkLength w p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [walkLength_cons]
    exact add_nonneg ih (hw _ _ e)

/-- Walk length is monotone with respect to pointwise order on arc weights. -/
@[gcongr]
theorem walkLength_mono [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {w₁ w₂ : Assignment Q K} (hw : w₁ ≤ w₂) {s t : V} (p : ArrowWalk Q s t) :
    walkLength w₁ p ≤ walkLength w₂ p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [walkLength_cons, walkLength_cons]
    exact add_le_add ih (hw _ _ e)

/-- Walk length depends only on weights of arrows traversed by the walk. -/
theorem walkLength_congr_on_arrows [AddMonoid K] {w₁ w₂ : Assignment Q K} {s t : V}
    (p : ArrowWalk Q s t) (h : ∀ a ∈ p.arrows, w₁ a.2.2 = w₂ a.2.2) :
    walkLength w₁ p = walkLength w₂ p := by
  rw [walkLength_eq_sum_arrows, walkLength_eq_sum_arrows]
  congr 1
  exact List.map_congr_left h

/-- For a list of nonnegative terms, summing over the deduplicated `toFinset` is at most
the list sum. -/
private theorem sum_toFinset_le_list_sum [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {α : Type*} [DecidableEq α] (l : List α) (f : α → K) (hf : ∀ a ∈ l, 0 ≤ f a) :
    ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs : ∀ a ∈ xs, 0 ≤ f a := fun a ha ↦ hf a (List.mem_cons_of_mem x ha)
    have hx : 0 ≤ f x := hf x List.mem_cons_self
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hmem : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hmem]
      exact (ih hxs).trans (le_add_of_nonneg_left hx)
    · rw [Finset.sum_insert hmem]
      exact add_le_add le_rfl (ih hxs)

/-- Under nonnegative arc weights, every walk contains a simple path between the same endpoints
with no greater length and traversing only arrows of the original walk. -/
theorem exists_isPath_walkLength_le [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) {s t : V} (p : ArrowWalk Q s t) :
    ∃ q : ArrowWalk Q s t, q.IsPath ∧ q.arrows ⊆ p.arrows ∧ walkLength w q ≤ walkLength w p := by
  classical
  obtain ⟨q, hq, hsub⟩ := ArrowWalk.exists_isPath_arrows_subset p
  refine ⟨q, hq, hsub, ?_⟩
  rw [walkLength_eq_sum_arrows, walkLength_eq_sum_arrows]
  have hqsum : (q.arrows.map fun a ↦ w a.2.2).sum = ∑ a ∈ q.arrows.toFinset, w a.2.2 := by
    rw [List.sum_toFinset _ hq.nodup_arrows]
  rw [hqsum]
  have hfin_sub : q.arrows.toFinset ⊆ p.arrows.toFinset := by
    intro a ha
    exact List.mem_toFinset.2 (hsub (List.mem_toFinset.1 ha))
  calc
    ∑ a ∈ q.arrows.toFinset, w a.2.2
        ≤ ∑ a ∈ p.arrows.toFinset, w a.2.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hfin_sub fun a _ _ ↦ hw _ _ a.2.2
    _ ≤ (p.arrows.map fun a ↦ w a.2.2).sum :=
      sum_toFinset_le_list_sum p.arrows (fun a ↦ w a.2.2) fun a _ ↦ hw _ _ a.2.2

/-- Extending a walk by one arrow increases its length by `1`. -/
theorem arrowWalk_length_cons {s t x : V} (p : ArrowWalk Q s t) (e : Q t x) :
    (p.cons e).length = p.length + 1 := by
  rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append, List.length_singleton,
    ArrowWalk.length_arrows]

/-- A simple path on a finite vertex set has strictly fewer than `|V|` arcs. -/
theorem length_lt_card_of_isPath [Fintype V] {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  have hlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨Q⟩ s t p
  have hle : p.vertices.length ≤ Fintype.card V := (ArrowWalk.isPath_def p).1 hp |>.length_le_card
  omega

end WalkLength

/-! ### Shortest-Path Distance via Finite Bellman–Ford Relaxation -/

section ShortestDist

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Predicate stating that `d : WithTop K` is the exact shortest-path distance from `s` to `v`
under arc weights `w` (`⊤` when no walk exists). -/
def IsShortestDist [AddMonoid K] [Preorder K] (w : Assignment Q K) (s v : V)
    (d : WithTop K) : Prop :=
  IsLeast (insert ⊤ (Set.range fun p : ArrowWalk Q s v ↦ ((walkLength w p : K) : WithTop K))) d

/-- Characterization of `IsShortestDist` via `IsLeast`. -/
theorem isShortestDist_iff [AddMonoid K] [Preorder K] {w : Assignment Q K} {s v : V}
    {d : WithTop K} :
    IsShortestDist w s v d ↔
      IsLeast (insert ⊤ (Set.range fun p : ArrowWalk Q s v ↦ ((walkLength w p : K) : WithTop K)))
        d :=
  Iff.rfl

/-- Uniqueness of the shortest-path distance. -/
theorem IsShortestDist.unique [AddMonoid K] [PartialOrder K] {w : Assignment Q K} {s v : V}
    {d₁ d₂ : WithTop K} (h₁ : IsShortestDist w s v d₁) (h₂ : IsShortestDist w s v d₂) :
    d₁ = d₂ :=
  IsLeast.unique h₁ h₂

/-- Initial distance vector for Bellman–Ford relaxation from source `s`: `0` at `s` and `⊤`
elsewhere. -/
def bfInit [Zero K] [DecidableEq V] (s : V) : V → WithTop K :=
  Function.update (fun _ ↦ ⊤) s 0

/-- Initial distance at the source is `0`. -/
@[simp]
theorem bfInit_self [Zero K] [DecidableEq V] (s : V) : bfInit (K := K) s s = 0 := by
  simp [bfInit]

/-- Initial distance at any vertex other than the source is `⊤`. -/
@[simp]
theorem bfInit_of_ne [Zero K] [DecidableEq V] {s v : V} (h : v ≠ s) :
    bfInit (K := K) s v = ⊤ := by
  simp [bfInit, h]

/-- One synchronous Bellman–Ford relaxation round over all incoming arcs of `v`. -/
def bfStep [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K] [LinearOrder K]
    (w : Assignment Q K) (d : V → WithTop K) (v : V) : WithTop K :=
  min (d v) (Finset.univ.inf fun u : V ↦ Finset.univ.inf fun e : Q u v ↦ d u + (w e : WithTop K))

/-- A relaxation round never increases any distance estimate. -/
theorem bfStep_le [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K] [LinearOrder K]
    (w : Assignment Q K) (d : V → WithTop K) (v : V) :
    bfStep w d v ≤ d v :=
  min_le_left _ _

/-- A relaxation round enforces the triangle inequality across every arc `e : Q u v`. -/
theorem bfStep_le_add [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K] [LinearOrder K]
    (w : Assignment Q K) (d : V → WithTop K) {u v : V} (e : Q u v) :
    bfStep w d v ≤ d u + (w e : WithTop K) := by
  refine (min_le_right _ _).trans ?_
  refine (Finset.inf_le (f := fun u' : V ↦
    Finset.univ.inf fun e' : Q u' v ↦ d u' + (w e' : WithTop K)) (Finset.mem_univ u)).trans ?_
  exact Finset.inf_le (Finset.mem_univ e)

/-- `bfStep` is monotone in both the weight assignment and the current distance vector. -/
theorem bfStep_mono [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {w₁ w₂ : Assignment Q K} (hw : w₁ ≤ w₂)
    {d₁ d₂ : V → WithTop K} (hd : d₁ ≤ d₂) (v : V) :
    bfStep w₁ d₁ v ≤ bfStep w₂ d₂ v := by
  refine min_le_min (hd v) ?_
  refine Finset.le_inf fun u _ ↦ ?_
  refine (Finset.inf_le (Finset.mem_univ u)).trans ?_
  refine Finset.le_inf fun e _ ↦ ?_
  refine (Finset.inf_le (Finset.mem_univ e)).trans ?_
  exact add_le_add (hd u) (WithTop.coe_le_coe.2 (hw u v e))

/-- Iterated `bfStep` is monotone in `w` and `d`. -/
private theorem iterate_bfStep_mono [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedAddMonoid K] {w₁ w₂ : Assignment Q K} (hw : w₁ ≤ w₂)
    {d₁ d₂ : V → WithTop K} (hd : d₁ ≤ d₂) (k : ℕ) :
    (bfStep w₁)^[k] d₁ ≤ (bfStep w₂)^[k] d₂ := by
  induction k generalizing d₁ d₂ with
  | zero => exact hd
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro v
    exact bfStep_mono hw (ih hd) v

/-- Iterated `bfStep` is non-increasing in the number of rounds. -/
private theorem iterate_bfStep_le_self [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K]
    [LinearOrder K] (w : Assignment Q K) (d : V → WithTop K) (k : ℕ) :
    (bfStep w)^[k] d ≤ d := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro v
    exact (bfStep_le w _ v).trans (ih v)

/-- If `bfStep w d v = (val : K)` then either `d v = val` or some incoming arc achieves `val`. -/
private theorem bfStep_eq_coe_cases [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K]
    [LinearOrder K] {w : Assignment Q K} {d : V → WithTop K} {v : V} {val : K}
    (h : bfStep w d v = (val : WithTop K)) :
    d v = (val : WithTop K) ∨
      ∃ (u : V) (e : Q u v) (x : K), d u = (x : WithTop K) ∧ x + w e = val := by
  unfold bfStep at h
  rcases min_choice (d v)
    (Finset.univ.inf fun u : V ↦ Finset.univ.inf fun e : Q u v ↦ d u + (w e : WithTop K)) with
    hmin | hmin
  · left
    exact hmin.symm.trans h
  · right
    have hinf : (Finset.univ.inf fun u : V ↦
        Finset.univ.inf fun e : Q u v ↦ d u + (w e : WithTop K)) = (val : WithTop K) :=
      hmin.symm.trans h
    have hneV : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' hneV
      (fun u : V ↦ Finset.univ.inf fun e : Q u v ↦ d u + (w e : WithTop K))
    have hu' : (Finset.univ.inf fun e : Q u v ↦ d u + (w e : WithTop K)) = (val : WithTop K) := by
      rw [← Finset.inf'_eq_inf hneV] at hinf
      exact hu.symm.trans hinf
    have hneE : (Finset.univ : Finset (Q u v)).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      rw [hE, Finset.inf_empty] at hu'
      exact WithTop.top_ne_coe hu'
    obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_inf' hneE (fun e : Q u v ↦ d u + (w e : WithTop K))
    have he' : d u + (w e : WithTop K) = (val : WithTop K) := by
      rw [← Finset.inf'_eq_inf hneE] at hu'
      exact he.symm.trans hu'
    cases hdu : d u with
    | top =>
      rw [hdu, WithTop.top_add] at he'
      exact absurd he' WithTop.top_ne_coe
    | coe x =>
      rw [hdu, ← WithTop.coe_add, WithTop.coe_eq_coe] at he'
      exact ⟨u, e, x, hdu, he'⟩

/-- Every finite estimate produced by `k` rounds of `bfStep` from `bfInit s` is realized by an
actual directed walk from `s`. -/
private theorem exists_walk_of_iterate_bfStep_eq_coe [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [AddCommMonoid K] [LinearOrder K] (w : Assignment Q K) (s : V) :
    ∀ (k : ℕ) {v : V} {val : K},
      (bfStep w)^[k] (bfInit s) v = (val : WithTop K) →
      ∃ p : ArrowWalk Q s v, walkLength w p = val := by
  intro k
  induction k with
  | zero =>
    intro v val hv
    simp only [Function.iterate_zero, id_eq] at hv
    by_cases hvs : v = s
    · subst hvs
      rw [bfInit_self] at hv
      have h0 : val = 0 := (WithTop.coe_eq_coe.1 hv).symm
      exact ⟨ArrowWalk.nil v, by simp [h0]⟩
    · rw [bfInit_of_ne hvs] at hv
      exact absurd hv WithTop.top_ne_coe
  | succ k ih =>
    intro v val hv
    rw [Function.iterate_succ_apply'] at hv
    rcases bfStep_eq_coe_cases hv with hsame | ⟨u, e, x, hdu, hadd⟩
    · exact ih hsame
    · obtain ⟨p, hp⟩ := ih hdu
      exact ⟨p.cons e, by rw [walkLength_cons, hp, hadd]⟩

/-- After `k` rounds of `bfStep`, every walk from `s` of length `≤ k` has weight at least the
computed estimate. -/
private theorem iterate_bfStep_le_walkLength [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (w : Assignment Q K) {s v : V} (p : ArrowWalk Q s v) :
    ∀ k : ℕ, p.length ≤ k →
      (bfStep w)^[k] (bfInit s) v ≤ ((walkLength w p : K) : WithTop K) := by
  induction p with
  | nil =>
    intro k _
    calc
      (bfStep w)^[k] (bfInit s) s ≤ bfInit s s := iterate_bfStep_le_self w (bfInit s) k s
      _ = 0 := bfInit_self s
      _ = ((walkLength w (ArrowWalk.nil s) : K) : WithTop K) := by simp
  | @cons u v p e ih =>
    intro k hk
    cases k with
    | zero =>
      have hlen : ArrowWalk.length (Q := Q) (ArrowWalk.cons (Q := Q) p e) =
          ArrowWalk.length (Q := Q) p + 1 := arrowWalk_length_cons p e
      change ArrowWalk.length (Q := Q) (ArrowWalk.cons (Q := Q) p e) ≤ 0 at hk
      omega
    | succ k =>
      have hk' : ArrowWalk.length (Q := Q) p ≤ k := by
        have hlen : ArrowWalk.length (Q := Q) (ArrowWalk.cons (Q := Q) p e) =
            ArrowWalk.length (Q := Q) p + 1 := arrowWalk_length_cons p e
        change ArrowWalk.length (Q := Q) (ArrowWalk.cons (Q := Q) p e) ≤ k + 1 at hk
        omega
      rw [Function.iterate_succ_apply']
      calc
        bfStep w ((bfStep w)^[k] (bfInit s)) v
            ≤ (bfStep w)^[k] (bfInit s) u + (w e : WithTop K) := bfStep_le_add w _ e
        _ ≤ ((walkLength w p : K) : WithTop K) + (w e : WithTop K) :=
          add_le_add (ih k hk') le_rfl
        _ = ((walkLength w (ArrowWalk.cons (Q := Q) p e) : K) : WithTop K) := by
          rw [walkLength_cons, WithTop.coe_add]

/-- The shortest-path distance from `s` to `v` under arc weights `w`, computed via `|V| - 1`
synchronous Bellman–Ford relaxation rounds (`WithTop K`, with `⊤` if unreachable). -/
def shortestDist [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] (w : Assignment Q K) (s v : V) : WithTop K :=
  (bfStep w)^[Fintype.card V - 1] (bfInit s) v

/-- Under nonnegative arc weights, `shortestDist w s v` is the exact least walk weight from `s`
to `v` in `WithTop K`. -/
theorem isShortestDist_shortestDist [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) (s v : V) :
    IsShortestDist w s v (shortestDist w s v) := by
  refine ⟨?_, ?_⟩
  · cases hd : shortestDist w s v with
    | top => exact Set.mem_insert ⊤ _
    | coe val =>
      obtain ⟨p, hp⟩ := exists_walk_of_iterate_bfStep_eq_coe w s (Fintype.card V - 1) hd
      exact Set.mem_insert_of_mem ⊤ ⟨p, by dsimp only; rw [hp]⟩
  · rintro d (rfl | ⟨p, rfl⟩)
    · exact le_top
    · obtain ⟨q, hq, _, hle⟩ := exists_isPath_walkLength_le hw p
      have hlen : q.length ≤ Fintype.card V - 1 := by
        have hlt := length_lt_card_of_isPath hq
        omega
      exact (iterate_bfStep_le_walkLength w q (Fintype.card V - 1) hlen).trans
        (WithTop.coe_le_coe.2 hle)

/-- `shortestDist w s v` is at most the weight of any walk from `s` to `v`. -/
theorem shortestDist_le_walkLength [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) {s v : V} (p : ArrowWalk Q s v) :
    shortestDist w s v ≤ ((walkLength w p : K) : WithTop K) :=
  (isShortestDist_shortestDist hw s v).2 (Set.mem_insert_of_mem ⊤ ⟨p, rfl⟩)

/-- Shortest-path distance from a vertex to itself is `0` under nonnegative weights. -/
theorem shortestDist_self [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) (s : V) :
    shortestDist w s s = 0 := by
  apply le_antisymm
  · simpa using shortestDist_le_walkLength hw (ArrowWalk.nil s)
  · cases hd : shortestDist w s s with
    | top => exact le_top
    | coe val =>
      obtain ⟨p, hp⟩ := exists_walk_of_iterate_bfStep_eq_coe w s (Fintype.card V - 1) hd
      exact WithTop.coe_le_coe.2 (hp ▸ walkLength_nonneg hw p)

/-- Under nonnegative arc weights, every shortest-path distance is nonnegative. -/
theorem shortestDist_nonneg [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) (s v : V) :
    (0 : WithTop K) ≤ shortestDist w s v := by
  cases hd : shortestDist w s v with
  | top => exact le_top
  | coe val =>
    obtain ⟨p, hp⟩ := exists_walk_of_iterate_bfStep_eq_coe w s (Fintype.card V - 1) hd
    exact WithTop.coe_le_coe.2 (hp ▸ walkLength_nonneg hw p)

/-- If `shortestDist w s v = (val : K)` then there exists a simple path from `s` to `v` of exact
length `val`. -/
theorem exists_isPath_walkLength_eq_of_shortestDist_eq [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) {s v : V} {val : K}
    (h : shortestDist w s v = (val : WithTop K)) :
    ∃ p : ArrowWalk Q s v, p.IsPath ∧ walkLength w p = val := by
  obtain ⟨p, hp⟩ := exists_walk_of_iterate_bfStep_eq_coe w s (Fintype.card V - 1) h
  obtain ⟨q, hq, _, hle⟩ := exists_isPath_walkLength_le hw p
  have hge : (val : WithTop K) ≤ ((walkLength w q : K) : WithTop K) := by
    rw [← h]
    exact shortestDist_le_walkLength hw q
  refine ⟨q, hq, le_antisymm (hle.trans hp.le) (WithTop.coe_le_coe.1 hge)⟩

/-- Shortest-path distances satisfy the triangle inequality across every directed arc. -/
theorem shortestDist_triangle [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) (s : V) {u v : V} (e : Q u v) :
    shortestDist w s v ≤ shortestDist w s u + (w e : WithTop K) := by
  cases hdu : shortestDist w s u with
  | top =>
    rw [WithTop.top_add]
    exact le_top
  | coe val =>
    obtain ⟨p, _, hp⟩ := exists_isPath_walkLength_eq_of_shortestDist_eq hw hdu
    have hle := shortestDist_le_walkLength hw (p.cons e)
    rw [walkLength_cons, hp, WithTop.coe_add] at hle
    exact hle

/-- Shortest-path distance is finite if and only if `v` is reachable from `s`. -/
theorem shortestDist_ne_top_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) {s v : V} :
    shortestDist w s v ≠ ⊤ ↔ Nonempty (ArrowWalk Q s v) := by
  constructor
  · intro hne
    cases hd : shortestDist w s v with
    | top => exact absurd hd hne
    | coe val =>
      obtain ⟨p, _, _⟩ := exists_isPath_walkLength_eq_of_shortestDist_eq hw hd
      exact ⟨p⟩
  · rintro ⟨p⟩ htop
    have hle := shortestDist_le_walkLength hw p
    rw [htop] at hle
    exact WithTop.coe_ne_top (top_unique hle)

/-- Shortest-path distance is monotone with respect to pointwise order on arc weights. -/
@[gcongr]
theorem shortestDist_mono [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w₁ w₂ : Assignment Q K} (hw : w₁ ≤ w₂) (s v : V) :
    shortestDist w₁ s v ≤ shortestDist w₂ s v :=
  iterate_bfStep_mono hw le_rfl (Fintype.card V - 1) v

end ShortestDist

/-! ### `CALC-LENGTH`, `CALC-PATH`, Potential Bounds, and SPNI Optimum -/

section SPNIObjective

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- `CALC-LENGTH(P, A')` (`main.tex:148`): shortest `s`–`t` path length in `G` after all arcs in
`A'` have been interdicted (`⊤` when `t` is unreachable from `s`). -/
def calcLength [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K] (P : SPNIInstance Q K) (A' : InterdictionSet Q) :
    WithTop K :=
  shortestDist (effectiveWeight P A') P.source P.sink

/-- `calcLength` equals `shortestDist` between `P.source` and `P.sink` under `effectiveWeight`. -/
theorem calcLength_eq_shortestDist [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) :
    calcLength P A' = shortestDist (effectiveWeight P A') P.source P.sink := by
  rfl

/-- `calcLength` is at most the effective weight of any `s`–`t` walk. -/
theorem calcLength_le_walkLength [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) (p : ArrowWalk Q P.source P.sink) :
    calcLength P A' ≤ ((walkLength (effectiveWeight P A') p : K) : WithTop K) :=
  shortestDist_le_walkLength (effectiveWeight_nonneg P A') p

/-- `calcLength` is nonnegative. -/
theorem calcLength_nonneg [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) :
    (0 : WithTop K) ≤ calcLength P A' :=
  shortestDist_nonneg (effectiveWeight_nonneg P A') P.source P.sink

/-- Whenever `calcLength P A' = (val : K)`, there exists a simple `s`–`t` path of length `val`. -/
theorem exists_isPath_walkLength_eq_of_calcLength_eq [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) {val : K}
    (h : calcLength P A' = (val : WithTop K)) :
    ∃ p : ArrowWalk Q P.source P.sink, p.IsPath ∧ walkLength (effectiveWeight P A') p = val :=
  exists_isPath_walkLength_eq_of_shortestDist_eq (effectiveWeight_nonneg P A') h

/-- `CALC-LENGTH` is monotone in the interdiction set `A'`. -/
@[gcongr]
theorem calcLength_mono [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) {A₁ A₂ : InterdictionSet Q} (h : A₁ ⊆ A₂) :
    calcLength P A₁ ≤ calcLength P A₂ :=
  shortestDist_mono (effectiveWeight_mono P h) P.source P.sink

/-- A simple `s`–`t` path realizing `CALC-LENGTH(P, A')` (specification of `CALC-PATH`,
`main.tex:150`). -/
def IsShortestSTPath [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q)
    (p : ArrowWalk Q P.source P.sink) : Prop :=
  p.IsPath ∧ ((walkLength (effectiveWeight P A') p : K) : WithTop K) = calcLength P A'

/-- A shortest `s`–`t` path is a simple path. -/
theorem IsShortestSTPath.isPath [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {p : ArrowWalk Q P.source P.sink}
    (hp : IsShortestSTPath P A' p) : p.IsPath :=
  hp.1

/-- The effective length of a shortest `s`–`t` path equals `calcLength`. -/
theorem IsShortestSTPath.walkLength_eq [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {p : ArrowWalk Q P.source P.sink}
    (hp : IsShortestSTPath P A' p) :
    ((walkLength (effectiveWeight P A') p : K) : WithTop K) = calcLength P A' :=
  hp.2

/-- Whenever `t` is reachable from `s`, a shortest simple `s`–`t` path exists for any
interdiction set `A'`. -/
theorem exists_isShortestSTPath [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q)
    (hreach : Nonempty (ArrowWalk Q P.source P.sink)) :
    ∃ p : ArrowWalk Q P.source P.sink, IsShortestSTPath P A' p := by
  have hw := effectiveWeight_nonneg P A'
  have hne : calcLength P A' ≠ ⊤ := (shortestDist_ne_top_iff hw).2 hreach
  cases hd : calcLength P A' with
  | top => exact absurd hd hne
  | coe val =>
    obtain ⟨p, hp, hlen⟩ := exists_isPath_walkLength_eq_of_shortestDist_eq hw hd
    exact ⟨p, hp, by rw [hlen, ← hd]⟩

/-- Maximum single-arc post-interdiction length `max_{k' ∈ A} (c_{k'} + d_{k'})` (`0` when `A`
is empty), matching `main.tex:110, 116`. -/
def maxArcBound [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) : K :=
  Finset.univ.fold max 0 fun a : Arc Q ↦ P.arcLength a.2.2 + P.interdictLength a.2.2

/-- `maxArcBound` is nonnegative. -/
theorem maxArcBound_nonneg [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K]
    [LinearOrder K] (P : SPNIInstance Q K) :
    0 ≤ maxArcBound P :=
  (Finset.le_fold_max (c := (0 : K))).2 (Or.inl le_rfl)

/-- Every arc's maximum post-interdiction length `c_k + d_k` is at most `maxArcBound P`. -/
theorem add_le_maxArcBound [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K]
    [LinearOrder K] (P : SPNIInstance Q K) {u v : V} (e : Q u v) :
    P.arcLength e + P.interdictLength e ≤ maxArcBound P :=
  (Finset.le_fold_max (c := P.arcLength e + P.interdictLength e)).2
    (Or.inr ⟨⟨u, v, e⟩, Finset.mem_univ _, le_rfl⟩)

/-- `maxArcBound P ≤ b` iff `0 ≤ b` and every arc satisfies `c_k + d_k ≤ b`. -/
theorem maxArcBound_le_iff [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K]
    [LinearOrder K] {P : SPNIInstance Q K} {b : K} :
    maxArcBound P ≤ b ↔ 0 ≤ b ∧ ∀ (u v : V) (e : Q u v),
      P.arcLength e + P.interdictLength e ≤ b := by
  unfold maxArcBound
  rw [Finset.fold_max_le]
  exact ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun u v e ↦ hall ⟨u, v, e⟩ (Finset.mem_univ _)⟩,
    fun ⟨h0, hall⟩ ↦ ⟨h0, fun a _ ↦ hall a.1 a.2.1 a.2.2⟩⟩

/-- Upper bound `|N| * max_{k' ∈ A} (c_{k'} + d_{k'})` on node potentials `π_i`
(`main.tex:110, 116`). -/
def maxPotentialBound [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) : K :=
  Fintype.card V • maxArcBound P

/-- `maxPotentialBound` is nonnegative. -/
theorem maxPotentialBound_nonneg [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedAddMonoid K] (P : SPNIInstance Q K) :
    0 ≤ maxPotentialBound P :=
  nsmul_nonneg (maxArcBound_nonneg P) _

/-- Adding one arc bound to `(|V| - 1) • maxArcBound P` equals `maxPotentialBound P` whenever
`V` is nonempty. -/
theorem maxArcBound_add_pred_eq_maxPotentialBound [Fintype V] [∀ u v, Fintype (Q u v)]
    [AddCommMonoid K] [LinearOrder K] (P : SPNIInstance Q K) :
    maxArcBound P + (Fintype.card V - 1) • maxArcBound P = maxPotentialBound P := by
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨P.source⟩
  have hsucc : (Fintype.card V - 1) + 1 = Fintype.card V := Nat.sub_add_cancel hcard_pos
  change maxArcBound P + (Fintype.card V - 1) • maxArcBound P = Fintype.card V • maxArcBound P
  rw [add_comm, ← succ_nsmul, hsucc]

/-- Any walk has effective length at most `p.length • maxArcBound P`. -/
theorem walkLength_le_length_nsmul_maxArcBound [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) {u v : V} (p : ArrowWalk Q u v) :
    walkLength (effectiveWeight P A') p ≤ p.length • maxArcBound P := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [walkLength_cons, arrowWalk_length_cons p e, succ_nsmul]
    exact add_le_add ih ((effectiveWeight_le_add P A' e).trans (add_le_maxArcBound P e))

/-- Any simple path has effective length at most `(Fintype.card V - 1) • maxArcBound P`. -/
theorem walkLength_le_pred_card_nsmul_maxArcBound [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) {u v : V} {p : ArrowWalk Q u v}
    (hp : p.IsPath) :
    walkLength (effectiveWeight P A') p ≤ (Fintype.card V - 1) • maxArcBound P := by
  have hle : p.length ≤ Fintype.card V - 1 := by
    have hlt := length_lt_card_of_isPath hp
    omega
  exact (walkLength_le_length_nsmul_maxArcBound P A' p).trans
    (nsmul_le_nsmul_left (maxArcBound_nonneg P) hle)

/-- Every finite shortest-path distance satisfies `val ≤ (|N| - 1) * max_{k'}(c_{k'} + d_{k'})`,
and in particular `val ≤ |N| * max_{k'}(c_{k'} + d_{k'})` (`main.tex:110, 116`). -/
theorem shortestDist_le_pred_maxPotentialBound [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (P : SPNIInstance Q K) (A' : InterdictionSet Q)
    {u v : V} {val : K}
    (h : shortestDist (effectiveWeight P A') u v = (val : WithTop K)) :
    val ≤ (Fintype.card V - 1) • maxArcBound P := by
  obtain ⟨p, hp, hlen⟩ :=
    exists_isPath_walkLength_eq_of_shortestDist_eq (effectiveWeight_nonneg P A') h
  exact hlen ▸ walkLength_le_pred_card_nsmul_maxArcBound P A' hp

/-- Every finite shortest-path distance lies in `[0, |N| * max_{k'}(c_{k'} + d_{k'})]`
(`main.tex:110, 116`). -/
theorem shortestDist_le_maxPotentialBound [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (P : SPNIInstance Q K) (A' : InterdictionSet Q)
    {u v : V} {val : K}
    (h : shortestDist (effectiveWeight P A') u v = (val : WithTop K)) :
    val ≤ maxPotentialBound P :=
  (shortestDist_le_pred_maxPotentialBound P A' h).trans
    (nsmul_le_nsmul_left (maxArcBound_nonneg P) (Nat.sub_le _ _))

/-- The finite set of all budget-feasible interdiction sets `X = {A' ⊆ A | |A'| ≤ r_0}`
(`main.tex:100`). -/
def feasibleInterdictions [Fintype V] [∀ u v, Fintype (Q u v)] [Zero K] [LE K]
    (P : SPNIInstance Q K) : Finset (InterdictionSet Q) :=
  Finset.univ.filter fun A' : InterdictionSet Q ↦ A'.card ≤ P.budget

/-- Membership in `feasibleInterdictions` coincides with `IsFeasibleInterdiction`. -/
theorem mem_feasibleInterdictions_iff [Fintype V] [∀ u v, Fintype (Q u v)] [Zero K] [LE K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} :
    A' ∈ feasibleInterdictions P ↔ IsFeasibleInterdiction P A' := by
  simp [feasibleInterdictions, IsFeasibleInterdiction]

/-- `feasibleInterdictions P` is always nonempty because it contains `∅`. -/
theorem feasibleInterdictions_nonempty [Fintype V] [∀ u v, Fintype (Q u v)] [Zero K] [LE K]
    (P : SPNIInstance Q K) :
    (feasibleInterdictions P).Nonempty :=
  ⟨∅, mem_feasibleInterdictions_iff.2 (isFeasibleInterdiction_empty P)⟩

/-- The exact SPNI optimal objective `max_{A' ∈ X} CALC-LENGTH(P, A')` (`main.tex:94`). -/
def spniOptimum [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K] (P : SPNIInstance Q K) : WithTop K :=
  (feasibleInterdictions P).sup' (feasibleInterdictions_nonempty P) (calcLength P)

/-- Every feasible interdiction set achieves at most `spniOptimum P`. -/
theorem calcLength_le_spniOptimum [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} (hA' : IsFeasibleInterdiction P A') :
    calcLength P A' ≤ spniOptimum P :=
  Finset.le_sup' (calcLength P) (mem_feasibleInterdictions_iff.2 hA')

/-- Some budget-feasible interdiction set attains `spniOptimum P`. -/
theorem exists_feasible_calcLength_eq_spniOptimum [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) :
    ∃ A' : InterdictionSet Q, IsFeasibleInterdiction P A' ∧ calcLength P A' = spniOptimum P := by
  obtain ⟨A', hA', heq⟩ :=
    Finset.exists_mem_eq_sup' (feasibleInterdictions_nonempty P) (calcLength P)
  exact ⟨A', mem_feasibleInterdictions_iff.1 hA', heq.symm⟩

/-- `spniOptimum P ≤ b` if and only if every budget-feasible interdiction set achieves at most
`b`. -/
theorem spniOptimum_le_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {b : WithTop K} :
    spniOptimum P ≤ b ↔ ∀ A' : InterdictionSet Q, IsFeasibleInterdiction P A' →
      calcLength P A' ≤ b := by
  unfold spniOptimum
  rw [Finset.sup'_le_iff]
  exact ⟨fun h A' hA' ↦ h A' (mem_feasibleInterdictions_iff.2 hA'),
    fun h A' hA' ↦ h A' (mem_feasibleInterdictions_iff.1 hA')⟩

end SPNIObjective

/-! ### Connected Partitions and Subproblem Arc Sets (`main.tex:124-126`) -/

section Partitions

variable {V : Type u} (Q : V → V → Type v)

/-- The undirected simple graph underlying the arrow family `Q` (via
`TauCeti.Quiver.underlyingGraph`). -/
def underlyingSimpleGraph : SimpleGraph V :=
  @TauCeti.Quiver.underlyingGraph V ⟨Q⟩

/-- Adjacency characterization of `underlyingSimpleGraph`. -/
theorem underlyingSimpleGraph_adj {a b : V} :
    (underlyingSimpleGraph Q).Adj a b ↔ a ≠ b ∧ (Nonempty (Q a b) ∨ Nonempty (Q b a)) :=
  @TauCeti.Quiver.underlyingGraph_adj V ⟨Q⟩ a b

/-- A node subset `N_p ⊆ N` is a *connected partition* of `G` if its induced subgraph is weakly
connected (`main.tex:124`). -/
def IsConnectedPartition (N_p : Finset V) : Prop :=
  ((underlyingSimpleGraph Q).induce (N_p : Set V)).Connected

/-- Characterization of `IsConnectedPartition`. -/
theorem isConnectedPartition_iff {N_p : Finset V} :
    IsConnectedPartition Q N_p ↔ ((underlyingSimpleGraph Q).induce (N_p : Set V)).Connected :=
  Iff.rfl

/-- Associated arcs `A_p = {(u, v) ∈ A | v ∈ N_p}` (`main.tex:125`). -/
def associatedArcs [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    (N_p : Finset V) : Finset (Arc Q) :=
  Finset.univ.filter fun a : Arc Q ↦ a.2.1 ∈ N_p

/-- Internal partition arcs `A_{p,1} = {(u, v) ∈ A | u ∈ N_p ∧ v ∈ N_p}` (`main.tex:125`). -/
def internalArcs [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    (N_p : Finset V) : Finset (Arc Q) :=
  Finset.univ.filter fun a : Arc Q ↦ a.1 ∈ N_p ∧ a.2.1 ∈ N_p

/-- Boundary incoming arcs `A_{p,2} = {(u, v) ∈ A | u ∉ N_p ∧ v ∈ N_p}` (`main.tex:125`). -/
def boundaryArcs [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    (N_p : Finset V) : Finset (Arc Q) :=
  Finset.univ.filter fun a : Arc Q ↦ a.1 ∉ N_p ∧ a.2.1 ∈ N_p

/-- Membership in `associatedArcs`. -/
@[simp]
theorem mem_associatedArcs_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    {N_p : Finset V} {a : Arc Q} :
    a ∈ associatedArcs Q N_p ↔ a.2.1 ∈ N_p := by
  simp [associatedArcs]

/-- Membership in `internalArcs`. -/
theorem mem_internalArcs_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    {N_p : Finset V} {a : Arc Q} :
    a ∈ internalArcs Q N_p ↔ a.1 ∈ N_p ∧ a.2.1 ∈ N_p := by
  simp [internalArcs]

/-- Membership in `boundaryArcs`. -/
theorem mem_boundaryArcs_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    {N_p : Finset V} {a : Arc Q} :
    a ∈ boundaryArcs Q N_p ↔ a.1 ∉ N_p ∧ a.2.1 ∈ N_p := by
  simp [boundaryArcs]

/-- `A_p = A_{p,1} ∪ A_{p,2}` (`main.tex:125`). -/
theorem associatedArcs_eq_union [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] (N_p : Finset V) :
    associatedArcs Q N_p = internalArcs Q N_p ∪ boundaryArcs Q N_p := by
  ext a
  simp only [mem_associatedArcs_iff, Finset.mem_union, mem_internalArcs_iff, mem_boundaryArcs_iff]
  by_cases h : a.1 ∈ N_p <;> simp [h]

/-- `A_{p,1}` and `A_{p,2}` are disjoint (`main.tex:125`). -/
theorem disjoint_internalArcs_boundaryArcs [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    (N_p : Finset V) :
    Disjoint (internalArcs Q N_p) (boundaryArcs Q N_p) := by
  rw [Finset.disjoint_left]
  intro a h₁ h₂
  exact (mem_boundaryArcs_iff Q).1 h₂ |>.1 ((mem_internalArcs_iff Q).1 h₁).1

/-- When `N_p = Finset.univ`, `associatedArcs` contains every arc, `internalArcs` contains every
arc, and `boundaryArcs` is empty. -/
@[simp]
theorem associatedArcs_univ [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] :
    associatedArcs Q (Finset.univ : Finset V) = Finset.univ := by
  ext a
  simp

/-- When `N_p = Finset.univ`, `internalArcs` equals `Finset.univ`. -/
@[simp]
theorem internalArcs_univ [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] :
    internalArcs Q (Finset.univ : Finset V) = Finset.univ := by
  ext a
  simp [mem_internalArcs_iff]

/-- When `N_p = Finset.univ`, `boundaryArcs` is empty. -/
@[simp]
theorem boundaryArcs_univ [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] :
    boundaryArcs Q (Finset.univ : Finset V) = ∅ := by
  ext a
  simp [mem_boundaryArcs_iff]

end Partitions

end Papers.arxiv_2307_07577
