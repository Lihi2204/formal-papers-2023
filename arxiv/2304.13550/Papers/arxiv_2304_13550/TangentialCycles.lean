module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pacôme Perrotin, Sylvain Sené, "Turning
   block-sequential automata networks into smaller parallel networks with isomorphic limit
   dynamics", arXiv:2304.13550, https://arxiv.org/abs/2304.13550. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13550.Reduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Tangential Cycles and Algorithm 3

This module formalizes the definition and structural theory of tangential cycles (TCs) together
with Algorithm 3 from Section 4 of Pacôme Perrotin and
Sylvain Sené, *Turning block-sequential automata networks into smaller parallel networks with
isomorphic limit dynamics* (`arXiv:2304.13550`).

## Main definitions

* `PathEdge`: directed edges between consecutive elements of a vertex list.
* `TangentialCycle`: a genuine structural decomposition of an automata network `F` whose
  interaction digraph `interactionDigraph F` consists of `numCycles ≥ 1` cycles sharing a unique
  nonempty tangent path `tangent` (starting at `central` and ending at `tangentEnd`) with
  pairwise-disjoint branch interiors `branches i`.
* `IsTangentialCycle`: existence of a `TangentialCycle` structure on `F`.
* `TangentialCycle.uniquePred`: the unique in-neighbor of any non-central automaton.
* `TangentialCycle.dist`: distance from the central automaton along the TC (`0` at `central`).
* `TangentialCycle.tangentLtCount`, `branchLtCount`, `cycleLtCount`: `<`-edge counts along the
  tangent, each branch, and each cycle.
* `HasMultipleInNeighbors`, `AlgoTCRedStep`, `AlgoTCRedReach`, `IsAlgoTCNormalForm`: Algorithm 3,
  restricting Algorithm 2's merge steps to pairs where at least one automaton has more than one
  in-neighbor in `G_I`.

## Main results

* `TangentialCycle.card_eq`: `Fintype.card S = tc.tangent.length + ∑ i, (tc.branches i).length`.
* `TangentialCycle.influences_central_iff` and `TangentialCycle.influences_noncentral_iff`: exact
  characterizations of in-neighbors for central and non-central automata.
* `TangentialCycle.ltEdgeCount_eq`: exact decomposition of `ltEdgeCount F Δ` into
  `tc.tangentLtCount Δ + ∑ i, tc.branchLtCount Δ i`.
* `TangentialCycle.cycleLtCount_lt_cycleLength`: every cycle has strictly fewer `<`-edges than its
  length.
* `algoTCRed_terminates` and `algoTCRedReach_sound`: Algorithm 3 terminates and preserves limit
  dynamics (as a restriction of Algorithm 2).
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-! ### Path edges along vertex lists -/

/-- `(u, v)` is a directed edge along the list `L` if `u` and `v` appear at consecutive positions
`i` and `i + 1` in `L`. -/
def PathEdge {S : Type u} (L : List S) (u v : S) : Prop :=
  ∃ i : ℕ, ∃ hi : i + 1 < L.length, L[i]'(by omega) = u ∧ L[i + 1]'hi = v

/-- Explicit index characterization of `PathEdge`. -/
theorem pathEdge_iff {S : Type u} (L : List S) (u v : S) :
    PathEdge L u v ↔
      ∃ i : ℕ, ∃ hi : i + 1 < L.length, L[i]'(by omega) = u ∧ L[i + 1]'hi = v := by
  rfl

/-- An empty list has no path edges. -/
@[simp]
theorem pathEdge_nil {S : Type u} (u v : S) : ¬ PathEdge ([] : List S) u v := by
  rintro ⟨_, hi, _⟩
  simp at hi

/-- A singleton list has no path edges. -/
@[simp]
theorem pathEdge_singleton {S : Type u} (a u v : S) : ¬ PathEdge [a] u v := by
  rintro ⟨_, hi, _⟩
  simp at hi

/-- Path edges of `a :: b :: rest` are `(a, b)` together with path edges of `b :: rest`. -/
theorem pathEdge_cons_cons {S : Type u} (a b : S) (rest : List S) (u v : S) :
    PathEdge (a :: b :: rest) u v ↔ (a = u ∧ b = v) ∨ PathEdge (b :: rest) u v := by
  constructor
  · rintro ⟨i, hi, hu, hv⟩
    cases i with
    | zero => exact Or.inl ⟨hu, hv⟩
    | succ i =>
      right
      refine ⟨i, by simp at hi ⊢; omega, ?_, ?_⟩
      · simpa using hu
      · simpa using hv
  · rintro (⟨rfl, rfl⟩ | ⟨i, hi, hu, hv⟩)
    · exact ⟨0, by simp, rfl, rfl⟩
    · refine ⟨i + 1, by simp at hi ⊢; omega, ?_, ?_⟩
      · simpa using hu
      · simpa using hv

/-- The source of a `PathEdge` belongs to the list. -/
theorem pathEdge_mem_left {S : Type u} {L : List S} {u v : S} (h : PathEdge L u v) : u ∈ L := by
  rcases h with ⟨i, hi, rfl, _⟩
  exact List.getElem_mem (by omega)

/-- The target of a `PathEdge` belongs to the list. -/
theorem pathEdge_mem_right {S : Type u} {L : List S} {u v : S} (h : PathEdge L u v) : v ∈ L := by
  rcases h with ⟨i, hi, _, rfl⟩
  exact List.getElem_mem hi

/-- Along a `Nodup` list, each vertex has at most one predecessor. -/
theorem pathEdge_unique_left {S : Type u} {L : List S} (hn : L.Nodup) {u₁ u₂ v : S}
    (h₁ : PathEdge L u₁ v) (h₂ : PathEdge L u₂ v) : u₁ = u₂ := by
  rcases h₁ with ⟨i₁, hi₁, rfl, hv₁⟩
  rcases h₂ with ⟨i₂, hi₂, rfl, hv₂⟩
  have hidx : i₁ + 1 = i₂ + 1 := (List.Nodup.getElem_inj_iff hn).mp (hv₁.trans hv₂.symm)
  have heq : i₁ = i₂ := by omega
  subst heq
  rfl

/-- Along a `Nodup` list, each vertex has at most one successor. -/
theorem pathEdge_unique_right {S : Type u} {L : List S} (hn : L.Nodup) {u v₁ v₂ : S}
    (h₁ : PathEdge L u v₁) (h₂ : PathEdge L u v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨i₁, hi₁, hu₁, rfl⟩
  rcases h₂ with ⟨i₂, hi₂, hu₂, rfl⟩
  have heq : i₁ = i₂ := (List.Nodup.getElem_inj_iff hn).mp (hu₁.trans hu₂.symm)
  subst heq
  rfl

/-- Number of `<`-edges along a list `L` under block-sequential schedule `Δ`. -/
@[expose]
def pathLtCount {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S) (L : List S) : ℕ :=
  ((List.finRange (L.length - 1)).filter fun i ↦
    decide (Δ.blockIdx (L[i.val]'(by omega)) < Δ.blockIdx (L[i.val + 1]'(by omega)))).length

/-- Filter-length expression for `pathLtCount`. -/
theorem pathLtCount_eq_filter_length {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (L : List S) :
    pathLtCount Δ L =
      ((List.finRange (L.length - 1)).filter fun i ↦
        decide (Δ.blockIdx (L[i.val]'(by omega)) < Δ.blockIdx (L[i.val + 1]'(by omega)))).length :=
  rfl

/-- An empty path has `0` `<`-edges. -/
@[simp]
theorem pathLtCount_nil {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S) :
    pathLtCount Δ [] = 0 :=
  rfl

/-- A singleton path has `0` `<`-edges. -/
@[simp]
theorem pathLtCount_singleton {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S)
    (a : S) : pathLtCount Δ [a] = 0 :=
  rfl

/-- Recursive step for `pathLtCount` on a path of length at least `2`. -/
theorem pathLtCount_cons_cons {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S)
    (a b : S) (rest : List S) :
    pathLtCount Δ (a :: b :: rest) =
      (if Δ.blockIdx a < Δ.blockIdx b then 1 else 0) + pathLtCount Δ (b :: rest) := by
  unfold pathLtCount
  have hfin : List.finRange (rest.length + 1) =
      (0 : Fin (rest.length + 1)) :: (List.finRange rest.length).map Fin.succ :=
    List.finRange_succ
  change ((List.finRange (rest.length + 1)).filter fun i ↦
      decide (Δ.blockIdx ((a :: b :: rest)[i.val]'(by simp only [List.length_cons]; omega)) <
        Δ.blockIdx ((a :: b :: rest)[i.val + 1]'(by simp only [List.length_cons]; omega)))).length =
    (if Δ.blockIdx a < Δ.blockIdx b then 1 else 0) +
      ((List.finRange rest.length).filter fun i ↦
        decide (Δ.blockIdx ((b :: rest)[i.val]'(by simp only [List.length_cons]; omega)) <
          Δ.blockIdx ((b :: rest)[i.val + 1]'(by simp only [List.length_cons]; omega)))).length
  rw [hfin, List.filter_cons, List.filter_map]
  have hcomp : ((fun i : Fin (rest.length + 1) ↦
      decide (Δ.blockIdx ((a :: b :: rest)[i.val]'(by simp only [List.length_cons]; omega)) <
        Δ.blockIdx ((a :: b :: rest)[i.val + 1]'(by simp only [List.length_cons]; omega)))) ∘
        Fin.succ) =
      fun i : Fin rest.length ↦
        decide (Δ.blockIdx ((b :: rest)[i.val]'(by simp only [List.length_cons]; omega)) <
          Δ.blockIdx ((b :: rest)[i.val + 1]'(by simp only [List.length_cons]; omega))) := by
    funext i; rfl
  rw [hcomp]
  by_cases h : Δ.blockIdx a < Δ.blockIdx b <;> simp [h, Nat.add_comm]

/-- `pathLtCount` is at most the number of edges `L.length - 1`. -/
theorem pathLtCount_le {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S) (L : List S) :
    pathLtCount Δ L ≤ L.length - 1 := by
  unfold pathLtCount
  calc
    ((List.finRange (L.length - 1)).filter _).length ≤ (List.finRange (L.length - 1)).length :=
      List.length_filter_le _ _
    _ = L.length - 1 := List.length_finRange

/-- If every edge along a nonempty list `L` is a `<`-edge, then `Δ.blockIdx` strictly increases
along `L` (in particular, `L.head < L.getLast` whenever `L.length ≥ 2`). -/
theorem blockIdx_strictMono_of_pathLtCount_eq {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) {L : List S} (hL : 1 ≤ L.length)
    (hall : pathLtCount Δ L = L.length - 1) :
    ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      Δ.blockIdx (L[i]'hi) < Δ.blockIdx (L[j]'hj) := by
  have hallStep : ∀ i (hi : i + 1 < L.length),
      Δ.blockIdx (L[i]'(by omega)) < Δ.blockIdx (L[i + 1]'hi) := by
    intro i hi
    let p : Fin (L.length - 1) → Bool := fun k ↦
      decide (Δ.blockIdx (L[k.val]'(by omega)) < Δ.blockIdx (L[k.val + 1]'(by omega)))
    have hfilt := List.length_filter_eq_length_iff (l := List.finRange (L.length - 1)) (p := p)
    have hlen : ((List.finRange (L.length - 1)).filter p).length =
        (List.finRange (L.length - 1)).length := by
      rw [List.length_finRange]; exact hall
    have hmem : (⟨i, by omega⟩ : Fin (L.length - 1)) ∈ List.finRange (L.length - 1) :=
      List.mem_finRange _
    exact of_decide_eq_true (hfilt.mp hlen ⟨i, by omega⟩ hmem)
  intro i j hi hj hij
  have haux : ∀ d (hd : i + d + 1 < L.length),
      Δ.blockIdx (L[i]'(by omega)) < Δ.blockIdx (L[i + d + 1]'hd) := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact hallStep i hd
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hallStep (i + d + 1) hd
      exact lt_trans h1 h2
  have hsub : i + (j - i - 1) + 1 = j := by omega
  have hres := haux (j - i - 1) (by omega)
  simpa [hsub] using hres

/-! ### Tangential Cycle structure -/

/-- A tangential cycle (TC) structure on an automata network `F` (`main.tex` Section 4):
`numCycles ≥ 1` directed cycles sharing a unique nonempty tangent path `tangent` (from `central`
to `tangentEnd`), with pairwise-disjoint branch interiors `branches i` disjoint from `tangent`
and at most one empty branch (representing the direct edge `tangentEnd → central`), such that
`interactionDigraph F` is precisely the union of the tangent edges and the branch edges. -/
structure TangentialCycle {S : Type u} {A : Type v} (F : AutomataNetwork S A) where
  /-- Number of cycles `k ≥ 1`. -/
  numCycles : ℕ
  /-- A tangential cycle has at least one cycle. -/
  numCycles_pos : 0 < numCycles
  /-- The shared tangent path `[p₀, ..., p_t]` (`p₀` = central automaton, `p_t` = tangent end). -/
  tangent : List S
  /-- The tangent contains at least the central automaton. -/
  tangent_nonempty : tangent ≠ []
  /-- Tangent vertices are pairwise distinct. -/
  tangent_nodup : tangent.Nodup
  /-- Internal vertices `[q_{i,1}, ..., q_{i,m_i}]` of each cycle `i` outside the tangent. -/
  branches : Fin numCycles → List S
  /-- Internal vertices of each branch are pairwise distinct. -/
  branches_nodup : ∀ i, (branches i).Nodup
  /-- Tangent vertices and branch interiors are disjoint. -/
  tangent_disjoint_branch : ∀ i, ∀ x ∈ tangent, x ∉ branches i
  /-- Distinct branch interiors are pairwise disjoint. -/
  branches_pairwise_disjoint : ∀ i j, i ≠ j → ∀ x ∈ branches i, x ∉ branches j
  /-- At most one branch has zero internal vertices (preventing parallel edges `p_t → p₀`). -/
  at_most_one_empty_branch : ∀ i j, branches i = [] → branches j = [] → i = j
  /-- Every automaton belongs to either the tangent or some branch interior. -/
  covers : ∀ s : S, s ∈ tangent ∨ ∃ i : Fin numCycles, s ∈ branches i
  /-- `interactionDigraph F` has exactly the edges of the tangent and all `numCycles` branches. -/
  adj_iff : ∀ u v : S,
    (interactionDigraph F).Adj u v ↔
      PathEdge tangent u v ∨
      ∃ i : Fin numCycles,
        PathEdge (tangent.getLast tangent_nonempty :: branches i ++
          [tangent.head tangent_nonempty]) u v

/-- Predicate asserting that an automata network `F` is a tangential cycle. -/
@[expose]
def IsTangentialCycle {S : Type u} {A : Type v} (F : AutomataNetwork S A) : Prop :=
  Nonempty (TangentialCycle F)

namespace TangentialCycle

variable {S : Type u} {A : Type v} {F : AutomataNetwork S A}

/-- The central automaton `p₀` (first vertex of the tangent). -/
@[expose]
def central (tc : TangentialCycle F) : S :=
  tc.tangent.head tc.tangent_nonempty

/-- `central` is the head of `tc.tangent`. -/
theorem central_eq_head (tc : TangentialCycle F) :
    tc.central = tc.tangent.head tc.tangent_nonempty :=
  rfl

/-- The end of the tangent `p_t` (last vertex of the tangent). -/
@[expose]
def tangentEnd (tc : TangentialCycle F) : S :=
  tc.tangent.getLast tc.tangent_nonempty

/-- `tangentEnd` is the last element of `tc.tangent`. -/
theorem tangentEnd_eq_getLast (tc : TangentialCycle F) :
    tc.tangentEnd = tc.tangent.getLast tc.tangent_nonempty :=
  rfl

/-- Length `t = tangent.length - 1` of the tangent (number of edges in the tangent; `0` when
only the central automaton is shared). -/
@[expose]
def tangentLength (tc : TangentialCycle F) : ℕ :=
  tc.tangent.length - 1

/-- `tangentLength` equals `tc.tangent.length - 1`. -/
theorem tangentLength_eq (tc : TangentialCycle F) :
    tc.tangentLength = tc.tangent.length - 1 :=
  rfl

/-- The full directed path of branch `i` from `tangentEnd` to `central`. -/
@[expose]
def branchPath (tc : TangentialCycle F) (i : Fin tc.numCycles) : List S :=
  tc.tangentEnd :: tc.branches i ++ [tc.central]

/-- Explicit list representation of `tc.branchPath i`. -/
theorem branchPath_eq (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    tc.branchPath i = tc.tangentEnd :: tc.branches i ++ [tc.central] :=
  rfl

/-- Adjacency characterization phrased directly in terms of `tc.branchPath`. -/
theorem adj_iff_branchPath (tc : TangentialCycle F) (u v : S) :
    (interactionDigraph F).Adj u v ↔
      PathEdge tc.tangent u v ∨ ∃ i : Fin tc.numCycles, PathEdge (tc.branchPath i) u v :=
  tc.adj_iff u v

/-- Length (number of automata = number of edges) of cycle `i`. -/
@[expose]
def cycleLength (tc : TangentialCycle F) (i : Fin tc.numCycles) : ℕ :=
  tc.tangent.length + (tc.branches i).length

/-- Cycle length formula in terms of tangent and branch lengths. -/
theorem cycleLength_eq (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    tc.cycleLength i = tc.tangent.length + (tc.branches i).length := by
  rfl

/-- Length of the largest cycle in `tc`. -/
def maxCycleLength (tc : TangentialCycle F) : ℕ :=
  Finset.univ.sup' ⟨⟨0, tc.numCycles_pos⟩, Finset.mem_univ _⟩ tc.cycleLength

/-- `maxCycleLength` is bounded above by any upper bound on all cycle lengths. -/
theorem maxCycleLength_le (tc : TangentialCycle F) {m : ℕ}
    (h : ∀ i : Fin tc.numCycles, tc.cycleLength i ≤ m) :
    tc.maxCycleLength ≤ m :=
  Finset.sup'_le _ _ fun i _ ↦ h i

/-- Every cycle length is positive. -/
theorem cycleLength_pos (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    0 < tc.cycleLength i := by
  have hpos : 0 < tc.tangent.length := List.length_pos_of_ne_nil tc.tangent_nonempty
  unfold cycleLength
  omega

/-- Every cycle length is at most `maxCycleLength`. -/
theorem cycleLength_le_maxCycleLength (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    tc.cycleLength i ≤ tc.maxCycleLength :=
  Finset.le_sup' tc.cycleLength (Finset.mem_univ i)

/-- `maxCycleLength` is attained by some cycle. -/
theorem exists_cycleLength_eq_maxCycleLength (tc : TangentialCycle F) :
    ∃ i : Fin tc.numCycles, tc.cycleLength i = tc.maxCycleLength := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, tc.numCycles_pos⟩, Finset.mem_univ _⟩
    tc.cycleLength
  exact ⟨i, hi.symm⟩

/-- `central` belongs to `tangent`. -/
theorem central_mem_tangent (tc : TangentialCycle F) : tc.central ∈ tc.tangent :=
  List.head_mem tc.tangent_nonempty

/-- `tangentEnd` belongs to `tangent`. -/
theorem tangentEnd_mem_tangent (tc : TangentialCycle F) : tc.tangentEnd ∈ tc.tangent :=
  List.getLast_mem tc.tangent_nonempty

/-- `central` does not lie in any branch interior. -/
theorem central_notMem_branch (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    tc.central ∉ tc.branches i :=
  tc.tangent_disjoint_branch i tc.central tc.central_mem_tangent

/-- `tangentEnd` does not lie in any branch interior. -/
theorem tangentEnd_notMem_branch (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    tc.tangentEnd ∉ tc.branches i :=
  tc.tangent_disjoint_branch i tc.tangentEnd tc.tangentEnd_mem_tangent

/-- Length of `branchPath i` is `(branches i).length + 2`. -/
theorem length_branchPath (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    (tc.branchPath i).length = (tc.branches i).length + 2 := by
  simp [branchPath]

/-- Element 0 of `branchPath i` is `tangentEnd`. -/
theorem branchPath_getElem_zero (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    (tc.branchPath i)[0]'(by rw [tc.length_branchPath]; omega) = tc.tangentEnd := by
  rfl

/-- Last element of `branchPath i` (index `(branches i).length + 1`) is `central`. -/
theorem branchPath_getElem_last (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    (tc.branchPath i)[(tc.branches i).length + 1]'(by rw [tc.length_branchPath]; omega) =
      tc.central := by
  simp [branchPath]

/-- Internal element `j + 1` of `branchPath i` (`j < (branches i).length`) is `(branches i)[j]`. -/
theorem branchPath_getElem_succ (tc : TangentialCycle F) (i : Fin tc.numCycles)
    {j : ℕ} (hj : j < (tc.branches i).length) :
    (tc.branchPath i)[j + 1]'(by rw [tc.length_branchPath]; omega) = (tc.branches i)[j]'hj := by
  simp [branchPath, List.getElem_append_left hj]

/-- The in-neighbor of `central` along branch `i`: `tangentEnd` if `branches i = []`, otherwise
the last internal vertex of `branches i`. -/
@[expose]
def branchLast (tc : TangentialCycle F) (i : Fin tc.numCycles) : S :=
  (tc.branchPath i)[(tc.branches i).length]'(by rw [tc.length_branchPath]; omega)

/-- Element characterization of `tc.branchLast i`. -/
theorem branchLast_eq (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    tc.branchLast i =
      (tc.branchPath i)[(tc.branches i).length]'(by rw [tc.length_branchPath]; omega) :=
  rfl

/-- The out-neighbor of `tangentEnd` along branch `i`: `central` if `branches i = []`, otherwise
the first internal vertex of `branches i`. -/
@[expose]
def branchFirst (tc : TangentialCycle F) (i : Fin tc.numCycles) : S :=
  (tc.branchPath i)[1]'(by rw [tc.length_branchPath]; omega)

/-- Element characterization of `tc.branchFirst i`. -/
theorem branchFirst_eq (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    tc.branchFirst i = (tc.branchPath i)[1]'(by rw [tc.length_branchPath]; omega) :=
  rfl

/-- Every branch `i` contributes an edge `(branchLast i, central)` to `interactionDigraph F`. -/
theorem branchLast_influences_central (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    Influences F (tc.branchLast i) tc.central := by
  rw [← interactionDigraph_adj, tc.adj_iff_branchPath]
  right
  refine ⟨i, (tc.branches i).length, by rw [tc.length_branchPath]; omega, rfl, ?_⟩
  exact tc.branchPath_getElem_last i

/-- Distinct branches have distinct in-neighbors of `central`. -/
theorem branchLast_injective (tc : TangentialCycle F) :
    Function.Injective tc.branchLast := by
  intro i j hij
  by_cases hi : tc.branches i = []
  · by_cases hj : tc.branches j = []
    · exact tc.at_most_one_empty_branch i j hi hj
    · exfalso
      have hli : tc.branchLast i = tc.tangentEnd := by simp [branchLast, branchPath, hi]
      have hlj_mem : tc.branchLast j ∈ tc.branches j := by
        have hpos : 0 < (tc.branches j).length := List.length_pos_of_ne_nil hj
        have h1 : tc.branchLast j = (tc.branches j)[(tc.branches j).length - 1]'(by omega) := by
          have hsub : (tc.branches j).length - 1 + 1 = (tc.branches j).length := by omega
          have h2 := tc.branchPath_getElem_succ j (j := (tc.branches j).length - 1) (by omega)
          simpa [branchLast, hsub] using h2
        rw [h1]
        exact List.getElem_mem _
      rw [← hij, hli] at hlj_mem
      exact tc.tangentEnd_notMem_branch j hlj_mem
  · by_cases hj : tc.branches j = []
    · exfalso
      have hlj : tc.branchLast j = tc.tangentEnd := by simp [branchLast, branchPath, hj]
      have hli_mem : tc.branchLast i ∈ tc.branches i := by
        have hpos : 0 < (tc.branches i).length := List.length_pos_of_ne_nil hi
        have h1 : tc.branchLast i = (tc.branches i)[(tc.branches i).length - 1]'(by omega) := by
          have hsub : (tc.branches i).length - 1 + 1 = (tc.branches i).length := by omega
          have h2 := tc.branchPath_getElem_succ i (j := (tc.branches i).length - 1) (by omega)
          simpa [branchLast, hsub] using h2
        rw [h1]
        exact List.getElem_mem _
      rw [hij, hlj] at hli_mem
      exact tc.tangentEnd_notMem_branch i hli_mem
    · by_contra hne
      have hli_mem : tc.branchLast i ∈ tc.branches i := by
        have hpos : 0 < (tc.branches i).length := List.length_pos_of_ne_nil hi
        have h1 : tc.branchLast i = (tc.branches i)[(tc.branches i).length - 1]'(by omega) := by
          have hsub : (tc.branches i).length - 1 + 1 = (tc.branches i).length := by omega
          have h2 := tc.branchPath_getElem_succ i (j := (tc.branches i).length - 1) (by omega)
          simpa [branchLast, hsub] using h2
        rw [h1]
        exact List.getElem_mem _
      have hlj_mem : tc.branchLast j ∈ tc.branches j := by
        have hpos : 0 < (tc.branches j).length := List.length_pos_of_ne_nil hj
        have h1 : tc.branchLast j = (tc.branches j)[(tc.branches j).length - 1]'(by omega) := by
          have hsub : (tc.branches j).length - 1 + 1 = (tc.branches j).length := by omega
          have h2 := tc.branchPath_getElem_succ j (j := (tc.branches j).length - 1) (by omega)
          simpa [branchLast, hsub] using h2
        rw [h1]
        exact List.getElem_mem _
      rw [← hij] at hlj_mem
      exact tc.branches_pairwise_disjoint i j hne (tc.branchLast i) hli_mem hlj_mem

/-- Exact characterization of the in-neighbors of `central`: precisely `{ branchLast i }`. -/
theorem influences_central_iff (tc : TangentialCycle F) (u : S) :
    Influences F u tc.central ↔ ∃ i : Fin tc.numCycles, u = tc.branchLast i := by
  rw [← interactionDigraph_adj, tc.adj_iff_branchPath]
  constructor
  · rintro (⟨k, hk, _, hck⟩ | ⟨i, k, hk, rfl, hck⟩)
    · exfalso
      have h0 : tc.tangent[0]'(List.length_pos_of_ne_nil tc.tangent_nonempty) = tc.central :=
        (List.head_eq_getElem tc.tangent_nonempty).symm
      have heq : k + 1 = 0 := (List.Nodup.getElem_inj_iff tc.tangent_nodup).mp (hck.trans h0.symm)
      omega
    · have hlen : (tc.branchPath i).length = (tc.branches i).length + 2 := tc.length_branchPath i
      by_cases hklast : k = (tc.branches i).length
      · subst hklast
        exact ⟨i, rfl⟩
      · exfalso
        have hklt : k < (tc.branches i).length := by omega
        have hmem : (tc.branchPath i)[k + 1]'hk ∈ tc.branches i := by
          rw [tc.branchPath_getElem_succ i hklt]
          exact List.getElem_mem hklt
        rw [hck] at hmem
        exact tc.central_notMem_branch i hmem
  · rintro ⟨i, rfl⟩
    right
    refine ⟨i, (tc.branches i).length, by rw [tc.length_branchPath]; omega, rfl, ?_⟩
    exact tc.branchPath_getElem_last i

/-- Exact cardinality of the automata set `S` of a tangential cycle. -/
theorem card_eq [Fintype S] (tc : TangentialCycle F) :
    Fintype.card S = tc.tangent.length + ∑ i : Fin tc.numCycles, (tc.branches i).length := by
  classical
  let T : Finset S := tc.tangent.toFinset
  let B : Fin tc.numCycles → Finset S := fun i ↦ (tc.branches i).toFinset
  have huniv : (Finset.univ : Finset S) = T ∪ Finset.univ.biUnion B := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_iff,
      List.mem_toFinset, T, B]
    rcases tc.covers s with ht | ⟨i, hb⟩
    · exact Or.inl ht
    · exact Or.inr ⟨i, trivial, hb⟩
  have hdisjTB : Disjoint T (Finset.univ.biUnion B) := by
    rw [Finset.disjoint_left]
    intro x hxT hxB
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, T, B] at hxT hxB
    rcases hxB with ⟨i, hi⟩
    exact tc.tangent_disjoint_branch i x hxT hi
  have hdisjB : Set.PairwiseDisjoint (Finset.univ : Finset (Fin tc.numCycles)) B := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [List.mem_toFinset, B] at hxi hxj
    exact tc.branches_pairwise_disjoint i j hij x hxi hxj
  rw [← Finset.card_univ, huniv, Finset.card_union_of_disjoint hdisjTB,
    Finset.card_biUnion hdisjB]
  have hTcard : T.card = tc.tangent.length := List.toFinset_card_of_nodup tc.tangent_nodup
  have hBcard : ∀ i, (B i).card = (tc.branches i).length :=
    fun i ↦ List.toFinset_card_of_nodup (tc.branches_nodup i)
  simp [hTcard, hBcard]

/-- Every non-central vertex `v ≠ tc.central` has a unique in-neighbor in `interactionDigraph F`. -/
theorem existsUnique_pred (tc : TangentialCycle F) {v : S} (hv : v ≠ tc.central) :
    ∃! u : S, Influences F u v := by
  rcases tc.covers v with hvt | ⟨i, hvb⟩
  · -- `v` is in `tangent` at some index `j + 1` (since `v ≠ central = tangent[0]`).
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hvt
    have hpos : 0 < idx := by
      by_contra h0
      have hz : idx = 0 := by omega
      subst hz
      apply hv
      rw [← hget]
      exact (List.head_eq_getElem tc.tangent_nonempty).symm
    refine ⟨tc.tangent[idx - 1]'(by omega), ?_, ?_⟩
    · change Influences F _ v
      rw [← interactionDigraph_adj, tc.adj_iff_branchPath]
      left
      refine ⟨idx - 1, by omega, rfl, ?_⟩
      have hsub : idx - 1 + 1 = idx := by omega
      simpa [hsub] using hget
    · intro u hu
      change Influences F u v at hu
      rw [← interactionDigraph_adj, tc.adj_iff_branchPath] at hu
      rcases hu with hpt | ⟨j, k, hk, rfl, hget'⟩
      · have hv_edge : PathEdge tc.tangent (tc.tangent[idx - 1]'(by omega)) v := by
          refine ⟨idx - 1, by omega, rfl, ?_⟩
          have hsub : idx - 1 + 1 = idx := by omega
          simpa [hsub] using hget
        exact pathEdge_unique_left tc.tangent_nodup hpt hv_edge
      · exfalso
        have hlen : (tc.branchPath j).length = (tc.branches j).length + 2 := tc.length_branchPath j
        by_cases hklast : k = (tc.branches j).length
        · subst hklast
          have hvc : tc.central = v := (tc.branchPath_getElem_last j).symm.trans hget'
          exact hv hvc.symm
        · have hklt : k < (tc.branches j).length := by omega
          have hmem : v ∈ tc.branches j := by
            rw [← hget', tc.branchPath_getElem_succ j hklt]
            exact List.getElem_mem hklt
          exact tc.tangent_disjoint_branch j v hvt hmem
  · -- `v` is in `branches i` at some index `idx`.
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hvb
    refine ⟨(tc.branchPath i)[idx]'(by rw [tc.length_branchPath]; omega), ?_, ?_⟩
    · change Influences F _ v
      rw [← interactionDigraph_adj, tc.adj_iff_branchPath]
      right
      refine ⟨i, idx, by rw [tc.length_branchPath]; omega, rfl, ?_⟩
      rw [tc.branchPath_getElem_succ i hidx, hget]
    · intro u hu
      change Influences F u v at hu
      rw [← interactionDigraph_adj, tc.adj_iff_branchPath] at hu
      rcases hu with hpt | ⟨j, k, hk, rfl, hget'⟩
      · exfalso
        exact tc.tangent_disjoint_branch i v (pathEdge_mem_right hpt) hvb
      · have hlen : (tc.branchPath j).length = (tc.branches j).length + 2 := tc.length_branchPath j
        by_cases hklast : k = (tc.branches j).length
        · subst hklast
          have hvc : tc.central = v := (tc.branchPath_getElem_last j).symm.trans hget'
          exact absurd hvc.symm hv
        · have hklt : k < (tc.branches j).length := by omega
          have hvj : v ∈ tc.branches j := by
            rw [← hget', tc.branchPath_getElem_succ j hklt]
            exact List.getElem_mem hklt
          have hij : j = i := by
            by_contra hne
            exact tc.branches_pairwise_disjoint j i hne v hvj hvb
          subst hij
          have hget'' : (tc.branches j)[k]'hklt = (tc.branches j)[idx]'hidx := by
            rw [← tc.branchPath_getElem_succ j hklt, hget', hget]
          have hki : k = idx := (List.Nodup.getElem_inj_iff (tc.branches_nodup j)).mp hget''
          subst hki
          rfl

/-- The unique in-neighbor of a non-central automaton `v ≠ tc.central`. -/
noncomputable def uniquePred (tc : TangentialCycle F) (v : S) (hv : v ≠ tc.central) : S :=
  (tc.existsUnique_pred hv).choose

/-- `uniquePred v hv` influences `v`. -/
theorem uniquePred_influences (tc : TangentialCycle F) {v : S} (hv : v ≠ tc.central) :
    Influences F (tc.uniquePred v hv) v :=
  (tc.existsUnique_pred hv).choose_spec.1

/-- `u` influences non-central `v` iff `u = tc.uniquePred v hv`. -/
theorem influences_noncentral_iff (tc : TangentialCycle F) {u v : S} (hv : v ≠ tc.central) :
    Influences F u v ↔ u = tc.uniquePred v hv := by
  constructor
  · intro h
    exact (tc.existsUnique_pred hv).choose_spec.2 u h
  · rintro rfl
    exact tc.uniquePred_influences hv

/-- Every non-central local function `F · v` factors through its unique predecessor. -/
theorem exists_unary_noncentral [Finite S] [Nonempty A] (tc : TangentialCycle F)
    {v : S} (hv : v ≠ tc.central) :
    ∃ g : A → A, ∀ x : S → A, F x v = g (x (tc.uniquePred v hv)) := by
  apply exists_unary_of_unique_dep (f := fun x ↦ F x v)
  intro w hw
  exact (tc.influences_noncentral_iff hv).mp (influences_iff_dependsOnCoord.mpr hw)

/-- Predicate asserting that every non-central local function of `tc` is a bijection of its unique
input coordinate (automatic for Boolean networks `A = Bool`). -/
@[expose]
def IsNonCentralBijective (tc : TangentialCycle F) : Prop :=
  ∀ (v : S) (hv : v ≠ tc.central),
    ∃ g : A → A, Function.Bijective g ∧ ∀ x : S → A, F x v = g (x (tc.uniquePred v hv))

/-- Extract the bijective unary map for a non-central vertex under `IsNonCentralBijective`. -/
theorem IsNonCentralBijective.exists_bijective {tc : TangentialCycle F}
    (h : tc.IsNonCentralBijective) (v : S) (hv : v ≠ tc.central) :
    ∃ g : A → A, Function.Bijective g ∧ ∀ x : S → A, F x v = g (x (tc.uniquePred v hv)) :=
  h v hv

/-- In any Boolean tangential cycle, every non-central local function is automatically bijective
in its unique input. -/
theorem isNonCentralBijective_of_bool [Finite S] {F : AutomataNetwork S Bool}
    (tc : TangentialCycle F) : tc.IsNonCentralBijective := by
  intro v hv
  obtain ⟨g, hg⟩ := tc.exists_unary_noncentral hv
  have hinf : Influences F (tc.uniquePred v hv) v := tc.uniquePred_influences hv
  have hnc : ∃ a b : Bool, g a ≠ g b := by
    rcases influences_iff_exists_diff.mp hinf with ⟨x, x', _, hne⟩
    refine ⟨x (tc.uniquePred v hv), x' (tc.uniquePred v hv), ?_⟩
    rwa [← hg x, ← hg x']
  exact ⟨g, (bool_nonconst_iff_bijective g).mp hnc, hg⟩

/-- In any Boolean tangential cycle, the central local function is automatically surjective onto
`Bool` (because `central` has at least one in-neighbor, so `F · central` is non-constant). -/
theorem surjective_central_of_bool {F : AutomataNetwork S Bool}
    (tc : TangentialCycle F) : Function.Surjective (fun x : S → Bool ↦ F x tc.central) := by
  have hinf : Influences F (tc.branchLast ⟨0, tc.numCycles_pos⟩) tc.central :=
    tc.branchLast_influences_central ⟨0, tc.numCycles_pos⟩
  rcases influences_iff_exists_diff.mp hinf with ⟨x, x', _, hne⟩
  intro b
  cases hx : F x tc.central <;> cases hx' : F x' tc.central
  · exact absurd (hx.trans hx'.symm) hne
  · cases b
    · exact ⟨x, hx⟩
    · exact ⟨x', hx'⟩
  · cases b
    · exact ⟨x', hx'⟩
    · exact ⟨x, hx⟩
  · exact absurd (hx.trans hx'.symm) hne

/-- Distance of vertex `s` from `tc.central` along the tangential cycle (`0` at `central`,
`j` at `tangent[j]`, `tangent.length + j` at `(branches i)[j]`). -/
noncomputable def dist [DecidableEq S] (tc : TangentialCycle F) (s : S) : ℕ :=
  if h : s ∈ tc.tangent then
    tc.tangent.idxOf s
  else
    let hi : ∃ i : Fin tc.numCycles, s ∈ tc.branches i :=
      (tc.covers s).resolve_left h
    tc.tangent.length + (tc.branches hi.choose).idxOf s

/-- `dist tc.central = 0`. -/
theorem dist_central [DecidableEq S] (tc : TangentialCycle F) :
    tc.dist tc.central = 0 := by
  simp only [dist, tc.central_mem_tangent, ↓reduceDIte]
  have hhead : tc.tangent[0]'(List.length_pos_of_ne_nil tc.tangent_nonempty) = tc.central :=
    (List.head_eq_getElem tc.tangent_nonempty).symm
  have hidx := List.Nodup.idxOf_getElem tc.tangent_nodup 0
    (List.length_pos_of_ne_nil tc.tangent_nonempty)
  rwa [hhead] at hidx

/-- Distance of tangent vertex `tangent[j]` is `j`. -/
theorem dist_tangent_getElem [DecidableEq S] (tc : TangentialCycle F)
    {j : ℕ} (hj : j < tc.tangent.length) :
    tc.dist (tc.tangent[j]'hj) = j := by
  have hmem : tc.tangent[j]'hj ∈ tc.tangent := List.getElem_mem hj
  simp only [dist, hmem, ↓reduceDIte]
  exact List.Nodup.idxOf_getElem tc.tangent_nodup j hj

/-- Distance of branch vertex `(branches i)[j]` is `tangent.length + j`. -/
theorem dist_branch_getElem [DecidableEq S] (tc : TangentialCycle F)
    (i : Fin tc.numCycles) {j : ℕ} (hj : j < (tc.branches i).length) :
    tc.dist ((tc.branches i)[j]'hj) = tc.tangent.length + j := by
  have hmem : (tc.branches i)[j]'hj ∈ tc.branches i := List.getElem_mem hj
  have hnt : (tc.branches i)[j]'hj ∉ tc.tangent :=
    fun ht ↦ tc.tangent_disjoint_branch i _ ht hmem
  simp only [dist, hnt, ↓reduceDIte]
  have hi : ∃ k : Fin tc.numCycles, (tc.branches i)[j]'hj ∈ tc.branches k := ⟨i, hmem⟩
  have heq : hi.choose = i := by
    by_contra hne
    exact tc.branches_pairwise_disjoint hi.choose i hne _ hi.choose_spec hmem
  have hidx : (tc.branches hi.choose).idxOf ((tc.branches i)[j]'hj) = j := by
    rw [heq]
    exact List.Nodup.idxOf_getElem (tc.branches_nodup i) j hj
  rw [hidx]

/-- `central` is the unique vertex at distance `0`. -/
theorem dist_eq_zero_iff [DecidableEq S] (tc : TangentialCycle F) (s : S) :
    tc.dist s = 0 ↔ s = tc.central := by
  constructor
  · intro h0
    rcases tc.covers s with hst | ⟨i, hsb⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
      rw [tc.dist_tangent_getElem hj] at h0
      subst h0
      exact (List.head_eq_getElem tc.tangent_nonempty).symm
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsb
      rw [tc.dist_branch_getElem i hj] at h0
      have hpos : 0 < tc.tangent.length := List.length_pos_of_ne_nil tc.tangent_nonempty
      omega
  · rintro rfl
    exact tc.dist_central

/-- Every vertex has distance strictly less than `tc.maxCycleLength`. -/
theorem dist_lt_maxCycleLength [DecidableEq S] (tc : TangentialCycle F) (s : S) :
    tc.dist s < tc.maxCycleLength := by
  rcases tc.covers s with hst | ⟨i, hsb⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    rw [tc.dist_tangent_getElem hj]
    have hle := tc.cycleLength_le_maxCycleLength ⟨0, tc.numCycles_pos⟩
    unfold cycleLength at hle
    omega
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsb
    rw [tc.dist_branch_getElem i hj]
    have hle := tc.cycleLength_le_maxCycleLength i
    unfold cycleLength at hle
    omega

/-- The unique predecessor of any non-central vertex `v` lies at distance `dist v - 1`. -/
theorem dist_uniquePred [DecidableEq S] (tc : TangentialCycle F) {v : S} (hv : v ≠ tc.central) :
    tc.dist (tc.uniquePred v hv) + 1 = tc.dist v := by
  rcases tc.covers v with hvt | ⟨i, hvb⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvt
    have hpos : 0 < j := by
      by_contra h0
      have hz : j = 0 := by omega
      subst hz
      exact hv (List.head_eq_getElem tc.tangent_nonempty).symm
    have hpred : tc.uniquePred (tc.tangent[j]'hj) hv = tc.tangent[j - 1]'(by omega) := by
      symm
      rw [← tc.influences_noncentral_iff hv, ← interactionDigraph_adj, tc.adj_iff]
      left
      refine ⟨j - 1, by omega, rfl, ?_⟩
      have hsub : j - 1 + 1 = j := by omega
      simp [hsub]
    rw [hpred, tc.dist_tangent_getElem (by omega), tc.dist_tangent_getElem hj]
    omega
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvb
    have hpred : tc.uniquePred ((tc.branches i)[j]'hj) hv =
        (tc.branchPath i)[j]'(by rw [tc.length_branchPath]; omega) := by
      symm
      rw [← tc.influences_noncentral_iff hv, ← interactionDigraph_adj, tc.adj_iff_branchPath]
      right
      refine ⟨i, j, by rw [tc.length_branchPath]; omega, rfl, ?_⟩
      exact tc.branchPath_getElem_succ i hj
    rw [hpred, tc.dist_branch_getElem i hj]
    cases j with
    | zero =>
      have h0 : (tc.branchPath i)[0]'(by rw [tc.length_branchPath]; omega) = tc.tangentEnd := rfl
      rw [h0]
      have hlast : tc.tangentEnd =
          tc.tangent[tc.tangent.length - 1]'(by
            have := List.length_pos_of_ne_nil tc.tangent_nonempty; omega) :=
        List.getLast_eq_getElem tc.tangent_nonempty
      rw [hlast, tc.dist_tangent_getElem]
      have := List.length_pos_of_ne_nil tc.tangent_nonempty
      omega
    | succ j' =>
      rw [tc.branchPath_getElem_succ i (by omega), tc.dist_branch_getElem i (by omega)]
      omega

/-- Distance of `branchLast i` is `cycleLength i - 1`. -/
theorem dist_branchLast [DecidableEq S] (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    tc.dist (tc.branchLast i) = tc.cycleLength i - 1 := by
  cases hbi : tc.branches i with
  | nil =>
    have hbl : tc.branchLast i = tc.tangentEnd := by simp [branchLast, branchPath, hbi]
    rw [hbl]
    have hlast : tc.tangentEnd =
        tc.tangent[tc.tangent.length - 1]'(by
          have := List.length_pos_of_ne_nil tc.tangent_nonempty; omega) :=
      List.getLast_eq_getElem tc.tangent_nonempty
    rw [hlast, tc.dist_tangent_getElem]
    simp [cycleLength, hbi]
  | cons a rest =>
    have hpos : 0 < (tc.branches i).length := by simp [hbi]
    have hsub : (tc.branches i).length - 1 + 1 = (tc.branches i).length := by omega
    have hbl : tc.branchLast i = (tc.branches i)[(tc.branches i).length - 1]'(by omega) := by
      have h2 := tc.branchPath_getElem_succ i (j := (tc.branches i).length - 1) (by omega)
      simpa [branchLast, hsub] using h2
    rw [hbl, tc.dist_branch_getElem i (by omega)]
    unfold cycleLength
    omega

/-- Every distance `d < tc.maxCycleLength` is realized by some vertex of `tc`. -/
theorem exists_dist_eq [DecidableEq S] (tc : TangentialCycle F) {d : ℕ}
    (hd : d < tc.maxCycleLength) : ∃ s : S, tc.dist s = d := by
  obtain ⟨i, hi⟩ := tc.exists_cycleLength_eq_maxCycleLength
  by_cases hdt : d < tc.tangent.length
  · exact ⟨tc.tangent[d]'hdt, tc.dist_tangent_getElem hdt⟩
  · have hdb : d - tc.tangent.length < (tc.branches i).length := by
      unfold cycleLength at hi
      omega
    refine ⟨(tc.branches i)[d - tc.tangent.length]'hdb, ?_⟩
    rw [tc.dist_branch_getElem i hdb]
    omega

/-- Every vertex of a tangential cycle has at least one out-neighbor: either it equals
`tc.branchLast i` (influencing `tc.central`), or it is the unique predecessor of some non-central
vertex `v`. -/
theorem exists_out_edge (tc : TangentialCycle F) (u : S) :
    (∃ i : Fin tc.numCycles, u = tc.branchLast i) ∨
      ∃ (v : S) (hv : v ≠ tc.central), tc.uniquePred v hv = u := by
  rcases tc.covers u with hut | ⟨i, hub⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hut
    by_cases hlast : j + 1 < tc.tangent.length
    · right
      have hvne : tc.tangent[j + 1]'hlast ≠ tc.central := by
        intro hEq
        have h0 : tc.tangent[0]'(List.length_pos_of_ne_nil tc.tangent_nonempty) = tc.central :=
          (List.head_eq_getElem tc.tangent_nonempty).symm
        have := (List.Nodup.getElem_inj_iff tc.tangent_nodup).mp (hEq.trans h0.symm)
        omega
      refine ⟨tc.tangent[j + 1]'hlast, hvne, ?_⟩
      symm
      rw [← tc.influences_noncentral_iff hvne, ← interactionDigraph_adj, tc.adj_iff_branchPath]
      exact Or.inl ⟨j, hlast, rfl, rfl⟩
    · -- `u = tangentEnd`: branch `0` gives either `branchLast 0` or `(branches 0)[0]`.
      have hu_end : tc.tangent[j]'hj = tc.tangentEnd := by
        have hjeq : j = tc.tangent.length - 1 := by omega
        subst hjeq
        exact (List.getLast_eq_getElem tc.tangent_nonempty).symm
      let i0 : Fin tc.numCycles := ⟨0, tc.numCycles_pos⟩
      cases hb0 : tc.branches i0 with
      | nil =>
        left
        refine ⟨i0, ?_⟩
        rw [hu_end]
        simp [branchLast, branchPath, hb0]
      | cons a rest =>
        right
        have hpos : 0 < (tc.branches i0).length := by simp [hb0]
        have hvne : (tc.branches i0)[0]'hpos ≠ tc.central := by
          intro hEq
          have hmem : tc.central ∈ tc.branches i0 := hEq ▸ List.getElem_mem hpos
          exact tc.central_notMem_branch i0 hmem
        refine ⟨(tc.branches i0)[0]'hpos, hvne, ?_⟩
        symm
        rw [← tc.influences_noncentral_iff hvne, ← interactionDigraph_adj, tc.adj_iff_branchPath]
        right
        refine ⟨i0, 0, by rw [tc.length_branchPath]; omega, ?_, ?_⟩
        · rw [tc.branchPath_getElem_zero i0, hu_end]
        · exact tc.branchPath_getElem_succ i0 hpos
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hub
    by_cases hlast : j + 1 < (tc.branches i).length
    · right
      have hvne : (tc.branches i)[j + 1]'hlast ≠ tc.central := by
        intro hEq
        have hmem : tc.central ∈ tc.branches i := hEq ▸ List.getElem_mem hlast
        exact tc.central_notMem_branch i hmem
      refine ⟨(tc.branches i)[j + 1]'hlast, hvne, ?_⟩
      symm
      rw [← tc.influences_noncentral_iff hvne, ← interactionDigraph_adj, tc.adj_iff_branchPath]
      right
      refine ⟨i, j + 1, by rw [tc.length_branchPath]; omega, ?_, ?_⟩
      · exact tc.branchPath_getElem_succ i hj
      · exact tc.branchPath_getElem_succ i hlast
    · left
      refine ⟨i, ?_⟩
      have hjeq : j + 1 = (tc.branches i).length := by omega
      have hget := tc.branchPath_getElem_succ i hj
      simpa [branchLast, hjeq] using hget.symm

/-! ### `<`-edge count decomposition on tangential cycles -/

/-- Number of `<`-edges on the tangent path `tc.tangent`. -/
@[expose]
def tangentLtCount [DecidableEq S] (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) : ℕ :=
  pathLtCount Δ tc.tangent

/-- `tangentLtCount` equals `pathLtCount Δ tc.tangent`. -/
theorem tangentLtCount_eq [DecidableEq S] (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) :
    tc.tangentLtCount Δ = pathLtCount Δ tc.tangent :=
  rfl

/-- Number of `<`-edges on branch `i` (`tc.branchPath i`). -/
@[expose]
def branchLtCount [DecidableEq S] (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) : ℕ :=
  pathLtCount Δ (tc.branchPath i)

/-- `branchLtCount` equals `pathLtCount Δ (tc.branchPath i)`. -/
theorem branchLtCount_eq [DecidableEq S] (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) :
    tc.branchLtCount Δ i = pathLtCount Δ (tc.branchPath i) :=
  rfl

/-- Total number of `<`-edges on cycle `i` (tangent plus branch `i`). -/
@[expose]
def cycleLtCount [DecidableEq S] (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) : ℕ :=
  tc.tangentLtCount Δ + tc.branchLtCount Δ i

/-- `cycleLtCount` is the sum of `tangentLtCount` and `branchLtCount`. -/
theorem cycleLtCount_eq [DecidableEq S] (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) :
    tc.cycleLtCount Δ i = tc.tangentLtCount Δ + tc.branchLtCount Δ i :=
  rfl

/-- Every cycle has strictly fewer `<`-edges than its length
(so `cycleLength i - cycleLtCount Δ i ≥ 1`). -/
theorem cycleLtCount_lt_cycleLength [DecidableEq S] (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) :
    tc.cycleLtCount Δ i < tc.cycleLength i := by
  have htle : tc.tangentLtCount Δ ≤ tc.tangent.length - 1 := pathLtCount_le Δ tc.tangent
  have hble : tc.branchLtCount Δ i ≤ (tc.branches i).length + 1 := by
    unfold branchLtCount
    have h := pathLtCount_le Δ (tc.branchPath i)
    rw [tc.length_branchPath] at h
    omega
  have hpos : 0 < tc.tangent.length := List.length_pos_of_ne_nil tc.tangent_nonempty
  by_contra hge
  have heq_t : tc.tangentLtCount Δ = tc.tangent.length - 1 := by
    unfold cycleLtCount cycleLength at hge; omega
  have heq_b : tc.branchLtCount Δ i = (tc.branches i).length + 1 := by
    unfold cycleLtCount cycleLength at hge; omega
  have hle_t : Δ.blockIdx tc.central ≤ Δ.blockIdx tc.tangentEnd := by
    by_cases h1 : tc.tangent.length = 1
    · have hce : tc.central = tc.tangentEnd := by
        unfold central tangentEnd
        rw [List.head_eq_getElem, List.getLast_eq_getElem]
        congr 1; omega
      rw [hce]
    · have hlt := blockIdx_strictMono_of_pathLtCount_eq Δ (by omega) heq_t
        0 (tc.tangent.length - 1) (by omega) (by omega) (by omega)
      have hc : tc.tangent[0]'(by omega) = tc.central :=
        (List.head_eq_getElem tc.tangent_nonempty).symm
      have he : tc.tangent[tc.tangent.length - 1]'(by omega) = tc.tangentEnd :=
        (List.getLast_eq_getElem tc.tangent_nonempty).symm
      rw [hc, he] at hlt
      exact le_of_lt hlt
  have hlt_b : Δ.blockIdx tc.tangentEnd < Δ.blockIdx tc.central := by
    have hlen : (tc.branchPath i).length = (tc.branches i).length + 2 := tc.length_branchPath i
    have heq_b' : pathLtCount Δ (tc.branchPath i) = (tc.branchPath i).length - 1 := by
      rw [hlen]; exact heq_b
    have hlt := blockIdx_strictMono_of_pathLtCount_eq Δ (by omega) heq_b'
      0 ((tc.branches i).length + 1) (by omega) (by omega) (by omega)
    rw [tc.branchPath_getElem_zero i, tc.branchPath_getElem_last i] at hlt
    exact hlt
  omega

/-- No edge of `tc.tangent` coincides with any edge of `tc.branchPath i`. -/
theorem not_pathEdge_tangent_and_branch (tc : TangentialCycle F) (i : Fin tc.numCycles)
    {u v : S} (ht : PathEdge tc.tangent u v) (hb : PathEdge (tc.branchPath i) u v) : False := by
  rcases hb with ⟨k, hk, rfl, rfl⟩
  have hlen : (tc.branchPath i).length = (tc.branches i).length + 2 := tc.length_branchPath i
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hnil : tc.branches i = []
    · -- Edge is `(tangentEnd, central)`.
      have hu : (tc.branchPath i)[0]'(by omega) = tc.tangentEnd := rfl
      have hv : (tc.branchPath i)[1]'hk = tc.central := by simp [branchPath, hnil]
      rw [hu, hv] at ht
      rcases ht with ⟨m, hm, _, hcm⟩
      have h0 : tc.tangent[0]'(List.length_pos_of_ne_nil tc.tangent_nonempty) = tc.central :=
        (List.head_eq_getElem tc.tangent_nonempty).symm
      have heq : m + 1 = 0 := (List.Nodup.getElem_inj_iff tc.tangent_nodup).mp (hcm.trans h0.symm)
      omega
    · have hpos : 0 < (tc.branches i).length := List.length_pos_of_ne_nil hnil
      have hv_mem : (tc.branchPath i)[1]'hk ∈ tc.branches i := by
        rw [tc.branchPath_getElem_succ i hpos]
        exact List.getElem_mem hpos
      exact tc.tangent_disjoint_branch i _ (pathEdge_mem_right ht) hv_mem
  · have hu_mem : (tc.branchPath i)[k]'(by omega) ∈ tc.branches i := by
      have hk1 : k - 1 < (tc.branches i).length := by omega
      have hsub : k - 1 + 1 = k := by omega
      have h2 := tc.branchPath_getElem_succ i hk1
      simp only [hsub] at h2
      rw [h2]
      exact List.getElem_mem hk1
    exact tc.tangent_disjoint_branch i _ (pathEdge_mem_left ht) hu_mem

/-- Distinct branches `i ≠ j` share no directed edges. -/
theorem not_pathEdge_two_branches (tc : TangentialCycle F) {i j : Fin tc.numCycles} (hij : i ≠ j)
    {u v : S} (hi : PathEdge (tc.branchPath i) u v) (hj : PathEdge (tc.branchPath j) u v) :
    False := by
  rcases hi with ⟨k₁, hk₁, rfl, rfl⟩
  rcases hj with ⟨k₂, hk₂, hu, hv⟩
  have hlen₁ := tc.length_branchPath i
  have hlen₂ := tc.length_branchPath j
  by_cases h1 : k₁ = 0
  · subst h1
    by_cases hnil₁ : tc.branches i = []
    · -- Edge is `(tangentEnd, central)`.
      have hve : (tc.branchPath i)[1]'hk₁ = tc.central := by simp [branchPath, hnil₁]
      have hne₂ : tc.branches j ≠ [] := fun h ↦ hij (tc.at_most_one_empty_branch i j hnil₁ h)
      have hpos₂ : 0 < (tc.branches j).length := List.length_pos_of_ne_nil hne₂
      by_cases h2 : k₂ = 0
      · subst h2
        have hmem : (tc.branchPath j)[1]'hk₂ ∈ tc.branches j := by
          rw [tc.branchPath_getElem_succ j hpos₂]
          exact List.getElem_mem hpos₂
        rw [hv, hve] at hmem
        exact tc.central_notMem_branch j hmem
      · have hmem : (tc.branchPath j)[k₂]'(by omega) ∈ tc.branches j := by
          have hk2' : k₂ - 1 < (tc.branches j).length := by omega
          have hsub : k₂ - 1 + 1 = k₂ := by omega
          have hget := tc.branchPath_getElem_succ j hk2'
          simp only [hsub] at hget
          rw [hget]
          exact List.getElem_mem hk2'
        rw [hu, tc.branchPath_getElem_zero i] at hmem
        exact tc.tangentEnd_notMem_branch j hmem
    · have hpos₁ : 0 < (tc.branches i).length := List.length_pos_of_ne_nil hnil₁
      have hmem₁ : (tc.branchPath i)[1]'hk₁ ∈ tc.branches i := by
        rw [tc.branchPath_getElem_succ i hpos₁]
        exact List.getElem_mem hpos₁
      by_cases h2last : k₂ = (tc.branches j).length
      · subst h2last
        have hvc : (tc.branchPath j)[(tc.branches j).length + 1]'hk₂ = tc.central :=
          tc.branchPath_getElem_last j
        have hv' : (tc.branchPath i)[1]'hk₁ = tc.central := hv.symm.trans hvc
        rw [hv'] at hmem₁
        exact tc.central_notMem_branch i hmem₁
      · have hmem₂ : (tc.branchPath j)[k₂ + 1]'hk₂ ∈ tc.branches j := by
          rw [tc.branchPath_getElem_succ j (by omega)]
          exact List.getElem_mem (by omega)
        rw [hv] at hmem₂
        exact tc.branches_pairwise_disjoint i j hij _ hmem₁ hmem₂
  · have hmem₁ : (tc.branchPath i)[k₁]'(by omega) ∈ tc.branches i := by
      have hk1' : k₁ - 1 < (tc.branches i).length := by omega
      have hsub : k₁ - 1 + 1 = k₁ := by omega
      have hget := tc.branchPath_getElem_succ i hk1'
      simp only [hsub] at hget
      rw [hget]
      exact List.getElem_mem hk1'
    by_cases h2 : k₂ = 0
    · subst h2
      rw [tc.branchPath_getElem_zero j] at hu
      rw [← hu] at hmem₁
      exact tc.tangentEnd_notMem_branch i hmem₁
    · have hmem₂ : (tc.branchPath j)[k₂]'(by omega) ∈ tc.branches j := by
        have hk2' : k₂ - 1 < (tc.branches j).length := by omega
        have hsub : k₂ - 1 + 1 = k₂ := by omega
        have hget := tc.branchPath_getElem_succ j hk2'
        simp only [hsub] at hget
        rw [hget]
        exact List.getElem_mem hk2'
      rw [hu] at hmem₂
      exact tc.branches_pairwise_disjoint i j hij _ hmem₁ hmem₂

/-- Edges along a `Nodup` list (or along `branchPath i`, whose only possible repeated endpoints
are `tangentEnd = central` at indices `0` and `last`) have distinct index-to-pair maps. -/
private theorem edgeMap_branchPath_inj (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    Function.Injective (fun k : Fin ((tc.branches i).length + 1) ↦
      ((tc.branchPath i)[k.val]'(by rw [tc.length_branchPath]; omega),
       (tc.branchPath i)[k.val + 1]'(by rw [tc.length_branchPath]; omega))) := by
  intro k₁ k₂ heq
  have h1 : (tc.branchPath i)[k₁.val]'(by rw [tc.length_branchPath]; omega) =
      (tc.branchPath i)[k₂.val]'(by rw [tc.length_branchPath]; omega) := congrArg Prod.fst heq
  have h2 : (tc.branchPath i)[k₁.val + 1]'(by rw [tc.length_branchPath]; omega) =
      (tc.branchPath i)[k₂.val + 1]'(by rw [tc.length_branchPath]; omega) := congrArg Prod.snd heq
  ext
  by_cases hk₁ : k₁.val = 0
  · by_cases hk₂ : k₂.val = 0
    · omega
    · exfalso
      have hmem :
          (tc.branchPath i)[k₂.val]'(by rw [tc.length_branchPath]; omega) ∈ tc.branches i := by
        have hsub : k₂.val - 1 + 1 = k₂.val := by omega
        have hg := tc.branchPath_getElem_succ i (j := k₂.val - 1) (by omega)
        simp only [hsub] at hg
        rw [hg]
        exact List.getElem_mem (by omega)
      rw [← h1] at hmem
      have h0 :
          (tc.branchPath i)[k₁.val]'(by rw [tc.length_branchPath]; omega) = tc.tangentEnd := by
        simp [hk₁, tc.branchPath_getElem_zero]
      rw [h0] at hmem
      exact tc.tangentEnd_notMem_branch i hmem
  · by_cases hk₂ : k₂.val = 0
    · exfalso
      have hmem :
          (tc.branchPath i)[k₁.val]'(by rw [tc.length_branchPath]; omega) ∈ tc.branches i := by
        have hsub : k₁.val - 1 + 1 = k₁.val := by omega
        have hg := tc.branchPath_getElem_succ i (j := k₁.val - 1) (by omega)
        simp only [hsub] at hg
        rw [hg]
        exact List.getElem_mem (by omega)
      rw [h1] at hmem
      have h0 :
          (tc.branchPath i)[k₂.val]'(by rw [tc.length_branchPath]; omega) = tc.tangentEnd := by
        simp [hk₂, tc.branchPath_getElem_zero]
      rw [h0] at hmem
      exact tc.tangentEnd_notMem_branch i hmem
    · have hsub₁ : k₁.val - 1 + 1 = k₁.val := by omega
      have hsub₂ : k₂.val - 1 + 1 = k₂.val := by omega
      have hg₁ := tc.branchPath_getElem_succ i (j := k₁.val - 1) (by omega)
      have hg₂ := tc.branchPath_getElem_succ i (j := k₂.val - 1) (by omega)
      simp only [hsub₁] at hg₁
      simp only [hsub₂] at hg₂
      rw [hg₁, hg₂] at h1
      have hinj := (List.Nodup.getElem_inj_iff (tc.branches_nodup i)).mp h1
      omega

/-- Exact decomposition of the total `<`-edge count `ltEdgeCount F Δ` in a tangential cycle:
it equals the tangent `<`-edge count plus the sum of branch `<`-edge counts. -/
theorem ltEdgeCount_eq [Fintype S] [DecidableEq S] (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) :
    ltEdgeCount F Δ = tc.tangentLtCount Δ + ∑ i : Fin tc.numCycles, tc.branchLtCount Δ i := by
  classical
  let E_all : Finset (S × S) := Finset.univ.filter fun p : S × S ↦ (ltDigraph F Δ).Adj p.1 p.2
  let E_t : Finset (S × S) :=
    (Finset.univ.filter fun k : Fin (tc.tangent.length - 1) ↦
      Δ.blockIdx (tc.tangent[k.val]'(by omega)) <
        Δ.blockIdx (tc.tangent[k.val + 1]'(by omega))).image
      fun k ↦ (tc.tangent[k.val]'(by omega), tc.tangent[k.val + 1]'(by omega))
  let E_b : Fin tc.numCycles → Finset (S × S) := fun i ↦
    (Finset.univ.filter fun k : Fin ((tc.branches i).length + 1) ↦
      Δ.blockIdx ((tc.branchPath i)[k.val]'(by rw [tc.length_branchPath]; omega)) <
        Δ.blockIdx ((tc.branchPath i)[k.val + 1]'(by rw [tc.length_branchPath]; omega))).image
      fun k ↦ ((tc.branchPath i)[k.val]'(by rw [tc.length_branchPath]; omega),
        (tc.branchPath i)[k.val + 1]'(by rw [tc.length_branchPath]; omega))
  have hE_all : E_all = E_t ∪ Finset.univ.biUnion E_b := by
    ext ⟨u, v⟩
    simp only [E_all, E_t, E_b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_biUnion, ltDigraph_adj, ← interactionDigraph_adj,
      tc.adj_iff_branchPath, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨k, hk, rfl, rfl⟩ | ⟨i, k, hk, rfl, rfl⟩, hlt⟩
      · left
        exact ⟨⟨k, by omega⟩, hlt, rfl, rfl⟩
      · right
        have hlen := tc.length_branchPath i
        exact ⟨i, ⟨k, by omega⟩, hlt, rfl, rfl⟩
    · rintro (⟨k, hlt, rfl, rfl⟩ | ⟨i, k, hlt, rfl, rfl⟩)
      · exact ⟨Or.inl ⟨k.val, by omega, rfl, rfl⟩, hlt⟩
      · exact ⟨Or.inr ⟨i, k.val, by rw [tc.length_branchPath]; omega, rfl, rfl⟩, hlt⟩
  have hdisj_tb : Disjoint E_t (Finset.univ.biUnion E_b) := by
    rw [Finset.disjoint_left]
    intro p hpt hpb
    simp only [E_t, E_b, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hpt hpb
    rcases hpt with ⟨k₁, _, rfl⟩
    rcases hpb with ⟨i, k₂, _, heq⟩
    have ht : PathEdge tc.tangent (tc.tangent[k₁.val]'(by omega))
        (tc.tangent[k₁.val + 1]'(by omega)) := ⟨k₁.val, by omega, rfl, rfl⟩
    have hb : PathEdge (tc.branchPath i) (tc.tangent[k₁.val]'(by omega))
        (tc.tangent[k₁.val + 1]'(by omega)) := by
      refine ⟨k₂.val, by rw [tc.length_branchPath]; omega, congrArg Prod.fst heq,
        congrArg Prod.snd heq⟩
    exact tc.not_pathEdge_tangent_and_branch i ht hb
  have hdisj_b : Set.PairwiseDisjoint (Finset.univ : Finset (Fin tc.numCycles)) E_b := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    simp only [E_b, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hpi hpj
    rcases hpi with ⟨k₁, _, rfl⟩
    rcases hpj with ⟨k₂, _, heq⟩
    have h1 : PathEdge (tc.branchPath i) _ _ :=
      ⟨k₁.val, by rw [tc.length_branchPath]; omega, rfl, rfl⟩
    have h2 : PathEdge (tc.branchPath j) _ _ :=
      ⟨k₂.val, by rw [tc.length_branchPath]; omega, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    exact tc.not_pathEdge_two_branches hij h1 h2
  have hcard_t : E_t.card = tc.tangentLtCount Δ := by
    have hinj : Function.Injective (fun k : Fin (tc.tangent.length - 1) ↦
        (tc.tangent[k.val]'(by omega), tc.tangent[k.val + 1]'(by omega))) := by
      intro k₁ k₂ h
      ext
      exact (List.Nodup.getElem_inj_iff tc.tangent_nodup).mp (congrArg Prod.fst h)
    rw [Finset.card_image_of_injective _ hinj]
    unfold tangentLtCount pathLtCount
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext k
    simp
  have hcard_b : ∀ i, (E_b i).card = tc.branchLtCount Δ i := by
    intro i
    rw [Finset.card_image_of_injective _ (tc.edgeMap_branchPath_inj i)]
    unfold branchLtCount pathLtCount
    have hlen : (tc.branchPath i).length - 1 = (tc.branches i).length + 1 := by
      rw [tc.length_branchPath]; omega
    let e : Fin ((tc.branches i).length + 1) ≃ Fin ((tc.branchPath i).length - 1) :=
      finCongr hlen.symm
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    refine Finset.card_bij (fun k _ ↦ e k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      simpa [e] using hk
    · intro k₁ _ k₂ _ h; exact e.injective h
    · intro k hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hk
      refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [e] using hk
  rw [ltEdgeCount_eq_card_filter F Δ (fun p : S × S ↦ (ltDigraph F Δ).Adj p.1 p.2)
    (fun _ ↦ Iff.rfl)]
  change E_all.card = tc.tangentLtCount Δ + ∑ i : Fin tc.numCycles, tc.branchLtCount Δ i
  rw [hE_all, Finset.card_union_of_disjoint hdisj_tb, Finset.card_biUnion hdisj_b, hcard_t]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hcard_b i

end TangentialCycle

/-! ### Algorithm 3 (, `main.tex:752-782`) -/

/-- Automaton `u` has more than one in-neighbor in `G_I(F)` (`main.tex:767`). -/
@[expose]
def HasMultipleInNeighbors {S : Type u} {A : Type v} (F : AutomataNetwork S A) (u : S) : Prop :=
  ∃ w₁ w₂ : S, w₁ ≠ w₂ ∧ Influences F w₁ u ∧ Influences F w₂ u

/-- In a tangential cycle with `numCycles ≥ 2`, `central` is the unique automaton with more than
one in-neighbor (`main.tex:714-715`). -/
theorem TangentialCycle.hasMultipleInNeighbors_iff {S : Type u} {A : Type v}
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (u : S) :
    HasMultipleInNeighbors F u ↔ u = tc.central ∧ 2 ≤ tc.numCycles := by
  constructor
  · rintro ⟨w₁, w₂, hne, h₁, h₂⟩
    by_cases huc : u = tc.central
    · subst huc
      obtain ⟨i₁, rfl⟩ := (tc.influences_central_iff w₁).mp h₁
      obtain ⟨i₂, rfl⟩ := (tc.influences_central_iff w₂).mp h₂
      have hij : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
      refine ⟨rfl, ?_⟩
      by_contra hlt
      have h1 : tc.numCycles = 1 := by have := tc.numCycles_pos; omega
      have : i₁ = i₂ := by ext; omega
      exact hij this
    · exfalso
      have hw₁ := (tc.influences_noncentral_iff huc).mp h₁
      have hw₂ := (tc.influences_noncentral_iff huc).mp h₂
      exact hne (hw₁.trans hw₂.symm)
  · rintro ⟨rfl, hge⟩
    refine ⟨tc.branchLast ⟨0, by omega⟩, tc.branchLast ⟨1, by omega⟩, ?_,
      tc.branchLast_influences_central _, tc.branchLast_influences_central _⟩
    intro heq
    have h01 := tc.branchLast_injective heq
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega

/-- Single strictly size-decreasing reduction step of Algorithm 3 (,
`main.tex:752-782`): restricts Algorithm 2's merge-and-delete step to pairs `(u, v)` where at
least one of `u, v` has more than one in-neighbor in `G_I(N)`. -/
inductive AlgoTCRedStep {S : Type u} {A : Type v} [DecidableEq S] :
    SubNetwork S A → SubNetwork S A → Prop
  /-- Merge `u` into `v` (`u ≠ v`, `f_u = g ∘ f_v`) when `u` or `v` has `> 1` in-neighbor, and
  immediately remove `u`. -/
  | mergeDelete {N : SubNetwork S A} (u v : N.carrier) (g : A → A) (huv : u ≠ v)
      (heq : ∀ x, N.net x u = g (N.net x v))
      (hmult : HasMultipleInNeighbors N.net u ∨ HasMultipleInNeighbors N.net v) :
      AlgoTCRedStep N (N.mergeDeleteStep u v g huv)
  /-- Remove an automaton `u` with no accessible neighbor in `G_I(N)`. -/
  | delete {N : SubNetwork S A} (u : N.carrier) (a₀ : A)
      (hno : ∀ w, ¬ Influences N.net u w) :
      AlgoTCRedStep N (N.deleteStep u a₀)

/-- Multi-step execution of Algorithm 3 after Algorithm 1. -/
def AlgoTCRedReach {S : Type u} {A : Type v} [DecidableEq S] :
    SubNetwork S A → SubNetwork S A → Prop :=
  Relation.ReflTransGen AlgoTCRedStep

/-- Reflexivity of `AlgoTCRedReach`. -/
theorem algoTCRedReach_refl {S : Type u} {A : Type v} [DecidableEq S] (N : SubNetwork S A) :
    AlgoTCRedReach N N :=
  Relation.ReflTransGen.refl

/-- Appending one `AlgoTCRedStep` to an `AlgoTCRedReach` trace. -/
theorem algoTCRedReach_tail {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ N₂ N₃ : SubNetwork S A} (h : AlgoTCRedReach N₁ N₂) (hs : AlgoTCRedStep N₂ N₃) :
    AlgoTCRedReach N₁ N₃ :=
  Relation.ReflTransGen.tail h hs

/-- Induction principle along an `AlgoTCRedReach` trace. -/
theorem algoTCRedReach_induction {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ : SubNetwork S A} {P : SubNetwork S A → Prop}
    (hrefl : P N₁)
    (hstep : ∀ {M₁ M₂ : SubNetwork S A}, AlgoTCRedReach N₁ M₁ → AlgoTCRedStep M₁ M₂ →
      P M₁ → P M₂)
    {N₂ : SubNetwork S A} (hreach : AlgoTCRedReach N₁ N₂) : P N₂ := by
  induction hreach with
  | refl => exact hrefl
  | tail h s ih => exact hstep h s ih

/-- A sub-network is in Algorithm 3 normal form if no further Algorithm 3 reduction step applies. -/
def IsAlgoTCNormalForm {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) : Prop :=
  ¬ ∃ N' : SubNetwork S A, AlgoTCRedStep N N'

/-- Characterization of Algorithm 3 normal form as absence of outgoing Algorithm 3 steps. -/
theorem isAlgoTCNormalForm_iff {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) :
    IsAlgoTCNormalForm N ↔ ∀ N' : SubNetwork S A, ¬ AlgoTCRedStep N N' := by
  unfold IsAlgoTCNormalForm
  push Not
  rfl

/-- Every Algorithm 3 step is a valid Algorithm 2 reduction step (`main.tex:1005-1007`). -/
theorem algoTCRedStep_to_algoParaRedStep {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ N₂ : SubNetwork S A} (hstep : AlgoTCRedStep N₁ N₂) :
    AlgoParaRedStep N₁ N₂ := by
  cases hstep with
  | mergeDelete u v g huv heq _ => exact AlgoParaRedStep.mergeDelete u v g huv heq
  | delete u a₀ hno => exact AlgoParaRedStep.delete u a₀ hno

/-- Every multi-step Algorithm 3 trace is a valid Algorithm 2 reduction trace. -/
theorem algoTCRedReach_to_algoParaRedReach {S : Type u} {A : Type v} [DecidableEq S]
    {N₁ N₂ : SubNetwork S A} (hreach : AlgoTCRedReach N₁ N₂) :
    AlgoParaRedReach N₁ N₂ := by
  induction hreach with
  | refl => exact algoParaRedReach_refl N₁
  | tail _ hstep ih =>
    exact algoParaRedReach_tail ih (algoTCRedStep_to_algoParaRedStep hstep)

/-- Algorithm 3 does not increase network size and preserves limit dynamics (Theorem 2 applied to
Algorithm 3, `main.tex:1005-1007`). -/
theorem algoTCRedReach_sound {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    (F : AutomataNetwork S A) (Δ : BlockSequentialSchedule S)
    {N' : SubNetwork S A}
    (hreach : AlgoTCRedReach (SubNetwork.ofFull (parallelize F Δ)) N') :
    N'.carrier.card ≤ Fintype.card S ∧
      LimitDynamicsIso (scheduleUpdate F Δ.blocks) N'.net := by
  have ⟨hcard, hiso⟩ := algoParaRedReach_sound (algoTCRedReach_to_algoParaRedReach hreach)
  have hfull : (SubNetwork.ofFull (parallelize F Δ)).carrier.card = Fintype.card S := by
    simp [SubNetwork.ofFull_carrier]
  refine ⟨by omega, ?_⟩
  rw [← parallelize_eq_scheduleUpdate F Δ]
  exact limitDynamicsIso_trans (limitDynamicsIso_ofFull (parallelize F Δ)) hiso

/-- Algorithm 3 terminates at an Algorithm 3 normal form from any starting `SubNetwork`. -/
theorem algoTCRed_terminates {S : Type u} {A : Type v} [DecidableEq S]
    (N : SubNetwork S A) :
    ∃ N' : SubNetwork S A, AlgoTCRedReach N N' ∧ IsAlgoTCNormalForm N' := by
  have haux : ∀ k (M : SubNetwork S A), M.carrier.card ≤ k →
      ∃ M', AlgoTCRedReach M M' ∧ IsAlgoTCNormalForm M' := by
    intro k
    induction k with
    | zero =>
      intro M hle
      refine ⟨M, Relation.ReflTransGen.refl, ?_⟩
      rintro ⟨M', hstep⟩
      have hcard := (algoParaRedStep_sound (algoTCRedStep_to_algoParaRedStep hstep)).1
      omega
    | succ k ih =>
      intro M hle
      by_cases hnf : IsAlgoTCNormalForm M
      · exact ⟨M, Relation.ReflTransGen.refl, hnf⟩
      · unfold IsAlgoTCNormalForm at hnf
        push Not at hnf
        obtain ⟨M₁, hstep⟩ := hnf
        have hcard := (algoParaRedStep_sound (algoTCRedStep_to_algoParaRedStep hstep)).1
        obtain ⟨M', hreach, hnf'⟩ := ih M₁ (by omega)
        exact ⟨M', Relation.ReflTransGen.head hstep hreach, hnf'⟩
  exact haux N.carrier.card N le_rfl

end Papers.arxiv_2304_13550

end
