module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannick Borowitz, Ernestine Großmann,
   Christian Schulz, "Engineering Fully Dynamic $\Delta$-Orientation Algorithms",
   arXiv:2301.06968, https://arxiv.org/abs/2301.06968. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06968.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Improving $u$-$y$-Path Search (BFS), Random Paths, and Naive Algorithms

This module formalizes Algorithms 1 and 2 and the Naive algorithm from Section 3.2 of
Borowitz, Großmann, and Schulz, *Engineering Fully Dynamic $\Delta$-Orientation Algorithms*
(`arXiv:2301.06968`):

1. **Algorithm 1 (`algo:imprpathsearch`, Section 3.2.1): Improving $u$-$y$-Path Search (BFS)**:
   - `BfsState`, `bfsInit`, `bfsStep`, `bfsRun`, `bfsSearch`: depth-$d$-bounded breadth-first
     search from `u` finding a simple directed path `P` of length `≤ d` to a vertex `y` with
     `outDegree D y + 1 < outDegree D u`.
   - `bfsRun_invariant`: every path reconstructed by `bfsRun` is a simple directed path of length
     `≤ k` edges.
   - `bfsRun_complete`, `bfsSearch_complete`: every vertex reachable from `u` by a directed walk
     of at most `k` edges lies in the visited set after `k` BFS steps, so `bfsSearch` finds an
     improving path whenever one of length `≤ d` exists.
   - `bfsRun_frontier_card_le`, `bfsRun_edgesInspected_le`, `bfsRun_edgesInspected_le_two_mul_pow`:
     frontier size at depth `k` is at most $\Delta^k$ and total edges inspected across depth-$d$
     BFS is at most $\sum_{k=0}^{d-1} \Delta^{k+1}$ (at most $2 \Delta^d$ for $\Delta \ge 2$,
     proving the paper's $O(\Delta^d)$ worst-case insertion bound).
   - `bfsInsert`, `bfsInsert_isOrientationOf`, `bfsInsert_maxOutDegree_le`,
     `bfsInsert_preserves_maxOutDegree_of_reachable`, `bfsDelete_isOrientationOf`.
2. **Algorithm 2 (`algo:randomwalk`, Section 3.2.2): Random Paths**:
   - `IsValidChoiceOracle`, `randomPathWalk`, `randomPathRepeat`, `randomPathInsert`: marked
     random walk of depth at most `d` repeated up to `r` times for any unmarked-neighbor
     selection oracle.
   - `randomPathWalk_sound`, `randomPathWalk_steps_le`, `randomPathRepeat_sound`,
     `randomPathRepeat_steps_le`, `randomPathInsert_correct`: simplicity via vertex marking,
     orientation preservation, non-increasing $\Delta$ upon path flip, and worst-case $O(d)$ /
     $O(r d)$ step bounds.
3. **Naive Algorithm (Section 3.2.4)**:
   - `naiveInsert`, `naiveInsert_isOrientationOf`, `naiveInsert_optimal_local`,
     `naiveInsert_maxOutDegree_le`: orients `{u, v}` from the smaller-out-degree endpoint,
     achieving the locally optimal endpoint out-degree maximum in $O(1)$ comparisons.
-/

public section

namespace Papers.arxiv_2301_06968

open Finset

/-! ### 1. Algorithm 1: Improving $u$-$y$-Path Search (Depth-Bounded BFS) -/

section BFSAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- State of layer-by-layer breadth-first search from a source vertex `u`: tracks the visited
vertex set, the current frontier layer, a reconstructed simple directed path from `u` to each
visited vertex, and the cumulative count of directed arcs inspected. -/
structure BfsState (V : Type*) where
  /-- All vertices discovered up to the current BFS depth. -/
  visited : Finset V
  /-- Vertices at the current BFS frontier layer. -/
  frontier : Finset V
  /-- Reconstructed simple directed path from the source `u` to each visited vertex. -/
  pathTo : V → List V
  /-- Cumulative number of directed arcs inspected during BFS expansion. -/
  edgesInspected : ℕ

/-- Initial BFS state at depth `0` starting from `u`. -/
def bfsInit (u : V) : BfsState V where
  visited := {u}
  frontier := {u}
  pathTo := fun _ ↦ [u]
  edgesInspected := 0

/-- One BFS layer expansion step from the current frontier in `D`. -/
noncomputable def bfsStep (D : Digraph V) [DecidableRel D.Adj] (st : BfsState V) : BfsState V :=
  let newFrontier := (st.frontier.biUnion (outNeighbors D)) \ st.visited
  let stepEdges := ∑ v ∈ st.frontier, (outNeighbors D v).card
  { visited := st.visited ∪ newFrontier
    frontier := newFrontier
    pathTo := fun w ↦
      if hw : w ∈ newFrontier then
        have hex : ∃ p ∈ st.frontier, D.Adj p w := by
          have hmem : w ∈ st.frontier.biUnion (outNeighbors D) := (Finset.mem_sdiff.1 hw).1
          rcases Finset.mem_biUnion.1 hmem with ⟨p, hp, hpw⟩
          exact ⟨p, hp, mem_outNeighbors.1 hpw⟩
        st.pathTo hex.choose ++ [w]
      else
        st.pathTo w
    edgesInspected := st.edgesInspected + stepEdges }

/-- Execute `k` breadth-first search expansion steps starting from `u`. -/
noncomputable def bfsRun (D : Digraph V) [DecidableRel D.Adj] (u : V) : ℕ → BfsState V
  | 0 => bfsInit u
  | k + 1 => bfsStep D (bfsRun D u k)

/-- Invariant satisfied by `bfsRun D u k`: frontier lies in visited, every visited vertex has a
simple directed path from `u` of at most `k` edges lying inside `visited`. -/
def BfsInvariant (D : Digraph V) (u : V) (k : ℕ) (st : BfsState V) : Prop :=
  u ∈ st.visited ∧
  st.frontier ⊆ st.visited ∧
  ∀ w ∈ st.visited,
    IsSimpleDirectedPath D u w (st.pathTo w) ∧
    (∀ x ∈ st.pathTo w, x ∈ st.visited) ∧
    (st.pathTo w).length ≤ k + 1

omit [Fintype V] [DecidableEq V] in
private theorem isChain_append_singleton {D : Digraph V} {L : List V} {p w : V}
    (hlast : L.getLast? = some p) (hchain : L.IsChain D.Adj) (hpw : D.Adj p w) :
    (L ++ [w]).IsChain D.Adj := by
  induction L with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [hpw]
    | cons b tail =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      rw [List.isChain_cons_cons] at hchain
      have hlast' : (b :: tail).getLast? = some p := by simpa using hlast
      exact ⟨hchain.1, ih hlast' hchain.2⟩

omit [Fintype V] [DecidableEq V] in
private theorem isChain_and_adj_of_append_singleton {D : Digraph V} {L : List V} {y : V}
    (hne : L ≠ []) (hc : (L ++ [y]).IsChain D.Adj) :
    L.IsChain D.Adj ∧ D.Adj (L.getLast hne) y := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hc
      exact ⟨List.IsChain.singleton a, hc.1⟩
    | cons b tail =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      have ⟨h1, h2⟩ := ih hne' hc.2
      exact ⟨List.isChain_cons_cons.2 ⟨hc.1, h1⟩, by simpa using h2⟩

private theorem exists_frontier_of_mem_visited (D : Digraph V) [DecidableRel D.Adj] (u : V) :
    ∀ {k : ℕ} {p : V}, p ∈ (bfsRun D u k).visited → ∃ j ≤ k, p ∈ (bfsRun D u j).frontier
  | 0, p, hp => ⟨0, le_rfl, by simpa [bfsRun, bfsInit] using hp⟩
  | m + 1, p, hp => by
    by_cases hm : p ∈ (bfsRun D u m).visited
    · obtain ⟨j, hj, hpf⟩ := exists_frontier_of_mem_visited D u hm
      exact ⟨j, by omega, hpf⟩
    · refine ⟨m + 1, le_rfl, ?_⟩
      have hunion : p ∈ (bfsRun D u m).visited ∪ (bfsRun D u (m + 1)).frontier := hp
      exact (Finset.mem_union.1 hunion).resolve_left hm

/-- `bfsRun D u k` maintains `BfsInvariant D u k` for every depth `k`. -/
theorem bfsRun_invariant (D : Digraph V) [DecidableRel D.Adj] (u : V) (k : ℕ) :
    BfsInvariant D u k (bfsRun D u k) := by
  induction k with
  | zero =>
    refine ⟨by simp [bfsRun, bfsInit], by simp [bfsRun, bfsInit], ?_⟩
    intro w hw
    simp only [bfsRun, bfsInit, Finset.mem_singleton] at hw
    subst hw
    refine ⟨?_, ?_, by simp [bfsRun, bfsInit]⟩
    · rw [isSimpleDirectedPath_iff]
      exact ⟨List.nodup_singleton w, rfl, rfl, List.IsChain.singleton w⟩
    · intro x hx
      simp only [bfsRun, bfsInit, List.mem_singleton] at hx
      simp [bfsRun, bfsInit, hx]
  | succ k ih =>
    rcases ih with ⟨hu, hfront, hpath⟩
    let st := bfsRun D u k
    let nf := (st.frontier.biUnion (outNeighbors D)) \ st.visited
    refine ⟨Finset.mem_union_left _ hu, Finset.subset_union_right, ?_⟩
    intro w hw
    change w ∈ st.visited ∪ nf at hw
    by_cases hwnf : w ∈ nf
    · have hex : ∃ p ∈ st.frontier, D.Adj p w := by
        have hmem := (Finset.mem_sdiff.1 hwnf).1
        rcases Finset.mem_biUnion.1 hmem with ⟨p, hp, hpw⟩
        exact ⟨p, hp, mem_outNeighbors.1 hpw⟩
      let p := hex.choose
      have hp_front : p ∈ st.frontier := hex.choose_spec.1
      have hpw : D.Adj p w := hex.choose_spec.2
      have hp_vis : p ∈ st.visited := hfront hp_front
      obtain ⟨hPp, hsubp, hlenp⟩ := hpath p hp_vis
      have hPp' := isSimpleDirectedPath_iff.1 hPp
      have hwnot : w ∉ st.visited := (Finset.mem_sdiff.1 hwnf).2
      have hwnot_p : w ∉ st.pathTo p := fun h ↦ hwnot (hsubp w h)
      have hpath_eq : (bfsRun D u (k + 1)).pathTo w = st.pathTo p ++ [w] := by
        change (if hw : w ∈ nf then _ else _) = _
        simp only [dite_eq_left, hwnf]
        rfl
      rw [hpath_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [isSimpleDirectedPath_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hPp'.1, List.nodup_singleton w, fun a ha b hb hab ↦ by
            rw [List.mem_singleton.1 hb] at hab
            exact hwnot_p (hab ▸ ha)⟩
        · cases hLp : st.pathTo p with
          | nil =>
            have := hPp'.2.1
            rw [hLp] at this
            simp at this
          | cons a rest =>
            have := hPp'.2.1
            rw [hLp] at this
            simpa using this
        · simp
        · exact isChain_append_singleton hPp'.2.2.1 hPp'.2.2.2 hpw
      · intro x hx
        rcases List.mem_append.1 hx with hxp | hxw
        · exact Finset.mem_union_left _ (hsubp x hxp)
        · rw [List.mem_singleton.1 hxw]
          exact Finset.mem_union_right _ hwnf
      · rw [List.length_append, List.length_singleton]
        change ((bfsRun D u k).pathTo p).length + 1 ≤ k + 1 + 1
        omega
    · have hwvis : w ∈ st.visited := (Finset.mem_union.1 hw).resolve_right hwnf
      obtain ⟨hPw, hsubw, hlenw⟩ := hpath w hwvis
      have hpath_eq : (bfsRun D u (k + 1)).pathTo w = st.pathTo w := by
        change (if hw : w ∈ nf then _ else _) = _
        simp only [hwnf, ↓reduceDIte]
        rfl
      rw [hpath_eq]
      exact ⟨hPw, fun x hx ↦ Finset.mem_union_left _ (hsubw x hx), by
        change ((bfsRun D u k).pathTo w).length ≤ k + 1 + 1
        omega⟩

/-- **BFS Completeness**: if there exists a directed walk (not necessarily simple) from `u` to
`y` of at most `k` edges (`L.length ≤ k + 1`), then `y ∈ (bfsRun D u k).visited`. -/
theorem bfsRun_complete (D : Digraph V) [DecidableRel D.Adj] {u : V} :
    ∀ {k : ℕ} {L : List V} {y : V},
      L.head? = some u → L.getLast? = some y → L.IsChain D.Adj → L.length ≤ k + 1 →
      y ∈ (bfsRun D u k).visited := by
  intro k
  induction k with
  | zero =>
    intro L y hhead hlast _ hlen
    cases L with
    | nil => simp at hhead
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hhead hlast
        simp [bfsRun, bfsInit]
      | cons b tail =>
        simp at hlen
  | succ k ih =>
    intro L y hhead hlast hchain hlen
    have hprev_sub : ∀ m, (bfsRun D u m).visited ⊆ (bfsRun D u (m + 1)).visited :=
      fun m ↦ Finset.subset_union_left
    by_cases hshort : L.length ≤ k + 1
    · exact hprev_sub k (ih hhead hlast hchain hshort)
    · have hlen_eq : L.length = k + 2 := by omega
      have hne : L ≠ [] := by intro h; rw [h] at hlen_eq; simp at hlen_eq
      let init := L.dropLast
      have hL_eq : init ++ [y] = L := by
        have hlast_eq : L.getLast hne = y := by
          rw [List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        simpa [init, hlast_eq] using List.dropLast_append_getLast hne
      have hinit_len : init.length = k + 1 := by
        have := congrArg List.length hL_eq
        rw [List.length_append, List.length_singleton] at this
        omega
      have hinit_ne : init ≠ [] := by
        intro h; rw [h] at hinit_len; simp at hinit_len
      let p := init.getLast hinit_ne
      have hp_last : init.getLast? = some p := List.getLast?_eq_some_getLast hinit_ne
      have hinit_head : init.head? = some u := by
        cases hinit : init with
        | nil => exact (hinit_ne hinit).elim
        | cons a rest =>
          have h1 : (a :: rest ++ [y]).head? = some u := by
            rw [← hinit, hL_eq]
            exact hhead
          simpa using h1
      have hinit_chain_and_adj : init.IsChain D.Adj ∧ D.Adj p y :=
        isChain_and_adj_of_append_singleton hinit_ne (hL_eq.symm ▸ hchain)
      have hp_vis_k : p ∈ (bfsRun D u k).visited :=
        ih hinit_head hp_last hinit_chain_and_adj.1 (by omega)
      have hmono : ∀ a b, a ≤ b → (bfsRun D u a).visited ⊆ (bfsRun D u b).visited := by
        intro a b hab
        induction hab with
        | refl => exact Subset.rfl
        | step _ ihsub => exact ihsub.trans (hprev_sub _)
      obtain ⟨j, hj, hp_front⟩ := exists_frontier_of_mem_visited D u hp_vis_k
      have hy_vis_j1 : y ∈ (bfsRun D u (j + 1)).visited := by
        by_cases hyj : y ∈ (bfsRun D u j).visited
        · exact Finset.mem_union_left _ hyj
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, hyj⟩)
          exact Finset.mem_biUnion.2 ⟨p, hp_front, mem_outNeighbors.2 hinit_chain_and_adj.2⟩
      exact hmono (j + 1) (k + 1) (by omega) hy_vis_j1

/-- **Frontier size bound (Section 3.2.1)**: at BFS depth `k`, the frontier has cardinality at
most `(maxOutDegree D) ^ k`. -/
theorem bfsRun_frontier_card_le (D : Digraph V) [DecidableRel D.Adj] (u : V) (k : ℕ) :
    (bfsRun D u k).frontier.card ≤ (maxOutDegree D) ^ k := by
  induction k with
  | zero => simp [bfsRun, bfsInit]
  | succ k ih =>
    have hsub : (bfsRun D u (k + 1)).frontier ⊆ (bfsRun D u k).frontier.biUnion (outNeighbors D) :=
      Finset.sdiff_subset
    calc (bfsRun D u (k + 1)).frontier.card
        ≤ ((bfsRun D u k).frontier.biUnion (outNeighbors D)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ (bfsRun D u k).frontier, (outNeighbors D v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ (bfsRun D u k).frontier, maxOutDegree D := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [← outDegree_eq_card_outNeighbors]
          exact outDegree_le_maxOutDegree D v
      _ = (bfsRun D u k).frontier.card * maxOutDegree D := by simp
      _ ≤ (maxOutDegree D) ^ k * maxOutDegree D := Nat.mul_le_mul_right _ ih
      _ = (maxOutDegree D) ^ (k + 1) := by rw [pow_succ]

/-- **BFS edge-inspection complexity bound (Section 3.2.1, line 463)**: depth-`d` BFS inspects
at most `∑ k ∈ Finset.range d, (maxOutDegree D) ^ (k + 1)` directed edges. -/
theorem bfsRun_edgesInspected_le (D : Digraph V) [DecidableRel D.Adj] (u : V) (d : ℕ) :
    (bfsRun D u d).edgesInspected ≤ ∑ k ∈ Finset.range d, (maxOutDegree D) ^ (k + 1) := by
  induction d with
  | zero => simp [bfsRun, bfsInit]
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hstep : ∑ v ∈ (bfsRun D u d).frontier, (outNeighbors D v).card ≤
        (maxOutDegree D) ^ (d + 1) := by
      calc ∑ v ∈ (bfsRun D u d).frontier, (outNeighbors D v).card
          ≤ ∑ _v ∈ (bfsRun D u d).frontier, maxOutDegree D := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [← outDegree_eq_card_outNeighbors]
            exact outDegree_le_maxOutDegree D v
        _ = (bfsRun D u d).frontier.card * maxOutDegree D := by simp
        _ ≤ (maxOutDegree D) ^ d * maxOutDegree D :=
            Nat.mul_le_mul_right _ (bfsRun_frontier_card_le D u d)
        _ = (maxOutDegree D) ^ (d + 1) := by rw [pow_succ]
    change (bfsRun D u d).edgesInspected +
        ∑ v ∈ (bfsRun D u d).frontier, (outNeighbors D v).card ≤ _
    omega

/-- Geometric-series bound: for `Δ ≥ 2`, `∑ k ∈ range d, Δ^(k+1) ≤ 2 * Δ^d`. -/
private theorem sum_pow_succ_le_two_mul_pow {Δ : ℕ} (hΔ : 2 ≤ Δ) (d : ℕ) :
    ∑ k ∈ Finset.range d, Δ ^ (k + 1) ≤ 2 * Δ ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hpos : 0 < Δ ^ d := Nat.pow_pos (by omega)
    have h1 : 2 * Δ ^ d + Δ ^ (d + 1) ≤ 2 * Δ ^ (d + 1) := by
      rw [pow_succ]
      nlinarith
    omega

/-- **Worst-case $O(\Delta^d)$ BFS insertion complexity (Section 3.2.1, line 463)**: for
`maxOutDegree D ≥ 2`, depth-`d` BFS inspects at most `2 * (maxOutDegree D) ^ d` directed edges. -/
theorem bfsRun_edgesInspected_le_two_mul_pow (D : Digraph V) [DecidableRel D.Adj] (u : V) (d : ℕ)
    (hΔ : 2 ≤ maxOutDegree D) :
    (bfsRun D u d).edgesInspected ≤ 2 * (maxOutDegree D) ^ d :=
  (bfsRun_edgesInspected_le D u d).trans (sum_pow_succ_le_two_mul_pow hΔ d)

/-- Depth-`d` BFS improving-path search (`BFS-SEARCH(u)` in Algorithm 1): returns a simple
directed path from `u` of length `≤ d` to a vertex `y` with `outDegree D y + 1 < outDegree D u`,
if any such vertex is reachable within depth `d`. -/
noncomputable def bfsSearch (D : Digraph V) [DecidableRel D.Adj] (u : V) (d : ℕ) :
    Option (List V) :=
  let st := bfsRun D u d
  if h : ∃ y ∈ st.visited, outDegree D y + 1 < outDegree D u then
    some (st.pathTo h.choose)
  else
    none

/-- Soundness of `bfsSearch`: if it returns `some P`, then `P` is a simple directed path from
`u` to some `y` of at most `d` edges with `outDegree D y + 1 < outDegree D u`. -/
theorem bfsSearch_sound {D : Digraph V} [DecidableRel D.Adj] {u : V} {d : ℕ} {P : List V}
    (hP : bfsSearch D u d = some P) :
    ∃ y : V, IsSimpleDirectedPath D u y P ∧ P.length ≤ d + 1 ∧
      outDegree D y + 1 < outDegree D u := by
  unfold bfsSearch at hP
  dsimp only at hP
  split_ifs at hP with hex
  · simp only [Option.some.injEq] at hP
    subst hP
    obtain ⟨hy_vis, hy_deg⟩ := hex.choose_spec
    obtain ⟨hpath, _, hlen⟩ := (bfsRun_invariant D u d).2.2 hex.choose hy_vis
    exact ⟨hex.choose, hpath, hlen, hy_deg⟩

/-- Completeness of `bfsSearch`: if there exists a directed walk from `u` to some `y` of at most
`d` edges with `outDegree D y + 1 < outDegree D u`, then `bfsSearch D u d` returns `some P`. -/
theorem bfsSearch_complete {D : Digraph V} [DecidableRel D.Adj] {u y : V} {d : ℕ} {L : List V}
    (hhead : L.head? = some u) (hlast : L.getLast? = some y) (hchain : L.IsChain D.Adj)
    (hlen : L.length ≤ d + 1) (himpr : outDegree D y + 1 < outDegree D u) :
    (bfsSearch D u d).isSome := by
  have hy_vis : y ∈ (bfsRun D u d).visited := bfsRun_complete D hhead hlast hchain hlen
  have hex : ∃ z ∈ (bfsRun D u d).visited, outDegree D z + 1 < outDegree D u :=
    ⟨y, hy_vis, himpr⟩
  unfold bfsSearch
  simp [hex]

/-- **Algorithm 1 (`insertion`)**: insert `(u, v)` into `D`; if `outDegree D₁ u < Δ` or `Δ = 1`
(pruning rules, line 431), return `D₁`; otherwise run depth-`d` BFS from `u` and flip the
discovered improving path if any. -/
noncomputable def bfsInsert (D : Digraph V) (u v : V) (d : ℕ) : Digraph V := by
  classical
  let D₁ := insertArc D u v
  let Δ := maxOutDegree D₁
  exact
    if outDegree D₁ u < Δ ∨ Δ = 1 then
      D₁
    else
      match bfsSearch D₁ u d with
      | some P => flipPath D₁ P
      | none => D₁

/-- **Algorithm 1 (`deletion`)**: remove `{u, v}` from both adjacency lists. -/
def bfsDelete (D : Digraph V) (u v : V) : Digraph V :=
  deleteUndirectedArc D u v

/-- Algorithm 1 `insertion` maintains a valid orientation of `addEdge G u v`. -/
theorem bfsInsert_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (d : ℕ) :
    IsOrientationOf (bfsInsert D u v d) (addEdge G u v) := by
  classical
  have hD₁ : IsOrientationOf (insertArc D u v) (addEdge G u v) := hD.insertArc hne hnadj
  unfold bfsInsert
  dsimp only
  split_ifs
  · exact hD₁
  · cases hres : bfsSearch (insertArc D u v) u d with
    | none => exact hD₁
    | some P =>
      obtain ⟨y, hP, _, _⟩ := bfsSearch_sound hres
      exact hD₁.flipPath hP

/-- Algorithm 1 `insertion` never produces a larger maximum out-degree than the raw insertion
`insertArc D u v`. -/
theorem bfsInsert_maxOutDegree_le {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (d : ℕ) :
    maxOutDegree (bfsInsert D u v d) ≤ maxOutDegree (insertArc D u v) := by
  classical
  have hD₁ : IsOrientationOf (insertArc D u v) (addEdge G u v) := hD.insertArc hne hnadj
  unfold bfsInsert
  dsimp only
  split_ifs
  · exact le_rfl
  · cases hres : bfsSearch (insertArc D u v) u d with
    | none => exact le_rfl
    | some P =>
      obtain ⟨y, hP, _, himpr⟩ := bfsSearch_sound hres
      exact improvingPath_maxOutDegree_le hD₁ hP himpr

/-- **Algorithm 1 improvement guarantee**: if `insertArc D u v` increases `u`'s out-degree to
the new maximum `Δ ≠ 1` and a vertex `y` with `outDegree y < outDegree u - 1` is reachable
within depth `d`, then `bfsInsert` restores `outDegree u` to `outDegree D u` and preserves
`maxOutDegree ≤ maxOutDegree D`. -/
theorem bfsInsert_preserves_maxOutDegree_of_reachable {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v y : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) {d : ℕ}
    (hmax : maxOutDegree D < outDegree (insertArc D u v) u)
    {L : List V} (hhead : L.head? = some u) (hlast : L.getLast? = some y)
    (hchain : L.IsChain (insertArc D u v).Adj) (hlen : L.length ≤ d + 1)
    (himpr : outDegree (insertArc D u v) y + 1 < outDegree (insertArc D u v) u) :
    maxOutDegree (bfsInsert D u v d) ≤ maxOutDegree D := by
  classical
  have hD₁ : IsOrientationOf (insertArc D u v) (addEdge G u v) := hD.insertArc hne hnadj
  have hnuv : ¬ D.Adj u v := fun h ↦ hnadj (hD.adj_of_dir h)
  have hdu₁ : outDegree (insertArc D u v) u = outDegree D u + 1 := outDegree_insertArc_self hnuv
  have hΔ_eq : maxOutDegree (insertArc D u v) = outDegree (insertArc D u v) u := by
    apply le_antisymm
    · rw [maxOutDegree_le_iff]
      intro w
      by_cases hwu : w = u
      · subst hwu; exact le_rfl
      · rw [outDegree_insertArc_of_ne hwu]
        exact (outDegree_le_maxOutDegree D w).trans hmax.le
    · exact outDegree_le_maxOutDegree _ u
  have hnot_prune : ¬ (outDegree (insertArc D u v) u < maxOutDegree (insertArc D u v) ∨
      maxOutDegree (insertArc D u v) = 1) := by
    rw [hΔ_eq]
    omega
  have hsome := bfsSearch_complete hhead hlast hchain hlen himpr
  cases hres : bfsSearch (insertArc D u v) u d with
  | none => simp [hres] at hsome
  | some P =>
    obtain ⟨y', hP', _, himpr'⟩ := bfsSearch_sound hres
    have hne_uy' : u ≠ y' := fun h ↦ by subst h; omega
    have hbfs_eq : bfsInsert D u v d = flipPath (insertArc D u v) P := by
      unfold bfsInsert
      simp [hnot_prune, hres]
    rw [hbfs_eq, maxOutDegree_le_iff]
    intro w
    by_cases hwu : w = u
    · subst w
      rw [outDegree_flipPath_start hD₁ hP' hne_uy', hdu₁]
      simpa using outDegree_le_maxOutDegree D u
    · by_cases hwy : w = y'
      · subst w
        rw [outDegree_flipPath_end hD₁ hP' hne_uy']
        have : outDegree (insertArc D u v) y' + 1 ≤ outDegree D u := by omega
        exact this.trans (outDegree_le_maxOutDegree D u)
      · rw [outDegree_flipPath_of_ne hD₁ hP' hne_uy' hwu hwy, outDegree_insertArc_of_ne hwu]
        exact outDegree_le_maxOutDegree D w

omit [DecidableEq V] in
/-- Algorithm 1 `deletion` preserves orientations and never increases `maxOutDegree`. -/
theorem bfsDelete_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (u v : V) :
    IsOrientationOf (bfsDelete D u v) (deleteEdge G u v) ∧
      maxOutDegree (bfsDelete D u v) ≤ maxOutDegree D :=
  ⟨hD.deleteUndirectedArc u v, maxOutDegree_deleteUndirectedArc_le D u v⟩

end BFSAlgorithm

/-! ### 2. Algorithm 2: Random Paths -/

section RandomPathAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A neighbor-selection oracle for Algorithm 2 is valid if whenever it selects a next vertex
from `avail` (the unmarked out-neighbors of `y`), that vertex belongs to `avail`. -/
def IsValidChoiceOracle (pick : V → Finset V → Option V) : Prop :=
  ∀ (y : V) (avail : Finset V) (nxt : V), pick y avail = some nxt → nxt ∈ avail

omit [Fintype V] [DecidableEq V] in
/-- Characterization of `IsValidChoiceOracle`. -/
theorem isValidChoiceOracle_iff {pick : V → Finset V → Option V} :
    IsValidChoiceOracle pick ↔
      ∀ (y : V) (avail : Finset V) (nxt : V), pick y avail = some nxt → nxt ∈ avail :=
  Iff.rfl

/-- Internal marked random-walk loop of Algorithm 2 (Section 3.2.2, line 492): walks up to
`fuel` steps along unmarked out-neighbors, stopping as soon as a vertex with out-degree
strictly less than `targetDeg - 1` is reached. Returns `(foundPath, stepsTaken)`. -/
noncomputable def randomPathWalkAux (D : Digraph V) [DecidableRel D.Adj]
    (pick : V → Finset V → Option V) (targetDeg : ℕ) :
    ℕ → V → Finset V → List V → Option (List V) × ℕ
  | 0, _, _, _ => (none, 0)
  | fuel + 1, cur, marked, revPath =>
    let avail := (outNeighbors D cur) \ marked
    match pick cur avail with
    | none => (none, 0)
    | some nxt =>
      if outDegree D nxt + 1 < targetDeg then
        (some ((nxt :: revPath).reverse), 1)
      else
        let res := randomPathWalkAux D pick targetDeg fuel nxt (insert nxt marked) (nxt :: revPath)
        (res.1, res.2 + 1)

/-- Single marked random path search of maximum depth `d` starting from `u` (Algorithm 2). -/
noncomputable def randomPathWalk (D : Digraph V) [DecidableRel D.Adj]
    (pick : V → Finset V → Option V) (u : V) (d : ℕ) : Option (List V) × ℕ :=
  randomPathWalkAux D pick (outDegree D u) d u {u} [u]

/-- Step count of a single random path walk is bounded by `d` ($O(d)$, line 492). -/
theorem randomPathWalkAux_steps_le (D : Digraph V) [DecidableRel D.Adj]
    (pick : V → Finset V → Option V) (targetDeg : ℕ) :
    ∀ (fuel : ℕ) (cur : V) (marked : Finset V) (revPath : List V),
      (randomPathWalkAux D pick targetDeg fuel cur marked revPath).2 ≤ fuel
  | 0, _, _, _ => le_rfl
  | fuel + 1, cur, marked, revPath => by
    unfold randomPathWalkAux
    dsimp only
    cases pick cur (outNeighbors D cur \ marked) with
    | none => simp
    | some nxt =>
      dsimp only
      split_ifs
      · omega
      · have ih := randomPathWalkAux_steps_le D pick targetDeg fuel nxt
          (insert nxt marked) (nxt :: revPath)
        omega

/-- A single call to `randomPathWalk` takes at most `d` steps ($O(d)$ worst-case, line 492). -/
theorem randomPathWalk_steps_le (D : Digraph V) [DecidableRel D.Adj]
    (pick : V → Finset V → Option V) (u : V) (d : ℕ) :
    (randomPathWalk D pick u d).2 ≤ d :=
  randomPathWalkAux_steps_le D pick (outDegree D u) d u {u} [u]

private theorem randomPathWalkAux_sound {D : Digraph V} [DecidableRel D.Adj]
    {pick : V → Finset V → Option V} (hpick : IsValidChoiceOracle pick)
    {u : V} {targetDeg : ℕ} :
    ∀ (fuel : ℕ) (cur : V) (marked : Finset V) (revPath : List V) (P : List V),
      IsSimpleDirectedPath D u cur revPath.reverse →
      (∀ x ∈ revPath.reverse, x ∈ marked) →
      (randomPathWalkAux D pick targetDeg fuel cur marked revPath).1 = some P →
      ∃ y : V, IsSimpleDirectedPath D u y P ∧
        P.length ≤ revPath.length + fuel ∧
        outDegree D y + 1 < targetDeg
  | 0, _, _, _, _, _, _, hres => by simp [randomPathWalkAux] at hres
  | fuel + 1, cur, marked, revPath, P, hPcur, hsub, hres => by
    unfold randomPathWalkAux at hres
    dsimp only at hres
    cases hopt : pick cur (outNeighbors D cur \ marked) with
    | none => simp [hopt] at hres
    | some nxt =>
      rw [hopt] at hres
      dsimp only at hres
      have hPcur' := isSimpleDirectedPath_iff.1 hPcur
      have hmem : nxt ∈ outNeighbors D cur \ marked := hpick cur _ nxt hopt
      have hadj : D.Adj cur nxt := mem_outNeighbors.1 (Finset.mem_sdiff.1 hmem).1
      have hnotmarked : nxt ∉ marked := (Finset.mem_sdiff.1 hmem).2
      have hnotpath : nxt ∉ revPath.reverse := fun h ↦ hnotmarked (hsub nxt h)
      have hPnxt : IsSimpleDirectedPath D u nxt (nxt :: revPath).reverse := by
        rw [List.reverse_cons, isSimpleDirectedPath_iff]
        refine ⟨?_, ?_, by simp, isChain_append_singleton hPcur'.2.2.1 hPcur'.2.2.2 hadj⟩
        · rw [List.nodup_append]
          exact ⟨hPcur'.1, List.nodup_singleton nxt, fun a ha b hb hab ↦ by
            rw [List.mem_singleton.1 hb] at hab
            exact hnotpath (hab ▸ ha)⟩
        · cases hrev : revPath.reverse with
          | nil =>
            have := hPcur'.2.1
            rw [hrev] at this
            simp at this
          | cons a rest =>
            have := hPcur'.2.1
            rw [hrev] at this
            simpa using this
      split_ifs at hres with himpr
      · simp only [Option.some.injEq] at hres
        subst hres
        refine ⟨nxt, hPnxt, ?_, himpr⟩
        simp only [List.length_reverse, List.length_cons]
        omega
      · have hsub' : ∀ x ∈ (nxt :: revPath).reverse, x ∈ insert nxt marked := by
          intro x hx
          rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hx
          rcases hx with h | rfl
          · exact Finset.mem_insert_of_mem (hsub x h)
          · exact Finset.mem_insert_self x marked
        obtain ⟨y, hPy, hleny, hdegy⟩ :=
          randomPathWalkAux_sound hpick fuel nxt (insert nxt marked) (nxt :: revPath) P
            hPnxt hsub' hres
        refine ⟨y, hPy, ?_, hdegy⟩
        simp only [List.length_cons] at hleny
        omega

/-- **Soundness of `randomPathWalk` (Section 3.2.2)**: for every valid neighbor-selection oracle,
any path returned by `randomPathWalk` is a simple directed path from `u` to some `y` of at most
`d` edges with `outDegree D y + 1 < outDegree D u`. -/
theorem randomPathWalk_sound {D : Digraph V} [DecidableRel D.Adj]
    {pick : V → Finset V → Option V} (hpick : IsValidChoiceOracle pick)
    {u : V} {d : ℕ} {P : List V} (hres : (randomPathWalk D pick u d).1 = some P) :
    ∃ y : V, IsSimpleDirectedPath D u y P ∧ P.length ≤ d + 1 ∧
      outDegree D y + 1 < outDegree D u := by
  have hinit : IsSimpleDirectedPath D u u ([u] : List V).reverse := by
    rw [isSimpleDirectedPath_iff]
    exact ⟨List.nodup_singleton u, rfl, rfl, List.IsChain.singleton u⟩
  have hsub : ∀ x ∈ ([u] : List V).reverse, x ∈ ({u} : Finset V) := by
    intro x hx
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.mem_singleton,
      Finset.mem_singleton] at hx ⊢
    exact hx
  obtain ⟨y, hPy, hlen, hdeg⟩ :=
    randomPathWalkAux_sound hpick d u {u} [u] P hinit hsub hres
  exact ⟨y, hPy, by simpa [Nat.add_comm] using hlen, hdeg⟩

/-- Repeat `randomPathWalk` up to `r` times using a sequence of selection oracles, stopping as
soon as an improving path is found (Section 3.2.2, line 493). Returns `(foundPath, totalSteps)`. -/
noncomputable def randomPathRepeat (D : Digraph V) [DecidableRel D.Adj]
    (picks : ℕ → V → Finset V → Option V) (u : V) (d : ℕ) : ℕ → Option (List V) × ℕ
  | 0 => (none, 0)
  | r + 1 =>
    let res := randomPathWalk D (picks r) u d
    match res.1 with
    | some P => (some P, res.2)
    | none =>
      let rest := randomPathRepeat D picks u d r
      (rest.1, res.2 + rest.2)

/-- **Worst-case $O(r d)$ bound for repeated Random Path search (Section 3.2.2, line 493)**:
repeating depth-`d` random walks at most `r` times takes at most `r * d` total steps. -/
theorem randomPathRepeat_steps_le (D : Digraph V) [DecidableRel D.Adj]
    (picks : ℕ → V → Finset V → Option V) (u : V) (d r : ℕ) :
    (randomPathRepeat D picks u d r).2 ≤ r * d := by
  induction r with
  | zero => simp [randomPathRepeat]
  | succ r ih =>
    unfold randomPathRepeat
    dsimp only
    have h1 := randomPathWalk_steps_le D (picks r) u d
    cases (randomPathWalk D (picks r) u d).1 with
    | some P =>
      dsimp only
      have : d ≤ (r + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos r)
      omega
    | none =>
      dsimp only
      have hmul : (r + 1) * d = d + r * d := by ring
      omega

/-- Soundness of `randomPathRepeat`. -/
theorem randomPathRepeat_sound {D : Digraph V} [DecidableRel D.Adj]
    {picks : ℕ → V → Finset V → Option V} (hpicks : ∀ i, IsValidChoiceOracle (picks i))
    {u : V} {d r : ℕ} {P : List V} (hres : (randomPathRepeat D picks u d r).1 = some P) :
    ∃ y : V, IsSimpleDirectedPath D u y P ∧ P.length ≤ d + 1 ∧
      outDegree D y + 1 < outDegree D u := by
  induction r with
  | zero => simp [randomPathRepeat] at hres
  | succ r ih =>
    unfold randomPathRepeat at hres
    dsimp only at hres
    cases h1 : (randomPathWalk D (picks r) u d).1 with
    | some Q =>
      rw [h1] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      exact randomPathWalk_sound (hpicks r) h1
    | none =>
      rw [h1] at hres
      exact ih hres

/-- **Algorithm 2 (`insertion`)**: insert `(u, v)`, apply the Section 3.3 pruning check, and
otherwise run up to `r` depth-`d` marked random walks and flip the discovered path if any. -/
noncomputable def randomPathInsert (D : Digraph V) (picks : ℕ → V → Finset V → Option V)
    (u v : V) (d r : ℕ) : Digraph V := by
  classical
  let D₁ := insertArc D u v
  let Δ := maxOutDegree D₁
  exact
    if outDegree D₁ u < Δ ∨ Δ = 1 then
      D₁
    else
      match (randomPathRepeat D₁ picks u d r).1 with
      | some P => flipPath D₁ P
      | none => D₁

/-- Algorithm 2 `insertion` maintains a valid orientation of `addEdge G u v` and never increases
`maxOutDegree` beyond `insertArc D u v`. -/
theorem randomPathInsert_correct {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {picks : ℕ → V → Finset V → Option V}
    (hpicks : ∀ i, IsValidChoiceOracle (picks i)) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (d r : ℕ) :
    IsOrientationOf (randomPathInsert D picks u v d r) (addEdge G u v) ∧
      maxOutDegree (randomPathInsert D picks u v d r) ≤ maxOutDegree (insertArc D u v) := by
  classical
  have hD₁ : IsOrientationOf (insertArc D u v) (addEdge G u v) := hD.insertArc hne hnadj
  unfold randomPathInsert
  dsimp only
  split_ifs
  · exact ⟨hD₁, le_rfl⟩
  · cases hres : (randomPathRepeat (insertArc D u v) picks u d r).1 with
    | none => exact ⟨hD₁, le_rfl⟩
    | some P =>
      obtain ⟨y, hP, _, himpr⟩ := randomPathRepeat_sound hpicks hres
      exact ⟨hD₁.flipPath hP, improvingPath_maxOutDegree_le hD₁ hP himpr⟩

end RandomPathAlgorithm

/-! ### 3. Naive Algorithm (Section 3.2.4) -/

section NaiveAlgorithm

variable {V : Type*}

/-- **Naive insertion (Section 3.2.4, line 506)**: orient the inserted edge `{u, v}` starting
from the endpoint with smaller out-degree and ending in the endpoint with larger out-degree. -/
noncomputable def naiveInsert (D : Digraph V) (u v : V) : Digraph V := by
  classical
  exact if outDegree D u ≤ outDegree D v then insertArc D u v else insertArc D v u

/-- Naive insertion preserves the orientation invariant on `addEdge G u v`. -/
theorem naiveInsert_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    IsOrientationOf (naiveInsert D u v) (addEdge G u v) := by
  classical
  unfold naiveInsert
  split_ifs
  · exact hD.insertArc hne hnadj
  · have hsym : addEdge G v u = addEdge G u v := by
      ext x y
      simp only [addEdge_adj]
      tauto
    rw [← hsym]
    exact hD.insertArc hne.symm (fun h ↦ hnadj h.symm)

/-- **Local optimality of Naive insertion**: choosing the smaller-degree endpoint minimizes
`max (outDegree' u) (outDegree' v)` over both single-edge orientations of `{u, v}` without
flipping existing edges. -/
theorem naiveInsert_optimal_local [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    max (outDegree (naiveInsert D u v) u) (outDegree (naiveInsert D u v) v) ≤
      max (outDegree (insertArc D u v) u) (outDegree (insertArc D u v) v) ∧
    max (outDegree (naiveInsert D u v) u) (outDegree (naiveInsert D u v) v) ≤
      max (outDegree (insertArc D v u) u) (outDegree (insertArc D v u) v) := by
  classical
  have hnuv : ¬ D.Adj u v := fun h ↦ hnadj (hD.adj_of_dir h)
  have hnvu : ¬ D.Adj v u := fun h ↦ hnadj (hD.adj_of_dir h).symm
  unfold naiveInsert
  split_ifs with hle
  · refine ⟨le_rfl, ?_⟩
    rw [outDegree_insertArc_self hnuv, outDegree_insertArc_of_ne hne.symm,
      outDegree_insertArc_of_ne hne, outDegree_insertArc_self hnvu]
    omega
  · refine ⟨?_, le_rfl⟩
    rw [outDegree_insertArc_self hnuv, outDegree_insertArc_of_ne hne.symm,
      outDegree_insertArc_of_ne hne, outDegree_insertArc_self hnvu]
    omega

/-- Upper bound on the maximum out-degree after a Naive insertion. -/
theorem naiveInsert_maxOutDegree_le [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (hnadj : ¬ G.Adj u v) :
    maxOutDegree (naiveInsert D u v) ≤
      max (maxOutDegree D) (min (outDegree D u) (outDegree D v) + 1) := by
  classical
  have hnuv : ¬ D.Adj u v := fun h ↦ hnadj (hD.adj_of_dir h)
  have hnvu : ¬ D.Adj v u := fun h ↦ hnadj (hD.adj_of_dir h).symm
  unfold naiveInsert
  split_ifs with hle
  · rw [maxOutDegree_le_iff]
    intro w
    by_cases hwu : w = u
    · subst w
      rw [outDegree_insertArc_self hnuv, min_eq_left hle]
      exact le_max_right _ _
    · rw [outDegree_insertArc_of_ne hwu]
      exact (outDegree_le_maxOutDegree D w).trans (le_max_left _ _)
  · rw [maxOutDegree_le_iff]
    intro w
    by_cases hwv : w = v
    · subst w
      rw [outDegree_insertArc_self hnvu, min_eq_right (le_of_not_ge hle)]
      exact le_max_right _ _
    · rw [outDegree_insertArc_of_ne hwv]
      exact (outDegree_le_maxOutDegree D w).trans (le_max_left _ _)

end NaiveAlgorithm

end Papers.arxiv_2301_06968
