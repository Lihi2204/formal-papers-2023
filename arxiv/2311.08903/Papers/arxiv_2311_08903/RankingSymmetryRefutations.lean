module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Zhang, Dengji Zhao, Junyu Zhang,
   Sizhe Gu, "Cost Sharing under Private Costs and Connection Control on Directed Acyclic
   Graphs", arXiv:2311.08903, https://arxiv.org/abs/2311.08903. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08903.ShortestPathMechanism

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refutations of Ranking and Symmetry for Algorithm 3

This module provides unconditional disproofs under standard Lean axioms for the ranking and
symmetry theorems claimed in Subsection 5.1 of Tianyi Zhang, Dengji Zhao, Junyu Zhang, and
Sizhe Gu, *Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs*
(`arXiv:2311.08903`):

1. **Ranking** (, `main.tex:566-569`): refuted by
   `shortestPathMechanismWith_not_ranking` and `shortestPathMechanism_not_ranking`. Even when
   nodes `0` and `1` have identical nonempty parent sets `{s}` and `c^m(s, 0) < c^m(s, 1)` for
   every contractor `m`, a deeper node `2` reachable via `1` puts `1` into `S_1`, yielding
   `x_1 = 0 < 10 = x_0`.
2. **Symmetry** (`main.tex:577-579`): refuted by `shortestPathMechanismWith_not_symmetry` and
   `shortestPathMechanism_not_symmetry` on the same 3-node DAG with `c^m(s, 0) = c^m(s, 1)`,
   yielding `x_1 = 0 ≠ 20 = x_0`.

Both refutations hold under all standing model hypotheses (`ConnectedReportProfile`, strictly
positive integer weights, `2` contractors, unique MSTs, unique shortest paths) and universally
over **all** valid descending-depth tie-breaking orders and **all** valid shortest-path selectors.

## Main results

- `shortestPathMechanismWith_not_ranking`, `shortestPathMechanism_not_ranking`
- `shortestPathMechanismWith_not_symmetry`, `shortestPathMechanism_not_symmetry`
-/

public section

namespace Papers.arxiv_2311_08903

section RankingAndSymmetryCounterexamples

private def rsGraph : Digraph (Option (Fin 3)) where
  Adj u w :=
    (u = none ∧ w = some 0) ∨
    (u = none ∧ w = some 1) ∨
    (u = some 1 ∧ w = some 2)

private def rsCost (c0 : ℝ) (k : Fin 2) (e : Option (Fin 3) × Option (Fin 3)) : ℝ :=
  (if k = 0 then 1 else 10) *
    (if e = (none, some 0) then c0
     else if e = (none, some 1) then 2
     else 1)

private def rsProfile (c0 : ℝ) : ReportProfile (Fin 3) (Fin 2) where
  graph := rsGraph
  cost := rsCost c0

private theorem rsGraph_isDAG : IsDAG rsGraph :=
  IsDAG.of_rank (fun x => match x with | none => 0 | some y => if y.1 = 2 then 2 else 1)
    (fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private theorem rsCost_pos {c0 : ℝ} (hc0 : 0 < c0) (k : Fin 2) (u w : Option (Fin 3))
    (h : rsGraph.Adj u w) : 0 < rsCost c0 k (u, w) := by
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [rsCost, Fin.reduceEq, ↓reduceIte, Prod.mk.injEq, reduceCtorEq,
      Option.some.injEq, and_false, and_self, one_mul] <;> linarith

private theorem rsProfile_connected {c0 : ℝ} (hc0 : 0 < c0) :
    ConnectedReportProfile (rsProfile c0) := by
  refine ⟨⟨rsGraph_isDAG, rsCost_pos hc0⟩, fun v => ?_⟩
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · exact Reachable.single (Or.inl ⟨rfl, rfl⟩)
  · exact Reachable.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Reachable.tail (v := some 1) (Reachable.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem rsGraph_reachableNodes : reachableNodes rsGraph = Finset.univ :=
  (rsProfile_connected (c0 := 1) zero_lt_one).reachableNodes_eq_univ

private theorem rsGraph_depths :
    nodeDepth rsGraph 0 = 1 ∧ nodeDepth rsGraph 1 = 1 ∧ nodeDepth rsGraph 2 = 2 := by
  refine ⟨nodeDepth_eq_one_of_adj (Or.inl ⟨rfl, rfl⟩),
    nodeDepth_eq_one_of_adj (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
  have hle : nodeDepth rsGraph 2 ≤ 2 := by
    have h1 : rsGraph.Adj none (some 1) := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have h2 : rsGraph.Adj (some 1) (some 2) := Or.inr (Or.inr ⟨rfl, rfl⟩)
    have h := nodeDepth_le_length (DirWalk.cons h1 (DirWalk.cons h2 DirWalk.nil))
    rw [DirWalk.length_cons, DirWalk.length_cons, DirWalk.length_nil] at h
    exact h
  have hpos : 0 < nodeDepth rsGraph 2 :=
    nodeDepth_pos_of_reachable ((rsProfile_connected (c0 := 1) zero_lt_one).connected 2)
  have hne1 : nodeDepth rsGraph 2 ≠ 1 := by
    intro h1
    have hadj := adj_source_of_nodeDepth_eq_one
      ((rsProfile_connected (c0 := 1) zero_lt_one).connected 2) h1
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  omega

private theorem rsGraph_parents01 :
    parents rsGraph 0 \ {some 1} = {none} ∧ parents rsGraph 1 \ {some 0} = {none} := by
  constructor
  · ext u
    simp only [Set.mem_sdiff, mem_parents, Set.mem_singleton_iff, rsGraph]
    constructor
    · rintro ⟨⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩, _⟩
      · rfl
      · cases h
      · cases h
    · rintro rfl
      exact ⟨Or.inl ⟨rfl, trivial⟩, by decide⟩
  · ext u
    simp only [Set.mem_sdiff, mem_parents, Set.mem_singleton_iff, rsGraph]
    constructor
    · rintro ⟨⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩, _⟩
      · cases h
      · rfl
      · cases h
    · rintro rfl
      exact ⟨Or.inr (Or.inl ⟨rfl, trivial⟩), by decide⟩

private theorem rsProfile_mstCosts {c0 : ℝ} :
    contractorMstCost (rsProfile c0) 0 = c0 + 3 ∧
      contractorMstCost (rsProfile c0) 1 = 10 * (c0 + 3) := by
  have hreach1 : Reachable rsGraph none (some 1) :=
    Reachable.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hmin : ∀ k : Fin 2,
      minInCost rsGraph (rsCost c0 k) 0 = (if k = 0 then 1 else 10) * c0 ∧
      minInCost rsGraph (rsCost c0 k) 1 = (if k = 0 then 1 else 10) * 2 ∧
      minInCost rsGraph (rsCost c0 k) 2 = (if k = 0 then 1 else 10) * 1 := fun k => by
    refine ⟨?_, ?_, ?_⟩
    · rw [minInCost_eq_of_unique_parent (rsCost c0 k) Reachable.refl (Or.inl ⟨rfl, rfl⟩)
        (fun u h => by
          rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · rfl
          · cases h
          · cases h)]
      simp [rsCost]
    · rw [minInCost_eq_of_unique_parent (rsCost c0 k) Reachable.refl (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (fun u h => by
          rcases h with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
          · cases h
          · rfl
          · cases h)]
      simp [rsCost]
    · rw [minInCost_eq_of_unique_parent (rsCost c0 k) hreach1
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun u h => by
          rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
          · cases h
          · cases h
          · rfl)]
      simp [rsCost]
  constructor
  · rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
    change ∑ v ∈ reachableNodes rsGraph, minInCost rsGraph (rsCost c0 0) v = c0 + 3
    rw [rsGraph_reachableNodes, Fin.sum_univ_three, (hmin 0).1, (hmin 0).2.1, (hmin 0).2.2]
    simp only [↓reduceIte]
    linarith
  · rw [contractorMstCost_eq, mstCostOfGraph_eq_sum]
    change ∑ v ∈ reachableNodes rsGraph, minInCost rsGraph (rsCost c0 1) v = 10 * (c0 + 3)
    rw [rsGraph_reachableNodes, Fin.sum_univ_three, (hmin 1).1, (hmin 1).2.1, (hmin 1).2.2]
    simp only [Fin.reduceEq, ↓reduceIte]
    linarith

private theorem rs_step1_unique {c0 : ℝ} {step : PathStep (Fin 3)}
    (hstep : IsShortestPathStep rsGraph (rsCost c0 0) {none} 2 step) :
    minPathCost rsGraph (rsCost c0 0) {none} (some 2) = 3 ∧
      step.verts = {none, some 1, some 2} := by
  have hwalk_eq : ∀ (p : DirWalk rsGraph none (some 2)),
      p.cost (rsCost c0 0) = 3 ∧ p.vertices = {none, some 1, some 2} := by
    intro p
    cases p with
    | @cons _ b _ h1 q1 =>
      have hb : b = some 0 ∨ b = some 1 := by
        rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · cases hbad
      rcases hb with rfl | rfl
      · cases q1 with
        | cons h2 _ =>
          rcases h2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
      · cases q1 with
        | @cons _ c _ h2 q2 =>
          have hc : c = some 2 := by
            rcases h2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩
            · cases hbad
            · cases hbad
            · rfl
          subst hc
          cases q2 with
          | nil =>
            refine ⟨?_, ?_⟩
            · rw [DirWalk.cost_cons, DirWalk.cost_cons, DirWalk.cost_nil]
              simp only [rsCost, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, Option.some.injEq,
                and_false, and_self, one_mul, Fin.reduceEq]
              norm_num
            · simp [DirWalk.vertices_cons, DirWalk.vertices_nil]
          | cons h3 _ =>
            rcases h3 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> cases hbad
  have hmin : minPathCost rsGraph (rsCost c0 0) {none} (some 2) = 3 := by
    apply le_antisymm
    · let p0 : DirWalk rsGraph none (some 2) :=
        .cons (Or.inr (Or.inl ⟨rfl, rfl⟩)) (.cons (Or.inr (Or.inr ⟨rfl, rfl⟩)) .nil)
      have hle := minPathCost_le_walk_cost rsGraph_isDAG (rsCost c0 0)
        (Finset.mem_singleton_self none) p0
      have hc0 : p0.cost (rsCost c0 0) = 3 := (hwalk_eq p0).1
      linarith
    · obtain ⟨u, hu, p, hp⟩ := exists_walk_cost_eq_minPathCost rsGraph_isDAG (rsCost c0 0)
        ⟨none, Finset.mem_singleton_self none,
          (rsProfile_connected (c0 := 1) zero_lt_one).connected 2⟩
      simp only [Finset.mem_singleton] at hu
      subst hu
      rw [← hp, (hwalk_eq p).1]
  rcases hstep with ⟨u, hu, p, _, hpv, _⟩
  simp only [Finset.mem_singleton] at hu
  subst hu
  exact ⟨hmin, hpv.symm.trans (hwalk_eq p).2⟩

private theorem rs_shares {c0 : ℝ} (hc0 : 0 < c0) (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    (shortestPathMechanismWith hN ordFn stepFn).share (rsProfile c0) 0 = 10 * c0 ∧
      (shortestPathMechanismWith hN ordFn stepFn).share (rsProfile c0) 1 = 0 := by
  have hmst := rsProfile_mstCosts (c0 := c0)
  have hw : selectWinner hN (rsProfile c0) = 0 := by
    refine selectWinner_eq_of_strict_min hN (rsProfile c0) 0 fun j hj => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    rw [hmst.1, hmst.2]
    linarith
  have hs : selectSecond hN (rsProfile c0) = 1 :=
    selectSecond_fin2_eq hN (rsProfile c0) hw (by decide)
  have hcases := descendingOrder_fin3_top2 (hord rsGraph) rsGraph_reachableNodes rsGraph_depths.1
    rsGraph_depths.2.1 rsGraph_depths.2.2
  have hs1 := rs_step1_unique (c0 := c0)
    (hstep rsGraph (rsCost c0 0) {none} 2 rsGraph_isDAG (by simp)
      (by rw [rsGraph_reachableNodes]; exact Finset.mem_univ 2))
  have hvis1 : ({none} ∪ (stepFn rsGraph (rsCost c0 0) {none} 2).verts :
      Finset (Option (Fin 3))) = {none, some 1, some 2} := by
    rw [hs1.2]; ext x; simp
  have hno_in_none : ∀ u, ¬ rsGraph.Adj u none := fun u h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  have huniq0 : ∀ u, rsGraph.Adj u (some 0) → u = none := fun u h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h1
    · cases h2
    · cases h2
  have hstep0_rs := isShortestPathStep_unique_parent_source rsGraph_isDAG (wt := rsCost c0 0)
    (S := {none, some 1, some 2}) (v := 0) (by simp) (by decide)
    (Or.inl ⟨rfl, rfl⟩) huniq0 hno_in_none
    (hstep rsGraph (rsCost c0 0) {none, some 1, some 2} 0 rsGraph_isDAG (by simp)
      (by rw [rsGraph_reachableNodes]; exact Finset.mem_univ 0))
  have hcost0_rs : minPathCost rsGraph (rsCost c0 0) {none, some 1, some 2} (some 0) = c0 := by
    rw [hstep0_rs.1]; simp [rsCost]
  have hres :
      (spLoop rsGraph (rsCost c0 0) (stepFn rsGraph (rsCost c0 0)) (ordFn rsGraph)
        (spInitState (Fin 3))).dist 0 = c0 ∧
      (spLoop rsGraph (rsCost c0 0) (stepFn rsGraph (rsCost c0 0)) (ordFn rsGraph)
        (spInitState (Fin 3))).dist 1 = 0 ∧
      (spLoop rsGraph (rsCost c0 0) (stepFn rsGraph (rsCost c0 0)) (ordFn rsGraph)
        (spInitState (Fin 3))).totalDist = c0 + 3 := by
    rcases hcases with hord_eq | hord_eq <;> rw [hord_eq]
    · rw [spLoop_cons]
      simp only [spInitState_visited, spInitState_totalDist, hvis1, hs1.1]
      have h1_in : some (1 : Fin 3) ∈ {none, some 1, some 2} ∪
          (stepFn rsGraph (rsCost c0 0) {none, some 1, some 2} 0).verts :=
        Finset.mem_union_left _ (by simp)
      have hstep1 := isShortestPathStep_of_mem rsGraph_isDAG (rsCost_pos hc0 0) h1_in
        (hstep rsGraph (rsCost c0 0) _ 1 rsGraph_isDAG (Finset.mem_union_left _ (by simp))
          (by rw [rsGraph_reachableNodes]; exact Finset.mem_univ 1))
      rw [spLoop_cons, spLoop_cons, spLoop_nil]
      dsimp only
      rw [hcost0_rs, hstep1.1]
      refine ⟨by simp [Function.update], by simp [Function.update], by linarith⟩
    · rw [spLoop_cons]
      simp only [spInitState_visited, spInitState_totalDist, hvis1, hs1.1]
      have hstep1 := isShortestPathStep_of_mem rsGraph_isDAG (rsCost_pos hc0 0)
        (S := {none, some 1, some 2}) (v := 1) (by simp)
        (hstep rsGraph (rsCost c0 0) _ 1 rsGraph_isDAG (by simp)
          (by rw [rsGraph_reachableNodes]; exact Finset.mem_univ 1))
      have hvis2 : ({none, some 1, some 2} ∪
          (stepFn rsGraph (rsCost c0 0) {none, some 1, some 2} 1).verts :
          Finset (Option (Fin 3))) = {none, some 1, some 2} := by
        rw [hstep1.2.1]; ext x; simp
      rw [spLoop_cons]
      simp only [hvis2, hstep1.1]
      rw [spLoop_cons, spLoop_nil]
      dsimp only
      rw [hcost0_rs]
      refine ⟨by simp [Function.update], by simp [Function.update], by linarith⟩
  have hpos_den : c0 + 3 ≠ 0 := by linarith
  constructor
  · rw [shortestPathMechanismWith_share, hw, hs, hmst.2]
    change ((spLoop rsGraph (rsCost c0 0) (stepFn rsGraph (rsCost c0 0)) (ordFn rsGraph)
        (spInitState (Fin 3))).dist 0 /
      (spLoop rsGraph (rsCost c0 0) (stepFn rsGraph (rsCost c0 0)) (ordFn rsGraph)
        (spInitState (Fin 3))).totalDist) * (10 * (c0 + 3)) = 10 * c0
    rw [hres.1, hres.2.2]
    field_simp [hpos_den]
  · rw [shortestPathMechanismWith_share, hw, hs, hmst.2]
    change ((spLoop rsGraph (rsCost c0 0) (stepFn rsGraph (rsCost c0 0)) (ordFn rsGraph)
        (spInitState (Fin 3))).dist 1 /
      (spLoop rsGraph (rsCost c0 0) (stepFn rsGraph (rsCost c0 0)) (ordFn rsGraph)
        (spInitState (Fin 3))).totalDist) * (10 * (c0 + 3)) = 0
    rw [hres.2.1]
    simp

end RankingAndSymmetryCounterexamples

/-- Refutation of Theorem (, `main.tex:566-569`, `arXiv:2311.08903`): the
shortest path based mechanism does NOT satisfy ranking under any valid descending-depth
tie-breaking order and shortest-path selector. On `rsProfile 1` (`ConnectedReportProfile`),
nodes `0` and `1` have identical nonempty parent sets `{s}` and `c^m(s, 0) < c^m(s, 1)` for
every contractor `m`, yet `x_0 = 10 > 0 = x_1`. -/
theorem shortestPathMechanismWith_not_ranking (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    ¬ SatisfiesRanking (shortestPathMechanismWith hN ordFn stepFn) := by
  intro hrank
  have hlt := hrank (rsProfile 1) (rsProfile_connected zero_lt_one) 0 1
    (by change parents rsGraph 0 \ {some 1} = parents rsGraph 1 \ {some 0}
        rw [rsGraph_parents01.1, rsGraph_parents01.2])
    (by change (parents rsGraph 0 \ {some 1}).Nonempty
        rw [rsGraph_parents01.1]; exact Set.singleton_nonempty none)
    (fun m k hk => by
      change k ∈ parents rsGraph 0 \ {some 1} at hk
      rw [rsGraph_parents01.1, Set.mem_singleton_iff] at hk
      subst hk
      have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hm with rfl | rfl <;> norm_num [rsProfile, rsCost])
  have hsh := rs_shares (c0 := 1) zero_lt_one hN ordFn stepFn hord hstep
  rw [hsh.1, hsh.2] at hlt
  norm_num at hlt

/-- Refutation of Theorem (, `main.tex:566-569`, `arXiv:2311.08903`) for the
canonical `shortestPathMechanism`. -/
theorem shortestPathMechanism_not_ranking (hN : 2 ≤ Fintype.card (Fin 2)) :
    ¬ SatisfiesRanking (V := Fin 3) (N := Fin 2) (shortestPathMechanism hN) := by
  rw [shortestPathMechanism_eq]
  exact shortestPathMechanismWith_not_ranking hN defaultDepthOrder defaultPathStep
    defaultDepthOrder_spec (fun _ wt _ _ hDAG hnone hv =>
      defaultPathStep_spec hDAG wt ⟨none, hnone, mem_reachableNodes.1 hv⟩)

/-- Refutation of Theorem (`main.tex:577-579`, `arXiv:2311.08903`): the shortest path based
mechanism does NOT satisfy symmetry under any valid descending-depth tie-breaking order and
shortest-path selector. On `rsProfile 2` (`ConnectedReportProfile`), nodes `0` and `1` have
identical nonempty parent sets `{s}` and `c^m(s, 0) = c^m(s, 1)` for every contractor `m`, yet
`x_0 = 20 ≠ 0 = x_1`. -/
theorem shortestPathMechanismWith_not_symmetry (hN : 2 ≤ Fintype.card (Fin 2))
    (ordFn : Digraph (Option (Fin 3)) → List (Fin 3))
    (stepFn : Digraph (Option (Fin 3)) → (Option (Fin 3) × Option (Fin 3) → ℝ) →
      Finset (Option (Fin 3)) → Fin 3 → PathStep (Fin 3))
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v)) :
    ¬ SatisfiesSymmetry (shortestPathMechanismWith hN ordFn stepFn) := by
  intro hsym
  have heq := hsym (rsProfile 2) (rsProfile_connected (by norm_num)) 0 1
    (by change parents rsGraph 0 \ {some 1} = parents rsGraph 1 \ {some 0}
        rw [rsGraph_parents01.1, rsGraph_parents01.2])
    (by change (parents rsGraph 0 \ {some 1}).Nonempty
        rw [rsGraph_parents01.1]; exact Set.singleton_nonempty none)
    (fun m k hk => by
      change k ∈ parents rsGraph 0 \ {some 1} at hk
      rw [rsGraph_parents01.1, Set.mem_singleton_iff] at hk
      subst hk
      have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hm with rfl | rfl <;> norm_num [rsProfile, rsCost])
  have hsh := rs_shares (c0 := 2) (by norm_num) hN ordFn stepFn hord hstep
  rw [hsh.1, hsh.2] at heq
  norm_num at heq

/-- Refutation of Theorem (`main.tex:577-579`, `arXiv:2311.08903`) for the canonical
`shortestPathMechanism`. -/
theorem shortestPathMechanism_not_symmetry (hN : 2 ≤ Fintype.card (Fin 2)) :
    ¬ SatisfiesSymmetry (V := Fin 3) (N := Fin 2) (shortestPathMechanism hN) := by
  rw [shortestPathMechanism_eq]
  exact shortestPathMechanismWith_not_symmetry hN defaultDepthOrder defaultPathStep
    defaultDepthOrder_spec (fun _ wt _ _ hDAG hnone hv =>
      defaultPathStep_spec hDAG wt ⟨none, hnone, mem_reachableNodes.1 hv⟩)

end Papers.arxiv_2311_08903
