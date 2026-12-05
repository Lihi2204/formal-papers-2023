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

public import Papers.arxiv_2304_13550.BooleanTCReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Sharp Counterexamples to Literal Theorem 3 (Section 4.1)

This module constructs three compiling counterexamples under standard Lean axioms showing that each
of the three repaired hypotheses (H1)–(H3) in `theorem_size_reduction` (for Theorem 3,
, `main.tex:1012-1020`) is independently necessary:

1. **Missing (H1) (`theorem_size_reduction_counterexample_tangent`)**: A 5-node Boolean tangential
   cycle (`t = 1`, `k = 3`, all cycle lengths `3`, satisfying (H2) and (H3)) with a single `<`-edge
   leaving `tangentEnd` (`ltEdgeCount = 1`) whose parallelized network is ALREADY an Algorithm 3
   normal form of size `5 ≠ 4` and is NOT a tangential cycle (both `0` and `1` have out-degree `2`).
2. **Missing (H3) (`theorem_size_reduction_counterexample_two_unit_cycles`)**: The 3-node Boolean
   disjunctive double cycle `dcTwoTwoPosNeg` (`DC(+, -, 2, 2)`, `t = 0`, satisfying (H1) and (H2))
   under `Δ = [{0}, {1, 2}]` (`ltEdgeCount = 2`), where both branches are bare and Algorithm 3
   reduces `parallelize F Δ` to the empty network (size `0 ≠ 1`, not a tangential cycle).
3. **Missing (H2) (`theorem_size_reduction_counterexample_nonbijective`)**: A 5-node tangential
   cycle over `Fin 3` (`t = 0`, `k = 2`, cycle lengths `2` and `4`, surjective central map,
   satisfying (H1) and (H3)) with a single `<`-edge (`ltEdgeCount = 1`) where non-bijective local
   functions collapse the longer cycle under Algorithm 3, reaching a normal form of size `2 ≠ 4`.

## Main results

* `not_isTangentialCycle_of_two_branching_nodes`: Any network with two distinct automata of
  out-degree at least `2` cannot be a tangential cycle.
* `theorem_size_reduction_counterexample_tangent`: Counterexample showing necessity of (H1).
* `theorem_size_reduction_counterexample_two_unit_cycles`: Counterexample showing necessity of (H3).
* `theorem_size_reduction_counterexample_nonbijective`: Counterexample showing necessity of (H2).
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-! ### Non-tangential-cycle structural criteria -/

/-- In any tangential cycle `tc`, every automaton `u ≠ tc.tangentEnd` has at most one out-neighbor
in `interactionDigraph F`. -/
theorem at_most_one_outNeighbor_of_ne_tangentEnd {S : Type u} {A : Type v}
    {F : AutomataNetwork S A} (tc : TangentialCycle F) {u v₁ v₂ : S}
    (hu : u ≠ tc.tangentEnd) (h₁ : Influences F u v₁) (h₂ : Influences F u v₂) :
    v₁ = v₂ := by
  rw [← interactionDigraph_adj, tc.adj_iff_branchPath] at h₁ h₂
  have hbr_src : ∀ (i : Fin tc.numCycles) {v : S}, PathEdge (tc.branchPath i) u v →
      u ∈ tc.branches i := by
    intro i v hpe
    rcases (pathEdge_iff _ _ _).mp hpe with ⟨k, hk, hku, _⟩
    cases k with
    | zero =>
      rw [tc.branchPath_getElem_zero i] at hku
      exact absurd hku.symm hu
    | succ k' =>
      have hlen := tc.length_branchPath i
      have hlt : k' < (tc.branches i).length := by omega
      rw [tc.branchPath_getElem_succ i hlt] at hku
      rw [← hku]
      exact List.getElem_mem hlt
  by_cases hut : u ∈ tc.tangent
  · have hnot_br : ∀ i v, ¬ PathEdge (tc.branchPath i) u v := fun i v hpe ↦
      tc.tangent_disjoint_branch i u hut (hbr_src i hpe)
    rcases h₁ with h₁t | ⟨i, h₁b⟩
    · rcases h₂ with h₂t | ⟨i, h₂b⟩
      · exact pathEdge_unique_right tc.tangent_nodup h₁t h₂t
      · exact absurd h₂b (hnot_br i v₂)
    · exact absurd h₁b (hnot_br i v₁)
  · rcases tc.covers u with hut' | ⟨i, hui⟩
    · exact absurd hut' hut
    · have hnot_t : ∀ v, ¬ PathEdge tc.tangent u v := fun v hpe ↦ hut (pathEdge_mem_left hpe)
      rcases h₁ with h₁t | ⟨i₁, h₁b⟩
      · exact absurd h₁t (hnot_t v₁)
      · rcases h₂ with h₂t | ⟨i₂, h₂b⟩
        · exact absurd h₂t (hnot_t v₂)
        · have hi1 : i₁ = i := by
            by_contra hne
            exact tc.branches_pairwise_disjoint i₁ i hne u (hbr_src i₁ h₁b) hui
          have hi2 : i₂ = i := by
            by_contra hne
            exact tc.branches_pairwise_disjoint i₂ i hne u (hbr_src i₂ h₂b) hui
          rw [hi1] at h₁b
          rw [hi2] at h₂b
          rcases (pathEdge_iff _ _ _).mp h₁b with ⟨k₁, hk₁, hu₁, hv₁⟩
          rcases (pathEdge_iff _ _ _).mp h₂b with ⟨k₂, hk₂, hu₂, hv₂⟩
          cases k₁ with
          | zero => rw [tc.branchPath_getElem_zero i] at hu₁; exact absurd hu₁.symm hu
          | succ m₁ =>
            cases k₂ with
            | zero => rw [tc.branchPath_getElem_zero i] at hu₂; exact absurd hu₂.symm hu
            | succ m₂ =>
              have hlen := tc.length_branchPath i
              have hm₁ : m₁ < (tc.branches i).length := by omega
              have hm₂ : m₂ < (tc.branches i).length := by omega
              rw [tc.branchPath_getElem_succ i hm₁] at hu₁
              rw [tc.branchPath_getElem_succ i hm₂] at hu₂
              have hmeq : m₁ = m₂ :=
                (List.Nodup.getElem_inj_iff (tc.branches_nodup i)).mp (hu₁.trans hu₂.symm)
              subst hmeq
              exact hv₁.symm.trans hv₂

/-- If two distinct automata each have at least two distinct out-neighbors, then `F` is NOT a
tangential cycle. -/
theorem not_isTangentialCycle_of_two_branching_nodes {S : Type u} {A : Type v}
    {F : AutomataNetwork S A} {u₁ u₂ v₁ w₁ v₂ w₂ : S}
    (hu : u₁ ≠ u₂) (hvw₁ : v₁ ≠ w₁) (hvw₂ : v₂ ≠ w₂)
    (h1v : Influences F u₁ v₁) (h1w : Influences F u₁ w₁)
    (h2v : Influences F u₂ v₂) (h2w : Influences F u₂ w₂) :
    ¬ IsTangentialCycle F := by
  rintro ⟨tc⟩
  by_cases h1 : u₁ = tc.tangentEnd
  · have h2 : u₂ ≠ tc.tangentEnd := fun h ↦ hu (h1.trans h.symm)
    exact hvw₂ (at_most_one_outNeighbor_of_ne_tangentEnd tc h2 h2v h2w)
  · exact hvw₁ (at_most_one_outNeighbor_of_ne_tangentEnd tc h1 h1v h1w)

/-- An automata network on an empty state set is NOT a tangential cycle. -/
theorem not_isTangentialCycle_of_isEmpty {S : Type u} {A : Type v} [IsEmpty S]
    (F : AutomataNetwork S A) : ¬ IsTangentialCycle F := by
  rintro ⟨tc⟩
  exact IsEmpty.false tc.central

/-! ### Counterexample 1: Necessity of (H1) (tangent-end `<`-edge condition) -/

/-- 5-node Boolean tangential cycle with tangent `[0, 1]` and three branches `[2], [3], [4]`:
`f₀(x) = x₂ ∨ x₃ ∨ x₄`, `f₁(x) = x₀`, `f₂(x) = f₃(x) = f₄(x) = x₁`. -/
@[expose]
def tangentCounterexampleNet : AutomataNetwork (Fin 5) Bool := fun x i ↦
  match i with
  | ⟨0, _⟩ => x 2 || x 3 || x 4
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => x 1
  | ⟨3, _⟩ => x 1
  | ⟨4, _⟩ => x 1

/-- Explicit `TangentialCycle` structure on `tangentCounterexampleNet`. -/
def tangentCounterexampleNet_tc : TangentialCycle tangentCounterexampleNet where
  numCycles := 3
  numCycles_pos := by decide
  tangent := [0, 1]
  tangent_nonempty := by decide
  tangent_nodup := by decide
  branches := fun i ↦
    match i with
    | ⟨0, _⟩ => [2]
    | ⟨1, _⟩ => [3]
    | ⟨2, _⟩ => [4]
  branches_nodup := fun i ↦ by fin_cases i <;> decide
  tangent_disjoint_branch := fun i x hx ↦ by fin_cases i <;> fin_cases x <;> simp_all
  branches_pairwise_disjoint := fun i j hij x hx ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
  at_most_one_empty_branch := fun i j hi ↦ by fin_cases i <;> simp at hi
  covers := fun s ↦ by
    fin_cases s
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inr ⟨2, by simp⟩
  adj_iff := by
    have hfin3 : ∀ P : Fin 3 → Prop, (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
      intro P
      constructor
      · rintro ⟨i, hi⟩; fin_cases i <;> simp_all
      · rintro (h | h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
    intro u v
    rw [interactionDigraph_adj, influences_iff_exists_update]
    fin_cases u <;> fin_cases v
    all_goals
      simp only [hfin3, Fin.isValue, List.getLast_cons_cons, List.getLast_singleton,
        List.head_cons, List.cons_append, List.nil_append, pathEdge_cons_cons, pathEdge_singleton,
        or_false]
    all_goals first
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun _ ↦ false, true, by decide⟩⟩
      | exact ⟨fun h ↦ by
          rcases h with ⟨x, a, hne⟩; exact absurd (by simp [tangentCounterexampleNet]) hne,
          fun h ↦ by simp at h⟩

/-- Block-sequential schedule `Δ = [{0, 1, 3, 4}, {2}]` on `Fin 5` creating a single `<`-edge
`(1, 2)` leaving `tangentEnd = 1`. -/
def tangentCounterexampleSchedule : BlockSequentialSchedule (Fin 5) where
  blocks := [{0, 1, 3, 4}, {2}]
  nonempty_mem := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  pairwise_disjoint := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq]
    decide
  covers := by
    intro s
    fin_cases s
    · exact ⟨{0, 1, 3, 4}, by simp, by decide⟩
    · exact ⟨{0, 1, 3, 4}, by simp, by decide⟩
    · exact ⟨{2}, by simp, by decide⟩
    · exact ⟨{0, 1, 3, 4}, by simp, by decide⟩
    · exact ⟨{0, 1, 3, 4}, by simp, by decide⟩

private theorem blockIdx_tangentCounterexampleSchedule (s : Fin 5) :
    tangentCounterexampleSchedule.blockIdx s = if s = 2 then 1 else 0 := by
  fin_cases s
  · exact ((tangentCounterexampleSchedule.mem_block_iff_eq_blockIdx 0 (i := 0) (by decide)).mp
      (by decide)).symm
  · exact ((tangentCounterexampleSchedule.mem_block_iff_eq_blockIdx 1 (i := 0) (by decide)).mp
      (by decide)).symm
  · exact ((tangentCounterexampleSchedule.mem_block_iff_eq_blockIdx 2 (i := 1) (by decide)).mp
      (by decide)).symm
  · exact ((tangentCounterexampleSchedule.mem_block_iff_eq_blockIdx 3 (i := 0) (by decide)).mp
      (by decide)).symm
  · exact ((tangentCounterexampleSchedule.mem_block_iff_eq_blockIdx 4 (i := 0) (by decide)).mp
      (by decide)).symm

private theorem parallelize_tangentCounterexample (x : Fin 5 → Bool) (s : Fin 5) :
    parallelize tangentCounterexampleNet tangentCounterexampleSchedule x s =
      match s with
      | ⟨0, _⟩ => x 2 || x 3 || x 4
      | ⟨1, _⟩ => x 0
      | ⟨2, _⟩ => x 0
      | ⟨3, _⟩ => x 1
      | ⟨4, _⟩ => x 1 := by
  rw [parallelize_eq_scheduleUpdate]
  simp only [tangentCounterexampleSchedule, scheduleUpdate_cons, scheduleUpdate_nil]
  fin_cases s <;> simp [tangentCounterexampleNet]

/-- **Counterexample 1 to literal Theorem 3 (Necessity of (H1))**: `tangentCounterexampleNet` is a
5-node Boolean tangential cycle (automatically satisfying (H2) and also satisfying (H3)) with
`ltEdgeCount = 1` under `tangentCounterexampleSchedule`, yet `parallelize F Δ` is ALREADY an
Algorithm 3 normal form of size `5 ≠ 4` and is NOT a tangential cycle. -/
theorem theorem_size_reduction_counterexample_tangent :
    ltEdgeCount tangentCounterexampleNet tangentCounterexampleSchedule = 1 ∧
    tangentCounterexampleNet_tc.IsNonCentralBijective ∧
    Function.Surjective (fun x ↦ tangentCounterexampleNet x tangentCounterexampleNet_tc.central) ∧
    (∀ i j : Fin tangentCounterexampleNet_tc.numCycles,
      tangentCounterexampleNet_tc.branchLtCount tangentCounterexampleSchedule i =
        (tangentCounterexampleNet_tc.branches i).length →
      tangentCounterexampleNet_tc.branchLtCount tangentCounterexampleSchedule j =
        (tangentCounterexampleNet_tc.branches j).length → i = j) ∧
    IsAlgoTCNormalForm
      (SubNetwork.ofFull (parallelize tangentCounterexampleNet tangentCounterexampleSchedule)) ∧
    (SubNetwork.ofFull
      (parallelize tangentCounterexampleNet tangentCounterexampleSchedule)).carrier.card = 5 ∧
    ¬ IsTangentialCycle (parallelize tangentCounterexampleNet tangentCounterexampleSchedule) := by
  have hb0 : tangentCounterexampleNet_tc.branchLtCount tangentCounterexampleSchedule
      ⟨0, by decide⟩ = 1 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount tangentCounterexampleSchedule [1, 2, 0] = 1
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_tangentCounterexampleSchedule]
    decide
  have hb1 : tangentCounterexampleNet_tc.branchLtCount tangentCounterexampleSchedule
      ⟨1, by decide⟩ = 0 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount tangentCounterexampleSchedule [1, 3, 0] = 0
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_tangentCounterexampleSchedule]
    decide
  have hb2 : tangentCounterexampleNet_tc.branchLtCount tangentCounterexampleSchedule
      ⟨2, by decide⟩ = 0 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount tangentCounterexampleSchedule [1, 4, 0] = 0
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_tangentCounterexampleSchedule]
    decide
  have hlt : ltEdgeCount tangentCounterexampleNet tangentCounterexampleSchedule = 1 := by
    rw [tangentCounterexampleNet_tc.ltEdgeCount_eq]
    have ht : tangentCounterexampleNet_tc.tangentLtCount tangentCounterexampleSchedule = 0 := by
      rw [TangentialCycle.tangentLtCount_eq]
      change pathLtCount tangentCounterexampleSchedule [0, 1] = 0
      simp only [pathLtCount_cons_cons, pathLtCount_singleton,
        blockIdx_tangentCounterexampleSchedule]
      decide
    have huniv : (Finset.univ : Finset (Fin tangentCounterexampleNet_tc.numCycles)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [ht, huniv]
    simp [hb0, hb1, hb2]
  have hbare : ∀ i j : Fin tangentCounterexampleNet_tc.numCycles,
      tangentCounterexampleNet_tc.branchLtCount tangentCounterexampleSchedule i =
        (tangentCounterexampleNet_tc.branches i).length →
      tangentCounterexampleNet_tc.branchLtCount tangentCounterexampleSchedule j =
        (tangentCounterexampleNet_tc.branches j).length → i = j := by
    have heq0 : ∀ k : Fin tangentCounterexampleNet_tc.numCycles,
        tangentCounterexampleNet_tc.branchLtCount tangentCounterexampleSchedule k =
          (tangentCounterexampleNet_tc.branches k).length → k = ⟨0, by decide⟩ := by
      intro k hk
      fin_cases k
      · rfl
      · rw [hb1] at hk; exact absurd hk (by decide)
      · rw [hb2] at hk; exact absurd hk (by decide)
    intro i j hi hj
    exact (heq0 i hi).trans (heq0 j hj).symm
  let P := parallelize tangentCounterexampleNet tangentCounterexampleSchedule
  have hP_inf : ∀ u v : Fin 5, Influences P u v ↔
      (v = 0 ∧ (u = 2 ∨ u = 3 ∨ u = 4)) ∨
      (v = 1 ∧ u = 0) ∨ (v = 2 ∧ u = 0) ∨ (v = 3 ∧ u = 1) ∨ (v = 4 ∧ u = 1) := by
    intro u v
    rw [influences_iff_exists_update]
    fin_cases u <;> fin_cases v
    all_goals first
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun _ ↦ false, true, by
          simp [P, parallelize_tangentCounterexample]⟩⟩
      | exact ⟨fun ⟨x, a, hne⟩ ↦ by
          exfalso; apply hne; simp [P, parallelize_tangentCounterexample],
          fun h ↦ by exfalso; revert h; decide⟩
  have hnot_tc : ¬ IsTangentialCycle P :=
    not_isTangentialCycle_of_two_branching_nodes
      (u₁ := (0 : Fin 5)) (u₂ := (1 : Fin 5))
      (v₁ := (1 : Fin 5)) (w₁ := (2 : Fin 5))
      (v₂ := (3 : Fin 5)) (w₂ := (4 : Fin 5))
      (by decide) (by decide) (by decide)
      ((hP_inf 0 1).mpr (by decide)) ((hP_inf 0 2).mpr (by decide))
      ((hP_inf 1 3).mpr (by decide)) ((hP_inf 1 4).mpr (by decide))
  have hnf : IsAlgoTCNormalForm (SubNetwork.ofFull P) := by
    rw [isAlgoTCNormalForm_iff]
    intro N₂ hstep
    cases hstep with
    | delete u b₀ hno =>
      rcases u with ⟨uval, hu⟩
      fin_cases uval
      · exact hno ⟨1, Finset.mem_univ _⟩ (by
          rw [influences_iff_exists_update]
          refine ⟨fun _ ↦ false, true, ?_⟩
          change P (fun s ↦ false) 1 ≠
            P (fun s ↦ Function.update (fun _ : (SubNetwork.ofFull P).carrier ↦ false)
              ⟨0, Finset.mem_univ 0⟩ true ⟨s, Finset.mem_univ s⟩) 1
          simp [P, parallelize_tangentCounterexample])
      · exact hno ⟨3, Finset.mem_univ _⟩ (by
          rw [influences_iff_exists_update]
          refine ⟨fun _ ↦ false, true, ?_⟩
          change P (fun s ↦ false) 3 ≠
            P (fun s ↦ Function.update (fun _ : (SubNetwork.ofFull P).carrier ↦ false)
              ⟨1, Finset.mem_univ 1⟩ true ⟨s, Finset.mem_univ s⟩) 3
          simp [P, parallelize_tangentCounterexample])
      · exact hno ⟨0, Finset.mem_univ _⟩ (by
          rw [influences_iff_exists_update]
          refine ⟨fun _ ↦ false, true, ?_⟩
          change P (fun s ↦ false) 0 ≠
            P (fun s ↦ Function.update (fun _ : (SubNetwork.ofFull P).carrier ↦ false)
              ⟨2, Finset.mem_univ 2⟩ true ⟨s, Finset.mem_univ s⟩) 0
          simp [P, parallelize_tangentCounterexample])
      · exact hno ⟨0, Finset.mem_univ _⟩ (by
          rw [influences_iff_exists_update]
          refine ⟨fun _ ↦ false, true, ?_⟩
          change P (fun s ↦ false) 0 ≠
            P (fun s ↦ Function.update (fun _ : (SubNetwork.ofFull P).carrier ↦ false)
              ⟨3, Finset.mem_univ 3⟩ true ⟨s, Finset.mem_univ s⟩) 0
          simp [P, parallelize_tangentCounterexample])
      · exact hno ⟨0, Finset.mem_univ _⟩ (by
          rw [influences_iff_exists_update]
          refine ⟨fun _ ↦ false, true, ?_⟩
          change P (fun s ↦ false) 0 ≠
            P (fun s ↦ Function.update (fun _ : (SubNetwork.ofFull P).carrier ↦ false)
              ⟨4, Finset.mem_univ 4⟩ true ⟨s, Finset.mem_univ s⟩) 0
          simp [P, parallelize_tangentCounterexample])
    | mergeDelete u v g huv heq hmult =>
      have hmult_zero : ∀ w : (SubNetwork.ofFull P).carrier,
          HasMultipleInNeighbors (SubNetwork.ofFull P).net w → w.val = 0 := by
        intro w ⟨z₁, z₂, hz12, h1, h2⟩
        have hlift : ∀ z : (SubNetwork.ofFull P).carrier,
            Influences (SubNetwork.ofFull P).net z w → Influences P z.val w.val := by
          intro z hz
          rcases influences_iff_exists_diff.mp hz with ⟨x, x', hdiff, hne⟩
          rw [influences_iff_exists_diff]
          refine ⟨fun s ↦ x ⟨s, Finset.mem_univ s⟩, fun s ↦ x' ⟨s, Finset.mem_univ s⟩,
            fun s ↦ (hdiff ⟨s, Finset.mem_univ s⟩).trans
              ⟨fun h hval ↦ h (Subtype.ext hval), fun h hsub ↦ h (congrArg Subtype.val hsub)⟩,
            hne⟩
        have hz1 := (hP_inf z₁.val w.val).mp (hlift z₁ h1)
        have hz2 := (hP_inf z₂.val w.val).mp (hlift z₂ h2)
        have hne_val : z₁.val ≠ z₂.val := fun h ↦ hz12 (Subtype.ext h)
        rcases w with ⟨wval, _⟩
        fin_cases wval
        · rfl
        · exfalso; simp at hz1 hz2; exact hne_val (hz1.trans hz2.symm)
        · exfalso; simp at hz1 hz2; exact hne_val (hz1.trans hz2.symm)
        · exfalso; simp at hz1 hz2; exact hne_val (hz1.trans hz2.symm)
        · exfalso; simp at hz1 hz2; exact hne_val (hz1.trans hz2.symm)
      have hne_val : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
      have h0_eq : u.val = 0 ∨ v.val = 0 := by
        rcases hmult with hu | hv
        · exact Or.inl (hmult_zero u hu)
        · exact Or.inr (hmult_zero v hv)
      rcases h0_eq with hu0 | hv0
      · -- `u.val = 0`, `v.val ∈ {1, 2, 3, 4}`: vary `x 2` while keeping `x 0 = x 1 = false`!
        have h1 := heq (fun _ ↦ false)
        have h2 := heq (fun k ↦ decide (k.val = 2))
        change P (fun _ ↦ false) u.val = g (P (fun _ ↦ false) v.val) at h1
        change P (fun s ↦ decide (s = 2)) u.val = g (P (fun s ↦ decide (s = 2)) v.val) at h2
        rw [hu0] at h1 h2 hne_val
        rcases v with ⟨vval, _⟩
        fin_cases vval
        · exact hne_val rfl
        all_goals
          have h1' : g false = false := by
            simpa [P, parallelize_tangentCounterexample] using h1.symm
          have h2' : g false = true := by
            simpa [P, parallelize_tangentCounterexample] using h2.symm
          exact Bool.noConfusion (h1'.symm.trans h2')
      · -- `v.val = 0`, `u.val ∈ {1, 2, 3, 4}`: vary `x 0, x 1` with `x 2 = x 3 = x 4 = false`.
        have h1 := heq (fun _ ↦ false)
        have h2 := heq (fun k ↦ decide (k.val = 0 ∨ k.val = 1))
        change P (fun _ ↦ false) u.val = g (P (fun _ ↦ false) v.val) at h1
        change P (fun s ↦ decide (s = 0 ∨ s = 1)) u.val =
          g (P (fun s ↦ decide (s = 0 ∨ s = 1)) v.val) at h2
        rw [hv0] at h1 h2 hne_val
        rcases u with ⟨uval, _⟩
        fin_cases uval
        · exact hne_val rfl
        all_goals
          have h1' : g false = false := by
            simpa [P, parallelize_tangentCounterexample] using h1.symm
          have h2' : g false = true := by
            simpa [P, parallelize_tangentCounterexample] using h2.symm
          exact Bool.noConfusion (h1'.symm.trans h2')
  exact ⟨hlt, tangentCounterexampleNet_tc.isNonCentralBijective_of_bool,
    tangentCounterexampleNet_tc.surjective_central_of_bool, hbare, hnf, by decide, hnot_tc⟩

/-! ### Counterexample 2: Necessity of (H3) (at most one bare branch) -/

/-- Block-sequential schedule `Δ = [{0}, {1, 2}]` on `Fin 3` making both branches of
`dcTwoTwoPosNeg` bare (`ltEdgeCount = 2`). -/
def bareTwoCycleSchedule : BlockSequentialSchedule (Fin 3) where
  blocks := [{0}, {1, 2}]
  nonempty_mem := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  pairwise_disjoint := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq]
    decide
  covers := by
    intro s
    fin_cases s
    · exact ⟨{0}, by simp, by decide⟩
    · exact ⟨{1, 2}, by simp, by decide⟩
    · exact ⟨{1, 2}, by simp, by decide⟩

/-- Block indices of vertices under `bareTwoCycleSchedule`: `0` at step 0, `1, 2` at step 1. -/
theorem blockIdx_bareTwoCycleSchedule (s : Fin 3) :
    bareTwoCycleSchedule.blockIdx s = if s = 0 then 0 else 1 := by
  fin_cases s
  · exact ((bareTwoCycleSchedule.mem_block_iff_eq_blockIdx 0 (i := 0) (by decide)).mp
      (by decide)).symm
  · exact ((bareTwoCycleSchedule.mem_block_iff_eq_blockIdx 1 (i := 1) (by decide)).mp
      (by decide)).symm
  · exact ((bareTwoCycleSchedule.mem_block_iff_eq_blockIdx 2 (i := 1) (by decide)).mp
      (by decide)).symm

private theorem parallelize_dcTwoTwoPosNeg_bare (x : Fin 3 → Bool) (s : Fin 3) :
    parallelize dcTwoTwoPosNeg bareTwoCycleSchedule x s = (x 1 || !x 2) := by
  rw [parallelize_eq_scheduleUpdate]
  simp only [bareTwoCycleSchedule, scheduleUpdate_cons, scheduleUpdate_nil]
  fin_cases s <;> simp [dcTwoTwoPosNeg_zero, dcTwoTwoPosNeg_one, dcTwoTwoPosNeg_two]

/-- **Counterexample 2 to literal Theorem 3 (Necessity of (H3))**: `dcTwoTwoPosNeg`
(`DC(+, -, 2, 2)`) is a 3-node Boolean tangential cycle with `tangentLength = 0` (satisfying (H1)
and (H2)) and `ltEdgeCount = 2` under `bareTwoCycleSchedule`, yet Algorithm 3 reduces
`parallelize F Δ` to the empty network (size `0 ≠ 1`, which is not a tangential cycle). -/
theorem theorem_size_reduction_counterexample_two_unit_cycles :
    dcTwoTwoPosNeg_tc.tangentLength = 0 ∧
    ltEdgeCount dcTwoTwoPosNeg bareTwoCycleSchedule = 2 ∧
    ∃ N' : SubNetwork (Fin 3) Bool,
      AlgoTCRedReach (SubNetwork.ofFull (parallelize dcTwoTwoPosNeg bareTwoCycleSchedule)) N' ∧
      IsAlgoTCNormalForm N' ∧
      N'.carrier.card = 0 ∧
      ¬ IsTangentialCycle N'.net := by
  have hlt : ltEdgeCount dcTwoTwoPosNeg bareTwoCycleSchedule = 2 := by
    rw [dcTwoTwoPosNeg_tc.ltEdgeCount_eq]
    have ht : dcTwoTwoPosNeg_tc.tangentLtCount bareTwoCycleSchedule = 0 := by
      rw [TangentialCycle.tangentLtCount_eq, dcTwoTwoPosNeg_tc_tangent, pathLtCount_singleton]
    have hb0 : dcTwoTwoPosNeg_tc.branchLtCount bareTwoCycleSchedule ⟨0, by decide⟩ = 1 := by
      rw [TangentialCycle.branchLtCount_eq, dcTwoTwoPosNeg_tc_branchPath_zero]
      simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_bareTwoCycleSchedule]
      decide
    have hb1 : dcTwoTwoPosNeg_tc.branchLtCount bareTwoCycleSchedule ⟨1, by decide⟩ = 1 := by
      rw [TangentialCycle.branchLtCount_eq, dcTwoTwoPosNeg_tc_branchPath_one]
      simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_bareTwoCycleSchedule]
      decide
    have huniv : (Finset.univ : Finset (Fin dcTwoTwoPosNeg_tc.numCycles)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    rw [ht, huniv]
    simp [hb0, hb1]
  let P := parallelize dcTwoTwoPosNeg bareTwoCycleSchedule
  let N₀ : SubNetwork (Fin 3) Bool := SubNetwork.ofFull P
  let u2 : N₀.carrier := ⟨2, Finset.mem_univ 2⟩
  let u0 : N₀.carrier := ⟨0, Finset.mem_univ 0⟩
  have h20 : u2 ≠ u0 := by decide
  have hmult0 : HasMultipleInNeighbors N₀.net u0 := by
    refine ⟨⟨1, Finset.mem_univ 1⟩, ⟨2, Finset.mem_univ 2⟩, by decide, ?_, ?_⟩
    · rw [influences_iff_exists_update]
      refine ⟨fun k ↦ decide (k.val = 2), true, ?_⟩
      change parallelize dcTwoTwoPosNeg bareTwoCycleSchedule (fun s ↦ decide (s = 2)) 0 ≠
        parallelize dcTwoTwoPosNeg bareTwoCycleSchedule
          (fun s ↦ Function.update (fun k : N₀.carrier ↦ decide (k.val = 2))
            ⟨1, Finset.mem_univ 1⟩ true ⟨s, Finset.mem_univ s⟩) 0
      rw [parallelize_dcTwoTwoPosNeg_bare, parallelize_dcTwoTwoPosNeg_bare]
      simp [Function.update]
    · rw [influences_iff_exists_update]
      refine ⟨fun _ ↦ false, true, ?_⟩
      change parallelize dcTwoTwoPosNeg bareTwoCycleSchedule (fun _ ↦ false) 0 ≠
        parallelize dcTwoTwoPosNeg bareTwoCycleSchedule
          (fun s ↦ Function.update (fun _ : N₀.carrier ↦ false)
            ⟨2, Finset.mem_univ 2⟩ true ⟨s, Finset.mem_univ s⟩) 0
      rw [parallelize_dcTwoTwoPosNeg_bare, parallelize_dcTwoTwoPosNeg_bare]
      simp only [Function.update_self, Function.update_of_ne (by decide :
        (⟨1, Finset.mem_univ 1⟩ : N₀.carrier) ≠ ⟨2, Finset.mem_univ 2⟩)]
      decide
  have hstep1 : AlgoTCRedStep N₀ (N₀.mergeDeleteStep u2 u0 id h20) := by
    apply AlgoTCRedStep.mergeDelete u2 u0 id h20 (fun x ↦ ?_) (Or.inr hmult0)
    change P (fun s ↦ x ⟨s, Finset.mem_univ s⟩) 2 = P (fun s ↦ x ⟨s, Finset.mem_univ s⟩) 0
    simp [P, parallelize_dcTwoTwoPosNeg_bare]
  let N₁ := N₀.mergeDeleteStep u2 u0 id h20
  have hmem0_1 : (0 : Fin 3) ∈ N₁.carrier := by simp [N₁, N₀, u2]
  have hmem1_1 : (1 : Fin 3) ∈ N₁.carrier := by simp [N₁, N₀, u2]
  have hN1_eval : ∀ (y : N₁.carrier → Bool) (w : N₁.carrier),
      N₁.net y w = (y ⟨1, hmem1_1⟩ || !y ⟨0, hmem0_1⟩) := by
    intro y w
    change parallelize dcTwoTwoPosNeg bareTwoCycleSchedule
      (fun s ↦ SubNetwork.liftMerge u2 u0 id h20 y ⟨s, Finset.mem_univ s⟩) w.val = _
    rw [parallelize_dcTwoTwoPosNeg_bare,
      SubNetwork.liftMerge_of_ne id h20 y (by decide : (1 : Fin 3) ≠ 2),
      SubNetwork.liftMerge_self id h20 y (rfl : (2 : Fin 3) = 2)]
    rfl
  let v1 : N₁.carrier := ⟨1, hmem1_1⟩
  let v0 : N₁.carrier := ⟨0, hmem0_1⟩
  have h10 : v1 ≠ v0 := by intro h; have := congrArg Subtype.val h; simp [v1, v0] at this
  have hmult0_1 : HasMultipleInNeighbors N₁.net v0 := by
    refine ⟨v1, v0, h10, ?_, ?_⟩
    · rw [influences_iff_exists_update]
      refine ⟨fun k ↦ decide (k = v0), true, ?_⟩
      rw [hN1_eval, hN1_eval]
      simp [v1, v0]
    · rw [influences_iff_exists_update]
      refine ⟨fun _ ↦ false, true, ?_⟩
      rw [hN1_eval, hN1_eval]
      simp [v0]
  have hstep2 : AlgoTCRedStep N₁ (N₁.mergeDeleteStep v1 v0 id h10) := by
    apply AlgoTCRedStep.mergeDelete v1 v0 id h10 (fun y ↦ ?_) (Or.inr hmult0_1)
    rw [hN1_eval, hN1_eval]; rfl
  let N₂ := N₁.mergeDeleteStep v1 v0 id h10
  have hmem0_2 : (0 : Fin 3) ∈ N₂.carrier := by simp [N₂, N₁, N₀, u2, v1]
  let w0 : N₂.carrier := ⟨0, hmem0_2⟩
  have hN2_const : ∀ (z : N₂.carrier → Bool) (w : N₂.carrier), N₂.net z w = true := by
    intro z w
    change N₁.net (SubNetwork.liftMerge v1 v0 id h10 z)
      ⟨w.val, Finset.mem_of_mem_erase w.property⟩ = true
    rw [hN1_eval,
      SubNetwork.liftMerge_self id h10 z (rfl : (1 : Fin 3) = 1),
      SubNetwork.liftMerge_of_ne id h10 z (by decide : (0 : Fin 3) ≠ 1)]
    simp [v0]
  have hstep3 : AlgoTCRedStep N₂ (N₂.deleteStep w0 false) := by
    apply AlgoTCRedStep.delete w0 false
    intro w
    rw [not_influences_iff]
    intro z z' _
    rw [hN2_const z w, hN2_const z' w]
  let N₃ := N₂.deleteStep w0 false
  have hcar3 : N₃.carrier = ∅ := by
    ext i
    fin_cases i <;> simp [N₃, N₂, N₁, N₀, u2, v1, w0]
  have hempty3 : IsEmpty N₃.carrier :=
    ⟨fun x ↦ by have h : x.val ∈ (∅ : Finset (Fin 3)) := hcar3 ▸ x.property; simp at h⟩
  have hnf3 : IsAlgoTCNormalForm N₃ := by
    rw [isAlgoTCNormalForm_iff]
    intro _ hstep
    cases hstep with
    | delete u _ _ => exact IsEmpty.false u
    | mergeDelete u _ _ _ _ _ => exact IsEmpty.false u
  refine ⟨dcTwoTwoPosNeg_tc_tangentLength, hlt, N₃, ?_, hnf3,
    by rw [hcar3]; rfl, not_isTangentialCycle_of_isEmpty N₃.net⟩
  exact algoTCRedReach_tail
    (algoTCRedReach_tail (algoTCRedReach_tail (algoTCRedReach_refl N₀) hstep1) hstep2) hstep3

/-! ### Counterexample 3: Necessity of (H2) (bijective non-central local functions) -/

/-- 5-node tangential cycle over `Fin 3` (`t = 0`, cycles `[0, 1]` and `[0, 2, 3, 4]`) with
surjective central map `f₀(x) = x₁ + x₄` and non-bijective `f₂, f₃` whose composition collapses
to the constant `0`. -/
@[expose]
def nonBijCounterexampleNet : AutomataNetwork (Fin 5) (Fin 3) := fun x i ↦
  match i with
  | ⟨0, _⟩ => x 1 + x 4
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => if x 0 = 0 then 0 else 1
  | ⟨3, _⟩ => if x 2 = 2 then 1 else 0
  | ⟨4, _⟩ => x 3

/-- Explicit `TangentialCycle` structure on `nonBijCounterexampleNet`. -/
def nonBijCounterexampleNet_tc : TangentialCycle nonBijCounterexampleNet where
  numCycles := 2
  numCycles_pos := by decide
  tangent := [0]
  tangent_nonempty := by decide
  tangent_nodup := by decide
  branches := fun i ↦
    match i with
    | ⟨0, _⟩ => [1]
    | ⟨1, _⟩ => [2, 3, 4]
  branches_nodup := fun i ↦ by fin_cases i <;> decide
  tangent_disjoint_branch := fun i x hx ↦ by fin_cases i <;> fin_cases x <;> simp_all
  branches_pairwise_disjoint := fun i j hij x hx ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
  at_most_one_empty_branch := fun i j hi ↦ by fin_cases i <;> simp at hi
  covers := fun s ↦ by
    fin_cases s
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
  adj_iff := by
    intro u v
    rw [interactionDigraph_adj, influences_iff_exists_update]
    fin_cases u <;> fin_cases v
    all_goals
      simp only [Fin.exists_fin_two, Fin.isValue, List.getLast_singleton, List.head_cons,
        List.cons_append, List.nil_append, pathEdge_cons_cons, pathEdge_singleton,
        or_false]
    all_goals first
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun _ ↦ 0, 2, by decide⟩⟩
      | exact ⟨fun h ↦ by
          rcases h with ⟨x, a, hne⟩; exact absurd (by simp [nonBijCounterexampleNet]) hne,
          fun h ↦ by simp at h⟩

/-- Block-sequential schedule `Δ = [{2}, {0, 1, 3, 4}]` on `Fin 5` making `(2, 3)` the unique
`<`-edge (`ltEdgeCount = 1`). -/
def nonBijCounterexampleSchedule : BlockSequentialSchedule (Fin 5) where
  blocks := [{2}, {0, 1, 3, 4}]
  nonempty_mem := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  pairwise_disjoint := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq]
    decide
  covers := by
    intro s
    fin_cases s
    · exact ⟨{0, 1, 3, 4}, by simp, by decide⟩
    · exact ⟨{0, 1, 3, 4}, by simp, by decide⟩
    · exact ⟨{2}, by simp, by decide⟩
    · exact ⟨{0, 1, 3, 4}, by simp, by decide⟩
    · exact ⟨{0, 1, 3, 4}, by simp, by decide⟩

private theorem blockIdx_nonBijCounterexampleSchedule (s : Fin 5) :
    nonBijCounterexampleSchedule.blockIdx s = if s = 2 then 0 else 1 := by
  fin_cases s
  · exact ((nonBijCounterexampleSchedule.mem_block_iff_eq_blockIdx 0 (i := 1) (by decide)).mp
      (by decide)).symm
  · exact ((nonBijCounterexampleSchedule.mem_block_iff_eq_blockIdx 1 (i := 1) (by decide)).mp
      (by decide)).symm
  · exact ((nonBijCounterexampleSchedule.mem_block_iff_eq_blockIdx 2 (i := 0) (by decide)).mp
      (by decide)).symm
  · exact ((nonBijCounterexampleSchedule.mem_block_iff_eq_blockIdx 3 (i := 1) (by decide)).mp
      (by decide)).symm
  · exact ((nonBijCounterexampleSchedule.mem_block_iff_eq_blockIdx 4 (i := 1) (by decide)).mp
      (by decide)).symm

private theorem parallelize_nonBijCounterexample (x : Fin 5 → Fin 3) (s : Fin 5) :
    parallelize nonBijCounterexampleNet nonBijCounterexampleSchedule x s =
      match s with
      | ⟨0, _⟩ => x 1 + x 4
      | ⟨1, _⟩ => x 0
      | ⟨2, _⟩ => if x 0 = 0 then 0 else 1
      | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => x 3 := by
  rw [parallelize_eq_scheduleUpdate]
  simp only [nonBijCounterexampleSchedule, scheduleUpdate_cons, scheduleUpdate_nil]
  fin_cases s
  · simp [nonBijCounterexampleNet]
  · simp [nonBijCounterexampleNet]
  · simp [nonBijCounterexampleNet]
  · simp [nonBijCounterexampleNet]
    by_cases h0 : x 0 = 0 <;> simp [h0]
  · simp [nonBijCounterexampleNet]

/-- **Counterexample 3 to literal Theorem 3 (Necessity of (H2))**: `nonBijCounterexampleNet` is a
5-node tangential cycle over `Fin 3` with `tangentLength = 0`, surjective central map, and neither
branch bare (satisfying (H1) and (H3)) with `ltEdgeCount = 1`, yet Algorithm 3 collapses the
4-cycle and reaches an Algorithm 3 normal form of size `2 ≠ 4`. -/
theorem theorem_size_reduction_counterexample_nonbijective :
    nonBijCounterexampleNet_tc.tangentLength = 0 ∧
    Function.Surjective (fun x ↦ nonBijCounterexampleNet x nonBijCounterexampleNet_tc.central) ∧
    (∀ i j : Fin nonBijCounterexampleNet_tc.numCycles,
      nonBijCounterexampleNet_tc.branchLtCount nonBijCounterexampleSchedule i =
        (nonBijCounterexampleNet_tc.branches i).length →
      nonBijCounterexampleNet_tc.branchLtCount nonBijCounterexampleSchedule j =
        (nonBijCounterexampleNet_tc.branches j).length → i = j) ∧
    ltEdgeCount nonBijCounterexampleNet nonBijCounterexampleSchedule = 1 ∧
    ∃ N' : SubNetwork (Fin 5) (Fin 3),
      AlgoTCRedReach
        (SubNetwork.ofFull (parallelize nonBijCounterexampleNet nonBijCounterexampleSchedule)) N' ∧
      IsAlgoTCNormalForm N' ∧
      N'.carrier.card = 2 := by
  have hsurj : Function.Surjective
      (fun x ↦ nonBijCounterexampleNet x nonBijCounterexampleNet_tc.central) := by
    intro b
    refine ⟨fun i ↦ if i = 1 then b else 0, ?_⟩
    rw [TangentialCycle.central_eq_head]
    simp [nonBijCounterexampleNet, nonBijCounterexampleNet_tc]
  have hb0 : nonBijCounterexampleNet_tc.branchLtCount nonBijCounterexampleSchedule
      ⟨0, by decide⟩ = 0 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount nonBijCounterexampleSchedule [0, 1, 0] = 0
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_nonBijCounterexampleSchedule]
    decide
  have hb1 : nonBijCounterexampleNet_tc.branchLtCount nonBijCounterexampleSchedule
      ⟨1, by decide⟩ = 1 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount nonBijCounterexampleSchedule [0, 2, 3, 4, 0] = 1
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_nonBijCounterexampleSchedule]
    decide
  have hbare : ∀ i j : Fin nonBijCounterexampleNet_tc.numCycles,
      nonBijCounterexampleNet_tc.branchLtCount nonBijCounterexampleSchedule i =
        (nonBijCounterexampleNet_tc.branches i).length →
      nonBijCounterexampleNet_tc.branchLtCount nonBijCounterexampleSchedule j =
        (nonBijCounterexampleNet_tc.branches j).length → i = j := by
    intro i _ hi _
    fin_cases i
    · rw [hb0] at hi; exact absurd hi (by decide)
    · rw [hb1] at hi; exact absurd hi (by decide)
  have hlt : ltEdgeCount nonBijCounterexampleNet nonBijCounterexampleSchedule = 1 := by
    rw [nonBijCounterexampleNet_tc.ltEdgeCount_eq]
    have ht : nonBijCounterexampleNet_tc.tangentLtCount nonBijCounterexampleSchedule = 0 := by
      rw [TangentialCycle.tangentLtCount_eq]
      change pathLtCount nonBijCounterexampleSchedule [0] = 0
      exact pathLtCount_singleton _ _
    have huniv : (Finset.univ : Finset (Fin nonBijCounterexampleNet_tc.numCycles)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    rw [ht, huniv]
    simp [hb0, hb1]
  let P := parallelize nonBijCounterexampleNet nonBijCounterexampleSchedule
  let N₀ : SubNetwork (Fin 5) (Fin 3) := SubNetwork.ofFull P
  -- Step 1: delete `2` (out-degree 0 in `P`).
  let u2 : N₀.carrier := ⟨2, Finset.mem_univ 2⟩
  have hstep1 : AlgoTCRedStep N₀ (N₀.deleteStep u2 0) := by
    apply AlgoTCRedStep.delete u2 0
    intro w
    rw [not_influences_iff]
    intro x x' hagree
    have heq_of_ne : ∀ s : Fin 5, s ≠ 2 → x ⟨s, Finset.mem_univ s⟩ = x' ⟨s, Finset.mem_univ s⟩ :=
      fun s hs ↦ hagree ⟨s, Finset.mem_univ s⟩ (fun h ↦ hs (congrArg Subtype.val h))
    change P (fun s ↦ x ⟨s, Finset.mem_univ s⟩) w.val =
      P (fun s ↦ x' ⟨s, Finset.mem_univ s⟩) w.val
    rcases w with ⟨wval, _⟩
    fin_cases wval
    · simp [P, parallelize_nonBijCounterexample, heq_of_ne 1 (by decide), heq_of_ne 4 (by decide)]
    · simp [P, parallelize_nonBijCounterexample, heq_of_ne 0 (by decide)]
    · simp [P, parallelize_nonBijCounterexample, heq_of_ne 0 (by decide)]
    · simp [P, parallelize_nonBijCounterexample]
    · simp [P, parallelize_nonBijCounterexample, heq_of_ne 3 (by decide)]
  let N₁ := N₀.deleteStep u2 0
  have hmem0_1 : (0 : Fin 5) ∈ N₁.carrier := by simp [N₁, N₀, u2]
  have hmem1_1 : (1 : Fin 5) ∈ N₁.carrier := by simp [N₁, N₀, u2]
  have hmem3_1 : (3 : Fin 5) ∈ N₁.carrier := by simp [N₁, N₀, u2]
  have hmem4_1 : (4 : Fin 5) ∈ N₁.carrier := by simp [N₁, N₀, u2]
  have hN1_0 : ∀ y : N₁.carrier → Fin 3, N₁.net y ⟨0, hmem0_1⟩ = y ⟨1, hmem1_1⟩ + y ⟨4, hmem4_1⟩ :=
    fun y ↦ by
      change P _ 0 = _
      simp [P, parallelize_nonBijCounterexample, u2]
      rfl
  have hN1_1 : ∀ y : N₁.carrier → Fin 3, N₁.net y ⟨1, hmem1_1⟩ = y ⟨0, hmem0_1⟩ := fun y ↦ by
    change P _ 1 = _
    simp [P, parallelize_nonBijCounterexample, u2]
    rfl
  have hN1_3 : ∀ y : N₁.carrier → Fin 3, N₁.net y ⟨3, hmem3_1⟩ = 0 := fun y ↦ by
    change P _ 3 = _
    simp [P, parallelize_nonBijCounterexample]
  have hN1_4 : ∀ y : N₁.carrier → Fin 3, N₁.net y ⟨4, hmem4_1⟩ = y ⟨3, hmem3_1⟩ := fun y ↦ by
    change P _ 4 = _
    simp [P, parallelize_nonBijCounterexample, u2]
    rfl
  -- Step 2: `mergeDelete 3 0 (fun _ ↦ 0)` (since `0` has 2 in-neighbors `{1, 4}` and `f₃ ≡ 0`).
  let v3 : N₁.carrier := ⟨3, hmem3_1⟩
  let v0 : N₁.carrier := ⟨0, hmem0_1⟩
  have h30 : v3 ≠ v0 := by intro h; have := congrArg Subtype.val h; simp [v3, v0] at this
  have hmult0_1 : HasMultipleInNeighbors N₁.net v0 := by
    refine ⟨⟨1, hmem1_1⟩, ⟨4, hmem4_1⟩,
      fun h ↦ by have h' : (1 : Fin 5) = 4 := congrArg Subtype.val h; exact absurd h' (by decide),
      ?_, ?_⟩
    · rw [influences_iff_exists_update]
      refine ⟨fun _ ↦ 0, 1, ?_⟩
      change N₁.net _ ⟨0, hmem0_1⟩ ≠ N₁.net _ ⟨0, hmem0_1⟩
      rw [hN1_0, hN1_0]; simp
    · rw [influences_iff_exists_update]
      refine ⟨fun _ ↦ 0, 1, ?_⟩
      change N₁.net _ ⟨0, hmem0_1⟩ ≠ N₁.net _ ⟨0, hmem0_1⟩
      rw [hN1_0, hN1_0]; simp
  have hstep2 : AlgoTCRedStep N₁ (N₁.mergeDeleteStep v3 v0 (fun _ ↦ 0) h30) :=
    AlgoTCRedStep.mergeDelete v3 v0 (fun _ ↦ 0) h30 hN1_3 (Or.inr hmult0_1)
  let N₂ := N₁.mergeDeleteStep v3 v0 (fun _ ↦ 0) h30
  have hmem0_2 : (0 : Fin 5) ∈ N₂.carrier := by simp [N₂, N₁, N₀, u2, v3]
  have hmem1_2 : (1 : Fin 5) ∈ N₂.carrier := by simp [N₂, N₁, N₀, u2, v3]
  have hmem4_2 : (4 : Fin 5) ∈ N₂.carrier := by simp [N₂, N₁, N₀, u2, v3]
  have hN2_0 : ∀ y : N₂.carrier → Fin 3, N₂.net y ⟨0, hmem0_2⟩ = y ⟨1, hmem1_2⟩ + y ⟨4, hmem4_2⟩ :=
    fun y ↦ by
      change N₁.net (SubNetwork.liftMerge v3 v0 (fun _ ↦ 0) h30 y) ⟨0, hmem0_1⟩ = _
      rw [hN1_0,
        SubNetwork.liftMerge_of_ne (fun _ ↦ 0) h30 y (by decide : (1 : Fin 5) ≠ 3),
        SubNetwork.liftMerge_of_ne (fun _ ↦ 0) h30 y (by decide : (4 : Fin 5) ≠ 3)]
      rfl
  have hN2_1 : ∀ y : N₂.carrier → Fin 3, N₂.net y ⟨1, hmem1_2⟩ = y ⟨0, hmem0_2⟩ := fun y ↦ by
    change N₁.net (SubNetwork.liftMerge v3 v0 (fun _ ↦ 0) h30 y) ⟨1, hmem1_1⟩ = _
    rw [hN1_1, SubNetwork.liftMerge_of_ne (fun _ ↦ 0) h30 y (by decide : (0 : Fin 5) ≠ 3)]
    rfl
  have hN2_4 : ∀ y : N₂.carrier → Fin 3, N₂.net y ⟨4, hmem4_2⟩ = 0 := fun y ↦ by
    change N₁.net (SubNetwork.liftMerge v3 v0 (fun _ ↦ 0) h30 y) ⟨4, hmem4_1⟩ = _
    rw [hN1_4, SubNetwork.liftMerge_self (fun _ ↦ 0) h30 y (rfl : (3 : Fin 5) = 3)]
  -- Step 3: `mergeDelete 4 0 (fun _ ↦ 0)` (`0` still has in-neighbors `{1, 4}` and `f₄ ≡ 0`).
  let w4 : N₂.carrier := ⟨4, hmem4_2⟩
  let w0 : N₂.carrier := ⟨0, hmem0_2⟩
  have h40 : w4 ≠ w0 := by intro h; have := congrArg Subtype.val h; simp [w4, w0] at this
  have hmult0_2 : HasMultipleInNeighbors N₂.net w0 := by
    refine ⟨⟨1, hmem1_2⟩, ⟨4, hmem4_2⟩,
      fun h ↦ by have h' : (1 : Fin 5) = 4 := congrArg Subtype.val h; exact absurd h' (by decide),
      ?_, ?_⟩
    · rw [influences_iff_exists_update]
      refine ⟨fun _ ↦ 0, 1, ?_⟩
      change N₂.net _ ⟨0, hmem0_2⟩ ≠ N₂.net _ ⟨0, hmem0_2⟩
      rw [hN2_0, hN2_0]; simp
    · rw [influences_iff_exists_update]
      refine ⟨fun _ ↦ 0, 1, ?_⟩
      change N₂.net _ ⟨0, hmem0_2⟩ ≠ N₂.net _ ⟨0, hmem0_2⟩
      rw [hN2_0, hN2_0]; simp
  have hstep3 : AlgoTCRedStep N₂ (N₂.mergeDeleteStep w4 w0 (fun _ ↦ 0) h40) :=
    AlgoTCRedStep.mergeDelete w4 w0 (fun _ ↦ 0) h40 hN2_4 (Or.inr hmult0_2)
  let N₃ := N₂.mergeDeleteStep w4 w0 (fun _ ↦ 0) h40
  have hcar3 : N₃.carrier = {0, 1} := by
    ext i
    fin_cases i <;> simp [N₃, N₂, N₁, N₀, u2, v3, w4]
  have hmem0_3 : (0 : Fin 5) ∈ N₃.carrier := by rw [hcar3]; simp
  have hmem1_3 : (1 : Fin 5) ∈ N₃.carrier := by rw [hcar3]; simp
  have hN3_0 : ∀ y : N₃.carrier → Fin 3, N₃.net y ⟨0, hmem0_3⟩ = y ⟨1, hmem1_3⟩ := fun y ↦ by
    change N₂.net (SubNetwork.liftMerge w4 w0 (fun _ ↦ 0) h40 y) ⟨0, hmem0_2⟩ = _
    rw [hN2_0,
      SubNetwork.liftMerge_of_ne (fun _ ↦ 0) h40 y (by decide : (1 : Fin 5) ≠ 4),
      SubNetwork.liftMerge_self (fun _ ↦ 0) h40 y (rfl : (4 : Fin 5) = 4)]
    exact Fin.add_zero (y ⟨1, hmem1_3⟩)
  have hN3_1 : ∀ y : N₃.carrier → Fin 3, N₃.net y ⟨1, hmem1_3⟩ = y ⟨0, hmem0_3⟩ := fun y ↦ by
    change N₂.net (SubNetwork.liftMerge w4 w0 (fun _ ↦ 0) h40 y) ⟨1, hmem1_2⟩ = _
    rw [hN2_1, SubNetwork.liftMerge_of_ne (fun _ ↦ 0) h40 y (by decide : (0 : Fin 5) ≠ 4)]
    rfl
  have hnf3 : IsAlgoTCNormalForm N₃ := by
    rw [isAlgoTCNormalForm_iff]
    intro _ hstep
    cases hstep with
    | delete u b₀ hno =>
      have hu : u.val ∈ ({0, 1} : Finset (Fin 5)) := hcar3 ▸ u.property
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu0 | hu1
      · have hueq : u = ⟨0, hmem0_3⟩ := Subtype.ext hu0
        subst hueq
        apply hno ⟨1, hmem1_3⟩
        rw [influences_iff_exists_update]
        refine ⟨fun _ ↦ 0, 1, ?_⟩
        rw [hN3_1, hN3_1]; simp
      · have hueq : u = ⟨1, hmem1_3⟩ := Subtype.ext hu1
        subst hueq
        apply hno ⟨0, hmem0_3⟩
        rw [influences_iff_exists_update]
        refine ⟨fun _ ↦ 0, 1, ?_⟩
        rw [hN3_0, hN3_0]; simp
    | mergeDelete u v g huv _ hmult =>
      have hnot_mult : ∀ w : N₃.carrier, ¬ HasMultipleInNeighbors N₃.net w := by
        intro w ⟨z₁, z₂, hz12, h1, h2⟩
        have hw : w.val ∈ ({0, 1} : Finset (Fin 5)) := hcar3 ▸ w.property
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        have hnc : ∃ a₁ a₂ : Fin 3, a₁ ≠ a₂ := ⟨0, 1, by decide⟩
        rcases hw with hw0 | hw1
        · have hweq : w = ⟨0, hmem0_3⟩ := Subtype.ext hw0
          subst hweq
          have hfn : (fun y ↦ N₃.net y ⟨0, hmem0_3⟩) = fun y ↦ id (y ⟨1, hmem1_3⟩) :=
            funext hN3_0
          rw [influences_iff_dependsOnCoord, hfn] at h1 h2
          exact hz12 (((dependsOnCoord_comp_eval hnc z₁ ⟨1, hmem1_3⟩).mp h1).trans
            ((dependsOnCoord_comp_eval hnc z₂ ⟨1, hmem1_3⟩).mp h2).symm)
        · have hweq : w = ⟨1, hmem1_3⟩ := Subtype.ext hw1
          subst hweq
          have hfn : (fun y ↦ N₃.net y ⟨1, hmem1_3⟩) = fun y ↦ id (y ⟨0, hmem0_3⟩) :=
            funext hN3_1
          rw [influences_iff_dependsOnCoord, hfn] at h1 h2
          exact hz12 (((dependsOnCoord_comp_eval hnc z₁ ⟨0, hmem0_3⟩).mp h1).trans
            ((dependsOnCoord_comp_eval hnc z₂ ⟨0, hmem0_3⟩).mp h2).symm)
      rcases hmult with hu | hv
      · exact hnot_mult u hu
      · exact hnot_mult v hv
  refine ⟨rfl, hsurj, hbare, hlt,
    N₃, ?_, hnf3, by rw [hcar3]; decide⟩
  exact algoTCRedReach_tail
    (algoTCRedReach_tail (algoTCRedReach_tail (algoTCRedReach_refl N₀) hstep1) hstep2) hstep3

end Papers.arxiv_2304_13550

end
