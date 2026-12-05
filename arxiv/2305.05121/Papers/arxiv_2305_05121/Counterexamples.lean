module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Bhalla, "Memory-Efficient Solutions
   to Large-Graph MST Problems", arXiv:2305.05121, https://arxiv.org/abs/2305.05121. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05121.Algorithm
import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Non-Vacuity Witnesses for Algorithm 1 (`arXiv:2305.05121`)

This module proves formal standard-Lean-axioms counterexamples to two deterministic claims about
Algorithm 1 (`Bloom MST`) in Arjun Bhalla, *"Memory-Efficient Solutions to Large-Graph MST
Problems"* (`arXiv:2305.05121`), alongside an intended-domain non-vacuity witness:

## Main results

- `bloomMST_cost_gt_mst_counterexample`: refutes the claim (`main.tex:876, 1106`) that
  `Bloom MST` always returns cost at most the true MST cost when edge weights are non-negative,
  via connected `K₃` with strictly positive weights `(1, 1, 10)` and a genuine `m = 2, k = 1`
  Bloom filter (yielding cost `10 > 2 = true MST cost`).
- `bloomMST_cost_gap_unbounded`: strengthens the refutation to arbitrarily large additive gap `C`
  on a 4-vertex cycle (`Fin 4`) where the starting vertex `0` has its own dedicated Bloom bucket
  and only non-root vertices `1` and `2` collide.
- `bloomMSTLiteral_revisits_start_counterexample`: documents that the literal pseudocode of
  Algorithm 1 (`main.tex:886–894`, omitting initial `B.add(s)`) revisits the starting node `0`
  and doubles the cost (`2 > 1`) on `K₂` even with an exact, false-positive-free hash table.
- `bloomMST_nonvacuity_witness`: unconditional non-degenerate witness showing the hypotheses of
  `bloomMST_isMST_of_no_falsePositives` and `bloomMST_cost_eq_edgeWeightSum` hold simultaneously
  on `K₃` with strictly positive weights.
-/

public section

namespace Papers.arxiv_2305_05121

/-! ### Triangle Counterexample (`Fin 3`, `K₃`) -/

private def triangleGraph : SimpleGraph (Fin 3) := ⊤

private instance instDecidableRelTriangle : DecidableRel triangleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v))

private def triangleWeight : Sym2 (Fin 3) → ℕ :=
  Sym2.lift ⟨fun u v =>
    if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 10 else 1,
    fun u v => by
      dsimp only
      by_cases h : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      · have h' : (v = 0 ∧ u = 2) ∨ (v = 2 ∧ u = 0) := by tauto
        simp [h, h']
      · have h' : ¬ ((v = 0 ∧ u = 2) ∨ (v = 2 ∧ u = 0)) := by tauto
        simp [h, h']⟩

private def triangleHash : Fin 1 → Fin 3 → Fin 2 :=
  fun _ v => if v = 2 then 1 else 0

private def triangleMST : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}

private theorem triangleGraph_connected : triangleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_cases h : u = v
  · exact h ▸ SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable h

private theorem triangleMST_edgeSet :
    triangleMST.edgeSet = ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, triangleMST, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide

private theorem triangleMST_weight_eq : edgeWeightSum triangleMST triangleWeight = 2 := by
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset]
  have hedge : triangleMST.edgeFinset = {s(0, 1), s(1, 2)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, triangleMST_edgeSet, Finset.mem_coe]
  rw [hedge, Finset.sum_pair (by decide)]
  decide

private theorem triangleMST_isMST :
    IsMinimumSpanningTree triangleGraph triangleWeight triangleMST := by
  classical
  have hedge : triangleMST.edgeFinset = {s(0, 1), s(1, 2)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, triangleMST_edgeSet, Finset.mem_coe]
  have htree : triangleMST.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · refine SimpleGraph.Connected.mk ?_
      have h01 : triangleMST.Adj 0 1 := by simp [triangleMST, SimpleGraph.fromEdgeSet_adj]
      have h12 : triangleMST.Adj 1 2 := by simp [triangleMST, SimpleGraph.fromEdgeSet_adj]
      intro u v
      fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.symm.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact h12.reachable
      · exact h12.symm.reachable.trans h01.symm.reachable
      · exact h12.symm.reachable
      · exact SimpleGraph.Reachable.refl _
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge]
      decide
  have hle : triangleMST ≤ triangleGraph := by
    intro u v huv
    rw [triangleMST, SimpleGraph.fromEdgeSet_adj] at huv
    exact huv.2
  refine ⟨⟨hle, htree⟩, fun T' hT' => ?_⟩
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
    hedge, Finset.sum_pair (by decide)]
  have hsum2 : triangleWeight s(0, 1) + triangleWeight s(1, 2) = 2 := by decide
  rw [hsum2]
  have hcard : T'.edgeFinset.card = 2 := by
    have := hT'.2.card_edgeFinset
    simp only [Fintype.card_fin] at this
    omega
  have hge1 : ∀ e ∈ T'.edgeFinset, 1 ≤ triangleWeight e := by
    intro e _
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> decide
  calc
    2 = ∑ _e ∈ T'.edgeFinset, 1 := by simp [hcard]
    _ ≤ ∑ e ∈ T'.edgeFinset, triangleWeight e := Finset.sum_le_sum hge1

private theorem triangle_init_pq :
    (bloomMSTInit (W := ℕ) triangleGraph triangleHash 0).pq = {(0, 1), (0, 2)} := by
  ext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private theorem triangle_step2_pq :
    let bf2 := ((BloomFilter.empty 2).add triangleHash 0).add triangleHash 2
    ({(0, 2)} : Finset (Fin 3 × Fin 3)).erase (0, 2) ∪
      ((triangleGraph.neighborFinset 2).filter (fun t => !bf2.contains triangleHash t)).image
        (fun t => (2, t)) = ∅ := by
  ext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- **Refutation of the claimed universal cost upper bound (`main.tex:876, 1106`)**:
There exist a connected simple graph `G` on `Fin 3`, strictly positive edge weights `w`, a true
MST `T` of `(G, w)`, and a genuine Bloom filter (`m = 2, k = 1`) such that Algorithm 1 (`bloomMST`,
with `B.add(s)` initialized) produces an acyclic subgraph with no duplicate vertices whose cost
strictly exceeds the true MST cost (`10 > 2`). -/
theorem bloomMST_cost_gt_mst_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (w : Sym2 (Fin 3) → ℕ)
      (T : SimpleGraph (Fin 3)) (hashes : Fin 1 → Fin 3 → Fin 2) (s : Fin 3),
      G.Connected ∧
      (∀ e ∈ G.edgeSet, 0 < w e) ∧
      IsMinimumSpanningTree G w T ∧
      (bloomMST G w hashes s).selectedGraph.IsAcyclic ∧
      edgeWeightSum T w < (bloomMST G w hashes s).cost := by
  refine ⟨triangleGraph, instDecidableRelTriangle, triangleWeight, triangleMST, triangleHash, 0,
    triangleGraph_connected, ?_, triangleMST_isMST, bloomMST_isAcyclic _ _ _ _, ?_⟩
  · intro e _
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> decide
  · have hcost_bloom : (bloomMST triangleGraph triangleWeight triangleHash 0).cost = 10 := by
      set st0 := bloomMSTInit (W := ℕ) triangleGraph triangleHash 0
      have hpq0 : st0.pq = {(0, 1), (0, 2)} := triangle_init_pq
      have hne0 : st0.pq.Nonempty := by rw [hpq0]; simp
      have hpick0 : pickMinEdge triangleWeight st0.pq hne0 = (0, 1) := by
        have hmem : pickMinEdge triangleWeight st0.pq hne0 ∈ ({(0, 1), (0, 2)} : Finset _) :=
          hpq0 ▸ pickMinEdge_mem triangleWeight st0.pq hne0
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · have hle := pickMinEdge_weight_le triangleWeight st0.pq hne0 (q := (0, 1))
            (by rw [hpq0]; simp)
          rw [Finset.mem_singleton.mp h] at hle
          exact absurd hle (by decide)
      have hcont0 : st0.bf.contains triangleHash 1 = true :=
        show ((BloomFilter.empty 2).add triangleHash 0).contains triangleHash 1 = true by decide
      set st1 := bloomMSTStep triangleGraph triangleWeight triangleHash st0 hne0
      have hst1_eq := bloomMSTStep_eq_reject triangleGraph triangleWeight triangleHash hne0
        hpick0 hcont0
      have hst1_pq : st1.pq = {(0, 2)} := by
        rw [show st1 = _ from hst1_eq]; dsimp only; rw [hpq0]; decide
      have hst1_bf : st1.bf = (BloomFilter.empty 2).add triangleHash 0 := by
        rw [show st1 = _ from hst1_eq]; rfl
      have hst1_cost : st1.cost = 0 := by
        rw [show st1 = _ from hst1_eq]; rfl
      have hne1 : st1.pq.Nonempty := by rw [hst1_pq]; simp
      have hpick1 : pickMinEdge triangleWeight st1.pq hne1 = (0, 2) :=
        Finset.mem_singleton.mp (hst1_pq ▸ pickMinEdge_mem triangleWeight st1.pq hne1)
      have hcont1 : st1.bf.contains triangleHash 2 = false := by
        rw [hst1_bf]
        exact show ((BloomFilter.empty 2).add triangleHash 0).contains triangleHash 2 = false by
          decide
      set st2 := bloomMSTStep triangleGraph triangleWeight triangleHash st1 hne1
      have hst2_eq := bloomMSTStep_eq_accept triangleGraph triangleWeight triangleHash hne1
        hpick1 hcont1
      have hst2_pq : st2.pq = ∅ := by
        rw [show st2 = _ from hst2_eq]; dsimp only; rw [hst1_pq, hst1_bf]; exact triangle_step2_pq
      have hst2_cost : st2.cost = 10 := by
        rw [show st2 = _ from hst2_eq]; dsimp only; rw [hst1_cost]; decide
      have hfinal : bloomMST triangleGraph triangleWeight triangleHash 0 = st2 := by
        rw [bloomMST_eq_loop, bloomMSTLoop_of_nonempty _ _ _ hne0,
          bloomMSTLoop_of_nonempty _ _ _ hne1,
          bloomMSTLoop_of_not_nonempty _ _ _ (by rw [hst2_pq]; simp)]
      rw [hfinal, hst2_cost]
    rw [triangleMST_weight_eq, hcost_bloom]
    omega

/-! ### Unbounded Overshoot Counterexample (`Fin 4`, non-root collision) -/

private def cycle4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(0, 3)}

private instance instDecidableRelCycle4 : DecidableRel cycle4Graph.Adj := fun u v => by
  unfold cycle4Graph
  rw [SimpleGraph.fromEdgeSet_adj]
  infer_instance

private def cycle4MST : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}

private def cycle4Hash : Fin 1 → Fin 4 → Fin 3 := fun _ v =>
  match v with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private def cycle4Weight (M : ℕ) : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun u v => if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then M else 1,
    fun u v => by
      dsimp only
      by_cases h : (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
      · have h' : (v = 0 ∧ u = 3) ∨ (v = 3 ∧ u = 0) := by tauto
        simp [h, h']
      · have h' : ¬ ((v = 0 ∧ u = 3) ∨ (v = 3 ∧ u = 0)) := by tauto
        simp [h, h']⟩

private theorem cycle4MST_edgeSet :
    cycle4MST.edgeSet = ({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, cycle4MST, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide

private theorem cycle4MST_isTree : cycle4MST.IsTree := by
  classical
  have hedge : cycle4MST.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, cycle4MST_edgeSet, Finset.mem_coe]
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · refine SimpleGraph.Connected.mk ?_
    have h01 : cycle4MST.Adj 0 1 := by simp [cycle4MST, SimpleGraph.fromEdgeSet_adj]
    have h12 : cycle4MST.Adj 1 2 := by simp [cycle4MST, SimpleGraph.fromEdgeSet_adj]
    have h23 : cycle4MST.Adj 2 3 := by simp [cycle4MST, SimpleGraph.fromEdgeSet_adj]
    intro u v
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h12.reachable.trans h23.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h23.reachable
    · exact h23.symm.reachable.trans (h12.symm.reachable.trans h01.symm.reachable)
    · exact h23.symm.reachable.trans h12.symm.reachable
    · exact h23.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge]
    decide

private theorem cycle4MST_le : cycle4MST ≤ cycle4Graph := by
  intro u v huv
  rw [cycle4MST, SimpleGraph.fromEdgeSet_adj] at huv
  rw [cycle4Graph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, huv.2⟩
  rcases huv.1 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private theorem cycle4_init_pq :
    (bloomMSTInit (W := ℕ) cycle4Graph cycle4Hash 0).pq = {(0, 1), (0, 3)} := by
  ext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private theorem cycle4_step1_pq :
    let bf1 := ((BloomFilter.empty 3).add cycle4Hash 0).add cycle4Hash 1
    ({(0, 1), (0, 3)} : Finset (Fin 4 × Fin 4)).erase (0, 1) ∪
      ((cycle4Graph.neighborFinset 1).filter (fun t => !bf1.contains cycle4Hash t)).image
        (fun t => (1, t)) = {(0, 3)} := by
  ext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private theorem cycle4_step2_pq :
    let bf2 := (((BloomFilter.empty 3).add cycle4Hash 0).add cycle4Hash 1).add cycle4Hash 3
    ({(0, 3)} : Finset (Fin 4 × Fin 4)).erase (0, 3) ∪
      ((cycle4Graph.neighborFinset 3).filter (fun t => !bf2.contains cycle4Hash t)).image
        (fun t => (3, t)) = ∅ := by
  ext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- **Unbounded cost overshoot (`main.tex:876, 1106`)**: for any additive gap `C : ℕ`, there is a
connected weighted graph on `Fin 4` with strictly positive weights and a Bloom filter (`m = 3,
k = 1`, where the starting vertex `0` has its own dedicated bucket and only non-root vertices `1`
and `2` collide) whose `bloomMST` cost exceeds the true MST cost by more than `C`. -/
theorem bloomMST_cost_gap_unbounded (C : ℕ) :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (w : Sym2 (Fin 4) → ℕ)
      (T : SimpleGraph (Fin 4)) (hashes : Fin 1 → Fin 4 → Fin 3) (s : Fin 4),
      G.Connected ∧
      (∀ e ∈ G.edgeSet, 0 < w e) ∧
      IsMinimumSpanningTree G w T ∧
      edgeWeightSum T w + C < (bloomMST G w hashes s).cost := by
  let M : ℕ := C + 4
  let w := cycle4Weight M
  have hsum_T : edgeWeightSum cycle4MST w = 3 := by
    classical
    have hedge : cycle4MST.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, cycle4MST_edgeSet, Finset.mem_coe]
    rw [edgeWeightSum_eq_sum_edgeFinset, hedge,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hw01 : w s(0, 1) = 1 := by simp [w, cycle4Weight]
    have hw12 : w s(1, 2) = 1 := by simp [w, cycle4Weight]
    have hw23 : w s(2, 3) = 1 := by simp [w, cycle4Weight]
    omega
  have hT_MST : IsMinimumSpanningTree cycle4Graph w cycle4MST := by
    classical
    refine ⟨⟨cycle4MST_le, cycle4MST_isTree⟩, fun T' hT' => ?_⟩
    change edgeWeightSum cycle4MST w ≤ edgeWeightSum T' w
    rw [hsum_T, edgeWeightSum_eq_sum_edgeFinset]
    have hcard : T'.edgeFinset.card = 3 := by
      have := hT'.2.card_edgeFinset
      simp only [Fintype.card_fin] at this
      omega
    have hge1 : ∀ e ∈ T'.edgeFinset, 1 ≤ w e := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        simp only [w, cycle4Weight, Sym2.lift_mk]
        split_ifs
        · omega
        · exact le_rfl
    calc
      3 = ∑ _e ∈ T'.edgeFinset, 1 := by simp [hcard]
      _ ≤ ∑ e ∈ T'.edgeFinset, w e := Finset.sum_le_sum hge1
  have hcost_bloom : (bloomMST cycle4Graph w cycle4Hash 0).cost = 1 + M := by
    set st0 := bloomMSTInit (W := ℕ) cycle4Graph cycle4Hash 0
    have hpq0 : st0.pq = {(0, 1), (0, 3)} := cycle4_init_pq
    have hne0 : st0.pq.Nonempty := by rw [hpq0]; simp
    have hpick0 : pickMinEdge w st0.pq hne0 = (0, 1) := by
      have hmem : pickMinEdge w st0.pq hne0 ∈ ({(0, 1), (0, 3)} : Finset _) :=
        hpq0 ▸ pickMinEdge_mem w st0.pq hne0
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h
      · have hle := pickMinEdge_weight_le w st0.pq hne0 (q := (0, 1)) (by rw [hpq0]; simp)
        rw [Finset.mem_singleton.mp h] at hle
        have hw03 : w s(0, 3) = M := by simp [w, cycle4Weight]
        have hw01 : w s(0, 1) = 1 := by simp [w, cycle4Weight]
        rw [hw03, hw01] at hle
        omega
    have hcont0 : st0.bf.contains cycle4Hash 1 = false :=
      show ((BloomFilter.empty 3).add cycle4Hash 0).contains cycle4Hash 1 = false by decide
    set st1 := bloomMSTStep cycle4Graph w cycle4Hash st0 hne0
    have hst1_eq := bloomMSTStep_eq_accept cycle4Graph w cycle4Hash hne0 hpick0 hcont0
    have hst1_bf : st1.bf = ((BloomFilter.empty 3).add cycle4Hash 0).add cycle4Hash 1 := by
      rw [show st1 = _ from hst1_eq]; rfl
    have hst1_pq : st1.pq = {(0, 3)} := by
      rw [show st1 = _ from hst1_eq]; dsimp only; rw [hpq0]; exact cycle4_step1_pq
    have hst1_cost : st1.cost = 1 := by
      rw [show st1 = _ from hst1_eq]; dsimp only; rw [bloomMSTInit_cost]; simp [w, cycle4Weight]
    have hne1 : st1.pq.Nonempty := by rw [hst1_pq]; simp
    have hpick1 : pickMinEdge w st1.pq hne1 = (0, 3) :=
      Finset.mem_singleton.mp (hst1_pq ▸ pickMinEdge_mem w st1.pq hne1)
    have hcont1 : st1.bf.contains cycle4Hash 3 = false := by
      rw [hst1_bf]
      exact show (((BloomFilter.empty 3).add cycle4Hash 0).add cycle4Hash 1).contains
        cycle4Hash 3 = false by decide
    set st2 := bloomMSTStep cycle4Graph w cycle4Hash st1 hne1
    have hst2_eq := bloomMSTStep_eq_accept cycle4Graph w cycle4Hash hne1 hpick1 hcont1
    have hst2_pq : st2.pq = ∅ := by
      rw [show st2 = _ from hst2_eq]; dsimp only; rw [hst1_pq, hst1_bf]; exact cycle4_step2_pq
    have hst2_cost : st2.cost = 1 + M := by
      rw [show st2 = _ from hst2_eq]; dsimp only; rw [hst1_cost]; simp [w, cycle4Weight]
    have hfinal : bloomMST cycle4Graph w cycle4Hash 0 = st2 := by
      rw [bloomMST_eq_loop, bloomMSTLoop_of_nonempty _ _ _ hne0,
        bloomMSTLoop_of_nonempty _ _ _ hne1,
        bloomMSTLoop_of_not_nonempty _ _ _ (by rw [hst2_pq]; simp)]
    rw [hfinal, hst2_cost]
  refine ⟨cycle4Graph, instDecidableRelCycle4, w, cycle4MST, cycle4Hash, 0,
    cycle4MST_isTree.connected.mono cycle4MST_le, ?_, hT_MST, ?_⟩
  · intro e _
    induction e using Sym2.ind with
    | _ a b =>
      simp only [w, cycle4Weight, Sym2.lift_mk]
      split_ifs <;> omega
  · rw [hsum_T, hcost_bloom]
    omega

/-! ### Literal Pseudocode Initialization Counterexample (`Fin 2`, `K₂`) -/

private theorem k2_init_pq :
    (bloomMSTLiteralInit (W := ℕ) (⊤ : SimpleGraph (Fin 2)) (m := 2) 0).pq = {(0, 1)} := by
  ext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private theorem k2_step1_pq :
    let h : Fin 1 → Fin 2 → Fin 2 := fun _ v => v
    let bf1 := (BloomFilter.empty 2).add h 1
    ({(0, 1)} : Finset (Fin 2 × Fin 2)).erase (0, 1) ∪
      (((⊤ : SimpleGraph (Fin 2)).neighborFinset 1).filter (fun t => !bf1.contains h t)).image
        (fun t => (1, t)) = {(1, 0)} := by
  ext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private theorem k2_step2_pq :
    let h : Fin 1 → Fin 2 → Fin 2 := fun _ v => v
    let bf2 := ((BloomFilter.empty 2).add h 1).add h 0
    ({(1, 0)} : Finset (Fin 2 × Fin 2)).erase (1, 0) ∪
      (((⊤ : SimpleGraph (Fin 2)).neighborFinset 0).filter (fun t => !bf2.contains h t)).image
        (fun t => (0, t)) = ∅ := by
  ext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- **Pseudocode initialization note (`main.tex:886–894`)**: in the literal pseudocode of
Algorithm 1 (`bloomMSTLiteral`), the starting node `s` is not added to `B` before entering the
`while` loop; even on the 2-vertex complete graph `K₂` with unit weight and an exact
(false-positive-free) hash set, `bloomMSTLiteral` revisits the starting node `0` and accumulates
cost `2 > 1 = MST cost`. -/
theorem bloomMSTLiteral_revisits_start_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Sym2 (Fin 2) → ℕ := fun _ => 1
    let hashes : Fin 1 → Fin 2 → Fin 2 := fun _ v => v
    G.Connected ∧
    NoFalsePositives hashes ∧
    IsMinimumSpanningTree G w G ∧
    (bloomMSTLiteral G w hashes 0).cost = 2 ∧
    edgeWeightSum G w < (bloomMSTLiteral G w hashes 0).cost := by
  let G : SimpleGraph (Fin 2) := ⊤
  let w : Sym2 (Fin 2) → ℕ := fun _ => 1
  let hashes : Fin 1 → Fin 2 → Fin 2 := fun _ v => v
  have hG_edgeFinset : G.edgeFinset = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [G, SimpleGraph.top_adj, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  have hG_tree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.Connected.mk (fun u v => ?_), ?_⟩
    · by_cases h : u = v
      · exact h ▸ SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable h
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        hG_edgeFinset]
      decide
  have hG_MST : IsMinimumSpanningTree G w G := by
    classical
    refine ⟨⟨le_rfl, hG_tree⟩, fun T' hT' => ?_⟩
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have h1 := hG_tree.card_edgeFinset
    have h2 := hT'.2.card_edgeFinset
    simp only [w, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hsum_G : edgeWeightSum G w = 1 := by
    rw [edgeWeightSum_eq_sum_edgeFinset, hG_edgeFinset, Finset.sum_singleton]
  have hcost_lit : (bloomMSTLiteral G w hashes 0).cost = 2 := by
    set st0 := bloomMSTLiteralInit (W := ℕ) G (m := 2) 0
    have hpq0 : st0.pq = {(0, 1)} := k2_init_pq
    have hne0 : st0.pq.Nonempty := by rw [hpq0]; simp
    have hpick0 : pickMinEdge w st0.pq hne0 = (0, 1) :=
      Finset.mem_singleton.mp (hpq0 ▸ pickMinEdge_mem w st0.pq hne0)
    have hcont0 : st0.bf.contains hashes 1 = false :=
      show (BloomFilter.empty 2).contains (fun (_ : Fin 1) (v : Fin 2) => v) 1 = false by decide
    set st1 := bloomMSTStep G w hashes st0 hne0
    have hst1_eq := bloomMSTStep_eq_accept G w hashes hne0 hpick0 hcont0
    have hst1_bf : st1.bf = (BloomFilter.empty 2).add hashes 1 := by
      rw [show st1 = _ from hst1_eq]; rfl
    have hst1_pq : st1.pq = {(1, 0)} := by
      rw [show st1 = _ from hst1_eq]; dsimp only; rw [hpq0]; exact k2_step1_pq
    have hst1_cost : st1.cost = 1 := by
      rw [show st1 = _ from hst1_eq]; rfl
    have hne1 : st1.pq.Nonempty := by rw [hst1_pq]; simp
    have hpick1 : pickMinEdge w st1.pq hne1 = (1, 0) :=
      Finset.mem_singleton.mp (hst1_pq ▸ pickMinEdge_mem w st1.pq hne1)
    have hcont1 : st1.bf.contains hashes 0 = false := by
      rw [hst1_bf]
      exact show ((BloomFilter.empty 2).add (fun (_ : Fin 1) (v : Fin 2) => v) 1).contains
        (fun (_ : Fin 1) (v : Fin 2) => v) 0 = false by decide
    set st2 := bloomMSTStep G w hashes st1 hne1
    have hst2_eq := bloomMSTStep_eq_accept G w hashes hne1 hpick1 hcont1
    have hst2_pq : st2.pq = ∅ := by
      rw [show st2 = _ from hst2_eq]; dsimp only; rw [hst1_pq, hst1_bf]; exact k2_step2_pq
    have hst2_cost : st2.cost = 2 := by
      rw [show st2 = _ from hst2_eq]; dsimp only; rw [hst1_cost]; rfl
    have hfinal : bloomMSTLiteral G w hashes 0 = st2 := by
      rw [bloomMSTLiteral_eq_loop, bloomMSTLoop_of_nonempty _ _ _ hne0,
        bloomMSTLoop_of_nonempty _ _ _ hne1,
        bloomMSTLoop_of_not_nonempty _ _ _ (by rw [hst2_pq]; simp)]
    rw [hfinal, hst2_cost]
  refine ⟨hG_tree.connected, noFalsePositives_of_injective_singleHash id Function.injective_id,
    hG_MST, hcost_lit, ?_⟩
  rw [hsum_G, hcost_lit]
  omega

/-! ### Joint Non-Vacuity Witness -/

/-- **Joint non-vacuity witness** on the intended domain (`K₃` with strictly positive weights and
an exact injective hash table `id`): simultaneously inhabits `bloomMST_isMST_of_no_falsePositives`
and `bloomMST_cost_eq_edgeWeightSum` with exact MST cost `2`. -/
theorem bloomMST_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (w : Sym2 (Fin 3) → ℕ)
      (hashes : Fin 1 → Fin 3 → Fin 3) (s : Fin 3),
      G.Connected ∧
      (∀ e ∈ G.edgeSet, 0 < w e) ∧
      NoFalsePositives hashes ∧
      IsMinimumSpanningTree G w (bloomMST G w hashes s).selectedGraph ∧
      (bloomMST G w hashes s).cost = 2 := by
  refine ⟨triangleGraph, instDecidableRelTriangle, triangleWeight, fun _ => id, 0,
    triangleGraph_connected, ?_, noFalsePositives_of_injective_singleHash id Function.injective_id,
    ?_, ?_⟩
  · intro e _
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> decide
  · exact bloomMST_isMST_of_injective_singleHash triangleGraph triangleGraph_connected
      triangleWeight Function.injective_id 0
  · have hMST := bloomMST_isMST_of_injective_singleHash triangleGraph triangleGraph_connected
      triangleWeight Function.injective_id 0
    rw [bloomMST_cost_eq_edgeWeightSum]
    have hle1 : edgeWeightSum (bloomMST triangleGraph triangleWeight (fun _ => id) 0).selectedGraph
        triangleWeight ≤ edgeWeightSum triangleMST triangleWeight :=
      hMST.2 triangleMST triangleMST_isMST.1
    have hle2 : edgeWeightSum triangleMST triangleWeight ≤
        edgeWeightSum (bloomMST triangleGraph triangleWeight (fun _ => id) 0).selectedGraph
          triangleWeight :=
      triangleMST_isMST.2 _ hMST.1
    have hsum := triangleMST_weight_eq
    omega

end Papers.arxiv_2305_05121
