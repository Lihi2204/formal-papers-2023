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

public import Papers.arxiv_2305_05121.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness, Operation Bounds, and Error Metrics for Algorithm 1 (`arXiv:2305.05121`)

This module proves the deterministic structural, acyclicity, optimality, operation-count, and
error-metric theorems for Algorithm 1 (`Bloom MST`, `main.tex:882–914`) in Arjun Bhalla,
*"Memory-Efficient Solutions to Large-Graph MST Problems"* (`arXiv:2305.05121`).

## Main results

- **Structural & no-duplicate invariants (`main.tex:876, 995`)**:
  - `bloomMST_isAcyclic`: the selected edge bit-array forms an acyclic subgraph (no duplicates).
  - `bloomMST_isTree_induce`: restricted to its accepted vertex set `S`, the output is a tree.
  - `bloomMST_card_selectedEdges_le`: `|T'| ≤ |T|` for every spanning tree `T` of `G`.
  - `bloomMST_cost_eq_edgeWeightSum`: accumulated cost equals `edgeWeightSum selectedGraph w`.
- **Operation counts (`main.tex:938`)**:
  - `bloomMST_pqPushes_le`, `bloomMST_pqPops_eq_pqPushes`, `bloomMST_pqPops_le`,
    `bloomMST_bloomQueries_le`, `bloomMST_bloomAdds_le`.
- **MST optimality & Prim exactness**:
  - `bloomMST_isMST_induce`: the output of `bloomMST` is an exact minimum spanning tree of the
    induced subgraph `G.induce S` on its accepted vertex set `S`.
  - `bloomMST_isMST_of_no_falsePositives` & `bloomMST_isMST_of_injective_singleHash`: without
    false positives, `bloomMST` recovers a true `IsMinimumSpanningTree G w`.
  - `bloomMST_cost_le_of_mst_induce_connected`: sharp sufficient condition under which
    `cost ≤ edgeWeightSum T w`.
- **Error metrics & weight-scale invariance (`main.tex:995`)**:
  - `edgeDensityError`, `mstErrorRate`, `mstErrorRate_nonneg`, `mstErrorRate_le_one`,
    `mstErrorRate_eq_zero_iff`, `edgeDensityError_nonneg`, `bloomMST_scale_invariant`.
-/

public section

namespace Papers.arxiv_2305_05121

/-! ### Helper Lemmas on `selectedGraph` and Induced Walks -/

private theorem selectedGraph_edgeSet_eq {V W : Type*} {m : ℕ} {G : SimpleGraph V}
    {st : BloomMSTState V W m} (hsub : ∀ e ∈ st.selectedEdges, e ∈ G.edgeSet) :
    st.selectedGraph.edgeSet = (st.selectedEdges : Set (Sym2 V)) := by
  ext e
  rw [BloomMSTState.selectedGraph_edgeSet]
  exact ⟨fun h => h.1, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (hsub e he)⟩⟩

private theorem selectedGraph_edgeFinset_eq {V W : Type*} {m : ℕ} {G : SimpleGraph V}
    {st : BloomMSTState V W m} [Fintype st.selectedGraph.edgeSet]
    (hsub : ∀ e ∈ st.selectedEdges, e ∈ G.edgeSet) :
    st.selectedGraph.edgeFinset = st.selectedEdges := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, selectedGraph_edgeSet_eq hsub, Finset.mem_coe]

private theorem walk_map_induce_eq {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (p : G.Walk u v) (hS : ∀ x ∈ p.support, x ∈ S) :
    (p.induce S hS).map (SimpleGraph.Embedding.induce S).toHom = p := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    simp only [SimpleGraph.Walk.induce, SimpleGraph.Walk.map_cons]
    congr 1
    exact ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))

/-! ### Core Loop Invariants for Algorithm 1 (`bloomMST`) -/

section LoopInvariants

variable {V W : Type*} [Fintype V] [LinearOrder V]
  [AddCommMonoid W] [LinearOrder W] {m k : ℕ}

/-- Monotonicity of `bf` across a single `bloomMSTStep`. -/
private theorem bf_contains_mono_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m)
    (hne : st.pq.Nonempty) {x : V} (hx : st.bf.contains hashes x = true) :
    (bloomMSTStep G w hashes st hne).bf.contains hashes x = true := by
  cases hcont : st.bf.contains hashes (pickMinEdge w st.pq hne).2 with
  | true =>
    rw [bloomMSTStep_eq_reject G w hashes hne (Prod.mk.eta.symm) hcont]
    exact hx
  | false =>
    rw [bloomMSTStep_eq_accept G w hashes hne (Prod.mk.eta.symm) hcont]
    exact BloomFilter.contains_mono_add st.bf hashes _ hx

/-- Monotonicity of `visited` across a single `bloomMSTStep`. -/
private theorem visited_subset_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m)
    (hne : st.pq.Nonempty) :
    st.visited ⊆ (bloomMSTStep G w hashes st hne).visited := by
  cases hcont : st.bf.contains hashes (pickMinEdge w st.pq hne).2 with
  | true =>
    rw [bloomMSTStep_eq_reject G w hashes hne (Prod.mk.eta.symm) hcont]
  | false =>
    rw [bloomMSTStep_eq_accept G w hashes hne (Prod.mk.eta.symm) hcont]
    exact Finset.subset_insert _ _

/-- Any vertex accepted strictly later during `bloomMSTLoop` must currently test `false` in
`st.bf`. -/
private theorem bf_contains_eq_false_of_mem_loop_visited_not_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m) {b : V}
    (hb_fin : b ∈ (bloomMSTLoop G w hashes st).visited) (hb_not : b ∉ st.visited) :
    st.bf.contains hashes b = false := by
  induction h : bloomMSTMeasure hashes st using Nat.strong_induction_on generalizing st with
  | _ d ih =>
    by_cases hne : st.pq.Nonempty
    · rw [bloomMSTLoop_of_nonempty G w hashes hne] at hb_fin
      by_cases hb₁ : b ∈ (bloomMSTStep G w hashes st hne).visited
      · cases hcont : st.bf.contains hashes (pickMinEdge w st.pq hne).2 with
        | true =>
          rw [bloomMSTStep_eq_reject G w hashes hne (Prod.mk.eta.symm) hcont] at hb₁
          exact absurd hb₁ hb_not
        | false =>
          rw [bloomMSTStep_eq_accept G w hashes hne (Prod.mk.eta.symm) hcont] at hb₁
          rcases Finset.mem_insert.mp hb₁ with rfl | hb_old
          · exact hcont
          · exact absurd hb_old hb_not
      · have hbf₁ : (bloomMSTStep G w hashes st hne).bf.contains hashes b = false :=
          ih _ (h ▸ bloomMSTMeasure_step_lt G w hashes st hne) _ hb_fin hb₁ rfl
        cases hcur : st.bf.contains hashes b with
        | false => rfl
        | true =>
          have htrue := bf_contains_mono_step G w hashes st hne hcur
          rw [hbf₁] at htrue
          exact absurd htrue (by decide)
    · rw [bloomMSTLoop_of_not_nonempty G w hashes hne] at hb_fin
      exact absurd hb_fin hb_not

/-- Monotonicity of `visited` along `bloomMSTLoop`. -/
private theorem visited_subset_loop (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m) :
    st.visited ⊆ (bloomMSTLoop G w hashes st).visited := by
  induction h : bloomMSTMeasure hashes st using Nat.strong_induction_on generalizing st with
  | _ d ih =>
    by_cases hne : st.pq.Nonempty
    · rw [bloomMSTLoop_of_nonempty G w hashes hne]
      exact (visited_subset_step G w hashes st hne).trans
        (ih _ (h ▸ bloomMSTMeasure_step_lt G w hashes st hne) _ rfl)
    · rw [bloomMSTLoop_of_not_nonempty G w hashes hne]

omit [LinearOrder V] [LinearOrder W] in
/-- Main structural and operation-count loop invariant for `bloomMST`. -/
private structure BloomMSTInv (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) (st : BloomMSTState V W m) : Prop where
  root_mem : s ∈ st.visited
  bf_contains_visited : ∀ x ∈ st.visited, st.bf.contains hashes x = true
  selected_subset_graph : ∀ e ∈ st.selectedEdges, e ∈ G.edgeSet
  selected_endpoints_visited : ∀ u v, s(u, v) ∈ st.selectedEdges →
    u ∈ st.visited ∧ v ∈ st.visited
  reachable_from_root : ∀ x ∈ st.visited, st.selectedGraph.Reachable s x
  card_selected_add_one : st.selectedEdges.card + 1 = st.visited.card
  cost_eq_sum : st.cost = ∑ e ∈ st.selectedEdges, w e
  pq_mem_adj : ∀ p ∈ st.pq, G.Adj p.1 p.2 ∧ p.1 ∈ st.visited
  pq_complete : ∀ u ∈ st.visited, ∀ v, G.Adj u v → st.bf.contains hashes v = false →
    (u, v) ∈ st.pq
  pqPops_add_card : st.pqPops + st.pq.card = st.pqPushes
  pqPushes_le_deg : st.pqPushes ≤ ∑ v ∈ st.visited, G.degree v
  bloomQueries_le : st.bloomQueries ≤ st.pqPops + ∑ v ∈ st.visited, G.degree v
  bloomAdds_eq : st.bloomAdds = st.visited.card

omit [LinearOrder W] in
/-- `BloomMSTInv` holds for the Prim-initialized starting state `bloomMSTInit G hashes s`. -/
private theorem bloomMSTInv_init (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    BloomMSTInv G w hashes s (bloomMSTInit G hashes s) := by
  refine
    { root_mem := by simp only [bloomMSTInit_visited, Finset.mem_singleton]
      bf_contains_visited := ?_
      selected_subset_graph := by simp only [bloomMSTInit_selectedEdges, Finset.notMem_empty,
        false_implies, implies_true]
      selected_endpoints_visited := by simp only [bloomMSTInit_selectedEdges, Finset.notMem_empty,
        false_implies, implies_true]
      reachable_from_root := ?_
      card_selected_add_one := by simp only [bloomMSTInit_selectedEdges, Finset.card_empty,
        bloomMSTInit_visited, Finset.card_singleton]
      cost_eq_sum := by simp only [bloomMSTInit_cost, bloomMSTInit_selectedEdges, Finset.sum_empty]
      pq_mem_adj := ?_
      pq_complete := ?_
      pqPops_add_card := by simp only [bloomMSTInit_pqPops, bloomMSTInit_pq, bloomMSTInit_pqPushes,
        zero_add]
      pqPushes_le_deg := ?_
      bloomQueries_le := by simp only [bloomMSTInit_bloomQueries, bloomMSTInit_pqPops,
        bloomMSTInit_visited, zero_add, Finset.sum_singleton, Nat.zero_le]
      bloomAdds_eq := by simp only [bloomMSTInit_bloomAdds, bloomMSTInit_visited,
        Finset.card_singleton] }
  · intro x hx
    rw [bloomMSTInit_visited, Finset.mem_singleton] at hx
    rw [hx, bloomMSTInit_bf]
    exact BloomFilter.contains_add_self (BloomFilter.empty m) hashes s
  · intro x hx
    rw [bloomMSTInit_visited, Finset.mem_singleton] at hx
    rw [hx]
  · intro p hp
    simp only [bloomMSTInit_pq, bloomMSTInit_visited, Finset.mem_image,
      SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨n, hadj, rfl⟩
    exact ⟨hadj, rfl⟩
  · intro u hu v hadj _
    rw [bloomMSTInit_visited, Finset.mem_singleton] at hu
    rw [hu] at hadj ⊢
    simp only [bloomMSTInit_pq, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    exact ⟨v, hadj, rfl⟩
  · simp only [bloomMSTInit_pqPushes, bloomMSTInit_visited, Finset.sum_singleton]
    rw [← SimpleGraph.card_neighborFinset_eq_degree G s]
    exact Finset.card_image_le

/-- `BloomMSTInv` is preserved by every iteration `bloomMSTStep`. -/
private theorem bloomMSTInv_step (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) {st : BloomMSTState V W m}
    (hne : st.pq.Nonempty) (hinv : BloomMSTInv G w hashes s st) :
    BloomMSTInv G w hashes s (bloomMSTStep G w hashes st hne) := by
  rcases hp_eq : pickMinEdge w st.pq hne with ⟨u0, v0⟩
  have hp_mem : (u0, v0) ∈ st.pq := hp_eq ▸ pickMinEdge_mem w st.pq hne
  have hp_adj : G.Adj u0 v0 := (hinv.pq_mem_adj (u0, v0) hp_mem).1
  have hp_src : u0 ∈ st.visited := (hinv.pq_mem_adj (u0, v0) hp_mem).2
  have herase_card : (st.pq.erase (u0, v0)).card + 1 = st.pq.card :=
    Finset.card_erase_add_one hp_mem
  cases hcont : st.bf.contains hashes v0 with
  | true =>
    rw [bloomMSTStep_eq_reject G w hashes hne hp_eq hcont]
    refine
      { root_mem := hinv.root_mem
        bf_contains_visited := hinv.bf_contains_visited
        selected_subset_graph := hinv.selected_subset_graph
        selected_endpoints_visited := hinv.selected_endpoints_visited
        reachable_from_root := hinv.reachable_from_root
        card_selected_add_one := hinv.card_selected_add_one
        cost_eq_sum := hinv.cost_eq_sum
        pq_mem_adj := fun q hq => hinv.pq_mem_adj q (Finset.mem_of_mem_erase hq)
        pq_complete := ?_
        pqPops_add_card := ?_
        pqPushes_le_deg := hinv.pqPushes_le_deg
        bloomQueries_le := ?_
        bloomAdds_eq := hinv.bloomAdds_eq }
    · intro u hu v hadj hv
      refine Finset.mem_erase.mpr ⟨?_, hinv.pq_complete u hu v hadj hv⟩
      intro heq
      have hv_eq : v = v0 := congrArg Prod.snd heq
      rw [hv_eq, hcont] at hv
      exact Bool.noConfusion hv
    · dsimp only
      have := hinv.pqPops_add_card
      omega
    · dsimp only
      have := hinv.bloomQueries_le
      omega
  | false =>
    rw [bloomMSTStep_eq_accept G w hashes hne hp_eq hcont]
    dsimp only
    have hv_not_vis : v0 ∉ st.visited := fun h => by
      have ht := hinv.bf_contains_visited v0 h
      rw [hcont] at ht
      exact Bool.noConfusion ht
    have hedge_not_sel : s(u0, v0) ∉ st.selectedEdges := fun h =>
      hv_not_vis (hinv.selected_endpoints_visited u0 v0 h).2
    set bf' := st.bf.add hashes v0
    set nbrs := G.neighborFinset v0
    set newEntries := (nbrs.filter (fun t => !bf'.contains hashes t)).image (fun t => (v0, t))
    set st' : BloomMSTState V W m :=
      { bf := bf'
        visited := insert v0 st.visited
        selectedEdges := insert s(u0, v0) st.selectedEdges
        cost := st.cost + w s(u0, v0)
        pq := st.pq.erase (u0, v0) ∪ newEntries
        pqPops := st.pqPops + 1
        pqPushes := st.pqPushes + newEntries.card
        bloomQueries := st.bloomQueries + 1 + nbrs.card
        bloomAdds := st.bloomAdds + 1 }
    have hdisj : Disjoint (st.pq.erase (u0, v0)) newEntries := by
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      have hsrc := (hinv.pq_mem_adj q (Finset.mem_of_mem_erase hq₁)).2
      simp only [newEntries, Finset.mem_image] at hq₂
      rcases hq₂ with ⟨t, _, rfl⟩
      exact hv_not_vis hsrc
    have hcard_pq' : (st.pq.erase (u0, v0) ∪ newEntries).card =
        (st.pq.erase (u0, v0)).card + newEntries.card :=
      Finset.card_union_of_disjoint hdisj
    have hnew_le_deg : newEntries.card ≤ G.degree v0 := by
      calc
        newEntries.card ≤ (nbrs.filter (fun t => !bf'.contains hashes t)).card :=
          Finset.card_image_le
        _ ≤ nbrs.card := Finset.card_filter_le _ _
        _ = G.degree v0 := SimpleGraph.card_neighborFinset_eq_degree G v0
    change BloomMSTInv G w hashes s st'
    refine
      { root_mem := Finset.mem_insert_of_mem hinv.root_mem
        bf_contains_visited := ?_
        selected_subset_graph := ?_
        selected_endpoints_visited := ?_
        reachable_from_root := ?_
        card_selected_add_one := ?_
        cost_eq_sum := ?_
        pq_mem_adj := ?_
        pq_complete := ?_
        pqPops_add_card := ?_
        pqPushes_le_deg := ?_
        bloomQueries_le := ?_
        bloomAdds_eq := ?_ }
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_old
      · exact BloomFilter.contains_add_self st.bf hashes x
      · exact BloomFilter.contains_mono_add st.bf hashes v0 (hinv.bf_contains_visited x hx_old)
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he_old
      · exact G.mem_edgeSet.mpr hp_adj
      · exact hinv.selected_subset_graph e he_old
    · intro u v huv
      rcases Finset.mem_insert.mp huv with heq | huv_old
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_insert_of_mem hp_src, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hp_src⟩
      · have h := hinv.selected_endpoints_visited u v huv_old
        exact ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2⟩
    · intro x hx
      have hle : st.selectedGraph ≤ st'.selectedGraph :=
        BloomMSTState.selectedGraph_mono (Finset.subset_insert _ _)
      rcases Finset.mem_insert.mp hx with rfl | hx_old
      · have hr_src := (hinv.reachable_from_root u0 hp_src).mono hle
        have hadj_new : st'.selectedGraph.Adj u0 x := by
          rw [BloomMSTState.selectedGraph_adj]
          exact ⟨Finset.mem_insert_self _ _, hp_adj.ne⟩
        exact hr_src.trans hadj_new.reachable
      · exact (hinv.reachable_from_root x hx_old).mono hle
    · dsimp only [st']
      rw [Finset.card_insert_of_notMem hedge_not_sel, Finset.card_insert_of_notMem hv_not_vis]
      have := hinv.card_selected_add_one
      omega
    · dsimp only [st']
      rw [Finset.sum_insert hedge_not_sel, hinv.cost_eq_sum, add_comm]
    · intro q hq
      rcases Finset.mem_union.mp hq with hq₁ | hq₂
      · have h := hinv.pq_mem_adj q (Finset.mem_of_mem_erase hq₁)
        exact ⟨h.1, Finset.mem_insert_of_mem h.2⟩
      · simp only [newEntries, nbrs, Finset.mem_image, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset] at hq₂
        rcases hq₂ with ⟨t, ⟨hadj, _⟩, rfl⟩
        exact ⟨hadj, Finset.mem_insert_self _ _⟩
    · intro u hu v hadj hv_bf'
      have hv_ne : v ≠ v0 := by
        intro h
        subst h
        have ht := BloomFilter.contains_add_self st.bf hashes v
        rw [hv_bf'] at ht
        exact Bool.noConfusion ht
      rcases Finset.mem_insert.mp hu with rfl | hu_old
      · apply Finset.mem_union_right
        simp only [newEntries, nbrs, Finset.mem_image, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset, Bool.not_eq_true']
        exact ⟨v, ⟨hadj, hv_bf'⟩, rfl⟩
      · apply Finset.mem_union_left
        have hv_bf : st.bf.contains hashes v = false := by
          cases hcur : st.bf.contains hashes v with
          | false => rfl
          | true =>
            have ht := BloomFilter.contains_mono_add st.bf hashes v0 hcur
            rw [hv_bf'] at ht
            exact absurd ht (by decide)
        refine Finset.mem_erase.mpr ⟨?_, hinv.pq_complete u hu_old v hadj hv_bf⟩
        intro heq
        exact hv_ne (congrArg Prod.snd heq)
    · dsimp only [st']
      have := hinv.pqPops_add_card
      omega
    · dsimp only [st']
      rw [Finset.sum_insert hv_not_vis]
      have := hinv.pqPushes_le_deg
      omega
    · dsimp only [st']
      rw [Finset.sum_insert hv_not_vis, SimpleGraph.card_neighborFinset_eq_degree G v0]
      have := hinv.bloomQueries_le
      omega
    · dsimp only [st']
      rw [Finset.card_insert_of_notMem hv_not_vis, hinv.bloomAdds_eq]

/-- `BloomMSTInv` holds at termination of `bloomMST`. -/
private theorem bloomMSTInv_final (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    BloomMSTInv G w hashes s (bloomMST G w hashes s) := by
  rw [bloomMST_eq_loop]
  exact bloomMSTLoop_ind G w hashes (BloomMSTInv G w hashes s)
    (fun _ hne h => bloomMSTInv_step G w hashes s hne h)
    (bloomMSTInit G hashes s) (bloomMSTInv_init G w hashes s)

/-! ### Public Structural, Acyclicity, Cost, and Operation-Count Theorems -/

/-- The starting vertex `s` always belongs to the accepted vertex set of `bloomMST`. -/
theorem bloomMST_root_mem_visited (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    s ∈ (bloomMST G w hashes s).visited :=
  (bloomMSTInv_final G w hashes s).root_mem

/-- The subgraph selected by `bloomMST` is a subgraph of `G`. -/
theorem bloomMST_selectedGraph_le (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G w hashes s).selectedGraph ≤ G := by
  intro u v huv
  have hinv := bloomMSTInv_final G w hashes s
  rw [BloomMSTState.selectedGraph_adj] at huv
  exact G.mem_edgeSet.mp (hinv.selected_subset_graph s(u, v) huv.1)

/-- The selected edge set of `bloomMST` coincides with `selectedGraph.edgeFinset`. -/
theorem bloomMST_selectedGraph_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hashes : Fin k → V → Fin m) (s : V)
    [Fintype (bloomMST G w hashes s).selectedGraph.edgeSet] :
    (bloomMST G w hashes s).selectedGraph.edgeFinset =
      (bloomMST G w hashes s).selectedEdges :=
  selectedGraph_edgeFinset_eq (bloomMSTInv_final G w hashes s).selected_subset_graph

/-- The cost returned by `bloomMST` equals the exact edge-weight sum of its selected graph. -/
theorem bloomMST_cost_eq_edgeWeightSum (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G w hashes s).cost = edgeWeightSum (bloomMST G w hashes s).selectedGraph w := by
  classical
  have hinv := bloomMSTInv_final G w hashes s
  rw [hinv.cost_eq_sum, edgeWeightSum_eq_sum_edgeFinset,
    bloomMST_selectedGraph_edgeFinset G w hashes s]

/-- Restricted to its accepted vertex set `S = (bloomMST G w hashes s).visited`, the output graph
of `bloomMST` is a tree (`main.tex:876`). -/
theorem bloomMST_isTree_induce (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    ((bloomMST G w hashes s).selectedGraph.induce
      ((bloomMST G w hashes s).visited : Set V)).IsTree := by
  classical
  set st := bloomMST G w hashes s
  have hinv := bloomMSTInv_final G w hashes s
  have hne : Nonempty (st.visited : Set V) := ⟨⟨s, hinv.root_mem⟩⟩
  have hwalk_vis : ∀ {c d : V} (q : st.selectedGraph.Walk c d), c ∈ st.visited →
      ∀ z ∈ q.support, z ∈ st.visited := by
    intro c d q hc z hz
    induction q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hc
    | @cons a' b' _ h' q' ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hc
      · rw [BloomMSTState.selectedGraph_adj] at h'
        exact ih (hinv.selected_endpoints_visited a' b' h'.1).2 hz'
  have hconn : (st.selectedGraph.induce (st.visited : Set V)).Connected := by
    refine SimpleGraph.Connected.mk ?_
    intro a b
    have hreach_s : ∀ x : (st.visited : Set V),
        (st.selectedGraph.induce (st.visited : Set V)).Reachable ⟨s, hinv.root_mem⟩ x := by
      intro x
      obtain ⟨p⟩ := hinv.reachable_from_root x.1 x.2
      exact ⟨p.induce (st.visited : Set V) (fun y hy => hwalk_vis p hinv.root_mem y hy)⟩
    exact (hreach_s a).symm.trans (hreach_s b)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard_S : Fintype.card (st.visited : Set V) = st.visited.card := by
    simp
  rw [hcard_S]
  let f : (st.selectedGraph.induce (st.visited : Set V)).edgeFinset → st.selectedEdges :=
    fun e =>
      ⟨e.1.map Subtype.val, by
        have he := SimpleGraph.mem_edgeFinset.mp e.2
        induction e1 : e.1 using Sym2.ind with
        | _ x y =>
          rw [e1, SimpleGraph.mem_edgeSet] at he
          have hadj : st.selectedGraph.Adj x.1 y.1 := he
          rw [BloomMSTState.selectedGraph_adj] at hadj
          simpa using hadj.1⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro e₁ e₂ heq
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq)
    · intro e
      have he := e.2
      induction e1 : e.1 using Sym2.ind with
      | _ u v =>
        rw [e1] at he
        have huv := hinv.selected_endpoints_visited u v he
        have hne_uv : u ≠ v := (G.mem_edgeSet.mp (hinv.selected_subset_graph s(u, v) he)).ne
        refine ⟨⟨s(⟨u, huv.1⟩, ⟨v, huv.2⟩), ?_⟩, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          change st.selectedGraph.Adj u v
          rw [BloomMSTState.selectedGraph_adj]
          exact ⟨he, hne_uv⟩
        · apply Subtype.ext
          simp [f, e1]
  have hcard_eq : (st.selectedGraph.induce (st.visited : Set V)).edgeFinset.card =
      st.selectedEdges.card := by
    have h := Fintype.card_of_bijective hf_bij
    rw [Fintype.card_coe, Fintype.card_coe] at h
    exact h
  rw [← SimpleGraph.edgeFinset_card, hcard_eq]
  exact hinv.card_selected_add_one

/-- **No duplicate nodes / acyclicity** (`main.tex:876`): the subgraph selected by `bloomMST` is
always acyclic (a forest on `V` whose single non-isolated component is a tree on `visited`). -/
theorem bloomMST_isAcyclic (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G w hashes s).selectedGraph.IsAcyclic := by
  set st := bloomMST G w hashes s
  have hinv := bloomMSTInv_final G w hashes s
  have htree := bloomMST_isTree_induce G w hashes s
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  have hv_vis : v ∈ st.visited := by
    cases c with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hc.not_nil
    | @cons _ b _ hadj _ =>
      rw [BloomMSTState.selectedGraph_adj] at hadj
      exact (hinv.selected_endpoints_visited v b hadj.1).1
  have hsupp : ∀ z ∈ c.support, z ∈ st.visited := by
    intro z hz
    have hstep : ∀ {a b : V} (q : st.selectedGraph.Walk a b), a ∈ st.visited →
        ∀ x ∈ q.support, x ∈ st.visited := by
      intro a b q ha x hx
      induction q with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ ha
      | @cons a' b' _ h' q' ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ha
        · rw [BloomMSTState.selectedGraph_adj] at h'
          exact ih (hinv.selected_endpoints_visited a' b' h'.1).2 hx'
    exact hstep c hv_vis z hz
  let c' : (st.selectedGraph.induce (st.visited : Set V)).Walk ⟨v, hv_vis⟩ ⟨v, hv_vis⟩ :=
    c.induce (st.visited : Set V) hsupp
  have hmap : c'.map (SimpleGraph.Embedding.induce (st.visited : Set V)).toHom = c :=
    walk_map_induce_eq (st.visited : Set V) c hsupp
  have hc' : c'.IsCycle := SimpleGraph.Walk.IsCycle.of_map (hmap ▸ hc)
  exact htree.isAcyclic c' hc'

/-- **Edge-count bound (`|T'| ≤ |T|`, `main.tex:995`)**: the Bloom MST output has at most
`|V| - 1 = |E(T)|` edges for every spanning tree `T` of `G`. -/
theorem bloomMST_card_selectedEdges_le (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V)
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : IsSpanningTree G T) :
    (bloomMST G w hashes s).selectedEdges.card ≤ T.edgeFinset.card := by
  have hinv := bloomMSTInv_final G w hashes s
  have hcardT := hT.card_edgeFinset
  have hvis_le : (bloomMST G w hashes s).visited.card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have := hinv.card_selected_add_one
  omega

/-- Every priority-queue push is eventually popped: `pqPops = pqPushes` at termination. -/
theorem bloomMST_pqPops_eq_pqPushes (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G w hashes s).pqPops = (bloomMST G w hashes s).pqPushes := by
  have hinv := bloomMSTInv_final G w hashes s
  have hemp : (bloomMST G w hashes s).pq = ∅ := bloomMSTLoop_pq_empty G w hashes _
  have := hinv.pqPops_add_card
  rw [hemp, Finset.card_empty, add_zero] at this
  exact this

/-- **Section 3.5 (`main.tex:938`)**: total priority-queue pushes are at most `2 |E|`. -/
theorem bloomMST_pqPushes_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G w hashes s).pqPushes ≤ 2 * G.edgeFinset.card := by
  have hinv := bloomMSTInv_final G w hashes s
  calc
    (bloomMST G w hashes s).pqPushes
      ≤ ∑ v ∈ (bloomMST G w hashes s).visited, G.degree v := hinv.pqPushes_le_deg
    _ ≤ ∑ v : V, G.degree v :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2 * G.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges G

/-- **Section 3.5 (`main.tex:938`)**: total priority-queue pops are at most `2 |E|`. -/
theorem bloomMST_pqPops_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G w hashes s).pqPops ≤ 2 * G.edgeFinset.card := by
  rw [bloomMST_pqPops_eq_pqPushes]
  exact bloomMST_pqPushes_le G w hashes s

/-- **Section 3.5 (`main.tex:938`)**: total Bloom filter `contains` queries are at most `4 |E|`. -/
theorem bloomMST_bloomQueries_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G w hashes s).bloomQueries ≤ 4 * G.edgeFinset.card := by
  have hinv := bloomMSTInv_final G w hashes s
  have hpops := bloomMST_pqPops_le G w hashes s
  have hdeg : ∑ v ∈ (bloomMST G w hashes s).visited, G.degree v ≤ 2 * G.edgeFinset.card := by
    calc
      ∑ v ∈ (bloomMST G w hashes s).visited, G.degree v
        ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * G.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have := hinv.bloomQueries_le
  omega

/-- **Section 3.5 (`main.tex:938`)**: total Bloom filter `add` insertions equal `|visited| ≤ |V|`.
-/
theorem bloomMST_bloomAdds_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G w hashes s).bloomAdds ≤ Fintype.card V := by
  have hinv := bloomMSTInv_final G w hashes s
  rw [hinv.bloomAdds_eq]
  exact Finset.card_le_univ _

/-- Predicate expressing that `hashes` produces no false positives on subsets of `V`: every
vertex `v ∉ A` has at least one hash index disjoint from all hashes of elements in `A`. -/
@[expose] def NoFalsePositives {V' : Type*} {m' k' : ℕ} (hashes : Fin k' → V' → Fin m') : Prop :=
  ∀ (A : Finset V') (v : V'), v ∉ A →
    ∃ j : Fin k', ∀ u ∈ A, ∀ j' : Fin k', hashes j' u ≠ hashes j v

/-- An injective single-hash table (`k = 1`, e.g., an exact `HashSet`) has no false positives. -/
theorem noFalsePositives_of_injective_singleHash {V' : Type*} {m' : ℕ}
    (h : V' → Fin m') (hinj : Function.Injective h) :
    NoFalsePositives (fun (_ : Fin 1) => h) := by
  intro A v hv
  refine ⟨0, fun u hu _ heq => hv ?_⟩
  exact hinj heq ▸ hu

/-- Under `NoFalsePositives`, `bloomMST` on a connected graph visits every vertex in `V`. -/
theorem bloomMST_visited_eq_univ_of_no_falsePositives (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (w : Sym2 V → W) {hashes : Fin k → V → Fin m}
    (hnfp : NoFalsePositives hashes) (s : V) :
    (bloomMST G w hashes s).visited = Finset.univ := by
  let BitSrc : BloomMSTState V W m → Prop := fun st =>
    ∀ i : Fin m, st.bf.bits i = true → ∃ u ∈ st.visited, ∃ j : Fin k, hashes j u = i
  have hBitSrc_init : BitSrc (bloomMSTInit G hashes s) := by
    intro i hi
    rw [bloomMSTInit_bf, BloomFilter.bits_add_eq_true_iff, BloomFilter.empty_bits] at hi
    rcases hi with hfalse | ⟨j, hj⟩
    · exact absurd hfalse (by decide)
    · rw [bloomMSTInit_visited]
      exact ⟨s, Finset.mem_singleton_self s, j, hj⟩
  have hBitSrc_step : ∀ st (hne : st.pq.Nonempty), BitSrc st →
      BitSrc (bloomMSTStep G w hashes st hne) := by
    intro st hne hsrc i hi
    cases hcont : st.bf.contains hashes (pickMinEdge w st.pq hne).2 with
    | true =>
      rw [bloomMSTStep_eq_reject G w hashes hne (Prod.mk.eta.symm) hcont] at hi ⊢
      exact hsrc i hi
    | false =>
      rw [bloomMSTStep_eq_accept G w hashes hne (Prod.mk.eta.symm) hcont] at hi ⊢
      dsimp only at hi ⊢
      rw [BloomFilter.bits_add_eq_true_iff] at hi
      rcases hi with hold | ⟨j, hj⟩
      · rcases hsrc i hold with ⟨u, hu, j, hj⟩
        exact ⟨u, Finset.mem_insert_of_mem hu, j, hj⟩
      · exact ⟨(pickMinEdge w st.pq hne).2, Finset.mem_insert_self _ _, j, hj⟩
  have hBitSrc_fin : BitSrc (bloomMST G w hashes s) := by
    rw [bloomMST_eq_loop]
    exact bloomMSTLoop_ind G w hashes BitSrc hBitSrc_step (bloomMSTInit G hashes s) hBitSrc_init
  by_contra hne_univ
  have hinv := bloomMSTInv_final G w hashes s
  have hne_vis : (bloomMST G w hashes s).visited.Nonempty := ⟨s, hinv.root_mem⟩
  obtain ⟨e, he_out⟩ := SimpleGraph.exists_isOutgoingEdge hconn hne_vis hne_univ
  rcases he_out with ⟨he_edge, u, hu, v, hv, rfl⟩
  have hadj : G.Adj u v := G.mem_edgeSet.mp he_edge
  obtain ⟨j, hj⟩ := hnfp (bloomMST G w hashes s).visited v hv
  have hbit_false : (bloomMST G w hashes s).bf.bits (hashes j v) = false := by
    cases hb : (bloomMST G w hashes s).bf.bits (hashes j v) with
    | false => rfl
    | true =>
      obtain ⟨w₀, hw₀, j', hj'⟩ := hBitSrc_fin _ hb
      exact absurd hj' (hj w₀ hw₀ j')
  have hbf_false : (bloomMST G w hashes s).bf.contains hashes v = false := by
    rw [BloomFilter.contains_eq_false_iff]
    exact ⟨j, hbit_false⟩
  have hpq_mem := hinv.pq_complete u hu v hadj hbf_false
  have hemp : (bloomMST G w hashes s).pq = ∅ := bloomMSTLoop_pq_empty G w hashes _
  rw [hemp] at hpq_mem
  exact Finset.notMem_empty _ hpq_mem

end LoopInvariants

/-! ### Exact MST Optimality on the Explored Induced Subgraph and Exact-Set Prim Correctness -/

section Optimality

variable {V W : Type*} [Fintype V] [LinearOrder V]
  [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W] {m k : ℕ}

/-- **Induced-Subgraph MST Theorem**: restricted to its accepted vertex set
`S = (bloomMST G w hashes s).visited`, the subgraph returned by Algorithm 1 is always an exact
minimum spanning tree of the induced subgraph `G.induce S`. -/
theorem bloomMST_isMST_induce (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    let finalSt := bloomMST G w hashes s
    let S : Set V := (finalSt.visited : Set V)
    IsMinimumSpanningTree (G.induce S) (fun e => w (e.map Subtype.val))
      (finalSt.selectedGraph.induce S) := by
  classical
  dsimp only
  set finalSt := bloomMST G w hashes s
  set S : Set V := (finalSt.visited : Set V)
  let wS : Sym2 S → W := fun e => w (e.map Subtype.val)
  have htree_fin : (finalSt.selectedGraph.induce S).IsTree :=
    bloomMST_isTree_induce G w hashes s
  have hle_fin : finalSt.selectedGraph.induce S ≤ G.induce S := by
    intro a b hab
    exact bloomMST_selectedGraph_le G w hashes s hab
  have hconn_GS : (G.induce S).Connected := htree_fin.connected.mono hle_fin
  obtain ⟨T₀, hMST₀⟩ := SimpleGraph.exists_isMST hconn_GS wS
  let P : BloomMSTState V W m → Prop := fun st =>
    bloomMSTLoop G w hashes st = finalSt ∧
    BloomMSTInv G w hashes s st ∧
    ∃ T : SimpleGraph S, SimpleGraph.IsMST (G.induce S) wS T ∧
      st.selectedGraph.induce S ≤ T
  have hP_init : P (bloomMSTInit G hashes s) := by
    refine ⟨(bloomMST_eq_loop G w hashes s).symm, bloomMSTInv_init G w hashes s, T₀, hMST₀, ?_⟩
    intro a b hab
    have hab' : (bloomMSTInit (W := W) G hashes s).selectedGraph.Adj a.1 b.1 := hab
    rw [BloomMSTState.selectedGraph_adj, bloomMSTInit_selectedEdges] at hab'
    exact absurd hab'.1 (Finset.notMem_empty _)
  have hP_step : ∀ st (hne : st.pq.Nonempty), P st → P (bloomMSTStep G w hashes st hne) := by
    intro st hne ⟨hloop, hinv, T, hMST_T, hle_T⟩
    have hloop' : bloomMSTLoop G w hashes (bloomMSTStep G w hashes st hne) = finalSt := by
      rw [← hloop, bloomMSTLoop_of_nonempty G w hashes hne]
    have hinv' := bloomMSTInv_step G w hashes s hne hinv
    refine ⟨hloop', hinv', ?_⟩
    set p := pickMinEdge w st.pq hne
    have hp_mem : p ∈ st.pq := pickMinEdge_mem w st.pq hne
    have hp_adj : G.Adj p.1 p.2 := (hinv.pq_mem_adj p hp_mem).1
    have hp_src : p.1 ∈ st.visited := (hinv.pq_mem_adj p hp_mem).2
    have hvis_sub : st.visited ⊆ finalSt.visited := by
      rw [← hloop]
      exact visited_subset_loop G w hashes st
    cases hcont : st.bf.contains hashes p.2 with
    | true =>
      rw [bloomMSTStep_eq_reject G w hashes hne (Prod.mk.eta.symm) hcont]
      exact ⟨T, hMST_T, hle_T⟩
    | false =>
      have hstep_eq := bloomMSTStep_eq_accept G w hashes hne (Prod.mk.eta.symm) hcont
      have hv_not_vis : p.2 ∉ st.visited := fun h => by
        have ht := hinv.bf_contains_visited p.2 h
        rw [hcont] at ht
        exact Bool.noConfusion ht
      have hvis'_sub : insert p.2 st.visited ⊆ finalSt.visited := by
        have hstep_sub : (bloomMSTStep G w hashes st hne).visited ⊆ finalSt.visited := by
          rw [← hloop']
          exact visited_subset_loop G w hashes _
        rw [hstep_eq] at hstep_sub
        exact hstep_sub
      have hp1_S : p.1 ∈ finalSt.visited := hvis_sub hp_src
      have hp2_S : p.2 ∈ finalSt.visited := hvis'_sub (Finset.mem_insert_self _ _)
      let u' : S := ⟨p.1, hp1_S⟩
      let v' : S := ⟨p.2, hp2_S⟩
      let S_cur : Finset S := Finset.univ.filter (fun x : S => x.1 ∈ st.visited)
      have hHS : ∀ ⦃x y : S⦄, (st.selectedGraph.induce S).Adj x y → x ∈ S_cur ∧ y ∈ S_cur := by
        intro x y hxy
        have hxy' : st.selectedGraph.Adj x.1 y.1 := hxy
        rw [BloomMSTState.selectedGraph_adj] at hxy'
        have hends := hinv.selected_endpoints_visited x.1 y.1 hxy'.1
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hends.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hends.2⟩⟩
      have hmoe : SimpleGraph.IsMOE (G.induce S) wS S_cur s(u', v') := by
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.isOutgoingEdge_mk]
          refine ⟨hp_adj, Or.inl ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_src⟩
          · simp [S_cur, v', hv_not_vis]
        · intro e' he'
          rcases he' with ⟨he'_edge, a', ha', b', hb', rfl⟩
          have ha_vis : a'.1 ∈ st.visited := (Finset.mem_filter.mp ha').2
          have hb_not_vis : b'.1 ∉ st.visited := by simpa [S_cur] using hb'
          have hab_adj : G.Adj a'.1 b'.1 := (G.induce S).mem_edgeSet.mp he'_edge
          have hb_fin : b'.1 ∈ (bloomMSTLoop G w hashes st).visited := hloop.symm ▸ b'.2
          have hb_bf : st.bf.contains hashes b'.1 = false :=
            bf_contains_eq_false_of_mem_loop_visited_not_mem G w hashes st hb_fin hb_not_vis
          have hab_pq : (a'.1, b'.1) ∈ st.pq := hinv.pq_complete a'.1 ha_vis b'.1 hab_adj hb_bf
          simpa [wS, u', v'] using pickMinEdge_weight_le w st.pq hne hab_pq
      obtain ⟨T', hMST_T', hsup_le⟩ :=
        hMST_T.exists_sup_edge_of_isMOE hle_T hHS hmoe
      refine ⟨T', hMST_T', ?_⟩
      intro x y hxy
      apply hsup_le
      have hxy' : (bloomMSTStep G w hashes st hne).selectedGraph.Adj x.1 y.1 := hxy
      rw [hstep_eq, BloomMSTState.selectedGraph_adj] at hxy'
      dsimp only at hxy'
      rw [Finset.mem_insert] at hxy'
      rcases hxy' with ⟨heq | hold, hne_xy⟩
      · right
        rw [SimpleGraph.edge_adj]
        refine ⟨?_, fun h => hne_xy (congrArg Subtype.val h)⟩
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
        · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
      · left
        change st.selectedGraph.Adj x.1 y.1
        rw [BloomMSTState.selectedGraph_adj]
        exact ⟨hold, hne_xy⟩
  obtain ⟨_, _, T, hMST_T, hle_T⟩ :=
    bloomMSTLoop_ind G w hashes P hP_step (bloomMSTInit G hashes s) hP_init
  have heq_T : finalSt.selectedGraph.induce S = T := by
    have hsub_fin : (finalSt.selectedGraph.induce S).edgeFinset ⊆ T.edgeFinset :=
      SimpleGraph.edgeFinset_mono hle_T
    have hcard_eq : (finalSt.selectedGraph.induce S).edgeFinset.card = T.edgeFinset.card := by
      have h1 := htree_fin.card_edgeFinset
      have h2 := hMST_T.1.2.card_edgeFinset
      omega
    have hfin_eq : (finalSt.selectedGraph.induce S).edgeFinset = T.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
    rw [← SimpleGraph.edgeSet_inj, ← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset,
      hfin_eq]
  rw [heq_T]
  exact hMST_T

/-- **Exact Prim's Algorithm Correctness**: on a finite connected graph, when the Bloom filter has
no false positives, `bloomMST` computes an exact `IsMinimumSpanningTree G w`. -/
theorem bloomMST_isMST_of_no_falsePositives (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (w : Sym2 V → W) {hashes : Fin k → V → Fin m}
    (hnfp : NoFalsePositives hashes) (s : V) :
    IsMinimumSpanningTree G w (bloomMST G w hashes s).selectedGraph := by
  classical
  set finalSt := bloomMST G w hashes s
  have hvis : finalSt.visited = Finset.univ :=
    bloomMST_visited_eq_univ_of_no_falsePositives G hconn w hnfp s
  have hMST_ind := bloomMST_isMST_induce G w hashes s
  have hsub_le : finalSt.selectedGraph ≤ G := bloomMST_selectedGraph_le G w hashes s
  let eIso : (finalSt.selectedGraph.induce (finalSt.visited : Set V)) ≃g finalSt.selectedGraph :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, by rw [hvis]; exact Finset.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have htree : finalSt.selectedGraph.IsTree :=
    (SimpleGraph.Iso.isTree_iff eIso).mp (bloomMST_isTree_induce G w hashes s)
  refine ⟨⟨hsub_le, htree⟩, fun T' hT' => ?_⟩
  let T'_ind : SimpleGraph (finalSt.visited : Set V) := T'.induce (finalSt.visited : Set V)
  let eIsoT' : T'_ind ≃g T' :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, by rw [hvis]; exact Finset.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hST'_ind : SimpleGraph.IsSpanningTree (G.induce (finalSt.visited : Set V)) T'_ind :=
    ⟨fun _ _ h => hT'.1 h, (SimpleGraph.Iso.isTree_iff eIsoT').mpr hT'.2⟩
  have hle_sum : SimpleGraph.edgeWeightSum
      (finalSt.selectedGraph.induce (finalSt.visited : Set V)) (fun e => w (e.map Subtype.val)) ≤
      SimpleGraph.edgeWeightSum T'_ind (fun e => w (e.map Subtype.val)) :=
    hMST_ind.2 T'_ind hST'_ind
  have sum_eq : ∀ (H : SimpleGraph V),
      SimpleGraph.edgeWeightSum (H.induce (finalSt.visited : Set V))
          (fun e => w (e.map Subtype.val)) =
        SimpleGraph.edgeWeightSum H w := by
    intro H
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    refine Finset.sum_nbij (fun e => e.map Subtype.val) ?_ ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b => exact he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨s(⟨a, by rw [hvis]; exact Finset.mem_univ a⟩,
          ⟨b, by rw [hvis]; exact Finset.mem_univ b⟩), ?_, rfl⟩
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        exact he
    · intro _ _
      rfl
  rw [sum_eq finalSt.selectedGraph, sum_eq T'] at hle_sum
  exact hle_sum

/-- Specialization of `bloomMST_isMST_of_no_falsePositives` to an exact injective hash table
(`k = 1`, representing the classical HashSet implementation of Prim's algorithm). -/
theorem bloomMST_isMST_of_injective_singleHash (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (w : Sym2 V → W) {h : V → Fin m}
    (hinj : Function.Injective h) (s : V) :
    IsMinimumSpanningTree G w (bloomMST G w (fun (_ : Fin 1) => h) s).selectedGraph :=
  bloomMST_isMST_of_no_falsePositives G hconn w (noFalsePositives_of_injective_singleHash h hinj) s

/-- **Sharp sufficient condition for `cost(T') ≤ cost(T)`**: when all edge weights are non-negative
and some true MST `T` of `G` remains connected when restricted to the explored vertex set `S`
(e.g., all false-positive skipped vertices are leaves of `T`), the cost of `bloomMST` is at most
the true MST cost. -/
theorem bloomMST_cost_le_of_mst_induce_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (hnonneg : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (hashes : Fin k → V → Fin m) (s : V)
    {T : SimpleGraph V} (hT : IsMinimumSpanningTree G w T)
    (hT_conn : (T.induce ((bloomMST G w hashes s).visited : Set V)).Connected) :
    (bloomMST G w hashes s).cost ≤ edgeWeightSum T w := by
  classical
  set finalSt := bloomMST G w hashes s
  set S : Set V := (finalSt.visited : Set V)
  let wS : Sym2 S → W := fun e => w (e.map Subtype.val)
  have hMST_ind := bloomMST_isMST_induce G w hashes s
  have hT_ind_tree : SimpleGraph.IsSpanningTree (G.induce S) (T.induce S) :=
    ⟨fun _ _ h => hT.1.1 h, ⟨hT_conn, hT.1.2.isAcyclic.induce S⟩⟩
  have hstep1 : edgeWeightSum (finalSt.selectedGraph.induce S) wS ≤
      edgeWeightSum (T.induce S) wS :=
    hMST_ind.2 (T.induce S) hT_ind_tree
  have hcost_eq : finalSt.cost = edgeWeightSum (finalSt.selectedGraph.induce S) wS := by
    rw [bloomMST_cost_eq_edgeWeightSum, edgeWeightSum_eq_sum_edgeFinset,
      edgeWeightSum_eq_sum_edgeFinset]
    have hinv := bloomMSTInv_final G w hashes s
    symm
    refine Finset.sum_nbij (fun e => e.map Subtype.val) ?_ ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b => exact he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : finalSt.selectedGraph.Adj a b := he
        rw [BloomMSTState.selectedGraph_adj] at hadj
        have hends := hinv.selected_endpoints_visited a b hadj.1
        refine ⟨s(⟨a, hends.1⟩, ⟨b, hends.2⟩), ?_, rfl⟩
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        exact he
    · intro _ _
      rfl
  have hstep2 : edgeWeightSum (T.induce S) wS ≤ edgeWeightSum T w := by
    rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset]
    have hinj : Set.InjOn (fun e : Sym2 S => e.map Subtype.val) (T.induce S).edgeFinset :=
      fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h
    have hsub : (T.induce S).edgeFinset.image (fun e => e.map Subtype.val) ⊆ T.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at he' ⊢
      induction e' using Sym2.ind with
      | _ a b => exact he'
    calc
      ∑ e ∈ (T.induce S).edgeFinset, wS e
        = ∑ e ∈ (T.induce S).edgeFinset.image (fun e => e.map Subtype.val), w e :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ e ∈ T.edgeFinset, w e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro e he _
          exact hnonneg e (SimpleGraph.edgeSet_mono hT.1.1 (SimpleGraph.mem_edgeFinset.mp he))
  rw [hcost_eq]
  exact hstep1.trans hstep2

end Optimality

/-! ### Error-Rate Metrics and Weight-Scale Invariance (`main.tex:995`) -/

section ErrorMetrics

/-- Intermediate edge-density error metric `|T \ T'| / |E|` (`main.tex:995`). -/
@[expose] noncomputable def edgeDensityError {V : Type*} [DecidableEq V]
    (G T T' : SimpleGraph V) [Fintype G.edgeSet] [Fintype T.edgeSet] [Fintype T'.edgeSet] : ℝ :=
  ((T.edgeFinset \ T'.edgeFinset).card : ℝ) / (G.edgeFinset.card : ℝ)

/-- Final MST edge-set error metric `|T \ T'| / |T|` (`main.tex:995`). -/
@[expose] noncomputable def mstErrorRate {V : Type*} [DecidableEq V]
    (T T' : SimpleGraph V) [Fintype T.edgeSet] [Fintype T'.edgeSet] : ℝ :=
  ((T.edgeFinset \ T'.edgeFinset).card : ℝ) / (T.edgeFinset.card : ℝ)

/-- The intermediate edge-density error metric `|T \ T'| / |E|` is always non-negative
(`main.tex:995`). -/
theorem edgeDensityError_nonneg {V : Type*} [DecidableEq V]
    (G T T' : SimpleGraph V) [Fintype G.edgeSet] [Fintype T.edgeSet] [Fintype T'.edgeSet] :
    0 ≤ edgeDensityError G T T' := by
  unfold edgeDensityError
  positivity

/-- The final MST error rate `|T \ T'| / |T|` is always non-negative (`main.tex:995`). -/
theorem mstErrorRate_nonneg {V : Type*} [DecidableEq V]
    (T T' : SimpleGraph V) [Fintype T.edgeSet] [Fintype T'.edgeSet] :
    0 ≤ mstErrorRate T T' := by
  unfold mstErrorRate
  positivity

/-- The final MST error rate `|T \ T'| / |T|` is always at most `1` (`main.tex:995`). -/
theorem mstErrorRate_le_one {V : Type*} [DecidableEq V]
    (T T' : SimpleGraph V) [Fintype T.edgeSet] [Fintype T'.edgeSet] :
    mstErrorRate T T' ≤ 1 := by
  unfold mstErrorRate
  by_cases h0 : T.edgeFinset.card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (T.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset

/-- When `T` has at least one edge, `mstErrorRate T T' = 0` iff `T ≤ T'`. -/
theorem mstErrorRate_eq_zero_iff {V : Type*} [DecidableEq V]
    (T T' : SimpleGraph V) [Fintype T.edgeSet] [Fintype T'.edgeSet]
    (hT : 0 < T.edgeFinset.card) :
    mstErrorRate T T' = 0 ↔ T ≤ T' := by
  unfold mstErrorRate
  have hpos : (T.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  rw [div_eq_zero_iff, or_iff_left hpos, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset, ← SimpleGraph.edgeSet_subset_edgeSet, Finset.subset_iff]
  simp only [SimpleGraph.mem_edgeFinset]
  exact Iff.rfl

/-- **Weight-scale invariance (`main.tex:995`)**: multiplying all edge weights by a positive scalar
`c > 0` leaves the selected edge set of `bloomMST` unchanged and scales its cost by `c`. -/
theorem bloomMST_scale_invariant {V : Type*} [Fintype V] [LinearOrder V] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) {c : ℝ} (hc : 0 < c)
    (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMST G (fun e => c * w e) hashes s).selectedEdges =
        (bloomMST G w hashes s).selectedEdges ∧
      (bloomMST G (fun e => c * w e) hashes s).cost = c * (bloomMST G w hashes s).cost := by
  have hloop : ∀ (st₁ st₂ : BloomMSTState V ℝ m),
      st₁.bf = st₂.bf → st₁.visited = st₂.visited → st₁.selectedEdges = st₂.selectedEdges →
      st₁.pq = st₂.pq → st₁.cost = c * st₂.cost →
      (bloomMSTLoop G (fun e => c * w e) hashes st₁).selectedEdges =
        (bloomMSTLoop G w hashes st₂).selectedEdges ∧
      (bloomMSTLoop G (fun e => c * w e) hashes st₁).cost =
        c * (bloomMSTLoop G w hashes st₂).cost := by
    intro st₁
    induction hm : bloomMSTMeasure hashes st₁ using Nat.strong_induction_on generalizing st₁ with
    | _ d ih =>
      intro st₂ hbf hvis hsel hpq hcost
      by_cases hne₁ : st₁.pq.Nonempty
      · have hne₂ : st₂.pq.Nonempty := hpq ▸ hne₁
        rw [bloomMSTLoop_of_nonempty G (fun e => c * w e) hashes hne₁,
          bloomMSTLoop_of_nonempty G w hashes hne₂]
        have hpick : pickMinEdge (fun e => c * w e) st₁.pq hne₁ =
            pickMinEdge w st₂.pq hne₂ := by
          rw [pickMinEdge_congr (fun e => c * w e) hpq hne₁ hne₂, pickMinEdge_scale w hc]
        set p := pickMinEdge w st₂.pq hne₂
        have hpick₁ : pickMinEdge (fun e => c * w e) st₁.pq hne₁ = (p.1, p.2) := hpick
        have hpick₂ : pickMinEdge w st₂.pq hne₂ = (p.1, p.2) := rfl
        apply ih _ (hm ▸ bloomMSTMeasure_step_lt G (fun e => c * w e) hashes st₁ hne₁)
          (bloomMSTStep G (fun e => c * w e) hashes st₁ hne₁) rfl
          (bloomMSTStep G w hashes st₂ hne₂)
        · cases hcont : st₂.bf.contains hashes p.2 with
          | true =>
            rw [bloomMSTStep_eq_reject G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_reject G w hashes hne₂ hpick₂ hcont]
            exact hbf
          | false =>
            rw [bloomMSTStep_eq_accept G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_accept G w hashes hne₂ hpick₂ hcont]
            dsimp only
            rw [hbf]
        · cases hcont : st₂.bf.contains hashes p.2 with
          | true =>
            rw [bloomMSTStep_eq_reject G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_reject G w hashes hne₂ hpick₂ hcont]
            exact hvis
          | false =>
            rw [bloomMSTStep_eq_accept G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_accept G w hashes hne₂ hpick₂ hcont]
            dsimp only
            rw [hvis]
        · cases hcont : st₂.bf.contains hashes p.2 with
          | true =>
            rw [bloomMSTStep_eq_reject G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_reject G w hashes hne₂ hpick₂ hcont]
            exact hsel
          | false =>
            rw [bloomMSTStep_eq_accept G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_accept G w hashes hne₂ hpick₂ hcont]
            dsimp only
            rw [hsel]
        · cases hcont : st₂.bf.contains hashes p.2 with
          | true =>
            rw [bloomMSTStep_eq_reject G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_reject G w hashes hne₂ hpick₂ hcont]
            dsimp only
            rw [hpq]
          | false =>
            rw [bloomMSTStep_eq_accept G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_accept G w hashes hne₂ hpick₂ hcont]
            dsimp only
            rw [hpq, hbf]
        · cases hcont : st₂.bf.contains hashes p.2 with
          | true =>
            rw [bloomMSTStep_eq_reject G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_reject G w hashes hne₂ hpick₂ hcont]
            exact hcost
          | false =>
            rw [bloomMSTStep_eq_accept G (fun e => c * w e) hashes hne₁ hpick₁ (hbf ▸ hcont),
              bloomMSTStep_eq_accept G w hashes hne₂ hpick₂ hcont]
            dsimp only
            rw [hcost]
            ring
      · have hne₂ : ¬ st₂.pq.Nonempty := hpq ▸ hne₁
        rw [bloomMSTLoop_of_not_nonempty G (fun e => c * w e) hashes hne₁,
          bloomMSTLoop_of_not_nonempty G w hashes hne₂]
        exact ⟨hsel, hcost⟩
  rw [bloomMST_eq_loop, bloomMST_eq_loop]
  exact hloop (bloomMSTInit G hashes s) (bloomMSTInit G hashes s) rfl rfl rfl rfl (by
    simp only [bloomMSTInit_cost, mul_zero])

end ErrorMetrics

end Papers.arxiv_2305_05121
