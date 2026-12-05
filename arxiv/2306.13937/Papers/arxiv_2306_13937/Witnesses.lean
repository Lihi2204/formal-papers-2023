module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz F. Afra Brito, Marcelo Keese
   Albertini, Bruno A. N. Travençolo, "A Dynamic Data Structure for Representing Timed
   Transitive Closures on Disk", arXiv:2306.13937, https://arxiv.org/abs/2306.13937. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.BPlusTree.Basic
public import Papers.arxiv_2306_13937.BPlusTreeJoin
public import Papers.arxiv_2306_13937.BPlusTreeSplit
public import Papers.arxiv_2306_13937.Defs
public import Papers.arxiv_2306_13937.DiskEncoding
public import Papers.arxiv_2306_13937.Operations

import Mathlib.Tactic.Linarith

/-!
# Concrete Non-Degenerate Witnesses

Concrete intended-domain witnesses jointly inhabiting all main structures, invariants,
algorithms, and theorems formalized for Brito, Albertini, and Travençolo (`arXiv:2306.13937`):

* The 3-vertex, $\tau = 4, \delta = 1$ temporal graph from Figure 1 / Figure 2
  (`main.tex:465-492`) built non-chronologically via Algorithm 1 (`addContactsDisk`), with
  verified positive 2-hop reachability, negative reachability, non-connectivity, and
  non-trivial multi-hop journey reconstruction via Algorithm 2 (`reconstructJourneyDisk`);
* A loopless 3-vertex temporal graph witnessing Lemma 1 (`36 = 3² · 4` general /
  `24 = 3 · 2 · 4` loopless non-redundant expanded R-tuples);
* Height-2 well-formed `Cslib.DataStructure.BPlusTree ℕ ℕ` instances (`t = 2`) jointly
  inhabiting Algorithm 3 (`bPlusJoinM`, unequal-height and equal-height joins), Algorithm 4
  (`bPlusSplitM`, interior split inside a leaf), `WFBPlusTree`, Theorem 4, and Theorem 5.

## Main definitions

* `Papers.arxiv_2306_13937.fig2Contacts`, `fig2Graph`, `fig2Disk`: Figure 2 temporal graph
  and disk TTC (`n = 3, τ = 4, δ = 1, B = 2`).
* `Papers.arxiv_2306_13937.sampleLeftTree`, `sampleRightLeaf`, `sampleRightTree`:
  concrete well-formed B+-trees (`t = 2`) of heights `2`, `1`, and `2`.

## Main results

* `fig2Disk_valid`, `fig2Disk_canReach_twoHop`, `fig2Disk_not_canReach_reverse`,
  `fig2Disk_reconstruct_twoHop`, `fig2_not_connected`: Figure 2 end-to-end disk-TTC witnesses.
* `lemma1_concrete_witness`: concrete non-degenerate Lemma 1 witness (`n = 3, τ = 4`).
* `sampleJoin_unequalHeight_witness`, `sampleJoin_equalHeight_witness`,
  `sampleSplit_interior_witness`: concrete height-2 B+-tree `join`/`split` witnesses.
-/

public section

namespace Papers.arxiv_2306_13937

open Cslib.DataStructure Cslib.DataStructure.BPlusTree

/-! ### Part 1: Non-Chronological Figure 2 Temporal Graph & Disk TTC Witness (`n = 3, τ = 4`) -/

/-- The four contacts inserted non-chronologically in Figure 2 (`main.tex:465-492`):
`(0, 1, 1)`, `(0, 2, 3)`, `(2, 1, 4)`, `(0, 1, 2)` on `Fin 3` (`u = 0, v = 1, w = 2`). -/
@[expose] def fig2Contacts : List (Contact (Fin 3)) :=
  [⟨0, 1, 1⟩, ⟨0, 2, 3⟩, ⟨2, 1, 4⟩, ⟨0, 1, 2⟩]

/-- Temporal graph on `Fin 3` with lifetime `τ = 4` and latency `δ = 1` obtained by inserting
`fig2Contacts` into the empty temporal graph. -/
@[expose] def fig2Graph : TemporalGraph (Fin 3) :=
  addContactsGraph fig2Contacts (TemporalGraph.empty 4 1)

/-- Disk TTC state (`n = 3, τ = 4, δ = 1`, page size `B = 2`) produced by running Algorithm 1
sequentially on `fig2Contacts`. -/
@[expose] def fig2Disk : DiskTTC 3 4 1 :=
  (addContactsDisk 2 fig2Contacts (DiskTTC.empty 3 4 1)).ret

/-- Exact contact characterization of `fig2Graph`: a contact `c` is active iff it is one of
the four inserted contacts `(0, 1, 1)`, `(0, 2, 3)`, `(2, 1, 4)`, or `(0, 1, 2)`. -/
theorem fig2Graph_hasContact_iff (c : Contact (Fin 3)) :
    fig2Graph.HasContact c ↔
      c = ⟨0, 1, 1⟩ ∨ c = ⟨0, 2, 3⟩ ∨ c = ⟨2, 1, 4⟩ ∨ c = ⟨0, 1, 2⟩ := by
  unfold fig2Graph fig2Contacts
  simp only [addContactsGraph_cons, addContactsGraph_nil]
  rw [TemporalGraph.hasContact_addContact_iff _ (by omega) (by simp)]
  rw [TemporalGraph.hasContact_addContact_iff _ (by omega) (by simp)]
  rw [TemporalGraph.hasContact_addContact_iff _ (by omega) (by simp)]
  rw [TemporalGraph.hasContact_addContact_iff _ (by omega) (by simp)]
  simp only [TemporalGraph.not_hasContact_empty, false_or]
  tauto

/-- `fig2Disk` satisfies `IsValidDiskTTC fig2Graph fig2Disk` via `addContactsDisk_correct`. -/
theorem fig2Disk_valid : IsValidDiskTTC fig2Graph fig2Disk := by
  have hcs : ∀ c ∈ fig2Contacts,
      1 ≤ c.time ∧ c.time ≤ (TemporalGraph.empty (V := Fin 3) 4 1).lifetime := by
    intro c hc
    rw [TemporalGraph.lifetime_empty]
    simp only [fig2Contacts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  obtain ⟨_, _, hvalid⟩ :=
    addContactsDisk_correct (isValidDiskTTC_empty 3 4 1)
      (by rw [TemporalGraph.latency_empty]) fig2Contacts hcs 2
  exact hvalid

/-- Positive 2-hop reachability witness on `fig2Graph` and `fig2Disk`: `0` reaches `1` in
`[3, 5]` via the two-hop journey `(0, 2, 3) → (2, 1, 4)` (`main.tex:486-489`). -/
theorem fig2Disk_canReach_twoHop :
    (canReachDisk 2 fig2Disk 0 1 3 5).ret = true ∧ CanReach fig2Graph 0 1 3 5 := by
  have hlat : fig2Graph.latency = 1 := by
    rw [fig2Graph, latency_addContactsGraph, TemporalGraph.latency_empty]
  have hreach : CanReach fig2Graph 0 1 3 5 := by
    refine ⟨[⟨0, 2, 3⟩, ⟨2, 1, 4⟩], ?_, by rw [journeyDeparture_cons], ?_⟩
    · refine .cons (by rw [fig2Graph_hasContact_iff]; exact Or.inr (Or.inl rfl))
        (.single (by rw [fig2Graph_hasContact_iff]; exact Or.inr (Or.inr (Or.inl rfl))))
        (by rw [hlat, journeyDeparture_cons])
    · rw [journeyArrival_cons_of_ne_nil _ _ (List.cons_ne_nil _ _), journeyArrival_singleton, hlat]
  exact ⟨(canReachDisk_correct fig2Disk_valid 2 0 1 (by omega) 5).mpr hreach, hreach⟩

/-- Negative reachability witness on `fig2Graph` and `fig2Disk`: vertex `1` has no outgoing
contacts and therefore cannot reach `0` in `[1, 5]`. -/
theorem fig2Disk_not_canReach_reverse :
    (canReachDisk 2 fig2Disk 1 0 1 5).ret = false ∧ ¬ CanReach fig2Graph 1 0 1 5 := by
  have hno : ¬ CanReach fig2Graph 1 0 1 5 := by
    rintro ⟨J, hJ, _, _⟩
    cases hJ with
    | single hc =>
      rw [fig2Graph_hasContact_iff] at hc
      rcases hc with h | h | h | h <;> simp at h
    | cons hc _ _ =>
      rw [fig2Graph_hasContact_iff] at hc
      rcases hc with h | h | h | h <;> simp at h
  refine ⟨?_, hno⟩
  cases h : (canReachDisk 2 fig2Disk 1 0 1 5).ret with
  | false => rfl
  | true => exact absurd ((canReachDisk_correct fig2Disk_valid 2 1 0 (by omega) 5).mp h) hno

/-- Non-connectivity witness on `fig2Graph` and `fig2Disk`. -/
theorem fig2_not_connected :
    (isConnectedDisk 2 fig2Disk 1 5).ret = false ∧ ¬ IsTemporallyConnected fig2Graph 1 5 := by
  have hnc : ¬ IsTemporallyConnected fig2Graph 1 5 := fun h ↦
    fig2Disk_not_canReach_reverse.2 (h 1 0)
  refine ⟨?_, hnc⟩
  cases h : (isConnectedDisk 2 fig2Disk 1 5).ret with
  | false => rfl
  | true => exact absurd ((isConnectedDisk_correct fig2Disk_valid 2 (by omega) 5).mp h) hnc

/-- Non-trivial multi-hop journey reconstruction witness for Algorithm 2: on `fig2Disk`,
`reconstructJourneyDisk 2 fig2Disk 0 1 3 5` returns a valid journey `J` from `0` to `1` in
`[3, 5]` with `2 ≤ J.length ≤ 3` (cannot be 1-hop since all direct `(0, 1, t)` contacts have
`t ≤ 2 < 3`). -/
theorem fig2Disk_reconstruct_twoHop :
    let J := (reconstructJourneyDisk 2 fig2Disk 0 1 3 5).ret
    IsJourney fig2Graph 0 1 J ∧ 3 ≤ journeyDeparture J ∧
      journeyArrival fig2Graph.latency J ≤ 5 ∧ 2 ≤ J.length ∧ J.length ≤ 3 := by
  have hlat : fig2Graph.latency = 1 := by
    rw [fig2Graph, latency_addContactsGraph, TemporalGraph.latency_empty]
  have hrec := (reconstructJourneyDisk_correct fig2Disk_valid
    (by omega) 2 (by decide : (0 : Fin 3) ≠ 1) (by omega : 1 ≤ 3) 5).2
    fig2Disk_canReach_twoHop.2
  obtain ⟨hJ, hdep, harr, hlen⟩ := hrec
  refine ⟨hJ, hdep, harr, ?_, hlen⟩
  have hlen2 : ∀ J, IsJourney fig2Graph 0 1 J → 3 ≤ journeyDeparture J → 2 ≤ J.length := by
    intro J hJ' hdep'
    cases hJ' with
    | single hc =>
      rw [fig2Graph_hasContact_iff] at hc
      rw [journeyDeparture_cons] at hdep'
      dsimp only at hdep'
      rcases hc with h | h | h | h <;> simp at h <;> omega
    | cons _ htail _ =>
      cases htail <;> simp
  exact hlen2 _ hJ hdep

/-- Concrete non-degenerate Lemma 1 witness (`n = 3, τ = 4, δ = 1`): exact maximum size
`36 = 3² · 4` for general graphs and `24 = 3 · 2 · 4` for simple loopless graphs. -/
theorem lemma1_concrete_witness :
    maxLeftNonRedundantCard 3 4 1 = 36 ∧
    maxRightNonRedundantCard 3 4 1 = 36 ∧
    ∃ (G : TemporalGraph (Fin 3)) (R : Finset (RTuple (Fin 3))),
      G.lifetime = 4 ∧ G.latency = 1 ∧ (∀ e ∈ G.edges, e.1 ≠ e.2) ∧
      (R : Set (RTuple (Fin 3))) ⊆ leftExpandedSet (validRTuples G) ∧
      IsLeftNonRedundant (R : Set (RTuple (Fin 3))) ∧ R.card = 24 := by
  refine ⟨by rw [maxLeftNonRedundantCard_eq]; rfl, by rw [maxRightNonRedundantCard_eq]; rfl, ?_⟩
  obtain ⟨G, R, hτ, hδ, hno, hsubL, _, hnrL, _, hcard⟩ :=
    exists_simple_nonRedundant_card_eq 3 4 1
  exact ⟨G, R, hτ, hδ, hno, hsubL, hnrL, hcard⟩

/-! ### Part 2: Non-Trivial Height-2 B+-Tree Witnesses for Algorithms 3 and 4 (`t = 2`) -/

/-- Well-formed height-2 B+-tree (`t = 2`) with keys `1, 2, 3, 4`. -/
@[expose] def sampleLeftTree : BPlusTree ℕ ℕ :=
  .node (.leaf [(1, 10), (2, 20)]) [(3, .leaf [(3, 30), (4, 40)])]

/-- Well-formed height-1 B+-tree (`t = 2`) with keys `6, 7`. -/
@[expose] def sampleRightLeaf : BPlusTree ℕ ℕ :=
  .leaf [(6, 60), (7, 70)]

/-- Well-formed height-2 B+-tree (`t = 2`) with keys `6, 7, 8, 9`. -/
@[expose] def sampleRightTree : BPlusTree ℕ ℕ :=
  .node (.leaf [(6, 60), (7, 70)]) [(8, .leaf [(8, 80), (9, 90)])]

private theorem toList_sampleLeftTree :
    sampleLeftTree.toList = [(1, 10), (2, 20), (3, 30), (4, 40)] := rfl

private theorem toList_sampleRightLeaf :
    sampleRightLeaf.toList = [(6, 60), (7, 70)] := rfl

private theorem toList_sampleRightTree :
    sampleRightTree.toList = [(6, 60), (7, 70), (8, 80), (9, 90)] := rfl

private theorem height_sampleLeftTree : sampleLeftTree.height = 2 := rfl

private theorem height_sampleRightLeaf : sampleRightLeaf.height = 1 := rfl

private theorem height_sampleRightTree : sampleRightTree.height = 2 := rfl

/-- `sampleLeftTree` is well-formed at minimum degree `t = 2`. -/
theorem sampleLeftTree_isWF : IsWF 2 sampleLeftTree := by
  have hocc1 : Occupied 2 (BPlusTree.leaf [(1, 10), (2, 20)]) := .leaf (by simp) (by simp)
  have hocc2 : Occupied 2 (BPlusTree.leaf [(3, 30), (4, 40)]) := .leaf (by simp) (by simp)
  refine ⟨by omega, by simp [sampleLeftTree], fun _ ↦ by simp [sampleLeftTree], ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [sampleLeftTree, children_node, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption
  · refine .node .leaf (fun e he ↦ ?_) (fun e he ↦ ?_)
    · simp only [List.mem_singleton] at he; subst he; exact .leaf
    · simp only [List.mem_singleton] at he; subst he; rfl
  · refine .node .leaf (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact .leaf)
      ?_ (List.pairwise_singleton _ _) ?_
    · intro e he p hp
      simp only [List.mem_singleton] at he
      subst he
      simp only [Branch.child_mk, toList_leaf, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
    · intro e he p hp
      simp only [List.mem_singleton] at he
      subst he
      simp only [toList_leaf, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
  · rw [toList_sampleLeftTree]
    exact List.isSortedAssoc_cons_iff.2 ⟨by simp,
      List.isSortedAssoc_cons_iff.2 ⟨by simp,
        List.isSortedAssoc_cons_iff.2 ⟨by simp,
          List.isSortedAssoc_cons_iff.2 ⟨by simp, List.isSortedAssoc_nil⟩⟩⟩⟩

/-- `sampleRightLeaf` is well-formed at minimum degree `t = 2`. -/
theorem sampleRightLeaf_isWF : IsWF 2 sampleRightLeaf := by
  refine ⟨by omega, by simp [sampleRightLeaf], fun h ↦ absurd rfl (h _), by simp [sampleRightLeaf],
    .leaf, .leaf, ?_⟩
  rw [toList_sampleRightLeaf]
  exact List.isSortedAssoc_cons_iff.2 ⟨by simp,
    List.isSortedAssoc_cons_iff.2 ⟨by simp, List.isSortedAssoc_nil⟩⟩

/-- `sampleRightTree` is well-formed at minimum degree `t = 2`. -/
theorem sampleRightTree_isWF : IsWF 2 sampleRightTree := by
  have hocc1 : Occupied 2 (BPlusTree.leaf [(6, 60), (7, 70)]) := .leaf (by simp) (by simp)
  have hocc2 : Occupied 2 (BPlusTree.leaf [(8, 80), (9, 90)]) := .leaf (by simp) (by simp)
  refine ⟨by omega, by simp [sampleRightTree], fun _ ↦ by simp [sampleRightTree], ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [sampleRightTree, children_node, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption
  · refine .node .leaf (fun e he ↦ ?_) (fun e he ↦ ?_)
    · simp only [List.mem_singleton] at he; subst he; exact .leaf
    · simp only [List.mem_singleton] at he; subst he; rfl
  · refine .node .leaf (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact .leaf)
      ?_ (List.pairwise_singleton _ _) ?_
    · intro e he p hp
      simp only [List.mem_singleton] at he
      subst he
      simp only [Branch.child_mk, toList_leaf, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
    · intro e he p hp
      simp only [List.mem_singleton] at he
      subst he
      simp only [toList_leaf, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
  · rw [toList_sampleRightTree]
    exact List.isSortedAssoc_cons_iff.2 ⟨by simp,
      List.isSortedAssoc_cons_iff.2 ⟨by simp,
        List.isSortedAssoc_cons_iff.2 ⟨by simp,
          List.isSortedAssoc_cons_iff.2 ⟨by simp, List.isSortedAssoc_nil⟩⟩⟩⟩

/-- Unequal-height join witness (`height 2` joined with `height 1`): produces a well-formed
tree of length `6`, preserves height `= 2` strictly (since `sampleLeftTree.width = 1 ≤ 2`),
and satisfies Theorem 4's page-access bound (`≤ 7`). -/
theorem sampleJoin_unequalHeight_witness :
    let out := bPlusJoinM 2 sampleLeftTree sampleRightLeaf
    IsWF 2 out.ret ∧ out.ret.toList.length = 6 ∧ out.ret.height = 2 ∧ out.time ≤ 7 := by
  have hord : ∀ p ∈ sampleLeftTree.toList, ∀ q ∈ sampleRightLeaf.toList, p.1 < q.1 := by
    intro p hp q hq
    rw [toList_sampleLeftTree] at hp
    rw [toList_sampleRightLeaf] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl <;> omega
  have hcorr := bPlusJoinM_correct sampleLeftTree_isWF sampleRightLeaf_isWF hord
  have htime := time_bPlusJoinM_le 2 sampleLeftTree sampleRightLeaf
  have hW : sampleLeftTree.width ≤ 2 * 2 - 2 := by simp [sampleLeftTree]
  refine ⟨hcorr.1, ?_,
    (hcorr.2.2.2.2.1 (by rw [height_sampleLeftTree, height_sampleRightLeaf]; omega) hW).trans
      height_sampleLeftTree, ?_⟩
  · rw [hcorr.2.1, toList_sampleLeftTree, toList_sampleRightLeaf]
    rfl
  · rw [height_sampleLeftTree, height_sampleRightLeaf] at htime
    omega

/-- Equal-height join witness (`height 2` joined with `height 2`): produces a well-formed
8-entry B+-tree in at most `5` pages (Theorem 4). -/
theorem sampleJoin_equalHeight_witness :
    let out := bPlusJoinM 2 sampleLeftTree sampleRightTree
    IsWF 2 out.ret ∧ out.ret.toList.length = 8 ∧ out.time ≤ 5 := by
  have hord : ∀ p ∈ sampleLeftTree.toList, ∀ q ∈ sampleRightTree.toList, p.1 < q.1 := by
    intro p hp q hq
    rw [toList_sampleLeftTree] at hp
    rw [toList_sampleRightTree] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> omega
  have hcorr := bPlusJoinM_correct sampleLeftTree_isWF sampleRightTree_isWF hord
  have htime := time_bPlusJoinM_le 2 sampleLeftTree sampleRightTree
  refine ⟨hcorr.1, ?_, ?_⟩
  · rw [hcorr.2.1, toList_sampleLeftTree, toList_sampleRightTree]
    rfl
  · rw [height_sampleLeftTree, height_sampleRightTree] at htime
    omega

/-- Interior split witness for Algorithm 4 (`bPlusSplitM`) and Theorem 5: splitting the
8-entry joined tree around key `4` (inside a leaf) produces two non-empty well-formed
B+-trees partitioning keys `< 4` and `≥ 4`, with page cost bounded by `34 * log_2(8) + 17`,
and inhabits `WFBPlusTree ℕ ℕ 2`. -/
theorem sampleSplit_interior_witness :
    let joined := (bPlusJoinM 2 sampleLeftTree sampleRightTree).ret
    let out := bPlusSplitM 2 4 joined
    ∃ T : WFBPlusTree ℕ ℕ 2,
      T.tree = joined ∧
      IsWF 2 out.ret.1 ∧ IsWF 2 out.ret.2 ∧
      out.ret.1.toList ≠ [] ∧ out.ret.2.toList ≠ [] ∧
      out.ret.1.toList ++ out.ret.2.toList = joined.toList ∧
      (∀ p ∈ out.ret.1.toList, p.1 < 4) ∧
      (∀ p ∈ out.ret.2.toList, 4 ≤ p.1) ∧
      (out.time : ℝ) ≤ 34 * Real.logb (2 : ℝ) (8 : ℝ) + 17 := by
  have hord : ∀ p ∈ sampleLeftTree.toList, ∀ q ∈ sampleRightTree.toList, p.1 < q.1 := by
    intro p hp q hq
    rw [toList_sampleLeftTree] at hp
    rw [toList_sampleRightTree] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> omega
  have hj := bPlusJoinM_correct sampleLeftTree_isWF sampleRightTree_isWF hord
  set joined := (bPlusJoinM 2 sampleLeftTree sampleRightTree).ret
  have hj_wf : IsWF 2 joined := hj.1
  have hj_list : joined.toList = sampleLeftTree.toList ++ sampleRightTree.toList := hj.2.1
  have hj_size : joined.size = 8 := by
    rw [← length_toList, hj_list, toList_sampleLeftTree, toList_sampleRightTree]
    rfl
  have hsp := bPlusSplitM_correct 4 hj_wf
  have hmem1 : (1, 10) ∈ joined.toList := by
    rw [hj_list, toList_sampleLeftTree]; simp
  have hmem9 : (9, 90) ∈ joined.toList := by
    rw [hj_list, toList_sampleRightTree]; simp
  have hne1 : (bPlusSplitM 2 4 joined).ret.1.toList ≠ [] := by
    intro hnil
    rw [← hsp.2.2.1, hnil, List.nil_append] at hmem1
    have := hsp.2.2.2.2.1 (1, 10) hmem1
    omega
  have hne2 : (bPlusSplitM 2 4 joined).ret.2.toList ≠ [] := by
    intro hnil
    rw [← hsp.2.2.1, hnil, List.append_nil] at hmem9
    have := hsp.2.2.2.1 (9, 90) hmem9
    omega
  have hlog := time_bPlusSplitM_le_logb (B := 2) 4 hj_wf (τ := 8) (by omega) (by omega) (by omega)
  exact ⟨⟨joined, hj_wf⟩, rfl, hsp.1, hsp.2.1, hne1, hne2, hsp.2.2.1, hsp.2.2.2.1,
    hsp.2.2.2.2.1, hlog⟩

end Papers.arxiv_2306_13937
