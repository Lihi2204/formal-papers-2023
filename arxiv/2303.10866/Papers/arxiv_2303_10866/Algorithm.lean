module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10866.Reduction
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 (`KFVD`): Implementation, Soundness, Completeness, and Complexity (`arXiv:2303.10866`)

This module implements the computable branching algorithm `Algorithm 2` (`KFVD`) from Sections 3–5
of `arXiv:2303.10866` (`main.tex`) and proves its three core
structural inductions on `phi4 W U`:

* `kfvdBranch`, `kfvdAlgo`: computable `Algorithm 2` (`KFVD`) implementing Subroutines 0–4 with
  sequential dominance pruning `pruneDominated` and the `y ∈ 𝒮ₓ ∩ U` preference in Subroutine 3.
* `kfvdBranch_sound`: soundness of all explored leaves, witness minimality, and
  `1 ≤ leaves.length ≤ nodeCount ≤ workSteps`.
* `kfvdBranch_complete`: every inclusion-wise minimal plain KFVD with sinks in `U` appears
  verbatim in `(kfvdBranch D W U).leaves`.
* `kfvdBranch_complexity`: Measure & Conquer upper bounds on `leaves.length`, `nodeCount`, and
  `workSteps` at base `branchBase4 = 1098267 / 1000000`.
-/

public section

namespace Papers.arxiv_2303_10866

variable {V : Type*}

/-! ### Algorithm 2 (`KFVD`) -/

/-- Recursive core of `Algorithm 2` (`KFVD`) on `(D[W], U)`. Applies Subroutine 0 (`reduceRR23`),
Reduction Rule 1 (`U' = ∅`), and Subroutines 1–4 with sequential dominance pruning `pruneDominated`
and the `y ∈ 𝒮ₓ ∩ U'` preference in Subroutine 3. -/
def kfvdBranch [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    (W U : Finset V) : KFVDResult V :=
  match hred : reduceRR23 D W (U ∩ W) with
  | (W', U', rrSteps) =>
    let localWork := (rrSteps + 1) * (W.card + 1) ^ 3 + 1
    if hU'_empty : U' = ∅ then
      { val := W'.card, sol := W', leaves := [W'], nodeCount := 1, workSteps := localWork }
    else
      match hsub1 : (U'.filter fun v ↦ 15 ≤ drop4 D W' U' v).sort with
      | x :: _ =>
        let r1 := (kfvdBranch D (updateSink D W' U' x).1 (updateSink D W' U' x).2).addPrefix
          (outNbrs D W' x)
        let r2 := kfvdBranch D W' (U'.erase x)
        combineResults localWork r1 [r2]
      | [] =>
        match hsub2 : (U'.filter fun v ↦ survivingSet D W' U' v = ∅).sort with
        | x :: _ =>
          let r0 := (kfvdBranch D (updateSink D W' U' x).1 (updateSink D W' U' x).2).addPrefix
            (outNbrs D W' x)
          let C := (candSinkSet D W' U' x).sort
          let rest := C.attach.map fun ⟨s, _⟩ ↦
            (kfvdBranch D (updateSink D W' U' s).1 (updateSink D W' U' s).2).addPrefix
              (outNbrs D W' s)
          combineResults localWork r0 rest
        | [] =>
          match hmax : argMaxList (fun v ↦ (nbrs D W' v ∩ U').card) U'.sort with
          | none =>
            { val := W'.card, sol := W', leaves := [W'], nodeCount := 1, workSteps := localWork }
          | some x =>
            if hdeg : 1 ≤ (nbrs D W' x ∩ U').card then
              match pickSub3Y D W' U' x with
              | none =>
                { val := W'.card, sol := W', leaves := [W'], nodeCount := 1,
                  workSteps := localWork }
              | some y =>
                let L := (outReach D W' U' y).sort
                let B := pruneDominated D W' L
                let r0 := (kfvdBranch D (updateSink D W' U' x).1
                  (updateSink D W' U' x).2).addPrefix (outNbrs D W' x)
                let rest := (List.finRange B.length).map fun i ↦
                  let ch := updateInstance D W' U' (some B[i]) (B.take i.val).toFinset
                  (kfvdBranch D ch.1 ch.2).addPrefix (outNbrs D W' B[i])
                combineResults localWork r0 rest
            else
              match (survivingSet D W' U' x).sort with
              | [] =>
                { val := W'.card, sol := W', leaves := [W'], nodeCount := 1,
                  workSteps := localWork }
              | y :: _ =>
                let r0 := (kfvdBranch D (updateSink D W' U' x).1
                  (updateSink D W' U' x).2).addPrefix (outNbrs D W' x)
                match hs : (outReach D W' U' y).sort with
                | [] => combineResults localWork r0 []
                | s :: _ =>
                  let r1 := (kfvdBranch D (updateSink D W' U' s).1
                    (updateSink D W' U' s).2).addPrefix (outNbrs D W' s)
                  combineResults localWork r0 [r1]
termination_by phi4 W U
decreasing_by
  · have hsp := reduceRR23_spec D W (U ∩ W); rw [hred] at hsp
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hxU : x ∈ U' := by
      have hmem : x ∈ U'.filter fun v ↦ 15 ≤ drop4 D W' U' v := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsub1]; exact List.mem_cons_self
      exact (Finset.mem_filter.mp hmem).1
    exact phi4_updateSink_lt_of_le (hsp.2.2.1 Finset.inter_subset_right) hphi hxU
  · have hsp := reduceRR23_spec D W (U ∩ W); rw [hred] at hsp
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hxU : x ∈ U' := by
      have hmem : x ∈ U'.filter fun v ↦ 15 ≤ drop4 D W' U' v := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsub1]; exact List.mem_cons_self
      exact (Finset.mem_filter.mp hmem).1
    exact phi4_erase_lt_of_le (hsp.2.2.1 Finset.inter_subset_right) hphi hxU
  · have hsp := reduceRR23_spec D W (U ∩ W); rw [hred] at hsp
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hxU : x ∈ U' := by
      have hmem : x ∈ U'.filter fun v ↦ survivingSet D W' U' v = ∅ := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsub2]; exact List.mem_cons_self
      exact (Finset.mem_filter.mp hmem).1
    exact phi4_updateSink_lt_of_le (hsp.2.2.1 Finset.inter_subset_right) hphi hxU
  · have hsp := reduceRR23_spec D W (U ∩ W); rw [hred] at hsp
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hsU : s ∈ U' := candSinkSet_subset_U D W' U' x ((Finset.mem_sort (r := (· ≤ ·))).mp ‹_›)
    exact phi4_updateSink_lt_of_le (hsp.2.2.1 Finset.inter_subset_right) hphi hsU
  · have hsp := reduceRR23_spec D W (U ∩ W); rw [hred] at hsp
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hxU : x ∈ U' := (Finset.mem_sort (r := (· ≤ ·))).mp (argMaxList_mem hmax)
    exact phi4_updateSink_lt_of_le (hsp.2.2.1 Finset.inter_subset_right) hphi hxU
  · have hsp := reduceRR23_spec D W (U ∩ W); rw [hred] at hsp
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hiU : B[i] ∈ U' := by
      have hmem := pruneDominated_subset D W' L B[i] (List.getElem_mem i.isLt)
      exact (mem_outReach_iff.mp ((Finset.mem_sort (r := (· ≤ ·))).mp hmem)).1
    exact phi4_updateInstance_some_lt_of_le (hsp.2.2.1 Finset.inter_subset_right) hphi hiU
  · have hsp := reduceRR23_spec D W (U ∩ W); rw [hred] at hsp
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hxU : x ∈ U' := (Finset.mem_sort (r := (· ≤ ·))).mp (argMaxList_mem hmax)
    exact phi4_updateSink_lt_of_le (hsp.2.2.1 Finset.inter_subset_right) hphi hxU
  · have hsp := reduceRR23_spec D W (U ∩ W); rw [hred] at hsp
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hsU : s ∈ U' := by
      have hmem : s ∈ outReach D W' U' y := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hs]; exact List.mem_cons_self
      exact (mem_outReach_iff.mp hmem).1
    exact phi4_updateSink_lt_of_le (hsp.2.2.1 Finset.inter_subset_right) hphi hsU

/-- Top-level `Algorithm 2` (`KFVD`) entry point on a finite loopless digraph `D`. -/
def kfvdAlgo [Fintype V] [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] : KFVDResult V :=
  kfvdBranch D Finset.univ Finset.univ

theorem kfvdAlgo_eq_kfvdBranch [Fintype V] [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] :
    kfvdAlgo D = kfvdBranch D Finset.univ Finset.univ := by rfl

/-! ### Soundness of `kfvdBranch` -/

private structure BranchSound [DecidableEq V] (D : Digraph V) (W : Finset V)
    (r : KFVDResult V) : Prop where
  leaves_kfvd : ∀ S ∈ r.leaves, IsKFVDIn D W S
  sol_mem : r.sol ∈ r.leaves
  val_eq : r.val = r.sol.card
  val_le : ∀ S ∈ r.leaves, r.val ≤ S.card
  leaves_pos : 1 ≤ r.leaves.length
  leaves_le_nodes : r.leaves.length ≤ r.nodeCount
  nodes_le_work : r.nodeCount ≤ r.workSteps

private theorem branchSound_leaf [DecidableEq V] {D : Digraph V} {W : Finset V}
    {localWork : ℕ} (hlw : 1 ≤ localWork) :
    BranchSound D W
      { val := W.card, sol := W, leaves := [W], nodeCount := 1, workSteps := localWork } := by
  refine ⟨?_, List.mem_cons_self, rfl, ?_, le_rfl, le_rfl, hlw⟩
  · intro S hS
    rw [List.mem_singleton.mp hS]
    exact ⟨Finset.Subset.refl W, by rw [Finset.sdiff_self]; exact isKnotFreeIn_empty D⟩
  · intro S hS; rw [List.mem_singleton.mp hS]

private theorem branchSound_addPrefix [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W : Finset V} {s : V} {r : KFVDResult V}
    (hsW : s ∈ W) (hr : BranchSound D (W \ reachSet D W s) r) :
    BranchSound D W (r.addPrefix (outNbrs D W s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [addPrefix_leaves] at hS
    obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hS
    exact (prop2_backward_isKFVDIn hsW (hr.leaves_kfvd S' hS')).1
  · rw [addPrefix_sol, addPrefix_leaves]
    exact List.mem_map.mpr ⟨r.sol, hr.sol_mem, rfl⟩
  · have hdisj := (prop2_backward_isKFVDIn hsW (hr.leaves_kfvd r.sol hr.sol_mem)).2.1
    rw [addPrefix_val, addPrefix_sol, Finset.card_union_of_disjoint hdisj, hr.val_eq]
  · intro S hS
    rw [addPrefix_leaves] at hS
    obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hS
    have hdisj := (prop2_backward_isKFVDIn hsW (hr.leaves_kfvd S' hS')).2.1
    rw [addPrefix_val, Finset.card_union_of_disjoint hdisj]
    exact Nat.add_le_add_left (hr.val_le S' hS') _
  · rw [addPrefix_leaves_length]; exact hr.leaves_pos
  · rw [addPrefix_leaves_length, addPrefix_nodeCount]; exact hr.leaves_le_nodes
  · rw [addPrefix_nodeCount, addPrefix_workSteps]; exact hr.nodes_le_work

private theorem branchSound_combine [DecidableEq V] {D : Digraph V} {W : Finset V}
    {localWork : ℕ} {first : KFVDResult V} {rest : List (KFVDResult V)}
    (hlw : 1 ≤ localWork) (h1 : BranchSound D W first)
    (hrest : ∀ r ∈ rest, BranchSound D W r) :
    BranchSound D W (combineResults localWork first rest) := by
  set b := rest.foldl pickBetter first
  have hb := foldl_pickBetter_spec rest first
  have hb1 : b = first ∨ b ∈ rest := hb.1
  have hbest_sound : BranchSound D W b := by
    rcases hb1 with h | h
    · rw [h]; exact h1
    · exact hrest b h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases mem_combineResults_leaves.mp hS with h | ⟨r, hr, hSr⟩
    · exact h1.leaves_kfvd S h
    · exact (hrest r hr).leaves_kfvd S hSr
  · rw [mem_combineResults_leaves, combineResults_sol]
    change b.sol ∈ first.leaves ∨ ∃ r ∈ rest, b.sol ∈ r.leaves
    rcases hb1 with h | h
    · exact Or.inl (by rw [h]; exact h1.sol_mem)
    · exact Or.inr ⟨b, h, hbest_sound.sol_mem⟩
  · rw [combineResults_val, combineResults_sol]; exact hbest_sound.val_eq
  · intro S hS
    rw [combineResults_val]
    rcases mem_combineResults_leaves.mp hS with h | ⟨r, hr, hSr⟩
    · exact hb.2.1.trans (h1.val_le S h)
    · exact (hb.2.2 r hr).trans ((hrest r hr).val_le S hSr)
  · rw [length_combineResults_leaves]; have := h1.leaves_pos; omega
  · rw [length_combineResults_leaves, combineResults_nodeCount]
    have hsum : (rest.map fun r ↦ r.leaves.length).sum ≤ (rest.map (·.nodeCount)).sum :=
      List.sum_le_sum fun r hr ↦ (hrest r hr).leaves_le_nodes
    have := h1.leaves_le_nodes
    omega
  · rw [combineResults_nodeCount, combineResults_workSteps]
    have hsum : (rest.map (·.nodeCount)).sum ≤ (rest.map (·.workSteps)).sum :=
      List.sum_le_sum fun r hr ↦ (hrest r hr).nodes_le_work
    have := h1.nodes_le_work
    omega

private theorem branchSound_of_reduceRR23 [LinearOrder V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {r : KFVDResult V}
    (hr : BranchSound D (reduceRR23 D W (U ∩ W)).1 r) :
    BranchSound D W r :=
  ⟨fun S hS ↦ reduceRR23_backward_isKFVDIn (hr.leaves_kfvd S hS),
    hr.sol_mem, hr.val_eq, hr.val_le, hr.leaves_pos, hr.leaves_le_nodes, hr.nodes_le_work⟩

/-- Soundness of `kfvdBranch`: every explored leaf is a valid plain KFVD of `D[W]`, `sol ∈ leaves`,
`val = sol.card` minimizes leaf cardinality, and `1 ≤ leaves.length ≤ nodeCount ≤ workSteps`. -/
theorem kfvdBranch_sound [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    (W U : Finset V) :
    (∀ S ∈ (kfvdBranch D W U).leaves, IsKFVDIn D W S) ∧
      (kfvdBranch D W U).sol ∈ (kfvdBranch D W U).leaves ∧
      (kfvdBranch D W U).val = (kfvdBranch D W U).sol.card ∧
      (∀ S ∈ (kfvdBranch D W U).leaves, (kfvdBranch D W U).val ≤ S.card) ∧
      1 ≤ (kfvdBranch D W U).leaves.length ∧
      (kfvdBranch D W U).leaves.length ≤ (kfvdBranch D W U).nodeCount ∧
      (kfvdBranch D W U).nodeCount ≤ (kfvdBranch D W U).workSteps := by
  suffices h : BranchSound D W (kfvdBranch D W U) from
    ⟨h.leaves_kfvd, h.sol_mem, h.val_eq, h.val_le, h.leaves_pos, h.leaves_le_nodes, h.nodes_le_work⟩
  induction hn : phi4 W U using Nat.strong_induction_on generalizing W U with
  | ind n ih =>
    subst hn
    apply branchSound_of_reduceRR23 (U := U)
    have hsp := reduceRR23_spec D W (U ∩ W)
    rw [kfvdBranch]
    generalize hred : reduceRR23 D W (U ∩ W) = red at hsp ⊢
    rcases red with ⟨W', U', rrSteps⟩
    dsimp only at hsp ⊢
    have hU' : U' ⊆ W' := hsp.2.2.1 Finset.inter_subset_right
    have hphi : phi4 W' U' ≤ phi4 W U :=
      hsp.2.2.2.2.1.trans_eq (phi4_congr_inter W U).symm
    have hlw : 1 ≤ (rrSteps + 1) * (W.card + 1) ^ 3 + 1 := by omega
    split_ifs with hU'_empty
    · exact branchSound_leaf hlw
    · split
      · rename_i x xs hsub1
        have hxU : x ∈ U' := by
          have hmem : x ∈ U'.filter fun v ↦ 15 ≤ drop4 D W' U' v := by
            rw [← Finset.mem_sort (r := (· ≤ ·)), hsub1]; exact List.mem_cons_self
          exact (Finset.mem_filter.mp hmem).1
        have hr1 : BranchSound D (W' \ reachSet D W' x)
            (kfvdBranch D (updateSink D W' U' x).1 (updateSink D W' U' x).2) := by
          rw [← updateSink_fst D W' U' x]
          exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU) _ _ rfl
        have hr2 := ih _ (phi4_erase_lt_of_le hU' hphi hxU) _ _ rfl
        exact branchSound_combine hlw (branchSound_addPrefix (hU' hxU) hr1)
          (fun r hr ↦ (List.mem_singleton.mp hr) ▸ hr2)
      · rename_i hsub1
        split
        · rename_i x xs hsub2
          have hxU : x ∈ U' := by
            have hmem : x ∈ U'.filter fun v ↦ survivingSet D W' U' v = ∅ := by
              rw [← Finset.mem_sort (r := (· ≤ ·)), hsub2]; exact List.mem_cons_self
            exact (Finset.mem_filter.mp hmem).1
          have hr0 : BranchSound D (W' \ reachSet D W' x)
              (kfvdBranch D (updateSink D W' U' x).1 (updateSink D W' U' x).2) := by
            rw [← updateSink_fst D W' U' x]
            exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU) _ _ rfl
          refine branchSound_combine hlw (branchSound_addPrefix (hU' hxU) hr0) ?_
          intro r hr
          obtain ⟨⟨s, hs⟩, _, rfl⟩ := List.mem_map.mp hr
          have hsU : s ∈ U' :=
            candSinkSet_subset_U D W' U' x ((Finset.mem_sort (r := (· ≤ ·))).mp hs)
          have hrs : BranchSound D (W' \ reachSet D W' s)
              (kfvdBranch D (updateSink D W' U' s).1 (updateSink D W' U' s).2) := by
            rw [← updateSink_fst D W' U' s]
            exact ih _ (phi4_updateSink_lt_of_le hU' hphi hsU) _ _ rfl
          exact branchSound_addPrefix (hU' hsU) hrs
        · rename_i hsub2
          split
          · exact branchSound_leaf hlw
          · rename_i x hmax
            have hxU : x ∈ U' := (Finset.mem_sort (r := (· ≤ ·))).mp (argMaxList_mem hmax)
            split_ifs with hdeg
            · split
              · exact branchSound_leaf hlw
              · rename_i y hyopt
                have hr0 : BranchSound D (W' \ reachSet D W' x)
                    (kfvdBranch D (updateSink D W' U' x).1 (updateSink D W' U' x).2) := by
                  rw [← updateSink_fst D W' U' x]
                  exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU) _ _ rfl
                refine branchSound_combine hlw (branchSound_addPrefix (hU' hxU) hr0) ?_
                intro r hr
                set L := (outReach D W' U' y).sort
                set B := pruneDominated D W' L
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
                have hiU : B[i] ∈ U' := by
                  have hmem := pruneDominated_subset D W' L B[i] (List.getElem_mem i.isLt)
                  exact (mem_outReach_iff.mp ((Finset.mem_sort (r := (· ≤ ·))).mp hmem)).1
                have hri : BranchSound D (W' \ reachSet D W' B[i])
                    (kfvdBranch D
                      (updateInstance D W' U' (some B[i]) (B.take i.val).toFinset).1
                      (updateInstance D W' U' (some B[i]) (B.take i.val).toFinset).2) := by
                  rw [← updateSink_fst D W' U' B[i],
                    ← updateInstance_some_fst D W' U' (B.take i.val).toFinset B[i]]
                  exact ih _ (phi4_updateInstance_some_lt_of_le hU' hphi hiU) _ _ rfl
                exact branchSound_addPrefix (hU' hiU) hri
            · split
              · exact branchSound_leaf hlw
              · rename_i y ys hy_sort
                have hr0 : BranchSound D (W' \ reachSet D W' x)
                    (kfvdBranch D (updateSink D W' U' x).1 (updateSink D W' U' x).2) := by
                  rw [← updateSink_fst D W' U' x]
                  exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU) _ _ rfl
                split
                · exact branchSound_combine hlw (branchSound_addPrefix (hU' hxU) hr0)
                    (fun _ h ↦ (List.not_mem_nil h).elim)
                · rename_i s ss hs_sort
                  have hsU : s ∈ U' := by
                    have hmem : s ∈ outReach D W' U' y := by
                      rw [← Finset.mem_sort (r := (· ≤ ·)), hs_sort]; exact List.mem_cons_self
                    exact (mem_outReach_iff.mp hmem).1
                  have hr1 : BranchSound D (W' \ reachSet D W' s)
                      (kfvdBranch D (updateSink D W' U' s).1 (updateSink D W' U' s).2) := by
                    rw [← updateSink_fst D W' U' s]
                    exact ih _ (phi4_updateSink_lt_of_le hU' hphi hsU) _ _ rfl
                  exact branchSound_combine hlw (branchSound_addPrefix (hU' hxU) hr0)
                    (fun r hr ↦ (List.mem_singleton.mp hr) ▸ branchSound_addPrefix (hU' hsU) hr1)

/-! ### Completeness of `kfvdBranch` for all minimal KFVDs -/

/-- Completeness of `kfvdBranch`: every inclusion-wise minimal plain KFVD `S` of `D[W]` whose
sinks lie in `U` appears verbatim in `(kfvdBranch D W U).leaves`. -/
theorem kfvdBranch_complete [LinearOrder V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    {W U S : Finset V} (hU : U ⊆ W) (hpm : IsPlainMinimalWithSinksIn D W U S) :
    S ∈ (kfvdBranch D W U).leaves := by
  induction hn : phi4 W U using Nat.strong_induction_on generalizing W U S with
  | ind n ih =>
    subst hn
    have hinter : U ∩ W = U := Finset.inter_eq_left.mpr hU
    have hsp := reduceRR23_spec D W U
    have hpm_red := reduceRR23_forward_plainMinimal hpm
    rw [kfvdBranch, hinter]
    generalize hred : reduceRR23 D W U = red at hsp hpm_red ⊢
    rcases red with ⟨W', U', rrSteps⟩
    dsimp only at hsp hpm_red ⊢
    have hU' : U' ⊆ W' := hsp.2.2.1 hU
    have hnss : NoSourceSink D W' := hsp.2.2.2.1
    have hphi : phi4 W' U' ≤ phi4 W U := hsp.2.2.2.2.1
    split_ifs with hU'_empty
    · rw [hU'_empty] at hpm_red
      have hS_eq : S = W' :=
        rr1_feasible_eq_univ (isMinimalFeasible_of_isPlainMinimalWithSinksIn hpm_red).feasible
      simp [hS_eq]
    · split
      · rename_i x xs hsub1
        have hxU : x ∈ U' := by
          have hmem : x ∈ U'.filter fun v ↦ 15 ≤ drop4 D W' U' v := by
            rw [← Finset.mem_sort (r := (· ≤ ·)), hsub1]; exact List.mem_cons_self
          exact (Finset.mem_filter.mp hmem).1
        rw [mem_combineResults_leaves]
        rcases subroutine1_plainMinimal (x := x) hpm_red with ⟨_, hS_eq, hpm1⟩ | hpm2
        · left
          rw [addPrefix_leaves]
          refine List.mem_map.mpr ⟨S \ outNbrs D W' x, ?_, hS_eq.symm⟩
          exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU)
            (updateSink_snd_subset_fst D hU' x) hpm1 rfl
        · right
          refine ⟨_, List.mem_cons_self, ?_⟩
          exact ih _ (phi4_erase_lt_of_le hU' hphi hxU)
            ((Finset.erase_subset x U').trans hU') hpm2 rfl
      · rename_i hsub1
        have hsub1_done : Sub1Done D W' U' := sub1Done_of_sort_nil hsub1
        split
        · rename_i x xs hsub2
          have hxU : x ∈ U' := by
            have hmem : x ∈ U'.filter fun v ↦ survivingSet D W' U' v = ∅ := by
              rw [← Finset.mem_sort (r := (· ≤ ·)), hsub2]; exact List.mem_cons_self
            exact (Finset.mem_filter.mp hmem).1
          rw [mem_combineResults_leaves]
          have hmin' := isMinimalFeasible_of_isPlainMinimalWithSinksIn hpm_red
          rcases exists_sink_mem_insert_candSinkSet hU' hxU hmin' with
            hx_sink | ⟨s, hsC, hs_sink⟩
          · left
            rw [addPrefix_leaves]
            obtain ⟨hS_eq, _, hpm1⟩ := prop2_plainMinimal_forward hpm_red hx_sink
            refine List.mem_map.mpr ⟨S \ outNbrs D W' x, ?_, hS_eq.symm⟩
            exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU)
              (updateSink_snd_subset_fst D hU' x) hpm1 rfl
          · right
            have hs_sort : s ∈ (candSinkSet D W' U' x).sort :=
              (Finset.mem_sort (r := (· ≤ ·))).mpr hsC
            have hsU : s ∈ U' := candSinkSet_subset_U D W' U' x hsC
            obtain ⟨hS_eq, _, hpm1⟩ := prop2_plainMinimal_forward hpm_red hs_sink
            refine ⟨_, List.mem_map.mpr ⟨⟨s, hs_sort⟩, List.mem_attach _ _, rfl⟩, ?_⟩
            rw [addPrefix_leaves]
            refine List.mem_map.mpr ⟨S \ outNbrs D W' s, ?_, hS_eq.symm⟩
            exact ih _ (phi4_updateSink_lt_of_le hU' hphi hsU)
              (updateSink_snd_subset_fst D hU' s) hpm1 rfl
        · rename_i hsub2
          have hU'_sort_ne : U'.sort ≠ [] := sort_ne_nil_of_ne_empty hU'_empty
          split
          · rename_i hmax
            exact (argMaxList_ne_none hU'_sort_ne hmax).elim
          · rename_i x hmax
            have hxU : x ∈ U' := (Finset.mem_sort (r := (· ≤ ·))).mp (argMaxList_mem hmax)
            have hSx_ne : (survivingSet D W' U' x).Nonempty :=
              survivingSet_nonempty_of_sort_nil hsub2 hxU
            split_ifs with hdeg
            · obtain ⟨y₀, hy₀_eq, hy₀S, _⟩ := sub3_y_spec hSx_ne
              split
              · rename_i hnone
                rw [hy₀_eq] at hnone; cases hnone
              · rename_i y hy_eq
                have hy_eq' : y = y₀ := by
                  rw [hy₀_eq] at hy_eq; exact Option.some.inj hy_eq.symm
                subst hy_eq'
                rw [mem_combineResults_leaves]
                set L := (outReach D W' U' y).sort
                set B := pruneDominated D W' L
                have hL : ∀ v, v ∈ L ↔ v ∈ outReach D W' U' y := fun v ↦
                  Finset.mem_sort (r := (· ≤ ·))
                rcases subroutine3_plainMinimal hU' hy₀S hL hpm_red with
                  ⟨_, hS_eq, hpm0⟩ | ⟨i, _, hS_eq, hpmi⟩
                · left
                  rw [addPrefix_leaves]
                  refine List.mem_map.mpr ⟨S \ outNbrs D W' x, ?_, hS_eq.symm⟩
                  exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU)
                    (updateSink_snd_subset_fst D hU' x) hpm0 rfl
                · right
                  have hiU : B[i] ∈ U' := by
                    have hmem := pruneDominated_subset D W' L B[i] (List.getElem_mem i.isLt)
                    exact (mem_outReach_iff.mp ((hL B[i]).mp hmem)).1
                  refine ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
                  rw [addPrefix_leaves]
                  refine List.mem_map.mpr ⟨S \ outNbrs D W' B[i], ?_, hS_eq.symm⟩
                  exact ih _ (phi4_updateInstance_some_lt_of_le hU' hphi hiU)
                    (updateInstance_snd_subset_fst D hU' (some B[i]) _) hpmi rfl
            · have hind : ∀ v ∈ U', Disjoint (nbrs D W' v) U' := by
                intro v hv
                have hv_le := argMaxList_max hmax v ((Finset.mem_sort (r := (· ≤ ·))).mpr hv)
                have h0 : (nbrs D W' v ∩ U').card = 0 := by omega
                exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
              split
              · rename_i hy_nil
                exact (sort_ne_nil_of_ne_empty
                  (Finset.nonempty_iff_ne_empty.mp hSx_ne) hy_nil).elim
              · rename_i y ys hy_sort
                have hyS : y ∈ survivingSet D W' U' x := by
                  rw [← Finset.mem_sort (r := (· ≤ ·)), hy_sort]; exact List.mem_cons_self
                split
                · rename_i hs_nil
                  have hempty : outReach D W' U' y = ∅ := by
                    by_contra hne
                    exact sort_ne_nil_of_ne_empty hne hs_nil
                  have hx_sink := subroutine4_empty_plainMinimal hU' hyS hempty hpm_red
                  obtain ⟨hS_eq, _, hpm0⟩ := prop2_plainMinimal_forward hpm_red hx_sink
                  rw [mem_combineResults_leaves]
                  left
                  rw [addPrefix_leaves]
                  refine List.mem_map.mpr ⟨S \ outNbrs D W' x, ?_, hS_eq.symm⟩
                  exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU)
                    (updateSink_snd_subset_fst D hU' x) hpm0 rfl
                · rename_i s ss hs_sort
                  have hs_or : s ∈ outReach D W' U' y := by
                    rw [← Finset.mem_sort (r := (· ≤ ·)), hs_sort]; exact List.mem_cons_self
                  have hsU : s ∈ U' := (mem_outReach_iff.mp hs_or).1
                  have hmin' := isMinimalFeasible_of_isPlainMinimalWithSinksIn hpm_red
                  rw [mem_combineResults_leaves]
                  rcases subroutine4_forced_sink hU' hnss.out_nonempty hsub1_done hind hxU hyS
                      hs_or hmin' with hx_sink | hs_sink
                  · left
                    rw [addPrefix_leaves]
                    obtain ⟨hS_eq, _, hpm0⟩ := prop2_plainMinimal_forward hpm_red hx_sink
                    refine List.mem_map.mpr ⟨S \ outNbrs D W' x, ?_, hS_eq.symm⟩
                    exact ih _ (phi4_updateSink_lt_of_le hU' hphi hxU)
                      (updateSink_snd_subset_fst D hU' x) hpm0 rfl
                  · right
                    obtain ⟨hS_eq, _, hpm1⟩ := prop2_plainMinimal_forward hpm_red hs_sink
                    refine ⟨_, List.mem_cons_self, ?_⟩
                    rw [addPrefix_leaves]
                    refine List.mem_map.mpr ⟨S \ outNbrs D W' s, ?_, hS_eq.symm⟩
                    exact ih _ (phi4_updateSink_lt_of_le hU' hphi hsU)
                      (updateSink_snd_subset_fst D hU' s) hpm1 rfl

/-! ### Measure & Conquer complexity theorem for `kfvdBranch` -/

/-- Main Measure & Conquer complexity theorem for `kfvdBranch`:
for any `U ⊆ W` with reduced instance `(W', U', _) := reduceRR23 D W U`,
1. `leaves.length ≤ branchBase4 ^ (phi4 W' U')`,
2. `nodeCount ≤ (phi4 W' U' + 1) * branchBase4 ^ (phi4 W' U')`, and
3. `workSteps ≤ ((N + 1) ^ 4 + 1) * nodeCount` whenever `W.card ≤ N`. -/
theorem kfvdBranch_complexity [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] (W U : Finset V) (hU : U ⊆ W) :
    let m := phi4 (reduceRR23 D W U).1 (reduceRR23 D W U).2.1
    ((kfvdBranch D W U).leaves.length : ℝ) ≤ branchBase4 ^ m ∧
      ((kfvdBranch D W U).nodeCount : ℝ) ≤ (m + 1 : ℝ) * branchBase4 ^ m ∧
      ∀ N : ℕ, W.card ≤ N →
        (kfvdBranch D W U).workSteps ≤ ((N + 1) ^ 4 + 1) * (kfvdBranch D W U).nodeCount := by
  induction hn : phi4 W U using Nat.strong_induction_on generalizing W U with
  | ind n ih =>
    subst hn
    have hinter : U ∩ W = U := Finset.inter_eq_left.mpr hU
    have hsp := reduceRR23_spec D W U
    rw [kfvdBranch, hinter]
    generalize hred : reduceRR23 D W U = red at hsp ⊢
    rcases red with ⟨W', U', rrSteps⟩
    dsimp only at hsp ⊢
    have hW'_sub : W' ⊆ W := hsp.1
    have hU' : U' ⊆ W' := hsp.2.2.1 hU
    have hnss : NoSourceSink D W' := hsp.2.2.2.1
    have hphi : phi4 W' U' ≤ phi4 W U := hsp.2.2.2.2.1
    have hrr : rrSteps ≤ W.card := hsp.2.2.2.2.2
    have hlw_le : ∀ N : ℕ, W.card ≤ N →
        (rrSteps + 1) * (W.card + 1) ^ 3 + 1 ≤ (N + 1) ^ 4 + 1 := by
      intro N hN
      have h1 : rrSteps + 1 ≤ N + 1 := by omega
      have h2 : (W.card + 1) ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h3 : (rrSteps + 1) * (W.card + 1) ^ 3 ≤ (N + 1) * (N + 1) ^ 3 :=
        Nat.mul_le_mul h1 h2
      have h4 : (N + 1) * (N + 1) ^ 3 = (N + 1) ^ 4 := by ring
      omega
    have hleaf_bound : ((1 : ℕ) : ℝ) ≤ branchBase4 ^ phi4 W' U' ∧
        ((1 : ℕ) : ℝ) ≤ (phi4 W' U' + 1 : ℝ) * branchBase4 ^ phi4 W' U' := by
      have h1 : (1 : ℝ) ≤ branchBase4 ^ phi4 W' U' := one_le_pow₀ one_le_branchBase4
      have hm0 : (0 : ℝ) ≤ (phi4 W' U' : ℝ) := Nat.cast_nonneg _
      exact ⟨by simpa using h1, by simp only [Nat.cast_one]; nlinarith⟩
    split_ifs with hU'_empty
    · refine ⟨hleaf_bound.1, hleaf_bound.2, fun N hN ↦ ?_⟩
      simpa only [mul_one] using hlw_le N hN
    · split
      · -- Subroutine 1
        rename_i x xs hsub1
        have hxF : x ∈ U'.filter fun v ↦ 15 ≤ drop4 D W' U' v := by
          rw [← Finset.mem_sort (r := (· ≤ ·)), hsub1]; exact List.mem_cons_self
        have hxU : x ∈ U' := (Finset.mem_filter.mp hxF).1
        have hx15 : 15 ≤ drop4 D W' U' x := (Finset.mem_filter.mp hxF).2
        have hrec1 := ih _ (phi4_updateSink_lt_of_le hU' hphi hxU) _ _
          (updateSink_snd_subset_fst D hU' x) rfl
        have hrec2 := ih _ (phi4_erase_lt_of_le hU' hphi hxU) _ _
          ((Finset.erase_subset x U').trans hU') rfl
        have hsp1 := reduceRR23_spec D (updateSink D W' U' x).1 (updateSink D W' U' x).2
        have hsp2 := reduceRR23_spec D W' (U'.erase x)
        have hdrop1 := phi4_updateSink_add_drop4 (D := D) (x := x) hU'
        have hdrop2 := phi4_updateNonSinks_singleton hU' hxU
        set m1 := phi4 (reduceRR23 D (updateSink D W' U' x).1 (updateSink D W' U' x).2).1
          (reduceRR23 D (updateSink D W' U' x).1 (updateSink D W' U' x).2).2.1
        set m2 := phi4 (reduceRR23 D W' (U'.erase x)).1 (reduceRR23 D W' (U'.erase x)).2.1
        have hcb := combine_leaves_nodes_bound
          (m := phi4 W' U') (localWork := (rrSteps + 1) * (W.card + 1) ^ 3 + 1)
          (first := (kfvdBranch D (updateSink D W' U' x).1
            (updateSink D W' U' x).2).addPrefix (outNbrs D W' x))
          (rest := [kfvdBranch D W' (U'.erase x)])
          (d0 := drop4 D W' U' x) (ds := [3]) rfl
          ⟨m1, by have := hsp1.2.2.2.2.1; omega, by omega,
            by rw [addPrefix_leaves_length]; exact hrec1.1,
            by rw [addPrefix_nodeCount]; exact hrec1.2.1⟩
          (by intro i; fin_cases i
              refine ⟨m2, ?_, ?_, hrec2.1, hrec2.2.1⟩
              · simp only [List.length_nil, List.getElem_cons_zero]
                have := hsp2.2.2.2.2.1; omega
              · simp only [List.length_nil, List.getElem_cons_zero]; omega)
          (sub1_charSum_le_one hx15)
        refine ⟨hcb.1, hcb.2, fun N hN ↦ combine_work_bound (hlw_le N hN) ?_ ?_⟩
        · have hW1 : (updateSink D W' U' x).1.card ≤ N := by
            rw [updateSink_fst]
            exact (Finset.card_le_card (Finset.sdiff_subset.trans hW'_sub)).trans hN
          rw [addPrefix_workSteps, addPrefix_nodeCount]; exact hrec1.2.2 N hW1
        · intro r hr; rw [List.mem_singleton.mp hr]
          exact hrec2.2.2 N ((Finset.card_le_card hW'_sub).trans hN)
      · rename_i hsub1
        have hsub1_done : Sub1Done D W' U' := sub1Done_of_sort_nil hsub1
        split
        · -- Subroutine 2
          rename_i x xs hsub2
          have hxF : x ∈ U'.filter fun v ↦ survivingSet D W' U' v = ∅ := by
            rw [← Finset.mem_sort (r := (· ≤ ·)), hsub2]; exact List.mem_cons_self
          have hxU : x ∈ U' := (Finset.mem_filter.mp hxF).1
          have hSx : survivingSet D W' U' x = ∅ := (Finset.mem_filter.mp hxF).2
          have hrec0 := ih _ (phi4_updateSink_lt_of_le hU' hphi hxU) _ _
            (updateSink_snd_subset_fst D hU' x) rfl
          have hsp0 := reduceRR23_spec D (updateSink D W' U' x).1 (updateSink D W' U' x).2
          have hdrop0 := phi4_updateSink_add_drop4 (D := D) (x := x) hU'
          set m0 := phi4 (reduceRR23 D (updateSink D W' U' x).1 (updateSink D W' U' x).2).1
            (reduceRR23 D (updateSink D W' U' x).1 (updateSink D W' U' x).2).2.1
          set C := (candSinkSet D W' U' x).sort
          have hC_nd : C.Nodup := Finset.sort_nodup _ _
          have hC_mem : ∀ v, v ∈ C ↔ v ∈ candSinkSet D W' U' x := fun v ↦
            Finset.mem_sort (r := (· ≤ ·))
          have hC_len : C.length = (candSinkSet D W' U' x).card := Finset.length_sort _
          have hwork : ∀ N : ℕ, W.card ≤ N →
              (combineResults ((rrSteps + 1) * (W.card + 1) ^ 3 + 1)
                ((kfvdBranch D (updateSink D W' U' x).1 (updateSink D W' U' x).2).addPrefix
                  (outNbrs D W' x))
                (C.attach.map fun ⟨s, _⟩ ↦
                  (kfvdBranch D (updateSink D W' U' s).1 (updateSink D W' U' s).2).addPrefix
                    (outNbrs D W' s))).workSteps ≤
              ((N + 1) ^ 4 + 1) *
                (combineResults ((rrSteps + 1) * (W.card + 1) ^ 3 + 1)
                  ((kfvdBranch D (updateSink D W' U' x).1 (updateSink D W' U' x).2).addPrefix
                    (outNbrs D W' x))
                  (C.attach.map fun ⟨s, _⟩ ↦
                    (kfvdBranch D (updateSink D W' U' s).1 (updateSink D W' U' s).2).addPrefix
                      (outNbrs D W' s))).nodeCount := by
            intro N hN
            refine combine_work_bound (hlw_le N hN) ?_ ?_
            · have hW0 : (updateSink D W' U' x).1.card ≤ N := by
                rw [updateSink_fst]
                exact (Finset.card_le_card (Finset.sdiff_subset.trans hW'_sub)).trans hN
              rw [addPrefix_workSteps, addPrefix_nodeCount]; exact hrec0.2.2 N hW0
            · intro r hr
              obtain ⟨⟨s, hs⟩, _, rfl⟩ := List.mem_map.mp hr
              have hsU : s ∈ U' := candSinkSet_subset_U D W' U' x ((hC_mem s).mp hs)
              have hrecs := ih _ (phi4_updateSink_lt_of_le hU' hphi hsU) _ _
                (updateSink_snd_subset_fst D hU' s) rfl
              have hWs : (updateSink D W' U' s).1.card ≤ N := by
                rw [updateSink_fst]
                exact (Finset.card_le_card (Finset.sdiff_subset.trans hW'_sub)).trans hN
              rw [addPrefix_workSteps, addPrefix_nodeCount]; exact hrecs.2.2 N hWs
          have hC_le3 := (card_candSinkSet_le_three_and_structure hU' hnss hsub1_done hxU).1
          by_cases hC_le2 : (candSinkSet D W' U' x).card ≤ 2
          · have hcb := combine_leaves_nodes_bound
              (m := phi4 W' U') (localWork := (rrSteps + 1) * (W.card + 1) ^ 3 + 1)
              (first := (kfvdBranch D (updateSink D W' U' x).1
                (updateSink D W' U' x).2).addPrefix (outNbrs D W' x))
              (rest := C.attach.map fun ⟨s, _⟩ ↦
                (kfvdBranch D (updateSink D W' U' s).1 (updateSink D W' U' s).2).addPrefix
                  (outNbrs D W' s))
              (d0 := drop4 D W' U' x) (ds := C.map (drop4 D W' U'))
              (by simp)
              ⟨m0, by have := hsp0.2.2.2.2.1; omega,
                by have := five_le_drop4_of_noSourceSink hU' hnss hxU; omega,
                by rw [addPrefix_leaves_length]; exact hrec0.1,
                by rw [addPrefix_nodeCount]; exact hrec0.2.1⟩
              (by
                intro i
                have hiC : i.val < C.length := by simpa using i.isLt
                have hsC : C[i.val]'hiC ∈ candSinkSet D W' U' x :=
                  (hC_mem _).mp (List.getElem_mem hiC)
                have hsU : C[i.val]'hiC ∈ U' := candSinkSet_subset_U D W' U' x hsC
                have hrecs := ih _ (phi4_updateSink_lt_of_le hU' hphi hsU) _ _
                  (updateSink_snd_subset_fst D hU' (C[i.val]'hiC)) rfl
                have hsps := reduceRR23_spec D
                  (updateSink D W' U' (C[i.val]'hiC)).1 (updateSink D W' U' (C[i.val]'hiC)).2
                have hdrops := phi4_updateSink_add_drop4 (D := D) (x := C[i.val]'hiC) hU'
                set ms := phi4
                  (reduceRR23 D (updateSink D W' U' (C[i.val]'hiC)).1
                    (updateSink D W' U' (C[i.val]'hiC)).2).1
                  (reduceRR23 D (updateSink D W' U' (C[i.val]'hiC)).1
                    (updateSink D W' U' (C[i.val]'hiC)).2).2.1
                refine ⟨ms, ?_, ?_, ?_, ?_⟩
                · simp only [List.getElem_map]; have := hsps.2.2.2.2.1; omega
                · simp only [List.getElem_map]
                  have := five_le_drop4_of_noSourceSink hU' hnss hsU; omega
                · simpa [List.getElem_map, addPrefix_leaves_length, ms] using hrecs.1
                · simpa [List.getElem_map, addPrefix_nodeCount, ms] using hrecs.2.1)
              (sub2_charSum_le_one_of_card_le_two hU' hnss hsub1_done hxU hSx hC_nd hC_mem hC_le2)
            exact ⟨hcb.1, hcb.2, hwork⟩
          · -- `|𝒞ₓ| = 3`: post-RR3 branching vector `[18, 14, 14, 14]`
            have hC_eq3 : (candSinkSet D W' U' x).card = 3 := by omega
            obtain ⟨hdx14, hds14, z, hzU0, hz_sink⟩ :=
              sub2_card_eq_three_post_rr hU' hnss hsub1_done hxU hSx hC_eq3
            have hU0_sub : (updateSink D W' U' x).2 ⊆ (updateSink D W' U' x).1 :=
              updateSink_snd_subset_fst D hU' x
            have hrr_drop4 :
                m0 + 4 ≤ phi4 (updateSink D W' U' x).1 (updateSink D W' U' x).2 :=
              phi4_le_sub_four_of_sink_in_U hU0_sub hsp0.1
                (Finset.subset_inter hsp0.2.1 (hsp0.2.2.1 hU0_sub)) hsp0.2.2.2.1 hzU0 hz_sink
            have hds_eq : List.replicate 3 14 = [14, 14, 14] := rfl
            have hcb := combine_leaves_nodes_bound
              (m := phi4 W' U') (localWork := (rrSteps + 1) * (W.card + 1) ^ 3 + 1)
              (first := (kfvdBranch D (updateSink D W' U' x).1
                (updateSink D W' U' x).2).addPrefix (outNbrs D W' x))
              (rest := C.attach.map fun ⟨s, _⟩ ↦
                (kfvdBranch D (updateSink D W' U' s).1 (updateSink D W' U' s).2).addPrefix
                  (outNbrs D W' s))
              (d0 := 18) (ds := List.replicate 3 14)
              (by simp [hC_len, hC_eq3])
              ⟨m0, by omega, by omega,
                by rw [addPrefix_leaves_length]; exact hrec0.1,
                by rw [addPrefix_nodeCount]; exact hrec0.2.1⟩
              (by
                intro i
                have hiC : i.val < C.length := by simpa using i.isLt
                have hsC : C[i.val]'hiC ∈ candSinkSet D W' U' x :=
                  (hC_mem _).mp (List.getElem_mem hiC)
                have hsU : C[i.val]'hiC ∈ U' := candSinkSet_subset_U D W' U' x hsC
                have hrecs := ih _ (phi4_updateSink_lt_of_le hU' hphi hsU) _ _
                  (updateSink_snd_subset_fst D hU' (C[i.val]'hiC)) rfl
                have hsps := reduceRR23_spec D
                  (updateSink D W' U' (C[i.val]'hiC)).1 (updateSink D W' U' (C[i.val]'hiC)).2
                have hdrops := phi4_updateSink_add_drop4 (D := D) (x := C[i.val]'hiC) hU'
                have h14 := hds14 _ hsC
                set ms := phi4
                  (reduceRR23 D (updateSink D W' U' (C[i.val]'hiC)).1
                    (updateSink D W' U' (C[i.val]'hiC)).2).1
                  (reduceRR23 D (updateSink D W' U' (C[i.val]'hiC)).1
                    (updateSink D W' U' (C[i.val]'hiC)).2).2.1
                refine ⟨ms, ?_, ?_, ?_, ?_⟩
                · simp only [List.getElem_replicate]; have := hsps.2.2.2.2.1; omega
                · simp only [List.getElem_replicate]; omega
                · simpa [List.getElem_map, addPrefix_leaves_length, ms] using hrecs.1
                · simpa [List.getElem_map, addPrefix_nodeCount, ms] using hrecs.2.1)
              (by simpa [hds_eq] using charSum_18_14_14_14_le_one)
            exact ⟨hcb.1, hcb.2, hwork⟩
        · rename_i hsub2
          have hU'_sort_ne : U'.sort ≠ [] := sort_ne_nil_of_ne_empty hU'_empty
          split
          · rename_i hmax
            exact (argMaxList_ne_none hU'_sort_ne hmax).elim
          · rename_i x hmax
            have hxU : x ∈ U' := (Finset.mem_sort (r := (· ≤ ·))).mp (argMaxList_mem hmax)
            have hSx_ne : (survivingSet D W' U' x).Nonempty :=
              survivingSet_nonempty_of_sort_nil hsub2 hxU
            have hrec0 := ih _ (phi4_updateSink_lt_of_le hU' hphi hxU) _ _
              (updateSink_snd_subset_fst D hU' x) rfl
            have hsp0 := reduceRR23_spec D (updateSink D W' U' x).1 (updateSink D W' U' x).2
            have hdrop0 := phi4_updateSink_add_drop4 (D := D) (x := x) hU'
            set m0 := phi4 (reduceRR23 D (updateSink D W' U' x).1 (updateSink D W' U' x).2).1
              (reduceRR23 D (updateSink D W' U' x).1 (updateSink D W' U' x).2).2.1
            split_ifs with hdeg
            · -- Subroutine 3
              obtain ⟨y₀, hy₀_eq, hy₀S, hy₀_pref⟩ := sub3_y_spec hSx_ne
              split
              · rename_i hnone
                rw [hy₀_eq] at hnone; cases hnone
              · rename_i y hy_eq
                have hy_eq' : y = y₀ := by
                  rw [hy₀_eq] at hy_eq; exact Option.some.inj hy_eq.symm
                subst hy_eq'
                set L := (outReach D W' U' y).sort
                set B := pruneDominated D W' L
                have hL_nd : L.Nodup := Finset.sort_nodup _ _
                have hL : ∀ v, v ∈ L ↔ v ∈ outReach D W' U' y := fun v ↦
                  Finset.mem_sort (r := (· ≤ ·))
                have hmax' : ∀ v ∈ U', (nbrs D W' v ∩ U').card ≤ (nbrs D W' x ∩ U').card :=
                  fun v hv ↦ argMaxList_max hmax v ((Finset.mem_sort (r := (· ≤ ·))).mpr hv)
                have hsub3 := sub3_charSum_le_one hU' hnss hsub1_done hmax' hxU hdeg hy₀S
                  hy₀_pref hL_nd hL
                let ds3 := (List.finRange B.length).map fun i ↦
                  drop4 D W' U' B[i] +
                    3 * (((B.take i.val).toFinset ∩ U') \
                      (reachSet D W' B[i] ∪ outReach D W' U' B[i])).card
                have hcb := combine_leaves_nodes_bound
                  (m := phi4 W' U') (localWork := (rrSteps + 1) * (W.card + 1) ^ 3 + 1)
                  (first := (kfvdBranch D (updateSink D W' U' x).1
                    (updateSink D W' U' x).2).addPrefix (outNbrs D W' x))
                  (rest := (List.finRange B.length).map fun i ↦
                    let ch := updateInstance D W' U' (some B[i]) (B.take i.val).toFinset
                    (kfvdBranch D ch.1 ch.2).addPrefix (outNbrs D W' B[i]))
                  (d0 := drop4 D W' U' x) (ds := ds3)
                  (by simp [ds3])
                  ⟨m0, by have := hsp0.2.2.2.2.1; omega,
                    by have := five_le_drop4_of_noSourceSink hU' hnss hxU; omega,
                    by rw [addPrefix_leaves_length]; exact hrec0.1,
                    by rw [addPrefix_nodeCount]; exact hrec0.2.1⟩
                  (by
                    intro i
                    have hiB : i.val < B.length := by simpa using i.isLt
                    have hiU : B[i.val]'hiB ∈ U' := by
                      have hmem := pruneDominated_subset D W' L _ (List.getElem_mem hiB)
                      exact (mem_outReach_iff.mp ((hL _).mp hmem)).1
                    let NS := (B.take i.val).toFinset
                    let ch := updateInstance D W' U' (some (B[i.val]'hiB)) NS
                    have hreci := ih _ (phi4_updateInstance_some_lt_of_le hU' hphi hiU)
                      ch.1 ch.2 (updateInstance_snd_subset_fst D hU' (some (B[i.val]'hiB)) NS) rfl
                    have hspi := reduceRR23_spec D ch.1 ch.2
                    have hdropi := phi4_updateInstance_some_add (D := D) (NS := NS)
                      (x := B[i.val]'hiB) hU'
                    set mi := phi4 (reduceRR23 D ch.1 ch.2).1 (reduceRR23 D ch.1 ch.2).2.1
                    refine ⟨mi, ?_, ?_, ?_, ?_⟩
                    · simp only [ds3, List.getElem_map, List.getElem_finRange, Fin.getElem_fin,
                        Fin.val_cast]
                      have := hspi.2.2.2.2.1; dsimp only [ch, NS, mi] at this hdropi ⊢; omega
                    · simp only [ds3, List.getElem_map, List.getElem_finRange, Fin.getElem_fin,
                        Fin.val_cast]
                      have := five_le_drop4_of_noSourceSink hU' hnss hiU; omega
                    · simpa [List.getElem_map, List.getElem_finRange,
                        addPrefix_leaves_length, ch, NS, mi] using hreci.1
                    · simpa [List.getElem_map, List.getElem_finRange,
                        addPrefix_nodeCount, ch, NS, mi] using hreci.2.1)
                  hsub3.2.2
                refine ⟨hcb.1, hcb.2, fun N hN ↦ combine_work_bound (hlw_le N hN) ?_ ?_⟩
                · have hW0 : (updateSink D W' U' x).1.card ≤ N := by
                    rw [updateSink_fst]
                    exact (Finset.card_le_card (Finset.sdiff_subset.trans hW'_sub)).trans hN
                  rw [addPrefix_workSteps, addPrefix_nodeCount]; exact hrec0.2.2 N hW0
                · intro r hr
                  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
                  have hiU : B[i] ∈ U' := by
                    have hmem := pruneDominated_subset D W' L _ (List.getElem_mem i.isLt)
                    exact (mem_outReach_iff.mp ((hL _).mp hmem)).1
                  let ch := updateInstance D W' U' (some B[i]) (B.take i.val).toFinset
                  have hreci := ih _ (phi4_updateInstance_some_lt_of_le hU' hphi hiU)
                    ch.1 ch.2 (updateInstance_snd_subset_fst D hU' (some B[i]) _) rfl
                  have hWi : ch.1.card ≤ N := by
                    simp only [ch, updateInstance_some_fst, updateSink_fst]
                    exact (Finset.card_le_card (Finset.sdiff_subset.trans hW'_sub)).trans hN
                  rw [addPrefix_workSteps, addPrefix_nodeCount]; exact hreci.2.2 N hWi
            · -- Subroutine 4
              have hind : ∀ v ∈ U', Disjoint (nbrs D W' v) U' := by
                intro v hv
                have hv_le := argMaxList_max hmax v ((Finset.mem_sort (r := (· ≤ ·))).mpr hv)
                have h0 : (nbrs D W' v ∩ U').card = 0 := by omega
                exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
              split
              · rename_i hy_nil
                exact (sort_ne_nil_of_ne_empty
                  (Finset.nonempty_iff_ne_empty.mp hSx_ne) hy_nil).elim
              · rename_i y ys hy_sort
                have hyS : y ∈ survivingSet D W' U' x := by
                  rw [← Finset.mem_sort (r := (· ≤ ·)), hy_sort]; exact List.mem_cons_self
                split
                · -- `R⁺(y) = ∅`: 1 branch with drop ≥ 5
                  have hcb := combine_leaves_nodes_bound
                    (m := phi4 W' U') (localWork := (rrSteps + 1) * (W.card + 1) ^ 3 + 1)
                    (first := (kfvdBranch D (updateSink D W' U' x).1
                      (updateSink D W' U' x).2).addPrefix (outNbrs D W' x))
                    (rest := []) (d0 := drop4 D W' U' x) (ds := []) rfl
                    ⟨m0, by have := hsp0.2.2.2.2.1; omega,
                      by have := five_le_drop4_of_noSourceSink hU' hnss hxU; omega,
                      by rw [addPrefix_leaves_length]; exact hrec0.1,
                      by rw [addPrefix_nodeCount]; exact hrec0.2.1⟩
                    (fun i ↦ (Nat.not_lt_zero i.val i.isLt).elim)
                    (charSum_singleton_le_one
                      (by have := five_le_drop4_of_noSourceSink hU' hnss hxU; omega))
                  refine ⟨hcb.1, hcb.2, fun N hN ↦ combine_work_bound (hlw_le N hN) ?_
                    (fun _ h ↦ (List.not_mem_nil h).elim)⟩
                  have hW0 : (updateSink D W' U' x).1.card ≤ N := by
                    rw [updateSink_fst]
                    exact (Finset.card_le_card (Finset.sdiff_subset.trans hW'_sub)).trans hN
                  rw [addPrefix_workSteps, addPrefix_nodeCount]; exact hrec0.2.2 N hW0
                · -- `s ∈ R⁺(y)`: 2 branches `[drop4 x, drop4 s] ≥ [8, 10]`
                  rename_i s ss hs_sort
                  have hs_or : s ∈ outReach D W' U' y := by
                    rw [← Finset.mem_sort (r := (· ≤ ·)), hs_sort]; exact List.mem_cons_self
                  have hsU : s ∈ U' := (mem_outReach_iff.mp hs_or).1
                  have hrec1 := ih _ (phi4_updateSink_lt_of_le hU' hphi hsU) _ _
                    (updateSink_snd_subset_fst D hU' s) rfl
                  have hsp1 := reduceRR23_spec D (updateSink D W' U' s).1 (updateSink D W' U' s).2
                  have hdrop1 := phi4_updateSink_add_drop4 (D := D) (x := s) hU'
                  set m1 := phi4 (reduceRR23 D (updateSink D W' U' s).1 (updateSink D W' U' s).2).1
                    (reduceRR23 D (updateSink D W' U' s).1 (updateSink D W' U' s).2).2.1
                  have hsub4 := sub4_charSum_le_one hU' hnss hind hxU hyS hs_or
                  have hcb := combine_leaves_nodes_bound
                    (m := phi4 W' U') (localWork := (rrSteps + 1) * (W.card + 1) ^ 3 + 1)
                    (first := (kfvdBranch D (updateSink D W' U' x).1
                      (updateSink D W' U' x).2).addPrefix (outNbrs D W' x))
                    (rest := [(kfvdBranch D (updateSink D W' U' s).1
                      (updateSink D W' U' s).2).addPrefix (outNbrs D W' s)])
                    (d0 := drop4 D W' U' x) (ds := [drop4 D W' U' s]) rfl
                    ⟨m0, by have := hsp0.2.2.2.2.1; omega, by omega,
                      by rw [addPrefix_leaves_length]; exact hrec0.1,
                      by rw [addPrefix_nodeCount]; exact hrec0.2.1⟩
                    (by
                      intro i; fin_cases i
                      refine ⟨m1, ?_, ?_,
                        by
                          simp only [List.length_nil, List.getElem_cons_zero,
                            addPrefix_leaves_length]
                          exact hrec1.1,
                        by
                          simp only [List.length_nil, List.getElem_cons_zero, addPrefix_nodeCount]
                          exact hrec1.2.1⟩
                      · simp only [List.length_nil, List.getElem_cons_zero]
                        have := hsp1.2.2.2.2.1; omega
                      · simp only [List.length_nil, List.getElem_cons_zero]; omega)
                    hsub4.2.2
                  refine ⟨hcb.1, hcb.2, fun N hN ↦ combine_work_bound (hlw_le N hN) ?_ ?_⟩
                  · have hW0 : (updateSink D W' U' x).1.card ≤ N := by
                      rw [updateSink_fst]
                      exact (Finset.card_le_card (Finset.sdiff_subset.trans hW'_sub)).trans hN
                    rw [addPrefix_workSteps, addPrefix_nodeCount]; exact hrec0.2.2 N hW0
                  · intro r hr; rw [List.mem_singleton.mp hr]
                    have hW1 : (updateSink D W' U' s).1.card ≤ N := by
                      rw [updateSink_fst]
                      exact (Finset.card_le_card (Finset.sdiff_subset.trans hW'_sub)).trans hN
                    rw [addPrefix_workSteps, addPrefix_nodeCount]; exact hrec1.2.2 N hW1

end Papers.arxiv_2303_10866
