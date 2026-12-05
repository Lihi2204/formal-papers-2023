module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Abrahamsen, Sarita de Berg, Lucas
   Meijer, André Nusser, Leonidas Theocharous, "Clustering with Few Disks to Minimize the Sum of
   Radii", arXiv:2312.08803, https://arxiv.org/abs/2312.08803. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08803.AlgTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 for Planar 3-MinSumRadius and Literal Suboptimality

This module formalizes the repaired **Algorithm 2** (, `main.tex:437–459`) as an
adaptive client `threeMinSumRadiusClient` over `minSumRadiusSpec 2`, proves its unconditional
optimality (`threeMinSumRadiusClient_correct`, via repaired Lemma 5) and exact operation counts
(`threeMinSumRadiusClient_counts`), and proves (`literalAlgK3_candidate_not_optimal`) that every
candidate evaluated by the literal pseudocode (`main.tex:446–447`) on `counterexampleP` is strictly
suboptimal.

## Main definitions

* `evalThreeSplit`, `sweepThreeSplits`, `sweepThreeDirection`, `sweepThreeAllDirs`,
  `threeMinSumRadiusWithCost`, `threeMinSumRadiusClient`: repaired **Algorithm 2** evaluating both
  `(MED(A), 2-MSR(B))` and `(MED(B), 2-MSR(A))` for every candidate cut.
* `IsLiteralAlgK3Candidate`: candidate 3-clusterings considered by literal Algorithm 2.

## Main results

* `runClient_threeMinSumRadiusWithCost`, `threeMinSumRadiusClient_correct`,
  `threeMinSumRadiusClient_counts`: unconditional optimality and exact operation counts.
* `literalAlgK3_candidate_not_optimal`: formal disproof of literal Algorithm 2 optimality on
  `counterexampleP`.
-/

public section

namespace Papers.arxiv_2312_08803

open Cslib Cslib.DataStructure Cslib.Query
open scoped RealInnerProductSpace

section Algorithm2

/-- Evaluate one candidate split `(A, B)` for repaired **Algorithm 2**, checking BOTH
`(MED(A), 2-MSR(B))` and `(MED(B), 2-MSR(A))`. -/
noncomputable def evalThreeSplit (A B : Finset (Point 2))
    (best : (Fin 3 → Finset (Point 2)) × ℝ) :
    (minSumRadiusSpec 2).Client ((Fin 3 → Finset (Point 2)) × ℝ) := do
  -- Side 1: `(MED(A), 2-MSR(B))`
  let rA ← msrStaticRadius A
  msrClearLeft
  msrClearRight
  let (CB, rB) ← twoMinSumRadiusWithCost B
  let best1 :=
    if @decide (rA + rB < best.2) (Classical.propDecidable _) then
      (tripleClustering A (CB 0) (CB 1), rA + rB)
    else best
  -- Side 2 (repaired Lemma 5): `(MED(B), 2-MSR(A))`
  let rB' ← msrStaticRadius B
  msrClearLeft
  msrClearRight
  let (CA, rA') ← twoMinSumRadiusWithCost A
  let best2 :=
    if @decide (rB' + rA' < best1.2) (Classical.propDecidable _) then
      (tripleClustering B (CA 0) (CA 1), rB' + rA')
    else best1
  .pure best2

private theorem runClient_evalThreeSplit (P A B : Finset (Point 2))
    (hcov : A ∪ B = P) (hdisj : Disjoint A B)
    (best : (Fin 3 → Finset (Point 2)) × ℝ)
    (hbest_valid : IsClustering P best.1) (hbest_cost : best.2 = clusteringCost best.1)
    (s : MEBState 2) (hs : StateSubset P s) :
    let res := (minSumRadiusSpec 2).clientResult s (evalThreeSplit A B best)
    let hist := (minSumRadiusSpec 2).clientHistory s (evalThreeSplit A B best)
    let s' := (minSumRadiusSpec 2).clientState s (evalThreeSplit A B best)
    IsClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    res.2 ≤ best.2 ∧
    (∀ C1 C2 : Finset (Point 2), IsClustering B (pairClustering C1 C2) →
      res.2 ≤ mebRadius A + mebRadius C1 + mebRadius C2) ∧
    (∀ C1 C2 : Finset (Point 2), IsClustering A (pairClustering C1 C2) →
      res.2 ≤ mebRadius B + mebRadius C1 + mebRadius C2) ∧
    StateSubset P s' ∧
    countKind .staticMEB hist ≤ 6 ∧
    countKind .dynamicUpdate hist ≤ 18 * P.card ∧
    countKind .query hist ≤ 6 * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) + 4 ∧
    HistoryBounded P s hist := by
  have hAP : A ⊆ P := hcov ▸ Finset.subset_union_left
  have hBP : B ⊆ P := hcov ▸ Finset.subset_union_right
  have hAcard : A.card ≤ P.card := Finset.card_le_card hAP
  have hBcard : B.card ≤ P.card := Finset.card_le_card hBP
  have hclogA : A.card * Nat.clog 2 A.card ≤ P.card * Nat.clog 2 P.card :=
    Nat.mul_le_mul hAcard (Nat.clog_mono_right 2 hAcard)
  have hclogB : B.card * Nat.clog 2 B.card ≤ P.card * Nat.clog 2 P.card :=
    Nat.mul_le_mul hBcard (Nat.clog_mono_right 2 hBcard)
  have hB2 := runClient_twoMinSumRadiusWithCost B (∅, ∅) (stateSubset_empty B)
  have hA2 := runClient_twoMinSumRadiusWithCost A (∅, ∅) (stateSubset_empty A)
  dsimp only at hB2 hA2
  set CB := ((minSumRadiusSpec 2).clientResult (∅, ∅) (twoMinSumRadiusWithCost B)).1
  set rB := ((minSumRadiusSpec 2).clientResult (∅, ∅) (twoMinSumRadiusWithCost B)).2
  set sB := (minSumRadiusSpec 2).clientState (∅, ∅) (twoMinSumRadiusWithCost B)
  set hB := (minSumRadiusSpec 2).clientHistory (∅, ∅) (twoMinSumRadiusWithCost B)
  set CA := ((minSumRadiusSpec 2).clientResult (∅, ∅) (twoMinSumRadiusWithCost A)).1
  set rA' := ((minSumRadiusSpec 2).clientResult (∅, ∅) (twoMinSumRadiusWithCost A)).2
  set sA := (minSumRadiusSpec 2).clientState (∅, ∅) (twoMinSumRadiusWithCost A)
  set hA := (minSumRadiusSpec 2).clientHistory (∅, ∅) (twoMinSumRadiusWithCost A)
  let best1 : (Fin 3 → Finset (Point 2)) × ℝ :=
    if @decide (mebRadius A + rB < best.2) (Classical.propDecidable _) then
      (tripleClustering A (CB 0) (CB 1), mebRadius A + rB)
    else best
  let best2 : (Fin 3 → Finset (Point 2)) × ℝ :=
    if @decide (mebRadius B + rA' < best1.2) (Classical.propDecidable _) then
      (tripleClustering B (CA 0) (CA 1), mebRadius B + rA')
    else best1
  have hB_cov : CB 0 ∪ CB 1 = B := by
    rw [← hB2.1.isClustering.biUnion_eq]; ext x; simp [Fin.exists_fin_two]
  have hB_disj : Disjoint (CB 0) (CB 1) := hB2.1.isClustering.pairwise_disjoint (by decide)
  have hA_cov : CA 0 ∪ CA 1 = A := by
    rw [← hA2.1.isClustering.biUnion_eq]; ext x; simp [Fin.exists_fin_two]
  have hA_disj : Disjoint (CA 0) (CA 1) := hA2.1.isClustering.pairwise_disjoint (by decide)
  have hbest1_valid : IsClustering P best1.1 := by
    dsimp only [best1]
    split_ifs
    · refine isClustering_tripleClustering_iff.mpr ⟨?_, ?_, ?_, hB_disj⟩
      · rw [Finset.union_assoc, hB_cov, hcov]
      · exact Finset.disjoint_of_subset_right (hB_cov ▸ Finset.subset_union_left) hdisj
      · exact Finset.disjoint_of_subset_right (hB_cov ▸ Finset.subset_union_right) hdisj
    · exact hbest_valid
  have hbest1_cost : best1.2 = clusteringCost best1.1 := by
    dsimp only [best1]
    split_ifs
    · rw [clusteringCost_tripleClustering, hB2.2.1, clusteringCost_eq_sum, Fin.sum_univ_two]
      ring
    · exact hbest_cost
  have hbest2_valid : IsClustering P best2.1 := by
    dsimp only [best2]
    split_ifs
    · refine isClustering_tripleClustering_iff.mpr ⟨?_, ?_, ?_, hA_disj⟩
      · rw [Finset.union_assoc, hA_cov, Finset.union_comm, hcov]
      · exact Finset.disjoint_of_subset_right (hA_cov ▸ Finset.subset_union_left) hdisj.symm
      · exact Finset.disjoint_of_subset_right (hA_cov ▸ Finset.subset_union_right) hdisj.symm
    · exact hbest1_valid
  have hbest2_cost : best2.2 = clusteringCost best2.1 := by
    dsimp only [best2]
    split_ifs
    · rw [clusteringCost_tripleClustering, hA2.2.1, clusteringCost_eq_sum, Fin.sum_univ_two]
      ring
    · exact hbest1_cost
  have h1_le_best : best1.2 ≤ best.2 := by
    dsimp only [best1]
    split_ifs with hlt
    · exact le_of_lt (of_decide_eq_true hlt)
    · exact le_rfl
  have h1_le_side1 : best1.2 ≤ mebRadius A + rB := by
    dsimp only [best1]
    split_ifs with hlt
    · exact le_rfl
    · exact le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr hlt))
  have h2_le_1 : best2.2 ≤ best1.2 := by
    dsimp only [best2]
    split_ifs with hlt
    · exact le_of_lt (of_decide_eq_true hlt)
    · exact le_rfl
  have h2_le_side2 : best2.2 ≤ mebRadius B + rA' := by
    dsimp only [best2]
    split_ifs with hlt
    · exact le_rfl
    · exact le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr hlt))
  have hrun : (minSumRadiusSpec 2).runClient s (evalThreeSplit A B best) =
      (best2, sA,
       .staticRadius A :: .clearLeft :: .clearRight ::
         (hB ++ (.staticRadius B :: .clearLeft :: .clearRight :: hA))) := by
    unfold evalThreeSplit
    rw [runClient_msrStaticRadius_bind, runClient_msrClearLeft_bind,
      runClient_msrClearRight_bind]
    dsimp only
    rw [← PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.runClient_bind]
    dsimp only
    rw [runClient_msrStaticRadius_bind, runClient_msrClearLeft_bind,
      runClient_msrClearRight_bind]
    dsimp only
    simp only [StateTransitionSpec.runClient_bind, StateTransitionSpec.runClient_pure,
      List.append_nil]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientResult, hrun]; exact hbest2_valid
  · rw [StateTransitionSpec.clientResult, hrun]; exact hbest2_cost
  · rw [StateTransitionSpec.clientResult, hrun]; exact h2_le_1.trans h1_le_best
  · intro C1 C2 hC12
    rw [StateTransitionSpec.clientResult, hrun]
    have hoptB : rB ≤ mebRadius C1 + mebRadius C2 := by
      rw [hB2.2.1]
      have hle := hB2.1.le_of_isClustering hC12
      rwa [clusteringCost_pairClustering] at hle
    linarith [h2_le_1.trans h1_le_side1]
  · intro C1 C2 hC12
    rw [StateTransitionSpec.clientResult, hrun]
    have hoptA : rA' ≤ mebRadius C1 + mebRadius C2 := by
      rw [hA2.2.1]
      have hle := hA2.1.le_of_isClustering hC12
      rwa [clusteringCost_pairClustering] at hle
    linarith [h2_le_side2]
  · rw [StateTransitionSpec.clientState, hrun]; exact stateSubset_mono hAP hA2.2.2.1
  · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons, countKind_cons,
      countKind_append, countKind_cons, countKind_cons, countKind_cons]
    simp only [opKind_staticRadius, opKind_clearLeft, opKind_clearRight, ↓reduceIte, reduceCtorEq]
    have := hB2.2.2.2.1
    have := hA2.2.2.2.1
    omega
  · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons, countKind_cons,
      countKind_append, countKind_cons, countKind_cons, countKind_cons]
    simp only [opKind_staticRadius, opKind_clearLeft, opKind_clearRight, ↓reduceIte, reduceCtorEq]
    have := hB2.2.2.2.2.1
    have := hA2.2.2.2.2.1
    omega
  · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons, countKind_cons,
      countKind_append, countKind_cons, countKind_cons, countKind_cons]
    simp only [opKind_staticRadius, opKind_clearLeft, opKind_clearRight, ↓reduceIte, reduceCtorEq]
    have := hB2.2.2.2.2.2.1
    have := hA2.2.2.2.2.2.1
    omega
  · rw [StateTransitionSpec.clientHistory, hrun]
    refine historyBounded_cons_iff.mpr ⟨hs, opSubset_staticRadius_iff.mpr hAP, ?_⟩
    rw [minSumRadiusStep_staticRadius]
    refine historyBounded_cons_iff.mpr ⟨hs, opSubset_clearLeft P, ?_⟩
    rw [minSumRadiusStep_clearLeft]
    refine historyBounded_cons_iff.mpr ⟨stateSubset_clearLeft hs, opSubset_clearRight P, ?_⟩
    rw [minSumRadiusStep_clearRight]
    refine historyBounded_append (historyBounded_mono hBP hB2.2.2.2.2.2.2) ?_
    have hrunB : ((minSumRadiusSpec 2).run (∅, ∅) hB).1 = sB :=
      StateTransitionSpec.run_runClient (D := minSumRadiusSpec 2)
        (twoMinSumRadiusWithCost B) (∅, ∅)
    change HistoryBounded P ((minSumRadiusSpec 2).run (∅, ∅) hB).1 _
    rw [hrunB]
    have hsB_sub : StateSubset P sB := stateSubset_mono hBP hB2.2.2.1
    refine historyBounded_cons_iff.mpr ⟨hsB_sub, opSubset_staticRadius_iff.mpr hBP, ?_⟩
    rw [minSumRadiusStep_staticRadius]
    refine historyBounded_cons_iff.mpr ⟨hsB_sub, opSubset_clearLeft P, ?_⟩
    rw [minSumRadiusStep_clearLeft]
    refine historyBounded_cons_iff.mpr ⟨stateSubset_clearLeft hsB_sub, opSubset_clearRight P, ?_⟩
    rw [minSumRadiusStep_clearRight]
    exact historyBounded_mono hAP hA2.2.2.2.2.2.2

/-- Sweep over split indices `ks` along a sorted list `sorted` for repaired **Algorithm 2**. -/
noncomputable def sweepThreeSplits (sorted : List (Point 2)) :
    List ℕ → (Fin 3 → Finset (Point 2)) × ℝ →
    (minSumRadiusSpec 2).Client ((Fin 3 → Finset (Point 2)) × ℝ)
  | [], best => .pure best
  | k :: ks, best => do
    let best' ← evalThreeSplit (sorted.take k).toFinset (sorted.drop k).toFinset best
    sweepThreeSplits sorted ks best'

private theorem runClient_sweepThreeSplits (P : Finset (Point 2)) (sorted : List (Point 2))
    (hnd : sorted.Nodup) (hset : sorted.toFinset = P) (ks : List ℕ)
    (best : (Fin 3 → Finset (Point 2)) × ℝ)
    (hbest_valid : IsClustering P best.1) (hbest_cost : best.2 = clusteringCost best.1)
    (s : MEBState 2) (hs : StateSubset P s) :
    let res := (minSumRadiusSpec 2).clientResult s (sweepThreeSplits sorted ks best)
    let hist := (minSumRadiusSpec 2).clientHistory s (sweepThreeSplits sorted ks best)
    let s' := (minSumRadiusSpec 2).clientState s (sweepThreeSplits sorted ks best)
    IsClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    res.2 ≤ best.2 ∧
    (∀ k ∈ ks, ∀ C1 C2 : Finset (Point 2),
      IsClustering (sorted.drop k).toFinset (pairClustering C1 C2) →
      res.2 ≤ mebRadius (sorted.take k).toFinset + mebRadius C1 + mebRadius C2) ∧
    (∀ k ∈ ks, ∀ C1 C2 : Finset (Point 2),
      IsClustering (sorted.take k).toFinset (pairClustering C1 C2) →
      res.2 ≤ mebRadius (sorted.drop k).toFinset + mebRadius C1 + mebRadius C2) ∧
    StateSubset P s' ∧
    countKind .staticMEB hist ≤ ks.length * 6 ∧
    countKind .dynamicUpdate hist ≤ ks.length * (18 * P.card) ∧
    countKind .query hist ≤ ks.length * (6 * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) + 4) ∧
    HistoryBounded P s hist := by
  induction ks generalizing best s with
  | nil =>
    exact ⟨hbest_valid, hbest_cost, le_rfl, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ h ↦ absurd h List.not_mem_nil, hs,
      by change countKind _ [] ≤ _; rw [countKind_nil]; exact Nat.zero_le _,
      by change countKind _ [] ≤ _; rw [countKind_nil]; exact Nat.zero_le _,
      by change countKind _ [] ≤ _; rw [countKind_nil]; exact Nat.zero_le _,
      historyBounded_nil P s⟩
  | cons k ks ih =>
    let A := (sorted.take k).toFinset
    let B := (sorted.drop k).toFinset
    have hcov : A ∪ B = P := by
      rw [← List.toFinset_append, List.take_append_drop, hset]
    have hdisj : Disjoint A B := by
      have hnd_app : (sorted.take k ++ sorted.drop k).Nodup := by rwa [List.take_append_drop]
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [List.mem_toFinset] at hxA hxB
      exact (List.nodup_append.mp hnd_app).2.2 x hxA x hxB rfl
    have hEv := runClient_evalThreeSplit P A B hcov hdisj best hbest_valid hbest_cost s hs
    dsimp only at hEv
    set best' := (minSumRadiusSpec 2).clientResult s (evalThreeSplit A B best)
    set s1 := (minSumRadiusSpec 2).clientState s (evalThreeSplit A B best)
    have hih := ih best' hEv.1 hEv.2.1 s1 hEv.2.2.2.2.2.1
    dsimp only at hih
    have hbind : (minSumRadiusSpec 2).runClient s (sweepThreeSplits sorted (k :: ks) best) =
        ((minSumRadiusSpec 2).clientResult s1 (sweepThreeSplits sorted ks best'),
         (minSumRadiusSpec 2).clientState s1 (sweepThreeSplits sorted ks best'),
         (minSumRadiusSpec 2).clientHistory s (evalThreeSplit A B best) ++
           (minSumRadiusSpec 2).clientHistory s1 (sweepThreeSplits sorted ks best')) := by
      change (minSumRadiusSpec 2).runClient s
        ((evalThreeSplit A B best).bind (sweepThreeSplits sorted ks)) = _
      rw [StateTransitionSpec.runClient_bind]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.1
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.2.1
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.2.2.1.trans hEv.2.2.1
    · intro k' hk' C1 C2 hC12
      rw [StateTransitionSpec.clientResult, hbind]
      rcases List.mem_cons.mp hk' with rfl | hk'_t
      · exact hih.2.2.1.trans (hEv.2.2.2.1 C1 C2 hC12)
      · exact hih.2.2.2.1 k' hk'_t C1 C2 hC12
    · intro k' hk' C1 C2 hC12
      rw [StateTransitionSpec.clientResult, hbind]
      rcases List.mem_cons.mp hk' with rfl | hk'_t
      · exact hih.2.2.1.trans (hEv.2.2.2.2.1 C1 C2 hC12)
      · exact hih.2.2.2.2.1 k' hk'_t C1 C2 hC12
    · rw [StateTransitionSpec.clientState, hbind]; exact hih.2.2.2.2.2.1
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, List.length_cons]
      have := hEv.2.2.2.2.2.2.1
      have := hih.2.2.2.2.2.2.1
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, List.length_cons]
      have := hEv.2.2.2.2.2.2.2.1
      have := hih.2.2.2.2.2.2.2.1
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, List.length_cons]
      have := hEv.2.2.2.2.2.2.2.2.1
      have := hih.2.2.2.2.2.2.2.2.1
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hbind]
      refine historyBounded_append hEv.2.2.2.2.2.2.2.2.2 ?_
      have hrun1 : ((minSumRadiusSpec 2).run s
          ((minSumRadiusSpec 2).clientHistory s (evalThreeSplit A B best))).1 = s1 :=
        StateTransitionSpec.run_runClient (D := minSumRadiusSpec 2)
          (evalThreeSplit A B best) s
      rw [hrun1]
      exact hih.2.2.2.2.2.2.2.2.2

/-- One outer direction of repaired **Algorithm 2** for defining point `q`. -/
noncomputable def sweepThreeDirection (pts : List (Point 2)) (c q : Point 2)
    (best : (Fin 3 → Finset (Point 2)) × ℝ) :
    (minSumRadiusSpec 2).Client ((Fin 3 → Finset (Point 2)) × ℝ) := do
  let sorted ← liftProjSort (c - q) (Cslib.Query.mergeSort pts)
  sweepThreeSplits sorted (List.range (sorted.length + 1)) best

/-- Loop over defining points `qs` for repaired **Algorithm 2**. -/
noncomputable def sweepThreeAllDirs (pts : List (Point 2)) (c : Point 2) :
    List (Point 2) → (Fin 3 → Finset (Point 2)) × ℝ →
    (minSumRadiusSpec 2).Client ((Fin 3 → Finset (Point 2)) × ℝ)
  | [], best => .pure best
  | q :: qs, best => do
    let best' ← sweepThreeDirection pts c q best
    sweepThreeAllDirs pts c qs best'

private theorem runClient_sweepThreeDirection (P : Finset (Point 2)) (pts : List (Point 2))
    (hnd : pts.Nodup) (hset : pts.toFinset = P) (c q : Point 2)
    (best : (Fin 3 → Finset (Point 2)) × ℝ)
    (hbest_valid : IsClustering P best.1) (hbest_cost : best.2 = clusteringCost best.1)
    (s : MEBState 2) (hs : StateSubset P s) :
    let res := (minSumRadiusSpec 2).clientResult s (sweepThreeDirection pts c q best)
    let hist := (minSumRadiusSpec 2).clientHistory s (sweepThreeDirection pts c q best)
    let s' := (minSumRadiusSpec 2).clientState s (sweepThreeDirection pts c q best)
    IsClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    res.2 ≤ best.2 ∧
    (∀ A C1 C2 : Finset (Point 2), IsClustering P (tripleClustering A C1 C2) →
      ((∀ a ∈ A, ∀ b ∈ C1 ∪ C2, ⟪a, c - q⟫ < ⟪b, c - q⟫) ∨
       (∀ b ∈ C1 ∪ C2, ∀ a ∈ A, ⟪b, c - q⟫ < ⟪a, c - q⟫)) →
      res.2 ≤ mebRadius A + mebRadius C1 + mebRadius C2) ∧
    StateSubset P s' ∧
    countKind .staticMEB hist ≤ (P.card + 1) * 6 ∧
    countKind .dynamicUpdate hist ≤ (P.card + 1) * (18 * P.card) ∧
    countKind .query hist ≤ P.card * Nat.clog 2 P.card +
      (P.card + 1) * (6 * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) + 4) ∧
    HistoryBounded P s hist := by
  let pSort := liftProjSort (c - q) (Cslib.Query.mergeSort pts)
  have hSort := runClient_liftProjSort (c - q) (Cslib.Query.mergeSort pts) s
  set sorted := (Cslib.Query.mergeSort pts).eval (projOracle (c - q))
  have hperm : sorted.Perm pts := Cslib.Query.mergeSort_perm (projOracle (c - q)) pts
  have hsorted_nd : sorted.Nodup := hperm.nodup_iff.mpr hnd
  have hsorted_set : sorted.toFinset = P := by
    rw [← hset]; ext x; simp [List.mem_toFinset, hperm.mem_iff]
  have hsorted_len : sorted.length = P.card := by
    rw [← List.toFinset_card_of_nodup hsorted_nd, hsorted_set]
  have hsorted_pw : sorted.Pairwise fun a b ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫ := by
    let : DecidableRel (fun a b : Point 2 ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫) :=
      fun _ _ ↦ Classical.propDecidable _
    let : Std.Total (fun a b : Point 2 ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫) :=
      ⟨fun a b ↦ le_total _ _⟩
    let : IsTrans (Point 2) (fun a b ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫) :=
      ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
    exact Cslib.Query.mergeSort_sorted (fun a b ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫)
      (projOracle (c - q)) (fun a b ↦ projOracle_le (c - q) a b) pts
  have hcmp_le : (Cslib.Query.mergeSort pts).countQueries (projOracle (c - q)) ≤
      P.card * Nat.clog 2 P.card := by
    have h1 := Cslib.Query.mergeSort_countQueries_le (projOracle (c - q)) pts
    have hlen : pts.length = P.card := by rw [← List.toFinset_card_of_nodup hnd, hset]
    rwa [hlen] at h1
  have hSp := runClient_sweepThreeSplits P sorted hsorted_nd hsorted_set
    (List.range (sorted.length + 1)) best hbest_valid hbest_cost s hs
  dsimp only at hSp
  have hfull : (minSumRadiusSpec 2).runClient s (sweepThreeDirection pts c q best) =
      ((minSumRadiusSpec 2).clientResult s
          (sweepThreeSplits sorted (List.range (sorted.length + 1)) best),
       (minSumRadiusSpec 2).clientState s
          (sweepThreeSplits sorted (List.range (sorted.length + 1)) best),
       (minSumRadiusSpec 2).clientHistory s pSort ++
         (minSumRadiusSpec 2).clientHistory s
           (sweepThreeSplits sorted (List.range (sorted.length + 1)) best)) := by
    have hsplit : (minSumRadiusSpec 2).runClient s (sweepThreeDirection pts c q best) =
        ((minSumRadiusSpec 2).clientResult ((minSumRadiusSpec 2).clientState s pSort)
            (sweepThreeSplits ((minSumRadiusSpec 2).clientResult s pSort)
              (List.range (((minSumRadiusSpec 2).clientResult s pSort).length + 1)) best),
         (minSumRadiusSpec 2).clientState ((minSumRadiusSpec 2).clientState s pSort)
            (sweepThreeSplits ((minSumRadiusSpec 2).clientResult s pSort)
              (List.range (((minSumRadiusSpec 2).clientResult s pSort).length + 1)) best),
         (minSumRadiusSpec 2).clientHistory s pSort ++
           (minSumRadiusSpec 2).clientHistory ((minSumRadiusSpec 2).clientState s pSort)
            (sweepThreeSplits ((minSumRadiusSpec 2).clientResult s pSort)
              (List.range (((minSumRadiusSpec 2).clientResult s pSort).length + 1)) best)) := by
      unfold sweepThreeDirection
      rw [← PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.runClient_bind]
    rw [hsplit]
    have hr1 : (minSumRadiusSpec 2).clientResult s pSort = sorted := hSort.1
    have hs1 : (minSumRadiusSpec 2).clientState s pSort = s := hSort.2.1
    rw [hr1, hs1]
  have hrange_len : (List.range (sorted.length + 1)).length = P.card + 1 := by
    rw [List.length_range, hsorted_len]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientResult, hfull]; exact hSp.1
  · rw [StateTransitionSpec.clientResult, hfull]; exact hSp.2.1
  · rw [StateTransitionSpec.clientResult, hfull]; exact hSp.2.2.1
  · intro A C1 C2 htr hsep
    rw [StateTransitionSpec.clientResult, hfull]
    rcases isClustering_tripleClustering_iff.mp htr with
      ⟨hcov3, hdA1, hdA2, hd12⟩
    have hcovAB : A ∪ (C1 ∪ C2) = P := by rwa [← Finset.union_assoc]
    have hdisjAB : Disjoint A (C1 ∪ C2) := Finset.disjoint_union_right.mpr ⟨hdA1, hdA2⟩
    have hC12 : IsClustering (C1 ∪ C2) (pairClustering C1 C2) :=
      (isClustering_pairClustering_iff).mpr ⟨rfl, hd12⟩
    rcases hsep with hlt | hgt
    · rcases exists_prefix_eq_of_strict_sep hsorted_nd hsorted_set hsorted_pw hcovAB hdisjAB hlt
        with ⟨k, hkle, htake, hdrop⟩
      have hk_mem : k ∈ List.range (sorted.length + 1) := List.mem_range.mpr (by omega)
      have hb := hSp.2.2.2.1 k hk_mem C1 C2 (hdrop.symm ▸ hC12)
      rwa [htake] at hb
    · rcases exists_prefix_eq_of_strict_sep hsorted_nd hsorted_set hsorted_pw
        (by rw [Finset.union_comm]; exact hcovAB) hdisjAB.symm hgt with ⟨k, hkle, htake, hdrop⟩
      have hk_mem : k ∈ List.range (sorted.length + 1) := List.mem_range.mpr (by omega)
      have hb := hSp.2.2.2.2.1 k hk_mem C1 C2 (htake.symm ▸ hC12)
      rwa [hdrop] at hb
  · rw [StateTransitionSpec.clientState, hfull]; exact hSp.2.2.2.2.2.1
  · rw [StateTransitionSpec.clientHistory, hfull, countKind_append]
    have hs0 : countKind .staticMEB ((minSumRadiusSpec 2).clientHistory s pSort) = 0 := hSort.2.2.1
    rw [hs0, zero_add]
    simpa [hrange_len] using hSp.2.2.2.2.2.2.1
  · rw [StateTransitionSpec.clientHistory, hfull, countKind_append]
    have hs0 : countKind .dynamicUpdate ((minSumRadiusSpec 2).clientHistory s pSort) = 0 :=
      hSort.2.2.2.1
    rw [hs0, zero_add]
    simpa [hrange_len] using hSp.2.2.2.2.2.2.2.1
  · rw [StateTransitionSpec.clientHistory, hfull, countKind_append]
    have hsq : countKind .query ((minSumRadiusSpec 2).clientHistory s pSort) =
        (Cslib.Query.mergeSort pts).countQueries (projOracle (c - q)) := hSort.2.2.2.2.1
    rw [hsq]
    have h2 := hSp.2.2.2.2.2.2.2.2.1
    rw [hrange_len] at h2
    omega
  · rw [StateTransitionSpec.clientHistory, hfull]
    refine historyBounded_append (hSort.2.2.2.2.2 P hs) ?_
    have hrun_sort : ((minSumRadiusSpec 2).run s ((minSumRadiusSpec 2).clientHistory s pSort)).1 =
        s :=
      (StateTransitionSpec.run_runClient (D := minSumRadiusSpec 2) pSort s).trans hSort.2.1
    rw [hrun_sort]
    exact hSp.2.2.2.2.2.2.2.2.2

private theorem runClient_sweepThreeAllDirs (P : Finset (Point 2)) (pts : List (Point 2))
    (hnd : pts.Nodup) (hset : pts.toFinset = P) (c : Point 2) (qs : List (Point 2))
    (best : (Fin 3 → Finset (Point 2)) × ℝ)
    (hbest_valid : IsClustering P best.1) (hbest_cost : best.2 = clusteringCost best.1)
    (s : MEBState 2) (hs : StateSubset P s) :
    let res := (minSumRadiusSpec 2).clientResult s (sweepThreeAllDirs pts c qs best)
    let hist := (minSumRadiusSpec 2).clientHistory s (sweepThreeAllDirs pts c qs best)
    let s' := (minSumRadiusSpec 2).clientState s (sweepThreeAllDirs pts c qs best)
    IsClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    res.2 ≤ best.2 ∧
    (∀ q ∈ qs, ∀ A C1 C2 : Finset (Point 2), IsClustering P (tripleClustering A C1 C2) →
      ((∀ a ∈ A, ∀ b ∈ C1 ∪ C2, ⟪a, c - q⟫ < ⟪b, c - q⟫) ∨
       (∀ b ∈ C1 ∪ C2, ∀ a ∈ A, ⟪b, c - q⟫ < ⟪a, c - q⟫)) →
      res.2 ≤ mebRadius A + mebRadius C1 + mebRadius C2) ∧
    StateSubset P s' ∧
    countKind .staticMEB hist ≤ qs.length * ((P.card + 1) * 6) ∧
    countKind .dynamicUpdate hist ≤ qs.length * ((P.card + 1) * (18 * P.card)) ∧
    countKind .query hist ≤ qs.length * (P.card * Nat.clog 2 P.card +
      (P.card + 1) * (6 * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) + 4)) ∧
    HistoryBounded P s hist := by
  induction qs generalizing best s with
  | nil =>
    exact ⟨hbest_valid, hbest_cost, le_rfl, fun _ h ↦ absurd h List.not_mem_nil, hs,
      by change countKind _ [] ≤ 0 * _; rw [countKind_nil]; simp,
      by change countKind _ [] ≤ 0 * _; rw [countKind_nil]; simp,
      by change countKind _ [] ≤ 0 * _; rw [countKind_nil]; simp,
      historyBounded_nil P s⟩
  | cons q qs ih =>
    have hDir := runClient_sweepThreeDirection P pts hnd hset c q best hbest_valid hbest_cost s hs
    dsimp only at hDir
    set best' := (minSumRadiusSpec 2).clientResult s (sweepThreeDirection pts c q best)
    set s1 := (minSumRadiusSpec 2).clientState s (sweepThreeDirection pts c q best)
    have hih := ih best' hDir.1 hDir.2.1 s1 hDir.2.2.2.2.1
    dsimp only at hih
    have hbind : (minSumRadiusSpec 2).runClient s (sweepThreeAllDirs pts c (q :: qs) best) =
        ((minSumRadiusSpec 2).clientResult s1 (sweepThreeAllDirs pts c qs best'),
         (minSumRadiusSpec 2).clientState s1 (sweepThreeAllDirs pts c qs best'),
         (minSumRadiusSpec 2).clientHistory s (sweepThreeDirection pts c q best) ++
           (minSumRadiusSpec 2).clientHistory s1 (sweepThreeAllDirs pts c qs best')) := by
      change (minSumRadiusSpec 2).runClient s
        ((sweepThreeDirection pts c q best).bind (sweepThreeAllDirs pts c qs)) = _
      rw [StateTransitionSpec.runClient_bind]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.1
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.2.1
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.2.2.1.trans hDir.2.2.1
    · intro q' hq' A C1 C2 htr hsep
      rw [StateTransitionSpec.clientResult, hbind]
      rcases List.mem_cons.mp hq' with rfl | hq'_t
      · exact hih.2.2.1.trans (hDir.2.2.2.1 A C1 C2 htr hsep)
      · exact hih.2.2.2.1 q' hq'_t A C1 C2 htr hsep
    · rw [StateTransitionSpec.clientState, hbind]; exact hih.2.2.2.2.1
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, List.length_cons]
      have := hDir.2.2.2.2.2.1
      have := hih.2.2.2.2.2.1
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, List.length_cons]
      have := hDir.2.2.2.2.2.2.1
      have := hih.2.2.2.2.2.2.1
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, List.length_cons]
      have := hDir.2.2.2.2.2.2.2.1
      have := hih.2.2.2.2.2.2.2.1
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hbind]
      refine historyBounded_append hDir.2.2.2.2.2.2.2.2 ?_
      have hrun1 : ((minSumRadiusSpec 2).run s
          ((minSumRadiusSpec 2).clientHistory s (sweepThreeDirection pts c q best))).1 = s1 :=
        StateTransitionSpec.run_runClient (D := minSumRadiusSpec 2)
          (sweepThreeDirection pts c q best) s
      rw [hrun1]
      exact hih.2.2.2.2.2.2.2.2

/-- **Repaired Algorithm 2 (, `main.tex:437–459`)** returning both an optimal
3-MinSumRadius clustering of `P ⊂ ℝ²` and its cost. Unlike the literal pseudocode at
`main.tex:446–447`, both `(MED(A), 2-MSR(B))` and `(MED(B), 2-MSR(A))` are evaluated for each cut,
matching the repaired Lemma 5 (`exists_optimal_threeClustering_separated_plane`). -/
noncomputable def threeMinSumRadiusWithCost (P : Finset (Point 2)) :
    (minSumRadiusSpec 2).Client ((Fin 3 → Finset (Point 2)) × ℝ) :=
  if hP : P.Nonempty then do
    let qs ← msrDefiningSet P
    let (C2, r2) ← twoMinSumRadiusWithCost P
    sweepThreeAllDirs P.toList (mebCenter P hP) qs (tripleClustering (C2 0) (C2 1) ∅, r2)
  else
    .pure (tripleClustering ∅ ∅ ∅, 0)

/-- **Repaired Algorithm 2 (, `main.tex:437–459`)**:
computes an optimal 3-MinSumRadius clustering of `P ⊂ ℝ²`. -/
noncomputable def threeMinSumRadiusClient (P : Finset (Point 2)) :
    (minSumRadiusSpec 2).Client (Fin 3 → Finset (Point 2)) :=
  (threeMinSumRadiusWithCost P).bind fun res ↦ .pure res.1

/-- Complete specification of repaired Algorithm 2: unconditional optimality (via repaired Lemma 5),
exact cost equality, and exact operation counts. -/
theorem runClient_threeMinSumRadiusWithCost (P : Finset (Point 2)) :
    let res := (minSumRadiusSpec 2).clientResult (∅, ∅) (threeMinSumRadiusWithCost P)
    let hist := (minSumRadiusSpec 2).clientHistory (∅, ∅) (threeMinSumRadiusWithCost P)
    IsOptimalClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    countKind .staticMEB hist ≤ 18 * P.card + 21 ∧
    countKind .dynamicUpdate hist ≤ 54 * P.card ^ 2 + 63 * P.card ∧
    countKind .query hist ≤
      (18 * P.card + 24) * (P.card * Nat.clog 2 P.card) + 36 * P.card ^ 2 + 90 * P.card + 54 ∧
    HistoryBounded P (∅, ∅) hist := by
  unfold threeMinSumRadiusWithCost
  split_ifs with hP
  · let qs := chooseDefiningList P
    have hqs_le : qs.length ≤ 3 := chooseDefiningList_length_le P
    have hqs_ne : qs ≠ [] := chooseDefiningList_ne_nil hP
    have hC2 := runClient_twoMinSumRadiusWithCost P (∅, ∅) (stateSubset_empty P)
    dsimp only at hC2
    set C2 := ((minSumRadiusSpec 2).clientResult (∅, ∅) (twoMinSumRadiusWithCost P)).1
    set r2 := ((minSumRadiusSpec 2).clientResult (∅, ∅) (twoMinSumRadiusWithCost P)).2
    set s2 := (minSumRadiusSpec 2).clientState (∅, ∅) (twoMinSumRadiusWithCost P)
    set h2 := (minSumRadiusSpec 2).clientHistory (∅, ∅) (twoMinSumRadiusWithCost P)
    let initBest : (Fin 3 → Finset (Point 2)) × ℝ := (tripleClustering (C2 0) (C2 1) ∅, r2)
    have hC2_cov : C2 0 ∪ C2 1 = P := by
      rw [← hC2.1.isClustering.biUnion_eq]; ext x; simp [Fin.exists_fin_two]
    have hC2_disj : Disjoint (C2 0) (C2 1) := hC2.1.isClustering.pairwise_disjoint (by decide)
    have hinit_valid : IsClustering P initBest.1 :=
      isClustering_tripleClustering_iff.mpr
        ⟨by simpa using hC2_cov, hC2_disj, Finset.disjoint_empty_right _,
         Finset.disjoint_empty_right _⟩
    have hinit_cost : initBest.2 = clusteringCost initBest.1 := by
      simp only [initBest, clusteringCost_tripleClustering, mebRadius_empty, add_zero]
      rw [hC2.2.1, clusteringCost_eq_sum, Fin.sum_univ_two]
    have hAll := runClient_sweepThreeAllDirs P P.toList (Finset.nodup_toList P)
      (Finset.toList_toFinset P) (mebCenter P hP) qs initBest hinit_valid hinit_cost s2 hC2.2.2.1
    dsimp only at hAll
    have hrun : (minSumRadiusSpec 2).runClient (∅, ∅)
        (do
          let qs' ← msrDefiningSet P
          let (C2', r2') ← twoMinSumRadiusWithCost P
          sweepThreeAllDirs P.toList (mebCenter P hP) qs'
            (tripleClustering (C2' 0) (C2' 1) ∅, r2')) =
        ((minSumRadiusSpec 2).clientResult s2
            (sweepThreeAllDirs P.toList (mebCenter P hP) qs initBest),
         (minSumRadiusSpec 2).clientState s2
            (sweepThreeAllDirs P.toList (mebCenter P hP) qs initBest),
         .definingSet P :: (h2 ++ (minSumRadiusSpec 2).clientHistory s2
           (sweepThreeAllDirs P.toList (mebCenter P hP) qs initBest))) := by
      rw [runClient_msrDefiningSet_bind]
      dsimp only
      rw [← PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.runClient_bind]
    set res := (minSumRadiusSpec 2).clientResult s2
      (sweepThreeAllDirs P.toList (mebCenter P hP) qs initBest)
    -- Extract a 3-point triple `p₁, p₂, p₃` with `{p₁, p₂, p₃} = qs.toFinset` to apply Lemma 5
    have htriple : ∃ p₁ p₂ p₃ : Point 2,
        p₁ ∈ P ∧ p₂ ∈ P ∧ p₃ ∈ P ∧
        ({p₁, p₂, p₃} : Finset (Point 2)) = qs.toFinset := by
      cases hq_cases : qs with
      | nil => exact absurd hq_cases hqs_ne
      | cons a t =>
        have ha : a ∈ P := chooseDefiningList_subset (show a ∈ qs by rw [hq_cases]; simp)
        cases t with
        | nil =>
          refine ⟨a, a, a, ha, ha, ha, ?_⟩
          ext x; simp
        | cons b t2 =>
          have hb : b ∈ P := chooseDefiningList_subset (show b ∈ qs by rw [hq_cases]; simp)
          cases t2 with
          | nil =>
            refine ⟨a, b, b, ha, hb, hb, ?_⟩
            ext x; simp
          | cons c0 t3 =>
            have hc0 : c0 ∈ P := chooseDefiningList_subset (show c0 ∈ qs by rw [hq_cases]; simp)
            have ht3 : t3 = [] := by
              rw [hq_cases] at hqs_le
              cases t3 with
              | nil => rfl
              | cons _ _ => simp at hqs_le; omega
            subst ht3
            refine ⟨a, b, c0, ha, hb, hc0, ?_⟩
            ext x; simp
    have hopt : IsOptimalClustering P res.1 := by
      rcases htriple with ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hQeq⟩
      have hdef : med ({p₁, p₂, p₃} : Finset (Point 2)) = med P := by
        rw [hQeq]; exact chooseDefiningList_meb hP
      rcases exists_optimal_threeClustering_separated_plane hp₁ hp₂ hp₃ hdef with
        ⟨C', hC'_opt, q, hqT, H, horth, idx, hsep⟩
      have hq_mem : q ∈ qs := by rw [hQeq, List.mem_toFinset] at hqT; exact hqT
      -- Identify the other two indices `j₁, j₂`
      have hex_other : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ idx ∧ j₂ ≠ idx ∧
          (Finset.univ.erase idx).biUnion C' = C' j₁ ∪ C' j₂ ∧
          IsClustering P (tripleClustering (C' idx) (C' j₁) (C' j₂)) ∧
          clusteringCost C' = mebRadius (C' idx) + mebRadius (C' j₁) + mebRadius (C' j₂) := by
        have hcov3 := hC'_opt.isClustering.biUnion_eq
        have hpw := hC'_opt.isClustering.pairwise_disjoint
        fin_cases idx
        · refine ⟨1, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩
          · simp [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]
          · refine isClustering_tripleClustering_iff.mpr
              ⟨?_, hpw (by decide), hpw (by decide), hpw (by decide)⟩
            rw [← hcov3]; ext x
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ((h | h) | h)
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
              · exact ⟨2, h⟩
            · rintro ⟨a, ha⟩
              fin_cases a <;> simp_all
          · simp [clusteringCost_eq_sum, Fin.sum_univ_three]
        · refine ⟨0, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩
          · simp [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]
          · refine isClustering_tripleClustering_iff.mpr
              ⟨?_, hpw (by decide), hpw (by decide), hpw (by decide)⟩
            rw [← hcov3]; ext x
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ((h | h) | h)
              · exact ⟨1, h⟩
              · exact ⟨0, h⟩
              · exact ⟨2, h⟩
            · rintro ⟨a, ha⟩
              fin_cases a <;> simp_all
          · simp [clusteringCost_eq_sum, Fin.sum_univ_three]; ring
        · refine ⟨0, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩
          · simp [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
          · refine isClustering_tripleClustering_iff.mpr
              ⟨?_, hpw (by decide), hpw (by decide), hpw (by decide)⟩
            rw [← hcov3]; ext x
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ((h | h) | h)
              · exact ⟨2, h⟩
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
            · rintro ⟨a, ha⟩
              fin_cases a <;> simp_all
          · simp [clusteringCost_eq_sum, Fin.sum_univ_three]; ring
      rcases hex_other with ⟨j₁, j₂, _, _, _, hB_eq, htr, hcost'⟩
      have hres_le : res.2 ≤ clusteringCost C' := by
        by_cases hqc : q = mebCenter P hP
        · have hR0 : mebRadius P = 0 := by
            have hd := chooseDefiningList_dist hP hq_mem
            rw [hqc, dist_self] at hd
            exact hd.symm
          have hr2_le : r2 ≤ mebRadius P := by
            rw [hC2.2.1]
            exact hC2.1.cost_le_mebRadius (by norm_num)
          have h0le : 0 ≤ clusteringCost C' := clusteringCost_nonneg C'
          have := hAll.2.2.1
          dsimp only [initBest] at this
          linarith
        · rw [Hyperplane.orthogonalToDiameter_iff] at horth
          rcases horth with ⟨α, hα⟩
          have hα_ne : α ≠ 0 := by
            intro h0
            rw [h0, zero_smul, sub_eq_zero] at hα
            exact hqc hα.symm
          rw [hB_eq] at hsep
          have hsep_dir :
              (∀ a ∈ C' idx, ∀ b ∈ C' j₁ ∪ C' j₂,
                ⟪a, mebCenter P hP - q⟫ < ⟪b, mebCenter P hP - q⟫) ∨
              (∀ b ∈ C' j₁ ∪ C' j₂, ∀ a ∈ C' idx,
                ⟪b, mebCenter P hP - q⟫ < ⟪a, mebCenter P hP - q⟫) := by
            rcases H.forall_lt_or_gt_of_separates hsep with hlt | hgt
            · rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
              · right
                intro b hb a ha
                rw [hα, real_inner_smul_right, real_inner_smul_right]
                exact mul_lt_mul_of_neg_left (hlt a ha b hb) hα_neg
              · left
                intro a ha b hb
                rw [hα, real_inner_smul_right, real_inner_smul_right]
                exact mul_lt_mul_of_pos_left (hlt a ha b hb) hα_pos
            · rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
              · left
                intro a ha b hb
                rw [hα, real_inner_smul_right, real_inner_smul_right]
                exact mul_lt_mul_of_neg_left (hgt a ha b hb) hα_neg
              · right
                intro b hb a ha
                rw [hα, real_inner_smul_right, real_inner_smul_right]
                exact mul_lt_mul_of_pos_left (hgt a ha b hb) hα_pos
          rw [hcost']
          exact hAll.2.2.2.1 q hq_mem (C' idx) (C' j₁) (C' j₂) htr hsep_dir
      refine isOptimalClustering_iff.mpr ⟨hAll.1, fun D hD ↦ ?_⟩
      rw [← hAll.2.1]
      exact hres_le.trans (hC'_opt.le_of_isClustering hD)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [StateTransitionSpec.clientResult, hrun]; exact hopt
    · rw [StateTransitionSpec.clientResult, hrun]; exact hAll.2.1
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_append]
      simp only [opKind_definingSet, ↓reduceIte]
      have h1 := hC2.2.2.2.1
      have h2' := hAll.2.2.2.2.2.1
      have hmul : qs.length * ((P.card + 1) * 6) ≤ 3 * ((P.card + 1) * 6) :=
        Nat.mul_le_mul_right _ hqs_le
      omega
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_append]
      simp only [opKind_definingSet, reduceCtorEq, ↓reduceIte, zero_add]
      have h1 := hC2.2.2.2.2.1
      have h2' := hAll.2.2.2.2.2.2.1
      have hmul : qs.length * ((P.card + 1) * (18 * P.card)) ≤
          3 * ((P.card + 1) * (18 * P.card)) := Nat.mul_le_mul_right _ hqs_le
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_append]
      simp only [opKind_definingSet, reduceCtorEq, ↓reduceIte, zero_add]
      have h1 := hC2.2.2.2.2.2.1
      have h2' := hAll.2.2.2.2.2.2.2.1
      have hmul : qs.length * (P.card * Nat.clog 2 P.card +
          (P.card + 1) * (6 * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) + 4)) ≤
          3 * (P.card * Nat.clog 2 P.card +
          (P.card + 1) * (6 * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) + 4)) :=
        Nat.mul_le_mul_right _ hqs_le
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hrun]
      refine historyBounded_cons_iff.mpr
        ⟨stateSubset_empty P, opSubset_definingSet_iff.mpr (Finset.Subset.refl _), ?_⟩
      rw [minSumRadiusStep_definingSet]
      refine historyBounded_append hC2.2.2.2.2.2.2 ?_
      have hrun2 : ((minSumRadiusSpec 2).run (∅, ∅) h2).1 = s2 :=
        StateTransitionSpec.run_runClient (D := minSumRadiusSpec 2)
          (twoMinSumRadiusWithCost P) (∅, ∅)
      rw [hrun2]
      exact hAll.2.2.2.2.2.2.2.2
  · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    subst hPe
    refine ⟨?_, ?_,
      by change countKind _ [] ≤ _; rw [countKind_nil]; omega,
      by change countKind _ [] ≤ _; rw [countKind_nil]; omega,
      by change countKind _ [] ≤ _; rw [countKind_nil]; omega,
      historyBounded_nil ∅ (∅, ∅)⟩
    · refine isOptimalClustering_iff.mpr
        ⟨isClustering_tripleClustering_iff.mpr ⟨by simp, by simp, by simp, by simp⟩,
         fun D _ ↦ ?_⟩
      change clusteringCost (tripleClustering ∅ ∅ ∅) ≤ clusteringCost D
      simp only [clusteringCost_tripleClustering, mebRadius_empty, add_zero]
      exact clusteringCost_nonneg D
    · change (0 : ℝ) = clusteringCost (tripleClustering ∅ ∅ ∅)
      simp [clusteringCost_tripleClustering, mebRadius_empty]

/-- **Unconditional exact correctness of repaired Algorithm 2** (,
`main.tex:437–459`): for every finite planar point set `P ⊂ ℝ²`, `threeMinSumRadiusClient P` returns
an optimal 3-MinSumRadius clustering of `P`. -/
theorem threeMinSumRadiusClient_correct (P : Finset (Point 2)) :
    IsOptimalClustering P
      ((minSumRadiusSpec 2).clientResult (∅, ∅) (threeMinSumRadiusClient P)) := by
  have h := runClient_threeMinSumRadiusWithCost P
  dsimp only at h
  rw [threeMinSumRadiusClient, PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientResult_bind]
  exact h.1

/-- **Exact operation counts of repaired Algorithm 2** in `ℝ²`. -/
theorem threeMinSumRadiusClient_counts (P : Finset (Point 2)) :
    let hist := (minSumRadiusSpec 2).clientHistory (∅, ∅) (threeMinSumRadiusClient P)
    countKind .staticMEB hist ≤ 18 * P.card + 21 ∧
    countKind .dynamicUpdate hist ≤ 54 * P.card ^ 2 + 63 * P.card ∧
    countKind .query hist ≤
      (18 * P.card + 24) * (P.card * Nat.clog 2 P.card) + 36 * P.card ^ 2 + 90 * P.card + 54 ∧
    HistoryBounded P (∅, ∅) hist := by
  have h := runClient_threeMinSumRadiusWithCost P
  dsimp only at h
  have hhist : (minSumRadiusSpec 2).clientHistory (∅, ∅) (threeMinSumRadiusClient P) =
      (minSumRadiusSpec 2).clientHistory (∅, ∅) (threeMinSumRadiusWithCost P) := by
    rw [threeMinSumRadiusClient, PFunctor.FreeM.bind_eq_bind,
      StateTransitionSpec.clientHistory_bind]
    exact List.append_nil _
  rw [hhist]
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Suboptimality of Literal Algorithm 2 (`main.tex:446–447`) on `counterexampleP` -/

/-- The family of candidate 3-clusterings considered by **literal Algorithm 2** (`main.tex:443–452`)
for a planar set `P` and defining triple `Q = {p₁, p₂, p₃}`: either an optimal 2-clustering
`(C₁, C₂, ∅)` (`main.tex:443`), or `(A, C₁, C₂)` where `A` is the side of a separator `H ⊥ d(q)`
**containing `q ∈ Q`** and `(C₁, C₂)` partitions `P \ A` (`main.tex:446–447`). -/
def IsLiteralAlgK3Candidate (P : Finset (Point 2)) (Q : Finset (Point 2))
    (hP : P.Nonempty) (C : Fin 3 → Finset (Point 2)) : Prop :=
  IsClustering P C ∧
    (C 2 = ∅ ∨
      ∃ q ∈ Q, ∃ H : Hyperplane 2,
        H.OrthogonalToDiameter (mebCenter P hP) q ∧
        q ∈ C 0 ∧
        H.Separates (C 0 : Set (Point 2)) (((C 1 ∪ C 2 : Finset (Point 2)) : Set (Point 2))))

/-- **Suboptimality of literal Algorithm 2 (`main.tex:446–447`)**:
every candidate 3-clustering evaluated by literal Algorithm 2 on `counterexampleP` (with defining
triple `{ceP1, ceP2, ceP3}`) has cost strictly greater than `1517 / 1700` and is therefore NOT an
optimal 3-MinSumRadius clustering of `counterexampleP`. -/
theorem literalAlgK3_candidate_not_optimal {C : Fin 3 → Finset (Point 2)}
    (hcand : IsLiteralAlgK3Candidate counterexampleP {ceP1, ceP2, ceP3}
      counterexampleP_nonempty C) :
    1517 / 1700 < clusteringCost C ∧ ¬ IsOptimalClustering counterexampleP C := by
  have hgt : 1517 / 1700 < clusteringCost C := by
    rcases hcand.2 with hC2_empty | ⟨q, hq, H, horth, hq0, hsep⟩
    · -- Any 2-clustering of `counterexampleP` has cost `≥ optimalCost 2 > 1517/1700`
      rcases exists_optimal_twoClustering_separated_plane
          (cePt_mem_counterexampleP 0) (cePt_mem_counterexampleP 1) (cePt_mem_counterexampleP 2)
          counterexampleP_defining with ⟨D, hD_opt, q, hq, H, horth, hsepD⟩
      have hqP : q ∈ counterexampleP := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact cePt_mem_counterexampleP 0
        · exact cePt_mem_counterexampleP 1
        · exact cePt_mem_counterexampleP 2
      rcases hD_opt.isClustering.exists_mem hqP with ⟨i, hqi⟩
      have hD_cov : D 0 ∪ D 1 = counterexampleP := by
        rw [← hD_opt.isClustering.biUnion_eq]; ext x; simp [Fin.exists_fin_two]
      have hD_disj : Disjoint (D 0) (D 1) := hD_opt.isClustering.pairwise_disjoint (by decide)
      -- Lift `D` to a 3-clustering `D3` with `q ∈ D3 0`
      let D3 : Fin 3 → Finset (Point 2) :=
        if i = 0 then tripleClustering (D 0) (D 1) ∅ else tripleClustering (D 1) (D 0) ∅
      have hD3_cl : IsClustering counterexampleP D3 := by
        dsimp only [D3]
        split_ifs
        · exact (isClustering_tripleClustering_iff).mpr
            ⟨by simpa using hD_cov, hD_disj, Finset.disjoint_empty_right _,
             Finset.disjoint_empty_right _⟩
        · exact (isClustering_tripleClustering_iff).mpr
            ⟨by simpa [Finset.union_comm] using hD_cov, hD_disj.symm,
             Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩
      have hq_D3 : q ∈ D3 0 := by
        dsimp only [D3]
        split_ifs with hi0
        · simp [hi0 ▸ hqi]
        · have hi1 : i = 1 := by fin_cases i <;> simp_all
          simp [hi1 ▸ hqi]
      have hsep_D3 : H.Separates (D3 0 : Set (Point 2))
          (((Finset.univ.erase (0 : Fin 3)).biUnion D3 : Finset (Point 2)) : Set (Point 2)) := by
        have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
        rw [herase, Finset.biUnion_insert, Finset.singleton_biUnion]
        dsimp only [D3]
        split_ifs
        · simpa using hsepD
        · simpa using H.separates_symm hsepD
      have hD3_gt : 1517 / 1700 < clusteringCost D3 :=
        counterexampleP_cut_cost_gt hD3_cl hq horth hq_D3 hsep_D3
      have hD_eq : clusteringCost D = clusteringCost D3 := by
        dsimp only [D3]
        split_ifs
        · rw [clusteringCost_tripleClustering, mebRadius_empty, add_zero,
            clusteringCost_eq_sum, Fin.sum_univ_two]
        · rw [clusteringCost_tripleClustering, mebRadius_empty, add_zero,
            clusteringCost_eq_sum, Fin.sum_univ_two, add_comm]
      -- `C 0, C 1` form a valid 2-clustering of `counterexampleP` since `C 2 = ∅`
      have hC_as_2 : IsClustering counterexampleP (pairClustering (C 0) (C 1)) := by
        refine (isClustering_pairClustering_iff).mpr ⟨?_, ?_⟩
        · rw [← hcand.1.biUnion_eq]
          ext x
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro (h | h)
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
          · rintro ⟨a, ha⟩
            fin_cases a <;> simp_all
        · exact hcand.1.pairwise_disjoint (by decide)
      have hC_cost_eq : clusteringCost C = clusteringCost (pairClustering (C 0) (C 1)) := by
        rw [clusteringCost_eq_sum, Fin.sum_univ_three, hC2_empty, mebRadius_empty, add_zero,
          clusteringCost_pairClustering]
      have hD_le_C : clusteringCost D ≤ clusteringCost (pairClustering (C 0) (C 1)) :=
        hD_opt.le_of_isClustering hC_as_2
      linarith
    · have herase : (Finset.univ.erase (0 : Fin 3)).biUnion C = C 1 ∪ C 2 := by
        rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
          Finset.biUnion_insert, Finset.singleton_biUnion]
      exact counterexampleP_cut_cost_gt hcand.1 hq horth hq0 (herase.symm ▸ hsep)
  refine ⟨hgt, fun hopt ↦ ?_⟩
  have hle : clusteringCost C ≤ 1517 / 1700 :=
    (hopt.le_of_isClustering isClustering_ceUpperClustering).trans
      clusteringCost_ceUpperClustering_le
  linarith

end Algorithm2

end Papers.arxiv_2312_08803
