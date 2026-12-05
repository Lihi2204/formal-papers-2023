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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2303_10866.BranchingBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Reduction Phase, Search-Tree Records, and Measure & Conquer Combinators (`arXiv:2303.10866`)

This module provides the deterministic selection helpers, exhaustive Reduction Rules 2 and 3
(`reduceRR23`, Subroutine 0), the search-tree output record `KFVDResult` with its branch-combining
operations (`addPrefix`, `combineResults`), termination helpers, and Measure & Conquer
list-summation bounds used by `Papers.arxiv_2303_10866.Algorithm`.
-/

public section

namespace Papers.arxiv_2303_10866

open Cslib.BranchingVector

variable {V : Type*}

/-! ### Deterministic selection helpers -/

/-- Deterministically select an element of a list maximizing `f : V → ℕ`. -/
def argMaxList (f : V → ℕ) : List V → Option V
  | [] => none
  | a :: as => some (as.foldl (fun best v ↦ if f best < f v then v else best) a)

private theorem foldl_argMax_mem_and_max (f : V → ℕ) :
    ∀ (as : List V) (a : V),
      let m := as.foldl (fun best v ↦ if f best < f v then v else best) a
      (m = a ∨ m ∈ as) ∧ f a ≤ f m ∧ ∀ v ∈ as, f v ≤ f m
  | [], a => ⟨Or.inl rfl, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | b :: bs, a => by
    dsimp only [List.foldl]
    have ih := foldl_argMax_mem_and_max f bs (if f a < f b then b else a)
    refine ⟨?_, ?_, ?_⟩
    · rcases ih.1 with h | h
      · by_cases hlt : f a < f b
        · simp only [hlt, ↓reduceIte] at h ⊢
          exact Or.inr (by rw [h]; exact List.mem_cons_self)
        · simp only [hlt, ↓reduceIte] at h ⊢
          exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem b h)
    · have hle : f a ≤ f (if f a < f b then b else a) := by split_ifs <;> omega
      exact hle.trans ih.2.1
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · have hle : f v ≤ f (if f a < f v then v else a) := by split_ifs <;> omega
        exact hle.trans ih.2.1
      · exact ih.2.2 v hv'

theorem argMaxList_mem {f : V → ℕ} {L : List V} {x : V} (h : argMaxList f L = some x) :
    x ∈ L := by
  cases L with
  | nil => simp [argMaxList] at h
  | cons a as =>
    simp only [argMaxList, Option.some.injEq] at h
    rcases (foldl_argMax_mem_and_max f as a).1 with hx | hx
    · exact (h ▸ hx) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem a (h ▸ hx)

theorem argMaxList_max {f : V → ℕ} {L : List V} {x : V} (h : argMaxList f L = some x) :
    ∀ v ∈ L, f v ≤ f x := by
  cases L with
  | nil => simp [argMaxList] at h
  | cons a as =>
    simp only [argMaxList, Option.some.injEq] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact h ▸ (foldl_argMax_mem_and_max f as v).2.1
    · exact h ▸ (foldl_argMax_mem_and_max f as a).2.2 v hv'

theorem argMaxList_ne_none {f : V → ℕ} {L : List V} (hL : L ≠ []) :
    argMaxList f L ≠ none := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons a as => simp [argMaxList]

/-! ### Subroutine 0: Exhaustive Reduction Rules 2 and 3 (`reduceRR23`) -/

/-- Exhaustively apply Reduction Rule 2 (delete a source `v` with `N⁻(v) = ∅`) and Reduction Rule 3
(delete `R(v)` for a sink `v` with `N⁺(v) = ∅`), returning `(W', U', rrSteps)`. -/
def reduceRR23 [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    (W U : Finset V) : Finset V × Finset V × ℕ :=
  match hsrc : (W.filter fun v ↦ inNbrs D W v = ∅).sort with
  | v :: _ =>
    let res := reduceRR23 D (W.erase v) (U.erase v)
    (res.1, res.2.1, res.2.2 + 1)
  | [] =>
    match hsnk : (W.filter fun v ↦ outNbrs D W v = ∅).sort with
    | v :: _ =>
      let res := reduceRR23 D (W \ reachSet D W v) (U \ reachSet D W v)
      (res.1, res.2.1, res.2.2 + 1)
    | [] => (W, U, 0)
termination_by W.card
decreasing_by
  · have hv : v ∈ W.filter fun v ↦ inNbrs D W v = ∅ := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hsrc]; exact List.mem_cons_self
    exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hv).1
  · have hv : v ∈ W.filter fun v ↦ outNbrs D W v = ∅ := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hsnk]; exact List.mem_cons_self
    have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
    have hss : W \ reachSet D W v ⊂ W :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
        (Finset.mem_sdiff.mp (heq ▸ hvW)).2 (self_mem_reachSet hvW)⟩
    exact Finset.card_lt_card hss

/-- Structural invariants of `reduceRR23`: monotonicity of `(W, U)`, `NoSourceSink`, non-increasing
potential `phi4`, and linear reduction step count `rrSteps ≤ W.card`. -/
theorem reduceRR23_spec [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    (W U : Finset V) :
    let r := reduceRR23 D W U
    r.1 ⊆ W ∧
      r.2.1 ⊆ U ∧
      (U ⊆ W → r.2.1 ⊆ r.1) ∧
      NoSourceSink D r.1 ∧
      phi4 r.1 r.2.1 ≤ phi4 W U ∧
      r.2.2 ≤ W.card := by
  induction hn : W.card using Nat.strong_induction_on generalizing W U with
  | ind n ih =>
    subst hn
    rw [reduceRR23]
    split
    · rename_i v vs hsrc
      have hv : v ∈ W.filter fun v ↦ inNbrs D W v = ∅ := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsrc]; exact List.mem_cons_self
      have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
      have hlt : (W.erase v).card < W.card := Finset.card_erase_lt_of_mem hvW
      have hrec := ih _ hlt (W.erase v) (U.erase v) rfl
      refine ⟨hrec.1.trans (Finset.erase_subset v W),
        hrec.2.1.trans (Finset.erase_subset v U),
        fun hU ↦ hrec.2.2.1 (Finset.erase_subset_erase v hU),
        hrec.2.2.2.1,
        hrec.2.2.2.2.1.trans (phi4_mono (Finset.erase_subset v W) (Finset.erase_subset v U)),
        ?_⟩
      dsimp only
      have hcard := Finset.card_erase_of_mem hvW
      have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hvW⟩
      omega
    · rename_i hsrc
      split
      · rename_i v vs hsnk
        have hv : v ∈ W.filter fun v ↦ outNbrs D W v = ∅ := by
          rw [← Finset.mem_sort (r := (· ≤ ·)), hsnk]; exact List.mem_cons_self
        have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
        have hss : W \ reachSet D W v ⊂ W :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
            (Finset.mem_sdiff.mp (heq ▸ hvW)).2 (self_mem_reachSet hvW)⟩
        have hlt : (W \ reachSet D W v).card < W.card := Finset.card_lt_card hss
        have hrec := ih _ hlt (W \ reachSet D W v) (U \ reachSet D W v) rfl
        refine ⟨hrec.1.trans Finset.sdiff_subset,
          hrec.2.1.trans Finset.sdiff_subset,
          fun hU ↦ hrec.2.2.1 (Finset.sdiff_subset_sdiff hU (Finset.Subset.refl _)),
          hrec.2.2.2.1,
          hrec.2.2.2.2.1.trans (phi4_mono Finset.sdiff_subset Finset.sdiff_subset),
          ?_⟩
        dsimp only
        omega
      · rename_i hsnk
        refine ⟨Finset.Subset.refl W, Finset.Subset.refl U, fun hU ↦ hU, ⟨?_, ?_⟩, le_rfl,
          Nat.zero_le _⟩
        · intro v hvW
          rw [Finset.nonempty_iff_ne_empty]
          intro hin
          have hv : v ∈ (W.filter fun w ↦ inNbrs D W w = ∅).sort :=
            (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_filter.mpr ⟨hvW, hin⟩)
          rw [hsrc] at hv
          exact List.not_mem_nil hv
        · intro v hvW
          rw [Finset.nonempty_iff_ne_empty]
          intro hout
          have hv : v ∈ (W.filter fun w ↦ outNbrs D W w = ∅).sort :=
            (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_filter.mpr ⟨hvW, hout⟩)
          rw [hsnk] at hv
          exact List.not_mem_nil hv

/-- Backward soundness of `reduceRR23`: any plain KFVD of the reduced sub-digraph `D[W']` is a
plain KFVD of `D[W]`. -/
theorem reduceRR23_backward_isKFVDIn [LinearOrder V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V}
    (hS : IsKFVDIn D (reduceRR23 D W U).1 S) :
    IsKFVDIn D W S := by
  induction hn : W.card using Nat.strong_induction_on generalizing W U with
  | ind n ih =>
    subst hn
    rw [reduceRR23] at hS
    split at hS
    · rename_i v vs hsrc
      have hv : v ∈ W.filter fun v ↦ inNbrs D W v = ∅ := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsrc]; exact List.mem_cons_self
      have hv_in : inNbrs D W v = ∅ := (Finset.mem_filter.mp hv).2
      have hlt : (W.erase v).card < W.card :=
        Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hv).1
      exact rr2_isKFVDIn_of_erase hv_in (ih _ hlt hS rfl)
    · rename_i hsrc
      split at hS
      · rename_i v vs hsnk
        have hv : v ∈ W.filter fun v ↦ outNbrs D W v = ∅ := by
          rw [← Finset.mem_sort (r := (· ≤ ·)), hsnk]; exact List.mem_cons_self
        have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
        have hv_out : outNbrs D W v = ∅ := (Finset.mem_filter.mp hv).2
        have hss : W \ reachSet D W v ⊂ W :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
            (Finset.mem_sdiff.mp (heq ▸ hvW)).2 (self_mem_reachSet hvW)⟩
        have hrec := ih _ (Finset.card_lt_card hss) hS rfl
        have hback := (prop2_backward_isKFVDIn hvW hrec).1
        simpa [hv_out] using hback
      · exact hS

/-- Forward completeness of `reduceRR23`: every plain-minimal KFVD `S` with sinks in `U` remains
plain-minimal with sinks in `U'` after exhaustive Reduction Rules 2 and 3. -/
theorem reduceRR23_forward_plainMinimal [LinearOrder V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V}
    (hpm : IsPlainMinimalWithSinksIn D W U S) :
    IsPlainMinimalWithSinksIn D (reduceRR23 D W U).1 (reduceRR23 D W U).2.1 S := by
  induction hn : W.card using Nat.strong_induction_on generalizing W U with
  | ind n ih =>
    subst hn
    rw [reduceRR23]
    split
    · rename_i v vs hsrc
      have hv : v ∈ W.filter fun v ↦ inNbrs D W v = ∅ := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsrc]; exact List.mem_cons_self
      have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
      have hv_in : inNbrs D W v = ∅ := (Finset.mem_filter.mp hv).2
      exact ih _ (Finset.card_erase_lt_of_mem hvW) (rr2_isPlainMinimalWithSinksIn_imp hv_in hpm) rfl
    · rename_i hsrc
      split
      · rename_i v vs hsnk
        have hv : v ∈ W.filter fun v ↦ outNbrs D W v = ∅ := by
          rw [← Finset.mem_sort (r := (· ≤ ·)), hsnk]; exact List.mem_cons_self
        have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
        have hv_out : outNbrs D W v = ∅ := (Finset.mem_filter.mp hv).2
        have hss : W \ reachSet D W v ⊂ W :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
            (Finset.mem_sdiff.mp (heq ▸ hvW)).2 (self_mem_reachSet hvW)⟩
        exact ih _ (Finset.card_lt_card hss) (rr3_isPlainMinimalWithSinksIn_imp hvW hv_out hpm) rfl
      · exact hpm

/-! ### Search-tree output record and branch combination -/

/-- Output record of a call to `Algorithm 2` (`KFVD`), storing the optimal cardinality, witness
solution, list of all explored leaf solutions, search-tree node count, and total work steps. -/
structure KFVDResult (V : Type*) where
  /-- Minimum solution size across all explored leaves. -/
  val : ℕ
  /-- Witness knot-free vertex deletion set achieving `val`. -/
  sol : Finset V
  /-- All leaf solutions produced across the recursion tree. -/
  leaves : List (Finset V)
  /-- Number of nodes in the recursion tree. -/
  nodeCount : ℕ
  /-- Explicit computational work steps (reduction steps plus polynomial per-node work). -/
  workSteps : ℕ

/-- Add a forced deletion prefix `P` (typically `N⁺(s)`) to every solution in a child result. -/
def KFVDResult.addPrefix [DecidableEq V] (P : Finset V) (r : KFVDResult V) : KFVDResult V :=
  { val := P.card + r.val
    sol := P ∪ r.sol
    leaves := r.leaves.map (P ∪ ·)
    nodeCount := r.nodeCount
    workSteps := r.workSteps }

theorem addPrefix_val [DecidableEq V] (P : Finset V) (r : KFVDResult V) :
    (r.addPrefix P).val = P.card + r.val := by rfl

theorem addPrefix_sol [DecidableEq V] (P : Finset V) (r : KFVDResult V) :
    (r.addPrefix P).sol = P ∪ r.sol := by rfl

theorem addPrefix_leaves [DecidableEq V] (P : Finset V) (r : KFVDResult V) :
    (r.addPrefix P).leaves = r.leaves.map (P ∪ ·) := by rfl

theorem addPrefix_leaves_length [DecidableEq V] (P : Finset V) (r : KFVDResult V) :
    (r.addPrefix P).leaves.length = r.leaves.length := by
  simp [KFVDResult.addPrefix]

theorem addPrefix_nodeCount [DecidableEq V] (P : Finset V) (r : KFVDResult V) :
    (r.addPrefix P).nodeCount = r.nodeCount := by rfl

theorem addPrefix_workSteps [DecidableEq V] (P : Finset V) (r : KFVDResult V) :
    (r.addPrefix P).workSteps = r.workSteps := by rfl

/-- Select the smaller-cardinality result between two branches. -/
def pickBetter (a b : KFVDResult V) : KFVDResult V :=
  if a.val ≤ b.val then a else b

/-- Combine a nonempty list of branch results `first :: rest` at an internal node charging
`localWork` work steps. -/
def combineResults (localWork : ℕ) (first : KFVDResult V)
    (rest : List (KFVDResult V)) : KFVDResult V :=
  let best := rest.foldl pickBetter first
  { val := best.val
    sol := best.sol
    leaves := first.leaves ++ (rest.map (·.leaves)).flatten
    nodeCount := 1 + first.nodeCount + (rest.map (·.nodeCount)).sum
    workSteps := localWork + first.workSteps + (rest.map (·.workSteps)).sum }

theorem foldl_pickBetter_spec :
    ∀ (rest : List (KFVDResult V)) (first : KFVDResult V),
      let b := rest.foldl pickBetter first
      (b = first ∨ b ∈ rest) ∧ b.val ≤ first.val ∧ ∀ r ∈ rest, b.val ≤ r.val
  | [], first => ⟨Or.inl rfl, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | r :: rs, first => by
    dsimp only [List.foldl]
    have ih := foldl_pickBetter_spec rs (pickBetter first r)
    refine ⟨?_, ?_, ?_⟩
    · rcases ih.1 with h | h
      · by_cases hle : first.val ≤ r.val
        · have hp : pickBetter first r = first := by unfold pickBetter; simp [hle]
          rw [hp] at h ⊢
          exact Or.inl h
        · have hp : pickBetter first r = r := by unfold pickBetter; simp [hle]
          rw [hp] at h ⊢
          exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem r h)
    · have hle : (pickBetter first r).val ≤ first.val := by
        unfold pickBetter; split_ifs <;> omega
      exact ih.2.1.trans hle
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hle : (pickBetter first x).val ≤ x.val := by
          unfold pickBetter; split_ifs <;> omega
        exact ih.2.1.trans hle
      · exact ih.2.2 x hx'

theorem combineResults_val (localWork : ℕ) (first : KFVDResult V) (rest : List (KFVDResult V)) :
    (combineResults localWork first rest).val = (rest.foldl pickBetter first).val := by rfl

theorem combineResults_sol (localWork : ℕ) (first : KFVDResult V) (rest : List (KFVDResult V)) :
    (combineResults localWork first rest).sol = (rest.foldl pickBetter first).sol := by rfl

theorem combineResults_nodeCount (localWork : ℕ) (first : KFVDResult V)
    (rest : List (KFVDResult V)) :
    (combineResults localWork first rest).nodeCount =
      1 + first.nodeCount + (rest.map (·.nodeCount)).sum := by rfl

theorem combineResults_workSteps (localWork : ℕ) (first : KFVDResult V)
    (rest : List (KFVDResult V)) :
    (combineResults localWork first rest).workSteps =
      localWork + first.workSteps + (rest.map (·.workSteps)).sum := by rfl

theorem mem_combineResults_leaves {localWork : ℕ} {first : KFVDResult V}
    {rest : List (KFVDResult V)} {S : Finset V} :
    S ∈ (combineResults localWork first rest).leaves ↔
      S ∈ first.leaves ∨ ∃ r ∈ rest, S ∈ r.leaves := by
  simp [combineResults]

theorem length_combineResults_leaves (localWork : ℕ) (first : KFVDResult V)
    (rest : List (KFVDResult V)) :
    (combineResults localWork first rest).leaves.length =
      first.leaves.length + (rest.map (fun r ↦ r.leaves.length)).sum := by
  simp [combineResults, List.length_flatten, Function.comp_def]

/-! ### Termination, selection, and Measure & Conquer list combinators -/

theorem phi4_updateSink_lt_of_le [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U W' U' : Finset V} {s : V}
    (hU' : U' ⊆ W') (hphi : phi4 W' U' ≤ phi4 W U) (hsU : s ∈ U') :
    phi4 (updateSink D W' U' s).1 (updateSink D W' U' s).2 < phi4 W U := by
  have hdrop : 4 ≤ drop4 D W' U' s := by
    have h4 : 4 ≤ phi4 (reachSet D W' s) U' := by
      have hsub : ({s} : Finset V) ⊆ reachSet D W' s :=
        Finset.singleton_subset_iff.mpr (self_mem_reachSet (hU' hsU))
      have hle := phi4_mono hsub (Finset.Subset.refl U')
      rw [phi4_eq_sum, Finset.sum_singleton, phi4Val_of_mem hsU] at hle
      exact hle
    exact h4.trans (drop4_ge_phi4 D W' U' s)
  have hadd := phi4_updateSink_add_drop4 (D := D) (x := s) hU'
  omega

theorem phi4_updateInstance_some_lt_of_le [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U W' U' NS : Finset V} {s : V}
    (hU' : U' ⊆ W') (hphi : phi4 W' U' ≤ phi4 W U) (hsU : s ∈ U') :
    phi4 (updateInstance D W' U' (some s) NS).1
      (updateInstance D W' U' (some s) NS).2 < phi4 W U := by
  have h1 := phi4_updateSink_lt_of_le (D := D) hU' hphi hsU
  have h2 : phi4 (updateInstance D W' U' (some s) NS).1
      (updateInstance D W' U' (some s) NS).2 ≤
      phi4 (updateSink D W' U' s).1 (updateSink D W' U' s).2 := by
    rw [updateInstance_some_fst, updateInstance_some_snd]
    exact phi4_mono (Finset.Subset.refl _) Finset.sdiff_subset
  omega

theorem phi4_erase_lt_of_le [DecidableEq V] {W U W' U' : Finset V} {x : V}
    (hU' : U' ⊆ W') (hphi : phi4 W' U' ≤ phi4 W U) (hxU : x ∈ U') :
    phi4 W' (U'.erase x) < phi4 W U := by
  have hadd := phi4_updateNonSinks_singleton hU' hxU
  omega

theorem sub1Done_of_sort_nil [LinearOrder V] {D : Digraph V} [DecidableRel D.Adj]
    {W U : Finset V} (h : (U.filter fun v ↦ 15 ≤ drop4 D W U v).sort = []) :
    Sub1Done D W U := by
  intro v hv
  by_contra hge
  have h15 : 15 ≤ drop4 D W U v := by omega
  have hmem : v ∈ (U.filter fun w ↦ 15 ≤ drop4 D W U w).sort :=
    (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_filter.mpr ⟨hv, h15⟩)
  rw [h] at hmem
  exact List.not_mem_nil hmem

theorem survivingSet_nonempty_of_sort_nil [LinearOrder V] {D : Digraph V}
    [DecidableRel D.Adj] {W U : Finset V}
    (h : (U.filter fun v ↦ survivingSet D W U v = ∅).sort = []) {x : V} (hxU : x ∈ U) :
    (survivingSet D W U x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hmem : x ∈ (U.filter fun w ↦ survivingSet D W U w = ∅).sort :=
    (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_filter.mpr ⟨hxU, hemp⟩)
  rw [h] at hmem
  exact List.not_mem_nil hmem

theorem sort_ne_nil_of_ne_empty [LinearOrder V] {A : Finset V} (h : A ≠ ∅) :
    A.sort ≠ [] := by
  intro hnil
  apply h
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  have := (Finset.mem_sort (r := (· ≤ ·))).mpr hv
  rw [hnil] at this
  exact List.not_mem_nil this

/-- Deterministic vertex selector for Subroutine 3: prefers an undecided surviving vertex
`y ∈ survivingSet D W U x ∩ U` whenever one exists, and otherwise picks the smallest vertex in
`survivingSet D W U x`. -/
def pickSub3Y [LinearOrder V] (D : Digraph V) [DecidableRel D.Adj]
    (W U : Finset V) (x : V) : Option V :=
  match (survivingSet D W U x ∩ U).sort with
  | y :: _ => some y
  | [] => (survivingSet D W U x).sort.head?

theorem sub3_y_spec [LinearOrder V] {D : Digraph V} [DecidableRel D.Adj]
    {W U : Finset V} {x : V} (hS : (survivingSet D W U x).Nonempty) :
    ∃ y, pickSub3Y D W U x = some y ∧ y ∈ survivingSet D W U x ∧
      ((survivingSet D W U x ∩ U).Nonempty → y ∈ U) := by
  unfold pickSub3Y
  cases hp : (survivingSet D W U x ∩ U).sort with
  | cons y ys =>
    have hy : y ∈ survivingSet D W U x ∩ U := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hp]; exact List.mem_cons_self
    exact ⟨y, rfl, (Finset.mem_inter.mp hy).1, fun _ ↦ (Finset.mem_inter.mp hy).2⟩
  | nil =>
    have hall : (survivingSet D W U x).sort ≠ [] :=
      sort_ne_nil_of_ne_empty (Finset.nonempty_iff_ne_empty.mp hS)
    cases ha : (survivingSet D W U x).sort with
    | nil => exact (hall ha).elim
    | cons y ys =>
      have hy : y ∈ survivingSet D W U x := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), ha]; exact List.mem_cons_self
      refine ⟨y, rfl, hy, fun ⟨z, hz⟩ ↦ ?_⟩
      have hz' := (Finset.mem_sort (r := (· ≤ ·))).mpr hz
      rw [hp] at hz'
      exact (List.not_mem_nil hz').elim

private theorem pow_le_pow_mul_inv_pow {m' d m : ℕ} (hmd : m' + d ≤ m) :
    branchBase4 ^ m' ≤ branchBase4 ^ m * branchBase4⁻¹ ^ d := by
  have h1 : branchBase4 ^ m' ≤ branchBase4 ^ (m - d) :=
    pow_le_pow_right₀ one_le_branchBase4 (by omega)
  have h2 : branchBase4 ^ (m - d) = branchBase4 ^ m * branchBase4⁻¹ ^ d := by
    rw [inv_pow]
    have hne : branchBase4 ^ d ≠ 0 := pow_ne_zero d branchBase4_pos.ne'
    rw [eq_mul_inv_iff_mul_eq₀ hne, ← pow_add, Nat.sub_add_cancel (by omega)]
  exact h2 ▸ h1

private theorem sum_leaves_le_pow_mul_charSum {m : ℕ} :
    ∀ (pairs : List (ℕ × ℕ)),
      (∀ p ∈ pairs, ∃ m' : ℕ, m' + p.2 ≤ m ∧ (p.1 : ℝ) ≤ branchBase4 ^ m') →
      ((pairs.map Prod.fst).sum : ℝ) ≤
        branchBase4 ^ m * charSum (pairs.map Prod.snd) branchBase4
  | [], _ => by simp [charSum]
  | (c, d) :: ps, hp => by
    obtain ⟨m', hmd, hc⟩ := hp (c, d) List.mem_cons_self
    have ih := sum_leaves_le_pow_mul_charSum ps fun p h ↦ hp p (List.mem_cons_of_mem _ h)
    have hterm : (c : ℝ) ≤ branchBase4 ^ m * branchBase4 ^ (-(d : ℝ)) := by
      rw [rpow_neg_natCast_eq_inv_pow branchBase4_pos.le]
      exact hc.trans (pow_le_pow_mul_inv_pow hmd)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, charSum_cons]
    linarith

private theorem sum_nodes_le_mul_pow_mul_charSum {m : ℕ} :
    ∀ (pairs : List (ℕ × ℕ)),
      (∀ p ∈ pairs, ∃ m' : ℕ, m' + p.2 ≤ m ∧ 1 ≤ p.2 ∧
        (p.1 : ℝ) ≤ (m' + 1 : ℝ) * branchBase4 ^ m') →
      ((pairs.map Prod.fst).sum : ℝ) ≤
        (m : ℝ) * branchBase4 ^ m * charSum (pairs.map Prod.snd) branchBase4
  | [], _ => by simp [charSum]
  | (c, d) :: ps, hp => by
    obtain ⟨m', hmd, hd1, hc⟩ := hp (c, d) List.mem_cons_self
    have ih := sum_nodes_le_mul_pow_mul_charSum ps fun p h ↦ hp p (List.mem_cons_of_mem _ h)
    have hm'm : (m' + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m' + 1 ≤ m)
    have hpow := pow_le_pow_mul_inv_pow hmd
    have hterm : (c : ℝ) ≤ (m : ℝ) * branchBase4 ^ m * branchBase4 ^ (-(d : ℝ)) := by
      rw [rpow_neg_natCast_eq_inv_pow branchBase4_pos.le]
      have h1 : (m' + 1 : ℝ) * branchBase4 ^ m' ≤ (m : ℝ) * branchBase4 ^ m' :=
        mul_le_mul_of_nonneg_right hm'm (pow_nonneg branchBase4_pos.le m')
      have h2 : (m : ℝ) * branchBase4 ^ m' ≤ (m : ℝ) * (branchBase4 ^ m * branchBase4⁻¹ ^ d) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg m)
      linarith
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, charSum_cons]
    linarith

/-- Combine Measure & Conquer leaf and node bounds across `combineResults` from a characteristic
sum certificate `charSum (d0 :: ds) branchBase4 ≤ 1`. -/
theorem combine_leaves_nodes_bound {m localWork : ℕ} {first : KFVDResult V}
    {rest : List (KFVDResult V)} {d0 : ℕ} {ds : List ℕ}
    (hlen : rest.length = ds.length)
    (h0 : ∃ m' : ℕ, m' + d0 ≤ m ∧ 1 ≤ d0 ∧
      (first.leaves.length : ℝ) ≤ branchBase4 ^ m' ∧
      (first.nodeCount : ℝ) ≤ (m' + 1 : ℝ) * branchBase4 ^ m')
    (hrest : ∀ i : Fin rest.length, ∃ m' : ℕ,
      m' + ds[i.val]'(hlen ▸ i.isLt) ≤ m ∧ 1 ≤ ds[i.val]'(hlen ▸ i.isLt) ∧
      ((rest[i.val]'i.isLt).leaves.length : ℝ) ≤ branchBase4 ^ m' ∧
      ((rest[i.val]'i.isLt).nodeCount : ℝ) ≤ (m' + 1 : ℝ) * branchBase4 ^ m')
    (hcs : charSum (d0 :: ds) branchBase4 ≤ 1) :
    ((combineResults localWork first rest).leaves.length : ℝ) ≤ branchBase4 ^ m ∧
      ((combineResults localWork first rest).nodeCount : ℝ) ≤
        (m + 1 : ℝ) * branchBase4 ^ m := by
  let lp : List (ℕ × ℕ) := (first.leaves.length, d0) ::
    (List.finRange rest.length).map fun i ↦ (rest[i].leaves.length, ds[i.val]'(hlen ▸ i.isLt))
  let np : List (ℕ × ℕ) := (first.nodeCount, d0) ::
    (List.finRange rest.length).map fun i ↦ (rest[i].nodeCount, ds[i.val]'(hlen ▸ i.isLt))
  have hmap_snd : ∀ f : KFVDResult V → ℕ,
      ((List.finRange rest.length).map fun i ↦
        (f rest[i], ds[i.val]'(hlen ▸ i.isLt))).map Prod.snd = ds := by
    intro f
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      simp
  have hmap_fst : ∀ f : KFVDResult V → ℕ,
      ((List.finRange rest.length).map fun i ↦
        (f rest[i], ds[i.val]'(hlen ▸ i.isLt))).map Prod.fst = rest.map f := by
    intro f
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  have hlp_snd : lp.map Prod.snd = d0 :: ds := by
    dsimp only [lp]; rw [List.map_cons, hmap_snd (fun r ↦ r.leaves.length)]
  have hnp_snd : np.map Prod.snd = d0 :: ds := by
    dsimp only [np]; rw [List.map_cons, hmap_snd (fun r ↦ r.nodeCount)]
  have hlp_fst : (lp.map Prod.fst).sum = (combineResults localWork first rest).leaves.length := by
    rw [length_combineResults_leaves]
    dsimp only [lp]
    rw [List.map_cons, List.sum_cons, hmap_fst (fun r ↦ r.leaves.length)]
  have hnp_fst : 1 + (np.map Prod.fst).sum = (combineResults localWork first rest).nodeCount := by
    rw [combineResults_nodeCount]
    dsimp only [np]
    rw [List.map_cons, List.sum_cons, hmap_fst (fun r ↦ r.nodeCount)]
    omega
  have hleaves := sum_leaves_le_pow_mul_charSum (m := m) lp (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · obtain ⟨m', hmd, _, hl, _⟩ := h0; exact ⟨m', hmd, hl⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨m', hmd, _, hl, _⟩ := hrest i; exact ⟨m', hmd, hl⟩)
  have hnodes := sum_nodes_le_mul_pow_mul_charSum (m := m) np (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · obtain ⟨m', hmd, hd1, _, hn⟩ := h0; exact ⟨m', hmd, hd1, hn⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨m', hmd, hd1, _, hn⟩ := hrest i; exact ⟨m', hmd, hd1, hn⟩)
  rw [hlp_fst, hlp_snd] at hleaves
  rw [hnp_snd] at hnodes
  have hpow_pos : (0 : ℝ) ≤ branchBase4 ^ m := pow_nonneg branchBase4_pos.le m
  have h1_le_pow : (1 : ℝ) ≤ branchBase4 ^ m := one_le_pow₀ one_le_branchBase4
  refine ⟨hleaves.trans (by nlinarith), ?_⟩
  have hnc_cast : ((combineResults localWork first rest).nodeCount : ℝ) =
      1 + ((np.map Prod.fst).sum : ℝ) := by exact_mod_cast hnp_fst.symm
  rw [hnc_cast]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) * branchBase4 ^ m :=
    mul_nonneg (Nat.cast_nonneg m) hpow_pos
  nlinarith

/-- Combine per-node work bounds across `combineResults`. -/
theorem combine_work_bound {localWork C : ℕ} {first : KFVDResult V}
    {rest : List (KFVDResult V)}
    (hlw : localWork ≤ C) (h1 : first.workSteps ≤ C * first.nodeCount)
    (hrest : ∀ r ∈ rest, r.workSteps ≤ C * r.nodeCount) :
    (combineResults localWork first rest).workSteps ≤
      C * (combineResults localWork first rest).nodeCount := by
  rw [combineResults_workSteps, combineResults_nodeCount]
  have hsum : (rest.map (·.workSteps)).sum ≤ C * (rest.map (·.nodeCount)).sum := by
    induction rest with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hr := hrest r List.mem_cons_self
      have hrs := ih fun x hx ↦ hrest x (List.mem_cons_of_mem r hx)
      nlinarith
  nlinarith

end Papers.arxiv_2303_10866
