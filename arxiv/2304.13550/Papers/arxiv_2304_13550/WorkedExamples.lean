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
public import Papers.arxiv_2304_13550.DisjunctiveDoubleCycles

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Worked Examples and Joint Non-Vacuity Witnesses (Examples 1–2, Figures 1–4)

This module formalizes the concrete examples and figures from Pacôme Perrotin and Sylvain Sené,
*Turning block-sequential automata networks into smaller parallel networks with isomorphic limit
dynamics* (`arXiv:2304.13550`), together with unconditional non-degenerate joint non-vacuity
witnesses for Theorems 3, 4, and 5.

## Main definitions

* `example1Net`, `example1Net_tc`: The 3-node Boolean automata network of **Example 1**
  (, `main.tex:247-256`, Figures 1–3) together with its `t = 1` tangential
  cycle structure.
* `example2Blocks`: The non-block-sequential periodic schedule of **Example 2**
  (, `main.tex:319-333`).
* `fig4Net`, `fig4Net_tc`, `fig4Schedule`: The 6-node Boolean tangential cycle and block-sequential
  schedule of **Figure 4** (, `main.tex:784-995`).

## Main results

* `example1_interactionDigraph`, `example1_parallel_cycle5`, `example1_seq_cycle2`: Exact
  verification of Figures 1–3 (`main.tex:258-274, 359-455`).
* `example2_eval`: Verification of **Example 2** (`F_Δ(000) = 111`, `main.tex:319-333`).
* `fig4_witness_theorem3` & `fig4_witness_theorem4`: Joint non-vacuity witnesses for **Theorem 3**
  (`6 → 4` nodes, `ltEdgeCount = 2`) and **Theorem 4** (`theorem_bool_reduction_eq`,
  `maxCycleLength = 4`) on Figure 4.
* `example1_witness_theorem3_pos_tangent`: Joint non-vacuity witness for **Theorem 3** with
  strictly positive tangent length `t = 1` (`3 → 2` nodes).
* `dc32_witness_theorem5`: Non-degenerate witness for **Theorem 5** reducing `DC(+, -, 3, 2)` under
  a block-sequential schedule to `DC(+, -, 2, 2)`.
-/

public section

namespace Papers.arxiv_2304_13550

/-! ### **Example 1** (, Figures 1–3) & **Example 2** -/

/-- Automata network of **Example 1** (, `main.tex:247-256`):
`0 = a`, `1 = b`, `2 = c` with `f_a(x) = ¬x_b ∨ x_c`, `f_b(x) = x_a`, `f_c(x) = ¬x_b`. -/
@[expose]
def example1Net : AutomataNetwork (Fin 3) Bool := fun x i ↦
  match i with
  | ⟨0, _⟩ => !x 1 || x 2
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => !x 1

/-- Exact interaction digraph of **Example 1** (Figure 1, , `main.tex:258-274`):
edges are precisely `(a, b), (b, c), (c, a), (b, a)`. -/
theorem example1_interactionDigraph (u v : Fin 3) :
    (interactionDigraph example1Net).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 0) := by
  rw [interactionDigraph_adj, influences_iff_exists_update]
  fin_cases u <;> fin_cases v
  all_goals first
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun _ ↦ false, true, by decide⟩⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun k ↦ decide (k = 1), true, by decide⟩⟩
    | exact ⟨fun ⟨x, a, hne⟩ ↦ by
        exfalso; apply hne; simp [example1Net],
        fun h ↦ by exfalso; revert h; decide⟩

/-- Explicit `TangentialCycle` structure on `example1Net` with `tangent = [0, 1]` (`t = 1`),
cycle 0 = `[0, 1, 0]` (length 2), and cycle 1 = `[0, 1, 2, 0]` (length 3). -/
@[expose]
def example1Net_tc : TangentialCycle example1Net where
  numCycles := 2
  numCycles_pos := by decide
  tangent := [0, 1]
  tangent_nonempty := by decide
  tangent_nodup := by decide
  branches := fun i ↦ match i with | ⟨0, _⟩ => [] | ⟨1, _⟩ => [2]
  branches_nodup := fun i ↦ by fin_cases i <;> decide
  tangent_disjoint_branch := fun i x hx ↦ by fin_cases i <;> fin_cases x <;> simp_all
  branches_pairwise_disjoint := fun i j hij x hx ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
  at_most_one_empty_branch := fun i j hi hj ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  covers := fun s ↦ by
    fin_cases s
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, by simp⟩
  adj_iff := fun u v ↦ by
    rw [example1_interactionDigraph]
    fin_cases u <;> fin_cases v
    all_goals
      simp only [Fin.exists_fin_two, Fin.isValue, List.getLast_cons_cons, List.getLast_singleton,
        List.head_cons, List.cons_append, List.nil_append, pathEdge_cons_cons, pathEdge_singleton,
        or_false]
    all_goals decide

/-- Parallel dynamics of **Example 1** contains the 5-cycle
`000 → 101 → 111 → 110 → 010 → 000` (Figure 3 left, `main.tex:398-422`). -/
theorem example1_parallel_cycle5 :
    let c000 : Fin 3 → Bool := fun _ ↦ false
    let c101 : Fin 3 → Bool := fun i ↦ decide (i = 0 ∨ i = 2)
    let c111 : Fin 3 → Bool := fun _ ↦ true
    let c110 : Fin 3 → Bool := fun i ↦ decide (i = 0 ∨ i = 1)
    let c010 : Fin 3 → Bool := fun i ↦ decide (i = 1)
    example1Net c000 = c101 ∧ example1Net c101 = c111 ∧ example1Net c111 = c110 ∧
      example1Net c110 = c010 ∧ example1Net c010 = c000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> decide)

/-- Sequential schedule `Δ = ({a}, {b}, {c})` of Figures 2–3 (`main.tex:373-374, 451-452`). -/
def example1SeqSchedule : BlockSequentialSchedule (Fin 3) where
  blocks := [{0}, {1}, {2}]
  nonempty_mem := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  pairwise_disjoint := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq, false_implies, implies_true]
    decide
  covers := fun s ↦ by
    fin_cases s
    · exact ⟨{0}, by simp, by decide⟩
    · exact ⟨{1}, by simp, by decide⟩
    · exact ⟨{2}, by simp, by decide⟩

/-- Sequential dynamics of **Example 1** under `({a}, {b}, {c})` contains the 2-cycle
`001 ↔ 110` (Figure 3 right, `main.tex:423-447`). -/
theorem example1_seq_cycle2 :
    let c001 : Fin 3 → Bool := fun i ↦ decide (i = 2)
    let c110 : Fin 3 → Bool := fun i ↦ decide (i = 0 ∨ i = 1)
    scheduleUpdate example1Net example1SeqSchedule.blocks c001 = c110 ∧
      scheduleUpdate example1Net example1SeqSchedule.blocks c110 = c001 := by
  refine ⟨?_, ?_⟩ <;>
    (funext i; simp only [example1SeqSchedule, scheduleUpdate_cons, scheduleUpdate_nil];
      fin_cases i <;> simp [example1Net])

/-- Periodic update schedule `Δ = ({b, c}, {a}, {a, b})` of **Example 2**
(, `main.tex:319-333`). -/
@[expose]
def example2Blocks : List (Finset (Fin 3)) := [{1, 2}, {0}, {0, 1}]

/-- **Example 2** (, `main.tex:319-333`):
`F_Δ(000) = (F_{a,b} ∘ F_a ∘ F_{b,c})(000) = 111`. -/
theorem example2_eval :
    scheduleUpdate example1Net example2Blocks (fun _ ↦ false) = fun _ ↦ true := by
  funext i
  simp only [example2Blocks, scheduleUpdate_cons, scheduleUpdate_nil]
  fin_cases i <;> simp [example1Net]

/-! ### Joint non-vacuity witness for **Theorem 3** with positive tangent (`t = 1`) -/

/-- Block-sequential schedule `Δ = ({a}, {b, c})` on `example1Net` creating the single tangent
`<`-edge `(a, b)` (`ltEdgeCount = 1`, satisfying (H1)–(H3) with `tangentLength = 1`). -/
def example1TangentSchedule : BlockSequentialSchedule (Fin 3) where
  blocks := [{0}, {1, 2}]
  nonempty_mem := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  pairwise_disjoint := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq, false_implies, implies_true]
    decide
  covers := fun s ↦ by
    fin_cases s
    · exact ⟨{0}, by simp, by decide⟩
    · exact ⟨{1, 2}, by simp, by decide⟩
    · exact ⟨{1, 2}, by simp, by decide⟩

private theorem blockIdx_example1TangentSchedule (s : Fin 3) :
    example1TangentSchedule.blockIdx s = if s = 0 then 0 else 1 := by
  fin_cases s
  · exact ((example1TangentSchedule.mem_block_iff_eq_blockIdx 0 (i := 0) (by decide)).mp
      (by decide)).symm
  · exact ((example1TangentSchedule.mem_block_iff_eq_blockIdx 1 (i := 1) (by decide)).mp
      (by decide)).symm
  · exact ((example1TangentSchedule.mem_block_iff_eq_blockIdx 2 (i := 1) (by decide)).mp
      (by decide)).symm

/-- **Joint Non-Vacuity Witness for Theorem 3 (`t = 1 > 0`)**: `example1Net` has strictly positive
tangent length `1` and satisfies hypotheses (H1)–(H3) under `example1TangentSchedule` with
`ltEdgeCount = 1`; Algorithm 3 reduces `parallelize example1Net example1TangentSchedule` to a
2-node zero-tangent tangential cycle with isomorphic limit dynamics. -/
theorem example1_witness_theorem3_pos_tangent :
    example1Net_tc.tangentLength = 1 ∧
    ltEdgeCount example1Net example1TangentSchedule = 1 ∧
    ∃ N' : SubNetwork (Fin 3) Bool,
      AlgoTCRedReach (SubNetwork.ofFull (parallelize example1Net example1TangentSchedule)) N' ∧
      IsAlgoTCNormalForm N' ∧
      N'.carrier.card = 2 ∧
      LimitDynamicsIso (scheduleUpdate example1Net example1TangentSchedule.blocks) N'.net ∧
      ∃ tc' : TangentialCycle N'.net, tc'.tangentLength = 0 := by
  have ht : example1Net_tc.tangentLtCount example1TangentSchedule = 1 := by
    rw [TangentialCycle.tangentLtCount_eq]
    change pathLtCount example1TangentSchedule [0, 1] = 1
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_example1TangentSchedule]
    decide
  have hb0 : example1Net_tc.branchLtCount example1TangentSchedule ⟨0, by decide⟩ = 0 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount example1TangentSchedule [1, 0] = 0
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_example1TangentSchedule]
    decide
  have hb1 : example1Net_tc.branchLtCount example1TangentSchedule ⟨1, by decide⟩ = 0 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount example1TangentSchedule [1, 2, 0] = 0
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_example1TangentSchedule]
    decide
  have hlt : ltEdgeCount example1Net example1TangentSchedule = 1 := by
    rw [example1Net_tc.ltEdgeCount_eq]
    have huniv : (Finset.univ : Finset (Fin example1Net_tc.numCycles)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    have hne : (⟨0, by decide⟩ : Fin example1Net_tc.numCycles) ≠ ⟨1, by decide⟩ := by decide
    rw [ht, huniv, Finset.sum_pair hne, hb0, hb1]
    rfl
  have hbare : ∀ i j : Fin example1Net_tc.numCycles,
      example1Net_tc.branchLtCount example1TangentSchedule i =
        (example1Net_tc.branches i).length →
      example1Net_tc.branchLtCount example1TangentSchedule j =
        (example1Net_tc.branches j).length → i = j := by
    have heq0 : ∀ k : Fin example1Net_tc.numCycles,
        example1Net_tc.branchLtCount example1TangentSchedule k =
          (example1Net_tc.branches k).length → k = ⟨0, by decide⟩ := by
      intro k hk
      fin_cases k
      · rfl
      · rw [hb1] at hk; exact absurd hk (by decide)
    intro i j hi hj
    exact (heq0 i hi).trans (heq0 j hj).symm
  obtain ⟨N', hreach, hnf⟩ :=
    algoTCRed_terminates (SubNetwork.ofFull (parallelize example1Net example1TangentSchedule))
  obtain ⟨hcard, hiso, tc', _, _, _, _, htl', _, _, _⟩ :=
    theorem_size_reduction example1Net_tc example1TangentSchedule (Or.inl ht)
      example1Net_tc.isNonCentralBijective_of_bool example1Net_tc.surjective_central_of_bool
      hbare hreach hnf
  have hcard2 : N'.carrier.card = 2 := by
    have hf : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  have htl0 : tc'.tangentLength = 0 := by
    have : example1Net_tc.tangentLength = 1 := rfl
    omega
  exact ⟨rfl, hlt, N', hreach, hnf, hcard2, hiso, tc', htl0⟩

/-! ### **Figure 4** (, `main.tex:784-995`) — Witnesses for Theorems 3 & 4 -/

/-- The 6-node Boolean tangential cycle of **Figure 4** (, `main.tex:814-821`):
`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = e`, `5 = h`, with
`f_a = x_a ∨ x_d ∨ ¬x_h`, `f_b = ¬x_a`, `f_c = x_b`, `f_d = x_c`, `f_e = x_a`, `f_h = x_e`. -/
@[expose]
def fig4Net : AutomataNetwork (Fin 6) Bool := fun x i ↦
  match i with
  | ⟨0, _⟩ => x 0 || x 3 || !x 5
  | ⟨1, _⟩ => !x 0
  | ⟨2, _⟩ => x 1
  | ⟨3, _⟩ => x 2
  | ⟨4, _⟩ => x 0
  | ⟨5, _⟩ => x 4

/-- Explicit `TangentialCycle` structure on `fig4Net` (`t = 0`, three cycles of distinct lengths
`1, 4, 3`: `[a, a]`, `[a, b, c, d, a]`, `[a, e, h, a]`). -/
@[expose]
def fig4Net_tc : TangentialCycle fig4Net where
  numCycles := 3
  numCycles_pos := by decide
  tangent := [0]
  tangent_nonempty := by decide
  tangent_nodup := by decide
  branches := fun i ↦
    match i with
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [1, 2, 3]
    | ⟨2, _⟩ => [4, 5]
  branches_nodup := fun i ↦ by fin_cases i <;> decide
  tangent_disjoint_branch := fun i x hx ↦ by fin_cases i <;> fin_cases x <;> simp_all
  branches_pairwise_disjoint := fun i j hij x hx ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
  at_most_one_empty_branch := fun i j hi hj ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  covers := fun s ↦ by
    fin_cases s
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inr ⟨2, by simp⟩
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
      simp only [hfin3, Fin.isValue, List.getLast_singleton, List.head_cons, List.cons_append,
        List.nil_append, pathEdge_cons_cons, pathEdge_singleton, or_false, false_or]
    all_goals first
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun k ↦ decide (k = 5), true, by decide⟩⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun _ ↦ false, true, by decide⟩⟩
      | exact ⟨fun ⟨x, a, hne⟩ ↦ by
          exfalso; apply hne; simp [fig4Net],
          fun h ↦ by exfalso; revert h; decide⟩

/-- Block-sequential schedule `Δ = ({h}, {a, c, d, e}, {b})` of **Figure 4** (`main.tex:825`). -/
def fig4Schedule : BlockSequentialSchedule (Fin 6) where
  blocks := [{5}, {0, 2, 3, 4}, {1}]
  nonempty_mem := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  pairwise_disjoint := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq, false_implies, implies_true]
    decide
  covers := fun s ↦ by
    fin_cases s
    · exact ⟨{0, 2, 3, 4}, by simp, by decide⟩
    · exact ⟨{1}, by simp, by decide⟩
    · exact ⟨{0, 2, 3, 4}, by simp, by decide⟩
    · exact ⟨{0, 2, 3, 4}, by simp, by decide⟩
    · exact ⟨{0, 2, 3, 4}, by simp, by decide⟩
    · exact ⟨{5}, by simp, by decide⟩

private theorem blockIdx_fig4Schedule (s : Fin 6) :
    fig4Schedule.blockIdx s = if s = 5 then 0 else if s = 1 then 2 else 1 := by
  fin_cases s
  · exact ((fig4Schedule.mem_block_iff_eq_blockIdx 0 (i := 1) (by decide)).mp (by decide)).symm
  · exact ((fig4Schedule.mem_block_iff_eq_blockIdx 1 (i := 2) (by decide)).mp (by decide)).symm
  · exact ((fig4Schedule.mem_block_iff_eq_blockIdx 2 (i := 1) (by decide)).mp (by decide)).symm
  · exact ((fig4Schedule.mem_block_iff_eq_blockIdx 3 (i := 1) (by decide)).mp (by decide)).symm
  · exact ((fig4Schedule.mem_block_iff_eq_blockIdx 4 (i := 1) (by decide)).mp (by decide)).symm
  · exact ((fig4Schedule.mem_block_iff_eq_blockIdx 5 (i := 0) (by decide)).mp (by decide)).symm

/-- **Joint Non-Vacuity Witness for Theorem 3 (Figure 4)**: `fig4Net` under `fig4Schedule` has
`ltEdgeCount = 2` and satisfies all hypotheses of Theorem 3; Algorithm 3 reduces it from 6 nodes
to a 4-node zero-tangent tangential cycle with cycle lengths `1, 3, 2` and isomorphic limit
dynamics (matching step 4 of Figure 4, `main.tex:908-941`). -/
theorem fig4_witness_theorem3 :
    ltEdgeCount fig4Net fig4Schedule = 2 ∧
    ∃ N' : SubNetwork (Fin 6) Bool,
      AlgoTCRedReach (SubNetwork.ofFull (parallelize fig4Net fig4Schedule)) N' ∧
      IsAlgoTCNormalForm N' ∧
      N'.carrier.card = 4 ∧
      LimitDynamicsIso (scheduleUpdate fig4Net fig4Schedule.blocks) N'.net ∧
      ∃ (tc' : TangentialCycle N'.net) (hnum : tc'.numCycles = 3),
        tc'.tangentLength = 0 ∧
        tc'.cycleLength ⟨0, by omega⟩ = 1 ∧
        tc'.cycleLength ⟨1, by omega⟩ = 3 ∧
        tc'.cycleLength ⟨2, by omega⟩ = 2 := by
  have ht : fig4Net_tc.tangentLtCount fig4Schedule = 0 := by
    rw [TangentialCycle.tangentLtCount_eq]
    change pathLtCount fig4Schedule [0] = 0
    exact pathLtCount_singleton _ _
  have hb0 : fig4Net_tc.branchLtCount fig4Schedule ⟨0, by decide⟩ = 0 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount fig4Schedule [0, 0] = 0
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_fig4Schedule]
    decide
  have hb1 : fig4Net_tc.branchLtCount fig4Schedule ⟨1, by decide⟩ = 1 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount fig4Schedule [0, 1, 2, 3, 0] = 1
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_fig4Schedule]
    decide
  have hb2 : fig4Net_tc.branchLtCount fig4Schedule ⟨2, by decide⟩ = 1 := by
    rw [TangentialCycle.branchLtCount_eq]
    change pathLtCount fig4Schedule [0, 4, 5, 0] = 1
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_fig4Schedule]
    decide
  have hlt : ltEdgeCount fig4Net fig4Schedule = 2 := by
    rw [fig4Net_tc.ltEdgeCount_eq]
    have huniv : (Finset.univ : Finset (Fin fig4Net_tc.numCycles)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have h012 : (⟨0, by decide⟩ : Fin fig4Net_tc.numCycles) ∉
        ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin fig4Net_tc.numCycles)) := by decide
    have h12 : (⟨1, by decide⟩ : Fin fig4Net_tc.numCycles) ≠ ⟨2, by decide⟩ := by decide
    rw [ht, huniv, Finset.sum_insert h012, Finset.sum_pair h12, hb0, hb1, hb2]
    rfl
  have hbare : ∀ i j : Fin fig4Net_tc.numCycles,
      fig4Net_tc.branchLtCount fig4Schedule i = (fig4Net_tc.branches i).length →
      fig4Net_tc.branchLtCount fig4Schedule j = (fig4Net_tc.branches j).length → i = j := by
    have heq0 : ∀ k : Fin fig4Net_tc.numCycles,
        fig4Net_tc.branchLtCount fig4Schedule k = (fig4Net_tc.branches k).length →
        k = ⟨0, by decide⟩ := by
      intro k hk
      fin_cases k
      · rfl
      · rw [hb1] at hk; exact absurd hk (by decide)
      · rw [hb2] at hk; exact absurd hk (by decide)
    intro i j hi hj
    exact (heq0 i hi).trans (heq0 j hj).symm
  obtain ⟨N', hreach, hnf⟩ :=
    algoTCRed_terminates (SubNetwork.ofFull (parallelize fig4Net fig4Schedule))
  obtain ⟨hcard, hiso, tc', hnum, _, _, _, htl', hcl', _, _⟩ :=
    theorem_size_reduction_bool_zero_tangent fig4Net_tc fig4Schedule rfl hbare hreach hnf
  have hcard4 : N'.carrier.card = 4 := by
    have hf : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
    omega
  have hc0 : tc'.cycleLength ⟨0, by have : fig4Net_tc.numCycles = 3 := rfl; omega⟩ = 1 := by
    have h := hcl' ⟨0, by decide⟩
    have hcl0 : fig4Net_tc.cycleLength ⟨0, by decide⟩ = 1 := rfl
    have hlt0 : fig4Net_tc.cycleLtCount fig4Schedule ⟨0, by decide⟩ = 0 := by
      rw [TangentialCycle.cycleLtCount_eq, ht, hb0]
    rw [hcl0, hlt0] at h
    exact h
  have hc1 : tc'.cycleLength ⟨1, by have : fig4Net_tc.numCycles = 3 := rfl; omega⟩ = 3 := by
    have h := hcl' ⟨1, by decide⟩
    have hcl1 : fig4Net_tc.cycleLength ⟨1, by decide⟩ = 4 := rfl
    have hlt1 : fig4Net_tc.cycleLtCount fig4Schedule ⟨1, by decide⟩ = 1 := by
      rw [TangentialCycle.cycleLtCount_eq, ht, hb1]
    rw [hcl1, hlt1] at h
    exact h
  have hc2 : tc'.cycleLength ⟨2, by have : fig4Net_tc.numCycles = 3 := rfl; omega⟩ = 2 := by
    have h := hcl' ⟨2, by decide⟩
    have hcl2 : fig4Net_tc.cycleLength ⟨2, by decide⟩ = 3 := rfl
    have hlt2 : fig4Net_tc.cycleLtCount fig4Schedule ⟨2, by decide⟩ = 1 := by
      rw [TangentialCycle.cycleLtCount_eq, ht, hb2]
    rw [hcl2, hlt2] at h
    exact h
  exact ⟨hlt, N', hreach, hnf, hcard4, hiso, tc', hnum, htl', hc0, hc1, hc2⟩

/-- **Joint Non-Vacuity Witness for Theorem 4 (`theorem_bool_reduction_eq`)**: `fig4Net` has
strictly distinct cycle lengths (`1, 4, 3`, so `maxCycleLength = 4`), so Algorithm 2 reduces it
to a 4-node network with isomorphic parallel limit dynamics (exact attainment of the bound). -/
theorem fig4_witness_theorem4 :
    fig4Net_tc.maxCycleLength = 4 ∧
    ∃ N' : SubNetwork (Fin 6) Bool,
      AlgoParaRedReach (SubNetwork.ofFull fig4Net) N' ∧
      IsAlgoParaNormalForm N' ∧
      N'.carrier.card = 4 ∧
      LimitDynamicsIso fig4Net N'.net := by
  have hmax : fig4Net_tc.maxCycleLength = 4 := by
    apply le_antisymm
    · apply fig4Net_tc.maxCycleLength_le
      intro i
      fin_cases i <;> simp [TangentialCycle.cycleLength_eq, fig4Net_tc]
    · have h1 := fig4Net_tc.cycleLength_le_maxCycleLength ⟨1, by decide⟩
      have hlen : fig4Net_tc.cycleLength ⟨1, by decide⟩ = 4 := by
        simp [TangentialCycle.cycleLength_eq, fig4Net_tc]
      omega
  have hdist : ∀ i j : Fin fig4Net_tc.numCycles,
      fig4Net_tc.cycleLength i = fig4Net_tc.cycleLength j → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  obtain ⟨N', hreach, hnf⟩ := algoParaRed_terminates (SubNetwork.ofFull fig4Net)
  obtain ⟨hcard, hiso⟩ := theorem_bool_reduction_eq fig4Net_tc hdist hreach hnf
  rw [hmax] at hcard
  exact ⟨hmax, N', hreach, hnf, hcard, hiso⟩

/-! ### Joint non-vacuity witness for **Theorem 5** (`DC(+, -, 3, 2) → DC(+, -, 2, 2)`) -/

/-- Explicit `Fin 4` alias of the canonical disjunctive double cycle `DC(+, -, 3, 2)`:
`f_0(x) = x_2 ∨ ¬x_3`, `f_1(x) = x_0`, `f_2(x) = x_1`, `f_3(x) = x_0`. -/
@[expose]
def dc32Net : AutomataNetwork (Fin 4) Bool := canonicalDC true false 3 2

/-- Explicit `TangentialCycle` structure on `dc32Net` (`tangent = [0]`, branches `[1, 2]` and
`[3]`). -/
@[expose]
def dc32Net_tc : TangentialCycle dc32Net where
  numCycles := 2
  numCycles_pos := by decide
  tangent := [0]
  tangent_nonempty := by decide
  tangent_nodup := by decide
  branches := fun i ↦ match i with | ⟨0, _⟩ => [1, 2] | ⟨1, _⟩ => [3]
  branches_nodup := fun i ↦ by fin_cases i <;> decide
  tangent_disjoint_branch := fun i x hx ↦ by fin_cases i <;> fin_cases x <;> simp_all
  branches_pairwise_disjoint := fun i j hij x hx ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
  at_most_one_empty_branch := fun i j hi hj ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  covers := fun s ↦ by
    fin_cases s
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
  adj_iff := fun u v ↦ by
    rw [interactionDigraph_adj, influences_iff_exists_update]
    fin_cases u <;> fin_cases v
    all_goals
      simp only [Fin.exists_fin_two, Fin.isValue, List.getLast_singleton, List.head_cons,
        List.cons_append, List.nil_append, pathEdge_cons_cons, pathEdge_singleton, or_false,
        false_or]
    all_goals first
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun k ↦ decide (k = 3), true, by decide⟩⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun _ ↦ false, true, by decide⟩⟩
      | exact ⟨fun ⟨x, a, hne⟩ ↦ by
          exfalso; apply hne; simp [dc32Net, canonicalDC_apply],
          fun h ↦ by exfalso; revert h; decide⟩

/-- Explicit `DisjunctiveDoubleCycle` witness for `dc32Net` (`DC(+, -, 3, 2)`). -/
def dc32Net_dc : DisjunctiveDoubleCycle dc32Net true false 3 2 where
  tc := dc32Net_tc
  numCycles_eq := rfl
  tangentLength_eq := rfl
  cycleLength_zero := rfl
  cycleLength_one := rfl
  centralSign₀ := true
  centralSign₁ := false
  central_eq := fun x ↦ by
    have hbl0 : dc32Net_tc.branchLast ⟨0, by decide⟩ = 2 := rfl
    have hbl1 : dc32Net_tc.branchLast ⟨1, by decide⟩ = 3 := rfl
    rw [hbl0, hbl1]
    rfl
  sign_zero := by
    have hnce1 : nonCentralEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        1 (by decide) = Equiv.refl Bool := by
      ext t
      exact (apply_nonCentralEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        (v := 1) (by decide) (fun _ ↦ t)).symm
    have hnce2 : nonCentralEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        2 (by decide) = Equiv.refl Bool := by
      ext t
      exact (apply_nonCentralEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        (v := 2) (by decide) (fun _ ↦ t)).symm
    have hcpe0 : cyclePathEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        ⟨0, by decide⟩ = Equiv.refl Bool := by
      rw [cyclePathEquiv_eq]
      have ht : pathEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
          dc32Net_tc.tangent (tangent_noncentral dc32Net_tc)
          (dc32Net_tc.tangent.length - 1) (by decide) = Equiv.refl Bool := rfl
      rw [ht, Equiv.refl_trans]
      have hfold := pathEquiv_cons_eq_foldl dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        dc32Net_tc.tangentEnd [1, 2] (branchPrefix_noncentral dc32Net_tc ⟨0, by decide⟩)
        (fun _ ↦ Equiv.refl Bool)
        (fun k hk ↦ by
          have hlt : k < 2 := hk
          interval_cases k
          · exact hnce1
          · exact hnce2)
      change pathEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        (dc32Net_tc.tangentEnd :: [1, 2]) _ [1, 2].length _ = _
      rw [hfold]
      rfl
    rw [hcpe0, Equiv.refl_trans, boolEquivSign_literalEvalEquiv]
  sign_one := by
    have hnce3 : nonCentralEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        3 (by decide) = Equiv.refl Bool := by
      ext t
      exact (apply_nonCentralEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        (v := 3) (by decide) (fun _ ↦ t)).symm
    have hcpe1 : cyclePathEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        ⟨1, by decide⟩ = Equiv.refl Bool := by
      rw [cyclePathEquiv_eq]
      have ht : pathEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
          dc32Net_tc.tangent (tangent_noncentral dc32Net_tc)
          (dc32Net_tc.tangent.length - 1) (by decide) = Equiv.refl Bool := rfl
      rw [ht, Equiv.refl_trans]
      have hfold := pathEquiv_cons_eq_foldl dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        dc32Net_tc.tangentEnd [3] (branchPrefix_noncentral dc32Net_tc ⟨1, by decide⟩)
        (fun _ ↦ Equiv.refl Bool)
        (fun k hk ↦ by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact hnce3)
      change pathEquiv dc32Net_tc dc32Net_tc.isNonCentralBijective_of_bool
        (dc32Net_tc.tangentEnd :: [3]) _ [3].length _ = _
      rw [hfold]
      rfl
    rw [hcpe1, Equiv.refl_trans, boolEquivSign_literalEvalEquiv]

/-- Block-sequential schedule `Δ = ({1}, {0, 2, 3})` on `dc32Net` creating the single `<`-edge
`(1, 2)` on cycle `0` (`A = 1, B = 0`). -/
def dc32Schedule : BlockSequentialSchedule (Fin 4) where
  blocks := [{1}, {0, 2, 3}]
  nonempty_mem := fun b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  pairwise_disjoint := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq, false_implies, implies_true]
    decide
  covers := fun s ↦ by
    fin_cases s
    · exact ⟨{0, 2, 3}, by simp, by decide⟩
    · exact ⟨{1}, by simp, by decide⟩
    · exact ⟨{0, 2, 3}, by simp, by decide⟩
    · exact ⟨{0, 2, 3}, by simp, by decide⟩

private theorem blockIdx_dc32Schedule (s : Fin 4) :
    dc32Schedule.blockIdx s = if s = 1 then 0 else 1 := by
  fin_cases s
  · exact ((dc32Schedule.mem_block_iff_eq_blockIdx 0 (i := 1) (by decide)).mp (by decide)).symm
  · exact ((dc32Schedule.mem_block_iff_eq_blockIdx 1 (i := 0) (by decide)).mp (by decide)).symm
  · exact ((dc32Schedule.mem_block_iff_eq_blockIdx 2 (i := 1) (by decide)).mp (by decide)).symm
  · exact ((dc32Schedule.mem_block_iff_eq_blockIdx 3 (i := 1) (by decide)).mp (by decide)).symm

/-- **Joint Non-Vacuity Witness for Theorem 5**: Under `dc32Schedule`, `DC(+, -, 3, 2)` has
`A = 1` `<`-edge on cycle `0` and `B = 0` `<`-edges on cycle `1`, so Theorem 5 yields isomorphic
limit dynamics between `DC(+, -, 3, 2)_Δ` and `DC(+, -, 2, 2)_π` (realized by `dcTwoTwoPosNeg`). -/
theorem dc32_witness_theorem5 :
    dc32Net_dc.tc.cycleLtCount dc32Schedule ⟨0, by decide⟩ = 1 ∧
    dc32Net_dc.tc.cycleLtCount dc32Schedule ⟨1, by decide⟩ = 0 ∧
    LimitDynamicsIso (scheduleUpdate dc32Net dc32Schedule.blocks) dcTwoTwoPosNeg := by
  have hA : dc32Net_dc.tc.cycleLtCount dc32Schedule ⟨0, by decide⟩ = 1 := by
    rw [TangentialCycle.cycleLtCount_eq, TangentialCycle.tangentLtCount_eq,
      TangentialCycle.branchLtCount_eq]
    change pathLtCount dc32Schedule [0] + pathLtCount dc32Schedule [0, 1, 2, 0] = 1
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_dc32Schedule]
    decide
  have hB : dc32Net_dc.tc.cycleLtCount dc32Schedule ⟨1, by decide⟩ = 0 := by
    rw [TangentialCycle.cycleLtCount_eq, TangentialCycle.tangentLtCount_eq,
      TangentialCycle.branchLtCount_eq]
    change pathLtCount dc32Schedule [0] + pathLtCount dc32Schedule [0, 3, 0] = 0
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_dc32Schedule]
    decide
  have hne : ¬ (3 - dc32Net_dc.tc.cycleLtCount dc32Schedule ⟨0, by decide⟩ = 1 ∧
      2 - dc32Net_dc.tc.cycleLtCount dc32Schedule ⟨1, by decide⟩ = 1) := by
    rw [hA, hB]; decide
  have hiso := (theorem_disjunctive_double_cycle dc32Net_dc dc32Schedule hne).2
    (by rw [hA, hB]; exact dcTwoTwoPosNeg_dc)
  exact ⟨hA, hB, hiso⟩

end Papers.arxiv_2304_13550

end
