module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Solving the recoverable robust shortest path problem in DAGs", arXiv:2309.02816,
   https://arxiv.org/abs/2309.02816. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02816.ASP
public import Papers.arxiv_2309_02816.GeneralDAG
public import Papers.arxiv_2309_02816.Layered
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-degenerate joint-hypothesis witnesses for `arXiv:2309.02816`

This module constructs concrete, non-degenerate, intended-domain instances witnessing joint
satisfiability and exact optimality of every headline theorem:

1. **Layered multidigraph witness (`layeredWitnessGraph`)**: 4 vertices, 5 arcs (with parallel arcs
   and strictly positive interval deviations `delta > 0`), verifying `Rob Rec SP` = `Rec SP`, the
   `k = 0` reduction (`opt = 8`), and Theorem 1 (`solveRecSPLayered` achieves exact optimal value
   `6 < 8` with nontrivial recovery `X* ≠ Y*` at `k = 1`).
2. **Non-layered general DAG witness (`dagWitnessGraph`)**: 4 vertices, 6 arcs (with parallel arcs,
   a shortcut arc proving `¬ ∃ layer, IsLayered layer`, and a negative arc cost `C 1 = -2`),
   verifying Theorem 2 (`solveRecSPDAG` achieves exact optimal value `2` with nontrivial recovery
   from a 3-arc path to a 1-arc shortcut at `k = 1`).
3. **Composite ASP multidigraph witness (`aspWitnessTree`)**: a 5-arc series-parallel decomposition
   tree `series (parallel leaf (series leaf leaf)) (parallel leaf leaf)` with a negative nominal
   cost and strictly positive deviations, verifying `ASPTree.isAcyclic`, Algorithms 1 & 2, and
   Theorem 3 (`solveRecSPASP` achieves exact optimal value `13` at `k = 1` with nontrivial
   first-stage path choice and nontrivial recovery).
-/

public section

namespace Papers.arxiv_2309_02816

/-! ### Witness 1: Layered multidigraph with parallel arcs (Section 2 & Theorem 1) -/

/-- A 4-vertex, 5-arc layered multidigraph with parallel arcs `0, 1 : 0 → 1`. -/
def layeredWitnessGraph : Multidigraph (Fin 4) (Fin 5) where
  src := ![0, 0, 0, 1, 2]
  tgt := ![1, 1, 2, 3, 3]

/-- Layer assignment `![0, 1, 1, 2]` on `layeredWitnessGraph`. -/
def layeredWitnessLayer : Fin 4 → ℕ := ![0, 1, 1, 2]

/-- Outgoing adjacency lists for `layeredWitnessGraph`. -/
def layeredWitnessOutAdj : Fin 4 → List (Fin 5)
  | 0 => [0, 1, 2]
  | 1 => [3]
  | 2 => [4]
  | 3 => []

/-- First-stage arc costs `C` on `layeredWitnessGraph`. -/
def layeredWitnessC : Fin 5 → ℝ := ![1, 3, 5, 1, 1]

/-- Nominal second-stage arc costs `cHat` on `layeredWitnessGraph`. -/
def layeredWitnessCHat : Fin 5 → ℝ := ![4, 1, 1, 1, 1]

/-- Strictly positive second-stage deviations `delta` on `layeredWitnessGraph`. -/
def layeredWitnessDelta : Fin 5 → ℝ := ![6, 1, 1, 1, 2]

theorem layeredWitness_isAdjRep :
    IsAdjRep layeredWitnessGraph [0, 1, 2, 3] layeredWitnessOutAdj := by
  refine ⟨by decide, fun v => by fin_cases v <;> decide,
    fun u => by fin_cases u <;> decide, fun u e => by fin_cases u <;> fin_cases e <;> decide⟩

theorem layeredWitness_isLayered : layeredWitnessGraph.IsLayered layeredWitnessLayer := by
  rw [Multidigraph.isLayered_iff]
  intro e
  fin_cases e <;> rfl

theorem layeredWitness_parallel_arcs :
    layeredWitnessGraph.src 0 = layeredWitnessGraph.src 1 ∧
    layeredWitnessGraph.tgt 0 = layeredWitnessGraph.tgt 1 ∧
    (0 : Fin 5) ≠ 1 := by
  decide

theorem layeredWitness_delta_pos : ∀ e : Fin 5, 0 < layeredWitnessDelta e := by
  intro e
  fin_cases e <;> simp [layeredWitnessDelta]

private theorem layeredWitness_dipath_iff (q : List (Fin 5)) :
    layeredWitnessGraph.IsDipath 0 3 q ↔ q = [0, 3] ∨ q = [1, 3] ∨ q = [2, 4] := by
  constructor
  · intro hq
    cases q with
    | nil => exact absurd (hq.2.2.2.1 rfl) (by decide)
    | cons e₁ rest =>
      have hs₁ : layeredWitnessGraph.src e₁ = 0 := hq.2.2.1 e₁ rfl
      cases rest with
      | nil =>
        have ht₁ : layeredWitnessGraph.tgt e₁ = 3 := hq.2.2.2.2 e₁ rfl
        fin_cases e₁ <;> simp [layeredWitnessGraph] at hs₁ ht₁
      | cons e₂ tail =>
        have hch := (List.isChain_cons_cons.mp hq.1).1
        cases tail with
        | nil =>
          have ht₂ : layeredWitnessGraph.tgt e₂ = 3 := hq.2.2.2.2 e₂ rfl
          fin_cases e₁ <;> fin_cases e₂ <;> simp [layeredWitnessGraph] at hs₁ hch ht₂ ⊢
        | cons e₃ _ =>
          have hch₂ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hq.1).2).1
          fin_cases e₁ <;> fin_cases e₂ <;> fin_cases e₃ <;>
            simp [layeredWitnessGraph] at hs₁ hch hch₂
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Joint non-vacuity and exact optimality of Theorem 1 (`solveRecSPLayered` &
`theorem_layered_robRecSP`) on `layeredWitnessGraph` at `k = 1`, witnessing nontrivial recovery
`X* = [0, 3] ≠ [1, 3] = Y*` with exact optimal value `6 < 8`. -/
theorem layeredWitness_theorem1 :
    let res := solveRecSPLayered layeredWitnessGraph [0, 1, 2, 3] layeredWitnessOutAdj
      layeredWitnessLayer layeredWitnessC
      (Multidigraph.upperScenario layeredWitnessCHat layeredWitnessDelta) 0 3 1
    layeredWitnessGraph.IsMinRobRecSPCost layeredWitnessC layeredWitnessCHat layeredWitnessDelta
      0 3 1 ((6 : ℝ) : WithTop ℝ) ∧
    res.ret = ((6 : ℝ) : WithTop ℝ) ∧
    layeredWitnessGraph.IsDipath 0 3 [0, 3] ∧
    layeredWitnessGraph.InNeighborhood 0 3 [0, 3] 1 [1, 3] ∧
    ([0, 3] : List (Fin 5)) ≠ [1, 3] ∧
    Multidigraph.recoveryDiff ([0, 3] : List (Fin 5)) [1, 3] = 1 := by
  have hdelta : ∀ e, 0 ≤ layeredWitnessDelta e := fun e => le_of_lt (layeredWitness_delta_pos e)
  have hdp0 : layeredWitnessGraph.IsDipath 0 3 [0, 3] :=
    (layeredWitness_dipath_iff _).mpr (Or.inl rfl)
  have hdp1 : layeredWitnessGraph.IsDipath 0 3 [1, 3] :=
    (layeredWitness_dipath_iff _).mpr (Or.inr (Or.inl rfl))
  have hdiff : Multidigraph.recoveryDiff ([0, 3] : List (Fin 5)) [1, 3] = 1 := by
    rw [Multidigraph.recoveryDiff_eq_card_filter _ hdp1.nodup]
    decide
  have hnb : layeredWitnessGraph.InNeighborhood 0 3 [0, 3] 1 [1, 3] :=
    (layeredWitnessGraph.inNeighborhood_iff _ _ _ _ _).mpr ⟨hdp1, by omega⟩
  have hminRec : layeredWitnessGraph.IsMinRecSPCost layeredWitnessC
      (Multidigraph.upperScenario layeredWitnessCHat layeredWitnessDelta) 0 3 1
      ((6 : ℝ) : WithTop ℝ) := by
    rw [layeredWitnessGraph.isMinRecSPCost_iff]
    refine ⟨?_, ?_⟩
    · intro X Y hX hY
      obtain ⟨hYdp, _⟩ := (layeredWitnessGraph.inNeighborhood_iff _ _ _ _ _).mp hY
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      rcases (layeredWitness_dipath_iff X).mp hX with rfl | rfl | rfl <;>
      rcases (layeredWitness_dipath_iff Y).mp hYdp with rfl | rfl | rfl <;>
        simp only [Multidigraph.pathCost_cons, Multidigraph.pathCost_nil,
          Multidigraph.upperScenario_eval, layeredWitnessC, layeredWitnessCHat,
          layeredWitnessDelta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
    · intro w hw
      have hw6 : w = 6 := (WithTop.coe_inj.mp hw).symm
      refine ⟨[0, 3], [1, 3], hdp0, hnb, ?_⟩
      simp only [Multidigraph.pathCost_cons, Multidigraph.pathCost_nil,
        Multidigraph.upperScenario_eval, layeredWitnessC, layeredWitnessCHat, layeredWitnessDelta,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw6]
      norm_num
  have hminRob : layeredWitnessGraph.IsMinRobRecSPCost layeredWitnessC layeredWitnessCHat
      layeredWitnessDelta 0 3 1 ((6 : ℝ) : WithTop ℝ) :=
    (layeredWitnessGraph.isMinRobRecSPCost_iff_isMinRecSPCost layeredWitnessC hdelta 0 3 1 _).mpr
      hminRec
  have hth1 := theorem_layered_robRecSP layeredWitness_isAdjRep layeredWitness_isLayered
    layeredWitnessC layeredWitnessCHat hdelta 0 3 1
  have hret_eq :
      (solveRecSPLayered layeredWitnessGraph [0, 1, 2, 3] layeredWitnessOutAdj
        layeredWitnessLayer layeredWitnessC
        (Multidigraph.upperScenario layeredWitnessCHat layeredWitnessDelta) 0 3 1).ret =
      ((6 : ℝ) : WithTop ℝ) :=
    IsMinCost.unique
      ((layeredWitnessGraph.isMinRobRecSPCost_iff_isMinCost _ _ _ 0 3 1 _).mp hth1.1)
      ((layeredWitnessGraph.isMinRobRecSPCost_iff_isMinCost _ _ _ 0 3 1 _).mp hminRob)
  exact ⟨hminRob, hret_eq, hdp0, hnb, by decide, hdiff⟩

/-- Joint non-vacuity of the `k = 0` reduction (`isMinRobRecSPCost_zero_iff_isMinSPCost`):
without recovery (`k = 0`), the optimal value on `layeredWitnessGraph` strictly increases from
`6` to `8`. -/
theorem layeredWitness_zero_recovery :
    layeredWitnessGraph.IsMinRobRecSPCost layeredWitnessC layeredWitnessCHat layeredWitnessDelta
      0 3 0 ((8 : ℝ) : WithTop ℝ) := by
  have hdelta : ∀ e, 0 ≤ layeredWitnessDelta e := fun e => le_of_lt (layeredWitness_delta_pos e)
  rw [layeredWitnessGraph.isMinRobRecSPCost_zero_iff_isMinSPCost layeredWitnessC hdelta 0 3 _]
  rw [layeredWitnessGraph.isMinSPCost_iff]
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [WithTop.coe_le_coe]
    rcases (layeredWitness_dipath_iff p).mp hp with rfl | rfl | rfl <;>
      simp only [Multidigraph.pathCost_cons, Multidigraph.pathCost_nil, layeredWitnessC,
        layeredWitnessCHat, layeredWitnessDelta, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      norm_num
  · intro w hw
    have hw8 : w = 8 := (WithTop.coe_inj.mp hw).symm
    refine ⟨[1, 3], (layeredWitness_dipath_iff _).mpr (Or.inr (Or.inl rfl)), ?_⟩
    simp only [Multidigraph.pathCost_cons, Multidigraph.pathCost_nil, layeredWitnessC,
      layeredWitnessCHat, layeredWitnessDelta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hw8]
    norm_num

/-- Explicit `LayeredRecSPInput ℝ` bundle witnessing non-vacuity of `theorem_layered_recSP_isBigO`.
-/
def layeredWitnessInput : LayeredRecSPInput ℝ where
  numVertices := 4
  numArcs := 5
  graph := layeredWitnessGraph
  vs := [0, 1, 2, 3]
  outAdj := layeredWitnessOutAdj
  isAdjRep := layeredWitness_isAdjRep
  layer := layeredWitnessLayer
  isLayered := layeredWitness_isLayered
  costC := layeredWitnessC
  costCBar := Multidigraph.upperScenario layeredWitnessCHat layeredWitnessDelta
  srcNode := 0
  tgtNode := 3
  k := 1

/-! ### Witness 2: Non-layered general DAG with negative arc cost (Theorem 2) -/

/-- A 4-vertex, 6-arc acyclic multidigraph with parallel arcs (`4, 5 : 0 → 2`) and a direct
shortcut (`3 : 0 → 3`), hence strictly outside the layered class. -/
def dagWitnessGraph : Multidigraph (Fin 4) (Fin 6) where
  src := ![0, 1, 2, 0, 0, 0]
  tgt := ![1, 2, 3, 3, 2, 2]

/-- Outgoing adjacency lists for `dagWitnessGraph`. -/
def dagWitnessOutAdj : Fin 4 → List (Fin 6)
  | 0 => [0, 3, 4, 5]
  | 1 => [1]
  | 2 => [2]
  | 3 => []

/-- First-stage arc costs `C` on `dagWitnessGraph` (including negative cost `C 1 = -2`). -/
def dagWitnessC : Fin 6 → ℝ := ![1, -2, 2, 10, 4, 5]

/-- Nominal second-stage arc costs `cHat` on `dagWitnessGraph`. -/
def dagWitnessCHat : Fin 6 → ℝ := ![8, 4, 1, 0, 2, 1]

/-- Strictly positive second-stage deviations `delta` on `dagWitnessGraph`. -/
def dagWitnessDelta : Fin 6 → ℝ := ![2, 1, 1, 1, 1, 1]

theorem dagWitness_isAdjRep :
    IsAdjRep dagWitnessGraph [0, 1, 2, 3] dagWitnessOutAdj := by
  refine ⟨by decide, fun v => by fin_cases v <;> decide,
    fun u => by fin_cases u <;> decide, fun u e => by fin_cases u <;> fin_cases e <;> decide⟩

theorem dagWitness_isAcyclic : dagWitnessGraph.IsAcyclic := by
  rw [dagWitnessGraph.isAcyclic_iff]
  refine Relation.acyclic_of_rank (f := fun v : Fin 4 => v.1) fun u v huv => ?_
  obtain ⟨e, rfl, rfl⟩ := (dagWitnessGraph.toDigraph_adj).mp huv
  fin_cases e <;> decide

/-- `dagWitnessGraph` is genuinely non-layered (paths `0 → 1 → 2 → 3` and `0 → 3` have different
lengths `3 ≠ 1`). -/
theorem dagWitness_not_layered : ¬ ∃ layer : Fin 4 → ℕ, dagWitnessGraph.IsLayered layer := by
  rintro ⟨layer, hL⟩
  rw [Multidigraph.isLayered_iff] at hL
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have h3 := hL 3
  simp [dagWitnessGraph] at h0 h1 h2 h3
  omega

theorem dagWitness_delta_pos : ∀ e : Fin 6, 0 < dagWitnessDelta e := by
  intro e
  fin_cases e <;> simp [dagWitnessDelta]

private theorem dagWitness_dipath_iff (q : List (Fin 6)) :
    dagWitnessGraph.IsDipath 0 3 q ↔
      q = [0, 1, 2] ∨ q = [3] ∨ q = [4, 2] ∨ q = [5, 2] := by
  constructor
  · intro hq
    cases q with
    | nil => exact absurd (hq.2.2.2.1 rfl) (by decide)
    | cons e₁ rest =>
      have hs₁ : dagWitnessGraph.src e₁ = 0 := hq.2.2.1 e₁ rfl
      cases rest with
      | nil =>
        have ht₁ : dagWitnessGraph.tgt e₁ = 3 := hq.2.2.2.2 e₁ rfl
        fin_cases e₁ <;> simp [dagWitnessGraph] at hs₁ ht₁ ⊢
      | cons e₂ tail =>
        have hch₁ := (List.isChain_cons_cons.mp hq.1).1
        cases tail with
        | nil =>
          have ht₂ : dagWitnessGraph.tgt e₂ = 3 := hq.2.2.2.2 e₂ rfl
          fin_cases e₁ <;> fin_cases e₂ <;> simp [dagWitnessGraph] at hs₁ hch₁ ht₂ ⊢
        | cons e₃ tail₂ =>
          have hch₂ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hq.1).2).1
          cases tail₂ with
          | nil =>
            have ht₃ : dagWitnessGraph.tgt e₃ = 3 := hq.2.2.2.2 e₃ rfl
            fin_cases e₁ <;> fin_cases e₂ <;> fin_cases e₃ <;>
              simp [dagWitnessGraph] at hs₁ hch₁ hch₂ ht₃ ⊢
          | cons e₄ _ =>
            have hch₃ := (List.isChain_cons_cons.mp
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hq.1).2).2).1
            fin_cases e₁ <;> fin_cases e₂ <;> fin_cases e₃ <;> fin_cases e₄ <;>
              simp [dagWitnessGraph] at hs₁ hch₁ hch₂ hch₃
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Joint non-vacuity and exact optimality of Theorem 2 (`solveRecSPDAG` & `theorem_dag_robRecSP`)
on the non-layered negative-cost DAG `dagWitnessGraph` at `k = 1`, with exact optimal value `2`
attained by `X* = [0, 1, 2]` (cost `1`) and shortcut recovery `Y* = [3]` (cost `1`). -/
theorem dagWitness_theorem2 :
    let res := solveRecSPDAG dagWitnessGraph [0, 1, 2, 3] dagWitnessOutAdj
      dagWitnessC (Multidigraph.upperScenario dagWitnessCHat dagWitnessDelta) 0 3 1
    dagWitnessGraph.IsMinRobRecSPCost dagWitnessC dagWitnessCHat dagWitnessDelta
      0 3 1 ((2 : ℝ) : WithTop ℝ) ∧
    res.ret = ((2 : ℝ) : WithTop ℝ) ∧
    dagWitnessGraph.IsDipath 0 3 [0, 1, 2] ∧
    dagWitnessGraph.InNeighborhood 0 3 [0, 1, 2] 1 [3] ∧
    Multidigraph.recoveryDiff ([0, 1, 2] : List (Fin 6)) [3] = 1 := by
  have hdelta : ∀ e, 0 ≤ dagWitnessDelta e := fun e => le_of_lt (dagWitness_delta_pos e)
  have hdpX : dagWitnessGraph.IsDipath 0 3 [0, 1, 2] :=
    (dagWitness_dipath_iff _).mpr (Or.inl rfl)
  have hdpY : dagWitnessGraph.IsDipath 0 3 [3] :=
    (dagWitness_dipath_iff _).mpr (Or.inr (Or.inl rfl))
  have hdiff : Multidigraph.recoveryDiff ([0, 1, 2] : List (Fin 6)) [3] = 1 := by
    rw [Multidigraph.recoveryDiff_eq_card_filter _ hdpY.nodup]
    decide
  have hnb : dagWitnessGraph.InNeighborhood 0 3 [0, 1, 2] 1 [3] :=
    (dagWitnessGraph.inNeighborhood_iff _ _ _ _ _).mpr ⟨hdpY, by omega⟩
  have hminRec : dagWitnessGraph.IsMinRecSPCost dagWitnessC
      (Multidigraph.upperScenario dagWitnessCHat dagWitnessDelta) 0 3 1
      ((2 : ℝ) : WithTop ℝ) := by
    rw [dagWitnessGraph.isMinRecSPCost_iff]
    refine ⟨?_, ?_⟩
    · intro X Y hX hY
      obtain ⟨hYdp, _⟩ := (dagWitnessGraph.inNeighborhood_iff _ _ _ _ _).mp hY
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      rcases (dagWitness_dipath_iff X).mp hX with rfl | rfl | rfl | rfl <;>
      rcases (dagWitness_dipath_iff Y).mp hYdp with rfl | rfl | rfl | rfl <;>
        simp only [Multidigraph.pathCost_cons, Multidigraph.pathCost_nil,
          Multidigraph.upperScenario_eval, dagWitnessC, dagWitnessCHat, dagWitnessDelta,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
    · intro w hw
      have hw2 : w = 2 := (WithTop.coe_inj.mp hw).symm
      refine ⟨[0, 1, 2], [3], hdpX, hnb, ?_⟩
      simp only [Multidigraph.pathCost_cons, Multidigraph.pathCost_nil,
        Multidigraph.upperScenario_eval, dagWitnessC, dagWitnessCHat, dagWitnessDelta,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw2]
      norm_num
  have hminRob : dagWitnessGraph.IsMinRobRecSPCost dagWitnessC dagWitnessCHat
      dagWitnessDelta 0 3 1 ((2 : ℝ) : WithTop ℝ) :=
    (dagWitnessGraph.isMinRobRecSPCost_iff_isMinRecSPCost dagWitnessC hdelta 0 3 1 _).mpr hminRec
  have hth2 := theorem_dag_robRecSP dagWitness_isAdjRep dagWitness_isAcyclic
    dagWitnessC dagWitnessCHat hdelta 0 3 1
  have hret_eq :
      (solveRecSPDAG dagWitnessGraph [0, 1, 2, 3] dagWitnessOutAdj
        dagWitnessC (Multidigraph.upperScenario dagWitnessCHat dagWitnessDelta) 0 3 1).ret =
      ((2 : ℝ) : WithTop ℝ) :=
    IsMinCost.unique
      ((dagWitnessGraph.isMinRobRecSPCost_iff_isMinCost _ _ _ 0 3 1 _).mp hth2.1)
      ((dagWitnessGraph.isMinRobRecSPCost_iff_isMinCost _ _ _ 0 3 1 _).mp hminRob)
  exact ⟨hminRob, hret_eq, hdpX, hnb, hdiff⟩

/-- Explicit `DAGRecSPInput ℝ` bundle witnessing non-vacuity of `theorem_dag_recSP_isBigO`. -/
def dagWitnessInput : DAGRecSPInput ℝ where
  numVertices := 4
  numArcs := 6
  graph := dagWitnessGraph
  vs := [0, 1, 2, 3]
  outAdj := dagWitnessOutAdj
  isAdjRep := dagWitness_isAdjRep
  isAcyclic := dagWitness_isAcyclic
  costC := dagWitnessC
  costCBar := Multidigraph.upperScenario dagWitnessCHat dagWitnessDelta
  srcNode := 0
  tgtNode := 3
  k := 1

/-! ### Witness 3: Composite 5-arc ASP multidigraph (Algorithms 1 & 2, Theorem 3) -/

/-- A 5-arc composite ASP decomposition tree exercising `leaf`, `parallel`, `series`, nested
`series`-inside-`parallel`, and `parallel`-inside-`series`. -/
abbrev aspWitnessTree : ASPTree :=
  .series (.parallel .leaf (.series .leaf .leaf)) (.parallel .leaf .leaf)

/-- Arc `0` (direct left branch) of `aspWitnessTree`. -/
abbrev aspA0 : aspWitnessTree.Arc := Sum.inl (Sum.inl ())

/-- Arc `1` (first arc of left series branch) of `aspWitnessTree`. -/
abbrev aspA1 : aspWitnessTree.Arc := Sum.inl (Sum.inr (Sum.inl ()))

/-- Arc `2` (second arc of left series branch) of `aspWitnessTree`. -/
abbrev aspA2 : aspWitnessTree.Arc := Sum.inl (Sum.inr (Sum.inr ()))

/-- Arc `3` (upper right branch) of `aspWitnessTree`. -/
abbrev aspA3 : aspWitnessTree.Arc := Sum.inr (Sum.inl ())

/-- Arc `4` (lower right branch) of `aspWitnessTree`. -/
abbrev aspA4 : aspWitnessTree.Arc := Sum.inr (Sum.inr ())

/-- First-stage arc costs `C` on `aspWitnessTree`. -/
noncomputable def aspWitnessC : aspWitnessTree.Arc → ℝ
  | Sum.inl (Sum.inl ()) => 1
  | Sum.inl (Sum.inr (Sum.inl ())) => 4
  | Sum.inl (Sum.inr (Sum.inr ())) => 3
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr ()) => 5

/-- Nominal second-stage arc costs `cHat` on `aspWitnessTree` (including negative `-1`). -/
noncomputable def aspWitnessCHat : aspWitnessTree.Arc → ℝ
  | Sum.inl (Sum.inl ()) => 8
  | Sum.inl (Sum.inr (Sum.inl ())) => -1
  | Sum.inl (Sum.inr (Sum.inr ())) => 1
  | Sum.inr (Sum.inl ()) => 7
  | Sum.inr (Sum.inr ()) => 1

/-- Strictly positive second-stage deviations `delta` on `aspWitnessTree`. -/
noncomputable def aspWitnessDelta : aspWitnessTree.Arc → ℝ
  | Sum.inl (Sum.inl ()) => 2
  | Sum.inl (Sum.inr (Sum.inl ())) => 2
  | Sum.inl (Sum.inr (Sum.inr ())) => 1
  | Sum.inr (Sum.inl ()) => 3
  | Sum.inr (Sum.inr ()) => 1

theorem aspWitness_card_arc : Fintype.card aspWitnessTree.Arc = 5 := by
  rw [ASPTree.card_arc]
  simp [aspWitnessTree, ASPTree.numArcs_series, ASPTree.numArcs_parallel, ASPTree.numArcs_leaf]

theorem aspWitness_delta_pos : ∀ e : aspWitnessTree.Arc, 0 < aspWitnessDelta e := by
  intro e
  rcases e with (⟨⟩ | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩) <;> simp [aspWitnessDelta]

private theorem aspWitness_dipath_iff (p : List aspWitnessTree.Arc) :
    aspWitnessTree.toMultidigraph.IsDipath aspWitnessTree.source aspWitnessTree.sink p ↔
      p = [aspA0, aspA3] ∨ p = [aspA0, aspA4] ∨
      p = [aspA1, aspA2, aspA3] ∨ p = [aspA1, aspA2, aspA4] := by
  change (ASPTree.series (ASPTree.parallel .leaf (.series .leaf .leaf))
      (.parallel .leaf .leaf)).toMultidigraph.IsDipath
    (ASPTree.series (ASPTree.parallel .leaf (.series .leaf .leaf)) (.parallel .leaf .leaf)).source
    (ASPTree.series (ASPTree.parallel .leaf (.series .leaf .leaf)) (.parallel .leaf .leaf)).sink
    p ↔ _
  rw [ASPTree.isDipath_series_iff]
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, rfl⟩
    have h1 : p₁ = [Sum.inl ()] ∨ p₁ = [Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ())] := by
      rcases (ASPTree.isDipath_parallel_iff _ _ p₁).mp hp₁ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · left; rw [(ASPTree.isDipath_leaf_iff q).mp hq]; rfl
      · right
        obtain ⟨q₁, q₂, hq₁, hq₂, rfl⟩ := (ASPTree.isDipath_series_iff _ _ q).mp hq
        rw [(ASPTree.isDipath_leaf_iff q₁).mp hq₁, (ASPTree.isDipath_leaf_iff q₂).mp hq₂]
        rfl
    have h2 : p₂ = [Sum.inl ()] ∨ p₂ = [Sum.inr ()] := by
      rcases (ASPTree.isDipath_parallel_iff _ _ p₂).mp hp₂ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · left; rw [(ASPTree.isDipath_leaf_iff q).mp hq]; rfl
      · right; rw [(ASPTree.isDipath_leaf_iff q).mp hq]; rfl
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [aspA0, aspA1, aspA2, aspA3, aspA4]
  · have hl0 : (ASPTree.parallel .leaf (.series .leaf .leaf)).toMultidigraph.IsDipath
        (ASPTree.parallel .leaf (.series .leaf .leaf)).source
        (ASPTree.parallel .leaf (.series .leaf .leaf)).sink [Sum.inl ()] :=
      (ASPTree.isDipath_parallel_iff _ _ _).mpr
        (Or.inl ⟨[()], (ASPTree.isDipath_leaf_iff _).mpr rfl, rfl⟩)
    have hl1 : (ASPTree.parallel .leaf (.series .leaf .leaf)).toMultidigraph.IsDipath
        (ASPTree.parallel .leaf (.series .leaf .leaf)).source
        (ASPTree.parallel .leaf (.series .leaf .leaf)).sink
        [Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ())] :=
      (ASPTree.isDipath_parallel_iff _ _ _).mpr
        (Or.inr ⟨[Sum.inl (), Sum.inr ()],
          (ASPTree.isDipath_series_iff _ _ _).mpr
            ⟨[()], [()], (ASPTree.isDipath_leaf_iff _).mpr rfl,
              (ASPTree.isDipath_leaf_iff _).mpr rfl, rfl⟩, rfl⟩)
    have hr0 : (ASPTree.parallel .leaf .leaf).toMultidigraph.IsDipath
        (ASPTree.parallel .leaf .leaf).source (ASPTree.parallel .leaf .leaf).sink [Sum.inl ()] :=
      (ASPTree.isDipath_parallel_iff _ _ _).mpr
        (Or.inl ⟨[()], (ASPTree.isDipath_leaf_iff _).mpr rfl, rfl⟩)
    have hr1 : (ASPTree.parallel .leaf .leaf).toMultidigraph.IsDipath
        (ASPTree.parallel .leaf .leaf).source (ASPTree.parallel .leaf .leaf).sink [Sum.inr ()] :=
      (ASPTree.isDipath_parallel_iff _ _ _).mpr
        (Or.inr ⟨[()], (ASPTree.isDipath_leaf_iff _).mpr rfl, rfl⟩)
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[Sum.inl ()], [Sum.inl ()], hl0, hr0, rfl⟩
    · exact ⟨[Sum.inl ()], [Sum.inr ()], hl0, hr1, rfl⟩
    · exact ⟨[Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ())], [Sum.inl ()], hl1, hr0, rfl⟩
    · exact ⟨[Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ())], [Sum.inr ()], hl1, hr1, rfl⟩

/-- Joint non-vacuity and exact optimality of Theorem 3 (`solveRecSPASP` & `theorem_asp_robRecSP`)
on the 5-arc composite ASP multidigraph `aspWitnessTree` at `k = 1`, witnessing exact optimal value
`13` attained by non-greedy first-stage path `X* = [a1, a2, a3]` and recovery `Y* = [a1, a2, a4]`.
-/
theorem aspWitness_theorem3 :
    let res := ASPTree.solveRecSPASP aspWitnessTree aspWitnessC
      (Multidigraph.upperScenario aspWitnessCHat aspWitnessDelta) 1
    aspWitnessTree.toMultidigraph.IsMinRobRecSPCost aspWitnessC aspWitnessCHat aspWitnessDelta
      aspWitnessTree.source aspWitnessTree.sink 1 ((13 : ℝ) : WithTop ℝ) ∧
    res.ret = ((13 : ℝ) : WithTop ℝ) ∧
    aspWitnessTree.toMultidigraph.IsAcyclic ∧
    aspWitnessTree.toMultidigraph.IsDipath aspWitnessTree.source aspWitnessTree.sink
      [aspA1, aspA2, aspA3] ∧
    aspWitnessTree.toMultidigraph.InNeighborhood aspWitnessTree.source aspWitnessTree.sink
      [aspA1, aspA2, aspA3] 1 [aspA1, aspA2, aspA4] ∧
    Multidigraph.recoveryDiff [aspA1, aspA2, aspA3] [aspA1, aspA2, aspA4] = 1 := by
  have hdelta : ∀ e, 0 ≤ aspWitnessDelta e := fun e => le_of_lt (aspWitness_delta_pos e)
  have hdpX : aspWitnessTree.toMultidigraph.IsDipath aspWitnessTree.source aspWitnessTree.sink
      [aspA1, aspA2, aspA3] := (aspWitness_dipath_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hdpY : aspWitnessTree.toMultidigraph.IsDipath aspWitnessTree.source aspWitnessTree.sink
      [aspA1, aspA2, aspA4] := (aspWitness_dipath_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hdiff : Multidigraph.recoveryDiff [aspA1, aspA2, aspA3] [aspA1, aspA2, aspA4] = 1 := by
    rw [Multidigraph.recoveryDiff_eq_card_filter _ hdpY.nodup]
    decide
  have hnb : aspWitnessTree.toMultidigraph.InNeighborhood aspWitnessTree.source aspWitnessTree.sink
      [aspA1, aspA2, aspA3] 1 [aspA1, aspA2, aspA4] :=
    (aspWitnessTree.toMultidigraph.inNeighborhood_iff _ _ _ _ _).mpr ⟨hdpY, by omega⟩
  have hminRec : aspWitnessTree.toMultidigraph.IsMinRecSPCost aspWitnessC
      (Multidigraph.upperScenario aspWitnessCHat aspWitnessDelta)
      aspWitnessTree.source aspWitnessTree.sink 1 ((13 : ℝ) : WithTop ℝ) := by
    rw [aspWitnessTree.toMultidigraph.isMinRecSPCost_iff]
    refine ⟨?_, ?_⟩
    · intro X Y hX hY
      obtain ⟨hYdp, hYdiff⟩ :=
        (aspWitnessTree.toMultidigraph.inNeighborhood_iff _ _ _ _ _).mp hY
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      rcases (aspWitness_dipath_iff X).mp hX with rfl | rfl | rfl | rfl <;>
      rcases (aspWitness_dipath_iff Y).mp hYdp with rfl | rfl | rfl | rfl
      all_goals
        first
        | (simp only [Multidigraph.pathCost_cons, Multidigraph.pathCost_nil,
            Multidigraph.upperScenario_eval, aspWitnessC, aspWitnessCHat, aspWitnessDelta,
            aspA0, aspA1, aspA2, aspA3, aspA4]; norm_num; done)
        | (exfalso; rw [Multidigraph.recoveryDiff_eq_card_filter _ hYdp.nodup] at hYdiff;
            exact absurd hYdiff (by decide))
    · intro w hw
      have hw13 : w = 13 := (WithTop.coe_inj.mp hw).symm
      refine ⟨[aspA1, aspA2, aspA3], [aspA1, aspA2, aspA4], hdpX, hnb, ?_⟩
      simp only [Multidigraph.pathCost_cons, Multidigraph.pathCost_nil,
        Multidigraph.upperScenario_eval, aspWitnessC, aspWitnessCHat, aspWitnessDelta,
        aspA1, aspA2, aspA3, aspA4, hw13]
      norm_num
  have hminRob : aspWitnessTree.toMultidigraph.IsMinRobRecSPCost aspWitnessC aspWitnessCHat
      aspWitnessDelta aspWitnessTree.source aspWitnessTree.sink 1 ((13 : ℝ) : WithTop ℝ) :=
    (aspWitnessTree.toMultidigraph.isMinRobRecSPCost_iff_isMinRecSPCost aspWitnessC hdelta
      aspWitnessTree.source aspWitnessTree.sink 1 _).mpr hminRec
  have hth3 := ASPTree.theorem_asp_robRecSP aspWitnessTree aspWitnessC aspWitnessCHat hdelta 1
  have hret_eq :
      (ASPTree.solveRecSPASP aspWitnessTree aspWitnessC
        (Multidigraph.upperScenario aspWitnessCHat aspWitnessDelta) 1).ret =
      ((13 : ℝ) : WithTop ℝ) :=
    IsMinCost.unique
      ((aspWitnessTree.toMultidigraph.isMinRecSPCost_iff_isMinCost _ _
        aspWitnessTree.source aspWitnessTree.sink 1 _).mp
        ((aspWitnessTree.toMultidigraph.isMinRobRecSPCost_iff_isMinRecSPCost aspWitnessC hdelta
          aspWitnessTree.source aspWitnessTree.sink 1 _).mp hth3.1))
      ((aspWitnessTree.toMultidigraph.isMinRecSPCost_iff_isMinCost _ _
        aspWitnessTree.source aspWitnessTree.sink 1 _).mp hminRec)
  exact ⟨hminRob, hret_eq, aspWitnessTree.isAcyclic, hdpX, hnb, hdiff⟩

/-- Explicit `ASPRecSPInput ℝ` bundle witnessing non-vacuity of `theorem_asp_recSP_isBigO`. -/
noncomputable def aspWitnessInput : ASPTree.ASPRecSPInput ℝ where
  tree := aspWitnessTree
  costC := aspWitnessC
  costCBar := Multidigraph.upperScenario aspWitnessCHat aspWitnessDelta
  k := 1

end Papers.arxiv_2309_02816
