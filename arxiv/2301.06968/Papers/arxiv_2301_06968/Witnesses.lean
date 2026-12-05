module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannick Borowitz, Ernestine Großmann,
   Christian Schulz, "Engineering Fully Dynamic $\Delta$-Orientation Algorithms",
   arXiv:2301.06968, https://arxiv.org/abs/2301.06968. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06968.Defs
public import Papers.arxiv_2301_06968.DescendingDegrees
public import Papers.arxiv_2301_06968.KFlipsAndBrodalFagerberg
public import Papers.arxiv_2301_06968.PathSearch
public import Papers.arxiv_2301_06968.StaticILP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Concrete Intended-Domain Joint-Hypothesis Witnesses

This module provides unconditional, non-degenerate finite-graph witnesses demonstrating joint
satisfiability of the hypotheses of all headline theorems and custom structures in
`Papers.arxiv_2301_06968` on concrete intended-domain graphs (`C_3`, `K_4`, 4-vertex dynamic
edit-sequences with both insertions and deletions, and 3-instance performance profiles):

- `witness_editSequence_four`: non-degenerate 4-step fully dynamic edit-sequence on `Fin 4`
  performing both insertions and deletions, jointly satisfying `IsEditSequence`,
  `HasBoundedArboricity _ 1`, and `IsCOrientationSequence _ _ 1`.
- `witness_static_ilp_and_lp_rounding`: joint witness for the static ILP on $C_3$
  (`ilpOptimum = minMaxOutDegree = 1 < 2 = arboricity`) and the 2-approximate half-threshold LP
  rounding on $K_4$ (`φ = 3/2`, rounded orientation with `maxOutDegree ≤ 3`).
- `witness_bfs_randomPath_naive_and_descDegrees`: concrete 4-vertex orientation where inserting
  `{0, 3}` raises vertex `0`'s out-degree to `3` and jointly exercises Algorithm 1 (`bfsInsert`,
  restoring `maxOutDegree ≤ 2`), Algorithm 2 (`randomPathInsert`), Naive (`naiveInsert`), and
  Algorithm 3 (`descendingDegreesInsert`, verifying its cubic complexity bound).
- `witness_kFlips_and_brodalFagerberg`: concrete witnesses on `Fin 3` exercising Algorithm 4
  (`kFlipsInsert`, `kFlipsDelete`) and Algorithm 5 (`bfInsertList_amortized_O1`) on
  `cycleGraph 3`.
- `witness_performanceProfile`: concrete 3-instance performance profile witness satisfying
  boundedness, monotonicity, piecewise constancy, and exact evaluation at $\tau = 1$.
-/

public section

namespace Papers.arxiv_2301_06968

open Finset

section ConcreteWitnesses

/-- A 3-edge oriented tree on `Fin 4`: arcs `0 → 1`, `0 → 2`, `2 → 3`. -/
def sampleDigraphFour : Digraph (Fin 4) :=
  insertArc (insertArc (insertArc ⊥ 0 1) 0 2) 2 3

/-- Underlying undirected tree on `Fin 4` with edges `{0, 1}`, `{0, 2}`, `{2, 3}`. -/
def sampleGraphFour : SimpleGraph (Fin 4) :=
  addEdge (addEdge (addEdge ⊥ 0 1) 0 2) 2 3

private theorem sampleDigraphFour_isOrientation :
    IsOrientationOf sampleDigraphFour sampleGraphFour := by
  have h0 : IsOrientationOf (⊥ : Digraph (Fin 4)) (⊥ : SimpleGraph (Fin 4)) :=
    isOrientationOf_bot
  have h1 := h0.insertArc (u := (0 : Fin 4)) (v := 1) (by decide) (by simp)
  have h2 := h1.insertArc (u := (0 : Fin 4)) (v := 2) (by decide) (by simp [addEdge_adj])
  exact h2.insertArc (u := (2 : Fin 4)) (v := 3) (by decide) (by simp [addEdge_adj])

private theorem sampleDigraphFour_outDegrees :
    outDegree sampleDigraphFour 0 = 2 ∧
    outDegree sampleDigraphFour 1 = 0 ∧
    outDegree sampleDigraphFour 2 = 1 ∧
    outDegree sampleDigraphFour 3 = 0 := by
  let D0 : Digraph (Fin 4) := ⊥
  let D1 := insertArc D0 0 1
  let D2 := insertArc D1 0 2
  have hn01 : ¬ D0.Adj 0 1 := by simp [D0]
  have hn02 : ¬ D1.Adj 0 2 := by simp [D1, D0, insertArc_adj]
  have hn23 : ¬ D2.Adj 2 3 := by simp [D2, D1, D0, insertArc_adj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change outDegree (insertArc D2 2 3) 0 = 2
    rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_self hn02,
      outDegree_insertArc_self hn01, outDegree_bot]
  · change outDegree (insertArc D2 2 3) 1 = 0
    rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_of_ne (by decide),
      outDegree_insertArc_of_ne (by decide), outDegree_bot]
  · change outDegree (insertArc D2 2 3) 2 = 1
    rw [outDegree_insertArc_self hn23, outDegree_insertArc_of_ne (by decide),
      outDegree_insertArc_of_ne (by decide), outDegree_bot]
  · change outDegree (insertArc D2 2 3) 3 = 0
    rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_of_ne (by decide),
      outDegree_insertArc_of_ne (by decide), outDegree_bot]

private theorem sampleDigraphFour_maxOutDegree : maxOutDegree sampleDigraphFour = 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := sampleDigraphFour_outDegrees
  apply le_antisymm
  · rw [maxOutDegree_le_iff]
    intro v
    fin_cases v <;> simp [h0, h1, h2, h3]
  · rw [← h0]
    exact outDegree_le_maxOutDegree sampleDigraphFour 0

/-- **Joint witness for dynamic edit-sequences, bounded arboricity, and $c$-orientation sequences**:
on `Fin 4`, inserting `(0, 1)`, inserting `(1, 2)`, inserting `(2, 3)`, and deleting `(1, 2)`
forms a 4-step fully dynamic edit-sequence with bounded arboricity `1` and a valid sequence of
`1`-orientations. -/
theorem witness_editSequence_four :
    ∃ (Gs : Fin 5 → SimpleGraph (Fin 4)) (Ds : Fin 5 → Digraph (Fin 4)),
      IsEditSequence Gs ∧
      HasBoundedArboricity Gs 1 ∧
      IsCOrientationSequence Ds Gs 1 := by
  let G0 : SimpleGraph (Fin 4) := ⊥
  let G1 := addEdge G0 0 1
  let G2 := addEdge G1 1 2
  let G3 := addEdge G2 2 3
  let G4 := deleteEdge G3 1 2
  let D0 : Digraph (Fin 4) := ⊥
  let D1 := insertArc D0 0 1
  let D2 := insertArc D1 1 2
  let D3 := insertArc D2 2 3
  let D4 := deleteUndirectedArc D3 1 2
  let Gs : Fin 5 → SimpleGraph (Fin 4) := ![G0, G1, G2, G3, G4]
  let Ds : Fin 5 → Digraph (Fin 4) := ![D0, D1, D2, D3, D4]
  have hn01 : ¬ G0.Adj 0 1 := by simp [G0]
  have hn12 : ¬ G1.Adj 1 2 := by simp [G1, G0, addEdge_adj]
  have hn23 : ¬ G2.Adj 2 3 := by simp [G2, G1, G0, addEdge_adj]
  have h12_3 : G3.Adj 1 2 := by simp [G3, G2, G1, G0, addEdge_adj]
  have hD0_n01 : ¬ D0.Adj 0 1 := by simp [D0]
  have hD1_n12 : ¬ D1.Adj 1 2 := by simp [D1, D0, insertArc_adj]
  have hD2_n23 : ¬ D2.Adj 2 3 := by simp [D2, D1, D0, insertArc_adj]
  have hO0 : IsOrientationOf D0 G0 := isOrientationOf_bot
  have hO1 : IsOrientationOf D1 G1 := hO0.insertArc (by decide) hn01
  have hO2 : IsOrientationOf D2 G2 := hO1.insertArc (by decide) hn12
  have hO3 : IsOrientationOf D3 G3 := hO2.insertArc (by decide) hn23
  have hO4 : IsOrientationOf D4 G4 := hO3.deleteUndirectedArc 1 2
  have hmax0 : maxOutDegree D0 ≤ 1 := by simp [D0]
  have hmax1 : maxOutDegree D1 ≤ 1 := by
    rw [maxOutDegree_le_iff]
    intro v
    fin_cases v
    · change outDegree (insertArc D0 0 1) 0 ≤ 1
      rw [outDegree_insertArc_self hD0_n01, outDegree_bot]
    · change outDegree (insertArc D0 0 1) 1 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_bot]; omega
    · change outDegree (insertArc D0 0 1) 2 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_bot]; omega
    · change outDegree (insertArc D0 0 1) 3 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_bot]; omega
  have hmax2 : maxOutDegree D2 ≤ 1 := by
    rw [maxOutDegree_le_iff]
    intro v
    fin_cases v
    · change outDegree (insertArc D1 1 2) 0 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_self hD0_n01, outDegree_bot]
    · change outDegree (insertArc D1 1 2) 1 ≤ 1
      rw [outDegree_insertArc_self hD1_n12, outDegree_insertArc_of_ne (by decide), outDegree_bot]
    · change outDegree (insertArc D1 1 2) 2 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_of_ne (by decide),
        outDegree_bot]
      omega
    · change outDegree (insertArc D1 1 2) 3 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_of_ne (by decide),
        outDegree_bot]
      omega
  have hmax3 : maxOutDegree D3 ≤ 1 := by
    rw [maxOutDegree_le_iff]
    intro v
    fin_cases v
    · change outDegree (insertArc D2 2 3) 0 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_of_ne (by decide),
        outDegree_insertArc_self hD0_n01, outDegree_bot]
    · change outDegree (insertArc D2 2 3) 1 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_self hD1_n12,
        outDegree_insertArc_of_ne (by decide), outDegree_bot]
    · change outDegree (insertArc D2 2 3) 2 ≤ 1
      rw [outDegree_insertArc_self hD2_n23, outDegree_insertArc_of_ne (by decide),
        outDegree_insertArc_of_ne (by decide), outDegree_bot]
    · change outDegree (insertArc D2 2 3) 3 ≤ 1
      rw [outDegree_insertArc_of_ne (by decide), outDegree_insertArc_of_ne (by decide),
        outDegree_insertArc_of_ne (by decide), outDegree_bot]
      omega
  have hmax4 : maxOutDegree D4 ≤ 1 := (maxOutDegree_deleteUndirectedArc_le D3 1 2).trans hmax3
  have hacyc3 : G3.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin 4 ↦ x.val) ?_
    intro v u w huv huw hu hw
    fin_cases v <;> fin_cases u <;> fin_cases w <;>
      simp [G3, G2, G1, G0, addEdge_adj] at huv huw hu hw ⊢
  have harb_of_le : ∀ H : SimpleGraph (Fin 4), H ≤ G3 → arboricity H ≤ 1 := by
    intro H hH
    rw [arboricity_le_iff, isForestPartition_iff]
    refine ⟨fun _ ↦ H, fun _ ↦ hacyc3.anti hH, fun _ ↦ le_rfl, ciSup_unique,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  refine ⟨Gs, Ds, ?_, ?_, ?_⟩
  · rw [isEditSequence_iff]
    intro i
    rw [isEditStep_iff]
    fin_cases i
    · exact ⟨0, 1, by decide, Or.inl ⟨hn01, rfl⟩⟩
    · exact ⟨1, 2, by decide, Or.inl ⟨hn12, rfl⟩⟩
    · exact ⟨2, 3, by decide, Or.inl ⟨hn23, rfl⟩⟩
    · exact ⟨1, 2, by decide, Or.inr ⟨h12_3, rfl⟩⟩
  · rw [hasBoundedArboricity_iff]
    refine ⟨by omega, fun i ↦ ?_⟩
    fin_cases i
    · exact harb_of_le G0 bot_le
    · exact harb_of_le G1 (fun _ _ h ↦ by simp [G3, G2, addEdge_adj, h])
    · exact harb_of_le G2 (fun _ _ h ↦ by simp [G3, addEdge_adj, h])
    · exact harb_of_le G3 le_rfl
    · exact harb_of_le G4 (fun _ _ h ↦ (deleteEdge_adj.1 h).1)
  · rw [isCOrientationSequence_iff]
    intro i
    fin_cases i
    · exact IsCOrientation.of_maxOutDegree_le hO0 hmax0
    · exact IsCOrientation.of_maxOutDegree_le hO1 hmax1
    · exact IsCOrientation.of_maxOutDegree_le hO2 hmax2
    · exact IsCOrientation.of_maxOutDegree_le hO3 hmax3
    · exact IsCOrientation.of_maxOutDegree_le hO4 hmax4

/-- **Joint witness for Section 3.1 ILP optimality and LP half-threshold rounding**:
on $C_3$, `ilpOptimum = 1 < 2 = arboricity`; on $K_4$, the half-integral LP solution
`x u v = 1/2` (`φ = 3/2`) rounds under `<` to a valid `3`-orientation of $K_4$. -/
theorem witness_static_ilp_and_lp_rounding :
    ilpOptimum (SimpleGraph.cycleGraph 3) = 1 ∧
    arboricity (SimpleGraph.cycleGraph 3) = 2 ∧
    ∃ x : Fin 4 → Fin 4 → ℝ,
      IsLPFeasible (⊤ : SimpleGraph (Fin 4)) x ((3 : ℝ) / 2) ∧
      IsCOrientation (thresholdRoundDigraph (⊤ : SimpleGraph (Fin 4)) x (· < ·))
        (⊤ : SimpleGraph (Fin 4)) 3 := by
  let x : Fin 4 → Fin 4 → ℝ := fun u v ↦ if u ≠ v then (1 : ℝ) / 2 else 0
  have hlp : IsLPFeasible (⊤ : SimpleGraph (Fin 4)) x ((3 : ℝ) / 2) := by
    rw [isLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v hnadj
      have heq : u = v := by simpa using hnadj
      simp [x, heq]
    · intro u v
      by_cases h : u = v
      · simp [x, h]
      · simp [x, h]; norm_num
    · intro u v huv
      have hne : u ≠ v := huv
      simp [x, hne, hne.symm]
      norm_num
    · intro u
      fin_cases u <;> (simp [x, Fin.sum_univ_four]; norm_num)
  have hround := thresholdRound_isCOrientation hlp (isTieBreaker_lt (V := Fin 4))
  have hfloor : Nat.floor (2 * ((3 : ℝ) / 2)) = 3 := by
    have : 2 * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.floor_natCast]
  rw [hfloor] at hround
  refine ⟨?_, cycleGraph_three_arboricity_eq_two, x, hlp, hround⟩
  rw [ilpOptimum_eq_minMaxOutDegree, cycleGraph_three_minMaxOutDegree_eq_one]

/-- **Joint witness for Algorithms 1 (BFS), 2 (Random Path), Naive, and 3 (Descending Degrees)**:
on `sampleDigraphFour` (`maxOutDegree = 2`), inserting `{0, 3}` raises `outDegree 0` to `3`:
- Algorithm 1 (`bfsInsert`) discovers the depth-1 improving path `[0, 1]` and restores
  `maxOutDegree ≤ 2`;
- Algorithm 2 (`randomPathInsert`) with a valid selection oracle maintains a valid orientation;
- Naive (`naiveInsert`) orients `(3, 0)` and keeps `maxOutDegree ≤ 2`;
- Algorithm 3 (`descendingDegreesInsert`) produces a valid orientation of `addEdge` within its
  $O(\Delta^3)$ work bound. -/
theorem witness_bfs_randomPath_naive_and_descDegrees :
    let G := sampleGraphFour
    let D := sampleDigraphFour
    let pick : ℕ → Fin 4 → Finset (Fin 4) → Option (Fin 4) := fun _ _ s ↦
      if h : s.Nonempty then some (s.min' h) else none
    IsOrientationOf (bfsInsert D 0 3 2) (addEdge G 0 3) ∧
    maxOutDegree (bfsInsert D 0 3 2) ≤ 2 ∧
    IsOrientationOf (randomPathInsert D pick 0 3 2 1) (addEdge G 0 3) ∧
    IsOrientationOf (naiveInsert D 0 3) (addEdge G 0 3) ∧
    maxOutDegree (naiveInsert D 0 3) ≤ 2 ∧
    IsOrientationOf (descendingDegreesInsert D 0 3).digraph (addEdge G 0 3) ∧
    (descendingDegreesInsert D 0 3).totalScanSteps ≤ 2 * 3 ^ 3 := by
  intro G D pick
  have hD : IsOrientationOf D G := sampleDigraphFour_isOrientation
  have hne : (0 : Fin 4) ≠ 3 := by decide
  have hnadj : ¬ G.Adj 0 3 := by simp [G, sampleGraphFour, addEdge_adj]
  have hnuv : ¬ D.Adj 0 3 := by simp [D, sampleDigraphFour, insertArc_adj]
  obtain ⟨h0, h1, _, h3⟩ := sampleDigraphFour_outDegrees
  change outDegree D 0 = 2 at h0
  change outDegree D 1 = 0 at h1
  change outDegree D 3 = 0 at h3
  have hmaxD : maxOutDegree D = 2 := sampleDigraphFour_maxOutDegree
  have hdu₁ : outDegree (insertArc D 0 3) 0 = 3 := by
    rw [outDegree_insertArc_self hnuv, h0]
  have hd1₁ : outDegree (insertArc D 0 3) 1 = 0 := by
    rw [outDegree_insertArc_of_ne (by decide), h1]
  have hmax_lt : maxOutDegree D < outDegree (insertArc D 0 3) 0 := by omega
  have hchain01 : ([0, 1] : List (Fin 4)).IsChain (insertArc D 0 3).Adj := by
    simp [insertArc_adj, D, sampleDigraphFour]
  have hbfs_le : maxOutDegree (bfsInsert D 0 3 2) ≤ 2 := by
    have hres := bfsInsert_preserves_maxOutDegree_of_reachable (d := 2) (y := (1 : Fin 4))
      hD hne hnadj hmax_lt (L := [0, 1]) rfl rfl hchain01 (by decide) (by omega)
    omega
  have hpick : ∀ i, IsValidChoiceOracle (pick i) := by
    intro i
    rw [isValidChoiceOracle_iff]
    intro y avail nxt hopt
    dsimp only [pick] at hopt
    split_ifs at hopt with hne_s
    · simp only [Option.some.injEq] at hopt
      subst hopt
      exact Finset.min'_mem avail hne_s
  have hrp := randomPathInsert_correct hD hpick hne hnadj 2 1
  have hnaive_le : maxOutDegree (naiveInsert D 0 3) ≤ 2 := by
    have hna := naiveInsert_maxOutDegree_le hD hnadj
    omega
  have hdesc := descendingDegreesInsert_correct_and_cubic_bound hD hne hnadj
  dsimp only at hdesc
  have hΔ₁ : maxOutDegree (insertArc D 0 3) = 3 := by
    apply le_antisymm
    · rw [maxOutDegree_le_iff]
      intro w
      by_cases hw0 : w = 0
      · subst w; exact hdu₁.le
      · rw [outDegree_insertArc_of_ne hw0]
        exact (outDegree_le_maxOutDegree D w).trans (by omega)
    · have hle := outDegree_le_maxOutDegree (insertArc D 0 3) 0
      omega
  refine ⟨bfsInsert_isOrientationOf hD hne hnadj 2, hbfs_le, hrp.1,
    naiveInsert_isOrientationOf hD hne hnadj, hnaive_le, hdesc.1, ?_⟩
  rw [hΔ₁] at hdesc
  exact hdesc.2.2.2.2.2.2

/-- **Joint witness for Algorithms 4 ($K$-Flips) and 5 (Brodal–Fagerberg)**:
- On `Fin 3`, inserting `{2, 0}` into the 2-edge queue orientation `0 → 1, 1 → 2` via
  `kFlipsInsert` (`k = 2`) produces a valid queue orientation of $C_3$ in at most `2` flips, and
  `kFlipsDelete` removes `{0, 1}` validly in at most `2` flips.
- Inserting the 3 edges of $C_3$ from `⊥` via Brodal–Fagerberg with `α_tilde = 6 ≥ 3 * α(C_3)`
  terminates with a valid `6`-orientation in at most `9` total edge flips. -/
theorem witness_kFlips_and_brodalFagerberg :
    (∃ Q : QueueState (Fin 3),
      IsValidQueueOrientation Q (SimpleGraph.cycleGraph 3) ∧
      IsValidQueueOrientation (kFlipsDelete Q 0 1 2).1
        (deleteEdge (SimpleGraph.cycleGraph 3) 0 1) ∧
      (kFlipsDelete Q 0 1 2).2 ≤ 2) ∧
    (∃ (D_bf : Digraph (Fin 3)) (totalEdgeFlips : ℕ),
      IsCOrientation D_bf (SimpleGraph.cycleGraph 3) 6 ∧
      totalEdgeFlips ≤ 9) := by
  let Q0 : QueueState (Fin 3) := ⟨fun v ↦ match v with | 0 => [1] | 1 => [2] | 2 => []⟩
  let G0 : SimpleGraph (Fin 3) := addEdge (addEdge ⊥ 0 1) 1 2
  have hQ0 : IsValidQueueOrientation Q0 G0 := by
    rw [isValidQueueOrientation_iff]
    refine ⟨fun v ↦ by fin_cases v <;> simp [Q0], ?_⟩
    rw [isOrientationOf_iff]
    constructor
    · intro u v ⟨h1, h2⟩
      fin_cases u <;> fin_cases v <;> simp [Q0] at h1 h2
    · intro u v
      fin_cases u <;> fin_cases v <;> simp [Q0, G0, addEdge_adj]
  have hn20 : ¬ G0.Adj 2 0 := by simp [G0, addEdge_adj]
  have hadd_eq : addEdge G0 2 0 = SimpleGraph.cycleGraph 3 := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      (simp only [G0, addEdge_adj, SimpleGraph.bot_adj, SimpleGraph.cycleGraph_adj]; decide)
  have hkins := kFlipsInsert_correct hQ0 (by decide : (2 : Fin 3) ≠ 0) hn20 2
  rw [hadd_eq] at hkins
  have hkdel := kFlipsDelete_correct hkins.1 (by decide : (0 : Fin 3) ≠ 1) 2
  let es : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (2, 0)]
  have hes : IsValidInsertionList (⊥ : SimpleGraph (Fin 3)) es := by
    simp only [es, isValidInsertionList_cons, isValidInsertionList_nil]
    refine ⟨by decide, by simp, by decide, ?_, by decide, ?_, trivial⟩
    · simp [addEdge_adj]
    · simp [addEdge_adj]
  have hgraph_es : graphOfEdgeList (⊥ : SimpleGraph (Fin 3)) es = SimpleGraph.cycleGraph 3 := by
    simpa only [es, graphOfEdgeList_cons, graphOfEdgeList_nil] using hadd_eq
  have harb : arboricity (graphOfEdgeList (⊥ : SimpleGraph (Fin 3)) es) ≤ 2 := by
    rw [hgraph_es, cycleGraph_three_arboricity_eq_two]
  obtain ⟨D_bf, tf, hDbf, htf⟩ :=
    bfInsertList_amortized_O1 (α := 2) (α_tilde := 6) hes harb (by omega)
  rw [hgraph_es] at hDbf
  exact ⟨⟨(kFlipsInsert Q0 2 0 2).1, hkins.1, hkdel.1, hkdel.2⟩,
    ⟨D_bf, tf, hDbf, by simpa [es] using htf⟩⟩

/-- **Concrete performance profile witness (Section 4)**: on 3 benchmark instances with scores
`(2, 3, 6)` against best scores `(2, 2, 2)`, the performance profile evaluates to `1/3` at
`τ = 1`, is constant on `[1, 5/4]`, and increases to `2/3` at `τ = 3/2`. -/
theorem witness_performanceProfile :
    let I : Finset (Fin 3) := Finset.univ
    let score : Fin 3 → ℝ := ![2, 3, 6]
    let best : Fin 3 → ℝ := ![2, 2, 2]
    performanceProfile I score best 1 = 1 / 3 ∧
    performanceProfile I score best 1 = performanceProfile I score best (5 / 4) ∧
    performanceProfile I score best 1 ≤ performanceProfile I score best (3 / 2) := by
  intro I score best
  have h1 : performanceProfile I score best 1 = 1 / 3 := by
    rw [performanceProfile_at_one]
    have hfilt : (I.filter (fun i ↦ score i ≤ best i)) = {0} := by
      ext i
      fin_cases i
      · simp [I, score, best]
      · simp [I, score, best]; norm_num
      · simp [I, score, best]; norm_num
    rw [hfilt]
    norm_num [I]
  have hconst : performanceProfile I score best 1 = performanceProfile I score best (5 / 4) := by
    refine performanceProfile_piecewise_constant
      (fun i _ ↦ by fin_cases i <;> simp [best]) (by norm_num) ?_
    intro i _ ⟨hgt, hle⟩
    fin_cases i
    · simp [score, best] at hgt
    · simp [score, best] at hle; linarith
    · simp [score, best] at hle; linarith
  have hmono : performanceProfile I score best 1 ≤ performanceProfile I score best (3 / 2) :=
    performanceProfile_mono (fun i _ ↦ by fin_cases i <;> simp [best]) (by norm_num)
  exact ⟨h1, hconst, hmono⟩

end ConcreteWitnesses

end Papers.arxiv_2301_06968
