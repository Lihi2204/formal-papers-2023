module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeth Mysore Venkatesh, Antonio
   Macaluso, Matthias Klusch, "QuACS: Variational Quantum Algorithm for Coalition Structure
   Generation in Induced Subgraph Games", arXiv:2304.07218, https://arxiv.org/abs/2304.07218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07218.Complexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked 4-Agent Example (Table 1), Suboptimality Witness, and Joint Non-Vacuity

This module formalizes the worked 4-agent example from Section 4 (`main.tex:240–276`,
Table 1 `tab: example`), proves an explicit 4-agent suboptimality witness confirming that top-down
greedy QuACS is strictly an approximate solver on general signed ISGs (Section 4.2 & 5,
`main.tex:334–337, 358`), and provides an unconditional non-degenerate joint-hypothesis witness
inhabiting all paper-local structures and predicates.

## Main definitions

* `Papers.arxiv_2304_07218.exampleISG`: the 4-agent ISG of Section 4 (`main.tex:244`) with
  weights `w₁₂ = 2, w₁₃ = 6, w₁₄ = -4, w₂₃ = -5, w₂₄ = -1, w₃₄ = 1` and zero self-loops.
* `Papers.arxiv_2304_07218.suboptimalISG`: a 4-agent signed ISG on which exact top-down QuACS
  achieves social welfare `3` whereas the global optimum achieves `5` (relative error `2/5`).

## Main results

* `Papers.arxiv_2304_07218.exampleISG_table1_values`: verifies every entry of Table 1
  (`main.tex:263–269`).
* `Papers.arxiv_2304_07218.exampleISG_quacs_result`: for every exact min-cut oracle, QuACS on
  `exampleISG` runs in `3` steps, uses peak `4` qubits, and outputs `{{0, 2}, {1}, {3}}` with
  social welfare `6`.
* `Papers.arxiv_2304_07218.exampleISG_quacs_globally_optimal`: proves `{{0, 2}, {1}, {3}}` is
  globally optimal across all coalition structures of `Fin 4` (`main.tex:251`).
* `Papers.arxiv_2304_07218.exampleISG_qaoa_circuit_stats`: instantiates `qaoaCircuit` on
  `exampleISG` (`n = 4, p = 1`), verifying `30` single/two-qubit gates and QUBO cut value `-6`.
* `Papers.arxiv_2304_07218.suboptimalISG_quacs_strictly_suboptimal`: proves exact QuACS is
  strictly suboptimal on `suboptimalISG` with `approxError 5 3 = 2 / 5`.
* `Papers.arxiv_2304_07218.joint_nonvacuity_witness`: unconditional joint inhabitation of all
  paper-local structures and predicates on the non-degenerate 4-agent domain `exampleISG`.
-/

public section

namespace Papers.arxiv_2304_07218

open Cslib.GameTheory Cslib.WeightedCut

/-! ### Fast 6-Edge Evaluation Formula for 4-Agent Looplex ISGs -/

private theorem coalitionValue_fin4 (G : InducedSubgraphGame (Fin 4)) (hG : G.NoSelfLoops)
    (C : Finset (Fin 4)) :
    G.coalitionValue C =
      (if (0 : Fin 4) ∈ C ∧ (1 : Fin 4) ∈ C then G.weight 0 1 else 0) +
      (if (0 : Fin 4) ∈ C ∧ (2 : Fin 4) ∈ C then G.weight 0 2 else 0) +
      (if (0 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then G.weight 0 3 else 0) +
      (if (1 : Fin 4) ∈ C ∧ (2 : Fin 4) ∈ C then G.weight 1 2 else 0) +
      (if (1 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then G.weight 1 3 else 0) +
      (if (2 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then G.weight 2 3 else 0) := by
  rw [G.coalitionValue_eq_half_sum_of_noSelfLoops hG]
  have hsum :
      ∑ i ∈ C, ∑ j ∈ C, G.weight i j =
        ∑ i : Fin 4, ∑ j : Fin 4, if i ∈ C ∧ j ∈ C then G.weight i j else 0 := by
    calc
      ∑ i ∈ C, ∑ j ∈ C, G.weight i j
          = ∑ i : Fin 4, if i ∈ C then ∑ j ∈ C, G.weight i j else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : Fin 4, ∑ j : Fin 4, if i ∈ C ∧ j ∈ C then G.weight i j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ C
            · simp only [hi, ↓reduceIte, true_and]
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            · simp [hi]
  rw [hsum]
  simp only [Fin.sum_univ_four, Fin.isValue]
  have h00 : G.weight 0 0 = 0 := hG.weight_self 0
  have h11 : G.weight 1 1 = 0 := hG.weight_self 1
  have h22 : G.weight 2 2 = 0 := hG.weight_self 2
  have h33 : G.weight 3 3 = 0 := hG.weight_self 3
  have h10 : G.weight 1 0 = G.weight 0 1 := G.weight_symm 1 0
  have h20 : G.weight 2 0 = G.weight 0 2 := G.weight_symm 2 0
  have h30 : G.weight 3 0 = G.weight 0 3 := G.weight_symm 3 0
  have h21 : G.weight 2 1 = G.weight 1 2 := G.weight_symm 2 1
  have h31 : G.weight 3 1 = G.weight 1 3 := G.weight_symm 3 1
  have h32 : G.weight 3 2 = G.weight 2 3 := G.weight_symm 3 2
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  by_cases h0 : (0 : Fin 4) ∈ C <;> by_cases h1 : (1 : Fin 4) ∈ C <;>
    by_cases h2 : (2 : Fin 4) ∈ C <;> by_cases h3 : (3 : Fin 4) ∈ C <;>
    simp only [h0, h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;>
    ring

private theorem proper_split_pair_cases {a b : Fin 4} (hab : a ≠ b) {C : Finset (Fin 4)}
    (hC : InducedSubgraphGame.IsProperSplit {a, b} C) : C = {a} ∨ C = {b} := by
  have hsub : C ⊆ {a, b} := hC.subset
  have hne : C.Nonempty := hC.nonempty
  have hlt : C.card < ({a, b} : Finset (Fin 4)).card := Finset.card_lt_card hC.ssubset
  rw [Finset.card_pair hab] at hlt
  have hcard1 : C.card = 1 := by
    have := Finset.card_pos.2 hne; omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard1
  have hx : x ∈ ({a, b} : Finset (Fin 4)) := hsub (Finset.mem_singleton_self x)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem fin4_ext_bool {C D : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∈ C ↔ (0 : Fin 4) ∈ D)
    (h1 : (1 : Fin 4) ∈ C ↔ (1 : Fin 4) ∈ D)
    (h2 : (2 : Fin 4) ∈ C ↔ (2 : Fin 4) ∈ D)
    (h3 : (3 : Fin 4) ∈ C ↔ (3 : Fin 4) ∈ D) : C = D := by
  ext i
  fin_cases i <;> assumption

/-! ### Worked 4-Agent Example (Section 4, Table 1, `main.tex:240–276`) -/

/-- Edge-weight function of the 4-agent ISG from Section 4 (`main.tex:244`), indexing
`{a₁, a₂, a₃, a₄}` by `0, 1, 2, 3 : Fin 4`:
`w₁₂ = 2, w₁₃ = 6, w₁₄ = -4, w₂₃ = -5, w₂₄ = -1, w₃₄ = 1`, with no self-loops. -/
def exampleWeight (i j : Fin 4) : ℝ :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => 2
  | 0, 2 | 2, 0 => 6
  | 0, 3 | 3, 0 => -4
  | 1, 2 | 2, 1 => -5
  | 1, 3 | 3, 1 => -1
  | 2, 3 | 3, 2 => 1
  | _, _ => 0

/-- The 4-agent Induced Subgraph Game from Section 4 (`main.tex:240–276`). -/
def exampleISG : InducedSubgraphGame (Fin 4) where
  weight := exampleWeight
  weight_symm i j := by
    fin_cases i <;> fin_cases j <;> rfl

theorem exampleISG_noSelfLoops : exampleISG.NoSelfLoops := by
  rw [InducedSubgraphGame.noSelfLoops_iff]
  intro i
  fin_cases i <;> rfl

private theorem exampleISG_val_formula (C : Finset (Fin 4)) :
    exampleISG.coalitionValue C =
      (if (0 : Fin 4) ∈ C ∧ (1 : Fin 4) ∈ C then (2 : ℝ) else 0) +
      (if (0 : Fin 4) ∈ C ∧ (2 : Fin 4) ∈ C then 6 else 0) +
      (if (0 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then -4 else 0) +
      (if (1 : Fin 4) ∈ C ∧ (2 : Fin 4) ∈ C then -5 else 0) +
      (if (1 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then -1 else 0) +
      (if (2 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then 1 else 0) := by
  rw [coalitionValue_fin4 exampleISG exampleISG_noSelfLoops]
  rfl

/-- Verification of every coalition and bipartition value in Table 1 (`main.tex:263–269`). -/
theorem exampleISG_table1_values :
    exampleISG.coalitionValue Finset.univ = -1 ∧
      exampleISG.coalitionValue {0} + exampleISG.coalitionValue {1, 2, 3} = -5 ∧
      exampleISG.coalitionValue {0, 1} + exampleISG.coalitionValue {2, 3} = 3 ∧
      exampleISG.coalitionValue {1} + exampleISG.coalitionValue {0, 2, 3} = 3 ∧
      exampleISG.coalitionValue {0, 2} + exampleISG.coalitionValue {1, 3} = 5 ∧
      exampleISG.coalitionValue {2} + exampleISG.coalitionValue {0, 1, 3} = -3 ∧
      exampleISG.coalitionValue {0, 3} + exampleISG.coalitionValue {1, 2} = -9 ∧
      exampleISG.coalitionValue {3} + exampleISG.coalitionValue {0, 1, 2} = 3 ∧
      exampleISG.coalitionValue {0, 2} = 6 ∧
      exampleISG.coalitionValue {0} + exampleISG.coalitionValue {2} = 0 ∧
      exampleISG.coalitionValue {1, 3} = -1 ∧
      exampleISG.coalitionValue {1} + exampleISG.coalitionValue {3} = 0 := by
  simp only [exampleISG_val_formula]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

private theorem exampleISG_split_ge5_iff {C : Finset (Fin 4)}
    (hC : InducedSubgraphGame.IsProperSplit Finset.univ C) :
    5 ≤ exampleISG.coalitionValue C + exampleISG.coalitionValue (Finset.univ \ C) ↔
      C = {0, 2} ∨ C = {1, 3} := by
  rw [exampleISG_val_formula C, exampleISG_val_formula (Finset.univ \ C)]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases h0 : (0 : Fin 4) ∈ C <;> by_cases h1 : (1 : Fin 4) ∈ C <;>
    by_cases h2 : (2 : Fin 4) ∈ C <;> by_cases h3 : (3 : Fin 4) ∈ C
  all_goals
    simp only [h0, h1, h2, h3, not_true_eq_false, not_false_eq_true, and_self, and_true,
      and_false, ↓reduceIte]
  · exfalso
    exact hC.ssubset.ne (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro _
    · exact Or.inl (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))
    · norm_num
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro _
    · exact Or.inr (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))
    · norm_num
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · constructor <;> intro h
    · norm_num at h
    · rcases h with rfl | rfl <;> simp at h0 h1 h2 h3
  · exfalso
    exact hC.nonempty.ne_empty
      (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))

/-- **Full execution of QuACS on the 4-agent example (Table 1, `main.tex:247–271`)**: for every
exact min-cut oracle, QuACS explores exactly `3` coalitions, requires peak `4` qubits, and returns
the coalition structure `{{0, 2}, {1}, {3}}` with social welfare `6`. -/
theorem exampleISG_quacs_result {oracle : SplitOracle (Fin 4)}
    (horacle : IsExactMinCutOracle exampleISG oracle) :
    (quacsCoalitionStructure exampleISG oracle).parts = {{0, 2}, {1}, {3}} ∧
      socialWelfare exampleISG.toCooperativeGame (quacsCoalitionStructure exampleISG oracle) = 6 ∧
      (quacsTree exampleISG oracle Finset.univ).queriedCoalitions.length = 3 ∧
      quacsPeakQubits (quacsTree exampleISG oracle Finset.univ) = 4 := by
  have htab := exampleISG_table1_values
  -- Step 1: exact min-cut of `Finset.univ` is `{0, 2}` or `{1, 3}`.
  have hmin0 : exampleISG.IsMinCut Finset.univ (oracle Finset.univ) :=
    horacle.isMinCut (by decide)
  have hopt0 : exampleISG.IsOptimalSplit Finset.univ (oracle Finset.univ) :=
    (exampleISG.isOptimalSplit_iff_isMinCut _ _).2 hmin0
  have hprop02 : InducedSubgraphGame.IsProperSplit (Finset.univ : Finset (Fin 4)) {0, 2} := by
    rw [InducedSubgraphGame.isProperSplit_iff]; decide
  have hge5 :
      5 ≤ exampleISG.coalitionValue (oracle Finset.univ) +
        exampleISG.coalitionValue (Finset.univ \ oracle Finset.univ) := by
    have h := hopt0.le hprop02
    rw [show (Finset.univ : Finset (Fin 4)) \ {0, 2} = {1, 3} by decide] at h
    linarith
  have horacle0 : oracle Finset.univ = {0, 2} ∨ oracle Finset.univ = {1, 3} :=
    (exampleISG_split_ge5_iff hopt0.isProperSplit).1 hge5
  have hval0 :
      exampleISG.coalitionValue Finset.univ ≤
        exampleISG.coalitionValue (oracle Finset.univ) +
          exampleISG.coalitionValue (Finset.univ \ oracle Finset.univ) := by
    linarith
  -- Step 2: `{0, 2}` is NOT split (`v({0, 2}) = 6 > 0`).
  have htree02 : quacsTree exampleISG oracle {0, 2} = .leaf {0, 2} := by
    refine quacsTree_leaf_eq exampleISG oracle ?_
    rintro ⟨hp, hv⟩
    rcases proper_split_pair_cases (by decide : (0 : Fin 4) ≠ 2) hp with h | h <;> rw [h] at hv
    · rw [show ({0, 2} : Finset (Fin 4)) \ {0} = {2} by decide] at hv; linarith
    · rw [show ({0, 2} : Finset (Fin 4)) \ {2} = {0} by decide] at hv; linarith
  -- Step 3: `{1, 3}` IS split into `{1}` and `{3}` (`v({1, 3}) = -1 < 0`).
  have hmin13 : exampleISG.IsMinCut {1, 3} (oracle {1, 3}) := horacle.isMinCut (by decide)
  have horacle13 : oracle {1, 3} = {1} ∨ oracle {1, 3} = {3} :=
    proper_split_pair_cases (by decide : (1 : Fin 4) ≠ 3) hmin13.isProperSplit
  have hval13 :
      exampleISG.coalitionValue {1, 3} ≤
        exampleISG.coalitionValue (oracle {1, 3}) +
          exampleISG.coalitionValue ({1, 3} \ oracle {1, 3}) := by
    rcases horacle13 with h | h <;> rw [h]
    · rw [show ({1, 3} : Finset (Fin 4)) \ {1} = {3} by decide]; linarith
    · rw [show ({1, 3} : Finset (Fin 4)) \ {3} = {1} by decide]; linarith
  have htree13 :
      (quacsTree exampleISG oracle {1, 3}).leaves = {{1}, {3}} ∧
        (quacsTree exampleISG oracle {1, 3}).queriedCoalitions.length = 1 := by
    rw [quacsTree_split_eq exampleISG oracle hmin13.isProperSplit hval13]
    rcases horacle13 with h | h <;> rw [h]
    · rw [show ({1, 3} : Finset (Fin 4)) \ {1} = {3} by decide,
        quacsTree_of_card_lt_two exampleISG oracle (by decide),
        quacsTree_of_card_lt_two exampleISG oracle (by decide),
        SplitTree.leaves_split, SplitTree.leaves_leaf, SplitTree.leaves_leaf]
      refine ⟨by decide, by simp⟩
    · rw [show ({1, 3} : Finset (Fin 4)) \ {3} = {1} by decide,
        quacsTree_of_card_lt_two exampleISG oracle (by decide),
        quacsTree_of_card_lt_two exampleISG oracle (by decide),
        SplitTree.leaves_split, SplitTree.leaves_leaf, SplitTree.leaves_leaf]
      refine ⟨by decide, by simp⟩
  -- Combine Steps 1–3.
  have htree_univ := quacsTree_split_eq exampleISG oracle hmin0.isProperSplit hval0
  have hparts : (quacsCoalitionStructure exampleISG oracle).parts = {{0, 2}, {1}, {3}} := by
    rw [quacsCoalitionStructure_parts, htree_univ, SplitTree.leaves_split]
    rcases horacle0 with h | h <;> rw [h]
    · rw [show (Finset.univ : Finset (Fin 4)) \ {0, 2} = {1, 3} by decide,
        htree02, SplitTree.leaves_leaf, htree13.1]
      decide
    · rw [show (Finset.univ : Finset (Fin 4)) \ {1, 3} = {0, 2} by decide,
        htree02, SplitTree.leaves_leaf, htree13.1]
      decide
  have hsw : socialWelfare exampleISG.toCooperativeGame
      (quacsCoalitionStructure exampleISG oracle) = 6 := by
    rw [socialWelfare_eq, hparts]
    have h1 : exampleISG.coalitionValue {1} = 0 :=
      exampleISG.coalitionValue_singleton_of_noSelfLoops exampleISG_noSelfLoops 1
    have h3 : exampleISG.coalitionValue {3} = 0 :=
      exampleISG.coalitionValue_singleton_of_noSelfLoops exampleISG_noSelfLoops 3
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    change exampleISG.coalitionValue {0, 2} +
      (exampleISG.coalitionValue {1} + exampleISG.coalitionValue {3}) = 6
    linarith
  have hlen : (quacsTree exampleISG oracle Finset.univ).queriedCoalitions.length = 3 := by
    rw [htree_univ, SplitTree.queriedCoalitions_split, List.length_cons, List.length_append]
    rcases horacle0 with h | h <;> rw [h]
    · rw [show (Finset.univ : Finset (Fin 4)) \ {0, 2} = {1, 3} by decide, htree02, htree13.2]
      simp
    · rw [show (Finset.univ : Finset (Fin 4)) \ {1, 3} = {0, 2} by decide, htree02, htree13.2]
      simp
  have hpeak : quacsPeakQubits (quacsTree exampleISG oracle Finset.univ) = 4 := by
    simpa using quacsPeakQubits_eq_of_two_le exampleISG oracle (by decide)
  exact ⟨hparts, hsw, hlen, hpeak⟩

/-- **Global optimality on the 4-agent example (`main.tex:251`)**: for every exact min-cut oracle,
the coalition structure `{{0, 2}, {1}, {3}}` returned by QuACS maximizes social welfare over all
coalition structures of `Fin 4`. -/
theorem exampleISG_quacs_globally_optimal {oracle : SplitOracle (Fin 4)}
    (horacle : IsExactMinCutOracle exampleISG oracle) :
    IsOptimalCoalitionStructure exampleISG.toCooperativeGame
      (quacsCoalitionStructure exampleISG oracle) := by
  have hsw6 := (exampleISG_quacs_result horacle).2.1
  rw [isOptimalCoalitionStructure_iff]
  intro cs
  rw [hsw6, socialWelfare_eq]
  have hval_nonpos_of_disj02 :
      ∀ C : Finset (Fin 4),
        (0 : Fin 4) ∉ C → (2 : Fin 4) ∉ C → exampleISG.coalitionValue C ≤ 0 := by
    intro C h0 h2
    rw [exampleISG_val_formula]
    simp only [h0, h2, false_and, and_false, ↓reduceIte]
    split_ifs <;> norm_num
  have hval_le_6 : ∀ C : Finset (Fin 4), exampleISG.coalitionValue C ≤ 6 := by
    intro C
    rw [exampleISG_val_formula]
    by_cases h0 : (0 : Fin 4) ∈ C <;> by_cases h1 : (1 : Fin 4) ∈ C <;>
      by_cases h2 : (2 : Fin 4) ∈ C <;> by_cases h3 : (3 : Fin 4) ∈ C <;>
      simp only [h0, h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;> norm_num
  have hval_no2_le_2 :
      ∀ C : Finset (Fin 4), (2 : Fin 4) ∉ C → exampleISG.coalitionValue C ≤ 2 := by
    intro C h2
    rw [exampleISG_val_formula]
    by_cases h0 : (0 : Fin 4) ∈ C <;> by_cases h1 : (1 : Fin 4) ∈ C <;>
      by_cases h3 : (3 : Fin 4) ∈ C <;>
      simp only [h0, h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;> norm_num
  have hval_no0_le_1 :
      ∀ C : Finset (Fin 4), (0 : Fin 4) ∉ C → exampleISG.coalitionValue C ≤ 1 := by
    intro C h0
    rw [exampleISG_val_formula]
    by_cases h1 : (1 : Fin 4) ∈ C <;> by_cases h2 : (2 : Fin 4) ∈ C <;>
      by_cases h3 : (3 : Fin 4) ∈ C <;>
      simp only [h0, h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;> norm_num
  let P0 := cs.part 0
  let P2 := cs.part 2
  have hP0_mem : P0 ∈ cs.parts := cs.part_mem.2 (Finset.mem_univ 0)
  have hP2_mem : P2 ∈ cs.parts := cs.part_mem.2 (Finset.mem_univ 2)
  by_cases hsame : P0 = P2
  · rw [← Finset.add_sum_erase _ _ hP0_mem]
    have hrest : ∑ C ∈ cs.parts.erase P0, exampleISG.coalitionValue C ≤ 0 := by
      refine Finset.sum_nonpos fun C hC => hval_nonpos_of_disj02 C ?_ ?_
      · intro h0C
        exact (Finset.mem_erase.1 hC).1 (cs.part_eq_of_mem (Finset.mem_erase.1 hC).2 h0C).symm
      · intro h2C
        have heq : P2 = C := cs.part_eq_of_mem (Finset.mem_erase.1 hC).2 h2C
        exact (Finset.mem_erase.1 hC).1 (hsame.trans heq).symm
    have hle6 := hval_le_6 P0
    change exampleISG.coalitionValue P0 + ∑ C ∈ cs.parts.erase P0, exampleISG.coalitionValue C ≤ 6
    linarith
  · have hP2_mem' : P2 ∈ cs.parts.erase P0 := Finset.mem_erase.2 ⟨Ne.symm hsame, hP2_mem⟩
    rw [← Finset.add_sum_erase _ _ hP0_mem, ← Finset.add_sum_erase _ _ hP2_mem']
    have h2_not_P0 : (2 : Fin 4) ∉ P0 := fun h2 => hsame (cs.part_eq_of_mem hP0_mem h2).symm
    have h0_not_P2 : (0 : Fin 4) ∉ P2 := fun h0 => hsame (cs.part_eq_of_mem hP2_mem h0)
    have hrest : ∑ C ∈ (cs.parts.erase P0).erase P2, exampleISG.coalitionValue C ≤ 0 := by
      refine Finset.sum_nonpos fun C hC => hval_nonpos_of_disj02 C ?_ ?_
      · intro h0C
        have hC' := Finset.mem_erase.1 hC
        have hC'' := Finset.mem_erase.1 hC'.2
        exact hC''.1 (cs.part_eq_of_mem hC''.2 h0C).symm
      · intro h2C
        have hC' := Finset.mem_erase.1 hC
        have hC'' := Finset.mem_erase.1 hC'.2
        exact hC'.1 (cs.part_eq_of_mem hC''.2 h2C).symm
    have hle2 := hval_no2_le_2 P0 h2_not_P0
    have hle1 := hval_no0_le_1 P2 h0_not_P2
    change exampleISG.coalitionValue P0 +
      (exampleISG.coalitionValue P2 +
        ∑ C ∈ (cs.parts.erase P0).erase P2, exampleISG.coalitionValue C) ≤ 6
    linarith

/-- Concrete 1-layer QAOA circuit instantiation on `exampleISG`: all `6` off-diagonal QUBO
interactions are nonzero, the circuit uses exactly `30` single/two-qubit gates, and evaluating the
min-cut QUBO at the optimal split bitstring `![true, false, true, false]` (`{0, 2}`) gives `-6`. -/
theorem exampleISG_qaoa_circuit_stats (γ β : Fin 1 → ℝ) :
    (qaoaCircuit (minCutQubo exampleISG) 1 γ β).length = 30 ∧
      (∀ g ∈ qaoaCircuit (minCutQubo exampleISG) 1 γ β, g.arity = 1 ∨ g.arity = 2) ∧
      quboEval (minCutQubo exampleISG) ![true, false, true, false] = -6 := by
  have hfull : ∀ i j : Fin 4, i < j → isingCoupling (minCutQubo exampleISG) i j ≠ 0 := by
    intro i j hij
    rw [isingCoupling_minCutQubo exampleISG (ne_of_lt hij)]
    fin_cases i <;> fin_cases j <;> simp_all [exampleISG, exampleWeight]
  refine ⟨?_, qaoaCircuit_arity_le_two _ _ _ _, ?_⟩
  · rw [qaoaCircuit_length_complete hfull, qaoaMaxGateCount_eq]
    decide
  · rw [quboEval_minCutQubo, ← exampleISG.splitCutWeight_univ]
    have hdec : decodeSplit ![true, false, true, false] = ({0, 2} : Finset (Fin 4)) := by
      ext i
      rw [mem_decodeSplit]
      fin_cases i <;> decide
    rw [hdec]
    have h := exampleISG.val_split_eq_sub_splitCutWeight (S := Finset.univ)
      (Finset.subset_univ ({0, 2} : Finset (Fin 4)))
    have hs : (Finset.univ : Finset (Fin 4)) \ {0, 2} = {1, 3} := by decide
    rw [hs] at h
    have htab := exampleISG_table1_values
    linarith

/-! ### Suboptimality Witness: Exact Top-Down QuACS Is Strictly Approximate (Section 4.2 & 5) -/

/-- Edge-weight function of a 4-agent signed ISG on which greedy top-down QuACS is strictly
suboptimal (`w₀₁ = 5, w₀₂ = 3, w₀₃ = 3, w₁₂ = -10, w₁₃ = -10, w₂₃ = -5`, no self-loops). -/
def suboptimalWeight (i j : Fin 4) : ℝ :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => 5
  | 0, 2 | 2, 0 => 3
  | 0, 3 | 3, 0 => 3
  | 1, 2 | 2, 1 => -10
  | 1, 3 | 3, 1 => -10
  | 2, 3 | 3, 2 => -5
  | _, _ => 0

/-- 4-agent signed ISG witnessing strict suboptimality of exact greedy top-down QuACS
(Section 4.2 & 5, `main.tex:334–337, 358`). -/
def suboptimalISG : InducedSubgraphGame (Fin 4) where
  weight := suboptimalWeight
  weight_symm i j := by
    fin_cases i <;> fin_cases j <;> rfl

theorem suboptimalISG_noSelfLoops : suboptimalISG.NoSelfLoops := by
  rw [InducedSubgraphGame.noSelfLoops_iff]
  intro i
  fin_cases i <;> rfl

private theorem suboptimalISG_val_formula (C : Finset (Fin 4)) :
    suboptimalISG.coalitionValue C =
      (if (0 : Fin 4) ∈ C ∧ (1 : Fin 4) ∈ C then (5 : ℝ) else 0) +
      (if (0 : Fin 4) ∈ C ∧ (2 : Fin 4) ∈ C then 3 else 0) +
      (if (0 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then 3 else 0) +
      (if (1 : Fin 4) ∈ C ∧ (2 : Fin 4) ∈ C then -10 else 0) +
      (if (1 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then -10 else 0) +
      (if (2 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C then -5 else 0) := by
  rw [coalitionValue_fin4 suboptimalISG suboptimalISG_noSelfLoops]
  rfl

/-- The coalition structure `{{0, 1}, {2}, {3}}` on `Fin 4` achieving global optimum `5` on
`suboptimalISG`. -/
def suboptimalGlobalOptCS : CoalitionStructure (Fin 4) where
  parts := {{0, 1}, {2}, {3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  sup_parts := by decide
  bot_notMem := by decide

theorem suboptimalISG_globalOpt_val :
    socialWelfare suboptimalISG.toCooperativeGame suboptimalGlobalOptCS = 5 := by
  rw [socialWelfare_eq]
  change ∑ C ∈ ({{0, 1}, {2}, {3}} : Finset (Finset (Fin 4))), suboptimalISG.coalitionValue C = 5
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [suboptimalISG_val_formula]
  norm_num

theorem suboptimalISG_globalOpt_isOptimal :
    IsOptimalCoalitionStructure suboptimalISG.toCooperativeGame suboptimalGlobalOptCS := by
  rw [isOptimalCoalitionStructure_iff]
  intro cs
  rw [suboptimalISG_globalOpt_val, socialWelfare_eq]
  have hval_le_5 : ∀ C : Finset (Fin 4), suboptimalISG.coalitionValue C ≤ 5 := by
    intro C
    rw [suboptimalISG_val_formula]
    by_cases h0 : (0 : Fin 4) ∈ C <;> by_cases h1 : (1 : Fin 4) ∈ C <;>
      by_cases h2 : (2 : Fin 4) ∈ C <;> by_cases h3 : (3 : Fin 4) ∈ C <;>
      simp only [h0, h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;> norm_num
  have hval_no0_nonpos :
      ∀ C : Finset (Fin 4), (0 : Fin 4) ∉ C → suboptimalISG.coalitionValue C ≤ 0 := by
    intro C h0
    rw [suboptimalISG_val_formula]
    simp only [h0, false_and, ↓reduceIte]
    by_cases h1 : (1 : Fin 4) ∈ C <;> by_cases h2 : (2 : Fin 4) ∈ C <;>
      by_cases h3 : (3 : Fin 4) ∈ C <;>
      simp only [h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;> norm_num
  let P0 := cs.part 0
  have hP0_mem : P0 ∈ cs.parts := cs.part_mem.2 (Finset.mem_univ 0)
  rw [← Finset.add_sum_erase _ _ hP0_mem]
  have hrest : ∑ C ∈ cs.parts.erase P0, suboptimalISG.coalitionValue C ≤ 0 := by
    refine Finset.sum_nonpos fun C hC => hval_no0_nonpos C ?_
    intro h0C
    exact (Finset.mem_erase.1 hC).1 (cs.part_eq_of_mem (Finset.mem_erase.1 hC).2 h0C).symm
  have hle5 := hval_le_5 P0
  change suboptimalISG.coalitionValue P0 +
    ∑ C ∈ cs.parts.erase P0, suboptimalISG.coalitionValue C ≤ 5
  linarith

private theorem suboptimalISG_split_univ_ge1 {C : Finset (Fin 4)}
    (hC : InducedSubgraphGame.IsProperSplit Finset.univ C)
    (hge : 1 ≤ suboptimalISG.coalitionValue C + suboptimalISG.coalitionValue (Finset.univ \ C)) :
    C = {1} ∨ C = {0, 2, 3} := by
  rw [suboptimalISG_val_formula C, suboptimalISG_val_formula (Finset.univ \ C)] at hge
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hge
  by_cases h0 : (0 : Fin 4) ∈ C <;> by_cases h1 : (1 : Fin 4) ∈ C <;>
    by_cases h2 : (2 : Fin 4) ∈ C <;> by_cases h3 : (3 : Fin 4) ∈ C <;>
    simp only [h0, h1, h2, h3, not_true_eq_false, not_false_eq_true, and_self, and_true,
      and_false, ↓reduceIte] at hge
  · exfalso
    exact hC.ssubset.ne (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))
  · norm_num at hge
  · norm_num at hge
  · norm_num at hge
  · exact Or.inr (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))
  · norm_num at hge
  · norm_num at hge
  · norm_num at hge
  · norm_num at hge
  · norm_num at hge
  · norm_num at hge
  · exact Or.inl (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))
  · norm_num at hge
  · norm_num at hge
  · norm_num at hge
  · exfalso
    exact hC.nonempty.ne_empty
      (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))

private theorem suboptimalISG_split_023_ge3 {C : Finset (Fin 4)}
    (hC : InducedSubgraphGame.IsProperSplit {0, 2, 3} C)
    (hge : 3 ≤ suboptimalISG.coalitionValue C + suboptimalISG.coalitionValue ({0, 2, 3} \ C)) :
    C = {2} ∨ C = {3} ∨ C = {0, 2} ∨ C = {0, 3} := by
  have h1 : (1 : Fin 4) ∉ C := fun hm => by
    have := hC.subset hm; simp at this
  rw [suboptimalISG_val_formula C, suboptimalISG_val_formula ({0, 2, 3} \ C)] at hge
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, h1, false_and, and_false,
    ↓reduceIte] at hge
  by_cases h0 : (0 : Fin 4) ∈ C <;> by_cases h2 : (2 : Fin 4) ∈ C <;> by_cases h3 : (3 : Fin 4) ∈ C
  · exfalso
    exact hC.ssubset.ne (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))
  · exact Or.inr (Or.inr (Or.inl
      (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))))
  · exact Or.inr (Or.inr (Or.inr
      (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))))
  · simp only [h0, h2, h3] at hge; norm_num at hge
  · simp only [h0, h2, h3] at hge; norm_num at hge
  · exact Or.inl (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))
  · exact Or.inr (Or.inl
      (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])))
  · exfalso
    exact hC.nonempty.ne_empty
      (fin4_ext_bool (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]))

/-- **Suboptimality of greedy top-down QuACS**: on `suboptimalISG`, for *every* exact min-cut
oracle, QuACS produces a coalition structure of social welfare `3`, strictly below the global
optimum `5`, yielding exact relative approximation error `approxError 5 3 = 2 / 5` (`40%`). -/
theorem suboptimalISG_quacs_strictly_suboptimal {oracle : SplitOracle (Fin 4)}
    (horacle : IsExactMinCutOracle suboptimalISG oracle) :
    socialWelfare suboptimalISG.toCooperativeGame (quacsCoalitionStructure suboptimalISG oracle) =
        3 ∧
      socialWelfare suboptimalISG.toCooperativeGame (quacsCoalitionStructure suboptimalISG oracle) <
        socialWelfare suboptimalISG.toCooperativeGame suboptimalGlobalOptCS ∧
      approxError
        (socialWelfare suboptimalISG.toCooperativeGame suboptimalGlobalOptCS)
        (socialWelfare suboptimalISG.toCooperativeGame
          (quacsCoalitionStructure suboptimalISG oracle)) = 2 / 5 := by
  -- Step 1: `{1} | {0, 2, 3}` is the unique optimal bipartition of `Finset.univ` (value `1`).
  have hmin0 : suboptimalISG.IsMinCut Finset.univ (oracle Finset.univ) :=
    horacle.isMinCut (by decide)
  have hopt0 : suboptimalISG.IsOptimalSplit Finset.univ (oracle Finset.univ) :=
    (suboptimalISG.isOptimalSplit_iff_isMinCut _ _).2 hmin0
  have hprop1 : InducedSubgraphGame.IsProperSplit (Finset.univ : Finset (Fin 4)) {1} := by
    rw [InducedSubgraphGame.isProperSplit_iff]; decide
  have hval_univ : suboptimalISG.coalitionValue Finset.univ = -14 := by
    rw [suboptimalISG_val_formula]; norm_num
  have hval_1_023 :
      suboptimalISG.coalitionValue {1} + suboptimalISG.coalitionValue {0, 2, 3} = 1 := by
    simp only [suboptimalISG_val_formula]; norm_num
  have hge1 :
      1 ≤ suboptimalISG.coalitionValue (oracle Finset.univ) +
        suboptimalISG.coalitionValue (Finset.univ \ oracle Finset.univ) := by
    have h := hopt0.le hprop1
    rw [show (Finset.univ : Finset (Fin 4)) \ {1} = {0, 2, 3} by decide, hval_1_023] at h
    exact h
  have horacle0 : oracle Finset.univ = {1} ∨ oracle Finset.univ = {0, 2, 3} :=
    suboptimalISG_split_univ_ge1 hopt0.isProperSplit hge1
  -- Step 2: on `{0, 2, 3}`, optimal bipartitions are `{2} | {0, 3}` and `{3} | {0, 2}` (value 3).
  have hmin023 : suboptimalISG.IsMinCut {0, 2, 3} (oracle {0, 2, 3}) :=
    horacle.isMinCut (by decide)
  have hopt023 : suboptimalISG.IsOptimalSplit {0, 2, 3} (oracle {0, 2, 3}) :=
    (suboptimalISG.isOptimalSplit_iff_isMinCut _ _).2 hmin023
  have hprop2 : InducedSubgraphGame.IsProperSplit ({0, 2, 3} : Finset (Fin 4)) {2} := by
    rw [InducedSubgraphGame.isProperSplit_iff]; decide
  have hval_023 : suboptimalISG.coalitionValue {0, 2, 3} = 1 := by
    rw [suboptimalISG_val_formula]; norm_num
  have hge3 :
      3 ≤ suboptimalISG.coalitionValue (oracle {0, 2, 3}) +
        suboptimalISG.coalitionValue ({0, 2, 3} \ oracle {0, 2, 3}) := by
    have h := hopt023.le hprop2
    rw [show ({0, 2, 3} : Finset (Fin 4)) \ {2} = {0, 3} by decide] at h
    have hval23 : suboptimalISG.coalitionValue {2} + suboptimalISG.coalitionValue {0, 3} = 3 := by
      simp only [suboptimalISG_val_formula]; norm_num
    linarith
  have horacle023 :
      oracle {0, 2, 3} = {2} ∨ oracle {0, 2, 3} = {3} ∨
        oracle {0, 2, 3} = {0, 2} ∨ oracle {0, 2, 3} = {0, 3} :=
    suboptimalISG_split_023_ge3 hopt023.isProperSplit hge3
  -- Step 3: `{0, 2}` and `{0, 3}` are both leaves of value `3`.
  have htree02 : quacsTree suboptimalISG oracle {0, 2} = .leaf {0, 2} := by
    refine quacsTree_leaf_eq suboptimalISG oracle ?_
    rintro ⟨hp, hv⟩
    rcases proper_split_pair_cases (by decide : (0 : Fin 4) ≠ 2) hp with h | h <;> rw [h] at hv
    · rw [show ({0, 2} : Finset (Fin 4)) \ {0} = {2} by decide] at hv
      simp only [suboptimalISG_val_formula] at hv; norm_num at hv
    · rw [show ({0, 2} : Finset (Fin 4)) \ {2} = {0} by decide] at hv
      simp only [suboptimalISG_val_formula] at hv; norm_num at hv
  have htree03 : quacsTree suboptimalISG oracle {0, 3} = .leaf {0, 3} := by
    refine quacsTree_leaf_eq suboptimalISG oracle ?_
    rintro ⟨hp, hv⟩
    rcases proper_split_pair_cases (by decide : (0 : Fin 4) ≠ 3) hp with h | h <;> rw [h] at hv
    · rw [show ({0, 3} : Finset (Fin 4)) \ {0} = {3} by decide] at hv
      simp only [suboptimalISG_val_formula] at hv; norm_num at hv
    · rw [show ({0, 3} : Finset (Fin 4)) \ {3} = {0} by decide] at hv
      simp only [suboptimalISG_val_formula] at hv; norm_num at hv
  have hleaves023 :
      (quacsTree suboptimalISG oracle {0, 2, 3}).leaves = {{0, 3}, {2}} ∨
        (quacsTree suboptimalISG oracle {0, 2, 3}).leaves = {{0, 2}, {3}} := by
    rw [quacsTree_split_eq suboptimalISG oracle hopt023.isProperSplit (by linarith),
      SplitTree.leaves_split]
    rcases horacle023 with h | h | h | h <;> rw [h]
    · rw [show ({0, 2, 3} : Finset (Fin 4)) \ {2} = {0, 3} by decide,
        quacsTree_of_card_lt_two suboptimalISG oracle (by decide), htree03,
        SplitTree.leaves_leaf, SplitTree.leaves_leaf]
      exact Or.inl (by decide)
    · rw [show ({0, 2, 3} : Finset (Fin 4)) \ {3} = {0, 2} by decide,
        quacsTree_of_card_lt_two suboptimalISG oracle (by decide), htree02,
        SplitTree.leaves_leaf, SplitTree.leaves_leaf]
      exact Or.inr (by decide)
    · rw [show ({0, 2, 3} : Finset (Fin 4)) \ {0, 2} = {3} by decide, htree02,
        quacsTree_of_card_lt_two suboptimalISG oracle (by decide),
        SplitTree.leaves_leaf, SplitTree.leaves_leaf]
      exact Or.inr (by decide)
    · rw [show ({0, 2, 3} : Finset (Fin 4)) \ {0, 3} = {2} by decide, htree03,
        quacsTree_of_card_lt_two suboptimalISG oracle (by decide),
        SplitTree.leaves_leaf, SplitTree.leaves_leaf]
      exact Or.inl (by decide)
  -- Assemble social welfare = 3.
  have hsw3 :
      socialWelfare suboptimalISG.toCooperativeGame
        (quacsCoalitionStructure suboptimalISG oracle) = 3 := by
    rw [socialWelfare_eq, quacsCoalitionStructure_parts,
      quacsTree_split_eq suboptimalISG oracle hopt0.isProperSplit (by linarith),
      SplitTree.leaves_split]
    have hparts_cases :
        (quacsTree suboptimalISG oracle (oracle Finset.univ)).leaves ∪
          (quacsTree suboptimalISG oracle (Finset.univ \ oracle Finset.univ)).leaves =
          {{0, 3}, {1}, {2}} ∨
        (quacsTree suboptimalISG oracle (oracle Finset.univ)).leaves ∪
          (quacsTree suboptimalISG oracle (Finset.univ \ oracle Finset.univ)).leaves =
          {{0, 2}, {1}, {3}} := by
      rcases horacle0 with h | h <;> rw [h]
      · rw [show (Finset.univ : Finset (Fin 4)) \ {1} = {0, 2, 3} by decide,
          quacsTree_of_card_lt_two suboptimalISG oracle (by decide), SplitTree.leaves_leaf]
        rcases hleaves023 with h23 | h23 <;> rw [h23]
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
      · rw [show (Finset.univ : Finset (Fin 4)) \ {0, 2, 3} = {1} by decide]
        rcases hleaves023 with h23 | h23 <;> rw [h23,
          quacsTree_of_card_lt_two suboptimalISG oracle (by decide), SplitTree.leaves_leaf]
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
    rcases hparts_cases with hp | hp <;> rw [hp]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      change suboptimalISG.coalitionValue {0, 3} +
        (suboptimalISG.coalitionValue {1} + suboptimalISG.coalitionValue {2}) = 3
      simp only [suboptimalISG_val_formula]; norm_num
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      change suboptimalISG.coalitionValue {0, 2} +
        (suboptimalISG.coalitionValue {1} + suboptimalISG.coalitionValue {3}) = 3
      simp only [suboptimalISG_val_formula]; norm_num
  refine ⟨hsw3, ?_, ?_⟩
  · rw [hsw3, suboptimalISG_globalOpt_val]; norm_num
  · rw [hsw3, suboptimalISG_globalOpt_val, approxError_eq]; norm_num

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness inhabiting all paper-local structures
and predicates simultaneously on the 4-agent intended-domain game `exampleISG` (`p = 1`). -/
theorem joint_nonvacuity_witness :
    ∃ (G : InducedSubgraphGame (Fin 4)) (oracle : SplitOracle (Fin 4)),
      G.NoSelfLoops ∧
      IsExactMinCutOracle G oracle ∧
      (quacsTree G oracle Finset.univ).IsValid ∧
      (QuacsState.init (Fin 4)).IsValid ∧
      IsOptimalCoalitionStructure G.toCooperativeGame (quacsCoalitionStructure G oracle) ∧
      quacsPeakQubits (quacsTree G oracle Finset.univ) = 4 ∧
      (qaoaCircuit (minCutQubo G) 1 ![1] ![1]).length = 30 := by
  obtain ⟨oracle, horacle⟩ := exists_isExactMinCutOracle exampleISG
  refine ⟨exampleISG, oracle, exampleISG_noSelfLoops, horacle,
    quacsTree_isValid exampleISG oracle Finset.univ_nonempty,
    QuacsState.init_isValid,
    exampleISG_quacs_globally_optimal horacle,
    (exampleISG_quacs_result horacle).2.2.2,
    (exampleISG_qaoa_circuit_stats ![1] ![1]).1⟩

end Papers.arxiv_2304_07218
